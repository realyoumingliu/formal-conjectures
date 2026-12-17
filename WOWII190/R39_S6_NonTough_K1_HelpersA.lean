import WOWII190.R39_S6_NonTough_K1_Base

namespace WOWII190
open SimpleGraph Finset Classical
set_option maxHeartbeats 800000
variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Section 1: `k = 1` (`S.card = 1`) Helpers and Closure -/

lemma hamPath_start_of_hamCycle (G : SimpleGraph V) (C : Finset V) (hC3 : 3 ≤ C.card)
    (Cyc : CycleVec (G.induce (C : Set V)) C.card) (w : V) (hw : w ∈ C) :
    ∃ P : PathVec G (C.card - 1), P.f 0 = w ∧ ∀ i, P.f i ∈ C := by
  have hcard : Fintype.card (C : Set V) = C.card := Fintype.card_coe C
  have hbij : Function.Bijective Cyc.f :=
    (Fintype.bijective_iff_injective_and_card Cyc.f).mpr ⟨Cyc.inj, by rw [Fintype.card_fin, hcard]⟩
  obtain ⟨r, hr⟩ := hbij.2 ⟨w, hw⟩
  let R := Cyc.rotate r
  refine ⟨{
    f := fun i => (R.f ⟨i.1, by omega⟩).1
    inj := fun a b hab => Fin.ext (by
      have h1 := congrArg Fin.val (R.inj (Subtype.ext hab)); dsimp at h1; exact h1)
    adj := fun t => by
      have hadj := R.adj ⟨t.1, by omega⟩
      have hstep : (⟨(t.1 + 1) % C.card, Nat.mod_lt _ (by omega)⟩ : Fin C.card) = ⟨t.succ.1, by simp; omega⟩ := by
        apply Fin.ext; simp only [Fin.val_succ]; exact Nat.mod_eq_of_lt (by omega)
      rw [hstep] at hadj; exact hadj
  }, ?_, fun i => (R.f _).2⟩
  dsimp only [R, CycleVec.rotate]
  have h0 : (⟨r.1 % C.card, Nat.mod_lt _ (by omega)⟩ : Fin C.card) = r :=
    Fin.ext (by simp [Nat.mod_eq_of_lt r.2])
  simpa [h0] using (congrArg Subtype.val hr)

lemma hamPath_end_of_hamCycle (G : SimpleGraph V) (C : Finset V) (hC3 : 3 ≤ C.card)
    (Cyc : CycleVec (G.induce (C : Set V)) C.card) (w : V) (hw : w ∈ C) :
    ∃ P : PathVec G (C.card - 1), P.f (Fin.last _) = w ∧ ∀ i, P.f i ∈ C := by
  obtain ⟨P, hP0, hPC⟩ := hamPath_start_of_hamCycle G C hC3 Cyc w hw
  exact ⟨P.reverse, by rw [PathVec.reverse_last, hP0], fun i => hPC _⟩

lemma conn_dom_9_of_nz_nu (G : SimpleGraph V) [DecidableRel G.Adj]
    (C nz nu : Finset V) (hC9 : C.card = 9)
    (hnzC : nz ⊆ C) (hnuC : nu ⊆ C) (hnz_ne : nz.Nonempty) (hnu_ne : nu.Nonempty)
    (hdegC : ∀ v ∈ C, 6 ≤ (G.neighborFinset v ∩ C).card + (if v ∈ nz then 1 else 0) + (if v ∈ nu then 1 else 0)) :
    ∃ D ⊆ C, D.card ≤ 3 ∧ IsConnectedSet G D ∧ (D ∩ nz).Nonempty ∧ (D ∩ nu).Nonempty ∧
      ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
  classical
  have hdeg4 : ∀ v ∈ C, 4 ≤ (G.neighborFinset v ∩ C).card := fun v hv => by
    have := hdegC v hv; split_ifs at this <;> omega
  by_cases hex_both : (nz ∩ nu).Nonempty
  · obtain ⟨w, hw_int⟩ := hex_both
    have hwz : w ∈ nz := (mem_inter.mp hw_int).1
    have hwu : w ∈ nu := (mem_inter.mp hw_int).2
    have hwC : w ∈ C := hnzC hwz
    let N0 := G.neighborFinset w ∩ C
    let M0 := (C.erase w) \ N0
    have hN0_sub : N0 ⊆ C.erase w := fun x hx =>
      mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset w x).mp (mem_inter.mp hx).1)).symm, (mem_inter.mp hx).2⟩
    have hN0_ge4 : 4 ≤ N0.card := hdeg4 w hwC
    have hM0_card : M0.card + N0.card = 8 := by
      have h1 : M0.card = (C.erase w).card - N0.card := by dsimp only [M0]; rw [card_sdiff, inter_eq_left.mpr hN0_sub]
      have h2 : (C.erase w).card = 8 := by rw [card_erase_of_mem hwC, hC9]
      have h3 : N0.card ≤ (C.erase w).card := card_le_card hN0_sub
      omega
    have hpart_C : ∀ v ∈ C, v = w ∨ v ∈ N0 ∨ v ∈ M0 := fun v hv => by
      by_cases hvw : v = w; exact Or.inl hvw
      by_cases hvN : v ∈ N0; exact Or.inr (Or.inl hvN)
      exact Or.inr (Or.inr (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvw, hv⟩, hvN⟩))
    have hN0_cov : ∀ v ∈ N0, G.Adj w v := fun v hv => (G.mem_neighborFinset w v).mp (mem_inter.mp hv).1
    have hM0_sub_C : M0 ⊆ C := fun m hm => (mem_erase.mp (mem_sdiff.mp hm).1).2
    have hm_degN : ∀ m ∈ M0, 5 - M0.card ≤ (G.neighborFinset m ∩ N0).card := fun m hm => by
      have hsub : G.neighborFinset m ∩ C ⊆ (M0.erase m) ∪ (G.neighborFinset m ∩ N0) := fun t ht => by
        have htC := (mem_inter.mp ht).2; have hmt := (G.mem_neighborFinset m t).mp (mem_inter.mp ht).1
        rcases hpart_C t htC with rfl | htN | htM
        · exfalso; exact (mem_sdiff.mp hm).2 (mem_inter.mpr ⟨(G.mem_neighborFinset t m).mpr hmt.symm, hM0_sub_C hm⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htN⟩)
        · exact mem_union_left _ (mem_erase.mpr ⟨hmt.ne.symm, htM⟩)
      have h1 := (card_le_card hsub).trans (card_union_le _ _); rw [card_erase_of_mem hm] at h1
      have hM0_pos : 0 < M0.card := card_pos.mpr ⟨m, hm⟩
      have := hdeg4 m (hM0_sub_C hm); omega
    have hclose_2 : ∀ D : Finset V, D ⊆ C → w ∈ D → D.card ≤ 3 → IsConnectedSet G D →
        (∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v) →
        ∃ D ⊆ C, D.card ≤ 3 ∧ IsConnectedSet G D ∧ (D ∩ nz).Nonempty ∧ (D ∩ nu).Nonempty ∧
          ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := fun D hDC hwD hDc hDconn hDdom =>
      ⟨D, hDC, hDc, hDconn, ⟨w, mem_inter.mpr ⟨hwD, hwz⟩⟩, ⟨w, mem_inter.mpr ⟨hwD, hwu⟩⟩, hDdom⟩
    by_cases hM0 : M0.card = 0
    · refine hclose_2 {w} (singleton_subset_iff.mpr hwC) (mem_singleton_self _) (by rw [card_singleton]; omega)
        (isConnectedSet_singleton G w) fun v hv => by
          rcases hpart_C v hv with rfl | hvN | hvM
          · exact Or.inl (mem_singleton_self _)
          · exact Or.inr ⟨w, mem_singleton_self _, hN0_cov v hvN⟩
          · exfalso; rw [card_eq_zero.mp hM0] at hvM; exact notMem_empty v hvM
    · by_cases hM1 : M0.card = 1
      · obtain ⟨m, hm⟩ := card_eq_one.mp hM1
        have hmM : m ∈ M0 := hm ▸ mem_singleton_self m
        obtain ⟨a, ha⟩ := card_pos.mp (by have := hm_degN m hmM; omega : 0 < (G.neighborFinset m ∩ N0).card)
        have haN : a ∈ N0 := (mem_inter.mp ha).2; have hma : G.Adj m a := (G.mem_neighborFinset m a).mp (mem_inter.mp ha).1
        refine hclose_2 {w, a} (insert_subset hwC (singleton_subset_iff.mpr (inter_subset_right haN)))
          (mem_insert_self _ _) (by have := card_insert_le w ({a} : Finset V); simp at this; omega)
          (isConnectedSet_pair_s6 G (hN0_cov a haN)) fun v hv => by
            rcases hpart_C v hv with rfl | hvN | hvM
            · exact Or.inl (mem_insert_self _ _)
            · exact Or.inr ⟨w, mem_insert_self _ _, hN0_cov v hvN⟩
            · rw [hm, mem_singleton] at hvM; rw [hvM]; exact Or.inr ⟨a, mem_insert_of_mem (mem_singleton_self _), hma.symm⟩
      · by_cases hex_cov2 : ∃ a₁ ∈ N0, ∃ a₂ ∈ N0, ∀ m ∈ M0, G.Adj a₁ m ∨ G.Adj a₂ m
        · obtain ⟨a₁, ha₁N, a₂, ha₂N, hcov⟩ := hex_cov2
          refine hclose_2 {w, a₁, a₂}
            (insert_subset hwC (insert_subset (inter_subset_right ha₁N) (singleton_subset_iff.mpr (inter_subset_right ha₂N))))
            (by simp) (by have h1 := card_insert_le w ({a₁, a₂} : Finset V); have h2 := card_insert_le a₁ ({a₂} : Finset V); simp at h2; omega)
            (by
              have hc := isConnectedSet_insert_of_adj G (isConnectedSet_pair_s6 G (hN0_cov a₁ ha₁N)) (mem_insert_self _ _) ((hN0_cov a₂ ha₂N).symm)
              have heq : ({w, a₁, a₂} : Finset V) = insert a₂ ({w, a₁} : Finset V) := by
                ext t; simp only [mem_insert, mem_singleton]; tauto
              rw [heq]; exact hc)
            fun v hv => by
              rcases hpart_C v hv with rfl | hvN | hvM
              · exact Or.inl (by simp)
              · exact Or.inr ⟨w, by simp, hN0_cov v hvN⟩
              · rcases hcov v hvM with h1 | h2
                · exact Or.inr ⟨a₁, by simp, h1⟩
                · exact Or.inr ⟨a₂, by simp, h2⟩
        · by_cases hex_am : ∃ a ∈ N0, ∃ m ∈ M0, G.Adj a m ∧ ∀ m' ∈ M0, m' = m ∨ G.Adj a m' ∨ G.Adj m m'
          · obtain ⟨a, haN, m, hmM, ham, hcov⟩ := hex_am
            refine hclose_2 {w, a, m}
              (insert_subset hwC (insert_subset (inter_subset_right haN) (singleton_subset_iff.mpr (hM0_sub_C hmM))))
              (by simp) (by have h1 := card_insert_le w ({a, m} : Finset V); have h2 := card_insert_le a ({m} : Finset V); simp at h2; omega)
              (by
                have hc := isConnectedSet_insert_of_adj G (isConnectedSet_pair_s6 G (hN0_cov a haN)) (mem_insert_of_mem (mem_singleton_self _)) ham.symm
                have heq : ({w, a, m} : Finset V) = insert m ({w, a} : Finset V) := by
                  ext t; simp only [mem_insert, mem_singleton]; tauto
                rw [heq]; exact hc)
              fun v hv => by
                rcases hpart_C v hv with rfl | hvN | hvM
                · exact Or.inl (by simp)
                · exact Or.inr ⟨w, by simp, hN0_cov v hvN⟩
                · rcases hcov v hvM with rfl | h1 | h2
                  · exact Or.inl (by simp)
                  · exact Or.inr ⟨a, by simp, h1⟩
                  · exact Or.inr ⟨m, by simp, h2⟩
          · exfalso
            by_cases hM2 : M0.card = 2
            · obtain ⟨m₁, hm₁M, m₂, hm₂M, hm₁₂⟩ := one_lt_card.mp (by omega : 1 < M0.card)
              have hM0_eq : M0 = {m₁, m₂} := (eq_of_subset_of_card_le (insert_subset hm₁M (singleton_subset_iff.mpr hm₂M))
                (by rw [card_pair hm₁₂, hM2])).symm
              obtain ⟨a₁, ha₁⟩ := card_pos.mp (by have := hm_degN m₁ hm₁M; omega : 0 < (G.neighborFinset m₁ ∩ N0).card)
              have ha₁N := (mem_inter.mp ha₁).2; have hm₁a₁ := (G.mem_neighborFinset m₁ a₁).mp (mem_inter.mp ha₁).1
              by_cases hm₁₂_adj : G.Adj m₁ m₂
              · exact hex_am ⟨a₁, ha₁N, m₁, hm₁M, hm₁a₁.symm, fun m' hm' => by
                  rw [hM0_eq] at hm'; rcases mem_insert.mp hm' with rfl | hm'2
                  · exact Or.inl rfl
                  · rw [mem_singleton.mp hm'2]; exact Or.inr (Or.inr hm₁₂_adj)⟩
              · obtain ⟨a₂, ha₂⟩ := card_pos.mp (by have := hm_degN m₂ hm₂M; omega : 0 < (G.neighborFinset m₂ ∩ N0).card)
                have ha₂N := (mem_inter.mp ha₂).2; have hm₂a₂ := (G.mem_neighborFinset m₂ a₂).mp (mem_inter.mp ha₂).1
                exact hex_cov2 ⟨a₁, ha₁N, a₂, ha₂N, fun m' hm' => by
                  rw [hM0_eq] at hm'; rcases mem_insert.mp hm' with rfl | hm'2
                  · exact Or.inl hm₁a₁.symm
                  · rw [mem_singleton.mp hm'2]; exact Or.inr hm₂a₂.symm⟩
            · by_cases hM3 : M0.card = 3
              · have hsum_N : ∑ a ∈ N0, (G.neighborFinset a ∩ M0).card = ∑ m ∈ M0, (G.neighborFinset m ∩ N0).card := by
                  have h1 := card_bipartite_eq_s6 G N0 M0
                  simpa only [G.mem_neighborFinset] using h1
                have hge6 : 6 ≤ ∑ m ∈ M0, (G.neighborFinset m ∩ N0).card := by
                  calc 6 = ∑ _m ∈ M0, 2 := by rw [sum_const, smul_eq_mul, hM3]
                    _ ≤ _ := sum_le_sum fun m hm => by have := hm_degN m hm; omega
                have hex_a2 : ∃ a₁ ∈ N0, 2 ≤ (G.neighborFinset a₁ ∩ M0).card := by
                  by_contra hno; push Not at hno
                  have hle5 : ∑ a ∈ N0, (G.neighborFinset a ∩ M0).card ≤ 5 := by
                    calc _ ≤ ∑ _a ∈ N0, 1 := sum_le_sum fun a ha => by have := hno a ha; omega
                      _ = N0.card := by simp
                      _ = 5 := by omega
                  omega
                obtain ⟨a₁, ha₁N, ha₁_2⟩ := hex_a2
                have hrem : (M0 \ G.neighborFinset a₁).card ≤ 1 := by
                  have hcs := card_sdiff_add_card_inter M0 (G.neighborFinset a₁)
                  rw [inter_comm] at hcs; omega
                by_cases hre : M0 \ G.neighborFinset a₁ = ∅
                · refine hex_cov2 ⟨a₁, ha₁N, a₁, ha₁N, fun m hm => Or.inl ?_⟩
                  by_contra hno; exact notMem_empty m (hre ▸ mem_sdiff.mpr ⟨hm, fun h => hno ((G.mem_neighborFinset a₁ m).mp h)⟩)
                · obtain ⟨m, hm⟩ := nonempty_iff_ne_empty.mpr hre
                  have hmM := (mem_sdiff.mp hm).1
                  obtain ⟨a₂, ha₂⟩ := card_pos.mp (by have := hm_degN m hmM; omega : 0 < (G.neighborFinset m ∩ N0).card)
                  have ha₂N := (mem_inter.mp ha₂).2; have hma₂ := (G.mem_neighborFinset m a₂).mp (mem_inter.mp ha₂).1
                  refine hex_cov2 ⟨a₁, ha₁N, a₂, ha₂N, fun m' hm' => ?_⟩
                  by_cases hm'a1 : G.Adj a₁ m'; exact Or.inl hm'a1
                  have hm'rem : m' ∈ M0 \ G.neighborFinset a₁ := mem_sdiff.mpr ⟨hm', fun h => hm'a1 ((G.mem_neighborFinset a₁ m').mp h)⟩
                  have heq : M0 \ G.neighborFinset a₁ = {m} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hm) hrem).symm
                  rw [heq, mem_singleton] at hm'rem; rw [hm'rem]; exact Or.inr hma₂.symm
              · have hM4 : M0.card = 4 := by omega
                have hN4 : N0.card = 4 := by omega
                have hno_a3 : ∀ a ∈ N0, (G.neighborFinset a ∩ M0).card ≤ 2 := fun a haN => by
                  by_contra hge3
                  have hrem : (M0 \ G.neighborFinset a).card ≤ 1 := by
                    have hcs := card_sdiff_add_card_inter M0 (G.neighborFinset a)
                    rw [inter_comm] at hcs; omega
                  by_cases hre : M0 \ G.neighborFinset a = ∅
                  · exact hex_cov2 ⟨a, haN, a, haN, fun m hm => Or.inl (by
                      by_contra hno; exact notMem_empty m (hre ▸ mem_sdiff.mpr ⟨hm, fun h => hno ((G.mem_neighborFinset a m).mp h)⟩))⟩
                  · obtain ⟨m, hm⟩ := nonempty_iff_ne_empty.mpr hre
                    have hmM := (mem_sdiff.mp hm).1
                    obtain ⟨a₂, ha₂⟩ := card_pos.mp (by have := hm_degN m hmM; omega : 0 < (G.neighborFinset m ∩ N0).card)
                    have ha₂N := (mem_inter.mp ha₂).2; have hma₂ := (G.mem_neighborFinset m a₂).mp (mem_inter.mp ha₂).1
                    refine hex_cov2 ⟨a, haN, a₂, ha₂N, fun m' hm' => ?_⟩
                    by_cases hm'a : G.Adj a m'; exact Or.inl hm'a
                    have heq : M0 \ G.neighborFinset a = {m} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hm) hrem).symm
                    have hm'm : m' = m := mem_singleton.mp (heq ▸ mem_sdiff.mpr ⟨hm', fun h => hm'a ((G.mem_neighborFinset a m').mp h)⟩)
                    rw [hm'm]; exact Or.inr hma₂.symm
                have hno_m3 : ∀ m ∈ M0, (G.neighborFinset m ∩ M0).card ≤ 2 := fun m hmM => by
                  by_contra hge3
                  obtain ⟨a, ha⟩ := card_pos.mp (by have := hm_degN m hmM; omega : 0 < (G.neighborFinset m ∩ N0).card)
                  have haN := (mem_inter.mp ha).2; have hma := (G.mem_neighborFinset m a).mp (mem_inter.mp ha).1
                  refine hex_am ⟨a, haN, m, hmM, hma.symm, fun m' hm' => ?_⟩
                  by_cases hm'm : m' = m; exact Or.inl hm'm
                  have hsub : insert m (G.neighborFinset m ∩ M0) ⊆ M0 := insert_subset hmM inter_subset_right
                  have hm_n : m ∉ G.neighborFinset m ∩ M0 := fun h => G.irrefl ((G.mem_neighborFinset m m).mp (mem_inter.mp h).1)
                  have heq : insert m (G.neighborFinset m ∩ M0) = M0 := eq_of_subset_of_card_le hsub
                    (by rw [card_insert_of_notMem hm_n]; omega)
                  have hm'in : m' ∈ insert m (G.neighborFinset m ∩ M0) := by rwa [heq]
                  rcases mem_insert.mp hm'in with rfl | h2; exact absurd rfl hm'm
                  exact Or.inr (Or.inr ((G.mem_neighborFinset m m').mp (mem_inter.mp h2).1))
                have hm_degN2 : ∀ m ∈ M0, 2 ≤ (G.neighborFinset m ∩ N0).card := fun m hmM => by
                  have hsub : G.neighborFinset m ∩ C ⊆ (G.neighborFinset m ∩ M0) ∪ (G.neighborFinset m ∩ N0) := fun t ht => by
                    have htC := (mem_inter.mp ht).2; have hmt := (G.mem_neighborFinset m t).mp (mem_inter.mp ht).1
                    rcases hpart_C t htC with rfl | htN | htM
                    · exfalso; exact (mem_sdiff.mp hmM).2 (mem_inter.mpr ⟨(G.mem_neighborFinset t m).mpr hmt.symm, hM0_sub_C hmM⟩)
                    · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htN⟩)
                    · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htM⟩)
                  have h1 := (card_le_card hsub).trans (card_union_le _ _)
                  have := hdeg4 m (hM0_sub_C hmM); have := hno_m3 m hmM; omega
                have hsum_eq : ∑ a ∈ N0, (G.neighborFinset a ∩ M0).card = ∑ m ∈ M0, (G.neighborFinset m ∩ N0).card :=
                  card_bipartite_eq_s6 G N0 M0
                have hsum_ge8 : 8 ≤ ∑ m ∈ M0, (G.neighborFinset m ∩ N0).card := by
                  calc 8 = ∑ _m ∈ M0, 2 := by rw [sum_const, smul_eq_mul, hM4]
                    _ ≤ _ := sum_le_sum fun m hm => hm_degN2 m hm
                have hsum_le8 : ∑ a ∈ N0, (G.neighborFinset a ∩ M0).card ≤ 8 := by
                  calc _ ≤ ∑ _a ∈ N0, 2 := sum_le_sum fun a ha => hno_a3 a ha
                    _ = 8 := by rw [sum_const, smul_eq_mul, hN4]
                have ha_eq2 : ∀ a ∈ N0, (G.neighborFinset a ∩ M0).card = 2 := fun a ha => by
                  by_contra hne
                  have hlt : (G.neighborFinset a ∩ M0).card ≤ 1 := by have := hno_a3 a ha; omega
                  have hsp := add_sum_erase N0 (fun x => (G.neighborFinset x ∩ M0).card) ha
                  have hrem : ∑ x ∈ N0.erase a, (G.neighborFinset x ∩ M0).card ≤ 6 := by
                    calc _ ≤ ∑ _x ∈ N0.erase a, 2 := sum_le_sum fun x hx => hno_a3 x (mem_erase.mp hx).2
                      _ = 6 := by rw [sum_const, smul_eq_mul, card_erase_of_mem ha, hN4]
                  omega
                have hm_eq2 : ∀ m ∈ M0, (G.neighborFinset m ∩ N0).card = 2 := fun m hm => by
                  by_contra hne
                  have hgt : 3 ≤ (G.neighborFinset m ∩ N0).card := by have := hm_degN2 m hm; omega
                  have hsp := add_sum_erase M0 (fun x => (G.neighborFinset x ∩ N0).card) hm
                  have hrem : 6 ≤ ∑ x ∈ M0.erase m, (G.neighborFinset x ∩ N0).card := by
                    calc 6 = ∑ _x ∈ M0.erase m, 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hm, hM4]
                      _ ≤ _ := sum_le_sum fun x hx => hm_degN2 x (mem_erase.mp hx).2
                  omega
                have hm_M2 : ∀ m ∈ M0, (G.neighborFinset m ∩ M0).card = 2 := fun m hmM => by
                  have hsub : G.neighborFinset m ∩ C ⊆ (G.neighborFinset m ∩ M0) ∪ (G.neighborFinset m ∩ N0) := fun t ht => by
                    have htC := (mem_inter.mp ht).2; have hmt := (G.mem_neighborFinset m t).mp (mem_inter.mp ht).1
                    rcases hpart_C t htC with rfl | htN | htM
                    · exfalso; exact (mem_sdiff.mp hmM).2 (mem_inter.mpr ⟨(G.mem_neighborFinset t m).mpr hmt.symm, hM0_sub_C hmM⟩)
                    · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htN⟩)
                    · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htM⟩)
                  have h1 := (card_le_card hsub).trans (card_union_le _ _)
                  have := hdeg4 m (hM0_sub_C hmM); have := hno_m3 m hmM; have := hm_eq2 m hmM; omega
                obtain ⟨a₁, ha₁N⟩ := card_pos.mp (by omega : 0 < N0.card)
                have ha₁_2 := ha_eq2 a₁ ha₁N
                obtain ⟨m₁, hm₁, m₂, hm₂, hm₁₂⟩ := one_lt_card.mp (by omega : 1 < (G.neighborFinset a₁ ∩ M0).card)
                have hm₁M := (mem_inter.mp hm₁).2; have hm₂M := (mem_inter.mp hm₂).2
                have hMrem : (M0 \ (G.neighborFinset a₁ ∩ M0)).card = 2 := by
                  rw [card_sdiff, inter_eq_left.mpr inter_subset_right, ha₁_2, hM4]
                obtain ⟨m₃, hm₃, m₄, hm₄, hm₃₄⟩ := one_lt_card.mp (by omega : 1 < (M0 \ (G.neighborFinset a₁ ∩ M0)).card)
                have hm₃M := (mem_sdiff.mp hm₃).1; have hm₄M := (mem_sdiff.mp hm₄).1
                have hm₃_na1 : ¬ G.Adj a₁ m₃ := fun h => (mem_sdiff.mp hm₃).2 (mem_inter.mpr ⟨(G.mem_neighborFinset a₁ m₃).mpr h, hm₃M⟩)
                have hm₄_na1 : ¬ G.Adj a₁ m₄ := fun h => (mem_sdiff.mp hm₄).2 (mem_inter.mpr ⟨(G.mem_neighborFinset a₁ m₄).mpr h, hm₄M⟩)
                have hM0_4 : M0 = {m₁, m₂, m₃, m₄} := by
                  have h1 : ({m₁, m₂, m₃, m₄} : Finset V) ⊆ M0 := by
                    intro t ht; simp at ht; rcases ht with rfl | rfl | rfl | rfl <;> assumption
                  have h13 : m₁ ≠ m₃ := fun h => hm₃_na1 (h ▸ (G.mem_neighborFinset a₁ m₁).mp (mem_inter.mp hm₁).1)
                  have h14 : m₁ ≠ m₄ := fun h => hm₄_na1 (h ▸ (G.mem_neighborFinset a₁ m₁).mp (mem_inter.mp hm₁).1)
                  have h23 : m₂ ≠ m₃ := fun h => hm₃_na1 (h ▸ (G.mem_neighborFinset a₁ m₂).mp (mem_inter.mp hm₂).1)
                  have h24 : m₂ ≠ m₄ := fun h => hm₄_na1 (h ▸ (G.mem_neighborFinset a₁ m₂).mp (mem_inter.mp hm₂).1)
                  refine (eq_of_subset_of_card_le h1 ?_).symm
                  rw [card_insert_of_notMem, card_insert_of_notMem, card_pair hm₃₄]
                  · omega
                  · simp [h23, h24]
                  · simp [hm₁₂, h13, h14]
                have h34_le1 : ∀ a ∈ N0.erase a₁, (G.neighborFinset a ∩ {m₃, m₄}).card ≤ 1 := fun a ha => by
                  by_contra hge2
                  have haN := (mem_erase.mp ha).2
                  have heq : G.neighborFinset a ∩ {m₃, m₄} = {m₃, m₄} :=
                    eq_of_subset_of_card_le inter_subset_right (by rw [card_pair hm₃₄]; omega)
                  have ha_m3 : G.Adj a m₃ := (G.mem_neighborFinset a m₃).mp (mem_inter.mp (heq ▸ mem_insert_self _ _)).1
                  have ha_m4 : G.Adj a m₄ := (G.mem_neighborFinset a m₄).mp (mem_inter.mp (heq ▸ mem_insert_of_mem (mem_singleton_self _))).1
                  exact hex_cov2 ⟨a₁, ha₁N, a, haN, fun m hm => by
                    rw [hM0_4] at hm; simp only [mem_insert, mem_singleton] at hm
                    rcases hm with hrf1 | hrf2 | hrf3 | hrf4
                    · rcases hrf1.symm with rfl; exact Or.inl ((G.mem_neighborFinset a₁ m₁).mp (mem_inter.mp hm₁).1)
                    · rcases hrf2.symm with rfl; exact Or.inl ((G.mem_neighborFinset a₁ m₂).mp (mem_inter.mp hm₂).1)
                    · rcases hrf3.symm with rfl; exact Or.inr ha_m3
                    · rcases hrf4.symm with rfl; exact Or.inr ha_m4⟩
                have hsum_le3 : ∑ a ∈ N0.erase a₁, (G.neighborFinset a ∩ {m₃, m₄}).card ≤ 3 := by
                  calc _ ≤ ∑ _a ∈ N0.erase a₁, 1 := sum_le_sum h34_le1
                    _ = (N0.erase a₁).card := by simp
                    _ = 3 := by rw [card_erase_of_mem ha₁N, hN4]
                have hsum_eq4 : ∑ a ∈ N0.erase a₁, (G.neighborFinset a ∩ {m₃, m₄}).card =
                    ∑ m ∈ ({m₃, m₄} : Finset V), (G.neighborFinset m ∩ N0.erase a₁).card :=
                  card_bipartite_eq_s6 G (N0.erase a₁) {m₃, m₄}
                have hm3_eq : (G.neighborFinset m₃ ∩ N0.erase a₁).card = 2 := by
                  have heq : G.neighborFinset m₃ ∩ N0.erase a₁ = G.neighborFinset m₃ ∩ N0 := by
                    ext t; simp only [mem_inter, mem_erase, G.mem_neighborFinset]
                    exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, fun h => hm₃_na1 (h ▸ h1.symm), h2⟩⟩
                  rw [heq]; exact hm_eq2 m₃ hm₃M
                have hm4_eq : (G.neighborFinset m₄ ∩ N0.erase a₁).card = 2 := by
                  have heq : G.neighborFinset m₄ ∩ N0.erase a₁ = G.neighborFinset m₄ ∩ N0 := by
                    ext t; simp only [mem_inter, mem_erase, G.mem_neighborFinset]
                    exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, fun h => hm₄_na1 (h ▸ h1.symm), h2⟩⟩
                  rw [heq]; exact hm_eq2 m₄ hm₄M
                rw [sum_pair hm₃₄, hm3_eq, hm4_eq] at hsum_eq4
                omega
  · push Not at hex_both
    have hdeg5 : ∀ v ∈ C, 5 ≤ (G.neighborFinset v ∩ C).card := fun v hv => by
      have hnot : ¬ (v ∈ nz ∧ v ∈ nu) := fun ⟨h1, h2⟩ =>
        notMem_empty v (hex_both ▸ mem_inter.mpr ⟨h1, h2⟩)
      have := hdegC v hv; split_ifs at this with h1 h2; · exact absurd ⟨h1, h2⟩ hnot
      all_goals omega
    obtain ⟨w, hwu⟩ := hnu_ne
    have hwC : w ∈ C := hnuC hwu
    let N0 := G.neighborFinset w ∩ C
    let M0 := (C.erase w) \ N0
    have hN0_sub : N0 ⊆ C.erase w := fun x hx =>
      mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset w x).mp (mem_inter.mp hx).1)).symm, (mem_inter.mp hx).2⟩
    have hN0_ge5 : 5 ≤ N0.card := hdeg5 w hwC
    have hM0_card : M0.card + N0.card = 8 := by
      have h1 : M0.card = (C.erase w).card - N0.card := by dsimp only [M0]; rw [card_sdiff, inter_eq_left.mpr hN0_sub]
      have h2 : (C.erase w).card = 8 := by rw [card_erase_of_mem hwC, hC9]
      have h3 : N0.card ≤ (C.erase w).card := card_le_card hN0_sub
      omega
    have hpart_C : ∀ v ∈ C, v = w ∨ v ∈ N0 ∨ v ∈ M0 := fun v hv => by
      by_cases hvw : v = w; exact Or.inl hvw
      by_cases hvN : v ∈ N0; exact Or.inr (Or.inl hvN)
      exact Or.inr (Or.inr (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvw, hv⟩, hvN⟩))
    have hN0_cov : ∀ v ∈ N0, G.Adj w v := fun v hv => (G.mem_neighborFinset w v).mp (mem_inter.mp hv).1
    have hM0_sub_C : M0 ⊆ C := fun m hm => (mem_erase.mp (mem_sdiff.mp hm).1).2
    have hM0_le3 : M0.card ≤ 3 := by omega
    have hm_degN : ∀ m ∈ M0, 6 - M0.card ≤ (G.neighborFinset m ∩ N0).card := fun m hm => by
      have hsub : G.neighborFinset m ∩ C ⊆ (M0.erase m) ∪ (G.neighborFinset m ∩ N0) := fun t ht => by
        have htC := (mem_inter.mp ht).2; have hmt := (G.mem_neighborFinset m t).mp (mem_inter.mp ht).1
        rcases hpart_C t htC with rfl | htN | htM
        · exfalso; exact (mem_sdiff.mp hm).2 (mem_inter.mpr ⟨(G.mem_neighborFinset t m).mpr hmt.symm, hM0_sub_C hm⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htN⟩)
        · exact mem_union_left _ (mem_erase.mpr ⟨hmt.ne.symm, htM⟩)
      have h1 := (card_le_card hsub).trans (card_union_le _ _); rw [card_erase_of_mem hm] at h1
      have hM0_pos : 0 < M0.card := card_pos.mpr ⟨m, hm⟩
      have := hdeg5 m (hM0_sub_C hm); omega
    by_cases hex_a_z : ∃ a ∈ N0, a ∈ nz
    · obtain ⟨a, haN, haz⟩ := hex_a_z
      have hrem : (M0 \ G.neighborFinset a).card ≤ 3 := by
        exact (card_le_card sdiff_subset).trans hM0_le3
      by_cases hre : (M0 \ G.neighborFinset a).card ≤ 1
      · by_cases hre0 : M0 \ G.neighborFinset a = ∅
        · refine ⟨{w, a}, insert_subset hwC (singleton_subset_iff.mpr (inter_subset_right haN)),
            by have := card_insert_le w ({a} : Finset V); simp at this; omega,
            isConnectedSet_pair_s6 G (hN0_cov a haN), ⟨a, mem_inter.mpr ⟨by simp, haz⟩⟩, ⟨w, mem_inter.mpr ⟨by simp, hwu⟩⟩,
            fun v hv => by
              rcases hpart_C v hv with rfl | hvN | hvM
              · exact Or.inl (by simp)
              · exact Or.inr ⟨w, by simp, hN0_cov v hvN⟩
              · exact Or.inr ⟨a, by simp, by
                  by_contra hno; exact notMem_empty v (hre0 ▸ mem_sdiff.mpr ⟨hvM, fun h => hno ((G.mem_neighborFinset a v).mp h)⟩)⟩⟩
        · obtain ⟨m, hm⟩ := nonempty_iff_ne_empty.mpr hre0
          have hmM := (mem_sdiff.mp hm).1
          obtain ⟨b, hb⟩ := card_pos.mp (by have := hm_degN m hmM; omega : 0 < (G.neighborFinset m ∩ N0).card)
          have hbN := (mem_inter.mp hb).2; have hmb := (G.mem_neighborFinset m b).mp (mem_inter.mp hb).1
          refine ⟨{w, a, b}, insert_subset hwC (insert_subset (inter_subset_right haN) (singleton_subset_iff.mpr (inter_subset_right hbN))),
            by have h1 := card_insert_le w ({a, b} : Finset V); have h2 := card_insert_le a ({b} : Finset V); simp at h2; omega,
            (by
              have hc := isConnectedSet_insert_of_adj G (isConnectedSet_pair_s6 G (hN0_cov a haN)) (mem_insert_self _ _) ((hN0_cov b hbN).symm)
              have heq : ({w, a, b} : Finset V) = insert b ({w, a} : Finset V) := by
                ext t; simp only [mem_insert, mem_singleton]; tauto
              rw [heq]; exact hc),
            ⟨a, mem_inter.mpr ⟨by simp, haz⟩⟩, ⟨w, mem_inter.mpr ⟨by simp, hwu⟩⟩,
            fun v hv => by
              rcases hpart_C v hv with rfl | hvN | hvM
              · exact Or.inl (by simp)
              · exact Or.inr ⟨w, by simp, hN0_cov v hvN⟩
              · by_cases hva : G.Adj a v; exact Or.inr ⟨a, by simp, hva⟩
                have heq : M0 \ G.neighborFinset a = {m} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hm) hre).symm
                have hvm : v = m := mem_singleton.mp (heq ▸ mem_sdiff.mpr ⟨hvM, fun h => hva ((G.mem_neighborFinset a v).mp h)⟩)
                rw [hvm]; exact Or.inr ⟨b, by simp, hmb.symm⟩⟩
      · have hre2 : 2 ≤ (M0 \ G.neighborFinset a).card := by omega
        let R_m := M0 \ G.neighborFinset a
        have hRm_23 : R_m.card = 2 ∨ R_m.card = 3 := by
          have := card_le_card (sdiff_subset : R_m ⊆ M0); dsimp only [R_m] at *; omega
        have hNa_sub : N0.erase a ⊆ C := fun t ht => inter_subset_right (mem_erase.mp ht).2
        have hRm_deg : ∀ m ∈ R_m, (6 - M0.card) ≤ (G.neighborFinset m ∩ N0.erase a).card := fun m hm => by
          have hmM := (mem_sdiff.mp hm).1; have hma : ¬ G.Adj m a := fun h => (mem_sdiff.mp hm).2 ((G.mem_neighborFinset a m).mpr h.symm)
          have hsub : G.neighborFinset m ∩ N0 ⊆ G.neighborFinset m ∩ N0.erase a := fun t ht =>
            mem_inter.mpr ⟨(mem_inter.mp ht).1, mem_erase.mpr ⟨fun h => hma (h ▸ (G.mem_neighborFinset m t).mp (mem_inter.mp ht).1), (mem_inter.mp ht).2⟩⟩
          exact (hm_degN m hmM).trans (card_le_card hsub)
        have hNer_card : (N0.erase a).card = 8 - M0.card - 1 := by rw [card_erase_of_mem haN]; omega
        rcases hRm_23 with hR2 | hR3
        · obtain ⟨m₁, hm₁, m₂, hm₂, hm₁₂⟩ := one_lt_card.mp (by omega : 1 < R_m.card)
          have hsum_gt : (N0.erase a).card < (G.neighborFinset m₁ ∩ N0.erase a).card + (G.neighborFinset m₂ ∩ N0.erase a).card := by
            have := hRm_deg m₁ hm₁; have := hRm_deg m₂ hm₂; omega
          have hex_b : ((G.neighborFinset m₁ ∩ N0.erase a) ∩ (G.neighborFinset m₂ ∩ N0.erase a)).Nonempty := by
            rw [← card_pos]; by_contra h0
            have hdj : Disjoint (G.neighborFinset m₁ ∩ N0.erase a) (G.neighborFinset m₂ ∩ N0.erase a) :=
              Finset.disjoint_left.mpr fun t ht1 ht2 => absurd (Finset.card_pos.mpr ⟨t, mem_inter.mpr ⟨ht1, ht2⟩⟩) h0
            have h1 := card_le_card (union_subset inter_subset_right inter_subset_right :
              (G.neighborFinset m₁ ∩ N0.erase a) ∪ (G.neighborFinset m₂ ∩ N0.erase a) ⊆ N0.erase a)
            rw [card_union_of_disjoint hdj] at h1; omega
          obtain ⟨b, hb⟩ := hex_b
          have hbN : b ∈ N0 := (mem_erase.mp (mem_inter.mp (mem_inter.mp hb).1).2).2
          have hbm1 := (G.mem_neighborFinset m₁ b).mp (mem_inter.mp (mem_inter.mp hb).1).1
          have hbm2 := (G.mem_neighborFinset m₂ b).mp (mem_inter.mp (mem_inter.mp hb).2).1
          have hRm_eq : R_m = {m₁, m₂} := (eq_of_subset_of_card_le (insert_subset hm₁ (singleton_subset_iff.mpr hm₂))
            (by rw [card_pair hm₁₂, hR2])).symm
          refine ⟨{w, a, b}, insert_subset hwC (insert_subset (inter_subset_right haN) (singleton_subset_iff.mpr (inter_subset_right hbN))),
            by have h1 := card_insert_le w ({a, b} : Finset V); have h2 := card_insert_le a ({b} : Finset V); simp at h2; omega,
            (by
              have hc := isConnectedSet_insert_of_adj G (isConnectedSet_pair_s6 G (hN0_cov a haN)) (mem_insert_self _ _) ((hN0_cov b hbN).symm)
              have heq : ({w, a, b} : Finset V) = insert b ({w, a} : Finset V) := by
                ext t; simp only [mem_insert, mem_singleton]; tauto
              rw [heq]; exact hc),
            ⟨a, mem_inter.mpr ⟨by simp, haz⟩⟩, ⟨w, mem_inter.mpr ⟨by simp, hwu⟩⟩,
            fun v hv => by
              rcases hpart_C v hv with rfl | hvN | hvM
              · exact Or.inl (by simp)
              · exact Or.inr ⟨w, by simp, hN0_cov v hvN⟩
              · by_cases hva : G.Adj a v; exact Or.inr ⟨a, by simp, hva⟩
                have hvR : v ∈ ({m₁, m₂} : Finset V) := hRm_eq ▸ mem_sdiff.mpr ⟨hvM, fun h => hva ((G.mem_neighborFinset a v).mp h)⟩
                rcases mem_insert.mp hvR with rfl | hv2
                · exact Or.inr ⟨b, by simp, hbm1.symm⟩
                · rw [mem_singleton.mp hv2]; exact Or.inr ⟨b, by simp, hbm2.symm⟩⟩
        · have hM3 : M0.card = 3 := by have := card_le_card (sdiff_subset : R_m ⊆ M0); dsimp only [R_m] at *; omega
          have hsum_gt : 2 * (N0.erase a).card < ∑ m ∈ R_m, (G.neighborFinset m ∩ N0.erase a).card := by
            have h1 : 9 ≤ ∑ m ∈ R_m, (G.neighborFinset m ∩ N0.erase a).card := by
              calc 9 = ∑ _m ∈ R_m, 3 := by rw [sum_const, smul_eq_mul, hR3]
                _ ≤ _ := sum_le_sum fun m hm => by have := hRm_deg m hm; omega
            omega
          have hsum_swap : ∑ m ∈ R_m, (G.neighborFinset m ∩ N0.erase a).card =
              ∑ b ∈ N0.erase a, (G.neighborFinset b ∩ R_m).card := by
            simpa only [G.mem_neighborFinset] using card_bipartite_eq_s6 G R_m (N0.erase a)
          have hex_b : ∃ b ∈ N0.erase a, 3 ≤ (G.neighborFinset b ∩ R_m).card := by
            by_contra hno; push Not at hno
            have hle : ∑ b ∈ N0.erase a, (G.neighborFinset b ∩ R_m).card ≤ 2 * (N0.erase a).card := by
              calc _ ≤ ∑ _b ∈ N0.erase a, 2 := sum_le_sum fun b hb => by have := hno b hb; omega
                _ = 2 * (N0.erase a).card := by rw [sum_const, smul_eq_mul, mul_comm]
            omega
          obtain ⟨b, hbN_er, hb3⟩ := hex_b
          have hbN := (mem_erase.mp hbN_er).2
          have hRm_sub_b : R_m ⊆ G.neighborFinset b := by
            have heq : G.neighborFinset b ∩ R_m = R_m := eq_of_subset_of_card_le inter_subset_right (by omega)
            intro m hm; exact (mem_inter.mp (heq ▸ hm)).1
          refine ⟨{w, a, b}, insert_subset hwC (insert_subset (inter_subset_right haN) (singleton_subset_iff.mpr (inter_subset_right hbN))),
            by have h1 := card_insert_le w ({a, b} : Finset V); have h2 := card_insert_le a ({b} : Finset V); simp at h2; omega,
            (by
              have hc := isConnectedSet_insert_of_adj G (isConnectedSet_pair_s6 G (hN0_cov a haN)) (mem_insert_self _ _) ((hN0_cov b hbN).symm)
              have heq : ({w, a, b} : Finset V) = insert b ({w, a} : Finset V) := by
                ext t; simp only [mem_insert, mem_singleton]; tauto
              rw [heq]; exact hc),
            ⟨a, mem_inter.mpr ⟨by simp, haz⟩⟩, ⟨w, mem_inter.mpr ⟨by simp, hwu⟩⟩,
            fun v hv => by
              rcases hpart_C v hv with rfl | hvN | hvM
              · exact Or.inl (by simp)
              · exact Or.inr ⟨w, by simp, hN0_cov v hvN⟩
              · by_cases hva : G.Adj a v; exact Or.inr ⟨a, by simp, hva⟩
                exact Or.inr ⟨b, by simp, (G.mem_neighborFinset b v).mp (hRm_sub_b (mem_sdiff.mpr ⟨hvM, fun h => hva ((G.mem_neighborFinset a v).mp h)⟩))⟩⟩
    · push Not at hex_a_z
      obtain ⟨az, haz⟩ := hnz_ne
      have hazM : az ∈ M0 := by
        rcases hpart_C az (hnzC haz) with rfl | haN | haM
        · exfalso; exact notMem_empty az (hex_both ▸ mem_inter.mpr ⟨haz, hwu⟩)
        · exact absurd haz (hex_a_z az haN)
        · exact haM
      have haz_degN : 6 - M0.card ≤ (G.neighborFinset az ∩ N0).card := hm_degN az hazM
      have hM0_pos : 0 < M0.card := card_pos.mpr ⟨az, hazM⟩
      by_cases hM1 : M0.card = 1
      · obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset az ∩ N0).card)
        have hbN := (mem_inter.mp hb).2; have hazb := (G.mem_neighborFinset az b).mp (mem_inter.mp hb).1
        have hM0_eq : M0 = {az} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hazM) (by rw [card_singleton, hM1])).symm
        refine ⟨{w, b, az}, insert_subset hwC (insert_subset (inter_subset_right hbN) (singleton_subset_iff.mpr (hnzC haz))),
          by have h1 := card_insert_le w ({b, az} : Finset V); have h2 := card_insert_le b ({az} : Finset V); simp at h2; omega,
          (by
            have hc := isConnectedSet_insert_of_adj G (isConnectedSet_pair_s6 G (hN0_cov b hbN)) (mem_insert_of_mem (mem_singleton_self _)) hazb
            convert hc using 1; ext t; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]),
          ⟨az, mem_inter.mpr ⟨by simp, haz⟩⟩, ⟨w, mem_inter.mpr ⟨by simp, hwu⟩⟩,
          fun v hv => by
            rcases hpart_C v hv with rfl | hvN | hvM
            · exact Or.inl (by simp)
            · exact Or.inr ⟨w, by simp, hN0_cov v hvN⟩
            · rw [hM0_eq, mem_singleton] at hvM; rw [hvM]; exact Or.inl (by simp)⟩
      · by_cases hM2 : M0.card = 2
        · obtain ⟨m, hm⟩ := card_pos.mp (by rw [card_erase_of_mem hazM, hM2]; omega : 0 < (M0.erase az).card)
          have hmM := (mem_erase.mp hm).2
          have hM0_eq : M0 = {az, m} := (eq_of_subset_of_card_le (insert_subset hazM (singleton_subset_iff.mpr hmM))
            (by rw [card_pair (mem_erase.mp hm).1.symm, hM2])).symm
          by_cases hazm : G.Adj az m
          · obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset az ∩ N0).card)
            have hbN := (mem_inter.mp hb).2; have hazb := (G.mem_neighborFinset az b).mp (mem_inter.mp hb).1
            refine ⟨{w, b, az}, insert_subset hwC (insert_subset (inter_subset_right hbN) (singleton_subset_iff.mpr (hnzC haz))),
              by have h1 := card_insert_le w ({b, az} : Finset V); have h2 := card_insert_le b ({az} : Finset V); simp at h2; omega,
              (by
                have hc := isConnectedSet_insert_of_adj G (isConnectedSet_pair_s6 G (hN0_cov b hbN)) (mem_insert_of_mem (mem_singleton_self _)) hazb
                convert hc using 1; ext t; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]),
              ⟨az, mem_inter.mpr ⟨by simp, haz⟩⟩, ⟨w, mem_inter.mpr ⟨by simp, hwu⟩⟩,
              fun v hv => by
                rcases hpart_C v hv with rfl | hvN | hvM
                · exact Or.inl (by simp)
                · exact Or.inr ⟨w, by simp, hN0_cov v hvN⟩
                · rw [hM0_eq] at hvM; rcases mem_insert.mp hvM with rfl | hv2
                  · exact Or.inl (by simp)
                  · rw [mem_singleton.mp hv2]; exact Or.inr ⟨az, by simp, hazm⟩⟩
          · have haz_degN5 : 5 ≤ (G.neighborFinset az ∩ N0).card := by
              have hsub : G.neighborFinset az ∩ C ⊆ G.neighborFinset az ∩ N0 := fun t ht => by
                have htC := (mem_inter.mp ht).2; have haxt := (G.mem_neighborFinset az t).mp (mem_inter.mp ht).1
                rcases hpart_C t htC with hrf | htN | htM
                · rcases hrf.symm with rfl; exfalso; exact (mem_sdiff.mp hazM).2 (mem_inter.mpr ⟨(G.mem_neighborFinset w az).mpr haxt.symm, hnzC haz⟩)
                · exact mem_inter.mpr ⟨(mem_inter.mp ht).1, htN⟩
                · rw [hM0_eq] at htM; rcases mem_insert.mp htM with rfl | ht2
                  · exact absurd haxt G.irrefl
                  · rw [mem_singleton.mp ht2] at haxt; exact absurd haxt hazm
              exact (hdeg5 az (hnzC haz)).trans (card_le_card hsub)
            have hm_degN5 : 5 ≤ (G.neighborFinset m ∩ N0).card := by
              have hsub : G.neighborFinset m ∩ C ⊆ G.neighborFinset m ∩ N0 := fun t ht => by
                have htC := (mem_inter.mp ht).2; have hmt := (G.mem_neighborFinset m t).mp (mem_inter.mp ht).1
                rcases hpart_C t htC with rfl | htN | htM
                · exfalso; exact (mem_sdiff.mp hmM).2 (mem_inter.mpr ⟨(G.mem_neighborFinset t m).mpr hmt.symm, hM0_sub_C hmM⟩)
                · exact mem_inter.mpr ⟨(mem_inter.mp ht).1, htN⟩
                · rw [hM0_eq] at htM; rcases mem_insert.mp htM with rfl | ht2
                  · exact absurd hmt.symm hazm
                  · rw [mem_singleton.mp ht2] at hmt; exact absurd hmt G.irrefl
              exact (hdeg5 m (hM0_sub_C hmM)).trans (card_le_card hsub)
            have hex_b : ((G.neighborFinset az ∩ N0) ∩ (G.neighborFinset m ∩ N0)).Nonempty := by
              rw [← card_pos]; by_contra h0
              have hdj : Disjoint (G.neighborFinset az ∩ N0) (G.neighborFinset m ∩ N0) :=
                Finset.disjoint_left.mpr fun t ht1 ht2 => by exact absurd (Finset.card_pos.mpr ⟨t, mem_inter.mpr ⟨ht1, ht2⟩⟩) h0
              have h1 := card_le_card (union_subset inter_subset_right inter_subset_right :
                (G.neighborFinset az ∩ N0) ∪ (G.neighborFinset m ∩ N0) ⊆ N0)
              rw [card_union_of_disjoint hdj] at h1; omega
            obtain ⟨b, hb⟩ := hex_b
            have hbN := (mem_inter.mp (mem_inter.mp hb).1).2
            have hbaz := (G.mem_neighborFinset az b).mp (mem_inter.mp (mem_inter.mp hb).1).1
            have hbm := (G.mem_neighborFinset m b).mp (mem_inter.mp (mem_inter.mp hb).2).1
            refine ⟨{w, b, az}, insert_subset hwC (insert_subset (inter_subset_right hbN) (singleton_subset_iff.mpr (hnzC haz))),
              by have h1 := card_insert_le w ({b, az} : Finset V); have h2 := card_insert_le b ({az} : Finset V); simp at h2; omega,
              (by
                have hc := isConnectedSet_insert_of_adj G (isConnectedSet_pair_s6 G (hN0_cov b hbN)) (mem_insert_of_mem (mem_singleton_self _)) hbaz
                convert hc using 1; ext t; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]),
              ⟨az, mem_inter.mpr ⟨by simp, haz⟩⟩, ⟨w, mem_inter.mpr ⟨by simp, hwu⟩⟩,
              fun v hv => by
                rcases hpart_C v hv with rfl | hvN | hvM
                · exact Or.inl (by simp)
                · exact Or.inr ⟨w, by simp, hN0_cov v hvN⟩
                · rw [hM0_eq] at hvM; rcases mem_insert.mp hvM with rfl | hv2
                  · exact Or.inl (by simp)
                  · rw [mem_singleton.mp hv2]; exact Or.inr ⟨b, by simp, hbm.symm⟩⟩
        · have hM3 : M0.card = 3 := by omega
          have hN5 : N0.card = 5 := by omega
          obtain ⟨m₁, hm₁, m₂, hm₂, hm₁₂⟩ := one_lt_card.mp (by rw [card_erase_of_mem hazM, hM3]; omega : 1 < (M0.erase az).card)
          have hm₁M := (mem_erase.mp hm₁).2; have hm₂M := (mem_erase.mp hm₂).2
          have hM0_eq : M0 = {az, m₁, m₂} := by
            refine (eq_of_subset_of_card_le (insert_subset hazM (insert_subset hm₁M (singleton_subset_iff.mpr hm₂M))) ?_).symm
            rw [card_insert_of_notMem, card_pair hm₁₂, hM3]; simp [(mem_erase.mp hm₁).1.symm, (mem_erase.mp hm₂).1.symm]
          by_cases haz_both : G.Adj az m₁ ∧ G.Adj az m₂
          · obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset az ∩ N0).card)
            have hbN := (mem_inter.mp hb).2; have hbaz := (G.mem_neighborFinset az b).mp (mem_inter.mp hb).1
            refine ⟨{w, b, az}, insert_subset hwC (insert_subset (inter_subset_right hbN) (singleton_subset_iff.mpr (hnzC haz))),
              by have h1 := card_insert_le w ({b, az} : Finset V); have h2 := card_insert_le b ({az} : Finset V); simp at h2; omega,
              (by
                have hc := isConnectedSet_insert_of_adj G (isConnectedSet_pair_s6 G (hN0_cov b hbN)) (mem_insert_of_mem (mem_singleton_self _)) hbaz
                convert hc using 1; ext t; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]),
              ⟨az, mem_inter.mpr ⟨by simp, haz⟩⟩, ⟨w, mem_inter.mpr ⟨by simp, hwu⟩⟩,
              fun v hv => by
                rcases hpart_C v hv with rfl | hvN | hvM
                · exact Or.inl (by simp)
                · exact Or.inr ⟨w, by simp, hN0_cov v hvN⟩
                · rw [hM0_eq] at hvM; rcases mem_insert.mp hvM with rfl | hv2
                  · exact Or.inl (by simp)
                  · rcases mem_insert.mp hv2 with rfl | hv3
                    · exact Or.inr ⟨az, by simp, haz_both.1⟩
                    · rw [mem_singleton.mp hv3]; exact Or.inr ⟨az, by simp, haz_both.2⟩⟩
          · have hcase_one : ∀ (mx my : V), mx ∈ M0 → my ∈ M0 → mx ≠ my → mx ≠ az → my ≠ az →
                M0 = {az, mx, my} → G.Adj az mx → ¬ G.Adj az my →
                ∃ D ⊆ C, D.card ≤ 3 ∧ IsConnectedSet G D ∧ (D ∩ nz).Nonempty ∧ (D ∩ nu).Nonempty ∧
                  ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
              intro mx my hmxM hmyM hmxy hmxz hmyz hMeq hax hnay
              have haz_N4 : 4 ≤ (G.neighborFinset az ∩ N0).card := by
                have hsub : G.neighborFinset az ∩ C ⊆ insert mx (G.neighborFinset az ∩ N0) := fun t ht => by
                  have htC := (mem_inter.mp ht).2; have haxt := (G.mem_neighborFinset az t).mp (mem_inter.mp ht).1
                  rcases hpart_C t htC with htw | htN | htM
                  · exfalso; exact (mem_sdiff.mp hazM).2 (mem_inter.mpr ⟨(G.mem_neighborFinset w az).mpr (htw ▸ haxt).symm, hnzC haz⟩)
                  · exact mem_insert_of_mem (mem_inter.mpr ⟨(mem_inter.mp ht).1, htN⟩)
                  · rw [hMeq] at htM; rcases mem_insert.mp htM with rfl | ht2
                    · exact absurd haxt G.irrefl
                    · rcases mem_insert.mp ht2 with rfl | ht3; exact mem_insert_self _ _
                      rw [mem_singleton.mp ht3] at haxt; exact absurd haxt hnay
                have h1 := (card_le_card hsub).trans (card_insert_le mx _); have := hdeg5 az (hnzC haz); omega
              have hmy_N4 : 4 ≤ (G.neighborFinset my ∩ N0).card := by
                have hsub : G.neighborFinset my ∩ C ⊆ insert mx (G.neighborFinset my ∩ N0) := fun t ht => by
                  have htC := (mem_inter.mp ht).2; have hyt := (G.mem_neighborFinset my t).mp (mem_inter.mp ht).1
                  rcases hpart_C t htC with htw | htN | htM
                  · exfalso; exact (mem_sdiff.mp hmyM).2 (mem_inter.mpr ⟨(G.mem_neighborFinset w my).mpr (htw ▸ hyt).symm, hM0_sub_C hmyM⟩)
                  · exact mem_insert_of_mem (mem_inter.mpr ⟨(mem_inter.mp ht).1, htN⟩)
                  · rw [hMeq] at htM; rcases mem_insert.mp htM with rfl | ht2
                    · exact absurd hyt.symm hnay
                    · rcases mem_insert.mp ht2 with rfl | ht3; exact mem_insert_self _ _
                      rw [mem_singleton.mp ht3] at hyt; exact absurd hyt G.irrefl
                have h1 := (card_le_card hsub).trans (card_insert_le mx _); have := hdeg5 my (hM0_sub_C hmyM); omega
              have hex_b : ((G.neighborFinset az ∩ N0) ∩ (G.neighborFinset my ∩ N0)).Nonempty := by
                rw [← card_pos]; by_contra h0
                have hdj : Disjoint (G.neighborFinset az ∩ N0) (G.neighborFinset my ∩ N0) :=
                  Finset.disjoint_left.mpr fun t ht1 ht2 => absurd (card_pos.mpr ⟨t, mem_inter.mpr ⟨ht1, ht2⟩⟩) h0
                have h1 := card_le_card (union_subset inter_subset_right inter_subset_right :
                  (G.neighborFinset az ∩ N0) ∪ (G.neighborFinset my ∩ N0) ⊆ N0)
                rw [card_union_of_disjoint hdj] at h1; omega
              obtain ⟨b, hb⟩ := hex_b
              have hbN := (mem_inter.mp (mem_inter.mp hb).1).2
              have hbaz := (G.mem_neighborFinset az b).mp (mem_inter.mp (mem_inter.mp hb).1).1
              have hbmy := (G.mem_neighborFinset my b).mp (mem_inter.mp (mem_inter.mp hb).2).1
              refine ⟨{w, b, az}, insert_subset hwC (insert_subset (inter_subset_right hbN) (singleton_subset_iff.mpr (hnzC haz))),
                by have h1 := card_insert_le w ({b, az} : Finset V); have h2 := card_insert_le b ({az} : Finset V); simp at h2; omega,
                (by
                  have hc := isConnectedSet_insert_of_adj G (isConnectedSet_pair_s6 G (hN0_cov b hbN)) (mem_insert_of_mem (mem_singleton_self _)) hbaz
                  convert hc using 1; ext t; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]),
                ⟨az, mem_inter.mpr ⟨by simp, haz⟩⟩, ⟨w, mem_inter.mpr ⟨by simp, hwu⟩⟩,
                fun v hv => by
                  rcases hpart_C v hv with rfl | hvN | hvM
                  · exact Or.inl (by simp)
                  · exact Or.inr ⟨w, by simp, hN0_cov v hvN⟩
                  · rw [hMeq] at hvM; rcases mem_insert.mp hvM with rfl | hv2
                    · exact Or.inl (by simp)
                    · rcases mem_insert.mp hv2 with rfl | hv3
                      · exact Or.inr ⟨az, by simp, hax⟩
                      · rw [mem_singleton.mp hv3]; exact Or.inr ⟨b, by simp, hbmy.symm⟩⟩
            by_cases haz1 : G.Adj az m₁
            · exact hcase_one m₁ m₂ hm₁M hm₂M hm₁₂ (mem_erase.mp hm₁).1 (mem_erase.mp hm₂).1 hM0_eq haz1 (fun h => haz_both ⟨haz1, h⟩)
            · by_cases haz2 : G.Adj az m₂
              · exact hcase_one m₂ m₁ hm₂M hm₁M hm₁₂.symm (mem_erase.mp hm₂).1 (mem_erase.mp hm₁).1
                  (by rw [hM0_eq]; ext t; simp only [mem_insert, mem_singleton]; tauto) haz2 haz1
              · have haz_N5 : (G.neighborFinset az ∩ N0).card = 5 := by
                  have hsub : G.neighborFinset az ∩ C ⊆ G.neighborFinset az ∩ N0 := fun t ht => by
                    have htC := (mem_inter.mp ht).2; have haxt := (G.mem_neighborFinset az t).mp (mem_inter.mp ht).1
                    rcases hpart_C t htC with htw | htN | htM
                    · exfalso; exact (mem_sdiff.mp hazM).2 (mem_inter.mpr ⟨(G.mem_neighborFinset w az).mpr (htw ▸ haxt).symm, hnzC haz⟩)
                    · exact mem_inter.mpr ⟨(mem_inter.mp ht).1, htN⟩
                    · rw [hM0_eq] at htM; rcases mem_insert.mp htM with rfl | ht2
                      · exact absurd haxt G.irrefl
                      · rcases mem_insert.mp ht2 with rfl | ht3; exact absurd haxt haz1
                        rw [mem_singleton.mp ht3] at haxt; exact absurd haxt haz2
                  have h1 := card_le_card hsub; have h2 := card_le_card (inter_subset_right : G.neighborFinset az ∩ N0 ⊆ N0)
                  have := hdeg5 az (hnzC haz); have := hN5; omega
                have hN_sub_az : N0 ⊆ G.neighborFinset az := fun t ht =>
                  (mem_inter.mp ((eq_of_subset_of_card_le inter_subset_right (by rw [haz_N5, hN5]) : G.neighborFinset az ∩ N0 = N0) ▸ ht)).1
                have hm1_N4 : 4 ≤ (G.neighborFinset m₁ ∩ N0).card := by
                  have hsub : G.neighborFinset m₁ ∩ C ⊆ insert m₂ (G.neighborFinset m₁ ∩ N0) := fun t ht => by
                    have htC := (mem_inter.mp ht).2; have h1t := (G.mem_neighborFinset m₁ t).mp (mem_inter.mp ht).1
                    rcases hpart_C t htC with htw | htN | htM
                    · exfalso; exact (mem_sdiff.mp hm₁M).2 (mem_inter.mpr ⟨(G.mem_neighborFinset w m₁).mpr (htw ▸ h1t).symm, hM0_sub_C hm₁M⟩)
                    · exact mem_insert_of_mem (mem_inter.mpr ⟨(mem_inter.mp ht).1, htN⟩)
                    · rw [hM0_eq] at htM; rcases mem_insert.mp htM with rfl | ht2
                      · exact absurd h1t.symm haz1
                      · rcases mem_insert.mp ht2 with rfl | ht3; exact absurd h1t G.irrefl
                        rw [mem_singleton.mp ht3]; exact mem_insert_self _ _
                  have h1 := (card_le_card hsub).trans (card_insert_le m₂ _); have := hdeg5 m₁ (hM0_sub_C hm₁M); omega
                have hm2_N4 : 4 ≤ (G.neighborFinset m₂ ∩ N0).card := by
                  have hsub : G.neighborFinset m₂ ∩ C ⊆ insert m₁ (G.neighborFinset m₂ ∩ N0) := fun t ht => by
                    have htC := (mem_inter.mp ht).2; have h2t := (G.mem_neighborFinset m₂ t).mp (mem_inter.mp ht).1
                    rcases hpart_C t htC with htw | htN | htM
                    · exfalso; exact (mem_sdiff.mp hm₂M).2 (mem_inter.mpr ⟨(G.mem_neighborFinset w m₂).mpr (htw ▸ h2t).symm, hM0_sub_C hm₂M⟩)
                    · exact mem_insert_of_mem (mem_inter.mpr ⟨(mem_inter.mp ht).1, htN⟩)
                    · rw [hM0_eq] at htM; rcases mem_insert.mp htM with rfl | ht2
                      · exact absurd h2t.symm haz2
                      · rcases mem_insert.mp ht2 with rfl | ht3; exact mem_insert_self _ _
                        rw [mem_singleton.mp ht3] at h2t; exact absurd h2t G.irrefl
                  have h1 := (card_le_card hsub).trans (card_insert_le m₁ _); have := hdeg5 m₂ (hM0_sub_C hm₂M); omega
                have hex_b : ((G.neighborFinset m₁ ∩ N0) ∩ (G.neighborFinset m₂ ∩ N0)).Nonempty := by
                  rw [← card_pos]; by_contra h0
                  have hdj : Disjoint (G.neighborFinset m₁ ∩ N0) (G.neighborFinset m₂ ∩ N0) :=
                    Finset.disjoint_left.mpr fun t ht1 ht2 => absurd (card_pos.mpr ⟨t, mem_inter.mpr ⟨ht1, ht2⟩⟩) h0
                  have h1 := card_le_card (union_subset inter_subset_right inter_subset_right :
                    (G.neighborFinset m₁ ∩ N0) ∪ (G.neighborFinset m₂ ∩ N0) ⊆ N0)
                  rw [card_union_of_disjoint hdj] at h1; have := hN5; omega
                obtain ⟨b, hb⟩ := hex_b
                have hbN := (mem_inter.mp (mem_inter.mp hb).1).2
                have hbm1 := (G.mem_neighborFinset m₁ b).mp (mem_inter.mp (mem_inter.mp hb).1).1
                have hbm2 := (G.mem_neighborFinset m₂ b).mp (mem_inter.mp (mem_inter.mp hb).2).1
                have hbaz : G.Adj b az := ((G.mem_neighborFinset az b).mp (hN_sub_az hbN)).symm
                refine ⟨{w, b, az}, insert_subset hwC (insert_subset (inter_subset_right hbN) (singleton_subset_iff.mpr (hnzC haz))),
                  by have h1 := card_insert_le w ({b, az} : Finset V); have h2 := card_insert_le b ({az} : Finset V); simp at h2; omega,
                  (by
                    have hc := isConnectedSet_insert_of_adj G (isConnectedSet_pair_s6 G (hN0_cov b hbN)) (mem_insert_of_mem (mem_singleton_self _)) hbaz.symm
                    convert hc using 1; ext t; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]),
                  ⟨az, mem_inter.mpr ⟨by simp, haz⟩⟩, ⟨w, mem_inter.mpr ⟨by simp, hwu⟩⟩,
                  fun v hv => by
                    rcases hpart_C v hv with rfl | hvN | hvM
                    · exact Or.inl (by simp)
                    · exact Or.inr ⟨w, by simp, hN0_cov v hvN⟩
                    · rw [hM0_eq] at hvM; rcases mem_insert.mp hvM with rfl | hv2
                      · exact Or.inl (by simp)
                      · rcases mem_insert.mp hv2 with rfl | hv3
                        · exact Or.inr ⟨b, by simp, hbm1.symm⟩
                        · rw [mem_singleton.mp hv3]; exact Or.inr ⟨b, by simp, hbm2.symm⟩⟩

lemma conn_dom_deg5_10_12 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hCconn : (G.induce (C : Set V)).Connected) (w0 : V) (hw0 : w0 ∈ C)
    (hC10 : 10 ≤ C.card) (hC12 : C.card ≤ 12)
    (hdeg4 : ∀ v ∈ C, 4 ≤ (G.neighborFinset v ∩ C).card)
    (hdegw : 5 ≤ (G.neighborFinset w0 ∩ C).card) :
    ∃ D ⊆ C, w0 ∈ D ∧ D.card ≤ C.card - 7 ∧ IsConnectedSet G D ∧
      ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
  let N0 := G.neighborFinset w0 ∩ C
  let M0 := (C.erase w0) \ N0
  have hN0_sub : N0 ⊆ C.erase w0 := fun x hx =>
    mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset w0 x).mp (mem_inter.mp hx).1)).symm, (mem_inter.mp hx).2⟩
  have hM0_card : M0.card + N0.card = C.card - 1 := by
    have h1 : M0.card = (C.erase w0).card - N0.card := by dsimp only [M0]; rw [card_sdiff, inter_eq_left.mpr hN0_sub]
    have h2 : (C.erase w0).card = C.card - 1 := card_erase_of_mem hw0
    have h3 : N0.card ≤ (C.erase w0).card := card_le_card hN0_sub
    omega
  have hM0_sub_C : M0 ⊆ C := fun m hm => (mem_erase.mp (mem_sdiff.mp hm).1).2
  have hpart_C : ∀ v ∈ C, v = w0 ∨ v ∈ N0 ∨ v ∈ M0 := fun v hv => by
    by_cases hvw : v = w0; exact Or.inl hvw
    by_cases hvN : v ∈ N0; exact Or.inr (Or.inl hvN)
    exact Or.inr (Or.inr (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvw, hv⟩, hvN⟩))
  have hN0_cov : ∀ v ∈ N0, G.Adj w0 v := fun v hv => (G.mem_neighborFinset w0 v).mp (mem_inter.mp hv).1
  by_cases hM_le : M0.card ≤ C.card - 8
  · obtain ⟨D, hDC, hw0D, hDc, hDconn, hDdom⟩ := extend_cds_s6 G C hCconn w0 hw0 M0.card {w0}
      (singleton_subset_iff.mpr hw0) (mem_singleton_self _) (isConnectedSet_singleton G w0) (by
        have hsub : C.filter (fun v => v ∉ ({w0} : Finset V) ∧ ∀ d ∈ ({w0} : Finset V), ¬ G.Adj d v) ⊆ M0 := by
          intro v hv
          have hvC := (mem_filter.mp hv).1; have hvne := (mem_filter.mp hv).2.1; have hvno := (mem_filter.mp hv).2.2
          exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hvne (h ▸ mem_singleton_self _), hvC⟩,
            fun hvN => hvno w0 (mem_singleton_self _) ((G.mem_neighborFinset w0 v).mp (mem_inter.mp hvN).1)⟩
        exact card_le_card hsub)
    exact ⟨D, hDC, hw0D, by rw [card_singleton] at hDc; omega, hDconn, hDdom⟩
  · have hM_ge : C.card - 7 ≤ M0.card := by have := hdegw; dsimp only [N0] at *; omega
    have hM_le6 : M0.card ≤ C.card - 6 := by have := hdegw; dsimp only [N0] at *; omega
    have hfinish_D : ∀ D : Finset V, D ⊆ C → w0 ∈ D → IsConnectedSet G D →
        (∀ v ∈ N0, v ∈ D ∨ ∃ d ∈ D, G.Adj d v) →
        ∀ covM : Finset V, covM ⊆ M0 → D.card + (M0.card - covM.card) ≤ C.card - 7 →
          (∀ m ∈ covM, m ∈ D ∨ ∃ d ∈ D, G.Adj d m) →
        ∃ D' ⊆ C, w0 ∈ D' ∧ D'.card ≤ C.card - 7 ∧
          IsConnectedSet G D' ∧ ∀ v ∈ C, v ∈ D' ∨ ∃ d ∈ D', G.Adj d v := by
      intro D hDC hw0D hDconn hN0cov covM hcovM_sub hbud hcovM
      have hU_sub : C.filter (fun v => v ∉ D ∧ ∀ d ∈ D, ¬ G.Adj d v) ⊆ M0 \ covM := fun v hv => by
        have hvC := (mem_filter.mp hv).1; have hvND := (mem_filter.mp hv).2.1; have hvNo := (mem_filter.mp hv).2.2
        rcases hpart_C v hvC with rfl | hvN | hvM
        · exact absurd hw0D hvND
        · exfalso; rcases hN0cov v hvN with h | ⟨d, hdD, hdv⟩; exact hvND h; exact hvNo d hdD hdv
        · refine mem_sdiff.mpr ⟨hvM, fun hmc => ?_⟩
          rcases hcovM v hmc with h | ⟨d, hdD, hdv⟩; exact hvND h; exact hvNo d hdD hdv
      have hU_le : (C.filter (fun v => v ∉ D ∧ ∀ d ∈ D, ¬ G.Adj d v)).card ≤ M0.card - covM.card := by
        have h1 := card_le_card hU_sub
        have h2 : (M0 \ covM).card = M0.card - covM.card := by rw [card_sdiff, inter_eq_left.mpr hcovM_sub]
        omega
      obtain ⟨D', hD'C, hw0D', hD'c, hD'conn, hD'dom⟩ := extend_cds_s6 G C hCconn w0 hw0 _ D hDC hw0D hDconn hU_le
      exact ⟨D', hD'C, hw0D', by omega, hD'conn, hD'dom⟩
    let Sreach := M0.filter (fun m => ∃ a ∈ N0, G.Adj a m)
    by_cases hM_eq7 : M0.card = C.card - 7
    · have hN6 : N0.card = 6 := by omega
      by_cases hc1 : ∃ a ∈ N0, 2 ≤ (G.neighborFinset a ∩ M0).card
      · obtain ⟨a, haN, ha2⟩ := hc1
        refine hfinish_D {w0, a} (insert_subset hw0 (singleton_subset_iff.mpr (inter_subset_right haN)))
          (mem_insert_self _ _) (isConnectedSet_pair_s6 G (hN0_cov a haN))
          (fun v hv => Or.inr ⟨w0, mem_insert_self _ _, hN0_cov v hv⟩)
          (G.neighborFinset a ∩ M0) inter_subset_right
          (by have := card_insert_le w0 ({a} : Finset V); simp at this; omega)
          (fun m hm => Or.inr ⟨a, mem_insert_of_mem (mem_singleton_self _), (G.mem_neighborFinset a m).mp (mem_inter.mp hm).1⟩)
      · push Not at hc1
        by_cases hfar : (M0 \ Sreach).Nonempty
        · let Cov0 := insert w0 (N0 ∪ Sreach)
          have hCov0_sub : Cov0 ⊆ C := insert_subset hw0 (union_subset inter_subset_right
            (fun m hm => hM0_sub_C (mem_filter.mp hm).1))
          obtain ⟨x₀, hx₀far⟩ := hfar
          have hx₀M := (mem_sdiff.mp hx₀far).1
          have hx₀NCov : x₀ ∉ Cov0 := fun h => by
            rcases mem_insert.mp h with h1 | h2
            · exact (mem_erase.mp (mem_sdiff.mp hx₀M).1).1 h1
            · rcases mem_union.mp h2 with hN | hS
              · exact (mem_sdiff.mp hx₀M).2 hN
              · exact (mem_sdiff.mp hx₀far).2 hS
          obtain ⟨y, hyCov, x, hxC, hxNCov, hyx⟩ :=
            exists_edge_leaving_sub_s6 G C Cov0 hCconn hCov0_sub (mem_insert_self _ _) (hM0_sub_C hx₀M) hx₀NCov
          have hx_ne_w : x ≠ w0 := fun h => hxNCov (h ▸ mem_insert_self _ _)
          have hx_nN : x ∉ N0 := fun h => hxNCov (mem_insert_of_mem (mem_union_left _ h))
          have hxM : x ∈ M0 := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hx_ne_w, hxC⟩, hx_nN⟩
          have hx_nS : x ∉ Sreach := fun h => hxNCov (mem_insert_of_mem (mem_union_right _ h))
          have hyS : y ∈ Sreach := by
            rcases mem_insert.mp hyCov with hrf | hy2
            · rcases hrf.symm with rfl; exact absurd ((G.mem_neighborFinset w0 x).mpr hyx) fun h => hx_nN (mem_inter.mpr ⟨h, hxC⟩)
            · rcases mem_union.mp hy2 with hyN | hyS
              · exact absurd (mem_filter.mpr ⟨hxM, y, hyN, hyx⟩) hx_nS
              · exact hyS
          obtain ⟨a, haN, hay⟩ := (mem_filter.mp hyS).2
          have hx_sub : G.neighborFinset x ∩ C ⊆ G.neighborFinset x ∩ M0 := fun t ht => by
            have htC := (mem_inter.mp ht).2; have hxt := (G.mem_neighborFinset x t).mp (mem_inter.mp ht).1
            rcases hpart_C t htC with hrf | htN | htM
            · rcases hrf.symm with rfl; exact absurd ((G.mem_neighborFinset w0 x).mpr hxt.symm) fun h => hx_nN (mem_inter.mpr ⟨h, hxC⟩)
            · exact absurd (mem_filter.mpr ⟨hxM, t, htN, hxt.symm⟩) hx_nS
            · exact mem_inter.mpr ⟨(mem_inter.mp ht).1, htM⟩
          have hx_M0_ge4 : 4 ≤ (G.neighborFinset x ∩ M0).card := (hdeg4 x hxC).trans (card_le_card hx_sub)
          have hx_n_self : x ∉ G.neighborFinset x ∩ M0 := fun h => G.irrefl ((G.mem_neighborFinset x x).mp (mem_inter.mp h).1)
          have hx5 : 5 ≤ (insert x (G.neighborFinset x ∩ M0)).card := by rw [card_insert_of_notMem hx_n_self]; omega
          have h5_le : (insert x (G.neighborFinset x ∩ M0)).card ≤ M0.card := card_le_card (insert_subset hxM inter_subset_right)
          have hC12 : C.card = 12 := by omega
          have hDc : ({w0, a, y, x} : Finset V).card ≤ 4 := by
            have h1 := card_insert_le w0 ({a, y, x} : Finset V); have h2 := card_insert_le a ({y, x} : Finset V)
            have h3 := card_insert_le y ({x} : Finset V); simp at h3; omega
          have hDconn : IsConnectedSet G ({w0, a, y, x} : Finset V) := by
            have hc := isConnectedSet_insert_of_adj G
              (isConnectedSet_insert_of_adj G (isConnectedSet_pair_s6 G (hN0_cov a haN)) (mem_insert_of_mem (mem_singleton_self _)) hay.symm)
              (mem_insert_self y _) hyx.symm
            convert hc using 1; ext t; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]
          refine hfinish_D {w0, a, y, x}
            (insert_subset hw0 (insert_subset (inter_subset_right haN) (insert_subset (hM0_sub_C (mem_filter.mp hyS).1) (singleton_subset_iff.mpr hxC))))
            (mem_insert_self _ _) hDconn
            (fun v hv => Or.inr ⟨w0, mem_insert_self _ _, hN0_cov v hv⟩)
            (insert x (G.neighborFinset x ∩ M0)) (insert_subset hxM inter_subset_right) (by omega) (fun m hm => by
              rcases mem_insert.mp hm with rfl | hm'; exact Or.inl (by simp)
              exact Or.inr ⟨x, by simp, (G.mem_neighborFinset x m).mp (mem_inter.mp hm').1⟩)
        · push Not at hfar
          have hSreach_eq : Sreach = M0 := eq_of_subset_of_card_le (filter_subset _ _) (card_le_card (sdiff_eq_empty_iff_subset.mp hfar))
          by_cases hc3 : ∃ x ∈ Sreach, 3 ≤ (insert x (G.neighborFinset x ∩ M0)).card
          · obtain ⟨x, hxS, hx3⟩ := hc3
            have hxM := (mem_filter.mp hxS).1; obtain ⟨a, haN, hax⟩ := (mem_filter.mp hxS).2
            have hDc : ({w0, a, x} : Finset V).card ≤ 3 := by
              have h1 := card_insert_le w0 ({a, x} : Finset V); have h2 := card_insert_le a ({x} : Finset V); simp at h2; omega
            have hDconn : IsConnectedSet G ({w0, a, x} : Finset V) := by
              have hc := isConnectedSet_insert_of_adj G (isConnectedSet_pair_s6 G (hN0_cov a haN)) (mem_insert_of_mem (mem_singleton_self _)) hax.symm
              convert hc using 1; ext t; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]
            refine hfinish_D {w0, a, x}
              (insert_subset hw0 (insert_subset (inter_subset_right haN) (singleton_subset_iff.mpr (hM0_sub_C hxM))))
              (mem_insert_self _ _) hDconn
              (fun v hv => Or.inr ⟨w0, mem_insert_self _ _, hN0_cov v hv⟩)
              (insert x (G.neighborFinset x ∩ M0)) (insert_subset hxM inter_subset_right) (by omega) (fun m hm => by
                rcases mem_insert.mp hm with rfl | hm'; exact Or.inl (by simp)
                exact Or.inr ⟨x, by simp, (G.mem_neighborFinset x m).mp (mem_inter.mp hm').1⟩)
          · push Not at hc3
            have hm_degN3 : ∀ m ∈ M0, 3 ≤ (G.neighborFinset m ∩ N0).card := fun m hmM => by
              have hsub : G.neighborFinset m ∩ C ⊆ (G.neighborFinset m ∩ M0) ∪ (G.neighborFinset m ∩ N0) := fun t ht => by
                have htC := (mem_inter.mp ht).2; have hmt := (G.mem_neighborFinset m t).mp (mem_inter.mp ht).1
                rcases hpart_C t htC with hrf | htN | htM
                · rcases hrf.symm with rfl; exfalso; exact (mem_sdiff.mp hmM).2 (mem_inter.mpr ⟨(G.mem_neighborFinset w0 m).mpr hmt.symm, hM0_sub_C hmM⟩)
                · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htN⟩)
                · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htM⟩)
              have hmS : m ∈ Sreach := hSreach_eq ▸ hmM
              have hm_n : m ∉ G.neighborFinset m ∩ M0 := fun h => G.irrefl ((G.mem_neighborFinset m m).mp (mem_inter.mp h).1)
              have h3 := hc3 m hmS; rw [card_insert_of_notMem hm_n] at h3
              have h1 := (card_le_card hsub).trans (card_union_le _ _); have := hdeg4 m (hM0_sub_C hmM); omega
            have hsum_eq : ∑ a ∈ N0, (G.neighborFinset a ∩ M0).card = ∑ m ∈ M0, (G.neighborFinset m ∩ N0).card :=
              card_bipartite_eq_s6 G N0 M0
            have hsum_le6 : ∑ a ∈ N0, (G.neighborFinset a ∩ M0).card ≤ 6 := by
              calc _ ≤ ∑ _a ∈ N0, 1 := sum_le_sum fun a ha => by have := hc1 a ha; omega
                _ = 6 := by simp [hN6]
            have hsum_ge9 : 9 ≤ ∑ m ∈ M0, (G.neighborFinset m ∩ N0).card := by
              calc 9 ≤ M0.card * 3 := by omega
                _ = ∑ _m ∈ M0, 3 := by rw [sum_const, smul_eq_mul]
                _ ≤ _ := sum_le_sum hm_degN3
            omega
    · have hM_eq6 : M0.card = C.card - 6 := by omega
      have hN5 : N0.card = 5 := by omega
      by_cases hc1 : ∃ a ∈ N0, 3 ≤ (G.neighborFinset a ∩ M0).card
      · obtain ⟨a, haN, ha3⟩ := hc1
        refine hfinish_D {w0, a} (insert_subset hw0 (singleton_subset_iff.mpr (inter_subset_right haN)))
          (mem_insert_self _ _) (isConnectedSet_pair_s6 G (hN0_cov a haN))
          (fun v hv => Or.inr ⟨w0, mem_insert_self _ _, hN0_cov v hv⟩)
          (G.neighborFinset a ∩ M0) inter_subset_right
          (by have := card_insert_le w0 ({a} : Finset V); simp at this; omega)
          (fun m hm => Or.inr ⟨a, mem_insert_of_mem (mem_singleton_self _), (G.mem_neighborFinset a m).mp (mem_inter.mp hm).1⟩)
      · push Not at hc1
        by_cases hc3 : ∃ x ∈ Sreach, 4 ≤ (insert x (G.neighborFinset x ∩ M0)).card
        · obtain ⟨x, hxS, hx4⟩ := hc3
          have hxM := (mem_filter.mp hxS).1; obtain ⟨a, haN, hax⟩ := (mem_filter.mp hxS).2
          have hDc : ({w0, a, x} : Finset V).card ≤ 3 := by
            have h1 := card_insert_le w0 ({a, x} : Finset V); have h2 := card_insert_le a ({x} : Finset V); simp at h2; omega
          have hDconn : IsConnectedSet G ({w0, a, x} : Finset V) := by
            have hc := isConnectedSet_insert_of_adj G (isConnectedSet_pair_s6 G (hN0_cov a haN)) (mem_insert_of_mem (mem_singleton_self _)) hax.symm
            convert hc using 1; ext t; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]
          refine hfinish_D {w0, a, x}
            (insert_subset hw0 (insert_subset (inter_subset_right haN) (singleton_subset_iff.mpr (hM0_sub_C hxM))))
            (mem_insert_self _ _) hDconn
            (fun v hv => Or.inr ⟨w0, mem_insert_self _ _, hN0_cov v hv⟩)
            (insert x (G.neighborFinset x ∩ M0)) (insert_subset hxM inter_subset_right) (by omega) (fun m hm => by
              rcases mem_insert.mp hm with rfl | hm'; exact Or.inl (by simp)
              exact Or.inr ⟨x, by simp, (G.mem_neighborFinset x m).mp (mem_inter.mp hm').1⟩)
        · push Not at hc3
          by_cases hfar : (M0 \ Sreach).Nonempty
          · let Cov0 := insert w0 (N0 ∪ Sreach)
            have hCov0_sub : Cov0 ⊆ C := insert_subset hw0 (union_subset inter_subset_right
              (fun m hm => hM0_sub_C (mem_filter.mp hm).1))
            obtain ⟨x₀, hx₀far⟩ := hfar
            have hx₀M := (mem_sdiff.mp hx₀far).1
            have hx₀NCov : x₀ ∉ Cov0 := fun h => by
              rcases mem_insert.mp h with h1 | h2
              · exact (mem_erase.mp (mem_sdiff.mp hx₀M).1).1 h1
              · rcases mem_union.mp h2 with hN | hS
                · exact (mem_sdiff.mp hx₀M).2 hN
                · exact (mem_sdiff.mp hx₀far).2 hS
            obtain ⟨y, hyCov, x, hxC, hxNCov, hyx⟩ :=
              exists_edge_leaving_sub_s6 G C Cov0 hCconn hCov0_sub (mem_insert_self _ _) (hM0_sub_C hx₀M) hx₀NCov
            have hx_ne_w : x ≠ w0 := fun h => hxNCov (h ▸ mem_insert_self _ _)
            have hx_nN : x ∉ N0 := fun h => hxNCov (mem_insert_of_mem (mem_union_left _ h))
            have hxM : x ∈ M0 := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hx_ne_w, hxC⟩, hx_nN⟩
            have hx_nS : x ∉ Sreach := fun h => hxNCov (mem_insert_of_mem (mem_union_right _ h))
            have hyS : y ∈ Sreach := by
              rcases mem_insert.mp hyCov with hrf | hy2
              · rcases hrf.symm with rfl; exact absurd ((G.mem_neighborFinset w0 x).mpr hyx) fun h => hx_nN (mem_inter.mpr ⟨h, hxC⟩)
              · rcases mem_union.mp hy2 with hyN | hyS
                · exact absurd (mem_filter.mpr ⟨hxM, y, hyN, hyx⟩) hx_nS
                · exact hyS
            obtain ⟨a, haN, hay⟩ := (mem_filter.mp hyS).2
            have hx_sub : G.neighborFinset x ∩ C ⊆ G.neighborFinset x ∩ M0 := fun t ht => by
              have htC := (mem_inter.mp ht).2; have hxt := (G.mem_neighborFinset x t).mp (mem_inter.mp ht).1
              rcases hpart_C t htC with hrf | htN | htM
              · rcases hrf.symm with rfl; exact absurd ((G.mem_neighborFinset w0 x).mpr hxt.symm) fun h => hx_nN (mem_inter.mpr ⟨h, hxC⟩)
              · exact absurd (mem_filter.mpr ⟨hxM, t, htN, hxt.symm⟩) hx_nS
              · exact mem_inter.mpr ⟨(mem_inter.mp ht).1, htM⟩
            have hx_M0_ge4 : 4 ≤ (G.neighborFinset x ∩ M0).card := (hdeg4 x hxC).trans (card_le_card hx_sub)
            have hx_n_self : x ∉ G.neighborFinset x ∩ M0 := fun h => G.irrefl ((G.mem_neighborFinset x x).mp (mem_inter.mp h).1)
            have hx5 : 5 ≤ (insert x (G.neighborFinset x ∩ M0)).card := by rw [card_insert_of_notMem hx_n_self]; omega
            have h5_le : (insert x (G.neighborFinset x ∩ M0)).card ≤ M0.card := card_le_card (insert_subset hxM inter_subset_right)
            have hDc : ({w0, a, y, x} : Finset V).card ≤ 4 := by
              have h1 := card_insert_le w0 ({a, y, x} : Finset V); have h2 := card_insert_le a ({y, x} : Finset V)
              have h3 := card_insert_le y ({x} : Finset V); simp at h3; omega
            have hDconn : IsConnectedSet G ({w0, a, y, x} : Finset V) := by
              have hc := isConnectedSet_insert_of_adj G
                (isConnectedSet_insert_of_adj G
                  (isConnectedSet_pair_s6 G (hN0_cov a haN))
                  (mem_insert_of_mem (mem_singleton_self _)) hay.symm)
                (mem_insert_self y _) hyx.symm
              convert hc using 1; ext t; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]
            refine hfinish_D {w0, a, y, x}
              (insert_subset hw0 (insert_subset (inter_subset_right haN) (insert_subset (hM0_sub_C (mem_filter.mp hyS).1) (singleton_subset_iff.mpr hxC))))
              (mem_insert_self _ _) hDconn
              (fun v hv => Or.inr ⟨w0, mem_insert_self _ _, hN0_cov v hv⟩)
              (insert x (G.neighborFinset x ∩ M0)) (insert_subset hxM inter_subset_right) (by omega) (fun m hm => by
                rcases mem_insert.mp hm with rfl | hm'; exact Or.inl (by simp)
                exact Or.inr ⟨x, by simp, (G.mem_neighborFinset x m).mp (mem_inter.mp hm').1⟩)
          · push Not at hfar
            have hSreach_eq : Sreach = M0 := eq_of_subset_of_card_le (filter_subset _ _) (card_le_card (sdiff_eq_empty_iff_subset.mp hfar))
            have hm_degN2 : ∀ m ∈ M0, 2 ≤ (G.neighborFinset m ∩ N0).card := fun m hmM => by
              have hsub : G.neighborFinset m ∩ C ⊆ (G.neighborFinset m ∩ M0) ∪ (G.neighborFinset m ∩ N0) := fun t ht => by
                have htC := (mem_inter.mp ht).2; have hmt := (G.mem_neighborFinset m t).mp (mem_inter.mp ht).1
                rcases hpart_C t htC with hrf | htN | htM
                · rcases hrf.symm with rfl; exfalso; exact (mem_sdiff.mp hmM).2 (mem_inter.mpr ⟨(G.mem_neighborFinset w0 m).mpr hmt.symm, hM0_sub_C hmM⟩)
                · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htN⟩)
                · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htM⟩)
              have hmS : m ∈ Sreach := hSreach_eq ▸ hmM
              have hm_n : m ∉ G.neighborFinset m ∩ M0 := fun h => G.irrefl ((G.mem_neighborFinset m m).mp (mem_inter.mp h).1)
              have h3 := hc3 m hmS; rw [card_insert_of_notMem hm_n] at h3
              have h1 := (card_le_card hsub).trans (card_union_le _ _); have := hdeg4 m (hM0_sub_C hmM); omega
            have hsum_eq : ∑ a ∈ N0, (G.neighborFinset a ∩ M0).card = ∑ m ∈ M0, (G.neighborFinset m ∩ N0).card :=
              card_bipartite_eq_s6 G N0 M0
            have hsum_le10 : ∑ a ∈ N0, (G.neighborFinset a ∩ M0).card ≤ 10 := by
              calc _ ≤ ∑ _a ∈ N0, 2 := sum_le_sum fun a ha => by have := hc1 a ha; omega
                _ = 10 := by simp [hN5]
            have hsum_ge : 2 * M0.card ≤ ∑ m ∈ M0, (G.neighborFinset m ∩ N0).card := by
              calc 2 * M0.card = ∑ _m ∈ M0, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
                _ ≤ _ := sum_le_sum hm_degN2
            have hM45 : M0.card = 4 ∨ M0.card = 5 := by omega
            rcases hM45 with hM4 | hM5
            · have hC10 : C.card = 10 := by omega
              by_cases hex_cov2 : ∃ a₁ ∈ N0, ∃ a₂ ∈ N0, ∀ m ∈ M0, G.Adj a₁ m ∨ G.Adj a₂ m
              · obtain ⟨a₁, ha₁N, a₂, ha₂N, hcov⟩ := hex_cov2
                refine ⟨{w0, a₁, a₂},
                  insert_subset hw0 (insert_subset (inter_subset_right ha₁N) (singleton_subset_iff.mpr (inter_subset_right ha₂N))),
                  by simp, by have h1 := card_insert_le w0 ({a₁, a₂} : Finset V); have h2 := card_insert_le a₁ ({a₂} : Finset V); simp at h2; omega,
                  (by
                    have hc := isConnectedSet_insert_of_adj G (isConnectedSet_pair_s6 G (hN0_cov a₁ ha₁N)) (mem_insert_self _ _) ((hN0_cov a₂ ha₂N).symm)
                    have heq : ({w0, a₁, a₂} : Finset V) = insert a₂ ({w0, a₁} : Finset V) := by
                      ext t; simp only [mem_insert, mem_singleton]; tauto
                    rw [heq]; exact hc),
                  fun v hv => by
                    rcases hpart_C v hv with rfl | hvN | hvM
                    · exact Or.inl (by simp)
                    · exact Or.inr ⟨w0, by simp, hN0_cov v hvN⟩
                    · rcases hcov v hvM with h1 | h2
                      · exact Or.inr ⟨a₁, by simp, h1⟩
                      · exact Or.inr ⟨a₂, by simp, h2⟩⟩
              · by_cases hex_am : ∃ a ∈ N0, ∃ m ∈ M0, G.Adj a m ∧ ∀ m' ∈ M0, m' = m ∨ G.Adj a m' ∨ G.Adj m m'
                · obtain ⟨a, haN, m, hmM, ham, hcov⟩ := hex_am
                  refine ⟨{w0, a, m},
                    insert_subset hw0 (insert_subset (inter_subset_right haN) (singleton_subset_iff.mpr (hM0_sub_C hmM))),
                    by simp, by have h1 := card_insert_le w0 ({a, m} : Finset V); have h2 := card_insert_le a ({m} : Finset V); simp at h2; omega,
                    (by
                      have hc := isConnectedSet_insert_of_adj G (isConnectedSet_pair_s6 G (hN0_cov a haN)) (mem_insert_of_mem (mem_singleton_self _)) ham.symm
                      have heq : ({w0, a, m} : Finset V) = insert m ({w0, a} : Finset V) := by
                        ext t; simp only [mem_insert, mem_singleton]; tauto
                      rw [heq]; exact hc),
                    fun v hv => by
                      rcases hpart_C v hv with rfl | hvN | hvM
                      · exact Or.inl (by simp)
                      · exact Or.inr ⟨w0, by simp, hN0_cov v hvN⟩
                      · rcases hcov v hvM with rfl | h1 | h2
                        · exact Or.inl (by simp)
                        · exact Or.inr ⟨a, by simp, h1⟩
                        · exact Or.inr ⟨m, by simp, h2⟩⟩
                · exfalso
                  let S2 := N0.filter (fun a => (G.neighborFinset a ∩ M0).card = 2)
                  have hS2_ge3 : 3 ≤ S2.card := by
                    have hsp := sum_sdiff (filter_subset (fun a => (G.neighborFinset a ∩ M0).card = 2) N0) (f := fun a => (G.neighborFinset a ∩ M0).card)
                    have h1 : ∑ a ∈ S2, (G.neighborFinset a ∩ M0).card = 2 * S2.card := by
                      calc _ = ∑ _a ∈ S2, 2 := sum_congr rfl fun a ha => (mem_filter.mp ha).2
                        _ = 2 * S2.card := by rw [sum_const, smul_eq_mul, mul_comm]
                    have h2 : ∑ a ∈ N0 \ S2, (G.neighborFinset a ∩ M0).card ≤ (N0 \ S2).card := by
                      calc _ ≤ ∑ _a ∈ N0 \ S2, 1 := sum_le_sum fun a ha => by
                            have haN := (mem_sdiff.mp ha).1
                            have hne : (G.neighborFinset a ∩ M0).card ≠ 2 := fun h => (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨haN, h⟩)
                            have := hc1 a haN; omega
                        _ = _ := by simp
                    have h3 : (N0 \ S2).card = 5 - S2.card := by
                      rw [card_sdiff, inter_eq_left.mpr (filter_subset _ _), hN5]
                    have h4 : S2.card ≤ 5 := (card_le_card (filter_subset _ _)).trans (by omega)
                    dsimp only [S2] at *; omega
                  have hS2_pair_ne : ∀ a₁ ∈ S2, ∀ a₂ ∈ S2, a₁ ≠ a₂ →
                      G.neighborFinset a₁ ∩ M0 ≠ G.neighborFinset a₂ ∩ M0 := fun a₁ ha₁ a₂ ha₂ hne heq => by
                    have ha₁N := (mem_filter.mp ha₁).1; have ha₂N := (mem_filter.mp ha₂).1
                    have ha₁_2 := (mem_filter.mp ha₁).2
                    let R := M0 \ (G.neighborFinset a₁ ∩ M0)
                    have hR2 : R.card = 2 := by rw [card_sdiff, inter_eq_left.mpr inter_subset_right, hM4, ha₁_2]
                    obtain ⟨x, hxR, y, hyR, hxy⟩ := one_lt_card.mp (by omega : 1 < R.card)
                    have hxM := (mem_sdiff.mp hxR).1; have hyM := (mem_sdiff.mp hyR).1
                    have hxa1 : ¬ G.Adj a₁ x := fun h => (mem_sdiff.mp hxR).2 (mem_inter.mpr ⟨(G.mem_neighborFinset a₁ x).mpr h, hxM⟩)
                    have hya1 : ¬ G.Adj a₁ y := fun h => (mem_sdiff.mp hyR).2 (mem_inter.mpr ⟨(G.mem_neighborFinset a₁ y).mpr h, hyM⟩)
                    have hxa2 : ¬ G.Adj a₂ x := fun h => (mem_sdiff.mp hxR).2 (heq ▸ mem_inter.mpr ⟨(G.mem_neighborFinset a₂ x).mpr h, hxM⟩)
                    have hya2 : ¬ G.Adj a₂ y := fun h => (mem_sdiff.mp hyR).2 (heq ▸ mem_inter.mpr ⟨(G.mem_neighborFinset a₂ y).mpr h, hyM⟩)
                    let Nrem := (N0.erase a₁).erase a₂
                    have hNrem3 : Nrem.card = 3 := by
                      rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm, ha₂N⟩), card_erase_of_mem ha₁N, hN5]
                    have hx_rem : 2 ≤ (G.neighborFinset x ∩ Nrem).card := by
                      have heq1 : G.neighborFinset x ∩ Nrem = G.neighborFinset x ∩ N0 := by
                        ext t; simp only [Nrem, mem_inter, mem_erase, G.mem_neighborFinset]
                        exact ⟨fun ⟨h1, _, _, h2⟩ => ⟨h1, h2⟩,
                          fun ⟨h1, h2⟩ => ⟨h1, fun h => hxa2 (h ▸ h1.symm), fun h => hxa1 (h ▸ h1.symm), h2⟩⟩
                      rw [heq1]; exact hm_degN2 x hxM
                    have hy_rem : 2 ≤ (G.neighborFinset y ∩ Nrem).card := by
                      have heq1 : G.neighborFinset y ∩ Nrem = G.neighborFinset y ∩ N0 := by
                        ext t; simp only [Nrem, mem_inter, mem_erase, G.mem_neighborFinset]
                        exact ⟨fun ⟨h1, _, _, h2⟩ => ⟨h1, h2⟩,
                          fun ⟨h1, h2⟩ => ⟨h1, fun h => hya2 (h ▸ h1.symm), fun h => hya1 (h ▸ h1.symm), h2⟩⟩
                      rw [heq1]; exact hm_degN2 y hyM
                    have hex_b : ((G.neighborFinset x ∩ Nrem) ∩ (G.neighborFinset y ∩ Nrem)).Nonempty := by
                      rw [← card_pos]; by_contra h0
                      have hdj : Disjoint (G.neighborFinset x ∩ Nrem) (G.neighborFinset y ∩ Nrem) :=
                        Finset.disjoint_left.mpr fun t ht1 ht2 => absurd (Finset.card_pos.mpr ⟨t, mem_inter.mpr ⟨ht1, ht2⟩⟩) h0
                      have h1 := card_le_card (union_subset inter_subset_right inter_subset_right :
                        (G.neighborFinset x ∩ Nrem) ∪ (G.neighborFinset y ∩ Nrem) ⊆ Nrem)
                      rw [card_union_of_disjoint hdj] at h1; omega
                    obtain ⟨b, hb⟩ := hex_b
                    have hbN : b ∈ N0 := (mem_erase.mp (mem_erase.mp (mem_inter.mp (mem_inter.mp hb).1).2).2).2
                    have hbx := (G.mem_neighborFinset x b).mp (mem_inter.mp (mem_inter.mp hb).1).1
                    have hby := (G.mem_neighborFinset y b).mp (mem_inter.mp (mem_inter.mp hb).2).1
                    have hR_eq : R = {x, y} := (eq_of_subset_of_card_le (insert_subset hxR (singleton_subset_iff.mpr hyR))
                      (by rw [card_pair hxy, hR2])).symm
                    exact hex_cov2 ⟨a₁, ha₁N, b, hbN, fun m hm => by
                      by_cases hma1 : G.Adj a₁ m; exact Or.inl hma1
                      have hmR : m ∈ ({x, y} : Finset V) := hR_eq ▸ mem_sdiff.mpr ⟨hm, fun h => hma1 ((G.mem_neighborFinset a₁ m).mp (mem_inter.mp h).1)⟩
                      rcases mem_insert.mp hmR with rfl | hm2
                      · exact Or.inr hbx.symm
                      · rw [mem_singleton.mp hm2]; exact Or.inr hby.symm⟩
                  have hS2_inter' : ∀ a₁ ∈ S2, ∀ a₂ ∈ S2, (G.neighborFinset a₁ ∩ (G.neighborFinset a₂ ∩ M0)).Nonempty :=
                    fun a₁ ha₁ a₂ ha₂ => by
                    by_contra h0
                    have hdj : Disjoint (G.neighborFinset a₁ ∩ M0) (G.neighborFinset a₂ ∩ M0) :=
                      Finset.disjoint_left.mpr fun t ht1 ht2 => h0 ⟨t, mem_inter.mpr ⟨(mem_inter.mp ht1).1, ht2⟩⟩
                    have heq : (G.neighborFinset a₁ ∩ M0) ∪ (G.neighborFinset a₂ ∩ M0) = M0 :=
                      eq_of_subset_of_card_le (union_subset inter_subset_right inter_subset_right) (by
                        rw [card_union_of_disjoint hdj, (mem_filter.mp ha₁).2, (mem_filter.mp ha₂).2, hM4])
                    exact hex_cov2 ⟨a₁, (mem_filter.mp ha₁).1, a₂, (mem_filter.mp ha₂).1, fun m hm => by
                        rcases mem_union.mp (heq ▸ hm) with h1' | h2'
                        · exact Or.inl ((G.mem_neighborFinset a₁ m).mp (mem_inter.mp h1').1)
                        · exact Or.inr ((G.mem_neighborFinset a₂ m).mp (mem_inter.mp h2').1)⟩
                  obtain ⟨a₁, a₂, a₃, ha₁, ha₂, ha₃, ha₁₂, ha₁₃, ha₂₃⟩ :=
                    (show ∃ a₁ a₂ a₃, a₁ ∈ S2 ∧ a₂ ∈ S2 ∧ a₃ ∈ S2 ∧ a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃ by
                      obtain ⟨a₁, ha₁⟩ := card_pos.mp (by omega : 0 < S2.card)
                      obtain ⟨a₂, ha₂, a₃, ha₃, ha₂₃⟩ := one_lt_card.mp (by rw [card_erase_of_mem ha₁]; omega : 1 < (S2.erase a₁).card)
                      exact ⟨a₁, a₂, a₃, ha₁, (mem_erase.mp ha₂).2, (mem_erase.mp ha₃).2, (mem_erase.mp ha₂).1.symm, (mem_erase.mp ha₃).1.symm, ha₂₃⟩)
                  -- Note: if there were a 4th element a4 in S2, {N(a1)∩M0, N(a2)∩M0, N(a3)∩M0, N(a4)∩M0} are 4 distinct pairwise-intersecting 2-subsets of M0 (size 4), IMPOSSIBLE!
                  -- Actually let's check both S2.card = 3 and 4 <= S2.card uniformly via Finset.card of pairwise intersecting 2-subsets!
                  have hS2_le3 : S2.card ≤ 3 := by
                    by_contra hge4
                    obtain ⟨a₄, ha₄⟩ := card_pos.mp (by
                      rw [card_erase_of_mem (mem_erase.mpr ⟨ha₂₃.symm, mem_erase.mpr ⟨ha₁₃.symm, ha₃⟩⟩),
                        card_erase_of_mem (mem_erase.mpr ⟨ha₁₂.symm, ha₂⟩), card_erase_of_mem ha₁]; omega :
                      0 < (((S2.erase a₁).erase a₂).erase a₃).card)
                    have ha₄S := (mem_erase.mp (mem_erase.mp (mem_erase.mp ha₄).2).2).2
                    have ha₃₄ : a₃ ≠ a₄ := (mem_erase.mp ha₄).1.symm
                    have ha₂₄ : a₂ ≠ a₄ := (mem_erase.mp (mem_erase.mp ha₄).2).1.symm
                    have ha₁₄ : a₁ ≠ a₄ := (mem_erase.mp (mem_erase.mp (mem_erase.mp ha₄).2).2).1.symm
                    -- 4 distinct pairwise intersecting 2-subsets of M0 (card 4):
                    let A1 := G.neighborFinset a₁ ∩ M0; let A2 := G.neighborFinset a₂ ∩ M0
                    let A3 := G.neighborFinset a₃ ∩ M0; let A4 := G.neighborFinset a₄ ∩ M0
                    -- Pick x ∈ A1 ∩ A2: since A1 ≠ A2, A1 = {x, y}, A2 = {x, z} with y ≠ z, and let w be the 4th element of M0!
                    obtain ⟨x, hx12⟩ := hS2_inter' a₁ ha₁ a₂ ha₂
                    have hxA1 : x ∈ A1 := mem_inter.mpr ⟨(mem_inter.mp hx12).1, (mem_inter.mp (mem_inter.mp hx12).2).2⟩
                    have hxA2 : x ∈ A2 := (mem_inter.mp hx12).2
                    have hA1_er : (A1.erase x).card = 1 := by rw [card_erase_of_mem hxA1, (mem_filter.mp ha₁).2]
                    have hA2_er : (A2.erase x).card = 1 := by rw [card_erase_of_mem hxA2, (mem_filter.mp ha₂).2]
                    obtain ⟨y, hy⟩ := card_eq_one.mp hA1_er; obtain ⟨z, hz⟩ := card_eq_one.mp hA2_er
                    have hyA1 : y ∈ A1 := (mem_erase.mp (hy ▸ mem_singleton_self y)).2
                    have hzA2 : z ∈ A2 := (mem_erase.mp (hz ▸ mem_singleton_self z)).2
                    have hxy : x ≠ y := (mem_erase.mp (hy ▸ mem_singleton_self y)).1.symm
                    have hxz : x ≠ z := (mem_erase.mp (hz ▸ mem_singleton_self z)).1.symm
                    have hA1_eq : A1 = {x, y} := by rw [← insert_erase hxA1, hy]
                    have hA2_eq : A2 = {x, z} := by rw [← insert_erase hxA2, hz]
                    have hyz : y ≠ z := fun h => hS2_pair_ne a₁ ha₁ a₂ ha₂ ha₁₂ (by dsimp only [A1, A2] at *; rw [hA1_eq, hA2_eq, h])
                    have hxyzM : ({x, y, z} : Finset V).card = 3 := by
                      rw [card_insert_of_notMem (by simp [hxy, hxz]), card_pair hyz]
                    obtain ⟨w, hw⟩ := card_pos.mp (by
                      have hsub3 : ({x, y, z} : Finset V) ⊆ M0 := insert_subset (inter_subset_right hxA1)
                        (insert_subset (inter_subset_right hyA1) (singleton_subset_iff.mpr (inter_subset_right hzA2)))
                      rw [card_sdiff_of_subset hsub3, hM4, hxyzM]; omega : 0 < (M0 \ {x, y, z}).card)
                    have hwM := (mem_sdiff.mp hw).1
                    have hwx : w ≠ x := fun h => (mem_sdiff.mp hw).2 (h ▸ mem_insert_self _ _)
                    have hwy : w ≠ y := fun h => (mem_sdiff.mp hw).2 (h ▸ mem_insert_of_mem (mem_insert_self _ _))
                    have hwz : w ≠ z := fun h => (mem_sdiff.mp hw).2 (h ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
                    have hM0_4 : M0 = {x, y, z, w} := (eq_of_subset_of_card_le
                      (insert_subset (inter_subset_right hxA1) (insert_subset (inter_subset_right hyA1)
                        (insert_subset (inter_subset_right hzA2) (singleton_subset_iff.mpr hwM))))
                      (by rw [card_insert_of_notMem (by simp [hxy, hxz, hwx.symm]), card_insert_of_notMem (by simp [hyz, hwy.symm]), card_pair hwz.symm, hM4])).symm
                    -- For any Ai (i=3,4), Ai meets {x,y} and {x,z}: either x ∈ Ai (so Ai = {x, w} since Ai ≠ A1, A2!) or x ∉ Ai (so Ai = {y, z})!
                    -- Thus A3, A4 ∈ {{x, w}, {y, z}}! Wait: {x, w} and {y, z} are DISJOINT!! Contradicts hS2_inter' a3 a4!
                    have h_other : ∀ ai ∈ S2, ai ≠ a₁ → ai ≠ a₂ →
                        G.neighborFinset ai ∩ M0 = {x, w} ∨ G.neighborFinset ai ∩ M0 = {y, z} := by
                      intro ai hai h1i h2i
                      have h1' := hS2_inter' a₁ ha₁ ai hai; have h2' := hS2_inter' a₂ ha₂ ai hai
                      have hAi2 := (mem_filter.mp hai).2
                      by_cases hxAi : x ∈ G.neighborFinset ai ∩ M0
                      · left; obtain ⟨t, ht⟩ := card_pos.mp (by rw [card_erase_of_mem hxAi, hAi2]; omega : 0 < ((G.neighborFinset ai ∩ M0).erase x).card)
                        have htAi := (mem_erase.mp ht).2; have htx := (mem_erase.mp ht).1
                        have htM : t ∈ ({x, y, z, w} : Finset V) := hM0_4 ▸ inter_subset_right htAi
                        have hAi_eq : G.neighborFinset ai ∩ M0 = {x, t} := by
                          rw [← insert_erase hxAi]; congr 1; exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr ht) (by rw [card_singleton, card_erase_of_mem hxAi, hAi2])).symm
                        rcases mem_insert.mp htM with rfl | ht2; exact absurd rfl htx
                        rcases mem_insert.mp ht2 with rfl | ht3; exact absurd (hAi_eq.trans hA1_eq.symm) (hS2_pair_ne ai hai a₁ ha₁ h1i)
                        rcases mem_insert.mp ht3 with rfl | ht4; exact absurd (hAi_eq.trans hA2_eq.symm) (hS2_pair_ne ai hai a₂ ha₂ h2i)
                        rw [mem_singleton.mp ht4] at hAi_eq; exact hAi_eq
                      · right
                        obtain ⟨t1, ht1⟩ := h1'; obtain ⟨t2, ht2⟩ := h2'
                        have ht1Ai : t1 ∈ G.neighborFinset ai ∩ M0 := mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp ht1).2).1, (mem_inter.mp (mem_inter.mp ht1).2).2⟩
                        have ht1A1 : t1 ∈ A1 := mem_inter.mpr ⟨(mem_inter.mp ht1).1, (mem_inter.mp (mem_inter.mp ht1).2).2⟩
                        have ht2Ai : t2 ∈ G.neighborFinset ai ∩ M0 := mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp ht2).2).1, (mem_inter.mp (mem_inter.mp ht2).2).2⟩
                        have ht2A2 : t2 ∈ A2 := mem_inter.mpr ⟨(mem_inter.mp ht2).1, (mem_inter.mp (mem_inter.mp ht2).2).2⟩
                        have ht1_eq : t1 = y := by
                          rw [hA1_eq] at ht1A1; rcases mem_insert.mp ht1A1 with rfl | h'; exact absurd ht1Ai hxAi; exact mem_singleton.mp h'
                        have ht2_eq : t2 = z := by
                          rw [hA2_eq] at ht2A2; rcases mem_insert.mp ht2A2 with rfl | h'; exact absurd ht2Ai hxAi; exact mem_singleton.mp h'
                        rw [ht1_eq] at ht1Ai; rw [ht2_eq] at ht2Ai
                        exact (eq_of_subset_of_card_le (insert_subset ht1Ai (singleton_subset_iff.mpr ht2Ai)) (by rw [card_pair hyz, hAi2])).symm
                    rcases h_other a₃ ha₃ ha₁₃.symm ha₂₃.symm with h3 | h3 <;>
                      rcases h_other a₄ ha₄S ha₁₄.symm ha₂₄.symm with h4 | h4
                    · exact hS2_pair_ne a₃ ha₃ a₄ ha₄S ha₃₄ (h3.trans h4.symm)
                    · obtain ⟨t, ht⟩ := hS2_inter' a₃ ha₃ a₄ ha₄S
                      have ht3 : t ∈ G.neighborFinset a₃ ∩ M0 := mem_inter.mpr ⟨(mem_inter.mp ht).1, (mem_inter.mp (mem_inter.mp ht).2).2⟩
                      have ht4 : t ∈ G.neighborFinset a₄ ∩ M0 := (mem_inter.mp ht).2
                      rw [h3] at ht3; rw [h4] at ht4
                      simp only [mem_insert, mem_singleton] at ht3 ht4
                      rcases ht3 with rfl | rfl <;> rcases ht4 with rfl | rfl <;> first | exact hxy rfl | exact hxz rfl | exact hwy rfl | exact hwz rfl
                    · obtain ⟨t, ht⟩ := hS2_inter' a₃ ha₃ a₄ ha₄S
                      have ht3 : t ∈ G.neighborFinset a₃ ∩ M0 := mem_inter.mpr ⟨(mem_inter.mp ht).1, (mem_inter.mp (mem_inter.mp ht).2).2⟩
                      have ht4 : t ∈ G.neighborFinset a₄ ∩ M0 := (mem_inter.mp ht).2
                      rw [h3] at ht3; rw [h4] at ht4
                      simp only [mem_insert, mem_singleton] at ht3 ht4
                      rcases ht3 with rfl | rfl <;> rcases ht4 with rfl | rfl <;> first | exact hxy.symm rfl | exact hxz.symm rfl | exact hwy.symm rfl | exact hwz.symm rfl
                    · exact hS2_pair_ne a₃ ha₃ a₄ ha₄S ha₃₄ (h3.trans h4.symm)
                  have hS2_eq3 : S2.card = 3 := by omega
                  have hsum_eq8 : ∑ m ∈ M0, (G.neighborFinset m ∩ N0).card = 8 := by
                    have hsp := sum_sdiff (filter_subset (fun a => (G.neighborFinset a ∩ M0).card = 2) N0) (f := fun a => (G.neighborFinset a ∩ M0).card)
                    have h1 : ∑ a ∈ S2, (G.neighborFinset a ∩ M0).card = 6 := by
                      calc _ = ∑ _a ∈ S2, 2 := sum_congr rfl fun a ha => (mem_filter.mp ha).2
                        _ = 6 := by rw [sum_const, smul_eq_mul, hS2_eq3]
                    have h2 : ∑ a ∈ N0 \ S2, (G.neighborFinset a ∩ M0).card ≤ 2 := by
                      calc _ ≤ ∑ _a ∈ N0 \ S2, 1 := sum_le_sum fun a ha => by
                            have haN := (mem_sdiff.mp ha).1
                            have hne : (G.neighborFinset a ∩ M0).card ≠ 2 := fun h => (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨haN, h⟩)
                            have := hc1 a haN; omega
                        _ = (N0 \ S2).card := by simp
                        _ = 2 := by rw [card_sdiff_of_subset (filter_subset _ _), hN5, hS2_eq3]
                    dsimp only [S2] at *; omega
                  have hm_degN_eq2 : ∀ m ∈ M0, (G.neighborFinset m ∩ N0).card = 2 := fun m hm => by
                    by_contra hne
                    have hgt : 3 ≤ (G.neighborFinset m ∩ N0).card := by have := hm_degN2 m hm; omega
                    have hsp := add_sum_erase M0 (fun x => (G.neighborFinset x ∩ N0).card) hm
                    have hrem : 6 ≤ ∑ x ∈ M0.erase m, (G.neighborFinset x ∩ N0).card := by
                      calc 6 = ∑ _x ∈ M0.erase m, 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hm, hM4]
                        _ ≤ _ := sum_le_sum fun x hx => hm_degN2 x (mem_erase.mp hx).2
                    omega
                  have hm_degM_2 : ∀ m ∈ M0, (G.neighborFinset m ∩ M0).card = 2 := fun m hmM => by
                    have hsub : G.neighborFinset m ∩ C ⊆ (G.neighborFinset m ∩ M0) ∪ (G.neighborFinset m ∩ N0) := fun t ht => by
                      have htC := (mem_inter.mp ht).2; have hmt := (G.mem_neighborFinset m t).mp (mem_inter.mp ht).1
                      rcases hpart_C t htC with hrf | htN | htM
                      · rcases hrf.symm with rfl; exfalso; exact (mem_sdiff.mp hmM).2 (mem_inter.mpr ⟨(G.mem_neighborFinset w0 m).mpr hmt.symm, hM0_sub_C hmM⟩)
                      · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htN⟩)
                      · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htM⟩)
                    have hmS : m ∈ Sreach := hSreach_eq ▸ hmM
                    have hm_n : m ∉ G.neighborFinset m ∩ M0 := fun h => G.irrefl ((G.mem_neighborFinset m m).mp (mem_inter.mp h).1)
                    have h3 := hc3 m hmS; rw [card_insert_of_notMem hm_n] at h3
                    have h1 := (card_le_card hsub).trans (card_union_le _ _)
                    have := hdeg4 m (hM0_sub_C hmM); have := hm_degN_eq2 m hmM; omega
                  have hS2_eq : S2 = {a₁, a₂, a₃} := (eq_of_subset_of_card_le
                    (insert_subset ha₁ (insert_subset ha₂ (singleton_subset_iff.mpr ha₃)))
                    (by rw [card_insert_of_notMem, card_pair ha₂₃, hS2_eq3]; simp [ha₁₂, ha₁₃])).symm
                  obtain ⟨x, hx12⟩ := hS2_inter' a₁ ha₁ a₂ ha₂
                  let A1 := G.neighborFinset a₁ ∩ M0; let A2 := G.neighborFinset a₂ ∩ M0
                  let A3 := G.neighborFinset a₃ ∩ M0
                  have hxA1 : x ∈ A1 := mem_inter.mpr ⟨(mem_inter.mp hx12).1, (mem_inter.mp (mem_inter.mp hx12).2).2⟩
                  have hxA2 : x ∈ A2 := (mem_inter.mp hx12).2
                  obtain ⟨y, hy⟩ := card_eq_one.mp (by rw [card_erase_of_mem hxA1, (mem_filter.mp ha₁).2] : (A1.erase x).card = 1)
                  obtain ⟨z, hz⟩ := card_eq_one.mp (by rw [card_erase_of_mem hxA2, (mem_filter.mp ha₂).2] : (A2.erase x).card = 1)
                  have hyA1 : y ∈ A1 := (mem_erase.mp (hy ▸ mem_singleton_self y)).2
                  have hzA2 : z ∈ A2 := (mem_erase.mp (hz ▸ mem_singleton_self z)).2
                  have hxy : x ≠ y := (mem_erase.mp (hy ▸ mem_singleton_self y)).1.symm
                  have hxz : x ≠ z := (mem_erase.mp (hz ▸ mem_singleton_self z)).1.symm
                  have hA1_eq : A1 = {x, y} := by rw [← insert_erase hxA1, hy]
                  have hA2_eq : A2 = {x, z} := by rw [← insert_erase hxA2, hz]
                  have hyz : y ≠ z := fun h => hS2_pair_ne a₁ ha₁ a₂ ha₂ ha₁₂ (by dsimp only [A1, A2] at *; rw [hA1_eq, hA2_eq, h])
                  have hxyzM : ({x, y, z} : Finset V).card = 3 := by rw [card_insert_of_notMem (by simp [hxy, hxz]), card_pair hyz]
                  obtain ⟨w, hw⟩ := card_pos.mp (by
                    have hsub3 : ({x, y, z} : Finset V) ⊆ M0 := insert_subset (inter_subset_right hxA1)
                      (insert_subset (inter_subset_right hyA1) (singleton_subset_iff.mpr (inter_subset_right hzA2)))
                    rw [card_sdiff_of_subset hsub3, hM4, hxyzM]; omega : 0 < (M0 \ {x, y, z}).card)
                  have hwM := (mem_sdiff.mp hw).1
                  have hwx : w ≠ x := fun h => (mem_sdiff.mp hw).2 (h ▸ mem_insert_self _ _)
                  have hwy : w ≠ y := fun h => (mem_sdiff.mp hw).2 (h ▸ mem_insert_of_mem (mem_insert_self _ _))
                  have hwz : w ≠ z := fun h => (mem_sdiff.mp hw).2 (h ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
                  have hxM : x ∈ M0 := inter_subset_right hxA1; have hyM : y ∈ M0 := inter_subset_right hyA1
                  have hzM : z ∈ M0 := inter_subset_right hzA2
                  have hx_na3 : x ∉ A3 := fun hxA3 => by
                    have hsub : {a₁, a₂, a₃} ⊆ G.neighborFinset x ∩ N0 := by
                      intro t ht; simp only [mem_insert, mem_singleton] at ht
                      rcases ht with hrf1 | hrf2 | hrf3
                      · rcases hrf1.symm with rfl; exact mem_inter.mpr ⟨(G.mem_neighborFinset x a₁).mpr ((G.mem_neighborFinset a₁ x).mp (mem_inter.mp hxA1).1).symm, (mem_filter.mp ha₁).1⟩
                      · rcases hrf2.symm with rfl; exact mem_inter.mpr ⟨(G.mem_neighborFinset x a₂).mpr ((G.mem_neighborFinset a₂ x).mp (mem_inter.mp hxA2).1).symm, (mem_filter.mp ha₂).1⟩
                      · rcases hrf3.symm with rfl; exact mem_inter.mpr ⟨(G.mem_neighborFinset x a₃).mpr ((G.mem_neighborFinset a₃ x).mp (mem_inter.mp hxA3).1).symm, (mem_filter.mp ha₃).1⟩
                    have h1 := card_le_card hsub; rw [card_insert_of_notMem, card_pair ha₂₃, hm_degN_eq2 x hxM] at h1; omega
                    simp [ha₁₂, ha₁₃]
                  have hA3_eq : A3 = {y, z} := by
                    obtain ⟨t1, ht1⟩ := hS2_inter' a₁ ha₁ a₃ ha₃; obtain ⟨t2, ht2⟩ := hS2_inter' a₂ ha₂ a₃ ha₃
                    have ht1A3 : t1 ∈ A3 := mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp ht1).2).1, (mem_inter.mp (mem_inter.mp ht1).2).2⟩
                    have ht1A1 : t1 ∈ A1 := mem_inter.mpr ⟨(mem_inter.mp ht1).1, (mem_inter.mp (mem_inter.mp ht1).2).2⟩
                    have ht2A3 : t2 ∈ A3 := mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp ht2).2).1, (mem_inter.mp (mem_inter.mp ht2).2).2⟩
                    have ht2A2 : t2 ∈ A2 := mem_inter.mpr ⟨(mem_inter.mp ht2).1, (mem_inter.mp (mem_inter.mp ht2).2).2⟩
                    have ht1_eq : t1 = y := by rw [hA1_eq] at ht1A1; rcases mem_insert.mp ht1A1 with rfl | h'; exact absurd ht1A3 hx_na3; exact mem_singleton.mp h'
                    have ht2_eq : t2 = z := by rw [hA2_eq] at ht2A2; rcases mem_insert.mp ht2A2 with rfl | h'; exact absurd ht2A3 hx_na3; exact mem_singleton.mp h'
                    rw [ht1_eq] at ht1A3; rw [ht2_eq] at ht2A3
                    exact (eq_of_subset_of_card_le (insert_subset ht1A3 (singleton_subset_iff.mpr ht2A3)) (by rw [card_pair hyz, (mem_filter.mp ha₃).2])).symm
                  -- Now {x, y, z} all already have deg_S2 = 2, so NO edge in S2 hits w! Thus G.neighborFinset x ∩ M0 has size 2 inside {y, z, w}!
                  -- Wait: can x miss w? If ¬ G.Adj x w, then x hits y and z, AND w has deg_M0(w)=2 inside {x, y, z} -> w hits BOTH y and z!
                  -- If G.Adj x w: x hits w and ONE of {y, z} (say y)! Wait if x hits w and y, AND a1 hits x and y -> {w0, a1, x} covers x, y, w (misses z), while {w0, a2, x} covers x, z, y, w!!
                  have h_case_cover : ∀ (p q : V) (a_px : V), p ∈ ({y, z} : Finset V) → q ∈ ({y, z} : Finset V) → p ≠ q →
                      G.Adj a_px x → G.Adj a_px p → a_px ∈ N0 → G.Adj x q → G.Adj x w → False := by
                    intro p q a_px hp hq hpq hax hap ha_pxN hxq hxw
                    exact hex_am ⟨a_px, ha_pxN, x, hxM, hax, fun m' hm' => by
                      have hm'4 : m' ∈ ({x, y, z, w} : Finset V) := by
                        have hM0_4 : M0 = {x, y, z, w} := (eq_of_subset_of_card_le
                          (insert_subset hxM (insert_subset hyM (insert_subset hzM (singleton_subset_iff.mpr hwM))))
                          (by rw [card_insert_of_notMem (by simp [hxy, hxz, hwx.symm]), card_insert_of_notMem (by simp [hyz, hwy.symm]), card_pair hwz.symm, hM4])).symm
                        exact hM0_4 ▸ hm'
                      rw [mem_insert, mem_singleton] at hp hq
                      rcases mem_insert.mp hm'4 with rfl | h2; exact Or.inl rfl
                      rcases mem_insert.mp h2 with rfl | h3
                      · rcases hp with hpy | hpz <;> rcases hq with hqy | hqz
                        · exact absurd (hpy.trans hqy.symm) hpq
                        · exact Or.inr (Or.inl (hpy ▸ hap))
                        · exact Or.inr (Or.inr (hqy ▸ hxq))
                        · exact absurd (hpz.trans hqz.symm) hpq
                      · rcases mem_insert.mp h3 with rfl | h4
                        · rcases hp with hpy | hpz <;> rcases hq with hqy | hqz
                          · exact absurd (hpy.trans hqy.symm) hpq
                          · exact Or.inr (Or.inr (hqz ▸ hxq))
                          · exact Or.inr (Or.inl (hpz ▸ hap))
                          · exact absurd (hpz.trans hqz.symm) hpq
                        · rw [mem_singleton.mp h4]; exact Or.inr (Or.inr hxw)⟩
                  have hM0_4 : M0 = {x, y, z, w} := (eq_of_subset_of_card_le
                    (insert_subset hxM (insert_subset hyM (insert_subset hzM (singleton_subset_iff.mpr hwM))))
                    (by rw [card_insert_of_notMem (by simp [hxy, hxz, hwx.symm]), card_insert_of_notMem (by simp [hyz, hwy.symm]), card_pair hwz.symm, hM4])).symm
                  have hx_sub_3 : G.neighborFinset x ∩ M0 ⊆ {y, z, w} := fun t ht => by
                    have htM : t ∈ ({x, y, z, w} : Finset V) := hM0_4 ▸ (mem_inter.mp ht).2
                    rcases mem_insert.mp htM with hrf | h2
                    · rcases hrf.symm with rfl; exact absurd ((G.mem_neighborFinset x x).mp (mem_inter.mp ht).1) G.irrefl
                    · exact h2
                  by_cases hxw : G.Adj x w
                  · by_cases hxy_adj : G.Adj x y
                    · exact h_case_cover z y a₂ (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_self _ _) hyz.symm
                        ((G.mem_neighborFinset a₂ x).mp (mem_inter.mp hxA2).1) ((G.mem_neighborFinset a₂ z).mp (mem_inter.mp hzA2).1)
                        (mem_filter.mp ha₂).1 hxy_adj hxw
                    · have hxz_adj : G.Adj x z := by
                        have hsub : G.neighborFinset x ∩ M0 ⊆ {z, w} := fun t ht => by
                          rcases mem_insert.mp (hx_sub_3 ht) with hrf | h2
                          · rcases hrf.symm with rfl; exact absurd ((G.mem_neighborFinset x y).mp (mem_inter.mp ht).1) hxy_adj
                          · exact h2
                        have heq := eq_of_subset_of_card_le hsub (by rw [card_pair hwz.symm, hm_degM_2 x hxM])
                        exact (G.mem_neighborFinset x z).mp (mem_inter.mp (heq ▸ mem_insert_self _ _)).1
                      exact h_case_cover y z a₁ (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _)) hyz
                        ((G.mem_neighborFinset a₁ x).mp (mem_inter.mp hxA1).1) ((G.mem_neighborFinset a₁ y).mp (mem_inter.mp hyA1).1)
                        (mem_filter.mp ha₁).1 hxz_adj hxw
                  · have hxy_adj : G.Adj x y := by
                      have hsub : G.neighborFinset x ∩ M0 ⊆ {y, z} := fun t ht => by
                        rcases mem_insert.mp (hx_sub_3 ht) with rfl | h2; exact mem_insert_self _ _
                        rcases mem_insert.mp h2 with rfl | h3; exact mem_insert_of_mem (mem_singleton_self _)
                        rw [mem_singleton.mp h3] at ht; exact absurd ((G.mem_neighborFinset x w).mp (mem_inter.mp ht).1) hxw
                      have heq := eq_of_subset_of_card_le hsub (by rw [card_pair hyz, hm_degM_2 x hxM])
                      exact (G.mem_neighborFinset x y).mp (mem_inter.mp (heq ▸ mem_insert_self _ _)).1
                    have hxz_adj : G.Adj x z := by
                      have hsub : G.neighborFinset x ∩ M0 ⊆ {y, z} := fun t ht => by
                        rcases mem_insert.mp (hx_sub_3 ht) with rfl | h2; exact mem_insert_self _ _
                        rcases mem_insert.mp h2 with rfl | h3; exact mem_insert_of_mem (mem_singleton_self _)
                        rw [mem_singleton.mp h3] at ht; exact absurd ((G.mem_neighborFinset x w).mp (mem_inter.mp ht).1) hxw
                      have heq := eq_of_subset_of_card_le hsub (by rw [card_pair hyz, hm_degM_2 x hxM])
                      exact (G.mem_neighborFinset x z).mp (mem_inter.mp (heq ▸ mem_insert_of_mem (mem_singleton_self _))).1
                    -- w has deg_M0(w)=2 inside {y, z}, so G.Adj w y and G.Adj w z!
                    have hwy_adj : G.Adj w y := by
                      have hsub : G.neighborFinset w ∩ M0 ⊆ {y, z} := fun t ht => by
                        have htM : t ∈ ({x, y, z, w} : Finset V) := hM0_4 ▸ (mem_inter.mp ht).2
                        rcases mem_insert.mp htM with hrf | h2; rcases hrf.symm with rfl; exact absurd ((G.mem_neighborFinset w x).mp (mem_inter.mp ht).1).symm hxw
                        rcases mem_insert.mp h2 with rfl | h3; exact mem_insert_self _ _
                        rcases mem_insert.mp h3 with rfl | h4; exact mem_insert_of_mem (mem_singleton_self _)
                        rw [mem_singleton.mp h4] at ht; exact absurd ((G.mem_neighborFinset w w).mp (mem_inter.mp ht).1) G.irrefl
                      have heq := eq_of_subset_of_card_le hsub (by rw [card_pair hyz, hm_degM_2 w hwM])
                      exact (G.mem_neighborFinset w y).mp (mem_inter.mp (heq ▸ mem_insert_self _ _)).1
                    -- Now a3 hits y and z, while y hits x and w, so wait: {w0, a3, y} covers y, z (via a3) and x, w (via y)!!
                    -- Wait: does y hit w and x? YES: hwy_adj.symm and hxy_adj.symm!!
                    exact hex_am ⟨a₃, (mem_filter.mp ha₃).1, y, hyM,
                      (G.mem_neighborFinset a₃ y).mp (mem_inter.mp (hA3_eq ▸ mem_insert_self _ _)).1, fun m' hm' => by
                        have hm'4 : m' ∈ ({x, y, z, w} : Finset V) := hM0_4 ▸ hm'
                        rcases mem_insert.mp hm'4 with rfl | h2; exact Or.inr (Or.inr hxy_adj.symm)
                        rcases mem_insert.mp h2 with rfl | h3; exact Or.inl rfl
                        rcases mem_insert.mp h3 with hrf | h4
                        · rcases hrf.symm with rfl; exact Or.inr (Or.inl ((G.mem_neighborFinset a₃ z).mp (mem_inter.mp (hA3_eq ▸ mem_insert_of_mem (mem_singleton_self _))).1))
                        · rw [mem_singleton.mp h4]; exact Or.inr (Or.inr hwy_adj.symm)⟩
            · -- M0.card = 5, C.card = 11:
              have hC11 : C.card = 11 := by omega
              have ha_eq2 : ∀ a ∈ N0, (G.neighborFinset a ∩ M0).card = 2 := fun a ha => by
                by_contra hne; have hlt : (G.neighborFinset a ∩ M0).card ≤ 1 := by have := hc1 a ha; omega
                have hsp := add_sum_erase N0 (fun x => (G.neighborFinset x ∩ M0).card) ha
                have hrem : ∑ x ∈ N0.erase a, (G.neighborFinset x ∩ M0).card ≤ 8 := by
                  calc _ ≤ ∑ _x ∈ N0.erase a, 2 := sum_le_sum fun x hx => by have := hc1 x (mem_erase.mp hx).2; omega
                    _ = 8 := by rw [sum_const, smul_eq_mul, card_erase_of_mem ha, hN5]
                omega
              have hm_eq2 : ∀ m ∈ M0, (G.neighborFinset m ∩ N0).card = 2 := fun m hm => by
                by_contra hne; have hgt : 3 ≤ (G.neighborFinset m ∩ N0).card := by have := hm_degN2 m hm; omega
                have hsp := add_sum_erase M0 (fun x => (G.neighborFinset x ∩ N0).card) hm
                have hrem : 8 ≤ ∑ x ∈ M0.erase m, (G.neighborFinset x ∩ N0).card := by
                  calc 8 = ∑ _x ∈ M0.erase m, 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hm, hM5]
                    _ ≤ _ := sum_le_sum fun x hx => hm_degN2 x (mem_erase.mp hx).2
                omega
              have hex_disj : ∃ a₁ ∈ N0, ∃ a₂ ∈ N0, Disjoint (G.neighborFinset a₁ ∩ M0) (G.neighborFinset a₂ ∩ M0) := by
                by_contra hno; push Not at hno
                obtain ⟨a₁, ha₁N⟩ := card_pos.mp (by omega : 0 < N0.card)
                obtain ⟨m₁, hm₁, m₂, hm₂, hm₁₂⟩ := one_lt_card.mp (by rw [ha_eq2 a₁ ha₁N]; omega : 1 < (G.neighborFinset a₁ ∩ M0).card)
                have hm₁M := (mem_inter.mp hm₁).2; have hm₂M := (mem_inter.mp hm₂).2
                have hall : ∀ a ∈ N0.erase a₁, G.Adj a m₁ ∨ G.Adj a m₂ := fun a ha => by
                  obtain ⟨t, ht1, ht2⟩ := not_disjoint_iff.mp (hno a₁ ha₁N a (mem_erase.mp ha).2)
                  have htA1 := (eq_of_subset_of_card_le (insert_subset hm₁ (singleton_subset_iff.mpr hm₂))
                    (by rw [card_pair hm₁₂, ha_eq2 a₁ ha₁N])).symm ▸ ht1
                  rcases mem_insert.mp htA1 with hrf | ht'
                  · rcases hrf.symm with rfl; exact Or.inl ((G.mem_neighborFinset a m₁).mp (mem_inter.mp ht2).1)
                  · rw [mem_singleton.mp ht'] at ht2; exact Or.inr ((G.mem_neighborFinset a m₂).mp (mem_inter.mp ht2).1)
                have hsum4 : 4 ≤ ∑ a ∈ N0.erase a₁, (G.neighborFinset a ∩ {m₁, m₂}).card := by
                  calc 4 = (N0.erase a₁).card := by rw [card_erase_of_mem ha₁N, hN5]
                    _ = ∑ _a ∈ N0.erase a₁, 1 := by simp
                    _ ≤ _ := sum_le_sum fun a ha => card_pos.mpr (by
                        rcases hall a ha with h1 | h2
                        · exact ⟨m₁, mem_inter.mpr ⟨(G.mem_neighborFinset a m₁).mpr h1, mem_insert_self _ _⟩⟩
                        · exact ⟨m₂, mem_inter.mpr ⟨(G.mem_neighborFinset a m₂).mpr h2, mem_insert_of_mem (mem_singleton_self _)⟩⟩)
                have hsum_swap : ∑ a ∈ N0.erase a₁, (G.neighborFinset a ∩ {m₁, m₂}).card =
                    ∑ m ∈ ({m₁, m₂} : Finset V), (G.neighborFinset m ∩ N0.erase a₁).card :=
                  card_bipartite_eq_s6 G (N0.erase a₁) {m₁, m₂}
                have hm1_er : (G.neighborFinset m₁ ∩ N0.erase a₁).card = 1 := by
                  have ha1m1 : a₁ ∈ G.neighborFinset m₁ ∩ N0 := mem_inter.mpr ⟨(G.mem_neighborFinset m₁ a₁).mpr
                    ((G.mem_neighborFinset a₁ m₁).mp (mem_inter.mp hm₁).1).symm, ha₁N⟩
                  have heq : G.neighborFinset m₁ ∩ N0.erase a₁ = (G.neighborFinset m₁ ∩ N0).erase a₁ := by
                    ext t; simp only [mem_inter, mem_erase, G.mem_neighborFinset]; tauto
                  rw [heq, card_erase_of_mem ha1m1, hm_eq2 m₁ hm₁M]
                have hm2_er : (G.neighborFinset m₂ ∩ N0.erase a₁).card = 1 := by
                  have ha1m2 : a₁ ∈ G.neighborFinset m₂ ∩ N0 := mem_inter.mpr ⟨(G.mem_neighborFinset m₂ a₁).mpr
                    ((G.mem_neighborFinset a₁ m₂).mp (mem_inter.mp hm₂).1).symm, ha₁N⟩
                  have heq : G.neighborFinset m₂ ∩ N0.erase a₁ = (G.neighborFinset m₂ ∩ N0).erase a₁ := by
                    ext t; simp only [mem_inter, mem_erase, G.mem_neighborFinset]; tauto
                  rw [heq, card_erase_of_mem ha1m2, hm_eq2 m₂ hm₂M]
                rw [sum_pair hm₁₂, hm1_er, hm2_er] at hsum_swap; omega
              obtain ⟨a₁, ha₁N, a₂, ha₂N, hdj⟩ := hex_disj
              have hU4 : ((G.neighborFinset a₁ ∩ M0) ∪ (G.neighborFinset a₂ ∩ M0)).card = 4 := by
                rw [card_union_of_disjoint hdj, ha_eq2 a₁ ha₁N, ha_eq2 a₂ ha₂N]
              refine hfinish_D {w0, a₁, a₂}
                (insert_subset hw0 (insert_subset (inter_subset_right ha₁N) (singleton_subset_iff.mpr (inter_subset_right ha₂N))))
                (by simp)
                (by
                  have hc := isConnectedSet_insert_of_adj G (isConnectedSet_pair_s6 G (hN0_cov a₁ ha₁N)) (mem_insert_self _ _) ((hN0_cov a₂ ha₂N).symm)
                  have heq : ({w0, a₁, a₂} : Finset V) = insert a₂ ({w0, a₁} : Finset V) := by
                    ext t; simp only [mem_insert, mem_singleton]; exact ⟨fun h => h.elim (fun h1 => Or.inr (Or.inl h1)) (fun h2 => h2.elim (fun h3 => Or.inr (Or.inr h3)) Or.inl), fun h => h.elim (fun h1 => Or.inr (Or.inr h1)) (fun h2 => h2.elim Or.inl (fun h3 => Or.inr (Or.inl h3)))⟩
                  rw [heq]; exact hc)
                (fun v hv => Or.inr ⟨w0, by simp, hN0_cov v hv⟩)
                ((G.neighborFinset a₁ ∩ M0) ∪ (G.neighborFinset a₂ ∩ M0)) (union_subset inter_subset_right inter_subset_right)
                  (by have h1 := card_insert_le w0 ({a₁, a₂} : Finset V); have h2 := card_insert_le a₁ ({a₂} : Finset V); simp at h2; omega)
                  (fun m hm => by
                    rcases mem_union.mp hm with h1 | h2
                    · exact Or.inr ⟨a₁, by simp, (G.mem_neighborFinset a₁ m).mp (mem_inter.mp h1).1⟩
                    · exact Or.inr ⟨a₂, by simp, (G.mem_neighborFinset a₂ m).mp (mem_inter.mp h2).1⟩)

lemma k1_nonOre8_traceable_gen (G : SimpleGraph V) [DecidableRel G.Adj]
    (z u : V) (huz : u ≠ z)
    (hrest : ∀ v : V, v ≠ z → 6 ≤ G.degree v)
    (Ca Cb : Finset V) (hza : z ∉ Ca) (hzb : z ∉ Cb) (hua : u ∉ Ca) (hub : u ∉ Cb)
    (hdj : Disjoint Ca Cb) (hp : ∀ v : V, v ≠ z → v ≠ u → v ∈ Ca ∨ v ∈ Cb)
    (hcs : Ca.card + Cb.card + 2 = Fintype.card V)
    (hnab : ∀ a ∈ Ca, ∀ b ∈ Cb, ¬ G.Adj a b)
    (hCa8 : Ca.card = 8) (hCb_ge : 5 ≤ Cb.card)
    (hCa_min : ∀ v ∈ Ca, 4 ≤ (G.neighborFinset v ∩ Ca).card)
    (hUb_ne : (G.neighborFinset u ∩ Cb).Nonempty)
    (hPath_b : ∀ ub ∈ Cb, G.Adj u ub → ∃ Pb : PathVec G (Cb.card - 1), Pb.f 0 = ub ∧ ∀ i, Pb.f i ∈ Cb)
    (x y : V) (hxC : x ∈ Ca) (hyC : y ∈ Ca) (hxy : x ≠ y)
    (hzx : G.Adj z x) (hux : G.Adj u x) (hzy : G.Adj z y) (huy : G.Adj u y) :
    IsTraceable G := by
  classical
  have hsplice : ∀ (Pa : PathVec G 7), (∀ i, Pa.f i ∈ Ca) →
      G.Adj z (Pa.f 0) → G.Adj u (Pa.f (Fin.last 7)) → IsTraceable G := by
    intro Pa hPaC hza0 hua7
    obtain ⟨ub, hub'⟩ := hUb_ne
    have hubC : ub ∈ Cb := (mem_inter.mp hub').2
    have hadj_ub : G.Adj u ub := (G.mem_neighborFinset u ub).mp (mem_inter.mp hub').1
    obtain ⟨Pb, hPb0, hPbC⟩ := hPath_b ub hubC hadj_ub
    let Qa := Pa.consHead z (fun i h => hza (h ▸ hPaC i)) hza0
    let Qb := Pb.consHead u (fun i h => hub (h ▸ hPbC i)) (hPb0 ▸ hadj_ub)
    have hQal : Qa.f (Fin.last _) = Pa.f (Fin.last 7) := by
      dsimp only [Qa, PathVec.consHead]
      have hnz : ¬ ((Fin.last (7 + 1)).1 = 0) := by simp
      simp only [hnz, ↓reduceDIte]; rfl
    have hQb0 : Qb.f 0 = u := by simp [Qb, PathVec.consHead]
    have hQdisj : ∀ i j, Qa.f i ≠ Qb.f j := by
      intro i j; dsimp only [Qa, Qb, PathVec.consHead]
      split_ifs with h1 h2 h2
      · exact huz.symm
      · exact fun h => hzb (h ▸ hPbC _)
      · exact fun h => hua (h ▸ hPaC _)
      · exact fun h => (Finset.disjoint_left.mp hdj) (hPaC _) (h ▸ hPbC _)
    exact isTraceable_of_pathVec_card G (Qa.appendEdge Qb hQdisj (by rw [hQal, hQb0]; exact hua7.symm)) (by omega)
  let H := G.induce (Ca : Set V)
  have hcardH : Fintype.card (Ca : Set V) = 8 := (Fintype.card_coe Ca).trans hCa8
  have hdegH : ∀ v : (Ca : Set V), H.degree v = (G.neighborFinset v.1 ∩ Ca).card := by
    intro v; rw [← H.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
    · intro w hw; exact mem_inter.mpr ⟨(G.mem_neighborFinset v.1 w.1).mpr ((H.mem_neighborFinset v w).mp hw), w.2⟩
    · intro w1 _ w2 _ h; exact Subtype.ext h
    · intro w hw
      exact ⟨⟨w, (mem_inter.mp hw).2⟩, (H.mem_neighborFinset v ⟨w, (mem_inter.mp hw).2⟩).mpr
        ((G.mem_neighborFinset v.1 w).mp (mem_inter.mp hw).1), rfl⟩
  have ⟨C0⟩ := exists_hamCycle_of_ore H (by omega) (fun v w _ _ => by
    rw [hcardH, hdegH v, hdegH w]; have := hCa_min v.1 v.2; have := hCa_min w.1 w.2; omega)
  let C : CycleVec H 8 := hcardH ▸ C0
  by_cases hconsec : ∃ r : Fin 8,
      (G.Adj z (C.f r).1 ∧ G.Adj u (C.f (prevIdx r)).1) ∨
      (G.Adj u (C.f r).1 ∧ G.Adj z (C.f (prevIdx r)).1)
  · obtain ⟨r, hr⟩ := hconsec
    let R := C.rotate r
    let Pa : PathVec G 7 := {
      f := fun i => (R.f i).1
      inj := fun i j hij => R.inj (Subtype.ext hij)
      adj := fun t => by
        have hadj := R.adj t.castSucc
        have hnext : (⟨((t.castSucc : Fin 8).1 + 1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = t.succ := by
          apply Fin.ext; simp only [Fin.val_castSucc, Fin.val_succ]; exact Nat.mod_eq_of_lt (by omega)
        rw [hnext] at hadj; exact hadj
    }
    have hPa0 : Pa.f 0 = (C.f r).1 := by
      dsimp only [Pa, R, CycleVec.rotate]
      exact congrArg (fun k => (C.f k).1) (Fin.ext (by simp [Nat.mod_eq_of_lt r.2]))
    have hPa7 : Pa.f (Fin.last 7) = (C.f (prevIdx r)).1 := by
      dsimp only [Pa, R, CycleVec.rotate, prevIdx]
      exact congrArg (fun k => (C.f k).1) (Fin.ext (by simp [Fin.last]))
    rcases hr with ⟨hzr, hup⟩ | ⟨hur, hzp⟩
    · exact hsplice Pa (fun i => (R.f i).2) (hPa0 ▸ hzr) (hPa7 ▸ hup)
    · exact hsplice Pa.reverse (fun i => (R.f _).2)
        (by rw [PathVec.reverse_zero, hPa7]; exact hzp)
        (by rw [PathVec.reverse_last, hPa0]; exact hur)
  · push Not at hconsec
    have hC_bij : Function.Bijective C.f :=
      (Fintype.bijective_iff_injective_and_card C.f).mpr ⟨C.inj, by rw [Fintype.card_fin, hcardH]⟩
    obtain ⟨ix, hix⟩ := hC_bij.2 ⟨x, hxC⟩
    let R0 : CycleVec H 8 := C.rotate ix
    have hR0_0 : (R0.f 0).1 = x := by
      dsimp only [R0, CycleVec.rotate]
      have heq : (⟨(ix.1 + (0 : Fin 8).1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = ix :=
        Fin.ext (by simp [Nat.mod_eq_of_lt ix.2])
      rw [heq, hix]
    have hR0_bij : Function.Bijective R0.f :=
      (Fintype.bijective_iff_injective_and_card R0.f).mpr ⟨R0.inj, by rw [Fintype.card_fin, hcardH]⟩
    obtain ⟨d, hd⟩ := hR0_bij.2 ⟨y, hyC⟩
    have hdy : (R0.f d).1 = y := congrArg Subtype.val hd
    have hconsec_R0 : ∀ r : Fin 8,
        ¬ (G.Adj z (R0.f r).1 ∧ G.Adj u (R0.f (prevIdx r)).1) ∧
        ¬ (G.Adj u (R0.f r).1 ∧ G.Adj z (R0.f (prevIdx r)).1) := by
      intro r
      let r' : Fin 8 := ⟨(ix.1 + r.1) % 8, Nat.mod_lt _ (by omega)⟩
      have h1 : R0.f r = C.f r' := rfl
      have h2 : R0.f (prevIdx r) = C.f (prevIdx r') := by
        dsimp only [R0, CycleVec.rotate, prevIdx]; congr 1; apply Fin.ext; dsimp
        have h1' : (ix.1 + (r.1 + 7) % 8) % 8 = (ix.1 + (r.1 + 7)) % 8 := Nat.add_mod_mod _ _ _
        have h2' : ((ix.1 + r.1) % 8 + 7) % 8 = (ix.1 + r.1 + 7) % 8 := Nat.mod_add_mod _ _ _
        rw [h1', h2', Nat.add_assoc]
      rw [h1, h2]
      exact ⟨fun ⟨hz, hu⟩ => (hconsec r').1 hz hu, fun ⟨hu, hz⟩ => (hconsec r').2 hu hz⟩
    have hR0_1_no : ¬ G.Adj z (R0.f 1).1 ∧ ¬ G.Adj u (R0.f 1).1 := by
      have hp0 : prevIdx (1 : Fin 8) = 0 := by decide
      have h := hconsec_R0 1; rw [hp0, hR0_0] at h
      exact ⟨fun hz => h.1 ⟨hz, hux⟩, fun hu => h.2 ⟨hu, hzx⟩⟩
    have hR0_7_no : ¬ G.Adj z (R0.f 7).1 ∧ ¬ G.Adj u (R0.f 7).1 := by
      have hp7 : prevIdx (0 : Fin 8) = 7 := by decide
      have h := hconsec_R0 0; rw [hp7, hR0_0] at h
      exact ⟨fun hz => h.2 ⟨hux, hz⟩, fun hu => h.1 ⟨hzx, hu⟩⟩
    have hd0 : d.1 ≠ 0 := fun h => by
      have : (R0.f d).1 = (R0.f 0).1 := congrArg (fun i => (R0.f i).1) (Fin.ext h)
      rw [hdy, hR0_0] at this; exact hxy this.symm
    have hd1 : d.1 ≠ 1 := fun h => by
      have heq : d = 1 := Fin.ext h; rw [heq] at hdy; exact hR0_1_no.1 (hdy ▸ hzy)
    have hd7 : d.1 ≠ 7 := fun h => by
      have heq : d = 7 := Fin.ext h; rw [heq] at hdy; exact hR0_7_no.1 (hdy ▸ hzy)
    have hd_lo : 2 ≤ d.1 := by have := d.2; omega
    have hd_hi : d.1 ≤ 6 := by have := d.2; omega
    let R0_rev : CycleVec H 8 := {
      hm := by decide
      f := fun i => R0.f ⟨(8 - i.1) % 8, Nat.mod_lt _ (by omega)⟩
      inj := fun a b hab => by
        have h1 := congrArg Fin.val (R0.inj hab); dsimp at h1; have ha := a.2; have hb := b.2
        by_cases ha0 : a.1 = 0 <;> by_cases hb0 : b.1 = 0
        · exact Fin.ext (by omega)
        · rw [ha0] at h1; simp only [Nat.sub_zero, Nat.mod_self] at h1; rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
        · rw [hb0] at h1; simp only [Nat.sub_zero, Nat.mod_self] at h1; rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1; exact Fin.ext (by omega)
      adj := fun i => by
        have hi := i.2; have hprev := R0.adj ⟨(8 - (i.1 + 1) % 8) % 8, Nat.mod_lt _ (by omega)⟩
        have hstep : (⟨((8 - (i.1 + 1) % 8) % 8 + 1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) =
            ⟨(8 - i.1) % 8, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; dsimp
          rcases (show i.1 = 0 ∨ i.1 = 7 ∨ (1 ≤ i.1 ∧ i.1 ≤ 6) by omega) with h0 | h7 | ⟨h1, h6⟩
          · rw [h0]
          · rw [h7]
          · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [hstep] at hprev; exact hprev.symm
    }
    let C' : CycleVec H 8 := if d.1 ≤ 4 then R0 else R0_rev
    let k : ℕ := if d.1 ≤ 4 then d.1 else 8 - d.1
    have hk2 : 2 ≤ k := by dsimp only [k]; split_ifs <;> omega
    have hk4 : k ≤ 4 := by dsimp only [k]; split_ifs <;> omega
    have hC'0 : (C'.f 0).1 = x := by
      dsimp only [C']; split_ifs
      · exact hR0_0
      · change (R0.f ⟨(8 - 0) % 8, _⟩).1 = x
        have heq : (⟨(8 - 0) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = 0 := Fin.ext (by simp)
        rw [heq]; exact hR0_0
    have hC'k : (C'.f ⟨k, by omega⟩).1 = y := by
      dsimp only [C', k]; split_ifs with hle
      · convert hdy using 2
      · change (R0.f ⟨(8 - (8 - d.1)) % 8, _⟩).1 = y
        have heq : (⟨(8 - (8 - d.1)) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = d := by
          apply Fin.ext; dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [heq]; exact hdy
    have hC'1_no : ¬ G.Adj z (C'.f 1).1 ∧ ¬ G.Adj u (C'.f 1).1 := by
      dsimp only [C']; split_ifs
      · exact hR0_1_no
      · have heq : (R0_rev.f 1).1 = (R0.f 7).1 := congrArg (fun i => (R0.f i).1) (Fin.ext (by simp : (8 - 1) % 8 = 7))
        rw [heq]; exact hR0_7_no
    have hC'km1_no : ¬ G.Adj z (C'.f ⟨k - 1, by omega⟩).1 ∧ ¬ G.Adj u (C'.f ⟨k - 1, by omega⟩).1 := by
      dsimp only [C', k]; split_ifs with hle
      · have hp' : prevIdx d = ⟨d.1 - 1, by omega⟩ := by
          apply Fin.ext; dsimp [prevIdx]; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have h := hconsec_R0 d; rw [hdy, hp'] at h
        exact ⟨fun hz => h.2 ⟨huy, hz⟩, fun hu => h.1 ⟨hzy, hu⟩⟩
      · have hrev : (R0_rev.f ⟨8 - d.1 - 1, by omega⟩).1 = (R0.f ⟨(d.1 + 1) % 8, Nat.mod_lt _ (by omega)⟩).1 := by
          change (R0.f ⟨(8 - (8 - d.1 - 1)) % 8, _⟩).1 = _; congr 2; apply Fin.ext; dsimp
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have hn : prevIdx ⟨(d.1 + 1) % 8, Nat.mod_lt _ (by omega)⟩ = d := by
          apply Fin.ext; dsimp [prevIdx]
          have h1' : (d.1 + 1) % 8 + 7 = d.1 + 8 := by rw [Nat.mod_eq_of_lt (by omega)]
          rw [h1', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h := hconsec_R0 ⟨(d.1 + 1) % 8, Nat.mod_lt _ (by omega)⟩; rw [hn, hdy] at h; rw [hrev]
        exact ⟨fun hz => h.1 ⟨hz, huy⟩, fun hu => h.2 ⟨hu, hzy⟩⟩
    have hmiss_le1 : ∀ w ∈ Ca, ¬ G.Adj z w → ¬ G.Adj u w →
        ((Ca.erase w).filter (fun v => ¬ G.Adj w v)).card ≤ 1 := by
      intro w hw hnz hnu
      have hsub : G.neighborFinset w ⊆ Ca.erase w := fun t ht => by
        have hadj := (G.mem_neighborFinset w t).mp ht
        by_cases htz : t = z; exact absurd (htz ▸ hadj).symm hnz
        by_cases htu : t = u; exact absurd (htu ▸ hadj).symm hnu
        rcases hp t htz htu with hta | htb
        · exact mem_erase.mpr ⟨hadj.ne.symm, hta⟩
        · exact absurd hadj (hnab w hw t htb)
      have hdeg := hrest w (fun h => hza (h ▸ hw)); rw [← G.card_neighborFinset_eq_degree] at hdeg
      have hsplit := Finset.card_filter_add_card_filter_not (s := Ca.erase w) (p := fun v => G.Adj w v)
      have hfil : (Ca.erase w).filter (fun v => G.Adj w v) = G.neighborFinset w := by
        ext t; simp only [mem_filter, mem_erase, G.mem_neighborFinset]
        exact ⟨fun h => h.2, fun h => let hm := mem_erase.mp (hsub ((G.mem_neighborFinset w t).mpr h)); ⟨⟨hm.1, hm.2⟩, h⟩⟩
      rw [hfil, card_erase_of_mem hw, hCa8] at hsplit; omega
    let wL := (C'.f 1).1; let wR := (C'.f ⟨k - 1, by omega⟩).1
    have hwLC : wL ∈ Ca := (C'.f 1).2; have hwRC : wR ∈ Ca := (C'.f ⟨k - 1, by omega⟩).2
    have hmL : ((Ca.erase wL).filter (fun v => ¬ G.Adj wL v)).card ≤ 1 := hmiss_le1 wL hwLC hC'1_no.1 hC'1_no.2
    have hmR : ((Ca.erase wR).filter (fun v => ¬ G.Adj wR v)).card ≤ 1 := hmiss_le1 wR hwRC hC'km1_no.1 hC'km1_no.2
    let Qidx : Fin (8 - k + 1) → Fin 8 := fun t => ⟨(8 - t.1) % 8, Nat.mod_lt _ (by omega)⟩
    have hQidx_inj : Function.Injective Qidx := fun a b hab => by
      have h1 := congrArg Fin.val hab; dsimp [Qidx] at h1; have ha := a.2; have hb := b.2
      by_cases ha0 : a.1 = 0 <;> by_cases hb0 : b.1 = 0
      · exact Fin.ext (by omega)
      · rw [ha0] at h1; simp only [Nat.sub_zero, Nat.mod_self] at h1; rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
      · rw [hb0] at h1; simp only [Nat.sub_zero, Nat.mod_self] at h1; rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1; exact Fin.ext (by omega)
    have hQ_adj : ∀ t : Fin (8 - k), G.Adj (C'.f (Qidx t.castSucc)).1 (C'.f (Qidx t.succ)).1 := by
      intro t; have ht := t.2; have hprev := C'.adj (Qidx t.succ)
      have hstep : (⟨((Qidx t.succ).1 + 1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = Qidx t.castSucc := by
        apply Fin.ext; dsimp [Qidx]
        by_cases ht0 : t.1 = 0; rw [ht0]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      rw [hstep] at hprev; exact hprev.symm
    let Su := (Finset.univ : Finset (Fin (8 - k))).filter (fun t => ¬ G.Adj wL (C'.f (Qidx t.castSucc)).1)
    let Sv := (Finset.univ : Finset (Fin (8 - k))).filter (fun t => ¬ G.Adj wR (C'.f (Qidx t.succ)).1)
    have hSu_le : Su.card ≤ 1 := by
      have himg : Su.image (fun t => (C'.f (Qidx t.castSucc)).1) ⊆ (Ca.erase wL).filter (fun v => ¬ G.Adj wL v) := by
        intro v hv; obtain ⟨t, ht, rfl⟩ := mem_image.mp hv
        have hne_idx : Qidx t.castSucc ≠ 1 := by
          intro h; have hv1 := congrArg Fin.val h; dsimp [Qidx] at hv1; have ht := t.2
          by_cases ht0 : t.1 = 0; rw [ht0] at hv1; simp at hv1; rw [Nat.mod_eq_of_lt (by omega)] at hv1; omega
        have hne_v : (C'.f (Qidx t.castSucc)).1 ≠ wL := fun h => hne_idx (C'.inj (Subtype.ext h))
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨hne_v, Subtype.coe_prop _⟩, (mem_filter.mp ht).2⟩
      have h1 := card_le_card himg
      rw [card_image_of_injective _ (fun a b h => by
        have hq := C'.inj (Subtype.ext h); exact Fin.ext (by simpa using congrArg Fin.val (hQidx_inj hq)))] at h1; omega
    have hSv_le : Sv.card ≤ 1 := by
      have himg : Sv.image (fun t => (C'.f (Qidx t.succ)).1) ⊆ (Ca.erase wR).filter (fun v => ¬ G.Adj wR v) := by
        intro v hv; obtain ⟨t, ht, rfl⟩ := mem_image.mp hv
        have hne_idx : Qidx t.succ ≠ ⟨k - 1, by omega⟩ := by
          intro h; have hv1 := congrArg Fin.val h; dsimp [Qidx] at hv1; have ht := t.2
          rw [Nat.mod_eq_of_lt (by omega)] at hv1; omega
        have hne_v : (C'.f (Qidx t.succ)).1 ≠ wR := fun h => hne_idx (C'.inj (Subtype.ext h))
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨hne_v, Subtype.coe_prop _⟩, (mem_filter.mp ht).2⟩
      have h1 := card_le_card himg
      rw [card_image_of_injective _ (fun a b h => by
        have hq := C'.inj (Subtype.ext h); have h2 := congrArg Fin.val (hQidx_inj hq); dsimp at h2; exact Fin.ext (by omega))] at h1; omega
    have hgood_ex : (Finset.univ \ (Su ∪ Sv)).Nonempty := by
      rw [← card_pos, Finset.card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      have := card_union_le Su Sv; omega
    obtain ⟨t0, ht0⟩ := hgood_ex
    have ht0_u : G.Adj wL (C'.f (Qidx t0.castSucc)).1 := by
      by_contra hna; exact (mem_sdiff.mp ht0).2 (mem_union_left _ (mem_filter.mpr ⟨mem_univ t0, hna⟩))
    have ht0_v : G.Adj wR (C'.f (Qidx t0.succ)).1 := by
      by_contra hna; exact (mem_sdiff.mp ht0).2 (mem_union_right _ (mem_filter.mpr ⟨mem_univ t0, hna⟩))
    let idxFn : Fin 8 → Fin 8 := fun i =>
      if h1 : i.1 ≤ t0.1 then Qidx ⟨i.1, by have := t0.2; omega⟩
      else if h2 : i.1 ≤ t0.1 + (k - 1) then ⟨i.1 - t0.1, by have := i.2; omega⟩
      else Qidx ⟨i.1 - (k - 1), by have := i.2; omega⟩
    have hidxFn_inj : Function.Injective idxFn := by
      intro a b hab; have ht0_lt := t0.2; have hval := congrArg Fin.val hab; dsimp only [idxFn] at hval
      split_ifs at hval with ha1 hb1 hb1' ha2 hb2 hb2' ha2' hb2''
      · exact Fin.ext (by simpa using congrArg Fin.val (hQidx_inj (Fin.ext hval)))
      · exfalso; dsimp [Qidx] at hval
        by_cases ha0 : a.1 = 0; rw [ha0] at hval; simp at hval; omega; rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
      · exfalso; have hq := hQidx_inj (Fin.ext hval); have hq' := congrArg Fin.val hq; dsimp at hq'; omega
      · exfalso; dsimp [Qidx] at hval
        by_cases hb0 : b.1 = 0; rw [hb0] at hval; simp at hval; omega; rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
      · dsimp at hval; exact Fin.ext (by have := a.2; have := b.2; omega)
      · exfalso; dsimp [Qidx] at hval; rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
      · exfalso; have hq := hQidx_inj (Fin.ext hval); have hq' := congrArg Fin.val hq; dsimp at hq'; omega
      · exfalso; dsimp [Qidx] at hval; rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
      · have hq := hQidx_inj (Fin.ext hval); have hq' := congrArg Fin.val hq; dsimp at hq'; exact Fin.ext (by omega)
    let Pa : PathVec G 7 := {
      f := fun i => (C'.f (idxFn i)).1
      inj := fun a b hab => hidxFn_inj (C'.inj (Subtype.ext hab))
      adj := fun t => by
        have ht7 := t.2; have ht0_lt := t0.2; dsimp only [idxFn]
        by_cases h1 : t.1 < t0.1
        · have hle1 : t.castSucc.1 ≤ t0.1 := by simp; omega
          have hle2 : t.succ.1 ≤ t0.1 := by simp; omega
          rw [dif_pos hle1, dif_pos hle2]; exact hQ_adj ⟨t.1, by omega⟩
        · by_cases h2 : t.1 = t0.1
          · have hle1 : t.castSucc.1 ≤ t0.1 := by simp; omega
            have hgt2 : ¬ t.succ.1 ≤ t0.1 := by simp; omega
            have hle2 : t.succ.1 ≤ t0.1 + (k - 1) := by simp; omega
            rw [dif_pos hle1, dif_neg hgt2, dif_pos hle2]
            have heq1 : (⟨t.castSucc.1, by omega⟩ : Fin (8 - k + 1)) = t0.castSucc := Fin.ext (by simp [h2])
            have heq2 : (⟨t.succ.1 - t0.1, by omega⟩ : Fin 8) = 1 := Fin.ext (by simp [h2])
            rw [heq1, heq2]; exact ht0_u.symm
          · by_cases h3 : t.1 < t0.1 + (k - 1)
            · have hgt1 : ¬ t.castSucc.1 ≤ t0.1 := by simp; omega
              have hle1 : t.castSucc.1 ≤ t0.1 + (k - 1) := by simp; omega
              have hgt2 : ¬ t.succ.1 ≤ t0.1 := by simp; omega
              have hle2 : t.succ.1 ≤ t0.1 + (k - 1) := by simp; omega
              rw [dif_neg hgt1, dif_pos hle1, dif_neg hgt2, dif_pos hle2]
              have hadj := C'.adj ⟨t.1 - t0.1, by omega⟩
              have hstep : (⟨((t.1 - t0.1) + 1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) =
                  ⟨t.succ.1 - t0.1, by omega⟩ := by
                apply Fin.ext; simp; rw [Nat.mod_eq_of_lt (by omega)]; omega
              rw [hstep] at hadj; exact hadj
            · by_cases h4 : t.1 = t0.1 + (k - 1)
              · have hgt1 : ¬ t.castSucc.1 ≤ t0.1 := by simp; omega
                have hle1 : t.castSucc.1 ≤ t0.1 + (k - 1) := by simp; omega
                have hgt2 : ¬ t.succ.1 ≤ t0.1 := by simp; omega
                have hgt2' : ¬ t.succ.1 ≤ t0.1 + (k - 1) := by simp; omega
                rw [dif_neg hgt1, dif_pos hle1, dif_neg hgt2, dif_neg hgt2']
                have heq1 : (⟨t.castSucc.1 - t0.1, by omega⟩ : Fin 8) = ⟨k - 1, by omega⟩ := by apply Fin.ext; simp [h4]
                have heq2 : (⟨t.succ.1 - (k - 1), by omega⟩ : Fin (8 - k + 1)) = t0.succ := by apply Fin.ext; simp [h4]; omega
                rw [heq1, heq2]; exact ht0_v
              · have hgt1 : ¬ t.castSucc.1 ≤ t0.1 := by simp; omega
                have hgt1' : ¬ t.castSucc.1 ≤ t0.1 + (k - 1) := by simp; omega
                have hgt2 : ¬ t.succ.1 ≤ t0.1 := by simp; omega
                have hgt2' : ¬ t.succ.1 ≤ t0.1 + (k - 1) := by simp; omega
                rw [dif_neg hgt1, dif_neg hgt1', dif_neg hgt2, dif_neg hgt2']
                have hadj := hQ_adj ⟨t.1 - (k - 1), by omega⟩
                have h1 : (⟨t.1 - (k - 1), by omega⟩ : Fin (8 - k)).castSucc = ⟨t.castSucc.1 - (k - 1), by omega⟩ := Fin.ext rfl
                have h2 : (⟨t.1 - (k - 1), by omega⟩ : Fin (8 - k)).succ = ⟨t.succ.1 - (k - 1), by omega⟩ := Fin.ext (by simp; omega)
                rw [h1, h2] at hadj; exact hadj
    }
    have hPa0 : Pa.f 0 = x := by
      have ht0_ge : (0 : Fin 8).1 ≤ t0.1 := Nat.zero_le _
      dsimp only [Pa, idxFn]; rw [dif_pos ht0_ge]
      have hq0 : Qidx ⟨(0 : Fin 8).1, by omega⟩ = 0 := by apply Fin.ext; simp [Qidx]
      rw [hq0]; exact hC'0
    have hPa7 : Pa.f (Fin.last 7) = y := by
      have ht0_lt := t0.2
      have hgt1 : ¬ (Fin.last 7).1 ≤ t0.1 := by simp [Fin.last]; omega
      have hgt2 : ¬ (Fin.last 7).1 ≤ t0.1 + (k - 1) := by simp [Fin.last]; omega
      dsimp only [Pa, idxFn]; rw [dif_neg hgt1, dif_neg hgt2]
      have hqk : Qidx ⟨(Fin.last 7).1 - (k - 1), by omega⟩ = ⟨k, by omega⟩ := by
        apply Fin.ext; simp [Qidx, Fin.last]; rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [hqk]; exact hC'k
    exact hsplice Pa (fun i => (C'.f (idxFn i)).2) (hPa0 ▸ hzx) (hPa7 ▸ huy)

lemma exists_hamCycle_9_of_ore_closed {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard9 : Fintype.card W = 9)
    (hmin4 : ∀ v : W, 4 ≤ H.degree v)
    (hle4 : (Finset.univ.filter (fun v : W => H.degree v = 4)).card ≤ 4)
    (hclosed : ∀ u v : W, u ≠ v → ¬ H.Adj u v → H.degree u + H.degree v ≤ 8) :
    Nonempty (CycleVec H 9) := by
  classical
  let A := Finset.univ.filter (fun v : W => H.degree v = 4)
  let B := Finset.univ \ A
  by_cases hAe : A = ∅
  · have h5 : ∀ v : W, 5 ≤ H.degree v := fun v => by
      have hne : H.degree v ≠ 4 := fun h => notMem_empty v (hAe ▸ mem_filter.mpr ⟨mem_univ v, h⟩)
      have := hmin4 v; omega
    have ⟨C⟩ := exists_hamCycle_of_ore H (by omega) (fun u v _ _ => by have := h5 u; have := h5 v; omega)
    exact ⟨hcard9 ▸ C⟩
  · have hA_pos : 1 ≤ A.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hAe)
    have hB_card : A.card + B.card = 9 := by
      have hB' := card_sdiff_add_card_inter Finset.univ A
      rw [univ_inter, card_univ, hcard9] at hB'; dsimp only [B]; omega
    have hB_clique : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → H.Adj x y := fun x hx y hy hxy => by
      have hx5 : 5 ≤ H.degree x := by
        have hne : H.degree x ≠ 4 := fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ x, h⟩)
        have := hmin4 x; omega
      have hy5 : 5 ≤ H.degree y := by
        have hne : H.degree y ≠ 4 := fun h => (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨mem_univ y, h⟩)
        have := hmin4 y; omega
      by_contra hna; have := hclosed x y hxy hna; omega
    have hA_deg4 : ∀ a ∈ A, H.degree a = 4 := fun a ha => (mem_filter.mp ha).2
    have hA_degB : ∀ a ∈ A, (H.neighborFinset a ∩ B).card + (H.neighborFinset a ∩ A).card = 4 := fun a ha => by
      have hdisj : Disjoint (H.neighborFinset a ∩ B) (H.neighborFinset a ∩ A) :=
        Finset.disjoint_left.mpr fun t h1 h2 => (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
      have hun : (H.neighborFinset a ∩ B) ∪ (H.neighborFinset a ∩ A) = H.neighborFinset a := by
        ext t; simp only [mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
        exact ⟨fun h => h.elim And.left And.left, fun h => by by_cases hmem : t ∈ A; exact Or.inr ⟨h, hmem⟩; exact Or.inl ⟨h, mem_sdiff.mpr ⟨mem_univ t, hmem⟩⟩⟩
      have h1 := card_union_of_disjoint hdisj
      rw [hun, H.card_neighborFinset_eq_degree, hA_deg4 a ha] at h1; exact h1.symm
    have hB_hitA : B.card = 5 → ∀ b ∈ B, (H.neighborFinset b ∩ A).Nonempty := fun hB5 b hb => by
      have hb5 : 5 ≤ H.degree b := by
        have hne : H.degree b ≠ 4 := fun h => (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨mem_univ b, h⟩)
        have := hmin4 b; omega
      have hle : (H.neighborFinset b ∩ B).card ≤ 4 := by
        have hsub : H.neighborFinset b ∩ B ⊆ B.erase b := fun t ht =>
          mem_erase.mpr ⟨(H.ne_of_adj ((H.mem_neighborFinset b t).mp (mem_inter.mp ht).1)).symm, (mem_inter.mp ht).2⟩
        exact (card_le_card hsub).trans (by rw [card_erase_of_mem hb, hB5])
      have hun : (H.neighborFinset b ∩ B) ∪ (H.neighborFinset b ∩ A) = H.neighborFinset b := by
        ext t; simp only [mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
        exact ⟨fun h => h.elim And.left And.left, fun h => by by_cases hmem : t ∈ A; exact Or.inr ⟨h, hmem⟩; exact Or.inl ⟨h, mem_sdiff.mpr ⟨mem_univ t, hmem⟩⟩⟩
      have h1 := (card_le_card (subset_of_eq hun.symm)).trans (card_union_le _ _)
      rw [H.card_neighborFinset_eq_degree] at h1
      exact card_pos.mp (by omega)
    have hcyc_list : ∀ (L : List W) (hlen : L.length = 9), L.Nodup →
        (∀ i : Fin 9, H.Adj (L[i.1]'(by have := i.2; omega)) (L[(i.1 + 1) % 9]'(by have := i.2; omega))) →
        Nonempty (CycleVec H 9) := fun L hlen hnd hadj => ⟨{
      hm := by decide
      f := fun i => L[i.1]'(by omega)
      inj := fun a b hab => Fin.ext (by have hget := List.nodup_iff_injective_getElem.mp hnd; have hb' : (fun i : Fin L.length => L[i]) ⟨a.1, by omega⟩ = (fun i : Fin L.length => L[i]) ⟨b.1, by omega⟩ := hab; simpa using congrArg Fin.val (hget hb'))
        -- (patched: nodup injectivity applied to hab)
      adj := hadj
    }⟩
    have hcyc_pref : ∀ (P : List W), 2 ≤ P.length → P.length ≤ 8 → P.Nodup →
        (∀ i : ℕ, (hi : i + 1 < P.length) → H.Adj (P[i]'(by omega)) (P[i + 1]'(by omega))) →
        ∀ (b0 : W), b0 ∈ B → b0 ∉ P → (∀ h0 : 0 < P.length, H.Adj b0 (P[0]'h0)) →
        (∀ hl : P.length - 1 < P.length, P[P.length - 1]'hl ∈ B) →
        ∀ (B' : Finset W), B' ⊆ B → (∀ b ∈ B', b ≠ b0 ∧ b ∉ P) → P.length + B'.card + 1 = 9 →
        Nonempty (CycleVec H 9) := by
      intro P hP2 hP8 hPnd hPadj b0 hb0B hb0nP hb0_P0 hPlast_B B' hB'sub hB'disj hlen
      let T : List W := B'.toList ++ [b0]
      let Clist : List W := P ++ T
      have hT_len : T.length = B'.card + 1 := by simp [T]
      have hT_nd : T.Nodup := List.nodup_append.mpr ⟨Finset.nodup_toList B', List.nodup_singleton b0,
        fun x hx y hy hxy => by rw [List.mem_singleton] at hy; subst hy; exact (hB'disj x (Finset.mem_toList.mp hx)).1 hxy⟩
      have hC_len : Clist.length = 9 := by simp only [Clist, List.length_append, hT_len]; omega
      have hC_nd : Clist.Nodup := List.nodup_append.mpr ⟨hPnd, hT_nd, fun x hx y hy hxy => by
        subst hxy; simp only [T, List.mem_append, List.mem_singleton] at hy
        rcases hy with h1 | rfl; exact (hB'disj x (Finset.mem_toList.mp h1)).2 hx; exact hb0nP hx⟩
      have hT_memB : ∀ t ∈ T, t ∈ B := fun t ht => by
        simp only [T, List.mem_append, List.mem_singleton] at ht
        rcases ht with h1 | rfl; exact hB'sub (Finset.mem_toList.mp h1); exact hb0B
      refine hcyc_list Clist hC_len hC_nd fun i => ?_
      have hi := i.2
      by_cases h1 : i.1 + 1 < P.length
      · have hmod : (i.1 + 1) % 9 = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [Clist, hmod, List.getElem_append_left (by omega : i.1 < P.length), List.getElem_append_left h1]
        exact hPadj i.1 h1
      · by_cases h2 : i.1 = P.length - 1
        · have hmod : (i.1 + 1) % 9 = P.length := by rw [Nat.mod_eq_of_lt (by omega)]; omega
          simp only [Clist, hmod, List.getElem_append_left (by omega : i.1 < P.length),
            List.getElem_append_right (le_refl P.length), Nat.sub_self]
          have hmem1 : Clist[i.1]'(by omega) ∈ B := by
            simp only [Clist, List.getElem_append_left (by omega : i.1 < P.length)]
            have heq : P[i.1]'(by omega) = P[P.length - 1]'(by omega) := by simp [h2]
            exact heq ▸ hPlast_B (by omega)
          have hmem2 : Clist[P.length]'(by omega) ∈ B := by
            simp only [Clist, List.getElem_append_right (le_refl P.length), Nat.sub_self]
            exact hT_memB _ (List.getElem_mem _)
          have hne : Clist[i.1]'(by omega) ≠ Clist[P.length]'(by omega) := fun h => by
            have := (List.nodup_iff_injective_getElem.mp hC_nd) (a₁ := ⟨i.1, by omega⟩) (a₂ := ⟨P.length, by omega⟩) h
            simp at this; omega
          have hres := hB_clique _ hmem1 _ hmem2 hne
          simp only [Clist, List.getElem_append_left (by omega : i.1 < P.length),
            List.getElem_append_right (le_refl P.length), Nat.sub_self] at hres
          exact hres
        · by_cases h3 : i.1 < 8
          · have hge : P.length ≤ i.1 := by omega
            have hmod : (i.1 + 1) % 9 = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
            simp only [Clist, hmod, List.getElem_append_right hge, List.getElem_append_right (by omega : P.length ≤ i.1 + 1)]
            have hmem1 : T[i.1 - P.length]'(by omega) ∈ B := hT_memB _ (List.getElem_mem _)
            have hmem2 : T[i.1 + 1 - P.length]'(by omega) ∈ B := hT_memB _ (List.getElem_mem _)
            have hne : T[i.1 - P.length]'(by omega) ≠ T[i.1 + 1 - P.length]'(by omega) := fun h => by
              have := (List.nodup_iff_injective_getElem.mp hT_nd) (a₁ := ⟨i.1 - P.length, by omega⟩) (a₂ := ⟨i.1 + 1 - P.length, by omega⟩) h
              simp at this; omega
            exact hB_clique _ hmem1 _ hmem2 hne
          · have hi8 : i.1 = 8 := by omega
            have hmod : (i.1 + 1) % 9 = 0 := by rw [hi8]
            simp only [Clist, hmod, List.getElem_append_left (by omega : 0 < P.length),
              List.getElem_append_right (by omega : P.length ≤ i.1)]
            have hlast : T[i.1 - P.length]'(by omega) = b0 := by
              have hidx : i.1 - P.length = B'.toList.length := by rw [Finset.length_toList]; omega
              simp only [T, hidx, List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
            rw [hlast]; exact hb0_P0 (by omega)
    have hAle4 : A.card ≤ 4 := hle4
    have hA_cases : A.card = 1 ∨ A.card = 2 ∨ A.card = 3 ∨ A.card = 4 := by omega
    rcases hA_cases with hA1 | hA2 | hA3 | hA4
    · obtain ⟨a, ha⟩ := card_eq_one.mp hA1
      have haA : a ∈ A := ha ▸ mem_singleton_self a
      have hB8 : B.card = 8 := by omega
      have hdegBa : (H.neighborFinset a ∩ B).card = 4 := by
        have h1 := hA_degB a haA
        have h2 : H.neighborFinset a ∩ A = ∅ := eq_empty_iff_forall_notMem.mpr fun t ht => by
          have hta := (mem_inter.mp ht).2; rw [ha, mem_singleton] at hta; exact H.irrefl (hta ▸ (H.mem_neighborFinset a t).mp (mem_inter.mp ht).1)
        rw [h2, card_empty] at h1; omega
      obtain ⟨b0, hb0, b1, hb1, hb01⟩ := one_lt_card.mp (by omega : 1 < (H.neighborFinset a ∩ B).card)
      have hb0B := (mem_inter.mp hb0).2; have hb1B := (mem_inter.mp hb1).2
      have hab0 : a ≠ b0 := fun h => (mem_sdiff.mp hb0B).2 (h ▸ haA)
      have hab1 : a ≠ b1 := fun h => (mem_sdiff.mp hb1B).2 (h ▸ haA)
      let B' := (B.erase b0).erase b1
      refine hcyc_pref [a, b1] (by simp) (by simp) (by simp [hab1])
        (fun i hi => by have hi0 : i = 0 := (by simp at hi; omega); subst hi0; exact (H.mem_neighborFinset a b1).mp (mem_inter.mp hb1).1)
        b0 hb0B (by simp [hab0.symm, hb01]) (fun _ => ((H.mem_neighborFinset a b0).mp (mem_inter.mp hb0).1).symm)
        (fun _ => hb1B) B' ((erase_subset _ _).trans (erase_subset _ _))
        (fun b hb => ⟨(mem_erase.mp (erase_subset _ _ hb)).1, by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨fun h => (mem_sdiff.mp (erase_subset _ _ (erase_subset _ _ hb))).2 (h ▸ haA),
            (mem_erase.mp hb).1⟩⟩)
        (by rw [card_erase_of_mem (mem_erase.mpr ⟨hb01.symm, hb1B⟩), card_erase_of_mem hb0B, hB8]; simp)
    · obtain ⟨a1, ha1, a2, ha2, ha12⟩ := one_lt_card.mp (by omega : 1 < A.card)
      have hA_eq : A = {a1, a2} := (eq_of_subset_of_card_le (insert_subset ha1 (singleton_subset_iff.mpr ha2))
        (by rw [card_pair ha12, hA2])).symm
      have hB7 : B.card = 7 := by omega
      have hneB : ∀ x ∈ B, x ≠ a1 ∧ x ≠ a2 := fun x hx =>
        ⟨fun h => (mem_sdiff.mp hx).2 (h ▸ ha1), fun h => (mem_sdiff.mp hx).2 (h ▸ ha2)⟩
      by_cases hadj12 : H.Adj a1 a2
      · have hdegB1 : 3 ≤ (H.neighborFinset a1 ∩ B).card := by
          have h1 := hA_degB a1 ha1
          have h2 : (H.neighborFinset a1 ∩ A).card ≤ 1 := (card_le_card fun t ht => by
            have := mem_inter.mp ht; rw [hA_eq] at this
            rcases mem_insert.mp this.2 with hta1 | h'; exact absurd ((H.mem_neighborFinset a1 t).mp this.1) (fun h => H.irrefl (hta1 ▸ h))
            exact h').trans (by rw [card_singleton])
          omega
        have hdegB2 : 3 ≤ (H.neighborFinset a2 ∩ B).card := by
          have h1 := hA_degB a2 ha2
          have h2 : (H.neighborFinset a2 ∩ A).card ≤ 1 := (card_le_card fun t ht => by
            have := mem_inter.mp ht; rw [hA_eq] at this
            rcases mem_insert.mp this.2 with hta1 | h'; exact mem_singleton.mpr hta1
            exact absurd ((H.mem_neighborFinset a2 t).mp this.1) (fun h => H.irrefl ((mem_singleton.mp h') ▸ h))).trans (by rw [card_singleton])
          omega
        obtain ⟨b0, hb0⟩ := card_pos.mp (by omega : 0 < (H.neighborFinset a1 ∩ B).card)
        have hb0B := (mem_inter.mp hb0).2
        obtain ⟨b1, hb1⟩ := card_pos.mp (by
          have := card_le_card (erase_subset b0 (H.neighborFinset a2 ∩ B))
          by_cases hm : b0 ∈ H.neighborFinset a2 ∩ B
          · rw [card_erase_of_mem hm]; omega
          · rw [erase_eq_of_notMem hm]; omega : 0 < ((H.neighborFinset a2 ∩ B).erase b0).card)
        have hb1B := (mem_inter.mp (mem_erase.mp hb1).2).2; have hb01 : b0 ≠ b1 := (mem_erase.mp hb1).1.symm
        let B' := (B.erase b0).erase b1
        refine hcyc_pref [a1, a2, b1] (by simp) (by simp)
          (by simp [ha12, (hneB b1 hb1B).1.symm, (hneB b1 hb1B).2.symm])
          (fun i hi => by
            have : i = 0 ∨ i = 1 := by simp at hi; omega
            rcases this with rfl | rfl; exact hadj12
            exact (H.mem_neighborFinset a2 b1).mp (mem_inter.mp (mem_erase.mp hb1).2).1)
          b0 hb0B (by simp [(hneB b0 hb0B).1, (hneB b0 hb0B).2, hb01])
          (fun _ => ((H.mem_neighborFinset a1 b0).mp (mem_inter.mp hb0).1).symm)
          (fun _ => hb1B) B' ((erase_subset _ _).trans (erase_subset _ _))
          (fun b hb => ⟨(mem_erase.mp (erase_subset _ _ hb)).1, by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
            have hbB := erase_subset _ _ (erase_subset _ _ hb)
            exact ⟨(hneB b hbB).1, (hneB b hbB).2, (mem_erase.mp hb).1⟩⟩)
          (by rw [card_erase_of_mem (mem_erase.mpr ⟨hb01.symm, hb1B⟩), card_erase_of_mem hb0B, hB7]; simp)
      · have hdegB1 : (H.neighborFinset a1 ∩ B).card = 4 := by
          have h1 := hA_degB a1 ha1
          have h2 : H.neighborFinset a1 ∩ A = ∅ := eq_empty_iff_forall_notMem.mpr fun t ht => by
            have hta := (mem_inter.mp ht).2; rw [hA_eq] at hta; rcases mem_insert.mp hta with h1' | h'
            · exact H.irrefl (h1' ▸ (H.mem_neighborFinset a1 t).mp (mem_inter.mp ht).1)
            · exact hadj12 ((mem_singleton.mp h') ▸ (H.mem_neighborFinset a1 t).mp (mem_inter.mp ht).1)
          rw [h2, card_empty] at h1; omega
        have hdegB2 : (H.neighborFinset a2 ∩ B).card = 4 := by
          have h1 := hA_degB a2 ha2
          have h2 : H.neighborFinset a2 ∩ A = ∅ := eq_empty_iff_forall_notMem.mpr fun t ht => by
            have hta := (mem_inter.mp ht).2; rw [hA_eq] at hta; rcases mem_insert.mp hta with h1' | h'
            · exact hadj12 ((h1' ▸ (H.mem_neighborFinset a2 t).mp (mem_inter.mp ht).1).symm)
            · exact H.irrefl ((mem_singleton.mp h') ▸ (H.mem_neighborFinset a2 t).mp (mem_inter.mp ht).1)
          rw [h2, card_empty] at h1; omega
        obtain ⟨b2, hb2, b3, hb3, hb23⟩ := one_lt_card.mp (by omega : 1 < (H.neighborFinset a2 ∩ B).card)
        have hb2B := (mem_inter.mp hb2).2; have hb3B := (mem_inter.mp hb3).2
        let S1 := ((H.neighborFinset a1 ∩ B).erase b2).erase b3
        have hS1_ge2 : 2 ≤ S1.card := by
          have h1 : ((H.neighborFinset a1 ∩ B).erase b2).card ≥ 3 := by
            by_cases hm : b2 ∈ H.neighborFinset a1 ∩ B; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
          dsimp only [S1]; by_cases hm : b3 ∈ (H.neighborFinset a1 ∩ B).erase b2; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
        obtain ⟨b0, hb0, b1, hb1, hb01⟩ := one_lt_card.mp (by omega : 1 < S1.card)
        have hb0_1 := (mem_erase.mp (mem_erase.mp hb0).2).2; have hb1_1 := (mem_erase.mp (mem_erase.mp hb1).2).2
        have hb0B := (mem_inter.mp hb0_1).2; have hb1B := (mem_inter.mp hb1_1).2
        have hb02 : b0 ≠ b2 := (mem_erase.mp (mem_erase.mp hb0).2).1; have hb03 : b0 ≠ b3 := (mem_erase.mp hb0).1
        have hb12 : b1 ≠ b2 := (mem_erase.mp (mem_erase.mp hb1).2).1; have hb13 : b1 ≠ b3 := (mem_erase.mp hb1).1
        let B' := (((B.erase b0).erase b1).erase b2).erase b3
        have hB'3 : B'.card = 3 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hb23.symm, mem_erase.mpr ⟨hb13.symm, mem_erase.mpr ⟨hb03.symm, hb3B⟩⟩⟩),
            card_erase_of_mem (mem_erase.mpr ⟨hb12.symm, mem_erase.mpr ⟨hb02.symm, hb2B⟩⟩),
            card_erase_of_mem (mem_erase.mpr ⟨hb01.symm, hb1B⟩), card_erase_of_mem hb0B, hB7]
        refine hcyc_pref [a1, b1, b2, a2, b3] (by simp) (by simp)
          (by simp [(hneB b1 hb1B).1.symm, (hneB b2 hb2B).1.symm, ha12, (hneB b3 hb3B).1.symm,
            hb12, (hneB b1 hb1B).2, hb13, (hneB b2 hb2B).2, hb23, (hneB b3 hb3B).2.symm])
          (fun i hi => by
            have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp at hi; omega
            rcases this with rfl | rfl | rfl | rfl
            · exact (H.mem_neighborFinset a1 b1).mp (mem_inter.mp hb1_1).1
            · exact hB_clique b1 hb1B b2 hb2B hb12
            · exact ((H.mem_neighborFinset a2 b2).mp (mem_inter.mp hb2).1).symm
            · exact (H.mem_neighborFinset a2 b3).mp (mem_inter.mp hb3).1)
          b0 hb0B (by simp [(hneB b0 hb0B).1, hb01, hb02, (hneB b0 hb0B).2, hb03])
          (fun _ => ((H.mem_neighborFinset a1 b0).mp (mem_inter.mp hb0_1).1).symm)
          (fun _ => hb3B) B' ((erase_subset _ _).trans ((erase_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _))))
          (fun b hb => ⟨(mem_erase.mp (erase_subset _ _ (erase_subset _ _ (erase_subset _ _ hb)))).1, by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
            have hbB := erase_subset _ _ (erase_subset _ _ (erase_subset _ _ (erase_subset _ _ hb)))
            exact ⟨(hneB b hbB).1, (mem_erase.mp (erase_subset _ _ (erase_subset _ _ hb))).1,
              (mem_erase.mp (erase_subset _ _ hb)).1, (hneB b hbB).2, (mem_erase.mp hb).1⟩⟩)
          (by rw [hB'3]; simp)
    · obtain ⟨a1, ha1⟩ := card_pos.mp (by omega : 0 < A.card)
      obtain ⟨a2, ha2', a3, ha3', ha23⟩ := one_lt_card.mp (by rw [card_erase_of_mem ha1, hA3]; omega : 1 < (A.erase a1).card)
      have ha2 := (mem_erase.mp ha2').2; have ha3 := (mem_erase.mp ha3').2
      have ha12 : a1 ≠ a2 := (mem_erase.mp ha2').1.symm; have ha13 : a1 ≠ a3 := (mem_erase.mp ha3').1.symm
      have hA_eq : A = {a1, a2, a3} := (eq_of_subset_of_card_le (insert_subset ha1 (insert_subset ha2 (singleton_subset_iff.mpr ha3)))
        (by rw [card_insert_of_notMem, card_pair ha23, hA3]; simp [ha12, ha13])).symm
      have hB6 : B.card = 6 := by omega
      have hdegB_ge2 : ∀ a ∈ A, 2 ≤ (H.neighborFinset a ∩ B).card := fun a ha => by
        have h1 := hA_degB a ha
        have h2 : (H.neighborFinset a ∩ A).card ≤ 2 := (card_le_card fun t ht =>
          mem_erase.mpr ⟨(H.ne_of_adj ((H.mem_neighborFinset a t).mp (mem_inter.mp ht).1)).symm, (mem_inter.mp ht).2⟩).trans
          (by rw [card_erase_of_mem ha, hA3])
        omega
      have hneB : ∀ x ∈ B, x ≠ a1 ∧ x ≠ a2 ∧ x ≠ a3 := fun x hx =>
        ⟨fun h => (mem_sdiff.mp hx).2 (h ▸ ha1), fun h => (mem_sdiff.mp hx).2 (h ▸ ha2), fun h => (mem_sdiff.mp hx).2 (h ▸ ha3)⟩
      have hP3 : ∀ x y z, x ∈ A → y ∈ A → z ∈ A → x ≠ y → x ≠ z → y ≠ z →
          A = {x, y, z} → H.Adj x y → H.Adj y z → Nonempty (CycleVec H 9) := by
        intro x y z hx hy hz hxy hxz hyz hAx h1 h2
        obtain ⟨b0, hb0⟩ := card_pos.mp (by have := hdegB_ge2 x hx; omega : 0 < (H.neighborFinset x ∩ B).card)
        have hb0B := (mem_inter.mp hb0).2
        obtain ⟨b1, hb1⟩ := card_pos.mp (by
          have := hdegB_ge2 z hz
          by_cases hm : b0 ∈ H.neighborFinset z ∩ B; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega :
          0 < ((H.neighborFinset z ∩ B).erase b0).card)
        have hb1B := (mem_inter.mp (mem_erase.mp hb1).2).2; have hb01 : b0 ≠ b1 := (mem_erase.mp hb1).1.symm
        have hne_xyz : ∀ b ∈ B, b ≠ x ∧ b ≠ y ∧ b ≠ z := fun b hb =>
          ⟨fun h => (mem_sdiff.mp hb).2 (h ▸ hx), fun h => (mem_sdiff.mp hb).2 (h ▸ hy), fun h => (mem_sdiff.mp hb).2 (h ▸ hz)⟩
        let B' := (B.erase b0).erase b1
        refine hcyc_pref [x, y, z, b1] (by simp) (by simp)
          (by simp [hxy, hxz, (hne_xyz b1 hb1B).1.symm, hyz, (hne_xyz b1 hb1B).2.1.symm, (hne_xyz b1 hb1B).2.2.symm])
          (fun i hi => by
            have : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
            rcases this with rfl | rfl | rfl; exact h1; exact h2
            exact (H.mem_neighborFinset z b1).mp (mem_inter.mp (mem_erase.mp hb1).2).1)
          b0 hb0B (by simp [(hne_xyz b0 hb0B).1, (hne_xyz b0 hb0B).2.1, (hne_xyz b0 hb0B).2.2, hb01])
          (fun _ => ((H.mem_neighborFinset x b0).mp (mem_inter.mp hb0).1).symm)
          (fun _ => hb1B) B' ((erase_subset _ _).trans (erase_subset _ _))
          (fun b hb => ⟨(mem_erase.mp (erase_subset _ _ hb)).1, by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
            have hbB := erase_subset _ _ (erase_subset _ _ hb)
            exact ⟨(hne_xyz b hbB).1, (hne_xyz b hbB).2.1, (hne_xyz b hbB).2.2, (mem_erase.mp hb).1⟩⟩)
          (by rw [card_erase_of_mem (mem_erase.mpr ⟨hb01.symm, hb1B⟩), card_erase_of_mem hb0B, hB6]; simp)
      have hK21 : ∀ x y z, x ∈ A → y ∈ A → z ∈ A → x ≠ y → x ≠ z → y ≠ z →
          A = {x, y, z} → H.Adj x y → ¬ H.Adj x z → ¬ H.Adj y z → Nonempty (CycleVec H 9) := by
        intro x y z hx hy hz hxy hxz hyz hAx h1 hnxz hnyz
        have hdegBx : 3 ≤ (H.neighborFinset x ∩ B).card := by
          have := hA_degB x hx
          have h2 : (H.neighborFinset x ∩ A).card ≤ 1 := (card_le_card fun t ht => by
            have := mem_inter.mp ht; rw [hAx] at this
            rcases mem_insert.mp this.2 with htx | h'; exact absurd ((H.mem_neighborFinset x t).mp this.1) (fun h => H.irrefl (htx ▸ h))
            rcases mem_insert.mp h' with rfl | h''; exact mem_singleton_self _
            rw [mem_singleton.mp h''] at this; exact absurd ((H.mem_neighborFinset x z).mp this.1) hnxz).trans (by rw [card_singleton])
          omega
        have hdegBy : 3 ≤ (H.neighborFinset y ∩ B).card := by
          have := hA_degB y hy
          have h2 : (H.neighborFinset y ∩ A).card ≤ 1 := (card_le_card fun t ht => by
            have := mem_inter.mp ht; rw [hAx] at this
            rcases mem_insert.mp this.2 with rfl | h'; exact mem_singleton_self _
            rcases mem_insert.mp h' with hty | h''; exact absurd ((H.mem_neighborFinset y t).mp this.1) (fun h => H.irrefl (hty ▸ h))
            rw [mem_singleton.mp h''] at this; exact absurd ((H.mem_neighborFinset y z).mp this.1) hnyz).trans (by rw [card_singleton])
          omega
        have hdegBz : (H.neighborFinset z ∩ B).card = 4 := by
          have := hA_degB z hz
          have h2 : H.neighborFinset z ∩ A = ∅ := eq_empty_iff_forall_notMem.mpr fun t ht => by
            have hta := (mem_inter.mp ht).2; rw [hAx] at hta; rcases mem_insert.mp hta with h1' | h'
            · exact hnxz (h1' ▸ (H.mem_neighborFinset z t).mp (mem_inter.mp ht).1).symm
            · rcases mem_insert.mp h' with h2' | h''; exact hnyz (h2' ▸ (H.mem_neighborFinset z t).mp (mem_inter.mp ht).1).symm
              exact H.irrefl ((mem_singleton.mp h'') ▸ (H.mem_neighborFinset z t).mp (mem_inter.mp ht).1)
          rw [h2, card_empty] at this; omega
        obtain ⟨b0, hb0⟩ := card_pos.mp (by omega : 0 < (H.neighborFinset x ∩ B).card)
        have hb0B := (mem_inter.mp hb0).2
        obtain ⟨b1, hb1⟩ := card_pos.mp (by
          by_cases hm : b0 ∈ H.neighborFinset y ∩ B; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega :
          0 < ((H.neighborFinset y ∩ B).erase b0).card)
        have hb1B := (mem_inter.mp (mem_erase.mp hb1).2).2; have hb01 : b0 ≠ b1 := (mem_erase.mp hb1).1.symm
        let Sz := ((H.neighborFinset z ∩ B).erase b0).erase b1
        have hSz_ge2 : 2 ≤ Sz.card := by
          have h1' : ((H.neighborFinset z ∩ B).erase b0).card ≥ 3 := by
            by_cases hm : b0 ∈ H.neighborFinset z ∩ B; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
          dsimp only [Sz]; by_cases hm : b1 ∈ (H.neighborFinset z ∩ B).erase b0; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
        obtain ⟨b2, hb2, b3, hb3, hb23⟩ := one_lt_card.mp (by omega : 1 < Sz.card)
        have hb2_z := (mem_erase.mp (mem_erase.mp hb2).2).2; have hb3_z := (mem_erase.mp (mem_erase.mp hb3).2).2
        have hb2B := (mem_inter.mp hb2_z).2; have hb3B := (mem_inter.mp hb3_z).2
        have hb02 : b0 ≠ b2 := (mem_erase.mp (mem_erase.mp hb2).2).1.symm; have hb12 : b1 ≠ b2 := (mem_erase.mp hb2).1.symm
        have hb03 : b0 ≠ b3 := (mem_erase.mp (mem_erase.mp hb3).2).1.symm; have hb13 : b1 ≠ b3 := (mem_erase.mp hb3).1.symm
        have hne_xyz : ∀ b ∈ B, b ≠ x ∧ b ≠ y ∧ b ≠ z := fun b hb =>
          ⟨fun h => (mem_sdiff.mp hb).2 (h ▸ hx), fun h => (mem_sdiff.mp hb).2 (h ▸ hy), fun h => (mem_sdiff.mp hb).2 (h ▸ hz)⟩
        let B' := (((B.erase b0).erase b1).erase b2).erase b3
        refine hcyc_pref [x, y, b1, b2, z, b3] (by simp) (by simp)
          (by simp [hxy, (hne_xyz b1 hb1B).1.symm, (hne_xyz b2 hb2B).1.symm, hxz, (hne_xyz b3 hb3B).1.symm,
            (hne_xyz b1 hb1B).2.1.symm, (hne_xyz b2 hb2B).2.1.symm, hyz, (hne_xyz b3 hb3B).2.1.symm,
            hb12, (hne_xyz b1 hb1B).2.2, hb13, (hne_xyz b2 hb2B).2.2, hb23, (hne_xyz b3 hb3B).2.2.symm])
          (fun i hi => by
            have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by simp at hi; omega
            rcases this with rfl | rfl | rfl | rfl | rfl
            · exact h1
            · exact (H.mem_neighborFinset y b1).mp (mem_inter.mp (mem_erase.mp hb1).2).1
            · exact hB_clique b1 hb1B b2 hb2B hb12
            · exact ((H.mem_neighborFinset z b2).mp (mem_inter.mp hb2_z).1).symm
            · exact (H.mem_neighborFinset z b3).mp (mem_inter.mp hb3_z).1)
          b0 hb0B (by simp [(hne_xyz b0 hb0B).1, (hne_xyz b0 hb0B).2.1, hb01, hb02, (hne_xyz b0 hb0B).2.2, hb03])
          (fun _ => ((H.mem_neighborFinset x b0).mp (mem_inter.mp hb0).1).symm)
          (fun _ => hb3B) B' ((erase_subset _ _).trans ((erase_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _))))
          (fun b hb => ⟨(mem_erase.mp (erase_subset _ _ (erase_subset _ _ (erase_subset _ _ hb)))).1, by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
            have hbB := erase_subset _ _ (erase_subset _ _ (erase_subset _ _ (erase_subset _ _ hb)))
            exact ⟨(hne_xyz b hbB).1, (hne_xyz b hbB).2.1, (mem_erase.mp (erase_subset _ _ (erase_subset _ _ hb))).1,
              (mem_erase.mp (erase_subset _ _ hb)).1, (hne_xyz b hbB).2.2, (mem_erase.mp hb).1⟩⟩)
          (by rw [card_erase_of_mem (mem_erase.mpr ⟨hb23.symm, mem_erase.mpr ⟨hb13.symm, mem_erase.mpr ⟨hb03.symm, hb3B⟩⟩⟩),
            card_erase_of_mem (mem_erase.mpr ⟨hb12.symm, mem_erase.mpr ⟨hb02.symm, hb2B⟩⟩),
            card_erase_of_mem (mem_erase.mpr ⟨hb01.symm, hb1B⟩), card_erase_of_mem hb0B, hB6]; simp)
      by_cases h12 : H.Adj a1 a2
      · by_cases h23 : H.Adj a2 a3; exact hP3 a1 a2 a3 ha1 ha2 ha3 ha12 ha13 ha23 hA_eq h12 h23
        by_cases h13 : H.Adj a1 a3; exact hP3 a2 a1 a3 ha2 ha1 ha3 ha12.symm ha23 ha13 (by rw [hA_eq]; ext t; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]) h12.symm h13
        exact hK21 a1 a2 a3 ha1 ha2 ha3 ha12 ha13 ha23 hA_eq h12 h13 h23
      · by_cases h23 : H.Adj a2 a3
        · by_cases h13 : H.Adj a1 a3; exact hP3 a1 a3 a2 ha1 ha3 ha2 ha13 ha12 ha23.symm (by rw [hA_eq]; ext t; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]) h13 h23.symm
          exact hK21 a2 a3 a1 ha2 ha3 ha1 ha23 ha12.symm ha13.symm (by rw [hA_eq]; ext t; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]) h23 (fun h => h12 h.symm) (fun h => h13 h.symm)
        · by_cases h13 : H.Adj a1 a3
          · exact hK21 a1 a3 a2 ha1 ha3 ha2 ha13 ha12 ha23.symm (by rw [hA_eq]; ext t; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]) h13 h12 (fun h => h23 h.symm)
          · have hdegB1 : (H.neighborFinset a1 ∩ B).card = 4 := by
              have := hA_degB a1 ha1
              have h2 : H.neighborFinset a1 ∩ A = ∅ := eq_empty_iff_forall_notMem.mpr fun t ht => by
                have hta := (mem_inter.mp ht).2; rw [hA_eq] at hta; rcases mem_insert.mp hta with h1' | h'
                · exact H.irrefl (h1' ▸ (H.mem_neighborFinset a1 t).mp (mem_inter.mp ht).1)
                · rcases mem_insert.mp h' with h2' | h''; exact h12 (h2' ▸ (H.mem_neighborFinset a1 t).mp (mem_inter.mp ht).1)
                  exact h13 ((mem_singleton.mp h'') ▸ (H.mem_neighborFinset a1 t).mp (mem_inter.mp ht).1)
              rw [h2, card_empty] at this; omega
            have hdegB2 : (H.neighborFinset a2 ∩ B).card = 4 := by
              have := hA_degB a2 ha2
              have h2 : H.neighborFinset a2 ∩ A = ∅ := eq_empty_iff_forall_notMem.mpr fun t ht => by
                have hta := (mem_inter.mp ht).2; rw [hA_eq] at hta; rcases mem_insert.mp hta with h1' | h'
                · exact h12 (h1' ▸ (H.mem_neighborFinset a2 t).mp (mem_inter.mp ht).1).symm
                · rcases mem_insert.mp h' with h2' | h''; exact H.irrefl (h2' ▸ (H.mem_neighborFinset a2 t).mp (mem_inter.mp ht).1)
                  exact h23 ((mem_singleton.mp h'') ▸ (H.mem_neighborFinset a2 t).mp (mem_inter.mp ht).1)
              rw [h2, card_empty] at this; omega
            have hdegB3 : (H.neighborFinset a3 ∩ B).card = 4 := by
              have := hA_degB a3 ha3
              have h2 : H.neighborFinset a3 ∩ A = ∅ := eq_empty_iff_forall_notMem.mpr fun t ht => by
                have hta := (mem_inter.mp ht).2; rw [hA_eq] at hta; rcases mem_insert.mp hta with h1' | h'
                · exact h13 (h1' ▸ (H.mem_neighborFinset a3 t).mp (mem_inter.mp ht).1).symm
                · rcases mem_insert.mp h' with h2' | h''; exact h23 (h2' ▸ (H.mem_neighborFinset a3 t).mp (mem_inter.mp ht).1).symm
                  exact H.irrefl ((mem_singleton.mp h'') ▸ (H.mem_neighborFinset a3 t).mp (mem_inter.mp ht).1)
              rw [h2, card_empty] at this; omega
            have h12_ge2 : 2 ≤ ((H.neighborFinset a1 ∩ B) ∩ (H.neighborFinset a2 ∩ B)).card := by
              by_contra hlt
              have h1 := card_union_add_card_inter (H.neighborFinset a1 ∩ B) (H.neighborFinset a2 ∩ B)
              have h2 := card_le_card (union_subset inter_subset_right inter_subset_right :
                (H.neighborFinset a1 ∩ B) ∪ (H.neighborFinset a2 ∩ B) ⊆ B)
              omega
            have h23_ge2 : 2 ≤ ((H.neighborFinset a2 ∩ B) ∩ (H.neighborFinset a3 ∩ B)).card := by
              by_contra hlt
              have h1 := card_union_add_card_inter (H.neighborFinset a2 ∩ B) (H.neighborFinset a3 ∩ B)
              have h2 := card_le_card (union_subset inter_subset_right inter_subset_right :
                (H.neighborFinset a2 ∩ B) ∪ (H.neighborFinset a3 ∩ B) ⊆ B)
              omega
            obtain ⟨b1, hb1⟩ := card_pos.mp (by omega : 0 < ((H.neighborFinset a1 ∩ B) ∩ (H.neighborFinset a2 ∩ B)).card)
            have hb1_1 := (mem_inter.mp hb1).1; have hb1_2 := (mem_inter.mp hb1).2
            have hb1B := (mem_inter.mp hb1_1).2
            obtain ⟨b2, hb2⟩ := card_pos.mp (by
              by_cases hm : b1 ∈ (H.neighborFinset a2 ∩ B) ∩ (H.neighborFinset a3 ∩ B)
              · rw [card_erase_of_mem hm]; omega
              · rw [erase_eq_of_notMem hm]; omega :
              0 < (((H.neighborFinset a2 ∩ B) ∩ (H.neighborFinset a3 ∩ B)).erase b1).card)
            have hb12 : b1 ≠ b2 := (mem_erase.mp hb2).1.symm
            have hb2_int := (mem_erase.mp hb2).2
            have hb2_2 := (mem_inter.mp hb2_int).1; have hb2_3 := (mem_inter.mp hb2_int).2
            have hb2B := (mem_inter.mp hb2_2).2
            let S1 := ((H.neighborFinset a1 ∩ B).erase b1).erase b2
            have hS1_ge2 : 2 ≤ S1.card := by
              have h1' : ((H.neighborFinset a1 ∩ B).erase b1).card = 3 := by
                rw [card_erase_of_mem hb1_1]; omega
              dsimp only [S1]; by_cases hm : b2 ∈ (H.neighborFinset a1 ∩ B).erase b1; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
            obtain ⟨b0, hb0⟩ := card_pos.mp (by omega : 0 < S1.card)
            have hb0_1 := (mem_erase.mp (mem_erase.mp hb0).2).2
            have hb0B := (mem_inter.mp hb0_1).2
            have hb01 : b0 ≠ b1 := (mem_erase.mp (mem_erase.mp hb0).2).1
            have hb02 : b0 ≠ b2 := (mem_erase.mp hb0).1
            let S3 := (((H.neighborFinset a3 ∩ B).erase b0).erase b1).erase b2
            have hS3_ge1 : 1 ≤ S3.card := by
              have h1' : 3 ≤ ((H.neighborFinset a3 ∩ B).erase b0).card := by
                by_cases hm : b0 ∈ H.neighborFinset a3 ∩ B; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
              have h2' : 2 ≤ (((H.neighborFinset a3 ∩ B).erase b0).erase b1).card := by
                by_cases hm : b1 ∈ (H.neighborFinset a3 ∩ B).erase b0; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
              have h3' : b2 ∈ ((H.neighborFinset a3 ∩ B).erase b0).erase b1 :=
                mem_erase.mpr ⟨hb12.symm, mem_erase.mpr ⟨hb02.symm, hb2_3⟩⟩
              rw [card_erase_of_mem h3']; omega
            obtain ⟨b3, hb3⟩ := card_pos.mp hS3_ge1
            have hb3_3 := (mem_erase.mp (mem_erase.mp (mem_erase.mp hb3).2).2).2
            have hb3B := (mem_inter.mp hb3_3).2
            have hb03 : b0 ≠ b3 := (mem_erase.mp (mem_erase.mp (mem_erase.mp hb3).2).2).1.symm
            have hb13 : b1 ≠ b3 := (mem_erase.mp (mem_erase.mp hb3).2).1.symm
            have hb23 : b2 ≠ b3 := (mem_erase.mp hb3).1.symm
            let B' := (((B.erase b0).erase b1).erase b2).erase b3
            have hB'2 : B'.card = 2 := by
              rw [card_erase_of_mem (mem_erase.mpr ⟨hb23.symm, mem_erase.mpr ⟨hb13.symm, mem_erase.mpr ⟨hb03.symm, hb3B⟩⟩⟩),
                card_erase_of_mem (mem_erase.mpr ⟨hb12.symm, mem_erase.mpr ⟨hb02.symm, hb2B⟩⟩),
                card_erase_of_mem (mem_erase.mpr ⟨hb01.symm, hb1B⟩), card_erase_of_mem hb0B, hB6]
            refine hcyc_pref [a1, b1, a2, b2, a3, b3] (by simp) (by simp)
              (by simp [(hneB b1 hb1B).1.symm, ha12, (hneB b2 hb2B).1.symm, ha13, (hneB b3 hb3B).1.symm,
                (hneB b1 hb1B).2.1, hb12, (hneB b1 hb1B).2.2, hb13,
                (hneB b2 hb2B).2.1.symm, ha23, (hneB b3 hb3B).2.1.symm,
                (hneB b2 hb2B).2.2, hb23, (hneB b3 hb3B).2.2.symm])
              (fun i hi => by
                have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by simp at hi; omega
                rcases this with rfl | rfl | rfl | rfl | rfl
                · exact (H.mem_neighborFinset a1 b1).mp (mem_inter.mp hb1_1).1
                · exact ((H.mem_neighborFinset a2 b1).mp (mem_inter.mp hb1_2).1).symm
                · exact (H.mem_neighborFinset a2 b2).mp (mem_inter.mp hb2_2).1
                · exact ((H.mem_neighborFinset a3 b2).mp (mem_inter.mp hb2_3).1).symm
                · exact (H.mem_neighborFinset a3 b3).mp (mem_inter.mp hb3_3).1)
              b0 hb0B (by simp [(hneB b0 hb0B).1, hb01, (hneB b0 hb0B).2.1, hb02, (hneB b0 hb0B).2.2, hb03])
              (fun _ => ((H.mem_neighborFinset a1 b0).mp (mem_inter.mp hb0_1).1).symm)
              (fun _ => hb3B) B' ((erase_subset _ _).trans ((erase_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _))))
              (fun b hb => ⟨(mem_erase.mp (erase_subset _ _ (erase_subset _ _ (erase_subset _ _ hb)))).1, by
                simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                have hbB := erase_subset _ _ (erase_subset _ _ (erase_subset _ _ (erase_subset _ _ hb)))
                exact ⟨(hneB b hbB).1, (mem_erase.mp (erase_subset _ _ (erase_subset _ _ hb))).1,
                  (hneB b hbB).2.1, (mem_erase.mp (erase_subset _ _ hb)).1, (hneB b hbB).2.2, (mem_erase.mp hb).1⟩⟩)
              (by rw [hB'2]; simp)
    · -- A.card = 4, B.card = 5
      have hB5 : B.card = 5 := by omega
      have hB_hit : ∀ b ∈ B, (H.neighborFinset b ∩ A).Nonempty := hB_hitA hB5
      have hdegB_ge1 : ∀ a ∈ A, 1 ≤ (H.neighborFinset a ∩ B).card := fun a ha => by
        have := hA_degB a ha
        have h2 : (H.neighborFinset a ∩ A).card ≤ 3 := (card_le_card fun t ht =>
          mem_erase.mpr ⟨(H.ne_of_adj ((H.mem_neighborFinset a t).mp (mem_inter.mp ht).1)).symm, (mem_inter.mp ht).2⟩).trans
          (by rw [card_erase_of_mem ha, hA4])
        omega
      obtain ⟨a1, ha1⟩ := card_pos.mp (by omega : 0 < A.card)
      obtain ⟨a2, ha2'⟩ := card_pos.mp (by rw [card_erase_of_mem ha1, hA4]; omega : 0 < (A.erase a1).card)
      have ha2 := (mem_erase.mp ha2').2; have ha12 : a1 ≠ a2 := (mem_erase.mp ha2').1.symm
      obtain ⟨a3, ha3', a4, ha4', ha34⟩ := one_lt_card.mp (by
        rw [card_erase_of_mem (mem_erase.mpr ⟨ha12.symm, ha2⟩), card_erase_of_mem ha1, hA4]; omega :
        1 < ((A.erase a1).erase a2).card)
      have ha3 := (mem_erase.mp (mem_erase.mp ha3').2).2; have ha4 := (mem_erase.mp (mem_erase.mp ha4').2).2
      have ha13 : a1 ≠ a3 := (mem_erase.mp (mem_erase.mp ha3').2).1.symm
      have ha14 : a1 ≠ a4 := (mem_erase.mp (mem_erase.mp ha4').2).1.symm
      have ha23 : a2 ≠ a3 := (mem_erase.mp ha3').1.symm; have ha24 : a2 ≠ a4 := (mem_erase.mp ha4').1.symm
      have hA_eq : A = {a1, a2, a3, a4} := (eq_of_subset_of_card_le
        (insert_subset ha1 (insert_subset ha2 (insert_subset ha3 (singleton_subset_iff.mpr ha4))))
        (by rw [card_insert_of_notMem (by simp [ha12, ha13, ha14]), card_insert_of_notMem (by simp [ha23, ha24]), card_pair ha34, hA4])).symm
      have hP4 : ∀ p1 p2 p3 p4, p1 ∈ A → p2 ∈ A → p3 ∈ A → p4 ∈ A →
          p1 ≠ p2 → p1 ≠ p3 → p1 ≠ p4 → p2 ≠ p3 → p2 ≠ p4 → p3 ≠ p4 →
          A = {p1, p2, p3, p4} → H.Adj p1 p2 → H.Adj p2 p3 → H.Adj p3 p4 →
          Nonempty (CycleVec H 9) := by
        intro p1 p2 p3 p4 hp1 hp2 hp3 hp4 h12 h13 h14 h23 h24 h34 hAp hadj12 hadj23 hadj34
        have hne_p : ∀ b ∈ B, b ≠ p1 ∧ b ≠ p2 ∧ b ≠ p3 ∧ b ≠ p4 := fun b hb =>
          ⟨fun h => (mem_sdiff.mp hb).2 (h ▸ hp1), fun h => (mem_sdiff.mp hb).2 (h ▸ hp2),
            fun h => (mem_sdiff.mp hb).2 (h ▸ hp3), fun h => (mem_sdiff.mp hb).2 (h ▸ hp4)⟩
        by_cases hdiff : ∃ b0 ∈ H.neighborFinset p1 ∩ B, ∃ b1 ∈ H.neighborFinset p4 ∩ B, b0 ≠ b1
        · obtain ⟨b0, hb0, b1, hb1, hb01⟩ := hdiff
          have hb0B := (mem_inter.mp hb0).2; have hb1B := (mem_inter.mp hb1).2
          let B' := (B.erase b0).erase b1
          refine hcyc_pref [p1, p2, p3, p4, b1] (by simp) (by simp)
            (by simp [h12, h13, h14, (hne_p b1 hb1B).1.symm, h23, h24, (hne_p b1 hb1B).2.1.symm,
              h34, (hne_p b1 hb1B).2.2.1.symm, (hne_p b1 hb1B).2.2.2.symm])
            (fun i hi => by
              have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp at hi; omega
              rcases this with rfl | rfl | rfl | rfl; exact hadj12; exact hadj23; exact hadj34
              exact (H.mem_neighborFinset p4 b1).mp (mem_inter.mp hb1).1)
            b0 hb0B (by simp [(hne_p b0 hb0B).1, (hne_p b0 hb0B).2.1, (hne_p b0 hb0B).2.2.1, (hne_p b0 hb0B).2.2.2, hb01])
            (fun _ => ((H.mem_neighborFinset p1 b0).mp (mem_inter.mp hb0).1).symm)
            (fun _ => hb1B) B' ((erase_subset _ _).trans (erase_subset _ _))
            (fun b hb => ⟨(mem_erase.mp (erase_subset _ _ hb)).1, by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
              have hbB := erase_subset _ _ (erase_subset _ _ hb)
              exact ⟨(hne_p b hbB).1, (hne_p b hbB).2.1, (hne_p b hbB).2.2.1, (hne_p b hbB).2.2.2, (mem_erase.mp hb).1⟩⟩)
            (by rw [card_erase_of_mem (mem_erase.mpr ⟨hb01.symm, hb1B⟩), card_erase_of_mem hb0B, hB5]; simp)
        · push Not at hdiff
          obtain ⟨b0, hb0⟩ := card_pos.mp (by have := hdegB_ge1 p1 hp1; omega : 0 < (H.neighborFinset p1 ∩ B).card)
          obtain ⟨b0', hb0'⟩ := card_pos.mp (by have := hdegB_ge1 p4 hp4; omega : 0 < (H.neighborFinset p4 ∩ B).card)
          have hb0_eq : b0 = b0' := hdiff b0 hb0 b0' hb0'
          have hb0B := (mem_inter.mp hb0).2
          have hdegB_p1 : (H.neighborFinset p1 ∩ B).card = 1 := by
            by_contra hgt; have : 2 ≤ (H.neighborFinset p1 ∩ B).card := by have := hdegB_ge1 p1 hp1; omega
            obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by omega : 1 < (H.neighborFinset p1 ∩ B).card)
            exact hxy ((hdiff x hx b0' hb0').trans (hdiff y hy b0' hb0').symm)
          have hdegB_p4 : (H.neighborFinset p4 ∩ B).card = 1 := by
            by_contra hgt; have : 2 ≤ (H.neighborFinset p4 ∩ B).card := by have := hdegB_ge1 p4 hp4; omega
            obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by omega : 1 < (H.neighborFinset p4 ∩ B).card)
            exact hxy ((hdiff b0 hb0 x hx).symm.trans (hdiff b0 hb0 y hy))
          have hp1_all : ∀ q ∈ A, q ≠ p1 → H.Adj p1 q := fun q hq hqp1 => by
            have h3 : (H.neighborFinset p1 ∩ A).card = 3 := by have := hA_degB p1 hp1; omega
            have heq : H.neighborFinset p1 ∩ A = A.erase p1 := eq_of_subset_of_card_le
              (fun t ht => mem_erase.mpr ⟨(H.ne_of_adj ((H.mem_neighborFinset p1 t).mp (mem_inter.mp ht).1)).symm, (mem_inter.mp ht).2⟩)
              (by rw [card_erase_of_mem hp1, hA4]; omega)
            exact (H.mem_neighborFinset p1 q).mp (mem_inter.mp (heq ▸ mem_erase.mpr ⟨hqp1, hq⟩)).1
          have hp4_all : ∀ q ∈ A, q ≠ p4 → H.Adj p4 q := fun q hq hqp4 => by
            have h3 : (H.neighborFinset p4 ∩ A).card = 3 := by have := hA_degB p4 hp4; omega
            have heq : H.neighborFinset p4 ∩ A = A.erase p4 := eq_of_subset_of_card_le
              (fun t ht => mem_erase.mpr ⟨(H.ne_of_adj ((H.mem_neighborFinset p4 t).mp (mem_inter.mp ht).1)).symm, (mem_inter.mp ht).2⟩)
              (by rw [card_erase_of_mem hp4, hA4]; omega)
            exact (H.mem_neighborFinset p4 q).mp (mem_inter.mp (heq ▸ mem_erase.mpr ⟨hqp4, hq⟩)).1
          obtain ⟨b1, hb1⟩ := card_pos.mp (by rw [card_erase_of_mem hb0B, hB5]; omega : 0 < (B.erase b0).card)
          have hb1B := (mem_erase.mp hb1).2; have hb01 : b0 ≠ b1 := (mem_erase.mp hb1).1.symm
          obtain ⟨q4, hq4⟩ := hB_hit b1 hb1B
          have hq4A := (mem_inter.mp hq4).2; have hb1q4 := (H.mem_neighborFinset b1 q4).mp (mem_inter.mp hq4).1
          have hq4_ne1 : q4 ≠ p1 := fun h => by
            rw [h] at hb1q4
            exact hb01 (hb0_eq.trans (hdiff b1 (mem_inter.mpr ⟨(H.mem_neighborFinset p1 b1).mpr hb1q4.symm, hb1B⟩) b0' hb0').symm)
          have hq4_ne4 : q4 ≠ p4 := fun h => by
            rw [h] at hb1q4
            have : b1 ∈ H.neighborFinset p4 ∩ B := mem_inter.mpr ⟨(H.mem_neighborFinset p4 b1).mpr hb1q4.symm, hb1B⟩
            exact absurd (hdiff b0 hb0 b1 this) hb01
          have hq4_or : q4 = p2 ∨ q4 = p3 := by
            rw [hAp] at hq4A; simp only [mem_insert, mem_singleton] at hq4A; rcases hq4A with h | h | h | h
            exact absurd h hq4_ne1; exact Or.inl h; exact Or.inr h; exact absurd h hq4_ne4
          let q2 := if q4 = p2 then p3 else p2
          have hq2A : q2 ∈ A := by dsimp only [q2]; split_ifs <;> assumption
          have hq2_ne1 : q2 ≠ p1 := by dsimp only [q2]; split_ifs; exact h13.symm; exact h12.symm
          have hq2_ne4 : q2 ≠ p4 := by dsimp only [q2]; split_ifs; exact h34; exact h24
          have hq2_neq4 : q2 ≠ q4 := by dsimp only [q2]; rcases hq4_or with rfl | rfl <;> simp [h23, h23.symm]
          have h_p1q2 : H.Adj p1 q2 := hp1_all q2 hq2A hq2_ne1
          have h_q2p4 : H.Adj q2 p4 := (hp4_all q2 hq2A hq2_ne4).symm
          have h_p4q4 : H.Adj p4 q4 := hp4_all q4 hq4A hq4_ne4
          let B' := (B.erase b0).erase b1
          refine hcyc_pref [p1, q2, p4, q4, b1] (by simp) (by simp)
            (by dsimp only [q2]; rcases hq4_or with rfl | rfl <;> simp [h12, h13, h14, h23, h23.symm, h24, h34, (hne_p b1 hb1B).1.symm, (hne_p b1 hb1B).2.1.symm, (hne_p b1 hb1B).2.2.1.symm, (hne_p b1 hb1B).2.2.2.symm, h24.symm, h34.symm])
            (fun i hi => by
              have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp at hi; omega
              rcases this with rfl | rfl | rfl | rfl; exact h_p1q2; exact h_q2p4; exact h_p4q4; exact hb1q4.symm)
            b0 hb0B (by
              dsimp only [q2]; rcases hq4_or with rfl | rfl <;> simp [h23.symm, (hne_p b0 hb0B).1, (hne_p b0 hb0B).2.1, (hne_p b0 hb0B).2.2.1, (hne_p b0 hb0B).2.2.2, hb01])
            (fun _ => ((H.mem_neighborFinset p1 b0).mp (mem_inter.mp hb0).1).symm)
            (fun _ => hb1B) B' ((erase_subset _ _).trans (erase_subset _ _))
            (fun b hb => ⟨(mem_erase.mp (erase_subset _ _ hb)).1, by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
              have hbB := erase_subset _ _ (erase_subset _ _ hb)
              dsimp only [q2]; rcases hq4_or with rfl | rfl <;>
                simp [h23.symm, (hne_p b hbB).1, (hne_p b hbB).2.1, (hne_p b hbB).2.2.1, (hne_p b hbB).2.2.2, (mem_erase.mp hb).1]⟩)
            (by rw [card_erase_of_mem (mem_erase.mpr ⟨hb01.symm, hb1B⟩), card_erase_of_mem hb0B, hB5]; simp)
      have hP3_4 : ∀ p1 p2 p3 p4, p1 ∈ A → p2 ∈ A → p3 ∈ A → p4 ∈ A →
          p1 ≠ p2 → p1 ≠ p3 → p1 ≠ p4 → p2 ≠ p3 → p2 ≠ p4 → p3 ≠ p4 →
          A = {p1, p2, p3, p4} → H.Adj p1 p2 → H.Adj p2 p3 → Nonempty (CycleVec H 9) := by
        intro p1 p2 p3 p4 hp1 hp2 hp3 hp4 h12 h13 h14 h23 h24 h34 hAp hadj12 hadj23
        by_cases h34' : H.Adj p3 p4; exact hP4 p1 p2 p3 p4 hp1 hp2 hp3 hp4 h12 h13 h14 h23 h24 h34 hAp hadj12 hadj23 h34'
        by_cases h14' : H.Adj p1 p4; exact hP4 p4 p1 p2 p3 hp4 hp1 hp2 hp3 h14.symm h24.symm h34.symm h12 h13 h23
          (by rw [hAp]; ext t; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]) h14'.symm hadj12 hadj23
        have hne_p : ∀ b ∈ B, b ≠ p1 ∧ b ≠ p2 ∧ b ≠ p3 ∧ b ≠ p4 := fun b hb =>
          ⟨fun h => (mem_sdiff.mp hb).2 (h ▸ hp1), fun h => (mem_sdiff.mp hb).2 (h ▸ hp2),
            fun h => (mem_sdiff.mp hb).2 (h ▸ hp3), fun h => (mem_sdiff.mp hb).2 (h ▸ hp4)⟩
        have hdegB_1 : 2 ≤ (H.neighborFinset p1 ∩ B).card := by
          have := hA_degB p1 hp1
          have hsubA : H.neighborFinset p1 ∩ A ⊆ ({p2, p3} : Finset W) := fun t ht => by
            have h1t := (mem_inter.mp ht).1; have h2t := (mem_inter.mp ht).2; rw [hAp] at h2t; rcases mem_insert.mp h2t with ht1 | h'
            · exact absurd (ht1 ▸ (H.mem_neighborFinset p1 t).mp h1t) H.irrefl
            · rcases mem_insert.mp h' with ht2 | h''; exact mem_insert.mpr (Or.inl ht2)
              rcases mem_insert.mp h'' with ht3 | h'''; exact mem_insert.mpr (Or.inr (mem_singleton.mpr ht3))
              exact absurd ((mem_singleton.mp h''') ▸ (H.mem_neighborFinset p1 t).mp h1t) h14'
          have h2 : (H.neighborFinset p1 ∩ A).card ≤ 2 := (card_le_card hsubA).trans (by have := card_insert_le p2 ({p3} : Finset W); simp at this; omega)
          omega
        have hdegB_3 : 2 ≤ (H.neighborFinset p3 ∩ B).card := by
          have := hA_degB p3 hp3
          have hsubA : H.neighborFinset p3 ∩ A ⊆ ({p1, p2} : Finset W) := fun t ht => by
            have h1t := (mem_inter.mp ht).1; have h2t := (mem_inter.mp ht).2; rw [hAp] at h2t; rcases mem_insert.mp h2t with ht1 | h'
            · exact mem_insert.mpr (Or.inl ht1)
            · rcases mem_insert.mp h' with ht2 | h''; exact mem_insert.mpr (Or.inr (mem_singleton.mpr ht2))
              rcases mem_insert.mp h'' with ht3 | h'''; exact absurd (ht3 ▸ (H.mem_neighborFinset p3 t).mp h1t) H.irrefl
              exact absurd ((mem_singleton.mp h''') ▸ (H.mem_neighborFinset p3 t).mp h1t) h34'
          have h2 : (H.neighborFinset p3 ∩ A).card ≤ 2 := (card_le_card hsubA).trans (by have := card_insert_le p1 ({p2} : Finset W); simp at this; omega)
          omega
        by_cases h24' : H.Adj p2 p4
        · by_cases h13' : H.Adj p1 p3
          · exact hP4 p4 p2 p1 p3 hp4 hp2 hp1 hp3 h24.symm h14.symm h34.symm h12.symm h23 h13
              (by rw [hAp]; ext t; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]) h24'.symm hadj12.symm h13'
          have hdegB_1_3 : (H.neighborFinset p1 ∩ B).card = 3 := by
            have := hA_degB p1 hp1
            have h2 : H.neighborFinset p1 ∩ A = {p2} := eq_of_subset_of_card_le (fun t ht => by
              have h1t := (mem_inter.mp ht).1; have h2t := (mem_inter.mp ht).2; rw [hAp] at h2t; rcases mem_insert.mp h2t with ht1 | h'
              · exact absurd (ht1 ▸ (H.mem_neighborFinset p1 t).mp h1t) H.irrefl
              · rcases mem_insert.mp h' with ht2 | h''; exact mem_singleton.mpr ht2
                rcases mem_insert.mp h'' with ht3 | h'''; exact absurd (ht3 ▸ (H.mem_neighborFinset p1 t).mp h1t) h13'
                exact absurd ((mem_singleton.mp h''') ▸ (H.mem_neighborFinset p1 t).mp h1t) h14')
              (by rw [card_singleton]; exact card_pos.mpr ⟨p2, mem_inter.mpr ⟨(H.mem_neighborFinset p1 p2).mpr hadj12, hp2⟩⟩)
            rw [h2, card_singleton] at this; omega
          have hdegB_3_3 : (H.neighborFinset p3 ∩ B).card = 3 := by
            have := hA_degB p3 hp3
            have h2 : H.neighborFinset p3 ∩ A = {p2} := eq_of_subset_of_card_le (fun t ht => by
              have h1t := (mem_inter.mp ht).1; have h2t := (mem_inter.mp ht).2; rw [hAp] at h2t; rcases mem_insert.mp h2t with ht1 | h'
              · exact absurd (ht1 ▸ (H.mem_neighborFinset p3 t).mp h1t) (fun h => h13' h.symm)
              · rcases mem_insert.mp h' with ht2 | h''; exact mem_singleton.mpr ht2
                rcases mem_insert.mp h'' with ht3 | h'''; exact absurd (ht3 ▸ (H.mem_neighborFinset p3 t).mp h1t) H.irrefl
                exact absurd ((mem_singleton.mp h''') ▸ (H.mem_neighborFinset p3 t).mp h1t) h34')
              (by rw [card_singleton]; exact card_pos.mpr ⟨p2, mem_inter.mpr ⟨(H.mem_neighborFinset p3 p2).mpr hadj23.symm, hp2⟩⟩)
            rw [h2, card_singleton] at this; omega
          have hdegB_4_3 : (H.neighborFinset p4 ∩ B).card = 3 := by
            have := hA_degB p4 hp4
            have h2 : H.neighborFinset p4 ∩ A = {p2} := eq_of_subset_of_card_le (fun t ht => by
              have h1t := (mem_inter.mp ht).1; have h2t := (mem_inter.mp ht).2; rw [hAp] at h2t; rcases mem_insert.mp h2t with ht1 | h'
              · exact absurd (ht1 ▸ (H.mem_neighborFinset p4 t).mp h1t) (fun h => h14' h.symm)
              · rcases mem_insert.mp h' with ht2 | h''; exact mem_singleton.mpr ht2
                rcases mem_insert.mp h'' with ht3 | h'''; exact absurd (ht3 ▸ (H.mem_neighborFinset p4 t).mp h1t) (fun h => h34' h.symm)
                exact absurd ((mem_singleton.mp h''') ▸ (H.mem_neighborFinset p4 t).mp h1t) H.irrefl)
              (by rw [card_singleton]; exact card_pos.mpr ⟨p2, mem_inter.mpr ⟨(H.mem_neighborFinset p4 p2).mpr h24'.symm, hp2⟩⟩)
            rw [h2, card_singleton] at this; omega
          have hstar_aux : ∀ x y z, x ∈ A → y ∈ A → z ∈ A → x ≠ y → x ≠ z → y ≠ z →
              x ≠ p2 → y ≠ p2 → z ≠ p2 → A = {x, p2, y, z} →
              H.Adj x p2 → H.Adj p2 y → H.Adj p2 z →
              (H.neighborFinset x ∩ B).card = 3 → (H.neighborFinset y ∩ B).card = 3 → (H.neighborFinset z ∩ B).card = 3 →
              (H.neighborFinset x ∩ B ≠ H.neighborFinset z ∩ B) → Nonempty (CycleVec H 9) := by
            intro x y z hx hy hz hxy hxz hyz hx2 hy2 hz2 hAx hxp2 hp2y hp2z hdx hdy hdz hne_xz
            have hne_xyz : ∀ b ∈ B, b ≠ x ∧ b ≠ p2 ∧ b ≠ y ∧ b ≠ z := fun b hb =>
              ⟨fun h => (mem_sdiff.mp hb).2 (h ▸ hx), fun h => (mem_sdiff.mp hb).2 (h ▸ hp2),
                fun h => (mem_sdiff.mp hb).2 (h ▸ hy), fun h => (mem_sdiff.mp hb).2 (h ▸ hz)⟩
            have hex_b0 : ((H.neighborFinset x ∩ B) \ (H.neighborFinset z ∩ B)).Nonempty := by
              by_contra he; rw [not_nonempty_iff_eq_empty] at he
              exact hne_xz (eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp he) (by omega))
            obtain ⟨b0, hb0'⟩ := hex_b0
            have hb0 := (mem_sdiff.mp hb0').1; have hb0B := (mem_inter.mp hb0).2
            have hb0nz : b0 ∉ H.neighborFinset z ∩ B := (mem_sdiff.mp hb0').2
            obtain ⟨b1, hb1⟩ := card_pos.mp (by
              by_cases hm : b0 ∈ H.neighborFinset y ∩ B; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega :
              0 < ((H.neighborFinset y ∩ B).erase b0).card)
            have hb1B := (mem_inter.mp (mem_erase.mp hb1).2).2; have hb01 : b0 ≠ b1 := (mem_erase.mp hb1).1.symm
            let Sz := (H.neighborFinset z ∩ B).erase b1
            have hSz_ge2 : 2 ≤ Sz.card := by
              dsimp only [Sz]; by_cases hm : b1 ∈ H.neighborFinset z ∩ B; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
            obtain ⟨b2, hb2, b3, hb3, hb23⟩ := one_lt_card.mp (by omega : 1 < Sz.card)
            have hb2_z := (mem_erase.mp hb2).2; have hb3_z := (mem_erase.mp hb3).2
            have hb2B := (mem_inter.mp hb2_z).2; have hb3B := (mem_inter.mp hb3_z).2
            have hb12 : b1 ≠ b2 := (mem_erase.mp hb2).1.symm; have hb13 : b1 ≠ b3 := (mem_erase.mp hb3).1.symm
            have hb02 : b0 ≠ b2 := fun h => hb0nz (h ▸ hb2_z); have hb03 : b0 ≠ b3 := fun h => hb0nz (h ▸ hb3_z)
            let B' := (((B.erase b0).erase b1).erase b2).erase b3
            refine hcyc_pref [x, p2, y, b1, b2, z, b3] (by simp) (by simp)
              (by simp [hx2, hxy, (hne_xyz b1 hb1B).1.symm, (hne_xyz b2 hb2B).1.symm, hxz, (hne_xyz b3 hb3B).1.symm,
                hy2.symm, (hne_xyz b1 hb1B).2.1.symm, (hne_xyz b2 hb2B).2.1.symm, hz2.symm, (hne_xyz b3 hb3B).2.1.symm,
                (hne_xyz b1 hb1B).2.2.1.symm, (hne_xyz b2 hb2B).2.2.1.symm, hyz, (hne_xyz b3 hb3B).2.2.1.symm,
                hb12, (hne_xyz b1 hb1B).2.2.2, hb13, (hne_xyz b2 hb2B).2.2.2, hb23, (hne_xyz b3 hb3B).2.2.2.symm])
              (fun i hi => by
                have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by simp at hi; omega
                rcases this with rfl | rfl | rfl | rfl | rfl | rfl
                · exact hxp2
                · exact hp2y
                · exact (H.mem_neighborFinset y b1).mp (mem_inter.mp (mem_erase.mp hb1).2).1
                · exact hB_clique b1 hb1B b2 hb2B hb12
                · exact ((H.mem_neighborFinset z b2).mp (mem_inter.mp hb2_z).1).symm
                · exact (H.mem_neighborFinset z b3).mp (mem_inter.mp hb3_z).1)
              b0 hb0B (by simp [(hne_xyz b0 hb0B).1, (hne_xyz b0 hb0B).2.1, (hne_xyz b0 hb0B).2.2.1, hb01, hb02, (hne_xyz b0 hb0B).2.2.2, hb03])
              (fun _ => ((H.mem_neighborFinset x b0).mp (mem_inter.mp hb0).1).symm)
              (fun _ => hb3B) B' ((erase_subset _ _).trans ((erase_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _))))
              (fun b hb => ⟨(mem_erase.mp (erase_subset _ _ (erase_subset _ _ (erase_subset _ _ hb)))).1, by
                simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                have hbB := erase_subset _ _ (erase_subset _ _ (erase_subset _ _ (erase_subset _ _ hb)))
                exact ⟨(hne_p b hbB).1 |> fun _ => (hne_xyz b hbB).1, (hne_xyz b hbB).2.1, (hne_xyz b hbB).2.2.1,
                  (mem_erase.mp (erase_subset _ _ (erase_subset _ _ hb))).1,
                  (mem_erase.mp (erase_subset _ _ hb)).1, (hne_xyz b hbB).2.2.2, (mem_erase.mp hb).1⟩⟩)
              (by rw [card_erase_of_mem (mem_erase.mpr ⟨hb23.symm, mem_erase.mpr ⟨hb13.symm, mem_erase.mpr ⟨hb03.symm, hb3B⟩⟩⟩),
                card_erase_of_mem (mem_erase.mpr ⟨hb12.symm, mem_erase.mpr ⟨hb02.symm, hb2B⟩⟩),
                card_erase_of_mem (mem_erase.mpr ⟨hb01.symm, hb1B⟩), card_erase_of_mem hb0B, hB5]; simp)
          by_cases h14_eq : H.neighborFinset p1 ∩ B = H.neighborFinset p4 ∩ B
          · by_cases h13_eq : H.neighborFinset p1 ∩ B = H.neighborFinset p3 ∩ B
            · exfalso
              have hrem2 : (B \ (H.neighborFinset p1 ∩ B)).card = 2 := by
                rw [card_sdiff, inter_eq_left.mpr inter_subset_right, hB5, hdegB_1_3]
              obtain ⟨bx, hbx, by_, hby, hbxy⟩ := one_lt_card.mp (by omega : 1 < (B \ (H.neighborFinset p1 ∩ B)).card)
              have hbxB := (mem_sdiff.mp hbx).1; have hbyB := (mem_sdiff.mp hby).1
              have hx_only2 : H.neighborFinset bx ∩ A ⊆ {p2} := fun t ht => by
                have htA := (mem_inter.mp ht).2; have hbt := (H.mem_neighborFinset bx t).mp (mem_inter.mp ht).1
                rw [hAp] at htA; rcases mem_insert.mp htA with h1' | h'
                · exact absurd (mem_inter.mpr ⟨(H.mem_neighborFinset p1 bx).mpr (h1' ▸ hbt).symm, hbxB⟩) (mem_sdiff.mp hbx).2
                · rcases mem_insert.mp h' with h2' | h''; exact mem_singleton.mpr h2'
                  rcases mem_insert.mp h'' with h3' | h'''
                  · exact absurd (h13_eq ▸ mem_inter.mpr ⟨(H.mem_neighborFinset p3 bx).mpr (h3' ▸ hbt).symm, hbxB⟩) (mem_sdiff.mp hbx).2
                  · exact absurd (h14_eq ▸ mem_inter.mpr ⟨(H.mem_neighborFinset p4 bx).mpr ((mem_singleton.mp h''') ▸ hbt).symm, hbxB⟩) (mem_sdiff.mp hbx).2
              have hy_only2 : H.neighborFinset by_ ∩ A ⊆ {p2} := fun t ht => by
                have htA := (mem_inter.mp ht).2; have hbt := (H.mem_neighborFinset by_ t).mp (mem_inter.mp ht).1
                rw [hAp] at htA; rcases mem_insert.mp htA with h1' | h'
                · exact absurd (mem_inter.mpr ⟨(H.mem_neighborFinset p1 by_).mpr (h1' ▸ hbt).symm, hbyB⟩) (mem_sdiff.mp hby).2
                · rcases mem_insert.mp h' with h2' | h''; exact mem_singleton.mpr h2'
                  rcases mem_insert.mp h'' with h3' | h'''
                  · exact absurd (h13_eq ▸ mem_inter.mpr ⟨(H.mem_neighborFinset p3 by_).mpr (h3' ▸ hbt).symm, hbyB⟩) (mem_sdiff.mp hby).2
                  · exact absurd (h14_eq ▸ mem_inter.mpr ⟨(H.mem_neighborFinset p4 by_).mpr ((mem_singleton.mp h''') ▸ hbt).symm, hbyB⟩) (mem_sdiff.mp hby).2
              obtain ⟨tx, htx⟩ := hB_hit bx hbxB; obtain ⟨ty, hty⟩ := hB_hit by_ hbyB
              have htx2 : tx = p2 := mem_singleton.mp (hx_only2 htx)
              have hty2 : ty = p2 := mem_singleton.mp (hy_only2 hty)
              have hsub2 : {bx, by_} ⊆ H.neighborFinset p2 ∩ B := insert_subset
                (mem_inter.mpr ⟨(H.mem_neighborFinset p2 bx).mpr (htx2 ▸ (H.mem_neighborFinset bx tx).mp (mem_inter.mp htx).1).symm, hbxB⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨(H.mem_neighborFinset p2 by_).mpr (hty2 ▸ (H.mem_neighborFinset by_ ty).mp (mem_inter.mp hty).1).symm, hbyB⟩))
              have h2B := card_le_card hsub2; rw [card_pair hbxy] at h2B
              have h2A : 3 ≤ (H.neighborFinset p2 ∩ A).card := by
                have hsubA : {p1, p3, p4} ⊆ H.neighborFinset p2 ∩ A := insert_subset
                  (mem_inter.mpr ⟨(H.mem_neighborFinset p2 p1).mpr hadj12.symm, hp1⟩)
                  (insert_subset (mem_inter.mpr ⟨(H.mem_neighborFinset p2 p3).mpr hadj23, hp3⟩)
                    (singleton_subset_iff.mpr (mem_inter.mpr ⟨(H.mem_neighborFinset p2 p4).mpr h24', hp4⟩)))
                exact (by rw [card_insert_of_notMem, card_pair h34]; simp [h13, h14] : 3 = ({p1, p3, p4} : Finset W).card) ▸ card_le_card hsubA
              have := hA_degB p2 hp2; omega
            · exact hstar_aux p1 p4 p3 hp1 hp4 hp3 h14 h13 h34.symm h12 h24.symm h23.symm
                (by rw [hAp]; ext t; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]) hadj12 h24' hadj23 hdegB_1_3 hdegB_4_3 hdegB_3_3 h13_eq
          · exact hstar_aux p1 p3 p4 hp1 hp3 hp4 h13 h14 h34 h12 h23.symm h24.symm
              (by simp [hAp, insert_comm]) hadj12 hadj23 h24' hdegB_1_3 hdegB_3_3 hdegB_4_3 h14_eq
        · have hdegB_4 : (H.neighborFinset p4 ∩ B).card = 4 := by
            have := hA_degB p4 hp4
            have h2 : H.neighborFinset p4 ∩ A = ∅ := eq_empty_iff_forall_notMem.mpr fun t ht => by
              have h1t := (mem_inter.mp ht).1; have h2t := (mem_inter.mp ht).2; rw [hAp] at h2t; rcases mem_insert.mp h2t with ht1 | h'
              · exact h14' ((H.mem_neighborFinset p4 p1).mp (ht1 ▸ h1t)).symm
              · rcases mem_insert.mp h' with ht2 | h''; exact h24' ((H.mem_neighborFinset p4 p2).mp (ht2 ▸ h1t)).symm
                rcases mem_insert.mp h'' with ht3 | h'''; exact h34' ((H.mem_neighborFinset p4 p3).mp (ht3 ▸ h1t)).symm
                exact H.irrefl ((mem_singleton.mp h''') ▸ (H.mem_neighborFinset p4 t).mp h1t)
            rw [h2, card_empty] at this; omega
          obtain ⟨b0, hb0⟩ := card_pos.mp (by omega : 0 < (H.neighborFinset p1 ∩ B).card)
          have hb0B := (mem_inter.mp hb0).2
          obtain ⟨b1, hb1⟩ := card_pos.mp (by
            by_cases hm : b0 ∈ H.neighborFinset p3 ∩ B; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega :
            0 < ((H.neighborFinset p3 ∩ B).erase b0).card)
          have hb1B := (mem_inter.mp (mem_erase.mp hb1).2).2; have hb01 : b0 ≠ b1 := (mem_erase.mp hb1).1.symm
          let S4 := ((H.neighborFinset p4 ∩ B).erase b0).erase b1
          have hS4_ge2 : 2 ≤ S4.card := by
            have h1' : 3 ≤ ((H.neighborFinset p4 ∩ B).erase b0).card := by
              by_cases hm : b0 ∈ H.neighborFinset p4 ∩ B; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
            dsimp only [S4]; by_cases hm : b1 ∈ (H.neighborFinset p4 ∩ B).erase b0
            · rw [card_erase_of_mem hm]; omega
            · rw [erase_eq_of_notMem hm]; omega
          obtain ⟨b2, hb2, b3, hb3, hb23⟩ := one_lt_card.mp (by omega : 1 < S4.card)
          have hb2_4 := (mem_erase.mp (mem_erase.mp hb2).2).2; have hb3_4 := (mem_erase.mp (mem_erase.mp hb3).2).2
          have hb2B := (mem_inter.mp hb2_4).2; have hb3B := (mem_inter.mp hb3_4).2
          have hb02 : b0 ≠ b2 := (mem_erase.mp (mem_erase.mp hb2).2).1.symm; have hb12 : b1 ≠ b2 := (mem_erase.mp hb2).1.symm
          have hb03 : b0 ≠ b3 := (mem_erase.mp (mem_erase.mp hb3).2).1.symm; have hb13 : b1 ≠ b3 := (mem_erase.mp hb3).1.symm
          let B' := (((B.erase b0).erase b1).erase b2).erase b3
          refine hcyc_pref [p1, p2, p3, b1, b2, p4, b3] (by simp) (by simp)
            (by simp [h12, h13, (hne_p b1 hb1B).1.symm, (hne_p b2 hb2B).1.symm, h14, (hne_p b3 hb3B).1.symm,
              h23, (hne_p b1 hb1B).2.1.symm, (hne_p b2 hb2B).2.1.symm, h24, (hne_p b3 hb3B).2.1.symm,
              (hne_p b1 hb1B).2.2.1.symm, (hne_p b2 hb2B).2.2.1.symm, h34, (hne_p b3 hb3B).2.2.1.symm,
              hb12, (hne_p b1 hb1B).2.2.2, hb13, (hne_p b2 hb2B).2.2.2, hb23, (hne_p b3 hb3B).2.2.2.symm])
            (fun i hi => by
              have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by simp at hi; omega
              rcases this with rfl | rfl | rfl | rfl | rfl | rfl
              · exact hadj12
              · exact hadj23
              · exact (H.mem_neighborFinset p3 b1).mp (mem_inter.mp (mem_erase.mp hb1).2).1
              · exact hB_clique b1 hb1B b2 hb2B hb12
              · exact ((H.mem_neighborFinset p4 b2).mp (mem_inter.mp hb2_4).1).symm
              · exact (H.mem_neighborFinset p4 b3).mp (mem_inter.mp hb3_4).1)
            b0 hb0B (by simp [(hne_p b0 hb0B).1, (hne_p b0 hb0B).2.1, (hne_p b0 hb0B).2.2.1, hb01, hb02, (hne_p b0 hb0B).2.2.2, hb03])
            (fun _ => ((H.mem_neighborFinset p1 b0).mp (mem_inter.mp hb0).1).symm)
            (fun _ => hb3B) B' ((erase_subset _ _).trans ((erase_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _))))
            (fun b hb => ⟨(mem_erase.mp (erase_subset _ _ (erase_subset _ _ (erase_subset _ _ hb)))).1, by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
              have hbB := erase_subset _ _ (erase_subset _ _ (erase_subset _ _ (erase_subset _ _ hb)))
              exact ⟨(hne_p b hbB).1, (hne_p b hbB).2.1, (hne_p b hbB).2.2.1,
                (mem_erase.mp (erase_subset _ _ (erase_subset _ _ hb))).1,
                (mem_erase.mp (erase_subset _ _ hb)).1, (hne_p b hbB).2.2.2, (mem_erase.mp hb).1⟩⟩)
            (by rw [card_erase_of_mem (mem_erase.mpr ⟨hb23.symm, mem_erase.mpr ⟨hb13.symm, mem_erase.mpr ⟨hb03.symm, hb3B⟩⟩⟩),
              card_erase_of_mem (mem_erase.mpr ⟨hb12.symm, mem_erase.mpr ⟨hb02.symm, hb2B⟩⟩),
              card_erase_of_mem (mem_erase.mpr ⟨hb01.symm, hb1B⟩), card_erase_of_mem hb0B, hB5]; simp)
      -- Now handle no-P3 cases:
      -- 1) Check any P3 in A:
      by_cases hexP3 : ∃ p1 p2 p3 p4, p1 ∈ A ∧ p2 ∈ A ∧ p3 ∈ A ∧ p4 ∈ A ∧
          p1 ≠ p2 ∧ p1 ≠ p3 ∧ p1 ≠ p4 ∧ p2 ≠ p3 ∧ p2 ≠ p4 ∧ p3 ≠ p4 ∧
          A = {p1, p2, p3, p4} ∧ H.Adj p1 p2 ∧ H.Adj p2 p3
      · obtain ⟨p1, p2, p3, p4, hp1, hp2, hp3, hp4, h12, h13, h14, h23, h24, h34, hAp, hadj12, hadj23⟩ := hexP3
        exact hP3_4 p1 p2 p3 p4 hp1 hp2 hp3 hp4 h12 h13 h14 h23 h24 h34 hAp hadj12 hadj23
      · push Not at hexP3
        have hnoP3 : ∀ x y z : W, x ∈ A → y ∈ A → z ∈ A → x ≠ y → x ≠ z → y ≠ z → ¬ (H.Adj x y ∧ H.Adj y z) := by
          intro x y z hx hy hz hxy hxz hyz ⟨h1, h2⟩
          obtain ⟨w, hw⟩ := card_pos.mp (by
            rw [card_sdiff, inter_eq_left.mpr (insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))),
              card_insert_of_notMem (by simp [hxy, hxz]), card_pair hyz, hA4]; omega : 0 < (A \ {x, y, z}).card)
          have hwA := (mem_sdiff.mp hw).1
          have hwx : w ≠ x := fun h => (mem_sdiff.mp hw).2 (h ▸ mem_insert_self _ _)
          have hwy : w ≠ y := fun h => (mem_sdiff.mp hw).2 (h ▸ mem_insert_of_mem (mem_insert_self _ _))
          have hwz : w ≠ z := fun h => (mem_sdiff.mp hw).2 (h ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
          have hAx : A = {x, y, z, w} := (eq_of_subset_of_card_le
            (insert_subset hx (insert_subset hy (insert_subset hz (singleton_subset_iff.mpr hwA))))
            (by rw [card_insert_of_notMem (by simp [hxy, hxz, hwx.symm]), card_insert_of_notMem (by simp [hyz, hwy.symm]), card_pair hwz.symm, hA4])).symm
          exact hexP3 x y z w hx hy hz hwA hxy hxz hwx.symm hyz hwy.symm hwz.symm hAx h1 h2
        have h2K2 : ∀ p1 p2 p3 p4, p1 ∈ A → p2 ∈ A → p3 ∈ A → p4 ∈ A →
            p1 ≠ p2 → p1 ≠ p3 → p1 ≠ p4 → p2 ≠ p3 → p2 ≠ p4 → p3 ≠ p4 →
            A = {p1, p2, p3, p4} → H.Adj p1 p2 → H.Adj p3 p4 → Nonempty (CycleVec H 9) := by
          intro p1 p2 p3 p4 hp1 hp2 hp3 hp4 h12 h13 h14 h23 h24 h34 hAp hadj12 hadj34
          have h13' : ¬ H.Adj p1 p3 := fun h => hnoP3 p1 p3 p4 hp1 hp3 hp4 h13 h14 h34 ⟨h, hadj34⟩
          have h14' : ¬ H.Adj p1 p4 := fun h => hnoP3 p1 p4 p3 hp1 hp4 hp3 h14 h13 h34.symm ⟨h, hadj34.symm⟩
          have h23' : ¬ H.Adj p2 p3 := fun h => hnoP3 p2 p3 p4 hp2 hp3 hp4 h23 h24 h34 ⟨h, hadj34⟩
          have h24' : ¬ H.Adj p2 p4 := fun h => hnoP3 p2 p4 p3 hp2 hp4 hp3 h24 h23 h34.symm ⟨h, hadj34.symm⟩
          have hdegB3 : ∀ q ∈ A, (H.neighborFinset q ∩ B).card = 3 := fun q hq => by
            have := hA_degB q hq
            have hA1' : (H.neighborFinset q ∩ A).card = 1 := by
              rw [hAp] at hq; simp only [mem_insert, mem_singleton] at hq
              rcases hq with hq1 | hq2 | hq3 | hq4
              · rw [hq1]; have h2 : H.neighborFinset p1 ∩ A = {p2} := eq_of_subset_of_card_le (fun t ht => by
                  have h1t := (mem_inter.mp ht).1; have h2t := (mem_inter.mp ht).2; rw [hAp] at h2t; rcases mem_insert.mp h2t with ht1 | h'
                  · exact absurd (ht1 ▸ (H.mem_neighborFinset p1 t).mp h1t) H.irrefl
                  · rcases mem_insert.mp h' with ht2 | h''; exact mem_singleton.mpr ht2
                    rcases mem_insert.mp h'' with ht3 | h'''; exact absurd (ht3 ▸ (H.mem_neighborFinset p1 t).mp h1t) h13'
                    exact absurd ((mem_singleton.mp h''') ▸ (H.mem_neighborFinset p1 t).mp h1t) h14')
                  (by rw [card_singleton]; exact Nat.succ_le_of_lt (card_pos.mpr ⟨p2, mem_inter.mpr ⟨(H.mem_neighborFinset p1 p2).mpr hadj12, hp2⟩⟩)); rw [h2, card_singleton]
              · rw [hq2]; have h2 : H.neighborFinset p2 ∩ A = {p1} := eq_of_subset_of_card_le (fun t ht => by
                  have h1t := (mem_inter.mp ht).1; have h2t := (mem_inter.mp ht).2; rw [hAp] at h2t; rcases mem_insert.mp h2t with ht1 | h'
                  · exact mem_singleton.mpr ht1
                  · rcases mem_insert.mp h' with ht2 | h''; exact absurd (ht2 ▸ (H.mem_neighborFinset p2 t).mp h1t) H.irrefl
                    rcases mem_insert.mp h'' with ht3 | h'''; exact absurd (ht3 ▸ (H.mem_neighborFinset p2 t).mp h1t) h23'
                    exact absurd ((mem_singleton.mp h''') ▸ (H.mem_neighborFinset p2 t).mp h1t) h24')
                  (by rw [card_singleton]; exact Nat.succ_le_of_lt (card_pos.mpr ⟨p1, mem_inter.mpr ⟨(H.mem_neighborFinset p2 p1).mpr hadj12.symm, hp1⟩⟩)); rw [h2, card_singleton]
              · rw [hq3]; have h2 : H.neighborFinset p3 ∩ A = {p4} := eq_of_subset_of_card_le (fun t ht => by
                  have h1t := (mem_inter.mp ht).1; have h2t := (mem_inter.mp ht).2; rw [hAp] at h2t; rcases mem_insert.mp h2t with ht1 | h'
                  · exact absurd (ht1 ▸ (H.mem_neighborFinset p3 t).mp h1t) (fun h => h13' h.symm)
                  · rcases mem_insert.mp h' with ht2 | h''; exact absurd (ht2 ▸ (H.mem_neighborFinset p3 t).mp h1t) (fun h => h23' h.symm)
                    rcases mem_insert.mp h'' with ht3 | h'''; exact absurd (ht3 ▸ (H.mem_neighborFinset p3 t).mp h1t) H.irrefl
                    exact mem_singleton.mpr (mem_singleton.mp h'''))
                  (by rw [card_singleton]; exact Nat.succ_le_of_lt (card_pos.mpr ⟨p4, mem_inter.mpr ⟨(H.mem_neighborFinset p3 p4).mpr hadj34, hp4⟩⟩)); rw [h2, card_singleton]
              · rw [hq4]; have h2 : H.neighborFinset p4 ∩ A = {p3} := eq_of_subset_of_card_le (fun t ht => by
                  have h1t := (mem_inter.mp ht).1; have h2t := (mem_inter.mp ht).2; rw [hAp] at h2t; rcases mem_insert.mp h2t with ht1 | h'
                  · exact absurd (ht1 ▸ (H.mem_neighborFinset p4 t).mp h1t) (fun h => h14' h.symm)
                  · rcases mem_insert.mp h' with ht2 | h''; exact absurd (ht2 ▸ (H.mem_neighborFinset p4 t).mp h1t) (fun h => h24' h.symm)
                    rcases mem_insert.mp h'' with ht3 | h'''; exact mem_singleton.mpr ht3
                    exact absurd ((mem_singleton.mp h''') ▸ (H.mem_neighborFinset p4 t).mp h1t) H.irrefl)
                  (by rw [card_singleton]; exact Nat.succ_le_of_lt (card_pos.mpr ⟨p3, mem_inter.mpr ⟨(H.mem_neighborFinset p4 p3).mpr hadj34.symm, hp3⟩⟩)); rw [h2, card_singleton]
            omega
          have hne_p : ∀ b ∈ B, b ≠ p1 ∧ b ≠ p2 ∧ b ≠ p3 ∧ b ≠ p4 := fun b hb =>
            ⟨fun h => (mem_sdiff.mp hb).2 (h ▸ hp1), fun h => (mem_sdiff.mp hb).2 (h ▸ hp2),
              fun h => (mem_sdiff.mp hb).2 (h ▸ hp3), fun h => (mem_sdiff.mp hb).2 (h ▸ hp4)⟩
          have h_join : ∀ b0 ∈ H.neighborFinset p1 ∩ B, ∀ b1 ∈ H.neighborFinset p2 ∩ B, b0 ≠ b1 →
              ∀ b2 ∈ H.neighborFinset p3 ∩ B, ∀ b3 ∈ H.neighborFinset p4 ∩ B,
              b2 ≠ b0 → b2 ≠ b1 → b3 ≠ b0 → b3 ≠ b1 → b2 ≠ b3 → Nonempty (CycleVec H 9) := by
            intro b0 hb0 b1 hb1 hb01 b2 hb2 b3 hb3 hb20 hb21 hb30 hb31 hb23
            have hb0B := (mem_inter.mp hb0).2; have hb1B := (mem_inter.mp hb1).2
            have hb2B := (mem_inter.mp hb2).2; have hb3B := (mem_inter.mp hb3).2
            let B' := (((B.erase b0).erase b1).erase b2).erase b3
            refine hcyc_pref [p1, p2, b1, b2, p3, p4, b3] (by simp) (by simp)
              (by simp [h12, (hne_p b1 hb1B).1.symm, (hne_p b2 hb2B).1.symm, h13, h14, (hne_p b3 hb3B).1.symm,
                (hne_p b1 hb1B).2.1.symm, (hne_p b2 hb2B).2.1.symm, h23, h24, (hne_p b3 hb3B).2.1.symm,
                hb21.symm, (hne_p b1 hb1B).2.2.1, (hne_p b1 hb1B).2.2.2, hb31.symm,
                (hne_p b2 hb2B).2.2.1, (hne_p b2 hb2B).2.2.2, hb23,
                h34, (hne_p b3 hb3B).2.2.1.symm, (hne_p b3 hb3B).2.2.2.symm])
              (fun i hi => by
                have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by simp at hi; omega
                rcases this with rfl | rfl | rfl | rfl | rfl | rfl
                · exact hadj12
                · exact (H.mem_neighborFinset p2 b1).mp (mem_inter.mp hb1).1
                · exact hB_clique b1 hb1B b2 hb2B hb21.symm
                · exact ((H.mem_neighborFinset p3 b2).mp (mem_inter.mp hb2).1).symm
                · exact hadj34
                · exact (H.mem_neighborFinset p4 b3).mp (mem_inter.mp hb3).1)
              b0 hb0B (by simp [(hne_p b0 hb0B).1, (hne_p b0 hb0B).2.1, hb01, hb20.symm, (hne_p b0 hb0B).2.2.1, (hne_p b0 hb0B).2.2.2, hb30.symm])
              (fun _ => ((H.mem_neighborFinset p1 b0).mp (mem_inter.mp hb0).1).symm)
              (fun _ => hb3B) B' ((erase_subset _ _).trans ((erase_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _))))
              (fun b hb => ⟨(mem_erase.mp (erase_subset _ _ (erase_subset _ _ (erase_subset _ _ hb)))).1, by
                simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                have hbB := erase_subset _ _ (erase_subset _ _ (erase_subset _ _ (erase_subset _ _ hb)))
                exact ⟨(hne_p b hbB).1, (hne_p b hbB).2.1, (mem_erase.mp (erase_subset _ _ (erase_subset _ _ hb))).1,
                  (mem_erase.mp (erase_subset _ _ hb)).1, (hne_p b hbB).2.2.1, (hne_p b hbB).2.2.2, (mem_erase.mp hb).1⟩⟩)
              (by rw [card_erase_of_mem (mem_erase.mpr ⟨hb23.symm, mem_erase.mpr ⟨hb31, mem_erase.mpr ⟨hb30, hb3B⟩⟩⟩),
                card_erase_of_mem (mem_erase.mpr ⟨hb21, mem_erase.mpr ⟨hb20, hb2B⟩⟩),
                card_erase_of_mem (mem_erase.mpr ⟨hb01.symm, hb1B⟩), card_erase_of_mem hb0B, hB5]; simp)
          by_cases h34_eq : H.neighborFinset p3 ∩ B = H.neighborFinset p4 ∩ B
          · have hrem : (B \ (H.neighborFinset p3 ∩ B)).card = 2 := by
              rw [card_sdiff, inter_eq_left.mpr inter_subset_right, hB5, hdegB3 p3 hp3]
            obtain ⟨bx, hbx, by_, hby, hbxy⟩ := one_lt_card.mp (by omega : 1 < (B \ (H.neighborFinset p3 ∩ B)).card)
            have hbxB := (mem_sdiff.mp hbx).1; have hbyB := (mem_sdiff.mp hby).1
            have hbx_hit : H.Adj bx p1 ∨ H.Adj bx p2 := by
              obtain ⟨t, ht⟩ := hB_hit bx hbxB; have htA := (mem_inter.mp ht).2; have hbt := (H.mem_neighborFinset bx t).mp (mem_inter.mp ht).1
              rw [hAp] at htA; rcases mem_insert.mp htA with rfl | h'; exact Or.inl hbt
              rcases mem_insert.mp h' with rfl | h''; exact Or.inr hbt
              rcases mem_insert.mp h'' with ht3 | h'''
              · exact absurd (mem_inter.mpr ⟨(H.mem_neighborFinset p3 bx).mpr (ht3 ▸ hbt).symm, hbxB⟩) (mem_sdiff.mp hbx).2
              · exact absurd (h34_eq ▸ mem_inter.mpr ⟨(H.mem_neighborFinset p4 bx).mpr ((mem_singleton.mp h''') ▸ hbt).symm, hbxB⟩) (mem_sdiff.mp hbx).2
            have hby_hit : H.Adj by_ p1 ∨ H.Adj by_ p2 := by
              obtain ⟨t, ht⟩ := hB_hit by_ hbyB; have htA := (mem_inter.mp ht).2; have hbt := (H.mem_neighborFinset by_ t).mp (mem_inter.mp ht).1
              rw [hAp] at htA; rcases mem_insert.mp htA with rfl | h'; exact Or.inl hbt
              rcases mem_insert.mp h' with rfl | h''; exact Or.inr hbt
              rcases mem_insert.mp h'' with ht3 | h'''
              · exact absurd (mem_inter.mpr ⟨(H.mem_neighborFinset p3 by_).mpr (ht3 ▸ hbt).symm, hbyB⟩) (mem_sdiff.mp hby).2
              · exact absurd (h34_eq ▸ mem_inter.mpr ⟨(H.mem_neighborFinset p4 by_).mpr ((mem_singleton.mp h''') ▸ hbt).symm, hbyB⟩) (mem_sdiff.mp hby).2
            obtain ⟨b2, hb2, b3, hb3, hb23⟩ := one_lt_card.mp (by rw [hdegB3 p3 hp3]; omega : 1 < (H.neighborFinset p3 ∩ B).card)
            have hb2B := (mem_inter.mp hb2).2; have hb3B := (mem_inter.mp hb3).2
            have hb3_4 : b3 ∈ H.neighborFinset p4 ∩ B := h34_eq ▸ hb3
            have hne_x2 : bx ≠ b2 := fun h => (mem_sdiff.mp hbx).2 (h ▸ hb2)
            have hne_x3 : bx ≠ b3 := fun h => (mem_sdiff.mp hbx).2 (h ▸ hb3)
            have hne_y2 : by_ ≠ b2 := fun h => (mem_sdiff.mp hby).2 (h ▸ hb2)
            have hne_y3 : by_ ≠ b3 := fun h => (mem_sdiff.mp hby).2 (h ▸ hb3)
            rcases hbx_hit with hx1 | hx2 <;> rcases hby_hit with hy1 | hy2
            · -- Both bx, by_ hit p1! So p2 hits some b ∈ N(p3) ∩ B (`degB(p2)=3` and bx, by_ might not hit p2!)
              -- Actually pick b_rem = third element of N(p3) ∩ B = {b2, b3, b4}, p2 MUST hit >= 1 of {b2, b3, b4}, say b2!
              -- Then by_ - bx - p1 - p2 - b2 - b3 - p3 - p4 - b4 - by_! (Wait: b4 ~ p3, b3 ~ p4, b3 ~ p3...)
              obtain ⟨b4, hb4⟩ := card_pos.mp (by
                rw [card_erase_of_mem (mem_erase.mpr ⟨hb23.symm, hb3⟩), card_erase_of_mem hb2, hdegB3 p3 hp3]; omega :
                0 < (((H.neighborFinset p3 ∩ B).erase b2).erase b3).card)
              have hb4_3 := (mem_erase.mp (mem_erase.mp hb4).2).2
              have hb4B := (mem_inter.mp hb4_3).2
              have hb24 : b2 ≠ b4 := (mem_erase.mp (mem_erase.mp hb4).2).1.symm; have hb34 : b3 ≠ b4 := (mem_erase.mp hb4).1.symm
              have hS3_eq : H.neighborFinset p3 ∩ B = {b2, b3, b4} := (eq_of_subset_of_card_le
                (insert_subset hb2 (insert_subset hb3 (singleton_subset_iff.mpr hb4_3)))
                (by rw [card_insert_of_notMem (by simp [hb23, hb24]), card_pair hb34, hdegB3 p3 hp3])).symm
              have hp2_hit : ((H.neighborFinset p2 ∩ B) ∩ {b2, b3, b4}).Nonempty := by
                by_contra he; rw [not_nonempty_iff_eq_empty] at he
                have hdj : Disjoint (H.neighborFinset p2 ∩ B) {b2, b3, b4} := Finset.disjoint_left.mpr fun t h1 h2 =>
                  notMem_empty t (he ▸ mem_inter.mpr ⟨h1, h2⟩)
                have h1 := card_le_card (union_subset inter_subset_right (hS3_eq ▸ inter_subset_right) :
                  (H.neighborFinset p2 ∩ B) ∪ {b2, b3, b4} ⊆ B)
                rw [card_union_of_disjoint hdj, hdegB3 p2 hp2,
                  (by rw [card_insert_of_notMem (by simp [hb23, hb24]), card_pair hb34] : ({b2, b3, b4} : Finset W).card = 3), hB5] at h1
                omega
              obtain ⟨bc, hbc⟩ := hp2_hit
              have hbc_2 := (mem_inter.mp hbc).1; have hbc_S := (mem_inter.mp hbc).2
              have hbcB := (mem_inter.mp hbc_2).2
              have hne_xc : bx ≠ bc := fun h => (mem_sdiff.mp hbx).2 (hS3_eq ▸ h ▸ hbc_S)
              have hne_yc : by_ ≠ bc := fun h => (mem_sdiff.mp hby).2 (hS3_eq ▸ h ▸ hbc_S)
              obtain ⟨bd, hbd⟩ := card_pos.mp (by rw [card_erase_of_mem hbc_S, card_insert_of_notMem (by simp [hb23, hb24]), card_pair hb34]; omega :
                0 < (({b2, b3, b4} : Finset W).erase bc).card)
              have hbd_S := (mem_erase.mp hbd).2; have hcd : bc ≠ bd := (mem_erase.mp hbd).1.symm
              have hbd_3 : bd ∈ H.neighborFinset p3 ∩ B := hS3_eq ▸ hbd_S
              have hbdB := (mem_inter.mp hbd_3).2
              have hne_xd : bx ≠ bd := fun h => (mem_sdiff.mp hbx).2 (hS3_eq ▸ h ▸ hbd_S)
              have hne_yd : by_ ≠ bd := fun h => (mem_sdiff.mp hby).2 (hS3_eq ▸ h ▸ hbd_S)
              obtain ⟨be, hbe⟩ := card_pos.mp (by
                rw [card_erase_of_mem (mem_erase.mpr ⟨hcd.symm, hbd_S⟩), card_erase_of_mem hbc_S, card_insert_of_notMem (by simp [hb23, hb24]), card_pair hb34]; omega :
                0 < ((({b2, b3, b4} : Finset W).erase bc).erase bd).card)
              have hbe_S := (mem_erase.mp (mem_erase.mp hbe).2).2
              have hce : bc ≠ be := (mem_erase.mp (mem_erase.mp hbe).2).1.symm; have hde : bd ≠ be := (mem_erase.mp hbe).1.symm
              have hbe_4 : be ∈ H.neighborFinset p4 ∩ B := h34_eq ▸ hS3_eq ▸ hbe_S
              have hbeB := (mem_inter.mp hbe_4).2
              have hne_xe : bx ≠ be := fun h => (mem_sdiff.mp hbx).2 (hS3_eq ▸ h ▸ hbe_S)
              have hne_ye : by_ ≠ be := fun h => (mem_sdiff.mp hby).2 (hS3_eq ▸ h ▸ hbe_S)
              exact hcyc_pref [p1, p2, bc, bd, p3, p4, be, by_] (by simp) (by simp)
                (by simp [h12, (hne_p bc hbcB).1.symm, (hne_p bd hbdB).1.symm, h13, h14, (hne_p be hbeB).1.symm, (hne_p by_ hbyB).1.symm,
                  (hne_p bc hbcB).2.1.symm, (hne_p bd hbdB).2.1.symm, h23, h24, (hne_p be hbeB).2.1.symm, (hne_p by_ hbyB).2.1.symm,
                  hcd, (hne_p bc hbcB).2.2.1, (hne_p bc hbcB).2.2.2, hce, hne_yc.symm,
                  (hne_p bd hbdB).2.2.1, (hne_p bd hbdB).2.2.2, hde, hne_yd.symm,
                  h34, (hne_p be hbeB).2.2.1.symm, (hne_p by_ hbyB).2.2.1.symm,
                  (hne_p be hbeB).2.2.2.symm, (hne_p by_ hbyB).2.2.2.symm, hne_ye.symm])
                (fun i hi => by
                  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by simp at hi; omega
                  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact hadj12
                  · exact (H.mem_neighborFinset p2 bc).mp (mem_inter.mp hbc_2).1
                  · exact hB_clique bc hbcB bd hbdB hcd
                  · exact ((H.mem_neighborFinset p3 bd).mp (mem_inter.mp hbd_3).1).symm
                  · exact hadj34
                  · exact (H.mem_neighborFinset p4 be).mp (mem_inter.mp hbe_4).1
                  · exact hB_clique be hbeB by_ hbyB hne_ye.symm)
                bx hbxB (by simp [(hne_p bx hbxB).1, (hne_p bx hbxB).2.1, hne_xc, hne_xd, (hne_p bx hbxB).2.2.1, (hne_p bx hbxB).2.2.2, hne_xe, hbxy])
                (fun _ => hx1) (fun _ => hbyB) ∅ (empty_subset _) (fun _ h => absurd h (notMem_empty _)) (by simp)
            · exact h_join bx (mem_inter.mpr ⟨(H.mem_neighborFinset p1 bx).mpr hx1.symm, hbxB⟩)
                by_ (mem_inter.mpr ⟨(H.mem_neighborFinset p2 by_).mpr hy2.symm, hbyB⟩) hbxy
                b2 hb2 b3 hb3_4 hne_x2.symm hne_y2.symm hne_x3.symm hne_y3.symm hb23
            · exact h_join by_ (mem_inter.mpr ⟨(H.mem_neighborFinset p1 by_).mpr hy1.symm, hbyB⟩)
                bx (mem_inter.mpr ⟨(H.mem_neighborFinset p2 bx).mpr hx2.symm, hbxB⟩) hbxy.symm
                b2 hb2 b3 hb3_4 hne_y2.symm hne_x2.symm hne_y3.symm hne_x3.symm hb23
            · -- Both hit p2! Symmetrical to both hitting p1: swap p1 and p2!
              obtain ⟨b4, hb4⟩ := card_pos.mp (by
                rw [card_erase_of_mem (mem_erase.mpr ⟨hb23.symm, hb3⟩), card_erase_of_mem hb2, hdegB3 p3 hp3]; omega :
                0 < (((H.neighborFinset p3 ∩ B).erase b2).erase b3).card)
              have hb4_3 := (mem_erase.mp (mem_erase.mp hb4).2).2
              have hb24 : b2 ≠ b4 := (mem_erase.mp (mem_erase.mp hb4).2).1.symm; have hb34 : b3 ≠ b4 := (mem_erase.mp hb4).1.symm
              have hS3_eq : H.neighborFinset p3 ∩ B = {b2, b3, b4} := (eq_of_subset_of_card_le
                (insert_subset hb2 (insert_subset hb3 (singleton_subset_iff.mpr hb4_3)))
                (by rw [card_insert_of_notMem (by simp [hb23, hb24]), card_pair hb34, hdegB3 p3 hp3])).symm
              have hp1_hit : ((H.neighborFinset p1 ∩ B) ∩ {b2, b3, b4}).Nonempty := by
                by_contra he; rw [not_nonempty_iff_eq_empty] at he
                have hdj : Disjoint (H.neighborFinset p1 ∩ B) {b2, b3, b4} := Finset.disjoint_left.mpr fun t h1 h2 =>
                  notMem_empty t (he ▸ mem_inter.mpr ⟨h1, h2⟩)
                have h1 := card_le_card (union_subset inter_subset_right (hS3_eq ▸ inter_subset_right) :
                  (H.neighborFinset p1 ∩ B) ∪ {b2, b3, b4} ⊆ B)
                rw [card_union_of_disjoint hdj, hdegB3 p1 hp1,
                  (by rw [card_insert_of_notMem (by simp [hb23, hb24]), card_pair hb34] : ({b2, b3, b4} : Finset W).card = 3), hB5] at h1
                omega
              obtain ⟨bc, hbc⟩ := hp1_hit
              have hbc_1 := (mem_inter.mp hbc).1; have hbc_S := (mem_inter.mp hbc).2; have hbcB := (mem_inter.mp hbc_1).2
              have hne_xc : bx ≠ bc := fun h => (mem_sdiff.mp hbx).2 (hS3_eq ▸ h ▸ hbc_S)
              have hne_yc : by_ ≠ bc := fun h => (mem_sdiff.mp hby).2 (hS3_eq ▸ h ▸ hbc_S)
              obtain ⟨bd, hbd⟩ := card_pos.mp (by rw [card_erase_of_mem hbc_S, card_insert_of_notMem (by simp [hb23, hb24]), card_pair hb34]; omega :
                0 < (({b2, b3, b4} : Finset W).erase bc).card)
              have hbd_S := (mem_erase.mp hbd).2; have hcd : bc ≠ bd := (mem_erase.mp hbd).1.symm
              have hbd_3 : bd ∈ H.neighborFinset p3 ∩ B := hS3_eq ▸ hbd_S; have hbdB := (mem_inter.mp hbd_3).2
              have hne_xd : bx ≠ bd := fun h => (mem_sdiff.mp hbx).2 (hS3_eq ▸ h ▸ hbd_S)
              have hne_yd : by_ ≠ bd := fun h => (mem_sdiff.mp hby).2 (hS3_eq ▸ h ▸ hbd_S)
              obtain ⟨be, hbe⟩ := card_pos.mp (by
                rw [card_erase_of_mem (mem_erase.mpr ⟨hcd.symm, hbd_S⟩), card_erase_of_mem hbc_S, card_insert_of_notMem (by simp [hb23, hb24]), card_pair hb34]; omega :
                0 < ((({b2, b3, b4} : Finset W).erase bc).erase bd).card)
              have hbe_S := (mem_erase.mp (mem_erase.mp hbe).2).2
              have hce : bc ≠ be := (mem_erase.mp (mem_erase.mp hbe).2).1.symm; have hde : bd ≠ be := (mem_erase.mp hbe).1.symm
              have hbe_4 : be ∈ H.neighborFinset p4 ∩ B := h34_eq ▸ hS3_eq ▸ hbe_S; have hbeB := (mem_inter.mp hbe_4).2
              have hne_xe : bx ≠ be := fun h => (mem_sdiff.mp hbx).2 (hS3_eq ▸ h ▸ hbe_S)
              have hne_ye : by_ ≠ be := fun h => (mem_sdiff.mp hby).2 (hS3_eq ▸ h ▸ hbe_S)
              exact hcyc_pref [p2, p1, bc, bd, p3, p4, be, by_] (by simp) (by simp)
                (by simp [h12.symm, (hne_p bc hbcB).2.1.symm, (hne_p bd hbdB).2.1.symm, h23, h24, (hne_p be hbeB).2.1.symm, (hne_p by_ hbyB).2.1.symm,
                  (hne_p bc hbcB).1.symm, (hne_p bd hbdB).1.symm, h13, h14, (hne_p be hbeB).1.symm, (hne_p by_ hbyB).1.symm,
                  hcd, (hne_p bc hbcB).2.2.1, (hne_p bc hbcB).2.2.2, hce, hne_yc.symm,
                  (hne_p bd hbdB).2.2.1, (hne_p bd hbdB).2.2.2, hde, hne_yd.symm,
                  h34, (hne_p be hbeB).2.2.1.symm, (hne_p by_ hbyB).2.2.1.symm,
                  (hne_p be hbeB).2.2.2.symm, (hne_p by_ hbyB).2.2.2.symm, hne_ye.symm])
                (fun i hi => by
                  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by simp at hi; omega
                  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact hadj12.symm
                  · exact (H.mem_neighborFinset p1 bc).mp (mem_inter.mp hbc_1).1
                  · exact hB_clique bc hbcB bd hbdB hcd
                  · exact ((H.mem_neighborFinset p3 bd).mp (mem_inter.mp hbd_3).1).symm
                  · exact hadj34
                  · exact (H.mem_neighborFinset p4 be).mp (mem_inter.mp hbe_4).1
                  · exact hB_clique be hbeB by_ hbyB hne_ye.symm)
                bx hbxB (by simp [(hne_p bx hbxB).2.1, (hne_p bx hbxB).1, hne_xc, hne_xd, (hne_p bx hbxB).2.2.1, (hne_p bx hbxB).2.2.2, hne_xe, hbxy])
                (fun _ => hx2) (fun _ => hbyB) ∅ (empty_subset _) (fun _ h => absurd h (notMem_empty _)) (by simp)
          · obtain ⟨b0, hb0⟩ := card_pos.mp (by rw [hdegB3 p1 hp1]; omega : 0 < (H.neighborFinset p1 ∩ B).card)
            obtain ⟨b1, hb1⟩ := card_pos.mp (by
              by_cases hm : b0 ∈ H.neighborFinset p2 ∩ B; rw [card_erase_of_mem hm, hdegB3 p2 hp2]; omega
              rw [erase_eq_of_notMem hm, hdegB3 p2 hp2]; omega : 0 < ((H.neighborFinset p2 ∩ B).erase b0).card)
            have hb01 : b0 ≠ b1 := (mem_erase.mp hb1).1.symm
            let S3' := ((H.neighborFinset p3 ∩ B).erase b0).erase b1
            let S4' := ((H.neighborFinset p4 ∩ B).erase b0).erase b1
            have hS3'_ge1 : 1 ≤ S3'.card := by
              have h1' : 2 ≤ ((H.neighborFinset p3 ∩ B).erase b0).card := by
                by_cases hm : b0 ∈ H.neighborFinset p3 ∩ B
                · rw [card_erase_of_mem hm, hdegB3 p3 hp3]
                · rw [erase_eq_of_notMem hm, hdegB3 p3 hp3]; omega
              dsimp only [S3']; by_cases hm : b1 ∈ (H.neighborFinset p3 ∩ B).erase b0
              · rw [card_erase_of_mem hm]; omega
              · rw [erase_eq_of_notMem hm]; omega
            have hS4'_ge1 : 1 ≤ S4'.card := by
              have h1' : 2 ≤ ((H.neighborFinset p4 ∩ B).erase b0).card := by
                by_cases hm : b0 ∈ H.neighborFinset p4 ∩ B
                · rw [card_erase_of_mem hm, hdegB3 p4 hp4]
                · rw [erase_eq_of_notMem hm, hdegB3 p4 hp4]; omega
              dsimp only [S4']; by_cases hm : b1 ∈ (H.neighborFinset p4 ∩ B).erase b0
              · rw [card_erase_of_mem hm]; omega
              · rw [erase_eq_of_notMem hm]; omega
            by_cases hex_diff : ∃ b2 ∈ S3', ∃ b3 ∈ S4', b2 ≠ b3
            · obtain ⟨b2, hb2, b3, hb3, hb23⟩ := hex_diff
              exact h_join b0 hb0 b1 (mem_erase.mp hb1).2 hb01 b2 (mem_erase.mp (mem_erase.mp hb2).2).2
                b3 (mem_erase.mp (mem_erase.mp hb3).2).2 (mem_erase.mp (mem_erase.mp hb2).2).1
                (mem_erase.mp hb2).1 (mem_erase.mp (mem_erase.mp hb3).2).1 (mem_erase.mp hb3).1 hb23
            · exfalso; push Not at hex_diff
              obtain ⟨b2, hb2⟩ := card_pos.mp hS3'_ge1; obtain ⟨b3, hb3⟩ := card_pos.mp hS4'_ge1
              have h23_eq : b2 = b3 := hex_diff b2 hb2 b3 hb3
              have hS3'_1 : S3' = {b2} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hb2) (by
                by_contra hgt; rw [card_singleton] at hgt; obtain ⟨x, hx⟩ := card_pos.mp (by rw [card_erase_of_mem hb2]; omega : 0 < (S3'.erase b2).card)
                exact (mem_erase.mp hx).1 (hex_diff x (mem_erase.mp hx).2 b3 hb3 |>.trans h23_eq.symm))).symm
              have hS4'_1 : S4' = {b2} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (h23_eq ▸ hb3)) (by
                by_contra hgt; rw [card_singleton] at hgt; obtain ⟨x, hx⟩ := card_pos.mp (by rw [card_erase_of_mem (h23_eq ▸ hb3)]; omega : 0 < (S4'.erase b2).card)
                exact (mem_erase.mp hx).1 (hex_diff b2 hb2 x (mem_erase.mp hx).2).symm)).symm
              have hb0_3 : b0 ∈ H.neighborFinset p3 ∩ B := by
                by_contra hno
                have h1' : (H.neighborFinset p3 ∩ B).erase b0 = H.neighborFinset p3 ∩ B := erase_eq_of_notMem hno
                have h2' : S3'.card ≥ 2 := by
                  dsimp only [S3']; rw [h1']; by_cases hm : b1 ∈ H.neighborFinset p3 ∩ B
                  · rw [card_erase_of_mem hm, hdegB3 p3 hp3]
                  · rw [erase_eq_of_notMem hm, hdegB3 p3 hp3]; omega
                rw [hS3'_1, card_singleton] at h2'; omega
              have hb1_3 : b1 ∈ H.neighborFinset p3 ∩ B := by
                by_contra hno
                have h1' : ((H.neighborFinset p3 ∩ B).erase b0).erase b1 = (H.neighborFinset p3 ∩ B).erase b0 :=
                  erase_eq_of_notMem fun h => hno (erase_subset _ _ h)
                have h2' : S3'.card ≥ 2 := by dsimp only [S3']; rw [h1', card_erase_of_mem hb0_3, hdegB3 p3 hp3]
                rw [hS3'_1, card_singleton] at h2'; omega
              have hb0_4 : b0 ∈ H.neighborFinset p4 ∩ B := by
                by_contra hno
                have h1' : (H.neighborFinset p4 ∩ B).erase b0 = H.neighborFinset p4 ∩ B := erase_eq_of_notMem hno
                have h2' : S4'.card ≥ 2 := by
                  dsimp only [S4']; rw [h1']; by_cases hm : b1 ∈ H.neighborFinset p4 ∩ B
                  · rw [card_erase_of_mem hm, hdegB3 p4 hp4]
                  · rw [erase_eq_of_notMem hm, hdegB3 p4 hp4]; omega
                rw [hS4'_1, card_singleton] at h2'; omega
              have hb1_4 : b1 ∈ H.neighborFinset p4 ∩ B := by
                by_contra hno
                have h1' : ((H.neighborFinset p4 ∩ B).erase b0).erase b1 = (H.neighborFinset p4 ∩ B).erase b0 :=
                  erase_eq_of_notMem fun h => hno (erase_subset _ _ h)
                have h2' : S4'.card ≥ 2 := by dsimp only [S4']; rw [h1', card_erase_of_mem hb0_4, hdegB3 p4 hp4]
                rw [hS4'_1, card_singleton] at h2'; omega
              have hb2_3 := (mem_erase.mp (mem_erase.mp hb2).2).2; have hb2_4 := h23_eq ▸ (mem_erase.mp (mem_erase.mp hb3).2).2
              have hb20 : b2 ≠ b0 := (mem_erase.mp (mem_erase.mp hb2).2).1; have hb21 : b2 ≠ b1 := (mem_erase.mp hb2).1
              have hS3_eq : H.neighborFinset p3 ∩ B = {b0, b1, b2} := (eq_of_subset_of_card_le
                (insert_subset hb0_3 (insert_subset hb1_3 (singleton_subset_iff.mpr hb2_3)))
                (by rw [card_insert_of_notMem (by simp [hb01, hb20.symm]), card_pair hb21.symm, hdegB3 p3 hp3])).symm
              have hS4_eq : H.neighborFinset p4 ∩ B = {b0, b1, b2} := (eq_of_subset_of_card_le
                (insert_subset hb0_4 (insert_subset hb1_4 (singleton_subset_iff.mpr hb2_4)))
                (by rw [card_insert_of_notMem (by simp [hb01, hb20.symm]), card_pair hb21.symm, hdegB3 p4 hp4])).symm
              exact h34_eq (hS3_eq.trans hS4_eq.symm)
        -- Now handle 1 edge (`K2 + I2`) and 0 edges (`I4`)!
        have hK2I2 : ∀ p1 p2 p3 p4, p1 ∈ A → p2 ∈ A → p3 ∈ A → p4 ∈ A →
            p1 ≠ p2 → p1 ≠ p3 → p1 ≠ p4 → p2 ≠ p3 → p2 ≠ p4 → p3 ≠ p4 →
            A = {p1, p2, p3, p4} → H.Adj p1 p2 →
            ¬ H.Adj p1 p3 → ¬ H.Adj p1 p4 → ¬ H.Adj p2 p3 → ¬ H.Adj p2 p4 → ¬ H.Adj p3 p4 →
            Nonempty (CycleVec H 9) := by
          intro p1 p2 p3 p4 hp1 hp2 hp3 hp4 h12 h13 h14 h23 h24 h34 hAp hadj12 h13' h14' h23' h24' h34'
          have hdegB1 : (H.neighborFinset p1 ∩ B).card = 3 := by
            have := hA_degB p1 hp1
            have h2 : H.neighborFinset p1 ∩ A = {p2} := eq_of_subset_of_card_le (fun t ht => by
              have h1t := (mem_inter.mp ht).1; have h2t := (mem_inter.mp ht).2; rw [hAp] at h2t; rcases mem_insert.mp h2t with ht1 | h'
              · exact absurd (ht1 ▸ (H.mem_neighborFinset p1 t).mp h1t) H.irrefl
              · rcases mem_insert.mp h' with ht2 | h''; exact mem_singleton.mpr ht2
                rcases mem_insert.mp h'' with ht3 | h'''; exact absurd (ht3 ▸ (H.mem_neighborFinset p1 t).mp h1t) h13'
                exact absurd ((mem_singleton.mp h''') ▸ (H.mem_neighborFinset p1 t).mp h1t) h14')
              (by rw [card_singleton]; exact card_pos.mpr ⟨p2, mem_inter.mpr ⟨(H.mem_neighborFinset p1 p2).mpr hadj12, hp2⟩⟩)
            rw [h2, card_singleton] at this; omega
          have hdegB2 : (H.neighborFinset p2 ∩ B).card = 3 := by
            have := hA_degB p2 hp2
            have h2 : H.neighborFinset p2 ∩ A = {p1} := eq_of_subset_of_card_le (fun t ht => by
              have h1t := (mem_inter.mp ht).1; have h2t := (mem_inter.mp ht).2; rw [hAp] at h2t; rcases mem_insert.mp h2t with ht1 | h'
              · exact mem_singleton.mpr ht1
              · rcases mem_insert.mp h' with ht2 | h''; exact absurd (ht2 ▸ (H.mem_neighborFinset p2 t).mp h1t) H.irrefl
                rcases mem_insert.mp h'' with ht3 | h'''; exact absurd (ht3 ▸ (H.mem_neighborFinset p2 t).mp h1t) h23'
                exact absurd ((mem_singleton.mp h''') ▸ (H.mem_neighborFinset p2 t).mp h1t) h24')
              (by rw [card_singleton]; exact card_pos.mpr ⟨p1, mem_inter.mpr ⟨(H.mem_neighborFinset p2 p1).mpr hadj12.symm, hp1⟩⟩)
            rw [h2, card_singleton] at this; omega
          have hdegB3 : (H.neighborFinset p3 ∩ B).card = 4 := by
            have := hA_degB p3 hp3
            have h2 : H.neighborFinset p3 ∩ A = ∅ := eq_empty_iff_forall_notMem.mpr fun t ht => by
              have h1t := (mem_inter.mp ht).1; have h2t := (mem_inter.mp ht).2; rw [hAp] at h2t; rcases mem_insert.mp h2t with ht1 | h'
              · exact h13' (ht1 ▸ (H.mem_neighborFinset p3 t).mp h1t).symm
              · rcases mem_insert.mp h' with ht2 | h''; exact h23' (ht2 ▸ (H.mem_neighborFinset p3 t).mp h1t).symm
                rcases mem_insert.mp h'' with ht3 | h'''; exact H.irrefl (ht3 ▸ (H.mem_neighborFinset p3 t).mp h1t)
                exact h34' ((mem_singleton.mp h''') ▸ (H.mem_neighborFinset p3 t).mp h1t)
            rw [h2, card_empty] at this; omega
          have hdegB4 : (H.neighborFinset p4 ∩ B).card = 4 := by
            have := hA_degB p4 hp4
            have h2 : H.neighborFinset p4 ∩ A = ∅ := eq_empty_iff_forall_notMem.mpr fun t ht => by
              have h1t := (mem_inter.mp ht).1; have h2t := (mem_inter.mp ht).2; rw [hAp] at h2t; rcases mem_insert.mp h2t with ht1 | h'
              · exact h14' ((H.mem_neighborFinset p4 p1).mp (ht1 ▸ h1t)).symm
              · rcases mem_insert.mp h' with ht2 | h''; exact h24' ((H.mem_neighborFinset p4 p2).mp (ht2 ▸ h1t)).symm
                rcases mem_insert.mp h'' with ht3 | h'''; exact h34' ((H.mem_neighborFinset p4 p3).mp (ht3 ▸ h1t)).symm
                exact H.irrefl ((mem_singleton.mp h''') ▸ (H.mem_neighborFinset p4 t).mp h1t)
            rw [h2, card_empty] at this; omega
          have hne_p : ∀ b ∈ B, b ≠ p1 ∧ b ≠ p2 ∧ b ≠ p3 ∧ b ≠ p4 := fun b hb =>
            ⟨fun h => (mem_sdiff.mp hb).2 (h ▸ hp1), fun h => (mem_sdiff.mp hb).2 (h ▸ hp2),
              fun h => (mem_sdiff.mp hb).2 (h ▸ hp3), fun h => (mem_sdiff.mp hb).2 (h ▸ hp4)⟩
          have hbuild : ∀ b0 b1 : W, b0 ∈ H.neighborFinset p1 ∩ B → b1 ∈ H.neighborFinset p2 ∩ B → b0 ≠ b1 →
              ∀ b2 b3 b4 : W, b2 ∈ H.neighborFinset p3 ∩ B → b3 ∈ (H.neighborFinset p3 ∩ B) ∩ (H.neighborFinset p4 ∩ B) →
              b4 ∈ H.neighborFinset p4 ∩ B →
              b2 ≠ b0 → b2 ≠ b1 → b3 ≠ b0 → b3 ≠ b1 → b4 ≠ b0 → b4 ≠ b1 →
              b2 ≠ b3 → b2 ≠ b4 → b3 ≠ b4 → Nonempty (CycleVec H 9) := by
            intro b0 b1 hb0 hb1 hb01 b2 b3 b4 hb2 hb3 hb4 hb20 hb21 hb30 hb31 hb40 hb41 hb23 hb24 hb34
            have hb0B := (mem_inter.mp hb0).2; have hb1B := (mem_inter.mp hb1).2; have hb2B := (mem_inter.mp hb2).2
            have hb3B := (mem_inter.mp (mem_inter.mp hb3).1).2; have hb4B := (mem_inter.mp hb4).2
            refine hcyc_pref [p1, p2, b1, b2, p3, b3, p4, b4] (by simp) (by simp)
              (by simp [h12, (hne_p b1 hb1B).1.symm, (hne_p b2 hb2B).1.symm, h13, (hne_p b3 hb3B).1.symm, h14, (hne_p b4 hb4B).1.symm,
                (hne_p b1 hb1B).2.1.symm, (hne_p b2 hb2B).2.1.symm, h23, (hne_p b3 hb3B).2.1.symm, h24, (hne_p b4 hb4B).2.1.symm,
                hb21.symm, (hne_p b1 hb1B).2.2.1, hb31.symm, (hne_p b1 hb1B).2.2.2, hb41.symm,
                (hne_p b2 hb2B).2.2.1, hb23, (hne_p b2 hb2B).2.2.2, hb24,
                (hne_p b3 hb3B).2.2.1.symm, h34, (hne_p b4 hb4B).2.2.1.symm, (hne_p b3 hb3B).2.2.2, hb34, (hne_p b4 hb4B).2.2.2.symm])
              (fun i hi => by
                have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by simp at hi; omega
                rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact hadj12
                · exact (H.mem_neighborFinset p2 b1).mp (mem_inter.mp hb1).1
                · exact hB_clique b1 hb1B b2 hb2B hb21.symm
                · exact ((H.mem_neighborFinset p3 b2).mp (mem_inter.mp hb2).1).symm
                · exact (H.mem_neighborFinset p3 b3).mp (mem_inter.mp (mem_inter.mp hb3).1).1
                · exact ((H.mem_neighborFinset p4 b3).mp (mem_inter.mp (mem_inter.mp hb3).2).1).symm
                · exact (H.mem_neighborFinset p4 b4).mp (mem_inter.mp hb4).1)
              b0 hb0B (by simp [(hne_p b0 hb0B).1, (hne_p b0 hb0B).2.1, hb01, hb20.symm, (hne_p b0 hb0B).2.2.1, hb30.symm, (hne_p b0 hb0B).2.2.2, hb40.symm])
              (fun _ => ((H.mem_neighborFinset p1 b0).mp (mem_inter.mp hb0).1).symm)
              (fun _ => hb4B) ∅ (empty_subset _) (fun _ h => absurd h (notMem_empty _)) (by simp)
          obtain ⟨b0, hb0⟩ := card_pos.mp (by omega : 0 < (H.neighborFinset p1 ∩ B).card)
          obtain ⟨b1, hb1⟩ := card_pos.mp (by
            by_cases hm : b0 ∈ H.neighborFinset p2 ∩ B; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega :
            0 < ((H.neighborFinset p2 ∩ B).erase b0).card)
          have hb0B := (mem_inter.mp hb0).2; have hb1B := (mem_inter.mp (mem_erase.mp hb1).2).2
          have hb01 : b0 ≠ b1 := (mem_erase.mp hb1).1.symm
          let B' := (B.erase b0).erase b1
          have hB'3 : B'.card = 3 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hb01.symm, hb1B⟩), card_erase_of_mem hb0B, hB5]
          let S3' := ((H.neighborFinset p3 ∩ B).erase b0).erase b1
          let S4' := ((H.neighborFinset p4 ∩ B).erase b0).erase b1
          have hS3'_ge2 : 2 ≤ S3'.card := by
            have h1' : 3 ≤ ((H.neighborFinset p3 ∩ B).erase b0).card := by
              by_cases hm : b0 ∈ H.neighborFinset p3 ∩ B; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
            dsimp only [S3']; by_cases hm : b1 ∈ (H.neighborFinset p3 ∩ B).erase b0; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
          have hS4'_ge2 : 2 ≤ S4'.card := by
            have h1' : 3 ≤ ((H.neighborFinset p4 ∩ B).erase b0).card := by
              by_cases hm : b0 ∈ H.neighborFinset p4 ∩ B; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
            dsimp only [S4']; by_cases hm : b1 ∈ (H.neighborFinset p4 ∩ B).erase b0
            · rw [card_erase_of_mem hm]; omega
            · rw [erase_eq_of_notMem hm]; omega
          have hex_b3 : (S3' ∩ S4').Nonempty := by
            by_contra h0; rw [not_nonempty_iff_eq_empty] at h0
            have hdj : Disjoint S3' S4' := Finset.disjoint_left.mpr fun t h1 h2 =>
              notMem_empty t (h0 ▸ mem_inter.mpr ⟨h1, h2⟩)
            have hsub : S3' ∪ S4' ⊆ B' := union_subset
              (fun t ht => mem_erase.mpr ⟨(mem_erase.mp ht).1, mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp ht).2).1,
                (mem_inter.mp (mem_erase.mp (mem_erase.mp ht).2).2).2⟩⟩)
              (fun t ht => mem_erase.mpr ⟨(mem_erase.mp ht).1, mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp ht).2).1,
                (mem_inter.mp (mem_erase.mp (mem_erase.mp ht).2).2).2⟩⟩)
            have h1 := card_le_card hsub; rw [card_union_of_disjoint hdj, hB'3] at h1; omega
          obtain ⟨b3, hb3⟩ := hex_b3
          have hb3_S3 := (mem_inter.mp hb3).1; have hb3_S4 := (mem_inter.mp hb3).2
          by_cases hdiff24 : ∃ b2 ∈ S3'.erase b3, ∃ b4 ∈ S4'.erase b3, b2 ≠ b4
          · obtain ⟨b2, hb2, b4, hb4, h24_ne⟩ := hdiff24
            exact hbuild b0 b1 hb0 (mem_erase.mp hb1).2 hb01 b2 b3 b4
              (mem_erase.mp (mem_erase.mp (mem_erase.mp hb2).2).2).2
              (mem_inter.mpr ⟨(mem_erase.mp (mem_erase.mp hb3_S3).2).2, (mem_erase.mp (mem_erase.mp hb3_S4).2).2⟩)
              (mem_erase.mp (mem_erase.mp (mem_erase.mp hb4).2).2).2
              (mem_erase.mp (mem_erase.mp (mem_erase.mp hb2).2).2).1 (mem_erase.mp (mem_erase.mp hb2).2).1
              (mem_erase.mp (mem_erase.mp hb3_S3).2).1 (mem_erase.mp hb3_S3).1
              (mem_erase.mp (mem_erase.mp (mem_erase.mp hb4).2).2).1 (mem_erase.mp (mem_erase.mp hb4).2).1
              (mem_erase.mp hb2).1 h24_ne (mem_erase.mp hb4).1.symm
          · push Not at hdiff24
            obtain ⟨b2, hb2⟩ := card_pos.mp (by rw [card_erase_of_mem hb3_S3]; omega : 0 < (S3'.erase b3).card)
            obtain ⟨b4_0, hb4_0⟩ := card_pos.mp (by rw [card_erase_of_mem hb3_S4]; omega : 0 < (S4'.erase b3).card)
            have h24_eq : b2 = b4_0 := hdiff24 b2 hb2 b4_0 hb4_0
            have hS3'_eq : S3' = {b2, b3} := eq_of_subset_of_card_le (by
              intro t ht; by_cases ht3 : t = b3; exact mem_insert_of_mem (mem_singleton.mpr ht3)
              exact mem_insert.mpr (Or.inl ((hdiff24 t (mem_erase.mpr ⟨ht3, ht⟩) b4_0 hb4_0).trans h24_eq.symm)))
              (by rw [card_pair (mem_erase.mp hb2).1]; exact hS3'_ge2)
            have hS4'_eq : S4' = {b2, b3} := eq_of_subset_of_card_le (by
              intro t ht; by_cases ht3 : t = b3; exact mem_insert_of_mem (mem_singleton.mpr ht3)
              exact mem_insert.mpr (Or.inl (hdiff24 b2 hb2 t (mem_erase.mpr ⟨ht3, ht⟩)).symm))
              (by rw [card_pair (mem_erase.mp hb2).1]; exact hS4'_ge2)
            have hS3'_2 : S3'.card = 2 := by rw [hS3'_eq, card_pair (mem_erase.mp hb2).1]
            have hS4'_2 : S4'.card = 2 := by rw [hS4'_eq, card_pair (mem_erase.mp hb2).1]
            have hb0_3 : b0 ∈ H.neighborFinset p3 ∩ B := by
              by_contra hno
              have h1' : (H.neighborFinset p3 ∩ B).erase b0 = H.neighborFinset p3 ∩ B := erase_eq_of_notMem hno
              have h2' : 3 ≤ S3'.card := by
                dsimp only [S3']; rw [h1']; by_cases hm : b1 ∈ H.neighborFinset p3 ∩ B; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
              omega
            have hb1_3 : b1 ∈ H.neighborFinset p3 ∩ B := by
              by_contra hno
              have h1' : ((H.neighborFinset p3 ∩ B).erase b0).erase b1 = (H.neighborFinset p3 ∩ B).erase b0 :=
                erase_eq_of_notMem fun h => hno (erase_subset _ _ h)
              have h2' : 3 ≤ S3'.card := by dsimp only [S3']; rw [h1', card_erase_of_mem hb0_3]; omega
              omega
            have hb0_4 : b0 ∈ H.neighborFinset p4 ∩ B := by
              by_contra hno
              have h1' : (H.neighborFinset p4 ∩ B).erase b0 = H.neighborFinset p4 ∩ B := erase_eq_of_notMem hno
              have h2' : 3 ≤ S4'.card := by
                dsimp only [S4']; rw [h1']; by_cases hm : b1 ∈ H.neighborFinset p4 ∩ B; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
              omega
            have hb1_4 : b1 ∈ H.neighborFinset p4 ∩ B := by
              by_contra hno
              have h1' : ((H.neighborFinset p4 ∩ B).erase b0).erase b1 = (H.neighborFinset p4 ∩ B).erase b0 :=
                erase_eq_of_notMem fun h => hno (erase_subset _ _ h)
              have h2' : 3 ≤ S4'.card := by dsimp only [S4']; rw [h1', card_erase_of_mem hb0_4]; omega
              omega
            obtain ⟨bx, hbx⟩ := card_pos.mp (by
              have hsub : {b2, b3} ⊆ B' := hS3'_eq ▸ fun t ht => mem_erase.mpr ⟨(mem_erase.mp ht).1,
                mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp ht).2).1, (mem_inter.mp (mem_erase.mp (mem_erase.mp ht).2).2).2⟩⟩
              rw [card_sdiff_of_subset hsub, card_pair (mem_erase.mp hb2).1, hB'3]; omega : 0 < (B' \ {b2, b3}).card)
            have hbxB' := (mem_sdiff.mp hbx).1; have hbxB := erase_subset _ _ (erase_subset _ _ hbxB')
            have hbx0 : bx ≠ b0 := (mem_erase.mp (erase_subset _ _ hbxB')).1; have hbx1 : bx ≠ b1 := (mem_erase.mp hbxB').1
            have hbx_n3 : bx ∉ H.neighborFinset p3 ∩ B := fun h =>
              (mem_sdiff.mp hbx).2 (hS3'_eq ▸ mem_erase.mpr ⟨hbx1, mem_erase.mpr ⟨hbx0, h⟩⟩)
            have hbx_n4 : bx ∉ H.neighborFinset p4 ∩ B := fun h =>
              (mem_sdiff.mp hbx).2 (hS4'_eq ▸ mem_erase.mpr ⟨hbx1, mem_erase.mpr ⟨hbx0, h⟩⟩)
            have hbx_hit : H.Adj bx p1 ∨ H.Adj bx p2 := by
              obtain ⟨t, ht⟩ := hB_hit bx hbxB; have htA := (mem_inter.mp ht).2; have hbt := (H.mem_neighborFinset bx t).mp (mem_inter.mp ht).1
              rw [hAp] at htA; rcases mem_insert.mp htA with ht1 | h'; exact Or.inl (ht1 ▸ hbt)
              rcases mem_insert.mp h' with ht2 | h''; exact Or.inr (ht2 ▸ hbt)
              rcases mem_insert.mp h'' with ht3 | h'''
              · exact absurd (mem_inter.mpr ⟨(H.mem_neighborFinset p3 bx).mpr (ht3 ▸ hbt).symm, hbxB⟩) hbx_n3
              · exact absurd (mem_inter.mpr ⟨(H.mem_neighborFinset p4 bx).mpr ((mem_singleton.mp h''') ▸ hbt).symm, hbxB⟩) hbx_n4
            have hb2_3 := (mem_erase.mp (mem_erase.mp (mem_erase.mp hb2).2).2).2
            have hb2_0 := (mem_erase.mp (mem_erase.mp (mem_erase.mp hb2).2).2).1
            have hb2_1 := (mem_erase.mp (mem_erase.mp hb2).2).1
            have hb23 := (mem_erase.mp hb2).1.symm
            have hb3_3 := (mem_erase.mp (mem_erase.mp hb3_S3).2).2
            have hb3_4 := (mem_erase.mp (mem_erase.mp hb3_S4).2).2
            have hb3_0 := (mem_erase.mp (mem_erase.mp hb3_S3).2).1; have hb3_1 := (mem_erase.mp hb3_S3).1
            rcases hbx_hit with hx1 | hx2
            · -- Replace b0 with bx: b0 ∈ N(p3) ∩ N(p4) is now free, while b2 ∈ N(p3), b3 ∈ N(p3) ∩ N(p4), b0 ≠ b2, b0 ≠ b3!
              -- So [p1, p2, b1, b0, p3, b3, p4, b2] or [p1, p2, b1, b2, p3, b3, p4, b0] works!!
              exact hbuild bx b1 (mem_inter.mpr ⟨(H.mem_neighborFinset p1 bx).mpr hx1.symm, hbxB⟩)
                (mem_erase.mp hb1).2 hbx1 b2 b3 b0 hb2_3 (mem_inter.mpr ⟨hb3_3, hb3_4⟩) hb0_4
                (fun h => (mem_sdiff.mp hbx).2 (h.symm ▸ mem_insert_self _ _)) hb2_1
                (fun h => (mem_sdiff.mp hbx).2 (h.symm ▸ mem_insert_of_mem (mem_singleton_self _))) hb3_1
                hbx0.symm hb01 hb23.symm hb2_0 hb3_0
            · exact hbuild b0 bx hb0 (mem_inter.mpr ⟨(H.mem_neighborFinset p2 bx).mpr hx2.symm, hbxB⟩) hbx0.symm
                b2 b3 b1 hb2_3 (mem_inter.mpr ⟨hb3_3, hb3_4⟩) hb1_4
                hb2_0 (fun h => (mem_sdiff.mp hbx).2 (h.symm ▸ mem_insert_self _ _))
                hb3_0 (fun h => (mem_sdiff.mp hbx).2 (h.symm ▸ mem_insert_of_mem (mem_singleton_self _)))
                hb01.symm hbx1.symm hb23.symm hb2_1 hb3_1
        -- Finally dispatch all 4-vertex configurations in A:
        by_cases h12 : H.Adj a1 a2
        · by_cases h34 : H.Adj a3 a4
          · exact h2K2 a1 a2 a3 a4 ha1 ha2 ha3 ha4 ha12 ha13 ha14 ha23 ha24 ha34 hA_eq h12 h34
          · exact hK2I2 a1 a2 a3 a4 ha1 ha2 ha3 ha4 ha12 ha13 ha14 ha23 ha24 ha34 hA_eq h12
              (fun h => hnoP3 a2 a1 a3 ha2 ha1 ha3 ha12.symm ha23 ha13 ⟨h12.symm, h⟩)
              (fun h => hnoP3 a2 a1 a4 ha2 ha1 ha4 ha12.symm ha24 ha14 ⟨h12.symm, h⟩)
              (fun h => hnoP3 a1 a2 a3 ha1 ha2 ha3 ha12 ha13 ha23 ⟨h12, h⟩)
              (fun h => hnoP3 a1 a2 a4 ha1 ha2 ha4 ha12 ha14 ha24 ⟨h12, h⟩) h34
        · by_cases h13 : H.Adj a1 a3
          · by_cases h24 : H.Adj a2 a4
            · exact h2K2 a1 a3 a2 a4 ha1 ha3 ha2 ha4 ha13 ha12 ha14 ha23.symm ha34 ha24
                (by rw [hA_eq]; ext t; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]) h13 h24
            · exact hK2I2 a1 a3 a2 a4 ha1 ha3 ha2 ha4 ha13 ha12 ha14 ha23.symm ha34 ha24
                (by rw [hA_eq]; ext t; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]) h13
                (fun h => hnoP3 a3 a1 a2 ha3 ha1 ha2 ha13.symm ha23.symm ha12 ⟨h13.symm, h⟩)
                (fun h => hnoP3 a3 a1 a4 ha3 ha1 ha4 ha13.symm ha34 ha14 ⟨h13.symm, h⟩)
                (fun h => hnoP3 a1 a3 a2 ha1 ha3 ha2 ha13 ha12 ha23.symm ⟨h13, h⟩)
                (fun h => hnoP3 a1 a3 a4 ha1 ha3 ha4 ha13 ha14 ha34 ⟨h13, h⟩) h24
          · by_cases h14 : H.Adj a1 a4
            · by_cases h23 : H.Adj a2 a3
              · exact h2K2 a1 a4 a2 a3 ha1 ha4 ha2 ha3 ha14 ha12 ha13 ha24.symm ha34.symm ha23
                  (by rw [hA_eq]; ext t; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]) h14 h23
              · exact hK2I2 a1 a4 a2 a3 ha1 ha4 ha2 ha3 ha14 ha12 ha13 ha24.symm ha34.symm ha23
                  (by rw [hA_eq]; ext t; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]) h14
                  (fun h => hnoP3 a4 a1 a2 ha4 ha1 ha2 ha14.symm ha24.symm ha12 ⟨h14.symm, h⟩)
                  (fun h => hnoP3 a4 a1 a3 ha4 ha1 ha3 ha14.symm ha34.symm ha13 ⟨h14.symm, h⟩)
                  (fun h => hnoP3 a1 a4 a2 ha1 ha4 ha2 ha14 ha12 ha24.symm ⟨h14, h⟩)
                  (fun h => hnoP3 a1 a4 a3 ha1 ha4 ha3 ha14 ha13 ha34.symm ⟨h14, h⟩) h23
            · by_cases h23 : H.Adj a2 a3
              · exact hK2I2 a2 a3 a1 a4 ha2 ha3 ha1 ha4 ha23 ha12.symm ha24 ha13.symm ha34 ha14
                  (by rw [hA_eq]; ext t; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]) h23
                  (fun h => h12 h.symm) (fun h => hnoP3 a3 a2 a4 ha3 ha2 ha4 ha23.symm ha34 ha24 ⟨h23.symm, h⟩)
                  (fun h => h13 h.symm) (fun h => hnoP3 a2 a3 a4 ha2 ha3 ha4 ha23 ha24 ha34 ⟨h23, h⟩) h14
              · by_cases h24 : H.Adj a2 a4
                · exact hK2I2 a2 a4 a1 a3 ha2 ha4 ha1 ha3 ha24 ha12.symm ha23 ha14.symm ha34.symm ha13
                    (by rw [hA_eq]; ext t; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]) h24
                    (fun h => h12 h.symm) (fun h => hnoP3 a4 a2 a3 ha4 ha2 ha3 ha24.symm ha34.symm ha23 ⟨h24.symm, h⟩)
                    (fun h => h14 h.symm) (fun h => hnoP3 a2 a4 a3 ha2 ha4 ha3 ha24 ha23 ha34.symm ⟨h24, h⟩) h13
                · by_cases h34 : H.Adj a3 a4
                  · exact hK2I2 a3 a4 a1 a2 ha3 ha4 ha1 ha2 ha34 ha13.symm ha23.symm ha14.symm ha24.symm ha12
                      (by rw [hA_eq]; ext t; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]) h34
                      (fun h => h13 h.symm) (fun h => h23 h.symm) (fun h => h14 h.symm) (fun h => h24 h.symm) h12
                  · -- I4: all 4 in A are pairwise non-adj, degB = 4 for all 4, B.card = 5!
                    have hdegB4 : ∀ a ∈ A, (H.neighborFinset a ∩ B).card = 4 := fun a ha => by
                      have := hA_degB a ha
                      have h2 : H.neighborFinset a ∩ A = ∅ := eq_empty_iff_forall_notMem.mpr fun t ht => by
                        have hadj := (H.mem_neighborFinset a t).mp (mem_inter.mp ht).1; have h2t := (mem_inter.mp ht).2
                        rw [hA_eq] at ha h2t; simp only [mem_insert, mem_singleton] at ha h2t
                        rcases ha with rfl | rfl | rfl | rfl <;> rcases h2t with rfl | rfl | rfl | rfl <;>
                          first | exact H.irrefl hadj | exact h12 hadj | exact h13 hadj | exact h14 hadj |
                            exact h12 hadj.symm | exact h23 hadj | exact h24 hadj | exact h13 hadj.symm |
                            exact h23 hadj.symm | exact h34 hadj | exact h14 hadj.symm | exact h24 hadj.symm | exact h34 hadj.symm
                      rw [h2, card_empty] at this; omega
                    have hpair_ge3 : ∀ x ∈ A, ∀ y ∈ A, 3 ≤ ((H.neighborFinset x ∩ B) ∩ (H.neighborFinset y ∩ B)).card := fun x hx y hy => by
                      by_contra hlt
                      have h1 := card_union_add_card_inter (H.neighborFinset x ∩ B) (H.neighborFinset y ∩ B)
                      have h2 := card_le_card (union_subset inter_subset_right inter_subset_right :
                        (H.neighborFinset x ∩ B) ∪ (H.neighborFinset y ∩ B) ⊆ B)
                      have := hdegB4 x hx; have := hdegB4 y hy; omega
                    obtain ⟨b0, hb0⟩ := card_pos.mp (by rw [hdegB4 a1 ha1]; omega : 0 < (H.neighborFinset a1 ∩ B).card)
                    have hb0B := (mem_inter.mp hb0).2
                    obtain ⟨b1, hb1⟩ := card_pos.mp (by
                      have h1' := hpair_ge3 a1 ha1 a2 ha2
                      by_cases hm : b0 ∈ (H.neighborFinset a1 ∩ B) ∩ (H.neighborFinset a2 ∩ B)
                      · rw [card_erase_of_mem hm]; omega
                      · rw [erase_eq_of_notMem hm]; omega :
                      0 < (((H.neighborFinset a1 ∩ B) ∩ (H.neighborFinset a2 ∩ B)).erase b0).card)
                    have hb01 : b0 ≠ b1 := (mem_erase.mp hb1).1.symm
                    have hb1_1 := (mem_inter.mp (mem_erase.mp hb1).2).1; have hb1_2 := (mem_inter.mp (mem_erase.mp hb1).2).2
                    have hb1B := (mem_inter.mp hb1_1).2
                    let S23 := (((H.neighborFinset a2 ∩ B) ∩ (H.neighborFinset a3 ∩ B)).erase b0).erase b1
                    have hS23_ge1 : 1 ≤ S23.card := by
                      have h1' := hpair_ge3 a2 ha2 a3 ha3
                      have h2' : 2 ≤ (((H.neighborFinset a2 ∩ B) ∩ (H.neighborFinset a3 ∩ B)).erase b0).card := by
                        by_cases hm : b0 ∈ (H.neighborFinset a2 ∩ B) ∩ (H.neighborFinset a3 ∩ B); rw [card_erase_of_mem hm]; omega
                        rw [erase_eq_of_notMem hm]; omega
                      dsimp only [S23]; by_cases hm : b1 ∈ ((H.neighborFinset a2 ∩ B) ∩ (H.neighborFinset a3 ∩ B)).erase b0
                      · rw [card_erase_of_mem hm]; omega
                      · rw [erase_eq_of_notMem hm]; omega
                    obtain ⟨b2, hb2⟩ := card_pos.mp hS23_ge1
                    have hb02 : b0 ≠ b2 := (mem_erase.mp (mem_erase.mp hb2).2).1.symm; have hb12 : b1 ≠ b2 := (mem_erase.mp hb2).1.symm
                    have hb2_2 := (mem_inter.mp (mem_erase.mp (mem_erase.mp hb2).2).2).1
                    have hb2_3 := (mem_inter.mp (mem_erase.mp (mem_erase.mp hb2).2).2).2
                    have hb2B := (mem_inter.mp hb2_2).2
                    let B2 := ((B.erase b0).erase b1).erase b2
                    have hB2_card : B2.card = 2 := by
                      rw [card_erase_of_mem (mem_erase.mpr ⟨hb12.symm, mem_erase.mpr ⟨hb02.symm, hb2B⟩⟩),
                        card_erase_of_mem (mem_erase.mpr ⟨hb01.symm, hb1B⟩), card_erase_of_mem hb0B, hB5]
                    obtain ⟨b3, hb3, b4, hb4, hb34⟩ := one_lt_card.mp (by omega : 1 < B2.card)
                    have hb3B := erase_subset _ _ (erase_subset _ _ (erase_subset _ _ hb3))
                    have hb4B := erase_subset _ _ (erase_subset _ _ (erase_subset _ _ hb4))
                    have hb03 : b0 ≠ b3 := (mem_erase.mp (erase_subset _ _ (erase_subset _ _ hb3))).1.symm
                    have hb13 : b1 ≠ b3 := (mem_erase.mp (erase_subset _ _ hb3)).1.symm
                    have hb23 : b2 ≠ b3 := (mem_erase.mp hb3).1.symm
                    have hb04 : b0 ≠ b4 := (mem_erase.mp (erase_subset _ _ (erase_subset _ _ hb4))).1.symm
                    have hb14 : b1 ≠ b4 := (mem_erase.mp (erase_subset _ _ hb4)).1.symm
                    have hb24 : b2 ≠ b4 := (mem_erase.mp hb4).1.symm
                    have hB_5 : B = {b0, b1, b2, b3, b4} := (eq_of_subset_of_card_le
                      (insert_subset hb0B (insert_subset hb1B (insert_subset hb2B (insert_subset hb3B (singleton_subset_iff.mpr hb4B)))))
                      (by rw [card_insert_of_notMem (by simp [hb01, hb02, hb03, hb04]), card_insert_of_notMem (by simp [hb12, hb13, hb14]), card_insert_of_notMem (by simp [hb23, hb24]), card_pair hb34, hB5])).symm
                    have hne_a : ∀ b ∈ B, b ≠ a1 ∧ b ≠ a2 ∧ b ≠ a3 ∧ b ≠ a4 := fun b hb =>
                      ⟨fun h => (mem_sdiff.mp hb).2 (h ▸ ha1), fun h => (mem_sdiff.mp hb).2 (h ▸ ha2),
                        fun h => (mem_sdiff.mp hb).2 (h ▸ ha3), fun h => (mem_sdiff.mp hb).2 (h ▸ ha4)⟩
                    have hB2_hit : ∀ a ∈ A, H.Adj a b3 ∨ H.Adj a b4 := fun a ha => by
                      by_contra hno; push Not at hno
                      have hsub : H.neighborFinset a ∩ B ⊆ {b0, b1, b2} := fun t ht => by
                        have htB : t ∈ ({b0, b1, b2, b3, b4} : Finset W) := hB_5 ▸ (mem_inter.mp ht).2
                        rcases mem_insert.mp htB with rfl | h'; exact mem_insert_self _ _
                        rcases mem_insert.mp h' with rfl | h''; exact mem_insert_of_mem (mem_insert_self _ _)
                        rcases mem_insert.mp h'' with rfl | h'''; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
                        rcases mem_insert.mp h''' with ht3 | h4; exact absurd (ht3 ▸ (H.mem_neighborFinset a t).mp (mem_inter.mp ht).1) hno.1
                        exact absurd ((mem_singleton.mp h4) ▸ (H.mem_neighborFinset a t).mp (mem_inter.mp ht).1) hno.2
                      have h1' := card_le_card hsub; rw [card_insert_of_notMem (by simp [hb01, hb02]), card_pair hb12, hdegB4 a ha] at h1'; omega
                    have hbuild_base : ∀ x3 x4, x3 ∈ ({b3, b4} : Finset W) → x4 ∈ ({b3, b4} : Finset W) → x3 ≠ x4 →
                        H.Adj a3 x3 → H.Adj a4 x3 → H.Adj a4 x4 → Nonempty (CycleVec H 9) := by
                      intro x3 x4 hx3 hx4 hx34 ha3x3 ha4x3 ha4x4
                      have hx3B : x3 ∈ B := hB_5 ▸ by rcases mem_insert.mp hx3 with rfl | h'; simp; rw [mem_singleton.mp h']; simp
                      have hx4B : x4 ∈ B := hB_5 ▸ by rcases mem_insert.mp hx4 with rfl | h'; simp; rw [mem_singleton.mp h']; simp
                      have hx3_0 : x3 ≠ b0 := by rcases mem_insert.mp hx3 with rfl | h'; exact hb03.symm; rw [mem_singleton.mp h']; exact hb04.symm
                      have hx3_1 : x3 ≠ b1 := by rcases mem_insert.mp hx3 with rfl | h'; exact hb13.symm; rw [mem_singleton.mp h']; exact hb14.symm
                      have hx3_2 : x3 ≠ b2 := by rcases mem_insert.mp hx3 with rfl | h'; exact hb23.symm; rw [mem_singleton.mp h']; exact hb24.symm
                      have hx4_0 : x4 ≠ b0 := by rcases mem_insert.mp hx4 with rfl | h'; exact hb03.symm; rw [mem_singleton.mp h']; exact hb04.symm
                      have hx4_1 : x4 ≠ b1 := by rcases mem_insert.mp hx4 with rfl | h'; exact hb13.symm; rw [mem_singleton.mp h']; exact hb14.symm
                      have hx4_2 : x4 ≠ b2 := by rcases mem_insert.mp hx4 with rfl | h'; exact hb23.symm; rw [mem_singleton.mp h']; exact hb24.symm
                      refine hcyc_pref [a1, b1, a2, b2, a3, x3, a4, x4] (by simp) (by simp)
                        (by simp [(hne_a b1 hb1B).1, (hne_a b1 hb1B).2.1, (hne_a b2 hb2B).1, (hne_a b2 hb2B).2.1, (hne_a b1 hb1B).1.symm, ha12, (hne_a b2 hb2B).1.symm, ha13, (hne_a x3 hx3B).1.symm, ha14, (hne_a x4 hx4B).1.symm,
                          (hne_a b1 hb1B).2.1.symm, hb12, (hne_a b1 hb1B).2.2.1.symm, hx3_1.symm, (hne_a b1 hb1B).2.2.2, hx4_1.symm,
                          (hne_a b2 hb2B).2.1.symm, ha23, (hne_a x3 hx3B).2.1.symm, ha24, (hne_a x4 hx4B).2.1.symm,
                          (hne_a b2 hb2B).2.2.1.symm, hx3_2.symm, (hne_a b2 hb2B).2.2.2, hx4_2.symm,
                          (hne_a x3 hx3B).2.2.1.symm, ha34, (hne_a x4 hx4B).2.2.1.symm, (hne_a x3 hx3B).2.2.2, hx34, (hne_a x4 hx4B).2.2.2.symm, (hne_a b1 hb1B).2.2.1, (hne_a b2 hb2B).2.2.1])
                        (fun i hi => by
                          have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by simp at hi; omega
                          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                          · exact (H.mem_neighborFinset a1 b1).mp (mem_inter.mp hb1_1).1
                          · exact ((H.mem_neighborFinset a2 b1).mp (mem_inter.mp hb1_2).1).symm
                          · exact (H.mem_neighborFinset a2 b2).mp (mem_inter.mp hb2_2).1
                          · exact ((H.mem_neighborFinset a3 b2).mp (mem_inter.mp hb2_3).1).symm
                          · exact ha3x3
                          · exact ha4x3.symm
                          · exact ha4x4)
                        b0 hb0B (by simp [(hne_a b0 hb0B).1, hb01, (hne_a b0 hb0B).2.1, hb02, (hne_a b0 hb0B).2.2.1, hx3_0.symm, (hne_a b0 hb0B).2.2.2, hx4_0.symm])
                        (fun _ => ((H.mem_neighborFinset a1 b0).mp (mem_inter.mp hb0).1).symm)
                        (fun _ => hx4B) ∅ (empty_subset _) (fun _ h => absurd h (notMem_empty _)) (by simp)
                    have h_x4_miss : ∀ x3 x4, x3 ∈ ({b3, b4} : Finset W) → x4 ∈ ({b3, b4} : Finset W) → x3 ≠ x4 →
                        H.Adj a3 x3 → H.Adj a4 x3 → ¬ H.Adj a4 x4 → Nonempty (CycleVec H 9) := by
                      intro x3 x4 hx3 hx4 hx34 ha3x3 ha4x3 hna4x4
                      have hx3B : x3 ∈ B := hB_5 ▸ by rcases mem_insert.mp hx3 with rfl | h'; simp; rw [mem_singleton.mp h']; simp
                      have hx4B : x4 ∈ B := hB_5 ▸ by rcases mem_insert.mp hx4 with rfl | h'; simp; rw [mem_singleton.mp h']; simp
                      have hx3_0 : x3 ≠ b0 := by rcases mem_insert.mp hx3 with rfl | h'; exact hb03.symm; rw [mem_singleton.mp h']; exact hb04.symm
                      have hx3_1 : x3 ≠ b1 := by rcases mem_insert.mp hx3 with rfl | h'; exact hb13.symm; rw [mem_singleton.mp h']; exact hb14.symm
                      have hx3_2 : x3 ≠ b2 := by rcases mem_insert.mp hx3 with rfl | h'; exact hb23.symm; rw [mem_singleton.mp h']; exact hb24.symm
                      have hx4_0 : x4 ≠ b0 := by rcases mem_insert.mp hx4 with rfl | h'; exact hb03.symm; rw [mem_singleton.mp h']; exact hb04.symm
                      have hx4_1 : x4 ≠ b1 := by rcases mem_insert.mp hx4 with rfl | h'; exact hb13.symm; rw [mem_singleton.mp h']; exact hb14.symm
                      have hx4_2 : x4 ≠ b2 := by rcases mem_insert.mp hx4 with rfl | h'; exact hb23.symm; rw [mem_singleton.mp h']; exact hb24.symm
                      have ha4_0 : H.Adj a4 b0 := by
                        have hsub : H.neighborFinset a4 ∩ B ⊆ {b0, b1, b2, x3} := fun t ht => by
                          have htB : t ∈ ({b0, b1, b2, b3, b4} : Finset W) := hB_5 ▸ (mem_inter.mp ht).2
                          rcases mem_insert.mp htB with rfl | h'; exact mem_insert_self _ _
                          rcases mem_insert.mp h' with rfl | h''; exact mem_insert_of_mem (mem_insert_self _ _)
                          rcases mem_insert.mp h'' with rfl | h'''; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
                          rcases mem_insert.mp h''' with ht3 | h4
                          · rcases mem_insert.mp hx3 with h3' | h3''
                            · rw [ht3, ← h3']; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
                            · have hx4_eq : x4 = b3 := by rcases mem_insert.mp hx4 with h | h; exact h; exfalso; exact hx34 (mem_singleton.mp h3'' ▸ (mem_singleton.mp h).symm)
                              exact absurd (hx4_eq ▸ ht3 ▸ (H.mem_neighborFinset a4 t).mp (mem_inter.mp ht).1) hna4x4
                          · rw [mem_singleton.mp h4] at ht ⊢
                            rcases mem_insert.mp hx3 with h3' | h3''
                            · have hx4_eq : x4 = b4 := by rcases mem_insert.mp hx4 with h | h; exact absurd (h3'.trans h.symm) hx34; exact mem_singleton.mp h
                              exact absurd (hx4_eq ▸ (H.mem_neighborFinset a4 b4).mp (mem_inter.mp ht).1) hna4x4
                            · rw [← mem_singleton.mp h3'']; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
                        have heq := eq_of_subset_of_card_le hsub (by
                          rw [card_insert_of_notMem (by simp [hb01, hb02, hx3_0.symm]), card_insert_of_notMem (by simp [hb12, hx3_1.symm]), card_pair hx3_2.symm, hdegB4 a4 ha4])
                        exact (H.mem_neighborFinset a4 b0).mp (mem_inter.mp (heq ▸ mem_insert_self _ _)).1
                      obtain ⟨ai, hai⟩ := hB_hit x4 hx4B
                      have haiA := (mem_inter.mp hai).2; have hx4ai := (H.mem_neighborFinset x4 ai).mp (mem_inter.mp hai).1
                      rw [hA_eq] at haiA; rcases mem_insert.mp haiA with hai1 | h'
                      · rw [hai1] at hx4ai; exact hcyc_pref [a1, b1, a2, b2, a3, x3, a4, b0] (by simp) (by simp)
                          (by simp [(hne_a b1 hb1B).1, (hne_a b1 hb1B).2.1, (hne_a b2 hb2B).1, (hne_a b2 hb2B).2.1, (hne_a b1 hb1B).1.symm, ha12, (hne_a b2 hb2B).1.symm, ha13, (hne_a x3 hx3B).1.symm, ha14, (hne_a b0 hb0B).1.symm,
                            (hne_a b1 hb1B).2.1, hb12, (hne_a b1 hb1B).2.2.1, hx3_1.symm, (hne_a b1 hb1B).2.2.2, hb01.symm,
                            (hne_a b2 hb2B).2.1, (hne_a b2 hb2B).2.1.symm, ha23, (hne_a x3 hx3B).2.1.symm, ha24, (hne_a b0 hb0B).2.1.symm,
                            (hne_a b2 hb2B).2.2.1, hx3_2.symm, (hne_a b2 hb2B).2.2.2, hb02.symm,
                            (hne_a x3 hx3B).2.2.1.symm, ha34, (hne_a b0 hb0B).2.2.1.symm, (hne_a x3 hx3B).2.2.2, hx3_0, (hne_a b0 hb0B).2.2.2.symm])
                          (fun i hi => by
                            have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by simp at hi; omega
                            rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                            · exact (H.mem_neighborFinset a1 b1).mp (mem_inter.mp hb1_1).1
                            · exact ((H.mem_neighborFinset a2 b1).mp (mem_inter.mp hb1_2).1).symm
                            · exact (H.mem_neighborFinset a2 b2).mp (mem_inter.mp hb2_2).1
                            · exact ((H.mem_neighborFinset a3 b2).mp (mem_inter.mp hb2_3).1).symm
                            · exact ha3x3
                            · exact ha4x3.symm
                            · exact ha4_0)
                          x4 hx4B (by simp [(hne_a x4 hx4B).1, hx4_1, hx4_1.symm, (hne_a x4 hx4B).2.1, hx4_2, hx4_2.symm, (hne_a x4 hx4B).2.2.1, hx34, hx34.symm, (hne_a x4 hx4B).2.2.2, hx4_0, hx4_0.symm])
                          (fun _ => hx4ai) (fun _ => hb0B) ∅ (empty_subset _) (fun _ h => absurd h (notMem_empty _)) (by simp)
                      · rcases mem_insert.mp h' with hai2 | h''
                        · rw [hai2] at hx4ai; exact hcyc_pref [a2, b2, a3, x3, a4, b0, a1, b1] (by simp) (by simp)
                            (by simp [(hne_a b2 hb2B).2.1, (hne_a b2 hb2B).2.1.symm, (hne_a b2 hb2B).2.2.1, (hne_a x3 hx3B).2.1, (hne_a b0 hb0B).2.1, (hne_a b1 hb1B).2.1, ha23, (hne_a x3 hx3B).2.1.symm, ha24, (hne_a b0 hb0B).2.1.symm, ha12.symm, (hne_a b1 hb1B).2.1.symm,
                              (hne_a b2 hb2B).2.2.1, hx3_2.symm, (hne_a b2 hb2B).2.2.2, hb02.symm, (hne_a b2 hb2B).1, hb12.symm,
                              (hne_a x3 hx3B).2.2.1.symm, ha34, (hne_a b0 hb0B).2.2.1.symm, ha13.symm, (hne_a b1 hb1B).2.2.1.symm,
                              (hne_a x3 hx3B).2.2.2, hx3_0, (hne_a x3 hx3B).1, hx3_1,
                              (hne_a b0 hb0B).2.2.2.symm, ha14.symm, (hne_a b1 hb1B).2.2.2.symm,
                              (hne_a b0 hb0B).1, hb01, (hne_a b1 hb1B).1.symm])
                            (fun i hi => by
                              have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by simp at hi; omega
                              rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                              · exact (H.mem_neighborFinset a2 b2).mp (mem_inter.mp hb2_2).1
                              · exact ((H.mem_neighborFinset a3 b2).mp (mem_inter.mp hb2_3).1).symm
                              · exact ha3x3
                              · exact ha4x3.symm
                              · exact ha4_0
                              · exact ((H.mem_neighborFinset a1 b0).mp (mem_inter.mp hb0).1).symm
                              · exact (H.mem_neighborFinset a1 b1).mp (mem_inter.mp hb1_1).1)
                            x4 hx4B (by simp [(hne_a x4 hx4B).2.1, hx4_2, hx4_2.symm, (hne_a x4 hx4B).2.2.1, hx34, hx34.symm, (hne_a x4 hx4B).2.2.2, hx4_0, hx4_0.symm, (hne_a x4 hx4B).1, hx4_1, hx4_1.symm])
                            (fun _ => hx4ai) (fun _ => hb1B) ∅ (empty_subset _) (fun _ h => absurd h (notMem_empty _)) (by simp)
                        · rcases mem_insert.mp h'' with hai3 | h'''
                          · rw [hai3] at hx4ai; exact hcyc_pref [a3, x3, a4, b0, a1, b1, a2, b2] (by simp) (by simp)
                              (by simp [(hne_a x3 hx3B).2.2.1, (hne_a b0 hb0B).2.2.1, (hne_a b1 hb1B).2.2.1, (hne_a b2 hb2B).2.2.1, (hne_a x3 hx3B).2.2.1.symm, ha34, (hne_a b0 hb0B).2.2.1.symm, ha13.symm, (hne_a b1 hb1B).2.2.1.symm, ha23.symm, (hne_a b2 hb2B).2.2.1.symm,
                                (hne_a x3 hx3B).2.2.2, hx3_0, (hne_a x3 hx3B).1, hx3_1, (hne_a x3 hx3B).2.1, hx3_2,
                                (hne_a b0 hb0B).2.2.2.symm, ha14.symm, (hne_a b1 hb1B).2.2.2.symm, ha24.symm, (hne_a b2 hb2B).2.2.2.symm,
                                (hne_a b0 hb0B).1, hb01, (hne_a b0 hb0B).2.1, hb02,
                                (hne_a b1 hb1B).1.symm, ha12, (hne_a b2 hb2B).1.symm, (hne_a b1 hb1B).2.1, (hne_a b1 hb1B).2.1.symm, hb12, (hne_a b2 hb2B).2.1.symm])
                              (fun i hi => by
                                have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by simp at hi; omega
                                rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                                · exact ha3x3
                                · exact ha4x3.symm
                                · exact ha4_0
                                · exact ((H.mem_neighborFinset a1 b0).mp (mem_inter.mp hb0).1).symm
                                · exact (H.mem_neighborFinset a1 b1).mp (mem_inter.mp hb1_1).1
                                · exact ((H.mem_neighborFinset a2 b1).mp (mem_inter.mp hb1_2).1).symm
                                · exact (H.mem_neighborFinset a2 b2).mp (mem_inter.mp hb2_2).1)
                              x4 hx4B (by simp [(hne_a x4 hx4B).2.2.1, hx34, hx34.symm, (hne_a x4 hx4B).2.2.2, hx4_0, hx4_0.symm, (hne_a x4 hx4B).1, hx4_1, hx4_1.symm, (hne_a x4 hx4B).2.1, hx4_2, hx4_2.symm])
                              (fun _ => hx4ai) (fun _ => hb2B) ∅ (empty_subset _) (fun _ h => absurd h (notMem_empty _)) (by simp)
                          · rw [mem_singleton.mp h'''] at hx4ai; exact absurd hx4ai.symm hna4x4
                    have h_disj34 : ∀ x3 x4, x3 ∈ ({b3, b4} : Finset W) → x4 ∈ ({b3, b4} : Finset W) → x3 ≠ x4 →
                        H.Adj a3 x3 → ¬ H.Adj a4 x3 → H.Adj a4 x4 → Nonempty (CycleVec H 9) := by
                      intro x3 x4 hx3 hx4 hx34 ha3x3 hna4x3 ha4x4
                      have hx3B : x3 ∈ B := hB_5 ▸ by rcases mem_insert.mp hx3 with rfl | h'; simp; rw [mem_singleton.mp h']; simp
                      have hx4B : x4 ∈ B := hB_5 ▸ by rcases mem_insert.mp hx4 with rfl | h'; simp; rw [mem_singleton.mp h']; simp
                      have hx3_0 : x3 ≠ b0 := by rcases mem_insert.mp hx3 with rfl | h'; exact hb03.symm; rw [mem_singleton.mp h']; exact hb04.symm
                      have hx3_1 : x3 ≠ b1 := by rcases mem_insert.mp hx3 with rfl | h'; exact hb13.symm; rw [mem_singleton.mp h']; exact hb14.symm
                      have hx3_2 : x3 ≠ b2 := by rcases mem_insert.mp hx3 with rfl | h'; exact hb23.symm; rw [mem_singleton.mp h']; exact hb24.symm
                      have hx4_0 : x4 ≠ b0 := by rcases mem_insert.mp hx4 with rfl | h'; exact hb03.symm; rw [mem_singleton.mp h']; exact hb04.symm
                      have hx4_1 : x4 ≠ b1 := by rcases mem_insert.mp hx4 with rfl | h'; exact hb13.symm; rw [mem_singleton.mp h']; exact hb14.symm
                      have hx4_2 : x4 ≠ b2 := by rcases mem_insert.mp hx4 with rfl | h'; exact hb23.symm; rw [mem_singleton.mp h']; exact hb24.symm
                      have ha4_0 : H.Adj a4 b0 := by
                        have hsub : H.neighborFinset a4 ∩ B ⊆ {b0, b1, b2, x4} := fun t ht => by
                          have htB : t ∈ ({b0, b1, b2, b3, b4} : Finset W) := hB_5 ▸ (mem_inter.mp ht).2
                          rcases mem_insert.mp htB with rfl | h'; exact mem_insert_self _ _
                          rcases mem_insert.mp h' with rfl | h''; exact mem_insert_of_mem (mem_insert_self _ _)
                          rcases mem_insert.mp h'' with rfl | h'''; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
                          rcases mem_insert.mp h''' with ht3 | h4
                          · rcases mem_insert.mp hx4 with h4' | h4''
                            · rw [ht3, ← h4']; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
                            · have hx3_eq : x3 = b3 := by rcases mem_insert.mp hx3 with h | h; exact h; exfalso; exact hx34 ((mem_singleton.mp h).trans (mem_singleton.mp h4'').symm)
                              exact absurd (hx3_eq ▸ ht3 ▸ (H.mem_neighborFinset a4 t).mp (mem_inter.mp ht).1) hna4x3
                          · rw [mem_singleton.mp h4] at ht ⊢
                            rcases mem_insert.mp hx4 with h4' | h4''
                            · have hx3_eq : x3 = b4 := by rcases mem_insert.mp hx3 with h | h; exact absurd (h4'.trans h.symm) hx34.symm; exact mem_singleton.mp h
                              exact absurd (hx3_eq ▸ (H.mem_neighborFinset a4 b4).mp (mem_inter.mp ht).1) hna4x3
                            · rw [← mem_singleton.mp h4'']; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
                        have heq := eq_of_subset_of_card_le hsub (by
                          rw [card_insert_of_notMem (by simp [hb01, hb02, hx4_0.symm]), card_insert_of_notMem (by simp [hb12, hx4_1.symm]), card_pair hx4_2.symm, hdegB4 a4 ha4])
                        exact (H.mem_neighborFinset a4 b0).mp (mem_inter.mp (heq ▸ mem_insert_self _ _)).1
                      exact hcyc_pref [a4, b0, a1, b1, a2, b2, a3, x3] (by simp) (by simp)
                        (by simp [(hne_a b0 hb0B).2.2.2, (hne_a b1 hb1B).2.2.2, (hne_a b2 hb2B).2.2.2, (hne_a x3 hx3B).2.2.2, (hne_a b0 hb0B).2.2.2.symm, ha14.symm, (hne_a b1 hb1B).2.2.2.symm, ha24.symm, (hne_a b2 hb2B).2.2.2.symm, ha34.symm, (hne_a x3 hx3B).2.2.2.symm,
                          (hne_a b0 hb0B).1, hb01, (hne_a b0 hb0B).2.1, hb02, (hne_a b0 hb0B).2.2.1, hx3_0.symm,
                          (hne_a b1 hb1B).1.symm, ha12, (hne_a b2 hb2B).1.symm, ha13, (hne_a x3 hx3B).1.symm,
                          (hne_a b1 hb1B).2.1.symm, hb12, (hne_a b1 hb1B).2.2.1.symm, hx3_1.symm,
                          (hne_a b2 hb2B).2.1.symm, ha23, (hne_a x3 hx3B).2.1.symm,
                          (hne_a b2 hb2B).2.2.1, (hne_a b2 hb2B).2.2.1.symm, hx3_2.symm, (hne_a x3 hx3B).2.2.1, (hne_a x3 hx3B).2.2.1.symm, (hne_a b1 hb1B).2.1, (hne_a b1 hb1B).2.2.1])
                        (fun i hi => by
                          have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by simp at hi; omega
                          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                          · exact ha4_0
                          · exact ((H.mem_neighborFinset a1 b0).mp (mem_inter.mp hb0).1).symm
                          · exact (H.mem_neighborFinset a1 b1).mp (mem_inter.mp hb1_1).1
                          · exact ((H.mem_neighborFinset a2 b1).mp (mem_inter.mp hb1_2).1).symm
                          · exact (H.mem_neighborFinset a2 b2).mp (mem_inter.mp hb2_2).1
                          · exact ((H.mem_neighborFinset a3 b2).mp (mem_inter.mp hb2_3).1).symm
                          · exact ha3x3)
                        x4 hx4B (by simp [(hne_a x4 hx4B).2.2.2, hx4_0, hx4_0.symm, (hne_a x4 hx4B).1, hx4_1, hx4_1.symm, (hne_a x4 hx4B).2.1, hx4_2, hx4_2.symm, (hne_a x4 hx4B).2.2.1, hx34, hx34.symm])
                        (fun _ => ha4x4.symm) (fun _ => hx3B) ∅ (empty_subset _) (fun _ h => absurd h (notMem_empty _)) (by simp)
                    by_cases h3_3 : H.Adj a3 b3
                    · by_cases h4_3 : H.Adj a4 b3
                      · by_cases h4_4 : H.Adj a4 b4
                        · exact hbuild_base b3 b4 (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _)) hb34 h3_3 h4_3 h4_4
                        · exact h_x4_miss b3 b4 (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _)) hb34 h3_3 h4_3 h4_4
                      · rcases hB2_hit a4 ha4 with h4_3' | h4_4
                        · exact absurd h4_3' h4_3
                        · exact h_disj34 b3 b4 (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _)) hb34 h3_3 h4_3 h4_4
                    · rcases hB2_hit a3 ha3 with h3_3' | h3_4
                      · exact absurd h3_3' h3_3
                      · by_cases h4_4 : H.Adj a4 b4
                        · by_cases h4_3 : H.Adj a4 b3
                          · exact hbuild_base b4 b3 (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_self _ _) hb34.symm h3_4 h4_4 h4_3
                          · exact h_x4_miss b4 b3 (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_self _ _) hb34.symm h3_4 h4_4 h4_3
                        · rcases hB2_hit a4 ha4 with h4_3 | h4_4'
                          · exact h_disj34 b4 b3 (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_self _ _) hb34.symm h3_4 h4_4 h4_3
                          · exact absurd h4_4' h4_4

lemma exists_hamCycle_9_of_deg4_le4 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard9 : Fintype.card W = 9)
    (hmin4 : ∀ v : W, 4 ≤ H.degree v)
    (hle4 : (Finset.univ.filter (fun v : W => H.degree v = 4)).card ≤ 4) :
    Nonempty (CycleVec H 9) := by
  classical
  have hbound : ∀ K : SimpleGraph W, [DecidableRel K.Adj] → K.edgeFinset.card ≤ 36 := fun K _ => by
    have hsum := K.sum_degrees_eq_twice_card_edges
    have hle : ∑ v : W, K.degree v ≤ 72 := by
      calc _ ≤ ∑ _v : W, 8 := sum_le_sum fun v _ => by
            have := K.degree_lt_card_verts v; rw [hcard9] at this; omega
        _ = 72 := by simp [hcard9]
    have h2 : 2 * K.edgeFinset.card = ∑ v : W, K.degree v := by convert hsum.symm
    omega
  suffices hgen : ∀ m : ℕ, ∀ (K : SimpleGraph W) [DecidableRel K.Adj],
      36 - K.edgeFinset.card ≤ m →
      (∀ v : W, 4 ≤ K.degree v) →
      (Finset.univ.filter (fun v : W => K.degree v = 4)).card ≤ 4 →
      Nonempty (CycleVec K 9) from hgen (36 - H.edgeFinset.card) H (le_refl _) hmin4 hle4
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro K _ hm hK4 hK_le4
    by_cases hclosed : ∀ u v : W, u ≠ v → ¬ K.Adj u v → K.degree u + K.degree v ≤ 8
    · exact exists_hamCycle_9_of_ore_closed K hcard9 hK4 hK_le4 hclosed
    · push Not at hclosed
      obtain ⟨u, v, huv, hnuv, hdeg_ge9⟩ := hclosed
      let K' : SimpleGraph W := {
        Adj := fun x y => K.Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)
        symm := ⟨fun {x y} h => by rcases h with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl h1.symm; exact Or.inr (Or.inr ⟨rfl, rfl⟩); exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        loopless := ⟨fun x h => by rcases h with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩; exact K.loopless.irrefl x h1; exact huv (h1.symm.trans h2); exact huv (h2.symm.trans h1)⟩
      }
      have hK'_deg : ∀ w : W, K.degree w ≤ K'.degree w := fun w => by
        rw [← K.card_neighborFinset_eq_degree, ← K'.card_neighborFinset_eq_degree]
        exact card_le_card fun t ht => (K'.mem_neighborFinset w t).mpr (Or.inl ((K.mem_neighborFinset w t).mp ht))
      have hK'4 : ∀ w : W, 4 ≤ K'.degree w := fun w => (hK4 w).trans (hK'_deg w)
      have hK'_le4 : (Finset.univ.filter (fun w : W => K'.degree w = 4)).card ≤ 4 :=
        (card_le_card fun w hw => mem_filter.mpr ⟨mem_univ w, by
          have := (mem_filter.mp hw).2; have := hK'_deg w; have := hK4 w; omega⟩).trans hK_le4
      have hK'_edge : K'.edgeFinset.card = K.edgeFinset.card + 1 := by
        have heq : K'.edgeFinset = insert s(u, v) K.edgeFinset := by
          ext e; induction e using Sym2.ind with
          | _ x y =>
            simp only [mem_insert, mem_edgeFinset, Sym2.eq_iff]
            exact ⟨fun h => by rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inr h; exact Or.inl (Or.inl ⟨rfl, rfl⟩); exact Or.inl (Or.inr ⟨rfl, rfl⟩),
              fun h => by rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | h; exact Or.inr (Or.inl ⟨rfl, rfl⟩); exact Or.inr (Or.inr ⟨rfl, rfl⟩); exact Or.inl h⟩
        rw [heq, card_insert_of_notMem (fun h => hnuv (K.mem_edgeFinset.mp h))]
      have hm' : 36 - K'.edgeFinset.card < m := by
        have := hbound K; have := hbound K'; omega
      obtain ⟨C⟩ := ih (36 - K'.edgeFinset.card) hm' K' (le_refl _) hK'4 hK'_le4
      by_cases hC_ok : ∀ i : Fin 9, K.Adj (C.f i) (C.f ⟨(i.1 + 1) % 9, Nat.mod_lt _ (by omega)⟩)
      · exact ⟨{ hm := C.hm, f := C.f, inj := C.inj, adj := hC_ok }⟩
      · push Not at hC_ok
        obtain ⟨i0, hi0⟩ := hC_ok
        let r : Fin 9 := ⟨(i0.1 + 1) % 9, Nat.mod_lt _ (by omega)⟩
        have hCr_prev : prevIdx r = i0 := by
          apply Fin.ext; dsimp [prevIdx, r]; have := i0.2; omega
        let R := C.rotate r
        have hP_adj : ∀ t : Fin 8, K.Adj (R.f ⟨t.1, by omega⟩) (R.f ⟨t.1 + 1, by omega⟩) := fun t => by
          have ht := t.2
          have hadj := R.adj ⟨t.1, by omega⟩
          have hstep : (⟨(t.1 + 1) % 9, Nat.mod_lt _ (by omega)⟩ : Fin 9) = ⟨t.1 + 1, by omega⟩ :=
            Fin.ext (Nat.mod_eq_of_lt (by omega))
          rw [hstep] at hadj
          rcases hadj with hK | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hK
          · exfalso
            have hC_uv : (C.f i0 = u ∧ C.f r = v) ∨ (C.f i0 = v ∧ C.f r = u) := by
              rcases C.adj i0 with hK0 | ⟨h1', h2'⟩ | ⟨h1', h2'⟩; exact absurd hK0 hi0; exact Or.inl ⟨h1', h2'⟩; exact Or.inr ⟨h1', h2'⟩
            have hR_t : (R.f ⟨t.1, by omega⟩) = C.f ⟨(r.1 + t.1) % 9, Nat.mod_lt _ (by omega)⟩ := rfl
            have he1 : (⟨(r.1 + t.1) % 9, Nat.mod_lt _ (by omega)⟩ : Fin 9) = i0 ∨
                (⟨(r.1 + t.1) % 9, Nat.mod_lt _ (by omega)⟩ : Fin 9) = r := by
              rcases hC_uv with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
              · left; exact C.inj (hR_t.symm.trans (h1.trans hc1.symm))
              · right; exact C.inj (hR_t.symm.trans (h1.trans hc2.symm))
            rcases he1 with he | he
            · have hval := congrArg Fin.val he; simp only [r, Nat.mod_add_mod] at hval; have := i0.2; have := t.2; omega
            · have hval := congrArg Fin.val he; simp only [r] at hval; have ht0 : t.1 = 0 := by have := r.2; have := t.2; omega
              have hR1 : R.f ⟨t.1 + 1, by omega⟩ = C.f ⟨(r.1 + t.1 + 1) % 9, Nat.mod_lt _ (by omega)⟩ := rfl
              have hR0 : C.f r = R.f ⟨t.1, by omega⟩ := by rw [hR_t, he]
              rcases hC_uv with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
              · have h1' := congrArg Fin.val (C.inj ((hR0.trans h1).trans hc1.symm)); simp only [r] at h1'; have := i0.2; omega
              · have h1' := congrArg Fin.val (C.inj (hR1.symm.trans (h2.trans hc1.symm))); simp only [r] at h1'; have := i0.2; omega
          · exfalso
            have hC_uv : (C.f i0 = u ∧ C.f r = v) ∨ (C.f i0 = v ∧ C.f r = u) := by
              rcases C.adj i0 with hK0 | ⟨h1', h2'⟩ | ⟨h1', h2'⟩; exact absurd hK0 hi0; exact Or.inl ⟨h1', h2'⟩; exact Or.inr ⟨h1', h2'⟩
            have hR_t : (R.f ⟨t.1, by omega⟩) = C.f ⟨(r.1 + t.1) % 9, Nat.mod_lt _ (by omega)⟩ := rfl
            have he1 : (⟨(r.1 + t.1) % 9, Nat.mod_lt _ (by omega)⟩ : Fin 9) = i0 ∨
                (⟨(r.1 + t.1) % 9, Nat.mod_lt _ (by omega)⟩ : Fin 9) = r := by
              rcases hC_uv with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
              · right; exact C.inj (hR_t.symm.trans (h1.trans hc2.symm))
              · left; exact C.inj (hR_t.symm.trans (h1.trans hc1.symm))
            rcases he1 with he | he
            · have hval := congrArg Fin.val he; simp only [r, Nat.mod_add_mod] at hval; have := i0.2; have := t.2; omega
            · have hval := congrArg Fin.val he; simp only [r] at hval; have ht0 : t.1 = 0 := by have := r.2; have := t.2; omega
              have hR1 : R.f ⟨t.1 + 1, by omega⟩ = C.f ⟨(r.1 + t.1 + 1) % 9, Nat.mod_lt _ (by omega)⟩ := rfl
              have hR0 : C.f r = R.f ⟨t.1, by omega⟩ := by rw [hR_t, he]
              rcases hC_uv with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
              · have h1' := congrArg Fin.val (C.inj (hR1.symm.trans (h2.trans hc1.symm))); simp only [r] at h1'; have := i0.2; omega
              · have h1' := congrArg Fin.val (C.inj ((hR0.trans h1).trans hc1.symm)); simp only [r] at h1'; have := i0.2; omega
        let P : PathVec K 8 := {
          f := fun t => R.f ⟨t.1, by omega⟩
          inj := fun a b hab => Fin.ext (by have := congrArg Fin.val (R.inj hab); dsimp at this; exact this)
          adj := fun t => hP_adj t
        }
        have hP_bij : Function.Bijective P.f :=
          (Fintype.bijective_iff_injective_and_card P.f).mpr ⟨P.inj, by rw [Fintype.card_fin, hcard9]⟩
        have h0_in : ∀ w, K.Adj (P.f 0) w → w ∈ Set.range P.f := fun w _ => hP_bij.2 w
        have hk_in : ∀ w, K.Adj (P.f (Fin.last 8)) w → w ∈ Set.range P.f := fun w _ => hP_bij.2 w
        have hP0_eq : P.f 0 = C.f r := by
          dsimp only [P, R, CycleVec.rotate]; congr 1; apply Fin.ext; dsimp; exact Nat.mod_eq_of_lt r.2
        have P8_eq : P.f (Fin.last 8) = C.f i0 := by
          rw [← hCr_prev]; dsimp only [P, R, CycleVec.rotate]; congr 1
        have hsum_ge9 : 8 + 1 ≤ K.degree (P.f 0) + K.degree (P.f (Fin.last 8)) := by
          rcases C.adj i0 with hK0 | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · exact absurd hK0 hi0
          · rw [hP0_eq, P8_eq, h1', h2']; omega
          · rw [hP0_eq, P8_eq, h1', h2']; omega
        obtain ⟨i, h0i, hik⟩ := ore_pigeonhole_on_path K P h0_in hk_in hsum_ge9
        let c : Fin 9 → W := fun t => if t.1 ≤ i.1 then P.f ⟨i.1 - t.1, by omega⟩ else P.f ⟨t.1, by omega⟩
        have hcinj : Function.Injective c := fun a b hab => by
          dsimp only [c] at hab
          split_ifs at hab with ha hb hb
          · have h := congrArg Fin.val (P.inj hab); dsimp at h; exact Fin.ext (by omega)
          · have h := congrArg Fin.val (P.inj hab); dsimp at h; omega
          · have h := congrArg Fin.val (P.inj hab); dsimp at h; omega
          · have h := congrArg Fin.val (P.inj hab); dsimp at h; exact Fin.ext (by omega)
        exact ⟨{
          hm := by decide
          f := c
          inj := hcinj
          adj := fun t => by
            by_cases ht1 : t.1 < i.1
            · have ha : t.1 ≤ i.1 := by omega
              have hmod : (t.1 + 1) % 9 = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
              have hb : (t.1 + 1) % 9 ≤ i.1 := by rw [hmod]; omega
              dsimp only [c]; rw [if_pos ha, if_pos hb]
              have := (P.adj ⟨i.1 - t.1 - 1, by omega⟩).symm
              convert this using 2 <;> (apply Fin.ext; simp [hmod]; omega)
            · by_cases ht2 : t.1 = i.1
              · have ha : t.1 ≤ i.1 := by omega
                have hmod : (t.1 + 1) % 9 = i.1 + 1 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
                have hb : ¬ ((t.1 + 1) % 9 ≤ i.1) := by rw [hmod]; omega
                dsimp only [c]; rw [if_pos ha, if_neg hb]
                convert h0i using 2; apply Fin.ext; simp [ht2]; apply Fin.ext; simp [hmod]
              · by_cases ht3 : t.1 < 8
                · have ha : ¬ (t.1 ≤ i.1) := by omega
                  have hmod : (t.1 + 1) % 9 = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
                  have hb : ¬ ((t.1 + 1) % 9 ≤ i.1) := by rw [hmod]; omega
                  dsimp only [c]; rw [if_neg ha, if_neg hb]
                  have := P.adj ⟨t.1, ht3⟩
                  convert this using 2 <;> (apply Fin.ext; simp [hmod])
                · have htk : t.1 = 8 := by omega
                  have ha : ¬ (t.1 ≤ i.1) := by omega
                  have hmod : (t.1 + 1) % 9 = 0 := by rw [htk]
                  have hb : (t.1 + 1) % 9 ≤ i.1 := by rw [hmod]; omega
                  dsimp only [c]; rw [if_neg ha, if_pos hb]
                  convert hik.symm using 2; apply Fin.ext; simp [Fin.last, htk]; apply Fin.ext; dsimp; rw [hmod]; omega
        }⟩

lemma conn_dom_deg4_sub2_strong (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hCconn : (G.induce (C : Set V)).Connected) (w0 : V) (hw0 : w0 ∈ C)
    (hC10 : 10 ≤ C.card) (hC12 : C.card ≤ 12)
    (hdegw : 4 ≤ (G.neighborFinset w0 ∩ C).card)
    (hdeg6 : ∀ v ∈ C.erase w0, 6 ≤ (G.neighborFinset v ∩ C).card) :
    ∃ D ⊆ C, w0 ∈ D ∧ D.card ≤ C.card - 7 ∧ IsConnectedSet G D ∧
      ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
  let N0 := G.neighborFinset w0 ∩ C
  let M0 := (C.erase w0) \ N0
  have hN0_sub : N0 ⊆ C.erase w0 := fun x hx =>
    mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset w0 x).mp (mem_inter.mp hx).1)).symm, (mem_inter.mp hx).2⟩
  have hM0_card : M0.card + N0.card = C.card - 1 := by
    have h1 : M0.card = (C.erase w0).card - N0.card := by dsimp only [M0]; rw [card_sdiff, inter_eq_left.mpr hN0_sub]
    have h2 : (C.erase w0).card = C.card - 1 := card_erase_of_mem hw0
    have h3 : N0.card ≤ (C.erase w0).card := card_le_card hN0_sub
    omega
  have hM0_sub_C : M0 ⊆ C := fun m hm => (mem_erase.mp (mem_sdiff.mp hm).1).2
  have hM0_er : ∀ m ∈ M0, m ∈ C.erase w0 := fun m hm => (mem_sdiff.mp hm).1
  have hpart_C : ∀ v ∈ C, v = w0 ∨ v ∈ N0 ∨ v ∈ M0 := fun v hv => by
    by_cases hvw : v = w0; exact Or.inl hvw
    by_cases hvN : v ∈ N0; exact Or.inr (Or.inl hvN)
    exact Or.inr (Or.inr (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvw, hv⟩, hvN⟩))
  have hN0_cov : ∀ v ∈ N0, G.Adj w0 v := fun v hv => (G.mem_neighborFinset w0 v).mp (mem_inter.mp hv).1
  by_cases hM_le : M0.card ≤ C.card - 8
  · obtain ⟨D, hDC, hw0D, hDc, hDconn, hDdom⟩ := extend_cds_s6 G C hCconn w0 hw0 M0.card {w0}
      (singleton_subset_iff.mpr hw0) (mem_singleton_self _) (isConnectedSet_singleton G w0) (by
        have hsub : C.filter (fun v => v ∉ ({w0} : Finset V) ∧ ∀ d ∈ ({w0} : Finset V), ¬ G.Adj d v) ⊆ M0 := by
          intro v hv
          have hvC := (mem_filter.mp hv).1; have hvne := (mem_filter.mp hv).2.1; have hvno := (mem_filter.mp hv).2.2
          exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hvne (h ▸ mem_singleton_self _), hvC⟩,
            fun hvN => hvno w0 (mem_singleton_self _) ((G.mem_neighborFinset w0 v).mp (mem_inter.mp hvN).1)⟩
        exact card_le_card hsub)
    exact ⟨D, hDC, hw0D, by rw [card_singleton] at hDc; omega, hDconn, hDdom⟩
  · have hM_le5 : M0.card ≤ C.card - 5 := by have := hdegw; dsimp only [N0] at *; omega
    have hfinish_D : ∀ D : Finset V, D ⊆ C → w0 ∈ D → IsConnectedSet G D →
        (∀ v ∈ N0, v ∈ D ∨ ∃ d ∈ D, G.Adj d v) →
        ∀ covM : Finset V, covM ⊆ M0 → D.card + (M0.card - covM.card) ≤ C.card - 7 →
          (∀ m ∈ covM, m ∈ D ∨ ∃ d ∈ D, G.Adj d m) →
        ∃ D' ⊆ C, w0 ∈ D' ∧ D'.card ≤ C.card - 7 ∧
          IsConnectedSet G D' ∧ ∀ v ∈ C, v ∈ D' ∨ ∃ d ∈ D', G.Adj d v := by
      intro D hDC hw0D hDconn hN0cov covM hcovM_sub hbud hcovM
      have hU_sub : C.filter (fun v => v ∉ D ∧ ∀ d ∈ D, ¬ G.Adj d v) ⊆ M0 \ covM := fun v hv => by
        have hvC := (mem_filter.mp hv).1; have hvND := (mem_filter.mp hv).2.1; have hvNo := (mem_filter.mp hv).2.2
        rcases hpart_C v hvC with rfl | hvN | hvM
        · exact absurd hw0D hvND
        · exfalso; rcases hN0cov v hvN with h | ⟨d, hdD, hdv⟩; exact hvND h; exact hvNo d hdD hdv
        · refine mem_sdiff.mpr ⟨hvM, fun hmc => ?_⟩
          rcases hcovM v hmc with h | ⟨d, hdD, hdv⟩; exact hvND h; exact hvNo d hdD hdv
      have hU_le : (C.filter (fun v => v ∉ D ∧ ∀ d ∈ D, ¬ G.Adj d v)).card ≤ M0.card - covM.card := by
        have h1 := card_le_card hU_sub
        have h2 : (M0 \ covM).card = M0.card - covM.card := by rw [card_sdiff, inter_eq_left.mpr hcovM_sub]
        omega
      obtain ⟨D', hD'C, hw0D', hD'c, hD'conn, hD'dom⟩ := extend_cds_s6 G C hCconn w0 hw0 _ D hDC hw0D hDconn hU_le
      exact ⟨D', hD'C, hw0D', by omega, hD'conn, hD'dom⟩
    have hm_split : ∀ m ∈ M0, (G.neighborFinset m ∩ M0).card + (G.neighborFinset m ∩ N0).card ≥ 6 := fun m hmM => by
      have hsub : G.neighborFinset m ∩ C ⊆ (G.neighborFinset m ∩ M0) ∪ (G.neighborFinset m ∩ N0) := fun t ht => by
        have htC := (mem_inter.mp ht).2; have hmt := (G.mem_neighborFinset m t).mp (mem_inter.mp ht).1
        rcases hpart_C t htC with hrf | htN | htM
        · rcases hrf.symm with rfl; exfalso; exact (mem_sdiff.mp hmM).2 (mem_inter.mpr ⟨(G.mem_neighborFinset w0 m).mpr hmt.symm, hM0_sub_C hmM⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htN⟩)
        · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htM⟩)
      have h1 := (card_le_card hsub).trans (card_union_le _ _); have := hdeg6 m (hM0_er m hmM); omega
    have hm_degM_le : ∀ m ∈ M0, (G.neighborFinset m ∩ M0).card ≤ M0.card - 1 := fun m hmM =>
      (card_le_card fun t ht => mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset m t).mp (mem_inter.mp ht).1)).symm, (mem_inter.mp ht).2⟩).trans
        (by rw [card_erase_of_mem hmM])
    let Sreach := M0.filter (fun m => ∃ a ∈ N0, G.Adj a m)
    by_cases hM_eq7 : M0.card = C.card - 7
    · have hN6 : N0.card = 6 := by omega
      by_cases hc1 : ∃ a ∈ N0, 2 ≤ (G.neighborFinset a ∩ M0).card
      · obtain ⟨a, haN, ha2⟩ := hc1
        refine hfinish_D {w0, a} (insert_subset hw0 (singleton_subset_iff.mpr (inter_subset_right haN)))
          (by simp) (isConnectedSet_pair_s6 G (hN0_cov a haN))
          (fun v hv => Or.inr ⟨w0, by simp, hN0_cov v hv⟩)
          (G.neighborFinset a ∩ M0) inter_subset_right (by have := card_insert_le w0 ({a} : Finset V); simp at this; omega)
            (fun m hm => Or.inr ⟨a, by simp, (G.mem_neighborFinset a m).mp (mem_inter.mp hm).1⟩)
      · exfalso; push Not at hc1
        have hsum_eq : ∑ a ∈ N0, (G.neighborFinset a ∩ M0).card = ∑ m ∈ M0, (G.neighborFinset m ∩ N0).card :=
          card_bipartite_eq_s6 G N0 M0
        have hsum_le6 : ∑ a ∈ N0, (G.neighborFinset a ∩ M0).card ≤ 6 := by
          calc _ ≤ ∑ _a ∈ N0, 1 := sum_le_sum fun a ha => by have := hc1 a ha; omega
            _ = 6 := by simp [hN6]
        have hsum_ge : ∑ m ∈ M0, (7 - M0.card) ≤ ∑ m ∈ M0, (G.neighborFinset m ∩ N0).card :=
          sum_le_sum fun m hm => by have := hm_split m hm; have := hm_degM_le m hm; omega
        rw [sum_const, smul_eq_mul] at hsum_ge
        have : M0.card = 3 ∨ M0.card = 4 ∨ M0.card = 5 := by omega
        rcases this with h | h | h <;> rw [h] at hsum_ge <;> omega
    · by_cases hM_eq6 : M0.card = C.card - 6
      · have hN5 : N0.card = 5 := by omega
        by_cases hc1 : ∃ a ∈ N0, 3 ≤ (G.neighborFinset a ∩ M0).card
        · obtain ⟨a, haN, ha3⟩ := hc1
          refine hfinish_D {w0, a} (insert_subset hw0 (singleton_subset_iff.mpr (inter_subset_right haN)))
            (by simp) (isConnectedSet_pair_s6 G (hN0_cov a haN))
            (fun v hv => Or.inr ⟨w0, by simp, hN0_cov v hv⟩)
            (G.neighborFinset a ∩ M0) inter_subset_right (by have := card_insert_le w0 ({a} : Finset V); simp at this; omega)
              (fun m hm => Or.inr ⟨a, by simp, (G.mem_neighborFinset a m).mp (mem_inter.mp hm).1⟩)
        · push Not at hc1
          by_cases hc3 : ∃ x ∈ Sreach, 5 ≤ (insert x (G.neighborFinset x ∩ M0)).card
          · obtain ⟨x, hxS, hx5⟩ := hc3
            have hxM := (mem_filter.mp hxS).1; obtain ⟨a, haN, hax⟩ := (mem_filter.mp hxS).2
            have hDc : ({w0, a, x} : Finset V).card ≤ 3 := by
              have h1 := card_insert_le w0 ({a, x} : Finset V); have h2 := card_insert_le a ({x} : Finset V); simp at h2; omega
            have hDconn : IsConnectedSet G ({w0, a, x} : Finset V) := by
              have hc := isConnectedSet_insert_of_adj G (isConnectedSet_pair_s6 G (hN0_cov a haN)) (mem_insert_of_mem (mem_singleton_self _)) hax.symm
              convert hc using 1; ext t; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]
            refine hfinish_D {w0, a, x}
              (insert_subset hw0 (insert_subset (inter_subset_right haN) (singleton_subset_iff.mpr (hM0_sub_C hxM))))
              (by simp) hDconn
              (fun v hv => Or.inr ⟨w0, by simp, hN0_cov v hv⟩)
              (insert x (G.neighborFinset x ∩ M0)) (insert_subset hxM inter_subset_right) (by omega) (fun m hm => by
                rcases mem_insert.mp hm with rfl | hm'; exact Or.inl (by simp)
                exact Or.inr ⟨x, by simp, (G.mem_neighborFinset x m).mp (mem_inter.mp hm').1⟩)
          · exfalso; push Not at hc3
            have hsum_eq : ∑ a ∈ N0, (G.neighborFinset a ∩ M0).card = ∑ m ∈ M0, (G.neighborFinset m ∩ N0).card :=
              card_bipartite_eq_s6 G N0 M0
            have hsum_le10 : ∑ a ∈ N0, (G.neighborFinset a ∩ M0).card ≤ 10 := by
              calc _ ≤ ∑ _a ∈ N0, 2 := sum_le_sum fun a ha => by have := hc1 a ha; omega
                _ = 10 := by simp [hN5]
            have hM456 : M0.card = 4 ∨ M0.card = 5 ∨ M0.card = 6 := by omega
            rcases hM456 with h4 | h5 | h6
            · have hsum_ge12 : 12 ≤ ∑ m ∈ M0, (G.neighborFinset m ∩ N0).card := by
                calc 12 = ∑ _m ∈ M0, 3 := by rw [sum_const, smul_eq_mul, h4]
                  _ ≤ _ := sum_le_sum fun m hm => by have := hm_split m hm; have := hm_degM_le m hm; omega
              omega
            · have hm_ge2 : ∀ m ∈ M0, 2 ≤ (G.neighborFinset m ∩ N0).card := fun m hm => by
                have := hm_split m hm; have := hm_degM_le m hm; omega
              have hS_eq : Sreach = M0 := eq_of_subset_of_card_le (filter_subset _ _) (card_le_card fun m hm => by
                obtain ⟨a, ha⟩ := card_pos.mp (by have := hm_ge2 m hm; omega : 0 < (G.neighborFinset m ∩ N0).card)
                exact mem_filter.mpr ⟨hm, a, (mem_inter.mp ha).2, ((G.mem_neighborFinset m a).mp (mem_inter.mp ha).1).symm⟩)
              have hex_deg4 : ∀ m ∈ M0, (G.neighborFinset m ∩ M0).card ≤ 3 := fun m hm => by
                have h1 := hc3 m (hS_eq ▸ hm)
                have h2 : m ∉ G.neighborFinset m ∩ M0 := fun h => G.irrefl ((G.mem_neighborFinset m m).mp (mem_inter.mp h).1)
                rw [card_insert_of_notMem h2] at h1; omega
              have hsum_ge15 : 15 ≤ ∑ m ∈ M0, (G.neighborFinset m ∩ N0).card := by
                calc 15 = ∑ _m ∈ M0, 3 := by rw [sum_const, smul_eq_mul, h5]
                  _ ≤ _ := sum_le_sum fun m hm => by have := hm_split m hm; have := hex_deg4 m hm; omega
              omega
            · have hm_ge1 : ∀ m ∈ M0, 1 ≤ (G.neighborFinset m ∩ N0).card := fun m hm => by
                have := hm_split m hm; have := hm_degM_le m hm; omega
              have hS_eq : Sreach = M0 := eq_of_subset_of_card_le (filter_subset _ _) (card_le_card fun m hm => by
                obtain ⟨a, ha⟩ := card_pos.mp (by have := hm_ge1 m hm; omega : 0 < (G.neighborFinset m ∩ N0).card)
                exact mem_filter.mpr ⟨hm, a, (mem_inter.mp ha).2, ((G.mem_neighborFinset m a).mp (mem_inter.mp ha).1).symm⟩)
              have hex_deg4 : ∀ m ∈ M0, (G.neighborFinset m ∩ M0).card ≤ 3 := fun m hm => by
                have h1 := hc3 m (hS_eq ▸ hm)
                have h2 : m ∉ G.neighborFinset m ∩ M0 := fun h => G.irrefl ((G.mem_neighborFinset m m).mp (mem_inter.mp h).1)
                rw [card_insert_of_notMem h2] at h1; omega
              have hsum_ge18 : 18 ≤ ∑ m ∈ M0, (G.neighborFinset m ∩ N0).card := by
                calc 18 = ∑ _m ∈ M0, 3 := by rw [sum_const, smul_eq_mul, h6]
                  _ ≤ _ := sum_le_sum fun m hm => by have := hm_split m hm; have := hex_deg4 m hm; omega
              omega
      · -- M0.card = C.card - 5, N0.card = 4
        have hM_eq5 : M0.card = C.card - 5 := by omega
        have hN4 : N0.card = 4 := by omega
        by_cases hc1 : ∃ a ∈ N0, 4 ≤ (G.neighborFinset a ∩ M0).card
        · obtain ⟨a, haN, ha4⟩ := hc1
          refine hfinish_D {w0, a} (insert_subset hw0 (singleton_subset_iff.mpr (inter_subset_right haN)))
            (by simp) (isConnectedSet_pair_s6 G (hN0_cov a haN))
            (fun v hv => Or.inr ⟨w0, by simp, hN0_cov v hv⟩)
            (G.neighborFinset a ∩ M0) inter_subset_right (by have := card_insert_le w0 ({a} : Finset V); simp at this; omega)
              (fun m hm => Or.inr ⟨a, by simp, (G.mem_neighborFinset a m).mp (mem_inter.mp hm).1⟩)
        · push Not at hc1
          by_cases hc3 : ∃ x ∈ Sreach, 6 ≤ (insert x (G.neighborFinset x ∩ M0)).card
          · obtain ⟨x, hxS, hx6⟩ := hc3
            have hxM := (mem_filter.mp hxS).1; obtain ⟨a, haN, hax⟩ := (mem_filter.mp hxS).2
            have hDc : ({w0, a, x} : Finset V).card ≤ 3 := by
              have h1 := card_insert_le w0 ({a, x} : Finset V); have h2 := card_insert_le a ({x} : Finset V); simp at h2; omega
            have hDconn : IsConnectedSet G ({w0, a, x} : Finset V) := by
              have hc := isConnectedSet_insert_of_adj G (isConnectedSet_pair_s6 G (hN0_cov a haN)) (mem_insert_of_mem (mem_singleton_self _)) hax.symm
              convert hc using 1; ext t; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]
            refine hfinish_D {w0, a, x}
              (insert_subset hw0 (insert_subset (inter_subset_right haN) (singleton_subset_iff.mpr (hM0_sub_C hxM))))
              (by simp) hDconn
              (fun v hv => Or.inr ⟨w0, by simp, hN0_cov v hv⟩)
              (insert x (G.neighborFinset x ∩ M0)) (insert_subset hxM inter_subset_right) (by omega) (fun m hm => by
                rcases mem_insert.mp hm with rfl | hm'; exact Or.inl (by simp)
                exact Or.inr ⟨x, by simp, (G.mem_neighborFinset x m).mp (mem_inter.mp hm').1⟩)
          · push Not at hc3
            by_cases hfar : (M0 \ Sreach).Nonempty
            · let Cov0 := insert w0 (N0 ∪ Sreach)
              have hCov0_sub : Cov0 ⊆ C := insert_subset hw0 (union_subset inter_subset_right
                (fun m hm => hM0_sub_C (mem_filter.mp hm).1))
              obtain ⟨x₀, hx₀far⟩ := hfar
              have hx₀M := (mem_sdiff.mp hx₀far).1
              have hx₀NCov : x₀ ∉ Cov0 := fun h => by
                rcases mem_insert.mp h with h1 | h2
                · exact (mem_erase.mp (mem_sdiff.mp hx₀M).1).1 h1
                · rcases mem_union.mp h2 with hN | hS
                  · exact (mem_sdiff.mp hx₀M).2 hN
                  · exact (mem_sdiff.mp hx₀far).2 hS
              obtain ⟨y, hyCov, x, hxC, hxNCov, hyx⟩ :=
                exists_edge_leaving_sub_s6 G C Cov0 hCconn hCov0_sub (mem_insert_self _ _) (hM0_sub_C hx₀M) hx₀NCov
              have hx_ne_w : x ≠ w0 := fun h => hxNCov (h ▸ mem_insert_self _ _)
              have hx_nN : x ∉ N0 := fun h => hxNCov (mem_insert_of_mem (mem_union_left _ h))
              have hxM : x ∈ M0 := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hx_ne_w, hxC⟩, hx_nN⟩
              have hx_nS : x ∉ Sreach := fun h => hxNCov (mem_insert_of_mem (mem_union_right _ h))
              have hyS : y ∈ Sreach := by
                rcases mem_insert.mp hyCov with hrf | hy2
                · rcases hrf.symm with rfl; exact absurd ((G.mem_neighborFinset w0 x).mpr hyx) fun h => hx_nN (mem_inter.mpr ⟨h, hxC⟩)
                · rcases mem_union.mp hy2 with hyN | hyS
                  · exact absurd (mem_filter.mpr ⟨hxM, y, hyN, hyx⟩) hx_nS
                  · exact hyS
              obtain ⟨a, haN, hay⟩ := (mem_filter.mp hyS).2
              have hx_sub : G.neighborFinset x ∩ C ⊆ G.neighborFinset x ∩ M0 := fun t ht => by
                have htC := (mem_inter.mp ht).2; have hxt := (G.mem_neighborFinset x t).mp (mem_inter.mp ht).1
                rcases hpart_C t htC with hrf | htN | htM
                · rcases hrf.symm with rfl; exact absurd ((G.mem_neighborFinset w0 x).mpr hxt.symm) fun h => hx_nN (mem_inter.mpr ⟨h, hxC⟩)
                · exact absurd (mem_filter.mpr ⟨hxM, t, htN, hxt.symm⟩) hx_nS
                · exact mem_inter.mpr ⟨(mem_inter.mp ht).1, htM⟩
              have hx_M0_ge6 : 6 ≤ (G.neighborFinset x ∩ M0).card := (hdeg6 x (hM0_er x hxM)).trans (card_le_card hx_sub)
              have hx_n_self : x ∉ G.neighborFinset x ∩ M0 := fun h => G.irrefl ((G.mem_neighborFinset x x).mp (mem_inter.mp h).1)
              have hx7 : 7 ≤ (insert x (G.neighborFinset x ∩ M0)).card := by rw [card_insert_of_notMem hx_n_self]; omega
              have h7_le : (insert x (G.neighborFinset x ∩ M0)).card ≤ M0.card := card_le_card (insert_subset hxM inter_subset_right)
              have hC12 : C.card = 12 := by omega
              have hDc : ({w0, a, y, x} : Finset V).card ≤ 4 := by
                have h1 := card_insert_le w0 ({a, y, x} : Finset V); have h2 := card_insert_le a ({y, x} : Finset V)
                have h3 := card_insert_le y ({x} : Finset V); simp at h3; omega
              have hDconn : IsConnectedSet G ({w0, a, y, x} : Finset V) := by
                have hc := isConnectedSet_insert_of_adj G (isConnectedSet_insert_of_adj G (isConnectedSet_pair_s6 G (hN0_cov a haN)) (mem_insert_of_mem (mem_singleton_self _)) hay.symm) (mem_insert_self y _) hyx.symm
                convert hc using 1; ext t; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]
              refine hfinish_D {w0, a, y, x}
                (insert_subset hw0 (insert_subset (inter_subset_right haN) (insert_subset (hM0_sub_C (mem_filter.mp hyS).1) (singleton_subset_iff.mpr hxC))))
                (by simp) hDconn
                (fun v hv => Or.inr ⟨w0, by simp, hN0_cov v hv⟩)
                (insert x (G.neighborFinset x ∩ M0)) (insert_subset hxM inter_subset_right) (by omega) (fun m hm => by
                  rcases mem_insert.mp hm with rfl | hm'; exact Or.inl (by simp)
                  exact Or.inr ⟨x, by simp, (G.mem_neighborFinset x m).mp (mem_inter.mp hm').1⟩)
            · push Not at hfar
              have hS_eq : Sreach = M0 := eq_of_subset_of_card_le (filter_subset _ _) (card_le_card (sdiff_eq_empty_iff_subset.mp hfar))
              have hm_degM_le4 : ∀ m ∈ M0, (G.neighborFinset m ∩ M0).card ≤ 4 := fun m hm => by
                have h1 := hc3 m (hS_eq ▸ hm)
                have h2 : m ∉ G.neighborFinset m ∩ M0 := fun h => G.irrefl ((G.mem_neighborFinset m m).mp (mem_inter.mp h).1)
                rw [card_insert_of_notMem h2] at h1; omega
              have hm_ge2 : ∀ m ∈ M0, 2 ≤ (G.neighborFinset m ∩ N0).card := fun m hm => by
                have := hm_split m hm; have := hm_degM_le4 m hm; omega
              have hsum_eq : ∑ a ∈ N0, (G.neighborFinset a ∩ M0).card = ∑ m ∈ M0, (G.neighborFinset m ∩ N0).card :=
                card_bipartite_eq_s6 G N0 M0
              have hsum_le12 : ∑ a ∈ N0, (G.neighborFinset a ∩ M0).card ≤ 12 := by
                calc _ ≤ ∑ _a ∈ N0, 3 := sum_le_sum fun a ha => by have := hc1 a ha; omega
                  _ = 12 := by simp [hN4]
              have hsum_ge : 2 * M0.card ≤ ∑ m ∈ M0, (G.neighborFinset m ∩ N0).card := by
                calc 2 * M0.card = ∑ _m ∈ M0, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
                  _ ≤ _ := sum_le_sum hm_ge2
              have hM56 : M0.card = 5 ∨ M0.card = 6 := by omega
              rcases hM56 with h5 | h6
              · have hC10 : C.card = 10 := by omega
                have hsum_ge10 : 10 ≤ ∑ a ∈ N0, (G.neighborFinset a ∩ M0).card := by omega
                have hex_a3 : ∃ a ∈ N0, (G.neighborFinset a ∩ M0).card = 3 := by
                  by_contra hno; push Not at hno
                  have hle8 : ∑ a ∈ N0, (G.neighborFinset a ∩ M0).card ≤ 8 := by
                    calc _ ≤ ∑ _a ∈ N0, 2 := sum_le_sum fun a ha => by have := hc1 a ha; have := hno a ha; omega
                      _ = 8 := by simp [hN4]
                  omega
                obtain ⟨a, haN, ha3⟩ := hex_a3
                let R := M0 \ (G.neighborFinset a ∩ M0)
                have hR2 : R.card = 2 := by rw [card_sdiff, inter_eq_left.mpr inter_subset_right, h5, ha3]
                obtain ⟨m1, hm1, m2, hm2, hm12⟩ := one_lt_card.mp (by omega : 1 < R.card)
                have hm1M := (mem_sdiff.mp hm1).1; have hm2M := (mem_sdiff.mp hm2).1
                have hna1 : ¬ G.Adj a m1 := fun h => (mem_sdiff.mp hm1).2 (mem_inter.mpr ⟨(G.mem_neighborFinset a m1).mpr h, hm1M⟩)
                have hna2 : ¬ G.Adj a m2 := fun h => (mem_sdiff.mp hm2).2 (mem_inter.mpr ⟨(G.mem_neighborFinset a m2).mpr h, hm2M⟩)
                have hR_eq : R = {m1, m2} := (eq_of_subset_of_card_le (insert_subset hm1 (singleton_subset_iff.mpr hm2))
                  (by rw [card_pair hm12, hR2])).symm
                have hm1_C : 6 ≤ (G.neighborFinset m1 ∩ C).card := hdeg6 m1 (hM0_er m1 hm1M)
                have hm2_C : 6 ≤ (G.neighborFinset m2 ∩ C).card := hdeg6 m2 (hM0_er m2 hm2M)
                let NaM := G.neighborFinset a ∩ M0
                have hm1_na : (G.neighborFinset m1 ∩ NaM).card ≥ 2 := by
                  have hsub : G.neighborFinset m1 ∩ C ⊆ (G.neighborFinset m1 ∩ NaM) ∪ insert m2 (N0.erase a) := fun t ht => by
                    have htC := (mem_inter.mp ht).2; have hmt := (G.mem_neighborFinset m1 t).mp (mem_inter.mp ht).1
                    rcases hpart_C t htC with htw | htN | htM
                    · exfalso; exact (mem_sdiff.mp hm1M).2 (mem_inter.mpr ⟨(G.mem_neighborFinset w0 m1).mpr (htw ▸ hmt).symm, hM0_sub_C hm1M⟩)
                    · exact mem_union_right _ (mem_insert_of_mem (mem_erase.mpr ⟨fun h => hna1 (h ▸ hmt.symm), htN⟩))
                    · by_cases hta : t ∈ NaM; exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, hta⟩)
                      have htR : t ∈ ({m1, m2} : Finset V) := hR_eq ▸ mem_sdiff.mpr ⟨htM, hta⟩
                      rcases mem_insert.mp htR with rfl | h'; exact absurd hmt G.irrefl
                      rw [mem_singleton.mp h']; exact mem_union_right _ (mem_insert_self _ _)
                  have h1 := (card_le_card hsub).trans (card_union_le _ _)
                  have h2 := card_insert_le m2 (N0.erase a); rw [card_erase_of_mem haN, hN4] at h2; omega
                have hm2_na : (G.neighborFinset m2 ∩ NaM).card ≥ 2 := by
                  have hsub : G.neighborFinset m2 ∩ C ⊆ (G.neighborFinset m2 ∩ NaM) ∪ insert m1 (N0.erase a) := fun t ht => by
                    have htC := (mem_inter.mp ht).2; have hmt := (G.mem_neighborFinset m2 t).mp (mem_inter.mp ht).1
                    rcases hpart_C t htC with htw | htN | htM
                    · exfalso; exact (mem_sdiff.mp hm2M).2 (mem_inter.mpr ⟨(G.mem_neighborFinset w0 m2).mpr (htw ▸ hmt).symm, hM0_sub_C hm2M⟩)
                    · exact mem_union_right _ (mem_insert_of_mem (mem_erase.mpr ⟨fun h => hna2 (h ▸ hmt.symm), htN⟩))
                    · by_cases hta : t ∈ NaM; exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, hta⟩)
                      have htR : t ∈ ({m1, m2} : Finset V) := hR_eq ▸ mem_sdiff.mpr ⟨htM, hta⟩
                      rcases mem_insert.mp htR with rfl | h'; exact mem_union_right _ (mem_insert_self _ _)
                      rw [mem_singleton.mp h'] at hmt; exact absurd hmt G.irrefl
                  have h1 := (card_le_card hsub).trans (card_union_le _ _)
                  have h2 := card_insert_le m1 (N0.erase a); rw [card_erase_of_mem haN, hN4] at h2; omega
                have hex_m : ((G.neighborFinset m1 ∩ NaM) ∩ (G.neighborFinset m2 ∩ NaM)).Nonempty := by
                  rw [← card_pos]; by_contra h0
                  have hdj : Disjoint (G.neighborFinset m1 ∩ NaM) (G.neighborFinset m2 ∩ NaM) :=
                    Finset.disjoint_left.mpr fun t h1 h2 => absurd (card_pos.mpr ⟨t, mem_inter.mpr ⟨h1, h2⟩⟩) h0
                  have h1 := card_le_card (union_subset inter_subset_right inter_subset_right :
                    (G.neighborFinset m1 ∩ NaM) ∪ (G.neighborFinset m2 ∩ NaM) ⊆ NaM)
                  rw [card_union_of_disjoint hdj, ha3] at h1; omega
                obtain ⟨m0, hm0⟩ := hex_m
                have hm0_Na : m0 ∈ NaM := (mem_inter.mp (mem_inter.mp hm0).1).2
                have hm0M : m0 ∈ M0 := inter_subset_right hm0_Na
                have ham0 := (G.mem_neighborFinset a m0).mp (mem_inter.mp hm0_Na).1
                have hm1m0 := (G.mem_neighborFinset m1 m0).mp (mem_inter.mp (mem_inter.mp hm0).1).1
                have hm2m0 := (G.mem_neighborFinset m2 m0).mp (mem_inter.mp (mem_inter.mp hm0).2).1
                have hDc : ({w0, a, m0} : Finset V).card ≤ 3 := by
                  have h1 := card_insert_le w0 ({a, m0} : Finset V); have h2 := card_insert_le a ({m0} : Finset V); simp at h2; omega
                have hDconn : IsConnectedSet G ({w0, a, m0} : Finset V) := by
                  have hc := isConnectedSet_insert_of_adj G (isConnectedSet_pair_s6 G (hN0_cov a haN)) (mem_insert_of_mem (mem_singleton_self _)) ham0.symm
                  convert hc using 1; ext t; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]
                exact hfinish_D {w0, a, m0}
                  (insert_subset hw0 (insert_subset (inter_subset_right haN) (singleton_subset_iff.mpr (hM0_sub_C hm0M))))
                  (by simp) hDconn
                  (fun v hv => Or.inr ⟨w0, by simp, hN0_cov v hv⟩)
                  M0 (subset_refl _) (by omega) (fun m hm => by
                    by_cases hma : m ∈ NaM; exact Or.inr ⟨a, by simp, (G.mem_neighborFinset a m).mp (mem_inter.mp hma).1⟩
                    have hmR : m ∈ ({m1, m2} : Finset V) := hR_eq ▸ mem_sdiff.mpr ⟨hm, hma⟩
                    rcases mem_insert.mp hmR with rfl | h'; exact Or.inr ⟨m0, by simp, hm1m0.symm⟩
                    rw [mem_singleton.mp h']; exact Or.inr ⟨m0, by simp, hm2m0.symm⟩)
              · have hC11 : C.card = 11 := by omega
                have ha_eq3 : ∀ a ∈ N0, (G.neighborFinset a ∩ M0).card = 3 := fun a ha => by
                  by_contra hne; have hlt : (G.neighborFinset a ∩ M0).card ≤ 2 := by have := hc1 a ha; omega
                  have hsp := add_sum_erase N0 (fun x => (G.neighborFinset x ∩ M0).card) ha
                  have hrem : ∑ x ∈ N0.erase a, (G.neighborFinset x ∩ M0).card ≤ 9 := by
                    calc _ ≤ ∑ _x ∈ N0.erase a, 3 := sum_le_sum fun x hx => by have := hc1 x (mem_erase.mp hx).2; omega
                      _ = 9 := by rw [sum_const, smul_eq_mul, card_erase_of_mem ha, hN4]
                  omega
                have hm_eq2 : ∀ m ∈ M0, (G.neighborFinset m ∩ N0).card = 2 := fun m hm => by
                  by_contra hne; have hgt : 3 ≤ (G.neighborFinset m ∩ N0).card := by have := hm_ge2 m hm; omega
                  have hsp := add_sum_erase M0 (fun x => (G.neighborFinset x ∩ N0).card) hm
                  have hrem : 10 ≤ ∑ x ∈ M0.erase m, (G.neighborFinset x ∩ N0).card := by
                    calc 10 = ∑ _x ∈ M0.erase m, 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hm, h6]
                      _ ≤ _ := sum_le_sum fun x hx => hm_ge2 x (mem_erase.mp hx).2
                  omega
                have hm_degM4 : ∀ m ∈ M0, (G.neighborFinset m ∩ M0).card = 4 := fun m hm => by
                  have := hm_split m hm; have := hm_degM_le4 m hm; have := hm_eq2 m hm; omega
                obtain ⟨a, haN⟩ := card_pos.mp (by omega : 0 < N0.card)
                obtain ⟨m, hm⟩ := card_pos.mp (by rw [ha_eq3 a haN]; omega : 0 < (G.neighborFinset a ∩ M0).card)
                have hmM := (mem_inter.mp hm).2; have ham := (G.mem_neighborFinset a m).mp (mem_inter.mp hm).1
                have hm_n : m ∉ G.neighborFinset m ∩ M0 := fun h => G.irrefl ((G.mem_neighborFinset m m).mp (mem_inter.mp h).1)
                have hm5 : (insert m (G.neighborFinset m ∩ M0)).card = 5 := by rw [card_insert_of_notMem hm_n, hm_degM4 m hmM]
                have hDc : ({w0, a, m} : Finset V).card ≤ 3 := by
                  have h1 := card_insert_le w0 ({a, m} : Finset V); have h2 := card_insert_le a ({m} : Finset V); simp at h2; omega
                have hDconn : IsConnectedSet G ({w0, a, m} : Finset V) := by
                  have hc := isConnectedSet_insert_of_adj G (isConnectedSet_pair_s6 G (hN0_cov a haN)) (mem_insert_of_mem (mem_singleton_self _)) ham.symm
                  convert hc using 1; ext t; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]
                exact hfinish_D {w0, a, m}
                  (insert_subset hw0 (insert_subset (inter_subset_right haN) (singleton_subset_iff.mpr (hM0_sub_C hmM))))
                  (by simp) hDconn
                  (fun v hv => Or.inr ⟨w0, by simp, hN0_cov v hv⟩)
                  (insert m (G.neighborFinset m ∩ M0)) (insert_subset hmM inter_subset_right) (by omega) (fun x hx => by
                    rcases mem_insert.mp hx with rfl | hx'; exact Or.inl (by simp)
                    exact Or.inr ⟨m, by simp, (G.mem_neighborFinset m x).mp (mem_inter.mp hx').1⟩)

lemma exists_hamCycle_or_cds_10 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C nz nu : Finset V) (hC10 : C.card = 10)
    (hCconn : (G.induce (C : Set V)).Connected)
    (hnzC : nz ⊆ C) (hnuC : nu ⊆ C) (hnz_ne : nz.Nonempty) (hnu_ne : nu.Nonempty)
    (hnz_le : nz.card ≤ 5)
    (hdegC : ∀ v ∈ C, 6 ≤ (G.neighborFinset v ∩ C).card + (if v ∈ nz then 1 else 0) + (if v ∈ nu then 1 else 0)) :
    Nonempty (CycleVec (G.induce (C : Set V)) 10) ∨
      ∃ D ⊆ C, D.card ≤ 3 ∧ IsConnectedSet G D ∧ (D ∩ nz).Nonempty ∧ (D ∩ nu).Nonempty ∧
        ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
  classical
  let W := (C : Set V)
  let H := G.induce (C : Set V)
  have hcard10 : Fintype.card W = 10 := (Fintype.card_coe C).trans hC10
  have hdegH : ∀ v : W, H.degree v = (G.neighborFinset v.1 ∩ C).card := fun v => by
    rw [← H.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
    · intro w hw; exact mem_inter.mpr ⟨(G.mem_neighborFinset v.1 w.1).mpr ((H.mem_neighborFinset v w).mp hw), w.2⟩
    · intro w1 _ w2 _ h; exact Subtype.ext h
    · intro w hw; exact ⟨⟨w, (mem_inter.mp hw).2⟩, (H.mem_neighborFinset v ⟨w, (mem_inter.mp hw).2⟩).mpr
        ((G.mem_neighborFinset v.1 w).mp (mem_inter.mp hw).1), rfl⟩
  have hmin4 : ∀ v : W, 4 ≤ H.degree v := fun v => by
    rw [hdegH v]; have := hdegC v.1 v.2; split_ifs at this <;> omega
  have hdeg4_both : ∀ v : W, H.degree v = 4 → v.1 ∈ nz ∧ v.1 ∈ nu := fun v hv => by
    rw [hdegH v] at hv; have := hdegC v.1 v.2
    by_cases hz : v.1 ∈ nz <;> by_cases hu : v.1 ∈ nu
    · exact ⟨hz, hu⟩
    · simp [hz, hu] at this; omega
    · simp [hz, hu] at this; omega
    · simp [hz, hu] at this; omega
  by_cases hH_cyc : Nonempty (CycleVec H 10)
  · exact Or.inl hH_cyc
  · right
    have hbound : ∀ K : SimpleGraph W, [DecidableRel K.Adj] → K.edgeFinset.card ≤ 45 := fun K _ => by
      have hsum := K.sum_degrees_eq_twice_card_edges
      have hle : ∑ v : W, K.degree v ≤ 90 := by
        calc _ ≤ ∑ _v : W, 9 := sum_le_sum fun v _ => by have := K.degree_lt_card_verts v; rw [hcard10] at this; omega
          _ = 90 := by simp [hcard10]
      have h2 : 2 * K.edgeFinset.card = ∑ v : W, K.degree v := by convert hsum.symm
      omega
    have hmax_K : ∀ m : ℕ, ∀ (K : SimpleGraph W) [DecidableRel K.Adj],
        45 - K.edgeFinset.card ≤ m → H ≤ K → IsEmpty (CycleVec K 10) →
        ∃ Kstar : SimpleGraph W, ∃ _ : DecidableRel Kstar.Adj, H ≤ Kstar ∧ IsEmpty (CycleVec Kstar 10) ∧
          ∀ u v : W, u ≠ v → ¬ Kstar.Adj u v → Kstar.degree u + Kstar.degree v ≤ 9 := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        intro K _ hm hHK hK_empty
        by_cases hclosed : ∀ u v : W, u ≠ v → ¬ K.Adj u v → K.degree u + K.degree v ≤ 9
        · exact ⟨K, inferInstance, hHK, hK_empty, hclosed⟩
        · push Not at hclosed
          obtain ⟨u, v, huv, hnuv, hdeg_ge10⟩ := hclosed
          let K' : SimpleGraph W := {
            Adj := fun x y => K.Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)
            symm := ⟨fun {x y} h => by rcases h with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl h1.symm; exact Or.inr (Or.inr ⟨rfl, rfl⟩); exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
            loopless := ⟨fun x h => by rcases h with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩; exact K.loopless.irrefl x h1; exact huv (h1.symm.trans h2); exact huv (h2.symm.trans h1)⟩
          }
          have hK'_empty : IsEmpty (CycleVec K' 10) := ⟨fun C => by
            by_cases hC_ok : ∀ i : Fin 10, K.Adj (C.f i) (C.f ⟨(i.1 + 1) % 10, Nat.mod_lt _ (by omega)⟩)
            · exact hK_empty.false ⟨C.hm, C.f, C.inj, hC_ok⟩
            · push Not at hC_ok
              obtain ⟨i0, hi0⟩ := hC_ok
              let r : Fin 10 := ⟨(i0.1 + 1) % 10, Nat.mod_lt _ (by omega)⟩
              have hCr_prev : prevIdx r = i0 := by
                apply Fin.ext; dsimp [prevIdx, r]; have := i0.2; omega
              let R := C.rotate r
              have hP_adj : ∀ t : Fin 9, K.Adj (R.f ⟨t.1, by omega⟩) (R.f ⟨t.1 + 1, by omega⟩) := fun t => by
                have ht := t.2
                have hadj := R.adj ⟨t.1, by omega⟩
                have hstep : (⟨(t.1 + 1) % 10, Nat.mod_lt _ (by omega)⟩ : Fin 10) = ⟨t.1 + 1, by omega⟩ :=
                  Fin.ext (Nat.mod_eq_of_lt (by omega))
                rw [hstep] at hadj
                rcases hadj with hK | ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact hK
                · exfalso
                  have hC_uv : (C.f i0 = u ∧ C.f r = v) ∨ (C.f i0 = v ∧ C.f r = u) := by
                    rcases C.adj i0 with hK0 | ⟨h1', h2'⟩ | ⟨h1', h2'⟩; exact absurd hK0 hi0; exact Or.inl ⟨h1', h2'⟩; exact Or.inr ⟨h1', h2'⟩
                  have hR_t : (R.f ⟨t.1, by omega⟩) = C.f ⟨(r.1 + t.1) % 10, Nat.mod_lt _ (by omega)⟩ := rfl
                  have he1 : (⟨(r.1 + t.1) % 10, Nat.mod_lt _ (by omega)⟩ : Fin 10) = i0 ∨
                      (⟨(r.1 + t.1) % 10, Nat.mod_lt _ (by omega)⟩ : Fin 10) = r := by
                    rcases hC_uv with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
                    · left; exact C.inj (hR_t.symm.trans (h1.trans hc1.symm))
                    · right; exact C.inj (hR_t.symm.trans (h1.trans hc2.symm))
                  rcases he1 with he | he
                  · have hval := congrArg Fin.val he; simp only [r, Nat.mod_add_mod] at hval; have := i0.2; have := t.2; omega
                  · have hval := congrArg Fin.val he; simp only [r] at hval; have ht0 : t.1 = 0 := by have := r.2; have := t.2; omega
                    have hR1 : R.f ⟨t.1 + 1, by omega⟩ = C.f ⟨(r.1 + t.1 + 1) % 10, Nat.mod_lt _ (by omega)⟩ := rfl
                    have hR0 : C.f r = R.f ⟨t.1, by omega⟩ := by rw [hR_t, he]
                    rcases hC_uv with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
                    · have h1' := congrArg Fin.val (C.inj ((hR0.trans h1).trans hc1.symm)); simp only [r] at h1'; have := i0.2; omega
                    · have h1' := congrArg Fin.val (C.inj (hR1.symm.trans (h2.trans hc1.symm))); simp only [r] at h1'; have := i0.2; omega
                · exfalso
                  have hC_uv : (C.f i0 = u ∧ C.f r = v) ∨ (C.f i0 = v ∧ C.f r = u) := by
                    rcases C.adj i0 with hK0 | ⟨h1', h2'⟩ | ⟨h1', h2'⟩; exact absurd hK0 hi0; exact Or.inl ⟨h1', h2'⟩; exact Or.inr ⟨h1', h2'⟩
                  have hR_t : (R.f ⟨t.1, by omega⟩) = C.f ⟨(r.1 + t.1) % 10, Nat.mod_lt _ (by omega)⟩ := rfl
                  have he1 : (⟨(r.1 + t.1) % 10, Nat.mod_lt _ (by omega)⟩ : Fin 10) = i0 ∨
                      (⟨(r.1 + t.1) % 10, Nat.mod_lt _ (by omega)⟩ : Fin 10) = r := by
                    rcases hC_uv with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
                    · right; exact C.inj (hR_t.symm.trans (h1.trans hc2.symm))
                    · left; exact C.inj (hR_t.symm.trans (h1.trans hc1.symm))
                  rcases he1 with he | he
                  · have hval := congrArg Fin.val he; simp only [r, Nat.mod_add_mod] at hval; have := i0.2; have := t.2; omega
                  · have hval := congrArg Fin.val he; simp only [r] at hval; have ht0 : t.1 = 0 := by have := r.2; have := t.2; omega
                    have hR1 : R.f ⟨t.1 + 1, by omega⟩ = C.f ⟨(r.1 + t.1 + 1) % 10, Nat.mod_lt _ (by omega)⟩ := rfl
                    have hR0 : C.f r = R.f ⟨t.1, by omega⟩ := by rw [hR_t, he]
                    rcases hC_uv with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
                    · have h1' := congrArg Fin.val (C.inj (hR1.symm.trans (h2.trans hc1.symm))); simp only [r] at h1'; have := i0.2; omega
                    · have h1' := congrArg Fin.val (C.inj ((hR0.trans h1).trans hc1.symm)); simp only [r] at h1'; have := i0.2; omega
              let P : PathVec K 9 := {
                f := fun t => R.f ⟨t.1, by omega⟩
                inj := fun a b hab => Fin.ext (by have := congrArg Fin.val (R.inj hab); dsimp at this; exact this)
                adj := fun t => hP_adj t
              }
              have hP_bij : Function.Bijective P.f :=
                (Fintype.bijective_iff_injective_and_card P.f).mpr ⟨P.inj, by rw [Fintype.card_fin, hcard10]⟩
              have hP0_eq : P.f 0 = C.f r := by
                dsimp only [P, R, CycleVec.rotate]; congr 1; apply Fin.ext; dsimp; exact Nat.mod_eq_of_lt r.2
              have hP9_eq : P.f (Fin.last 9) = C.f i0 := by
                rw [← hCr_prev]; dsimp only [P, R, CycleVec.rotate]; congr 1
              have hsum_ge10 : 9 + 1 ≤ K.degree (P.f 0) + K.degree (P.f (Fin.last 9)) := by
                rcases C.adj i0 with hK0 | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
                · exact absurd hK0 hi0
                · rw [hP0_eq, hP9_eq, h1', h2']; omega
                · rw [hP0_eq, hP9_eq, h1', h2']; omega
              obtain ⟨i, h0i, hik⟩ := ore_pigeonhole_on_path K P (fun w _ => hP_bij.2 w) (fun w _ => hP_bij.2 w) hsum_ge10
              let c : Fin 10 → W := fun t => if t.1 ≤ i.1 then P.f ⟨i.1 - t.1, by omega⟩ else P.f ⟨t.1, by omega⟩
              exact hK_empty.false ⟨by decide, c, fun a b hab => by
                dsimp only [c] at hab; split_ifs at hab with ha hb hb <;>
                  (have h := congrArg Fin.val (P.inj hab); dsimp at h; first | exact Fin.ext (by omega) | omega),
                fun t => by
                  by_cases ht1 : t.1 < i.1
                  · have ha : t.1 ≤ i.1 := by omega
                    have hmod : (t.1 + 1) % 10 = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
                    have hb : (t.1 + 1) % 10 ≤ i.1 := by rw [hmod]; omega
                    dsimp only [c]; rw [if_pos ha, if_pos hb]
                    have := (P.adj ⟨i.1 - t.1 - 1, by omega⟩).symm
                    convert this using 2 <;> (apply Fin.ext; simp [hmod]; omega)
                  · by_cases ht2 : t.1 = i.1
                    · have ha : t.1 ≤ i.1 := by omega
                      have hmod : (t.1 + 1) % 10 = i.1 + 1 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
                      have hb : ¬ ((t.1 + 1) % 10 ≤ i.1) := by rw [hmod]; omega
                      dsimp only [c]; rw [if_pos ha, if_neg hb]
                      convert h0i using 2; apply Fin.ext; simp [ht2]; apply Fin.ext; simp [hmod]
                    · by_cases ht3 : t.1 < 9
                      · have ha : ¬ (t.1 ≤ i.1) := by omega
                        have hmod : (t.1 + 1) % 10 = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
                        have hb : ¬ ((t.1 + 1) % 10 ≤ i.1) := by rw [hmod]; omega
                        dsimp only [c]; rw [if_neg ha, if_neg hb]
                        have := P.adj ⟨t.1, ht3⟩
                        convert this using 2 <;> (apply Fin.ext; simp [hmod])
                      · have htk : t.1 = 9 := by omega
                        have ha : ¬ (t.1 ≤ i.1) := by omega
                        have hmod : (t.1 + 1) % 10 = 0 := by rw [htk]
                        have hb : (t.1 + 1) % 10 ≤ i.1 := by rw [hmod]; omega
                        dsimp only [c]; rw [if_neg ha, if_pos hb]
                        convert hik.symm using 2; apply Fin.ext; simp [Fin.last, htk]; apply Fin.ext; dsimp; rw [hmod]; omega⟩⟩
          have hK'_edge : K'.edgeFinset.card = K.edgeFinset.card + 1 := by
            have heq : K'.edgeFinset = insert s(u, v) K.edgeFinset := by
              ext e; induction e using Sym2.ind with
              | _ x y =>
                simp only [mem_insert, mem_edgeFinset, Sym2.eq_iff]
                exact ⟨fun h => by rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inr h; exact Or.inl (Or.inl ⟨rfl, rfl⟩); exact Or.inl (Or.inr ⟨rfl, rfl⟩),
                  fun h => by rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | h; exact Or.inr (Or.inl ⟨rfl, rfl⟩); exact Or.inr (Or.inr ⟨rfl, rfl⟩); exact Or.inl h⟩
            rw [heq, card_insert_of_notMem (fun h => hnuv (K.mem_edgeFinset.mp h))]
          have hm' : 45 - K'.edgeFinset.card < m := by have := hbound K; have := hbound K'; omega
          exact ih (45 - K'.edgeFinset.card) hm' K' (le_refl _) (fun _ _ h => Or.inl (hHK h)) hK'_empty
    obtain ⟨K, _, hHK, hK_empty, hK_closed⟩ := hmax_K (45 - H.edgeFinset.card) H (le_refl _) (fun _ _ h => h) ⟨fun C => hH_cyc ⟨C⟩⟩
    have hK_deg_ge : ∀ v : W, H.degree v ≤ K.degree v := fun v => by
      rw [← H.card_neighborFinset_eq_degree, ← K.card_neighborFinset_eq_degree]
      exact card_le_card fun t ht => (K.mem_neighborFinset v t).mpr (hHK ((H.mem_neighborFinset v t).mp ht))
    have hK4 : ∀ v : W, 4 ≤ K.degree v := fun v => (hmin4 v).trans (hK_deg_ge v)
    let A4 := Finset.univ.filter (fun v : W => K.degree v = 4)
    let B5 := Finset.univ.filter (fun v : W => K.degree v = 5)
    let B6 := Finset.univ.filter (fun v : W => 6 ≤ K.degree v)
    have hA4_sub_both : ∀ v ∈ A4, v.1 ∈ nz ∧ v.1 ∈ nu := fun v hv =>
      hdeg4_both v (by have := (mem_filter.mp hv).2; have := hK_deg_ge v; have := hmin4 v; omega)
    have hA4_le5 : A4.card ≤ 5 := by
      have himg : A4.image Subtype.val ⊆ nz := fun x hx => by
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hx; exact (hA4_sub_both v hv).1
      rw [← card_image_of_injective A4 Subtype.val_injective]; exact (card_le_card himg).trans hnz_le
    have hB6_univ : ∀ w ∈ B6, K.degree w = 9 := fun w hw => by
      have hw6 := (mem_filter.mp hw).2
      have hall : ∀ v : W, v ≠ w → K.Adj w v := fun v hvw => by
        by_contra hna; have := hK_closed w v hvw.symm hna; have := hK4 v; omega
      have heq : K.neighborFinset w = Finset.univ.erase w := eq_of_subset_of_card_le
        (fun v hv => mem_erase.mpr ⟨(K.ne_of_adj ((K.mem_neighborFinset w v).mp hv)).symm, mem_univ v⟩)
        (by exact card_le_card fun v hv => (K.mem_neighborFinset w v).mpr (hall v (mem_erase.mp hv).1))
      rw [← K.card_neighborFinset_eq_degree, heq, card_erase_of_mem (mem_univ w), card_univ, hcard10]
    have hB56_clique : ∀ x ∈ B5 ∪ B6, ∀ y ∈ B5 ∪ B6, x ≠ y → K.Adj x y := fun x hx y hy hxy => by
      have hx5 : 5 ≤ K.degree x := by
        rcases mem_union.mp hx with h | h; rw [(mem_filter.mp h).2]; exact le_trans (by omega) (mem_filter.mp h).2
      have hy5 : 5 ≤ K.degree y := by
        rcases mem_union.mp hy with h | h; rw [(mem_filter.mp h).2]; exact le_trans (by omega) (mem_filter.mp h).2
      by_contra hna; have := hK_closed x y hxy hna; omega
    have hpart_W : ∀ v : W, v ∈ A4 ∨ v ∈ B5 ∨ v ∈ B6 := fun v => by
      have := hK4 v
      by_cases h4 : K.degree v = 4; exact Or.inl (mem_filter.mpr ⟨mem_univ v, h4⟩)
      by_cases h5 : K.degree v = 5; exact Or.inr (Or.inl (mem_filter.mpr ⟨mem_univ v, h5⟩))
      exact Or.inr (Or.inr (mem_filter.mpr ⟨mem_univ v, by omega⟩))
    have hB56_sum : A4.card + B5.card + B6.card = 10 := by
      have h1 : Disjoint A4 (B5 ∪ B6) := Finset.disjoint_left.mpr fun v h1 h2 => by
        have hv4 := (mem_filter.mp h1).2
        rcases mem_union.mp h2 with h | h <;> have := (mem_filter.mp h).2 <;> omega
      have h2 : Disjoint B5 B6 := Finset.disjoint_left.mpr fun v h1 h2 => by
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hun : A4 ∪ (B5 ∪ B6) = Finset.univ := by ext v; simp only [mem_union, mem_univ, iff_true]; exact hpart_W v
      have hc := card_union_of_disjoint h1; rw [card_union_of_disjoint h2, hun, card_univ, hcard10] at hc; omega
    have hB6_le4 : B6.card ≤ 4 := by
      by_contra hge5
      obtain ⟨S5, hS5_sub, hS5_card⟩ := Finset.exists_subset_card_eq (by omega : 5 ≤ B6.card)
      let R5 := Finset.univ \ S5
      have hR5_card : R5.card = 5 := by
        rw [card_sdiff, inter_eq_left.mpr (subset_univ _), card_univ, hcard10, hS5_card]
      let L1 := S5.toList; let L2 := R5.toList
      have hL1 : L1.length = 5 := by simp [L1, hS5_card]
      have hL2 : L2.length = 5 := by simp [L2, hR5_card]
      let f : Fin 10 → W := fun i => if i.1 % 2 = 0 then L1[i.1 / 2]'(by omega) else L2[i.1 / 2]'(by omega)
      have hfinj : Function.Injective f := fun a b hab => by
        have ha := a.2; have hb := b.2
        by_cases ha0 : a.1 % 2 = 0 <;> by_cases hb0 : b.1 % 2 = 0
        · dsimp only [f] at hab; rw [if_pos ha0, if_pos hb0] at hab
          have h := (List.nodup_iff_injective_getElem.mp (Finset.nodup_toList S5)) (a₁ := ⟨a.1 / 2, by rw [Finset.length_toList, hS5_card]; omega⟩) (a₂ := ⟨b.1 / 2, by rw [Finset.length_toList, hS5_card]; omega⟩) hab
          have h1 := congrArg Fin.val h; dsimp at h1; exact Fin.ext (by omega)
        · exfalso; dsimp only [f] at hab; rw [if_pos ha0, if_neg hb0] at hab
          have hm1 : L1[a.1 / 2]'(by omega) ∈ S5 := Finset.mem_toList.mp (List.getElem_mem _)
          have hm2 : L2[b.1 / 2]'(by omega) ∈ R5 := Finset.mem_toList.mp (List.getElem_mem _)
          exact (mem_sdiff.mp (hab ▸ hm2)).2 hm1
        · exfalso; dsimp only [f] at hab; rw [if_neg ha0, if_pos hb0] at hab
          have hm1 : L2[a.1 / 2]'(by omega) ∈ R5 := Finset.mem_toList.mp (List.getElem_mem _)
          have hm2 : L1[b.1 / 2]'(by omega) ∈ S5 := Finset.mem_toList.mp (List.getElem_mem _)
          exact (mem_sdiff.mp hm1).2 (hab ▸ hm2)
        · dsimp only [f] at hab; rw [if_neg ha0, if_neg hb0] at hab
          have h := (List.nodup_iff_injective_getElem.mp (Finset.nodup_toList R5)) (a₁ := ⟨a.1 / 2, by rw [Finset.length_toList, hR5_card]; omega⟩) (a₂ := ⟨b.1 / 2, by rw [Finset.length_toList, hR5_card]; omega⟩) hab
          have h1 := congrArg Fin.val h; dsimp at h1; exact Fin.ext (by omega)
      have hall_univ : ∀ w ∈ B6, ∀ v : W, v ≠ w → K.Adj w v := fun w hw v hvw => by
        have h1 := hB6_univ w hw
        have hall : K.neighborFinset w = Finset.univ.erase w := eq_of_subset_of_card_le
          (fun t ht => mem_erase.mpr ⟨(K.ne_of_adj ((K.mem_neighborFinset w t).mp ht)).symm, mem_univ t⟩)
          (by rw [card_erase_of_mem (mem_univ w), card_univ, hcard10, K.card_neighborFinset_eq_degree, h1])
        exact (K.mem_neighborFinset w v).mp (hall ▸ mem_erase.mpr ⟨hvw, mem_univ v⟩)
      exact hK_empty.false ⟨by decide, f, hfinj, fun i => by
        let j : Fin 10 := ⟨(i.1 + 1) % 10, Nat.mod_lt _ (by omega)⟩
        have hij : i ≠ j := fun h => by have := congrArg Fin.val h; dsimp [j] at this; have := i.2; omega
        have hne : f i ≠ f j := fun h => hij (hfinj h)
        by_cases hi0 : i.1 % 2 = 0
        · have hw : f i ∈ B6 := hS5_sub (Finset.mem_toList.mp (by dsimp only [f]; rw [if_pos hi0]; exact List.getElem_mem _))
          exact hall_univ (f i) hw (f j) hne.symm
        · have hj0 : j.1 % 2 = 0 := by dsimp [j]; have := i.2; omega
          have hw : f j ∈ B6 := hS5_sub (Finset.mem_toList.mp (by dsimp only [f]; rw [if_pos hj0]; exact List.getElem_mem _))
          exact (hall_univ (f j) hw (f i) hne).symm⟩
    have hA4_ge4 : 4 ≤ A4.card := by
      by_contra hlt4
      let B := Finset.univ \ A4
      have hB_eq : B = B5 ∪ B6 := by
        ext v; simp only [B, mem_sdiff, mem_univ, true_and, mem_union]; constructor
        · intro h; rcases hpart_W v with h1 | h2 | h3; exact absurd h1 h; exact Or.inl h2; exact Or.inr h3
        · intro h h1; have := (mem_filter.mp h1).2; rcases h with h | h <;> have := (mem_filter.mp h).2 <;> omega
      have hB_clique : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → K.Adj x y := fun x hx y hy => hB56_clique x (hB_eq ▸ hx) y (hB_eq ▸ hy)
      have hA_deg4 : ∀ a ∈ A4, K.degree a = 4 := fun a ha => (mem_filter.mp ha).2
      have hA_degB : ∀ a ∈ A4, (K.neighborFinset a ∩ B).card + (K.neighborFinset a ∩ A4).card = 4 := fun a ha => by
        have hdisj : Disjoint (K.neighborFinset a ∩ B) (K.neighborFinset a ∩ A4) :=
          Finset.disjoint_left.mpr fun t h1 h2 => (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
        have hun : (K.neighborFinset a ∩ B) ∪ (K.neighborFinset a ∩ A4) = K.neighborFinset a := by
          ext t; simp only [mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
          exact ⟨fun h => h.elim And.left And.left, fun h => by by_cases hmem : t ∈ A4; exact Or.inr ⟨h, hmem⟩; exact Or.inl ⟨h, mem_sdiff.mpr ⟨mem_univ t, hmem⟩⟩⟩
        have h1 := card_union_of_disjoint hdisj
        rw [hun, K.card_neighborFinset_eq_degree, hA_deg4 a ha] at h1; exact h1.symm
      have hcyc_list10 : ∀ (L : List W) (hlen : L.length = 10), L.Nodup →
          (∀ i : Fin 10, K.Adj (L[i.1]'(by have := i.2; omega)) (L[(i.1 + 1) % 10]'(by have := i.2; omega))) →
          False := fun L hlen hnd hadj => hK_empty.false ⟨by decide, fun i => L[i.1]'(by omega),
        fun a b hab => Fin.ext (by have hget := List.nodup_iff_injective_getElem.mp hnd; have hb' : (fun i : Fin L.length => L[i]) ⟨a.1, by omega⟩ = (fun i : Fin L.length => L[i]) ⟨b.1, by omega⟩ := hab; simpa using congrArg Fin.val (hget hb')),
        hadj⟩
      have hcyc_pref10 : ∀ (P : List W), 2 ≤ P.length → P.length ≤ 9 → P.Nodup →
          (∀ i : ℕ, (hi : i + 1 < P.length) → K.Adj (P[i]'(by omega)) (P[i + 1]'(by omega))) →
          ∀ (b0 : W), b0 ∈ B → b0 ∉ P → (∀ h0 : 0 < P.length, K.Adj b0 (P[0]'h0)) →
          (∀ hl : P.length - 1 < P.length, P[P.length - 1]'hl ∈ B) →
          ∀ (B' : Finset W), B' ⊆ B → (∀ b ∈ B', b ≠ b0 ∧ b ∉ P) → P.length + B'.card + 1 = 10 →
          False := by
        intro P hP2 hP9 hPnd hPadj b0 hb0B hb0nP hb0_P0 hPlast_B B' hB'sub hB'disj hlen
        let T : List W := B'.toList ++ [b0]
        let Clist : List W := P ++ T
        have hT_len : T.length = B'.card + 1 := by simp [T]
        have hT_nd : T.Nodup := List.nodup_append.mpr ⟨Finset.nodup_toList B', List.nodup_singleton b0,
          fun x hx y hy hxy => by rw [List.mem_singleton] at hy; subst hy; exact (hB'disj x (Finset.mem_toList.mp hx)).1 hxy⟩
        have hC_len : Clist.length = 10 := by simp only [Clist, List.length_append, hT_len]; omega
        have hC_nd : Clist.Nodup := List.nodup_append.mpr ⟨hPnd, hT_nd, fun x hx y hy hxy => by
          subst hxy; simp only [T, List.mem_append, List.mem_singleton] at hy
          rcases hy with h1 | rfl; exact (hB'disj x (Finset.mem_toList.mp h1)).2 hx; exact hb0nP hx⟩
        have hT_memB : ∀ t ∈ T, t ∈ B := fun t ht => by
          simp only [T, List.mem_append, List.mem_singleton] at ht
          rcases ht with h1 | rfl; exact hB'sub (Finset.mem_toList.mp h1); exact hb0B
        refine hcyc_list10 Clist hC_len hC_nd fun i => ?_
        have hi := i.2
        by_cases h1 : i.1 + 1 < P.length
        · have hmod : (i.1 + 1) % 10 = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [Clist, hmod, List.getElem_append_left (by omega : i.1 < P.length), List.getElem_append_left h1]
          exact hPadj i.1 h1
        · by_cases h2 : i.1 = P.length - 1
          · have hmod : (i.1 + 1) % 10 = P.length := by rw [Nat.mod_eq_of_lt (by omega)]; omega
            simp only [Clist, hmod, List.getElem_append_left (by omega : i.1 < P.length),
              List.getElem_append_right (le_refl P.length), Nat.sub_self]
            have hmem1 : Clist[i.1]'(by omega) ∈ B := by
              simp only [Clist, List.getElem_append_left (by omega : i.1 < P.length)]
              have heq : P[i.1]'(by omega) = P[P.length - 1]'(by omega) := by simp [h2]
              exact heq ▸ hPlast_B (by omega)
            have hmem2 : Clist[P.length]'(by omega) ∈ B := by
              simp only [Clist, List.getElem_append_right (le_refl P.length), Nat.sub_self]
              exact hT_memB _ (List.getElem_mem _)
            have hne : Clist[i.1]'(by omega) ≠ Clist[P.length]'(by omega) := fun h => by
              have := (List.nodup_iff_injective_getElem.mp hC_nd) (a₁ := ⟨i.1, by omega⟩) (a₂ := ⟨P.length, by omega⟩) h
              simp at this; omega
            have hres := hB_clique _ hmem1 _ hmem2 hne
            simp only [Clist, List.getElem_append_left (by omega : i.1 < P.length),
              List.getElem_append_right (le_refl P.length), Nat.sub_self] at hres
            exact hres
          · by_cases h3 : i.1 < 9
            · have hge : P.length ≤ i.1 := by omega
              have hmod : (i.1 + 1) % 10 = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
              simp only [Clist, hmod, List.getElem_append_right hge, List.getElem_append_right (by omega : P.length ≤ i.1 + 1)]
              have hmem1 : T[i.1 - P.length]'(by omega) ∈ B := hT_memB _ (List.getElem_mem _)
              have hmem2 : T[i.1 + 1 - P.length]'(by omega) ∈ B := hT_memB _ (List.getElem_mem _)
              have hne : T[i.1 - P.length]'(by omega) ≠ T[i.1 + 1 - P.length]'(by omega) := fun h => by
                have := (List.nodup_iff_injective_getElem.mp hT_nd) (a₁ := ⟨i.1 - P.length, by omega⟩) (a₂ := ⟨i.1 + 1 - P.length, by omega⟩) h
                simp at this; omega
              exact hB_clique _ hmem1 _ hmem2 hne
            · have hi9 : i.1 = 9 := by omega
              have hmod : (i.1 + 1) % 10 = 0 := by rw [hi9]
              simp only [Clist, hmod, List.getElem_append_left (by omega : 0 < P.length),
                List.getElem_append_right (by omega : P.length ≤ i.1)]
              have hlast : T[i.1 - P.length]'(by omega) = b0 := by
                have hidx : i.1 - P.length = B'.toList.length := by rw [Finset.length_toList]; omega
                simp only [T, hidx, List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
              rw [hlast]; exact hb0_P0 (by omega)
      have hA_cases : A4.card = 0 ∨ A4.card = 1 ∨ A4.card = 2 ∨ A4.card = 3 := by omega
      rcases hA_cases with hA0 | hA1 | hA2 | hA3
      · have h5 : ∀ v : W, 5 ≤ K.degree v := fun v => by
          have hne : K.degree v ≠ 4 := fun h => by
            have : v ∈ A4 := mem_filter.mpr ⟨mem_univ v, h⟩
            rw [card_eq_zero.mp hA0] at this; exact notMem_empty v this
          have := hK4 v; omega
        have ⟨C⟩ := exists_hamCycle_of_ore K (by omega) (fun u v _ _ => by have := h5 u; have := h5 v; omega)
        exact hK_empty.false (hcard10 ▸ C)
      · obtain ⟨a, ha⟩ := card_eq_one.mp hA1
        have haA : a ∈ A4 := ha ▸ mem_singleton_self a
        have hB9 : B.card = 9 := by
          have := card_sdiff_add_card_inter Finset.univ A4
          rw [univ_inter, card_univ, hcard10, hA1] at this; dsimp only [B]; omega
        have hdegBa : (K.neighborFinset a ∩ B).card = 4 := by
          have h1 := hA_degB a haA
          have h2 : K.neighborFinset a ∩ A4 = ∅ := eq_empty_iff_forall_notMem.mpr fun t ht => by
            have hta := (mem_inter.mp ht).2; rw [ha, mem_singleton] at hta; exact K.irrefl (hta ▸ (K.mem_neighborFinset a t).mp (mem_inter.mp ht).1)
          rw [h2, card_empty] at h1; omega
        obtain ⟨b0, hb0, b1, hb1, hb01⟩ := one_lt_card.mp (by omega : 1 < (K.neighborFinset a ∩ B).card)
        have hb0B := (mem_inter.mp hb0).2; have hb1B := (mem_inter.mp hb1).2
        have hab0 : a ≠ b0 := fun h => (mem_sdiff.mp hb0B).2 (h ▸ haA)
        have hab1 : a ≠ b1 := fun h => (mem_sdiff.mp hb1B).2 (h ▸ haA)
        exact hcyc_pref10 [a, b1] (by simp) (by simp) (by simp [hab1])
          (fun i hi => by have hi0 : i = 0 := (by simp at hi; omega); subst hi0; exact (K.mem_neighborFinset a b1).mp (mem_inter.mp hb1).1)
          b0 hb0B (by simp [hab0.symm, hb01]) (fun _ => ((K.mem_neighborFinset a b0).mp (mem_inter.mp hb0).1).symm)
          (fun _ => hb1B) ((B.erase b0).erase b1) ((erase_subset _ _).trans (erase_subset _ _))
          (fun b hb => ⟨(mem_erase.mp (erase_subset _ _ hb)).1, by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
            exact ⟨fun h => (mem_sdiff.mp (erase_subset _ _ (erase_subset _ _ hb))).2 (h ▸ haA), (mem_erase.mp hb).1⟩⟩)
          (by rw [card_erase_of_mem (mem_erase.mpr ⟨hb01.symm, hb1B⟩), card_erase_of_mem hb0B, hB9]; simp)
      · obtain ⟨a1, ha1, a2, ha2, ha12⟩ := one_lt_card.mp (by omega : 1 < A4.card)
        have hA_eq : A4 = {a1, a2} := (eq_of_subset_of_card_le (insert_subset ha1 (singleton_subset_iff.mpr ha2))
          (by rw [card_pair ha12, hA2])).symm
        have hB8 : B.card = 8 := by
          have := card_sdiff_add_card_inter Finset.univ A4
          rw [univ_inter, card_univ, hcard10, hA2] at this; dsimp only [B]; omega
        have hneB : ∀ x ∈ B, x ≠ a1 ∧ x ≠ a2 := fun x hx =>
          ⟨fun h => (mem_sdiff.mp hx).2 (h ▸ ha1), fun h => (mem_sdiff.mp hx).2 (h ▸ ha2)⟩
        by_cases hadj12 : K.Adj a1 a2
        · have hdegB1 : 3 ≤ (K.neighborFinset a1 ∩ B).card := by
            have := hA_degB a1 ha1
            have h2 : (K.neighborFinset a1 ∩ A4).card ≤ 1 := (card_le_card fun t ht => by
              have := mem_inter.mp ht; rw [hA_eq] at this; rcases mem_insert.mp this.2 with h1' | h'
              exact absurd ((K.mem_neighborFinset a1 t).mp this.1) (fun h => K.irrefl (h1' ▸ h)); exact h').trans (by rw [card_singleton])
            omega
          have hdegB2 : 3 ≤ (K.neighborFinset a2 ∩ B).card := by
            have := hA_degB a2 ha2
            have h2 : (K.neighborFinset a2 ∩ A4).card ≤ 1 := (card_le_card fun t ht => by
              have := mem_inter.mp ht; rw [hA_eq] at this; rcases mem_insert.mp this.2 with h1' | h'
              exact mem_singleton.mpr h1'; exact absurd ((K.mem_neighborFinset a2 t).mp this.1) (fun h => K.irrefl ((mem_singleton.mp h') ▸ h))).trans (by rw [card_singleton])
            omega
          obtain ⟨b0, hb0⟩ := card_pos.mp (by omega : 0 < (K.neighborFinset a1 ∩ B).card)
          have hb0B := (mem_inter.mp hb0).2
          obtain ⟨b1, hb1⟩ := card_pos.mp (by
            by_cases hm : b0 ∈ K.neighborFinset a2 ∩ B; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega :
            0 < ((K.neighborFinset a2 ∩ B).erase b0).card)
          have hb1B := (mem_inter.mp (mem_erase.mp hb1).2).2; have hb01 : b0 ≠ b1 := (mem_erase.mp hb1).1.symm
          exact hcyc_pref10 [a1, a2, b1] (by simp) (by simp)
            (by simp [ha12, (hneB b1 hb1B).1.symm, (hneB b1 hb1B).2.symm])
            (fun i hi => by
              have : i = 0 ∨ i = 1 := by simp at hi; omega
              rcases this with rfl | rfl; exact hadj12
              exact (K.mem_neighborFinset a2 b1).mp (mem_inter.mp (mem_erase.mp hb1).2).1)
            b0 hb0B (by simp [(hneB b0 hb0B).1, (hneB b0 hb0B).2, hb01])
            (fun _ => ((K.mem_neighborFinset a1 b0).mp (mem_inter.mp hb0).1).symm)
            (fun _ => hb1B) ((B.erase b0).erase b1) ((erase_subset _ _).trans (erase_subset _ _))
            (fun b hb => ⟨(mem_erase.mp (erase_subset _ _ hb)).1, by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
              have hbB := erase_subset _ _ (erase_subset _ _ hb)
              exact ⟨(hneB b hbB).1, (hneB b hbB).2, (mem_erase.mp hb).1⟩⟩)
            (by rw [card_erase_of_mem (mem_erase.mpr ⟨hb01.symm, hb1B⟩), card_erase_of_mem hb0B, hB8]; simp)
        · have hdegB1 : (K.neighborFinset a1 ∩ B).card = 4 := by
            have := hA_degB a1 ha1
            have h2 : K.neighborFinset a1 ∩ A4 = ∅ := eq_empty_iff_forall_notMem.mpr fun t ht => by
              have hta := (mem_inter.mp ht).2; rw [hA_eq] at hta; rcases mem_insert.mp hta with h1' | h'
              exact K.irrefl (h1' ▸ (K.mem_neighborFinset a1 t).mp (mem_inter.mp ht).1)
              exact hadj12 ((mem_singleton.mp h') ▸ (K.mem_neighborFinset a1 t).mp (mem_inter.mp ht).1)
            rw [h2, card_empty] at this; omega
          have hdegB2 : (K.neighborFinset a2 ∩ B).card = 4 := by
            have := hA_degB a2 ha2
            have h2 : K.neighborFinset a2 ∩ A4 = ∅ := eq_empty_iff_forall_notMem.mpr fun t ht => by
              have hta := (mem_inter.mp ht).2; rw [hA_eq] at hta; rcases mem_insert.mp hta with h1' | h'
              exact hadj12 (h1' ▸ (K.mem_neighborFinset a2 t).mp (mem_inter.mp ht).1).symm
              exact K.irrefl ((mem_singleton.mp h') ▸ (K.mem_neighborFinset a2 t).mp (mem_inter.mp ht).1)
            rw [h2, card_empty] at this; omega
          obtain ⟨b2, hb2, b3, hb3, hb23⟩ := one_lt_card.mp (by omega : 1 < (K.neighborFinset a2 ∩ B).card)
          have hb2B := (mem_inter.mp hb2).2; have hb3B := (mem_inter.mp hb3).2
          let S1 := ((K.neighborFinset a1 ∩ B).erase b2).erase b3
          have hS1_ge2 : 2 ≤ S1.card := by
            have h1' : 3 ≤ ((K.neighborFinset a1 ∩ B).erase b2).card := by
              by_cases hm : b2 ∈ K.neighborFinset a1 ∩ B; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
            dsimp only [S1]; by_cases hm : b3 ∈ (K.neighborFinset a1 ∩ B).erase b2; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
          obtain ⟨b0, hb0, b1, hb1, hb01⟩ := one_lt_card.mp (by omega : 1 < S1.card)
          have hb0_1 := (mem_erase.mp (mem_erase.mp hb0).2).2; have hb1_1 := (mem_erase.mp (mem_erase.mp hb1).2).2
          have hb0B := (mem_inter.mp hb0_1).2; have hb1B := (mem_inter.mp hb1_1).2
          have hb02 : b0 ≠ b2 := (mem_erase.mp (mem_erase.mp hb0).2).1; have hb03 : b0 ≠ b3 := (mem_erase.mp hb0).1
          have hb12 : b1 ≠ b2 := (mem_erase.mp (mem_erase.mp hb1).2).1; have hb13 : b1 ≠ b3 := (mem_erase.mp hb1).1
          exact hcyc_pref10 [a1, b1, b2, a2, b3] (by simp) (by simp)
            (by simp [(hneB b1 hb1B).1.symm, (hneB b2 hb2B).1.symm, ha12, (hneB b3 hb3B).1.symm,
              hb12, (hneB b1 hb1B).2, hb13, (hneB b2 hb2B).2, hb23, (hneB b3 hb3B).2.symm])
            (fun i hi => by
              have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp at hi; omega
              rcases this with rfl | rfl | rfl | rfl
              · exact (K.mem_neighborFinset a1 b1).mp (mem_inter.mp hb1_1).1
              · exact hB_clique b1 hb1B b2 hb2B hb12
              · exact ((K.mem_neighborFinset a2 b2).mp (mem_inter.mp hb2).1).symm
              · exact (K.mem_neighborFinset a2 b3).mp (mem_inter.mp hb3).1)
            b0 hb0B (by simp [(hneB b0 hb0B).1, hb01, hb02, (hneB b0 hb0B).2, hb03])
            (fun _ => ((K.mem_neighborFinset a1 b0).mp (mem_inter.mp hb0_1).1).symm)
            (fun _ => hb3B) ((((B.erase b0).erase b1).erase b2).erase b3)
            ((erase_subset _ _).trans ((erase_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _))))
            (fun b hb => ⟨(mem_erase.mp (erase_subset _ _ (erase_subset _ _ (erase_subset _ _ hb)))).1, by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
              have hbB := erase_subset _ _ (erase_subset _ _ (erase_subset _ _ (erase_subset _ _ hb)))
              exact ⟨(hneB b hbB).1, (mem_erase.mp (erase_subset _ _ (erase_subset _ _ hb))).1,
                (mem_erase.mp (erase_subset _ _ hb)).1, (hneB b hbB).2, (mem_erase.mp hb).1⟩⟩)
            (by rw [card_erase_of_mem (mem_erase.mpr ⟨hb23.symm, mem_erase.mpr ⟨hb13.symm, mem_erase.mpr ⟨hb03.symm, hb3B⟩⟩⟩),
              card_erase_of_mem (mem_erase.mpr ⟨hb12.symm, mem_erase.mpr ⟨hb02.symm, hb2B⟩⟩),
              card_erase_of_mem (mem_erase.mpr ⟨hb01.symm, hb1B⟩), card_erase_of_mem hb0B, hB8]; simp)
      · obtain ⟨a1, ha1⟩ := card_pos.mp (by omega : 0 < A4.card)
        obtain ⟨a2, ha2', a3, ha3', ha23⟩ := one_lt_card.mp (by rw [card_erase_of_mem ha1, hA3]; omega : 1 < (A4.erase a1).card)
        have ha2 := (mem_erase.mp ha2').2; have ha3 := (mem_erase.mp ha3').2
        have ha12 : a1 ≠ a2 := (mem_erase.mp ha2').1.symm; have ha13 : a1 ≠ a3 := (mem_erase.mp ha3').1.symm
        have hA_eq : A4 = {a1, a2, a3} := (eq_of_subset_of_card_le (insert_subset ha1 (insert_subset ha2 (singleton_subset_iff.mpr ha3)))
          (by rw [card_insert_of_notMem, card_pair ha23, hA3]; simp [ha12, ha13])).symm
        have hB7 : B.card = 7 := by
          have := card_sdiff_add_card_inter Finset.univ A4
          rw [univ_inter, card_univ, hcard10, hA3] at this; dsimp only [B]; omega
        have hdegB_ge2 : ∀ a ∈ A4, 2 ≤ (K.neighborFinset a ∩ B).card := fun a ha => by
          have := hA_degB a ha
          have h2 : (K.neighborFinset a ∩ A4).card ≤ 2 := (card_le_card fun t ht =>
            mem_erase.mpr ⟨(K.ne_of_adj ((K.mem_neighborFinset a t).mp (mem_inter.mp ht).1)).symm, (mem_inter.mp ht).2⟩).trans
            (by rw [card_erase_of_mem ha, hA3])
          omega
        have hP3 : ∀ x y z, x ∈ A4 → y ∈ A4 → z ∈ A4 → x ≠ y → x ≠ z → y ≠ z →
            A4 = {x, y, z} → K.Adj x y → K.Adj y z → False := by
          intro x y z hx hy hz hxy hxz hyz _ h1 h2
          obtain ⟨b0, hb0⟩ := card_pos.mp (by have := hdegB_ge2 x hx; omega : 0 < (K.neighborFinset x ∩ B).card)
          have hb0B := (mem_inter.mp hb0).2
          obtain ⟨b1, hb1⟩ := card_pos.mp (by
            have := hdegB_ge2 z hz
            by_cases hm : b0 ∈ K.neighborFinset z ∩ B; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega :
            0 < ((K.neighborFinset z ∩ B).erase b0).card)
          have hb1B := (mem_inter.mp (mem_erase.mp hb1).2).2; have hb01 : b0 ≠ b1 := (mem_erase.mp hb1).1.symm
          have hne_xyz : ∀ b ∈ B, b ≠ x ∧ b ≠ y ∧ b ≠ z := fun b hb =>
            ⟨fun h => (mem_sdiff.mp hb).2 (h ▸ hx), fun h => (mem_sdiff.mp hb).2 (h ▸ hy), fun h => (mem_sdiff.mp hb).2 (h ▸ hz)⟩
          exact hcyc_pref10 [x, y, z, b1] (by simp) (by simp)
            (by simp [hxy, hxz, (hne_xyz b1 hb1B).1.symm, hyz, (hne_xyz b1 hb1B).2.1.symm, (hne_xyz b1 hb1B).2.2.symm])
            (fun i hi => by
              have : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
              rcases this with rfl | rfl | rfl; exact h1; exact h2
              exact (K.mem_neighborFinset z b1).mp (mem_inter.mp (mem_erase.mp hb1).2).1)
            b0 hb0B (by simp [(hne_xyz b0 hb0B).1, (hne_xyz b0 hb0B).2.1, (hne_xyz b0 hb0B).2.2, hb01])
            (fun _ => ((K.mem_neighborFinset x b0).mp (mem_inter.mp hb0).1).symm)
            (fun _ => hb1B) ((B.erase b0).erase b1) ((erase_subset _ _).trans (erase_subset _ _))
            (fun b hb => ⟨(mem_erase.mp (erase_subset _ _ hb)).1, by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
              have hbB := erase_subset _ _ (erase_subset _ _ hb)
              exact ⟨(hne_xyz b hbB).1, (hne_xyz b hbB).2.1, (hne_xyz b hbB).2.2, (mem_erase.mp hb).1⟩⟩)
            (by rw [card_erase_of_mem (mem_erase.mpr ⟨hb01.symm, hb1B⟩), card_erase_of_mem hb0B, hB7]; simp)
        have hK21 : ∀ x y z, x ∈ A4 → y ∈ A4 → z ∈ A4 → x ≠ y → x ≠ z → y ≠ z →
            A4 = {x, y, z} → K.Adj x y → ¬ K.Adj x z → ¬ K.Adj y z → False := by
          intro x y z hx hy hz hxy hxz hyz hAx h1 hnxz hnyz
          have hdegBx : 3 ≤ (K.neighborFinset x ∩ B).card := by
            have := hA_degB x hx
            have h2 : (K.neighborFinset x ∩ A4).card ≤ 1 := (card_le_card fun t ht => by
              have := mem_inter.mp ht; rw [hAx] at this; rcases mem_insert.mp this.2 with h1' | h'
              exact absurd ((K.mem_neighborFinset x t).mp this.1) (fun h => K.irrefl (h1' ▸ h))
              rcases mem_insert.mp h' with rfl | h''; exact mem_singleton_self _
              rw [mem_singleton.mp h''] at this; exact absurd ((K.mem_neighborFinset x z).mp this.1) hnxz).trans (by rw [card_singleton])
            omega
          have hdegBy : 3 ≤ (K.neighborFinset y ∩ B).card := by
            have := hA_degB y hy
            have h2 : (K.neighborFinset y ∩ A4).card ≤ 1 := (card_le_card fun t ht => by
              have := mem_inter.mp ht; rw [hAx] at this; rcases mem_insert.mp this.2 with rfl | h'
              exact mem_singleton_self _
              rcases mem_insert.mp h' with h2' | h''; exact absurd ((K.mem_neighborFinset y t).mp this.1) (fun h => K.irrefl (h2' ▸ h))
              rw [mem_singleton.mp h''] at this; exact absurd ((K.mem_neighborFinset y z).mp this.1) hnyz).trans (by rw [card_singleton])
            omega
          have hdegBz : (K.neighborFinset z ∩ B).card = 4 := by
            have := hA_degB z hz
            have h2 : K.neighborFinset z ∩ A4 = ∅ := eq_empty_iff_forall_notMem.mpr fun t ht => by
              have hta := (mem_inter.mp ht).2; rw [hAx] at hta; rcases mem_insert.mp hta with h1' | h'
              exact hnxz (h1' ▸ (K.mem_neighborFinset z t).mp (mem_inter.mp ht).1).symm
              rcases mem_insert.mp h' with h2' | h''; exact hnyz (h2' ▸ (K.mem_neighborFinset z t).mp (mem_inter.mp ht).1).symm
              exact K.irrefl ((mem_singleton.mp h'') ▸ (K.mem_neighborFinset z t).mp (mem_inter.mp ht).1)
            rw [h2, card_empty] at this; omega
          obtain ⟨b0, hb0⟩ := card_pos.mp (by omega : 0 < (K.neighborFinset x ∩ B).card)
          have hb0B := (mem_inter.mp hb0).2
          obtain ⟨b1, hb1⟩ := card_pos.mp (by
            by_cases hm : b0 ∈ K.neighborFinset y ∩ B; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega :
            0 < ((K.neighborFinset y ∩ B).erase b0).card)
          have hb1B := (mem_inter.mp (mem_erase.mp hb1).2).2; have hb01 : b0 ≠ b1 := (mem_erase.mp hb1).1.symm
          let Sz := ((K.neighborFinset z ∩ B).erase b0).erase b1
          have hSz_ge2 : 2 ≤ Sz.card := by
            have h1' : 3 ≤ ((K.neighborFinset z ∩ B).erase b0).card := by
              by_cases hm : b0 ∈ K.neighborFinset z ∩ B; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
            dsimp only [Sz]; by_cases hm : b1 ∈ (K.neighborFinset z ∩ B).erase b0; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
          obtain ⟨b2, hb2, b3, hb3, hb23⟩ := one_lt_card.mp (by omega : 1 < Sz.card)
          have hb2_z := (mem_erase.mp (mem_erase.mp hb2).2).2; have hb3_z := (mem_erase.mp (mem_erase.mp hb3).2).2
          have hb2B := (mem_inter.mp hb2_z).2; have hb3B := (mem_inter.mp hb3_z).2
          have hb02 : b0 ≠ b2 := (mem_erase.mp (mem_erase.mp hb2).2).1.symm; have hb12 : b1 ≠ b2 := (mem_erase.mp hb2).1.symm
          have hb03 : b0 ≠ b3 := (mem_erase.mp (mem_erase.mp hb3).2).1.symm; have hb13 : b1 ≠ b3 := (mem_erase.mp hb3).1.symm
          have hne_xyz : ∀ b ∈ B, b ≠ x ∧ b ≠ y ∧ b ≠ z := fun b hb =>
            ⟨fun h => (mem_sdiff.mp hb).2 (h ▸ hx), fun h => (mem_sdiff.mp hb).2 (h ▸ hy), fun h => (mem_sdiff.mp hb).2 (h ▸ hz)⟩
          exact hcyc_pref10 [x, y, b1, b2, z, b3] (by simp) (by simp)
            (by simp [hxy, (hne_xyz b1 hb1B).1.symm, (hne_xyz b2 hb2B).1.symm, hxz, (hne_xyz b3 hb3B).1.symm,
              (hne_xyz b1 hb1B).2.1.symm, (hne_xyz b2 hb2B).2.1.symm, hyz, (hne_xyz b3 hb3B).2.1.symm,
              hb12, (hne_xyz b1 hb1B).2.2, hb13, (hne_xyz b2 hb2B).2.2, hb23, (hne_xyz b3 hb3B).2.2.symm])
            (fun i hi => by
              have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by simp at hi; omega
              rcases this with rfl | rfl | rfl | rfl | rfl; exact h1
              exact (K.mem_neighborFinset y b1).mp (mem_inter.mp (mem_erase.mp hb1).2).1
              exact hB_clique b1 hb1B b2 hb2B hb12
              exact ((K.mem_neighborFinset z b2).mp (mem_inter.mp hb2_z).1).symm
              exact (K.mem_neighborFinset z b3).mp (mem_inter.mp hb3_z).1)
            b0 hb0B (by simp [(hne_xyz b0 hb0B).1, (hne_xyz b0 hb0B).2.1, hb01, hb02, (hne_xyz b0 hb0B).2.2, hb03])
            (fun _ => ((K.mem_neighborFinset x b0).mp (mem_inter.mp hb0).1).symm)
            (fun _ => hb3B) ((((B.erase b0).erase b1).erase b2).erase b3)
            ((erase_subset _ _).trans ((erase_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _))))
            (fun b hb => ⟨(mem_erase.mp (erase_subset _ _ (erase_subset _ _ (erase_subset _ _ hb)))).1, by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
              have hbB := erase_subset _ _ (erase_subset _ _ (erase_subset _ _ (erase_subset _ _ hb)))
              exact ⟨(hne_xyz b hbB).1, (hne_xyz b hbB).2.1, (mem_erase.mp (erase_subset _ _ (erase_subset _ _ hb))).1,
                (mem_erase.mp (erase_subset _ _ hb)).1, (hne_xyz b hbB).2.2, (mem_erase.mp hb).1⟩⟩)
            (by rw [card_erase_of_mem (mem_erase.mpr ⟨hb23.symm, mem_erase.mpr ⟨hb13.symm, mem_erase.mpr ⟨hb03.symm, hb3B⟩⟩⟩),
              card_erase_of_mem (mem_erase.mpr ⟨hb12.symm, mem_erase.mpr ⟨hb02.symm, hb2B⟩⟩),
              card_erase_of_mem (mem_erase.mpr ⟨hb01.symm, hb1B⟩), card_erase_of_mem hb0B, hB7]; simp)
        by_cases h12 : K.Adj a1 a2
        · by_cases h23 : K.Adj a2 a3; exact hP3 a1 a2 a3 ha1 ha2 ha3 ha12 ha13 ha23 hA_eq h12 h23
          by_cases h13 : K.Adj a1 a3; exact hP3 a2 a1 a3 ha2 ha1 ha3 ha12.symm ha23 ha13 (by rw [hA_eq]; ext t; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]) h12.symm h13
          exact hK21 a1 a2 a3 ha1 ha2 ha3 ha12 ha13 ha23 hA_eq h12 h13 h23
        · by_cases h23 : K.Adj a2 a3
          · by_cases h13 : K.Adj a1 a3; exact hP3 a1 a3 a2 ha1 ha3 ha2 ha13 ha12 ha23.symm (by rw [hA_eq]; ext t; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]) h13 h23.symm
            exact hK21 a2 a3 a1 ha2 ha3 ha1 ha23 ha12.symm ha13.symm (by rw [hA_eq]; ext t; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]) h23 (fun h => h12 h.symm) (fun h => h13 h.symm)
          · by_cases h13 : K.Adj a1 a3
            · exact hK21 a1 a3 a2 ha1 ha3 ha2 ha13 ha12 ha23.symm (by rw [hA_eq]; ext t; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]) h13 h12 (fun h => h23 h.symm)
            · have hI3_aux : ∀ x y z, x ∈ A4 → y ∈ A4 → z ∈ A4 → x ≠ y → x ≠ z → y ≠ z →
                  (K.neighborFinset x ∩ B).card = 4 → (K.neighborFinset y ∩ B).card = 4 → (K.neighborFinset z ∩ B).card = 4 →
                  ∀ b1 b2 : W, b1 ∈ (K.neighborFinset x ∩ B) ∩ (K.neighborFinset y ∩ B) →
                    b2 ∈ (K.neighborFinset y ∩ B) ∩ (K.neighborFinset z ∩ B) → b1 ≠ b2 → False := by
                intro x y z hx hy hz hxy hxz hyz hdx hdy hdz b1 b2 hb1 hb2 hb12
                have hb1_x := (mem_inter.mp hb1).1; have hb1_y := (mem_inter.mp hb1).2; have hb1B := (mem_inter.mp hb1_x).2
                have hb2_y := (mem_inter.mp hb2).1; have hb2_z := (mem_inter.mp hb2).2; have hb2B := (mem_inter.mp hb2_y).2
                let Sx := ((K.neighborFinset x ∩ B).erase b1).erase b2
                have hSx_ge2 : 2 ≤ Sx.card := by
                  have h1' : 3 ≤ ((K.neighborFinset x ∩ B).erase b1).card := by rw [card_erase_of_mem hb1_x]; omega
                  dsimp only [Sx]; by_cases hm : b2 ∈ (K.neighborFinset x ∩ B).erase b1
                  · rw [card_erase_of_mem hm]; omega
                  · rw [erase_eq_of_notMem hm]; omega
                obtain ⟨b0, hb0⟩ := card_pos.mp (by omega : 0 < Sx.card)
                have hb0_x := (mem_erase.mp (mem_erase.mp hb0).2).2; have hb0B := (mem_inter.mp hb0_x).2
                have hb01 : b0 ≠ b1 := (mem_erase.mp (mem_erase.mp hb0).2).1; have hb02 : b0 ≠ b2 := (mem_erase.mp hb0).1
                let Sz := (((K.neighborFinset z ∩ B).erase b0).erase b1).erase b2
                have hSz_ge1 : 1 ≤ Sz.card := by
                  have h1' : 3 ≤ ((K.neighborFinset z ∩ B).erase b0).card := by
                    by_cases hm : b0 ∈ K.neighborFinset z ∩ B; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
                  have h2' : 2 ≤ (((K.neighborFinset z ∩ B).erase b0).erase b1).card := by
                    by_cases hm : b1 ∈ (K.neighborFinset z ∩ B).erase b0; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
                  rw [card_erase_of_mem (mem_erase.mpr ⟨hb12.symm, mem_erase.mpr ⟨hb02.symm, hb2_z⟩⟩)]; omega
                obtain ⟨b3, hb3⟩ := card_pos.mp hSz_ge1
                have hb3_z := (mem_erase.mp (mem_erase.mp (mem_erase.mp hb3).2).2).2; have hb3B := (mem_inter.mp hb3_z).2
                have hb03 : b0 ≠ b3 := (mem_erase.mp (mem_erase.mp (mem_erase.mp hb3).2).2).1.symm
                have hb13 : b1 ≠ b3 := (mem_erase.mp (mem_erase.mp hb3).2).1.symm; have hb23 : b2 ≠ b3 := (mem_erase.mp hb3).1.symm
                have hne_xyz : ∀ b ∈ B, b ≠ x ∧ b ≠ y ∧ b ≠ z := fun b hb =>
                  ⟨fun h => (mem_sdiff.mp hb).2 (h ▸ hx), fun h => (mem_sdiff.mp hb).2 (h ▸ hy), fun h => (mem_sdiff.mp hb).2 (h ▸ hz)⟩
                exact hcyc_pref10 [x, b1, y, b2, z, b3] (by simp) (by simp)
                  (by simp [(hne_xyz b1 hb1B).1.symm, hxy, (hne_xyz b2 hb2B).1.symm, hxz, (hne_xyz b3 hb3B).1.symm,
                    (hne_xyz b1 hb1B).2.1, (hne_xyz b1 hb1B).2.1.symm, hb12, (hne_xyz b1 hb1B).2.2, hb13,
                    (hne_xyz b2 hb2B).2.1.symm, hyz, (hne_xyz b3 hb3B).2.1.symm,
                    (hne_xyz b2 hb2B).2.2, hb23, (hne_xyz b3 hb3B).2.2.symm])
                  (fun i hi => by
                    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by simp at hi; omega
                    rcases this with rfl | rfl | rfl | rfl | rfl
                    · exact (K.mem_neighborFinset x b1).mp (mem_inter.mp hb1_x).1
                    · exact ((K.mem_neighborFinset y b1).mp (mem_inter.mp hb1_y).1).symm
                    · exact (K.mem_neighborFinset y b2).mp (mem_inter.mp hb2_y).1
                    · exact ((K.mem_neighborFinset z b2).mp (mem_inter.mp hb2_z).1).symm
                    · exact (K.mem_neighborFinset z b3).mp (mem_inter.mp hb3_z).1)
                  b0 hb0B (by simp [(hne_xyz b0 hb0B).1, hb01, (hne_xyz b0 hb0B).2.1, hb02, (hne_xyz b0 hb0B).2.2, hb03])
                  (fun _ => ((K.mem_neighborFinset x b0).mp (mem_inter.mp hb0_x).1).symm)
                  (fun _ => hb3B) ((((B.erase b0).erase b1).erase b2).erase b3)
                  ((erase_subset _ _).trans ((erase_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _))))
                  (fun b hb => ⟨(mem_erase.mp (erase_subset _ _ (erase_subset _ _ (erase_subset _ _ hb)))).1, by
                    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                    have hbB := erase_subset _ _ (erase_subset _ _ (erase_subset _ _ (erase_subset _ _ hb)))
                    exact ⟨(hne_xyz b hbB).1, (mem_erase.mp (erase_subset _ _ (erase_subset _ _ hb))).1,
                      (hne_xyz b hbB).2.1, (mem_erase.mp (erase_subset _ _ hb)).1, (hne_xyz b hbB).2.2, (mem_erase.mp hb).1⟩⟩)
                  (by rw [card_erase_of_mem (mem_erase.mpr ⟨hb23.symm, mem_erase.mpr ⟨hb13.symm, mem_erase.mpr ⟨hb03.symm, hb3B⟩⟩⟩),
                    card_erase_of_mem (mem_erase.mpr ⟨hb12.symm, mem_erase.mpr ⟨hb02.symm, hb2B⟩⟩),
                    card_erase_of_mem (mem_erase.mpr ⟨hb01.symm, hb1B⟩), card_erase_of_mem hb0B, hB7]; simp)
              have hdegB1 : (K.neighborFinset a1 ∩ B).card = 4 := by
                have := hA_degB a1 ha1
                have h2 : K.neighborFinset a1 ∩ A4 = ∅ := eq_empty_iff_forall_notMem.mpr fun t ht => by
                  have hta := (mem_inter.mp ht).2; rw [hA_eq] at hta; rcases mem_insert.mp hta with h1' | h'
                  exact K.irrefl (h1' ▸ (K.mem_neighborFinset a1 t).mp (mem_inter.mp ht).1)
                  rcases mem_insert.mp h' with h2' | h''; exact h12 (h2' ▸ (K.mem_neighborFinset a1 t).mp (mem_inter.mp ht).1)
                  exact h13 ((mem_singleton.mp h'') ▸ (K.mem_neighborFinset a1 t).mp (mem_inter.mp ht).1)
                rw [h2, card_empty] at this; omega
              have hdegB2 : (K.neighborFinset a2 ∩ B).card = 4 := by
                have := hA_degB a2 ha2
                have h2 : K.neighborFinset a2 ∩ A4 = ∅ := eq_empty_iff_forall_notMem.mpr fun t ht => by
                  have hta := (mem_inter.mp ht).2; rw [hA_eq] at hta; rcases mem_insert.mp hta with h1' | h'
                  exact h12 (h1' ▸ (K.mem_neighborFinset a2 t).mp (mem_inter.mp ht).1).symm
                  rcases mem_insert.mp h' with h2' | h''; exact K.irrefl (h2' ▸ (K.mem_neighborFinset a2 t).mp (mem_inter.mp ht).1)
                  exact h23 ((mem_singleton.mp h'') ▸ (K.mem_neighborFinset a2 t).mp (mem_inter.mp ht).1)
                rw [h2, card_empty] at this; omega
              have hdegB3 : (K.neighborFinset a3 ∩ B).card = 4 := by
                have := hA_degB a3 ha3
                have h2 : K.neighborFinset a3 ∩ A4 = ∅ := eq_empty_iff_forall_notMem.mpr fun t ht => by
                  have hta := (mem_inter.mp ht).2; rw [hA_eq] at hta; rcases mem_insert.mp hta with h1' | h'
                  exact h13 (h1' ▸ (K.mem_neighborFinset a3 t).mp (mem_inter.mp ht).1).symm
                  rcases mem_insert.mp h' with h2' | h''; exact h23 (h2' ▸ (K.mem_neighborFinset a3 t).mp (mem_inter.mp ht).1).symm
                  exact K.irrefl ((mem_singleton.mp h'') ▸ (K.mem_neighborFinset a3 t).mp (mem_inter.mp ht).1)
                rw [h2, card_empty] at this; omega
              have h12_ge1 : 1 ≤ ((K.neighborFinset a1 ∩ B) ∩ (K.neighborFinset a2 ∩ B)).card := by
                have h1 := card_union_add_card_inter (K.neighborFinset a1 ∩ B) (K.neighborFinset a2 ∩ B)
                have h2 := card_le_card (union_subset inter_subset_right inter_subset_right :
                  (K.neighborFinset a1 ∩ B) ∪ (K.neighborFinset a2 ∩ B) ⊆ B)
                omega
              have h23_ge1 : 1 ≤ ((K.neighborFinset a2 ∩ B) ∩ (K.neighborFinset a3 ∩ B)).card := by
                have h1 := card_union_add_card_inter (K.neighborFinset a2 ∩ B) (K.neighborFinset a3 ∩ B)
                have h2 := card_le_card (union_subset inter_subset_right inter_subset_right :
                  (K.neighborFinset a2 ∩ B) ∪ (K.neighborFinset a3 ∩ B) ⊆ B)
                omega
              obtain ⟨b1, hb1⟩ := card_pos.mp h12_ge1
              obtain ⟨b2, hb2⟩ := card_pos.mp h23_ge1
              by_cases hb12 : b1 = b2
              · have h_only_b1 : ((K.neighborFinset a2 ∩ B) ∩ (K.neighborFinset a3 ∩ B)) = {b1} := eq_of_subset_of_card_le
                  (fun t ht => by
                    by_contra hne
                    exact hI3_aux a1 a2 a3 ha1 ha2 ha3 ha12 ha13 ha23 hdegB1 hdegB2 hdegB3 b1 t hb1 ht (fun h => hne (mem_singleton.mpr h.symm)))
                  (by rw [card_singleton]; exact h23_ge1)
                have h13_sub : (K.neighborFinset a3 ∩ B).erase b1 ⊆ B \ (K.neighborFinset a2 ∩ B) := fun t ht => by
                  have ht3 := (mem_erase.mp ht).2
                  exact mem_sdiff.mpr ⟨(mem_inter.mp ht3).2, fun ht2 =>
                    (mem_erase.mp ht).1 (mem_singleton.mp (h_only_b1 ▸ mem_inter.mpr ⟨ht2, ht3⟩))⟩
                have h13_eq : (K.neighborFinset a3 ∩ B).erase b1 = B \ (K.neighborFinset a2 ∩ B) :=
                  eq_of_subset_of_card_le h13_sub (by
                    rw [card_erase_of_mem (hb12 ▸ (mem_inter.mp hb2).2),
                      card_sdiff, inter_eq_left.mpr inter_subset_right, hB7, hdegB2, hdegB3])
                have h_only_12 : ((K.neighborFinset a1 ∩ B) ∩ (K.neighborFinset a2 ∩ B)) = {b1} := eq_of_subset_of_card_le
                  (fun t ht => by
                    by_contra hne
                    exact hI3_aux a1 a2 a3 ha1 ha2 ha3 ha12 ha13 ha23 hdegB1 hdegB2 hdegB3 t b1 ht (hb12 ▸ hb2) (fun h => hne (mem_singleton.mpr h)))
                  (by rw [card_singleton]; exact h12_ge1)
                have h11_sub : (K.neighborFinset a1 ∩ B).erase b1 ⊆ B \ (K.neighborFinset a2 ∩ B) := fun t ht => by
                  have ht1 := (mem_erase.mp ht).2
                  exact mem_sdiff.mpr ⟨(mem_inter.mp ht1).2, fun ht2 =>
                    (mem_erase.mp ht).1 (mem_singleton.mp (h_only_12 ▸ mem_inter.mpr ⟨ht1, ht2⟩))⟩
                have h11_eq : (K.neighborFinset a1 ∩ B).erase b1 = B \ (K.neighborFinset a2 ∩ B) :=
                  eq_of_subset_of_card_le h11_sub (by
                    rw [card_erase_of_mem (mem_inter.mp hb1).1,
                      card_sdiff, inter_eq_left.mpr inter_subset_right, hB7, hdegB2, hdegB1])
                obtain ⟨bx, hbx⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_inter.mp hb1).1, hdegB1]; omega :
                  0 < ((K.neighborFinset a1 ∩ B).erase b1).card)
                have hbx_1 := (mem_erase.mp hbx).2
                have hbx_3 : bx ∈ K.neighborFinset a3 ∩ B := erase_subset _ _ (h13_eq.symm ▸ h11_eq ▸ hbx)
                exact hI3_aux a2 a1 a3 ha2 ha1 ha3 ha12.symm ha23 ha13 hdegB2 hdegB1 hdegB3
                  b1 bx (mem_inter.mpr ⟨(mem_inter.mp hb1).2, (mem_inter.mp hb1).1⟩)
                  (mem_inter.mpr ⟨hbx_1, hbx_3⟩) (mem_erase.mp hbx).1.symm
              · exact hI3_aux a1 a2 a3 ha1 ha2 ha3 ha12 ha13 ha23 hdegB1 hdegB2 hdegB3 b1 b2 hb1 hb2 hb12
    -- Now 4 <= A4.card <= 5 and B6.card <= 4!
    -- Show B6 is nonempty:
    have hB6_ne : B6.Nonempty := by
      by_contra h0; rw [not_nonempty_iff_eq_empty] at h0
      have hB6_0 : B6.card = 0 := by rw [h0, card_empty]
      have hB5_56 : B5.card = 5 ∨ B5.card = 6 := by omega
      rcases hB5_56 with h5 | h6
      · have hA5 : A4.card = 5 := by omega
        -- Every b ∈ B5 has 4 neighbors in B5 (all others), so 1 neighbor in A4 in K!
        have hb_degA1 : ∀ b ∈ B5, (K.neighborFinset b ∩ A4).card = 1 := fun b hb => by
          have hsub_B : B5.erase b ⊆ K.neighborFinset b ∩ B5 := fun t ht =>
            mem_inter.mpr ⟨(K.mem_neighborFinset b t).mpr (hB56_clique b (mem_union_left _ hb) t (mem_union_left _ (mem_erase.mp ht).2) (mem_erase.mp ht).1.symm),
              (mem_erase.mp ht).2⟩
          have hB5_4 : 4 ≤ (K.neighborFinset b ∩ B5).card := by have h := Finset.card_le_card hsub_B; rw [card_erase_of_mem hb, h5] at h; omega
          have hdisj : Disjoint (K.neighborFinset b ∩ B5) (K.neighborFinset b ∩ A4) :=
            Finset.disjoint_left.mpr fun t h1 h2 => by
              have := (mem_filter.mp (mem_inter.mp h1).2).2; have := (mem_filter.mp (mem_inter.mp h2).2).2; omega
          have hun : (K.neighborFinset b ∩ B5) ∪ (K.neighborFinset b ∩ A4) = K.neighborFinset b := by
            ext t; simp only [mem_union, mem_inter]; constructor
            · intro h; rcases h with h | h <;> exact h.1
            · intro h; rcases hpart_W t with h1 | h2 | h3
              · exact Or.inr ⟨h, h1⟩
              · exact Or.inl ⟨h, h2⟩
              · rw [h0] at h3; exact absurd h3 (notMem_empty _)
          have hc := card_union_of_disjoint hdisj
          rw [hun, K.card_neighborFinset_eq_degree, (mem_filter.mp hb).2] at hc
          have hle_B : (K.neighborFinset b ∩ B5).card ≤ 4 := (card_le_card fun t ht =>
            mem_erase.mpr ⟨(K.ne_of_adj ((K.mem_neighborFinset b t).mp (mem_inter.mp ht).1)).symm, (mem_inter.mp ht).2⟩).trans
            (by rw [card_erase_of_mem hb, h5])
          omega
        have hsum_AB : ∑ a ∈ A4, (K.neighborFinset a ∩ B5).card = ∑ b ∈ B5, (K.neighborFinset b ∩ A4).card :=
          card_bipartite_eq_s6 K A4 B5
        have hsum_B5 : ∑ b ∈ B5, (K.neighborFinset b ∩ A4).card = 5 := by
          calc _ = ∑ _b ∈ B5, 1 := sum_congr rfl hb_degA1
            _ = 5 := by simp [h5]
        have hsum_A4 : ∑ a ∈ A4, (K.neighborFinset a ∩ A4).card + ∑ a ∈ A4, (K.neighborFinset a ∩ B5).card = 20 := by
          rw [← sum_add_distrib]
          calc _ = ∑ a ∈ A4, 4 := sum_congr rfl fun a ha => by
                have hdisj : Disjoint (K.neighborFinset a ∩ A4) (K.neighborFinset a ∩ B5) :=
                  Finset.disjoint_left.mpr fun t h1 h2 => by
                    have := (mem_filter.mp (mem_inter.mp h1).2).2; have := (mem_filter.mp (mem_inter.mp h2).2).2; omega
                have hun : (K.neighborFinset a ∩ A4) ∪ (K.neighborFinset a ∩ B5) = K.neighborFinset a := by
                  ext t; simp only [mem_union, mem_inter]; constructor
                  · intro h; rcases h with h | h <;> exact h.1
                  · intro h; rcases hpart_W t with h1 | h2 | h3
                    · exact Or.inl ⟨h, h1⟩
                    · exact Or.inr ⟨h, h2⟩
                    · rw [h0] at h3; exact absurd h3 (notMem_empty _)
                rw [← card_union_of_disjoint hdisj, hun, K.card_neighborFinset_eq_degree, (mem_filter.mp ha).2]
            _ = 20 := by simp [hA5]
        have heven : Even (∑ a ∈ A4, (K.neighborFinset a ∩ A4).card) := by
          -- Handshaking on K.induce A4!
          let HA := K.induce (A4 : Set W)
          have hsum_eq : ∑ a ∈ A4, (K.neighborFinset a ∩ A4).card = ∑ a : (A4 : Set W), HA.degree a := by
            rw [← Finset.sum_coe_sort A4]
            refine sum_congr rfl fun a _ => ?_
            rw [← HA.card_neighborFinset_eq_degree]
            symm; refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
            · intro w hw; exact mem_inter.mpr ⟨(K.mem_neighborFinset a.1 w.1).mpr ((HA.mem_neighborFinset a w).mp hw), w.2⟩
            · intro w1 _ w2 _ h; exact Subtype.ext h
            · intro w hw; exact ⟨⟨w, (mem_inter.mp hw).2⟩, (HA.mem_neighborFinset a ⟨w, (mem_inter.mp hw).2⟩).mpr
                ((K.mem_neighborFinset a.1 w).mp (mem_inter.mp hw).1), rfl⟩
          rw [hsum_eq, HA.sum_degrees_eq_twice_card_edges]; exact ⟨HA.edgeFinset.card, by ring⟩
        obtain ⟨k, hk⟩ := heven; omega
      · -- B5.card = 6, A4.card = 4: every b ∈ B5 has 5 neighbors in B5, 0 in A4 -> disconnected H!
        have hb_noA : ∀ b ∈ B5, ∀ a ∈ A4, ¬ H.Adj b a := fun b hb a ha hba => by
          have hsub_B : B5.erase b ⊆ K.neighborFinset b ∩ B5 := fun t ht =>
            mem_inter.mpr ⟨(K.mem_neighborFinset b t).mpr (hB56_clique b (mem_union_left _ hb) t (mem_union_left _ (mem_erase.mp ht).2) (mem_erase.mp ht).1.symm),
              (mem_erase.mp ht).2⟩
          have hB5_5 : 5 ≤ (K.neighborFinset b ∩ B5).card := by have h := Finset.card_le_card hsub_B; rw [card_erase_of_mem hb, h6] at h; omega
          have haK : a ∈ K.neighborFinset b := (K.mem_neighborFinset b a).mpr (hHK hba)
          have hne : a ∉ B5 := fun h => by have := (mem_filter.mp ha).2; have := (mem_filter.mp h).2; omega
          have hle := card_le_card (insert_subset haK (inter_subset_left : K.neighborFinset b ∩ B5 ⊆ K.neighborFinset b))
          rw [card_insert_of_notMem (fun h => hne (mem_inter.mp h).2), K.card_neighborFinset_eq_degree, (mem_filter.mp hb).2] at hle
          omega
        obtain ⟨a0, ha0⟩ := card_pos.mp (by omega : 0 < A4.card)
        obtain ⟨b0, hb0⟩ := card_pos.mp (by omega : 0 < B5.card)
        have ha0C : a0.1 ∈ C := a0.2; have hb0C : b0.1 ∈ C := b0.2
        let S_A := A4.image Subtype.val
        have hS_sub : S_A ⊆ C := fun x hx => by obtain ⟨v, _, rfl⟩ := mem_image.mp hx; exact v.2
        have hb0nS : b0.1 ∉ S_A := fun h => by
          obtain ⟨v, hv, heq⟩ := mem_image.mp h
          have heqv : v = b0 := Subtype.ext heq; rw [heqv] at hv
          have := (mem_filter.mp hv).2; have := (mem_filter.mp hb0).2; omega
        obtain ⟨y, hyS, x, hxC, hxnS, hyx⟩ :=
          exists_edge_leaving_sub_s6 G C S_A hCconn hS_sub (mem_image_of_mem Subtype.val ha0) hb0C hb0nS
        obtain ⟨yv, hyvA, rfl⟩ := mem_image.mp hyS
        let xv : W := ⟨x, hxC⟩
        have hxv_nA : xv ∉ A4 := fun h => hxnS (mem_image_of_mem Subtype.val h)
        rcases hpart_W xv with h1 | h2 | h3
        · exact absurd h1 hxv_nA
        · exact hb_noA xv h2 yv hyvA (by change G.Adj x yv.1; exact hyx.symm)
        · rw [h0] at h3; exact absurd h3 (notMem_empty _)
    obtain ⟨w, hwB6⟩ := hB6_ne
    have hA4_in_H_N : ∀ a ∈ A4, ∀ w' ∈ B6, H.Adj a w' := fun a ha w' hw' => by
      have ha4 : H.degree a = 4 := by have := hmin4 a; have := hK_deg_ge a; have := (mem_filter.mp ha).2; omega
      have heq : H.neighborFinset a = K.neighborFinset a := eq_of_subset_of_card_le
        (fun t ht => (K.mem_neighborFinset a t).mpr (hHK ((H.mem_neighborFinset a t).mp ht)))
        (by rw [H.card_neighborFinset_eq_degree, K.card_neighborFinset_eq_degree, ha4, (mem_filter.mp ha).2])
      have hne : w' ≠ a := fun h => by have := (mem_filter.mp (h ▸ hw')).2; have := (mem_filter.mp ha).2; omega
      have hwK : w' ∈ K.neighborFinset a := (K.mem_neighborFinset a w').mpr
        (by have := hB6_univ w' hw'; have hall : K.neighborFinset w' = Finset.univ.erase w' := eq_of_subset_of_card_le
              (fun t ht => mem_erase.mpr ⟨(K.ne_of_adj ((K.mem_neighborFinset w' t).mp ht)).symm, mem_univ t⟩)
              (by rw [card_erase_of_mem (mem_univ w'), card_univ, hcard10, K.card_neighborFinset_eq_degree, this])
            exact ((K.mem_neighborFinset w' a).mp (hall ▸ mem_erase.mpr ⟨hne.symm, mem_univ a⟩)).symm)
      exact (H.mem_neighborFinset a w').mp (heq ▸ hwK)
    obtain ⟨a0, ha0⟩ := card_pos.mp (by omega : 0 < A4.card)
    have ha0_both := hA4_sub_both a0 ha0
    have ha0w : G.Adj a0.1 w.1 := hA4_in_H_N a0 ha0 w hwB6
    by_cases hB5_ne : B5.Nonempty
    · obtain ⟨b, hbB5⟩ := hB5_ne
      by_cases hA4_5 : A4.card = 5
      · have hB5_deg5 : H.degree b = 5 := by
          have hb_nA : b.1 ∉ nz := fun h => by
            have himg : A4.image Subtype.val = nz := eq_of_subset_of_card_le
              (fun x hx => by obtain ⟨v, hv, rfl⟩ := mem_image.mp hx; exact (hA4_sub_both v hv).1)
              (by rw [card_image_of_injective A4 Subtype.val_injective, hA4_5]; exact hnz_le)
            exact absurd (himg ▸ h) fun hmem => by
              obtain ⟨v, hv, heq⟩ := mem_image.mp hmem
              have := Subtype.ext heq; rw [← this] at hbB5
              have := (mem_filter.mp hv).2; have := (mem_filter.mp hbB5).2; omega
          have h1 := hdegC b.1 b.2; simp only [hb_nA, ↓reduceIte] at h1
          have h2 : 5 ≤ H.degree b := by rw [hdegH b]; split_ifs at h1 <;> omega
          have h3 := hK_deg_ge b; rw [(mem_filter.mp hbB5).2] at h3; omega
        have heq_b : H.neighborFinset b = K.neighborFinset b := eq_of_subset_of_card_le
          (fun t ht => (K.mem_neighborFinset b t).mpr (hHK ((H.mem_neighborFinset b t).mp ht)))
          (by rw [H.card_neighborFinset_eq_degree, K.card_neighborFinset_eq_degree, hB5_deg5, (mem_filter.mp hbB5).2])
        have hbw : H.Adj b w := (H.mem_neighborFinset b w).mp (heq_b ▸ (K.mem_neighborFinset b w).mpr
          (hB56_clique b (mem_union_left _ hbB5) w (mem_union_right _ hwB6)
            (fun h => by rw [h] at hbB5; have := (mem_filter.mp hbB5).2; have := (mem_filter.mp hwB6).2; omega)))
        have hB56_cov : ∀ v : W, v ∈ B5 ∪ B6 → v = b ∨ G.Adj b.1 v.1 := fun v hv => by
          by_cases hvb : v = b; exact Or.inl hvb
          exact Or.inr ((H.mem_neighborFinset b v).mp (heq_b ▸ (K.mem_neighborFinset b v).mpr
            (hB56_clique b (mem_union_left _ hbB5) v hv (Ne.symm hvb))))
        have hDc : ({a0.1, w.1, b.1} : Finset V).card ≤ 3 := by
          have h1 := card_insert_le a0.1 ({w.1, b.1} : Finset V); have h2 := card_insert_le w.1 ({b.1} : Finset V); simp at h2; omega
        have hDconn : IsConnectedSet G ({a0.1, w.1, b.1} : Finset V) := by
          have h' := isConnectedSet_insert_of_adj G (isConnectedSet_pair_s6 G ha0w) (mem_insert_of_mem (mem_singleton_self _)) (by change G.Adj b.1 w.1; exact hbw)
          convert h' using 1; ext t; simp only [mem_insert, mem_singleton]; tauto
        refine ⟨{a0.1, w.1, b.1}, insert_subset a0.2 (insert_subset w.2 (singleton_subset_iff.mpr b.2)),
          hDc, hDconn, ⟨a0.1, mem_inter.mpr ⟨by simp, ha0_both.1⟩⟩, ⟨a0.1, mem_inter.mpr ⟨by simp, ha0_both.2⟩⟩, fun v hvC => ?_⟩
        rcases hpart_W ⟨v, hvC⟩ with hA | hB | hB
        · by_cases hve : (⟨v, hvC⟩ : W) = a0; have hve' : v = a0.1 := Subtype.ext_iff.mp hve; exact Or.inl (by simp [hve'])
          exact Or.inr ⟨w.1, by simp, (hA4_in_H_N ⟨v, hvC⟩ hA w hwB6).symm⟩
        · rcases hB56_cov ⟨v, hvC⟩ (mem_union_left _ hB) with hvb | hadj
          · have hvb' : v = b.1 := Subtype.ext_iff.mp hvb; exact Or.inl (by simp [hvb'])
          · exact Or.inr ⟨b.1, by simp, hadj⟩
        · rcases hB56_cov ⟨v, hvC⟩ (mem_union_right _ hB) with hvb | hadj
          · have hvb' : v = b.1 := Subtype.ext_iff.mp hvb; exact Or.inl (by simp [hvb'])
          · exact Or.inr ⟨b.1, by simp, hadj⟩
      · have hA4_4 : A4.card = 4 := by omega
        have hB56_6 : (B5 ∪ B6).card = 6 := by
          have hdisj : Disjoint B5 B6 := Finset.disjoint_left.mpr fun t h1 h2 => by
            have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
          rw [card_union_of_disjoint hdisj]; omega
        have hb_noA : ∀ x ∈ B5, ∀ a ∈ A4, ¬ H.Adj x a := fun x hx a ha hxa => by
          have hsub_B : (B5 ∪ B6).erase x ⊆ K.neighborFinset x ∩ (B5 ∪ B6) := fun t ht =>
            mem_inter.mpr ⟨(K.mem_neighborFinset x t).mpr (hB56_clique x (mem_union_left _ hx) t (mem_erase.mp ht).2 (mem_erase.mp ht).1.symm),
              (mem_erase.mp ht).2⟩
          have h5 : 5 ≤ (K.neighborFinset x ∩ (B5 ∪ B6)).card := by
            have h := Finset.card_le_card hsub_B; rw [card_erase_of_mem (mem_union_left _ hx), hB56_6] at h; omega
          have haK : a ∈ K.neighborFinset x := (K.mem_neighborFinset x a).mpr (hHK hxa)
          have hne : a ∉ B5 ∪ B6 := fun h => by
            have := (mem_filter.mp ha).2; rcases mem_union.mp h with h | h <;> have := (mem_filter.mp h).2 <;> omega
          have hle := card_le_card (insert_subset haK (inter_subset_left : K.neighborFinset x ∩ (B5 ∪ B6) ⊆ K.neighborFinset x))
          rw [card_insert_of_notMem (fun h => hne (mem_inter.mp h).2), K.card_neighborFinset_eq_degree, (mem_filter.mp hx).2] at hle
          omega
        let S_B5 := B5.image Subtype.val
        have hS5_sub : S_B5 ⊆ C := fun t ht => by obtain ⟨v, _, rfl⟩ := mem_image.mp ht; exact v.2
        have ha0_nS5 : a0.1 ∉ S_B5 := fun h => by
          obtain ⟨v, hv, heq⟩ := mem_image.mp h
          have heqv := Subtype.ext heq; rw [← heqv] at ha0
          have := (mem_filter.mp ha0).2; have := (mem_filter.mp hv).2; omega
        obtain ⟨x_val, hx_mem, w_val, hwC, hw_nS5, hxw⟩ :=
          exists_edge_leaving_sub_s6 G C S_B5 hCconn hS5_sub (mem_image_of_mem Subtype.val hbB5) a0.2 ha0_nS5
        obtain ⟨xv, hxvB5, rfl⟩ := mem_image.mp hx_mem
        let wv : W := ⟨w_val, hwC⟩
        have hwvB6 : wv ∈ B6 := by
          rcases hpart_W wv with h1 | h2 | h3
          · exact absurd (by change H.Adj xv wv; exact hxw) (hb_noA xv hxvB5 wv h1)
          · exact absurd (mem_image_of_mem Subtype.val h2) hw_nS5
          · exact h3
        have ha0w' : G.Adj a0.1 wv.1 := hA4_in_H_N a0 ha0 wv hwvB6
        have hDc : ({a0.1, wv.1, xv.1} : Finset V).card ≤ 3 := by
          have h1 := card_insert_le a0.1 ({wv.1, xv.1} : Finset V); have h2 := card_insert_le wv.1 ({xv.1} : Finset V); simp at h2; omega
        have hDconn : IsConnectedSet G ({a0.1, wv.1, xv.1} : Finset V) := by
          have h' := isConnectedSet_insert_of_adj G (isConnectedSet_pair_s6 G ha0w') (mem_insert_of_mem (mem_singleton_self _)) hxw
          convert h' using 1; ext t; simp only [mem_insert, mem_singleton]; tauto
        refine ⟨{a0.1, wv.1, xv.1}, insert_subset a0.2 (insert_subset wv.2 (singleton_subset_iff.mpr xv.2)),
          hDc, hDconn, ⟨a0.1, mem_inter.mpr ⟨by simp, ha0_both.1⟩⟩, ⟨a0.1, mem_inter.mpr ⟨by simp, ha0_both.2⟩⟩, fun v hvC => ?_⟩
        let yv : W := ⟨v, hvC⟩
        rcases hpart_W yv with hA | hB | hB
        · by_cases hve : yv = a0; have hve' : v = a0.1 := Subtype.ext_iff.mp hve; exact Or.inl (by simp [hve'])
          exact Or.inr ⟨wv.1, by simp, (hA4_in_H_N yv hA wv hwvB6).symm⟩
        · by_cases hyx : yv = xv; have hyx' : v = xv.1 := Subtype.ext_iff.mp hyx; exact Or.inl (by simp [hyx'])
          by_cases hadj_x : H.Adj xv yv; exact Or.inr ⟨xv.1, by simp, hadj_x⟩
          by_cases hadj_w : H.Adj wv yv; exact Or.inr ⟨wv.1, by simp, hadj_w⟩
          exfalso
          have hsub : H.neighborFinset yv ⊆ (((B5 ∪ B6).erase yv).erase xv).erase wv := fun t ht => by
            have hyt := (H.mem_neighborFinset yv t).mp ht
            have htB : t ∈ B5 ∪ B6 := by
              rcases hpart_W t with h1 | h2 | h3; exact absurd hyt (hb_noA yv hB t h1); exact mem_union_left _ h2; exact mem_union_right _ h3
            exact mem_erase.mpr ⟨fun h => hadj_w (h ▸ hyt).symm, mem_erase.mpr ⟨fun h => hadj_x (h ▸ hyt).symm,
              mem_erase.mpr ⟨(H.ne_of_adj hyt).symm, htB⟩⟩⟩
          have hwv_ne_xv : wv ≠ xv := fun h => by have := (mem_filter.mp (h ▸ hwvB6)).2; have := (mem_filter.mp hxvB5).2; omega
          have hwv_ne_yv : wv ≠ yv := fun h => by have := (mem_filter.mp (h ▸ hwvB6)).2; have := (mem_filter.mp hB).2; omega
          have h1 := card_le_card hsub
          rw [card_erase_of_mem (mem_erase.mpr ⟨hwv_ne_xv, mem_erase.mpr ⟨hwv_ne_yv, mem_union_right _ hwvB6⟩⟩),
            card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hyx, mem_union_left _ hxvB5⟩),
            card_erase_of_mem (mem_union_left _ hB), hB56_6, H.card_neighborFinset_eq_degree] at h1
          have := hmin4 yv; omega
        · exact Or.inr ⟨a0.1, by simp, hA4_in_H_N a0 ha0 yv hB⟩
    · -- B5 = ∅ -> B6.card >= 5 (since A4.card <= 5)! Contradicts hB6_le4!
      have hB5_0 : B5.card = 0 := by rw [not_nonempty_iff_eq_empty.mp hB5_ne, card_empty]
      omega


end WOWII190
