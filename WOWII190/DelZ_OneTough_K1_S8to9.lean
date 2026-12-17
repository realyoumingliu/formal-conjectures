import WOWII190.DelZ_OneTough_K1
import WOWII190.DelZ_S12_K1_D9_Extreme
import WOWII190.AlonAndDM

/-!
# `DelZ_OneTough_K1_S8to9.lean` — Complete `k = 1` closure for `s ∈ {8, 9}`, `5 ≤ Δ ≤ s - 1` (0 sorry)

Self-contained closure of the `k = 1` (`|S| = 1`) non-1-tough case at `s ∈ {8, 9}` and `5 ≤ Δ ≤ s - 1`:
- `ineq_I6_s89`: `(a1 + 1)*(a1 - 1)/(s - 2) + (a2 + 1)*(a2 - 1)/(s - 1) ≤ Δ - 4` for all
  `s ∈ {8, 9}`, `5 ≤ Δ ≤ s - 1`, `a1 + a2 = Δ - 2`, `a1 ≤ s - 5` (by `decide`).
- `ineq_I7b_s89`: vacuous (`4 ≤ a1 ≤ Δ - 5 ≤ 3`) for all `s ∈ {8, 9}`, `Δ ≤ s - 1` (by `omega`).
- `conn_dom_of_deg6` / `conn_dom_of_deg7`: universal rooted connected dominating set bounds for
  internal minimum degree `d = s - 2 ∈ {6, 7}`:
  * `|C| ≤ s + 1 ⇒ |D| ≤ 2`
  * `|C| ≤ 2s - 4 ⇒ |D| ≤ s - 5`
  * `|C| ≤ 2s - 3 ⇒ |D| ≤ s - 4`
  * `|C| ≤ 2s - 2 ⇒ |D| ≤ s - 3` or `K_{s-1} ⊔ K_{s-1}` split.
- `delZ_k1_extreme_s89`: closes the extreme regime `2s - 4 ≤ C0.card` (equivalently outside Ore's
  `C0.card ≤ 2s - 5` bound, forcing `s - 3 ≤ Δ` and `C1.card ≤ s + 1`) via a CDS of size `≤ Δ`.
- `delZ_k1_close_s89`: end-to-end `k = 1` theorem proving `IsTraceable G` for `s ∈ {8, 9}`,
  `5 ≤ Δ ≤ s - 1`. 0 sorry, 0 custom axioms, no `native_decide`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma ineq_I6_s89 {s Δ a1 a2 : ℕ} (hs : s = 8 ∨ s = 9) (hΔ5 : 5 ≤ Δ) (hΔ_sub1 : Δ ≤ s - 1)
    (hsum : a1 + a2 = Δ - 2) (ha1 : a1 ≤ s - 5) :
    (a1 + 1) * (a1 - 1) / (s - 2) + (a2 + 1) * (a2 - 1) / (s - 1) ≤ Δ - 4 := by
  rcases hs with rfl | rfl
  · have hcheck : ∀ Δ ∈ List.range' 5 3, ∀ a1 ∈ List.range' 0 4, a1 ≤ Δ - 2 →
        (a1 + 1) * (a1 - 1) / 6 + ((Δ - 2 - a1) + 1) * ((Δ - 2 - a1) - 1) / 7 ≤ Δ - 4 := by
      decide
    have h := hcheck Δ (List.mem_range'.mpr ⟨Δ - 5, by omega, by omega⟩)
      a1 (List.mem_range'.mpr ⟨a1, by omega, by omega⟩) (by omega)
    rwa [show Δ - 2 - a1 = a2 by omega] at h
  · have hcheck : ∀ Δ ∈ List.range' 5 4, ∀ a1 ∈ List.range' 0 5, a1 ≤ Δ - 2 →
        (a1 + 1) * (a1 - 1) / 7 + ((Δ - 2 - a1) + 1) * ((Δ - 2 - a1) - 1) / 8 ≤ Δ - 4 := by
      decide
    have h := hcheck Δ (List.mem_range'.mpr ⟨Δ - 5, by omega, by omega⟩)
      a1 (List.mem_range'.mpr ⟨a1, by omega, by omega⟩) (by omega)
    rwa [show Δ - 2 - a1 = a2 by omega] at h

lemma ineq_I7b_s89 {s Δ a1 d1 : ℕ} (hs : s = 8 ∨ s = 9) (hΔ_sub1 : Δ ≤ s - 1)
    (ha4 : 4 ≤ a1) (ha_hi : a1 ≤ Δ - 5) (_ : s - 1 ≤ 2 * d1) (_ : d1 ≤ s + a1) :
    (s + a1 - d1) * ((a1 - 1) * (a1 - 2) * (a1 - 3)) < (a1 - 2) * (d1 * (d1 - 1) * (d1 - 2)) := by
  omega

/-- Universal connected dominating set of `C` rooted at `w0 ∈ C` when `∀ v ∈ C, 6 ≤ |N(v) ∩ C|` (`s = 8`). -/
lemma conn_dom_of_deg6 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (w0 : V) (hw0 : w0 ∈ C)
    (hdegC : ∀ v ∈ C, 6 ≤ (G.neighborFinset v ∩ C).card) :
    (C.card ≤ 9 → ∃ D ⊆ C, w0 ∈ D ∧ D.card ≤ 2 ∧ IsConnectedSet G D ∧
        ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v) ∧
    (C.card ≤ 12 → ∃ D ⊆ C, w0 ∈ D ∧ D.card ≤ 3 ∧ IsConnectedSet G D ∧
        ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v) ∧
    (C.card ≤ 13 → ∃ D ⊆ C, w0 ∈ D ∧ D.card ≤ 4 ∧ IsConnectedSet G D ∧
        ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v) ∧
    (C.card ≤ 14 → (∃ D ⊆ C, w0 ∈ D ∧ D.card ≤ 5 ∧ IsConnectedSet G D ∧
        ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v) ∨
        ∃ x ∈ C, ∀ v ∈ C, v = w0 ∨ G.Adj w0 v ∨ v = x ∨ G.Adj x v) := by
  let N0 := G.neighborFinset w0 ∩ C
  let M0 := (C.erase w0) \ N0
  have hN0_sub : N0 ⊆ C.erase w0 := fun x hx =>
    mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset w0 x).mp (mem_inter.mp hx).1)).symm, (mem_inter.mp hx).2⟩
  have hN0_ge6 : 6 ≤ N0.card := hdegC w0 hw0
  have hM0_card : M0.card + N0.card = C.card - 1 := by
    have h1 : M0.card = (C.erase w0).card - N0.card := by dsimp only [M0]; rw [card_sdiff, inter_eq_left.mpr hN0_sub]
    have h2 : (C.erase w0).card = C.card - 1 := card_erase_of_mem hw0
    have h3 : N0.card ≤ (C.erase w0).card := card_le_card hN0_sub
    omega
  have hM0_split : ∀ b ∈ M0, 6 ≤ (G.neighborFinset b ∩ N0).card + (G.neighborFinset b ∩ M0).card := fun b hb => by
    have hbC : b ∈ C := mem_of_mem_erase (mem_sdiff.mp hb).1
    have hbw0 : ¬ G.Adj b w0 := fun h => (mem_sdiff.mp hb).2 (mem_inter.mpr ⟨(G.mem_neighborFinset w0 b).mpr h.symm, hbC⟩)
    have hsub : G.neighborFinset b ∩ C ⊆ (G.neighborFinset b ∩ N0) ∪ (G.neighborFinset b ∩ M0) := fun x hx => by
      have hxN := (mem_inter.mp hx).1; have hxC := (mem_inter.mp hx).2
      by_cases hxN0 : x ∈ N0
      · exact mem_union_left _ (mem_inter.mpr ⟨hxN, hxN0⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hxN, mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hbw0 (h ▸ (G.mem_neighborFinset b x).mp hxN), hxC⟩, hxN0⟩⟩)
    exact (hdegC b hbC).trans ((card_le_card hsub).trans (card_union_le _ _))
  have hM0_degN0 : ∀ b ∈ M0, 7 - M0.card ≤ (G.neighborFinset b ∩ N0).card := fun b hb => by
    have hsub : G.neighborFinset b ∩ M0 ⊆ M0.erase b := fun x hx =>
      mem_erase.mpr ⟨((G.mem_neighborFinset b x).mp (mem_inter.mp hx).1).ne.symm, (mem_inter.mp hx).2⟩
    have h1 := card_le_card hsub; rw [card_erase_of_mem hb] at h1
    have hpos : 1 ≤ M0.card := card_pos.mpr ⟨b, hb⟩
    have h2 := hM0_split b hb; omega
  have hwrap_star : ∀ K : Finset V, K ⊆ N0 → (∀ b ∈ M0, ∃ a ∈ K, G.Adj a b) →
      insert w0 K ⊆ C ∧ w0 ∈ insert w0 K ∧ IsConnectedSet G (insert w0 K) ∧
      ∀ v ∈ C, v ∈ insert w0 K ∨ ∃ d ∈ insert w0 K, G.Adj d v := fun K hKN hKdom => by
    have hK_adj : ∀ a ∈ K, G.Adj w0 a := fun a ha => (G.mem_neighborFinset w0 a).mp (mem_inter.mp (hKN ha)).1
    refine ⟨insert_subset hw0 (hKN.trans (hN0_sub.trans (erase_subset _ _))), mem_insert_self _ _,
      connected_star_k1 G w0 K hK_adj, fun v hvC => ?_⟩
    by_cases hvw : v = w0
    · exact Or.inl (hvw ▸ mem_insert_self _ _)
    · by_cases hvn : v ∈ N0
      · exact Or.inr ⟨w0, mem_insert_self _ _, (G.mem_neighborFinset w0 v).mp (mem_inter.mp hvn).1⟩
      · obtain ⟨a, haK, hav⟩ := hKdom v (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvw, hvC⟩, hvn⟩)
        exact Or.inr ⟨a, mem_insert_of_mem haK, hav⟩
  have hwrap_x : ∀ (x v : V) (K : Finset V), x ∈ M0 → v ∈ N0 → G.Adj v x → K ⊆ N0 →
      (∀ b ∈ M0, b ≠ x → ¬ G.Adj x b → ∃ a ∈ K, G.Adj a b) →
      insert x (insert w0 (insert v K)) ⊆ C ∧ w0 ∈ insert x (insert w0 (insert v K)) ∧
      IsConnectedSet G (insert x (insert w0 (insert v K))) ∧
      ∀ y ∈ C, y ∈ insert x (insert w0 (insert v K)) ∨ ∃ d ∈ insert x (insert w0 (insert v K)), G.Adj d y := by
    intro x v K hxM hvN hvx hKN hKdom
    have hD1_sub : insert v K ⊆ N0 := insert_subset hvN hKN
    have hD1_adj : ∀ a ∈ insert v K, G.Adj w0 a := fun a ha => (G.mem_neighborFinset w0 a).mp (mem_inter.mp (hD1_sub ha)).1
    have hD1_conn : IsConnectedSet G (insert w0 (insert v K)) := connected_star_k1 G w0 (insert v K) hD1_adj
    refine ⟨insert_subset (mem_of_mem_erase (mem_sdiff.mp hxM).1) (insert_subset hw0 (hD1_sub.trans (hN0_sub.trans (erase_subset _ _)))),
      mem_insert_of_mem (mem_insert_self _ _),
      isConnectedSet_insert_of_adj G hD1_conn (mem_insert_of_mem (mem_insert_self _ _)) hvx.symm, fun y hyC => ?_⟩
    by_cases hyx : y = x
    · exact Or.inl (hyx ▸ mem_insert_self _ _)
    · by_cases hyw : y = w0
      · exact Or.inl (hyw ▸ mem_insert_of_mem (mem_insert_self _ _))
      · by_cases hyn : y ∈ N0
        · exact Or.inr ⟨w0, mem_insert_of_mem (mem_insert_self _ _), (G.mem_neighborFinset w0 y).mp (mem_inter.mp hyn).1⟩
        · by_cases hxy : G.Adj x y
          · exact Or.inr ⟨x, mem_insert_self _ _, hxy⟩
          · obtain ⟨a, haK, hay⟩ := hKdom y (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hyw, hyC⟩, hyn⟩) hyx hxy
            exact Or.inr ⟨a, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem haK)), hay⟩
  have hpick : ∀ S : Finset V, S ⊆ M0 → (∀ b ∈ S, 1 ≤ (G.neighborFinset b ∩ N0).card) →
      ∃ K ⊆ N0, K.card ≤ S.card ∧ ∀ b ∈ S, ∃ a ∈ K, G.Adj a b := fun S => by
    induction S using Finset.induction_on with
    | empty => intro _ _; exact ⟨∅, empty_subset _, le_rfl, fun _ h => absurd h (notMem_empty _)⟩
    | @insert b S hb ih =>
      intro hsub hpos
      obtain ⟨K, hKN, hKc, hKd⟩ := ih (fun x hx => hsub (mem_insert_of_mem hx)) (fun x hx => hpos x (mem_insert_of_mem hx))
      obtain ⟨a, ha⟩ := card_pos.mp (hpos b (mem_insert_self _ _))
      refine ⟨insert a K, insert_subset (mem_inter.mp ha).2 hKN, by rw [card_insert_of_notMem hb]; have := card_insert_le a K; omega, fun x hx => ?_⟩
      rcases mem_insert.mp hx with hxb | hxS
      · rw [hxb]; exact ⟨a, mem_insert_self _ _, ((G.mem_neighborFinset b a).mp (mem_inter.mp ha).1).symm⟩
      · obtain ⟨a', ha'K, ha'x⟩ := hKd x hxS; exact ⟨a', mem_insert_of_mem ha'K, ha'x⟩
  have hDichot : ∀ (r : ℕ), (∀ b ∈ M0, 1 ≤ (G.neighborFinset b ∩ N0).card) →
      (∃ x ∈ M0, M0.card ≤ (G.neighborFinset x ∩ M0).card + (r + 1)) →
      ∃ D ⊆ C, w0 ∈ D ∧ D.card ≤ r + 3 ∧ IsConnectedSet G D ∧
        ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
    intro r hall_pos ⟨x, hxM, hxd⟩
    obtain ⟨v, hv⟩ := card_pos.mp (hall_pos x hxM)
    have hvN : v ∈ N0 := (mem_inter.mp hv).2
    have hvx : G.Adj v x := ((G.mem_neighborFinset x v).mp (mem_inter.mp hv).1).symm
    let U := (M0.erase x).filter (fun b => ¬ G.Adj x b)
    have hUc : U.card ≤ r := by
      have h1 : (M0.erase x).filter (fun b => G.Adj x b) = G.neighborFinset x ∩ M0 := by
        ext b; simp only [mem_filter, mem_erase, mem_inter, G.mem_neighborFinset]
        exact ⟨fun ⟨⟨_, hbM⟩, hxb⟩ => ⟨hxb, hbM⟩, fun ⟨hxb, hbM⟩ => ⟨⟨hxb.ne.symm, hbM⟩, hxb⟩⟩
      have h2 : U.card + ((M0.erase x).filter (fun b => G.Adj x b)).card = (M0.erase x).card := by
        dsimp only [U]; rw [add_comm, Finset.card_filter_add_card_filter_not]
      rw [h1, card_erase_of_mem hxM] at h2; omega
    obtain ⟨K, hKN, hKc, hKd⟩ := hpick U ((filter_subset _ _).trans (erase_subset _ _))
      (fun b hb => hall_pos b (mem_of_mem_erase (mem_filter.mp hb).1))
    obtain ⟨h1, h2, h3, h4⟩ := hwrap_x x v K hxM hvN hvx hKN fun b hb hbx hno => hKd b (mem_filter.mpr ⟨mem_erase.mpr ⟨hbx, hb⟩, hno⟩)
    refine ⟨insert x (insert w0 (insert v K)), h1, h2, ?_, h3, h4⟩
    have c1 := card_insert_le x (insert w0 (insert v K)); have c2 := card_insert_le w0 (insert v K); have c3 := card_insert_le v K; omega
  have h1step : ∀ (r t d : ℕ), 1 ≤ t → (∀ b ∈ M0, 1 ≤ (G.neighborFinset b ∩ N0).card) →
      (∀ b ∈ M0, d ≤ (G.neighborFinset b ∩ N0).card) →
      (t - 1) * N0.card < M0.card * d → M0.card - t ≤ r →
      ∃ D ⊆ C, w0 ∈ D ∧ D.card ≤ r + 2 ∧ IsConnectedSet G D ∧
        ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
    intro r t d ht1 hall_pos hd hlt hrem
    obtain ⟨a1, ha1N, ha1hit⟩ := exists_hit_ge G N0 M0 (d := d) (t := t - 1) hd (by rw [mul_comm d]; exact hlt)
    have ha1_eq : (M0.filter (fun b => G.Adj a1 b)).card = (G.neighborFinset a1 ∩ M0).card := by
      congr 1; ext b; simp [mem_filter, mem_inter, G.mem_neighborFinset, and_comm]
    let R := M0.filter (fun b => ¬ G.Adj a1 b)
    have hRc : R.card ≤ r := by
      have h1 : R.card + (M0.filter (fun b => G.Adj a1 b)).card = M0.card := by
        dsimp only [R]; rw [add_comm, Finset.card_filter_add_card_filter_not]
      omega
    obtain ⟨K, hKN, hKc, hKd⟩ := hpick R (filter_subset _ _) (fun b hb => hall_pos b (mem_filter.mp hb).1)
    obtain ⟨h1, h2, h3, h4⟩ := hwrap_star (insert a1 K) (insert_subset ha1N hKN) fun b hb => by
      by_cases hab : G.Adj a1 b
      · exact ⟨a1, mem_insert_self _ _, hab⟩
      · obtain ⟨a', ha'K, ha'b⟩ := hKd b (mem_filter.mpr ⟨hb, hab⟩); exact ⟨a', mem_insert_of_mem ha'K, ha'b⟩
    refine ⟨insert w0 (insert a1 K), h1, h2, ?_, h3, h4⟩
    have c1 := card_insert_le w0 (insert a1 K); have c2 := card_insert_le a1 K; omega
  refine ⟨fun hC9 => ?_, fun hC12 => ?_, fun hC13 => ?_, fun hC14 => ?_⟩
  · -- |C| ≤ 9 ⇒ |D| ≤ 2
    have hall : ∀ b ∈ M0, 1 ≤ (G.neighborFinset b ∩ N0).card := fun b hb => by have := hM0_degN0 b hb; omega
    by_cases hM1 : M0.card ≤ 1
    · obtain ⟨K, hKN, hKc, hKd⟩ := hpick M0 (Subset.refl _) hall
      obtain ⟨h1, h2, h3, h4⟩ := hwrap_star K hKN hKd
      exact ⟨insert w0 K, h1, h2, by have := card_insert_le w0 K; omega, h3, h4⟩
    · have hM2 : M0.card = 2 := by omega
      have hN6 : N0.card = 6 := by omega
      obtain ⟨D, hDC, hwD, hDc, hDconn, hDdom⟩ :=
        h1step 0 2 5 (by omega) hall (fun b hb => by have := hM0_degN0 b hb; omega) (by omega) (by omega)
      exact ⟨D, hDC, hwD, by omega, hDconn, hDdom⟩
  · -- |C| ≤ 12 ⇒ |D| ≤ 3
    have hall : ∀ b ∈ M0, 1 ≤ (G.neighborFinset b ∩ N0).card := fun b hb => by have := hM0_degN0 b hb; omega
    by_cases hM2 : M0.card ≤ 2
    · obtain ⟨K, hKN, hKc, hKd⟩ := hpick M0 (Subset.refl _) hall
      obtain ⟨h1, h2, h3, h4⟩ := hwrap_star K hKN hKd
      exact ⟨insert w0 K, h1, h2, by have := card_insert_le w0 K; omega, h3, h4⟩
    · by_cases hM3 : M0.card = 3
      · obtain ⟨D, hDC, hwD, hDc, hDconn, hDdom⟩ :=
          h1step 1 2 4 (by omega) hall (fun b hb => by have := hM0_degN0 b hb; omega) (by omega) (by omega)
        exact ⟨D, hDC, hwD, by omega, hDconn, hDdom⟩
      · by_cases hex : ∃ x ∈ M0, M0.card ≤ (G.neighborFinset x ∩ M0).card + 1
        · exact hDichot 0 hall hex
        · push Not at hex
          by_cases hM4 : M0.card = 4
          · obtain ⟨D, hDC, hwD, hDc, hDconn, hDdom⟩ :=
              h1step 1 3 4 (by omega) hall (fun b hb => by have := hM0_split b hb; have := hex b hb; omega)
                (by omega) (by omega)
            exact ⟨D, hDC, hwD, by omega, hDconn, hDdom⟩
          · -- M0.card = 5, N0.card = 6, every b ∈ M0 has deg_M0 ≤ 3 and deg_N0 ≥ 3;
            -- handshaking on 5-vertex M0 gives b0 ∈ M0 with deg_M0 ≤ 2 hence deg_N0 ≥ 4;
            -- ordered-pair double counting gives 2 + 4*6 = 26 < 30 = 6*5, so ∃ a1, a2 ∈ N0 covering all M0!
            have hM5 : M0.card = 5 := by omega
            have hN6 : N0.card = 6 := by omega
            have hdegN3 : ∀ b ∈ M0, 3 ≤ (G.neighborFinset b ∩ N0).card := fun b hb => by
              have := hM0_split b hb; have := hex b hb; omega
            have hex_b0 : ∃ b0 ∈ M0, 4 ≤ (G.neighborFinset b0 ∩ N0).card := by
              by_contra hno4; push Not at hno4
              have hdegM3 : ∀ b ∈ M0, (G.neighborFinset b ∩ M0).card = 3 := fun b hb => by
                have := hM0_split b hb; have := hex b hb; have := hno4 b hb; omega
              let H := G.induce (M0 : Set V)
              have hHdeg : ∀ u : (M0 : Set V), H.degree u = (G.neighborFinset u.1 ∩ M0).card := fun u => by
                rw [← H.card_neighborFinset_eq_degree]
                refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
                · intro w hw
                  exact mem_inter.mpr ⟨(G.mem_neighborFinset u.1 w.1).mpr ((H.mem_neighborFinset u w).mp hw), w.2⟩
                · intro w1 _ w2 _ h; exact Subtype.ext h
                · intro y hy
                  exact ⟨⟨y, (mem_inter.mp hy).2⟩, (H.mem_neighborFinset u ⟨y, (mem_inter.mp hy).2⟩).mpr
                    ((G.mem_neighborFinset u.1 y).mp (mem_inter.mp hy).1), rfl⟩
              have hsum_even : ∑ u : (M0 : Set V), H.degree u = 2 * H.edgeFinset.card :=
                H.sum_degrees_eq_twice_card_edges
              have hsum_15 : ∑ u : (M0 : Set V), H.degree u = 15 := by
                trans ∑ _u : (M0 : Set V), 3
                · exact Finset.sum_congr rfl fun u _ => (hHdeg u).trans (hdegM3 u.1 u.2)
                · simp [hM5]
              omega
            obtain ⟨b0, hb0M, hb0N4⟩ := hex_b0
            let P : Finset (V × V) := (N0 ×ˢ N0).filter (fun p => p.1 ≠ p.2)
            have hP_card : P.card = 30 := by
              have h1 : P = N0.biUnion (fun x₁ => (N0.erase x₁).image (fun x₂ => (x₁, x₂))) := by
                ext ⟨x₁, x₂⟩
                simp only [P, mem_filter, mem_product, mem_biUnion, mem_image, mem_erase, Prod.mk.injEq]
                exact ⟨fun ⟨⟨h1, h2⟩, hne⟩ => ⟨x₁, h1, x₂, ⟨hne.symm, h2⟩, rfl, rfl⟩,
                  fun ⟨a, ha, b, ⟨hne, hb⟩, h1, h2⟩ => ⟨⟨h1 ▸ ha, h2 ▸ hb⟩, h1 ▸ h2 ▸ hne.symm⟩⟩
              rw [h1, card_biUnion]
              · trans ∑ _x₁ ∈ N0, (N0.card - 1)
                · refine Finset.sum_congr rfl fun x₁ hx₁ => ?_
                  rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), card_erase_of_mem hx₁]
                · rw [sum_const, smul_eq_mul, hN6]
              · intro x _ y _ hxy
                change Disjoint _ _
                rw [Finset.disjoint_left]; intro p hp1 hp2
                obtain ⟨_, _, rfl⟩ := mem_image.mp hp1; obtain ⟨_, _, h2⟩ := mem_image.mp hp2
                exact hxy (Prod.mk.inj h2).1.symm
            have hmiss_card : ∀ b ∈ M0, (N0.filter (fun a => ¬ G.Adj a b)).card =
                N0.card - (G.neighborFinset b ∩ N0).card := fun b _ => by
              have h1 : N0.filter (fun a => G.Adj a b) = G.neighborFinset b ∩ N0 := by
                ext a; simp [mem_filter, mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
              have h2 := Finset.card_filter_add_card_filter_not (s := N0) (p := fun a => G.Adj a b)
              rw [h1] at h2; omega
            have hpair_le : ∀ b ∈ M0, (P.filter (fun p => ¬ G.Adj p.1 b ∧ ¬ G.Adj p.2 b)).card ≤
                (N0.filter (fun a => ¬ G.Adj a b)).card * ((N0.filter (fun a => ¬ G.Adj a b)).card - 1) := fun b _ => by
              let Mb := N0.filter (fun a => ¬ G.Adj a b)
              have hsub : P.filter (fun p => ¬ G.Adj p.1 b ∧ ¬ G.Adj p.2 b) ⊆
                  (Mb ×ˢ Mb).filter (fun p => p.1 ≠ p.2) := fun p hp => by
                simp only [P, Mb, mem_filter, mem_product] at hp ⊢
                exact ⟨⟨⟨hp.1.1.1, hp.2.1⟩, ⟨hp.1.1.2, hp.2.2⟩⟩, hp.1.2⟩
              have hcard : ((Mb ×ˢ Mb).filter (fun p => p.1 ≠ p.2)).card = Mb.card * (Mb.card - 1) := by
                have h1 : (Mb ×ˢ Mb).filter (fun p => p.1 ≠ p.2) =
                    Mb.biUnion (fun x₁ => (Mb.erase x₁).image (fun x₂ => (x₁, x₂))) := by
                  ext ⟨x₁, x₂⟩
                  simp only [mem_filter, mem_product, mem_biUnion, mem_image, mem_erase, Prod.mk.injEq]
                  exact ⟨fun ⟨⟨h1, h2⟩, hne⟩ => ⟨x₁, h1, x₂, ⟨hne.symm, h2⟩, rfl, rfl⟩,
                    fun ⟨a, ha, c, ⟨hne, hc⟩, h1, h2⟩ => ⟨⟨h1 ▸ ha, h2 ▸ hc⟩, h1 ▸ h2 ▸ hne.symm⟩⟩
                rw [h1, card_biUnion]
                · trans ∑ _x₁ ∈ Mb, (Mb.card - 1)
                  · refine Finset.sum_congr rfl fun x₁ hx₁ => ?_
                    rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), card_erase_of_mem hx₁]
                  · rw [sum_const, smul_eq_mul]
                · intro x _ y _ hxy
                  change Disjoint _ _
                  rw [Finset.disjoint_left]; intro p hp1 hp2
                  obtain ⟨_, _, rfl⟩ := mem_image.mp hp1; obtain ⟨_, _, h2⟩ := mem_image.mp hp2
                  exact hxy (Prod.mk.inj h2).1.symm
              exact (card_le_card hsub).trans (le_of_eq hcard)
            have hsum_lt : ∑ p ∈ P, (M0.filter (fun b => ¬ G.Adj p.1 b ∧ ¬ G.Adj p.2 b)).card < P.card := by
              have hswap : ∑ p ∈ P, (M0.filter (fun b => ¬ G.Adj p.1 b ∧ ¬ G.Adj p.2 b)).card =
                  ∑ b ∈ M0, (P.filter (fun p => ¬ G.Adj p.1 b ∧ ¬ G.Adj p.2 b)).card := by
                simp_rw [card_filter]; exact Finset.sum_comm
              rw [hswap, ← Finset.add_sum_erase _ _ hb0M]
              have hb0_le : (P.filter (fun p => ¬ G.Adj p.1 b0 ∧ ¬ G.Adj p.2 b0)).card ≤ 2 := by
                have h1 := hpair_le b0 hb0M
                have h2 : (N0.filter (fun a => ¬ G.Adj a b0)).card ≤ 2 := by rw [hmiss_card b0 hb0M]; omega
                have h3 : (N0.filter (fun a => ¬ G.Adj a b0)).card *
                    ((N0.filter (fun a => ¬ G.Adj a b0)).card - 1) ≤ 2 * 1 :=
                  Nat.mul_le_mul h2 (by omega)
                omega
              have hrest_le : ∑ b ∈ M0.erase b0, (P.filter (fun p => ¬ G.Adj p.1 b ∧ ¬ G.Adj p.2 b)).card ≤ 24 := by
                calc ∑ b ∈ M0.erase b0, (P.filter (fun p => ¬ G.Adj p.1 b ∧ ¬ G.Adj p.2 b)).card
                    ≤ ∑ _b ∈ M0.erase b0, 6 := by
                      refine Finset.sum_le_sum fun b hb => ?_
                      have hbM := mem_of_mem_erase hb
                      have h1 := hpair_le b hbM
                      have h2 : (N0.filter (fun a => ¬ G.Adj a b)).card ≤ 3 := by
                        rw [hmiss_card b hbM]; have := hdegN3 b hbM; omega
                      have h3 : (N0.filter (fun a => ¬ G.Adj a b)).card *
                          ((N0.filter (fun a => ¬ G.Adj a b)).card - 1) ≤ 3 * 2 :=
                        Nat.mul_le_mul h2 (by omega)
                      omega
                  _ = (M0.erase b0).card * 6 := by rw [sum_const, smul_eq_mul]
                  _ = 24 := by rw [card_erase_of_mem hb0M, hM5]
              omega
            have hex_p : ∃ p ∈ P, (M0.filter (fun b => ¬ G.Adj p.1 b ∧ ¬ G.Adj p.2 b)).card = 0 := by
              by_contra hall0; push Not at hall0
              have hge : P.card ≤ ∑ p ∈ P, (M0.filter (fun b => ¬ G.Adj p.1 b ∧ ¬ G.Adj p.2 b)).card := by
                calc P.card = ∑ _p ∈ P, 1 := by simp
                  _ ≤ ∑ p ∈ P, (M0.filter (fun b => ¬ G.Adj p.1 b ∧ ¬ G.Adj p.2 b)).card :=
                    Finset.sum_le_sum fun p hp => Nat.pos_of_ne_zero (hall0 p hp)
              omega
            obtain ⟨⟨a1, a2⟩, hpP, hp0⟩ := hex_p
            have ha1N : a1 ∈ N0 := (mem_product.mp (mem_filter.mp hpP).1).1
            have ha2N : a2 ∈ N0 := (mem_product.mp (mem_filter.mp hpP).1).2
            obtain ⟨h1, h2, h3, h4⟩ := hwrap_star {a1, a2} (insert_subset ha1N (singleton_subset_iff.mpr ha2N)) fun b hb => by
              by_cases h1 : G.Adj a1 b
              · exact ⟨a1, mem_insert_self _ _, h1⟩
              · by_cases h2 : G.Adj a2 b
                · exact ⟨a2, mem_insert_of_mem (mem_singleton_self _), h2⟩
                · have hmem : b ∈ M0.filter (fun b => ¬ G.Adj a1 b ∧ ¬ G.Adj a2 b) := mem_filter.mpr ⟨hb, h1, h2⟩
                  have hpos := card_pos.mpr ⟨b, hmem⟩
                  dsimp only at hp0; omega
            refine ⟨insert w0 {a1, a2}, h1, h2, ?_, h3, h4⟩
            have c1 := card_insert_le w0 ({a1, a2} : Finset V); have c2 := card_insert_le a1 ({a2} : Finset V)
            simp at c2; omega
  · -- |C| ≤ 13 ⇒ |D| ≤ 4
    have hall : ∀ b ∈ M0, 1 ≤ (G.neighborFinset b ∩ N0).card := fun b hb => by have := hM0_degN0 b hb; omega
    by_cases hM3 : M0.card ≤ 3
    · obtain ⟨K, hKN, hKc, hKd⟩ := hpick M0 (Subset.refl _) hall
      obtain ⟨h1, h2, h3, h4⟩ := hwrap_star K hKN hKd
      exact ⟨insert w0 K, h1, h2, by have := card_insert_le w0 K; omega, h3, h4⟩
    · by_cases hM4 : M0.card = 4
      · obtain ⟨D, hDC, hwD, hDc, hDconn, hDdom⟩ :=
          h1step 2 2 3 (by omega) hall (fun b hb => by have := hM0_degN0 b hb; omega) (by omega) (by omega)
        exact ⟨D, hDC, hwD, by omega, hDconn, hDdom⟩
      · by_cases hex : ∃ x ∈ M0, M0.card ≤ (G.neighborFinset x ∩ M0).card + 2
        · exact hDichot 1 hall hex
        · push Not at hex
          by_cases hM5 : M0.card = 5
          · obtain ⟨D, hDC, hwD, hDc, hDconn, hDdom⟩ :=
              h1step 2 3 4 (by omega) hall (fun b hb => by have := hM0_split b hb; have := hex b hb; omega)
                (by omega) (by omega)
            exact ⟨D, hDC, hwD, by omega, hDconn, hDdom⟩
          · -- M0.card = 6, N0.card = 6, every b ∈ M0 has deg_N0 ≥ 3 ⇒ miss ≤ 3;
            -- 6 * (3 * 2) = 36 < 2 * (6 * 5) = 60 gives (a1, a2) missing ≤ 1 vertex of M0!
            have hM6 : M0.card = 6 := by omega
            have hN6 : N0.card = 6 := by omega
            have hmiss : ∀ b ∈ M0, (N0.filter (fun a => ¬ G.Adj a b)).card ≤ 3 := fun b hb => by
              have h1 : N0.filter (fun a => G.Adj a b) = G.neighborFinset b ∩ N0 := by
                ext a; simp [mem_filter, mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
              have h2 := Finset.card_filter_add_card_filter_not (s := N0) (p := fun a => G.Adj a b)
              rw [h1] at h2
              have h3 := hM0_split b hb; have h4 := hex b hb; omega
            obtain ⟨a1, ha1N, a2, ha2N, _, hR1⟩ :=
              exists_ordered_pair_avg G N0 N0 M0 (Subset.refl N0) (r := 3) (m := 1) hmiss (by rw [hM6, hN6]; decide)
            let R := M0.filter (fun b => ¬ G.Adj a1 b ∧ ¬ G.Adj a2 b)
            obtain ⟨K, hKN, hKc, hKd⟩ := hpick R (filter_subset _ _) (fun b hb => hall b (mem_filter.mp hb).1)
            obtain ⟨h1, h2, h3, h4⟩ := hwrap_star (insert a1 (insert a2 K)) (insert_subset ha1N (insert_subset ha2N hKN)) fun b hb => by
              by_cases h1 : G.Adj a1 b
              · exact ⟨a1, mem_insert_self _ _, h1⟩
              · by_cases h2 : G.Adj a2 b
                · exact ⟨a2, mem_insert_of_mem (mem_insert_self _ _), h2⟩
                · obtain ⟨a', ha'K, ha'b⟩ := hKd b (mem_filter.mpr ⟨hb, h1, h2⟩)
                  exact ⟨a', mem_insert_of_mem (mem_insert_of_mem ha'K), ha'b⟩
            refine ⟨insert w0 (insert a1 (insert a2 K)), h1, h2, ?_, h3, h4⟩
            have c1 := card_insert_le w0 (insert a1 (insert a2 K))
            have c2 := card_insert_le a1 (insert a2 K); have c3 := card_insert_le a2 K
            change R.card ≤ 1 at hR1; omega
  · -- |C| ≤ 14 ⇒ |D| ≤ 5 or K_7 ⊔ K_7 split
    by_cases hall : ∀ b ∈ M0, 1 ≤ (G.neighborFinset b ∩ N0).card
    · refine Or.inl ?_
      by_cases hM4 : M0.card ≤ 4
      · obtain ⟨K, hKN, hKc, hKd⟩ := hpick M0 (Subset.refl _) hall
        obtain ⟨h1, h2, h3, h4⟩ := hwrap_star K hKN hKd
        exact ⟨insert w0 K, h1, h2, by have := card_insert_le w0 K; omega, h3, h4⟩
      · by_cases hex : ∃ x ∈ M0, M0.card ≤ (G.neighborFinset x ∩ M0).card + 3
        · exact hDichot 2 hall hex
        · push Not at hex
          have hM567 : M0.card = 5 ∨ M0.card = 6 ∨ M0.card = 7 := by omega
          rcases hM567 with h5 | h6 | h7
          · obtain ⟨D, hDC, hwD, hDc, hDconn, hDdom⟩ :=
              h1step 3 2 5 (by omega) hall (fun b hb => by have := hM0_split b hb; have := hex b hb; omega) (by omega) (by omega)
            exact ⟨D, hDC, hwD, by omega, hDconn, hDdom⟩
          · obtain ⟨D, hDC, hwD, hDc, hDconn, hDdom⟩ :=
              h1step 3 3 4 (by omega) hall (fun b hb => by have := hM0_split b hb; have := hex b hb; omega) (by omega) (by omega)
            exact ⟨D, hDC, hwD, by omega, hDconn, hDdom⟩
          · obtain ⟨D, hDC, hwD, hDc, hDconn, hDdom⟩ :=
              h1step 3 4 3 (by omega) hall (fun b hb => by have := hM0_split b hb; have := hex b hb; omega) (by omega) (by omega)
            exact ⟨D, hDC, hwD, by omega, hDconn, hDdom⟩
    · push Not at hall
      obtain ⟨x, hxM, hx0⟩ := hall
      have hx_sub : G.neighborFinset x ∩ M0 ⊆ M0.erase x := fun y hy =>
        mem_erase.mpr ⟨((G.mem_neighborFinset x y).mp (mem_inter.mp hy).1).ne.symm, (mem_inter.mp hy).2⟩
      have hx_degM : 6 ≤ (G.neighborFinset x ∩ M0).card := by have := hM0_split x hxM; omega
      have hM7 : M0.card = 7 := by have := card_le_card hx_sub; rw [card_erase_of_mem hxM] at this; omega
      have hx_eq : G.neighborFinset x ∩ M0 = M0.erase x := eq_of_subset_of_card_le hx_sub (by rw [card_erase_of_mem hxM]; omega)
      refine Or.inr ⟨x, mem_of_mem_erase (mem_sdiff.mp hxM).1, fun v hvC => ?_⟩
      by_cases hvw : v = w0; exact Or.inl hvw
      by_cases hvn : v ∈ N0; exact Or.inr (Or.inl ((G.mem_neighborFinset w0 v).mp (mem_inter.mp hvn).1))
      by_cases hvx : v = x; exact Or.inr (Or.inr (Or.inl hvx))
      have hvM : v ∈ M0.erase x := mem_erase.mpr ⟨hvx, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvw, hvC⟩, hvn⟩⟩
      rw [← hx_eq] at hvM
      exact Or.inr (Or.inr (Or.inr ((G.mem_neighborFinset x v).mp (mem_inter.mp hvM).1)))

/-- Universal connected dominating set of `C` rooted at `w0 ∈ C` when `∀ v ∈ C, 7 ≤ |N(v) ∩ C|` (`s = 9`). -/
lemma conn_dom_of_deg7 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (w0 : V) (hw0 : w0 ∈ C)
    (hdegC : ∀ v ∈ C, 7 ≤ (G.neighborFinset v ∩ C).card) :
    (C.card ≤ 10 → ∃ D ⊆ C, w0 ∈ D ∧ D.card ≤ 2 ∧ IsConnectedSet G D ∧
        ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v) ∧
    (C.card ≤ 14 → ∃ D ⊆ C, w0 ∈ D ∧ D.card ≤ 4 ∧ IsConnectedSet G D ∧
        ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v) ∧
    (C.card ≤ 15 → ∃ D ⊆ C, w0 ∈ D ∧ D.card ≤ 5 ∧ IsConnectedSet G D ∧
        ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v) ∧
    (C.card ≤ 16 → (∃ D ⊆ C, w0 ∈ D ∧ D.card ≤ 6 ∧ IsConnectedSet G D ∧
        ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v) ∨
        ∃ x ∈ C, ∀ v ∈ C, v = w0 ∨ G.Adj w0 v ∨ v = x ∨ G.Adj x v) := by
  let N0 := G.neighborFinset w0 ∩ C
  let M0 := (C.erase w0) \ N0
  have hN0_sub : N0 ⊆ C.erase w0 := fun x hx =>
    mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset w0 x).mp (mem_inter.mp hx).1)).symm, (mem_inter.mp hx).2⟩
  have hN0_ge7 : 7 ≤ N0.card := hdegC w0 hw0
  have hM0_card : M0.card + N0.card = C.card - 1 := by
    have h1 : M0.card = (C.erase w0).card - N0.card := by dsimp only [M0]; rw [card_sdiff, inter_eq_left.mpr hN0_sub]
    have h2 : (C.erase w0).card = C.card - 1 := card_erase_of_mem hw0
    have h3 : N0.card ≤ (C.erase w0).card := card_le_card hN0_sub
    omega
  have hM0_split : ∀ b ∈ M0, 7 ≤ (G.neighborFinset b ∩ N0).card + (G.neighborFinset b ∩ M0).card := fun b hb => by
    have hbC : b ∈ C := mem_of_mem_erase (mem_sdiff.mp hb).1
    have hbw0 : ¬ G.Adj b w0 := fun h => (mem_sdiff.mp hb).2 (mem_inter.mpr ⟨(G.mem_neighborFinset w0 b).mpr h.symm, hbC⟩)
    have hsub : G.neighborFinset b ∩ C ⊆ (G.neighborFinset b ∩ N0) ∪ (G.neighborFinset b ∩ M0) := fun x hx => by
      have hxN := (mem_inter.mp hx).1; have hxC := (mem_inter.mp hx).2
      by_cases hxN0 : x ∈ N0
      · exact mem_union_left _ (mem_inter.mpr ⟨hxN, hxN0⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hxN, mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hbw0 (h ▸ (G.mem_neighborFinset b x).mp hxN), hxC⟩, hxN0⟩⟩)
    exact (hdegC b hbC).trans ((card_le_card hsub).trans (card_union_le _ _))
  have hM0_degN0 : ∀ b ∈ M0, 8 - M0.card ≤ (G.neighborFinset b ∩ N0).card := fun b hb => by
    have hsub : G.neighborFinset b ∩ M0 ⊆ M0.erase b := fun x hx =>
      mem_erase.mpr ⟨((G.mem_neighborFinset b x).mp (mem_inter.mp hx).1).ne.symm, (mem_inter.mp hx).2⟩
    have h1 := card_le_card hsub; rw [card_erase_of_mem hb] at h1
    have hpos : 1 ≤ M0.card := card_pos.mpr ⟨b, hb⟩
    have h2 := hM0_split b hb; omega
  have hwrap_star : ∀ K : Finset V, K ⊆ N0 → (∀ b ∈ M0, ∃ a ∈ K, G.Adj a b) →
      insert w0 K ⊆ C ∧ w0 ∈ insert w0 K ∧ IsConnectedSet G (insert w0 K) ∧
      ∀ v ∈ C, v ∈ insert w0 K ∨ ∃ d ∈ insert w0 K, G.Adj d v := fun K hKN hKdom => by
    have hK_adj : ∀ a ∈ K, G.Adj w0 a := fun a ha => (G.mem_neighborFinset w0 a).mp (mem_inter.mp (hKN ha)).1
    refine ⟨insert_subset hw0 (hKN.trans (hN0_sub.trans (erase_subset _ _))), mem_insert_self _ _,
      connected_star_k1 G w0 K hK_adj, fun v hvC => ?_⟩
    by_cases hvw : v = w0
    · exact Or.inl (hvw ▸ mem_insert_self _ _)
    · by_cases hvn : v ∈ N0
      · exact Or.inr ⟨w0, mem_insert_self _ _, (G.mem_neighborFinset w0 v).mp (mem_inter.mp hvn).1⟩
      · obtain ⟨a, haK, hav⟩ := hKdom v (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvw, hvC⟩, hvn⟩)
        exact Or.inr ⟨a, mem_insert_of_mem haK, hav⟩
  have hwrap_x : ∀ (x v : V) (K : Finset V), x ∈ M0 → v ∈ N0 → G.Adj v x → K ⊆ N0 →
      (∀ b ∈ M0, b ≠ x → ¬ G.Adj x b → ∃ a ∈ K, G.Adj a b) →
      insert x (insert w0 (insert v K)) ⊆ C ∧ w0 ∈ insert x (insert w0 (insert v K)) ∧
      IsConnectedSet G (insert x (insert w0 (insert v K))) ∧
      ∀ y ∈ C, y ∈ insert x (insert w0 (insert v K)) ∨ ∃ d ∈ insert x (insert w0 (insert v K)), G.Adj d y := by
    intro x v K hxM hvN hvx hKN hKdom
    have hD1_sub : insert v K ⊆ N0 := insert_subset hvN hKN
    have hD1_adj : ∀ a ∈ insert v K, G.Adj w0 a := fun a ha => (G.mem_neighborFinset w0 a).mp (mem_inter.mp (hD1_sub ha)).1
    have hD1_conn : IsConnectedSet G (insert w0 (insert v K)) := connected_star_k1 G w0 (insert v K) hD1_adj
    refine ⟨insert_subset (mem_of_mem_erase (mem_sdiff.mp hxM).1) (insert_subset hw0 (hD1_sub.trans (hN0_sub.trans (erase_subset _ _)))),
      mem_insert_of_mem (mem_insert_self _ _),
      isConnectedSet_insert_of_adj G hD1_conn (mem_insert_of_mem (mem_insert_self _ _)) hvx.symm, fun y hyC => ?_⟩
    by_cases hyx : y = x
    · exact Or.inl (hyx ▸ mem_insert_self _ _)
    · by_cases hyw : y = w0
      · exact Or.inl (hyw ▸ mem_insert_of_mem (mem_insert_self _ _))
      · by_cases hyn : y ∈ N0
        · exact Or.inr ⟨w0, mem_insert_of_mem (mem_insert_self _ _), (G.mem_neighborFinset w0 y).mp (mem_inter.mp hyn).1⟩
        · by_cases hxy : G.Adj x y
          · exact Or.inr ⟨x, mem_insert_self _ _, hxy⟩
          · obtain ⟨a, haK, hay⟩ := hKdom y (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hyw, hyC⟩, hyn⟩) hyx hxy
            exact Or.inr ⟨a, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem haK)), hay⟩
  have hpick : ∀ S : Finset V, S ⊆ M0 → (∀ b ∈ S, 1 ≤ (G.neighborFinset b ∩ N0).card) →
      ∃ K ⊆ N0, K.card ≤ S.card ∧ ∀ b ∈ S, ∃ a ∈ K, G.Adj a b := fun S => by
    induction S using Finset.induction_on with
    | empty => intro _ _; exact ⟨∅, empty_subset _, le_rfl, fun _ h => absurd h (notMem_empty _)⟩
    | @insert b S hb ih =>
      intro hsub hpos
      obtain ⟨K, hKN, hKc, hKd⟩ := ih (fun x hx => hsub (mem_insert_of_mem hx)) (fun x hx => hpos x (mem_insert_of_mem hx))
      obtain ⟨a, ha⟩ := card_pos.mp (hpos b (mem_insert_self _ _))
      refine ⟨insert a K, insert_subset (mem_inter.mp ha).2 hKN, by rw [card_insert_of_notMem hb]; have := card_insert_le a K; omega, fun x hx => ?_⟩
      rcases mem_insert.mp hx with hxb | hxS
      · rw [hxb]; exact ⟨a, mem_insert_self _ _, ((G.mem_neighborFinset b a).mp (mem_inter.mp ha).1).symm⟩
      · obtain ⟨a', ha'K, ha'x⟩ := hKd x hxS; exact ⟨a', mem_insert_of_mem ha'K, ha'x⟩
  have hDichot : ∀ (r : ℕ), 1 ≤ r → r ≤ 3 → C.card ≤ 13 + r →
      (∀ b ∈ M0, 1 ≤ (G.neighborFinset b ∩ N0).card) →
      (∃ x ∈ M0, M0.card ≤ (G.neighborFinset x ∩ M0).card + (r + 1)) →
      ∃ D ⊆ C, w0 ∈ D ∧ D.card ≤ r + 3 ∧ IsConnectedSet G D ∧
        ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
    intro r _ _ _ hall_pos ⟨x, hxM, hxd⟩
    obtain ⟨v, hv⟩ := card_pos.mp (hall_pos x hxM)
    have hvN : v ∈ N0 := (mem_inter.mp hv).2
    have hvx : G.Adj v x := ((G.mem_neighborFinset x v).mp (mem_inter.mp hv).1).symm
    let U := (M0.erase x).filter (fun b => ¬ G.Adj x b)
    have hUc : U.card ≤ r := by
      have h1 : (M0.erase x).filter (fun b => G.Adj x b) = G.neighborFinset x ∩ M0 := by
        ext b; simp only [mem_filter, mem_erase, mem_inter, G.mem_neighborFinset]
        exact ⟨fun ⟨⟨_, hbM⟩, hxb⟩ => ⟨hxb, hbM⟩, fun ⟨hxb, hbM⟩ => ⟨⟨hxb.ne.symm, hbM⟩, hxb⟩⟩
      have h2 : U.card + ((M0.erase x).filter (fun b => G.Adj x b)).card = (M0.erase x).card := by
        dsimp only [U]; rw [add_comm, Finset.card_filter_add_card_filter_not]
      rw [h1, card_erase_of_mem hxM] at h2; omega
    obtain ⟨K, hKN, hKc, hKd⟩ := hpick U ((filter_subset _ _).trans (erase_subset _ _))
      (fun b hb => hall_pos b (mem_of_mem_erase (mem_filter.mp hb).1))
    obtain ⟨h1, h2, h3, h4⟩ := hwrap_x x v K hxM hvN hvx hKN fun b hb hbx hno => hKd b (mem_filter.mpr ⟨mem_erase.mpr ⟨hbx, hb⟩, hno⟩)
    refine ⟨insert x (insert w0 (insert v K)), h1, h2, ?_, h3, h4⟩
    have c1 := card_insert_le x (insert w0 (insert v K)); have c2 := card_insert_le w0 (insert v K); have c3 := card_insert_le v K; omega
  have h1step : ∀ (r t d : ℕ), 1 ≤ t → (∀ b ∈ M0, 1 ≤ (G.neighborFinset b ∩ N0).card) →
      (∀ b ∈ M0, d ≤ (G.neighborFinset b ∩ N0).card) →
      (t - 1) * N0.card < M0.card * d → M0.card - t ≤ r →
      ∃ D ⊆ C, w0 ∈ D ∧ D.card ≤ r + 2 ∧ IsConnectedSet G D ∧
        ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
    intro r t d ht1 hall_pos hd hlt hrem
    obtain ⟨a1, ha1N, ha1hit⟩ := exists_hit_ge G N0 M0 (d := d) (t := t - 1) hd (by rw [mul_comm d]; exact hlt)
    have ha1_eq : (M0.filter (fun b => G.Adj a1 b)).card = (G.neighborFinset a1 ∩ M0).card := by
      congr 1; ext b; simp [mem_filter, mem_inter, G.mem_neighborFinset, and_comm]
    let R := M0.filter (fun b => ¬ G.Adj a1 b)
    have hRc : R.card ≤ r := by
      have h1 : R.card + (M0.filter (fun b => G.Adj a1 b)).card = M0.card := by
        dsimp only [R]; rw [add_comm, Finset.card_filter_add_card_filter_not]
      omega
    obtain ⟨K, hKN, hKc, hKd⟩ := hpick R (filter_subset _ _) (fun b hb => hall_pos b (mem_filter.mp hb).1)
    obtain ⟨h1, h2, h3, h4⟩ := hwrap_star (insert a1 K) (insert_subset ha1N hKN) fun b hb => by
      by_cases hab : G.Adj a1 b
      · exact ⟨a1, mem_insert_self _ _, hab⟩
      · obtain ⟨a', ha'K, ha'b⟩ := hKd b (mem_filter.mpr ⟨hb, hab⟩); exact ⟨a', mem_insert_of_mem ha'K, ha'b⟩
    refine ⟨insert w0 (insert a1 K), h1, h2, ?_, h3, h4⟩
    have c1 := card_insert_le w0 (insert a1 K); have c2 := card_insert_le a1 K; omega
  have htier : ∀ (r : ℕ), 1 ≤ r → r ≤ 3 → C.card ≤ 13 + r →
      (∀ b ∈ M0, 1 ≤ (G.neighborFinset b ∩ N0).card) →
      ∃ D ⊆ C, w0 ∈ D ∧ D.card ≤ r + 3 ∧ IsConnectedSet G D ∧
        ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := fun r hr1 hr3 hCle hall_pos => by
    by_cases hMle : M0.card ≤ r + 2
    · obtain ⟨K, hKN, hKc, hKd⟩ := hpick M0 (Subset.refl _) hall_pos
      obtain ⟨h1, h2, h3, h4⟩ := hwrap_star K hKN hKd
      exact ⟨insert w0 K, h1, h2, by have := card_insert_le w0 K; omega, h3, h4⟩
    · by_cases hex : ∃ x ∈ M0, M0.card ≤ (G.neighborFinset x ∩ M0).card + (r + 1)
      · exact hDichot r hr1 hr3 hCle hall_pos hex
      · push Not at hex
        have hd_hi : ∀ b ∈ M0, 9 + r - M0.card ≤ (G.neighborFinset b ∩ N0).card := fun b hb => by
          have h1 := hM0_split b hb; have h2 := hex b hb; omega
        have hM_lo : r + 3 ≤ M0.card := by omega
        have hM_hi : M0.card ≤ r + 5 := by omega
        obtain ⟨D, hDC, hwD, hDc, hDconn, hDdom⟩ :=
          h1step (r + 1) (M0.card - (r + 1)) (9 + r - M0.card) (by omega) hall_pos hd_hi (by
            have hN_le : N0.card ≤ 12 + r - M0.card := by omega
            have hlt_aux : (M0.card - r - 2) * (12 + r - M0.card) < M0.card * (9 + r - M0.card) := by
              have hdif : M0.card - r = 3 ∨ M0.card - r = 4 ∨ M0.card - r = 5 := by omega
              rcases hdif with h3 | h4 | h5
              · have hM : M0.card = r + 3 := by omega
                rw [hM]; simp only [show r + 3 - r - 2 = 1 by omega, show 12 + r - (r + 3) = 9 by omega,
                  show 9 + r - (r + 3) = 6 by omega]; omega
              · have hM : M0.card = r + 4 := by omega
                rw [hM]; simp only [show r + 4 - r - 2 = 2 by omega, show 12 + r - (r + 4) = 8 by omega,
                  show 9 + r - (r + 4) = 5 by omega]; omega
              · have hM : M0.card = r + 5 := by omega
                rw [hM]; simp only [show r + 5 - r - 2 = 3 by omega, show 12 + r - (r + 5) = 7 by omega,
                  show 9 + r - (r + 5) = 4 by omega]; omega
            calc (M0.card - (r + 1) - 1) * N0.card = (M0.card - r - 2) * N0.card := by
                    rw [show M0.card - (r + 1) - 1 = M0.card - r - 2 by omega]
              _ ≤ (M0.card - r - 2) * (12 + r - M0.card) := Nat.mul_le_mul_left _ hN_le
              _ < M0.card * (9 + r - M0.card) := hlt_aux) (by omega)
        exact ⟨D, hDC, hwD, by omega, hDconn, hDdom⟩
  refine ⟨fun hC10 => ?_, fun hC14 => htier 1 le_rfl (by omega) hC14 (fun b hb => by have := hM0_degN0 b hb; omega),
    fun hC15 => htier 2 (by omega) (by omega) hC15 (fun b hb => by have := hM0_degN0 b hb; omega), fun hC16 => ?_⟩
  · by_cases hM1 : M0.card ≤ 1
    · obtain ⟨K, hKN, hKc, hKd⟩ := hpick M0 (Subset.refl _) (fun b hb => by have := hM0_degN0 b hb; omega)
      obtain ⟨h1, h2, h3, h4⟩ := hwrap_star K hKN hKd
      exact ⟨insert w0 K, h1, h2, by have := card_insert_le w0 K; omega, h3, h4⟩
    · have hM2 : M0.card = 2 := by omega
      have hN7 : N0.card = 7 := by omega
      obtain ⟨D, hDC, hwD, hDc, hDconn, hDdom⟩ :=
        h1step 0 2 6 (by omega) (fun b hb => by have := hM0_degN0 b hb; omega) (fun b hb => by have := hM0_degN0 b hb; omega) (by omega) (by omega)
      exact ⟨D, hDC, hwD, by omega, hDconn, hDdom⟩
  · by_cases hall : ∀ b ∈ M0, 1 ≤ (G.neighborFinset b ∩ N0).card
    · exact Or.inl (htier 3 (by omega) le_rfl hC16 hall)
    · push Not at hall
      obtain ⟨x, hxM, hx0⟩ := hall
      have hx_sub : G.neighborFinset x ∩ M0 ⊆ M0.erase x := fun y hy =>
        mem_erase.mpr ⟨((G.mem_neighborFinset x y).mp (mem_inter.mp hy).1).ne.symm, (mem_inter.mp hy).2⟩
      have hx_degM : 7 ≤ (G.neighborFinset x ∩ M0).card := by have := hM0_split x hxM; omega
      have hM8 : M0.card = 8 := by have := card_le_card hx_sub; rw [card_erase_of_mem hxM] at this; omega
      have hx_eq : G.neighborFinset x ∩ M0 = M0.erase x := eq_of_subset_of_card_le hx_sub (by rw [card_erase_of_mem hxM]; omega)
      refine Or.inr ⟨x, mem_of_mem_erase (mem_sdiff.mp hxM).1, fun v hvC => ?_⟩
      by_cases hvw : v = w0; exact Or.inl hvw
      by_cases hvn : v ∈ N0; exact Or.inr (Or.inl ((G.mem_neighborFinset w0 v).mp (mem_inter.mp hvn).1))
      by_cases hvx : v = x; exact Or.inr (Or.inr (Or.inl hvx))
      have hvM : v ∈ M0.erase x := mem_erase.mpr ⟨hvx, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvw, hvC⟩, hvn⟩⟩
      rw [← hx_eq] at hvM
      exact Or.inr (Or.inr (Or.inr ((G.mem_neighborFinset x v).mp (mem_inter.mp hvM).1)))

/-- **Extreme `k = 1` closure for `s ∈ {8, 9}` (`2s - 4 ≤ C0.card`, hence `s - 3 ≤ Δ ≤ s - 1` and `C1.card ≤ s + 1`)**:
    proves `(2 * s : ℝ) ≤ Ls G` via a connected dominating set of size `≤ Δ`. -/
theorem delZ_k1_extreme_s89 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z u : V) (huz : u ≠ z) {s Δ : ℕ}
    (hs : s = 8 ∨ s = 9) (hΔ_lo : s - 3 ≤ Δ) (hΔ_hi : Δ ≤ s - 1)
    (hn : Fintype.card V = 2 * s + Δ)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (C0 C1 : Finset V) (hC0ne : C0.Nonempty) (hC1ne : C1.Nonempty)
    (hC0_big : 2 * s - 4 ≤ C0.card)
    (hz0 : z ∉ C0) (hz1 : z ∉ C1) (hu0 : u ∉ C0) (hu1 : u ∉ C1)
    (hdisj : Disjoint C0 C1)
    (hpart : ∀ v : V, v = z ∨ v = u ∨ v ∈ C0 ∨ v ∈ C1)
    (hno01 : ∀ x ∈ C0, ∀ y ∈ C1, ¬ G.Adj x y) :
    (2 * s : ℝ) ≤ Ls G := by
  have hC0_add_C1 : C0.card + C1.card = 2 * s + Δ - 2 := by
    have hun : (C0 ∪ C1) ∪ ({z, u} : Finset V) = Finset.univ := by
      ext v; simp only [mem_union, mem_insert, mem_singleton, mem_univ, iff_true]
      rcases hpart v with rfl | rfl | h0 | h1
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl (Or.inl h0)
      · exact Or.inl (Or.inr h1)
    have hdj : Disjoint (C0 ∪ C1) ({z, u} : Finset V) := Finset.disjoint_left.mpr fun v h1 h2 => by
      rcases mem_insert.mp h2 with rfl | hv2
      · exact (mem_union.mp h1).elim hz0 hz1
      · rw [mem_singleton.mp hv2] at h1; exact (mem_union.mp h1).elim hu0 hu1
    have h := congrArg Finset.card hun
    rw [card_union_of_disjoint hdj, card_union_of_disjoint hdisj, card_pair huz.symm, card_univ] at h; omega
  have hdegC0 : ∀ v ∈ C0, s - 2 ≤ (G.neighborFinset v ∩ C0).card := fun v hv => by
    have hvz : v ≠ z := fun h => hz0 (h ▸ hv)
    have hsub : G.neighborFinset v ⊆ (G.neighborFinset v ∩ C0) ∪ ({z, u} : Finset V) := fun w hw => by
      have hvw := (G.mem_neighborFinset v w).mp hw
      rcases hpart w with rfl | rfl | hw0 | hw1
      · exact mem_union_right _ (mem_insert_self _ _)
      · exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))
      · exact mem_union_left _ (mem_inter.mpr ⟨hw, hw0⟩)
      · exact absurd hvw (hno01 v hv w hw1)
    have hdeg := hrest v hvz; rw [← G.card_neighborFinset_eq_degree] at hdeg
    have h1 := (card_le_card hsub).trans (card_union_le _ _); rw [card_pair huz.symm] at h1; omega
  have hdegC1 : ∀ v ∈ C1, s - 2 ≤ (G.neighborFinset v ∩ C1).card := fun v hv => by
    have hvz : v ≠ z := fun h => hz1 (h ▸ hv)
    have hsub : G.neighborFinset v ⊆ (G.neighborFinset v ∩ C1) ∪ ({z, u} : Finset V) := fun w hw => by
      have hvw := (G.mem_neighborFinset v w).mp hw
      rcases hpart w with rfl | rfl | hw0 | hw1
      · exact mem_union_right _ (mem_insert_self _ _)
      · exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))
      · exact absurd hvw.symm (hno01 w hw0 v hv)
      · exact mem_union_left _ (mem_inter.mpr ⟨hw, hw1⟩)
    have hdeg := hrest v hvz; rw [← G.card_neighborFinset_eq_degree] at hdeg
    have h1 := (card_le_card hsub).trans (card_union_le _ _); rw [card_pair huz.symm] at h1; omega
  have hC1_ge : s - 1 ≤ C1.card := by
    obtain ⟨w1, hw1⟩ := hC1ne
    have hsub : G.neighborFinset w1 ∩ C1 ⊆ C1.erase w1 := fun x hx =>
      mem_erase.mpr ⟨((G.mem_neighborFinset w1 x).mp (mem_inter.mp hx).1).ne.symm, (mem_inter.mp hx).2⟩
    have h1 := (hdegC1 w1 hw1).trans (card_le_card hsub); rw [card_erase_of_mem hw1] at h1; omega
  have hC1_le : C1.card ≤ s + 1 := by omega
  have hdom_all : ∀ (C : Finset V) (w0 : V), w0 ∈ C → (∀ v ∈ C, s - 2 ≤ (G.neighborFinset v ∩ C).card) →
      (C.card ≤ s + 1 → ∃ D ⊆ C, w0 ∈ D ∧ D.card ≤ 2 ∧ IsConnectedSet G D ∧
          ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v) ∧
      (C.card ≤ 2 * s - 4 → ∃ D ⊆ C, w0 ∈ D ∧ D.card ≤ s - 5 ∧ IsConnectedSet G D ∧
          ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v) ∧
      (C.card ≤ 2 * s - 3 → ∃ D ⊆ C, w0 ∈ D ∧ D.card ≤ s - 4 ∧ IsConnectedSet G D ∧
          ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v) ∧
      (C.card ≤ 2 * s - 2 → (∃ D ⊆ C, w0 ∈ D ∧ D.card ≤ s - 3 ∧ IsConnectedSet G D ∧
          ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v) ∨
          ∃ x ∈ C, ∀ v ∈ C, v = w0 ∨ G.Adj w0 v ∨ v = x ∨ G.Adj x v) := by
    intro C w0 hw0 hdeg
    rcases hs with rfl | rfl
    · exact conn_dom_of_deg6 G C w0 hw0 hdeg
    · exact conn_dom_of_deg7 G C w0 hw0 hdeg
  have hfinish : ∀ D : Finset V, D.card ≤ Δ → IsConnectedSet G D → IsDomSet G D → (2 * s : ℝ) ≤ Ls G := fun D hDc hDconn hdom => by
    have hls := ls_ge_of_cds G D hDconn hdom
    have h2s : (2 * s : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
      exact_mod_cast (show 2 * s ≤ Fintype.card V - D.card by omega)
    exact h2s.trans hls
  have hunion_conn : ∀ (A B : Finset V) (a b : V), IsConnectedSet G A → IsConnectedSet G B →
      a ∈ A → b ∈ B → G.Adj a b → IsConnectedSet G (A ∪ B) := by
    intro A B a b hA hB haA hbB hab
    refine ⟨⟨a, mem_union_left _ haA⟩, fun x hx y hy => ?_⟩
    have hAB : ReachIn G (A ∪ B) a b :=
      ⟨SimpleGraph.Walk.cons hab SimpleGraph.Walk.nil, fun w hw => by
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with hwa | hwb
        · exact hwa ▸ mem_union_left _ haA
        · exact hwb ▸ mem_union_right _ hbB⟩
    have hA_in : ∀ p ∈ A, ReachIn G (A ∪ B) p a := fun p hp => reachIn_mono subset_union_left (hA.2 p hp a haA)
    have hB_in : ∀ q ∈ B, ReachIn G (A ∪ B) b q := fun q hq => reachIn_mono subset_union_right (hB.2 b hbB q hq)
    rcases mem_union.mp hx with hxA | hxB <;> rcases mem_union.mp hy with hyA | hyB
    · exact reachIn_mono subset_union_left (hA.2 x hxA y hyA)
    · exact reachIn_trans (reachIn_trans (hA_in x hxA) hAB) (hB_in y hyB)
    · exact reachIn_trans (reachIn_trans (reachIn_symm (hB_in x hxB)) (reachIn_symm hAB)) (reachIn_symm (hA_in y hyA))
    · exact reachIn_mono subset_union_right (hB.2 x hxB y hyB)
  have hex_C0_uz : ∃ w0 ∈ C0, G.Adj u w0 ∨ G.Adj z w0 := by
    obtain ⟨w, hw0, y, hyNot, hwy⟩ := exists_edge_leaving_k1 G hConn C0 hC0ne
      ⟨z, mem_sdiff.mpr ⟨mem_univ z, hz0⟩⟩
    rcases hpart y with hyz | hyu | hy0 | hy1
    · exact ⟨w, hw0, Or.inr (hyz ▸ hwy.symm)⟩
    · exact ⟨w, hw0, Or.inl (hyu ▸ hwy.symm)⟩
    · exact absurd hy0 hyNot
    · exact absurd hwy (hno01 w hw0 y hy1)
  have hex_C1_uz : ∃ w1 ∈ C1, G.Adj u w1 ∨ G.Adj z w1 := by
    obtain ⟨w, hw1, y, hyNot, hwy⟩ := exists_edge_leaving_k1 G hConn C1 hC1ne
      ⟨z, mem_sdiff.mpr ⟨mem_univ z, hz1⟩⟩
    rcases hpart y with hyz | hyu | hy0 | hy1
    · exact ⟨w, hw1, Or.inr (hyz ▸ hwy.symm)⟩
    · exact ⟨w, hw1, Or.inl (hyu ▸ hwy.symm)⟩
    · exact absurd hwy.symm (hno01 y hy0 w hw1)
    · exact absurd hy1 hyNot
  have hdeg_sm1_of_not_adj : ∀ (C : Finset V), z ∉ C → u ∉ C →
      (∀ x ∈ C, ∀ y : V, y ≠ z → y ≠ u → y ∉ C → ¬ G.Adj x y) →
      ∀ v ∈ C, ∀ oth : V, (oth = z ∨ oth = u) → ¬ G.Adj v oth → s - 1 ≤ (G.neighborFinset v ∩ C).card := by
    intro C hzC huC hnoC v hvC oth hoth hno_oth
    have hvz : v ≠ z := fun h => hzC (h ▸ hvC)
    let keep : V := if oth = z then u else z
    have hsub : G.neighborFinset v ⊆ insert keep (G.neighborFinset v ∩ C) := fun w hw => by
      have hvw := (G.mem_neighborFinset v w).mp hw
      by_cases hwC : w ∈ C
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hw, hwC⟩)
      · by_cases hwz : w = z
        · rcases hoth with rfl | rfl
          · exact absurd (hwz ▸ hvw) hno_oth
          · dsimp only [keep]; rw [if_neg huz]; exact hwz ▸ mem_insert_self _ _
        · by_cases hwu : w = u
          · rcases hoth with rfl | rfl
            · dsimp only [keep]; rw [if_pos rfl]; exact hwu ▸ mem_insert_self _ _
            · exact absurd (hwu ▸ hvw) hno_oth
          · exact absurd hvw (hnoC v hvC w hwz hwu hwC)
    have hdeg := hrest v hvz; rw [← G.card_neighborFinset_eq_degree] at hdeg
    have h1 := (card_le_card hsub).trans (card_insert_le _ _); omega
  by_cases hC1_sm1 : C1.card = s - 1
  · obtain ⟨w1, hw1⟩ := hC1ne
    have hw1_all : ∀ v ∈ insert u (insert z C1), v = w1 ∨ G.Adj w1 v := by
      have hw1z : w1 ≠ z := fun h => hz1 (h ▸ hw1)
      have hsub : G.neighborFinset w1 ⊆ insert u (insert z (C1.erase w1)) := fun x hx => by
        have hwx := (G.mem_neighborFinset w1 x).mp hx
        rcases hpart x with rfl | rfl | hx0 | hx1
        · exact mem_insert_of_mem (mem_insert_self _ _)
        · exact mem_insert_self _ _
        · exact absurd hwx.symm (hno01 x hx0 w1 hw1)
        · exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hwx.ne.symm, hx1⟩))
      have hdeg := hrest w1 hw1z; rw [← G.card_neighborFinset_eq_degree] at hdeg
      have hcr : (insert u (insert z (C1.erase w1))).card = s := by
        rw [card_insert_of_notMem (fun h => (mem_insert.mp h).elim huz (fun h' => hu1 (mem_of_mem_erase h'))),
            card_insert_of_notMem (fun h => hz1 (mem_of_mem_erase h)), card_erase_of_mem hw1, hC1_sm1]
        omega
      have heq : G.neighborFinset w1 = insert u (insert z (C1.erase w1)) := eq_of_subset_of_card_le hsub (by omega)
      intro v hv; by_cases hvw : v = w1; exact Or.inl hvw
      refine Or.inr ((G.mem_neighborFinset w1 v).mp (heq ▸ ?_))
      rcases mem_insert.mp hv with rfl | hv1
      · exact mem_insert_self _ _
      · rcases mem_insert.mp hv1 with rfl | hv2
        · exact mem_insert_of_mem (mem_insert_self _ _)
        · exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hvw, hv2⟩))
    have hw1u : G.Adj w1 u := (hw1_all u (mem_insert_self _ _)).resolve_left (fun h => hu1 (h ▸ hw1))
    have hw1z : G.Adj w1 z := (hw1_all z (mem_insert_of_mem (mem_insert_self _ _))).resolve_left (fun h => hz1 (h ▸ hw1))
    obtain ⟨w0, hw0, hw0uz⟩ := hex_C0_uz
    let hub : V := if G.Adj u w0 then u else z
    have hhub_w0 : G.Adj hub w0 := by dsimp only [hub]; split_ifs with h; exact h; exact hw0uz.resolve_left h
    have hhub_w1 : G.Adj w1 hub := by dsimp only [hub]; split_ifs; exact hw1u; exact hw1z
    have hclose_D0 : ∀ D0 : Finset V, D0 ⊆ C0 → w0 ∈ D0 → D0.card ≤ Δ - 2 → IsConnectedSet G D0 →
        (∀ v ∈ C0, v ∈ D0 ∨ ∃ d ∈ D0, G.Adj d v) → (2 * s : ℝ) ≤ Ls G := fun D0 _ hw0D0 hD0c hD0conn hD0dom => by
      let D := insert w1 (insert hub D0)
      have hDc : D.card ≤ Δ := by dsimp only [D]; have h1 := card_insert_le w1 (insert hub D0); have h2 := card_insert_le hub D0; omega
      have hDconn : IsConnectedSet G D :=
        isConnectedSet_insert_of_adj G (isConnectedSet_insert_of_adj G hD0conn hw0D0 hhub_w0) (mem_insert_self _ _) hhub_w1
      refine hfinish D hDc hDconn fun v => ?_
      rcases hpart v with hvz | hvu | hv0 | hv1
      · exact ⟨w1, mem_insert_self _ _, mem_insert_of_mem ((G.mem_neighborFinset v w1).mpr (hvz ▸ hw1z.symm))⟩
      · exact ⟨w1, mem_insert_self _ _, mem_insert_of_mem ((G.mem_neighborFinset v w1).mpr (hvu ▸ hw1u.symm))⟩
      · rcases hD0dom v hv0 with hvD | ⟨d, hdD, hdv⟩
        · exact ⟨v, mem_insert_of_mem (mem_insert_of_mem hvD), mem_insert_self _ _⟩
        · exact ⟨d, mem_insert_of_mem (mem_insert_of_mem hdD), mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
      · rcases hw1_all v (mem_insert_of_mem (mem_insert_of_mem hv1)) with rfl | hvw1
        · exact ⟨v, mem_insert_self _ _, mem_insert_self _ _⟩
        · exact ⟨w1, mem_insert_self _ _, mem_insert_of_mem ((G.mem_neighborFinset v w1).mpr hvw1.symm)⟩
    have hΔ_cases : Δ = s - 3 ∨ Δ = s - 2 ∨ Δ = s - 1 := by omega
    rcases hΔ_cases with hΔ3 | hΔ2 | hΔ1
    · obtain ⟨D0, h1, h2, h3, h4, h5⟩ := (hdom_all C0 w0 hw0 hdegC0).2.1 (by omega)
      exact hclose_D0 D0 h1 h2 (by omega) h4 h5
    · obtain ⟨D0, h1, h2, h3, h4, h5⟩ := (hdom_all C0 w0 hw0 hdegC0).2.2.1 (by omega)
      exact hclose_D0 D0 h1 h2 (by omega) h4 h5
    · rcases (hdom_all C0 w0 hw0 hdegC0).2.2.2 (by omega) with ⟨D0, h1, h2, h3, h4, h5⟩ | ⟨x, hxC0, hxdom⟩
      · exact hclose_D0 D0 h1 h2 (by omega) h4 h5
      · let B1 := insert w0 (G.neighborFinset w0 ∩ C0)
        let B2 := C0 \ B1
        by_cases hB2_emp : B2 = ∅
        · refine hclose_D0 {w0} (singleton_subset_iff.mpr hw0) (mem_singleton_self _) (by simp; omega)
            ⟨⟨w0, mem_singleton_self _⟩, fun a ha b hb => by rw [mem_singleton.mp ha, mem_singleton.mp hb]; exact reachIn_refl (mem_singleton_self _)⟩ fun v hv => ?_
          have hvB1 : v ∈ B1 := by by_contra hnot; have : v ∈ B2 := mem_sdiff.mpr ⟨hv, hnot⟩; rw [hB2_emp] at this; exact notMem_empty v this
          rcases mem_insert.mp hvB1 with rfl | hN
          · exact Or.inl (mem_singleton_self _)
          · exact Or.inr ⟨w0, mem_singleton_self _, (G.mem_neighborFinset w0 v).mp (mem_inter.mp hN).1⟩
        · have hB2_ne : B2.Nonempty := nonempty_iff_ne_empty.mpr hB2_emp
          obtain ⟨m, hmB2, y, hyNot, hmy⟩ := exists_edge_leaving_k1 G hConn B2 hB2_ne ⟨w1, mem_sdiff.mpr ⟨mem_univ w1, fun h => Finset.disjoint_left.mp hdisj (mem_sdiff.mp h).1 hw1⟩⟩
          have hmC0 : m ∈ C0 := (mem_sdiff.mp hmB2).1
          have hxm : m = x ∨ G.Adj x m := by
            rcases hxdom m hmC0 with h1 | h2 | h3 | h4
            · exact absurd (h1 ▸ mem_insert_self _ _) (mem_sdiff.mp hmB2).2
            · exact absurd (mem_insert_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset w0 m).mpr h2, hmC0⟩)) (mem_sdiff.mp hmB2).2
            · exact Or.inl h3
            · exact Or.inr h4
          have hD_core : ∀ (D0 : Finset V), D0.card ≤ 6 → IsConnectedSet G D0 → w0 ∈ D0 → x ∈ D0 → w1 ∈ D0 → (2 * s : ℝ) ≤ Ls G := fun D0 hD0c hD0conn hw0D hxD hw1D => by
            refine hfinish D0 (by omega) hD0conn fun v => ?_
            rcases hpart v with hvz | hvu | hv0 | hv1
            · exact ⟨w1, hw1D, mem_insert_of_mem ((G.mem_neighborFinset v w1).mpr (hvz ▸ hw1z.symm))⟩
            · exact ⟨w1, hw1D, mem_insert_of_mem ((G.mem_neighborFinset v w1).mpr (hvu ▸ hw1u.symm))⟩
            · rcases hxdom v hv0 with rfl | h2 | rfl | h4
              · exact ⟨v, hw0D, mem_insert_self _ _⟩
              · exact ⟨w0, hw0D, mem_insert_of_mem ((G.mem_neighborFinset v w0).mpr h2.symm)⟩
              · exact ⟨v, hxD, mem_insert_self _ _⟩
              · exact ⟨x, hxD, mem_insert_of_mem ((G.mem_neighborFinset v x).mpr h4.symm)⟩
            · rcases hw1_all v (mem_insert_of_mem (mem_insert_of_mem hv1)) with rfl | hvw1
              · exact ⟨v, hw1D, mem_insert_self _ _⟩
              · exact ⟨w1, hw1D, mem_insert_of_mem ((G.mem_neighborFinset v w1).mpr hvw1.symm)⟩
          have hBase : IsConnectedSet G ({w1, hub, w0} : Finset V) :=
            isConnectedSet_insert_of_adj G (isConnectedSet_insert_of_adj G ⟨⟨w0, mem_singleton_self _⟩, fun a ha b hb => by rw [mem_singleton.mp ha, mem_singleton.mp hb]; exact reachIn_refl (mem_singleton_self _)⟩ (mem_singleton_self _) hhub_w0) (mem_insert_self _ _) hhub_w1
          have hadd_x : ∀ (S0 : Finset V), S0.card ≤ 5 → IsConnectedSet G S0 → w0 ∈ S0 → w1 ∈ S0 → m ∈ S0 → (2 * s : ℝ) ≤ Ls G := fun S0 hS0c hS0conn hw0S hw1S hmS => by
            rcases hxm with rfl | hxm'
            · exact hD_core S0 (by omega) hS0conn hw0S hmS hw1S
            · exact hD_core (insert x S0) (by have := card_insert_le x S0; omega)
                (isConnectedSet_insert_of_adj G hS0conn hmS hxm') (mem_insert_of_mem hw0S) (mem_insert_self _ _) (mem_insert_of_mem hw1S)
          have hS5 : ∀ a b : V, ({a, b, w1, hub, w0} : Finset V).card ≤ 5 := fun a b => by
            have h1 := card_insert_le a ({b, w1, hub, w0} : Finset V); have h2 := card_insert_le b ({w1, hub, w0} : Finset V)
            have h3 := card_insert_le w1 ({hub, w0} : Finset V); have h4 := card_insert_le hub ({w0} : Finset V); simp at h4; omega
          rcases hpart y with hyz | hyu | hy0 | hy1
          · exact hadd_x {m, y, w1, hub, w0} (hS5 m y)
              (isConnectedSet_insert_of_adj G (isConnectedSet_insert_of_adj G hBase (mem_insert_self _ _) (hyz ▸ hw1z.symm)) (mem_insert_self _ _) hmy)
              (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))
              (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) (mem_insert_self _ _)
          · exact hadd_x {m, y, w1, hub, w0} (hS5 m y)
              (isConnectedSet_insert_of_adj G (isConnectedSet_insert_of_adj G hBase (mem_insert_self _ _) (hyu ▸ hw1u.symm)) (mem_insert_self _ _) hmy)
              (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))
              (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) (mem_insert_self _ _)
          · have hyB1 : y ∈ B1 := by by_contra hnot; exact hyNot (mem_sdiff.mpr ⟨hy0, hnot⟩)
            have hyBase : IsConnectedSet G ({y, w1, hub, w0} : Finset V) := by
              rcases mem_insert.mp hyB1 with rfl | hyN
              · rw [insert_eq_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))]; exact hBase
              · exact isConnectedSet_insert_of_adj G hBase (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
                  ((G.mem_neighborFinset w0 y).mp (mem_inter.mp hyN).1).symm
            exact hadd_x {m, y, w1, hub, w0} (hS5 m y) (isConnectedSet_insert_of_adj G hyBase (mem_insert_self _ _) hmy)
              (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))
              (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) (mem_insert_self _ _)
          · exact absurd hmy (hno01 m hmC0 y hy1)
  · have hC1_ge_s : s ≤ C1.card := by omega
    have hΔ_ge_sm2 : s - 2 ≤ Δ := by omega
    have hnoC1 : ∀ x ∈ C1, ∀ y : V, y ≠ z → y ≠ u → y ∉ C1 → ¬ G.Adj x y := fun x hx y hyz hyu hy1 hxy => by
      rcases hpart y with h | h | hy0 | h; exact hyz h; exact hyu h; exact hno01 y hy0 x hx hxy.symm; exact hy1 h
    have hgetD0 : ∀ w0 ∈ C0, ∃ D0 ⊆ C0, w0 ∈ D0 ∧ D0.card ≤ Δ - 3 ∧ IsConnectedSet G D0 ∧
        ∀ v ∈ C0, v ∈ D0 ∨ ∃ d ∈ D0, G.Adj d v := fun w0 hw0 => by
      have hΔ21 : Δ = s - 2 ∨ Δ = s - 1 := by omega
      rcases hΔ21 with h2 | h1
      · obtain ⟨D0, h1, h2, h3, h4, h5⟩ := (hdom_all C0 w0 hw0 hdegC0).2.1 (by omega)
        exact ⟨D0, h1, h2, by omega, h4, h5⟩
      · obtain ⟨D0, h1, h2, h3, h4, h5⟩ := (hdom_all C0 w0 hw0 hdegC0).2.2.1 (by omega)
        exact ⟨D0, h1, h2, by omega, h4, h5⟩
    have hgetD0_tight : ∀ w0 ∈ C0, s + 1 = C1.card →
        ∃ D0 ⊆ C0, w0 ∈ D0 ∧ D0.card ≤ Δ - 4 ∧ IsConnectedSet G D0 ∧
          ∀ v ∈ C0, v ∈ D0 ∨ ∃ d ∈ D0, G.Adj d v := fun w0 hw0 hsp1 => by
      obtain ⟨D0, h1, h2, h3, h4, h5⟩ := (hdom_all C0 w0 hw0 hdegC0).2.1 (by omega)
      exact ⟨D0, h1, h2, by omega, h4, h5⟩
    have hgetD1_sing : ∀ w1 ∈ C1, C1.card = s → s - 1 ≤ (G.neighborFinset w1 ∩ C1).card →
        ∃ D1 ⊆ C1, w1 ∈ D1 ∧ D1.card ≤ 1 ∧ IsConnectedSet G D1 ∧
          ∀ v ∈ C1, v ∈ D1 ∨ ∃ d ∈ D1, G.Adj d v := fun w1 hw1 hcs hdeg_sm1 => by
      have hsub : G.neighborFinset w1 ∩ C1 ⊆ C1.erase w1 := fun x hx =>
        mem_erase.mpr ⟨((G.mem_neighborFinset w1 x).mp (mem_inter.mp hx).1).ne.symm, (mem_inter.mp hx).2⟩
      have heq : G.neighborFinset w1 ∩ C1 = C1.erase w1 := eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hw1]; omega)
      refine ⟨{w1}, singleton_subset_iff.mpr hw1, mem_singleton_self _, by simp,
        ⟨⟨w1, mem_singleton_self _⟩, fun a ha b hb => by rw [mem_singleton.mp ha, mem_singleton.mp hb]; exact reachIn_refl (mem_singleton_self _)⟩, fun v hv => ?_⟩
      by_cases hvw : v = w1; exact Or.inl (hvw ▸ mem_singleton_self _)
      have hv' : v ∈ G.neighborFinset w1 ∩ C1 := heq ▸ mem_erase.mpr ⟨hvw, hv⟩
      exact Or.inr ⟨w1, mem_singleton_self _, (G.mem_neighborFinset w1 v).mp (mem_inter.mp hv').1⟩
    have hsame : ∀ hub oth : V, (hub = u ∧ oth = z ∨ hub = z ∧ oth = u) →
        (∃ w0 ∈ C0, G.Adj hub w0) → (∃ w1 ∈ C1, G.Adj hub w1) → (2 * s : ℝ) ≤ Ls G := by
      intro hub oth hho ⟨w0, hw0, hhw0⟩ ⟨w1, hw1, hhw1⟩
      have hne_ho : hub ≠ oth := by rcases hho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact huz; exact huz.symm
      have hoth_uz : oth = z ∨ oth = u := by rcases hho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl rfl; exact Or.inr rfl
      have hpart_ho : ∀ v : V, v = oth ∨ v = hub ∨ v ∈ C0 ∨ v ∈ C1 := fun v => by
        rcases hho with ⟨hhu, hoz⟩ | ⟨hhz, hou⟩
        · rw [hhu, hoz]; exact hpart v
        · rw [hhz, hou]; rcases hpart v with h | h | h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
      by_cases hdom_oth : G.Adj hub oth ∨ G.Adj w0 oth ∨ G.Adj w1 oth
      · obtain ⟨D0, _, hw0D0, hD0c, hD0conn, hD0dom⟩ := hgetD0 w0 hw0
        obtain ⟨D1, _, hw1D1, hD1c, hD1conn, hD1dom⟩ := (hdom_all C1 w1 hw1 hdegC1).1 hC1_le
        let D := insert hub D0 ∪ D1
        have hDc : D.card ≤ Δ := by dsimp only [D]; have h1 := card_union_le (insert hub D0) D1; have h2 := card_insert_le hub D0; omega
        have hDconn : IsConnectedSet G D :=
          hunion_conn (insert hub D0) D1 hub w1 (isConnectedSet_insert_of_adj G hD0conn hw0D0 hhw0) hD1conn (mem_insert_self _ _) hw1D1 hhw1
        refine hfinish D hDc hDconn fun v => ?_
        rcases hpart_ho v with hvo | hvh | hv0 | hv1
        · rcases hdom_oth with h1 | h2 | h3
          · exact ⟨hub, mem_union_left _ (mem_insert_self _ _), mem_insert_of_mem ((G.mem_neighborFinset v hub).mpr (hvo ▸ h1.symm))⟩
          · exact ⟨w0, mem_union_left _ (mem_insert_of_mem hw0D0), mem_insert_of_mem ((G.mem_neighborFinset v w0).mpr (hvo ▸ h2.symm))⟩
          · exact ⟨w1, mem_union_right _ hw1D1, mem_insert_of_mem ((G.mem_neighborFinset v w1).mpr (hvo ▸ h3.symm))⟩
        · exact ⟨hub, mem_union_left _ (mem_insert_self _ _), hvh ▸ mem_insert_self _ _⟩
        · rcases hD0dom v hv0 with hvD | ⟨d, hdD, hdv⟩
          · exact ⟨v, mem_union_left _ (mem_insert_of_mem hvD), mem_insert_self _ _⟩
          · exact ⟨d, mem_union_left _ (mem_insert_of_mem hdD), mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
        · rcases hD1dom v hv1 with hvD | ⟨d, hdD, hdv⟩
          · exact ⟨v, mem_union_right _ hvD, mem_insert_self _ _⟩
          · exact ⟨d, mem_union_right _ hdD, mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
      · push Not at hdom_oth
        have hdeg1_sm1 : s - 1 ≤ (G.neighborFinset w1 ∩ C1).card := hdeg_sm1_of_not_adj C1 hz1 hu1 hnoC1 w1 hw1 oth hoth_uz hdom_oth.2.2
        have hpair : ∃ (D0 D1 : Finset V), w0 ∈ D0 ∧ w1 ∈ D1 ∧ D0.card + D1.card ≤ Δ - 2 ∧
            IsConnectedSet G D0 ∧ IsConnectedSet G D1 ∧
            (∀ v ∈ C0, v ∈ D0 ∨ ∃ d ∈ D0, G.Adj d v) ∧ (∀ v ∈ C1, v ∈ D1 ∨ ∃ d ∈ D1, G.Adj d v) := by
          by_cases hcs : C1.card = s
          · obtain ⟨D0, _, hw0D0, hD0c, hD0conn, hD0dom⟩ := hgetD0 w0 hw0
            obtain ⟨D1, _, hw1D1, hD1c, hD1conn, hD1dom⟩ := hgetD1_sing w1 hw1 hcs hdeg1_sm1
            exact ⟨D0, D1, hw0D0, hw1D1, by omega, hD0conn, hD1conn, hD0dom, hD1dom⟩
          · obtain ⟨D0, _, hw0D0, hD0c, hD0conn, hD0dom⟩ := hgetD0_tight w0 hw0 (by omega)
            obtain ⟨D1, _, hw1D1, hD1c, hD1conn, hD1dom⟩ := (hdom_all C1 w1 hw1 hdegC1).1 hC1_le
            exact ⟨D0, D1, hw0D0, hw1D1, by omega, hD0conn, hD1conn, hD0dom, hD1dom⟩
        obtain ⟨D0, D1, hw0D0, hw1D1, hsum, hD0conn, hD1conn, hD0dom, hD1dom⟩ := hpair
        let D' := insert hub D0 ∪ D1
        have hD'c : D'.card ≤ Δ - 1 := by dsimp only [D']; have h1 := card_union_le (insert hub D0) D1; have h2 := card_insert_le hub D0; omega
        have hD'conn : IsConnectedSet G D' :=
          hunion_conn (insert hub D0) D1 hub w1 (isConnectedSet_insert_of_adj G hD0conn hw0D0 hhw0) hD1conn (mem_insert_self _ _) hw1D1 hhw1
        have hD'_dom : ∀ v : V, v ≠ oth → v ∈ D' ∨ ∃ d ∈ D', G.Adj d v := fun v hvo => by
          rcases hpart_ho v with h | hvh | hv0 | hv1
          · exact absurd h hvo
          · exact Or.inl (mem_union_left _ (hvh ▸ mem_insert_self _ _))
          · rcases hD0dom v hv0 with hvD | ⟨d, hdD, hdv⟩
            · exact Or.inl (mem_union_left _ (mem_insert_of_mem hvD))
            · exact Or.inr ⟨d, mem_union_left _ (mem_insert_of_mem hdD), hdv⟩
          · rcases hD1dom v hv1 with hvD | ⟨d, hdD, hdv⟩
            · exact Or.inl (mem_union_right _ hvD)
            · exact Or.inr ⟨d, mem_union_right _ hdD, hdv⟩
        obtain ⟨a, ha, b, _, hab⟩ := exists_edge_leaving_k1 G hConn ({oth} : Finset V) ⟨oth, mem_singleton_self oth⟩
          ⟨hub, mem_sdiff.mpr ⟨mem_univ hub, fun h => hne_ho (mem_singleton.mp h)⟩⟩
        have hob : G.Adj oth b := (mem_singleton.mp ha) ▸ hab
        let D := insert b D'
        have hDc : D.card ≤ Δ := by dsimp only [D]; have := card_insert_le b D'; omega
        have hDconn : IsConnectedSet G D := by
          rcases hD'_dom b hob.ne.symm with hbD | ⟨d, hdD, hdb⟩
          · convert hD'conn using 1; exact insert_eq_of_mem hbD
          · exact isConnectedSet_insert_of_adj G hD'conn hdD hdb.symm
        refine hfinish D hDc hDconn fun v => ?_
        by_cases hvo : v = oth
        · exact ⟨b, mem_insert_self _ _, mem_insert_of_mem ((G.mem_neighborFinset v b).mpr (hvo ▸ hob))⟩
        · rcases hD'_dom v hvo with hvD | ⟨d, hdD, hdv⟩
          · exact ⟨v, mem_insert_of_mem hvD, mem_insert_self _ _⟩
          · exact ⟨d, mem_insert_of_mem hdD, mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
    by_cases hu01 : (∃ w0 ∈ C0, G.Adj u w0) ∧ (∃ w1 ∈ C1, G.Adj u w1)
    · exact hsame u z (Or.inl ⟨rfl, rfl⟩) hu01.1 hu01.2
    · by_cases hz01 : (∃ w0 ∈ C0, G.Adj z w0) ∧ (∃ w1 ∈ C1, G.Adj z w1)
      · exact hsame z u (Or.inr ⟨rfl, rfl⟩) hz01.1 hz01.2
      · obtain ⟨w0, hw0, hw0uz⟩ := hex_C0_uz
        obtain ⟨w1, hw1, hw1uz⟩ := hex_C1_uz
        have hcross : ∀ (h0 h1 : V), (h0 = u ∧ h1 = z ∨ h0 = z ∧ h1 = u) →
            G.Adj h0 w0 → G.Adj h1 w1 → (∀ w ∈ C0, ¬ G.Adj h1 w) → (∀ w ∈ C1, ¬ G.Adj h0 w) → (2 * s : ℝ) ≤ Ls G := by
          intro h0 h1 h01 hh0w0 hh1w1 hno_h1C0 hno_h0C1
          have hh0_uz : h0 = z ∨ h0 = u := by
            rcases h01 with ⟨h0u, _⟩ | ⟨h0z, _⟩; exact Or.inr h0u; exact Or.inl h0z
          have hne01 : h0 ≠ h1 := by
            rcases h01 with ⟨h0u, h1z⟩ | ⟨h0z, h1u⟩; rw [h0u, h1z]; exact huz; rw [h0z, h1u]; exact huz.symm
          have hpart01 : ∀ v : V, v = h1 ∨ v = h0 ∨ v ∈ C0 ∨ v ∈ C1 := fun v => by
            rcases h01 with ⟨h0u, h1z⟩ | ⟨h0z, h1u⟩
            · rw [h0u, h1z]; exact hpart v
            · rw [h0z, h1u]; rcases hpart v with h | h | h | h
              · exact Or.inr (Or.inl h)
              · exact Or.inl h
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr h))
          have hh1_not0 : h1 ∉ C0 := by
            rcases h01 with ⟨_, h1z⟩ | ⟨_, h1u⟩; rw [h1z]; exact hz0; rw [h1u]; exact hu0
          have hh0h1 : G.Adj h0 h1 := by
            obtain ⟨a, ha, b, hbNot, hab⟩ := exists_edge_leaving_k1 G hConn (insert h0 C0) ⟨h0, mem_insert_self _ _⟩
              ⟨h1, mem_sdiff.mpr ⟨mem_univ h1, fun h => (mem_insert.mp h).elim hne01.symm hh1_not0⟩⟩
            have hbh1 : b = h1 := by
              rcases hpart01 b with h | h | hb0 | hb1
              · exact h
              · exact absurd (h ▸ mem_insert_self _ _) hbNot
              · exact absurd (mem_insert_of_mem hb0) hbNot
              · rcases mem_insert.mp ha with ha0 | haC0
                · exact absurd (ha0 ▸ hab) (hno_h0C1 b hb1)
                · exact absurd hab (hno01 a haC0 b hb1)
            rcases mem_insert.mp ha with ha0 | haC0
            · exact ha0 ▸ hbh1 ▸ hab
            · exact absurd (hbh1 ▸ hab).symm (hno_h1C0 a haC0)
          have hdeg1_sm1 : s - 1 ≤ (G.neighborFinset w1 ∩ C1).card :=
            hdeg_sm1_of_not_adj C1 hz1 hu1 hnoC1 w1 hw1 h0 hh0_uz (fun h => hno_h0C1 w1 hw1 h.symm)
          have hpair : ∃ (D0 D1 : Finset V), w0 ∈ D0 ∧ w1 ∈ D1 ∧ D0.card + D1.card ≤ Δ - 2 ∧
              IsConnectedSet G D0 ∧ IsConnectedSet G D1 ∧
              (∀ v ∈ C0, v ∈ D0 ∨ ∃ d ∈ D0, G.Adj d v) ∧ (∀ v ∈ C1, v ∈ D1 ∨ ∃ d ∈ D1, G.Adj d v) := by
            by_cases hcs : C1.card = s
            · obtain ⟨D0, _, hw0D0, hD0c, hD0conn, hD0dom⟩ := hgetD0 w0 hw0
              obtain ⟨D1, _, hw1D1, hD1c, hD1conn, hD1dom⟩ := hgetD1_sing w1 hw1 hcs hdeg1_sm1
              exact ⟨D0, D1, hw0D0, hw1D1, by omega, hD0conn, hD1conn, hD0dom, hD1dom⟩
            · obtain ⟨D0, _, hw0D0, hD0c, hD0conn, hD0dom⟩ := hgetD0_tight w0 hw0 (by omega)
              obtain ⟨D1, _, hw1D1, hD1c, hD1conn, hD1dom⟩ := (hdom_all C1 w1 hw1 hdegC1).1 hC1_le
              exact ⟨D0, D1, hw0D0, hw1D1, by omega, hD0conn, hD1conn, hD0dom, hD1dom⟩
          obtain ⟨D0, D1, hw0D0, hw1D1, hsum, hD0conn, hD1conn, hD0dom, hD1dom⟩ := hpair
          let D := insert h0 D0 ∪ insert h1 D1
          have hDc : D.card ≤ Δ := by
            dsimp only [D]; have huni := card_union_le (insert h0 D0) (insert h1 D1)
            have h2 := card_insert_le h0 D0; have h3 := card_insert_le h1 D1; omega
          have hDconn : IsConnectedSet G D :=
            hunion_conn (insert h0 D0) (insert h1 D1) h0 h1
              (isConnectedSet_insert_of_adj G hD0conn hw0D0 hh0w0)
              (isConnectedSet_insert_of_adj G hD1conn hw1D1 hh1w1)
              (mem_insert_self _ _) (mem_insert_self _ _) hh0h1
          refine hfinish D hDc hDconn fun v => ?_
          rcases hpart01 v with hv1' | hv0' | hv0 | hv1
          · exact ⟨h1, mem_union_right _ (mem_insert_self _ _), hv1' ▸ mem_insert_self _ _⟩
          · exact ⟨h0, mem_union_left _ (mem_insert_self _ _), hv0' ▸ mem_insert_self _ _⟩
          · rcases hD0dom v hv0 with hvD | ⟨d, hdD, hdv⟩
            · exact ⟨v, mem_union_left _ (mem_insert_of_mem hvD), mem_insert_self _ _⟩
            · exact ⟨d, mem_union_left _ (mem_insert_of_mem hdD), mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
          · rcases hD1dom v hv1 with hvD | ⟨d, hdD, hdv⟩
            · exact ⟨v, mem_union_right _ (mem_insert_of_mem hvD), mem_insert_self _ _⟩
            · exact ⟨d, mem_union_right _ (mem_insert_of_mem hdD), mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
        rcases hw0uz with huw0 | hzw0
        · have hnot_uC1 : ∀ w ∈ C1, ¬ G.Adj u w := fun w hw huw => hu01 ⟨⟨w0, hw0, huw0⟩, ⟨w, hw, huw⟩⟩
          have hzw1 : G.Adj z w1 := hw1uz.elim (fun h => absurd h (hnot_uC1 w1 hw1)) id
          have hnot_zC0 : ∀ w ∈ C0, ¬ G.Adj z w := fun w hw hzw => hz01 ⟨⟨w, hw, hzw⟩, ⟨w1, hw1, hzw1⟩⟩
          exact hcross u z (Or.inl ⟨rfl, rfl⟩) huw0 hzw1 hnot_zC0 hnot_uC1
        · have hnot_zC1 : ∀ w ∈ C1, ¬ G.Adj z w := fun w hw hzw => hz01 ⟨⟨w0, hw0, hzw0⟩, ⟨w, hw, hzw⟩⟩
          have huw1 : G.Adj u w1 := hw1uz.elim id (fun h => absurd h (hnot_zC1 w1 hw1))
          have hnot_uC0 : ∀ w ∈ C0, ¬ G.Adj u w := fun w hw huw => hu01 ⟨⟨w, hw, huw⟩, ⟨w1, hw1, huw1⟩⟩
          exact hcross z u (Or.inr ⟨rfl, rfl⟩) hzw0 huw1 hnot_uC0 hnot_zC1

lemma k1_cds_single_cut_s89 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z u z0 : V) {s Δ : ℕ} (hs : 8 ≤ s) (hΔ5 : 5 ≤ Δ) (hΔ_sub1 : Δ ≤ s - 1)
    (hI6ineq : ∀ a1 a2, a1 + a2 = Δ - 2 → a1 ≤ s - 5 →
      (a1 + 1) * (a1 - 1) / (s - 2) + (a2 + 1) * (a2 - 1) / (s - 1) ≤ Δ - 4)
    (hn : Fintype.card V = 2 * s + Δ)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (C0 C1 : Finset V) (hz0 : z ∉ C0) (hz1 : z ∉ C1) (hu0 : u ∉ C0) (hu1 : u ∉ C1) (huz : u ≠ z)
    (hdisj : Disjoint C0 C1)
    (hpart : ∀ v : V, v ≠ z → v ≠ u → v ∈ C0 ∨ v ∈ C1)
    (hcard_sum : C0.card + C1.card = 2 * s + Δ - 2)
    (hC0_le : C0.card ≤ 2 * s - 5)
    (hno01 : ∀ a ∈ C0, ∀ b ∈ C1, ¬ G.Adj a b)
    (hz0C : z0 ∈ C0) (hadj_zz0 : G.Adj z z0) (hadj_uz0 : G.Adj u z0)
    (hZ0_eq : ∀ w ∈ C0, G.Adj z w → w = z0)
    (hU0_eq : ∀ w ∈ C0, G.Adj u w → w = z0)
    (hZ1_empty : ∀ w ∈ C1, ¬ G.Adj z w)
    (hnzu : ¬ G.Adj z u) :
    (2 * s : ℝ) ≤ Ls G := by
  classical
  have hpart' : ∀ v : V, v = z ∨ v = u ∨ v ∈ C0 ∨ v ∈ C1 := by
    intro v
    by_cases h1 : v = z
    · exact Or.inl h1
    · by_cases h2 : v = u
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (hpart v h1 h2))
  let N0 := G.neighborFinset z0 ∩ C0
  let U1 := G.neighborFinset u ∩ C1
  have hN0_card : s - 2 ≤ N0.card := by
    have hsub : G.neighborFinset z0 ⊆ insert z (insert u N0) := by
      intro w hw
      have hadj : G.Adj z0 w := (G.mem_neighborFinset z0 w).mp hw
      rcases hpart' w with hzz | huu | hw0 | hw1
      · rw [hzz] at hadj ⊢; exact mem_insert_self z _
      · rw [huu] at hadj ⊢; exact mem_insert_of_mem (mem_insert_self u _)
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr ⟨hw, hw0⟩))
      · exact absurd hadj (hno01 z0 hz0C w hw1)
    have h1 := card_le_card hsub; have h2 := card_insert_le (a := z) (s := insert u N0); have h3 := card_insert_le u N0
    have hdeg := hrest z0 (fun h => hz0 (h ▸ hz0C)); rw [← G.card_neighborFinset_eq_degree] at hdeg
    omega
  have hU1_card : s - 1 ≤ U1.card := by
    have hsub : G.neighborFinset u ⊆ insert z0 U1 := by
      intro w hw
      have hadj : G.Adj u w := (G.mem_neighborFinset u w).mp hw
      rcases hpart' w with hzz | huu | hw0 | hw1
      · rw [hzz] at hadj ⊢; exact absurd hadj.symm hnzu
      · rw [huu] at hadj ⊢; exact absurd hadj (G.irrefl)
      · rw [hU0_eq w hw0 hadj]; exact mem_insert_self z0 _
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hw, hw1⟩)
    have h1 := card_le_card hsub; have h2 := card_insert_le z0 U1
    have hdeg := hrest u huz; rw [← G.card_neighborFinset_eq_degree] at hdeg
    omega
  have hC0_ge : s + 1 ≤ C0.card := by
    have hne : (C0.erase z0).Nonempty := by
      have hsub : N0 ⊆ C0.erase z0 := fun w hw =>
        mem_erase.mpr ⟨((G.mem_neighborFinset z0 w).mp (mem_inter.mp hw).1).ne.symm, (mem_inter.mp hw).2⟩
      exact card_pos.mp (by have := card_le_card hsub; omega)
    obtain ⟨w, hw⟩ := hne
    have hwC0 : w ∈ C0 := (mem_erase.mp hw).2; have hwne : w ≠ z0 := (mem_erase.mp hw).1
    have hsub : G.neighborFinset w ⊆ C0.erase w := by
      intro y hy; have hadj : G.Adj w y := (G.mem_neighborFinset w y).mp hy
      rcases hpart' y with hzz | huu | hy0 | hy1
      · rw [hzz] at hadj ⊢; exact absurd (hZ0_eq w hwC0 hadj.symm) hwne
      · rw [huu] at hadj ⊢; exact absurd (hU0_eq w hwC0 hadj.symm) hwne
      · exact mem_erase.mpr ⟨hadj.ne.symm, hy0⟩
      · exact absurd hadj (hno01 w hwC0 y hy1)
    have h1 := card_le_card hsub; rw [card_erase_of_mem hwC0] at h1
    have hdeg := hrest w (fun h => hz0 (h ▸ hwC0)); rw [← G.card_neighborFinset_eq_degree] at hdeg
    omega
  have hC1_ge : s ≤ C1.card := by
    have hU1le : U1.card ≤ C1.card := card_le_card inter_subset_right
    obtain ⟨w, hwC1⟩ := card_pos.mp (by omega : 0 < C1.card)
    have hsub : G.neighborFinset w ⊆ insert u (C1.erase w) := by
      intro y hy; have hadj : G.Adj w y := (G.mem_neighborFinset w y).mp hy
      rcases hpart' y with hzz | huu | hy0 | hy1
      · rw [hzz] at hadj ⊢; exact absurd hadj.symm (hZ1_empty w hwC1)
      · rw [huu] at hadj ⊢; exact mem_insert_self u _
      · exact absurd hadj.symm (hno01 y hy0 w hwC1)
      · exact mem_insert_of_mem (mem_erase.mpr ⟨hadj.ne.symm, hy1⟩)
    have h1 := card_le_card hsub; have h2 := card_insert_le (a := u) (s := C1.erase w); rw [card_erase_of_mem hwC1] at h2
    have hdeg := hrest w (fun h => hz1 (h ▸ hwC1)); rw [← G.card_neighborFinset_eq_degree] at hdeg
    omega
  set a1 := C0.card - s; set a2 := C1.card - s
  have ha_sum : a1 + a2 = Δ - 2 := by omega
  let B0 := C0 \ insert z0 N0
  have hB0c : B0.card = (C0 \ insert z0 N0).card := rfl
  have hB0_card : B0.card ≤ a1 + 1 := by
    have hsub : insert z0 N0 ⊆ C0 := insert_subset hz0C inter_subset_right
    have hz0_nN0 : z0 ∉ N0 := fun h => G.irrefl ((G.mem_neighborFinset z0 z0).mp (mem_inter.mp h).1)
    have := Finset.card_sdiff_of_subset hsub; rw [card_insert_of_notMem hz0_nN0] at this; omega
  have hB0_miss : ∀ w ∈ B0, (N0.filter (fun x => ¬ G.Adj x w)).card ≤ a1 - 1 := by
    intro w hw
    have hwC0 : w ∈ C0 := (mem_sdiff.mp hw).1; have hw_not : w ∉ insert z0 N0 := (mem_sdiff.mp hw).2
    have hwne : w ≠ z0 := fun h => hw_not (h ▸ mem_insert_self z0 N0)
    have hNw_sub : G.neighborFinset w ⊆ C0.erase w := by
      intro y hy; have hadj : G.Adj w y := (G.mem_neighborFinset w y).mp hy
      rcases hpart' y with hzz | huu | hy0 | hy1
      · rw [hzz] at hadj ⊢; exact absurd (hZ0_eq w hwC0 hadj.symm) hwne
      · rw [huu] at hadj ⊢; exact absurd (hU0_eq w hwC0 hadj.symm) hwne
      · exact mem_erase.mpr ⟨hadj.ne.symm, hy0⟩
      · exact absurd hadj (hno01 w hwC0 y hy1)
    have hsub : N0.filter (fun x => ¬ G.Adj x w) ⊆ (C0.erase w) \ G.neighborFinset w := by
      intro x hx; have hxN0 : x ∈ N0 := (mem_filter.mp hx).1; have hna : ¬ G.Adj x w := (mem_filter.mp hx).2
      have hxne : x ≠ w := fun h => hw_not (mem_insert_of_mem (h ▸ hxN0))
      exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxne, (inter_subset_right : N0 ⊆ C0) hxN0⟩,
        fun hm => hna ((G.mem_neighborFinset w x).mp hm).symm⟩
    have h1 := card_le_card hsub; rw [Finset.card_sdiff_of_subset hNw_sub, card_erase_of_mem hwC0] at h1
    have hdeg := hrest w (fun h => hz0 (h ▸ hwC0)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  set m1 := (a1 + 1) * (a1 - 1) / (s - 2)
  have hineq0 : B0.card * (a1 - 1) < (m1 + 1) * N0.card := by
    have h1 : B0.card * (a1 - 1) ≤ (a1 + 1) * (a1 - 1) := Nat.mul_le_mul_right _ hB0_card
    have h2 : (a1 + 1) * (a1 - 1) < (m1 + 1) * (s - 2) := by
      have hdm := Nat.div_add_mod ((a1 + 1) * (a1 - 1)) (s - 2)
      have hml := Nat.mod_lt ((a1 + 1) * (a1 - 1)) (show 0 < s - 2 by omega)
      have hkey : (a1 + 1) * (a1 - 1) <
          (s - 2) * ((a1 + 1) * (a1 - 1) / (s - 2)) + (s - 2) := by omega
      have hdef : m1 = (a1 + 1) * (a1 - 1) / (s - 2) := rfl
      rw [hdef]
      have harith : ((a1 + 1) * (a1 - 1) / (s - 2) + 1) * (s - 2)
          = (s - 2) * ((a1 + 1) * (a1 - 1) / (s - 2)) + (s - 2) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (s - 2) ((a1 + 1) * (a1 - 1) / (s - 2))]
      rw [harith]; exact hkey
    have h3 : (m1 + 1) * (s - 2) ≤ (m1 + 1) * N0.card := Nat.mul_le_mul_left _ hN0_card
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
  obtain ⟨v1, hv1N0, hM1_le⟩ := exists_single_avg G N0 B0 hB0_miss hineq0
  let B1 := C1 \ U1
  have hB1_card : B1.card ≤ a2 + 1 := by
    have hs1 : B1.card = C1.card - U1.card := Finset.card_sdiff_of_subset (inter_subset_right : U1 ⊆ C1)
    omega
  have hB1_miss : ∀ w ∈ B1, (U1.filter (fun x => ¬ G.Adj x w)).card ≤ a2 - 1 := by
    intro w hw
    have hwC1 : w ∈ C1 := (mem_sdiff.mp hw).1; have hw_nU1 : w ∉ U1 := (mem_sdiff.mp hw).2
    have hNw_sub : G.neighborFinset w ⊆ C1.erase w := by
      intro y hy; have hadj : G.Adj w y := (G.mem_neighborFinset w y).mp hy
      rcases hpart' y with hzz | huu | hy0 | hy1
      · rw [hzz] at hadj ⊢; exact absurd hadj.symm (hZ1_empty w hwC1)
      · rw [huu] at hadj ⊢
        exact absurd (mem_inter.mpr ⟨(G.mem_neighborFinset u w).mpr hadj.symm, hwC1⟩) hw_nU1
      · exact absurd hadj.symm (hno01 y hy0 w hwC1)
      · exact mem_erase.mpr ⟨hadj.ne.symm, hy1⟩
    have hsub : U1.filter (fun x => ¬ G.Adj x w) ⊆ (C1.erase w) \ G.neighborFinset w := by
      intro x hx; have hxU1 : x ∈ U1 := (mem_filter.mp hx).1; have hna : ¬ G.Adj x w := (mem_filter.mp hx).2
      have hxne : x ≠ w := fun h => hw_nU1 (h ▸ hxU1)
      exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxne, (inter_subset_right : U1 ⊆ C1) hxU1⟩,
        fun hm => hna ((G.mem_neighborFinset w x).mp hm).symm⟩
    have h1 := card_le_card hsub; rw [Finset.card_sdiff_of_subset hNw_sub, card_erase_of_mem hwC1] at h1
    have hdeg := hrest w (fun h => hz1 (h ▸ hwC1)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  set m2 := (a2 + 1) * (a2 - 1) / (s - 1)
  have hineq1 : B1.card * (a2 - 1) < (m2 + 1) * U1.card := by
    have h1 : B1.card * (a2 - 1) ≤ (a2 + 1) * (a2 - 1) := Nat.mul_le_mul_right _ hB1_card
    have h2 : (a2 + 1) * (a2 - 1) < (m2 + 1) * (s - 1) := by
      have hdm := Nat.div_add_mod ((a2 + 1) * (a2 - 1)) (s - 1)
      have hml := Nat.mod_lt ((a2 + 1) * (a2 - 1)) (show 0 < s - 1 by omega)
      have hkey : (a2 + 1) * (a2 - 1) <
          (s - 1) * ((a2 + 1) * (a2 - 1) / (s - 1)) + (s - 1) := by omega
      have hdef : m2 = (a2 + 1) * (a2 - 1) / (s - 1) := rfl
      rw [hdef]
      have harith : ((a2 + 1) * (a2 - 1) / (s - 1) + 1) * (s - 1)
          = (s - 1) * ((a2 + 1) * (a2 - 1) / (s - 1)) + (s - 1) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (s - 1) ((a2 + 1) * (a2 - 1) / (s - 1))]
      rw [harith]; exact hkey
    have h3 : (m2 + 1) * (s - 1) ≤ (m2 + 1) * U1.card := Nat.mul_le_mul_left _ hU1_card
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
  obtain ⟨v2, hv2U1, hM2_le⟩ := exists_single_avg G U1 B1 hB1_miss hineq1
  let M1 := B0.filter (fun w => ¬ G.Adj v1 w); let M2 := B1.filter (fun w => ¬ G.Adj v2 w)
  have hpick1_ex : ∀ w ∈ M1, ∃ y ∈ N0, G.Adj w y := by
    intro w hw; have h1 := hB0_miss w (mem_filter.mp hw).1
    have h2 := Finset.card_filter_add_card_filter_not (s := N0) (p := fun x => G.Adj x w)
    obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < (N0.filter (fun x => G.Adj x w)).card)
    exact ⟨y, (mem_filter.mp hy).1, (mem_filter.mp hy).2.symm⟩
  have hpick2_ex : ∀ w ∈ M2, ∃ y ∈ U1, G.Adj w y := by
    intro w hw; have h1 := hB1_miss w (mem_filter.mp hw).1
    have h2 := Finset.card_filter_add_card_filter_not (s := U1) (p := fun x => G.Adj x w)
    obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < (U1.filter (fun x => G.Adj x w)).card)
    exact ⟨y, (mem_filter.mp hy).1, (mem_filter.mp hy).2.symm⟩
  let pick1 : V → V := fun w => if h : w ∈ M1 then (hpick1_ex w h).choose else v1
  let pick2 : V → V := fun w => if h : w ∈ M2 then (hpick2_ex w h).choose else v2
  let D0 : Finset V := {z0, u, v1, v2}
  let D : Finset V := D0 ∪ M1.image pick1 ∪ M2.image pick2
  have hD0_conn : IsConnectedSet G D0 := by
    have h0 : IsConnectedSet G ({z0} : Finset V) := ⟨⟨z0, mem_singleton_self z0⟩, fun x hx y hy => by
      rw [mem_singleton.mp hx, mem_singleton.mp hy]; exact rIn_refl G _ (mem_singleton_self z0)⟩
    have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z0) hadj_uz0
    have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self z0))
      ((G.mem_neighborFinset z0 v1).mp (mem_inter.mp hv1N0).1).symm
    have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_of_mem (mem_insert_self u {z0}))
      ((G.mem_neighborFinset u v2).mp (mem_inter.mp hv2U1).1).symm
    convert h3 using 1; ext x; simp [D0]; tauto
  have hD1_conn : IsConnectedSet G (D0 ∪ M1.image pick1) := by
    refine isConnectedSet_union_of_each_adj G hD0_conn fun e he => ?_
    obtain ⟨w, hw, rfl⟩ := mem_image.mp he
    have hyN0 : pick1 w ∈ N0 := by dsimp only [pick1]; rw [dif_pos hw]; exact (hpick1_ex w hw).choose_spec.1
    exact ⟨z0, by simp [D0], Or.inr ((G.mem_neighborFinset z0 _).mp (mem_inter.mp hyN0).1).symm⟩
  have hD_conn : IsConnectedSet G D := by
    refine isConnectedSet_union_of_each_adj G hD1_conn fun e he => ?_
    obtain ⟨w, hw, rfl⟩ := mem_image.mp he
    have hyU1 : pick2 w ∈ U1 := by dsimp only [pick2]; rw [dif_pos hw]; exact (hpick2_ex w hw).choose_spec.1
    exact ⟨u, mem_union_left _ (by simp [D0]), Or.inr ((G.mem_neighborFinset u _).mp (mem_inter.mp hyU1).1).symm⟩
  have hD_dom : IsDomSet G D := by
    intro v
    rcases hpart' v with hzz | huu | hv0 | hv1
    · rw [hzz]
      exact ⟨z0, mem_union_left _ (mem_union_left _ (by simp [D0])),
        mem_insert_of_mem ((G.mem_neighborFinset z z0).mpr hadj_zz0)⟩
    · rw [huu]
      exact ⟨u, mem_union_left _ (mem_union_left _ (by simp [D0])), mem_insert_self u _⟩
    · by_cases hvN : v ∈ insert z0 N0
      · rcases mem_insert.mp hvN with hvv | hvN'
        · rw [hvv]
          exact ⟨z0, mem_union_left _ (mem_union_left _ (by simp [D0])), mem_insert_self z0 _⟩
        · exact ⟨z0, mem_union_left _ (mem_union_left _ (by simp [D0])),
            mem_insert_of_mem ((G.mem_neighborFinset v z0).mpr ((G.mem_neighborFinset z0 v).mp (mem_inter.mp hvN').1).symm)⟩
      · have hvB0 : v ∈ B0 := mem_sdiff.mpr ⟨hv0, hvN⟩
        by_cases ha : G.Adj v1 v
        · exact ⟨v1, mem_union_left _ (mem_union_left _ (by simp [D0])),
            mem_insert_of_mem ((G.mem_neighborFinset v v1).mpr ha.symm)⟩
        · have hvM : v ∈ M1 := mem_filter.mpr ⟨hvB0, ha⟩
          have hadj : G.Adj v (pick1 v) := by dsimp only [pick1]; rw [dif_pos hvM]; exact (hpick1_ex v hvM).choose_spec.2
          exact ⟨pick1 v, mem_union_left _ (mem_union_right _ (mem_image_of_mem pick1 hvM)),
            mem_insert_of_mem ((G.mem_neighborFinset v _).mpr hadj)⟩
    · by_cases hvU : v ∈ U1
      · exact ⟨u, mem_union_left _ (mem_union_left _ (by simp [D0])),
          mem_insert_of_mem ((G.mem_neighborFinset v u).mpr ((G.mem_neighborFinset u v).mp (mem_inter.mp hvU).1).symm)⟩
      · have hvB1 : v ∈ B1 := mem_sdiff.mpr ⟨hv1, hvU⟩
        by_cases ha : G.Adj v2 v
        · exact ⟨v2, mem_union_left _ (mem_union_left _ (by simp [D0])),
            mem_insert_of_mem ((G.mem_neighborFinset v v2).mpr ha.symm)⟩
        · have hvM : v ∈ M2 := mem_filter.mpr ⟨hvB1, ha⟩
          have hadj : G.Adj v (pick2 v) := by dsimp only [pick2]; rw [dif_pos hvM]; exact (hpick2_ex v hvM).choose_spec.2
          exact ⟨pick2 v, mem_union_right _ (mem_image_of_mem pick2 hvM),
            mem_insert_of_mem ((G.mem_neighborFinset v _).mpr hadj)⟩
  have hD_card : D.card ≤ Δ := by
    have hI6 := hI6ineq a1 a2 ha_sum (by omega)
    have hD0 : D0.card ≤ 4 := by
      calc ({z0, u, v1, v2} : Finset V).card ≤ ({u, v1, v2} : Finset V).card + 1 := card_insert_le _ _
        _ ≤ ({v1, v2} : Finset V).card + 1 + 1 := by have := card_insert_le u {v1, v2}; omega
        _ ≤ ({v2} : Finset V).card + 1 + 1 + 1 := by have := card_insert_le v1 {v2}; omega
        _ = 4 := by simp
    have h1 := card_union_le (D0 ∪ M1.image pick1) (M2.image pick2)
    have h2 := card_union_le D0 (M1.image pick1)
    have h3 := card_image_le (s := M1) (f := pick1); have h4 := card_image_le (s := M2) (f := pick2)
    change D.card ≤ Δ; dsimp only [D] at h1 ⊢
    change M1.card ≤ m1 at hM1_le; change M2.card ≤ m2 at hM2_le
    omega
  have hls := ls_ge_of_cds G D hD_conn hD_dom
  exact le_trans (by exact_mod_cast (show 2 * s ≤ Fintype.card V - D.card by omega)) hls

lemma k1_u_side_cover_s89 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z u : V) {s a m : ℕ} (hs : 8 ≤ s) (ha_hi : a ≤ s - 5)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (C : Finset V) (hzC : z ∉ C) (_ : u ∉ C)
    (hC_card : C.card = s + a)
    (hC_nbr : ∀ w ∈ C, G.neighborFinset w ⊆ insert u (C.erase w))
    (X : Finset V) (hX_ne : X.Nonempty) (hX_sub : X ⊆ G.neighborFinset u ∩ C)
    (hM_le : ((C \ (G.neighborFinset u ∩ C)).filter (fun w => ∀ x ∈ X, ¬ G.Adj x w)).card ≤ m) :
    ∃ E : Finset V, E.card ≤ X.card + m ∧ IsConnectedSet G (insert u E) ∧
      ∀ v ∈ C, ∃ d ∈ insert u E, v = d ∨ G.Adj v d := by
  classical
  let U := G.neighborFinset u ∩ C
  let M := (C \ U).filter (fun w => ∀ x ∈ X, ¬ G.Adj x w)
  obtain ⟨x0, hx0X⟩ := hX_ne
  have hx0C : x0 ∈ C := (mem_inter.mp (hX_sub hx0X)).2
  have hNx0_card : s - 1 ≤ (G.neighborFinset x0 ∩ C).card := by
    have hsub : G.neighborFinset x0 ⊆ insert u (G.neighborFinset x0 ∩ C) := fun y hy => by
      rcases mem_insert.mp (hC_nbr x0 hx0C hy) with hv2 | hyC
      · rw [hv2]; exact mem_insert_self u _
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hy, (mem_erase.mp hyC).2⟩)
    have h1 := card_le_card hsub; have h2 := card_insert_le u (G.neighborFinset x0 ∩ C)
    have hdeg := hrest x0 (fun h => hzC (h ▸ hx0C)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  have hpick_ex : ∀ w ∈ M, ∃ y ∈ G.neighborFinset x0 ∩ C, G.Adj w y := by
    intro w hw
    have hwC : w ∈ C := (mem_sdiff.mp (mem_filter.mp hw).1).1; have hwnU : w ∉ U := (mem_sdiff.mp (mem_filter.mp hw).1).2
    have hNw_sub : G.neighborFinset w ⊆ C := fun y hy => by
      rcases mem_insert.mp (hC_nbr w hwC hy) with hv3 | hyC
      · rw [hv3] at hy
        exact absurd (mem_inter.mpr ⟨(G.mem_neighborFinset u w).mpr ((G.mem_neighborFinset w u).mp hy).symm, hwC⟩) hwnU
      · exact (mem_erase.mp hyC).2
    have hNw_card : s ≤ (G.neighborFinset w ∩ C).card := by
      rw [inter_eq_left.mpr hNw_sub, G.card_neighborFinset_eq_degree]; exact hrest w (fun h => hzC (h ▸ hwC))
    have hinter : 0 < ((G.neighborFinset w ∩ C) ∩ (G.neighborFinset x0 ∩ C)).card := by
      have hu : (G.neighborFinset w ∩ C) ∪ (G.neighborFinset x0 ∩ C) ⊆ C := union_subset inter_subset_right inter_subset_right
      have h1 := card_le_card hu; have h2 := card_union_add_card_inter (G.neighborFinset w ∩ C) (G.neighborFinset x0 ∩ C); omega
    obtain ⟨y, hy⟩ := card_pos.mp hinter
    exact ⟨y, (mem_inter.mp hy).2, (G.mem_neighborFinset w y).mp (mem_inter.mp (mem_inter.mp hy).1).1⟩
  let pick : V → V := fun w => if h : w ∈ M then (hpick_ex w h).choose else x0
  let E : Finset V := X ∪ M.image pick
  have hE_card : E.card ≤ X.card + m := by
    have h1 := card_union_le X (M.image pick); have h2 := card_image_le (s := M) (f := pick)
    change (X ∪ M.image pick).card ≤ X.card + m; change M.card ≤ m at hM_le; omega
  have huX_conn : IsConnectedSet G (insert u X) := by
    have h0 : IsConnectedSet G ({u} : Finset V) := ⟨⟨u, mem_singleton_self u⟩, fun a ha b hb => by
      rw [mem_singleton.mp ha, mem_singleton.mp hb]; exact rIn_refl G _ (mem_singleton_self u)⟩
    have hun := isConnectedSet_union_of_each_adj G h0 (E := X) fun x hx =>
      ⟨u, mem_singleton_self u, Or.inr ((G.mem_neighborFinset u x).mp (mem_inter.mp (hX_sub hx)).1).symm⟩
    convert hun using 1; ext y; simp
  have hconn : IsConnectedSet G (insert u E) := by
    have hun := isConnectedSet_union_of_each_adj G huX_conn (E := M.image pick) fun e he => by
      obtain ⟨w, hw, rfl⟩ := mem_image.mp he
      have hy : pick w ∈ G.neighborFinset x0 ∩ C := by dsimp only [pick]; rw [dif_pos hw]; exact (hpick_ex w hw).choose_spec.1
      exact ⟨x0, mem_insert_of_mem hx0X, Or.inr ((G.mem_neighborFinset x0 _).mp (mem_inter.mp hy).1).symm⟩
    convert hun using 1; ext y; simp [E]
  refine ⟨E, hE_card, hconn, fun v hvC => ?_⟩
  by_cases hvU : v ∈ U
  · exact ⟨u, mem_insert_self u E, Or.inr ((G.mem_neighborFinset u v).mp (mem_inter.mp hvU).1).symm⟩
  · by_cases hex : ∃ x ∈ X, G.Adj x v
    · obtain ⟨x, hxX, hxv⟩ := hex; exact ⟨x, mem_insert_of_mem (mem_union_left _ hxX), Or.inr hxv.symm⟩
    · push Not at hex
      have hvM : v ∈ M := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvC, hvU⟩, hex⟩
      have hadj : G.Adj v (pick v) := by dsimp only [pick]; rw [dif_pos hvM]; exact (hpick_ex v hvM).choose_spec.2
      exact ⟨pick v, mem_insert_of_mem (mem_union_right _ (mem_image_of_mem pick hvM)), Or.inr hadj⟩

lemma k1_u_side_cover_one_s89 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z u : V) {s a : ℕ} (hs : 8 ≤ s) (ha_hi : a ≤ s - 5)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (C : Finset V) (hzC : z ∉ C) (huC : u ∉ C) (hC_card : C.card = s + a)
    (hC_nbr : ∀ w ∈ C, G.neighborFinset w ⊆ insert u (C.erase w))
    (hU_ne : (G.neighborFinset u ∩ C).Nonempty) :
    ∃ E : Finset V, E.card ≤ 1 + a ∧ IsConnectedSet G (insert u E) ∧
      ∀ v ∈ C, ∃ d ∈ insert u E, v = d ∨ G.Adj v d := by
  classical
  obtain ⟨v0, hv0U⟩ := hU_ne; have hv0C : v0 ∈ C := (mem_inter.mp hv0U).2
  have hM_le : ((C \ (G.neighborFinset u ∩ C)).filter (fun w => ∀ x ∈ ({v0} : Finset V), ¬ G.Adj x w)).card ≤ a := by
    have hsub : ((C \ (G.neighborFinset u ∩ C)).filter (fun w => ∀ x ∈ ({v0} : Finset V), ¬ G.Adj x w)) ⊆
        C \ insert v0 (G.neighborFinset v0 ∩ C) := by
      intro w hw
      have hwC : w ∈ C := (mem_sdiff.mp (mem_filter.mp hw).1).1
      have hwnU : w ∉ G.neighborFinset u ∩ C := (mem_sdiff.mp (mem_filter.mp hw).1).2
      have hna : ¬ G.Adj v0 w := (mem_filter.mp hw).2 v0 (mem_singleton_self v0)
      refine mem_sdiff.mpr ⟨hwC, fun hm => ?_⟩
      rcases mem_insert.mp hm with hmm | hm'
      · exact hwnU (hmm ▸ hv0U)
      · exact hna ((G.mem_neighborFinset v0 w).mp (mem_inter.mp hm').1)
    have h1 := card_le_card hsub
    have hv0_not : v0 ∉ G.neighborFinset v0 ∩ C := fun h => G.irrefl ((G.mem_neighborFinset v0 v0).mp (mem_inter.mp h).1)
    have h2 : (C \ insert v0 (G.neighborFinset v0 ∩ C)).card
        = C.card - (insert v0 (G.neighborFinset v0 ∩ C)).card :=
      Finset.card_sdiff_of_subset (insert_subset hv0C inter_subset_right)
    rw [card_insert_of_notMem hv0_not] at h2
    have hNv0 : s - 1 ≤ (G.neighborFinset v0 ∩ C).card := by
      have h3 : G.neighborFinset v0 ⊆ insert u (G.neighborFinset v0 ∩ C) := fun y hy => by
        rcases mem_insert.mp (hC_nbr v0 hv0C hy) with hv4 | hyC
        · rw [hv4]; exact mem_insert_self u _
        · exact mem_insert_of_mem (mem_inter.mpr ⟨hy, (mem_erase.mp hyC).2⟩)
      have h4 := card_le_card h3; have h5 := card_insert_le u (G.neighborFinset v0 ∩ C)
      have hdeg := hrest v0 (fun h => hzC (h ▸ hv0C)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
    omega
  obtain ⟨E, hEc, hEconn, hEdom⟩ := k1_u_side_cover_s89 G z u hs ha_hi hrest C hzC huC hC_card hC_nbr
    {v0} ⟨v0, mem_singleton_self v0⟩ (singleton_subset_iff.mpr hv0U) hM_le
  rw [card_singleton] at hEc; exact ⟨E, hEc, hEconn, hEdom⟩

lemma k1_u_cheap_side_s89 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z u : V) {s Δ a0 a1 : ℕ} (hs : 8 ≤ s) (hΔ5 : 5 ≤ Δ) (hΔ_sub1 : Δ ≤ s - 1)
    (hI7b : ∀ a1 d1, 4 ≤ a1 → a1 ≤ Δ - 5 → s - 1 ≤ 2 * d1 → d1 ≤ s + a1 →
      (s + a1 - d1) * ((a1 - 1) * (a1 - 2) * (a1 - 3)) < (a1 - 2) * (d1 * (d1 - 1) * (d1 - 2)))
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (C0 C1 : Finset V) (hz0 : z ∉ C0) (hz1 : z ∉ C1) (hu0 : u ∉ C0) (hu1 : u ∉ C1)
    (hC0_card : C0.card = s + a0) (hC1_card : C1.card = s + a1) (ha_sum : a0 + a1 = Δ - 2)
    (hC0_nbr : ∀ w ∈ C0, G.neighborFinset w ⊆ insert u (C0.erase w))
    (hC1_nbr : ∀ w ∈ C1, G.neighborFinset w ⊆ insert u (C1.erase w))
    (hU0_ne : (G.neighborFinset u ∩ C0).Nonempty) (hU1_ne : (G.neighborFinset u ∩ C1).Nonempty)
    (hd_sum : s - 1 ≤ (G.neighborFinset u ∩ C0).card + (G.neighborFinset u ∩ C1).card) :
    (∃ E : Finset V, E.card ≤ a0 ∧ IsConnectedSet G (insert u E) ∧
      ∀ v ∈ C0, ∃ d ∈ insert u E, v = d ∨ G.Adj v d) ∨
    (∃ E : Finset V, E.card ≤ a1 ∧ IsConnectedSet G (insert u E) ∧
      ∀ v ∈ C1, ∃ d ∈ insert u E, v = d ∨ G.Adj v d) := by
  classical
  have hcheap_side : ∀ (C : Finset V) (a : ℕ), z ∉ C → u ∉ C → C.card = s + a → a ≤ Δ - 2 →
      (∀ w ∈ C, G.neighborFinset w ⊆ insert u (C.erase w)) → (G.neighborFinset u ∩ C).Nonempty →
      (a = 0 ∨ a = 1 ∨ (a = 2 ∧ 2 ≤ (G.neighborFinset u ∩ C).card) ∨
        (2 ≤ a ∧ a ≤ Δ - 4 ∧ s - 2 ≤ (G.neighborFinset u ∩ C).card) ∨
        (3 ≤ a ∧ a ≤ Δ - 5 ∧ s - 1 ≤ 2 * (G.neighborFinset u ∩ C).card)) →
      ∃ E : Finset V, E.card ≤ a ∧ IsConnectedSet G (insert u E) ∧
        ∀ v ∈ C, ∃ d ∈ insert u E, v = d ∨ G.Adj v d := by
    intro C a hzC huC hCcard ha_ub hCnbr hUne hcond
    let U := G.neighborFinset u ∩ C
    have hUc : U.card = (G.neighborFinset u ∩ C).card := rfl
    have hmiss : ∀ w ∈ C \ U, (U.filter (fun x => ¬ G.Adj x w)).card ≤ a - 1 := by
      intro w hw; have hwC : w ∈ C := (mem_sdiff.mp hw).1; have hwnU : w ∉ U := (mem_sdiff.mp hw).2
      have hNw_sub : G.neighborFinset w ⊆ C.erase w := fun y hy => by
        rcases mem_insert.mp (hCnbr w hwC hy) with hv5 | hyC
        · rw [hv5] at hy
          exact absurd (mem_inter.mpr ⟨(G.mem_neighborFinset u w).mpr ((G.mem_neighborFinset w u).mp hy).symm, hwC⟩) hwnU
        · exact hyC
      have hsub : U.filter (fun x => ¬ G.Adj x w) ⊆ (C.erase w) \ G.neighborFinset w := fun x hx => by
        have hxU : x ∈ U := (mem_filter.mp hx).1; have hxne : x ≠ w := fun h => hwnU (h ▸ hxU)
        exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxne, (mem_inter.mp hxU).2⟩,
          fun hm => (mem_filter.mp hx).2 ((G.mem_neighborFinset w x).mp hm).symm⟩
      have h1 := card_le_card hsub; rw [Finset.card_sdiff_of_subset hNw_sub, card_erase_of_mem hwC] at h1
      have hdeg := hrest w (fun h => hzC (h ▸ hwC)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
    rcases hcond with rfl | rfl | ⟨rfl, hd2⟩ | ⟨ha2, ha4, hds2⟩ | ⟨ha3, ha5, h2d⟩
    · refine ⟨∅, by simp, ⟨⟨u, mem_insert_self u ∅⟩, fun x hx y hy => by
        simp only [insert_empty_eq, mem_singleton] at hx hy; rw [hx, hy]; exact rIn_refl G _ (mem_insert_self u ∅)⟩, ?_⟩
      intro v hvC
      have hvU : v ∈ U := by
        by_contra hvnU
        have hNw_sub : G.neighborFinset v ⊆ C.erase v := fun y hy => by
          rcases mem_insert.mp (hCnbr v hvC hy) with hv6 | hyC
          · rw [hv6] at hy
            exact absurd (mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr ((G.mem_neighborFinset v u).mp hy).symm, hvC⟩) hvnU
          · exact hyC
        have h1 := card_le_card hNw_sub; rw [card_erase_of_mem hvC] at h1
        have hdeg := hrest v (fun h => hzC (h ▸ hvC)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
      exact ⟨u, mem_insert_self u ∅, Or.inr ((G.mem_neighborFinset u v).mp (mem_inter.mp hvU).1).symm⟩
    · obtain ⟨v0, hv0U⟩ := hUne
      have hM0 : ((C \ U).filter (fun w => ∀ x ∈ ({v0} : Finset V), ¬ G.Adj x w)).card ≤ 0 := by
        rw [Nat.le_zero, card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw
        have h1 := hmiss w (mem_filter.mp hw).1
        have hv0_in : v0 ∈ U.filter (fun x => ¬ G.Adj x w) := mem_filter.mpr ⟨hv0U, (mem_filter.mp hw).2 v0 (mem_singleton_self v0)⟩
        have hpos := card_pos.mpr ⟨v0, hv0_in⟩; omega
      obtain ⟨E, hEc, hEconn, hEdom⟩ := k1_u_side_cover_s89 G z u hs (by omega) hrest C hzC huC hCcard hCnbr
        {v0} ⟨v0, mem_singleton_self v0⟩ (singleton_subset_iff.mpr hv0U) hM0
      rw [card_singleton] at hEc; exact ⟨E, by omega, hEconn, hEdom⟩
    · obtain ⟨v1, hv1U, v2, hv2U, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < U.card)
      have hM0 : ((C \ U).filter (fun w => ∀ x ∈ ({v1, v2} : Finset V), ¬ G.Adj x w)).card ≤ 0 := by
        rw [Nat.le_zero, card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw
        have h1 := hmiss w (mem_filter.mp hw).1
        have hpair : ({v1, v2} : Finset V) ⊆ U.filter (fun x => ¬ G.Adj x w) := by
          intro x hx; have hx2 : x = v1 ∨ x = v2 := by simpa using hx
          rcases hx2 with hv7 | hv8
          · rw [hv7]; exact mem_filter.mpr ⟨hv1U, (mem_filter.mp hw).2 v1 (mem_insert_self v1 {v2})⟩
          · rw [hv8]; exact mem_filter.mpr ⟨hv2U, (mem_filter.mp hw).2 v2 (mem_insert_of_mem (mem_singleton_self v2))⟩
        have h2 := card_le_card hpair; rw [card_pair hne] at h2; omega
      obtain ⟨E, hEc, hEconn, hEdom⟩ := k1_u_side_cover_s89 G z u hs (by omega) hrest C hzC huC hCcard hCnbr
        {v1, v2} ⟨v1, mem_insert_self v1 {v2}⟩ (insert_subset hv1U (singleton_subset_iff.mpr hv2U)) hM0
      rw [card_pair hne] at hEc; exact ⟨E, by omega, hEconn, hEdom⟩
    · have hCU_card : (C \ U).card ≤ a + 2 := by
        have hs1 : (C \ U).card = C.card - U.card :=
          Finset.card_sdiff_of_subset (inter_subset_right : U ⊆ C)
        rw [hs1, hCcard]
        exact le_trans (Nat.sub_le_sub_left hds2 (s + a)) (by omega)
      have hineq : (C \ U).card * ((a - 1) * (a - 1 - 1)) < (a - 2 + 1) * (U.card * (U.card - 1)) := by
        have h1 : (a + 2) * (a - 2) < (s - 2) * (s - 3) := by
          have ha5' : a ≤ s - 5 := by omega
          have hA : (a + 2) * (a - 2) ≤ (s - 3) * (s - 7) :=
            Nat.mul_le_mul (by omega) (by omega)
          have hB : (s - 3) * (s - 7) < (s - 2) * (s - 3) := by
            obtain ⟨e, rfl⟩ : ∃ e, s = e + 8 := ⟨s - 8, by omega⟩
            rw [show e + 8 - 3 = e + 5 by omega, show e + 8 - 7 = e + 1 by omega,
                show e + 8 - 2 = e + 6 by omega]
            nlinarith only [hs]
          exact lt_of_le_of_lt hA hB
        have h2 : (s - 2) * (s - 3) ≤ U.card * (U.card - 1) := Nat.mul_le_mul hds2 (Nat.sub_le_sub_right hds2 1)
        have h3 : (C \ U).card * (a - 2) ≤ (a + 2) * (a - 2) := Nat.mul_le_mul_right _ hCU_card
        have h4 := Nat.mul_lt_mul_of_pos_left (show (C \ U).card * (a - 2) < U.card * (U.card - 1) by omega) (show 0 < a - 1 by omega)
        rw [show a - 1 - 1 = a - 2 by omega, show a - 2 + 1 = a - 1 by omega]; nlinarith only [h4]
      obtain ⟨v1, hv1U, v2, hv2U, hne, hM⟩ := exists_ordered_pair_avg G U U (C \ U) (Subset.refl U) hmiss hineq
      have hM' : ((C \ U).filter (fun w => ∀ x ∈ ({v1, v2} : Finset V), ¬ G.Adj x w)).card ≤ a - 2 := by
        convert hM using 2; ext w; simp
      obtain ⟨E, hEc, hEconn, hEdom⟩ := k1_u_side_cover_s89 G z u hs (by omega) hrest C hzC huC hCcard hCnbr
        {v1, v2} ⟨v1, mem_insert_self v1 {v2}⟩ (insert_subset hv1U (singleton_subset_iff.mpr hv2U)) hM'
      rw [card_pair hne] at hEc; exact ⟨E, by omega, hEconn, hEdom⟩
    · have hCU_card : (C \ U).card = s + a - U.card := by
        rw [Finset.card_sdiff_of_subset (inter_subset_right : U ⊆ C), hCcard]
      have hU_le : U.card ≤ s + a :=
        le_trans (card_le_card (inter_subset_right : U ⊆ C)) (le_of_eq hCcard)
      by_cases ha3_eq : a = 3
      · subst ha3_eq
        have hineq : (C \ U).card * (2 * (2 - 1)) < (1 + 1) * (U.card * (U.card - 1)) := by
          rw [hCU_card]
          have h1 : s + 3 < U.card * U.card := by
            have : (s - 1) * (s - 1) ≤ (2 * U.card) * (2 * U.card) := Nat.mul_le_mul h2d h2d
            zify [show 1 ≤ s by omega] at this ⊢; nlinarith only [hs, this]
          have h2 : s + 3 - U.card < U.card * (U.card - 1) := by
            zify [show 1 ≤ U.card by omega, show U.card ≤ s + 3 by omega]
            have : (s : ℤ) + 3 < (U.card : ℤ) * U.card := by exact_mod_cast h1
            nlinarith only [this]
          omega
        obtain ⟨v1, hv1U, v2, hv2U, hne, hM⟩ := exists_ordered_pair_avg G U U (C \ U) (Subset.refl U) hmiss hineq
        have hM' : ((C \ U).filter (fun w => ∀ x ∈ ({v1, v2} : Finset V), ¬ G.Adj x w)).card ≤ 1 := by
          convert hM using 2; ext w; simp
        obtain ⟨E, hEc, hEconn, hEdom⟩ := k1_u_side_cover_s89 G z u hs (by omega) hrest C hzC huC hCcard hCnbr
          {v1, v2} ⟨v1, mem_insert_self v1 {v2}⟩ (insert_subset hv1U (singleton_subset_iff.mpr hv2U)) hM'
        rw [card_pair hne] at hEc; exact ⟨E, by omega, hEconn, hEdom⟩
      · have ha4 : 4 ≤ a := by omega
        have hineq : (C \ U).card * ((a - 1) * (a - 1 - 1) * (a - 1 - 2)) <
            (a - 3 + 1) * (U.card * (U.card - 1) * (U.card - 2)) := by
          rw [hCU_card, show a - 1 - 1 = a - 2 by omega, show a - 1 - 2 = a - 3 by omega,
              show a - 3 + 1 = a - 2 by omega]
          exact hI7b a U.card ha4 ha5 h2d hU_le
        obtain ⟨v1, hv1U, v2, hv2U, v3, hv3U, hM⟩ := exists_triple_avg G U (C \ U) hmiss hineq
        have hM' : ((C \ U).filter (fun w => ∀ x ∈ ({v1, v2, v3} : Finset V), ¬ G.Adj x w)).card ≤ a - 3 := by
          convert hM using 2; ext w; simp [and_assoc]
        have hX3 : ({v1, v2, v3} : Finset V).card ≤ 3 := by
          calc ({v1, v2, v3} : Finset V).card ≤ ({v2, v3} : Finset V).card + 1 := card_insert_le _ _
            _ ≤ ({v3} : Finset V).card + 1 + 1 := by have := card_insert_le v2 {v3}; omega
            _ = 3 := by simp
        obtain ⟨E, hEc, hEconn, hEdom⟩ := k1_u_side_cover_s89 G z u hs (by omega) hrest C hzC huC hCcard hCnbr
          {v1, v2, v3} ⟨v1, mem_insert_self v1 _⟩
          (insert_subset hv1U (insert_subset hv2U (singleton_subset_iff.mpr hv3U))) hM'
        exact ⟨E, by omega, hEconn, hEdom⟩
  by_cases ha0_le1 : a0 ≤ 1
  · exact Or.inl (hcheap_side C0 a0 hz0 hu0 hC0_card (by omega) hC0_nbr hU0_ne (by omega))
  · by_cases ha1_le1 : a1 ≤ 1
    · exact Or.inr (hcheap_side C1 a1 hz1 hu1 hC1_card (by omega) hC1_nbr hU1_ne (by omega))
    · by_cases ha0_2 : a0 = 2
      · by_cases hd0_2 : 2 ≤ (G.neighborFinset u ∩ C0).card
        · exact Or.inl (hcheap_side C0 a0 hz0 hu0 hC0_card (by omega) hC0_nbr hU0_ne (Or.inr (Or.inr (Or.inl ⟨ha0_2, hd0_2⟩))))
        · exact Or.inr (hcheap_side C1 a1 hz1 hu1 hC1_card (by omega) hC1_nbr hU1_ne
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))))
      · by_cases ha1_2 : a1 = 2
        · by_cases hd1_2 : 2 ≤ (G.neighborFinset u ∩ C1).card
          · exact Or.inr (hcheap_side C1 a1 hz1 hu1 hC1_card (by omega) hC1_nbr hU1_ne (Or.inr (Or.inr (Or.inl ⟨ha1_2, hd1_2⟩))))
          · exact Or.inl (hcheap_side C0 a0 hz0 hu0 hC0_card (by omega) hC0_nbr hU0_ne
              (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))))
        · by_cases hd_cmp : (G.neighborFinset u ∩ C1).card ≤ (G.neighborFinset u ∩ C0).card
          · exact Or.inl (hcheap_side C0 a0 hz0 hu0 hC0_card (by omega) hC0_nbr hU0_ne
              (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)))))
          · exact Or.inr (hcheap_side C1 a1 hz1 hu1 hC1_card (by omega) hC1_nbr hU1_ne
              (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)))))

lemma k1_cds_u_cut_s89 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z u : V) {s Δ : ℕ} (hs : 8 ≤ s) (hΔ5 : 5 ≤ Δ) (hΔ_sub1 : Δ ≤ s - 1)
    (hI7b : ∀ a1 d1, 4 ≤ a1 → a1 ≤ Δ - 5 → s - 1 ≤ 2 * d1 → d1 ≤ s + a1 →
      (s + a1 - d1) * ((a1 - 1) * (a1 - 2) * (a1 - 3)) < (a1 - 2) * (d1 * (d1 - 1) * (d1 - 2)))
    (hn : Fintype.card V = 2 * s + Δ)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (C0 C1 : Finset V) (hz0 : z ∉ C0) (hz1 : z ∉ C1) (hu0 : u ∉ C0) (hu1 : u ∉ C1) (huz : u ≠ z)
    (hpart : ∀ v : V, v ≠ z → v ≠ u → v ∈ C0 ∨ v ∈ C1)
    (hcard_sum : C0.card + C1.card = 2 * s + Δ - 2)
    (hC0_le : C0.card ≤ 2 * s - 5) (hC1_le : C1.card ≤ 2 * s - 5)
    (hno01 : ∀ a ∈ C0, ∀ b ∈ C1, ¬ G.Adj a b)
    (hU0_ne : (G.neighborFinset u ∩ C0).Nonempty)
    (hU1_ne : (G.neighborFinset u ∩ C1).Nonempty)
    (hZ0_empty : ∀ w ∈ C0, ¬ G.Adj z w)
    (hZ1_empty : ∀ w ∈ C1, ¬ G.Adj z w)
    (hadj_zu : G.Adj z u) :
    (2 * s : ℝ) ≤ Ls G := by
  classical
  have hpart' : ∀ v : V, v = z ∨ v = u ∨ v ∈ C0 ∨ v ∈ C1 := by
    intro v
    by_cases h1 : v = z
    · exact Or.inl h1
    · by_cases h2 : v = u
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (hpart v h1 h2))
  have hC0_nbr : ∀ w ∈ C0, G.neighborFinset w ⊆ insert u (C0.erase w) := fun w hw y hy => by
    have hadj : G.Adj w y := (G.mem_neighborFinset w y).mp hy
    rcases hpart' y with hzz | huu | hy0 | hy1
    · rw [hzz] at hadj; exact absurd hadj.symm (hZ0_empty w hw)
    · rw [huu]; exact mem_insert_self u _
    · exact mem_insert_of_mem (mem_erase.mpr ⟨hadj.ne.symm, hy0⟩)
    · exact absurd hadj (hno01 w hw y hy1)
  have hC1_nbr : ∀ w ∈ C1, G.neighborFinset w ⊆ insert u (C1.erase w) := fun w hw y hy => by
    have hadj : G.Adj w y := (G.mem_neighborFinset w y).mp hy
    rcases hpart' y with hzz | huu | hy0 | hy1
    · rw [hzz] at hadj; exact absurd hadj.symm (hZ1_empty w hw)
    · rw [huu]; exact mem_insert_self u _
    · exact absurd hadj.symm (hno01 y hy0 w hw)
    · exact mem_insert_of_mem (mem_erase.mpr ⟨hadj.ne.symm, hy1⟩)
  have hC0_ge : s ≤ C0.card := by
    obtain ⟨w, hw⟩ := hU0_ne; have hwC : w ∈ C0 := (mem_inter.mp hw).2
    have h1 := card_le_card (hC0_nbr w hwC); have h2 := card_insert_le u (C0.erase w); rw [card_erase_of_mem hwC] at h2
    have hdeg := hrest w (fun h => hz0 (h ▸ hwC)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  have hC1_ge : s ≤ C1.card := by
    obtain ⟨w, hw⟩ := hU1_ne; have hwC : w ∈ C1 := (mem_inter.mp hw).2
    have h1 := card_le_card (hC1_nbr w hwC); have h2 := card_insert_le u (C1.erase w); rw [card_erase_of_mem hwC] at h2
    have hdeg := hrest w (fun h => hz1 (h ▸ hwC)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  have hd_sum : s - 1 ≤ (G.neighborFinset u ∩ C0).card + (G.neighborFinset u ∩ C1).card := by
    have hsub : G.neighborFinset u ⊆ insert z ((G.neighborFinset u ∩ C0) ∪ (G.neighborFinset u ∩ C1)) := fun y hy => by
      have hadj : G.Adj u y := (G.mem_neighborFinset u y).mp hy
      rcases hpart' y with hzz | huu | hy0 | hy1
      · rw [hzz]; exact mem_insert_self z _
      · rw [huu] at hadj; exact absurd hadj (G.irrefl)
      · exact mem_insert_of_mem (mem_union_left _ (mem_inter.mpr ⟨hy, hy0⟩))
      · exact mem_insert_of_mem (mem_union_right _ (mem_inter.mpr ⟨hy, hy1⟩))
    have h1 := card_le_card hsub
    have h2 : (insert z ((G.neighborFinset u ∩ C0) ∪ (G.neighborFinset u ∩ C1))).card
        ≤ ((G.neighborFinset u ∩ C0) ∪ (G.neighborFinset u ∩ C1)).card + 1 :=
      card_insert_le z _
    have h4 := card_union_le (G.neighborFinset u ∩ C0) (G.neighborFinset u ∩ C1)
    have hdeg := hrest u huz; rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  set a0 := C0.card - s; set a1 := C1.card - s
  have ha_sum : a0 + a1 = Δ - 2 := by omega
  have hboth : ∃ E0 E1 : Finset V, E0.card + E1.card ≤ Δ - 1 ∧
      IsConnectedSet G (insert u E0) ∧ IsConnectedSet G (insert u E1) ∧
      (∀ v ∈ C0, ∃ d ∈ insert u E0, v = d ∨ G.Adj v d) ∧
      (∀ v ∈ C1, ∃ d ∈ insert u E1, v = d ∨ G.Adj v d) := by
    rcases k1_u_cheap_side_s89 G z u hs hΔ5 hΔ_sub1 hI7b hrest C0 C1 hz0 hz1 hu0 hu1
      (by omega) (by omega) ha_sum hC0_nbr hC1_nbr hU0_ne hU1_ne hd_sum with
      ⟨E0, hE0c, hE0conn, hE0dom⟩ | ⟨E1, hE1c, hE1conn, hE1dom⟩
    · obtain ⟨E1, hE1c, hE1conn, hE1dom⟩ :=
        k1_u_side_cover_one_s89 G z u (a := a1) hs (by omega) hrest C1 hz1 hu1 (by omega) hC1_nbr hU1_ne
      exact ⟨E0, E1, by omega, hE0conn, hE1conn, hE0dom, hE1dom⟩
    · obtain ⟨E0, hE0c, hE0conn, hE0dom⟩ :=
        k1_u_side_cover_one_s89 G z u (a := a0) hs (by omega) hrest C0 hz0 hu0 (by omega) hC0_nbr hU0_ne
      exact ⟨E0, E1, by omega, hE0conn, hE1conn, hE0dom, hE1dom⟩
  obtain ⟨E0, E1, hEc, hE0conn, hE1conn, hE0dom, hE1dom⟩ := hboth
  let D : Finset V := insert u E0 ∪ insert u E1
  have hD_card : D.card ≤ Δ := by
    have h1 : D = insert u (E0 ∪ E1) := by ext x; simp [D]
    rw [h1]; have h2 := card_insert_le u (E0 ∪ E1); have h3 := card_union_le E0 E1; omega
  have hD_conn : IsConnectedSet G D := by
    refine ⟨⟨u, mem_union_left _ (mem_insert_self u E0)⟩, ?_⟩
    have hreach : ∀ x ∈ D, ReachIn G D x u := by
      intro x hx
      rcases mem_union.mp hx with h0 | h1
      · obtain ⟨p, hp⟩ := hE0conn.2 x h0 u (mem_insert_self u E0)
        exact ⟨p, fun w hw => mem_union_left _ (hp w hw)⟩
      · obtain ⟨p, hp⟩ := hE1conn.2 x h1 u (mem_insert_self u E1)
        exact ⟨p, fun w hw => mem_union_right _ (hp w hw)⟩
    intro x hx y hy; exact rIn_trans G D (hreach x hx) (rIn_symm G D (hreach y hy))
  have hD_dom : IsDomSet G D := by
    intro v
    rcases hpart' v with hzz | huu | hv0 | hv1
    · rw [hzz]
      exact ⟨u, mem_union_left _ (mem_insert_self u E0), mem_insert_of_mem ((G.mem_neighborFinset z u).mpr hadj_zu)⟩
    · rw [huu]
      exact ⟨u, mem_union_left _ (mem_insert_self u E0), mem_insert_self u _⟩
    · obtain ⟨d, hd, h⟩ := hE0dom v hv0
      rcases h with hv9 | hadj
      · rw [hv9]; exact ⟨d, mem_union_left _ hd, mem_insert_self d _⟩
      · exact ⟨d, mem_union_left _ hd, mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hadj)⟩
    · obtain ⟨d, hd, h⟩ := hE1dom v hv1
      rcases h with hv10 | hadj
      · rw [hv10]; exact ⟨d, mem_union_right _ hd, mem_insert_self d _⟩
      · exact ⟨d, mem_union_right _ hd, mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hadj)⟩
  have hls := ls_ge_of_cds G D hD_conn hD_dom
  exact le_trans (by exact_mod_cast (show 2 * s ≤ Fintype.card V - D.card by omega)) hls

/-- **End-to-end `k = 1` closure for `s ∈ {8, 9}`, `5 ≤ Δ ≤ s - 1`** (0 sorry). -/
theorem delZ_k1_close_s89 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s Δ : ℕ}
    (hs : s = 8 ∨ s = 9) (hΔ5 : 5 ≤ Δ) (hΔ_sub1 : Δ ≤ s - 1)
    (hn : Fintype.card V = 2 * s + Δ)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hLs : Ls G < 2 * (s : ℝ))
    (S : Finset V) (hzS : z ∉ S) (hScard : S.card = 1)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 2)
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    IsTraceable G := by
  classical
  have hs8 : 8 ≤ s := by omega
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hScard
  have huz : u ≠ z := fun h => hzS (h ▸ mem_singleton_self u)
  let C0 : Finset V := Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ ({u} : Finset V), f ⟨w, h⟩ = 0)
  let C1 : Finset V := Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ ({u} : Finset V), f ⟨w, h⟩ = 1)
  have hz0 : z ∉ C0 := fun h => by simp only [C0, mem_filter] at h; exact h.2.choose.1 rfl
  have hz1 : z ∉ C1 := fun h => by simp only [C1, mem_filter] at h; exact h.2.choose.1 rfl
  have hu0 : u ∉ C0 := fun h => by simp only [C0, mem_filter] at h; exact h.2.choose.2 (mem_singleton_self u)
  have hu1 : u ∉ C1 := fun h => by simp only [C1, mem_filter] at h; exact h.2.choose.2 (mem_singleton_self u)
  have hdisj : Disjoint C0 C1 := by
    rw [Finset.disjoint_left]; intro w h0 h1
    simp only [C0, C1, mem_filter, mem_univ, true_and] at h0 h1
    exact absurd (h0.choose_spec.symm.trans h1.choose_spec) (by decide)
  have hpart : ∀ v : V, v = z ∨ v = u ∨ v ∈ C0 ∨ v ∈ C1 := by
    intro v
    by_cases hvz : v = z
    · exact Or.inl hvz
    · by_cases hvu : v = u
      · exact Or.inr (Or.inl hvu)
      · have hvn : v ∉ ({u} : Finset V) := fun h => hvu (mem_singleton.mp h)
        have hv2 : (f ⟨v, hvz, hvn⟩).val = 0 ∨ (f ⟨v, hvz, hvn⟩).val = 1 := by
          have := (f ⟨v, hvz, hvn⟩).isLt; omega
        rcases hv2 with h0 | h1
        · exact Or.inr (Or.inr (Or.inl (mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvn⟩,
            show f ⟨v, hvz, hvn⟩ = 0 from Fin.ext h0⟩)))
        · exact Or.inr (Or.inr (Or.inr (mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvn⟩,
            show f ⟨v, hvz, hvn⟩ = 1 from Fin.ext h1⟩)))
  have hno01 : ∀ a ∈ C0, ∀ b ∈ C1, ¬ G.Adj a b := by
    intro a ha b hb hadj
    simp only [C0, C1, mem_filter, mem_univ, true_and] at ha hb
    obtain ⟨ha', e0⟩ := ha; obtain ⟨hb', e1⟩ := hb
    exact absurd (e0.symm.trans ((hno ⟨a, ha'⟩ ⟨b, hb'⟩ hadj).trans e1)) (by decide)
  have hcard_sum : C0.card + C1.card + 2 = Fintype.card V := by
    have hun : insert z (insert u (C0 ∪ C1)) = Finset.univ := by
      ext v; simp only [mem_insert, mem_union, mem_univ, iff_true]; exact hpart v
    have h := congrArg Finset.card hun
    rw [card_insert_of_notMem (by simp [huz.symm, hz0, hz1]),
        card_insert_of_notMem (by simp [hu0, hu1]),
        card_union_of_disjoint hdisj, card_univ] at h
    omega
  have hC0_min : ∀ v ∈ C0, s - 2 ≤ (G.neighborFinset v ∩ C0).card := by
    intro v hv
    have hsub : G.neighborFinset v ⊆ insert z (insert u (G.neighborFinset v ∩ C0)) := fun y hy => by
      have hadj : G.Adj v y := (G.mem_neighborFinset v y).mp hy
      rcases hpart y with hzz | huu | hy0 | hy1
      · rw [hzz]; exact mem_insert_self z _
      · rw [huu]; exact mem_insert_of_mem (mem_insert_self u _)
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr ⟨hy, hy0⟩))
      · exact absurd hadj (hno01 v hv y hy1)
    have h1 := card_le_card hsub
    have h2 := card_insert_le z (insert u (G.neighborFinset v ∩ C0))
    have h3 := card_insert_le u (G.neighborFinset v ∩ C0)
    have hdeg := hrest v (fun h => hz0 (h ▸ hv))
    rw [← G.card_neighborFinset_eq_degree] at hdeg
    omega
  have hC1_min : ∀ v ∈ C1, s - 2 ≤ (G.neighborFinset v ∩ C1).card := by
    intro v hv
    have hsub : G.neighborFinset v ⊆ insert z (insert u (G.neighborFinset v ∩ C1)) := fun y hy => by
      have hadj : G.Adj v y := (G.mem_neighborFinset v y).mp hy
      rcases hpart y with hzz | huu | hy0 | hy1
      · rw [hzz]; exact mem_insert_self z _
      · rw [huu]; exact mem_insert_of_mem (mem_insert_self u _)
      · exact absurd hadj.symm (hno01 y hy0 v hv)
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr ⟨hy, hy1⟩))
    have h1 := card_le_card hsub
    have h2 := card_insert_le z (insert u (G.neighborFinset v ∩ C1))
    have h3 := card_insert_le u (G.neighborFinset v ∩ C1)
    have hdeg := hrest v (fun h => hz1 (h ▸ hv))
    rw [← G.card_neighborFinset_eq_degree] at hdeg
    omega
  have hC0_ge : s - 1 ≤ C0.card := by
    obtain ⟨w, hw⟩ := hf 0
    have hwC0 : w.1 ∈ C0 := mem_filter.mpr ⟨mem_univ w.1, w.2, hw⟩
    have hsub : G.neighborFinset w.1 ∩ C0 ⊆ C0.erase w.1 := fun y hy =>
      mem_erase.mpr ⟨((G.mem_neighborFinset w.1 y).mp (mem_inter.mp hy).1).ne.symm, (mem_inter.mp hy).2⟩
    have h1 := card_le_card hsub; rw [card_erase_of_mem hwC0] at h1
    have := hC0_min w.1 hwC0; omega
  have hC1_ge : s - 1 ≤ C1.card := by
    obtain ⟨w, hw⟩ := hf 1
    have hwC1 : w.1 ∈ C1 := mem_filter.mpr ⟨mem_univ w.1, w.2, hw⟩
    have hsub : G.neighborFinset w.1 ∩ C1 ⊆ C1.erase w.1 := fun y hy =>
      mem_erase.mpr ⟨((G.mem_neighborFinset w.1 y).mp (mem_inter.mp hy).1).ne.symm, (mem_inter.mp hy).2⟩
    have h1 := card_le_card hsub; rw [card_erase_of_mem hwC1] at h1
    have := hC1_min w.1 hwC1; omega
  by_cases hextr : 2 * s - 4 ≤ C0.card ∨ 2 * s - 4 ≤ C1.card
  · exfalso
    have hC0ne : C0.Nonempty := card_pos.mp (by omega)
    have hC1ne : C1.Nonempty := card_pos.mp (by omega)
    rcases hextr with hC0big | hC1big
    · have hls := delZ_k1_extreme_s89 G hConn z u huz hs (by omega) hΔ_sub1 hn hrest
        C0 C1 hC0ne hC1ne hC0big hz0 hz1 hu0 hu1 hdisj hpart hno01
      linarith
    · have hls := delZ_k1_extreme_s89 G hConn z u huz hs (by omega) hΔ_sub1 hn hrest
        C1 C0 hC1ne hC0ne hC1big hz1 hz0 hu1 hu0 hdisj.symm
        (fun v => by rcases hpart v with h | h | h | h <;> tauto)
        (fun a ha b hb h => hno01 b hb a ha h.symm)
      linarith
  have hC0_ore_ub : C0.card ≤ 2 * s - 5 := by omega
  have hC1_ore_ub : C1.card ≤ 2 * s - 5 := by omega
  have hHC0 : ∀ a ∈ C0, ∀ b ∈ C0, a ≠ b →
      ∃ P : PathVec G (C0.card - 1), P.f 0 = a ∧ P.f (Fin.last _) = b ∧ ∀ i, P.f i ∈ C0 :=
    fun a ha b hb hab => hamPath_in_finset_of_ore G C0 (by omega)
      (fun x hx y hy _ _ => by have := hC0_min x hx; have := hC0_min y hy; omega) ha hb hab
  have hHC1 : ∀ a ∈ C1, ∀ b ∈ C1, a ≠ b →
      ∃ P : PathVec G (C1.card - 1), P.f 0 = a ∧ P.f (Fin.last _) = b ∧ ∀ i, P.f i ∈ C1 :=
    fun a ha b hb hab => hamPath_in_finset_of_ore G C1 (by omega)
      (fun x hx y hy _ _ => by have := hC1_min x hx; have := hC1_min y hy; omega) ha hb hab
  let U0 := G.neighborFinset u ∩ C0
  let U1 := G.neighborFinset u ∩ C1
  have hU0card : U0.card = (G.neighborFinset u ∩ C0).card := rfl
  have hU1card : U1.card = (G.neighborFinset u ∩ C1).card := rfl
  have hu_sum : s - 1 ≤ U0.card + U1.card := by
    have hsub : G.neighborFinset u ⊆ insert z (U0 ∪ U1) := fun y hy => by
      have hadj : G.Adj u y := (G.mem_neighborFinset u y).mp hy
      rcases hpart y with hzz | huu | hy0 | hy1
      · rw [hzz]; exact mem_insert_self z _
      · rw [huu] at hadj; exact absurd hadj (G.irrefl)
      · exact mem_insert_of_mem (mem_union_left _ (mem_inter.mpr ⟨hy, hy0⟩))
      · exact mem_insert_of_mem (mem_union_right _ (mem_inter.mpr ⟨hy, hy1⟩))
    have h1 := card_le_card hsub
    have h2 := card_insert_le z (U0 ∪ U1)
    have h3 := card_union_le U0 U1
    have hdeg := hrest u huz; rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  have hpart01 : ∀ v : V, v ≠ z → v ≠ u → v ∈ C0 ∨ v ∈ C1 := by
    intro v hvz hvu
    rcases hpart v with h | h | h | h
    · exact absurd h hvz
    · exact absurd h hvu
    · exact Or.inl h
    · exact Or.inr h
  have hpart10 : ∀ v : V, v ≠ z → v ≠ u → v ∈ C1 ∨ v ∈ C0 := by
    intro v hvz hvu
    rcases hpart v with h | h | h | h
    · exact absurd h hvz
    · exact absurd h hvu
    · exact Or.inr h
    · exact Or.inl h
  by_cases hU0_e : U0 = ∅
  · exact k1_traceable_of_u_empty G hConn z u huz C0 C1 (by omega) (by omega) hdisj hz0 hz1 hu0 hu1
      hcard_sum hno01 hHC0 hHC1 hU0_e (by rw [hU0_e, card_empty] at hu_sum; omega)
  · by_cases hU1_e : U1 = ∅
    · exact k1_traceable_of_u_empty G hConn z u huz C1 C0 (by omega) (by omega) hdisj.symm hz1 hz0 hu1 hu0
        (by omega) (fun a ha b hb h => hno01 b hb a ha h.symm) hHC1 hHC0 hU1_e
        (by rw [hU1_e, card_empty] at hu_sum; omega)
    · have hU0_ne : U0.Nonempty := nonempty_iff_ne_empty.mpr hU0_e
      have hU1_ne : U1.Nonempty := nonempty_iff_ne_empty.mpr hU1_e
      have hglue_diff : ∀ (Ca Cb : Finset V), 3 ≤ Ca.card → 3 ≤ Cb.card → Disjoint Ca Cb →
          z ∉ Ca → z ∉ Cb → u ∉ Ca → u ∉ Cb → Ca.card + Cb.card + 2 = Fintype.card V →
          (∀ a ∈ Ca, ∀ b ∈ Ca, a ≠ b →
            ∃ P : PathVec G (Ca.card - 1), P.f 0 = a ∧ P.f (Fin.last _) = b ∧ ∀ i, P.f i ∈ Ca) →
          (∀ a ∈ Cb, ∀ b ∈ Cb, a ≠ b →
            ∃ P : PathVec G (Cb.card - 1), P.f 0 = a ∧ P.f (Fin.last _) = b ∧ ∀ i, P.f i ∈ Cb) →
          (G.neighborFinset u ∩ Cb).Nonempty →
          (∃ za ∈ Ca, ∃ ua ∈ Ca, za ≠ ua ∧ G.Adj z za ∧ G.Adj u ua) → IsTraceable G := by
        intro Ca Cb hCa3 hCb3 hdj hza hzb hua hub hcs hHCa hHCb hUb ⟨za, hzaC, ua, huaC, hne, hadj_z, hadj_u⟩
        obtain ⟨ub, hub'⟩ := hUb
        have hubC : ub ∈ Cb := (mem_inter.mp hub').2
        have hadj_ub : G.Adj u ub := (G.mem_neighborFinset u ub).mp (mem_inter.mp hub').1
        obtain ⟨bb, hbb⟩ := card_pos.mp (by rw [card_erase_of_mem hubC]; omega : 0 < (Cb.erase ub).card)
        obtain ⟨Pa, hPa0, hPal, hPaC⟩ := hHCa za hzaC ua huaC hne
        obtain ⟨Pb, hPb0, _, hPbC⟩ := hHCb ub hubC bb (mem_erase.mp hbb).2 (mem_erase.mp hbb).1.symm
        let Qa := Pa.consHead z (fun i h => hza (h ▸ hPaC i)) (hPa0 ▸ hadj_z)
        let Qb := Pb.consHead u (fun i h => hub (h ▸ hPbC i)) (hPb0 ▸ hadj_ub)
        have hQal : Qa.f (Fin.last _) = ua := by
          dsimp only [Qa, PathVec.consHead]
          have hnz : ¬ ((Fin.last (Ca.card - 1 + 1)).1 = 0) := by simp
          simp only [hnz, ↓reduceDIte]
          convert hPal using 2; exact Fin.ext (by simp)
        have hQb0 : Qb.f 0 = u := by simp [Qb, PathVec.consHead]
        have hQdisj : ∀ i j, Qa.f i ≠ Qb.f j := by
          intro i j; dsimp only [Qa, Qb, PathVec.consHead]
          split_ifs with h1 h2 h2
          · exact huz.symm
          · exact fun h => hzb (h ▸ hPbC _)
          · exact fun h => hua (h ▸ hPaC _)
          · exact fun h => (Finset.disjoint_left.mp hdj) (hPaC _) (h ▸ hPbC _)
        let Q := Qa.appendEdge Qb hQdisj (by rw [hQal, hQb0]; exact hadj_u.symm)
        exact isTraceable_of_pathVec_card G Q (by omega)
      have hglue_zu : ∀ (Ca Cb : Finset V), 3 ≤ Ca.card → 3 ≤ Cb.card → Disjoint Ca Cb →
          z ∉ Ca → z ∉ Cb → u ∉ Ca → u ∉ Cb → Ca.card + Cb.card + 2 = Fintype.card V →
          (∀ a ∈ Ca, ∀ b ∈ Ca, a ≠ b →
            ∃ P : PathVec G (Ca.card - 1), P.f 0 = a ∧ P.f (Fin.last _) = b ∧ ∀ i, P.f i ∈ Ca) →
          (∀ a ∈ Cb, ∀ b ∈ Cb, a ≠ b →
            ∃ P : PathVec G (Cb.card - 1), P.f 0 = a ∧ P.f (Fin.last _) = b ∧ ∀ i, P.f i ∈ Cb) →
          (G.neighborFinset u ∩ Cb).Nonempty →
          (∃ za ∈ Ca, G.Adj z za) → G.Adj z u → IsTraceable G := by
        intro Ca Cb hCa3 hCb3 hdj hza hzb hua hub hcs hHCa hHCb hUb ⟨za, hzaC, hadj_z⟩ hadj_zu
        obtain ⟨aa, haa⟩ := card_pos.mp (by rw [card_erase_of_mem hzaC]; omega : 0 < (Ca.erase za).card)
        obtain ⟨ub, hub'⟩ := hUb
        have hubC : ub ∈ Cb := (mem_inter.mp hub').2
        have hadj_ub : G.Adj u ub := (G.mem_neighborFinset u ub).mp (mem_inter.mp hub').1
        obtain ⟨bb, hbb⟩ := card_pos.mp (by rw [card_erase_of_mem hubC]; omega : 0 < (Cb.erase ub).card)
        obtain ⟨Pa, _, hPal, hPaC⟩ := hHCa aa (mem_erase.mp haa).2 za hzaC (mem_erase.mp haa).1
        obtain ⟨Pb, hPb0, _, hPbC⟩ := hHCb ub hubC bb (mem_erase.mp hbb).2 (mem_erase.mp hbb).1.symm
        let Qa := Pa.snocTail z (fun i h => hza (h ▸ hPaC i)) (hPal ▸ hadj_z.symm)
        let Qb := Pb.consHead u (fun i h => hub (h ▸ hPbC i)) (hPb0 ▸ hadj_ub)
        have hQal : Qa.f (Fin.last _) = z := by simp [Qa, PathVec.snocTail]
        have hQb0 : Qb.f 0 = u := by simp [Qb, PathVec.consHead]
        have hQdisj : ∀ i j, Qa.f i ≠ Qb.f j := by
          intro i j; dsimp only [Qa, Qb, PathVec.snocTail, PathVec.consHead]
          split_ifs with h1 h2 h2
          · exact fun h => hua (h ▸ hPaC _)
          · exact fun h => (Finset.disjoint_left.mp hdj) (hPaC _) (h ▸ hPbC _)
          · exact huz.symm
          · exact fun h => hzb (h ▸ hPbC _)
        let Q := Qa.appendEdge Qb hQdisj (by rw [hQal, hQb0]; exact hadj_zu)
        exact isTraceable_of_pathVec_card G Q (by omega)
      by_cases h0d : ∃ z0 ∈ C0, ∃ u0 ∈ C0, z0 ≠ u0 ∧ G.Adj z z0 ∧ G.Adj u u0
      · exact hglue_diff C0 C1 (by omega) (by omega) hdisj hz0 hz1 hu0 hu1 hcard_sum hHC0 hHC1 hU1_ne h0d
      · by_cases h1d : ∃ z1 ∈ C1, ∃ u1 ∈ C1, z1 ≠ u1 ∧ G.Adj z z1 ∧ G.Adj u u1
        · exact hglue_diff C1 C0 (by omega) (by omega) hdisj.symm hz1 hz0 hu1 hu0 (by omega) hHC1 hHC0 hU0_ne h1d
        · by_cases hzC0 : ∃ z0 ∈ C0, G.Adj z z0
          · by_cases hzu : G.Adj z u
            · exact hglue_zu C0 C1 (by omega) (by omega) hdisj hz0 hz1 hu0 hu1 hcard_sum hHC0 hHC1 hU1_ne hzC0 hzu
            · obtain ⟨z0, hz0C, hadj_zz0⟩ := hzC0
              push Not at h0d h1d
              have hU0_eq : ∀ w ∈ C0, G.Adj u w → w = z0 := fun w hw haw => by
                by_contra hne; exact h0d z0 hz0C w hw (Ne.symm hne) hadj_zz0 haw
              obtain ⟨u0, hu0'⟩ := hU0_ne
              have hu0_eq : u0 = z0 := hU0_eq u0 (mem_inter.mp hu0').2 ((G.mem_neighborFinset u u0).mp (mem_inter.mp hu0').1)
              have hadj_uz0 : G.Adj u z0 := hu0_eq ▸ (G.mem_neighborFinset u u0).mp (mem_inter.mp hu0').1
              have hZ0_eq : ∀ w ∈ C0, G.Adj z w → w = z0 := fun w hw haw => by
                by_contra hne; exact h0d w hw z0 hz0C hne haw hadj_uz0
              have hU0_card1 : U0.card = 1 := by
                have heq : U0 = {z0} := by
                  ext w; simp only [U0, mem_inter, G.mem_neighborFinset, mem_singleton]
                  exact ⟨fun ⟨haw, hw0⟩ => hU0_eq w hw0 haw, fun h => h ▸ ⟨hadj_uz0, hz0C⟩⟩
                rw [heq, card_singleton]
              have hZ1_empty : ∀ w ∈ C1, ¬ G.Adj z w := fun w hw haw => by
                have hpos : 0 < (U1.erase w).card := by
                  by_cases hm : w ∈ U1
                  · rw [card_erase_of_mem hm]; omega
                  · rw [erase_eq_of_notMem hm]; omega
                obtain ⟨u1, hu1'⟩ := card_pos.mp hpos
                exact h1d w hw u1 (mem_inter.mp (mem_erase.mp hu1').2).2 (mem_erase.mp hu1').1.symm
                  haw ((G.mem_neighborFinset u u1).mp (mem_inter.mp (mem_erase.mp hu1').2).1)
              have hls := k1_cds_single_cut_s89 G z u z0 hs8 hΔ5 hΔ_sub1
                (fun a1 a2 hsum ha1 => ineq_I6_s89 hs hΔ5 hΔ_sub1 hsum ha1)
                hn hrest C0 C1 hz0 hz1 hu0 hu1 huz hdisj
                hpart01 (by omega) hC0_ore_ub hno01 hz0C hadj_zz0 hadj_uz0 hZ0_eq hU0_eq hZ1_empty hzu
              linarith
          · by_cases hzC1 : ∃ z1 ∈ C1, G.Adj z z1
            · by_cases hzu : G.Adj z u
              · exact hglue_zu C1 C0 (by omega) (by omega) hdisj.symm hz1 hz0 hu1 hu0 (by omega) hHC1 hHC0 hU0_ne hzC1 hzu
              · obtain ⟨z1, hz1C, hadj_zz1⟩ := hzC1
                push Not at h0d h1d hzC0
                have hU1_eq : ∀ w ∈ C1, G.Adj u w → w = z1 := fun w hw haw => by
                  by_contra hne; exact h1d z1 hz1C w hw (Ne.symm hne) hadj_zz1 haw
                obtain ⟨u1, hu1'⟩ := hU1_ne
                have hu1_eq : u1 = z1 := hU1_eq u1 (mem_inter.mp hu1').2 ((G.mem_neighborFinset u u1).mp (mem_inter.mp hu1').1)
                have hadj_uz1 : G.Adj u z1 := hu1_eq ▸ (G.mem_neighborFinset u u1).mp (mem_inter.mp hu1').1
                have hZ1_eq : ∀ w ∈ C1, G.Adj z w → w = z1 := fun w hw haw => by
                  by_contra hne; exact h1d w hw z1 hz1C hne haw hadj_uz1
                have hls := k1_cds_single_cut_s89 G z u z1 hs8 hΔ5 hΔ_sub1
                  (fun a1 a2 hsum ha1 => ineq_I6_s89 hs hΔ5 hΔ_sub1 hsum ha1)
                  hn hrest C1 C0 hz1 hz0 hu1 hu0 huz hdisj.symm
                  hpart10 (by omega) hC1_ore_ub (fun a ha b hb h => hno01 b hb a ha h.symm) hz1C hadj_zz1 hadj_uz1
                  hZ1_eq hU1_eq hzC0 hzu
                linarith
            · push Not at hzC0 hzC1
              have hadj_zu : G.Adj z u := by
                obtain ⟨p⟩ := hConn z u
                cases p with
                | nil => exact absurd rfl huz.symm
                | cons hzw _ =>
                  rcases hpart _ with hzz | huu | hw0 | hw1
                  · exact absurd (hzz ▸ hzw) (G.irrefl)
                  · exact huu ▸ hzw
                  · exact absurd hzw (hzC0 _ hw0)
                  · exact absurd hzw (hzC1 _ hw1)
              have hls := k1_cds_u_cut_s89 G z u hs8 hΔ5 hΔ_sub1
                (fun a1 d1 ha4 ha_hi hd1 hd1_le => ineq_I7b_s89 hs hΔ_sub1 ha4 ha_hi hd1 hd1_le)
                hn hrest C0 C1 hz0 hz1 hu0 hu1 huz
                hpart01 (by omega) hC0_ore_ub hC1_ore_ub hno01 hU0_ne hU1_ne hzC0 hzC1 hadj_zu
              linarith

end WOWII190
