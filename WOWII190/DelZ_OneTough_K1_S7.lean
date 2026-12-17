import WOWII190.DelZ_OneTough_K1
import WOWII190.DelZ_S12_K1_D9_Extreme
import WOWII190.AlonAndDM

/-!
# `DelZ_OneTough_K1_S7.lean` — Complete `k = 1` closure for `s = 7`, `Δ ∈ {5, 6}` (0 sorry)

Self-contained closure of the `k = 1` (`|S| = 1`) non-1-tough case at `s = 7` and `5 ≤ Δ ≤ 6`:
- `ineq_I6_s7`: `(a1 + 1)*(a1 - 1)/5 + (a2 + 1)*(a2 - 1)/6 ≤ Δ - 4` for `Δ ∈ {5, 6}`,
  `a1 + a2 = Δ - 2`, `a1 ≤ 3` (by `decide`).
- `ineq_I7b_s7`: vacuous (`4 ≤ a1 ≤ Δ - 5 ≤ 1`) for `Δ ≤ 6` (by `omega`).
- `conn_dom_of_deg5`: universal rooted connected dominating set bounds for internal minimum
  degree `d = 5`:
  * `|C| ≤ 8 ⇒ |D| ≤ 2`
  * `|C| ≤ 11 ⇒ |D| ≤ 3`
  * `|C| ≤ 12 ⇒ |D| ≤ 4` or `K_6 ⊔ K_6` split.
- `delZ_k1_extreme_s7`: closes `11 ≤ C0.card` (`|C1| ∈ {6, 7}`) via a CDS of size `≤ Δ`.
- `delZ_k1_non_ore_s7`: closes `|C0| = 10` when `C0` fails Ore's condition (forcing a vertex
  `x ∈ C0` adjacent to both `u` and `z`) via a CDS of size `≤ Δ`.
- `k1_cds_single_cut_s7` & `k1_cds_u_cut_s7`: CDS closures in the Ore regime `|C0| ≤ 10 ∧ |C1| ≤ 10`.
- `delZ_k1_close_s7`: end-to-end `k = 1` theorem proving `IsTraceable G` for `s = 7`, `Δ ∈ {5, 6}`.
  0 sorry, 0 custom axioms, no `native_decide`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma ineq_I6_s7 {Δ a1 a2 : ℕ} (hΔ5 : 5 ≤ Δ) (hΔ6 : Δ ≤ 6)
    (hsum : a1 + a2 = Δ - 2) (ha1 : a1 ≤ 3) :
    (a1 + 1) * (a1 - 1) / 5 + (a2 + 1) * (a2 - 1) / 6 ≤ Δ - 4 := by
  have hcheck : ∀ Δ ∈ List.range' 5 2, ∀ a1 ∈ List.range' 0 4, a1 ≤ Δ - 2 →
      (a1 + 1) * (a1 - 1) / 5 + ((Δ - 2 - a1) + 1) * ((Δ - 2 - a1) - 1) / 6 ≤ Δ - 4 := by
    decide
  have h := hcheck Δ (List.mem_range'.mpr ⟨Δ - 5, by omega, by omega⟩)
    a1 (List.mem_range'.mpr ⟨a1, by omega, by omega⟩) (by omega)
  rwa [show Δ - 2 - a1 = a2 by omega] at h

lemma ineq_I7b_s7 {Δ a1 d1 : ℕ} (hΔ6 : Δ ≤ 6)
    (ha4 : 4 ≤ a1) (ha_hi : a1 ≤ Δ - 5) (_ : 6 ≤ 2 * d1) (_ : d1 ≤ 7 + a1) :
    (7 + a1 - d1) * ((a1 - 1) * (a1 - 2) * (a1 - 3)) < (a1 - 2) * (d1 * (d1 - 1) * (d1 - 2)) := by
  omega

/-- Universal connected dominating set of `C` rooted at `w0 ∈ C` when `∀ v ∈ C, 5 ≤ |N(v) ∩ C|` (`s = 7`). -/
lemma conn_dom_of_deg5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (w0 : V) (hw0 : w0 ∈ C)
    (hdegC : ∀ v ∈ C, 5 ≤ (G.neighborFinset v ∩ C).card) :
    (C.card ≤ 8 → ∃ D ⊆ C, w0 ∈ D ∧ D.card ≤ 2 ∧ IsConnectedSet G D ∧
        ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v) ∧
    (C.card ≤ 11 → ∃ D ⊆ C, w0 ∈ D ∧ D.card ≤ 3 ∧ IsConnectedSet G D ∧
        ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v) ∧
    (C.card ≤ 12 → (∃ D ⊆ C, w0 ∈ D ∧ D.card ≤ 4 ∧ IsConnectedSet G D ∧
        ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v) ∨
        ∃ x ∈ C, ∀ v ∈ C, v = w0 ∨ G.Adj w0 v ∨ v = x ∨ G.Adj x v) := by
  let N0 := G.neighborFinset w0 ∩ C
  let M0 := (C.erase w0) \ N0
  have hN0_sub : N0 ⊆ C.erase w0 := fun x hx =>
    mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset w0 x).mp (mem_inter.mp hx).1)).symm, (mem_inter.mp hx).2⟩
  have hN0_ge5 : 5 ≤ N0.card := hdegC w0 hw0
  have hM0_card : M0.card + N0.card = C.card - 1 := by
    have h1 : M0.card = (C.erase w0).card - N0.card := by dsimp only [M0]; rw [card_sdiff, inter_eq_left.mpr hN0_sub]
    have h2 : (C.erase w0).card = C.card - 1 := card_erase_of_mem hw0
    have h3 : N0.card ≤ (C.erase w0).card := card_le_card hN0_sub
    omega
  have hM0_split : ∀ b ∈ M0, 5 ≤ (G.neighborFinset b ∩ N0).card + (G.neighborFinset b ∩ M0).card := fun b hb => by
    have hbC : b ∈ C := mem_of_mem_erase (mem_sdiff.mp hb).1
    have hbw0 : ¬ G.Adj b w0 := fun h => (mem_sdiff.mp hb).2 (mem_inter.mpr ⟨(G.mem_neighborFinset w0 b).mpr h.symm, hbC⟩)
    have hsub : G.neighborFinset b ∩ C ⊆ (G.neighborFinset b ∩ N0) ∪ (G.neighborFinset b ∩ M0) := fun x hx => by
      have hxN := (mem_inter.mp hx).1; have hxC := (mem_inter.mp hx).2
      by_cases hxN0 : x ∈ N0
      · exact mem_union_left _ (mem_inter.mpr ⟨hxN, hxN0⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hxN, mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hbw0 (h ▸ (G.mem_neighborFinset b x).mp hxN), hxC⟩, hxN0⟩⟩)
    exact (hdegC b hbC).trans ((card_le_card hsub).trans (card_union_le _ _))
  have hM0_degN0 : ∀ b ∈ M0, 6 - M0.card ≤ (G.neighborFinset b ∩ N0).card := fun b hb => by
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
  have hpair_star : ∀ a1 a2 : V, a1 ∈ N0 → a2 ∈ N0 → (∀ b ∈ M0, G.Adj a1 b ∨ G.Adj a2 b) →
      ∃ D ⊆ C, w0 ∈ D ∧ D.card ≤ 3 ∧ IsConnectedSet G D ∧
        ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := fun a1 a2 ha1 ha2 hcov => by
    obtain ⟨h1, h2, h3, h4⟩ := hwrap_star {a1, a2} (insert_subset ha1 (singleton_subset_iff.mpr ha2)) fun b hb => by
      rcases hcov b hb with h | h
      · exact ⟨a1, mem_insert_self _ _, h⟩
      · exact ⟨a2, mem_insert_of_mem (mem_singleton_self _), h⟩
    refine ⟨insert w0 {a1, a2}, h1, h2, ?_, h3, h4⟩
    have c1 := card_insert_le w0 ({a1, a2} : Finset V)
    have c2 := card_insert_le a1 ({a2} : Finset V); simp at c2; omega
  refine ⟨fun hC8 => ?_, fun hC11 => ?_, fun hC12 => ?_⟩
  · -- |C| ≤ 8 ⇒ |D| ≤ 2
    have hall : ∀ b ∈ M0, 1 ≤ (G.neighborFinset b ∩ N0).card := fun b hb => by have := hM0_degN0 b hb; omega
    by_cases hM1 : M0.card ≤ 1
    · obtain ⟨K, hKN, hKc, hKd⟩ := hpick M0 (Subset.refl _) hall
      obtain ⟨h1, h2, h3, h4⟩ := hwrap_star K hKN hKd
      exact ⟨insert w0 K, h1, h2, by have := card_insert_le w0 K; omega, h3, h4⟩
    · have hM2 : M0.card = 2 := by omega
      have hN5 : N0.card = 5 := by omega
      obtain ⟨D, hDC, hwD, hDc, hDconn, hDdom⟩ :=
        h1step 0 2 4 (by omega) hall (fun b hb => by have := hM0_degN0 b hb; omega) (by omega) (by omega)
      exact ⟨D, hDC, hwD, by omega, hDconn, hDdom⟩
  · -- |C| ≤ 11 ⇒ |D| ≤ 3
    have hall : ∀ b ∈ M0, 1 ≤ (G.neighborFinset b ∩ N0).card := fun b hb => by have := hM0_degN0 b hb; omega
    by_cases hM2 : M0.card ≤ 2
    · obtain ⟨K, hKN, hKc, hKd⟩ := hpick M0 (Subset.refl _) hall
      obtain ⟨h1, h2, h3, h4⟩ := hwrap_star K hKN hKd
      exact ⟨insert w0 K, h1, h2, by have := card_insert_le w0 K; omega, h3, h4⟩
    · by_cases hM3 : M0.card = 3
      · obtain ⟨D, hDC, hwD, hDc, hDconn, hDdom⟩ :=
          h1step 1 2 3 (by omega) hall (fun b hb => by have := hM0_degN0 b hb; omega) (by omega) (by omega)
        exact ⟨D, hDC, hwD, by omega, hDconn, hDdom⟩
      · by_cases hex : ∃ x ∈ M0, M0.card ≤ (G.neighborFinset x ∩ M0).card + 1
        · exact hDichot 0 hall hex
        · push Not at hex
          by_cases hM4 : M0.card = 4
          · by_cases hN5 : N0.card = 5
            · obtain ⟨D, hDC, hwD, hDc, hDconn, hDdom⟩ :=
                h1step 1 3 3 (by omega) hall (fun b hb => by have := hM0_split b hb; have := hex b hb; omega)
                  (by omega) (by omega)
              exact ⟨D, hDC, hwD, by omega, hDconn, hDdom⟩
            · have hN6 : N0.card = 6 := by omega
              have hmiss : ∀ b ∈ M0, (N0.filter (fun a => ¬ G.Adj a b)).card ≤ 3 := fun b hb => by
                have h1 : N0.filter (fun a => G.Adj a b) = G.neighborFinset b ∩ N0 := by
                  ext a; simp [mem_filter, mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
                have h2 := Finset.card_filter_add_card_filter_not (s := N0) (p := fun a => G.Adj a b)
                rw [h1] at h2; have := hM0_split b hb; have := hex b hb; omega
              obtain ⟨a1, ha1N, a2, ha2N, _, hR0⟩ :=
                exists_ordered_pair_avg G N0 N0 M0 (Subset.refl N0) (r := 3) (m := 0) hmiss (by rw [hM4, hN6]; decide)
              exact hpair_star a1 a2 ha1N ha2N fun b hb => by
                by_contra hno; push Not at hno
                have hmem : b ∈ M0.filter (fun b => ¬ G.Adj a1 b ∧ ¬ G.Adj a2 b) :=
                  mem_filter.mpr ⟨hb, hno.1, hno.2⟩
                have hpos := card_pos.mpr ⟨b, hmem⟩; omega
          · -- M0.card = 5, N0.card = 5, ∀ b ∈ M0, deg_M0(b) ≤ 3 and deg_N0(b) ≥ 5 - deg_M0(b) ≥ 2.
            have hM5 : M0.card = 5 := by omega
            have hN5 : N0.card = 5 := by omega
            let dM : V → ℕ := fun b => (G.neighborFinset b ∩ M0).card
            have hdM_le3 : ∀ b ∈ M0, dM b ≤ 3 := fun b hb => by have := hex b hb; dsimp only [dM]; omega
            have hdegN_ge : ∀ b ∈ M0, 5 - dM b ≤ (G.neighborFinset b ∩ N0).card := fun b hb => by
              have := hM0_split b hb; dsimp only [dM]; omega
            -- Helper: if a ∈ M0 has dM a = 3 and its unique non-neighbor b ∈ M0 shares a neighbor v ∈ N0, then |D| ≤ 3.
            have hcommon3 : ∀ a ∈ M0, dM a = 3 → ∀ b ∈ M0, b ≠ a → ¬ G.Adj a b →
                ∀ v ∈ N0, G.Adj v a → G.Adj v b →
                ∃ D ⊆ C, w0 ∈ D ∧ D.card ≤ 3 ∧ IsConnectedSet G D ∧
                  ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
              intro a haM hda b hbM hba hnab v hvN hva hvb
              have huniq : ∀ y ∈ M0, y ≠ a → ¬ G.Adj a y → y = b := by
                intro y hyM hya hnay
                by_contra hyb
                have hsub : G.neighborFinset a ∩ M0 ⊆ (M0.erase a).erase b := fun z hz => by
                  have haz := (G.mem_neighborFinset a z).mp (mem_inter.mp hz).1
                  have hzM := (mem_inter.mp hz).2
                  exact mem_erase.mpr ⟨fun h => hnab (h ▸ haz), mem_erase.mpr ⟨haz.ne.symm, hzM⟩⟩
                have hsub2 : G.neighborFinset a ∩ M0 ⊆ ((M0.erase a).erase b).erase y := fun z hz =>
                  mem_erase.mpr ⟨fun h => hnay (h ▸ (G.mem_neighborFinset a z).mp (mem_inter.mp hz).1), hsub hz⟩
                have hc := card_le_card hsub2
                rw [card_erase_of_mem (mem_erase.mpr ⟨hyb, mem_erase.mpr ⟨hya, hyM⟩⟩),
                    card_erase_of_mem (mem_erase.mpr ⟨hba, hbM⟩), card_erase_of_mem haM, hM5] at hc
                dsimp only [dM] at hda; omega
              obtain ⟨h1, h2, h3, h4⟩ := hwrap_x a v {v} haM hvN hva (singleton_subset_iff.mpr hvN) fun y hyM hya hnay =>
                ⟨v, mem_singleton_self _, (huniq y hyM hya hnay) ▸ hvb⟩
              refine ⟨insert a (insert w0 (insert v {v})), h1, h2, ?_, h3, h4⟩
              rw [insert_eq_of_mem (mem_singleton_self v)]
              have c1 := card_insert_le a (insert w0 ({v} : Finset V))
              have c2 := card_insert_le w0 ({v} : Finset V); simp at c2; omega
            by_cases hsum_lt20 : ∑ b ∈ M0, dM b * (dM b - 1) < 20
            · -- Ordered-pair double counting over P = {(x1, x2) ∈ N0 × N0 | x1 ≠ x2}, |P| = 20
              let P : Finset (V × V) := (N0 ×ˢ N0).filter (fun p => p.1 ≠ p.2)
              have hP_card : P.card = 20 := by
                have h1 : P = N0.biUnion (fun x₁ => (N0.erase x₁).image (fun x₂ => (x₁, x₂))) := by
                  ext ⟨x₁, x₂⟩
                  simp only [P, mem_filter, mem_product, mem_biUnion, mem_image, mem_erase, Prod.mk.injEq]
                  exact ⟨fun ⟨⟨h1, h2⟩, hne⟩ => ⟨x₁, h1, x₂, ⟨hne.symm, h2⟩, rfl, rfl⟩,
                    fun ⟨a, ha, b, ⟨hne, hb⟩, h1, h2⟩ => ⟨⟨h1 ▸ ha, h2 ▸ hb⟩, h1 ▸ h2 ▸ hne.symm⟩⟩
                rw [h1, card_biUnion]
                · trans ∑ _x₁ ∈ N0, (N0.card - 1)
                  · refine Finset.sum_congr rfl fun x₁ hx₁ => ?_
                    rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), card_erase_of_mem hx₁]
                  · rw [sum_const, smul_eq_mul, hN5]
                · intro x _ y _ hxy
                  change Disjoint _ _
                  rw [Finset.disjoint_left]; intro p hp1 hp2
                  obtain ⟨_, _, rfl⟩ := mem_image.mp hp1; obtain ⟨_, _, h2⟩ := mem_image.mp hp2
                  exact hxy (Prod.mk.inj h2).1.symm
              have hmiss_le : ∀ b ∈ M0, (N0.filter (fun a => ¬ G.Adj a b)).card ≤ dM b := fun b hb => by
                have h1 : N0.filter (fun a => G.Adj a b) = G.neighborFinset b ∩ N0 := by
                  ext a; simp [mem_filter, mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
                have h2 := Finset.card_filter_add_card_filter_not (s := N0) (p := fun a => G.Adj a b)
                rw [h1] at h2; have := hdegN_ge b hb; omega
              have hpair_le : ∀ b ∈ M0, (P.filter (fun p => ¬ G.Adj p.1 b ∧ ¬ G.Adj p.2 b)).card ≤
                  dM b * (dM b - 1) := fun b hb => by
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
                have hmb := hmiss_le b hb
                have hmul : Mb.card * (Mb.card - 1) ≤ dM b * (dM b - 1) :=
                  Nat.mul_le_mul hmb (Nat.sub_le_sub_right hmb 1)
                exact (card_le_card hsub).trans (hcard.symm ▸ hmul)
              have hsum_lt : ∑ p ∈ P, (M0.filter (fun b => ¬ G.Adj p.1 b ∧ ¬ G.Adj p.2 b)).card < P.card := by
                have hswap : ∑ p ∈ P, (M0.filter (fun b => ¬ G.Adj p.1 b ∧ ¬ G.Adj p.2 b)).card =
                    ∑ b ∈ M0, (P.filter (fun p => ¬ G.Adj p.1 b ∧ ¬ G.Adj p.2 b)).card := by
                  simp_rw [card_filter]; exact Finset.sum_comm
                rw [hswap]
                exact lt_of_le_of_lt (Finset.sum_le_sum hpair_le) (by omega)
              have hex_p : ∃ p ∈ P, (M0.filter (fun b => ¬ G.Adj p.1 b ∧ ¬ G.Adj p.2 b)).card = 0 := by
                by_contra hall0; push Not at hall0
                have hge : P.card ≤ ∑ p ∈ P, (M0.filter (fun b => ¬ G.Adj p.1 b ∧ ¬ G.Adj p.2 b)).card := by
                  calc P.card = ∑ _p ∈ P, 1 := by simp
                    _ ≤ ∑ p ∈ P, (M0.filter (fun b => ¬ G.Adj p.1 b ∧ ¬ G.Adj p.2 b)).card :=
                      Finset.sum_le_sum fun p hp => Nat.pos_of_ne_zero (hall0 p hp)
                omega
              obtain ⟨⟨a1, a2⟩, hpP, hp0⟩ := hex_p
              exact hpair_star a1 a2 (mem_product.mp (mem_filter.mp hpP).1).1 (mem_product.mp (mem_filter.mp hpP).1).2 fun b hb => by
                by_contra hno; push Not at hno
                have hmem : b ∈ M0.filter (fun b => ¬ G.Adj a1 b ∧ ¬ G.Adj a2 b) :=
                  mem_filter.mpr ⟨hb, hno.1, hno.2⟩
                have hpos := card_pos.mpr ⟨b, hmem⟩
                dsimp only at hp0; omega
            · -- 20 ≤ ∑ b ∈ M0, dM b * (dM b - 1)
              push Not at hsum_lt20
              -- Handshaking on G.induce M0 gives Even (∑ b ∈ M0, dM b)
              have hsum_even : Even (∑ b ∈ M0, dM b) := by
                let H := G.induce (M0 : Set V)
                have hHdeg : ∀ u : (M0 : Set V), H.degree u = dM u.1 := fun u => by
                  rw [← H.card_neighborFinset_eq_degree]
                  refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
                  · intro w hw
                    exact mem_inter.mpr ⟨(G.mem_neighborFinset u.1 w.1).mpr ((H.mem_neighborFinset u w).mp hw), w.2⟩
                  · intro w1 _ w2 _ h; exact Subtype.ext h
                  · intro y hy
                    exact ⟨⟨y, (mem_inter.mp hy).2⟩, (H.mem_neighborFinset u ⟨y, (mem_inter.mp hy).2⟩).mpr
                      ((G.mem_neighborFinset u.1 y).mp (mem_inter.mp hy).1), rfl⟩
                have h1 : ∑ b ∈ M0, dM b = ∑ u : (M0 : Set V), H.degree u := by
                  rw [← Finset.sum_coe_sort M0 dM]
                  exact Finset.sum_congr rfl fun u _ => (hHdeg u).symm
                rw [h1, H.sum_degrees_eq_twice_card_edges]
                exact ⟨H.edgeFinset.card, by ring⟩
              let S3 := M0.filter (fun b => dM b = 3)
              let S2 := M0.filter (fun b => dM b = 2)
              let S1 := M0.filter (fun b => dM b ≤ 1)
              have hpart_M0 : S3.card + S2.card + S1.card = 5 := by
                have hd12 : Disjoint S3 S2 := Finset.disjoint_left.mpr fun x h1 h2 => by
                  simp only [S3, S2, mem_filter] at h1 h2; omega
                have hd123 : Disjoint (S3 ∪ S2) S1 := Finset.disjoint_left.mpr fun x h1 h2 => by
                  simp only [S3, S2, S1, mem_union, mem_filter] at h1 h2; omega
                have hun : (S3 ∪ S2) ∪ S1 = M0 := by
                  ext x; simp only [S3, S2, S1, mem_union, mem_filter]
                  constructor
                  · rintro ((h | h) | h) <;> exact h.1
                  · intro hx; have h := hdM_le3 x hx
                    by_cases h3 : dM x = 3
                    · exact Or.inl (Or.inl ⟨hx, h3⟩)
                    · by_cases h2 : dM x = 2
                      · exact Or.inl (Or.inr ⟨hx, h2⟩)
                      · exact Or.inr ⟨hx, by omega⟩
                have h := congrArg Finset.card hun
                rw [card_union_of_disjoint hd123, card_union_of_disjoint hd12, hM5] at h; exact h
              have hquad_eq : ∑ b ∈ M0, dM b * (dM b - 1) = 6 * S3.card + 2 * S2.card := by
                have hd12 : Disjoint S3 S2 := Finset.disjoint_left.mpr fun x h1 h2 => by
                  simp only [S3, S2, mem_filter] at h1 h2; omega
                have hd123 : Disjoint (S3 ∪ S2) S1 := Finset.disjoint_left.mpr fun x h1 h2 => by
                  simp only [S3, S2, S1, mem_union, mem_filter] at h1 h2; omega
                have hun : (S3 ∪ S2) ∪ S1 = M0 := by
                  ext x; simp only [S3, S2, S1, mem_union, mem_filter]
                  constructor
                  · rintro ((h | h) | h) <;> exact h.1
                  · intro hx; have h := hdM_le3 x hx
                    by_cases h3 : dM x = 3
                    · exact Or.inl (Or.inl ⟨hx, h3⟩)
                    · by_cases h2 : dM x = 2
                      · exact Or.inl (Or.inr ⟨hx, h2⟩)
                      · exact Or.inr ⟨hx, by omega⟩
                rw [← hun, sum_union hd123, sum_union hd12]
                have hS3 : ∑ b ∈ S3, dM b * (dM b - 1) = 6 * S3.card := by
                  trans ∑ _b ∈ S3, 6
                  · exact Finset.sum_congr rfl fun b hb => by have := (mem_filter.mp hb).2; rw [this]
                  · rw [sum_const, smul_eq_mul, mul_comm]
                have hS2 : ∑ b ∈ S2, dM b * (dM b - 1) = 2 * S2.card := by
                  trans ∑ _b ∈ S2, 2
                  · exact Finset.sum_congr rfl fun b hb => by have := (mem_filter.mp hb).2; rw [this]
                  · rw [sum_const, smul_eq_mul, mul_comm]
                have hS1 : ∑ b ∈ S1, dM b * (dM b - 1) = 0 := by
                  exact Finset.sum_eq_zero fun b hb => by
                    have hle := (mem_filter.mp hb).2
                    have : dM b = 0 ∨ dM b = 1 := by omega
                    rcases this with h | h <;> simp [h]
                omega
              have hS3_ge3 : 3 ≤ S3.card := by omega
              have hS3_lt5 : S3.card < 5 := by
                by_contra hge5
                have hS3_eq : S3 = M0 := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
                have hsum15 : ∑ b ∈ M0, dM b = 15 := by
                  trans ∑ _b ∈ M0, 3
                  · exact Finset.sum_congr rfl fun b hb => (mem_filter.mp (hS3_eq.symm ▸ hb : b ∈ S3)).2
                  · rw [sum_const, smul_eq_mul, hM5]
                obtain ⟨k, hk⟩ := hsum_even; omega
              by_cases hS1_ne : S1.Nonempty
              · -- ∃ e ∈ M0 with dM e ≤ 1 ⇒ deg_N0 e ≥ 4. Since S3.card ≥ 3 and dM e ≤ 1, ∃ a ∈ S3 non-adj to e!
                obtain ⟨e, heS1⟩ := hS1_ne
                have heM : e ∈ M0 := (mem_filter.mp heS1).1
                have hde1 : dM e ≤ 1 := (mem_filter.mp heS1).2
                have heN4 : 4 ≤ (G.neighborFinset e ∩ N0).card := by have := hdegN_ge e heM; omega
                have hex_a : ∃ a ∈ S3, ¬ G.Adj a e := by
                  by_contra hall_adj; push Not at hall_adj
                  have hsub : S3 ⊆ G.neighborFinset e ∩ M0 := fun a ha =>
                    mem_inter.mpr ⟨(G.mem_neighborFinset e a).mpr (hall_adj a ha).symm, (mem_filter.mp ha).1⟩
                  have := card_le_card hsub; dsimp only [dM] at hde1; omega
                obtain ⟨a, haS3, hnae⟩ := hex_a
                have haM : a ∈ M0 := (mem_filter.mp haS3).1
                have hda3 : dM a = 3 := (mem_filter.mp haS3).2
                have hea_ne : e ≠ a := fun h => by rw [h] at hde1; omega
                have haN2 : 2 ≤ (G.neighborFinset a ∩ N0).card := by have := hdegN_ge a haM; omega
                have hinter : 0 < ((G.neighborFinset a ∩ N0) ∩ (G.neighborFinset e ∩ N0)).card := by
                  have hu : (G.neighborFinset a ∩ N0) ∪ (G.neighborFinset e ∩ N0) ⊆ N0 :=
                    union_subset inter_subset_right inter_subset_right
                  have h1 := card_le_card hu
                  have h2 := card_union_add_card_inter (G.neighborFinset a ∩ N0) (G.neighborFinset e ∩ N0)
                  omega
                obtain ⟨v, hv⟩ := card_pos.mp hinter
                exact hcommon3 a haM hda3 e heM hea_ne hnae v (mem_inter.mp (mem_inter.mp hv).1).2
                  ((G.mem_neighborFinset a v).mp (mem_inter.mp (mem_inter.mp hv).1).1).symm
                  ((G.mem_neighborFinset e v).mp (mem_inter.mp (mem_inter.mp hv).2).1).symm
              · -- S1 = ∅ ⇒ S3.card = 4 and S2.card = 1 (since S3.card = 3, S2.card = 2 gives odd sum 13)
                have hS1_0 : S1.card = 0 := by rw [card_eq_zero, Finset.eq_empty_iff_forall_notMem]; exact fun x hx => hS1_ne ⟨x, hx⟩
                have hS3_4 : S3.card = 4 := by
                  by_contra hne4
                  have hS3_3 : S3.card = 3 := by omega
                  have hS2_2 : S2.card = 2 := by omega
                  have hd12 : Disjoint S3 S2 := Finset.disjoint_left.mpr fun x h1 h2 => by
                    simp only [S3, S2, mem_filter] at h1 h2; omega
                  have hun : S3 ∪ S2 = M0 := by
                    ext x; simp only [S3, S2, mem_union, mem_filter]
                    constructor
                    · rintro (h | h) <;> exact h.1
                    · intro hx; have h := hdM_le3 x hx
                      have hgt1 : ¬ dM x ≤ 1 := fun h1 => hS1_ne ⟨x, mem_filter.mpr ⟨hx, h1⟩⟩
                      by_cases h3 : dM x = 3
                      · exact Or.inl ⟨hx, h3⟩
                      · exact Or.inr ⟨hx, by omega⟩
                  have hsum13 : ∑ b ∈ M0, dM b = 13 := by
                    rw [← hun, sum_union hd12]
                    have h3 : ∑ b ∈ S3, dM b = 9 := by
                      trans ∑ _b ∈ S3, 3
                      · exact Finset.sum_congr rfl fun b hb => (mem_filter.mp hb).2
                      · rw [sum_const, smul_eq_mul, hS3_3]
                    have h2 : ∑ b ∈ S2, dM b = 4 := by
                      trans ∑ _b ∈ S2, 2
                      · exact Finset.sum_congr rfl fun b hb => (mem_filter.mp hb).2
                      · rw [sum_const, smul_eq_mul, hS2_2]
                    omega
                  obtain ⟨k, hk⟩ := hsum_even; omega
                have hS2_1 : S2.card = 1 := by omega
                obtain ⟨e, heS2⟩ := card_pos.mp (by omega : 0 < S2.card)
                have heM : e ∈ M0 := (mem_filter.mp heS2).1
                have hde2 : dM e = 2 := (mem_filter.mp heS2).2
                have hall_S3 : ∀ x ∈ M0, x ≠ e → dM x = 3 := fun x hxM hxe => by
                  by_contra hne3
                  have hxS2 : x ∈ S2 := by
                    have hle := hdM_le3 x hxM
                    have hgt1 : ¬ dM x ≤ 1 := fun h1 => hS1_ne ⟨x, mem_filter.mpr ⟨hxM, h1⟩⟩
                    exact mem_filter.mpr ⟨hxM, by omega⟩
                  have hpair : ({x, e} : Finset V) ⊆ S2 := insert_subset hxS2 (singleton_subset_iff.mpr heS2)
                  have := card_le_card hpair; rw [card_pair hxe] at this; omega
                -- If ANY a ∈ M0 with dM a = 3 shares an N0-neighbor with its non-neighbor b ∈ M0, done!
                by_cases hhit : ∃ a ∈ M0, dM a = 3 ∧ ∃ b ∈ M0, b ≠ a ∧ ¬ G.Adj a b ∧ ∃ v ∈ N0, G.Adj v a ∧ G.Adj v b
                · obtain ⟨a, haM, hda3, b, hbM, hba, hnab, v, hvN, hva, hvb⟩ := hhit
                  exact hcommon3 a haM hda3 b hbM hba hnab v hvN hva hvb
                · push Not at hhit
                  let EN := G.neighborFinset e ∩ N0
                  let FN := N0 \ EN
                  have hEN_ge3 : 3 ≤ EN.card := by have := hdegN_ge e heM; dsimp only [EN]; omega
                  have hFN_card : FN.card = N0.card - EN.card := Finset.card_sdiff_of_subset inter_subset_right
                  -- Pick any non-neighbor u0 of e in M0 (exists since |M0.erase e| = 4 and dM e = 2)
                  have hex_u0 : ∃ u0 ∈ M0, u0 ≠ e ∧ ¬ G.Adj e u0 := by
                    by_contra hno; push Not at hno
                    have hsub : M0.erase e ⊆ G.neighborFinset e ∩ M0 := fun x hx =>
                      mem_inter.mpr ⟨(G.mem_neighborFinset e x).mpr (hno x (mem_erase.mp hx).2 (mem_erase.mp hx).1), (mem_erase.mp hx).2⟩
                    have := card_le_card hsub; rw [card_erase_of_mem heM, hM5] at this; dsimp only [dM] at hde2; omega
                  have hnon_e_eq : ∀ u ∈ M0, u ≠ e → ¬ G.Adj e u → G.neighborFinset u ∩ N0 = FN := fun u huM hue hneu => by
                    have hdu3 : dM u = 3 := hall_S3 u huM hue
                    have huN2 : 2 ≤ (G.neighborFinset u ∩ N0).card := by have := hdegN_ge u huM; omega
                    have hsub : G.neighborFinset u ∩ N0 ⊆ FN := fun v hv => by
                      have hvN : v ∈ N0 := (mem_inter.mp hv).2
                      have hvu : G.Adj v u := ((G.mem_neighborFinset u v).mp (mem_inter.mp hv).1).symm
                      refine mem_sdiff.mpr ⟨hvN, fun hvE => ?_⟩
                      have hve : G.Adj v e := ((G.mem_neighborFinset e v).mp (mem_inter.mp hvE).1).symm
                      exact hhit u huM hdu3 e heM hue.symm (fun h => hneu h.symm) v hvN hvu hve
                    exact eq_of_subset_of_card_le hsub (by omega)
                  obtain ⟨u0, hu0M, hu0e, hneu0⟩ := hex_u0
                  have hFN_2 : FN.card = 2 := by
                    have h1 := congrArg Finset.card (hnon_e_eq u0 hu0M hu0e hneu0)
                    have hu0N2 : 2 ≤ (G.neighborFinset u0 ∩ N0).card := by have := hdegN_ge u0 hu0M; have := hall_S3 u0 hu0M hu0e; omega
                    omega
                  have hEN_3 : EN.card = 3 := by omega
                  -- Let a, b be the 2 neighbors of e in M0
                  obtain ⟨a, haE, b, hbE, hab⟩ := Finset.one_lt_card.mp (by dsimp only [dM] at hde2; omega : 1 < (G.neighborFinset e ∩ M0).card)
                  have haM : a ∈ M0 := (mem_inter.mp haE).2
                  have hbM : b ∈ M0 := (mem_inter.mp hbE).2
                  have hea : G.Adj e a := (G.mem_neighborFinset e a).mp (mem_inter.mp haE).1
                  have heb : G.Adj e b := (G.mem_neighborFinset e b).mp (mem_inter.mp hbE).1
                  have hae : a ≠ e := hea.ne.symm
                  have hbe : b ≠ e := heb.ne.symm
                  have hda3 : dM a = 3 := hall_S3 a haM hae
                  have hdb3 : dM b = 3 := hall_S3 b hbM hbe
                  have hnab : ¬ G.Adj a b := by
                    intro hadj
                    -- Then a has 2 neighbors e, b and dM a = 3, so some non-neighbor w of a in M0 has w ≠ e, w ≠ b,
                    -- hence ¬ G.Adj e w (since G.neighborFinset e ∩ M0 = {a, b}), so w has 2 non-neighbors e and a, contradicting dM w = 3!
                    have hneM : G.neighborFinset e ∩ M0 = {a, b} :=
                      (eq_of_subset_of_card_le (insert_subset haE (singleton_subset_iff.mpr hbE))
                        (by rw [card_pair hab]; dsimp only [dM] at hde2; omega)).symm
                    have hex_w : ∃ w ∈ M0, w ≠ a ∧ ¬ G.Adj a w := by
                      by_contra hno; push Not at hno
                      have hsub : M0.erase a ⊆ G.neighborFinset a ∩ M0 := fun x hx =>
                        mem_inter.mpr ⟨(G.mem_neighborFinset a x).mpr (hno x (mem_erase.mp hx).2 (mem_erase.mp hx).1), (mem_erase.mp hx).2⟩
                      have := card_le_card hsub; rw [card_erase_of_mem haM, hM5] at this; dsimp only [dM] at hda3; omega
                    obtain ⟨w, hwM, hwa, hnaw⟩ := hex_w
                    have hwe : w ≠ e := fun h => hnaw (h ▸ hea.symm)
                    have hwb : w ≠ b := fun h => hnaw (h ▸ hadj)
                    have hnew : ¬ G.Adj e w := fun h => by
                      have : w ∈ ({a, b} : Finset V) := hneM ▸ mem_inter.mpr ⟨(G.mem_neighborFinset e w).mpr h, hwM⟩
                      rcases mem_insert.mp this with r1 | r2
                      · exact hwa r1
                      · exact hwb (mem_singleton.mp r2)
                    have hdw3 : dM w = 3 := hall_S3 w hwM hwe
                    have hsub : G.neighborFinset w ∩ M0 ⊆ ((M0.erase w).erase e).erase a := fun z hz => by
                      have hwz := (G.mem_neighborFinset w z).mp (mem_inter.mp hz).1
                      have hzM := (mem_inter.mp hz).2
                      exact mem_erase.mpr ⟨fun h => hnaw (h ▸ hwz).symm,
                        mem_erase.mpr ⟨fun h => hnew (h ▸ hwz).symm, mem_erase.mpr ⟨hwz.ne.symm, hzM⟩⟩⟩
                    have hc := card_le_card hsub
                    rw [card_erase_of_mem (mem_erase.mpr ⟨hae, mem_erase.mpr ⟨hwa.symm, haM⟩⟩),
                        card_erase_of_mem (mem_erase.mpr ⟨hwe.symm, heM⟩), card_erase_of_mem hwM, hM5] at hc
                    dsimp only [dM] at hdw3; omega
                  have hdisj_ab : Disjoint (G.neighborFinset a ∩ N0) (G.neighborFinset b ∩ N0) :=
                    Finset.disjoint_left.mpr fun v hva hvb =>
                      hhit a haM hda3 b hbM hab.symm hnab v (mem_inter.mp hva).2
                        ((G.mem_neighborFinset a v).mp (mem_inter.mp hva).1).symm
                        ((G.mem_neighborFinset b v).mp (mem_inter.mp hvb).1).symm
                  have haN2 : 2 ≤ (G.neighborFinset a ∩ N0).card := by have := hdegN_ge a haM; omega
                  have hbN2 : 2 ≤ (G.neighborFinset b ∩ N0).card := by have := hdegN_ge b hbM; omega
                  have hex_FN : (∃ y ∈ G.neighborFinset a ∩ N0, y ∈ FN) ∨ (∃ y ∈ G.neighborFinset b ∩ N0, y ∈ FN) := by
                    by_contra hno; push Not at hno
                    have hsub : (G.neighborFinset a ∩ N0) ∪ (G.neighborFinset b ∩ N0) ⊆ EN := fun v hv => by
                      rcases mem_union.mp hv with h | h
                      · by_contra hvE; exact hno.1 v h (mem_sdiff.mpr ⟨(mem_inter.mp h).2, hvE⟩)
                      · by_contra hvE; exact hno.2 v h (mem_sdiff.mpr ⟨(mem_inter.mp h).2, hvE⟩)
                    have := card_le_card hsub; rw [card_union_of_disjoint hdisj_ab] at this; omega
                  have hneM : G.neighborFinset e ∩ M0 = {a, b} :=
                    (eq_of_subset_of_card_le (insert_subset haE (singleton_subset_iff.mpr hbE))
                      (by rw [card_pair hab]; dsimp only [dM] at hde2; omega)).symm
                  have hclose_xy : ∀ (p q : V), p ∈ M0 → q ∈ M0 → ({p, q} : Finset V) = {a, b} →
                      Disjoint (G.neighborFinset p ∩ N0) (G.neighborFinset q ∩ N0) →
                      2 ≤ (G.neighborFinset q ∩ N0).card →
                      (∃ y ∈ G.neighborFinset p ∩ N0, y ∈ FN) →
                      ∃ D ⊆ C, w0 ∈ D ∧ D.card ≤ 3 ∧ IsConnectedSet G D ∧
                        ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
                    intro p q hpM hqM hpq hdj hqN2 ⟨y, hyp, hyFN⟩
                    have hyN : y ∈ N0 := (mem_inter.mp hyp).2
                    have hyp_adj : G.Adj y p := ((G.mem_neighborFinset p y).mp (mem_inter.mp hyp).1).symm
                    have hex_x : ∃ x ∈ G.neighborFinset q ∩ N0, x ∈ EN := by
                      by_contra hno; push Not at hno
                      have hsub : G.neighborFinset q ∩ N0 ⊆ FN.erase y := fun x hx =>
                        mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp hdj hyp (h ▸ hx),
                          mem_sdiff.mpr ⟨(mem_inter.mp hx).2, hno x hx⟩⟩
                      have := card_le_card hsub; rw [card_erase_of_mem hyFN, hFN_2] at this; omega
                    obtain ⟨x, hxq, hxEN⟩ := hex_x
                    have hxN : x ∈ N0 := (mem_inter.mp hxq).2
                    have hxq_adj : G.Adj x q := ((G.mem_neighborFinset q x).mp (mem_inter.mp hxq).1).symm
                    have hxe_adj : G.Adj x e := ((G.mem_neighborFinset e x).mp (mem_inter.mp hxEN).1).symm
                    exact hpair_star x y hxN hyN fun w hwM => by
                      by_cases hwe : w = e
                      · exact Or.inl (hwe ▸ hxe_adj)
                      · by_cases hwp : w = p
                        · exact Or.inr (hwp ▸ hyp_adj)
                        · by_cases hwq : w = q
                          · exact Or.inl (hwq ▸ hxq_adj)
                          · have hnew : ¬ G.Adj e w := fun h => by
                              have hmem : w ∈ ({p, q} : Finset V) := hpq ▸ hneM ▸ mem_inter.mpr ⟨(G.mem_neighborFinset e w).mpr h, hwM⟩
                              rcases mem_insert.mp hmem with r1 | r2
                              · exact hwp r1
                              · exact hwq (mem_singleton.mp r2)
                            have hyw : y ∈ G.neighborFinset w ∩ N0 := (hnon_e_eq w hwM hwe hnew).symm ▸ hyFN
                            exact Or.inr ((G.mem_neighborFinset w y).mp (mem_inter.mp hyw).1).symm
                  rcases hex_FN with h1 | h2
                  · exact hclose_xy a b haM hbM rfl hdisj_ab hbN2 h1
                  · exact hclose_xy b a hbM haM (Finset.pair_comm b a) hdisj_ab.symm haN2 h2
  · -- |C| ≤ 12 ⇒ |D| ≤ 4 or K_6 ⊔ K_6 split
    by_cases hall : ∀ b ∈ M0, 1 ≤ (G.neighborFinset b ∩ N0).card
    · refine Or.inl ?_
      by_cases hM3 : M0.card ≤ 3
      · obtain ⟨K, hKN, hKc, hKd⟩ := hpick M0 (Subset.refl _) hall
        obtain ⟨h1, h2, h3, h4⟩ := hwrap_star K hKN hKd
        exact ⟨insert w0 K, h1, h2, by have := card_insert_le w0 K; omega, h3, h4⟩
      · by_cases hex : ∃ x ∈ M0, M0.card ≤ (G.neighborFinset x ∩ M0).card + 2
        · exact hDichot 1 hall hex
        · push Not at hex
          by_cases hM4 : M0.card = 4
          · obtain ⟨D, hDC, hwD, hDc, hDconn, hDdom⟩ :=
              h1step 2 2 4 (by omega) hall (fun b hb => by have := hM0_split b hb; have := hex b hb; omega) (by omega) (by omega)
            exact ⟨D, hDC, hwD, by omega, hDconn, hDdom⟩
          · by_cases hM5 : M0.card = 5
            · obtain ⟨D, hDC, hwD, hDc, hDconn, hDdom⟩ :=
                h1step 2 3 3 (by omega) hall (fun b hb => by have := hM0_split b hb; have := hex b hb; omega) (by omega) (by omega)
              exact ⟨D, hDC, hwD, by omega, hDconn, hDdom⟩
            · -- M0.card = 6, N0.card = 5, every b ∈ M0 has deg_N0 ≥ 2 ⇒ miss ≤ 3;
              -- 6 * (3 * 2) = 36 < (1 + 1) * (5 * 4) = 40 gives (a1, a2) missing ≤ 1 vertex of M0!
              have hM6 : M0.card = 6 := by omega
              have hN5 : N0.card = 5 := by omega
              have hmiss : ∀ b ∈ M0, (N0.filter (fun a => ¬ G.Adj a b)).card ≤ 3 := fun b hb => by
                have h1 : N0.filter (fun a => G.Adj a b) = G.neighborFinset b ∩ N0 := by
                  ext a; simp [mem_filter, mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
                have h2 := Finset.card_filter_add_card_filter_not (s := N0) (p := fun a => G.Adj a b)
                rw [h1] at h2; have := hM0_split b hb; have := hex b hb; omega
              obtain ⟨a1, ha1N, a2, ha2N, _, hR1⟩ :=
                exists_ordered_pair_avg G N0 N0 M0 (Subset.refl N0) (r := 3) (m := 1) hmiss (by rw [hM6, hN5]; decide)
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
    · push Not at hall
      obtain ⟨x, hxM, hx0⟩ := hall
      have hx_sub : G.neighborFinset x ∩ M0 ⊆ M0.erase x := fun y hy =>
        mem_erase.mpr ⟨((G.mem_neighborFinset x y).mp (mem_inter.mp hy).1).ne.symm, (mem_inter.mp hy).2⟩
      have hx_degM : 5 ≤ (G.neighborFinset x ∩ M0).card := by have := hM0_split x hxM; omega
      have hM6 : M0.card = 6 := by have := card_le_card hx_sub; rw [card_erase_of_mem hxM] at this; omega
      have hx_eq : G.neighborFinset x ∩ M0 = M0.erase x := eq_of_subset_of_card_le hx_sub (by rw [card_erase_of_mem hxM]; omega)
      refine Or.inr ⟨x, mem_of_mem_erase (mem_sdiff.mp hxM).1, fun v hvC => ?_⟩
      by_cases hvw : v = w0; exact Or.inl hvw
      by_cases hvn : v ∈ N0; exact Or.inr (Or.inl ((G.mem_neighborFinset w0 v).mp (mem_inter.mp hvn).1))
      by_cases hvx : v = x; exact Or.inr (Or.inr (Or.inl hvx))
      have hvM : v ∈ M0.erase x := mem_erase.mpr ⟨hvx, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvw, hvC⟩, hvn⟩⟩
      rw [← hx_eq] at hvM
      exact Or.inr (Or.inr (Or.inr ((G.mem_neighborFinset x v).mp (mem_inter.mp hvM).1)))

/-- **Extreme `k = 1` closure for `s = 7`, `Δ ∈ {5, 6}`, `11 ≤ C0.card`** (`C1.card ∈ {6, 7}`):
    proves `(14 : ℝ) ≤ Ls G` via a connected dominating set of size `≤ Δ`. -/
theorem delZ_k1_extreme_s7 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z u : V) (huz : u ≠ z) {Δ : ℕ}
    (hΔ5 : 5 ≤ Δ) (hΔ6 : Δ ≤ 6)
    (hn : Fintype.card V = 14 + Δ)
    (hrest : ∀ v : V, v ≠ z → 7 ≤ G.degree v)
    (C0 C1 : Finset V) (hC0ne : C0.Nonempty) (hC1ne : C1.Nonempty)
    (hC0_big : 11 ≤ C0.card)
    (hz0 : z ∉ C0) (hz1 : z ∉ C1) (hu0 : u ∉ C0) (hu1 : u ∉ C1)
    (hdisj : Disjoint C0 C1)
    (hpart : ∀ v : V, v = z ∨ v = u ∨ v ∈ C0 ∨ v ∈ C1)
    (hno01 : ∀ x ∈ C0, ∀ y ∈ C1, ¬ G.Adj x y) :
    (14 : ℝ) ≤ Ls G := by
  have hC0_add_C1 : C0.card + C1.card = 12 + Δ := by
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
  have hdegC0 : ∀ v ∈ C0, 5 ≤ (G.neighborFinset v ∩ C0).card := fun v hv => by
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
  have hdegC1 : ∀ v ∈ C1, 5 ≤ (G.neighborFinset v ∩ C1).card := fun v hv => by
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
  have hC1_ge : 6 ≤ C1.card := by
    obtain ⟨w1, hw1⟩ := hC1ne
    have hsub : G.neighborFinset w1 ∩ C1 ⊆ C1.erase w1 := fun x hx =>
      mem_erase.mpr ⟨((G.mem_neighborFinset w1 x).mp (mem_inter.mp hx).1).ne.symm, (mem_inter.mp hx).2⟩
    have h1 := (hdegC1 w1 hw1).trans (card_le_card hsub); rw [card_erase_of_mem hw1] at h1; omega
  have hfinish : ∀ D : Finset V, D.card ≤ Δ → IsConnectedSet G D → IsDomSet G D → (14 : ℝ) ≤ Ls G := fun D hDc hDconn hdom => by
    have hls := ls_ge_of_cds G D hDconn hdom
    have h14 : (14 : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
      exact_mod_cast (show 14 ≤ Fintype.card V - D.card by omega)
    exact h14.trans hls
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
  have hdeg_6_of_not_adj : ∀ v ∈ C1, ∀ oth : V, (oth = z ∨ oth = u) → ¬ G.Adj v oth →
      6 ≤ (G.neighborFinset v ∩ C1).card := by
    intro v hvC oth hoth hno_oth
    have hvz : v ≠ z := fun h => hz1 (h ▸ hvC)
    let keep : V := if oth = z then u else z
    have hsub : G.neighborFinset v ⊆ insert keep (G.neighborFinset v ∩ C1) := fun w hw => by
      have hvw := (G.mem_neighborFinset v w).mp hw
      rcases hpart w with rfl | rfl | hw0 | hw1
      · rcases hoth with rfl | rfl
        · exact absurd hvw hno_oth
        · dsimp only [keep]; rw [if_neg huz]; exact mem_insert_self _ _
      · rcases hoth with rfl | rfl
        · dsimp only [keep]; rw [if_pos rfl]; exact mem_insert_self _ _
        · exact absurd hvw hno_oth
      · exact absurd hvw.symm (hno01 w hw0 v hvC)
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hw, hw1⟩)
    have hdeg := hrest v hvz; rw [← G.card_neighborFinset_eq_degree] at hdeg
    have h1 := (card_le_card hsub).trans (card_insert_le _ _); omega
  by_cases hC1_6 : C1.card = 6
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
      have hcr : (insert u (insert z (C1.erase w1))).card = 7 := by
        rw [card_insert_of_notMem (fun h => (mem_insert.mp h).elim huz (fun h' => hu1 (mem_of_mem_erase h'))),
            card_insert_of_notMem (fun h => hz1 (mem_of_mem_erase h)), card_erase_of_mem hw1, hC1_6]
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
        (∀ v ∈ C0, v ∈ D0 ∨ ∃ d ∈ D0, G.Adj d v) → (14 : ℝ) ≤ Ls G := fun D0 _ hw0D0 hD0c hD0conn hD0dom => by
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
    by_cases hΔ5_eq : Δ = 5
    · obtain ⟨D0, h1, h2, h3, h4, h5⟩ := (conn_dom_of_deg5 G C0 w0 hw0 hdegC0).2.1 (by omega)
      exact hclose_D0 D0 h1 h2 (by omega) h4 h5
    · have hΔ6_eq : Δ = 6 := by omega
      rcases (conn_dom_of_deg5 G C0 w0 hw0 hdegC0).2.2 (by omega) with ⟨D0, h1, h2, h3, h4, h5⟩ | ⟨x, hxC0, hxdom⟩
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
          have hD_core : ∀ (D0 : Finset V), D0.card ≤ 6 → IsConnectedSet G D0 → w0 ∈ D0 → x ∈ D0 → w1 ∈ D0 → (14 : ℝ) ≤ Ls G := fun D0 hD0c hD0conn hw0D hxD hw1D => by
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
          have hadd_x : ∀ (S0 : Finset V), S0.card ≤ 5 → IsConnectedSet G S0 → w0 ∈ S0 → w1 ∈ S0 → m ∈ S0 → (14 : ℝ) ≤ Ls G := fun S0 hS0c hS0conn hw0S hw1S hmS => by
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
  · -- C1.card = 7, C0.card = 11, Δ = 6
    have hC1_7 : C1.card = 7 := by omega
    have hC0_11 : C0.card = 11 := by omega
    have hΔ_6 : Δ = 6 := by omega
    have hgetD1_sing : ∀ w1 ∈ C1, 6 ≤ (G.neighborFinset w1 ∩ C1).card →
        ∃ D1 ⊆ C1, w1 ∈ D1 ∧ D1.card ≤ 1 ∧ IsConnectedSet G D1 ∧
          ∀ v ∈ C1, v ∈ D1 ∨ ∃ d ∈ D1, G.Adj d v := fun w1 hw1 hdeg6 => by
      have hsub : G.neighborFinset w1 ∩ C1 ⊆ C1.erase w1 := fun x hx =>
        mem_erase.mpr ⟨((G.mem_neighborFinset w1 x).mp (mem_inter.mp hx).1).ne.symm, (mem_inter.mp hx).2⟩
      have heq : G.neighborFinset w1 ∩ C1 = C1.erase w1 := eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hw1]; omega)
      refine ⟨{w1}, singleton_subset_iff.mpr hw1, mem_singleton_self _, by simp,
        ⟨⟨w1, mem_singleton_self _⟩, fun a ha b hb => by rw [mem_singleton.mp ha, mem_singleton.mp hb]; exact reachIn_refl (mem_singleton_self _)⟩, fun v hv => ?_⟩
      by_cases hvw : v = w1; exact Or.inl (hvw ▸ mem_singleton_self _)
      have hv' : v ∈ G.neighborFinset w1 ∩ C1 := heq ▸ mem_erase.mpr ⟨hvw, hv⟩
      exact Or.inr ⟨w1, mem_singleton_self _, (G.mem_neighborFinset w1 v).mp (mem_inter.mp hv').1⟩
    have hsame : ∀ hub oth : V, (hub = u ∧ oth = z ∨ hub = z ∧ oth = u) →
        (∃ w0 ∈ C0, G.Adj hub w0) → (∃ w1 ∈ C1, G.Adj hub w1) → (14 : ℝ) ≤ Ls G := by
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
      obtain ⟨D0, _, hw0D0, hD0c, hD0conn, hD0dom⟩ := (conn_dom_of_deg5 G C0 w0 hw0 hdegC0).2.1 (by omega)
      by_cases hdom_oth : G.Adj hub oth ∨ G.Adj w0 oth ∨ G.Adj w1 oth
      · obtain ⟨D1, _, hw1D1, hD1c, hD1conn, hD1dom⟩ := (conn_dom_of_deg5 G C1 w1 hw1 hdegC1).1 (by omega)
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
        have hdeg1_6 : 6 ≤ (G.neighborFinset w1 ∩ C1).card := hdeg_6_of_not_adj w1 hw1 oth hoth_uz hdom_oth.2.2
        obtain ⟨D1, _, hw1D1, hD1c, hD1conn, hD1dom⟩ := hgetD1_sing w1 hw1 hdeg1_6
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
            G.Adj h0 w0 → G.Adj h1 w1 → (∀ w ∈ C0, ¬ G.Adj h1 w) → (∀ w ∈ C1, ¬ G.Adj h0 w) → (14 : ℝ) ≤ Ls G := by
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
          have hdeg1_6 : 6 ≤ (G.neighborFinset w1 ∩ C1).card :=
            hdeg_6_of_not_adj w1 hw1 h0 hh0_uz (fun h => hno_h0C1 w1 hw1 h.symm)
          obtain ⟨D0, _, hw0D0, hD0c, hD0conn, hD0dom⟩ := (conn_dom_of_deg5 G C0 w0 hw0 hdegC0).2.1 (by omega)
          obtain ⟨D1, _, hw1D1, hD1c, hD1conn, hD1dom⟩ := hgetD1_sing w1 hw1 hdeg1_6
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

/-- **Non-Ore closure at `|C0| = 10`, `s = 7`, `Δ ∈ {5, 6}`**:
    if `C0.card = 10` and `∃ x ∈ C0` with `deg_{C0}(x) = 5` (hence `x` is adjacent to BOTH `u` and `z`),
    proves `(14 : ℝ) ≤ Ls G` via a connected dominating set of size `≤ Δ`. -/
lemma delZ_k1_non_ore_s7 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z u : V) (huz : u ≠ z) {Δ : ℕ}
    (hΔ5 : 5 ≤ Δ) (hΔ6 : Δ ≤ 6)
    (hn : Fintype.card V = 14 + Δ)
    (hrest : ∀ v : V, v ≠ z → 7 ≤ G.degree v)
    (C0 C1 : Finset V) (hC0_10 : C0.card = 10) (hC1_card : C1.card = 2 + Δ)
    (hz0 : z ∉ C0) (hz1 : z ∉ C1) (hu0 : u ∉ C0) (hu1 : u ∉ C1)
    (hpart : ∀ v : V, v = z ∨ v = u ∨ v ∈ C0 ∨ v ∈ C1)
    (hno01 : ∀ x ∈ C0, ∀ y ∈ C1, ¬ G.Adj x y)
    (hdegC0 : ∀ v ∈ C0, 5 ≤ (G.neighborFinset v ∩ C0).card)
    (hdegC1 : ∀ v ∈ C1, 5 ≤ (G.neighborFinset v ∩ C1).card)
    (x : V) (hx0 : x ∈ C0) (hxu : G.Adj u x) (hxz : G.Adj z x) :
    (14 : ℝ) ≤ Ls G := by
  have hfinish : ∀ D : Finset V, D.card ≤ Δ → IsConnectedSet G D → IsDomSet G D → (14 : ℝ) ≤ Ls G := fun D hDc hDconn hdom => by
    have hls := ls_ge_of_cds G D hDconn hdom
    have h14 : (14 : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
      exact_mod_cast (show 14 ≤ Fintype.card V - D.card by omega)
    exact h14.trans hls
  obtain ⟨D0, _, hxD0, hD0c, hD0conn, hD0dom⟩ := (conn_dom_of_deg5 G C0 x hx0 hdegC0).2.1 (by omega)
  by_cases hΔ5_eq : Δ = 5
  · -- C1.card = 7
    have hC1_7 : C1.card = 7 := by omega
    by_cases hall_u : ∀ v ∈ C1, G.Adj u v
    · let D := insert u D0
      have hDc : D.card ≤ Δ := by dsimp only [D]; have := card_insert_le u D0; omega
      have hDconn : IsConnectedSet G D := isConnectedSet_insert_of_adj G hD0conn hxD0 hxu
      refine hfinish D hDc hDconn fun v => ?_
      rcases hpart v with hvz | hvu | hv0 | hv1
      · exact ⟨x, mem_insert_of_mem hxD0, mem_insert_of_mem ((G.mem_neighborFinset v x).mpr (hvz ▸ hxz))⟩
      · exact ⟨u, mem_insert_self _ _, hvu ▸ mem_insert_self _ _⟩
      · rcases hD0dom v hv0 with hvD | ⟨d, hdD, hdv⟩
        · exact ⟨v, mem_insert_of_mem hvD, mem_insert_self _ _⟩
        · exact ⟨d, mem_insert_of_mem hdD, mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
      · exact ⟨u, mem_insert_self _ _, mem_insert_of_mem ((G.mem_neighborFinset v u).mpr (hall_u v hv1).symm)⟩
    · push Not at hall_u
      obtain ⟨v1, hv1C1, hnuv1⟩ := hall_u
      have hv1_sub : G.neighborFinset v1 ⊆ insert z (C1.erase v1) := fun w hw => by
        have hvw := (G.mem_neighborFinset v1 w).mp hw
        rcases hpart w with rfl | rfl | hw0 | hw1
        · exact mem_insert_self _ _
        · exact absurd hvw.symm hnuv1
        · exact absurd hvw.symm (hno01 w hw0 v1 hv1C1)
        · exact mem_insert_of_mem (mem_erase.mpr ⟨hvw.ne.symm, hw1⟩)
      have hdeg1 := hrest v1 (fun h => hz1 (h ▸ hv1C1)); rw [← G.card_neighborFinset_eq_degree] at hdeg1
      have hcr : (insert z (C1.erase v1)).card = 7 := by
        rw [card_insert_of_notMem (fun h => hz1 (mem_of_mem_erase h)), card_erase_of_mem hv1C1, hC1_7]
      have heq : G.neighborFinset v1 = insert z (C1.erase v1) := eq_of_subset_of_card_le hv1_sub (by omega)
      have hzv1 : G.Adj z v1 := ((G.mem_neighborFinset v1 z).mp (heq ▸ mem_insert_self _ _)).symm
      have hv1_all : ∀ v ∈ C1, v = v1 ∨ G.Adj v1 v := fun v hv1 => by
        by_cases h : v = v1; exact Or.inl h
        exact Or.inr ((G.mem_neighborFinset v1 v).mp (heq ▸ mem_insert_of_mem (mem_erase.mpr ⟨h, hv1⟩)))
      let D := insert v1 (insert z D0)
      have hDc : D.card ≤ Δ := by
        dsimp only [D]; have h1 := card_insert_le v1 (insert z D0); have h2 := card_insert_le z D0; omega
      have hDconn : IsConnectedSet G D :=
        isConnectedSet_insert_of_adj G (isConnectedSet_insert_of_adj G hD0conn hxD0 hxz) (mem_insert_self _ _) hzv1.symm
      refine hfinish D hDc hDconn fun v => ?_
      rcases hpart v with hvz | hvu | hv0 | hv1
      · exact ⟨z, mem_insert_of_mem (mem_insert_self _ _), hvz ▸ mem_insert_self _ _⟩
      · exact ⟨x, mem_insert_of_mem (mem_insert_of_mem hxD0), mem_insert_of_mem ((G.mem_neighborFinset v x).mpr (hvu ▸ hxu))⟩
      · rcases hD0dom v hv0 with hvD | ⟨d, hdD, hdv⟩
        · exact ⟨v, mem_insert_of_mem (mem_insert_of_mem hvD), mem_insert_self _ _⟩
        · exact ⟨d, mem_insert_of_mem (mem_insert_of_mem hdD), mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
      · rcases hv1_all v hv1 with rfl | hvv1
        · exact ⟨v, mem_insert_self _ _, mem_insert_self _ _⟩
        · exact ⟨v1, mem_insert_self _ _, mem_insert_of_mem ((G.mem_neighborFinset v v1).mpr hvv1.symm)⟩
  · -- Δ = 6, C1.card = 8
    have hΔ6_eq : Δ = 6 := by omega
    have hC1_8 : C1.card = 8 := by omega
    have hC1ne : C1.Nonempty := card_pos.mp (by omega)
    obtain ⟨w1, hw1, y, hyNot, hwy⟩ := exists_edge_leaving_k1 G hConn C1 hC1ne
      ⟨z, mem_sdiff.mpr ⟨mem_univ z, hz1⟩⟩
    have hw1uz : G.Adj u w1 ∨ G.Adj z w1 := by
      rcases hpart y with hyz | hyu | hy0 | hy1
      · exact Or.inr (hyz ▸ hwy.symm)
      · exact Or.inl (hyu ▸ hwy.symm)
      · exact absurd hwy.symm (hno01 y hy0 w1 hw1)
      · exact absurd hy1 hyNot
    let hub : V := if G.Adj u w1 then u else z
    have hhub_w1 : G.Adj hub w1 := by dsimp only [hub]; split_ifs with h; exact h; exact hw1uz.resolve_left h
    have hhub_x : G.Adj hub x := by dsimp only [hub]; split_ifs; exact hxu; exact hxz
    obtain ⟨D1, _, hw1D1, hD1c, hD1conn, hD1dom⟩ := (conn_dom_of_deg5 G C1 w1 hw1 hdegC1).1 (by omega)
    let D := insert hub D0 ∪ D1
    have hDc : D.card ≤ Δ := by
      dsimp only [D]; have h1 := card_union_le (insert hub D0) D1; have h2 := card_insert_le hub D0; omega
    have hDconn : IsConnectedSet G D := by
      have hA : IsConnectedSet G (insert hub D0) := isConnectedSet_insert_of_adj G hD0conn hxD0 hhub_x
      refine ⟨⟨hub, mem_union_left _ (mem_insert_self _ _)⟩, fun a ha b hb => ?_⟩
      have hAB : ReachIn G D hub w1 :=
        ⟨SimpleGraph.Walk.cons hhub_w1 SimpleGraph.Walk.nil, fun w hw => by
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl
          · exact mem_union_left _ (mem_insert_self _ _)
          · exact mem_union_right _ hw1D1⟩
      have hA_in : ∀ p ∈ insert hub D0, ReachIn G D p hub := fun p hp =>
        reachIn_mono subset_union_left (hA.2 p hp hub (mem_insert_self _ _))
      have hB_in : ∀ q ∈ D1, ReachIn G D w1 q := fun q hq =>
        reachIn_mono subset_union_right (hD1conn.2 w1 hw1D1 q hq)
      rcases mem_union.mp ha with haA | haB <;> rcases mem_union.mp hb with hbA | hbB
      · exact reachIn_mono subset_union_left (hA.2 a haA b hbA)
      · exact reachIn_trans (reachIn_trans (hA_in a haA) hAB) (hB_in b hbB)
      · exact reachIn_trans (reachIn_trans (reachIn_symm (hB_in a haB)) (reachIn_symm hAB)) (reachIn_symm (hA_in b hbA))
      · exact reachIn_mono subset_union_right (hD1conn.2 a haB b hbB)
    refine hfinish D hDc hDconn fun v => ?_
    rcases hpart v with hvz | hvu | hv0 | hv1
    · exact ⟨x, mem_union_left _ (mem_insert_of_mem hxD0), mem_insert_of_mem ((G.mem_neighborFinset v x).mpr (hvz ▸ hxz))⟩
    · exact ⟨x, mem_union_left _ (mem_insert_of_mem hxD0), mem_insert_of_mem ((G.mem_neighborFinset v x).mpr (hvu ▸ hxu))⟩
    · rcases hD0dom v hv0 with hvD | ⟨d, hdD, hdv⟩
      · exact ⟨v, mem_union_left _ (mem_insert_of_mem hvD), mem_insert_self _ _⟩
      · exact ⟨d, mem_union_left _ (mem_insert_of_mem hdD), mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
    · rcases hD1dom v hv1 with hvD | ⟨d, hdD, hdv⟩
      · exact ⟨v, mem_union_right _ hvD, mem_insert_self _ _⟩
      · exact ⟨d, mem_union_right _ hdD, mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩

lemma k1_cds_single_cut_s7 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z u z0 : V) {Δ : ℕ} (hΔ5 : 5 ≤ Δ) (hΔ6 : Δ ≤ 6)
    (hn : Fintype.card V = 14 + Δ)
    (hrest : ∀ v : V, v ≠ z → 7 ≤ G.degree v)
    (C0 C1 : Finset V) (hz0 : z ∉ C0) (hz1 : z ∉ C1) (_hu0 : u ∉ C0) (_hu1 : u ∉ C1) (huz : u ≠ z)
    (hpart : ∀ v : V, v ≠ z → v ≠ u → v ∈ C0 ∨ v ∈ C1)
    (hcard_sum : C0.card + C1.card = 12 + Δ)
    (hC0_le : C0.card ≤ 10)
    (hno01 : ∀ a ∈ C0, ∀ b ∈ C1, ¬ G.Adj a b)
    (hz0C : z0 ∈ C0) (hadj_zz0 : G.Adj z z0) (hadj_uz0 : G.Adj u z0)
    (hZ0_eq : ∀ w ∈ C0, G.Adj z w → w = z0)
    (hU0_eq : ∀ w ∈ C0, G.Adj u w → w = z0)
    (hZ1_empty : ∀ w ∈ C1, ¬ G.Adj z w)
    (hnzu : ¬ G.Adj z u) :
    (14 : ℝ) ≤ Ls G := by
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
  have hN0_card : 5 ≤ N0.card := by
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
  have hU1_card : 6 ≤ U1.card := by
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
  have hC0_ge : 8 ≤ C0.card := by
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
  have hC1_ge : 7 ≤ C1.card := by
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
  set a1 := C0.card - 7; set a2 := C1.card - 7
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
  set m1 := (a1 + 1) * (a1 - 1) / 5
  have hineq0 : B0.card * (a1 - 1) < (m1 + 1) * N0.card := by
    have h1 : B0.card * (a1 - 1) ≤ (a1 + 1) * (a1 - 1) := Nat.mul_le_mul_right _ hB0_card
    have h2 : (a1 + 1) * (a1 - 1) < (m1 + 1) * 5 := by
      have hdm := Nat.div_add_mod ((a1 + 1) * (a1 - 1)) 5
      have hml := Nat.mod_lt ((a1 + 1) * (a1 - 1)) (by omega : 0 < 5)
      dsimp only [m1]; omega
    have h3 : (m1 + 1) * 5 ≤ (m1 + 1) * N0.card := Nat.mul_le_mul_left _ hN0_card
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
  set m2 := (a2 + 1) * (a2 - 1) / 6
  have hineq1 : B1.card * (a2 - 1) < (m2 + 1) * U1.card := by
    have h1 : B1.card * (a2 - 1) ≤ (a2 + 1) * (a2 - 1) := Nat.mul_le_mul_right _ hB1_card
    have h2 : (a2 + 1) * (a2 - 1) < (m2 + 1) * 6 := by
      have hdm := Nat.div_add_mod ((a2 + 1) * (a2 - 1)) 6
      have hml := Nat.mod_lt ((a2 + 1) * (a2 - 1)) (by omega : 0 < 6)
      dsimp only [m2]; omega
    have h3 : (m2 + 1) * 6 ≤ (m2 + 1) * U1.card := Nat.mul_le_mul_left _ hU1_card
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
    have hI6 := ineq_I6_s7 hΔ5 hΔ6 ha_sum (by omega)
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
  exact le_trans (by exact_mod_cast (show 14 ≤ Fintype.card V - D.card by omega)) hls

lemma k1_u_side_cover_s7 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z u : V) {a m : ℕ} (ha_hi : a ≤ 3)
    (hrest : ∀ v : V, v ≠ z → 7 ≤ G.degree v)
    (C : Finset V) (hzC : z ∉ C)
    (hC_card : C.card = 7 + a)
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
  have hNx0_card : 6 ≤ (G.neighborFinset x0 ∩ C).card := by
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
    have hNw_card : 7 ≤ (G.neighborFinset w ∩ C).card := by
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

lemma k1_u_side_cover_one_s7 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z u : V) {a : ℕ} (ha_hi : a ≤ 3)
    (hrest : ∀ v : V, v ≠ z → 7 ≤ G.degree v)
    (C : Finset V) (hzC : z ∉ C) (hC_card : C.card = 7 + a)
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
    have hNv0 : 6 ≤ (G.neighborFinset v0 ∩ C).card := by
      have h3 : G.neighborFinset v0 ⊆ insert u (G.neighborFinset v0 ∩ C) := fun y hy => by
        rcases mem_insert.mp (hC_nbr v0 hv0C hy) with hv4 | hyC
        · rw [hv4]; exact mem_insert_self u _
        · exact mem_insert_of_mem (mem_inter.mpr ⟨hy, (mem_erase.mp hyC).2⟩)
      have h4 := card_le_card h3; have h5 := card_insert_le u (G.neighborFinset v0 ∩ C)
      have hdeg := hrest v0 (fun h => hzC (h ▸ hv0C)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
    omega
  obtain ⟨E, hEc, hEconn, hEdom⟩ := k1_u_side_cover_s7 G z u ha_hi hrest C hzC hC_card hC_nbr
    {v0} ⟨v0, mem_singleton_self v0⟩ (singleton_subset_iff.mpr hv0U) hM_le
  rw [card_singleton] at hEc; exact ⟨E, hEc, hEconn, hEdom⟩

lemma k1_cds_u_cut_s7 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z u : V) {Δ : ℕ} (hΔ5 : 5 ≤ Δ) (hΔ6 : Δ ≤ 6)
    (hn : Fintype.card V = 14 + Δ)
    (hrest : ∀ v : V, v ≠ z → 7 ≤ G.degree v)
    (C0 C1 : Finset V) (hz0 : z ∉ C0) (hz1 : z ∉ C1) (huz : u ≠ z)
    (hpart : ∀ v : V, v ≠ z → v ≠ u → v ∈ C0 ∨ v ∈ C1)
    (hcard_sum : C0.card + C1.card = 12 + Δ)
    (hC0_le : C0.card ≤ 10) (hC1_le : C1.card ≤ 10)
    (hno01 : ∀ a ∈ C0, ∀ b ∈ C1, ¬ G.Adj a b)
    (hU0_ne : (G.neighborFinset u ∩ C0).Nonempty)
    (hU1_ne : (G.neighborFinset u ∩ C1).Nonempty)
    (hZ0_empty : ∀ w ∈ C0, ¬ G.Adj z w)
    (hZ1_empty : ∀ w ∈ C1, ¬ G.Adj z w)
    (hadj_zu : G.Adj z u) :
    (14 : ℝ) ≤ Ls G := by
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
  have hC0_ge : 7 ≤ C0.card := by
    obtain ⟨w, hw⟩ := hU0_ne; have hwC : w ∈ C0 := (mem_inter.mp hw).2
    have h1 := card_le_card (hC0_nbr w hwC); have h2 := card_insert_le u (C0.erase w); rw [card_erase_of_mem hwC] at h2
    have hdeg := hrest w (fun h => hz0 (h ▸ hwC)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  have hC1_ge : 7 ≤ C1.card := by
    obtain ⟨w, hw⟩ := hU1_ne; have hwC : w ∈ C1 := (mem_inter.mp hw).2
    have h1 := card_le_card (hC1_nbr w hwC); have h2 := card_insert_le u (C1.erase w); rw [card_erase_of_mem hwC] at h2
    have hdeg := hrest w (fun h => hz1 (h ▸ hwC)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  have hd_sum : 6 ≤ (G.neighborFinset u ∩ C0).card + (G.neighborFinset u ∩ C1).card := by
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
  have hcheap : ∀ (C : Finset V) (a : ℕ), z ∉ C → C.card = 7 + a →
      (∀ w ∈ C, G.neighborFinset w ⊆ insert u (C.erase w)) → (G.neighborFinset u ∩ C).Nonempty →
      (a = 0 ∨ a = 1 ∨ (a = 2 ∧ 2 ≤ (G.neighborFinset u ∩ C).card)) →
      ∃ E : Finset V, E.card ≤ a ∧ IsConnectedSet G (insert u E) ∧
        ∀ v ∈ C, ∃ d ∈ insert u E, v = d ∨ G.Adj v d := by
    intro C a hzC hCcard hCnbr hUne hcond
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
    rcases hcond with rfl | rfl | ⟨rfl, hd2⟩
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
      obtain ⟨E, hEc, hEconn, hEdom⟩ := k1_u_side_cover_s7 G z u (by omega) hrest C hzC hCcard hCnbr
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
      obtain ⟨E, hEc, hEconn, hEdom⟩ := k1_u_side_cover_s7 G z u (by omega) hrest C hzC hCcard hCnbr
        {v1, v2} ⟨v1, mem_insert_self v1 {v2}⟩ (insert_subset hv1U (singleton_subset_iff.mpr hv2U)) hM0
      rw [card_pair hne] at hEc; exact ⟨E, by omega, hEconn, hEdom⟩
  set a0 := C0.card - 7; set a1 := C1.card - 7
  have ha_sum : a0 + a1 = Δ - 2 := by omega
  have hboth : ∃ E0 E1 : Finset V, E0.card + E1.card ≤ Δ - 1 ∧
      IsConnectedSet G (insert u E0) ∧ IsConnectedSet G (insert u E1) ∧
      (∀ v ∈ C0, ∃ d ∈ insert u E0, v = d ∨ G.Adj v d) ∧
      (∀ v ∈ C1, ∃ d ∈ insert u E1, v = d ∨ G.Adj v d) := by
    by_cases ha0_le1 : a0 ≤ 1
    · obtain ⟨E0, hE0c, hE0conn, hE0dom⟩ := hcheap C0 a0 hz0 (by omega) hC0_nbr hU0_ne (by omega)
      obtain ⟨E1, hE1c, hE1conn, hE1dom⟩ := k1_u_side_cover_one_s7 G z u (a := a1) (by omega) hrest C1 hz1 (by omega) hC1_nbr hU1_ne
      exact ⟨E0, E1, by omega, hE0conn, hE1conn, hE0dom, hE1dom⟩
    · by_cases ha1_le1 : a1 ≤ 1
      · obtain ⟨E1, hE1c, hE1conn, hE1dom⟩ := hcheap C1 a1 hz1 (by omega) hC1_nbr hU1_ne (by omega)
        obtain ⟨E0, hE0c, hE0conn, hE0dom⟩ := k1_u_side_cover_one_s7 G z u (a := a0) (by omega) hrest C0 hz0 (by omega) hC0_nbr hU0_ne
        exact ⟨E0, E1, by omega, hE0conn, hE1conn, hE0dom, hE1dom⟩
      · -- a0 = 2 and a1 = 2 (Δ = 6), and d0 + d1 ≥ 6 so 2 ≤ d0 ∨ 2 ≤ d1
        by_cases hd0_2 : 2 ≤ (G.neighborFinset u ∩ C0).card
        · obtain ⟨E0, hE0c, hE0conn, hE0dom⟩ := hcheap C0 a0 hz0 (by omega) hC0_nbr hU0_ne (Or.inr (Or.inr ⟨by omega, hd0_2⟩))
          obtain ⟨E1, hE1c, hE1conn, hE1dom⟩ := k1_u_side_cover_one_s7 G z u (a := a1) (by omega) hrest C1 hz1 (by omega) hC1_nbr hU1_ne
          exact ⟨E0, E1, by omega, hE0conn, hE1conn, hE0dom, hE1dom⟩
        · obtain ⟨E1, hE1c, hE1conn, hE1dom⟩ := hcheap C1 a1 hz1 (by omega) hC1_nbr hU1_ne (Or.inr (Or.inr ⟨by omega, by omega⟩))
          obtain ⟨E0, hE0c, hE0conn, hE0dom⟩ := k1_u_side_cover_one_s7 G z u (a := a0) (by omega) hrest C0 hz0 (by omega) hC0_nbr hU0_ne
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
  exact le_trans (by exact_mod_cast (show 14 ≤ Fintype.card V - D.card by omega)) hls

/-- **End-to-end `k = 1` closure for `s = 7`, `Δ ∈ {5, 6}`** (0 sorry). -/
theorem delZ_k1_close_s7 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {Δ : ℕ} (hΔ5 : 5 ≤ Δ) (hΔ6 : Δ ≤ 6)
    (hn : Fintype.card V = 14 + Δ)
    (hrest : ∀ v : V, v ≠ z → 7 ≤ G.degree v)
    (hLs : Ls G < 14)
    (S : Finset V) (hzS : z ∉ S) (hScard : S.card = 1)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 2)
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    IsTraceable G := by
  classical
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
  have hC0_min : ∀ v ∈ C0, 5 ≤ (G.neighborFinset v ∩ C0).card := by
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
  have hC1_min : ∀ v ∈ C1, 5 ≤ (G.neighborFinset v ∩ C1).card := by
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
  have hC0_ge : 6 ≤ C0.card := by
    obtain ⟨w, hw⟩ := hf 0
    have hwC0 : w.1 ∈ C0 := mem_filter.mpr ⟨mem_univ w.1, w.2, hw⟩
    have hsub : G.neighborFinset w.1 ∩ C0 ⊆ C0.erase w.1 := fun y hy =>
      mem_erase.mpr ⟨((G.mem_neighborFinset w.1 y).mp (mem_inter.mp hy).1).ne.symm, (mem_inter.mp hy).2⟩
    have h1 := card_le_card hsub; rw [card_erase_of_mem hwC0] at h1
    have := hC0_min w.1 hwC0; omega
  have hC1_ge : 6 ≤ C1.card := by
    obtain ⟨w, hw⟩ := hf 1
    have hwC1 : w.1 ∈ C1 := mem_filter.mpr ⟨mem_univ w.1, w.2, hw⟩
    have hsub : G.neighborFinset w.1 ∩ C1 ⊆ C1.erase w.1 := fun y hy =>
      mem_erase.mpr ⟨((G.mem_neighborFinset w.1 y).mp (mem_inter.mp hy).1).ne.symm, (mem_inter.mp hy).2⟩
    have h1 := card_le_card hsub; rw [card_erase_of_mem hwC1] at h1
    have := hC1_min w.1 hwC1; omega
  -- Case 1: Strict extreme regime (11 ≤ C0.card ∨ 11 ≤ C1.card)
  by_cases hextr : 11 ≤ C0.card ∨ 11 ≤ C1.card
  · exfalso
    have hC0ne : C0.Nonempty := card_pos.mp (by omega)
    have hC1ne : C1.Nonempty := card_pos.mp (by omega)
    rcases hextr with hC0big | hC1big
    · have hls := delZ_k1_extreme_s7 G hConn z u huz hΔ5 hΔ6 hn hrest
        C0 C1 hC0ne hC1ne hC0big hz0 hz1 hu0 hu1 hdisj hpart hno01
      linarith
    · have hls := delZ_k1_extreme_s7 G hConn z u huz hΔ5 hΔ6 hn hrest
        C1 C0 hC1ne hC0ne hC1big hz1 hz0 hu1 hu0 hdisj.symm
        (fun v => by rcases hpart v with h | h | h | h <;> tauto)
        (fun a ha b hb h => hno01 b hb a ha h.symm)
      linarith
  have hC0_le10 : C0.card ≤ 10 := by omega
  have hC1_le10 : C1.card ≤ 10 := by omega
  -- Helper: if v ∈ Ca has deg_Ca(v) = 5, then v is adjacent to both u and z.
  have hdeg5_adj_uz : ∀ (Ca Cb : Finset V), z ∉ Ca → u ∉ Ca →
      (∀ w : V, w = z ∨ w = u ∨ w ∈ Ca ∨ w ∈ Cb) → (∀ a ∈ Ca, ∀ b ∈ Cb, ¬ G.Adj a b) →
      ∀ v ∈ Ca, (G.neighborFinset v ∩ Ca).card = 5 → G.Adj u v ∧ G.Adj z v := by
    intro Ca Cb hza hua hpt hnoab v hv hdeg5
    have hdeg := hrest v (fun h => hza (h ▸ hv)); rw [← G.card_neighborFinset_eq_degree] at hdeg
    constructor
    · by_contra hnu
      have hsub : G.neighborFinset v ⊆ insert z (G.neighborFinset v ∩ Ca) := fun y hy => by
        have hadj := (G.mem_neighborFinset v y).mp hy
        rcases hpt y with rfl | rfl | hy0 | hy1
        · exact mem_insert_self _ _
        · exact absurd hadj.symm hnu
        · exact mem_insert_of_mem (mem_inter.mpr ⟨hy, hy0⟩)
        · exact absurd hadj (hnoab v hv y hy1)
      have := (card_le_card hsub).trans (card_insert_le _ _); omega
    · by_contra hnz
      have hsub : G.neighborFinset v ⊆ insert u (G.neighborFinset v ∩ Ca) := fun y hy => by
        have hadj := (G.mem_neighborFinset v y).mp hy
        rcases hpt y with rfl | rfl | hy0 | hy1
        · exact absurd hadj.symm hnz
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_inter.mpr ⟨hy, hy0⟩)
        · exact absurd hadj (hnoab v hv y hy1)
      have := (card_le_card hsub).trans (card_insert_le _ _); omega
  -- Case 2: Check Ore condition on C0 and C1
  by_cases hore0 : ∀ x ∈ C0, ∀ y ∈ C0, x ≠ y → ¬ G.Adj x y →
      C0.card + 1 ≤ (G.neighborFinset x ∩ C0).card + (G.neighborFinset y ∩ C0).card
  swap
  · exfalso
    push Not at hore0
    obtain ⟨x, hx0, y, hy0, _, _, hlt⟩ := hore0
    have hx_min := hC0_min x hx0; have hy_min := hC0_min y hy0
    have hC0_10 : C0.card = 10 := by omega
    have hdeg5 : (G.neighborFinset x ∩ C0).card = 5 := by omega
    obtain ⟨hxu, hxz⟩ := hdeg5_adj_uz C0 C1 hz0 hu0 hpart hno01 x hx0 hdeg5
    have hls := delZ_k1_non_ore_s7 G hConn z u huz hΔ5 hΔ6 hn hrest C0 C1 hC0_10 (by omega)
      hz0 hz1 hu0 hu1 hpart hno01 hC0_min hC1_min x hx0 hxu hxz
    linarith
  by_cases hore1 : ∀ x ∈ C1, ∀ y ∈ C1, x ≠ y → ¬ G.Adj x y →
      C1.card + 1 ≤ (G.neighborFinset x ∩ C1).card + (G.neighborFinset y ∩ C1).card
  swap
  · exfalso
    push Not at hore1
    obtain ⟨x, hx1, y, hy1, _, _, hlt⟩ := hore1
    have hx_min := hC1_min x hx1; have hy_min := hC1_min y hy1
    have hC1_10 : C1.card = 10 := by omega
    have hdeg5 : (G.neighborFinset x ∩ C1).card = 5 := by omega
    have hpart' : ∀ v : V, v = z ∨ v = u ∨ v ∈ C1 ∨ v ∈ C0 := fun v => by
      rcases hpart v with h | h | h | h <;> tauto
    have hno10 : ∀ a ∈ C1, ∀ b ∈ C0, ¬ G.Adj a b := fun a ha b hb h => hno01 b hb a ha h.symm
    obtain ⟨hxu, hxz⟩ := hdeg5_adj_uz C1 C0 hz1 hu1 hpart' hno10 x hx1 hdeg5
    have hls := delZ_k1_non_ore_s7 G hConn z u huz hΔ5 hΔ6 hn hrest C1 C0 hC1_10 (by omega)
      hz1 hz0 hu1 hu0 hpart' hno10 hC1_min hC0_min x hx1 hxu hxz
    linarith
  -- Case 3: Both C0 and C1 satisfy Ore's condition!
  have hHC0 : ∀ a ∈ C0, ∀ b ∈ C0, a ≠ b →
      ∃ P : PathVec G (C0.card - 1), P.f 0 = a ∧ P.f (Fin.last _) = b ∧ ∀ i, P.f i ∈ C0 :=
    fun a ha b hb hab => hamPath_in_finset_of_ore G C0 (by omega) hore0 ha hb hab
  have hHC1 : ∀ a ∈ C1, ∀ b ∈ C1, a ≠ b →
      ∃ P : PathVec G (C1.card - 1), P.f 0 = a ∧ P.f (Fin.last _) = b ∧ ∀ i, P.f i ∈ C1 :=
    fun a ha b hb hab => hamPath_in_finset_of_ore G C1 (by omega) hore1 ha hb hab
  let U0 := G.neighborFinset u ∩ C0
  let U1 := G.neighborFinset u ∩ C1
  have hU0card : U0.card = (G.neighborFinset u ∩ C0).card := rfl
  have hU1card : U1.card = (G.neighborFinset u ∩ C1).card := rfl
  have hu_sum : 6 ≤ U0.card + U1.card := by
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
              have hls := k1_cds_single_cut_s7 G z u z0 hΔ5 hΔ6 hn hrest C0 C1 hz0 hz1 hu0 hu1 huz
                hpart01 (by omega) hC0_le10 hno01 hz0C hadj_zz0 hadj_uz0 hZ0_eq hU0_eq hZ1_empty hzu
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
                have hls := k1_cds_single_cut_s7 G z u z1 hΔ5 hΔ6 hn hrest C1 C0 hz1 hz0 hu1 hu0 huz
                  hpart10 (by omega) hC1_le10 (fun a ha b hb h => hno01 b hb a ha h.symm) hz1C hadj_zz1 hadj_uz1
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
              have hls := k1_cds_u_cut_s7 G z u hΔ5 hΔ6 hn hrest C0 C1 hz0 hz1 huz
                hpart01 (by omega) hC0_le10 hC1_le10 hno01 hU0_ne hU1_ne hzC0 hzC1 hadj_zu
              linarith

end WOWII190
