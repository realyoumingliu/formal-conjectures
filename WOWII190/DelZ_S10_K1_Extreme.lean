import WOWII190.DelZ_S11_K1_Extreme

/-!
# `DelZ_S10_K1_Extreme.lean` — Extreme `k = 1, Δ ∈ {7, 8, 9}, s = 10` (`|C1| ≤ 11`) CDS closure (0 sorry)
Closes `(s = 10, Δ ∈ {7, 8, 9}, n = 20 + Δ, |S| = 1)` whenever `C1.card ≤ 11` (`|C1| ∈ {9, 10, 11}`):
- `conn_dom_of_deg8`: any `C` with `∀ v ∈ C, 8 ≤ |N(v) ∩ C|` and root `w0 ∈ C`:
  * `|C| ≤ 11 ⇒ |D| ≤ 2`
  * `|C| ≤ 15 ⇒ |D| ≤ 4`
  * `|C| ≤ 16 ⇒ |D| ≤ 5`
  * `|C| ≤ 17 ⇒ |D| ≤ 6`
  * `|C| ≤ 18` + `∀ b ∈ M0, 1 ≤ |N(b) ∩ N0|` ⇒ `|D| ≤ 7` (and if `∃ b ∈ M0, N(b) ∩ N0 = ∅`, then `|M0| = 9`
    is a `K_9` dominated by `b` alone, giving a 5-vertex CDS via `{w0, u, w1, z, b}`!).
- `conn_dom_of_deg9_14`: when `∀ v ∈ C, 9 ≤ |N(v) ∩ C|` and `|C| ≤ 14`, `∃ D` with `|D| ≤ 3`
  (used for the cross-bridge `Δ = 7, |C1| = 11, |C0| = 14` case where one of `{u, z}` has no edges to `C0`).
-/

namespace WOWII190
open SimpleGraph Finset Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma conn_dom_of_deg9_14 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (w0 : V) (hw0 : w0 ∈ C) (hC14 : C.card ≤ 14)
    (hdegC : ∀ v ∈ C, 9 ≤ (G.neighborFinset v ∩ C).card) :
    ∃ D ⊆ C, w0 ∈ D ∧ D.card ≤ 3 ∧ IsConnectedSet G D ∧
      ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
  let N0 := G.neighborFinset w0 ∩ C
  let M0 := (C.erase w0) \ N0
  have hN0_sub : N0 ⊆ C.erase w0 := fun x hx =>
    mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset w0 x).mp (mem_inter.mp hx).1)).symm, (mem_inter.mp hx).2⟩
  have hN0_ge9 : 9 ≤ N0.card := hdegC w0 hw0
  have hM0_card : M0.card + N0.card = C.card - 1 := by
    have h1 : M0.card = (C.erase w0).card - N0.card := by dsimp only [M0]; rw [card_sdiff, inter_eq_left.mpr hN0_sub]
    have h2 : (C.erase w0).card = C.card - 1 := card_erase_of_mem hw0
    have h3 : N0.card ≤ (C.erase w0).card := card_le_card hN0_sub
    omega
  have hM0_degN0 : ∀ b ∈ M0, 10 - M0.card ≤ (G.neighborFinset b ∩ N0).card := fun b hb => by
    have hbC : b ∈ C := mem_of_mem_erase (mem_sdiff.mp hb).1
    have hbw0 : ¬ G.Adj b w0 := fun h => (mem_sdiff.mp hb).2 (mem_inter.mpr ⟨(G.mem_neighborFinset w0 b).mpr h.symm, hbC⟩)
    have hsub : G.neighborFinset b ∩ C ⊆ (G.neighborFinset b ∩ N0) ∪ (M0.erase b) := fun x hx => by
      have hxN := (mem_inter.mp hx).1; have hxC := (mem_inter.mp hx).2
      by_cases hxN0 : x ∈ N0
      · exact mem_union_left _ (mem_inter.mpr ⟨hxN, hxN0⟩)
      · exact mem_union_right _ (mem_erase.mpr ⟨((G.mem_neighborFinset b x).mp hxN).ne.symm,
          mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hbw0 (h ▸ (G.mem_neighborFinset b x).mp hxN), hxC⟩, hxN0⟩⟩)
    have h1 := (hdegC b hbC).trans ((card_le_card hsub).trans (card_union_le _ _))
    rw [card_erase_of_mem hb] at h1; have hpos : 1 ≤ M0.card := card_pos.mpr ⟨b, hb⟩; omega
  have hwrap : ∀ K : Finset V, K ⊆ N0 → K.card ≤ 2 → (∀ b ∈ M0, ∃ a ∈ K, G.Adj a b) →
      ∃ D ⊆ C, w0 ∈ D ∧ D.card ≤ 3 ∧ IsConnectedSet G D ∧ ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := fun K hKN hKc hKdom => by
    have hK_adj : ∀ a ∈ K, G.Adj w0 a := fun a ha => (G.mem_neighborFinset w0 a).mp (mem_inter.mp (hKN ha)).1
    refine ⟨insert w0 K, insert_subset hw0 (hKN.trans (hN0_sub.trans (erase_subset _ _))), mem_insert_self _ _,
      by have := card_insert_le w0 K; omega, connected_star_k1 G w0 K hK_adj, fun v hvC => ?_⟩
    by_cases hvw : v = w0
    · exact Or.inl (hvw ▸ mem_insert_self _ _)
    · by_cases hvn : v ∈ N0
      · exact Or.inr ⟨w0, mem_insert_self _ _, (G.mem_neighborFinset w0 v).mp (mem_inter.mp hvn).1⟩
      · obtain ⟨a, haK, hav⟩ := hKdom v (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvw, hvC⟩, hvn⟩)
        exact Or.inr ⟨a, mem_insert_of_mem haK, hav⟩
  have hpick : ∀ S : Finset V, S ⊆ M0 → ∃ K ⊆ N0, K.card ≤ S.card ∧ ∀ b ∈ S, ∃ a ∈ K, G.Adj a b := fun S => by
    induction S using Finset.induction_on with
    | empty => intro _; exact ⟨∅, empty_subset _, le_rfl, fun _ h => absurd h (notMem_empty _)⟩
    | @insert b S hb ih =>
      intro hsub
      obtain ⟨K, hKN, hKc, hKd⟩ := ih (fun x hx => hsub (mem_insert_of_mem hx))
      have hbM : b ∈ M0 := hsub (mem_insert_self _ _)
      obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (G.neighborFinset b ∩ N0).card by have := hM0_degN0 b hbM; omega)
      refine ⟨insert a K, insert_subset (mem_inter.mp ha).2 hKN, by rw [card_insert_of_notMem hb]; have := card_insert_le a K; omega, fun x hx => ?_⟩
      rcases mem_insert.mp hx with hxb | hxS
      · rw [hxb]; exact ⟨a, mem_insert_self _ _, ((G.mem_neighborFinset b a).mp (mem_inter.mp ha).1).symm⟩
      · obtain ⟨a', ha'K, ha'x⟩ := hKd x hxS; exact ⟨a', mem_insert_of_mem ha'K, ha'x⟩
  by_cases hM2 : M0.card ≤ 2
  · obtain ⟨K, hKN, hKc, hKd⟩ := hpick M0 (Subset.refl _); exact hwrap K hKN (by omega) hKd
  · have h1step : ∀ t d : ℕ, 1 ≤ t → (∀ b ∈ M0, d ≤ (G.neighborFinset b ∩ N0).card) → (t - 1) * N0.card < M0.card * d →
        M0.card - t ≤ 1 → ∃ K ⊆ N0, K.card ≤ 2 ∧ ∀ b ∈ M0, ∃ a ∈ K, G.Adj a b := fun t d ht1 hd hlt hrem => by
      obtain ⟨a1, ha1N, ha1hit⟩ := exists_hit_ge G N0 M0 (d := d) (t := t - 1) hd (by rw [mul_comm d]; exact hlt)
      have ha1_eq : (M0.filter (fun b => G.Adj a1 b)).card = (G.neighborFinset a1 ∩ M0).card := by
        congr 1; ext b; simp [mem_filter, mem_inter, G.mem_neighborFinset, and_comm]
      let R := M0.filter (fun b => ¬ G.Adj a1 b)
      have hRc : R.card ≤ 1 := by
        have h1 : R.card + (M0.filter (fun b => G.Adj a1 b)).card = M0.card := by
          dsimp only [R]; rw [add_comm, filter_card_add_filter_neg_card_eq_card]
        omega
      obtain ⟨K, hKN, hKc, hKd⟩ := hpick R (filter_subset _ _)
      refine ⟨insert a1 K, insert_subset ha1N hKN, by have := card_insert_le a1 K; omega, fun b hb => ?_⟩
      by_cases hab : G.Adj a1 b
      · exact ⟨a1, mem_insert_self _ _, hab⟩
      · obtain ⟨a', ha'K, ha'b⟩ := hKd b (mem_filter.mpr ⟨hb, hab⟩); exact ⟨a', mem_insert_of_mem ha'K, ha'b⟩
    by_cases hM3 : M0.card = 3
    · obtain ⟨K, hKN, hKc, hKd⟩ := h1step 3 7 (by omega) (fun b hb => by have := hM0_degN0 b hb; omega) (by omega) (by omega)
      exact hwrap K hKN hKc hKd
    · have hM4 : M0.card = 4 := by omega
      obtain ⟨K, hKN, hKc, hKd⟩ := h1step 3 6 (by omega) (fun b hb => by have := hM0_degN0 b hb; omega) (by omega) (by omega)
      exact hwrap K hKN hKc hKd

/-- Universal connected dominating set of `C` rooted at `w0 ∈ C` when `∀ v ∈ C, 8 ≤ |N(v) ∩ C|`.
    For `|C| ≤ 18`: returns either a `≤ 7`-vertex CDS in `C`, OR a vertex `x ∈ C` that dominates
    ALL of `C \ (insert w0 (N(w0) ∩ C))` (the `K_9 ⊔ K_9` split case!). -/
lemma conn_dom_of_deg8 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (w0 : V) (hw0 : w0 ∈ C)
    (hdegC : ∀ v ∈ C, 8 ≤ (G.neighborFinset v ∩ C).card) :
    (C.card ≤ 11 → ∃ D ⊆ C, w0 ∈ D ∧ D.card ≤ 2 ∧ IsConnectedSet G D ∧
        ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v) ∧
    (C.card ≤ 15 → ∃ D ⊆ C, w0 ∈ D ∧ D.card ≤ 4 ∧ IsConnectedSet G D ∧
        ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v) ∧
    (C.card ≤ 16 → ∃ D ⊆ C, w0 ∈ D ∧ D.card ≤ 5 ∧ IsConnectedSet G D ∧
        ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v) ∧
    (C.card ≤ 17 → ∃ D ⊆ C, w0 ∈ D ∧ D.card ≤ 6 ∧ IsConnectedSet G D ∧
        ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v) ∧
    (C.card ≤ 18 → (∃ D ⊆ C, w0 ∈ D ∧ D.card ≤ 7 ∧ IsConnectedSet G D ∧
        ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v) ∨
        ∃ x ∈ C, ∀ v ∈ C, v = w0 ∨ G.Adj w0 v ∨ v = x ∨ G.Adj x v) := by
  let N0 := G.neighborFinset w0 ∩ C
  let M0 := (C.erase w0) \ N0
  have hN0_sub : N0 ⊆ C.erase w0 := fun x hx =>
    mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset w0 x).mp (mem_inter.mp hx).1)).symm, (mem_inter.mp hx).2⟩
  have hN0_ge8 : 8 ≤ N0.card := hdegC w0 hw0
  have hM0_card : M0.card + N0.card = C.card - 1 := by
    have h1 : M0.card = (C.erase w0).card - N0.card := by dsimp only [M0]; rw [card_sdiff, inter_eq_left.mpr hN0_sub]
    have h2 : (C.erase w0).card = C.card - 1 := card_erase_of_mem hw0
    have h3 : N0.card ≤ (C.erase w0).card := card_le_card hN0_sub
    omega
  have hM0_split : ∀ b ∈ M0, 8 ≤ (G.neighborFinset b ∩ N0).card + (G.neighborFinset b ∩ M0).card := fun b hb => by
    have hbC : b ∈ C := mem_of_mem_erase (mem_sdiff.mp hb).1
    have hbw0 : ¬ G.Adj b w0 := fun h => (mem_sdiff.mp hb).2 (mem_inter.mpr ⟨(G.mem_neighborFinset w0 b).mpr h.symm, hbC⟩)
    have hsub : G.neighborFinset b ∩ C ⊆ (G.neighborFinset b ∩ N0) ∪ (G.neighborFinset b ∩ M0) := fun x hx => by
      have hxN := (mem_inter.mp hx).1; have hxC := (mem_inter.mp hx).2
      by_cases hxN0 : x ∈ N0
      · exact mem_union_left _ (mem_inter.mpr ⟨hxN, hxN0⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hxN, mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hbw0 (h ▸ (G.mem_neighborFinset b x).mp hxN), hxC⟩, hxN0⟩⟩)
    exact (hdegC b hbC).trans ((card_le_card hsub).trans (card_union_le _ _))
  have hM0_degN0 : ∀ b ∈ M0, 9 - M0.card ≤ (G.neighborFinset b ∩ N0).card := fun b hb => by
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
  have hDichot : ∀ (r : ℕ), 1 ≤ r → r ≤ 4 → C.card ≤ 14 + r →
      (∀ b ∈ M0, 1 ≤ (G.neighborFinset b ∩ N0).card) →
      (∃ x ∈ M0, M0.card ≤ (G.neighborFinset x ∩ M0).card + (r + 1)) →
      ∃ D ⊆ C, w0 ∈ D ∧ D.card ≤ r + 3 ∧ IsConnectedSet G D ∧
        ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
    intro r hr1 hr4 hCle hall_pos ⟨x, hxM, hxd⟩
    obtain ⟨v, hv⟩ := card_pos.mp (hall_pos x hxM)
    have hvN : v ∈ N0 := (mem_inter.mp hv).2
    have hvx : G.Adj v x := ((G.mem_neighborFinset x v).mp (mem_inter.mp hv).1).symm
    let U := (M0.erase x).filter (fun b => ¬ G.Adj x b)
    have hUc : U.card ≤ r := by
      have h1 : (M0.erase x).filter (fun b => G.Adj x b) = G.neighborFinset x ∩ M0 := by
        ext b; simp only [mem_filter, mem_erase, mem_inter, G.mem_neighborFinset]
        exact ⟨fun ⟨⟨_, hbM⟩, hxb⟩ => ⟨hxb, hbM⟩, fun ⟨hxb, hbM⟩ => ⟨⟨hxb.ne.symm, hbM⟩, hxb⟩⟩
      have h2 : U.card + ((M0.erase x).filter (fun b => G.Adj x b)).card = (M0.erase x).card := by
        dsimp only [U]; rw [add_comm, filter_card_add_filter_neg_card_eq_card]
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
        dsimp only [R]; rw [add_comm, filter_card_add_filter_neg_card_eq_card]
      omega
    obtain ⟨K, hKN, hKc, hKd⟩ := hpick R (filter_subset _ _) (fun b hb => hall_pos b (mem_filter.mp hb).1)
    obtain ⟨h1, h2, h3, h4⟩ := hwrap_star (insert a1 K) (insert_subset ha1N hKN) fun b hb => by
      by_cases hab : G.Adj a1 b
      · exact ⟨a1, mem_insert_self _ _, hab⟩
      · obtain ⟨a', ha'K, ha'b⟩ := hKd b (mem_filter.mpr ⟨hb, hab⟩); exact ⟨a', mem_insert_of_mem ha'K, ha'b⟩
    refine ⟨insert w0 (insert a1 K), h1, h2, ?_, h3, h4⟩
    have c1 := card_insert_le w0 (insert a1 K); have c2 := card_insert_le a1 K; omega
  have htier : ∀ (r : ℕ), 1 ≤ r → r ≤ 4 → C.card ≤ 14 + r →
      (∀ b ∈ M0, 1 ≤ (G.neighborFinset b ∩ N0).card) →
      ∃ D ⊆ C, w0 ∈ D ∧ D.card ≤ r + 3 ∧ IsConnectedSet G D ∧
        ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := fun r hr1 hr4 hCle hall_pos => by
    by_cases hMle : M0.card ≤ r + 2
    · obtain ⟨K, hKN, hKc, hKd⟩ := hpick M0 (Subset.refl _) hall_pos
      obtain ⟨h1, h2, h3, h4⟩ := hwrap_star K hKN hKd
      exact ⟨insert w0 K, h1, h2, by have := card_insert_le w0 K; omega, h3, h4⟩
    · by_cases hex : ∃ x ∈ M0, M0.card ≤ (G.neighborFinset x ∩ M0).card + (r + 1)
      · exact hDichot r hr1 hr4 hCle hall_pos hex
      · push Not at hex
        have hd_hi : ∀ b ∈ M0, 10 + r - M0.card ≤ (G.neighborFinset b ∩ N0).card := fun b hb => by
          have h1 := hM0_split b hb; have h2 := hex b hb; omega
        have hM_lo : r + 3 ≤ M0.card := by omega
        have hM_hi : M0.card ≤ r + 5 := by omega
        obtain ⟨D, hDC, hwD, hDc, hDconn, hDdom⟩ :=
          h1step (r + 1) (M0.card - (r + 1)) (10 + r - M0.card) (by omega) hall_pos hd_hi (by
            have hN_le : N0.card ≤ 13 + r - M0.card := by omega
            have hlt_aux : (M0.card - r - 2) * (13 + r - M0.card) < M0.card * (10 + r - M0.card) := by
              have hdif : M0.card - r = 3 ∨ M0.card - r = 4 ∨ M0.card - r = 5 := by omega
              rcases hdif with h3 | h4 | h5
              · have hM : M0.card = r + 3 := by omega
                rw [hM]; simp only [show r + 3 - r - 2 = 1 by omega, show 13 + r - (r + 3) = 10 by omega,
                  show 10 + r - (r + 3) = 7 by omega]; omega
              · have hM : M0.card = r + 4 := by omega
                rw [hM]; simp only [show r + 4 - r - 2 = 2 by omega, show 13 + r - (r + 4) = 9 by omega,
                  show 10 + r - (r + 4) = 6 by omega]; omega
              · have hM : M0.card = r + 5 := by omega
                rw [hM]; simp only [show r + 5 - r - 2 = 3 by omega, show 13 + r - (r + 5) = 8 by omega,
                  show 10 + r - (r + 5) = 5 by omega]; omega
            calc (M0.card - (r + 1) - 1) * N0.card = (M0.card - r - 2) * N0.card := by
                    rw [show M0.card - (r + 1) - 1 = M0.card - r - 2 by omega]
              _ ≤ (M0.card - r - 2) * (13 + r - M0.card) := Nat.mul_le_mul_left _ hN_le
              _ < M0.card * (10 + r - M0.card) := hlt_aux) (by omega)
        exact ⟨D, hDC, hwD, by omega, hDconn, hDdom⟩
  refine ⟨fun hC11 => ?_, fun hC15 => htier 1 le_rfl (by omega) hC15 (fun b hb => by have := hM0_degN0 b hb; omega),
    fun hC16 => htier 2 (by omega) (by omega) hC16 (fun b hb => by have := hM0_degN0 b hb; omega),
    fun hC17 => htier 3 (by omega) (by omega) hC17 (fun b hb => by have := hM0_degN0 b hb; omega), fun hC18 => ?_⟩
  · by_cases hM1 : M0.card ≤ 1
    · obtain ⟨K, hKN, hKc, hKd⟩ := hpick M0 (Subset.refl _) (fun b hb => by have := hM0_degN0 b hb; omega)
      obtain ⟨h1, h2, h3, h4⟩ := hwrap_star K hKN hKd
      exact ⟨insert w0 K, h1, h2, by have := card_insert_le w0 K; omega, h3, h4⟩
    · have hM2 : M0.card = 2 := by omega
      have hN8 : N0.card = 8 := by omega
      obtain ⟨D, hDC, hwD, hDc, hDconn, hDdom⟩ :=
        h1step 0 2 7 (by omega) (fun b hb => by have := hM0_degN0 b hb; omega) (fun b hb => by have := hM0_degN0 b hb; omega) (by omega) (by omega)
      exact ⟨D, hDC, hwD, by omega, hDconn, hDdom⟩
  · by_cases hall : ∀ b ∈ M0, 1 ≤ (G.neighborFinset b ∩ N0).card
    · exact Or.inl (htier 4 (by omega) le_rfl hC18 hall)
    · push Not at hall
      obtain ⟨x, hxM, hx0⟩ := hall
      have hx_sub : G.neighborFinset x ∩ M0 ⊆ M0.erase x := fun y hy =>
        mem_erase.mpr ⟨((G.mem_neighborFinset x y).mp (mem_inter.mp hy).1).ne.symm, (mem_inter.mp hy).2⟩
      have hx_degM : 8 ≤ (G.neighborFinset x ∩ M0).card := by have := hM0_split x hxM; omega
      have hM9 : M0.card = 9 := by have := card_le_card hx_sub; rw [card_erase_of_mem hxM] at this; omega
      have hx_eq : G.neighborFinset x ∩ M0 = M0.erase x := eq_of_subset_of_card_le hx_sub (by rw [card_erase_of_mem hxM]; omega)
      refine Or.inr ⟨x, mem_of_mem_erase (mem_sdiff.mp hxM).1, fun v hvC => ?_⟩
      by_cases hvw : v = w0; exact Or.inl hvw
      by_cases hvn : v ∈ N0; exact Or.inr (Or.inl ((G.mem_neighborFinset w0 v).mp (mem_inter.mp hvn).1))
      by_cases hvx : v = x; exact Or.inr (Or.inr (Or.inl hvx))
      have hvM : v ∈ M0.erase x := mem_erase.mpr ⟨hvx, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvw, hvC⟩, hvn⟩⟩
      rw [← hx_eq] at hvM
      exact Or.inr (Or.inr (Or.inr ((G.mem_neighborFinset x v).mp (mem_inter.mp hvM).1)))

lemma conn_dom_of_deg8_root9_14 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (w0 : V) (hw0 : w0 ∈ C) (hC14 : C.card ≤ 14)
    (hdegw0 : 9 ≤ (G.neighborFinset w0 ∩ C).card)
    (hdegC : ∀ v ∈ C, 8 ≤ (G.neighborFinset v ∩ C).card) :
    ∃ D ⊆ C, w0 ∈ D ∧ D.card ≤ 3 ∧ IsConnectedSet G D ∧
      ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
  let N0 := G.neighborFinset w0 ∩ C
  let M0 := (C.erase w0) \ N0
  have hN0_sub : N0 ⊆ C.erase w0 := fun x hx =>
    mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset w0 x).mp (mem_inter.mp hx).1)).symm, (mem_inter.mp hx).2⟩
  have hN0_ge9 : 9 ≤ N0.card := hdegw0
  have hM0_card : M0.card + N0.card = C.card - 1 := by
    have h1 : M0.card = (C.erase w0).card - N0.card := by dsimp only [M0]; rw [card_sdiff, inter_eq_left.mpr hN0_sub]
    have h2 : (C.erase w0).card = C.card - 1 := card_erase_of_mem hw0
    have h3 : N0.card ≤ (C.erase w0).card := card_le_card hN0_sub
    omega
  have hM0_degN0 : ∀ b ∈ M0, 9 - M0.card ≤ (G.neighborFinset b ∩ N0).card := fun b hb => by
    have hbC : b ∈ C := mem_of_mem_erase (mem_sdiff.mp hb).1
    have hbw0 : ¬ G.Adj b w0 := fun h => (mem_sdiff.mp hb).2 (mem_inter.mpr ⟨(G.mem_neighborFinset w0 b).mpr h.symm, hbC⟩)
    have hsub : G.neighborFinset b ∩ C ⊆ (G.neighborFinset b ∩ N0) ∪ (M0.erase b) := fun x hx => by
      have hxN := (mem_inter.mp hx).1; have hxC := (mem_inter.mp hx).2
      by_cases hxN0 : x ∈ N0
      · exact mem_union_left _ (mem_inter.mpr ⟨hxN, hxN0⟩)
      · exact mem_union_right _ (mem_erase.mpr ⟨((G.mem_neighborFinset b x).mp hxN).ne.symm,
          mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hbw0 (h ▸ (G.mem_neighborFinset b x).mp hxN), hxC⟩, hxN0⟩⟩)
    have h1 := (hdegC b hbC).trans ((card_le_card hsub).trans (card_union_le _ _))
    rw [card_erase_of_mem hb] at h1; have hpos : 1 ≤ M0.card := card_pos.mpr ⟨b, hb⟩; omega
  have hwrap : ∀ K : Finset V, K ⊆ N0 → K.card ≤ 2 → (∀ b ∈ M0, ∃ a ∈ K, G.Adj a b) →
      ∃ D ⊆ C, w0 ∈ D ∧ D.card ≤ 3 ∧ IsConnectedSet G D ∧ ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := fun K hKN hKc hKdom => by
    have hK_adj : ∀ a ∈ K, G.Adj w0 a := fun a ha => (G.mem_neighborFinset w0 a).mp (mem_inter.mp (hKN ha)).1
    refine ⟨insert w0 K, insert_subset hw0 (hKN.trans (hN0_sub.trans (erase_subset _ _))), mem_insert_self _ _,
      by have := card_insert_le w0 K; omega, connected_star_k1 G w0 K hK_adj, fun v hvC => ?_⟩
    by_cases hvw : v = w0
    · exact Or.inl (hvw ▸ mem_insert_self _ _)
    · by_cases hvn : v ∈ N0
      · exact Or.inr ⟨w0, mem_insert_self _ _, (G.mem_neighborFinset w0 v).mp (mem_inter.mp hvn).1⟩
      · obtain ⟨a, haK, hav⟩ := hKdom v (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvw, hvC⟩, hvn⟩)
        exact Or.inr ⟨a, mem_insert_of_mem haK, hav⟩
  have hpick : ∀ S : Finset V, S ⊆ M0 → ∃ K ⊆ N0, K.card ≤ S.card ∧ ∀ b ∈ S, ∃ a ∈ K, G.Adj a b := fun S => by
    induction S using Finset.induction_on with
    | empty => intro _; exact ⟨∅, empty_subset _, le_rfl, fun _ h => absurd h (notMem_empty _)⟩
    | @insert b S hb ih =>
      intro hsub
      obtain ⟨K, hKN, hKc, hKd⟩ := ih (fun x hx => hsub (mem_insert_of_mem hx))
      have hbM : b ∈ M0 := hsub (mem_insert_self _ _)
      obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (G.neighborFinset b ∩ N0).card by have := hM0_degN0 b hbM; omega)
      refine ⟨insert a K, insert_subset (mem_inter.mp ha).2 hKN, by rw [card_insert_of_notMem hb]; have := card_insert_le a K; omega, fun x hx => ?_⟩
      rcases mem_insert.mp hx with hxb | hxS
      · rw [hxb]; exact ⟨a, mem_insert_self _ _, ((G.mem_neighborFinset b a).mp (mem_inter.mp ha).1).symm⟩
      · obtain ⟨a', ha'K, ha'x⟩ := hKd x hxS; exact ⟨a', mem_insert_of_mem ha'K, ha'x⟩
  by_cases hM2 : M0.card ≤ 2
  · obtain ⟨K, hKN, hKc, hKd⟩ := hpick M0 (Subset.refl _); exact hwrap K hKN (by omega) hKd
  · have h1step : ∀ t d : ℕ, 1 ≤ t → (∀ b ∈ M0, d ≤ (G.neighborFinset b ∩ N0).card) → (t - 1) * N0.card < M0.card * d →
        M0.card - t ≤ 1 → ∃ K ⊆ N0, K.card ≤ 2 ∧ ∀ b ∈ M0, ∃ a ∈ K, G.Adj a b := fun t d ht1 hd hlt hrem => by
      obtain ⟨a1, ha1N, ha1hit⟩ := exists_hit_ge G N0 M0 (d := d) (t := t - 1) hd (by rw [mul_comm d]; exact hlt)
      have ha1_eq : (M0.filter (fun b => G.Adj a1 b)).card = (G.neighborFinset a1 ∩ M0).card := by
        congr 1; ext b; simp [mem_filter, mem_inter, G.mem_neighborFinset, and_comm]
      let R := M0.filter (fun b => ¬ G.Adj a1 b)
      have hRc : R.card ≤ 1 := by
        have h1 : R.card + (M0.filter (fun b => G.Adj a1 b)).card = M0.card := by
          dsimp only [R]; rw [add_comm, filter_card_add_filter_neg_card_eq_card]
        omega
      obtain ⟨K, hKN, hKc, hKd⟩ := hpick R (filter_subset _ _)
      refine ⟨insert a1 K, insert_subset ha1N hKN, by have := card_insert_le a1 K; omega, fun b hb => ?_⟩
      by_cases hab : G.Adj a1 b
      · exact ⟨a1, mem_insert_self _ _, hab⟩
      · obtain ⟨a', ha'K, ha'b⟩ := hKd b (mem_filter.mpr ⟨hb, hab⟩); exact ⟨a', mem_insert_of_mem ha'K, ha'b⟩
    by_cases hM3 : M0.card = 3
    · obtain ⟨K, hKN, hKc, hKd⟩ := h1step 2 6 (by omega) (fun b hb => by have := hM0_degN0 b hb; omega) (by omega) (by omega)
      exact hwrap K hKN hKc hKd
    · have hM4 : M0.card = 4 := by omega
      obtain ⟨K, hKN, hKc, hKd⟩ := h1step 3 5 (by omega) (fun b hb => by have := hM0_degN0 b hb; omega) (by omega) (by omega)
      exact hwrap K hKN hKc hKd

/-- **Extreme `k = 1, Δ ∈ {7, 8, 9}, s = 10` (`|C1| ≤ 11`) closure**:
    proves `(20 : ℝ) ≤ Ls G` via a connected dominating set of size `≤ Δ`. -/
theorem delZ_k1_extreme_s10 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z u : V) (huz : u ≠ z) {Δ : ℕ}
    (hΔ : Δ = 7 ∨ Δ = 8 ∨ Δ = 9) (hn : Fintype.card V = 20 + Δ)
    (hrest : ∀ v : V, v ≠ z → 10 ≤ G.degree v)
    (C0 C1 : Finset V) (hC0ne : C0.Nonempty) (hC1ne : C1.Nonempty)
    (hC1_le11 : C1.card ≤ 11)
    (hz0 : z ∉ C0) (hz1 : z ∉ C1) (hu0 : u ∉ C0) (hu1 : u ∉ C1)
    (hdisj : Disjoint C0 C1)
    (hpart : ∀ v : V, v = z ∨ v = u ∨ v ∈ C0 ∨ v ∈ C1)
    (hno01 : ∀ x ∈ C0, ∀ y ∈ C1, ¬ G.Adj x y) :
    (20 : ℝ) ≤ Ls G := by
  have hC0_add_C1 : C0.card + C1.card = 18 + Δ := by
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
  have hdegC0 : ∀ v ∈ C0, 8 ≤ (G.neighborFinset v ∩ C0).card := fun v hv => by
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
  have hdegC1 : ∀ v ∈ C1, 8 ≤ (G.neighborFinset v ∩ C1).card := fun v hv => by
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
  have hC1_ge9 : 9 ≤ C1.card := by
    obtain ⟨w1, hw1⟩ := hC1ne
    have hsub : G.neighborFinset w1 ∩ C1 ⊆ C1.erase w1 := fun x hx =>
      mem_erase.mpr ⟨((G.mem_neighborFinset w1 x).mp (mem_inter.mp hx).1).ne.symm, (mem_inter.mp hx).2⟩
    have h1 := (hdegC1 w1 hw1).trans (card_le_card hsub); rw [card_erase_of_mem hw1] at h1; omega
  have hfinish : ∀ D : Finset V, D.card ≤ Δ → IsConnectedSet G D → IsDomSet G D → (20 : ℝ) ≤ Ls G := fun D hDc hDconn hdom => by
    have hls := ls_ge_of_cds G D hDconn hdom
    have h20 : (20 : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by exact_mod_cast (show 20 ≤ Fintype.card V - D.card by omega)
    exact h20.trans hls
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
  have hdeg9_of_not_adj : ∀ (C : Finset V), z ∉ C → u ∉ C →
      (∀ x ∈ C, ∀ y : V, y ≠ z → y ≠ u → y ∉ C → ¬ G.Adj x y) →
      ∀ v ∈ C, ∀ oth : V, (oth = z ∨ oth = u) → ¬ G.Adj v oth → 9 ≤ (G.neighborFinset v ∩ C).card := by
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
  by_cases hC1_9 : C1.card = 9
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
      have hcr : (insert u (insert z (C1.erase w1))).card = 10 := by
        rw [card_insert_of_notMem (fun h => (mem_insert.mp h).elim huz (fun h' => hu1 (mem_of_mem_erase h'))),
            card_insert_of_notMem (fun h => hz1 (mem_of_mem_erase h)), card_erase_of_mem hw1, hC1_9]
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
        (∀ v ∈ C0, v ∈ D0 ∨ ∃ d ∈ D0, G.Adj d v) → (20 : ℝ) ≤ Ls G := fun D0 hD0C hw0D0 hD0c hD0conn hD0dom => by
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
    rcases hΔ with rfl | rfl | rfl
    · obtain ⟨D0, h1, h2, h3, h4, h5⟩ := (conn_dom_of_deg8 G C0 w0 hw0 hdegC0).2.2.1 (by omega)
      exact hclose_D0 D0 h1 h2 (by omega) h4 h5
    · obtain ⟨D0, h1, h2, h3, h4, h5⟩ := (conn_dom_of_deg8 G C0 w0 hw0 hdegC0).2.2.2.1 (by omega)
      exact hclose_D0 D0 h1 h2 (by omega) h4 h5
    · rcases (conn_dom_of_deg8 G C0 w0 hw0 hdegC0).2.2.2.2 (by omega) with ⟨D0, h1, h2, h3, h4, h5⟩ | ⟨x, hxC0, hxdom⟩
      · exact hclose_D0 D0 h1 h2 (by omega) h4 h5
      · let B1 := insert w0 (G.neighborFinset w0 ∩ C0)
        let B2 := C0 \ B1
        by_cases hB2_emp : B2 = ∅
        · refine hclose_D0 {w0} (singleton_subset_iff.mpr hw0) (mem_singleton_self _) (by simp)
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
          have hD_core : ∀ (D0 : Finset V), D0.card ≤ 6 → IsConnectedSet G D0 → w0 ∈ D0 → x ∈ D0 → w1 ∈ D0 → (20 : ℝ) ≤ Ls G := fun D0 hD0c hD0conn hw0D hxD hw1D => by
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
          have hadd_x : ∀ (S0 : Finset V), S0.card ≤ 5 → IsConnectedSet G S0 → w0 ∈ S0 → w1 ∈ S0 → m ∈ S0 → (20 : ℝ) ≤ Ls G := fun S0 hS0c hS0conn hw0S hw1S hmS => by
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
  · have hC1_ge10 : 10 ≤ C1.card := by omega
    have hnoC0 : ∀ x ∈ C0, ∀ y : V, y ≠ z → y ≠ u → y ∉ C0 → ¬ G.Adj x y := fun x hx y hyz hyu hy0 => by
      rcases hpart y with h | h | h | hy1; exact absurd h hyz; exact absurd h hyu; exact absurd h hy0; exact hno01 x hx y hy1
    have hnoC1 : ∀ x ∈ C1, ∀ y : V, y ≠ z → y ≠ u → y ∉ C1 → ¬ G.Adj x y := fun x hx y hyz hyu hy1 hxy => by
      rcases hpart y with h | h | hy0 | h; exact hyz h; exact hyu h; exact hno01 y hy0 x hx hxy.symm; exact hy1 h
    have hgetD0 : ∀ w0 ∈ C0, ∃ D0 ⊆ C0, w0 ∈ D0 ∧ D0.card ≤ Δ - 3 ∧ IsConnectedSet G D0 ∧
        ∀ v ∈ C0, v ∈ D0 ∨ ∃ d ∈ D0, G.Adj d v := fun w0 hw0 => by
      rcases hΔ with rfl | rfl | rfl
      · exact (conn_dom_of_deg8 G C0 w0 hw0 hdegC0).2.1 (by omega)
      · exact (conn_dom_of_deg8 G C0 w0 hw0 hdegC0).2.2.1 (by omega)
      · exact (conn_dom_of_deg8 G C0 w0 hw0 hdegC0).2.2.2.1 (by omega)
    have hgetD0_tight : ∀ w0 ∈ C0, 11 = C1.card → 9 ≤ (G.neighborFinset w0 ∩ C0).card →
        ∃ D0 ⊆ C0, w0 ∈ D0 ∧ D0.card ≤ Δ - 4 ∧ IsConnectedSet G D0 ∧
          ∀ v ∈ C0, v ∈ D0 ∨ ∃ d ∈ D0, G.Adj d v := fun w0 hw0 h11 hdeg9 => by
      rcases hΔ with rfl | rfl | rfl
      · exact conn_dom_of_deg8_root9_14 G C0 w0 hw0 (by omega) hdeg9 hdegC0
      · exact (conn_dom_of_deg8 G C0 w0 hw0 hdegC0).2.1 (by omega)
      · exact (conn_dom_of_deg8 G C0 w0 hw0 hdegC0).2.2.1 (by omega)
    have hgetD1_sing : ∀ w1 ∈ C1, C1.card = 10 → 9 ≤ (G.neighborFinset w1 ∩ C1).card →
        ∃ D1 ⊆ C1, w1 ∈ D1 ∧ D1.card ≤ 1 ∧ IsConnectedSet G D1 ∧
          ∀ v ∈ C1, v ∈ D1 ∨ ∃ d ∈ D1, G.Adj d v := fun w1 hw1 h10 hdeg9 => by
      have hsub : G.neighborFinset w1 ∩ C1 ⊆ C1.erase w1 := fun x hx =>
        mem_erase.mpr ⟨((G.mem_neighborFinset w1 x).mp (mem_inter.mp hx).1).ne.symm, (mem_inter.mp hx).2⟩
      have heq : G.neighborFinset w1 ∩ C1 = C1.erase w1 := eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hw1]; omega)
      refine ⟨{w1}, singleton_subset_iff.mpr hw1, mem_singleton_self _, by simp,
        ⟨⟨w1, mem_singleton_self _⟩, fun a ha b hb => by rw [mem_singleton.mp ha, mem_singleton.mp hb]; exact reachIn_refl (mem_singleton_self _)⟩, fun v hv => ?_⟩
      by_cases hvw : v = w1; exact Or.inl (hvw ▸ mem_singleton_self _)
      have hv' : v ∈ G.neighborFinset w1 ∩ C1 := heq ▸ mem_erase.mpr ⟨hvw, hv⟩
      exact Or.inr ⟨w1, mem_singleton_self _, (G.mem_neighborFinset w1 v).mp (mem_inter.mp hv').1⟩
    have hsame : ∀ hub oth : V, (hub = u ∧ oth = z ∨ hub = z ∧ oth = u) →
        (∃ w0 ∈ C0, G.Adj hub w0) → (∃ w1 ∈ C1, G.Adj hub w1) → (20 : ℝ) ≤ Ls G := by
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
        obtain ⟨D1, _, hw1D1, hD1c, hD1conn, hD1dom⟩ := (conn_dom_of_deg8 G C1 w1 hw1 hdegC1).1 hC1_le11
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
        have hdeg0_9 : 9 ≤ (G.neighborFinset w0 ∩ C0).card := hdeg9_of_not_adj C0 hz0 hu0 hnoC0 w0 hw0 oth hoth_uz hdom_oth.2.1
        have hdeg1_9 : 9 ≤ (G.neighborFinset w1 ∩ C1).card := hdeg9_of_not_adj C1 hz1 hu1 hnoC1 w1 hw1 oth hoth_uz hdom_oth.2.2
        have hpair : ∃ (D0 D1 : Finset V), w0 ∈ D0 ∧ w1 ∈ D1 ∧ D0.card + D1.card ≤ Δ - 2 ∧
            IsConnectedSet G D0 ∧ IsConnectedSet G D1 ∧
            (∀ v ∈ C0, v ∈ D0 ∨ ∃ d ∈ D0, G.Adj d v) ∧ (∀ v ∈ C1, v ∈ D1 ∨ ∃ d ∈ D1, G.Adj d v) := by
          by_cases h10 : C1.card = 10
          · obtain ⟨D0, _, hw0D0, hD0c, hD0conn, hD0dom⟩ := hgetD0 w0 hw0
            obtain ⟨D1, _, hw1D1, hD1c, hD1conn, hD1dom⟩ := hgetD1_sing w1 hw1 h10 hdeg1_9
            exact ⟨D0, D1, hw0D0, hw1D1, by omega, hD0conn, hD1conn, hD0dom, hD1dom⟩
          · obtain ⟨D0, _, hw0D0, hD0c, hD0conn, hD0dom⟩ := hgetD0_tight w0 hw0 (by omega) hdeg0_9
            obtain ⟨D1, _, hw1D1, hD1c, hD1conn, hD1dom⟩ := (conn_dom_of_deg8 G C1 w1 hw1 hdegC1).1 hC1_le11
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
            G.Adj h0 w0 → G.Adj h1 w1 → (∀ w ∈ C0, ¬ G.Adj h1 w) → (∀ w ∈ C1, ¬ G.Adj h0 w) → (20 : ℝ) ≤ Ls G := by
          intro h0 h1 h01 hh0w0 hh1w1 hno_h1C0 hno_h0C1
          have hh1_uz : h1 = z ∨ h1 = u := by
            rcases h01 with ⟨_, h1z⟩ | ⟨_, h1u⟩; exact Or.inl h1z; exact Or.inr h1u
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
          have hdeg0_9 : 9 ≤ (G.neighborFinset w0 ∩ C0).card := hdeg9_of_not_adj C0 hz0 hu0 hnoC0 w0 hw0 h1 hh1_uz (fun h => hno_h1C0 w0 hw0 h.symm)
          have hdeg1_9 : 9 ≤ (G.neighborFinset w1 ∩ C1).card := hdeg9_of_not_adj C1 hz1 hu1 hnoC1 w1 hw1 h0 hh0_uz (fun h => hno_h0C1 w1 hw1 h.symm)
          have hpair : ∃ (D0 D1 : Finset V), w0 ∈ D0 ∧ w1 ∈ D1 ∧ D0.card + D1.card ≤ Δ - 2 ∧
              IsConnectedSet G D0 ∧ IsConnectedSet G D1 ∧
              (∀ v ∈ C0, v ∈ D0 ∨ ∃ d ∈ D0, G.Adj d v) ∧ (∀ v ∈ C1, v ∈ D1 ∨ ∃ d ∈ D1, G.Adj d v) := by
            by_cases h10 : C1.card = 10
            · obtain ⟨D0, _, hw0D0, hD0c, hD0conn, hD0dom⟩ := hgetD0 w0 hw0
              obtain ⟨D1, _, hw1D1, hD1c, hD1conn, hD1dom⟩ := hgetD1_sing w1 hw1 h10 hdeg1_9
              exact ⟨D0, D1, hw0D0, hw1D1, by omega, hD0conn, hD1conn, hD0dom, hD1dom⟩
            · obtain ⟨D0, _, hw0D0, hD0c, hD0conn, hD0dom⟩ := hgetD0_tight w0 hw0 (by omega) hdeg0_9
              obtain ⟨D1, _, hw1D1, hD1c, hD1conn, hD1dom⟩ := (conn_dom_of_deg8 G C1 w1 hw1 hdegC1).1 hC1_le11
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

end WOWII190
