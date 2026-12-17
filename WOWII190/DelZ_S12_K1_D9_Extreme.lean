import WOWII190.DelZ_OneTough_Part1

/-!
# `DelZ_S12_K1_D9_Extreme.lean` — Extreme `k = 1, Δ = 9, s = 12` (`|C1| ∈ {11, 12}`) CDS closure (0 sorry)
Closes `(s = 12, Δ = 9, n = 33, |S| = 1)` when the smaller side `C1` has size `11` or `12`
(i.e. `a0 = |C0| - 12 > 6 = s - 6`, outside `k1_u_side_cover`'s `a ≤ s - 6` hypothesis) by
directly building a connected dominating set `D` of size `≤ 9`, giving `24 ≤ Ls G`.
-/

namespace WOWII190
open SimpleGraph Finset Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Double-counting pigeonhole: if every `b ∈ B` has `≥ d` neighbors in `A` and `t * A.card < d * B.card`,
    then `∃ a ∈ A` adjacent to at least `t + 1` vertices of `B`. -/
lemma exists_hit_ge (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) {d t : ℕ}
    (hdeg : ∀ b ∈ B, d ≤ (G.neighborFinset b ∩ A).card)
    (hineq : t * A.card < d * B.card) :
    ∃ a ∈ A, t + 1 ≤ (G.neighborFinset a ∩ B).card := by
  have hsum : ∑ a ∈ A, (G.neighborFinset a ∩ B).card = ∑ b ∈ B, (G.neighborFinset b ∩ A).card := by
    have h1 : ∀ a ∈ A, (G.neighborFinset a ∩ B).card = ∑ b ∈ B, if G.Adj a b then 1 else 0 := fun a _ => by
      rw [show G.neighborFinset a ∩ B = B.filter (fun b => G.Adj a b) by
        ext b; simp [mem_inter, mem_filter, G.mem_neighborFinset, and_comm], card_filter]
    have h2 : ∀ b ∈ B, (G.neighborFinset b ∩ A).card = ∑ a ∈ A, if G.Adj a b then 1 else 0 := fun b _ => by
      rw [show G.neighborFinset b ∩ A = A.filter (fun a => G.Adj a b) by
        ext a; simp [mem_inter, mem_filter, G.mem_neighborFinset, adj_comm, and_comm], card_filter]
    rw [sum_congr rfl h1, sum_comm, sum_congr rfl h2]
  have hlb : d * B.card ≤ ∑ a ∈ A, (G.neighborFinset a ∩ B).card := by
    rw [hsum]
    calc d * B.card = ∑ _b ∈ B, d := by simp [mul_comm]
      _ ≤ ∑ b ∈ B, (G.neighborFinset b ∩ A).card := sum_le_sum hdeg
  by_contra hall; push Not at hall
  have hub : ∑ a ∈ A, (G.neighborFinset a ∩ B).card ≤ t * A.card := by
    calc ∑ a ∈ A, (G.neighborFinset a ∩ B).card ≤ ∑ _a ∈ A, t := sum_le_sum fun a ha => by have := hall a ha; omega
      _ = t * A.card := by simp [mul_comm]
  omega

/-- Pick one neighbor in `A` for each vertex in `B` (`|K| ≤ |B|`). -/
lemma exists_cover_le_card (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) (hdeg : ∀ b ∈ B, 1 ≤ (G.neighborFinset b ∩ A).card) :
    ∃ K ⊆ A, K.card ≤ B.card ∧ ∀ b ∈ B, ∃ a ∈ K, G.Adj a b := by
  have hex : ∀ b ∈ B, ∃ a ∈ A, G.Adj a b := fun b hb => by
    obtain ⟨a, ha⟩ := card_pos.mp (by have := hdeg b hb; omega : 0 < (G.neighborFinset b ∩ A).card)
    exact ⟨a, (mem_inter.mp ha).2, ((G.mem_neighborFinset b a).mp (mem_inter.mp ha).1).symm⟩
  let φ : V → V := fun b => if h : b ∈ B then (hex b h).choose else b
  refine ⟨B.image φ, ?_, card_image_le, fun b hb => ⟨φ b, mem_image_of_mem φ hb, ?_⟩⟩
  · intro x hx; obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
    dsimp only [φ]; rw [dif_pos hb]; exact (hex b hb).choose_spec.1
  · dsimp only [φ]; rw [dif_pos hb]; exact (hex b hb).choose_spec.2

/-- Greedy cover of `M0 = (C0 \ {w0}) \ N0` from `N0` with explicit small cardinality bounds:
    - `C0.card ≤ 19, d_min = 10` ⇒ `|K| ≤ 5` (and if `d_min = 11` ⇒ `|K| ≤ 4`)
    - `C0.card ≤ 20, d_min = 10` ⇒ `|K| ≤ 6`. -/
lemma greedy_cover_N0 (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) {d : ℕ}
    (hdeg : ∀ b ∈ B, d ≤ (G.neighborFinset b ∩ A).card) :
    ((B.card ≤ 7 ∧ A.card ≤ 11 ∧ 5 ≤ d) → ∃ K ⊆ A, K.card ≤ 4 ∧ ∀ b ∈ B, ∃ a ∈ K, G.Adj a b) ∧
    ((B.card ≤ 8 ∧ A.card + B.card ≤ 19 ∧ 11 - B.card ≤ d ∧ 3 ≤ d) → ∃ K ⊆ A, K.card ≤ 5 ∧ ∀ b ∈ B, ∃ a ∈ K, G.Adj a b) ∧
    ((B.card ≤ 9 ∧ A.card ≤ 10 ∧ 2 ≤ d) → ∃ K ⊆ A, K.card ≤ 6 ∧ ∀ b ∈ B, ∃ a ∈ K, G.Adj a b) := by
  have hstep : ∀ (A' B' : Finset V) (t : ℕ), (∀ b ∈ B', d ≤ (G.neighborFinset b ∩ A').card) →
      t * A'.card < d * B'.card →
      ∃ v ∈ A', (B' \ G.neighborFinset v).card ≤ B'.card - (t + 1) ∧
        ∀ b ∈ B' \ G.neighborFinset v, d ≤ (G.neighborFinset b ∩ A'.erase v).card := by
    intro A' B' t hdeg' hineq
    obtain ⟨v, hvA, hhit⟩ := exists_hit_ge G A' B' hdeg' hineq
    refine ⟨v, hvA, ?_, fun b hb => ?_⟩
    · have h1 : (B' \ G.neighborFinset v).card = B'.card - (G.neighborFinset v ∩ B').card := by rw [card_sdiff]
      omega
    · have hbB : b ∈ B' := (mem_sdiff.mp hb).1
      have hbv : b ∉ G.neighborFinset v := (mem_sdiff.mp hb).2
      have hsub : G.neighborFinset b ∩ A' ⊆ G.neighborFinset b ∩ A'.erase v := fun x hx =>
        mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_erase.mpr ⟨fun h => hbv ((G.mem_neighborFinset v b).mpr
          ((G.mem_neighborFinset b x).mp (mem_inter.mp hx).1 |> fun hadj => (h ▸ hadj).symm)), (mem_inter.mp hx).2⟩⟩
      exact (hdeg' b hbB).trans (card_le_card hsub)
  refine ⟨?_, ?_, ?_⟩
  · -- Case 1: B.card ≤ 7, A.card ≤ 11, 5 ≤ d ⇒ |K| ≤ 4
    rintro ⟨hB7, hA11, hd5⟩
    by_cases hB4 : B.card ≤ 4
    · obtain ⟨K, hKA, hKc, hKdom⟩ := exists_cover_le_card G A B (fun b hb => by have := hdeg b hb; omega)
      exact ⟨K, hKA, by omega, hKdom⟩
    · by_cases hB5 : B.card ≤ 5
      · obtain ⟨v1, hv1A, hB1, hdeg1⟩ := hstep A B 1 hdeg (by nlinarith)
        obtain ⟨K1, hK1A, hK1c, hK1dom⟩ := exists_cover_le_card G (A.erase v1) (B \ G.neighborFinset v1)
          (fun b hb => by have := hdeg1 b hb; omega)
        refine ⟨insert v1 K1, insert_subset hv1A (hK1A.trans (erase_subset _ _)), (card_insert_le _ _).trans (by omega), fun b hb => ?_⟩
        by_cases hvb : b ∈ G.neighborFinset v1
        · exact ⟨v1, mem_insert_self _ _, (G.mem_neighborFinset v1 b).mp hvb⟩
        · obtain ⟨a, ha, hab⟩ := hK1dom b (mem_sdiff.mpr ⟨hb, hvb⟩); exact ⟨a, mem_insert_of_mem ha, hab⟩
      · obtain ⟨v1, hv1A, hB1, hdeg1⟩ := hstep A B 2 hdeg (by nlinarith)
        obtain ⟨K1, hK1A, hK1c, hK1dom⟩ := exists_cover_le_card G (A.erase v1) (B \ G.neighborFinset v1)
          (fun b hb => by have := hdeg1 b hb; omega)
        by_cases hB6 : B.card ≤ 6
        · refine ⟨insert v1 K1, insert_subset hv1A (hK1A.trans (erase_subset _ _)), (card_insert_le _ _).trans (by omega), fun b hb => ?_⟩
          by_cases hvb : b ∈ G.neighborFinset v1
          · exact ⟨v1, mem_insert_self _ _, (G.mem_neighborFinset v1 b).mp hvb⟩
          · obtain ⟨a, ha, hab⟩ := hK1dom b (mem_sdiff.mpr ⟨hb, hvb⟩); exact ⟨a, mem_insert_of_mem ha, hab⟩
        · obtain ⟨v1', hv1'A, hB1', hdeg1'⟩ := hstep A B 3 hdeg (by nlinarith)
          obtain ⟨K1', hK1'A, hK1'c, hK1'dom⟩ := exists_cover_le_card G (A.erase v1') (B \ G.neighborFinset v1')
            (fun b hb => by have := hdeg1' b hb; omega)
          refine ⟨insert v1' K1', insert_subset hv1'A (hK1'A.trans (erase_subset _ _)), (card_insert_le _ _).trans (by omega), fun b hb => ?_⟩
          by_cases hvb : b ∈ G.neighborFinset v1'
          · exact ⟨v1', mem_insert_self _ _, (G.mem_neighborFinset v1' b).mp hvb⟩
          · obtain ⟨a, ha, hab⟩ := hK1'dom b (mem_sdiff.mpr ⟨hb, hvb⟩); exact ⟨a, mem_insert_of_mem ha, hab⟩
  · -- Case 2: B.card ≤ 8, A.card + B.card ≤ 19, 11 - B.card ≤ d, 3 ≤ d ⇒ |K| ≤ 5
    rintro ⟨hB8, hAB19, hdB, hd3⟩
    by_cases hB5 : B.card ≤ 5
    · obtain ⟨K, hKA, hKc, hKdom⟩ := exists_cover_le_card G A B (fun b hb => by have := hdeg b hb; omega)
      exact ⟨K, hKA, by omega, hKdom⟩
    · by_cases hB7 : B.card ≤ 7
      · obtain ⟨v1, hv1A, hB1, hdeg1⟩ := hstep A B 2 hdeg (by
          by_cases h6 : B.card = 6
          · rw [h6] at hdB hAB19 ⊢; omega
          · have h7 : B.card = 7 := by omega
            rw [h7] at hdB hAB19 ⊢; omega)
        obtain ⟨K1, hK1A, hK1c, hK1dom⟩ := exists_cover_le_card G (A.erase v1) (B \ G.neighborFinset v1)
          (fun b hb => by have := hdeg1 b hb; omega)
        refine ⟨insert v1 K1, insert_subset hv1A (hK1A.trans (erase_subset _ _)), (card_insert_le _ _).trans (by omega), fun b hb => ?_⟩
        by_cases hvb : b ∈ G.neighborFinset v1
        · exact ⟨v1, mem_insert_self _ _, (G.mem_neighborFinset v1 b).mp hvb⟩
        · obtain ⟨a, ha, hab⟩ := hK1dom b (mem_sdiff.mpr ⟨hb, hvb⟩); exact ⟨a, mem_insert_of_mem ha, hab⟩
      · have hB8eq : B.card = 8 := by omega
        have hA11 : A.card ≤ 11 := by omega
        obtain ⟨v1, hv1A, hB1, hdeg1⟩ := hstep A B 2 hdeg (by nlinarith)
        set B1 := B \ G.neighborFinset v1
        set A1 := A.erase v1
        have hA1c : A1.card ≤ 10 := by rw [card_erase_of_mem hv1A]; omega
        by_cases hB1_4 : B1.card ≤ 4
        · obtain ⟨K1, hK1A, hK1c, hK1dom⟩ := exists_cover_le_card G A1 B1 (fun b hb => by have := hdeg1 b hb; omega)
          refine ⟨insert v1 K1, insert_subset hv1A (hK1A.trans (erase_subset _ _)), (card_insert_le _ _).trans (by omega), fun b hb => ?_⟩
          by_cases hvb : b ∈ G.neighborFinset v1
          · exact ⟨v1, mem_insert_self _ _, (G.mem_neighborFinset v1 b).mp hvb⟩
          · obtain ⟨a, ha, hab⟩ := hK1dom b (mem_sdiff.mpr ⟨hb, hvb⟩); exact ⟨a, mem_insert_of_mem ha, hab⟩
        · have hB1_5 : B1.card = 5 := by omega
          obtain ⟨v2, hv2A1, hB2, hdeg2⟩ := hstep A1 B1 1 hdeg1 (by nlinarith)
          obtain ⟨K2, hK2A, hK2c, hK2dom⟩ := exists_cover_le_card G (A1.erase v2) (B1 \ G.neighborFinset v2)
            (fun b hb => by have := hdeg2 b hb; omega)
          refine ⟨insert v1 (insert v2 K2),
            insert_subset hv1A (insert_subset (mem_of_mem_erase hv2A1) (hK2A.trans ((erase_subset _ _).trans (erase_subset _ _)))),
            (card_insert_le _ _).trans ((Nat.add_le_add_right (card_insert_le _ _) 1).trans (by omega)), fun b hb => ?_⟩
          by_cases hvb1 : b ∈ G.neighborFinset v1
          · exact ⟨v1, mem_insert_self _ _, (G.mem_neighborFinset v1 b).mp hvb1⟩
          · have hb1 : b ∈ B1 := mem_sdiff.mpr ⟨hb, hvb1⟩
            by_cases hvb2 : b ∈ G.neighborFinset v2
            · exact ⟨v2, mem_insert_of_mem (mem_insert_self _ _), (G.mem_neighborFinset v2 b).mp hvb2⟩
            · obtain ⟨a, ha, hab⟩ := hK2dom b (mem_sdiff.mpr ⟨hb1, hvb2⟩)
              exact ⟨a, mem_insert_of_mem (mem_insert_of_mem ha), hab⟩
  · -- Case 3: B.card ≤ 9, A.card ≤ 10, 2 ≤ d ⇒ |K| ≤ 6
    rintro ⟨hB9, hA10, hd2⟩
    by_cases hB6 : B.card ≤ 6
    · obtain ⟨K, hKA, hKc, hKdom⟩ := exists_cover_le_card G A B (fun b hb => by have := hdeg b hb; omega)
      exact ⟨K, hKA, by omega, hKdom⟩
    · obtain ⟨v1, hv1A, hB1, hdeg1⟩ := hstep A B 1 hdeg (by nlinarith)
      set B1 := B \ G.neighborFinset v1; set A1 := A.erase v1
      have hA1c : A1.card ≤ 9 := by rw [card_erase_of_mem hv1A]; omega
      by_cases hB1_5 : B1.card ≤ 5
      · obtain ⟨K1, hK1A, hK1c, hK1dom⟩ := exists_cover_le_card G A1 B1 (fun b hb => by have := hdeg1 b hb; omega)
        refine ⟨insert v1 K1, insert_subset hv1A (hK1A.trans (erase_subset _ _)), (card_insert_le _ _).trans (by omega), fun b hb => ?_⟩
        by_cases hvb : b ∈ G.neighborFinset v1
        · exact ⟨v1, mem_insert_self _ _, (G.mem_neighborFinset v1 b).mp hvb⟩
        · obtain ⟨a, ha, hab⟩ := hK1dom b (mem_sdiff.mpr ⟨hb, hvb⟩); exact ⟨a, mem_insert_of_mem ha, hab⟩
      · obtain ⟨v2, hv2A1, hB2, hdeg2⟩ := hstep A1 B1 1 hdeg1 (by nlinarith)
        set B2 := B1 \ G.neighborFinset v2; set A2 := A1.erase v2
        have hA2c : A2.card ≤ 8 := by rw [card_erase_of_mem hv2A1]; omega
        by_cases hB2_4 : B2.card ≤ 4
        · obtain ⟨K2, hK2A, hK2c, hK2dom⟩ := exists_cover_le_card G A2 B2 (fun b hb => by have := hdeg2 b hb; omega)
          refine ⟨insert v1 (insert v2 K2),
            insert_subset hv1A (insert_subset (mem_of_mem_erase hv2A1) (hK2A.trans ((erase_subset _ _).trans (erase_subset _ _)))),
            (card_insert_le _ _).trans ((Nat.add_le_add_right (card_insert_le _ _) 1).trans (by omega)), fun b hb => ?_⟩
          by_cases hvb1 : b ∈ G.neighborFinset v1
          · exact ⟨v1, mem_insert_self _ _, (G.mem_neighborFinset v1 b).mp hvb1⟩
          · by_cases hvb2 : b ∈ G.neighborFinset v2
            · exact ⟨v2, mem_insert_of_mem (mem_insert_self _ _), (G.mem_neighborFinset v2 b).mp hvb2⟩
            · obtain ⟨a, ha, hab⟩ := hK2dom b (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hb, hvb1⟩, hvb2⟩)
              exact ⟨a, mem_insert_of_mem (mem_insert_of_mem ha), hab⟩
        · obtain ⟨v3, hv3A2, hB3, hdeg3⟩ := hstep A2 B2 1 hdeg2 (by nlinarith)
          obtain ⟨K3, hK3A, hK3c, hK3dom⟩ := exists_cover_le_card G (A2.erase v3) (B2 \ G.neighborFinset v3)
            (fun b hb => by have := hdeg3 b hb; omega)
          refine ⟨insert v1 (insert v2 (insert v3 K3)),
            insert_subset hv1A (insert_subset (mem_of_mem_erase hv2A1) (insert_subset (mem_of_mem_erase (mem_of_mem_erase hv3A2))
              (hK3A.trans ((erase_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _)))))),
            (card_insert_le _ _).trans ((Nat.add_le_add_right ((card_insert_le _ _).trans
              (Nat.add_le_add_right (card_insert_le _ _) 1)) 1).trans (by omega)), fun b hb => ?_⟩
          by_cases hvb1 : b ∈ G.neighborFinset v1
          · exact ⟨v1, mem_insert_self _ _, (G.mem_neighborFinset v1 b).mp hvb1⟩
          · by_cases hvb2 : b ∈ G.neighborFinset v2
            · exact ⟨v2, mem_insert_of_mem (mem_insert_self _ _), (G.mem_neighborFinset v2 b).mp hvb2⟩
            · by_cases hvb3 : b ∈ G.neighborFinset v3
              · exact ⟨v3, mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)), (G.mem_neighborFinset v3 b).mp hvb3⟩
              · obtain ⟨a, ha, hab⟩ := hK3dom b (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hb, hvb1⟩, hvb2⟩, hvb3⟩)
                exact ⟨a, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem ha)), hab⟩

/-- Given `C0` with `|C0| ≤ 20` and internal min-degree `≥ d0` (`10` or `11`), and any root `w0 ∈ C0`,
    build `K ⊆ N(w0) ∩ C0` dominating all of `C0 \ N[w0]`, with `|K| ≤ 4` (`|C0| ≤ 19, d0 = 11`),
    `|K| ≤ 5` (`|C0| ≤ 19, d0 = 10`), or `|K| ≤ 6` (`|C0| ≤ 20, d0 = 10`). -/
lemma dom_C0_from_root (G : SimpleGraph V) [DecidableRel G.Adj]
    (C0 : Finset V) (w0 : V) (hw0 : w0 ∈ C0) {d0 : ℕ}
    (hdegC : ∀ v ∈ C0, d0 ≤ (G.neighborFinset v ∩ C0).card) :
    ((C0.card ≤ 19 ∧ 11 ≤ d0) → ∃ K ⊆ G.neighborFinset w0 ∩ C0, K.card ≤ 4 ∧
        ∀ v ∈ C0, v = w0 ∨ G.Adj w0 v ∨ ∃ a ∈ K, G.Adj a v) ∧
    ((C0.card ≤ 19 ∧ 10 ≤ d0) → ∃ K ⊆ G.neighborFinset w0 ∩ C0, K.card ≤ 5 ∧
        ∀ v ∈ C0, v = w0 ∨ G.Adj w0 v ∨ ∃ a ∈ K, G.Adj a v) ∧
    ((C0.card ≤ 20 ∧ 10 ≤ d0) → ∃ K ⊆ G.neighborFinset w0 ∩ C0, K.card ≤ 6 ∧
        ∀ v ∈ C0, v = w0 ∨ G.Adj w0 v ∨ ∃ a ∈ K, G.Adj a v) := by
  let N0 := G.neighborFinset w0 ∩ C0
  let M0 := (C0.erase w0) \ N0
  have hN0_sub : N0 ⊆ C0.erase w0 := fun x hx =>
    mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset w0 x).mp (mem_inter.mp hx).1)).symm, (mem_inter.mp hx).2⟩
  have hN0_ge : d0 ≤ N0.card := hdegC w0 hw0
  have hM0_card : M0.card + N0.card = C0.card - 1 := by
    have h1 : M0.card = (C0.erase w0).card - N0.card := by
      dsimp only [M0]; rw [card_sdiff, inter_eq_left.mpr hN0_sub]
    have h2 : (C0.erase w0).card = C0.card - 1 := card_erase_of_mem hw0
    have h3 : N0.card ≤ (C0.erase w0).card := card_le_card hN0_sub
    omega
  have hM0_deg : ∀ b ∈ M0, d0 + 1 - M0.card ≤ (G.neighborFinset b ∩ N0).card := fun b hb => by
    have hbC : b ∈ C0 := mem_of_mem_erase (mem_sdiff.mp hb).1
    have hbw0 : ¬ G.Adj b w0 := fun h => (mem_sdiff.mp hb).2 (mem_inter.mpr ⟨(G.mem_neighborFinset w0 b).mpr h.symm, hbC⟩)
    have hsub : G.neighborFinset b ∩ C0 ⊆ (G.neighborFinset b ∩ N0) ∪ M0.erase b := fun x hx => by
      have hxN : x ∈ G.neighborFinset b := (mem_inter.mp hx).1
      have hxC : x ∈ C0 := (mem_inter.mp hx).2
      have hbx : G.Adj b x := (G.mem_neighborFinset b x).mp hxN
      by_cases hxN0 : x ∈ N0
      · exact mem_union_left _ (mem_inter.mpr ⟨hxN, hxN0⟩)
      · exact mem_union_right _ (mem_erase.mpr ⟨hbx.ne.symm, mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hbw0 (h ▸ hbx), hxC⟩, hxN0⟩⟩)
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h2 : (M0.erase b).card = M0.card - 1 := card_erase_of_mem hb
    have h3 := hdegC b hbC
    have h4 : 1 ≤ M0.card := card_pos.mpr ⟨b, hb⟩
    omega
  have hwrap : ∀ K : Finset V, (∀ b ∈ M0, ∃ a ∈ K, G.Adj a b) →
      ∀ v ∈ C0, v = w0 ∨ G.Adj w0 v ∨ ∃ a ∈ K, G.Adj a v := fun K hK v hvC => by
    by_cases hvw : v = w0
    · exact Or.inl hvw
    · by_cases hvn : v ∈ N0
      · exact Or.inr (Or.inl ((G.mem_neighborFinset w0 v).mp (mem_inter.mp hvn).1))
      · exact Or.inr (Or.inr (hK v (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvw, hvC⟩, hvn⟩)))
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hC19, hd11⟩
    by_cases hM7 : M0.card ≤ 7
    · have hd5 : ∀ b ∈ M0, 5 ≤ (G.neighborFinset b ∩ N0).card := fun b hb => by have := hM0_deg b hb; omega
      by_cases hN11 : N0.card ≤ 11
      · obtain ⟨K, hKN, hKc, hKdom⟩ := (greedy_cover_N0 G N0 M0 hd5).1 ⟨hM7, hN11, le_rfl⟩
        exact ⟨K, hKN, hKc, hwrap K hKdom⟩
      · have hM6 : M0.card ≤ 6 := by omega
        by_cases hM4 : M0.card ≤ 4
        · obtain ⟨K, hKN, hKc, hKdom⟩ := exists_cover_le_card G N0 M0 (fun b hb => by have := hd5 b hb; omega)
          exact ⟨K, hKN, by omega, hwrap K hKdom⟩
        · -- M0.card ∈ {5, 6}, N0.card ≤ 18 - M0.card ≤ 13, d ≥ 12 - M0.card ≥ 6 ⇒ 2 * N0 < d * M0!
          have hd6 : ∀ b ∈ M0, (12 - M0.card) ≤ (G.neighborFinset b ∩ N0).card := fun b hb => by have := hM0_deg b hb; omega
          obtain ⟨v1, hv1N, hhit⟩ := exists_hit_ge G N0 M0 (t := 2) hd6 (by
            by_cases h5 : M0.card = 5
            · rw [h5] at hM0_card ⊢
              omega
            · have h6 : M0.card = 6 := by omega
              rw [h6] at hM0_card ⊢
              omega)
          obtain ⟨K1, hK1N, hK1c, hK1dom⟩ := exists_cover_le_card G N0 (M0 \ G.neighborFinset v1)
            (fun b hb => by have := hd5 b (mem_sdiff.mp hb).1; omega)
          have hrem : (M0 \ G.neighborFinset v1).card ≤ 3 := by
            have h1 : (M0 \ G.neighborFinset v1).card = M0.card - (G.neighborFinset v1 ∩ M0).card := by rw [card_sdiff]
            omega
          refine ⟨insert v1 K1, insert_subset hv1N hK1N, (card_insert_le _ _).trans (by omega), hwrap _ fun b hb => ?_⟩
          by_cases hvb : b ∈ G.neighborFinset v1
          · exact ⟨v1, mem_insert_self _ _, (G.mem_neighborFinset v1 b).mp hvb⟩
          · obtain ⟨a, ha, hab⟩ := hK1dom b (mem_sdiff.mpr ⟨hb, hvb⟩); exact ⟨a, mem_insert_of_mem ha, hab⟩
    · omega
  · rintro ⟨hC19, hd10⟩
    have hM8 : M0.card ≤ 8 := by omega
    have hd_all : ∀ b ∈ M0, (11 - M0.card) ≤ (G.neighborFinset b ∩ N0).card := fun b hb => by have := hM0_deg b hb; omega
    obtain ⟨K, hKN, hKc, hKdom⟩ := (greedy_cover_N0 G N0 M0 hd_all).2.1 ⟨hM8, by omega, le_rfl, by omega⟩
    exact ⟨K, hKN, hKc, hwrap K hKdom⟩
  · rintro ⟨hC20, hd10⟩
    by_cases hM8 : M0.card ≤ 8
    · have hd_all : ∀ b ∈ M0, (11 - M0.card) ≤ (G.neighborFinset b ∩ N0).card := fun b hb => by have := hM0_deg b hb; omega
      obtain ⟨K, hKN, hKc, hKdom⟩ := (greedy_cover_N0 G N0 M0 hd_all).2.1 ⟨hM8, by omega, le_rfl, by omega⟩
      exact ⟨K, hKN, by omega, hwrap K hKdom⟩
    · have hM9 : M0.card = 9 := by omega
      have hN10 : N0.card = 10 := by omega
      have hd2 : ∀ b ∈ M0, 2 ≤ (G.neighborFinset b ∩ N0).card := fun b hb => by have := hM0_deg b hb; omega
      obtain ⟨K, hKN, hKc, hKdom⟩ := (greedy_cover_N0 G N0 M0 hd2).2.2 ⟨by omega, by omega, le_rfl⟩
      exact ⟨K, hKN, hKc, hwrap K hKdom⟩

/-- Helper: in a connected graph, any nonempty proper `Finset V` has an edge leaving it. -/
lemma exists_edge_leaving_k1 (G : SimpleGraph V) [DecidableRel G.Adj] (hConn : G.Connected)
    (A : Finset V) (hAne : A.Nonempty) (hBne : (Finset.univ \ A).Nonempty) :
    ∃ a ∈ A, ∃ b ∉ A, G.Adj a b := by
  obtain ⟨a₀, ha₀⟩ := hAne; obtain ⟨b₀, hb₀⟩ := hBne
  obtain ⟨p⟩ := hConn a₀ b₀
  have hwalk : ∀ {x y : V} (q : G.Walk x y), x ∈ A → y ∉ A → ∃ a ∈ A, ∃ b ∉ A, G.Adj a b := by
    intro x y q
    induction q with
    | nil => intro hx hnx; exact absurd hx hnx
    | @cons x w y hadj rest ih =>
      intro hx hny
      by_cases hw : w ∈ A
      · exact ih hw hny
      · exact ⟨x, hx, w, hw, hadj⟩
  exact hwalk p ha₀ (mem_sdiff.mp hb₀).2

/-- Helper: build `IsConnectedSet` for a star `{w0} ∪ K` plus optional attached chain. -/
lemma connected_star_k1 (G : SimpleGraph V) [DecidableRel G.Adj]
    (w0 : V) (K : Finset V) (hadj : ∀ a ∈ K, G.Adj w0 a) :
    IsConnectedSet G (insert w0 K) := by
  have h0 : IsConnectedSet G ({w0} : Finset V) := ⟨⟨w0, mem_singleton_self w0⟩, fun x hx y hy => by
    rw [mem_singleton.mp hx, mem_singleton.mp hy]; exact rIn_refl G _ (mem_singleton_self w0)⟩
  have h1 := isConnectedSet_union_of_each_adj G h0 (E := K) fun e he =>
    ⟨w0, mem_singleton_self w0, Or.inr (hadj e he).symm⟩
  convert h1 using 1; ext a; simp

/-- **Extreme `k = 1, Δ = 9, s = 12` (`|C1| ∈ {11, 12}`) CDS closure (0 sorry)**:
    Directly constructs a connected dominating set `D` of size `≤ 9`, giving `24 ≤ Ls G`. -/
theorem delZ_k1_d9_extreme_s12 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z u : V) (huz : u ≠ z)
    (hn : Fintype.card V = 33) (hrest : ∀ v : V, v ≠ z → 12 ≤ G.degree v)
    (C0 C1 : Finset V) (hC0ne : C0.Nonempty) (hC1ne : C1.Nonempty)
    (hC1_le12 : C1.card ≤ 12)
    (hz0 : z ∉ C0) (hz1 : z ∉ C1) (hu0 : u ∉ C0) (hu1 : u ∉ C1)
    (hdisj : Disjoint C0 C1)
    (hpart : ∀ v : V, v = z ∨ v = u ∨ v ∈ C0 ∨ v ∈ C1)
    (hno01 : ∀ x ∈ C0, ∀ y ∈ C1, ¬ G.Adj x y) :
    (24 : ℝ) ≤ Ls G := by
  have hpart_card : C0.card + C1.card = 31 := by
    have hun : (C0 ∪ C1) ∪ ({z, u} : Finset V) = Finset.univ := by
      ext v; simp only [mem_union, mem_insert, mem_singleton, mem_univ, iff_true]
      rcases hpart v with rfl | rfl | h0 | h1 <;> tauto
    have hdj : Disjoint (C0 ∪ C1) ({z, u} : Finset V) := Finset.disjoint_left.mpr fun v h1 h2 => by
      rcases mem_insert.mp h2 with rfl | h2'
      · exact (mem_union.mp h1).elim hz0 hz1
      · rw [mem_singleton.mp h2'] at h1; exact (mem_union.mp h1).elim hu0 hu1
    have h := congrArg Finset.card hun
    rw [card_union_of_disjoint hdj, card_union_of_disjoint hdisj, card_pair huz.symm, card_univ] at h
    omega
  have hdegC0 : ∀ v ∈ C0, 10 ≤ (G.neighborFinset v ∩ C0).card := fun v hv => by
    have hsub : G.neighborFinset v ⊆ (G.neighborFinset v ∩ C0) ∪ ({z, u} : Finset V) := fun x hx => by
      rcases hpart x with rfl | rfl | hx0 | hx1
      · exact mem_union_right _ (mem_insert_self _ _)
      · exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))
      · exact mem_union_left _ (mem_inter.mpr ⟨hx, hx0⟩)
      · exact absurd ((G.mem_neighborFinset v x).mp hx) (hno01 v hv x hx1)
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h2 : ({z, u} : Finset V).card = 2 := card_pair huz.symm
    have h3 : 12 ≤ (G.neighborFinset v).card := by rw [G.card_neighborFinset_eq_degree]; exact hrest v (fun h => hz0 (h ▸ hv))
    omega
  have hdegC0_nou : (∀ v ∈ C0, ¬ G.Adj u v) → ∀ v ∈ C0, 11 ≤ (G.neighborFinset v ∩ C0).card := fun hnou v hv => by
    have hsub : G.neighborFinset v ⊆ (G.neighborFinset v ∩ C0) ∪ {z} := fun x hx => by
      rcases hpart x with rfl | rfl | hx0 | hx1
      · exact mem_union_right _ (mem_singleton_self _)
      · exact absurd ((G.mem_neighborFinset v x).mp hx).symm (hnou v hv)
      · exact mem_union_left _ (mem_inter.mpr ⟨hx, hx0⟩)
      · exact absurd ((G.mem_neighborFinset v x).mp hx) (hno01 v hv x hx1)
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h3 : 12 ≤ (G.neighborFinset v).card := by rw [G.card_neighborFinset_eq_degree]; exact hrest v (fun h => hz0 (h ▸ hv))
    rw [card_singleton] at h1; omega
  have hC1_ge11 : 11 ≤ C1.card := by
    obtain ⟨w, hw⟩ := hC1ne
    have hsub : G.neighborFinset w ⊆ C1.erase w ∪ ({z, u} : Finset V) := fun x hx => by
      have hwx := (G.mem_neighborFinset w x).mp hx
      rcases hpart x with rfl | rfl | hx0 | hx1
      · exact mem_union_right _ (mem_insert_self _ _)
      · exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))
      · exact absurd hwx.symm (hno01 x hx0 w hw)
      · exact mem_union_left _ (mem_erase.mpr ⟨hwx.ne.symm, hx1⟩)
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_erase_of_mem hw, card_pair huz.symm] at h1
    have h2 : 12 ≤ (G.neighborFinset w).card := by rw [G.card_neighborFinset_eq_degree]; exact hrest w (fun h => hz1 (h ▸ hw))
    have h3 : 1 ≤ C1.card := card_pos.mpr ⟨w, hw⟩
    omega
  have hC0_le20 : C0.card ≤ 20 := by omega
  -- Helper: given a connected dominating set D of card ≤ 9, conclude 24 ≤ Ls G
  have hfinish : ∀ D : Finset V, D.card ≤ 9 → IsConnectedSet G D → IsDomSet G D → (24 : ℝ) ≤ Ls G := fun D hDc hDconn hDdom => by
    have hls := ls_ge_of_cds G D hDconn hDdom
    exact le_trans (show (24 : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) by exact_mod_cast (by omega : 24 ≤ Fintype.card V - D.card)) hls
  -- From hConn, C0 has an edge to {u, z}
  have hex_C0_uz : ∃ w0 ∈ C0, G.Adj u w0 ∨ G.Adj z w0 := by
    obtain ⟨w0, hw0, b, hbNot, hwb⟩ := exists_edge_leaving_k1 G hConn C0 hC0ne ⟨z, mem_sdiff.mpr ⟨mem_univ z, hz0⟩⟩
    rcases hpart b with rfl | rfl | hb0 | hb1
    · exact ⟨w0, hw0, Or.inr hwb.symm⟩
    · exact ⟨w0, hw0, Or.inl hwb.symm⟩
    · exact absurd hb0 hbNot
    · exact absurd hwb (hno01 w0 hw0 b hb1)
  by_cases hC1_11 : C1.card = 11
  · obtain ⟨w1, hw1C1⟩ := hC1ne
    have hw1_all : ∀ x ∈ C1.erase w1 ∪ ({z, u} : Finset V), G.Adj w1 x := by
      have hsub : G.neighborFinset w1 ⊆ C1.erase w1 ∪ ({z, u} : Finset V) := fun x hx => by
        have hwx := (G.mem_neighborFinset w1 x).mp hx
        rcases hpart x with rfl | rfl | hx0 | hx1
        · exact mem_union_right _ (mem_insert_self _ _)
        · exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))
        · exact absurd hwx.symm (hno01 x hx0 w1 hw1C1)
        · exact mem_union_left _ (mem_erase.mpr ⟨hwx.ne.symm, hx1⟩)
      have hdj : Disjoint (C1.erase w1) ({z, u} : Finset V) := Finset.disjoint_left.mpr fun x h1 h2 => by
        have hx1 : x ∈ C1 := mem_of_mem_erase h1
        rcases mem_insert.mp h2 with rfl | h2'; exact hz1 hx1; rw [mem_singleton.mp h2'] at hx1; exact hu1 hx1
      have hcard_rhs : (C1.erase w1 ∪ ({z, u} : Finset V)).card = 12 := by
        rw [card_union_of_disjoint hdj, card_erase_of_mem hw1C1, card_pair huz.symm]; omega
      have hdeg : 12 ≤ (G.neighborFinset w1).card := by rw [G.card_neighborFinset_eq_degree]; exact hrest w1 (fun h => hz1 (h ▸ hw1C1))
      have heq : G.neighborFinset w1 = C1.erase w1 ∪ ({z, u} : Finset V) := eq_of_subset_of_card_le hsub (by omega)
      intro x hx; exact (G.mem_neighborFinset w1 x).mp (heq ▸ hx)
    have hw1z : G.Adj w1 z := hw1_all z (mem_union_right _ (mem_insert_self _ _))
    have hw1u : G.Adj w1 u := hw1_all u (mem_union_right _ (mem_insert_of_mem (mem_singleton_self _)))
    obtain ⟨w0, hw0C0, hw0_uz⟩ := hex_C0_uz
    obtain ⟨K, hKN, hKc, hKdom⟩ := (dom_C0_from_root G C0 w0 hw0C0 hdegC0).2.2 ⟨hC0_le20, le_rfl⟩
    have hK_adj : ∀ a ∈ K, G.Adj w0 a := fun a ha => (G.mem_neighborFinset w0 a).mp (mem_inter.mp (hKN ha)).1
    have hstar : IsConnectedSet G (insert w0 K) := connected_star_k1 G w0 K hK_adj
    rcases hw0_uz with huw0 | hzw0
    · let D : Finset V := insert w1 (insert u (insert w0 K))
      have hDc : D.card ≤ 9 := by
        dsimp only [D]
        have h1 := card_insert_le w1 (insert u (insert w0 K))
        have h2 := card_insert_le u (insert w0 K); have h3 := card_insert_le w0 K; omega
      have hDconn : IsConnectedSet G D :=
        isConnectedSet_insert_of_adj G (isConnectedSet_insert_of_adj G hstar (mem_insert_self _ _) huw0) (mem_insert_self _ _) hw1u
      refine hfinish D hDc hDconn fun v => ?_
      rcases hpart v with hvz | hvu | hv0 | hv1
      · rw [hvz]; exact ⟨w1, mem_insert_self _ _, mem_insert_of_mem ((G.mem_neighborFinset z w1).mpr hw1z.symm)⟩
      · rw [hvu]; exact ⟨u, mem_insert_of_mem (mem_insert_self _ _), mem_insert_self _ _⟩
      · rcases hKdom v hv0 with hvw0 | hvw | ⟨a, haK, hav⟩
        · rw [hvw0]; exact ⟨w0, mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)), mem_insert_self _ _⟩
        · exact ⟨w0, mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)), mem_insert_of_mem ((G.mem_neighborFinset v w0).mpr hvw.symm)⟩
        · exact ⟨a, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem haK)), mem_insert_of_mem ((G.mem_neighborFinset v a).mpr hav.symm)⟩
      · by_cases hvw : v = w1
        · rw [hvw]; exact ⟨w1, mem_insert_self _ _, mem_insert_self _ _⟩
        · exact ⟨w1, mem_insert_self _ _, mem_insert_of_mem ((G.mem_neighborFinset v w1).mpr (hw1_all v (mem_union_left _ (mem_erase.mpr ⟨hvw, hv1⟩))).symm)⟩
    · let D : Finset V := insert w1 (insert z (insert w0 K))
      have hDc : D.card ≤ 9 := by
        dsimp only [D]
        have h1 := card_insert_le w1 (insert z (insert w0 K))
        have h2 := card_insert_le z (insert w0 K); have h3 := card_insert_le w0 K; omega
      have hDconn : IsConnectedSet G D :=
        isConnectedSet_insert_of_adj G (isConnectedSet_insert_of_adj G hstar (mem_insert_self _ _) hzw0) (mem_insert_self _ _) hw1z
      refine hfinish D hDc hDconn fun v => ?_
      rcases hpart v with hvz | hvu | hv0 | hv1
      · rw [hvz]; exact ⟨z, mem_insert_of_mem (mem_insert_self _ _), mem_insert_self _ _⟩
      · rw [hvu]; exact ⟨w1, mem_insert_self _ _, mem_insert_of_mem ((G.mem_neighborFinset u w1).mpr hw1u.symm)⟩
      · rcases hKdom v hv0 with hvw0 | hvw | ⟨a, haK, hav⟩
        · rw [hvw0]; exact ⟨w0, mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)), mem_insert_self _ _⟩
        · exact ⟨w0, mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)), mem_insert_of_mem ((G.mem_neighborFinset v w0).mpr hvw.symm)⟩
        · exact ⟨a, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem haK)), mem_insert_of_mem ((G.mem_neighborFinset v a).mpr hav.symm)⟩
      · by_cases hvw : v = w1
        · rw [hvw]; exact ⟨w1, mem_insert_self _ _, mem_insert_self _ _⟩
        · exact ⟨w1, mem_insert_self _ _, mem_insert_of_mem ((G.mem_neighborFinset v w1).mpr (hw1_all v (mem_union_left _ (mem_erase.mpr ⟨hvw, hv1⟩))).symm)⟩
  · have hC1_12 : C1.card = 12 := by omega
    have hC0_19 : C0.card = 19 := by omega
    by_cases hu_all_C1 : ∀ w ∈ C1, G.Adj u w
    · by_cases hu_C0 : ∃ w0 ∈ C0, G.Adj u w0
      · obtain ⟨w0, hw0C0, huw0⟩ := hu_C0
        obtain ⟨K, hKN, hKc, hKdom⟩ := (dom_C0_from_root G C0 w0 hw0C0 hdegC0).2.1 ⟨by omega, le_rfl⟩
        have hK_adj : ∀ a ∈ K, G.Adj w0 a := fun a ha => (G.mem_neighborFinset w0 a).mp (mem_inter.mp (hKN ha)).1
        let D1 : Finset V := insert u (insert w0 K)
        have hD1_le7 : D1.card ≤ 7 := by dsimp only [D1]; have h1 := card_insert_le u (insert w0 K); have h2 := card_insert_le w0 K; omega
        have hD1_conn : IsConnectedSet G D1 := isConnectedSet_insert_of_adj G (connected_star_k1 G w0 K hK_adj) (mem_insert_self _ _) huw0
        have hD1_dom : ∀ v : V, v ≠ z → v ∈ D1 ∨ ∃ d ∈ D1, G.Adj d v := fun v hvz => by
          rcases hpart v with hvz' | hvu | hv0 | hv1
          · exact absurd hvz' hvz
          · rw [hvu]; exact Or.inl (mem_insert_self _ _)
          · rcases hKdom v hv0 with hvw0 | hvw | ⟨a, haK, hav⟩
            · rw [hvw0]; exact Or.inl (mem_insert_of_mem (mem_insert_self _ _))
            · exact Or.inr ⟨w0, mem_insert_of_mem (mem_insert_self _ _), hvw⟩
            · exact Or.inr ⟨a, mem_insert_of_mem (mem_insert_of_mem haK), hav⟩
          · exact Or.inr ⟨u, mem_insert_self _ _, hu_all_C1 v hv1⟩
        obtain ⟨a, ha, b, hb, hab⟩ := exists_edge_leaving_k1 G hConn ({z} : Finset V) ⟨z, mem_singleton_self z⟩
          ⟨u, mem_sdiff.mpr ⟨mem_univ u, fun h => huz (mem_singleton.mp h)⟩⟩
        have hzb : G.Adj z b := (mem_singleton.mp ha) ▸ hab
        let D : Finset V := insert b D1
        have hDc : D.card ≤ 9 := (card_insert_le b D1).trans (by omega)
        have hDconn : IsConnectedSet G D := by
          rcases hD1_dom b hzb.ne.symm with hbD1 | ⟨d, hdD1, hdb⟩
          · convert hD1_conn using 1; exact insert_eq_of_mem hbD1
          · exact isConnectedSet_insert_of_adj G hD1_conn hdD1 hdb.symm
        refine hfinish D hDc hDconn fun v => ?_
        by_cases hvz : v = z
        · exact ⟨b, mem_insert_self _ _, mem_insert_of_mem ((G.mem_neighborFinset v b).mpr (hvz ▸ hzb))⟩
        · rcases hD1_dom v hvz with hvD1 | ⟨d, hdD1, hdv⟩
          · exact ⟨v, mem_insert_of_mem hvD1, mem_insert_self _ _⟩
          · exact ⟨d, mem_insert_of_mem hdD1, mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
      · push Not at hu_C0
        obtain ⟨w0, hw0C0, hw0_uz⟩ := hex_C0_uz
        have hzw0 : G.Adj z w0 := hw0_uz.elim (fun h => absurd h (hu_C0 w0 hw0C0)) id
        obtain ⟨K, hKN, hKc, hKdom⟩ := (dom_C0_from_root G C0 w0 hw0C0 (hdegC0_nou hu_C0)).1 ⟨by omega, le_rfl⟩
        have hK_adj : ∀ a ∈ K, G.Adj w0 a := fun a ha => (G.mem_neighborFinset w0 a).mp (mem_inter.mp (hKN ha)).1
        have hstar : IsConnectedSet G (insert z (insert w0 K)) :=
          isConnectedSet_insert_of_adj G (connected_star_k1 G w0 K hK_adj) (mem_insert_self _ _) hzw0
        obtain ⟨a, ha, b, hbNot, hab⟩ := exists_edge_leaving_k1 G hConn (insert u C1) ⟨u, mem_insert_self _ _⟩
          ⟨z, mem_sdiff.mpr ⟨mem_univ z, fun h => (mem_insert.mp h).elim huz.symm hz1⟩⟩
        have hbz : b = z := by
          rcases hpart b with rfl | rfl | hb0 | hb1
          · rfl
          · exact absurd (mem_insert_self _ _) hbNot
          · rcases mem_insert.mp ha with rfl | ha1
            · exact absurd hab (hu_C0 b hb0)
            · exact absurd hab.symm (hno01 b hb0 a ha1)
          · exact absurd (mem_insert_of_mem hb1) hbNot
        rw [hbz] at hab
        rcases mem_insert.mp ha with hau | ha1
        · rw [hau] at hab
          let D : Finset V := insert u (insert z (insert w0 K))
          have hDc : D.card ≤ 9 := by
            dsimp only [D]
            have h1 := card_insert_le u (insert z (insert w0 K)); have h2 := card_insert_le z (insert w0 K); have h3 := card_insert_le w0 K; omega
          refine hfinish D hDc (isConnectedSet_insert_of_adj G hstar (mem_insert_self _ _) hab) fun v => ?_
          rcases hpart v with hvz | hvu | hv0 | hv1
          · rw [hvz]; exact ⟨z, mem_insert_of_mem (mem_insert_self _ _), mem_insert_self _ _⟩
          · rw [hvu]; exact ⟨u, mem_insert_self _ _, mem_insert_self _ _⟩
          · rcases hKdom v hv0 with hvw0 | hvw | ⟨x, hxK, hxv⟩
            · rw [hvw0]; exact ⟨w0, mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)), mem_insert_self _ _⟩
            · exact ⟨w0, mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)), mem_insert_of_mem ((G.mem_neighborFinset v w0).mpr hvw.symm)⟩
            · exact ⟨x, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hxK)), mem_insert_of_mem ((G.mem_neighborFinset v x).mpr hxv.symm)⟩
          · exact ⟨u, mem_insert_self _ _, mem_insert_of_mem ((G.mem_neighborFinset v u).mpr (hu_all_C1 v hv1).symm)⟩
        · let D : Finset V := insert u (insert a (insert z (insert w0 K)))
          have hDc : D.card ≤ 9 := by
            dsimp only [D]
            have h1 := card_insert_le u (insert a (insert z (insert w0 K)))
            have h2 := card_insert_le a (insert z (insert w0 K)); have h3 := card_insert_le z (insert w0 K); have h4 := card_insert_le w0 K; omega
          have hDconn : IsConnectedSet G D :=
            isConnectedSet_insert_of_adj G (isConnectedSet_insert_of_adj G hstar (mem_insert_self _ _) hab) (mem_insert_self _ _) (hu_all_C1 a ha1)
          refine hfinish D hDc hDconn fun v => ?_
          rcases hpart v with hvz | hvu | hv0 | hv1
          · rw [hvz]; exact ⟨z, mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)), mem_insert_self _ _⟩
          · rw [hvu]; exact ⟨u, mem_insert_self _ _, mem_insert_self _ _⟩
          · rcases hKdom v hv0 with hvw0 | hvw | ⟨x, hxK, hxv⟩
            · rw [hvw0]; exact ⟨w0, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))), mem_insert_self _ _⟩
            · exact ⟨w0, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))), mem_insert_of_mem ((G.mem_neighborFinset v w0).mpr hvw.symm)⟩
            · exact ⟨x, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hxK))), mem_insert_of_mem ((G.mem_neighborFinset v x).mpr hxv.symm)⟩
          · exact ⟨u, mem_insert_self _ _, mem_insert_of_mem ((G.mem_neighborFinset v u).mpr (hu_all_C1 v hv1).symm)⟩
    · push Not at hu_all_C1
      obtain ⟨w1, hw1C1, hnot_uw1⟩ := hu_all_C1
      have hw1_all : ∀ x ∈ insert z (C1.erase w1), G.Adj w1 x := by
        have hsub : G.neighborFinset w1 ⊆ insert z (C1.erase w1) := fun x hx => by
          have hwx := (G.mem_neighborFinset w1 x).mp hx
          rcases hpart x with rfl | rfl | hx0 | hx1
          · exact mem_insert_self _ _
          · exact absurd hwx.symm hnot_uw1
          · exact absurd hwx.symm (hno01 x hx0 w1 hw1C1)
          · exact mem_insert_of_mem (mem_erase.mpr ⟨hwx.ne.symm, hx1⟩)
        have hcard_rhs : (insert z (C1.erase w1)).card = 12 := by
          rw [card_insert_of_notMem (fun h => hz1 (mem_of_mem_erase h)), card_erase_of_mem hw1C1]; omega
        have hdeg : 12 ≤ (G.neighborFinset w1).card := by rw [G.card_neighborFinset_eq_degree]; exact hrest w1 (fun h => hz1 (h ▸ hw1C1))
        have heq : G.neighborFinset w1 = insert z (C1.erase w1) := eq_of_subset_of_card_le hsub (by omega)
        intro x hx; exact (G.mem_neighborFinset w1 x).mp (heq ▸ hx)
      have hw1z : G.Adj w1 z := hw1_all z (mem_insert_self _ _)
      by_cases hu_zC1 : G.Adj u z ∨ ∃ w1' ∈ C1, G.Adj u w1'
      · by_cases hu_C0 : ∃ w0 ∈ C0, G.Adj u w0
        · obtain ⟨w0, hw0C0, huw0⟩ := hu_C0
          obtain ⟨K, hKN, hKc, hKdom⟩ := (dom_C0_from_root G C0 w0 hw0C0 hdegC0).2.1 ⟨by omega, le_rfl⟩
          have hK_adj : ∀ a ∈ K, G.Adj w0 a := fun a ha => (G.mem_neighborFinset w0 a).mp (mem_inter.mp (hKN ha)).1
          have hD0 : IsConnectedSet G (insert u (insert w0 K)) :=
            isConnectedSet_insert_of_adj G (connected_star_k1 G w0 K hK_adj) (mem_insert_self _ _) huw0
          rcases hu_zC1 with huz_adj | ⟨w1', hw1'C1, huw1'⟩
          · let D : Finset V := insert w1 (insert z (insert u (insert w0 K)))
            have hDc : D.card ≤ 9 := by
              dsimp only [D]
              have h1 := card_insert_le w1 (insert z (insert u (insert w0 K)))
              have h2 := card_insert_le z (insert u (insert w0 K))
              have h3 := card_insert_le u (insert w0 K); have h4 := card_insert_le w0 K; omega
            have hDconn : IsConnectedSet G D :=
              isConnectedSet_insert_of_adj G (isConnectedSet_insert_of_adj G hD0 (mem_insert_self _ _) huz_adj.symm) (mem_insert_self _ _) hw1z
            refine hfinish D hDc hDconn fun v => ?_
            rcases hpart v with hvz | hvu | hv0 | hv1
            · rw [hvz]; exact ⟨z, mem_insert_of_mem (mem_insert_self _ _), mem_insert_self _ _⟩
            · rw [hvu]; exact ⟨u, mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)), mem_insert_self _ _⟩
            · rcases hKdom v hv0 with hvw0 | hvw | ⟨a, haK, hav⟩
              · rw [hvw0]; exact ⟨w0, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))), mem_insert_self _ _⟩
              · exact ⟨w0, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))), mem_insert_of_mem ((G.mem_neighborFinset v w0).mpr hvw.symm)⟩
              · exact ⟨a, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem haK))), mem_insert_of_mem ((G.mem_neighborFinset v a).mpr hav.symm)⟩
            · by_cases hvw : v = w1
              · rw [hvw]; exact ⟨w1, mem_insert_self _ _, mem_insert_self _ _⟩
              · exact ⟨w1, mem_insert_self _ _, mem_insert_of_mem ((G.mem_neighborFinset v w1).mpr (hw1_all v (mem_insert_of_mem (mem_erase.mpr ⟨hvw, hv1⟩))).symm)⟩
          · have hw1'ne : w1' ≠ w1 := fun h => hnot_uw1 (h ▸ huw1')
            let D : Finset V := insert w1 (insert w1' (insert u (insert w0 K)))
            have hDc : D.card ≤ 9 := by
              dsimp only [D]
              have h1 := card_insert_le w1 (insert w1' (insert u (insert w0 K)))
              have h2 := card_insert_le w1' (insert u (insert w0 K))
              have h3 := card_insert_le u (insert w0 K); have h4 := card_insert_le w0 K; omega
            have hDconn : IsConnectedSet G D :=
              isConnectedSet_insert_of_adj G (isConnectedSet_insert_of_adj G hD0 (mem_insert_self _ _) huw1'.symm) (mem_insert_self _ _)
                (hw1_all w1' (mem_insert_of_mem (mem_erase.mpr ⟨hw1'ne, hw1'C1⟩)))
            refine hfinish D hDc hDconn fun v => ?_
            rcases hpart v with hvz | hvu | hv0 | hv1
            · rw [hvz]; exact ⟨w1, mem_insert_self _ _, mem_insert_of_mem ((G.mem_neighborFinset z w1).mpr hw1z.symm)⟩
            · rw [hvu]; exact ⟨u, mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)), mem_insert_self _ _⟩
            · rcases hKdom v hv0 with hvw0 | hvw | ⟨a, haK, hav⟩
              · rw [hvw0]; exact ⟨w0, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))), mem_insert_self _ _⟩
              · exact ⟨w0, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))), mem_insert_of_mem ((G.mem_neighborFinset v w0).mpr hvw.symm)⟩
              · exact ⟨a, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem haK))), mem_insert_of_mem ((G.mem_neighborFinset v a).mpr hav.symm)⟩
            · by_cases hvw : v = w1
              · rw [hvw]; exact ⟨w1, mem_insert_self _ _, mem_insert_self _ _⟩
              · exact ⟨w1, mem_insert_self _ _, mem_insert_of_mem ((G.mem_neighborFinset v w1).mpr (hw1_all v (mem_insert_of_mem (mem_erase.mpr ⟨hvw, hv1⟩))).symm)⟩
        · push Not at hu_C0
          obtain ⟨w0, hw0C0, hw0_uz⟩ := hex_C0_uz
          have hzw0 : G.Adj z w0 := hw0_uz.elim (fun h => absurd h (hu_C0 w0 hw0C0)) id
          obtain ⟨K, hKN, hKc, hKdom⟩ := (dom_C0_from_root G C0 w0 hw0C0 (hdegC0_nou hu_C0)).1 ⟨by omega, le_rfl⟩
          have hK_adj : ∀ a ∈ K, G.Adj w0 a := fun a ha => (G.mem_neighborFinset w0 a).mp (mem_inter.mp (hKN ha)).1
          have hD0 : IsConnectedSet G (insert w1 (insert z (insert w0 K))) :=
            isConnectedSet_insert_of_adj G (isConnectedSet_insert_of_adj G (connected_star_k1 G w0 K hK_adj) (mem_insert_self _ _) hzw0)
              (mem_insert_self _ _) hw1z
          rcases hu_zC1 with huz_adj | ⟨w1', hw1'C1, huw1'⟩
          · let D : Finset V := insert u (insert w1 (insert z (insert w0 K)))
            have hDc : D.card ≤ 9 := by
              dsimp only [D]
              have h1 := card_insert_le u (insert w1 (insert z (insert w0 K)))
              have h2 := card_insert_le w1 (insert z (insert w0 K)); have h3 := card_insert_le z (insert w0 K); have h4 := card_insert_le w0 K; omega
            refine hfinish D hDc (isConnectedSet_insert_of_adj G hD0 (mem_insert_of_mem (mem_insert_self _ _)) huz_adj) fun v => ?_
            rcases hpart v with hvz | hvu | hv0 | hv1
            · rw [hvz]; exact ⟨z, mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)), mem_insert_self _ _⟩
            · rw [hvu]; exact ⟨u, mem_insert_self _ _, mem_insert_self _ _⟩
            · rcases hKdom v hv0 with hvw0 | hvw | ⟨a, haK, hav⟩
              · rw [hvw0]; exact ⟨w0, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))), mem_insert_self _ _⟩
              · exact ⟨w0, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))), mem_insert_of_mem ((G.mem_neighborFinset v w0).mpr hvw.symm)⟩
              · exact ⟨a, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem haK))), mem_insert_of_mem ((G.mem_neighborFinset v a).mpr hav.symm)⟩
            · by_cases hvw : v = w1
              · rw [hvw]; exact ⟨w1, mem_insert_of_mem (mem_insert_self _ _), mem_insert_self _ _⟩
              · exact ⟨w1, mem_insert_of_mem (mem_insert_self _ _), mem_insert_of_mem ((G.mem_neighborFinset v w1).mpr (hw1_all v (mem_insert_of_mem (mem_erase.mpr ⟨hvw, hv1⟩))).symm)⟩
          · have hw1'ne : w1' ≠ w1 := fun h => hnot_uw1 (h ▸ huw1')
            let D : Finset V := insert u (insert w1' (insert w1 (insert z (insert w0 K))))
            have hDc : D.card ≤ 9 := by
              dsimp only [D]
              have h1 := card_insert_le u (insert w1' (insert w1 (insert z (insert w0 K))))
              have h2 := card_insert_le w1' (insert w1 (insert z (insert w0 K)))
              have h3 := card_insert_le w1 (insert z (insert w0 K)); have h4 := card_insert_le z (insert w0 K); have h5 := card_insert_le w0 K; omega
            have hDconn : IsConnectedSet G D :=
              isConnectedSet_insert_of_adj G (isConnectedSet_insert_of_adj G hD0 (mem_insert_self _ _)
                (hw1_all w1' (mem_insert_of_mem (mem_erase.mpr ⟨hw1'ne, hw1'C1⟩))).symm) (mem_insert_self _ _) huw1'
            refine hfinish D hDc hDconn fun v => ?_
            rcases hpart v with hvz | hvu | hv0 | hv1
            · rw [hvz]; exact ⟨z, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))), mem_insert_self _ _⟩
            · rw [hvu]; exact ⟨u, mem_insert_self _ _, mem_insert_self _ _⟩
            · rcases hKdom v hv0 with hvw0 | hvw | ⟨a, haK, hav⟩
              · rw [hvw0]; exact ⟨w0, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))), mem_insert_self _ _⟩
              · exact ⟨w0, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))), mem_insert_of_mem ((G.mem_neighborFinset v w0).mpr hvw.symm)⟩
              · exact ⟨a, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem haK)))), mem_insert_of_mem ((G.mem_neighborFinset v a).mpr hav.symm)⟩
            · by_cases hvw : v = w1
              · rw [hvw]; exact ⟨w1, mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)), mem_insert_self _ _⟩
              · exact ⟨w1, mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)), mem_insert_of_mem ((G.mem_neighborFinset v w1).mpr (hw1_all v (mem_insert_of_mem (mem_erase.mpr ⟨hvw, hv1⟩))).symm)⟩
      · push Not at hu_zC1
        obtain ⟨hnot_uz, hnot_uC1⟩ := hu_zC1
        let Nu := G.neighborFinset u ∩ C0
        let Mu := C0 \ Nu
        have hNu_sub : Nu ⊆ C0 := inter_subset_right
        have hNu_eq : G.neighborFinset u = Nu := subset_antisymm (fun x hx => by
          have hux := (G.mem_neighborFinset u x).mp hx
          rcases hpart x with hxz | hxu | hx0 | hx1
          · rw [hxz] at hux; exact absurd hux hnot_uz
          · rw [hxu] at hux; exact absurd hux (G.loopless.irrefl u)
          · exact mem_inter.mpr ⟨hx, hx0⟩
          · exact absurd hux (hnot_uC1 x hx1)) inter_subset_left
        have hNu_ge12 : 12 ≤ Nu.card := by rw [← hNu_eq, G.card_neighborFinset_eq_degree]; exact hrest u huz
        have hMu_card : Mu.card + Nu.card = 19 := by
          have h1 : Mu.card = C0.card - Nu.card := by dsimp only [Mu]; rw [card_sdiff, inter_eq_left.mpr hNu_sub]
          have h2 : Nu.card ≤ C0.card := card_le_card hNu_sub
          omega
        have hMu_deg : ∀ b ∈ Mu, 11 - Mu.card ≤ (G.neighborFinset b ∩ Nu).card := fun b hb => by
          have hbC0 : b ∈ C0 := (mem_sdiff.mp hb).1
          have hsub : G.neighborFinset b ∩ C0 ⊆ (G.neighborFinset b ∩ Nu) ∪ Mu.erase b := fun x hx => by
            have hxN := (mem_inter.mp hx).1; have hxC := (mem_inter.mp hx).2
            have hbx := (G.mem_neighborFinset b x).mp hxN
            by_cases hxNu : x ∈ Nu
            · exact mem_union_left _ (mem_inter.mpr ⟨hxN, hxNu⟩)
            · exact mem_union_right _ (mem_erase.mpr ⟨hbx.ne.symm, mem_sdiff.mpr ⟨hxC, hxNu⟩⟩)
          have h1 := (card_le_card hsub).trans (card_union_le _ _)
          have h2 : (Mu.erase b).card = Mu.card - 1 := card_erase_of_mem hb
          have h3 := hdegC0 b hbC0
          have h4 : 1 ≤ Mu.card := card_pos.mpr ⟨b, hb⟩
          omega
        have hex_Ku : ∃ Ku ⊆ Nu, Ku.card ≤ 4 ∧ ∀ b ∈ Mu, ∃ a ∈ Ku, G.Adj a b := by
          by_cases hM4 : Mu.card ≤ 4
          · obtain ⟨K, hKN, hKc, hKdom⟩ := exists_cover_le_card G Nu Mu (fun b hb => by have := hMu_deg b hb; omega)
            exact ⟨K, hKN, by omega, hKdom⟩
          · by_cases hM6 : Mu.card ≤ 6
            · obtain ⟨v1, hv1N, hhit⟩ := exists_hit_ge G Nu Mu (t := 2) hMu_deg (by
                by_cases h5 : Mu.card = 5
                · rw [h5] at hMu_card ⊢
                  omega
                · have h6 : Mu.card = 6 := by omega
                  rw [h6] at hMu_card ⊢
                  omega)
              obtain ⟨K1, hK1N, hK1c, hK1dom⟩ := exists_cover_le_card G Nu (Mu \ G.neighborFinset v1)
                (fun b hb => by have := hMu_deg b (mem_sdiff.mp hb).1; omega)
              have hrem : (Mu \ G.neighborFinset v1).card ≤ 3 := by
                have h1 : (Mu \ G.neighborFinset v1).card = Mu.card - (G.neighborFinset v1 ∩ Mu).card := by rw [card_sdiff]
                omega
              refine ⟨insert v1 K1, insert_subset hv1N hK1N, (card_insert_le _ _).trans (by omega), fun b hb => ?_⟩
              by_cases hvb : b ∈ G.neighborFinset v1
              · exact ⟨v1, mem_insert_self _ _, (G.mem_neighborFinset v1 b).mp hvb⟩
              · obtain ⟨a, ha, hab⟩ := hK1dom b (mem_sdiff.mpr ⟨hb, hvb⟩); exact ⟨a, mem_insert_of_mem ha, hab⟩
            · have hM7 : Mu.card = 7 := by omega
              have hN12 : Nu.card = 12 := by omega
              have hd4 : ∀ b ∈ Mu, 4 ≤ (G.neighborFinset b ∩ Nu).card := fun b hb => by have := hMu_deg b hb; omega
              obtain ⟨v1, hv1N, hhit1⟩ := exists_hit_ge G Nu Mu (t := 2) hd4 (by omega)
              set M1 := Mu \ G.neighborFinset v1
              have hM1_4 : M1.card ≤ 4 := by
                have h1 : M1.card = Mu.card - (G.neighborFinset v1 ∩ Mu).card := by dsimp only [M1]; rw [card_sdiff]
                omega
              by_cases hM1_3 : M1.card ≤ 3
              · obtain ⟨K1, hK1N, hK1c, hK1dom⟩ := exists_cover_le_card G Nu M1 (fun b hb => by have := hd4 b (mem_sdiff.mp hb).1; omega)
                refine ⟨insert v1 K1, insert_subset hv1N hK1N, (card_insert_le _ _).trans (by omega), fun b hb => ?_⟩
                by_cases hvb : b ∈ G.neighborFinset v1
                · exact ⟨v1, mem_insert_self _ _, (G.mem_neighborFinset v1 b).mp hvb⟩
                · obtain ⟨a, ha, hab⟩ := hK1dom b (mem_sdiff.mpr ⟨hb, hvb⟩); exact ⟨a, mem_insert_of_mem ha, hab⟩
              · have hM1_eq4 : M1.card = 4 := by omega
                have hdeg1 : ∀ b ∈ M1, 4 ≤ (G.neighborFinset b ∩ Nu.erase v1).card := fun b hb => by
                  have hsub : G.neighborFinset b ∩ Nu ⊆ G.neighborFinset b ∩ Nu.erase v1 := fun x hx =>
                    mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_erase.mpr ⟨fun h => (mem_sdiff.mp hb).2
                      ((G.mem_neighborFinset v1 b).mpr (h ▸ (G.mem_neighborFinset b x).mp (mem_inter.mp hx).1).symm), (mem_inter.mp hx).2⟩⟩
                  exact (hd4 b (mem_sdiff.mp hb).1).trans (card_le_card hsub)
                have hNer : (Nu.erase v1).card = 11 := by rw [card_erase_of_mem hv1N]; omega
                obtain ⟨v2, hv2N, hhit2⟩ := exists_hit_ge G (Nu.erase v1) M1 (t := 1) hdeg1 (by omega)
                obtain ⟨K2, hK2N, hK2c, hK2dom⟩ := exists_cover_le_card G Nu (M1 \ G.neighborFinset v2)
                  (fun b hb => by have := hd4 b (mem_sdiff.mp (mem_sdiff.mp hb).1).1; omega)
                have hrem2 : (M1 \ G.neighborFinset v2).card ≤ 2 := by
                  have h1 : (M1 \ G.neighborFinset v2).card = M1.card - (G.neighborFinset v2 ∩ M1).card := by rw [card_sdiff]
                  omega
                refine ⟨insert v1 (insert v2 K2), insert_subset hv1N (insert_subset (mem_of_mem_erase hv2N) hK2N),
                  (card_insert_le _ _).trans ((Nat.add_le_add_right (card_insert_le _ _) 1).trans (by omega)), fun b hb => ?_⟩
                by_cases hvb1 : b ∈ G.neighborFinset v1
                · exact ⟨v1, mem_insert_self _ _, (G.mem_neighborFinset v1 b).mp hvb1⟩
                · by_cases hvb2 : b ∈ G.neighborFinset v2
                  · exact ⟨v2, mem_insert_of_mem (mem_insert_self _ _), (G.mem_neighborFinset v2 b).mp hvb2⟩
                  · obtain ⟨a, ha, hab⟩ := hK2dom b (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hb, hvb1⟩, hvb2⟩)
                    exact ⟨a, mem_insert_of_mem (mem_insert_of_mem ha), hab⟩
        obtain ⟨Ku, hKuNu, hKu_le4, hKu_dom⟩ := hex_Ku
        have hKu_adj : ∀ a ∈ Ku, G.Adj u a := fun a ha => (G.mem_neighborFinset u a).mp (mem_inter.mp (hKuNu ha)).1
        let Du : Finset V := insert u Ku
        have hDu_conn : IsConnectedSet G Du := connected_star_k1 G u Ku hKu_adj
        have hDu_domC0 : ∀ v ∈ C0, v ∈ Du ∨ ∃ d ∈ Du, G.Adj d v := fun v hv0 => by
          by_cases hvn : v ∈ Nu
          · exact Or.inr ⟨u, mem_insert_self _ _, (G.mem_neighborFinset u v).mp (mem_inter.mp hvn).1⟩
          · obtain ⟨a, ha, hav⟩ := hKu_dom v (mem_sdiff.mpr ⟨hv0, hvn⟩)
            exact Or.inr ⟨a, mem_insert_of_mem ha, hav⟩
        obtain ⟨a, ha, b, hbNot, hab⟩ := exists_edge_leaving_k1 G hConn (insert z C1) ⟨z, mem_insert_self _ _⟩
          ⟨u, mem_sdiff.mpr ⟨mem_univ u, fun h => (mem_insert.mp h).elim huz hu1⟩⟩
        have hbC0 : b ∈ C0 ∧ a = z := by
          rcases hpart b with rfl | rfl | hb0 | hb1
          · exact absurd (mem_insert_self _ _) hbNot
          · rcases mem_insert.mp ha with rfl | ha1
            · exact absurd hab.symm hnot_uz
            · exact absurd hab.symm (hnot_uC1 a ha1)
          · rcases mem_insert.mp ha with rfl | ha1
            · exact ⟨hb0, rfl⟩
            · exact absurd hab.symm (hno01 b hb0 a ha1)
          · exact absurd (mem_insert_of_mem hb1) hbNot
        obtain ⟨hb0, haz⟩ := hbC0
        rw [haz] at hab
        let D : Finset V := insert w1 (insert z (insert b Du))
        have hDc : D.card ≤ 9 := by
          dsimp only [D, Du]
          have h1 := card_insert_le w1 (insert z (insert b (insert u Ku)))
          have h2 := card_insert_le z (insert b (insert u Ku))
          have h3 := card_insert_le b (insert u Ku); have h4 := card_insert_le u Ku; omega
        have hbDu_conn : IsConnectedSet G (insert b Du) := by
          rcases hDu_domC0 b hb0 with hbD | ⟨d, hdD, hdb⟩
          · convert hDu_conn using 1; exact insert_eq_of_mem hbD
          · exact isConnectedSet_insert_of_adj G hDu_conn hdD hdb.symm
        have hDconn : IsConnectedSet G D :=
          isConnectedSet_insert_of_adj G (isConnectedSet_insert_of_adj G hbDu_conn (mem_insert_self _ _) hab) (mem_insert_self _ _) hw1z
        refine hfinish D hDc hDconn fun v => ?_
        rcases hpart v with hvz | hvu | hv0 | hv1
        · rw [hvz]; exact ⟨z, mem_insert_of_mem (mem_insert_self _ _), mem_insert_self _ _⟩
        · rw [hvu]; exact ⟨u, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))), mem_insert_self _ _⟩
        · rcases hDu_domC0 v hv0 with hvD | ⟨d, hdD, hdv⟩
          · exact ⟨v, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hvD)), mem_insert_self _ _⟩
          · exact ⟨d, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hdD)), mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
        · by_cases hvw : v = w1
          · rw [hvw]; exact ⟨w1, mem_insert_self _ _, mem_insert_self _ _⟩
          · exact ⟨w1, mem_insert_self _ _, mem_insert_of_mem ((G.mem_neighborFinset v w1).mpr (hw1_all v (mem_insert_of_mem (mem_erase.mpr ⟨hvw, hv1⟩))).symm)⟩
end WOWII190
