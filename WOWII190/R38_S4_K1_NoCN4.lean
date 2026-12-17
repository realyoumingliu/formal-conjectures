import WOWII190.R38_S4_K1_NoCN3
import WOWII190.DelZ_S5_14to17_NonTough

/-!
# `R38_S4_K1_NoCN4.lean` — session 4 on the `k = 1`, `u ≁ z`, common-neighbour-free residual

New content (0 sorry, 0 native_decide, axioms ⊆ {propext, Classical.choice, Quot.sound}):

* Part 1: the `7`- and `8`-vertex `δ ≥ 3` dichotomy block of the `s = 5` window
  (`DelZ_S5_14to17_NonTough_helpers.lean`), copied verbatim with `_s5` renamed to `_nc4`
  (all `private`, so no name clash): `fin6_partition_forced_nc4`, `induce_deg_eq_inter_nc4`,
  `max_path_len_ge6_of_deg3_nc4`, `induce_connected_of_le8_deg3_nc4`,
  `pathVec_flip_left_nc4`, `pathVec_flip_right_nc4`, `bool4_forced_nc4`,
  `cycleVec_of_path_close_nc4`, `cycleVec_of_path_ends_nc4`, `seven_path_forced_n0_nc4`,
  `seven_vert_deg3_dichotomy_nc4`, `eight_vert_deg3_dichotomy_nc4`.
* Part 2: `nc4_comp_card_ge4`, `nc4_induce_connected_le7` — a `δ ≥ 3` set of size `≤ 7`
  induces a connected graph (no degree-3 count needed), and the induced-degree identity.
* Part 3: **`nc4_P7`** — the **`7`-fibre anchored-endpoint lemma `P7'`**:
  ```
  theorem nc4_P7 (G) [DecidableRel G.Adj] (C : Finset V) (hC7 : C.card = 7)
    (hdeg : ∀ v ∈ C, 3 ≤ (G.neighborFinset v ∩ C).card)
    (A : Finset V) (hAC : A ⊆ C) (hAne : A.Nonempty)
    (hdegA : ∀ v ∈ C, 4 ≤ (G.neighborFinset v ∩ C).card + (if v ∈ A then 1 else 0)) :
    ∃ a ∈ A, ∃ P : PathVec G 6, P.f 0 = a ∧ ∀ i, P.f i ∈ C
  ```
  i.e. a spanning path of the 7-fibre whose head is an anchor, under
  `deg_C(v) + [v ∈ A] ≥ 4` (all non-anchors have internal degree `≥ 4`).
  (The naive anchored-pair lemma `P7` is FALSE — `K_{3,4}` family — so only this
  one-endpoint form is available; it is the exact `P7'` of the session-2 truth data.)
* Part 4: `nc4_P7_last` — the same with the anchor at the **tail** (reverse path).

Honest remaining gap: the 10 unordered cells `{4,7},{4,8},{4,9},{4,10},{5,7},{5,8},{5,9},
{6,7},{6,8},{7,7}` are NOT discharged here.  `nc4_P7` closes the `7`-fibre "other fibre"
role; the rich `7`-fibre (needing `Split_uu/Split_uz/Split_0` roles since `P7` is false),
the disconnected `8`/`9`-fibres (`4+4`, `4+5`) and the `(4,m)` analysis remain.

* Note on `hdeg3_le4`: the copied dichotomies require `#{v ∈ C : deg_C v = 3} ≤ 4`.
  `nc4_P7` avoids that hypothesis: it splits on `#{deg_C = 3} ≤ 4` (dichotomy) vs
  `#{deg_C = 3} ≥ 5` (rotation argument: at most two vertices have degree `≥ 4`, so a
  single path flip at a degree-`≥ 4` endpoint lands on a degree-`3` endpoint).
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Part 1: 7/8-vertex `δ ≥ 3` dichotomy block (copied from the `s = 5` window) -/

private lemma fin6_partition_forced_nc4 :
    ∀ m : Fin 64,
      Nat.testBit m.1 0 = true →
      Nat.testBit m.1 5 = false →
      ((List.finRange 6).countP (fun i => Nat.testBit m.1 i.1)) = 3 →
      ((List.finRange 7).countP (fun t =>
        t.1 == 0 || t.1 == 6 ||
        (if t.1 < 6 then Nat.testBit m.1 t.1 else false) ||
        (if 0 < t.1 then !Nat.testBit m.1 (t.1 - 1) else false))) ≤ 4 →
      ∀ i : Fin 6, Nat.testBit m.1 i.1 = (i.1 == 0 || i.1 == 2 || i.1 == 4) := by
  decide

private lemma induce_deg_eq_inter_nc4 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (u : (C : Set V)) :
    (G.induce (C : Set V)).degree u = (G.neighborFinset u.1 ∩ C).card := by
  let H := G.induce (C : Set V)
  rw [← H.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
  · intro w hw
    exact mem_inter.mpr ⟨(G.mem_neighborFinset u.1 w.1).mpr ((H.mem_neighborFinset u w).mp hw), w.2⟩
  · intro w1 _ w2 _ h; exact Subtype.ext h
  · intro y hy
    exact ⟨⟨y, (mem_inter.mp hy).2⟩, (H.mem_neighborFinset u ⟨y, (mem_inter.mp hy).2⟩).mpr
      ((G.mem_neighborFinset u.1 y).mp (mem_inter.mp hy).1), rfl⟩

private lemma max_path_len_ge6_of_deg3_nc4 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hC7 : 7 ≤ C.card) (hCconn : (G.induce (C : Set V)).Connected)
    (hdegC : ∀ v ∈ C, 3 ≤ (G.neighborFinset v ∩ C).card)
    {k : ℕ} (P : PathVec (G.induce (C : Set V)) k)
    (hmax : ∀ k', PathVec (G.induce (C : Set V)) k' → k' ≤ k) : 6 ≤ k := by
  let H := G.induce (C : Set V)
  have hcardC : Fintype.card (C : Set V) = C.card := Fintype.card_coe C
  have hH_min : ∀ u : (C : Set V), 3 ≤ H.degree u := fun u => by
    rw [induce_deg_eq_inter_nc4]; exact hdegC u.1 u.2
  by_contra hlt; push Not at hlt
  have hk_lt : k + 1 < Fintype.card (C : Set V) := by omega
  obtain ⟨mFin, w, hw, hmadj⟩ := exists_edge_from_path_outside H hCconn P (by omega)
  have hm1 : 1 ≤ mFin.1 := by
    by_contra h0
    have hm0 : mFin = 0 := Fin.ext (by change mFin.1 = 0; omega)
    rw [hm0] at hmadj
    exact max_path_not_adj_outside_start P hmax hw hmadj
  have hmk : mFin.1 < k := by
    by_contra hge
    have hmk_eq : mFin = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
    rw [hmk_eq] at hmadj
    have hrev_hw : w ∉ Set.range P.reverse.f := fun ⟨t, ht⟩ => hw ⟨t.rev, ht⟩
    have hrev_adj : H.Adj (P.reverse.f 0) w := by rw [P.reverse_zero]; exact hmadj
    exact max_path_not_adj_outside_start P.reverse hmax hrev_hw hrev_adj
  have h0_in : ∀ u, H.Adj (P.f 0) u → u ∈ Set.range P.f := fun u hu => by
    by_contra hnot; exact max_path_not_adj_outside_start P hmax hnot hu
  have hk_in : ∀ u, H.Adj (P.f (Fin.last k)) u → u ∈ Set.range P.f := fun u hu => by
    by_contra hnot
    have hrev_not : u ∉ Set.range P.reverse.f := fun ⟨t, ht⟩ => hnot ⟨t.rev, ht⟩
    have hrev_adj : H.Adj (P.reverse.f 0) u := by rw [P.reverse_zero]; exact hu
    exact max_path_not_adj_outside_start P.reverse hmax hrev_not hrev_adj
  have hdeg_sum : k + 1 ≤ H.degree (P.f 0) + H.degree (P.f (Fin.last k)) := by
    have := hH_min (P.f 0); have := hH_min (P.f (Fin.last k)); omega
  obtain ⟨i, h0i, hik⟩ := ore_pigeonhole_on_path H P h0_in hk_in hdeg_sum
  exact max_path_no_ore_swap P hmax hw mFin.2 hmadj i ⟨h0i, hik⟩

private lemma induce_connected_of_le8_deg3_nc4 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hC7 : 7 ≤ C.card) (hC8 : C.card ≤ 8)
    (hdegC : ∀ v ∈ C, 3 ≤ (G.neighborFinset v ∩ C).card)
    (hdeg3_le4 : (C.filter (fun v => (G.neighborFinset v ∩ C).card = 3)).card ≤ 4) :
    (G.induce (C : Set V)).Connected := by
  let H := G.induce (C : Set V)
  haveI : Nonempty (C : Set V) := ⟨⟨(card_pos.mp (by omega : 0 < C.card)).choose,
    (card_pos.mp (by omega : 0 < C.card)).choose_spec⟩⟩
  by_contra hnc
  obtain ⟨u, v, huv⟩ : ∃ u v : (C : Set V), ¬ H.Reachable u v := by
    by_contra hall; push Not at hall; exact hnc (SimpleGraph.Connected.mk hall)
  let Cu : Finset V := C.filter (fun w => ∃ hw : w ∈ C, H.Reachable u ⟨w, hw⟩)
  let Cv : Finset V := C \ Cu
  have huCu : u.1 ∈ Cu := mem_filter.mpr ⟨u.2, u.2, SimpleGraph.Reachable.refl u⟩
  have hvCv : v.1 ∈ Cv := mem_sdiff.mpr ⟨v.2, fun h => huv (mem_filter.mp h).2.choose_spec⟩
  have hcomp_ge4 : ∀ x ∈ C, ∀ Comp : Finset V, Comp ⊆ C → x ∈ Comp →
      (∀ y ∈ G.neighborFinset x ∩ C, y ∈ Comp) → 4 ≤ Comp.card := fun x hxC Comp _ hxComp hclosed => by
    have hsub : insert x (G.neighborFinset x ∩ C) ⊆ Comp := fun t ht => by
      rcases mem_insert.mp ht with rfl | ht'; exact hxComp; exact hclosed t ht'
    have hnx : x ∉ G.neighborFinset x ∩ C := fun h => G.irrefl ((G.mem_neighborFinset x x).mp (mem_inter.mp h).1)
    have := card_le_card hsub; rw [card_insert_of_notMem hnx] at this
    have := hdegC x hxC; omega
  have hCu_ge4 : 4 ≤ Cu.card := hcomp_ge4 u.1 u.2 Cu (filter_subset _ _) huCu fun t ht => by
    have htC := (mem_inter.mp ht).2
    have hut : H.Adj u ⟨t, htC⟩ := (G.mem_neighborFinset u.1 t).mp (mem_inter.mp ht).1
    exact mem_filter.mpr ⟨htC, htC, hut.reachable⟩
  have hCv_ge4 : 4 ≤ Cv.card := hcomp_ge4 v.1 v.2 Cv sdiff_subset hvCv fun t ht => by
    have htC := (mem_inter.mp ht).2
    have hvt : H.Adj v ⟨t, htC⟩ := (G.mem_neighborFinset v.1 t).mp (mem_inter.mp ht).1
    exact mem_sdiff.mpr ⟨htC, fun h => huv ((mem_filter.mp h).2.choose_spec.trans hvt.symm.reachable)⟩
  have hdj : Disjoint Cu Cv := Finset.disjoint_left.mpr fun w h1 h2 => (mem_sdiff.mp h2).2 h1
  have hCu_4 : Cu.card = 4 := by
    have := card_le_card (union_subset (filter_subset _ _) sdiff_subset : Cu ∪ Cv ⊆ C)
    rw [card_union_of_disjoint hdj] at this; omega
  have hCv_4 : Cv.card = 4 := by
    have := card_le_card (union_subset (filter_subset _ _) sdiff_subset : Cu ∪ Cv ⊆ C)
    rw [card_union_of_disjoint hdj] at this; omega
  have hCu_deg3 : ∀ x ∈ Cu, (G.neighborFinset x ∩ C).card = 3 := fun x hx => by
    have hxC : x ∈ C := (mem_filter.mp hx).1
    have hsub : G.neighborFinset x ∩ C ⊆ Cu.erase x := fun t ht => by
      have htC := (mem_inter.mp ht).2
      have hxt : H.Adj ⟨x, hxC⟩ ⟨t, htC⟩ := (G.mem_neighborFinset x t).mp (mem_inter.mp ht).1
      exact mem_erase.mpr ⟨(G.ne_of_adj (show G.Adj x t from hxt)).symm, mem_filter.mpr ⟨htC, htC, (mem_filter.mp hx).2.choose_spec.trans hxt.reachable⟩⟩
    have := card_le_card hsub; rw [card_erase_of_mem hx, hCu_4] at this
    have := hdegC x hxC; omega
  have hCv_deg3 : ∀ x ∈ Cv, (G.neighborFinset x ∩ C).card = 3 := fun x hx => by
    have hxC : x ∈ C := (mem_sdiff.mp hx).1
    have hsub : G.neighborFinset x ∩ C ⊆ Cv.erase x := fun t ht => by
      have htC := (mem_inter.mp ht).2
      have hxt : H.Adj ⟨x, hxC⟩ ⟨t, htC⟩ := (G.mem_neighborFinset x t).mp (mem_inter.mp ht).1
      exact mem_erase.mpr ⟨(G.ne_of_adj (show G.Adj x t from hxt)).symm, mem_sdiff.mpr ⟨htC, fun h => (mem_sdiff.mp hx).2
        (mem_filter.mpr ⟨hxC, hxC, (mem_filter.mp h).2.choose_spec.trans hxt.symm.reachable⟩)⟩⟩
    have := card_le_card hsub; rw [card_erase_of_mem hx, hCv_4] at this
    have := hdegC x hxC; omega
  have hsub8 : Cu ∪ Cv ⊆ C.filter (fun w => (G.neighborFinset w ∩ C).card = 3) := fun w hw => by
    rcases mem_union.mp hw with h1 | h2
    · exact mem_filter.mpr ⟨(mem_filter.mp h1).1, hCu_deg3 w h1⟩
    · exact mem_filter.mpr ⟨(mem_sdiff.mp h2).1, hCv_deg3 w h2⟩
  have := card_le_card hsub8; rw [card_union_of_disjoint hdj] at this; omega

private lemma pathVec_flip_left_nc4 {W : Type*} {k : ℕ} {H : SimpleGraph W} (P : PathVec H k) (a : Fin k)
    (hadj : H.Adj (P.f 0) (P.f a.succ)) :
    ∃ Q : PathVec H k, Q.f 0 = P.f a.castSucc ∧ Q.f (Fin.last k) = P.f (Fin.last k) ∧ ∀ i, Q.f i ∈ Set.range P.f := by
  let g : Fin (k + 1) → W := fun t =>
    if h : t.1 ≤ a.1 then P.f ⟨a.1 - t.1, by omega⟩ else P.f t
  have ginj : Function.Injective g := by
    intro x y hxy; dsimp only [g] at hxy; split_ifs at hxy with hx hy hy
    · have := congrArg Fin.val (P.inj hxy); dsimp at this; exact Fin.ext (by omega)
    · have := congrArg Fin.val (P.inj hxy); dsimp at this; omega
    · have := congrArg Fin.val (P.inj hxy); dsimp at this; omega
    · exact P.inj hxy
  have gadj : ∀ t : Fin k, H.Adj (g t.castSucc) (g t.succ) := fun t => by
    dsimp only [g]; simp only [Fin.val_castSucc, Fin.val_succ]
    by_cases ht : t.1 < a.1
    · rw [dif_pos (by omega), dif_pos (by omega)]
      have h1 := P.adj ⟨a.1 - (t.1 + 1), by omega⟩
      convert h1.symm using 2 <;> (apply Fin.ext; simp <;> omega)
    · by_cases hta : t.1 = a.1
      · rw [dif_pos (by omega), dif_neg (by omega)]
        convert hadj using 2 <;> (apply Fin.ext; simp [hta] <;> omega)
      · rw [dif_neg (by omega), dif_neg (by omega)]; exact P.adj t
  refine ⟨⟨g, ginj, gadj⟩, ?_, ?_, fun i => by dsimp only [g]; split_ifs; exact ⟨_, rfl⟩; exact ⟨_, rfl⟩⟩
  · dsimp only [g]; simp [Fin.castSucc]
    exact congrArg P.f (Fin.ext (by simp))
  · dsimp only [g]; rw [dif_neg (by simp [Fin.last] <;> omega)]

private lemma pathVec_flip_right_nc4 {W : Type*} {k : ℕ} {H : SimpleGraph W} (P : PathVec H k) (b : Fin k)
    (hadj : H.Adj (P.f b.castSucc) (P.f (Fin.last k))) :
    ∃ Q : PathVec H k, Q.f 0 = P.f 0 ∧ Q.f (Fin.last k) = P.f b.succ ∧ ∀ i, Q.f i ∈ Set.range P.f := by
  let g : Fin (k + 1) → W := fun t =>
    if h : t.1 ≤ b.1 then P.f t else P.f ⟨k + b.1 + 1 - t.1, by omega⟩
  have ginj : Function.Injective g := by
    intro x y hxy; dsimp only [g] at hxy; split_ifs at hxy with hx hy hy
    · exact P.inj hxy
    · have := congrArg Fin.val (P.inj hxy); dsimp at this; omega
    · have := congrArg Fin.val (P.inj hxy); dsimp at this; omega
    · have := congrArg Fin.val (P.inj hxy); dsimp at this; exact Fin.ext (by omega)
  have gadj : ∀ t : Fin k, H.Adj (g t.castSucc) (g t.succ) := fun t => by
    dsimp only [g]; simp only [Fin.val_castSucc, Fin.val_succ]
    by_cases ht : t.1 < b.1
    · rw [dif_pos (by omega), dif_pos (by omega)]; exact P.adj t
    · by_cases htb : t.1 = b.1
      · rw [dif_pos (by omega), dif_neg (by omega)]
        convert hadj using 2 <;> (apply Fin.ext; simp [Fin.last, htb] <;> omega)
      · rw [dif_neg (by omega), dif_neg (by omega)]
        have h1 := P.adj ⟨k + b.1 + 1 - (t.1 + 1), by omega⟩
        convert h1.symm using 2 <;> (apply Fin.ext; simp <;> omega)
  refine ⟨⟨g, ginj, gadj⟩, ?_, ?_, fun i => by dsimp only [g]; split_ifs; exact ⟨_, rfl⟩; exact ⟨_, rfl⟩⟩
  · dsimp only [g]; simp
  · dsimp only [g]; rw [dif_neg (by simp [Fin.last] <;> omega)]
    exact congrArg P.f (Fin.ext (by simp [Fin.last] <;> omega))

private def cycleVec_of_path_close_nc4 {W : Type*} {H : SimpleGraph W} {k : ℕ} (hk : 2 ≤ k) (P : PathVec H k)
    (i : Fin k) (h0i : H.Adj (P.f 0) (P.f i.succ)) (hik : H.Adj (P.f i.castSucc) (P.f (Fin.last k))) :
    CycleVec H (k + 1) := by
  let c : Fin (k + 1) → W := fun t =>
    if h : t.1 ≤ i.1 then P.f ⟨i.1 - t.1, by omega⟩ else P.f t
  have hcinj : Function.Injective c := by
    intro a b hab; dsimp only [c] at hab; split_ifs at hab with ha hb hb
    · have := congrArg Fin.val (P.inj hab); dsimp at this; exact Fin.ext (by omega)
    · have := congrArg Fin.val (P.inj hab); dsimp at this; omega
    · have := congrArg Fin.val (P.inj hab); dsimp at this; omega
    · exact P.inj hab
  have hcadj : ∀ t : Fin (k + 1), H.Adj (c t) (c ⟨(t.1 + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩) := fun t => by
    by_cases ht : t.1 < i.1
    · have hmod : (t.1 + 1) % (k + 1) = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
      dsimp only [c]; rw [dif_pos (by omega), dif_pos (by rw [hmod]; omega)]
      have := P.adj ⟨i.1 - (t.1 + 1), by omega⟩
      convert this.symm using 2 <;> (apply Fin.ext; simp [hmod] <;> omega)
    · by_cases hti : t.1 = i.1
      · have hmod : (t.1 + 1) % (k + 1) = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
        dsimp only [c]; rw [dif_pos (by omega), dif_neg (by rw [hmod]; omega)]
        have hz : (⟨i.1 - t.1, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext (by simp <;> omega)
        have hs : (⟨(t.1 + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = i.succ := Fin.ext (by simp [hmod, hti])
        rw [hz, hs]; exact h0i
      · by_cases htk : t.1 < k
        · have hmod : (t.1 + 1) % (k + 1) = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
          dsimp only [c]; rw [dif_neg (by omega), dif_neg (by rw [hmod]; omega)]
          have := P.adj ⟨t.1, htk⟩
          convert this using 2 <;> exact Fin.ext (by simp [hmod])
        · have htk_eq : t.1 = k := by omega
          have hmod : (t.1 + 1) % (k + 1) = 0 := by rw [htk_eq, Nat.mod_self]
          dsimp only [c]; rw [dif_neg (by omega), dif_pos (by rw [hmod]; omega)]
          convert hik.symm using 2 <;> (apply Fin.ext; simp [Fin.last, htk_eq, hmod] <;> omega)
  exact ⟨by omega, c, hcinj, hcadj⟩

private def cycleVec_of_path_ends_nc4 {W : Type*} {H : SimpleGraph W} {k : ℕ} (hk : 2 ≤ k) (P : PathVec H k)
    (h0k : H.Adj (P.f 0) (P.f (Fin.last k))) : CycleVec H (k + 1) :=
  ⟨by omega, P.f, P.inj, fun t => by
    by_cases htk : t.1 < k
    · have hmod : (t.1 + 1) % (k + 1) = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
      convert P.adj ⟨t.1, htk⟩ using 2 <;> (apply Fin.ext; simp [hmod, Fin.succ])
    · have htk_eq : t.1 = k := by omega
      have hmod : (t.1 + 1) % (k + 1) = 0 := by rw [htk_eq, Nat.mod_self]
      convert h0k.symm using 2 <;> (apply Fin.ext; simp [Fin.last, htk_eq, hmod] <;> omega)⟩

private lemma bool4_forced_nc4 :
    ∀ b1 b2 b3 b4 : Bool,
      ((if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0) + (if b4 then 1 else 0) + 1 = 3) →
      (1 + (if b1 then 1 else 0) + (if b2 || !b1 then 1 else 0) + (if b3 || !b2 then 1 else 0) +
        (if b4 || !b3 then 1 else 0) + (if !b4 then 1 else 0) + 1 ≤ 4) →
      b1 = false ∧ b2 = true ∧ b3 = false ∧ b4 = true := by
  decide

private lemma seven_path_forced_n0_nc4 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hC7 : 7 ≤ C.card)
    (hdegC : ∀ v ∈ C, 3 ≤ (G.neighborFinset v ∩ C).card)
    (hdeg3_le4 : (C.filter (fun v => (G.neighborFinset v ∩ C).card = 3)).card ≤ 4)
    (hno_cyc7 : ¬ Nonempty (CycleVec (G.induce (C : Set V)) 7))
    (P : PathVec (G.induce (C : Set V)) 6)
    (hmax : ∀ k', PathVec (G.induce (C : Set V)) k' → k' ≤ 6) :
    (G.induce (C : Set V)).degree (P.f 0) = 3 ∧
    (G.induce (C : Set V)).degree (P.f (Fin.last 6)) = 3 ∧
    (∀ i : Fin 6, (G.induce (C : Set V)).Adj (P.f 0) (P.f i.succ) ↔ (i.1 = 0 ∨ i.1 = 2 ∨ i.1 = 4)) ∧
    (∀ i : Fin 6, (G.induce (C : Set V)).Adj (P.f i.castSucc) (P.f (Fin.last 6)) ↔ (i.1 = 1 ∨ i.1 = 3 ∨ i.1 = 5)) := by
  let H := G.induce (C : Set V)
  have hH_min : ∀ u : (C : Set V), 3 ≤ H.degree u := fun u => by
    rw [induce_deg_eq_inter_nc4]; exact hdegC u.1 u.2
  have hdeg3_H : ∀ (Q : PathVec H 6), H.degree (Q.f 0) = 3 ∧ H.degree (Q.f (Fin.last 6)) = 3 := fun Q => by
    have h0_in : ∀ u, H.Adj (Q.f 0) u → u ∈ Set.range Q.f := fun u hu => by
      by_contra hnot; exact max_path_not_adj_outside_start Q hmax hnot hu
    have h6_in : ∀ u, H.Adj (Q.f (Fin.last 6)) u → u ∈ Set.range Q.f := fun u hu => by
      by_contra hnot
      have hrev_not : u ∉ Set.range Q.reverse.f := fun ⟨t, ht⟩ => hnot ⟨t.rev, ht⟩
      have hrev_adj : H.Adj (Q.reverse.f 0) u := by rw [Q.reverse_zero]; exact hu
      exact max_path_not_adj_outside_start Q.reverse hmax hrev_not hrev_adj
    have hsum_le6 : H.degree (Q.f 0) + H.degree (Q.f (Fin.last 6)) ≤ 6 := by
      by_contra hgt
      obtain ⟨i, h0i, hik⟩ := ore_pigeonhole_on_path H Q h0_in h6_in (by omega)
      exact hno_cyc7 ⟨cycleVec_of_path_close_nc4 (by omega) Q i h0i hik⟩
    have h0 := hH_min (Q.f 0); have h6 := hH_min (Q.f (Fin.last 6)); omega
  let N0 : Finset (Fin 6) := Finset.univ.filter (fun i => H.Adj (P.f 0) (P.f i.succ))
  let M6 : Finset (Fin 6) := Finset.univ.filter (fun i => H.Adj (P.f i.castSucc) (P.f (Fin.last 6)))
  have hP_deg3 := hdeg3_H P
  have h0_in_P : ∀ u, H.Adj (P.f 0) u → u ∈ Set.range P.f := fun u hu => by
    by_contra hnot; exact max_path_not_adj_outside_start P hmax hnot hu
  have h6_in_P : ∀ u, H.Adj (P.f (Fin.last 6)) u → u ∈ Set.range P.f := fun u hu => by
    by_contra hnot
    have hrev_not : u ∉ Set.range P.reverse.f := fun ⟨t, ht⟩ => hnot ⟨t.rev, ht⟩
    have hrev_adj : H.Adj (P.reverse.f 0) u := by rw [P.reverse_zero]; exact hu
    exact max_path_not_adj_outside_start P.reverse hmax hrev_not hrev_adj
  have hN0_card : N0.card = 3 := by
    have hsub : N0.image (fun i : Fin 6 => P.f i.succ) ⊆ H.neighborFinset (P.f 0) := fun u hu => by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hu; exact (H.mem_neighborFinset _ _).mpr (mem_filter.mp hi).2
    have h1 := card_le_card hsub
    rw [card_image_of_injective _ (fun a b h => Fin.succ_injective _ (P.inj h)), H.card_neighborFinset_eq_degree, hP_deg3.1] at h1
    have hsub2 : H.neighborFinset (P.f 0) ⊆ N0.image (fun i : Fin 6 => P.f i.succ) := fun u hu => by
      have huadj := (H.mem_neighborFinset _ _).mp hu
      obtain ⟨j, rfl⟩ := h0_in_P u huadj
      have hj0 : j.1 ≠ 0 := fun h => huadj.ne (congrArg P.f (Fin.ext (by simp [h])))
      refine mem_image.mpr ⟨⟨j.1 - 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · have : (⟨j.1 - 1, by omega⟩ : Fin 6).succ = j := Fin.ext (by simp; omega)
        rwa [this]
      · exact congrArg P.f (Fin.ext (by simp; omega))
    have h2 := card_le_card hsub2
    rw [card_image_of_injective _ (fun a b h => Fin.succ_injective _ (P.inj h)), H.card_neighborFinset_eq_degree, hP_deg3.1] at h2
    omega
  have hM6_card : M6.card = 3 := by
    have hsub : M6.image (fun i : Fin 6 => P.f i.castSucc) ⊆ H.neighborFinset (P.f (Fin.last 6)) := fun u hu => by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hu; exact (H.mem_neighborFinset _ _).mpr (mem_filter.mp hi).2.symm
    have h1 := card_le_card hsub
    rw [card_image_of_injective _ (fun a b h => Fin.castSucc_injective _ (P.inj h)), H.card_neighborFinset_eq_degree, hP_deg3.2] at h1
    have hsub2 : H.neighborFinset (P.f (Fin.last 6)) ⊆ M6.image (fun i : Fin 6 => P.f i.castSucc) := fun u hu => by
      have huadj := (H.mem_neighborFinset _ _).mp hu
      obtain ⟨j, rfl⟩ := h6_in_P u huadj
      have hj6 : j.1 ≠ 6 := fun h => huadj.ne (congrArg P.f (Fin.ext (by simp [Fin.last, h])))
      refine mem_image.mpr ⟨⟨j.1, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      exact huadj.symm
    have h2 := card_le_card hsub2
    rw [card_image_of_injective _ (fun a b h => Fin.castSucc_injective _ (P.inj h)), H.card_neighborFinset_eq_degree, hP_deg3.2] at h2
    omega
  have hdisj_NM : Disjoint N0 M6 := Finset.disjoint_left.mpr fun i h1 h2 =>
    hno_cyc7 ⟨cycleVec_of_path_close_nc4 (by omega) P i (mem_filter.mp h1).2 (mem_filter.mp h2).2⟩
  have hM6_compl : M6 = Finset.univ \ N0 := by
    refine eq_of_subset_of_card_le (fun i hi => mem_sdiff.mpr ⟨mem_univ i, fun h => (Finset.disjoint_left.mp hdisj_NM) h hi⟩) ?_
    rw [card_sdiff, inter_eq_left.mpr (subset_univ _), card_univ, Fintype.card_fin]; omega
  have h0_in_N0 : (0 : Fin 6) ∈ N0 := mem_filter.mpr ⟨mem_univ _, P.adj 0⟩
  have h5_in_M6 : (5 : Fin 6) ∈ M6 := mem_filter.mpr ⟨mem_univ _, by
    have := P.adj 5; convert this using 2; exact Fin.ext (by simp [Fin.last])⟩
  have h5_not_N0 : (5 : Fin 6) ∉ N0 := fun h => (Finset.disjoint_left.mp hdisj_NM) h h5_in_M6
  have ha_deg3 : ∀ a ∈ N0, H.degree (P.f a.castSucc) = 3 := fun a ha => by
    obtain ⟨Q, hQ0, _, _⟩ := pathVec_flip_left_nc4 P a (mem_filter.mp ha).2
    have h := hdeg3_H Q
    rw [hQ0] at h; exact h.1
  have hb_deg3 : ∀ b ∈ M6, H.degree (P.f b.succ) = 3 := fun b hb => by
    obtain ⟨Q, _, hQ6, _⟩ := pathVec_flip_right_nc4 P b (mem_filter.mp hb).2
    have h := hdeg3_H Q
    rw [hQ6] at h; exact h.2
  let b1 : Bool := decide ((1 : Fin 6) ∈ N0)
  let b2 : Bool := decide ((2 : Fin 6) ∈ N0)
  let b3 : Bool := decide ((3 : Fin 6) ∈ N0)
  let b4 : Bool := decide ((4 : Fin 6) ∈ N0)
  have hN0_sum : (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0) + (if b4 then 1 else 0) + 1 = 3 := by
    have hsplit : N0.card = ∑ i : Fin 6, if i ∈ N0 then 1 else 0 := by rw [← card_filter]; simp [filter_mem_eq_inter]
    rw [Fin.sum_univ_six] at hsplit
    have h0' : (0 : Fin 6) ∈ N0 := h0_in_N0
    have h5' : (5 : Fin 6) ∉ N0 := h5_not_N0
    simp only [h0', h5', ↓reduceIte] at hsplit
    dsimp only [b1, b2, b3, b4]
    simp only [decide_eq_true_eq]
    omega
  have hdeg3_count : 1 + (if b1 then 1 else 0) + (if b2 || !b1 then 1 else 0) + (if b3 || !b2 then 1 else 0) +
      (if b4 || !b3 then 1 else 0) + (if !b4 then 1 else 0) + 1 ≤ 4 := by
    let D3 : Finset (Fin 7) := Finset.univ.filter (fun t => H.degree (P.f t) = 3)
    have hD3_le4 : D3.card ≤ 4 := by
      have hsub : D3.image (fun t => (P.f t).1) ⊆ C.filter (fun v => (G.neighborFinset v ∩ C).card = 3) := fun v hv => by
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hv
        refine mem_filter.mpr ⟨(P.f t).2, ?_⟩
        rw [← induce_deg_eq_inter_nc4]; exact (mem_filter.mp ht).2
      have h1 := card_le_card hsub
      rw [card_image_of_injective _ (fun a b h => P.inj (Subtype.ext h))] at h1
      omega
    have hD3_mem : ∀ t : Fin 7, (if t ∈ D3 then 1 else 0) = 1 → t ∈ D3 := fun t h => by split_ifs at h with ht; exact ht
    have h0D : (0 : Fin 7) ∈ D3 := mem_filter.mpr ⟨mem_univ _, hP_deg3.1⟩
    have h6D : (6 : Fin 7) ∈ D3 := mem_filter.mpr ⟨mem_univ _, hP_deg3.2⟩
    have h1D : (b1 = true) → (1 : Fin 7) ∈ D3 := fun h => mem_filter.mpr ⟨mem_univ _, ha_deg3 1 (of_decide_eq_true h)⟩
    have h2D : (b2 || !b1) = true → (2 : Fin 7) ∈ D3 := fun h => by
      rcases Bool.or_eq_true _ _ |>.mp h with h2 | hb1
      · exact mem_filter.mpr ⟨mem_univ _, ha_deg3 2 (of_decide_eq_true h2)⟩
      · have h1m : (1 : Fin 6) ∈ M6 := hM6_compl ▸ mem_sdiff.mpr ⟨mem_univ _, fun h' => by simp [b1, h'] at hb1⟩
        exact mem_filter.mpr ⟨mem_univ _, hb_deg3 1 h1m⟩
    have h3D : (b3 || !b2) = true → (3 : Fin 7) ∈ D3 := fun h => by
      rcases Bool.or_eq_true _ _ |>.mp h with h3 | hb2
      · exact mem_filter.mpr ⟨mem_univ _, ha_deg3 3 (of_decide_eq_true h3)⟩
      · have h2m : (2 : Fin 6) ∈ M6 := hM6_compl ▸ mem_sdiff.mpr ⟨mem_univ _, fun h' => by simp [b2, h'] at hb2⟩
        exact mem_filter.mpr ⟨mem_univ _, hb_deg3 2 h2m⟩
    have h4D : (b4 || !b3) = true → (4 : Fin 7) ∈ D3 := fun h => by
      rcases Bool.or_eq_true _ _ |>.mp h with h4 | hb3
      · exact mem_filter.mpr ⟨mem_univ _, ha_deg3 4 (of_decide_eq_true h4)⟩
      · have h3m : (3 : Fin 6) ∈ M6 := hM6_compl ▸ mem_sdiff.mpr ⟨mem_univ _, fun h' => by simp [b3, h'] at hb3⟩
        exact mem_filter.mpr ⟨mem_univ _, hb_deg3 3 h3m⟩
    have h5D : (!b4) = true → (5 : Fin 7) ∈ D3 := fun h => by
      have h4m : (4 : Fin 6) ∈ M6 := hM6_compl ▸ mem_sdiff.mpr ⟨mem_univ _, fun h' => by simp [b4, h'] at h⟩
      exact mem_filter.mpr ⟨mem_univ _, hb_deg3 4 h4m⟩
    have hsum7 : D3.card = ∑ t : Fin 7, if t ∈ D3 then 1 else 0 := by rw [← card_filter]; simp [filter_mem_eq_inter]
    rw [Fin.sum_univ_seven] at hsum7
    have c0 : 1 ≤ if (0 : Fin 7) ∈ D3 then 1 else 0 := by simp [h0D]
    have c6 : 1 ≤ if (6 : Fin 7) ∈ D3 then 1 else 0 := by simp [h6D]
    have c1 : (if b1 then 1 else 0) ≤ if (1 : Fin 7) ∈ D3 then 1 else 0 := by cases hb : b1; simp; simp [h1D hb]
    have c2 : (if b2 || !b1 then 1 else 0) ≤ if (2 : Fin 7) ∈ D3 then 1 else 0 := by cases hb : b2 || !b1; simp; simp [h2D hb]
    have c3 : (if b3 || !b2 then 1 else 0) ≤ if (3 : Fin 7) ∈ D3 then 1 else 0 := by cases hb : b3 || !b2; simp; simp [h3D hb]
    have c4 : (if b4 || !b3 then 1 else 0) ≤ if (4 : Fin 7) ∈ D3 then 1 else 0 := by cases hb : b4 || !b3; simp; simp [h4D hb]
    have c5 : (if !b4 then 1 else 0) ≤ if (5 : Fin 7) ∈ D3 then 1 else 0 := by cases hb : !b4; simp; simp [h5D hb]
    omega
  obtain ⟨hb1, hb2, hb3, hb4⟩ := bool4_forced_nc4 b1 b2 b3 b4 hN0_sum hdeg3_count
  have hN0_iff : ∀ i : Fin 6, H.Adj (P.f 0) (P.f i.succ) ↔ (i.1 = 0 ∨ i.1 = 2 ∨ i.1 = 4) := fun i => by
    fin_cases i
    · exact iff_of_true (mem_filter.mp h0_in_N0).2 (Or.inl rfl)
    · exact iff_of_false (fun h => by have : b1 = true := decide_eq_true (mem_filter.mpr ⟨mem_univ _, h⟩); rw [hb1] at this; contradiction) (by decide)
    · exact iff_of_true (mem_filter.mp (of_decide_eq_true hb2)).2 (Or.inr (Or.inl rfl))
    · exact iff_of_false (fun h => by have : b3 = true := decide_eq_true (mem_filter.mpr ⟨mem_univ _, h⟩); rw [hb3] at this; contradiction) (by decide)
    · exact iff_of_true (mem_filter.mp (of_decide_eq_true hb4)).2 (Or.inr (Or.inr rfl))
    · exact iff_of_false (fun h => h5_not_N0 (mem_filter.mpr ⟨mem_univ _, h⟩)) (by decide)
  refine ⟨hP_deg3.1, hP_deg3.2, hN0_iff, fun i => ?_⟩
  have hM6_iff : i ∈ M6 ↔ i ∉ N0 := by rw [hM6_compl, mem_sdiff]; simp
  rw [show H.Adj (P.f i.castSucc) (P.f (Fin.last 6)) ↔ i ∈ M6 from by simp [M6], hM6_iff]
  have hmem : i ∈ N0 ↔ H.Adj (P.f 0) (P.f i.succ) := by simp [N0]
  rw [hmem, hN0_iff i]
  omega

/-! ## Section 2: `k_mid` (`2 ≤ S.card ≤ 3`, `4 ≤ Δ ≤ 7`) -/

private lemma seven_vert_deg3_dichotomy_nc4 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hC7 : C.card = 7)
    (hdegC : ∀ v ∈ C, 3 ≤ (G.neighborFinset v ∩ C).card)
    (hdeg3_le4 : (C.filter (fun v => (G.neighborFinset v ∩ C).card = 3)).card ≤ 4) :
    Nonempty (CycleVec (G.induce (C : Set V)) 7) ∨
    ∃ x0 y0 : V, x0 ∈ C ∧ y0 ∈ C ∧ x0 ≠ y0 ∧
      (G.neighborFinset x0 ∩ C).card = 3 ∧
      IsConnectedSet G ({x0, y0} : Finset V) ∧
      ∀ v ∈ C, v ∈ ({x0, y0} : Finset V) ∨ G.Adj x0 v ∨ G.Adj y0 v := by
  classical
  let H := G.induce (C : Set V)
  have hcardC : Fintype.card (C : Set V) = 7 := (Fintype.card_coe C).trans hC7
  have hCconn : H.Connected := induce_connected_of_le8_deg3_nc4 G C (by omega) (by omega) hdegC hdeg3_le4
  by_cases hcyc : Nonempty (CycleVec H 7)
  · exact Or.inl hcyc
  · right
    haveI : Nonempty (C : Set V) := by
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
      exact ⟨⟨x, hx⟩⟩
    obtain ⟨k, P, hmax⟩ := exists_max_pathVec H
    have hk_ge6 : 6 ≤ k := max_path_len_ge6_of_deg3_nc4 G C (by omega) hCconn hdegC P hmax
    have hk_le6 : k ≤ 6 := by
      have h1 := Fintype.card_le_of_injective P.f P.inj
      rw [Fintype.card_fin, hcardC] at h1; omega
    have hk_eq6 : k = 6 := by omega
    subst hk_eq6
    have hforced := seven_path_forced_n0_nc4 G C (by omega) hdegC hdeg3_le4 hcyc P hmax
    have h0_deg3 : (G.neighborFinset (P.f 0).1 ∩ C).card = 3 := by
      rw [← induce_deg_eq_inter_nc4]; exact hforced.1
    have h01 : H.Adj (P.f 0) (P.f 1) := (hforced.2.2.1 0).mpr (Or.inl rfl)
    have h03 : H.Adj (P.f 0) (P.f 3) := (hforced.2.2.1 2).mpr (Or.inr (Or.inl rfl))
    have h05 : H.Adj (P.f 0) (P.f 5) := (hforced.2.2.1 4).mpr (Or.inr (Or.inr rfl))
    have h16 : H.Adj (P.f 1) (P.f 6) := (hforced.2.2.2 1).mpr (Or.inl rfl)
    have h36 : H.Adj (P.f 3) (P.f 6) := (hforced.2.2.2 3).mpr (Or.inr (Or.inl rfl))
    have h56 : H.Adj (P.f 5) (P.f 6) := (hforced.2.2.2 5).mpr (Or.inr (Or.inr rfl))
    have h12 : H.Adj (P.f 1) (P.f 2) := P.adj 1
    have h23 : H.Adj (P.f 2) (P.f 3) := P.adj 2
    have h34 : H.Adj (P.f 3) (P.f 4) := P.adj 3
    have h45 : H.Adj (P.f 4) (P.f 5) := P.adj 4
    -- `P.f 2` cannot hit `P.f 4` (else `[0, 1, 2, 4, 5, 6, 3]` is a 7-cycle), nor `0` or `6`.
    have h24 : ¬ H.Adj (P.f 2) (P.f 4) := fun h => by
      let c : Fin 7 → (C : Set V) := ![P.f 0, P.f 1, P.f 2, P.f 4, P.f 5, P.f 6, P.f 3]
      have hc_inj : Function.Injective c := fun a b hab => by
        fin_cases a <;> fin_cases b <;> dsimp [c] at hab <;> try rfl
        all_goals (exfalso; have := congrArg Fin.val (P.inj hab); simp at this)
      have hc_adj : ∀ t : Fin 7, H.Adj (c t) (c ⟨(t.1 + 1) % 7, Nat.mod_lt _ (by omega)⟩) := fun t => by
        fin_cases t <;> simp [c]
        · exact h01
        · exact h12
        · exact h
        · exact h45
        · exact h56
        · exact h36.symm
        · exact h03.symm
      exact hcyc ⟨⟨by omega, c, hc_inj, hc_adj⟩⟩
    have h02 : ¬ H.Adj (P.f 0) (P.f 2) := fun h => (hforced.2.2.1 1).mp h |>.elim (by simp) (by simp)
    have h04 : ¬ H.Adj (P.f 0) (P.f 4) := fun h => (hforced.2.2.1 3).mp h |>.elim (by simp) (by simp)
    have h26 : ¬ H.Adj (P.f 2) (P.f 6) := fun h => (hforced.2.2.2 2).mp h |>.elim (by simp) (by simp)
    have h46 : ¬ H.Adj (P.f 4) (P.f 6) := fun h => (hforced.2.2.2 4).mp h |>.elim (by simp) (by simp)
    have h2_sub : H.neighborFinset (P.f 2) ⊆ {P.f 1, P.f 3, P.f 5} := fun u hu => by
      have hadj := (H.mem_neighborFinset _ _).mp hu
      have hsurj : Function.Surjective P.f := (Fintype.bijective_iff_injective_and_card P.f).mpr
        ⟨P.inj, by rw [Fintype.card_fin, hcardC]⟩ |>.2
      obtain ⟨j, rfl⟩ := hsurj u
      fin_cases j
      · exact absurd hadj.symm h02
      · simp
      · exact absurd hadj H.irrefl
      · simp
      · exact absurd hadj h24
      · simp
      · exact absurd hadj h26
    have h25 : H.Adj (P.f 2) (P.f 5) := by
      by_contra hno
      have hsub : H.neighborFinset (P.f 2) ⊆ {P.f 1, P.f 3} := fun u hu => by
        rcases mem_insert.mp (h2_sub hu) with rfl | hu'
        · exact mem_insert_self _ _
        · rcases mem_insert.mp hu' with rfl | hu''
          · exact mem_insert_of_mem (mem_singleton_self _)
          · exact absurd (mem_singleton.mp hu'' ▸ (H.mem_neighborFinset _ _).mp hu) hno
      have h1 := card_le_card hsub
      have h2 := card_le_two (a := P.f 1) (b := P.f 3)
      have h3 := hdegC (P.f 2).1 (P.f 2).2; rw [← induce_deg_eq_inter_nc4, ← H.card_neighborFinset_eq_degree] at h3
      omega
    have h4_sub : H.neighborFinset (P.f 4) ⊆ {P.f 1, P.f 3, P.f 5} := fun u hu => by
      have hadj := (H.mem_neighborFinset _ _).mp hu
      have hsurj : Function.Surjective P.f := (Fintype.bijective_iff_injective_and_card P.f).mpr
        ⟨P.inj, by rw [Fintype.card_fin, hcardC]⟩ |>.2
      obtain ⟨j, rfl⟩ := hsurj u
      fin_cases j
      · exact absurd hadj.symm h04
      · simp
      · exact absurd hadj.symm h24
      · simp
      · exact absurd hadj H.irrefl
      · simp
      · exact absurd hadj h46
    have h14 : H.Adj (P.f 4) (P.f 1) := by
      by_contra hno
      have hsub : H.neighborFinset (P.f 4) ⊆ {P.f 3, P.f 5} := fun u hu => by
        rcases mem_insert.mp (h4_sub hu) with rfl | hu'
        · exact absurd ((H.mem_neighborFinset _ _).mp hu) hno
        · exact hu'
      have h1 := card_le_card hsub
      have h2 := card_le_two (a := P.f 3) (b := P.f 5)
      have h3 := hdegC (P.f 4).1 (P.f 4).2; rw [← induce_deg_eq_inter_nc4, ← H.card_neighborFinset_eq_degree] at h3
      omega
    refine ⟨(P.f 0).1, (P.f 1).1, (P.f 0).2, (P.f 1).2, fun h => by
      have := congrArg Fin.val (P.inj (Subtype.ext h)); simp at this, h0_deg3,
      isConnectedSet_pair_s5 G h01, fun v hv => ?_⟩
    have hsurj : Function.Surjective P.f := (Fintype.bijective_iff_injective_and_card P.f).mpr
      ⟨P.inj, by rw [Fintype.card_fin, hcardC]⟩ |>.2
    obtain ⟨j, hj⟩ := hsurj ⟨v, hv⟩
    have hv_eq : v = (P.f j).1 := congrArg Subtype.val hj.symm
    rw [hv_eq]
    fin_cases j
    · exact Or.inl (mem_insert_self _ _)
    · exact Or.inl (mem_insert_of_mem (mem_singleton_self _))
    · exact Or.inr (Or.inr h12)
    · exact Or.inr (Or.inl h03)
    · exact Or.inr (Or.inr h14.symm)
    · exact Or.inr (Or.inl h05)
    · exact Or.inr (Or.inr h16)

/-! ## Part 2: connectivity of a small `δ ≥ 3` set -/

/-- A nonempty set of vertices each having `≥ 3` neighbours inside `C`, closed under
`C`-neighbours, has at least `4` elements. -/
lemma nc4_comp_card_ge4 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C D : Finset V) (hDC : D ⊆ C) (hDne : D.Nonempty)
    (hdegC : ∀ v ∈ C, 3 ≤ (G.neighborFinset v ∩ C).card)
    (hclosed : ∀ x ∈ D, ∀ y ∈ C, G.Adj x y → y ∈ D) :
    4 ≤ D.card := by
  obtain ⟨x, hx⟩ := hDne
  have hxC : x ∈ C := hDC hx
  have hsub : insert x (G.neighborFinset x ∩ C) ⊆ D := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · exact hx
    · exact hclosed x hx t (Finset.mem_inter.mp ht').2
        ((G.mem_neighborFinset x t).mp (Finset.mem_inter.mp ht').1)
  have hnot : x ∉ G.neighborFinset x ∩ C := fun h =>
    G.loopless.irrefl x ((G.mem_neighborFinset x x).mp (Finset.mem_inter.mp h).1)
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot] at h1
  have h2 := hdegC x hxC
  omega

/-- A `≤ 7`-vertex set with internal minimum degree `≥ 3` induces a connected graph. -/
lemma nc4_induce_connected_le7 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hC3 : 3 ≤ C.card) (hC7 : C.card ≤ 7)
    (hdegC : ∀ v ∈ C, 3 ≤ (G.neighborFinset v ∩ C).card) :
    (G.induce (C : Set V)).Connected := by
  classical
  haveI : Nonempty (C : Set V) := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
    exact ⟨⟨x, hx⟩⟩
  refine SimpleGraph.Connected.mk ?_
  intro u v
  by_contra huv
  let D : Finset V := C.filter (fun w => ∃ hw : w ∈ C,
    (G.induce (C : Set V)).Reachable u ⟨w, hw⟩)
  let E : Finset V := C.filter (fun w => ∃ hw : w ∈ C,
    (G.induce (C : Set V)).Reachable v ⟨w, hw⟩)
  have huD : u.1 ∈ D := Finset.mem_filter.mpr ⟨u.2, u.2, SimpleGraph.Reachable.refl u⟩
  have hvE : v.1 ∈ E := Finset.mem_filter.mpr ⟨v.2, v.2, SimpleGraph.Reachable.refl v⟩
  have hDc : ∀ x ∈ D, ∀ y ∈ C, G.Adj x y → y ∈ D := by
    intro x hx y hyC hxy
    rcases Finset.mem_filter.mp hx with ⟨hxC, hw, hr⟩
    refine Finset.mem_filter.mpr ⟨hyC, hyC, ?_⟩
    have hadj : (G.induce (C : Set V)).Adj ⟨x, hxC⟩ ⟨y, hyC⟩ := hxy
    exact hr.trans hadj.reachable
  have hEc : ∀ x ∈ E, ∀ y ∈ C, G.Adj x y → y ∈ E := by
    intro x hx y hyC hxy
    rcases Finset.mem_filter.mp hx with ⟨hxC, hw, hr⟩
    refine Finset.mem_filter.mpr ⟨hyC, hyC, ?_⟩
    have hadj : (G.induce (C : Set V)).Adj ⟨x, hxC⟩ ⟨y, hyC⟩ := hxy
    exact hr.trans hadj.reachable
  have hD4 : 4 ≤ D.card :=
    nc4_comp_card_ge4 G C D (Finset.filter_subset _ _) ⟨u.1, huD⟩ hdegC hDc
  have hE4 : 4 ≤ E.card :=
    nc4_comp_card_ge4 G C E (Finset.filter_subset _ _) ⟨v.1, hvE⟩ hdegC hEc
  have hdisj : Disjoint D E := by
    rw [Finset.disjoint_left]
    intro w hwD hwE
    rcases Finset.mem_filter.mp hwD with ⟨hwC, hw1, hr1⟩
    rcases Finset.mem_filter.mp hwE with ⟨_, hw2, hr2⟩
    have heq : (⟨w, hw1⟩ : (C : Set V)) = ⟨w, hw2⟩ := rfl
    have hreach : (G.induce (C : Set V)).Reachable u v := by
      exact hr1.trans (heq ▸ hr2).symm
    exact huv hreach
  have hsub : D ∪ E ⊆ C :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at hle
  omega

/-- Convert a spanning `induce`-path on `C` into a path in `G`. -/
private lemma nc4_toG {G : SimpleGraph V} (C : Finset V)
    (P : PathVec (G.induce (C : Set V)) 6) :
    ∃ Q : PathVec G 6, ∀ i, Q.f i = (P.f i).1 := by
  refine ⟨⟨fun i => (P.f i).1, fun a b h => P.inj (Subtype.ext h),
    fun t => P.adj t⟩, fun i => rfl⟩

/-! ## Part 3: the `7`-fibre anchored-endpoint lemma `P7'` -/

/-- In a `7`-vertex fibre with internal minimum degree `≥ 3` and **no** Hamiltonian cycle,
every longest path is Hamiltonian and has a degree-`3` head. -/
theorem nc4_seven_noCycle (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V)
    (hC7 : C.card = 7)
    (hdegC : ∀ v ∈ C, 3 ≤ (G.neighborFinset v ∩ C).card)
    (hdeg3_le4 : (C.filter (fun v => (G.neighborFinset v ∩ C).card = 3)).card ≤ 4)
    (hnocyc : ¬ Nonempty (CycleVec (G.induce (C : Set V)) 7)) :
    ∃ P : PathVec (G.induce (C : Set V)) 6,
      (G.induce (C : Set V)).degree (P.f 0) = 3 := by
  classical
  have hcardC : Fintype.card (C : Set V) = 7 := (Fintype.card_coe C).trans hC7
  haveI : Nonempty (C : Set V) := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
    exact ⟨⟨x, hx⟩⟩
  have hCconn : (G.induce (C : Set V)).Connected :=
    induce_connected_of_le8_deg3_nc4 G C (by omega) (by omega) hdegC hdeg3_le4
  obtain ⟨k, P, hmax⟩ := exists_max_pathVec (G.induce (C : Set V))
  have hk_ge6 : 6 ≤ k := max_path_len_ge6_of_deg3_nc4 G C (by omega) hCconn hdegC P hmax
  have hk_le6 : k ≤ 6 := by
    have h1 := Fintype.card_le_of_injective P.f P.inj
    rw [Fintype.card_fin, hcardC] at h1
    omega
  have hk6 : k = 6 := by omega
  subst hk6
  exact ⟨P, (seven_path_forced_n0_nc4 G C (by omega) hdegC hdeg3_le4 hnocyc P hmax).1⟩

/-- **`P7'`** — the `7`-fibre anchored-endpoint lemma: a `7`-vertex fibre with internal
minimum degree `≥ 3`, and anchor set `A` with `deg_C v + [v ∈ A] ≥ 4`, has a spanning path
whose head lies in `A`. -/
theorem nc4_P7 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hC7 : C.card = 7)
    (hdeg : ∀ v ∈ C, 3 ≤ (G.neighborFinset v ∩ C).card)
    (A : Finset V) (hAC : A ⊆ C) (hAne : A.Nonempty)
    (hdegA : ∀ v ∈ C, 4 ≤ (G.neighborFinset v ∩ C).card + (if v ∈ A then 1 else 0)) :
    ∃ a ∈ A, ∃ P : PathVec G 6, P.f 0 = a ∧ ∀ i, P.f i ∈ C := by
  classical
  have hcardC : Fintype.card (C : Set V) = 7 := (Fintype.card_coe C).trans hC7
  have hD3A : ∀ v ∈ C, (G.neighborFinset v ∩ C).card = 3 → v ∈ A := by
    intro v hv h3
    by_contra hAn
    have h := hdegA v hv
    rw [if_neg hAn] at h
    omega
  by_cases h4 : (C.filter (fun v => (G.neighborFinset v ∩ C).card = 3)).card ≤ 4
  · by_cases hcyc : Nonempty (CycleVec (G.induce (C : Set V)) 7)
    · obtain ⟨a, haA⟩ := hAne
      obtain ⟨Cyc⟩ := hcyc
      have hCyc : CycleVec (G.induce (C : Set V)) C.card := hC7.symm ▸ Cyc
      obtain ⟨P, hP0, hPm⟩ := nc2_hamPath_start G C hCyc (by omega) a (hAC haA)
      refine ⟨a, haA, nc3_pathCast (by omega : C.card - 1 = 6) P, ?_,
        fun i => nc3_pathCast_mem (by omega : C.card - 1 = 6) P hPm i⟩
      rw [nc3_pathCast_zero, hP0]
    · obtain ⟨P, hPdeg⟩ := nc4_seven_noCycle G C hC7 hdeg h4 hcyc
      obtain ⟨Q, hQ⟩ := nc4_toG C P
      refine ⟨(P.f 0).1, hD3A _ (P.f 0).2 ?_, Q, ?_, ?_⟩
      · rw [← induce_deg_eq_inter_nc4 G C (P.f 0)]; exact hPdeg
      · rw [hQ 0]
      · intro i; rw [hQ i]; exact (P.f i).2
  · -- `5 ≤ #{v ∈ C : deg_C v = 3}`: rotation argument
    have hD3card : 5 ≤ (C.filter (fun v => (G.neighborFinset v ∩ C).card = 3)).card := by omega
    let T : Finset V := C.filter (fun v => ¬ ((G.neighborFinset v ∩ C).card = 3))
    have hTcard : T.card ≤ 2 := by
      have hunion : C.filter (fun v => (G.neighborFinset v ∩ C).card = 3) ∪ T = C := by
        ext v
        simp only [T, Finset.mem_union, Finset.mem_filter]
        tauto
      have hdisj : Disjoint (C.filter (fun v => (G.neighborFinset v ∩ C).card = 3)) T := by
        rw [Finset.disjoint_left]
        intro v h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have h := Finset.card_union_of_disjoint hdisj
      rw [hunion] at h
      omega
    have hCconn : (G.induce (C : Set V)).Connected :=
      nc4_induce_connected_le7 G C (by omega) (by omega) hdeg
    haveI : Nonempty (C : Set V) := by
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
      exact ⟨⟨x, hx⟩⟩
    obtain ⟨k, P, hmax⟩ := exists_max_pathVec (G.induce (C : Set V))
    have hk_ge6 : 6 ≤ k := max_path_len_ge6_of_deg3_nc4 G C (by omega) hCconn hdeg P hmax
    have hk_le6 : k ≤ 6 := by
      have h1 := Fintype.card_le_of_injective P.f P.inj
      rw [Fintype.card_fin, hcardC] at h1
      omega
    have hk6 : k = 6 := by omega
    subst hk6
    have hmin : ∀ i : Fin 7, 3 ≤ (G.induce (C : Set V)).degree (P.f i) := by
      intro i
      rw [induce_deg_eq_inter_nc4 G C (P.f i)]
      exact hdeg _ (P.f i).2
    -- `P` is spanning
    have hbij : Function.Bijective (fun j : Fin 7 => P.f j) := by
      refine (Fintype.bijective_iff_injective_and_card (fun j : Fin 7 => P.f j)).mpr
        ⟨P.inj, ?_⟩
      rw [Fintype.card_fin]
      exact hcardC.symm
    have hdistinct : (P.f 0).1 ≠ (P.f (Fin.last 6)).1 := by
      intro h
      have h1 := P.inj (Subtype.ext h)
      rw [Fin.ext_iff] at h1
      simp [Fin.last] at h1
    by_cases hend : (G.induce (C : Set V)).degree (P.f 0) = 3 ∨
        (G.induce (C : Set V)).degree (P.f (Fin.last 6)) = 3
    · rcases hend with h0 | h6
      · obtain ⟨Q, hQ⟩ := nc4_toG C P
        refine ⟨(P.f 0).1, hD3A _ (P.f 0).2 ?_, Q, ?_, ?_⟩
        · rw [← induce_deg_eq_inter_nc4 G C (P.f 0)]; exact h0
        · rw [hQ 0]
        · intro i; rw [hQ i]; exact (P.f i).2
      · obtain ⟨Q, hQ⟩ := nc4_toG C P.reverse
        refine ⟨(P.f (Fin.last 6)).1, hD3A _ (P.f (Fin.last 6)).2 ?_, Q, ?_, ?_⟩
        · rw [← induce_deg_eq_inter_nc4 G C (P.f (Fin.last 6))]; exact h6
        · rw [hQ 0, PathVec.reverse_zero]
        · intro i; rw [hQ i]; exact (P.reverse.f i).2
    · push_neg at hend
      have h0ge : 4 ≤ (G.neighborFinset (P.f 0).1 ∩ C).card := by
        rw [← induce_deg_eq_inter_nc4 G C (P.f 0)]
        have := hmin 0; omega
      have h6ge : 4 ≤ (G.neighborFinset (P.f (Fin.last 6)).1 ∩ C).card := by
        rw [← induce_deg_eq_inter_nc4 G C (P.f (Fin.last 6))]
        have := hmin (Fin.last 6); omega
      -- the two endpoints lie in `T`
      have hT0 : (P.f 0).1 ∈ T := Finset.mem_filter.mpr ⟨(P.f 0).2, by
        rw [← induce_deg_eq_inter_nc4 G C (P.f 0)]; exact hend.1⟩
      have hT6 : (P.f (Fin.last 6)).1 ∈ T := Finset.mem_filter.mpr ⟨(P.f (Fin.last 6)).2, by
        rw [← induce_deg_eq_inter_nc4 G C (P.f (Fin.last 6))]; exact hend.2⟩
      -- hence every interior vertex has internal degree `3`
      have hmid3 : ∀ i : Fin 7, i.1 ≠ 0 → i.1 ≠ 6 → (G.neighborFinset (P.f i).1 ∩ C).card = 3 := by
        intro i hi0 hi6
        by_contra hne
        have hTi : (P.f i).1 ∈ T := Finset.mem_filter.mpr ⟨(P.f i).2, hne⟩
        have h1 : (P.f i).1 ≠ (P.f 0).1 := by
          intro h
          have h' := P.inj (Subtype.ext h)
          rw [Fin.ext_iff] at h'
          exact hi0 h'
        have h2 : (P.f i).1 ≠ (P.f (Fin.last 6)).1 := by
          intro h
          have h' := P.inj (Subtype.ext h)
          rw [Fin.ext_iff] at h'
          simp [Fin.last] at h'
          exact hi6 h'
        have hsub : ({(P.f 0).1, (P.f (Fin.last 6)).1, (P.f i).1} : Finset V) ⊆ T := by
          intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl
          · exact hT0
          · exact hT6
          · exact hTi
        have hcard3 : ({(P.f 0).1, (P.f (Fin.last 6)).1, (P.f i).1} : Finset V).card = 3 := by
          have hn1 : (P.f (Fin.last 6)).1 ∉ ({(P.f i).1} : Finset V) := by
            simp only [Finset.mem_singleton]
            exact h2.symm
          have hn2 : (P.f 0).1 ∉ ({(P.f (Fin.last 6)).1, (P.f i).1} : Finset V) := by
            intro h
            rcases Finset.mem_insert.mp h with h' | h'
            · exact hdistinct h'
            · exact h1 (Finset.mem_singleton.mp h').symm
          rw [Finset.card_insert_of_notMem hn2, Finset.card_insert_of_notMem hn1,
            Finset.card_singleton]
        have := Finset.card_le_card hsub
        omega
      -- one rotation from the degree-`≥ 4` head lands on a degree-`3` vertex
      have hex : ∃ a : Fin 6, a.1 ≠ 0 ∧ (G.induce (C : Set V)).Adj (P.f 0) (P.f a.succ) := by
        by_contra hall
        push_neg at hall
        have hsub : G.neighborFinset (P.f 0).1 ∩ C ⊆ {(P.f 1).1} := by
          intro y hy
          have hmem := Finset.mem_inter.mp hy
          have hadj : G.Adj (P.f 0).1 y := (G.mem_neighborFinset _ _).mp hmem.1
          obtain ⟨j, hj⟩ := hbij.2 ⟨y, hmem.2⟩
          have hjval : (P.f j).1 = y := congrArg Subtype.val hj
          have hjne : j.1 ≠ 0 := by
            intro h
            have : j = 0 := Fin.ext h
            rw [this] at hjval
            exact G.loopless.irrefl _ (hjval ▸ hadj)
          have hj1 : j.1 = 1 := by
            by_contra hne1
            obtain ⟨a, ha⟩ : ∃ a : Fin 6, a.1 = j.1 - 1 := ⟨⟨j.1 - 1, by omega⟩, rfl⟩
            have hane : a.1 ≠ 0 := by omega
            have has : (a.succ : Fin 7) = j := Fin.ext (by simp [Fin.val_succ]; omega)
            apply hall a hane
            rw [show (a.succ : Fin 7) = j from has]
            show G.Adj (P.f 0).1 (P.f j).1
            rw [hjval]
            exact hadj
          rw [Finset.mem_singleton, ← hjval,
            show j = (1 : Fin 7) from Fin.ext hj1]
        have := Finset.card_le_card hsub
        rw [Finset.card_singleton] at this
        omega
      obtain ⟨a, ha0, hadj⟩ := hex
      obtain ⟨Q, hQ0, -, -⟩ := pathVec_flip_left_nc4 P a hadj
      have hdegQ : (G.neighborFinset (Q.f 0).1 ∩ C).card = 3 := by
        rw [hQ0]
        exact hmid3 a.castSucc (by show a.1 ≠ 0; exact ha0) (by show a.1 ≠ 6; omega)
      obtain ⟨Q', hQ'⟩ := nc4_toG C Q
      refine ⟨(Q.f 0).1, hD3A _ (Q.f 0).2 hdegQ, Q', ?_, ?_⟩
      · rw [hQ' 0]
      · intro i; rw [hQ' i]; exact (Q.f i).2

/-- **`P7'` (tail form)**: the anchor can be placed at the *last* vertex as well. -/
theorem nc4_P7_last (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hC7 : C.card = 7)
    (hdeg : ∀ v ∈ C, 3 ≤ (G.neighborFinset v ∩ C).card)
    (A : Finset V) (hAC : A ⊆ C) (hAne : A.Nonempty)
    (hdegA : ∀ v ∈ C, 4 ≤ (G.neighborFinset v ∩ C).card + (if v ∈ A then 1 else 0)) :
    ∃ a ∈ A, ∃ P : PathVec G 6, P.f (Fin.last 6) = a ∧ ∀ i, P.f i ∈ C := by
  obtain ⟨a, haA, P, hP0, hPm⟩ := nc4_P7 G C hC7 hdeg A hAC hAne hdegA
  refine ⟨a, haA, P.reverse, ?_, fun i => hPm i.rev⟩
  rw [PathVec.reverse_last, hP0]


/-! ## Part 4: the `7`-fibre splice -/

/-- **Rich-fibre splice with a `7`-fibre** (the `(5,7)`/`(6,7)` cells when the small fibre `X`
is rich).  Identical to `nc3_splice_rich` except that the second fibre `Y` has size `7`:
the `Y`-side spanning path with an anchor endpoint is produced by `nc4_P7` rather than by an
Ore Hamilton cycle. -/
theorem nc4_splice_rich7 (G : SimpleGraph V) [DecidableRel G.Adj]
    (u z : V) (huz : u ≠ z)
    (X Y : Finset V)
    (hzX : z ∉ X) (huX : u ∉ X) (hzY : z ∉ Y) (huY : u ∉ Y)
    (hdisj : Disjoint X Y)
    (hcardV : X.card + Y.card + 2 = Fintype.card V)
    (hXlo : 5 ≤ X.card) (hXhi : X.card ≤ 6)
    (hY7 : Y.card = 7)
    (hnoCNX : ∀ v ∈ X, ¬ (G.Adj v u ∧ G.Adj v z))
    (hXint : ∀ v ∈ X, 3 ≤ (G.neighborFinset v ∩ X).card)
    (hYint : ∀ v ∈ Y, 3 ≤ (G.neighborFinset v ∩ Y).card)
    (hXsum : ∀ v ∈ X, 4 ≤ (G.neighborFinset v ∩ X).card
        + (if v ∈ G.neighborFinset u ∩ X then 1 else 0)
        + (if v ∈ G.neighborFinset z ∩ X then 1 else 0))
    (hUX : (G.neighborFinset u ∩ X).Nonempty)
    (hZX : (G.neighborFinset z ∩ X).Nonempty)
    (AY : Finset V)
    (hAYY : AY ⊆ Y)
    (hAYne : AY.Nonempty)
    (hAYanc : ∀ v ∈ AY, G.Adj v u ∨ G.Adj v z)
    (hAYsum : ∀ v ∈ Y, 4 ≤ (G.neighborFinset v ∩ Y).card
        + (if v ∈ AY then 1 else 0)) :
    IsTraceable G := by
  classical
  have hPXd : ∃ (xz xu : V), xz ∈ X ∧ G.Adj z xz ∧ G.Adj xu u ∧
      ∃ PX : PathVec G (X.card - 1), PX.f 0 = xz ∧
        PX.f (Fin.last (X.card - 1)) = xu ∧ ∀ i, PX.f i ∈ X := by
    by_cases hX5 : X.card = 5
    · obtain ⟨xz, hxz⟩ := hZX
      obtain ⟨xu, hxu⟩ := hUX
      have hxzX : xz ∈ X := (Finset.mem_inter.mp hxz).2
      have hxuX : xu ∈ X := (Finset.mem_inter.mp hxu).2
      have hzxz : G.Adj z xz := (G.mem_neighborFinset z xz).mp (Finset.mem_inter.mp hxz).1
      have huxu : G.Adj u xu := (G.mem_neighborFinset u xu).mp (Finset.mem_inter.mp hxu).1
      have hne : xz ≠ xu := by
        intro h
        apply hnoCNX xu hxuX
        exact ⟨huxu.symm, (h ▸ hzxz).symm⟩
      have horeX : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → ¬ G.Adj a b →
          X.card + 1 ≤ (G.neighborFinset a ∩ X).card + (G.neighborFinset b ∩ X).card := by
        intro a ha b hb _ _
        have h1 := hXint a ha
        have h2 := hXint b hb
        omega
      obtain ⟨PX, hPX0, hPXl, hPXm⟩ :=
        hamPath_in_finset_of_ore G X (by omega : 3 ≤ X.card) horeX hxzX hxuX hne
      exact ⟨xz, xu, hxzX, hzxz, huxu.symm, PX, hPX0, hPXl, hPXm⟩
    · have hX6 : X.card = 6 := by omega
      have hdisjA : Disjoint (G.neighborFinset u ∩ X) (G.neighborFinset z ∩ X) := by
        rw [Finset.disjoint_left]
        intro v hvu hvz
        have h1 : G.Adj u v := (G.mem_neighborFinset u v).mp (Finset.mem_inter.mp hvu).1
        have h2 : G.Adj z v := (G.mem_neighborFinset z v).mp (Finset.mem_inter.mp hvz).1
        exact hnoCNX v (Finset.mem_inter.mp hvu).2 ⟨h1.symm, h2.symm⟩
      have hAuC : G.neighborFinset u ∩ X ⊆ X := Finset.inter_subset_right
      have hAzC : G.neighborFinset z ∩ X ⊆ X := Finset.inter_subset_right
      obtain ⟨a, ha, b, hb, hpath⟩ := nc3_P6 G X hX6 hXint
        (G.neighborFinset u ∩ X) (G.neighborFinset z ∩ X) hAuC hAzC hdisjA hUX hZX hXsum
      have hba : nc3_hpath G X b a := nc3_hpath_symm G X a b hpath
      obtain ⟨P, hP0, hPl, hPm⟩ := hba
      have hua : G.Adj u a := (G.mem_neighborFinset u a).mp (Finset.mem_inter.mp ha).1
      have hzb : G.Adj z b := (G.mem_neighborFinset z b).mp (Finset.mem_inter.mp hb).1
      have hbX : b ∈ X := (Finset.mem_inter.mp hb).2
      have hk : (5 : ℕ) = X.card - 1 := by omega
      refine ⟨b, a, hbX, hzb, hua.symm, nc3_pathCast hk P, ?_, ?_, ?_⟩
      · rw [nc3_pathCast_zero hk P, hP0]
      · rw [nc3_pathCast_last hk P, hPl]
      · intro i
        exact nc3_pathCast_mem hk P hPm i
  obtain ⟨xz, xu, hxzX, hzxz, hxuu, PX, hPX0, hPXl, hPXm⟩ := hPXd
  -- the `7`-fibre side: an anchored-endpoint spanning path from `nc4_P7`
  obtain ⟨ay, hayA, PY0, hPY0head, hPY0m⟩ :=
    nc4_P7 G Y hY7 hYint AY hAYY hAYne hAYsum
  have hcast : (6 : ℕ) = Y.card - 1 := by omega
  rcases hAYanc ay hayA with hau | haz
  · refine delZ_s4_k1_rich_splice_path G u z huz X Y hzX huX hzY huY hdisj
      (by omega : 1 ≤ X.card) (by omega : 1 ≤ Y.card) hcardV xz xu hxzX hzxz hxuu
      PX hPX0 hPXl hPXm (nc3_pathCast hcast PY0) ?_ ?_
    · intro i
      exact nc3_pathCast_mem hcast PY0 hPY0m i
    · refine Or.inl ?_
      rw [nc3_pathCast_zero hcast PY0, hPY0head]
      exact hau.symm
  · refine delZ_s4_k1_rich_splice_path G u z huz X Y hzX huX hzY huY hdisj
      (by omega : 1 ≤ X.card) (by omega : 1 ≤ Y.card) hcardV xz xu hxzX hzxz hxuu
      PX hPX0 hPXl hPXm (nc3_pathCast hcast PY0).reverse ?_ ?_
    · intro i
      exact nc3_pathCast_mem hcast PY0 hPY0m i.rev
    · refine Or.inr ?_
      rw [PathVec.reverse_last, nc3_pathCast_zero hcast PY0, hPY0head]
      exact haz.symm

#print axioms WOWII190.nc4_induce_connected_le7
#print axioms WOWII190.nc4_splice_rich7
#print axioms WOWII190.nc4_seven_noCycle
#print axioms WOWII190.nc4_P7
#print axioms WOWII190.nc4_P7_last

end WOWII190
