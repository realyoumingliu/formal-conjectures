import WOWII190.R38_S3_PosaResid10
import WOWII190.AlonAndDM

/-!
# `R38_S3_PosaResid11.lean` — s3 wrap-up (session 11)

State after `R38_S3_PosaResid10.lean`: `Deg3Dom7` is proved, so `NoHamDom7`, `CyclicMin3`,
`SevenMin3` are unconditional.  The remaining inputs of `posaResidualMin_uncond` are
`ClosureP3`, `ClosureB + CoversSevenB`, `hbig`, `StepLowPath`.

This file:

* introduces the **6-vertex endpoint statement `SixEndpoint G`** (pure graph statement, no
  `¬Ham` hypothesis, no rotation closure): a connected 6-vertex set `C` with distinguished
  `x ≠ y` such that `degC x ≥ 1`, `degC y ≥ 1`, all other vertices of `C` have `degC ≥ 2`,
  and at most one further "low" vertex (`degC = 1` for `x,y`, `degC = 2` otherwise), has a
  covering path starting at `x` or at `y`.
  `SixEndpoint` is verified on **all 1300 marked 6-vertex classes** (`s3/_p11_probe1.py`,
  0 counterexamples).

* proves **`sevenP3_of_sixEndpoint : SixEndpoint G → ∀ C1, SevenP3 G C1`** — i.e. the whole
  `ClosureP3` obligation is replaced by the single 6-vertex statement `SixEndpoint`
  (removing the `∀ P` rotation quantifier entirely).

* assembles the s3 window: **`delZ_s3_9to13_of_sixEndpoint`** needs only
  `SixEndpoint G`, `SevenB`, `hbig`, `StepLowPath` (all `ClosureP3` gone).

0 `sorry`, 0 new axioms, no `native_decide`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## 1. The 6-vertex endpoint statement -/

/-- `SixEndpoint G`: in a connected 6-vertex set `C`, if `x ≠ y ∈ C` have `degC ≥ 1`,
every other vertex of `C` has `degC ≥ 2`, and at most one vertex of `C \ {x,y}` has
`degC = 2` while neither `x` nor `y` has `degC = 1`, then `C` has a covering path
from `x` or from `y`.  (Verified on 1300/1300 marked 6-vertex classes.) -/
def SixEndpoint (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ C : Finset V, C.card = 6 → IsConnectedSet G C →
    ∀ x ∈ C, ∀ y ∈ C, x ≠ y →
      1 ≤ degC G C x → 1 ≤ degC G C y →
      (∀ z ∈ C, z ≠ x → z ≠ y → 2 ≤ degC G C z) →
      (Finset.univ.filter (fun z : V => z ∈ C ∧
        (((z = x ∨ z = y) ∧ degC G C z = 1) ∨
         (z ≠ x ∧ z ≠ y ∧ degC G C z = 2)))).card ≤ 1 →
      HamFromStart G C x ∨ HamFromStart G C y

/-! ## 2. Building `HamFromStart` from an explicit `Fin (k+1)`-family -/

/-- Assemble `HamFromStart` from an injective family `f : Fin (k+1) → V` with adjacent
steps, values in `C`, `k+1 = |C|`, and `f 0 = a`. -/
lemma hamFromStart_of_body {G : SimpleGraph V} [DecidableRel G.Adj] (C : Finset V) {k : ℕ}
    (f : Fin (k + 1) → V) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin k, G.Adj (f i.castSucc) (f i.succ))
    (hsub : ∀ i, f i ∈ C) (hcard : k + 1 = C.card) {a : V} (h0 : f 0 = a) :
    HamFromStart G C a := by
  have hk : k = C.card - 1 := by omega
  let P : PathVec G k := ⟨f, hinj, hadj⟩
  refine ⟨pathVecCongr hk P, ?_, ?_, ?_⟩
  · intro i
    exact hsub ⟨i.1, by omega⟩
  · intro v hv
    obtain ⟨i, hi⟩ := exists_idx_of_covers C P hsub hcard hv
    exact ⟨⟨i.1, by omega⟩, by simpa [pathVecCongr, P] using hi⟩
  · simpa [pathVecCongr, P] using h0

/-! ## 3. Degree transfer when erasing a vertex -/

/-- Erasing a non-neighbour leaves `degC` unchanged. -/
lemma degC_erase_eq {G : SimpleGraph V} [DecidableRel G.Adj] (C1 : Finset V) {a z : V}
    (hna : ¬ G.Adj z a) :
    degC G (C1.erase a) z = degC G C1 z := by
  unfold degC
  congr 1
  ext v
  simp only [Finset.mem_inter, Finset.mem_erase]
  constructor
  · rintro ⟨hv, -, hvC⟩
    exact ⟨hv, hvC⟩
  · rintro ⟨hv, hvC⟩
    refine ⟨hv, ?_, hvC⟩
    rintro rfl
    exact hna ((G.mem_neighborFinset z v).mp hv)

/-- Erasing a neighbour drops `degC` by exactly 1. -/
lemma degC_erase_eq_sub {G : SimpleGraph V} [DecidableRel G.Adj] (C1 : Finset V) {a z : V}
    (ha : a ∈ C1) (hadj : G.Adj z a) :
    degC G (C1.erase a) z = degC G C1 z - 1 := by
  unfold degC
  have hset : G.neighborFinset z ∩ C1 =
      insert a (G.neighborFinset z ∩ C1.erase a) := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_insert]
    constructor
    · intro ⟨hv, hvC⟩
      by_cases h : v = a
      · exact Or.inl h
      · exact Or.inr ⟨hv, h, hvC⟩
    · rintro (hva | ⟨hv, -, hvC⟩)
      · exact ⟨(G.mem_neighborFinset z v).mpr (hva.symm ▸ hadj), hva.symm ▸ ha⟩
      · exact ⟨hv, hvC⟩
  have h1 : (G.neighborFinset z ∩ C1).card =
      (G.neighborFinset z ∩ C1.erase a).card + 1 := by
    rw [hset, Finset.card_insert_of_notMem (by simp)]
  omega

/-! ## 4. Removing a degree-2 vertex from a connected 7-set keeps it connected -/

/-- If `C1` is a connected 7-set with `degC ≥ 2` and at most two `degC = 2` vertices, and
`a ∈ C1` has `degC a = 2` with `C1`-neighbours exactly `{x, y}` (`x ≠ y`), then
`C1.erase a` is connected. -/
lemma isConnectedSet_erase_of_degC_two {G : SimpleGraph V} [DecidableRel G.Adj]
    (C1 : Finset V) (hcard7 : C1.card = 7) (hconn : IsConnectedSet G C1)
    (hmin : ∀ z ∈ C1, 2 ≤ degC G C1 z)
    (hlow2 : (Finset.univ.filter (fun x : V => x ∈ C1 ∧ degC G C1 x = 2)).card ≤ 2)
    (a x y : V) (ha : a ∈ C1) (ha2 : degC G C1 a = 2)
    (hxC1 : x ∈ C1) (hyC1 : y ∈ C1) (hxy : x ≠ y)
    (hN : G.neighborFinset a ∩ C1 = {x, y}) :
    IsConnectedSet G (C1.erase a) := by
  have hxm : x ∈ G.neighborFinset a ∩ C1 := by rw [hN]; simp
  have hym : y ∈ G.neighborFinset a ∩ C1 := by rw [hN]; simp
  have hxadj : G.Adj a x := (G.mem_neighborFinset a x).mp (Finset.mem_inter.mp hxm).1
  have hyadj : G.Adj a y := (G.mem_neighborFinset a y).mp (Finset.mem_inter.mp hym).1
  have hxa : x ≠ a := by
    intro h; rw [h] at hxadj; exact G.loopless.irrefl a hxadj
  have hya : y ≠ a := by
    intro h; rw [h] at hyadj; exact G.loopless.irrefl a hyadj
  set K := C1.erase a with hKdef
  have hKcard : K.card = 6 := by
    rw [hKdef, Finset.card_erase_of_mem ha, hcard7]
  have hxK : x ∈ K := Finset.mem_erase.mpr ⟨hxa, hxC1⟩
  have hyK : y ∈ K := Finset.mem_erase.mpr ⟨hya, hyC1⟩
  -- any C1-vertex adjacent to a is x or y
  have hadj_xy : ∀ z ∈ C1, G.Adj a z → z = x ∨ z = y := by
    intro z hzC haz
    have hz : z ∈ G.neighborFinset a ∩ C1 := by
      simp [G.mem_neighborFinset, haz, hzC]
    rw [hN] at hz
    simpa using hz
  refine ⟨Finset.card_pos.mp (by omega), ?_⟩
  let X : Finset V := K.filter (fun w => ReachIn G K x w)
  let Y : Finset V := K.filter (fun w => ReachIn G K y w)
  -- closure of S := insert a (X ∪ Y)
  have hclos : ∀ z ∈ insert a (X ∪ Y), ∀ w : V, G.Adj z w → w ∈ C1 →
      w ∈ insert a (X ∪ Y) := by
    intro z hz w hzw hwC
    rcases Finset.mem_insert.mp hz with rfl | hzU
    · -- z = a
      rcases hadj_xy w hwC hzw with rfl | rfl
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hxK, reachIn_refl hxK⟩))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hyK, reachIn_refl hyK⟩))
    · rcases Finset.mem_union.mp hzU with hzX | hzY
      · have hzK : z ∈ K := (Finset.mem_filter.mp hzX).1
        have hzx : ReachIn G K x z := (Finset.mem_filter.mp hzX).2
        by_cases hwa : w = a
        · exact Finset.mem_insert.mpr (Or.inl hwa)
        · have hwK : w ∈ K := Finset.mem_erase.mpr ⟨hwa, hwC⟩
          have hzw : ReachIn G K z w := by
            refine ⟨SimpleGraph.Walk.cons hzw SimpleGraph.Walk.nil, ?_⟩
            intro u hu
            rw [SimpleGraph.Walk.support_cons] at hu
            rcases List.mem_cons.mp hu with rfl | hu'
            · exact hzK
            · rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hu'
              rw [hu']; exact hwK
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hwK, reachIn_trans hzx hzw⟩))
      · have hzK : z ∈ K := (Finset.mem_filter.mp hzY).1
        have hzy : ReachIn G K y z := (Finset.mem_filter.mp hzY).2
        by_cases hwa : w = a
        · exact Finset.mem_insert.mpr (Or.inl hwa)
        · have hwK : w ∈ K := Finset.mem_erase.mpr ⟨hwa, hwC⟩
          have hzw : ReachIn G K z w := by
            refine ⟨SimpleGraph.Walk.cons hzw SimpleGraph.Walk.nil, ?_⟩
            intro u hu
            rw [SimpleGraph.Walk.support_cons] at hu
            rcases List.mem_cons.mp hu with rfl | hu'
            · exact hzK
            · rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hu'
              rw [hu']; exact hwK
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hwK, reachIn_trans hzy hzw⟩))
  -- every vertex of C1 is in S (walk from x)
  have hwalk : ∀ {u v : V} (p : G.Walk u v), u ∈ insert a (X ∪ Y) →
      (∀ z ∈ p.support, z ∈ C1) → v ∈ insert a (X ∪ Y) := by
    intro u v p
    induction p with
    | nil => intro hu _; exact hu
    | @cons u v w hadj q ih =>
        intro hu hp
        have hvC : v ∈ C1 := hp v (by
          rw [SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support q))
        have hqC : ∀ z ∈ q.support, z ∈ C1 := by
          intro z hz
          apply hp z
          rw [SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem _ hz
        exact ih (hclos u hu v hadj hvC) hqC
  have hS : ∀ w ∈ C1, w ∈ insert a (X ∪ Y) := by
    intro w hwC
    obtain ⟨p, hp⟩ := hconn.2 x hxC1 w hwC
    exact hwalk p (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨hxK, reachIn_refl hxK⟩))) hp
  have hcov : ∀ w ∈ K, w ∈ X ∨ w ∈ Y := by
    intro w hwK
    have hwC : w ∈ C1 := Finset.mem_of_mem_erase hwK
    have h := hS w hwC
    rcases Finset.mem_insert.mp h with hwa | hwU
    · exact absurd hwa (Finset.mem_erase.mp hwK).1
    · exact Finset.mem_union.mp hwU
  -- main reachability
  by_cases hxyK : ReachIn G K x y
  · have hall : ∀ w ∈ K, ReachIn G K x w := by
      intro w hw
      rcases hcov w hw with h | h
      · exact (Finset.mem_filter.mp h).2
      · exact reachIn_trans hxyK (Finset.mem_filter.mp h).2
    intro u hu v hv
    exact reachIn_trans (reachIn_symm (hall u hu)) (hall v hv)
  · exfalso
    have hdisj : ∀ w, w ∈ X → w ∈ Y → False := by
      intro w hwX hwY
      exact hxyK (reachIn_trans (Finset.mem_filter.mp hwX).2
        (reachIn_symm (Finset.mem_filter.mp hwY).2))
    have hyX : y ∉ X := fun h => hdisj y h
      (Finset.mem_filter.mpr ⟨hyK, reachIn_refl hyK⟩)
    have hxY : x ∉ Y := fun h => hdisj x
      (Finset.mem_filter.mpr ⟨hxK, reachIn_refl hxK⟩) h
    -- X is closed under K-neighbours
    have hXclos : ∀ w ∈ X, ∀ z ∈ K, G.Adj w z → z ∈ X := by
      intro w hwX z hzK hwz
      have hxw : ReachIn G K x w := (Finset.mem_filter.mp hwX).2
      have hwz' : ReachIn G K w z := by
        refine ⟨SimpleGraph.Walk.cons hwz SimpleGraph.Walk.nil, ?_⟩
        intro u hu
        rw [SimpleGraph.Walk.support_cons] at hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact (Finset.mem_filter.mp hwX).1
        · rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hu'
          rw [hu']; exact hzK
      exact Finset.mem_filter.mpr ⟨hzK, reachIn_trans hxw hwz'⟩
    have hYclos : ∀ w ∈ Y, ∀ z ∈ K, G.Adj w z → z ∈ Y := by
      intro w hwY z hzK hwz
      have hyw : ReachIn G K y w := (Finset.mem_filter.mp hwY).2
      have hwz' : ReachIn G K w z := by
        refine ⟨SimpleGraph.Walk.cons hwz SimpleGraph.Walk.nil, ?_⟩
        intro u hu
        rw [SimpleGraph.Walk.support_cons] at hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact (Finset.mem_filter.mp hwY).1
        · rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hu'
          rw [hu']; exact hzK
      exact Finset.mem_filter.mpr ⟨hzK, reachIn_trans hyw hwz'⟩
    -- both sides have >= 2 elements
    have hxX : x ∈ X := Finset.mem_filter.mpr ⟨hxK, reachIn_refl hxK⟩
    have hyY : y ∈ Y := Finset.mem_filter.mpr ⟨hyK, reachIn_refl hyK⟩
    have hXge : 2 ≤ X.card := by
      have hx2 : 2 ≤ degC G C1 x := hmin x hxC1
      -- find a K-neighbour of x
      have hpos : 0 < ((G.neighborFinset x ∩ C1).erase a).card := by
        have hmem : a ∈ G.neighborFinset x ∩ C1 := by
          simp [G.mem_neighborFinset, hxadj.symm, ha]
        rw [Finset.card_erase_of_mem hmem]
        unfold degC at hx2
        omega
      obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
      have hpC : p ∈ C1 := (Finset.mem_inter.mp (Finset.mem_of_mem_erase hp)).2
      have hpx : G.Adj x p :=
        (G.mem_neighborFinset x p).mp (Finset.mem_inter.mp (Finset.mem_of_mem_erase hp)).1
      have hpa : p ≠ a := (Finset.mem_erase.mp hp).1
      have hpK : p ∈ K := Finset.mem_erase.mpr ⟨hpa, hpC⟩
      have hpX : p ∈ X := hXclos x hxX p hpK hpx
      have hpxne : p ≠ x := by
        intro h; rw [h] at hpx; exact G.loopless.irrefl x hpx
      have hsub : ({x, p} : Finset V) ⊆ X := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact hxX
        · rw [Finset.mem_singleton.mp hw']; exact hpX
      have hc : ({x, p} : Finset V).card = 2 := Finset.card_pair hpxne.symm
      calc 2 = ({x, p} : Finset V).card := hc.symm
        _ ≤ X.card := Finset.card_le_card hsub
    have hYge : 2 ≤ Y.card := by
      have hy2 : 2 ≤ degC G C1 y := hmin y hyC1
      have hpos : 0 < ((G.neighborFinset y ∩ C1).erase a).card := by
        have hmem : a ∈ G.neighborFinset y ∩ C1 := by
          simp [G.mem_neighborFinset, hyadj.symm, ha]
        rw [Finset.card_erase_of_mem hmem]
        unfold degC at hy2
        omega
      obtain ⟨q, hq⟩ := Finset.card_pos.mp hpos
      have hqC : q ∈ C1 := (Finset.mem_inter.mp (Finset.mem_of_mem_erase hq)).2
      have hqy : G.Adj y q :=
        (G.mem_neighborFinset y q).mp (Finset.mem_inter.mp (Finset.mem_of_mem_erase hq)).1
      have hqa : q ≠ a := (Finset.mem_erase.mp hq).1
      have hqK : q ∈ K := Finset.mem_erase.mpr ⟨hqa, hqC⟩
      have hqY : q ∈ Y := hYclos y hyY q hqK hqy
      have hqyne : q ≠ y := by
        intro h; rw [h] at hqy; exact G.loopless.irrefl y hqy
      have hsub : ({y, q} : Finset V) ⊆ Y := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact hyY
        · rw [Finset.mem_singleton.mp hw']; exact hqY
      have hc : ({y, q} : Finset V).card = 2 := Finset.card_pair hqyne.symm
      calc 2 = ({y, q} : Finset V).card := hc.symm
        _ ≤ Y.card := Finset.card_le_card hsub
    -- X and Y partition K
    have hcardXY : X.card + Y.card = 6 := by
      have hunion : X ∪ Y = K := by
        apply Finset.Subset.antisymm
        · intro w hw
          rcases Finset.mem_union.mp hw with h | h
          · exact (Finset.mem_filter.mp h).1
          · exact (Finset.mem_filter.mp h).1
        · intro w hw
          rcases hcov w hw with h | h
          · exact Finset.mem_union_left _ h
          · exact Finset.mem_union_right _ h
      have hdis : Disjoint X Y := by
        rw [Finset.disjoint_left]
        intro w hwX hwY
        exact hdisj w hwX hwY
      have hcard : X.card + Y.card = (X ∪ Y).card :=
        (Finset.card_union_of_disjoint hdis).symm
      rw [hcard, hunion, hKcard]
    -- structure of X \ {x} and Y \ {y}
    have hXbound : ∀ w ∈ X, w ≠ x → (G.neighborFinset w ∩ K).card ≤ X.card - 1 ∧
        2 ≤ (G.neighborFinset w ∩ K).card := by
      intro w hwX hwx
      have hwK : w ∈ K := (Finset.mem_filter.mp hwX).1
      have hwC : w ∈ C1 := Finset.mem_of_mem_erase hwK
      have hwy : w ≠ y := fun h => hyX (h ▸ hwX)
      have hna : ¬ G.Adj w a := by
        intro h
        rcases hadj_xy w hwC h.symm with h' | h'
        · exact hwx h'
        · exact hwy h'
      have hdegC : degC G C1 w = degC G K w := by
        rw [hKdef]; exact (degC_erase_eq (C1 := C1) hna).symm
      have hne : G.neighborFinset w ∩ K ⊆ X.erase w := by
        intro z hz
        have hzK : z ∈ K := (Finset.mem_inter.mp hz).2
        have hwz : G.Adj w z := (G.mem_neighborFinset w z).mp (Finset.mem_inter.mp hz).1
        exact Finset.mem_erase.mpr ⟨hwz.ne.symm, hXclos w hwX z hzK hwz⟩
      have h1 := Finset.card_le_card hne
      rw [Finset.card_erase_of_mem hwX] at h1
      have h2 := hmin w hwC
      unfold degC at hdegC h2
      exact ⟨h1, by omega⟩
    have hYbound : ∀ w ∈ Y, w ≠ y → (G.neighborFinset w ∩ K).card ≤ Y.card - 1 ∧
        2 ≤ (G.neighborFinset w ∩ K).card := by
      intro w hwY hwy
      have hwK : w ∈ K := (Finset.mem_filter.mp hwY).1
      have hwC : w ∈ C1 := Finset.mem_of_mem_erase hwK
      have hwx : w ≠ x := fun h => hxY (h ▸ hwY)
      have hna : ¬ G.Adj w a := by
        intro h
        rcases hadj_xy w hwC h.symm with h' | h'
        · exact hwx h'
        · exact hwy h'
      have hdegC : degC G C1 w = degC G K w := by
        rw [hKdef]; exact (degC_erase_eq (C1 := C1) hna).symm
      have hne : G.neighborFinset w ∩ K ⊆ Y.erase w := by
        intro z hz
        have hzK : z ∈ K := (Finset.mem_inter.mp hz).2
        have hwz : G.Adj w z := (G.mem_neighborFinset w z).mp (Finset.mem_inter.mp hz).1
        exact Finset.mem_erase.mpr ⟨hwz.ne.symm, hYclos w hwY z hzK hwz⟩
      have h1 := Finset.card_le_card hne
      rw [Finset.card_erase_of_mem hwY] at h1
      have h2 := hmin w hwC
      unfold degC at hdegC h2
      exact ⟨h1, by omega⟩
    have hXge3 : ∀ w ∈ X, w ≠ x → 3 ≤ X.card := by
      intro w hwX hwx
      obtain ⟨h1, h2⟩ := hXbound w hwX hwx
      omega
    have hYge3 : ∀ w ∈ Y, w ≠ y → 3 ≤ Y.card := by
      intro w hwY hwy
      obtain ⟨h1, h2⟩ := hYbound w hwY hwy
      omega
    have hX3 : X.card = 3 := by
      have hpos : 0 < (X.erase x).card := by
        rw [Finset.card_erase_of_mem hxX]; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      obtain ⟨hwx, hwX⟩ := Finset.mem_erase.mp hw
      have h1 := hXge3 w hwX hwx
      have hpos2 : 0 < (Y.erase y).card := by
        rw [Finset.card_erase_of_mem hyY]; omega
      obtain ⟨w2, hw2⟩ := Finset.card_pos.mp hpos2
      obtain ⟨hw2y, hw2Y⟩ := Finset.mem_erase.mp hw2
      have h2 := hYge3 w2 hw2Y hw2y
      omega
    have hY3 : Y.card = 3 := by omega
    have hXdeg2 : ∀ w ∈ X, w ≠ x → degC G C1 w = 2 := by
      intro w hwX hwx
      have hwK : w ∈ K := (Finset.mem_filter.mp hwX).1
      have hwC : w ∈ C1 := Finset.mem_of_mem_erase hwK
      have hwy : w ≠ y := fun h => hyX (h ▸ hwX)
      have hna : ¬ G.Adj w a := by
        intro h
        rcases hadj_xy w hwC h.symm with h' | h'
        · exact hwx h'
        · exact hwy h'
      have hdegC : degC G C1 w = degC G K w := by
        rw [hKdef]; exact (degC_erase_eq (C1 := C1) hna).symm
      obtain ⟨h1, h2⟩ := hXbound w hwX hwx
      have h2' := hmin w hwC
      unfold degC at hdegC h2' ⊢
      omega
    have hYdeg2 : ∀ w ∈ Y, w ≠ y → degC G C1 w = 2 := by
      intro w hwY hwy
      have hwK : w ∈ K := (Finset.mem_filter.mp hwY).1
      have hwC : w ∈ C1 := Finset.mem_of_mem_erase hwK
      have hwx : w ≠ x := fun h => hxY (h ▸ hwY)
      have hna : ¬ G.Adj w a := by
        intro h
        rcases hadj_xy w hwC h.symm with h' | h'
        · exact hwx h'
        · exact hwy h'
      have hdegC : degC G C1 w = degC G K w := by
        rw [hKdef]; exact (degC_erase_eq (C1 := C1) hna).symm
      obtain ⟨h1, h2⟩ := hYbound w hwY hwy
      have h2' := hmin w hwC
      unfold degC at hdegC h2' ⊢
      omega
    -- 5 elements of degree 2 in C1
    -- 5 elements of degree 2 in C1
    let D : Finset V := Finset.univ.filter (fun z : V => z ∈ C1 ∧ degC G C1 z = 2)
    have hXD : X.erase x ⊆ D := by
      intro w hw
      obtain ⟨hwx, hwX⟩ := Finset.mem_erase.mp hw
      have hwC : w ∈ C1 := Finset.mem_of_mem_erase (Finset.mem_filter.mp hwX).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwC, hXdeg2 w hwX hwx⟩
    have hYD : Y.erase y ⊆ D := by
      intro w hw
      obtain ⟨hwy, hwY⟩ := Finset.mem_erase.mp hw
      have hwC : w ∈ C1 := Finset.mem_of_mem_erase (Finset.mem_filter.mp hwY).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwC, hYdeg2 w hwY hwy⟩
    have haD : a ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha, ha2⟩
    have hXe : (X.erase x).card = 2 := by rw [Finset.card_erase_of_mem hxX, hX3]
    have hYe : (Y.erase y).card = 2 := by rw [Finset.card_erase_of_mem hyY, hY3]
    have hdisXYe : Disjoint (X.erase x) (Y.erase y) := by
      rw [Finset.disjoint_left]
      intro w hwX hwY
      exact hdisj w (Finset.mem_of_mem_erase hwX) (Finset.mem_of_mem_erase hwY)
    have haX : a ∉ X := by
      intro h
      exact (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
    have haY : a ∉ Y := by
      intro h
      exact (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
    have ha_not : a ∉ X.erase x ∪ Y.erase y := by
      intro h
      rcases Finset.mem_union.mp h with h' | h'
      · exact haX (Finset.mem_of_mem_erase h')
      · exact haY (Finset.mem_of_mem_erase h')
    have h5 : 5 ≤ D.card := by
      have hsub : insert a (X.erase x ∪ Y.erase y) ⊆ D := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact haD
        · rcases Finset.mem_union.mp hw' with h | h
          · exact hXD h
          · exact hYD h
      have hc : (insert a (X.erase x ∪ Y.erase y)).card = 5 := by
        rw [Finset.card_insert_of_notMem ha_not,
          Finset.card_union_of_disjoint hdisXYe, hXe, hYe]
      calc 5 = (insert a (X.erase x ∪ Y.erase y)).card := hc.symm
        _ ≤ D.card := Finset.card_le_card hsub
    have hlow2' : D.card ≤ 2 := by simpa [D] using hlow2
    omega

/-! ## 5. Prepending the erased vertex -/

/-- If `C1` is a 7-set, `a ∈ C1`, `w ∈ C1 \ {a}`, `a ~ w`, and `C1.erase a` has a covering
path starting at `w`, then `C1` has a covering path starting at `a`. -/
lemma hamFromStart_prepend {G : SimpleGraph V} [DecidableRel G.Adj] (C1 : Finset V) (a w : V)
    (hcard7 : C1.card = 7) (ha : a ∈ C1) (haw : G.Adj a w)
    (h : HamFromStart G (C1.erase a) w) : HamFromStart G C1 a := by
  obtain ⟨P, hPsub, hPcov, hP0⟩ := h
  have hk : (C1.erase a).card - 1 = 5 := by
    rw [Finset.card_erase_of_mem ha, hcard7]
  let P5 : PathVec G 5 := pathVecCongr hk P
  have hP5sub : ∀ i, P5.f i ∈ C1.erase a := by
    intro i
    exact hPsub ⟨i.1, by omega⟩
  have hP05 : P5.f 0 = w := by
    have h0 : P5.f 0 = P.f 0 := by simp [P5, pathVecCongr]
    rw [h0, hP0]
  let g : Fin (6 + 1) → V := fun t =>
    if t.1 = 0 then a else P5.f ⟨t.1 - 1, by omega⟩
  have hg0 : g 0 = a := by dsimp only [g]; rw [if_pos (by simp)]
  have hginj : Function.Injective g := by
    intro s t hst
    by_cases hs : s.1 = 0 <;> by_cases ht : t.1 = 0
    · apply Fin.ext; omega
    · have hgs : g s = a := by dsimp only [g]; rw [if_pos hs]
      have hgt : g t = P5.f ⟨t.1 - 1, by omega⟩ := by dsimp only [g]; rw [if_neg ht]
      rw [hgs, hgt] at hst
      exact absurd hst.symm (Finset.mem_erase.mp (hP5sub ⟨t.1 - 1, by omega⟩)).1
    · have hgs : g s = P5.f ⟨s.1 - 1, by omega⟩ := by dsimp only [g]; rw [if_neg hs]
      have hgt : g t = a := by dsimp only [g]; rw [if_pos ht]
      rw [hgs, hgt] at hst
      exact absurd hst (Finset.mem_erase.mp (hP5sub ⟨s.1 - 1, by omega⟩)).1
    · have hgs : g s = P5.f ⟨s.1 - 1, by omega⟩ := by dsimp only [g]; rw [if_neg hs]
      have hgt : g t = P5.f ⟨t.1 - 1, by omega⟩ := by dsimp only [g]; rw [if_neg ht]
      rw [hgs, hgt] at hst
      have hin := P5.inj hst
      apply Fin.ext
      have hv := congrArg Fin.val hin
      simp only at hv
      omega
  have hgadj : ∀ i : Fin 6, G.Adj (g i.castSucc) (g i.succ) := by
    intro i
    by_cases hi : i.1 = 0
    · have hc : (i.castSucc : Fin 7).1 = 0 := by simp [Fin.val_castSucc, hi]
      have hs1 : (i.succ : Fin 7).1 = 1 := by simp [Fin.val_succ, hi]
      have hgc : g i.castSucc = a := by dsimp only [g]; rw [if_pos hc]
      have hgs : g i.succ = w := by
        dsimp only [g]
        rw [if_neg (by omega : ¬ (i.succ : Fin 7).1 = 0)]
        have hidx : (⟨(i.succ : Fin 7).1 - 1, by omega⟩ : Fin 6) = 0 := by
          apply Fin.ext; simp only; omega
        rw [hidx, hP05]
      rw [hgc, hgs]; exact haw
    · have hc : (i.castSucc : Fin 7).1 = i.1 := by simp [Fin.val_castSucc]
      have hs1 : (i.succ : Fin 7).1 = i.1 + 1 := by simp [Fin.val_succ]
      have hi1 : 1 ≤ i.1 := Nat.pos_of_ne_zero hi
      have hgc : g i.castSucc = P5.f ⟨i.1 - 1, by omega⟩ := by
        dsimp only [g]
        rw [if_neg (by omega : ¬ (i.castSucc : Fin 7).1 = 0)]
        congr 1
      have hgs : g i.succ = P5.f ⟨i.1, by omega⟩ := by
        dsimp only [g]
        rw [if_neg (by omega : ¬ (i.succ : Fin 7).1 = 0)]
        congr 1
      rw [hgc, hgs]
      have hadj := P5.adj ⟨i.1 - 1, by omega⟩
      have e1 : (⟨i.1 - 1, by omega⟩ : Fin 5).castSucc = (⟨i.1 - 1, by omega⟩ : Fin 6) := by
        apply Fin.ext; simp
      have e2 : (⟨i.1 - 1, by omega⟩ : Fin 5).succ = (⟨i.1, by omega⟩ : Fin 6) := by
        apply Fin.ext; simp only [Fin.val_succ]; omega
      rw [e1, e2] at hadj
      exact hadj
  have hgsub : ∀ t : Fin 7, g t ∈ C1 := by
    intro t
    by_cases ht : t.1 = 0
    · have hgt : g t = a := by dsimp only [g]; rw [if_pos ht]
      rw [hgt]; exact ha
    · have hgt : g t = P5.f ⟨t.1 - 1, by omega⟩ := by dsimp only [g]; rw [if_neg ht]
      rw [hgt]
      exact Finset.mem_of_mem_erase (hP5sub ⟨t.1 - 1, by omega⟩)
  exact hamFromStart_of_body C1 g hginj hgadj hgsub (by omega) hg0

/-! ## 6. `SevenP3` from `SixEndpoint` -/

/-- **`SevenP3` follows from the 6-vertex endpoint statement `SixEndpoint`.** -/
theorem sevenP3_of_sixEndpoint (G : SimpleGraph V) [DecidableRel G.Adj]
    (h6 : SixEndpoint G) : ∀ C1 : Finset V, SevenP3 G C1 := by
  intro C1 hcard7 hconn hmin hlow2 a ha ha2
  -- the two `C1`-neighbours of `a`
  have ha2' : (G.neighborFinset a ∩ C1).card = 2 := ha2
  obtain ⟨x, y, hxy, hN⟩ := Finset.card_eq_two.mp ha2'
  have hxm : x ∈ G.neighborFinset a ∩ C1 := by rw [hN]; simp
  have hym : y ∈ G.neighborFinset a ∩ C1 := by rw [hN]; simp
  have hxC1 : x ∈ C1 := (Finset.mem_inter.mp hxm).2
  have hyC1 : y ∈ C1 := (Finset.mem_inter.mp hym).2
  have hxadj : G.Adj a x := (G.mem_neighborFinset a x).mp (Finset.mem_inter.mp hxm).1
  have hyadj : G.Adj a y := (G.mem_neighborFinset a y).mp (Finset.mem_inter.mp hym).1
  have hxa : x ≠ a := by
    intro h; rw [h] at hxadj; exact G.loopless.irrefl a hxadj
  have hya : y ≠ a := by
    intro h; rw [h] at hyadj; exact G.loopless.irrefl a hyadj
  have hadj_xy : ∀ z ∈ C1, G.Adj a z → z = x ∨ z = y := by
    intro z hzC haz
    have hz : z ∈ G.neighborFinset a ∩ C1 := by
      simp [G.mem_neighborFinset, haz, hzC]
    rw [hN] at hz
    simpa using hz
  set K := C1.erase a with hKdef
  have hKcard : K.card = 6 := by
    rw [hKdef, Finset.card_erase_of_mem ha, hcard7]
  have hxK : x ∈ K := Finset.mem_erase.mpr ⟨hxa, hxC1⟩
  have hyK : y ∈ K := Finset.mem_erase.mpr ⟨hya, hyC1⟩
  have hKconn : IsConnectedSet G K :=
    isConnectedSet_erase_of_degC_two C1 hcard7 hconn hmin hlow2 a x y ha ha2
      hxC1 hyC1 hxy hN
  have hdegKx : degC G K x = degC G C1 x - 1 := by
    rw [hKdef]; exact degC_erase_eq_sub C1 ha hxadj.symm
  have hdegKy : degC G K y = degC G C1 y - 1 := by
    rw [hKdef]; exact degC_erase_eq_sub C1 ha hyadj.symm
  have hminKxy : ∀ z ∈ K, z ≠ x → z ≠ y → 2 ≤ degC G K z := by
    intro z hz hzx hzy
    have hzC : z ∈ C1 := Finset.mem_of_mem_erase hz
    have hna : ¬ G.Adj z a := by
      intro h
      rcases hadj_xy z hzC h.symm with h' | h'
      · exact hzx h'
      · exact hzy h'
    have hke : degC G K z = degC G C1 z := by
      rw [hKdef]; exact degC_erase_eq (C1 := C1) hna
    rw [hke]
    exact hmin z hzC
  -- the low-vertex count in K
  have hlowK : (Finset.univ.filter (fun z : V => z ∈ K ∧
      (((z = x ∨ z = y) ∧ degC G K z = 1) ∨
       (z ≠ x ∧ z ≠ y ∧ degC G K z = 2)))).card ≤ 1 := by
    let D : Finset V := Finset.univ.filter (fun z : V => z ∈ C1 ∧ degC G C1 z = 2)
    have hsub : (Finset.univ.filter (fun z : V => z ∈ K ∧
        (((z = x ∨ z = y) ∧ degC G K z = 1) ∨
         (z ≠ x ∧ z ≠ y ∧ degC G K z = 2)))) ⊆ D.erase a := by
      intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      obtain ⟨hzK, hlow⟩ := hz
      have hzC : z ∈ C1 := Finset.mem_of_mem_erase hzK
      have hza : z ≠ a := (Finset.mem_erase.mp hzK).1
      refine Finset.mem_erase.mpr ⟨hza, ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzC, ?_⟩
      rcases hlow with ⟨hxy', h1⟩ | ⟨hx', hy', h2⟩
      · have hadj : G.Adj z a := by
          rcases hxy' with rfl | rfl
          · exact hxadj.symm
          · exact hyadj.symm
        have hsub1 := degC_erase_eq_sub C1 ha hadj
        have h1' : degC G (C1.erase a) z = 1 := by rw [← hKdef]; exact h1
        omega
      · have hna : ¬ G.Adj z a := by
          intro hadj
          rcases hadj_xy z hzC hadj.symm with h' | h'
          · exact hx' h'
          · exact hy' h'
        have h2' : degC G K z = 2 := h2
        rw [hKdef] at h2'
        rw [degC_erase_eq (C1 := C1) hna] at h2'
        exact h2'
    have haD : a ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha, ha2⟩
    have hcardD := Finset.card_erase_of_mem haD
    have hlow2' : D.card ≤ 2 := by simpa [D] using hlow2
    calc (Finset.univ.filter (fun z : V => z ∈ K ∧
          (((z = x ∨ z = y) ∧ degC G K z = 1) ∨
           (z ≠ x ∧ z ≠ y ∧ degC G K z = 2)))).card
        ≤ (D.erase a).card := Finset.card_le_card hsub
      _ = D.card - 1 := hcardD
      _ ≤ 1 := by omega
  have h1x : 1 ≤ degC G K x := by
    rw [hdegKx]; have := hmin x hxC1; omega
  have h1y : 1 ≤ degC G K y := by
    rw [hdegKy]; have := hmin y hyC1; omega
  rcases h6 K hKcard hKconn x hxK y hyK hxy h1x h1y hminKxy hlowK with hx | hy
  · exact hamFromStart_prepend C1 a x hcard7 ha hxadj hx
  · exact hamFromStart_prepend C1 a y hcard7 ha hyadj hy

/-! ## 7. Assembly: the s3 window from `SixEndpoint` -/

/-- `h9` from `SixEndpoint` + `SevenB` (with `SevenMin3` unconditional, Resid10). -/
theorem h9_of_sixEndpoint (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    (h6 : SixEndpoint G) (hB : ∀ C1 : Finset V, SevenB G C1) :
    ∀ (u : V) (C1 : Finset V), ResidHyps G z u C1 → Fintype.card V ≤ 9 →
      ¬ RuleC G C1 u → HasHamPathFromNuCellA G C1 u :=
  h9_of_seven G z (sevenP3_of_sixEndpoint G h6) hB (sevenMin3_uncond G)

/-- `PosaResidualMin` from `SixEndpoint`, `SevenB`, `hbig`, `StepLowPath`. -/
theorem posaResidualMin_of_sixEndpoint (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    (h6 : SixEndpoint G) (hB : ∀ C1 : Finset V, SevenB G C1)
    (hbig : ∀ (u : V) (C1 : Finset V), ResidHyps G z u C1 → 10 ≤ Fintype.card V →
      ¬ HasHamPathFromNuCellA G C1 u →
      (∃ w ∈ C1, PathCoversMissing G C1 u w) → RuleC G C1 u)
    (hLow : StepLowPath G z) : PosaResidualMin G z :=
  posaResidualMin_of_split G z (h9_of_sixEndpoint G z h6 hB) hbig hLow

/-- **s3 window closure from `SixEndpoint`, `SevenB`, `hbig`, `StepLowPath`.** -/
theorem delZ_s3_9to13_of_sixEndpoint [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hdz : G.degree z < 3) (hn9 : 9 ≤ Fintype.card V) (hn13 : Fintype.card V ≤ 13)
    (hnot2 : ¬ IsTwoConnected G)
    (h6 : SixEndpoint G) (hB : ∀ C1 : Finset V, SevenB G C1)
    (hbig : ∀ (u : V) (C1 : Finset V), ResidHyps G z u C1 → 10 ≤ Fintype.card V →
      ¬ HasHamPathFromNuCellA G C1 u →
      (∃ w ∈ C1, PathCoversMissing G C1 u w) → RuleC G C1 u)
    (hLow : StepLowPath G z) :
    IsTraceable G ∨ (6 : ℝ) ≤ Ls G :=
  delZ_s3_9to13_of_split G hConn z hrest hdz hn9 hn13 hnot2
    (h9_of_sixEndpoint G z h6 hB) hbig hLow

end WOWII190
