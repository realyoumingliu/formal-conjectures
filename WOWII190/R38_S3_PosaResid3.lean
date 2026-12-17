import WOWII190.R38_S3_PosaResid2
import WOWII190.R38_Posa_Rotation
import WOWII190.R38_CellA_Core

/-!
# `R38_S3_PosaResid3.lean` — s3 wrap-up (session 3): new `extN` criteria, rule closure,
`BadResidual` interface, and the right-rotation endpoint exclusion

Everything here is proved (0 sorry, no new axioms, no `native_decide`).
`PosaResidualMin` (`R38_S3_PosaResid2.lean`) is **still the single open obligation**;
this file

1. gives cardinality criteria for `extN` of an edge (`extN_pair_card_ge`,
   `extN_pair_ge_six`, `extN_pair_ge_six_of_deg_five`) and of a connected triple
   (`extN_triple_subset`, `extN_triple_ge_six`);
2. proves a rule-based closure `posaResidualMin_of_rules3` whose three rules are
   computationally verified to cover the 135 residual instances:
   * a good adjacent pair (`deg x + deg y - |N x ∩ N y| >= 8`) — covers 132/135
     (the `deg 5, c = 0` sub-rule already covers 127/135);
   * a connected triple in `C1` with `|N x ∪ N y ∪ N w| >= 9` — covers the
     `HCQQThi` family;
   * a `{u, x, y}` triple (`u ~ x ~ y`) with `|N u ∪ N x ∪ N y| >= 9` — covers
     `G?BvUo`;
3. isolates the exact use of `¬ HasHamPathFromNuCellA` as `BadResidual G z`
   (every *witness-free* residual context is traceable from `A`) and proves
   `PosaResidualMin G z ↔ BadResidual G z` and `hPosa_of_badResidual`;
4. formalises the right-rotation fact used by the computational analysis:
   right-rotation endpoints of a longest `A`-starting path avoid the
   neighbourhood of the missing vertex `w`
   (`rotReachable_rev_not_adj_missing`).
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## 1. `extN` of an edge: cardinality criteria -/

/-- For an edge `x ~ y`, `extN G {x, y}` contains the two erased neighbourhoods
`(N x).erase y` and `(N y).erase x`. -/
lemma extN_pair_subset_union (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    (G.neighborFinset x).erase y ∪ (G.neighborFinset y).erase x ⊆ extN G {x, y} := by
  classical
  intro v hv
  rw [mem_extN]
  rw [Finset.mem_union] at hv
  rcases hv with h | h
  · rw [Finset.mem_erase] at h
    obtain ⟨hvy, hvx⟩ := h
    have hvxN : G.Adj x v := (G.mem_neighborFinset x v).mp hvx
    have hv_ne_x : v ≠ x := fun h' => G.loopless.irrefl x (h' ▸ hvxN)
    refine ⟨?_, x, Finset.mem_insert_self x _, hvxN⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hv_ne_x, hvy⟩
  · rw [Finset.mem_erase] at h
    obtain ⟨hvx, hvy⟩ := h
    have hvyN : G.Adj y v := (G.mem_neighborFinset y v).mp hvy
    have hv_ne_y : v ≠ y := fun h' => G.loopless.irrefl y (h' ▸ hvyN)
    refine ⟨?_, y, by simp, hvyN⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hvx, hv_ne_y⟩

/-- The two erased neighbourhoods of an edge intersect exactly in `N x ∩ N y`. -/
lemma extN_pair_inter_eq (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    (G.neighborFinset x).erase y ∩ (G.neighborFinset y).erase x =
      G.neighborFinset x ∩ G.neighborFinset y := by
  classical
  ext v
  constructor
  · intro hv
    rw [Finset.mem_inter, Finset.mem_erase, Finset.mem_erase] at hv
    obtain ⟨⟨-, hvx⟩, ⟨-, hvy⟩⟩ := hv
    exact Finset.mem_inter.mpr ⟨hvx, hvy⟩
  · intro hv
    rw [Finset.mem_inter] at hv
    obtain ⟨hvx, hvy⟩ := hv
    have hvx' : G.Adj x v := (G.mem_neighborFinset x v).mp hvx
    have hvy' : G.Adj y v := (G.mem_neighborFinset y v).mp hvy
    refine Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨?_, hvx⟩,
      Finset.mem_erase.mpr ⟨?_, hvy⟩⟩
    · intro h'; rw [h'] at hvy'; exact G.loopless.irrefl y hvy'
    · intro h'; rw [h'] at hvx'; exact G.loopless.irrefl x hvx'

/-- Cardinality lower bound for `extN G {x, y}` of an edge:
`|extN {x,y}| >= deg x + deg y - |N x ∩ N y| - 2`. -/
lemma extN_pair_card_ge (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V}
    (hxy : G.Adj x y) :
    G.degree x + G.degree y - (G.neighborFinset x ∩ G.neighborFinset y).card - 2
      ≤ (extN G {x, y}).card := by
  classical
  set s := (G.neighborFinset x).erase y with hs
  set t := (G.neighborFinset y).erase x with ht
  have hyNx : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).mpr hxy
  have hxNy : x ∈ G.neighborFinset y := (G.mem_neighborFinset y x).mpr hxy.symm
  have hdx1 : 1 ≤ G.degree x := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨y, hyNx⟩
  have hdy1 : 1 ≤ G.degree y := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨x, hxNy⟩
  have hscard : s.card = G.degree x - 1 := by
    rw [hs, Finset.card_erase_of_mem hyNx, G.card_neighborFinset_eq_degree]
  have htcard : t.card = G.degree y - 1 := by
    rw [ht, Finset.card_erase_of_mem hxNy, G.card_neighborFinset_eq_degree]
  have hinter : s ∩ t = G.neighborFinset x ∩ G.neighborFinset y := extN_pair_inter_eq G x y
  have hu := Finset.card_union_add_card_inter s t
  have hsub := extN_pair_subset_union G x y
  have hle := Finset.card_le_card hsub
  have hU : (s ∪ t).card = s.card + t.card - (s ∩ t).card := by omega
  rw [hinter] at hU
  rw [hscard, htcard] at hU
  have hc0x : (G.neighborFinset x ∩ G.neighborFinset y).card ≤ G.degree x := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_le_card Finset.inter_subset_left
  have hc0y : (G.neighborFinset x ∩ G.neighborFinset y).card ≤ G.degree y := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_le_card Finset.inter_subset_right
  have step : G.degree x + G.degree y - (G.neighborFinset x ∩ G.neighborFinset y).card - 2
      ≤ (G.degree x - 1) + (G.degree y - 1) -
        (G.neighborFinset x ∩ G.neighborFinset y).card := by omega
  rw [hU] at hle
  exact le_trans step hle

/-- Good-pair criterion: an edge `x ~ y` with
`8 <= deg x + deg y - |N x ∩ N y|` already has `>= 6` external neighbours. -/

lemma extN_pair_ge_six (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V}
    (hxy : G.Adj x y)
    (h : 8 ≤ G.degree x + G.degree y -
      (G.neighborFinset x ∩ G.neighborFinset y).card) :
    6 ≤ (extN G {x, y}).card := by
  have := extN_pair_card_ge G hxy
  omega

/-- The dominant residual rule: a degree-`5` vertex `x` and an adjacent `y` with
`3 <= deg y` and no common neighbour (`N x ∩ N y = ∅`) give `|extN {x,y}| >= 6`
(computationally: 127/135 residual instances). -/
lemma extN_pair_ge_six_of_deg_five (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V}
    (hxy : G.Adj x y) (hdx : G.degree x = 5) (hdy : 3 ≤ G.degree y)
    (hno : G.neighborFinset x ∩ G.neighborFinset y = ∅) :
    6 ≤ (extN G {x, y}).card := by
  apply extN_pair_ge_six G hxy
  rw [hno, hdx]
  simp
  omega

/-! ## 2. `extN` of a connected triple -/

/-- For a connected triple `x ~ y ~ w` (`x ≠ w`), `extN G {x,y,w}` contains
`(N x ∪ N y ∪ N w) \ {x, y, w}`. -/
lemma extN_triple_subset (G : SimpleGraph V) [DecidableRel G.Adj] (x y w : V) :
    (G.neighborFinset x ∪ G.neighborFinset y ∪ G.neighborFinset w) \ {x, y, w}
      ⊆ extN G {x, y, w} := by
  classical
  intro v hv
  rw [Finset.mem_sdiff] at hv
  obtain ⟨hvU, hvnot⟩ := hv
  rw [Finset.mem_union, Finset.mem_union] at hvU
  rw [mem_extN]
  refine ⟨hvnot, ?_⟩
  rcases hvU with (h | h) | h
  · exact ⟨x, by simp, (G.mem_neighborFinset x v).mp h⟩
  · exact ⟨y, by simp, (G.mem_neighborFinset y v).mp h⟩
  · exact ⟨w, by simp, (G.mem_neighborFinset w v).mp h⟩

/-- Removing three distinct elements from a finset containing them drops the card by 3. -/
lemma card_sdiff_three (s : Finset V) {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hsub : ({a, b, c} : Finset V) ⊆ s) :
    (s \ {a, b, c}).card = s.card - 3 := by
  classical
  have hTcard : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  have hunion : (s \ {a, b, c}) ∪ {a, b, c} = s := Finset.sdiff_union_of_subset hsub
  have hdisj : Disjoint (s \ {a, b, c}) {a, b, c} := by
    rw [Finset.disjoint_left]
    intro v hv hvT
    exact (Finset.mem_sdiff.mp hv).2 hvT
  have hc := Finset.card_union_of_disjoint hdisj
  rw [hunion, hTcard] at hc
  omega

/-- Good-triple criterion: a connected triple `x ~ y ~ w` (`x ≠ w`) with
`|N x ∪ N y ∪ N w| >= 9` has `>= 6` external neighbours. -/
lemma extN_triple_ge_six (G : SimpleGraph V) [DecidableRel G.Adj] {x y w : V}
    (hxy : G.Adj x y) (hyw : G.Adj y w) (hxw : x ≠ w)
    (h9 : 9 ≤ (G.neighborFinset x ∪ G.neighborFinset y ∪ G.neighborFinset w).card) :
    6 ≤ (extN G {x, y, w}).card := by
  classical
  set U := G.neighborFinset x ∪ G.neighborFinset y ∪ G.neighborFinset w with hU
  have hsub : ({x, y, w} : Finset V) ⊆ U := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with h | h | h
    · rw [h]
      exact Finset.mem_union_left _
        (Finset.mem_union_right _ ((G.mem_neighborFinset y x).mpr hxy.symm))
    · rw [h]
      exact Finset.mem_union_left _
        (Finset.mem_union_left _ ((G.mem_neighborFinset x y).mpr hxy))
    · rw [h]
      exact Finset.mem_union_left _
        (Finset.mem_union_right _ ((G.mem_neighborFinset y w).mpr hyw))
  have hcard := card_sdiff_three U hxy.ne hxw hyw.ne hsub
  have hsub2 := extN_triple_subset G x y w
  have hle := Finset.card_le_card hsub2
  rw [hcard] at hle
  omega

/-! ## 3. Rule-based closure of `PosaResidualMin` -/

/-- **Rule-based closure** (new rule set): if every residual context admits one of
(a) an adjacent pair with `deg x + deg y - |N x ∩ N y| >= 8`,
(b) a connected triple in `C1` with `|N x ∪ N y ∪ N w| >= 9`,
(c) a `{u, x, y}` triple (`u ~ x ~ y`) with `|N u ∪ N x ∪ N y| >= 9`,
then `PosaResidualMin G z`. -/
theorem posaResidualMin_of_rules3 (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    (h : ∀ (u : V) (C1 : Finset V), C1 = (Finset.univ.erase u).erase z →
      G.Adj u z → IsConnectedSet G C1 → G.degree z = 1 →
      (∀ v : V, v ≠ z → 3 ≤ G.degree v) →
      9 ≤ Fintype.card V → Fintype.card V ≤ 11 →
      ¬ HasHamPathFromNuCellA G C1 u →
      (∀ v : V, G.degree v ≤ 5) →
      ((G.neighborFinset u ∩ C1).card = 2 ∨ (G.neighborFinset u ∩ C1).card = 3) →
      C1.card + 2 * (G.neighborFinset u ∩ C1).card ≤ 14 →
      (∃ x ∈ C1, ∃ y ∈ C1, G.Adj x y ∧ 8 ≤ G.degree x + G.degree y -
          (G.neighborFinset x ∩ G.neighborFinset y).card) ∨
      (∃ x ∈ C1, ∃ y ∈ C1, ∃ w ∈ C1, G.Adj x y ∧ G.Adj y w ∧ x ≠ w ∧
          9 ≤ (G.neighborFinset x ∪ G.neighborFinset y ∪ G.neighborFinset w).card) ∨
      (∃ x ∈ C1, ∃ y ∈ C1, G.Adj u x ∧ G.Adj x y ∧
          9 ≤ (G.neighborFinset u ∪ G.neighborFinset x ∪ G.neighborFinset y).card)) :
    PosaResidualMin G z := by
  intro u C1 hC1eq huz hC1conn hdz1 hrest hn9 hn11 hHP hle5 hA23 h14
  have huC1 : u ∉ C1 := by
    rw [hC1eq]; intro hh
    exact (Finset.mem_erase.mp (Finset.mem_erase.mp hh).2).1 rfl
  rcases h u C1 hC1eq huz hC1conn hdz1 hrest hn9 hn11 hHP hle5 hA23 h14 with
    hpair | htri | hutri
  · obtain ⟨x, hxC1, y, hyC1, hxy, h8⟩ := hpair
    have hxne : x ≠ y := hxy.ne
    refine ⟨{x, y}, ?_, ⟨x, Finset.mem_insert_self x _⟩,
      connected_induce_pair G hxy, extN_pair_ge_six G hxy h8⟩
    rw [Finset.card_pair hxne]; omega
  · obtain ⟨x, hxC1, y, hyC1, w, hwC1, hxy, hyw, hxw, h9⟩ := htri
    refine ⟨{x, y, w}, ?_, ⟨x, Finset.mem_insert_self x _⟩,
      connected_induce_triple_path G hxy hyw hxw, extN_triple_ge_six G hxy hyw hxw h9⟩
    have hcard : ({x, y, w} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hxy.ne, hxw]), Finset.card_pair hyw.ne]
    omega
  · obtain ⟨x, hxC1, y, hyC1, hux, hxy, h9⟩ := hutri
    have hune_y : u ≠ y := fun hh => huC1 (hh ▸ hyC1)
    have hune_x : u ≠ x := hux.ne
    have hxne_y : x ≠ y := hxy.ne
    refine ⟨{u, x, y}, ?_, ⟨u, Finset.mem_insert_self u _⟩,
      connected_induce_triple_path G hux hxy hune_y, ?_⟩
    · have hcard : ({u, x, y} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hune_x, hune_y]),
          Finset.card_pair hxne_y]
      omega
    · exact extN_triple_ge_six G hux hxy hune_y h9

/-! ## 4. `BadResidual`: isolating the exact role of `¬ HasHamPathFromNuCellA` -/

/-- **Bad residual context**: `PosaResidualMin`'s hypotheses *without*
`¬ HasHamPathFromNuCellA`, assuming instead that *no* connected `D₀` of size `<= 3` has
`>= 6` external neighbours; the conclusion is that the context is traceable from `A`
(`HasHamPathFromNuCellA`).  `PosaResidualMin G z ↔ BadResidual G z` (below). -/
def BadResidual (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) : Prop :=
  ∀ (u : V) (C1 : Finset V), C1 = (Finset.univ.erase u).erase z →
    G.Adj u z → IsConnectedSet G C1 → G.degree z = 1 →
    (∀ v : V, v ≠ z → 3 ≤ G.degree v) →
    9 ≤ Fintype.card V → Fintype.card V ≤ 11 →
    (∀ v : V, G.degree v ≤ 5) →
    ((G.neighborFinset u ∩ C1).card = 2 ∨ (G.neighborFinset u ∩ C1).card = 3) →
    C1.card + 2 * (G.neighborFinset u ∩ C1).card ≤ 14 →
    (∀ D₀ : Finset V, D₀.card ≤ 3 → D₀.Nonempty →
      (G.induce (D₀ : Set V)).Connected → (extN G D₀).card ≤ 5) →
    HasHamPathFromNuCellA G C1 u

/-- `PosaResidualMin G z` implies `BadResidual G z`. -/
theorem badResidual_of_posaResidualMin (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    (hR : PosaResidualMin G z) : BadResidual G z := by
  intro u C1 hC1eq huz hconn hdz1 hrest hn9 hn11 hle5 hA23 h14 hno
  by_contra hHP
  obtain ⟨D₀, h1, h2, h3, h4⟩ :=
    hR u C1 hC1eq huz hconn hdz1 hrest hn9 hn11 hHP hle5 hA23 h14
  exact absurd h4 (by have := hno D₀ h1 h2 h3; omega)

/-- `BadResidual G z` implies `PosaResidualMin G z`. -/
theorem posaResidualMin_of_badResidual (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    (hB : BadResidual G z) : PosaResidualMin G z := by
  intro u C1 hC1eq huz hconn hdz1 hrest hn9 hn11 hHP hle5 hA23 h14
  by_contra hcon
  have hno : ∀ D₀ : Finset V, D₀.card ≤ 3 → D₀.Nonempty →
      (G.induce (D₀ : Set V)).Connected → (extN G D₀).card ≤ 5 := by
    intro D₀ h1 h2 h3
    by_contra h5
    have h6 : 6 ≤ (extN G D₀).card := by omega
    exact hcon ⟨D₀, h1, h2, h3, h6⟩
  exact hHP (hB u C1 hC1eq huz hconn hdz1 hrest hn9 hn11 hle5 hA23 h14 hno)

/-- **Exact reformulation of the open obligation**:
`PosaResidualMin` holds iff every witness-free residual context is traceable from `A`. -/
theorem posaResidualMin_iff_badResidual (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) :
    PosaResidualMin G z ↔ BadResidual G z :=
  ⟨badResidual_of_posaResidualMin G z, posaResidualMin_of_badResidual G z⟩

/-- The `hPosa` slot of `Theorem_S3_N9to13_Final.delZ_s3_9to13`, closed from
`BadResidual G z`. -/
theorem hPosa_of_badResidual (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hdz : G.degree z < 3) (hn9 : 9 ≤ Fintype.card V) (hn13 : Fintype.card V ≤ 13)
    (hnot2 : ¬ IsTwoConnected G) (hB : BadResidual G z) :
    ∀ (u : V) (C1 : Finset V), C1 = (Finset.univ.erase u).erase z →
      G.Adj u z → IsConnectedSet G C1 → G.degree z = 1 → Fintype.card V ≤ 11 →
      ¬ HasHamPathFromNuCellA G C1 u → (6 : ℝ) ≤ Ls G :=
  hPosa_of_posaResidualMin G hConn z hrest hdz hn9 hn13 hnot2
    (posaResidualMin_of_badResidual G z hB)

/-! ## 5. Right-rotation endpoints avoid the missing vertex's neighbourhood -/

/-- For a path `P`, `Set.range P.reverse.f = Set.range P.f`. -/
lemma range_reverse_f (G : SimpleGraph V) {k : ℕ} (P : PathVec G k) :
    Set.range P.reverse.f = Set.range P.f := by
  ext v
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i.rev, by simpa [PathVec.reverse] using hi⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j.rev, by simp [PathVec.reverse]⟩

/-- **Right-rotation endpoint exclusion**: let `P` be a path of `G` inside `C` whose start
`P.f 0` is adjacent to `u`, and let `w ∈ C` be the (unique) vertex outside `P`'s range.
If `¬ HasHamPathFromNuCellA G C u`, then no right-rotation endpoint of `P`
(`RotReachable P.reverse r`) is adjacent to `w`: appending `w` to the rotated path would
give a Hamilton path of `C` starting at `P.f 0 ∈ N(u)`. -/
lemma rotReachable_rev_not_adj_missing (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (u w : V) (P : PathVec G (C.card - 2))
    (hPcov : ∀ i : Fin ((C.card - 2) + 1), P.f i ∈ C)
    (hsurj : ∀ v ∈ C, v = w ∨ ∃ i : Fin ((C.card - 2) + 1), P.f i = v)
    (hwC : w ∈ C)
    (hwout : w ∉ Set.range P.f)
    (hcard3 : 3 ≤ C.card)
    (hu : G.Adj u (P.f 0))
    (hHP : ¬ HasHamPathFromNuCellA G C u)
    {r : V} (hr : RotReachable P.reverse r) :
    ¬ G.Adj r w := by
  classical
  intro hrw
  obtain ⟨Q, hQ, hQ0⟩ := hr
  have hQlast : Q.f (Fin.last (C.card - 2)) = P.f 0 := by
    have h1 := posaRotPath_last P.reverse hQ
    rw [PathVec.reverse_last] at h1
    exact h1
  have hrangeQ : Set.range Q.f = Set.range P.f := by
    have h1 := posaRotPath_range P.reverse hQ
    rw [range_reverse_f] at h1
    exact h1
  let Qh : PathVec G (C.card - 2) := Q.reverse
  have hQh0 : Qh.f 0 = P.f 0 := by
    have h1 : Qh.f 0 = Q.f (Fin.last (C.card - 2)) := by
      simp only [Qh, PathVec.reverse_zero]
    rw [h1, hQlast]
  have hQhlast : Qh.f (Fin.last (C.card - 2)) = r := by
    have h1 : Qh.f (Fin.last (C.card - 2)) = Q.f 0 := by
      simp only [Qh, PathVec.reverse_last]
    rw [h1, hQ0]
  have hrangeQh : Set.range Qh.f = Set.range P.f := by
    have h1 : Set.range Qh.f = Set.range Q.f := range_reverse_f G Q
    rw [h1, hrangeQ]
  have hlt1 : ∀ i : Fin ((C.card - 1) + 1), i.1 ≠ C.card - 1 →
      i.1 < (C.card - 2) + 1 := by
    intro i hi
    have h1 : i.1 < (C.card - 1) + 1 := i.2
    omega
  let g : Fin ((C.card - 1) + 1) → V := fun i =>
    if h : i.1 = C.card - 1 then w else Qh.f ⟨i.1, hlt1 i h⟩
  have hg_notlast : ∀ (i : Fin ((C.card - 1) + 1)) (hi : i.1 ≠ C.card - 1),
      g i = Qh.f ⟨i.1, hlt1 i hi⟩ := by
    intro i hi
    dsimp only [g]
    rw [dif_neg hi]
  have hg_last : ∀ i : Fin ((C.card - 1) + 1), i.1 = C.card - 1 → g i = w := by
    intro i hi
    dsimp only [g]
    rw [dif_pos hi]
  have hginj : Function.Injective g := by
    intro i j hij
    by_cases hi : i.1 = C.card - 1 <;> by_cases hj : j.1 = C.card - 1
    · rw [hg_last i hi, hg_last j hj] at hij
      exact Fin.ext (hi.trans hj.symm)
    · rw [hg_last i hi, hg_notlast j hj] at hij
      exfalso
      apply hwout
      have hmem : Qh.f ⟨j.1, hlt1 j hj⟩ ∈ Set.range Qh.f := ⟨_, rfl⟩
      rw [hrangeQh] at hmem
      exact hij.symm ▸ hmem
    · rw [hg_notlast i hi, hg_last j hj] at hij
      exfalso
      apply hwout
      have hmem : Qh.f ⟨i.1, hlt1 i hi⟩ ∈ Set.range Qh.f := ⟨_, rfl⟩
      rw [hrangeQh] at hmem
      exact hij ▸ hmem
    · rw [hg_notlast i hi, hg_notlast j hj] at hij
      have h := Qh.inj hij
      have hv : i.1 = j.1 := congrArg (fun t : Fin ((C.card - 2) + 1) => t.1) h
      exact Fin.ext hv
  have hgadj : ∀ i : Fin (C.card - 1), G.Adj (g i.castSucc) (g i.succ) := by
    intro i
    have hi2 : i.1 < (C.card - 1) := i.2
    by_cases hi : i.1 = C.card - 2
    · have hsl : i.castSucc.1 = C.card - 2 := by simp [hi]
      have hs : i.succ.1 = C.card - 1 := by simp [hi]; omega
      have hn1 : i.castSucc.1 ≠ C.card - 1 := by omega
      have hgc : g i.castSucc = r := by
        rw [hg_notlast i.castSucc hn1]
        have e : (⟨i.castSucc.1, hlt1 i.castSucc hn1⟩ : Fin ((C.card - 2) + 1)) =
            Fin.last (C.card - 2) := by
          apply Fin.ext
          simp [hi]
        rw [e, hQhlast]
      have hgs : g i.succ = w := hg_last i.succ hs
      rw [hgc, hgs]
      exact hrw
    · have hlt : i.1 < C.card - 2 := by omega
      let i' : Fin (C.card - 2) := ⟨i.1, hlt⟩
      have hn1 : i.castSucc.1 ≠ C.card - 1 := by simp; omega
      have hn2 : i.succ.1 ≠ C.card - 1 := by simp; omega
      have hgc : g i.castSucc = Qh.f i'.castSucc := by
        rw [hg_notlast i.castSucc hn1]
        congr 1
      have hgs : g i.succ = Qh.f i'.succ := by
        rw [hg_notlast i.succ hn2]
        congr 1
      rw [hgc, hgs]
      exact Qh.adj i'
  let R : PathVec G (C.card - 1) := ⟨g, hginj, hgadj⟩
  have hRcov : ∀ i : Fin ((C.card - 1) + 1), R.f i ∈ C := by
    intro i
    change g i ∈ C
    by_cases hi : i.1 = C.card - 1
    · rw [hg_last i hi]; exact hwC
    · rw [hg_notlast i hi]
      have hmem : Qh.f ⟨i.1, hlt1 i hi⟩ ∈ Set.range Qh.f := ⟨_, rfl⟩
      rw [hrangeQh] at hmem
      obtain ⟨j, hj⟩ := hmem
      rw [← hj]
      exact hPcov j
  have hRsurj : ∀ v ∈ C, ∃ i : Fin ((C.card - 1) + 1), R.f i = v := by
    intro v hv
    rcases hsurj v hv with hv' | ⟨j, hj⟩
    · rw [hv']
      refine ⟨⟨C.card - 1, by omega⟩, ?_⟩
      change g ⟨C.card - 1, by omega⟩ = w
      exact hg_last ⟨C.card - 1, by omega⟩ rfl
    · have hmem : v ∈ Set.range Qh.f := by
        rw [hrangeQh]; exact ⟨j, hj⟩
      obtain ⟨l, hl⟩ := hmem
      have hl2 : l.1 < (C.card - 2) + 1 := l.2
      have hle' : l.1 < (C.card - 1) + 1 := by omega
      have hne : l.1 ≠ C.card - 1 := by omega
      refine ⟨⟨l.1, hle'⟩, ?_⟩
      change g ⟨l.1, hle'⟩ = v
      rw [hg_notlast ⟨l.1, hle'⟩ hne]
      have e : (⟨l.1, hlt1 ⟨l.1, hle'⟩ hne⟩ : Fin ((C.card - 2) + 1)) = l := by
        apply Fin.ext; simp
      rw [e, hl]
  have hR0 : G.Adj u (R.f 0) := by
    have hne : (0 : Fin ((C.card - 1) + 1)).1 ≠ C.card - 1 := by
      rw [Fin.val_zero]; omega
    change G.Adj u (g 0)
    rw [hg_notlast 0 hne]
    have e : (⟨(0 : Fin ((C.card - 1) + 1)).1, hlt1 0 hne⟩ : Fin ((C.card - 2) + 1)) = 0 := by
      apply Fin.ext; simp
    rw [e, hQh0]
    exact hu
  exact hHP ⟨R, hRcov, hRsurj, hR0⟩

end WOWII190
