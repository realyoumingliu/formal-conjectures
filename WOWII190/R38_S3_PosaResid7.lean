import WOWII190.R38_S3_PosaResid6

/-!
# R38_S3_PosaResid7.lean — s3 wrap-up (session 7)

`PosaResidualMin` / `StepMissing` / `StepLowPath` are still open.  This file **splits the
`|V| = 9` piece `h9` of `stepMissing_of_split`** (R38_S3_PosaResid6) into three abstract
statements about a 7-element vertex set `C1` (`SevenP3`, `SevenB`, `SevenMin3`) and proves
the reduction `h9_of_seven`, plus the assembled (`posaResidualMin_of_splitSeven`,
`delZ_s3_9to13_of_splitSeven`).

Abstract statements (all with `C1.card = 7`, `IsConnectedSet G C1`, and
`degC G C1 x = |N_G(x) ∩ C1|`):

* `SevenP3`   — `2 ≤ degC x` for all `x ∈ C1`, at most two vertices of `degC`-degree `2`,
  `degC a = 2`  ⟹  Hamilton path of `C1` starting at `a`.
* `SevenB`    — `A ⊆ C1`, `|A| = 3`, `degC a = 2` on `A`, `3 ≤ degC b` on `C1 \ A`, and
  "`C1 \ A` is not covered by `N x ∪ N y` for any edge `x ~ y` with `x ∈ A`"
  ⟹  Hamilton path of `C1` starting in `A`.
* `SevenMin3` — `3 ≤ degC x` for all `x ∈ C1`, `A ⊆ C1`, `|A| ∈ {2,3}`, and
  "no edge `x ~ y` (`x ∈ A`) dominates `C1`" (`∃ v ∈ C1`, `v ∉ {x,y}`, `v ≁ x`, `v ≁ y`)
  ⟹  Hamilton path of `C1` starting in `A`.

Exhaustive verification on the networkx 7-vertex atlas (`s3/an_n9_*.py`, session 7):
`SevenP3` 351 instances / 0 violations; `SevenB` 62 instances / 0 violations (2 failures
without the `¬ RuleC` clause); `SevenMin3` 276 instances / 0 violations.  Also verified:
`h9` itself on all 4821 residual `(G, A)` pairs at `n = 9` (203 `¬ RuleC` pairs, all with
an `A`-starting Hamilton path — `s3/an_n9exhaust.py`).

0 `sorry`, 0 new axioms, no `native_decide`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## 1. `C1`-internal degree and pinned-start Hamilton paths -/

/-- Number of neighbours of `x` inside `C1` (the degree of `x` in `G[C1]`). -/
def degC (G : SimpleGraph V) [DecidableRel G.Adj] (C1 : Finset V) (x : V) : ℕ :=
  (G.neighborFinset x ∩ C1).card

/-- A Hamilton path of `C1` whose first vertex is `a`. -/
def HamFromStart (G : SimpleGraph V) [DecidableRel G.Adj] (C1 : Finset V) (a : V) : Prop :=
  ∃ P : PathVec G (C1.card - 1), (∀ i : Fin ((C1.card - 1) + 1), P.f i ∈ C1) ∧
    (∀ v ∈ C1, ∃ i : Fin ((C1.card - 1) + 1), P.f i = v) ∧ P.f 0 = a

/-- **SevenP3**: on 7 vertices with `min degree ≥ 2` and at most two vertices of degree `2`,
every degree-`2` vertex starts a Hamilton path. -/
def SevenP3 (G : SimpleGraph V) [DecidableRel G.Adj] (C1 : Finset V) : Prop :=
  C1.card = 7 → IsConnectedSet G C1 →
    (∀ x ∈ C1, 2 ≤ degC G C1 x) →
    (Finset.univ.filter (fun x : V => x ∈ C1 ∧ degC G C1 x = 2)).card ≤ 2 →
    ∀ a ∈ C1, degC G C1 a = 2 → HamFromStart G C1 a

/-- **SevenB**: three degree-`2` vertices `A`, the rest of `C1` of degree `≥ 3`, and no edge
from `A` covers `C1 \ A`  ⟹  a Hamilton path of `C1` starts in `A`. -/
def SevenB (G : SimpleGraph V) [DecidableRel G.Adj] (C1 : Finset V) : Prop :=
  C1.card = 7 → IsConnectedSet G C1 →
    ∀ A : Finset V, A ⊆ C1 → A.card = 3 →
      (∀ a ∈ A, degC G C1 a = 2) →
      (∀ b ∈ C1, b ∉ A → 3 ≤ degC G C1 b) →
      (∀ x ∈ A, ∀ y ∈ C1, G.Adj x y →
        ∃ b ∈ C1, b ∉ A ∧ ¬ G.Adj x b ∧ ¬ G.Adj y b) →
      ∃ a ∈ A, HamFromStart G C1 a

/-- **SevenMin3**: `min degree ≥ 3` on 7 vertices, `A ⊆ C1` of size `2` or `3`, and no edge
from `A` dominates `C1`  ⟹  a Hamilton path of `C1` starts in `A`. -/
def SevenMin3 (G : SimpleGraph V) [DecidableRel G.Adj] (C1 : Finset V) : Prop :=
  C1.card = 7 → IsConnectedSet G C1 →
    (∀ x ∈ C1, 3 ≤ degC G C1 x) →
    ∀ A : Finset V, A ⊆ C1 → (A.card = 2 ∨ A.card = 3) →
      (∀ x ∈ A, ∀ y ∈ C1, G.Adj x y →
        ∃ v ∈ C1, v ≠ x ∧ v ≠ y ∧ ¬ G.Adj x v ∧ ¬ G.Adj y v) →
      ∃ a ∈ A, HamFromStart G C1 a

/-! ## 2. Degree arithmetic inside the cell -/

/-- `G.degree x = degC x` for `x ∈ C1` non-adjacent to `u`. -/
lemma degree_eq_degC_of_not_adj (G : SimpleGraph V) [DecidableRel G.Adj] (u z : V)
    (C1 : Finset V) (hC1eq : C1 = (Finset.univ.erase u).erase z) (huz : G.Adj u z)
    (hdz1 : G.degree z = 1) {x : V} (hx : x ∈ C1) (hux : ¬ G.Adj u x) :
    G.degree x = degC G C1 x := by
  classical
  have hsub : G.neighborFinset x ⊆ C1 := by
    intro v hv
    rcases Finset.mem_insert.mp (neighbor_subset_cellA G u z C1 hC1eq huz hdz1 hx hv) with hv_eq | hC
    · rw [hv_eq] at hv; exact absurd ((G.mem_neighborFinset x u).mp hv).symm hux
    · exact hC
  have hint : G.neighborFinset x ∩ C1 = G.neighborFinset x := Finset.inter_eq_left.mpr hsub
  rw [degC, ← G.card_neighborFinset_eq_degree, hint]

/-- `G.degree x = degC x + 1` for `x ∈ C1` adjacent to `u`. -/
lemma degree_eq_degC_add_one (G : SimpleGraph V) [DecidableRel G.Adj] (u z : V)
    (C1 : Finset V) (hC1eq : C1 = (Finset.univ.erase u).erase z) (huz : G.Adj u z)
    (hdz1 : G.degree z = 1) {x : V} (hx : x ∈ C1) (hux : G.Adj u x) :
    G.degree x = degC G C1 x + 1 := by
  classical
  have hsub := neighbor_subset_cellA G u z C1 hC1eq huz hdz1 hx
  have huin : u ∈ G.neighborFinset x := (G.mem_neighborFinset x u).mpr hux.symm
  have hnotin : u ∉ G.neighborFinset x ∩ C1 :=
    fun h => u_not_mem_C1 G u z C1 hC1eq (Finset.mem_inter.mp h).2
  have heq : G.neighborFinset x = insert u (G.neighborFinset x ∩ C1) := by
    ext v; constructor
    · intro hv
      rcases Finset.mem_insert.mp (hsub hv) with hveq | hC
      · rw [hveq]; exact Finset.mem_insert_self u _
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_inter.mpr ⟨hv, hC⟩))
    · intro hv
      rcases Finset.mem_insert.mp hv with hveq | h
      · rw [hveq]; exact huin
      · exact (Finset.mem_inter.mp h).1
  have h1 : (G.neighborFinset x).card = (G.neighborFinset x ∩ C1).card + 1 := by
    conv_lhs => rw [heq]
    rw [Finset.card_insert_of_notMem hnotin]
  rw [degC, ← G.card_neighborFinset_eq_degree]
  exact h1

/-! ## 3. `¬ RuleC` at `|V| = 9` gives an uncovered vertex of `C1 \ A` -/

/-- At `|V| = 9`, `RuleC G C1 u` says exactly that some edge `x ~ y` with `x ∈ A = N(u) ∩ C1`
covers `C1 \ A`.  Hence `¬ RuleC` yields a `b ∈ C1 \ A` adjacent to neither `x` nor `y`. -/
lemma exists_B_nonneighbor_of_not_ruleC (G : SimpleGraph V) [DecidableRel G.Adj] (u z : V)
    (C1 : Finset V) (hC1eq : C1 = (Finset.univ.erase u).erase z) (huz : G.Adj u z)
    (hcardV : Fintype.card V = 9) (hRC : ¬ RuleC G C1 u)
    {x y : V} (hxA : x ∈ G.neighborFinset u ∩ C1) (hy : y ∈ C1) (hxy : G.Adj x y) :
    ∃ b ∈ C1, b ∉ G.neighborFinset u ∩ C1 ∧ ¬ G.Adj x b ∧ ¬ G.Adj y b := by
  classical
  set A : Finset V := G.neighborFinset u ∩ C1 with hAdef
  have hx : x ∈ C1 := (Finset.mem_inter.mp hxA).2
  have hux : G.Adj u x := (G.mem_neighborFinset u x).mp (Finset.mem_inter.mp hxA).1
  by_contra hcon
  push Not at hcon
  have hcover : G.neighborFinset u ∪ G.neighborFinset x ∪ G.neighborFinset y = Finset.univ := by
    ext v; constructor
    · intro _; exact Finset.mem_univ v
    · intro _
      by_cases hvu : v = u
      · rw [hvu]
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          ((G.mem_neighborFinset x u).mpr hux.symm))
      · by_cases hvz : v = z
        · rw [hvz]
          exact Finset.mem_union_left _ (Finset.mem_union_left _
            ((G.mem_neighborFinset u z).mpr huz))
        · have hvC1 : v ∈ C1 := mem_C1_of_ne G u z C1 hC1eq hvu hvz
          have hmem : v ∈ A ∪ (C1 \ A) := by
            rw [cellA_union_sdiff G u C1]
            exact hvC1
          rcases Finset.mem_union.mp hmem with hvA | hvB
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_inter.mp hvA).1)
          · obtain ⟨hvC, hvA⟩ := Finset.mem_sdiff.mp hvB
            have hxv : G.Adj x v ∨ G.Adj y v := by
              by_cases h1 : G.Adj x v
              · exact Or.inl h1
              · exact Or.inr (hcon v hvC hvA h1)
            rcases hxv with h | h
            · exact Finset.mem_union_left _ (Finset.mem_union_right _
                ((G.mem_neighborFinset x v).mpr h))
            · exact Finset.mem_union_right _ ((G.mem_neighborFinset y v).mpr h)
  have hcard : (G.neighborFinset u ∪ G.neighborFinset x ∪ G.neighborFinset y).card = 9 := by
    rw [hcover, Finset.card_univ, hcardV]
  exact hRC ⟨x, hx, y, hy, hux, hxy, by omega⟩

/-! ## 4. The reduction: the three abstract statements give the `h9` slot -/

/-- **`h9` from `SevenP3`, `SevenB`, `SevenMin3`.** -/
theorem h9_of_seven (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    (hP3 : ∀ C1 : Finset V, SevenP3 G C1)
    (hB : ∀ C1 : Finset V, SevenB G C1)
    (hM3 : ∀ C1 : Finset V, SevenMin3 G C1) :
    ∀ (u : V) (C1 : Finset V), ResidHyps G z u C1 → Fintype.card V ≤ 9 →
      ¬ RuleC G C1 u → HasHamPathFromNuCellA G C1 u := by
  intro u C1 hres hcard9 hRC
  obtain ⟨hC1eq, huz, hconn, hdz1, hrest, hn9, hn11, hle5, hA23, h14⟩ := hres
  have hcardV : Fintype.card V = 9 := by omega
  have hC1card : C1.card = 7 := by
    have h := card_V_eq_of_cellA G u z C1 hC1eq huz
    omega
  set A : Finset V := G.neighborFinset u ∩ C1 with hAdef
  have hAsub : A ⊆ C1 := Finset.inter_subset_right
  have hxyz : ∀ x ∈ C1, x ≠ z := fun x hx h =>
    z_not_mem_C1 G u z C1 hC1eq (h ▸ hx)
  have hmemA : ∀ x ∈ C1, x ∈ A ↔ G.Adj u x := by
    intro x hx
    constructor
    · intro h; exact (G.mem_neighborFinset u x).mp (Finset.mem_inter.mp h).1
    · intro h; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u x).mpr h, hx⟩
  have hdegC2 : ∀ x ∈ C1, 2 ≤ degC G C1 x := by
    intro x hx
    have hdeg := hrest x (hxyz x hx)
    by_cases hux : G.Adj u x
    · rw [degree_eq_degC_add_one G u z C1 hC1eq huz hdz1 hx hux] at hdeg; omega
    · rw [degree_eq_degC_of_not_adj G u z C1 hC1eq huz hdz1 hx hux] at hdeg; omega
  have hdeg2A : ∀ x ∈ C1, degC G C1 x = 2 → x ∈ A := by
    intro x hx h2
    by_cases hux : G.Adj u x
    · exact (hmemA x hx).mpr hux
    · exfalso
      have hdeg := hrest x (hxyz x hx)
      rw [degree_eq_degC_of_not_adj G u z C1 hC1eq huz hdz1 hx hux] at hdeg
      omega
  have hdegC3B : ∀ x ∈ C1, x ∉ A → 3 ≤ degC G C1 x := by
    intro x hx hxA
    have hux : ¬ G.Adj u x := fun h => hxA ((hmemA x hx).mpr h)
    have hdeg := hrest x (hxyz x hx)
    rw [degree_eq_degC_of_not_adj G u z C1 hC1eq huz hdz1 hx hux] at hdeg
    omega
  set D2 : Finset V := Finset.univ.filter (fun x : V => x ∈ C1 ∧ degC G C1 x = 2) with hD2
  have hD2sub : D2 ⊆ A := by
    intro x hx
    rw [hD2, Finset.mem_filter] at hx
    exact hdeg2A x hx.2.1 hx.2.2
  have hD2le : D2.card ≤ 3 := by
    refine le_trans (Finset.card_le_card hD2sub) ?_
    rcases hA23 with h | h <;> omega
  have finish : ∀ a : V, a ∈ A → HamFromStart G C1 a → HasHamPathFromNuCellA G C1 u := by
    rintro a ha ⟨P, hcov, hsurj, hP0⟩
    have haC1 : a ∈ C1 := hAsub ha
    have hua : G.Adj u a := (hmemA a haC1).mp ha
    exact ⟨P, hcov, hsurj, by rw [hP0]; exact hua⟩
  have hnc : ∀ x ∈ A, ∀ y ∈ C1, G.Adj x y →
      ∃ b ∈ C1, b ∉ A ∧ ¬ G.Adj x b ∧ ¬ G.Adj y b := by
    intro x hxA y hy hxy
    exact exists_B_nonneighbor_of_not_ruleC G u z C1 hC1eq huz hcardV hRC hxA hy hxy
  by_cases hD2zero : D2.card = 0
  · have hmin3 : ∀ x ∈ C1, 3 ≤ degC G C1 x := by
      intro x hx
      have h2 := hdegC2 x hx
      by_contra hlt
      push Not at hlt
      have hx2 : degC G C1 x = 2 := by omega
      have hmem : x ∈ D2 := by
        rw [hD2, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hx, hx2⟩
      have : 0 < D2.card := Finset.card_pos.mpr ⟨x, hmem⟩
      omega
    have hnd : ∀ x ∈ A, ∀ y ∈ C1, G.Adj x y →
        ∃ v ∈ C1, v ≠ x ∧ v ≠ y ∧ ¬ G.Adj x v ∧ ¬ G.Adj y v := by
      intro x hxA y hy hxy
      obtain ⟨b, hbC1, hbA, hxb, hyb⟩ := hnc x hxA y hy hxy
      have hbx : b ≠ x := fun h => hbA (h ▸ hxA)
      have hby : b ≠ y := by
        intro h; rw [h] at hxb; exact hxb hxy
      exact ⟨b, hbC1, hbx, hby, hxb, hyb⟩
    obtain ⟨a, haA, hham⟩ := hM3 C1 hC1card hconn hmin3 A hAsub hA23 hnd
    exact finish a haA hham
  · have hD2pos : 0 < D2.card := Finset.card_pos.mpr (Finset.card_ne_zero.mp hD2zero)
    by_cases hD2three : D2.card = 3
    · have hAeq : A = D2 := by
        symm
        refine Finset.eq_of_subset_of_card_le hD2sub ?_
        rw [hD2three]
        rcases hA23 with h | h <;> omega
      have hA3 : A.card = 3 := by rw [hAeq, hD2three]
      have hd2A : ∀ a ∈ A, degC G C1 a = 2 := by
        intro a haA
        have haD : a ∈ D2 := hAeq ▸ haA
        rw [hD2, Finset.mem_filter] at haD
        exact haD.2.2
      obtain ⟨a, haA, hham⟩ := hB C1 hC1card hconn A hAsub hA3 hd2A hdegC3B hnc
      exact finish a haA hham
    · have hD2le2 : D2.card ≤ 2 := by omega
      obtain ⟨a, haD2⟩ := Finset.card_pos.mp hD2pos
      have haD2' := haD2
      rw [hD2, Finset.mem_filter] at haD2'
      obtain ⟨-, haC1, ha2⟩ := haD2'
      exact finish a (hD2sub haD2) (hP3 C1 hC1card hconn hdegC2 hD2le2 a haC1 ha2)

/-! ## 5. Assembly -/

/-- **`PosaResidualMin` from the three 7-vertex statements + `hbig` + `StepLowPath`.** -/
theorem posaResidualMin_of_splitSeven (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    (hP3 : ∀ C1 : Finset V, SevenP3 G C1)
    (hB : ∀ C1 : Finset V, SevenB G C1)
    (hM3 : ∀ C1 : Finset V, SevenMin3 G C1)
    (hbig : ∀ (u : V) (C1 : Finset V), ResidHyps G z u C1 → 10 ≤ Fintype.card V →
      ¬ HasHamPathFromNuCellA G C1 u →
      (∃ w ∈ C1, PathCoversMissing G C1 u w) → RuleC G C1 u)
    (hLow : StepLowPath G z) : PosaResidualMin G z :=
  posaResidualMin_of_split G z (h9_of_seven G z hP3 hB hM3) hbig hLow

/-- **s3 window closure from the three 7-vertex statements + `hbig` + `StepLowPath`.** -/
theorem delZ_s3_9to13_of_splitSeven [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hdz : G.degree z < 3) (hn9 : 9 ≤ Fintype.card V) (hn13 : Fintype.card V ≤ 13)
    (hnot2 : ¬ IsTwoConnected G)
    (hP3 : ∀ C1 : Finset V, SevenP3 G C1)
    (hB : ∀ C1 : Finset V, SevenB G C1)
    (hM3 : ∀ C1 : Finset V, SevenMin3 G C1)
    (hbig : ∀ (u : V) (C1 : Finset V), ResidHyps G z u C1 → 10 ≤ Fintype.card V →
      ¬ HasHamPathFromNuCellA G C1 u →
      (∃ w ∈ C1, PathCoversMissing G C1 u w) → RuleC G C1 u)
    (hLow : StepLowPath G z) :
    IsTraceable G ∨ (6 : ℝ) ≤ Ls G :=
  delZ_s3_9to13_of_split G hConn z hrest hdz hn9 hn13 hnot2
    (h9_of_seven G z hP3 hB hM3) hbig hLow

end WOWII190
