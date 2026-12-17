import WOWII190.R38_S3_PosaResid5

/-!
# R38_S3_PosaResid6.lean — s3 wrap-up (session 6)

`PosaResidualMin` / `BadResidual` remain the single open obligation; per session 5 it is
reduced (in `R38_S3_PosaResid5`) to the two local steps `StepMissing` and `StepLowPath`.
This file does **not** prove either step; it

1. gives the **exact cardinal-arithmetic normal form** of `RuleC` relative to the cell
   `A = N(u) ∩ C1` (`union3_card_eq`, `ruleC_iff_cover`),
2. derives the **contrapositive constraints** of `¬ RuleC` (A-vertices have tiny
   neighbourhoods, degree sums are bounded, extremal case collapses the `B`-neighbourhoods),
3. proves a **new structural lemma for |V| = 9**: for `x ∈ A`,
   `|N(x) ∩ (C1 \ A)| ≤ 5 - |A|` (so at most 3 for |A| = 2 and at most 2 for |A| = 3),
4. records two **RuleB facts**: `RuleB` is impossible when `|V| ≤ 9` (the union always
   misses `z`), and when `|V| ≤ 10` a `RuleB` triple must meet `A`,
5. splits `StepMissing` into the `|V| = 9` piece (where `RuleC` alone is needed and
   `RuleB` is vacuous) and the `|V| ≥ 10` piece, and exports the resulting
   `PosaResidualMin` / `delZ_s3_9to13` reductions.

0 `sorry`, 0 new axioms, no `native_decide`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## 1. Cell-A membership helpers -/

lemma u_not_mem_C1 (G : SimpleGraph V) [DecidableRel G.Adj] (u z : V) (C1 : Finset V)
    (hC1eq : C1 = (Finset.univ.erase u).erase z) : u ∉ C1 := by
  rw [hC1eq]; intro h
  exact (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl

lemma z_not_mem_C1 (G : SimpleGraph V) [DecidableRel G.Adj] (u z : V) (C1 : Finset V)
    (hC1eq : C1 = (Finset.univ.erase u).erase z) : z ∉ C1 := by
  rw [hC1eq]; intro h
  exact (Finset.mem_erase.mp h).1 rfl

lemma mem_C1_of_ne (G : SimpleGraph V) [DecidableRel G.Adj] (u z : V) (C1 : Finset V)
    (hC1eq : C1 = (Finset.univ.erase u).erase z) {v : V} (hvu : v ≠ u) (hvz : v ≠ z) :
    v ∈ C1 := by
  rw [hC1eq, Finset.mem_erase, Finset.mem_erase]
  exact ⟨hvz, hvu, Finset.mem_univ v⟩

/-- `deg z = 1` with `u ~ z` forces `N(z) = {u}`. -/
lemma Nz_eq_singleton (G : SimpleGraph V) [DecidableRel G.Adj] (u z : V)
    (huz : G.Adj u z) (hdz1 : G.degree z = 1) : G.neighborFinset z = {u} := by
  classical
  have huN : u ∈ G.neighborFinset z := (G.mem_neighborFinset z u).mpr huz.symm
  have hsub : G.neighborFinset z ⊆ {u} := by
    intro v hv
    by_contra hvne
    have hvne' : v ≠ u := fun h => hvne (Finset.mem_singleton.mpr h)
    have h2 : 2 ≤ G.degree z := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.one_lt_card.mpr ⟨v, hv, u, huN, fun h => hvne' h⟩
    omega
  have hcardle : ({u} : Finset V).card ≤ (G.neighborFinset z).card := by
    rw [Finset.card_singleton, G.card_neighborFinset_eq_degree, hdz1]
  exact Finset.eq_of_subset_of_card_le hsub hcardle

/-- Every vertex of `C1` has its neighbourhood inside `{u} ∪ C1`. -/
lemma neighbor_subset_cellA (G : SimpleGraph V) [DecidableRel G.Adj] (u z : V) (C1 : Finset V)
    (hC1eq : C1 = (Finset.univ.erase u).erase z) (huz : G.Adj u z) (hdz1 : G.degree z = 1)
    {x : V} (hx : x ∈ C1) : G.neighborFinset x ⊆ insert u C1 := by
  intro v hv
  have hvx : G.Adj x v := (G.mem_neighborFinset x v).mp hv
  by_cases hvu : v = u
  · rw [hvu]; exact Finset.mem_insert_self u C1
  · rw [Finset.mem_insert]; right
    by_cases hvz : v = z
    · exfalso
      have hzx : G.Adj z x := by rw [← hvz]; exact hvx.symm
      have hxN : x ∈ G.neighborFinset z := (G.mem_neighborFinset z x).mpr hzx
      rw [Nz_eq_singleton G u z huz hdz1, Finset.mem_singleton] at hxN
      exact u_not_mem_C1 G u z C1 hC1eq (hxN ▸ hx)
    · exact mem_C1_of_ne G u z C1 hC1eq hvu hvz

/-- In the residual context `C1 = A ∪ (C1 \ A)` for `A = N(u) ∩ C1`. -/
lemma cellA_union_sdiff (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (C1 : Finset V) :
    (G.neighborFinset u ∩ C1) ∪ (C1 \ (G.neighborFinset u ∩ C1)) = C1 := by
  ext v; constructor
  · intro hv
    rcases Finset.mem_union.mp hv with h | h
    · exact (Finset.mem_inter.mp h).2
    · exact (Finset.mem_sdiff.mp h).1
  · intro hv
    by_cases h : v ∈ G.neighborFinset u ∩ C1
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hv, h⟩)

/-! ## 2. Exact cardinal normal form of `RuleC` -/

/-- **Exact union formula**: for `x ∈ C1` adjacent to `u`,
`|N u ∪ N x ∪ N y| = |A| + 2 + |(N x ∪ N y) ∩ (C1 \ A)|`, where `A = N u ∩ C1`. -/
lemma union3_card_eq (G : SimpleGraph V) [DecidableRel G.Adj] (u z : V) (C1 : Finset V)
    (hC1eq : C1 = (Finset.univ.erase u).erase z) (huz : G.Adj u z)
    {x y : V} (hx : x ∈ C1) (hux : G.Adj u x) :
    (G.neighborFinset u ∪ G.neighborFinset x ∪ G.neighborFinset y).card =
      (G.neighborFinset u ∩ C1).card + 2 +
        ((G.neighborFinset x ∪ G.neighborFinset y) ∩
          (C1 \ (G.neighborFinset u ∩ C1))).card := by
  classical
  set A : Finset V := G.neighborFinset u ∩ C1 with hAdef
  set B : Finset V := C1 \ A with hBdef
  set S : Finset V := G.neighborFinset x ∪ G.neighborFinset y with hSdef
  have hNu : G.neighborFinset u = insert z A := by
    rw [hAdef]; exact neighborFinset_u_eq_of_cellA G u z C1 hC1eq huz
  have hzA : z ∉ A := by
    rw [hAdef, Finset.mem_inter]; rintro ⟨-, h⟩; exact z_not_mem_C1 G u z C1 hC1eq h
  have hNucard : (G.neighborFinset u).card = A.card + 1 := by
    rw [hNu, Finset.card_insert_of_notMem hzA]
  have hSdiff : S \ G.neighborFinset u = insert u (S ∩ B) := by
    ext v
    constructor
    · intro hv
      rw [Finset.mem_sdiff, hSdef] at hv
      obtain ⟨hvS, hvNu⟩ := hv
      by_cases hvu : v = u
      · rw [hvu]; exact Finset.mem_insert_self _ _
      · rw [Finset.mem_insert]; right
        rw [Finset.mem_inter]
        refine ⟨hvS, ?_⟩
        rw [hBdef, Finset.mem_sdiff]
        refine ⟨?_, ?_⟩
        · by_cases hvz : v = z
          · exfalso
            rw [hvz] at hvNu
            exact hvNu ((G.mem_neighborFinset u z).mpr huz)
          · exact mem_C1_of_ne G u z C1 hC1eq hvu hvz
        · intro hvA
          exact hvNu (Finset.mem_inter.mp hvA).1
    · intro hv
      rw [Finset.mem_insert] at hv
      rw [Finset.mem_sdiff]
      rcases hv with hvu | hv
      · refine ⟨?_, ?_⟩
        · rw [hSdef, hvu]
          exact Finset.mem_union_left _
            ((G.mem_neighborFinset x u).mpr hux.symm)
        · rw [hvu]
          exact fun hmem => G.loopless.irrefl u ((G.mem_neighborFinset u u).mp hmem)
      · obtain ⟨hvS, hvB⟩ := Finset.mem_inter.mp hv
        rw [hBdef, Finset.mem_sdiff] at hvB
        refine ⟨hvS, ?_⟩
        intro hmem
        exact hvB.2 (Finset.mem_inter.mpr ⟨hmem, hvB.1⟩)
  have hu_not : u ∉ S ∩ B := by
    rw [Finset.mem_inter]; rintro ⟨-, huB⟩
    rw [hBdef, Finset.mem_sdiff] at huB
    exact u_not_mem_C1 G u z C1 hC1eq huB.1
  have hdisj : Disjoint (G.neighborFinset u) (S \ G.neighborFinset u) :=
    Finset.disjoint_left.mpr (fun a ha hb => (Finset.mem_sdiff.mp hb).2 ha)
  have hunion : G.neighborFinset u ∪ S = G.neighborFinset u ∪ (S \ G.neighborFinset u) := by
    ext v; constructor
    · intro hv
      rcases Finset.mem_union.mp hv with h | h
      · exact Finset.mem_union_left _ h
      · by_cases hnu : v ∈ G.neighborFinset u
        · exact Finset.mem_union_left _ hnu
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h, hnu⟩)
    · intro hv
      rcases Finset.mem_union.mp hv with h | h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mp h).1
  have hmain :
      G.neighborFinset u ∪ G.neighborFinset x ∪ G.neighborFinset y =
        G.neighborFinset u ∪ S := by
    rw [hSdef, Finset.union_assoc]
  rw [hmain, hunion, Finset.card_union_of_disjoint hdisj, hNucard, hSdiff,
    Finset.card_insert_of_notMem hu_not, hAdef, hBdef, hSdef]
  omega

/-- **Numeric normal form of `RuleC`**: `RuleC` holds iff some `{u, x, y}` with
`x ∈ C1`, `u ~ x ~ y` covers at least `7 - |A|` vertices of `C1 \ A`. -/
theorem ruleC_iff_cover (G : SimpleGraph V) [DecidableRel G.Adj] (u z : V) (C1 : Finset V)
    (hC1eq : C1 = (Finset.univ.erase u).erase z) (huz : G.Adj u z) :
    RuleC G C1 u ↔ ∃ x ∈ C1, ∃ y ∈ C1, G.Adj u x ∧ G.Adj x y ∧
      7 ≤ (G.neighborFinset u ∩ C1).card +
        ((G.neighborFinset x ∪ G.neighborFinset y) ∩
          (C1 \ (G.neighborFinset u ∩ C1))).card := by
  unfold RuleC
  constructor
  · rintro ⟨x, hx, y, hy, hux, hxy, h9⟩
    refine ⟨x, hx, y, hy, hux, hxy, ?_⟩
    have h := union3_card_eq G u z C1 hC1eq huz hx hux (y := y)
    omega
  · rintro ⟨x, hx, y, hy, hux, hxy, h7⟩
    refine ⟨x, hx, y, hy, hux, hxy, ?_⟩
    have h := union3_card_eq G u z C1 hC1eq huz hx hux (y := y)
    omega

/-- Sufficient condition: an `A`-dominating configuration gives `RuleC`. -/
theorem ruleC_of_cover (G : SimpleGraph V) [DecidableRel G.Adj] (u z : V) (C1 : Finset V)
    (hC1eq : C1 = (Finset.univ.erase u).erase z) (huz : G.Adj u z)
    {x y : V} (hx : x ∈ C1) (hy : y ∈ C1) (hux : G.Adj u x) (hxy : G.Adj x y)
    (h : 7 ≤ (G.neighborFinset u ∩ C1).card +
        ((G.neighborFinset x ∪ G.neighborFinset y) ∩
          (C1 \ (G.neighborFinset u ∩ C1))).card) :
    RuleC G C1 u :=
  (ruleC_iff_cover G u z C1 hC1eq huz).mpr ⟨x, hx, y, hy, hux, hxy, h⟩

/-! ## 3. Contrapositive constraints of `¬ RuleC` -/

lemma not_ruleC_union_le (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (C1 : Finset V)
    {x y : V} (hRC : ¬ RuleC G C1 u) (hx : x ∈ C1) (hy : y ∈ C1)
    (hux : G.Adj u x) (hxy : G.Adj x y) :
    (G.neighborFinset u ∪ G.neighborFinset x ∪ G.neighborFinset y).card ≤ 8 := by
  by_contra h
  push_neg at h
  exact hRC ⟨x, hx, y, hy, hux, hxy, by omega⟩

/-- `¬ RuleC` bounds the `C1 \ A`-coverage by `6 - |A|`. -/
lemma not_ruleC_cover_le (G : SimpleGraph V) [DecidableRel G.Adj] (u z : V) (C1 : Finset V)
    (hC1eq : C1 = (Finset.univ.erase u).erase z) (huz : G.Adj u z)
    {x y : V} (hRC : ¬ RuleC G C1 u) (hx : x ∈ C1) (hy : y ∈ C1)
    (hux : G.Adj u x) (hxy : G.Adj x y) :
    (G.neighborFinset u ∩ C1).card +
      ((G.neighborFinset x ∪ G.neighborFinset y) ∩
        (C1 \ (G.neighborFinset u ∩ C1))).card ≤ 6 := by
  have h1 := union3_card_eq G u z C1 hC1eq huz hx hux (y := y)
  have h2 := not_ruleC_union_le G u C1 hRC hx hy hux hxy
  omega

/-- `¬ RuleC` with `deg z = 1`: every adjacent pair `x ~ y` in `C1` with `u ~ x` has
`|N x ∪ N y| ≤ 7`. -/
lemma not_ruleC_union_le_seven (G : SimpleGraph V) [DecidableRel G.Adj] (u z : V) (C1 : Finset V)
    (hC1eq : C1 = (Finset.univ.erase u).erase z) (huz : G.Adj u z) (hdz1 : G.degree z = 1)
    {x y : V} (hRC : ¬ RuleC G C1 u) (hx : x ∈ C1) (hy : y ∈ C1)
    (hux : G.Adj u x) (hxy : G.Adj x y) :
    (G.neighborFinset x ∪ G.neighborFinset y).card ≤ 7 := by
  classical
  set A : Finset V := G.neighborFinset u ∩ C1 with hAdef
  set B : Finset V := C1 \ A with hBdef
  set S : Finset V := G.neighborFinset x ∪ G.neighborFinset y with hSdef
  have hSsub : S ⊆ insert u C1 := by
    intro v hv
    rcases Finset.mem_union.mp hv with h | h
    · exact neighbor_subset_cellA G u z C1 hC1eq huz hdz1 hx h
    · exact neighbor_subset_cellA G u z C1 hC1eq huz hdz1 hy h
  have hSdiff : S \ G.neighborFinset u = insert u (S ∩ B) := by
    ext v; constructor
    · intro hv
      rw [Finset.mem_sdiff] at hv
      obtain ⟨hvS, hvNu⟩ := hv
      by_cases hvu : v = u
      · rw [hvu]; exact Finset.mem_insert_self _ _
      · rw [Finset.mem_insert]; right
        rw [Finset.mem_inter]
        refine ⟨hvS, ?_⟩
        rw [hBdef, Finset.mem_sdiff]
        refine ⟨?_, ?_⟩
        · rcases Finset.mem_insert.mp (hSsub hvS) with h | h
          · exact absurd h hvu
          · exact h
        · intro hvA; exact hvNu (Finset.mem_inter.mp hvA).1
    · intro hv
      rw [Finset.mem_insert] at hv
      rw [Finset.mem_sdiff]
      rcases hv with hvu | hv
      · refine ⟨?_, ?_⟩
        · rw [hSdef, hvu]
          exact Finset.mem_union_left _
            ((G.mem_neighborFinset x u).mpr hux.symm)
        · rw [hvu]
          exact fun hmem => G.loopless.irrefl u ((G.mem_neighborFinset u u).mp hmem)
      · obtain ⟨hvS, hvB⟩ := Finset.mem_inter.mp hv
        rw [hBdef, Finset.mem_sdiff] at hvB
        refine ⟨hvS, ?_⟩
        intro hmem; exact hvB.2 (Finset.mem_inter.mpr ⟨hmem, hvB.1⟩)
  have hu_not : u ∉ S ∩ B := by
    rw [Finset.mem_inter]; rintro ⟨-, huB⟩
    rw [hBdef, Finset.mem_sdiff] at huB
    exact u_not_mem_C1 G u z C1 hC1eq huB.1
  have hSinter : S ∩ G.neighborFinset u ⊆ A := by
    intro v hv
    obtain ⟨hvS, hvNu⟩ := Finset.mem_inter.mp hv
    rcases Finset.mem_insert.mp (hSsub hvS) with h | hvC
    · exact absurd (h ▸ hvNu)
        (fun hmem => G.loopless.irrefl u ((G.mem_neighborFinset u u).mp hmem))
    · exact Finset.mem_inter.mpr ⟨hvNu, hvC⟩
  have hpart : S = (S ∩ G.neighborFinset u) ∪ (S \ G.neighborFinset u) := by
    ext v; constructor
    · intro hv
      by_cases h : v ∈ G.neighborFinset u
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hv, h⟩)
    · intro hv
      rcases Finset.mem_union.mp hv with h | h
      · exact (Finset.mem_inter.mp h).1
      · exact (Finset.mem_sdiff.mp h).1
  have hdisj2 : Disjoint (S ∩ G.neighborFinset u) (S \ G.neighborFinset u) :=
    Finset.disjoint_left.mpr
      (fun a ha hb => (Finset.mem_sdiff.mp hb).2 (Finset.mem_inter.mp ha).2)
  have hc1 : (S ∩ G.neighborFinset u).card ≤ A.card := Finset.card_le_card hSinter
  have hc2 : (S \ G.neighborFinset u).card = (S ∩ B).card + 1 := by
    rw [hSdiff, Finset.card_insert_of_notMem hu_not]
  have ha_eq : A.card = (G.neighborFinset u ∩ C1).card := by simp only [hAdef]
  have hb_eq : (S ∩ B).card =
      ((G.neighborFinset x ∪ G.neighborFinset y) ∩
        (C1 \ (G.neighborFinset u ∩ C1))).card := by simp only [hSdef, hBdef, hAdef]
  have hcover := not_ruleC_cover_le G u z C1 hC1eq huz hRC hx hy hux hxy
  have hScard : S.card = (S ∩ G.neighborFinset u).card + (S \ G.neighborFinset u).card := by
    conv_lhs => rw [hpart]
    exact Finset.card_union_of_disjoint hdisj2
  omega

/-- `¬ RuleC` bounds the degree sum: `deg x + deg y ≤ 7 + |N x ∩ N y|`. -/
lemma not_ruleC_deg_sum_le (G : SimpleGraph V) [DecidableRel G.Adj] (u z : V) (C1 : Finset V)
    (hC1eq : C1 = (Finset.univ.erase u).erase z) (huz : G.Adj u z) (hdz1 : G.degree z = 1)
    {x y : V} (hRC : ¬ RuleC G C1 u) (hx : x ∈ C1) (hy : y ∈ C1)
    (hux : G.Adj u x) (hxy : G.Adj x y) :
    G.degree x + G.degree y ≤ 7 + (G.neighborFinset x ∩ G.neighborFinset y).card := by
  have h1 := not_ruleC_union_le_seven G u z C1 hC1eq huz hdz1 hRC hx hy hux hxy
  have h2 : (G.neighborFinset x ∪ G.neighborFinset y).card +
      (G.neighborFinset x ∩ G.neighborFinset y).card = G.degree x + G.degree y := by
    rw [Finset.card_union_add_card_inter, G.card_neighborFinset_eq_degree,
      G.card_neighborFinset_eq_degree]
  omega

/-- `¬ RuleC`: an `A`-vertex covers at most `6 - |A|` vertices of `C1 \ A`. -/
lemma not_ruleC_A_cover_le (G : SimpleGraph V) [DecidableRel G.Adj] (u z : V) (C1 : Finset V)
    (hC1eq : C1 = (Finset.univ.erase u).erase z) (huz : G.Adj u z) (hdz1 : G.degree z = 1)
    {x : V} (hRC : ¬ RuleC G C1 u) (hxA : x ∈ G.neighborFinset u ∩ C1)
    (hdeg : 3 ≤ G.degree x) :
    (G.neighborFinset x ∩ (C1 \ (G.neighborFinset u ∩ C1))).card ≤
      6 - (G.neighborFinset u ∩ C1).card := by
  classical
  have hx : x ∈ C1 := (Finset.mem_inter.mp hxA).2
  have hux : G.Adj u x := (G.mem_neighborFinset u x).mp (Finset.mem_inter.mp hxA).1
  have hNxsub := neighbor_subset_cellA G u z C1 hC1eq huz hdz1 hx
  have huxN : u ∈ G.neighborFinset x := (G.mem_neighborFinset x u).mpr hux.symm
  have hu_notin : u ∉ G.neighborFinset x ∩ C1 := fun h =>
    u_not_mem_C1 G u z C1 hC1eq (Finset.mem_inter.mp h).2
  have hinsert : insert u (G.neighborFinset x ∩ C1) = G.neighborFinset x := by
    ext v; constructor
    · intro hv
      rcases Finset.mem_insert.mp hv with rfl | h
      · exact huxN
      · exact (Finset.mem_inter.mp h).1
    · intro hv
      rcases Finset.mem_insert.mp (hNxsub hv) with h | h
      · exact Finset.mem_insert.mpr (Or.inl h)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_inter.mpr ⟨hv, h⟩))
  have hcard : G.degree x = (G.neighborFinset x ∩ C1).card + 1 := by
    rw [← G.card_neighborFinset_eq_degree x]
    conv_lhs => rw [← hinsert]
    rw [Finset.card_insert_of_notMem hu_notin]
  have hpos : 0 < (G.neighborFinset x ∩ C1).card := by omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
  have hyC1 : y ∈ C1 := (Finset.mem_inter.mp hy).2
  have hxy : G.Adj x y := (G.mem_neighborFinset x y).mp (Finset.mem_inter.mp hy).1
  have hcover := not_ruleC_cover_le G u z C1 hC1eq huz hRC hx hyC1 hux hxy
  have hsub : G.neighborFinset x ∩ (C1 \ (G.neighborFinset u ∩ C1)) ⊆
      (G.neighborFinset x ∪ G.neighborFinset y) ∩ (C1 \ (G.neighborFinset u ∩ C1)) := by
    intro v hv
    obtain ⟨hv1, hv2⟩ := Finset.mem_inter.mp hv
    exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hv1, hv2⟩
  have := Finset.card_le_card hsub
  omega

/-- **Extremal case of `¬ RuleC`**: if `x ∈ A` attains `|A| + |N x ∩ (C1 \ A)| = 6`, then
every `B`-neighbour of any neighbour of `x` is already a neighbour of `x`. -/
lemma not_ruleC_max_cover_subset (G : SimpleGraph V) [DecidableRel G.Adj] (u z : V)
    (C1 : Finset V) (hC1eq : C1 = (Finset.univ.erase u).erase z) (huz : G.Adj u z)
    {x y : V} (hRC : ¬ RuleC G C1 u)
    (hxA : x ∈ G.neighborFinset u ∩ C1) (hy : y ∈ C1) (hxy : G.Adj x y)
    (hmax : (G.neighborFinset u ∩ C1).card +
      (G.neighborFinset x ∩ (C1 \ (G.neighborFinset u ∩ C1))).card = 6) :
    ∀ v ∈ C1 \ (G.neighborFinset u ∩ C1), v ∈ G.neighborFinset y → v ∈ G.neighborFinset x := by
  classical
  have hx : x ∈ C1 := (Finset.mem_inter.mp hxA).2
  have hux : G.Adj u x := (G.mem_neighborFinset u x).mp (Finset.mem_inter.mp hxA).1
  set A : Finset V := G.neighborFinset u ∩ C1 with hAdef
  set B : Finset V := C1 \ A with hBdef
  set T : Finset V := (G.neighborFinset x ∪ G.neighborFinset y) ∩ B with hTdef
  have hcover := not_ruleC_cover_le G u z C1 hC1eq huz hRC hx hy hux hxy
  have hTle : T.card ≤ 6 - A.card := by
    simp only [hTdef, hAdef, hBdef] at hcover ⊢
    omega
  have hNxsub : G.neighborFinset x ∩ B ⊆ T := by
    intro v hv
    obtain ⟨hv1, hv2⟩ := Finset.mem_inter.mp hv
    exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hv1, hv2⟩
  have hmax' : A.card + (G.neighborFinset x ∩ B).card = 6 := by
    simp only [hAdef, hBdef] at hmax ⊢
    exact hmax
  have heq : T = G.neighborFinset x ∩ B := by
    have h := Finset.eq_of_subset_of_card_le hNxsub
    symm
    apply h
    omega
  intro v hvB hvy
  obtain ⟨hvC, hvA⟩ := Finset.mem_sdiff.mp hvB
  have hvT : v ∈ T :=
    Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hvy, Finset.mem_sdiff.mpr ⟨hvC, hvA⟩⟩
  rw [heq] at hvT
  exact (Finset.mem_inter.mp hvT).1

/-! ## 4. New structural bound at `|V| = 9` -/

/-- **`|V| = 9` neighbourhood bound**: in the residual context with `¬ RuleC`, every `x ∈ A`
has at most `5 - |A|` neighbours in `C1 \ A` (so ≤ 3 when `|A| = 2`, ≤ 2 when `|A| = 3`). -/
lemma cover_le_of_card_nine (G : SimpleGraph V) [DecidableRel G.Adj] (u z : V) (C1 : Finset V)
    (hC1eq : C1 = (Finset.univ.erase u).erase z) (huz : G.Adj u z) (hdz1 : G.degree z = 1)
    (hcardV : Fintype.card V = 9) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hle5 : ∀ v : V, G.degree v ≤ 5)
    (hA23 : (G.neighborFinset u ∩ C1).card = 2 ∨ (G.neighborFinset u ∩ C1).card = 3)
    (hRC : ¬ RuleC G C1 u) {x : V} (hxA : x ∈ G.neighborFinset u ∩ C1) :
    (G.neighborFinset x ∩ (C1 \ (G.neighborFinset u ∩ C1))).card ≤
      5 - (G.neighborFinset u ∩ C1).card := by
  classical
  set A : Finset V := G.neighborFinset u ∩ C1 with hAdef
  set B : Finset V := C1 \ A with hBdef
  have hx : x ∈ C1 := (Finset.mem_inter.mp hxA).2
  have hux : G.Adj u x := (G.mem_neighborFinset u x).mp (Finset.mem_inter.mp hxA).1
  have hxA' : x ∈ A := by rw [hAdef]; exact hxA
  have hxz : x ≠ z := fun h => z_not_mem_C1 G u z C1 hC1eq (h ▸ hx)
  have hC1card : C1.card = 7 := by
    have h := card_V_eq_of_cellA G u z C1 hC1eq huz
    omega
  have hA2 : A.card = 2 ∨ A.card = 3 := by rw [hAdef]; exact hA23
  have ha_le : A.card ≤ 3 := by rcases hA2 with h | h <;> omega
  have ha_ge : 2 ≤ A.card := by rcases hA2 with h | h <;> omega
  have hBcard : B.card = 7 - A.card := by
    have h1 : B.card = C1.card - A.card := by
      rw [hBdef, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.inter_subset_right)]
    omega
  -- step 1: p ≤ 6 - a
  have hp_le : (G.neighborFinset x ∩ B).card ≤ 6 - A.card :=
    not_ruleC_A_cover_le G u z C1 hC1eq huz hdz1 hRC hxA (hrest x hxz)
  by_contra hcon
  push_neg at hcon
  have hp : (G.neighborFinset x ∩ B).card = 6 - A.card := by omega
  have hmax : A.card + (G.neighborFinset x ∩ B).card = 6 := by omega
  -- δ := |B \ N x| = 1
  have hBdiff : (B \ G.neighborFinset x).card = 1 := by
    have h1 : (B \ G.neighborFinset x).card =
        B.card - (G.neighborFinset x ∩ B).card := by
      rw [Finset.card_sdiff, Finset.inter_comm]
    omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (B \ G.neighborFinset x).card)
  obtain ⟨hbB, hbNx⟩ := Finset.mem_sdiff.mp hb
  have hbC1 : b ∈ C1 := (Finset.mem_sdiff.mp hbB).1
  have hbA : b ∉ A := (Finset.mem_sdiff.mp hbB).2
  have hbz : b ≠ z := fun h => z_not_mem_C1 G u z C1 hC1eq (h ▸ hbC1)
  -- step 2: N b ∩ B = ∅
  have hNbB : ∀ v ∈ B, v ∈ G.neighborFinset b → False := by
    intro v hvB hvb
    by_cases hvx : v ∈ G.neighborFinset x
    · -- max-cover: y := v
      have hvC1 : v ∈ C1 := (Finset.mem_sdiff.mp hvB).1
      have hxv : G.Adj x v := (G.mem_neighborFinset x v).mp hvx
      have := not_ruleC_max_cover_subset G u z C1 hC1eq huz hRC hxA hvC1 hxv hmax
        b hbB ((G.mem_neighborFinset v b).mpr ((G.mem_neighborFinset b v).mp hvb).symm)
      exact hbNx this
    · -- v ∈ B \ N x and b ∈ B \ N x, and |B \ N x| = 1
      have hvb' : v ∈ B \ G.neighborFinset x := Finset.mem_sdiff.mpr ⟨hvB, hvx⟩
      have hcardle : ({b, v} : Finset V).card ≤ 1 := by
        have hsub : ({b, v} : Finset V) ⊆ B \ G.neighborFinset x := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw2
          · exact hb
          · rw [Finset.mem_singleton] at hw2; rw [hw2]; exact hvb'
        have := Finset.card_le_card hsub
        omega
      have hbv : b = v := by
        have h := Finset.card_le_one.mp hcardle
        exact h b (by simp) v (by simp)
      rw [← hbv] at hvb
      exact G.loopless.irrefl b ((G.mem_neighborFinset b b).mp hvb)
  -- step 3: N b ⊆ A.erase x
  have hNb_sub : G.neighborFinset b ⊆ A.erase x := by
    intro v hv
    have hvins := neighbor_subset_cellA G u z C1 hC1eq huz hdz1 hbC1 hv
    rcases Finset.mem_insert.mp hvins with hvu | hvC1
    · exfalso
      have hbu : b ∈ G.neighborFinset u :=
        (G.mem_neighborFinset u b).mpr ((G.mem_neighborFinset b u).mp (hvu ▸ hv)).symm
      exact hbA (Finset.mem_inter.mpr ⟨hbu, hbC1⟩)
    · have hAB : A ∪ B = C1 := cellA_union_sdiff G u C1
      have hmem : v ∈ A ∪ B := by rw [hAB]; exact hvC1
      rcases Finset.mem_union.mp hmem with hvA | hvB
      · refine Finset.mem_erase.mpr ⟨?_, hvA⟩
        intro hxb
        rw [hxb] at hv
        exact hbNx ((G.mem_neighborFinset x b).mpr ((G.mem_neighborFinset b x).mp hv).symm)
      · exact absurd hv (hNbB v hvB)
  -- step 4: |A.erase x| = a - 1 ≤ 2 < 3 ≤ deg b
  have herase : (A.erase x).card = A.card - 1 := Finset.card_erase_of_mem hxA'
  have hcard_le : G.degree b = (G.neighborFinset b).card := G.card_neighborFinset_eq_degree b
  have hle := Finset.card_le_card hNb_sub
  have hrest_b := hrest b hbz
  omega

/-! ## 5. `RuleB` facts -/

/-- The union of a `C1`-triple never contains `z`, so `RuleB` needs `9 ≤ |V| - 1`. -/
lemma not_ruleB_of_card_le_nine (G : SimpleGraph V) [DecidableRel G.Adj] (u z : V) (C1 : Finset V)
    (hC1eq : C1 = (Finset.univ.erase u).erase z) (huz : G.Adj u z) (hdz1 : G.degree z = 1)
    (hcard : Fintype.card V ≤ 9) : ¬ RuleB G C1 := by
  classical
  rintro ⟨x, hx, y, hy, w, hw, -, -, -, h9⟩
  have hxz : x ≠ z := fun h => z_not_mem_C1 G u z C1 hC1eq (h ▸ hx)
  have hyz : y ≠ z := fun h => z_not_mem_C1 G u z C1 hC1eq (h ▸ hy)
  have hwz : w ≠ z := fun h => z_not_mem_C1 G u z C1 hC1eq (h ▸ hw)
  have hznot : z ∉ G.neighborFinset x ∪ G.neighborFinset y ∪ G.neighborFinset w := by
    intro hz
    rw [Finset.mem_union, Finset.mem_union] at hz
    rcases hz with (h | h) | h
    · have hzx : G.Adj z x := ((G.mem_neighborFinset x z).mp h).symm
      have : x ∈ G.neighborFinset z := (G.mem_neighborFinset z x).mpr hzx
      rw [Nz_eq_singleton G u z huz hdz1, Finset.mem_singleton] at this
      exact u_not_mem_C1 G u z C1 hC1eq (this ▸ hx)
    · have hzy : G.Adj z y := ((G.mem_neighborFinset y z).mp h).symm
      have : y ∈ G.neighborFinset z := (G.mem_neighborFinset z y).mpr hzy
      rw [Nz_eq_singleton G u z huz hdz1, Finset.mem_singleton] at this
      exact u_not_mem_C1 G u z C1 hC1eq (this ▸ hy)
    · have hzw : G.Adj z w := ((G.mem_neighborFinset w z).mp h).symm
      have : w ∈ G.neighborFinset z := (G.mem_neighborFinset z w).mpr hzw
      rw [Nz_eq_singleton G u z huz hdz1, Finset.mem_singleton] at this
      exact u_not_mem_C1 G u z C1 hC1eq (this ▸ hw)
  have hsub : G.neighborFinset x ∪ G.neighborFinset y ∪ G.neighborFinset w ⊆
      Finset.univ.erase z := by
    intro v hv
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ v⟩
    intro hvz
    exact hznot (hvz ▸ hv)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ] at hle
  omega

/-- When `|V| ≤ 10`, a `RuleB` triple must meet `A = N(u) ∩ C1` (otherwise `u` is missed). -/
lemma ruleB_meets_A (G : SimpleGraph V) [DecidableRel G.Adj] (u z : V) (C1 : Finset V)
    (hC1eq : C1 = (Finset.univ.erase u).erase z) (huz : G.Adj u z) (hdz1 : G.degree z = 1)
    (hcard : Fintype.card V ≤ 10) {x y w : V} (hx : x ∈ C1) (hy : y ∈ C1) (hw : w ∈ C1)
    (h9 : 9 ≤ (G.neighborFinset x ∪ G.neighborFinset y ∪ G.neighborFinset w).card) :
    G.Adj u x ∨ G.Adj u y ∨ G.Adj u w := by
  classical
  set S : Finset V := G.neighborFinset x ∪ G.neighborFinset y ∪ G.neighborFinset w with hSdef
  have hxz : x ≠ z := fun h => z_not_mem_C1 G u z C1 hC1eq (h ▸ hx)
  have hyz : y ≠ z := fun h => z_not_mem_C1 G u z C1 hC1eq (h ▸ hy)
  have hwz : w ≠ z := fun h => z_not_mem_C1 G u z C1 hC1eq (h ▸ hw)
  have hznot : z ∉ S := by
    intro hz
    rw [hSdef, Finset.mem_union, Finset.mem_union] at hz
    rcases hz with (h | h) | h
    · have hzx : G.Adj z x := ((G.mem_neighborFinset x z).mp h).symm
      have : x ∈ G.neighborFinset z := (G.mem_neighborFinset z x).mpr hzx
      rw [Nz_eq_singleton G u z huz hdz1, Finset.mem_singleton] at this
      exact u_not_mem_C1 G u z C1 hC1eq (this ▸ hx)
    · have hzy : G.Adj z y := ((G.mem_neighborFinset y z).mp h).symm
      have : y ∈ G.neighborFinset z := (G.mem_neighborFinset z y).mpr hzy
      rw [Nz_eq_singleton G u z huz hdz1, Finset.mem_singleton] at this
      exact u_not_mem_C1 G u z C1 hC1eq (this ▸ hy)
    · have hzw : G.Adj z w := ((G.mem_neighborFinset w z).mp h).symm
      have : w ∈ G.neighborFinset z := (G.mem_neighborFinset z w).mpr hzw
      rw [Nz_eq_singleton G u z huz hdz1, Finset.mem_singleton] at this
      exact u_not_mem_C1 G u z C1 hC1eq (this ▸ hw)
  have hsub : S ⊆ Finset.univ.erase z := by
    intro v hv
    rw [Finset.mem_erase]
    refine ⟨fun hvz => hznot (hvz ▸ hv), Finset.mem_univ v⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ] at hle
  have hSe : S = Finset.univ.erase z := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]
    omega
  have huS : u ∈ S := by
    rw [hSe, Finset.mem_erase]
    exact ⟨huz.ne, Finset.mem_univ u⟩
  rw [hSdef, Finset.mem_union, Finset.mem_union] at huS
  rcases huS with (h | h) | h
  · exact Or.inl ((G.mem_neighborFinset x u).mp h).symm
  · exact Or.inr (Or.inl ((G.mem_neighborFinset y u).mp h).symm)
  · exact Or.inr (Or.inr ((G.mem_neighborFinset w u).mp h).symm)

/-! ## 6. Normal forms and case splits for the two remaining steps -/

/-- Numeric form of `StepMissing` (the coverage form of `RuleC`). -/
def StepMissingNum (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) : Prop :=
  ∀ (u : V) (C1 : Finset V), ResidHyps G z u C1 →
    ¬ HasHamPathFromNuCellA G C1 u →
    (∃ w ∈ C1, PathCoversMissing G C1 u w) →
    ∃ x ∈ C1, ∃ y ∈ C1, G.Adj u x ∧ G.Adj x y ∧
      7 ≤ (G.neighborFinset u ∩ C1).card +
        ((G.neighborFinset x ∪ G.neighborFinset y) ∩
          (C1 \ (G.neighborFinset u ∩ C1))).card

theorem stepMissing_iff_num (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) :
    StepMissing G z ↔ StepMissingNum G z := by
  constructor
  · intro h u C1 hres hHP hcov
    have hRC := h u C1 hres hHP hcov
    exact (ruleC_iff_cover G u z C1 hres.1 hres.2.1).mp hRC
  · intro h u C1 hres hHP hcov
    exact (ruleC_iff_cover G u z C1 hres.1 hres.2.1).mpr (h u C1 hres hHP hcov)

/-- **`|V| = 9` piece**: since `RuleB` is impossible there, the whole residual at `|V| ≤ 9`
reduces to `¬ RuleC ⇒ HasHamPathFromNuCellA` (equivalently `¬ Ham ⇒ RuleC`). -/
theorem stepMissing_of_n9_ham (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    (h9 : ∀ (u : V) (C1 : Finset V), ResidHyps G z u C1 → Fintype.card V ≤ 9 →
      ¬ RuleC G C1 u → HasHamPathFromNuCellA G C1 u) :
    ∀ (u : V) (C1 : Finset V), ResidHyps G z u C1 → Fintype.card V ≤ 9 →
      ¬ HasHamPathFromNuCellA G C1 u → RuleC G C1 u := by
  intro u C1 hres hcard hHP
  by_contra hRC
  exact hHP (h9 u C1 hres hcard hRC)

/-- **`StepMissing` splits at `|V| = 9` vs `|V| ≥ 10`.** -/
theorem stepMissing_of_split (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    (h9 : ∀ (u : V) (C1 : Finset V), ResidHyps G z u C1 → Fintype.card V ≤ 9 →
      ¬ RuleC G C1 u → HasHamPathFromNuCellA G C1 u)
    (hbig : ∀ (u : V) (C1 : Finset V), ResidHyps G z u C1 → 10 ≤ Fintype.card V →
      ¬ HasHamPathFromNuCellA G C1 u →
      (∃ w ∈ C1, PathCoversMissing G C1 u w) → RuleC G C1 u) :
    StepMissing G z := by
  intro u C1 hres hHP hcov
  by_cases hc : Fintype.card V ≤ 9
  · exact stepMissing_of_n9_ham G z h9 u C1 hres hc hHP
  · exact hbig u C1 hres (by omega) hHP hcov

/-- **`StepLowPath` at `|V| ≤ 9` is vacuous**: it yields the existence of a covering path. -/
theorem stepLowPath_covers_of_n9 (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    (hLow : StepLowPath G z) {u : V} {C1 : Finset V} (hres : ResidHyps G z u C1)
    (hHP : ¬ HasHamPathFromNuCellA G C1 u) (hcard : Fintype.card V ≤ 9) :
    ∃ w ∈ C1, PathCoversMissing G C1 u w := by
  by_contra hno
  exact not_ruleB_of_card_le_nine G u z C1 hres.1 hres.2.1 hres.2.2.2.1 hcard
    (hLow u C1 hres hHP hno)

/-- **s3 residual from the two split pieces + `StepLowPath`.** -/
theorem posaResidualMin_of_split (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    (h9 : ∀ (u : V) (C1 : Finset V), ResidHyps G z u C1 → Fintype.card V ≤ 9 →
      ¬ RuleC G C1 u → HasHamPathFromNuCellA G C1 u)
    (hbig : ∀ (u : V) (C1 : Finset V), ResidHyps G z u C1 → 10 ≤ Fintype.card V →
      ¬ HasHamPathFromNuCellA G C1 u →
      (∃ w ∈ C1, PathCoversMissing G C1 u w) → RuleC G C1 u)
    (hLow : StepLowPath G z) : PosaResidualMin G z :=
  posaResidualMin_of_steps G z (stepMissing_of_split G z h9 hbig) hLow

/-- **s3 window closure from the two split pieces + `StepLowPath`.** -/
theorem delZ_s3_9to13_of_split [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hdz : G.degree z < 3) (hn9 : 9 ≤ Fintype.card V) (hn13 : Fintype.card V ≤ 13)
    (hnot2 : ¬ IsTwoConnected G)
    (h9 : ∀ (u : V) (C1 : Finset V), ResidHyps G z u C1 → Fintype.card V ≤ 9 →
      ¬ RuleC G C1 u → HasHamPathFromNuCellA G C1 u)
    (hbig : ∀ (u : V) (C1 : Finset V), ResidHyps G z u C1 → 10 ≤ Fintype.card V →
      ¬ HasHamPathFromNuCellA G C1 u →
      (∃ w ∈ C1, PathCoversMissing G C1 u w) → RuleC G C1 u)
    (hLow : StepLowPath G z) :
    IsTraceable G ∨ (6 : ℝ) ≤ Ls G :=
  delZ_s3_9to13_of_steps G hConn z hrest hdz hn9 hn13 hnot2
    (stepMissing_of_split G z h9 hbig) hLow

end WOWII190
