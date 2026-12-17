import WOWII190.R38_S3_PosaResid3

/-!
# `R38_S3_PosaResid4.lean` — s3 wrap-up (session 4): structural lemmas for the residual core

`PosaResidualMin` / `BadResidual` (`R38_S3_PosaResid2/3`) stay the single open obligation.
This file adds the *structural* half of the argument that the earlier rounds used only
computationally:

1. **Exact `extN` cardinality of an edge** (`extN_pair_eq_of_adj`, `extN_pair_card_eq`)
   and the resulting no-witness degree bounds
   (`noWitness_pair_bound`, `noWitness_deg5_common`, `noWitness_triple_union_le`):
   in a witness-free residual context, every edge `x ~ y` satisfies
   `deg x + deg y <= 7 + |N x ∩ N y|` and every connected triple `x ~ y ~ w` satisfies
   `|N x ∪ N y ∪ N w| <= 8`.
2. **Insertion of the missing vertex into a path** (`pathVec_insert`) and its
   `HasHamPathFromNuCellA` form (`hasHamPathFromNuCellA_of_insert`).
3. **The `¬ HasHamPathFromNuCellA` structural exclusion**
   (`missing_not_adj_consecutive`): if `P` is a path of `C1` covering all of `C1` except
   one vertex `w`, starting at a neighbour of `u`, and `¬ HasHamPathFromNuCellA G C1 u`,
   then `w` is *not* adjacent to two consecutive vertices of `P`.
   (computationally: this is the "`N(w)` is `P`-independent" fact used in ROUND 6/7.)
4. **Exact interface of the remaining obligation** (`badResidual_of_insertCore`):
   `BadResidual G z` follows from the *insertion core*: in every witness-free residual
   context there is a path of `C1` covering `C1 \ {w}`, starting at a neighbour of `u`,
   with `w` adjacent to two consecutive vertices of it.

All declarations are proved (0 `sorry`, no new axioms, no `native_decide`).
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## 1. Exact `extN` cardinality of an edge, and no-witness bounds -/

/-- For an edge `x ~ y`, `extN G {x, y}` is exactly the union of the two erased
neighbourhoods. -/
lemma extN_pair_eq_of_adj (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V}
    (hxy : G.Adj x y) :
    extN G {x, y} = (G.neighborFinset x).erase y ∪ (G.neighborFinset y).erase x := by
  classical
  apply Finset.Subset.antisymm
  · intro v hv
    rw [mem_extN] at hv
    obtain ⟨hvnot, a, ha, hadj⟩ := hv
    rw [Finset.mem_insert, Finset.mem_singleton] at ha
    have hvx : v ≠ x := fun h => hvnot (by simp [h])
    have hvy : v ≠ y := fun h => hvnot (by simp [h])
    rcases ha with h | h
    · rw [h] at hadj
      exact Finset.mem_union_left _
        (Finset.mem_erase.mpr ⟨hvy, (G.mem_neighborFinset x v).mpr hadj⟩)
    · rw [h] at hadj
      exact Finset.mem_union_right _
        (Finset.mem_erase.mpr ⟨hvx, (G.mem_neighborFinset y v).mpr hadj⟩)
  · exact extN_pair_subset_union G x y

/-- **Exact cardinality of `extN` for an edge**: for `x ~ y`,
`|extN G {x, y}| = deg x + deg y - 2 - |N x ∩ N y|`. -/
lemma extN_pair_card_eq (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V}
    (hxy : G.Adj x y) :
    (extN G {x, y}).card =
      G.degree x + G.degree y - 2 -
        (G.neighborFinset x ∩ G.neighborFinset y).card := by
  classical
  have hyNx : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).mpr hxy
  have hxNy : x ∈ G.neighborFinset y := (G.mem_neighborFinset y x).mpr hxy.symm
  have hdx1 : 1 ≤ G.degree x := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨y, hyNx⟩
  have hdy1 : 1 ≤ G.degree y := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨x, hxNy⟩
  have hsc : ((G.neighborFinset x).erase y).card = G.degree x - 1 := by
    rw [Finset.card_erase_of_mem hyNx, G.card_neighborFinset_eq_degree]
  have htc : ((G.neighborFinset y).erase x).card = G.degree y - 1 := by
    rw [Finset.card_erase_of_mem hxNy, G.card_neighborFinset_eq_degree]
  have hu := Finset.card_union_add_card_inter
    ((G.neighborFinset x).erase y) ((G.neighborFinset y).erase x)
  rw [extN_pair_inter_eq G x y, hsc, htc] at hu
  rw [extN_pair_eq_of_adj G hxy]
  omega

/-- **No-witness degree bound for an edge**: if no connected `D₀` with `|D₀| ≤ 3` has
`≥ 6` external neighbours, then every edge `x ~ y` satisfies
`deg x + deg y ≤ 7 + |N x ∩ N y|`. -/
lemma noWitness_pair_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (hno : ∀ D₀ : Finset V, D₀.card ≤ 3 → D₀.Nonempty →
      (G.induce (D₀ : Set V)).Connected → (extN G D₀).card ≤ 5)
    {x y : V} (hxy : G.Adj x y) :
    G.degree x + G.degree y ≤ 7 + (G.neighborFinset x ∩ G.neighborFinset y).card := by
  classical
  have h := hno {x, y} (by rw [Finset.card_pair hxy.ne]; omega)
    ⟨x, Finset.mem_insert_self x _⟩ (connected_induce_pair G hxy)
  rw [extN_pair_card_eq G hxy] at h
  omega

/-- Degree-5 consequence of the no-witness pair bound: a degree-`5` vertex `x` and a
neighbour `y` of degree `≥ 3` must have a common neighbour.  (Contrast
`extN_pair_ge_six_of_deg_five`: `N x ∩ N y = ∅` would give a witness.) -/
lemma noWitness_deg5_common (G : SimpleGraph V) [DecidableRel G.Adj]
    (hno : ∀ D₀ : Finset V, D₀.card ≤ 3 → D₀.Nonempty →
      (G.induce (D₀ : Set V)).Connected → (extN G D₀).card ≤ 5)
    {x y : V} (hxy : G.Adj x y) (hdx : G.degree x = 5) (hdy : 3 ≤ G.degree y) :
    1 ≤ (G.neighborFinset x ∩ G.neighborFinset y).card := by
  have h := noWitness_pair_bound G hno hxy
  omega

/-- **Summed no-witness bound at a degree-5 vertex**: if `v` has degree `5` and all its
neighbours have degree `≥ 3`, then the common-neighbour counts with `v` sum to at least
`5` (equivalently: the neighbourhood `N(v)` spans at least `3` edges, since the sum equals
`2·e(N v)`). -/
lemma noWitness_deg5_sum_common (G : SimpleGraph V) [DecidableRel G.Adj]
    (hno : ∀ D₀ : Finset V, D₀.card ≤ 3 → D₀.Nonempty →
      (G.induce (D₀ : Set V)).Connected → (extN G D₀).card ≤ 5)
    {v : V} (hv : G.degree v = 5)
    (hmin : ∀ x ∈ G.neighborFinset v, 3 ≤ G.degree x) :
    5 ≤ ∑ x ∈ G.neighborFinset v,
      (G.neighborFinset x ∩ G.neighborFinset v).card := by
  classical
  have hcard : (G.neighborFinset v).card = 5 := by
    rw [G.card_neighborFinset_eq_degree, hv]
  have hterm : ∀ x ∈ G.neighborFinset v,
      G.degree x + 5 ≤ 7 + (G.neighborFinset x ∩ G.neighborFinset v).card := by
    intro x hx
    have hadj : G.Adj v x := (G.mem_neighborFinset v x).mp hx
    have hb := noWitness_pair_bound G hno hadj
    rw [hv, Finset.inter_comm (G.neighborFinset v) (G.neighborFinset x)] at hb
    omega
  have hsum := Finset.sum_le_sum hterm
  have hL : ∑ x ∈ G.neighborFinset v, (G.degree x + 5) =
      (∑ x ∈ G.neighborFinset v, G.degree x) + 25 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, hcard]
    simp
  have hR : ∑ x ∈ G.neighborFinset v,
        (7 + (G.neighborFinset x ∩ G.neighborFinset v).card) =
      35 + ∑ x ∈ G.neighborFinset v,
        (G.neighborFinset x ∩ G.neighborFinset v).card := by
    rw [Finset.sum_add_distrib, Finset.sum_const, hcard]
    simp
  have hlow : 15 ≤ ∑ x ∈ G.neighborFinset v, G.degree x := by
    have h1 : ∑ _x ∈ G.neighborFinset v, (3 : ℕ) ≤
        ∑ x ∈ G.neighborFinset v, G.degree x :=
      Finset.sum_le_sum (fun x hx => hmin x hx)
    have h2 : ∑ _x ∈ G.neighborFinset v, (3 : ℕ) = 15 := by
      rw [Finset.sum_const, hcard]
      simp
    omega
  rw [hL, hR] at hsum
  omega

/-- **No-witness triple bound**: if no connected `D₀` with `|D₀| ≤ 3` has `≥ 6` external
neighbours, then every connected triple `x ~ y ~ w` (`x ≠ w`) satisfies
`|N x ∪ N y ∪ N w| ≤ 8`. -/
lemma noWitness_triple_union_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (hno : ∀ D₀ : Finset V, D₀.card ≤ 3 → D₀.Nonempty →
      (G.induce (D₀ : Set V)).Connected → (extN G D₀).card ≤ 5)
    {x y w : V} (hxy : G.Adj x y) (hyw : G.Adj y w) (hxw : x ≠ w) :
    (G.neighborFinset x ∪ G.neighborFinset y ∪ G.neighborFinset w).card ≤ 8 := by
  classical
  have hcard : ({x, y, w} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy.ne, hxw]), Finset.card_pair hyw.ne]
  have h := hno {x, y, w} (by omega) ⟨x, Finset.mem_insert_self x _⟩
    (connected_induce_triple_path G hxy hyw hxw)
  by_contra hcon
  have h9 : 9 ≤ (G.neighborFinset x ∪ G.neighborFinset y ∪ G.neighborFinset w).card := by
    omega
  have h6 := extN_triple_ge_six G hxy hyw hxw h9
  omega

/-! ## 2. Inserting a missing vertex into a path -/

/-- Reindex a `PathVec` along an equality of lengths. -/
def pathVecCongr {G : SimpleGraph V} {k k' : ℕ} (h : k = k') (P : PathVec G k) :
    PathVec G k' where
  f := fun i => P.f ⟨i.1, by omega⟩
  inj := fun a b hab => by
    have h1 := congrArg Fin.val (P.inj hab)
    dsimp only at h1
    exact Fin.ext h1
  adj := fun t => by
    have hh := P.adj ⟨t.1, by omega⟩
    have e1 : (⟨t.castSucc.1, by omega⟩ : Fin (k + 1)) =
        (⟨t.1, by omega⟩ : Fin k).castSucc := by
      apply Fin.ext; simp
    have e2 : (⟨t.succ.1, by omega⟩ : Fin (k + 1)) =
        (⟨t.1, by omega⟩ : Fin k).succ := by
      apply Fin.ext; simp
    rw [e1, e2]
    exact hh

/-- **Insertion lemma**: if `w ∉ range P` is adjacent to two consecutive vertices
`P.f i.castSucc` and `P.f i.succ`, then `P` extends to a path `Q` of one more edge whose
range is `insert w (range P)` and which still starts at `P.f 0`. -/
lemma pathVec_insert {G : SimpleGraph V} {k : ℕ} (P : PathVec G k) {w : V}
    (hw : w ∉ Set.range P.f) (i : Fin k)
    (ha : G.Adj (P.f i.castSucc) w) (hb : G.Adj w (P.f i.succ)) :
    ∃ Q : PathVec G (k + 1), Q.f 0 = P.f 0 ∧
      Set.range Q.f = insert w (Set.range P.f) := by
  have hi : i.1 < k := i.2
  classical
  let g : Fin (k + 2) → V := fun t =>
    if h : t.1 ≤ i.1 then P.f ⟨t.1, by omega⟩
    else if h2 : t.1 = i.1 + 1 then w
    else P.f ⟨t.1 - 1, by omega⟩
  have hg_le : ∀ t : Fin (k + 2), (ht : t.1 ≤ i.1) → g t = P.f ⟨t.1, by omega⟩ := by
    intro t ht
    dsimp only [g]; rw [dif_pos ht]
  have hg_eq : ∀ t : Fin (k + 2), (h1 : ¬ t.1 ≤ i.1) → (h2 : t.1 = i.1 + 1) → g t = w := by
    intro t h1 h2
    dsimp only [g]; rw [dif_neg h1, dif_pos h2]
  have hg_gt : ∀ t : Fin (k + 2), (h1 : ¬ t.1 ≤ i.1) → (h2 : ¬ t.1 = i.1 + 1) →
      g t = P.f ⟨t.1 - 1, by omega⟩ := by
    intro t h1 h2
    dsimp only [g]; rw [dif_neg h1, dif_neg h2]
  have hginj : Function.Injective g := by
    intro a b hab
    have ha2 : a.1 < k + 2 := a.2
    have hb2 : b.1 < k + 2 := b.2
    by_cases ha1 : a.1 ≤ i.1 <;> by_cases hb1 : b.1 ≤ i.1
    · rw [hg_le a ha1, hg_le b hb1] at hab
      have h := congrArg Fin.val (P.inj hab)
      dsimp only at h
      exact Fin.ext h
    · rw [hg_le a ha1] at hab
      by_cases hb3 : b.1 = i.1 + 1
      · rw [hg_eq b hb1 hb3] at hab
        exact absurd ⟨⟨a.1, by omega⟩, hab⟩ hw
      · rw [hg_gt b hb1 hb3] at hab
        have h := congrArg Fin.val (P.inj hab)
        dsimp only at h
        omega
    · rw [hg_le b hb1] at hab
      by_cases ha3 : a.1 = i.1 + 1
      · rw [hg_eq a ha1 ha3] at hab
        exact absurd ⟨⟨b.1, by omega⟩, hab.symm⟩ hw
      · rw [hg_gt a ha1 ha3] at hab
        have h := congrArg Fin.val (P.inj hab)
        dsimp only at h
        omega
    · by_cases ha3 : a.1 = i.1 + 1 <;> by_cases hb3 : b.1 = i.1 + 1
      · exact Fin.ext (by omega)
      · rw [hg_eq a ha1 ha3, hg_gt b hb1 hb3] at hab
        exact absurd ⟨⟨b.1 - 1, by omega⟩, hab.symm⟩ hw
      · rw [hg_gt a ha1 ha3, hg_eq b hb1 hb3] at hab
        exact absurd ⟨⟨a.1 - 1, by omega⟩, hab⟩ hw
      · rw [hg_gt a ha1 ha3, hg_gt b hb1 hb3] at hab
        have h := congrArg Fin.val (P.inj hab)
        dsimp only at h
        exact Fin.ext (by omega)
  have hgadj : ∀ t : Fin (k + 1), G.Adj (g t.castSucc) (g t.succ) := by
    intro t
    have ht2 : t.1 < k + 1 := t.2
    by_cases hc : t.1 < i.1
    · have h1 : t.castSucc.1 ≤ i.1 := by simp; omega
      have h2 : t.succ.1 ≤ i.1 := by simp; omega
      rw [hg_le _ h1, hg_le _ h2]
      have e1 : (⟨t.castSucc.1, by omega⟩ : Fin (k + 1)) =
          (⟨t.1, by omega⟩ : Fin k).castSucc := by apply Fin.ext; simp
      have e2 : (⟨t.succ.1, by omega⟩ : Fin (k + 1)) =
          (⟨t.1, by omega⟩ : Fin k).succ := by apply Fin.ext; simp
      rw [e1, e2]
      exact P.adj ⟨t.1, by omega⟩
    · by_cases hcc : t.1 = i.1
      · have h1 : t.castSucc.1 ≤ i.1 := by simp; omega
        have h2 : ¬ t.succ.1 ≤ i.1 := by simp; omega
        have h2b : t.succ.1 = i.1 + 1 := by simp; omega
        rw [hg_le _ h1, hg_eq _ h2 h2b]
        have e : (⟨t.castSucc.1, by omega⟩ : Fin (k + 1)) = i.castSucc := by
          apply Fin.ext; simp; omega
        rw [e]
        exact ha
      · by_cases heq : t.1 = i.1 + 1
        · have h1 : ¬ t.castSucc.1 ≤ i.1 := by simp; omega
          have h1b : t.castSucc.1 = i.1 + 1 := by simp; omega
          have h2 : ¬ t.succ.1 ≤ i.1 := by simp; omega
          have h2c : ¬ t.succ.1 = i.1 + 1 := by simp; omega
          rw [hg_eq _ h1 h1b, hg_gt _ h2 h2c]
          have e : (⟨t.succ.1 - 1, by omega⟩ : Fin (k + 1)) = i.succ := by
            apply Fin.ext; simp; omega
          rw [e]
          exact hb
        · have h1 : ¬ t.castSucc.1 ≤ i.1 := by simp; omega
          have h1c : ¬ t.castSucc.1 = i.1 + 1 := by simp; omega
          have h2 : ¬ t.succ.1 ≤ i.1 := by simp; omega
          have h2c : ¬ t.succ.1 = i.1 + 1 := by simp; omega
          rw [hg_gt _ h1 h1c, hg_gt _ h2 h2c]
          have e1 : (⟨t.castSucc.1 - 1, by omega⟩ : Fin (k + 1)) =
              (⟨t.1 - 1, by omega⟩ : Fin k).castSucc := by apply Fin.ext; simp
          have e2 : (⟨t.succ.1 - 1, by omega⟩ : Fin (k + 1)) =
              (⟨t.1 - 1, by omega⟩ : Fin k).succ := by apply Fin.ext; simp; omega
          rw [e1, e2]
          exact P.adj ⟨t.1 - 1, by omega⟩
  have hQ0 : g 0 = P.f 0 := by
    have h := hg_le 0 (by change 0 ≤ i.1; omega)
    rw [h]
    congr 1
  have hrange : Set.range g = insert w (Set.range P.f) := by
    ext v
    constructor
    · rintro ⟨t, rfl⟩
      by_cases h1 : t.1 ≤ i.1
      · rw [hg_le t h1]
        exact Set.mem_insert_of_mem _ ⟨⟨t.1, by omega⟩, rfl⟩
      · by_cases h2 : t.1 = i.1 + 1
        · rw [hg_eq t h1 h2]
          exact Set.mem_insert_iff.mpr (Or.inl rfl)
        · rw [hg_gt t h1 h2]
          exact Set.mem_insert_of_mem _ ⟨⟨t.1 - 1, by omega⟩, rfl⟩
    · intro hv
      rcases Set.mem_insert_iff.mp hv with h | h
      · subst h
        refine ⟨⟨i.1 + 1, by omega⟩, ?_⟩
        have hnt : ¬ (i.1 + 1) ≤ i.1 := by omega
        rw [hg_eq _ hnt rfl]
      · obtain ⟨j, rfl⟩ := h
        by_cases hj : j.1 ≤ i.1
        · refine ⟨⟨j.1, by omega⟩, ?_⟩
          rw [hg_le ⟨j.1, by omega⟩ (by change j.1 ≤ i.1; exact hj)]
        · refine ⟨⟨j.1 + 1, by omega⟩, ?_⟩
          have hnt : ¬ (j.1 + 1) ≤ i.1 := by omega
          have hne : ¬ (j.1 + 1) = i.1 + 1 := by omega
          rw [hg_gt ⟨j.1 + 1, by omega⟩ hnt hne]
          congr 1
  exact ⟨⟨g, hginj, hgadj⟩, hQ0, hrange⟩

/-- **`HasHamPathFromNuCellA` from an insertable pair**: if `P` is a path of `C` covering
all of `C` but one vertex `w ∈ C`, starts at a neighbour of `u`, and `w` is adjacent to two
consecutive vertices of `P`, then `C` has a Hamilton path starting at a neighbour of `u`. -/
theorem hasHamPathFromNuCellA_of_insert (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (u w : V)
    (P : PathVec G (C.card - 2))
    (hPcov : ∀ i : Fin ((C.card - 2) + 1), P.f i ∈ C)
    (hsurj : ∀ v ∈ C, v = w ∨ ∃ i : Fin ((C.card - 2) + 1), P.f i = v)
    (hwC : w ∈ C) (hwout : w ∉ Set.range P.f)
    (hu : G.Adj u (P.f 0))
    (i : Fin (C.card - 2))
    (ha : G.Adj (P.f i.castSucc) w) (hb : G.Adj w (P.f i.succ)) :
    HasHamPathFromNuCellA G C u := by
  have hcard3 : 3 ≤ C.card := by
    have := i.2
    omega
  obtain ⟨Q, hQ0, hQr⟩ := pathVec_insert P hwout i ha hb
  have hk : C.card - 2 + 1 = C.card - 1 := by omega
  refine ⟨pathVecCongr hk Q, ?_, ?_, ?_⟩
  · intro j
    have hmem : (pathVecCongr hk Q).f j ∈ Set.range Q.f :=
      ⟨⟨j.1, by omega⟩, rfl⟩
    rw [hQr] at hmem
    rcases Set.mem_insert_iff.mp hmem with h | ⟨t, ht⟩
    · rw [h]
      exact hwC
    · rw [← ht]
      exact hPcov t
  · intro v hv
    have hmem : v ∈ Set.range Q.f := by
      rw [hQr]
      rcases hsurj v hv with h | ⟨t, ht⟩
      · exact Set.mem_insert_iff.mpr (Or.inl h)
      · exact Set.mem_insert_of_mem _ ⟨t, ht⟩
    obtain ⟨j, hj⟩ := hmem
    refine ⟨⟨j.1, by omega⟩, ?_⟩
    simp only [pathVecCongr]
    exact hj
  · have h1 : (pathVecCongr hk Q).f 0 = P.f 0 := by
      have h2 : (pathVecCongr hk Q).f 0 = Q.f 0 := by
        simp only [pathVecCongr]
        congr 1
      rw [h2, hQ0]
    rw [h1]
    exact hu

/-! ## 3. The `¬ HasHamPathFromNuCellA` structural exclusion -/

/-- **Missing vertex has no two consecutive neighbours**: let `P` be a path of `C`
covering `C \ {w}` (`w ∈ C`), starting at a neighbour of `u`.  If `¬ HasHamPathFromNuCellA G C u`,
then `w` is not adjacent to two consecutive vertices of `P`. -/
theorem missing_not_adj_consecutive (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (u w : V)
    (P : PathVec G (C.card - 2))
    (hPcov : ∀ i : Fin ((C.card - 2) + 1), P.f i ∈ C)
    (hsurj : ∀ v ∈ C, v = w ∨ ∃ i : Fin ((C.card - 2) + 1), P.f i = v)
    (hwC : w ∈ C) (hwout : w ∉ Set.range P.f)
    (hu : G.Adj u (P.f 0))
    (hHP : ¬ HasHamPathFromNuCellA G C u)
    (i : Fin (C.card - 2)) :
    ¬ (G.Adj (P.f i.castSucc) w ∧ G.Adj w (P.f i.succ)) := by
  rintro ⟨ha, hb⟩
  exact hHP (hasHamPathFromNuCellA_of_insert G C u w P hPcov hsurj hwC hwout hu i ha hb)

/-! ## 4. Exact interface of the remaining obligation -/

/-- **Insertion core**: in every witness-free residual context there is a path of `C1`
covering `C1 \ {w}` (`w ∈ C1`), starting at a neighbour of `u`, such that `w` is adjacent to
two consecutive vertices of the path. -/
def InsertCore (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) : Prop :=
  ∀ (u : V) (C1 : Finset V), C1 = (Finset.univ.erase u).erase z →
    G.Adj u z → IsConnectedSet G C1 → G.degree z = 1 →
    (∀ v : V, v ≠ z → 3 ≤ G.degree v) →
    9 ≤ Fintype.card V → Fintype.card V ≤ 11 →
    (∀ v : V, G.degree v ≤ 5) →
    ((G.neighborFinset u ∩ C1).card = 2 ∨ (G.neighborFinset u ∩ C1).card = 3) →
    C1.card + 2 * (G.neighborFinset u ∩ C1).card ≤ 14 →
    (∀ D₀ : Finset V, D₀.card ≤ 3 → D₀.Nonempty →
      (G.induce (D₀ : Set V)).Connected → (extN G D₀).card ≤ 5) →
    ∃ (w : V) (P : PathVec G (C1.card - 2)),
      w ∈ C1 ∧ (∀ i : Fin ((C1.card - 2) + 1), P.f i ∈ C1) ∧
        (∀ v ∈ C1, v = w ∨ ∃ i : Fin ((C1.card - 2) + 1), P.f i = v) ∧
        w ∉ Set.range P.f ∧ G.Adj u (P.f 0) ∧
        ∃ i : Fin (C1.card - 2), G.Adj (P.f i.castSucc) w ∧ G.Adj w (P.f i.succ)

/-- **`BadResidual G z` follows from the insertion core**. -/
theorem badResidual_of_insertCore (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    (h : InsertCore G z) : BadResidual G z := by
  intro u C1 hC1eq huz hconn hdz1 hrest hn9 hn11 hle5 hA23 h14 hno
  obtain ⟨w, P, hwC, hPcov, hsurj, hwout, hu, i, ha, hb⟩ :=
    h u C1 hC1eq huz hconn hdz1 hrest hn9 hn11 hle5 hA23 h14 hno
  exact hasHamPathFromNuCellA_of_insert G C1 u w P hPcov hsurj hwC hwout hu i ha hb

/-- **`PosaResidualMin G z` follows from the insertion core** (via `BadResidual`). -/
theorem posaResidualMin_of_insertCore (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    (h : InsertCore G z) : PosaResidualMin G z :=
  posaResidualMin_of_badResidual G z (badResidual_of_insertCore G z h)

end WOWII190
