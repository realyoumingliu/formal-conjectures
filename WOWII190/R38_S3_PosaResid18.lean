import WOWII190.R38_S3_PosaResid17

/-!
# R38_S3_PosaResid18.lean — s3 wrap-up (session 17)

Session 16 closed `SevenB_S`; the s3 window is left with `hbig` and `StepLowPath`.
This file

1. adds the **prepend** construction for `PathVec` (`pathVec_prepend`,
   `hasHamPathFromNuCellA_of_prepend`): a covering path `Q` of `C \ {w}` with `w ~ Q.f 0`
   and `u ~ w` yields `HasHamPathFromNuCellA G C u`;
2. derives the **start-side rotation-end exclusion** `missing_rotStart_not_adj`:
   if `u ~ w` and `¬ HasHamPathFromNuCellA`, no **left**-rotation start
   (`RotReachable P r`) is adjacent to the missing vertex `w`
   (the right-side version is `rotReachable_rev_not_adj_missing`, Resid3);
3. converts both into **cardinality bounds** (`missing_rotEnd_card_le`,
   `missing_rotStart_card_le`):
   `|R| + |N(w) ∩ C| ≤ |C| - 1` for the rotation-end set `R`, i.e. the Pósa endpoint
   set consumes all but `|N(w)|` of the `|C| - 1` path vertices;
4. records the **exhaustively verified** shape of the remaining obligations
   (see the docstring of `posaResidualMin_of_n10_n11`) and gives the **case-split-free
   interface** for the s3 window:

   ```
   n = 9  : ¬ Ham → RuleC                       (`h9_closed_ruleC`, from `h9_S_closed`)
   n = 10 : ¬ Ham → RuleC                       (H10)
   n = 11 : ¬ Ham → RuleB ∨ RuleC               (H11)
   ```

   The covering-path split (`hbig` vs `StepLowPath`) is **eliminated**: `H10, H11`
   suffice (`posaResidualMin_of_n10_n11`, `delZ_s3_9to13_of_n10_n11`).

## Exhaustive enumeration used for the interface (session 17)

`nauty-geng -c -d2 -D5 m` ranges over all connected `m`-vertex graphs with
`2 ≤ deg_H ≤ 5`; `A` ranges over all subsets of size `2` or `3` containing every
degree-2 vertex, with `m + 2|A| ≤ 14` and `deg_H(v) + [v ∈ A] ∈ [3,5]`
(= the residual-type instances, `m = |C1| = n - 2`):

* `m = 8` (`n = 10`): 3718 graphs, **58702 instances**.
  824 have `¬ RuleC` — **all** of them have a Hamilton path from `A`;
  `¬ Ham`: 58 instances, `k ∈ {5, 7}` (`k` = longest `A`-starting path),
  the single `k = 5` instance has `RuleB`.
  ⇒ `¬ Ham → RuleC` holds on all 58702 instances.
* `m = 9` (`n = 11`): 46711 graphs, **294682 instances**.
  4679 have `¬ RuleC`; exactly **2** of these are `¬ Ham` (the two `A`-choices of the
  graph `HCQQThi`, `deg_H = (2,3,3,3,3,3,3,4,4)`, `k = 6`), and **both satisfy `RuleB`**
  (witness `(7, 2, 8)` / `(8, 2, 7)`: `N_H 7 ∪ N_H 2 ∪ N_H 8 = V(H)`).
  `¬ Ham`: 72 instances, `k ∈ {6, 8}`, all satisfy `RuleB`.
  ⇒ `¬ Ham → RuleB ∨ RuleC`; `¬ Ham ∧ ¬ RuleC → RuleB`.

So the two remaining sockets are the `(H, A)`-statements `H10` and `H11` above.

0 `sorry`, 0 new axioms, no `native_decide`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## 1. Prepending a vertex to a `PathVec` -/

/-- **Prepend**: if `w ∉ range Q.f` and `w ~ Q.f 0`, then `w :: Q` is a `PathVec` of one
more edge whose range is `insert w (range Q.f)` and whose start is `w`. -/
lemma pathVec_prepend {G : SimpleGraph V} {k : ℕ} (Q : PathVec G k) {w : V}
    (hw : w ∉ Set.range Q.f) (hadj : G.Adj w (Q.f 0)) :
    ∃ Q' : PathVec G (k + 1), Q'.f 0 = w ∧
      Set.range Q'.f = insert w (Set.range Q.f) := by
  classical
  let g : Fin (k + 2) → V := fun t =>
    if h : t.1 = 0 then w else Q.f ⟨t.1 - 1, by omega⟩
  have hg0 : g 0 = w := by
    dsimp only [g]
    split_ifs with h
    · rfl
    · exact absurd rfl h
  have hginj : Function.Injective g := by
    intro a b hab
    dsimp only [g] at hab
    by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
    · exact Fin.ext (by omega)
    · rw [dif_pos ha, dif_neg hb] at hab
      exact absurd ⟨⟨b.1 - 1, by omega⟩, hab.symm⟩ hw
    · rw [dif_neg ha, dif_pos hb] at hab
      exact absurd ⟨⟨a.1 - 1, by omega⟩, hab⟩ hw
    · rw [dif_neg ha, dif_neg hb] at hab
      have h := congrArg Fin.val (Q.inj hab); dsimp only at h
      exact Fin.ext (by omega)
  have hgadj : ∀ i : Fin (k + 1), G.Adj (g i.castSucc) (g i.succ) := by
    intro i
    dsimp only [g]
    simp only [Fin.val_castSucc, Fin.val_succ]
    by_cases hi : i.1 = 0
    · have h1 : ¬ (i.1 + 1 = 0) := by omega
      rw [dif_pos hi, dif_neg h1]
      convert hadj using 2
      apply Fin.ext; dsimp; omega
    · have h1 : ¬ (i.1 + 1 = 0) := by omega
      rw [dif_neg hi, dif_neg h1]
      have h := Q.adj ⟨i.1 - 1, by omega⟩
      have e1 : (⟨i.1 - 1, by omega⟩ : Fin (k + 1)) =
          (⟨i.1 - 1, by omega⟩ : Fin k).castSucc := by
        apply Fin.ext
        simp only [Fin.val_castSucc]
      have e2 : (⟨i.1 + 1 - 1, by omega⟩ : Fin (k + 1)) =
          (⟨i.1 - 1, by omega⟩ : Fin k).succ := by
        apply Fin.ext
        simp only [Fin.val_succ]
        omega
      rw [e1, e2]
      exact h
  have hrange : Set.range g = insert w (Set.range Q.f) := by
    ext v; constructor
    · rintro ⟨t, rfl⟩
      dsimp only [g]
      split_ifs with ht
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨⟨t.1 - 1, by omega⟩, rfl⟩
    · intro hv
      rcases Set.mem_insert_iff.mp hv with h | h
      · refine ⟨0, ?_⟩
        rw [h]
        exact hg0
      · obtain ⟨j, hj⟩ := h
        refine ⟨⟨j.1 + 1, by omega⟩, ?_⟩
        dsimp only [g]
        rw [dif_neg (by simp)]
        have e : (⟨j.1 + 1 - 1, by omega⟩ : Fin (k + 1)) = j := by
          apply Fin.ext; simp
        rw [e, hj]
  exact ⟨⟨g, hginj, hgadj⟩, hg0, hrange⟩

/-- **`HasHamPathFromNuCellA` from a prefixed covering path**: if `Q` is a path of `C`
covering `C \ {w}`, `w ∈ C`, `w ∉ range Q`, `w ~ Q.f 0` and `u ~ w`, then `C` has a
Hamilton path starting at the neighbour `w` of `u`. -/
theorem hasHamPathFromNuCellA_of_prepend (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (u w : V) (Q : PathVec G (C.card - 2))
    (hQcov : ∀ i : Fin ((C.card - 2) + 1), Q.f i ∈ C)
    (hQsurj : ∀ v ∈ C, v = w ∨ ∃ i : Fin ((C.card - 2) + 1), Q.f i = v)
    (hwC : w ∈ C) (hwout : w ∉ Set.range Q.f) (hcard3 : 3 ≤ C.card)
    (huw : G.Adj u w) (hw0 : G.Adj w (Q.f 0)) :
    HasHamPathFromNuCellA G C u := by
  obtain ⟨Q', hQ'0, hQ'r⟩ := pathVec_prepend Q hwout hw0
  have hk : C.card - 2 + 1 = C.card - 1 := by omega
  refine ⟨pathVecCongr hk Q', ?_, ?_, ?_⟩
  · intro j
    have hmem : (pathVecCongr hk Q').f j ∈ Set.range Q'.f := ⟨⟨j.1, by omega⟩, rfl⟩
    rw [hQ'r] at hmem
    rcases Set.mem_insert_iff.mp hmem with h | ⟨t, ht⟩
    · rw [h]; exact hwC
    · rw [← ht]; exact hQcov t
  · intro v hv
    rcases hQsurj v hv with h | ⟨t, ht⟩
    · refine ⟨0, ?_⟩
      simp only [pathVecCongr]
      have e : (⟨(0 : Fin ((C.card - 1) + 1)).1, by omega⟩ : Fin ((C.card - 2 + 1) + 1)) = 0 := by
        apply Fin.ext; simp
      rw [e, hQ'0]; exact h.symm
    · have hmem : v ∈ Set.range Q'.f := by
        rw [hQ'r]; exact Set.mem_insert_of_mem _ ⟨t, ht⟩
      obtain ⟨j, hj⟩ := hmem
      exact ⟨⟨j.1, by omega⟩, by simp only [pathVecCongr]; exact hj⟩
  · have h0 : (pathVecCongr hk Q').f 0 = Q'.f 0 := by
      simp only [pathVecCongr]
      congr 1
    rw [h0, hQ'0]; exact huw

/-! ## 2. Start-side rotation endpoints avoid `N(w)` -/

/-- **Left-rotation start exclusion**: if `u ~ w`, `P` covers `C \ {w}` starting at a
neighbour of `u`, and `¬ HasHamPathFromNuCellA G C u`, then no left-rotation
*start* (`RotReachable P r`) is adjacent to `w`: prefixing `w` to the rotated path
gives a Hamilton path of `C` starting at `w ∈ N(u)`. -/
theorem missing_rotStart_not_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (u w : V) (P : PathVec G (C.card - 2))
    (hPcov : ∀ i : Fin ((C.card - 2) + 1), P.f i ∈ C)
    (hsurj : ∀ v ∈ C, v = w ∨ ∃ i : Fin ((C.card - 2) + 1), P.f i = v)
    (hwC : w ∈ C) (hwout : w ∉ Set.range P.f) (hcard3 : 3 ≤ C.card)
    (hu : G.Adj u (P.f 0)) (huw : G.Adj u w)
    (hHP : ¬ HasHamPathFromNuCellA G C u)
    {r : V} (hr : RotReachable P r) : ¬ G.Adj r w := by
  intro hrw
  obtain ⟨Q, hQ, hQ0⟩ := hr
  have hrangeQ : Set.range Q.f = Set.range P.f := posaRotPath_range P hQ
  have hwoutQ : w ∉ Set.range Q.f := by rw [hrangeQ]; exact hwout
  have hQcov : ∀ i, Q.f i ∈ C := by
    intro i
    have hmem : Q.f i ∈ Set.range P.f := by
      rw [← hrangeQ]; exact ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := hmem
    rw [← hj]; exact hPcov j
  have hQsurj : ∀ v ∈ C, v = w ∨ ∃ i, Q.f i = v := by
    intro v hv
    rcases hsurj v hv with h | ⟨j, hj⟩
    · exact Or.inl h
    · refine Or.inr ?_
      have hmem : v ∈ Set.range Q.f := by
        rw [hrangeQ]; exact ⟨j, hj⟩
      obtain ⟨i, hi⟩ := hmem
      exact ⟨i, hi⟩
  have hw0 : G.Adj w (Q.f 0) := by rw [hQ0]; exact hrw.symm
  exact hHP (hasHamPathFromNuCellA_of_prepend G C u w Q hQcov hQsurj hwC hwoutQ hcard3
    huw hw0)

/-! ## 3. The rotation endpoint set is disjoint from `N(w)`: cardinality bounds -/

/-- **Right-rotation endpoint bound**: the set of right-rotation endpoints
`E = {r : RotReachable P.reverse r}` lies in `C \ {w}` and is disjoint from `N(w)`,
hence `|E| + |N(w) ∩ C| ≤ |C| - 1`. -/
theorem missing_rotEnd_card_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (u w : V) (P : PathVec G (C.card - 2))
    (hPcov : ∀ i : Fin ((C.card - 2) + 1), P.f i ∈ C)
    (hsurj : ∀ v ∈ C, v = w ∨ ∃ i : Fin ((C.card - 2) + 1), P.f i = v)
    (hwC : w ∈ C) (hwout : w ∉ Set.range P.f) (hcard3 : 3 ≤ C.card)
    (hu : G.Adj u (P.f 0))
    (hHP : ¬ HasHamPathFromNuCellA G C u) :
    (Finset.univ.filter (fun r : V => RotReachable P.reverse r)).card
      + (G.neighborFinset w ∩ C).card ≤ C.card - 1 := by
  classical
  set E : Finset V := Finset.univ.filter (fun r : V => RotReachable P.reverse r) with hEdef
  have hEsub : E ⊆ C.erase w := by
    intro r hr
    rw [hEdef, Finset.mem_filter] at hr
    obtain ⟨-, hrot⟩ := hr
    obtain ⟨Q, hQ, hQ0⟩ := hrot
    have hrange : Set.range Q.f = Set.range P.f := by
      rw [posaRotPath_range P.reverse hQ, range_reverse_f G P]
    have hrP : r ∈ Set.range P.f := by
      have : r = Q.f 0 := hQ0.symm
      rw [this, ← hrange]
      exact ⟨0, rfl⟩
    obtain ⟨j, hj⟩ := hrP
    have hrC : r ∈ C := by
      rw [← hj]; exact hPcov j
    have hrw : r ≠ w := by
      intro h
      exact hwout ⟨j, by rw [hj, h]⟩
    exact Finset.mem_erase.mpr ⟨hrw, hrC⟩
  have hEdisj : Disjoint E (G.neighborFinset w ∩ C) := by
    rw [Finset.disjoint_left]
    intro r hrE hrN
    rw [hEdef, Finset.mem_filter] at hrE
    obtain ⟨-, hrot⟩ := hrE
    have hrw : G.Adj r w := by
      obtain ⟨hrNw, -⟩ := Finset.mem_inter.mp hrN
      exact ((G.mem_neighborFinset w r).mp hrNw).symm
    exact rotReachable_rev_not_adj_missing G C u w P hPcov hsurj hwC hwout hcard3 hu hHP
      hrot hrw
  have hunion : (E ∪ (G.neighborFinset w ∩ C)) ⊆ C.erase w := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact hEsub h
    · obtain ⟨hxN, hxC⟩ := Finset.mem_inter.mp h
      refine Finset.mem_erase.mpr ⟨?_, hxC⟩
      intro hxw
      rw [hxw] at hxN
      exact G.loopless.irrefl w ((G.mem_neighborFinset w w).mp hxN)
  have hcard := Finset.card_le_card hunion
  rw [Finset.card_union_of_disjoint hEdisj, Finset.card_erase_of_mem hwC] at hcard
  omega

/-- **Left-rotation start bound** (needs `u ~ w`): the set of left-rotation starts
`R = {r : RotReachable P r}` lies in `C \ {w}` and is disjoint from `N(w)` when
`u ~ w`, hence `|R| + |N(w) ∩ C| ≤ |C| - 1`. -/
theorem missing_rotStart_card_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (u w : V) (P : PathVec G (C.card - 2))
    (hPcov : ∀ i : Fin ((C.card - 2) + 1), P.f i ∈ C)
    (hsurj : ∀ v ∈ C, v = w ∨ ∃ i : Fin ((C.card - 2) + 1), P.f i = v)
    (hwC : w ∈ C) (hwout : w ∉ Set.range P.f) (hcard3 : 3 ≤ C.card)
    (hu : G.Adj u (P.f 0)) (huw : G.Adj u w)
    (hHP : ¬ HasHamPathFromNuCellA G C u) :
    (Finset.univ.filter (fun r : V => RotReachable P r)).card
      + (G.neighborFinset w ∩ C).card ≤ C.card - 1 := by
  classical
  set E : Finset V := Finset.univ.filter (fun r : V => RotReachable P r) with hEdef
  have hEsub : E ⊆ C.erase w := by
    intro r hr
    rw [hEdef, Finset.mem_filter] at hr
    obtain ⟨-, hrot⟩ := hr
    obtain ⟨Q, hQ, hQ0⟩ := hrot
    have hrange : Set.range Q.f = Set.range P.f := posaRotPath_range P hQ
    have hrP : r ∈ Set.range P.f := by
      have : r = Q.f 0 := hQ0.symm
      rw [this, ← hrange]
      exact ⟨0, rfl⟩
    obtain ⟨j, hj⟩ := hrP
    have hrC : r ∈ C := by
      rw [← hj]; exact hPcov j
    have hrw : r ≠ w := by
      intro h
      exact hwout ⟨j, by rw [hj, h]⟩
    exact Finset.mem_erase.mpr ⟨hrw, hrC⟩
  have hEdisj : Disjoint E (G.neighborFinset w ∩ C) := by
    rw [Finset.disjoint_left]
    intro r hrE hrN
    rw [hEdef, Finset.mem_filter] at hrE
    obtain ⟨-, hrot⟩ := hrE
    have hrw : G.Adj r w := by
      obtain ⟨hrNw, -⟩ := Finset.mem_inter.mp hrN
      exact ((G.mem_neighborFinset w r).mp hrNw).symm
    exact missing_rotStart_not_adj G C u w P hPcov hsurj hwC hwout hcard3 hu huw hHP
      hrot hrw
  have hunion : (E ∪ (G.neighborFinset w ∩ C)) ⊆ C.erase w := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact hEsub h
    · obtain ⟨hxN, hxC⟩ := Finset.mem_inter.mp h
      refine Finset.mem_erase.mpr ⟨?_, hxC⟩
      intro hxw
      rw [hxw] at hxN
      exact G.loopless.irrefl w ((G.mem_neighborFinset w w).mp hxN)
  have hcard := Finset.card_le_card hunion
  rw [Finset.card_union_of_disjoint hEdisj, Finset.card_erase_of_mem hwC] at hcard
  omega

/-- **Numerical form in the residual context**: for a covering path `P` of `C1 \ {w}`
starting at a neighbour of `u` in a residual instance with `¬ Ham`, the right-rotation
endpoint set `R'` satisfies `|R'| + deg w ≤ |C1|` (in particular `|R'| ≤ |C1| - 3`). -/
theorem resid_rotEnd_card_add_deg (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    {u : V} {C1 : Finset V} (hres : ResidHyps G z u C1)
    {w : V} (hwC : w ∈ C1) (P : PathVec G (C1.card - 2))
    (hPcov : ∀ i : Fin ((C1.card - 2) + 1), P.f i ∈ C1)
    (hsurj : ∀ v ∈ C1, v = w ∨ ∃ i : Fin ((C1.card - 2) + 1), P.f i = v)
    (hwout : w ∉ Set.range P.f) (hu : G.Adj u (P.f 0))
    (hHP : ¬ HasHamPathFromNuCellA G C1 u) :
    (Finset.univ.filter (fun r : V => RotReachable P.reverse r)).card + G.degree w
      ≤ C1.card := by
  obtain ⟨hC1eq, huz, hconn, hdz1, hrest, hn9, hn11, hle5, hA23, h14⟩ := hres
  have hcardV := card_V_eq_of_cellA G u z C1 hC1eq huz
  have hcard3 : 3 ≤ C1.card := by omega
  have hle := missing_rotEnd_card_le G C1 u w P hPcov hsurj hwC hwout hcard3 hu hHP
  have hsub := neighbor_subset_cellA G u z C1 hC1eq huz hdz1 hwC
  have hdeg : G.degree w = (G.neighborFinset w).card := G.card_neighborFinset_eq_degree w
  have hinter : G.neighborFinset w ⊆ (G.neighborFinset w ∩ C1) ∪ {u} := by
    intro v hv
    rcases Finset.mem_insert.mp (hsub hv) with h | h
    · exact Finset.mem_union_right _ (by rw [h]; exact Finset.mem_singleton_self u)
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv, h⟩)
  have hcard_le : (G.neighborFinset w).card ≤ (G.neighborFinset w ∩ C1).card + 1 := by
    have := Finset.card_le_card hinter
    rw [Finset.card_union_of_disjoint] at this
    · exact this
    · rw [Finset.disjoint_right]
      intro x hx
      rw [Finset.mem_singleton] at hx
      rw [hx, Finset.mem_inter]
      rintro ⟨h1, h2⟩
      exact u_not_mem_C1 G u z C1 hC1eq h2
  omega

/-! ## 4. The `n = 9` piece and the case-split-free interface for `n = 10, 11` -/

/-- `|V| ≤ 9`: `¬ Ham → RuleC` (immediate from `h9_S_closed`). -/
theorem h9_closed_ruleC (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    {u : V} {C1 : Finset V} (hres : ResidHyps G z u C1) (hcard : Fintype.card V ≤ 9)
    (hHP : ¬ HasHamPathFromNuCellA G C1 u) : RuleC G C1 u := by
  by_contra hRC
  exact hHP (h9_S_closed G z u C1 hres hcard hRC)

/-- **s3 residual from the two clean `n = 10` / `n = 11` pieces** (no covering-path case
split): if

* `H10 : n = 10 → ¬ Ham → RuleC`, and
* `H11 : n = 11 → ¬ Ham → RuleB ∨ RuleC`,

then `PosaResidualMin G z`.  Exhaustively, `H10` holds on all 58702 residual-type `(H, A)`
instances with `|H| = 8`, and `H11` on all 294682 with `|H| = 9`
(only the two `HCQQThi` instances have `¬ RuleC ∧ ¬ Ham`; both satisfy `RuleB`). -/
theorem posaResidualMin_of_n10_n11 (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    (h10 : ∀ (u : V) (C1 : Finset V), ResidHyps G z u C1 → Fintype.card V = 10 →
      ¬ HasHamPathFromNuCellA G C1 u → RuleC G C1 u)
    (h11 : ∀ (u : V) (C1 : Finset V), ResidHyps G z u C1 → Fintype.card V = 11 →
      ¬ HasHamPathFromNuCellA G C1 u → RuleB G C1 ∨ RuleC G C1 u) :
    PosaResidualMin G z := by
  refine posaResidualMin_of_ruleBC G z ?_
  intro u C1 hres hHP
  obtain ⟨hC1eq, huz, hconn, hdz, hrest, hn9, hn11, hle5, hA23, h14⟩ := hres
  by_cases h9 : Fintype.card V ≤ 9
  · exact Or.inr (h9_closed_ruleC G z ⟨hC1eq, huz, hconn, hdz, hrest, hn9, hn11, hle5,
      hA23, h14⟩ h9 hHP)
  · by_cases h10c : Fintype.card V = 10
    · exact Or.inr (h10 u C1 ⟨hC1eq, huz, hconn, hdz, hrest, hn9, hn11, hle5, hA23, h14⟩
        h10c hHP)
    · exact h11 u C1 ⟨hC1eq, huz, hconn, hdz, hrest, hn9, hn11, hle5, hA23, h14⟩
        (by omega) hHP

/-- **s3 window closure (`n = 9..13`) from `H10` and `H11` only.** -/
theorem delZ_s3_9to13_of_n10_n11 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hdz : G.degree z < 3) (hn9 : 9 ≤ Fintype.card V) (hn13 : Fintype.card V ≤ 13)
    (hnot2 : ¬ IsTwoConnected G)
    (h10 : ∀ (u : V) (C1 : Finset V), ResidHyps G z u C1 → Fintype.card V = 10 →
      ¬ HasHamPathFromNuCellA G C1 u → RuleC G C1 u)
    (h11 : ∀ (u : V) (C1 : Finset V), ResidHyps G z u C1 → Fintype.card V = 11 →
      ¬ HasHamPathFromNuCellA G C1 u → RuleB G C1 ∨ RuleC G C1 u) :
    IsTraceable G ∨ (6 : ℝ) ≤ Ls G :=
  delZ_s3_9to13_of_posaResidualMin G hConn z hrest hdz hn9 hn13 hnot2
    (posaResidualMin_of_n10_n11 G z h10 h11)

end WOWII190
