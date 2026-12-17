import WOWII190.JoinTough

/-!
# `R37_JoinK1_OneTough.lean` — Universal-apex join preserves 1-toughness (0 sorry)

This is the clean bridge lemma needed to attack the S7–S10 **1-tough** residual cells of
WOWII #190.  Those cells all have the shape:

* `secondSmallestDegree G = s` (so `δ(G) < s`, witnessed by a single low vertex `z`),
* `G' = G - z` is 1-tough, `δ(G') ≥ s - 1`, `|G'| = n - 1`, and
* `n = 2s + Δ` with `Δ ∈ {s - 1, s, s + 1}` (i.e. `n ∈ {3s - 1, 3s, 3s + 1}`).

The natural engine for those cells is the `JoinK1` (join with a universal apex) machinery
(`HoaClosure.joinK1_hoa_window_extract`, `TheoremA_Sge86.joinK1_dom_bmsv`,
`ToughMaster.joinK1_sigma3_ge`).  The apex-join `H = JoinK1 G'` has `|H| = n` vertices and
`δ(H) ≥ s`, so `σ₃(H) ≥ 3s ≥ n` whenever `Δ ≤ s` — exactly the BMSV Theorem 5 regime.

The obstacle is that the existing `ToughMaster.joinK1_isOneTough_of_ls_lt_two_s` needs
`Ls G' < 2(s - 1)` (plus `n' ≤ 3(s-1)+2`), which is **not** available in the 1-tough cells
(only `Ls G < 2s` is given).  The lemma below removes every such hypothesis: the join with a
universal apex preserves 1-toughness *unconditionally*.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Join with a universal apex preserves 1-toughness** (0 sorry).

If `G` is connected and 1-tough, then `JoinK1 G` is 1-tough.  In particular the hypothesis
`Ls G < 2s` and `n ≤ 3s + 2` of `ToughMaster.joinK1_isOneTough_of_ls_lt_two_s` are *not* needed:
adding a vertex adjacent to every other vertex can only decrease the number of components left
by any cut. -/
theorem joinK1_isOneTough_of_oneTough (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (htough : IsOneTough G) :
    IsOneTough (JoinK1 G) := by
  by_contra hnot
  obtain ⟨S, hSne, f, hsurj, hconst⟩ := exists_cut_of_not_oneTough_joinK1 G hConn hnot
  -- `f : {v // v ∉ S} → Fin (S.card + 2)`; collapse the last two colours into one to get a
  -- surjection into `Fin (S.card + 1)` that is still constant along edges.
  let g : {v : V // v ∉ S} → Fin (S.card + 1) := fun v =>
    ⟨min (f v).1 S.card, by
      have hle : min (f v).1 S.card ≤ S.card := Nat.min_le_right _ _
      omega⟩
  have hg_surj : Function.Surjective g := by
    intro y
    obtain ⟨w, hw⟩ := hsurj ⟨y.1, by omega⟩
    refine ⟨w, ?_⟩
    apply Fin.ext
    dsimp [g]
    rw [hw]
    have hy : y.1 ≤ S.card := by omega
    simp [min_eq_left hy]
  have hg_const : ∀ u v : {v : V // v ∉ S}, G.Adj u.1 v.1 → g u = g v := by
    intro u v huv
    apply Fin.ext
    dsimp [g]
    exact congrArg (fun k : Fin (S.card + 2) => min k.1 S.card) (hconst u v huv)
  obtain ⟨u, v, huv, hne⟩ := htough S hSne g hg_surj
  exact hne (hg_const u v huv)

/-- **Bridge for the S7–S10 1-tough residual cells** (0 sorry).

If `G' = G - z` is connected and 1-tough, then `JoinK1 G'` is 1-tough.  Combined with
`ToughMaster.joinK1_sigma3_ge` and `bmsv_theorem5`, this makes `JoinK1 G'` a 1-tough graph on
`|V|` vertices with `σ₃ ≥ 3(s - 1) + 3 = 3s`, ready for `joinK1_dom_bmsv` /
`joinK1_hoa_window_extract` whenever `n = 2s + Δ` with `Δ ≤ s`. -/
theorem joinK1_delZ_isOneTough (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    (hConn' : (G.induce {v : V | v ≠ z}).Connected)
    (htough : IsOneTough (G.induce {v : V | v ≠ z})) :
    IsOneTough (JoinK1 (G.induce {v : V | v ≠ z})) :=
  joinK1_isOneTough_of_oneTough (G.induce {v : V | v ≠ z}) hConn' htough

#check WOWII190.joinK1_isOneTough_of_oneTough
#check WOWII190.joinK1_delZ_isOneTough
#print axioms WOWII190.joinK1_isOneTough_of_oneTough
#print axioms WOWII190.joinK1_delZ_isOneTough

end WOWII190
