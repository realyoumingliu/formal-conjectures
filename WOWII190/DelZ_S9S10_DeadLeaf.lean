import WOWII190.DeadLeaf3Tier

/-!
# `DelZ_S9S10_DeadLeaf.lean` — the `s ∈ {9, 10}` dead-leaf weight certificates (0 sorry)

Exact LP-optimal 3-tier weights for `s = 9` and `s = 10` (computed by `scipy.optimize.linprog`
and re-verified exactly in `ℚ` by `_w/out/R34_190/lp3.py`, which reproduces the Lean
`point3Weights` values `28.9653 / 30.0459` to the last digit):

* `s = 9`  : `(al, b1, b2, b3) = (1/2, 7/48, 1/8, 0)`,     `nv3Bound = 447/16  = 27.9375 < 28`
* `s = 10` : `(al, b1, b2, b3) = (1/2, 1/7, 1/12, 0)`,     `nv3Bound = 625/21  = 29.7619 < 30`

Both strictly beat the generic `point3Weights` (`28.9653`, `30.0459`), which buys one whole
`Δ` of extra coverage at these two sizes.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exact LP-optimal 3-tier weight witness for `s = 9` (`nv3Bound = 447/16 < 28`). -/
def weights9' : DL3Weights 9 where
  al := 1 / 2
  b1 := 7 / 48
  b2 := 1 / 8
  b3 := 0
  hal := by norm_num
  hb1 := by norm_num
  hb2 := by norm_num
  hb3 := by norm_num
  hr1 := by norm_num
  hr2 := by norm_num
  hr3 := by norm_num
  hr4 := by intro r hr2 hr6; interval_cases r <;> norm_num
  hr4_7 := by norm_num
  hr4_8 := by norm_num
  hr5_hi := by norm_num
  hr5_lo := by norm_num

/-- Exact LP-optimal 3-tier weight witness for `s = 10` (`nv3Bound = 625/21 < 30`). -/
def weights10' : DL3Weights 10 where
  al := 1 / 2
  b1 := 1 / 7
  b2 := 1 / 12
  b3 := 0
  hal := by norm_num
  hb1 := by norm_num
  hb2 := by norm_num
  hb3 := by norm_num
  hr1 := by norm_num
  hr2 := by norm_num
  hr3 := by norm_num
  hr4 := by intro r hr2 hr6; interval_cases r <;> norm_num
  hr4_7 := by norm_num
  hr4_8 := by norm_num
  hr5_hi := by norm_num
  hr5_lo := by norm_num

lemma nv3Bound_weights9'_lt_28 : nv3Bound 9 weights9' < 28 := by
  unfold nv3Bound weights9'
  norm_num

lemma nv3Bound_weights10'_lt_30 : nv3Bound 10 weights10' < 30 := by
  unfold nv3Bound weights10'
  norm_num

/-- **`s = 9`, `δ(G) < s` branch**: `hrest + Ls G < 18` forces `|V| ≤ 27`. -/
theorem delZ_card_le_27_of_s9 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V)
    (hrest : ∀ v : V, v ≠ z → 9 ≤ G.degree v)
    (hLs : Ls G < 2 * (9 : ℝ)) :
    Fintype.card V ≤ 27 := by
  by_contra hle
  push Not at hle
  have hcard_gt : nv3Bound 9 weights9' < (Fintype.card V : ℚ) := by
    have h1 := nv3Bound_weights9'_lt_28
    have h2 : (28 : ℚ) ≤ (Fintype.card V : ℚ) := by
      exact_mod_cast (show 28 ≤ Fintype.card V by omega)
    linarith
  have h2s := deadLeaf3_ls_ge_two_s_delZ_of_weights G hConn (s := 9) (by omega) z hrest
    weights9' hcard_gt
  norm_num at h2s
  linarith

/-- **`s = 10`, `δ(G) < s` branch**: `hrest + Ls G < 20` forces `|V| ≤ 29`. -/
theorem delZ_card_le_29_of_s10 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V)
    (hrest : ∀ v : V, v ≠ z → 10 ≤ G.degree v)
    (hLs : Ls G < 2 * (10 : ℝ)) :
    Fintype.card V ≤ 29 := by
  by_contra hle
  push Not at hle
  have hcard_gt : nv3Bound 10 weights10' < (Fintype.card V : ℚ) := by
    have h1 := nv3Bound_weights10'_lt_30
    have h2 : (30 : ℚ) ≤ (Fintype.card V : ℚ) := by
      exact_mod_cast (show 30 ≤ Fintype.card V by omega)
    linarith
  have h2s := deadLeaf3_ls_ge_two_s_delZ_of_weights G hConn (s := 10) (by omega) z hrest
    weights10' hcard_gt
  norm_num at h2s
  linarith

end WOWII190
