import WOWII190.TheoremA_Sge5
import WOWII190.DelZ_SmallDelta

/-!
# `Theorem_Sge19.lean` — end-to-end main theorem for `s ≥ 19` (0 sorry)

Merges the two branches of `branch_split_of_secondSmallestDegree`:

* `∀ v, s ≤ G.degree v`            → `theoremA_s_ge_5`   (the existing `s ≥ 5` engine)
* `∃ z, deg z < s ∧ ∀ v ≠ z, s ≤ deg v` → `delZ_close_ge19` (NEW, unconditional in `n`)

so that the whole `s ≥ 19` range is closed by a single unconditional theorem.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **WOWII #190, `s = secondSmallestDegree G ≥ 19`, end to end.**

The hypothesis `hG` is the `σ`-form of `L_s(G) ≤ 2σ(G) − 1`:
`(L_s G + 1) / 2 ≤ σ(G)`.  Note this is *equivalent* to `L_s G < 2σ(G)` in `ℝ`
(`(L+1)/2 ≤ s  ⟺  L ≤ 2s−1  ⟺  L < 2s`), so no integrality is lost by the rational form. -/
theorem conjecture190_s_ge_19 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hs : 19 ≤ secondSmallestDegree G)
    (hG : (Ls G + 1) / 2 ≤ (secondSmallestDegree G : ℝ)) :
    IsTraceable G := by
  have hLs : Ls G < 2 * (secondSmallestDegree G : ℝ) := by linarith
  have hs5 : 5 ≤ secondSmallestDegree G := by omega
  rcases branch_split_of_secondSmallestDegree G with hmin | ⟨z, hdz, hrest⟩
  · exact theoremA_s_ge_5 G hConn hs5 hmin hLs
  · exact delZ_close_ge19 G hConn z hs hrest hdz hLs

end WOWII190
