import WOWII190.Theorem_Sge14
import WOWII190.Theorem_S13

/-!
# `Theorem_Sge13.lean` — end-to-end WOWII #190 for ALL `s ≥ 13` (0 sorry)
Unconditional proof of WOWII #190 for every connected simple graph `G` on `n > 1` vertices
with `secondSmallestDegree G ≥ 13` (all `n`, all `δ(G)`, 0 sorry, standard axioms only).
-/

namespace WOWII190
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **WOWII #190 for `s = secondSmallestDegree G ≥ 13`, end to end (0 sorry).** -/
theorem conjecture190_s_ge_13 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hs : 13 ≤ secondSmallestDegree G)
    (hG : (Ls G + 1) / 2 ≤ (secondSmallestDegree G : ℝ)) : IsTraceable G := by
  by_cases h14 : 14 ≤ secondSmallestDegree G
  · exact conjecture190_s_ge_14 G hConn h14 hG
  · exact conjecture190_s13 G hConn (by omega) hG

#print axioms conjecture190_s_ge_13

end WOWII190
