import WOWII190.Theorem_Sge16
import WOWII190.Theorem_S15
import WOWII190.Theorem_S14

/-!
# `Theorem_Sge14.lean` — end-to-end WOWII #190 for ALL `s ≥ 14` (0 sorry)
Unconditional proof of WOWII #190 for every connected simple graph `G` on `n > 1` vertices
with `secondSmallestDegree G ≥ 14` (all `n`, all `δ(G)`, 0 sorry, standard axioms only).
-/

namespace WOWII190
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **WOWII #190 for `s = secondSmallestDegree G ≥ 14`, end to end (0 sorry).** -/
theorem conjecture190_s_ge_14 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hs : 14 ≤ secondSmallestDegree G)
    (hG : (Ls G + 1) / 2 ≤ (secondSmallestDegree G : ℝ)) : IsTraceable G := by
  by_cases h16 : 16 ≤ secondSmallestDegree G
  · exact conjecture190_s_ge_16 G hConn h16 hG
  · by_cases h15 : secondSmallestDegree G = 15
    · exact conjecture190_s15 G hConn h15 hG
    · exact conjecture190_s14 G hConn (by omega) hG

#print axioms conjecture190_s_ge_14

end WOWII190
