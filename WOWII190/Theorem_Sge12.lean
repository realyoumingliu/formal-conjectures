import WOWII190.Theorem_S12

/-!
# `Theorem_Sge12.lean` — end-to-end WOWII #190 for ALL `s ≥ 12` (0 sorry)
Combines `Theorem_S12` (`s = 12`) and `Theorem_Sge13` (`s ≥ 13`):
every connected finite simple graph with `secondSmallestDegree G ≥ 12` and
`(Ls G + 1) / 2 ≤ secondSmallestDegree G` is traceable!
-/

namespace WOWII190
open SimpleGraph Finset Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **WOWII #190 for ALL `s = secondSmallestDegree G ≥ 12`, end to end (0 sorry).** -/
theorem conjecture190_s_ge_12 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hs12 : 12 ≤ secondSmallestDegree G)
    (hG : (Ls G + 1) / 2 ≤ (secondSmallestDegree G : ℝ)) : IsTraceable G := by
  by_cases h13 : 13 ≤ secondSmallestDegree G
  · exact conjecture190_s_ge_13 G hConn h13 hG
  · have hs12_eq : secondSmallestDegree G = 12 := by omega
    exact conjecture190_s12 G hConn hs12_eq hG

#print axioms WOWII190.conjecture190_s_ge_12

end WOWII190
