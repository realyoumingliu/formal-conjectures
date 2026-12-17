import WOWII190.Theorem_S11

/-!
# `Theorem_Sge11.lean` — end-to-end WOWII #190 for ALL `s ≥ 11` (0 sorry)
Combines `Theorem_S11` (`s = 11`) and `Theorem_Sge12` (`s ≥ 12`):
every connected finite simple graph with `secondSmallestDegree G ≥ 11` and
`(Ls G + 1) / 2 ≤ secondSmallestDegree G` is traceable!
-/

namespace WOWII190
open SimpleGraph Finset Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **WOWII #190 for ALL `s = secondSmallestDegree G ≥ 11`, end to end (0 sorry).** -/
theorem conjecture190_s_ge_11 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hs11 : 11 ≤ secondSmallestDegree G)
    (hG : (Ls G + 1) / 2 ≤ (secondSmallestDegree G : ℝ)) : IsTraceable G := by
  by_cases h12 : 12 ≤ secondSmallestDegree G
  · exact conjecture190_s_ge_12 G hConn h12 hG
  · have hs11_eq : secondSmallestDegree G = 11 := by omega
    exact conjecture190_s11 G hConn hs11_eq hG

#print axioms WOWII190.conjecture190_s_ge_11

end WOWII190
