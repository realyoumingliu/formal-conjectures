import WOWII190.R38_S3_PosaResid13

/-!
# R38_S3_PosaResid14.lean — s3 wrap-up (session 13, corollaries)

`sixEndpoint` (R38_S3_PosaResid13) plugged into the R38_S3_PosaResid11 interfaces:
`SevenP3` now holds unconditionally.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **`SixEndpoint` for all graphs** (restatement of the ROUND 17 theorem). -/
theorem sixEndpoint_all (G : SimpleGraph V) [DecidableRel G.Adj] : SixEndpoint G :=
  sixEndpoint G

/-- **`SevenP3` unconditionally**: on a connected 7-set with `min degree ≥ 2` and at most two
vertices of degree `2`, every degree-`2` vertex starts a Hamilton path. -/
theorem sevenP3_all (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ C1 : Finset V, SevenP3 G C1 :=
  sevenP3_of_sixEndpoint G (sixEndpoint G)

end WOWII190
