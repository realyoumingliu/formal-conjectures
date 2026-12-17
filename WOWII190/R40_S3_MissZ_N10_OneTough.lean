import WOWII190.R38_S3_TwoConn
import WOWII190.R40_S3_MissZ
import WOWII190.TheoremA_S3_N12_Part2

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **n = 10 miss-Z socket: the `a ≁ b` + `G - z` 1-tough half** (0 sorry): R38's
`delZ_s3_10_twoConn_of_oneTough_delZ_not_ab` directly gives `IsTraceable G`, contradicting
`¬ IsTraceable G`, hence a `MissZCds` certificate exists. -/
theorem missZ_cds_n10_of_oneTough_not_ab {G : SimpleGraph V} [DecidableRel G.Adj]
    {z a b : V} (hcard : Fintype.card V = 10)
    (h2 : IsTwoConnected G)
    (hza : G.Adj z a) (hzb : G.Adj z b)
    (hNab : G.neighborFinset z = {a, b}) (hab : a ≠ b) (hnab : ¬ G.Adj a b)
    (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (htough : IsOneTough (G.induce {v : V | v ≠ z}))
    (hntr : ¬ IsTraceable G) :
    ∃ D : Finset V, MissZCds G z D := by
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have htr : IsTraceable G :=
    delZ_s3_10_twoConn_of_oneTough_delZ_not_ab G h2 z a b hab hza hzb hNab hnab hrest hcard htough
  exact (hntr htr).elim

end WOWII190
