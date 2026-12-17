import WOWII190.Theorem_S3_N9to13_Cut
import WOWII190.R38_S3_ResidB
import WOWII190.R38_S3_TwinTriPlug
import WOWII190.R38_S3_CellA

/-!
# `Theorem_S3_N9to13_Final.lean` — three-slot assembly of `delZ_s3_9to13_cut_full`

Wires the three real plug-ins into the cut's outer theorem:

* `hResidB`  ← `R38_S3_ResidB.delZ_s3_residB` (GREEN, sha 26e724ee) — **wired**.
* `hTwin_tri` ← `R38_S3_TwinTriPlug.twin_tri_ls6_n12` (FULLY GREEN, incl. hA2 kernel) via
  `twin_tri_slot` below — **wired** (the cut's `hTwin_tri` slot carries
  `deg a = 3 → deg b = 3 → c ≠ u`, derived at the cut's twin call site).
* `hPosa`     ← **socket** (weakened per ff449133): the cut's `hPosa` slot is
  `∀ u C1, C1 = (univ.erase u).erase z → G.Adj u z → IsConnectedSet G C1 →
  G.degree z = 1 → Fintype.card V ≤ 11 → ¬ HasHamPathFromNu G C1 u → 6 ≤ Ls G`.
  Passed **directly**.

## Remaining socket (1)
`hPosa` (ff449133): the weakened residual shape above.
-/
namespace WOWII190

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `hTwin_tri` wiring: `twin_tri_ls6_n12` instantiated (no remaining kernel hypothesis). -/
theorem twin_tri_slot (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v) :
    ∀ (u a b c : V), G.Adj a b → G.Adj a c → G.Adj b c →
      G.neighborFinset u = {z, a, b} → G.degree z = 1 →
      G.degree a = 3 → G.degree b = 3 → c ≠ u →
      Fintype.card V = 12 → ¬ IsTraceable G → (6 : ℝ) ≤ Ls G := by
  intro u a b c hab hac hbc hNu hdz1 hda3 hdb3 hc_ne_u hn12 htr
  exact twin_tri_ls6_n12 G hConn z hrest u a b c hab hac hbc hNu hdz1 hda3 hdb3
    hc_ne_u hn12 htr

/-- **The final unconditional cut** (up to the single socket `hPosa`). -/
theorem delZ_s3_9to13 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hdz : G.degree z < 3) (hn9 : 9 ≤ Fintype.card V) (hn13 : Fintype.card V ≤ 13)
    (hnot2 : ¬ IsTwoConnected G)
    (hPosa : ∀ (u : V) (C1 : Finset V), C1 = (Finset.univ.erase u).erase z →
      G.Adj u z → IsConnectedSet G C1 → G.degree z = 1 → Fintype.card V ≤ 11 →
      ¬ HasHamPathFromNuCellA G C1 u → (6 : ℝ) ≤ Ls G) :
    IsTraceable G ∨ (6 : ℝ) ≤ Ls G := by
  classical
  exact delZ_s3_9to13_cut_full G hConn z hrest hdz hn9 hn13 hnot2
    hPosa
    (twin_tri_slot G hConn z hrest)
    (delZ_s3_residB G hConn z hrest hdz hn13)

end WOWII190
