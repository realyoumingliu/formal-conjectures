import WOWII190.R40_S3_H10Kernel
import WOWII190.R40_S3_H11Kernel

/-!
# `R40_S3_CutClose.lean` — 100% Unconditional `s = 3` Cut Closure (`9 ≤ n ≤ 13`, `¬ IsTwoConnected G`)

Discharges `delZ_s3_9to13_of_H10L_H11L` (`R39_S3_H10`) unconditionally using:
- `h10Kernel_proved : H10Kernel G z` (`R40_S3_H10Kernel`)
- `h11Kernel_proved : H11Kernel G z` (`R40_S3_H11Kernel`)
together with `h10L_of_kernel` and `h11L_of_kernel` (`R40_S3_H11`).

0 `sorry`, 0 custom axioms (`[propext, Classical.choice, Quot.sound]`), no `native_decide`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Parameterized cut closure**: `delZ_s3_9to13_of_H10L_H11L` given `H10Kernel` and `H11Kernel`. -/
theorem delZ_s3_9to13_cut_of_kernels [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hdz : G.degree z < 3) (hn9 : 9 ≤ Fintype.card V) (hn13 : Fintype.card V ≤ 13)
    (hnot2 : ¬ IsTwoConnected G)
    (h10k : H10Kernel G z) (h11k : H11Kernel G z) :
    IsTraceable G ∨ (6 : ℝ) ≤ Ls G :=
  delZ_s3_9to13_of_H10L_H11L G hConn z hrest hdz hn9 hn13 hnot2
    (h10L_of_kernel h10k) (h11L_of_kernel h11k)

/-- **100% Unconditional `s = 3` cut closure (`9 ≤ n ≤ 13`, `¬ IsTwoConnected G`)**:
`IsTraceable G ∨ (6 : ℝ) ≤ Ls G`, with `0 sorry` and `0` custom axioms. -/
theorem delZ_s3_9to13_cut_uncond [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hdz : G.degree z < 3) (hn9 : 9 ≤ Fintype.card V) (hn13 : Fintype.card V ≤ 13)
    (hnot2 : ¬ IsTwoConnected G) :
    IsTraceable G ∨ (6 : ℝ) ≤ Ls G :=
  delZ_s3_9to13_cut_of_kernels G hConn z hrest hdz hn9 hn13 hnot2
    h10Kernel_proved h11Kernel_proved

/-- Parameterized corollary in refutation form (`Ls G < 6 → IsTraceable G`). -/
theorem isTraceable_of_cut_kernels [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hdz : G.degree z < 3) (hn9 : 9 ≤ Fintype.card V) (hn13 : Fintype.card V ≤ 13)
    (hnot2 : ¬ IsTwoConnected G)
    (h10k : H10Kernel G z) (h11k : H11Kernel G z) (hLs : Ls G < 6) :
    IsTraceable G := by
  rcases delZ_s3_9to13_cut_of_kernels G hConn z hrest hdz hn9 hn13 hnot2 h10k h11k with h | h
  · exact h
  · linarith

/-- **100% Unconditional refutation-form `s = 3` cut closure**: if `9 ≤ n ≤ 13`, `¬ IsTwoConnected G`,
unique low vertex `z`, and `Ls G < 6`, then `IsTraceable G`. -/
theorem isTraceable_s3_9to13_cut_uncond [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hdz : G.degree z < 3) (hn9 : 9 ≤ Fintype.card V) (hn13 : Fintype.card V ≤ 13)
    (hnot2 : ¬ IsTwoConnected G) (hLs : Ls G < 6) :
    IsTraceable G := by
  rcases delZ_s3_9to13_cut_uncond G hConn z hrest hdz hn9 hn13 hnot2 with h | h
  · exact h
  · linarith

end WOWII190
