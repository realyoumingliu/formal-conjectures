import WOWII190.R39_S3_H10

/-!
# `R40_S3_H11.lean` — `h10L` / `h11L` from the two `¬ IsOneTough` kernels

`R39_S3_H10.lean` closes only the `IsOneTough (G.induce C1)` branches
(`h10L_of_oneTough`, `h11L_of_oneTough`).  What remains of `H10L` (`n = 10`, `|C1| = 8`,
`|A| ∈ {2,3}`) and of `H11L` (`n = 11`, `|C1| = 9`, `|A| = 2`) is exactly the
`¬ IsOneTough (G.induce C1)` branch.  This file records those two branches as the kernels
`H10Kernel` / `H11Kernel` and derives `h10L : H10L G z` and `h11L : H11L G z` from them.

Machine evidence (`R38_S3_PosaResid18.lean` docstring, nauty-geng -c -d2 -D5):
* m = 8 (n = 10): 58 702 residual instances; 824 have `¬ RuleC` — all of them have a Hamilton
  path from `A`;  `¬ Ham`: 58 instances (`k ∈ {5,7}`) → all satisfy `RuleC`.
  ⇒ `¬Ham ∧ ¬RuleC_loc → False` (this is `H10Kernel`, zero `¬Ham ∧ ¬RuleC` instances).
* m = 9 (n = 11): 294 682 instances; 4 679 have `¬ RuleC`; only **2** of them are `¬ Ham`
  (the two `A`-choices of `HCQQThi`, `deg_H = (2,3,3,3,3,3,3,4,4)`, `k = 6`), and both satisfy
  `RuleB`;  `¬ Ham`: 72 instances → all satisfy `RuleB`.
  ⇒ `¬Ham ∧ ¬RuleB_loc ∧ ¬RuleC_loc → False` (this is `H11Kernel`).

0 `sorry`, 0 custom axioms, no `native_decide`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **`H10Kernel`**: the `¬ IsOneTough` branch of `H10L` (`n = 10`, `|C1| = 8`).  Equivalently
(refutation form): no residual `n = 10` instance with `¬ Ham` avoids `RuleC_loc`. -/
def H10Kernel (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) : Prop :=
  ∀ (u : V) (C1 : Finset V), ResidHyps G z u C1 → Fintype.card V = 10 →
    ¬ IsOneTough (G.induce (C1 : Set V)) →
    ¬ HasHamPathFromNuCellA G C1 u → RuleC_loc G u C1

/-- **`H11Kernel`**: the `¬ IsOneTough` branch of `H11L` (`n = 11`, `|C1| = 9`, `|A| = 2`). -/
def H11Kernel (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) : Prop :=
  ∀ (u : V) (C1 : Finset V), ResidHyps G z u C1 → Fintype.card V = 11 →
    ¬ IsOneTough (G.induce (C1 : Set V)) →
    ¬ HasHamPathFromNuCellA G C1 u → RuleB_loc G u C1 ∨ RuleC_loc G u C1

/-- **`h10L : H10L G z`** from `H10Kernel` (the `IsOneTough` branch is `h10L_of_oneTough`). -/
theorem h10L_of_kernel {G : SimpleGraph V} [DecidableRel G.Adj] {z : V}
    (hk : H10Kernel G z) : H10L G z := by
  intro u C1 hres hn10 hHP
  by_cases ht : IsOneTough (G.induce (C1 : Set V))
  · exact absurd (h10L_of_oneTough hres hn10 ht) hHP
  · exact hk u C1 hres hn10 ht hHP

/-- **`h11L : H11L G z`** from `H11Kernel` (the `IsOneTough` branch is `h11L_of_oneTough`). -/
theorem h11L_of_kernel {G : SimpleGraph V} [DecidableRel G.Adj] {z : V}
    (hk : H11Kernel G z) : H11L G z := by
  intro u C1 hres hn11 hHP
  by_cases ht : IsOneTough (G.induce (C1 : Set V))
  · exact absurd (h11L_of_oneTough hres hn11 ht) hHP
  · exact hk u C1 hres hn11 ht hHP

end WOWII190
