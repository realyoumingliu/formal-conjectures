import WOWII190.Defs

/-!
# `TheoremA_S3_N12_L9Data.lean` — `ℓ = 9` 132-configuration Hamiltonian witness table (0 sorry)

Self-contained kernel-verified (`decide`, NO `native_decide`) completeness and soundness
for the 132 proper balanced 3-colorings of `C_9` (data verbatim from
`_w/out/R36_190/l9_witnesses_lean.txt`).
-/

namespace WOWII190

open Finset

/-- 132 pairs `(col, cyc)` where `col` is a proper balanced 3-coloring of `C_9`
and `cyc` is a Hamiltonian cycle of length 12 in the corresponding cubic graph
(`0..8 = C_9`, `9..11 = R`, vertex `9 + k` adjacent to all `i < 9` with `col[i] = k`). -/
def l9Data : List (List Nat × List Nat) := [
  ([0, 1, 0, 1, 2, 0, 2, 1, 2], [0, 1, 2, 9, 5, 4, 3, 10, 7, 6, 11, 8]),
  ([0, 1, 0, 1, 2, 1, 2, 0, 2], [0, 1, 2, 9, 7, 6, 5, 10, 3, 4, 11, 8]),
  ([0, 1, 0, 2, 0, 1, 2, 1, 2], [0, 1, 2, 9, 4, 3, 11, 6, 5, 10, 7, 8]),
  ([0, 1, 0, 2, 0, 2, 1, 2, 1], [0, 1, 2, 3, 11, 7, 8, 10, 6, 5, 4, 9]),
  ([0, 1, 0, 2, 1, 0, 2, 1, 2], [0, 1, 2, 3, 4, 10, 7, 8, 11, 6, 5, 9]),
  ([0, 1, 0, 2, 1, 2, 0, 1, 2], [0, 1, 2, 3, 4, 10, 7, 8, 11, 5, 6, 9]),
  ([0, 1, 0, 2, 1, 2, 0, 2, 1], [0, 1, 2, 3, 4, 10, 8, 7, 11, 5, 6, 9]),
  ([0, 1, 0, 2, 1, 2, 1, 0, 2], [0, 1, 2, 3, 4, 10, 6, 5, 11, 8, 7, 9]),
  ([0, 1, 2, 0, 1, 0, 2, 1, 2], [0, 1, 2, 3, 4, 10, 7, 8, 11, 6, 5, 9]),
  ([0, 1, 2, 0, 1, 2, 0, 1, 2], [0, 1, 2, 3, 4, 10, 7, 8, 11, 5, 6, 9]),
  ([0, 1, 2, 0, 1, 2, 0, 2, 1], [0, 1, 2, 3, 4, 10, 8, 7, 11, 5, 6, 9]),
  ([0, 1, 2, 0, 1, 2, 1, 0, 2], [0, 1, 2, 3, 4, 10, 6, 5, 11, 8, 7, 9]),
  ([0, 1, 2, 0, 2, 0, 1, 2, 1], [0, 1, 2, 3, 4, 11, 7, 8, 10, 6, 5, 9]),
  ([0, 1, 2, 0, 2, 1, 0, 1, 2], [0, 1, 2, 3, 4, 11, 8, 7, 10, 5, 6, 9]),
  ([0, 1, 2, 0, 2, 1, 0, 2, 1], [0, 1, 2, 3, 4, 11, 7, 8, 10, 5, 6, 9]),
  ([0, 1, 2, 0, 2, 1, 2, 0, 1], [0, 1, 2, 3, 4, 11, 6, 5, 10, 8, 7, 9]),
  ([0, 1, 2, 1, 0, 1, 2, 0, 2], [0, 1, 2, 3, 10, 5, 4, 9, 7, 6, 11, 8]),
  ([0, 1, 2, 1, 0, 2, 0, 1, 2], [0, 1, 2, 3, 10, 7, 6, 9, 4, 5, 11, 8]),
  ([0, 1, 2, 1, 0, 2, 0, 2, 1], [0, 1, 2, 11, 5, 4, 3, 10, 8, 7, 6, 9]),
  ([0, 1, 2, 1, 0, 2, 1, 0, 2], [0, 1, 2, 3, 10, 6, 7, 8, 11, 5, 4, 9]),
  ([0, 1, 2, 1, 2, 0, 1, 0, 2], [0, 1, 2, 3, 10, 6, 5, 4, 11, 8, 7, 9]),
  ([0, 1, 2, 1, 2, 0, 2, 0, 1], [0, 1, 2, 3, 10, 8, 7, 6, 11, 4, 5, 9]),
  ([0, 2, 0, 1, 0, 1, 2, 1, 2], [0, 1, 2, 3, 10, 7, 8, 11, 6, 5, 4, 9]),
  ([0, 2, 0, 1, 0, 2, 1, 2, 1], [0, 1, 2, 9, 4, 3, 10, 6, 5, 11, 7, 8]),
  ([0, 2, 0, 1, 2, 0, 1, 2, 1], [0, 1, 2, 3, 4, 11, 7, 8, 10, 6, 5, 9]),
  ([0, 2, 0, 1, 2, 1, 0, 1, 2], [0, 1, 2, 3, 4, 11, 8, 7, 10, 5, 6, 9]),
  ([0, 2, 0, 1, 2, 1, 0, 2, 1], [0, 1, 2, 3, 4, 11, 7, 8, 10, 5, 6, 9]),
  ([0, 2, 0, 1, 2, 1, 2, 0, 1], [0, 1, 2, 3, 4, 11, 6, 5, 10, 8, 7, 9]),
  ([0, 2, 0, 2, 1, 0, 1, 2, 1], [0, 1, 2, 9, 5, 4, 3, 11, 7, 6, 10, 8]),
  ([0, 2, 0, 2, 1, 2, 1, 0, 1], [0, 1, 2, 9, 7, 6, 5, 11, 3, 4, 10, 8]),
  ([0, 2, 1, 0, 1, 0, 2, 1, 2], [0, 1, 2, 3, 4, 10, 7, 8, 11, 6, 5, 9]),
  ([0, 2, 1, 0, 1, 2, 0, 1, 2], [0, 1, 2, 3, 4, 10, 7, 8, 11, 5, 6, 9]),
  ([0, 2, 1, 0, 1, 2, 0, 2, 1], [0, 1, 2, 3, 4, 10, 8, 7, 11, 5, 6, 9]),
  ([0, 2, 1, 0, 1, 2, 1, 0, 2], [0, 1, 2, 3, 4, 10, 6, 5, 11, 8, 7, 9]),
  ([0, 2, 1, 0, 2, 0, 1, 2, 1], [0, 1, 2, 3, 4, 11, 7, 8, 10, 6, 5, 9]),
  ([0, 2, 1, 0, 2, 1, 0, 1, 2], [0, 1, 2, 3, 4, 11, 8, 7, 10, 5, 6, 9]),
  ([0, 2, 1, 0, 2, 1, 0, 2, 1], [0, 1, 2, 3, 4, 11, 7, 8, 10, 5, 6, 9]),
  ([0, 2, 1, 0, 2, 1, 2, 0, 1], [0, 1, 2, 3, 4, 11, 6, 5, 10, 8, 7, 9]),
  ([0, 2, 1, 2, 0, 1, 0, 1, 2], [0, 1, 2, 10, 5, 4, 3, 11, 8, 7, 6, 9]),
  ([0, 2, 1, 2, 0, 1, 0, 2, 1], [0, 1, 2, 3, 11, 7, 6, 9, 4, 5, 10, 8]),
  ([0, 2, 1, 2, 0, 1, 2, 0, 1], [0, 1, 2, 3, 11, 6, 7, 8, 10, 5, 4, 9]),
  ([0, 2, 1, 2, 0, 2, 1, 0, 1], [0, 1, 2, 3, 11, 5, 4, 9, 7, 6, 10, 8]),
  ([0, 2, 1, 2, 1, 0, 1, 0, 2], [0, 1, 2, 3, 11, 8, 7, 6, 10, 4, 5, 9]),
  ([0, 2, 1, 2, 1, 0, 2, 0, 1], [0, 1, 2, 3, 11, 6, 5, 4, 10, 8, 7, 9]),
  ([1, 0, 1, 0, 2, 0, 2, 1, 2], [0, 1, 2, 10, 7, 6, 5, 9, 3, 4, 11, 8]),
  ([1, 0, 1, 0, 2, 1, 2, 0, 2], [0, 1, 2, 10, 5, 4, 3, 9, 7, 6, 11, 8]),
  ([1, 0, 1, 2, 0, 1, 2, 0, 2], [0, 1, 2, 3, 4, 9, 7, 8, 11, 6, 5, 10]),
  ([1, 0, 1, 2, 0, 2, 0, 1, 2], [0, 1, 2, 3, 4, 9, 6, 5, 11, 8, 7, 10]),
  ([1, 0, 1, 2, 0, 2, 1, 0, 2], [0, 1, 2, 3, 4, 9, 7, 8, 11, 5, 6, 10]),
  ([1, 0, 1, 2, 0, 2, 1, 2, 0], [0, 1, 2, 3, 4, 9, 8, 7, 11, 5, 6, 10]),
  ([1, 0, 1, 2, 1, 0, 2, 0, 2], [0, 1, 2, 10, 4, 3, 11, 6, 5, 9, 7, 8]),
  ([1, 0, 1, 2, 1, 2, 0, 2, 0], [0, 1, 2, 3, 11, 7, 8, 9, 6, 5, 4, 10]),
  ([1, 0, 2, 0, 1, 0, 2, 1, 2], [0, 1, 2, 3, 9, 5, 4, 10, 7, 6, 11, 8]),
  ([1, 0, 2, 0, 1, 2, 0, 1, 2], [0, 1, 2, 3, 9, 6, 7, 8, 11, 5, 4, 10]),
  ([1, 0, 2, 0, 1, 2, 1, 0, 2], [0, 1, 2, 3, 9, 7, 6, 10, 4, 5, 11, 8]),
  ([1, 0, 2, 0, 1, 2, 1, 2, 0], [0, 1, 2, 11, 5, 4, 3, 9, 8, 7, 6, 10]),
  ([1, 0, 2, 0, 2, 1, 0, 1, 2], [0, 1, 2, 3, 9, 6, 5, 4, 11, 8, 7, 10]),
  ([1, 0, 2, 0, 2, 1, 2, 1, 0], [0, 1, 2, 3, 9, 8, 7, 6, 11, 4, 5, 10]),
  ([1, 0, 2, 1, 0, 1, 2, 0, 2], [0, 1, 2, 3, 4, 9, 7, 8, 11, 6, 5, 10]),
  ([1, 0, 2, 1, 0, 2, 0, 1, 2], [0, 1, 2, 3, 4, 9, 6, 5, 11, 8, 7, 10]),
  ([1, 0, 2, 1, 0, 2, 1, 0, 2], [0, 1, 2, 3, 4, 9, 7, 8, 11, 5, 6, 10]),
  ([1, 0, 2, 1, 0, 2, 1, 2, 0], [0, 1, 2, 3, 4, 9, 8, 7, 11, 5, 6, 10]),
  ([1, 0, 2, 1, 2, 0, 1, 0, 2], [0, 1, 2, 3, 4, 11, 8, 7, 9, 5, 6, 10]),
  ([1, 0, 2, 1, 2, 0, 1, 2, 0], [0, 1, 2, 3, 4, 11, 7, 8, 9, 5, 6, 10]),
  ([1, 0, 2, 1, 2, 0, 2, 1, 0], [0, 1, 2, 3, 4, 11, 6, 5, 9, 8, 7, 10]),
  ([1, 0, 2, 1, 2, 1, 0, 2, 0], [0, 1, 2, 3, 4, 11, 7, 8, 9, 6, 5, 10]),
  ([1, 2, 0, 1, 0, 1, 2, 0, 2], [0, 1, 2, 3, 4, 9, 7, 8, 11, 6, 5, 10]),
  ([1, 2, 0, 1, 0, 2, 0, 1, 2], [0, 1, 2, 3, 4, 9, 6, 5, 11, 8, 7, 10]),
  ([1, 2, 0, 1, 0, 2, 1, 0, 2], [0, 1, 2, 3, 4, 9, 7, 8, 11, 5, 6, 10]),
  ([1, 2, 0, 1, 0, 2, 1, 2, 0], [0, 1, 2, 3, 4, 9, 8, 7, 11, 5, 6, 10]),
  ([1, 2, 0, 1, 2, 0, 1, 0, 2], [0, 1, 2, 3, 4, 11, 8, 7, 9, 5, 6, 10]),
  ([1, 2, 0, 1, 2, 0, 1, 2, 0], [0, 1, 2, 3, 4, 11, 7, 8, 9, 5, 6, 10]),
  ([1, 2, 0, 1, 2, 0, 2, 1, 0], [0, 1, 2, 3, 4, 11, 6, 5, 9, 8, 7, 10]),
  ([1, 2, 0, 1, 2, 1, 0, 2, 0], [0, 1, 2, 3, 4, 11, 7, 8, 9, 6, 5, 10]),
  ([1, 2, 0, 2, 0, 1, 0, 1, 2], [0, 1, 2, 3, 11, 8, 7, 6, 9, 4, 5, 10]),
  ([1, 2, 0, 2, 0, 1, 2, 1, 0], [0, 1, 2, 3, 11, 6, 5, 4, 9, 8, 7, 10]),
  ([1, 2, 0, 2, 1, 0, 1, 0, 2], [0, 1, 2, 9, 5, 4, 3, 11, 8, 7, 6, 10]),
  ([1, 2, 0, 2, 1, 0, 1, 2, 0], [0, 1, 2, 3, 11, 7, 6, 10, 4, 5, 9, 8]),
  ([1, 2, 0, 2, 1, 0, 2, 1, 0], [0, 1, 2, 3, 11, 6, 7, 8, 9, 5, 4, 10]),
  ([1, 2, 0, 2, 1, 2, 0, 1, 0], [0, 1, 2, 3, 11, 5, 4, 10, 7, 6, 9, 8]),
  ([1, 2, 1, 0, 1, 0, 2, 0, 2], [0, 1, 2, 3, 9, 7, 8, 11, 6, 5, 4, 10]),
  ([1, 2, 1, 0, 1, 2, 0, 2, 0], [0, 1, 2, 10, 4, 3, 9, 6, 5, 11, 7, 8]),
  ([1, 2, 1, 0, 2, 0, 1, 0, 2], [0, 1, 2, 3, 4, 11, 8, 7, 9, 5, 6, 10]),
  ([1, 2, 1, 0, 2, 0, 1, 2, 0], [0, 1, 2, 3, 4, 11, 7, 8, 9, 5, 6, 10]),
  ([1, 2, 1, 0, 2, 0, 2, 1, 0], [0, 1, 2, 3, 4, 11, 6, 5, 9, 8, 7, 10]),
  ([1, 2, 1, 0, 2, 1, 0, 2, 0], [0, 1, 2, 3, 4, 11, 7, 8, 9, 6, 5, 10]),
  ([1, 2, 1, 2, 0, 1, 0, 2, 0], [0, 1, 2, 10, 5, 4, 3, 11, 7, 6, 9, 8]),
  ([1, 2, 1, 2, 0, 2, 0, 1, 0], [0, 1, 2, 10, 7, 6, 5, 11, 3, 4, 9, 8]),
  ([2, 0, 1, 0, 1, 2, 0, 2, 1], [0, 1, 2, 3, 9, 6, 5, 4, 10, 8, 7, 11]),
  ([2, 0, 1, 0, 1, 2, 1, 2, 0], [0, 1, 2, 3, 9, 8, 7, 6, 10, 4, 5, 11]),
  ([2, 0, 1, 0, 2, 0, 1, 2, 1], [0, 1, 2, 3, 9, 5, 4, 11, 7, 6, 10, 8]),
  ([2, 0, 1, 0, 2, 1, 0, 2, 1], [0, 1, 2, 3, 9, 6, 7, 8, 10, 5, 4, 11]),
  ([2, 0, 1, 0, 2, 1, 2, 0, 1], [0, 1, 2, 3, 9, 7, 6, 11, 4, 5, 10, 8]),
  ([2, 0, 1, 0, 2, 1, 2, 1, 0], [0, 1, 2, 10, 5, 4, 3, 9, 8, 7, 6, 11]),
  ([2, 0, 1, 2, 0, 1, 0, 2, 1], [0, 1, 2, 3, 4, 9, 6, 5, 10, 8, 7, 11]),
  ([2, 0, 1, 2, 0, 1, 2, 0, 1], [0, 1, 2, 3, 4, 9, 7, 8, 10, 5, 6, 11]),
  ([2, 0, 1, 2, 0, 1, 2, 1, 0], [0, 1, 2, 3, 4, 9, 8, 7, 10, 5, 6, 11]),
  ([2, 0, 1, 2, 0, 2, 1, 0, 1], [0, 1, 2, 3, 4, 9, 7, 8, 10, 6, 5, 11]),
  ([2, 0, 1, 2, 1, 0, 1, 2, 0], [0, 1, 2, 3, 4, 10, 6, 5, 9, 8, 7, 11]),
  ([2, 0, 1, 2, 1, 0, 2, 0, 1], [0, 1, 2, 3, 4, 10, 8, 7, 9, 5, 6, 11]),
  ([2, 0, 1, 2, 1, 0, 2, 1, 0], [0, 1, 2, 3, 4, 10, 7, 8, 9, 5, 6, 11]),
  ([2, 0, 1, 2, 1, 2, 0, 1, 0], [0, 1, 2, 3, 4, 10, 7, 8, 9, 6, 5, 11]),
  ([2, 0, 2, 0, 1, 0, 1, 2, 1], [0, 1, 2, 11, 7, 6, 5, 9, 3, 4, 10, 8]),
  ([2, 0, 2, 0, 1, 2, 1, 0, 1], [0, 1, 2, 11, 5, 4, 3, 9, 7, 6, 10, 8]),
  ([2, 0, 2, 1, 0, 1, 0, 2, 1], [0, 1, 2, 3, 4, 9, 6, 5, 10, 8, 7, 11]),
  ([2, 0, 2, 1, 0, 1, 2, 0, 1], [0, 1, 2, 3, 4, 9, 7, 8, 10, 5, 6, 11]),
  ([2, 0, 2, 1, 0, 1, 2, 1, 0], [0, 1, 2, 3, 4, 9, 8, 7, 10, 5, 6, 11]),
  ([2, 0, 2, 1, 0, 2, 1, 0, 1], [0, 1, 2, 3, 4, 9, 7, 8, 10, 6, 5, 11]),
  ([2, 0, 2, 1, 2, 0, 1, 0, 1], [0, 1, 2, 11, 4, 3, 10, 6, 5, 9, 7, 8]),
  ([2, 0, 2, 1, 2, 1, 0, 1, 0], [0, 1, 2, 3, 10, 7, 8, 9, 6, 5, 4, 11]),
  ([2, 1, 0, 1, 0, 2, 0, 2, 1], [0, 1, 2, 3, 10, 8, 7, 6, 9, 4, 5, 11]),
  ([2, 1, 0, 1, 0, 2, 1, 2, 0], [0, 1, 2, 3, 10, 6, 5, 4, 9, 8, 7, 11]),
  ([2, 1, 0, 1, 2, 0, 1, 2, 0], [0, 1, 2, 3, 10, 6, 7, 8, 9, 5, 4, 11]),
  ([2, 1, 0, 1, 2, 0, 2, 0, 1], [0, 1, 2, 9, 5, 4, 3, 10, 8, 7, 6, 11]),
  ([2, 1, 0, 1, 2, 0, 2, 1, 0], [0, 1, 2, 3, 10, 7, 6, 11, 4, 5, 9, 8]),
  ([2, 1, 0, 1, 2, 1, 0, 2, 0], [0, 1, 2, 3, 10, 5, 4, 11, 7, 6, 9, 8]),
  ([2, 1, 0, 2, 0, 1, 0, 2, 1], [0, 1, 2, 3, 4, 9, 6, 5, 10, 8, 7, 11]),
  ([2, 1, 0, 2, 0, 1, 2, 0, 1], [0, 1, 2, 3, 4, 9, 7, 8, 10, 5, 6, 11]),
  ([2, 1, 0, 2, 0, 1, 2, 1, 0], [0, 1, 2, 3, 4, 9, 8, 7, 10, 5, 6, 11]),
  ([2, 1, 0, 2, 0, 2, 1, 0, 1], [0, 1, 2, 3, 4, 9, 7, 8, 10, 6, 5, 11]),
  ([2, 1, 0, 2, 1, 0, 1, 2, 0], [0, 1, 2, 3, 4, 10, 6, 5, 9, 8, 7, 11]),
  ([2, 1, 0, 2, 1, 0, 2, 0, 1], [0, 1, 2, 3, 4, 10, 8, 7, 9, 5, 6, 11]),
  ([2, 1, 0, 2, 1, 0, 2, 1, 0], [0, 1, 2, 3, 4, 10, 7, 8, 9, 5, 6, 11]),
  ([2, 1, 0, 2, 1, 2, 0, 1, 0], [0, 1, 2, 3, 4, 10, 7, 8, 9, 6, 5, 11]),
  ([2, 1, 2, 0, 1, 0, 1, 2, 0], [0, 1, 2, 3, 4, 10, 6, 5, 9, 8, 7, 11]),
  ([2, 1, 2, 0, 1, 0, 2, 0, 1], [0, 1, 2, 3, 4, 10, 8, 7, 9, 5, 6, 11]),
  ([2, 1, 2, 0, 1, 0, 2, 1, 0], [0, 1, 2, 3, 4, 10, 7, 8, 9, 5, 6, 11]),
  ([2, 1, 2, 0, 1, 2, 0, 1, 0], [0, 1, 2, 3, 4, 10, 7, 8, 9, 6, 5, 11]),
  ([2, 1, 2, 0, 2, 0, 1, 0, 1], [0, 1, 2, 3, 9, 7, 8, 10, 6, 5, 4, 11]),
  ([2, 1, 2, 0, 2, 1, 0, 1, 0], [0, 1, 2, 11, 4, 3, 9, 6, 5, 10, 7, 8]),
  ([2, 1, 2, 1, 0, 1, 0, 2, 0], [0, 1, 2, 11, 7, 6, 5, 10, 3, 4, 9, 8]),
  ([2, 1, 2, 1, 0, 2, 0, 1, 0], [0, 1, 2, 11, 5, 4, 3, 10, 7, 6, 9, 8])
]

/-- Edge relation of the `ℓ = 9` graph defined by coloring `col` (`0..8 = C_9`, `9..11 = R`). -/
def l9Edge (col : List Nat) (u v : Nat) : Bool :=
  if u < 9 && v < 9 then
    ((u + 1) % 9 == v) || ((v + 1) % 9 == u)
  else if u < 9 && 9 ≤ v && v < 12 then
    col.getD u 99 == v - 9
  else if v < 9 && 9 ≤ u && u < 12 then
    col.getD v 99 == u - 9
  else
    false

/-- Check that `p = (col, cyc)` encodes a valid 12-vertex Hamiltonian cycle in `l9Edge col`. -/
def checkL9Entry (p : List Nat × List Nat) : Bool :=
  let col := p.1
  let cyc := p.2
  (col.length == 9) &&
  (cyc.length == 12) &&
  (List.range 12).all (fun t =>
    let u := cyc.getD t 99
    let v := cyc.getD ((t + 1) % 12) 99
    (u < 12) && l9Edge col u v &&
    (List.range 12).all (fun s => (t == s) || (u != cyc.getD s 99)))

/-- Pruned lexicographic generator of proper balanced 3-colorings of `C_9`. -/
def genL9Aux : Nat → Nat → Nat → Nat → Nat → Nat → List (List Nat)
  | 0, 0, 0, 0, prev, first => if prev ≠ first then [[]] else []
  | 0, _, _, _, _, _ => []
  | rem + 1, c0, c1, c2, prev, first =>
    let b0 := if 0 < c0 ∧ 0 ≠ prev then (genL9Aux rem (c0 - 1) c1 c2 0 first).map (0 :: ·) else []
    let b1 := if 0 < c1 ∧ 1 ≠ prev then (genL9Aux rem c0 (c1 - 1) c2 1 first).map (1 :: ·) else []
    let b2 := if 0 < c2 ∧ 2 ≠ prev then (genL9Aux rem c0 c1 (c2 - 1) 2 first).map (2 :: ·) else []
    b0 ++ b1 ++ b2

def genL9 : List (List Nat) :=
  (genL9Aux 8 2 3 3 0 0).map (0 :: ·) ++
  (genL9Aux 8 3 2 3 1 1).map (1 :: ·) ++
  (genL9Aux 8 3 3 2 2 2).map (2 :: ·)

/-- Completeness check: `l9Data` keys match the pruned generator `genL9` verbatim (pure `decide`). -/
theorem l9Data_keys_eq_genL9 : l9Data.map Prod.fst = genL9 := by
  decide

/-- Soundness check: all 132 witness cycles in `l9Data` are valid Hamiltonian cycles (pure `decide`). -/
theorem l9Data_all_valid : l9Data.all checkL9Entry = true := by
  decide

private lemma mem_genL9Aux : ∀ (l : List Nat) (c0 c1 c2 prev first : Nat),
    (∀ x ∈ l, x = 0 ∨ x = 1 ∨ x = 2) →
    l.count 0 = c0 → l.count 1 = c1 → l.count 2 = c2 →
    (∀ h t, l = h :: t → h ≠ prev) →
    (∀ i, (hi : i + 1 < l.length) → l[i]'(by omega) ≠ l[i + 1]'hi) →
    (match l.getLast? with | none => prev ≠ first | some last => last ≠ first) →
    l ∈ genL9Aux l.length c0 c1 c2 prev first
  | [], c0, c1, c2, prev, first, _, hc0, hc1, hc2, _, _, hlast => by
      simp only [List.count_nil] at hc0 hc1 hc2
      subst hc0; subst hc1; subst hc2
      simp only [List.getLast?_nil] at hlast
      simp [genL9Aux, hlast]
  | h :: t, c0, c1, c2, prev, first, hvals, hc0, hc1, hc2, hhead, hchain, hlast => by
      have hh_ne_prev : h ≠ prev := hhead h t rfl
      have hvals_t : ∀ x ∈ t, x = 0 ∨ x = 1 ∨ x = 2 := fun x hx => hvals x (List.mem_cons_of_mem h hx)
      have hhead_t : ∀ h' t', t = h' :: t' → h' ≠ h := by
        intro h' t' ht
        subst ht
        exact (hchain 0 (by simp)).symm
      have hchain_t : ∀ i, (hi : i + 1 < t.length) → t[i]'(by omega) ≠ t[i + 1]'hi := by
        intro i hi
        exact hchain (i + 1) (by simpa using hi)
      have hlast_t : match t.getLast? with | none => h ≠ first | some last => last ≠ first := by
        cases ht : t with
        | nil => subst ht; simpa using hlast
        | cons a as =>
          subst ht
          have hne : (a :: as) ≠ [] := List.cons_ne_nil a as
          rw [List.getLast?_eq_some_getLast hne]
          have hne' : (h :: a :: as) ≠ [] := List.cons_ne_nil h _
          rw [List.getLast?_eq_some_getLast hne'] at hlast
          simpa using hlast
      have hmem_h : h = 0 ∨ h = 1 ∨ h = 2 := hvals h (List.mem_cons_self ..)
      simp only [List.length_cons, genL9Aux, List.mem_append]
      rcases hmem_h with rfl | rfl | rfl
      · left; left
        have hc0' : 0 < c0 := by simp [List.count_cons] at hc0; omega
        have ht0 : t.count 0 = c0 - 1 := by simp [List.count_cons] at hc0; omega
        have ht1 : t.count 1 = c1 := by simpa [List.count_cons] using hc1
        have ht2 : t.count 2 = c2 := by simpa [List.count_cons] using hc2
        rw [if_pos ⟨hc0', hh_ne_prev⟩]
        exact List.mem_map.mpr ⟨t, mem_genL9Aux t (c0 - 1) c1 c2 0 first hvals_t ht0 ht1 ht2 hhead_t hchain_t hlast_t, rfl⟩
      · left; right
        have hc1' : 0 < c1 := by simp [List.count_cons] at hc1; omega
        have ht0 : t.count 0 = c0 := by simpa [List.count_cons] using hc0
        have ht1 : t.count 1 = c1 - 1 := by simp [List.count_cons] at hc1; omega
        have ht2 : t.count 2 = c2 := by simpa [List.count_cons] using hc2
        rw [if_pos ⟨hc1', hh_ne_prev⟩]
        exact List.mem_map.mpr ⟨t, mem_genL9Aux t c0 (c1 - 1) c2 1 first hvals_t ht0 ht1 ht2 hhead_t hchain_t hlast_t, rfl⟩
      · right
        have hc2' : 0 < c2 := by simp [List.count_cons] at hc2; omega
        have ht0 : t.count 0 = c0 := by simpa [List.count_cons] using hc0
        have ht1 : t.count 1 = c1 := by simpa [List.count_cons] using hc1
        have ht2 : t.count 2 = c2 - 1 := by simp [List.count_cons] at hc2; omega
        rw [if_pos ⟨hc2', hh_ne_prev⟩]
        exact List.mem_map.mpr ⟨t, mem_genL9Aux t c0 c1 (c2 - 1) 2 first hvals_t ht0 ht1 ht2 hhead_t hchain_t hlast_t, rfl⟩

private lemma list_count_ofFn_fin9 (col : Fin 9 → Fin 3) (k : Fin 3) :
    (List.ofFn (fun i : Fin 9 => (col i).1)).count k.1 =
      (Finset.univ.filter (fun i : Fin 9 => col i = k)).card := by
  have hL : List.ofFn (fun i : Fin 9 => (col i).1) =
      (List.finRange 9).map (fun i : Fin 9 => (col i).1) := by
    rw [List.ofFn_eq_map]
  rw [hL, List.count, List.countP_map]
  have h1 : (fun i : Fin 9 => ((col i).1 == k.1)) = (fun i : Fin 9 => decide (col i = k)) := by
    funext a
    by_cases h : col a = k
    · simp [h]
    · have hne : (col a).1 ≠ k.1 := fun heq => h (Fin.ext heq)
      simp [h, hne]
  have hfn : ((· == k.1) ∘ fun i : Fin 9 => (col i).1) = (fun i : Fin 9 => decide (col i = k)) := h1
  rw [hfn, List.countP_eq_length_filter]
  have hcard : (Finset.univ.filter (fun i : Fin 9 => col i = k)).card =
      ((List.finRange 9).filter (fun i : Fin 9 => decide (col i = k))).length := by
    have hnd : ((List.finRange 9).filter (fun i : Fin 9 => decide (col i = k))).Nodup :=
      (List.nodup_finRange 9).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext i
    simp [List.mem_filter, List.mem_finRange]
  exact hcard.symm

/-- Every proper balanced 3-coloring `col : Fin 9 → Fin 3` has a verified Hamiltonian cycle in `l9Data`. -/
theorem exists_l9_witness (col : Fin 9 → Fin 3)
    (hprop : ∀ i : Fin 9, col i ≠ col ⟨(i.1 + 1) % 9, Nat.mod_lt _ (by norm_num)⟩)
    (hbal : ∀ k : Fin 3, (Finset.univ.filter (fun i : Fin 9 => col i = k)).card = 3) :
    ∃ cyc : List Nat, checkL9Entry (List.ofFn (fun i : Fin 9 => (col i).1), cyc) = true := by
  let L : List Nat := List.ofFn (fun i : Fin 9 => (col i).1)
  have hLlen : L.length = 9 := List.length_ofFn
  have hLget : ∀ i : Fin 9, L[i.1]'(by omega) = (col i).1 := fun i => List.getElem_ofFn i.2
  have hLvals : ∀ x ∈ L, x = 0 ∨ x = 1 ∨ x = 2 := by
    intro x hx
    rw [List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    have hi := (col i).2
    omega
  have hc0 : L.count 0 = 3 := (list_count_ofFn_fin9 col ⟨0, by norm_num⟩).trans (hbal ⟨0, by norm_num⟩)
  have hc1 : L.count 1 = 3 := (list_count_ofFn_fin9 col ⟨1, by norm_num⟩).trans (hbal ⟨1, by norm_num⟩)
  have hc2 : L.count 2 = 3 := (list_count_ofFn_fin9 col ⟨2, by norm_num⟩).trans (hbal ⟨2, by norm_num⟩)
  -- Split off head `h = (col 0).1` and tail `t` of length 8
  have hLcons : ∃ t : List Nat, L = (col ⟨0, by norm_num⟩).1 :: t := by
    cases hEq : L with
    | nil => simp [hEq] at hLlen
    | cons a t =>
      have ha : a = (col ⟨0, by norm_num⟩).1 := by
        have h0 := hLget ⟨0, by norm_num⟩
        simp only [hEq, List.getElem_cons_zero] at h0
        exact h0
      exact ⟨t, by rw [ha]⟩
  obtain ⟨t, htEq⟩ := hLcons
  have htlen : t.length = 8 := by rw [htEq, List.length_cons] at hLlen; omega
  have htvals : ∀ x ∈ t, x = 0 ∨ x = 1 ∨ x = 2 := fun x hx =>
    hLvals x (htEq ▸ List.mem_cons_of_mem _ hx)
  have hthead : ∀ h' t', t = h' :: t' → h' ≠ (col ⟨0, by norm_num⟩).1 := by
    intro h' t' ht'
    have h1 := hLget ⟨1, by norm_num⟩
    simp only [htEq, ht', List.getElem_cons_succ, List.getElem_cons_zero] at h1
    intro heq
    have hneq := hprop ⟨0, by norm_num⟩
    apply hneq
    apply Fin.ext
    exact heq.symm.trans h1
  have htchain : ∀ i, (hi : i + 1 < t.length) → t[i]'(by omega) ≠ t[i + 1]'hi := by
    intro i hi
    have ha := hLget ⟨i + 1, by omega⟩
    have hb := hLget ⟨i + 2, by omega⟩
    simp only [htEq, List.getElem_cons_succ] at ha hb
    rw [ha, hb]
    intro heq
    have hneq := hprop ⟨i + 1, by omega⟩
    have hidx : (⟨(i + 1 + 1) % 9, Nat.mod_lt _ (by norm_num)⟩ : Fin 9) = ⟨i + 2, by omega⟩ :=
      Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)])
    rw [hidx] at hneq
    exact hneq (Fin.ext heq)
  have htlast : match t.getLast? with
      | none => (col ⟨0, by norm_num⟩).1 ≠ (col ⟨0, by norm_num⟩).1
      | some last => last ≠ (col ⟨0, by norm_num⟩).1 := by
    have htne : t ≠ [] := by intro h; rw [h] at htlen; simp at htlen
    rw [List.getLast?_eq_some_getLast htne]
    dsimp only
    rw [List.getLast_eq_getElem]
    have h8 := hLget ⟨8, by norm_num⟩
    simp only [htEq, List.getElem_cons_succ] at h8
    have hidx : t[t.length - 1]'(by omega) = t[7]'(by omega) := by congr 1; omega
    rw [hidx, h8]
    intro heq
    have hneq := hprop ⟨8, by norm_num⟩
    exact hneq (Fin.ext heq)
  have hLmem_gen : L ∈ genL9 := by
    have h0_cases : (col ⟨0, by norm_num⟩).1 = 0 ∨ (col ⟨0, by norm_num⟩).1 = 1 ∨ (col ⟨0, by norm_num⟩).1 = 2 := by
      have := (col ⟨0, by norm_num⟩).2; omega
    rw [htEq]
    simp only [genL9, List.mem_append]
    rcases h0_cases with h0 | h0 | h0
    · left; left
      rw [h0]
      have ht0 : t.count 0 = 2 := by rw [htEq, h0, List.count_cons] at hc0; simp at hc0; omega
      have ht1 : t.count 1 = 3 := by rw [htEq, h0, List.count_cons] at hc1; simpa using hc1
      have ht2 : t.count 2 = 3 := by rw [htEq, h0, List.count_cons] at hc2; simpa using hc2
      have hhead0 : ∀ h' t', t = h' :: t' → h' ≠ 0 := fun h' t' ht' => h0 ▸ hthead h' t' ht'
      have hlast0 : match t.getLast? with | none => 0 ≠ 0 | some last => last ≠ 0 := h0 ▸ htlast
      have hmem := mem_genL9Aux t 2 3 3 0 0 htvals ht0 ht1 ht2 hhead0 htchain hlast0
      rw [htlen] at hmem
      exact List.mem_map.mpr ⟨t, hmem, rfl⟩
    · left; right
      rw [h0]
      have ht0 : t.count 0 = 3 := by rw [htEq, h0, List.count_cons] at hc0; simpa using hc0
      have ht1 : t.count 1 = 2 := by rw [htEq, h0, List.count_cons] at hc1; simp at hc1; omega
      have ht2 : t.count 2 = 3 := by rw [htEq, h0, List.count_cons] at hc2; simpa using hc2
      have hhead1 : ∀ h' t', t = h' :: t' → h' ≠ 1 := fun h' t' ht' => h0 ▸ hthead h' t' ht'
      have hlast1 : match t.getLast? with | none => 1 ≠ 1 | some last => last ≠ 1 := h0 ▸ htlast
      have hmem := mem_genL9Aux t 3 2 3 1 1 htvals ht0 ht1 ht2 hhead1 htchain hlast1
      rw [htlen] at hmem
      exact List.mem_map.mpr ⟨t, hmem, rfl⟩
    · right
      rw [h0]
      have ht0 : t.count 0 = 3 := by rw [htEq, h0, List.count_cons] at hc0; simpa using hc0
      have ht1 : t.count 1 = 3 := by rw [htEq, h0, List.count_cons] at hc1; simpa using hc1
      have ht2 : t.count 2 = 2 := by rw [htEq, h0, List.count_cons] at hc2; simp at hc2; omega
      have hhead2 : ∀ h' t', t = h' :: t' → h' ≠ 2 := fun h' t' ht' => h0 ▸ hthead h' t' ht'
      have hlast2 : match t.getLast? with | none => 2 ≠ 2 | some last => last ≠ 2 := h0 ▸ htlast
      have hmem := mem_genL9Aux t 3 3 2 2 2 htvals ht0 ht1 ht2 hhead2 htchain hlast2
      rw [htlen] at hmem
      exact List.mem_map.mpr ⟨t, hmem, rfl⟩
  rw [← l9Data_keys_eq_genL9, List.mem_map] at hLmem_gen
  obtain ⟨⟨k, cyc⟩, hmem, hk⟩ := hLmem_gen
  dsimp only at hk
  refine ⟨cyc, ?_⟩
  change checkL9Entry (L, cyc) = true
  rw [← hk]
  exact (List.all_eq_true.mp l9Data_all_valid) (k, cyc) hmem

end WOWII190
