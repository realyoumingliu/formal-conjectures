import WOWII190.R39_S7to9_Close
import WOWII190.R40_S7to9_DeltaS_Bridge
import WOWII190.R40_S7to9_DeadLeaf2Tier
import WOWII190.R40_S5_OneTough_16_17
import WOWII190.R40_S6_OneTough_18to20

/-!
# `R40_S7to9_Close.lean` — 100% Unconditional WOWII #190 for `s = 7, 8, 9` & Combined `5 ≤ s ≤ 9` (0 sorry)

Eliminates `Residual190_s7`, `Residual190_s8`, `Residual190_s9` completely:
- `s = 7`: `n = 21` (`1`-tough) via `delZ_s7_n21_oneTough_uncond` (`R40_S7to9_DeltaS_Bridge`);
           `n = 22` via `deadLeaf2_ls_ge_14_delZ_22` (`R40_S7to9_DeadLeaf2Tier`).
- `s = 8`: `n = 24, 25` via `deadLeaf2_ls_ge_16_delZ_24` (`R40_S7to9_DeadLeaf2Tier`).
- `s = 9`: `n = 27` via `deadLeaf2_ls_ge_18_delZ_27` (`R40_S7to9_DeadLeaf2Tier`).
- Combined `conjecture190_s5to9_uncond`: 100% unconditional WOWII #190 for ALL `5 ≤ s ≤ 9`!

0 sorry, 0 custom axioms, no `native_decide`.
-/

namespace WOWII190

open SimpleGraph Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Unconditional WOWII #190 for `secondSmallestDegree G = 7`** (0 sorry, ZERO residual!!). -/
theorem conjecture190_s7_uncond [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hs7 : secondSmallestDegree G = 7)
    (hG : (Ls G + 1) / 2 ≤ (secondSmallestDegree G : ℝ)) :
    IsTraceable G := by
  by_contra hnotT
  have hLs7 : Ls G < 14 := by
    have hG7 : (Ls G + 1) / 2 ≤ (7 : ℝ) := by simpa [hs7] using hG
    linarith
  exact hnotT (conjecture190_s7_except_1tough_21_22 G hConn hs7 hG (fun h => by
    rcases h with ⟨z, hdz, hrest, htough, hn21 | ⟨hn22, _⟩⟩
    · exact hnotT (delZ_s7_n21_oneTough_uncond G hConn z hrest hdz hn21 htough hLs7)
    · have h14 : (14 : ℝ) ≤ Ls G := deadLeaf2_ls_ge_14_delZ_22 G hConn z hrest (by omega)
      linarith))

/-- **Unconditional WOWII #190 for `secondSmallestDegree G = 8`** (0 sorry, ZERO residual!!). -/
theorem conjecture190_s8_uncond [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hs8 : secondSmallestDegree G = 8)
    (hG : (Ls G + 1) / 2 ≤ (secondSmallestDegree G : ℝ)) :
    IsTraceable G := by
  have hLs8 : Ls G < 16 := by
    have hG8 : (Ls G + 1) / 2 ≤ (8 : ℝ) := by simpa [hs8] using hG
    linarith
  exact conjecture190_s8_except_1tough_24_25 G hConn hs8 hG (fun h => by
    rcases h with ⟨z, _, hrest, _, hn24 | ⟨hn25, _⟩⟩
    · have h16 : (16 : ℝ) ≤ Ls G := deadLeaf2_ls_ge_16_delZ_24 G hConn z hrest (by omega)
      linarith
    · have h16 : (16 : ℝ) ≤ Ls G := deadLeaf2_ls_ge_16_delZ_24 G hConn z hrest (by omega)
      linarith)

/-- **Unconditional WOWII #190 for `secondSmallestDegree G = 9`** (0 sorry, ZERO residual!!). -/
theorem conjecture190_s9_uncond [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hs9 : secondSmallestDegree G = 9)
    (hG : (Ls G + 1) / 2 ≤ (secondSmallestDegree G : ℝ)) :
    IsTraceable G := by
  have hLs9 : Ls G < 18 := by
    have hG9 : (Ls G + 1) / 2 ≤ (9 : ℝ) := by simpa [hs9] using hG
    linarith
  exact conjecture190_s9_except_1tough_27 G hConn hs9 hG (fun h => by
    rcases h with ⟨z, _, hrest, _, hn27⟩
    have h18 : (18 : ℝ) ≤ Ls G := deadLeaf2_ls_ge_18_delZ_27 G hConn z hrest (by omega)
    linarith)

/-- **Unconditional WOWII #190 for ALL `5 ≤ secondSmallestDegree G ≤ 9`** (0 sorry, ZERO residual!!). -/
theorem conjecture190_s5to9_uncond [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected)
    (hlo : 5 ≤ secondSmallestDegree G) (hhi : secondSmallestDegree G ≤ 9)
    (hG : (Ls G + 1) / 2 ≤ (secondSmallestDegree G : ℝ)) :
    IsTraceable G := by
  have hcases : secondSmallestDegree G = 5 ∨ secondSmallestDegree G = 6 ∨
      secondSmallestDegree G = 7 ∨ secondSmallestDegree G = 8 ∨ secondSmallestDegree G = 9 := by omega
  rcases hcases with h5 | h6 | h7 | h8 | h9
  · exact conjecture190_s5_uncond G hConn h5 hG
  · exact conjecture190_s6_uncond G hConn h6 hG
  · exact conjecture190_s7_uncond G hConn h7 hG
  · exact conjecture190_s8_uncond G hConn h8 hG
  · exact conjecture190_s9_uncond G hConn h9 hG

#print axioms WOWII190.conjecture190_s7_uncond
#print axioms WOWII190.conjecture190_s8_uncond
#print axioms WOWII190.conjecture190_s9_uncond
#print axioms WOWII190.conjecture190_s5to9_uncond

end WOWII190
