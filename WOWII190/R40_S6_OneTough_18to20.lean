import WOWII190.R39_S6_Close
import WOWII190.R40_S7to9_DeltaS_Bridge
import WOWII190.R40_S5_OneTough_16_17

/-!
# `R40_S6_OneTough_18to20.lean` — 100% Unconditional WOWII #190 for `s = 6` (0 sorry)

Eliminates `Residual190_s6` completely:
- `n = 18` (`1`-tough): closed by `delZ_s6_n18_oneTough_uncond` (`R40_S7to9_DeltaS_Bridge`).
- `n = 19, 20` (`1`-tough): closed by `delZ_ls_ge_two_s_of_ge_3s_add_1` (`R40_S5_OneTough_16_17`).
- All other `n` and non-1-tough cases: closed by `conjecture190_s6_except_1tough_18to20` (`R39_S6_Close`).

0 sorry, 0 custom axioms, no `native_decide`.
-/

namespace WOWII190

open SimpleGraph Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Unconditional WOWII #190 for `secondSmallestDegree G = 6`** (0 sorry, ZERO residual!!). -/
theorem conjecture190_s6_uncond [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hs6 : secondSmallestDegree G = 6)
    (hG : (Ls G + 1) / 2 ≤ (secondSmallestDegree G : ℝ)) :
    IsTraceable G := by
  by_contra hnotT
  have hLs6 : Ls G < 12 := by
    have hG6 : (Ls G + 1) / 2 ≤ (6 : ℝ) := by simpa [hs6] using hG
    linarith
  exact hnotT (conjecture190_s6_except_1tough_18to20 G hConn hs6 hG (fun h => by
    rcases h with ⟨z, hdz, hrest, htough, h18, h20⟩
    by_cases hn18 : Fintype.card V = 18
    · exact hnotT (delZ_s6_n18_oneTough_uncond G hConn z hrest hdz hn18 htough hLs6)
    · have h19 : 19 ≤ Fintype.card V := by omega
      have hcard' : 3 ≤ Fintype.card ({v : V | v ≠ z} : Set V) := by
        have hcard_eq : Fintype.card ({v : V | v ≠ z} : Set V) = Fintype.card V - 1 := by
          rw [Fintype.card_of_subtype (Finset.univ.erase z) (fun x => by simp),
              Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]
        omega
      have hConnZ : (G.induce {v : V | v ≠ z}).Connected :=
        connected_of_isOneTough (G.induce {v : V | v ≠ z}) htough hcard'
      have h12 : (12 : ℝ) ≤ Ls G := by
        have h := delZ_ls_ge_two_s_of_ge_3s_add_1 G hConn (s := 6) (by omega) z hConnZ hrest (by omega)
        norm_num at h; exact h
      linarith))

#print axioms WOWII190.conjecture190_s6_uncond

end WOWII190
