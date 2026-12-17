import WOWII190.R38_S5_assemble2
import WOWII190.R39_S5_D7
import WOWII190.R39_S5_Red2
import WOWII190.R39_S5_K6
import WOWII190.R39_S5_K1_Close
import WOWII190.R39_S5_OneTough_14_15
import WOWII190.Theorem_S4S5_Pre

/-!
# `R39_S5_Close.lean` — Assembled R39 `s = 5` Closure (0 sorry)

Wires:
- `R39_S5_K1_Close.S5_k1_sock_proved` (discharges `sock_k1`)
- `R39_S5_D7.S5_k5_sock_d7_proved` (discharges `sock_k5_d7`)
- `R39_S5_Red2.S5_k5_sock_nobig_allbad6_red2_proved` (discharges `sock_k5_red2`)
- `R39_S5_K6.S5_k6_sock_5to7_proved` (discharges `sock_k6`)
- `R39_S5_OneTough_14_15.delZ_oneTough_s5_14` and `delZ_oneTough_s5_15` (closes 1-tough `n = 14, 15`)
- `Theorem_S4S5_Pre.conjecture190_s5_of_le_13_or_ge_18`

Exports:
- `delZ_nonOneTough_s5_14to17`: **complete unconditional** non-1-tough `14 ≤ n ≤ 17` closure (`0 sorry`).
- `conjecture190_s5_r39`: shrinks `Residual190_s5` solely to `(IsOneTough (G - z) ∧ (n = 16 ∨ n = 17))`.

0 sorry, 0 custom axioms, no `native_decide`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Complete unconditional non-1-tough `G - z` closure for `s = 5, 14 ≤ n ≤ 17`** (0 sorry). -/
theorem delZ_nonOneTough_s5_14to17 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v)
    (hdz : G.degree z < 5) (hn14 : 14 ≤ Fintype.card V) (hn17 : Fintype.card V ≤ 17)
    (hnotTough : ¬ IsOneTough (G.induce {v : V | v ≠ z}))
    (hLs : Ls G < 10) : IsTraceable G := by
  refine delZ_nonOneTough_s5_14to17_4sock G hConn z hrest hdz hn14 hn17 hnotTough hLs ?_ ?_ ?_ ?_
  · intro S hzS hS1 f hf hno
    exact S5_k1_sock_proved G hConn z hrest hdz hLs hn14 hn17 S hzS hS1 f hf hno
  · intro Δ hΔ4 hΔ7 hn S hzS hS5 f hf hno
    exact S5_k5_sock_d7_proved G hConn z Δ hΔ4 hΔ7 hn hrest hdz hLs S hzS hS5 f hf hno
  · intro Δ hΔ4 hΔ7 hn S hzS hS5 f hf hno
    exact S5_k5_sock_nobig_allbad6_red2_proved G hConn z Δ hΔ4 hΔ7 hn hrest hdz hLs S hzS hS5 f hf hno
  · intro Δ hΔ4 hΔ7 hn S hzS hS6 f hf hno
    exact S5_k6_sock_5to7_proved G hConn z Δ hΔ4 hΔ7 hn hrest hdz hLs S hzS hS6 f hf hno

/-- **WOWII #190 for `s = 5`**, shrunk by R39 to `1`-tough `16..17` only (all non-1-tough `14..17` closed) (0 sorry). -/
theorem conjecture190_s5_r39 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hs5 : secondSmallestDegree G = 5)
    (hG : (Ls G + 1) / 2 ≤ (secondSmallestDegree G : ℝ))
    (hnot : ¬ ∃ z : V, G.degree z < 5 ∧ (∀ v : V, v ≠ z → 5 ≤ G.degree v) ∧
      IsOneTough (G.induce {v : V | v ≠ z}) ∧ (Fintype.card V = 16 ∨ Fintype.card V = 17)) :
    IsTraceable G := by
  classical
  by_cases hn_out : Fintype.card V ≤ 13 ∨ 18 ≤ Fintype.card V
  · exact conjecture190_s5_of_le_13_or_ge_18 G hConn hs5 hn_out hG
  · have hn14 : 14 ≤ Fintype.card V := by omega
    have hn17 : Fintype.card V ≤ 17 := by omega
    have hLs : Ls G < 10 := by
      have hG5 : (Ls G + 1) / 2 ≤ (5 : ℝ) := by simpa [hs5] using hG
      linarith
    rcases branch_split_of_secondSmallestDegree G with hmin | ⟨z, hdz, hrest⟩
    · rw [hs5] at hmin
      exact theoremA_s_ge_5 G hConn (s := 5) (by omega) hmin (by norm_num; linarith)
    · rw [hs5] at hdz hrest
      by_cases htough : IsOneTough (G.induce {v : V | v ≠ z})
      · by_cases hn14_eq : Fintype.card V = 14
        · exact delZ_oneTough_s5_14 G hConn z hn14_eq hrest hdz htough
        · by_cases hn15_eq : Fintype.card V = 15
          · exact delZ_oneTough_s5_15 G hConn z hn15_eq hrest hdz hLs htough
          · exact absurd ⟨z, hdz, hrest, htough, by omega⟩ hnot
      · exact delZ_nonOneTough_s5_14to17 G hConn z hrest hdz hn14 hn17 htough hLs

#print axioms WOWII190.delZ_nonOneTough_s5_14to17
#print axioms WOWII190.conjecture190_s5_r39

end WOWII190
