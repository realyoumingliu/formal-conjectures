import WOWII190.TheoremA_Sge10
import WOWII190.DeadLeafPlus2
import WOWII190.AbsorptionSharp

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Theorem A for ALL `s ≥ 5` (`TheoremA_Sge5.lean`, 0 sorry)
Unconditionally proves: for every connected graph `G` with `δ(G) ≥ s ≥ 5` and `Ls G < 2s`,
`G` is traceable (`IsTraceable G`).
- `s ≥ 10`: `TheoremA_Sge10.theoremA_s_ge_10`.
- `s = 9`: `weights9` (`al = 1/2, b1 = 7/48, b2 = 1/8, b3 = 0`, `nv3Bound = 447/16 < 28`)
  for `n ≥ 28`, and `hoa_e_cancellation_sharp` for `Δ ∈ {6, 7, 8, 9}`.
- `s = 8`: `deadLeaf_ls_ge_16_of_minDeg_eight_26` for `n ≥ 26`, `hoa_e_cancellation_sharp` for `Δ ∈ {6, 7, 8, 9}`.
- `s = 7`: `deadLeaf_ls_ge_14_of_minDeg_seven_23` for `n ≥ 23`, `hoa_e_cancellation_sharp` for `Δ ∈ {6, 7, 8}`.
- `s = 6`: `deadLeaf_ls_ge_two_s_of_minDeg_ge6` for `n ≥ 21`, `hoa_e_cancellation_sharp` for `Δ ∈ {6, 7, 8}`.
- `s = 5`: `deadLeaf_ls_ge_ten_of_minDeg_five_18` for `n ≥ 18`, `hoa_e_cancellation_sharp` for `Δ ∈ {6, 7}`.
- `n ≤ 2s + 5`: `isTraceable_of_minDeg_le_2s5_uncond`.
-/

/-- Exact LP weight witness for `s = 9` (`al = 1/2, b1 = 7/48, b2 = 1/8, b3 = 0`)
giving `nv3Bound 9 weights9 = 447 / 16 < 28`. -/
def weights9 : DL3Weights 9 where
  al := 1 / 2
  b1 := 7 / 48
  b2 := 1 / 8
  b3 := 0
  hal := by norm_num
  hb1 := by norm_num
  hb2 := by norm_num
  hb3 := by norm_num
  hr1 := by norm_num
  hr2 := by norm_num
  hr3 := by norm_num
  hr4 := by intro r hr2 hr6; interval_cases r <;> norm_num
  hr4_7 := by norm_num
  hr4_8 := by norm_num
  hr5_hi := by norm_num
  hr5_lo := by norm_num

lemma nv3Bound_weights9_lt_28 : nv3Bound 9 weights9 < 28 := by
  unfold nv3Bound weights9; norm_num

private def dCap5to9 (s : ℕ) : ℕ :=
  match s with
  | 5 => 7
  | 6 => 8
  | 7 => 8
  | 8 => 9
  | 9 => 9
  | _ => 0

private def checkSharpHoa5to9 : Bool :=
  (List.range' 5 5).all fun s =>
    (List.range' 6 (dCap5to9 s - 5)).all fun Δ =>
      (List.range ((Δ - 4) / 2 + 1)).all fun a =>
        decide (Δ - 4 + a ≤ s) &&
        decide (a + 1 + a + 1 ≤ Δ) &&
        decide ((2 * Δ - 7 - a) * Nat.choose (Δ - 6 + a) (a + 1) <
          (Δ - (a + 1) - a) * Nat.choose s (a + 1))

private lemma checkSharpHoa5to9_eq_true : checkSharpHoa5to9 = true := by decide

private lemma hoa_sharp_binom_5to9 {s Δ a : ℕ}
    (hs5 : 5 ≤ s) (hs9 : s ≤ 9) (hΔ6 : 6 ≤ Δ) (hΔcap : Δ ≤ dCap5to9 s)
    (ha : 2 * a ≤ Δ - 4) :
    Δ - 4 + a ≤ s ∧
      ∃ u : ℕ, a + 1 ≤ u ∧ u + a + 1 ≤ Δ ∧
        (2 * Δ - 7 - a) * Nat.choose (Δ - 6 + a) u < (Δ - u - a) * Nat.choose s u := by
  have hcheck := checkSharpHoa5to9_eq_true
  unfold checkSharpHoa5to9 at hcheck
  rw [List.all_eq_true] at hcheck
  have hs_mem : s ∈ List.range' 5 5 := List.mem_range'_1.mpr ⟨hs5, by omega⟩
  have h1 := hcheck s hs_mem
  rw [List.all_eq_true] at h1
  have hΔ_mem : Δ ∈ List.range' 6 (dCap5to9 s - 5) := List.mem_range'_1.mpr ⟨hΔ6, by omega⟩
  have h2 := h1 Δ hΔ_mem
  rw [List.all_eq_true] at h2
  have ha_mem : a ∈ List.range ((Δ - 4) / 2 + 1) := List.mem_range.mpr (by omega)
  have h3 := h2 a ha_mem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
  exact ⟨h3.1.1, a + 1, le_rfl, h3.1.2, h3.2⟩

/-- **Theorem A for ALL `s ≥ 5` (0 sorry, 0 custom axioms!)**:
For every connected graph `G` with `δ(G) ≥ s ≥ 5` and `Ls G < 2s`, `G` is traceable. -/
theorem theoremA_s_ge_5 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) {s : ℕ} (hs : 5 ≤ s)
    (hmin : ∀ v : V, s ≤ G.degree v)
    (hLs : Ls G < 2 * (s : ℝ)) :
    IsTraceable G := by
  by_cases hs10 : 10 ≤ s
  · exact theoremA_s_ge_10 G hConn hs10 hmin hLs
  · by_cases hn_small : Fintype.card V ≤ 2 * s + 5
    · exact isTraceable_of_minDeg_le_2s5_uncond G hConn hs hmin hn_small hLs
    · by_contra hnotT
      set Δ := Fintype.card V - 2 * s
      have hΔ6 : 6 ≤ Δ := by omega
      have hn_eq : Fintype.card V = 2 * s + Δ := by omega
      have hs9 : s ≤ 9 := by omega
      by_cases hΔcap : Δ ≤ dCap5to9 s
      · have hΔ_le : Δ ≤ s + 2 := by
          have hdle : dCap5to9 s ≤ s + 2 := by interval_cases s <;> norm_num [dCap5to9]
          omega
        have htough : IsOneTough (JoinK1 G) :=
          joinK1_isOneTough_of_ls_lt_two_s G hConn hs hmin (by omega) hLs
        obtain ⟨W, S_W, hWne, hdisj, hN_sub, hW_card, hS_hi⟩ :=
          joinK1_hoa_window_extract G hConn hΔ_le hmin hn_eq htough hnotT
            (joinK1_dom_bmsv G hmin (by omega) htough)
        obtain ⟨w₀, hw₀⟩ := hWne
        have hS_lo : s ≤ S_W.card := by
          have h1 : G.degree w₀ ≤ S_W.card := by
            rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_le_card (hN_sub w₀ hw₀)
          exact le_trans (hmin w₀) h1
        set a := S_W.card - s
        have ha : 2 * a ≤ Δ - 4 := by omega
        obtain ⟨hwin, hbin⟩ := hoa_sharp_binom_5to9 hs hs9 hΔ6 hΔcap ha
        have hLs2 : (2 * s : ℝ) ≤ Ls G :=
          hoa_e_cancellation_sharp G hConn (by omega) hΔ6 hmin hn_eq W S_W
            ⟨w₀, hw₀⟩ hdisj hN_sub hW_card hwin hbin
        linarith
      · interval_cases s
        · -- s = 5, n ≥ 18
          have h18 : 18 ≤ Fintype.card V := by simp [dCap5to9] at hΔcap; omega
          have hLs2 := deadLeaf_ls_ge_ten_of_minDeg_five_18 G hConn hmin h18
          norm_num at hLs; linarith
        · -- s = 6, n ≥ 21
          have h21 : 3 * 6 + 3 ≤ Fintype.card V := by simp [dCap5to9] at hΔcap; omega
          have hLs2 := deadLeaf_ls_ge_two_s_of_minDeg_ge6 G hConn (by omega) hmin h21
          linarith
        · -- s = 7, n ≥ 23
          have h23 : 23 ≤ Fintype.card V := by simp [dCap5to9] at hΔcap; omega
          have hLs2 := deadLeaf_ls_ge_14_of_minDeg_seven_23 G hConn hmin h23
          norm_num at hLs; linarith
        · -- s = 8, n ≥ 26
          have h26 : 26 ≤ Fintype.card V := by simp [dCap5to9] at hΔcap; omega
          have hLs2 := deadLeaf_ls_ge_16_of_minDeg_eight_26 G hConn hmin h26
          norm_num at hLs; linarith
        · -- s = 9, n ≥ 28
          have h28 : (28 : ℚ) ≤ (Fintype.card V : ℚ) := by
            have : 28 ≤ Fintype.card V := by simp [dCap5to9] at hΔcap; omega
            exact_mod_cast this
          have hLs2 := deadLeaf3_ls_ge_two_s_of_weights G hConn (by omega) hmin weights9
            (lt_of_lt_of_le nv3Bound_weights9_lt_28 h28)
          linarith

end WOWII190
