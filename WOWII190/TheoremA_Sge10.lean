import WOWII190.DeadLeaf3Tier
import WOWII190.TheoremA_Sge86

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Theorem A for ALL `s ≥ 10` (`TheoremA_Sge10.lean`, 0 sorry)
Unconditionally proves: for every connected graph `G` with `δ(G) ≥ s ≥ 10` and `Ls G < 2s`,
`G` is traceable (`IsTraceable G`).
- `s ≥ 32`: pure algebraic 3-tier bound `nv3Bound s (point3Weights s hs) < (7s + 13)/3`
  combined with `2*(Δ - 4 + a) ≤ s` binomial cancellation (`u = a + 1`).
- `11 ≤ s ≤ 31`: `deadLeaf3_ls_ge_two_s` with `point3Weights` + `decide` table for `D ≤ D_LP(s)`.
- `s = 10`: exact LP witness `al = 1/2, b1 = 1/7, b2 = 1/12, b3 = 0` (`nv3Bound = 625/21 < 30`)
  + `decide` for `D ∈ {6, 7, 8, 9}`.
-/

/-- Pure algebraic upper bound on `nv3Bound s (point3Weights s hs)` for ALL `s ≥ 32`:
`nv3Bound s (point3Weights s hs) < (7 * s + 13) / 3`. -/
lemma nv3Bound_point3_lt_s_ge_32 {s : ℕ} (hs : 32 ≤ s) :
    nv3Bound s (point3Weights s (by omega)) < (7 * (s : ℚ) + 13) / 3 := by
  have hsQ : (32 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs
  set t : ℚ := (s : ℚ) - 7
  have ht25 : (25 : ℚ) ≤ t := by linarith
  have hs_eq : (s : ℚ) = t + 7 := by linarith
  have hden : (0 : ℚ) < 18 * t ^ 2 * (t + 4) := by positivity
  unfold nv3Bound point3Weights
  simp only [max_lt_iff]
  refine ⟨?_, ?_, ?_⟩
  · have hdiff : (7 * (s : ℚ) + 13) / 3 -
        ((2 * (s : ℚ) - 1 + 1) + 1 / 3 * (2 * (s : ℚ) - 1 - (s : ℚ))
          + ((24 * t ^ 2 - 17 * t - 3) / (18 * t ^ 2 * (t + 4))
            + 2 * ((4 * t + 1) / (18 * t ^ 2)) + 3 * (1 / (9 * t))) * (2 * (s : ℚ) - 1)
          - 2 * ((24 * t ^ 2 - 17 * t - 3) / (18 * t ^ 2 * (t + 4))
            + 2 * ((4 * t + 1) / (18 * t ^ 2)) + 3 * (1 / (9 * t))))
        = (8 * t ^ 3 - 164 * t ^ 2 - 461 * t - 55) / (18 * t ^ 2 * (t + 4)) := by
      rw [hs_eq]; field_simp; ring
    have hnum : (0 : ℚ) < 8 * t ^ 3 - 164 * t ^ 2 - 461 * t - 55 := by
      have : 8 * t ^ 3 - 164 * t ^ 2 - 461 * t - 55 =
          8 * (t - 25) ^ 3 + 436 * (t - 25) ^ 2 + 6339 * (t - 25) + 10920 := by ring
      rw [this]; positivity
    have hpos := div_pos hnum hden
    linarith
  · have hdiff : (7 * (s : ℚ) + 13) / 3 -
        ((2 * (s : ℚ) - 1 + 1) + 1 + 1 / 3 * (2 * (s : ℚ) - 1 - (s : ℚ))
          + (24 * t ^ 2 - 17 * t - 3) / (18 * t ^ 2 * (t + 4)) * (2 * (s : ℚ) - 1 - (s : ℚ))
          + (4 * t + 1) / (18 * t ^ 2) * (2 * (2 * (s : ℚ) - 1) - (s : ℚ))
          + 1 / (9 * t) * (3 * (2 * (s : ℚ) - 1) - (s : ℚ)))
        = (20 * t ^ 3 - 94 * t ^ 2 - 486 * t - 58) / (18 * t ^ 2 * (t + 4)) := by
      rw [hs_eq]; field_simp; ring
    have hnum : (0 : ℚ) < 20 * t ^ 3 - 94 * t ^ 2 - 486 * t - 58 := by
      have : 20 * t ^ 3 - 94 * t ^ 2 - 486 * t - 58 =
          20 * (t - 25) ^ 3 + 1406 * (t - 25) ^ 2 + 32314 * (t - 25) + 241542 := by ring
      rw [this]; positivity
    have hpos := div_pos hnum hden
    linarith
  · have hdiff : (7 * (s : ℚ) + 13) / 3 -
        ((2 * (s : ℚ) - 1 + 2) + 1 + 1 / 3 * (2 * (s : ℚ) - 1 - (s : ℚ))
          + (24 * t ^ 2 - 17 * t - 3) / (18 * t ^ 2 * (t + 4)) * (2 * (s : ℚ) - 1 - 2 * ((s : ℚ) - 1))
          + (4 * t + 1) / (18 * t ^ 2) * (2 * (2 * (s : ℚ) - 1) - 2 * ((s : ℚ) - 1))
          + 1 / (9 * t) * (3 * (2 * (s : ℚ) - 1) - 2 * ((s : ℚ) - 1)))
        = (32 * t ^ 3 - 8 * t ^ 2 - 445 * t - 53) / (18 * t ^ 2 * (t + 4)) := by
      rw [hs_eq]; field_simp; ring
    have hnum : (0 : ℚ) < 32 * t ^ 3 - 8 * t ^ 2 - 445 * t - 53 := by
      have : 32 * t ^ 3 - 8 * t ^ 2 - 445 * t - 53 =
          32 * (t - 25) ^ 3 + 2392 * (t - 25) ^ 2 + 59155 * (t - 25) + 483822 := by ring
      rw [this]; positivity
    have hpos := div_pos hnum hden
    linarith

/-- Helper: `5 * a < 3 * 2 ^ (a + 1)` for all `a : ℕ`. -/
private lemma five_mul_lt_three_mul_two_pow : ∀ a : ℕ, 5 * a < 3 * 2 ^ (a + 1) := by
  intro a
  induction a with
  | zero => norm_num
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    have h2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
    omega

/-- Universal `u = a + 1` binomial cancellation for ALL `s ≥ 32`, `6 ≤ Δ`, `3 * Δ ≤ s + 12`,
`2 * a ≤ Δ - 4` (uses `2 * (Δ - 4 + a) ≤ s`). -/
lemma hoa_e_cancel_binom_s_ge_32 {s Δ a : ℕ}
    (hs : 32 ≤ s) (hΔ : 6 ≤ Δ) (hcap : 3 * Δ ≤ s + 12) (ha : 2 * a ≤ Δ - 4) :
    Δ - 4 + a < s ∧
      ∃ u : ℕ, a + 1 ≤ u ∧ u + a + 1 ≤ Δ ∧
        (2 * Δ - 7 - a) * Nat.choose (Δ - 4 + a) u < (Δ - u - a) * Nat.choose s u := by
  set m := Δ - 4 + a
  have h2m : 2 * m ≤ s := by omega
  have hms : m < s := by omega
  refine ⟨hms, a + 1, le_rfl, by omega, ?_⟩
  rcases a with _ | _ | k
  · -- a = 0, u = 1
    simp only [Nat.sub_zero, zero_add, Nat.choose_one_right]
    have hm0 : m = Δ - 4 := by omega
    rw [hm0]
    have h1 : (2 * Δ - 7) * (Δ - 4) < (2 * Δ - 2) * (Δ - 4) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    have h2 : (2 * Δ - 2) * (Δ - 4) = (Δ - 1) * (2 * (Δ - 4)) := by
      have : 2 * Δ - 2 = (Δ - 1) * 2 := by omega
      rw [this]; ring
    have h3 : (Δ - 1) * (2 * (Δ - 4)) ≤ (Δ - 1) * s := Nat.mul_le_mul_left _ (by omega)
    exact lt_of_lt_of_le (h2 ▸ h1) h3
  · -- a = 1, u = 2
    rw [show 1 + 1 = 2 by rfl]
    change (2 * Δ - 7 - 1) * Nat.choose m 2 < (Δ - 2 - 1) * Nat.choose s 2
    rw [Nat.choose_two_right, Nat.choose_two_right]
    obtain ⟨qm, hqm⟩ := Nat.even_mul_pred_self m |>.two_dvd
    obtain ⟨qs, hqs⟩ := Nat.even_mul_pred_self s |>.two_dvd
    have hdivm : m * (m - 1) / 2 = qm := by omega
    have hdivs : s * (s - 1) / 2 = qs := by omega
    rw [hdivm, hdivs]
    have h1 : (2 * Δ - 8) * (Δ - 4) < s * (s - 1) :=
      Nat.mul_lt_mul_of_lt_of_lt (by omega : 2 * Δ - 8 < s) (by omega : Δ - 4 < s - 1)
    have h3 : m = Δ - 2 - 1 := by omega
    have h4 : m - 1 = Δ - 4 := by omega
    have h5 : 2 * Δ - 7 - 1 = 2 * Δ - 8 := by omega
    have hmul : (2 * Δ - 7 - 1) * (m * (m - 1)) < (Δ - 2 - 1) * (s * (s - 1)) := by
      have heq : (2 * Δ - 7 - 1) * (m * (m - 1)) = (Δ - 2 - 1) * ((2 * Δ - 8) * (Δ - 4)) := by
        rw [h4, h3, h5]; ring
      rw [heq]; exact Nat.mul_lt_mul_of_pos_left h1 (by omega)
    rw [hqm, hqs] at hmul
    nlinarith
  · -- a = k + 2 ≥ 2, u = k + 3 ≥ 3
    set a := k + 2
    set u := a + 1
    have hpow : 2 ^ u * Nat.choose m u ≤ Nat.choose s u := by
      have hch := choose_mul_pow_le (m := m) (s := s) (k := u) (by omega)
      have h2p : (2 * m) ^ u ≤ s ^ u := Nat.pow_le_pow_left h2m u
      rw [mul_pow] at h2p
      have hmul : 2 ^ u * Nat.choose m u * m ^ u ≤ Nat.choose s u * m ^ u := by
        calc 2 ^ u * Nat.choose m u * m ^ u
            = Nat.choose m u * (2 ^ u * m ^ u) := by ring
          _ ≤ Nat.choose m u * s ^ u := Nat.mul_le_mul_left _ h2p
          _ ≤ m ^ u * Nat.choose s u := hch
          _ = Nat.choose s u * m ^ u := by ring
      exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by omega : 0 < m))
    have hcoeff : 2 * Δ - 7 - a < (Δ - u - a) * 2 ^ u := by
      by_cases h3a : 3 * a + 3 ≤ Δ
      · have h8 : 8 ≤ 2 ^ u := by
          have : 2 ^ 3 ≤ 2 ^ u := Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ u)
          simpa using this
        have h1 : 2 * Δ - 7 - a < (Δ - u - a) * 8 := by omega
        exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ h8)
      · have h5 : 5 * a < 3 * 2 ^ u := five_mul_lt_three_mul_two_pow a
        have h3 : 3 ≤ Δ - u - a := by omega
        have h1 : 2 * Δ - 7 - a ≤ 5 * a := by omega
        have h2 : 3 * 2 ^ u ≤ (Δ - u - a) * 2 ^ u := Nat.mul_le_mul_right _ h3
        exact lt_of_le_of_lt h1 (lt_of_lt_of_le h5 h2)
    rcases Nat.eq_zero_or_pos (Nat.choose m u) with hzero | hpos
    · rw [hzero, Nat.mul_zero]
      exact Nat.mul_pos (by omega) (Nat.choose_pos (by omega))
    · calc (2 * Δ - 7 - a) * Nat.choose m u
          < (Δ - u - a) * 2 ^ u * Nat.choose m u := Nat.mul_lt_mul_of_pos_right hcoeff hpos
        _ = (Δ - u - a) * (2 ^ u * Nat.choose m u) := by ring
        _ ≤ (Δ - u - a) * Nat.choose s u := Nat.mul_le_mul_left _ hpow

/-- Exact LP weight witness for `s = 10` (`al = 1/2, b1 = 1/7, b2 = 1/12, b3 = 0`)
giving `nv3Bound 10 W = 625 / 21 < 30`. -/
def weights10 : DL3Weights 10 where
  al := 1 / 2
  b1 := 1 / 7
  b2 := 1 / 12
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

lemma nv3Bound_weights10_lt_30 : nv3Bound 10 weights10 < 30 := by
  unfold nv3Bound weights10; norm_num

/-- Exact `D_cap(s)` table for `10 ≤ s ≤ 31` (`D_cap(10) = 9`, `D_cap(s) = D_LP(s)` for `11 ≤ s ≤ 31`). -/
private def dCapSmall (s : ℕ) : ℕ :=
  match s with
  | 10 => 9 | 11 => 9 | 12 => 9 | 13 => 9 | 14 => 9
  | 15 => 10 | 16 => 10 | 17 => 10 | 18 => 10 | 19 => 11
  | 20 => 11 | 21 => 11 | 22 => 11 | 23 => 12 | 24 => 12
  | 25 => 12 | 26 => 13 | 27 => 13 | 28 => 13 | 29 => 14
  | 30 => 14 | 31 => 14
  | _ => 0

private lemma nv3Bound_small_lt {s : ℕ} (hs11 : 11 ≤ s) (hs31 : s ≤ 31) :
    nv3Bound s (point3Weights s (by omega)) < (2 * s + dCapSmall s + 1 : ℚ) := by
  interval_cases s <;> (unfold nv3Bound point3Weights dCapSmall; norm_num)

/-- Finite decidable check of `u = a + 1` Hoa binomial cancellation for all `10 ≤ s ≤ 31`,
`6 ≤ Δ ≤ dCapSmall s`, `2 * a ≤ Δ - 4`. -/
private def checkSmallHoa : Bool :=
  (List.range' 10 22).all fun s =>
    (List.range' 6 (dCapSmall s - 5)).all fun Δ =>
      (List.range ((Δ - 4) / 2 + 1)).all fun a =>
        decide (Δ - 4 + a < s) &&
        decide (a + 1 + a + 1 ≤ Δ) &&
        decide ((2 * Δ - 7 - a) * Nat.choose (Δ - 4 + a) (a + 1) <
          (Δ - (a + 1) - a) * Nat.choose s (a + 1))

private lemma checkSmallHoa_eq_true : checkSmallHoa = true := by decide

private lemma hoa_e_cancel_binom_small {s Δ a : ℕ}
    (hs10 : 10 ≤ s) (hs31 : s ≤ 31) (hΔ6 : 6 ≤ Δ) (hΔcap : Δ ≤ dCapSmall s)
    (ha : 2 * a ≤ Δ - 4) :
    Δ - 4 + a < s ∧
      ∃ u : ℕ, a + 1 ≤ u ∧ u + a + 1 ≤ Δ ∧
        (2 * Δ - 7 - a) * Nat.choose (Δ - 4 + a) u < (Δ - u - a) * Nat.choose s u := by
  have hcheck := checkSmallHoa_eq_true
  unfold checkSmallHoa at hcheck
  rw [List.all_eq_true] at hcheck
  have hs_mem : s ∈ List.range' 10 22 := List.mem_range'_1.mpr ⟨hs10, by omega⟩
  have h1 := hcheck s hs_mem
  rw [List.all_eq_true] at h1
  have hΔ_mem : Δ ∈ List.range' 6 (dCapSmall s - 5) := List.mem_range'_1.mpr ⟨hΔ6, by omega⟩
  have h2 := h1 Δ hΔ_mem
  rw [List.all_eq_true] at h2
  have ha_mem : a ∈ List.range ((Δ - 4) / 2 + 1) := List.mem_range.mpr (by omega)
  have h3 := h2 a ha_mem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
  exact ⟨h3.1.1, a + 1, le_rfl, h3.1.2, h3.2⟩

/-- **Theorem A for ALL `s ≥ 10` (0 sorry)**:
For any connected graph `G` with `δ(G) ≥ s ≥ 10` and `Ls G < 2s`, `G` is traceable. -/
theorem theoremA_s_ge_10 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) {s : ℕ} (hs : 10 ≤ s)
    (hmin : ∀ v : V, s ≤ G.degree v)
    (hLs : Ls G < 2 * (s : ℝ)) :
    IsTraceable G := by
  by_cases hn_small : Fintype.card V ≤ 2 * s + 5
  · exact isTraceable_of_minDeg_le_2s5_uncond G hConn (by omega) hmin hn_small hLs
  · by_contra hnotT
    set Δ := Fintype.card V - 2 * s
    have hΔ6 : 6 ≤ Δ := by omega
    have hn_eq : Fintype.card V = 2 * s + Δ := by omega
    have hkill_hoa : Δ ≤ s + 2 →
        (∀ a : ℕ, 2 * a ≤ Δ - 4 → Δ - 4 + a < s ∧
          ∃ u : ℕ, a + 1 ≤ u ∧ u + a + 1 ≤ Δ ∧
            (2 * Δ - 7 - a) * Nat.choose (Δ - 4 + a) u < (Δ - u - a) * Nat.choose s u) → False := by
      intro hΔ_le hbinom
      have htough : IsOneTough (JoinK1 G) :=
        joinK1_isOneTough_of_ls_lt_two_s G hConn (by omega) hmin (by omega) hLs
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
      obtain ⟨hwin, hbin⟩ := hbinom a ha
      have hLs2 : (2 * s : ℝ) ≤ Ls G :=
        hoa_e_cancellation_ls_ge_two_s G hConn (by omega) hΔ6 hmin hn_eq W S_W
          ⟨w₀, hw₀⟩ hdisj hN_sub hW_card hwin hbin
      linarith
    by_cases hs32 : 32 ≤ s
    · by_cases hcap : 3 * Δ ≤ s + 12
      · exact hkill_hoa (by omega) (fun a ha => hoa_e_cancel_binom_s_ge_32 hs32 hΔ6 hcap ha)
      · have hcard_gt : nv3Bound s (point3Weights s (by omega)) < (Fintype.card V : ℚ) := by
          have h1 := nv3Bound_point3_lt_s_ge_32 hs32
          have h2 : (7 * (s : ℚ) + 13) / 3 ≤ (Fintype.card V : ℚ) := by
            have : 7 * s + 13 ≤ 3 * Fintype.card V := by omega
            have hq : (7 * (s : ℚ) + 13) ≤ 3 * (Fintype.card V : ℚ) := by exact_mod_cast this
            linarith
          exact lt_of_lt_of_le h1 h2
        have hLs2 : (2 * s : ℝ) ≤ Ls G :=
          deadLeaf3_ls_ge_two_s G hConn (by omega) hmin hcard_gt
        linarith
    · by_cases hs10 : s = 10
      · subst hs10
        by_cases hΔ9 : Δ ≤ 9
        · exact hkill_hoa (by omega) (fun a ha => hoa_e_cancel_binom_small (by omega) (by omega) hΔ6
            (by simpa [dCapSmall] using hΔ9) ha)
        · have hcard_gt : nv3Bound 10 weights10 < (Fintype.card V : ℚ) := by
            have h30 : (30 : ℚ) ≤ (Fintype.card V : ℚ) := by exact_mod_cast (show 30 ≤ Fintype.card V by omega)
            exact lt_of_lt_of_le nv3Bound_weights10_lt_30 h30
          have hLs2 : (2 * (10 : ℕ) : ℝ) ≤ Ls G :=
            deadLeaf3_ls_ge_two_s_of_weights G hConn (by omega) hmin weights10 hcard_gt
          linarith
      · have hs11 : 11 ≤ s := by omega
        have hs31 : s ≤ 31 := by omega
        by_cases hΔcap : Δ ≤ dCapSmall s
        · have hΔ_le : Δ ≤ s + 2 := by
            have hdle : dCapSmall s ≤ s + 2 := by interval_cases s <;> norm_num [dCapSmall]
            omega
          exact hkill_hoa hΔ_le (fun a ha => hoa_e_cancel_binom_small (by omega) hs31 hΔ6 hΔcap ha)
        · have hcard_gt : nv3Bound s (point3Weights s (by omega)) < (Fintype.card V : ℚ) := by
            have h1 := nv3Bound_small_lt hs11 hs31
            have h2 : (2 * s + dCapSmall s + 1 : ℚ) ≤ (Fintype.card V : ℚ) := by
              exact_mod_cast (show 2 * s + dCapSmall s + 1 ≤ Fintype.card V by omega)
            exact lt_of_lt_of_le h1 h2
          have hLs2 : (2 * s : ℝ) ≤ Ls G :=
            deadLeaf3_ls_ge_two_s G hConn (by omega) hmin hcard_gt
          linarith

end WOWII190
