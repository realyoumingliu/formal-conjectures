import WOWII190.BMSVThm5
import WOWII190.HoaClosure
import WOWII190.DeadLeafUnified
import WOWII190.AlonBridge
import WOWII190.Absorption

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Pure-`ℕ` binomial ratio bound: if `m ≤ s`, then `C(m, k) * s^k ≤ m^k * C(s, k)`. -/
lemma choose_mul_pow_le {m s : ℕ} (hms : m ≤ s) (k : ℕ) :
    m.choose k * s ^ k ≤ m ^ k * s.choose k := by
  have hdesc : ∀ j : ℕ, m.descFactorial j * s ^ j ≤ m ^ j * s.descFactorial j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
      have hstep : (m - j) * s ≤ m * (s - j) := by
        by_cases hj : j ≤ m
        · have hj' : j ≤ s := le_trans hj hms
          zify [hj, hj']; nlinarith
        · have : m - j = 0 := Nat.sub_eq_zero_of_le (by omega)
          rw [this, zero_mul]; exact Nat.zero_le _
      calc ((m - j) * m.descFactorial j) * (s ^ j * s)
          = ((m - j) * s) * (m.descFactorial j * s ^ j) := by ring
        _ ≤ (m * (s - j)) * (m ^ j * s.descFactorial j) := Nat.mul_le_mul hstep ih
        _ = (m ^ j * m) * ((s - j) * s.descFactorial j) := by ring
  have hfac : 0 < k.factorial := Nat.factorial_pos k
  have h1 := hdesc k
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at h1
  apply Nat.le_of_mul_le_mul_left _ hfac
  calc k.factorial * (m.choose k * s ^ k)
      = k.factorial * m.choose k * s ^ k := by ring
    _ ≤ m ^ k * (k.factorial * s.choose k) := h1
    _ = k.factorial * (m ^ k * s.choose k) := by ring

/-- Helper: `2 * k * 3 ^ k < 4 ^ k` for all `k ≥ 11`. -/
lemma two_mul_pow3_lt_pow4 : ∀ k : ℕ, 11 ≤ k → 2 * k * 3 ^ k < 4 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : 6 * 3 ^ k < 2 * k * 3 ^ k := by
      have : 0 < 3 ^ k := Nat.pos_of_ne_zero (by positivity)
      nlinarith
    calc 2 * (k + 1) * 3 ^ (k + 1)
        = 3 * (2 * k * 3 ^ k) + 6 * 3 ^ k := by ring
      _ < 3 * 4 ^ k + 4 ^ k := by omega
      _ = 4 ^ (k + 1) := by ring

/-- If `q ≤ p`, `0 < p`, `p * m ≤ q * s`, and `k₀ ≤ k`, then `p ^ k₀ * m ^ k ≤ q ^ k₀ * s ^ k`. -/
lemma pow_ratio_le_of_mul_le {p q m s k₀ k : ℕ}
    (hpq : q ≤ p) (hp : 0 < p) (hm : p * m ≤ q * s) (hk : k₀ ≤ k) :
    p ^ k₀ * m ^ k ≤ q ^ k₀ * s ^ k := by
  have h1 : p ^ k * m ^ k ≤ q ^ k * s ^ k := by
    rw [← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left hm k
  have h2 : q ^ (k - k₀) ≤ p ^ (k - k₀) := Nat.pow_le_pow_left hpq (k - k₀)
  have hsplit_p : p ^ k = p ^ k₀ * p ^ (k - k₀) := by rw [← pow_add, Nat.add_sub_of_le hk]
  have hsplit_q : q ^ k = q ^ k₀ * q ^ (k - k₀) := by rw [← pow_add, Nat.add_sub_of_le hk]
  have hpos : 0 < p ^ (k - k₀) := Nat.pos_of_ne_zero (by positivity)
  apply Nat.le_of_mul_le_mul_right _ hpos
  calc (p ^ k₀ * m ^ k) * p ^ (k - k₀)
      = (p ^ k₀ * p ^ (k - k₀)) * m ^ k := by ring
    _ = p ^ k * m ^ k := by rw [hsplit_p]
    _ ≤ q ^ k * s ^ k := h1
    _ = (q ^ k₀ * s ^ k) * q ^ (k - k₀) := by rw [hsplit_q]; ring
    _ ≤ (q ^ k₀ * s ^ k) * p ^ (k - k₀) := Nat.mul_le_mul_left _ h2

/-- Universal binomial e-cancellation for all `s ≥ 86`, `6 ≤ Δ`, `2 * Δ < s`, `2 * a ≤ Δ - 4`,
using the canonical choice `u = a + 1`. -/
lemma hoa_e_cancel_binom_s_ge_86 {s Δ a : ℕ}
    (hs : 86 ≤ s) (hΔ : 6 ≤ Δ) (h2Δ : 2 * Δ < s) (ha : 2 * a ≤ Δ - 4) :
    Δ - 4 + a < s ∧
    (a + 1 ≤ a + 1 ∧ (a + 1) + a + 1 ≤ Δ ∧
      (2 * Δ - 7 - a) * (Δ - 4 + a).choose (a + 1) < (Δ - (a + 1) - a) * s.choose (a + 1)) := by
  refine ⟨by omega, le_refl _, by omega, ?_⟩
  set m := Δ - 4 + a
  set k := a + 1
  have hms : m ≤ s := by omega
  have hks : k ≤ s := by omega
  have hsk_pos : 0 < s ^ k := Nat.pos_of_ne_zero (by positivity)
  have hchoose_pos : 0 < s.choose k := Nat.choose_pos hks
  suffices hpow : (2 * Δ - 7 - a) * m ^ k < (Δ - k - a) * s ^ k by
    apply Nat.lt_of_mul_lt_mul_right (a := s ^ k)
    calc (2 * Δ - 7 - a) * m.choose k * s ^ k
        = (2 * Δ - 7 - a) * (m.choose k * s ^ k) := by ring
      _ ≤ (2 * Δ - 7 - a) * (m ^ k * s.choose k) := Nat.mul_le_mul_left _ (choose_mul_pow_le hms k)
      _ = ((2 * Δ - 7 - a) * m ^ k) * s.choose k := by ring
      _ < ((Δ - k - a) * s ^ k) * s.choose k := Nat.mul_lt_mul_of_pos_right hpow hchoose_pos
      _ = (Δ - k - a) * s.choose k * s ^ k := by ring
  by_cases ha0 : a = 0
  · subst ha0
    have hm0 : m = Δ - 4 := by omega
    have hk0 : k = 1 := rfl
    rw [hm0, hk0, pow_one, pow_one]
    have h1 : 2 * Δ - 7 - 0 = 2 * Δ - 7 := by omega
    have h2 : Δ - 1 - 0 = Δ - 1 := by omega
    rw [h1, h2]
    zify [show 7 ≤ 2 * Δ by omega, show 4 ≤ Δ by omega, show 1 ≤ Δ by omega]
    have : (2 * Δ + 1 : ℤ) ≤ s := by omega
    nlinarith
  · by_cases ha1 : a = 1
    · subst ha1
      have hm1 : m = Δ - 3 := by omega
      have hk1 : k = 2 := rfl
      have h1 : 2 * Δ - 7 - 1 = 2 * Δ - 8 := by omega
      have h2 : Δ - 2 - 1 = Δ - 3 := by omega
      rw [hm1, hk1, h1, h2]
      have hlt : (2 * Δ - 8) * (Δ - 3) < s ^ 2 := by
        zify [show 8 ≤ 2 * Δ by omega, show 3 ≤ Δ by omega]
        have : (2 * Δ + 1 : ℤ) ≤ s := by omega
        nlinarith
      calc (2 * Δ - 8) * (Δ - 3) ^ 2
          = (Δ - 3) * ((2 * Δ - 8) * (Δ - 3)) := by ring
        _ < (Δ - 3) * s ^ 2 := Nat.mul_lt_mul_of_pos_left hlt (by omega)
    · by_cases ha2 : a = 2
      · subst ha2; simp only [m, k]
        have hm2 : 2 * (Δ - 4 + 2) ≤ s := by omega
        have hpow3 : 2 ^ 3 * (Δ - 4 + 2) ^ 3 ≤ 1 ^ 3 * s ^ 3 :=
          pow_ratio_le_of_mul_le (by omega) (by omega) (by omega) (le_refl 3)
        simp only [one_pow, one_mul] at hpow3
        have hcoeff : 2 * Δ - 7 - 2 < 2 ^ 3 * (Δ - 3 - 2) := by omega
        have hm_pos : 0 < (Δ - 4 + 2) ^ 3 := Nat.pos_of_ne_zero (by positivity)
        calc (2 * Δ - 7 - 2) * (Δ - 4 + 2) ^ 3
            < (2 ^ 3 * (Δ - 3 - 2)) * (Δ - 4 + 2) ^ 3 := Nat.mul_lt_mul_of_pos_right hcoeff hm_pos
          _ = (Δ - 3 - 2) * (2 ^ 3 * (Δ - 4 + 2) ^ 3) := by ring
          _ ≤ (Δ - 3 - 2) * s ^ 3 := Nat.mul_le_mul_left _ hpow3
      · by_cases ha3 : a = 3
        · subst ha3; simp only [m, k]
          have hm3 : 2 * (Δ - 4 + 3) ≤ s := by omega
          have hpow4 : 2 ^ 4 * (Δ - 4 + 3) ^ 4 ≤ 1 ^ 4 * s ^ 4 :=
            pow_ratio_le_of_mul_le (by omega) (by omega) (by omega) (le_refl 4)
          simp only [one_pow, one_mul] at hpow4
          have hcoeff : 2 * Δ - 7 - 3 < 2 ^ 4 * (Δ - 4 - 3) := by omega
          have hm_pos : 0 < (Δ - 4 + 3) ^ 4 := Nat.pos_of_ne_zero (by positivity)
          calc (2 * Δ - 7 - 3) * (Δ - 4 + 3) ^ 4
              < (2 ^ 4 * (Δ - 4 - 3)) * (Δ - 4 + 3) ^ 4 := Nat.mul_lt_mul_of_pos_right hcoeff hm_pos
            _ = (Δ - 4 - 3) * (2 ^ 4 * (Δ - 4 + 3) ^ 4) := by ring
            _ ≤ (Δ - 4 - 3) * s ^ 4 := Nat.mul_le_mul_left _ hpow4
        · by_cases ha4 : a = 4
          · subst ha4; simp only [m, k]
            have hm4 : 2 * (Δ - 4 + 4) ≤ s := by omega
            have hpow5 : 2 ^ 5 * (Δ - 4 + 4) ^ 5 ≤ 1 ^ 5 * s ^ 5 :=
              pow_ratio_le_of_mul_le (by omega) (by omega) (by omega) (le_refl 5)
            simp only [one_pow, one_mul] at hpow5
            have hcoeff : 2 * Δ - 7 - 4 < 2 ^ 5 * (Δ - 5 - 4) := by omega
            have hm_pos : 0 < (Δ - 4 + 4) ^ 5 := Nat.pos_of_ne_zero (by positivity)
            calc (2 * Δ - 7 - 4) * (Δ - 4 + 4) ^ 5
                < (2 ^ 5 * (Δ - 5 - 4)) * (Δ - 4 + 4) ^ 5 := Nat.mul_lt_mul_of_pos_right hcoeff hm_pos
              _ = (Δ - 5 - 4) * (2 ^ 5 * (Δ - 4 + 4) ^ 5) := by ring
              _ ≤ (Δ - 5 - 4) * s ^ 5 := Nat.mul_le_mul_left _ hpow5
          · have ha5 : 5 ≤ a := by omega
            by_cases h3a : 3 * a ≤ Δ
            · have hm_le : 3 * m ≤ 2 * s := by omega
              have hpow6 : 3 ^ 6 * m ^ k ≤ 2 ^ 6 * s ^ k :=
                pow_ratio_le_of_mul_le (by omega) (by omega) hm_le (by omega : 6 ≤ k)
              have hcoeff : 2 ^ 6 * (2 * Δ - 7 - a) < 3 ^ 6 * (Δ - k - a) := by omega
              have hsk' : 0 < s ^ k := hsk_pos
              apply Nat.lt_of_mul_lt_mul_left (a := 3 ^ 6)
              calc 3 ^ 6 * ((2 * Δ - 7 - a) * m ^ k)
                  = (2 * Δ - 7 - a) * (3 ^ 6 * m ^ k) := by ring
                _ ≤ (2 * Δ - 7 - a) * (2 ^ 6 * s ^ k) := Nat.mul_le_mul_left _ hpow6
                _ = (2 ^ 6 * (2 * Δ - 7 - a)) * s ^ k := by ring
                _ < (3 ^ 6 * (Δ - k - a)) * s ^ k := Nat.mul_lt_mul_of_pos_right hcoeff hsk'
                _ = 3 ^ 6 * ((Δ - k - a) * s ^ k) := by ring
            · by_cases ha10 : a ≤ 10
              · have hm_le : 2 * m ≤ 1 * s := by omega
                have hpow6 : 2 ^ 6 * m ^ k ≤ 1 ^ 6 * s ^ k :=
                  pow_ratio_le_of_mul_le (by omega) (by omega) hm_le (by omega : 6 ≤ k)
                simp only [one_pow, one_mul] at hpow6
                have hcoeff : 2 * Δ - 7 - a < 2 ^ 6 * (Δ - k - a) := by omega
                have hm_pos : 0 < m ^ k := Nat.pos_of_ne_zero (by positivity)
                calc (2 * Δ - 7 - a) * m ^ k
                    < (2 ^ 6 * (Δ - k - a)) * m ^ k := Nat.mul_lt_mul_of_pos_right hcoeff hm_pos
                  _ = (Δ - k - a) * (2 ^ 6 * m ^ k) := by ring
                  _ ≤ (Δ - k - a) * s ^ k := Nat.mul_le_mul_left _ hpow6
              · have hm_le : 4 * m ≤ 3 * s := by omega
                have hpowk : 4 ^ k * m ^ k ≤ 3 ^ k * s ^ k := by
                  rw [← mul_pow, ← mul_pow]; exact Nat.pow_le_pow_left hm_le k
                have hk11 : 11 ≤ k := by omega
                have h2k := two_mul_pow3_lt_pow4 k hk11
                have hcoeff : (2 * Δ - 7 - a) * 3 ^ k < (Δ - k - a) * 4 ^ k := by
                  have h1 : 2 * Δ - 7 - a ≤ 6 * k := by omega
                  have h2 : 3 ≤ Δ - k - a := by omega
                  calc (2 * Δ - 7 - a) * 3 ^ k
                      ≤ 6 * k * 3 ^ k := Nat.mul_le_mul_right _ h1
                    _ = 3 * (2 * k * 3 ^ k) := by ring
                    _ < 3 * 4 ^ k := Nat.mul_lt_mul_of_pos_left h2k (by omega)
                    _ ≤ (Δ - k - a) * 4 ^ k := Nat.mul_le_mul_right _ h2
                apply Nat.lt_of_mul_lt_mul_left (a := 4 ^ k)
                calc 4 ^ k * ((2 * Δ - 7 - a) * m ^ k)
                    = (2 * Δ - 7 - a) * (4 ^ k * m ^ k) := by ring
                  _ ≤ (2 * Δ - 7 - a) * (3 ^ k * s ^ k) := Nat.mul_le_mul_left _ hpowk
                  _ = ((2 * Δ - 7 - a) * 3 ^ k) * s ^ k := by ring
                  _ < ((Δ - k - a) * 4 ^ k) * s ^ k := Nat.mul_lt_mul_of_pos_right hcoeff hsk_pos
                  _ = 4 ^ k * ((Δ - k - a) * s ^ k) := by ring

/-- **BMSV Theorem 5 instantiated on `JoinK1 G`** whenever `δ(G) ≥ s`, `n ≤ 3s + 2`, and `JoinK1 G` is 1-tough. -/
theorem joinK1_dom_bmsv (G : SimpleGraph V) [DecidableRel G.Adj]
    {s : ℕ} (hmin : ∀ v : V, s ≤ G.degree v)
    (hn : Fintype.card V ≤ 3 * s + 2)
    (htough : IsOneTough (JoinK1 G)) :
    ∀ (ℓ : ℕ), (∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec (JoinK1 G) ℓ')) →
      ∀ C₀ : CycleVec (JoinK1 G) ℓ, ∀ x ∉ C₀.verts, ∀ y ∉ C₀.verts, ¬ (JoinK1 G).Adj x y := by
  intro ℓ hmax C₀ x hx y hy
  have hcard_opt : Fintype.card (Option V) = Fintype.card V + 1 := Fintype.card_option
  have hsigma3 : ∀ a b c : Option V, a ≠ b → a ≠ c → b ≠ c →
      ¬ (JoinK1 G).Adj a b → ¬ (JoinK1 G).Adj a c → ¬ (JoinK1 G).Adj b c →
      Fintype.card (Option V) ≤ (JoinK1 G).degree a + (JoinK1 G).degree b + (JoinK1 G).degree c := by
    intro a b c hab hac hbc h1 h2 h3
    have := joinK1_sigma3_ge G hmin h1 h2 h3 hab hac hbc
    omega
  exact bmsv_theorem5 (JoinK1 G) htough hsigma3 C₀ hmax x y hx hy

/-- **Unconditional Closure of `δ ≥ s ≥ 5`, `n ≤ 2s + 5`, `Ls < 2s` (0 sorry!)** —
discharging `hdom_bmsv` in `HoaClosure.isTraceable_of_minDeg_le_2s5` via `bmsv_theorem5`. -/
theorem isTraceable_of_minDeg_le_2s5_uncond [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) {s : ℕ} (hs : 5 ≤ s)
    (hmin : ∀ v : V, s ≤ G.degree v)
    (hn : Fintype.card V ≤ 2 * s + 5)
    (hLs : Ls G < 2 * (s : ℝ)) :
    IsTraceable G := by
  have htough : IsOneTough (JoinK1 G) :=
    joinK1_isOneTough_of_ls_lt_two_s G hConn hs hmin (by omega) hLs
  exact isTraceable_of_minDeg_le_2s5 G hConn hs hmin hn hLs (joinK1_dom_bmsv G hmin (by omega) htough)

/-- **Theorem A for ALL `s ≥ 86` (0 sorry, 0 custom axioms!)**:
If `G` is connected on `V` (`[Nontrivial V]`), `86 ≤ s`, `∀ v, s ≤ G.degree v`,
and `Ls G < 2 * s`, then `IsTraceable G`. -/
theorem theoremA_s_ge_86 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) {s : ℕ} (hs : 86 ≤ s)
    (hmin : ∀ v : V, s ≤ G.degree v)
    (hLs : Ls G < 2 * (s : ℝ)) :
    IsTraceable G := by
  by_cases hn_lo : Fintype.card V ≤ 2 * s + 5
  · exact isTraceable_of_minDeg_le_2s5_uncond G hConn (by omega) hmin hn_lo hLs
  · by_cases hn_hi : 5 * s ≤ 2 * Fintype.card V
    · exfalso
      have hge := alon_ls_ge_two_s_of_minDeg_ge86_half G hConn hs hmin hn_hi
      linarith
    · by_contra hnot_tr
      set Δ := Fintype.card V - 2 * s
      have hn_eq : Fintype.card V = 2 * s + Δ := by omega
      have hΔ_ge6 : 6 ≤ Δ := by omega
      have h2Δ : 2 * Δ < s := by omega
      have htough : IsOneTough (JoinK1 G) :=
        joinK1_isOneTough_of_ls_lt_two_s G hConn (by omega) hmin (by omega) hLs
      obtain ⟨W, S_W, hWne, hWSW_disj, hW_nbr, hW_card, hS_bound⟩ :=
        joinK1_hoa_window_extract G hConn (by omega : Δ ≤ s + 2) hmin hn_eq htough hnot_tr
          (joinK1_dom_bmsv G hmin (by omega) htough)
      have ⟨w₀, hw₀⟩ := hWne
      have hs_le_SW : s ≤ S_W.card := by
        have h1 := hmin w₀
        rw [← G.card_neighborFinset_eq_degree] at h1
        exact le_trans h1 (Finset.card_le_card (hW_nbr w₀ hw₀))
      have ha_bound : 2 * (S_W.card - s) ≤ Δ - 4 := by omega
      obtain ⟨hwin, hu_lo, hu_hi, hbinom⟩ :=
        hoa_e_cancel_binom_s_ge_86 hs hΔ_ge6 h2Δ ha_bound
      have h2s_le : (2 * s : ℝ) ≤ Ls G :=
        hoa_e_cancellation_ls_ge_two_s G hConn (by omega) hΔ_ge6 hmin hn_eq W S_W hWne
          hWSW_disj hW_nbr hW_card hwin ⟨S_W.card - s + 1, hu_lo, hu_hi, hbinom⟩
      linarith

end WOWII190
