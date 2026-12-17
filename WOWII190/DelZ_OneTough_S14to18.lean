import WOWII190.DelZ_OneTough
import WOWII190.DelZ_S11to18_Prep

/-!
# `DelZ_OneTough_S14to18.lean` — 1-tough reduction for `14 ≤ s ≤ 18`, `Δ ≤ cap1118 s`

Layer 1 (this file): the relaxed inequality certificates that the `s ≥ 19` machinery
uses with `dCapDelZ s`.  Everything here is a finite `decide` certificate over
`14 ≤ s ≤ 18` and `5 ≤ Δ ≤ cap1118 s` — self-contained, no edits to the green
`DelZ_OneTough_Part1/2/3` / `DelZ_OneTough_K1` files.

Layer 2 (next pass): in-place relaxation of `delZ_k_mid_absurd`, `delZ_k_a0_close`,
`delZ_k_ge_s_close`, `delZ_k1_close` (and the `k1_cds_*` helpers) from
`19 ≤ s` / `Δ ≤ dCapDelZ s` to `14 ≤ s ≤ 18` / `Δ ≤ cap1118 s`, then the final
`delZ_oneTough_of_s14to18` assembly.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `cap1118 s ≤ s - 4` for `14 ≤ s ≤ 18` (replaces `dCapDelZ_le_sub_four`). -/
lemma cap1118_le_sub_four {s : ℕ} (hs14 : 14 ≤ s) (hs18 : s ≤ 18) : cap1118 s ≤ s - 4 := by
  interval_cases s <;> simp only [cap1118] <;> norm_num

/-- `cap1118 s ≤ s - 2` for `14 ≤ s ≤ 18` (replaces `dCapDelZ_le_s_sub_two`). -/
lemma cap1118_le_s_sub_two {s : ℕ} (hs14 : 14 ≤ s) (hs18 : s ≤ 18) : cap1118 s ≤ s - 2 := by
  interval_cases s <;> simp only [cap1118] <;> norm_num

/-- Relaxed `ineq_I2` for `s ∈ {17, 18}`, `Δ ≤ cap1118 s`. -/
lemma ineq_I2_1118 {s Δ : ℕ} (hs17 : 17 ≤ s) (hs18 : s ≤ 18) (hΔ5 : 5 ≤ Δ) (hΔ : Δ ≤ cap1118 s) :
    2 * Δ * (Δ * (Δ - 1)) < (Δ - 2) * ((s - 1) * (s - 2)) := by
  have hcheck : ∀ s ∈ List.range' 17 2, ∀ Δ ∈ List.range' 5 (cap1118 s - 4),
      2 * Δ * (Δ * (Δ - 1)) < (Δ - 2) * ((s - 1) * (s - 2)) := by decide
  exact hcheck s (List.mem_range'.mpr ⟨s - 17, by omega, by omega⟩)
    Δ (List.mem_range'.mpr ⟨Δ - 5, by omega, by omega⟩)

/-- Relaxed `ineq_I3` for `s ∈ [14,18]`, `2a ≤ cap1118 s`. -/
lemma ineq_I3_1118 {s a : ℕ} (hs14 : 14 ≤ s) (hs18 : s ≤ 18) (ha3 : 3 ≤ a) (hΔ : 2 * a ≤ cap1118 s) :
    (s + a) * (a * (a - 1)) < (a - 2) * (s * (s - 1)) := by
  have hcheck : ∀ s ∈ List.range' 14 5, ∀ a ∈ List.range' 3 (cap1118 s / 2 - 2),
      (s + a) * (a * (a - 1)) < (a - 2) * (s * (s - 1)) := by decide
  exact hcheck s (List.mem_range'.mpr ⟨s - 14, by omega, by omega⟩)
    a (List.mem_range'.mpr ⟨a - 3, by omega, by omega⟩)

/-- Relaxed `ineq_I5` for `s ∈ [14,18]`, `2a + 1 ≤ cap1118 s`. -/
lemma ineq_I5_1118 {s a : ℕ} (hs15 : 15 ≤ s) (hs18 : s ≤ 18) (ha3 : 3 ≤ a) (hΔ : 2 * a + 1 ≤ cap1118 s) :
    (s + a - 2) * a < (s - 2 * a - 2) * (s - 1) := by
  have hcheck : ∀ s ∈ List.range' 15 4, ∀ a ∈ List.range' 3 ((cap1118 s - 1) / 2 - 2),
      (s + a - 2) * a < (s - 2 * a - 2) * (s - 1) := by decide
  exact hcheck s (List.mem_range'.mpr ⟨s - 15, by omega, by omega⟩)
    a (List.mem_range'.mpr ⟨a - 3, by omega, by omega⟩)

/-- Relaxed `ineq_I6` (K1) for `s ∈ [14,18]`, `Δ ≤ cap1118 s`. -/
lemma ineq_I6_1118 {s Δ a1 a2 : ℕ} (hs14 : 14 ≤ s) (hs18 : s ≤ 18)
    (hΔ5 : 5 ≤ Δ) (hΔ : Δ ≤ cap1118 s) (hsum : a1 + a2 = Δ - 2) :
    (a1 + 1) * (a1 - 1) / (s - 2) + (a2 + 1) * (a2 - 1) / (s - 1) ≤ Δ - 4 := by
  have hcap := cap1118_le_sub_four hs14 hs18
  set m1 := (a1 + 1) * (a1 - 1) / (s - 2)
  set m2 := (a2 + 1) * (a2 - 1) / (s - 1)
  have hm1 : m1 * (s - 2) ≤ (a1 + 1) * (a1 - 1) := Nat.div_mul_le_self _ _
  have hm2 : m2 * (s - 2) ≤ (a2 + 1) * (a2 - 1) :=
    le_trans (Nat.mul_le_mul_left m2 (by omega)) (Nat.div_mul_le_self _ _)
  have h1 : (a1 + 1) * (a1 - 1) ≤ a1 * a1 := by
    cases a1 with
    | zero => simp
    | succ n => simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]; nlinarith
  have h2 : (a2 + 1) * (a2 - 1) ≤ a2 * a2 := by
    cases a2 with
    | zero => simp
    | succ n => simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]; nlinarith
  have h3 : a1 * a1 + a2 * a2 ≤ (Δ - 2) * (Δ - 2) := by
    have : (a1 + a2) * (a1 + a2) = (Δ - 2) * (Δ - 2) := by rw [hsum]
    nlinarith only [this]
  have h4 : (Δ - 2) * (Δ - 2) < (Δ - 3) * (s - 2) := by
    have hΔle : Δ ≤ s - 4 := le_trans hΔ hcap
    have hS : Δ + 2 ≤ s - 2 := by omega
    have hmid : (Δ - 2) * (Δ - 2) < (Δ - 3) * (Δ + 2) := by
      obtain ⟨e, rfl⟩ : ∃ e, Δ = e + 5 := ⟨Δ - 5, by omega⟩
      rw [show e + 5 - 2 = e + 3 by omega, show e + 5 - 3 = e + 2 by omega,
          show e + 5 + 2 = e + 7 by omega]
      nlinarith
    exact lt_of_lt_of_le hmid (Nat.mul_le_mul_left _ hS)
  by_contra hge
  have hadd : (m1 + m2) * (s - 2) = m1 * (s - 2) + m2 * (s - 2) := Nat.add_mul m1 m2 (s - 2)
  have h5 : (Δ - 3) * (s - 2) ≤ (m1 + m2) * (s - 2) := Nat.mul_le_mul_right _ (by omega)
  have h6 : m1 * (s - 2) + m2 * (s - 2) ≤ a1 * a1 + a2 * a2 := by
    have hA : m1 * (s - 2) ≤ a1 * a1 := le_trans hm1 h1
    have hB : m2 * (s - 2) ≤ a2 * a2 := le_trans hm2 h2
    omega
  have hB2 : (Δ - 3) * (s - 2) ≤ a1 * a1 + a2 * a2 :=
    le_trans h5 (le_trans (le_of_eq hadd) h6)
  have h7 : (Δ - 2) * (Δ - 2) < a1 * a1 + a2 * a2 := lt_of_lt_of_le h4 hB2
  omega

/-- Relaxed `ineq_I7b` (K1) for `s ∈ [14,18]`, `Δ ≤ cap1118 s`. -/
lemma ineq_I7b_1118 {s Δ a1 d1 : ℕ} (hs17 : 17 ≤ s) (hs18 : s ≤ 18)
    (hΔ : Δ ≤ cap1118 s) (ha4 : 4 ≤ a1) (ha_hi : a1 ≤ Δ - 5)
    (hd1 : s - 1 ≤ 2 * d1) (hd1_le : d1 ≤ s + a1) :
    (s + a1 - d1) * ((a1 - 1) * (a1 - 2) * (a1 - 3)) <
      (a1 - 2) * (d1 * (d1 - 1) * (d1 - 2)) := by
  have hcheck : ∀ s ∈ List.range' 17 2, ∀ Δ ∈ List.range' 5 (cap1118 s - 4),
      ∀ a1 ∈ List.range' 4 (Δ - 8), ∀ d1 ∈ List.range' (s / 2) (s + a1 - s / 2 + 1),
      (s + a1 - d1) * ((a1 - 1) * (a1 - 2) * (a1 - 3)) <
        (a1 - 2) * (d1 * (d1 - 1) * (d1 - 2)) := by decide
  exact hcheck s (List.mem_range'.mpr ⟨s - 17, by omega, by omega⟩)
    Δ (List.mem_range'.mpr ⟨Δ - 5, by omega, by omega⟩)
    a1 (List.mem_range'.mpr ⟨a1 - 4, by omega, by omega⟩)
    d1 (List.mem_range'.mpr ⟨d1 - s / 2, by omega, by omega⟩)

end WOWII190
