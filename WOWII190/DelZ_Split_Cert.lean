import WOWII190.DelZ_Absorption
import WOWII190.DelZ_S11to18_Prep

/-!
# `DelZ_Split_Cert.lean` — machine-checked split certificates (0 sorry)

Module **A** of the split of `DelZ_Absorption_Split`.

## Why `s ∈ {14, 16, 17, 18}` and not `13 ≤ s ≤ 18`

With the **true** Branch-1 Case-1 budget the required inequality is

  `(2Δ - 3 - a) * C(Δ + q - 3, u) < (Δ - u - a) * C(s, u)`   (`a+1 ≤ u ≤ Δ-a-1`),

because `D.card = u + 1` and `R.card ≤ 1 + (a - 1) + RT.card` give
`D.card + R.card ≤ Δ ⟺ RT.card < Δ - u - a` (the `insert z` contributes the extra `1`).

Exact integer search (`_w/out/R34_190/scan_true_rhs.py`) shows this holds for
`s ∈ {14, 16, 17, 18}` (all `Δ ≤ cap1118 s`, all `a`) and **fails** at
`s = 13, Δ = 9, a = 3` and `s = 15, Δ = 10, a = 4`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Branch 1** (`∃ b1 ∈ W, ¬ G.Adj z b1`, forcing `1 ≤ a`): `q`-compressed certificate
(`dmax = Δ + q - 3`) with the true budget `(Δ - u - a)`. -/
private def checkSplit_C1 (s Δ a : ℕ) : Bool :=
  (List.range' 1 (a + 1)).any fun q =>
    (decide (q = a + 1) ||
      decide ((s + Δ - a - 1) * Nat.choose (a - 1) (q - 1) <
        Nat.choose (s - 1) (q - 1))) &&
    (List.range' (a + 1) (Δ - 2 * a - 1)).any fun u =>
      decide ((2 * Δ - 3 - a) * Nat.choose (Δ + q - 3) u <
        (Δ - u - a) * Nat.choose s u)

/-- **Branch 2** (`∀ b ∈ W, G.Adj z b`): `dmax = Δ - 1`, two legal Case-1 variants. -/
private def checkSplit_C2 (s Δ a : ℕ) : Bool :=
  (List.range' (a + 1) (Δ - 2 * a - 1)).any (fun u =>
      decide ((2 * Δ - 3 - a) * Nat.choose (Δ - 1) u <
        (Δ - u - a) * Nat.choose (s - 1) u)) ||
    (List.range' 1 (Δ - a - 2)).any (fun u =>
      decide ((2 * Δ - 3 - a) * Nat.choose (Δ - 1) u <
        (Δ - u - a - 1) * Nat.choose (s - 1) u))

/-- Branch-1-only sweep over the four admissible `s`. Unmixed (no `&&`/`||`). -/
private def checkSplit13to18_1 : Bool :=
  ([14, 16, 17, 18]).all fun s =>
    (List.range' 5 (cap1118 s - 4)).all fun Δ =>
      (List.range' 1 ((Δ - 2) / 2)).all fun a => checkSplit_C1 s Δ a

/-- Branch-2-only sweep (`13 ≤ s ≤ 18`, unchanged). -/
private def checkSplit13to18_2 : Bool :=
  (List.range' 13 6).all fun s =>
    (List.range' 5 (cap1118 s - 4)).all fun Δ =>
      (List.range ((Δ - 2) / 2 + 1)).all fun a => checkSplit_C2 s Δ a

/-- Combined sweep over the four admissible `s`. -/
private def checkSplit13to18 : Bool :=
  ([14, 16, 17, 18]).all fun s =>
    (List.range' 5 (cap1118 s - 4)).all fun Δ =>
      (List.range ((Δ - 2) / 2 + 1)).all fun a =>
        (decide (a = 0) || checkSplit_C1 s Δ a) && checkSplit_C2 s Δ a

lemma checkSplit13to18_1_eq_true : checkSplit13to18_1 = true := by decide

lemma checkSplit13to18_2_eq_true : checkSplit13to18_2 = true := by decide

lemma checkSplit13to18_eq_true : checkSplit13to18 = true := by decide

/-- **Branch 1 certificate** for `s = 14` or `16 ≤ s ≤ 18`, `Δ ≤ cap1118 s`, `1 ≤ a`. -/
lemma split13to18_cert1 {s Δ a : ℕ}
    (hsN : s = 14 ∨ (16 ≤ s ∧ s ≤ 18)) (hΔ5 : 5 ≤ Δ) (hΔcap : Δ ≤ cap1118 s)
    (ha : 2 * a + 2 ≤ Δ) (ha1 : 1 ≤ a) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ a + 1 ∧
      (q ≤ a → (s + Δ - a - 1) * Nat.choose (a - 1) (q - 1) <
        Nat.choose (s - 1) (q - 1)) ∧
      ∃ u : ℕ, a + 1 ≤ u ∧ u ≤ Δ - a - 1 ∧
        (2 * Δ - 3 - a) * Nat.choose (Δ + q - 3) u <
          (Δ - u - a) * Nat.choose s u := by
  have h := checkSplit13to18_1_eq_true
  simp only [checkSplit13to18_1, checkSplit_C1, List.all_eq_true, List.any_eq_true,
    List.mem_cons, List.not_mem_nil, List.mem_range'_1, List.mem_range,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  have hmem : s = 14 ∨ s = 16 ∨ s = 17 ∨ s = 18 ∨ False := by
    rcases hsN with rfl | ⟨h16, h18⟩
    · simp
    · have h3 : s = 16 ∨ s = 17 ∨ s = 18 := by omega
      rcases h3 with rfl | rfl | rfl <;> simp
  obtain ⟨q, hq⟩ := h s hmem Δ ⟨hΔ5, by omega⟩ a ⟨ha1, by omega⟩
  obtain ⟨hqA, hqB⟩ := hq
  obtain ⟨hq1, hq2⟩ := hqA
  obtain ⟨hqp, hexu⟩ := hqB
  obtain ⟨u, huC⟩ := hexu
  obtain ⟨huB, hu⟩ := huC
  obtain ⟨hu1, hu2⟩ := huB
  refine ⟨q, hq1, by omega, ?_, u, hu1, by omega, hu⟩
  intro hqa
  rcases hqp with hqe | hineq
  · omega
  · exact hineq

/-- **Branch 2 certificate** for `13 ≤ s ≤ 18`, `Δ ≤ cap1118 s` (unchanged). -/
lemma split13to18_cert2 {s Δ a : ℕ}
    (hs13 : 13 ≤ s) (hs18 : s ≤ 18) (hΔ5 : 5 ≤ Δ) (hΔcap : Δ ≤ cap1118 s)
    (ha : 2 * a + 2 ≤ Δ) :
    (∃ u : ℕ, a + 1 ≤ u ∧ u ≤ Δ - a - 1 ∧
        (2 * Δ - 3 - a) * Nat.choose (Δ - 1) u <
          (Δ - u - a) * Nat.choose (s - 1) u) ∨
      ∃ u : ℕ, 1 ≤ u ∧ u ≤ Δ - a - 2 ∧
        (2 * Δ - 3 - a) * Nat.choose (Δ - 1) u <
          (Δ - u - a - 1) * Nat.choose (s - 1) u := by
  have h := checkSplit13to18_2_eq_true
  simp only [checkSplit13to18_2, checkSplit_C2, List.all_eq_true, List.any_eq_true,
    List.mem_range'_1, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at h
  have h2 := h s ⟨hs13, by omega⟩ Δ ⟨hΔ5, by omega⟩ a (by omega)
  rcases h2 with (⟨u, humem, hu⟩ | ⟨u, humem, hu⟩)
  · exact Or.inl ⟨u, by omega, by omega, hu⟩
  · exact Or.inr ⟨u, by omega, by omega, hu⟩

end WOWII190
