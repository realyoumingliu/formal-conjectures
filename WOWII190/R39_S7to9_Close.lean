import WOWII190.R39_Seed_Helpers
import WOWII190.R39_JoinK1_DzGeS2
import WOWII190.Theorem_S789_Mid

/-!
# `R39_S7to9_Close.lean` — Unconditional `Δ = s - 1` Closure for `s = 7, 8, 9` (0 sorry)

Closes ALL three `Δ = s - 1, α ≥ 3` cells (`(7, 20)`, `(8, 23)`, `(9, 26)`) unconditionally:
- `s = 7, n = 20`: `G.degree z < 7 ⇒ |L_7| ≤ 6 ≤ 7`, closed by `R39_Seed_Helpers.delZ_s_sub1_close_le7`.
- `s = 8, n = 23`: `G.degree z < 8 ⇒ |L_8| ≤ 7`, closed by `R39_Seed_Helpers.delZ_s_sub1_close_le7`.
- `s = 9, n = 26`: splits `G.degree z ≤ 7` (`delZ_s_sub1_close_le7`) vs `G.degree z = 8`
  (`R39_JoinK1_DzGeS2.delZ_joinK1_dz_eq_s_sub1`).

Shrinks residuals to:
- `conjecture190_s7_except_1tough_21_22`: only `n = 21` or `(n = 22 ∧ ∀ v₀ ~ z, deg v₀ = 7)`.
- `conjecture190_s8_except_1tough_24_25`: only `n = 24` or `(n = 25 ∧ ∀ v₀ ~ z, deg v₀ = 8)`.
- `conjecture190_s9_except_1tough_27`: only `n = 27`.

0 sorry, 0 custom axioms, no `native_decide`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma card_Ls_le_deg_z (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) (s : ℕ) :
    (Finset.univ.filter (fun v : V => v ≠ z ∧ G.Adj z v ∧ G.degree v = s)).card ≤ G.degree z := by
  have hsub : Finset.univ.filter (fun v : V => v ≠ z ∧ G.Adj z v ∧ G.degree v = s) ⊆ G.neighborFinset z :=
    fun v hv => (G.mem_neighborFinset z v).mpr (Finset.mem_filter.mp hv).2.2.1
  have hc := Finset.card_le_card hsub
  rwa [G.card_neighborFinset_eq_degree] at hc

/-- **Unconditional `1`-tough `s = 7, n = 20` (`Δ = 6`) closure** (0 sorry). -/
theorem delZ_s7_n20_oneTough_uncond [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 7 ≤ G.degree v)
    (hdz : G.degree z < 7) (hn20 : Fintype.card V = 20)
    (htough : IsOneTough (G.induce {v : V | v ≠ z}))
    (hLs : Ls G < 2 * (7 : ℝ)) : IsTraceable G :=
  delZ_s_sub1_close_le7 G hConn z (s := 7) (by omega) (by omega) hrest hn20 htough hLs
    ((card_Ls_le_deg_z G z 7).trans (by omega))

/-- **Unconditional `1`-tough `s = 8, n = 23` (`Δ = 7`) closure** (0 sorry). -/
theorem delZ_s8_n23_oneTough_uncond [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 8 ≤ G.degree v)
    (hdz : G.degree z < 8) (hn23 : Fintype.card V = 23)
    (htough : IsOneTough (G.induce {v : V | v ≠ z}))
    (hLs : Ls G < 2 * (8 : ℝ)) : IsTraceable G :=
  delZ_s_sub1_close_le7 G hConn z (s := 8) (by omega) (by omega) hrest hn23 htough hLs
    ((card_Ls_le_deg_z G z 8).trans (by omega))

/-- **Unconditional `1`-tough `s = 9, n = 26` (`Δ = 8`) closure** (0 sorry). -/
theorem delZ_s9_n26_oneTough_uncond [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 9 ≤ G.degree v)
    (hdz : G.degree z < 9) (hn26 : Fintype.card V = 26)
    (htough : IsOneTough (G.induce {v : V | v ≠ z}))
    (hLs : Ls G < 2 * (9 : ℝ)) : IsTraceable G := by
  by_cases hdz7 : G.degree z ≤ 7
  · exact delZ_s_sub1_close_le7 G hConn z (s := 9) (by omega) (by omega) hrest hn26 htough hLs
      ((card_Ls_le_deg_z G z 9).trans hdz7)
  · exact delZ_joinK1_dz_eq_s_sub1 G hConn z (s := 9) (Or.inl rfl) hrest (by omega) hn26 htough hLs

/-- **WOWII #190 for `s = 7`**, closed outside `1`-tough `(n = 21 ∨ (n = 22 ∧ ∀ v₀ ~ z, deg v₀ = 7))` (0 sorry). -/
theorem conjecture190_s7_except_1tough_21_22 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hs7 : secondSmallestDegree G = 7)
    (hG : (Ls G + 1) / 2 ≤ (secondSmallestDegree G : ℝ))
    (hnot : ¬ ∃ z : V, G.degree z < 7 ∧ (∀ v : V, v ≠ z → 7 ≤ G.degree v) ∧
      IsOneTough (G.induce {v : V | v ≠ z}) ∧
      (Fintype.card V = 21 ∨ (Fintype.card V = 22 ∧ ∀ v₀ : V, G.Adj z v₀ → G.degree v₀ = 7))) :
    IsTraceable G := by
  by_cases hT : IsTraceable G
  · exact hT
  · have hLs : Ls G < 2 * (7 : ℝ) := by rw [hs7] at hG; norm_num at hG; linarith
    refine conjecture190_s7_except_1tough_20to22 G hConn hs7 hG ?_
    rintro ⟨z, hdz, hrest, htough, ⟨hn20, _⟩ | hn2122⟩
    · exact hT (delZ_s7_n20_oneTough_uncond G hConn z hrest hdz hn20 htough hLs)
    · exact hnot ⟨z, hdz, hrest, htough, hn2122⟩

/-- **WOWII #190 for `s = 8`**, closed outside `1`-tough `(n = 24 ∨ (n = 25 ∧ ∀ v₀ ~ z, deg v₀ = 8))` (0 sorry). -/
theorem conjecture190_s8_except_1tough_24_25 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hs8 : secondSmallestDegree G = 8)
    (hG : (Ls G + 1) / 2 ≤ (secondSmallestDegree G : ℝ))
    (hnot : ¬ ∃ z : V, G.degree z < 8 ∧ (∀ v : V, v ≠ z → 8 ≤ G.degree v) ∧
      IsOneTough (G.induce {v : V | v ≠ z}) ∧
      (Fintype.card V = 24 ∨ (Fintype.card V = 25 ∧ ∀ v₀ : V, G.Adj z v₀ → G.degree v₀ = 8))) :
    IsTraceable G := by
  by_cases hT : IsTraceable G
  · exact hT
  · have hLs : Ls G < 2 * (8 : ℝ) := by rw [hs8] at hG; norm_num at hG; linarith
    refine conjecture190_s8_except_1tough_23to25 G hConn hs8 hG ?_
    rintro ⟨z, hdz, hrest, htough, ⟨hn23, _⟩ | hn2425⟩
    · exact hT (delZ_s8_n23_oneTough_uncond G hConn z hrest hdz hn23 htough hLs)
    · exact hnot ⟨z, hdz, hrest, htough, hn2425⟩

/-- **WOWII #190 for `s = 9`**, closed outside `1`-tough `n = 27` (0 sorry). -/
theorem conjecture190_s9_except_1tough_27 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hs9 : secondSmallestDegree G = 9)
    (hG : (Ls G + 1) / 2 ≤ (secondSmallestDegree G : ℝ))
    (hnot : ¬ ∃ z : V, G.degree z < 9 ∧ (∀ v : V, v ≠ z → 9 ≤ G.degree v) ∧
      IsOneTough (G.induce {v : V | v ≠ z}) ∧ Fintype.card V = 27) :
    IsTraceable G := by
  by_cases hT : IsTraceable G
  · exact hT
  · have hLs : Ls G < 2 * (9 : ℝ) := by rw [hs9] at hG; norm_num at hG; linarith
    refine conjecture190_s9_except_1tough_26to27 G hConn hs9 hG ?_
    rintro ⟨z, hdz, hrest, htough, ⟨hn26, _⟩ | hn27⟩
    · exact hT (delZ_s9_n26_oneTough_uncond G hConn z hrest hdz hn26 htough hLs)
    · exact hnot ⟨z, hdz, hrest, htough, hn27⟩

#print axioms WOWII190.delZ_s7_n20_oneTough_uncond
#print axioms WOWII190.delZ_s8_n23_oneTough_uncond
#print axioms WOWII190.delZ_s9_n26_oneTough_uncond
#print axioms WOWII190.conjecture190_s7_except_1tough_21_22
#print axioms WOWII190.conjecture190_s8_except_1tough_24_25
#print axioms WOWII190.conjecture190_s9_except_1tough_27

end WOWII190
