import WOWII190.Theorem_S789_Pre
import WOWII190.DelZ_OneTough_LargeD_S7to9
import WOWII190.DeadLeafPlus2_Rooted

/-!
# `Theorem_S789_Mid.lean` — Updated Assembled Regimes for `s = 7, 8, 9` (0 sorry)

Upgrades `Theorem_S789_Pre.lean` using:
- `DelZ_OneTough_LargeD_S7to9.delZ_nonOneTough_largeD_s7to9`: closes all remaining non-1-tough
  `(s, Δ)` cells `(7, 7), (7, 8), (8, 8), (8, 9), (9, 9)`, yielding unconditional non-1-tough
  closures for ALL `n ≥ 2s + 1`:
  * `delZ_close_s7_nonOneTough` (`n ≥ 15`)
  * `delZ_close_s8_nonOneTough` (`n ≥ 17`)
  * `delZ_close_s9_nonOneTough` (`n ≥ 19`)
- `DeadLeafPlus2_Rooted.deadLeaf_ls_ge_14_of_delZ_deg8_22` and `deadLeaf_ls_ge_16_of_delZ_deg9_25`:
  closes `(s = 7, n = 22)` and `(s = 8, n = 25)` whenever `z` has any neighbor of degree `≥ s + 1`.
- Updated residual theorems:
  * `conjecture190_s7_except_1tough_20to22`
  * `conjecture190_s8_except_1tough_23to25`
  * `conjecture190_s9_except_1tough_26to27`
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Independent triple in `L_s(G, z) = {v ≠ z | z ~ v ∧ deg_G(v) = s}`, i.e., `α(G'[L_s]) ≥ 3`. -/
def HasIndepTripleL (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ) (z : V) : Prop :=
  ∃ x y w : V, x ≠ z ∧ y ≠ z ∧ w ≠ z ∧
    x ≠ y ∧ x ≠ w ∧ y ≠ w ∧
    G.Adj z x ∧ G.Adj z y ∧ G.Adj z w ∧
    G.degree x = s ∧ G.degree y = s ∧ G.degree w = s ∧
    ¬ G.Adj x y ∧ ¬ G.Adj x w ∧ ¬ G.Adj y w

/-! ### Section 1: Unconditional Non-1-Tough Closures for ALL `n ≥ 2s + 1` (`s = 7, 8, 9`) -/

/-- **Unconditional non-1-tough closure for `s = 7, δ(G) < 7`, ALL `n ≥ 15` (0 sorry).** -/
theorem delZ_close_s7_nonOneTough [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 7 ≤ G.degree v)
    (hdz : G.degree z < 7) (hn15 : 15 ≤ Fintype.card V)
    (hLs : Ls G < 2 * (7 : ℝ))
    (hnotTough : ¬ IsOneTough (G.induce {v : V | v ≠ z})) :
    IsTraceable G := by
  by_cases hn18 : Fintype.card V ≤ 18
  · exact delZ_close_2s1_to_2s4_uncond_s7 G hConn z (s := 7) (by omega) hrest hdz
      (by omega) hn18 (by norm_num at hLs ⊢; linarith)
  · by_cases hn20 : Fintype.card V ≤ 20
    · exact delZ_close_s789_of_sigma3 G hConn z (s := 7) (by omega) (by omega) hrest hdz
        (by omega) (by omega) hLs (Or.inr (Or.inl hnotTough))
    · by_cases hn22 : Fintype.card V ≤ 22
      · have hΔ : Fintype.card V = 2 * 7 + 7 ∨ Fintype.card V = 2 * 7 + 8 := by omega
        rcases hΔ with hn21 | hn22'
        · exact delZ_nonOneTough_largeD_s7to9 G hConn z (s := 7) (Δ := 7)
            (Or.inl ⟨rfl, Or.inl rfl⟩) hn21 hrest hdz hLs hnotTough
        · exact delZ_nonOneTough_largeD_s7to9 G hConn z (s := 7) (Δ := 8)
            (Or.inl ⟨rfl, Or.inr rfl⟩) hn22' hrest hdz hLs hnotTough
      · exfalso
        have h14 := deadLeaf_ls_ge_14_of_delZ_seven_23 G hConn z hrest (by omega)
        norm_num at hLs; linarith

/-- **Unconditional non-1-tough closure for `s = 8, δ(G) < 8`, ALL `n ≥ 17` (0 sorry).** -/
theorem delZ_close_s8_nonOneTough [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 8 ≤ G.degree v)
    (hdz : G.degree z < 8) (hn17 : 17 ≤ Fintype.card V)
    (hLs : Ls G < 2 * (8 : ℝ))
    (hnotTough : ¬ IsOneTough (G.induce {v : V | v ≠ z})) :
    IsTraceable G := by
  by_cases hn20 : Fintype.card V ≤ 20
  · exact delZ_close_2s1_to_2s4_uncond_s89 G hConn z (s := 8) (by omega) hrest hdz
      (by omega) hn20 (by norm_num at hLs ⊢; linarith)
  · by_cases hn23 : Fintype.card V ≤ 23
    · exact delZ_close_s789_of_sigma3 G hConn z (s := 8) (by omega) (by omega) hrest hdz
        (by omega) (by omega) hLs (Or.inr (Or.inl hnotTough))
    · by_cases hn25 : Fintype.card V ≤ 25
      · have hΔ : Fintype.card V = 2 * 8 + 8 ∨ Fintype.card V = 2 * 8 + 9 := by omega
        rcases hΔ with hn24 | hn25'
        · exact delZ_nonOneTough_largeD_s7to9 G hConn z (s := 8) (Δ := 8)
            (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)) hn24 hrest hdz hLs hnotTough
        · exact delZ_nonOneTough_largeD_s7to9 G hConn z (s := 8) (Δ := 9)
            (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)) hn25' hrest hdz hLs hnotTough
      · exfalso
        have h16 := deadLeaf_ls_ge_16_of_delZ_eight_26 G hConn z hrest (by omega)
        norm_num at hLs; linarith

/-- **Unconditional non-1-tough closure for `s = 9, δ(G) < 9`, ALL `n ≥ 19` (0 sorry).** -/
theorem delZ_close_s9_nonOneTough [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 9 ≤ G.degree v)
    (hdz : G.degree z < 9) (hn19 : 19 ≤ Fintype.card V)
    (hLs : Ls G < 2 * (9 : ℝ))
    (hnotTough : ¬ IsOneTough (G.induce {v : V | v ≠ z})) :
    IsTraceable G := by
  by_cases hn22 : Fintype.card V ≤ 22
  · exact delZ_close_2s1_to_2s4_uncond_s89 G hConn z (s := 9) (by omega) hrest hdz
      (by omega) hn22 (by norm_num at hLs ⊢; linarith)
  · by_cases hn26 : Fintype.card V ≤ 26
    · exact delZ_close_s789_of_sigma3 G hConn z (s := 9) (by omega) (by omega) hrest hdz
        (by omega) (by omega) hLs (Or.inr (Or.inl hnotTough))
    · have hn27 : Fintype.card V ≤ 27 := delZ_card_le_27_of_s9 G hConn z hrest hLs
      exact delZ_nonOneTough_largeD_s7to9 G hConn z (s := 9) (Δ := 9)
        (Or.inr (Or.inr ⟨rfl, rfl⟩)) (by omega) hrest hdz hLs hnotTough

/-! ### Section 2: Updated Residual Theorems (`s = 7, 8, 9`) -/

/-- **WOWII #190 for `s = secondSmallestDegree G = 7`**, closed outside the 1-tough
    `20 ≤ n ≤ 22` residual (`n = 20, α(G'[L]) ≥ 3`; `n = 21`; `n = 22, ∀ v₀ ~ z, deg(v₀) = 7`) (0 sorry). -/
theorem conjecture190_s7_except_1tough_20to22 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hs7 : secondSmallestDegree G = 7)
    (hG : (Ls G + 1) / 2 ≤ (secondSmallestDegree G : ℝ))
    (hnot : ¬ ∃ z : V, G.degree z < 7 ∧ (∀ v : V, v ≠ z → 7 ≤ G.degree v) ∧
      IsOneTough (G.induce {v : V | v ≠ z}) ∧
      ((Fintype.card V = 20 ∧ HasIndepTripleL G 7 z) ∨
        Fintype.card V = 21 ∨
        (Fintype.card V = 22 ∧ ∀ v₀ : V, G.Adj z v₀ → G.degree v₀ = 7))) :
    IsTraceable G := by
  classical
  have hLs : Ls G < 2 * (7 : ℝ) := by rw [hs7] at hG; norm_num at hG; linarith
  rcases branch_split_of_secondSmallestDegree G with hmin | ⟨z, hdz, hrest⟩
  · rw [hs7] at hmin
    exact theoremA_s_ge_5 G hConn (s := 7) (by omega) hmin (by norm_num; linarith)
  · rw [hs7] at hdz hrest
    by_cases hn14 : Fintype.card V ≤ 2 * 7
    · exact isTraceable_of_card_le_two_s G hConn hs7 hn14
    · by_cases htough : IsOneTough (G.induce {v : V | v ≠ z})
      · by_cases hn18 : Fintype.card V ≤ 2 * 7 + 4
        · exact delZ_close_2s1_to_2s4_uncond_s7 G hConn z (s := 7) (by omega) hrest hdz
            (by omega) hn18 (by norm_num; linarith)
        · by_cases hn19 : Fintype.card V = 19
          · exact delZ_close_s789_of_sigma3 G hConn z (s := 7) (by omega) (by omega) hrest hdz
              (by omega) (by omega) hLs (Or.inl (by omega))
          · by_cases hn20 : Fintype.card V = 20
            · have hα2 : ∀ x y w : V, x ≠ z → y ≠ z → w ≠ z →
                  x ≠ y → x ≠ w → y ≠ w →
                  G.Adj z x → G.Adj z y → G.Adj z w →
                  G.degree x = 7 → G.degree y = 7 → G.degree w = 7 →
                  G.Adj x y ∨ G.Adj x w ∨ G.Adj y w := by
                intro x y w hxz hyz hwz hxy hxw hyw hadjx hadjy hadjw hdx hdy hdw
                by_contra hno
                push Not at hno
                exact hnot ⟨z, hdz, hrest, htough, Or.inl ⟨hn20,
                  x, y, w, hxz, hyz, hwz, hxy, hxw, hyw, hadjx, hadjy, hadjw, hdx, hdy, hdw, hno⟩⟩
              exact delZ_close_s789_of_sigma3 G hConn z (s := 7) (by omega) (by omega) hrest hdz
                (by omega) (by omega) hLs (Or.inr (Or.inr hα2))
            · by_cases hn21 : Fintype.card V = 21
              · exact absurd ⟨z, hdz, hrest, htough, Or.inr (Or.inl hn21)⟩ hnot
              · by_cases hn22 : Fintype.card V = 22
                · exfalso
                  apply hnot
                  refine ⟨z, hdz, hrest, htough, Or.inr (Or.inr ⟨hn22, fun v₀ hzv₀ => ?_⟩)⟩
                  have hv₀z : v₀ ≠ z := (G.ne_of_adj hzv₀).symm
                  have h7 : 7 ≤ G.degree v₀ := hrest v₀ hv₀z
                  by_contra hne7
                  have hd8 : 8 ≤ G.degree v₀ := by omega
                  have h14 := deadLeaf_ls_ge_14_of_delZ_deg8_22 G hConn z v₀ hrest hzv₀ hd8 (by omega)
                  norm_num at hLs; linarith
                · exfalso
                  have h14 := deadLeaf_ls_ge_14_of_delZ_seven_23 G hConn z hrest (by omega)
                  norm_num at hLs; linarith
      · exact delZ_close_s7_nonOneTough G hConn z hrest hdz (by omega) hLs htough

/-- **WOWII #190 for `s = secondSmallestDegree G = 8`**, closed outside the 1-tough
    `23 ≤ n ≤ 25` residual (`n = 23, α(G'[L]) ≥ 3`; `n = 24`; `n = 25, ∀ v₀ ~ z, deg(v₀) = 8`) (0 sorry). -/
theorem conjecture190_s8_except_1tough_23to25 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hs8 : secondSmallestDegree G = 8)
    (hG : (Ls G + 1) / 2 ≤ (secondSmallestDegree G : ℝ))
    (hnot : ¬ ∃ z : V, G.degree z < 8 ∧ (∀ v : V, v ≠ z → 8 ≤ G.degree v) ∧
      IsOneTough (G.induce {v : V | v ≠ z}) ∧
      ((Fintype.card V = 23 ∧ HasIndepTripleL G 8 z) ∨
        Fintype.card V = 24 ∨
        (Fintype.card V = 25 ∧ ∀ v₀ : V, G.Adj z v₀ → G.degree v₀ = 8))) :
    IsTraceable G := by
  classical
  have hLs : Ls G < 2 * (8 : ℝ) := by rw [hs8] at hG; norm_num at hG; linarith
  rcases branch_split_of_secondSmallestDegree G with hmin | ⟨z, hdz, hrest⟩
  · rw [hs8] at hmin
    exact theoremA_s_ge_5 G hConn (s := 8) (by omega) hmin (by norm_num; linarith)
  · rw [hs8] at hdz hrest
    by_cases hn16 : Fintype.card V ≤ 2 * 8
    · exact isTraceable_of_card_le_two_s G hConn hs8 hn16
    · by_cases htough : IsOneTough (G.induce {v : V | v ≠ z})
      · by_cases hn20 : Fintype.card V ≤ 2 * 8 + 4
        · exact delZ_close_2s1_to_2s4_uncond_s89 G hConn z (s := 8) (by omega) hrest hdz
            (by omega) hn20 (by norm_num; linarith)
        · by_cases hn22 : Fintype.card V ≤ 22
          · exact delZ_close_s789_of_sigma3 G hConn z (s := 8) (by omega) (by omega) hrest hdz
              (by omega) (by omega) hLs (Or.inl (by omega))
          · by_cases hn23 : Fintype.card V = 23
            · have hα2 : ∀ x y w : V, x ≠ z → y ≠ z → w ≠ z →
                  x ≠ y → x ≠ w → y ≠ w →
                  G.Adj z x → G.Adj z y → G.Adj z w →
                  G.degree x = 8 → G.degree y = 8 → G.degree w = 8 →
                  G.Adj x y ∨ G.Adj x w ∨ G.Adj y w := by
                intro x y w hxz hyz hwz hxy hxw hyw hadjx hadjy hadjw hdx hdy hdw
                by_contra hno
                push Not at hno
                exact hnot ⟨z, hdz, hrest, htough, Or.inl ⟨hn23,
                  x, y, w, hxz, hyz, hwz, hxy, hxw, hyw, hadjx, hadjy, hadjw, hdx, hdy, hdw, hno⟩⟩
              exact delZ_close_s789_of_sigma3 G hConn z (s := 8) (by omega) (by omega) hrest hdz
                (by omega) (by omega) hLs (Or.inr (Or.inr hα2))
            · by_cases hn24 : Fintype.card V = 24
              · exact absurd ⟨z, hdz, hrest, htough, Or.inr (Or.inl hn24)⟩ hnot
              · by_cases hn25 : Fintype.card V = 25
                · exfalso
                  apply hnot
                  refine ⟨z, hdz, hrest, htough, Or.inr (Or.inr ⟨hn25, fun v₀ hzv₀ => ?_⟩)⟩
                  have hv₀z : v₀ ≠ z := (G.ne_of_adj hzv₀).symm
                  have h8 : 8 ≤ G.degree v₀ := hrest v₀ hv₀z
                  by_contra hne8
                  have hd9 : 9 ≤ G.degree v₀ := by omega
                  have h16 := deadLeaf_ls_ge_16_of_delZ_deg9_25 G hConn z v₀ hrest hzv₀ hd9 (by omega)
                  norm_num at hLs; linarith
                · exfalso
                  have h16 := deadLeaf_ls_ge_16_of_delZ_eight_26 G hConn z hrest (by omega)
                  norm_num at hLs; linarith
      · exact delZ_close_s8_nonOneTough G hConn z hrest hdz (by omega) hLs htough

/-- **WOWII #190 for `s = secondSmallestDegree G = 9`**, closed outside the 1-tough
    `26 ≤ n ≤ 27` residual (`n = 26, α(G'[L]) ≥ 3`; `n = 27`) (0 sorry). -/
theorem conjecture190_s9_except_1tough_26to27 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hs9 : secondSmallestDegree G = 9)
    (hG : (Ls G + 1) / 2 ≤ (secondSmallestDegree G : ℝ))
    (hnot : ¬ ∃ z : V, G.degree z < 9 ∧ (∀ v : V, v ≠ z → 9 ≤ G.degree v) ∧
      IsOneTough (G.induce {v : V | v ≠ z}) ∧
      ((Fintype.card V = 26 ∧ HasIndepTripleL G 9 z) ∨
        Fintype.card V = 27)) :
    IsTraceable G := by
  classical
  have hLs : Ls G < 2 * (9 : ℝ) := by rw [hs9] at hG; norm_num at hG; linarith
  rcases branch_split_of_secondSmallestDegree G with hmin | ⟨z, hdz, hrest⟩
  · rw [hs9] at hmin
    exact theoremA_s_ge_5 G hConn (s := 9) (by omega) hmin (by norm_num; linarith)
  · rw [hs9] at hdz hrest
    by_cases hn18 : Fintype.card V ≤ 2 * 9
    · exact isTraceable_of_card_le_two_s G hConn hs9 hn18
    · by_cases htough : IsOneTough (G.induce {v : V | v ≠ z})
      · by_cases hn22 : Fintype.card V ≤ 2 * 9 + 4
        · exact delZ_close_2s1_to_2s4_uncond_s89 G hConn z (s := 9) (by omega) hrest hdz
            (by omega) hn22 (by norm_num; linarith)
        · have hn27 : Fintype.card V ≤ 27 := delZ_card_le_27_of_s9 G hConn z hrest hLs
          by_cases hn25 : Fintype.card V ≤ 25
          · exact delZ_close_s789_of_sigma3 G hConn z (s := 9) (by omega) (by omega) hrest hdz
              (by omega) (by omega) hLs (Or.inl (by omega))
          · by_cases hn26 : Fintype.card V = 26
            · have hα2 : ∀ x y w : V, x ≠ z → y ≠ z → w ≠ z →
                  x ≠ y → x ≠ w → y ≠ w →
                  G.Adj z x → G.Adj z y → G.Adj z w →
                  G.degree x = 9 → G.degree y = 9 → G.degree w = 9 →
                  G.Adj x y ∨ G.Adj x w ∨ G.Adj y w := by
                intro x y w hxz hyz hwz hxy hxw hyw hadjx hadjy hadjw hdx hdy hdw
                by_contra hno
                push Not at hno
                exact hnot ⟨z, hdz, hrest, htough, Or.inl ⟨hn26,
                  x, y, w, hxz, hyz, hwz, hxy, hxw, hyw, hadjx, hadjy, hadjw, hdx, hdy, hdw, hno⟩⟩
              exact delZ_close_s789_of_sigma3 G hConn z (s := 9) (by omega) (by omega) hrest hdz
                (by omega) (by omega) hLs (Or.inr (Or.inr hα2))
            · exact absurd ⟨z, hdz, hrest, htough, Or.inr (by omega)⟩ hnot
      · exact delZ_close_s9_nonOneTough G hConn z hrest hdz (by omega) hLs htough

end WOWII190
