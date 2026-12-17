import WOWII190.TheoremA_Sge5
import WOWII190.DeadLeafPlus2
import WOWII190.Theorem_S5_SmallDelta
import WOWII190.TheoremC_S4_SmallDelta
import WOWII190.TheoremA_S4_Ext
import WOWII190.TheoremA_S4_N1516
import WOWII190.TheoremA_S4_BranchA_Cut

/-!
# `Theorem_S4S5_Pre.lean` — Assembled Currently-Proved Regimes for `s = 4` and `s = 5` (0 sorry)

Assembles ALL currently-proved regimes of WOWII #190 for `s = 5` and `s = 4`:
1. `s = 5`:
   - `δ(G) ≥ 5`: closed unconditionally for ALL `n` by `TheoremA_Sge5.theoremA_s_ge_5`.
   - `δ(G) < 5, n ≤ 10`: closed unconditionally by `OreTraceable.isTraceable_of_card_le_two_s`.
   - `δ(G) < 5, 11 ≤ n ≤ 13`: closed unconditionally by `Theorem_S5_SmallDelta.delZ_close_s5_11to13`.
   - `δ(G) < 5, 18 ≤ n`: closed unconditionally via `DeadLeafPlus2.deadLeaf_ls_ge_two_s_of_plus2_delZ`
     (`s := 5`, `45 < 2 * (n + 4) + 2`).
   - Exports `conjecture190_s5_of_le_13_or_ge_18` and `conjecture190_s5_of_le_13`.
2. `s = 4`:
   - `δ(G) ≥ 4, n ≤ 14`: closed unconditionally by `TheoremA_S34_Small.isTraceable_of_minDeg_le_2s5_s34`
     and `TheoremA_S4_Ext.theoremA_s4_n14`.
   - `δ(G) ≥ 4, 17 ≤ n`: closed unconditionally by `TheoremA_S4_Ext.theoremA_s4_n_ge_17`.
   - `δ(G) < 4, n ≤ 8`: closed unconditionally by `OreTraceable.isTraceable_of_card_le_two_s`.
   - `δ(G) < 4, 9 ≤ n ≤ 10`: closed unconditionally by `TheoremC_S4_SmallDelta.delZ_close_s4_9to10`.
   - `δ(G) < 4, 17 ≤ n`: closed unconditionally via `DeadLeafPlus2.deadLeaf_ls_ge_two_s_of_plus2_delZ`
     (`s := 4`, `21 < (n + 3) + 2`).
   - Exports `conjecture190_s4_of_le_10_or_ge_17` and `conjecture190_s4_of_le_10`.
3. `theoremA_s4_except_twoConn_1tough_1516`:
   For `δ(G) ≥ 4` and `Ls G < 8`, proves `IsTraceable G` assuming
   `¬ (IsTwoConnected G ∧ IsOneTough (JoinK1 G) ∧ (Fintype.card V = 15 ∨ Fintype.card V = 16))`
   by combining `TheoremA_S34_Small`, `TheoremA_S4_Ext`, `TheoremA_S4_N1516`, and
   `TheoremA_S4_BranchA_Cut.s4_cut_vertex_ls_ge_8`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **WOWII #190 for `s = secondSmallestDegree G = 5` and `|V| ≤ 13 ∨ 18 ≤ |V|`, unconditional (0 sorry).** -/
theorem conjecture190_s5_of_le_13_or_ge_18 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hs5 : secondSmallestDegree G = 5)
    (hn : Fintype.card V ≤ 13 ∨ 18 ≤ Fintype.card V)
    (hG : (Ls G + 1) / 2 ≤ (secondSmallestDegree G : ℝ)) : IsTraceable G := by
  classical
  have hLs : Ls G < 2 * (5 : ℝ) := by rw [hs5] at hG; norm_num at hG; linarith
  rcases branch_split_of_secondSmallestDegree G with hmin | ⟨z, hdz, hrest⟩
  · rw [hs5] at hmin
    exact theoremA_s_ge_5 G hConn (s := 5) (by omega) hmin (by norm_num; linarith)
  · rw [hs5] at hdz hrest
    rcases hn with hn13 | hn18
    · by_cases hn10 : Fintype.card V ≤ 2 * 5
      · exact isTraceable_of_card_le_two_s G hConn hs5 hn10
      · exact delZ_close_s5_11to13 G hConn z hrest hdz
          (by omega) hn13 (by norm_num at hLs; linarith)
    · exfalso
      have h10 := deadLeaf_ls_ge_two_s_of_plus2_delZ G hConn (s := 5) (by omega) z hrest (by
        have hnZ : (18 : ℤ) ≤ (Fintype.card V : ℤ) := by exact_mod_cast hn18
        norm_num; linarith)
      norm_num at hLs h10; linarith

/-- **WOWII #190 for `s = secondSmallestDegree G = 5` and `|V| ≤ 13`, unconditional (0 sorry).** -/
theorem conjecture190_s5_of_le_13 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hs5 : secondSmallestDegree G = 5)
    (hn13 : Fintype.card V ≤ 13)
    (hG : (Ls G + 1) / 2 ≤ (secondSmallestDegree G : ℝ)) : IsTraceable G :=
  conjecture190_s5_of_le_13_or_ge_18 G hConn hs5 (Or.inl hn13) hG

/-- **WOWII #190 for `s = secondSmallestDegree G = 4` and `|V| ≤ 10 ∨ 17 ≤ |V|`, unconditional (0 sorry).** -/
theorem conjecture190_s4_of_le_10_or_ge_17 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hs4 : secondSmallestDegree G = 4)
    (hn : Fintype.card V ≤ 10 ∨ 17 ≤ Fintype.card V)
    (hG : (Ls G + 1) / 2 ≤ (secondSmallestDegree G : ℝ)) : IsTraceable G := by
  classical
  have hLs : Ls G < 2 * (4 : ℝ) := by rw [hs4] at hG; norm_num at hG; linarith
  rcases branch_split_of_secondSmallestDegree G with hmin | ⟨z, hdz, hrest⟩
  · rw [hs4] at hmin
    rcases hn with hn10 | hn17
    · exact isTraceable_of_minDeg_le_2s5_s34 G hConn (s := 4) (by omega) (by omega) hmin
        (by omega) (by norm_num; linarith)
    · exfalso
      have h8 := theoremA_s4_n_ge_17 G hConn hmin hn17
      norm_num at hLs; linarith
  · rw [hs4] at hdz hrest
    rcases hn with hn10 | hn17
    · by_cases hn8 : Fintype.card V ≤ 2 * 4
      · exact isTraceable_of_card_le_two_s G hConn hs4 hn8
      · exact delZ_close_s4_9to10 G hConn z hrest hdz
          (by omega) hn10 (by norm_num at hLs; linarith)
    · exfalso
      have h8 := deadLeaf_ls_ge_two_s_of_plus2_delZ G hConn (s := 4) (by omega) z hrest (by
        have hnZ : (17 : ℤ) ≤ (Fintype.card V : ℤ) := by exact_mod_cast hn17
        norm_num; linarith)
      norm_num at hLs h8; linarith

/-- **WOWII #190 for `s = secondSmallestDegree G = 4` and `|V| ≤ 10`, unconditional (0 sorry).** -/
theorem conjecture190_s4_of_le_10 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hs4 : secondSmallestDegree G = 4)
    (hn10 : Fintype.card V ≤ 10)
    (hG : (Ls G + 1) / 2 ≤ (secondSmallestDegree G : ℝ)) : IsTraceable G :=
  conjecture190_s4_of_le_10_or_ge_17 G hConn hs4 (Or.inl hn10) hG

/-- **Theorem A for `s = 4` (`δ(G) ≥ 4`, `Ls G < 8`) outside the 2-connected 1-tough `n ∈ {15, 16}` regime (0 sorry).** -/
theorem theoremA_s4_except_twoConn_1tough_1516 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hmin : ∀ v : V, 4 ≤ G.degree v)
    (hLs : Ls G < 8)
    (hnot : ¬ (IsTwoConnected G ∧ IsOneTough (JoinK1 G) ∧ (Fintype.card V = 15 ∨ Fintype.card V = 16))) :
    IsTraceable G := by
  by_cases hn13 : Fintype.card V ≤ 13
  · exact isTraceable_of_minDeg_le_2s5_s34 G hConn (s := 4) (by omega) (by omega) hmin
      (by omega) (by norm_num; linarith)
  · by_cases hn14 : Fintype.card V = 14
    · exact theoremA_s4_n14 G hConn hmin hn14 hLs
    · by_cases hn17 : 17 ≤ Fintype.card V
      · exact absurd (theoremA_s4_n_ge_17 G hConn hmin hn17) (by linarith)
      · have hn1516 : Fintype.card V = 15 ∨ Fintype.card V = 16 := by omega
        by_cases htough : IsOneTough (JoinK1 G)
        · have hnot2 : ¬ IsTwoConnected G := fun h2 => hnot ⟨h2, htough, hn1516⟩
          exact absurd (s4_cut_vertex_ls_ge_8 G hConn hmin hn1516 htough hnot2) (by linarith)
        · exact absurd (nonOneTough_s4_n1516 G hConn hmin hn1516 htough) (by linarith)

end WOWII190
