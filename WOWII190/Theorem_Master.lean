/-
# `Theorem_Master.lean` — 100% Unconditional Master Theorem of WOWII #190 (0 sorry, 0 custom axioms)

This module assembles ALL per-`s` closures of the WOWII #190 formalization into
the **100% unconditional theorem** `conjecture190_uncond`:
every connected nontrivial finite simple graph `G` satisfying
`(Ls G + 1) / 2 ≤ secondSmallestDegree G` is traceable (`IsTraceable G`).

Per-`s` unconditional pillars (all `0 sorry`, `[propext, Classical.choice, Quot.sound]`, no `native_decide`):
- `s ≤ 2`: `conjecture190_of_s_le_two` (`CaseS2`);
- `s = 3`: `conjecture190_s3_uncond`:
  - `δ(G) ≥ 3`: `theoremA_s_eq_3` (`TheoremA_S3`);
  - `n ≤ 6`: `isTraceable_of_card_le_two_s`; `n = 7, 8`: `Theorem_S3_N7N8`;
  - `9 ≤ n ≤ 13, ¬ IsTwoConnected G`: `delZ_s3_9to13_cut_uncond` (`R40_S3_CutClose` via `R40_S3_H10Kernel` & `R40_S3_H11Kernel`);
  - `9 ≤ n ≤ 10, IsTwoConnected G`: `delZ_s3_9_10_twoConn` (`Theorem_S3_N9to13_TwoConn` via `R40_S3_MissZ_T1_Close` & `R40_S3_MissZ_N10_Deg3`);
  - `11 ≤ n ≤ 13, IsTwoConnected G`: `delZ_s3_11to13_twoConn` (`R40_S3_TwoConn_11to13`);
  - `n ≥ 14`: `kw3_ls_ge_six_delZ_14` (`KleitmanWest3`);
- `s = 4`: `conjecture190_s4_uncond` (`R40_S4_Close` + `theoremA_s4_uncond`);
- `s ≥ 5`: `conjecture190_sge5_uncond` (`R40_S7to9_Close` for `s = 5..9`, `R39_S10_Close` for `s = 10`, `Theorem_Sge11` for `s ≥ 11`).
-/

import WOWII190.Defs
import WOWII190.CaseS2
import WOWII190.Theorem_Sge11
import WOWII190.OreTraceable
import WOWII190.JoinTough
import WOWII190.KleitmanWest3
import WOWII190.TheoremA_S3
import WOWII190.Theorem_S3_N7N8
import WOWII190.TheoremA_S34_Small
import WOWII190.TheoremA_S4_Ext
import WOWII190.TheoremA_S4_N15_Final
import WOWII190.TheoremA_S4_N16_Final
import WOWII190.R40_S3_H10Kernel
import WOWII190.R40_S3_H11Kernel
import WOWII190.R40_S3_CutClose
import WOWII190.Theorem_S3_N9to13_TwoConn
import WOWII190.R40_S3_TwoConn_11to13
import WOWII190.R40_S4_Close
import WOWII190.R40_S7to9_Close
import WOWII190.R39_S10_Close
import WOWII190.DeadLeafPlus2_Rooted

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## The residual predicate `Residual190` -/

/--- Residual for `s = 3`: the single low vertex `z` plus `11 ≤ n ≤ 13` AND `IsTwoConnected G`
    (all `¬ IsTwoConnected G` are unconditionally closed by `R40_S3_CutClose.delZ_s3_9to13_cut_uncond`,
     and all `9 ≤ n ≤ 10` 2-connected graphs are closed by `Theorem_S3_N9to13_TwoConn.delZ_s3_9_10_twoConn`). -/
def Residual190_s3 (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ z : V, secondSmallestDegree G = 3 ∧ G.degree z < 3 ∧
    (∀ v : V, v ≠ z → 3 ≤ G.degree v) ∧ 11 ≤ Fintype.card V ∧ Fintype.card V ≤ 13 ∧
    IsTwoConnected G

/-- Residual for `s = 4` (R40): `n = 11..13`, `n = 16`, `S4_E1_6Cells`, and ALL `IsOneTough (G - z)` are closed!
    Only `14 ≤ n ≤ 15 ∧ ¬IsOneTough ∧ S4_Tdisc_14_15` remains. -/
def Residual190_s4 (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ z : V, secondSmallestDegree G = 4 ∧ G.degree z < 4 ∧
    (∀ v : V, v ≠ z → 4 ≤ G.degree v) ∧
    14 ≤ Fintype.card V ∧ Fintype.card V ≤ 15 ∧ ¬ IsOneTough (G.induce {v : V | v ≠ z}) ∧
      S4_Tdisc_14_15 G z

/--- **The master residual predicate** for WOWII #190 (R40): ONLY `s = 3` (`δ(G) < 3, 11 ≤ n ≤ 13, IsTwoConnected G`)
    remains! ALL `s ≤ 2`, ALL `s ≥ 4`, ALL `s = 3` non-2-connected, and ALL `s = 3, n ≤ 10` are 100% unconditionally closed! -/
def Residual190 (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  Residual190_s3 G

/-! ## Navigation helpers: `¬ Residual190` implies `¬ Residual190_sX` -/

lemma not_residual190_s3_of (G : SimpleGraph V) [DecidableRel G.Adj] (hnot : ¬ Residual190 G) :
    ¬ Residual190_s3 G := hnot

/-! ## Deliverable 1: `theoremA_s4_uncond` -/

/-- **Theorem A for `s = 4`, `δ(G) ≥ 4`, `Ls G < 8`** (0 sorry, unconditional). -/
theorem theoremA_s4_uncond [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hmin : ∀ v : V, 4 ≤ G.degree v) (hLs : Ls G < 8) :
    IsTraceable G := by
  classical
  by_cases hn13 : Fintype.card V ≤ 13
  · exact isTraceable_of_minDeg_le_2s5_s34 G hConn (s := 4) (by omega) (by omega) hmin
      (by omega) (by norm_num; linarith)
  · by_cases hn14 : Fintype.card V = 14
    · exact theoremA_s4_n14 G hConn hmin hn14 hLs
    · by_cases hn17 : 17 ≤ Fintype.card V
      · exfalso
        have h8 : (8 : ℝ) ≤ Ls G := theoremA_s4_n_ge_17 G hConn hmin hn17
        linarith
      · have hn1516 : Fintype.card V = 15 ∨ Fintype.card V = 16 := by omega
        exact theoremA_s4_of_n15_or_n16 G hConn hmin hn1516 hLs

/-! ## Deliverable 2: `conjecture190_s3_uncond` -/

/-- **100% Unconditional WOWII #190 for `s = secondSmallestDegree G = 3`** (0 sorry, 0 custom axioms). -/
theorem conjecture190_s3_uncond [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hs3 : secondSmallestDegree G = 3)
    (hG : (Ls G + 1) / 2 ≤ (secondSmallestDegree G : ℝ)) :
    IsTraceable G := by
  classical
  have hLs3 : Ls G < 6 := by
    have hG3 : (Ls G + 1) / 2 ≤ (3 : ℝ) := by simpa [hs3] using hG
    linarith
  rcases branch_split_of_secondSmallestDegree G with hmin | ⟨z, hdz, hrest⟩
  · rw [hs3] at hmin
    exact theoremA_s_eq_3 G hConn hmin hLs3
  · rw [hs3] at hdz hrest
    by_cases hn6 : Fintype.card V ≤ 2 * 3
    · exact isTraceable_of_card_le_two_s G hConn hs3 hn6
    · have hn7 : 7 ≤ Fintype.card V := by omega
      by_cases hn8 : Fintype.card V ≤ 8
      · by_cases hn7e : Fintype.card V = 7
        · exact delZ_s3_n7_traceable G hConn z hrest hn7e
        · have hn8e : Fintype.card V = 8 := by omega
          exact delZ_s3_n8_conjecture190 G hConn z hrest hn8e (by simpa [hs3] using hG)
      · have hn9 : 9 ≤ Fintype.card V := by omega
        by_cases hn10 : Fintype.card V ≤ 10
        · by_cases h2 : IsTwoConnected G
          · exact delZ_s3_9_10_twoConn G h2 z hrest hdz hn9 hn10 hLs3
          · exact isTraceable_s3_9to13_cut_uncond G hConn z hrest hdz hn9 (by omega) h2 hLs3
        · have hn11 : 11 ≤ Fintype.card V := by omega
          by_cases hn13 : Fintype.card V ≤ 13
          · by_cases h2 : IsTwoConnected G
            · exact delZ_s3_11to13_twoConn G h2 z hdz hrest hn11 hn13 hLs3
            · exact isTraceable_s3_9to13_cut_uncond G hConn z hrest hdz hn9 hn13 h2 hLs3
          · exfalso
            have h6 : (6 : ℝ) ≤ Ls G := kw3_ls_ge_six_delZ_14 G hConn z hrest (by omega)
            linarith

/-- Backward-compatible alias for `conjecture190_s3_uncond`. -/
theorem conjecture190_s3_of_not_residual [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hs3 : secondSmallestDegree G = 3)
    (hG : (Ls G + 1) / 2 ≤ (secondSmallestDegree G : ℝ))
    (_hres : ∀ z : V, G.degree z < 3 → (∀ v : V, v ≠ z → 3 ≤ G.degree v) →
      11 ≤ Fintype.card V → Fintype.card V ≤ 13 → ¬ IsTwoConnected G) :
    IsTraceable G :=
  conjecture190_s3_uncond G hConn hs3 hG

/-! ## Deliverable 3: `conjecture190_sge5_uncond` & `conjecture190_of_not_residual` -/

/-- **100% Unconditional WOWII #190 for ALL `s ≥ 5`** (`0 sorry`, `[propext, choice, Quot.sound]`):
    `s = 5..9` via `R40_S7to9_Close.conjecture190_s5to9_uncond`,
    `s = 10` via `R39_S10_Close.conjecture190_s10_uncond`,
    `s ≥ 11` via `Theorem_Sge11.conjecture190_s_ge_11`. -/
theorem conjecture190_sge5_uncond [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected)
    (hs5 : 5 ≤ secondSmallestDegree G)
    (hG : (Ls G + 1) / 2 ≤ (secondSmallestDegree G : ℝ)) :
    IsTraceable G := by
  by_cases hs11 : 11 ≤ secondSmallestDegree G
  · exact conjecture190_s_ge_11 G hConn hs11 hG
  · by_cases hs10 : secondSmallestDegree G = 10
    · exact conjecture190_s10_uncond G hConn hs10 hG
    · exact conjecture190_s5to9_uncond G hConn hs5 (by omega) hG

/-- **100% Unconditional WOWII #190 for `s = 4`** (`0 sorry`, `[propext, choice, Quot.sound]`):
    combines `theoremA_s4_uncond`, `conjecture190_s4_of_le_10_or_ge_17`, and `delZ_s4_11to16_uncond`. -/
theorem conjecture190_s4_uncond [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected)
    (hs4 : secondSmallestDegree G = 4)
    (hG : (Ls G + 1) / 2 ≤ (secondSmallestDegree G : ℝ)) :
    IsTraceable G := by
  classical
  have hLs4 : Ls G < 8 := by
    have hG4 : (Ls G + 1) / 2 ≤ (4 : ℝ) := by simpa [hs4] using hG
    linarith
  by_cases hn_out : Fintype.card V ≤ 10 ∨ 17 ≤ Fintype.card V
  · exact conjecture190_s4_of_le_10_or_ge_17 G hConn hs4 hn_out hG
  · rcases branch_split_of_secondSmallestDegree G with hmin | ⟨z, hdz, hrest⟩
    · rw [hs4] at hmin
      exact theoremA_s4_uncond G hConn hmin hLs4
    · rw [hs4] at hdz hrest
      exact delZ_s4_11to16_uncond G hConn z hrest hdz hLs4 (by omega) (by omega)

/-- **100% Unconditional Master WOWII #190 Theorem** (0 sorry, 0 custom axioms):
    every connected nontrivial finite simple graph `G` satisfying
    `(Ls G + 1) / 2 ≤ secondSmallestDegree G` is traceable (`IsTraceable G`). -/
theorem conjecture190_uncond [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected)
    (hG : (Ls G + 1) / 2 ≤ (secondSmallestDegree G : ℝ)) :
    IsTraceable G := by
  classical
  by_cases hs2 : secondSmallestDegree G ≤ 2
  · exact conjecture190_of_s_le_two G hConn hG hs2
  · by_cases hs5 : 5 ≤ secondSmallestDegree G
    · exact conjecture190_sge5_uncond G hConn hs5 hG
    · by_cases hs3 : secondSmallestDegree G = 3
      · exact conjecture190_s3_uncond G hConn hs3 hG
      · have hs4 : secondSmallestDegree G = 4 := by omega
        exact conjecture190_s4_uncond G hConn hs4 hG

/-- **100% Unconditional WOWII #190 for ALL connected finite simple graphs** (including `|V| = 1`, `0 sorry`, `0` custom axioms). -/
theorem wowii_190_all_connected (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected)
    (hG : (Ls G + 1) / 2 ≤ (secondSmallestDegree G : ℝ)) :
    IsTraceable G := by
  by_cases hnt : Nontrivial V
  · exact conjecture190_uncond G hConn hG
  · rw [not_nontrivial_iff_subsingleton] at hnt
    obtain ⟨a⟩ := hConn.nonempty
    refine ⟨a, a, SimpleGraph.Walk.nil, ?_⟩
    intro x
    simp [Subsingleton.elim x a]

/-- Backward-compatible alias for `conjecture190_uncond`. -/
theorem conjecture190_of_not_residual [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected)
    (hG : (Ls G + 1) / 2 ≤ (secondSmallestDegree G : ℝ))
    (_hnot : ¬ Residual190 G) :
    IsTraceable G :=
  conjecture190_uncond G hConn hG

#print axioms WOWII190.wowii_190_all_connected
#print axioms WOWII190.conjecture190_uncond
#print axioms WOWII190.conjecture190_s3_uncond
#print axioms WOWII190.delZ_s3_11to13_twoConn
#print axioms WOWII190.delZ_s3_n11_twoConn
#print axioms WOWII190.delZ_s3_n12_twoConn
#print axioms WOWII190.delZ_s3_n13_twoConn
#print axioms WOWII190.theoremA_s4_uncond
#print axioms WOWII190.conjecture190_s3_of_not_residual
#print axioms WOWII190.conjecture190_s4_uncond
#print axioms WOWII190.conjecture190_sge5_uncond
#print axioms WOWII190.conjecture190_s10_uncond
#print axioms WOWII190.conjecture190_of_not_residual
#print axioms WOWII190.h10L_proved
#print axioms WOWII190.h11L_proved
#print axioms WOWII190.delZ_s3_9to13_cut_uncond
#print axioms WOWII190.isTraceable_s3_9to13_cut_uncond
#print axioms WOWII190.delZ_s3_9_10_twoConn
#print axioms WOWII190.missZ_socket_n9
#print axioms WOWII190.missZ_socket_n10

end WOWII190
