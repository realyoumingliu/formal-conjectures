import WOWII190.TheoremA_Sge5
import WOWII190.DeadLeafPlus2
import WOWII190.DelZ_SmallDelta_S6_OneTough
import WOWII190.DelZ_SmallDelta_S6_NonTough

/-!
# `Theorem_S6_Pre.lean` — Assembled Currently-Proved Regimes for `s = 6` (0 sorry)

Assembles ALL currently-proved regimes of WOWII #190 for `s = secondSmallestDegree G = 6`:
- `δ(G) ≥ 6`: closed unconditionally for ALL `n` by `TheoremA_Sge5.theoremA_s_ge_5`.
- `δ(G) < 6`, `n ≤ 12`: closed unconditionally by `OreTraceable.isTraceable_of_card_le_two_s`.
- `δ(G) < 6`, `13 ≤ n ≤ 16`: `delZ_close_2s1_to_2s4_uncond_s6` combines
  `DelZ_SmallDelta_S6_OneTough.delZ_oneTough_s6_13to16` and
  `DelZ_SmallDelta_S6_NonTough.delZ_nonOneTough_s6_13to16`.
- `δ(G) < 6`, `n ≥ 21`: closed unconditionally via `DeadLeafPlus2.deadLeaf_ls_ge_two_s_of_plus2_delZ`
  at `s = 6` (`n ≥ 3 * 6 + 3 = 21` ⇒ `12 ≤ Ls G`).
- Exports `conjecture190_s6_of_le_16_or_ge_21` (`n ≤ 16 ∨ 21 ≤ n`) and
  `conjecture190_s6_of_le_16` (`n ≤ 16`).
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Unconditional `13 ≤ n ≤ 16` (`2s + 1 ≤ n ≤ 2s + 4`) closure for `s = 6, δ(G) < 6` (0 sorry)**,
    combining `DelZ_SmallDelta_S6_OneTough.delZ_oneTough_s6_13to16` and
    `DelZ_SmallDelta_S6_NonTough.delZ_nonOneTough_s6_13to16`. -/
theorem delZ_close_2s1_to_2s4_uncond_s6 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V)
    (hrest : ∀ v : V, v ≠ z → 6 ≤ G.degree v)
    (hdz : G.degree z < 6)
    (hn_lo : 13 ≤ Fintype.card V)
    (hn_hi : Fintype.card V ≤ 16)
    (hLs : Ls G < 12) :
    IsTraceable G := by
  by_cases htough : IsOneTough (G.induce {v : V | v ≠ z})
  · exact delZ_oneTough_s6_13to16 G hConn z hrest hn_lo hn_hi htough hLs
  · exact delZ_nonOneTough_s6_13to16 G hConn z hrest hdz hn_lo hn_hi htough hLs

/-- **WOWII #190 for `s = secondSmallestDegree G = 6` and `|V| ≤ 16 ∨ 21 ≤ |V|`, unconditional (0 sorry).** -/
theorem conjecture190_s6_of_le_16_or_ge_21 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hs6 : secondSmallestDegree G = 6)
    (hn : Fintype.card V ≤ 16 ∨ 21 ≤ Fintype.card V)
    (hG : (Ls G + 1) / 2 ≤ (secondSmallestDegree G : ℝ)) : IsTraceable G := by
  classical
  have hLs : Ls G < 2 * (6 : ℝ) := by rw [hs6] at hG; norm_num at hG; linarith
  rcases branch_split_of_secondSmallestDegree G with hmin | ⟨z, hdz, hrest⟩
  · rw [hs6] at hmin
    exact theoremA_s_ge_5 G hConn (s := 6) (by omega) hmin (by norm_num; linarith)
  · rw [hs6] at hdz hrest
    rcases hn with hn16 | hn21
    · by_cases hn12 : Fintype.card V ≤ 2 * 6
      · exact isTraceable_of_card_le_two_s G hConn hs6 hn12
      · exact delZ_close_2s1_to_2s4_uncond_s6 G hConn z hrest hdz
          (by omega) hn16 (by norm_num at hLs; linarith)
    · exfalso
      have h12 := deadLeaf_ls_ge_two_s_of_plus2_delZ G hConn (s := 6) (by omega) z hrest (by
        have hnZ : (21 : ℤ) ≤ (Fintype.card V : ℤ) := by exact_mod_cast hn21
        norm_num; linarith)
      norm_num at hLs h12; linarith

/-- **WOWII #190 for `s = secondSmallestDegree G = 6` and `|V| ≤ 16`, unconditional (0 sorry).** -/
theorem conjecture190_s6_of_le_16 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hs6 : secondSmallestDegree G = 6)
    (hn16 : Fintype.card V ≤ 16)
    (hG : (Ls G + 1) / 2 ≤ (secondSmallestDegree G : ℝ)) : IsTraceable G :=
  conjecture190_s6_of_le_16_or_ge_21 G hConn hs6 (Or.inl hn16) hG

end WOWII190
