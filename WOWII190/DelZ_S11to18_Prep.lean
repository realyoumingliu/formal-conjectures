import WOWII190.DelZ_Absorption

/-!
# `s ∈ [11, 18]` `delZ` preparation (`DelZ_S11to18_Prep.lean`, 0 sorry)

  * `cap1118` — the structural `Δ`-cap: `9` for `11 ≤ s ≤ 14`, `10` for `15 ≤ s ≤ 18`.
  * `nv3Bound_delZ_11to18` — dead-leaf threshold certificate (`decide`).
  * `delZ_card_le_two_s_add_cap1118` — `hrest + hLs ⟹ n ≤ 2s + cap1118 s`.

The sharp Hoa engine `delZ_hoa_e_cancellation_sharp` is **not** in this file yet:
see the discussion below (`2Δ−7−a` is tied to `hW_card : s+7 ≤ W.card + Δ`, which the
current `delZ_hoa_window_extract` does *not* provide — it only gives `s+3`).
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Structural `Δ`-cap for `s ∈ [11,18]`: `9` below `s = 15`, `10` from `s = 15` on. -/
def cap1118 (s : ℕ) : ℕ :=
  if s ≤ 14 then 9 else 10

/-- **Dead-leaf threshold certificate, `s ∈ [11,18]`**: with `Δ ≤ cap1118 s`,
`nv3Bound s (point3Weights s) < 2s + cap1118 s + 1 ≤ n` holds, so the 3-tier dead-leaf
engine already forces `2s ≤ Ls G` for every `Δ ≥ cap1118 s + 1`. -/
lemma nv3Bound_delZ_11to18 {s : ℕ} (hs11 : 11 ≤ s) (hs18 : s ≤ 18) :
    nv3Bound s (point3Weights s (by omega)) < (2 * s + cap1118 s + 1 : ℚ) := by
  interval_cases s <;> (unfold nv3Bound point3Weights cap1118; norm_num)

/-- **`Δ`-cap theorem for `s ∈ [11,18]`** (the `s ∈ [11,18]` analogue of
`delZ_card_le_two_s_add_dCapDelZ`): from `hrest` and `Ls G < 2s`, necessarily
`Fintype.card V ≤ 2s + cap1118 s`. -/
theorem delZ_card_le_two_s_add_cap1118 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s : ℕ} (hs11 : 11 ≤ s) (hs18 : s ≤ 18)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hLs : Ls G < 2 * (s : ℝ)) :
    Fintype.card V ≤ 2 * s + cap1118 s := by
  by_contra hle
  push Not at hle
  set Δ := Fintype.card V - 2 * s with hΔdef
  have hΔ : cap1118 s < Δ := by omega
  have hcard_gt : nv3Bound s (point3Weights s (by omega)) < (Fintype.card V : ℚ) := by
    have h1 := nv3Bound_delZ_11to18 hs11 hs18
    have h2 : (2 * s + cap1118 s + 1 : ℚ) ≤ (Fintype.card V : ℚ) := by
      exact_mod_cast (show 2 * s + cap1118 s + 1 ≤ Fintype.card V by omega)
    exact lt_of_lt_of_le h1 h2
  have hLs2 := deadLeaf3_ls_ge_two_s_delZ G hConn (by omega) z hrest hcard_gt
  linarith

end WOWII190
