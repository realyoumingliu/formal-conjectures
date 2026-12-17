import WOWII190.R39_S4_WindowClose18
import WOWII190.R39_S4_K1_NoCN10
import WOWII190.R40_S4_N16_Uncond
import WOWII190.R40_S4_OneTough_13to15
import WOWII190.R40_S4_Tdisc_Close
import WOWII190.Theorem_S4S5_Pre

/-!
# `R40_S4_Close.lean` — 100% Unconditional `s = 4, δ(G) < 4` Closure (0 sorry)

Wires:
- `R39_S4_K1_NoCN10.delZ_s4_k1_noCN10_reduced`: **unconditionally eliminates `S4_E1_6Cells`**.
- `R40_S4_N16_Uncond.delZ_s4_n16_ls_ge_8`: **unconditionally eliminates ALL `n = 16, δ(G) < 4`**.
- `R40_S4_OneTough_13to15.delZ_s4_oneTough_13to15`: **unconditionally eliminates ALL `13 ≤ n ≤ 15, IsOneTough (G - z)`**.
- `R40_S4_Tdisc_Close.s4_tdisc_14_15_contra`: **unconditionally eliminates `S4_Tdisc_14_15`** (`delZ_s4_ls_ge_8_of_ge_14_uncond`).
- `R39_S4_WindowClose18` (`n = 11, 12` unconditional, `n = 13` non-1-tough unconditional).

Result: `delZ_s4_11to16_uncond` closes ALL `11 ≤ n ≤ 16, δ(G) < 4` with **0 sorry, 0 residual**!

0 sorry, 0 custom axioms, no `native_decide`.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Predicate for the disconnected `S ∪ {z}` branch (`k ≥ 3`) at `s = 4, 14 ≤ n ≤ 15`. -/
def S4_Tdisc_14_15 (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) : Prop :=
  ∃ (S : Finset V), z ∉ S ∧ 3 ≤ S.card ∧
    ∃ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f ∧
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) ∧
      ¬ IsConnectedSet G (S ∪ {z})

private lemma not_oneTough_delZ_of_cut_r40 {G : SimpleGraph V} [DecidableRel G.Adj] {z : V}
    (S : Finset V) (hzS : z ∉ S) (hSne : S.Nonempty)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    ¬ IsOneTough (G.induce {v : V | v ≠ z}) := by
  intro htough
  let S' : Finset ({v : V | v ≠ z} : Set V) :=
    Finset.univ.filter (fun v : ({v : V | v ≠ z} : Set V) => v.1 ∈ S)
  have hS'_iff : ∀ v : ({v : V | v ≠ z} : Set V), v ∈ S' ↔ v.1 ∈ S := fun v => by simp [S']
  have hS'_card : S'.card = S.card := by
    have himg : S'.image Subtype.val = S := by
      ext v; simp only [S', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨u, hu, heq⟩ => heq ▸ hu, fun hv => ⟨⟨v, fun h => hzS (h ▸ hv)⟩, hv, rfl⟩⟩
    rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
  have hS'_ne : S'.Nonempty := by
    obtain ⟨x, hx⟩ := hSne
    exact ⟨⟨x, fun h => hzS (h ▸ hx)⟩, (hS'_iff _).mpr hx⟩
  let g : {v : ({w : V | w ≠ z} : Set V) // v ∉ S'} → Fin (S'.card + 1) := fun v =>
    Fin.cast (by omega : S.card + 1 = S'.card + 1)
      (f ⟨v.1.1, v.1.2, fun h => v.2 ((hS'_iff _).mpr h)⟩)
  have hg : Function.Surjective g := fun i => by
    obtain ⟨w, hw⟩ := hf (Fin.cast (by omega : S'.card + 1 = S.card + 1) i)
    refine ⟨⟨⟨w.1, w.2.1⟩, fun h => w.2.2 ((hS'_iff _).mp h)⟩, Fin.ext ?_⟩
    dsimp only [g]; rw [hw]; simp
  obtain ⟨u, v, huv, hne⟩ := htough S' hS'_ne g hg
  exact hne (Fin.ext (by
    dsimp only [g]
    have heq := hno ⟨u.1.1, u.1.2, fun h => u.2 ((hS'_iff _).mpr h)⟩
      ⟨v.1.1, v.1.2, fun h => v.2 ((hS'_iff _).mpr h)⟩ huv
    rw [heq]))

/-- **`s = 4` window closure, sockets19**: `S4_E1_6Cells` eliminated, `n = 16` eliminated!
    Only `hTdisc_14_15` (`14 ≤ n ≤ 15`) and `hOneTough_13to15` (`13 ≤ n ≤ 15`) remain. -/
theorem delZ_s4_11to16_of_sockets19 [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8) (hn1 : 11 ≤ Fintype.card V) (hn2 : Fintype.card V ≤ 16)
    (hTdisc_14_15 : ∀ (S : Finset V), z ∉ S → 3 ≤ S.card →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ IsConnectedSet G (S ∪ {z}) → 14 ≤ Fintype.card V → Fintype.card V ≤ 15 → IsTraceable G)
    (hOneTough_13to15 : IsOneTough (G.induce {v : V | v ≠ z}) →
      13 ≤ Fintype.card V → Fintype.card V ≤ 15 → IsTraceable G) :
    IsTraceable G := by
  classical
  by_cases hn16 : Fintype.card V = 16
  · exfalso
    have h8 := delZ_s4_n16_ls_ge_8 G hConn z hrest hdz hn16
    linarith
  · have hn15 : Fintype.card V ≤ 15 := by omega
    refine delZ_s4_11to16_of_sockets17 G hConn z hrest hdz hLs hn1 hn2 ?_ ?_ ?_
    · intro S hzS hS1 hnotuz f hf hno hnocn h36 h63 h45 h54 h46 h64 h37 h73 h38 h83 h39 h93
        h310 h103 h311 h113 hLs'
      exact delZ_s4_k1_noCN10_reduced G hConn z hrest hdz ⟨hn1, hn2⟩ S hzS hS1 hnotuz f hf hno hnocn
        h36 h63 h45 h54 h46 h64 h37 h73 h38 h83 h39 h93 h310 h103 h311 h113 hLs'
    · intro S hzS hS3 f hf hno hnc hne12
      by_cases h11 : Fintype.card V = 11
      · exact s4w18_socket_of_hstar3 G hConn z hrest hdz hn1 hn2 hLs
          (fun _ _ _ _ _ _ _ _ hne11 => absurd h11 hne11) S hzS hS3 f hf hno hnc
      · by_cases h13 : Fintype.card V = 13
        · exact s4w41_hTdisc_n13 G hConn z hrest hdz hn1 hn2 hLs h13 S hzS hS3 f hf hno hnc
        · exact hTdisc_14_15 S hzS hS3 f hf hno hnc (by omega) hn15
    · intro htough
      exact delZ_s4_oneTough_11to16_of_13to16 G hConn z hrest hdz hn1 hn2 htough
        (fun hn13 => hOneTough_13to15 htough hn13 hn15)

/-- **`s = 4` window closure, `S4_Tdisc_14_15` ONLY**: `IsOneTough (G - z)` for `13 ≤ n ≤ 15`
    is unconditionally eliminated via `delZ_s4_oneTough_13to15`! -/
theorem delZ_s4_11to16_of_tdisc14_15 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8) (hn1 : 11 ≤ Fintype.card V) (hn2 : Fintype.card V ≤ 16)
    (hTdisc_14_15 : ∀ (S : Finset V), z ∉ S → 3 ≤ S.card →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ IsConnectedSet G (S ∪ {z}) → 14 ≤ Fintype.card V → Fintype.card V ≤ 15 → IsTraceable G) :
    IsTraceable G :=
  delZ_s4_11to16_of_sockets19 G hConn z hrest hdz hLs hn1 hn2 hTdisc_14_15
    (fun htough hn13 hn15 => delZ_s4_oneTough_13to15 G hConn z hrest hdz hLs hn13 hn15 htough)

/-- **100% Unconditional `11 ≤ n ≤ 16`, `δ < 4` closure at `s = 4` (0 sorry)**:
    every connected finite simple graph with `11 ≤ n ≤ 16`, `G.degree z < 4`, `∀ v ≠ z, 4 ≤ G.degree v`,
    and `Ls G < 8` is traceable! -/
theorem delZ_s4_11to16_uncond [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8)
    (hn11 : 11 ≤ Fintype.card V) (hn16 : Fintype.card V ≤ 16) :
    IsTraceable G := by
  refine delZ_s4_11to16_of_tdisc14_15 G hConn z hrest hdz hLs hn11 hn16 ?_
  intro _ _ _ _ _ _ _ hn14 _
  exact (s4_tdisc_14_15_contra G hConn z hrest hdz hn14 hLs).elim

/-- **Updated `11 ≤ n ≤ 16`, `δ < 4` closure at `s = 4`**:
    kept for backward-compatibility; unconditionally delegates to `delZ_s4_11to16_uncond`. (0 sorry) -/
theorem delZ_s4_11to16_r40 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8)
    (hn11 : 11 ≤ Fintype.card V) (hn16 : Fintype.card V ≤ 16)
    (_hnot : ¬ (14 ≤ Fintype.card V ∧ Fintype.card V ≤ 15 ∧ ¬ IsOneTough (G.induce {v : V | v ≠ z}) ∧
      S4_Tdisc_14_15 G z)) :
    IsTraceable G :=
  delZ_s4_11to16_uncond G hConn z hrest hdz hLs hn11 hn16

#print axioms WOWII190.delZ_s4_11to16_of_sockets19
#print axioms WOWII190.delZ_s4_11to16_of_tdisc14_15
#print axioms WOWII190.delZ_s4_11to16_uncond
#print axioms WOWII190.delZ_s4_11to16_r40

end WOWII190
