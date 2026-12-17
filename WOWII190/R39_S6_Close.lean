import WOWII190.R39_S6_NonTough_K1
import WOWII190.R39_S6_NonTough_K2to4
import WOWII190.R38_S6_a0_full
import WOWII190.R39_S6_NonTough_K6to8
import WOWII190.R39_S6_OneTough_17
import WOWII190.Theorem_S6_Pre

/-!
# `R39_S6_Close.lean` — Unconditional `s = 6` Closure Outside `1`-Tough `18 ≤ n ≤ 20` (0 sorry)

Combines all R39 `s = 6` components:
- `R39_S6_NonTough_K1` (`delZ_k1_s6_17to20`)
- `R39_S6_NonTough_K2to4` (`delZ_k_mid_s6_17to20`)
- `R38_S6_a0_full` (`delZ_a0_s6_17to20`)
- `R39_S6_NonTough_K6to8` (`delZ_k_ge_s_s6_17to20`)
- `R39_S6_OneTough_17` (`delZ_s6_n17_oneTough_uncond`)
- `Theorem_S6_Pre` (`conjecture190_s6_of_le_16_or_ge_21`)

Exports:
- `delZ_nonOneTough_s6_17to20_r39`: all non-1-tough `G - z` on `17 ≤ n ≤ 20`.
- `conjecture190_s6_except_1tough_18to20`: full `s = 6` closure outside
  `IsOneTough (G - z) ∧ 18 ≤ n ∧ n ≤ 20`.

0 sorry, 0 custom axioms, no `native_decide`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Unconditional non-1-tough `G - z` closure for `s = 6, 17 ≤ n ≤ 20` (`Δ ∈ {5,6,7,8}`)** (0 sorry). -/
theorem delZ_nonOneTough_s6_17to20_r39 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 6 ≤ G.degree v)
    (hdz : G.degree z < 6) (hn17 : 17 ≤ Fintype.card V) (hn20 : Fintype.card V ≤ 20)
    (hnotTough : ¬ IsOneTough (G.induce {v : V | v ≠ z}))
    (hLs : Ls G < 12) : IsTraceable G := by
  set Δ := Fintype.card V - 12 with hΔ_def
  have hΔ5 : 5 ≤ Δ := by omega
  have hΔ8 : Δ ≤ 8 := by omega
  have hn_eq : Fintype.card V = 12 + Δ := by omega
  unfold IsOneTough at hnotTough; push Not at hnotTough
  obtain ⟨S', hS'_ne, f', hf', hno'⟩ := hnotTough
  let S : Finset V := S'.map ⟨Subtype.val, Subtype.val_injective⟩
  have hzS : z ∉ S := fun h => by
    obtain ⟨⟨x, hx⟩, _, hxeq⟩ := Finset.mem_map.mp h; exact hx hxeq
  have hScard_eq : S.card = S'.card := Finset.card_map _
  have hS_ne : S.Nonempty := ⟨hS'_ne.choose.1, Finset.mem_map.mpr ⟨hS'_ne.choose, hS'_ne.choose_spec, rfl⟩⟩
  have hmem_S : ∀ w : V, (hw : w ≠ z) → (w ∈ S ↔ (⟨w, hw⟩ : {v : V | v ≠ z}) ∈ S') := fun w hw => by
    simp only [S, Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists]
    exact ⟨fun ⟨a, ha, hmem, heq⟩ => by subst heq; exact hmem, fun h => ⟨w, hw, h, rfl⟩⟩
  let f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1) := fun w =>
    Fin.cast (by omega : S'.card + 1 = S.card + 1)
      (f' ⟨⟨w.1, w.2.1⟩, fun hm => w.2.2 ((hmem_S w.1 w.2.1).mpr hm)⟩)
  have hf : Function.Surjective f := fun i => by
    obtain ⟨⟨⟨v, hv⟩, hvS'⟩, hfv⟩ := hf' (Fin.cast (by omega : S.card + 1 = S'.card + 1) i)
    refine ⟨⟨v, hv, fun hm => hvS' ((hmem_S v hv).mp hm)⟩, ?_⟩
    dsimp only [f]; rw [hfv]; exact Fin.ext (by simp)
  have hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v := fun u v huv => by
    have heq := hno' ⟨⟨u.1, u.2.1⟩, fun hm => u.2.2 ((hmem_S u.1 u.2.1).mpr hm)⟩
      ⟨⟨v.1, v.2.1⟩, fun hm => v.2.2 ((hmem_S v.1 v.2.1).mpr hm)⟩ huv
    dsimp only [f]; rw [heq]
  by_cases hk1 : S.card = 1
  · let f2 : {w : V // w ≠ z ∧ w ∉ S} → Fin 2 := fun w => Fin.cast (by omega : S.card + 1 = 2) (f w)
    have hf2 : Function.Surjective f2 := fun i => by
      obtain ⟨w, hw⟩ := hf (Fin.cast (by omega : 2 = S.card + 1) i)
      exact ⟨w, by dsimp only [f2]; rw [hw]; exact Fin.ext (by simp)⟩
    have hno2 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f2 u = f2 v := fun u v huv => by
      dsimp only [f2]; rw [hno u v huv]
    exact delZ_k1_s6_17to20 G hConn z hΔ5 hΔ8 hn_eq hrest hdz hLs S hzS hk1 f2 hf2 hno2
  · by_cases hmid : S.card ≤ 4
    · exfalso
      exact delZ_k_mid_s6_17to20 G hConn z hΔ5 hΔ8 hn_eq hrest hdz hLs S hzS
        (by have := Finset.card_pos.mpr hS_ne; omega) hmid f hf hno
    · by_cases ha0 : S.card = 5
      · exfalso
        let f0 : {w : V // w ≠ z ∧ w ∉ S} → Fin 6 := fun w => Fin.cast (by omega : S.card + 1 = 6) (f w)
        have hf0 : Function.Surjective f0 := fun i => by
          obtain ⟨w, hw⟩ := hf (Fin.cast (by omega : 6 = S.card + 1) i)
          exact ⟨w, by dsimp only [f0]; rw [hw]; exact Fin.ext (by simp)⟩
        have hno0 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f0 u = f0 v := fun u v huv => by
          dsimp only [f0]; rw [hno u v huv]
        exact delZ_a0_s6_17to20 G hConn z hΔ5 hΔ8 hn_eq hrest hdz hLs S hzS ha0 f0 hf0 hno0
      · exfalso
        have hge6 : 6 ≤ S.card := by omega
        exact delZ_k_ge_s_s6_17to20 G hConn z hΔ5 hΔ8 (by omega : 1 ≤ S.card - 5) hn_eq hrest hdz hLs S hzS
          (by omega : S.card = 5 + (S.card - 5)) f hf hno

/-- **WOWII #190 for `s = secondSmallestDegree G = 6`**, closed outside
    `IsOneTough (G - z) ∧ 18 ≤ |V| ∧ |V| ≤ 20` (0 sorry). -/
theorem conjecture190_s6_except_1tough_18to20 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hs6 : secondSmallestDegree G = 6)
    (hG : (Ls G + 1) / 2 ≤ (secondSmallestDegree G : ℝ))
    (hnot : ¬ ∃ z : V, G.degree z < 6 ∧ (∀ v : V, v ≠ z → 6 ≤ G.degree v) ∧
      IsOneTough (G.induce {v : V | v ≠ z}) ∧ 18 ≤ Fintype.card V ∧ Fintype.card V ≤ 20) :
    IsTraceable G := by
  classical
  by_cases hn_out : Fintype.card V ≤ 16 ∨ 21 ≤ Fintype.card V
  · exact conjecture190_s6_of_le_16_or_ge_21 G hConn hs6 hn_out hG
  · have hn17 : 17 ≤ Fintype.card V := by omega
    have hn20 : Fintype.card V ≤ 20 := by omega
    have hLs : Ls G < 12 := by
      have hG6 : (Ls G + 1) / 2 ≤ (6 : ℝ) := by simpa [hs6] using hG
      linarith
    rcases branch_split_of_secondSmallestDegree G with hmin | ⟨z, hdz, hrest⟩
    · rw [hs6] at hmin
      exact theoremA_s_ge_5 G hConn (s := 6) (by omega) hmin (by norm_num; linarith)
    · rw [hs6] at hdz hrest
      by_cases htough : IsOneTough (G.induce {v : V | v ≠ z})
      · by_cases hn17_eq : Fintype.card V = 17
        · exact delZ_s6_n17_oneTough_uncond G hConn z hrest hdz hn17_eq htough hLs
        · exact absurd ⟨z, hdz, hrest, htough, by omega, hn20⟩ hnot
      · exact delZ_nonOneTough_s6_17to20_r39 G hConn z hrest hdz hn17 hn20 htough hLs

#print axioms WOWII190.delZ_nonOneTough_s6_17to20_r39
#print axioms WOWII190.conjecture190_s6_except_1tough_18to20

end WOWII190
