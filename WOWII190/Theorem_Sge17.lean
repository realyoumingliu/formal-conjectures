import WOWII190.Theorem_Sge19
import WOWII190.DelZ_Absorption_Split
import WOWII190.DelZ_Split_Cert
import WOWII190.DelZ_OneTough_S14to18
import WOWII190.DelZ_SmallDelta
import WOWII190.DelZ_S11to18_Prep
import WOWII190.DelZ_Window
import WOWII190.OreTraceable

/-!
# `Theorem_Sge17.lean` — end-to-end WOWII #190 for `s ≥ 17` (0 sorry)

Lowers the main theorem from `s ≥ 19` to `s ≥ 17`:

1. `delZ_absurd_of_hoa_window_17to18` — Hoa window contradiction for `17 ≤ s ≤ 18`;
2. `delZ_close_17to18_of_oneTough` — 1-tough closure;
3. `delZ_close_17to18_of_card_ge_2s5` — unconditional `n ≥ 2s + 5` closure;
4. `delZ_close_17to18` — full `n`-merge for `17 ≤ s ≤ 18`;
5. `conjecture190_s_ge_17` — the end-to-end theorem.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## 1. Hoa-window contradiction for `17 ≤ s ≤ 18` -/

/-- For `17 ≤ s ≤ 18` and `Δ ≤ cap1118 s` (so `2Δ ≤ 20 ≤ s + 3`), the `SplitCert1/2`
    certificates make the Hoa absorption window yield `2s ≤ Ls G`, contradicting `Ls G < 2s`. -/
theorem delZ_absurd_of_hoa_window_17to18 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s Δ : ℕ} (hs17 : 17 ≤ s) (hs18 : s ≤ 18)
    (hΔ5 : 5 ≤ Δ) (hΔcap : Δ ≤ cap1118 s) (hn : Fintype.card V = 2 * s + Δ)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v) (hdz : G.degree z < s)
    (hLs : Ls G < 2 * (s : ℝ))
    (W S_W : Finset V) (hW_ne : W.Nonempty) (hdisj : Disjoint W S_W)
    (hzW : z ∉ W) (hzSW : z ∉ S_W)
    (hW_nbr : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W)
    (hW_lb : s + 3 ≤ W.card + Δ) (hSW_ub : 2 * S_W.card + 4 ≤ 2 * s + Δ) : False := by
  classical
  have hcap10 : cap1118 s ≤ 10 := by unfold cap1118; split_ifs <;> omega
  have hSW_lo : s - 1 ≤ S_W.card := by
    obtain ⟨w₀, hw₀⟩ := hW_ne
    have h1 := Finset.card_le_card (hW_nbr w₀ hw₀)
    have h2 := hrest w₀ (fun h => hzW (h ▸ hw₀))
    rw [← G.card_neighborFinset_eq_degree] at h2
    by_cases hz : z ∈ G.neighborFinset w₀
    · have := Finset.card_erase_of_mem hz; omega
    · rw [Finset.erase_eq_of_notMem hz] at h1; omega
  set a := S_W.card - (s - 1) with ha_def
  have ha : 2 * a + 2 ≤ Δ := by omega
  have hcert1 : SplitCert1 s Δ a := by
    intro ha1
    exact split13to18_cert1 (Or.inr ⟨by omega, hs18⟩) hΔ5 hΔcap ha ha1
  have hcert2 : SplitCert2 s Δ a :=
    split13to18_cert2 (by omega) hs18 hΔ5 hΔcap ha
  have hLs2 : (2 * s : ℝ) ≤ Ls G :=
    delZ_hoa_e_cancellation_split G hConn z (by omega) (by omega) (by omega) hrest hn
      W S_W hW_ne hdisj hzW hzSW hW_nbr hW_lb hSW_ub (by omega) (fun _ => hcert1) hcert2
  linarith

/-! ## 2. 1-tough closure for `17 ≤ s ≤ 18` -/

/-- 1-tough closure: with `IsOneTough (G - z)` the window extractor + #1 force `2s ≤ Ls G`. -/
theorem delZ_close_17to18_of_oneTough [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s : ℕ} (hs17 : 17 ≤ s) (hs18 : s ≤ 18)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hdz : G.degree z < s)
    (hn_lo : 2 * s + 1 ≤ Fintype.card V)
    (htough : IsOneTough (G.induce {v : V | v ≠ z}))
    (hLs : Ls G < 2 * (s : ℝ)) :
    IsTraceable G := by
  classical
  by_cases hn4 : Fintype.card V ≤ 2 * s + 4
  · exact delZ_close_2s1_to_2s4_uncond G hConn z (by omega) hrest hdz hn_lo hn4 hLs
  · by_contra hnotT
    have hcap := delZ_card_le_two_s_add_cap1118 G hConn z (by omega) hs18 hrest hLs
    set Δ := Fintype.card V - 2 * s with hΔdef
    have hn_eq : Fintype.card V = 2 * s + Δ := by omega
    have hΔcap : Δ ≤ cap1118 s := by omega
    have hΔle : Δ ≤ s - 2 := by
      have := cap1118_le_s_sub_two (by omega) hs18
      omega
    have hΔ5 : 5 ≤ Δ := by omega
    obtain ⟨W, S_W, hWne, hdisj, hzW, hzSW, hW_nbr, hW_card, hSW_hi⟩ :=
      delZ_hoa_window_extract G hConn z (by omega) (by omega) hΔle hrest hn_eq htough hnotT
    exact False.elim (delZ_absurd_of_hoa_window_17to18 G hConn z hs17 hs18 hΔ5 hΔcap hn_eq
      hrest hdz hLs W S_W hWne hdisj hzW hzSW hW_nbr hW_card hSW_hi)

/-! ## 3. Unconditional `n ≥ 2s + 5` closure for `17 ≤ s ≤ 18` -/

theorem delZ_close_17to18_of_card_ge_2s5 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s : ℕ} (hs17 : 17 ≤ s) (hs18 : s ≤ 18)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hdz : G.degree z < s)
    (hn5 : 2 * s + 5 ≤ Fintype.card V)
    (hLs : Ls G < 2 * (s : ℝ)) :
    IsTraceable G := by
  classical
  by_cases htough : IsOneTough (G.induce {v : V | v ≠ z})
  · exact delZ_close_17to18_of_oneTough G hConn z hs17 hs18 hrest hdz (by omega) htough hLs
  · have hcap := delZ_card_le_two_s_add_cap1118 G hConn z (by omega) hs18 hrest hLs
    set Δ := Fintype.card V - 2 * s
    have hΔ5 : 5 ≤ Δ := by omega
    have hΔcap : Δ ≤ cap1118 s := by omega
    have hn : Fintype.card V = 2 * s + Δ := by omega
    unfold IsOneTough at htough
    push Not at htough
    obtain ⟨S', hS'_ne, f', hf', hno'⟩ := htough
    let S : Finset V := S'.map ⟨Subtype.val, Subtype.val_injective⟩
    have hScard_eq : S.card = S'.card := Finset.card_map _
    have hzS : z ∉ S := fun h => by obtain ⟨x, _, hx⟩ := mem_map.mp h; exact x.2 hx
    have hS_ne : S.Nonempty :=
      ⟨Subtype.val hS'_ne.choose, mem_map.mpr ⟨hS'_ne.choose, hS'_ne.choose_spec, rfl⟩⟩
    let f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1) := fun w =>
      Fin.cast (by omega) (f' ⟨⟨w.1, w.2.1⟩, fun hm => w.2.2 (mem_map.mpr ⟨⟨w.1, w.2.1⟩, hm, rfl⟩)⟩)
    have hf : Function.Surjective f := by
      intro i
      obtain ⟨⟨⟨w, hwz⟩, hwS'⟩, hfw⟩ := hf' (Fin.cast (by omega) i)
      have hwS : w ∉ S := fun hm => by
        obtain ⟨x, hx, hxw⟩ := mem_map.mp hm
        have hxw' : x = ⟨w, hwz⟩ := Subtype.ext hxw
        rw [hxw'] at hx
        exact hwS' hx
      refine ⟨⟨w, hwz, hwS⟩, ?_⟩
      dsimp only [f]
      have : f' ⟨⟨w, hwz⟩, fun hm => hwS (mem_map.mpr ⟨⟨w, hwz⟩, hm, rfl⟩)⟩ = Fin.cast (by omega) i := hfw
      rw [this]; exact Fin.ext (by simp)
    have hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v := by
      intro u v huv
      dsimp only [f]; congr 1
      exact hno' ⟨⟨u.1, u.2.1⟩, fun hm => u.2.2 (mem_map.mpr ⟨⟨u.1, u.2.1⟩, hm, rfl⟩)⟩
        ⟨⟨v.1, v.2.1⟩, fun hm => v.2.2 (mem_map.mpr ⟨⟨v.1, v.2.1⟩, hm, rfl⟩)⟩ huv
    by_cases hk1 : S.card = 1
    · have hf2 : Function.Surjective
          (fun w : {w : V // w ≠ z ∧ w ∉ S} => Fin.cast (by omega : S.card + 1 = 2) (f w)) := by
        intro i
        obtain ⟨w, hw⟩ := hf (Fin.cast (by omega : 2 = S.card + 1) i)
        refine ⟨w, Fin.ext ?_⟩
        have hv : (f w).val = i.val := congrArg Fin.val hw
        simpa using hv
      have hno2 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 →
          Fin.cast (by omega : S.card + 1 = 2) (f u) = Fin.cast (by omega : S.card + 1 = 2) (f v) := by
        intro u v huv; rw [hno u v huv]
      exact delZ_k1_close G hConn z (by omega) hΔ5 (le_trans hΔcap (cap1118_le_sub_four (by omega) hs18))
        (fun a1 a2 hsum => ineq_I6_1118 (by omega) hs18 hΔ5 hΔcap hsum)
        (fun a1 d1 ha4 ha_hi hd1 hd1_le => ineq_I7b_1118 (by omega) hs18 hΔcap ha4 ha_hi hd1 hd1_le)
        hn hrest hLs S hzS hk1
        (fun w => Fin.cast (by omega : S.card + 1 = 2) (f w)) hf2 hno2
    · by_cases hk_mid : S.card ≤ s - 2
      · exfalso
        have hn_hi : Fintype.card V < 3 * s - 3 := by
          have h2 : Δ ≤ s - 4 := le_trans hΔcap (cap1118_le_sub_four (by omega) hs18)
          omega
        exact delZ_k_mid_absurd G z (by omega) hrest hn_hi S hzS (by have h1 := hS_ne.card_pos; have h2 := hk1; omega) hk_mid f hf hno
      · by_cases hk_a0 : S.card = s - 1
        · exfalso
          let f0 : {w : V // w ≠ z ∧ w ∉ S} → Fin s := fun w => Fin.cast (by omega) (f w)
          have hf0 : Function.Surjective f0 := fun i => by
            obtain ⟨w, hw⟩ := hf (Fin.cast (by omega) i)
            exact ⟨w, by dsimp only [f0]; rw [hw]; exact Fin.ext (by simp)⟩
          have hno0 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f0 u = f0 v := fun u v huv => by
            dsimp only [f0]; rw [hno u v huv]
          have hls := delZ_k_a0_close G z (by omega) hΔ5 (le_trans hΔcap (cap1118_le_sub_four (by omega) hs18))
            (ineq_I2_1118 hs17 hs18 hΔ5 hΔcap) hn hrest S hzS hk_a0 f0 hf0 hno0
          linarith
        · exfalso
          have ha1 : 1 ≤ S.card - (s - 1) := by omega
          have hSc : S.card = s - 1 + (S.card - (s - 1)) := by omega
          exact delZ_k_ge_s_close G hConn z (by omega) hΔ5 (le_trans hΔcap (cap1118_le_sub_four (by omega) hs18))
            (fun heven ha3 => ineq_I3_1118 (by omega) hs18 ha3 (by omega))
            (fun hodd ha3 => ineq_I5_1118 (by omega) hs18 ha3 (by omega))
            (fun W S_W hW_ne hdisj hzW hzSW hW_nbr hW_lb hSW_ub =>
              delZ_absurd_of_hoa_window_17to18 G hConn z hs17 hs18 (by omega) hΔcap hn hrest hdz hLs
                W S_W hW_ne hdisj hzW hzSW hW_nbr hW_lb hSW_ub)
            (a := S.card - (s - 1)) ha1 hn hrest hdz hLs
            S hzS hSc f hf hno

/-! ## 4. Full `n`-merge for `17 ≤ s ≤ 18` -/

theorem delZ_close_17to18 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s : ℕ} (hs17 : 17 ≤ s) (hs18 : s ≤ 18)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hdz : G.degree z < s)
    (hLs : Ls G < 2 * (s : ℝ)) :
    IsTraceable G := by
  classical
  by_cases hn2s : Fintype.card V ≤ 2 * s
  · have hcard1 : (Finset.univ.filter fun v : V => G.degree v < s).card ≤ 1 := by
      have hsub : (Finset.univ.filter fun v : V => G.degree v < s) ⊆ ({z} : Finset V) := by
        intro v hv
        simp only [mem_filter, mem_univ, true_and] at hv
        rw [mem_singleton]
        by_contra hne
        have := hrest v hne
        omega
      calc (Finset.univ.filter fun v : V => G.degree v < s).card ≤ ({z} : Finset V).card := card_le_card hsub
        _ = 1 := card_singleton z
    have hs_le : s ≤ secondSmallestDegree G := le_secondSmallestDegree_of_card_le_one G hcard1
    exact isTraceable_of_card_le_two_s G hConn rfl (by omega)
  · by_cases hn5 : 2 * s + 5 ≤ Fintype.card V
    · exact delZ_close_17to18_of_card_ge_2s5 G hConn z hs17 hs18 hrest hdz hn5 hLs
    · exact delZ_close_2s1_to_2s4_uncond G hConn z (by omega) hrest hdz (by omega) (by omega) hLs

/-! ## 5. End-to-end main theorem -/

/-- **WOWII #190 for `s = secondSmallestDegree G ≥ 17`, end to end (0 sorry).** -/
theorem conjecture190_s_ge_17 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hs : 17 ≤ secondSmallestDegree G)
    (hG : (Ls G + 1) / 2 ≤ (secondSmallestDegree G : ℝ)) :
    IsTraceable G := by
  classical
  by_cases h19 : 19 ≤ secondSmallestDegree G
  · exact conjecture190_s_ge_19 G hConn h19 hG
  · have hs17 : 17 ≤ secondSmallestDegree G := hs
    have hs18 : secondSmallestDegree G ≤ 18 := by omega
    have hLs : Ls G < 2 * (secondSmallestDegree G : ℝ) := by linarith
    have hs5 : 5 ≤ secondSmallestDegree G := by omega
    rcases branch_split_of_secondSmallestDegree G with hmin | ⟨z, hdz, hrest⟩
    · exact theoremA_s_ge_5 G hConn hs5 hmin hLs
    · exact delZ_close_17to18 G hConn z hs17 hs18 hrest hdz hLs

end WOWII190
