import WOWII190.Theorem_Sge16
import WOWII190.DelZ_S14_D9_A4

/-!
# `Theorem_S14.lean` — end-to-end WOWII #190 for `s = 14` (0 sorry)
Closes `secondSmallestDegree G = 14` unconditionally for all `n` and all `δ(G)`:
- `δ ≥ 14`: `theoremA_s_ge_5`
- `δ < 14, n ≤ 28`: `isTraceable_of_card_le_two_s`
- `δ < 14, 29 ≤ n ≤ 32`: `delZ_close_2s1_to_2s4_uncond`
- `δ < 14, n ≥ 33, 1-tough`: `delZ_hoa_window_extract` + `delZ_hoa_e_cancellation_split` + `split13to18_cert1/2`
- `δ < 14, n ≥ 33, non-1-tough`: `delZ_k1_close` / `delZ_k_mid_absurd` / `delZ_k_a0_close_u3` /
  `delZ_s14_d9_a4_close` (`Δ = 9, a = 4`) / `delZ_k_ge_s_close` (all other `a ≥ 1`)!
-/

namespace WOWII190
open SimpleGraph Finset Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem delZ_absurd_of_hoa_window_s14 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {Δ : ℕ}
    (hΔ5 : 5 ≤ Δ) (hΔcap : Δ ≤ cap1118 14) (hn : Fintype.card V = 2 * 14 + Δ)
    (hrest : ∀ v : V, v ≠ z → 14 ≤ G.degree v) (hLs : Ls G < 2 * (14 : ℝ))
    (W S_W : Finset V) (hW_ne : W.Nonempty) (hdisj : Disjoint W S_W)
    (hzW : z ∉ W) (hzSW : z ∉ S_W)
    (hW_nbr : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W)
    (hW_lb : 14 + 3 ≤ W.card + Δ) (hSW_ub : 2 * S_W.card + 4 ≤ 2 * 14 + Δ) : False := by
  classical
  have hcap9 : cap1118 14 ≤ 9 := by unfold cap1118; norm_num
  have hSW_lo : 14 - 1 ≤ S_W.card := by
    obtain ⟨w₀, hw₀⟩ := hW_ne
    have h1 := Finset.card_le_card (hW_nbr w₀ hw₀)
    have h2 := hrest w₀ (fun h => hzW (h ▸ hw₀))
    rw [← G.card_neighborFinset_eq_degree] at h2
    by_cases hz : z ∈ G.neighborFinset w₀
    · have := Finset.card_erase_of_mem hz; omega
    · rw [Finset.erase_eq_of_notMem hz] at h1; omega
  set a := S_W.card - (14 - 1)
  have ha : 2 * a + 2 ≤ Δ := by omega
  have hcert1 : SplitCert1 14 Δ a := fun ha1 =>
    split13to18_cert1 (Or.inl rfl) hΔ5 hΔcap ha ha1
  have hcert2 : SplitCert2 14 Δ a := split13to18_cert2 (by omega) (by omega) hΔ5 hΔcap ha
  have hLs2 : (2 * (14 : ℕ) : ℝ) ≤ Ls G :=
    delZ_hoa_e_cancellation_split G hConn z (by omega) (by omega) (by omega) hrest hn
      W S_W hW_ne hdisj hzW hzSW hW_nbr hW_lb hSW_ub (by omega) (fun _ => hcert1) hcert2
  norm_num at hLs2; linarith

theorem delZ_close_s14_of_card_ge_2s5 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 14 ≤ G.degree v)
    (hdz : G.degree z < 14) (hn5 : 2 * 14 + 5 ≤ Fintype.card V) (hLs : Ls G < 2 * (14 : ℝ)) :
    IsTraceable G := by
  classical
  have hcap := delZ_card_le_two_s_add_cap1118 G hConn z (s := 14) (by omega) (by omega) hrest (by norm_num; linarith)
  set Δ := Fintype.card V - 2 * 14
  have hΔ5 : 5 ≤ Δ := by omega
  have hΔcap : Δ ≤ cap1118 14 := by omega
  have hΔle9 : Δ ≤ 9 := by unfold cap1118 at hΔcap; norm_num at hΔcap; omega
  have hn : Fintype.card V = 2 * 14 + Δ := by omega
  by_cases htough : IsOneTough (G.induce {v : V | v ≠ z})
  · by_contra hnotT
    have hΔle : Δ ≤ 14 - 2 := le_trans hΔcap (cap1118_le_s_sub_two (by omega) (by omega))
    obtain ⟨W, S_W, hWne, hdisj, hzW, hzSW, hW_nbr, hW_card, hSW_hi⟩ :=
      delZ_hoa_window_extract G hConn z (by omega) (by omega) hΔle hrest hn htough hnotT
    exact delZ_absurd_of_hoa_window_s14 G hConn z hΔ5 hΔcap hn hrest hLs W S_W hWne hdisj hzW hzSW hW_nbr hW_card hSW_hi
  · unfold IsOneTough at htough; push Not at htough
    obtain ⟨S', hS'_ne, f', hf', hno'⟩ := htough
    let S : Finset V := S'.map ⟨Subtype.val, Subtype.val_injective⟩
    have hScard_eq : S.card = S'.card := Finset.card_map _
    have hzS : z ∉ S := fun h => by obtain ⟨x, _, hx⟩ := mem_map.mp h; exact x.2 hx
    have hS_ne : S.Nonempty := ⟨Subtype.val hS'_ne.choose, mem_map.mpr ⟨hS'_ne.choose, hS'_ne.choose_spec, rfl⟩⟩
    let f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1) := fun w =>
      Fin.cast (by omega) (f' ⟨⟨w.1, w.2.1⟩, fun hm => w.2.2 (mem_map.mpr ⟨⟨w.1, w.2.1⟩, hm, rfl⟩)⟩)
    have hf : Function.Surjective f := fun i => by
      obtain ⟨⟨⟨w, hwz⟩, hwS'⟩, hfw⟩ := hf' (Fin.cast (by omega) i)
      have hwS : w ∉ S := fun hm => by
        obtain ⟨x, hx, hxw⟩ := mem_map.mp hm
        have hxw' : x = ⟨w, hwz⟩ := Subtype.ext hxw; rw [hxw'] at hx; exact hwS' hx
      refine ⟨⟨w, hwz, hwS⟩, ?_⟩
      dsimp only [f]
      have : f' ⟨⟨w, hwz⟩, fun hm => hwS (mem_map.mpr ⟨⟨w, hwz⟩, hm, rfl⟩)⟩ = Fin.cast (by omega) i := hfw
      rw [this]; exact Fin.ext (by simp)
    have hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v := fun u v huv => by
      dsimp only [f]; congr 1
      exact hno' ⟨⟨u.1, u.2.1⟩, fun hm => u.2.2 (mem_map.mpr ⟨⟨u.1, u.2.1⟩, hm, rfl⟩)⟩
        ⟨⟨v.1, v.2.1⟩, fun hm => v.2.2 (mem_map.mpr ⟨⟨v.1, v.2.1⟩, hm, rfl⟩)⟩ huv
    by_cases hk1 : S.card = 1
    · have hf2 : Function.Surjective (fun w : {w : V // w ≠ z ∧ w ∉ S} => Fin.cast (by omega : S.card + 1 = 2) (f w)) := fun i => by
        obtain ⟨w, hw⟩ := hf (Fin.cast (by omega : 2 = S.card + 1) i)
        exact ⟨w, Fin.ext (by simpa using congrArg Fin.val hw)⟩
      have hno2 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 →
          Fin.cast (by omega : S.card + 1 = 2) (f u) = Fin.cast (by omega : S.card + 1 = 2) (f v) := fun u v huv => by rw [hno u v huv]
      exact delZ_k1_close G hConn z (s := 14) (by omega) hΔ5 (le_trans hΔcap (cap1118_le_sub_four (by omega) (by omega)))
        (fun a1 a2 hsum => ineq_I6_1118 (by omega) (by omega) hΔ5 hΔcap hsum)
        (fun a1 d1 ha4 ha_hi hd1 hd1_le => ineq_I7b_14to18 (by omega) (by omega) hΔ5 hΔcap ha4 ha_hi hd1 hd1_le)
        hn hrest (by norm_num; linarith) S hzS hk1 (fun w => Fin.cast (by omega : S.card + 1 = 2) (f w)) hf2 hno2
    · by_cases hk_mid : S.card ≤ 14 - 2
      · exfalso
        have hn_hi : Fintype.card V < 3 * 14 - 3 := by omega
        exact delZ_k_mid_absurd G z (by omega) hrest hn_hi S hzS (by have := hS_ne.card_pos; omega) hk_mid f hf hno
      · by_cases hk_a0 : S.card = 14 - 1
        · exfalso
          let f0 : {w : V // w ≠ z ∧ w ∉ S} → Fin 14 := fun w => Fin.cast (by omega) (f w)
          have hf0 : Function.Surjective f0 := fun i => by
            obtain ⟨w, hw⟩ := hf (Fin.cast (by omega) i)
            exact ⟨w, by dsimp only [f0]; rw [hw]; exact Fin.ext (by simp)⟩
          have hno0 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f0 u = f0 v := fun u v huv => by
            dsimp only [f0]; rw [hno u v huv]
          have hls := delZ_k_a0_close_u3 G z (s := 14) (by omega) hΔ5
            (le_trans hΔcap (cap1118_le_sub_four (by omega) (by omega)))
            (ineq_I2u3_14to16 (by omega) (by omega) hΔ5 hΔcap) hn hrest S hzS hk_a0 f0 hf0 hno0
          norm_num at hls; linarith
        · exfalso
          by_cases h14_9_4 : Δ = 9 ∧ S.card = 17
          · obtain ⟨hΔ9, hS17⟩ := h14_9_4
            let f18 : {w : V // w ≠ z ∧ w ∉ S} → Fin 18 := fun w => Fin.cast (by omega) (f w)
            have hf18 : Function.Surjective f18 := fun i => by
              obtain ⟨w, hw⟩ := hf (Fin.cast (by omega) i)
              exact ⟨w, by dsimp only [f18]; rw [hw]; exact Fin.ext (by simp)⟩
            have hno18 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f18 u = f18 v := fun u v huv => by
              dsimp only [f18]; rw [hno u v huv]
            have h28 := delZ_s14_d9_a4_close G hConn z (by omega) hrest hdz S hzS hS17 f18 hf18 hno18
            linarith
          · have ha1 : 1 ≤ S.card - (14 - 1) := by omega
            have hSc : S.card = 14 - 1 + (S.card - (14 - 1)) := by omega
            exact delZ_k_ge_s_close G hConn z (s := 14) (by omega) hΔ5
              (le_trans hΔcap (cap1118_le_sub_four (by omega) (by omega)))
              (fun heven ha3 => ineq_I3_1118 (by omega) (by omega) ha3 (by omega))
              (fun hodd ha3 => by
                have ha3_eq : S.card - (14 - 1) = 3 := by omega
                rw [ha3_eq]; norm_num)
              (fun W S_W hW_ne hdisj hzW hzSW hW_nbr hW_lb hSW_ub =>
                delZ_absurd_of_hoa_window_s14 G hConn z hΔ5 hΔcap hn hrest hLs W S_W hW_ne hdisj hzW hzSW hW_nbr hW_lb hSW_ub)
              (a := S.card - (14 - 1)) ha1 hn hrest hdz (by norm_num; linarith) S hzS hSc f hf hno

/-- **WOWII #190 for `s = secondSmallestDegree G = 14`, end to end (0 sorry).** -/
theorem conjecture190_s14 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hs14 : secondSmallestDegree G = 14)
    (hG : (Ls G + 1) / 2 ≤ (secondSmallestDegree G : ℝ)) : IsTraceable G := by
  classical
  have hLs : Ls G < 2 * (14 : ℝ) := by rw [hs14] at hG; norm_num at hG; linarith
  rcases branch_split_of_secondSmallestDegree G with hmin | ⟨z, hdz, hrest⟩
  · rw [hs14] at hmin
    exact theoremA_s_ge_5 G hConn (s := 14) (by omega) hmin (by norm_num; linarith)
  · rw [hs14] at hdz hrest
    by_cases hn2s : Fintype.card V ≤ 2 * 14
    · exact isTraceable_of_card_le_two_s G hConn hs14 hn2s
    · by_cases hn5 : 2 * 14 + 5 ≤ Fintype.card V
      · exact delZ_close_s14_of_card_ge_2s5 G hConn z hrest hdz hn5 hLs
      · exact delZ_close_2s1_to_2s4_uncond G hConn z (s := 14) (by omega) hrest hdz (by omega) (by omega) (by norm_num; linarith)
end WOWII190
