import WOWII190.Theorem_Sge17
import WOWII190.DelZ_OneTough_I2u3

/-!
# `Theorem_Sge16.lean` — end-to-end WOWII #190 for `s ≥ 16` (0 sorry)
Lowers the unconditional end-to-end theorem from `s ≥ 17` to `s ≥ 16`:
uses `delZ_k_a0_close_u3` + `ineq_I2u3_14to16` + `ineq_I7b_14to18` + `split13to18_cert1/2`.
-/

namespace WOWII190
open SimpleGraph Finset Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma ineq_I2u3_14to16 {s Δ : ℕ} (hs14 : 14 ≤ s) (hs16 : s ≤ 16) (hΔ5 : 5 ≤ Δ) (hΔ : Δ ≤ cap1118 s) :
    2 * Δ * (Δ * (Δ - 1) * (Δ - 2)) < (Δ - 3) * ((s - 1) * (s - 2) * (s - 3)) := by
  have hcheck : ∀ s ∈ List.range' 14 3, ∀ Δ ∈ List.range' 5 (cap1118 s - 4),
      2 * Δ * (Δ * (Δ - 1) * (Δ - 2)) < (Δ - 3) * ((s - 1) * (s - 2) * (s - 3)) := by decide
  exact hcheck s (List.mem_range'.mpr ⟨s - 14, by omega, by omega⟩)
    Δ (List.mem_range'.mpr ⟨Δ - 5, by omega, by omega⟩)

lemma ineq_I7b_14to18 {s Δ a1 d1 : ℕ} (hs14 : 14 ≤ s) (hs18 : s ≤ 18)
    (hΔ5 : 5 ≤ Δ) (hΔ : Δ ≤ cap1118 s) (ha4 : 4 ≤ a1) (ha_hi : a1 ≤ Δ - 5)
    (hd1 : s - 1 ≤ 2 * d1) (hd1_le : d1 ≤ s + a1) :
    (s + a1 - d1) * ((a1 - 1) * (a1 - 2) * (a1 - 3)) <
      (a1 - 2) * (d1 * (d1 - 1) * (d1 - 2)) := by
  have hcheck : ∀ s ∈ List.range' 14 5, ∀ Δ ∈ List.range' 5 (cap1118 s - 4),
      ∀ a1 ∈ List.range' 4 (Δ - 8), ∀ d1 ∈ List.range' ((s - 1) / 2) (s + a1 - (s - 1) / 2 + 1),
      (s + a1 - d1) * ((a1 - 1) * (a1 - 2) * (a1 - 3)) <
        (a1 - 2) * (d1 * (d1 - 1) * (d1 - 2)) := by decide
  exact hcheck s (List.mem_range'.mpr ⟨s - 14, by omega, by omega⟩)
    Δ (List.mem_range'.mpr ⟨Δ - 5, by omega, by omega⟩)
    a1 (List.mem_range'.mpr ⟨a1 - 4, by omega, by omega⟩)
    d1 (List.mem_range'.mpr ⟨d1 - (s - 1) / 2, by omega, by omega⟩)

theorem delZ_absurd_of_hoa_window_s16 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {Δ : ℕ}
    (hΔ5 : 5 ≤ Δ) (hΔcap : Δ ≤ cap1118 16) (hn : Fintype.card V = 2 * 16 + Δ)
    (hrest : ∀ v : V, v ≠ z → 16 ≤ G.degree v) (hLs : Ls G < 2 * (16 : ℝ))
    (W S_W : Finset V) (hW_ne : W.Nonempty) (hdisj : Disjoint W S_W)
    (hzW : z ∉ W) (hzSW : z ∉ S_W)
    (hW_nbr : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W)
    (hW_lb : 16 + 3 ≤ W.card + Δ) (hSW_ub : 2 * S_W.card + 4 ≤ 2 * 16 + Δ) : False := by
  classical
  have hcap10 : cap1118 16 ≤ 10 := by unfold cap1118; norm_num
  have hSW_lo : 16 - 1 ≤ S_W.card := by
    obtain ⟨w₀, hw₀⟩ := hW_ne
    have h1 := Finset.card_le_card (hW_nbr w₀ hw₀)
    have h2 := hrest w₀ (fun h => hzW (h ▸ hw₀))
    rw [← G.card_neighborFinset_eq_degree] at h2
    by_cases hz : z ∈ G.neighborFinset w₀
    · have := Finset.card_erase_of_mem hz; omega
    · rw [Finset.erase_eq_of_notMem hz] at h1; omega
  set a := S_W.card - (16 - 1)
  have ha : 2 * a + 2 ≤ Δ := by omega
  have hcert1 : SplitCert1 16 Δ a := fun ha1 =>
    split13to18_cert1 (Or.inr ⟨by omega, by omega⟩) hΔ5 hΔcap ha ha1
  have hcert2 : SplitCert2 16 Δ a := split13to18_cert2 (by omega) (by omega) hΔ5 hΔcap ha
  have hLs2 : (2 * (16 : ℕ) : ℝ) ≤ Ls G :=
    delZ_hoa_e_cancellation_split G hConn z (by omega) (by omega) (by omega) hrest hn
      W S_W hW_ne hdisj hzW hzSW hW_nbr hW_lb hSW_ub (by omega) (fun _ => hcert1) hcert2
  norm_num at hLs2; linarith

theorem delZ_close_s16_of_card_ge_2s5 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 16 ≤ G.degree v)
    (hdz : G.degree z < 16) (hn5 : 2 * 16 + 5 ≤ Fintype.card V) (hLs : Ls G < 2 * (16 : ℝ)) :
    IsTraceable G := by
  classical
  have hcap := delZ_card_le_two_s_add_cap1118 G hConn z (s := 16) (by omega) (by omega) hrest (by norm_num; linarith)
  set Δ := Fintype.card V - 2 * 16
  have hΔ5 : 5 ≤ Δ := by omega
  have hΔcap : Δ ≤ cap1118 16 := by omega
  have hn : Fintype.card V = 2 * 16 + Δ := by omega
  by_cases htough : IsOneTough (G.induce {v : V | v ≠ z})
  · by_contra hnotT
    have hΔle : Δ ≤ 16 - 2 := le_trans hΔcap (cap1118_le_s_sub_two (by omega) (by omega))
    obtain ⟨W, S_W, hWne, hdisj, hzW, hzSW, hW_nbr, hW_card, hSW_hi⟩ :=
      delZ_hoa_window_extract G hConn z (by omega) (by omega) hΔle hrest hn htough hnotT
    exact delZ_absurd_of_hoa_window_s16 G hConn z hΔ5 hΔcap hn hrest hLs W S_W hWne hdisj hzW hzSW hW_nbr hW_card hSW_hi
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
      exact delZ_k1_close G hConn z (s := 16) (by omega) hΔ5 (le_trans hΔcap (cap1118_le_sub_four (by omega) (by omega)))
        (fun a1 a2 hsum => ineq_I6_1118 (by omega) (by omega) hΔ5 hΔcap hsum)
        (fun a1 d1 ha4 ha_hi hd1 hd1_le => ineq_I7b_14to18 (by omega) (by omega) hΔ5 hΔcap ha4 ha_hi hd1 hd1_le)
        hn hrest (by norm_num; linarith) S hzS hk1 (fun w => Fin.cast (by omega : S.card + 1 = 2) (f w)) hf2 hno2
    · by_cases hk_mid : S.card ≤ 16 - 2
      · exfalso
        have hn_hi : Fintype.card V < 3 * 16 - 3 := by
          have := cap1118_le_sub_four (s := 16) (by omega) (by omega); omega
        exact delZ_k_mid_absurd G z (by omega) hrest hn_hi S hzS (by have := hS_ne.card_pos; omega) hk_mid f hf hno
      · by_cases hk_a0 : S.card = 16 - 1
        · exfalso
          let f0 : {w : V // w ≠ z ∧ w ∉ S} → Fin 16 := fun w => Fin.cast (by omega) (f w)
          have hf0 : Function.Surjective f0 := fun i => by
            obtain ⟨w, hw⟩ := hf (Fin.cast (by omega) i)
            exact ⟨w, by dsimp only [f0]; rw [hw]; exact Fin.ext (by simp)⟩
          have hno0 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f0 u = f0 v := fun u v huv => by
            dsimp only [f0]; rw [hno u v huv]
          have hls := delZ_k_a0_close_u3 G z (s := 16) (by omega) hΔ5
            (le_trans hΔcap (cap1118_le_sub_four (by omega) (by omega)))
            (ineq_I2u3_14to16 (by omega) (by omega) hΔ5 hΔcap) hn hrest S hzS hk_a0 f0 hf0 hno0
          norm_num at hls; linarith
        · exfalso
          have ha1 : 1 ≤ S.card - (16 - 1) := by omega
          have hSc : S.card = 16 - 1 + (S.card - (16 - 1)) := by omega
          exact delZ_k_ge_s_close G hConn z (s := 16) (by omega) hΔ5
            (le_trans hΔcap (cap1118_le_sub_four (by omega) (by omega)))
            (fun heven ha3 => ineq_I3_1118 (by omega) (by omega) ha3 (by omega))
            (fun hodd ha3 => ineq_I5_1118 (by omega) (by omega) ha3 (by omega))
            (fun W S_W hW_ne hdisj hzW hzSW hW_nbr hW_lb hSW_ub =>
              delZ_absurd_of_hoa_window_s16 G hConn z hΔ5 hΔcap hn hrest hLs W S_W hW_ne hdisj hzW hzSW hW_nbr hW_lb hSW_ub)
            (a := S.card - (16 - 1)) ha1 hn hrest hdz (by norm_num; linarith) S hzS hSc f hf hno

/-- **WOWII #190 for `s = secondSmallestDegree G ≥ 16`, end to end (0 sorry).** -/
theorem conjecture190_s_ge_16 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hs : 16 ≤ secondSmallestDegree G)
    (hG : (Ls G + 1) / 2 ≤ (secondSmallestDegree G : ℝ)) : IsTraceable G := by
  classical
  by_cases h17 : 17 ≤ secondSmallestDegree G
  · exact conjecture190_s_ge_17 G hConn h17 hG
  · have hs16 : secondSmallestDegree G = 16 := by omega
    have hLs : Ls G < 2 * (16 : ℝ) := by rw [hs16] at hG; norm_num at hG; linarith
    rcases branch_split_of_secondSmallestDegree G with hmin | ⟨z, hdz, hrest⟩
    · rw [hs16] at hmin
      exact theoremA_s_ge_5 G hConn (s := 16) (by omega) hmin (by norm_num; linarith)
    · rw [hs16] at hdz hrest
      by_cases hn2s : Fintype.card V ≤ 2 * 16
      · exact isTraceable_of_card_le_two_s G hConn hs16 hn2s
      · by_cases hn5 : 2 * 16 + 5 ≤ Fintype.card V
        · exact delZ_close_s16_of_card_ge_2s5 G hConn z hrest hdz hn5 hLs
        · exact delZ_close_2s1_to_2s4_uncond G hConn z (s := 16) (by omega) hrest hdz (by omega) (by omega) (by norm_num; linarith)
end WOWII190
