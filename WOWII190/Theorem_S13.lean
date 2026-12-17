import WOWII190.Theorem_Sge14
import WOWII190.DelZ_SmallDelta_A0_S9
import WOWII190.DelZ_OneTough_S13
import WOWII190.DelZ_OneTough_I2u4
import WOWII190.DelZ_OneTough_K1_S13
import WOWII190.DelZ_S13_D9_A4
import WOWII190.DelZ_S13_BranchI_13_9_3

/-!
# `Theorem_S13.lean` — end-to-end WOWII #190 for `s = 13` (0 sorry)
Closes `secondSmallestDegree G = 13` unconditionally for all `n` and all `δ(G)`:
- `δ ≥ 13`: `theoremA_s_ge_5`
- `δ < 13, n ≤ 26`: `isTraceable_of_card_le_two_s`
- `δ < 13, 27 ≤ n ≤ 30`: `delZ_close_2s1_to_2s4_uncond_s10`
- `δ < 13, 31 ≤ n ≤ 35` (`5 ≤ Δ ≤ cap1118 13 = 9`):
  * 1-tough Hoa window: `DelZ_Absorption_Split` (with `Case2b`, `Δ + a + 1 ≤ 13`) +
    `DelZ_S13_BranchI_13_9_3` (`36 + 6 = 42 < 66` + `840 < 1430`) for `(13, 9, 3)` Branch I
  * Non-1-tough: `delZ_k1_close_s13` + `delZ_k_mid_absurd_s10` + `delZ_k_a0_close_s13` +
    `delZ_k_ge_s_close_s13` + `delZ_s13_d9_a4_close`!
-/

namespace WOWII190
open SimpleGraph Finset Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma split13_cert1_ne {Δ a : ℕ} (hΔ5 : 5 ≤ Δ) (hΔ9 : Δ ≤ 9)
    (ha : 2 * a + 2 ≤ Δ) (ha1 : 1 ≤ a) (hne : ¬ (Δ = 9 ∧ a = 3)) :
    SplitCert1 13 Δ a := by
  have hcheck : ∀ Δ ∈ List.range' 5 5, ∀ a ∈ List.range' 1 3,
      2 * a + 2 ≤ Δ → ¬ (Δ = 9 ∧ a = 3) →
      (List.range' 1 (a + 1)).any (fun q =>
        (decide (q = a + 1) ||
          decide ((13 + Δ - a - 1) * Nat.choose (a - 1) (q - 1) < Nat.choose 12 (q - 1))) &&
        (List.range' (a + 1) (Δ - 2 * a - 1)).any (fun u =>
          decide ((2 * Δ - 3 - a) * Nat.choose (Δ + q - 3) u < (Δ - u - a) * Nat.choose 13 u))) = true := by
    decide
  have ha_le3 : a ≤ 3 := by omega
  have h := hcheck Δ (List.mem_range'.mpr ⟨Δ - 5, by omega, by omega⟩)
    a (List.mem_range'.mpr ⟨a - 1, by omega, by omega⟩) ha hne
  obtain ⟨q, hqmem, hqok⟩ := List.any_eq_true.mp h
  obtain ⟨hq1, hqu⟩ := Bool.and_eq_true_iff.mp hqok
  obtain ⟨u, humem, huok⟩ := List.any_eq_true.mp hqu
  obtain ⟨iq, hiq, rfl⟩ := List.mem_range'.mp hqmem
  obtain ⟨iu, hiu, rfl⟩ := List.mem_range'.mp humem
  intro _
  refine ⟨1 + 1 * iq, by omega, by omega, ?_, a + 1 + 1 * iu, by omega, by omega, of_decide_eq_true huok⟩
  intro hle
  rcases Bool.or_eq_true_iff.mp hq1 with h1 | h2
  · exact absurd (of_decide_eq_true h1) (by omega)
  · exact of_decide_eq_true h2

lemma ineq_I6_s13 {Δ a1 a2 : ℕ} (hΔ5 : 5 ≤ Δ) (hΔ9 : Δ ≤ 9) (hsum : a1 + a2 = Δ - 2) :
    (a1 + 1) * (a1 - 1) / (13 - 2) + (a2 + 1) * (a2 - 1) / (13 - 1) ≤ Δ - 4 := by
  have hcheck : ∀ Δ ∈ List.range' 5 5, ∀ a1 ∈ List.range' 0 8, ∀ a2 ∈ List.range' 0 8,
      a1 + a2 = Δ - 2 → (a1 + 1) * (a1 - 1) / 11 + (a2 + 1) * (a2 - 1) / 12 ≤ Δ - 4 := by decide
  exact hcheck Δ (List.mem_range'.mpr ⟨Δ - 5, by omega, by omega⟩)
    a1 (List.mem_range'.mpr ⟨a1, by omega, by omega⟩)
    a2 (List.mem_range'.mpr ⟨a2, by omega, by omega⟩) hsum

lemma ineq_I7b_s13 {Δ a1 d1 : ℕ} (hΔ9 : Δ ≤ 9)
    (ha4 : 4 ≤ a1) (ha_hi : a1 ≤ Δ - 5) (hd1 : 13 - 1 ≤ 2 * d1) (hd1_le : d1 ≤ 13 + a1) :
    (13 + a1 - d1) * ((a1 - 1) * (a1 - 2) * (a1 - 3)) < (a1 - 2) * (d1 * (d1 - 1) * (d1 - 2)) := by
  have ha_eq : a1 = 4 := by omega
  subst ha_eq
  have hd6 : 6 ≤ d1 := by omega
  have h1 : 17 - d1 ≤ 11 := by omega
  have h2 : 6 * 5 * 4 ≤ d1 * (d1 - 1) * (d1 - 2) :=
    Nat.mul_le_mul (Nat.mul_le_mul hd6 (by omega)) (by omega)
  omega

theorem delZ_absurd_of_hoa_window_s13 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {Δ : ℕ}
    (hΔ5 : 5 ≤ Δ) (hΔcap : Δ ≤ cap1118 13) (hn : Fintype.card V = 2 * 13 + Δ)
    (hrest : ∀ v : V, v ≠ z → 13 ≤ G.degree v) (hLs : Ls G < 2 * (13 : ℝ))
    (W S_W : Finset V) (hW_ne : W.Nonempty) (hdisj : Disjoint W S_W)
    (hzW : z ∉ W) (hzSW : z ∉ S_W)
    (hW_nbr : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W)
    (hW_lb : 13 + 3 ≤ W.card + Δ) (hSW_ub : 2 * S_W.card + 4 ≤ 2 * 13 + Δ) : False := by
  classical
  have hcap9 : cap1118 13 ≤ 9 := by unfold cap1118; norm_num
  have hSW_lo : 13 - 1 ≤ S_W.card := by
    obtain ⟨w₀, hw₀⟩ := hW_ne
    have h1 := Finset.card_le_card (hW_nbr w₀ hw₀)
    have h2 := hrest w₀ (fun h => hzW (h ▸ hw₀))
    rw [← G.card_neighborFinset_eq_degree] at h2
    by_cases hz : z ∈ G.neighborFinset w₀
    · have := Finset.card_erase_of_mem hz; omega
    · rw [Finset.erase_eq_of_notMem hz] at h1; omega
  set a := S_W.card - (13 - 1)
  have ha : 2 * a + 2 ≤ Δ := by omega
  have hcert2 : SplitCert2 13 Δ a := split13to18_cert2 (by omega) (by omega) hΔ5 hΔcap ha
  by_cases htie : (Δ = 9 ∧ a = 3) ∧ (∃ b₁ ∈ W, ¬ G.Adj b₁ z)
  · obtain ⟨⟨hΔ9, ha3⟩, b₁, hb₁W, hb₁_notz⟩ := htie
    have h26 := delZ_hoa_branchI_13_9_3 G hConn z hrest (by omega) W S_W hW_ne hdisj hzW hzSW
      hW_nbr (by omega) (by omega) b₁ hb₁W hb₁_notz
    linarith
  · have hcert1 : (∃ b₁ ∈ W, ¬ G.Adj b₁ z) → SplitCert1 13 Δ a := fun hBr ha1 => by
      have hne : ¬ (Δ = 9 ∧ a = 3) := fun h => htie ⟨h, hBr⟩
      exact split13_cert1_ne hΔ5 (by omega) ha ha1 hne ha1
    have hLs2 : (2 * (13 : ℕ) : ℝ) ≤ Ls G :=
      delZ_hoa_e_cancellation_split G hConn z (by omega) (by omega) (by omega) hrest hn
        W S_W hW_ne hdisj hzW hzSW hW_nbr hW_lb hSW_ub (by omega) hcert1 hcert2
    norm_num at hLs2; linarith

theorem delZ_close_s13_of_card_ge_2s5 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 13 ≤ G.degree v)
    (hdz : G.degree z < 13) (hn5 : 2 * 13 + 5 ≤ Fintype.card V) (hLs : Ls G < 2 * (13 : ℝ)) :
    IsTraceable G := by
  classical
  have hcap := delZ_card_le_two_s_add_cap1118 G hConn z (s := 13) (by omega) (by omega) hrest (by norm_num; linarith)
  set Δ := Fintype.card V - 2 * 13
  have hΔ5 : 5 ≤ Δ := by omega
  have hΔcap : Δ ≤ cap1118 13 := by omega
  have hcap9 : cap1118 13 = 9 := by unfold cap1118; norm_num
  have hΔle9 : Δ ≤ 9 := by omega
  have hn : Fintype.card V = 2 * 13 + Δ := by omega
  by_cases htough : IsOneTough (G.induce {v : V | v ≠ z})
  · by_contra hnotT
    have hΔle : Δ ≤ 13 - 2 := by omega
    obtain ⟨W, S_W, hWne, hdisj, hzW, hzSW, hW_nbr, hW_card, hSW_hi⟩ :=
      delZ_hoa_window_extract G hConn z (by omega) (by omega) hΔle hrest hn htough hnotT
    exact delZ_absurd_of_hoa_window_s13 G hConn z hΔ5 hΔcap hn hrest hLs W S_W hWne hdisj hzW hzSW hW_nbr hW_card hSW_hi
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
      exact delZ_k1_close_s13 G hConn z (s := 13) (by omega) hΔ5 (by omega)
        (fun a1 a2 hsum => ineq_I6_s13 hΔ5 hΔle9 hsum)
        (fun a1 d1 ha4 ha_hi hd1 hd1_le => ineq_I7b_s13 hΔle9 ha4 ha_hi hd1 hd1_le)
        hn hrest (by norm_num; linarith) S hzS hk1 (fun w => Fin.cast (by omega : S.card + 1 = 2) (f w)) hf2 hno2
    · by_cases hk_mid : S.card ≤ 13 - 2
      · exfalso
        have hn_hi : Fintype.card V < 3 * 13 - 3 := by omega
        exact delZ_k_mid_absurd_s10 G z (by omega) hrest hn_hi S hzS (by have := hS_ne.card_pos; omega) hk_mid f hf hno
      · by_cases hk_a0 : S.card = 13 - 1
        · exfalso
          let f0 : {w : V // w ≠ z ∧ w ∉ S} → Fin 13 := fun w => Fin.cast (by omega) (f w)
          have hf0 : Function.Surjective f0 := fun i => by
            obtain ⟨w, hw⟩ := hf (Fin.cast (by omega) i)
            exact ⟨w, by dsimp only [f0]; rw [hw]; exact Fin.ext (by simp)⟩
          have hno0 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f0 u = f0 v := fun u v huv => by
            dsimp only [f0]; rw [hno u v huv]
          have hls := delZ_k_a0_close_s13 G z hΔ5 (by omega) hn hrest S hzS hk_a0 f0 hf0 hno0
          linarith
        · exfalso
          by_cases h94 : Δ = 9 ∧ S.card = 16
          · obtain ⟨hΔ9, hS16⟩ := h94
            let f17 : {w : V // w ≠ z ∧ w ∉ S} → Fin 17 := fun w => Fin.cast (by omega) (f w)
            have hf17 : Function.Surjective f17 := fun i => by
              obtain ⟨w, hw⟩ := hf (Fin.cast (by omega) i)
              exact ⟨w, by dsimp only [f17]; rw [hw]; exact Fin.ext (by simp)⟩
            have hno17 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f17 u = f17 v := fun u v huv => by
              dsimp only [f17]; rw [hno u v huv]
            have hls := delZ_s13_d9_a4_close G hConn z (by omega) hrest hdz S hzS hS16 f17 hf17 hno17
            linarith
          · have ha1 : 1 ≤ S.card - (13 - 1) := by omega
            have hSc : S.card = 13 - 1 + (S.card - (13 - 1)) := by omega
            exact delZ_k_ge_s_close_s13 G hConn z (s := 13) (by omega) hΔ5 (by omega)
              (fun heven ha3 => by
                by_cases h3 : S.card - (13 - 1) = 3
                · rw [h3]; decide
                · have h4 : S.card - (13 - 1) = 4 := by omega
                  rw [h4]; decide)
              (fun hodd ha3 => by
                have hne94 : ¬ (Δ = 9 ∧ S.card - (13 - 1) = 4) := fun ⟨h1, h2⟩ => h94 ⟨h1, by omega⟩
                have ha3' : S.card - (13 - 1) = 3 := by omega
                rw [ha3']; decide)
              (fun W S_W hW_ne hdisj hzW hzSW hW_nbr hW_lb hSW_ub =>
                delZ_absurd_of_hoa_window_s13 G hConn z hΔ5 hΔcap hn hrest hLs W S_W hW_ne hdisj hzW hzSW hW_nbr hW_lb hSW_ub)
              (a := S.card - (13 - 1)) ha1 hn hrest hdz (by norm_num; linarith) S hzS hSc f hf hno

/-- **WOWII #190 for `s = secondSmallestDegree G = 13`, end to end (0 sorry).** -/
theorem conjecture190_s13 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hs13 : secondSmallestDegree G = 13)
    (hG : (Ls G + 1) / 2 ≤ (secondSmallestDegree G : ℝ)) : IsTraceable G := by
  classical
  have hLs : Ls G < 2 * (13 : ℝ) := by rw [hs13] at hG; norm_num at hG; linarith
  rcases branch_split_of_secondSmallestDegree G with hmin | ⟨z, hdz, hrest⟩
  · rw [hs13] at hmin
    exact theoremA_s_ge_5 G hConn (s := 13) (by omega) hmin (by norm_num; linarith)
  · rw [hs13] at hdz hrest
    by_cases hn2s : Fintype.card V ≤ 2 * 13
    · exact isTraceable_of_card_le_two_s G hConn hs13 hn2s
    · by_cases hn5 : 2 * 13 + 5 ≤ Fintype.card V
      · exact delZ_close_s13_of_card_ge_2s5 G hConn z hrest hdz hn5 hLs
      · exact delZ_close_2s1_to_2s4_uncond_s10 G hConn z (s := 13) (by omega) hrest hdz (by omega) (by omega) (by norm_num; linarith)
end WOWII190
