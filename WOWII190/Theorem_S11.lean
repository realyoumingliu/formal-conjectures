import WOWII190.Theorem_Sge12
import WOWII190.DelZ_OneTough_S11
import WOWII190.DelZ_OneTough_K1_S11
import WOWII190.DelZ_OneTough_Mid_S11
import WOWII190.DelZ_OneTough_I2_S11
import WOWII190.DelZ_Odd2a1_Star
import WOWII190.DelZ_S11_K1_Extreme
import WOWII190.DelZ_S11_HoaSpecial

/-!
# `Theorem_S11.lean` — End-to-end WOWII #190 for `s = secondSmallestDegree G = 11` (0 sorry)
Closes every connected finite simple graph with `s = 11` and `(Ls G + 1) / 2 ≤ 11`:
- `δ ≥ 11`: `theoremA_s_ge_5`.
- `δ < 11, n ≤ 22`: `isTraceable_of_card_le_two_s`.
- `δ < 11, 23 ≤ n ≤ 26`: `delZ_close_2s1_to_2s4_uncond_s10`.
- `δ < 11, 27 ≤ n ≤ 31` (`5 ≤ Δ ≤ 9`):
  * Non-1-tough `k = 1`: `delZ_k1_close_s11` + `delZ_k1_extreme_s11` (`Δ ∈ {8,9}`, `|C1| ≤ 12`).
  * Non-1-tough `2 ≤ k ≤ 9`: `delZ_k_mid_close_le_3s_sub2`.
  * Non-1-tough `k = 10` (`a = 0`): `delZ_k_a0_close_s11` (`504 < 720`).
  * Non-1-tough `k ≥ 11` (`a ≥ 1`): `delZ_k_ge_s_close_s11` + `delZ_s11_d7_a3_close` + `delZ_s11_d9_a4_close`.
  * 1-tough Hoa window: `delZ_hoa_e_cancellation_split` (`split11_cert1_ne`, `split11_cert2_ne`)
    + `delZ_hoa_branchII_11_special` + `delZ_hoa_branchI_11_a2` + `delZ_hoa_branchI_11_a3`.
-/

namespace WOWII190
open SimpleGraph Finset Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma split11_cert1_ne {Δ a : ℕ} (hΔ5 : 5 ≤ Δ) (hΔ9 : Δ ≤ 9)
    (ha : 2 * a + 2 ≤ Δ) (ha1 : 1 ≤ a)
    (hne : ¬ ((Δ = 8 ∨ Δ = 9) ∧ (a = 2 ∨ a = 3))) :
    SplitCert1 11 Δ a := by
  have hcheck : ∀ Δ ∈ List.range' 5 5, ∀ a ∈ List.range' 1 3,
      2 * a + 2 ≤ Δ → ¬ ((Δ = 8 ∨ Δ = 9) ∧ (a = 2 ∨ a = 3)) →
      (List.range' 1 (a + 1)).any (fun q =>
        (decide (q = a + 1) ||
          decide ((11 + Δ - a - 1) * Nat.choose (a - 1) (q - 1) < Nat.choose 10 (q - 1))) &&
        (List.range' (a + 1) (Δ - 2 * a - 1)).any (fun u =>
          decide ((2 * Δ - 3 - a) * Nat.choose (Δ + q - 3) u < (Δ - u - a) * Nat.choose 11 u))) = true := by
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

lemma split11_cert2_ne {Δ a : ℕ} (hΔ5 : 5 ≤ Δ) (hΔ9 : Δ ≤ 9) (ha : 2 * a + 2 ≤ Δ)
    (hne : ¬ ((Δ = 8 ∧ a = 3) ∨ (Δ = 9 ∧ a = 2) ∨ (Δ = 9 ∧ a = 3))) :
    SplitCert2 11 Δ a := by
  have hcheck : ∀ Δ ∈ List.range' 5 5, ∀ a ∈ List.range' 0 4,
      2 * a + 2 ≤ Δ → ¬ ((Δ = 8 ∧ a = 3) ∨ (Δ = 9 ∧ a = 2) ∨ (Δ = 9 ∧ a = 3)) →
      ((List.range' (a + 1) (Δ - 2 * a - 1)).any (fun u =>
          decide ((2 * Δ - 3 - a) * Nat.choose (Δ - 1) u < (Δ - u - a) * Nat.choose 10 u)) ||
       (List.range' 1 (Δ - a - 2)).any (fun u =>
          decide ((2 * Δ - 3 - a) * Nat.choose (Δ - 1) u < (Δ - u - a - 1) * Nat.choose 10 u))) = true := by
    decide
  have h := hcheck Δ (List.mem_range'.mpr ⟨Δ - 5, by omega, by omega⟩)
    a (List.mem_range'.mpr ⟨a, by omega, by omega⟩) ha hne
  rcases Bool.or_eq_true_iff.mp h with hb1 | hb2
  · obtain ⟨u, humem, huok⟩ := List.any_eq_true.mp hb1
    obtain ⟨iu, hiu, rfl⟩ := List.mem_range'.mp humem
    exact Or.inl ⟨a + 1 + 1 * iu, by omega, by omega, of_decide_eq_true huok⟩
  · obtain ⟨u, humem, huok⟩ := List.any_eq_true.mp hb2
    obtain ⟨iu, hiu, rfl⟩ := List.mem_range'.mp humem
    exact Or.inr ⟨1 + 1 * iu, by omega, by omega, of_decide_eq_true huok⟩

lemma ineq_I6_s11 {Δ a1 a2 : ℕ} (hΔ5 : 5 ≤ Δ) (hΔ9 : Δ ≤ 9) (hsum : a1 + a2 = Δ - 2) :
    (a1 + 1) * (a1 - 1) / 9 + (a2 + 1) * (a2 - 1) / 10 ≤ Δ - 4 := by
  have hcheck : ∀ Δ ∈ List.range' 5 5, ∀ a1 ∈ List.range' 0 8, a1 ≤ Δ - 2 →
      (a1 + 1) * (a1 - 1) / 9 + ((Δ - 2 - a1) + 1) * ((Δ - 2 - a1) - 1) / 10 ≤ Δ - 4 := by decide
  have := hcheck Δ (List.mem_range'.mpr ⟨Δ - 5, by omega, by omega⟩)
    a1 (List.mem_range'.mpr ⟨a1, by omega, by omega⟩) (by omega)
  rwa [show Δ - 2 - a1 = a2 by omega] at this

lemma ineq_I7b_s11 {Δ a1 d1 : ℕ} (hΔ9 : Δ ≤ 9) (ha4 : 4 ≤ a1) (ha_hi : a1 ≤ Δ - 5)
    (hd1lo : 10 ≤ 2 * d1) (hd1hi : d1 ≤ 11 + a1) :
    (11 + a1 - d1) * ((a1 - 1) * (a1 - 2) * (a1 - 3)) < (a1 - 2) * (d1 * (d1 - 1) * (d1 - 2)) := by
  have ha4_eq : a1 = 4 := by omega
  subst ha4_eq
  have hd5 : 5 ≤ d1 := by omega
  have h1 : 5 * 4 * 3 ≤ d1 * (d1 - 1) * (d1 - 2) :=
    Nat.mul_le_mul (Nat.mul_le_mul hd5 (by omega)) (by omega)
  omega

theorem delZ_absurd_of_hoa_window_s11 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {Δ : ℕ}
    (hΔ5 : 5 ≤ Δ) (hΔcap : Δ ≤ cap1118 11) (hn : Fintype.card V = 2 * 11 + Δ)
    (hrest : ∀ v : V, v ≠ z → 11 ≤ G.degree v) (hLs : Ls G < 2 * (11 : ℝ))
    (W S_W : Finset V) (hW_ne : W.Nonempty) (hdisj : Disjoint W S_W)
    (hzW : z ∉ W) (hzSW : z ∉ S_W)
    (hW_nbr : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W)
    (hW_lb : 11 + 3 ≤ W.card + Δ) (hSW_ub : 2 * S_W.card + 4 ≤ 2 * 11 + Δ) : False := by
  classical
  have hcap9 : cap1118 11 ≤ 9 := by unfold cap1118; norm_num
  have hSW_lo : 10 ≤ S_W.card := by
    obtain ⟨w₀, hw₀⟩ := hW_ne
    have h1 := Finset.card_le_card (hW_nbr w₀ hw₀)
    have h2 := hrest w₀ (fun h => hzW (h ▸ hw₀))
    rw [← G.card_neighborFinset_eq_degree] at h2
    by_cases hz : z ∈ G.neighborFinset w₀
    · have := Finset.card_erase_of_mem hz; omega
    · rw [Finset.erase_eq_of_notMem hz] at h1; omega
  set a := S_W.card - 10
  have ha : 2 * a + 2 ≤ Δ := by omega
  by_cases hBrI : ∃ b₁ ∈ W, ¬ G.Adj b₁ z
  · obtain ⟨b₁, hb₁W, hb₁_notz⟩ := hBrI
    by_cases hspec : (Δ = 8 ∨ Δ = 9) ∧ (a = 2 ∨ a = 3)
    · rcases hspec.2 with ha2 | ha3
      · have h22 := delZ_hoa_branchI_11_a2 G hConn z hspec.1 hrest (by omega) W S_W hW_ne hdisj hzW hzSW
          hW_nbr (by omega) (by omega) b₁ hb₁W hb₁_notz
        linarith
      · have h22 := delZ_hoa_branchI_11_a3 G hConn z hspec.1 hrest (by omega) W S_W hW_ne hdisj hzW hzSW
          hW_nbr (by omega) (by omega) b₁ hb₁W hb₁_notz
        linarith
    · have hcert1 : (∃ b₁ ∈ W, ¬ G.Adj b₁ z) → SplitCert1 11 Δ a := fun _ ha1 =>
        split11_cert1_ne hΔ5 (by omega) ha ha1 hspec ha1
      have hcert2 : SplitCert2 11 Δ a := split11_cert2_ne hΔ5 (by omega) ha (by
        rintro (⟨h8, h3⟩ | ⟨h9, h2⟩ | ⟨h9, h3⟩)
        · exact hspec ⟨Or.inl h8, Or.inr h3⟩
        · exact hspec ⟨Or.inr h9, Or.inl h2⟩
        · exact hspec ⟨Or.inr h9, Or.inr h3⟩)
      have hLs2 : (2 * (11 : ℕ) : ℝ) ≤ Ls G :=
        delZ_hoa_e_cancellation_split G hConn z (by omega) (by omega) (by omega) hrest hn
          W S_W hW_ne hdisj hzW hzSW hW_nbr hW_lb hSW_ub (by omega) hcert1 hcert2
      norm_num at hLs2; linarith
  · push Not at hBrI
    by_cases hspec : (Δ = 8 ∧ a = 3) ∨ (Δ = 9 ∧ a = 2) ∨ (Δ = 9 ∧ a = 3)
    · have h22 := delZ_hoa_branchII_11_special G hConn z hspec hrest (by omega) W S_W hW_ne hdisj hzW hzSW
        hW_nbr (by omega) (by omega) hBrI
      linarith
    · have hcert1 : (∃ b₁ ∈ W, ¬ G.Adj b₁ z) → SplitCert1 11 Δ a := fun ⟨b₁, hb₁, hnz⟩ =>
        absurd (hBrI b₁ hb₁) hnz
      have hcert2 : SplitCert2 11 Δ a := split11_cert2_ne hΔ5 (by omega) ha hspec
      have hLs2 : (2 * (11 : ℕ) : ℝ) ≤ Ls G :=
        delZ_hoa_e_cancellation_split G hConn z (by omega) (by omega) (by omega) hrest hn
          W S_W hW_ne hdisj hzW hzSW hW_nbr hW_lb hSW_ub (by omega) hcert1 hcert2
      norm_num at hLs2; linarith

theorem delZ_close_s11_of_card_ge_2s5 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 11 ≤ G.degree v)
    (hdz : G.degree z < 11) (hn5 : 2 * 11 + 5 ≤ Fintype.card V) (hLs : Ls G < 2 * (11 : ℝ)) :
    IsTraceable G := by
  classical
  have hcap := delZ_card_le_two_s_add_cap1118 G hConn z (s := 11) (by omega) (by omega) hrest (by norm_num; linarith)
  set Δ := Fintype.card V - 2 * 11
  have hΔ5 : 5 ≤ Δ := by omega
  have hΔcap : Δ ≤ cap1118 11 := by omega
  have hcap9 : cap1118 11 = 9 := by unfold cap1118; norm_num
  have hΔle9 : Δ ≤ 9 := by omega
  have hn : Fintype.card V = 2 * 11 + Δ := by omega
  by_cases htough : IsOneTough (G.induce {v : V | v ≠ z})
  · by_contra hnotT
    have hΔle : Δ ≤ 11 - 2 := by omega
    obtain ⟨W, S_W, hWne, hdisj, hzW, hzSW, hW_nbr, hW_card, hSW_hi⟩ :=
      delZ_hoa_window_extract G hConn z (by omega) (by omega) hΔle hrest hn htough hnotT
    exact delZ_absurd_of_hoa_window_s11 G hConn z hΔ5 hΔcap hn hrest hLs W S_W hWne hdisj hzW hzSW hW_nbr hW_card hSW_hi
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
      exact delZ_k1_close_s11 G hConn z (s := 11) (by omega) hΔ5 (by omega)
        (fun a1 a2 hsum => ineq_I6_s11 hΔ5 hΔle9 hsum)
        (fun a1 d1 ha4 ha_hi hd1 hd1_le => ineq_I7b_s11 hΔle9 ha4 ha_hi hd1 hd1_le)
        (fun hΔ89 u huz C0 C1 hC0ne hC1ne hsmall hz0 hz1 hu0 hu1 hdisj hpart hno01 => by
          rcases hsmall with hC0le | hC1le
          · have h22 := delZ_k1_extreme_s11 G hConn z u huz (by omega : Δ = 8 ∨ Δ = 9) (by omega) hrest
              C1 C0 hC1ne hC0ne hC0le hz1 hz0 hu1 hu0 hdisj.symm
              (fun v => by rcases hpart v with h | h | h | h <;> tauto) (fun x hx y hy hxy => hno01 y hy x hx hxy.symm)
            norm_num; linarith
          · have h22 := delZ_k1_extreme_s11 G hConn z u huz (by omega : Δ = 8 ∨ Δ = 9) (by omega) hrest
              C0 C1 hC0ne hC1ne hC1le hz0 hz1 hu0 hu1 hdisj hpart hno01
            norm_num; linarith)
        hn hrest (by norm_num; linarith) S hzS hk1 (fun w => Fin.cast (by omega : S.card + 1 = 2) (f w)) hf2 hno2
    · by_cases hk_mid : S.card ≤ 11 - 2
      · exfalso
        exact delZ_k_mid_close_le_3s_sub2 G hConn z (s := 11) (by omega) hrest (by omega)
          (by norm_num; linarith) S hzS (by have := hS_ne.card_pos; omega) hk_mid f hf hno
      · by_cases hk_a0 : S.card = 10
        · exfalso
          let f0 : {w : V // w ≠ z ∧ w ∉ S} → Fin 11 := fun w => Fin.cast (by omega) (f w)
          have hf0 : Function.Surjective f0 := fun i => by
            obtain ⟨w, hw⟩ := hf (Fin.cast (by omega) i)
            exact ⟨w, by dsimp only [f0]; rw [hw]; exact Fin.ext (by simp)⟩
          have hno0 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f0 u = f0 v := fun u v huv => by
            dsimp only [f0]; rw [hno u v huv]
          have hls := delZ_k_a0_close_s11 G hConn z hΔ5 hΔle9 hn hrest S hzS hk_a0 f0 hf0 hno0
          linarith
        · exfalso
          by_cases h73 : Δ = 7 ∧ S.card = 13
          · obtain ⟨hΔ7, hS13⟩ := h73
            let f14 : {w : V // w ≠ z ∧ w ∉ S} → Fin 14 := fun w => Fin.cast (by omega) (f w)
            have hf14 : Function.Surjective f14 := fun i => by
              obtain ⟨w, hw⟩ := hf (Fin.cast (by omega) i)
              exact ⟨w, by dsimp only [f14]; rw [hw]; exact Fin.ext (by simp)⟩
            have hno14 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f14 u = f14 v := fun u v huv => by
              dsimp only [f14]; rw [hno u v huv]
            have hls := delZ_s11_d7_a3_close G hConn z (by omega) hrest S hzS hS13 f14 hf14 hno14
            linarith
          · by_cases h94 : Δ = 9 ∧ S.card = 14
            · obtain ⟨hΔ9, hS14⟩ := h94
              let f15 : {w : V // w ≠ z ∧ w ∉ S} → Fin 15 := fun w => Fin.cast (by omega) (f w)
              have hf15 : Function.Surjective f15 := fun i => by
                obtain ⟨w, hw⟩ := hf (Fin.cast (by omega) i)
                exact ⟨w, by dsimp only [f15]; rw [hw]; exact Fin.ext (by simp)⟩
              have hno15 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f15 u = f15 v := fun u v huv => by
                dsimp only [f15]; rw [hno u v huv]
              have hls := delZ_s11_d9_a4_close G hConn z (by omega) hrest S hzS hS14 f15 hf15 hno15
              linarith
            · have ha1 : 1 ≤ S.card - 10 := by omega
              have hSc : S.card = 11 - 1 + (S.card - 10) := by omega
              exact delZ_k_ge_s_close_s11 G hConn z (s := 11) (by omega) hΔ5 (by omega)
                (fun heven ha3 => by
                  by_cases h3 : S.card - 10 = 3
                  · rw [h3]; decide
                  · have h4 : S.card - 10 = 4 := by omega
                    rw [h4]; decide)
                (fun hodd ha3 => by omega)
                (fun W S_W hW_ne hdisj hzW hzSW hW_nbr hW_lb hSW_ub =>
                  delZ_absurd_of_hoa_window_s11 G hConn z hΔ5 hΔcap hn hrest hLs W S_W hW_ne hdisj hzW hzSW hW_nbr hW_lb hSW_ub)
                (a := S.card - 10) ha1 hn hrest hdz (by norm_num; linarith) S hzS hSc f hf hno

/-- **WOWII #190 for `s = secondSmallestDegree G = 11`, end to end (0 sorry).** -/
theorem conjecture190_s11 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hs11 : secondSmallestDegree G = 11)
    (hG : (Ls G + 1) / 2 ≤ (secondSmallestDegree G : ℝ)) : IsTraceable G := by
  classical
  have hLs : Ls G < 2 * (11 : ℝ) := by rw [hs11] at hG; norm_num at hG; linarith
  rcases branch_split_of_secondSmallestDegree G with hmin | ⟨z, hdz, hrest⟩
  · rw [hs11] at hmin
    exact theoremA_s_ge_5 G hConn (s := 11) (by omega) hmin (by norm_num; linarith)
  · rw [hs11] at hdz hrest
    by_cases hn2s : Fintype.card V ≤ 2 * 11
    · exact isTraceable_of_card_le_two_s G hConn hs11 hn2s
    · by_cases hn5 : 2 * 11 + 5 ≤ Fintype.card V
      · exact delZ_close_s11_of_card_ge_2s5 G hConn z hrest hdz hn5 hLs
      · exact delZ_close_2s1_to_2s4_uncond_s10 G hConn z (s := 11) (by omega) hrest hdz (by omega) (by omega) (by norm_num; linarith)

end WOWII190
