import WOWII190.DelZ_SmallDelta
import WOWII190.DelZ_OneTough_Part1

/-!
# `DelZ_SmallDelta_A0_S9.lean` — `a = 0` small-`Δ` engine lowered to `10 ≤ s` (0 sorry)

The green `DelZ_SmallDelta_A0.delZ_smallDelta_a0` required `14 ≤ s`; the only real
bottleneck was the crude `13 * 12 ≤ S.card * (S.card - 1)` over-estimate in the
`Δ = 3` and `Δ = 4` sub-cases (each already uses `exists_ordered_pair_avg`).  Tightening
those to `7 * 6` and `8 * 7` gives the true thresholds `Δ = 3 → s ≥ 8`, `Δ = 4 → s ≥ 9`.
The `Δ = 2` sub-case (`exists_single_avg (r := 2)`) needs `R.card * 2 < S.card` with
`R.card ≤ 2Δ = 4`, i.e. `8 < s - 1`, so the *overall* minimal bound is **`10 ≤ s`**.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma delZ_smallDelta_a0_s10 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) {s Δ : ℕ} (hs : 10 ≤ s) (hΔ1 : 1 ≤ Δ) (hΔ4 : Δ ≤ 4)
    (hn : Fintype.card V = 2 * s + Δ)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hdz : G.degree z < s)
    (hLs : Ls G < 2 * (s : ℝ))
    (S : Finset V) (hzS : z ∉ S) (hScard : S.card = s - 1)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin s)
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    IsTraceable G := by
  classical
  let fib : Fin s → Finset V := fun i =>
    Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = i)
  have hfib_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin s)) fib := by
    intro i _ j _ hij; change Disjoint (fib i) (fib j); rw [Finset.disjoint_left]
    intro w hw1 hw2; simp only [fib, mem_filter, mem_univ, true_and] at hw1 hw2
    exact hij (hw1.choose_spec.symm.trans hw2.choose_spec)
  have hfib_ne : ∀ i : Fin s, 1 ≤ (fib i).card := fun i => by
    obtain ⟨u, hu⟩ := hf i; exact card_pos.mpr ⟨u.1, mem_filter.mpr ⟨mem_univ u.1, u.2, hu⟩⟩
  have hunion_eq : (Finset.univ.biUnion fib) ∪ insert z S = Finset.univ := by
    ext w; simp only [mem_union, mem_biUnion, mem_univ, true_and, mem_insert, iff_true]
    by_cases hwz : w = z
    · exact Or.inr (Or.inl hwz)
    · by_cases hwS : w ∈ S
      · exact Or.inr (Or.inr hwS)
      · exact Or.inl ⟨f ⟨w, hwz, hwS⟩, mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩, rfl⟩⟩
  have hdisj_zS : Disjoint (Finset.univ.biUnion fib) (insert z S) := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    simp only [mem_biUnion, mem_univ, true_and, fib, mem_filter] at hw1
    obtain ⟨_, ⟨hwz, hwS⟩, _⟩ := hw1
    rcases mem_insert.mp hw2 with hweq | hwS'
    · exact hwz hweq
    · exact hwS hwS'
  have hsum_fib : ∑ i : Fin s, (fib i).card = s + Δ := by
    have h := congrArg Finset.card hunion_eq
    rw [card_union_of_disjoint hdisj_zS, card_biUnion hfib_disj, card_insert_of_notMem hzS, card_univ] at h
    omega
  let I1 : Finset (Fin s) := Finset.univ.filter (fun i => (fib i).card = 1)
  let I2 : Finset (Fin s) := Finset.univ.filter (fun i => 2 ≤ (fib i).card)
  have hI_disj : Disjoint I1 I2 := by
    rw [Finset.disjoint_left]; intro i h1 h2; simp only [I1, I2, mem_filter] at h1 h2; omega
  have hI_un : I1 ∪ I2 = Finset.univ := by
    ext i; simp only [mem_union, I1, I2, mem_filter, mem_univ, true_and, iff_true]
    have := hfib_ne i; omega
  have hI_part : I1.card + I2.card = s := by
    have := congrArg Finset.card hI_un
    rw [card_union_of_disjoint hI_disj, card_univ, Fintype.card_fin] at this; exact this
  let W1 : Finset V := I1.biUnion fib
  let R : Finset V := I2.biUnion fib
  have hW1_card : W1.card = I1.card := by
    rw [card_biUnion (hfib_disj.subset (subset_univ _))]
    calc ∑ i ∈ I1, (fib i).card = ∑ _i ∈ I1, 1 := Finset.sum_congr rfl fun i hi => (mem_filter.mp hi).2
      _ = I1.card := by rw [sum_const, smul_eq_mul, mul_one]
  have hR_ge : 2 * I2.card ≤ R.card := by
    rw [card_biUnion (hfib_disj.subset (subset_univ _))]
    calc 2 * I2.card = ∑ _i ∈ I2, 2 := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ i ∈ I2, (fib i).card := Finset.sum_le_sum fun i hi => (mem_filter.mp hi).2
  have hW1_R_sum : W1.card + R.card = s + Δ := by
    rw [card_biUnion (hfib_disj.subset (subset_univ _)), card_biUnion (hfib_disj.subset (subset_univ _)),
        ← Finset.sum_union hI_disj, hI_un]; exact hsum_fib
  have hR_le : R.card ≤ 2 * Δ := by omega
  have hW1_ne : W1.Nonempty := card_pos.mp (by omega)
  have hfib_le : ∀ i : Fin s, (fib i).card ≤ Δ + 1 := by
    intro i
    have hother : s - 1 ≤ ∑ j ∈ Finset.univ.erase i, (fib j).card := by
      calc s - 1 = ∑ _j ∈ Finset.univ.erase i, 1 := by
            rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        _ ≤ _ := Finset.sum_le_sum fun j _ => hfib_ne j
    have hsplit := Finset.add_sum_erase Finset.univ (fun j => (fib j).card) (mem_univ i)
    have htot : (fib i).card + ∑ j ∈ Finset.univ.erase i, (fib j).card = s + Δ := by
      rw [hsplit]; exact hsum_fib
    omega
  have hw1_full : ∀ w ∈ W1, ∀ u ∈ insert z S, G.Adj w u := by
    intro w hw
    simp only [W1, mem_biUnion, I1, mem_filter, mem_univ, true_and] at hw
    obtain ⟨i, hi1, hwi⟩ := hw; obtain ⟨⟨hwz, hwS⟩, hfw⟩ := (mem_filter.mp hwi).2
    have hsub : G.neighborFinset w ⊆ insert z S := fun x hx => by
      have hadj : G.Adj w x := (G.mem_neighborFinset w x).mp hx
      by_cases hxz : x = z
      · rw [hxz]; exact mem_insert_self z S
      · by_cases hxS : x ∈ S
        · exact mem_insert_of_mem hxS
        · exfalso
          have hxi : x ∈ fib i := mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨w, hwz, hwS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfw⟩
          have hpair : ({w, x} : Finset V) ⊆ fib i := fun y hy => by
            rcases mem_insert.mp hy with hyeq | hy'
            · rw [hyeq]; exact hwi
            · rw [mem_singleton.mp hy']; exact hxi
          have := card_le_card hpair; rw [card_pair hadj.ne] at this; omega
    have hcard_eq : (G.neighborFinset w).card = (insert z S).card := by
      have h1 := card_le_card hsub; have h2 := hrest w hwz
      rw [← G.card_neighborFinset_eq_degree] at h2; rw [card_insert_of_notMem hzS] at h1 ⊢; omega
    have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
    intro u hu; rw [← heq] at hu; exact (G.mem_neighborFinset w u).mp hu
  have hR_degS : ∀ v ∈ R, s - Δ - 1 ≤ (G.neighborFinset v ∩ S).card := by
    intro v hv
    simp only [R, mem_biUnion, I2, mem_filter, mem_univ, true_and] at hv
    obtain ⟨i, _, hvi⟩ := hv; obtain ⟨⟨hvz, hvS⟩, hfv⟩ := (mem_filter.mp hvi).2
    have hsub : G.neighborFinset v ⊆ ((fib i).erase v) ∪ insert z (G.neighborFinset v ∩ S) := fun x hx => by
      have hadj : G.Adj v x := (G.mem_neighborFinset v x).mp hx
      by_cases hxz : x = z
      · rw [hxz]; exact mem_union_right _ (mem_insert_self z _)
      · by_cases hxS : x ∈ S
        · exact mem_union_right _ (mem_insert_of_mem (mem_inter.mpr ⟨hx, hxS⟩))
        · refine mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm, ?_⟩)
          exact mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨v, hvz, hvS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfv⟩
    have hdeg := hrest v hvz; rw [← G.card_neighborFinset_eq_degree] at hdeg
    have hle := card_le_card hsub; have h1 := card_union_le ((fib i).erase v) (insert z (G.neighborFinset v ∩ S))
    have h2 := card_insert_le (a := z) (s := G.neighborFinset v ∩ S); rw [card_erase_of_mem hvi] at h1
    have h3 := hfib_le i; omega
  have hmiss : ∀ v ∈ R, (S.filter (fun a => ¬ G.Adj a v)).card ≤ Δ := by
    intro v hv; have h1 := hR_degS v hv
    have h2 : S.filter (fun a => G.Adj a v) = G.neighborFinset v ∩ S := by
      ext a; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
    have h3 := Finset.card_filter_add_card_filter_not (s := S) (p := fun a => G.Adj a v)
    rw [h2] at h3; omega
  by_cases hΔeq1 : Δ = 1
  · have hsum2 : (∑ i ∈ I1, (fib i).card) + (∑ i ∈ I2, (fib i).card) = s + Δ := by
      rw [← Finset.sum_union hI_disj, hI_un]; exact hsum_fib
    have h1 : (∑ i ∈ I1, (fib i).card) = I1.card := by
      have hh : (∑ i ∈ I1, (fib i).card) = ∑ _i ∈ I1, (1:ℕ) :=
        Finset.sum_congr rfl fun i hi => (mem_filter.mp hi).2
      rw [hh, Finset.sum_const, smul_eq_mul, mul_one]
    have h2 : (∑ i ∈ I2, (fib i).card) = 2 * I2.card := by
      have hle : (∑ i ∈ I2, (fib i).card) ≤ ∑ _i ∈ I2, (2:ℕ) :=
        Finset.sum_le_sum fun i hi => by have hl := hfib_le i; omega
      have hge : (∑ _i ∈ I2, (2:ℕ)) ≤ ∑ i ∈ I2, (fib i).card :=
        Finset.sum_le_sum fun i hi => (mem_filter.mp hi).2
      have e1 : (∑ _i ∈ I2, (2:ℕ)) = 2 * I2.card := by
        rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      omega
    have hkey : I1.card + 2 * I2.card = s + Δ := by rw [← h1, ← h2]; exact hsum2
    have hk2 : I1.card + 2 * I2.card = I1.card + (I2.card + Δ) := by
      rw [hkey, ← Nat.add_assoc, hI_part]
    have hcancel : 2 * I2.card = I2.card + Δ := Nat.add_left_cancel hk2
    have hI2_1 : I2.card = 1 := by omega
    have hR_2 : R.card = 2 := by omega
    have hW1_eq : W1.card = s - 1 := by omega
    obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hI2_1
    have hR_fib : R = fib i0 := by dsimp only [R]; rw [hi0, Finset.singleton_biUnion]
    obtain ⟨rx, ry, hrxry, hR_pair⟩ := Finset.card_eq_two.mp hR_2
    have hrx_R : rx ∈ R := by rw [hR_pair]; simp
    have hry_R : ry ∈ R := by rw [hR_pair]; simp
    have hNz_eq : G.neighborFinset z = W1 := by
      have hsub : W1 ⊆ G.neighborFinset z := fun w hw => (G.mem_neighborFinset z w).mpr (hw1_full w hw z (mem_insert_self z S)).symm
      have hle := card_le_card hsub; rw [G.card_neighborFinset_eq_degree] at hle
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [G.card_neighborFinset_eq_degree]; omega)).symm
    have hrz_not : ∀ r ∈ R, ¬ G.Adj z r := fun r hr hadj => by
      have hrW : r ∈ W1 := hNz_eq ▸ (G.mem_neighborFinset z r).mpr hadj
      simp only [W1, R, mem_biUnion] at hrW hr
      obtain ⟨i1, hi1, hr1⟩ := hrW; obtain ⟨i2, hi2, hr2⟩ := hr
      have hne : i1 ≠ i2 := fun h => (Finset.disjoint_left.mp hI_disj) hi1 (h ▸ hi2)
      exact (Finset.disjoint_left.mp (hfib_disj (mem_univ i1) (mem_univ i2) hne)) hr1 hr2
    have hR_full : ∀ r ∈ R, G.neighborFinset r = (R.erase r) ∪ S := by
      intro r hr
      have hri : r ∈ fib i0 := hR_fib ▸ hr
      obtain ⟨⟨hrz, hrS⟩, hfr⟩ := (mem_filter.mp hri).2
      have hsub : G.neighborFinset r ⊆ (R.erase r) ∪ S := fun x hx => by
        have hadj : G.Adj r x := (G.mem_neighborFinset r x).mp hx
        by_cases hxz : x = z
        · exact absurd (hxz ▸ hadj).symm (hrz_not r hr)
        · by_cases hxS : x ∈ S
          · exact mem_union_right _ hxS
          · refine mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm, ?_⟩)
            rw [hR_fib]; exact mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨r, hrz, hrS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfr⟩
      have hdisjRS : Disjoint (R.erase r) S := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        have hxR : x ∈ R := (mem_erase.mp hx1).2
        simp only [R, mem_biUnion, fib, mem_filter] at hxR
        obtain ⟨_, _, _, ⟨_, hnS⟩, _⟩ := hxR; exact hnS hx2
      have hdeg := hrest r hrz; rw [← G.card_neighborFinset_eq_degree] at hdeg
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [card_union_of_disjoint hdisjRS, card_erase_of_mem hr]; omega
    have hadj_rxry : G.Adj rx ry := by
      have : ry ∈ (R.erase rx) ∪ S := mem_union_left _ (mem_erase.mpr ⟨hrxry.symm, hry_R⟩)
      rw [← hR_full rx hrx_R] at this; exact (G.mem_neighborFinset rx ry).mp this
    have hadj_ryS : ∀ x ∈ S, G.Adj ry x := fun x hx => by
      have : x ∈ (R.erase ry) ∪ S := mem_union_right _ hx
      rw [← hR_full ry hry_R] at this; exact (G.mem_neighborFinset ry x).mp this
    have hdisjSW1 : Disjoint S W1 := by
      rw [Finset.disjoint_left]; intro x hxS hxW
      simp only [W1, mem_biUnion, fib, mem_filter] at hxW
      obtain ⟨_, _, _, ⟨_, hnS⟩, _⟩ := hxW; exact hnS hxS
    have hore_SW1 : ∀ x ∈ S, ∀ y ∈ W1, ¬ G.Adj x y → (s - 1) + 1 ≤ (G.neighborFinset x ∩ W1).card + (G.neighborFinset y ∩ S).card :=
      fun x hx y hy hna => absurd (hw1_full y hy x (mem_insert_of_mem hx)).symm hna
    obtain ⟨fx, fy, hfx_inj, hfy_inj, hfx_S, hfy_W1, hs1, hs2⟩ :=
      bipartite_hamCycle_of_ore G S W1 hdisjSW1 (k := s - 1) (by omega) hScard hW1_eq hore_SW1
    obtain ⟨P, hP0, hPl, hPSW⟩ := bipartiteCycle_path_xy G S W1 hdisjSW1 (by omega) fx fy hfx_inj hfy_inj hfx_S hfy_W1 hs1 hs2 ⟨0, by omega⟩
    have hrx_not : ∀ v ∈ S ∪ W1, v ≠ rx := fun v hv h => by
      rcases mem_union.mp hv with hS | hW
      · simp only [R, mem_biUnion, fib, mem_filter] at hrx_R
        obtain ⟨_, _, _, ⟨_, hnS⟩, _⟩ := hrx_R; exact hnS (h ▸ hS)
      · simp only [W1, R, mem_biUnion] at hW hrx_R
        obtain ⟨i1, hi1, hr1⟩ := hW; obtain ⟨i2, hi2, hr2⟩ := hrx_R
        exact (Finset.disjoint_left.mp (hfib_disj (mem_univ i1) (mem_univ i2) (fun he => (Finset.disjoint_left.mp hI_disj) hi1 (he ▸ hi2)))) (h ▸ hr1) hr2
    have hry_not : ∀ v ∈ S ∪ W1, v ≠ ry := fun v hv h => by
      rcases mem_union.mp hv with hS | hW
      · simp only [R, mem_biUnion, fib, mem_filter] at hry_R
        obtain ⟨_, _, _, ⟨_, hnS⟩, _⟩ := hry_R; exact hnS (h ▸ hS)
      · simp only [W1, R, mem_biUnion] at hW hry_R
        obtain ⟨i1, hi1, hr1⟩ := hW; obtain ⟨i2, hi2, hr2⟩ := hry_R
        exact (Finset.disjoint_left.mp (hfib_disj (mem_univ i1) (mem_univ i2) (fun he => (Finset.disjoint_left.mp hI_disj) hi1 (he ▸ hi2)))) (h ▸ hr1) hr2
    have hz_not : ∀ v ∈ S ∪ W1, v ≠ z := fun v hv h => by
      rcases mem_union.mp hv with hS | hW
      · exact hzS (h ▸ hS)
      · simp only [W1, mem_biUnion, fib, mem_filter] at hW
        obtain ⟨_, _, _, ⟨hz, _⟩, _⟩ := hW; exact hz h
    let Q1 := P.consHead ry (fun i => hry_not _ (hPSW i)) (by rw [hP0]; exact hadj_ryS _ (hfx_S _))
    let Q2 := Q1.consHead rx (fun i => by
      dsimp only [Q1, PathVec.consHead]; split_ifs; exact hrxry.symm; exact hrx_not _ (hPSW _))
      (by dsimp only [Q1, PathVec.consHead]; simp; exact hadj_rxry)
    have hQ2l : Q2.f (Fin.last _) = P.f (Fin.last _) := by
      dsimp only [Q2, Q1, PathVec.consHead]
      have h1 : ¬ ((Fin.last (2 * (s - 1) - 1 + 1 + 1)).1 = 0) := by simp
      have h2 : ¬ ((Fin.last (2 * (s - 1) - 1 + 1 + 1)).1 - 1 = 0) := by simp
      simp only [h1, h2, ↓reduceDIte]; congr 1
    let Q3 := Q2.snocTail z (fun i => by
      dsimp only [Q2, Q1, PathVec.consHead]; split_ifs
      · exact fun h => by simp only [R, mem_biUnion, fib, mem_filter] at hrx_R; obtain ⟨_, _, _, ⟨hz, _⟩, _⟩ := hrx_R; exact hz h
      · exact fun h => by simp only [R, mem_biUnion, fib, mem_filter] at hry_R; obtain ⟨_, _, _, ⟨hz, _⟩, _⟩ := hry_R; exact hz h
      · exact hz_not _ (hPSW _))
      (by rw [hQ2l, hPl]; exact hw1_full _ (hfy_W1 _) z (mem_insert_self z S))
    exact isTraceable_of_pathVec_card G Q3 (by omega)
  · exfalso
    obtain ⟨w1, hw1⟩ := hW1_ne
    have hdom_all : ∀ (X : Finset V), X.Nonempty → X ⊆ S → X.card + (R.filter (fun v => ∀ x ∈ X, ¬ G.Adj x v)).card + 1 ≤ Δ → False := by
      intro X hXne hXS hbound
      let M := R.filter (fun v => ∀ x ∈ X, ¬ G.Adj x v)
      have hMc : M.card = (R.filter (fun v => ∀ x ∈ X, ¬ G.Adj x v)).card := rfl
      have hpick_ex : ∀ v ∈ M, ∃ y ∈ S, G.Adj v y := fun v hv => by
        have hpos : 0 < (G.neighborFinset v ∩ S).card := by have := hR_degS v (mem_filter.mp hv).1; omega
        obtain ⟨y, hy⟩ := card_pos.mp hpos
        exact ⟨y, (mem_inter.mp hy).2, (G.mem_neighborFinset v y).mp (mem_inter.mp hy).1⟩
      obtain ⟨x0, hx0⟩ := hXne
      let pick : V → V := fun v => if h : v ∈ M then (hpick_ex v h).choose else x0
      let D : Finset V := insert w1 (X ∪ M.image pick)
      have hD_card : D.card ≤ Δ := by
        have h1 := card_insert_le (a := w1) (s := X ∪ M.image pick)
        have h2 := card_union_le X (M.image pick)
        have h3 := card_image_le (s := M) (f := pick)
        dsimp only [D]; omega
      have hD_conn : IsConnectedSet G D := by
        have h0 : IsConnectedSet G ({w1} : Finset V) := ⟨⟨w1, mem_singleton_self w1⟩, fun a ha b hb => by
          rw [mem_singleton.mp ha, mem_singleton.mp hb]; exact rIn_refl G _ (mem_singleton_self w1)⟩
        have hun := isConnectedSet_union_of_each_adj G h0 (E := X ∪ M.image pick) fun e he => by
          have heS : e ∈ S := by
            rcases mem_union.mp he with heX | heM
            · exact hXS heX
            · obtain ⟨v, hvM, rfl⟩ := mem_image.mp heM
              dsimp only [pick]; rw [dif_pos hvM]; exact (hpick_ex v hvM).choose_spec.1
          exact ⟨w1, mem_singleton_self w1, Or.inr (hw1_full w1 hw1 e (mem_insert_of_mem heS)).symm⟩
        convert hun using 1; ext a; simp [D, or_comm]
      have hD_dom : IsDomSet G D := by
        intro v
        by_cases hvz : v = z
        · exact ⟨w1, mem_insert_self w1 _, by rw [hvz]; exact mem_insert_of_mem ((G.mem_neighborFinset z w1).mpr (hw1_full w1 hw1 z (mem_insert_self z S)).symm)⟩
        · by_cases hvS : v ∈ S
          · exact ⟨w1, mem_insert_self w1 _, mem_insert_of_mem ((G.mem_neighborFinset v w1).mpr (hw1_full w1 hw1 v (mem_insert_of_mem hvS)).symm)⟩
          · have hvin : v ∈ W1 ∪ R := by
              have hfib : v ∈ Finset.univ.biUnion fib := by
                have := hunion_eq ▸ mem_univ v
                rcases mem_union.mp this with h1 | h2
                · exact h1
                · exfalso; rcases mem_insert.mp h2 with hveq | hS; exact hvz hveq; exact hvS hS
              obtain ⟨i, _, hvi⟩ := mem_biUnion.mp hfib
              by_cases h1 : (fib i).card = 1
              · exact mem_union_left _ (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, h1⟩, hvi⟩)
              · have := hfib_ne i
                exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, by omega⟩, hvi⟩)
            rcases mem_union.mp hvin with hvW1 | hvR
            · exact ⟨x0, mem_insert_of_mem (mem_union_left _ hx0),
                mem_insert_of_mem ((G.mem_neighborFinset v x0).mpr (hw1_full v hvW1 x0 (mem_insert_of_mem (hXS hx0))))⟩
            · by_cases hex : ∃ x ∈ X, G.Adj x v
              · obtain ⟨x, hxX, hxv⟩ := hex
                exact ⟨x, mem_insert_of_mem (mem_union_left _ hxX), mem_insert_of_mem ((G.mem_neighborFinset v x).mpr hxv.symm)⟩
              · push Not at hex
                have hvM : v ∈ M := mem_filter.mpr ⟨hvR, hex⟩
                have hadj : G.Adj v (pick v) := by dsimp only [pick]; rw [dif_pos hvM]; exact (hpick_ex v hvM).choose_spec.2
                exact ⟨pick v, mem_insert_of_mem (mem_union_right _ (mem_image_of_mem pick hvM)),
                  mem_insert_of_mem ((G.mem_neighborFinset v _).mpr hadj)⟩
      have hls := ls_ge_of_cds G D hD_conn hD_dom
      have hle : (2 * s : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
        exact_mod_cast (show 2 * s ≤ Fintype.card V - D.card by omega)
      linarith
    rcases (show Δ = 2 ∨ Δ = 3 ∨ Δ = 4 by omega) with rfl | rfl | rfl
    · obtain ⟨x1, hx1S, hM0⟩ := exists_single_avg G S R (r := 2) (m := 0) hmiss (by omega)
      have hM' : (R.filter (fun v => ∀ x ∈ ({x1} : Finset V), ¬ G.Adj x v)).card ≤ 0 := by
        convert hM0 using 2; ext v; simp
      exact hdom_all {x1} ⟨x1, mem_singleton_self x1⟩ (singleton_subset_iff.mpr hx1S) (by rw [card_singleton]; omega)
    · obtain ⟨x1, hx1S, x2, hx2S, hne, hM0⟩ := exists_ordered_pair_avg G S S R (Subset.refl S) (r := 3) (m := 0) hmiss (by
        have h1 : R.card * 6 ≤ 6 * 6 := Nat.mul_le_mul_right 6 hR_le
        have h2 : 7 * 6 ≤ S.card * (S.card - 1) := Nat.mul_le_mul (by omega) (by omega)
        omega)
      have hM' : (R.filter (fun v => ∀ x ∈ ({x1, x2} : Finset V), ¬ G.Adj x v)).card ≤ 0 := by
        convert hM0 using 2; ext v; simp [and_comm]
      exact hdom_all {x1, x2} ⟨x1, mem_insert_self x1 {x2}⟩ (insert_subset hx1S (singleton_subset_iff.mpr hx2S))
        (by rw [card_pair hne]; omega)
    · obtain ⟨x1, hx1S, x2, hx2S, hne, hM1⟩ := exists_ordered_pair_avg G S S R (Subset.refl S) (r := 4) (m := 1) hmiss (by
        have h1 : R.card * 12 ≤ 8 * 12 := Nat.mul_le_mul_right 12 hR_le
        have h2 : 8 * 7 ≤ S.card * (S.card - 1) := Nat.mul_le_mul (by omega) (by omega)
        omega)
      have hM' : (R.filter (fun v => ∀ x ∈ ({x1, x2} : Finset V), ¬ G.Adj x v)).card ≤ 1 := by
        convert hM1 using 2; ext v; simp [and_comm]
      exact hdom_all {x1, x2} ⟨x1, mem_insert_self x1 {x2}⟩ (insert_subset hx1S (singleton_subset_iff.mpr hx2S))
        (by rw [card_pair hne]; omega)

/-- **Unconditional `n ∈ [2s+1, 2s+4]` closure for `10 ≤ s ≤ 13`** (the `10 ≤ s`
    lowering of `delZ_close_2s1_to_2s4_uncond`, using `delZ_smallDelta_a0_s10`). -/
theorem delZ_close_2s1_to_2s4_uncond_s10 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s : ℕ} (hs : 10 ≤ s)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hdz : G.degree z < s)
    (hn_lo : 2 * s + 1 ≤ Fintype.card V)
    (hn_hi : Fintype.card V ≤ 2 * s + 4)
    (hLs : Ls G < 2 * (s : ℝ)) :
    IsTraceable G := by
  by_cases htough : IsOneTough (G.induce {v : V | v ≠ z})
  · exact delZ_close_2s1_to_2s4 G hConn z (by omega) hrest hdz hn_lo hn_hi htough hLs
  · set Δ := Fintype.card V - 2 * s with hΔ_def
    have hΔ1 : 1 ≤ Δ := by omega
    have hΔ4 : Δ ≤ 4 := by omega
    have hn_eq : Fintype.card V = 2 * s + Δ := by omega
    unfold IsOneTough at htough; push Not at htough
    obtain ⟨S', hS'_ne, f', hf', hno'⟩ := htough
    let S : Finset V := S'.map ⟨Subtype.val, Subtype.val_injective⟩
    have hzS : z ∉ S := fun h => by
      obtain ⟨⟨x, hx⟩, _, hxeq⟩ := mem_map.mp h; exact hx hxeq
    have hScard_eq : S.card = S'.card := card_map _
    have hS_ne : S.Nonempty := ⟨hS'_ne.choose.1, mem_map.mpr ⟨hS'_ne.choose, hS'_ne.choose_spec, rfl⟩⟩
    have hmem_S : ∀ w : V, (hw : w ≠ z) → (w ∈ S ↔ (⟨w, hw⟩ : {v : V | v ≠ z}) ∈ S') := fun w hw => by
      simp only [S, mem_map, Function.Embedding.coeFn_mk, Subtype.exists]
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
    have hS_ub : S.card ≤ s + 1 := by
      have hsurj_le : S.card + 1 ≤ Fintype.card V - 1 - S.card := by
        have hcard_dom : Fintype.card {w : V // w ≠ z ∧ w ∉ S} = Fintype.card V - 1 - S.card := by
          rw [Fintype.card_subtype]
          have heq : (Finset.univ.filter (fun w : V => w ≠ z ∧ w ∉ S)) = Finset.univ \ insert z S := by
            ext w; simp [mem_sdiff, mem_insert, not_or]
          rw [heq, Finset.card_sdiff_of_subset (subset_univ _), card_univ, card_insert_of_notMem hzS]; omega
        have hle := Fintype.card_le_of_surjective f hf
        rw [Fintype.card_fin, hcard_dom] at hle; exact hle
      omega
    by_cases hk1 : S.card = 1
    · let f2 : {w : V // w ≠ z ∧ w ∉ S} → Fin 2 := fun w => Fin.cast (by omega : S.card + 1 = 2) (f w)
      have hf2 : Function.Surjective f2 := fun i => by
        obtain ⟨w, hw⟩ := hf (Fin.cast (by omega : 2 = S.card + 1) i)
        exact ⟨w, by dsimp only [f2]; rw [hw]; exact Fin.ext (by simp)⟩
      have hno2 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f2 u = f2 v := fun u v huv => by
        dsimp only [f2]; rw [hno u v huv]
      exact delZ_smallDelta_k1 G hConn z (by omega) hΔ1 hΔ4 hn_eq hrest hLs S hzS hk1 f2 hf2 hno2
    · by_cases hmid : S.card ≤ s - 2
      · exfalso
        exact delZ_smallDelta_k_mid_absurd G z (by omega) hΔ4 hn_eq hrest S hzS (by have h := Finset.card_pos.mpr hS_ne; omega) hmid f hf hno
      · by_cases ha0 : S.card = s - 1
        · let f0 : {w : V // w ≠ z ∧ w ∉ S} → Fin s := fun w => Fin.cast (by omega : S.card + 1 = s) (f w)
          have hf0 : Function.Surjective f0 := fun i => by
            obtain ⟨w, hw⟩ := hf (Fin.cast (by omega : s = S.card + 1) i)
            exact ⟨w, by dsimp only [f0]; rw [hw]; exact Fin.ext (by simp)⟩
          have hno0 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f0 u = f0 v := fun u v huv => by
            dsimp only [f0]; rw [hno u v huv]
          exact delZ_smallDelta_a0_s10 G z (by omega) hΔ1 hΔ4 hn_eq hrest hdz hLs S hzS ha0 f0 hf0 hno0
        · by_cases ha1 : S.card = s
          · let f1 : {w : V // w ≠ z ∧ w ∉ S} → Fin (s + 1) := fun w => Fin.cast (by omega : S.card + 1 = s + 1) (f w)
            have hf1 : Function.Surjective f1 := fun i => by
              obtain ⟨w, hw⟩ := hf (Fin.cast (by omega : s + 1 = S.card + 1) i)
              exact ⟨w, by dsimp only [f1]; rw [hw]; exact Fin.ext (by simp)⟩
            have hno1 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f1 u = f1 v := fun u v huv => by
              dsimp only [f1]; rw [hno u v huv]
            exact delZ_smallDelta_a1 G hConn z (by omega) hΔ1 hΔ4 hn_eq hrest hdz hLs S hzS ha1 f1 hf1 hno1
          · have ha2 : S.card = s + 1 := by omega
            have hΔeq4 : Δ = 4 := by
              have hsurj_le : S.card + 1 ≤ Fintype.card V - 1 - S.card := by
                have hcard_dom : Fintype.card {w : V // w ≠ z ∧ w ∉ S} = Fintype.card V - 1 - S.card := by
                  rw [Fintype.card_subtype]
                  have heq : (Finset.univ.filter (fun w : V => w ≠ z ∧ w ∉ S)) = Finset.univ \ insert z S := by
                    ext w; simp [mem_sdiff, mem_insert, not_or]
                  rw [heq, Finset.card_sdiff_of_subset (subset_univ _), card_univ, card_insert_of_notMem hzS]; omega
                have hle := Fintype.card_le_of_surjective f hf
                rw [Fintype.card_fin, hcard_dom] at hle; exact hle
              omega
            let f2 : {w : V // w ≠ z ∧ w ∉ S} → Fin (s + 2) := fun w => Fin.cast (by omega : S.card + 1 = s + 2) (f w)
            have hf2 : Function.Surjective f2 := fun i => by
              obtain ⟨w, hw⟩ := hf (Fin.cast (by omega : s + 2 = S.card + 1) i)
              exact ⟨w, by dsimp only [f2]; rw [hw]; exact Fin.ext (by simp)⟩
            have hno2 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f2 u = f2 v := fun u v huv => by
              dsimp only [f2]; rw [hno u v huv]
            exact delZ_smallDelta_a2 G hConn z (by omega) (by omega) hrest hdz hLs S hzS ha2 f2 hf2 hno2

end WOWII190
