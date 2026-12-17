import WOWII190.R38_S5_k6

/-!
# R38_S5_k7.lean — k = 7 engine (extracted from R38_S5_k6k7.lean L1086-2220)

Depends on `WOWII190.R38_S5_k6` for the Section 0 helpers (now public).
-/

set_option maxHeartbeats 4000000

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]


lemma delZ_k7_s5_14to17 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {Δ : ℕ}
    (hΔ6 : 6 ≤ Δ) (hΔ7 : Δ ≤ 7) (hn : Fintype.card V = 10 + Δ)
    (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v)
    (hdz : G.degree z < 5) (hLs : Ls G < 10)
    (S : Finset V) (hzS : z ∉ S) (hScard : S.card = 7)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 8)
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    IsTraceable G := by
  classical
  let fib : Fin 8 → Finset V := fun i =>
    Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = i)
  have hfib_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 8)) fib := by
    intro i _ j _ hij; change Disjoint (fib i) (fib j); rw [Finset.disjoint_left]
    intro w hw1 hw2; simp only [fib, mem_filter, mem_univ, true_and] at hw1 hw2
    exact hij (hw1.choose_spec.symm.trans hw2.choose_spec)
  have hfib_ne : ∀ i : Fin 8, 1 ≤ (fib i).card := fun i => by
    obtain ⟨u, hu⟩ := hf i; exact card_pos.mpr ⟨u.1, mem_filter.mpr ⟨mem_univ u.1, u.2, hu⟩⟩
  have hunion_eq : (Finset.univ.biUnion fib) ∪ insert z S = Finset.univ := by
    ext w; simp only [mem_union, mem_biUnion, mem_univ, true_and, mem_insert, iff_true]
    by_cases hwz : w = z; exact Or.inr (Or.inl hwz)
    by_cases hwS : w ∈ S; exact Or.inr (Or.inr hwS)
    exact Or.inl ⟨f ⟨w, hwz, hwS⟩, mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩, rfl⟩⟩
  have hdisj_zS : Disjoint (Finset.univ.biUnion fib) (insert z S) := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    simp only [mem_biUnion, mem_univ, true_and, fib, mem_filter] at hw1
    obtain ⟨_, ⟨hwz, hwS⟩, _⟩ := hw1
    rcases mem_insert.mp hw2 with hweq | hwS'; exact hwz hweq; exact hwS hwS'
  have hsum_fib : ∑ i : Fin 8, (fib i).card = 2 + Δ := by
    have h := congrArg Finset.card hunion_eq
    rw [card_union_of_disjoint hdisj_zS, card_biUnion hfib_disj, card_insert_of_notMem hzS, card_univ] at h
    omega
  let I1 : Finset (Fin 8) := Finset.univ.filter (fun i => (fib i).card = 1)
  let I2 : Finset (Fin 8) := Finset.univ.filter (fun i => 2 ≤ (fib i).card)
  have hI_disj : Disjoint I1 I2 := by
    rw [Finset.disjoint_left]; intro i h1 h2; simp only [I1, I2, mem_filter] at h1 h2; omega
  have hI_un : I1 ∪ I2 = Finset.univ := by
    ext i; simp only [mem_union, I1, I2, mem_filter, mem_univ, true_and, iff_true]
    have := hfib_ne i; omega
  have hI_part : I1.card + I2.card = 8 := by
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
  have hW1_R_sum : W1.card + R.card = 2 + Δ := by
    rw [card_biUnion (hfib_disj.subset (subset_univ _)), card_biUnion (hfib_disj.subset (subset_univ _)),
        ← Finset.sum_union hI_disj, hI_un]; exact hsum_fib
  have hI2_le : I2.card ≤ Δ - 6 := by omega
  have hzW1 : z ∉ W1 := fun h => by
    simp only [W1, mem_biUnion, fib, mem_filter] at h; obtain ⟨_, _, _, ⟨hz, _⟩, _⟩ := h; exact hz rfl
  have hzR : z ∉ R := fun h => by
    simp only [R, mem_biUnion, fib, mem_filter] at h; obtain ⟨_, _, _, ⟨hz, _⟩, _⟩ := h; exact hz rfl
  have hdisjSW1 : Disjoint S W1 := by
    rw [Finset.disjoint_left]; intro x hxS hxW
    simp only [W1, mem_biUnion, fib, mem_filter] at hxW; obtain ⟨_, _, _, ⟨_, hnS⟩, _⟩ := hxW; exact hnS hxS
  have hdisjSR : Disjoint S R := by
    rw [Finset.disjoint_left]; intro x hxS hxR
    simp only [R, mem_biUnion, fib, mem_filter] at hxR; obtain ⟨_, _, _, ⟨_, hnS⟩, _⟩ := hxR; exact hnS hxS
  have hdisjW1R : Disjoint W1 R := by
    rw [Finset.disjoint_left]; intro x hxW hxR
    simp only [W1, R, mem_biUnion] at hxW hxR
    obtain ⟨i1, hi1, h1⟩ := hxW; obtain ⟨i2, hi2, h2⟩ := hxR
    exact (Finset.disjoint_left.mp (hfib_disj (mem_univ i1) (mem_univ i2)
      (fun h => (Finset.disjoint_left.mp hI_disj) hi1 (h ▸ hi2)))) h1 h2
  have hpart_all : ∀ v : V, v = z ∨ v ∈ S ∨ v ∈ W1 ∨ v ∈ R := fun v => by
    by_cases hvz : v = z; exact Or.inl hvz
    by_cases hvS : v ∈ S; exact Or.inr (Or.inl hvS)
    have hfib : v ∈ Finset.univ.biUnion fib := by
      have := hunion_eq ▸ mem_univ v
      rcases mem_union.mp this with h1 | h2; exact h1
      exfalso; rcases mem_insert.mp h2 with hveq | hS; exact hvz hveq; exact hvS hS
    obtain ⟨i, _, hvi⟩ := mem_biUnion.mp hfib
    by_cases h1 : (fib i).card = 1
    · exact Or.inr (Or.inr (Or.inl (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, h1⟩, hvi⟩)))
    · have := hfib_ne i
      exact Or.inr (Or.inr (Or.inr (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, by omega⟩, hvi⟩)))
  have hW1_nbr : ∀ w ∈ W1, G.neighborFinset w ⊆ insert z S := fun w hw => by
    simp only [W1, mem_biUnion, I1, mem_filter, mem_univ, true_and] at hw
    obtain ⟨i, _, hwi⟩ := hw; obtain ⟨⟨hwz, hwS⟩, hfw⟩ := (mem_filter.mp hwi).2
    intro x hx; have hadj : G.Adj w x := (G.mem_neighborFinset w x).mp hx
    by_cases hxz : x = z; rw [hxz]; exact mem_insert_self z S
    by_cases hxS : x ∈ S; exact mem_insert_of_mem hxS
    exfalso
    have hxi : x ∈ fib i := mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨w, hwz, hwS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfw⟩
    have hpair : ({w, x} : Finset V) ⊆ fib i := fun y hy => by
      rcases mem_insert.mp hy with hyeq | hy'; rw [hyeq]; exact hwi; rw [mem_singleton.mp hy']; exact hxi
    have := card_le_card hpair; rw [card_pair hadj.ne] at this; omega
  have hW1_degS : ∀ w ∈ W1, 4 ≤ (G.neighborFinset w ∩ S).card := fun w hw => by
    have hsub : G.neighborFinset w ⊆ insert z (G.neighborFinset w ∩ S) := fun x hx => by
      rcases mem_insert.mp (hW1_nbr w hw hx) with hxz | hxS
      · rw [hxz]; exact mem_insert_self z _
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hx, hxS⟩)
    have h1 := card_le_card hsub; have h2 := card_insert_le (a := z) (s := G.neighborFinset w ∩ S)
    have hdeg := hrest w (fun h => hzW1 (h ▸ hw)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  have hW1_degS_nz : ∀ w ∈ W1, ¬ G.Adj z w → 5 ≤ (G.neighborFinset w ∩ S).card := fun w hw hnz => by
    have hsub : G.neighborFinset w ⊆ G.neighborFinset w ∩ S := fun x hx => by
      rcases mem_insert.mp (hW1_nbr w hw hx) with hxz | hxS
      · exact absurd (hxz ▸ (G.mem_neighborFinset w x).mp hx).symm hnz
      · exact mem_inter.mpr ⟨hx, hxS⟩
    have h1 := card_le_card hsub
    have hdeg := hrest w (fun h => hzW1 (h ▸ hw)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  by_cases hΔ6_eq : Δ = 6
  · -- `Δ = 6`: `W1.card = 8, R = ∅, n = 16`.
    have hR0 : R = ∅ := card_eq_zero.mp (by omega)
    have hW1c : W1.card = 8 := by omega
    by_cases hNzW : ∃ z1 ∈ W1, G.Adj z z1
    · obtain ⟨z1, hz1W, hzz1⟩ := hNzW
      let W' := W1.erase z1
      have hW'c : W'.card = 7 := by rw [card_erase_of_mem hz1W]; omega
      have hdisjSW' : Disjoint S W' := Disjoint.mono_right (erase_subset z1 W1) hdisjSW1
      by_cases hS4 : ∀ x ∈ S, 4 ≤ (G.neighborFinset x ∩ W').card
      · have hore : ∀ x ∈ S, ∀ y ∈ W', ¬ G.Adj x y → 7 + 1 ≤ (G.neighborFinset x ∩ W').card + (G.neighborFinset y ∩ S).card :=
          fun x hx y hy _ => by have h1 := hS4 x hx; have h2 := hW1_degS y (mem_erase.mp hy).2; omega
        obtain ⟨fx, fy, hfx_inj, hfy_inj, hfx_S, hfy_W', hs1, hs2⟩ :=
          bipartite_hamCycle_of_ore G S W' hdisjSW' (k := 7) (by omega) hScard hW'c hore
        have hfx_surj : ∀ y ∈ S, ∃ i : Fin 7, fx i = y := fun y hy => by
          have hsub : Finset.univ.image fx ⊆ S := fun x hx => by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hfx_S i
          have heq : Finset.univ.image fx = S :=
            Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ hfx_inj, Finset.card_univ, Fintype.card_fin]; omega)
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (heq ▸ hy)
          exact ⟨i, hi⟩
        obtain ⟨x0, hx0⟩ := card_pos.mp (by have := hW1_degS z1 hz1W; omega : 0 < (G.neighborFinset z1 ∩ S).card)
        obtain ⟨r, hfxr⟩ := hfx_surj x0 (mem_inter.mp hx0).2
        have hadj_z1r : G.Adj z1 (fx r) := hfxr ▸ (G.mem_neighborFinset z1 x0).mp (mem_inter.mp hx0).1
        obtain ⟨P, hP0, _, hPSW'⟩ := bipartiteCycle_path_xy G S W' hdisjSW' (by omega) fx fy hfx_inj hfy_inj hfx_S hfy_W' hs1 hs2 r
        have hz1_not : ∀ i, P.f i ≠ z1 := fun i h => by
          rcases mem_union.mp (h ▸ hPSW' i) with hS | hW'
          · exact (Finset.disjoint_left.mp hdisjSW1) hS hz1W
          · exact (mem_erase.mp hW').1 rfl
        let Q1 := P.consHead z1 hz1_not (hP0 ▸ hadj_z1r)
        have hz_not : ∀ i, Q1.f i ≠ z := fun i h => by
          dsimp only [Q1, PathVec.consHead] at h; split_ifs at h
          · exact hzW1 (h ▸ hz1W)
          · rcases mem_union.mp (h ▸ hPSW' _) with hS | hW'
            · exact hzS hS
            · exact hzW1 (mem_erase.mp hW').2
        let Q2 := Q1.consHead z hz_not (by simp [Q1, PathVec.consHead]; exact hzz1)
        exact isTraceable_of_pathVec_card G Q2 (by omega)
      · exfalso; push Not at hS4
        obtain ⟨x0, hx0S, hx0_le3⟩ := hS4
        have hW'nz_ge4 : 4 ≤ (W' \ G.neighborFinset z).card := by
          have hs' : G.neighborFinset z ∩ W' ⊆ (G.neighborFinset z).erase z1 := fun w hw =>
            mem_erase.mpr ⟨(mem_erase.mp (mem_inter.mp hw).2).1, (mem_inter.mp hw).1⟩
          have hc := card_le_card hs'
          rw [card_erase_of_mem ((G.mem_neighborFinset z z1).mpr hzz1), G.card_neighborFinset_eq_degree] at hc
          rw [card_sdiff]; omega
        have hb1_ex : 0 < ((W' \ G.neighborFinset z) \ (G.neighborFinset x0 ∩ W')).card := by
          have hc := card_le_card (inter_subset_right : (W' \ G.neighborFinset z) ∩ (G.neighborFinset x0 ∩ W') ⊆ G.neighborFinset x0 ∩ W')
          rw [card_sdiff]; rw [inter_comm] at hc; omega
        obtain ⟨b1, hb1⟩ := card_pos.mp hb1_ex
        have hb1W' : b1 ∈ W' := (mem_sdiff.mp (mem_sdiff.mp hb1).1).1
        have hb1W : b1 ∈ W1 := erase_subset _ _ hb1W'
        have hb1nz : ¬ G.Adj z b1 := fun h => (mem_sdiff.mp (mem_sdiff.mp hb1).1).2 ((G.mem_neighborFinset z b1).mpr h)
        have hb1nx0 : ¬ G.Adj x0 b1 := fun h => (mem_sdiff.mp hb1).2 (mem_inter.mpr ⟨(G.mem_neighborFinset x0 b1).mpr h, hb1W'⟩)
        let Nb1 := G.neighborFinset b1 ∩ S
        have hNb1_sub : Nb1 ⊆ S.erase x0 := fun s hs =>
          mem_erase.mpr ⟨fun h => hb1nx0 (h ▸ ((G.mem_neighborFinset b1 s).mp (mem_inter.mp hs).1).symm), (mem_inter.mp hs).2⟩
        have hNb1_ge5 : 5 ≤ Nb1.card := hW1_degS_nz b1 hb1W hb1nz
        have hNb1_le6 : Nb1.card ≤ 6 := (card_le_card hNb1_sub).trans (by rw [card_erase_of_mem hx0S, hScard])
        have hW'_miss_u2 : ∑ w ∈ W'.erase b1, ((Nb1 \ G.neighborFinset w).powersetCard 2).card ≤ 13 := by
          have hsplit : W'.erase b1 = ((W'.erase b1) ∩ G.neighborFinset z) ∪ ((W'.erase b1) \ G.neighborFinset z) :=
            (inter_union_sdiff_s5 (W'.erase b1) (G.neighborFinset z)).symm
          rw [hsplit, sum_union (disjoint_inter_sdiff_s5 (W'.erase b1) (G.neighborFinset z))]
          have h1 : ∑ w ∈ (W'.erase b1) ∩ G.neighborFinset z, ((Nb1 \ G.neighborFinset w).powersetCard 2).card ≤
              ((W'.erase b1) ∩ G.neighborFinset z).card * 3 :=
            calc _ ≤ ∑ _w ∈ (W'.erase b1) ∩ G.neighborFinset z, 3 := sum_le_sum fun w hw => by
                  have hwW := erase_subset _ _ (erase_subset _ _ (mem_inter.mp hw).1)
                  have hsub : Nb1 \ G.neighborFinset w ⊆ S \ G.neighborFinset w := sdiff_subset_sdiff inter_subset_right Subset.rfl
                  have hc : (Nb1 \ G.neighborFinset w).card ≤ 3 := by
                    have hB1 : (Nb1 \ G.neighborFinset w).card = Nb1.card - (G.neighborFinset w ∩ Nb1).card := card_sdiff
                    have hB2 : (S \ G.neighborFinset w).card = S.card - (G.neighborFinset w ∩ S).card := card_sdiff
                    have hB3 : (Nb1 \ G.neighborFinset w).card ≤ (S \ G.neighborFinset w).card := card_le_card hsub
                    have hB4 := hW1_degS w hwW
                    omega
                  rw [card_powersetCard]; have hch := Nat.choose_le_choose 2 hc; exact hch.trans (by decide)
              _ = _ := by rw [sum_const, smul_eq_mul]
          have h2 : ∑ w ∈ (W'.erase b1) \ G.neighborFinset z, ((Nb1 \ G.neighborFinset w).powersetCard 2).card ≤
              ((W'.erase b1) \ G.neighborFinset z).card :=
            calc _ ≤ ∑ _w ∈ (W'.erase b1) \ G.neighborFinset z, 1 := sum_le_sum fun w hw => by
                  have hwW := erase_subset _ _ (erase_subset _ _ (mem_sdiff.mp hw).1)
                  have hnz : ¬ G.Adj z w := fun h => (mem_sdiff.mp hw).2 ((G.mem_neighborFinset z w).mpr h)
                  have hsub : Nb1 \ G.neighborFinset w ⊆ S \ G.neighborFinset w := sdiff_subset_sdiff inter_subset_right Subset.rfl
                  have hc : (Nb1 \ G.neighborFinset w).card ≤ 2 := by
                    have hB1 : (Nb1 \ G.neighborFinset w).card = Nb1.card - (G.neighborFinset w ∩ Nb1).card := card_sdiff
                    have hB2 : (S \ G.neighborFinset w).card = S.card - (G.neighborFinset w ∩ S).card := card_sdiff
                    have hB3 : (Nb1 \ G.neighborFinset w).card ≤ (S \ G.neighborFinset w).card := card_le_card hsub
                    have hB4 := hW1_degS_nz w hwW hnz
                    omega
                  rw [card_powersetCard]; have hch := Nat.choose_le_choose 2 hc; simp at hch; exact hch
              _ = _ := by rw [sum_const, smul_eq_mul, mul_one]
          have hz_le3 : ((W'.erase b1) ∩ G.neighborFinset z).card ≤ 3 := by
            have hsub : (W'.erase b1) ∩ G.neighborFinset z ⊆ (G.neighborFinset z).erase z1 := fun w hw =>
              mem_erase.mpr ⟨(mem_erase.mp (erase_subset _ _ (mem_inter.mp hw).1)).1, (mem_inter.mp hw).2⟩
            have hc := card_le_card hsub; rw [card_erase_of_mem ((G.mem_neighborFinset z z1).mpr hzz1), G.card_neighborFinset_eq_degree] at hc; omega
          have htot : ((W'.erase b1) ∩ G.neighborFinset z).card + ((W'.erase b1) \ G.neighborFinset z).card = 6 := by
            have h1 : ((W'.erase b1) \ G.neighborFinset z).card =
                (W'.erase b1).card - ((W'.erase b1) ∩ G.neighborFinset z).card := by
              rw [card_sdiff, inter_comm]
            have h2 : (W'.erase b1).card = 6 := by rw [card_erase_of_mem hb1W', hW'c]
            have h3 : ((W'.erase b1) ∩ G.neighborFinset z).card ≤ 6 := by
              rw [← h2]; exact card_le_card inter_subset_left
            omega
          omega
        by_cases hNb1_6 : Nb1.card = 6
        · have hNb1_eq : Nb1 = S.erase x0 := eq_of_subset_of_card_le hNb1_sub (by rw [card_erase_of_mem hx0S, hScard, hNb1_6])
          let Q := insert z1 (insert x0 (W'.erase b1))
          have hAp : (Nb1.powersetCard 2).card = 15 := by rw [card_powersetCard, hNb1_6]; decide
          have hsum_Q : ∑ v ∈ Q, ((Nb1 \ G.neighborFinset v).powersetCard 2).card < 3 * (Nb1.powersetCard 2).card := by
            have hz1_m : ((Nb1 \ G.neighborFinset z1).powersetCard 2).card ≤ 3 := by
              have hsub : Nb1 \ G.neighborFinset z1 ⊆ S \ G.neighborFinset z1 := sdiff_subset_sdiff inter_subset_right Subset.rfl
              have hc : (Nb1 \ G.neighborFinset z1).card ≤ 3 := by
                have hA1 : (Nb1 \ G.neighborFinset z1).card = Nb1.card - (G.neighborFinset z1 ∩ Nb1).card := card_sdiff
                have hA2 : (S \ G.neighborFinset z1).card = S.card - (G.neighborFinset z1 ∩ S).card := card_sdiff
                have hA3 : (Nb1 \ G.neighborFinset z1).card ≤ (S \ G.neighborFinset z1).card := card_le_card hsub
                have hA4 := hW1_degS z1 hz1W
                have hA5 := hNb1_le6
                omega
              rw [card_powersetCard]; have hch := Nat.choose_le_choose 2 hc; exact hch.trans (by decide)
            have hx0_m : ((Nb1 \ G.neighborFinset x0).powersetCard 2).card ≤ 15 := by
              have := card_le_card (powersetCard_mono sdiff_subset : (Nb1 \ G.neighborFinset x0).powersetCard 2 ⊆ Nb1.powersetCard 2); omega
            have h1 := sum_insert (s := insert x0 (W'.erase b1)) (a := z1)
              (f := fun v => ((Nb1 \ G.neighborFinset v).powersetCard 2).card)
              (fun h => by rcases mem_insert.mp h with h1 | h2
                           · exact (Finset.disjoint_left.mp hdisjSW1) hx0S (h1 ▸ hz1W)
                           · exact (mem_erase.mp (erase_subset _ _ h2)).1 rfl)
            have h2 := sum_insert (s := W'.erase b1) (a := x0)
              (f := fun v => ((Nb1 \ G.neighborFinset v).powersetCard 2).card)
              (fun h => (Finset.disjoint_left.mp hdisjSW1) hx0S (erase_subset _ _ (erase_subset _ _ h)))
            dsimp only [Q]; rw [h1, h2]; omega
          obtain ⟨S', hS'mem, hS'lt⟩ := exists_lt_miss_powersetCard_s5 G Nb1 Q 2 3 hsum_Q
          obtain ⟨hS'sub, hS'c⟩ := mem_powersetCard.mp hS'mem
          by_cases hz1_S' : ∃ sz1 ∈ S', G.Adj sz1 z1
          · obtain ⟨sz1, hsz1, hz1_sz1⟩ := hz1_S'
            let D := insert z1 (insert b1 S')
            have hD_c : D.card ≤ 4 := (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by omega)))
            have hD_conn : (G.induce (D : Set V)).Connected :=
              connected_insert_of_adj G (insert b1 S')
                (connected_insert_star G b1 S' fun s hs => (G.mem_neighborFinset b1 s).mp (mem_inter.mp (hS'sub hs)).1)
                z1 sz1 (mem_insert_of_mem hsz1) hz1_sz1
            let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
            have hUncov_sub : Uncov ⊆ Q.filter (fun v => ∀ s ∈ S', ¬ G.Adj s v) := fun v hv => by
              have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
              refine mem_filter.mpr ⟨?_, fun s hs => hvno s (mem_insert_of_mem (mem_insert_of_mem hs))⟩
              rcases hpart_all v with rfl | hvS | hvW | hvR
              · exact absurd hzz1.symm (hvno z1 (mem_insert_self _ _))
              · by_cases hvx0 : v = x0; exact hvx0 ▸ mem_insert_of_mem (mem_insert_self _ _)
                exact absurd ((G.mem_neighborFinset b1 v).mp (mem_inter.mp (hNb1_eq ▸ mem_erase.mpr ⟨hvx0, hvS⟩)).1)
                  (hvno b1 (mem_insert_of_mem (mem_insert_self _ _)))
              · by_cases hvz1 : v = z1; exact absurd (hvz1 ▸ mem_insert_self _ _) hvnotD
                by_cases hvb1 : v = b1; exact absurd (hvb1 ▸ mem_insert_of_mem (mem_insert_self _ _)) hvnotD
                exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hvb1, mem_erase.mpr ⟨hvz1, hvW⟩⟩))
              · rw [hR0] at hvR; exact absurd hvR (notMem_empty v)
            have hUncov_le : Uncov.card ≤ 2 := by have := card_le_card hUncov_sub; omega
            have habs := cds_absorption G hConn D ⟨z1, mem_insert_self _ _⟩ hD_conn
            have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by omega
            have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
            push_cast at h10r
            have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
            linarith
          · -- `z1` misses `S'`, so `z1` hits `x0` AND `S'.card = 2`! Wait: `z1 ∉ Q_uncov` means `z1` ALREADY counted `1` in `Uncov`!
            -- Even simpler: `z1 ∈ Q` missed `S'`, so `(Q.filter ...)` ALREADY contains `z1`! And `z1` has `z1 ~ s*` for `s* ∈ Nb1 \ S'` (`z1` hits `≥ 3` of `Nb1`), wait:
            -- `{z1, b1} ∪ S'` isn't connected unless `z1` hits `S'` or `x0`: if `z1` hits `x0` and `x0` misses `S'`, pick `s* ∈ N(z1) ∩ Nb1` (`D = {z1, s*, b1} ∪ S'`, `5` verts, `Uncov` only `≤ 1` since `z1` was in `≤ 2` misses of `Q`!!)!
            have hz1_Nb1 : (G.neighborFinset z1 ∩ Nb1).Nonempty := by
              have := hW1_degS z1 hz1W
              have hsub : G.neighborFinset z1 ∩ S ⊆ insert x0 (G.neighborFinset z1 ∩ Nb1) := fun s hs => by
                by_cases hsx : s = x0; exact hsx ▸ mem_insert_self _ _
                exact mem_insert_of_mem (mem_inter.mpr ⟨(mem_inter.mp hs).1, hNb1_eq ▸ mem_erase.mpr ⟨hsx, (mem_inter.mp hs).2⟩⟩)
              have h1 := (card_le_card hsub).trans (card_insert_le _ _); exact card_pos.mp (by omega)
            obtain ⟨sz1, hsz1⟩ := hz1_Nb1
            have hsz1_Nb1 := (mem_inter.mp hsz1).2
            have hz1_sz1 : G.Adj sz1 z1 := ((G.mem_neighborFinset z1 sz1).mp (mem_inter.mp hsz1).1).symm
            have hb1_sz1 : G.Adj b1 sz1 := (G.mem_neighborFinset b1 sz1).mp (mem_inter.mp hsz1_Nb1).1
            let D := insert z1 (insert b1 (insert sz1 S'))
            have hD_c : D.card ≤ 5 := (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
              (Nat.succ_le_succ ((card_insert_le _ _).trans (by omega)))))
            have hD_conn : (G.induce (D : Set V)).Connected :=
              connected_insert_of_adj G (insert b1 (insert sz1 S'))
                (connected_insert_star G b1 (insert sz1 S') fun s hs => by
                  rcases mem_insert.mp hs with rfl | hs'; exact hb1_sz1; exact (G.mem_neighborFinset b1 s).mp (mem_inter.mp (hS'sub hs')).1)
                z1 sz1 (mem_insert_of_mem (mem_insert_self _ _)) hz1_sz1
            let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
            have hUncov_sub : Uncov ⊆ (Q.filter (fun v => ∀ s ∈ S', ¬ G.Adj s v)).erase z1 := fun v hv => by
              have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
              refine mem_erase.mpr ⟨fun h => hvnotD (h ▸ mem_insert_self _ _), mem_filter.mpr ⟨?_, fun s hs => hvno s (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hs)))⟩⟩
              rcases hpart_all v with rfl | hvS | hvW | hvR
              · exact absurd hzz1.symm (hvno z1 (mem_insert_self _ _))
              · by_cases hvx0 : v = x0; exact hvx0 ▸ mem_insert_of_mem (mem_insert_self _ _)
                exact absurd ((G.mem_neighborFinset b1 v).mp (mem_inter.mp (hNb1_eq ▸ mem_erase.mpr ⟨hvx0, hvS⟩)).1)
                  (hvno b1 (mem_insert_of_mem (mem_insert_self _ _)))
              · by_cases hvz1 : v = z1; exact absurd (hvz1 ▸ mem_insert_self _ _) hvnotD
                by_cases hvb1 : v = b1; exact absurd (hvb1 ▸ mem_insert_of_mem (mem_insert_self _ _)) hvnotD
                exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hvb1, mem_erase.mpr ⟨hvz1, hvW⟩⟩))
              · rw [hR0] at hvR; exact absurd hvR (notMem_empty v)
            have hz1_in_fil : z1 ∈ Q.filter (fun v => ∀ s ∈ S', ¬ G.Adj s v) := mem_filter.mpr
              ⟨mem_insert_self _ _, fun s hs h => hz1_S' ⟨s, hs, h⟩⟩
            have hUncov_le : Uncov.card ≤ 1 := by
              have := card_le_card hUncov_sub; rw [card_erase_of_mem hz1_in_fil] at this; omega
            have habs := cds_absorption G hConn D ⟨z1, mem_insert_self _ _⟩ hD_conn
            have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by omega
            have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
            push_cast at h10r
            have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
            linarith
        · -- `Nb1.card = 5`: `S \ Nb1 = {x0, x'}` (`2` verts).
          have hNb1_5 : Nb1.card = 5 := by omega
          have hx'_ex : (S.erase x0 \ Nb1).card = 1 := by
            rw [card_sdiff, inter_eq_left.mpr hNb1_sub, card_erase_of_mem hx0S, hScard, hNb1_5]
          obtain ⟨x', hx'⟩ := card_eq_one.mp hx'_ex
          have hx'S : x' ∈ S := erase_subset _ _ (mem_sdiff.mp (hx' ▸ mem_singleton_self x')).1
          have hx'ne : x' ≠ x0 := (mem_erase.mp (mem_sdiff.mp (hx' ▸ mem_singleton_self x')).1).1
          have hx'nNb1 : x' ∉ Nb1 := (mem_sdiff.mp (hx' ▸ mem_singleton_self x')).2
          have hS_part_Nb1 : ∀ s ∈ S, s = x0 ∨ s = x' ∨ s ∈ Nb1 := fun s hs => by
            by_cases hsx0 : s = x0; exact Or.inl hsx0
            by_cases hsn : s ∈ Nb1; exact Or.inr (Or.inr hsn)
            have : s ∈ S.erase x0 \ Nb1 := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hsx0, hs⟩, hsn⟩
            rw [hx', mem_singleton] at this; exact Or.inr (Or.inl this)
          by_cases hxz1 : G.Adj x0 z1
          · -- `x0 ~ z1` (`z1` covers `x0` AND `z`!):
            let Q := insert x' (W'.erase b1)
            have hAp : (Nb1.powersetCard 3).card = 10 := by rw [card_powersetCard, hNb1_5]; decide
            have hsum_Q : ∑ v ∈ Q, ((Nb1 \ G.neighborFinset v).powersetCard 3).card < 2 * (Nb1.powersetCard 3).card := by
              have hW_u3 : ∑ w ∈ W'.erase b1, ((Nb1 \ G.neighborFinset w).powersetCard 3).card ≤ 3 := by
                have hsplit : W'.erase b1 = ((W'.erase b1) ∩ G.neighborFinset z) ∪ ((W'.erase b1) \ G.neighborFinset z) :=
                  (inter_union_sdiff_s5 (W'.erase b1) (G.neighborFinset z)).symm
                rw [hsplit, sum_union (disjoint_inter_sdiff_s5 (W'.erase b1) (G.neighborFinset z))]
                have h1 : ∑ w ∈ (W'.erase b1) ∩ G.neighborFinset z, ((Nb1 \ G.neighborFinset w).powersetCard 3).card ≤ ((W'.erase b1) ∩ G.neighborFinset z).card := by
                  have hle : ∑ w ∈ (W'.erase b1) ∩ G.neighborFinset z, ((Nb1 \ G.neighborFinset w).powersetCard 3).card ≤ ∑ _w ∈ (W'.erase b1) ∩ G.neighborFinset z, (1 : ℕ) := Finset.sum_le_sum fun w hw => by


                    have hwW := erase_subset _ _ (erase_subset _ _ (mem_inter.mp hw).1)
                    have hsub : Nb1 \ G.neighborFinset w ⊆ S \ G.neighborFinset w := sdiff_subset_sdiff inter_subset_right Subset.rfl
                    have hc : (Nb1 \ G.neighborFinset w).card ≤ 3 := by
                      have hB1 : (Nb1 \ G.neighborFinset w).card = Nb1.card - (G.neighborFinset w ∩ Nb1).card := card_sdiff
                      have hB2 : (S \ G.neighborFinset w).card = S.card - (G.neighborFinset w ∩ S).card := card_sdiff
                      have hB3 : (Nb1 \ G.neighborFinset w).card ≤ (S \ G.neighborFinset w).card := card_le_card hsub
                      have hB4 := hW1_degS w hwW
                      omega
                    rw [card_powersetCard]; have hch := Nat.choose_le_choose 3 hc; simp at hch; exact hch
                  rwa [Finset.sum_const, smul_eq_mul, mul_one] at hle
                have h2 : ∑ w ∈ (W'.erase b1) \ G.neighborFinset z, ((Nb1 \ G.neighborFinset w).powersetCard 3).card = 0 :=
                  sum_eq_zero fun w hw => by
                    have hwW := erase_subset _ _ (erase_subset _ _ (mem_sdiff.mp hw).1)
                    have hnz : ¬ G.Adj z w := fun h => (mem_sdiff.mp hw).2 ((G.mem_neighborFinset z w).mpr h)
                    have hsub : Nb1 \ G.neighborFinset w ⊆ S \ G.neighborFinset w := sdiff_subset_sdiff inter_subset_right Subset.rfl
                    have hc : (Nb1 \ G.neighborFinset w).card ≤ 2 := by
                      have hB1 : (Nb1 \ G.neighborFinset w).card = Nb1.card - (G.neighborFinset w ∩ Nb1).card := card_sdiff
                      have hB2 : (S \ G.neighborFinset w).card = S.card - (G.neighborFinset w ∩ S).card := card_sdiff
                      have hB3 : (Nb1 \ G.neighborFinset w).card ≤ (S \ G.neighborFinset w).card := card_le_card hsub
                      have hB4 := hW1_degS_nz w hwW hnz
                      omega
                    rw [card_powersetCard]; have hch := Nat.choose_le_choose 3 hc; simp at hch; exact hch
                have hz_le3 : ((W'.erase b1) ∩ G.neighborFinset z).card ≤ 3 := by
                  have hsub : (W'.erase b1) ∩ G.neighborFinset z ⊆ (G.neighborFinset z).erase z1 := fun w hw =>
                    mem_erase.mpr ⟨(mem_erase.mp (erase_subset _ _ (mem_inter.mp hw).1)).1, (mem_inter.mp hw).2⟩
                  have hc := card_le_card hsub; rw [card_erase_of_mem ((G.mem_neighborFinset z z1).mpr hzz1), G.card_neighborFinset_eq_degree] at hc; omega
                omega
              have hx'_m : ((Nb1 \ G.neighborFinset x').powersetCard 3).card ≤ 10 := by
                have := card_le_card (powersetCard_mono sdiff_subset : (Nb1 \ G.neighborFinset x').powersetCard 3 ⊆ Nb1.powersetCard 3); omega
              have hi3 : ∑ x ∈ (W1.erase z1).erase b1, ((Nb1 \ G.neighborFinset x).powersetCard 3).card ≤ 3 := hW_u3
              rw [sum_insert (fun h => (Finset.disjoint_left.mp hdisjSW1) hx'S (erase_subset _ _ (erase_subset _ _ h)))]
              omega
            obtain ⟨S', hS'mem, hS'lt⟩ := exists_lt_miss_powersetCard_s5 G Nb1 Q 3 2 hsum_Q
            obtain ⟨hS'sub, hS'c⟩ := mem_powersetCard.mp hS'mem
            have hmiss_case : ¬ (∃ sz1 ∈ S', G.Adj z1 sz1) → False := by
              intro hno
              push Not at hno
              have hz1_sub : G.neighborFinset z1 ∩ S ⊆ S \ S' := fun s hs =>
                mem_sdiff.mpr ⟨(mem_inter.mp hs).2, fun h => hno s h ((G.mem_neighborFinset z1 s).mp (mem_inter.mp hs).1)⟩
              have hS'S : (S \ S').card = 4 := by
                have h1 : (S \ S').card = S.card - (S' ∩ S).card := card_sdiff
                have h2 : S' ∩ S = S' := inter_eq_left.mpr (hS'sub.trans inter_subset_right)
                rw [h1, h2, hS'c, hScard]
              have hz1_card : (G.neighborFinset z1 ∩ S).card = 4 :=
                le_antisymm (by rw [← hS'S]; exact card_le_card hz1_sub) (hW1_degS z1 hz1W)
              have hz1_co : G.neighborFinset z1 ∩ S = S \ S' :=
                eq_of_subset_of_card_le hz1_sub (by rw [hz1_card, hS'S])
              have ht_ex : (Nb1 \ S').Nonempty := by
                have h1 : (Nb1 \ S').card = Nb1.card - (S' ∩ Nb1).card := card_sdiff
                have h2 : S' ∩ Nb1 = S' := inter_eq_left.mpr hS'sub
                have h3 : 0 < (Nb1 \ S').card := by rw [h1, h2, hNb1_5, hS'c]; omega
                exact card_pos.mp h3
              obtain ⟨t1, ht1⟩ := ht_ex
              have ht1N : t1 ∈ Nb1 := (mem_sdiff.mp ht1).1
              have ht1nS' : t1 ∉ S' := (mem_sdiff.mp ht1).2
              have ht1S : t1 ∈ S := (mem_inter.mp ht1N).2
              have hz1t1 : G.Adj z1 t1 := by
                have h : t1 ∈ G.neighborFinset z1 ∩ S := by
                  rw [hz1_co]; exact mem_sdiff.mpr ⟨ht1S, ht1nS'⟩
                exact (G.mem_neighborFinset z1 t1).mp (mem_inter.mp h).1
              have hb1t1 : G.Adj b1 t1 := (G.mem_neighborFinset b1 t1).mp (mem_inter.mp ht1N).1
              let D := insert z1 (insert t1 (insert b1 S'))
              have hD_c : D.card ≤ 6 := (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
                (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [hS'c])))))
              have hD_conn : (G.induce (D : Set V)).Connected := by
                have h0 : (G.induce ((insert b1 S' : Finset V) : Set V)).Connected :=
                  connected_insert_star G b1 S' fun s hs => (G.mem_neighborFinset b1 s).mp (mem_inter.mp (hS'sub hs)).1
                have h1 : (G.induce ((insert t1 (insert b1 S') : Finset V) : Set V)).Connected :=
                  connected_insert_of_adj G (insert b1 S') h0 t1 b1 (mem_insert_self b1 S') hb1t1
                have h2 : (G.induce ((insert z1 (insert t1 (insert b1 S')) : Finset V) : Set V)).Connected :=
                  connected_insert_of_adj G (insert t1 (insert b1 S')) h1 z1 t1 (mem_insert_self t1 (insert b1 S')) hz1t1.symm
                exact h2
              let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
              have hUncov_0 : Uncov = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
                have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2
                have hvno := (mem_filter.mp hv).2
                rcases hpart_all v with rfl | hvS | hvW | hvR
                · exact absurd hzz1.symm (hvno z1 (mem_insert_self _ _))
                · rcases hS_part_Nb1 v hvS with h1 | h1 | hvN
                  · exact absurd hxz1.symm (by rw [← h1]; exact hvno z1 (mem_insert_self _ _))
                  · have hx'nS' : x' ∉ S' := fun h => hx'nNb1 (hS'sub h)
                    have hx'm : x' ∈ G.neighborFinset z1 ∩ S := by
                      rw [hz1_co]; exact mem_sdiff.mpr ⟨hx'S, hx'nS'⟩
                    exact absurd ((G.mem_neighborFinset z1 x').mp (mem_inter.mp hx'm).1) (by rw [← h1]; exact hvno z1 (mem_insert_self _ _))
                  · by_cases hvS' : v ∈ S'
                    · exact hvnotD (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hvS')))
                    · by_cases hvt : v = t1
                      · exact hvnotD (by rw [hvt]; exact mem_insert_of_mem (mem_insert_self t1 (insert b1 S')))
                      · exact absurd ((G.mem_neighborFinset b1 v).mp (mem_inter.mp hvN).1) (hvno b1 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))
                · by_cases hvz : v = z1; exact hvnotD (hvz ▸ mem_insert_self _ _)
                  by_cases hvb : v = b1; exact hvnotD (hvb ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
                  by_cases hmiss : ∀ s ∈ S', ¬ G.Adj s v
                  · have hv_sub : G.neighborFinset v ∩ S ⊆ S \ S' := fun s hs =>
                      mem_sdiff.mpr ⟨(mem_inter.mp hs).2, fun h => hmiss s h ((G.mem_neighborFinset v s).mp (mem_inter.mp hs).1).symm⟩
                    have hdeg4 : 4 ≤ (G.neighborFinset v ∩ S).card := by
                      by_cases hzv : G.Adj z v
                      · exact hW1_degS v hvW
                      · have := hW1_degS_nz v hvW hzv; omega
                    have hvcard : (G.neighborFinset v ∩ S).card = 4 :=
                      le_antisymm (by rw [← hS'S]; exact card_le_card hv_sub) hdeg4
                    have hvco : G.neighborFinset v ∩ S = S \ S' :=
                      eq_of_subset_of_card_le hv_sub (by rw [hvcard, hS'S])
                    have ht1v : t1 ∈ G.neighborFinset v ∩ S := by
                      rw [hvco]; exact mem_sdiff.mpr ⟨ht1S, ht1nS'⟩
                    exact absurd (((G.mem_neighborFinset v t1).mp (mem_inter.mp ht1v).1)).symm (hvno t1 (mem_insert_of_mem (mem_insert_self _ _)))
                  · push Not at hmiss
                    obtain ⟨s, hs, hsv⟩ := hmiss
                    exact absurd hsv (hvno s (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hs))))
                · rw [hR0] at hvR; exact absurd hvR (notMem_empty v)
              have habs := cds_absorption G hConn D ⟨z1, mem_insert_self _ _⟩ hD_conn
              have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by rw [hUncov_0, card_empty]; omega
              have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
              push_cast at h10r
              have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
              linarith
            have hz1_S' : ∃ sz1 ∈ S', G.Adj z1 sz1 := by
              by_contra hno; exact hmiss_case hno
            obtain ⟨sz1, hsz1, hz1_sz1⟩ := hz1_S'
            let D := insert z1 (insert b1 S')
            have hD_c : D.card ≤ 5 := (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by omega)))
            have hD_conn : (G.induce (D : Set V)).Connected :=
              connected_insert_of_adj G (insert b1 S')
                (connected_insert_star G b1 S' fun s hs => (G.mem_neighborFinset b1 s).mp (mem_inter.mp (hS'sub hs)).1)
                z1 sz1 (mem_insert_of_mem hsz1) hz1_sz1.symm
            let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
            have hUncov_sub : Uncov ⊆ Q.filter (fun v => ∀ s ∈ S', ¬ G.Adj s v) := fun v hv => by
              have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
              refine mem_filter.mpr ⟨?_, fun s hs => hvno s (mem_insert_of_mem (mem_insert_of_mem hs))⟩
              rcases hpart_all v with rfl | hvS | hvW | hvR
              · exact absurd hzz1.symm (hvno z1 (mem_insert_self _ _))
              · rcases hS_part_Nb1 v hvS with rfl | rfl | hvN
                · exact absurd hxz1.symm (hvno z1 (mem_insert_self _ _))
                · exact mem_insert_self _ _
                · exact absurd ((G.mem_neighborFinset b1 v).mp (mem_inter.mp hvN).1) (hvno b1 (mem_insert_of_mem (mem_insert_self _ _)))
              · by_cases hvz1 : v = z1; exact absurd (hvz1 ▸ mem_insert_self _ _) hvnotD
                by_cases hvb1 : v = b1; exact absurd (hvb1 ▸ mem_insert_of_mem (mem_insert_self _ _)) hvnotD
                exact mem_insert_of_mem (mem_erase.mpr ⟨hvb1, mem_erase.mpr ⟨hvz1, hvW⟩⟩)
              · rw [hR0] at hvR; exact absurd hvR (notMem_empty v)
            have hUncov_le : Uncov.card ≤ 1 := by have := card_le_card hUncov_sub; omega
            have habs := cds_absorption G hConn D ⟨z1, mem_insert_self _ _⟩ hD_conn
            have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by omega
            have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
            push_cast at h10r
            have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
            linarith
          · -- `¬ G.Adj x0 z1`:
            by_cases hx0_Nb1 : (G.neighborFinset x0 ∩ Nb1).Nonempty
            · obtain ⟨s_star, hs_star⟩ := hx0_Nb1
              have hs_starN := (mem_inter.mp hs_star).2
              have hx0_sstar : G.Adj x0 s_star := (G.mem_neighborFinset x0 s_star).mp (mem_inter.mp hs_star).1
              have hb1_sstar : G.Adj b1 s_star := (G.mem_neighborFinset b1 s_star).mp (mem_inter.mp hs_starN).1
              let A := Nb1.erase s_star
              have hAc : A.card = 4 := by rw [card_erase_of_mem hs_starN, hNb1_5]
              have hAp : (A.powersetCard 2).card = 6 := by rw [card_powersetCard, hAc]; decide
              let Q := insert x' ((W'.erase b1).filter (fun w => ¬ G.Adj s_star w))
              have hsum_Q : ∑ v ∈ Q, ((A \ G.neighborFinset v).powersetCard 2).card < 2 * (A.powersetCard 2).card := by
                have hW_fil : ∑ w ∈ (W'.erase b1).filter (fun w => ¬ G.Adj s_star w), ((A \ G.neighborFinset w).powersetCard 2).card ≤ 3 := by
                  have hsub : (W'.erase b1).filter (fun w => ¬ G.Adj s_star w) ⊆
                      (((W'.erase b1).filter (fun w => ¬ G.Adj s_star w)) ∩ G.neighborFinset z) ∪
                      (((W'.erase b1).filter (fun w => ¬ G.Adj s_star w)) \ G.neighborFinset z) := fun w hw => by
                    by_cases hwz : w ∈ G.neighborFinset z; exact mem_union_left _ (mem_inter.mpr ⟨hw, hwz⟩)
                    exact mem_union_right _ (mem_sdiff.mpr ⟨hw, hwz⟩)
                  rw [← inter_union_sdiff_s5 ((W'.erase b1).filter (fun w => ¬ G.Adj s_star w)) (G.neighborFinset z), sum_union (disjoint_inter_sdiff_s5 ((W'.erase b1).filter (fun w => ¬ G.Adj s_star w)) (G.neighborFinset z))]
                  have h1 : ∑ w ∈ ((W'.erase b1).filter (fun w => ¬ G.Adj s_star w)) ∩ G.neighborFinset z, ((A \ G.neighborFinset w).powersetCard 2).card ≤ (((W'.erase b1).filter (fun w => ¬ G.Adj s_star w)) ∩ G.neighborFinset z).card := by
                    have hle : ∑ w ∈ ((W'.erase b1).filter (fun w => ¬ G.Adj s_star w)) ∩ G.neighborFinset z, ((A \ G.neighborFinset w).powersetCard 2).card ≤ ∑ _w ∈ ((W'.erase b1).filter (fun w => ¬ G.Adj s_star w)) ∩ G.neighborFinset z, (1 : ℕ) := Finset.sum_le_sum fun w hw => by



                      have hwW := erase_subset _ _ (erase_subset _ _ (mem_filter.mp (mem_inter.mp hw).1).1)
                      have hns : ¬ G.Adj s_star w := (mem_filter.mp (mem_inter.mp hw).1).2
                      have hsub' : A \ G.neighborFinset w ⊆ (S \ G.neighborFinset w).erase s_star := fun s hs =>
                        mem_erase.mpr ⟨(mem_erase.mp (mem_sdiff.mp hs).1).1,
                          mem_sdiff.mpr ⟨inter_subset_right (erase_subset _ _ (mem_sdiff.mp hs).1), (mem_sdiff.mp hs).2⟩⟩
                      have hs_mem : s_star ∈ S \ G.neighborFinset w := mem_sdiff.mpr ⟨(mem_inter.mp hs_starN).2,
                        fun h => hns ((G.mem_neighborFinset w s_star).mp h).symm⟩
                      have hc : (A \ G.neighborFinset w).card ≤ 2 := by
                        have hB2 : ((S \ G.neighborFinset w).erase s_star).card = (S \ G.neighborFinset w).card - 1 := by
                          rw [card_erase_of_mem hs_mem]
                        have hB3 : (S \ G.neighborFinset w).card = S.card - (G.neighborFinset w ∩ S).card := card_sdiff
                        have hB4 : (A \ G.neighborFinset w).card ≤ ((S \ G.neighborFinset w).erase s_star).card := card_le_card hsub'
                        have hB5 := hW1_degS w hwW
                        omega
                      rw [card_powersetCard]; have hch := Nat.choose_le_choose 2 hc; simp at hch; exact hch
                    rwa [Finset.sum_const, smul_eq_mul, mul_one] at hle
                  have h2 : ∑ w ∈ ((W'.erase b1).filter (fun w => ¬ G.Adj s_star w)) \ G.neighborFinset z,
                      ((A \ G.neighborFinset w).powersetCard 2).card = 0 :=
                    sum_eq_zero fun w hw => by
                      have hwW := erase_subset _ _ (erase_subset _ _ (mem_filter.mp (mem_sdiff.mp hw).1).1)
                      have hnz : ¬ G.Adj z w := fun h => (mem_sdiff.mp hw).2 ((G.mem_neighborFinset z w).mpr h)
                      have hns : ¬ G.Adj s_star w := (mem_filter.mp (mem_sdiff.mp hw).1).2
                      have hsub' : A \ G.neighborFinset w ⊆ (S \ G.neighborFinset w).erase s_star := fun s hs =>
                        mem_erase.mpr ⟨(mem_erase.mp (mem_sdiff.mp hs).1).1,
                          mem_sdiff.mpr ⟨inter_subset_right (erase_subset _ _ (mem_sdiff.mp hs).1), (mem_sdiff.mp hs).2⟩⟩
                      have hs_mem : s_star ∈ S \ G.neighborFinset w := mem_sdiff.mpr ⟨(mem_inter.mp hs_starN).2,
                        fun h => hns ((G.mem_neighborFinset w s_star).mp h).symm⟩
                      have hc : (A \ G.neighborFinset w).card ≤ 1 := by
                        have hB2 : ((S \ G.neighborFinset w).erase s_star).card = (S \ G.neighborFinset w).card - 1 := by
                          rw [card_erase_of_mem hs_mem]
                        have hB3 : (S \ G.neighborFinset w).card = S.card - (G.neighborFinset w ∩ S).card := card_sdiff
                        have hB4 : (A \ G.neighborFinset w).card ≤ ((S \ G.neighborFinset w).erase s_star).card := card_le_card hsub'
                        have hB5 := hW1_degS_nz w hwW hnz
                        omega
                      rw [card_powersetCard]; have hch := Nat.choose_le_choose 2 hc; simp at hch; exact hch
                  have hz_le3 : (((W'.erase b1).filter (fun w => ¬ G.Adj s_star w)) ∩ G.neighborFinset z).card ≤ 3 := by
                    have hsub' : ((W'.erase b1).filter (fun w => ¬ G.Adj s_star w)) ∩ G.neighborFinset z ⊆ (G.neighborFinset z).erase z1 := fun w hw =>
                      mem_erase.mpr ⟨(mem_erase.mp (erase_subset _ _ (mem_filter.mp (mem_inter.mp hw).1).1)).1, (mem_inter.mp hw).2⟩
                    have hc := card_le_card hsub'; rw [card_erase_of_mem ((G.mem_neighborFinset z z1).mpr hzz1), G.card_neighborFinset_eq_degree] at hc; omega
                  omega
                have hx'_m : ((A \ G.neighborFinset x').powersetCard 2).card ≤ 6 := by
                  have := card_le_card (powersetCard_mono sdiff_subset : (A \ G.neighborFinset x').powersetCard 2 ⊆ A.powersetCard 2); omega
                have hi3 : ∑ x ∈ ((W1.erase z1).erase b1).filter (fun x => ¬ G.Adj s_star x), ((A \ G.neighborFinset x).powersetCard 2).card ≤ 3 := hW_fil
                rw [sum_insert (fun h => (Finset.disjoint_left.mp hdisjSW1) hx'S (erase_subset _ _ (erase_subset _ _ (mem_filter.mp h).1)))]
                omega
              obtain ⟨S', hS'mem, hS'lt⟩ := exists_lt_miss_powersetCard_s5 G A Q 2 2 hsum_Q
              obtain ⟨hS'sub, hS'c⟩ := mem_powersetCard.mp hS'mem
              have hz1_hit : ∃ s ∈ insert s_star S', G.Adj z1 s := by
                by_contra hno; push Not at hno
                have hsub : G.neighborFinset z1 ∩ S ⊆ S \ insert s_star S' := fun s hs =>
                  mem_sdiff.mpr ⟨(mem_inter.mp hs).2, fun h => hno s h ((G.mem_neighborFinset z1 s).mp (mem_inter.mp hs).1)⟩
                have hsub2 : S \ insert s_star S' ⊆ (S \ insert s_star S').erase x0 ∪ {x0} := fun s hs => by
                  by_cases hsx : s = x0; exact mem_union_right _ (hsx ▸ mem_singleton_self _)
                  exact mem_union_left _ (mem_erase.mpr ⟨hsx, hs⟩)
                have hc : (insert s_star S').card = 3 := by
                  rw [card_insert_of_notMem (fun h => (mem_erase.mp (hS'sub h)).1 rfl), hS'c]
                have h_x0n : x0 ∉ insert s_star S' := fun h => by
                  rcases mem_insert.mp h with rfl | h1
                  · exact (mem_inter.mp hs_starN).2 |> fun _ => (mem_erase.mp (hNb1_sub hs_starN)).1 rfl
                  · exact (mem_erase.mp (hNb1_sub (erase_subset _ _ (hS'sub h1)))).1 rfl
                have h1 := card_le_card hsub
                have hsub3 : G.neighborFinset z1 ∩ S ⊆ (S \ insert s_star S').erase x0 := fun s hs =>
                  mem_erase.mpr ⟨fun h => hxz1 (h ▸ ((G.mem_neighborFinset z1 s).mp (mem_inter.mp hs).1).symm), hsub hs⟩
                have hx0_in : x0 ∈ S \ insert s_star S' := mem_sdiff.mpr ⟨hx0S, h_x0n⟩
                have h2 := card_le_card hsub3
                rw [card_erase_of_mem hx0_in, card_sdiff, inter_eq_left.mpr (insert_subset (mem_inter.mp hs_starN).2 ((hS'sub.trans (erase_subset _ _)).trans inter_subset_right)), hc, hScard] at h2
                have := hW1_degS z1 hz1W; omega
              obtain ⟨sz1, hsz1, hz1_sz1⟩ := hz1_hit
              let D := insert z1 (insert b1 (insert s_star S'))
              have hD_c : D.card ≤ 5 := (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
                (Nat.succ_le_succ ((card_insert_le _ _).trans (by omega)))))
              have hD_conn : (G.induce (D : Set V)).Connected :=
                connected_insert_of_adj G (insert b1 (insert s_star S'))
                  (connected_insert_star G b1 (insert s_star S') fun s hs => by
                    rcases mem_insert.mp hs with rfl | hs'; exact hb1_sstar; exact (G.mem_neighborFinset b1 s).mp (mem_inter.mp (erase_subset _ _ (hS'sub hs'))).1)
                  z1 sz1 (mem_insert_of_mem hsz1) hz1_sz1.symm
              let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
              have hUncov_sub : Uncov ⊆ Q.filter (fun v => ∀ s ∈ S', ¬ G.Adj s v) := fun v hv => by
                have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
                refine mem_filter.mpr ⟨?_, fun s hs => hvno s (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hs)))⟩
                rcases hpart_all v with rfl | hvS | hvW | hvR
                · exact absurd hzz1.symm (hvno z1 (mem_insert_self _ _))
                · rcases hS_part_Nb1 v hvS with rfl | rfl | hvN
                  · exact absurd hx0_sstar.symm (hvno s_star (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))
                  · exact mem_insert_self _ _
                  · exact absurd ((G.mem_neighborFinset b1 v).mp (mem_inter.mp hvN).1) (hvno b1 (mem_insert_of_mem (mem_insert_self _ _)))
                · by_cases hvz1 : v = z1; exact absurd (hvz1 ▸ mem_insert_self _ _) hvnotD
                  by_cases hvb1 : v = b1; exact absurd (hvb1 ▸ mem_insert_of_mem (mem_insert_self _ _)) hvnotD
                  exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨hvb1, mem_erase.mpr ⟨hvz1, hvW⟩⟩,
                    fun h => hvno s_star (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) h⟩)
                · rw [hR0] at hvR; exact absurd hvR (notMem_empty v)
              have hUncov_le : Uncov.card ≤ 1 := by have := card_le_card hUncov_sub; omega
              have habs := cds_absorption G hConn D ⟨z1, mem_insert_self _ _⟩ hD_conn
              have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by omega
              have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
              push_cast at h10r
              have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
              linarith
            · -- `¬ G.Adj x0 z1` AND `G.neighborFinset x0 ∩ Nb1 = ∅`:
              rw [not_nonempty_iff_eq_empty] at hx0_Nb1
              have hx0_z : G.Adj z x0 := by
                by_contra hnz
                have hsub : G.neighborFinset x0 ⊆ insert x' (G.neighborFinset x0 ∩ W') := fun t ht => by
                  have hxt := (G.mem_neighborFinset x0 t).mp ht
                  rcases hpart_all t with rfl | htS | htW | htR
                  · exact absurd hxt.symm hnz
                  · rcases hS_part_Nb1 t htS with rfl | rfl | htN
                    · exact absurd hxt G.irrefl
                    · exact mem_insert_self _ _
                    · exfalso; have : t ∈ G.neighborFinset x0 ∩ Nb1 := mem_inter.mpr ⟨ht, htN⟩; rw [hx0_Nb1] at this; exact notMem_empty t this
                  · by_cases htz1 : t = z1; exact absurd (htz1 ▸ hxt) hxz1
                    exact mem_insert_of_mem (mem_inter.mpr ⟨ht, mem_erase.mpr ⟨htz1, htW⟩⟩)
                  · rw [hR0] at htR; exact absurd htR (notMem_empty t)
                have h1 := (card_le_card hsub).trans (card_insert_le _ _)
                have hdeg := hrest x0 (fun h => hzS (h ▸ hx0S)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
              have hx0_x' : G.Adj x0 x' := by
                by_contra hnx'
                have hsub : G.neighborFinset x0 ⊆ insert z (G.neighborFinset x0 ∩ W') := fun t ht => by
                  have hxt := (G.mem_neighborFinset x0 t).mp ht
                  rcases hpart_all t with rfl | htS | htW | htR
                  · exact mem_insert_self _ _
                  · rcases hS_part_Nb1 t htS with rfl | rfl | htN
                    · exact absurd hxt G.irrefl
                    · exact absurd hxt hnx'
                    · exfalso; have : t ∈ G.neighborFinset x0 ∩ Nb1 := mem_inter.mpr ⟨ht, htN⟩; rw [hx0_Nb1] at this; exact notMem_empty t this
                  · by_cases htz1 : t = z1; exact absurd (htz1 ▸ hxt) hxz1
                    exact mem_insert_of_mem (mem_inter.mpr ⟨ht, mem_erase.mpr ⟨htz1, htW⟩⟩)
                  · rw [hR0] at htR; exact absurd htR (notMem_empty t)
                have h1 := (card_le_card hsub).trans (card_insert_le _ _)
                have hdeg := hrest x0 (fun h => hzS (h ▸ hx0S)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
              have hx0_W'3 : (G.neighborFinset x0 ∩ W').card = 3 := by
                have hsub : G.neighborFinset x0 ⊆ insert z (insert x' (G.neighborFinset x0 ∩ W')) := fun t ht => by
                  have hxt := (G.mem_neighborFinset x0 t).mp ht
                  rcases hpart_all t with rfl | htS | htW | htR
                  · exact mem_insert_self _ _
                  · rcases hS_part_Nb1 t htS with rfl | rfl | htN
                    · exact absurd hxt G.irrefl
                    · exact mem_insert_of_mem (mem_insert_self _ _)
                    · exfalso; have : t ∈ G.neighborFinset x0 ∩ Nb1 := mem_inter.mpr ⟨ht, htN⟩; rw [hx0_Nb1] at this; exact notMem_empty t this
                  · by_cases htz1 : t = z1; exact absurd (htz1 ▸ hxt) hxz1
                    exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr ⟨ht, mem_erase.mpr ⟨htz1, htW⟩⟩))
                  · rw [hR0] at htR; exact absurd htR (notMem_empty t)
                have h1 := (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.succ_le_succ (card_insert_le _ _)))
                have hdeg := hrest x0 (fun h => hzS (h ▸ hx0S)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
              have hw2_ex : ((G.neighborFinset x0 ∩ W') \ G.neighborFinset z).Nonempty := by
                have hsub : (G.neighborFinset x0 ∩ W') ∩ G.neighborFinset z ⊆ (G.neighborFinset z \ {x0, z1}) := fun w hw => by
                  have hwW' := (mem_inter.mp (mem_inter.mp hw).1).2
                  exact mem_sdiff.mpr ⟨(mem_inter.mp hw).2, fun h => by
                    rcases mem_insert.mp h with h1 | h2
                    · exact (Finset.disjoint_left.mp hdisjSW1) hx0S (h1 ▸ erase_subset _ _ hwW')
                    · rw [mem_singleton.mp h2] at hwW'; exact (mem_erase.mp hwW').1 rfl⟩
                have h1 := card_le_card hsub
                have hx0z1 : x0 ≠ z1 := fun h => (Finset.disjoint_left.mp hdisjSW1) hx0S (h ▸ hz1W)
                have hsub_z : ({x0, z1} : Finset V) ⊆ G.neighborFinset z := fun t ht => by
                  rcases mem_insert.mp ht with h1 | ht'
                  · rw [h1]; exact (G.mem_neighborFinset z x0).mpr hx0_z
                  · rw [mem_singleton.mp ht']; exact (G.mem_neighborFinset z z1).mpr hzz1

                rw [card_sdiff, inter_eq_left.mpr hsub_z, card_pair hx0z1, G.card_neighborFinset_eq_degree] at h1
                have h3 := hx0_W'3
                have h2 : (G.neighborFinset z ∩ (G.neighborFinset x0 ∩ W')).card ≤ 2 := by
                  rw [inter_comm]; omega
                exact card_pos.mp (by rw [card_sdiff, h3]; omega)
              obtain ⟨w2, hw2⟩ := hw2_ex
              have hw2W' := (mem_inter.mp (mem_sdiff.mp hw2).1).2
              have hw2W := erase_subset _ _ hw2W'
              have hx0w2 : G.Adj x0 w2 := (G.mem_neighborFinset x0 w2).mp (mem_inter.mp (mem_sdiff.mp hw2).1).1
              have hw2nz : ¬ G.Adj z w2 := fun h => (mem_sdiff.mp hw2).2 ((G.mem_neighborFinset z w2).mpr h)
              have hw2_Nb1 : 3 ≤ (G.neighborFinset w2 ∩ Nb1).card := by
                have hsub : G.neighborFinset w2 ∩ S ⊆ insert x0 (insert x' (G.neighborFinset w2 ∩ Nb1)) := fun s hs => by
                  rcases hS_part_Nb1 s (mem_inter.mp hs).2 with rfl | rfl | hsN
                  · exact mem_insert_self _ _
                  · exact mem_insert_of_mem (mem_insert_self _ _)
                  · exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr ⟨(mem_inter.mp hs).1, hsN⟩))
                have h1 := (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.succ_le_succ (card_insert_le _ _)))
                have := hW1_degS_nz w2 hw2W hw2nz; omega
              obtain ⟨S', hS'sub, hS'c⟩ := Finset.exists_subset_card_eq hw2_Nb1
              let D := insert x0 (insert w2 (insert b1 S'))
              have hD_c : D.card ≤ 6 := (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
                (Nat.succ_le_succ ((card_insert_le _ _).trans (by omega)))))
              have hD_conn : (G.induce (D : Set V)).Connected := by
                obtain ⟨s_a, hs_a⟩ := card_pos.mp (by omega : 0 < S'.card)
                have h1 : (G.induce ((insert b1 S' : Finset V) : Set V)).Connected :=
                  connected_insert_star G b1 S' fun s hs => (G.mem_neighborFinset b1 s).mp (mem_inter.mp (mem_inter.mp (hS'sub hs)).2).1
                have h2 : (G.induce ((insert w2 (insert b1 S') : Finset V) : Set V)).Connected :=
                  connected_insert_of_adj G (insert b1 S') h1 w2 s_a (mem_insert_of_mem hs_a)
                    ((G.mem_neighborFinset w2 s_a).mp (mem_inter.mp (hS'sub hs_a)).1).symm
                exact connected_insert_of_adj G (insert w2 (insert b1 S')) h2 x0 w2 (mem_insert_self _ _) hx0w2.symm
              let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
              have hUncov_0 : Uncov = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
                have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
                rcases hpart_all v with rfl | hvS | hvW | hvR
                · exact hvno x0 (mem_insert_self _ _) hx0_z.symm
                · rcases hS_part_Nb1 v hvS with rfl | rfl | hvN
                  · exact hvnotD (mem_insert_self _ _)
                  · exact hvno x0 (mem_insert_self _ _) hx0_x'
                  · exact hvno b1 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) ((G.mem_neighborFinset b1 v).mp (mem_inter.mp hvN).1)
                · have hsub : insert x0 S' ⊆ S := insert_subset hx0S (hS'sub.trans (inter_subset_right.trans inter_subset_right))
                  have hc4 : (insert x0 S').card = 4 := by
                    rw [card_insert_of_notMem (fun h => (mem_erase.mp (hNb1_sub (mem_inter.mp (hS'sub h)).2)).1 rfl), hS'c]
                  have h4 := hW1_degS v hvW
                  have hex : ∃ s ∈ insert x0 S', G.Adj s v := by
                    by_contra hno; push Not at hno
                    have hsub2 : insert x0 S' ⊆ S \ G.neighborFinset v := fun s hs =>
                      mem_sdiff.mpr ⟨hsub hs, fun h => hno s hs ((G.mem_neighborFinset v s).mp h).symm⟩
                    have h1 := card_le_card hsub2; rw [card_sdiff, hScard] at h1; have h2 := hc4; omega
                  obtain ⟨s, hs, hsv⟩ := hex
                  rcases mem_insert.mp hs with h1 | hs'
                  · exact hvno x0 (mem_insert_self _ _) (h1 ▸ hsv)

                  · exact hvno s (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hs'))) hsv
                · rw [hR0] at hvR; exact absurd hvR (notMem_empty v)
              have habs := cds_absorption G hConn D ⟨x0, mem_insert_self _ _⟩ hD_conn
              have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by rw [hUncov_0, card_empty]; omega
              have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
              push_cast at h10r
              have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
              linarith
    · -- `¬ hNzW` in `Δ = 6, k = 7`:
      exfalso; push Not at hNzW
      obtain ⟨w1, hw1W⟩ := card_pos.mp (by omega : 0 < W1.card)
      obtain ⟨vz, hvzN⟩ := (show (G.neighborFinset z).Nonempty from by
        by_contra h0
        obtain ⟨wk⟩ := hConn z w1
        cases wk with
        | nil => exact hzW1 hw1W
        | @cons _ y _ hadj _ =>
          exact h0 ⟨y, (G.mem_neighborFinset z y).mpr hadj⟩)
      have hzvz : G.Adj z vz := (G.mem_neighborFinset z vz).mp hvzN
      have hvzS : vz ∈ S := by
        rcases hpart_all vz with rfl | hS | hW | hR
        · exact absurd hzvz G.irrefl
        · exact hS
        · exact absurd hzvz (hNzW vz hW)
        · rw [hR0] at hR; exact absurd hR (notMem_empty vz)
      have hW1_cov3 : ∀ s1 ∈ S, ∀ s2 ∈ S, ∀ s3 ∈ S, s1 ≠ s2 → s1 ≠ s3 → s2 ≠ s3 →
          ∀ w ∈ W1, G.Adj s1 w ∨ G.Adj s2 w ∨ G.Adj s3 w := fun s1 hs1 s2 hs2 s3 hs3 h12 h13 h23 w hw => by
        by_contra h; push Not at h
        have hsub : ({s1, s2, s3} : Finset V) ⊆ S \ G.neighborFinset w := fun s hs => by
          rcases mem_insert.mp hs with h1 | hs'
          · rw [h1]; exact mem_sdiff.mpr ⟨hs1, fun ha => h.1 ((G.mem_neighborFinset w s1).mp ha).symm⟩
          · rcases mem_insert.mp hs' with h2 | hs''
            · rw [h2]; exact mem_sdiff.mpr ⟨hs2, fun ha => h.2.1 ((G.mem_neighborFinset w s2).mp ha).symm⟩
            · rw [mem_singleton.mp hs'']; exact mem_sdiff.mpr ⟨hs3, fun ha => h.2.2 ((G.mem_neighborFinset w s3).mp ha).symm⟩
        have hc := card_le_card hsub
        rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23, card_sdiff, hScard] at hc
        have := hW1_degS_nz w hw (hNzW w hw); omega
      by_cases hw1_vz : G.Adj w1 vz
      · let A := (G.neighborFinset w1 ∩ S).erase vz
        have hA4 : 4 ≤ A.card := by
          rw [card_erase_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset w1 vz).mpr hw1_vz, hvzS⟩)]
          have := hW1_degS_nz w1 hw1W (hNzW w1 hw1W); omega
        have hA_le6 : A.card ≤ 6 := by
          have h1 : A ⊆ S.erase vz := fun x hx =>
            mem_erase.mpr ⟨(mem_erase.mp hx).1, inter_subset_right (mem_erase.mp hx).2⟩
          have h2 := card_le_card h1
          rw [card_erase_of_mem hvzS, hScard] at h2
          omega
        let Q := S \ insert vz A
        have hQ_c : Q.card = 6 - A.card := by
          have h1 : Q.card = S.card - ((insert vz A) ∩ S).card := card_sdiff
          have h2 : (insert vz A) ∩ S = insert vz A :=
            inter_eq_left.mpr (insert_subset hvzS ((erase_subset _ _).trans inter_subset_right))
          have h3 : (insert vz A).card = A.card + 1 := by
            rw [card_insert_of_notMem (fun h => (mem_erase.mp h).1 rfl)]
          rw [h1, h2, h3, hScard]; omega
        have hsum_Q : ∑ v ∈ Q, ((A \ G.neighborFinset v).powersetCard 2).card < 3 * (A.powersetCard 2).card := by
          have h1 : ∑ v ∈ Q, ((A \ G.neighborFinset v).powersetCard 2).card ≤ Q.card * (A.powersetCard 2).card := by
            calc _ ≤ ∑ _v ∈ Q, (A.powersetCard 2).card := sum_le_sum fun v _ => card_le_card (powersetCard_mono sdiff_subset)
              _ = _ := by rw [sum_const, smul_eq_mul]
          rw [hQ_c] at h1
          have hpos : 0 < (A.powersetCard 2).card := by
            rw [card_powersetCard]; exact Nat.choose_pos (by omega)
          have hle2 : 6 - A.card ≤ 2 := by omega
          have hstep : (6 - A.card) * (A.powersetCard 2).card ≤ 2 * (A.powersetCard 2).card :=
            Nat.mul_le_mul_right _ hle2
          have hlt : 2 * (A.powersetCard 2).card < 3 * (A.powersetCard 2).card := by omega
          exact lt_of_le_of_lt h1 (lt_of_le_of_lt hstep hlt)
        obtain ⟨S', hS'mem, hS'lt⟩ := exists_lt_miss_powersetCard_s5 G A Q 2 3 hsum_Q
        obtain ⟨hS'sub, hS'c⟩ := mem_powersetCard.mp hS'mem
        let D := insert w1 (insert vz S')
        have hD_c : D.card ≤ 4 := (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by omega)))
        have hD_conn : (G.induce (D : Set V)).Connected :=
          connected_insert_star G w1 (insert vz S') fun s hs => by
            rcases mem_insert.mp hs with rfl | hs'; exact hw1_vz
            exact (G.mem_neighborFinset w1 s).mp (mem_inter.mp (erase_subset _ _ (hS'sub hs'))).1
        let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
        have hUncov_sub : Uncov ⊆ Q.filter (fun v => ∀ s ∈ S', ¬ G.Adj s v) := fun v hv => by
          have hvno := (mem_filter.mp hv).2
          refine mem_filter.mpr ⟨?_, fun s hs => hvno s (mem_insert_of_mem (mem_insert_of_mem hs))⟩
          rcases hpart_all v with rfl | hvS | hvW | hvR
          · exact absurd hzvz.symm (hvno vz (mem_insert_of_mem (mem_insert_self _ _)))
          · refine mem_sdiff.mpr ⟨hvS, fun h => ?_⟩
            rcases mem_insert.mp h with rfl | hvA
            · exact (mem_sdiff.mp (mem_filter.mp hv).1).2 (mem_insert_of_mem (mem_insert_self _ _))
            · exact hvno w1 (mem_insert_self _ _) ((G.mem_neighborFinset w1 v).mp (mem_inter.mp (erase_subset _ _ hvA)).1)
          · obtain ⟨s1, s2, h12, hS'eq⟩ := card_eq_two.mp hS'c
            have hs1_ne : s1 ≠ vz := (mem_erase.mp (hS'sub (hS'eq ▸ mem_insert_self _ _))).1
            have hs2_ne : s2 ≠ vz := (mem_erase.mp (hS'sub (hS'eq ▸ mem_insert_of_mem (mem_singleton_self _)))).1
            have hs1S : s1 ∈ S := (mem_inter.mp (erase_subset _ _ (hS'sub (hS'eq ▸ mem_insert_self _ _)))).2
            have hs2S : s2 ∈ S := (mem_inter.mp (erase_subset _ _ (hS'sub (hS'eq ▸ mem_insert_of_mem (mem_singleton_self _))))).2
            rcases hW1_cov3 vz hvzS s1 hs1S s2 hs2S hs1_ne.symm hs2_ne.symm h12 v hvW with h1 | h2 | h3
            · exact absurd h1 (hvno vz (mem_insert_of_mem (mem_insert_self _ _)))
            · exact absurd h2 (hvno s1 (mem_insert_of_mem (mem_insert_of_mem (hS'eq ▸ mem_insert_self _ _))))
            · exact absurd h3 (hvno s2 (mem_insert_of_mem (mem_insert_of_mem (hS'eq ▸ mem_insert_of_mem (mem_singleton_self _)))))
          · rw [hR0] at hvR; exact absurd hvR (notMem_empty v)
        have hUncov_le : Uncov.card ≤ 2 := by have := card_le_card hUncov_sub; omega
        have habs := cds_absorption G hConn D ⟨w1, mem_insert_self _ _⟩ hD_conn
        have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by omega
        have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
        push_cast at h10r
        have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
        linarith
      · -- `¬ G.Adj w1 vz` (`|S \ insert vz (N(w1) ∩ S)| ≤ 1`):
        let N1 := G.neighborFinset w1 ∩ S
        have hN1_ge5 : 5 ≤ N1.card := hW1_degS_nz w1 hw1W (hNzW w1 hw1W)
        have hvz_nN1 : vz ∉ N1 := fun h => hw1_vz ((G.mem_neighborFinset w1 vz).mp (mem_inter.mp h).1)
        by_cases hvz_N1 : (G.neighborFinset vz ∩ N1).Nonempty
        · obtain ⟨s1, hs1⟩ := hvz_N1
          have hs1N1 := (mem_inter.mp hs1).2
          have hs1S := (mem_inter.mp hs1N1).2
          have hs1ne : s1 ≠ vz := fun h => hvz_nN1 (h ▸ hs1N1)
          have hvzs1 : G.Adj vz s1 := (G.mem_neighborFinset vz s1).mp (mem_inter.mp hs1).1
          have hw1s1 : G.Adj w1 s1 := (G.mem_neighborFinset w1 s1).mp (mem_inter.mp hs1N1).1
          obtain ⟨s2, hs2⟩ := card_pos.mp (by rw [card_erase_of_mem hs1N1]; omega : 0 < (N1.erase s1).card)
          have hs2N1 := (mem_erase.mp hs2).2
          have hs2S := (mem_inter.mp hs2N1).2
          have hs2_1 : s2 ≠ s1 := (mem_erase.mp hs2).1
          have hs2_vz : s2 ≠ vz := fun h => hvz_nN1 (h ▸ hs2N1)
          have hw1s2 : G.Adj w1 s2 := (G.mem_neighborFinset w1 s2).mp (mem_inter.mp hs2N1).1
          let D := ({w1, s1, s2, vz} : Finset V)
          have hD_c : D.card ≤ 4 := (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
            (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton])))))
          have hD_conn : (G.induce (D : Set V)).Connected := by
            have h1 : (G.induce ((insert vz ({w1, s1, s2} : Finset V) : Finset V) : Set V)).Connected :=
              connected_insert_of_adj G ({w1, s1, s2} : Finset V)
                (connected_insert_star G w1 ({s1, s2} : Finset V) fun s hs => by
                  rcases mem_insert.mp hs with rfl | hs'; exact hw1s1; rw [mem_singleton.mp hs']; exact hw1s2)
                vz s1 (mem_insert_of_mem (mem_insert_self _ _)) hvzs1.symm
            have heq : D = insert vz ({w1, s1, s2} : Finset V) := by
              show ({w1, s1, s2, vz} : Finset V) = _
              ext x
              simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false]
              constructor
              · rintro (rfl | rfl | rfl | rfl) <;> simp
              · rintro (rfl | rfl | rfl | rfl) <;> simp
            rw [heq]; exact h1
          let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
          have hUncov_sub : Uncov ⊆ S \ insert vz N1 := fun v hv => by
            have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
            rcases hpart_all v with rfl | hvS | hvW | hvR
            · exact absurd hzvz.symm (hvno vz (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))
            · refine mem_sdiff.mpr ⟨hvS, fun h => ?_⟩
              rcases mem_insert.mp h with rfl | hvN1
              · exact hvnotD (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
              · exact hvno w1 (mem_insert_self _ _) ((G.mem_neighborFinset w1 v).mp (mem_inter.mp hvN1).1)
            · rcases hW1_cov3 vz hvzS s1 hs1S s2 hs2S hs1ne.symm hs2_vz.symm hs2_1.symm v hvW with h1 | h2 | h3
              · exact absurd h1 (hvno vz (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))
              · exact absurd h2 (hvno s1 (mem_insert_of_mem (mem_insert_self _ _)))
              · exact absurd h3 (hvno s2 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))
            · rw [hR0] at hvR; exact absurd hvR (notMem_empty v)
          have hUncov_le : Uncov.card ≤ 1 := by
            have h1 := card_le_card hUncov_sub
            rw [card_sdiff, inter_eq_left.mpr (insert_subset hvzS inter_subset_right), card_insert_of_notMem hvz_nN1, hScard] at h1
            omega
          have habs := cds_absorption G hConn D ⟨w1, mem_insert_self _ _⟩ hD_conn
          have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by omega
          have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
          push_cast at h10r
          have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
          linarith
        · rw [not_nonempty_iff_eq_empty] at hvz_N1
          have hvz_W : (G.neighborFinset vz ∩ W1.erase w1).Nonempty := by
            by_contra h0; rw [not_nonempty_iff_eq_empty] at h0
            have hsub : G.neighborFinset vz ⊆ insert z (S \ insert vz N1) := fun t ht => by
              have hvt := (G.mem_neighborFinset vz t).mp ht
              rcases hpart_all t with rfl | htS | htW | htR
              · exact mem_insert_self _ _
              · exact mem_insert_of_mem (mem_sdiff.mpr ⟨htS, fun h => by
                  rcases mem_insert.mp h with rfl | htN1; exact G.irrefl hvt
                  have : t ∈ G.neighborFinset vz ∩ N1 := mem_inter.mpr ⟨ht, htN1⟩
                  rw [hvz_N1] at this; exact notMem_empty t this⟩)
              · exfalso; by_cases htw : t = w1; exact hw1_vz (htw ▸ hvt.symm)
                have : t ∈ G.neighborFinset vz ∩ W1.erase w1 := mem_inter.mpr ⟨ht, mem_erase.mpr ⟨htw, htW⟩⟩
                rw [h0] at this; exact notMem_empty t this
              · rw [hR0] at htR; exact absurd htR (notMem_empty t)
            have h1 := (card_le_card hsub).trans (card_insert_le _ _)
            rw [card_sdiff, inter_eq_left.mpr (insert_subset hvzS inter_subset_right), card_insert_of_notMem hvz_nN1, hScard] at h1
            have hdeg := hrest vz (fun h => hzS (h ▸ hvzS)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
          obtain ⟨w2, hw2⟩ := hvz_W
          have hw2W := erase_subset _ _ (mem_inter.mp hw2).2
          have hvzw2 : G.Adj vz w2 := (G.mem_neighborFinset vz w2).mp (mem_inter.mp hw2).1
          have hw2_N1 : 2 ≤ (G.neighborFinset w2 ∩ N1).card := by
            have hsub : G.neighborFinset w2 ∩ S ⊆ (G.neighborFinset w2 ∩ N1) ∪ (S \ N1) := fun s hs => by
              by_cases hsN : s ∈ N1; exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hs).1, hsN⟩)
              exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_inter.mp hs).2, hsN⟩)
            have h1 := (card_le_card hsub).trans (card_union_le _ _)
            rw [card_sdiff, inter_eq_left.mpr inter_subset_right, hScard] at h1
            have hb5 : 5 ≤ (G.neighborFinset w1 ∩ S).card := hN1_ge5
            have := hW1_degS_nz w2 hw2W (hNzW w2 hw2W); omega
          obtain ⟨s1, hs1, s2, hs2, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset w2 ∩ N1).card)
          have hs1N1 := (mem_inter.mp hs1).2; have hs2N1 := (mem_inter.mp hs2).2
          have hs1S := (mem_inter.mp hs1N1).2; have hs2S := (mem_inter.mp hs2N1).2
          have hs1ne : s1 ≠ vz := fun h => hvz_nN1 (h ▸ hs1N1)
          have hs2ne : s2 ≠ vz := fun h => hvz_nN1 (h ▸ hs2N1)
          have hw2s1 : G.Adj w2 s1 := (G.mem_neighborFinset w2 s1).mp (mem_inter.mp hs1).1
          have hw2s2 : G.Adj w2 s2 := (G.mem_neighborFinset w2 s2).mp (mem_inter.mp hs2).1
          have hw1s1 : G.Adj w1 s1 := (G.mem_neighborFinset w1 s1).mp (mem_inter.mp hs1N1).1
          let D := ({w1, s1, s2, w2, vz} : Finset V)
          have hD_c : D.card ≤ 5 := (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
            (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton])))))))
          have hD_conn : (G.induce (D : Set V)).Connected := by
            have h1 : (G.induce (({w2, s1, s2} : Finset V) : Set V)).Connected :=
              connected_insert_star G w2 ({s1, s2} : Finset V) fun s hs => by
                rcases mem_insert.mp hs with rfl | hs'; exact hw2s1; rw [mem_singleton.mp hs']; exact hw2s2
            have h2 : (G.induce (({vz, w2, s1, s2} : Finset V) : Set V)).Connected :=
              connected_insert_of_adj G ({w2, s1, s2} : Finset V) h1 vz w2 (mem_insert_self _ _) hvzw2.symm
            have h3 : (G.induce ((insert w1 ({vz, w2, s1, s2} : Finset V) : Finset V) : Set V)).Connected :=
              connected_insert_of_adj G ({vz, w2, s1, s2} : Finset V) h2 w1 s1
                (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) hw1s1.symm
            have heq : D = insert w1 ({vz, w2, s1, s2} : Finset V) := by
              show ({w1, s1, s2, w2, vz} : Finset V) = _
              ext x
              simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false]
              constructor
              · rintro (rfl | rfl | rfl | rfl | rfl) <;> simp
              · rintro (rfl | rfl | rfl | rfl | rfl) <;> simp
            rw [heq]; exact h3
          let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
          have hUncov_sub : Uncov ⊆ S \ insert vz N1 := fun v hv => by
            have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
            rcases hpart_all v with rfl | hvS | hvW | hvR
            · exact absurd hzvz.symm (hvno vz (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))))
            · refine mem_sdiff.mpr ⟨hvS, fun h => ?_⟩
              rcases mem_insert.mp h with rfl | hvN1
              · exact hvnotD (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))
              · exact hvno w1 (mem_insert_self _ _) ((G.mem_neighborFinset w1 v).mp (mem_inter.mp hvN1).1)
            · rcases hW1_cov3 vz hvzS s1 hs1S s2 hs2S hs1ne.symm hs2ne.symm h12 v hvW with h1 | h2 | h3
              · exact absurd h1 (hvno vz (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))))
              · exact absurd h2 (hvno s1 (mem_insert_of_mem (mem_insert_self _ _)))
              · exact absurd h3 (hvno s2 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))
            · rw [hR0] at hvR; exact absurd hvR (notMem_empty v)
          have hUncov_le : Uncov.card ≤ 1 := by
            have h1 := card_le_card hUncov_sub
            rw [card_sdiff, inter_eq_left.mpr (insert_subset hvzS inter_subset_right), card_insert_of_notMem hvz_nN1, hScard] at h1
            omega
          have habs := cds_absorption G hConn D ⟨w1, mem_insert_self _ _⟩ hD_conn
          have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by omega
          have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
          push_cast at h10r
          have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
          linarith
  · -- `Δ = 7`: `W1.card = 7, R.card = 2, I2 = {i2}`, `|fib i2| = 2`, `n = 17`!
    exfalso
    have hΔ7_eq : Δ = 7 := by omega
    have hI2_eq1 : I2.card = 1 := by
      by_contra h0
      have : I2.card = 0 := by omega
      have hR0 : R.card = 0 := by
        rw [card_biUnion (hfib_disj.subset (subset_univ _)), card_eq_zero.mp this, sum_empty]
      rw [hW1_card] at hW1_R_sum; omega
    obtain ⟨i2, hi2⟩ := card_eq_one.mp hI2_eq1
    have hi2_mem : i2 ∈ I2 := hi2 ▸ mem_singleton_self i2
    have hR_eq_fib : R = fib i2 := by simp [R, hi2]
    have hW1_eq7 : W1.card = 7 := by rw [hW1_card]; omega
    have hR_eq2 : R.card = 2 := by omega
    have hfib2 : (fib i2).card = 2 := by rw [← hR_eq_fib]; exact hR_eq2
    have hR_degS : ∀ r ∈ R, 3 ≤ (G.neighborFinset r ∩ S).card := fun r hr => by
      rw [hR_eq_fib] at hr
      obtain ⟨⟨hrz, hrS⟩, hfr⟩ := (mem_filter.mp hr).2
      have hsub : G.neighborFinset r ⊆ (fib i2).erase r ∪ insert z (G.neighborFinset r ∩ S) := fun x hx => by
        have hrx := (G.mem_neighborFinset r x).mp hx
        by_cases hxz : x = z; exact mem_union_right _ (hxz ▸ mem_insert_self _ _)
        by_cases hxS : x ∈ S; exact mem_union_right _ (mem_insert_of_mem (mem_inter.mpr ⟨hx, hxS⟩))
        exact mem_union_left _ (mem_erase.mpr ⟨hrx.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
          (hno ⟨r, hrz, hrS⟩ ⟨x, hxz, hxS⟩ hrx).symm.trans hfr⟩⟩)
      have h1 := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_insert_le _ _) _))
      rw [card_erase_of_mem hr, hfib2] at h1
      have hdeg := hrest r hrz; rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
    have hR_degS_nz : ∀ r ∈ R, ¬ G.Adj z r → 4 ≤ (G.neighborFinset r ∩ S).card := fun r hr hnz => by
      rw [hR_eq_fib] at hr
      obtain ⟨⟨hrz, hrS⟩, hfr⟩ := (mem_filter.mp hr).2
      have hsub : G.neighborFinset r ⊆ (fib i2).erase r ∪ (G.neighborFinset r ∩ S) := fun x hx => by
        have hrx := (G.mem_neighborFinset r x).mp hx
        by_cases hxz : x = z; exact absurd (hxz ▸ hrx.symm) hnz
        by_cases hxS : x ∈ S; exact mem_union_right _ (mem_inter.mpr ⟨hx, hxS⟩)
        exact mem_union_left _ (mem_erase.mpr ⟨hrx.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
          (hno ⟨r, hrz, hrS⟩ ⟨x, hxz, hxS⟩ hrx).symm.trans hfr⟩⟩)
      have h1 := (card_le_card hsub).trans (card_union_le _ _)
      rw [card_erase_of_mem hr, hfib2] at h1
      have hdeg := hrest r hrz; rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
    have hex_w1_nz : ∃ w1 ∈ W1, ¬ G.Adj z w1 := by
      by_contra hno_nz; push Not at hno_nz
      have hsub : W1 ⊆ G.neighborFinset z := fun w hw => (G.mem_neighborFinset z w).mpr (hno_nz w hw)
      have h1 := card_le_card hsub; rw [G.card_neighborFinset_eq_degree] at h1; omega
    obtain ⟨w1, hw1W, hw1nz⟩ := hex_w1_nz
    let A := G.neighborFinset w1 ∩ S
    have hAS : A ⊆ S := inter_subset_right
    have hA5 : 5 ≤ A.card := hW1_degS_nz w1 hw1W hw1nz
    have hA_c : A.card ≤ 7 := (card_le_card hAS).trans (by omega)
    let Q := Finset.univ \ insert w1 A
    -- Helper: if `∃ S' ∈ A.powersetCard 3, ... < 4` (`u = 3, m = 4`), then `D = insert w1 S'` (`4` verts), `Uncov ≤ 3`, contradiction!
    have hclose_u3 : ∑ v ∈ Q, ((A \ G.neighborFinset v).powersetCard 3).card < 4 * (A.powersetCard 3).card → False := fun hsum => by
      obtain ⟨S', hS'mem, hS'lt⟩ := exists_lt_miss_powersetCard_s5 G A Q 3 4 hsum
      obtain ⟨hS'sub, hS'c⟩ := mem_powersetCard.mp hS'mem
      let D := insert w1 S'
      have hD_c : D.card ≤ 4 := (card_insert_le _ _).trans (by omega)
      have hD_conn : (G.induce (D : Set V)).Connected :=
        connected_insert_star G w1 S' fun s hs => (G.mem_neighborFinset w1 s).mp (mem_inter.mp (hS'sub hs)).1
      let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
      have hUncov_sub : Uncov ⊆ Q.filter (fun v => ∀ s ∈ S', ¬ G.Adj s v) := fun v hv => by
        have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
        refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ v, fun h => ?_⟩, fun s hs => hvno s (mem_insert_of_mem hs)⟩
        rcases mem_insert.mp h with rfl | hvA
        · exact hvnotD (mem_insert_self _ _)
        · exact hvno w1 (mem_insert_self _ _) ((G.mem_neighborFinset w1 v).mp (mem_inter.mp hvA).1)
      have hUncov_le : Uncov.card ≤ 3 := by have := card_le_card hUncov_sub; omega
      have habs := cds_absorption G hConn D ⟨w1, mem_insert_self _ _⟩ hD_conn
      have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by omega
      have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
      push_cast at h10r
      have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
      linarith
    have hmiss_u3 : ∀ v : V, ((A \ G.neighborFinset v).powersetCard 3).card ≤ Nat.choose (7 - (G.neighborFinset v ∩ S).card) 3 := fun v => by
      have hsub : A \ G.neighborFinset v ⊆ S \ G.neighborFinset v := sdiff_subset_sdiff hAS Subset.rfl
      have hc : (A \ G.neighborFinset v).card ≤ 7 - (G.neighborFinset v ∩ S).card := by
        have h1 := card_le_card hsub
        have h2 : (S \ G.neighborFinset v).card = S.card - (G.neighborFinset v ∩ S).card := card_sdiff
        rw [hScard] at h2
        omega
      rw [card_powersetCard]; exact Nat.choose_le_choose 3 hc
    have hW1_u3 : ∑ w ∈ W1.erase w1, ((A \ G.neighborFinset w).powersetCard 3).card ≤ (W1 ∩ G.neighborFinset z).card := by
      have hsplit : W1.erase w1 = ((W1.erase w1) ∩ G.neighborFinset z) ∪ ((W1.erase w1) \ G.neighborFinset z) :=
        (inter_union_sdiff_s5 (W1.erase w1) (G.neighborFinset z)).symm
      rw [hsplit, sum_union (disjoint_inter_sdiff_s5 (W1.erase w1) (G.neighborFinset z))]
      have h1 : ∑ w ∈ (W1.erase w1) ∩ G.neighborFinset z, ((A \ G.neighborFinset w).powersetCard 3).card ≤ ((W1.erase w1) ∩ G.neighborFinset z).card := by
        have hle : ∑ w ∈ (W1.erase w1) ∩ G.neighborFinset z, ((A \ G.neighborFinset w).powersetCard 3).card ≤ ∑ _w ∈ (W1.erase w1) ∩ G.neighborFinset z, (1 : ℕ) := Finset.sum_le_sum fun w hw => by


          have := hmiss_u3 w; have := hW1_degS w (erase_subset _ _ (mem_inter.mp hw).1)
          have hch := Nat.choose_le_choose 3 (show 7 - (G.neighborFinset w ∩ S).card ≤ 3 by omega); simp at hch; omega
        rwa [Finset.sum_const, smul_eq_mul, mul_one] at hle
      have h2 : ∑ w ∈ (W1.erase w1) \ G.neighborFinset z, ((A \ G.neighborFinset w).powersetCard 3).card = 0 :=
        sum_eq_zero fun w hw => by
          have := hmiss_u3 w
          have := hW1_degS_nz w (erase_subset _ _ (mem_sdiff.mp hw).1) (fun h => (mem_sdiff.mp hw).2 ((G.mem_neighborFinset z w).mpr h))
          have hch := Nat.choose_le_choose 3 (show 7 - (G.neighborFinset w ∩ S).card ≤ 2 by omega); simp at hch; omega
      have hsub : (W1.erase w1) ∩ G.neighborFinset z ⊆ W1 ∩ G.neighborFinset z := fun x hx =>
        mem_inter.mpr ⟨erase_subset _ _ (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩
      have h3 := card_le_card hsub; omega
    have hR_u3 : ∑ r ∈ R, ((A \ G.neighborFinset r).powersetCard 3).card ≤
        (R ∩ G.neighborFinset z).card * 4 + (2 - (R ∩ G.neighborFinset z).card) * 1 := by
      have hsplit : R = (R ∩ G.neighborFinset z) ∪ (R \ G.neighborFinset z) := (inter_union_sdiff_s5 R (G.neighborFinset z)).symm
      have hsum_split : ∑ r ∈ R, ((A \ G.neighborFinset r).powersetCard 3).card =
          ∑ r ∈ R ∩ G.neighborFinset z, ((A \ G.neighborFinset r).powersetCard 3).card +
          ∑ r ∈ R \ G.neighborFinset z, ((A \ G.neighborFinset r).powersetCard 3).card := by
        rw [← sum_union (disjoint_inter_sdiff_s5 R (G.neighborFinset z)), ← hsplit]
      have h1 : ∑ r ∈ R ∩ G.neighborFinset z, ((A \ G.neighborFinset r).powersetCard 3).card ≤
          (R ∩ G.neighborFinset z).card * 4 := by
        calc _ ≤ ∑ _r ∈ R ∩ G.neighborFinset z, 4 := sum_le_sum fun r hr => by
              have := hmiss_u3 r; have := hR_degS r (mem_inter.mp hr).1
              have hch := Nat.choose_le_choose 3 (show 7 - (G.neighborFinset r ∩ S).card ≤ 4 by omega)
              exact (hmiss_u3 r).trans (hch.trans (by decide : Nat.choose 4 3 ≤ 4))
          _ = _ := by rw [sum_const, smul_eq_mul]
      have h2 : ∑ r ∈ R \ G.neighborFinset z, ((A \ G.neighborFinset r).powersetCard 3).card ≤
          (2 - (R ∩ G.neighborFinset z).card) * 1 := by
        have hsc : (R \ G.neighborFinset z).card = 2 - (R ∩ G.neighborFinset z).card := by rw [card_sdiff, inter_comm, hR_eq2]
        calc _ ≤ ∑ _r ∈ R \ G.neighborFinset z, 1 := sum_le_sum fun r hr => by
              have := hmiss_u3 r; have := hR_degS_nz r (mem_sdiff.mp hr).1 (fun h => (mem_sdiff.mp hr).2 ((G.mem_neighborFinset z r).mpr h))
              have hch := Nat.choose_le_choose 3 (show 7 - (G.neighborFinset r ∩ S).card ≤ 3 by omega); simp at hch; omega
          _ = _ := by rw [sum_const, hsc, smul_eq_mul]
      rw [hsum_split]
      exact add_le_add h1 h2
    have hz_WR : (W1 ∩ G.neighborFinset z).card + (R ∩ G.neighborFinset z).card + (S ∩ G.neighborFinset z).card ≤ 4 := by
      have h1 : Disjoint (W1 ∩ G.neighborFinset z) (R ∩ G.neighborFinset z) :=
        Finset.disjoint_left.mpr fun x h1 h2 => (Finset.disjoint_left.mp hdisjW1R) (mem_inter.mp h1).1 (mem_inter.mp h2).1
      have h2 : Disjoint ((W1 ∩ G.neighborFinset z) ∪ (R ∩ G.neighborFinset z)) (S ∩ G.neighborFinset z) :=
        Finset.disjoint_left.mpr fun x hx hy => by
          rcases mem_union.mp hx with hW | hR
          · exact (Finset.disjoint_left.mp hdisjSW1) (mem_inter.mp hy).1 (mem_inter.mp hW).1
          · exact (Finset.disjoint_left.mp hdisjSR) (mem_inter.mp hy).1 (mem_inter.mp hR).1
      have hc := card_le_card (union_subset (union_subset inter_subset_right inter_subset_right) inter_subset_right :
        ((W1 ∩ G.neighborFinset z) ∪ (R ∩ G.neighborFinset z)) ∪ (S ∩ G.neighborFinset z) ⊆ G.neighborFinset z)
      rw [card_union_of_disjoint h2, card_union_of_disjoint h1, G.card_neighborFinset_eq_degree] at hc; omega
    have hRz_le2 : (R ∩ G.neighborFinset z).card ≤ 2 := (card_le_card inter_subset_left).trans (by omega)
    have hQ_sub : Q ⊆ ({z} ∪ (S \ A)) ∪ (W1.erase w1 ∪ R) := fun v hv => by
      have hvn := (mem_sdiff.mp hv).2
      rcases hpart_all v with rfl | hvS | hvW | hvR
      · exact mem_union_left _ (mem_union_left _ (mem_singleton_self _))
      · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hvS, fun h => hvn (mem_insert_of_mem h)⟩))
      · exact mem_union_right _ (mem_union_left _ (mem_erase.mpr ⟨fun h => hvn (h ▸ mem_insert_self _ _), hvW⟩))
      · exact mem_union_right _ (mem_union_right _ hvR)
    have hdisj_QS : Disjoint ({z} ∪ (S \ A)) (W1.erase w1 ∪ R) := Finset.disjoint_left.mpr fun x h1 h2 => by
      rcases mem_union.mp h1 with h1' | h1'
      · rw [mem_singleton.mp h1'] at h2; rcases mem_union.mp h2 with hW | hR
        · exact hzW1 (erase_subset _ _ hW)
        · exact hzR hR
      · rcases mem_union.mp h2 with hW | hR
        · exact (Finset.disjoint_left.mp hdisjSW1) (mem_sdiff.mp h1').1 (erase_subset _ _ hW)
        · exact (Finset.disjoint_left.mp hdisjSR) (mem_sdiff.mp h1').1 hR
    have hdisj_WR' : Disjoint (W1.erase w1) R := Disjoint.mono_left (erase_subset _ _) hdisjW1R
    have hdz_SA : Disjoint ({z} : Finset V) (S \ A) := Finset.disjoint_left.mpr fun x h1 h2 =>
      hzS ((mem_singleton.mp h1) ▸ (mem_sdiff.mp h2).1)
    have hSA_c : (S \ A).card = 7 - A.card := by rw [card_sdiff, inter_eq_left.mpr hAS, hScard]
    by_cases hA6 : 6 ≤ A.card
    · have hAp : 20 ≤ (A.powersetCard 3).card := by
        rw [card_powersetCard]; exact Nat.choose_le_choose 3 hA6 |>.trans' (by decide)
      have h1 : ∑ v ∈ {z} ∪ (S \ A), ((A \ G.neighborFinset v).powersetCard 3).card ≤
          (1 + (7 - A.card)) * (A.powersetCard 3).card := by
        rw [sum_union hdz_SA, sum_singleton]
        have hz_le := card_le_card (powersetCard_mono sdiff_subset : (A \ G.neighborFinset z).powersetCard 3 ⊆ A.powersetCard 3)
        have hSA_le : ∑ v ∈ S \ A, ((A \ G.neighborFinset v).powersetCard 3).card ≤ (7 - A.card) * (A.powersetCard 3).card := by
          calc _ ≤ ∑ _v ∈ S \ A, (A.powersetCard 3).card := sum_le_sum fun v _ => card_le_card (powersetCard_mono sdiff_subset)
            _ = _ := by rw [sum_const, hSA_c, smul_eq_mul]
        rw [add_mul, one_mul]; omega
      have hsum_le : ∑ v ∈ Q, ((A \ G.neighborFinset v).powersetCard 3).card ≤
          (1 + (7 - A.card)) * (A.powersetCard 3).card + 10 := by
        calc _ ≤ ∑ v ∈ ({z} ∪ (S \ A)) ∪ (W1.erase w1 ∪ R), _ := sum_le_sum_of_subset_of_nonneg hQ_sub (fun _ _ _ => Nat.zero_le _)
          _ = ∑ v ∈ {z} ∪ (S \ A), _ + (∑ v ∈ W1.erase w1, _ + ∑ v ∈ R, _) := by rw [sum_union hdisj_QS, sum_union hdisj_WR']
          _ ≤ _ := by omega
      exact hclose_u3 (by rcases (show A.card = 6 ∨ A.card = 7 by omega) with h | h <;> rw [h] at hsum_le <;> omega)
    · have hA5_eq : A.card = 5 := by omega
      have hAp10 : (A.powersetCard 3).card = 10 := by rw [card_powersetCard, hA5_eq]; decide
      by_cases h_strict39 : ∑ v ∈ Q, ((A \ G.neighborFinset v).powersetCard 3).card < 40
      · exact hclose_u3 (by rw [hAp10]; exact h_strict39)
      · -- Only when `R ∩ N(z)` has size 2, `W1 ∩ N(z)` has size 2, `N(z) ∩ A = ∅`, `N(S \ A) ∩ A = ∅`, AND `r1 ~ r2`?
        -- In fact: if `W1_u3 + R_u3 ≤ 8` OR `∃ a ∈ A, z ~ a` OR `∃ s ∈ S \ A, ∃ a ∈ A, s ~ a`: `hsum < 40`!
        have hz_A_0 : G.neighborFinset z ∩ A = ∅ := by
          by_contra hne; obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr hne
          have hc : (A \ G.neighborFinset z).card ≤ 4 := by
            rw [card_sdiff]; have := card_pos.mpr ⟨a, ha⟩; omega
          have hz_le4 : ((A \ G.neighborFinset z).powersetCard 3).card ≤ 4 := by
            rw [card_powersetCard]; exact (Nat.choose_le_choose 3 hc).trans (by decide)
          have hSA_le20 : ∑ v ∈ S \ A, ((A \ G.neighborFinset v).powersetCard 3).card ≤ 20 := by
            calc _ ≤ ∑ _v ∈ S \ A, (A.powersetCard 3).card := sum_le_sum fun v _ => card_le_card (powersetCard_mono sdiff_subset)
              _ = 20 := by rw [sum_const, hSA_c, hA5_eq, hAp10, smul_eq_mul]
          have hsum_le : ∑ v ∈ Q, ((A \ G.neighborFinset v).powersetCard 3).card ≤ 34 := by
            calc _ ≤ ∑ v ∈ ({z} ∪ (S \ A)) ∪ (W1.erase w1 ∪ R), _ := sum_le_sum_of_subset_of_nonneg hQ_sub (fun _ _ _ => Nat.zero_le _)
              _ = _ := by rw [sum_union hdisj_QS, sum_union hdisj_WR', sum_union hdz_SA, sum_singleton]
              _ ≤ 4 + 20 + 10 := by omega
          exact h_strict39 (by omega)
        have hSA_A_0 : ∀ s ∈ S \ A, G.neighborFinset s ∩ A = ∅ := fun s hs => by
          by_contra hne; obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr hne
          have hsc : ((A \ G.neighborFinset s).powersetCard 3).card ≤ 4 := by
            have hc : (A \ G.neighborFinset s).card ≤ 4 := by
              rw [card_sdiff]; have := card_pos.mpr ⟨a, ha⟩; omega
            rw [card_powersetCard]; exact (Nat.choose_le_choose 3 hc).trans (by decide)
          have hSA_le14 : ∑ v ∈ S \ A, ((A \ G.neighborFinset v).powersetCard 3).card ≤ 14 := by
            rw [← add_sum_erase (S \ A) _ hs]
            have h1 : ∑ v ∈ (S \ A).erase s, ((A \ G.neighborFinset v).powersetCard 3).card ≤ 10 := by
              calc _ ≤ ∑ _v ∈ (S \ A).erase s, (A.powersetCard 3).card := sum_le_sum fun v _ => card_le_card (powersetCard_mono sdiff_subset)
                _ = 10 := by rw [sum_const, card_erase_of_mem hs, hSA_c, hA5_eq, hAp10, smul_eq_mul]
            omega
          have hz_le10 : ((A \ G.neighborFinset z).powersetCard 3).card ≤ 10 := by
            have := card_le_card (powersetCard_mono sdiff_subset : (A \ G.neighborFinset z).powersetCard 3 ⊆ A.powersetCard 3); omega
          have hsum_le : ∑ v ∈ Q, ((A \ G.neighborFinset v).powersetCard 3).card ≤ 34 := by
            calc _ ≤ ∑ v ∈ ({z} ∪ (S \ A)) ∪ (W1.erase w1 ∪ R), _ := sum_le_sum_of_subset_of_nonneg hQ_sub (fun _ _ _ => Nat.zero_le _)
              _ = _ := by rw [sum_union hdisj_QS, sum_union hdisj_WR', sum_union hdz_SA, sum_singleton]
              _ ≤ 10 + 14 + 10 := by omega
          exact h_strict39 (by omega)
        have hRz_eq2 : (R ∩ G.neighborFinset z).card = 2 := by
          by_contra hlt
          have hWR_le8 : (W1 ∩ G.neighborFinset z).card + (R ∩ G.neighborFinset z).card * 4 + (2 - (R ∩ G.neighborFinset z).card) * 1 ≤ 8 := by omega
          have hz_le10 : ((A \ G.neighborFinset z).powersetCard 3).card ≤ 10 := by
            have := card_le_card (powersetCard_mono sdiff_subset : (A \ G.neighborFinset z).powersetCard 3 ⊆ A.powersetCard 3); omega
          have hSA_le20 : ∑ v ∈ S \ A, ((A \ G.neighborFinset v).powersetCard 3).card ≤ 20 := by
            calc _ ≤ ∑ _v ∈ S \ A, (A.powersetCard 3).card := sum_le_sum fun v _ => card_le_card (powersetCard_mono sdiff_subset)
              _ = 20 := by rw [sum_const, hSA_c, hA5_eq, hAp10, smul_eq_mul]
          have hsum_le : ∑ v ∈ Q, ((A \ G.neighborFinset v).powersetCard 3).card ≤ 38 := by
            calc _ ≤ ∑ v ∈ ({z} ∪ (S \ A)) ∪ (W1.erase w1 ∪ R), _ := sum_le_sum_of_subset_of_nonneg hQ_sub (fun _ _ _ => Nat.zero_le _)
              _ = _ := by rw [sum_union hdisj_QS, sum_union hdisj_WR', sum_union hdz_SA, sum_singleton]
              _ ≤ 10 + 20 + 8 := by omega
          exact h_strict39 (by omega)
        -- `R ⊆ N(z)` (`hRz_eq2 = 2 = R.card`), AND if `r1 ≁ r2`, `4 ≤ deg_S(r1)` and `4 ≤ deg_S(r2)` gives `R_u3 ≤ 2` (`< 40`!)!
        -- Thus `r1 ~ r2` (`∃ r1 r2, R = {r1, r2}, r1 ~ r2, r1 ~ z`), AND `|W1 ∩ N(z)| ≤ 2` (`W1_z` = `{z1, z2}` or smaller)!
        obtain ⟨r1, r2, hr12, hReq⟩ := card_eq_two.mp hR_eq2
        have hr1R : r1 ∈ R := hReq ▸ mem_insert_self _ _
        have hr2R : r2 ∈ R := hReq ▸ mem_insert_of_mem (mem_singleton_self _)
        have hR_sub_Nz : R ⊆ G.neighborFinset z := by
          have heq : R ∩ G.neighborFinset z = R :=
            eq_of_subset_of_card_le inter_subset_left (by omega)
          have h1 : R ∩ G.neighborFinset z ⊆ G.neighborFinset z := inter_subset_right
          rwa [heq] at h1
        have hr1z : G.Adj z r1 := (G.mem_neighborFinset z r1).mp (hR_sub_Nz (hReq ▸ mem_insert_self _ _))
        have hr2z : G.Adj z r2 := (G.mem_neighborFinset z r2).mp (hR_sub_Nz (hReq ▸ mem_insert_of_mem (mem_singleton_self _)))
        have hr1r2 : G.Adj r1 r2 := by
          by_contra hnr
          have hdeg_r : ∀ r ∈ R, 4 ≤ (G.neighborFinset r ∩ S).card := fun r hr => by
            rw [hR_eq_fib] at hr
            obtain ⟨⟨hrz, hrS⟩, hfr⟩ := (mem_filter.mp hr).2
            have hsub : G.neighborFinset r ⊆ insert z (G.neighborFinset r ∩ S) := fun x hx => by
              have hrx := (G.mem_neighborFinset r x).mp hx
              by_cases hxz : x = z; exact hxz ▸ mem_insert_self _ _
              by_cases hxS : x ∈ S; exact mem_insert_of_mem (mem_inter.mpr ⟨hx, hxS⟩)
              exfalso
              have hxf : x ∈ fib i2 := mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
                (hno ⟨r, hrz, hrS⟩ ⟨x, hxz, hxS⟩ hrx).symm.trans hfr⟩
              rw [← hR_eq_fib, hReq] at hxf; rcases mem_insert.mp hxf with rfl | hx'
              · rw [← hR_eq_fib, hReq] at hr; rcases mem_insert.mp hr with rfl | hr'
                · exact G.irrefl hrx
                · rw [mem_singleton.mp hr'] at hrx; exact hnr hrx.symm
              · rw [mem_singleton.mp hx'] at hrx
                rw [← hR_eq_fib, hReq] at hr; rcases mem_insert.mp hr with rfl | hr'
                · exact hnr hrx
                · rw [mem_singleton.mp hr'] at hrx; exact G.irrefl hrx
            have h1 := (card_le_card hsub).trans (card_insert_le _ _)
            have hdeg := hrest r hrz; rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
          have hR_u3' : ∑ r ∈ R, ((A \ G.neighborFinset r).powersetCard 3).card ≤ 2 := by
            calc _ ≤ ∑ _r ∈ R, 1 := sum_le_sum fun r hr => by
                  have := hmiss_u3 r; have := hdeg_r r hr
                  have hch := Nat.choose_le_choose 3 (show 7 - (G.neighborFinset r ∩ S).card ≤ 3 by omega); simp at hch; omega
              _ = 2 := by rw [sum_const, hR_eq2, smul_eq_mul, mul_one]
          have hz_le10 : ((A \ G.neighborFinset z).powersetCard 3).card ≤ 10 := by
            have := card_le_card (powersetCard_mono sdiff_subset : (A \ G.neighborFinset z).powersetCard 3 ⊆ A.powersetCard 3); omega
          have hSA_le20 : ∑ v ∈ S \ A, ((A \ G.neighborFinset v).powersetCard 3).card ≤ 20 := by
            calc _ ≤ ∑ _v ∈ S \ A, (A.powersetCard 3).card := sum_le_sum fun v _ => card_le_card (powersetCard_mono sdiff_subset)
              _ = 20 := by rw [sum_const, hSA_c, hA5_eq, hAp10, smul_eq_mul]
          have hsum_le : ∑ v ∈ Q, ((A \ G.neighborFinset v).powersetCard 3).card ≤ 34 := by
            calc _ ≤ ∑ v ∈ ({z} ∪ (S \ A)) ∪ (W1.erase w1 ∪ R), _ := sum_le_sum_of_subset_of_nonneg hQ_sub (fun _ _ _ => Nat.zero_le _)
              _ = _ := by rw [sum_union hdisj_QS, sum_union hdisj_WR', sum_union hdz_SA, sum_singleton]
              _ ≤ 10 + 20 + (2 + 2) := by omega
          exact h_strict39 (by omega)
        -- Now `r1 ~ r2`, `r1 ~ z`, `|W1 ∩ N(z)| ≤ 2`:
        -- `r1` hits `≥ 1` of `A` (`deg_S(r1) ≥ 3` and `|S \ A| = 2`!), pick `s1 ∈ N(r1) ∩ A`,
        -- and pick `S' ⊆ A` (`|S'| = 3`) with `s1 ∈ S'` covering ALL of `W1 ∩ N(z)` (`≤ 2` verts, each hits `≥ 2` of `A`!):
        have hr1_A : (G.neighborFinset r1 ∩ A).Nonempty := by
          have hsub : G.neighborFinset r1 ∩ S ⊆ (G.neighborFinset r1 ∩ A) ∪ (S \ A) := fun s hs => by
            by_cases hsA : s ∈ A; exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hs).1, hsA⟩)
            exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_inter.mp hs).2, hsA⟩)
          have h1 := (card_le_card hsub).trans (card_union_le _ _); rw [hSA_c, hA5_eq] at h1
          have := hR_degS r1 (hReq ▸ mem_insert_self _ _); exact card_pos.mp (by omega)
        obtain ⟨s1, hs1⟩ := hr1_A
        have hs1A := (mem_inter.mp hs1).2
        have hr1s1 : G.Adj r1 s1 := (G.mem_neighborFinset r1 s1).mp (mem_inter.mp hs1).1
        have hw1s1 : G.Adj w1 s1 := (G.mem_neighborFinset w1 s1).mp (mem_inter.mp hs1A).1
        -- Pick `{s2, s3} ⊆ A.erase s1` covering `W1 ∩ N(z)` (`≤ 2` verts)!
        have hBz_cov : ∃ S2 ∈ (A.erase s1).powersetCard 2, ∀ w ∈ W1 ∩ G.neighborFinset z, G.Adj s1 w ∨ ∃ s ∈ S2, G.Adj s w := by
          let Bz := (W1 ∩ G.neighborFinset z).filter (fun w => ¬ G.Adj s1 w)
          have hBz_le2 : Bz.card ≤ 2 := (card_le_card (filter_subset (fun w => ¬ G.Adj s1 w) (W1 ∩ G.neighborFinset z))).trans (by omega)
          have hAe_c : (A.erase s1).card = 4 := by rw [card_erase_of_mem hs1A, hA5_eq]
          have hAp6 : ((A.erase s1).powersetCard 2).card = 6 := by rw [card_powersetCard, hAe_c]; decide
          have hsum_Bz : ∑ w ∈ Bz, (((A.erase s1) \ G.neighborFinset w).powersetCard 2).card < ((A.erase s1).powersetCard 2).card := by
            calc _ ≤ ∑ _w ∈ Bz, 1 := sum_le_sum fun w hw => by
                  have hwW := (mem_inter.mp (mem_filter.mp hw).1).1
                  have hns1 := (mem_filter.mp hw).2
                  have hsub : (A.erase s1) \ G.neighborFinset w ⊆ (S \ G.neighborFinset w).erase s1 := fun s hs =>
                    mem_erase.mpr ⟨(mem_erase.mp (mem_sdiff.mp hs).1).1, mem_sdiff.mpr ⟨hAS (erase_subset _ _ (mem_sdiff.mp hs).1), (mem_sdiff.mp hs).2⟩⟩
                  have hs1_mem : s1 ∈ S \ G.neighborFinset w := mem_sdiff.mpr ⟨hAS hs1A, fun h => hns1 ((G.mem_neighborFinset w s1).mp h).symm⟩
                  have hc : ((A.erase s1) \ G.neighborFinset w).card ≤ 2 := by
                    have h1 := card_le_card hsub
                    have h2 : ((S \ G.neighborFinset w).erase s1).card = (S \ G.neighborFinset w).card - 1 := by
                      rw [card_erase_of_mem hs1_mem]
                    have h3 : (S \ G.neighborFinset w).card = S.card - (G.neighborFinset w ∩ S).card := card_sdiff
                    have h4 := hW1_degS w hwW
                    omega
                  rw [card_powersetCard]; have hch := Nat.choose_le_choose 2 hc; simp at hch; exact hch
              _ = Bz.card := by rw [sum_const, smul_eq_mul, mul_one]
              _ < _ := by omega
          obtain ⟨S2, hS2mem, hS2_0⟩ := exists_zero_miss_powersetCard_s5 G (A.erase s1) Bz 2 hsum_Bz
          refine ⟨S2, hS2mem, fun w hw => ?_⟩
          by_cases hw_s1 : G.Adj s1 w; exact Or.inl hw_s1
          exact Or.inr (hS2_0 w (mem_filter.mpr ⟨hw, hw_s1⟩))
        obtain ⟨S2, hS2mem, hBz_cov'⟩ := hBz_cov
        obtain ⟨hS2sub, hS2c⟩ := mem_powersetCard.mp hS2mem
        let S' := insert s1 S2
        have hS'sub : S' ⊆ A := insert_subset hs1A (hS2sub.trans (erase_subset _ _))
        have hS'c : S'.card = 3 := by rw [card_insert_of_notMem (fun h => (mem_erase.mp (hS2sub h)).1 rfl), hS2c]
        let D := insert r1 (insert w1 S')
        have hD_c : D.card ≤ 5 := (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by omega)))
        have hD_conn : (G.induce (D : Set V)).Connected :=
          connected_insert_of_adj G (insert w1 S')
            (connected_insert_star G w1 S' fun s hs => (G.mem_neighborFinset w1 s).mp (mem_inter.mp (hS'sub hs)).1)
            r1 s1 (mem_insert_of_mem (mem_insert_self _ _)) hr1s1.symm
        let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
        have hUncov_sub : Uncov ⊆ S \ A := fun v hv => by
          have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
          rcases hpart_all v with rfl | hvS | hvW | hvR
          · exact absurd hr1z.symm (hvno r1 (mem_insert_self _ _))
          · exact mem_sdiff.mpr ⟨hvS, fun h => hvno w1 (mem_insert_of_mem (mem_insert_self _ _)) ((G.mem_neighborFinset w1 v).mp (mem_inter.mp h).1)⟩
          · by_cases hwz : G.Adj z v
            · rcases hBz_cov' v (mem_inter.mpr ⟨hvW, (G.mem_neighborFinset z v).mpr hwz⟩) with h1 | ⟨s, hs, h2⟩
              · exact absurd h1 (hvno s1 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))
              · exact absurd h2 (hvno s (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hs))))
            · have hsub : S' ⊆ S := hS'sub.trans hAS
              have hex : ∃ s ∈ S', G.Adj s v := by
                by_contra hno; push Not at hno
                have hsub2 : S' ⊆ S \ G.neighborFinset v := fun s hs =>
                  mem_sdiff.mpr ⟨hsub hs, fun h => hno s hs ((G.mem_neighborFinset v s).mp h).symm⟩
                have h1 := card_le_card hsub2; rw [card_sdiff, hScard] at h1
                have hS3 := hS'c
                have := hW1_degS_nz v hvW hwz; omega
              obtain ⟨s, hs, hsv⟩ := hex
              exact absurd hsv (hvno s (mem_insert_of_mem (mem_insert_of_mem hs)))
          · rw [hReq] at hvR; rcases mem_insert.mp hvR with rfl | hvR'
            · exact absurd (mem_insert_self _ _) hvnotD
            · rw [mem_singleton.mp hvR'] at hvno; exact absurd hr1r2 (hvno r1 (mem_insert_self _ _))
        have hUncov_le : Uncov.card ≤ 2 := by have := card_le_card hUncov_sub; rw [hSA_c, hA5_eq] at this; omega
        have habs := cds_absorption G hConn D ⟨w1, mem_insert_of_mem (mem_insert_self _ _)⟩ hD_conn
        have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by omega
        have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
        push_cast at h10r
        have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
        linarith



end WOWII190
