import WOWII190.DelZ_SmallDelta_A0
import WOWII190.OreTraceable

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma isConnectedSet_singleton (G : SimpleGraph V) (x : V) :
    IsConnectedSet G ({x} : Finset V) :=
  ⟨⟨x, mem_singleton_self x⟩, fun a ha b hb => by
    rw [mem_singleton.mp ha, mem_singleton.mp hb]; exact rIn_refl G _ (mem_singleton_self x)⟩

private lemma delZ_smallDelta_a1_noedge_absurd (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s : ℕ} (hs : 8 ≤ s)
    (hn : Fintype.card V = 2 * s + 3)
    (hdz : G.degree z < s)
    (hLs : Ls G < 2 * (s : ℝ))
    (S W : Finset V) (hzS : z ∉ S) (hzW : z ∉ W) (hdisj : Disjoint S W)
    (hSc : S.card = s) (hWc : W.card = s + 2)
    (hpart : ∀ v : V, v = z ∨ v ∈ S ∨ v ∈ W)
    (hW_full : ∀ w ∈ W, ¬ G.Adj z w → ∀ x ∈ S, G.Adj w x)
    (hW_miss : ∀ w ∈ W, (S.filter (fun x => ¬ G.Adj x w)).card ≤ 1) :
    False := by
  classical
  have hWnZ : 0 < (W \ G.neighborFinset z).card := by
    have h1 := card_le_card (inter_subset_left : G.neighborFinset z ∩ W ⊆ G.neighborFinset z)
    rw [G.card_neighborFinset_eq_degree] at h1
    have hsd : (W \ G.neighborFinset z).card = W.card - (G.neighborFinset z ∩ W).card := by
      have : W \ G.neighborFinset z = W \ (G.neighborFinset z ∩ W) := by ext x; simp
      rw [this, Finset.card_sdiff_of_subset inter_subset_right]
    omega
  obtain ⟨b1, hb1_sd⟩ := card_pos.mp hWnZ
  have hb1W : b1 ∈ W := (mem_sdiff.mp hb1_sd).1
  have hb1nz : ¬ G.Adj z b1 := fun h => (mem_sdiff.mp hb1_sd).2 ((G.mem_neighborFinset z b1).mpr h)
  have hb1_all : ∀ x ∈ S, G.Adj b1 x := hW_full b1 hb1W hb1nz
  have hz_ne : (G.neighborFinset z).Nonempty := by
    obtain ⟨p⟩ := hConn z b1
    cases p with
    | nil => exact absurd hb1W hzW
    | cons hzw _ => exact ⟨_, (G.mem_neighborFinset z _).mpr hzw⟩
  obtain ⟨vz, hvzN⟩ := hz_ne
  have hvz_adj : G.Adj z vz := (G.mem_neighborFinset z vz).mp hvzN
  have hvz_ne_z : vz ≠ z := hvz_adj.ne.symm
  rcases hpart vz with hveq | hvzS | hvzW
  · exact hvz_ne_z hveq
  · obtain ⟨x2, hx2⟩ := card_pos.mp (by rw [card_erase_of_mem hvzS]; omega : 0 < (S.erase vz).card)
    have hx2S : x2 ∈ S := (mem_erase.mp hx2).2
    have hx2ne : x2 ≠ vz := (mem_erase.mp hx2).1
    let D : Finset V := insert x2 (insert vz ({b1} : Finset V))
    have hD_card : D.card ≤ 3 := by
      have h1 := card_insert_le (a := x2) (s := insert vz ({b1} : Finset V))
      have h2 := card_insert_le (a := vz) (s := ({b1} : Finset V))
      rw [card_singleton] at h2; dsimp only [D]; omega
    have hD_conn : IsConnectedSet G D := by
      have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_singleton G b1) (mem_singleton_self b1) (hb1_all vz hvzS).symm
      exact isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self b1)) (hb1_all x2 hx2S).symm
    have hD_dom : IsDomSet G D := by
      intro v
      rcases hpart v with hveq | hvS | hvW
      · exact ⟨vz, mem_insert_of_mem (mem_insert_self vz _), by rw [hveq]; exact mem_insert_of_mem ((G.mem_neighborFinset z vz).mpr hvz_adj)⟩
      · exact ⟨b1, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b1)),
          mem_insert_of_mem ((G.mem_neighborFinset v b1).mpr (hb1_all v hvS).symm)⟩
      · by_cases h1 : G.Adj vz v
        · exact ⟨vz, mem_insert_of_mem (mem_insert_self vz _), mem_insert_of_mem ((G.mem_neighborFinset v vz).mpr h1.symm)⟩
        · by_cases h2 : G.Adj x2 v
          · exact ⟨x2, mem_insert_self x2 _, mem_insert_of_mem ((G.mem_neighborFinset v x2).mpr h2.symm)⟩
          · exfalso
            have hsub : ({x2, vz} : Finset V) ⊆ S.filter (fun x => ¬ G.Adj x v) := fun y hy => by
              rcases mem_insert.mp hy with hyeq | hy'
              · rw [hyeq]; exact mem_filter.mpr ⟨hx2S, h2⟩
              · rw [mem_singleton.mp hy']; exact mem_filter.mpr ⟨hvzS, h1⟩
            have hc := card_le_card hsub; rw [card_pair hx2ne] at hc; have hm := hW_miss v hvW; omega
    have hls := ls_ge_of_cds G D hD_conn hD_dom
    have hle : (2 * s : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
      exact_mod_cast (show 2 * s ≤ Fintype.card V - D.card by omega)
    linarith
  · let A := G.neighborFinset vz ∩ S
    let B := (W.erase vz).filter (fun w => G.Adj z w)
    have hAc : s - 1 ≤ A.card := by
      have h1 := hW_miss vz hvzW
      have h2 : S.filter (fun x => G.Adj x vz) = A := by
        ext x; simp [A, mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
      have h3 := Finset.card_filter_add_card_filter_not (s := S) (p := fun x => G.Adj x vz)
      rw [h2] at h3; omega
    have hBc : B.card ≤ s - 2 := by
      have hsub : B ⊆ (G.neighborFinset z).erase vz := fun w hw =>
        mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp hw).1).1, (G.mem_neighborFinset z w).mpr (mem_filter.mp hw).2⟩
      have h1 := card_le_card hsub; rw [card_erase_of_mem hvzN, G.card_neighborFinset_eq_degree] at h1; omega
    have hB_miss : ∀ w ∈ B, (A.filter (fun x => ¬ G.Adj x w)).card ≤ 1 := fun w hw =>
      le_trans (card_le_card (Finset.filter_subset_filter _ inter_subset_right))
        (hW_miss w (mem_erase.mp (mem_filter.mp hw).1).2)
    obtain ⟨x1, hx1A, hx1_zero⟩ := exists_single_avg G A B (r := 1) (m := 0) hB_miss (by omega)
    have hx1S : x1 ∈ S := (mem_inter.mp hx1A).2
    have hx1vz : G.Adj vz x1 := (G.mem_neighborFinset vz x1).mp (mem_inter.mp hx1A).1
    have hx1W : ∀ w ∈ W, G.Adj x1 w := fun w hw => by
      by_cases hweq : w = vz
      · rw [hweq]; exact hx1vz.symm
      · by_cases hwz : G.Adj z w
        · have hwB : w ∈ B := mem_filter.mpr ⟨mem_erase.mpr ⟨hweq, hw⟩, hwz⟩
          by_contra hna
          have hpos : 0 < (B.filter (fun b => ¬ G.Adj x1 b)).card := card_pos.mpr ⟨w, mem_filter.mpr ⟨hwB, hna⟩⟩
          omega
        · exact (hW_full w hw hwz x1 hx1S).symm
    let D : Finset V := insert vz (insert x1 ({b1} : Finset V))
    have hD_card : D.card ≤ 3 := by
      have h1 := card_insert_le (a := vz) (s := insert x1 ({b1} : Finset V))
      have h2 := card_insert_le (a := x1) (s := ({b1} : Finset V))
      rw [card_singleton] at h2; dsimp only [D]; omega
    have hD_conn : IsConnectedSet G D := by
      have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_singleton G b1) (mem_singleton_self b1) (hb1_all x1 hx1S).symm
      exact isConnectedSet_insert_of_adj G h1 (mem_insert_self x1 _) hx1vz
    have hD_dom : IsDomSet G D := by
      intro v
      rcases hpart v with hveq | hvS | hvW
      · exact ⟨vz, mem_insert_self vz _, by rw [hveq]; exact mem_insert_of_mem ((G.mem_neighborFinset z vz).mpr hvz_adj)⟩
      · exact ⟨b1, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b1)),
          mem_insert_of_mem ((G.mem_neighborFinset v b1).mpr (hb1_all v hvS).symm)⟩
      · exact ⟨x1, mem_insert_of_mem (mem_insert_self x1 _),
          mem_insert_of_mem ((G.mem_neighborFinset v x1).mpr (hx1W v hvW).symm)⟩
    have hls := ls_ge_of_cds G D hD_conn hD_dom
    have hle : (2 * s : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
      exact_mod_cast (show 2 * s ≤ Fintype.card V - D.card by omega)
    linarith

lemma delZ_smallDelta_a1 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s Δ : ℕ}
    (hs : 8 ≤ s) (hΔ1 : 1 ≤ Δ) (hΔ4 : Δ ≤ 4)
    (hn : Fintype.card V = 2 * s + Δ)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hdz : G.degree z < s)
    (hLs : Ls G < 2 * (s : ℝ))
    (S : Finset V) (hzS : z ∉ S) (hScard : S.card = s)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (s + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    IsTraceable G := by
  classical
  let fib : Fin (s + 1) → Finset V := fun i =>
    Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = i)
  have hfib_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (s + 1))) fib := by
    intro i _ j _ hij; change Disjoint (fib i) (fib j); rw [Finset.disjoint_left]
    intro w hw1 hw2; simp only [fib, mem_filter, mem_univ, true_and] at hw1 hw2
    exact hij (hw1.choose_spec.symm.trans hw2.choose_spec)
  have hfib_ne : ∀ i : Fin (s + 1), 1 ≤ (fib i).card := fun i => by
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
  have hsum_fib : ∑ i : Fin (s + 1), (fib i).card = s + Δ - 1 := by
    have h := congrArg Finset.card hunion_eq
    rw [card_union_of_disjoint hdisj_zS, card_biUnion hfib_disj, card_insert_of_notMem hzS, card_univ] at h
    omega
  have hsum_ge : s + 1 ≤ ∑ i : Fin (s + 1), (fib i).card := by
    calc s + 1 = ∑ _i : Fin (s + 1), 1 := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      _ ≤ _ := Finset.sum_le_sum fun i _ => hfib_ne i
  have hΔ2 : 2 ≤ Δ := by omega
  let I1 : Finset (Fin (s + 1)) := Finset.univ.filter (fun i => (fib i).card = 1)
  let I2 : Finset (Fin (s + 1)) := Finset.univ.filter (fun i => 2 ≤ (fib i).card)
  have hI_disj : Disjoint I1 I2 := by
    rw [Finset.disjoint_left]; intro i h1 h2; simp only [I1, I2, mem_filter] at h1 h2; omega
  have hI_un : I1 ∪ I2 = Finset.univ := by
    ext i; simp only [mem_union, I1, I2, mem_filter, mem_univ, true_and, iff_true]
    have := hfib_ne i; omega
  have hI_part : I1.card + I2.card = s + 1 := by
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
  have hW1_R_sum : W1.card + R.card = s + Δ - 1 := by
    rw [card_biUnion (hfib_disj.subset (subset_univ _)), card_biUnion (hfib_disj.subset (subset_univ _)),
        ← Finset.sum_union hI_disj, hI_un]; exact hsum_fib
  have hI2_le : I2.card ≤ Δ - 2 := by omega
  have hR_le : R.card ≤ 2 * (Δ - 2) := by omega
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
    by_cases hvz : v = z
    · exact Or.inl hvz
    · by_cases hvS : v ∈ S
      · exact Or.inr (Or.inl hvS)
      · have hfib : v ∈ Finset.univ.biUnion fib := by
          have := hunion_eq ▸ mem_univ v
          rcases mem_union.mp this with h1 | h2
          · exact h1
          · exfalso; rcases mem_insert.mp h2 with hveq | hS; exact hvz hveq; exact hvS hS
        obtain ⟨i, _, hvi⟩ := mem_biUnion.mp hfib
        by_cases h1 : (fib i).card = 1
        · exact Or.inr (Or.inr (Or.inl (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, h1⟩, hvi⟩)))
        · have := hfib_ne i
          exact Or.inr (Or.inr (Or.inr (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, by omega⟩, hvi⟩)))
  have hW1_nbr : ∀ w ∈ W1, G.neighborFinset w ⊆ insert z S := by
    intro w hw
    simp only [W1, mem_biUnion, I1, mem_filter, mem_univ, true_and] at hw
    obtain ⟨i, hi1, hwi⟩ := hw; obtain ⟨⟨hwz, hwS⟩, hfw⟩ := (mem_filter.mp hwi).2
    intro x hx; have hadj : G.Adj w x := (G.mem_neighborFinset w x).mp hx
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
  have hW1_degS : ∀ w ∈ W1, s - 1 ≤ (G.neighborFinset w ∩ S).card := fun w hw => by
    have hsub : G.neighborFinset w ⊆ insert z (G.neighborFinset w ∩ S) := fun x hx => by
      rcases mem_insert.mp (hW1_nbr w hw hx) with hxz | hxS
      · rw [hxz]; exact mem_insert_self z _
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hx, hxS⟩)
    have h1 := card_le_card hsub; have h2 := card_insert_le (a := z) (s := G.neighborFinset w ∩ S)
    have hdeg := hrest w (fun h => hzW1 (h ▸ hw)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  have hW1_full : ∀ w ∈ W1, ¬ G.Adj z w → ∀ x ∈ S, G.Adj w x := fun w hw hnz => by
    have hsub : G.neighborFinset w ⊆ S := fun x hx => by
      rcases mem_insert.mp (hW1_nbr w hw hx) with hxz | hxS
      · exact absurd (hxz ▸ (G.mem_neighborFinset w x).mp hx).symm hnz
      · exact hxS
    have hdeg := hrest w (fun h => hzW1 (h ▸ hw)); rw [← G.card_neighborFinset_eq_degree] at hdeg
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    intro x hx; rw [← heq] at hx; exact (G.mem_neighborFinset w x).mp hx
  have hW1_miss : ∀ w ∈ W1, (S.filter (fun x => ¬ G.Adj x w)).card ≤ 1 := fun w hw => by
    have h1 := hW1_degS w hw
    have h2 : S.filter (fun x => G.Adj x w) = G.neighborFinset w ∩ S := by
      ext x; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
    have h3 := Finset.card_filter_add_card_filter_not (s := S) (p := fun x => G.Adj x w)
    rw [h2] at h3; omega
  have hfib_le : ∀ i : Fin (s + 1), (fib i).card ≤ Δ - 1 := by
    intro i
    have hother : s ≤ ∑ j ∈ Finset.univ.erase i, (fib j).card := by
      calc s = ∑ _j ∈ Finset.univ.erase i, 1 := by
            rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, smul_eq_mul, mul_one]; simp
        _ ≤ _ := Finset.sum_le_sum fun j _ => hfib_ne j
    have hsplit := Finset.add_sum_erase Finset.univ (fun j => (fib j).card) (mem_univ i)
    have htot : (fib i).card + ∑ j ∈ Finset.univ.erase i, (fib j).card = s + Δ - 1 := by
      rw [hsplit]; exact hsum_fib
    omega
  have hR_degS : ∀ v ∈ R, s - (Δ - 1) ≤ (G.neighborFinset v ∩ S).card := by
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
  rcases (show Δ = 2 ∨ Δ = 3 ∨ Δ = 4 by omega) with rfl | rfl | rfl
  · have hR0 : R = ∅ := card_eq_zero.mp (by omega)
    have hW1c : W1.card = s + 1 := by omega
    by_cases hNzW : ∃ z1 ∈ W1, G.Adj z z1
    · obtain ⟨z1, hz1W, hzz1⟩ := hNzW
      let W' := W1.erase z1
      have hW'c : W'.card = s := by rw [card_erase_of_mem hz1W]; omega
      have hdisjSW' : Disjoint S W' := Disjoint.mono_right (erase_subset z1 W1) hdisjSW1
      have hW'deg : ∀ x ∈ S, 2 ≤ (G.neighborFinset x ∩ W').card := fun x hx => by
        have hsub : W' \ G.neighborFinset z ⊆ G.neighborFinset x ∩ W' := fun w hw => by
          have hwW' := (mem_sdiff.mp hw).1; have hwW := (mem_erase.mp hwW').2
          have hwnz : ¬ G.Adj z w := fun h => (mem_sdiff.mp hw).2 ((G.mem_neighborFinset z w).mpr h)
          exact mem_inter.mpr ⟨(G.mem_neighborFinset x w).mpr (hW1_full w hwW hwnz x hx).symm, hwW'⟩
        have h1 := card_le_card hsub
        have h2 : (G.neighborFinset z ∩ W').card ≤ s - 2 := by
          have hs' : G.neighborFinset z ∩ W' ⊆ (G.neighborFinset z).erase z1 := fun w hw =>
            mem_erase.mpr ⟨(mem_erase.mp (mem_inter.mp hw).2).1, (mem_inter.mp hw).1⟩
          have hc := card_le_card hs'
          rw [card_erase_of_mem ((G.mem_neighborFinset z z1).mpr hzz1), G.card_neighborFinset_eq_degree] at hc; omega
        have hsd : (W' \ G.neighborFinset z).card = W'.card - (G.neighborFinset z ∩ W').card := by
          have : W' \ G.neighborFinset z = W' \ (G.neighborFinset z ∩ W') := by ext y; simp
          rw [this, Finset.card_sdiff_of_subset inter_subset_right]
        omega
      have hore : ∀ x ∈ S, ∀ y ∈ W', ¬ G.Adj x y → s + 1 ≤ (G.neighborFinset x ∩ W').card + (G.neighborFinset y ∩ S).card :=
        fun x hx y hy _ => by have h1 := hW'deg x hx; have h2 := hW1_degS y (mem_erase.mp hy).2; omega
      obtain ⟨fx, fy, hfx_inj, hfy_inj, hfx_S, hfy_W', hs1, hs2⟩ :=
        bipartite_hamCycle_of_ore G S W' hdisjSW' (k := s) (by omega) hScard hW'c hore
      have hfx_surj : ∀ y ∈ S, ∃ i : Fin s, fx i = y := fun y hy => by
        have hsub : Finset.univ.image fx ⊆ S := fun x hx => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hfx_S i
        have heq : Finset.univ.image fx = S :=
          Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ hfx_inj, Finset.card_univ, Fintype.card_fin]; omega)
        have hmem : y ∈ Finset.univ.image fx := by rw [heq]; exact hy
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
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
        dsimp only [Q1, PathVec.consHead] at h
        split_ifs at h
        · exact hzW1 (h ▸ hz1W)
        · rcases mem_union.mp (h ▸ hPSW' _) with hS | hW'
          · exact hzS hS
          · exact hzW1 (mem_erase.mp hW').2
      let Q2 := Q1.consHead z hz_not (by simp [Q1, PathVec.consHead]; exact hzz1)
      exact isTraceable_of_pathVec_card G Q2 (by omega)
    · exfalso; push Not at hNzW
      obtain ⟨b1, hb1W⟩ := card_pos.mp (by omega : 0 < W1.card)
      have hz_ne : (G.neighborFinset z).Nonempty := by
        obtain ⟨p⟩ := hConn z b1
        cases p with
        | nil => exact absurd hb1W hzW1
        | cons hzw _ => exact ⟨_, (G.mem_neighborFinset z _).mpr hzw⟩
      obtain ⟨vz, hvzN⟩ := hz_ne
      have hvz_adj : G.Adj z vz := (G.mem_neighborFinset z vz).mp hvzN
      have hvzS : vz ∈ S := by
        rcases hpart_all vz with hveq | hS | hW | hR
        · exact absurd (hveq ▸ hvz_adj) G.irrefl
        · exact hS
        · exact absurd hvz_adj (hNzW vz hW)
        · rw [hR0] at hR; exact absurd hR (notMem_empty vz)
      let D : Finset V := insert vz ({b1} : Finset V)
      have hD_card : D.card ≤ 2 := by
        have h1 := card_insert_le (a := vz) (s := ({b1} : Finset V)); rw [card_singleton] at h1; dsimp only [D]; omega
      have hD_conn : IsConnectedSet G D :=
        isConnectedSet_insert_of_adj G (isConnectedSet_singleton G b1) (mem_singleton_self b1) (hW1_full b1 hb1W (hNzW b1 hb1W) vz hvzS).symm
      have hD_dom : IsDomSet G D := by
        intro v
        rcases hpart_all v with hveq | hvS | hvW | hvR
        · exact ⟨vz, mem_insert_self vz _, by rw [hveq]; exact mem_insert_of_mem ((G.mem_neighborFinset z vz).mpr hvz_adj)⟩
        · exact ⟨b1, mem_insert_of_mem (mem_singleton_self b1),
            mem_insert_of_mem ((G.mem_neighborFinset v b1).mpr (hW1_full b1 hb1W (hNzW b1 hb1W) v hvS).symm)⟩
        · exact ⟨vz, mem_insert_self vz _,
            mem_insert_of_mem ((G.mem_neighborFinset v vz).mpr (hW1_full v hvW (hNzW v hvW) vz hvzS))⟩
        · rw [hR0] at hvR; exact absurd hvR (notMem_empty v)
      have hls := ls_ge_of_cds G D hD_conn hD_dom
      have hle : (2 * s : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
        exact_mod_cast (show 2 * s ≤ Fintype.card V - D.card by omega)
      linarith
  · by_cases hI20 : I2.card = 0
    · exfalso
      have hI2e : I2 = ∅ := Finset.card_eq_zero.mp hI20
      have hR0 : R = ∅ := by dsimp only [R]; rw [hI2e, Finset.biUnion_empty]
      have hR0c : R.card = 0 := by rw [hR0]; exact card_empty
      have hW1s2 : W1.card = s + 2 := by omega
      exact delZ_smallDelta_a1_noedge_absurd G hConn z hs hn hdz hLs S W1 hzS hzW1 hdisjSW1 hScard hW1s2
        (fun v => by rcases hpart_all v with h1 | h2 | h3 | h4; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr h3); rw [hR0] at h4; exact absurd h4 (notMem_empty v))
        hW1_full hW1_miss
    · have hsum2 : (∑ i ∈ I1, (fib i).card) + (∑ i ∈ I2, (fib i).card) = s + 3 - 1 := by
        rw [← Finset.sum_union hI_disj, hI_un]; exact hsum_fib
      have hs1 : (∑ i ∈ I1, (fib i).card) = I1.card := by
        have hh : (∑ i ∈ I1, (fib i).card) = ∑ _i ∈ I1, (1:ℕ) :=
          Finset.sum_congr rfl fun i hi => (mem_filter.mp hi).2
        rw [hh, Finset.sum_const, smul_eq_mul, mul_one]
      have hs2 : (∑ i ∈ I2, (fib i).card) = 2 * I2.card := by
        have hle : (∑ i ∈ I2, (fib i).card) ≤ ∑ _i ∈ I2, (2:ℕ) :=
          Finset.sum_le_sum fun i hi => by have hl := hfib_le i; omega
        have hge : (∑ _i ∈ I2, (2:ℕ)) ≤ ∑ i ∈ I2, (fib i).card :=
          Finset.sum_le_sum fun i hi => (mem_filter.mp hi).2
        have e1 : (∑ _i ∈ I2, (2:ℕ)) = 2 * I2.card := by
          rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        omega
      have hkey : I1.card + 2 * I2.card = s + 3 - 1 := by rw [← hs1, ← hs2]; exact hsum2
      have hI2_1 : I2.card = 1 := by omega
      have hR_2 : R.card = 2 := by omega
      have hW1_s : W1.card = s := by omega
      obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hI2_1
      have hR_fib : R = fib i0 := by dsimp only [R]; rw [hi0, Finset.singleton_biUnion]
      obtain ⟨rx, ry, hrxry, hR_pair⟩ := Finset.card_eq_two.mp hR_2
      have hrxR : rx ∈ R := by rw [hR_pair]; simp
      have hryR : ry ∈ R := by rw [hR_pair]; simp
      by_cases hrxry_adj : G.Adj rx ry
      · by_cases hS2 : ∀ x ∈ S, 2 ≤ (G.neighborFinset x ∩ W1).card
        · have hore : ∀ x ∈ S, ∀ y ∈ W1, ¬ G.Adj x y → s + 1 ≤ (G.neighborFinset x ∩ W1).card + (G.neighborFinset y ∩ S).card :=
            fun x hx y hy _ => by have h1 := hS2 x hx; have h2 := hW1_degS y hy; omega
          obtain ⟨fx, fy, hfx_inj, hfy_inj, hfx_S, hfy_W1, hs1, hs2⟩ :=
            bipartite_hamCycle_of_ore G S W1 hdisjSW1 (k := s) (by omega) hScard hW1_s hore
          by_cases hmatch : ∃ j : Fin s, G.Adj z (fy j) ∧ G.Adj rx (fx j)
          · obtain ⟨j, hzj, hrxj⟩ := hmatch
            obtain ⟨P, hP0, hPl, hPSW⟩ := bipartiteCycle_path_yx G S W1 hdisjSW1 (by omega) fx fy hfx_inj hfy_inj hfx_S hfy_W1 hs1 hs2 j
            have hz_not : ∀ i, P.f i ≠ z := fun i h => by
              rcases mem_union.mp (h ▸ hPSW i) with hS | hW; exact hzS hS; exact hzW1 hW
            let Q1 := P.consHead z hz_not (hP0 ▸ hzj)
            have hQ1l : Q1.f (Fin.last _) = fx j := by
              dsimp only [Q1, PathVec.consHead]
              have hnz : ¬ ((Fin.last (2 * s - 1 + 1)).1 = 0) := by simp
              simp only [hnz, ↓reduceDIte]; convert hPl using 2; exact Fin.ext (by simp)
            have hrx_not : ∀ i, Q1.f i ≠ rx := fun i h => by
              dsimp only [Q1, PathVec.consHead] at h
              split_ifs at h
              · exact hzR (h ▸ hrxR)
              · rcases mem_union.mp (h ▸ hPSW _) with hS | hW
                · exact (Finset.disjoint_left.mp hdisjSR) hS hrxR
                · exact (Finset.disjoint_left.mp hdisjW1R) hW hrxR
            let Q2 := Q1.snocTail rx hrx_not (by rw [hQ1l]; exact hrxj.symm)
            have hry_not : ∀ i, Q2.f i ≠ ry := fun i h => by
              dsimp only [Q2, Q1, PathVec.snocTail, PathVec.consHead] at h
              split_ifs at h
              · exact hzR (h ▸ hryR)
              · rcases mem_union.mp (h ▸ hPSW _) with hS | hW
                · exact (Finset.disjoint_left.mp hdisjSR) hS hryR
                · exact (Finset.disjoint_left.mp hdisjW1R) hW hryR
              · exact hrxry h
            let Q3 := Q2.snocTail ry hry_not (by simp [Q2, PathVec.snocTail]; exact hrxry_adj)
            exact isTraceable_of_pathVec_card G Q3 (by omega)
          · exfalso; push Not at hmatch
            have hfy_surj : ∀ y ∈ W1, ∃ i : Fin s, fy i = y := fun y hy => by
              have hsub : Finset.univ.image fy ⊆ W1 := fun x hx => by
                obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hfy_W1 i
              have heq : Finset.univ.image fy = W1 :=
                Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ hfy_inj, Finset.card_univ, Fintype.card_fin]; omega)
              have hmem : y ∈ Finset.univ.image fy := by rw [heq]; exact hy
              obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
              exact ⟨i, hi⟩
            have hWz_le2 : (G.neighborFinset z ∩ W1).card ≤ 2 := by
              let badIdx := Finset.univ.filter (fun j : Fin s => G.Adj z (fy j))
              have hbad_sub : badIdx.image fx ⊆ S.filter (fun x => ¬ G.Adj x rx) := fun x hx => by
                obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
                exact mem_filter.mpr ⟨hfx_S j, fun h => hmatch j (mem_filter.mp hj).2 h.symm⟩
              have h1 := card_le_card hbad_sub
              rw [card_image_of_injective _ hfx_inj] at h1
              have hrx_miss : (S.filter (fun x => ¬ G.Adj x rx)).card ≤ 2 := by
                have hd := hR_degS rx hrxR
                have h2 : S.filter (fun x => G.Adj x rx) = G.neighborFinset rx ∩ S := by
                  ext x; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
                have h3 := Finset.card_filter_add_card_filter_not (s := S) (p := fun x => G.Adj x rx)
                rw [h2] at h3; omega
              have hWz_sub : G.neighborFinset z ∩ W1 ⊆ badIdx.image fy := fun w hw => by
                obtain ⟨j, hfyj⟩ := hfy_surj w (mem_inter.mp hw).2
                exact mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, hfyj ▸ (G.mem_neighborFinset z w).mp (mem_inter.mp hw).1⟩, hfyj⟩
              have h2 := card_le_card hWz_sub; rw [card_image_of_injective _ hfy_inj] at h2; omega
            let T := (G.neighborFinset rx ∩ S) ∩ (G.neighborFinset ry ∩ S)
            have hTc_eq : T.card = ((G.neighborFinset rx ∩ S) ∩ (G.neighborFinset ry ∩ S)).card := rfl
            have hTc : s - 4 ≤ T.card := by
              have h1 := hR_degS rx hrxR; have h2 := hR_degS ry hryR
              have hu : (G.neighborFinset rx ∩ S) ∪ (G.neighborFinset ry ∩ S) ⊆ S := union_subset inter_subset_right inter_subset_right
              have h3 := card_le_card hu; have h4 := card_union_add_card_inter (G.neighborFinset rx ∩ S) (G.neighborFinset ry ∩ S); omega
            let Bz := G.neighborFinset z ∩ W1
            have hBz_miss : ∀ w ∈ Bz, (T.filter (fun x => ¬ G.Adj x w)).card ≤ 1 := fun w hw =>
              le_trans (card_le_card (Finset.filter_subset_filter _ (Subset.trans inter_subset_left inter_subset_right)))
                (hW1_miss w (mem_inter.mp hw).2)
            have hBzc : Bz.card = (G.neighborFinset z ∩ W1).card := rfl
            have hTc2 : T.card = ((G.neighborFinset rx ∩ S) ∩ (G.neighborFinset ry ∩ S)).card := rfl
            obtain ⟨x1, hx1T, hx1_zero⟩ := exists_single_avg G T Bz (r := 1) (m := 0) hBz_miss (by omega)
            have hx1S : x1 ∈ S := (mem_inter.mp (mem_inter.mp hx1T).1).2
            have hx1rx : G.Adj rx x1 := (G.mem_neighborFinset rx x1).mp (mem_inter.mp (mem_inter.mp hx1T).1).1
            have hx1ry : G.Adj ry x1 := (G.mem_neighborFinset ry x1).mp (mem_inter.mp (mem_inter.mp hx1T).2).1
            have hx1W1 : ∀ w ∈ W1, G.Adj x1 w := fun w hw => by
              by_cases hwz : G.Adj z w
              · have hwB : w ∈ Bz := mem_inter.mpr ⟨(G.mem_neighborFinset z w).mpr hwz, hw⟩
                by_contra hna
                have hpos : 0 < (Bz.filter (fun b => ¬ G.Adj x1 b)).card := card_pos.mpr ⟨w, mem_filter.mpr ⟨hwB, hna⟩⟩
                omega
              · exact (hW1_full w hw hwz x1 hx1S).symm
            have hWnZ : 0 < (W1 \ G.neighborFinset z).card := by
              have hsd : (W1 \ G.neighborFinset z).card = W1.card - (G.neighborFinset z ∩ W1).card := by
                have : W1 \ G.neighborFinset z = W1 \ (G.neighborFinset z ∩ W1) := by ext y; simp
                rw [this, Finset.card_sdiff_of_subset inter_subset_right]
              omega
            obtain ⟨b1, hb1_sd⟩ := card_pos.mp hWnZ
            have hb1W : b1 ∈ W1 := (mem_sdiff.mp hb1_sd).1
            have hb1_all : ∀ x ∈ S, G.Adj b1 x := hW1_full b1 hb1W (fun h => (mem_sdiff.mp hb1_sd).2 ((G.mem_neighborFinset z b1).mpr h))
            have hz_ne : (G.neighborFinset z).Nonempty := by
              obtain ⟨p⟩ := hConn z b1
              cases p with
              | nil => exact absurd hb1W hzW1
              | cons hzw _ => exact ⟨_, (G.mem_neighborFinset z _).mpr hzw⟩
            obtain ⟨vz, hvzN⟩ := hz_ne
            have hvz_adj : G.Adj z vz := (G.mem_neighborFinset z vz).mp hvzN
            let D : Finset V := insert vz (insert x1 ({b1} : Finset V))
            have hD_card : D.card ≤ 3 := by
              have h1 := card_insert_le (a := vz) (s := insert x1 ({b1} : Finset V))
              have h2 := card_insert_le (a := x1) (s := ({b1} : Finset V))
              rw [card_singleton] at h2; dsimp only [D]; omega
            have hD_conn : IsConnectedSet G D := by
              have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_singleton G b1) (mem_singleton_self b1) (hb1_all x1 hx1S).symm
              rcases hpart_all vz with hveq | hvS | hvW | hvR
              · exact absurd (hveq ▸ hvz_adj) G.irrefl
              · exact isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self b1)) (hb1_all vz hvS).symm
              · exact isConnectedSet_insert_of_adj G h1 (mem_insert_self x1 _) (hx1W1 vz hvW).symm
              · rw [hR_pair] at hvR
                rcases mem_insert.mp hvR with hveq | hv'
                · exact isConnectedSet_insert_of_adj G h1 (mem_insert_self x1 _) (hveq ▸ hx1rx)
                · exact isConnectedSet_insert_of_adj G h1 (mem_insert_self x1 _) ((mem_singleton.mp hv') ▸ hx1ry)
            have hD_dom : IsDomSet G D := by
              intro v
              rcases hpart_all v with hveq | hvS | hvW | hvR
              · exact ⟨vz, mem_insert_self vz _, by rw [hveq]; exact mem_insert_of_mem ((G.mem_neighborFinset z vz).mpr hvz_adj)⟩
              · exact ⟨b1, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b1)),
                  mem_insert_of_mem ((G.mem_neighborFinset v b1).mpr (hb1_all v hvS).symm)⟩
              · exact ⟨x1, mem_insert_of_mem (mem_insert_self x1 _),
                  mem_insert_of_mem ((G.mem_neighborFinset v x1).mpr (hx1W1 v hvW).symm)⟩
              · rw [hR_pair] at hvR
                rcases mem_insert.mp hvR with hveq | hv'
                · exact ⟨x1, mem_insert_of_mem (mem_insert_self x1 _), by rw [hveq]; exact mem_insert_of_mem ((G.mem_neighborFinset rx x1).mpr hx1rx)⟩
                · exact ⟨x1, mem_insert_of_mem (mem_insert_self x1 _), by rw [mem_singleton.mp hv']; exact mem_insert_of_mem ((G.mem_neighborFinset ry x1).mpr hx1ry)⟩
            have hls := ls_ge_of_cds G D hD_conn hD_dom
            have hle : (2 * s : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
              exact_mod_cast (show 2 * s ≤ Fintype.card V - D.card by omega)
            linarith
        · exfalso; push Not at hS2
          obtain ⟨x0, hx0S, hx0_le1⟩ := hS2
          have hWnZ_le1 : (W1 \ G.neighborFinset z).card ≤ 1 := by
            have hsub : W1 \ G.neighborFinset z ⊆ G.neighborFinset x0 ∩ W1 := fun w hw => by
              have hwW := (mem_sdiff.mp hw).1
              have hwnz : ¬ G.Adj z w := fun h => (mem_sdiff.mp hw).2 ((G.mem_neighborFinset z w).mpr h)
              exact mem_inter.mpr ⟨(G.mem_neighborFinset x0 w).mpr (hW1_full w hwW hwnz x0 hx0S).symm, hwW⟩
            have := card_le_card hsub; omega
          have hNz_eq : G.neighborFinset z ⊆ W1 := by
            have hsd : (W1 \ G.neighborFinset z).card = W1.card - (G.neighborFinset z ∩ W1).card := by
              have : W1 \ G.neighborFinset z = W1 \ (G.neighborFinset z ∩ W1) := by ext y; simp
              rw [this, Finset.card_sdiff_of_subset inter_subset_right]
            have h1 := card_le_card (inter_subset_left : G.neighborFinset z ∩ W1 ⊆ G.neighborFinset z)
            rw [G.card_neighborFinset_eq_degree] at h1
            have heq := Finset.eq_of_subset_of_card_le (inter_subset_left : G.neighborFinset z ∩ W1 ⊆ G.neighborFinset z)
              (by rw [G.card_neighborFinset_eq_degree]; omega)
            rw [← heq]; exact inter_subset_right
          have hNz_c : (G.neighborFinset z).card = s - 1 := by
            have hsd : (W1 \ G.neighborFinset z).card = W1.card - (G.neighborFinset z).card := Finset.card_sdiff_of_subset hNz_eq
            rw [G.card_neighborFinset_eq_degree] at hsd ⊢; omega
          have hNz_W1_eq : ∀ w ∈ G.neighborFinset z, ¬ G.Adj w x0 := by
            intro w hw hadj
            have hsub : insert w (W1 \ G.neighborFinset z) ⊆ G.neighborFinset x0 ∩ W1 := fun y hy => by
              rcases mem_insert.mp hy with hyeq | hy'
              · rw [hyeq]; exact mem_inter.mpr ⟨(G.mem_neighborFinset x0 w).mpr hadj.symm, hNz_eq hw⟩
              · have hyW := (mem_sdiff.mp hy').1
                have hynz : ¬ G.Adj z y := fun h => (mem_sdiff.mp hy').2 ((G.mem_neighborFinset z y).mpr h)
                exact mem_inter.mpr ⟨(G.mem_neighborFinset x0 y).mpr (hW1_full y hyW hynz x0 hx0S).symm, hyW⟩
            have hc := card_le_card hsub
            rw [card_insert_of_notMem (fun h => (mem_sdiff.mp h).2 hw), Finset.card_sdiff_of_subset hNz_eq] at hc; omega
          have hNz_full : ∀ w ∈ G.neighborFinset z, ∀ x ∈ S.erase x0, G.Adj w x := fun w hw => by
            have hsub : G.neighborFinset w ∩ S ⊆ S.erase x0 := fun x hx =>
              mem_erase.mpr ⟨fun h => hNz_W1_eq w hw (h ▸ (G.mem_neighborFinset w x).mp (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩
            have hd := hW1_degS w (hNz_eq hw)
            have heq := Finset.eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hx0S]; omega)
            intro x hx; rw [← heq] at hx; exact (G.mem_neighborFinset w x).mp (mem_inter.mp hx).1
          have hx0_S : s - 3 ≤ (G.neighborFinset x0 ∩ S.erase x0).card := by
            have hsub : G.neighborFinset x0 ⊆ (G.neighborFinset x0 ∩ W1) ∪ (R ∪ (G.neighborFinset x0 ∩ S.erase x0)) := fun y hy => by
              have hadj := (G.mem_neighborFinset x0 y).mp hy
              rcases hpart_all y with hyeq | hyS | hyW | hyR
              · exfalso; exact (Finset.disjoint_left.mp hdisjSW1) hx0S (hNz_eq ((G.mem_neighborFinset z x0).mpr (hyeq ▸ hadj).symm))
              · exact mem_union_right _ (mem_union_right _ (mem_inter.mpr ⟨hy, mem_erase.mpr ⟨hadj.ne.symm, hyS⟩⟩))
              · exact mem_union_left _ (mem_inter.mpr ⟨hy, hyW⟩)
              · exact mem_union_right _ (mem_union_left _ hyR)
            have h1 := card_le_card hsub
            have h2 := card_union_le (G.neighborFinset x0 ∩ W1) (R ∪ (G.neighborFinset x0 ∩ S.erase x0))
            have h3 := card_union_le R (G.neighborFinset x0 ∩ S.erase x0)
            have hdeg := hrest x0 (fun h => hzS (h ▸ hx0S)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
          let A0 := G.neighborFinset x0 ∩ S.erase x0
          let A1 := G.neighborFinset rx ∩ S.erase x0
          let A2 := G.neighborFinset ry ∩ S.erase x0
          have hA1c : s - 3 ≤ A1.card := by
            have h1 := hR_degS rx hrxR
            have hsub : G.neighborFinset rx ∩ S ⊆ insert x0 A1 := fun y hy => by
              by_cases hyx : y = x0; rw [hyx]; exact mem_insert_self x0 _
              exact mem_insert_of_mem (mem_inter.mpr ⟨(mem_inter.mp hy).1, mem_erase.mpr ⟨hyx, (mem_inter.mp hy).2⟩⟩)
            have h2 := card_le_card hsub; have h3 := card_insert_le (a := x0) (s := A1); omega
          have hA2c : s - 3 ≤ A2.card := by
            have h1 := hR_degS ry hryR
            have hsub : G.neighborFinset ry ∩ S ⊆ insert x0 A2 := fun y hy => by
              by_cases hyx : y = x0; rw [hyx]; exact mem_insert_self x0 _
              exact mem_insert_of_mem (mem_inter.mpr ⟨(mem_inter.mp hy).1, mem_erase.mpr ⟨hyx, (mem_inter.mp hy).2⟩⟩)
            have h2 := card_le_card hsub; have h3 := card_insert_le (a := x0) (s := A2); omega
          have hinter : 0 < (A0 ∩ (A1 ∩ A2)).card := by
            have h12 : s - 5 ≤ (A1 ∩ A2).card := by
              have hu : A1 ∪ A2 ⊆ S.erase x0 := union_subset inter_subset_right inter_subset_right
              have hc := card_le_card hu; rw [card_erase_of_mem hx0S] at hc
              have hcu := card_union_add_card_inter A1 A2; omega
            have hA0c2 : A0.card = (G.neighborFinset x0 ∩ S.erase x0).card := rfl
            have hu2 : A0 ∪ (A1 ∩ A2) ⊆ S.erase x0 := union_subset inter_subset_right (Subset.trans inter_subset_left inter_subset_right)
            have hc2 := card_le_card hu2; rw [card_erase_of_mem hx0S] at hc2
            have hcu2 := card_union_add_card_inter A0 (A1 ∩ A2); omega
          obtain ⟨x1, hx1⟩ := card_pos.mp hinter
          have hx1S' : x1 ∈ S.erase x0 := (mem_inter.mp (mem_inter.mp hx1).1).2
          have hx1S : x1 ∈ S := (mem_erase.mp hx1S').2
          have hx1x0 : G.Adj x0 x1 := (G.mem_neighborFinset x0 x1).mp (mem_inter.mp (mem_inter.mp hx1).1).1
          have hx1rx : G.Adj rx x1 := (G.mem_neighborFinset rx x1).mp (mem_inter.mp (mem_inter.mp (mem_inter.mp hx1).2).1).1
          have hx1ry : G.Adj ry x1 := (G.mem_neighborFinset ry x1).mp (mem_inter.mp (mem_inter.mp (mem_inter.mp hx1).2).2).1
          obtain ⟨w0, hw0Nz⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset z).card)
          let D : Finset V := insert x1 ({w0} : Finset V)
          have hD_card : D.card ≤ 3 := by
            have h1 := card_insert_le (a := x1) (s := ({w0} : Finset V)); rw [card_singleton] at h1; dsimp only [D]; omega
          have hD_conn : IsConnectedSet G D :=
            isConnectedSet_insert_of_adj G (isConnectedSet_singleton G w0) (mem_singleton_self w0) (hNz_full w0 hw0Nz x1 hx1S').symm
          have hD_dom : IsDomSet G D := by
            intro v
            rcases hpart_all v with hveq | hvS | hvW | hvR
            · exact ⟨w0, mem_insert_of_mem (mem_singleton_self w0), by rw [hveq]; exact mem_insert_of_mem hw0Nz⟩
            · by_cases hvx0 : v = x0
              · exact ⟨x1, mem_insert_self x1 _, by rw [hvx0]; exact mem_insert_of_mem ((G.mem_neighborFinset x0 x1).mpr hx1x0)⟩
              · exact ⟨w0, mem_insert_of_mem (mem_singleton_self w0),
                  mem_insert_of_mem ((G.mem_neighborFinset v w0).mpr (hNz_full w0 hw0Nz v (mem_erase.mpr ⟨hvx0, hvS⟩)).symm)⟩
            · by_cases hvNz : v ∈ G.neighborFinset z
              · exact ⟨x1, mem_insert_self x1 _, mem_insert_of_mem ((G.mem_neighborFinset v x1).mpr (hNz_full v hvNz x1 hx1S'))⟩
              · exact ⟨x1, mem_insert_self x1 _, mem_insert_of_mem ((G.mem_neighborFinset v x1).mpr
                  (hW1_full v hvW (fun h => hvNz ((G.mem_neighborFinset z v).mpr h)) x1 hx1S))⟩
            · rw [hR_pair] at hvR
              rcases mem_insert.mp hvR with hveq | hv'
              · exact ⟨x1, mem_insert_self x1 _, by rw [hveq]; exact mem_insert_of_mem ((G.mem_neighborFinset rx x1).mpr hx1rx)⟩
              · exact ⟨x1, mem_insert_self x1 _, by rw [mem_singleton.mp hv']; exact mem_insert_of_mem ((G.mem_neighborFinset ry x1).mpr hx1ry)⟩
          have hls := ls_ge_of_cds G D hD_conn hD_dom
          have hle : (2 * s : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
            exact_mod_cast (show 2 * s ≤ Fintype.card V - D.card by omega)
          linarith
      · exfalso
        have hR_nbr : ∀ r ∈ R, G.neighborFinset r ⊆ insert z S := fun r hr x hx => by
          have hadj := (G.mem_neighborFinset r x).mp hx
          have hri : r ∈ fib i0 := hR_fib ▸ hr
          obtain ⟨⟨hrz, hrS⟩, hfr⟩ := (mem_filter.mp hri).2
          by_cases hxz : x = z
          · rw [hxz]; exact mem_insert_self z S
          · by_cases hxS : x ∈ S
            · exact mem_insert_of_mem hxS
            · exfalso
              have hxR : x ∈ R := by
                rw [hR_fib]; exact mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨r, hrz, hrS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfr⟩
              rw [hR_pair] at hr hxR
              rcases mem_insert.mp hr with hreq | hr' <;> rcases mem_insert.mp hxR with hxeq | hx'
              · exact G.irrefl (hreq ▸ hxeq ▸ hadj)
              · exact hrxry_adj (hreq ▸ (mem_singleton.mp hx') ▸ hadj)
              · exact hrxry_adj ((mem_singleton.mp hr') ▸ hxeq ▸ hadj).symm
              · exact G.irrefl ((mem_singleton.mp hr') ▸ (mem_singleton.mp hx') ▸ hadj)
        have hR_full : ∀ r ∈ R, ¬ G.Adj z r → ∀ x ∈ S, G.Adj r x := fun r hr hnz => by
          have hsub : G.neighborFinset r ⊆ S := fun x hx => by
            rcases mem_insert.mp (hR_nbr r hr hx) with hxz | hxS
            · exact absurd (hxz ▸ (G.mem_neighborFinset r x).mp hx).symm hnz
            · exact hxS
          have hdeg := hrest r (fun h => hzR (h ▸ hr)); rw [← G.card_neighborFinset_eq_degree] at hdeg
          have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
          intro x hx; rw [← heq] at hx; exact (G.mem_neighborFinset r x).mp hx
        have hR_miss : ∀ r ∈ R, (S.filter (fun x => ¬ G.Adj x r)).card ≤ 1 := fun r hr => by
          have hsub : G.neighborFinset r ⊆ insert z (G.neighborFinset r ∩ S) := fun x hx => by
            rcases mem_insert.mp (hR_nbr r hr hx) with hxz | hxS
            · rw [hxz]; exact mem_insert_self z _
            · exact mem_insert_of_mem (mem_inter.mpr ⟨hx, hxS⟩)
          have h1 := card_le_card hsub; have h2 := card_insert_le (a := z) (s := G.neighborFinset r ∩ S)
          have hdeg := hrest r (fun h => hzR (h ▸ hr)); rw [← G.card_neighborFinset_eq_degree] at hdeg
          have h3 : S.filter (fun x => G.Adj x r) = G.neighborFinset r ∩ S := by
            ext x; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
          have h4 := Finset.card_filter_add_card_filter_not (s := S) (p := fun x => G.Adj x r)
          rw [h3] at h4; omega
        exact delZ_smallDelta_a1_noedge_absurd G hConn z hs hn hdz hLs S (W1 ∪ R) hzS
          (fun h => by rcases mem_union.mp h with h1 | h2; exact hzW1 h1; exact hzR h2)
          (Finset.disjoint_union_right.mpr ⟨hdisjSW1, hdisjSR⟩) hScard
          (by rw [card_union_of_disjoint hdisjW1R]; omega)
          (fun v => by rcases hpart_all v with h1 | h2 | h3 | h4; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr (mem_union_left R h3)); exact Or.inr (Or.inr (mem_union_right W1 h4)))
          (fun w hw => by rcases mem_union.mp hw with h1 | h2; exact hW1_full w h1; exact hR_full w h2)
          (fun w hw => by rcases mem_union.mp hw with h1 | h2; exact hW1_miss w h1; exact hR_miss w h2)
  · exfalso
    have hW1_ge : s - 1 ≤ W1.card := by omega
    have hR_miss4 : ∀ v ∈ R, (S.filter (fun x => ¬ G.Adj x v)).card ≤ 3 := fun v hv => by
      have h1 := hR_degS v hv
      have h2 : S.filter (fun x => G.Adj x v) = G.neighborFinset v ∩ S := by
        ext x; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
      have h3 := Finset.card_filter_add_card_filter_not (s := S) (p := fun x => G.Adj x v)
      rw [h2] at h3; omega
    by_cases hWnZ : ∃ b1 ∈ W1, ¬ G.Adj z b1
    · obtain ⟨b1, hb1W, hb1nz⟩ := hWnZ
      have hb1_all : ∀ x ∈ S, G.Adj b1 x := hW1_full b1 hb1W hb1nz
      obtain ⟨x1, hx1S, x2, hx2S, hx12, hM0⟩ := exists_ordered_pair_avg G S S R (Subset.refl S) (r := 3) (m := 0) hR_miss4 (by
        have h1 : R.card * 6 ≤ 4 * 6 := Nat.mul_le_mul_right 6 hR_le
        have h2 : 8 * 7 ≤ S.card * (S.card - 1) := Nat.mul_le_mul (by omega) (by omega)
        omega)
      have hR_dom : ∀ v ∈ R, G.Adj x1 v ∨ G.Adj x2 v := fun v hv => by
        by_contra h; push Not at h
        have hpos : 0 < (R.filter (fun v => ¬ G.Adj x1 v ∧ ¬ G.Adj x2 v)).card :=
          card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, h⟩⟩
        omega
      have hW1_dom : ∀ w ∈ W1, G.Adj x1 w ∨ G.Adj x2 w := fun w hw => by
        by_contra h; push Not at h
        have hsub : ({x1, x2} : Finset V) ⊆ S.filter (fun x => ¬ G.Adj x w) := fun y hy => by
          rcases mem_insert.mp hy with hyeq | hy'
          · rw [hyeq]; exact mem_filter.mpr ⟨hx1S, h.1⟩
          · rw [mem_singleton.mp hy']; exact mem_filter.mpr ⟨hx2S, h.2⟩
        have hc := card_le_card hsub; rw [card_pair hx12] at hc; have hm := hW1_miss w hw; omega
      have hz_ne : (G.neighborFinset z).Nonempty := by
        obtain ⟨p⟩ := hConn z b1
        cases p with
        | nil => exact absurd hb1W hzW1
        | cons hzw _ => exact ⟨_, (G.mem_neighborFinset z _).mpr hzw⟩
      obtain ⟨vz, hvzN⟩ := hz_ne
      have hvz_adj : G.Adj z vz := (G.mem_neighborFinset z vz).mp hvzN
      let D : Finset V := insert vz (insert x2 (insert x1 ({b1} : Finset V)))
      have hD_card : D.card ≤ 4 := by
        have h1 := card_insert_le (a := vz) (s := insert x2 (insert x1 ({b1} : Finset V)))
        have h2 := card_insert_le (a := x2) (s := insert x1 ({b1} : Finset V))
        have h3 := card_insert_le (a := x1) (s := ({b1} : Finset V))
        rw [card_singleton] at h3; dsimp only [D]; omega
      have hD_conn : IsConnectedSet G D := by
        have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_singleton G b1) (mem_singleton_self b1) (hb1_all x1 hx1S).symm
        have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self b1)) (hb1_all x2 hx2S).symm
        rcases hpart_all vz with hveq | hvS | hvW | hvR
        · exact absurd (hveq ▸ hvz_adj) G.irrefl
        · exact isConnectedSet_insert_of_adj G h2 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b1))) (hb1_all vz hvS).symm
        · rcases hW1_dom vz hvW with ha1 | ha2
          · exact isConnectedSet_insert_of_adj G h2 (mem_insert_of_mem (mem_insert_self x1 _)) ha1.symm
          · exact isConnectedSet_insert_of_adj G h2 (mem_insert_self x2 _) ha2.symm
        · rcases hR_dom vz hvR with ha1 | ha2
          · exact isConnectedSet_insert_of_adj G h2 (mem_insert_of_mem (mem_insert_self x1 _)) ha1.symm
          · exact isConnectedSet_insert_of_adj G h2 (mem_insert_self x2 _) ha2.symm
      have hD_dom : IsDomSet G D := by
        intro v
        rcases hpart_all v with hveq | hvS | hvW | hvR
        · exact ⟨vz, mem_insert_self vz _, by rw [hveq]; exact mem_insert_of_mem ((G.mem_neighborFinset z vz).mpr hvz_adj)⟩
        · exact ⟨b1, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b1))),
            mem_insert_of_mem ((G.mem_neighborFinset v b1).mpr (hb1_all v hvS).symm)⟩
        · rcases hW1_dom v hvW with ha1 | ha2
          · exact ⟨x1, mem_insert_of_mem (mem_insert_of_mem (mem_insert_self x1 _)), mem_insert_of_mem ((G.mem_neighborFinset v x1).mpr ha1.symm)⟩
          · exact ⟨x2, mem_insert_of_mem (mem_insert_self x2 _), mem_insert_of_mem ((G.mem_neighborFinset v x2).mpr ha2.symm)⟩
        · rcases hR_dom v hvR with ha1 | ha2
          · exact ⟨x1, mem_insert_of_mem (mem_insert_of_mem (mem_insert_self x1 _)), mem_insert_of_mem ((G.mem_neighborFinset v x1).mpr ha1.symm)⟩
          · exact ⟨x2, mem_insert_of_mem (mem_insert_self x2 _), mem_insert_of_mem ((G.mem_neighborFinset v x2).mpr ha2.symm)⟩
      have hls := ls_ge_of_cds G D hD_conn hD_dom
      have hle : (2 * s : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
        exact_mod_cast (show 2 * s ≤ Fintype.card V - D.card by omega)
      linarith
    · push Not at hWnZ
      obtain ⟨b1, hb1W⟩ := card_pos.mp (by omega : 0 < W1.card)
      let Nb1 := G.neighborFinset b1 ∩ S
      have hNb1c : s - 1 ≤ Nb1.card := hW1_degS b1 hb1W
      have hR_miss_Nb1 : ∀ v ∈ R, (Nb1.filter (fun x => ¬ G.Adj x v)).card ≤ 3 := fun v hv =>
        le_trans (card_le_card (Finset.filter_subset_filter _ inter_subset_right)) (hR_miss4 v hv)
      obtain ⟨x1, hx1N, x2, hx2N, hx12, hM0⟩ := exists_ordered_pair_avg G Nb1 Nb1 R (Subset.refl Nb1) (r := 3) (m := 0) hR_miss_Nb1 (by
        have h1 : R.card * 6 ≤ 4 * 6 := Nat.mul_le_mul_right 6 hR_le
        have h2 : 7 * 6 ≤ Nb1.card * (Nb1.card - 1) := Nat.mul_le_mul (by omega) (by omega)
        omega)
      have hx1S : x1 ∈ S := (mem_inter.mp hx1N).2
      have hx2S : x2 ∈ S := (mem_inter.mp hx2N).2
      have hx1b1 : G.Adj b1 x1 := (G.mem_neighborFinset b1 x1).mp (mem_inter.mp hx1N).1
      have hx2b1 : G.Adj b1 x2 := (G.mem_neighborFinset b1 x2).mp (mem_inter.mp hx2N).1
      have hR_dom : ∀ v ∈ R, G.Adj x1 v ∨ G.Adj x2 v := fun v hv => by
        by_contra h; push Not at h
        have hpos : 0 < (R.filter (fun v => ¬ G.Adj x1 v ∧ ¬ G.Adj x2 v)).card :=
          card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, h⟩⟩
        omega
      have hW1_dom : ∀ w ∈ W1, G.Adj x1 w ∨ G.Adj x2 w := fun w hw => by
        by_contra h; push Not at h
        have hsub : ({x1, x2} : Finset V) ⊆ S.filter (fun x => ¬ G.Adj x w) := fun y hy => by
          rcases mem_insert.mp hy with hyeq | hy'
          · rw [hyeq]; exact mem_filter.mpr ⟨hx1S, h.1⟩
          · rw [mem_singleton.mp hy']; exact mem_filter.mpr ⟨hx2S, h.2⟩
        have hc := card_le_card hsub; rw [card_pair hx12] at hc; have hm := hW1_miss w hw; omega
      by_cases hSN : S ⊆ Nb1
      · let D : Finset V := insert x2 (insert x1 ({b1} : Finset V))
        have hD_card : D.card ≤ 4 := by
          have h1 := card_insert_le (a := x2) (s := insert x1 ({b1} : Finset V))
          have h2 := card_insert_le (a := x1) (s := ({b1} : Finset V))
          rw [card_singleton] at h2; dsimp only [D]; omega
        have hD_conn : IsConnectedSet G D := by
          have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_singleton G b1) (mem_singleton_self b1) hx1b1.symm
          exact isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self b1)) hx2b1.symm
        have hD_dom : IsDomSet G D := by
          intro v
          rcases hpart_all v with hveq | hvS | hvW | hvR
          · exact ⟨b1, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b1)),
              by rw [hveq]; exact mem_insert_of_mem ((G.mem_neighborFinset z b1).mpr (hWnZ b1 hb1W))⟩
          · exact ⟨b1, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b1)),
              mem_insert_of_mem ((G.mem_neighborFinset v b1).mpr ((G.mem_neighborFinset b1 v).mp (mem_inter.mp (hSN hvS)).1).symm)⟩
          · rcases hW1_dom v hvW with ha1 | ha2
            · exact ⟨x1, mem_insert_of_mem (mem_insert_self x1 _), mem_insert_of_mem ((G.mem_neighborFinset v x1).mpr ha1.symm)⟩
            · exact ⟨x2, mem_insert_self x2 _, mem_insert_of_mem ((G.mem_neighborFinset v x2).mpr ha2.symm)⟩
          · rcases hR_dom v hvR with ha1 | ha2
            · exact ⟨x1, mem_insert_of_mem (mem_insert_self x1 _), mem_insert_of_mem ((G.mem_neighborFinset v x1).mpr ha1.symm)⟩
            · exact ⟨x2, mem_insert_self x2 _, mem_insert_of_mem ((G.mem_neighborFinset v x2).mpr ha2.symm)⟩
        have hls := ls_ge_of_cds G D hD_conn hD_dom
        have hle : (2 * s : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
          exact_mod_cast (show 2 * s ≤ Fintype.card V - D.card by omega)
        linarith
      · obtain ⟨s0, hs0S, hs0nN⟩ := Finset.not_subset.mp hSN
        have hs0_uniq : ∀ x ∈ S, x ≠ s0 → x ∈ Nb1 := fun x hx hne => by
          by_contra hxn
          have hsub : ({x, s0} : Finset V) ⊆ S \ Nb1 := fun y hy => by
            rcases mem_insert.mp hy with hyeq | hy'
            · rw [hyeq]; exact mem_sdiff.mpr ⟨hx, hxn⟩
            · rw [mem_singleton.mp hy']; exact mem_sdiff.mpr ⟨hs0S, hs0nN⟩
          have h1 := card_le_card hsub
          rw [card_pair hne] at h1
          have hsub2 : Nb1 ⊆ S := fun y hy => (mem_inter.mp hy).2
          have h2 : (S \ Nb1).card ≤ 1 := by
            rw [Finset.card_sdiff_of_subset hsub2, hScard]; omega
          omega
        have hy_ex : ∃ y, y ≠ z ∧ G.Adj s0 y := by
          have hsub : G.neighborFinset s0 ⊆ insert z ((G.neighborFinset s0).erase z) := fun y hy => by
            by_cases hyz : y = z; rw [hyz]; exact mem_insert_self z _
            exact mem_insert_of_mem (mem_erase.mpr ⟨hyz, hy⟩)
          have h1 := card_le_card hsub; have h2 := card_insert_le (a := z) (s := (G.neighborFinset s0).erase z)
          have hdeg := hrest s0 (fun h => hzS (h ▸ hs0S)); rw [← G.card_neighborFinset_eq_degree] at hdeg
          obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < ((G.neighborFinset s0).erase z).card)
          exact ⟨y, (mem_erase.mp hy).1, (G.mem_neighborFinset s0 y).mp (mem_erase.mp hy).2⟩
        obtain ⟨y, hyz, hs0y⟩ := hy_ex
        let D : Finset V := insert y (insert x2 (insert x1 ({b1} : Finset V)))
        have hD_card : D.card ≤ 4 := by
          have h1 := card_insert_le (a := y) (s := insert x2 (insert x1 ({b1} : Finset V)))
          have h2 := card_insert_le (a := x2) (s := insert x1 ({b1} : Finset V))
          have h3 := card_insert_le (a := x1) (s := ({b1} : Finset V))
          rw [card_singleton] at h3; dsimp only [D]; omega
        have hD_conn : IsConnectedSet G D := by
          have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_singleton G b1) (mem_singleton_self b1) hx1b1.symm
          have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self b1)) hx2b1.symm
          rcases hpart_all y with hyeq | hyS | hyW | hyR
          · exact absurd hyeq hyz
          · have hyN : y ∈ Nb1 := hs0_uniq y hyS hs0y.ne.symm
            exact isConnectedSet_insert_of_adj G h2 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b1)))
              ((G.mem_neighborFinset b1 y).mp (mem_inter.mp hyN).1).symm
          · rcases hW1_dom y hyW with ha1 | ha2
            · exact isConnectedSet_insert_of_adj G h2 (mem_insert_of_mem (mem_insert_self x1 _)) ha1.symm
            · exact isConnectedSet_insert_of_adj G h2 (mem_insert_self x2 _) ha2.symm
          · rcases hR_dom y hyR with ha1 | ha2
            · exact isConnectedSet_insert_of_adj G h2 (mem_insert_of_mem (mem_insert_self x1 _)) ha1.symm
            · exact isConnectedSet_insert_of_adj G h2 (mem_insert_self x2 _) ha2.symm
        have hD_dom : IsDomSet G D := by
          intro v
          rcases hpart_all v with hveq | hvS | hvW | hvR
          · exact ⟨b1, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b1))),
              by rw [hveq]; exact mem_insert_of_mem ((G.mem_neighborFinset z b1).mpr (hWnZ b1 hb1W))⟩
          · by_cases hvs0 : v = s0
            · exact ⟨y, mem_insert_self y _, by rw [hvs0]; exact mem_insert_of_mem ((G.mem_neighborFinset s0 y).mpr hs0y)⟩
            · exact ⟨b1, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b1))),
                mem_insert_of_mem ((G.mem_neighborFinset v b1).mpr ((G.mem_neighborFinset b1 v).mp (mem_inter.mp (hs0_uniq v hvS hvs0)).1).symm)⟩
          · rcases hW1_dom v hvW with ha1 | ha2
            · exact ⟨x1, mem_insert_of_mem (mem_insert_of_mem (mem_insert_self x1 _)), mem_insert_of_mem ((G.mem_neighborFinset v x1).mpr ha1.symm)⟩
            · exact ⟨x2, mem_insert_of_mem (mem_insert_self x2 _), mem_insert_of_mem ((G.mem_neighborFinset v x2).mpr ha2.symm)⟩
          · rcases hR_dom v hvR with ha1 | ha2
            · exact ⟨x1, mem_insert_of_mem (mem_insert_of_mem (mem_insert_self x1 _)), mem_insert_of_mem ((G.mem_neighborFinset v x1).mpr ha1.symm)⟩
            · exact ⟨x2, mem_insert_of_mem (mem_insert_self x2 _), mem_insert_of_mem ((G.mem_neighborFinset v x2).mpr ha2.symm)⟩
        have hls := ls_ge_of_cds G D hD_conn hD_dom
        have hle : (2 * s : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
          exact_mod_cast (show 2 * s ≤ Fintype.card V - D.card by omega)
        linarith

end WOWII190
