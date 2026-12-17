import WOWII190.DelZ_OneTough_Part1

/-!
# `DelZ_OneTough_I2u4.lean` — `a = 0` (`|S| = s - 1`) powersetCard closure for `s = 13, 5 ≤ Δ ≤ 9` (0 sorry)
Uses `S.powersetCard u` pigeonhole directly (`u = 4` at `Δ = 9`: `18 * C(9,4) = 2268 < 5 * C(12,4) = 2475`,
and `u = 3` at `5 ≤ Δ ≤ 8`) to build a connected dominating set `D = insert w₁ (U ∪ M.image pick)` of size `≤ Δ`.
-/

namespace WOWII190
open SimpleGraph Finset Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma delZ_k_a0_close_u_powerset (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) {s Δ u : ℕ} (hu1 : 1 ≤ u) (hu_lt : u < Δ) (hΔ_sub4 : Δ ≤ s - 4)
    (hI2u : 2 * Δ * Nat.choose Δ u < (Δ - u) * Nat.choose (s - 1) u)
    (hn : Fintype.card V = 2 * s + Δ)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S) (hScard : S.card = s - 1)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin s) (hf : Function.Surjective f)
    (hno : ∀ a b : {w : V // w ≠ z ∧ w ∉ S}, G.Adj a.1 b.1 → f a = f b) :
    (2 * s : ℝ) ≤ Ls G := by
  let fib : Fin s → Finset V := fun i =>
    Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = i)
  have hfib_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin s)) fib := fun i _ j _ hij =>
    Finset.disjoint_left.mpr fun w hw1 hw2 => by
      simp only [fib, mem_filter, mem_univ, true_and] at hw1 hw2
      exact hij (hw1.choose_spec.symm.trans hw2.choose_spec)
  have hfib_ne : ∀ i : Fin s, 1 ≤ (fib i).card := fun i => by
    obtain ⟨x, hx⟩ := hf i; exact card_pos.mpr ⟨x.1, mem_filter.mpr ⟨mem_univ x.1, x.2, hx⟩⟩
  have hunion_eq : (Finset.univ.biUnion fib) ∪ insert z S = Finset.univ := by
    ext w; simp only [mem_union, mem_biUnion, mem_univ, true_and, mem_insert, iff_true]
    by_cases hwz : w = z
    · exact Or.inr (Or.inl hwz)
    · by_cases hwS : w ∈ S
      · exact Or.inr (Or.inr hwS)
      · exact Or.inl ⟨f ⟨w, hwz, hwS⟩, mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩, rfl⟩⟩
  have hdisj_zS : Disjoint (Finset.univ.biUnion fib) (insert z S) := Finset.disjoint_left.mpr fun w hw1 hw2 => by
    simp only [mem_biUnion, mem_univ, true_and, fib, mem_filter] at hw1
    obtain ⟨_, ⟨hwz, hwS⟩, _⟩ := hw1
    rcases mem_insert.mp hw2 with rfl | hwS'; exact hwz rfl; exact hwS hwS'
  have hsum_fib : ∑ i : Fin s, (fib i).card = s + Δ := by
    have h := congrArg Finset.card hunion_eq
    rw [card_union_of_disjoint hdisj_zS, card_biUnion hfib_disj, card_insert_of_notMem hzS, card_univ] at h
    omega
  let I1 : Finset (Fin s) := Finset.univ.filter (fun i => (fib i).card = 1)
  let I2 : Finset (Fin s) := Finset.univ.filter (fun i => 2 ≤ (fib i).card)
  have hI_disj : Disjoint I1 I2 := Finset.disjoint_left.mpr fun i h1 h2 => by
    simp only [I1, I2, mem_filter] at h1 h2; omega
  have hI_un : I1 ∪ I2 = Finset.univ := by
    ext i; simp only [mem_union, I1, I2, mem_filter, mem_univ, true_and, iff_true]; have := hfib_ne i; omega
  have hI_part : I1.card + I2.card = s := by
    have := congrArg Finset.card hI_un
    rw [card_union_of_disjoint hI_disj, card_univ, Fintype.card_fin] at this; exact this
  let W1 : Finset V := I1.biUnion fib
  let R : Finset V := I2.biUnion fib
  have hW1_card : W1.card = I1.card := by
    calc W1.card = ∑ i ∈ I1, (fib i).card := card_biUnion (hfib_disj.subset (subset_univ _))
      _ = ∑ _i ∈ I1, 1 := sum_congr rfl fun i hi => (mem_filter.mp hi).2
      _ = I1.card := by simp
  have hR_ge : 2 * I2.card ≤ R.card := by
    rw [card_biUnion (hfib_disj.subset (subset_univ _))]
    calc 2 * I2.card = ∑ _i ∈ I2, 2 := by simp [mul_comm]
      _ ≤ ∑ i ∈ I2, (fib i).card := sum_le_sum fun i hi => (mem_filter.mp hi).2
  have hW1_R_sum : W1.card + R.card = s + Δ := by
    rw [card_biUnion (hfib_disj.subset (subset_univ _)), card_biUnion (hfib_disj.subset (subset_univ _)),
        ← sum_union hI_disj, hI_un]; exact hsum_fib
  have hR_le : R.card ≤ 2 * Δ := by omega
  obtain ⟨w₁, hw₁⟩ := card_pos.mp (by omega : 0 < W1.card)
  have hfib_le : ∀ i : Fin s, (fib i).card ≤ Δ + 1 := fun i => by
    have hother : s - 1 ≤ ∑ j ∈ Finset.univ.erase i, (fib j).card := by
      calc s - 1 = ∑ _j ∈ Finset.univ.erase i, 1 := by
            rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        _ ≤ _ := sum_le_sum fun j _ => hfib_ne j
    have hsplit := add_sum_erase Finset.univ (fun j => (fib j).card) (mem_univ i); omega
  have hw1_full : ∀ w ∈ W1, ∀ x ∈ insert z S, G.Adj w x := fun w hw => by
    simp only [W1, mem_biUnion, I1, mem_filter, mem_univ, true_and] at hw
    obtain ⟨i, hi1, hwi⟩ := hw; obtain ⟨⟨hwz, hwS⟩, hfw⟩ := (mem_filter.mp hwi).2
    have hsub : G.neighborFinset w ⊆ insert z S := fun x hx => by
      have hadj := (G.mem_neighborFinset w x).mp hx
      by_cases hxz : x = z
      · exact hxz ▸ mem_insert_self z S
      · by_cases hxS : x ∈ S
        · exact mem_insert_of_mem hxS
        · exfalso
          have hxi : x ∈ fib i := mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨w, hwz, hwS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfw⟩
          have h2 : 2 ≤ (fib i).card := by
            have := card_le_card (insert_subset hwi (singleton_subset_iff.mpr hxi)); rw [card_pair hadj.ne] at this; exact this
          omega
    have heq : G.neighborFinset w = insert z S := eq_of_subset_of_card_le hsub (by
      have h2 := hrest w hwz; rw [← G.card_neighborFinset_eq_degree] at h2; rw [card_insert_of_notMem hzS, hScard]; omega)
    intro x hx; rw [← heq] at hx; exact (G.mem_neighborFinset w x).mp hx
  have hR_degS : ∀ v ∈ R, s - Δ - 1 ≤ (G.neighborFinset v ∩ S).card := fun v hv => by
    simp only [R, mem_biUnion, I2, mem_filter, mem_univ, true_and] at hv
    obtain ⟨i, _, hvi⟩ := hv; obtain ⟨⟨hvz, hvS⟩, hfv⟩ := (mem_filter.mp hvi).2
    have hsub : G.neighborFinset v ⊆ ((fib i).erase v) ∪ insert z (G.neighborFinset v ∩ S) := fun x hx => by
      have hadj := (G.mem_neighborFinset v x).mp hx
      by_cases hxz : x = z
      · exact mem_union_right _ (hxz.symm ▸ mem_insert_self z _)
      · by_cases hxS : x ∈ S
        · exact mem_union_right _ (mem_insert_of_mem (mem_inter.mpr ⟨hx, hxS⟩))
        · exact mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨v, hvz, hvS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfv⟩⟩)
    have hdeg := hrest v hvz; rw [← G.card_neighborFinset_eq_degree] at hdeg
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h2 := card_insert_le z (G.neighborFinset v ∩ S)
    rw [card_erase_of_mem hvi] at h1; have h3 := hfib_le i; omega
  have hmiss : ∀ v ∈ R, (S \ G.neighborFinset v).card ≤ Δ := fun v hv => by
    have h1 := hR_degS v hv
    have h2 : (S \ G.neighborFinset v).card = S.card - (G.neighborFinset v ∩ S).card := by rw [card_sdiff]
    omega
  let Pu := S.powersetCard u
  let MR (U : Finset V) := R.filter (fun b => ∀ x ∈ U, ¬ G.Adj x b)
  have hsum_eq : ∑ U ∈ Pu, (MR U).card = ∑ v ∈ R, ((S \ G.neighborFinset v).powersetCard u).card := by
    have h1 : ∀ U ∈ Pu, (MR U).card = ∑ v ∈ R, if U ⊆ S \ G.neighborFinset v then 1 else 0 := fun U hU => by
      have hUsub := (mem_powersetCard.mp hU).1; rw [card_filter]; refine sum_congr rfl fun v _ => ?_
      have hiff : (∀ x ∈ U, ¬ G.Adj x v) ↔ U ⊆ S \ G.neighborFinset v :=
        ⟨fun h x hx => mem_sdiff.mpr ⟨hUsub hx, fun hxv => h x hx ((G.mem_neighborFinset v x).mp hxv).symm⟩,
         fun h x hx hxv => (mem_sdiff.mp (h hx)).2 ((G.mem_neighborFinset v x).mpr hxv.symm)⟩
      simp [hiff]
    rw [sum_congr rfl h1, sum_comm]; refine sum_congr rfl fun v _ => ?_
    have h2 : (S \ G.neighborFinset v).powersetCard u = Pu.filter (fun U => U ⊆ S \ G.neighborFinset v) := by
      ext U; simp only [Pu, mem_powersetCard, mem_filter]
      exact ⟨fun ⟨hs, hc⟩ => ⟨⟨hs.trans sdiff_subset, hc⟩, hs⟩, fun ⟨⟨_, hc⟩, hs⟩ => ⟨hs, hc⟩⟩
    rw [h2, card_filter]
  have hexU : ∃ U ∈ Pu, (MR U).card < Δ - u := by
    by_contra hall; push Not at hall
    have hge : (Δ - u) * Pu.card ≤ ∑ U ∈ Pu, (MR U).card := by
      calc (Δ - u) * Pu.card = ∑ _U ∈ Pu, (Δ - u) := by simp [mul_comm]
        _ ≤ ∑ U ∈ Pu, (MR U).card := sum_le_sum hall
    have hle1 : ∑ v ∈ R, ((S \ G.neighborFinset v).powersetCard u).card ≤ R.card * Nat.choose Δ u := by
      calc ∑ v ∈ R, ((S \ G.neighborFinset v).powersetCard u).card
          = ∑ v ∈ R, Nat.choose (S \ G.neighborFinset v).card u := sum_congr rfl fun v _ => card_powersetCard u _
        _ ≤ ∑ _v ∈ R, Nat.choose Δ u := sum_le_sum fun v hv => Nat.choose_le_choose u (hmiss v hv)
        _ = R.card * Nat.choose Δ u := by simp
    have hle2 : R.card * Nat.choose Δ u ≤ 2 * Δ * Nat.choose Δ u := Nat.mul_le_mul_right _ hR_le
    have hPu : Pu.card = Nat.choose (s - 1) u := by rw [card_powersetCard, hScard]
    rw [hPu, hsum_eq] at hge
    omega
  obtain ⟨U, hUPu, hM_lt⟩ := hexU
  obtain ⟨hUsub, hUcard⟩ := mem_powersetCard.mp hUPu
  obtain ⟨x₁, hx₁U⟩ := card_pos.mp (by omega : 0 < U.card)
  let M := MR U
  have hpick_ex : ∀ v ∈ M, ∃ y ∈ S, G.Adj v y := fun v hv => by
    obtain ⟨y, hy⟩ := card_pos.mp (by have := hR_degS v (mem_filter.mp hv).1; omega : 0 < (G.neighborFinset v ∩ S).card)
    exact ⟨y, (mem_inter.mp hy).2, (G.mem_neighborFinset v y).mp (mem_inter.mp hy).1⟩
  let pick : V → V := fun v => if h : v ∈ M then (hpick_ex v h).choose else x₁
  have hpick_S : ∀ v ∈ M, pick v ∈ S := fun v hv => by dsimp only [pick]; rw [dif_pos hv]; exact (hpick_ex v hv).choose_spec.1
  have hpick_adj : ∀ v ∈ M, G.Adj v (pick v) := fun v hv => by dsimp only [pick]; rw [dif_pos hv]; exact (hpick_ex v hv).choose_spec.2
  let D : Finset V := insert w₁ (U ∪ M.image pick)
  have hD_card : D.card ≤ Δ := by
    have h1 : D.card ≤ (U ∪ M.image pick).card + 1 := card_insert_le _ _
    have h2 := card_union_le U (M.image pick)
    have h3 := card_image_le (s := M) (f := pick)
    have hM_le : M.card ≤ Δ - u - 1 := by dsimp only [M]; omega
    omega
  have hD_conn : IsConnectedSet G D := by
    have h0 : IsConnectedSet G ({w₁} : Finset V) := ⟨⟨w₁, mem_singleton_self w₁⟩, fun a ha b hb => by
      rw [mem_singleton.mp ha, mem_singleton.mp hb]; exact rIn_refl G _ (mem_singleton_self w₁)⟩
    have h1 := isConnectedSet_union_of_each_adj G h0 (E := U ∪ M.image pick) fun e he => by
      refine ⟨w₁, mem_singleton_self w₁, Or.inr ?_⟩
      rcases mem_union.mp he with heU | heIm
      · exact (hw1_full w₁ hw₁ e (mem_insert_of_mem (hUsub heU))).symm
      · obtain ⟨v, hvM, rfl⟩ := mem_image.mp heIm
        exact (hw1_full w₁ hw₁ _ (mem_insert_of_mem (hpick_S v hvM))).symm
    convert h1 using 1; ext a; simp [D]
  have hD_dom : IsDomSet G D := fun v => by
    by_cases hvz : v = z
    · exact ⟨w₁, mem_insert_self _ _, by rw [hvz]; exact mem_insert_of_mem ((G.mem_neighborFinset z w₁).mpr (hw1_full w₁ hw₁ z (mem_insert_self z S)).symm)⟩
    · by_cases hvS : v ∈ S
      · exact ⟨w₁, mem_insert_self _ _, mem_insert_of_mem ((G.mem_neighborFinset v w₁).mpr (hw1_full w₁ hw₁ v (mem_insert_of_mem hvS)).symm)⟩
      · have hvin : v ∈ W1 ∪ R := by
          have : v ∈ Finset.univ.biUnion fib := by
            rcases mem_union.mp (hunion_eq ▸ mem_univ v) with h1 | h2
            · exact h1
            · exfalso; rcases mem_insert.mp h2 with rfl | hS; exact hvz rfl; exact hvS hS
          obtain ⟨i, _, hvi⟩ := mem_biUnion.mp this
          by_cases h1 : (fib i).card = 1
          · exact mem_union_left _ (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, h1⟩, hvi⟩)
          · have := hfib_ne i; exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, by omega⟩, hvi⟩)
        rcases mem_union.mp hvin with hvW1 | hvR
        · exact ⟨x₁, mem_insert_of_mem (mem_union_left _ hx₁U), mem_insert_of_mem ((G.mem_neighborFinset v x₁).mpr (hw1_full v hvW1 x₁ (mem_insert_of_mem (hUsub hx₁U))))⟩
        · by_cases hvU : ∃ x ∈ U, G.Adj x v
          · obtain ⟨x, hxU, hxv⟩ := hvU
            exact ⟨x, mem_insert_of_mem (mem_union_left _ hxU), mem_insert_of_mem ((G.mem_neighborFinset v x).mpr hxv.symm)⟩
          · push Not at hvU
            have hvM : v ∈ M := mem_filter.mpr ⟨hvR, hvU⟩
            exact ⟨pick v, mem_insert_of_mem (mem_union_right _ (mem_image_of_mem pick hvM)),
              mem_insert_of_mem ((G.mem_neighborFinset v (pick v)).mpr (hpick_adj v hvM))⟩
  have hls := ls_ge_of_cds G D hD_conn hD_dom
  exact le_trans (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) by exact_mod_cast (by omega : 2 * s ≤ Fintype.card V - D.card)) hls

lemma delZ_k_a0_close_s13 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) {Δ : ℕ} (hΔ5 : 5 ≤ Δ) (hΔ9 : Δ ≤ 9)
    (hn : Fintype.card V = 2 * 13 + Δ) (hrest : ∀ v : V, v ≠ z → 13 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S) (hScard : S.card = 12)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 13) (hf : Function.Surjective f)
    (hno : ∀ a b : {w : V // w ≠ z ∧ w ∉ S}, G.Adj a.1 b.1 → f a = f b) :
    (26 : ℝ) ≤ Ls G := by
  by_cases hΔ9' : Δ = 9
  · subst hΔ9'
    have h := delZ_k_a0_close_u_powerset G z (s := 13) (Δ := 9) (u := 4)
      (by omega) (by omega) (by omega) (by decide) hn hrest S hzS hScard f hf hno
    norm_num at h; exact h
  · have hI2u3 : 2 * Δ * Nat.choose Δ 3 < (Δ - 3) * Nat.choose 12 3 := by
      have hcheck : ∀ Δ ∈ List.range' 5 4, 2 * Δ * Nat.choose Δ 3 < (Δ - 3) * Nat.choose 12 3 := by decide
      exact hcheck Δ (List.mem_range'.mpr ⟨Δ - 5, by omega, by omega⟩)
    have h := delZ_k_a0_close_u_powerset G z (s := 13) (Δ := Δ) (u := 3)
      (by omega) (by omega) (by omega) hI2u3 hn hrest S hzS hScard f hf hno
    norm_num at h; exact h

end WOWII190
