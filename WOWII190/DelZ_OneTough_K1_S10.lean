import WOWII190.DelZ_OneTough_K1

/-!
# `DelZ_OneTough_K1_S10.lean` — `k = 1` closure for `s = 10` (5 ≤ Δ ≤ 9)

Programmatically extracted from `DelZ_OneTough_K1.lean` (k1_cds_single_cut ..
k1_cds_u_cut) and `DelZ_OneTough.lean` (delZ_k1_close), with `hs : 14 ≤ s` lowered to `10 ≤ s` and the private side-cover helpers made
public. All 0 sorry.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 400000 in
lemma k1_cds_single_cut_s10 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z u z0 : V) {s Δ : ℕ} (hs : 10 ≤ s) (hΔ5 : 5 ≤ Δ) (hΔ_sub1 : Δ ≤ s - 1)
    (hI6ineq : ∀ a1 a2, a1 + a2 = Δ - 2 → (s - 3 ≤ Δ → 2 ≤ a1 ∧ 2 ≤ a2) →
      (a1 + 1) * (a1 - 1) / (s - 2) + (a2 + 1) * (a2 - 1) / (s - 1) ≤ Δ - 4)
    (hn : Fintype.card V = 2 * s + Δ)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (C0 C1 : Finset V) (hz0 : z ∉ C0) (hz1 : z ∉ C1) (hu0 : u ∉ C0) (hu1 : u ∉ C1) (huz : u ≠ z)
    (hC0_mid : s - 3 ≤ Δ → s + 2 ≤ C0.card) (hC1_mid : s - 3 ≤ Δ → s + 2 ≤ C1.card)
    (hdisj : Disjoint C0 C1)
    (hpart : ∀ v : V, v ≠ z → v ≠ u → v ∈ C0 ∨ v ∈ C1)
    (hcard_sum : C0.card + C1.card = 2 * s + Δ - 2)
    (hno01 : ∀ a ∈ C0, ∀ b ∈ C1, ¬ G.Adj a b)
    (hz0C : z0 ∈ C0) (hadj_zz0 : G.Adj z z0) (hadj_uz0 : G.Adj u z0)
    (hZ0_eq : ∀ w ∈ C0, G.Adj z w → w = z0)
    (hU0_eq : ∀ w ∈ C0, G.Adj u w → w = z0)
    (hZ1_empty : ∀ w ∈ C1, ¬ G.Adj z w)
    (hnzu : ¬ G.Adj z u) :
    (2 * s : ℝ) ≤ Ls G := by
  classical
  have hcap : Δ ≤ s - 1 := hΔ_sub1
  have hpart' : ∀ v : V, v = z ∨ v = u ∨ v ∈ C0 ∨ v ∈ C1 := by
    intro v
    by_cases h1 : v = z
    · exact Or.inl h1
    · by_cases h2 : v = u
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (hpart v h1 h2))
  let N0 := G.neighborFinset z0 ∩ C0
  have hN0c : N0.card = (G.neighborFinset z0 ∩ C0).card := rfl
  let U1 := G.neighborFinset u ∩ C1
  have hU1c : U1.card = (G.neighborFinset u ∩ C1).card := rfl
  have hN0_card : s - 2 ≤ N0.card := by
    have hsub : G.neighborFinset z0 ⊆ insert z (insert u N0) := by
      intro w hw
      have hadj : G.Adj z0 w := (G.mem_neighborFinset z0 w).mp hw
      rcases hpart' w with hzz | huu | hw0 | hw1
      · rw [hzz] at hadj ⊢
        exact mem_insert_self z _
      · rw [huu] at hadj ⊢
        exact mem_insert_of_mem (mem_insert_self u _)
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr ⟨hw, hw0⟩))
      · exact absurd hadj (hno01 z0 hz0C w hw1)
    have h1 := card_le_card hsub; have h2 := card_insert_le (a := z) (s := insert u N0); have h3 := card_insert_le u N0
    have hdeg := hrest z0 (fun h => hz0 (h ▸ hz0C)); rw [← G.card_neighborFinset_eq_degree] at hdeg
    omega
  have hU1_card : s - 1 ≤ U1.card := by
    have hsub : G.neighborFinset u ⊆ insert z0 U1 := by
      intro w hw
      have hadj : G.Adj u w := (G.mem_neighborFinset u w).mp hw
      rcases hpart' w with hzz | huu | hw0 | hw1
      · rw [hzz] at hadj ⊢
        exact absurd hadj.symm hnzu
      · rw [huu] at hadj ⊢
        exact absurd hadj (G.irrefl)
      · rw [hU0_eq w hw0 hadj]; exact mem_insert_self z0 _
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hw, hw1⟩)
    have h1 := card_le_card hsub; have h2 := card_insert_le z0 U1
    have hdeg := hrest u huz; rw [← G.card_neighborFinset_eq_degree] at hdeg
    omega
  have hC0_ge : s + 1 ≤ C0.card := by
    have hne : (C0.erase z0).Nonempty := by
      have hsub : N0 ⊆ C0.erase z0 := fun w hw =>
        mem_erase.mpr ⟨((G.mem_neighborFinset z0 w).mp (mem_inter.mp hw).1).ne.symm, (mem_inter.mp hw).2⟩
      exact card_pos.mp (by have := card_le_card hsub; omega)
    obtain ⟨w, hw⟩ := hne
    have hwC0 : w ∈ C0 := (mem_erase.mp hw).2; have hwne : w ≠ z0 := (mem_erase.mp hw).1
    have hsub : G.neighborFinset w ⊆ C0.erase w := by
      intro y hy; have hadj : G.Adj w y := (G.mem_neighborFinset w y).mp hy
      rcases hpart' y with hzz | huu | hy0 | hy1
      · rw [hzz] at hadj ⊢
        exact absurd (hZ0_eq w hwC0 hadj.symm) hwne
      · rw [huu] at hadj ⊢
        exact absurd (hU0_eq w hwC0 hadj.symm) hwne
      · exact mem_erase.mpr ⟨hadj.ne.symm, hy0⟩
      · exact absurd hadj (hno01 w hwC0 y hy1)
    have h1 := card_le_card hsub; rw [card_erase_of_mem hwC0] at h1
    have hdeg := hrest w (fun h => hz0 (h ▸ hwC0)); rw [← G.card_neighborFinset_eq_degree] at hdeg
    omega
  have hC1_ge : s ≤ C1.card := by
    have hU1le : U1.card ≤ C1.card := card_le_card inter_subset_right
    obtain ⟨w, hwC1⟩ := card_pos.mp (by omega : 0 < C1.card)
    have hsub : G.neighborFinset w ⊆ insert u (C1.erase w) := by
      intro y hy; have hadj : G.Adj w y := (G.mem_neighborFinset w y).mp hy
      rcases hpart' y with hzz | huu | hy0 | hy1
      · rw [hzz] at hadj ⊢
        exact absurd hadj.symm (hZ1_empty w hwC1)
      · rw [huu] at hadj ⊢
        exact mem_insert_self u _
      · exact absurd hadj.symm (hno01 y hy0 w hwC1)
      · exact mem_insert_of_mem (mem_erase.mpr ⟨hadj.ne.symm, hy1⟩)
    have h1 := card_le_card hsub; have h2 := card_insert_le (a := u) (s := C1.erase w); rw [card_erase_of_mem hwC1] at h2
    have hdeg := hrest w (fun h => hz1 (h ▸ hwC1)); rw [← G.card_neighborFinset_eq_degree] at hdeg
    omega
  set a1 := C0.card - s; set a2 := C1.card - s
  have ha_sum : a1 + a2 = Δ - 2 := by omega
  let B0 := C0 \ insert z0 N0
  have hB0c : B0.card = (C0 \ insert z0 N0).card := rfl
  have hB0_card : B0.card ≤ a1 + 1 := by
    have hsub : insert z0 N0 ⊆ C0 := insert_subset hz0C inter_subset_right
    have hz0_nN0 : z0 ∉ N0 := fun h => G.irrefl ((G.mem_neighborFinset z0 z0).mp (mem_inter.mp h).1)
    have := Finset.card_sdiff_of_subset hsub; rw [card_insert_of_notMem hz0_nN0] at this; omega
  have hB0_miss : ∀ w ∈ B0, (N0.filter (fun x => ¬ G.Adj x w)).card ≤ a1 - 1 := by
    intro w hw
    have hwC0 : w ∈ C0 := (mem_sdiff.mp hw).1; have hw_not : w ∉ insert z0 N0 := (mem_sdiff.mp hw).2
    have hwne : w ≠ z0 := fun h => hw_not (h ▸ mem_insert_self z0 N0)
    have hNw_sub : G.neighborFinset w ⊆ C0.erase w := by
      intro y hy; have hadj : G.Adj w y := (G.mem_neighborFinset w y).mp hy
      rcases hpart' y with hzz | huu | hy0 | hy1
      · rw [hzz] at hadj ⊢
        exact absurd (hZ0_eq w hwC0 hadj.symm) hwne
      · rw [huu] at hadj ⊢
        exact absurd (hU0_eq w hwC0 hadj.symm) hwne
      · exact mem_erase.mpr ⟨hadj.ne.symm, hy0⟩
      · exact absurd hadj (hno01 w hwC0 y hy1)
    have hsub : N0.filter (fun x => ¬ G.Adj x w) ⊆ (C0.erase w) \ G.neighborFinset w := by
      intro x hx; have hxN0 : x ∈ N0 := (mem_filter.mp hx).1; have hna : ¬ G.Adj x w := (mem_filter.mp hx).2
      have hxne : x ≠ w := fun h => hw_not (mem_insert_of_mem (h ▸ hxN0))
      exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxne, (inter_subset_right : N0 ⊆ C0) hxN0⟩,
        fun hm => hna ((G.mem_neighborFinset w x).mp hm).symm⟩
    have h1 := card_le_card hsub; rw [Finset.card_sdiff_of_subset hNw_sub, card_erase_of_mem hwC0] at h1
    have hdeg := hrest w (fun h => hz0 (h ▸ hwC0)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  set m1 := (a1 + 1) * (a1 - 1) / (s - 2)
  have hineq0 : B0.card * (a1 - 1) < (m1 + 1) * N0.card := by
    have h1 : B0.card * (a1 - 1) ≤ (a1 + 1) * (a1 - 1) := Nat.mul_le_mul_right _ hB0_card
    have h2 : (a1 + 1) * (a1 - 1) < (m1 + 1) * (s - 2) := by
      have hdm := Nat.div_add_mod ((a1 + 1) * (a1 - 1)) (s - 2)
      have hml := Nat.mod_lt ((a1 + 1) * (a1 - 1)) (show 0 < s - 2 by omega)
      have hkey : (a1 + 1) * (a1 - 1) <
          (s - 2) * ((a1 + 1) * (a1 - 1) / (s - 2)) + (s - 2) := by omega
      have hdef : m1 = (a1 + 1) * (a1 - 1) / (s - 2) := rfl
      rw [hdef]
      have harith : ((a1 + 1) * (a1 - 1) / (s - 2) + 1) * (s - 2)
          = (s - 2) * ((a1 + 1) * (a1 - 1) / (s - 2)) + (s - 2) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (s - 2) ((a1 + 1) * (a1 - 1) / (s - 2))]
      rw [harith]
      exact hkey
    have h3 : (m1 + 1) * (s - 2) ≤ (m1 + 1) * N0.card := Nat.mul_le_mul_left _ hN0_card
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
  obtain ⟨v1, hv1N0, hM1_le⟩ := exists_single_avg G N0 B0 hB0_miss hineq0
  let B1 := C1 \ U1
  have hB1c : B1.card = (C1 \ U1).card := rfl
  have hB1_card : B1.card ≤ a2 + 1 := by
    have hs1 : B1.card = C1.card - U1.card := Finset.card_sdiff_of_subset (inter_subset_right : U1 ⊆ C1)
    have hs2 : s - 1 ≤ U1.card := hU1_card
    omega
  have hB1_miss : ∀ w ∈ B1, (U1.filter (fun x => ¬ G.Adj x w)).card ≤ a2 - 1 := by
    intro w hw
    have hwC1 : w ∈ C1 := (mem_sdiff.mp hw).1; have hw_nU1 : w ∉ U1 := (mem_sdiff.mp hw).2
    have hNw_sub : G.neighborFinset w ⊆ C1.erase w := by
      intro y hy; have hadj : G.Adj w y := (G.mem_neighborFinset w y).mp hy
      rcases hpart' y with hzz | huu | hy0 | hy1
      · rw [hzz] at hadj ⊢
        exact absurd hadj.symm (hZ1_empty w hwC1)
      · rw [huu] at hadj ⊢
        exact absurd (mem_inter.mpr ⟨(G.mem_neighborFinset u w).mpr hadj.symm, hwC1⟩) hw_nU1
      · exact absurd hadj.symm (hno01 y hy0 w hwC1)
      · exact mem_erase.mpr ⟨hadj.ne.symm, hy1⟩
    have hsub : U1.filter (fun x => ¬ G.Adj x w) ⊆ (C1.erase w) \ G.neighborFinset w := by
      intro x hx; have hxU1 : x ∈ U1 := (mem_filter.mp hx).1; have hna : ¬ G.Adj x w := (mem_filter.mp hx).2
      have hxne : x ≠ w := fun h => hw_nU1 (h ▸ hxU1)
      exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxne, (inter_subset_right : U1 ⊆ C1) hxU1⟩,
        fun hm => hna ((G.mem_neighborFinset w x).mp hm).symm⟩
    have h1 := card_le_card hsub; rw [Finset.card_sdiff_of_subset hNw_sub, card_erase_of_mem hwC1] at h1
    have hdeg := hrest w (fun h => hz1 (h ▸ hwC1)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  set m2 := (a2 + 1) * (a2 - 1) / (s - 1)
  have hineq1 : B1.card * (a2 - 1) < (m2 + 1) * U1.card := by
    have h1 : B1.card * (a2 - 1) ≤ (a2 + 1) * (a2 - 1) := Nat.mul_le_mul_right _ hB1_card
    have h2 : (a2 + 1) * (a2 - 1) < (m2 + 1) * (s - 1) := by
      have hdm := Nat.div_add_mod ((a2 + 1) * (a2 - 1)) (s - 1)
      have hml := Nat.mod_lt ((a2 + 1) * (a2 - 1)) (show 0 < s - 1 by omega)
      have hkey : (a2 + 1) * (a2 - 1) <
          (s - 1) * ((a2 + 1) * (a2 - 1) / (s - 1)) + (s - 1) := by omega
      have hdef : m2 = (a2 + 1) * (a2 - 1) / (s - 1) := rfl
      rw [hdef]
      have harith : ((a2 + 1) * (a2 - 1) / (s - 1) + 1) * (s - 1)
          = (s - 1) * ((a2 + 1) * (a2 - 1) / (s - 1)) + (s - 1) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (s - 1) ((a2 + 1) * (a2 - 1) / (s - 1))]
      rw [harith]
      exact hkey
    have h3 : (m2 + 1) * (s - 1) ≤ (m2 + 1) * U1.card := Nat.mul_le_mul_left _ hU1_card
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
  obtain ⟨v2, hv2U1, hM2_le⟩ := exists_single_avg G U1 B1 hB1_miss hineq1
  let M1 := B0.filter (fun w => ¬ G.Adj v1 w); let M2 := B1.filter (fun w => ¬ G.Adj v2 w)
  have hpick1_ex : ∀ w ∈ M1, ∃ y ∈ N0, G.Adj w y := by
    intro w hw; have h1 := hB0_miss w (mem_filter.mp hw).1
    have h2 := Finset.card_filter_add_card_filter_not (s := N0) (p := fun x => G.Adj x w)
    obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < (N0.filter (fun x => G.Adj x w)).card)
    exact ⟨y, (mem_filter.mp hy).1, (mem_filter.mp hy).2.symm⟩
  have hpick2_ex : ∀ w ∈ M2, ∃ y ∈ U1, G.Adj w y := by
    intro w hw; have h1 := hB1_miss w (mem_filter.mp hw).1
    have h2 := Finset.card_filter_add_card_filter_not (s := U1) (p := fun x => G.Adj x w)
    obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < (U1.filter (fun x => G.Adj x w)).card)
    exact ⟨y, (mem_filter.mp hy).1, (mem_filter.mp hy).2.symm⟩
  let pick1 : V → V := fun w => if h : w ∈ M1 then (hpick1_ex w h).choose else v1
  let pick2 : V → V := fun w => if h : w ∈ M2 then (hpick2_ex w h).choose else v2
  let D0 : Finset V := {z0, u, v1, v2}
  let D : Finset V := D0 ∪ M1.image pick1 ∪ M2.image pick2
  have hDc : D.card = (D0 ∪ M1.image pick1 ∪ M2.image pick2).card := rfl
  have hD0_conn : IsConnectedSet G D0 := by
    have h0 : IsConnectedSet G ({z0} : Finset V) := ⟨⟨z0, mem_singleton_self z0⟩, fun x hx y hy => by
      rw [mem_singleton.mp hx, mem_singleton.mp hy]; exact rIn_refl G _ (mem_singleton_self z0)⟩
    have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z0) hadj_uz0
    have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self z0))
      ((G.mem_neighborFinset z0 v1).mp (mem_inter.mp hv1N0).1).symm
    have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_of_mem (mem_insert_self u {z0}))
      ((G.mem_neighborFinset u v2).mp (mem_inter.mp hv2U1).1).symm
    have heqD0 : insert v2 (insert v1 (insert u ({z0} : Finset V))) = D0 := by
      ext x; simp [D0]; tauto
    rwa [heqD0] at h3
  have hD1_conn : IsConnectedSet G (D0 ∪ M1.image pick1) := by
    refine isConnectedSet_union_of_each_adj G hD0_conn fun e he => ?_
    obtain ⟨w, hw, rfl⟩ := mem_image.mp he
    have hyN0 : pick1 w ∈ N0 := by dsimp only [pick1]; rw [dif_pos hw]; exact (hpick1_ex w hw).choose_spec.1
    exact ⟨z0, by simp [D0], Or.inr ((G.mem_neighborFinset z0 _).mp (mem_inter.mp hyN0).1).symm⟩
  have hD_conn : IsConnectedSet G D := by
    refine isConnectedSet_union_of_each_adj G hD1_conn fun e he => ?_
    obtain ⟨w, hw, rfl⟩ := mem_image.mp he
    have hyU1 : pick2 w ∈ U1 := by dsimp only [pick2]; rw [dif_pos hw]; exact (hpick2_ex w hw).choose_spec.1
    exact ⟨u, mem_union_left _ (by simp [D0]), Or.inr ((G.mem_neighborFinset u _).mp (mem_inter.mp hyU1).1).symm⟩
  have hD_dom : IsDomSet G D := by
    intro v
    rcases hpart' v with hzz | huu | hv0 | hv1
    · rw [hzz]
      exact ⟨z0, mem_union_left _ (mem_union_left _ (by simp [D0])),
        mem_insert_of_mem ((G.mem_neighborFinset z z0).mpr hadj_zz0)⟩
    · rw [huu]
      exact ⟨u, mem_union_left _ (mem_union_left _ (by simp [D0])), mem_insert_self u _⟩
    · by_cases hvN : v ∈ insert z0 N0
      · rcases mem_insert.mp hvN with hvv | hvN'
        · rw [hvv]
          exact ⟨z0, mem_union_left _ (mem_union_left _ (by simp [D0])), mem_insert_self z0 _⟩
        · exact ⟨z0, mem_union_left _ (mem_union_left _ (by simp [D0])),
            mem_insert_of_mem ((G.mem_neighborFinset v z0).mpr ((G.mem_neighborFinset z0 v).mp (mem_inter.mp hvN').1).symm)⟩
      · have hvB0 : v ∈ B0 := mem_sdiff.mpr ⟨hv0, hvN⟩
        by_cases ha : G.Adj v1 v
        · exact ⟨v1, mem_union_left _ (mem_union_left _ (by simp [D0])),
            mem_insert_of_mem ((G.mem_neighborFinset v v1).mpr ha.symm)⟩
        · have hvM : v ∈ M1 := mem_filter.mpr ⟨hvB0, ha⟩
          have hadj : G.Adj v (pick1 v) := by dsimp only [pick1]; rw [dif_pos hvM]; exact (hpick1_ex v hvM).choose_spec.2
          exact ⟨pick1 v, mem_union_left _ (mem_union_right _ (mem_image_of_mem pick1 hvM)),
            mem_insert_of_mem ((G.mem_neighborFinset v _).mpr hadj)⟩
    · by_cases hvU : v ∈ U1
      · exact ⟨u, mem_union_left _ (mem_union_left _ (by simp [D0])),
          mem_insert_of_mem ((G.mem_neighborFinset v u).mpr ((G.mem_neighborFinset u v).mp (mem_inter.mp hvU).1).symm)⟩
      · have hvB1 : v ∈ B1 := mem_sdiff.mpr ⟨hv1, hvU⟩
        by_cases ha : G.Adj v2 v
        · exact ⟨v2, mem_union_left _ (mem_union_left _ (by simp [D0])),
            mem_insert_of_mem ((G.mem_neighborFinset v v2).mpr ha.symm)⟩
        · have hvM : v ∈ M2 := mem_filter.mpr ⟨hvB1, ha⟩
          have hadj : G.Adj v (pick2 v) := by dsimp only [pick2]; rw [dif_pos hvM]; exact (hpick2_ex v hvM).choose_spec.2
          exact ⟨pick2 v, mem_union_right _ (mem_image_of_mem pick2 hvM),
            mem_insert_of_mem ((G.mem_neighborFinset v _).mpr hadj)⟩
  have hD_card : D.card ≤ Δ := by
    have hI6 := hI6ineq a1 a2 ha_sum
      (fun hΔ3 => ⟨by have := hC0_mid hΔ3; omega, by have := hC1_mid hΔ3; omega⟩)
    have hD0 : D0.card ≤ 4 := by
      calc ({z0, u, v1, v2} : Finset V).card ≤ ({u, v1, v2} : Finset V).card + 1 := card_insert_le _ _
        _ ≤ ({v1, v2} : Finset V).card + 1 + 1 := by have := card_insert_le u {v1, v2}; omega
        _ ≤ ({v2} : Finset V).card + 1 + 1 + 1 := by have := card_insert_le v1 {v2}; omega
        _ = 4 := by simp
    have h1 := card_union_le (D0 ∪ M1.image pick1) (M2.image pick2)
    have h2 := card_union_le D0 (M1.image pick1)
    have h3 := card_image_le (s := M1) (f := pick1); have h4 := card_image_le (s := M2) (f := pick2)
    change D.card ≤ Δ; dsimp only [D] at h1 ⊢
    change M1.card ≤ m1 at hM1_le; change M2.card ≤ m2 at hM2_le
    omega
  have hls := ls_ge_of_cds G D hD_conn hD_dom
  exact le_trans (by exact_mod_cast (show 2 * s ≤ Fintype.card V - D.card by omega)) hls

lemma k1_u_side_cover_s10 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z u : V) {s a m : ℕ} (hs : 10 ≤ s) (ha_hi : a ≤ s - 5)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (C : Finset V) (hzC : z ∉ C) (huC : u ∉ C)
    (hC_card : C.card = s + a)
    (hC_nbr : ∀ w ∈ C, G.neighborFinset w ⊆ insert u (C.erase w))
    (X : Finset V) (hX_ne : X.Nonempty) (hX_sub : X ⊆ G.neighborFinset u ∩ C)
    (hM_le : ((C \ (G.neighborFinset u ∩ C)).filter (fun w => ∀ x ∈ X, ¬ G.Adj x w)).card ≤ m) :
    ∃ E : Finset V, E.card ≤ X.card + m ∧ IsConnectedSet G (insert u E) ∧
      ∀ v ∈ C, ∃ d ∈ insert u E, v = d ∨ G.Adj v d := by
  classical
  let U := G.neighborFinset u ∩ C
  have hUc : U.card = (G.neighborFinset u ∩ C).card := rfl
  let M := (C \ U).filter (fun w => ∀ x ∈ X, ¬ G.Adj x w)
  obtain ⟨x0, hx0X⟩ := hX_ne
  have hx0C : x0 ∈ C := (mem_inter.mp (hX_sub hx0X)).2
  have hNx0_card : s - 1 ≤ (G.neighborFinset x0 ∩ C).card := by
    have hsub : G.neighborFinset x0 ⊆ insert u (G.neighborFinset x0 ∩ C) := fun y hy => by
      rcases mem_insert.mp (hC_nbr x0 hx0C hy) with hv2 | hyC
      · rw [hv2] at ⊢
        exact mem_insert_self u _
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hy, (mem_erase.mp hyC).2⟩)
    have h1 := card_le_card hsub; have h2 := card_insert_le u (G.neighborFinset x0 ∩ C)
    have hdeg := hrest x0 (fun h => hzC (h ▸ hx0C)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  have hpick_ex : ∀ w ∈ M, ∃ y ∈ G.neighborFinset x0 ∩ C, G.Adj w y := by
    intro w hw
    have hwC : w ∈ C := (mem_sdiff.mp (mem_filter.mp hw).1).1; have hwnU : w ∉ U := (mem_sdiff.mp (mem_filter.mp hw).1).2
    have hNw_sub : G.neighborFinset w ⊆ C := fun y hy => by
      rcases mem_insert.mp (hC_nbr w hwC hy) with hv3 | hyC
      · rw [hv3] at hy ⊢
        exact absurd (mem_inter.mpr ⟨(G.mem_neighborFinset u w).mpr ((G.mem_neighborFinset w u).mp hy).symm, hwC⟩) hwnU
      · exact (mem_erase.mp hyC).2
    have hNw_card : s ≤ (G.neighborFinset w ∩ C).card := by
      rw [inter_eq_left.mpr hNw_sub, G.card_neighborFinset_eq_degree]; exact hrest w (fun h => hzC (h ▸ hwC))
    have hinter : 0 < ((G.neighborFinset w ∩ C) ∩ (G.neighborFinset x0 ∩ C)).card := by
      have hu : (G.neighborFinset w ∩ C) ∪ (G.neighborFinset x0 ∩ C) ⊆ C := union_subset inter_subset_right inter_subset_right
      have h1 := card_le_card hu; have h2 := card_union_add_card_inter (G.neighborFinset w ∩ C) (G.neighborFinset x0 ∩ C); omega
    obtain ⟨y, hy⟩ := card_pos.mp hinter
    exact ⟨y, (mem_inter.mp hy).2, (G.mem_neighborFinset w y).mp (mem_inter.mp (mem_inter.mp hy).1).1⟩
  let pick : V → V := fun w => if h : w ∈ M then (hpick_ex w h).choose else x0
  let E : Finset V := X ∪ M.image pick
  have hE_card : E.card ≤ X.card + m := by
    have h1 := card_union_le X (M.image pick); have h2 := card_image_le (s := M) (f := pick)
    change (X ∪ M.image pick).card ≤ X.card + m; change M.card ≤ m at hM_le; omega
  have huX_conn : IsConnectedSet G (insert u X) := by
    have h0 : IsConnectedSet G ({u} : Finset V) := ⟨⟨u, mem_singleton_self u⟩, fun a ha b hb => by
      rw [mem_singleton.mp ha, mem_singleton.mp hb]; exact rIn_refl G _ (mem_singleton_self u)⟩
    have hun := isConnectedSet_union_of_each_adj G h0 (E := X) fun x hx =>
      ⟨u, mem_singleton_self u, Or.inr ((G.mem_neighborFinset u x).mp (mem_inter.mp (hX_sub hx)).1).symm⟩
    convert hun using 1; ext y; simp [or_comm]
  have hconn : IsConnectedSet G (insert u E) := by
    have hun := isConnectedSet_union_of_each_adj G huX_conn (E := M.image pick) fun e he => by
      obtain ⟨w, hw, rfl⟩ := mem_image.mp he
      have hy : pick w ∈ G.neighborFinset x0 ∩ C := by dsimp only [pick]; rw [dif_pos hw]; exact (hpick_ex w hw).choose_spec.1
      exact ⟨x0, mem_insert_of_mem hx0X, Or.inr ((G.mem_neighborFinset x0 _).mp (mem_inter.mp hy).1).symm⟩
    convert hun using 1; ext y; simp [E]
  refine ⟨E, hE_card, hconn, fun v hvC => ?_⟩
  by_cases hvU : v ∈ U
  · exact ⟨u, mem_insert_self u E, Or.inr ((G.mem_neighborFinset u v).mp (mem_inter.mp hvU).1).symm⟩
  · by_cases hex : ∃ x ∈ X, G.Adj x v
    · obtain ⟨x, hxX, hxv⟩ := hex; exact ⟨x, mem_insert_of_mem (mem_union_left _ hxX), Or.inr hxv.symm⟩
    · push Not at hex
      have hvM : v ∈ M := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvC, hvU⟩, hex⟩
      have hadj : G.Adj v (pick v) := by dsimp only [pick]; rw [dif_pos hvM]; exact (hpick_ex v hvM).choose_spec.2
      exact ⟨pick v, mem_insert_of_mem (mem_union_right _ (mem_image_of_mem pick hvM)), Or.inr hadj⟩

lemma k1_u_side_cover_one_s10 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z u : V) {s a : ℕ} (hs : 10 ≤ s) (ha_hi : a ≤ s - 5)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (C : Finset V) (hzC : z ∉ C) (huC : u ∉ C) (hC_card : C.card = s + a)
    (hC_nbr : ∀ w ∈ C, G.neighborFinset w ⊆ insert u (C.erase w))
    (hU_ne : (G.neighborFinset u ∩ C).Nonempty) :
    ∃ E : Finset V, E.card ≤ 1 + a ∧ IsConnectedSet G (insert u E) ∧
      ∀ v ∈ C, ∃ d ∈ insert u E, v = d ∨ G.Adj v d := by
  classical
  obtain ⟨v0, hv0U⟩ := hU_ne; have hv0C : v0 ∈ C := (mem_inter.mp hv0U).2
  have hM_le : ((C \ (G.neighborFinset u ∩ C)).filter (fun w => ∀ x ∈ ({v0} : Finset V), ¬ G.Adj x w)).card ≤ a := by
    have hsub : ((C \ (G.neighborFinset u ∩ C)).filter (fun w => ∀ x ∈ ({v0} : Finset V), ¬ G.Adj x w)) ⊆
        C \ insert v0 (G.neighborFinset v0 ∩ C) := by
      intro w hw
      have hwC : w ∈ C := (mem_sdiff.mp (mem_filter.mp hw).1).1
      have hwnU : w ∉ G.neighborFinset u ∩ C := (mem_sdiff.mp (mem_filter.mp hw).1).2
      have hna : ¬ G.Adj v0 w := (mem_filter.mp hw).2 v0 (mem_singleton_self v0)
      refine mem_sdiff.mpr ⟨hwC, fun hm => ?_⟩
      rcases mem_insert.mp hm with hmm | hm'
      · exact hwnU (hmm ▸ hv0U)
      · exact hna ((G.mem_neighborFinset v0 w).mp (mem_inter.mp hm').1)
    have h1 := card_le_card hsub
    have hv0_not : v0 ∉ G.neighborFinset v0 ∩ C := fun h => G.irrefl ((G.mem_neighborFinset v0 v0).mp (mem_inter.mp h).1)
    have h2 : (C \ insert v0 (G.neighborFinset v0 ∩ C)).card
        = C.card - (insert v0 (G.neighborFinset v0 ∩ C)).card :=
      Finset.card_sdiff_of_subset (insert_subset hv0C inter_subset_right)
    rw [card_insert_of_notMem hv0_not] at h2
    have hNv0 : s - 1 ≤ (G.neighborFinset v0 ∩ C).card := by
      have h3 : G.neighborFinset v0 ⊆ insert u (G.neighborFinset v0 ∩ C) := fun y hy => by
        rcases mem_insert.mp (hC_nbr v0 hv0C hy) with hv4 | hyC
        · rw [hv4] at hy ⊢
          exact mem_insert_self u _
        · exact mem_insert_of_mem (mem_inter.mpr ⟨hy, (mem_erase.mp hyC).2⟩)
      have h4 := card_le_card h3; have h5 := card_insert_le u (G.neighborFinset v0 ∩ C)
      have hdeg := hrest v0 (fun h => hzC (h ▸ hv0C)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
    omega
  obtain ⟨E, hEc, hEconn, hEdom⟩ := k1_u_side_cover_s10 G z u (by omega) ha_hi hrest C hzC huC hC_card hC_nbr
    {v0} ⟨v0, mem_singleton_self v0⟩ (singleton_subset_iff.mpr hv0U) hM_le
  rw [card_singleton] at hEc; exact ⟨E, hEc, hEconn, hEdom⟩

lemma k1_u_cheap_side_s10 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z u : V) {s Δ a0 a1 : ℕ} (hs : 10 ≤ s) (hΔ5 : 5 ≤ Δ) (hΔ_sub1 : Δ ≤ s - 1)
    (hI7b : ∀ a1 d1, 4 ≤ a1 → a1 ≤ Δ - 5 → s - 1 ≤ 2 * d1 → d1 ≤ s + a1 →
      (s + a1 - d1) * ((a1 - 1) * (a1 - 2) * (a1 - 3)) < (a1 - 2) * (d1 * (d1 - 1) * (d1 - 2)))
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (C0 C1 : Finset V) (hz0 : z ∉ C0) (hz1 : z ∉ C1) (hu0 : u ∉ C0) (hu1 : u ∉ C1)
    (hC0_card : C0.card = s + a0) (hC1_card : C1.card = s + a1) (ha_sum : a0 + a1 = Δ - 2)
    (hC0_nbr : ∀ w ∈ C0, G.neighborFinset w ⊆ insert u (C0.erase w))
    (hC1_nbr : ∀ w ∈ C1, G.neighborFinset w ⊆ insert u (C1.erase w))
    (hU0_ne : (G.neighborFinset u ∩ C0).Nonempty) (hU1_ne : (G.neighborFinset u ∩ C1).Nonempty)
    (hd_sum : s - 1 ≤ (G.neighborFinset u ∩ C0).card + (G.neighborFinset u ∩ C1).card) :
    (∃ E : Finset V, E.card ≤ a0 ∧ IsConnectedSet G (insert u E) ∧
      ∀ v ∈ C0, ∃ d ∈ insert u E, v = d ∨ G.Adj v d) ∨
    (∃ E : Finset V, E.card ≤ a1 ∧ IsConnectedSet G (insert u E) ∧
      ∀ v ∈ C1, ∃ d ∈ insert u E, v = d ∨ G.Adj v d) := by
  classical
  have hcap : Δ ≤ s - 1 := hΔ_sub1
  have hcheap_side : ∀ (C : Finset V) (a : ℕ), z ∉ C → u ∉ C → C.card = s + a → a ≤ Δ - 2 →
      (∀ w ∈ C, G.neighborFinset w ⊆ insert u (C.erase w)) → (G.neighborFinset u ∩ C).Nonempty →
      (a = 0 ∨ a = 1 ∨ (a = 2 ∧ 2 ≤ (G.neighborFinset u ∩ C).card) ∨
        (2 ≤ a ∧ a ≤ Δ - 4 ∧ s - 2 ≤ (G.neighborFinset u ∩ C).card) ∨
        (3 ≤ a ∧ a ≤ Δ - 5 ∧ s - 1 ≤ 2 * (G.neighborFinset u ∩ C).card)) →
      ∃ E : Finset V, E.card ≤ a ∧ IsConnectedSet G (insert u E) ∧
        ∀ v ∈ C, ∃ d ∈ insert u E, v = d ∨ G.Adj v d := by
    intro C a hzC huC hCcard ha_ub hCnbr hUne hcond
    let U := G.neighborFinset u ∩ C
    have hUc : U.card = (G.neighborFinset u ∩ C).card := rfl
    have hmiss : ∀ w ∈ C \ U, (U.filter (fun x => ¬ G.Adj x w)).card ≤ a - 1 := by
      intro w hw; have hwC : w ∈ C := (mem_sdiff.mp hw).1; have hwnU : w ∉ U := (mem_sdiff.mp hw).2
      have hNw_sub : G.neighborFinset w ⊆ C.erase w := fun y hy => by
        rcases mem_insert.mp (hCnbr w hwC hy) with hv5 | hyC
        · rw [hv5] at hy ⊢
          exact absurd (mem_inter.mpr ⟨(G.mem_neighborFinset u w).mpr ((G.mem_neighborFinset w u).mp hy).symm, hwC⟩) hwnU
        · exact hyC
      have hsub : U.filter (fun x => ¬ G.Adj x w) ⊆ (C.erase w) \ G.neighborFinset w := fun x hx => by
        have hxU : x ∈ U := (mem_filter.mp hx).1; have hxne : x ≠ w := fun h => hwnU (h ▸ hxU)
        exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxne, (mem_inter.mp hxU).2⟩,
          fun hm => (mem_filter.mp hx).2 ((G.mem_neighborFinset w x).mp hm).symm⟩
      have h1 := card_le_card hsub; rw [Finset.card_sdiff_of_subset hNw_sub, card_erase_of_mem hwC] at h1
      have hdeg := hrest w (fun h => hzC (h ▸ hwC)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
    rcases hcond with rfl | rfl | ⟨rfl, hd2⟩ | ⟨ha2, ha4, hds2⟩ | ⟨ha3, ha5, h2d⟩
    · refine ⟨∅, by simp, ⟨⟨u, mem_insert_self u ∅⟩, fun x hx y hy => by
        simp only [insert_empty_eq, mem_singleton] at hx hy; rw [hx, hy]; exact rIn_refl G _ (mem_insert_self u ∅)⟩, ?_⟩
      intro v hvC
      have hvU : v ∈ U := by
        by_contra hvnU
        have hNw_sub : G.neighborFinset v ⊆ C.erase v := fun y hy => by
          rcases mem_insert.mp (hCnbr v hvC hy) with hv6 | hyC
          · rw [hv6] at hy ⊢
            exact absurd (mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr ((G.mem_neighborFinset v u).mp hy).symm, hvC⟩) hvnU
          · exact hyC
        have h1 := card_le_card hNw_sub; rw [card_erase_of_mem hvC] at h1
        have hdeg := hrest v (fun h => hzC (h ▸ hvC)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
      exact ⟨u, mem_insert_self u ∅, Or.inr ((G.mem_neighborFinset u v).mp (mem_inter.mp hvU).1).symm⟩
    · obtain ⟨v0, hv0U⟩ := hUne
      have hM0 : ((C \ U).filter (fun w => ∀ x ∈ ({v0} : Finset V), ¬ G.Adj x w)).card ≤ 0 := by
        rw [Nat.le_zero, card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw
        have h1 := hmiss w (mem_filter.mp hw).1
        have hv0_in : v0 ∈ U.filter (fun x => ¬ G.Adj x w) := mem_filter.mpr ⟨hv0U, (mem_filter.mp hw).2 v0 (mem_singleton_self v0)⟩
        have hpos := card_pos.mpr ⟨v0, hv0_in⟩; omega
      obtain ⟨E, hEc, hEconn, hEdom⟩ := k1_u_side_cover_s10 G z u hs (by omega) hrest C hzC huC hCcard hCnbr
        {v0} ⟨v0, mem_singleton_self v0⟩ (singleton_subset_iff.mpr hv0U) hM0
      rw [card_singleton] at hEc; exact ⟨E, by omega, hEconn, hEdom⟩
    · obtain ⟨v1, hv1U, v2, hv2U, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < U.card)
      have hM0 : ((C \ U).filter (fun w => ∀ x ∈ ({v1, v2} : Finset V), ¬ G.Adj x w)).card ≤ 0 := by
        rw [Nat.le_zero, card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw
        have h1 := hmiss w (mem_filter.mp hw).1
        have hpair : ({v1, v2} : Finset V) ⊆ U.filter (fun x => ¬ G.Adj x w) := by
          intro x hx; have hx2 : x = v1 ∨ x = v2 := by simpa using hx
          rcases hx2 with hv7 | hv8
          · rw [hv7] at ⊢
            exact mem_filter.mpr ⟨hv1U, (mem_filter.mp hw).2 v1 (mem_insert_self v1 {v2})⟩
          · rw [hv8] at ⊢
            exact mem_filter.mpr ⟨hv2U, (mem_filter.mp hw).2 v2 (mem_insert_of_mem (mem_singleton_self v2))⟩
        have h2 := card_le_card hpair; rw [card_pair hne] at h2; omega
      obtain ⟨E, hEc, hEconn, hEdom⟩ := k1_u_side_cover_s10 G z u hs (by omega) hrest C hzC huC hCcard hCnbr
        {v1, v2} ⟨v1, mem_insert_self v1 {v2}⟩ (insert_subset hv1U (singleton_subset_iff.mpr hv2U)) hM0
      rw [card_pair hne] at hEc; exact ⟨E, by omega, hEconn, hEdom⟩
    · have hCU_card : (C \ U).card ≤ a + 2 := by
        have hs1 : (C \ U).card = C.card - U.card :=
          Finset.card_sdiff_of_subset (inter_subset_right : U ⊆ C)
        rw [hs1, hCcard]
        exact le_trans (Nat.sub_le_sub_left hds2 (s + a)) (by omega)
      have hineq : (C \ U).card * ((a - 1) * (a - 1 - 1)) < (a - 2 + 1) * (U.card * (U.card - 1)) := by
        have h1 : (a + 2) * (a - 2) < (s - 2) * (s - 3) := by
          have ha6 : a ≤ s - 5 := by omega
          have hA : (a + 2) * (a - 2) ≤ (s - 3) * (s - 7) :=
            Nat.mul_le_mul (by omega) (by omega)
          have hB : (s - 3) * (s - 7) < (s - 2) * (s - 3) := by
            obtain ⟨e, rfl⟩ : ∃ e, s = e + 10 := ⟨s - 10, by omega⟩
            rw [show e + 10 - 3 = e + 7 by omega, show e + 10 - 7 = e + 3 by omega,
                show e + 10 - 2 = e + 8 by omega]
            nlinarith only [hs]
          exact lt_of_le_of_lt hA hB
        have h2 : (s - 2) * (s - 3) ≤ U.card * (U.card - 1) := Nat.mul_le_mul hds2 (Nat.sub_le_sub_right hds2 1)
        have h3 : (C \ U).card * (a - 2) ≤ (a + 2) * (a - 2) := Nat.mul_le_mul_right _ hCU_card
        have h4 := Nat.mul_lt_mul_of_pos_left (show (C \ U).card * (a - 2) < U.card * (U.card - 1) by omega) (show 0 < a - 1 by omega)
        rw [show a - 1 - 1 = a - 2 by omega, show a - 2 + 1 = a - 1 by omega]; nlinarith only [h4]
      obtain ⟨v1, hv1U, v2, hv2U, hne, hM⟩ := exists_ordered_pair_avg G U U (C \ U) (Subset.refl U) hmiss hineq
      have hM' : ((C \ U).filter (fun w => ∀ x ∈ ({v1, v2} : Finset V), ¬ G.Adj x w)).card ≤ a - 2 := by
        convert hM using 2; ext w; simp [and_comm]
      obtain ⟨E, hEc, hEconn, hEdom⟩ := k1_u_side_cover_s10 G z u hs (by omega) hrest C hzC huC hCcard hCnbr
        {v1, v2} ⟨v1, mem_insert_self v1 {v2}⟩ (insert_subset hv1U (singleton_subset_iff.mpr hv2U)) hM'
      rw [card_pair hne] at hEc; exact ⟨E, by omega, hEconn, hEdom⟩
    · have hCU_card : (C \ U).card = s + a - U.card := by
        rw [Finset.card_sdiff_of_subset (inter_subset_right : U ⊆ C), hCcard]
      have hU_le : U.card ≤ s + a :=
        le_trans (card_le_card (inter_subset_right : U ⊆ C)) (le_of_eq hCcard)
      by_cases ha3_eq : a = 3
      · subst ha3_eq
        have hineq : (C \ U).card * (2 * (2 - 1)) < (1 + 1) * (U.card * (U.card - 1)) := by
          rw [hCU_card]
          have h1 : s + 3 < U.card * U.card := by
            have : (s - 1) * (s - 1) ≤ (2 * U.card) * (2 * U.card) := Nat.mul_le_mul h2d h2d
            zify [show 1 ≤ s by omega] at this ⊢; nlinarith only [hs, this]
          have h2 : s + 3 - U.card < U.card * (U.card - 1) := by
            zify [show 1 ≤ U.card by omega, show U.card ≤ s + 3 by omega]
            have : (s : ℤ) + 3 < (U.card : ℤ) * U.card := by exact_mod_cast h1
            nlinarith only [this]
          omega
        obtain ⟨v1, hv1U, v2, hv2U, hne, hM⟩ := exists_ordered_pair_avg G U U (C \ U) (Subset.refl U) hmiss hineq
        have hM' : ((C \ U).filter (fun w => ∀ x ∈ ({v1, v2} : Finset V), ¬ G.Adj x w)).card ≤ 1 := by
          convert hM using 2; ext w; simp [and_comm]
        obtain ⟨E, hEc, hEconn, hEdom⟩ := k1_u_side_cover_s10 G z u hs (by omega) hrest C hzC huC hCcard hCnbr
          {v1, v2} ⟨v1, mem_insert_self v1 {v2}⟩ (insert_subset hv1U (singleton_subset_iff.mpr hv2U)) hM'
        rw [card_pair hne] at hEc; exact ⟨E, by omega, hEconn, hEdom⟩
      · have ha4 : 4 ≤ a := by omega
        have hineq : (C \ U).card * ((a - 1) * (a - 1 - 1) * (a - 1 - 2)) <
            (a - 3 + 1) * (U.card * (U.card - 1) * (U.card - 2)) := by
          rw [hCU_card, show a - 1 - 1 = a - 2 by omega, show a - 1 - 2 = a - 3 by omega,
              show a - 3 + 1 = a - 2 by omega]
          exact hI7b a U.card ha4 ha5 h2d hU_le
        obtain ⟨v1, hv1U, v2, hv2U, v3, hv3U, hM⟩ := exists_triple_avg G U (C \ U) hmiss hineq
        have hM' : ((C \ U).filter (fun w => ∀ x ∈ ({v1, v2, v3} : Finset V), ¬ G.Adj x w)).card ≤ a - 3 := by
          convert hM using 2; ext w; simp [and_assoc]
        have hX3 : ({v1, v2, v3} : Finset V).card ≤ 3 := by
          calc ({v1, v2, v3} : Finset V).card ≤ ({v2, v3} : Finset V).card + 1 := card_insert_le _ _
            _ ≤ ({v3} : Finset V).card + 1 + 1 := by have := card_insert_le v2 {v3}; omega
            _ = 3 := by simp
        obtain ⟨E, hEc, hEconn, hEdom⟩ := k1_u_side_cover_s10 G z u hs (by omega) hrest C hzC huC hCcard hCnbr
          {v1, v2, v3} ⟨v1, mem_insert_self v1 _⟩
          (insert_subset hv1U (insert_subset hv2U (singleton_subset_iff.mpr hv3U))) hM'
        exact ⟨E, by omega, hEconn, hEdom⟩
  by_cases ha0_le1 : a0 ≤ 1
  · exact Or.inl (hcheap_side C0 a0 hz0 hu0 hC0_card (by omega) hC0_nbr hU0_ne (by omega))
  · by_cases ha1_le1 : a1 ≤ 1
    · exact Or.inr (hcheap_side C1 a1 hz1 hu1 hC1_card (by omega) hC1_nbr hU1_ne (by omega))
    · by_cases ha0_2 : a0 = 2
      · by_cases hd0_2 : 2 ≤ (G.neighborFinset u ∩ C0).card
        · exact Or.inl (hcheap_side C0 a0 hz0 hu0 hC0_card (by omega) hC0_nbr hU0_ne (Or.inr (Or.inr (Or.inl ⟨ha0_2, hd0_2⟩))))
        · exact Or.inr (hcheap_side C1 a1 hz1 hu1 hC1_card (by omega) hC1_nbr hU1_ne
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))))
      · by_cases ha1_2 : a1 = 2
        · by_cases hd1_2 : 2 ≤ (G.neighborFinset u ∩ C1).card
          · exact Or.inr (hcheap_side C1 a1 hz1 hu1 hC1_card (by omega) hC1_nbr hU1_ne (Or.inr (Or.inr (Or.inl ⟨ha1_2, hd1_2⟩))))
          · exact Or.inl (hcheap_side C0 a0 hz0 hu0 hC0_card (by omega) hC0_nbr hU0_ne
              (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))))
        · by_cases hd_cmp : (G.neighborFinset u ∩ C1).card ≤ (G.neighborFinset u ∩ C0).card
          · exact Or.inl (hcheap_side C0 a0 hz0 hu0 hC0_card (by omega) hC0_nbr hU0_ne
              (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)))))
          · exact Or.inr (hcheap_side C1 a1 hz1 hu1 hC1_card (by omega) hC1_nbr hU1_ne
              (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)))))

lemma k1_cds_u_cut_s10 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z u : V) {s Δ : ℕ} (hs : 10 ≤ s) (hΔ5 : 5 ≤ Δ) (hΔ_sub1 : Δ ≤ s - 1)
    (hI7b : ∀ a1 d1, 4 ≤ a1 → a1 ≤ Δ - 5 → s - 1 ≤ 2 * d1 → d1 ≤ s + a1 →
      (s + a1 - d1) * ((a1 - 1) * (a1 - 2) * (a1 - 3)) < (a1 - 2) * (d1 * (d1 - 1) * (d1 - 2)))
    (hn : Fintype.card V = 2 * s + Δ)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (C0 C1 : Finset V) (hz0 : z ∉ C0) (hz1 : z ∉ C1) (hu0 : u ∉ C0) (hu1 : u ∉ C1) (huz : u ≠ z)
    (hpart : ∀ v : V, v ≠ z → v ≠ u → v ∈ C0 ∨ v ∈ C1)
    (hcard_sum : C0.card + C1.card = 2 * s + Δ - 2)
    (hno01 : ∀ a ∈ C0, ∀ b ∈ C1, ¬ G.Adj a b)
    (hU0_ne : (G.neighborFinset u ∩ C0).Nonempty)
    (hU1_ne : (G.neighborFinset u ∩ C1).Nonempty)
    (hZ0_empty : ∀ w ∈ C0, ¬ G.Adj z w)
    (hZ1_empty : ∀ w ∈ C1, ¬ G.Adj z w)
    (hadj_zu : G.Adj z u)
    (hmid : s - 3 ≤ Δ → s + 2 ≤ C0.card ∧ s + 2 ≤ C1.card) :
    (2 * s : ℝ) ≤ Ls G := by
  classical
  have hcap : Δ ≤ s - 1 := hΔ_sub1
  have hpart' : ∀ v : V, v = z ∨ v = u ∨ v ∈ C0 ∨ v ∈ C1 := by
    intro v
    by_cases h1 : v = z
    · exact Or.inl h1
    · by_cases h2 : v = u
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (hpart v h1 h2))
  have hC0_nbr : ∀ w ∈ C0, G.neighborFinset w ⊆ insert u (C0.erase w) := fun w hw y hy => by
    have hadj : G.Adj w y := (G.mem_neighborFinset w y).mp hy
    rcases hpart' y with hzz | huu | hy0 | hy1
    · rw [hzz] at hadj ⊢
      exact absurd hadj.symm (hZ0_empty w hw)
    · rw [huu] at hadj ⊢
      exact mem_insert_self u _
    · exact mem_insert_of_mem (mem_erase.mpr ⟨hadj.ne.symm, hy0⟩)
    · exact absurd hadj (hno01 w hw y hy1)
  have hC1_nbr : ∀ w ∈ C1, G.neighborFinset w ⊆ insert u (C1.erase w) := fun w hw y hy => by
    have hadj : G.Adj w y := (G.mem_neighborFinset w y).mp hy
    rcases hpart' y with hzz | huu | hy0 | hy1
    · rw [hzz] at hadj ⊢
      exact absurd hadj.symm (hZ1_empty w hw)
    · rw [huu] at hadj ⊢
      exact mem_insert_self u _
    · exact absurd hadj.symm (hno01 y hy0 w hw)
    · exact mem_insert_of_mem (mem_erase.mpr ⟨hadj.ne.symm, hy1⟩)
  have hC0_ge : s ≤ C0.card := by
    obtain ⟨w, hw⟩ := hU0_ne; have hwC : w ∈ C0 := (mem_inter.mp hw).2
    have h1 := card_le_card (hC0_nbr w hwC); have h2 := card_insert_le u (C0.erase w); rw [card_erase_of_mem hwC] at h2
    have hdeg := hrest w (fun h => hz0 (h ▸ hwC)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  have hC1_ge : s ≤ C1.card := by
    obtain ⟨w, hw⟩ := hU1_ne; have hwC : w ∈ C1 := (mem_inter.mp hw).2
    have h1 := card_le_card (hC1_nbr w hwC); have h2 := card_insert_le u (C1.erase w); rw [card_erase_of_mem hwC] at h2
    have hdeg := hrest w (fun h => hz1 (h ▸ hwC)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  have hd_sum : s - 1 ≤ (G.neighborFinset u ∩ C0).card + (G.neighborFinset u ∩ C1).card := by
    have hsub : G.neighborFinset u ⊆ insert z ((G.neighborFinset u ∩ C0) ∪ (G.neighborFinset u ∩ C1)) := fun y hy => by
      have hadj : G.Adj u y := (G.mem_neighborFinset u y).mp hy
      rcases hpart' y with hzz | huu | hy0 | hy1
      · rw [hzz] at hadj ⊢
        exact mem_insert_self z _
      · rw [huu] at hadj ⊢
        exact absurd hadj (G.irrefl)
      · exact mem_insert_of_mem (mem_union_left _ (mem_inter.mpr ⟨hy, hy0⟩))
      · exact mem_insert_of_mem (mem_union_right _ (mem_inter.mpr ⟨hy, hy1⟩))
    have h1 := card_le_card hsub
    have h2 : (insert z ((G.neighborFinset u ∩ C0) ∪ (G.neighborFinset u ∩ C1))).card
        ≤ ((G.neighborFinset u ∩ C0) ∪ (G.neighborFinset u ∩ C1)).card + 1 :=
      card_insert_le z _
    have h4 := card_union_le (G.neighborFinset u ∩ C0) (G.neighborFinset u ∩ C1)
    have hdeg := hrest u huz; rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  set a0 := C0.card - s; set a1 := C1.card - s
  have ha_sum : a0 + a1 = Δ - 2 := by omega
  have hboth : ∃ E0 E1 : Finset V, E0.card + E1.card ≤ Δ - 1 ∧
      IsConnectedSet G (insert u E0) ∧ IsConnectedSet G (insert u E1) ∧
      (∀ v ∈ C0, ∃ d ∈ insert u E0, v = d ∨ G.Adj v d) ∧
      (∀ v ∈ C1, ∃ d ∈ insert u E1, v = d ∨ G.Adj v d) := by
    have ha0b : a0 ≤ Δ - 2 := by omega
    have ha1b : a1 ≤ Δ - 2 := by omega
    rcases k1_u_cheap_side_s10 G z u hs hΔ5 hΔ_sub1 hI7b hrest C0 C1 hz0 hz1 hu0 hu1
      (by omega) (by omega) ha_sum hC0_nbr hC1_nbr hU0_ne hU1_ne hd_sum with
      ⟨E0, hE0c, hE0conn, hE0dom⟩ | ⟨E1, hE1c, hE1conn, hE1dom⟩
    · have ha1hi : a1 ≤ s - 5 := by
        by_cases hle : Δ ≤ s - 4
        · omega
        · have hm := hmid (by omega); omega
      obtain ⟨E1, hE1c, hE1conn, hE1dom⟩ :=
        k1_u_side_cover_one_s10 G z u hs ha1hi hrest C1 hz1 hu1 (by omega) hC1_nbr hU1_ne
      exact ⟨E0, E1, by omega, hE0conn, hE1conn, hE0dom, hE1dom⟩
    · have ha0hi : a0 ≤ s - 5 := by
        by_cases hle : Δ ≤ s - 4
        · omega
        · have hm := hmid (by omega); omega
      obtain ⟨E0, hE0c, hE0conn, hE0dom⟩ :=
        k1_u_side_cover_one_s10 G z u hs ha0hi hrest C0 hz0 hu0 (by omega) hC0_nbr hU0_ne
      exact ⟨E0, E1, by omega, hE0conn, hE1conn, hE0dom, hE1dom⟩
  obtain ⟨E0, E1, hEc, hE0conn, hE1conn, hE0dom, hE1dom⟩ := hboth
  let D : Finset V := insert u E0 ∪ insert u E1
  have hDc : D.card = (insert u E0 ∪ insert u E1).card := rfl
  have hD_card : D.card ≤ Δ := by
    have h1 : D = insert u (E0 ∪ E1) := by ext x; simp [D]
    rw [h1]; have h2 := card_insert_le u (E0 ∪ E1); have h3 := card_union_le E0 E1; omega
  have hD_conn : IsConnectedSet G D := by
    refine ⟨⟨u, mem_union_left _ (mem_insert_self u E0)⟩, ?_⟩
    have hreach : ∀ x ∈ D, ReachIn G D x u := by
      intro x hx
      rcases mem_union.mp hx with h0 | h1
      · obtain ⟨p, hp⟩ := hE0conn.2 x h0 u (mem_insert_self u E0)
        exact ⟨p, fun w hw => mem_union_left _ (hp w hw)⟩
      · obtain ⟨p, hp⟩ := hE1conn.2 x h1 u (mem_insert_self u E1)
        exact ⟨p, fun w hw => mem_union_right _ (hp w hw)⟩
    intro x hx y hy; exact rIn_trans G D (hreach x hx) (rIn_symm G D (hreach y hy))
  have hD_dom : IsDomSet G D := by
    intro v
    rcases hpart' v with hzz | huu | hv0 | hv1
    · rw [hzz]
      exact ⟨u, mem_union_left _ (mem_insert_self u E0), mem_insert_of_mem ((G.mem_neighborFinset z u).mpr hadj_zu)⟩
    · rw [huu]
      exact ⟨u, mem_union_left _ (mem_insert_self u E0), mem_insert_self u _⟩
    · obtain ⟨d, hd, h⟩ := hE0dom v hv0
      rcases h with hv9 | hadj
      · rw [hv9]
        exact ⟨d, mem_union_left _ hd, mem_insert_self d _⟩
      · exact ⟨d, mem_union_left _ hd, mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hadj)⟩
    · obtain ⟨d, hd, h⟩ := hE1dom v hv1
      rcases h with hv10 | hadj
      · rw [hv10]
        exact ⟨d, mem_union_right _ hd, mem_insert_self d _⟩
      · exact ⟨d, mem_union_right _ hd, mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hadj)⟩
  have hls := ls_ge_of_cds G D hD_conn hD_dom
  exact le_trans (by exact_mod_cast (show 2 * s ≤ Fintype.card V - D.card by omega)) hls

lemma delZ_k1_close_s10 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s Δ : ℕ}
    (hs : 10 ≤ s) (hΔ5 : 5 ≤ Δ) (hΔ_sub1 : Δ ≤ s - 1)
    (hI6ineq : ∀ a1 a2, a1 + a2 = Δ - 2 → (s - 3 ≤ Δ → 2 ≤ a1 ∧ 2 ≤ a2) →
      (a1 + 1) * (a1 - 1) / (s - 2) + (a2 + 1) * (a2 - 1) / (s - 1) ≤ Δ - 4)
    (hI7b : ∀ a1 d1, 4 ≤ a1 → a1 ≤ Δ - 5 → s - 1 ≤ 2 * d1 → d1 ≤ s + a1 →
      (s + a1 - d1) * ((a1 - 1) * (a1 - 2) * (a1 - 3)) < (a1 - 2) * (d1 * (d1 - 1) * (d1 - 2)))
    (hExtr : s - 3 ≤ Δ → ∀ (u : V), u ≠ z → ∀ C0 C1 : Finset V,
      C0.Nonempty → C1.Nonempty → (C0.card ≤ s + 1 ∨ C1.card ≤ s + 1) →
      z ∉ C0 → z ∉ C1 → u ∉ C0 → u ∉ C1 → Disjoint C0 C1 →
      (∀ v : V, v = z ∨ v = u ∨ v ∈ C0 ∨ v ∈ C1) →
      (∀ x ∈ C0, ∀ y ∈ C1, ¬ G.Adj x y) → (2 * s : ℝ) ≤ Ls G)
    (hn : Fintype.card V = 2 * s + Δ)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hLs : Ls G < 2 * (s : ℝ))
    (S : Finset V) (hzS : z ∉ S) (hScard : S.card = 1)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 2)
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    IsTraceable G := by
  classical
  have hcap : Δ ≤ s - 1 := hΔ_sub1
  obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hScard
  have huz : u ≠ z := fun h => hzS (h ▸ mem_singleton_self u)
  let C0 : Finset V := Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ ({u} : Finset V), f ⟨w, h⟩ = 0)
  let C1 : Finset V := Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ ({u} : Finset V), f ⟨w, h⟩ = 1)
  have hz0 : z ∉ C0 := fun h => by simp only [C0, mem_filter] at h; exact h.2.choose.1 rfl
  have hz1 : z ∉ C1 := fun h => by simp only [C1, mem_filter] at h; exact h.2.choose.1 rfl
  have hu0 : u ∉ C0 := fun h => by simp only [C0, mem_filter] at h; exact h.2.choose.2 (mem_singleton_self u)
  have hu1 : u ∉ C1 := fun h => by simp only [C1, mem_filter] at h; exact h.2.choose.2 (mem_singleton_self u)
  have hdisj : Disjoint C0 C1 := by
    rw [Finset.disjoint_left]; intro w h0 h1
    simp only [C0, C1, mem_filter, mem_univ, true_and] at h0 h1
    exact absurd (h0.choose_spec.symm.trans h1.choose_spec) (by decide)
  have hpart : ∀ v : V, v = z ∨ v = u ∨ v ∈ C0 ∨ v ∈ C1 := by
    intro v
    by_cases hvz : v = z
    · exact Or.inl hvz
    · by_cases hvu : v = u
      · exact Or.inr (Or.inl hvu)
      · have hvn : v ∉ ({u} : Finset V) := fun h => hvu (mem_singleton.mp h)
        have hv2 : (f ⟨v, hvz, hvn⟩).val = 0 ∨ (f ⟨v, hvz, hvn⟩).val = 1 := by
          have := (f ⟨v, hvz, hvn⟩).isLt; omega
        rcases hv2 with h0 | h1
        · exact Or.inr (Or.inr (Or.inl (mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvn⟩,
            show f ⟨v, hvz, hvn⟩ = 0 from Fin.ext h0⟩)))
        · exact Or.inr (Or.inr (Or.inr (mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvn⟩,
            show f ⟨v, hvz, hvn⟩ = 1 from Fin.ext h1⟩)))
  have hno01 : ∀ a ∈ C0, ∀ b ∈ C1, ¬ G.Adj a b := by
    intro a ha b hb hadj
    simp only [C0, C1, mem_filter, mem_univ, true_and] at ha hb
    obtain ⟨ha', e0⟩ := ha; obtain ⟨hb', e1⟩ := hb
    exact absurd (e0.symm.trans ((hno ⟨a, ha'⟩ ⟨b, hb'⟩ hadj).trans e1)) (by decide)
  have hcard_sum : C0.card + C1.card + 2 = Fintype.card V := by
    have hun : insert z (insert u (C0 ∪ C1)) = Finset.univ := by
      ext v; simp only [mem_insert, mem_union, mem_univ, iff_true]; exact hpart v
    have h := congrArg Finset.card hun
    rw [card_insert_of_notMem (by simp [huz.symm, hz0, hz1]),
        card_insert_of_notMem (by simp [hu0, hu1]),
        card_union_of_disjoint hdisj, card_univ] at h
    omega
  have hC0_min : ∀ v ∈ C0, s - 2 ≤ (G.neighborFinset v ∩ C0).card := by
    intro v hv
    have hsub : G.neighborFinset v ⊆ insert z (insert u (G.neighborFinset v ∩ C0)) := fun y hy => by
      have hadj : G.Adj v y := (G.mem_neighborFinset v y).mp hy
      rcases hpart y with hzz | huu | hy0 | hy1
      · rw [hzz] at hadj ⊢
        exact mem_insert_self z _
      · rw [huu] at hadj ⊢
        exact mem_insert_of_mem (mem_insert_self u _)
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr ⟨hy, hy0⟩))
      · exact absurd hadj (hno01 v hv y hy1)
    have h1 := card_le_card hsub
    have h2 := card_insert_le z (insert u (G.neighborFinset v ∩ C0))
    have h3 := card_insert_le u (G.neighborFinset v ∩ C0)
    have hdeg := hrest v (fun h => hz0 (h ▸ hv))
    rw [← G.card_neighborFinset_eq_degree] at hdeg
    omega
  have hC1_min : ∀ v ∈ C1, s - 2 ≤ (G.neighborFinset v ∩ C1).card := by
    intro v hv
    have hsub : G.neighborFinset v ⊆ insert z (insert u (G.neighborFinset v ∩ C1)) := fun y hy => by
      have hadj : G.Adj v y := (G.mem_neighborFinset v y).mp hy
      rcases hpart y with hzz | huu | hy0 | hy1
      · rw [hzz] at hadj ⊢
        exact mem_insert_self z _
      · rw [huu] at hadj ⊢
        exact mem_insert_of_mem (mem_insert_self u _)
      · exact absurd hadj.symm (hno01 y hy0 v hv)
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr ⟨hy, hy1⟩))
    have h1 := card_le_card hsub
    have h2 := card_insert_le z (insert u (G.neighborFinset v ∩ C1))
    have h3 := card_insert_le u (G.neighborFinset v ∩ C1)
    have hdeg := hrest v (fun h => hz1 (h ▸ hv))
    rw [← G.card_neighborFinset_eq_degree] at hdeg
    omega
  have hC0_ge : s - 1 ≤ C0.card := by
    obtain ⟨w, hw⟩ := hf 0
    have hwC0 : w.1 ∈ C0 := mem_filter.mpr ⟨mem_univ w.1, w.2, hw⟩
    have hsub : G.neighborFinset w.1 ∩ C0 ⊆ C0.erase w.1 := fun y hy =>
      mem_erase.mpr ⟨((G.mem_neighborFinset w.1 y).mp (mem_inter.mp hy).1).ne.symm, (mem_inter.mp hy).2⟩
    have h1 := card_le_card hsub; rw [card_erase_of_mem hwC0] at h1
    have := hC0_min w.1 hwC0; omega
  have hC1_ge : s - 1 ≤ C1.card := by
    obtain ⟨w, hw⟩ := hf 1
    have hwC1 : w.1 ∈ C1 := mem_filter.mpr ⟨mem_univ w.1, w.2, hw⟩
    have hsub : G.neighborFinset w.1 ∩ C1 ⊆ C1.erase w.1 := fun y hy =>
      mem_erase.mpr ⟨((G.mem_neighborFinset w.1 y).mp (mem_inter.mp hy).1).ne.symm, (mem_inter.mp hy).2⟩
    have h1 := card_le_card hsub; rw [card_erase_of_mem hwC1] at h1
    have := hC1_min w.1 hwC1; omega
  by_cases hextr : s - 3 ≤ Δ ∧ (C0.card ≤ s + 1 ∨ C1.card ≤ s + 1)
  · exfalso
    have hC0ne : C0.Nonempty := card_pos.mp (by omega)
    have hC1ne : C1.Nonempty := card_pos.mp (by omega)
    have hls := hExtr hextr.1 u huz C0 C1 hC0ne hC1ne hextr.2 hz0 hz1 hu0 hu1 hdisj hpart hno01
    linarith
  have hmid_C : s - 3 ≤ Δ → s + 2 ≤ C0.card ∧ s + 2 ≤ C1.card := fun hΔ3 => by
    push Not at hextr; have := hextr hΔ3; omega
  have hC0_ore_ub : C0.card ≤ 2 * s - 5 := by
    by_cases hΔ4 : Δ ≤ s - 4
    · omega
    · have := hmid_C (by omega); omega
  have hC1_ore_ub : C1.card ≤ 2 * s - 5 := by
    by_cases hΔ4 : Δ ≤ s - 4
    · omega
    · have := hmid_C (by omega); omega
  have hHC0 : ∀ a ∈ C0, ∀ b ∈ C0, a ≠ b →
      ∃ P : PathVec G (C0.card - 1), P.f 0 = a ∧ P.f (Fin.last _) = b ∧ ∀ i, P.f i ∈ C0 :=
    fun a ha b hb hab => hamPath_in_finset_of_ore G C0 (by omega)
      (fun x hx y hy _ _ => by have := hC0_min x hx; have := hC0_min y hy; omega) ha hb hab
  have hHC1 : ∀ a ∈ C1, ∀ b ∈ C1, a ≠ b →
      ∃ P : PathVec G (C1.card - 1), P.f 0 = a ∧ P.f (Fin.last _) = b ∧ ∀ i, P.f i ∈ C1 :=
    fun a ha b hb hab => hamPath_in_finset_of_ore G C1 (by omega)
      (fun x hx y hy _ _ => by have := hC1_min x hx; have := hC1_min y hy; omega) ha hb hab
  let U0 := G.neighborFinset u ∩ C0
  let U1 := G.neighborFinset u ∩ C1
  have hU0card : U0.card = (G.neighborFinset u ∩ C0).card := rfl
  have hU1card : U1.card = (G.neighborFinset u ∩ C1).card := rfl
  have hu_sum : s - 1 ≤ U0.card + U1.card := by
    have hsub : G.neighborFinset u ⊆ insert z (U0 ∪ U1) := fun y hy => by
      have hadj : G.Adj u y := (G.mem_neighborFinset u y).mp hy
      rcases hpart y with hzz | huu | hy0 | hy1
      · rw [hzz] at hadj ⊢
        exact mem_insert_self z _
      · rw [huu] at hadj ⊢
        exact absurd hadj (G.irrefl)
      · exact mem_insert_of_mem (mem_union_left _ (mem_inter.mpr ⟨hy, hy0⟩))
      · exact mem_insert_of_mem (mem_union_right _ (mem_inter.mpr ⟨hy, hy1⟩))
    have h1 := card_le_card hsub
    have h2 := card_insert_le z (U0 ∪ U1)
    have h3 := card_union_le U0 U1
    have hdeg := hrest u huz; rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  -- adapted `hpart` arguments for the new (≠-premise) signature
  have hpart01 : ∀ v : V, v ≠ z → v ≠ u → v ∈ C0 ∨ v ∈ C1 := by
    intro v hvz hvu
    rcases hpart v with h | h | h | h
    · exact absurd h hvz
    · exact absurd h hvu
    · exact Or.inl h
    · exact Or.inr h
  have hpart10 : ∀ v : V, v ≠ z → v ≠ u → v ∈ C1 ∨ v ∈ C0 := by
    intro v hvz hvu
    rcases hpart v with h | h | h | h
    · exact absurd h hvz
    · exact absurd h hvu
    · exact Or.inr h
    · exact Or.inl h
  by_cases hU0_e : U0 = ∅
  · exact k1_traceable_of_u_empty G hConn z u huz C0 C1 (by omega) (by omega) hdisj hz0 hz1 hu0 hu1
      hcard_sum hno01 hHC0 hHC1 hU0_e (by rw [hU0_e, card_empty] at hu_sum; omega)
  · by_cases hU1_e : U1 = ∅
    · exact k1_traceable_of_u_empty G hConn z u huz C1 C0 (by omega) (by omega) hdisj.symm hz1 hz0 hu1 hu0
        (by omega) (fun a ha b hb h => hno01 b hb a ha h.symm) hHC1 hHC0 hU1_e
        (by rw [hU1_e, card_empty] at hu_sum; omega)
    · have hU0_ne : U0.Nonempty := nonempty_iff_ne_empty.mpr hU0_e
      have hU1_ne : U1.Nonempty := nonempty_iff_ne_empty.mpr hU1_e
      have hglue_diff : ∀ (Ca Cb : Finset V), 3 ≤ Ca.card → 3 ≤ Cb.card → Disjoint Ca Cb →
          z ∉ Ca → z ∉ Cb → u ∉ Ca → u ∉ Cb → Ca.card + Cb.card + 2 = Fintype.card V →
          (∀ a ∈ Ca, ∀ b ∈ Ca, a ≠ b →
            ∃ P : PathVec G (Ca.card - 1), P.f 0 = a ∧ P.f (Fin.last _) = b ∧ ∀ i, P.f i ∈ Ca) →
          (∀ a ∈ Cb, ∀ b ∈ Cb, a ≠ b →
            ∃ P : PathVec G (Cb.card - 1), P.f 0 = a ∧ P.f (Fin.last _) = b ∧ ∀ i, P.f i ∈ Cb) →
          (G.neighborFinset u ∩ Cb).Nonempty →
          (∃ za ∈ Ca, ∃ ua ∈ Ca, za ≠ ua ∧ G.Adj z za ∧ G.Adj u ua) → IsTraceable G := by
        intro Ca Cb hCa3 hCb3 hdj hza hzb hua hub hcs hHCa hHCb hUb ⟨za, hzaC, ua, huaC, hne, hadj_z, hadj_u⟩
        obtain ⟨ub, hub'⟩ := hUb
        have hubC : ub ∈ Cb := (mem_inter.mp hub').2
        have hadj_ub : G.Adj u ub := (G.mem_neighborFinset u ub).mp (mem_inter.mp hub').1
        obtain ⟨bb, hbb⟩ := card_pos.mp (by rw [card_erase_of_mem hubC]; omega : 0 < (Cb.erase ub).card)
        obtain ⟨Pa, hPa0, hPal, hPaC⟩ := hHCa za hzaC ua huaC hne
        obtain ⟨Pb, hPb0, _, hPbC⟩ := hHCb ub hubC bb (mem_erase.mp hbb).2 (mem_erase.mp hbb).1.symm
        let Qa := Pa.consHead z (fun i h => hza (h ▸ hPaC i)) (hPa0 ▸ hadj_z)
        let Qb := Pb.consHead u (fun i h => hub (h ▸ hPbC i)) (hPb0 ▸ hadj_ub)
        have hQal : Qa.f (Fin.last _) = ua := by
          dsimp only [Qa, PathVec.consHead]
          have hnz : ¬ ((Fin.last (Ca.card - 1 + 1)).1 = 0) := by simp
          simp only [hnz, ↓reduceDIte]
          convert hPal using 2; exact Fin.ext (by simp)
        have hQb0 : Qb.f 0 = u := by simp [Qb, PathVec.consHead]
        have hQdisj : ∀ i j, Qa.f i ≠ Qb.f j := by
          intro i j; dsimp only [Qa, Qb, PathVec.consHead]
          split_ifs with h1 h2 h2
          · exact huz.symm
          · exact fun h => hzb (h ▸ hPbC _)
          · exact fun h => hua (h ▸ hPaC _)
          · exact fun h => (Finset.disjoint_left.mp hdj) (hPaC _) (h ▸ hPbC _)
        let Q := Qa.appendEdge Qb hQdisj (by rw [hQal, hQb0]; exact hadj_u.symm)
        exact isTraceable_of_pathVec_card G Q (by omega)
      have hglue_zu : ∀ (Ca Cb : Finset V), 3 ≤ Ca.card → 3 ≤ Cb.card → Disjoint Ca Cb →
          z ∉ Ca → z ∉ Cb → u ∉ Ca → u ∉ Cb → Ca.card + Cb.card + 2 = Fintype.card V →
          (∀ a ∈ Ca, ∀ b ∈ Ca, a ≠ b →
            ∃ P : PathVec G (Ca.card - 1), P.f 0 = a ∧ P.f (Fin.last _) = b ∧ ∀ i, P.f i ∈ Ca) →
          (∀ a ∈ Cb, ∀ b ∈ Cb, a ≠ b →
            ∃ P : PathVec G (Cb.card - 1), P.f 0 = a ∧ P.f (Fin.last _) = b ∧ ∀ i, P.f i ∈ Cb) →
          (G.neighborFinset u ∩ Cb).Nonempty →
          (∃ za ∈ Ca, G.Adj z za) → G.Adj z u → IsTraceable G := by
        intro Ca Cb hCa3 hCb3 hdj hza hzb hua hub hcs hHCa hHCb hUb ⟨za, hzaC, hadj_z⟩ hadj_zu
        obtain ⟨aa, haa⟩ := card_pos.mp (by rw [card_erase_of_mem hzaC]; omega : 0 < (Ca.erase za).card)
        obtain ⟨ub, hub'⟩ := hUb
        have hubC : ub ∈ Cb := (mem_inter.mp hub').2
        have hadj_ub : G.Adj u ub := (G.mem_neighborFinset u ub).mp (mem_inter.mp hub').1
        obtain ⟨bb, hbb⟩ := card_pos.mp (by rw [card_erase_of_mem hubC]; omega : 0 < (Cb.erase ub).card)
        obtain ⟨Pa, _, hPal, hPaC⟩ := hHCa aa (mem_erase.mp haa).2 za hzaC (mem_erase.mp haa).1
        obtain ⟨Pb, hPb0, _, hPbC⟩ := hHCb ub hubC bb (mem_erase.mp hbb).2 (mem_erase.mp hbb).1.symm
        let Qa := Pa.snocTail z (fun i h => hza (h ▸ hPaC i)) (hPal ▸ hadj_z.symm)
        let Qb := Pb.consHead u (fun i h => hub (h ▸ hPbC i)) (hPb0 ▸ hadj_ub)
        have hQal : Qa.f (Fin.last _) = z := by simp [Qa, PathVec.snocTail]
        have hQb0 : Qb.f 0 = u := by simp [Qb, PathVec.consHead]
        have hQdisj : ∀ i j, Qa.f i ≠ Qb.f j := by
          intro i j; dsimp only [Qa, Qb, PathVec.snocTail, PathVec.consHead]
          split_ifs with h1 h2 h2
          · exact fun h => hua (h ▸ hPaC _)
          · exact fun h => (Finset.disjoint_left.mp hdj) (hPaC _) (h ▸ hPbC _)
          · exact huz.symm
          · exact fun h => hzb (h ▸ hPbC _)
        let Q := Qa.appendEdge Qb hQdisj (by rw [hQal, hQb0]; exact hadj_zu)
        exact isTraceable_of_pathVec_card G Q (by omega)
      by_cases h0d : ∃ z0 ∈ C0, ∃ u0 ∈ C0, z0 ≠ u0 ∧ G.Adj z z0 ∧ G.Adj u u0
      · exact hglue_diff C0 C1 (by omega) (by omega) hdisj hz0 hz1 hu0 hu1 hcard_sum hHC0 hHC1 hU1_ne h0d
      · by_cases h1d : ∃ z1 ∈ C1, ∃ u1 ∈ C1, z1 ≠ u1 ∧ G.Adj z z1 ∧ G.Adj u u1
        · exact hglue_diff C1 C0 (by omega) (by omega) hdisj.symm hz1 hz0 hu1 hu0 (by omega) hHC1 hHC0 hU0_ne h1d
        · by_cases hzC0 : ∃ z0 ∈ C0, G.Adj z z0
          · by_cases hzu : G.Adj z u
            · exact hglue_zu C0 C1 (by omega) (by omega) hdisj hz0 hz1 hu0 hu1 hcard_sum hHC0 hHC1 hU1_ne hzC0 hzu
            · obtain ⟨z0, hz0C, hadj_zz0⟩ := hzC0
              push Not at h0d h1d
              have hU0_eq : ∀ w ∈ C0, G.Adj u w → w = z0 := fun w hw haw => by
                by_contra hne; exact h0d z0 hz0C w hw (Ne.symm hne) hadj_zz0 haw
              obtain ⟨u0, hu0'⟩ := hU0_ne
              have hu0_eq : u0 = z0 := hU0_eq u0 (mem_inter.mp hu0').2 ((G.mem_neighborFinset u u0).mp (mem_inter.mp hu0').1)
              have hadj_uz0 : G.Adj u z0 := hu0_eq ▸ (G.mem_neighborFinset u u0).mp (mem_inter.mp hu0').1
              have hZ0_eq : ∀ w ∈ C0, G.Adj z w → w = z0 := fun w hw haw => by
                by_contra hne; exact h0d w hw z0 hz0C hne haw hadj_uz0
              have hU0_card1 : U0.card = 1 := by
                have heq : U0 = {z0} := by
                  ext w; simp only [U0, mem_inter, G.mem_neighborFinset, mem_singleton]
                  exact ⟨fun ⟨haw, hw0⟩ => hU0_eq w hw0 haw, fun h => h ▸ ⟨hadj_uz0, hz0C⟩⟩
                rw [heq, card_singleton]
              have hZ1_empty : ∀ w ∈ C1, ¬ G.Adj z w := fun w hw haw => by
                have hpos : 0 < (U1.erase w).card := by
                  by_cases hm : w ∈ U1
                  · rw [card_erase_of_mem hm]; omega
                  · rw [erase_eq_of_notMem hm]; omega
                obtain ⟨u1, hu1'⟩ := card_pos.mp hpos
                exact h1d w hw u1 (mem_inter.mp (mem_erase.mp hu1').2).2 (mem_erase.mp hu1').1.symm
                  haw ((G.mem_neighborFinset u u1).mp (mem_inter.mp (mem_erase.mp hu1').2).1)
              have hls := k1_cds_single_cut_s10 G z u z0 hs hΔ5 hΔ_sub1 hI6ineq hn hrest C0 C1 hz0 hz1 hu0 hu1 huz
                (fun h => (hmid_C h).1) (fun h => (hmid_C h).2) hdisj
                hpart01 (by omega) hno01 hz0C hadj_zz0 hadj_uz0 hZ0_eq hU0_eq hZ1_empty hzu
              linarith
          · by_cases hzC1 : ∃ z1 ∈ C1, G.Adj z z1
            · by_cases hzu : G.Adj z u
              · exact hglue_zu C1 C0 (by omega) (by omega) hdisj.symm hz1 hz0 hu1 hu0 (by omega) hHC1 hHC0 hU0_ne hzC1 hzu
              · obtain ⟨z1, hz1C, hadj_zz1⟩ := hzC1
                push Not at h0d h1d hzC0
                have hU1_eq : ∀ w ∈ C1, G.Adj u w → w = z1 := fun w hw haw => by
                  by_contra hne; exact h1d z1 hz1C w hw (Ne.symm hne) hadj_zz1 haw
                obtain ⟨u1, hu1'⟩ := hU1_ne
                have hu1_eq : u1 = z1 := hU1_eq u1 (mem_inter.mp hu1').2 ((G.mem_neighborFinset u u1).mp (mem_inter.mp hu1').1)
                have hadj_uz1 : G.Adj u z1 := hu1_eq ▸ (G.mem_neighborFinset u u1).mp (mem_inter.mp hu1').1
                have hZ1_eq : ∀ w ∈ C1, G.Adj z w → w = z1 := fun w hw haw => by
                  by_contra hne; exact h1d w hw z1 hz1C hne haw hadj_uz1
                have hls := k1_cds_single_cut_s10 G z u z1 hs hΔ5 hΔ_sub1 hI6ineq hn hrest C1 C0 hz1 hz0 hu1 hu0 huz
                  (fun h => (hmid_C h).2) (fun h => (hmid_C h).1) hdisj.symm
                  hpart10 (by omega) (fun a ha b hb h => hno01 b hb a ha h.symm) hz1C hadj_zz1 hadj_uz1
                  hZ1_eq hU1_eq hzC0 hzu
                linarith
            · push Not at hzC0 hzC1
              have hadj_zu : G.Adj z u := by
                obtain ⟨p⟩ := hConn z u
                cases p with
                | nil => exact absurd rfl huz.symm
                | cons hzw _ =>
                  rcases hpart _ with hzz | huu | hw0 | hw1
                  · exact absurd (hzz ▸ hzw) (G.irrefl)
                  · exact huu ▸ hzw
                  · exact absurd hzw (hzC0 _ hw0)
                  · exact absurd hzw (hzC1 _ hw1)
              have hls := k1_cds_u_cut_s10 G z u hs hΔ5 hΔ_sub1 hI7b hn hrest C0 C1 hz0 hz1 hu0 hu1 huz
                hpart01 (by omega) hno01 hU0_ne hU1_ne hzC0 hzC1 hadj_zu hmid_C
              linarith

end WOWII190
