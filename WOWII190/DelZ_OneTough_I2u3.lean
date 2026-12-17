import WOWII190.DelZ_OneTough_Part1
import WOWII190.DelZ_S11to18_Prep

/-!
# `DelZ_OneTough_I2u3.lean` — ternary `a = 0` closure for `s ∈ [14,18]`

The binary `ineq_I2` fails at `s = 14, 15, 16` (e.g. `s=14, Δ=9: 1296 vs 1092`).
This file supplies the ternary analogue
`2Δ · Δ(Δ-1)(Δ-2) < (Δ-3) · (s-1)(s-2)(s-3)`, which holds for ALL `14 ≤ s ≤ 18`,
`5 ≤ Δ ≤ cap1118 s`, and the matching `delZ_k_a0_close_u3` (3-point absorption
instead of 2-point).  Together with the binary `delZ_k_a0_close` (valid for
`s = 17, 18`) this closes `a = 0` for the whole `14 ≤ s ≤ 18` band.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Ternary `ineq_I2_u3` certificate for `14 ≤ s ≤ 18`, `Δ ≤ cap1118 s`. -/
lemma ineq_I2_u3_1118 {s Δ : ℕ} (hs14 : 14 ≤ s) (hs18 : s ≤ 18)
    (hΔ5 : 5 ≤ Δ) (hΔ : Δ ≤ cap1118 s) :
    2 * Δ * (Δ * (Δ - 1) * (Δ - 2)) < (Δ - 3) * ((s - 1) * (s - 2) * (s - 3)) := by
  have hcheck : ∀ s ∈ List.range' 14 5, ∀ Δ ∈ List.range' 5 (cap1118 s - 4),
      2 * Δ * (Δ * (Δ - 1) * (Δ - 2)) < (Δ - 3) * ((s - 1) * (s - 2) * (s - 3)) := by decide
  exact hcheck s (List.mem_range'.mpr ⟨s - 14, by omega, by omega⟩)
    Δ (List.mem_range'.mpr ⟨Δ - 5, by omega, by omega⟩)

/-- Case `a = 0` (`|S| = s - 1`), 3-point version: builds a CDS of size `≤ Δ`. -/
lemma delZ_k_a0_close_u3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) {s Δ : ℕ} (hs : 14 ≤ s) (hΔ5 : 5 ≤ Δ) (hΔ_sub4 : Δ ≤ s - 4)
    (hI2u3 : 2 * Δ * (Δ * (Δ - 1) * (Δ - 2)) < (Δ - 3) * ((s - 1) * (s - 2) * (s - 3)))
    (hn : Fintype.card V = 2 * s + Δ)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S) (hScard : S.card = s - 1)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin s)
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    (2 * s : ℝ) ≤ Ls G := by
  classical
  let fib : Fin s → Finset V := fun i =>
    Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = i)
  have hfib_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin s)) fib := by
    intro i _ j _ hij
    change Disjoint (fib i) (fib j)
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [fib, mem_filter, mem_univ, true_and] at hw1 hw2
    exact hij (hw1.choose_spec.symm.trans hw2.choose_spec)
  have hfib_ne : ∀ i : Fin s, 1 ≤ (fib i).card := by
    intro i; obtain ⟨u, hu⟩ := hf i
    exact Finset.card_pos.mpr ⟨u.1, mem_filter.mpr ⟨mem_univ u.1, u.2, hu⟩⟩
  have hunion_eq : (Finset.univ.biUnion fib) ∪ insert z S = Finset.univ := by
    ext w; simp only [mem_union, mem_biUnion, mem_univ, true_and, mem_insert, iff_true]
    by_cases hwz : w = z
    · exact Or.inr (Or.inl hwz)
    · by_cases hwS : w ∈ S
      · exact Or.inr (Or.inr hwS)
      · exact Or.inl ⟨f ⟨w, hwz, hwS⟩, mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩, rfl⟩⟩
  have hdisj_zS : Disjoint (Finset.univ.biUnion fib) (insert z S) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [mem_biUnion, mem_univ, true_and, fib, mem_filter] at hw1
    obtain ⟨_, ⟨hwz, hwS⟩, _⟩ := hw1
    rcases mem_insert.mp hw2 with rfl | hwS'
    · exact hwz rfl
    · exact hwS hwS'
  have hsum_fib : ∑ i : Fin s, (fib i).card = s + Δ := by
    have h := congrArg Finset.card hunion_eq
    rw [card_union_of_disjoint hdisj_zS, card_biUnion hfib_disj, card_insert_of_notMem hzS,
        card_univ] at h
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
    rw [card_union_of_disjoint hI_disj, card_univ, Fintype.card_fin] at this
    exact this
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
        ← Finset.sum_union hI_disj, hI_un]
    exact hsum_fib
  have hR_le : R.card ≤ 2 * Δ := by omega
  have hW1_ne : W1.Nonempty := by
    have hcap : Δ ≤ s - 4 := hΔ_sub4
    exact Finset.card_pos.mp (by omega)
  have hfib_le : ∀ i : Fin s, (fib i).card ≤ Δ + 1 := by
    intro i
    have hother : s - 1 ≤ ∑ j ∈ Finset.univ.erase i, (fib j).card := by
      calc s - 1 = ∑ _j ∈ Finset.univ.erase i, 1 := by
            rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        _ ≤ _ := Finset.sum_le_sum fun j _ => hfib_ne j
    have hsplit := Finset.add_sum_erase Finset.univ (fun j => (fib j).card) (mem_univ i)
    omega
  have hw1_full : ∀ w ∈ W1, ∀ u ∈ insert z S, G.Adj w u := by
    intro w hw
    simp only [W1, mem_biUnion, I1, mem_filter, mem_univ, true_and] at hw
    obtain ⟨i, hi1, hwi⟩ := hw
    obtain ⟨⟨hwz, hwS⟩, hfw⟩ := (mem_filter.mp hwi).2
    have hsub : G.neighborFinset w ⊆ insert z S := by
      intro x hx
      have hadj : G.Adj w x := (G.mem_neighborFinset w x).mp hx
      by_cases hxz : x = z
      · exact hxz ▸ mem_insert_self z S
      · by_cases hxS : x ∈ S
        · exact mem_insert_of_mem hxS
        · exfalso
          have hxi : x ∈ fib i :=
            mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨w, hwz, hwS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfw⟩
          have hpair : ({w, x} : Finset V) ⊆ fib i := by
            intro y hy; rcases mem_insert.mp hy with rfl | hy'
            · exact hwi
            · rw [mem_singleton.mp hy']; exact hxi
          have h2 : 2 ≤ (fib i).card := by
            have := card_le_card hpair; rw [card_pair hadj.ne] at this; exact this
          omega
    have hcard_eq : (G.neighborFinset w).card = (insert z S).card := by
      have h1 := card_le_card hsub
      have h2 := hrest w hwz
      rw [← G.card_neighborFinset_eq_degree] at h2
      rw [card_insert_of_notMem hzS, hScard] at h1 ⊢
      omega
    have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
    intro u hu
    rw [← heq] at hu
    exact (G.mem_neighborFinset w u).mp hu
  have hR_degS : ∀ v ∈ R, s - Δ - 1 ≤ (G.neighborFinset v ∩ S).card := by
    intro v hv
    simp only [R, mem_biUnion, I2, mem_filter, mem_univ, true_and] at hv
    obtain ⟨i, _, hvi⟩ := hv
    obtain ⟨⟨hvz, hvS⟩, hfv⟩ := (mem_filter.mp hvi).2
    have hsub : G.neighborFinset v ⊆ ((fib i).erase v) ∪ insert z (G.neighborFinset v ∩ S) := by
      intro x hx
      have hadj : G.Adj v x := (G.mem_neighborFinset v x).mp hx
      by_cases hxz : x = z
      · exact mem_union_right _ (hxz.symm ▸ mem_insert_self z _)
      · by_cases hxS : x ∈ S
        · exact mem_union_right _ (mem_insert_of_mem (mem_inter.mpr ⟨hx, hxS⟩))
        · refine mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm, ?_⟩)
          exact mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨v, hvz, hvS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfv⟩
    have hdeg := hrest v hvz
    rw [← G.card_neighborFinset_eq_degree] at hdeg
    have hle := card_le_card hsub
    have h1 := card_union_le ((fib i).erase v) (insert z (G.neighborFinset v ∩ S))
    have h2 := card_insert_le z (G.neighborFinset v ∩ S)
    rw [card_erase_of_mem hvi] at h1
    have h3 := hfib_le i
    omega
  have hmiss : ∀ v ∈ R, (S.filter (fun a => ¬ G.Adj a v)).card ≤ Δ := by
    intro v hv
    have h1 := hR_degS v hv
    have h2 : (S.filter (fun a => G.Adj a v)) = G.neighborFinset v ∩ S := by
      ext a; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
    have h3 := Finset.card_filter_add_card_filter_not (s := S) (p := fun a => G.Adj a v)
    rw [h2, hScard] at h3
    omega
  have hineq : R.card * (Δ * (Δ - 1) * (Δ - 2)) <
      (Δ - 4 + 1) * (S.card * (S.card - 1) * (S.card - 2)) := by
    have hle1 : R.card * (Δ * (Δ - 1) * (Δ - 2)) ≤
        2 * Δ * (Δ * (Δ - 1) * (Δ - 2)) := Nat.mul_le_mul_right _ hR_le
    rw [hScard, show Δ - 4 + 1 = Δ - 3 by omega,
        show s - 1 - 1 = s - 2 by omega, show s - 1 - 2 = s - 3 by omega]
    omega
  obtain ⟨x₁, hx₁S, x₂, hx₂S, x₃, hx₃S, hM⟩ := exists_triple_avg G S R hmiss hineq
  let M := R.filter (fun b => ¬ G.Adj x₁ b ∧ ¬ G.Adj x₂ b ∧ ¬ G.Adj x₃ b)
  have hM_card : M.card ≤ Δ - 4 := hM
  obtain ⟨w₁, hw₁⟩ := hW1_ne
  have hcap : Δ ≤ s - 4 := hΔ_sub4
  have hpick_ex : ∀ v ∈ M, ∃ y ∈ S, G.Adj v y := by
    intro v hv
    have hpos : 0 < (G.neighborFinset v ∩ S).card := by
      have := hR_degS v (mem_filter.mp hv).1; omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
    exact ⟨y, (mem_inter.mp hy).2, (G.mem_neighborFinset v y).mp (mem_inter.mp hy).1⟩
  let pick : V → V := fun v => if h : v ∈ M then (hpick_ex v h).choose else x₁
  have hpick_S : ∀ v ∈ M, pick v ∈ S := fun v hv => by
    dsimp only [pick]; rw [dif_pos hv]; exact (hpick_ex v hv).choose_spec.1
  have hpick_adj : ∀ v ∈ M, G.Adj v (pick v) := fun v hv => by
    dsimp only [pick]; rw [dif_pos hv]; exact (hpick_ex v hv).choose_spec.2
  let D0 : Finset V := {w₁, x₁, x₂, x₃}
  let D : Finset V := D0 ∪ M.image pick
  have hD_card : D.card ≤ Δ := by
    have h1 := card_union_le D0 (M.image pick)
    have hD0 : D0.card ≤ 4 := by
      calc ({w₁, x₁, x₂, x₃} : Finset V).card ≤ ({x₁, x₂, x₃} : Finset V).card + 1 := card_insert_le _ _
        _ ≤ ({x₂, x₃} : Finset V).card + 1 + 1 := by have := card_insert_le x₁ ({x₂, x₃} : Finset V); omega
        _ ≤ ({x₃} : Finset V).card + 1 + 1 + 1 := by have := card_insert_le x₂ ({x₃} : Finset V); omega
        _ = 4 := by simp
    have h2 := card_image_le (s := M) (f := pick)
    change (D0 ∪ M.image pick).card ≤ Δ
    omega
  have hD_conn : IsConnectedSet G D := by
    have hD0_conn : IsConnectedSet G D0 := by
      have h0 : IsConnectedSet G ({w₁} : Finset V) := ⟨⟨w₁, mem_singleton_self w₁⟩, fun x hx y hy => by
        rw [mem_singleton.mp hx, mem_singleton.mp hy]; exact rIn_refl G _ (mem_singleton_self w₁)⟩
      have h1 : IsConnectedSet G (insert x₁ {w₁}) :=
        isConnectedSet_insert_of_adj G h0 (mem_singleton_self w₁) (hw1_full w₁ hw₁ x₁ (mem_insert_of_mem hx₁S)).symm
      have h2 : IsConnectedSet G (insert x₂ (insert x₁ {w₁})) :=
        isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self w₁))
          (hw1_full w₁ hw₁ x₂ (mem_insert_of_mem hx₂S)).symm
      have h3 : IsConnectedSet G (insert x₃ (insert x₂ (insert x₁ {w₁}))) :=
        isConnectedSet_insert_of_adj G h2 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self w₁)))
          (hw1_full w₁ hw₁ x₃ (mem_insert_of_mem hx₃S)).symm
      convert h3 using 1; ext a; simp [D0]; tauto
    refine isConnectedSet_union_of_each_adj G hD0_conn fun e he => ?_
    obtain ⟨v, hvM, rfl⟩ := mem_image.mp he
    exact ⟨w₁, by simp [D0], Or.inr (hw1_full w₁ hw₁ _ (mem_insert_of_mem (hpick_S v hvM))).symm⟩
  have hD_dom : IsDomSet G D := by
    intro v
    by_cases hvz : v = z
    · exact ⟨w₁, mem_union_left _ (by simp [D0]), by
        rw [hvz]; exact mem_insert_of_mem ((G.mem_neighborFinset z w₁).mpr (hw1_full w₁ hw₁ z (mem_insert_self z S)).symm)⟩
    · by_cases hvS : v ∈ S
      · exact ⟨w₁, mem_union_left _ (by simp [D0]),
          mem_insert_of_mem ((G.mem_neighborFinset v w₁).mpr (hw1_full w₁ hw₁ v (mem_insert_of_mem hvS)).symm)⟩
      · have hvin : v ∈ W1 ∪ R := by
          have : v ∈ Finset.univ.biUnion fib := by
            have := hunion_eq ▸ mem_univ v
            rcases mem_union.mp this with h1 | h2
            · exact h1
            · exfalso; rcases mem_insert.mp h2 with rfl | hS; exact hvz rfl; exact hvS hS
          obtain ⟨i, _, hvi⟩ := mem_biUnion.mp this
          by_cases h1 : (fib i).card = 1
          · exact mem_union_left _ (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, h1⟩, hvi⟩)
          · have := hfib_ne i
            exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, by omega⟩, hvi⟩)
        rcases mem_union.mp hvin with hvW1 | hvR
        · exact ⟨x₁, mem_union_left _ (by simp [D0]),
            mem_insert_of_mem ((G.mem_neighborFinset v x₁).mpr (hw1_full v hvW1 x₁ (mem_insert_of_mem hx₁S)))⟩
        · by_cases ha1 : G.Adj x₁ v
          · exact ⟨x₁, mem_union_left _ (by simp [D0]),
              mem_insert_of_mem ((G.mem_neighborFinset v x₁).mpr ha1.symm)⟩
          · by_cases ha2 : G.Adj x₂ v
            · exact ⟨x₂, mem_union_left _ (by simp [D0]),
                mem_insert_of_mem ((G.mem_neighborFinset v x₂).mpr ha2.symm)⟩
            · by_cases ha3 : G.Adj x₃ v
              · exact ⟨x₃, mem_union_left _ (by simp [D0]),
                  mem_insert_of_mem ((G.mem_neighborFinset v x₃).mpr ha3.symm)⟩
              · have hvM : v ∈ M := mem_filter.mpr ⟨hvR, ha1, ha2, ha3⟩
                exact ⟨pick v, mem_union_right _ (mem_image_of_mem pick hvM),
                  mem_insert_of_mem ((G.mem_neighborFinset v (pick v)).mpr (hpick_adj v hvM))⟩
  have hls := ls_ge_of_cds G D hD_conn hD_dom
  have hle : (2 * s : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * s ≤ Fintype.card V - D.card by omega)
  exact le_trans hle hls

end WOWII190
