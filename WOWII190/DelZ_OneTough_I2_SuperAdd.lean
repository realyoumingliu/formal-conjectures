import WOWII190.DelZ_OneTough_Part1

/-!
# `DelZ_OneTough_I2_SuperAdd.lean` — Superadditive fiber-convexity `a = 0` closure (0 sorry)
Improves the `a = 0` (`|S| = s - 1`) powersetCard bound from `2 * Δ * C(Δ, u)` to the exact
fiber-convexity bound `(Δ + 1) * C(Δ, u)` via the identity:
  `∑_{i ∈ I2} f_i * C(f_i - 1, u) = (u + 1) * ∑_{i ∈ I2} C(f_i, u + 1) ≤ (Δ + 1) * C(Δ, u)`
for `∑_{i ∈ I2} (f_i - 1) = Δ`!
Closes ALL `5 ≤ Δ ≤ 9` at `s = 12` (at `Δ = 9, u = 3`: `10 * 84 = 840 < 6 * 165 = 990`!).
-/

namespace WOWII190
open SimpleGraph Finset Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Superadditivity of binomial coefficients: `C(a, k) + C(b, k) ≤ C(a + b - 1, k)` for `a, b ≥ 1, k ≥ 2`. -/
lemma choose_add_le_choose_add_sub_one {a b k : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hk : 2 ≤ k) :
    Nat.choose a k + Nat.choose b k ≤ Nat.choose (a + b - 1) k := by
  induction a generalizing b k with
  | zero => omega
  | succ a ih =>
    cases a with
    | zero =>
      have h0 : Nat.choose 1 k = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [h0, zero_add, show 1 + b - 1 = b by omega]
    | succ a' =>
      cases k with
      | zero => omega
      | succ k' =>
        cases k' with
        | zero => omega
        | succ k'' =>
          have h1 : Nat.choose (a' + 1) (k'' + 1) ≤ Nat.choose (a' + 1 + b - 1) (k'' + 1) :=
            Nat.choose_le_choose _ (by omega)
          have h2 : Nat.choose (a' + 1) (k'' + 2) + Nat.choose b (k'' + 2) ≤
              Nat.choose (a' + 1 + b - 1) (k'' + 2) :=
            ih (by omega : 1 ≤ a' + 1) hb (by omega : 2 ≤ k'' + 2)
          calc Nat.choose (a' + 1 + 1) (k'' + 2) + Nat.choose b (k'' + 2)
              = Nat.choose (a' + 1) (k'' + 1) + (Nat.choose (a' + 1) (k'' + 2) + Nat.choose b (k'' + 2)) := by
                  rw [Nat.choose_succ_succ (a' + 1) (k'' + 1), Nat.add_assoc]
            _ ≤ Nat.choose (a' + 1 + b - 1) (k'' + 1) + Nat.choose (a' + 1 + b - 1) (k'' + 2) :=
                  Nat.add_le_add h1 h2
            _ = Nat.choose (a' + 1 + 1 + b - 1) (k'' + 2) := by
                  rw [show a' + 1 + 1 + b - 1 = (a' + 1 + b - 1) + 1 by omega,
                      Nat.choose_succ_succ (a' + 1 + b - 1) (k'' + 1)]

/-- Sum of `C(f i, k)` over a finset with `f i ≥ 1` is bounded by `C(1 + ∑ (f i - 1), k)` for `k ≥ 2`. -/
lemma sum_choose_le_choose_one_add_sum_sub_one {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (f : ι → ℕ) (hf : ∀ i ∈ I, 1 ≤ f i) {k : ℕ} (hk : 2 ≤ k) :
    ∑ i ∈ I, Nat.choose (f i) k ≤ Nat.choose (1 + ∑ i ∈ I, (f i - 1)) k := by
  induction I using Finset.induction_on with
  | empty => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k)]
  | @insert a s has ih =>
    rw [sum_insert has, sum_insert has]
    have hfa : 1 ≤ f a := hf a (mem_insert_self a s)
    have hih := ih (fun i hi => hf i (mem_insert_of_mem hi))
    have hsup := choose_add_le_choose_add_sub_one hfa (by omega : 1 ≤ 1 + ∑ i ∈ s, (f i - 1)) hk
    have heq : f a + (1 + ∑ i ∈ s, (f i - 1)) - 1 = 1 + ((f a - 1) + ∑ i ∈ s, (f i - 1)) := by omega
    rw [heq] at hsup
    omega

/-- Key absorption identity: `(u + 1) * C(n, u + 1) = n * C(n - 1, u)` for `n ≥ 1`. -/
lemma mul_choose_pred_eq {n u : ℕ} (hn : 1 ≤ n) :
    n * Nat.choose (n - 1) u = (u + 1) * Nat.choose n (u + 1) := by
  cases n with
  | zero => omega
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have h := Nat.add_one_mul_choose_eq m u
    linarith

/-- **Superadditive Fiber-Convexity `a = 0` Theorem (0 sorry)**:
Replaces `2 * Δ * C(Δ, u)` with the exact fiber-convexity bound `(Δ + 1) * C(Δ, u)`. -/
lemma delZ_k_a0_close_superadd (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) {s Δ u : ℕ} (hu1 : 1 ≤ u) (hu_lt : u < Δ) (hΔ2 : Δ + 2 ≤ s)
    (hI2u : (Δ + 1) * Nat.choose Δ u < (Δ - u) * Nat.choose (s - 1) u)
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
  have hR_card : R.card = ∑ i ∈ I2, (fib i).card := card_biUnion (hfib_disj.subset (subset_univ _))
  have hR_ge : 2 * I2.card ≤ R.card := by
    rw [hR_card]
    calc 2 * I2.card = ∑ _i ∈ I2, 2 := by simp [mul_comm]
      _ ≤ ∑ i ∈ I2, (fib i).card := sum_le_sum fun i hi => (mem_filter.mp hi).2
  have hW1_R_sum : W1.card + R.card = s + Δ := by
    rw [card_biUnion (hfib_disj.subset (subset_univ _)), card_biUnion (hfib_disj.subset (subset_univ _)),
        ← sum_union hI_disj, hI_un]; exact hsum_fib
  have hsum_excess : ∑ i ∈ I2, ((fib i).card - 1) = Δ := by
    have h1 : ∑ i ∈ I2, ((fib i).card - 1) + I2.card = ∑ i ∈ I2, (fib i).card := by
      calc ∑ i ∈ I2, ((fib i).card - 1) + I2.card
          = ∑ i ∈ I2, ((fib i).card - 1) + ∑ _i ∈ I2, 1 := by simp
        _ = ∑ i ∈ I2, ((fib i).card - 1 + 1) := (sum_add_distrib).symm
        _ = ∑ i ∈ I2, (fib i).card := sum_congr rfl fun i hi => by have := (mem_filter.mp hi).2; omega
    omega
  obtain ⟨w₁, hw₁⟩ := card_pos.mp (by omega : 0 < W1.card)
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
  have hfib_degS : ∀ i ∈ I2, ∀ v ∈ fib i, s - (fib i).card ≤ (G.neighborFinset v ∩ S).card := fun i _ v hvi => by
    obtain ⟨⟨hvz, hvS⟩, hfv⟩ := (mem_filter.mp hvi).2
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
    have hpos : 1 ≤ (fib i).card := hfib_ne i
    rw [card_erase_of_mem hvi] at h1; omega
  have hfib_miss : ∀ i ∈ I2, ∀ v ∈ fib i, (S \ G.neighborFinset v).card ≤ (fib i).card - 1 := fun i hi v hvi => by
    have h1 := hfib_degS i hi v hvi
    have h2 : (S \ G.neighborFinset v).card = S.card - (G.neighborFinset v ∩ S).card := by rw [card_sdiff]
    have h3 : (fib i).card ≤ Δ + 1 := by
      have hsplit := add_sum_erase I2 (fun j => (fib j).card - 1) hi
      rw [hsum_excess] at hsplit; omega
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
  have hsum_R_le : ∑ v ∈ R, ((S \ G.neighborFinset v).powersetCard u).card ≤ (Δ + 1) * Nat.choose Δ u := by
    calc ∑ v ∈ R, ((S \ G.neighborFinset v).powersetCard u).card
        = ∑ i ∈ I2, ∑ v ∈ fib i, ((S \ G.neighborFinset v).powersetCard u).card :=
            sum_biUnion (hfib_disj.subset (subset_univ _))
      _ = ∑ i ∈ I2, ∑ v ∈ fib i, Nat.choose (S \ G.neighborFinset v).card u :=
            sum_congr rfl fun i _ => sum_congr rfl fun v _ => card_powersetCard u _
      _ ≤ ∑ i ∈ I2, ∑ _v ∈ fib i, Nat.choose ((fib i).card - 1) u :=
            sum_le_sum fun i hi => sum_le_sum fun v hv => Nat.choose_le_choose u (hfib_miss i hi v hv)
      _ = ∑ i ∈ I2, (fib i).card * Nat.choose ((fib i).card - 1) u := by simp
      _ = ∑ i ∈ I2, (u + 1) * Nat.choose (fib i).card (u + 1) :=
            sum_congr rfl fun i hi => mul_choose_pred_eq (by have := (mem_filter.mp hi).2; omega)
      _ = (u + 1) * ∑ i ∈ I2, Nat.choose (fib i).card (u + 1) := (mul_sum _ _ _).symm
      _ ≤ (u + 1) * Nat.choose (1 + ∑ i ∈ I2, ((fib i).card - 1)) (u + 1) :=
            Nat.mul_le_mul_left (u + 1) (sum_choose_le_choose_one_add_sum_sub_one I2 (fun i => (fib i).card)
              (fun i hi => by have := (mem_filter.mp hi).2; omega) (by omega))
      _ = (u + 1) * Nat.choose (Δ + 1) (u + 1) := by rw [hsum_excess, Nat.add_comm 1 Δ]
      _ = (Δ + 1) * Nat.choose Δ u := (mul_choose_pred_eq (by omega)).symm
  have hexU : ∃ U ∈ Pu, (MR U).card < Δ - u := by
    by_contra hall; push Not at hall
    have hge : (Δ - u) * Pu.card ≤ ∑ U ∈ Pu, (MR U).card := by
      calc (Δ - u) * Pu.card = ∑ _U ∈ Pu, (Δ - u) := by simp [mul_comm]
        _ ≤ ∑ U ∈ Pu, (MR U).card := sum_le_sum hall
    have hPu : Pu.card = Nat.choose (s - 1) u := by rw [card_powersetCard, hScard]
    rw [hPu, hsum_eq] at hge; omega
  obtain ⟨U, hUPu, hM_lt⟩ := hexU
  obtain ⟨hUsub, hUcard⟩ := mem_powersetCard.mp hUPu
  obtain ⟨x₁, hx₁U⟩ := card_pos.mp (by omega : 0 < U.card)
  let M := MR U
  have hpick_ex : ∀ v ∈ M, ∃ y ∈ S, G.Adj v y := fun v hv => by
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp (mem_filter.mp hv).1
    have hfi_le : (fib i).card ≤ Δ + 1 := by
      have hsplit := add_sum_erase I2 (fun j => (fib j).card - 1) hi
      rw [hsum_excess] at hsplit; omega
    have hdeg := hfib_degS i hi v hvi
    obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset v ∩ S).card)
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

lemma delZ_k_a0_close_s12 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) {Δ : ℕ} (hΔ5 : 5 ≤ Δ) (hΔ9 : Δ ≤ 9)
    (hn : Fintype.card V = 2 * 12 + Δ) (hrest : ∀ v : V, v ≠ z → 12 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S) (hScard : S.card = 11)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 12) (hf : Function.Surjective f)
    (hno : ∀ a b : {w : V // w ≠ z ∧ w ∉ S}, G.Adj a.1 b.1 → f a = f b) :
    (24 : ℝ) ≤ Ls G := by
  have hI2u3 : (Δ + 1) * Nat.choose Δ 3 < (Δ - 3) * Nat.choose 11 3 := by
    have hcheck : ∀ Δ ∈ List.range' 5 5, (Δ + 1) * Nat.choose Δ 3 < (Δ - 3) * Nat.choose 11 3 := by decide
    exact hcheck Δ (List.mem_range'.mpr ⟨Δ - 5, by omega, by omega⟩)
  have h := delZ_k_a0_close_superadd G z (s := 12) (Δ := Δ) (u := 3)
    (by omega) (by omega) (by omega) hI2u3 hn hrest S hzS hScard f hf hno
  norm_num at h; exact h
end WOWII190
