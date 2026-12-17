import WOWII190.DelZ_OneTough_I2_S11

/-!
# `DelZ_OneTough_A0_S7to9.lean` — Sharp `a = 0` (`|S| = s - 1`) closure for `s ∈ {7, 8, 9}, 5 ≤ Δ ≤ s - 1` (0 sorry)
- `5 ≤ Δ ≤ s - 2` (`(7,5)`, `(8,5)`, `(8,6)`, `(9,5)`, `(9,6)`, `(9,7)`):
  direct call to `delZ_k_a0_close_sharp` (`u = 3`: `Δ * C(Δ - 1, 3) < (Δ - 3) * C(s - 1, 3)` by `decide`).
- `Δ = s - 1` (`(7,6)`, `(8,7)`, `(9,8)`):
  `I1 / I2` fiber partition with `∑_{i ∈ I2} (|F_i| - 1) = s - 1`, `I1.Nonempty`:
  * High-miss vertex (`∃ i ∈ I2, ∃ v₀ ∈ F_i, s - 2 ≤ |S \ N(v₀)|`):
    - If `G.Adj v₀ z`: `D = {v₀, z, w₁}` (`|D| ≤ 3`), `|F_{j₀} \ N[v₀]| ≤ 1`, `|other I2| ≤ 2`,
      so `|D| + |R| ≤ 3 + 1 + 2 = 6 ≤ s - 1 = Δ`.
    - If `¬ G.Adj v₀ z`: `v₀` has `deg(v₀) ≥ s` inside `(F_{j₀} \ {v₀}) ∪ (N(v₀) ∩ S)` with `|N(v₀) ∩ S| ≤ 1`,
      forcing `|F_{j₀}| = s`, `|N(v₀) ∩ S| = 1`, `F_{j₀} \ N[v₀] = ∅`, and `I2.erase j₀ = ∅`;
      thus `D = {v₀, u₀, w₁, z}` (`|D| ≤ 4`) has `R = ∅`, `|D| + |R| ≤ 4 ≤ s - 1 = Δ`.
  * Low-miss (`∀ i ∈ I2, ∀ v ∈ F_i, |S \ N(v)| ≤ s - 3`):
    linear fiber slope `c_s = (5, 12, 24)` for `s = (7, 8, 9)` gives
    `(a + 1) * C(min a (s - 3), 3) ≤ c_s * a` for all `a ≤ s - 1`, and
    `c_s * (s - 1) < (s - 4) * C(s - 1, 3)` (`30 < 60`, `84 < 140`, `192 < 280`),
    yielding `U ∈ S.powersetCard 3` with `D = insert w₁ U` (`|D| ≤ 4`), `|R| ≤ s - 5`,
    so `|D| + |R| ≤ s - 1 = Δ`.
-/

namespace WOWII190
open SimpleGraph Finset Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma delZ_k_a0_close_s789 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s Δ : ℕ}
    (hs7 : 7 ≤ s) (hs9 : s ≤ 9)
    (hΔ5 : 5 ≤ Δ) (hΔ_le : Δ ≤ s - 1) (hn : Fintype.card V = 2 * s + Δ)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S) (hSc : S.card = s - 1)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin s) (hf : Function.Surjective f)
    (hno : ∀ x y : {w : V // w ≠ z ∧ w ∉ S}, G.Adj x.1 y.1 → f x = f y) :
    (2 * s : ℝ) ≤ Ls G := by
  by_cases hΔ_sub2 : Δ ≤ s - 2
  · have hI2u : Δ * Nat.choose (Δ - 1) 3 < (Δ - 3) * Nat.choose (s - 1) 3 := by
      have hcheck : ∀ s' ∈ List.range' 7 3, ∀ Δ' ∈ List.range' 5 (s' - 6),
          Δ' * Nat.choose (Δ' - 1) 3 < (Δ' - 3) * Nat.choose (s' - 1) 3 := by decide
      exact hcheck s (List.mem_range'.mpr ⟨s - 7, by omega, by omega⟩)
        Δ (List.mem_range'.mpr ⟨Δ - 5, by omega, by omega⟩)
    exact delZ_k_a0_close_sharp G hConn z (s := s) (Δ := Δ) (u := 3)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      hI2u hn hrest S hzS hSc f hf hno
  · have hΔeq : Δ = s - 1 := by omega
    let fib : Fin s → Finset V := fun i => Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = i)
    have hfib_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin s)) fib := fun i _ j _ hij =>
      Finset.disjoint_left.mpr fun w h1 h2 => by
        obtain ⟨_, e1⟩ := (mem_filter.mp h1).2; obtain ⟨_, e2⟩ := (mem_filter.mp h2).2
        exact hij (e1.symm.trans e2)
    have hfib_ne : ∀ i : Fin s, 1 ≤ (fib i).card := fun i => by
      obtain ⟨⟨w, hwz, hwS⟩, hfw⟩ := hf i; exact card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩, hfw⟩⟩
    have hfib_sum : ∑ i : Fin s, (fib i).card = 2 * s - 1 := by
      have hun : (Finset.univ.biUnion fib) ∪ insert z S = Finset.univ := by
        ext w; simp only [mem_union, mem_biUnion, mem_univ, true_and, mem_insert, iff_true]
        by_cases hwz : w = z; exact Or.inr (Or.inl hwz)
        by_cases hwS : w ∈ S; exact Or.inr (Or.inr hwS)
        exact Or.inl ⟨f ⟨w, hwz, hwS⟩, mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩, rfl⟩⟩
      have hdj : Disjoint (Finset.univ.biUnion fib) (insert z S) := Finset.disjoint_left.mpr fun w h1 h2 => by
        obtain ⟨_, _, hwF⟩ := mem_biUnion.mp h1; obtain ⟨⟨hwz, hwS⟩, _⟩ := (mem_filter.mp hwF).2
        rcases mem_insert.mp h2 with hwz' | hS; exact hwz hwz'; exact hwS hS
      have h := congrArg Finset.card hun
      rw [card_union_of_disjoint hdj, card_biUnion hfib_disj, card_insert_of_notMem hzS, card_univ] at h; omega
    let I1 : Finset (Fin s) := Finset.univ.filter (fun i => (fib i).card = 1)
    let I2 : Finset (Fin s) := Finset.univ.filter (fun i => 2 ≤ (fib i).card)
    have hI2_sum : ∑ i ∈ I2, ((fib i).card - 1) = s - 1 := by
      have hadd : ∑ i : Fin s, ((fib i).card - 1 + 1) = ∑ i : Fin s, (fib i).card :=
        sum_congr rfl fun i _ => Nat.sub_add_cancel (hfib_ne i)
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hadd
      have hzero : ∑ i : Fin s, ((fib i).card - 1) = ∑ i ∈ I2, ((fib i).card - 1) := by
        symm; refine sum_subset (subset_univ _) fun i _ hi => ?_
        have h1 := hfib_ne i; by_contra hne; exact hi (mem_filter.mpr ⟨mem_univ i, by omega⟩)
      omega
    have hI1_ne : I1.Nonempty := by
      have hI2_le : I2.card ≤ s - 1 := by
        calc I2.card = ∑ _i ∈ I2, 1 := by simp
          _ ≤ ∑ i ∈ I2, ((fib i).card - 1) := sum_le_sum fun i hi => by have := (mem_filter.mp hi).2; omega
          _ = s - 1 := hI2_sum
      have hcompl : I1 = Finset.univ \ I2 := by
        ext i; simp only [I1, I2, mem_filter, mem_sdiff, mem_univ, true_and]; have := hfib_ne i; omega
      exact card_pos.mp (by rw [hcompl, card_sdiff, inter_eq_left.mpr (subset_univ _), card_univ, Fintype.card_fin]; omega)
    have hsing_all : ∀ i ∈ I1, ∀ w ∈ fib i, ∀ x ∈ insert z S, G.Adj w x := fun i hi w hw => by
      obtain ⟨⟨hwz, hwS⟩, hfw⟩ := (mem_filter.mp hw).2
      have hfi1 : (fib i).card = 1 := (mem_filter.mp hi).2
      have hsub : G.neighborFinset w ⊆ insert z S := fun x hx => by
        have hwx := (G.mem_neighborFinset w x).mp hx
        by_cases hxz : x = z; exact hxz ▸ mem_insert_self _ _
        by_cases hxS : x ∈ S; exact mem_insert_of_mem hxS
        exfalso
        have hxi : x ∈ fib i := mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨w, hwz, hwS⟩ ⟨x, hxz, hxS⟩ hwx).symm.trans hfw⟩
        have hpair : ({w, x} : Finset V) ⊆ fib i := insert_subset hw (singleton_subset_iff.mpr hxi)
        have hle := card_le_card hpair; rw [card_pair hwx.ne] at hle; omega
      have hdeg := hrest w hwz; rw [← G.card_neighborFinset_eq_degree] at hdeg
      have heq : G.neighborFinset w = insert z S := eq_of_subset_of_card_le hsub (by rw [card_insert_of_notMem hzS]; omega)
      intro x hx; exact (G.mem_neighborFinset w x).mp (heq ▸ hx)
    obtain ⟨i₁, hi₁⟩ := hI1_ne
    obtain ⟨w₁, hw₁⟩ := card_pos.mp (by have := hfib_ne i₁; omega : 0 < (fib i₁).card)
    have hzw₁ : G.Adj w₁ z := hsing_all i₁ hi₁ w₁ hw₁ z (mem_insert_self z S)
    have hfib_miss : ∀ i ∈ I2, ∀ v ∈ fib i, (S \ G.neighborFinset v).card ≤ (fib i).card - 1 := fun i hi v hv => by
      obtain ⟨⟨hvz, hvS⟩, hfv⟩ := (mem_filter.mp hv).2
      have hsub : G.neighborFinset v ⊆ ((fib i).erase v) ∪ insert z (G.neighborFinset v ∩ S) := fun x hx => by
        have hvx := (G.mem_neighborFinset v x).mp hx
        by_cases hxz : x = z; exact mem_union_right _ (hxz ▸ mem_insert_self _ _)
        by_cases hxS : x ∈ S; exact mem_union_right _ (mem_insert_of_mem (mem_inter.mpr ⟨hx, hxS⟩))
        exact mem_union_left _ (mem_erase.mpr ⟨hvx.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
          (hno ⟨v, hvz, hvS⟩ ⟨x, hxz, hxS⟩ hvx).symm.trans hfv⟩⟩)
      have h1 := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_insert_le _ _) _))
      have hdeg := hrest v hvz; rw [← G.card_neighborFinset_eq_degree] at hdeg
      have hleS : (G.neighborFinset v ∩ S).card ≤ S.card := card_le_card inter_subset_right
      rw [card_erase_of_mem hv] at h1; rw [card_sdiff]; omega
    by_cases hhi : ∃ i ∈ I2, ∃ v₀ ∈ fib i, s - 2 ≤ (S \ G.neighborFinset v₀).card
    · obtain ⟨j₀, hj₀I2, v₀, hv₀, hv₀m⟩ := hhi
      have hj₀_ge : s - 1 ≤ (fib j₀).card := by have := hfib_miss j₀ hj₀I2 v₀ hv₀; omega
      have hj₀_le : (fib j₀).card ≤ s := by
        have hsplit := add_sum_erase I2 (fun j => (fib j).card - 1) hj₀I2; omega
      have hrest_ex : ∑ j ∈ I2.erase j₀, ((fib j).card - 1) ≤ 1 := by
        have hsplit := add_sum_erase I2 (fun j => (fib j).card - 1) hj₀I2; omega
      have hrest_card_bound : ((I2.erase j₀).biUnion fib).card ≤ 2 * ∑ j ∈ I2.erase j₀, ((fib j).card - 1) := by
        have h1 : ((I2.erase j₀).biUnion fib).card ≤ ∑ j ∈ I2.erase j₀, (fib j).card := card_biUnion_le
        have h2 : ∑ j ∈ I2.erase j₀, (fib j).card ≤ 2 * ∑ j ∈ I2.erase j₀, ((fib j).card - 1) := by
          rw [mul_sum]; exact sum_le_sum fun j hj => by have := (mem_filter.mp (mem_of_mem_erase hj)).2; omega
        exact h1.trans h2
      have hrest_card : ((I2.erase j₀).biUnion fib).card ≤ 2 := by omega
      obtain ⟨⟨hv₀z, hv₀S⟩, hfv₀⟩ := (mem_filter.mp hv₀).2
      have hv₀_sub : G.neighborFinset v₀ ⊆ ((fib j₀).erase v₀) ∪ insert z (G.neighborFinset v₀ ∩ S) := fun x hx => by
        have hvx := (G.mem_neighborFinset v₀ x).mp hx
        by_cases hxz : x = z; exact mem_union_right _ (hxz ▸ mem_insert_self _ _)
        by_cases hxS : x ∈ S; exact mem_union_right _ (mem_insert_of_mem (mem_inter.mpr ⟨hx, hxS⟩))
        exact mem_union_left _ (mem_erase.mpr ⟨hvx.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
          (hno ⟨v₀, hv₀z, hv₀S⟩ ⟨x, hxz, hxS⟩ hvx).symm.trans hfv₀⟩⟩)
      have hv₀_degS : (G.neighborFinset v₀ ∩ S).card ≤ 1 := by
        have h1 : (S \ G.neighborFinset v₀).card = S.card - (G.neighborFinset v₀ ∩ S).card := by rw [card_sdiff]
        have h2 : (G.neighborFinset v₀ ∩ S).card ≤ S.card := card_le_card inter_subset_right
        omega
      have hv₀_deg := hrest v₀ hv₀z; rw [← G.card_neighborFinset_eq_degree] at hv₀_deg
      have hv₀_missF : (((fib j₀).erase v₀) \ G.neighborFinset v₀).card ≤ 1 := by
        have hsub3 : G.neighborFinset v₀ ⊆ (G.neighborFinset v₀ ∩ (fib j₀).erase v₀) ∪ insert z (G.neighborFinset v₀ ∩ S) := fun x hx => by
          rcases mem_union.mp (hv₀_sub hx) with h1 | h2
          · exact mem_union_left _ (mem_inter.mpr ⟨hx, h1⟩)
          · exact mem_union_right _ h2
        have h1 := (card_le_card hsub3).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_insert_le _ _) _))
        rw [card_sdiff, card_erase_of_mem hv₀]; omega
      have hclose_v0 : ∀ D : Finset V, (G.induce (D : Set V)).Connected →
          D.card + (((fib j₀).erase v₀) \ G.neighborFinset v₀).card + ((I2.erase j₀).biUnion fib).card ≤ s - 1 →
          v₀ ∈ D → z ∈ D → w₁ ∈ D → (2 * s : ℝ) ≤ Ls G := fun D hDc hsum_le hv0D hzD hw1D => by
        let R := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
        have hR_sub : R ⊆ (((fib j₀).erase v₀) \ G.neighborFinset v₀) ∪ ((I2.erase j₀).biUnion fib) := fun v hv => by
          have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
          have hvz : v ≠ z := fun h => hvnotD (h ▸ hzD)
          have hvS : v ∉ S := fun hS => hvno w₁ hw1D (hsing_all i₁ hi₁ w₁ hw₁ v (mem_insert_of_mem hS))
          let i := f ⟨v, hvz, hvS⟩
          have hvi : v ∈ fib i := mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvS⟩, rfl⟩
          by_cases hi2 : i ∈ I2
          · by_cases hij : i = j₀
            · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hvnotD (h ▸ hv0D), hij ▸ hvi⟩,
                fun h => hvno v₀ hv0D ((G.mem_neighborFinset v₀ v).mp h)⟩)
            · exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_erase.mpr ⟨hij, hi2⟩, hvi⟩)
          · exfalso
            have hi1 : i ∈ I1 := mem_filter.mpr ⟨mem_univ i, by have := hfib_ne i; by_contra hne; exact hi2 (mem_filter.mpr ⟨mem_univ i, by omega⟩)⟩
            exact hvno z hzD (hsing_all i hi1 v hvi z (mem_insert_self z S)).symm
        have hR_le : R.card ≤ (((fib j₀).erase v₀) \ G.neighborFinset v₀).card + ((I2.erase j₀).biUnion fib).card :=
          (card_le_card hR_sub).trans (card_union_le _ _)
        have habs := cds_absorption G hConn D ⟨v₀, hv0D⟩ hDc
        have h2s : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
        have h2sR : ((2 * s : ℕ) : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) := by exact_mod_cast h2s
        push_cast at h2sR
        exact h2sR.trans habs
      by_cases hv₀z_adj : G.Adj v₀ z
      · refine hclose_v0 {v₀, z, w₁} (connected_insert_of_adj G {z, w₁}
            (connected_insert_star G z {w₁} fun x hx => by rw [mem_singleton.mp hx]; exact hzw₁.symm)
            v₀ z (mem_insert_self _ _) hv₀z_adj.symm) ?_ (mem_insert_self _ _)
            (mem_insert_of_mem (mem_insert_self _ _)) (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
        have h1 := card_insert_le v₀ ({z, w₁} : Finset V); have h2 := card_insert_le z ({w₁} : Finset V); simp at h2; omega
      · have hsub' : G.neighborFinset v₀ ⊆ (G.neighborFinset v₀ ∩ (fib j₀).erase v₀) ∪ (G.neighborFinset v₀ ∩ S) := fun x hx => by
          rcases mem_union.mp (hv₀_sub hx) with h1 | h2
          · exact mem_union_left _ (mem_inter.mpr ⟨hx, h1⟩)
          · rcases mem_insert.mp h2 with hxz | hxS
            · rw [hxz] at hx; exact absurd ((G.mem_neighborFinset v₀ z).mp hx) hv₀z_adj
            · exact mem_union_right _ hxS
        have hcard' := (card_le_card hsub').trans (card_union_le _ _)
        have hle_er : (G.neighborFinset v₀ ∩ (fib j₀).erase v₀).card ≤ ((fib j₀).erase v₀).card :=
          card_le_card inter_subset_right
        rw [card_erase_of_mem hv₀] at hle_er
        have hv₀_posS : 0 < (G.neighborFinset v₀ ∩ S).card := by omega
        have hj₀_eq : (fib j₀).card = s := by omega
        have hv₀_missF0 : (((fib j₀).erase v₀) \ G.neighborFinset v₀).card = 0 := by
          rw [card_sdiff, card_erase_of_mem hv₀]; omega
        have hrest_card0 : ((I2.erase j₀).biUnion fib).card = 0 := by
          have hsplit := add_sum_erase I2 (fun j => (fib j).card - 1) hj₀I2; omega
        obtain ⟨u₀, hu₀⟩ := card_pos.mp hv₀_posS
        have hu₀S : u₀ ∈ S := (mem_inter.mp hu₀).2
        have hv₀u₀ : G.Adj v₀ u₀ := (G.mem_neighborFinset v₀ u₀).mp (mem_inter.mp hu₀).1
        have hw₁u₀ : G.Adj w₁ u₀ := hsing_all i₁ hi₁ w₁ hw₁ u₀ (mem_insert_of_mem hu₀S)
        refine hclose_v0 {v₀, u₀, w₁, z}
          (connected_insert_of_adj G {u₀, w₁, z}
            (connected_insert_of_adj G {w₁, z} (connected_insert_star G w₁ {z} fun x hx => by rw [mem_singleton.mp hx]; exact hzw₁)
              u₀ w₁ (mem_insert_self _ _) hw₁u₀)
            v₀ u₀ (mem_insert_self _ _) hv₀u₀.symm)
          ?_ (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
          (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
        have h1 := card_insert_le v₀ ({u₀, w₁, z} : Finset V)
        have h2 := card_insert_le u₀ ({w₁, z} : Finset V); have h3 := card_insert_le w₁ ({z} : Finset V); simp at h3; omega
    · push Not at hhi
      let Big := I2.biUnion fib
      let slope : ℕ := if s = 7 then 5 else if s = 8 then 12 else 24
      have hconv : ∀ a ≤ s - 1, (a + 1) * Nat.choose (min a (s - 3)) 3 ≤ slope * a := by
        intro a ha; dsimp only [slope]; interval_cases s <;> interval_cases a <;> decide
      have hstrict : slope * (s - 1) < (s - 4) * Nat.choose (s - 1) 3 := by
        dsimp only [slope]; interval_cases s <;> decide
      have hsum_ub : ∑ U ∈ S.powersetCard 3, (Big.filter (fun v => ∀ u ∈ U, ¬ G.Adj u v)).card < (s - 4) * (S.powersetCard 3).card := by
        have hsw : ∑ U ∈ S.powersetCard 3, (Big.filter (fun v => ∀ u ∈ U, ¬ G.Adj u v)).card =
            ∑ v ∈ Big, ((S \ G.neighborFinset v).powersetCard 3).card := by
          have h1 : ∀ U ∈ S.powersetCard 3, (Big.filter (fun v => ∀ u ∈ U, ¬ G.Adj u v)).card =
              ∑ v ∈ Big, if ∀ u ∈ U, ¬ G.Adj u v then 1 else 0 := fun U _ => by rw [card_filter]
          rw [sum_congr rfl h1, sum_comm]
          refine sum_congr rfl fun v _ => ?_
          rw [← card_filter]
          congr 1; ext U
          simp only [mem_filter, mem_powersetCard]
          constructor
          · rintro ⟨⟨hUS, hU3⟩, hno⟩
            exact ⟨fun u hu => mem_sdiff.mpr ⟨hUS hu, fun h => hno u hu ((G.mem_neighborFinset v u).mp h).symm⟩, hU3⟩
          · rintro ⟨hUsub, hU3⟩
            exact ⟨⟨hUsub.trans sdiff_subset, hU3⟩, fun u hu huv => (mem_sdiff.mp (hUsub hu)).2 ((G.mem_neighborFinset v u).mpr huv.symm)⟩
        rw [hsw, card_powersetCard, hSc]
        have hBig_sum : ∑ v ∈ Big, ((S \ G.neighborFinset v).powersetCard 3).card =
            ∑ i ∈ I2, ∑ v ∈ fib i, Nat.choose (S \ G.neighborFinset v).card 3 := by
          rw [sum_biUnion (fun i hi j hj hij => hfib_disj (mem_univ i) (mem_univ j) hij)]
          exact sum_congr rfl fun i _ => sum_congr rfl fun v _ => card_powersetCard 3 _
        rw [hBig_sum]
        have hle_slope : ∑ i ∈ I2, ∑ v ∈ fib i, Nat.choose (S \ G.neighborFinset v).card 3 ≤ slope * ∑ i ∈ I2, ((fib i).card - 1) := by
          rw [mul_sum]
          refine sum_le_sum fun i hi => ?_
          have hfi2 : 2 ≤ (fib i).card := (mem_filter.mp hi).2
          have hfi_le : (fib i).card - 1 ≤ s - 1 := by
            have h1 := single_le_sum (fun j _ => Nat.zero_le ((fib j).card - 1)) hi; omega
          calc ∑ v ∈ fib i, Nat.choose (S \ G.neighborFinset v).card 3
              ≤ ∑ _v ∈ fib i, Nat.choose (min ((fib i).card - 1) (s - 3)) 3 := sum_le_sum fun v hv => by
                have h1 := hfib_miss i hi v hv; have h2 := hhi i hi v hv
                exact Nat.choose_le_choose 3 (le_min h1 (by omega))
            _ = (fib i).card * Nat.choose (min ((fib i).card - 1) (s - 3)) 3 := by simp
            _ = (((fib i).card - 1) + 1) * Nat.choose (min ((fib i).card - 1) (s - 3)) 3 := by rw [Nat.sub_add_cancel (by omega)]
            _ ≤ slope * ((fib i).card - 1) := hconv ((fib i).card - 1) hfi_le
        rw [hI2_sum] at hle_slope
        exact hle_slope.trans_lt hstrict
      obtain ⟨U, hUmem, hUR⟩ : ∃ U ∈ S.powersetCard 3, (Big.filter (fun v => ∀ u ∈ U, ¬ G.Adj u v)).card < s - 4 := by
        by_contra hall; push Not at hall
        have hge : (s - 4) * (S.powersetCard 3).card ≤ ∑ U ∈ S.powersetCard 3, (Big.filter (fun v => ∀ u ∈ U, ¬ G.Adj u v)).card := by
          calc (s - 4) * (S.powersetCard 3).card = ∑ _U ∈ S.powersetCard 3, (s - 4) := by simp [mul_comm]
            _ ≤ ∑ U ∈ S.powersetCard 3, (Big.filter (fun v => ∀ u ∈ U, ¬ G.Adj u v)).card := sum_le_sum hall
        omega
      obtain ⟨hUS, hU3⟩ := mem_powersetCard.mp hUmem
      let D := insert w₁ U
      have hD_card : D.card ≤ 4 := by dsimp only [D]; have := card_insert_le w₁ U; omega
      have hD_conn : (G.induce (D : Set V)).Connected :=
        connected_insert_star G w₁ U fun u hu => hsing_all i₁ hi₁ w₁ hw₁ u (mem_insert_of_mem (hUS hu))
      let R := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
      have hR_sub : R ⊆ Big.filter (fun v => ∀ u ∈ U, ¬ G.Adj u v) := fun v hv => by
        have hvno := (mem_filter.mp hv).2
        have hvz : v ≠ z := fun h => hvno w₁ (mem_insert_self _ _) (h ▸ hzw₁)
        have hvS : v ∉ S := fun hS => hvno w₁ (mem_insert_self _ _) (hsing_all i₁ hi₁ w₁ hw₁ v (mem_insert_of_mem hS))
        let i := f ⟨v, hvz, hvS⟩
        have hvi : v ∈ fib i := mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvS⟩, rfl⟩
        by_cases hi2 : i ∈ I2
        · exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i, hi2, hvi⟩, fun u hu => hvno u (mem_insert_of_mem hu)⟩
        · exfalso
          have hi1 : i ∈ I1 := mem_filter.mpr ⟨mem_univ i, by have := hfib_ne i; by_contra hne; exact hi2 (mem_filter.mpr ⟨mem_univ i, by omega⟩)⟩
          obtain ⟨u, huU⟩ := card_pos.mp (by omega : 0 < U.card)
          exact hvno u (mem_insert_of_mem huU) (hsing_all i hi1 v hvi u (mem_insert_of_mem (hUS huU))).symm
      have hR_le : R.card ≤ s - 5 := by
        have := card_le_card hR_sub; omega
      have habs := cds_absorption G hConn D ⟨w₁, mem_insert_self _ _⟩ hD_conn
      have h2s : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
      have h2sR : ((2 * s : ℕ) : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) := by exact_mod_cast h2s
      push_cast at h2sR
      exact h2sR.trans habs

end WOWII190
