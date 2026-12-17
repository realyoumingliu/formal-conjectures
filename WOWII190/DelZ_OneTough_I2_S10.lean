import WOWII190.DelZ_OneTough_I2_S11

/-!
# `DelZ_OneTough_I2_S10.lean` — Sharp `a = 0` (`|S| = 9`) closure for `s = 10, 5 ≤ Δ ≤ 9` (0 sorry)
- `5 ≤ Δ ≤ 8`: direct call to `delZ_k_a0_close_sharp` (`u = 3`: `Δ * C(Δ-1, 3) < (Δ-3) * C(9, 3)`).
- `Δ = 9` (`n = 29, |S| = 9`, 10 fibers, excess sum = 9):
  * Single big fiber (`|I_ge2| = 1`, `|F_0| = 10`, 9 singletons): pick `w₀` in a singleton and `v₀ ∈ F_0`;
    `v₀` has `deg(v₀) ≥ 10` inside `(F_0.erase v₀) ∪ S ∪ {z}`. Even simpler: EVERY `v ∈ F_0` has
    `(S \ N(v)).card ≤ 9`, and if `∃ v₀ ∈ F_0` with `(S \ N(v₀)).card = 9`, then `v₀` is adj to `z`
    and ALL of `F_0.erase v₀`, so `D = {z, w₀, v₀}` (`|D| = 3, R = ∅`)! Else every `v ∈ F_0` has
    `≥ 1` neighbor in `S` and `F_0` has `|F_0| = 10`, pick any 3-subset `U ⊆ S` (`D = insert w₀ U`,
    `|D| = 4`, need `|R_F0| ≤ 5` i.e. `< 6`): wait `10 * C(8,3) = 560` vs `6 * 84 = 504`, so if
    `∃ v₀ ∈ F_0` with `(S \ N(v₀)).card ≥ 8`, `|F_0 \ N[v₀]| ≤ 1` (`G.Adj v₀ z`) or `0` (`¬ G.Adj v₀ z`)
    giving `|D| + |R| ≤ 4 ≤ 9`!! Else `∀ v ∈ F_0, (S \ N(v)).card ≤ 7`, so `10 * C(7,3) = 350 < 504`!
  * Multi-fiber (`|I_ge2| ≥ 2`): if `∃ i ∈ I_ge2, ∃ v₀ ∈ F_i, (S \ N(v₀)).card ≥ 8`, then `|F_i| = 9`,
    `|F_j| = 2`, 8 singletons, and `v₀` misses `≤ 1` of `F_i.erase v₀` (if `G.Adj v₀ z`, `D = {z, w₀, v₀}`,
    `R ⊆ F_j ∪ {miss}`, `|D| + |R| ≤ 3 + 3 = 6 ≤ 9`) or `0` (if `¬ G.Adj v₀ z`, `D = {z, w₀, u₀, v₀}`,
    `R ⊆ F_j`, `|D| + |R| ≤ 4 + 2 = 6 ≤ 9`)!
    Else `∀ i ∈ I_ge2, ∀ v ∈ F_i, (S \ N(v)).card ≤ 7`! Since `∑_{i ∈ I_ge2} (|F_i| - 1) = 9`,
    `∑_{v ∈ big} C(miss(v), 3) ≤ 9 * C(7, 3) + 2 * C(1, 3) = 315 < 6 * C(9, 3) = 504`!!
-/

namespace WOWII190
open SimpleGraph Finset Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma delZ_k_a0_close_s10 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {Δ : ℕ}
    (hΔ5 : 5 ≤ Δ) (hΔ9 : Δ ≤ 9) (hn : Fintype.card V = 2 * 10 + Δ)
    (hrest : ∀ v : V, v ≠ z → 10 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S) (hSc : S.card = 9)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 10) (hf : Function.Surjective f)
    (hno : ∀ x y : {w : V // w ≠ z ∧ w ∉ S}, G.Adj x.1 y.1 → f x = f y) :
    (20 : ℝ) ≤ Ls G := by
  by_cases hΔ8 : Δ ≤ 8
  · have hcheck : ∀ Δ ∈ List.range' 5 4, Δ * Nat.choose (Δ - 1) 3 < (Δ - 3) * Nat.choose 9 3 := by decide
    have h20 := delZ_k_a0_close_sharp G hConn z (s := 10) (Δ := Δ) (u := 3)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (hcheck Δ (List.mem_range'.mpr ⟨Δ - 5, by omega, by omega⟩)) hn hrest S hzS hSc f hf hno
    norm_num at h20; exact h20
  · have hΔeq9 : Δ = 9 := by omega
    let fib : Fin 10 → Finset V := fun i => Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = i)
    have hfib_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 10)) fib := fun i _ j _ hij =>
      Finset.disjoint_left.mpr fun w h1 h2 => by
        obtain ⟨_, e1⟩ := (mem_filter.mp h1).2; obtain ⟨_, e2⟩ := (mem_filter.mp h2).2
        exact hij (e1.symm.trans e2)
    have hfib_ne : ∀ i : Fin 10, 1 ≤ (fib i).card := fun i => by
      obtain ⟨⟨w, hwz, hwS⟩, hfw⟩ := hf i; exact card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩, hfw⟩⟩
    have hfib_sum : ∑ i : Fin 10, (fib i).card = 19 := by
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
    let I1 : Finset (Fin 10) := Finset.univ.filter (fun i => (fib i).card = 1)
    let I2 : Finset (Fin 10) := Finset.univ.filter (fun i => 2 ≤ (fib i).card)
    have hI2_sum : ∑ i ∈ I2, ((fib i).card - 1) = 9 := by
      have hadd : ∑ i : Fin 10, ((fib i).card - 1 + 1) = ∑ i : Fin 10, (fib i).card :=
        sum_congr rfl fun i _ => Nat.sub_add_cancel (hfib_ne i)
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hadd
      have hzero : ∑ i : Fin 10, ((fib i).card - 1) = ∑ i ∈ I2, ((fib i).card - 1) := by
        symm; refine sum_subset (subset_univ _) fun i _ hi => ?_
        have h1 := hfib_ne i; by_contra hne; exact hi (mem_filter.mpr ⟨mem_univ i, by omega⟩)
      omega
    have hI1_ne : I1.Nonempty := by
      have hI2_le9 : I2.card ≤ 9 := by
        calc I2.card = ∑ _i ∈ I2, 1 := by simp
          _ ≤ ∑ i ∈ I2, ((fib i).card - 1) := sum_le_sum fun i hi => by have := (mem_filter.mp hi).2; omega
          _ = 9 := hI2_sum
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
    by_cases hhi8 : ∃ i ∈ I2, ∃ v₀ ∈ fib i, 8 ≤ (S \ G.neighborFinset v₀).card
    · obtain ⟨j₀, hj₀I2, v₀, hv₀, hv₀m8⟩ := hhi8
      have hj₀_ge9 : 9 ≤ (fib j₀).card := by have := hfib_miss j₀ hj₀I2 v₀ hv₀; omega
      have hrest_ex : ∑ j ∈ I2.erase j₀, ((fib j).card - 1) ≤ 1 := by
        have hsplit := add_sum_erase I2 (fun j => (fib j).card - 1) hj₀I2; omega
      have hrest_card : ((I2.erase j₀).biUnion fib).card ≤ 2 := by
        have h1 : ((I2.erase j₀).biUnion fib).card ≤ ∑ j ∈ I2.erase j₀, (fib j).card := card_biUnion_le
        have h2 : ∑ j ∈ I2.erase j₀, (fib j).card ≤ 2 * ∑ j ∈ I2.erase j₀, ((fib j).card - 1) := by
          rw [mul_sum]; exact sum_le_sum fun j hj => by have := (mem_filter.mp (mem_of_mem_erase hj)).2; omega
        omega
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
        have hj0_le10 : (fib j₀).card ≤ 10 := by
          have hsplit := add_sum_erase I2 (fun j => (fib j).card - 1) hj₀I2; omega
        rw [card_sdiff, card_erase_of_mem hv₀]; omega
      have hclose_v0 : ∀ D : Finset V, (G.induce (D : Set V)).Connected → D.card ≤ 4 →
          v₀ ∈ D → z ∈ D → w₁ ∈ D → (20 : ℝ) ≤ Ls G := fun D hDc hDle hv0D hzD hw1D => by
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
        have hR_le : R.card ≤ 3 := (card_le_card hR_sub).trans ((card_union_le _ _).trans (by omega))
        have habs := cds_absorption G hConn D ⟨v₀, hv0D⟩ hDc
        have h20 : 20 ≤ Fintype.card V - D.card - R.card := by omega
        exact (show (20 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h20).trans habs
      by_cases hv₀z_adj : G.Adj v₀ z
      · refine hclose_v0 {v₀, z, w₁} (connected_insert_of_adj G {z, w₁}
            (connected_insert_star G z {w₁} fun x hx => by rw [mem_singleton.mp hx]; exact hzw₁.symm)
            v₀ z (mem_insert_self _ _) hv₀z_adj.symm) ?_ (mem_insert_self _ _)
            (mem_insert_of_mem (mem_insert_self _ _)) (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
        have h1 := card_insert_le v₀ ({z, w₁} : Finset V); have h2 := card_insert_le z ({w₁} : Finset V); simp at h2; omega
      · have hv₀_posS : 0 < (G.neighborFinset v₀ ∩ S).card := by
          have hsub' : G.neighborFinset v₀ ⊆ ((fib j₀).erase v₀) ∪ (G.neighborFinset v₀ ∩ S) := fun x hx => by
            rcases mem_union.mp (hv₀_sub hx) with h1 | h2
            · exact mem_union_left _ h1
            · rcases mem_insert.mp h2 with hxz | hxS
              · rw [hxz] at hx; exact absurd ((G.mem_neighborFinset v₀ z).mp hx) hv₀z_adj
              · exact mem_union_right _ hxS
          have h1 := (card_le_card hsub').trans (card_union_le _ _)
          have hj0_le10 : (fib j₀).card ≤ 10 := by
            have hsplit := add_sum_erase I2 (fun j => (fib j).card - 1) hj₀I2; omega
          rw [card_erase_of_mem hv₀] at h1; omega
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
    · push Not at hhi8
      let Big := I2.biUnion fib
      have hconv : ∀ a ≤ 9, (a + 1) * Nat.choose (min a 7) 3 ≤ 40 * a := by
        intro a ha; interval_cases a <;> decide
      have hsum_ub : ∑ U ∈ S.powersetCard 3, (Big.filter (fun v => ∀ u ∈ U, ¬ G.Adj u v)).card < 6 * (S.powersetCard 3).card := by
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
        have hle_360 : ∑ i ∈ I2, ∑ v ∈ fib i, Nat.choose (S \ G.neighborFinset v).card 3 ≤ 40 * ∑ i ∈ I2, ((fib i).card - 1) := by
          rw [mul_sum]
          refine sum_le_sum fun i hi => ?_
          have hfi2 : 2 ≤ (fib i).card := (mem_filter.mp hi).2
          have hfi_le10 : (fib i).card - 1 ≤ 9 := by
            have h1 := single_le_sum (fun j _ => Nat.zero_le ((fib j).card - 1)) hi; omega
          calc ∑ v ∈ fib i, Nat.choose (S \ G.neighborFinset v).card 3
              ≤ ∑ _v ∈ fib i, Nat.choose (min ((fib i).card - 1) 7) 3 := sum_le_sum fun v hv => by
                have h1 := hfib_miss i hi v hv; have h2 := hhi8 i hi v hv
                exact Nat.choose_le_choose 3 (le_min h1 (by omega))
            _ = (fib i).card * Nat.choose (min ((fib i).card - 1) 7) 3 := by simp
            _ = (((fib i).card - 1) + 1) * Nat.choose (min ((fib i).card - 1) 7) 3 := by rw [Nat.sub_add_cancel (by omega)]
            _ ≤ 40 * ((fib i).card - 1) := hconv ((fib i).card - 1) hfi_le10
        rw [hI2_sum] at hle_360
        exact hle_360.trans_lt (by decide)
      obtain ⟨U, hUmem, hUR⟩ : ∃ U ∈ S.powersetCard 3, (Big.filter (fun v => ∀ u ∈ U, ¬ G.Adj u v)).card < 6 := by
        by_contra hall; push Not at hall
        have hge : 6 * (S.powersetCard 3).card ≤ ∑ U ∈ S.powersetCard 3, (Big.filter (fun v => ∀ u ∈ U, ¬ G.Adj u v)).card := by
          calc 6 * (S.powersetCard 3).card = ∑ _U ∈ S.powersetCard 3, 6 := by simp [mul_comm]
            _ ≤ ∑ U ∈ S.powersetCard 3, (Big.filter (fun v => ∀ u ∈ U, ¬ G.Adj u v)).card := sum_le_sum hall
        omega
      obtain ⟨hUS, hU3⟩ := mem_powersetCard.mp hUmem
      let D := insert w₁ U
      have hD_card : D.card ≤ 4 := by dsimp only [D]; have := card_insert_le w₁ U; omega
      have hD_conn : (G.induce (D : Set V)).Connected :=
        connected_insert_star G w₁ U fun u hu => hsing_all i₁ hi₁ w₁ hw₁ u (mem_insert_of_mem (hUS hu))
      let R := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
      have hR_sub : R ⊆ insert z (Big.filter (fun v => ∀ u ∈ U, ¬ G.Adj u v)) := fun v hv => by
        have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
        by_cases hvz : v = z
        · exact hvz ▸ mem_insert_self _ _
        · have hvS : v ∉ S := fun hS => hvno w₁ (mem_insert_self _ _) (hsing_all i₁ hi₁ w₁ hw₁ v (mem_insert_of_mem hS))
          let i := f ⟨v, hvz, hvS⟩
          have hvi : v ∈ fib i := mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvS⟩, rfl⟩
          by_cases hi2 : i ∈ I2
          · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_biUnion.mpr ⟨i, hi2, hvi⟩, fun u hu => hvno u (mem_insert_of_mem hu)⟩)
          · exfalso
            have hi1 : i ∈ I1 := mem_filter.mpr ⟨mem_univ i, by have := hfib_ne i; by_contra hne; exact hi2 (mem_filter.mpr ⟨mem_univ i, by omega⟩)⟩
            obtain ⟨u, huU⟩ := card_pos.mp (by omega : 0 < U.card)
            exact hvno u (mem_insert_of_mem huU) (hsing_all i hi1 v hvi u (mem_insert_of_mem (hUS huU))).symm
      have hR_le : R.card ≤ 5 := by
        -- wait: z is dominated by w₁ (hzw₁ : G.Adj w₁ z)! So z ∉ R!
        have hz_notR : z ∉ R := fun h => (mem_filter.mp h).2 w₁ (mem_insert_self _ _) hzw₁
        have hsub2 : R ⊆ Big.filter (fun v => ∀ u ∈ U, ¬ G.Adj u v) := fun v hv => by
          rcases mem_insert.mp (hR_sub hv) with rfl | h2; exact absurd hv hz_notR; exact h2
        have := card_le_card hsub2; omega
      have habs := cds_absorption G hConn D ⟨w₁, mem_insert_self _ _⟩ hD_conn
      have h20 : 20 ≤ Fintype.card V - D.card - R.card := by omega
      exact (show (20 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h20).trans habs

end WOWII190
