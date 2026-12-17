import WOWII190.DelZ_Odd2a1_Star

/-!
# `DelZ_S10_Odd73.lean` — Closure of `(s = 10, Δ = 7, a = 3)` (`|S| = 12, n = 27`, 0 sorry)
Closes the ONLY remaining `I5` gap at `s = 10` (`(10, 9, 4)` is already closed by `delZ_odd_2a1_star_close`!):
- `13` fibers in `14` vertices ⇒ 1 doubleton `{p, q}` + `12` singletons `X`.
- If `∀ x ∈ X, G.Adj x z`: `D = {z, x₀}` (`|D| ≤ 2`) leaves `R ⊆ M ∪ fib j₀` (`|R| ≤ 3 + 2 = 5`),
  giving `|D| + |R| ≤ 7 = Δ ⇒ Ls G ≥ 20`!
- If `∃ x₀ ∈ X, ¬ G.Adj x₀ z`: `|A| = |N(x₀) ∩ S| ≥ 10`, `|M| ≤ 2`.
  Double-counting on `A.powersetCard 2`: `11 * C(3,2) + 2 * C(4,2) = 45 < 2 * C(10,2) = 90`
  ⇒ `∃ U ⊆ A` (`|U| = 2`) missing `≤ 1` vertex of `(X.erase x₀) ∪ fib j₀`.
  Set `D = insert x₀ U` (`|D| ≤ 3`, connected star): `R ⊆ {z} ∪ M ∪ (missed)` (`|R| ≤ 4`),
  giving `|D| + |R| ≤ 7 = Δ ⇒ Ls G ≥ 20`!
-/

namespace WOWII190
open SimpleGraph Finset Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma delZ_s10_d7_a3_close (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V)
    (hn : Fintype.card V = 27)
    (hrest : ∀ v : V, v ≠ z → 10 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S) (hSc : S.card = 12)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 13) (hf : Function.Surjective f)
    (hno : ∀ x y : {w : V // w ≠ z ∧ w ∉ S}, G.Adj x.1 y.1 → f x = f y) :
    (20 : ℝ) ≤ Ls G := by
  let fib : Fin 13 → Finset V := fun i => Finset.univ.filter (fun v => ∃ h : v ≠ z ∧ v ∉ S, f ⟨v, h⟩ = i)
  have hfib_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 13)) fib := fun i _ j _ hij =>
    Finset.disjoint_left.mpr fun v h1 h2 => by
      obtain ⟨_, e1⟩ := (mem_filter.mp h1).2; obtain ⟨_, e2⟩ := (mem_filter.mp h2).2
      exact hij (e1.symm.trans e2)
  have hfib_ne : ∀ i : Fin 13, 1 ≤ (fib i).card := fun i => by
    obtain ⟨⟨v, hvz, hvS⟩, hfv⟩ := hf i; exact card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvS⟩, hfv⟩⟩
  have hfib_un : (Finset.univ.biUnion fib) ∪ insert z S = Finset.univ := by
    ext v; simp only [mem_union, mem_biUnion, mem_univ, true_and, mem_insert, iff_true]
    by_cases hvz : v = z; exact Or.inr (Or.inl hvz)
    by_cases hvS : v ∈ S; exact Or.inr (Or.inr hvS)
    exact Or.inl ⟨f ⟨v, hvz, hvS⟩, mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvS⟩, rfl⟩⟩
  have hfib_disj_zS : Disjoint (Finset.univ.biUnion fib) (insert z S) := Finset.disjoint_left.mpr fun v h1 h2 => by
    obtain ⟨_, _, hvf⟩ := mem_biUnion.mp h1; obtain ⟨⟨hvz, hvS⟩, _⟩ := (mem_filter.mp hvf).2
    rcases mem_insert.mp h2 with rfl | hS; exact hvz rfl; exact hvS hS
  have hfib_sum : ∑ i : Fin 13, (fib i).card = 14 := by
    have h := congrArg Finset.card hfib_un
    rw [card_union_of_disjoint hfib_disj_zS, card_biUnion hfib_disj, card_insert_of_notMem hzS, card_univ] at h; omega
  have hex_sum : ∑ i : Fin 13, ((fib i).card - 1) = 1 := by
    have hadd : ∑ i : Fin 13, ((fib i).card - 1 + 1) = ∑ i : Fin 13, (fib i).card :=
      sum_congr rfl fun i _ => Nat.sub_add_cancel (hfib_ne i)
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hadd; omega
  obtain ⟨j₀, hj₀2⟩ : ∃ j₀ : Fin 13, (fib j₀).card = 2 := by
    by_contra hall; push Not at hall
    have h0 : ∑ i : Fin 13, ((fib i).card - 1) = 0 := sum_eq_zero fun i _ => by
      have h1 := hfib_ne i; have h2 := single_le_sum (fun k _ => Nat.zero_le ((fib k).card - 1)) (mem_univ i)
      have h3 := hall i; omega
    omega
  have hother1 : ∀ i : Fin 13, i ≠ j₀ → (fib i).card = 1 := fun i hij => by
    have hsplit := add_sum_erase Finset.univ (fun k : Fin 13 => (fib k).card - 1) (mem_univ j₀)
    have h1 := single_le_sum (fun k _ => Nat.zero_le ((fib k).card - 1)) (mem_erase.mpr ⟨hij, mem_univ i⟩)
    have h2 := hfib_ne i; omega
  let X := (Finset.univ.erase j₀).biUnion fib
  have hX_card : X.card = 12 := by
    dsimp only [X]
    rw [card_biUnion (fun i hi j hj hij => hfib_disj (mem_univ i) (mem_univ j) hij)]
    calc ∑ i ∈ Finset.univ.erase j₀, (fib i).card = ∑ _i ∈ Finset.univ.erase j₀, 1 := sum_congr rfl fun i hi => hother1 i (mem_erase.mp hi).1
      _ = 12 := by simp [card_erase_of_mem (mem_univ j₀)]
  have hX_deg : ∀ x ∈ X, 9 ≤ (G.neighborFinset x ∩ S).card ∧ (¬ G.Adj x z → 10 ≤ (G.neighborFinset x ∩ S).card) := fun x hx => by
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
    obtain ⟨⟨hxz, hxS⟩, hfx⟩ := (mem_filter.mp hxi).2
    have hfi1 := hother1 i (mem_erase.mp hi).1
    have hsub : G.neighborFinset x ⊆ insert z (G.neighborFinset x ∩ S) := fun y hy => by
      have hxy := (G.mem_neighborFinset x y).mp hy
      by_cases hyz : y = z; exact hyz ▸ mem_insert_self _ _
      by_cases hyS : y ∈ S; exact mem_insert_of_mem (mem_inter.mpr ⟨hy, hyS⟩)
      exfalso
      have hyi : y ∈ fib i := mem_filter.mpr ⟨mem_univ y, ⟨hyz, hyS⟩, (hno ⟨x, hxz, hxS⟩ ⟨y, hyz, hyS⟩ hxy).symm.trans hfx⟩
      have hle := card_le_card (insert_subset hxi (singleton_subset_iff.mpr hyi))
      rw [card_pair hxy.ne] at hle; omega
    have hdeg := hrest x hxz; rw [← G.card_neighborFinset_eq_degree] at hdeg
    refine ⟨by have := (card_le_card hsub).trans (card_insert_le _ _); omega, fun hno_z => ?_⟩
    have hsub2 : G.neighborFinset x ⊆ G.neighborFinset x ∩ S := fun y hy => by
      rcases mem_insert.mp (hsub hy) with rfl | h2
      · exact absurd ((G.mem_neighborFinset x y).mp hy) hno_z
      · exact h2
    have := card_le_card hsub2; omega
  have hJ0_deg : ∀ v ∈ fib j₀, 8 ≤ (G.neighborFinset v ∩ S).card := fun v hv => by
    obtain ⟨⟨hvz, hvS⟩, hfv⟩ := (mem_filter.mp hv).2
    have hsub : G.neighborFinset v ⊆ ((fib j₀).erase v) ∪ insert z (G.neighborFinset v ∩ S) := fun y hy => by
      have hvy := (G.mem_neighborFinset v y).mp hy
      by_cases hyz : y = z; exact mem_union_right _ (hyz ▸ mem_insert_self _ _)
      by_cases hyS : y ∈ S; exact mem_union_right _ (mem_insert_of_mem (mem_inter.mpr ⟨hy, hyS⟩))
      exact mem_union_left _ (mem_erase.mpr ⟨hvy.ne.symm, mem_filter.mpr ⟨mem_univ y, ⟨hyz, hyS⟩,
        (hno ⟨v, hvz, hvS⟩ ⟨y, hyz, hyS⟩ hvy).symm.trans hfv⟩⟩)
    have h1 := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_insert_le _ _) _))
    have hdeg := hrest v hvz; rw [← G.card_neighborFinset_eq_degree] at hdeg
    rw [card_erase_of_mem hv] at h1; omega
  by_cases hallz : ∀ x ∈ X, G.Adj x z
  · obtain ⟨x₀, hx₀X⟩ := card_pos.mp (by omega : 0 < X.card)
    have hx₀z : G.Adj x₀ z := hallz x₀ hx₀X
    let D : Finset V := {z, x₀}
    have hD_card : D.card ≤ 2 := by dsimp only [D]; have := card_insert_le z ({x₀} : Finset V); simp at this; omega
    have hD_conn : (G.induce (D : Set V)).Connected :=
      connected_insert_star G z {x₀} fun y hy => by rw [mem_singleton.mp hy]; exact hx₀z.symm
    let M := S \ G.neighborFinset x₀
    have hM_card : M.card ≤ 3 := by
      dsimp only [M]; rw [card_sdiff]
      have h1 := (hX_deg x₀ hx₀X).1; have h2 : (G.neighborFinset x₀ ∩ S).card ≤ S.card := card_le_card inter_subset_right; omega
    let R := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
    have hR_sub : R ⊆ M ∪ fib j₀ := fun v hv => by
      have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
      have hvz : v ≠ z := fun h => hvnotD (h ▸ mem_insert_self _ _)
      by_cases hvS : v ∈ S
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hvS, fun h => hvno x₀ (mem_insert_of_mem (mem_singleton_self _)) ((G.mem_neighborFinset x₀ v).mp h)⟩)
      · let i := f ⟨v, hvz, hvS⟩
        have hvi : v ∈ fib i := mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvS⟩, rfl⟩
        by_cases hij : i = j₀
        · exact mem_union_right _ (hij ▸ hvi)
        · exact absurd (hallz v (mem_biUnion.mpr ⟨i, mem_erase.mpr ⟨hij, mem_univ i⟩, hvi⟩)).symm (hvno z (mem_insert_self _ _))
    have hR_card : R.card ≤ 5 := (card_le_card hR_sub).trans ((card_union_le _ _).trans (by omega))
    have habs := cds_absorption G hConn D ⟨z, mem_insert_self _ _⟩ hD_conn
    have h20 : 20 ≤ Fintype.card V - D.card - R.card := by omega
    exact (show (20 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h20).trans habs
  · push Not at hallz
    obtain ⟨x₀, hx₀X, hx₀notz⟩ := hallz
    let A := G.neighborFinset x₀ ∩ S
    have hA_card : 10 ≤ A.card := (hX_deg x₀ hx₀X).2 hx₀notz
    let M := S \ A
    have hM_card : M.card ≤ 2 := by
      have h1 : M.card = S.card - A.card := by dsimp only [M]; rw [card_sdiff, inter_eq_left.mpr inter_subset_right]
      have hAS : A.card ≤ S.card := card_le_card inter_subset_right
      omega
    let Q := (X.erase x₀) ∪ fib j₀
    have hQ_disj : Disjoint (X.erase x₀) (fib j₀) := Finset.disjoint_left.mpr fun v h1 h2 => by
      obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp (mem_of_mem_erase h1)
      exact Finset.disjoint_left.mp (hfib_disj (mem_univ i) (mem_univ j₀) (mem_erase.mp hi).1) hvi h2
    have hmiss_X : ∀ y ∈ X.erase x₀, (A \ G.neighborFinset y).card ≤ 3 := fun y hy => by
      have h1 : (A \ G.neighborFinset y).card ≤ (S \ G.neighborFinset y).card :=
        card_le_card (sdiff_subset_sdiff inter_subset_right (Subset.refl _))
      have hS : (S \ G.neighborFinset y).card = S.card - (G.neighborFinset y ∩ S).card := card_sdiff
      have h2 := (hX_deg y (mem_of_mem_erase hy)).1
      have h3 : (G.neighborFinset y ∩ S).card ≤ S.card := card_le_card inter_subset_right
      omega
    have hmiss_J : ∀ v ∈ fib j₀, (A \ G.neighborFinset v).card ≤ 4 := fun v hv => by
      have h1 : (A \ G.neighborFinset v).card ≤ (S \ G.neighborFinset v).card :=
        card_le_card (sdiff_subset_sdiff inter_subset_right (Subset.refl _))
      have hS : (S \ G.neighborFinset v).card = S.card - (G.neighborFinset v ∩ S).card := card_sdiff
      have h2 := hJ0_deg v hv
      have h3 : (G.neighborFinset v ∩ S).card ≤ S.card := card_le_card inter_subset_right
      omega
    have hsum_lt : ∑ U ∈ A.powersetCard 2, (Q.filter (fun v => ∀ u ∈ U, ¬ G.Adj u v)).card < 2 * (A.powersetCard 2).card := by
      have hsw : ∑ U ∈ A.powersetCard 2, (Q.filter (fun v => ∀ u ∈ U, ¬ G.Adj u v)).card =
          ∑ v ∈ Q, ((A \ G.neighborFinset v).powersetCard 2).card := by
        have h1 : ∀ U ∈ A.powersetCard 2, (Q.filter (fun v => ∀ u ∈ U, ¬ G.Adj u v)).card =
            ∑ v ∈ Q, if ∀ u ∈ U, ¬ G.Adj u v then 1 else 0 := fun U _ => by rw [card_filter]
        rw [sum_congr rfl h1, sum_comm]
        refine sum_congr rfl fun v _ => ?_
        rw [← card_filter]; congr 1; ext U; simp only [mem_filter, mem_powersetCard]
        constructor
        · rintro ⟨⟨hUA, hU2⟩, hno⟩
          exact ⟨fun u hu => mem_sdiff.mpr ⟨hUA hu, fun h => hno u hu ((G.mem_neighborFinset v u).mp h).symm⟩, hU2⟩
        · rintro ⟨hUsub, hU2⟩
          exact ⟨⟨hUsub.trans sdiff_subset, hU2⟩, fun u hu huv => (mem_sdiff.mp (hUsub hu)).2 ((G.mem_neighborFinset v u).mpr huv.symm)⟩
      rw [hsw, card_powersetCard, sum_union hQ_disj]
      have hX_ub : ∑ v ∈ X.erase x₀, ((A \ G.neighborFinset v).powersetCard 2).card ≤ 11 * Nat.choose 3 2 := by
        calc ∑ v ∈ X.erase x₀, ((A \ G.neighborFinset v).powersetCard 2).card
            = ∑ v ∈ X.erase x₀, Nat.choose (A \ G.neighborFinset v).card 2 := sum_congr rfl fun v _ => card_powersetCard 2 _
          _ ≤ ∑ _v ∈ X.erase x₀, Nat.choose 3 2 := sum_le_sum fun v hv => Nat.choose_le_choose 2 (hmiss_X v hv)
          _ = (X.erase x₀).card * Nat.choose 3 2 := by simp
          _ = 11 * Nat.choose 3 2 := by rw [card_erase_of_mem hx₀X, hX_card]
      have hJ_ub : ∑ v ∈ fib j₀, ((A \ G.neighborFinset v).powersetCard 2).card ≤ 2 * Nat.choose 4 2 := by
        calc ∑ v ∈ fib j₀, ((A \ G.neighborFinset v).powersetCard 2).card
            = ∑ v ∈ fib j₀, Nat.choose (A \ G.neighborFinset v).card 2 := sum_congr rfl fun v _ => card_powersetCard 2 _
          _ ≤ ∑ _v ∈ fib j₀, Nat.choose 4 2 := sum_le_sum fun v hv => Nat.choose_le_choose 2 (hmiss_J v hv)
          _ = (fib j₀).card * Nat.choose 4 2 := by simp
          _ = 2 * Nat.choose 4 2 := by rw [hj₀2]
      have hA45 : Nat.choose 10 2 ≤ Nat.choose A.card 2 := Nat.choose_le_choose 2 hA_card
      exact (Nat.add_le_add hX_ub hJ_ub).trans_lt ((show 11 * Nat.choose 3 2 + 2 * Nat.choose 4 2 < 2 * Nat.choose 10 2 by decide).trans_le (Nat.mul_le_mul_left 2 hA45))
    obtain ⟨U, hUmem, hUQ⟩ : ∃ U ∈ A.powersetCard 2, (Q.filter (fun v => ∀ u ∈ U, ¬ G.Adj u v)).card < 2 := by
      by_contra hall; push Not at hall
      have hge : 2 * (A.powersetCard 2).card ≤ ∑ U ∈ A.powersetCard 2, (Q.filter (fun v => ∀ u ∈ U, ¬ G.Adj u v)).card := by
        calc 2 * (A.powersetCard 2).card = ∑ _U ∈ A.powersetCard 2, 2 := by simp [mul_comm]
          _ ≤ ∑ U ∈ A.powersetCard 2, (Q.filter (fun v => ∀ u ∈ U, ¬ G.Adj u v)).card := sum_le_sum hall
      omega
    obtain ⟨hUA, hU2⟩ := mem_powersetCard.mp hUmem
    let D := insert x₀ U
    have hD_card : D.card ≤ 3 := by dsimp only [D]; have := card_insert_le x₀ U; omega
    have hD_conn : (G.induce (D : Set V)).Connected :=
      connected_insert_star G x₀ U fun u hu => (G.mem_neighborFinset x₀ u).mp (mem_inter.mp (hUA hu)).1
    let R := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
    have hR_sub : R ⊆ insert z (M ∪ Q.filter (fun v => ∀ u ∈ U, ¬ G.Adj u v)) := fun v hv => by
      have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
      by_cases hvz : v = z
      · exact hvz ▸ mem_insert_self _ _
      · by_cases hvS : v ∈ S
        · by_cases hvA : v ∈ A
          · exact absurd ((G.mem_neighborFinset x₀ v).mp (mem_inter.mp hvA).1) (hvno x₀ (mem_insert_self _ _))
          · exact mem_insert_of_mem (mem_union_left _ (mem_sdiff.mpr ⟨hvS, hvA⟩))
        · let i := f ⟨v, hvz, hvS⟩
          have hvi : v ∈ fib i := mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvS⟩, rfl⟩
          have hvQ : v ∈ Q := by
            by_cases hij : i = j₀
            · exact mem_union_right _ (hij ▸ hvi)
            · exact mem_union_left _ (mem_erase.mpr ⟨fun h => hvnotD (h ▸ mem_insert_self _ _), mem_biUnion.mpr ⟨i, mem_erase.mpr ⟨hij, mem_univ i⟩, hvi⟩⟩)
          exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨hvQ, fun u hu => hvno u (mem_insert_of_mem hu)⟩))
    have hR_card : R.card ≤ 4 := by
      have h1 := card_le_card hR_sub; have h2 := card_insert_le z (M ∪ Q.filter (fun v => ∀ u ∈ U, ¬ G.Adj u v))
      have h3 := card_union_le M (Q.filter (fun v => ∀ u ∈ U, ¬ G.Adj u v)); omega
    have habs := cds_absorption G hConn D ⟨x₀, mem_insert_self _ _⟩ hD_conn
    have h20 : 20 ≤ Fintype.card V - D.card - R.card := by omega
    exact (show (20 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h20).trans habs

end WOWII190
