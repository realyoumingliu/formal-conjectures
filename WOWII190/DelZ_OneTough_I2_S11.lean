import WOWII190.DelZ_OneTough_I2_SuperAdd

/-!
# `DelZ_OneTough_I2_S11.lean` — Sharp `a = 0` (`k = s - 1`) closure for `s = 11, 5 ≤ Δ ≤ 9` (0 sorry)
Breaks `(s = 11, Δ = 9)` (`10 * C(9, 3) = 840 > 720`):
1. `I2.card = 1` (single non-singleton fiber `F₀` of size `Δ + 1`):
   - `∃ v₀ ∈ F₀, 3 ≤ |N(v₀) ∩ F₀|` ⇒ `D = {w₀, u₀, v₀}` (`|D| ≤ 3, |R| ≤ Δ - 3`)!
   - `∀ v ∈ F₀, |N(v) ∩ F₀| ≤ 2` ⇒ `∀ v ∈ F₀, |S \ N(v)| ≤ 2`, ANY `U ⊆ S` of size 3 gives `R = ∅`!
2. `2 ≤ I2.card`: `C(x, k) + C(y, k) ≤ C(x + y - 2, k)` (`x, y ≥ 2, k ≥ 3`) gives
   `∑ |F_i| * C(|F_i| - 1, u) ≤ Δ * C(Δ - 1, u)` (`9 * C(8, 3) = 504 < 6 * C(10, 3) = 720`)!
-/

namespace WOWII190
open SimpleGraph Finset Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma choose_add_le_choose_add_sub_two {a b k : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hk : 3 ≤ k) :
    Nat.choose a k + Nat.choose b k ≤ Nat.choose (a + b - 2) k := by
  induction a generalizing k with
  | zero => omega
  | succ a' ih =>
    by_cases ha'1 : a' = 1
    · subst ha'1
      have h0 : Nat.choose 2 k = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [h0, Nat.zero_add, show 1 + 1 + b - 2 = b by omega]
    · have ha'2 : 2 ≤ a' := by omega
      cases k with
      | zero => omega
      | succ k' =>
        cases k' with
        | zero => omega
        | succ k'' =>
          have h1 : Nat.choose a' (k'' + 1) ≤ Nat.choose (a' + b - 2) (k'' + 1) :=
            Nat.choose_le_choose _ (by omega)
          have h2 : Nat.choose a' (k'' + 2) + Nat.choose b (k'' + 2) ≤
              Nat.choose (a' + b - 2) (k'' + 2) :=
            ih ha'2 (by omega : 3 ≤ k'' + 2)
          calc Nat.choose (a' + 1) (k'' + 2) + Nat.choose b (k'' + 2)
              = Nat.choose a' (k'' + 1) + (Nat.choose a' (k'' + 2) + Nat.choose b (k'' + 2)) := by
                  rw [Nat.choose_succ_succ a' (k'' + 1), Nat.add_assoc]
            _ ≤ Nat.choose (a' + b - 2) (k'' + 1) + Nat.choose (a' + b - 2) (k'' + 2) :=
                  Nat.add_le_add h1 h2
            _ = Nat.choose (a' + 1 + b - 2) (k'' + 2) := by
                  rw [show a' + 1 + b - 2 = (a' + b - 2) + 1 by omega,
                      Nat.choose_succ_succ (a' + b - 2) (k'' + 1)]

lemma sum_choose_le_choose_two_add_sum_sub_two {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (f : ι → ℕ) {k : ℕ} (hk : 3 ≤ k) (hf : ∀ i ∈ I, 2 ≤ f i) :
    ∑ i ∈ I, Nat.choose (f i) k ≤ Nat.choose (2 + ∑ i ∈ I, (f i - 2)) k := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    rw [sum_insert ha, sum_insert ha]
    have hfa : 2 ≤ f a := hf a (mem_insert_self a I)
    have hih := ih (fun i hi => hf i (mem_insert_of_mem hi))
    have hstep := choose_add_le_choose_add_sub_two hfa (by omega : 2 ≤ 2 + ∑ i ∈ I, (f i - 2)) hk
    have heq : f a + (2 + ∑ i ∈ I, (f i - 2)) - 2 = 2 + (f a - 2 + ∑ i ∈ I, (f i - 2)) := by omega
    rw [heq] at hstep
    omega

lemma delZ_k_a0_close_sharp (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s Δ u : ℕ}
    (hs4 : 4 ≤ s) (hΔ4 : 4 ≤ Δ) (hΔ_lt : Δ + 2 ≤ s)
    (hu2 : 2 ≤ u) (hu_lt : u < Δ) (hu_le_s : u ≤ s - 1)
    (hI2u : Δ * Nat.choose (Δ - 1) u < (Δ - u) * Nat.choose (s - 1) u)
    (hn : Fintype.card V = 2 * s + Δ)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S) (hSc : S.card = s - 1)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin s) (hf : Function.Surjective f)
    (hno : ∀ x y : {w : V // w ≠ z ∧ w ∉ S}, G.Adj x.1 y.1 → f x = f y) :
    (2 * s : ℝ) ≤ Ls G := by
  classical
  let fib : Fin s → Finset V := fun i =>
    Finset.univ.filter (fun v => ∃ h : v ≠ z ∧ v ∉ S, f ⟨v, h⟩ = i)
  have hfib_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin s)) fib := fun i _ j _ hij =>
    Finset.disjoint_left.mpr fun v h1 h2 => by
      obtain ⟨_, e1⟩ := (mem_filter.mp h1).2; obtain ⟨_, e2⟩ := (mem_filter.mp h2).2
      exact hij (e1.symm.trans e2)
  have hfib_ne : ∀ i : Fin s, 1 ≤ (fib i).card := fun i => by
    obtain ⟨⟨v, hvz, hvS⟩, hfv⟩ := hf i
    exact card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvS⟩, hfv⟩⟩
  have hfib_un : (Finset.univ.biUnion fib) ∪ insert z S = Finset.univ := by
    ext v; simp only [mem_union, mem_biUnion, mem_univ, true_and, mem_insert, iff_true]
    by_cases hvz : v = z
    · exact Or.inr (Or.inl hvz)
    · by_cases hvS : v ∈ S
      · exact Or.inr (Or.inr hvS)
      · exact Or.inl ⟨f ⟨v, hvz, hvS⟩, mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvS⟩, rfl⟩⟩
  have hfib_disj_zS : Disjoint (Finset.univ.biUnion fib) (insert z S) :=
    Finset.disjoint_left.mpr fun v h1 h2 => by
      obtain ⟨_, _, hvf⟩ := mem_biUnion.mp h1; obtain ⟨⟨hvz, hvS⟩, _⟩ := (mem_filter.mp hvf).2
      rcases mem_insert.mp h2 with rfl | hS; exact hvz rfl; exact hvS hS
  have hfib_sum : ∑ i : Fin s, (fib i).card = s + Δ := by
    have h := congrArg Finset.card hfib_un
    rw [card_union_of_disjoint hfib_disj_zS, card_biUnion hfib_disj, card_insert_of_notMem hzS, card_univ] at h
    omega
  let I1 := Finset.univ.filter (fun i : Fin s => (fib i).card = 1)
  let I2 := Finset.univ.filter (fun i : Fin s => 2 ≤ (fib i).card)
  have hI_disj : Disjoint I1 I2 := Finset.disjoint_left.mpr fun i h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hI_un : I1 ∪ I2 = Finset.univ := by
    ext i; simp only [I1, I2, mem_union, mem_filter, mem_univ, true_and, iff_true]
    have := hfib_ne i; omega
  have hsum_excess : ∑ i ∈ I2, ((fib i).card - 1) = Δ := by
    have h1 : ∑ i : Fin s, ((fib i).card - 1) = Δ := by
      have h2 : ∑ i : Fin s, ((fib i).card - 1 + 1) = ∑ i : Fin s, (fib i).card :=
        sum_congr rfl fun i _ => Nat.sub_add_cancel (hfib_ne i)
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h2
      omega
    rw [← hI_un, sum_union hI_disj] at h1
    have hI1z : ∑ i ∈ I1, ((fib i).card - 1) = 0 := sum_eq_zero fun i hi => by have := (mem_filter.mp hi).2; omega
    omega
  have hI2_le_Δ : I2.card ≤ Δ := by
    calc I2.card = ∑ _i ∈ I2, 1 := by simp
      _ ≤ ∑ i ∈ I2, ((fib i).card - 1) := sum_le_sum fun i hi => by have := (mem_filter.mp hi).2; omega
      _ = Δ := hsum_excess
  have hI1_ne : I1.Nonempty := card_pos.mp (by
    have h := congrArg Finset.card hI_un
    rw [card_union_of_disjoint hI_disj, card_univ, Fintype.card_fin] at h; omega)
  have hI2_ne : I2.Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    rw [hemp, sum_empty] at hsum_excess; omega
  have hsing_all : ∀ i ∈ I1, ∀ w ∈ fib i, ∀ x ∈ insert z S, G.Adj w x := fun i hi w hw => by
    obtain ⟨⟨hwz, hwS⟩, hfw⟩ := (mem_filter.mp hw).2
    have hsub : G.neighborFinset w ⊆ insert z S := fun x hx => by
      have hadj := (G.mem_neighborFinset w x).mp hx
      by_cases hxz : x = z
      · exact hxz ▸ mem_insert_self z S
      · by_cases hxS : x ∈ S
        · exact mem_insert_of_mem hxS
        · have hx_fi : x ∈ fib i := mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨w, hwz, hwS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfw⟩
          have h1 : (fib i).card = 1 := (mem_filter.mp hi).2
          have hwx : x = w := by
            by_contra hne
            have hpair : ({w, x} : Finset V) ⊆ fib i := insert_subset hw (singleton_subset_iff.mpr hx_fi)
            have := (card_pair (Ne.symm hne)).symm.trans_le (card_le_card hpair); omega
          exact absurd hwx hadj.ne.symm
    have hdeg := hrest w hwz; rw [← G.card_neighborFinset_eq_degree] at hdeg
    have heq : G.neighborFinset w = insert z S := eq_of_subset_of_card_le hsub (by rw [card_insert_of_notMem hzS]; omega)
    intro x hx; exact (G.mem_neighborFinset w x).mp (heq ▸ hx)
  obtain ⟨i₀, hi₀I1⟩ := hI1_ne
  obtain ⟨w₀, hw₀⟩ := card_pos.mp (hfib_ne i₀)
  by_cases hI2_one : I2.card = 1
  · obtain ⟨j₀, hj₀_eq⟩ := card_eq_one.mp hI2_one
    have hj₀I2 : j₀ ∈ I2 := hj₀_eq ▸ mem_singleton_self j₀
    have hF0_card : (fib j₀).card = Δ + 1 := by
      rw [hj₀_eq, sum_singleton] at hsum_excess
      have := hfib_ne j₀; omega
    have hother_sing : ∀ v : V, v ≠ z → v ∉ S → v ∉ fib j₀ → ∀ x ∈ insert z S, G.Adj v x := fun v hvz hvS hvF => by
      let i := f ⟨v, hvz, hvS⟩
      have hiI1 : i ∈ I1 := by
        have hne : i ≠ j₀ := fun h => hvF (mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvS⟩, h⟩)
        have : i ∉ I2 := by rw [hj₀_eq, mem_singleton]; exact hne
        have := mem_union.mp (hI_un.symm ▸ mem_univ i); exact this.resolve_right ‹i ∉ I2›
      exact hsing_all i hiI1 v (mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvS⟩, rfl⟩)
    by_cases hdeg3 : ∃ v₀ ∈ fib j₀, 3 ≤ (G.neighborFinset v₀ ∩ fib j₀).card
    · obtain ⟨v₀, hv₀F, hv₀3⟩ := hdeg3
      obtain ⟨⟨hv₀z, hv₀S⟩, hfv₀⟩ := (mem_filter.mp hv₀F).2
      have hv₀_hasS : (G.neighborFinset v₀ ∩ S).Nonempty := by
        by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
        have hsub : G.neighborFinset v₀ ⊆ insert z ((fib j₀).erase v₀) := fun x hx => by
          have hadj := (G.mem_neighborFinset v₀ x).mp hx
          by_cases hxz : x = z
          · exact hxz ▸ mem_insert_self _ _
          · by_cases hxS : x ∈ S
            · exfalso; exact notMem_empty x (hemp ▸ mem_inter.mpr ⟨hx, hxS⟩)
            · exact mem_insert_of_mem (mem_erase.mpr ⟨hadj.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
                (hno ⟨v₀, hv₀z, hv₀S⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfv₀⟩⟩)
        have h1 := (card_le_card hsub).trans (card_insert_le _ _)
        rw [card_erase_of_mem hv₀F] at h1
        have hpos : 1 ≤ (fib j₀).card := hfib_ne j₀
        have hdeg := hrest v₀ hv₀z; rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
      obtain ⟨u₀, hu₀⟩ := hv₀_hasS
      have hu₀S : u₀ ∈ S := (mem_inter.mp hu₀).2
      have hv₀u₀ : G.Adj v₀ u₀ := (G.mem_neighborFinset v₀ u₀).mp (mem_inter.mp hu₀).1
      have hw₀u₀ : G.Adj w₀ u₀ := hsing_all i₀ hi₀I1 w₀ hw₀ u₀ (mem_insert_of_mem hu₀S)
      let D : Finset V := {w₀, u₀, v₀}
      have hD_card : D.card ≤ 3 := by
        dsimp only [D]
        have h1 := card_insert_le w₀ ({u₀, v₀} : Finset V); have h2 := card_insert_le u₀ ({v₀} : Finset V); simp at h2; omega
      have hD_conn : (G.induce (D : Set V)).Connected :=
        connected_insert_of_adj G {u₀, v₀} (connected_insert_star G u₀ {v₀} fun x hx => by rw [mem_singleton.mp hx]; exact hv₀u₀.symm)
          w₀ u₀ (mem_insert_self _ _) hw₀u₀.symm
      let R := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
      let Cov := insert v₀ (G.neighborFinset v₀ ∩ fib j₀)
      have hCov_sub : Cov ⊆ fib j₀ := insert_subset hv₀F inter_subset_right
      have hCov_ge4 : 4 ≤ Cov.card := by
        dsimp only [Cov]
        rw [card_insert_of_notMem (fun h => G.loopless.irrefl v₀ ((G.mem_neighborFinset v₀ v₀).mp (mem_inter.mp h).1))]; omega
      have hR_sub : R ⊆ fib j₀ \ Cov := fun v hv => by
        have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2
        have hvno := (mem_filter.mp hv).2
        have hvF : v ∈ fib j₀ := by
          by_contra hvnotF
          by_cases hvz : v = z
          · exact hvno w₀ (mem_insert_self _ _) (hvz ▸ hsing_all i₀ hi₀I1 w₀ hw₀ z (mem_insert_self z S))
          · by_cases hvS : v ∈ S
            · exact hvno w₀ (mem_insert_self _ _) (hsing_all i₀ hi₀I1 w₀ hw₀ v (mem_insert_of_mem hvS))
            · exact hvno u₀ (mem_insert_of_mem (mem_insert_self _ _)) (hother_sing v hvz hvS hvnotF u₀ (mem_insert_of_mem hu₀S)).symm
        refine mem_sdiff.mpr ⟨hvF, fun hvCov => ?_⟩
        rcases mem_insert.mp hvCov with rfl | hvN
        · exact hvnotD (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
        · exact hvno v₀ (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))) ((G.mem_neighborFinset v₀ v).mp (mem_inter.mp hvN).1)
      have hR_le : R.card ≤ Δ - 3 := by
        have h1 := card_le_card hR_sub; rw [card_sdiff, inter_eq_left.mpr hCov_sub] at h1; omega
      have habs := cds_absorption G hConn D ⟨w₀, mem_insert_self _ _⟩ hD_conn
      have h2s : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
      exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s).trans habs
    · push Not at hdeg3
      obtain ⟨U, hUPu⟩ := card_pos.mp (show 0 < (S.powersetCard 3).card by
        rw [card_powersetCard, hSc]; exact Nat.choose_pos (by omega))
      obtain ⟨hUsub, hU3⟩ := mem_powersetCard.mp hUPu
      obtain ⟨u₀, hu₀U⟩ := card_pos.mp (by omega : 0 < U.card)
      let D : Finset V := insert w₀ U
      have hD_card : D.card ≤ 4 := by dsimp only [D]; have := card_insert_le w₀ U; omega
      have hD_conn : (G.induce (D : Set V)).Connected :=
        connected_insert_star G w₀ U fun x hx => hsing_all i₀ hi₀I1 w₀ hw₀ x (mem_insert_of_mem (hUsub hx))
      have hR_empty : (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v) = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro v hv
        have hvno := (mem_filter.mp hv).2
        by_cases hvz : v = z
        · exact hvno w₀ (mem_insert_self _ _) (hvz ▸ hsing_all i₀ hi₀I1 w₀ hw₀ z (mem_insert_self z S))
        · by_cases hvS : v ∈ S
          · exact hvno w₀ (mem_insert_self _ _) (hsing_all i₀ hi₀I1 w₀ hw₀ v (mem_insert_of_mem hvS))
          · by_cases hvF : v ∈ fib j₀
            · obtain ⟨⟨_, _⟩, hfv⟩ := (mem_filter.mp hvF).2
              have hsub : G.neighborFinset v ⊆ (G.neighborFinset v ∩ fib j₀) ∪ insert z (G.neighborFinset v ∩ S) := fun x hx => by
                have hadj := (G.mem_neighborFinset v x).mp hx
                by_cases hxz : x = z
                · exact mem_union_right _ (hxz ▸ mem_insert_self _ _)
                · by_cases hxS : x ∈ S
                  · exact mem_union_right _ (mem_insert_of_mem (mem_inter.mpr ⟨hx, hxS⟩))
                  · exact mem_union_left _ (mem_inter.mpr ⟨hx, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
                      (hno ⟨v, hvz, hvS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfv⟩⟩)
              have h1 := (card_le_card hsub).trans (card_union_le _ _)
              have h2 := card_insert_le z (G.neighborFinset v ∩ S)
              have h3 := hdeg3 v hvF
              have hdeg := hrest v hvz; rw [← G.card_neighborFinset_eq_degree] at hdeg
              have hleS : (G.neighborFinset v ∩ S).card ≤ S.card := card_le_card inter_subset_right
              have hmiss : (S \ G.neighborFinset v).card ≤ 2 := by rw [card_sdiff]; omega
              obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (U \ (S \ G.neighborFinset v)).card by
                have hle : (U ∩ (S \ G.neighborFinset v)).card ≤ (S \ G.neighborFinset v).card := card_le_card inter_subset_right
                rw [card_sdiff, inter_comm]; omega)
              have huU : u ∈ U := (mem_sdiff.mp hu).1
              have huv : G.Adj u v := by
                by_contra hnuv
                exact (mem_sdiff.mp hu).2 (mem_sdiff.mpr ⟨hUsub huU, fun h => hnuv ((G.mem_neighborFinset v u).mp h).symm⟩)
              exact hvno u (mem_insert_of_mem huU) huv
            · exact hvno u₀ (mem_insert_of_mem hu₀U) (hother_sing v hvz hvS hvF u₀ (mem_insert_of_mem (hUsub hu₀U))).symm
      have habs := cds_absorption G hConn D ⟨w₀, mem_insert_self _ _⟩ hD_conn
      have hR0 : ((Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)).card = 0 := by rw [hR_empty, card_empty]
      have h2s : 2 * s ≤ Fintype.card V - D.card - ((Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)).card := by omega
      exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - ((Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)).card : ℕ) : ℝ) by exact_mod_cast h2s).trans habs
  · have hI2_ge2 : 2 ≤ I2.card := by have := hI2_ne.card_pos; omega
    let R := I2.biUnion fib
    have hR_disj : Set.PairwiseDisjoint (I2 : Set (Fin s)) fib := fun i _ j _ hij => hfib_disj (mem_univ i) (mem_univ j) hij
    have hfib_degS : ∀ i ∈ I2, ∀ v ∈ fib i, (S \ G.neighborFinset v).card ≤ (fib i).card - 1 := fun i hi v hvi => by
      obtain ⟨⟨hvz, hvS⟩, hfv⟩ := (mem_filter.mp hvi).2
      have hsub : G.neighborFinset v ⊆ (fib i).erase v ∪ insert z (G.neighborFinset v ∩ S) := fun x hx => by
        have hadj := (G.mem_neighborFinset v x).mp hx
        by_cases hxz : x = z
        · exact mem_union_right _ (hxz ▸ mem_insert_self _ _)
        · by_cases hxS : x ∈ S
          · exact mem_union_right _ (mem_insert_of_mem (mem_inter.mpr ⟨hx, hxS⟩))
          · exact mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
              (hno ⟨v, hvz, hvS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfv⟩⟩)
      have h1 := (card_le_card hsub).trans (card_union_le _ _)
      have h2 := card_insert_le z (G.neighborFinset v ∩ S)
      have hpos : 1 ≤ (fib i).card := hfib_ne i
      have hdeg := hrest v hvz; rw [← G.card_neighborFinset_eq_degree] at hdeg
      have hleS : (G.neighborFinset v ∩ S).card ≤ S.card := card_le_card inter_subset_right
      rw [card_erase_of_mem hvi] at h1
      rw [card_sdiff]; omega
    have hsum_R_le : ∑ v ∈ R, ((S \ G.neighborFinset v).powersetCard u).card ≤ Δ * Nat.choose (Δ - 1) u := by
      have h1 : ∑ v ∈ R, ((S \ G.neighborFinset v).powersetCard u).card =
          ∑ i ∈ I2, ∑ v ∈ fib i, ((S \ G.neighborFinset v).powersetCard u).card := sum_biUnion hR_disj
      rw [h1]
      have h2 : ∑ i ∈ I2, ∑ v ∈ fib i, ((S \ G.neighborFinset v).powersetCard u).card ≤
          ∑ i ∈ I2, (fib i).card * Nat.choose ((fib i).card - 1) u :=
        sum_le_sum fun i hi => by
          calc ∑ v ∈ fib i, ((S \ G.neighborFinset v).powersetCard u).card
              = ∑ v ∈ fib i, Nat.choose (S \ G.neighborFinset v).card u := sum_congr rfl fun v _ => card_powersetCard u _
            _ ≤ ∑ _v ∈ fib i, Nat.choose ((fib i).card - 1) u := sum_le_sum fun v hv => Nat.choose_le_choose u (hfib_degS i hi v hv)
            _ = (fib i).card * Nat.choose ((fib i).card - 1) u := by simp
      have h3 : ∑ i ∈ I2, (fib i).card * Nat.choose ((fib i).card - 1) u =
          (u + 1) * ∑ i ∈ I2, Nat.choose (fib i).card (u + 1) := by
        rw [mul_sum]; refine sum_congr rfl fun i hi => mul_choose_pred_eq (hfib_ne i)
      have hsum_sub2 : 2 + ∑ i ∈ I2, ((fib i).card - 2) ≤ Δ := by
        have hadd : ∑ i ∈ I2, ((fib i).card - 2 + 1) = ∑ i ∈ I2, ((fib i).card - 1) :=
          sum_congr rfl fun i hi => by have := (mem_filter.mp hi).2; omega
        rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, hsum_excess] at hadd; omega
      have h4 : (u + 1) * ∑ i ∈ I2, Nat.choose (fib i).card (u + 1) ≤ (u + 1) * Nat.choose Δ (u + 1) := by
        refine Nat.mul_le_mul_left (u + 1) ?_
        exact (sum_choose_le_choose_two_add_sum_sub_two I2 (fun i => (fib i).card) (by omega)
          (fun i hi => (mem_filter.mp hi).2)).trans (Nat.choose_le_choose (u + 1) hsum_sub2)
      have h5 : (u + 1) * Nat.choose Δ (u + 1) = Δ * Nat.choose (Δ - 1) u := (mul_choose_pred_eq (by omega : 1 ≤ Δ)).symm
      omega
    let Pu := S.powersetCard u
    let miss (U : Finset V) := R.filter (fun v => ∀ x ∈ U, ¬ G.Adj x v)
    have hsum_eq : ∑ U ∈ Pu, (miss U).card = ∑ v ∈ R, ((S \ G.neighborFinset v).powersetCard u).card := by
      have h1 : ∀ U ∈ Pu, (miss U).card = ∑ v ∈ R, if U ⊆ S \ G.neighborFinset v then 1 else 0 := fun U hU => by
        have hUsub := (mem_powersetCard.mp hU).1
        rw [card_filter]; refine sum_congr rfl fun v _ => ?_
        have hiff : (∀ x ∈ U, ¬ G.Adj x v) ↔ U ⊆ S \ G.neighborFinset v :=
          ⟨fun h x hx => mem_sdiff.mpr ⟨hUsub hx, fun hxv => h x hx ((G.mem_neighborFinset v x).mp hxv).symm⟩,
           fun h x hx hxv => (mem_sdiff.mp (h hx)).2 ((G.mem_neighborFinset v x).mpr hxv.symm)⟩
        simp [hiff]
      rw [sum_congr rfl h1, sum_comm]; refine sum_congr rfl fun v _ => ?_
      have h2 : (S \ G.neighborFinset v).powersetCard u = Pu.filter (fun U => U ⊆ S \ G.neighborFinset v) := by
        ext U; simp only [Pu, mem_powersetCard, mem_filter]
        exact ⟨fun ⟨hs, hc⟩ => ⟨⟨hs.trans sdiff_subset, hc⟩, hs⟩, fun ⟨⟨_, hc⟩, hs⟩ => ⟨hs, hc⟩⟩
      rw [h2, card_filter]
    have hexU : ∃ U ∈ Pu, (miss U).card < Δ - u := by
      by_contra hall; push Not at hall
      have hge : (Δ - u) * Pu.card ≤ ∑ U ∈ Pu, (miss U).card := by
        calc (Δ - u) * Pu.card = ∑ _U ∈ Pu, (Δ - u) := by simp [mul_comm]
          _ ≤ ∑ U ∈ Pu, (miss U).card := sum_le_sum hall
      have hPu : Pu.card = Nat.choose (s - 1) u := by dsimp only [Pu]; rw [card_powersetCard, hSc]
      rw [hPu, hsum_eq] at hge
      omega
    obtain ⟨U, hUPu, hmiss_lt⟩ := hexU
    obtain ⟨hUsub, hUc⟩ := mem_powersetCard.mp hUPu
    obtain ⟨u₀, hu₀U⟩ := card_pos.mp (by omega : 0 < U.card)
    let D : Finset V := insert w₀ U
    have hD_card : D.card ≤ u + 1 := by dsimp only [D]; have := card_insert_le w₀ U; omega
    have hD_conn : (G.induce (D : Set V)).Connected :=
      connected_insert_star G w₀ U fun x hx => hsing_all i₀ hi₀I1 w₀ hw₀ x (mem_insert_of_mem (hUsub hx))
    let Rd := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
    have hRd_sub : Rd ⊆ miss U := fun v hv => by
      have hvno := (mem_filter.mp hv).2
      have hvR : v ∈ R := by
        by_contra hvnotR
        by_cases hvz : v = z
        · exact hvno w₀ (mem_insert_self _ _) (hvz ▸ hsing_all i₀ hi₀I1 w₀ hw₀ z (mem_insert_self z S))
        · by_cases hvS : v ∈ S
          · exact hvno w₀ (mem_insert_self _ _) (hsing_all i₀ hi₀I1 w₀ hw₀ v (mem_insert_of_mem hvS))
          · let i := f ⟨v, hvz, hvS⟩
            have hiI1 : i ∈ I1 := by
              have : i ∉ I2 := fun hi2 => hvnotR (mem_biUnion.mpr ⟨i, hi2, mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvS⟩, rfl⟩⟩)
              exact (mem_union.mp (hI_un.symm ▸ mem_univ i)).resolve_right this
            exact hvno u₀ (mem_insert_of_mem hu₀U) (hsing_all i hiI1 v (mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvS⟩, rfl⟩) u₀
              (mem_insert_of_mem (hUsub hu₀U))).symm
      exact mem_filter.mpr ⟨hvR, fun x hx => hvno x (mem_insert_of_mem hx)⟩
    have hRd_le : Rd.card ≤ (miss U).card := card_le_card hRd_sub
    have habs := cds_absorption G hConn D ⟨w₀, mem_insert_self _ _⟩ hD_conn
    have h2s : 2 * s ≤ Fintype.card V - D.card - Rd.card := by omega
    exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - Rd.card : ℕ) : ℝ) by exact_mod_cast h2s).trans habs

/-- **Complete `s = 11, 5 ≤ Δ ≤ 9, a = 0` (`k = 10`) closure (0 sorry)!** -/
lemma delZ_k_a0_close_s11 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {Δ : ℕ}
    (hΔ5 : 5 ≤ Δ) (hΔ9 : Δ ≤ 9) (hn : Fintype.card V = 2 * 11 + Δ)
    (hrest : ∀ v : V, v ≠ z → 11 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S) (hSc : S.card = 10)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 11) (hf : Function.Surjective f)
    (hno : ∀ x y : {w : V // w ≠ z ∧ w ∉ S}, G.Adj x.1 y.1 → f x = f y) :
    (22 : ℝ) ≤ Ls G := by
  have hcheck : ∀ Δ ∈ List.range' 5 5, Δ * Nat.choose (Δ - 1) 3 < (Δ - 3) * Nat.choose 10 3 := by decide
  have h22 := delZ_k_a0_close_sharp G hConn z (s := 11) (Δ := Δ) (u := 3)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (hcheck Δ (List.mem_range'.mpr ⟨Δ - 5, by omega, by omega⟩)) hn hrest S hzS hSc f hf hno
  norm_num at h22; exact h22

end WOWII190
