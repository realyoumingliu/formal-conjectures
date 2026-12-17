import WOWII190.R38_S4_KCells12

/-!
# `R38_S4_KCells13.lean` — `s = 4`, `k = 3`, `n = 11`: the `(2,2,2,1)` sub-cell

`n = 11, |S| = 3, T = S ∪ {z}` (`|T| = 4`), 4 fibres with `Σ |F_i| = 7`.
This file closes the sub-cell in which **every fibre has at most 2 vertices**
(fibre multiset `(2,2,2,1)`):

* `s4_tdisc_k3_n11_fib_le2_contra` — all fibres `≤ 2` ⇒ `False` (contradicting
  `Ls G < 8`), via the 3-vertex CDS `D = {a, t₁, t₂}`: `a` is a singleton fibre
  (hence adjacent to all of `T` by `s4_tdisc_singleton_univ`), and every other fibre
  vertex `v` has `|N(v) ∩ T| ≥ 3 > |T ∖ {t₁,t₂}|`, so `D` dominates.

Also `s4y_two_subset_exists` — the 2-subset pigeonhole needed by the sibling cells
(`(3,2,1,1)` and `(4,1,1,1)`): a 4-set has 6 two-subsets, so a family of at most 3
two-subsets of it misses one.

0 sorry, no `native_decide`, axioms ⊆ {propext, Classical.choice, Quot.sound}.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### 0. Two small helpers -/

private lemma s4y_singleton_connected (G : SimpleGraph V) (a : V) :
    IsConnectedSet G {a} := by
  refine ⟨⟨a, Finset.mem_singleton_self a⟩, ?_⟩
  intro x hx y hy
  rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
  exact reachIn_refl (Finset.mem_singleton_self a)

/-- **2-subset pigeonhole**: `T` with `|T| = 4` has `6` two-subsets; a family `bad` of
at most `3` two-subsets of `T` misses some two-subset of `T`. -/
theorem s4y_two_subset_exists (T : Finset V) (hT : T.card = 4)
    (bad : Finset (Finset V)) (hbad : bad.card ≤ 3)
    (hsub : ∀ C ∈ bad, C ⊆ T ∧ C.card = 2) :
    ∃ H ⊆ T, H.card = 2 ∧ H ∉ bad := by
  classical
  have h1 : (T.powersetCard 2).card = 6 := by
    rw [Finset.card_powersetCard, hT]
    decide
  have h2 : bad ⊆ T.powersetCard 2 := fun C hC =>
    Finset.mem_powersetCard.mpr (hsub C hC)
  have hpos : 0 < ((T.powersetCard 2) \ bad).card := by
    rw [Finset.card_sdiff_of_subset h2]
    omega
  obtain ⟨H, hH⟩ := Finset.card_pos.mp hpos
  have hH' := Finset.mem_sdiff.mp hH
  obtain ⟨hHT, hHc⟩ := Finset.mem_powersetCard.mp hH'.1
  exact ⟨H, hHT, hHc, hH'.2⟩

/-! ### 1. Fibre-vertex `T`-degree bound -/

/-- For a fibre vertex `v` (`v ∉ T`) in fibre `F`: `|F| + |N(v) ∩ T| ≥ 5`
(`deg v ≥ 4`, `N(v) ⊆ F ∪ T`, `v ∉ N(v)`). -/
private lemma s4y_fiber_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (v : V) (hvz : v ≠ z) (hvS : v ∉ S) :
    5 ≤ (delZ_s4_cutFiber z S f (f ⟨v, hvz, hvS⟩)).card
      + (G.neighborFinset v ∩ (S ∪ {z})).card := by
  classical
  set j : Fin (S.card + 1) := f ⟨v, hvz, hvS⟩ with hjdef
  have hmem : v ∈ delZ_s4_cutFiber z S f j :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨hvz, hvS⟩, rfl⟩
  have hNsub : G.neighborFinset v ⊆ delZ_s4_cutFiber z S f j ∪ (S ∪ {z}) := by
    intro w hw
    have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
    rcases delZ_s4_cutFiber_closed G z S f hno j v hmem w hadj with h | h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ h)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))
  have hsubAB : G.neighborFinset v ⊆
      (G.neighborFinset v ∩ delZ_s4_cutFiber z S f j)
        ∪ (G.neighborFinset v ∩ (S ∪ {z})) := by
    intro w hw
    rcases Finset.mem_union.mp (hNsub hw) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw, h⟩)
  have hAle : (G.neighborFinset v ∩ delZ_s4_cutFiber z S f j).card
      ≤ (delZ_s4_cutFiber z S f j).card - 1 := by
    have hsube : G.neighborFinset v ∩ delZ_s4_cutFiber z S f j
        ⊆ (delZ_s4_cutFiber z S f j).erase v := by
      intro x hx
      have hx1 := (Finset.mem_inter.mp hx).1
      have hx2 := (Finset.mem_inter.mp hx).2
      exact Finset.mem_erase.mpr
        ⟨fun h => G.loopless.irrefl v (h ▸ (G.mem_neighborFinset v x).mp hx1), hx2⟩
    calc (G.neighborFinset v ∩ delZ_s4_cutFiber z S f j).card
        ≤ ((delZ_s4_cutFiber z S f j).erase v).card := Finset.card_le_card hsube
      _ = (delZ_s4_cutFiber z S f j).card - 1 := Finset.card_erase_of_mem hmem
  have hfibpos : 1 ≤ (delZ_s4_cutFiber z S f j).card := Finset.card_pos.mpr ⟨v, hmem⟩
  have hdeg : 4 ≤ (G.neighborFinset v).card := by
    rw [G.card_neighborFinset_eq_degree]; exact hrest v hvz
  have hcle : (G.neighborFinset v).card
      ≤ (G.neighborFinset v ∩ delZ_s4_cutFiber z S f j).card
        + (G.neighborFinset v ∩ (S ∪ {z})).card :=
    le_trans (Finset.card_le_card hsubAB) (Finset.card_union_le _ _)
  omega

/-! ### 2. The `(2,2,2,1)` sub-cell: all fibres `≤ 2` -/

/-- **`n = 11`, `|S| = 3`, all fibres `≤ 2`** (multiset `(2,2,2,1)`): contradiction with
`Ls G < 8` via the 3-vertex CDS `D = {a, t₁, t₂}`. -/
theorem s4_tdisc_k3_n11_fib_le2_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hLs : Ls G < 8) (hn : Fintype.card V = 11)
    (S : Finset V) (hzS : z ∉ S) (hS3 : S.card = 3)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hle2 : ∀ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card ≤ 2) : False := by
  classical
  have hTcard : (S ∪ {z}).card = 4 := by
    have hdisj : Disjoint S ({z} : Finset V) :=
      Finset.disjoint_left.mpr (fun x hx hxz => hzS (Finset.mem_singleton.mp hxz ▸ hx))
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton, hS3]
  have hfib_ge1 : ∀ i : Fin (S.card + 1), 1 ≤ (delZ_s4_cutFiber z S f i).card := fun i =>
    Finset.card_pos.mpr (delZ_s4_cutFiber_nonempty z S f hf i)
  have hsum : ∑ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card = 7 := by
    have h := delZ_s4_cutFiber_sum_card z S f hzS
    omega
  -- some fibre is a singleton
  have hex1 : ∃ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card = 1 := by
    by_contra hc
    push Not at hc
    have hge2 : ∀ i : Fin (S.card + 1), 2 ≤ (delZ_s4_cutFiber z S f i).card := fun i => by
      have h1 := hfib_ge1 i
      have h2 := hc i
      omega
    have hle : ∑ i : Fin (S.card + 1), (2 : ℕ) ≤ ∑ i : Fin (S.card + 1),
        (delZ_s4_cutFiber z S f i).card := Finset.sum_le_sum fun i _ => hge2 i
    have hcnt : ∑ i : Fin (S.card + 1), (2 : ℕ) = 8 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hS3]
      rfl
    omega
  obtain ⟨i0, hi0⟩ := hex1
  obtain ⟨a, haeq⟩ := Finset.card_eq_one.mp hi0
  have haF : a ∈ delZ_s4_cutFiber z S f i0 := by rw [haeq]; exact Finset.mem_singleton_self a
  have haT : ∀ t ∈ S ∪ {z}, G.Adj a t :=
    s4_tdisc_singleton_univ G z hrest S hzS f hno i0 a haeq hS3
  have haz : a ≠ z := fun h => delZ_s4_cutFiber_not_mem_z z S f i0 (h ▸ haF)
  have haS : a ∉ S := fun h =>
    Finset.disjoint_left.mp (delZ_s4_cutFiber_disjoint_S z S f i0) haF h
  have ha_notT : a ∉ S ∪ {z} := fun h => by
    rcases Finset.mem_union.mp h with h1 | h1
    · exact haS h1
    · exact haz (Finset.mem_singleton.mp h1)
  -- two distinct vertices of `T`
  obtain ⟨t1, ht1⟩ := Finset.card_pos.mp (by omega : 0 < (S ∪ {z}).card)
  have hTerase : ((S ∪ {z}).erase t1).card = 3 := by
    rw [Finset.card_erase_of_mem ht1, hTcard]
  obtain ⟨t2, ht2e⟩ := Finset.card_pos.mp (by omega : 0 < ((S ∪ {z}).erase t1).card)
  have ht2 : t2 ∈ S ∪ {z} := (Finset.mem_erase.mp ht2e).2
  have ht21 : t2 ≠ t1 := (Finset.mem_erase.mp ht2e).1
  -- the 3-vertex candidate set
  let D : Finset V := insert t2 (insert t1 {a})
  have haD : a ∈ D :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self a))
  have ht1D : t1 ∈ D := Finset.mem_insert_of_mem (Finset.mem_insert_self t1 {a})
  have ht2D : t2 ∈ D := Finset.mem_insert_self t2 _
  have hDcard : D.card ≤ Fintype.card V - 8 := by
    have hA := Finset.card_insert_le t2 (insert t1 {a})
    have hB := Finset.card_insert_le t1 ({a} : Finset V)
    simp only [Finset.card_singleton] at hB
    have hle3 : (insert t2 (insert t1 ({a} : Finset V))).card ≤ 3 := by omega
    rw [hn]
    exact hle3
  have hDconn : IsConnectedSet G D := by
    have h0 : IsConnectedSet G {a} := s4y_singleton_connected G a
    have h1 : IsConnectedSet G (insert t1 {a}) :=
      isConnectedSet_insert_of_adj G h0 (Finset.mem_singleton_self a) (haT t1 ht1).symm
    exact isConnectedSet_insert_of_adj G h1
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self a)) (haT t2 ht2).symm
  have hDdom : IsDomSet G D := by
    intro w
    by_cases hwT : w ∈ S ∪ {z}
    · refine ⟨a, haD, ?_⟩
      show a ∈ closedN G w
      exact Finset.mem_insert_of_mem ((G.mem_neighborFinset w a).mpr (haT w hwT).symm)
    · by_cases hwa : w = a
      · refine ⟨a, haD, ?_⟩
        show a ∈ closedN G w
        rw [← hwa]
        exact Finset.mem_insert_self w _
      · have hwz : w ≠ z := fun h =>
          hwT (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))
        have hwS : w ∉ S := fun h => hwT (Finset.mem_union_left _ h)
        have hb := s4y_fiber_bound G z hrest S hzS f hno w hwz hwS
        have hle := hle2 (f ⟨w, hwz, hwS⟩)
        have hnt : 3 ≤ (G.neighborFinset w ∩ (S ∪ {z})).card := by omega
        -- some `t ∈ {t₁,t₂}` is adjacent to `w`
        have hex : ∃ t ∈ (G.neighborFinset w ∩ (S ∪ {z})), t = t1 ∨ t = t2 := by
          by_contra hno'
          have hsub : G.neighborFinset w ∩ (S ∪ {z}) ⊆ (S ∪ {z}) \ {t1, t2} := by
            intro x hx
            obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
            refine Finset.mem_sdiff.mpr ⟨hx2, ?_⟩
            intro hx12
            rcases Finset.mem_insert.mp hx12 with h | h
            · exact hno' ⟨x, Finset.mem_inter.mpr ⟨hx1, hx2⟩, Or.inl h⟩
            · exact hno' ⟨x, Finset.mem_inter.mpr ⟨hx1, hx2⟩, Or.inr (Finset.mem_singleton.mp h)⟩
          have hc12 : ({t1, t2} : Finset V).card = 2 := Finset.card_pair ht21.symm
          have hsub12 : ({t1, t2} : Finset V) ⊆ S ∪ {z} := by
            intro x hx
            rcases Finset.mem_insert.mp hx with h | h
            · rw [h]; exact ht1
            · rw [Finset.mem_singleton.mp h]; exact ht2
          have hcard' : ((S ∪ {z}) \ {t1, t2}).card = 2 := by
            rw [Finset.card_sdiff_of_subset hsub12, hTcard, hc12]
          have := Finset.card_le_card hsub
          omega
        obtain ⟨t, ht, htx⟩ := hex
        have hwt : G.Adj w t := (G.mem_neighborFinset w t).mp (Finset.mem_inter.mp ht).1
        rcases htx with h | h
        · refine ⟨t1, ht1D, ?_⟩
          show t1 ∈ closedN G w
          rw [← h]
          exact Finset.mem_insert_of_mem ((G.mem_neighborFinset w t).mpr hwt)
        · refine ⟨t2, ht2D, ?_⟩
          show t2 ∈ closedN G w
          rw [← h]
          exact Finset.mem_insert_of_mem ((G.mem_neighborFinset w t).mpr hwt)
  exact delZ_s4_cds_contra G hLs (by omega : 11 ≤ Fintype.card V) D hDcard hDconn hDdom

#print axioms WOWII190.s4y_two_subset_exists
#print axioms WOWII190.s4_tdisc_k3_n11_fib_le2_contra

end WOWII190
