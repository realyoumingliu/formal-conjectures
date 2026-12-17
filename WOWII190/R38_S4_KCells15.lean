import WOWII190.R38_S4_KCells14

/-!
# `R38_S4_KCells15.lean` — `s = 4`, `n = 11`, `|S| = 4` (`(2,1,1,1,1)`) structural lemmas
and the canonical Hamilton path.

Context (see `s4/STATUS_S4_KCells.md`, milestone 14): for the last `n = 11` cell of the
`hTdisc` socket (`|S| = 4`, `T = S ∪ {z}` with `|T| = 5`, fibres partitioning `V ∖ T` into
5 nonempty classes, so the fibre multiset is `(2,1,1,1,1)`), CP-SAT classification shows
that under `hLs : Ls G < 8` (equivalently `minCDS ≥ 4`) there is a **unique** graph up to
isomorphism (the "canonical" 11-vertex graph), which is traceable via the explicit
Hamilton path `z - s_a - b - s_z - a - s_c - d - s_b - c - p - q`.

This file provides:

* `s4w_fiber_bound` — the private fibre bound `|F| + |N(v) ∩ T| ≥ 5` (copy of the
  `s4z_fiber_bound` in `KCells14`);
* `s4w_fiber_card_le2` — in the `n = 11`, `|S| = 4` cell every fibre has `≤ 2` vertices;
* `s4w_nT_ge3` — every fibre vertex has `≥ 3` neighbours in `T`;
* `s4w_three_subset_dom` — **every 3-subset of `T` dominates `V ∖ T`**;
* `s4w_no_conn3_cds` — no connected 3-subset of `T` that dominates `T` is a CDS
  (contradiction with `hLs` via `delZ_s4_cds_contra`);
* `s4k4_traceable_of_canonE` — if the vertices admit the canonical naming (an explicit
  equivalence `Fin 11 ≃ V` with the 10 Hamilton-path edges), then `IsTraceable G`.

0 sorry, no `native_decide`, no new axioms.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### 0. The fibre bound (copy of `KCells14.s4z_fiber_bound`) -/

private lemma s4w_fiber_bound (G : SimpleGraph V) [DecidableRel G.Adj]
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

/-! ### 1. Basic fibre facts in the `n = 11`, `|S| = 4` cell -/

/-- In the `n = 11`, `|S| = 4` cell every fibre has at most `2` vertices. -/
theorem s4w_fiber_card_le2 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hn : Fintype.card V = 11) :
    ∀ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card ≤ 2 := by
  classical
  have hfib1 : ∀ i : Fin (S.card + 1), 1 ≤ (delZ_s4_cutFiber z S f i).card := fun i =>
    Finset.card_pos.mpr (delZ_s4_cutFiber_nonempty z S f hf i)
  have hsum : ∑ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card = 6 := by
    have h := delZ_s4_cutFiber_sum_card z S f hzS
    omega
  intro i
  have herase_card : ((Finset.univ.erase i : Finset (Fin (S.card + 1)))).card = 4 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  have hge : 4 ≤ ∑ j ∈ Finset.univ.erase i, (delZ_s4_cutFiber z S f j).card := by
    calc 4 = ∑ _j ∈ Finset.univ.erase i, (1 : ℕ) := by
          rw [Finset.sum_const, herase_card]; simp
      _ ≤ ∑ j ∈ Finset.univ.erase i, (delZ_s4_cutFiber z S f j).card :=
          Finset.sum_le_sum fun j _ => hfib1 j
  have hsplit : ∑ j : Fin (S.card + 1), (delZ_s4_cutFiber z S f j).card
      = (delZ_s4_cutFiber z S f i).card
        + ∑ j ∈ Finset.univ.erase i, (delZ_s4_cutFiber z S f j).card :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  omega

/-- Every fibre vertex has at least `3` neighbours in `T = S ∪ {z}` (in the `n=11, |S|=4`
cell). -/
theorem s4w_nT_ge3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hn : Fintype.card V = 11)
    (v : V) (hvz : v ≠ z) (hvS : v ∉ S) :
    3 ≤ (G.neighborFinset v ∩ (S ∪ {z})).card := by
  classical
  have hb := s4w_fiber_bound G z hrest S hzS f hno v hvz hvS
  have hle2 := s4w_fiber_card_le2 G z hrest S hzS hS4 f hf hno hn (f ⟨v, hvz, hvS⟩)
  omega

/-- `T = S ∪ {z}` has `5` elements in the `n = 11`, `|S| = 4` cell. -/
theorem s4w_T_card (z : V) (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4) :
    (S ∪ {z}).card = 5 := by
  have hdisj : Disjoint S ({z} : Finset V) :=
    Finset.disjoint_left.mpr (fun x hx hxz => hzS (Finset.mem_singleton.mp hxz ▸ hx))
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton, hS4]

/-- **Every 3-subset of `T` dominates `V ∖ T`**: any fibre vertex has `≥ 3` neighbours in
`T`, and `T` has `5` elements, so a `3`-subset of `T` cannot be disjoint from its
`T`-neighbourhood. -/
theorem s4w_three_subset_dom (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hn : Fintype.card V = 11)
    (D : Finset V) (hDT : D ⊆ S ∪ {z}) (hD3 : D.card = 3) :
    ∀ w : V, w ∉ S ∪ {z} → ∃ d ∈ D, d ∈ closedN G w := by
  classical
  intro w hwT
  have hwz : w ≠ z := fun h => hwT (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))
  have hwS : w ∉ S := fun h => hwT (Finset.mem_union_left _ h)
  have hN3 := s4w_nT_ge3 G z hrest S hzS hS4 f hf hno hn w hwz hwS
  set N : Finset V := G.neighborFinset w ∩ (S ∪ {z}) with hNdef
  have hNT : N ⊆ S ∪ {z} := Finset.inter_subset_right
  have hTcard : (S ∪ {z}).card = 5 := s4w_T_card z S hzS hS4
  by_contra hno'
  push_neg at hno'
  have hdisj : Disjoint D N := by
    rw [Finset.disjoint_left]
    intro x hxD hxN
    have hxadj : G.Adj w x := (G.mem_neighborFinset w x).mp (Finset.mem_inter.mp hxN).1
    exact hno' x hxD (Finset.mem_insert_of_mem ((G.mem_neighborFinset w x).mpr hxadj))
  have hsub : D ∪ N ⊆ S ∪ {z} := Finset.union_subset hDT hNT
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hD3] at hcard
  omega

/-- **No connected 3-subset of `T` that dominates `T` can exist** (such a set would be a
CDS of size `3 = 11 - 8`, contradicting `hLs`). -/
theorem s4w_no_conn3_cds (G : SimpleGraph V) [DecidableRel G.Adj]
    (hLs : Ls G < 8)
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hn : Fintype.card V = 11)
    (D : Finset V) (hDT : D ⊆ S ∪ {z}) (hD3 : D.card = 3)
    (hDconn : IsConnectedSet G D)
    (hTDom : ∀ t ∈ S ∪ {z}, t ∈ D ∨ ∃ d ∈ D, G.Adj d t) : False := by
  classical
  have hdom : IsDomSet G D := by
    intro v
    by_cases hv : v ∈ S ∪ {z}
    · rcases hTDom v hv with hvD | ⟨d, hdD, hdv⟩
      · exact ⟨v, hvD, Finset.mem_insert_self v _⟩
      · exact ⟨d, hdD, Finset.mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
    · exact s4w_three_subset_dom G z hrest S hzS hS4 f hf hno hn D hDT hD3 v hv
  have hDcard : D.card ≤ Fintype.card V - 8 := by omega
  exact delZ_s4_cds_contra G hLs (by omega : 11 ≤ Fintype.card V) D hDcard hDconn hdom

/-! ### 2. The canonical graph and its Hamilton path -/

/-- The canonical edge pattern for the `n = 11`, `|S| = 4` (fibre multiset `(2,1,1,1,1)`)
cell, encoded along the Hamilton path
`e 0 - e 6 - e 2 - e 5 - e 1 - e 8 - e 4 - e 7 - e 3 - e 9 - e 10`.

Index reading: `0 = z`, `1 = a`, `2 = b`, `3 = c`, `4 = d` (the `T` vertices),
`5 = s_z`, `6 = s_a`, `7 = s_b`, `8 = s_c` (the four singleton fibres), `9 = p`,
`10 = q` (the double fibre, `p ~ q`). -/
structure S4K4CanonE (G : SimpleGraph V) [DecidableRel G.Adj] (e : Fin 11 ≃ V) : Prop where
  edge1 : G.Adj (e 0) (e 6)
  edge2 : G.Adj (e 6) (e 2)
  edge3 : G.Adj (e 2) (e 5)
  edge4 : G.Adj (e 5) (e 1)
  edge5 : G.Adj (e 1) (e 8)
  edge6 : G.Adj (e 8) (e 4)
  edge7 : G.Adj (e 4) (e 7)
  edge8 : G.Adj (e 7) (e 3)
  edge9 : G.Adj (e 3) (e 9)
  edge10 : G.Adj (e 9) (e 10)

/-- **Canonical graph is traceable**: the explicit Hamilton path through all `11` vertices. -/
theorem s4k4_traceable_of_canonE (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : Fin 11 ≃ V) (h : S4K4CanonE G e) : IsTraceable G := by
  classical
  let L : List V := [e 0, e 6, e 2, e 5, e 1, e 8, e 4, e 7, e 3, e 9, e 10]
  have hlen : L.length = Fintype.card V := by
    have hcard : Fintype.card V = 11 := by
      rw [← Fintype.card_fin 11, Fintype.card_congr e]
    simp [L, hcard]
  have hpos : 0 < L.length := by simp [L]
  have hnodup : L.Nodup := by
    have hfin : ([0, 6, 2, 5, 1, 8, 4, 7, 3, 9, 10] : List (Fin 11)).Nodup := by decide
    have := hfin.map e.injective
    simpa [L] using this
  have hchain : L.IsChain G.Adj := by
    have he : ([e 0, e 6, e 2, e 5, e 1, e 8, e 4, e 7, e 3, e 9, e 10] : List V).IsChain G.Adj := by
      simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨h.edge1, h.edge2, h.edge3, h.edge4, h.edge5, h.edge6, h.edge7, h.edge8,
        h.edge9, h.edge10⟩
    exact he
  exact s4_isTraceable_of_list G L hlen hpos hnodup hchain

#check @WOWII190.s4w_fiber_card_le2
#check @WOWII190.s4w_nT_ge3
#check @WOWII190.s4w_T_card
#check @WOWII190.s4w_three_subset_dom
#check @WOWII190.s4w_no_conn3_cds
#check @WOWII190.s4k4_traceable_of_canonE

#print axioms WOWII190.s4w_fiber_card_le2
#print axioms WOWII190.s4w_nT_ge3
#print axioms WOWII190.s4w_three_subset_dom
#print axioms WOWII190.s4w_no_conn3_cds
#print axioms WOWII190.s4k4_traceable_of_canonE

end WOWII190
