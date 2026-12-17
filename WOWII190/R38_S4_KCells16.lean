import WOWII190.R38_S4_KCells15

/-!
# `R38_S4_KCells16.lean` — `s = 4`, `k ≥ 3`, `hTdisc`: the two remaining cells (part 1)

Context: `s4/STATUS_S4_KCells.md`, milestone 14.  Two cells of the `hTdisc` socket remain:

* **`n = 11`, `|S| = 4`** (fibre multiset `(2,1,1,1,1)`, `minCDS ≥ 4`): CP-SAT says the graph is
  unique up to isomorphism (the canonical graph of `KCells15`, whose Hamilton path is
  `s4k4_traceable_of_canonE`).  What is needed is the *structural* half:
  `∃ e : Fin 11 ≃ V, S4K4CanonE G e` (or `E1-E5 ⇒ IsTraceable`).
* **`n ≥ 12`**: the general 3-star witness `hstar3` (fed to
  `s4_tdisc_socket_of_star3`, `KCells14`).

This file provides the **formal counting layer** for both cells (0 sorry, no `native_decide`,
no new axioms, axioms only `{propext, Classical.choice, Quot.sound}`):

## A. `n = 11`, `|S| = 4` cell (structural facts)

* `s4v_fiber_bound` (private) — fibre bound `|F| + |N(v) ∩ T| ≥ 5` (copy of `KCells15`'s
  private `s4w_fiber_bound`, which is not importable);
* `s4w16_fiber_multiset` — the fibre sizes are **exactly `(2,1,1,1,1)`**: one fibre of size
  `2` and four singleton fibres;
* `s4w16_singleton_nT` — a fibre vertex of a **singleton** fibre has `≥ 4` `T`-neighbours;
* `s4w16_fiber_nT_ge` — the general modular fibre bound;
* `s4w16_nT_le5` — every `|N(v) ∩ T| ≤ 5 = |T|`;
* `s4w16_singleton_deg_eq` — a singleton fibre vertex `v` has `G.degree v = |N(v) ∩ T|`
  (fibre closure kills all `W`-edges);
* `s4w16_cds3_contra` / `s4w16_cds2_contra` — CDS wrappers (`|D| ≤ 3`) for `n = 11`.

## B. `n ≥ 12` cell (counting / `hstar3` preparation)

* `s4w16_fiber_phi` — per-fibre `|F_i| * (5 - |F_i|) ≤ ∑_{w ∈ F_i} |N(w) ∩ T|`;
* `s4w16_sum_fibers` / `s4w16_sum_fibers_W` — the fibres partition `W = V ∖ T`, so fiber sums
  and `W`-sums agree;
* `s4w16_double_count` — `∑_{w ∈ W} |N(w) ∩ T| = ∑_{t ∈ T} |N(t) ∩ W|` (double counting);
* `s4w16_eTW_le` — `∑_{t ∈ T} |N(t) ∩ W| ≤ 7 * |S| + 3` (from `Δ ≤ 7`, `deg z ≤ 3`);
* `s4w16_phi_sum_le` — **the master counting inequality**
  `∑_i |F_i| (5 - |F_i|) ≤ 7 * |S| + 3`.

## C. Important negative finding (see `STATUS_S4_KCells.md`, milestone 15)

`hstar3` **cannot be proved from the fibre/degree/edge-count data alone**: the CP-SAT model
`tdisc14_fib_sat.build` (socket fibres + `T`-disconnected + `hcore` + `deg z ≤ 3` +
`4 ≤ deg ≤ 7` off `z` + every edge small) has **solutions with no 3-star witness** at
`(n,k) = (14,3)`, `(14,4)`, `(15,3)` (scripts `tdisc16_nostar.py`), and every such solution
has `minCDS = 5 ≤ n - 8`, i.e. it violates `hLs`.  Hence **every proof of `hstar3` must use
`hLs`** — in the form "no 3-star witness ⟹ a small CDS (or a connected surplus-8 set,
`s4_connected_surplus_contra`)", not by pure counting.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### 0. The modular fibre bound (copy of `KCells15`'s private `s4w_fiber_bound`) -/

private lemma s4v_fiber_bound (G : SimpleGraph V) [DecidableRel G.Adj]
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

/-- The general modular fibre bound, packaged: for `v ∉ T`,
`5 - |F_v| ≤ |N(v) ∩ T|` and `5 ≤ |F_v| + |N(v) ∩ T|`. -/
theorem s4w16_fiber_nT_ge (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (v : V) (hvz : v ≠ z) (hvS : v ∉ S) :
    5 - (delZ_s4_cutFiber z S f (f ⟨v, hvz, hvS⟩)).card
      ≤ (G.neighborFinset v ∩ (S ∪ {z})).card := by
  have hb := s4v_fiber_bound G z hrest S hzS f hno v hvz hvS
  omega

/-! ### 1. `n = 11`, `|S| = 4` cell: the fibre multiset is `(2,1,1,1,1)` -/

/-- **Fibre multiset of the `n = 11`, `|S| = 4` cell**: exactly one fibre has size `2` and
the other four are singletons.  (From `|F_i| ≤ 2`, `∑ |F_i| = 6`, `|F_i| ≥ 1` over `5`
fibres.) -/
theorem s4w16_fiber_multiset (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hn : Fintype.card V = 11) :
    ∃ i0 : Fin (S.card + 1), (delZ_s4_cutFiber z S f i0).card = 2 ∧
      ∀ i : Fin (S.card + 1), i ≠ i0 → (delZ_s4_cutFiber z S f i).card = 1 := by
  classical
  set fib : Fin (S.card + 1) → Finset V := delZ_s4_cutFiber z S f with hfibdef
  have hfib1 : ∀ i : Fin (S.card + 1), 1 ≤ (fib i).card := fun i =>
    Finset.card_pos.mpr (delZ_s4_cutFiber_nonempty z S f hf i)
  have hle2 : ∀ i : Fin (S.card + 1), (fib i).card ≤ 2 := fun i =>
    s4w_fiber_card_le2 G z hrest S hzS hS4 f hf hno hn i
  have hsum : ∑ i : Fin (S.card + 1), (fib i).card = 6 := by
    have h := delZ_s4_cutFiber_sum_card z S f hzS
    rw [hfibdef]
    omega
  have hex2 : ∃ i0 : Fin (S.card + 1), (fib i0).card = 2 := by
    by_contra hc
    push_neg at hc
    have hle : ∑ i : Fin (S.card + 1), (fib i).card
        ≤ ∑ _i : Fin (S.card + 1), (1 : ℕ) :=
      Finset.sum_le_sum fun i _ => by
        have h1 := hfib1 i; have h2 := hle2 i; have h3 : (fib i).card ≠ 2 := hc i; omega
    have hone : ∑ _i : Fin (S.card + 1), (1 : ℕ) = S.card + 1 := by simp
    omega
  obtain ⟨i0, hi0⟩ := hex2
  refine ⟨i0, hi0, ?_⟩
  intro i hi
  have hsplit : ∑ j : Fin (S.card + 1), (fib j).card
      = (fib i0).card + ∑ j ∈ Finset.univ.erase i0, (fib j).card :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i0)).symm
  have herase_sum : ∑ j ∈ Finset.univ.erase i0, (fib j).card = 4 := by omega
  have hcard_erase : (Finset.univ.erase i0 : Finset (Fin (S.card + 1))).card = 4 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
    omega
  have hmem : i ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
  by_contra hne
  have h2 : 2 ≤ (fib i).card := by have := hfib1 i; omega
  have hsep : ∑ j ∈ Finset.univ.erase i0, (fib j).card
      = (fib i).card + ∑ j ∈ (Finset.univ.erase i0).erase i, (fib j).card :=
    (Finset.add_sum_erase _ _ hmem).symm
  have hrest_card : ((Finset.univ.erase i0).erase i : Finset (Fin (S.card + 1))).card = 3 := by
    rw [Finset.card_erase_of_mem hmem, hcard_erase]
  have hlow : 3 ≤ ∑ j ∈ (Finset.univ.erase i0).erase i, (fib j).card := by
    calc (3 : ℕ) = ∑ _j ∈ (Finset.univ.erase i0).erase i, (1 : ℕ) := by
          rw [Finset.sum_const, hrest_card]; simp
      _ ≤ ∑ j ∈ (Finset.univ.erase i0).erase i, (fib j).card :=
          Finset.sum_le_sum fun j _ => hfib1 j
  omega

/-- **Singleton fibre vertex has `≥ 4` `T`-neighbours** (`n = 11`, `|S| = 4` cell). -/
theorem s4w16_singleton_nT (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (v : V) (hvz : v ≠ z) (hvS : v ∉ S)
    (hi : (delZ_s4_cutFiber z S f (f ⟨v, hvz, hvS⟩)).card = 1) :
    4 ≤ (G.neighborFinset v ∩ (S ∪ {z})).card := by
  have hb := s4v_fiber_bound G z hrest S hzS f hno v hvz hvS
  omega

/-- Every `T`-intersection has at most `5 = |T|` elements in the `n = 11`, `|S| = 4` cell. -/
theorem s4w16_nT_le5 (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) (S : Finset V)
    (hzS : z ∉ S) (hS4 : S.card = 4) (v : V) :
    (G.neighborFinset v ∩ (S ∪ {z})).card ≤ 5 := by
  calc (G.neighborFinset v ∩ (S ∪ {z})).card ≤ (S ∪ {z}).card :=
        Finset.card_le_card Finset.inter_subset_right
    _ = 5 := s4w_T_card z S hzS hS4

/-- **A singleton fibre vertex has no `W`-edge**: `G.degree v = |N(v) ∩ T|`. -/
theorem s4w16_singleton_deg_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (S : Finset V) (hzS : z ∉ S)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (i : Fin (S.card + 1)) (hi : (delZ_s4_cutFiber z S f i).card = 1)
    (v : V) (hv : v ∈ delZ_s4_cutFiber z S f i) :
    G.degree v = (G.neighborFinset v ∩ (S ∪ {z})).card := by
  classical
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hi
  have hva : v = a := by
    rw [ha] at hv
    exact Finset.mem_singleton.mp hv
  have hsub : G.neighborFinset v ⊆ S ∪ {z} := by
    intro x hx
    have hxv : G.Adj v x := (G.mem_neighborFinset v x).mp hx
    rcases delZ_s4_cutFiber_closed G z S f hno i v hv x hxv with h | h | h
    · exfalso
      have hxa : x = a := by
        rw [ha] at h
        exact Finset.mem_singleton.mp h
      rw [hva, hxa] at hxv
      exact G.loopless.irrefl a hxv
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr h)
  have hinter : G.neighborFinset v ∩ (S ∪ {z}) = G.neighborFinset v :=
    Finset.inter_eq_left.mpr hsub
  rw [hinter, G.card_neighborFinset_eq_degree]

/-- **CDS wrapper (`n = 11`)**: a connected dominating set of size `≤ 3` contradicts
`Ls G < 8`. -/
theorem s4w16_cds3_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hLs : Ls G < 8) (hn : Fintype.card V = 11)
    (D : Finset V) (hD : D.card ≤ 3)
    (hconn : IsConnectedSet G D) (hdom : IsDomSet G D) : False :=
  delZ_s4_cds_contra G hLs (by omega) D (by omega) hconn hdom

/-- **CDS wrapper (`n = 11`)**, `False`-free form: a dominating set of size `≤ 3` that is
connected is impossible. -/
theorem s4w16_not_cds3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hLs : Ls G < 8) (hn : Fintype.card V = 11)
    (D : Finset V) (hD : D.card ≤ 3) : ¬ (IsConnectedSet G D ∧ IsDomSet G D) := by
  rintro ⟨hc, hd⟩
  exact s4w16_cds3_contra G hLs hn D hD hc hd

/-! ### 2. The `n ≥ 12` counting layer (preparation for `hstar3`) -/

/-- **Per-fibre `φ` bound**: `|F_i| * (5 - |F_i|) ≤ ∑_{w ∈ F_i} |N(w) ∩ T|`. -/
theorem s4w16_fiber_phi (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (i : Fin (S.card + 1)) :
    (delZ_s4_cutFiber z S f i).card * (5 - (delZ_s4_cutFiber z S f i).card)
      ≤ ∑ w ∈ delZ_s4_cutFiber z S f i, (G.neighborFinset w ∩ (S ∪ {z})).card := by
  classical
  set F : Finset V := delZ_s4_cutFiber z S f i with hFdef
  have hstep : ∀ w ∈ F, 5 - F.card ≤ (G.neighborFinset w ∩ (S ∪ {z})).card := by
    intro w hw
    rw [hFdef, delZ_s4_cutFiber, Finset.mem_filter] at hw
    obtain ⟨hwz, hwS⟩ := hw.2.1
    have hfi : f ⟨w, hwz, hwS⟩ = i := hw.2.2
    have hb := s4v_fiber_bound G z hrest S hzS f hno w hwz hwS
    rw [hfi] at hb
    rw [← hFdef] at hb
    have h2 : 5 - F.card ≤ (G.neighborFinset w ∩ (S ∪ {z})).card := by omega
    exact h2
  calc F.card * (5 - F.card) = ∑ _w ∈ F, (5 - F.card) := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ w ∈ F, (G.neighborFinset w ∩ (S ∪ {z})).card := Finset.sum_le_sum hstep

/-- The fibres partition `W = V ∖ T`: `biUnion_i F_i = univ ∖ (S ∪ {z})`. -/
theorem s4w16_biUnion_fibers (z : V) (S : Finset V) (hzS : z ∉ S)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)) :
    (Finset.univ : Finset (Fin (S.card + 1))).biUnion (delZ_s4_cutFiber z S f)
      = Finset.univ \ (S ∪ {z}) := by
  classical
  have hu := delZ_s4_cutFiber_union z S f hzS
  have hd := delZ_s4_cutFiber_disjoint_zS z S f hzS
  ext x
  constructor
  · intro hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
    intro hxT
    have hmem : x ∈ (Finset.univ.biUnion (delZ_s4_cutFiber z S f)) ∩ (insert z S) :=
      Finset.mem_inter.mpr ⟨hx, by
        rcases Finset.mem_union.mp hxT with h | h
        · exact Finset.mem_insert_of_mem h
        · rw [Finset.mem_singleton.mp h]
          exact Finset.mem_insert_self z S⟩
    rw [Finset.disjoint_left] at hd
    exact hd hx (Finset.mem_inter.mp hmem).2
  · intro hx
    have hx' := Finset.mem_sdiff.mp hx
    have hxu : x ∈ (Finset.univ.biUnion (delZ_s4_cutFiber z S f)) ∪ insert z S := by
      rw [hu]; exact Finset.mem_univ x
    rcases Finset.mem_union.mp hxu with h | h
    · exact h
    · exfalso
      exact hx'.2 (by
        rcases Finset.mem_insert.mp h with heq | hS
        · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr heq)
        · exact Finset.mem_union_left _ hS)

/-- **Fiber sums equal `W`-sums**: the fibres partition `W`. -/
theorem s4w16_sum_fibers {M : Type*} [AddCommMonoid M]
    (z : V) (S : Finset V) (hzS : z ∉ S)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)) (g : V → M) :
    ∑ i : Fin (S.card + 1), ∑ w ∈ delZ_s4_cutFiber z S f i, g w
      = ∑ w ∈ Finset.univ \ (S ∪ {z}), g w := by
  classical
  have hdisj := delZ_s4_cutFiber_disjoint z S f
  have hsum := Finset.sum_biUnion (f := g) hdisj
  rw [s4w16_biUnion_fibers z S hzS f] at hsum
  exact hsum.symm

/-- **Double counting**: edges between `W` and `T` counted from both sides. -/
theorem s4w16_double_count (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) (S : Finset V) :
    ∑ w ∈ Finset.univ \ (S ∪ {z}), (G.neighborFinset w ∩ (S ∪ {z})).card
      = ∑ t ∈ S ∪ {z}, (G.neighborFinset t ∩ (Finset.univ \ (S ∪ {z}))).card := by
  classical
  have hcard : ∀ (a : Finset V) (x : V),
      (G.neighborFinset x ∩ a).card = ∑ y ∈ a, (if G.Adj x y then 1 else 0) := by
    intro a x
    rw [← Finset.card_filter]
    congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_inter, G.mem_neighborFinset]
    constructor <;> intro h <;> exact ⟨h.2, h.1⟩
  calc ∑ w ∈ Finset.univ \ (S ∪ {z}), (G.neighborFinset w ∩ (S ∪ {z})).card
      = ∑ w ∈ Finset.univ \ (S ∪ {z}), ∑ t ∈ S ∪ {z}, (if G.Adj w t then 1 else 0) := by
        refine Finset.sum_congr rfl fun w _ => hcard (S ∪ {z}) w
    _ = ∑ t ∈ S ∪ {z}, ∑ w ∈ Finset.univ \ (S ∪ {z}), (if G.Adj w t then 1 else 0) :=
        Finset.sum_comm
    _ = ∑ t ∈ S ∪ {z}, ∑ w ∈ Finset.univ \ (S ∪ {z}), (if G.Adj t w then 1 else 0) := by
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun w _ => ?_
        simp only [G.adj_comm]
    _ = ∑ t ∈ S ∪ {z}, (G.neighborFinset t ∩ (Finset.univ \ (S ∪ {z}))).card := by
        refine Finset.sum_congr rfl fun t _ => (hcard (Finset.univ \ (S ∪ {z})) t).symm

/-- **Edges `T-W` are bounded by the degree sum**: with `Δ ≤ 7` and `deg z ≤ 3`,
`∑_{t ∈ T} |N(t) ∩ W| ≤ 7 * |S| + 3`. -/
theorem s4w16_eTW_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (S : Finset V) (hzS : z ∉ S)
    (hdeg7 : ∀ v : V, G.degree v ≤ 7) (hdz : G.degree z ≤ 3) :
    ∑ t ∈ S ∪ {z}, (G.neighborFinset t ∩ (Finset.univ \ (S ∪ {z}))).card
      ≤ 7 * S.card + 3 := by
  classical
  set W : Finset V := Finset.univ \ (S ∪ {z}) with hW
  have h1 : ∑ t ∈ S ∪ {z}, (G.neighborFinset t ∩ W).card
      ≤ ∑ t ∈ S ∪ {z}, G.degree t := by
    refine Finset.sum_le_sum fun t _ => ?_
    calc (G.neighborFinset t ∩ W).card ≤ (G.neighborFinset t).card :=
          Finset.card_le_card Finset.inter_subset_left
      _ = G.degree t := by rw [G.card_neighborFinset_eq_degree]
  have h2 : ∑ t ∈ S ∪ {z}, G.degree t = G.degree z + ∑ t ∈ S, G.degree t := by
    rw [Finset.union_comm, Finset.singleton_union, Finset.sum_insert hzS]
  have h3 : ∑ t ∈ S, G.degree t ≤ 7 * S.card := by
    calc ∑ t ∈ S, G.degree t ≤ ∑ _t ∈ S, (7 : ℕ) :=
          Finset.sum_le_sum fun t _ => hdeg7 t
      _ = S.card * 7 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 7 * S.card := by ring
  have h4 : (G.neighborFinset z ∩ W).card ≤ G.degree z := by
    calc (G.neighborFinset z ∩ W).card ≤ (G.neighborFinset z).card :=
          Finset.card_le_card Finset.inter_subset_left
      _ = G.degree z := by rw [G.card_neighborFinset_eq_degree]
  rw [hW] at *
  omega

/-- **The master counting inequality** (`n ≥ 12` layer, `hstar3` preparation):
`∑_i |F_i| (5 - |F_i|) ≤ 7 * |S| + 3`. -/
theorem s4w16_phi_sum_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hdeg7 : ∀ v : V, G.degree v ≤ 7) (hdz : G.degree z ≤ 3) :
    ∑ i : Fin (S.card + 1),
        ((delZ_s4_cutFiber z S f i).card * (5 - (delZ_s4_cutFiber z S f i).card))
      ≤ 7 * S.card + 3 := by
  classical
  have hphi : ∑ i : Fin (S.card + 1),
        ((delZ_s4_cutFiber z S f i).card * (5 - (delZ_s4_cutFiber z S f i).card))
      ≤ ∑ i : Fin (S.card + 1),
          ∑ w ∈ delZ_s4_cutFiber z S f i, (G.neighborFinset w ∩ (S ∪ {z})).card :=
    Finset.sum_le_sum fun i _ => s4w16_fiber_phi G z hrest S hzS f hno i
  have hswap := s4w16_sum_fibers z S hzS f (fun w : V => (G.neighborFinset w ∩ (S ∪ {z})).card)
  rw [hswap] at hphi
  have hdc := s4w16_double_count G z S
  rw [hdc] at hphi
  exact le_trans hphi (s4w16_eTW_le G z S hzS hdeg7 hdz)

/-! ### 3. The exact `3`-star size formula (`hstar3` tool) -/

private lemma s4v16_star3_biUnion (G : SimpleGraph V) [DecidableRel G.Adj] (s v w : V) :
    ((insert s (insert v {w}) : Finset V).biUnion (fun x => closedN G x))
      = closedN G s ∪ closedN G v ∪ closedN G w := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
  constructor
  · rintro ⟨y, rfl | rfl | rfl, hx⟩ <;> tauto
  · intro hx
    rcases hx with (h | h) | h
    · exact ⟨s, Or.inl rfl, h⟩
    · exact ⟨v, Or.inr (Or.inl rfl), h⟩
    · exact ⟨w, Or.inr (Or.inr rfl), h⟩

/-- **`T`/`W` split**: the closed-neighbourhood union of `{s, v, w}` splits into its `T`-part
and its `W`-part. -/
theorem s4w16_star3_TW_split (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) (S : Finset V)
    (s v w : V) :
    ((insert s (insert v {w}) : Finset V).biUnion (fun x => closedN G x)).card
      = ((closedN G s ∪ closedN G v ∪ closedN G w) ∩ (S ∪ {z})).card
        + ((closedN G s ∪ closedN G v ∪ closedN G w)
            ∩ (Finset.univ \ (S ∪ {z}))).card := by
  classical
  rw [s4v16_star3_biUnion]
  set X : Finset V := closedN G s ∪ closedN G v ∪ closedN G w with hX
  set T : Finset V := S ∪ {z} with hT
  have hdisj : Disjoint (X ∩ T) (X ∩ (Finset.univ \ T)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx2).2).2 (Finset.mem_inter.mp hx1).2
  have hunion : X = (X ∩ T) ∪ (X ∩ (Finset.univ \ T)) := by
    ext x
    constructor
    · intro hx
      by_cases hxT : x ∈ T
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, hxT⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨hx, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxT⟩⟩)
    · intro hx
      rcases Finset.mem_union.mp hx with h | h
      · exact (Finset.mem_inter.mp h).1
      · exact (Finset.mem_inter.mp h).1
  have hcard : X.card = (X ∩ T).card + (X ∩ (Finset.univ \ T)).card := by
    conv_lhs => rw [hunion]
    exact Finset.card_union_of_disjoint hdisj
  rw [hcard, hT]

/-- **`W`-part refinement**: for a centre `s ∈ S` with two distinct neighbours `v, w ∈ W` lying
in **distinct fibres** `F_v ≠ F_w`, the `W`-part of the closed-neighbourhood union splits as
`N_W(s)` plus the fibre-neighbours of `v` (resp. `w`) outside `N_W(s)`, and these three pieces
are disjoint.  This is the exact `extras` identity of `s4/tdisc15_cond.py`. -/
theorem s4w16_star3_W_decomp (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (S : Finset V) (hzS : z ∉ S)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (s : V) (hs : s ∈ S)
    (v : V) (hvz : v ≠ z) (hvS : v ∉ S) (hsv : G.Adj s v)
    (w : V) (hwz : w ≠ z) (hwS : w ∉ S) (hsw : G.Adj s w)
    (hij : f ⟨v, hvz, hvS⟩ ≠ f ⟨w, hwz, hwS⟩) :
    ((closedN G s ∪ closedN G v ∪ closedN G w)
        ∩ (Finset.univ \ (S ∪ {z}))).card
      = (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card
        + ((G.neighborFinset v
              ∩ delZ_s4_cutFiber z S f (f ⟨v, hvz, hvS⟩))
            \ (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z})))).card
        + ((G.neighborFinset w
              ∩ delZ_s4_cutFiber z S f (f ⟨w, hwz, hwS⟩))
            \ (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z})))).card := by
  classical
  set T : Finset V := S ∪ {z} with hT
  set W : Finset V := Finset.univ \ T with hW
  set Fv : Finset V := delZ_s4_cutFiber z S f (f ⟨v, hvz, hvS⟩) with hFv
  set Fw : Finset V := delZ_s4_cutFiber z S f (f ⟨w, hwz, hwS⟩) with hFw
  set A : Finset V := G.neighborFinset s ∩ W with hA
  -- `W`-membership facts
  have hvW : v ∈ W := by
    rw [hW, Finset.mem_sdiff]
    exact ⟨Finset.mem_univ v, by
      intro h; rcases Finset.mem_union.mp h with h' | h'
      · exact hvS h'
      · exact hvz (Finset.mem_singleton.mp h')⟩
  have hwW : w ∈ W := by
    rw [hW, Finset.mem_sdiff]
    exact ⟨Finset.mem_univ w, by
      intro h; rcases Finset.mem_union.mp h with h' | h'
      · exact hwS h'
      · exact hwz (Finset.mem_singleton.mp h')⟩
  have hsT : s ∈ T := Finset.mem_union_left _ hs
  -- fibres live in `W`
  have hFvW : Fv ⊆ W := by
    intro x hx
    rw [hFv, delZ_s4_cutFiber, Finset.mem_filter] at hx
    obtain ⟨hxz, hxS⟩ := hx.2.1
    rw [hW, Finset.mem_sdiff]
    exact ⟨Finset.mem_univ x, by
      intro h; rcases Finset.mem_union.mp h with h' | h'
      · exact hxS h'
      · exact hxz (Finset.mem_singleton.mp h')⟩
  have hFwW : Fw ⊆ W := by
    intro x hx
    rw [hFw, delZ_s4_cutFiber, Finset.mem_filter] at hx
    obtain ⟨hxz, hxS⟩ := hx.2.1
    rw [hW, Finset.mem_sdiff]
    exact ⟨Finset.mem_univ x, by
      intro h; rcases Finset.mem_union.mp h with h' | h'
      · exact hxS h'
      · exact hxz (Finset.mem_singleton.mp h')⟩
  -- Step 1: the `W`-part of the union
  have hEq : (closedN G s ∪ closedN G v ∪ closedN G w) ∩ W
      = A ∪ (G.neighborFinset v ∩ Fv) ∪ (G.neighborFinset w ∩ Fw) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hX, hxW⟩ := Finset.mem_inter.mp hx
      rcases Finset.mem_union.mp hX with h | h
      · rcases Finset.mem_union.mp h with h1 | h2
        · -- `x ∈ closedN s`
          rcases Finset.mem_insert.mp h1 with hxs | hxs
          · exfalso
            rw [hxs] at hxW
            exact (Finset.mem_sdiff.mp hxW).2 hsT
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_inter.mpr ⟨hxs, hxW⟩))
        · -- `x ∈ closedN v`
          rcases Finset.mem_insert.mp h2 with hxv | hxv
          · -- `x = v ∈ A`
            refine Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_inter.mpr ⟨?_, hxW⟩))
            rw [hxv]
            exact (G.mem_neighborFinset s v).mpr hsv
          · -- `x ~ v`, `x ∈ W` ⟹ `x ∈ Fv` (fibre closure)
            rcases delZ_s4_cutFiber_closed G z S f hno (f ⟨v, hvz, hvS⟩) v
              (Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨hvz, hvS⟩, rfl⟩) x
              ((G.mem_neighborFinset v x).mp hxv) with h3 | h3 | h3
            · exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_inter.mpr ⟨hxv, h3⟩))
            · exfalso
              exact (Finset.mem_sdiff.mp hxW).2 (Finset.mem_union_left _ h3)
            · exfalso
              exact (Finset.mem_sdiff.mp hxW).2
                (Finset.mem_union_right _ (Finset.mem_singleton.mpr h3))
      · -- `x ∈ closedN w`
        rcases Finset.mem_insert.mp h with hxw | hxw
        · refine Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_inter.mpr ⟨?_, hxW⟩))
          rw [hxw]
          exact (G.mem_neighborFinset s w).mpr hsw
        · rcases delZ_s4_cutFiber_closed G z S f hno (f ⟨w, hwz, hwS⟩) w
            (Finset.mem_filter.mpr ⟨Finset.mem_univ w, ⟨hwz, hwS⟩, rfl⟩) x
            ((G.mem_neighborFinset w x).mp hxw) with h3 | h3 | h3
          · exact Finset.mem_union_right _
              (Finset.mem_inter.mpr ⟨hxw, h3⟩)
          · exfalso
            exact (Finset.mem_sdiff.mp hxW).2 (Finset.mem_union_left _ h3)
          · exfalso
            exact (Finset.mem_sdiff.mp hxW).2
              (Finset.mem_union_right _ (Finset.mem_singleton.mpr h3))
    · intro hx
      rcases Finset.mem_union.mp hx with h | h
      · rcases Finset.mem_union.mp h with h1 | h2
        · exact Finset.mem_inter.mpr
            ⟨Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_insert_of_mem (Finset.mem_inter.mp h1).1)), (Finset.mem_inter.mp h1).2⟩
        · exact Finset.mem_inter.mpr
            ⟨Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_insert_of_mem (Finset.mem_inter.mp h2).1)),
              hFvW (Finset.mem_inter.mp h2).2⟩
      · exact Finset.mem_inter.mpr
          ⟨Finset.mem_union_right _
            (Finset.mem_insert_of_mem (Finset.mem_inter.mp h).1),
            hFwW (Finset.mem_inter.mp h).2⟩
  -- Step 2: fibres are disjoint
  have hdisjfib : Disjoint Fv Fw := by
    have hd := delZ_s4_cutFiber_disjoint z S f
    exact hd (Finset.mem_univ _) (Finset.mem_univ _) hij
  -- Step 3: the three pieces are pairwise disjoint
  set B : Finset V := (G.neighborFinset v ∩ Fv) \ A with hB
  set C : Finset V := (G.neighborFinset w ∩ Fw) \ A with hC
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).2 hx1
  have hAC : Disjoint A C := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).2 hx1
  have hBC : Disjoint B C := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hx1F : x ∈ Fv := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hx1).1).2
    have hx2F : x ∈ Fw := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hx2).1).2
    exact Finset.disjoint_left.mp hdisjfib hx1F hx2F
  have hABC : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_union_left]
    exact ⟨hAC, hBC⟩
  -- Step 4: `A ∪ B ∪ C = A ∪ (N(v) ∩ Fv) ∪ (N(w) ∩ Fw)`
  have hunion2 : A ∪ B ∪ C = A ∪ (G.neighborFinset v ∩ Fv) ∪ (G.neighborFinset w ∩ Fw) := by
    ext x
    simp only [hB, hC, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ((h | ⟨h, -⟩) | ⟨h, -⟩) <;> tauto
    · rintro ((h | h) | h)
      · exact Or.inl (Or.inl h)
      · by_cases hA : x ∈ A
        · exact Or.inl (Or.inl hA)
        · exact Or.inl (Or.inr ⟨h, hA⟩)
      · by_cases hA : x ∈ A
        · exact Or.inl (Or.inl hA)
        · exact Or.inr ⟨h, hA⟩
  calc ((closedN G s ∪ closedN G v ∪ closedN G w) ∩ W).card
      = (A ∪ (G.neighborFinset v ∩ Fv) ∪ (G.neighborFinset w ∩ Fw)).card := by rw [hEq]
    _ = (A ∪ B ∪ C).card := by rw [hunion2]
    _ = (A ∪ B).card + C.card := Finset.card_union_of_disjoint hABC
    _ = A.card + B.card + C.card := by rw [Finset.card_union_of_disjoint hAB]

#check @WOWII190.s4w16_fiber_nT_ge
#check @WOWII190.s4w16_fiber_multiset
#check @WOWII190.s4w16_singleton_nT
#check @WOWII190.s4w16_nT_le5
#check @WOWII190.s4w16_singleton_deg_eq
#check @WOWII190.s4w16_cds3_contra
#check @WOWII190.s4w16_not_cds3
#check @WOWII190.s4w16_fiber_phi
#check @WOWII190.s4w16_sum_fibers
#check @WOWII190.s4w16_double_count
#check @WOWII190.s4w16_eTW_le
#check @WOWII190.s4w16_phi_sum_le

#print axioms WOWII190.s4w16_fiber_multiset
#print axioms WOWII190.s4w16_singleton_nT
#print axioms WOWII190.s4w16_nT_le5
#print axioms WOWII190.s4w16_singleton_deg_eq
#print axioms WOWII190.s4w16_cds3_contra
#print axioms WOWII190.s4w16_fiber_phi
#print axioms WOWII190.s4w16_sum_fibers
#print axioms WOWII190.s4w16_double_count
#print axioms WOWII190.s4w16_eTW_le
#print axioms WOWII190.s4w16_phi_sum_le

#check @WOWII190.s4w16_star3_TW_split
#check @WOWII190.s4w16_star3_W_decomp
#print axioms WOWII190.s4w16_star3_TW_split
#print axioms WOWII190.s4w16_star3_W_decomp

end WOWII190
