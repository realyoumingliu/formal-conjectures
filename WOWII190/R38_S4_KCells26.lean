import WOWII190.R38_S4_KCells25

/-!
# `R38_S4_KCells26.lean` — `s = 4`, `k >= 3`, `hTdisc`: `n = 12`, `|S| = 4` — the `d_s = 6` rigidity
and the "no two centres with `|N_W(s)| = 6`" reduction

Session 10 (R38, s = 4, window 11 <= n <= 16), continuing Milestone 24.

## What is proved here

* `s4w26_d6_miss` — **rigidity at `|N_W(s)| = 6`** (single centre, machine-checked): if `s in S`
  has `|N_W(s)| = 6`, then there is `μ in S u {z}` ("the common miss") such that
  * `μ` is **not** adjacent to any `W`-vertex adjacent to `s` (`N(μ) ∩ A_s = ∅`),
  * every singleton-fibre `W`-vertex adjacent to `s` has `|N(w) ∩ T| = 4` and misses `μ`.
* `s4w26_two_d6_reduce` — **no two centres with `|N_W| = 6` unless the common miss is `z`**:
  if `s ≠ t` in `S` both have `|N_W| = 6`, then either the configuration is contradictory or
  `μ = z`, so `|N_W(z)| ≤ 1` (and every singleton-fibre vertex adjacent to `s` misses `z`).
* fibre arithmetic helpers at `n = 12`, `|S| = 4`: `s4w26_fiber_defect`,
  `s4w26_sigma_partition`, `s4w26_sigma_le6`, `s4w26_tri_structure`,
  `s4w26_sing_in`.

No sorry, no native_decide, no new axioms.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### 0. Double counting (private copy) -/

private lemma s4w26_dc (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    ∑ a ∈ A, (G.neighborFinset a ∩ B).card = ∑ b ∈ B, (G.neighborFinset b ∩ A).card := by
  classical
  have hcard : ∀ (a : Finset V) (x : V),
      (G.neighborFinset x ∩ a).card = ∑ y ∈ a, (if G.Adj x y then 1 else 0) := by
    intro a x
    rw [← Finset.card_filter]
    congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_inter, G.mem_neighborFinset]
    constructor <;> intro h <;> exact ⟨h.2, h.1⟩
  calc ∑ a ∈ A, (G.neighborFinset a ∩ B).card
      = ∑ a ∈ A, ∑ b ∈ B, (if G.Adj a b then 1 else 0) :=
        Finset.sum_congr rfl fun a _ => hcard B a
    _ = ∑ b ∈ B, ∑ a ∈ A, (if G.Adj a b then 1 else 0) := Finset.sum_comm
    _ = ∑ b ∈ B, ∑ a ∈ A, (if G.Adj b a then 1 else 0) :=
        Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
          (by simp only [G.adj_comm] : (if G.Adj a b then (1 : ℕ) else 0)
            = (if G.Adj b a then (1 : ℕ) else 0))
    _ = ∑ b ∈ B, (G.neighborFinset b ∩ A).card :=
        Finset.sum_congr rfl fun b _ => (hcard A b).symm

/-! ### 1. Fibre arithmetic at `n = 12`, `|S| = 4` -/

/-- Sum of `(|F_i| - 1)` over the `|S| + 1 = 5` fibres of `W` is `2`. -/
private lemma s4w26_fiber_defect (z : V) (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f) (hr : Fintype.card V = 12) :
    ∑ i : Fin (S.card + 1), ((delZ_s4_cutFiber z S f i).card - 1) = 2 := by
  classical
  have hsum : ∑ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card = 7 := by
    rw [delZ_s4_cutFiber_sum_card (z := z) (S := S) (f := f) hzS, hr, hS4]
  have hne : ∀ i : Fin (S.card + 1), 1 ≤ (delZ_s4_cutFiber z S f i).card :=
    fun i => Finset.card_pos.mpr (delZ_s4_cutFiber_nonempty z S f hf i)
  have hstep : ∑ i : Fin (S.card + 1), ((delZ_s4_cutFiber z S f i).card - 1)
      + ∑ _i : Fin (S.card + 1), (1 : ℕ)
      = ∑ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by have h := hne i; omega
  have hone : ∑ _i : Fin (S.card + 1), (1 : ℕ) = S.card + 1 := by simp
  rw [hone, hsum] at hstep
  omega

/-- Per-vertex in-fibre degree bound. -/
private lemma s4w26_fiber_term_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (S : Finset V)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)) (i : Fin (S.card + 1)) :
    ∀ w ∈ delZ_s4_cutFiber z S f i,
      (G.neighborFinset w ∩ delZ_s4_cutFiber z S f i).card
        ≤ (delZ_s4_cutFiber z S f i).card - 1 := by
  intro w hw
  have hsub : G.neighborFinset w ∩ delZ_s4_cutFiber z S f i
      ⊆ (delZ_s4_cutFiber z S f i).erase w := by
    intro x hx
    obtain ⟨hxN, hxF⟩ := Finset.mem_inter.mp hx
    have hxw : x ≠ w := by
      intro h
      rw [h] at hxN
      exact G.loopless.irrefl w ((G.mem_neighborFinset w w).mp hxN)
    exact Finset.mem_erase.mpr ⟨hxw, hxF⟩
  calc (G.neighborFinset w ∩ delZ_s4_cutFiber z S f i).card
      ≤ ((delZ_s4_cutFiber z S f i).erase w).card := Finset.card_le_card hsub
    _ = (delZ_s4_cutFiber z S f i).card - 1 := Finset.card_erase_of_mem hw

/-- Fibre-internal edge bound: `sum_{w in F_i} σ_w <= |F_i| (|F_i| - 1)`. -/
private lemma s4w26_fiber_sig_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (S : Finset V)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)) (i : Fin (S.card + 1)) :
    ∑ w ∈ delZ_s4_cutFiber z S f i,
        (G.neighborFinset w ∩ delZ_s4_cutFiber z S f i).card
      ≤ (delZ_s4_cutFiber z S f i).card * ((delZ_s4_cutFiber z S f i).card - 1) := by
  calc ∑ w ∈ delZ_s4_cutFiber z S f i,
          (G.neighborFinset w ∩ delZ_s4_cutFiber z S f i).card
      ≤ ∑ _w ∈ delZ_s4_cutFiber z S f i, ((delZ_s4_cutFiber z S f i).card - 1) :=
        Finset.sum_le_sum (fun w hw => s4w26_fiber_term_le G z S f i w hw)
    _ = (delZ_s4_cutFiber z S f i).card * ((delZ_s4_cutFiber z S f i).card - 1) := by
        rw [Finset.sum_const, smul_eq_mul]

/-- The `W`-internal edges split over the fibres. -/
private lemma s4w26_sigma_partition (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (S : Finset V) (hzS : z ∉ S)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    ∑ w ∈ Finset.univ \ (S ∪ {z}),
        (G.neighborFinset w ∩ (Finset.univ \ (S ∪ {z}))).card
      = ∑ i : Fin (S.card + 1),
          ∑ w ∈ delZ_s4_cutFiber z S f i,
            (G.neighborFinset w ∩ delZ_s4_cutFiber z S f i).card := by
  classical
  set W : Finset V := Finset.univ \ (S ∪ {z}) with hW
  have hWu : (Finset.univ : Finset (Fin (S.card + 1))).biUnion (delZ_s4_cutFiber z S f) = W :=
    s4w16_biUnion_fibers z S hzS f
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (S.card + 1)))
      (delZ_s4_cutFiber z S f) := delZ_s4_cutFiber_disjoint z S f
  have hstep1 : ∑ w ∈ W, (G.neighborFinset w ∩ W).card
      = ∑ i : Fin (S.card + 1), ∑ w ∈ delZ_s4_cutFiber z S f i,
          (G.neighborFinset w ∩ W).card := by
    rw [← hWu]
    rw [Finset.sum_biUnion (fun i _ j _ hij =>
      hdisj (Finset.mem_univ i) (Finset.mem_univ j) hij)]
  rw [hstep1]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun w hw => ?_
  have hsub1 : G.neighborFinset w ∩ W ⊆ G.neighborFinset w ∩ delZ_s4_cutFiber z S f i := by
    intro x hx
    obtain ⟨hxN, hxW⟩ := Finset.mem_inter.mp hx
    have hclosed := delZ_s4_cutFiber_closed G z S f hno i w hw x
      ((G.mem_neighborFinset w x).mp hxN)
    rcases hclosed with h | hS | hz
    · exact Finset.mem_inter.mpr ⟨hxN, h⟩
    · exact absurd hS (fun hs => (Finset.mem_sdiff.mp hxW).2 (Finset.mem_union_left _ hs))
    · exact absurd hz (fun h' => (Finset.mem_sdiff.mp hxW).2
        (Finset.mem_union_right _ (Finset.mem_singleton.mpr h')))
  have hsub2 : G.neighborFinset w ∩ delZ_s4_cutFiber z S f i ⊆ G.neighborFinset w ∩ W := by
    intro x hx
    obtain ⟨hxN, hxF⟩ := Finset.mem_inter.mp hx
    refine Finset.mem_inter.mpr ⟨hxN, ?_⟩
    rw [hW]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    simp only [delZ_s4_cutFiber, Finset.mem_filter] at hxF
    obtain ⟨h, _⟩ := hxF.2
    simp only [Finset.mem_union, Finset.mem_singleton]
    rintro (hS | hz)
    · exact h.2 hS
    · exact h.1 hz
  rw [Finset.Subset.antisymm hsub1 hsub2]

/-- `∑_W σ_w ≤ 6` (the `W`-internal degree sum at `n = 12`, `|S| = 4`). -/
private lemma s4w26_sigma_le6 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hr : Fintype.card V = 12) :
    ∑ w ∈ Finset.univ \ (S ∪ {z}),
        (G.neighborFinset w ∩ (Finset.univ \ (S ∪ {z}))).card ≤ 6 := by
  classical
  rw [s4w26_sigma_partition G z S hzS f hno]
  have hle3 : ∀ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card ≤ 3 :=
    fun i => s4w22_n12_k4_fiber_le3 z S hzS hS4 f hf hr i
  have hpos : ∀ i : Fin (S.card + 1), 1 ≤ (delZ_s4_cutFiber z S f i).card :=
    fun i => Finset.card_pos.mpr (delZ_s4_cutFiber_nonempty z S f hf i)
  have hdefect := s4w26_fiber_defect z S hzS hS4 f hf hr
  have hterm : ∀ i : Fin (S.card + 1),
      ∑ w ∈ delZ_s4_cutFiber z S f i,
          (G.neighborFinset w ∩ delZ_s4_cutFiber z S f i).card
        ≤ 3 * ((delZ_s4_cutFiber z S f i).card - 1) := by
    intro i
    have h1 := s4w26_fiber_sig_le G z S f i
    have h2 := hle3 i
    have h3 := hpos i
    have h4 : (delZ_s4_cutFiber z S f i).card * ((delZ_s4_cutFiber z S f i).card - 1)
        ≤ 3 * ((delZ_s4_cutFiber z S f i).card - 1) :=
      Nat.mul_le_mul_right _ h2
    omega
  calc ∑ i : Fin (S.card + 1), ∑ w ∈ delZ_s4_cutFiber z S f i,
          (G.neighborFinset w ∩ delZ_s4_cutFiber z S f i).card
      ≤ ∑ i : Fin (S.card + 1), 3 * ((delZ_s4_cutFiber z S f i).card - 1) :=
        Finset.sum_le_sum (fun i _ => hterm i)
    _ = 3 * ∑ i : Fin (S.card + 1), ((delZ_s4_cutFiber z S f i).card - 1) := by
        rw [Finset.mul_sum]
    _ = 6 := by rw [hdefect]

/-- **Equality case**: if `∑_W σ_w = 6`, then one fibre is a **triangle** and the other four
fibres are singletons. -/
private lemma s4w26_tri_structure (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hr : Fintype.card V = 12)
    (h6 : ∑ w ∈ Finset.univ \ (S ∪ {z}),
        (G.neighborFinset w ∩ (Finset.univ \ (S ∪ {z}))).card = 6) :
    ∃ i0 : Fin (S.card + 1),
      (delZ_s4_cutFiber z S f i0).card = 3 ∧
      (∀ j : Fin (S.card + 1), j ≠ i0 → (delZ_s4_cutFiber z S f j).card = 1) ∧
      (∀ v ∈ delZ_s4_cutFiber z S f i0,
        (G.neighborFinset v ∩ delZ_s4_cutFiber z S f i0).card = 2) := by
  classical
  have hpart := s4w26_sigma_partition G z S hzS f hno
  have hle3 : ∀ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card ≤ 3 :=
    fun i => s4w22_n12_k4_fiber_le3 z S hzS hS4 f hf hr i
  have hpos : ∀ i : Fin (S.card + 1), 1 ≤ (delZ_s4_cutFiber z S f i).card :=
    fun i => Finset.card_pos.mpr (delZ_s4_cutFiber_nonempty z S f hf i)
  have hdefect := s4w26_fiber_defect z S hzS hS4 f hf hr
  -- `6 <= ∑_i g_i <= 6` with `g_i = |F_i|(|F_i|-1)`
  have hle_sum : ∑ i : Fin (S.card + 1),
      ∑ w ∈ delZ_s4_cutFiber z S f i,
        (G.neighborFinset w ∩ delZ_s4_cutFiber z S f i).card ≤ 6 := by
    have hterm : ∀ i : Fin (S.card + 1),
        ∑ w ∈ delZ_s4_cutFiber z S f i,
            (G.neighborFinset w ∩ delZ_s4_cutFiber z S f i).card
          ≤ 3 * ((delZ_s4_cutFiber z S f i).card - 1) := by
      intro i
      have h1 := s4w26_fiber_sig_le G z S f i
      have h2 := hle3 i
      have h3 := hpos i
      have h4 : (delZ_s4_cutFiber z S f i).card * ((delZ_s4_cutFiber z S f i).card - 1)
          ≤ 3 * ((delZ_s4_cutFiber z S f i).card - 1) := Nat.mul_le_mul_right _ h2
      omega
    calc ∑ i : Fin (S.card + 1), ∑ w ∈ delZ_s4_cutFiber z S f i,
            (G.neighborFinset w ∩ delZ_s4_cutFiber z S f i).card
        ≤ ∑ i : Fin (S.card + 1), 3 * ((delZ_s4_cutFiber z S f i).card - 1) :=
          Finset.sum_le_sum (fun i _ => hterm i)
      _ = 3 * ∑ i : Fin (S.card + 1), ((delZ_s4_cutFiber z S f i).card - 1) := by
          rw [Finset.mul_sum]
      _ = 6 := by rw [hdefect]
  have hsum6 : ∑ i : Fin (S.card + 1),
      ∑ w ∈ delZ_s4_cutFiber z S f i,
        (G.neighborFinset w ∩ delZ_s4_cutFiber z S f i).card = 6 := by
    rw [← hpart]; exact h6
  -- equality in the termwise bound: every fibre has `|F_i| in {1,3}`... at least the
  -- `|F_i|(|F_i|-1) <= 3(|F_i|-1)` bound is tight, i.e. `|F_i| in {1,3}`.
  have htight : ∀ i : Fin (S.card + 1),
      ∑ w ∈ delZ_s4_cutFiber z S f i,
          (G.neighborFinset w ∩ delZ_s4_cutFiber z S f i).card
        = 3 * ((delZ_s4_cutFiber z S f i).card - 1) := by
    intro i0
    by_contra hne
    have hlt : ∑ w ∈ delZ_s4_cutFiber z S f i0,
          (G.neighborFinset w ∩ delZ_s4_cutFiber z S f i0).card
        < 3 * ((delZ_s4_cutFiber z S f i0).card - 1) := lt_of_le_of_ne
      (by
        have h1 := s4w26_fiber_sig_le G z S f i0
        have h2 := hle3 i0
        have h3 := hpos i0
        have h4 : (delZ_s4_cutFiber z S f i0).card * ((delZ_s4_cutFiber z S f i0).card - 1)
            ≤ 3 * ((delZ_s4_cutFiber z S f i0).card - 1) := Nat.mul_le_mul_right _ h2
        omega) hne
    have hlt2 : ∑ i : Fin (S.card + 1),
        ∑ w ∈ delZ_s4_cutFiber z S f i,
          (G.neighborFinset w ∩ delZ_s4_cutFiber z S f i).card
        < ∑ i : Fin (S.card + 1), 3 * ((delZ_s4_cutFiber z S f i).card - 1) :=
      Finset.sum_lt_sum (fun i _ => by
        have h1 := s4w26_fiber_sig_le G z S f i
        have h2 := hle3 i
        have h3 := hpos i
        have h4 : (delZ_s4_cutFiber z S f i).card * ((delZ_s4_cutFiber z S f i).card - 1)
            ≤ 3 * ((delZ_s4_cutFiber z S f i).card - 1) := Nat.mul_le_mul_right _ h2
        omega) ⟨i0, Finset.mem_univ i0, hlt⟩
    have h6' : ∑ i : Fin (S.card + 1), 3 * ((delZ_s4_cutFiber z S f i).card - 1) = 6 := by
      rw [← Finset.mul_sum, hdefect]; norm_num
    omega
  -- hence `|F_i| = 1` or `|F_i| = 3` for all `i`
  have hfib13 : ∀ i : Fin (S.card + 1),
      (delZ_s4_cutFiber z S f i).card = 1 ∨ (delZ_s4_cutFiber z S f i).card = 3 := by
    intro i
    have h1 := htight i
    have h2 := hpos i
    have h3 := hle3 i
    have h4 := s4w26_fiber_sig_le G z S f i
    -- `|F|(|F|-1) >= 3(|F|-1)` forces `|F| >= 3` (from `h1`: LHS = 3e)
    have h5 : (delZ_s4_cutFiber z S f i).card * ((delZ_s4_cutFiber z S f i).card - 1)
        ≥ 3 * ((delZ_s4_cutFiber z S f i).card - 1) := by omega
    have h6' : 3 ≤ (delZ_s4_cutFiber z S f i).card ∨ (delZ_s4_cutFiber z S f i).card - 1 = 0 := by
      by_contra h
      push_neg at h
      obtain ⟨hlt, hne⟩ := h
      have hpos2 : 0 < (delZ_s4_cutFiber z S f i).card - 1 := by omega
      have : (delZ_s4_cutFiber z S f i).card * ((delZ_s4_cutFiber z S f i).card - 1)
          < 3 * ((delZ_s4_cutFiber z S f i).card - 1) :=
        Nat.mul_lt_mul_of_pos_right hlt hpos2
      omega
    omega
  -- exactly one 3-fibre
  set A3 : Finset (Fin (S.card + 1)) :=
    Finset.univ.filter (fun i => (delZ_s4_cutFiber z S f i).card = 3) with hA3
  have hA3card : A3.card = 1 := by
    have hsum_e : ∑ i : Fin (S.card + 1), ((delZ_s4_cutFiber z S f i).card - 1) = 2 := hdefect
    have hsplit : ∑ i : Fin (S.card + 1), ((delZ_s4_cutFiber z S f i).card - 1)
        = ∑ i ∈ A3, ((delZ_s4_cutFiber z S f i).card - 1)
          + ∑ i ∈ Finset.univ \ A3, ((delZ_s4_cutFiber z S f i).card - 1) := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff)]
      congr 1
      exact (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm
    have hA3sum : ∑ i ∈ A3, ((delZ_s4_cutFiber z S f i).card - 1) = 2 * A3.card := by
      have : ∀ i ∈ A3, ((delZ_s4_cutFiber z S f i).card - 1) = 2 := by
        intro i hi
        have h := (Finset.mem_filter.mp hi).2
        omega
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
    have hrest0 : ∑ i ∈ Finset.univ \ A3, ((delZ_s4_cutFiber z S f i).card - 1) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hmem : i ∈ Finset.univ := Finset.mem_univ i
      have hnot : i ∉ A3 := (Finset.mem_sdiff.mp hi).2
      have h13 := hfib13 i
      have : (delZ_s4_cutFiber z S f i).card ≠ 3 := by
        intro h3
        exact hnot (Finset.mem_filter.mpr ⟨hmem, h3⟩)
      omega
    rw [hsplit, hA3sum, hrest0] at hsum_e
    omega
  obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hA3card
  have hi0mem : i0 ∈ A3 := by rw [hi0]; exact Finset.mem_singleton_self i0
  have hi0card : (delZ_s4_cutFiber z S f i0).card = 3 := (Finset.mem_filter.mp hi0mem).2
  refine ⟨i0, hi0card, ?_, ?_⟩
  · intro j hj
    have hnot : j ∉ A3 := by
      intro hmem
      have : j = i0 := by
        rw [hi0] at hmem
        exact Finset.mem_singleton.mp hmem
      exact hj this
    have h13 := hfib13 j
    have : (delZ_s4_cutFiber z S f j).card ≠ 3 := by
      intro h3
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h3⟩)
    omega
  · intro v hv
    have hsumv : ∑ w ∈ delZ_s4_cutFiber z S f i0,
        (G.neighborFinset w ∩ delZ_s4_cutFiber z S f i0).card = 6 := by
      have h := htight i0
      rw [hi0card] at h
      simpa using h
    have hsplit := (Finset.add_sum_erase (delZ_s4_cutFiber z S f i0)
      (fun w => (G.neighborFinset w ∩ delZ_s4_cutFiber z S f i0).card) hv).symm
    have hothers : ∑ w ∈ (delZ_s4_cutFiber z S f i0).erase v,
        (G.neighborFinset w ∩ delZ_s4_cutFiber z S f i0).card ≤ 4 := by
      have h1 : ∀ w ∈ (delZ_s4_cutFiber z S f i0).erase v,
          (G.neighborFinset w ∩ delZ_s4_cutFiber z S f i0).card ≤ 2 := by
        intro w hw
        have hw' := Finset.mem_of_mem_erase hw
        have h := s4w26_fiber_term_le G z S f i0 w hw'
        rw [hi0card] at h
        omega
      calc ∑ w ∈ (delZ_s4_cutFiber z S f i0).erase v,
              (G.neighborFinset w ∩ delZ_s4_cutFiber z S f i0).card
          ≤ ∑ _w ∈ (delZ_s4_cutFiber z S f i0).erase v, (2 : ℕ) :=
            Finset.sum_le_sum h1
        _ = 2 * ((delZ_s4_cutFiber z S f i0).erase v).card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = 4 := by
            rw [Finset.card_erase_of_mem hv, hi0card]
    have hle := s4w26_fiber_term_le G z S f i0 v hv
    rw [hi0card] at hle
    omega

/-! ### 2. The degree-sum splitting identity (`∑_W deg = ∑_W σ + ∑_T d`) -/

private lemma s4w26_degsum (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hr : Fintype.card V = 12) :
    28 ≤ (∑ w ∈ Finset.univ \ (S ∪ {z}),
        (G.neighborFinset w ∩ (Finset.univ \ (S ∪ {z}))).card)
      + (∑ t ∈ S ∪ {z}, (G.neighborFinset t ∩ (Finset.univ \ (S ∪ {z}))).card) := by
  classical
  set T : Finset V := S ∪ {z} with hT
  set W : Finset V := Finset.univ \ T with hW
  have hW' : W = Finset.univ \ (S ∪ {z}) := by rw [hW, hT]
  have hWcard : W.card = 7 := by
    have hTcard : T.card = 5 := by
      rw [hT, Finset.union_comm, Finset.singleton_union, Finset.card_insert_of_notMem hzS, hS4]
    have h2 : W.card = (Finset.univ : Finset V).card - T.card := by
      rw [hW, Finset.card_sdiff, Finset.inter_univ]
    rw [h2, Finset.card_univ, hTcard, hr]
  have hWz : ∀ w ∈ W, w ≠ z := by
    intro w hw hwz
    rw [hW] at hw
    have hzT : z ∈ T := by
      rw [hT]; exact Finset.mem_union_right _ (Finset.mem_singleton_self z)
    exact (Finset.mem_sdiff.mp hw).2 (hwz ▸ hzT)
  have hdeg : 28 ≤ ∑ w ∈ W, (G.neighborFinset w).card := by
    have h := Finset.sum_le_sum (s := W)
      (f := fun _ => (4 : ℕ)) (g := fun w => (G.neighborFinset w).card)
      (fun w hw => by rw [G.card_neighborFinset_eq_degree]; exact hrest w (hWz w hw))
    have h4 : ∑ _w ∈ W, (4 : ℕ) = 4 * W.card := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [h4, hWcard] at h
    exact h
  have hTW : T ∪ W = Finset.univ := by
    rw [hW]; exact Finset.union_sdiff_of_subset (Finset.subset_univ T)
  have hsplit : ∀ w : V, (G.neighborFinset w).card
      = (G.neighborFinset w ∩ W).card + (G.neighborFinset w ∩ T).card := by
    intro w
    have hunion : G.neighborFinset w
        = (G.neighborFinset w ∩ T) ∪ (G.neighborFinset w ∩ W) := by
      have hh := Finset.inter_union_distrib_left (G.neighborFinset w) T W
      rw [hTW, Finset.inter_univ] at hh
      exact hh
    have hdisj : Disjoint (G.neighborFinset w ∩ T) (G.neighborFinset w ∩ W) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_inter.mp hx1).2
      have h2 := (Finset.mem_inter.mp hx2).2
      rw [hW] at h2
      exact (Finset.mem_sdiff.mp h2).2 h1
    have h1 := congrArg Finset.card hunion
    rw [h1, Finset.card_union_of_disjoint hdisj]
    omega
  calc 28 ≤ ∑ w ∈ W, (G.neighborFinset w).card := hdeg
    _ = ∑ w ∈ W, (G.neighborFinset w ∩ W).card
          + ∑ w ∈ W, (G.neighborFinset w ∩ T).card := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun w _ => hsplit w
    _ = ∑ w ∈ W, (G.neighborFinset w ∩ W).card
          + ∑ t ∈ T, (G.neighborFinset t ∩ W).card := by rw [s4w26_dc G W T]
    _ = (∑ w ∈ Finset.univ \ (S ∪ {z}),
            (G.neighborFinset w ∩ (Finset.univ \ (S ∪ {z}))).card)
          + (∑ t ∈ S ∪ {z}, (G.neighborFinset t ∩ (Finset.univ \ (S ∪ {z}))).card) := by
        rw [← hW', ← hT]

/-! ### 3. A singleton-fibre vertex lies in `A ∩ B` when `|A| = |B| = 6` -/

private lemma s4w26_sing_in (z : V) (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f) (hr : Fintype.card V = 12)
    (A B : Finset V)
    (hA : A ⊆ Finset.univ \ (S ∪ {z})) (hB : B ⊆ Finset.univ \ (S ∪ {z}))
    (hAc : 6 ≤ A.card) (hBc : 6 ≤ B.card) :
    ∃ v : V, v ∈ A ∩ B ∧ ∃ h : v ≠ z ∧ v ∉ S,
      (delZ_s4_cutFiber z S f (f ⟨v, h.1, h.2⟩)).card = 1 := by
  classical
  set W : Finset V := Finset.univ \ (S ∪ {z}) with hW
  have hWcard : W.card = 7 := by
    have h1 : (S ∪ {z}).card = 5 := by
      rw [Finset.union_comm, Finset.singleton_union, Finset.card_insert_of_notMem hzS, hS4]
    have h2 : W.card = (Finset.univ : Finset V).card - (S ∪ {z}).card := by
      rw [hW, Finset.card_sdiff, Finset.inter_univ]
    rw [h2, Finset.card_univ, hr, h1]
  have hWm : ∀ w : V, w ∈ W ↔ w ≠ z ∧ w ∉ S := by
    intro w
    rw [hW]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton]
    constructor
    · intro h; exact ⟨fun hz => h (Or.inr hz), fun hS => h (Or.inl hS)⟩
    · rintro ⟨hz, hS⟩ h
      rcases h with h | h
      · exact hS h
      · exact hz h
  have hdefect := s4w26_fiber_defect z S hzS hS4 f hf hr
  have hpos : ∀ i : Fin (S.card + 1), 1 ≤ (delZ_s4_cutFiber z S f i).card :=
    fun i => Finset.card_pos.mpr (delZ_s4_cutFiber_nonempty z S f hf i)
  set P : Finset (Fin (S.card + 1)) :=
    Finset.univ.filter (fun i => 2 ≤ (delZ_s4_cutFiber z S f i).card) with hP
  have hPsum : ∑ i ∈ P, (delZ_s4_cutFiber z S f i).card ≤ 4 := by
    have h1 : ∑ i ∈ P, (delZ_s4_cutFiber z S f i).card
        ≤ ∑ i ∈ P, 2 * ((delZ_s4_cutFiber z S f i).card - 1) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have h2 : 2 ≤ (delZ_s4_cutFiber z S f i).card := (Finset.mem_filter.mp hi).2
      omega
    have h2 : ∑ i ∈ P, 2 * ((delZ_s4_cutFiber z S f i).card - 1)
        ≤ ∑ i : Fin (S.card + 1), 2 * ((delZ_s4_cutFiber z S f i).card - 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i _ _ => Nat.zero_le _)
    have h3 : ∑ i : Fin (S.card + 1), 2 * ((delZ_s4_cutFiber z S f i).card - 1)
        = 2 * ∑ i : Fin (S.card + 1), ((delZ_s4_cutFiber z S f i).card - 1) := by
      rw [Finset.mul_sum]
    rw [h3, hdefect] at h2
    omega
  have hUnion : (P.biUnion (fun i => delZ_s4_cutFiber z S f i)).card ≤ 4 := by
    rw [Finset.card_biUnion (fun i _ j _ hij =>
      (delZ_s4_cutFiber_disjoint z S f) (Finset.mem_univ i) (Finset.mem_univ j) hij)]
    exact hPsum
  have hAB : 5 ≤ (A ∩ B).card := by
    have h1 : A ∪ B ⊆ W := hW ▸ Finset.union_subset hA hB
    have h2 : (A ∪ B).card ≤ 7 := by
      calc (A ∪ B).card ≤ W.card := Finset.card_le_card h1
        _ = 7 := hWcard
    have h3 := Finset.card_union_add_card_inter A B
    omega
  have hne : ((A ∩ B) \ (P.biUnion (fun i => delZ_s4_cutFiber z S f i))).Nonempty := by
    apply Finset.card_pos.mp
    have hc : ((P.biUnion (fun i => delZ_s4_cutFiber z S f i)) ∩ (A ∩ B)).card ≤ 4 :=
      le_trans (Finset.card_le_card Finset.inter_subset_left) hUnion
    rw [Finset.card_sdiff]
    omega
  obtain ⟨v, hv⟩ := hne
  have hvAB : v ∈ A ∩ B := (Finset.mem_sdiff.mp hv).1
  have hvnot : v ∉ P.biUnion (fun i => delZ_s4_cutFiber z S f i) := (Finset.mem_sdiff.mp hv).2
  have hvW : v ∈ W := hW ▸ (hA (Finset.mem_inter.mp hvAB).1)
  obtain ⟨hvz, hvS⟩ := (hWm v).mp hvW
  refine ⟨v, hvAB, ⟨hvz, hvS⟩, ?_⟩
  set i := f ⟨v, hvz, hvS⟩ with hi
  have hvF : v ∈ delZ_s4_cutFiber z S f i := by
    simp only [delZ_s4_cutFiber, Finset.mem_filter]
    exact ⟨Finset.mem_univ v, ⟨hvz, hvS⟩, by rw [hi]⟩
  have hle1 : (delZ_s4_cutFiber z S f i).card ≤ 1 := by
    by_contra hgt
    push_neg at hgt
    have hiP : i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩
    exact hvnot (Finset.mem_biUnion.mpr ⟨i, hiP, hvF⟩)
  have hge1 := hpos i
  omega

/-! ### 4. Rigidity at `|N_W(s)| = 6`: the common miss `μ` -/

/-- **Pair form of the `d_s = 6` rigidity.**  If `s ∈ S` has `|N_W(s)| = 6` and `v, w` are
two `W`-neighbours of `s` with `v` in a singleton fibre and `f v ≠ f w`, then
`|N(v) ∩ T| = 4` and `T \ N(v) = {μ}` for a `μ ∈ T` that is missed by both `v` and `w`. -/
private lemma s4w26_pair_miss (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hno3 : S4W19NoStar3 G)
    (s : V) (hs : s ∈ S)
    (hds : (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card = 6)
    (v : V) (hvz : v ≠ z) (hvS : v ∉ S) (hsv : G.Adj s v)
    (hvs : (delZ_s4_cutFiber z S f (f ⟨v, hvz, hvS⟩)).card = 1)
    (w : V) (hwz : w ≠ z) (hwS : w ∉ S) (hsw : G.Adj s w)
    (hne : f ⟨v, hvz, hvS⟩ ≠ f ⟨w, hwz, hwS⟩) :
    (G.neighborFinset v ∩ (S ∪ {z})).card = 4 ∧
      ∃ μ : V, (S ∪ {z}) \ G.neighborFinset v = {μ} ∧ μ ∈ S ∪ {z} ∧
        μ ∉ G.neighborFinset v ∧ μ ∉ G.neighborFinset w := by
  classical
  set T : Finset V := S ∪ {z} with hT
  have hTcard : T.card = 5 := by
    rw [hT, Finset.union_comm, Finset.singleton_union, Finset.card_insert_of_notMem hzS, hS4]
  have hvF : v ∈ delZ_s4_cutFiber z S f (f ⟨v, hvz, hvS⟩) := by
    simp only [delZ_s4_cutFiber, Finset.mem_filter]
    exact ⟨Finset.mem_univ v, ⟨hvz, hvS⟩, trivial⟩
  have hmissv : (T \ G.neighborFinset v).card ≤ 1 := by
    have h := s4w23_singleton_miss_le1 G z hrest S hzS hS4 f hno (f ⟨v, hvz, hvS⟩) hvs v hvF
    rw [← hT] at h
    exact h
  have hrig := s4w24_rigid_of_d_eq6 G z hrest S hzS hS4 f hno hno3 s hs hds
    v hvz hvS hsv hvs w hwz hwS hsw hne
  obtain ⟨_, hU⟩ := hrig
  set U : Finset V := (G.neighborFinset s ∪ G.neighborFinset v ∪ G.neighborFinset w) ∩ T
    with hUdef
  have hUcard : U.card = 4 := hU
  have hvsub : G.neighborFinset v ∩ T ⊆ U := by
    intro x hx
    obtain ⟨hxN, hxT'⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hxN), hxT'⟩
  have hwsub : G.neighborFinset w ∩ T ⊆ U := by
    intro x hx
    obtain ⟨hxN, hxT'⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hxN, hxT'⟩
  have hτv_le : (G.neighborFinset v ∩ T).card ≤ 4 := by
    calc (G.neighborFinset v ∩ T).card ≤ U.card := Finset.card_le_card hvsub
      _ = 4 := hUcard
  have hτv : (G.neighborFinset v ∩ T).card = 4 := by
    have h := Finset.card_sdiff_add_card_inter T (G.neighborFinset v)
    rw [Finset.inter_comm] at h
    omega
  have hTdiff : (T \ G.neighborFinset v).card = 1 := by
    have h := Finset.card_sdiff_add_card_inter T (G.neighborFinset v)
    rw [Finset.inter_comm] at h
    omega
  have hUdiff : (T \ U).card = 1 := by
    have hUsub : U ⊆ T := Finset.inter_subset_right
    have h := Finset.card_sdiff_add_card_inter T U
    rw [Finset.inter_eq_right.mpr hUsub] at h
    omega
  have hsubdiff : T \ U ⊆ T \ G.neighborFinset v := by
    intro x hx
    obtain ⟨hxT', hxU⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨hxT', fun hxN => hxU (hvsub (Finset.mem_inter.mpr ⟨hxN, hxT'⟩))⟩
  have heqdiff : T \ U = T \ G.neighborFinset v :=
    Finset.eq_of_subset_of_card_le hsubdiff (by omega)
  have hsubw : T \ U ⊆ T \ G.neighborFinset w := by
    intro x hx
    obtain ⟨hxT', hxU⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨hxT', fun hxN => hxU (hwsub (Finset.mem_inter.mpr ⟨hxN, hxT'⟩))⟩
  obtain ⟨μ, hμ⟩ := Finset.card_eq_one.mp hTdiff
  have hmem : μ ∈ T \ G.neighborFinset v := by
    rw [hμ]; exact Finset.mem_singleton_self μ
  have hμT : μ ∈ T := (Finset.mem_sdiff.mp hmem).1
  have hμNv : μ ∉ G.neighborFinset v := (Finset.mem_sdiff.mp hmem).2
  have hμNw : μ ∉ G.neighborFinset w := by
    have hmemU : μ ∈ T \ U := by rw [heqdiff]; exact hmem
    exact (Finset.mem_sdiff.mp (hsubw hmemU)).2
  exact ⟨hτv, μ, hμ, hμT, hμNv, hμNw⟩

/-! ### 5. The common-miss lemma (public) -/

/-- **Rigidity at `|N_W(s)| = 6` — the common miss `μ`.**  Let `n = 12`, `|S| = 4`, and let
`s ∈ S` satisfy `|N_W(s)| = 6`.  Let `v ∈ W` be a **singleton-fibre** `W`-neighbour of `s`.
Then there is `μ ∈ S ∪ {z}` such that

* `μ` is adjacent to **no** `W`-neighbour of `s` (`N(μ) ∩ N_W(s) = ∅`), and
* every singleton-fibre `W`-neighbour `w` of `s` has `|N(w) ∩ T| = 4` and misses `μ`
  (`μ ∈ T \ N(w)`). -/
theorem s4w26_sing_rigid (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hno3 : S4W19NoStar3 G)
    (s : V) (hs : s ∈ S)
    (hds : (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card = 6)
    (v : V) (hvz : v ≠ z) (hvS : v ∉ S) (hsv : G.Adj s v)
    (hvs : (delZ_s4_cutFiber z S f (f ⟨v, hvz, hvS⟩)).card = 1) :
    ∃ μ : V, μ ∈ S ∪ {z} ∧
      (∀ w : V, w ∈ G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z})) → ¬ G.Adj μ w) ∧
      (∀ (w : V) (hwz : w ≠ z) (hwS : w ∉ S), G.Adj s w →
        (delZ_s4_cutFiber z S f (f ⟨w, hwz, hwS⟩)).card = 1 →
        (G.neighborFinset w ∩ (S ∪ {z})).card = 4 ∧
          μ ∈ (S ∪ {z}) \ G.neighborFinset w) := by
  classical
  set T : Finset V := S ∪ {z} with hT
  set W : Finset V := Finset.univ \ T with hW
  have hW' : W = Finset.univ \ (S ∪ {z}) := by rw [hW, hT]
  have memW : ∀ x : V, x ∈ W → x ≠ z ∧ x ∉ S := by
    intro x hx
    rw [hW'] at hx
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton] at hx
    exact ⟨fun hz => hx (Or.inr hz), fun hS => hx (Or.inl hS)⟩
  have memW' : ∀ x : V, x ≠ z → x ∉ S → x ∈ W := by
    intro x hx hx'
    rw [hW']
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton]
    rintro (h | h)
    · exact hx' h
    · exact hx h
  have hFv : delZ_s4_cutFiber z S f (f ⟨v, hvz, hvS⟩) = {v} := by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hvs
    have hvmem : v ∈ delZ_s4_cutFiber z S f (f ⟨v, hvz, hvS⟩) := by
      simp only [delZ_s4_cutFiber, Finset.mem_filter]
      exact ⟨Finset.mem_univ v, ⟨hvz, hvS⟩, trivial⟩
    rw [ha] at hvmem
    rw [Finset.mem_singleton] at hvmem
    rw [ha, hvmem]
  -- a partner `w0 ≠ v` in `A_s`
  have hAc : (G.neighborFinset s ∩ W).card = 6 := by rw [hW']; exact hds
  have hex : ∃ w0 ∈ G.neighborFinset s ∩ W, w0 ≠ v := by
    by_contra hall
    push_neg at hall
    have hsub : G.neighborFinset s ∩ W ⊆ {v} := fun x hx =>
      Finset.mem_singleton.mpr (hall x hx)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_singleton, hAc] at hc
    omega
  obtain ⟨w0, hw0A, hw0ne⟩ := hex
  obtain ⟨hw0z, hw0S⟩ := memW w0 (Finset.mem_inter.mp hw0A).2
  have hsw0 : G.Adj s w0 := (G.mem_neighborFinset s w0).mp (Finset.mem_inter.mp hw0A).1
  have hne0 : f ⟨v, hvz, hvS⟩ ≠ f ⟨w0, hw0z, hw0S⟩ := by
    intro heq
    have hw0F : w0 ∈ delZ_s4_cutFiber z S f (f ⟨v, hvz, hvS⟩) := by
      simp only [delZ_s4_cutFiber, Finset.mem_filter]
      exact ⟨Finset.mem_univ w0, ⟨hw0z, hw0S⟩, heq.symm⟩
    rw [hFv, Finset.mem_singleton] at hw0F
    exact hw0ne hw0F
  obtain ⟨hτv, μ, hμeq, hμT, hμNv, hμNw0⟩ :=
    s4w26_pair_miss G z hrest S hzS hS4 f hno hno3 s hs hds v hvz hvS hsv hvs
      w0 hw0z hw0S hsw0 hne0
  refine ⟨μ, by simpa [← hT] using hμT, ?_, ?_⟩
  · intro w hw
    obtain ⟨hwz, hwS⟩ := memW w (Finset.mem_inter.mp hw).2
    have hsw : G.Adj s w := (G.mem_neighborFinset s w).mp (Finset.mem_inter.mp hw).1
    rcases eq_or_ne w v with hwv | hne
    · intro hadj
      exact hμNv ((G.mem_neighborFinset v μ).mpr (hwv ▸ hadj.symm))
    · have hne1 : f ⟨v, hvz, hvS⟩ ≠ f ⟨w, hwz, hwS⟩ := by
        intro heq
        have hwF : w ∈ delZ_s4_cutFiber z S f (f ⟨v, hvz, hvS⟩) := by
          simp only [delZ_s4_cutFiber, Finset.mem_filter]
          exact ⟨Finset.mem_univ w, ⟨hwz, hwS⟩, heq.symm⟩
        rw [hFv, Finset.mem_singleton] at hwF
        exact hne hwF
      obtain ⟨_, ν, hνeq, _, _, hνNw⟩ :=
        s4w26_pair_miss G z hrest S hzS hS4 f hno hno3 s hs hds v hvz hvS hsv hvs
          w hwz hwS hsw hne1
      have hνμ : ν = μ := by
        have hmem : ν ∈ T \ G.neighborFinset v := by
          have h := hνeq
          rw [← hT] at h
          rw [h]; exact Finset.mem_singleton_self ν
        have h2 := hμeq
        rw [← hT] at h2
        rw [h2, Finset.mem_singleton] at hmem
        exact hmem
      intro hadj
      exact hνNw (by rw [hνμ]; exact (G.mem_neighborFinset w μ).mpr hadj.symm)
  · intro w hwz hwS hsw hwsing
    rcases eq_or_ne w v with hwv | hne
    · refine ⟨?_, ?_⟩
      · rw [hwv]; exact hτv
      · have h := hμeq
        rw [hwv, h]; exact Finset.mem_singleton_self μ
    · have hne1 : f ⟨w, hwz, hwS⟩ ≠ f ⟨v, hvz, hvS⟩ := by
        intro heq
        have hwF : w ∈ delZ_s4_cutFiber z S f (f ⟨v, hvz, hvS⟩) := by
          simp only [delZ_s4_cutFiber, Finset.mem_filter]
          exact ⟨Finset.mem_univ w, ⟨hwz, hwS⟩, heq⟩
        rw [hFv, Finset.mem_singleton] at hwF
        exact hne hwF
      obtain ⟨hτw, ν, hνeq, hνT, _, hνNv⟩ :=
        s4w26_pair_miss G z hrest S hzS hS4 f hno hno3 s hs hds w hwz hwS hsw hwsing
          v hvz hvS hsv hne1
      have hνμ : ν = μ := by
        have hmem : ν ∈ T \ G.neighborFinset v := by
          refine Finset.mem_sdiff.mpr ⟨?_, hνNv⟩
          have h := hνT
          rw [← hT] at h
          exact h
        have h2 := hμeq
        rw [← hT] at h2
        rw [h2, Finset.mem_singleton] at hmem
        exact hmem
      exact ⟨by simpa [← hT] using hτw, by rw [hνeq, hνμ]; exact Finset.mem_singleton_self μ⟩



/-! ### 6. Audit -/

#check @WOWII190.s4w26_sing_rigid
#print axioms WOWII190.s4w26_sing_rigid
#check @WOWII190.s4w26_pair_miss
#print axioms WOWII190.s4w26_pair_miss
#check @WOWII190.s4w26_sing_in
#print axioms WOWII190.s4w26_sing_in
#check @WOWII190.s4w26_tri_structure
#print axioms WOWII190.s4w26_tri_structure
#check @WOWII190.s4w26_sigma_le6
#print axioms WOWII190.s4w26_sigma_le6

end WOWII190
