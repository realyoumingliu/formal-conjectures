import WOWII190.R38_S4_KCells26

/-!
# `R38_S4_KCells28.lean` — `s = 4`, `k >= 3`, `hTdisc`: `n = 12`, `|S| = 4` — the cell CLOSES

Session 12 (R38, `s = 4`, window `11 <= n <= 16`), continuing Milestone 26.

* `SS0-SS6` are a **public** (renamed `s4w28_*`) copy of `R38_S4_KCells27`
  (fibre bricks, `fibOf/sig/tau` layer, `d6_rigid`, and **`s4w28_two_d6`**:
  no two centres of `|N_W| = 6`).
* `SS7` `s4w28_sig_cases`: `sum_W sigma <= 4` or `sum_W sigma = 6`.
* `SS8` **(C)** `s4w28_no_d6_of_sig_le4`
* `SS9` **(D)** `s4w28_no_d6_of_sig_eq6`
* `SS10` **L2** `s4w28_L2`

No `sorry`, no `native_decide`, no new axioms.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### 0-3. Private copies of the `n = 12`, `|S| = 4` fibre bricks -/

/-! ### 0. Double counting (private copy) -/

lemma s4w28_dc (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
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
lemma s4w28_fiber_defect (z : V) (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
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
lemma s4w28_fiber_term_le (G : SimpleGraph V) [DecidableRel G.Adj]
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
lemma s4w28_fiber_sig_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (S : Finset V)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)) (i : Fin (S.card + 1)) :
    ∑ w ∈ delZ_s4_cutFiber z S f i,
        (G.neighborFinset w ∩ delZ_s4_cutFiber z S f i).card
      ≤ (delZ_s4_cutFiber z S f i).card * ((delZ_s4_cutFiber z S f i).card - 1) := by
  calc ∑ w ∈ delZ_s4_cutFiber z S f i,
          (G.neighborFinset w ∩ delZ_s4_cutFiber z S f i).card
      ≤ ∑ _w ∈ delZ_s4_cutFiber z S f i, ((delZ_s4_cutFiber z S f i).card - 1) :=
        Finset.sum_le_sum (fun w hw => s4w28_fiber_term_le G z S f i w hw)
    _ = (delZ_s4_cutFiber z S f i).card * ((delZ_s4_cutFiber z S f i).card - 1) := by
        rw [Finset.sum_const, smul_eq_mul]

/-- The `W`-internal edges split over the fibres. -/
lemma s4w28_sigma_partition (G : SimpleGraph V) [DecidableRel G.Adj]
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
lemma s4w28_sigma_le6 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hr : Fintype.card V = 12) :
    ∑ w ∈ Finset.univ \ (S ∪ {z}),
        (G.neighborFinset w ∩ (Finset.univ \ (S ∪ {z}))).card ≤ 6 := by
  classical
  rw [s4w28_sigma_partition G z S hzS f hno]
  have hle3 : ∀ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card ≤ 3 :=
    fun i => s4w22_n12_k4_fiber_le3 z S hzS hS4 f hf hr i
  have hpos : ∀ i : Fin (S.card + 1), 1 ≤ (delZ_s4_cutFiber z S f i).card :=
    fun i => Finset.card_pos.mpr (delZ_s4_cutFiber_nonempty z S f hf i)
  have hdefect := s4w28_fiber_defect z S hzS hS4 f hf hr
  have hterm : ∀ i : Fin (S.card + 1),
      ∑ w ∈ delZ_s4_cutFiber z S f i,
          (G.neighborFinset w ∩ delZ_s4_cutFiber z S f i).card
        ≤ 3 * ((delZ_s4_cutFiber z S f i).card - 1) := by
    intro i
    have h1 := s4w28_fiber_sig_le G z S f i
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
lemma s4w28_tri_structure (G : SimpleGraph V) [DecidableRel G.Adj]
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
  have hpart := s4w28_sigma_partition G z S hzS f hno
  have hle3 : ∀ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card ≤ 3 :=
    fun i => s4w22_n12_k4_fiber_le3 z S hzS hS4 f hf hr i
  have hpos : ∀ i : Fin (S.card + 1), 1 ≤ (delZ_s4_cutFiber z S f i).card :=
    fun i => Finset.card_pos.mpr (delZ_s4_cutFiber_nonempty z S f hf i)
  have hdefect := s4w28_fiber_defect z S hzS hS4 f hf hr
  -- `6 <= ∑_i g_i <= 6` with `g_i = |F_i|(|F_i|-1)`
  have hle_sum : ∑ i : Fin (S.card + 1),
      ∑ w ∈ delZ_s4_cutFiber z S f i,
        (G.neighborFinset w ∩ delZ_s4_cutFiber z S f i).card ≤ 6 := by
    have hterm : ∀ i : Fin (S.card + 1),
        ∑ w ∈ delZ_s4_cutFiber z S f i,
            (G.neighborFinset w ∩ delZ_s4_cutFiber z S f i).card
          ≤ 3 * ((delZ_s4_cutFiber z S f i).card - 1) := by
      intro i
      have h1 := s4w28_fiber_sig_le G z S f i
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
        have h1 := s4w28_fiber_sig_le G z S f i0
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
        have h1 := s4w28_fiber_sig_le G z S f i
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
    have h4 := s4w28_fiber_sig_le G z S f i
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
        have h := s4w28_fiber_term_le G z S f i0 w hw'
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
    have hle := s4w28_fiber_term_le G z S f i0 v hv
    rw [hi0card] at hle
    omega

/-! ### 2. The degree-sum splitting identity (`∑_W deg = ∑_W σ + ∑_T d`) -/

lemma s4w28_degsum (G : SimpleGraph V) [DecidableRel G.Adj]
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
          + ∑ t ∈ T, (G.neighborFinset t ∩ W).card := by rw [s4w28_dc G W T]
    _ = (∑ w ∈ Finset.univ \ (S ∪ {z}),
            (G.neighborFinset w ∩ (Finset.univ \ (S ∪ {z}))).card)
          + (∑ t ∈ S ∪ {z}, (G.neighborFinset t ∩ (Finset.univ \ (S ∪ {z}))).card) := by
        rw [← hW', ← hT]

/-! ### 3. A singleton-fibre vertex lies in `A ∩ B` when `|A| = |B| = 6` -/

lemma s4w28_sing_in (z : V) (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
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
  have hdefect := s4w28_fiber_defect z S hzS hS4 f hf hr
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

/-! ### 4. `W`-vertices: `fibOf`, `sigma`, `tau` and the basic identities -/

/-- The fibre of `w` as a `Finset` (`∅` for `w ∉ W`). -/
def s4w28_fibOf (z : V) (S : Finset V)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)) (w : V) : Finset V :=
  if h : w ≠ z ∧ w ∉ S then delZ_s4_cutFiber z S f (f ⟨w, h.1, h.2⟩) else ∅

lemma s4w28_fibOf_eq {z : V} {S : Finset V}
    {f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)} {w : V}
    (h : w ≠ z ∧ w ∉ S) :
    s4w28_fibOf z S f w = delZ_s4_cutFiber z S f (f ⟨w, h.1, h.2⟩) := by
  rw [s4w28_fibOf]
  exact dif_pos h

lemma s4w28_mem_delZ {z : V} {S : Finset V} {k : ℕ}
    {f : {w : V // w ≠ z ∧ w ∉ S} → Fin k} {i : Fin k} {v : V}
    (h : v ≠ z ∧ v ∉ S) (hi : f ⟨v, h.1, h.2⟩ = i) :
    v ∈ delZ_s4_cutFiber z S f i :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ v, h, hi⟩

/-- In-fibre degree `sigma`. -/
def s4w28_sig (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) (S : Finset V)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)) (w : V) : ℕ :=
  (G.neighborFinset w ∩ s4w28_fibOf z S f w).card

/-- `T`-degree `tau`. -/
def s4w28_tau (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) (S : Finset V) (w : V) : ℕ :=
  (G.neighborFinset w ∩ (S ∪ {z})).card

lemma s4w28_fibmem {z : V} {S : Finset V} {k : ℕ}
    {f : {w : V // w ≠ z ∧ w ∉ S} → Fin k} {i : Fin k} {v : V}
    (hv : v ∈ delZ_s4_cutFiber z S f i) :
    ∃ h : v ≠ z ∧ v ∉ S, f ⟨v, h.1, h.2⟩ = i := by
  simp only [delZ_s4_cutFiber, Finset.mem_filter] at hv
  exact hv.2

lemma s4w28_Tcard (z : V) (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4) :
    (S ∪ {z}).card = 5 := by
  rw [Finset.union_comm, Finset.singleton_union, Finset.card_insert_of_notMem hzS, hS4]

lemma s4w28_Wcard (z : V) (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
    (hr : Fintype.card V = 12) :
    (Finset.univ \ (S ∪ {z})).card = 7 := by
  classical
  have h2 : (Finset.univ \ (S ∪ {z})).card
      = (Finset.univ : Finset V).card - (S ∪ {z}).card := by
    rw [Finset.card_sdiff, Finset.inter_univ]
  rw [h2, Finset.card_univ, hr, s4w28_Tcard z S hzS hS4]

lemma s4w28_Wmem (z : V) (S : Finset V) (w : V) :
    w ∈ Finset.univ \ (S ∪ {z}) ↔ w ≠ z ∧ w ∉ S := by
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
    Finset.mem_singleton]
  constructor
  · intro h; exact ⟨fun hz => h (Or.inr hz), fun hS => h (Or.inl hS)⟩
  · rintro ⟨hz, hS⟩ (h | h)
    · exact hS h
    · exact hz h

lemma s4w28_mem_fibOf {z : V} {S : Finset V}
    {f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)} {w x : V}
    (hx : x ∈ s4w28_fibOf z S f w) : x ≠ z ∧ x ∉ S := by
  classical
  by_cases h : w ≠ z ∧ w ∉ S
  · rw [s4w28_fibOf_eq (f := f) h] at hx
    simp only [delZ_s4_cutFiber, Finset.mem_filter] at hx
    exact hx.2.choose
  · rw [s4w28_fibOf, dif_neg h] at hx
    exact absurd hx (Finset.notMem_empty x)

lemma s4w28_self_mem_fibOf {z : V} {S : Finset V}
    {f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)} {w : V} (h : w ≠ z ∧ w ∉ S) :
    w ∈ s4w28_fibOf z S f w := by
  rw [s4w28_fibOf_eq (f := f) h]
  exact s4w28_mem_delZ h rfl

lemma s4w28_fibOf_congr {z : V} {S : Finset V}
    {f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)} {w x : V}
    (hw : w ≠ z ∧ w ∉ S) (hx : x ∈ s4w28_fibOf z S f w) :
    s4w28_fibOf z S f x = s4w28_fibOf z S f w := by
  classical
  have hxp : x ≠ z ∧ x ∉ S := s4w28_mem_fibOf hx
  rw [s4w28_fibOf_eq (f := f) hw] at hx
  simp only [delZ_s4_cutFiber, Finset.mem_filter] at hx
  have hfx : f ⟨x, hxp⟩ = f ⟨w, hw⟩ := hx.2.choose_spec
  rw [s4w28_fibOf_eq (f := f) hxp, s4w28_fibOf_eq (f := f) hw, hfx]

/-- Degree split on `W`: `deg w = sigma w + tau w`. -/
lemma s4w28_split (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) (S : Finset V)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (w : V) (hwz : w ≠ z) (hwS : w ∉ S) :
    s4w28_sig G z S f w + s4w28_tau G z S w = G.degree w := by
  have h := s4w20_deg_split G z S f hno w hwz hwS
  rw [s4w28_sig, s4w28_tau, s4w28_fibOf_eq (f := f) ⟨hwz, hwS⟩]
  exact h

/-- `sigma w = |N(w) ∩ W|`. -/
lemma s4w28_sig_eq_W (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) (S : Finset V)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (w : V) (hwz : w ≠ z) (hwS : w ∉ S) :
    s4w28_sig G z S f w = (G.neighborFinset w ∩ (Finset.univ \ (S ∪ {z}))).card := by
  classical
  rw [s4w28_sig, s4w28_fibOf_eq (f := f) ⟨hwz, hwS⟩]
  congr 1
  ext x
  constructor
  · intro hx
    obtain ⟨hxN, hxF⟩ := Finset.mem_inter.mp hx
    simp only [delZ_s4_cutFiber, Finset.mem_filter] at hxF
    refine Finset.mem_inter.mpr ⟨hxN, ?_⟩
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton]
    rintro (h | h)
    · exact hxF.2.choose.2 h
    · exact hxF.2.choose.1 h
  · intro hx
    obtain ⟨hxN, hxW⟩ := Finset.mem_inter.mp hx
    obtain ⟨_, hxnotT⟩ := Finset.mem_sdiff.mp hxW
    have hxz : x ≠ z := fun h => hxnotT (by simp [h])
    have hxS : x ∉ S := fun h => hxnotT (by simp [h])
    have hwF : w ∈ delZ_s4_cutFiber z S f (f ⟨w, hwz, hwS⟩) :=
      s4w28_mem_delZ ⟨hwz, hwS⟩ rfl
    refine Finset.mem_inter.mpr ⟨hxN, ?_⟩
    rcases delZ_s4_cutFiber_closed G z S f hno (f ⟨w, hwz, hwS⟩) w hwF x
      ((G.mem_neighborFinset w x).mp hxN) with h | h | h
    · exact h
    · exact absurd h hxS
    · exact absurd h hxz

/-- `sum_W sigma` splits over the fibres. -/
lemma s4w28_sig_sum (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) (S : Finset V)
    (hzS : z ∉ S)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    ∑ w ∈ Finset.univ \ (S ∪ {z}), s4w28_sig G z S f w
      = ∑ i : Fin (S.card + 1), ∑ w ∈ delZ_s4_cutFiber z S f i,
          (G.neighborFinset w ∩ delZ_s4_cutFiber z S f i).card := by
  rw [← s4w16_sum_fibers z S hzS f (fun w : V => s4w28_sig G z S f w)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun w hw => ?_
  obtain ⟨hpair, hfi⟩ := s4w28_fibmem (f := f) hw
  rw [s4w28_sig, s4w28_fibOf_eq (f := f) hpair, hfi]

/-- `sum_W deg w = sum_W sigma + sum_T |N_W(t)|`. -/
lemma s4w28_deg_eq (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) (S : Finset V)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    ∑ w ∈ Finset.univ \ (S ∪ {z}), G.degree w
      = (∑ w ∈ Finset.univ \ (S ∪ {z}), s4w28_sig G z S f w)
        + (∑ t ∈ S ∪ {z}, (G.neighborFinset t ∩ (Finset.univ \ (S ∪ {z}))).card) := by
  have h1 : ∀ w ∈ Finset.univ \ (S ∪ {z}),
      G.degree w = s4w28_sig G z S f w + s4w28_tau G z S w := by
    intro w hw
    obtain ⟨hwz, hwS⟩ := (s4w28_Wmem (z := z) (S := S) w).mp hw
    exact (s4w28_split G z S f hno w hwz hwS).symm
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
  congr 1
  exact s4w16_double_count G z S

/-- `28 <= sum_W sigma + sum_T |N_W(t)|` (`deg w >= 4` on `W`). -/
lemma s4w28_degsum28 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hr : Fintype.card V = 12) :
    28 ≤ (∑ w ∈ Finset.univ \ (S ∪ {z}), s4w28_sig G z S f w)
      + (∑ t ∈ S ∪ {z}, (G.neighborFinset t ∩ (Finset.univ \ (S ∪ {z}))).card) := by
  have h := s4w28_degsum G z hrest S hzS hS4 f hf hno hr
  have hsig : (∑ w ∈ Finset.univ \ (S ∪ {z}),
        (G.neighborFinset w ∩ (Finset.univ \ (S ∪ {z}))).card)
      = ∑ w ∈ Finset.univ \ (S ∪ {z}), s4w28_sig G z S f w :=
    Finset.sum_congr rfl fun w hw => by
      obtain ⟨hwz, hwS⟩ := (s4w28_Wmem (z := z) (S := S) w).mp hw
      exact (s4w28_sig_eq_W G z S f hno w hwz hwS).symm
  rw [hsig] at h
  exact h

/-- `28 <= sum_W deg w`. -/
lemma s4w28_Wdeg_ge (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4) (hr : Fintype.card V = 12) :
    28 ≤ ∑ w ∈ Finset.univ \ (S ∪ {z}), G.degree w := by
  have h := Finset.sum_le_sum (s := Finset.univ \ (S ∪ {z}))
    (f := fun _ => (4 : ℕ)) (g := fun w => G.degree w)
    (fun w hw => hrest w ((s4w28_Wmem (z := z) (S := S) w).mp hw).1)
  have h4 : ∑ _w ∈ Finset.univ \ (S ∪ {z}), (4 : ℕ)
      = 4 * (Finset.univ \ (S ∪ {z}) : Finset V).card := by
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [h4, s4w28_Wcard z S hzS hS4 hr] at h
  exact h

/-- At most 4 non-singleton `W`-vertices. -/
lemma s4w28_nonSing_le4 (z : V) (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f) (hr : Fintype.card V = 12) :
    ((Finset.univ \ (S ∪ {z})).filter (fun w => (s4w28_fibOf z S f w).card ≠ 1)).card ≤ 4 := by
  classical
  rcases s4w23_n12_k4_pattern z S hzS hS4 f hf hr with ⟨i, h3i, h1⟩ | ⟨i, i', hne, h2i, h2i', h1⟩
  · have hsub : (Finset.univ \ (S ∪ {z})).filter
          (fun w => (s4w28_fibOf z S f w).card ≠ 1) ⊆ delZ_s4_cutFiber z S f i := by
      intro w hw
      rw [Finset.mem_filter] at hw
      obtain ⟨hwW, hne1⟩ := hw
      obtain ⟨hwz, hwS⟩ := (s4w28_Wmem (z := z) (S := S) w).mp hwW
      have hj : f ⟨w, hwz, hwS⟩ = i := by
        by_contra hji
        have hc : (delZ_s4_cutFiber z S f (f ⟨w, hwz, hwS⟩)).card = 1 := h1 _ hji
        rw [s4w28_fibOf_eq (f := f) ⟨hwz, hwS⟩] at hne1
        exact hne1 hc
      simp only [delZ_s4_cutFiber, Finset.mem_filter]
      exact ⟨Finset.mem_univ w, ⟨hwz, hwS⟩, hj⟩
    have h := Finset.card_le_card hsub
    rw [h3i] at h
    omega
  · have hsub : (Finset.univ \ (S ∪ {z})).filter
          (fun w => (s4w28_fibOf z S f w).card ≠ 1)
        ⊆ delZ_s4_cutFiber z S f i ∪ delZ_s4_cutFiber z S f i' := by
      intro w hw
      rw [Finset.mem_filter] at hw
      obtain ⟨hwW, hne1⟩ := hw
      obtain ⟨hwz, hwS⟩ := (s4w28_Wmem (z := z) (S := S) w).mp hwW
      have hj : f ⟨w, hwz, hwS⟩ = i ∨ f ⟨w, hwz, hwS⟩ = i' := by
        by_contra hcon
        push_neg at hcon
        have hc : (delZ_s4_cutFiber z S f (f ⟨w, hwz, hwS⟩)).card = 1 := h1 _ hcon.1 hcon.2
        rw [s4w28_fibOf_eq (f := f) ⟨hwz, hwS⟩] at hne1
        exact hne1 hc
      simp only [delZ_s4_cutFiber, Finset.mem_filter, Finset.mem_union]
      rcases hj with hj | hj
      · exact Or.inl ⟨Finset.mem_univ w, ⟨hwz, hwS⟩, hj⟩
      · exact Or.inr ⟨Finset.mem_univ w, ⟨hwz, hwS⟩, hj⟩
    calc ((Finset.univ \ (S ∪ {z})).filter (fun w => (s4w28_fibOf z S f w).card ≠ 1)).card
        ≤ (delZ_s4_cutFiber z S f i ∪ delZ_s4_cutFiber z S f i').card :=
          Finset.card_le_card hsub
      _ ≤ (delZ_s4_cutFiber z S f i).card + (delZ_s4_cutFiber z S f i').card :=
          Finset.card_union_le _ _
      _ = 4 := by rw [h2i, h2i']

/-- A set of `>= 6` `W`-vertices contains a singleton-fibre vertex. -/
lemma s4w28_exists_singleton (z : V) (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f) (hr : Fintype.card V = 12)
    (A : Finset V) (hAW : A ⊆ Finset.univ \ (S ∪ {z})) (hAc : 6 ≤ A.card) :
    ∃ v : V, v ∈ A ∧ ∃ h : v ≠ z ∧ v ∉ S,
      (delZ_s4_cutFiber z S f (f ⟨v, h.1, h.2⟩)).card = 1 := by
  classical
  set NS : Finset V := (Finset.univ \ (S ∪ {z})).filter
    (fun w => (s4w28_fibOf z S f w).card ≠ 1) with hNS
  have hNSc : NS.card ≤ 4 := s4w28_nonSing_le4 z S hzS hS4 f hf hr
  have hcard : 2 ≤ (A \ NS).card := by
    have h1 : (A \ NS).card = A.card - (NS ∩ A).card := Finset.card_sdiff
    have h2 : (NS ∩ A).card ≤ 4 :=
      le_trans (Finset.card_le_card Finset.inter_subset_left) hNSc
    omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (A \ NS).card)
  obtain ⟨hvA, hvNS⟩ := Finset.mem_sdiff.mp hv
  have hvW : v ∈ Finset.univ \ (S ∪ {z}) := hAW hvA
  obtain ⟨hvz, hvS⟩ := (s4w28_Wmem (z := z) (S := S) v).mp hvW
  have hcard1 : (s4w28_fibOf z S f v).card = 1 := by
    by_contra hne1
    exact hvNS (Finset.mem_filter.mpr ⟨hvW, hne1⟩)
  refine ⟨v, hvA, ⟨hvz, hvS⟩, ?_⟩
  rwa [← s4w28_fibOf_eq (f := f) ⟨hvz, hvS⟩]


/-! ### 5. The `d = 6` rigidity package and the fibre closure -/

/-- The miss of a singleton-fibre vertex is unique. -/
lemma s4w28_miss_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (w μ : V) (hwsing : (s4w28_fibOf z S f w).card = 1)
    (hμw : μ ∈ (S ∪ {z}) \ G.neighborFinset w) :
    (S ∪ {z}) \ G.neighborFinset w = {μ} := by
  classical
  have hwW : w ≠ z ∧ w ∉ S := by
    by_contra hcon
    rw [s4w28_fibOf, dif_neg hcon] at hwsing
    simp at hwsing
  have hwsing' : (delZ_s4_cutFiber z S f (f ⟨w, hwW.1, hwW.2⟩)).card = 1 := by
    rw [← s4w28_fibOf_eq (f := f) hwW]; exact hwsing
  have hle : ((S ∪ {z}) \ G.neighborFinset w).card ≤ 1 :=
    s4w23_singleton_miss_le1 G z hrest S hzS hS4 f hno (f ⟨w, hwW.1, hwW.2⟩) hwsing' w
      (s4w28_mem_delZ hwW rfl)
  have hpos : 0 < ((S ∪ {z}) \ G.neighborFinset w).card := Finset.card_pos.mpr ⟨μ, hμw⟩
  have hc1 : ((S ∪ {z}) \ G.neighborFinset w).card = 1 := by omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc1
  rw [ha, Finset.mem_singleton] at hμw
  rw [ha, hμw]

/-- At a centre `x` with `|N_W(x)| = 6`, in-fibre edges at `W`-neighbours of `x` have both
ends in `N_W(x)`. -/
lemma s4w28_closure (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hr : Fintype.card V = 12) (hno3 : S4W19NoStar3 G)
    (x : V) (hxS : x ∈ S) (hdx : (G.neighborFinset x ∩ (Finset.univ \ (S ∪ {z}))).card = 6)
    (w w' : V) (hwx : w ∈ G.neighborFinset x ∩ (Finset.univ \ (S ∪ {z}))) (hadj : G.Adj w w')
    (hw'F : w' ∈ s4w28_fibOf z S f w) :
    w' ∈ G.neighborFinset x ∩ (Finset.univ \ (S ∪ {z})) := by
  classical
  set A : Finset V := G.neighborFinset x ∩ (Finset.univ \ (S ∪ {z})) with hAdef
  have hAW : A ⊆ (Finset.univ \ (S ∪ {z})) := Finset.inter_subset_right
  have hAc : A.card = 6 := by rw [hAdef]; exact hdx
  obtain ⟨k, hkA, hkpair, hksing⟩ :=
    s4w28_exists_singleton z S hzS hS4 f hf hr A hAW (by omega)
  obtain ⟨hkz, hkS⟩ := hkpair
  have hkAu : k ∈ G.neighborFinset x ∩ (Finset.univ \ (S ∪ {z})) := by rw [← hAdef]; exact hkA
  have hkx : G.Adj x k := (G.mem_neighborFinset x k).mp (Finset.mem_inter.mp hkAu).1
  have hkw : w ≠ z ∧ w ∉ S := (s4w28_Wmem z S w).mp (Finset.mem_inter.mp hwx).2
  have hwxadj : G.Adj x w := (G.mem_neighborFinset x w).mp (Finset.mem_inter.mp hwx).1
  -- the leaf fibres differ
  have hfibne : f ⟨k, hkz, hkS⟩ ≠ f ⟨w, hkw.1, hkw.2⟩ := by
    intro heq
    have hle1 : ∀ u ∈ delZ_s4_cutFiber z S f (f ⟨k, hkz, hkS⟩),
        ∀ v ∈ delZ_s4_cutFiber z S f (f ⟨k, hkz, hkS⟩), u = v :=
      Finset.card_le_one.mp (le_of_eq hksing)
    have hkF : k ∈ delZ_s4_cutFiber z S f (f ⟨k, hkz, hkS⟩) := s4w28_mem_delZ ⟨hkz, hkS⟩ rfl
    have hwk : w = k := by
      have hwmem : w ∈ delZ_s4_cutFiber z S f (f ⟨k, hkz, hkS⟩) :=
        s4w28_mem_delZ ⟨hkw.1, hkw.2⟩ heq.symm
      exact (hle1 w hwmem k hkF)
    have hw'k : w' = k := by
      have h := hw'F
      rw [s4w28_fibOf_eq (f := f) ⟨hkw.1, hkw.2⟩] at h
      have hidx : f ⟨w, hkw.1, hkw.2⟩ = f ⟨k, hkz, hkS⟩ := heq.symm
      rw [hidx] at h
      exact hle1 w' h k hkF
    rw [hw'k, ← hwk] at hadj
    exact G.loopless.irrefl w hadj
  -- the exact formula at centre `x` with leaves `k`, `w`
  have hform := s4w19_noStar3_S_formula_le G z S hzS f hno hno3 x hxS k hkz hkS hkx
    w hkw.1 hkw.2 hwxadj hfibne
  have hdxu : (G.neighborFinset x ∩ (Finset.univ \ (S ∪ {z}))).card = 6 := hdx
  have hU : 4 ≤ ((G.neighborFinset x ∩ (S ∪ {z})) ∪ (G.neighborFinset k ∩ (S ∪ {z}))
      ∪ (G.neighborFinset w ∩ (S ∪ {z}))).card := by
    refine le_trans (s4w22_singleton_T_ge4 G z hrest S hzS f hno (f ⟨k, hkz, hkS⟩) hksing k
        (s4w28_mem_delZ ⟨hkz, hkS⟩ rfl)) (Finset.card_le_card ?_)
    intro y hy
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hy)))
  have hek : ((G.neighborFinset k ∩ delZ_s4_cutFiber z S f (f ⟨k, hkz, hkS⟩))
      \ (G.neighborFinset x ∩ (Finset.univ \ (S ∪ {z})))).card = 0 := by
    have hempty : G.neighborFinset k ∩ delZ_s4_cutFiber z S f (f ⟨k, hkz, hkS⟩) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro y hy
      obtain ⟨hyN, hyF⟩ := Finset.mem_inter.mp hy
      have hle1 : ∀ u ∈ delZ_s4_cutFiber z S f (f ⟨k, hkz, hkS⟩),
          ∀ v ∈ delZ_s4_cutFiber z S f (f ⟨k, hkz, hkS⟩), u = v :=
        Finset.card_le_one.mp (le_of_eq hksing)
      have hkF : k ∈ delZ_s4_cutFiber z S f (f ⟨k, hkz, hkS⟩) := s4w28_mem_delZ ⟨hkz, hkS⟩ rfl
      have hyk : y = k := hle1 y hyF k hkF
      rw [hyk] at hyN
      exact G.loopless.irrefl k ((G.mem_neighborFinset k k).mp hyN)
    rw [hempty]; simp
  have hew : ((G.neighborFinset w ∩ delZ_s4_cutFiber z S f (f ⟨w, hkw.1, hkw.2⟩))
      \ (G.neighborFinset x ∩ (Finset.univ \ (S ∪ {z})))).card = 0 := by omega
  have hw'E : w' ∈ G.neighborFinset w ∩ delZ_s4_cutFiber z S f (f ⟨w, hkw.1, hkw.2⟩) := by
    refine Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w w').mpr hadj, ?_⟩
    rw [← s4w28_fibOf_eq (f := f) hkw]; exact hw'F
  by_contra hnot
  have hmem : w' ∈ (G.neighborFinset w ∩ delZ_s4_cutFiber z S f (f ⟨w, hkw.1, hkw.2⟩))
      \ (G.neighborFinset x ∩ (Finset.univ \ (S ∪ {z}))) := Finset.mem_sdiff.mpr ⟨hw'E, hnot⟩
  have hpos : 0 < ((G.neighborFinset w ∩ delZ_s4_cutFiber z S f (f ⟨w, hkw.1, hkw.2⟩))
      \ (G.neighborFinset x ∩ (Finset.univ \ (S ∪ {z})))).card := Finset.card_pos.mpr ⟨w', hmem⟩
  omega

/-- **The `|N_W(x)| = 6` rigidity package.** -/
lemma s4w28_d6_rigid (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hr : Fintype.card V = 12) (hno3 : S4W19NoStar3 G)
    (x : V) (hxS : x ∈ S) (hdx : (G.neighborFinset x ∩ (Finset.univ \ (S ∪ {z}))).card = 6) :
    ∃ μ : V, μ ∈ (S ∪ {z}) ∧
      (∀ w : V, w ∈ G.neighborFinset x ∩ (Finset.univ \ (S ∪ {z})) → ¬ G.Adj μ w) ∧
      (G.neighborFinset μ ∩ (Finset.univ \ (S ∪ {z}))).card ≤ 1 ∧
      (∀ w : V, w ∈ G.neighborFinset x ∩ (Finset.univ \ (S ∪ {z})) → (s4w28_fibOf z S f w).card = 1 →
        (S ∪ {z}) \ G.neighborFinset w = {μ}) := by
  classical
  set A : Finset V := G.neighborFinset x ∩ (Finset.univ \ (S ∪ {z})) with hAdef
  have hAW : A ⊆ (Finset.univ \ (S ∪ {z})) := Finset.inter_subset_right
  have hAc : A.card = 6 := by rw [hAdef]; exact hdx
  obtain ⟨v, hvA, hvpair, hvsing⟩ :=
    s4w28_exists_singleton z S hzS hS4 f hf hr A hAW (by omega)
  obtain ⟨hvz, hvS⟩ := hvpair
  have hvAu : v ∈ G.neighborFinset x ∩ (Finset.univ \ (S ∪ {z})) := by rw [← hAdef]; exact hvA
  have hxv : G.Adj x v := (G.mem_neighborFinset x v).mp (Finset.mem_inter.mp hvAu).1
  obtain ⟨μ, hμT, hμA, hμsing⟩ :=
    s4w26_sing_rigid G z hrest S hzS hS4 f hno hno3 x hxS hdx v hvz hvS hxv hvsing
  refine ⟨μ, hμT, hμA, ?_, ?_⟩
  · have hsub : G.neighborFinset μ ∩ (Finset.univ \ (S ∪ {z})) ⊆ (Finset.univ \ (S ∪ {z})) \ A := by
      intro y hy
      obtain ⟨hyN, hyW⟩ := Finset.mem_inter.mp hy
      refine Finset.mem_sdiff.mpr ⟨hyW, fun hyA => ?_⟩
      exact hμA y hyA ((G.mem_neighborFinset μ y).mp hyN)
    have hinter : A ∩ (Finset.univ \ (S ∪ {z})) = A := by
      ext y
      simp only [Finset.mem_inter]
      exact ⟨fun h => h.1, fun h => ⟨h, hAW h⟩⟩
    have hc : ((Finset.univ \ (S ∪ {z})) \ A).card = 7 - A.card := by
      rw [Finset.card_sdiff, hinter, s4w28_Wcard z S hzS hS4 hr]
    calc (G.neighborFinset μ ∩ (Finset.univ \ (S ∪ {z}))).card ≤ ((Finset.univ \ (S ∪ {z})) \ A).card := Finset.card_le_card hsub
      _ = 7 - A.card := hc
      _ ≤ 1 := by omega
  · intro w hwA hwsing
    have hwW : w ≠ z ∧ w ∉ S := (s4w28_Wmem z S w).mp (Finset.mem_inter.mp hwA).2
    have hxw : G.Adj x w := (G.mem_neighborFinset x w).mp (Finset.mem_inter.mp hwA).1
    have hwsing' : (delZ_s4_cutFiber z S f (f ⟨w, hwW.1, hwW.2⟩)).card = 1 := by
      rw [← s4w28_fibOf_eq (f := f) hwW]; exact hwsing
    exact s4w28_miss_eq G z hrest S hzS hS4 f hno w μ hwsing
      (hμsing w hwW.1 hwW.2 hxw hwsing').2



/-- **No two centres with `|N_W| = 6`.** -/
lemma s4w28_two_d6 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v) (hdz : G.degree z < 4)
    (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hr : Fintype.card V = 12) (hno3 : S4W19NoStar3 G)
    (s t : V) (hs : s ∈ S) (ht : t ∈ S) (hst : s ≠ t)
    (hds : (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card = 6)
    (hdt : (G.neighborFinset t ∩ (Finset.univ \ (S ∪ {z}))).card = 6) : False := by
  classical
  have hTcard : (S ∪ {z}).card = 5 := s4w28_Tcard z S hzS hS4
  have hWcard : (Finset.univ \ (S ∪ {z})).card = 7 := s4w28_Wcard z S hzS hS4 hr
  have hWm : ∀ w : V, w ∈ (Finset.univ \ (S ∪ {z})) ↔ w ≠ z ∧ w ∉ S := fun w => s4w28_Wmem z S w
  set A : Finset V := G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z})) with hAdef
  set A' : Finset V := G.neighborFinset t ∩ (Finset.univ \ (S ∪ {z})) with hA'def
  have hAc : A.card = 6 := hds
  have hA'c : A'.card = 6 := hdt
  have hdsu : (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card = 6 := hds
  have hdtu : (G.neighborFinset t ∩ (Finset.univ \ (S ∪ {z}))).card = 6 := hdt
  have hAW : A ⊆ (Finset.univ \ (S ∪ {z})) := Finset.inter_subset_right
  have hA'W : A' ⊆ (Finset.univ \ (S ∪ {z})) := Finset.inter_subset_right
  -- rigidities at `s` and `t`
  obtain ⟨μs, hμsT, hμsA, hμsd, hμssing⟩ :=
    s4w28_d6_rigid G z hrest S hzS hS4 f hf hno hr hno3 s hs hds
  obtain ⟨μt, hμtT, hμtA, hμtd, hμtsing⟩ :=
    s4w28_d6_rigid G z hrest S hzS hS4 f hf hno hr hno3 t ht hdt
  -- a common singleton-fibre neighbour
  obtain ⟨v, hvAB, hvpair, hvsing⟩ :=
    s4w28_sing_in z S hzS hS4 f hf hr A A'
      (by rw [hAdef]; exact hAW) (by rw [hA'def]; exact hA'W) (by omega) (by omega)
  obtain ⟨hvz, hvS⟩ := hvpair
  have hvA : v ∈ A := (Finset.mem_inter.mp hvAB).1
  have hvA' : v ∈ A' := (Finset.mem_inter.mp hvAB).2
  have hvAu : v ∈ G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z})) := by rw [← hAdef]; exact hvA
  have hvA'u : v ∈ G.neighborFinset t ∩ (Finset.univ \ (S ∪ {z})) := by rw [← hA'def]; exact hvA'
  have hvsing' : (delZ_s4_cutFiber z S f (f ⟨v, hvz, hvS⟩)).card = 1 := hvsing
  have hvsingF : (s4w28_fibOf z S f v).card = 1 := by
    rw [s4w28_fibOf_eq (f := f) ⟨hvz, hvS⟩]; exact hvsing
  -- the miss of `v` is unique, hence `μs = μt`
  have hmissle : ((S ∪ {z}) \ G.neighborFinset v).card ≤ 1 :=
    s4w23_singleton_miss_le1 G z hrest S hzS hS4 f hno (f ⟨v, hvz, hvS⟩) hvsing' v
      (s4w28_mem_delZ ⟨hvz, hvS⟩ rfl)
  have hμs_in : μs ∈ (S ∪ {z}) \ G.neighborFinset v := by
    rw [hμssing v hvAu hvsingF]
    exact Finset.mem_singleton_self μs
  have hμt_in : μt ∈ (S ∪ {z}) \ G.neighborFinset v := by
    rw [hμtsing v hvA'u hvsingF]
    exact Finset.mem_singleton_self μt
  have hμeq : μs = μt := by
    have hpos : 0 < ((S ∪ {z}) \ G.neighborFinset v).card := Finset.card_pos.mpr ⟨μs, hμs_in⟩
    have hc1 : ((S ∪ {z}) \ G.neighborFinset v).card = 1 := by omega
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc1
    have h1 : μs = a := by
      have hh := hμs_in
      rw [ha] at hh
      exact Finset.mem_singleton.mp hh
    have h2 : μt = a := by
      have hh := hμt_in
      rw [ha] at hh
      exact Finset.mem_singleton.mp hh
    exact h1.trans h2.symm
  rw [← hμeq] at hμtT hμtA hμtd hμtsing
  -- singletons of `A` / `A'` miss `μs`
  have hsingA : ∀ w : V, w ∈ G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z})) → (s4w28_fibOf z S f w).card = 1 →
      (S ∪ {z}) \ G.neighborFinset w = {μs} :=
    fun w hw hws => hμssing w hw hws
  have hsingA' : ∀ w : V, w ∈ G.neighborFinset t ∩ (Finset.univ \ (S ∪ {z})) → (s4w28_fibOf z S f w).card = 1 →
      (S ∪ {z}) \ G.neighborFinset w = {μs} :=
    fun w hw hws => hμtsing w hw hws
  have hadjmiss : ∀ w : V, (S ∪ {z}) \ G.neighborFinset w = {μs} →
      (∀ x : V, x ∈ (S ∪ {z}) → x ≠ μs → G.Adj w x) ∧ ¬ G.Adj w μs := by
    intro w hw
    constructor
    · intro x hxT hxne
      by_contra hna
      have hxN : x ∉ G.neighborFinset w := fun h => hna ((G.mem_neighborFinset w x).mp h)
      have hmem : x ∈ (S ∪ {z}) \ G.neighborFinset w := Finset.mem_sdiff.mpr ⟨hxT, hxN⟩
      rw [hw, Finset.mem_singleton] at hmem
      exact hxne hmem
    · have hmem : μs ∈ (S ∪ {z}) \ G.neighborFinset w := by
        rw [hw]; exact Finset.mem_singleton_self μs
      intro hadj
      exact (Finset.mem_sdiff.mp hmem).2 ((G.mem_neighborFinset w μs).mpr hadj)
  have hBcard : 6 ≤ (A ∪ A').card :=
    le_trans (le_of_eq hAc.symm) (Finset.card_le_card Finset.subset_union_left)
  by_cases hμz : μs = z
  · -- ================= Case Z: `μ = z` =================
    rw [hμz] at hsingA hsingA' hadjmiss hμsT hμsA hμtA hμsd
    -- (Z1) every singleton of `A ∪ A'` is adjacent to all of `S`
    have hZ1 : ∀ k : V, k ∈ A ∪ A' → (s4w28_fibOf z S f k).card = 1 →
        ∀ x : V, x ∈ S → G.Adj k x := by
      intro k hk hkfib x hxS
      have hxT : x ∈ (S ∪ {z}) := Finset.mem_union_left _ hxS
      have hxz : x ≠ z := by
        intro h; rw [h] at hxS; exact hzS hxS
      rcases Finset.mem_union.mp hk with hkA | hkA'
      · exact (hadjmiss k (hsingA k (by rw [← hAdef]; exact hkA) hkfib)).1 x hxT hxz
      · exact (hadjmiss k (hsingA' k (by rw [← hA'def]; exact hkA') hkfib)).1 x hxT hxz
    -- the pattern
    rcases s4w23_n12_k4_pattern z S hzS hS4 f hf hr with ⟨i0, h3i, h1i⟩ | ⟨i0, i1, hne, h2i, h2j, h1i⟩
    · -- ---------- pattern (3,1,1,1,1) ----------
      set tri : Finset V := delZ_s4_cutFiber z S f i0 with htridef
      have htri3 : (delZ_s4_cutFiber z S f i0).card = 3 := h3i
      have htri_sub : tri ⊆ (Finset.univ \ (S ∪ {z})) := by
        intro x hx
        rw [htridef] at hx
        simp only [delZ_s4_cutFiber, Finset.mem_filter] at hx
        exact (hWm x).mpr hx.2.choose
      have htri3' : tri.card = 3 := h3i
      set K : Finset V := (Finset.univ \ (S ∪ {z})) \ tri with hKdef
      have hKc : K.card = 4 := by
        have hinter : tri ∩ (Finset.univ \ (S ∪ {z})) = tri := by
          ext y; simp only [Finset.mem_inter]
          exact ⟨fun h => h.1, fun h => ⟨h, htri_sub h⟩⟩
        rw [hKdef, Finset.card_sdiff, hinter, htri3', hWcard]
      have hKfib : ∀ k : V, k ∈ K → (s4w28_fibOf z S f k).card = 1 := by
        intro k hk
        have hkW : k ∈ (Finset.univ \ (S ∪ {z})) := (Finset.mem_sdiff.mp hk).1
        have hknot : k ∉ tri := (Finset.mem_sdiff.mp hk).2
        obtain ⟨hkz', hkS'⟩ := (hWm k).mp hkW
        have hj : f ⟨k, hkz', hkS'⟩ ≠ i0 := by
          intro heq
          apply hknot
          rw [htridef]
          simp only [delZ_s4_cutFiber, Finset.mem_filter]
          exact ⟨Finset.mem_univ k, ⟨hkz', hkS'⟩, heq⟩
        rw [s4w28_fibOf_eq (f := f) ⟨hkz', hkS'⟩]
        exact h1i _ hj
      -- splitting a subset of `W` into `tri` and `K`
      have hsplit : ∀ X : Finset V, X ⊆ (Finset.univ \ (S ∪ {z})) → X.card = (X ∩ tri).card + (X ∩ K).card := by
        intro X hX
        have hXu : X ⊆ tri ∪ K := by
          intro y hy
          by_cases hyt : y ∈ tri
          · exact Finset.mem_union_left _ hyt
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hX hy, hyt⟩)
        have hXeq : (X ∩ tri) ∪ (X ∩ K) = X := by
          rw [← Finset.inter_union_distrib_left]
          exact Finset.inter_eq_left.mpr hXu
        have hd : Disjoint (X ∩ tri) (X ∩ K) := by
          rw [Finset.disjoint_left]
          intro y hy1 hy2
          exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hy2).2).2 (Finset.mem_inter.mp hy1).2
        conv_lhs => rw [← hXeq]
        rw [Finset.card_union_of_disjoint hd]
      -- `s` and `t`
      have htri_split : (A ∪ A').card = ((A ∪ A') ∩ tri).card + ((A ∪ A') ∩ K).card :=
        hsplit (A ∪ A') (Finset.union_subset hAW hA'W)
      have htriP : ((A ∪ A') ∩ tri).card ≤ 3 :=
        le_trans (Finset.card_le_card Finset.inter_subset_right) (le_of_eq htri3')
      have hBK : 3 ≤ ((A ∪ A') ∩ K).card := by omega
      have hBKle : ((A ∪ A') ∩ K).card ≤ 4 := by
        have h := Finset.card_le_card (Finset.inter_subset_right :
          (A ∪ A') ∩ K ⊆ K)
        omega
      -- every singleton in `B = A ∪ A'` is adjacent to all of `S`
      have hBs : ∀ k : V, k ∈ (A ∪ A') ∩ K → ∀ x : V, x ∈ S → G.Adj k x := by
        intro k hk x hxS
        exact hZ1 k (Finset.mem_inter.mp hk).1 (hKfib k (Finset.mem_inter.mp hk).2) x hxS
      rcases (show ((A ∪ A') ∩ K).card = 3 ∨ ((A ∪ A') ∩ K).card = 4 by omega) with h3 | h4
      · -- r = 3
        have hunion6 : (A ∪ A').card = 6 := by
          have : ((A ∪ A') ∩ tri).card ≤ 3 := htriP
          omega
        have hAeq : A' = A := by
          have h1 : A = A ∪ A' :=
            Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
          have h2 : A' = A ∪ A' :=
            Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
          rw [h2, ← h1]
        have hAK3 : (A ∩ K).card = 3 := by
          have hs1 : A ∩ K ⊆ (A ∪ A') ∩ K := by
            intro y hy
            exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hy).1,
              (Finset.mem_inter.mp hy).2⟩
          have hle : (A ∩ K).card ≤ 3 := by
            calc (A ∩ K).card ≤ ((A ∪ A') ∩ K).card := Finset.card_le_card hs1
              _ = 3 := h3
          have hge : 3 ≤ (A ∩ K).card := by
            have hsp := hsplit A hAW
            have hAtri : (A ∩ tri).card ≤ 3 :=
              le_trans (Finset.card_le_card Finset.inter_subset_right) (le_of_eq htri3')
            omega
          omega
        have hdiff : (K \ A).card = 1 := by
          have h := Finset.card_sdiff_add_card_inter K A
          have hic : (K ∩ A).card = 3 := by rw [Finset.inter_comm]; exact hAK3
          omega
        obtain ⟨m, hm⟩ := Finset.card_eq_one.mp hdiff
        have hmmem : m ∈ K \ A := by rw [hm]; exact Finset.mem_singleton_self m
        obtain ⟨hmK, hmA⟩ := Finset.mem_sdiff.mp hmmem
        have hmW : m ∈ (Finset.univ \ (S ∪ {z})) := (Finset.mem_sdiff.mp hmK).1
        obtain ⟨hmz, hmS⟩ := (hWm m).mp hmW
        have hms : ¬ G.Adj s m := by
          intro hadj
          have hmemA : m ∈ A := by
            rw [hAdef]
            exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s m).mpr hadj, hmW⟩
          exact hmA hmemA
        have hmt : ¬ G.Adj t m := by
          intro hadj
          have hmem' : m ∈ A' := by
            rw [hA'def]
            exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset t m).mpr hadj, hmW⟩
          rw [hAeq] at hmem'
          exact hmA hmem'
        have hmfib : (s4w28_fibOf z S f m).card = 1 := hKfib m hmK
        have hmsing' : (delZ_s4_cutFiber z S f (f ⟨m, hmz, hmS⟩)).card = 1 := by
          rw [← s4w28_fibOf_eq (f := f) ⟨hmz, hmS⟩]; exact hmfib
        have hτ4 : 4 ≤ (G.neighborFinset m ∩ (S ∪ {z})).card :=
          s4w22_singleton_T_ge4 G z hrest S hzS f hno (f ⟨m, hmz, hmS⟩) hmsing' m
            (s4w28_mem_delZ ⟨hmz, hmS⟩ rfl)
        have hsubT : G.neighborFinset m ∩ (S ∪ {z}) ⊆ (S ∪ {z}) \ ({s, t} : Finset V) := by
          intro y hy
          obtain ⟨hyN, hyT⟩ := Finset.mem_inter.mp hy
          refine Finset.mem_sdiff.mpr ⟨hyT, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          constructor
          · intro hye
            rw [hye] at hyN
            exact hms (((G.mem_neighborFinset m s).mp hyN).symm)
          · intro hye
            rw [hye] at hyN
            exact hmt (((G.mem_neighborFinset m t).mp hyN).symm)
        have hcardT : ((S ∪ {z}) \ ({s, t} : Finset V)).card = 3 := by
          have hstT : ({s, t} : Finset V) ⊆ (S ∪ {z}) := by
            intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl
            · exact Finset.mem_union_left _ hs
            · exact Finset.mem_union_left _ ht
          have hinter : ({s, t} : Finset V) ∩ (S ∪ {z}) = ({s, t} : Finset V) := by
            ext y; simp only [Finset.mem_inter]
            exact ⟨fun h => h.1, fun h => ⟨h, hstT h⟩⟩
          have h2 : ({s, t} : Finset V).card = 2 := by
            rw [Finset.card_insert_of_notMem, Finset.card_singleton]
            simp only [Finset.mem_singleton]; exact hst
          rw [Finset.card_sdiff, hinter, hTcard, h2]
        have := Finset.card_le_card hsubT
        omega
      · -- r = 4: all four singletons lie in `A ∪ A'`
        have hallK : K ⊆ A ∪ A' := by
          have h1 : (A ∪ A') ∩ K = K :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
          intro y hy
          have : y ∈ (A ∪ A') ∩ K := by rw [h1]; exact hy
          exact (Finset.mem_inter.mp this).1
        have hKA : K ⊆ A := by
          intro k hk
          have hk' : k ∈ (A ∪ A') ∩ K := Finset.mem_inter.mpr ⟨hallK hk, hk⟩
          exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s k).mpr (hBs k hk' s hs).symm,
            (Finset.mem_sdiff.mp hk).1⟩
        have hK'A : K ⊆ A' := by
          intro k hk
          have hk' : k ∈ (A ∪ A') ∩ K := Finset.mem_inter.mpr ⟨hallK hk, hk⟩
          exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset t k).mpr (hBs k hk' t ht).symm,
            (Finset.mem_sdiff.mp hk).1⟩
        have hA2 : (A ∩ tri).card = 2 := by
          have h1 : (A ∩ K).card = 4 := by
            have h : A ∩ K = K := by
              ext y
              simp only [Finset.mem_inter]
              exact ⟨fun hh => hh.2, fun hh => ⟨hKA hh, hh⟩⟩
            rw [h, hKc]
          have hsp := hsplit A hAW
          omega
        have hA2t : (tri ∩ A).card = 2 := by rw [Finset.inter_comm]; exact hA2
        have hA'2 : (A' ∩ tri).card = 2 := by
          have h1 : (A' ∩ K).card = 4 := by
            have h : A' ∩ K = K := by
              ext y
              simp only [Finset.mem_inter]
              exact ⟨fun hh => hh.2, fun hh => ⟨hK'A hh, hh⟩⟩
            rw [h, hKc]
          have hsp := hsplit A' hA'W
          omega
        have hclosA : ∀ b ∈ tri ∩ A, ∀ y : V, G.Adj b y → y ∈ tri → y ∈ A := by
          intro b hb y hby hytri
          have hbW : b ∈ (Finset.univ \ (S ∪ {z})) := htri_sub (Finset.mem_inter.mp hb).1
          have hbAu : b ∈ G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z})) := by
            rw [← hAdef]; exact (Finset.mem_inter.mp hb).2
          have hyfib : y ∈ s4w28_fibOf z S f b := by
            obtain ⟨hbz, hbS⟩ := (hWm b).mp hbW
            have hbfib : s4w28_fibOf z S f b = tri := by
              rw [s4w28_fibOf_eq (f := f) ⟨hbz, hbS⟩]
              have hfi : f ⟨b, hbz, hbS⟩ = i0 := by
                have hbtri : b ∈ tri := (Finset.mem_inter.mp hb).1
                have hbm : b ∈ delZ_s4_cutFiber z S f i0 := by rwa [htridef] at hbtri
                exact (s4w28_fibmem (f := f) hbm).choose_spec
              rw [hfi]
            rw [hbfib]
            exact hytri
          have hcl := s4w28_closure G z hrest S hzS hS4 f hf hno hr hno3 s hs hdsu b y hbAu hby hyfib
          have hcl' : y ∈ A := by rw [hAdef]; exact hcl
          exact hcl'
        have hσK : ∀ k ∈ K, (G.neighborFinset k ∩ s4w28_fibOf z S f k).card = 0 := by
          intro k hk
          have hkfib : (s4w28_fibOf z S f k).card = 1 := hKfib k hk
          have hkW : k ∈ (Finset.univ \ (S ∪ {z})) := (Finset.mem_sdiff.mp hk).1
          obtain ⟨hkz', hkS'⟩ := (hWm k).mp hkW
          have hself : k ∈ s4w28_fibOf z S f k := s4w28_self_mem_fibOf ⟨hkz', hkS'⟩
          have hle1 : ∀ u ∈ s4w28_fibOf z S f k, ∀ v ∈ s4w28_fibOf z S f k, u = v :=
            Finset.card_le_one.mp (le_of_eq hkfib)
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro y hy
          obtain ⟨hyN, hyF⟩ := Finset.mem_inter.mp hy
          have hyk : y = k := hle1 y hyF k hself
          rw [hyk] at hyN
          exact G.loopless.irrefl k ((G.mem_neighborFinset k k).mp hyN)
        have hσtri_le : ∑ b ∈ tri, (G.neighborFinset b ∩ tri).card ≤ 2 := by
          have h1 : ∑ b ∈ tri ∩ A, (G.neighborFinset b ∩ tri).card ≤ 2 := by
            have hle : ∀ b ∈ tri ∩ A, (G.neighborFinset b ∩ tri).card ≤ 1 := by
              intro b hb
              have hsub : G.neighborFinset b ∩ tri ⊆ (tri ∩ A).erase b := by
                intro y hy
                obtain ⟨hyN, hytri⟩ := Finset.mem_inter.mp hy
                have hyb : y ≠ b := by
                  intro h
                  rw [h] at hyN
                  exact G.loopless.irrefl b ((G.mem_neighborFinset b b).mp hyN)
                refine Finset.mem_erase.mpr ⟨hyb, Finset.mem_inter.mpr ⟨hytri, ?_⟩⟩
                exact hclosA b hb y ((G.mem_neighborFinset b y).mp hyN) hytri
              have h := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem hb, hA2t] at h
              omega
            calc ∑ b ∈ tri ∩ A, (G.neighborFinset b ∩ tri).card
                ≤ ∑ _b ∈ tri ∩ A, (1 : ℕ) := Finset.sum_le_sum hle
              _ = 2 := by rw [Finset.sum_const, smul_eq_mul, hA2t]
          have h2 : ∑ b ∈ tri \ A, (G.neighborFinset b ∩ tri).card = 0 := by
            refine Finset.sum_eq_zero fun b hb => ?_
            have hbtri : b ∈ tri := (Finset.mem_sdiff.mp hb).1
            have hbA : b ∉ A := (Finset.mem_sdiff.mp hb).2
            have hcard1 : (tri \ A).card = 1 := by
              have hh := Finset.card_sdiff_add_card_inter tri A
              omega
            obtain ⟨m0, hm0⟩ := Finset.card_eq_one.mp hcard1
            have hbm : b = m0 := by
              have hmem : b ∈ tri \ A := Finset.mem_sdiff.mpr ⟨hbtri, hbA⟩
              rw [hm0, Finset.mem_singleton] at hmem
              exact hmem
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro y hy
            obtain ⟨hyN, hytri⟩ := Finset.mem_inter.mp hy
            have hyAn : y ∉ A := by
              intro hyA
              exact hbA (hclosA y (Finset.mem_inter.mpr ⟨hytri, hyA⟩) b
                (((G.mem_neighborFinset b y).mp hyN).symm) hbtri)
            have hym : y ∈ tri \ A := Finset.mem_sdiff.mpr ⟨hytri, hyAn⟩
            rw [hm0, Finset.mem_singleton] at hym
            have hyb : y = b := hym.trans hbm.symm
            rw [hyb] at hyN
            exact G.loopless.irrefl b ((G.mem_neighborFinset b b).mp hyN)
          have hsum_split := Finset.sum_sdiff (s₁ := tri ∩ A) (s₂ := tri) Finset.inter_subset_left
            (f := fun b => (G.neighborFinset b ∩ tri).card)
          have hd : tri \ (tri ∩ A) = tri \ A := by
            ext y
            simp only [Finset.mem_sdiff, Finset.mem_inter]
            tauto
          rw [hd] at hsum_split
          omega
        have hσW : ∑ w ∈ (Finset.univ \ (S ∪ {z})), s4w28_sig G z S f w ≤ 2 := by
          have hun : (Finset.univ \ (S ∪ {z})) = K ∪ tri := by
            rw [hKdef]
            exact (Finset.sdiff_union_of_subset htri_sub).symm
          have hdisj : Disjoint K tri := by
            rw [Finset.disjoint_left]
            intro y hy1 hy2
            exact (Finset.mem_sdiff.mp hy1).2 hy2
          have hpart : ∑ w ∈ (Finset.univ \ (S ∪ {z})), s4w28_sig G z S f w
              = ∑ k ∈ K, s4w28_sig G z S f k + ∑ b ∈ tri, s4w28_sig G z S f b := by
            conv_lhs => rw [hun]
            rw [Finset.sum_union hdisj]
          have hK0 : ∑ k ∈ K, s4w28_sig G z S f k = 0 := by
            refine Finset.sum_eq_zero fun k hk => ?_
            rw [s4w28_sig]; exact hσK k hk
          have htri_le : ∑ b ∈ tri, s4w28_sig G z S f b ≤ 2 := by
            have hstep : ∀ b ∈ tri, s4w28_sig G z S f b = (G.neighborFinset b ∩ tri).card := by
              intro b hb
              rw [s4w28_sig]
              congr 1
              obtain ⟨hbz, hbS⟩ := (hWm b).mp (htri_sub hb)
              rw [s4w28_fibOf_eq (f := f) ⟨hbz, hbS⟩]
              have hfi : f ⟨b, hbz, hbS⟩ = i0 := by
                have hbm : b ∈ delZ_s4_cutFiber z S f i0 := by rwa [htridef] at hb
                exact (s4w28_fibmem (f := f) hbm).choose_spec
              rw [hfi]
            rw [Finset.sum_congr rfl hstep]
            exact hσtri_le
          omega
        have hTins : (S ∪ {z} : Finset V) = insert z S := by
          rw [Finset.union_comm, Finset.singleton_union]
        have hWeq : ∑ w ∈ (Finset.univ \ (S ∪ {z})), G.degree w
            = (∑ w ∈ (Finset.univ \ (S ∪ {z})), s4w28_sig G z S f w)
              + (G.neighborFinset z ∩ (Finset.univ \ (S ∪ {z}))).card
              + ∑ x ∈ S, (G.neighborFinset x ∩ (Finset.univ \ (S ∪ {z}))).card := by
          rw [s4w28_deg_eq G z S f hno, hTins, Finset.sum_insert hzS]
          ring
        have hcard2 : ({s, t} : Finset V).card = 2 := by
          rw [Finset.card_insert_of_notMem, Finset.card_singleton]
          simp only [Finset.mem_singleton]
          exact hst
        have hst_sub : ({s, t} : Finset V) ⊆ S := by
          intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact hs
          · exact ht
        have hother2 : (S \ ({s, t} : Finset V)).card = 2 := by
          have h := Finset.card_sdiff_add_card_inter S ({s, t} : Finset V)
          have h2 : (S ∩ ({s, t} : Finset V)) = ({s, t} : Finset V) := by
            ext y
            simp only [Finset.mem_inter]
            exact ⟨fun h => h.2, fun h => ⟨hst_sub h, h⟩⟩
          rw [h2, hS4, hcard2] at h
          omega
        have hsm : ∑ x ∈ S, (G.neighborFinset x ∩ (Finset.univ \ (S ∪ {z}))).card
            = ∑ x ∈ ({s, t} : Finset V), (G.neighborFinset x ∩ (Finset.univ \ (S ∪ {z}))).card
              + ∑ x ∈ S \ ({s, t} : Finset V), (G.neighborFinset x ∩ (Finset.univ \ (S ∪ {z}))).card := by
          have h := Finset.sum_sdiff (s₁ := ({s, t} : Finset V)) (s₂ := S) hst_sub
            (f := fun x => (G.neighborFinset x ∩ (Finset.univ \ (S ∪ {z}))).card)
          rw [add_comm]
          exact h.symm
        have hst_sum : ∑ x ∈ ({s, t} : Finset V), (G.neighborFinset x ∩ (Finset.univ \ (S ∪ {z}))).card
            = (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card
              + (G.neighborFinset t ∩ (Finset.univ \ (S ∪ {z}))).card := by
          have h1 : t ∉ ({s} : Finset V) := by
            simp only [Finset.mem_singleton]
            exact fun h => hst h.symm
          have hnotmem : s ∉ ({t} : Finset V) := by
            simp only [Finset.mem_singleton]
            exact hst
          rw [Finset.sum_insert hnotmem, Finset.sum_singleton]
        have hother_le : ∑ x ∈ S \ ({s, t} : Finset V), (G.neighborFinset x ∩ (Finset.univ \ (S ∪ {z}))).card ≤ 2 * 6 := by
          have hle : ∀ x ∈ S \ ({s, t} : Finset V), (G.neighborFinset x ∩ (Finset.univ \ (S ∪ {z}))).card ≤ 6 := fun x hx =>
            s4w24_d_le6 G z hrest S hzS hS4 f hf hno hr hno3 x (Finset.mem_sdiff.mp hx).1
          calc ∑ x ∈ S \ ({s, t} : Finset V), (G.neighborFinset x ∩ (Finset.univ \ (S ∪ {z}))).card
              ≤ ∑ _x ∈ S \ ({s, t} : Finset V), (6 : ℕ) := Finset.sum_le_sum hle
            _ = 6 * (S \ ({s, t} : Finset V)).card := by
                rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ = 12 := by rw [hother2]
        have hSle : ∑ x ∈ S, (G.neighborFinset x ∩ (Finset.univ \ (S ∪ {z}))).card ≤ 24 := by
          rw [hsm, hst_sum, hdsu, hdtu]
          omega
        have hWge : 28 ≤ ∑ w ∈ (Finset.univ \ (S ∪ {z})), G.degree w := s4w28_Wdeg_ge G z hrest S hzS hS4 hr
        have hdz1 : (G.neighborFinset z ∩ (Finset.univ \ (S ∪ {z}))).card ≤ 1 := hμz ▸ hμsd
        omega
      -- (end r cases)
    · -- ---------- pattern (2,2,1,1,1) ----------
      set P1 : Finset V := delZ_s4_cutFiber z S f i0 with hP1def
      set P2 : Finset V := delZ_s4_cutFiber z S f i1 with hP2def
      have hP1c : (delZ_s4_cutFiber z S f i0).card = 2 := h2i
      have hP2c : (delZ_s4_cutFiber z S f i1).card = 2 := h2j
      have hP1W : P1 ⊆ (Finset.univ \ (S ∪ {z})) := by
        intro x hx
        rw [hP1def] at hx
        simp only [delZ_s4_cutFiber, Finset.mem_filter] at hx
        exact (hWm x).mpr hx.2.choose
      have hP2W : P2 ⊆ (Finset.univ \ (S ∪ {z})) := by
        intro x hx
        rw [hP2def] at hx
        simp only [delZ_s4_cutFiber, Finset.mem_filter] at hx
        exact (hWm x).mpr hx.2.choose
      have hdisj12 : Disjoint P1 P2 := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        rw [hP1def] at hy1
        rw [hP2def] at hy2
        exact (Finset.disjoint_left.mp
          (delZ_s4_cutFiber_disjoint z S f (Finset.mem_univ i0) (Finset.mem_univ i1) hne) hy1) hy2
      set Q : Finset V := P1 ∪ P2 with hQdef
      have hQc : Q.card = 4 := by
        rw [hQdef, Finset.card_union_of_disjoint hdisj12, hP1c, hP2c]
      have hQW : Q ⊆ (Finset.univ \ (S ∪ {z})) := Finset.union_subset hP1W hP2W
      set K3 : Finset V := (Finset.univ \ (S ∪ {z})) \ Q with hK3def
      have hK3c : K3.card = 3 := by
        have hinter : Q ∩ (Finset.univ \ (S ∪ {z})) = Q := by
          ext y; simp only [Finset.mem_inter]
          exact ⟨fun h => h.1, fun h => ⟨h, hQW h⟩⟩
        rw [hK3def, Finset.card_sdiff, hinter, hQc, hWcard]
      have hK3fib : ∀ k : V, k ∈ K3 → (s4w28_fibOf z S f k).card = 1 := by
        intro k hk
        have hkW : k ∈ (Finset.univ \ (S ∪ {z})) := (Finset.mem_sdiff.mp hk).1
        have hknot : k ∉ Q := (Finset.mem_sdiff.mp hk).2
        obtain ⟨hkz', hkS'⟩ := (hWm k).mp hkW
        have hj0 : f ⟨k, hkz', hkS'⟩ ≠ i0 := by
          intro heq
          apply hknot
          rw [hQdef]
          exact Finset.mem_union_left _ (by
            rw [hP1def]
            simp only [delZ_s4_cutFiber, Finset.mem_filter]
            exact ⟨Finset.mem_univ k, ⟨hkz', hkS'⟩, heq⟩)
        have hj1 : f ⟨k, hkz', hkS'⟩ ≠ i1 := by
          intro heq
          apply hknot
          rw [hQdef]
          exact Finset.mem_union_right _ (by
            rw [hP2def]
            simp only [delZ_s4_cutFiber, Finset.mem_filter]
            exact ⟨Finset.mem_univ k, ⟨hkz', hkS'⟩, heq⟩)
        rw [s4w28_fibOf_eq (f := f) ⟨hkz', hkS'⟩]
        exact h1i _ hj0 hj1
      have hsplit4 : ∀ X : Finset V, X ⊆ (Finset.univ \ (S ∪ {z})) → X.card = (X ∩ Q).card + (X ∩ K3).card := by
        intro X hX
        have hXu : X ⊆ Q ∪ K3 := by
          intro y hy
          by_cases hyq : y ∈ Q
          · exact Finset.mem_union_left _ hyq
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hX hy, hyq⟩)
        have hXeq : (X ∩ Q) ∪ (X ∩ K3) = X := by
          rw [← Finset.inter_union_distrib_left]
          exact Finset.inter_eq_left.mpr hXu
        have hd : Disjoint (X ∩ Q) (X ∩ K3) := by
          rw [Finset.disjoint_left]
          intro y hy1 hy2
          exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hy2).2).2 (Finset.mem_inter.mp hy1).2
        conv_lhs => rw [← hXeq]
        rw [Finset.card_union_of_disjoint hd]
      -- r := |(A ∪ A') ∩ K3| in {2,3}
      have hBK : 2 ≤ ((A ∪ A') ∩ K3).card := by
        have hsp := hsplit4 (A ∪ A') (Finset.union_subset hAW hA'W)
        have hQle : ((A ∪ A') ∩ Q).card ≤ 4 :=
          le_trans (Finset.card_le_card Finset.inter_subset_right) (le_of_eq hQc)
        omega
      have hBKle : ((A ∪ A') ∩ K3).card ≤ 3 := by
        have h := Finset.card_le_card (Finset.inter_subset_right : (A ∪ A') ∩ K3 ⊆ K3)
        omega
      have hB3 : ∀ k : V, k ∈ (A ∪ A') ∩ K3 → ∀ x : V, x ∈ S → G.Adj k x := by
        intro k hk x hxS
        exact hZ1 k (Finset.mem_inter.mp hk).1 (hK3fib k (Finset.mem_inter.mp hk).2) x hxS
      rcases (show ((A ∪ A') ∩ K3).card = 2 ∨ ((A ∪ A') ∩ K3).card = 3 by omega) with h2r | h3r
      · -- r = 2
        have hunion6 : (A ∪ A').card = 6 := by
          have hsp := hsplit4 (A ∪ A') (Finset.union_subset hAW hA'W)
          have hQle : ((A ∪ A') ∩ Q).card ≤ 4 :=
            le_trans (Finset.card_le_card Finset.inter_subset_right) (le_of_eq hQc)
          omega
        have hAeq : A' = A := by
          have h1 : A = A ∪ A' :=
            Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
          have h2 : A' = A ∪ A' :=
            Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
          rw [h2, ← h1]
        have hAK2 : (A ∩ K3).card = 2 := by
          have hspA := hsplit4 A hAW
          have hle : (A ∩ K3).card ≤ 2 := by
            have hs1 : A ∩ K3 ⊆ (A ∪ A') ∩ K3 := by
              intro y hy
              exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _
                (Finset.mem_inter.mp hy).1, (Finset.mem_inter.mp hy).2⟩
            calc (A ∩ K3).card ≤ ((A ∪ A') ∩ K3).card := Finset.card_le_card hs1
              _ = 2 := h2r
          have hQle : (A ∩ Q).card ≤ 4 :=
            le_trans (Finset.card_le_card Finset.inter_subset_right) (le_of_eq hQc)
          omega
        have hdiff : (K3 \ A).card = 1 := by
          have h := Finset.card_sdiff_add_card_inter K3 A
          have hic : (K3 ∩ A).card = 2 := by rw [Finset.inter_comm]; exact hAK2
          omega
        obtain ⟨m, hm⟩ := Finset.card_eq_one.mp hdiff
        have hmmem : m ∈ K3 \ A := by rw [hm]; exact Finset.mem_singleton_self m
        obtain ⟨hmK, hmA⟩ := Finset.mem_sdiff.mp hmmem
        have hmW : m ∈ (Finset.univ \ (S ∪ {z})) := (Finset.mem_sdiff.mp hmK).1
        obtain ⟨hmz, hmS⟩ := (hWm m).mp hmW
        have hms : ¬ G.Adj s m := by
          intro hadj
          have hmemA : m ∈ A := by
            rw [hAdef]
            exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s m).mpr hadj, hmW⟩
          exact hmA hmemA
        have hmt : ¬ G.Adj t m := by
          intro hadj
          have hmem' : m ∈ A' := by
            rw [hA'def]
            exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset t m).mpr hadj, hmW⟩
          rw [hAeq] at hmem'
          exact hmA hmem'
        have hmfib : (s4w28_fibOf z S f m).card = 1 := hK3fib m hmK
        have hmsing' : (delZ_s4_cutFiber z S f (f ⟨m, hmz, hmS⟩)).card = 1 := by
          rw [← s4w28_fibOf_eq (f := f) ⟨hmz, hmS⟩]; exact hmfib
        have hτ4 : 4 ≤ (G.neighborFinset m ∩ (S ∪ {z})).card :=
          s4w22_singleton_T_ge4 G z hrest S hzS f hno (f ⟨m, hmz, hmS⟩) hmsing' m
            (s4w28_mem_delZ ⟨hmz, hmS⟩ rfl)
        have hsubT : G.neighborFinset m ∩ (S ∪ {z}) ⊆ (S ∪ {z}) \ ({s, t} : Finset V) := by
          intro y hy
          obtain ⟨hyN, hyT⟩ := Finset.mem_inter.mp hy
          refine Finset.mem_sdiff.mpr ⟨hyT, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          constructor
          · intro hye
            rw [hye] at hyN
            exact hms (((G.mem_neighborFinset m s).mp hyN).symm)
          · intro hye
            rw [hye] at hyN
            exact hmt (((G.mem_neighborFinset m t).mp hyN).symm)
        have hcardT : ((S ∪ {z}) \ ({s, t} : Finset V)).card = 3 := by
          have hstT : ({s, t} : Finset V) ⊆ (S ∪ {z}) := by
            intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl
            · exact Finset.mem_union_left _ hs
            · exact Finset.mem_union_left _ ht
          have h := Finset.card_sdiff_add_card_inter (S ∪ {z}) ({s, t} : Finset V)
          have h2 : ((S ∪ {z}) ∩ ({s, t} : Finset V)) = ({s, t} : Finset V) := by
            ext y; simp only [Finset.mem_inter]
            exact ⟨fun hh => hh.2, fun hh => ⟨hstT hh, hh⟩⟩
          have h3 : ({s, t} : Finset V).card = 2 := by
            rw [Finset.card_insert_of_notMem, Finset.card_singleton]
            simp only [Finset.mem_singleton]; exact hst
          rw [h2, hTcard, h3] at h
          omega
        have := Finset.card_le_card hsubT
        omega
      · -- r = 3
        have hallK3 : K3 ⊆ A ∪ A' := by
          have h1 : (A ∪ A') ∩ K3 = K3 :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
          intro y hy
          have : y ∈ (A ∪ A') ∩ K3 := by rw [h1]; exact hy
          exact (Finset.mem_inter.mp this).1
        have hAK3 : (A ∩ K3).card = 3 := by
          have hsub1 : K3 ⊆ A := by
            intro k hk
            have hk' : k ∈ (A ∪ A') ∩ K3 := Finset.mem_inter.mpr ⟨hallK3 hk, hk⟩
            exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s k).mpr (hB3 k hk' s hs).symm,
              (Finset.mem_sdiff.mp hk).1⟩
          have h : A ∩ K3 = K3 := by
            ext y; simp only [Finset.mem_inter]
            exact ⟨fun hh => hh.2, fun hh => ⟨hsub1 hh, hh⟩⟩
          rw [h, hK3c]
        have hAQ3 : (A ∩ Q).card = 3 := by
          have hsp := hsplit4 A hAW
          omega
        -- degree budget gives `∑_W σ ≥ 3`
        have hTins : (S ∪ {z} : Finset V) = insert z S := by
          rw [Finset.union_comm, Finset.singleton_union]
        have hWeq : ∑ w ∈ (Finset.univ \ (S ∪ {z})), G.degree w
            = (∑ w ∈ (Finset.univ \ (S ∪ {z})), s4w28_sig G z S f w)
              + (G.neighborFinset z ∩ (Finset.univ \ (S ∪ {z}))).card
              + ∑ x ∈ S, (G.neighborFinset x ∩ (Finset.univ \ (S ∪ {z}))).card := by
          rw [s4w28_deg_eq G z S f hno, hTins, Finset.sum_insert hzS]
          ring
        have hsig3 : 3 ≤ ∑ w ∈ (Finset.univ \ (S ∪ {z})), s4w28_sig G z S f w := by
          have hle : ∀ x ∈ S, (G.neighborFinset x ∩ (Finset.univ \ (S ∪ {z}))).card ≤ 6 := fun x hx =>
            s4w24_d_le6 G z hrest S hzS hS4 f hf hno hr hno3 x hx
          have hSle : ∑ x ∈ S, (G.neighborFinset x ∩ (Finset.univ \ (S ∪ {z}))).card ≤ 24 := by
            calc ∑ x ∈ S, (G.neighborFinset x ∩ (Finset.univ \ (S ∪ {z}))).card
                ≤ ∑ _x ∈ S, (6 : ℕ) := Finset.sum_le_sum hle
              _ = 6 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
              _ = 24 := by rw [hS4]
          have hWge := s4w28_Wdeg_ge G z hrest S hzS hS4 hr
          have hdz1 : (G.neighborFinset z ∩ (Finset.univ \ (S ∪ {z}))).card ≤ 1 := hμz ▸ hμsd
          omega
        have hPfib : ∀ q ∈ Q, (s4w28_fibOf z S f q).card = 2 := by
          intro q hq
          have hqW : q ∈ (Finset.univ \ (S ∪ {z})) := hQW hq
          obtain ⟨hqz, hqS⟩ := (hWm q).mp hqW
          rw [s4w28_fibOf_eq (f := f) ⟨hqz, hqS⟩]
          have hqQ : q ∈ Q := hq
          rw [hQdef] at hqQ
          rcases Finset.mem_union.mp hqQ with h1 | h1
          · have hfi : f ⟨q, hqz, hqS⟩ = i0 := by
              have : q ∈ delZ_s4_cutFiber z S f i0 := by rwa [hP1def] at h1
              exact (s4w28_fibmem (f := f) this).choose_spec
            rw [hfi]; exact hP1c
          · have hfi : f ⟨q, hqz, hqS⟩ = i1 := by
              have : q ∈ delZ_s4_cutFiber z S f i1 := by rwa [hP2def] at h1
              exact (s4w28_fibmem (f := f) this).choose_spec
            rw [hfi]; exact hP2c
        have hQle1 : ∀ q ∈ Q, s4w28_sig G z S f q ≤ 1 := by
          intro q hq
          have hqW : q ∈ (Finset.univ \ (S ∪ {z})) := hQW hq
          obtain ⟨hqz, hqS⟩ := (hWm q).mp hqW
          have hqfib2 : (s4w28_fibOf z S f q).card = 2 := hPfib q hq
          have hqF : q ∈ s4w28_fibOf z S f q := s4w28_self_mem_fibOf ⟨hqz, hqS⟩
          have hsub : G.neighborFinset q ∩ s4w28_fibOf z S f q
              ⊆ (s4w28_fibOf z S f q).erase q := by
            intro y hy
            obtain ⟨hyN, hyF⟩ := Finset.mem_inter.mp hy
            have hyq : y ≠ q := by
              intro h
              rw [h] at hyN
              exact G.loopless.irrefl q ((G.mem_neighborFinset q q).mp hyN)
            exact Finset.mem_erase.mpr ⟨hyq, hyF⟩
          have h := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hqF, hqfib2] at h
          rw [s4w28_sig]
          omega
        have hsumW : ∑ w ∈ (Finset.univ \ (S ∪ {z})), s4w28_sig G z S f w
            = ∑ k ∈ K3, s4w28_sig G z S f k + ∑ q ∈ Q, s4w28_sig G z S f q := by
          have hun : (Finset.univ \ (S ∪ {z})) = K3 ∪ Q := by
            rw [hK3def]
            exact (Finset.sdiff_union_of_subset hQW).symm
          have hdisj : Disjoint K3 Q := by
            rw [Finset.disjoint_left]
            intro y hy1 hy2
            exact (Finset.mem_sdiff.mp hy1).2 hy2
          conv_lhs => rw [hun]
          rw [Finset.sum_union hdisj]
        have hK30 : ∑ k ∈ K3, s4w28_sig G z S f k = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hkfib : (s4w28_fibOf z S f k).card = 1 := hK3fib k hk
          have hkW : k ∈ (Finset.univ \ (S ∪ {z})) := (Finset.mem_sdiff.mp hk).1
          obtain ⟨hkz', hkS'⟩ := (hWm k).mp hkW
          have hself : k ∈ s4w28_fibOf z S f k := s4w28_self_mem_fibOf ⟨hkz', hkS'⟩
          have hle1 : ∀ u ∈ s4w28_fibOf z S f k, ∀ v ∈ s4w28_fibOf z S f k, u = v :=
            Finset.card_le_one.mp (le_of_eq hkfib)
          rw [s4w28_sig, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro y hy
          obtain ⟨hyN, hyF⟩ := Finset.mem_inter.mp hy
          have hyk : y = k := hle1 y hyF k hself
          rw [hyk] at hyN
          exact G.loopless.irrefl k ((G.mem_neighborFinset k k).mp hyN)
        have hsumQ : ∑ q ∈ Q, s4w28_sig G z S f q
            = ∑ q ∈ P1, s4w28_sig G z S f q + ∑ q ∈ P2, s4w28_sig G z S f q := by
          conv_lhs => rw [hQdef]
          rw [Finset.sum_union hdisj12]
        have hP1sum : ∑ q ∈ P1, s4w28_sig G z S f q ≤ 2 := by
          have hle : ∀ q ∈ P1, s4w28_sig G z S f q ≤ 1 := fun q hq =>
            hQle1 q (by rw [hQdef]; exact Finset.mem_union_left _ hq)
          calc ∑ q ∈ P1, s4w28_sig G z S f q ≤ ∑ _q ∈ P1, (1 : ℕ) := Finset.sum_le_sum hle
            _ = P1.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
            _ = 2 := hP1c
        have hP2sum : ∑ q ∈ P2, s4w28_sig G z S f q ≤ 2 := by
          have hle : ∀ q ∈ P2, s4w28_sig G z S f q ≤ 1 := fun q hq =>
            hQle1 q (by rw [hQdef]; exact Finset.mem_union_right _ hq)
          calc ∑ q ∈ P2, s4w28_sig G z S f q ≤ ∑ _q ∈ P2, (1 : ℕ) := Finset.sum_le_sum hle
            _ = P2.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
            _ = 2 := hP2c
        obtain ⟨a1, b1, hab1, hP1eq⟩ := Finset.card_eq_two.mp hP1c
        obtain ⟨a2, b2, hab2, hP2eq⟩ := Finset.card_eq_two.mp hP2c
        have hP1eq' : P1 = {a1, b1} := by rw [hP1def]; exact hP1eq
        have hP2eq' : P2 = {a2, b2} := by rw [hP2def]; exact hP2eq
        have hfibP1 : ∀ q ∈ P1, s4w28_fibOf z S f q = P1 := by
          intro q hq
          have hqW : q ∈ (Finset.univ \ (S ∪ {z})) := hP1W hq
          obtain ⟨hqz, hqS⟩ := (hWm q).mp hqW
          rw [s4w28_fibOf_eq (f := f) ⟨hqz, hqS⟩]
          have hfi : f ⟨q, hqz, hqS⟩ = i0 := by
            have : q ∈ delZ_s4_cutFiber z S f i0 := by rwa [hP1def] at hq
            exact (s4w28_fibmem (f := f) this).choose_spec
          rw [hfi, ← hP1def]
        have hfibP2 : ∀ q ∈ P2, s4w28_fibOf z S f q = P2 := by
          intro q hq
          have hqW : q ∈ (Finset.univ \ (S ∪ {z})) := hP2W hq
          obtain ⟨hqz, hqS⟩ := (hWm q).mp hqW
          rw [s4w28_fibOf_eq (f := f) ⟨hqz, hqS⟩]
          have hfi : f ⟨q, hqz, hqS⟩ = i1 := by
            have : q ∈ delZ_s4_cutFiber z S f i1 := by rwa [hP2def] at hq
            exact (s4w28_fibmem (f := f) this).choose_spec
          rw [hfi, ← hP2def]
        -- closure for a point of a pair
        have hclos : ∀ (a b : V) (P : Finset V), a ≠ b → P = {a, b} →
            (∀ q ∈ P, s4w28_fibOf z S f q = P) → G.Adj a b →
            (a ∈ A → b ∈ A) ∧ (b ∈ A → a ∈ A) := by
          intro a b P hne' hPeq hfib hadj
          constructor
          · intro haA
            have hau : a ∈ G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z})) := by rw [← hAdef]; exact haA
            have hbF : b ∈ s4w28_fibOf z S f a := by
              rw [hfib a (by rw [hPeq]; exact Finset.mem_insert_self a _), hPeq]
              exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
            have hcl := s4w28_closure G z hrest S hzS hS4 f hf hno hr hno3 s hs hdsu a b hau hadj hbF
            have hcl' : b ∈ A := by rw [hAdef]; exact hcl
            exact hcl'
          · intro hbA
            have hbu : b ∈ G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z})) := by rw [← hAdef]; exact hbA
            have haF : a ∈ s4w28_fibOf z S f b := by
              rw [hfib b (by rw [hPeq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)), hPeq]
              exact Finset.mem_insert_self a _
            have hcl := s4w28_closure G z hrest S hzS hS4 f hf hno hr hno3 s hs hdsu b a hbu hadj.symm haF
            have hcl' : a ∈ A := by rw [hAdef]; exact hcl
            exact hcl'
        -- a pair with no edge has `σ ≡ 0`
        have hP_zero : ∀ (a b : V) (P : Finset V), a ≠ b → P = {a, b} →
            (∀ q ∈ P, s4w28_fibOf z S f q = P) → ¬ G.Adj a b →
            ∑ q ∈ P, s4w28_sig G z S f q = 0 := by
          intro a b P hne' hPeq hfib hna
          refine Finset.sum_eq_zero fun q hq => ?_
          rw [s4w28_sig, hfib q hq, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro y hy
          obtain ⟨hyN, hyP⟩ := Finset.mem_inter.mp hy
          have hadjy : G.Adj q y := (G.mem_neighborFinset q y).mp hyN
          rw [hPeq] at hq hyP
          rcases (by simpa using hq : q = a ∨ q = b) with hqa | hqb
          · rw [hqa] at hadjy
            rcases (by simpa using hyP : y = a ∨ y = b) with hya | hyb
            · rw [hya] at hadjy
              exact G.loopless.irrefl a hadjy
            · rw [hyb] at hadjy
              exact hna hadjy
          · rw [hqb] at hadjy
            rcases (by simpa using hyP : y = a ∨ y = b) with hya | hyb
            · rw [hya] at hadjy
              exact hna hadjy.symm
            · rw [hyb] at hadjy
              exact G.loopless.irrefl b hadjy
        -- one pair meets `A` in exactly one point
        have hodd : (A ∩ P1).card = 1 ∨ (A ∩ P2).card = 1 := by
          have hsp : (A ∩ Q).card = (A ∩ P1).card + (A ∩ P2).card := by
            rw [hQdef, Finset.inter_union_distrib_left, Finset.card_union_of_disjoint]
            rw [Finset.disjoint_left]
            intro y hy1 hy2
            exact (Finset.disjoint_left.mp hdisj12) (Finset.mem_inter.mp hy1).2
              (Finset.mem_inter.mp hy2).2
          have h1 : (A ∩ P1).card ≤ 2 := by
            have := Finset.card_le_card (Finset.inter_subset_right : A ∩ P1 ⊆ P1)
            omega
          have h2 : (A ∩ P2).card ≤ 2 := by
            have := Finset.card_le_card (Finset.inter_subset_right : A ∩ P2 ⊆ P2)
            omega
          omega
        rcases hodd with hodd1 | hodd2
        · obtain ⟨x, hxeq⟩ := Finset.card_eq_one.mp hodd1
          have hxmem : x ∈ A ∩ P1 := by rw [hxeq]; exact Finset.mem_singleton_self x
          have hxA : x ∈ A := (Finset.mem_inter.mp hxmem).1
          have hxP : x ∈ P1 := (Finset.mem_inter.mp hxmem).2
          rw [hP1eq'] at hxP
          rcases (by simpa using hxP : x = a1 ∨ x = b1) with hxa | hxb
          · have ha1A : a1 ∈ A := by rw [← hxa]; exact hxA
            have hb1nA : b1 ∉ A := by
              intro hb1A
              have hsub : ({a1, b1} : Finset V) ⊆ A ∩ P1 := by
                intro y hy
                simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                rcases hy with hya | hyb
                · rw [hya]; exact Finset.mem_inter.mpr ⟨ha1A, by rw [hP1eq']; exact Finset.mem_insert_self a1 _⟩
                · rw [hyb]; exact Finset.mem_inter.mpr ⟨hb1A, by rw [hP1eq']; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b1)⟩
              have hle := Finset.card_le_card hsub
              have hc2 : ({a1, b1} : Finset V).card = 2 := by
                rw [Finset.card_insert_of_notMem, Finset.card_singleton]
                simp only [Finset.mem_singleton]; exact hab1
              omega
            have hna1 : ¬ G.Adj a1 b1 := by
              intro hadj
              exact hb1nA ((hclos a1 b1 P1 hab1 hP1eq' hfibP1 hadj).1 ha1A)
            have hz := hP_zero a1 b1 P1 hab1 hP1eq' hfibP1 hna1
            omega
          · have hb1A : b1 ∈ A := by rw [← hxb]; exact hxA
            have ha1nA : a1 ∉ A := by
              intro ha1A
              have hsub : ({a1, b1} : Finset V) ⊆ A ∩ P1 := by
                intro y hy
                simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                rcases hy with hya | hyb
                · rw [hya]; exact Finset.mem_inter.mpr ⟨ha1A, by rw [hP1eq']; exact Finset.mem_insert_self a1 _⟩
                · rw [hyb]; exact Finset.mem_inter.mpr ⟨hb1A, by rw [hP1eq']; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b1)⟩
              have hle := Finset.card_le_card hsub
              have hc2 : ({a1, b1} : Finset V).card = 2 := by
                rw [Finset.card_insert_of_notMem, Finset.card_singleton]
                simp only [Finset.mem_singleton]; exact hab1
              omega
            have hna1 : ¬ G.Adj b1 a1 := by
              intro hadj
              exact ha1nA ((hclos a1 b1 P1 hab1 hP1eq' hfibP1 hadj.symm).2 hb1A)
            have hz := hP_zero b1 a1 P1 hab1.symm (by rw [hP1eq', Finset.pair_comm]) hfibP1 hna1
            omega
        · obtain ⟨x, hxeq⟩ := Finset.card_eq_one.mp hodd2
          have hxmem : x ∈ A ∩ P2 := by rw [hxeq]; exact Finset.mem_singleton_self x
          have hxA : x ∈ A := (Finset.mem_inter.mp hxmem).1
          have hxP : x ∈ P2 := (Finset.mem_inter.mp hxmem).2
          rw [hP2eq'] at hxP
          rcases (by simpa using hxP : x = a2 ∨ x = b2) with hxa | hxb
          · have ha2A : a2 ∈ A := by rw [← hxa]; exact hxA
            have hb2nA : b2 ∉ A := by
              intro hb2A
              have hsub : ({a2, b2} : Finset V) ⊆ A ∩ P2 := by
                intro y hy
                simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                rcases hy with hya | hyb
                · rw [hya]; exact Finset.mem_inter.mpr ⟨ha2A, by rw [hP2eq']; exact Finset.mem_insert_self a2 _⟩
                · rw [hyb]; exact Finset.mem_inter.mpr ⟨hb2A, by rw [hP2eq']; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b2)⟩
              have hle := Finset.card_le_card hsub
              have hc2 : ({a2, b2} : Finset V).card = 2 := by
                rw [Finset.card_insert_of_notMem, Finset.card_singleton]
                simp only [Finset.mem_singleton]; exact hab2
              omega
            have hna2 : ¬ G.Adj a2 b2 := by
              intro hadj
              exact hb2nA ((hclos a2 b2 P2 hab2 hP2eq' hfibP2 hadj).1 ha2A)
            have hz := hP_zero a2 b2 P2 hab2 hP2eq' hfibP2 hna2
            omega
          · have hb2A : b2 ∈ A := by rw [← hxb]; exact hxA
            have ha2nA : a2 ∉ A := by
              intro ha2A
              have hsub : ({a2, b2} : Finset V) ⊆ A ∩ P2 := by
                intro y hy
                simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                rcases hy with hya | hyb
                · rw [hya]; exact Finset.mem_inter.mpr ⟨ha2A, by rw [hP2eq']; exact Finset.mem_insert_self a2 _⟩
                · rw [hyb]; exact Finset.mem_inter.mpr ⟨hb2A, by rw [hP2eq']; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b2)⟩
              have hle := Finset.card_le_card hsub
              have hc2 : ({a2, b2} : Finset V).card = 2 := by
                rw [Finset.card_insert_of_notMem, Finset.card_singleton]
                simp only [Finset.mem_singleton]; exact hab2
              omega
            have hna2 : ¬ G.Adj b2 a2 := by
              intro hadj
              exact ha2nA ((hclos a2 b2 P2 hab2 hP2eq' hfibP2 hadj.symm).2 hb2A)
            have hz := hP_zero b2 a2 P2 hab2.symm (by rw [hP2eq', Finset.pair_comm]) hfibP2 hna2
            omega
  · -- ================= Case `μ ≠ z` =================
    have hμS : μs ∈ S := by
      rcases Finset.mem_union.mp hμsT with h | h
      · exact h
      · exact absurd (Finset.mem_singleton.mp h) hμz
    have hμne_s : μs ≠ s := by
      intro heq
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      have hxu : x ∈ G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z})) := by rw [← hAdef]; exact hx
      refine hμsA x hxu ?_
      rw [heq]
      exact (G.mem_neighborFinset s x).mp (Finset.mem_inter.mp hxu).1
    have hμne_t : μs ≠ t := by
      intro heq
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < A'.card)
      have hxu : x ∈ G.neighborFinset t ∩ (Finset.univ \ (S ∪ {z})) := by rw [← hA'def]; exact hx
      refine hμtA x hxu ?_
      rw [heq]
      exact (G.mem_neighborFinset t x).mp (Finset.mem_inter.mp hxu).1
    have hcard3 : ({s, t, μs} : Finset V).card = 3 := by
      have h2 : s ∉ (insert t ({μs} : Finset V)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hst, fun h => hμne_s h.symm⟩
      have h1 : t ∉ ({μs} : Finset V) := by
        simp only [Finset.mem_singleton]
        exact fun h => hμne_t h.symm
      rw [Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1,
        Finset.card_singleton]
    have h3sub : ({s, t, μs} : Finset V) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hs
      · exact ht
      · exact hμS
    have hdiff : (S \ ({s, t, μs} : Finset V)).card = 1 := by
      have h := Finset.card_sdiff_add_card_inter S ({s, t, μs} : Finset V)
      have h2 : (S ∩ ({s, t, μs} : Finset V)) = ({s, t, μs} : Finset V) := by
        ext y; simp only [Finset.mem_inter]
        exact ⟨fun hh => hh.2, fun hh => ⟨h3sub hh, hh⟩⟩
      rw [h2, hS4, hcard3] at h
      omega
    obtain ⟨v', hv'eq⟩ := Finset.card_eq_one.mp hdiff
    have hv'mem : v' ∈ S \ ({s, t, μs} : Finset V) := by
      rw [hv'eq]; exact Finset.mem_singleton_self v'
    obtain ⟨hv'S, hv'notmem⟩ := Finset.mem_sdiff.mp hv'mem
    have hv'ne : v' ≠ s ∧ v' ≠ t ∧ v' ≠ μs := by
      have h := hv'notmem
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
      exact h
    have hSset : S = insert v' ({s, t, μs} : Finset V) := by
      have hsub : insert v' ({s, t, μs} : Finset V) ⊆ S := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hv'S
        · exact h3sub hx'
      have hc4 : (insert v' ({s, t, μs} : Finset V)).card = 4 := by
        rw [Finset.card_insert_of_notMem hv'notmem, hcard3]
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have hsumS : ∑ x ∈ S, (G.neighborFinset x ∩ (Finset.univ \ (S ∪ {z}))).card
        = (G.neighborFinset v' ∩ (Finset.univ \ (S ∪ {z}))).card + (6 + (6 + (G.neighborFinset μs ∩ (Finset.univ \ (S ∪ {z}))).card)) := by
      have h := Finset.sum_sdiff (s₁ := ({s, t, μs} : Finset V)) (s₂ := S) h3sub
        (f := fun x => (G.neighborFinset x ∩ (Finset.univ \ (S ∪ {z}))).card)
      rw [hv'eq, Finset.sum_singleton] at h
      have h2 : s ∉ (insert t ({μs} : Finset V)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hst, fun h => hμne_s h.symm⟩
      have h1 : t ∉ ({μs} : Finset V) := by
        simp only [Finset.mem_singleton]; exact fun h => hμne_t h.symm
      rw [Finset.sum_insert h2, Finset.sum_insert h1, Finset.sum_singleton] at h
      have e1 : (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card = 6 := hdsu
      have e2 : (G.neighborFinset t ∩ (Finset.univ \ (S ∪ {z}))).card = 6 := hdtu
      rw [e1, e2] at h
      exact h.symm
    have hTins : (S ∪ {z} : Finset V) = insert z S := by
      rw [Finset.union_comm, Finset.singleton_union]
    have hWeq : ∑ w ∈ (Finset.univ \ (S ∪ {z})), G.degree w
        = (∑ w ∈ (Finset.univ \ (S ∪ {z})), s4w28_sig G z S f w) + (G.neighborFinset z ∩ (Finset.univ \ (S ∪ {z}))).card
          + ∑ x ∈ S, (G.neighborFinset x ∩ (Finset.univ \ (S ∪ {z}))).card := by
      rw [s4w28_deg_eq G z S f hno, hTins, Finset.sum_insert hzS]
      ring
    have hsig6 : (∑ w ∈ (Finset.univ \ (S ∪ {z})), s4w28_sig G z S f w) ≤ 6 := by
      have h1 : (∑ w ∈ (Finset.univ \ (S ∪ {z})), s4w28_sig G z S f w)
          = ∑ w ∈ (Finset.univ \ (S ∪ {z})), (G.neighborFinset w ∩ (Finset.univ \ (S ∪ {z}))).card :=
        Finset.sum_congr rfl fun w hw => by
          obtain ⟨hwz, hwS⟩ := (hWm w).mp hw
          exact s4w28_sig_eq_W G z S f hno w hwz hwS
      rw [h1]
      exact s4w28_sigma_le6 G z S hzS hS4 f hf hno hr
    have hdz3 : (G.neighborFinset z ∩ (Finset.univ \ (S ∪ {z}))).card ≤ 3 := by
      have hle := Finset.card_le_card (Finset.inter_subset_left :
        G.neighborFinset z ∩ (Finset.univ \ (S ∪ {z})) ⊆ G.neighborFinset z)
      rw [G.card_neighborFinset_eq_degree] at hle
      omega
    have hdv6 : (G.neighborFinset v' ∩ (Finset.univ \ (S ∪ {z}))).card ≤ 6 :=
      s4w24_d_le6 G z hrest S hzS hS4 f hf hno hr hno3 v' hv'S
    have hWge : 28 ≤ ∑ w ∈ (Finset.univ \ (S ∪ {z})), G.degree w := s4w28_Wdeg_ge G z hrest S hzS hS4 hr
    have htotal : ∑ w ∈ (Finset.univ \ (S ∪ {z})), G.degree w
        = (∑ w ∈ (Finset.univ \ (S ∪ {z})), s4w28_sig G z S f w) + (G.neighborFinset z ∩ (Finset.univ \ (S ∪ {z}))).card
          + ((G.neighborFinset v' ∩ (Finset.univ \ (S ∪ {z}))).card + (6 + (6 + (G.neighborFinset μs ∩ (Finset.univ \ (S ∪ {z}))).card))) := by
      rw [hWeq, hsumS]
    have htight : (G.neighborFinset z ∩ (Finset.univ \ (S ∪ {z}))).card = 3 ∧ (G.neighborFinset v' ∩ (Finset.univ \ (S ∪ {z}))).card = 6
        ∧ (G.neighborFinset μs ∩ (Finset.univ \ (S ∪ {z}))).card = 1 ∧ ∑ w ∈ (Finset.univ \ (S ∪ {z})), G.degree w = 28
        ∧ (∑ w ∈ (Finset.univ \ (S ∪ {z})), s4w28_sig G z S f w) = 6 := by
      omega
    have hdeg4 : ∀ w ∈ (Finset.univ \ (S ∪ {z})), G.degree w = 4 := by
      intro w hw
      by_contra hne
      have hge : 4 ≤ G.degree w := hrest w ((hWm w).mp hw).1
      have hgt : 5 ≤ G.degree w := by omega
      have hlt : ∑ x ∈ (Finset.univ \ (S ∪ {z})), (4 : ℕ) < ∑ x ∈ (Finset.univ \ (S ∪ {z})), G.degree x := by
        refine Finset.sum_lt_sum (fun x hx => ?_) ⟨w, hw, hgt⟩
        exact hrest x ((hWm x).mp hx).1
      have hc : ∑ x ∈ (Finset.univ \ (S ∪ {z})), (4 : ℕ) = 28 := by
        rw [Finset.sum_const, smul_eq_mul, hWcard]
      rw [hc, htight.2.2.2.1] at hlt
      omega
    have h6W : ∑ w ∈ (Finset.univ \ (S ∪ {z})), (G.neighborFinset w ∩ (Finset.univ \ (S ∪ {z}))).card = 6 := by
      have h1 : (∑ w ∈ (Finset.univ \ (S ∪ {z})), s4w28_sig G z S f w)
          = ∑ w ∈ (Finset.univ \ (S ∪ {z})), (G.neighborFinset w ∩ (Finset.univ \ (S ∪ {z}))).card :=
        Finset.sum_congr rfl fun w hw => by
          obtain ⟨hwz, hwS⟩ := (hWm w).mp hw
          exact s4w28_sig_eq_W G z S f hno w hwz hwS
      rw [← h1]
      exact htight.2.2.2.2
    obtain ⟨i0, hi0c, hi0rest, hi0sig⟩ :=
      s4w28_tri_structure G z S hzS hS4 f hf hno hr h6W
    set tri : Finset V := delZ_s4_cutFiber z S f i0 with htridef
    have htri3' : tri.card = 3 := hi0c
    have htri_sub : tri ⊆ (Finset.univ \ (S ∪ {z})) := by
      intro x hx
      rw [htridef] at hx
      simp only [delZ_s4_cutFiber, Finset.mem_filter] at hx
      exact (hWm x).mpr hx.2.choose
    set K : Finset V := (Finset.univ \ (S ∪ {z})) \ tri with hKdef
    have hKc : K.card = 4 := by
      have hinter : tri ∩ (Finset.univ \ (S ∪ {z})) = tri := by
        ext y; simp only [Finset.mem_inter]
        exact ⟨fun h => h.1, fun h => ⟨h, htri_sub h⟩⟩
      rw [hKdef, Finset.card_sdiff, hinter, htri3', hWcard]
    have hsplit : ∀ X : Finset V, X ⊆ (Finset.univ \ (S ∪ {z})) → X.card = (X ∩ tri).card + (X ∩ K).card := by
      intro X hX
      have hXu : X ⊆ tri ∪ K := by
        intro y hy
        by_cases hyt : y ∈ tri
        · exact Finset.mem_union_left _ hyt
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hX hy, hyt⟩)
      have hXeq : (X ∩ tri) ∪ (X ∩ K) = X := by
        rw [← Finset.inter_union_distrib_left]
        exact Finset.inter_eq_left.mpr hXu
      have hd : Disjoint (X ∩ tri) (X ∩ K) := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hy2).2).2 (Finset.mem_inter.mp hy1).2
      conv_lhs => rw [← hXeq]
      rw [Finset.card_union_of_disjoint hd]
    have hKfib : ∀ k : V, k ∈ K → (s4w28_fibOf z S f k).card = 1 := by
      intro k hk
      have hkW : k ∈ (Finset.univ \ (S ∪ {z})) := (Finset.mem_sdiff.mp hk).1
      have hknot : k ∉ tri := (Finset.mem_sdiff.mp hk).2
      obtain ⟨hkz', hkS'⟩ := (hWm k).mp hkW
      have hj : f ⟨k, hkz', hkS'⟩ ≠ i0 := by
        intro heq
        apply hknot
        rw [htridef]
        simp only [delZ_s4_cutFiber, Finset.mem_filter]
        exact ⟨Finset.mem_univ k, ⟨hkz', hkS'⟩, heq⟩
      rw [s4w28_fibOf_eq (f := f) ⟨hkz', hkS'⟩]
      exact hi0rest _ hj
    -- `|A ∩ K| = 3`, hence `tri ⊆ A`; same for `A'`
    have hAKsub : A ∩ K ⊆ G.neighborFinset z ∩ (Finset.univ \ (S ∪ {z})) := by
      intro k hk
      obtain ⟨hkA, hkK⟩ := Finset.mem_inter.mp hk
      have hkAu : k ∈ G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z})) := by rw [← hAdef]; exact hkA
      have hkmiss := hsingA k hkAu (hKfib k hkK)
      have hzk : G.Adj k z := (hadjmiss k hkmiss).1 z
        (Finset.mem_union_right _ (Finset.mem_singleton_self z))
        (fun h => hμz h.symm)
      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z k).mpr hzk.symm, hAW hkA⟩
    have hAKle : (A ∩ K).card ≤ 3 :=
      le_trans (Finset.card_le_card hAKsub) (le_of_eq htight.1)
    have hAK3 : (A ∩ K).card = 3 := by
      have hsp := hsplit A hAW
      have hAtri : (A ∩ tri).card ≤ 3 :=
        le_trans (Finset.card_le_card Finset.inter_subset_right) (le_of_eq htri3')
      have hA6 : A.card = 6 := hAc
      omega
    have hAtri3 : (A ∩ tri).card = 3 := by
      have hsp := hsplit A hAW
      have hA6 : A.card = 6 := hAc
      omega
    have htriA : tri ⊆ A := by
      have hinter : (tri ∩ A).card = 3 := by rw [Finset.inter_comm]; exact hAtri3
      have hsub : tri ∩ A ⊆ tri := Finset.inter_subset_left
      have heq : tri ∩ A = tri := Finset.eq_of_subset_of_card_le hsub (by omega)
      intro y hy
      have : y ∈ tri ∩ A := by rw [heq]; exact hy
      exact (Finset.mem_inter.mp this).2
    have hAK'sub : A' ∩ K ⊆ G.neighborFinset z ∩ (Finset.univ \ (S ∪ {z})) := by
      intro k hk
      obtain ⟨hkA, hkK⟩ := Finset.mem_inter.mp hk
      have hkAu : k ∈ G.neighborFinset t ∩ (Finset.univ \ (S ∪ {z})) := by rw [← hA'def]; exact hkA
      have hkmiss := hsingA' k hkAu (hKfib k hkK)
      have hzk : G.Adj k z := (hadjmiss k hkmiss).1 z
        (Finset.mem_union_right _ (Finset.mem_singleton_self z))
        (fun h => hμz h.symm)
      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z k).mpr hzk.symm, hA'W hkA⟩
    have hA'K3 : (A' ∩ K).card = 3 := by
      have hle : (A' ∩ K).card ≤ 3 :=
        le_trans (Finset.card_le_card hAK'sub) (le_of_eq htight.1)
      have hsp := hsplit A' hA'W
      have hA'tri : (A' ∩ tri).card ≤ 3 :=
        le_trans (Finset.card_le_card Finset.inter_subset_right) (le_of_eq htri3')
      have hA6 : A'.card = 6 := hA'c
      omega
    have hA'tri3 : (A' ∩ tri).card = 3 := by
      have hsp := hsplit A' hA'W
      have hA6 : A'.card = 6 := hA'c
      omega
    have htriA' : tri ⊆ A' := by
      have hinter : (tri ∩ A').card = 3 := by rw [Finset.inter_comm]; exact hA'tri3
      have hsub : tri ∩ A' ⊆ tri := Finset.inter_subset_left
      have heq : tri ∩ A' = tri := Finset.eq_of_subset_of_card_le hsub (by omega)
      intro y hy
      have : y ∈ tri ∩ A' := by rw [heq]; exact hy
      exact (Finset.mem_inter.mp this).2
    have hτb : ∀ b ∈ tri, (G.neighborFinset b ∩ (S ∪ {z})).card = 2 := by
      intro b hb
      have hbW : b ∈ (Finset.univ \ (S ∪ {z})) := htri_sub hb
      obtain ⟨hbz, hbS⟩ := (hWm b).mp hbW
      have hsp := s4w28_split G z S f hno b hbz hbS
      rw [s4w28_tau] at hsp
      have hσb : s4w28_sig G z S f b = 2 := by
        rw [s4w28_sig, s4w28_fibOf_eq (f := f) ⟨hbz, hbS⟩]
        have hfi : f ⟨b, hbz, hbS⟩ = i0 := by
          have hbm : b ∈ delZ_s4_cutFiber z S f i0 := by rwa [htridef] at hb
          exact (s4w28_fibmem (f := f) hbm).choose_spec
        rw [hfi]
        exact hi0sig b (by rwa [htridef] at hb)
      have hdeg := hdeg4 b hbW
      omega
    have hNT : ∀ b ∈ tri, ∀ x : V, x ∈ (S ∪ {z}) → x ≠ s → x ≠ t → ¬ G.Adj x b := by
      intro b hb x hxT hxs hxt hadj
      have hbA : G.Adj s b := (G.mem_neighborFinset s b).mp (Finset.mem_inter.mp (htriA hb)).1
      have hbA' : G.Adj t b := (G.mem_neighborFinset t b).mp (Finset.mem_inter.mp (htriA' hb)).1
      have hsT : s ∈ (S ∪ {z}) := Finset.mem_union_left _ hs
      have htT : t ∈ (S ∪ {z}) := Finset.mem_union_left _ ht
      have hsub : ({x, s, t} : Finset V) ⊆ G.neighborFinset b ∩ (S ∪ {z}) := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with hyx | hys | hyt
        · rw [hyx]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b x).mpr hadj.symm, hxT⟩
        · rw [hys]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b s).mpr hbA.symm, hsT⟩
        · rw [hyt]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b t).mpr hbA'.symm, htT⟩
      have hc3 : ({x, s, t} : Finset V).card = 3 := by
        have h1 : s ∉ ({t} : Finset V) := by
          simp only [Finset.mem_singleton]; exact hst
        have h2 : x ∉ (insert s ({t} : Finset V)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hxs, hxt⟩
        rw [Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1,
          Finset.card_singleton]
      have hle := Finset.card_le_card hsub
      have := hτb b hb
      omega
    have hv'T : v' ∈ (S ∪ {z}) := Finset.mem_union_left _ hv'S
    have hsub2 : G.neighborFinset v' ∩ (Finset.univ \ (S ∪ {z})) ⊆ K := by
      intro y hy
      obtain ⟨hyN, hyW⟩ := Finset.mem_inter.mp hy
      refine Finset.mem_sdiff.mpr ⟨hyW, fun hytri => ?_⟩
      exact hNT y hytri v' hv'T hv'ne.1 hv'ne.2.1 ((G.mem_neighborFinset v' y).mp hyN)
    have := Finset.card_le_card hsub2
    omega




/-! ### 7. `sum_W sigma` is `<= 4` or `= 6` -/

/-- A `3`-element fibre never has in-fibre degree sum `5`. -/
lemma s4w28_tri_sum_ne5 (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset V)
    (hF : F.card = 3) :
    ∑ w ∈ F, (G.neighborFinset w ∩ F).card ≠ 5 := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hF
  have hcard3 : ∀ x y z : V, x ≠ y → x ≠ z → y ≠ z →
      (G.neighborFinset x ∩ ({x, y, z} : Finset V)).card
        = (if G.Adj x y then 1 else 0) + (if G.Adj x z then 1 else 0) := by
    intro x y z hxy hxz hyz
    have hset : G.neighborFinset x ∩ ({x, y, z} : Finset V)
        = ({x, y, z} : Finset V).filter (fun u => G.Adj x u) := by
      ext u
      simp only [Finset.mem_inter, G.mem_neighborFinset, Finset.mem_filter]
      exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
    rw [hset, Finset.card_filter]
    rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_insert (by simp [hyz]),
      Finset.sum_singleton]
    have hxx : ¬ G.Adj x x := G.loopless.irrefl x
    simp only [if_neg hxx, Nat.zero_add]
  have hs : ∑ w ∈ ({a, b, c} : Finset V), (G.neighborFinset w ∩ ({a, b, c} : Finset V)).card
      = (G.neighborFinset a ∩ ({a, b, c} : Finset V)).card
        + (G.neighborFinset b ∩ ({a, b, c} : Finset V)).card
        + (G.neighborFinset c ∩ ({a, b, c} : Finset V)).card := by
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
      Finset.sum_singleton]
    ring
  have hca : (G.neighborFinset a ∩ ({a, b, c} : Finset V)).card
      = (if G.Adj a b then 1 else 0) + (if G.Adj a c then 1 else 0) :=
    hcard3 a b c hab hac hbc
  have hcb : (G.neighborFinset b ∩ ({a, b, c} : Finset V)).card
      = (if G.Adj b a then 1 else 0) + (if G.Adj b c then 1 else 0) := by
    rw [show ({a, b, c} : Finset V) = {b, a, c} from by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto]
    exact hcard3 b a c (Ne.symm hab) hbc hac
  have hcc : (G.neighborFinset c ∩ ({a, b, c} : Finset V)).card
      = (if G.Adj c a then 1 else 0) + (if G.Adj c b then 1 else 0) := by
    rw [show ({a, b, c} : Finset V) = {c, a, b} from by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto]
    exact hcard3 c a b (Ne.symm hac) (Ne.symm hbc) hab
  rw [hs, hca, hcb, hcc]
  simp only [G.adj_comm b a, G.adj_comm c a, G.adj_comm c b]
  by_cases h1 : G.Adj a b <;> by_cases h2 : G.Adj a c <;> by_cases h3 : G.Adj b c <;>
    simp [h1, h2, h3]

/-- `sum_W sigma` is either `<= 4` or exactly `6`. -/
lemma s4w28_sig_cases (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hr : Fintype.card V = 12) :
    (∑ w ∈ Finset.univ \ (S ∪ {z}),
        (G.neighborFinset w ∩ (Finset.univ \ (S ∪ {z}))).card ≤ 4)
      ∨ (∑ w ∈ Finset.univ \ (S ∪ {z}),
        (G.neighborFinset w ∩ (Finset.univ \ (S ∪ {z}))).card = 6) := by
  classical
  have hE := s4w28_sigma_partition G z S hzS f hno
  have hsing0 : ∀ j : Fin (S.card + 1), (delZ_s4_cutFiber z S f j).card = 1 →
      ∑ w ∈ delZ_s4_cutFiber z S f j,
        (G.neighborFinset w ∩ delZ_s4_cutFiber z S f j).card = 0 := by
    intro j hj
    refine Finset.sum_eq_zero fun w hw => ?_
    have h := s4w28_fiber_term_le G z S f j w hw
    rw [hj] at h
    omega
  rcases s4w23_n12_k4_pattern z S hzS hS4 f hf hr with ⟨i, h3i, h1⟩ | ⟨i, i', hne, h2i, h2i', h1⟩
  · have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin (S.card + 1)))
      (fun j => ∑ w ∈ delZ_s4_cutFiber z S f j,
        (G.neighborFinset w ∩ delZ_s4_cutFiber z S f j).card)
      (Finset.mem_univ i)
    have hzero : ∑ j ∈ Finset.univ.erase i, ∑ w ∈ delZ_s4_cutFiber z S f j,
          (G.neighborFinset w ∩ delZ_s4_cutFiber z S f j).card = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      exact hsing0 j (h1 j hji)
    have hle6 : (∑ w ∈ delZ_s4_cutFiber z S f i,
          (G.neighborFinset w ∩ delZ_s4_cutFiber z S f i).card) ≤ 6 := by
      have h := s4w28_fiber_sig_le G z S f i
      rw [h3i] at h
      norm_num at h
      exact h
    have hne5 : (∑ w ∈ delZ_s4_cutFiber z S f i,
          (G.neighborFinset w ∩ delZ_s4_cutFiber z S f i).card) ≠ 5 :=
      s4w28_tri_sum_ne5 G (delZ_s4_cutFiber z S f i) h3i
    rw [hE, ← hsplit, hzero, add_zero]
    omega
  · left
    rw [hE]
    have hsub : ∑ j : Fin (S.card + 1), ∑ w ∈ delZ_s4_cutFiber z S f j,
          (G.neighborFinset w ∩ delZ_s4_cutFiber z S f j).card
        = ∑ j ∈ ({i, i'} : Finset (Fin (S.card + 1))),
            ∑ w ∈ delZ_s4_cutFiber z S f j,
              (G.neighborFinset w ∩ delZ_s4_cutFiber z S f j).card := by
      refine (Finset.sum_subset (Finset.subset_univ ({i, i'} : Finset _)) fun j _ hj => ?_).symm
      have hji : j ≠ i := by
        intro h
        exact hj (Finset.mem_insert.mpr (Or.inl h))
      have hji' : j ≠ i' := by
        intro h
        exact hj (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
      exact hsing0 j (h1 j hji hji')
    rw [hsub, Finset.sum_pair hne]
    have h1le : (∑ w ∈ delZ_s4_cutFiber z S f i,
          (G.neighborFinset w ∩ delZ_s4_cutFiber z S f i).card) ≤ 2 := by
      have h := s4w28_fiber_sig_le G z S f i
      rw [h2i] at h
      norm_num at h
      exact h
    have h2le : (∑ w ∈ delZ_s4_cutFiber z S f i',
          (G.neighborFinset w ∩ delZ_s4_cutFiber z S f i').card) ≤ 2 := by
      have h := s4w28_fiber_sig_le G z S f i'
      rw [h2i'] at h
      norm_num at h
      exact h
    omega



/-! ### 8. (C): `sum_W sigma <= 4` and a centre of `d = 6` are incompatible -/

/-- **(C)**: if some `s in S` has `|N_W(s)| = 6`, then `sum_W sigma >= 5`. -/
lemma s4w28_no_d6_of_sig_le4 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v) (hdz : G.degree z < 4)
    (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hr : Fintype.card V = 12) (hno3 : S4W19NoStar3 G)
    (s : V) (hs : s ∈ S)
    (hds : (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card = 6)
    (hE : ∑ w ∈ Finset.univ \ (S ∪ {z}),
        (G.neighborFinset w ∩ (Finset.univ \ (S ∪ {z}))).card ≤ 4) : False := by
  classical
  set W : Finset V := Finset.univ \ (S ∪ {z}) with hW
  have hsigW : ∀ w ∈ W, s4w28_sig G z S f w = (G.neighborFinset w ∩ W).card := by
    intro w hw
    obtain ⟨hwz, hwS⟩ := (s4w28_Wmem z S w).mp (by rwa [hW] at hw)
    exact s4w28_sig_eq_W G z S f hno w hwz hwS
  have hEsig : ∑ w ∈ W, s4w28_sig G z S f w = ∑ w ∈ W, (G.neighborFinset w ∩ W).card :=
    Finset.sum_congr rfl hsigW
  have h28 := s4w28_degsum28 G z hrest S hzS hS4 f hf hno hr
  rw [← hW] at h28
  have hdz_le : (G.neighborFinset z ∩ W).card ≤ 3 := by
    have h1 : (G.neighborFinset z ∩ W).card ≤ (G.neighborFinset z).card :=
      Finset.card_le_card Finset.inter_subset_left
    have h2 : (G.neighborFinset z).card = G.degree z := G.card_neighborFinset_eq_degree z
    omega
  have hdle6 : ∀ t ∈ S, (G.neighborFinset t ∩ W).card ≤ 6 := by
    intro t ht
    have h := s4w24_d_le6 G z hrest S hzS hS4 f hf hno hr hno3 t ht
    rw [← hW] at h
    exact h
  have hdsU : (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card = 6 := by
    rwa [hW] at hds
  have hle5 : ∀ t ∈ S.erase s, (G.neighborFinset t ∩ W).card ≤ 5 := by
    intro t ht
    obtain ⟨hts, htS⟩ := Finset.mem_erase.mp ht
    have h6 := hdle6 t htS
    have hne : (G.neighborFinset t ∩ W).card ≠ 6 := by
      intro h6eq
      have h6U : (G.neighborFinset t ∩ (Finset.univ \ (S ∪ {z}))).card = 6 := by
        rwa [hW] at h6eq
      exact s4w28_two_d6 G z hrest hdz S hzS hS4 f hf hno hr hno3 s t hs htS (Ne.symm hts) hdsU h6U
    omega
  have hcard3 : (S.erase s).card = 3 := by rw [Finset.card_erase_of_mem hs, hS4]
  have hsum_erase : ∑ t ∈ S.erase s, (G.neighborFinset t ∩ W).card ≤ 15 := by
    calc ∑ t ∈ S.erase s, (G.neighborFinset t ∩ W).card
        ≤ ∑ _t ∈ S.erase s, (5 : ℕ) := Finset.sum_le_sum hle5
      _ = 5 * (S.erase s).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ = 15 := by rw [hcard3]
  have hsum_le : (∑ t ∈ S ∪ {z}, (G.neighborFinset t ∩ W).card) ≤ 24 := by
    rw [Finset.sum_union (Finset.disjoint_singleton_right.mpr hzS), Finset.sum_singleton]
    have hS_eq : (∑ t ∈ S, (G.neighborFinset t ∩ W).card)
        = (G.neighborFinset s ∩ W).card
          + ∑ t ∈ S.erase s, (G.neighborFinset t ∩ W).card :=
      (Finset.add_sum_erase S (fun t => (G.neighborFinset t ∩ W).card) hs).symm
    omega
  have hEeq : ∑ w ∈ W, s4w28_sig G z S f w = 4 := by omega
  have hTeq : (∑ t ∈ S ∪ {z}, (G.neighborFinset t ∩ W).card) = 24 := by omega
  have hTeq' : (∑ t ∈ S, (G.neighborFinset t ∩ W).card)
      + (G.neighborFinset z ∩ W).card = 24 := by
    rw [← Finset.sum_singleton (fun t => (G.neighborFinset t ∩ W).card) z,
      ← Finset.sum_union (Finset.disjoint_singleton_right.mpr hzS)]
    exact hTeq
  have hS_eq : (∑ t ∈ S, (G.neighborFinset t ∩ W).card)
      = (G.neighborFinset s ∩ W).card
        + ∑ t ∈ S.erase s, (G.neighborFinset t ∩ W).card :=
    (Finset.add_sum_erase S (fun t => (G.neighborFinset t ∩ W).card) hs).symm
  have hdz3 : (G.neighborFinset z ∩ W).card = 3 := by omega
  have herase_eq : ∑ t ∈ S.erase s, (G.neighborFinset t ∩ W).card = 15 := by omega
  have hd5 : ∀ t ∈ S.erase s, (G.neighborFinset t ∩ W).card = 5 := by
    intro t ht
    have hle := hle5 t ht
    have hsplit := Finset.add_sum_erase (S.erase s)
      (fun u => (G.neighborFinset u ∩ W).card) ht
    have hc2 : ((S.erase s).erase t).card = 2 := by
      rw [Finset.card_erase_of_mem ht, hcard3]
    have hrest : ∑ u ∈ (S.erase s).erase t, (G.neighborFinset u ∩ W).card ≤ 10 := by
      calc ∑ u ∈ (S.erase s).erase t, (G.neighborFinset u ∩ W).card
          ≤ ∑ _u ∈ (S.erase s).erase t, (5 : ℕ) :=
            Finset.sum_le_sum (fun u hu => hle5 u (Finset.mem_of_mem_erase hu))
        _ = 5 * ((S.erase s).erase t).card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = 10 := by rw [hc2]
    omega
  obtain ⟨μ, hμT, hμA, hμd, hμsing⟩ :=
    s4w28_d6_rigid G z hrest S hzS hS4 f hf hno hr hno3 s hs hdsU
  rw [← hW] at hμd
  rcases Finset.mem_union.mp hμT with hμS | hμz
  · by_cases hμs : μ = s
    · rw [hμs] at hμd; omega
    · have hmem : μ ∈ S.erase s := Finset.mem_erase.mpr ⟨hμs, hμS⟩
      have h5 := hd5 μ hmem
      omega
  · have hμz' : μ = z := Finset.mem_singleton.mp hμz
    rw [hμz'] at hμd
    omega



/-! ### 9. (D): `sum_W sigma = 6` and a centre of `d = 6` are incompatible -/

/-- The closed-neighbourhood biUnion of a triple is the union of the three closed
neighbourhoods. -/
lemma s4w28_star3_closed (G : SimpleGraph V) [DecidableRel G.Adj] (a b c : V) :
    ((insert a (insert b ({c} : Finset V))).biUnion (fun x => closedN G x))
      = closedN G a ∪ closedN G b ∪ closedN G c := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
  constructor
  · rintro ⟨y, rfl | rfl | rfl, hx⟩
    · exact Or.inl (Or.inl hx)
    · exact Or.inl (Or.inr hx)
    · exact Or.inr hx
  · rintro ((hx | hx) | hx)
    · exact ⟨a, Or.inl rfl, hx⟩
    · exact ⟨b, Or.inr (Or.inl rfl), hx⟩
    · exact ⟨c, Or.inr (Or.inr rfl), hx⟩

/-- **No-star-3, eleven vertices**: an `X` of card `>= 11` inside the union of the three
closed neighbourhoods of a `2`-path `b - a - c` violates `S4W19NoStar3 G`. -/
lemma s4w28_noStar3_eleven (G : SimpleGraph V) [DecidableRel G.Adj]
    (hno3 : S4W19NoStar3 G)
    (a b c : V) (hab : G.Adj a b) (hac : G.Adj a c) (hbc : b ≠ c)
    (X : Finset V) (hX : X ⊆ closedN G a ∪ closedN G b ∪ closedN G c)
    (hc : 11 ≤ X.card) : False := by
  have h := hno3 a b c hab hac hbc
  rw [s4w28_star3_closed] at h
  have hle := Finset.card_le_card hX
  omega

/-- **(D)**: if some `s in S` has `|N_W(s)| = 6`, then `sum_W sigma <> 6`. -/
lemma s4w28_no_d6_of_sig_eq6 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v) (hdz : G.degree z < 4)
    (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hr : Fintype.card V = 12) (hno3 : S4W19NoStar3 G)
    (s : V) (hs : s ∈ S)
    (hds : (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card = 6)
    (hE : ∑ w ∈ Finset.univ \ (S ∪ {z}),
        (G.neighborFinset w ∩ (Finset.univ \ (S ∪ {z}))).card = 6) : False := by
  classical
  set W : Finset V := Finset.univ \ (S ∪ {z}) with hW
  have hWm : ∀ w : V, w ∈ W ↔ w ≠ z ∧ w ∉ S := by
    intro w; rw [hW]; exact s4w28_Wmem z S w
  have hWc : W.card = 7 := s4w28_Wcard z S hzS hS4 hr
  have hTc : (S ∪ {z}).card = 5 := s4w28_Tcard z S hzS hS4
  have hsigW : ∀ w ∈ W, s4w28_sig G z S f w = (G.neighborFinset w ∩ W).card := by
    intro w hw
    obtain ⟨hwz, hwS⟩ := (hWm w).mp hw
    exact s4w28_sig_eq_W G z S f hno w hwz hwS
  have hEU : ∑ w ∈ Finset.univ \ (S ∪ {z}),
      (G.neighborFinset w ∩ (Finset.univ \ (S ∪ {z}))).card = 6 := by
    rw [← hW]; exact hE
  have hdsU : (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card = 6 := by
    rwa [hW] at hds
  have hdsW : (G.neighborFinset s ∩ W).card = 6 := hds
  have hsplit : ∀ w : V, w ≠ z → w ∉ S →
      s4w28_sig G z S f w + (G.neighborFinset w ∩ (S ∪ {z})).card = G.degree w := by
    intro w hwz hwS
    have h := s4w28_split G z S f hno w hwz hwS
    rwa [s4w28_tau] at h
  -- the `(3,1,1,1,1)` fibre structure
  obtain ⟨i0, hi0card, hi0sing, hi0σ⟩ :=
    s4w28_tri_structure G z S hzS hS4 f hf hno hr hEU
  set tri : Finset V := delZ_s4_cutFiber z S f i0 with htri
  have htriW : tri ⊆ W := by
    intro x hx
    rw [hW]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    intro hxT
    simp only [Finset.mem_union, Finset.mem_singleton] at hxT
    have hx' : x ∈ delZ_s4_cutFiber z S f i0 := by rwa [htri] at hx
    simp only [delZ_s4_cutFiber, Finset.mem_filter] at hx'
    obtain ⟨_, hpair, _⟩ := hx'
    rcases hxT with hS | hz
    · exact hpair.2 hS
    · exact hpair.1 hz
  set K : Finset V := W \ tri with hK
  have hKm : ∀ x : V, x ∈ K ↔ x ∈ W ∧ x ∉ tri := by
    intro x; rw [hK]; exact Finset.mem_sdiff
  have hKc : K.card = 4 := by
    have hinter : W ∩ tri = tri := by
      ext x; simp only [Finset.mem_inter]
      exact ⟨fun h => h.2, fun h => ⟨htriW h, h⟩⟩
    have h := Finset.card_sdiff_add_card_inter W tri
    rw [hinter, hi0card, hWc] at h
    have h' : (W \ tri).card = K.card := by rw [hK]
    omega
  have htriK : tri ∪ K = W := by
    rw [hK]; exact Finset.union_sdiff_of_subset htriW
  -- `sigma` on the two pieces
  have hσ_tri : ∀ w ∈ tri, s4w28_sig G z S f w = 2 := by
    intro w hw
    have hw' : w ∈ delZ_s4_cutFiber z S f i0 := by rwa [htri] at hw
    obtain ⟨hpair, hfi⟩ := s4w28_fibmem (f := f) hw'
    have hfib : s4w28_fibOf z S f w = tri := by
      rw [s4w28_fibOf_eq (f := f) hpair, hfi, ← htri]
    rw [s4w28_sig, hfib]
    exact hi0σ w hw
  have hσ_K : ∀ w ∈ K, s4w28_sig G z S f w = 0 := by
    intro w hw
    obtain ⟨hwW, hwnot⟩ := (hKm w).mp hw
    obtain ⟨hwz, hwS⟩ := (hWm w).mp hwW
    have hwF : w ∈ delZ_s4_cutFiber z S f (f ⟨w, hwz, hwS⟩) := s4w28_mem_delZ ⟨hwz, hwS⟩ rfl
    have hjne : f ⟨w, hwz, hwS⟩ ≠ i0 := by
      intro hji
      apply hwnot
      rw [htri, ← hji]; exact hwF
    have hcard1 : (delZ_s4_cutFiber z S f (f ⟨w, hwz, hwS⟩)).card = 1 := hi0sing _ hjne
    have hdel : delZ_s4_cutFiber z S f (f ⟨w, hwz, hwS⟩) = {w} := by
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
      have hwa : w = a := by rw [ha] at hwF; exact Finset.mem_singleton.mp hwF
      rw [ha, hwa]
    have hfib : s4w28_fibOf z S f w = {w} := by
      rw [s4w28_fibOf_eq (f := f) ⟨hwz, hwS⟩, hdel]
    rw [s4w28_sig, hfib]
    rw [show G.neighborFinset w ∩ ({w} : Finset V) = ∅ from by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨hxN, hxS⟩ := Finset.mem_inter.mp hx
      rw [Finset.mem_singleton] at hxS
      rw [hxS] at hxN
      exact G.loopless.irrefl w ((G.mem_neighborFinset w w).mp hxN)]
    simp
  -- `tau` lower bounds
  have hτ_tri_ge : ∀ w ∈ tri, 2 ≤ (G.neighborFinset w ∩ (S ∪ {z})).card := by
    intro w hw
    have hwW := htriW hw
    obtain ⟨hwz, hwS⟩ := (hWm w).mp hwW
    have hsp := hsplit w hwz hwS
    have hσ := hσ_tri w hw
    have h4 := hrest w hwz
    omega
  have hτ_K_ge : ∀ w ∈ K, 4 ≤ (G.neighborFinset w ∩ (S ∪ {z})).card := by
    intro w hw
    obtain ⟨hwW, _⟩ := (hKm w).mp hw
    obtain ⟨hwz, hwS⟩ := (hWm w).mp hwW
    have hsp := hsplit w hwz hwS
    have hσ := hσ_K w hw
    have h4 := hrest w hwz
    omega
  -- degree sum identity and the lower bound `22 <= sum_T d`
  have hdc : ∑ w ∈ W, (G.neighborFinset w ∩ (S ∪ {z})).card
      = ∑ t ∈ S ∪ {z}, (G.neighborFinset t ∩ W).card := by
    have h := s4w16_double_count G z S
    rw [← hW] at h
    exact h
  have h28 := s4w28_degsum28 G z hrest S hzS hS4 f hf hno hr
  rw [← hW] at h28
  have hE6sig : ∑ w ∈ W, s4w28_sig G z S f w = 6 := by
    rw [Finset.sum_congr rfl hsigW]; exact hE
  have hsumT_ge : 22 ≤ ∑ t ∈ S ∪ {z}, (G.neighborFinset t ∩ W).card := by omega
  -- `d`-bounds
  have hdz_le3 : (G.neighborFinset z ∩ W).card ≤ 3 := by
    have h1 : (G.neighborFinset z ∩ W).card ≤ (G.neighborFinset z).card :=
      Finset.card_le_card Finset.inter_subset_left
    have h2 : (G.neighborFinset z).card = G.degree z := G.card_neighborFinset_eq_degree z
    omega
  have hdle6 : ∀ t ∈ S, (G.neighborFinset t ∩ W).card ≤ 6 := by
    intro t ht
    have h := s4w24_d_le6 G z hrest S hzS hS4 f hf hno hr hno3 t ht
    rw [← hW] at h
    exact h
  have hle5 : ∀ t ∈ S.erase s, (G.neighborFinset t ∩ W).card ≤ 5 := by
    intro t ht
    obtain ⟨hts, htS⟩ := Finset.mem_erase.mp ht
    have h6 := hdle6 t htS
    have hne : (G.neighborFinset t ∩ W).card ≠ 6 := by
      intro h6eq
      have h6U : (G.neighborFinset t ∩ (Finset.univ \ (S ∪ {z}))).card = 6 := by
        rwa [hW] at h6eq
      exact s4w28_two_d6 G z hrest hdz S hzS hS4 f hf hno hr hno3 s t hs htS (Ne.symm hts)
        hdsU h6U
    omega
  have hcard3 : (S.erase s).card = 3 := by rw [Finset.card_erase_of_mem hs, hS4]
  have hsum_erase3 : ∑ t ∈ S.erase s, (G.neighborFinset t ∩ W).card ≤ 15 := by
    calc ∑ t ∈ S.erase s, (G.neighborFinset t ∩ W).card
        ≤ ∑ _t ∈ S.erase s, (5 : ℕ) := Finset.sum_le_sum hle5
      _ = 5 * (S.erase s).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ = 15 := by rw [hcard3]
  -- the rigidity package at the centre `s`
  set A : Finset V := G.neighborFinset s ∩ W with hA
  have hAm : ∀ x : V, x ∈ A ↔ x ∈ G.neighborFinset s ∧ x ∈ W := by
    intro x; rw [hA]; exact Finset.mem_inter
  have hAc : A.card = 6 := hdsW
  have hdsW' : (G.neighborFinset s ∩ W).card = 6 := by rw [← hA]; exact hds
  obtain ⟨μ, hμT, hμA, hμd, hμsing⟩ :=
    s4w28_d6_rigid G z hrest S hzS hS4 f hf hno hr hno3 s hs hdsU
  have hμA' : ∀ w : V, w ∈ A → ¬ G.Adj μ w := by
    intro w hw
    exact hμA w (by rwa [hA, hW] at hw)
  have hμd' : (G.neighborFinset μ ∩ W).card ≤ 1 := by rwa [← hW] at hμd
  have hμsing' : ∀ w : V, w ∈ A → (s4w28_fibOf z S f w).card = 1 →
      (S ∪ {z}) \ G.neighborFinset w = {μ} := by
    intro w hw h1
    exact hμsing w (by rwa [hA, hW] at hw) h1
  -- `mu = z` (the `mu <> z` case is killed by counting)
  have hμz : μ = z := by
    by_contra hμz
    have hμS : μ ∈ S := by
      rcases Finset.mem_union.mp hμT with h | h
      · exact h
      · exact absurd (Finset.mem_singleton.mp h) hμz
    have hμne_s : μ ≠ s := by
      intro h
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [hAc]; norm_num : 0 < A.card)
      have h1 : ¬ G.Adj μ w := hμA' w hw
      rw [h] at h1
      exact h1 ((G.mem_neighborFinset s w).mp ((hAm w).mp hw).1)
    have hsum_le20 : ∑ t ∈ S ∪ {z}, (G.neighborFinset t ∩ W).card ≤ 20 := by
      have hTdecomp : ∑ t ∈ S ∪ {z}, (G.neighborFinset t ∩ W).card
          = (∑ t ∈ S, (G.neighborFinset t ∩ W).card) + (G.neighborFinset z ∩ W).card := by
        rw [Finset.sum_union (Finset.disjoint_singleton_right.mpr hzS), Finset.sum_singleton]
      have hμmem : μ ∈ S.erase s := Finset.mem_erase.mpr ⟨hμne_s, hμS⟩
      have hSsp := Finset.add_sum_erase S (fun t => (G.neighborFinset t ∩ W).card) hs
      have hμsp := Finset.add_sum_erase (S.erase s)
        (fun t => (G.neighborFinset t ∩ W).card) hμmem
      have h2 : ((S.erase s).erase μ).card = 2 := by
        rw [Finset.card_erase_of_mem hμmem, hcard3]
      have hrest2 : ∑ t ∈ (S.erase s).erase μ, (G.neighborFinset t ∩ W).card ≤ 10 := by
        calc ∑ t ∈ (S.erase s).erase μ, (G.neighborFinset t ∩ W).card
            ≤ ∑ _t ∈ (S.erase s).erase μ, (5 : ℕ) :=
              Finset.sum_le_sum (fun t ht => hle5 t (Finset.mem_of_mem_erase ht))
          _ = 5 * ((S.erase s).erase μ).card := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ = 10 := by rw [h2]
      omega
    omega
  have hμd'z : (G.neighborFinset z ∩ W).card ≤ 1 := by rw [← hμz]; exact hμd'
  have hμsing'z : ∀ w : V, w ∈ A → (s4w28_fibOf z S f w).card = 1 →
      (S ∪ {z}) \ G.neighborFinset w = {z} := by
    intro w hw h1
    have h := hμsing' w hw h1
    rw [hμz] at h
    exact h
  -- tightness: `sum_T d = 22`, `d_z = 1`, `d_t = 5` for `t in S \ {s}`, all `deg w = 4`
  have hsumT_le22 : ∑ t ∈ S ∪ {z}, (G.neighborFinset t ∩ W).card ≤ 22 := by
    rw [Finset.sum_union (Finset.disjoint_singleton_right.mpr hzS), Finset.sum_singleton]
    have hSsp := Finset.add_sum_erase S (fun t => (G.neighborFinset t ∩ W).card) hs
    omega
  have hsumT_eq : ∑ t ∈ S ∪ {z}, (G.neighborFinset t ∩ W).card = 22 := by omega
  have hS_eq : (∑ t ∈ S, (G.neighborFinset t ∩ W).card)
      = (G.neighborFinset s ∩ W).card
        + ∑ t ∈ S.erase s, (G.neighborFinset t ∩ W).card :=
    (Finset.add_sum_erase S (fun t => (G.neighborFinset t ∩ W).card) hs).symm
  have hTeq' : (∑ t ∈ S, (G.neighborFinset t ∩ W).card)
      + (G.neighborFinset z ∩ W).card = 22 := by
    rw [← Finset.sum_singleton (fun t => (G.neighborFinset t ∩ W).card) z,
      ← Finset.sum_union (Finset.disjoint_singleton_right.mpr hzS)]
    exact hsumT_eq
  have hdz1 : (G.neighborFinset z ∩ W).card = 1 := by omega
  have herase_eq : ∑ t ∈ S.erase s, (G.neighborFinset t ∩ W).card = 15 := by omega
  have hdS5 : ∀ t ∈ S.erase s, (G.neighborFinset t ∩ W).card = 5 := by
    intro t ht
    have hle := hle5 t ht
    have hsp := Finset.add_sum_erase (S.erase s)
      (fun u => (G.neighborFinset u ∩ W).card) ht
    have hc2 : ((S.erase s).erase t).card = 2 := by
      rw [Finset.card_erase_of_mem ht, hcard3]
    have hrest : ∑ u ∈ (S.erase s).erase t, (G.neighborFinset u ∩ W).card ≤ 10 := by
      calc ∑ u ∈ (S.erase s).erase t, (G.neighborFinset u ∩ W).card
          ≤ ∑ _u ∈ (S.erase s).erase t, (5 : ℕ) :=
            Finset.sum_le_sum (fun u hu => hle5 u (Finset.mem_of_mem_erase hu))
        _ = 5 * ((S.erase s).erase t).card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = 10 := by rw [hc2]
    omega
  have hsumdeg : ∑ w ∈ W, G.degree w = 28 := by
    have h := s4w28_deg_eq G z S f hno
    rw [← hW] at h
    rw [h, Finset.sum_congr rfl hsigW, hE, hsumT_eq]
  have hdeg4 : ∀ w ∈ W, G.degree w = 4 := by
    intro w hw
    have hge : 4 ≤ G.degree w := hrest w ((hWm w).mp hw).1
    have hsplitW := Finset.add_sum_erase W (fun x => G.degree x) hw
    have hc6 : (W.erase w).card = 6 := by rw [Finset.card_erase_of_mem hw, hWc]
    have hrest_sum : 24 ≤ ∑ x ∈ W.erase w, G.degree x := by
      calc (24 : ℕ) = 4 * (W.erase w).card := by rw [hc6]
        _ = ∑ _x ∈ W.erase w, (4 : ℕ) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ W.erase w, G.degree x :=
            Finset.sum_le_sum (fun x hx =>
              hrest x ((hWm x).mp (Finset.mem_of_mem_erase hx)).1)
    omega
  have hτ_tri : ∀ w ∈ tri, (G.neighborFinset w ∩ (S ∪ {z})).card = 2 := by
    intro w hw
    have hwW := htriW hw
    obtain ⟨hwz, hwS⟩ := (hWm w).mp hwW
    have hsp := hsplit w hwz hwS
    have hσ := hσ_tri w hw
    have h4 := hdeg4 w hwW
    omega
  have hτ_K : ∀ w ∈ K, (G.neighborFinset w ∩ (S ∪ {z})).card = 4 := by
    intro w hw
    obtain ⟨hwW, _⟩ := (hKm w).mp hw
    obtain ⟨hwz, hwS⟩ := (hWm w).mp hwW
    have hsp := hsplit w hwz hwS
    have hσ := hσ_K w hw
    have h4 := hdeg4 w hwW
    omega
  -- singletons of `A cap K` are adjacent to all of `S`
  have hKsing : ∀ w ∈ K, (s4w28_fibOf z S f w).card = 1 := by
    intro w hw
    obtain ⟨hwW, hwnot⟩ := (hKm w).mp hw
    obtain ⟨hwz, hwS⟩ := (hWm w).mp hwW
    have hwF : w ∈ delZ_s4_cutFiber z S f (f ⟨w, hwz, hwS⟩) := s4w28_mem_delZ ⟨hwz, hwS⟩ rfl
    have hjne : f ⟨w, hwz, hwS⟩ ≠ i0 := by
      intro hji; apply hwnot; rw [htri, ← hji]; exact hwF
    rw [s4w28_fibOf_eq (f := f) ⟨hwz, hwS⟩]
    exact hi0sing _ hjne
  have hAK_allS : ∀ w ∈ A, w ∈ K → ∀ t ∈ S, G.Adj w t := by
    intro w hwA hwK t ht
    have hmissing : (S ∪ {z}) \ G.neighborFinset w = {z} := hμsing'z w hwA (hKsing w hwK)
    by_contra hnot
    have hmem : t ∈ (S ∪ {z}) \ G.neighborFinset w := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ ht, ?_⟩
      intro hcontra
      exact hnot ((G.mem_neighborFinset w t).mp hcontra)
    rw [hmissing, Finset.mem_singleton] at hmem
    exact hzS (hmem ▸ ht)
  -- `A` splits over `tri` and `K`
  have hAun : A = (A ∩ tri) ∪ (A ∩ K) := by
    ext x
    constructor
    · intro hx
      have hxW : x ∈ W := ((hAm x).mp hx).2
      rcases Finset.mem_union.mp (by rwa [← htriK] at hxW) with h | h
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, h⟩)
    · intro hx
      rcases Finset.mem_union.mp hx with h | h
      · exact (Finset.mem_inter.mp h).1
      · exact (Finset.mem_inter.mp h).1
  have hAdisj : Disjoint (A ∩ tri) (A ∩ K) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact ((hKm x).mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
  have hAcard_split : (A ∩ tri).card + (A ∩ K).card = 6 := by
    have h := congrArg Finset.card hAun
    rw [Finset.card_union_of_disjoint hAdisj] at h
    omega
  have hAK_ge3 : 3 ≤ (A ∩ K).card := by
    have hle3 : (A ∩ tri).card ≤ 3 :=
      le_trans (Finset.card_le_card Finset.inter_subset_right) (le_of_eq hi0card)
    omega
  have hAK_le4 : (A ∩ K).card ≤ 4 :=
    le_trans (Finset.card_le_card Finset.inter_subset_right) (le_of_eq hKc)
  -- `W`-degree decomposition for arbitrary `u`
  have hWsplit : ∀ u : V, (G.neighborFinset u ∩ W).card
      = (G.neighborFinset u ∩ tri).card + (G.neighborFinset u ∩ K).card := by
    intro u
    have hun : G.neighborFinset u ∩ W
        = (G.neighborFinset u ∩ tri) ∪ (G.neighborFinset u ∩ K) := by
      apply Finset.Subset.antisymm
      · intro x hx
        obtain ⟨hxN, hxW⟩ := Finset.mem_inter.mp hx
        rcases Finset.mem_union.mp (by rwa [← htriK] at hxW) with h | h
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxN, h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxN, h⟩)
      · intro x hx
        rcases Finset.mem_union.mp hx with h | h
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h).1, htriW (Finset.mem_inter.mp h).2⟩
        · exact Finset.mem_inter.mpr
            ⟨(Finset.mem_inter.mp h).1, (hKm x).mp (Finset.mem_inter.mp h).2 |>.1⟩
    have hdisj : Disjoint (G.neighborFinset u ∩ tri) (G.neighborFinset u ∩ K) := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      exact ((hKm x).mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
    rw [hun, Finset.card_union_of_disjoint hdisj]
  have hsub_u : ∀ u ∈ S, u ≠ s → A ∩ K ⊆ G.neighborFinset u ∩ K := by
    intro u hu hus x hx
    obtain ⟨hxA, hxK⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset u x).mpr (hAK_allS x hxA hxK u hu).symm, hxK⟩
  have huK_ge : ∀ u ∈ S, u ≠ s → 3 ≤ (G.neighborFinset u ∩ K).card := by
    intro u hu hus
    exact le_trans hAK_ge3 (Finset.card_le_card (hsub_u u hu hus))
  have huK_le4 : ∀ u : V, (G.neighborFinset u ∩ K).card ≤ 4 := fun u =>
    le_trans (Finset.card_le_card Finset.inter_subset_right) (le_of_eq hKc)
  have huW5 : ∀ u ∈ S, u ≠ s → (G.neighborFinset u ∩ W).card = 5 := by
    intro u hu hus
    exact hdS5 u (Finset.mem_erase.mpr ⟨hus, hu⟩)
  -- the `S`-side intersection sum with the triangle is bounded by 6
  have hStri_le : ∑ t ∈ S, (G.neighborFinset t ∩ tri).card ≤ 6 := by
    rw [s4w28_dc G S tri]
    calc ∑ b ∈ tri, (G.neighborFinset b ∩ S).card
        ≤ ∑ _b ∈ tri, (2 : ℕ) := by
          refine Finset.sum_le_sum fun b hb => ?_
          have hle2 : (G.neighborFinset b ∩ S).card ≤ (G.neighborFinset b ∩ (S ∪ {z})).card := by
            refine Finset.card_le_card ?_
            intro x hx
            obtain ⟨hxN, hxS⟩ := Finset.mem_inter.mp hx
            exact Finset.mem_inter.mpr ⟨hxN, Finset.mem_union_left _ hxS⟩
          rw [hτ_tri b hb] at hle2
          exact hle2
      _ = 2 * tri.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ = 6 := by rw [hi0card]
  -- closed neighbourhoods and the `11`-element count `S cup W`
  have hmem_closed : ∀ u x : V, x ∈ closedN G u ↔ x = u ∨ G.Adj u x := by
    intro u x
    rw [closedN, Finset.mem_insert, G.mem_neighborFinset]
  have hSWcard : (S ∪ W).card = 11 := by
    have hdisj : S ∩ W = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      exact ((hWm x).mp (Finset.mem_inter.mp hx).2).2 (Finset.mem_inter.mp hx).1
    have h := Finset.card_union_add_card_inter S W
    rw [hdisj, hS4, hWc] at h
    simp at h
    omega
  -- the two cases for `|A cap K|`
  have hAK_cases : (A ∩ K).card = 3 ∨ (A ∩ K).card = 4 := by omega
  rcases hAK_cases with hAK3 | hAK4
  · -- Case II: `|A cap K| = 3`, so `tri subset A`
    have hAtri3 : (A ∩ tri).card = 3 := by omega
    have htriA : tri ⊆ A := by
      have hsub : A ∩ tri ⊆ tri := Finset.inter_subset_right
      have heq : A ∩ tri = tri := Finset.eq_of_subset_of_card_le hsub (by omega)
      intro x hx
      have hx' : x ∈ A ∩ tri := by rw [heq]; exact hx
      exact (Finset.mem_inter.mp hx').1
    by_cases hex : ∃ u ∈ S, u ≠ s ∧ (G.neighborFinset u ∩ K).card = 4
    · obtain ⟨u, huS, hus, hu4⟩ := hex
      obtain ⟨k1, hk1⟩ := Finset.card_pos.mp (by omega : 0 < (A ∩ K).card)
      obtain ⟨hk1A, hk1K⟩ := Finset.mem_inter.mp hk1
      have hks : G.Adj k1 s := ((G.mem_neighborFinset s k1).mp ((hAm k1).mp hk1A).1).symm
      have hku : G.Adj k1 u := hAK_allS k1 hk1A hk1K u huS
      have hX : S ∪ W ⊆ closedN G k1 ∪ closedN G s ∪ closedN G u := by
        intro x hx
        rcases Finset.mem_union.mp hx with hxS | hxW
        · have hne : x ≠ k1 := by
            intro h
            rw [h] at hxS
            exact ((hWm k1).mp ((hAm k1).mp hk1A).2).2 hxS
          refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
          rw [hmem_closed]
          exact Or.inr (hAK_allS k1 hk1A hk1K x hxS)
        · rcases Finset.mem_union.mp (by rwa [← htriK] at hxW) with hxtri | hxK
          · have hxs : G.Adj s x :=
              (G.mem_neighborFinset s x).mp ((hAm x).mp (htriA hxtri)).1
            refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
            rw [hmem_closed]
            exact Or.inr hxs
          · have hsub : K ⊆ G.neighborFinset u := by
              have heq : G.neighborFinset u ∩ K = K :=
                Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
              intro y hy
              have hy' : y ∈ G.neighborFinset u ∩ K := by rw [heq]; exact hy
              exact (Finset.mem_inter.mp hy').1
            refine Finset.mem_union_right _ ?_
            rw [hmem_closed]
            exact Or.inr ((G.mem_neighborFinset u x).mp (hsub hxK))
      exact s4w28_noStar3_eleven G hno3 k1 s u hks hku (Ne.symm hus) (S ∪ W) hX (by omega)
    · have huK3 : ∀ u ∈ S, u ≠ s → (G.neighborFinset u ∩ K).card = 3 := by
        intro u hu hus
        have hge := huK_ge u hu hus
        have hle := huK_le4 u
        have hne : (G.neighborFinset u ∩ K).card ≠ 4 := fun h4 => hex ⟨u, hu, hus, h4⟩
        omega
      have hsum9 : ∑ u ∈ S.erase s, (G.neighborFinset u ∩ tri).card = 6 := by
        have h : ∀ u ∈ S.erase s, (G.neighborFinset u ∩ tri).card = 2 := by
          intro u hu
          obtain ⟨hus, huS⟩ := Finset.mem_erase.mp hu
          have hsp := hWsplit u
          have h5 := huW5 u huS hus
          have h3 := huK3 u huS hus
          omega
        rw [Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul, mul_comm, hcard3]
        norm_num
      have hsumS : ∑ t ∈ S, (G.neighborFinset t ∩ tri).card
          = (G.neighborFinset s ∩ tri).card
            + ∑ u ∈ S.erase s, (G.neighborFinset u ∩ tri).card :=
        (Finset.add_sum_erase S (fun t => (G.neighborFinset t ∩ tri).card) hs).symm
      have hAs : (G.neighborFinset s ∩ tri).card = 3 := by
        have heq : G.neighborFinset s ∩ tri = A ∩ tri := by
          ext x
          constructor
          · intro hx
            exact Finset.mem_inter.mpr
              ⟨(hAm x).mpr ⟨(Finset.mem_inter.mp hx).1, htriW (Finset.mem_inter.mp hx).2⟩,
                (Finset.mem_inter.mp hx).2⟩
          · intro hx
            exact Finset.mem_inter.mpr
              ⟨((hAm x).mp (Finset.mem_inter.mp hx).1).1, (Finset.mem_inter.mp hx).2⟩
        rw [heq]; exact hAtri3
      omega
  · -- Case I: `|A cap K| = 4`, so `A cap K = K` and `tri \ A = {c}`
    have hAtri2 : (A ∩ tri).card = 2 := by omega
    have hAKeqK : A ∩ K = K :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    have htriA_diff : (tri \ A).card = 1 := by
      have h := Finset.card_sdiff_add_card_inter tri A
      have hinter : tri ∩ A = A ∩ tri := Finset.inter_comm tri A
      rw [hinter, hAtri2, hi0card] at h
      omega
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp htriA_diff
    have hc_mem : c ∈ tri \ A := by rw [hc]; exact Finset.mem_singleton_self c
    have hc_tri : c ∈ tri := (Finset.mem_sdiff.mp hc_mem).1
    have hc_notA : c ∉ A := (Finset.mem_sdiff.mp hc_mem).2
    have htriA' : ∀ x ∈ tri, x ≠ c → x ∈ A := by
      intro x hx hxc
      by_contra hnot
      have hmem : x ∈ tri \ A := Finset.mem_sdiff.mpr ⟨hx, hnot⟩
      rw [hc, Finset.mem_singleton] at hmem
      exact hxc hmem
    by_cases hcadj : ∃ u ∈ S, u ≠ s ∧ G.Adj u c
    · obtain ⟨u, huS, hus, huc⟩ := hcadj
      obtain ⟨k1, hk1⟩ := Finset.card_pos.mp (by omega : 0 < (A ∩ K).card)
      obtain ⟨hk1A, hk1K⟩ := Finset.mem_inter.mp hk1
      have hks : G.Adj k1 s := ((G.mem_neighborFinset s k1).mp ((hAm k1).mp hk1A).1).symm
      have hku : G.Adj k1 u := hAK_allS k1 hk1A hk1K u huS
      have hX : S ∪ W ⊆ closedN G k1 ∪ closedN G s ∪ closedN G u := by
        intro x hx
        rcases Finset.mem_union.mp hx with hxS | hxW
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
          rw [hmem_closed]
          exact Or.inr (hAK_allS k1 hk1A hk1K x hxS)
        · rcases Finset.mem_union.mp (by rwa [← htriK] at hxW) with hxtri | hxK
          · by_cases hxc : x = c
            · rw [hxc]
              exact Finset.mem_union_right _ (by rw [hmem_closed]; exact Or.inr huc)
            · have hxA : x ∈ A := htriA' x hxtri hxc
              refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
              rw [hmem_closed]
              exact Or.inr ((G.mem_neighborFinset s x).mp ((hAm x).mp hxA).1)
          · have hxA : x ∈ A := by
              have hx' : x ∈ A ∩ K := by rw [hAKeqK]; exact hxK
              exact (Finset.mem_inter.mp hx').1
            refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
            rw [hmem_closed]
            exact Or.inr ((G.mem_neighborFinset s x).mp ((hAm x).mp hxA).1)
      exact s4w28_noStar3_eleven G hno3 k1 s u hks hku (Ne.symm hus) (S ∪ W) hX (by omega)
    · have hnoS : ∀ u ∈ S, G.Adj u c → False := by
        intro u hu huc
        by_cases hus : u = s
        · rw [hus] at huc
          apply hc_notA
          exact (hAm c).mpr ⟨(G.mem_neighborFinset s c).mpr huc, htriW hc_tri⟩
        · exact hcadj ⟨u, hu, hus, huc⟩
      have hτc : (G.neighborFinset c ∩ (S ∪ {z})).card ≤ 1 := by
        have hsub : G.neighborFinset c ∩ (S ∪ {z}) ⊆ {z} := by
          intro x hx
          obtain ⟨hxN, hxT⟩ := Finset.mem_inter.mp hx
          rw [Finset.mem_singleton]
          rcases Finset.mem_union.mp hxT with hxS | hxz
          · exact absurd ((G.mem_neighborFinset c x).mp hxN).symm (hnoS x hxS)
          · exact Finset.mem_singleton.mp hxz
        calc (G.neighborFinset c ∩ (S ∪ {z})).card ≤ ({z} : Finset V).card :=
              Finset.card_le_card hsub
          _ = 1 := Finset.card_singleton z
      have h2 := hτ_tri c hc_tri
      omega



/-! ### 10. **L2**: `|N_W(s)| <= 5` for all `s in S` -/

/-- **L2**: every centre in `S` has at most `5` neighbours in `W`. -/
theorem s4w28_L2 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v) (hdz : G.degree z < 4)
    (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hr : Fintype.card V = 12) (hno3 : S4W19NoStar3 G) :
    ∀ s ∈ S, (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card ≤ 5 := by
  intro s hs
  have hle6 := s4w24_d_le6 G z hrest S hzS hS4 f hf hno hr hno3 s hs
  have hne6 : (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card ≠ 6 := by
    intro h6
    rcases s4w28_sig_cases G z S hzS hS4 f hf hno hr with h4 | h4
    · exact s4w28_no_d6_of_sig_le4 G z hrest hdz S hzS hS4 f hf hno hr hno3 s hs h6 h4
    · exact s4w28_no_d6_of_sig_eq6 G z hrest hdz S hzS hS4 f hf hno hr hno3 s hs h6 h4
  omega

#check @WOWII190.s4w28_L2
#print axioms WOWII190.s4w28_L2



/-! ### 11. Assembly interface: `n = 12`, `|S| = 4` closes modulo **L1** -/

/-- Socket-level **L2** (see `s4w28_L2`). -/
theorem s4w28_L2_socket (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v) (hdz : G.degree z < 4) :
    ∀ (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
      (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      Fintype.card V = 12 → S4W19NoStar3 G →
      ∀ s ∈ S, (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card ≤ 5 :=
  fun S hzS hS4 f hf hno hr hno3 => s4w28_L2 G z hrest hdz S hzS hS4 f hf hno hr hno3

/-- **¬ S4W19NoStar3 G at `n = 12`, `|S| = 4`, modulo L1** (L2 is proved here). -/
theorem s4w28_noStar3_false_of_L1 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v) (hdz : G.degree z < 4)
    (hL1w : ∀ (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
      (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      Fintype.card V = 12 → S4W19NoStar3 G →
      ∀ w : V, w ≠ z → w ∉ S → G.degree w = 4)
    (hL1z : ∀ (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
      (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      Fintype.card V = 12 → S4W19NoStar3 G →
      (G.neighborFinset z ∩ (Finset.univ \ (S ∪ {z}))).card = 3) :
    ∀ (S : Finset V), z ∉ S → S.card = 4 →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      Fintype.card V = 12 → ¬ S4W19NoStar3 G := by
  intro S hzS hS4 f hf hno hr hno3
  exact s4w25_noStar3_false_n12_k4 G z hrest hL1w hL1z (s4w28_L2_socket G z hrest hdz)
    S hzS hS4 f hf hno hr hno3

/-- **`hstar3` at `n = 12`, `|S| = 4`, modulo L1** (L2 is proved here). -/
theorem s4w28_hstar3_of_L1 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v) (hdz : G.degree z < 4)
    (hL1w : ∀ (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
      (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      Fintype.card V = 12 → S4W19NoStar3 G →
      ∀ w : V, w ≠ z → w ∉ S → G.degree w = 4)
    (hL1z : ∀ (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
      (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      Fintype.card V = 12 → S4W19NoStar3 G →
      (G.neighborFinset z ∩ (Finset.univ \ (S ∪ {z}))).card = 3) :
    ∀ (S : Finset V), z ∉ S → S.card = 4 →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ IsConnectedSet G (S ∪ {z}) → Fintype.card V = 12 →
      ∃ (u v w : V), G.Adj u v ∧ G.Adj u w ∧ v ≠ w ∧
        11 ≤ ((insert u (insert v ({w} : Finset V))).biUnion
          (fun x => closedN G x)).card := by
  intro S hzS hS4 f hf hno hconn hr
  exact s4w25_hstar3_n12_k4 G z hrest hL1w hL1z (s4w28_L2_socket G z hrest hdz)
    S hzS hS4 f hf hno hconn hr

#check @WOWII190.s4w28_no_d6_of_sig_le4
#print axioms WOWII190.s4w28_no_d6_of_sig_le4
#check @WOWII190.s4w28_no_d6_of_sig_eq6
#print axioms WOWII190.s4w28_no_d6_of_sig_eq6
#check @WOWII190.s4w28_sig_cases
#print axioms WOWII190.s4w28_sig_cases
#check @WOWII190.s4w28_two_d6
#print axioms WOWII190.s4w28_two_d6
#check @WOWII190.s4w28_d6_rigid
#print axioms WOWII190.s4w28_d6_rigid
#check @WOWII190.s4w28_hstar3_of_L1
#print axioms WOWII190.s4w28_hstar3_of_L1
#check @WOWII190.s4w28_noStar3_false_of_L1
#print axioms WOWII190.s4w28_noStar3_false_of_L1


end WOWII190
