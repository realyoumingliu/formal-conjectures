import WOWII190.R38_S4_KCells34

/-!
# `R38_S4_KCells36.lean` — `n = 13`, `hstar3` cells (`|S| ∈ {3,4,5}`): structure + reduction

Session 17 (R38, s4 window).  `n = 12` is closed (`R38_S4_KCells34`); this file starts the
`n = 13` cells.  Contents:

* **§0** generic fibre helpers for `n = 13` (`|W| = 12 − k`, `|T| = k + 1`);
* **§1** fibre-size structure: `k = 5` forces `(2,1,1,1,1,1)`; `k = 4` forces at least two
  singleton fibres;
* **§2** the **`W`-centred star formula** (a singleton-fibre centre `u` with two leaves
  `t, t' ∈ T = S ∪ {z}`);
* **§3** `k = 5`: `d_t ≤ 5` for every `t ∈ T` (uses the star formula at the 5 singletons),
  and the cell contradiction reduced to the explicit **finite counting gap** `S4W36K5Count`;
* **§4** the three cell gaps `S4W36Gap k` (`k = 3,4,5`) and the `n = 13` `hstar3`
  dispatcher `s4w36_hstar3_n13_of`, conditional on them.

No `sorry`, no `native_decide`, no new axiom.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 1000000

/-! ### 0. Generic fibre helpers (any `k = S.card`) -/

/-- `w ∈ W = univ \ (S ∪ {z})` iff `w ≠ z` and `w ∉ S`. -/
private lemma s4w36_Wmem (z : V) (S : Finset V) (w : V) :
    w ∈ Finset.univ \ (S ∪ {z}) ↔ w ≠ z ∧ w ∉ S := by
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
    Finset.mem_singleton]
  constructor
  · rintro h
    exact ⟨fun hz => h (Or.inr hz), fun hS => h (Or.inl hS)⟩
  · rintro ⟨hz, hS⟩ (h | h)
    · exact hS h
    · exact hz h

/-- Membership in a fibre, subtype form. -/
private lemma s4w36_mem_fib (z : V) (S : Finset V) {k : ℕ}
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k) (i : Fin k) (w : V) :
    w ∈ delZ_s4_cutFiber z S f i ↔ ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = i := by
  simp only [delZ_s4_cutFiber, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Every fibre lies in `W`. -/
private lemma s4w36_fib_sub (z : V) (S : Finset V) {k : ℕ}
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k) (i : Fin k) :
    delZ_s4_cutFiber z S f i ⊆ Finset.univ \ (S ∪ {z}) := by
  intro w hw
  rw [s4w36_mem_fib] at hw
  rw [s4w36_Wmem]
  exact hw.choose

/-- `w` lies in the fibre of its own label. -/
private lemma s4w36_mem_fib_self (z : V) (S : Finset V) {k : ℕ}
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k) (w : V) (h : w ≠ z ∧ w ∉ S) :
    w ∈ delZ_s4_cutFiber z S f (f ⟨w, h⟩) := by
  rw [s4w36_mem_fib]
  exact ⟨h, rfl⟩

/-- A vertex belongs to at most one fibre. -/
private lemma s4w36_fib_eq_of_mem (z : V) (S : Finset V) {k : ℕ}
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k) (i j : Fin k) (w : V)
    (hwi : w ∈ delZ_s4_cutFiber z S f i) (hwj : w ∈ delZ_s4_cutFiber z S f j) :
    i = j := by
  rw [s4w36_mem_fib] at hwi hwj
  obtain ⟨h1, e1⟩ := hwi
  obtain ⟨h2, e2⟩ := hwj
  calc i = f ⟨w, h1⟩ := e1.symm
    _ = f ⟨w, h2⟩ := congrArg f (Subtype.ext rfl)
    _ = j := e2

/-- Every fibre is non-empty (`hf` surjective). -/
private lemma s4w36_fib_nonempty (z : V) (S : Finset V) {k : ℕ}
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k) (hf : Function.Surjective f) (i : Fin k) :
    (delZ_s4_cutFiber z S f i).Nonempty := by
  obtain ⟨w, hw⟩ := hf i
  exact ⟨w.1, (s4w36_mem_fib z S f i w.1).mpr ⟨w.2, hw⟩⟩

/-- `(S ∪ {z}).card = S.card + 1`. -/
private lemma s4w36_Tcard (z : V) (S : Finset V) (hzS : z ∉ S) :
    (S ∪ {z}).card = S.card + 1 := by
  rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hzS),
    Finset.card_singleton]

/-- `|W| = 12 − |S|` for `n = 13`. -/
private lemma s4w36_Wcard (z : V) (S : Finset V) (hzS : z ∉ S) (hr : Fintype.card V = 13) :
    (Finset.univ \ (S ∪ {z}) : Finset V).card = 12 - S.card := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hr,
    s4w36_Tcard z S hzS]
  omega

/-- The neighbourhood of a fibre vertex is contained in the fibre plus `T = S ∪ {z}`. -/
private lemma s4w36_neighbor_sub (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (S : Finset V) {k : ℕ}
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (i : Fin k) {w : V} (hw : w ∈ delZ_s4_cutFiber z S f i) :
    G.neighborFinset w ⊆ delZ_s4_cutFiber z S f i ∪ (S ∪ {z}) := by
  intro x hx
  have hadj : G.Adj w x := (G.mem_neighborFinset w x).mp hx
  rcases delZ_s4_cutFiber_closed G z S f hno i w hw x hadj with h | h | h
  · exact Finset.mem_union_left _ h
  · exact Finset.mem_union_right _ (Finset.mem_union_left _ h)
  · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))

/-- Double counting: `Σ_{t ∈ T} |N(t) ∩ W| = Σ_{w ∈ W} |N(w) ∩ T|`. -/
private lemma s4w36_sum_double (G : SimpleGraph V) [DecidableRel G.Adj]
    (T W : Finset V) :
    ∑ t ∈ T, (G.neighborFinset t ∩ W).card = ∑ w ∈ W, (G.neighborFinset w ∩ T).card := by
  classical
  have h1 : ∀ (t : V) (A : Finset V), (G.neighborFinset t ∩ A).card
      = ∑ w ∈ A, if G.Adj t w then 1 else 0 := by
    intro t A
    have h : G.neighborFinset t ∩ A = A.filter (fun w => G.Adj t w) := by
      ext w
      constructor
      · intro hw
        exact Finset.mem_filter.mpr
          ⟨(Finset.mem_inter.mp hw).2, (G.mem_neighborFinset t w).mp (Finset.mem_inter.mp hw).1⟩
      · intro hw
        exact Finset.mem_inter.mpr
          ⟨(G.mem_neighborFinset t w).mpr (Finset.mem_filter.mp hw).2, (Finset.mem_filter.mp hw).1⟩
    rw [h, Finset.card_filter]
  calc ∑ t ∈ T, (G.neighborFinset t ∩ W).card
      = ∑ t ∈ T, ∑ w ∈ W, if G.Adj t w then 1 else 0 :=
        Finset.sum_congr rfl (fun t _ => h1 t W)
    _ = ∑ w ∈ W, ∑ t ∈ T, if G.Adj t w then 1 else 0 := Finset.sum_comm
    _ = ∑ w ∈ W, (G.neighborFinset w ∩ T).card := by
        refine Finset.sum_congr rfl (fun w _ => ?_)
        rw [h1 w T]
        exact Finset.sum_congr rfl (fun t _ => by simp [G.adj_comm])

/-- A vertex of a **singleton** fibre has `N(u) ⊆ T = S ∪ {z}`. -/
private lemma s4w36_singleton_neighbor_sub (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (S : Finset V) {k : ℕ}
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (i : Fin k) {u : V} (hfu : delZ_s4_cutFiber z S f i = {u}) :
    G.neighborFinset u ⊆ S ∪ {z} := by
  intro x hx
  have hu : u ∈ delZ_s4_cutFiber z S f i := by rw [hfu]; exact Finset.mem_singleton_self u
  have hsub := s4w36_neighbor_sub G z S f hno i hu
  rcases Finset.mem_union.mp (hsub hx) with h | h
  · exfalso
    rw [hfu] at h
    have hxu : x = u := Finset.mem_singleton.mp h
    rw [hxu] at hx
    exact G.loopless.irrefl u ((G.mem_neighborFinset u u).mp hx)
  · exact h

/-- A singleton-fibre vertex `u` lies in `W`. -/
private lemma s4w36_singleton_mem_W (z : V) (S : Finset V) {k : ℕ}
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k)
    (i : Fin k) {u : V} (hfu : delZ_s4_cutFiber z S f i = {u}) :
    u ∈ Finset.univ \ (S ∪ {z}) := by
  have hu : u ∈ delZ_s4_cutFiber z S f i := by rw [hfu]; exact Finset.mem_singleton_self u
  exact s4w36_fib_sub z S f i hu

/-- A singleton-fibre vertex has `|N(u) ∩ T| = deg u`. -/
private lemma s4w36_singleton_deg_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (S : Finset V) {k : ℕ}
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (i : Fin k) {u : V} (hfu : delZ_s4_cutFiber z S f i = {u}) :
    (G.neighborFinset u ∩ (S ∪ {z})).card = G.degree u := by
  have hsub := s4w36_singleton_neighbor_sub G z S f hno i hfu
  have heq : G.neighborFinset u ∩ (S ∪ {z}) = G.neighborFinset u :=
    Finset.inter_eq_left.mpr hsub
  rw [heq, G.card_neighborFinset_eq_degree]

/-! ### 1. Fibre-size structure for `n = 13` -/

/-- A helper: if `Σ a_i = 1` (over a finite type) then exactly one `a_i = 1`, all others `0`. -/
private lemma s4w36_one_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℕ)
    (h : ∑ i, a i = 1) :
    ∃ i0, a i0 = 1 ∧ ∀ i : ι, i ≠ i0 → a i = 0 := by
  classical
  have hne : ∃ i, a i ≠ 0 := by
    by_contra hc
    push_neg at hc
    have h0 : ∑ i, a i = 0 := Finset.sum_eq_zero (fun i _ => hc i)
    omega
  obtain ⟨i0, hi0⟩ := hne
  have hsplit : a i0 + ∑ i ∈ (Finset.univ : Finset ι).erase i0, a i = ∑ i, a i :=
    Finset.add_sum_erase Finset.univ a (Finset.mem_univ i0)
  have hrest : ∑ i ∈ (Finset.univ : Finset ι).erase i0, a i = 0 := by omega
  refine ⟨i0, by omega, fun i hi => ?_⟩
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => Nat.zero_le (a x))).mp hrest i
    (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)

/-- **`n = 13, |S| = 5`: the six fibres have sizes `(2,1,1,1,1,1)`.** -/
theorem s4w36_k5_fibre_structure (z : V) (S : Finset V) (hzS : z ∉ S) (hS5 : S.card = 5)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f) (hr : Fintype.card V = 13) :
    ∃ i0 : Fin (S.card + 1), (delZ_s4_cutFiber z S f i0).card = 2 ∧
      ∀ i : Fin (S.card + 1), i ≠ i0 → (delZ_s4_cutFiber z S f i).card = 1 := by
  classical
  have hidx : Fintype.card (Fin (S.card + 1)) = 6 := by rw [Fintype.card_fin]; omega
  have hsum : ∑ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card = 7 := by
    rw [delZ_s4_cutFiber_sum_card z S f hzS, hr]
    omega
  have hpos : ∀ i : Fin (S.card + 1), 1 ≤ (delZ_s4_cutFiber z S f i).card :=
    fun i => Finset.card_pos.mpr (delZ_s4_cutFiber_nonempty z S f hf i)
  have hsum' : ∑ i : Fin (S.card + 1), ((delZ_s4_cutFiber z S f i).card - 1) = 1 := by
    have hsplit : ∑ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card
        = ∑ i : Fin (S.card + 1), ((delZ_s4_cutFiber z S f i).card - 1)
          + ∑ _i : Fin (S.card + 1), (1 : ℕ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have := hpos i
      omega
    have h6 : ∑ _i : Fin (S.card + 1), (1 : ℕ) = 6 := by
      rw [Finset.sum_const, Finset.card_univ, hidx]
      simp
    rw [h6] at hsplit
    omega
  obtain ⟨i0, hi0, hzero⟩ := s4w36_one_eq_one
    (fun i : Fin (S.card + 1) => (delZ_s4_cutFiber z S f i).card - 1) hsum'
  refine ⟨i0, ?_, ?_⟩
  · have := hpos i0; omega
  · intro i hi
    have h1 := hzero i hi
    have h2 := hpos i
    omega

/-- **`n = 13, |S| = 4`: at least two singleton fibres** (fibre sizes sum to `8` over `5`). -/
theorem s4w36_k4_two_singletons (z : V) (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f) (hr : Fintype.card V = 13) :
    ∃ i j : Fin (S.card + 1), i ≠ j ∧
      (delZ_s4_cutFiber z S f i).card = 1 ∧ (delZ_s4_cutFiber z S f j).card = 1 := by
  classical
  have hidx : Fintype.card (Fin (S.card + 1)) = 5 := by rw [Fintype.card_fin]; omega
  have hsum : ∑ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card = 8 := by
    rw [delZ_s4_cutFiber_sum_card z S f hzS, hr]
    omega
  have hpos : ∀ i : Fin (S.card + 1), 1 ≤ (delZ_s4_cutFiber z S f i).card :=
    fun i => Finset.card_pos.mpr (delZ_s4_cutFiber_nonempty z S f hf i)
  have hsum' : ∑ i : Fin (S.card + 1), ((delZ_s4_cutFiber z S f i).card - 1) = 3 := by
    have hsplit : ∑ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card
        = ∑ i : Fin (S.card + 1), ((delZ_s4_cutFiber z S f i).card - 1)
          + ∑ _i : Fin (S.card + 1), (1 : ℕ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have := hpos i
      omega
    have h5 : ∑ _i : Fin (S.card + 1), (1 : ℕ) = 5 := by
      rw [Finset.sum_const, Finset.card_univ, hidx]
      simp
    rw [h5] at hsplit
    omega
  by_contra hcon
  push_neg at hcon
  have hge4 : 4 ≤ ∑ i : Fin (S.card + 1), ((delZ_s4_cutFiber z S f i).card - 1) := by
    by_cases h0 : ∃ i0, (delZ_s4_cutFiber z S f i0).card = 1
    · obtain ⟨i0, hi0⟩ := h0
      have hle : ∀ i ∈ (Finset.univ : Finset (Fin (S.card + 1))).erase i0,
          1 ≤ ((delZ_s4_cutFiber z S f i).card - 1) := by
        intro i hi
        have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
        have hne1 : (delZ_s4_cutFiber z S f i).card ≠ 1 := by
          intro h1
          exact hcon i0 i (Ne.symm hne) hi0 h1
        have hp := hpos i
        omega
      have hge : ((Finset.univ : Finset (Fin (S.card + 1))).erase i0).card
          ≤ ∑ i ∈ (Finset.univ : Finset (Fin (S.card + 1))).erase i0,
              ((delZ_s4_cutFiber z S f i).card - 1) := by
        calc ((Finset.univ : Finset (Fin (S.card + 1))).erase i0).card
            = ∑ _i ∈ (Finset.univ : Finset (Fin (S.card + 1))).erase i0, (1 : ℕ) := by
              rw [Finset.sum_const, smul_eq_mul, mul_one]
          _ ≤ _ := Finset.sum_le_sum hle
      have hcard_erase : ((Finset.univ : Finset (Fin (S.card + 1))).erase i0).card = 4 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hidx]
      have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin (S.card + 1)))
        (fun i => (delZ_s4_cutFiber z S f i).card - 1) (Finset.mem_univ i0)
      have h0' : (delZ_s4_cutFiber z S f i0).card - 1 = 0 := by omega
      omega
    · push_neg at h0
      have hle : ∀ i : Fin (S.card + 1), 1 ≤ ((delZ_s4_cutFiber z S f i).card - 1) := by
        intro i
        have hp := hpos i
        have := h0 i
        omega
      have h1 : ∑ _i : Fin (S.card + 1), (1 : ℕ) = 5 := by
        rw [Finset.sum_const, Finset.card_univ, hidx]; simp
      have h2 : ∑ _i : Fin (S.card + 1), (1 : ℕ)
          ≤ ∑ i : Fin (S.card + 1), ((delZ_s4_cutFiber z S f i).card - 1) :=
        Finset.sum_le_sum (fun i _ => hle i)
      omega
  omega

/-! ### 2. The `W`-centred star formula (singleton-fibre centre) -/

/-- Triple `biUnion` of closed neighbourhoods. -/
private lemma s4w36_biUnion_triple (G : SimpleGraph V) [DecidableRel G.Adj] (u v w : V) :
    ((insert u (insert v ({w} : Finset V))).biUnion (fun x => closedN G x))
      = closedN G u ∪ closedN G v ∪ closedN G w := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
  constructor
  · rintro ⟨y, hy, hx⟩
    rcases hy with rfl | rfl | rfl
    · exact Or.inl (Or.inl hx)
    · exact Or.inl (Or.inr hx)
    · exact Or.inr hx
  · intro hx
    rcases hx with (h | h) | h
    · exact ⟨u, Or.inl rfl, h⟩
    · exact ⟨v, Or.inr (Or.inl rfl), h⟩
    · exact ⟨w, Or.inr (Or.inr rfl), h⟩

/-- **`W`-centred star split**: for a singleton fibre `{u}` and two distinct `t, t' ∈ T`
adjacent to `u`, the closed-neighbourhood union of `{u,t,t'}` is the union of its `T`-part
and its `W`-part. -/
private lemma s4w36_Wstar_split (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (S : Finset V) {k : ℕ}
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (i : Fin k) {u : V} (hfu : delZ_s4_cutFiber z S f i = {u})
    (t t' : V) (htT : t ∈ S ∪ {z}) (ht'T : t' ∈ S ∪ {z})
    (hut : G.Adj u t) (hut' : G.Adj u t') :
    ((insert u (insert t ({t'} : Finset V))).biUnion (fun x => closedN G x))
      = ((G.neighborFinset u ∩ (S ∪ {z})) ∪ (G.neighborFinset t ∩ (S ∪ {z}))
          ∪ (G.neighborFinset t' ∩ (S ∪ {z})))
        ∪ ((G.neighborFinset t ∩ (Finset.univ \ (S ∪ {z})))
            ∪ (G.neighborFinset t' ∩ (Finset.univ \ (S ∪ {z})))) := by
  classical
  have huW := s4w36_singleton_mem_W z S f i hfu
  have hNuT := s4w36_singleton_neighbor_sub G z S f hno i hfu
  rw [s4w36_biUnion_triple G u t t']
  apply Finset.Subset.antisymm
  · intro x hx
    simp only [closedN, Finset.mem_insert, Finset.mem_union] at hx
    rcases hx with ((h1 | hx) | (h1 | hx)) | (h1 | hx)
    · -- x = u
      rw [h1]
      refine Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset t u).mpr hut.symm, huW⟩))
    · -- x ∈ N(u) ⊆ T
      have hxT : x ∈ S ∪ {z} := hNuT hx
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_inter.mpr ⟨hx, hxT⟩)))
    · -- x = t
      rw [h1]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u t).mpr hut, htT⟩)))
    · -- x ∈ N(t)
      by_cases hxT : x ∈ S ∪ {z}
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨hx, hxT⟩)))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_inter.mpr ⟨hx, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxT⟩⟩))
    · -- x = t'
      rw [h1]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u t').mpr hut', ht'T⟩)))
    · -- x ∈ N(t')
      by_cases hxT : x ∈ S ∪ {z}
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨hx, hxT⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨hx, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxT⟩⟩))
  · intro x hx
    rw [Finset.mem_union] at hx
    rcases hx with hxT | hxW
    · rw [Finset.mem_union, Finset.mem_union] at hxT
      rcases hxT with (h | h) | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_insert.mpr (Or.inr (Finset.mem_inter.mp h).1)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_insert.mpr (Or.inr (Finset.mem_inter.mp h).1)))
      · exact Finset.mem_union_right _
          (Finset.mem_insert.mpr (Or.inr (Finset.mem_inter.mp h).1))
    · rw [Finset.mem_union] at hxW
      rcases hxW with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_insert.mpr (Or.inr (Finset.mem_inter.mp h).1)))
      · exact Finset.mem_union_right _
          (Finset.mem_insert.mpr (Or.inr (Finset.mem_inter.mp h).1))

/-- **`W`-centred star bound** (under `S4W19NoStar3`). -/
private lemma s4w36_Wstar_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (S : Finset V) {k : ℕ}
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hno3 : S4W19NoStar3 G)
    (i : Fin k) {u : V} (hfu : delZ_s4_cutFiber z S f i = {u})
    (t t' : V) (htT : t ∈ S ∪ {z}) (ht'T : t' ∈ S ∪ {z}) (hne : t ≠ t')
    (hut : G.Adj u t) (hut' : G.Adj u t') :
    ((G.neighborFinset u ∩ (S ∪ {z})) ∪ (G.neighborFinset t ∩ (S ∪ {z}))
        ∪ (G.neighborFinset t' ∩ (S ∪ {z}))).card
      + ((G.neighborFinset t ∩ (Finset.univ \ (S ∪ {z})))
          ∪ (G.neighborFinset t' ∩ (Finset.univ \ (S ∪ {z})))).card ≤ 10 := by
  classical
  have hle := s4w19_noStar3_union_le G hno3 hut hut' hne
  have hsplit := s4w36_Wstar_split G z S f hno i hfu t t' htT ht'T hut hut'
  have hdisj : Disjoint
      ((G.neighborFinset u ∩ (S ∪ {z})) ∪ (G.neighborFinset t ∩ (S ∪ {z}))
        ∪ (G.neighborFinset t' ∩ (S ∪ {z})))
      ((G.neighborFinset t ∩ (Finset.univ \ (S ∪ {z})))
        ∪ (G.neighborFinset t' ∩ (Finset.univ \ (S ∪ {z})))) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    have h1 : x ∈ S ∪ {z} := by
      rcases Finset.mem_union.mp hx with h | h
      · rcases Finset.mem_union.mp h with h1 | h1
        · exact (Finset.mem_inter.mp h1).2
        · exact (Finset.mem_inter.mp h1).2
      · exact (Finset.mem_inter.mp h).2
    have h2 : x ∈ Finset.univ \ (S ∪ {z}) := by
      rcases Finset.mem_union.mp hx' with h | h
      · exact (Finset.mem_inter.mp h).2
      · exact (Finset.mem_inter.mp h).2
    exact (Finset.mem_sdiff.mp h2).2 h1
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [← s4w36_biUnion_triple G u t t'] at hle
  rw [hsplit, hcard] at hle
  exact hle

/-! ### 3. `n = 13`, `|S| = 5`: `d_t ≤ 5` -/

/-- **`n = 13, |S| = 5`: every `t ∈ T` has at most 5 `W`-neighbours.**

If `d_t ≥ 6`, then `t` has `≥ 4` singleton-fibre neighbours; pick one `u`.  For every
`t' ∈ N(u) ∩ T`, `t' ≠ t`, the `W`-centred star bound at `u` gives `|A_t ∪ A_{t'}| ≤ 6`
(because `|N_T(u) ∪ N_T(t) ∪ N_T(t')| ≥ |N_T(u)| ≥ 4`).  As `|A_t| ≥ 6` and `|W| = 7`, some
`w₀ ∈ W \ A_t` is missed by every `A_{t'}` (`t' ∈ N(u) ∩ T`), hence `w₀` has no `T`-neighbour
in `N(u) ∩ T`: `|N(w₀) ∩ T| ≤ 6 − 4 = 2`, contradicting `|N(w₀) ∩ T| ≥ 4` (singleton fibre)
or `≥ 3` (double fibre). -/
theorem s4w36_k5_d_le5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S) (hS5 : S.card = 5)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hr : Fintype.card V = 13) (hno3 : S4W19NoStar3 G) :
    ∀ t ∈ S ∪ {z},
      (G.neighborFinset t ∩ (Finset.univ \ (S ∪ {z}))).card ≤ 5 := by
  classical
  obtain ⟨i0, hi0card, hi0other⟩ := s4w36_k5_fibre_structure z S hzS hS5 f hf hr
  have hTcard : (S ∪ {z}).card = 6 := by rw [s4w36_Tcard z S hzS, hS5]
  have hWcard : (Finset.univ \ (S ∪ {z}) : Finset V).card = 7 := by
    rw [s4w36_Wcard z S hzS hr, hS5]
  set W : Finset V := Finset.univ \ (S ∪ {z}) with hWdef
  set U : Finset V := W \ delZ_s4_cutFiber z S f i0 with hUdef
  -- every `u ∈ U` is a singleton-fibre vertex
  have hUsing : ∀ u ∈ U, ∃ i : Fin (S.card + 1), i ≠ i0 ∧ delZ_s4_cutFiber z S f i = {u} := by
    intro u hu
    have huW : u ∈ W := (Finset.mem_sdiff.mp hu).1
    have hunot : u ∉ delZ_s4_cutFiber z S f i0 := (Finset.mem_sdiff.mp hu).2
    have hw : u ≠ z ∧ u ∉ S := (s4w36_Wmem z S u).mp huW
    have hmem := s4w36_mem_fib_self z S f u hw
    have hlab : f ⟨u, hw⟩ ≠ i0 := by
      intro h
      rw [h] at hmem
      exact hunot hmem
    refine ⟨f ⟨u, hw⟩, hlab, ?_⟩
    have hcard1 := hi0other (f ⟨u, hw⟩) hlab
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard1
    have huv : u ∈ ({v} : Finset V) := by rw [← hv]; exact hmem
    rw [Finset.mem_singleton] at huv
    rw [hv, huv]
  have hUsing_ge : ∀ u ∈ U, 4 ≤ (G.neighborFinset u ∩ (S ∪ {z})).card := by
    intro u hu
    obtain ⟨i, hi, hfu⟩ := hUsing u hu
    rw [s4w36_singleton_deg_eq G z S f hno i hfu]
    have huW : u ∈ W := (Finset.mem_sdiff.mp hu).1
    exact hrest u ((s4w36_Wmem z S u).mp huW).1
  have hPQ_ge : ∀ p ∈ delZ_s4_cutFiber z S f i0,
      3 ≤ (G.neighborFinset p ∩ (S ∪ {z})).card := by
    intro p hp
    have hpW : p ∈ W := s4w36_fib_sub z S f i0 hp
    have hpz : p ≠ z := ((s4w36_Wmem z S p).mp hpW).1
    have hdeg := hrest p hpz
    have hNsub := s4w36_neighbor_sub G z S f hno i0 hp
    have hsplit : (G.neighborFinset p ∩ (S ∪ {z})).card
        + (G.neighborFinset p ∩ delZ_s4_cutFiber z S f i0).card = G.degree p := by
      have hdisj : Disjoint (G.neighborFinset p ∩ (S ∪ {z}))
          (G.neighborFinset p ∩ delZ_s4_cutFiber z S f i0) := by
        rw [Finset.disjoint_left]
        intro x hx hx'
        have h1 : x ∈ S ∪ {z} := (Finset.mem_inter.mp hx).2
        have h2 : x ∈ delZ_s4_cutFiber z S f i0 := (Finset.mem_inter.mp hx').2
        exact (Finset.mem_sdiff.mp (s4w36_fib_sub z S f i0 h2)).2 h1
      have hunion : (G.neighborFinset p ∩ (S ∪ {z}))
          ∪ (G.neighborFinset p ∩ delZ_s4_cutFiber z S f i0) = G.neighborFinset p := by
        ext x
        constructor
        · intro hx
          rcases Finset.mem_union.mp hx with h | h
          · exact (Finset.mem_inter.mp h).1
          · exact (Finset.mem_inter.mp h).1
        · intro hx
          rcases Finset.mem_union.mp (hNsub hx) with h | h
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, h⟩)
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, h⟩)
      rw [← Finset.card_union_of_disjoint hdisj, hunion, G.card_neighborFinset_eq_degree]
    have hfib2 : (G.neighborFinset p ∩ delZ_s4_cutFiber z S f i0).card ≤ 1 := by
      have hsub : G.neighborFinset p ∩ delZ_s4_cutFiber z S f i0
          ⊆ (delZ_s4_cutFiber z S f i0).erase p := by
        intro x hx
        refine Finset.mem_erase.mpr ⟨?_, (Finset.mem_inter.mp hx).2⟩
        intro hxp
        rw [hxp] at hx
        exact G.loopless.irrefl p ((G.mem_neighborFinset p p).mp (Finset.mem_inter.mp hx).1)
      calc (G.neighborFinset p ∩ delZ_s4_cutFiber z S f i0).card
          ≤ ((delZ_s4_cutFiber z S f i0).erase p).card := Finset.card_le_card hsub
        _ = (delZ_s4_cutFiber z S f i0).card - 1 := Finset.card_erase_of_mem hp
        _ = 1 := by rw [hi0card]
    omega
  -- main argument
  intro t htT
  by_contra hgt
  push_neg at hgt
  set At : Finset V := G.neighborFinset t ∩ W with hAtdef
  have hAtcard : 6 ≤ At.card := by rw [hAtdef]; exact hgt
  have hAt_sub : At ⊆ W := by rw [hAtdef]; exact Finset.inter_subset_right
  -- `At = (At ∩ U) ∪ (At ∩ fib i0)` and `|At ∩ fib i0| ≤ 2`, so `|At ∩ U| ≥ 4`
  have hAtU : 4 ≤ (At ∩ U).card := by
    have hsplit : At = (At ∩ U) ∪ (At ∩ delZ_s4_cutFiber z S f i0) := by
      rw [hAtdef, hUdef]
      ext x
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
      tauto
    have hdisj2 : Disjoint (At ∩ U) (At ∩ delZ_s4_cutFiber z S f i0) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).2).2 (Finset.mem_inter.mp hx').2
    have hle2 : (At ∩ delZ_s4_cutFiber z S f i0).card ≤ 2 := by
      calc (At ∩ delZ_s4_cutFiber z S f i0).card
          ≤ (delZ_s4_cutFiber z S f i0).card := Finset.card_le_card Finset.inter_subset_right
        _ = 2 := hi0card
    have hcard := Finset.card_union_of_disjoint hdisj2
    have := hAtcard
    rw [hsplit, hcard] at this
    omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (At ∩ U).card)
  have huU : u ∈ U := (Finset.mem_inter.mp hu).2
  have huAt : u ∈ At := (Finset.mem_inter.mp hu).1
  have huW : u ∈ W := (Finset.mem_sdiff.mp huU).1
  have hut : G.Adj u t := ((G.mem_neighborFinset t u).mp (Finset.mem_inter.mp huAt).1).symm
  obtain ⟨iu, hiu, hfu⟩ := hUsing u huU
  have hQu : 4 ≤ (G.neighborFinset u ∩ (S ∪ {z})).card := hUsing_ge u huU
  -- the star bound at `u`: for `t' ∈ N(u) ∩ T`, `t' ≠ t`: `|A_t ∪ A_{t'}| ≤ 6`
  have hstar_le : ∀ t' ∈ S ∪ {z}, t' ∈ G.neighborFinset u → t' ≠ t →
      (At ∪ (G.neighborFinset t' ∩ W)).card ≤ 6 := by
    intro t' ht'T ht'u hne
    have hut' : G.Adj u t' := (G.mem_neighborFinset u t').mp ht'u
    have hle := s4w36_Wstar_le G z S f hno hno3 iu hfu t t' htT ht'T hne.symm hut hut'
    have hTge : 4 ≤ ((G.neighborFinset u ∩ (S ∪ {z})) ∪ (G.neighborFinset t ∩ (S ∪ {z}))
        ∪ (G.neighborFinset t' ∩ (S ∪ {z}))).card := by
      have hsub : G.neighborFinset u ∩ (S ∪ {z})
          ⊆ ((G.neighborFinset u ∩ (S ∪ {z})) ∪ (G.neighborFinset t ∩ (S ∪ {z}))
              ∪ (G.neighborFinset t' ∩ (S ∪ {z}))) := by
        intro x hx; exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
      exact le_trans hQu (Finset.card_le_card hsub)
    have hWeq : (G.neighborFinset t ∩ (Finset.univ \ (S ∪ {z})))
        ∪ (G.neighborFinset t' ∩ (Finset.univ \ (S ∪ {z})))
        = At ∪ (G.neighborFinset t' ∩ W) := by
      rw [hAtdef, hWdef]
    rw [hWeq] at hle
    omega
  -- case `W ⊆ At`
  by_cases hfin : W ⊆ At
  · have hAeq : At = W := Finset.Subset.antisymm hAt_sub hfin
    obtain ⟨t', ht', ht'ne⟩ : ∃ t' ∈ G.neighborFinset u ∩ (S ∪ {z}), t' ≠ t := by
      by_contra hc
      push_neg at hc
      have hsub : G.neighborFinset u ∩ (S ∪ {z}) ⊆ {t} := by
        intro x hx
        rw [Finset.mem_singleton]
        exact hc x hx
      have hle := Finset.card_le_card hsub
      rw [Finset.card_singleton] at hle
      omega
    have ht'T : t' ∈ S ∪ {z} := (Finset.mem_inter.mp ht').2
    have hle := hstar_le t' ht'T (Finset.mem_inter.mp ht').1 ht'ne
    have h1 : At ∪ (G.neighborFinset t' ∩ W) = W := by
      rw [hAeq]; exact Finset.union_eq_left.mpr Finset.inter_subset_right
    rw [h1, hWcard] at hle
    omega
  · -- case `W ⊄ At`: pick `w0 ∈ W \ At`
    obtain ⟨w0, hw0⟩ := Finset.not_subset.mp hfin
    have hw0W : w0 ∈ W := hw0.1
    have hw0A : w0 ∉ At := hw0.2
    -- `w0` is not adjacent to any `t' ∈ N(u) ∩ T`
    have hw0_not : ∀ t' ∈ S ∪ {z}, t' ∈ G.neighborFinset u → ¬ G.Adj w0 t' := by
      intro t' ht'T ht'u hw0t'
      have ht't : t' ≠ t := by
        intro h
        rw [h] at hw0t'
        refine hw0A ?_
        rw [hAtdef]
        exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset t w0).mpr hw0t'.symm, hw0W⟩
      have hle := hstar_le t' ht'T ht'u ht't
      have hmem : w0 ∈ At ∪ (G.neighborFinset t' ∩ W) :=
        Finset.mem_union_right _ (Finset.mem_inter.mpr
          ⟨(G.mem_neighborFinset t' w0).mpr hw0t'.symm, hw0W⟩)
      have hcard : 7 ≤ (At ∪ (G.neighborFinset t' ∩ W)).card := by
        have hsub : insert w0 At ⊆ At ∪ (G.neighborFinset t' ∩ W) := by
          intro x hx
          rw [Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · exact hmem
          · exact Finset.mem_union_left _ hx
        have h1 : (insert w0 At).card = At.card + 1 := Finset.card_insert_of_notMem hw0A
        calc (7 : ℕ) = 6 + 1 := by norm_num
          _ ≤ At.card + 1 := by omega
          _ = (insert w0 At).card := h1.symm
          _ ≤ _ := Finset.card_le_card hsub
      omega
    -- `N(w0) ∩ T ⊆ T \ (N(u) ∩ T)`: `|N(w0) ∩ T| ≤ 2`
    have hw0_le : (G.neighborFinset w0 ∩ (S ∪ {z})).card ≤ 2 := by
      have hsub : G.neighborFinset w0 ∩ (S ∪ {z})
          ⊆ (S ∪ {z}) \ (G.neighborFinset u ∩ (S ∪ {z})) := by
        intro x hx
        have hxT : x ∈ S ∪ {z} := (Finset.mem_inter.mp hx).2
        have hadj : G.Adj w0 x := (G.mem_neighborFinset w0 x).mp (Finset.mem_inter.mp hx).1
        rw [Finset.mem_sdiff]
        refine ⟨hxT, fun hmem => hw0_not x (Finset.mem_inter.mp hmem).2
          (Finset.mem_inter.mp hmem).1 hadj⟩
      have hcard : ((S ∪ {z}) \ (G.neighborFinset u ∩ (S ∪ {z}))).card
          = (S ∪ {z}).card - (G.neighborFinset u ∩ (S ∪ {z})).card :=
        Finset.card_sdiff_of_subset Finset.inter_subset_right
      have := Finset.card_le_card hsub
      omega
    -- contradiction: `w0 ∈ W = U ∪ fib i0`
    have hw0fib_or : w0 ∈ delZ_s4_cutFiber z S f i0 ∨ w0 ∈ U := by
      by_cases h : w0 ∈ delZ_s4_cutFiber z S f i0
      · exact Or.inl h
      · exact Or.inr (by rw [hUdef]; exact Finset.mem_sdiff.mpr ⟨hw0W, h⟩)
    rcases hw0fib_or with hf10 | hU0
    · have := hPQ_ge w0 hf10; omega
    · have := hUsing_ge w0 hU0; omega

/-! ### 4. The finite counting gaps and the `n = 13` `hstar3` dispatcher -/

/-- **Cell gap** for `n = 13`, `|S| = k`: the socket hypotheses plus `NoStar3` are
contradictory.  (`k = 5` is `s4w36_k5_gap_of_count` below, conditional on `S4W36K5Count`.) -/
def S4W36Gap (X : Type*) [Fintype X] [DecidableEq X] (k : ℕ) : Prop :=
  ∀ (G : SimpleGraph X) [DecidableRel G.Adj],
    G.Connected → ∀ (z : X), (∀ v : X, v ≠ z → 4 ≤ G.degree v) → G.degree z < 4 →
    ∀ (S : Finset X), z ∉ S → S.card = k →
      (∀ s ∈ S, ∃ w : X, w ≠ z ∧ w ∉ S ∧ G.Adj s w) →
      ∀ (f : {w : X // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : X // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ IsConnectedSet G (S ∪ {z}) → Fintype.card X = 13 →
      S4W19NoStar3 G → False

/-- **The `n = 13, |S| = 5` counting gap** (finite, abstract; CP-SAT verified). -/
def S4W36K5Count (X : Type*) [Fintype X] [DecidableEq X] : Prop :=
  ∀ (T U : Finset X) (p q : X) (Q A : X → Finset X),
    T.card = 6 → U.card = 5 → p ≠ q → Disjoint U T →
    p ∉ U ∪ T → q ∉ U ∪ T →
    (∀ x : X, Q x ⊆ T) →
    (∀ u ∈ U, 4 ≤ (Q u).card) →
    (∀ t ∈ T, A t ⊆ insert p (insert q U)) →
    (∀ u ∈ U, ∀ t ∈ T, u ∈ A t ↔ t ∈ Q u) →
    (∀ u ∈ U, ∀ t ∈ T, t ∈ Q u → ∀ t' ∈ T, t' ∈ Q u → t ≠ t' →
        (Q u ∪ Q t ∪ Q t').card + (A t ∪ A t').card ≤ 10) →
    3 ≤ (T.filter (fun t => p ∈ A t)).card →
    (T.filter (fun t => q ∈ A t)).card ≤ 2

/-- **`n = 13, |S| = 5`: the cell gap follows from the folding gap `S4W36K5Count`.** -/
theorem s4w36_k5_gap_of_count (hG5 : S4W36K5Count V) : S4W36Gap V 5 := by
  classical
  intro G _ hConn z hrest hdz S hzS hS5 hfib f hf hno hnc hr hno3
  obtain ⟨i0, hi0card, hi0other⟩ := s4w36_k5_fibre_structure z S hzS hS5 f hf hr
  set W : Finset V := Finset.univ \ (S ∪ {z}) with hWdef
  set T : Finset V := S ∪ {z} with hTdef
  set U : Finset V := W \ delZ_s4_cutFiber z S f i0 with hUdef
  have hTcard : T.card = 6 := by rw [hTdef, s4w36_Tcard z S hzS, hS5]
  have hWcard : W.card = 7 := by rw [hWdef, s4w36_Wcard z S hzS hr, hS5]
  have hUcard : U.card = 5 := by
    rw [hUdef, Finset.card_sdiff_of_subset (s4w36_fib_sub z S f i0), hWcard, hi0card]
  obtain ⟨p, q, hpq, hpqeq⟩ := Finset.card_eq_two.mp hi0card
  have hpF : p ∈ delZ_s4_cutFiber z S f i0 := by rw [hpqeq]; simp
  have hqF : q ∈ delZ_s4_cutFiber z S f i0 := by rw [hpqeq]; simp
  have hpW : p ∈ W := s4w36_fib_sub z S f i0 hpF
  have hqW : q ∈ W := s4w36_fib_sub z S f i0 hqF
  have hWmem : ∀ x : V, x ∈ W ↔ x ≠ z ∧ x ∉ S := fun x => by
    rw [hWdef]; exact s4w36_Wmem z S x
  -- `W = U ∪ {p, q}`
  have hWU : W = U ∪ {p, q} := by
    have h1 : W ⊆ U ∪ {p, q} := by
      intro x hx
      rw [hUdef, hpqeq]
      rw [Finset.mem_union]
      by_cases h : x ∈ ({p, q} : Finset V)
      · exact Or.inr h
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨hx, h⟩)
    have h2 : U ∪ {p, q} ⊆ W := by
      intro x hx
      rw [Finset.mem_union] at hx
      rcases hx with hx | hx
      · exact (Finset.mem_sdiff.mp hx).1
      · rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hpW
        · exact hqW
    exact Finset.Subset.antisymm h1 h2
  -- every `u ∈ U` is a singleton-fibre vertex
  have hUsing : ∀ u ∈ U, ∃ i : Fin (S.card + 1), i ≠ i0 ∧ delZ_s4_cutFiber z S f i = {u} := by
    intro u hu
    have huW : u ∈ W := (Finset.mem_sdiff.mp hu).1
    have hunot : u ∉ delZ_s4_cutFiber z S f i0 := (Finset.mem_sdiff.mp hu).2
    have hw : u ≠ z ∧ u ∉ S := (hWmem u).mp huW
    have hmem := s4w36_mem_fib_self z S f u hw
    have hlab : f ⟨u, hw⟩ ≠ i0 := by
      intro h
      rw [h] at hmem
      exact hunot hmem
    refine ⟨f ⟨u, hw⟩, hlab, ?_⟩
    have hcard1 := hi0other (f ⟨u, hw⟩) hlab
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard1
    have huv : u ∈ ({v} : Finset V) := by rw [← hv]; exact hmem
    rw [Finset.mem_singleton] at huv
    rw [hv, huv]
  have hU_ge : ∀ u ∈ U, 4 ≤ (G.neighborFinset u ∩ T).card := by
    intro u hu
    obtain ⟨i, hi, hfu⟩ := hUsing u hu
    have h1 := s4w36_singleton_deg_eq G z S f hno i hfu
    have huW : u ∈ W := (Finset.mem_sdiff.mp hu).1
    have hdeg := hrest u ((hWmem u).mp huW).1
    rw [hTdef, h1]
    exact hdeg
  have hPQ_ge : ∀ p0 ∈ delZ_s4_cutFiber z S f i0, 3 ≤ (G.neighborFinset p0 ∩ T).card := by
    intro p0 hp0
    have hp0W : p0 ∈ W := s4w36_fib_sub z S f i0 hp0
    have hp0z : p0 ≠ z := ((hWmem p0).mp hp0W).1
    have hdeg := hrest p0 hp0z
    have hNsub := s4w36_neighbor_sub G z S f hno i0 hp0
    have hsplit : (G.neighborFinset p0 ∩ T).card
        + (G.neighborFinset p0 ∩ delZ_s4_cutFiber z S f i0).card = G.degree p0 := by
      rw [hTdef]
      have hdisj : Disjoint (G.neighborFinset p0 ∩ (S ∪ {z}))
          (G.neighborFinset p0 ∩ delZ_s4_cutFiber z S f i0) := by
        rw [Finset.disjoint_left]
        intro x hx hx'
        exact (Finset.mem_sdiff.mp (s4w36_fib_sub z S f i0
          (Finset.mem_inter.mp hx').2)).2 (Finset.mem_inter.mp hx).2
      have hunion : (G.neighborFinset p0 ∩ (S ∪ {z}))
          ∪ (G.neighborFinset p0 ∩ delZ_s4_cutFiber z S f i0) = G.neighborFinset p0 := by
        ext x
        constructor
        · intro hx
          rcases Finset.mem_union.mp hx with h | h
          · exact (Finset.mem_inter.mp h).1
          · exact (Finset.mem_inter.mp h).1
        · intro hx
          rcases Finset.mem_union.mp (hNsub hx) with h | h
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, h⟩)
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, h⟩)
      rw [← Finset.card_union_of_disjoint hdisj, hunion, G.card_neighborFinset_eq_degree]
    have hfib2 : (G.neighborFinset p0 ∩ delZ_s4_cutFiber z S f i0).card ≤ 1 := by
      have hsub : G.neighborFinset p0 ∩ delZ_s4_cutFiber z S f i0
          ⊆ (delZ_s4_cutFiber z S f i0).erase p0 := by
        intro x hx
        refine Finset.mem_erase.mpr ⟨?_, (Finset.mem_inter.mp hx).2⟩
        intro hxp
        rw [hxp] at hx
        exact G.loopless.irrefl p0
          ((G.mem_neighborFinset p0 p0).mp (Finset.mem_inter.mp hx).1)
      calc (G.neighborFinset p0 ∩ delZ_s4_cutFiber z S f i0).card
          ≤ ((delZ_s4_cutFiber z S f i0).erase p0).card := Finset.card_le_card hsub
        _ = (delZ_s4_cutFiber z S f i0).card - 1 := Finset.card_erase_of_mem hp0
        _ = 1 := by rw [hi0card]
    omega
  -- apply the folding gap
  have hcount := hG5 T U p q
    (fun x : V => G.neighborFinset x ∩ T)
    (fun t : V => G.neighborFinset t ∩ W)
    hTcard hUcard hpq
    (by
      rw [Finset.disjoint_left]
      intro x hx hxT
      exact (Finset.mem_sdiff.mp ((Finset.mem_sdiff.mp hx).1)).2 hxT)
    (by
      rw [Finset.mem_union]
      rintro (h | h)
      · exact (Finset.mem_sdiff.mp h).2 hpF
      · exact (Finset.mem_sdiff.mp hpW).2 h)
    (by
      rw [Finset.mem_union]
      rintro (h | h)
      · exact (Finset.mem_sdiff.mp h).2 hqF
      · exact (Finset.mem_sdiff.mp hqW).2 h)
    (fun x => Finset.inter_subset_right)
    hU_ge
    (by
      intro t ht
      have hsub : W ⊆ insert p (insert q U) := by
        rw [hWU]
        intro x hx
        rw [Finset.mem_union] at hx
        rcases hx with hx | hx
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr hx)))
        · rw [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert_self _ _))
      exact Finset.inter_subset_right.trans hsub)
    (by
      intro u hu t ht
      constructor
      · intro hmem
        have h1 : u ∈ G.neighborFinset t := (Finset.mem_inter.mp hmem).1
        exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u t).mpr
          ((G.mem_neighborFinset t u).mp h1).symm, ht⟩
      · intro hmem
        have h1 : t ∈ G.neighborFinset u := (Finset.mem_inter.mp hmem).1
        have huW : u ∈ W := (Finset.mem_sdiff.mp hu).1
        exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset t u).mpr
          ((G.mem_neighborFinset u t).mp h1).symm, huW⟩)
    (by
      intro u hu t ht htu t' ht' ht'u hne
      obtain ⟨i, hi, hfu⟩ := hUsing u hu
      have hut : G.Adj u t := (G.mem_neighborFinset u t).mp (Finset.mem_inter.mp htu).1
      have hut' : G.Adj u t' := (G.mem_neighborFinset u t').mp (Finset.mem_inter.mp ht'u).1
      have htT : t ∈ S ∪ {z} := by rw [hTdef] at ht; exact ht
      have ht'T : t' ∈ S ∪ {z} := by rw [hTdef] at ht'; exact ht'
      have hle := s4w36_Wstar_le G z S f hno hno3 i hfu t t' htT ht'T hne hut hut'
      rw [hTdef, hWdef]
      exact hle)
    (by
      have h3 := hPQ_ge p hpF
      have hfil : T.filter (fun t => p ∈ G.neighborFinset t ∩ W)
          = G.neighborFinset p ∩ T := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_inter]
        constructor
        · rintro ⟨hxT, hx, _⟩
          exact ⟨(G.mem_neighborFinset p x).mpr ((G.mem_neighborFinset x p).mp hx).symm, hxT⟩
        · rintro ⟨hxp, hxT⟩
          exact ⟨hxT, (G.mem_neighborFinset x p).mpr
            ((G.mem_neighborFinset p x).mp hxp).symm, hpW⟩
      rw [hfil]
      exact h3)
  have h3q := hPQ_ge q hqF
  have hfilq : T.filter (fun t => q ∈ G.neighborFinset t ∩ W)
      = G.neighborFinset q ∩ T := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_inter]
    constructor
    · rintro ⟨hxT, hx, _⟩
      exact ⟨(G.mem_neighborFinset q x).mpr ((G.mem_neighborFinset x q).mp hx).symm, hxT⟩
    · rintro ⟨hxq, hxT⟩
      exact ⟨hxT, (G.mem_neighborFinset x q).mpr
        ((G.mem_neighborFinset q x).mp hxq).symm, hqW⟩
  rw [hfilq] at hcount
  omega

/-- **`n = 13` `hstar3`, conditional on the three cell gaps `S4W36Gap k`.** -/
theorem s4w36_hstar3_n13_of (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4)
    (hg3 : S4W36Gap V 3) (hg4 : S4W36Gap V 4) (hg5 : S4W36Gap V 5) :
    ∀ (S : Finset V), z ∉ S → 3 ≤ S.card →
      (∀ s ∈ S, ∃ w : V, w ≠ z ∧ w ∉ S ∧ G.Adj s w) →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ IsConnectedSet G (S ∪ {z}) → Fintype.card V = 13 →
      ∃ (u v w : V), G.Adj u v ∧ G.Adj u w ∧ v ≠ w ∧
        11 ≤ ((insert u (insert v ({w} : Finset V))).biUnion (fun x => closedN G x)).card := by
  intro S hzS hS3 hfib f hf hno hnc hr
  have hS5 : S.card ≤ 5 := by
    have h1 : ∑ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card
        = Fintype.card V - 1 - S.card := delZ_s4_cutFiber_sum_card z S f hzS
    have h2 : S.card + 1 ≤ ∑ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card :=
      calc S.card + 1 = ∑ _i : Fin (S.card + 1), (1 : ℕ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
            simp
        _ ≤ ∑ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card :=
            Finset.sum_le_sum (fun i _ =>
              Finset.card_pos.mpr (delZ_s4_cutFiber_nonempty z S f hf i))
    omega
  by_contra hcon
  have hno3 : S4W19NoStar3 G := by
    intro u v w huv huw hvw
    by_contra hle
    exact hcon ⟨u, v, w, huv, huw, hvw, by omega⟩
  rcases (by omega : S.card = 3 ∨ S.card = 4 ∨ S.card = 5) with h | h | h
  · exact hg3 G hConn z hrest hdz S hzS h hfib f hf hno hnc hr hno3
  · exact hg4 G hConn z hrest hdz S hzS h hfib f hf hno hnc hr hno3
  · exact hg5 G hConn z hrest hdz S hzS h hfib f hf hno hnc hr hno3

-- audits
#print axioms WOWII190.s4w36_k5_fibre_structure
#print axioms WOWII190.s4w36_k4_two_singletons
#print axioms WOWII190.s4w36_k5_d_le5
#print axioms WOWII190.s4w36_k5_gap_of_count
#print axioms WOWII190.s4w36_hstar3_n13_of

end WOWII190
