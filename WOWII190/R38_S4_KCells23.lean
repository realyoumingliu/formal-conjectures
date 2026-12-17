import WOWII190.R38_S4_KCells22

/-!
# `R38_S4_KCells23.lean` — `s = 4`, `k >= 3`, `hTdisc`: reusable `n = 12`, `k = 4` cell layer

Session 7 (R38, s = 4, window `11 <= n <= 16`).  Target: the `n = 12` `hstar3` block, reduced by
the CP-SAT evidence of Milestone 21 to the purely local `|S| = 4` cell.

This file collects **machine-checked reusable lemmas** for the `n = 12`, `|S| = 4` cell:

1. `s4w23_n12_k4_pattern` — fibre partition classification at `n = 12`, `|S| = 4`:
   either one fibre of size `3` and four singletons, or two fibres of size `2` and three
   singletons (i.e. the multisets `(3,1,1,1,1)` / `(2,2,1,1,1)`).
2. `s4w23_singleton_miss_le1` — a vertex of a singleton fibre misses at most **one** `T`-vertex
   (`|T \ N(v)| <= 1`), where `T = S u {z}`.
3. `s4w23_d_le6_of_two_singletons` — under `S4W19NoStar3`, any `s in S` with **two**
   singleton-fibre neighbours in distinct fibres satisfies `|N_W(s)| <= 6`.
4. `s4w23_d_sum_ge` — degree counting: `19 <= sum_{s in S} |N_W(s)|` at `n = 12`, `|S| = 4`.

No `sorry`, no `native_decide`, no new axioms.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### 0. Helper: extracting membership facts from `delZ_s4_cutFiber` -/

private lemma s4w23_fib_mem {z : V} {S : Finset V} {k : ℕ}
    {f : {w : V // w ≠ z ∧ w ∉ S} → Fin k} {i : Fin k} {v : V}
    (hv : v ∈ delZ_s4_cutFiber z S f i) :
    ∃ h : v ≠ z ∧ v ∉ S, f ⟨v, h.1, h.2⟩ = i := by
  simp only [delZ_s4_cutFiber, Finset.mem_filter] at hv
  exact hv.2

/-! ### 1. `n = 12`, `|S| = 4`: fibre-partition pattern `(3,1,1,1,1)` or `(2,2,1,1,1)` -/

private lemma s4w23_pattern_fin {m : ℕ} (hm : m = 5) (g : Fin m → ℕ)
    (h1 : ∀ i, 1 ≤ g i) (h3 : ∀ i, g i ≤ 3) (hsum : ∑ i, g i = 7) :
    (∃ i : Fin m, g i = 3 ∧ ∀ j : Fin m, j ≠ i → g j = 1)
    ∨ (∃ i i' : Fin m, i ≠ i' ∧ g i = 2 ∧ g i' = 2 ∧
        ∀ j : Fin m, j ≠ i → j ≠ i' → g j = 1) := by
  classical
  set B : Finset (Fin m) := Finset.univ.filter (fun i => g i ≠ 1) with hB
  have hB2 : ∀ i ∈ B, 2 ≤ g i := by
    intro i hi
    rw [hB, Finset.mem_filter] at hi
    have := h1 i
    omega
  have hB3 : ∀ i ∈ B, g i ≤ 3 := by
    intro i hi
    rw [hB, Finset.mem_filter] at hi
    exact h3 i
  -- `sum over B of (g i - 1) = 2`
  have htotal : ∑ i : Fin m, (g i - 1) = 2 := by
    have hstep : ∑ i : Fin m, (g i - 1) + ∑ _i : Fin m, (1 : ℕ) = ∑ i : Fin m, g i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have := h1 i
      omega
    have hone : ∑ _i : Fin m, (1 : ℕ) = m := by simp
    have hstep2 : (∑ i : Fin m, (g i - 1)) + m = 7 := by
      rw [hone] at hstep
      exact hstep.trans hsum
    omega
  have hBsum : ∑ i ∈ B, (g i - 1) = 2 := by
    rw [← htotal]
    refine Finset.sum_subset (Finset.subset_univ B) ?_
    intro i _ hiB
    rw [hB, Finset.mem_filter] at hiB
    have : g i = 1 := by
      by_contra h
      exact hiB ⟨Finset.mem_univ i, h⟩
    omega
  have hBne : B.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h] at hBsum
    simp at hBsum
  have hBpos : 1 ≤ B.card := Finset.card_pos.mpr hBne
  have hBle : B.card ≤ 2 := by
    have hcard1 : B.card = ∑ _i ∈ B, (1 : ℕ) := by
      rw [Finset.sum_const, smul_eq_mul, mul_one]
    have hle : ∑ _i ∈ B, (1 : ℕ) ≤ ∑ i ∈ B, (g i - 1) := by
      refine Finset.sum_le_sum (fun i hi => ?_)
      have := hB2 i hi
      omega
    omega
  rcases (show B.card = 1 ∨ B.card = 2 by omega) with hc | hc
  · obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hc
    refine Or.inl ⟨i0, ?_, ?_⟩
    · have : ∑ i ∈ B, (g i - 1) = g i0 - 1 := by
        rw [hi0, Finset.sum_singleton]
      have h2 := hB2 i0 (by rw [hi0]; exact Finset.mem_singleton_self i0)
      have h3' := hB3 i0 (by rw [hi0]; exact Finset.mem_singleton_self i0)
      omega
    · intro j hj
      by_contra hjne
      have hjB : j ∈ B := by
        rw [hB, Finset.mem_filter]
        exact ⟨Finset.mem_univ j, hjne⟩
      rw [hi0, Finset.mem_singleton] at hjB
      exact hj hjB
  · obtain ⟨i, i', hii, hBeq⟩ := Finset.card_eq_two.mp hc
    refine Or.inr ⟨i, i', hii, ?_, ?_, ?_⟩
    · have hiB : i ∈ B := by rw [hBeq]; simp
      have hiB' : i' ∈ B := by rw [hBeq]; simp
      have hsumB : ∑ k ∈ B, (g k - 1) = (g i - 1) + (g i' - 1) := by
        rw [hBeq, Finset.sum_pair hii]
      have h2i := hB2 i hiB
      have h2i' := hB2 i' hiB'
      omega
    · have hiB : i ∈ B := by rw [hBeq]; simp
      have hiB' : i' ∈ B := by rw [hBeq]; simp
      have hsumB : ∑ k ∈ B, (g k - 1) = (g i - 1) + (g i' - 1) := by
        rw [hBeq, Finset.sum_pair hii]
      have h2i := hB2 i hiB
      have h2i' := hB2 i' hiB'
      omega
    · intro j hj hj'
      by_contra hjne
      have hjB : j ∈ B := by
        rw [hB, Finset.mem_filter]
        exact ⟨Finset.mem_univ j, hjne⟩
      rw [hBeq, Finset.mem_insert, Finset.mem_singleton] at hjB
      rcases hjB with h | h
      · exact hj h
      · exact hj' h

/-- **`n = 12`, `|S| = 4` fibre partition classification.**  The `5` fibres are either
`(3,1,1,1,1)` or `(2,2,1,1,1)`. -/
theorem s4w23_n12_k4_pattern (z : V) (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f) (hr : Fintype.card V = 12) :
    (∃ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card = 3 ∧
        ∀ j : Fin (S.card + 1), j ≠ i → (delZ_s4_cutFiber z S f j).card = 1)
    ∨ (∃ i i' : Fin (S.card + 1), i ≠ i' ∧
        (delZ_s4_cutFiber z S f i).card = 2 ∧
        (delZ_s4_cutFiber z S f i').card = 2 ∧
        ∀ j : Fin (S.card + 1), j ≠ i → j ≠ i' →
          (delZ_s4_cutFiber z S f j).card = 1) := by
  classical
  have h1 : ∀ i : Fin (S.card + 1), 1 ≤ (delZ_s4_cutFiber z S f i).card :=
    fun i => Finset.card_pos.mpr (delZ_s4_cutFiber_nonempty z S f hf i)
  have h3 : ∀ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card ≤ 3 :=
    s4w22_n12_k4_fiber_le3 z S hzS hS4 f hf hr
  have hsum : ∑ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card = 7 := by
    rw [delZ_s4_cutFiber_sum_card (z := z) (S := S) (f := f) hzS, hr, hS4]
  have hm : S.card + 1 = 5 := by omega
  exact s4w23_pattern_fin hm (fun i => (delZ_s4_cutFiber z S f i).card) h1 h3 hsum

/-! ### 2. Singleton-fibre vertices miss at most one `T`-vertex -/

/-- **Singleton-fibre miss bound.**  At `|S| = 4` a vertex `v` of a singleton fibre has
`|N(v) ∩ T| >= 4` (`s4w22_singleton_T_ge4`) while `|T| = 5`, hence it misses at most one
`T`-vertex. -/
theorem s4w23_singleton_miss_le1 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (i : Fin (S.card + 1)) (hi : (delZ_s4_cutFiber z S f i).card = 1)
    (v : V) (hv : v ∈ delZ_s4_cutFiber z S f i) :
    ((S ∪ {z}) \ G.neighborFinset v).card ≤ 1 := by
  classical
  have hge4 : 4 ≤ (G.neighborFinset v ∩ (S ∪ {z})).card :=
    s4w22_singleton_T_ge4 G z hrest S hzS f hno i hi v hv
  have hTcard : (S ∪ {z}).card = 5 := by
    rw [Finset.union_comm, Finset.singleton_union, Finset.card_insert_of_notMem hzS, hS4]
  have hsplit := Finset.card_sdiff_add_card_inter (S ∪ {z}) (G.neighborFinset v)
  rw [Finset.inter_comm] at hsplit
  omega

/-! ### 3. `|N_W(s)| <= 6` from two singleton-fibre neighbours -/

/-- **`S`-centre `W`-degree bound from two singleton leaves.**  Under `S4W19NoStar3`, any
`s ∈ S` that is adjacent to two vertices `v, w` of **distinct singleton fibres** has
`|N_W(s)| <= 6`.

Proof: if either leaf is adjacent to all of `T` then the `T`-part of the star is `T` itself
(card `5`), so `s4w20_noStar3_S_simple_le` gives `|N_W(s)| <= 5`.  Otherwise both leaves have
`|N_T| = 4`, so `|N_T(v) ∩ N_T(w)| <= 4`, and `s4w20_noStar3_coupling_singleton` gives
`|N_W(s)| <= |N_T(v) ∩ N_T(w)| + 2 <= 6`. -/
theorem s4w23_d_le6_of_two_singletons (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hno3 : S4W19NoStar3 G)
    (s : V) (hs : s ∈ S)
    (i j : Fin (S.card + 1)) (hij : i ≠ j)
    (hi1 : (delZ_s4_cutFiber z S f i).card = 1)
    (hj1 : (delZ_s4_cutFiber z S f j).card = 1)
    (v : V) (hv : v ∈ delZ_s4_cutFiber z S f i)
    (w : V) (hw : w ∈ delZ_s4_cutFiber z S f j)
    (hsv : G.Adj s v) (hsw : G.Adj s w) :
    (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card ≤ 6 := by
  classical
  obtain ⟨hvpair, hfi⟩ := s4w23_fib_mem (z := z) (S := S) (f := f) (i := i) hv
  have hvz : v ≠ z := hvpair.1
  have hvS : v ∉ S := hvpair.2
  obtain ⟨hwpair, hfj⟩ := s4w23_fib_mem (z := z) (S := S) (f := f) (i := j) hw
  have hwz : w ≠ z := hwpair.1
  have hwS : w ∉ S := hwpair.2
  have hij' : f ⟨v, hvz, hvS⟩ ≠ f ⟨w, hwz, hwS⟩ := by
    rw [hfi, hfj]; exact hij
  have hTcard : (S ∪ {z}).card = 5 := by
    rw [Finset.union_comm, Finset.singleton_union, Finset.card_insert_of_notMem hzS, hS4]
  have hNTv_ge4 : 4 ≤ (G.neighborFinset v ∩ (S ∪ {z})).card :=
    s4w22_singleton_T_ge4 G z hrest S hzS f hno i hi1 v hv
  have hNTw_ge4 : 4 ≤ (G.neighborFinset w ∩ (S ∪ {z})).card :=
    s4w22_singleton_T_ge4 G z hrest S hzS f hno j hj1 w hw
  have hNTv_le5 : (G.neighborFinset v ∩ (S ∪ {z})).card ≤ 5 := by
    have hle := Finset.card_le_card
      (Finset.inter_subset_right :
        G.neighborFinset v ∩ (S ∪ {z}) ⊆ (S ∪ {z}))
    omega
  have hNTw_le5 : (G.neighborFinset w ∩ (S ∪ {z})).card ≤ 5 := by
    have hle := Finset.card_le_card
      (Finset.inter_subset_right :
        G.neighborFinset w ∩ (S ∪ {z}) ⊆ (S ∪ {z}))
    omega
  by_cases hbig : (G.neighborFinset v ∩ (S ∪ {z})).card = 5 ∨
      (G.neighborFinset w ∩ (S ∪ {z})).card = 5
  · -- T-part of the star is all of `T`; use the simple inequality
    have hsimple := s4w20_noStar3_S_simple_le G z S hzS f hno hno3 s hs v hvz hvS hsv
      w hwz hwS hsw hij'
    have hNT_eq : G.neighborFinset v ∩ (S ∪ {z}) = S ∪ {z} ∨
        G.neighborFinset w ∩ (S ∪ {z}) = S ∪ {z} := by
      rcases hbig with hb | hb
      · left
        exact Finset.eq_of_subset_of_card_le
          (Finset.inter_subset_right :
            G.neighborFinset v ∩ (S ∪ {z}) ⊆ (S ∪ {z})) (by omega)
      · right
        exact Finset.eq_of_subset_of_card_le
          (Finset.inter_subset_right :
            G.neighborFinset w ∩ (S ∪ {z}) ⊆ (S ∪ {z})) (by omega)
    have hTpart : ((G.neighborFinset s ∩ (S ∪ {z})) ∪ (G.neighborFinset v ∩ (S ∪ {z}))
        ∪ (G.neighborFinset w ∩ (S ∪ {z}))).card = 5 := by
      have hsub1 : S ∪ {z} ⊆ (G.neighborFinset s ∩ (S ∪ {z}))
          ∪ (G.neighborFinset v ∩ (S ∪ {z})) ∪ (G.neighborFinset w ∩ (S ∪ {z})) := by
        rcases hNT_eq with h | h
        · intro x hx
          have : x ∈ G.neighborFinset v ∩ (S ∪ {z}) := h.symm ▸ hx
          simp only [Finset.mem_union]
          tauto
        · intro x hx
          have : x ∈ G.neighborFinset w ∩ (S ∪ {z}) := h.symm ▸ hx
          simp only [Finset.mem_union]
          tauto
      have hsub2 : (G.neighborFinset s ∩ (S ∪ {z}))
          ∪ (G.neighborFinset v ∩ (S ∪ {z})) ∪ (G.neighborFinset w ∩ (S ∪ {z}))
          ⊆ S ∪ {z} := by
        intro x hx
        simp only [Finset.mem_union] at hx
        rcases hx with (h | h) | h <;> exact (Finset.mem_inter.mp h).2
      have heq : (G.neighborFinset s ∩ (S ∪ {z}))
          ∪ (G.neighborFinset v ∩ (S ∪ {z})) ∪ (G.neighborFinset w ∩ (S ∪ {z}))
          = S ∪ {z} :=
        (Finset.eq_of_subset_of_card_le hsub1 (Finset.card_le_card hsub2)).symm
      rw [heq, hTcard]
    rw [hTpart] at hsimple
    omega
  · push_neg at hbig
    have hv4 : (G.neighborFinset v ∩ (S ∪ {z})).card = 4 := by omega
    have hw4 : (G.neighborFinset w ∩ (S ∪ {z})).card = 4 := by omega
    have hi1' : (delZ_s4_cutFiber z S f (f ⟨v, hvz, hvS⟩)).card = 1 := by
      rw [hfi]; exact hi1
    have hj1' : (delZ_s4_cutFiber z S f (f ⟨w, hwz, hwS⟩)).card = 1 := by
      rw [hfj]; exact hj1
    have hc := s4w20_noStar3_coupling_singleton G z hrest S hzS f hno hno3 s hs v hvz hvS hsv
      w hwz hwS hsw hij' hi1' hj1'
    have hinter : ((G.neighborFinset v ∩ (S ∪ {z})) ∩
        (G.neighborFinset w ∩ (S ∪ {z}))).card ≤ 4 := by
      have hle := Finset.card_le_card
        (Finset.inter_subset_left :
          (G.neighborFinset v ∩ (S ∪ {z})) ∩ (G.neighborFinset w ∩ (S ∪ {z}))
            ⊆ G.neighborFinset v ∩ (S ∪ {z}))
      omega
    omega

/-! ### 4. Degree counting: `19 <= sum_{s in S} |N_W(s)|` -/

/-- **Degree-counting lower bound at `n = 12`, `|S| = 4`.**  With `T = S ∪ {z}`, `W = V \ T`
(`|W| = 7`, `|T| = 5`), write `d_s = |N_W(s)|`.  Then `sum_{s in S} d_s >= 19`.

Counting: `sum_{w in W} deg w >= 4 * 7 = 28`; each `w in W` has at most `|F_w| - 1` neighbours in
`W` (fibre closure), and `sum_i |F_i|(|F_i| - 1) <= 3 * sum_i (|F_i| - 1) = 3 * 2 = 6`; hence
`sum_{w in W} |N(w) ∩ T| >= 28 - 6 = 22`; double counting gives
`sum_{s in S} d_s + |N(z) ∩ W| = sum_{w in W} |N(w) ∩ T| >= 22`, and `|N(z) ∩ W| <= deg z <= 3`,
so `sum_{s in S} d_s >= 19`. -/
theorem s4w23_d_sum_ge (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v) (hdz : G.degree z < 4)
    (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f) (hr : Fintype.card V = 12)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    19 ≤ ∑ s ∈ S, (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card := by
  classical
  set T : Finset V := S ∪ {z} with hT
  set W : Finset V := Finset.univ \ T with hW
  have hzT : z ∈ T := by rw [hT]; exact Finset.mem_union_right _ (Finset.mem_singleton_self z)
  have hST : S ⊆ T := by rw [hT]; exact Finset.subset_union_left
  have hTcard : T.card = 5 := by
    rw [hT, Finset.union_comm, Finset.singleton_union, Finset.card_insert_of_notMem hzS, hS4]
  have hmemW : ∀ w, w ∈ W ↔ w ∉ T := by
    intro w; simp [hW]
  have hTW : T ∪ W = Finset.univ := by
    rw [hW]; exact Finset.union_sdiff_of_subset (Finset.subset_univ T)
  have hTWdisj : Disjoint T W := by
    rw [Finset.disjoint_left]; intro x hx hx'
    exact (hmemW x).mp hx' hx
  have hWcard : W.card = 7 := by
    have h : T.card + W.card = Fintype.card V := by
      rw [← Finset.card_union_of_disjoint hTWdisj, hTW, Finset.card_univ]
    omega
  have hWz : ∀ w ∈ W, w ≠ z := by
    intro w hw hwz
    exact (hmemW w).mp hw (hwz ▸ hzT)
  have hWS : ∀ w ∈ W, w ∉ S := by
    intro w hw hwS
    exact (hmemW w).mp hw (hST hwS)
  -- (1) degree sum on W
  have hdegsum : 28 ≤ ∑ w ∈ W, (G.neighborFinset w).card := by
    have h := Finset.sum_le_sum (s := W)
      (f := fun _ => (4 : ℕ)) (g := fun w => (G.neighborFinset w).card)
      (fun w hw => by rw [G.card_neighborFinset_eq_degree]; exact hrest w (hWz w hw))
    have h4 : ∑ _w ∈ W, (4 : ℕ) = 4 * W.card := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [h4, hWcard] at h
    exact h
  -- (2) split each `|N w|` into `T`-part and `W`-part
  have hsplit : ∀ w : V, (G.neighborFinset w).card
      = (G.neighborFinset w ∩ T).card + (G.neighborFinset w ∩ W).card := by
    intro w
    have hunion : G.neighborFinset w
        = (G.neighborFinset w ∩ T) ∪ (G.neighborFinset w ∩ W) := by
      have h := Finset.inter_union_distrib_left (G.neighborFinset w) T W
      rw [hTW, Finset.inter_univ] at h
      exact h
    have hdisj : Disjoint (G.neighborFinset w ∩ T) (G.neighborFinset w ∩ W) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (hmemW x).mp (Finset.mem_inter.mp hx2).2 (Finset.mem_inter.mp hx1).2
    exact (congrArg Finset.card hunion).trans (Finset.card_union_of_disjoint hdisj)
  -- (3) bound the `W`-part sum by the fibre internal edges
  let g : V → ℕ := fun w =>
    ∑ i : Fin (S.card + 1),
      if w ∈ delZ_s4_cutFiber z S f i then ((delZ_s4_cutFiber z S f i).card - 1) else 0
  have hNcap : ∀ w ∈ W, (G.neighborFinset w ∩ W).card ≤ g w := by
    intro w hw
    have hwz := hWz w hw
    have hwS := hWS w hw
    let i0 : Fin (S.card + 1) := f ⟨w, hwz, hwS⟩
    have hwF : w ∈ delZ_s4_cutFiber z S f i0 := by
      simp only [delZ_s4_cutFiber, Finset.mem_filter]
      exact ⟨Finset.mem_univ w, ⟨hwz, hwS⟩, rfl⟩
    have hsub : G.neighborFinset w ∩ W ⊆ (delZ_s4_cutFiber z S f i0).erase w := by
      intro x hx
      obtain ⟨hxN, hxW⟩ := Finset.mem_inter.mp hx
      have hadj := (G.mem_neighborFinset w x).mp hxN
      have hxT : x ∉ T := (hmemW x).mp hxW
      refine Finset.mem_erase.mpr ⟨hadj.ne.symm, ?_⟩
      have hclosed := delZ_s4_cutFiber_closed G z S f hno i0 w hwF x hadj
      rcases hclosed with h | hS | hz
      · exact h
      · exact absurd hS (fun hs => hxT (hST hs))
      · exact absurd hz (fun h => hxT (h ▸ hzT))
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hwF] at hcard
    have hgw : g w = (delZ_s4_cutFiber z S f i0).card - 1 := by
      simp only [g]
      rw [Finset.sum_eq_single i0]
      · simp [hwF]
      · intro b _ hb
        have hwb : w ∉ delZ_s4_cutFiber z S f b := by
          intro hmem
          have hd := (delZ_s4_cutFiber_disjoint z S f) (Finset.mem_univ i0)
            (Finset.mem_univ b) (Ne.symm hb)
          exact (Finset.disjoint_left.mp hd) hwF hmem
        simp [hwb]
      · intro h; exact absurd (Finset.mem_univ i0) h
    omega
  have hEW : ∑ w ∈ W, (G.neighborFinset w ∩ W).card ≤ 6 := by
    have h1 : ∑ w ∈ W, (G.neighborFinset w ∩ W).card ≤ ∑ w ∈ W, g w :=
      Finset.sum_le_sum (fun w hw => hNcap w hw)
    -- compute `sum over W of g` = `sum_i |F_i| (|F_i| - 1)`
    have hout : ∀ w ∉ W, g w = 0 := by
      intro w hw
      have hwT : w ∈ T := by
        by_contra h
        exact hw ((hmemW w).mpr h)
      simp only [g]
      apply Finset.sum_eq_zero
      intro i _
      have hwn : w ∉ delZ_s4_cutFiber z S f i := by
        intro hmem
        simp only [delZ_s4_cutFiber, Finset.mem_filter] at hmem
        obtain ⟨h, _⟩ := hmem.2
        have hwT' : w ∈ S ∪ {z} := hT ▸ hwT
        rcases Finset.mem_union.mp hwT' with hS | hz
        · exact h.2 hS
        · exact h.1 (Finset.mem_singleton.mp hz)
      simp [hwn]
    have h2 : ∑ w ∈ W, g w = ∑ w ∈ (Finset.univ : Finset V), g w := by
      refine Finset.sum_subset (Finset.subset_univ W) ?_
      intro w _ hw; exact hout w hw
    have h3 : ∑ w ∈ (Finset.univ : Finset V), g w
        = ∑ i : Fin (S.card + 1),
            (delZ_s4_cutFiber z S f i).card * ((delZ_s4_cutFiber z S f i).card - 1) := by
      simp only [g]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul]
    -- bound the fibre sum by 6
    have hfibbnd : ∑ i : Fin (S.card + 1),
        (delZ_s4_cutFiber z S f i).card * ((delZ_s4_cutFiber z S f i).card - 1) ≤ 6 := by
      have hstep : ∀ i : Fin (S.card + 1),
          (delZ_s4_cutFiber z S f i).card * ((delZ_s4_cutFiber z S f i).card - 1)
            ≤ 3 * ((delZ_s4_cutFiber z S f i).card - 1) := by
        intro i
        have hpos : 1 ≤ (delZ_s4_cutFiber z S f i).card :=
          Finset.card_pos.mpr (delZ_s4_cutFiber_nonempty z S f hf i)
        have hle3 : (delZ_s4_cutFiber z S f i).card ≤ 3 :=
          s4w22_n12_k4_fiber_le3 z S hzS hS4 f hf hr i
        exact Nat.mul_le_mul_right ((delZ_s4_cutFiber z S f i).card - 1) hle3
      have hle := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hstep i)
      have hsum1 : ∑ i : Fin (S.card + 1),
          ((delZ_s4_cutFiber z S f i).card - 1) = 2 := by
        have hstep2 : ∑ i : Fin (S.card + 1),
              ((delZ_s4_cutFiber z S f i).card - 1)
            + ∑ _i : Fin (S.card + 1), (1 : ℕ)
            = ∑ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          have := Finset.card_pos.mpr (delZ_s4_cutFiber_nonempty z S f hf i)
          omega
        have hone : ∑ _i : Fin (S.card + 1), (1 : ℕ) = S.card + 1 := by simp
        have hsumc : ∑ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card = 7 := by
          rw [delZ_s4_cutFiber_sum_card (z := z) (S := S) (f := f) hzS, hr, hS4]
        rw [hone, hsumc] at hstep2
        omega
      have h32 : ∑ i : Fin (S.card + 1), 3 * ((delZ_s4_cutFiber z S f i).card - 1)
          = 3 * ∑ i : Fin (S.card + 1), ((delZ_s4_cutFiber z S f i).card - 1) := by
        rw [Finset.mul_sum]
      rw [h32, hsum1] at hle
      omega
    calc ∑ w ∈ W, (G.neighborFinset w ∩ W).card ≤ ∑ w ∈ W, g w := h1
      _ = ∑ w ∈ (Finset.univ : Finset V), g w := h2
      _ = ∑ i : Fin (S.card + 1),
            (delZ_s4_cutFiber z S f i).card * ((delZ_s4_cutFiber z S f i).card - 1) := h3
      _ ≤ 6 := hfibbnd
  -- (4) combine: T-part sum >= 22, then double count and subtract `|N(z) ∩ W| <= 3`
  have hTpart : 22 ≤ ∑ w ∈ W, (G.neighborFinset w ∩ T).card := by
    have hsplit_sum : ∑ w ∈ W, (G.neighborFinset w).card
        = ∑ w ∈ W, (G.neighborFinset w ∩ T).card
          + ∑ w ∈ W, (G.neighborFinset w ∩ W).card := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun w _ => hsplit w)
    omega
  have hdouble : ∑ w ∈ W, (G.neighborFinset w ∩ T).card
      = ∑ t ∈ T, (G.neighborFinset t ∩ W).card := by
    have hd := s4w16_double_count G z S
    rw [← hT, ← hW] at hd
    exact hd
  have hTsplit : ∑ t ∈ T, (G.neighborFinset t ∩ W).card
      = ∑ s ∈ S, (G.neighborFinset s ∩ W).card
        + (G.neighborFinset z ∩ W).card := by
    have hTeq : T = insert z S := by
      rw [hT, Finset.union_comm, Finset.singleton_union]
    rw [hTeq, Finset.sum_insert hzS]
    omega
  have hzW : (G.neighborFinset z ∩ W).card ≤ 3 := by
    have hle := Finset.card_le_card
      (Finset.inter_subset_left :
        G.neighborFinset z ∩ W ⊆ G.neighborFinset z)
    rw [G.card_neighborFinset_eq_degree] at hle
    omega
  have h22 : 22 ≤ ∑ t ∈ T, (G.neighborFinset t ∩ W).card := by
    rw [← hdouble]; exact hTpart
  have hfinal : ∑ s ∈ S, (G.neighborFinset s ∩ W).card
      = ∑ t ∈ T, (G.neighborFinset t ∩ W).card - (G.neighborFinset z ∩ W).card := by
    rw [hTsplit]; omega
  rw [hfinal]
  omega

#check @WOWII190.s4w23_n12_k4_pattern
#check @WOWII190.s4w23_singleton_miss_le1
#check @WOWII190.s4w23_d_le6_of_two_singletons
#check @WOWII190.s4w23_d_sum_ge

#print axioms WOWII190.s4w23_n12_k4_pattern
#print axioms WOWII190.s4w23_singleton_miss_le1
#print axioms WOWII190.s4w23_d_le6_of_two_singletons
#print axioms WOWII190.s4w23_d_sum_ge

end WOWII190
