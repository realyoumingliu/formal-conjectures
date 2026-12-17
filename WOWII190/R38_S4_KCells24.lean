import WOWII190.R38_S4_KCells23

/-!
# `R38_S4_KCells24.lean` — `s = 4`, `k >= 3`, `hTdisc`: `n = 12`, `|S| = 4` cell progress

Session 8 (R38, s = 4, window `11 <= n <= 16`).  Target: the `n = 12`, `|S| = 4` cell of
`hstar3`.

Main new lemma:

* `s4w24_d_le6` — under `S4W19NoStar3`, **every** `S`-vertex satisfies `|N_W(s)| <= 6`
  (no need for two singleton-fibre leaves; it suffices that some fibre is a singleton,
  which is forced at `n = 12`, `|S| = 4`).  This generalises
  `s4w23_d_le6_of_two_singletons`, and is item (i) of the Milestone-22 skeleton.

Supporting private lemmas:

* `s4w24_exists_singleton_fiber` — at `n = 12`, `|S| = 4` some fibre `F_i` has `|F_i| = 1`
  (`7` vertices in `5` nonempty fibres).
* `s4w24_fib_mem` — membership extraction from `delZ_s4_cutFiber`.

No `sorry`, no `native_decide`, no new axioms.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### 0. Membership extraction from `delZ_s4_cutFiber` -/

private lemma s4w24_fib_mem {z : V} {S : Finset V} {k : ℕ}
    {f : {w : V // w ≠ z ∧ w ∉ S} → Fin k} {i : Fin k} {v : V}
    (hv : v ∈ delZ_s4_cutFiber z S f i) :
    ∃ h : v ≠ z ∧ v ∉ S, f ⟨v, h.1, h.2⟩ = i := by
  simp only [delZ_s4_cutFiber, Finset.mem_filter] at hv
  exact hv.2

/-! ### 1. Some fibre is a singleton (`n = 12`, `|S| = 4`) -/

private lemma s4w24_exists_singleton_fiber (z : V) (S : Finset V) (hzS : z ∉ S)
    (hS4 : S.card = 4)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f) (hr : Fintype.card V = 12) :
    ∃ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card = 1 := by
  classical
  have hsum : ∑ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card = 7 := by
    rw [delZ_s4_cutFiber_sum_card (z := z) (S := S) (f := f) hzS, hr, hS4]
  have hne : ∀ i : Fin (S.card + 1), 1 ≤ (delZ_s4_cutFiber z S f i).card :=
    fun i => Finset.card_pos.mpr (delZ_s4_cutFiber_nonempty z S f hf i)
  by_contra h
  push_neg at h
  have h2 : ∀ i : Fin (S.card + 1), 2 ≤ (delZ_s4_cutFiber z S f i).card := by
    intro i
    have h1 := hne i
    have h2 := h i
    omega
  have hle : ∑ i : Fin (S.card + 1), (2 : ℕ)
      ≤ ∑ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card :=
    Finset.sum_le_sum (fun i _ => h2 i)
  have hconst : ∑ _i : Fin (S.card + 1), (2 : ℕ) = 2 * (S.card + 1) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  rw [hconst, hsum] at hle
  omega

/-! ### 2. `|N_W(s)| <= 6` for every `s in S` under `S4W19NoStar3` -/

/-- **`S`-centre `W`-degree bound.**  At `n = 12`, `|S| = 4`, any `s in S` whose fibre
structure is a partition of `W` into `S.card + 1 = 5` nonempty fibres satisfies
`|N_W(s)| <= 6` under `S4W19NoStar3 G`.

Suppose `d := |N_W(s)| >= 7`.  Since `|W| = 7`, `s` is adjacent to **every** `w in W`, so in
particular to a vertex `u` of a singleton fibre and to a vertex `w` in another fibre.  The
exact formula `s4w19_noStar3_S_formula_le` gives
`d + e_u + e_w <= 5 + |M(s) ∩ M(u) ∩ M(w)|`, and `e_u = 0` (singleton fibre), while
`|M(u)| = |T \ N(u)| <= 5 - 4 = 1` by `s4w22_singleton_T_ge4`; hence `d <= 6`. -/
theorem s4w24_d_le6 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hr : Fintype.card V = 12)
    (hno3 : S4W19NoStar3 G)
    (s : V) (hs : s ∈ S) :
    (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card ≤ 6 := by
  classical
  set W : Finset V := Finset.univ \ (S ∪ {z}) with hWdef
  have hTcard : (S ∪ {z}).card = 5 := by
    rw [Finset.union_comm, Finset.singleton_union, Finset.card_insert_of_notMem hzS, hS4]
  have hWcard : W.card = 7 := by
    have h2 : W.card = (Finset.univ : Finset V).card - (S ∪ {z}).card := by
      rw [hWdef, Finset.card_sdiff, Finset.inter_univ]
    rw [h2, Finset.card_univ, hr, hTcard]
  have hWmem : ∀ w : V, w ∈ W ↔ w ≠ z ∧ w ∉ S := by
    intro w
    rw [hWdef]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton]
    constructor
    · intro h; exact ⟨fun hz => h (Or.inr hz), fun hS => h (Or.inl hS)⟩
    · rintro ⟨hz, hS⟩ h
      rcases h with h | h
      · exact hS h
      · exact hz h
  by_contra hbad
  push_neg at hbad
  have hbad' : 7 ≤ (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card := by
    rw [← hWdef]; exact hbad
  -- `A = N_W(s) = W` since both have `card = 7` (and `A ⊆ W`)
  have hAeq : G.neighborFinset s ∩ W = W := by
    refine Finset.eq_of_subset_of_card_le (Finset.inter_subset_right) ?_
    omega
  -- a singleton fibre `F_{i0} = {u}`
  obtain ⟨i0, hi0⟩ := s4w24_exists_singleton_fiber z S hzS hS4 f hf hr
  obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hi0
  have huF : u ∈ delZ_s4_cutFiber z S f i0 := by
    rw [hu_eq]; exact Finset.mem_singleton_self u
  obtain ⟨hupair, hfu⟩ := s4w24_fib_mem (f := f) huF
  have huz : u ≠ z := hupair.1
  have huS : u ∉ S := hupair.2
  have hfu' : f ⟨u, huz, huS⟩ = i0 := hfu
  have huW : u ∈ W := (hWmem u).mpr ⟨huz, huS⟩
  have hsu : G.Adj s u := by
    have hmem : u ∈ G.neighborFinset s ∩ W := by rw [hAeq]; exact huW
    exact (G.mem_neighborFinset s u).mp (Finset.mem_inter.mp hmem).1
  -- a second `W`-vertex `w != u` (hence in a different fibre)
  have hW2 : 1 < W.card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hW2
  have hex : ∃ w ∈ W, w ≠ u := by
    rcases eq_or_ne a u with h | h
    · exact ⟨b, hb, fun hbu => hab (h.trans hbu.symm)⟩
    · exact ⟨a, ha, h⟩
  obtain ⟨w, hwW, hwu⟩ := hex
  have hwz : w ≠ z := (hWmem w).mp hwW |>.1
  have hwS : w ∉ S := (hWmem w).mp hwW |>.2
  have hsw : G.Adj s w := by
    have hmem : w ∈ G.neighborFinset s ∩ W := by rw [hAeq]; exact hwW
    exact (G.mem_neighborFinset s w).mp (Finset.mem_inter.mp hmem).1
  have hfibne : f ⟨u, huz, huS⟩ ≠ f ⟨w, hwz, hwS⟩ := by
    intro heq
    have hwF : w ∈ delZ_s4_cutFiber z S f i0 := by
      simp only [delZ_s4_cutFiber, Finset.mem_filter]
      exact ⟨Finset.mem_univ w, ⟨hwz, hwS⟩, by rw [← heq]; exact hfu'⟩
    rw [hu_eq] at hwF
    exact hwu (Finset.mem_singleton.mp hwF)
  -- the exact formula
  have hform := s4w19_noStar3_S_formula_le G z S hzS f hno hno3 s hs u huz huS hsu
    w hwz hwS hsw hfibne
  -- the `T`-part `U` of the formula misses at most one `T`-vertex (`|M(u)| <= 1`)
  set U : Finset V := (G.neighborFinset s ∩ (S ∪ {z}))
      ∪ (G.neighborFinset u ∩ (S ∪ {z})) ∪ (G.neighborFinset w ∩ (S ∪ {z})) with hU
  have hUsub : U ⊆ S ∪ {z} := by
    intro x hx
    simp only [hU, Finset.mem_union] at hx
    rcases hx with (h | h) | h <;> exact (Finset.mem_inter.mp h).2
  have hNTu : 4 ≤ (G.neighborFinset u ∩ (S ∪ {z})).card :=
    s4w22_singleton_T_ge4 G z hrest S hzS f hno i0 hi0 u huF
  have hmiss : ((S ∪ {z}) \ G.neighborFinset u).card ≤ 1 := by
    have h := Finset.card_sdiff_add_card_inter (S ∪ {z}) (G.neighborFinset u)
    rw [hTcard] at h
    rw [Finset.inter_comm] at h
    omega
  have hmissU : ((S ∪ {z}) \ U).card ≤ 1 := by
    have hle : (S ∪ {z}) \ U ⊆ (S ∪ {z}) \ G.neighborFinset u := by
      intro x hx
      obtain ⟨hxT, hxU⟩ := Finset.mem_sdiff.mp hx
      refine Finset.mem_sdiff.mpr ⟨hxT, ?_⟩
      intro hxNu
      exact hxU (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
        (Finset.mem_inter.mpr ⟨hxNu, hxT⟩)))))
    exact le_trans (Finset.card_le_card hle) hmiss
  have hUcard : 4 ≤ U.card := by
    have h := Finset.card_sdiff_add_card_inter (S ∪ {z}) U
    rw [Finset.inter_eq_right.mpr hUsub] at h
    omega
  -- the `u`-correction term vanishes (`F_{i0} = {u}` and `u` is not its own neighbour)
  have heu : ((G.neighborFinset u ∩ delZ_s4_cutFiber z S f (f ⟨u, huz, huS⟩))
      \ (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z})))).card = 0 := by
    have hempty : G.neighborFinset u ∩ delZ_s4_cutFiber z S f (f ⟨u, huz, huS⟩) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨hxN, hxF⟩ := Finset.mem_inter.mp hx
      have hxF2 : x ∈ delZ_s4_cutFiber z S f i0 := by
        have := hxF
        rw [hfu'] at this
        exact this
      rw [hu_eq] at hxF2
      have hxu : x = u := Finset.mem_singleton.mp hxF2
      rw [hxu] at hxN
      exact G.loopless.irrefl u ((G.mem_neighborFinset u u).mp hxN)
    rw [hempty]
    simp
  omega

/-! ### 3. `S4W19NoStar3` forces a `W`-edge (some in-fibre edge) -/

/-- **A `W`-edge exists under `S4W19NoStar3`.**  At `n = 12`, `|S| = 4`, `W = univ \ (S u {z})`
has `7` vertices each of degree `>= 4`; if `W` were independent then
`E(T, W) = sum_{w in W} deg w >= 28`, while the double count gives
`E(T, W) = sum_{s in S} |N_W(s)| + |N_W(z)| <= 4 * 6 + 3 = 27` (using `s4w24_d_le6` for
every `s in S`).  Hence there is an edge inside `W` (necessarily inside a fibre). -/
theorem s4w24_fibre_edge_of_ns (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v) (hdz : G.degree z < 4)
    (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hr : Fintype.card V = 12)
    (hno3 : S4W19NoStar3 G) :
    ∃ w ∈ Finset.univ \ (S ∪ {z}), ∃ w' ∈ Finset.univ \ (S ∪ {z}), G.Adj w w' := by
  classical
  set T : Finset V := S ∪ {z} with hTdef
  set W : Finset V := Finset.univ \ T with hWdef
  have hW' : W = Finset.univ \ (S ∪ {z}) := by rw [hWdef, hTdef]
  have hTcard : T.card = 5 := by
    rw [hTdef, Finset.union_comm, Finset.singleton_union, Finset.card_insert_of_notMem hzS, hS4]
  have hWcard : W.card = 7 := by
    have h2 : W.card = (Finset.univ : Finset V).card - T.card := by
      rw [hWdef, Finset.card_sdiff, Finset.inter_univ]
    rw [h2, Finset.card_univ, hr, hTcard]
  have hzT : z ∈ T := by
    rw [hTdef]; exact Finset.mem_union_right _ (Finset.mem_singleton_self z)
  have hWz : ∀ w ∈ W, w ≠ z := by
    intro w hw hwz
    rw [hWdef] at hw
    exact (Finset.mem_sdiff.mp hw).2 (hwz ▸ hzT)
  have hTW : T ∪ W = Finset.univ := by
    rw [hWdef]; exact Finset.union_sdiff_of_subset (Finset.subset_univ T)
  by_contra h
  push_neg at h
  -- `h : ∀ w ∈ W, ∀ w' ∈ W, ¬ G.Adj w w'`
  have hWW : ∀ w ∈ W, (G.neighborFinset w ∩ W).card = 0 := by
    intro w hw
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨hxN, hxW⟩ := Finset.mem_inter.mp hx
    exact h w hw x hxW ((G.mem_neighborFinset w x).mp hxN)
  have hdeg : 28 ≤ ∑ w ∈ W, (G.neighborFinset w).card := by
    have h' := Finset.sum_le_sum (s := W)
      (f := fun _ => (4 : ℕ)) (g := fun w => (G.neighborFinset w).card)
      (fun w hw => by
        rw [G.card_neighborFinset_eq_degree]
        exact hrest w (hWz w hw))
    have h4 : ∑ _w ∈ W, (4 : ℕ) = 4 * W.card := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [h4, hWcard] at h'
    exact h'
  have heq : ∀ w ∈ W, (G.neighborFinset w).card = (G.neighborFinset w ∩ T).card := by
    intro w hw
    have hsplit : (G.neighborFinset w).card
        = (G.neighborFinset w ∩ T).card + (G.neighborFinset w ∩ W).card := by
      have hunion : G.neighborFinset w
          = (G.neighborFinset w ∩ T) ∪ (G.neighborFinset w ∩ W) := by
        have hh := Finset.inter_union_distrib_left (G.neighborFinset w) T W
        rw [hTW, Finset.inter_univ] at hh
        exact hh
      have hdisj : Disjoint (G.neighborFinset w ∩ T) (G.neighborFinset w ∩ W) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have h1 := (Finset.mem_inter.mp hx2).2
        have h2 := (Finset.mem_inter.mp hx1).2
        rw [hWdef] at h1
        exact (Finset.mem_sdiff.mp h1).2 h2
      exact (congrArg Finset.card hunion).trans (Finset.card_union_of_disjoint hdisj)
    have h0 := hWW w hw
    omega
  have hE : 28 ≤ ∑ w ∈ W, (G.neighborFinset w ∩ T).card := by
    rw [← Finset.sum_congr rfl heq]
    exact hdeg
  -- double count
  have hdc : ∑ w ∈ W, (G.neighborFinset w ∩ T).card
      = ∑ t ∈ T, (G.neighborFinset t ∩ W).card := by
    have hh := s4w16_double_count G z S
    rw [← hTdef, ← hWdef] at hh
    exact hh
  have hSle : ∑ s ∈ S, (G.neighborFinset s ∩ W).card ≤ 24 := by
    have hle : ∀ s ∈ S, (G.neighborFinset s ∩ W).card ≤ 6 := by
      intro s hs
      rw [hW']
      exact s4w24_d_le6 G z hrest S hzS hS4 f hf hno hr hno3 s hs
    have h' := Finset.sum_le_sum (s := S)
      (f := fun s => (G.neighborFinset s ∩ W).card) (g := fun _ => (6 : ℕ)) hle
    have h6 : ∑ _s ∈ S, (6 : ℕ) = 6 * S.card := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [h6, hS4] at h'
    exact h'
  have hzle : (G.neighborFinset z ∩ W).card ≤ 3 := by
    have hle := Finset.card_le_card
      (Finset.inter_subset_left : G.neighborFinset z ∩ W ⊆ G.neighborFinset z)
    rw [G.card_neighborFinset_eq_degree] at hle
    omega
  have hTsplit : ∑ t ∈ T, (G.neighborFinset t ∩ W).card
      = (G.neighborFinset z ∩ W).card + ∑ s ∈ S, (G.neighborFinset s ∩ W).card := by
    have hTeq : T = insert z S := by rw [hTdef, Finset.union_comm, Finset.singleton_union]
    rw [hTeq, Finset.sum_insert hzS]
  omega

/-! ### 4. Rigidity at `d_s = 6` -/

/-- **Rigidity at `d_s = 6`** (item (iv) of the Milestone-22 skeleton, machine-checked form).
Let `s ∈ S` satisfy `|N_W(s)| = 6`, and let `v, w ∈ W` be two leaves of `s` in **distinct**
fibres with `v` in a **singleton** fibre.  Under `S4W19NoStar3 G`:

1. the `w`-fibre correction term vanishes: `(N(w) ∩ F_w) \ N_W(s) = ∅`;
2. the `T`-part of the `3`-star has size `4`:
   `|(N(s) ∪ N(v) ∪ N(w)) ∩ T| = 4` (i.e. exactly one `T`-vertex is missed).

Proof: the exact formula gives `6 + e_v + e_w <= 5 + |M(s) ∩ M(v) ∩ M(w)|`; here `e_v = 0`
(singleton fibre) and `|M(v)| <= 1` (`s4w22_singleton_T_ge4`), while
`|(N(s) ∪ N(v) ∪ N(w)) ∩ T| >= 5 - 1 = 4`; `omega` closes. -/
theorem s4w24_rigid_of_d_eq6 (G : SimpleGraph V) [DecidableRel G.Adj]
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
    (hij : f ⟨v, hvz, hvS⟩ ≠ f ⟨w, hwz, hwS⟩) :
    ((G.neighborFinset w ∩ delZ_s4_cutFiber z S f (f ⟨w, hwz, hwS⟩))
        \ (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z})))).card = 0
      ∧ ((G.neighborFinset s ∪ G.neighborFinset v ∪ G.neighborFinset w)
          ∩ (S ∪ {z})).card = 4 := by
  classical
  have hTcard : (S ∪ {z}).card = 5 := by
    rw [Finset.union_comm, Finset.singleton_union, Finset.card_insert_of_notMem hzS, hS4]
  have hvF : v ∈ delZ_s4_cutFiber z S f (f ⟨v, hvz, hvS⟩) := by
    simp only [delZ_s4_cutFiber, Finset.mem_filter]
    exact ⟨Finset.mem_univ v, ⟨hvz, hvS⟩, trivial⟩
  have hFv : delZ_s4_cutFiber z S f (f ⟨v, hvz, hvS⟩) = {v} := by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hvs
    have hvmem : v ∈ (delZ_s4_cutFiber z S f (f ⟨v, hvz, hvS⟩)) := hvF
    rw [ha] at hvmem
    rw [Finset.mem_singleton] at hvmem
    rw [ha, hvmem]
  have hev : ((G.neighborFinset v ∩ delZ_s4_cutFiber z S f (f ⟨v, hvz, hvS⟩))
      \ (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z})))).card = 0 := by
    have hempty : G.neighborFinset v ∩ delZ_s4_cutFiber z S f (f ⟨v, hvz, hvS⟩) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨hxN, hxF⟩ := Finset.mem_inter.mp hx
      rw [hFv] at hxF
      have hxu : x = v := Finset.mem_singleton.mp hxF
      rw [hxu] at hxN
      exact G.loopless.irrefl v ((G.mem_neighborFinset v v).mp hxN)
    rw [hempty]
    simp
  have hform := s4w19_noStar3_S_formula_le G z S hzS f hno hno3 s hs v hvz hvS hsv
    w hwz hwS hsw hij
  set U : Finset V := (G.neighborFinset s ∩ (S ∪ {z}))
      ∪ (G.neighborFinset v ∩ (S ∪ {z})) ∪ (G.neighborFinset w ∩ (S ∪ {z})) with hU
  have hUsub : U ⊆ S ∪ {z} := by
    intro x hx
    simp only [hU, Finset.mem_union] at hx
    rcases hx with (h | h) | h <;> exact (Finset.mem_inter.mp h).2
  have hNTv : 4 ≤ (G.neighborFinset v ∩ (S ∪ {z})).card :=
    s4w22_singleton_T_ge4 G z hrest S hzS f hno (f ⟨v, hvz, hvS⟩) hvs v hvF
  have hmiss : ((S ∪ {z}) \ G.neighborFinset v).card ≤ 1 := by
    have h := Finset.card_sdiff_add_card_inter (S ∪ {z}) (G.neighborFinset v)
    rw [hTcard] at h
    rw [Finset.inter_comm] at h
    omega
  have hmissU : ((S ∪ {z}) \ U).card ≤ 1 := by
    have hle : (S ∪ {z}) \ U ⊆ (S ∪ {z}) \ G.neighborFinset v := by
      intro x hx
      obtain ⟨hxT, hxU⟩ := Finset.mem_sdiff.mp hx
      refine Finset.mem_sdiff.mpr ⟨hxT, ?_⟩
      intro hxNv
      exact hxU (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
        (Finset.mem_inter.mpr ⟨hxNv, hxT⟩)))))
    exact le_trans (Finset.card_le_card hle) hmiss
  have hUcard : 5 - ((S ∪ {z}) \ U).card = U.card := by
    have h := Finset.card_sdiff_add_card_inter (S ∪ {z}) U
    rw [Finset.inter_eq_right.mpr hUsub] at h
    omega
  have hUeq : (G.neighborFinset s ∪ G.neighborFinset v ∪ G.neighborFinset w)
      ∩ (S ∪ {z}) = U := by
    rw [hU, Finset.union_inter_distrib_right, Finset.union_inter_distrib_right]
  constructor
  · omega
  · rw [hUeq]
    omega

#check @WOWII190.s4w24_rigid_of_d_eq6
#print axioms WOWII190.s4w24_rigid_of_d_eq6

#check @WOWII190.s4w24_fibre_edge_of_ns
#print axioms WOWII190.s4w24_fibre_edge_of_ns

/-! ### 5. Combined degree-sum window for the `n = 12`, `|S| = 4` cell -/

/-- **Degree-sum window**: under `S4W19NoStar3 G` at `n = 12`, `|S| = 4`,
`19 <= sum_{s in S} |N_W(s)| <= 24`.  (Lower bound: `s4w23_d_sum_ge`; upper bound: four
terms `<= 6` by `s4w24_d_le6`.) -/
theorem s4w24_dsum_bounds (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v) (hdz : G.degree z < 4)
    (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hr : Fintype.card V = 12)
    (hno3 : S4W19NoStar3 G) :
    19 ≤ ∑ s ∈ S, (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card
      ∧ ∑ s ∈ S, (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card ≤ 24 := by
  constructor
  · exact s4w23_d_sum_ge G z hrest hdz S hzS hS4 f hf hr hno
  · have hle : ∀ s ∈ S, (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card ≤ 6 :=
      fun s hs => s4w24_d_le6 G z hrest S hzS hS4 f hf hno hr hno3 s hs
    have h' := Finset.sum_le_sum (s := S)
      (f := fun s => (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card)
      (g := fun _ => (6 : ℕ)) hle
    have h6 : ∑ _s ∈ S, (6 : ℕ) = 6 * S.card := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [h6, hS4] at h'
    exact h'

#check @WOWII190.s4w24_dsum_bounds
#print axioms WOWII190.s4w24_dsum_bounds

#check @WOWII190.s4w24_d_le6
#print axioms WOWII190.s4w24_d_le6

end WOWII190
