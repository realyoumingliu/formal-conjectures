import WOWII190.R38_S4_KCells33

/-!
# `R38_S4_KCells34.lean` — `n = 12`, `|S| = 3`: the last cell of `n = 12` `hstar3` closes

Setup: `n = 12`, `|S| = 3`, `T = S ∪ {z}` (`|T| = 4`), `W = univ \ T` (`|W| = 8`),
fibres `fib i = delZ_s4_cutFiber z S f i`, `i : Fin (S.card + 1)` (4 non-empty fibres summing to 8),
`hno` (adjacent `W`-vertices lie in one fibre), `hrest` (`deg v ≥ 4` for `v ≠ z`), `hdz`
(`deg z ≤ 3`), `S4W19NoStar3 G` (every 3-star has closed-neighbourhood union `≤ 10`).

Main combinatorial content: the `(5,1,1,1)` pattern with a `T`-edge in the 5-fibre (from `hConn`
via `delZ_s4_exists_edge_leaving`) and the four other fibre patterns are contradictory.

No `sorry`, no `native_decide`, no new axiom.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 1000000

/-! ### 0. Basic helpers -/

/-- `w ∈ W = univ \ (S ∪ {z})` iff `w ≠ z` and `w ∉ S`. -/
private lemma s4w34_Wmem (z : V) (S : Finset V) (w : V) :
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
private lemma s4w34_mem_fib (z : V) (S : Finset V) {k : ℕ}
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k) (i : Fin k) (w : V) :
    w ∈ delZ_s4_cutFiber z S f i ↔ ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = i := by
  simp only [delZ_s4_cutFiber, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Every fibre lies in `W`. -/
private lemma s4w34_fib_sub (z : V) (S : Finset V) {k : ℕ}
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k) (i : Fin k) :
    delZ_s4_cutFiber z S f i ⊆ Finset.univ \ (S ∪ {z}) := by
  intro w hw
  rw [s4w34_mem_fib] at hw
  rw [s4w34_Wmem]
  exact hw.choose

/-- `w` lies in the fibre of its own label. -/
private lemma s4w34_mem_fib_self (z : V) (S : Finset V) {k : ℕ}
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k) (w : V) (h : w ≠ z ∧ w ∉ S) :
    w ∈ delZ_s4_cutFiber z S f (f ⟨w, h⟩) := by
  rw [s4w34_mem_fib]
  exact ⟨h, rfl⟩

/-- A vertex belongs to at most one fibre. -/
private lemma s4w34_fib_eq_of_mem (z : V) (S : Finset V) {k : ℕ}
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k) (i j : Fin k) (w : V)
    (hwi : w ∈ delZ_s4_cutFiber z S f i) (hwj : w ∈ delZ_s4_cutFiber z S f j) :
    i = j := by
  rw [s4w34_mem_fib] at hwi hwj
  obtain ⟨h1, e1⟩ := hwi
  obtain ⟨h2, e2⟩ := hwj
  calc i = f ⟨w, h1⟩ := e1.symm
    _ = f ⟨w, h2⟩ := congrArg f (Subtype.ext rfl)
    _ = j := e2

/-- Every fibre is non-empty (`hf` surjective). -/
private lemma s4w34_fib_nonempty (z : V) (S : Finset V) {k : ℕ}
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k) (hf : Function.Surjective f) (i : Fin k) :
    (delZ_s4_cutFiber z S f i).Nonempty := by
  obtain ⟨w, hw⟩ := hf i
  exact ⟨w.1, (s4w34_mem_fib z S f i w.1).mpr ⟨w.2, hw⟩⟩

/-- `(S ∪ {z}).card = 4`. -/
private lemma s4w34_Tcard (z : V) (S : Finset V) (hzS : z ∉ S) (hS3 : S.card = 3) :
    (S ∪ {z}).card = 4 := by
  rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hzS),
    Finset.card_singleton, hS3]

/-- `|W| = 8` for `n = 12`, `|S| = 3`. -/
private lemma s4w34_Wcard (z : V) (S : Finset V) (hzS : z ∉ S) (hS3 : S.card = 3)
    (hr : Fintype.card V = 12) :
    (Finset.univ \ (S ∪ {z}) : Finset V).card = 8 := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hr,
    s4w34_Tcard z S hzS hS3]

/-- The neighbourhood of a fibre vertex is contained in the fibre plus `T = S ∪ {z}`. -/
private lemma s4w34_neighbor_sub (G : SimpleGraph V) [DecidableRel G.Adj]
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

/-- Degree split for a fibre vertex: `|N(w) ∩ T| + |N(w) ∩ fib i| = deg w`. -/
private lemma s4w34_deg_split (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (S : Finset V) {k : ℕ}
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (i : Fin k) {w : V} (hw : w ∈ delZ_s4_cutFiber z S f i) :
    (G.neighborFinset w ∩ (S ∪ {z})).card
        + (G.neighborFinset w ∩ delZ_s4_cutFiber z S f i).card = G.degree w := by
  classical
  have hsub := s4w34_neighbor_sub G z S f hno i hw
  have hdisj : Disjoint (G.neighborFinset w ∩ (S ∪ {z}))
      (G.neighborFinset w ∩ delZ_s4_cutFiber z S f i) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    have h1 : x ∈ S ∪ {z} := (Finset.mem_inter.mp hx).2
    have h2 : x ∈ delZ_s4_cutFiber z S f i := (Finset.mem_inter.mp hx').2
    have h3 : x ∈ Finset.univ \ (S ∪ {z}) := s4w34_fib_sub z S f i h2
    exact (Finset.mem_sdiff.mp h3).2 h1
  have hunion : (G.neighborFinset w ∩ (S ∪ {z}))
      ∪ (G.neighborFinset w ∩ delZ_s4_cutFiber z S f i) = G.neighborFinset w := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with h | h
      · exact (Finset.mem_inter.mp h).1
      · exact (Finset.mem_inter.mp h).1
    · intro hx
      rcases Finset.mem_union.mp (hsub hx) with h | h
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, h⟩)
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, h⟩)
  rw [← Finset.card_union_of_disjoint hdisj, hunion]
  exact (G.card_neighborFinset_eq_degree w).symm

/-- A vertex of a **singleton** fibre has neighbourhood exactly `T = S ∪ {z}`. -/
private lemma s4w34_singleton_neighbor_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S) (hS3 : S.card = 3)
    {k : ℕ} (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (i : Fin k) {u : V} (hfu : delZ_s4_cutFiber z S f i = {u}) :
    G.neighborFinset u = S ∪ {z} := by
  classical
  have hu : u ∈ delZ_s4_cutFiber z S f i := by rw [hfu]; exact Finset.mem_singleton_self u
  have huW : u ∈ Finset.univ \ (S ∪ {z}) := s4w34_fib_sub z S f i hu
  have huz : u ≠ z := (s4w34_Wmem z S u).mp huW |>.1
  have hNsub := s4w34_neighbor_sub G z S f hno i hu
  have hNsubT : G.neighborFinset u ⊆ S ∪ {z} := by
    intro x hx
    rcases Finset.mem_union.mp (hNsub hx) with h | h
    · exfalso
      rw [hfu] at h
      have hxu : x = u := Finset.mem_singleton.mp h
      rw [hxu] at hx
      exact G.loopless.irrefl u ((G.mem_neighborFinset u u).mp hx)
    · exact h
  have hTcard : (S ∪ {z}).card = 4 := s4w34_Tcard z S hzS hS3
  have hdegeq : G.degree u = (G.neighborFinset u).card :=
    (G.card_neighborFinset_eq_degree u).symm
  have hge : 4 ≤ G.degree u := hrest u huz
  apply Finset.eq_of_subset_of_card_le hNsubT
  rw [hTcard, ← hdegeq]
  exact hge

/-- A vertex of a **singleton** fibre is adjacent to every vertex of `T = S ∪ {z}`. -/
private lemma s4w34_singleton_adj_T (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S) (hS3 : S.card = 3)
    {k : ℕ} (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (i : Fin k) {u : V} (hfu : delZ_s4_cutFiber z S f i = {u}) :
    ∀ t ∈ S ∪ {z}, G.Adj u t := by
  intro t ht
  have hNall := s4w34_singleton_neighbor_eq G z hrest S hzS hS3 f hno i hfu
  exact (G.mem_neighborFinset u t).mp (by rw [hNall]; exact ht)

/-- **(`★`) with one singleton-fibre leaf**: for `s ∈ S`, a singleton fibre `fib j = {u}`,
and `w ∈ W` adjacent to `s` with label `≠ j`,
`d_s + |(N(w) ∩ fib(label w)) \ (N(s) ∩ W)| ≤ 6`. -/
private lemma s4w34_leaf_singleton (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S) (hS3 : S.card = 3)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hno3 : S4W19NoStar3 G)
    (j : Fin (S.card + 1)) (u : V) (hfu : delZ_s4_cutFiber z S f j = {u})
    (s : V) (hs : s ∈ S)
    (w : V) (hwz : w ≠ z) (hwS : w ∉ S) (hsw : G.Adj s w)
    (hne : f ⟨w, hwz, hwS⟩ ≠ j) :
    (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card
        + ((G.neighborFinset w ∩ delZ_s4_cutFiber z S f (f ⟨w, hwz, hwS⟩))
            \ (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z})))).card ≤ 6 := by
  classical
  have hu : u ∈ delZ_s4_cutFiber z S f j := by rw [hfu]; exact Finset.mem_singleton_self u
  have huW : u ∈ Finset.univ \ (S ∪ {z}) := s4w34_fib_sub z S f j hu
  have huz : u ≠ z := (s4w34_Wmem z S u).mp huW |>.1
  have huS : u ∉ S := (s4w34_Wmem z S u).mp huW |>.2
  have hsu : G.Adj s u :=
    (s4w34_singleton_adj_T G z hrest S hzS hS3 f hno j hfu s (Finset.mem_union_left _ hs)).symm
  have hu_in_fib : u ∈ delZ_s4_cutFiber z S f (f ⟨u, huz, huS⟩) :=
    s4w34_mem_fib_self z S f u ⟨huz, huS⟩
  have hlab_u : f ⟨u, huz, huS⟩ = j := s4w34_fib_eq_of_mem z S f _ _ u hu_in_fib hu
  have hij : f ⟨u, huz, huS⟩ ≠ f ⟨w, hwz, hwS⟩ := by
    rw [hlab_u]; exact fun h => hne h.symm
  have hstar := s4w19_noStar3_S_formula_le G z S hzS f hno hno3 s hs u huz huS hsu
    w hwz hwS hsw hij
  have hTcard : (S ∪ {z}).card = 4 := s4w34_Tcard z S hzS hS3
  have huT : G.neighborFinset u ∩ (S ∪ {z}) = S ∪ {z} := by
    apply Finset.Subset.antisymm
    · intro x hx; exact (Finset.mem_inter.mp hx).2
    · intro x hx
      exact Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset u x).mpr
          (s4w34_singleton_adj_T G z hrest S hzS hS3 f hno j hfu x hx), hx⟩
  have hUeq : ((G.neighborFinset s ∩ (S ∪ {z})) ∪ (G.neighborFinset u ∩ (S ∪ {z}))
        ∪ (G.neighborFinset w ∩ (S ∪ {z}))) = (S ∪ {z}) := by
    apply Finset.Subset.antisymm
    · intro x hx
      rcases Finset.mem_union.mp hx with h | h
      · rcases Finset.mem_union.mp h with h1 | h2
        · exact (Finset.mem_inter.mp h1).2
        · rw [huT] at h2; exact h2
      · exact (Finset.mem_inter.mp h).2
    · intro x hx
      refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      rw [huT]; exact hx
  have hufib : G.neighborFinset u ∩ delZ_s4_cutFiber z S f j = ∅ := by
    rw [hfu, Finset.inter_singleton]
    by_cases h : u ∈ G.neighborFinset u
    · exfalso
      exact G.loopless.irrefl u ((G.mem_neighborFinset u u).mp h)
    · simp [h]
  have h0 : ((G.neighborFinset u ∩ delZ_s4_cutFiber z S f j)
      \ (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z})))).card = 0 := by
    rw [hufib, Finset.empty_sdiff, Finset.card_empty]
  rw [hlab_u] at hstar
  rw [hUeq, hTcard] at hstar
  omega

/-- **Pairwise `W`-union bound**: with a singleton fibre, any two distinct `t, t' ∈ T` have
`|(N(t) ∩ W) ∪ (N(t') ∩ W)| ≤ 6`. -/
private lemma s4w34_pair_union (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S) (hS3 : S.card = 3)
    {k : ℕ} (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hno3 : S4W19NoStar3 G)
    (j : Fin k) (u : V) (hfu : delZ_s4_cutFiber z S f j = {u})
    (t t' : V) (ht : t ∈ S ∪ {z}) (ht' : t' ∈ S ∪ {z}) (htt' : t ≠ t') :
    ((G.neighborFinset t ∩ (Finset.univ \ (S ∪ {z})))
        ∪ (G.neighborFinset t' ∩ (Finset.univ \ (S ∪ {z})))).card ≤ 6 := by
  classical
  have huW : u ∈ Finset.univ \ (S ∪ {z}) := by
    have hu : u ∈ delZ_s4_cutFiber z S f j := by rw [hfu]; exact Finset.mem_singleton_self u
    exact s4w34_fib_sub z S f j hu
  have hNu : G.neighborFinset u = S ∪ {z} :=
    s4w34_singleton_neighbor_eq G z hrest S hzS hS3 f hno j hfu
  have h1 : G.Adj u t := (G.mem_neighborFinset u t).mp (by rw [hNu]; exact ht)
  have h2 : G.Adj u t' := (G.mem_neighborFinset u t').mp (by rw [hNu]; exact ht')
  have hle : (closedN G u ∪ closedN G t ∪ closedN G t').card ≤ 10 :=
    s4w19_noStar3_union_le G hno3 h1 h2 htt'
  have hTcard : (S ∪ {z}).card = 4 := s4w34_Tcard z S hzS hS3
  set X : Finset V := (G.neighborFinset t ∩ (Finset.univ \ (S ∪ {z})))
      ∪ (G.neighborFinset t' ∩ (Finset.univ \ (S ∪ {z}))) with hX
  have hset : closedN G u ∪ closedN G t ∪ closedN G t' = (S ∪ {z}) ∪ X := by
    apply Finset.Subset.antisymm
    · intro x hx
      rw [Finset.mem_union, Finset.mem_union] at hx
      rcases hx with (hx | hx) | hx
      · rw [closedN, Finset.mem_insert] at hx
        rcases hx with hxu | hxu
        · rw [hxu]
          exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset t u).mpr h1.symm, huW⟩))
        · exact Finset.mem_union_left _ (by rw [← hNu]; exact hxu)
      · rw [closedN, Finset.mem_insert] at hx
        rcases hx with hxt | hxt
        · rw [hxt]; exact Finset.mem_union_left _ ht
        · have hadj : G.Adj t x := (G.mem_neighborFinset t x).mp hxt
          by_cases hxT : x ∈ S ∪ {z}
          · exact Finset.mem_union_left _ hxT
          · refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
            exact Finset.mem_inter.mpr
              ⟨(G.mem_neighborFinset t x).mpr hadj,
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxT⟩⟩
      · rw [closedN, Finset.mem_insert] at hx
        rcases hx with hxt | hxt
        · rw [hxt]; exact Finset.mem_union_left _ ht'
        · have hadj : G.Adj t' x := (G.mem_neighborFinset t' x).mp hxt
          by_cases hxT : x ∈ S ∪ {z}
          · exact Finset.mem_union_left _ hxT
          · refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
            exact Finset.mem_inter.mpr
              ⟨(G.mem_neighborFinset t' x).mpr hadj,
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxT⟩⟩
    · intro x hx
      rw [Finset.mem_union] at hx
      rcases hx with hxT | hxX
      · by_cases hxu : x = u
        · subst hxu
          exact Finset.mem_union_left _ (Finset.mem_union_left _
            (by rw [closedN, Finset.mem_insert]; exact Or.inl rfl))
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
          rw [closedN, Finset.mem_insert]
          exact Or.inr (by rw [hNu]; exact hxT)
      · rw [hX, Finset.mem_union] at hxX
        rcases hxX with h | h
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          rw [closedN, Finset.mem_insert]
          exact Or.inr (Finset.mem_inter.mp h).1
        · refine Finset.mem_union_right _ ?_
          rw [closedN, Finset.mem_insert]
          exact Or.inr (Finset.mem_inter.mp h).1
  have hdisj : Disjoint (S ∪ {z}) X := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [hX, Finset.mem_union] at hx'
    rcases hx' with h | h
    · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).2).2 hx
    · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).2).2 hx
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hset, hcard, hTcard] at hle
  omega

/-- Double counting: `Σ_{t ∈ T} |N(t) ∩ W| = Σ_{w ∈ W} |N(w) ∩ T|`. -/
private lemma s4w34_sum_double (G : SimpleGraph V) [DecidableRel G.Adj]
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

-- MAIN-PART
/-- `(★)` with a singleton leaf, in subtraction form: `d_s + r_w - x_w ≤ 6`. -/
private lemma s4w34_leaf_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S) (hS3 : S.card = 3)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hno3 : S4W19NoStar3 G)
    (j : Fin (S.card + 1)) (u : V) (hfu : delZ_s4_cutFiber z S f j = {u})
    (s : V) (hs : s ∈ S)
    (w : V) (hwz : w ≠ z) (hwS : w ∉ S) (hsw : G.Adj s w)
    (hne : f ⟨w, hwz, hwS⟩ ≠ j)
    (hdisj : (G.neighborFinset w ∩ delZ_s4_cutFiber z S f (f ⟨w, hwz, hwS⟩))
        ∩ (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))) = ∅) :
    (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card
      + (G.neighborFinset w ∩ delZ_s4_cutFiber z S f (f ⟨w, hwz, hwS⟩)).card ≤ 6 := by
  have h := s4w34_leaf_singleton G z hrest S hzS hS3 f hno hno3 j u hfu s hs w hwz hwS hsw hne
  have h1 : (G.neighborFinset w ∩ delZ_s4_cutFiber z S f (f ⟨w, hwz, hwS⟩))
      \ (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z})))
      = G.neighborFinset w ∩ delZ_s4_cutFiber z S f (f ⟨w, hwz, hwS⟩) := by
    rw [Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_iff_inter_eq_empty]
    exact hdisj
  rw [h1] at h
  exact h

private lemma s4w34_arith_b24' (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hs : a + b = 6)
    (h : a * (5 - a) + b * (5 - b) = 10) :
    (a = 2 ∧ b = 4) ∨ (a = 4 ∧ b = 2) := by
  have ha4 : a = 2 ∨ a = 3 ∨ a = 4 := by omega
  rcases ha4 with h' | h' | h'
  · left; exact ⟨h', by omega⟩
  · exfalso
    have hb' : b = 3 := by omega
    rw [h', hb'] at h
    omega
  · right; exact ⟨h', by omega⟩

/-- Double counting across two sets: `Σ_{a ∈ A} |N(a) ∩ B| = Σ_{b ∈ B} |N(b) ∩ A|`. -/
private lemma s4w34_sum_edges (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    ∑ a ∈ A, (G.neighborFinset a ∩ B).card = ∑ b ∈ B, (G.neighborFinset b ∩ A).card :=
  s4w34_sum_double G A B

/-! ### 1. Arithmetic helpers for the fibre-size patterns -/

private lemma s4w34_arith_a (a b c : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hs : a + b + c = 7) : a * (5 - a) + (b * (5 - b) + c * (5 - c)) = 18 := by
  have ha3 : a = 2 ∨ a = 3 := by omega
  have hb3 : b = 2 ∨ b = 3 := by omega
  have hc3 : c = 2 ∨ c = 3 := by omega
  rcases ha3 with h | h <;> rw [h] <;> rcases hb3 with h' | h' <;> rw [h'] <;>
    rcases hc3 with h'' | h'' <;> rw [h''] <;> omega

private lemma s4w34_arith_b (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hs : a + b = 6) :
    10 ≤ a * (5 - a) + b * (5 - b) := by
  have ha4 : a = 2 ∨ a = 3 ∨ a = 4 := by omega
  rcases ha4 with h | h | h
  · have hb' : b = 4 := by omega
    rw [h, hb']
  · have hb' : b = 3 := by omega
    rw [h, hb']; norm_num
  · have hb' : b = 2 := by omega
    rw [h, hb']

private lemma s4w34_arith_b3 (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hs : a + b = 6)
    (h : a = 3 ∧ b = 3) : a * (5 - a) + b * (5 - b) = 12 := by
  obtain ⟨h1, h2⟩ := h; rw [h1, h2]

private lemma s4w34_arith_b24 (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hs : a + b = 6)
    (h : ¬ (a = 3 ∧ b = 3)) : a * (5 - a) + b * (5 - b) = 10 := by
  have ha4 : a = 2 ∨ a = 3 ∨ a = 4 := by omega
  rcases ha4 with h' | h' | h'
  · have hb' : b = 4 := by omega
    rw [h', hb']
  · exfalso; exact h ⟨h', by omega⟩
  · have hb' : b = 2 := by omega
    rw [h', hb']

/-! ### 2. The `n = 12`, `|S| = 3` core theorem -/

/-- **`n = 12`, `|S| = 3` core contradiction**: under connectivity, `deg v ≥ 4` (`v ≠ z`),
`deg z < 4`, the fibre structure (`hf`, `hno`) and `S4W19NoStar3 G`, there is no such graph. -/
theorem s4w34_k3_core_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V)
    (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v) (hdz : G.degree z < 4)
    (S : Finset V) (hzS : z ∉ S) (hS3 : S.card = 3)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hr : Fintype.card V = 12)
    (hno3 : S4W19NoStar3 G) : False := by
  classical
  have hTcard : (S ∪ {z}).card = 4 := s4w34_Tcard z S hzS hS3
  have hWcard : (Finset.univ \ (S ∪ {z})).card = 8 := s4w34_Wcard z S hzS hS3 hr
  have hidx4 : Fintype.card (Fin (S.card + 1)) = 4 := by
    rw [Fintype.card_fin]; omega
  have hmemW : ∀ w : V, w ∈ (Finset.univ \ (S ∪ {z})) ↔ w ≠ z ∧ w ∉ S := fun w => s4w34_Wmem z S w
  have hfib_sub : ∀ i, delZ_s4_cutFiber z S f i ⊆ (Finset.univ \ (S ∪ {z})) := fun i => s4w34_fib_sub z S f i
  have hfib_ne : ∀ i, (delZ_s4_cutFiber z S f i).Nonempty := fun i => s4w34_fib_nonempty z S f hf i
  have hfib_pos : ∀ i, 1 ≤ (delZ_s4_cutFiber z S f i).card := fun i => Finset.card_pos.mpr (hfib_ne i)
  have hsum : ∑ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card = 8 := by
    have h := delZ_s4_cutFiber_sum_card z S f hzS
    rw [h, hr, hS3]
  have hfib_disj : ∀ i j : Fin (S.card + 1), i ≠ j → Disjoint (delZ_s4_cutFiber z S f i) (delZ_s4_cutFiber z S f j) := by
    intro i j hij
    exact delZ_s4_cutFiber_disjoint z S f (Finset.mem_univ i) (Finset.mem_univ j) hij
  have hcov : ∀ w ∈ (Finset.univ \ (S ∪ {z})), ∃ i, w ∈ delZ_s4_cutFiber z S f i := by
    intro w hw
    refine ⟨f ⟨w, (hmemW w).mp hw⟩, ?_⟩
    exact s4w34_mem_fib_self z S f w ((hmemW w).mp hw)
  have hlab : ∀ (w : V) (hw : w ∈ (Finset.univ \ (S ∪ {z}))) (i : Fin (S.card + 1)), w ∈ delZ_s4_cutFiber z S f i →
      f ⟨w, (hmemW w).mp hw⟩ = i := by
    intro w hw i hwi
    exact s4w34_fib_eq_of_mem z S f _ _ w
      (s4w34_mem_fib_self z S f w ((hmemW w).mp hw)) hwi
  have hmemfib : ∀ (w : V) (hw : w ∈ (Finset.univ \ (S ∪ {z}))), w ∈ delZ_s4_cutFiber z S f (f ⟨w, (hmemW w).mp hw⟩) := by
    intro w hw
    exact s4w34_mem_fib_self z S f w ((hmemW w).mp hw)
  by_cases hall : ∀ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card = 2
  · -- =================== (2,2,2,2) ===================
    have hr_le1 : ∀ i (w : V) (hw : w ∈ delZ_s4_cutFiber z S f i), (G.neighborFinset w ∩ delZ_s4_cutFiber z S f i).card ≤ 1 := by
      intro i w hw
      have hsub : G.neighborFinset w ∩ delZ_s4_cutFiber z S f i ⊆ (delZ_s4_cutFiber z S f i).erase w := by
        intro x hx
        refine Finset.mem_erase.mpr ⟨?_, (Finset.mem_inter.mp hx).2⟩
        intro hxw
        rw [hxw] at hx
        exact G.loopless.irrefl w ((G.mem_neighborFinset w w).mp (Finset.mem_inter.mp hx).1)
      calc (G.neighborFinset w ∩ delZ_s4_cutFiber z S f i).card ≤ ((delZ_s4_cutFiber z S f i).erase w).card := Finset.card_le_card hsub
        _ = (delZ_s4_cutFiber z S f i).card - 1 := Finset.card_erase_of_mem hw
        _ = 1 := by rw [hall i]
    have he3 : ∀ i (w : V) (hw : w ∈ delZ_s4_cutFiber z S f i), 3 ≤ (G.neighborFinset w ∩ (S ∪ {z})).card := by
      intro i w hw
      have hsplit := s4w34_deg_split G z S f hno i hw
      have hwW : w ∈ (Finset.univ \ (S ∪ {z})) := hfib_sub i hw
      have hwz : w ≠ z := ((hmemW w).mp hwW).1
      have hdeg : 4 ≤ G.degree w := hrest w hwz
      have h1 := hr_le1 i w hw
      omega
    have he3' : ∀ w ∈ (Finset.univ \ (S ∪ {z})), 3 ≤ (G.neighborFinset w ∩ (S ∪ {z})).card := by
      intro w hw
      obtain ⟨i, hi⟩ := hcov w hw
      exact he3 i w hi
    have hsum_e : 24 ≤ ∑ w ∈ (Finset.univ \ (S ∪ {z})), (G.neighborFinset w ∩ (S ∪ {z})).card := by
      have h24 : (24 : ℕ) = ∑ _w ∈ (Finset.univ \ (S ∪ {z})), (3 : ℕ) := by
        rw [Finset.sum_const, hWcard]; norm_num
      rw [h24]
      exact Finset.sum_le_sum (fun w hw => he3' w hw)
    have hdc := s4w34_sum_double G (S ∪ {z}) (Finset.univ \ (S ∪ {z}))
    have hdz_le : (G.neighborFinset z ∩ (Finset.univ \ (S ∪ {z}))).card ≤ 3 := by
      have h1 : (G.neighborFinset z ∩ (Finset.univ \ (S ∪ {z}))).card ≤ (G.neighborFinset z).card :=
        Finset.card_le_card Finset.inter_subset_left
      have h2 : (G.neighborFinset z).card = G.degree z :=
        (G.card_neighborFinset_eq_degree z).symm
      omega
    have hTsplit : ∑ t ∈ (S ∪ {z}), (G.neighborFinset t ∩ (Finset.univ \ (S ∪ {z}))).card
        = (G.neighborFinset z ∩ (Finset.univ \ (S ∪ {z}))).card + ∑ s ∈ S, (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card := by
      have hTeq : (S ∪ {z}) = insert z S := by
        rw [Finset.insert_eq, Finset.union_comm]
      rw [hTeq, Finset.sum_insert hzS]
    have hds_le7 : ∀ s ∈ S, (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card ≤ 7 := by
      intro s hs
      by_contra hcon
      have h8 : (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card = 8 := by
        have hle : (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card ≤ (Finset.univ \ (S ∪ {z})).card :=
          Finset.card_le_card Finset.inter_subset_right
        omega
      have heqW : G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z})) = (Finset.univ \ (S ∪ {z})) := by
        apply Finset.eq_of_subset_of_card_le Finset.inter_subset_right
        rw [hWcard, h8]
      have hpos : 0 < S.card + 1 := by omega
      have hpos2 : 1 < S.card + 1 := by omega
      let i0 : Fin (S.card + 1) := ⟨0, hpos⟩
      let i1 : Fin (S.card + 1) := ⟨1, hpos2⟩
      have hi01 : i0 ≠ i1 := by
        intro h
        have hv := congrArg Fin.val h
        simp [i0, i1] at hv
      obtain ⟨v, hv⟩ := hfib_ne i0
      obtain ⟨x, hx⟩ := hfib_ne i1
      have hvW : v ∈ (Finset.univ \ (S ∪ {z})) := hfib_sub i0 hv
      have hxW : x ∈ (Finset.univ \ (S ∪ {z})) := hfib_sub i1 hx
      have hsv : G.Adj s v := by
        have hmem : v ∈ G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z})) := by rw [heqW]; exact hvW
        exact (G.mem_neighborFinset s v).mp (Finset.mem_inter.mp hmem).1
      have hsx : G.Adj s x := by
        have hmem : x ∈ G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z})) := by rw [heqW]; exact hxW
        exact (G.mem_neighborFinset s x).mp (Finset.mem_inter.mp hmem).1
      have hlabv : f ⟨v, (hmemW v).mp hvW⟩ = i0 := hlab v hvW i0 hv
      have hlabx : f ⟨x, (hmemW x).mp hxW⟩ = i1 := hlab x hxW i1 hx
      have hij : f ⟨v, (hmemW v).mp hvW⟩ ≠ f ⟨x, (hmemW x).mp hxW⟩ := by
        rw [hlabv, hlabx]; exact hi01
      have hstar := s4w19_noStar3_S_formula_le G z S hzS f hno hno3 s hs
        v ((hmemW v).mp hvW).1 ((hmemW v).mp hvW).2 hsv
        x ((hmemW x).mp hxW).1 ((hmemW x).mp hxW).2 hsx hij
      have hUge : 3 ≤ ((G.neighborFinset s ∩ (S ∪ {z})) ∪ (G.neighborFinset v ∩ (S ∪ {z}))
          ∪ (G.neighborFinset x ∩ (S ∪ {z}))).card := by
        have hsub : G.neighborFinset v ∩ (S ∪ {z}) ⊆
            ((G.neighborFinset s ∩ (S ∪ {z})) ∪ (G.neighborFinset v ∩ (S ∪ {z}))
              ∪ (G.neighborFinset x ∩ (S ∪ {z}))) := by
          intro y hy
          exact Finset.mem_union_left _ (Finset.mem_union_right _ hy)
        calc 3 ≤ (G.neighborFinset v ∩ (S ∪ {z})).card := he3 i0 v hv
          _ ≤ _ := Finset.card_le_card hsub
      omega
    have hex7 : ∃ s ∈ S, 7 ≤ (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card := by
      by_contra hcon
      push_neg at hcon
      have hle : ∑ s ∈ S, (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card ≤ 18 := by
        calc ∑ s ∈ S, (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card ≤ ∑ _s ∈ S, (6 : ℕ) :=
              Finset.sum_le_sum (fun s hs => by have := hcon s hs; omega)
          _ = 18 := by rw [Finset.sum_const, hS3]; norm_num
      omega
    have hdall7 : ∀ s ∈ S, (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card = 7 := by
      have hsum21 : 21 ≤ ∑ s ∈ S, (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card := by omega
      have hsum21' : ∑ s ∈ S, (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card ≤ 21 := by
        calc ∑ s ∈ S, (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card ≤ ∑ _s ∈ S, (7 : ℕ) :=
              Finset.sum_le_sum (fun s hs => hds_le7 s hs)
          _ = 21 := by rw [Finset.sum_const, hS3]; norm_num
      intro s hs
      have hsplit := Finset.add_sum_erase S (fun s => (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card) hs
      have hrest : ∑ s' ∈ S.erase s, (G.neighborFinset s' ∩ (Finset.univ \ (S ∪ {z}))).card ≤ 14 := by
        calc ∑ s' ∈ S.erase s, (G.neighborFinset s' ∩ (Finset.univ \ (S ∪ {z}))).card
            ≤ ∑ _s' ∈ S.erase s, (7 : ℕ) :=
              Finset.sum_le_sum (fun s' hs' => hds_le7 s' (Finset.mem_of_mem_erase hs'))
          _ = 14 := by rw [Finset.sum_const, Finset.card_erase_of_mem hs, hS3]; norm_num
      have h1 := hds_le7 s hs
      omega
    have hsum24 : ∑ w ∈ (Finset.univ \ (S ∪ {z})), (G.neighborFinset w ∩ (S ∪ {z})).card = 24 := by
      have hsumS : ∑ s ∈ S, (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card = 21 := by
        calc ∑ s ∈ S, (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card = ∑ _s ∈ S, (7 : ℕ) :=
              Finset.sum_congr rfl (fun s hs => hdall7 s hs)
          _ = 21 := by rw [Finset.sum_const, hS3]; norm_num
      have h1 : ∑ w ∈ (Finset.univ \ (S ∪ {z})), (G.neighborFinset w ∩ (S ∪ {z})).card
          = (G.neighborFinset z ∩ (Finset.univ \ (S ∪ {z}))).card + ∑ s ∈ S, (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card := by
        rw [← hdc]; exact hTsplit
      omega
    have hzd : (G.neighborFinset z ∩ (Finset.univ \ (S ∪ {z}))).card = 3 := by
      have hsumS : ∑ s ∈ S, (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card = 21 := by
        calc ∑ s ∈ S, (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card = ∑ _s ∈ S, (7 : ℕ) :=
              Finset.sum_congr rfl (fun s hs => hdall7 s hs)
          _ = 21 := by rw [Finset.sum_const, hS3]; norm_num
      have h1 : ∑ w ∈ (Finset.univ \ (S ∪ {z})), (G.neighborFinset w ∩ (S ∪ {z})).card
          = (G.neighborFinset z ∩ (Finset.univ \ (S ∪ {z}))).card + ∑ s ∈ S, (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card := by
        rw [← hdc]; exact hTsplit
      omega
    have he_all3 : ∀ w ∈ (Finset.univ \ (S ∪ {z})), (G.neighborFinset w ∩ (S ∪ {z})).card = 3 := by
      have hzero : ∑ w ∈ (Finset.univ \ (S ∪ {z})), ((G.neighborFinset w ∩ (S ∪ {z})).card - 3) = 0 := by
        have hsplit : ∑ w ∈ (Finset.univ \ (S ∪ {z})), (G.neighborFinset w ∩ (S ∪ {z})).card
            = ∑ w ∈ (Finset.univ \ (S ∪ {z})), ((G.neighborFinset w ∩ (S ∪ {z})).card - 3) + ∑ _w ∈ (Finset.univ \ (S ∪ {z})), (3 : ℕ) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun w hw => by have := he3' w hw; omega)
        have h3sum : ∑ _w ∈ (Finset.univ \ (S ∪ {z})), (3 : ℕ) = 24 := by
          rw [Finset.sum_const, hWcard]; norm_num
        omega
      intro w hw
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun x hx => Nat.zero_le ((G.neighborFinset x ∩ (S ∪ {z})).card - 3))).mp hzero w hw
      have h3 := he3' w hw
      omega
    obtain ⟨s0, hs0⟩ := Finset.card_pos.mp (by rw [hS3]; norm_num : 0 < S.card)
    set A : Finset V := G.neighborFinset s0 ∩ (Finset.univ \ (S ∪ {z})) with hA
    have hAcard : A.card = 7 := hdall7 s0 hs0
    have hAsubW : A ⊆ (Finset.univ \ (S ∪ {z})) := Finset.inter_subset_right
    have hWA : ((Finset.univ \ (S ∪ {z})) \ A).card = 1 := by
      rw [Finset.card_sdiff_of_subset hAsubW, hWcard, hAcard]
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hWA
    have hyW : y ∈ (Finset.univ \ (S ∪ {z})) := by
      have h : y ∈ (Finset.univ \ (S ∪ {z})) \ A := by rw [hy]; exact Finset.mem_singleton_self y
      exact (Finset.mem_sdiff.mp h).1
    have hA_diff : ∀ (w : V) (hw : w ∈ A) (w' : V) (hw' : w' ∈ A),
        f ⟨w, (hmemW w).mp (hAsubW hw)⟩ ≠ f ⟨w', (hmemW w').mp (hAsubW hw')⟩ →
        G.neighborFinset w ∩ (S ∪ {z}) = G.neighborFinset w' ∩ (S ∪ {z}) := by
      intro w hw w' hw' hlabne
      have hwW : w ∈ (Finset.univ \ (S ∪ {z})) := hAsubW hw
      have hw'W : w' ∈ (Finset.univ \ (S ∪ {z})) := hAsubW hw'
      have hsw : G.Adj s0 w := (G.mem_neighborFinset s0 w).mp (Finset.mem_inter.mp hw).1
      have hsw' : G.Adj s0 w' := (G.mem_neighborFinset s0 w').mp (Finset.mem_inter.mp hw').1
      have hstar := s4w19_noStar3_S_formula_le G z S hzS f hno hno3 s0 hs0
        w ((hmemW w).mp hwW).1 ((hmemW w).mp hwW).2 hsw
        w' ((hmemW w').mp hw'W).1 ((hmemW w').mp hw'W).2 hsw' hlabne
      have hd7 : (G.neighborFinset s0 ∩ (Finset.univ \ (S ∪ {z}))).card = 7 := hdall7 s0 hs0
      have hUle : ((G.neighborFinset s0 ∩ (S ∪ {z})) ∪ (G.neighborFinset w ∩ (S ∪ {z}))
          ∪ (G.neighborFinset w' ∩ (S ∪ {z}))).card ≤ 3 := by omega
      have hUge : 3 ≤ ((G.neighborFinset s0 ∩ (S ∪ {z})) ∪ (G.neighborFinset w ∩ (S ∪ {z}))
          ∪ (G.neighborFinset w' ∩ (S ∪ {z}))).card := by
        have hsub : G.neighborFinset w ∩ (S ∪ {z}) ⊆
            ((G.neighborFinset s0 ∩ (S ∪ {z})) ∪ (G.neighborFinset w ∩ (S ∪ {z}))
              ∪ (G.neighborFinset w' ∩ (S ∪ {z}))) := by
          intro x hx; exact Finset.mem_union_left _ (Finset.mem_union_right _ hx)
        calc 3 ≤ (G.neighborFinset w ∩ (S ∪ {z})).card := by rw [he_all3 w hwW]
          _ ≤ _ := Finset.card_le_card hsub
      have hUeq := le_antisymm hUle hUge
      have hWeq : G.neighborFinset w ∩ (S ∪ {z})
          = ((G.neighborFinset s0 ∩ (S ∪ {z})) ∪ (G.neighborFinset w ∩ (S ∪ {z}))
              ∪ (G.neighborFinset w' ∩ (S ∪ {z}))) := by
        apply Finset.eq_of_subset_of_card_le _ (by rw [hUeq, he_all3 w hwW])
        intro x hx; exact Finset.mem_union_left _ (Finset.mem_union_right _ hx)
      have hW'eq : G.neighborFinset w' ∩ (S ∪ {z})
          = ((G.neighborFinset s0 ∩ (S ∪ {z})) ∪ (G.neighborFinset w ∩ (S ∪ {z}))
              ∪ (G.neighborFinset w' ∩ (S ∪ {z}))) := by
        apply Finset.eq_of_subset_of_card_le _ (by rw [hUeq, he_all3 w' hw'W])
        intro x hx; exact Finset.mem_union_right _ hx
      rw [hWeq, hW'eq]
      ext x
      simp only [Finset.mem_union]
      tauto
    have hA_eq : ∀ (w : V) (hw : w ∈ A) (w' : V) (hw' : w' ∈ A),
        G.neighborFinset w ∩ (S ∪ {z}) = G.neighborFinset w' ∩ (S ∪ {z}) := by
      intro w hw w' hw'
      by_cases hlab0 : f ⟨w, (hmemW w).mp (hAsubW hw)⟩
          = f ⟨w', (hmemW w').mp (hAsubW hw')⟩
      · set i0 : Fin (S.card + 1) := f ⟨w, (hmemW w).mp (hAsubW hw)⟩ with hi0
        have hsize : (delZ_s4_cutFiber z S f i0).card = 2 := hall i0
        have hcd : (A \ delZ_s4_cutFiber z S f i0).card = A.card - (delZ_s4_cutFiber z S f i0 ∩ A).card := Finset.card_sdiff
        have hle2 : (delZ_s4_cutFiber z S f i0 ∩ A).card ≤ 2 := by
          calc (delZ_s4_cutFiber z S f i0 ∩ A).card ≤ (delZ_s4_cutFiber z S f i0).card :=
                Finset.card_le_card Finset.inter_subset_left
            _ = 2 := hsize
        have hpos : 0 < (A \ delZ_s4_cutFiber z S f i0).card := by omega
        obtain ⟨w'', hw''⟩ := Finset.card_pos.mp hpos
        have hw''A : w'' ∈ A := (Finset.mem_sdiff.mp hw'').1
        have hw''not : w'' ∉ delZ_s4_cutFiber z S f i0 := (Finset.mem_sdiff.mp hw'').2
        have hne1 : f ⟨w, (hmemW w).mp (hAsubW hw)⟩
            ≠ f ⟨w'', (hmemW w'').mp (hAsubW hw''A)⟩ := by
          intro h
          apply hw''not
          have hmem : w'' ∈ delZ_s4_cutFiber z S f (f ⟨w'', (hmemW w'').mp (hAsubW hw''A)⟩) :=
            hmemfib w'' (hAsubW hw''A)
          rw [← h] at hmem
          rw [hi0]; exact hmem
        have hne2 : f ⟨w'', (hmemW w'').mp (hAsubW hw''A)⟩
            ≠ f ⟨w', (hmemW w').mp (hAsubW hw')⟩ := by
          intro h
          exact hne1 (by rw [h]; exact hlab0)
        rw [hA_diff w hw w'' hw''A hne1, hA_diff w'' hw''A w' hw' hne2]
      · exact hA_diff w hw w' hw' hlab0
    obtain ⟨w0, hw0⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    have hw0W : w0 ∈ (Finset.univ \ (S ∪ {z})) := hAsubW hw0
    have hUstar : ∀ w ∈ A, G.neighborFinset w ∩ (S ∪ {z}) = G.neighborFinset w0 ∩ (S ∪ {z}) :=
      fun w hw => hA_eq w hw w0 hw0
    by_cases hz : z ∈ G.neighborFinset w0 ∩ (S ∪ {z})
    · have hsub : A ⊆ G.neighborFinset z ∩ (Finset.univ \ (S ∪ {z})) := by
        intro w hw
        have hwW : w ∈ (Finset.univ \ (S ∪ {z})) := hAsubW hw
        have hzmem : z ∈ G.neighborFinset w ∩ (S ∪ {z}) := by
          rw [hUstar w hw]; exact hz
        have hadj : G.Adj w z := (G.mem_neighborFinset w z).mp (Finset.mem_inter.mp hzmem).1
        exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z w).mpr hadj.symm, hwW⟩
      have h1 := Finset.card_le_card hsub
      omega
    · have hsub : G.neighborFinset z ∩ (Finset.univ \ (S ∪ {z})) ⊆ {y} := by
        intro w hw
        have hwW : w ∈ (Finset.univ \ (S ∪ {z})) := (Finset.mem_inter.mp hw).2
        have hwnA : w ∉ A := by
          intro hwA
          have hadj : G.Adj z w := (G.mem_neighborFinset z w).mp (Finset.mem_inter.mp hw).1
          have hzmem : z ∈ G.neighborFinset w ∩ (S ∪ {z}) :=
            Finset.mem_inter.mpr
              ⟨(G.mem_neighborFinset w z).mpr hadj.symm,
                Finset.mem_union_right _ (Finset.mem_singleton_self z)⟩
          rw [hUstar w hwA] at hzmem
          exact hz hzmem
        have hmem : w ∈ (Finset.univ \ (S ∪ {z})) \ A := Finset.mem_sdiff.mpr ⟨hwW, hwnA⟩
        exact (show w ∈ ({y} : Finset V) from by rw [← hy]; exact hmem)
      have hle1 : (G.neighborFinset z ∩ (Finset.univ \ (S ∪ {z}))).card ≤ 1 := by
        calc (G.neighborFinset z ∩ (Finset.univ \ (S ∪ {z}))).card ≤ ({y} : Finset V).card :=
              Finset.card_le_card hsub
          _ = 1 := Finset.card_singleton y
      omega
  · -- =================== some fibre is not of size 2 ===================
    have hex1 : ∃ i0 : Fin (S.card + 1), (delZ_s4_cutFiber z S f i0).card = 1 := by
      by_contra hcon
      push_neg at hcon
      have hzero : ∑ i : Fin (S.card + 1), ((delZ_s4_cutFiber z S f i).card - 2) = 0 := by
        have hdecomp : ∑ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card
            = ∑ i : Fin (S.card + 1), ((delZ_s4_cutFiber z S f i).card - 2)
              + ∑ _i : Fin (S.card + 1), (2 : ℕ) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          have h1 := hfib_pos i
          have h2 := hcon i
          omega
        have h2sum : ∑ _i : Fin (S.card + 1), (2 : ℕ) = 8 := by
          rw [Finset.sum_const, Finset.card_univ, hidx4]; norm_num
        omega
      apply hall
      intro i
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun x _ => Nat.zero_le ((delZ_s4_cutFiber z S f x).card - 2))).mp hzero i
        (Finset.mem_univ i)
      have h2 := hfib_pos i
      have h3 := hcon i
      omega
    set Sing : Finset (Fin (S.card + 1)) :=
      Finset.univ.filter (fun i => (delZ_s4_cutFiber z S f i).card = 1) with hSing
    set Ns : Finset (Fin (S.card + 1)) :=
      Finset.univ.filter (fun i => 2 ≤ (delZ_s4_cutFiber z S f i).card) with hNs
    have hsing1 : ∀ i, i ∈ Sing ↔ (delZ_s4_cutFiber z S f i).card = 1 := by
      intro i; rw [hSing]; simp
    have hns2 : ∀ i, i ∈ Ns ↔ 2 ≤ (delZ_s4_cutFiber z S f i).card := by
      intro i; rw [hNs]; simp
    have hcover : ∀ i : Fin (S.card + 1), i ∈ Sing ∨ i ∈ Ns := by
      intro i
      by_cases h : (delZ_s4_cutFiber z S f i).card = 1
      · exact Or.inl ((hsing1 i).mpr h)
      · exact Or.inr ((hns2 i).mpr (by have := hfib_pos i; omega))
    have hdisjSN : Disjoint Sing Ns := by
      rw [Finset.disjoint_left]
      intro i hi hj
      have h1 := (hsing1 i).mp hi
      have h2 := (hns2 i).mp hj
      omega
    have hunivSN : Sing ∪ Ns = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      exact hcover i
    have hpart : Sing.card + Ns.card = 4 := by
      calc Sing.card + Ns.card = (Sing ∪ Ns).card :=
            (Finset.card_union_of_disjoint hdisjSN).symm
        _ = (Finset.univ : Finset (Fin (S.card + 1))).card := by rw [hunivSN]
        _ = 4 := by rw [Finset.card_univ, hidx4]
    have hr1 : 1 ≤ Sing.card := by
      obtain ⟨i0, hi0⟩ := hex1
      exact Finset.card_pos.mpr ⟨i0, (hsing1 i0).mpr hi0⟩
    have hns1 : 1 ≤ Ns.card := by
      by_contra hcon
      have h0 : Ns.card = 0 := by omega
      have hSinguniv : Sing = Finset.univ := by
        ext i
        simp only [Finset.mem_univ, iff_true]
        rcases hcover i with h | h
        · exact h
        · rw [Finset.card_eq_zero.mp h0] at h
          exact absurd h (Finset.notMem_empty i)
      have hsum4 : ∑ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card = 4 := by
        calc ∑ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card
            = ∑ _i : Fin (S.card + 1), (1 : ℕ) := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              exact (hsing1 i).mp (by rw [hSinguniv]; exact Finset.mem_univ i)
          _ = 4 := by rw [Finset.sum_const, Finset.card_univ, hidx4]; norm_num
      omega
    set R : Finset V := Sing.biUnion (fun i => delZ_s4_cutFiber z S f i) with hR
    set UW : Finset V := Ns.biUnion (fun i => delZ_s4_cutFiber z S f i) with hUW
    have hpd : ∀ s : Finset (Fin (S.card + 1)),
        (s : Set (Fin (S.card + 1))).PairwiseDisjoint
          (fun i => delZ_s4_cutFiber z S f i) := by
      intro s i _ j _ hij
      exact delZ_s4_cutFiber_disjoint z S f (Finset.mem_univ i) (Finset.mem_univ j) hij
    have hRcard : R.card = Sing.card := by
      rw [hR, Finset.card_biUnion (hpd Sing)]
      calc ∑ i ∈ Sing, (delZ_s4_cutFiber z S f i).card = ∑ _i ∈ Sing, (1 : ℕ) :=
            Finset.sum_congr rfl (fun i hi => (hsing1 i).mp hi)
        _ = Sing.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    have hR_sub : R ⊆ (Finset.univ \ (S ∪ {z})) := by
      intro w hw
      rw [hR, Finset.mem_biUnion] at hw
      obtain ⟨i, _, hwi⟩ := hw
      exact s4w34_fib_sub z S f i hwi
    have hUW_sub : UW ⊆ (Finset.univ \ (S ∪ {z})) := by
      intro w hw
      rw [hUW, Finset.mem_biUnion] at hw
      obtain ⟨i, _, hwi⟩ := hw
      exact s4w34_fib_sub z S f i hwi
    have hR_UW_union : R ∪ UW = (Finset.univ \ (S ∪ {z})) := by
      ext w
      constructor
      · intro hw
        rcases Finset.mem_union.mp hw with h | h
        · exact hR_sub h
        · exact hUW_sub h
      · intro hw
        obtain ⟨i, hi⟩ := hcov w hw
        rcases hcover i with h | h
        · exact Finset.mem_union_left _
            (by rw [hR]; exact Finset.mem_biUnion.mpr ⟨i, h, hi⟩)
        · exact Finset.mem_union_right _
            (by rw [hUW]; exact Finset.mem_biUnion.mpr ⟨i, h, hi⟩)
    have hR_UW_disj : Disjoint R UW := by
      rw [Finset.disjoint_left]
      intro w hwR hwUW
      rw [hR, Finset.mem_biUnion] at hwR
      rw [hUW, Finset.mem_biUnion] at hwUW
      obtain ⟨i, hi, hwi⟩ := hwR
      obtain ⟨j, hj, hwj⟩ := hwUW
      have hij : i = j := s4w34_fib_eq_of_mem z S f i j w hwi hwj
      rw [hij] at hi
      have h1 := (hsing1 j).mp hi
      have h2 := (hns2 j).mp hj
      omega
    have hUWcard : UW.card = 8 - Sing.card := by
      have h1 : (R ∪ UW).card = R.card + UW.card :=
        Finset.card_union_of_disjoint hR_UW_disj
      rw [hR_UW_union, hWcard, hRcard] at h1
      omega
    have hR_neighbor : ∀ u ∈ R, G.neighborFinset u = S ∪ {z} := by
      intro u hu
      rw [hR, Finset.mem_biUnion] at hu
      obtain ⟨i, hi, hui⟩ := hu
      have hcard : (delZ_s4_cutFiber z S f i).card = 1 := (hsing1 i).mp hi
      obtain ⟨u', hu'⟩ := Finset.card_eq_one.mp hcard
      have hueq : u = u' := Finset.mem_singleton.mp (by rw [← hu']; exact hui)
      have hfi : delZ_s4_cutFiber z S f i = {u} := by rw [hu', ← hueq]
      exact s4w34_singleton_neighbor_eq G z hrest S hzS hS3 f hno i hfi
    have hR_N : ∀ t ∈ (S ∪ {z}),
        R ⊆ G.neighborFinset t ∩ (Finset.univ \ (S ∪ {z})) := by
      intro t ht u hu
      have hNu := hR_neighbor u hu
      have hmem : t ∈ G.neighborFinset u := by rw [hNu]; exact ht
      have hadj : G.Adj u t := (G.mem_neighborFinset u t).mp hmem
      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset t u).mpr hadj.symm, hR_sub hu⟩
    have hsplitWN : ∀ t ∈ (S ∪ {z}),
        G.neighborFinset t ∩ (Finset.univ \ (S ∪ {z}))
          = R ∪ (G.neighborFinset t ∩ UW) := by
      intro t ht
      ext x
      constructor
      · intro hx
        have hxW : x ∈ (Finset.univ \ (S ∪ {z})) := (Finset.mem_inter.mp hx).2
        have hxR : x ∈ R ∪ UW := by rw [hR_UW_union]; exact hxW
        rcases Finset.mem_union.mp hxR with h | h
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, h⟩)
      · intro hx
        rcases Finset.mem_union.mp hx with h | h
        · exact hR_N t ht h
        · exact Finset.mem_inter.mpr
            ⟨(Finset.mem_inter.mp h).1, hUW_sub (Finset.mem_inter.mp h).2⟩
    have hd_decomp : ∀ t ∈ (S ∪ {z}),
        (G.neighborFinset t ∩ (Finset.univ \ (S ∪ {z}))).card
          = Sing.card + (G.neighborFinset t ∩ UW).card := by
      intro t ht
      have hdisj : Disjoint R (G.neighborFinset t ∩ UW) := by
        rw [Finset.disjoint_left]
        intro x hx hx'
        exact (Finset.disjoint_left.mp hR_UW_disj) hx (Finset.mem_inter.mp hx').2
      rw [hsplitWN t ht, Finset.card_union_of_disjoint hdisj, hRcard]
    have hpair : ∀ t t' : V, t ∈ (S ∪ {z}) → t' ∈ (S ∪ {z}) → t ≠ t' →
        ((G.neighborFinset t ∩ UW) ∪ (G.neighborFinset t' ∩ UW)).card
          ≤ 6 - Sing.card := by
      intro t t' ht ht' htt'
      obtain ⟨j0, hj0⟩ := Finset.card_pos.mp (by omega : 0 < Sing.card)
      have hj0c : (delZ_s4_cutFiber z S f j0).card = 1 := (hsing1 j0).mp hj0
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hj0c
      have hpu := s4w34_pair_union G z hrest S hzS hS3 f hno hno3 j0 u hu t t' ht ht' htt'
      have heq : (G.neighborFinset t ∩ (Finset.univ \ (S ∪ {z})))
            ∪ (G.neighborFinset t' ∩ (Finset.univ \ (S ∪ {z})))
          = R ∪ ((G.neighborFinset t ∩ UW) ∪ (G.neighborFinset t' ∩ UW)) := by
        rw [hsplitWN t ht, hsplitWN t' ht']
        ext x
        simp only [Finset.mem_union]
        tauto
      have hdisj : Disjoint R ((G.neighborFinset t ∩ UW) ∪ (G.neighborFinset t' ∩ UW)) := by
        rw [Finset.disjoint_left]
        intro x hx hx'
        rcases Finset.mem_union.mp hx' with h | h
        · exact (Finset.disjoint_left.mp hR_UW_disj) hx (Finset.mem_inter.mp h).2
        · exact (Finset.disjoint_left.mp hR_UW_disj) hx (Finset.mem_inter.mp h).2
      rw [heq, Finset.card_union_of_disjoint hdisj, hRcard] at hpu
      omega
    have haz : (G.neighborFinset z ∩ UW).card ≤ 3 - Sing.card := by
      have hdzle : (G.neighborFinset z ∩ (Finset.univ \ (S ∪ {z}))).card ≤ 3 := by
        have h1 : (G.neighborFinset z ∩ (Finset.univ \ (S ∪ {z}))).card
            ≤ (G.neighborFinset z).card := Finset.card_le_card Finset.inter_subset_left
        have h2 : (G.neighborFinset z).card = G.degree z :=
          (G.card_neighborFinset_eq_degree z).symm
        omega
      have hd := hd_decomp z (Finset.mem_union_right _ (Finset.mem_singleton_self z))
      omega
    have has_le : ∀ s ∈ S, (G.neighborFinset s ∩ UW).card ≤ 6 - Sing.card := by
      intro s hs
      obtain ⟨s', hs', hsne⟩ : ∃ s' ∈ S, s' ≠ s := by
        by_contra hcon
        push_neg at hcon
        have hsub : S ⊆ {s} := fun x hx => Finset.mem_singleton.mpr (hcon x hx)
        have hc := Finset.card_le_card hsub
        rw [Finset.card_singleton, hS3] at hc
        omega
      have h1 := hpair s s' (Finset.mem_union_left _ hs) (Finset.mem_union_left _ hs')
        (Ne.symm hsne)
      calc (G.neighborFinset s ∩ UW).card
          ≤ ((G.neighborFinset s ∩ UW) ∪ (G.neighborFinset s' ∩ UW)).card :=
            Finset.card_le_card Finset.subset_union_left
        _ ≤ 6 - Sing.card := h1
    have hlow : ∀ s : Finset (Fin (S.card + 1)), s ⊆ Ns →
        ∑ i ∈ s, (delZ_s4_cutFiber z S f i).card * (5 - (delZ_s4_cutFiber z S f i).card)
          ≤ ∑ w ∈ s.biUnion (fun i => delZ_s4_cutFiber z S f i),
              (G.neighborFinset w ∩ (S ∪ {z})).card := by
      intro s hs
      rw [Finset.sum_biUnion (hpd s)]
      refine Finset.sum_le_sum (fun i hi => ?_)
      have hsz : 2 ≤ (delZ_s4_cutFiber z S f i).card := (hns2 i).mp (hs hi)
      have hsz5 : (delZ_s4_cutFiber z S f i).card ≤ 5 := by
        have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin (S.card + 1)))
          (fun j => (delZ_s4_cutFiber z S f j).card) (Finset.mem_univ i)
        have hQ : ((Finset.univ : Finset (Fin (S.card + 1))).erase i).card = 3 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, hidx4]
        have hge : 3 ≤ ∑ j ∈ (Finset.univ : Finset (Fin (S.card + 1))).erase i,
            (delZ_s4_cutFiber z S f j).card := by
          calc 3 = ∑ _j ∈ (Finset.univ : Finset (Fin (S.card + 1))).erase i, (1 : ℕ) := by
                rw [Finset.sum_const, smul_eq_mul, mul_one, hQ]
            _ ≤ _ := Finset.sum_le_sum (fun j _ => hfib_pos j)
        omega
      calc (delZ_s4_cutFiber z S f i).card * (5 - (delZ_s4_cutFiber z S f i).card)
          = ∑ _w ∈ delZ_s4_cutFiber z S f i,
              (5 - (delZ_s4_cutFiber z S f i).card) := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ w ∈ delZ_s4_cutFiber z S f i, (G.neighborFinset w ∩ (S ∪ {z})).card := by
            refine Finset.sum_le_sum (fun w hw => ?_)
            have hsplit := s4w34_deg_split G z S f hno i hw
            have hr : (G.neighborFinset w ∩ delZ_s4_cutFiber z S f i).card
                ≤ (delZ_s4_cutFiber z S f i).card - 1 := by
              have hsub : G.neighborFinset w ∩ delZ_s4_cutFiber z S f i
                  ⊆ (delZ_s4_cutFiber z S f i).erase w := by
                intro x hx
                refine Finset.mem_erase.mpr ⟨?_, (Finset.mem_inter.mp hx).2⟩
                intro hxw
                rw [hxw] at hx
                exact G.loopless.irrefl w
                  ((G.mem_neighborFinset w w).mp (Finset.mem_inter.mp hx).1)
              calc (G.neighborFinset w ∩ delZ_s4_cutFiber z S f i).card
                  ≤ ((delZ_s4_cutFiber z S f i).erase w).card := Finset.card_le_card hsub
                _ = (delZ_s4_cutFiber z S f i).card - 1 := Finset.card_erase_of_mem hw
            have hwW : w ∈ (Finset.univ \ (S ∪ {z})) := hfib_sub i hw
            have hdeg : 4 ≤ G.degree w := hrest w ((hmemW w).mp hwW).1
            omega
    have hdc2 : ∑ t ∈ (S ∪ {z}), (G.neighborFinset t ∩ UW).card
        = ∑ w ∈ UW, (G.neighborFinset w ∩ (S ∪ {z})).card :=
      s4w34_sum_double G (S ∪ {z}) UW
    have hsplit2 : ∀ X : Finset V, ∑ t ∈ (S ∪ {z}), (G.neighborFinset t ∩ X).card
        = (G.neighborFinset z ∩ X).card + ∑ s ∈ S, (G.neighborFinset s ∩ X).card := by
      intro X
      have hTeq : (S ∪ {z}) = insert z S := by rw [Finset.insert_eq, Finset.union_comm]
      rw [hTeq, Finset.sum_insert hzS]
    have hNs_sum : ∑ i ∈ Ns, (delZ_s4_cutFiber z S f i).card = 8 - Sing.card := by
      have h1 : ∑ i ∈ Sing, (delZ_s4_cutFiber z S f i).card = Sing.card := by
        calc ∑ i ∈ Sing, (delZ_s4_cutFiber z S f i).card = ∑ _i ∈ Sing, (1 : ℕ) :=
              Finset.sum_congr rfl (fun i hi => (hsing1 i).mp hi)
          _ = Sing.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      have h2 : ∑ i ∈ Sing, (delZ_s4_cutFiber z S f i).card
          + ∑ i ∈ Ns, (delZ_s4_cutFiber z S f i).card = 8 := by
        rw [← Finset.sum_union hdisjSN, hunivSN]
        exact hsum
      omega
    rcases (by omega : Sing.card = 1 ∨ Sing.card = 2 ∨ Sing.card = 3)
      with hr1 | hr2 | hr3
    · -- ============ r = 1: fibre sizes (3,2,2,1) ============
      have hNs3 : Ns.card = 3 := by omega
      obtain ⟨i1, i2, i3, h12, h13, h23, hNseq⟩ := Finset.card_eq_three.mp hNs3
      have hi1 : i1 ∈ Ns := by rw [hNseq]; simp
      have hi2 : i2 ∈ Ns := by rw [hNseq]; simp
      have hi3 : i3 ∈ Ns := by rw [hNseq]; simp
      have hsumNs : ∑ i ∈ Ns, (delZ_s4_cutFiber z S f i).card = 7 := by omega
      have hsum3 : (delZ_s4_cutFiber z S f i1).card + (delZ_s4_cutFiber z S f i2).card
          + (delZ_s4_cutFiber z S f i3).card = 7 := by
        rw [hNseq, Finset.sum_insert (by simp [h12, h13]),
          Finset.sum_insert (by simp [h23]), Finset.sum_singleton] at hsumNs
        omega
      have ha2 : 2 ≤ (delZ_s4_cutFiber z S f i1).card := (hns2 i1).mp hi1
      have hb2 : 2 ≤ (delZ_s4_cutFiber z S f i2).card := (hns2 i2).mp hi2
      have hc2 : 2 ≤ (delZ_s4_cutFiber z S f i3).card := (hns2 i3).mp hi3
      have hterm : ∑ i ∈ Ns, (delZ_s4_cutFiber z S f i).card
            * (5 - (delZ_s4_cutFiber z S f i).card) = 18 := by
        rw [hNseq, Finset.sum_insert (by simp [h12, h13]),
          Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
        exact s4w34_arith_a _ _ _ ha2 hb2 hc2 hsum3
      have hlow1 := hlow Ns (fun i hi => hi)
      rw [hterm] at hlow1
      rw [← hUW] at hlow1
      have haz2 : (G.neighborFinset z ∩ UW).card ≤ 2 := by omega
      have hSsum : ∑ s ∈ S, (G.neighborFinset s ∩ UW).card ≤ 15 := by
        calc ∑ s ∈ S, (G.neighborFinset s ∩ UW).card
            ≤ ∑ _s ∈ S, (5 : ℕ) := Finset.sum_le_sum (fun s hs => by
              have := has_le s hs; omega)
          _ = 15 := by rw [Finset.sum_const, hS3]; norm_num
      have hsp := hsplit2 UW
      omega
    · -- ============ r = 2: fibre sizes (4,2,1,1) or (3,3,1,1) ============
      have hNs2eq : Ns.card = 2 := by omega
      obtain ⟨i1, i2, h12, hNseq⟩ := Finset.card_eq_two.mp hNs2eq
      have hi1 : i1 ∈ Ns := by rw [hNseq]; simp
      have hi2 : i2 ∈ Ns := by rw [hNseq]; simp
      have hsumNs : ∑ i ∈ Ns, (delZ_s4_cutFiber z S f i).card = 6 := by omega
      have hsum2 : (delZ_s4_cutFiber z S f i1).card + (delZ_s4_cutFiber z S f i2).card = 6 := by
        rw [hNseq, Finset.sum_pair h12] at hsumNs
        exact hsumNs
      have ha2 : 2 ≤ (delZ_s4_cutFiber z S f i1).card := (hns2 i1).mp hi1
      have hb2 : 2 ≤ (delZ_s4_cutFiber z S f i2).card := (hns2 i2).mp hi2
      have hUW_eq : UW = delZ_s4_cutFiber z S f i1 ∪ delZ_s4_cutFiber z S f i2 := by
        rw [hUW, hNseq]
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_union]
        constructor
        · rintro ⟨i, rfl | rfl, hx⟩
          · exact Or.inl hx
          · exact Or.inr hx
        · rintro (hx | hx)
          · exact ⟨i1, Or.inl rfl, hx⟩
          · exact ⟨i2, Or.inr rfl, hx⟩
      have hUWcard6 : UW.card = 6 := by omega
      have he_ge_i : ∀ (i : Fin (S.card + 1)) (w : V), w ∈ delZ_s4_cutFiber z S f i →
          5 - (delZ_s4_cutFiber z S f i).card
            ≤ (G.neighborFinset w ∩ (S ∪ {z})).card := by
        intro i w hw
        have hsplit := s4w34_deg_split G z S f hno i hw
        have hr : (G.neighborFinset w ∩ delZ_s4_cutFiber z S f i).card
            ≤ (delZ_s4_cutFiber z S f i).card - 1 := by
          have hsub : G.neighborFinset w ∩ delZ_s4_cutFiber z S f i
              ⊆ (delZ_s4_cutFiber z S f i).erase w := by
            intro x hx
            refine Finset.mem_erase.mpr ⟨?_, (Finset.mem_inter.mp hx).2⟩
            intro hxw
            rw [hxw] at hx
            exact G.loopless.irrefl w
              ((G.mem_neighborFinset w w).mp (Finset.mem_inter.mp hx).1)
          calc (G.neighborFinset w ∩ delZ_s4_cutFiber z S f i).card
              ≤ ((delZ_s4_cutFiber z S f i).erase w).card := Finset.card_le_card hsub
            _ = (delZ_s4_cutFiber z S f i).card - 1 := Finset.card_erase_of_mem hw
        have hwW : w ∈ (Finset.univ \ (S ∪ {z})) := hfib_sub i hw
        have hdeg : 4 ≤ G.degree w := hrest w ((hmemW w).mp hwW).1
        have hszpos : 1 ≤ (delZ_s4_cutFiber z S f i).card := Finset.card_pos.mpr ⟨w, hw⟩
        omega
      have hlow_i : ∀ i : Fin (S.card + 1),
          (delZ_s4_cutFiber z S f i).card * (5 - (delZ_s4_cutFiber z S f i).card)
            ≤ ∑ w ∈ delZ_s4_cutFiber z S f i, (G.neighborFinset w ∩ (S ∪ {z})).card := by
        intro i
        calc (delZ_s4_cutFiber z S f i).card * (5 - (delZ_s4_cutFiber z S f i).card)
            = ∑ _w ∈ delZ_s4_cutFiber z S f i, (5 - (delZ_s4_cutFiber z S f i).card) := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ _ := Finset.sum_le_sum (fun w hw => he_ge_i i w hw)
      have hsumUW_eq : ∑ w ∈ UW, (G.neighborFinset w ∩ (S ∪ {z})).card
          = ∑ w ∈ delZ_s4_cutFiber z S f i1, (G.neighborFinset w ∩ (S ∪ {z})).card
            + ∑ w ∈ delZ_s4_cutFiber z S f i2, (G.neighborFinset w ∩ (S ∪ {z})).card := by
        rw [hUW_eq, Finset.sum_union (hfib_disj i1 i2 h12)]
      have hlow2 : 10 ≤ ∑ w ∈ UW, (G.neighborFinset w ∩ (S ∪ {z})).card := by
        have h1 := hlow_i i1
        have h2 := hlow_i i2
        have hge := s4w34_arith_b _ _ ha2 hb2 hsum2
        omega
      have hz1 : (G.neighborFinset z ∩ UW).card ≤ 1 := by have := haz; omega
      by_cases hbig : ∃ s ∈ S, (G.neighborFinset s ∩ UW).card = 4
      · -- ---- some |A_s| = 4 ----
        obtain ⟨s0, hs0, hs0card⟩ := hbig
        have hAsub : ∀ t ∈ (S ∪ {z}), G.neighborFinset t ∩ UW ⊆ G.neighborFinset s0 ∩ UW := by
          intro t ht
          by_cases hts : t = s0
          · rw [hts]
          · have hle := hpair t s0 ht (Finset.mem_union_left _ hs0) hts
            have h1 : (G.neighborFinset t ∩ UW) ∪ (G.neighborFinset s0 ∩ UW)
                = G.neighborFinset s0 ∩ UW := by
              exact (Finset.eq_of_subset_of_card_le Finset.subset_union_right
                (by rw [hs0card]; omega)).symm
            intro x hx
            have hmem : x ∈ (G.neighborFinset t ∩ UW) ∪ (G.neighborFinset s0 ∩ UW) :=
              Finset.mem_union_left _ hx
            rw [h1] at hmem
            exact hmem
        have hcarddiff : (UW \ (G.neighborFinset s0 ∩ UW)).card = 2 := by
          rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hUWcard6, hs0card]
        obtain ⟨w, hw⟩ := Finset.card_pos.mp
          (by omega : 0 < (UW \ (G.neighborFinset s0 ∩ UW)).card)
        have hwUW : w ∈ UW := (Finset.mem_sdiff.mp hw).1
        have hwnA : w ∉ G.neighborFinset s0 ∩ UW := (Finset.mem_sdiff.mp hw).2
        have he0 : (G.neighborFinset w ∩ (S ∪ {z})).card = 0 := by
          apply Finset.card_eq_zero.mpr
          apply Finset.eq_empty_of_forall_notMem
          intro x hx
          rw [Finset.mem_inter] at hx
          exact hwnA (hAsub x hx.2
            (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x w).mpr
              ((G.mem_neighborFinset w x).mp hx.1).symm, hwUW⟩))
        have hwf : ∃ i ∈ Ns, w ∈ delZ_s4_cutFiber z S f i := by
          rw [hUW, Finset.mem_biUnion] at hwUW
          exact hwUW
        obtain ⟨i, hi, hwi⟩ := hwf
        have hszle4 : (delZ_s4_cutFiber z S f i).card ≤ 4 := by
          have hi12 : i = i1 ∨ i = i2 := by
            rw [hNseq] at hi
            simpa using hi
          rcases hi12 with h | h <;> rw [h] <;> omega
        have hsplit := s4w34_deg_split G z S f hno i hwi
        have hrle : (G.neighborFinset w ∩ delZ_s4_cutFiber z S f i).card
            ≤ (delZ_s4_cutFiber z S f i).card - 1 := by
          have hsub : G.neighborFinset w ∩ delZ_s4_cutFiber z S f i
              ⊆ (delZ_s4_cutFiber z S f i).erase w := by
            intro x hx
            refine Finset.mem_erase.mpr ⟨?_, (Finset.mem_inter.mp hx).2⟩
            intro hxw
            rw [hxw] at hx
            exact G.loopless.irrefl w
              ((G.mem_neighborFinset w w).mp (Finset.mem_inter.mp hx).1)
          calc (G.neighborFinset w ∩ delZ_s4_cutFiber z S f i).card
              ≤ ((delZ_s4_cutFiber z S f i).erase w).card := Finset.card_le_card hsub
            _ = (delZ_s4_cutFiber z S f i).card - 1 := Finset.card_erase_of_mem hwi
        have hwW : w ∈ (Finset.univ \ (S ∪ {z})) := hUW_sub hwUW
        have hdeg : 4 ≤ G.degree w := hrest w ((hmemW w).mp hwW).1
        omega
      · -- ---- all |A_s| ≤ 3 ----
        have has3 : ∀ s ∈ S, (G.neighborFinset s ∩ UW).card = 3 := by
          have hle3 : ∀ s ∈ S, (G.neighborFinset s ∩ UW).card ≤ 3 := by
            intro s hs
            by_contra hcon
            exact hbig ⟨s, hs, by have := has_le s hs; omega⟩
          have hsum9 : ∑ s ∈ S, (G.neighborFinset s ∩ UW).card = 9 := by
            have h1 : ∑ s ∈ S, (G.neighborFinset s ∩ UW).card ≤ 9 := by
              calc ∑ s ∈ S, (G.neighborFinset s ∩ UW).card ≤ ∑ _s ∈ S, (3 : ℕ) :=
                    Finset.sum_le_sum hle3
                _ = 9 := by rw [Finset.sum_const, hS3]; norm_num
            have hsp := hsplit2 UW
            omega
          intro s hs
          have hsplit := Finset.add_sum_erase S
            (fun s => (G.neighborFinset s ∩ UW).card) hs
          have hrest : ∑ s' ∈ S.erase s, (G.neighborFinset s' ∩ UW).card ≤ 6 := by
            calc ∑ s' ∈ S.erase s, (G.neighborFinset s' ∩ UW).card
                ≤ ∑ _s' ∈ S.erase s, (3 : ℕ) :=
                  Finset.sum_le_sum (fun s' hs' => hle3 s' (Finset.mem_of_mem_erase hs'))
              _ = 6 := by
                rw [Finset.sum_const, Finset.card_erase_of_mem hs, hS3]; norm_num
          have h1 := hle3 s hs
          omega
        have hsumS9 : ∑ s ∈ S, (G.neighborFinset s ∩ UW).card = 9 := by
          rw [Finset.sum_congr rfl has3]
          rw [Finset.sum_const, hS3]; norm_num
        have hsumUW10 : ∑ w ∈ UW, (G.neighborFinset w ∩ (S ∪ {z})).card = 10 := by
          have h1 : ∑ w ∈ UW, (G.neighborFinset w ∩ (S ∪ {z})).card
              = (G.neighborFinset z ∩ UW).card
                + ∑ s ∈ S, (G.neighborFinset s ∩ UW).card := by
            rw [← hdc2]; exact hsplit2 UW
          omega
        have hsum_i1 : ∑ w ∈ delZ_s4_cutFiber z S f i1,
              (G.neighborFinset w ∩ (S ∪ {z})).card
            = (delZ_s4_cutFiber z S f i1).card * (5 - (delZ_s4_cutFiber z S f i1).card) := by
          have h1 := hlow_i i1
          have h2 := hlow_i i2
          have hge := s4w34_arith_b _ _ ha2 hb2 hsum2
          have hS12 : ∑ w ∈ delZ_s4_cutFiber z S f i1,
                (G.neighborFinset w ∩ (S ∪ {z})).card
              + ∑ w ∈ delZ_s4_cutFiber z S f i2, (G.neighborFinset w ∩ (S ∪ {z})).card = 10 := by
            rw [← hsumUW_eq]; exact hsumUW10
          omega
        have hsum_i2 : ∑ w ∈ delZ_s4_cutFiber z S f i2,
              (G.neighborFinset w ∩ (S ∪ {z})).card
            = (delZ_s4_cutFiber z S f i2).card * (5 - (delZ_s4_cutFiber z S f i2).card) := by
          have h1 := hlow_i i1
          have h2 := hlow_i i2
          have hge := s4w34_arith_b _ _ ha2 hb2 hsum2
          have hS12 : ∑ w ∈ delZ_s4_cutFiber z S f i1,
                (G.neighborFinset w ∩ (S ∪ {z})).card
              + ∑ w ∈ delZ_s4_cutFiber z S f i2, (G.neighborFinset w ∩ (S ∪ {z})).card = 10 := by
            rw [← hsumUW_eq]; exact hsumUW10
          omega
        have he_i1 : ∀ w ∈ delZ_s4_cutFiber z S f i1,
            (G.neighborFinset w ∩ (S ∪ {z})).card = 5 - (delZ_s4_cutFiber z S f i1).card := by
          intro w hw
          have hzero : ∑ x ∈ delZ_s4_cutFiber z S f i1,
              ((G.neighborFinset x ∩ (S ∪ {z})).card
                - (5 - (delZ_s4_cutFiber z S f i1).card)) = 0 := by
            have hdecomp : ∑ x ∈ delZ_s4_cutFiber z S f i1,
                  (G.neighborFinset x ∩ (S ∪ {z})).card
                = ∑ x ∈ delZ_s4_cutFiber z S f i1,
                    ((G.neighborFinset x ∩ (S ∪ {z})).card
                      - (5 - (delZ_s4_cutFiber z S f i1).card))
                  + ∑ _x ∈ delZ_s4_cutFiber z S f i1,
                      (5 - (delZ_s4_cutFiber z S f i1).card) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl (fun x hx => ?_)
              have := he_ge_i i1 x hx
              omega
            have h2sum : ∑ _x ∈ delZ_s4_cutFiber z S f i1,
                  (5 - (delZ_s4_cutFiber z S f i1).card)
                = (delZ_s4_cutFiber z S f i1).card
                  * (5 - (delZ_s4_cutFiber z S f i1).card) := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm]
            omega
          have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => Nat.zero_le _)).mp hzero w hw
          have h2 := he_ge_i i1 w hw
          omega
        have he_i2 : ∀ w ∈ delZ_s4_cutFiber z S f i2,
            (G.neighborFinset w ∩ (S ∪ {z})).card = 5 - (delZ_s4_cutFiber z S f i2).card := by
          intro w hw
          have hzero : ∑ x ∈ delZ_s4_cutFiber z S f i2,
              ((G.neighborFinset x ∩ (S ∪ {z})).card
                - (5 - (delZ_s4_cutFiber z S f i2).card)) = 0 := by
            have hdecomp : ∑ x ∈ delZ_s4_cutFiber z S f i2,
                  (G.neighborFinset x ∩ (S ∪ {z})).card
                = ∑ x ∈ delZ_s4_cutFiber z S f i2,
                    ((G.neighborFinset x ∩ (S ∪ {z})).card
                      - (5 - (delZ_s4_cutFiber z S f i2).card))
                  + ∑ _x ∈ delZ_s4_cutFiber z S f i2,
                      (5 - (delZ_s4_cutFiber z S f i2).card) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl (fun x hx => ?_)
              have := he_ge_i i2 x hx
              omega
            have h2sum : ∑ _x ∈ delZ_s4_cutFiber z S f i2,
                  (5 - (delZ_s4_cutFiber z S f i2).card)
                = (delZ_s4_cutFiber z S f i2).card
                  * (5 - (delZ_s4_cutFiber z S f i2).card) := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm]
            omega
          have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => Nat.zero_le _)).mp hzero w hw
          have h2 := he_ge_i i2 w hw
          omega
        have he_exact : ∀ (i : Fin (S.card + 1)) (w : V), w ∈ delZ_s4_cutFiber z S f i →
            (G.neighborFinset w ∩ (S ∪ {z})).card = 5 - (delZ_s4_cutFiber z S f i).card := by
          intro i w hw
          by_cases hi : i ∈ Ns
          · have hi12 : i = i1 ∨ i = i2 := by
              rw [hNseq] at hi
              simpa using hi
            rcases hi12 with rfl | rfl
            · exact he_i1 w hw
            · exact he_i2 w hw
          · have hiSing : i ∈ Sing := by
              rcases hcover i with h | h
              · exact h
              · exact absurd h hi
            have hwR : w ∈ R := by
              rw [hR]; exact Finset.mem_biUnion.mpr ⟨i, hiSing, hw⟩
            have hN : G.neighborFinset w = S ∪ {z} := hR_neighbor w hwR
            have hsz1 : (delZ_s4_cutFiber z S f i).card = 1 := (hsing1 i).mp hiSing
            rw [hN, Finset.inter_self, hTcard, hsz1]
        have hpat : (delZ_s4_cutFiber z S f i1).card = 2 ∧ (delZ_s4_cutFiber z S f i2).card = 4
            ∨ (delZ_s4_cutFiber z S f i1).card = 4 ∧ (delZ_s4_cutFiber z S f i2).card = 2 := by
          have h10 : (delZ_s4_cutFiber z S f i1).card * (5 - (delZ_s4_cutFiber z S f i1).card)
              + (delZ_s4_cutFiber z S f i2).card * (5 - (delZ_s4_cutFiber z S f i2).card) = 10 := by
            have h1 := hlow_i i1
            have h2 := hlow_i i2
            omega
          exact s4w34_arith_b24' _ _ ha2 hb2 hsum2 h10
        obtain ⟨i2f, i4f, h24ne, hNseq24, hsz2, hsz4⟩ : ∃ i2f i4f : Fin (S.card + 1),
            i2f ≠ i4f ∧ Ns = {i2f, i4f} ∧ (delZ_s4_cutFiber z S f i2f).card = 2
              ∧ (delZ_s4_cutFiber z S f i4f).card = 4 := by
          rcases hpat with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨i1, i2, h12, hNseq, h1, h2⟩
          · refine ⟨i2, i1, h12.symm, ?_, h2, h1⟩
            rw [hNseq, Finset.pair_comm]
        have hUW_eq24 : UW = delZ_s4_cutFiber z S f i2f ∪ delZ_s4_cutFiber z S f i4f := by
          rw [hUW, hNseq24]
          ext x
          simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
            Finset.mem_union]
          constructor
          · rintro ⟨i, rfl | rfl, hx⟩
            · exact Or.inl hx
            · exact Or.inr hx
          · rintro (hx | hx)
            · exact ⟨i2f, Or.inl rfl, hx⟩
            · exact ⟨i4f, Or.inr rfl, hx⟩
        have he2 : ∀ w ∈ delZ_s4_cutFiber z S f i2f,
            (G.neighborFinset w ∩ (S ∪ {z})).card = 3 := by
          intro w hw; have := he_exact i2f w hw; omega
        have he4 : ∀ w ∈ delZ_s4_cutFiber z S f i4f,
            (G.neighborFinset w ∩ (S ∪ {z})).card = 1 := by
          intro w hw; have := he_exact i4f w hw; omega
        have haz1 : (G.neighborFinset z ∩ UW).card = 1 := by
          have h1 : ∑ w ∈ UW, (G.neighborFinset w ∩ (S ∪ {z})).card
              = (G.neighborFinset z ∩ UW).card
                + ∑ s ∈ S, (G.neighborFinset s ∩ UW).card := by
            rw [← hdc2]; exact hsplit2 UW
          omega
        -- `A_z = {y}`
        obtain ⟨y, hyeq⟩ := Finset.card_eq_one.mp haz1
        have hyUW : y ∈ UW := by
          have h : y ∈ G.neighborFinset z ∩ UW := by
            rw [hyeq]; exact Finset.mem_singleton_self y
          exact (Finset.mem_inter.mp h).2
        have hzy : G.Adj y z := by
          have h : y ∈ G.neighborFinset z ∩ UW := by
            rw [hyeq]; exact Finset.mem_singleton_self y
          exact ((G.mem_neighborFinset z y).mp (Finset.mem_inter.mp h).1).symm
        have hzY : ∀ w ∈ UW, (w ∈ G.neighborFinset z ↔ w = y) := by
          intro w hw
          constructor
          · intro h
            have hmem : w ∈ G.neighborFinset z ∩ UW := Finset.mem_inter.mpr ⟨h, hw⟩
            rw [hyeq] at hmem
            exact Finset.mem_singleton.mp hmem
          · intro h
            rw [h]
            exact (G.mem_neighborFinset z y).mpr hzy.symm
        have he_split : ∀ w ∈ UW, (G.neighborFinset w ∩ (S ∪ {z})).card
            = (G.neighborFinset w ∩ S).card + (if w = y then 1 else 0) := by
          intro w hw
          have h1 : G.neighborFinset w ∩ (S ∪ {z})
              = (G.neighborFinset w ∩ S) ∪ (G.neighborFinset w ∩ {z}) := by
            rw [← Finset.inter_union_distrib_left]
          have hdisj : Disjoint (G.neighborFinset w ∩ S) (G.neighborFinset w ∩ {z}) := by
            rw [Finset.disjoint_left]
            intro x hx hx'
            have hxS : x ∈ S := (Finset.mem_inter.mp hx).2
            have hxz : x = z :=
              Finset.mem_singleton.mp (Finset.mem_inter.mp hx').2
            rw [hxz] at hxS
            exact hzS hxS
          have h2 : (G.neighborFinset w ∩ ({z} : Finset V)).card
              = if w = y then 1 else 0 := by
            by_cases hwy : w = y
            · have hadj : G.Adj w z := by rw [hwy]; exact hzy
              rw [if_pos hwy]
              have heq : G.neighborFinset w ∩ ({z} : Finset V) = {z} := by
                apply Finset.Subset.antisymm Finset.inter_subset_right
                intro x hx
                rw [Finset.mem_singleton] at hx
                rw [hx]
                exact Finset.mem_inter.mpr
                  ⟨(G.mem_neighborFinset w z).mpr hadj, Finset.mem_singleton_self z⟩
              rw [heq, Finset.card_singleton]
            · rw [if_neg hwy]
              have hno : z ∉ G.neighborFinset w := by
                intro h
                have hadj : G.Adj w z := (G.mem_neighborFinset w z).mp h
                have hmem : w ∈ G.neighborFinset z ∩ UW :=
                  Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z w).mpr hadj.symm, hw⟩
                exact hwy ((hzY w hw).mp (Finset.mem_inter.mp hmem).1)
              apply Finset.card_eq_zero.mpr
              apply Finset.eq_empty_of_forall_notMem
              intro x hx
              have hxz : x = z := Finset.mem_singleton.mp (Finset.mem_inter.mp hx).2
              rw [hxz] at hx
              exact hno (Finset.mem_inter.mp hx).1
          rw [h1, Finset.card_union_of_disjoint hdisj, h2]
        have hy_cases : y ∈ delZ_s4_cutFiber z S f i2f ∨ y ∈ delZ_s4_cutFiber z S f i4f := by
          have h : y ∈ delZ_s4_cutFiber z S f i2f ∪ delZ_s4_cutFiber z S f i4f := by
            rw [← hUW_eq24]; exact hyUW
          exact Finset.mem_union.mp h
        rcases hy_cases with hy2 | hy4
        · -- ---- y is in the 2-fibre ----
          -- split the fibre into {y, y'}
          have hcarderase : ((delZ_s4_cutFiber z S f i2f).erase y).card = 1 := by
            rw [Finset.card_erase_of_mem hy2, hsz2]
          obtain ⟨y', hy'eq⟩ := Finset.card_eq_one.mp hcarderase
          have hy'erase : y' ∈ (delZ_s4_cutFiber z S f i2f).erase y := by
            rw [hy'eq]; exact Finset.mem_singleton_self y'
          have hy'mem : y' ∈ delZ_s4_cutFiber z S f i2f := (Finset.mem_erase.mp hy'erase).2
          have hy'ne : y' ≠ y := (Finset.mem_erase.mp hy'erase).1
          have hy'UW : y' ∈ UW := by
            rw [hUW_eq24]; exact Finset.mem_union_left _ hy'mem
          have hfib2 : delZ_s4_cutFiber z S f i2f = {y, y'} := by
            ext x
            constructor
            · intro hx
              by_cases h : x = y
              · rw [h]; exact Finset.mem_insert.mpr (Or.inl rfl)
              · have hmem : x ∈ (delZ_s4_cutFiber z S f i2f).erase y :=
                  Finset.mem_erase.mpr ⟨h, hx⟩
                rw [hy'eq, Finset.mem_singleton] at hmem
                exact Finset.mem_insert.mpr (Or.inr (by rw [Finset.mem_singleton]; exact hmem))
            · intro hx
              rcases Finset.mem_insert.mp hx with h' | h'
              · rw [h']; exact hy2
              · rw [Finset.mem_singleton] at h'; rw [h']; exact hy'mem
          -- `y'` is adjacent to every `s ∈ S`
          have hy'S : G.neighborFinset y' ∩ S = S := by
            have hnotz : ¬ G.Adj y' z := by
              intro hadj
              have hmem : y' ∈ G.neighborFinset z ∩ UW :=
                Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z y').mpr hadj.symm, hy'UW⟩
              have h1 := (hzY y' hy'UW).mp (Finset.mem_inter.mp hmem).1
              exact hy'ne h1
            have hsp := he_split y' hy'UW
            have hif : (if y' = y then (1:ℕ) else 0) = 0 := if_neg hy'ne
            rw [hif, Nat.add_zero] at hsp
            have h3 : (G.neighborFinset y' ∩ S).card = 3 := by
              rw [← hsp]; exact he2 y' hy'mem
            apply Finset.eq_of_subset_of_card_le Finset.inter_subset_right
            rw [h3, hS3]
          -- `y` has exactly 2 S-neighbours
          have hyS2 : (G.neighborFinset y ∩ S).card = 2 := by
            have hsp := he_split y hyUW
            rw [if_pos rfl] at hsp
            have h3 : (G.neighborFinset y ∩ (S ∪ {z})).card = 3 := he2 y hy2
            omega
          -- some s3 with `y ∉ A_{s3}`, and some s1 ≠ s3 with `y ∈ A_{s1}`
          obtain ⟨s3, hs3, hs3y⟩ : ∃ s3 ∈ S, ¬ G.Adj s3 y := by
            by_contra hcon
            push_neg at hcon
            have hsub : S ⊆ G.neighborFinset y ∩ S := fun s hs =>
              Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y s).mpr (hcon s hs).symm, hs⟩
            have hc := Finset.card_le_card hsub
            rw [hS3, hyS2] at hc
            omega
          obtain ⟨s1, hs1, hs1y, hs1ne⟩ : ∃ s1 ∈ S, G.Adj s1 y ∧ s1 ≠ s3 := by
            have hpos : 0 < (G.neighborFinset y ∩ S).card := by omega
            obtain ⟨s1, hs1⟩ := Finset.card_pos.mp hpos
            obtain ⟨hys1, hs1S⟩ := Finset.mem_inter.mp hs1
            refine ⟨s1, hs1S, (G.mem_neighborFinset y s1).mp hys1 |>.symm, ?_⟩
            intro heq
            rw [heq] at hys1
            exact hs3y ((G.mem_neighborFinset y s3).mp hys1).symm
          -- `A_{s1} ∩ A_{s3} ⊆ {y'}`
          have hinter_sub : G.neighborFinset s1 ∩ UW ∩ (G.neighborFinset s3 ∩ UW)
              ⊆ {y'} := by
            intro x hx
            rw [Finset.mem_inter] at hx
            obtain ⟨hx1, hx3⟩ := hx
            have hxU : x ∈ UW := (Finset.mem_inter.mp hx1).2
            have hx1n : x ∈ G.neighborFinset s1 := (Finset.mem_inter.mp hx1).1
            have hx3n : x ∈ G.neighborFinset s3 := (Finset.mem_inter.mp hx3).1
            have hxU' : x ∈ delZ_s4_cutFiber z S f i2f ∪ delZ_s4_cutFiber z S f i4f := by
              rw [← hUW_eq24]; exact hxU
            rcases Finset.mem_union.mp hxU' with h2 | h4
            · -- x in the 2-fibre: x = y or x = y'
              have hxy : x = y ∨ x = y' := by
                have : x ∈ ({y, y'} : Finset V) := by rw [← hfib2]; exact h2
                simpa using this
              rcases hxy with h | h
              · exfalso
                rw [h] at hx3n
                exact hs3y ((G.mem_neighborFinset s3 y).mp hx3n)
              · rw [Finset.mem_singleton]; exact h
            · -- x in the 4-fibre: only one S-neighbour
              exfalso
              have hxUW4 : x ∈ UW := by
                rw [hUW_eq24]; exact Finset.mem_union_right _ h4
              have hsp := he_split x hxUW4
              have hxnz : ¬ (x = y) := by
                intro h; rw [h] at h4
                exact (Finset.disjoint_left.mp (hfib_disj i2f i4f h24ne)) hy2 h4
              rw [if_neg hxnz, Nat.add_zero] at hsp
              have h1 : (G.neighborFinset x ∩ S).card = 1 := by
                rw [← hsp]; exact he4 x h4
              have i1mem : s1 ∈ G.neighborFinset x ∩ S :=
                Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x s1).mpr
                  ((G.mem_neighborFinset s1 x).mp hx1n).symm, hs1⟩
              have i3mem : s3 ∈ G.neighborFinset x ∩ S :=
                Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x s3).mpr
                  ((G.mem_neighborFinset s3 x).mp hx3n).symm, hs3⟩
              have hmem12 : ({s1, s3} : Finset V) ⊆ G.neighborFinset x ∩ S := by
                intro s hs
                rcases Finset.mem_insert.mp hs with h' | h'
                · rw [h']; exact i1mem
                · rw [Finset.mem_singleton] at h'; rw [h']; exact i3mem
              have h2 : 2 ≤ (G.neighborFinset x ∩ S).card := by
                have hcard : ({s1, s3} : Finset V).card = 2 := by
                  rw [Finset.card_insert_of_notMem (by simp [hs1ne]), Finset.card_singleton]
                rw [← hcard]
                exact Finset.card_le_card hmem12
              omega
          -- the pair bound gives `|A_{s1} ∩ A_{s3}| ≥ 2`
          have hpair13 := hpair s1 s3 (Finset.mem_union_left _ hs1)
            (Finset.mem_union_left _ hs3) hs1ne
          have hcard_inter : (G.neighborFinset s1 ∩ UW ∩ (G.neighborFinset s3 ∩ UW)).card ≤ 1 := by
            calc (G.neighborFinset s1 ∩ UW ∩ (G.neighborFinset s3 ∩ UW)).card
                ≤ ({y'} : Finset V).card := Finset.card_le_card hinter_sub
              _ = 1 := Finset.card_singleton _
          have hadd := Finset.card_union_add_card_inter
            (G.neighborFinset s1 ∩ UW) (G.neighborFinset s3 ∩ UW)
          have hc1 := has3 s1 hs1
          have hc3 := has3 s3 hs3
          omega
        · -- ---- y is in the 4-fibre ----
          -- every `s ∈ S` has `W2 ⊆ A_s` and `A_s ∩ W4 = {a_s}`
          have hW2sub : ∀ s ∈ S, delZ_s4_cutFiber z S f i2f ⊆ G.neighborFinset s ∩ UW := by
            intro s hs w hw
            have hwU : w ∈ UW := by
              rw [hUW_eq24]; exact Finset.mem_union_left _ hw
            have hwnz : ¬ G.Adj w z := by
              intro hadj
              have hmem : w ∈ G.neighborFinset z ∩ UW :=
                Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z w).mpr hadj.symm, hwU⟩
              have hwy : w = y := (hzY w hwU).mp (Finset.mem_inter.mp hmem).1
              rw [hwy] at hw
              exact h24ne (s4w34_fib_eq_of_mem z S f i2f i4f y hw hy4)
            have hsp := he_split w hwU
            have hif : (if w = y then (1:ℕ) else 0) = 0 := by
              rw [if_neg]
              intro hwy; rw [hwy] at hw
              exact h24ne (s4w34_fib_eq_of_mem z S f i2f i4f y hw hy4)
            rw [hif, Nat.add_zero] at hsp
            have h3 : (G.neighborFinset w ∩ S).card = 3 := by
              rw [← hsp]; exact he2 w hw
            have hSeq : G.neighborFinset w ∩ S = S := by
              apply Finset.eq_of_subset_of_card_le Finset.inter_subset_right
              rw [h3, hS3]
            have hmem : s ∈ G.neighborFinset w ∩ S := by rw [hSeq]; exact hs
            have hadj : G.Adj w s :=
              (G.mem_neighborFinset w s).mp (Finset.mem_inter.mp hmem).1
            exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s w).mpr hadj.symm, hwU⟩
          -- `y ∉ A_s` for all `s ∈ S`
          have hy_nA : ∀ s ∈ S, y ∉ G.neighborFinset s ∩ UW := by
            intro s hs hmem
            have hadj : G.Adj s y :=
              (G.mem_neighborFinset s y).mp (Finset.mem_inter.mp hmem).1
            have hsp := he_split y hyUW
            rw [if_pos rfl] at hsp
            have hey : (G.neighborFinset y ∩ (S ∪ {z})).card = 1 := he4 y hy4
            have h0 : (G.neighborFinset y ∩ S).card = 0 := by omega
            have hmem2 : s ∈ G.neighborFinset y ∩ S :=
              Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y s).mpr hadj.symm, hs⟩
            have := Finset.card_pos.mpr ⟨s, hmem2⟩
            omega
          obtain ⟨s0, hs0⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
          -- the unique element of `A_{s0} ∩ W4`
          have hd : ((G.neighborFinset s0 ∩ UW) \ delZ_s4_cutFiber z S f i2f).card = 1 := by
            rw [Finset.card_sdiff_of_subset (hW2sub s0 hs0), has3 s0 hs0, hsz2]
          obtain ⟨a, haeq⟩ := Finset.card_eq_one.mp hd
          have haA : a ∈ (G.neighborFinset s0 ∩ UW) \ delZ_s4_cutFiber z S f i2f := by
            rw [haeq]; exact Finset.mem_singleton_self a
          have haA' : a ∈ G.neighborFinset s0 ∩ UW := (Finset.mem_sdiff.mp haA).1
          have haW4 : a ∈ delZ_s4_cutFiber z S f i4f := by
            have haU : a ∈ UW := (Finset.mem_inter.mp haA').2
            have hmem : a ∈ delZ_s4_cutFiber z S f i2f ∪ delZ_s4_cutFiber z S f i4f := by
              rw [← hUW_eq24]; exact haU
            rcases Finset.mem_union.mp hmem with h | h
            · exact absurd h (Finset.mem_sdiff.mp haA).2
            · exact h
          have haWsub : a ∈ (Finset.univ \ (S ∪ {z})) := hfib_sub i4f haW4
          have haz' : a ≠ z := ((hmemW a).mp haWsub).1
          have haS' : a ∉ S := ((hmemW a).mp haWsub).2
          have hsa : G.Adj s0 a :=
            (G.mem_neighborFinset s0 a).mp (Finset.mem_inter.mp haA').1
          have hla : f ⟨a, haz', haS'⟩ = i4f := hlab a haWsub i4f haW4
          -- the intersection is empty
          have hinter : (G.neighborFinset a ∩ delZ_s4_cutFiber z S f i4f)
              ∩ (G.neighborFinset s0 ∩ (Finset.univ \ (S ∪ {z}))) = ∅ := by
            apply Finset.eq_empty_of_forall_notMem
            intro x hx
            rw [Finset.mem_inter] at hx
            obtain ⟨hx1, hx2⟩ := hx
            obtain ⟨hxa, hx4⟩ := Finset.mem_inter.mp hx1
            obtain ⟨hxs, hxW⟩ := Finset.mem_inter.mp hx2
            have hxU : x ∈ UW := by
              rw [hUW_eq24]; exact Finset.mem_union_right _ hx4
            have hxA : x ∈ G.neighborFinset s0 ∩ UW := Finset.mem_inter.mpr ⟨hxs, hxU⟩
            have hmem : x ∈ (G.neighborFinset s0 ∩ UW) \ delZ_s4_cutFiber z S f i2f :=
              Finset.mem_sdiff.mpr ⟨hxA, fun hx2f =>
                (Finset.disjoint_left.mp (hfib_disj i2f i4f h24ne)) hx2f hx4⟩
            have hxys : x = a := by
              have : x ∈ ({a} : Finset V) := by rw [← haeq]; exact hmem
              exact Finset.mem_singleton.mp this
            rw [hxys] at hxa
            exact G.loopless.irrefl a ((G.mem_neighborFinset a a).mp hxa)
          -- `(★)` with the singleton leaf
          obtain ⟨j0, hj0⟩ := Finset.card_pos.mp (by omega : 0 < Sing.card)
          obtain ⟨u, hu⟩ := Finset.card_eq_one.mp ((hsing1 j0).mp hj0)
          have hne : f ⟨a, haz', haS'⟩ ≠ j0 := by
            rw [hla]
            intro h2
            have hNs : i4f ∈ Ns := by rw [hNseq24]; simp
            exact (Finset.disjoint_left.mp hdisjSN) hj0 (h2 ▸ hNs)
          have hinter' : (G.neighborFinset a ∩ delZ_s4_cutFiber z S f (f ⟨a, haz', haS'⟩))
              ∩ (G.neighborFinset s0 ∩ (Finset.univ \ (S ∪ {z}))) = ∅ := by
            rw [hla]; exact hinter
          have hstar := s4w34_leaf_le G z hrest S hzS hS3 f hno hno3 j0 u hu s0 hs0
            a haz' haS' hsa hne hinter'
          rw [hla] at hstar
          have hd5 : (G.neighborFinset s0 ∩ (Finset.univ \ (S ∪ {z}))).card = 5 := by
            have hd := hd_decomp s0 (Finset.mem_union_left _ hs0)
            have hA3 : (G.neighborFinset s0 ∩ UW).card = 3 := has3 s0 hs0
            omega
          have hsplit := s4w34_deg_split G z S f hno i4f haW4
          have hea : (G.neighborFinset a ∩ (S ∪ {z})).card = 1 := by
            have := he_exact i4f a haW4
            omega
          have hdeg : 4 ≤ G.degree a := hrest a haz'
          omega
    · -- ============ r = 3: fibre sizes (5,1,1,1) ============
      have hNs1eq : Ns.card = 1 := by omega
      obtain ⟨i0, hNseq⟩ := Finset.card_eq_one.mp hNs1eq
      have hi0Ns : i0 ∈ Ns := by rw [hNseq]; simp
      have hUW_eq : UW = delZ_s4_cutFiber z S f i0 := by
        rw [hUW, hNseq]
        ext x
        simp
      have hsz5 : (delZ_s4_cutFiber z S f i0).card = 5 := by
        have hsumNs : ∑ i ∈ Ns, (delZ_s4_cutFiber z S f i).card = 5 := by omega
        rw [hNseq, Finset.sum_singleton] at hsumNs
        exact hsumNs
      have hUWcard5 : UW.card = 5 := by omega
      have haz0 : (G.neighborFinset z ∩ UW).card = 0 := by have := haz; omega
      have hmaxle : ∀ s ∈ S, (G.neighborFinset s ∩ UW).card ≤ 3 := by
        intro s hs; have := has_le s hs; omega
      have hpair3 : ∀ t t' : V, t ∈ (S ∪ {z}) → t' ∈ (S ∪ {z}) → t ≠ t' →
          ((G.neighborFinset t ∩ UW) ∪ (G.neighborFinset t' ∩ UW)).card ≤ 3 := by
        intro t t' ht ht' htt'
        have := hpair t t' ht ht' htt'
        omega
      -- connectivity gives a `T`-edge into the 5-fibre
      have hTedge : ∃ s ∈ S, 1 ≤ (G.neighborFinset s ∩ UW).card := by
        have hzU : z ∉ UW := by
          rw [hUW_eq]; exact delZ_s4_cutFiber_not_mem_z z S f i0
        obtain ⟨w0, hw0⟩ := hfib_ne i0
        have hw0U : w0 ∈ UW := by rw [hUW_eq]; exact hw0
        obtain ⟨a, haU, b, hbU, hab⟩ := delZ_s4_exists_edge_leaving G hConn UW hw0U hzU
        have hb_cases : b ∈ R ∨ b ∈ (S ∪ {z}) := by
          by_cases hbW : b ∈ (Finset.univ \ (S ∪ {z}))
          · have h1 : b ∈ R ∪ UW := by rw [hR_UW_union]; exact hbW
            rcases Finset.mem_union.mp h1 with h | h
            · exact Or.inl h
            · exact absurd h hbU
          · refine Or.inr ?_
            by_contra hbT
            exact hbW (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hbT⟩)
        rcases hb_cases with hbR | hbT
        · exfalso
          have hN := hR_neighbor b hbR
          have hmem : a ∈ G.neighborFinset b := (G.mem_neighborFinset b a).mpr hab.symm
          rw [hN] at hmem
          exact (Finset.mem_sdiff.mp (hUW_sub haU)).2 hmem
        · have hbne : b ≠ z := by
            intro hbz
            have hmem : a ∈ G.neighborFinset z ∩ UW :=
              Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z a).mpr (hbz ▸ hab.symm), haU⟩
            have h0 : (G.neighborFinset z ∩ UW) = ∅ := Finset.card_eq_zero.mp haz0
            rw [h0] at hmem
            exact Finset.notMem_empty a hmem
          have hbS : b ∈ S := by
            rcases Finset.mem_union.mp hbT with h | h
            · exact h
            · exact absurd (Finset.mem_singleton.mp h) hbne
          refine ⟨b, hbS, ?_⟩
          have hmem : a ∈ G.neighborFinset b ∩ UW :=
            Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b a).mpr hab.symm, haU⟩
          exact Finset.card_pos.mpr ⟨a, hmem⟩
      obtain ⟨s1, hs1, hs1pos⟩ := hTedge
      obtain ⟨sM, hsM, hsMmax⟩ := Finset.exists_max_image S
        (fun s => (G.neighborFinset s ∩ UW).card) ⟨s1, hs1⟩
      have hsMpos : 1 ≤ (G.neighborFinset sM ∩ UW).card := by
        have := hsMmax s1 hs1
        omega
      have hsMle3 : (G.neighborFinset sM ∩ UW).card ≤ 3 := hmaxle sM hsM
      have hAsubF : G.neighborFinset sM ∩ UW ⊆ delZ_s4_cutFiber z S f i0 := by
        intro x hx
        rw [← hUW_eq]
        exact (Finset.mem_inter.mp hx).2
      -- `(★)` with a singleton leaf, for `w` in the 5-fibre
      have hstar_le : ∀ (s : V) (hs : s ∈ S)
          (w : V) (hw : w ∈ delZ_s4_cutFiber z S f i0) (hsw : G.Adj s w),
          (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card
            + ((G.neighborFinset w ∩ delZ_s4_cutFiber z S f i0)
                \ (G.neighborFinset s ∩ UW)).card ≤ 6 := by
        intro s hs w hw hsw
        obtain ⟨j0, hj0⟩ := Finset.card_pos.mp (by omega : 0 < Sing.card)
        obtain ⟨u, hu⟩ := Finset.card_eq_one.mp ((hsing1 j0).mp hj0)
        have hwW : w ∈ (Finset.univ \ (S ∪ {z})) := hfib_sub i0 hw
        obtain ⟨hwz, hwS⟩ := (hmemW w).mp hwW
        have hlab0 : f ⟨w, hwz, hwS⟩ = i0 := hlab w hwW i0 hw
        have hne : f ⟨w, hwz, hwS⟩ ≠ j0 := by
          rw [hlab0]
          intro h2
          exact (Finset.disjoint_left.mp hdisjSN) hj0 (h2 ▸ hi0Ns)
        have h := s4w34_leaf_singleton G z hrest S hzS hS3 f hno hno3 j0 u hu s hs
          w hwz hwS hsw hne
        rw [hlab0] at h
        have hdiff : ((G.neighborFinset w ∩ delZ_s4_cutFiber z S f i0)
            \ (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z})))).card
            = ((G.neighborFinset w ∩ delZ_s4_cutFiber z S f i0)
                \ (G.neighborFinset s ∩ UW)).card := by
          congr 1
          ext x
          constructor
          · intro hx
            obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.mp hx
            refine Finset.mem_sdiff.mpr ⟨hx1, ?_⟩
            intro hx3
            exact hx2 (Finset.mem_inter.mpr
              ⟨(Finset.mem_inter.mp hx3).1, hUW_sub (Finset.mem_inter.mp hx3).2⟩)
          · intro hx
            obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.mp hx
            refine Finset.mem_sdiff.mpr ⟨hx1, ?_⟩
            intro hx3
            exact hx2 (Finset.mem_inter.mpr
              ⟨(Finset.mem_inter.mp hx3).1,
                by rw [hUW_eq]; exact (Finset.mem_inter.mp hx1).2⟩)
        rw [hdiff] at h
        exact h
      rcases (by omega : (G.neighborFinset sM ∩ UW).card = 1
          ∨ (G.neighborFinset sM ∩ UW).card = 2
          ∨ (G.neighborFinset sM ∩ UW).card = 3) with hM1 | hM2 | hM3
      · -- ---- a_M = 1 ----
        obtain ⟨p, hpeq⟩ := Finset.card_eq_one.mp hM1
        have hpA : p ∈ G.neighborFinset sM ∩ UW := by
          rw [hpeq]; exact Finset.mem_singleton_self p
        have hpF : p ∈ delZ_s4_cutFiber z S f i0 := hAsubF hpA
        have hsp : G.Adj sM p := (G.mem_neighborFinset sM p).mp (Finset.mem_inter.mp hpA).1
        have hstar_p := hstar_le sM hsM p hpF hsp
        have hpinter : (G.neighborFinset p ∩ delZ_s4_cutFiber z S f i0)
            ∩ (G.neighborFinset sM ∩ UW) = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro x hx
          rw [Finset.mem_inter] at hx
          obtain ⟨hx1, hx2⟩ := hx
          have hmem : x ∈ ({p} : Finset V) := by rw [← hpeq]; exact hx2
          have hxp : x = p := Finset.mem_singleton.mp hmem
          rw [hxp] at hx1
          exact G.loopless.irrefl p
            ((G.mem_neighborFinset p p).mp (Finset.mem_inter.mp hx1).1)
        have hpBcard : ((G.neighborFinset p ∩ delZ_s4_cutFiber z S f i0)
            \ (G.neighborFinset sM ∩ UW)).card
            = (G.neighborFinset p ∩ delZ_s4_cutFiber z S f i0).card := by
          have hset : (G.neighborFinset p ∩ delZ_s4_cutFiber z S f i0)
              \ (G.neighborFinset sM ∩ UW) = G.neighborFinset p ∩ delZ_s4_cutFiber z S f i0 := by
            rw [Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_iff_inter_eq_empty]
            exact hpinter
          rw [hset]
        rw [hpBcard] at hstar_p
        have hd_sM : (G.neighborFinset sM ∩ (Finset.univ \ (S ∪ {z}))).card = 4 := by
          have hd := hd_decomp sM (Finset.mem_union_left _ hsM)
          omega
        have he_p4 : 2 ≤ (G.neighborFinset p ∩ (S ∪ {z})).card := by
          have hsplit := s4w34_deg_split G z S f hno i0 hpF
          have hdeg : 4 ≤ G.degree p := hrest p ((hmemW p).mp (hfib_sub i0 hpF)).1
          omega
        have hsum_a : ∑ s ∈ S, (G.neighborFinset s ∩ UW).card ≤ 3 := by
          calc ∑ s ∈ S, (G.neighborFinset s ∩ UW).card ≤ ∑ _s ∈ S, (1 : ℕ) :=
                Finset.sum_le_sum (fun s hs => by have := hsMmax s hs; omega)
            _ = 3 := by rw [Finset.sum_const, hS3]; norm_num
        have hsum_e : ∑ w ∈ delZ_s4_cutFiber z S f i0,
            (G.neighborFinset w ∩ (S ∪ {z})).card ≤ 3 := by
          have h1 : ∑ w ∈ delZ_s4_cutFiber z S f i0,
                (G.neighborFinset w ∩ (S ∪ {z})).card
              = (G.neighborFinset z ∩ UW).card
                + ∑ s ∈ S, (G.neighborFinset s ∩ UW).card := by
            rw [← hUW_eq, ← hdc2]; exact hsplit2 UW
          omega
        -- the vertices of the 5-fibre with a `T`-neighbour are rare
        set P0 : Finset V := ((delZ_s4_cutFiber z S f i0).erase p).filter
          (fun w => 1 ≤ (G.neighborFinset w ∩ (S ∪ {z})).card) with hP0
        have hP0sub : P0 ⊆ (delZ_s4_cutFiber z S f i0).erase p := by
          intro x hx
          rw [hP0] at hx
          exact (Finset.mem_filter.mp hx).1
        have hP0card : P0.card ≤ 1 := by
          have h1 : P0.card ≤ ∑ w ∈ P0, (G.neighborFinset w ∩ (S ∪ {z})).card := by
            have hc : ∑ _w ∈ P0, (1 : ℕ) = P0.card := by
              rw [Finset.sum_const, smul_eq_mul, mul_one]
            rw [← hc]
            refine Finset.sum_le_sum (fun w hw => ?_)
            rw [hP0] at hw
            exact (Finset.mem_filter.mp hw).2
          have h2 : ∑ w ∈ P0, (G.neighborFinset w ∩ (S ∪ {z})).card
              ≤ ∑ w ∈ (delZ_s4_cutFiber z S f i0).erase p,
                  (G.neighborFinset w ∩ (S ∪ {z})).card :=
            Finset.sum_le_sum_of_subset_of_nonneg hP0sub (fun x _ _ => Nat.zero_le _)
          have h3 := Finset.add_sum_erase (delZ_s4_cutFiber z S f i0)
            (fun w => (G.neighborFinset w ∩ (S ∪ {z})).card) hpF
          omega
        have hZcard : (((delZ_s4_cutFiber z S f i0).erase p) \ P0).card
            = 4 - P0.card := by
          rw [Finset.card_sdiff_of_subset hP0sub,
            Finset.card_erase_of_mem hpF, hsz5]
        -- every `w ∈ Z` has `N(w) ∩ F = F.erase w`, hence is adjacent to `p`
        have hZ : ∀ w ∈ ((delZ_s4_cutFiber z S f i0).erase p) \ P0, G.Adj w p := by
          intro w hw
          obtain ⟨hwE, hwnP⟩ := Finset.mem_sdiff.mp hw
          obtain ⟨hwp, hwF⟩ := Finset.mem_erase.mp hwE
          have hew0 : (G.neighborFinset w ∩ (S ∪ {z})).card = 0 := by
            by_contra hne
            exact hwnP (Finset.mem_filter.mpr ⟨hwE, by omega⟩)
          have hsplit := s4w34_deg_split G z S f hno i0 hwF
          have hdeg : 4 ≤ G.degree w := hrest w ((hmemW w).mp (hfib_sub i0 hwF)).1
          have hsub : G.neighborFinset w ∩ delZ_s4_cutFiber z S f i0
              ⊆ (delZ_s4_cutFiber z S f i0).erase w := by
            intro x hx
            refine Finset.mem_erase.mpr ⟨?_, (Finset.mem_inter.mp hx).2⟩
            intro hxw
            rw [hxw] at hx
            exact G.loopless.irrefl w
              ((G.mem_neighborFinset w w).mp (Finset.mem_inter.mp hx).1)
          have hle : (G.neighborFinset w ∩ delZ_s4_cutFiber z S f i0).card ≤ 4 := by
            calc (G.neighborFinset w ∩ delZ_s4_cutFiber z S f i0).card
                ≤ ((delZ_s4_cutFiber z S f i0).erase w).card := Finset.card_le_card hsub
              _ = (delZ_s4_cutFiber z S f i0).card - 1 := Finset.card_erase_of_mem hwF
              _ = 4 := by rw [hsz5]
          have heqset : G.neighborFinset w ∩ delZ_s4_cutFiber z S f i0
              = (delZ_s4_cutFiber z S f i0).erase w :=
            Finset.eq_of_subset_of_card_le hsub
              (by rw [Finset.card_erase_of_mem hwF, hsz5]; omega)
          have hmem : p ∈ G.neighborFinset w ∩ delZ_s4_cutFiber z S f i0 := by
            rw [heqset]
            exact Finset.mem_erase.mpr ⟨fun h => hwp h.symm, hpF⟩
          exact (G.mem_neighborFinset w p).mp (Finset.mem_inter.mp hmem).1
        have hZsub : ((delZ_s4_cutFiber z S f i0).erase p) \ P0
            ⊆ G.neighborFinset p ∩ delZ_s4_cutFiber z S f i0 := by
          intro w hw
          exact Finset.mem_inter.mpr
            ⟨(G.mem_neighborFinset p w).mpr (hZ w hw).symm,
              (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1).2⟩
        have hrp3 : 3 ≤ (G.neighborFinset p ∩ delZ_s4_cutFiber z S f i0).card := by
          have h := Finset.card_le_card hZsub
          omega
        omega
      · -- ---- a_M = 2 ----
        have hBcard : (delZ_s4_cutFiber z S f i0 \ (G.neighborFinset sM ∩ UW)).card = 3 := by
          rw [Finset.card_sdiff_of_subset hAsubF, hsz5, hM2]
        -- for `w ∈ A`: at most one neighbour in `B := F \ A`
        have hdiffB : ∀ w : V,
            (G.neighborFinset w ∩ delZ_s4_cutFiber z S f i0)
              \ (G.neighborFinset sM ∩ UW)
            = G.neighborFinset w ∩ (delZ_s4_cutFiber z S f i0
                \ (G.neighborFinset sM ∩ UW)) := by
          intro w
          ext x
          constructor
          · intro hx
            obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.mp hx
            exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx1).1,
              Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx1).2, hx2⟩⟩
          · intro hx
            obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
            obtain ⟨hx3, hx4⟩ := Finset.mem_sdiff.mp hx2
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hx1, hx3⟩, hx4⟩
        have hstarA : ∀ w ∈ G.neighborFinset sM ∩ UW,
            (G.neighborFinset w ∩ (delZ_s4_cutFiber z S f i0
              \ (G.neighborFinset sM ∩ UW))).card ≤ 1 := by
          intro w hw
          have hwF : w ∈ delZ_s4_cutFiber z S f i0 := hAsubF hw
          have hsw : G.Adj sM w := (G.mem_neighborFinset sM w).mp (Finset.mem_inter.mp hw).1
          have h := hstar_le sM hsM w hwF hsw
          rw [hdiffB w] at h
          have hd : (G.neighborFinset sM ∩ (Finset.univ \ (S ∪ {z}))).card = 5 := by
            have hd := hd_decomp sM (Finset.mem_union_left _ hsM)
            omega
          omega
        -- for `w ∈ A`: at most one neighbour in `A`
        have hAinter : ∀ w ∈ G.neighborFinset sM ∩ UW,
            (G.neighborFinset w ∩ (G.neighborFinset sM ∩ UW)).card ≤ 1 := by
          intro w hw
          have hsub : G.neighborFinset w ∩ (G.neighborFinset sM ∩ UW)
              ⊆ (G.neighborFinset sM ∩ UW).erase w := by
            intro x hx
            refine Finset.mem_erase.mpr ⟨?_, (Finset.mem_inter.mp hx).2⟩
            intro hxw
            rw [hxw] at hx
            exact G.loopless.irrefl w
              ((G.mem_neighborFinset w w).mp (Finset.mem_inter.mp hx).1)
          calc (G.neighborFinset w ∩ (G.neighborFinset sM ∩ UW)).card
              ≤ ((G.neighborFinset sM ∩ UW).erase w).card := Finset.card_le_card hsub
            _ = (G.neighborFinset sM ∩ UW).card - 1 := Finset.card_erase_of_mem hw
            _ = 1 := by rw [hM2]
        -- splitting a neighbour set along `A ⊔ B`
        have hFsplit : ∀ w ∈ delZ_s4_cutFiber z S f i0,
            (G.neighborFinset w ∩ delZ_s4_cutFiber z S f i0).card
              = (G.neighborFinset w ∩ (G.neighborFinset sM ∩ UW)).card
                + (G.neighborFinset w ∩ (delZ_s4_cutFiber z S f i0
                    \ (G.neighborFinset sM ∩ UW))).card := by
          intro w hw
          have hdisj : Disjoint (G.neighborFinset w ∩ (G.neighborFinset sM ∩ UW))
              (G.neighborFinset w ∩ (delZ_s4_cutFiber z S f i0
                \ (G.neighborFinset sM ∩ UW))) := by
            rw [Finset.disjoint_left]
            intro x hx hx'
            exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx').2).2
              (Finset.mem_inter.mp hx).2
          have h2 : G.neighborFinset w ∩ delZ_s4_cutFiber z S f i0
              = (G.neighborFinset w ∩ (G.neighborFinset sM ∩ UW))
                ∪ (G.neighborFinset w ∩ (delZ_s4_cutFiber z S f i0
                    \ (G.neighborFinset sM ∩ UW))) := by
            ext x
            constructor
            · intro hx
              obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
              by_cases h : x ∈ G.neighborFinset sM ∩ UW
              · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx1, h⟩)
              · exact Finset.mem_union_right _
                  (Finset.mem_inter.mpr ⟨hx1, Finset.mem_sdiff.mpr ⟨hx2, h⟩⟩)
            · intro hx
              rcases Finset.mem_union.mp hx with h | h
              · exact Finset.mem_inter.mpr
                  ⟨(Finset.mem_inter.mp h).1, hAsubF (Finset.mem_inter.mp h).2⟩
              · obtain ⟨h1, h2⟩ := Finset.mem_inter.mp h
                exact Finset.mem_inter.mpr ⟨h1, (Finset.mem_sdiff.mp h2).1⟩
          rw [h2, Finset.card_union_of_disjoint hdisj]
        have hsumA : ∑ w ∈ G.neighborFinset sM ∩ UW,
            (G.neighborFinset w ∩ delZ_s4_cutFiber z S f i0).card ≤ 4 := by
          calc ∑ w ∈ G.neighborFinset sM ∩ UW,
                (G.neighborFinset w ∩ delZ_s4_cutFiber z S f i0).card
              = ∑ w ∈ G.neighborFinset sM ∩ UW,
                  ((G.neighborFinset w ∩ (G.neighborFinset sM ∩ UW)).card
                    + (G.neighborFinset w ∩ (delZ_s4_cutFiber z S f i0
                        \ (G.neighborFinset sM ∩ UW))).card) :=
                Finset.sum_congr rfl (fun w hw => hFsplit w (hAsubF hw))
            _ = (∑ w ∈ G.neighborFinset sM ∩ UW,
                    (G.neighborFinset w ∩ (G.neighborFinset sM ∩ UW)).card)
                  + (∑ w ∈ G.neighborFinset sM ∩ UW,
                    (G.neighborFinset w ∩ (delZ_s4_cutFiber z S f i0
                      \ (G.neighborFinset sM ∩ UW))).card) := Finset.sum_add_distrib
            _ ≤ 2 + 2 := by
                refine add_le_add ?_ ?_
                · calc ∑ w ∈ G.neighborFinset sM ∩ UW,
                      (G.neighborFinset w ∩ (G.neighborFinset sM ∩ UW)).card
                    ≤ ∑ _w ∈ G.neighborFinset sM ∩ UW, (1 : ℕ) :=
                      Finset.sum_le_sum hAinter
                  _ = 2 := by rw [Finset.sum_const, smul_eq_mul, mul_one, hM2]
                · calc ∑ w ∈ G.neighborFinset sM ∩ UW,
                      (G.neighborFinset w ∩ (delZ_s4_cutFiber z S f i0
                        \ (G.neighborFinset sM ∩ UW))).card
                    ≤ ∑ _w ∈ G.neighborFinset sM ∩ UW, (1 : ℕ) :=
                      Finset.sum_le_sum hstarA
                  _ = 2 := by rw [Finset.sum_const, smul_eq_mul, mul_one, hM2]
            _ = 4 := by norm_num
        have hedge : ∑ w ∈ delZ_s4_cutFiber z S f i0 \ (G.neighborFinset sM ∩ UW),
              (G.neighborFinset w ∩ (G.neighborFinset sM ∩ UW)).card
            = ∑ w ∈ G.neighborFinset sM ∩ UW,
                (G.neighborFinset w ∩ (delZ_s4_cutFiber z S f i0
                  \ (G.neighborFinset sM ∩ UW))).card :=
          s4w34_sum_edges G (delZ_s4_cutFiber z S f i0 \ (G.neighborFinset sM ∩ UW))
            (G.neighborFinset sM ∩ UW)
        have hsumB2 : ∑ w ∈ delZ_s4_cutFiber z S f i0 \ (G.neighborFinset sM ∩ UW),
            (G.neighborFinset w ∩ (delZ_s4_cutFiber z S f i0
              \ (G.neighborFinset sM ∩ UW))).card ≤ 6 := by
          calc ∑ w ∈ delZ_s4_cutFiber z S f i0 \ (G.neighborFinset sM ∩ UW),
                (G.neighborFinset w ∩ (delZ_s4_cutFiber z S f i0
                  \ (G.neighborFinset sM ∩ UW))).card
              ≤ ∑ _w ∈ delZ_s4_cutFiber z S f i0 \ (G.neighborFinset sM ∩ UW), (2 : ℕ) := by
                refine Finset.sum_le_sum (fun w hw => ?_)
                have hsub : G.neighborFinset w ∩ (delZ_s4_cutFiber z S f i0
                      \ (G.neighborFinset sM ∩ UW))
                    ⊆ (delZ_s4_cutFiber z S f i0
                      \ (G.neighborFinset sM ∩ UW)).erase w := by
                  intro x hx
                  refine Finset.mem_erase.mpr ⟨?_, (Finset.mem_inter.mp hx).2⟩
                  intro hxw
                  rw [hxw] at hx
                  exact G.loopless.irrefl w
                    ((G.mem_neighborFinset w w).mp (Finset.mem_inter.mp hx).1)
                calc (G.neighborFinset w ∩ (delZ_s4_cutFiber z S f i0
                      \ (G.neighborFinset sM ∩ UW))).card
                    ≤ ((delZ_s4_cutFiber z S f i0
                      \ (G.neighborFinset sM ∩ UW)).erase w).card := Finset.card_le_card hsub
                  _ = (delZ_s4_cutFiber z S f i0
                      \ (G.neighborFinset sM ∩ UW)).card - 1 := Finset.card_erase_of_mem hw
                  _ = 2 := by rw [hBcard]
            _ = 6 := by rw [Finset.sum_const, hBcard]; norm_num
        have hsum_split : ∑ w ∈ delZ_s4_cutFiber z S f i0,
              (G.neighborFinset w ∩ delZ_s4_cutFiber z S f i0).card
            = ∑ w ∈ G.neighborFinset sM ∩ UW,
                (G.neighborFinset w ∩ delZ_s4_cutFiber z S f i0).card
              + ∑ w ∈ delZ_s4_cutFiber z S f i0 \ (G.neighborFinset sM ∩ UW),
                (G.neighborFinset w ∩ delZ_s4_cutFiber z S f i0).card := by
          rw [← Finset.sum_union]
          · congr 1
            ext x
            constructor
            · intro hx
              by_cases h : x ∈ G.neighborFinset sM ∩ UW
              · exact Finset.mem_union_left _ h
              · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
            · intro hx
              rcases Finset.mem_union.mp hx with h | h
              · exact hAsubF h
              · exact (Finset.mem_sdiff.mp h).1
          · rw [Finset.disjoint_left]
            intro x hx hx'
            exact (Finset.mem_sdiff.mp hx').2 hx
        have hsumB : ∑ w ∈ delZ_s4_cutFiber z S f i0 \ (G.neighborFinset sM ∩ UW),
            (G.neighborFinset w ∩ delZ_s4_cutFiber z S f i0).card ≤ 8 := by
          have h1 : ∑ w ∈ delZ_s4_cutFiber z S f i0 \ (G.neighborFinset sM ∩ UW),
                (G.neighborFinset w ∩ delZ_s4_cutFiber z S f i0).card
              = ∑ w ∈ delZ_s4_cutFiber z S f i0 \ (G.neighborFinset sM ∩ UW),
                  (G.neighborFinset w ∩ (G.neighborFinset sM ∩ UW)).card
                + ∑ w ∈ delZ_s4_cutFiber z S f i0 \ (G.neighborFinset sM ∩ UW),
                  (G.neighborFinset w ∩ (delZ_s4_cutFiber z S f i0
                    \ (G.neighborFinset sM ∩ UW))).card := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl (fun w hw =>
              hFsplit w (Finset.mem_sdiff.mp hw).1)
          have h2 : ∑ w ∈ G.neighborFinset sM ∩ UW,
                (G.neighborFinset w ∩ (delZ_s4_cutFiber z S f i0
                  \ (G.neighborFinset sM ∩ UW))).card ≤ 2 := by
            calc ∑ w ∈ G.neighborFinset sM ∩ UW,
                  (G.neighborFinset w ∩ (delZ_s4_cutFiber z S f i0
                    \ (G.neighborFinset sM ∩ UW))).card
                ≤ ∑ _w ∈ G.neighborFinset sM ∩ UW, (1 : ℕ) := Finset.sum_le_sum hstarA
              _ = 2 := by rw [Finset.sum_const, hM2]; norm_num
          omega
        have hsumdeg : ∑ w ∈ delZ_s4_cutFiber z S f i0, G.degree w
            = ∑ w ∈ delZ_s4_cutFiber z S f i0,
                (G.neighborFinset w ∩ (S ∪ {z})).card
              + ∑ w ∈ delZ_s4_cutFiber z S f i0,
                (G.neighborFinset w ∩ delZ_s4_cutFiber z S f i0).card := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun w hw =>
            (s4w34_deg_split G z S f hno i0 hw).symm)
        have hsumdeg20 : 20 ≤ ∑ w ∈ delZ_s4_cutFiber z S f i0, G.degree w := by
          calc 20 = ∑ _w ∈ delZ_s4_cutFiber z S f i0, 4 := by
                rw [Finset.sum_const, hsz5]; norm_num
            _ ≤ _ := Finset.sum_le_sum (fun w hw =>
                hrest w ((hmemW w).mp (hfib_sub i0 hw)).1)
        have hsum_e_le : ∑ w ∈ delZ_s4_cutFiber z S f i0,
            (G.neighborFinset w ∩ (S ∪ {z})).card ≤ 6 := by
          have h1 : ∑ w ∈ delZ_s4_cutFiber z S f i0,
                (G.neighborFinset w ∩ (S ∪ {z})).card
              = (G.neighborFinset z ∩ UW).card
                + ∑ s ∈ S, (G.neighborFinset s ∩ UW).card := by
            rw [← hUW_eq, ← hdc2]; exact hsplit2 UW
          have h2 : ∑ s ∈ S, (G.neighborFinset s ∩ UW).card ≤ 6 := by
            calc ∑ s ∈ S, (G.neighborFinset s ∩ UW).card ≤ ∑ _s ∈ S, (2 : ℕ) :=
                  Finset.sum_le_sum (fun s hs => by have := hsMmax s hs; omega)
              _ = 6 := by rw [Finset.sum_const, hS3]; norm_num
          omega
        omega
      · -- ---- a_M = 3 ----
        -- all `A_t` are inside `A := A_{sM}`
        have hAsubM : ∀ t ∈ (S ∪ {z}),
            G.neighborFinset t ∩ UW ⊆ G.neighborFinset sM ∩ UW := by
          intro t ht
          by_cases hts : t = sM
          · rw [hts]
          · have hle := hpair3 t sM ht (Finset.mem_union_left _ hsM) hts
            have h1 : (G.neighborFinset t ∩ UW) ∪ (G.neighborFinset sM ∩ UW)
                = G.neighborFinset sM ∩ UW :=
              (Finset.eq_of_subset_of_card_le Finset.subset_union_right (by rw [hM3]; omega)).symm
            intro x hx
            have hmem : x ∈ (G.neighborFinset t ∩ UW) ∪ (G.neighborFinset sM ∩ UW) :=
              Finset.mem_union_left _ hx
            rw [h1] at hmem
            exact hmem
        have hBcard : (delZ_s4_cutFiber z S f i0 \ (G.neighborFinset sM ∩ UW)).card = 2 := by
          rw [Finset.card_sdiff_of_subset hAsubF, hsz5, hM3]
        have heB0 : ∀ w ∈ delZ_s4_cutFiber z S f i0 \ (G.neighborFinset sM ∩ UW),
            (G.neighborFinset w ∩ (S ∪ {z})).card = 0 := by
          intro w hw
          obtain ⟨hwF, hwnA⟩ := Finset.mem_sdiff.mp hw
          apply Finset.card_eq_zero.mpr
          apply Finset.eq_empty_of_forall_notMem
          intro x hx
          rw [Finset.mem_inter] at hx
          obtain ⟨hxw, hxT⟩ := hx
          have hwU : w ∈ UW := by rw [hUW_eq]; exact hwF
          have hxA : w ∈ G.neighborFinset x ∩ UW :=
            Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x w).mpr
              ((G.mem_neighborFinset w x).mp hxw).symm, hwU⟩
          exact hwnA (hAsubM x hxT hxA)
        have hNeq : ∀ w ∈ delZ_s4_cutFiber z S f i0 \ (G.neighborFinset sM ∩ UW),
            G.neighborFinset w ∩ delZ_s4_cutFiber z S f i0
              = (delZ_s4_cutFiber z S f i0).erase w := by
          intro w hw
          obtain ⟨hwF, _⟩ := Finset.mem_sdiff.mp hw
          have hsplit := s4w34_deg_split G z S f hno i0 hwF
          have he0 := heB0 w hw
          have hdeg : 4 ≤ G.degree w := hrest w ((hmemW w).mp (hfib_sub i0 hwF)).1
          have hsub : G.neighborFinset w ∩ delZ_s4_cutFiber z S f i0
              ⊆ (delZ_s4_cutFiber z S f i0).erase w := by
            intro x hx
            refine Finset.mem_erase.mpr ⟨?_, (Finset.mem_inter.mp hx).2⟩
            intro hxw
            rw [hxw] at hx
            exact G.loopless.irrefl w
              ((G.mem_neighborFinset w w).mp (Finset.mem_inter.mp hx).1)
          have herase : ((delZ_s4_cutFiber z S f i0).erase w).card = 4 := by
            rw [Finset.card_erase_of_mem hwF, hsz5]
          exact Finset.eq_of_subset_of_card_le hsub (by omega)
        obtain ⟨w, hw⟩ := Finset.card_pos.mp
          (by omega : 0 < (delZ_s4_cutFiber z S f i0 \ (G.neighborFinset sM ∩ UW)).card)
        obtain ⟨hwF, hwnA⟩ := Finset.mem_sdiff.mp hw
        obtain ⟨y, hyA⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset sM ∩ UW).card)
        have hyF : y ∈ delZ_s4_cutFiber z S f i0 := hAsubF hyA
        have hwy : G.Adj w y := by
          have hmem : y ∈ G.neighborFinset w ∩ delZ_s4_cutFiber z S f i0 := by
            rw [hNeq w hw]
            exact Finset.mem_erase.mpr ⟨fun h => hwnA (h ▸ hyA), hyF⟩
          exact (G.mem_neighborFinset w y).mp (Finset.mem_inter.mp hmem).1
        have hysw : G.Adj sM y := (G.mem_neighborFinset sM y).mp (Finset.mem_inter.mp hyA).1
        have hstar := hstar_le sM hsM y hyF hysw
        have hdy : (G.neighborFinset sM ∩ (Finset.univ \ (S ∪ {z}))).card = 6 := by
          have hd := hd_decomp sM (Finset.mem_union_left _ hsM)
          omega
        have hwmem : w ∈ (G.neighborFinset y ∩ delZ_s4_cutFiber z S f i0)
            \ (G.neighborFinset sM ∩ UW) := by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr
            ⟨(G.mem_neighborFinset y w).mpr hwy.symm, hwF⟩, hwnA⟩
        have hpos : 0 < ((G.neighborFinset y ∩ delZ_s4_cutFiber z S f i0)
            \ (G.neighborFinset sM ∩ UW)).card := Finset.card_pos.mpr ⟨w, hwmem⟩
        omega

/-! ### 3. The `n = 12`, `|S| = 3` cell: `noStar3` fails, `hstar3` holds -/

/-- **`n = 12`, `|S| = 3`: `S4W19NoStar3 G` is impossible.** -/
theorem s4w34_k3_noStar3_false (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) :
    ∀ (S : Finset V), z ∉ S → S.card = 3 →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ IsConnectedSet G (S ∪ {z}) → Fintype.card V = 12 → ¬ S4W19NoStar3 G := by
  intro S hzS hS3 f hf hno _hnc hr hno3
  exact s4w34_k3_core_contra G hConn z hrest hdz S hzS hS3 f hf hno hr hno3

/-- **`hstar3` for `n = 12`, `|S| = 3`** (witness form). -/
theorem s4w34_k3_hstar3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) :
    ∀ (S : Finset V), z ∉ S → S.card = 3 →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ IsConnectedSet G (S ∪ {z}) → Fintype.card V = 12 →
      ∃ (u v w : V), G.Adj u v ∧ G.Adj u w ∧ v ≠ w ∧
        11 ≤ ((insert u (insert v ({w} : Finset V))).biUnion (fun x => closedN G x)).card := by
  intro S hzS hS3 f hf hno hnc hr
  have hns := s4w34_k3_noStar3_false G hConn z hrest hdz S hzS hS3 f hf hno hnc hr
  unfold S4W19NoStar3 at hns
  push_neg at hns
  obtain ⟨u, v, w, huv, huw, hvw, hgt⟩ := hns
  exact ⟨u, v, w, huv, huw, hvw, by omega⟩

/-- **`hstar3` at `n = 12` for all `|S| ∈ {3,4,5}`** (the socket form of
`s4w18_socket_of_hstar3`, with `Fintype.card V = 12`).  The normalising hypothesis on the
`k = 4`, `k = 5` cells is not needed; only the cell size is dispatched on. -/
theorem s4w34_hstar3_n12 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) :
    ∀ (S : Finset V), z ∉ S → 3 ≤ S.card →
      (∀ s ∈ S, ∃ w : V, w ≠ z ∧ w ∉ S ∧ G.Adj s w) →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ IsConnectedSet G (S ∪ {z}) → Fintype.card V = 12 →
      ∃ (u v w : V), G.Adj u v ∧ G.Adj u w ∧ v ≠ w ∧
        11 ≤ ((insert u (insert v ({w} : Finset V))).biUnion (fun x => closedN G x)).card := by
  intro S hzS hS3 _hfib f hf hno hnc hr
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
  rcases (by omega : S.card = 3 ∨ S.card = 4 ∨ S.card = 5) with h | h | h
  · exact s4w34_k3_hstar3 G hConn z hrest hdz S hzS h f hf hno hnc hr
  · exact s4w29_hstar3_n12_k4 G z hrest hdz S hzS h f hf hno hnc hr
  · exact s4w32_k5_hstar3 G hConn z hrest hdz S hzS h f hf hno hnc hr

-- audits
#print axioms WOWII190.s4w34_k3_core_contra
#print axioms WOWII190.s4w34_k3_noStar3_false
#print axioms WOWII190.s4w34_k3_hstar3
#print axioms WOWII190.s4w34_hstar3_n12


end WOWII190
