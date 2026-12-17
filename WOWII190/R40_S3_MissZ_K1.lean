import WOWII190.R40_S3_MissZ_Close

/-!
# `R40_S3_MissZ_K1.lean` — the component skeleton of the `n = 9` miss-Z socket

Setting of the miss-Z branch (`Option V \ C₀.verts = {some z}` of `delZ_s3_9_10_twoConn`):
`G` is 2-connected, `z` has `N(z) = {a, b}` (`a ≠ b`, `deg z = 2`), every `v ≠ z` has
`deg_G v ≥ 3`, `H = G - z` is traceable, `G` is not traceable.

Structural lemmas proved here (with `K_x := compOf G (V ∖ {a,b}) x`, the component of `x` in
`G - {a,b}`):

* `compOf_delZ_neighbor_sub` — every neighbour of `y ∈ K_x` lies in `K_x ∪ {a, b}`;
* `compOf_delZ_hits_b` / `compOf_delZ_hits_a` — a component `K_x` with `z ∉ K_x` is adjacent to
  `b` and to `a` (2-connectivity: else `G - a` resp. `G - b` would be disconnected);
* `compOf_delZ_card_ge_two` — such a component has `|K_x| ≥ 2` (`deg ≥ 3` off `z`);
* `compOf_delZ_pair_adj_ab` — if `|K_x| = 2` then **both** of its vertices are adjacent to
  `a` and to `b`.

Hence the `t = 2` pattern of the `n = 9` socket is `(2, 4)` with the size-2 component complete
to `{a, b}`; the `t = 1` pattern is `(6)`.  The remaining (hard) half of the `n = 9`
`MissZSocket` is `|F| ≤ 1` for the `t = 1` pattern, see `STATUS_S3_R40.md` §0c.

0 `sorry`, 0 custom axioms, no `native_decide`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A walk in `G - a` that starts inside a set `K` which is closed under adjacency inside
`G - {a,b}` and has no neighbour of `b`, stays inside `K`. -/
private lemma walk_end_mem {G : SimpleGraph V} {a b : V} {K : Finset V}
    (hKcl : ∀ y ∈ K, ∀ w : V, G.Adj y w →
      w ∈ Finset.univ \ ({a, b} : Finset V) → w ∈ K)
    (hno : ∀ y ∈ K, ¬ G.Adj y b) :
    ∀ {u v : V} (p : G.Walk u v), (∀ w ∈ p.support, w ≠ a) → u ∈ K → v ∈ K := by
  intro u v p
  induction p with
  | nil => intro _ hu; exact hu
  | @cons u u' v hadj rest ih =>
    intro havoid huK
    have hu'_ne_a : u' ≠ a :=
      havoid u' (by rw [SimpleGraph.Walk.support_cons]; simp)
    have hu'K : u' ∈ K := by
      by_cases hu'C : u' ∈ Finset.univ \ ({a, b} : Finset V)
      · exact hKcl u huK u' hadj hu'C
      · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hu'C
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu'C
        rcases hu'C with h | h
        · exact absurd h hu'_ne_a
        · exact absurd (h ▸ hadj) (hno u huK)
    exact ih (fun w hw => havoid w (by
      rw [SimpleGraph.Walk.support_cons]; simp only [List.mem_cons]; exact Or.inr hw)) hu'K

/-- Every neighbour of `y ∈ compOf G (V ∖ {a,b}) x` lies in that component or in `{a, b}`. -/
theorem compOf_delZ_neighbor_sub {G : SimpleGraph V} {a b x y w : V}
    (hy : y ∈ compOf G (Finset.univ \ ({a, b} : Finset V)) x) (hyw : G.Adj y w) :
    w ∈ compOf G (Finset.univ \ ({a, b} : Finset V)) x ∨ w = a ∨ w = b := by
  classical
  by_cases hwC : w ∈ Finset.univ \ ({a, b} : Finset V)
  · left
    have hyC : y ∈ Finset.univ \ ({a, b} : Finset V) := (Finset.mem_filter.mp hy).1
    have hyreach : ReachIn G (Finset.univ \ ({a, b} : Finset V)) x y :=
      (Finset.mem_filter.mp hy).2
    have hreach : ReachIn G (Finset.univ \ ({a, b} : Finset V)) y w := by
      refine ⟨SimpleGraph.Walk.cons hyw SimpleGraph.Walk.nil, ?_⟩
      intro t ht
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact hyC
      · exact hwC
    exact Finset.mem_filter.mpr ⟨hwC, reachIn_trans hyreach hreach⟩
  · right
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hwC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwC
    exact hwC

/-- **A component of `G - {a,b}` not containing `z` is adjacent to `b`** (2-connectivity: else
`G - a` would be disconnected). -/
theorem compOf_delZ_hits_b {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b z x : V} (h2a : ∀ u : V, IsConnectedSet G (Finset.univ.erase u))
    (hza : G.Adj z a) (hzb : G.Adj z b)
    (hzN : ∀ w : V, G.Adj z w → w = a ∨ w = b)
    (hxC : x ∈ Finset.univ \ ({a, b} : Finset V))
    (hxz : ¬ ReachIn G (Finset.univ \ ({a, b} : Finset V)) x z) :
    ∃ y ∈ compOf G (Finset.univ \ ({a, b} : Finset V)) x, G.Adj y b := by
  classical
  set C : Finset V := Finset.univ \ ({a, b} : Finset V) with hCdef
  set K : Finset V := compOf G C x with hKdef
  have hxK : x ∈ K := by
    rw [hKdef, compOf]
    exact Finset.mem_filter.mpr ⟨hxC, reachIn_refl hxC⟩
  by_contra hno
  push Not at hno
  have hKcl : ∀ y ∈ K, ∀ w : V, G.Adj y w → w ∈ C → w ∈ K := by
    intro y hy w hyw hwC
    have hyC : y ∈ C := (Finset.mem_filter.mp hy).1
    have hyreach : ReachIn G C x y := (Finset.mem_filter.mp hy).2
    have hreach : ReachIn G C y w := by
      refine ⟨SimpleGraph.Walk.cons hyw SimpleGraph.Walk.nil, ?_⟩
      intro t ht
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact hyC
      · exact hwC
    rw [hKdef, compOf]
    exact Finset.mem_filter.mpr ⟨hwC, reachIn_trans hyreach hreach⟩
  have hxa : x ≠ a := by
    intro h
    have h1 := hxC
    rw [hCdef, Finset.mem_sdiff] at h1
    exact h1.2 (by rw [h]; simp)
  have hzne : z ≠ a := fun h => G.loopless.irrefl z (h ▸ hza)
  have hzK : z ∉ K := by
    intro hzK
    exact hxz (Finset.mem_filter.mp hzK).2
  have hconn := (h2a a).2 x (Finset.mem_erase.mpr ⟨hxa, Finset.mem_univ x⟩)
    z (Finset.mem_erase.mpr ⟨hzne, Finset.mem_univ z⟩)
  obtain ⟨p, hp⟩ := hconn
  have havoid : ∀ w ∈ p.support, w ≠ a := by
    intro w hw hwa
    have h1 := hp w hw
    rw [Finset.mem_erase] at h1
    exact h1.1 hwa
  exact hzK (walk_end_mem hKcl hno p havoid hxK)

/-- **A component of `G - {a,b}` not containing `z` is adjacent to `a`** (swap `a`, `b`). -/
theorem compOf_delZ_hits_a {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b z x : V} (h2a : ∀ u : V, IsConnectedSet G (Finset.univ.erase u))
    (hza : G.Adj z a) (hzb : G.Adj z b)
    (hzN : ∀ w : V, G.Adj z w → w = a ∨ w = b)
    (hxC : x ∈ Finset.univ \ ({a, b} : Finset V))
    (hxz : ¬ ReachIn G (Finset.univ \ ({a, b} : Finset V)) x z) :
    ∃ y ∈ compOf G (Finset.univ \ ({a, b} : Finset V)) x, G.Adj y a := by
  have hset : (Finset.univ \ ({a, b} : Finset V)) = (Finset.univ \ ({b, a} : Finset V)) := by
    congr 1
    ext w
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [hset] at hxC hxz ⊢
  exact compOf_delZ_hits_b h2a hzb hza (fun w hw => (hzN w hw).symm) hxC hxz

/-- **Every component of `G - {a,b}` not containing `z` has at least `2` vertices** (`deg ≥ 3`
on `V ∖ {z}`, and a vertex of a component has no neighbours outside `K ∪ {a,b}`). -/
theorem compOf_delZ_card_ge_two {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b z x : V}
    (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hxC : x ∈ Finset.univ \ ({a, b} : Finset V))
    (hxz : ¬ ReachIn G (Finset.univ \ ({a, b} : Finset V)) x z) :
    2 ≤ (compOf G (Finset.univ \ ({a, b} : Finset V)) x).card := by
  classical
  have hxK : x ∈ compOf G (Finset.univ \ ({a, b} : Finset V)) x :=
    Finset.mem_filter.mpr ⟨hxC, reachIn_refl hxC⟩
  by_contra hlt
  push Not at hlt
  have hKeq : compOf G (Finset.univ \ ({a, b} : Finset V)) x = {x} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hxK, ?_⟩
    intro y hy
    exact Finset.card_le_one.mp
      (by omega : (compOf G (Finset.univ \ ({a, b} : Finset V)) x).card ≤ 1) y hy x hxK
  have hNsub : G.neighborFinset x ⊆ ({a, b} : Finset V) := by
    intro w hw
    have hadj : G.Adj x w := (G.mem_neighborFinset x w).mp hw
    rcases compOf_delZ_neighbor_sub hxK hadj with h | h | h
    · rw [hKeq, Finset.mem_singleton] at h
      exact absurd (h ▸ hadj) (G.loopless.irrefl x)
    · simp [h]
    · simp [h]
  have hdeg : G.degree x ≤ 2 := by
    rw [← G.card_neighborFinset_eq_degree]
    refine le_trans (Finset.card_le_card hNsub) ?_
    calc ({a, b} : Finset V).card ≤ 1 + 1 := Finset.card_insert_le a {b}
      _ = 2 := rfl
  have hxne : x ≠ z := by
    intro h
    exact hxz (h ▸ reachIn_refl hxC)
  have := hrest x hxne
  omega

/-- **A `2`-element component of `G - {a,b}` is complete to `{a, b}`**: each of its vertices
has `deg ≥ 3` and at most `|K| - 1 + 2 = 3` possible neighbours, hence all of them. -/
theorem compOf_delZ_pair_adj_ab {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b z x : V}
    (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hxC : x ∈ Finset.univ \ ({a, b} : Finset V))
    (hxz : ¬ ReachIn G (Finset.univ \ ({a, b} : Finset V)) x z)
    (hcard : (compOf G (Finset.univ \ ({a, b} : Finset V)) x).card = 2) :
    ∀ y ∈ compOf G (Finset.univ \ ({a, b} : Finset V)) x, G.Adj y a ∧ G.Adj y b := by
  classical
  set K : Finset V := compOf G (Finset.univ \ ({a, b} : Finset V)) x with hKdef
  intro y hy
  have hyne : y ≠ z := by
    intro h
    exact hxz (h ▸ (Finset.mem_filter.mp hy).2)
  have hdeg3 : 3 ≤ G.degree y := hrest y hyne
  have hErase : (K.erase y).card = 1 := by
    rw [Finset.card_erase_of_mem hy, hKdef, hcard]
  have hya : G.Adj y a := by
    by_contra hnc
    have hsub : G.neighborFinset y ⊆ insert b (K.erase y) := by
      intro w hw
      have hadj : G.Adj y w := (G.mem_neighborFinset y w).mp hw
      rcases compOf_delZ_neighbor_sub hy hadj with h | h | h
      · by_cases hwy : w = y
        · exact absurd (hwy ▸ hadj) (G.loopless.irrefl y)
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hwy, by rw [hKdef]; exact h⟩))
      · exact absurd (h ▸ hadj) hnc
      · exact Finset.mem_insert.mpr (Or.inl h)
    have hle : G.degree y ≤ 2 := by
      rw [← G.card_neighborFinset_eq_degree]
      refine le_trans (Finset.card_le_card hsub) ?_
      calc (insert b (K.erase y)).card ≤ (K.erase y).card + 1 := Finset.card_insert_le b _
        _ = 2 := by rw [hErase]
    omega
  have hyb : G.Adj y b := by
    by_contra hnc
    have hsub : G.neighborFinset y ⊆ insert a (K.erase y) := by
      intro w hw
      have hadj : G.Adj y w := (G.mem_neighborFinset y w).mp hw
      rcases compOf_delZ_neighbor_sub hy hadj with h | h | h
      · by_cases hwy : w = y
        · exact absurd (hwy ▸ hadj) (G.loopless.irrefl y)
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hwy, by rw [hKdef]; exact h⟩))
      · exact Finset.mem_insert.mpr (Or.inl h)
      · exact absurd (h ▸ hadj) hnc
    have hle : G.degree y ≤ 2 := by
      rw [← G.card_neighborFinset_eq_degree]
      refine le_trans (Finset.card_le_card hsub) ?_
      calc (insert a (K.erase y)).card ≤ (K.erase y).card + 1 := Finset.card_insert_le a _
        _ = 2 := by rw [hErase]
    omega
  exact ⟨hya, hyb⟩

end WOWII190
