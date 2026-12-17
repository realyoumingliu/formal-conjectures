import WOWII190.R38_S4_K1_Core

/-!
# `R38_S4_K1.lean` — `k = 1` engine of the `s = 4` window (`11 ≤ n ≤ 16`): `u ~ z` branch

## Status

The `hE1` socket of `R38_S4_Assembly.lean` asks for

```
delZ_s4_k1_contra (G) (hConn) (z) (hrest) (hdz) (hLs) (hn : 11 ≤ n ∧ n ≤ 16)
    (S) (hzS) (hS1 : S.card = 1) (f : → Fin 2) (hf) (hno) : IsTraceable G
```

**Proved here (0 sorry, no custom axioms, no `native_decide`):** the full `u ~ z` branch of
that socket, uniformly for *all* cells of the window:

* `delZ_s4_k1_contra_of_uz` — same statement as the socket, with the additional hypothesis
  `huz : ∀ u : V, S = {u} → G.Adj u z` (where `{u} = S`, so `u` is the cut vertex of
  `delZ_s4_k1_setup`).  All 21 fibre-size cells `(|C₀|, |C₁|)` with `3 ≤ |Cᵢ|`,
  `|C₀| + |C₁| = n - 2` are covered, including the tight `(3, m)` cells.

## Proof (what is in `R38_S4_K1_Core.lean`)

* `delZ_s4_k1_peel` — **peeling lemma**: a fibre `C` with internal min degree `≥ 2` whose
  every `C`-component meets an anchor set `Q` has `D ⊆ C`, `|D| = |C| - 4`, with every
  component of `G[D]` meeting `Q ∩ D`.  The proof repeatedly removes a non-cut leaf `≠` the
  component's anchor from a spanning tree of a `C`-component; the component count is
  controlled by `3 · #components ≤ |C|`.
* `delZ_s4_k1_fiber` — **fibre lemma**: for a fibre with `deg ≥ 4` and anchors
  `Q = C ∩ (N(u) ∪ N(z))`, the peeled `D` (`|D| ≤ |C| - 4`) dominates every buried vertex
  (`int ≥ 4` forces `|D| ≥ |C| - 4 > |C| - 5 ≥` the number of non-neighbours).
* `delZ_s4_k1_cds_of_uz` — **assembly**: with `u ~ z`,
  * both fibres `≥ 4`: `D = {u, z} ∪ D₀ ∪ D₁` has `|D| = 2 + (|C₀| - 4) + (|C₁| - 4) = n - 8`;
  * one fibre is a `K₃` (`|C₀| = 3` or `|C₁| = 3`): the `K₃` is fully adjacent to `u`, the
    other fibre has no `z`-neighbour, and `D = {u} ∪ D₁` (leaving `z` out) has
    `|D| = 1 + (|C₁| - 4) = n - 8`.
  In both cases `D` is a connected dominating set, contradicting `Ls G < 8`.
* `delZ_s4_cds_contra` (from `DelZ_S4_11to16_NonTough`) converts the CDS into `False`.

## What remains (open)

The `u ≁ z` branch.  Sampling (`_w/out/R38_190/s4/S4_K1_PLAN.md`, `_k1_probe_cds.py`)
shows that `∃ CDS ≤ n - 8` still holds in essentially all such configurations for `n ≥ 13`
(and the rare `n = 11, 12` exceptions are traceable), but a *uniform* construction needs
one more vertex for the `u`-`z` connection: the naive `D = {u, z} ∪ D₀ ∪ D₁` from
`delZ_s4_k1_fiber` is connected in `G` only when some `Dᵢ`-component contains both an
`N(u)`-anchor and an `N(z)`-anchor (the fibre containing a `u`-`z` path).  This is *false*
in general with `|Dᵢ| = |Cᵢ| - 4` (verified exhaustively for `n = 13` cell `(4, 7)`:
~16% of configurations have no such `Dᵢ`); those cases need either a prescribed-vertex
peeling (`r ∈ Dᵢ`) or the sharper per-fibre bound (`κ(C) ≤ |C| - 5` when `#components(C) ≥ 3`,
or `= 2` and `|C| ≥ 7`, which leaves one spare vertex for the connection).

0 sorry, no custom axioms, no `native_decide`.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **`hE1` socket shape, `u ~ z` branch.**  This is the `k = 1` socket of
`R38_S4_Assembly.lean` (`delZ_nonOneTough_s4_11to16_of_sockets`) with the extra hypothesis
that the cut vertex `u` (the unique element of `S`) is adjacent to `z`. -/
theorem delZ_s4_k1_contra_of_uz_socket (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8)
    (hn : 11 ≤ Fintype.card V ∧ Fintype.card V ≤ 16)
    (S : Finset V) (hzS : z ∉ S) (hS1 : S.card = 1)
    (huz : ∀ u : V, S = {u} → G.Adj u z)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 2) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    IsTraceable G :=
  delZ_s4_k1_contra_of_uz G hConn z hrest hdz hLs hn S hzS hS1 huz f hf hno

/-- The peeling lemma (re-exported for downstream use). -/
theorem delZ_s4_k1_peel_apply (G : SimpleGraph V) [DecidableRel G.Adj] (C Q : Finset V)
    (h5 : 5 ≤ C.card)
    (hδ : ∀ v ∈ C, 2 ≤ (G.neighborFinset v ∩ C).card)
    (hQ : ∀ v ∈ C, ∃ q ∈ C ∩ Q, ReachIn G C v q) :
    ∃ D ⊆ C, D.card = C.card - 4 ∧ (∀ v ∈ D, ∃ q ∈ D ∩ Q, ReachIn G D v q) :=
  delZ_s4_k1_peel G C Q h5 hδ hQ

/-- The fibre lemma (re-exported for downstream use). -/
theorem delZ_s4_k1_fiber_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (u z : V) (C Q : Finset V)
    (h3 : 3 ≤ C.card) (hzC : z ∉ C) (huC : u ∉ C)
    (hclosed : ∀ v ∈ C, ∀ w : V, G.Adj v w → w ∈ C ∨ w = u ∨ w = z)
    (hmin : ∀ v ∈ C, 2 ≤ (G.neighborFinset v ∩ C).card)
    (hdeg : ∀ v ∈ C, 4 ≤ G.degree v)
    (hQeq : Q = C.filter (fun w => G.Adj w u ∨ G.Adj w z))
    (hQ : ∀ v ∈ C, ∃ q ∈ C ∩ Q, ReachIn G C v q) :
    ∃ D ⊆ C, D.card ≤ C.card - 4 ∧
      (∀ v ∈ D, ∃ q ∈ D ∩ Q, ReachIn G D v q) ∧
      (∀ v ∈ C, v ∉ D → (G.Adj v u ∨ G.Adj v z) ∨ ∃ w ∈ D, G.Adj v w) :=
  delZ_s4_k1_fiber G u z C Q h3 hzC huC hclosed hmin hdeg hQeq hQ

#print axioms WOWII190.delZ_s4_k1_peel_apply
#print axioms WOWII190.delZ_s4_k1_fiber_apply
#print axioms WOWII190.delZ_s4_k1_cds_of_uz
#print axioms WOWII190.delZ_s4_k1_contra_of_uz_socket

end WOWII190
