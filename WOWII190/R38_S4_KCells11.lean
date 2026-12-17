import WOWII190.R38_S4_KCells10
import WOWII190.R38_S4_FiberDelta
import WOWII190.CaseS2

/-!
# `R38_S4_KCells11.lean` — `s = 4`, `k ≥ 3`: the `hTdisc` socket (`T = S ∪ {z}` disconnected)

## Status (milestone 11)

The star-witness reduction `S4StarWitness` of `R38_S4_KCells10` was **disproved** by an
explicit `n = 11`, `|S| = 4` counterexample (see `_w/out/R38_190/s4/STATUS_S4_KCells.md`,
milestone 10): the graph satisfies every `hTdisc` socket hypothesis and `Ls G = 7 < 8`, but
no star `{u} ∪ A` (`|A| ≤ 2`) reaches `|N[{u} ∪ A]| ≥ |A| + 9`.  The `hTdisc` socket itself
is *not* refuted: that graph is traceable (`5-0-9-1-8-3-6-7-2-10-4`).

What is **proved in this file** (no `sorry`, axiom-clean):

1. `s4_tdisc_star_derived` — **necessary conditions** for any `hTdisc` socket instance under
   `Ls G < 8`: no vertex has degree `≥ 8`, and no edge `u ~ v` satisfies
   `|closedN u ∪ closedN v| ≥ 10` (else the star witnesses of `KCells10` contradict `hLs`).
   In particular in the remaining `T`-disconnected case **`Δ ≤ 7` and every edge is
   "small" (`≤ 9` closed-neighbourhood union)**.
2. `s4_tdisc_delta_le7`, `s4_tdisc_edge_le9` — the two halves separately.
3. `s4_tdisc_fiber_no_cross` — distinct fibres of `delZ_s4_cutFiber` have **no edge between
   them** (public version of the private fibre-closure facts).
4. `s4_tdisc_card_bounds` — `2 * S.card + 2 ≤ n`, `S.card ≤ 7` and every fibre is nonempty.
5. `s4_tdisc_fiber_card_lb` — re-export of `delZ_s4_cutFiber_lb_s4`:
   `4 - S.card ≤ |F_i|` for every fibre.
6. `s4_isTraceable_of_list` — public helper: a duplicate-free adjacency chain covering `V`
   gives `IsTraceable G` (used by the earlier per-cell traceability engines).

## Mathematical status of the `hTdisc` socket (computational evidence, milestone 11)

* Every **non-traceable** socket instance found by CP-SAT / exhaustive search (all
  `|S| ∈ {3..7}`, `11 ≤ n ≤ 16`) violates `Ls < 8`:
  - `k = 4, n = 11`, `z` with no fibre-neighbour (`c(G − S) ≥ |S| + 2 ⇒ non-traceable`):
    exhaustive over all 6032 valid instances — every one has a CDS of size `≤ 3`, so
    `Ls G ≥ n - 3 = 8` (contradiction with `hLs`).
  - lazy-CDS-blocking CP-SAT (`tdisc11_ce.py`) over sockets with a separator `X`,
    `c(G − X) ≥ |X| + 2`: every solution has `minCDS ≤ 4`, whereas `Ls < 8` requires
    `minCDS ≥ n - 7 ≥ 4` (and `≥ 5` for `n ≥ 12`).
* The `n = 11` cell is the only one where a socket instance with `Ls < 8` exists at all, and
  it needs genuine **positive traceability** (the counterexample `minCDS = 4`, `Ls = 7`).
* Hence the `hTdisc` socket is expected to be **true**, and the proof must be a positive
  (Hamiltonian-path / fibre-slot) construction — see `STATUS_S4_KCells.md` for the
  recommended structure (order `T`, insert one fibre path per gap).
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### 1. Necessary conditions: `Δ ≤ 7` and every edge has a small closed-neighbourhood -/

/-- **No vertex of degree `≥ 8`** under `hLs` (via `s4_star_witness_deg8` +
`s4_star_contra` from `R38_S4_KCells10`). -/
theorem s4_tdisc_deg8_false (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hLs : Ls G < 8) (hn1 : 11 ≤ Fintype.card V)
    (u : V) (hu : 8 ≤ G.degree u) : False := by
  obtain ⟨u', A, hA, hA2, hN⟩ := s4_star_witness_deg8 G u hu
  exact s4_star_contra G hConn hLs hn1 u' A hA hA2 hN

/-- **No edge with `|closedN u ∪ closedN v| ≥ 10`** under `hLs`
(via `s4_star_witness_edge` + `s4_star_contra`). -/
theorem s4_tdisc_edge10_false (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hLs : Ls G < 8) (hn1 : 11 ≤ Fintype.card V)
    (u v : V) (huv : G.Adj u v) (h : 10 ≤ (closedN G u ∪ closedN G v).card) : False := by
  obtain ⟨u', A, hA, hA2, hN⟩ := s4_star_witness_edge G u v huv h
  exact s4_star_contra G hConn hLs hn1 u' A hA hA2 hN

/-- **`Δ ≤ 7`** for every `hLs`-compatible graph in the window. -/
theorem s4_tdisc_delta_le7 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hLs : Ls G < 8) (hn1 : 11 ≤ Fintype.card V) :
    ∀ v : V, G.degree v ≤ 7 := by
  intro v
  by_contra hc
  exact s4_tdisc_deg8_false G hConn hLs hn1 v (by omega)

/-- **Every edge is small**: `|closedN u ∪ closedN v| ≤ 9`. -/
theorem s4_tdisc_edge_le9 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hLs : Ls G < 8) (hn1 : 11 ≤ Fintype.card V) :
    ∀ u v : V, G.Adj u v → (closedN G u ∪ closedN G v).card ≤ 9 := by
  intro u v huv
  by_contra hc
  exact s4_tdisc_edge10_false G hConn hLs hn1 u v huv (by omega)

/-- **`hTdisc` socket derived bounds.**  Every `T`-disconnected socket instance under
`Ls G < 8` has `Δ ≤ 7` and all edges small — the two hard constraints that a future
positive traceability proof may use as data. -/
theorem s4_tdisc_star_derived (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V)
    (hLs : Ls G < 8) (hn1 : 11 ≤ Fintype.card V)
    (S : Finset V) (hzS : z ∉ S) (hS3 : 3 ≤ S.card)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hTdisc : ¬ IsConnectedSet G (S ∪ {z})) :
    (∀ v : V, G.degree v ≤ 7) ∧
      (∀ u v : V, G.Adj u v → (closedN G u ∪ closedN G v).card ≤ 9) :=
  ⟨s4_tdisc_delta_le7 G hConn hLs hn1, s4_tdisc_edge_le9 G hConn hLs hn1⟩

/-- Corollary in `False`-form: `hTdisc` plus a vertex of degree `≥ 8` contradicts `hLs`. -/
theorem s4_tdisc_contra_of_deg8 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hLs : Ls G < 8) (hn1 : 11 ≤ Fintype.card V)
    (u : V) (hu : 8 ≤ G.degree u) : False :=
  s4_tdisc_deg8_false G hConn hLs hn1 u hu

/-- Corollary in `False`-form: `hTdisc` plus an edge with big closed neighbourhood
contradicts `hLs`. -/
theorem s4_tdisc_contra_of_edge10 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hLs : Ls G < 8) (hn1 : 11 ≤ Fintype.card V)
    (u v : V) (huv : G.Adj u v) (h : 10 ≤ (closedN G u ∪ closedN G v).card) : False :=
  s4_tdisc_edge10_false G hConn hLs hn1 u v huv h

/-! ### 2. Fibre structure of the `T`-disconnected socket -/

/-- **Distinct fibres have no edge between them.** -/
theorem s4_tdisc_fiber_no_cross (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (S : Finset V) {k : ℕ}
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    {i j : Fin k} (hij : i ≠ j) {a b : V}
    (ha : a ∈ delZ_s4_cutFiber z S f i) (hb : b ∈ delZ_s4_cutFiber z S f j) :
    ¬ G.Adj a b := by
  intro hadj
  simp only [delZ_s4_cutFiber, mem_filter] at ha hb
  obtain ⟨ha1, ha2⟩ := ha.2
  obtain ⟨hb1, hb2⟩ := hb.2
  have h := hno ⟨a, ha1⟩ ⟨b, hb1⟩ hadj
  rw [ha2, hb2] at h
  exact hij h

/-- **A fibre is `S`- and `z`-free.** -/
theorem s4_tdisc_fiber_not_mem (z : V) (S : Finset V) {k : ℕ}
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k) (i : Fin k) :
    z ∉ delZ_s4_cutFiber z S f i ∧ Disjoint (delZ_s4_cutFiber z S f i) S :=
  ⟨delZ_s4_cutFiber_not_mem_z z S f i, delZ_s4_cutFiber_disjoint_S z S f i⟩

/-- **Cardinality bounds for the socket data**: `2|S| + 2 ≤ n`, `|S| ≤ 7`, and every fibre
is nonempty. -/
theorem s4_tdisc_card_bounds (z : V) (S : Finset V) (hzS : z ∉ S)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f) (hn2 : Fintype.card V ≤ 16) :
    2 * S.card + 2 ≤ Fintype.card V ∧ S.card ≤ 7 ∧
      ∀ i : Fin (S.card + 1), 1 ≤ (delZ_s4_cutFiber z S f i).card := by
  have hsum : ∑ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card
      = Fintype.card V - 1 - S.card := delZ_s4_cutFiber_sum_card z S f hzS
  have hfib : ∀ i : Fin (S.card + 1), 1 ≤ (delZ_s4_cutFiber z S f i).card := fun i =>
    Finset.card_pos.mpr (delZ_s4_cutFiber_nonempty z S f hf i)
  have hle : S.card + 1
      ≤ ∑ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card := by
    calc S.card + 1 = (Finset.univ : Finset (Fin (S.card + 1))).card := by simp
      _ = ∑ i : Fin (S.card + 1), (1 : ℕ) := by simp
      _ ≤ ∑ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card :=
          Finset.sum_le_sum fun i _ => hfib i
  have h1 : 2 * S.card + 2 ≤ Fintype.card V := by omega
  exact ⟨h1, by omega, hfib⟩

/-- **Fibre size lower bound** (re-export of `delZ_s4_cutFiber_lb_s4`): every fibre of a
`k`-fold cut has at least `4 - k` vertices. -/
theorem s4_tdisc_fiber_card_lb (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (S : Finset V) {k : ℕ}
    (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v) (hzS : z ∉ S)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (k + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hSk : S.card = k) (i : Fin (k + 1)) :
    4 - k ≤ (delZ_s4_cutFiber z S f i).card :=
  delZ_s4_cutFiber_lb_s4 G z S hrest hzS f hf hno hSk i

/-! ### 3. Public traceability helper: adjacency chain covering `V` -/

/-- **Traceability from an adjacency chain**: if `L` is a duplicate-free list of length
`|V|` whose consecutive entries are adjacent, then `G` is traceable. -/
theorem s4_isTraceable_of_list (G : SimpleGraph V) (L : List V)
    (hlen : L.length = Fintype.card V) (hpos : 0 < L.length)
    (hnodup : L.Nodup) (hchain : L.IsChain G.Adj) : IsTraceable G := by
  let P : PathVec G (L.length - 1) := {
    f := fun i => L[i.1]'(by omega)
    inj := fun i j hij => Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hij)
    adj := fun t => List.isChain_iff_getElem.mp hchain t.1 (by omega)
  }
  exact ⟨P.f 0, P.f (Fin.last (L.length - 1)),
    PathVec.toWalkAux (L.length - 1) P.f P.adj,
    P.isHamiltonian_of_card_eq (by omega)⟩

#check @WOWII190.s4_tdisc_deg8_false
#check @WOWII190.s4_tdisc_edge10_false
#check @WOWII190.s4_tdisc_delta_le7
#check @WOWII190.s4_tdisc_edge_le9
#check @WOWII190.s4_tdisc_star_derived
#check @WOWII190.s4_tdisc_fiber_no_cross
#check @WOWII190.s4_tdisc_fiber_not_mem
#check @WOWII190.s4_tdisc_card_bounds
#check @WOWII190.s4_tdisc_fiber_card_lb
#check @WOWII190.s4_isTraceable_of_list

#print axioms WOWII190.s4_tdisc_star_derived
#print axioms WOWII190.s4_tdisc_delta_le7
#print axioms WOWII190.s4_tdisc_edge_le9
#print axioms WOWII190.s4_tdisc_fiber_no_cross
#print axioms WOWII190.s4_tdisc_card_bounds
#print axioms WOWII190.s4_tdisc_fiber_card_lb
#print axioms WOWII190.s4_isTraceable_of_list

end WOWII190
