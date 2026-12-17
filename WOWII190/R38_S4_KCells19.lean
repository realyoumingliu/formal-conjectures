import WOWII190.R38_S4_KCells18

/-!
# `R38_S4_KCells19.lean` — `s = 4`, `k >= 3`, `hTdisc`: the `hstar3` interface layer

This file isolates the remaining block `hstar3` of `s4w18_socket_of_hstar3`
(`R38_S4_KCells18`) and provides the reusable interface for it:

1. `S4W19NoStar3 G` — the *negation* of the 3-star witness conclusion, as a named predicate.
2. `s4w19_noStar3_union_le` / `s4w19_noStar3_outside_le` — cardinal consequences of
   `S4W19NoStar3 G`: the closed-neighbourhood union of a 3-star has `<= 10` vertices, and the
   part of `N[v] U N[w]` outside `N[u]` has `<= 9 - deg u` vertices.
3. `s4w19_star3_S_formula` — the **exact** 3-star size formula for a centre `s in S` and two
   leaves `v, w in W` lying in **distinct fibres** (assembled from `s4w16_star3_TW_split`
   and `s4w16_star3_W_decomp` of `R38_S4_KCells16`).
4. `s4w19_star3_of_formula_ge` — the corresponding witness criterion.
5. `s4w19_noStar3_S_formula_le` — under `S4W19NoStar3 G` the formula is `<= 10`.
6. Reductions of `hstar3` (the exact binder of `s4w18_socket_of_hstar3`) to:
   * `hcontra` (`False` from any socket instance) — `s4w19_hstar3_of_contra`;
   * a **connected surplus-8 set** (`s4_connected_surplus_contra`) — `s4w19_hstar3_of_surplus`;
   * a **CDS of size `<= n - 8`** (`delZ_s4_cds_contra`) — `s4w19_hstar3_of_cds`;
   * the equivalence with `not S4W19NoStar3` on every socket instance — `s4w19_hstar3_iff_noStar3`;
   * the socket wrapper `s4w19_socket_of_contra` (feeds `s4w18_socket_of_hstar3`).

No `sorry`, no `native_decide`, no new axioms.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### 0. `hstar3`'s negation as a named predicate -/

/-- **No 3-star witness**: every 3-star (centre `u`, two distinct neighbours `v, w`) has
closed-neighbourhood union of size at most `10`.  This is the exact negation of the
conclusion of `hstar3` in `s4w18_socket_of_hstar3`. -/
def S4W19NoStar3 (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w →
    ((insert u (insert v ({w} : Finset V))).biUnion (fun x => closedN G x)).card ≤ 10

private lemma s4w19_biUnion_triple (G : SimpleGraph V) [DecidableRel G.Adj] (u v w : V) :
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

/-- Equivalent closed-neighbourhood form of `S4W19NoStar3`. -/
theorem s4w19_noStar3_union_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (hno3 : S4W19NoStar3 G) {u v w : V}
    (huv : G.Adj u v) (huw : G.Adj u w) (hvw : v ≠ w) :
    (closedN G u ∪ closedN G v ∪ closedN G w).card ≤ 10 := by
  rw [← s4w19_biUnion_triple G u v w]
  exact hno3 u v w huv huw hvw

/-- Under `S4W19NoStar3 G`, the part of `N[v] U N[w]` outside `N[u]` has at most
`9 - deg u` vertices. -/
theorem s4w19_noStar3_outside_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (hno3 : S4W19NoStar3 G) {u v w : V}
    (huv : G.Adj u v) (huw : G.Adj u w) (hvw : v ≠ w) :
    ((closedN G v ∪ closedN G w) \ closedN G u).card ≤ 9 - G.degree u := by
  classical
  have hle := s4w19_noStar3_union_le G hno3 huv huw hvw
  have hun : closedN G u ∪ ((closedN G v ∪ closedN G w) \ closedN G u)
      = closedN G u ∪ closedN G v ∪ closedN G w := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hdisj : Disjoint (closedN G u) ((closedN G v ∪ closedN G w) \ closedN G u) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact (Finset.mem_sdiff.mp hx').2 hx
  have hcard : (closedN G u ∪ ((closedN G v ∪ closedN G w) \ closedN G u)).card
      = (closedN G u).card + ((closedN G v ∪ closedN G w) \ closedN G u).card :=
    Finset.card_union_of_disjoint hdisj
  rw [hun] at hcard
  have hcu : (closedN G u).card = G.degree u + 1 := card_closedN G u
  omega

/-- Single-neighbour corollary: `|N[v] \ N[u]| <= 9 - deg u`. -/
theorem s4w19_noStar3_single_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (hno3 : S4W19NoStar3 G) {u v w : V}
    (huv : G.Adj u v) (huw : G.Adj u w) (hvw : v ≠ w) :
    (closedN G v \ closedN G u).card ≤ 9 - G.degree u := by
  have hsub : closedN G v \ closedN G u ⊆ (closedN G v ∪ closedN G w) \ closedN G u := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hx.1, hx.2⟩
  exact le_trans (Finset.card_le_card hsub) (s4w19_noStar3_outside_le G hno3 huv huw hvw)

/-! ### 1. The exact 3-star size formula for an `S`-centred star with distinct-fibre leaves -/

/-- **Exact 3-star formula** (`S`-centred, distinct fibres): for `s in S` and two neighbours
`v, w in W` lying in distinct fibres,
```
|N[{s,v,w}]| = |N_T(s) U N_T(v) U N_T(w)|
             + |N_W(s)|
             + |(N(v) ∩ F_v) \ N_W(s)|
             + |(N(w) ∩ F_w) \ N_W(s)| .
```
Assembled from `s4w16_star3_TW_split` and `s4w16_star3_W_decomp`. -/
theorem s4w19_star3_S_formula (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (S : Finset V) (hzS : z ∉ S)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (s : V) (hs : s ∈ S)
    (v : V) (hvz : v ≠ z) (hvS : v ∉ S) (hsv : G.Adj s v)
    (w : V) (hwz : w ≠ z) (hwS : w ∉ S) (hsw : G.Adj s w)
    (hij : f ⟨v, hvz, hvS⟩ ≠ f ⟨w, hwz, hwS⟩) :
    ((insert s (insert v ({w} : Finset V))).biUnion (fun x => closedN G x)).card
      = ((G.neighborFinset s ∩ (S ∪ {z})) ∪ (G.neighborFinset v ∩ (S ∪ {z}))
          ∪ (G.neighborFinset w ∩ (S ∪ {z}))).card
        + (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card
        + ((G.neighborFinset v ∩ delZ_s4_cutFiber z S f (f ⟨v, hvz, hvS⟩))
            \ (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z})))).card
        + ((G.neighborFinset w ∩ delZ_s4_cutFiber z S f (f ⟨w, hwz, hwS⟩))
            \ (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z})))).card := by
  classical
  have hsplit := s4w16_star3_TW_split G z S s v w
  have hW := s4w16_star3_W_decomp G z S hzS f hno s hs v hvz hvS hsv w hwz hwS hsw hij
  have hT : (closedN G s ∪ closedN G v ∪ closedN G w) ∩ (S ∪ {z})
      = (G.neighborFinset s ∩ (S ∪ {z})) ∪ (G.neighborFinset v ∩ (S ∪ {z}))
          ∪ (G.neighborFinset w ∩ (S ∪ {z})) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxU, hxT⟩ := Finset.mem_inter.mp hx
      rcases Finset.mem_union.mp hxU with h | h
      · rcases Finset.mem_union.mp h with h1 | h2
        · rcases Finset.mem_insert.mp h1 with hxs | hNs
          · rw [hxs] at hxT ⊢
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v s).mpr hsv.symm, hxT⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_inter.mpr ⟨hNs, hxT⟩))
        · rcases Finset.mem_insert.mp h2 with hxv | hNv
          · exfalso
            rw [hxv] at hxT
            rcases Finset.mem_union.mp hxT with hS | hz
            · exact hvS hS
            · exact hvz (Finset.mem_singleton.mp hz)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_inter.mpr ⟨hNv, hxT⟩))
      · rcases Finset.mem_insert.mp h with hxw | hNw
        · exfalso
          rw [hxw] at hxT
          rcases Finset.mem_union.mp hxT with hS | hz
          · exact hwS hS
          · exact hwz (Finset.mem_singleton.mp hz)
        · exact Finset.mem_union_right _
            (Finset.mem_inter.mpr ⟨hNw, hxT⟩)
    · intro hx
      refine Finset.mem_inter.mpr ⟨?_, ?_⟩
      · rcases Finset.mem_union.mp hx with h | h
        · rcases Finset.mem_union.mp h with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_insert_of_mem (Finset.mem_inter.mp h1).1))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_insert_of_mem (Finset.mem_inter.mp h2).1))
        · exact Finset.mem_union_right _
            (Finset.mem_insert_of_mem (Finset.mem_inter.mp h).1)
      · rcases Finset.mem_union.mp hx with h | h
        · rcases Finset.mem_union.mp h with h1 | h2
          · exact (Finset.mem_inter.mp h1).2
          · exact (Finset.mem_inter.mp h2).2
        · exact (Finset.mem_inter.mp h).2
  rw [hsplit, hT, hW]
  omega

/-- **Witness criterion**: if the exact formula quantity is `>= 11` for some `S`-centred star
with distinct-fibre leaves, then `hstar3`'s conclusion holds (centre `s`). -/
theorem s4w19_star3_of_formula_ge (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (S : Finset V) (hzS : z ∉ S)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (s : V) (hs : s ∈ S)
    (v : V) (hvz : v ≠ z) (hvS : v ∉ S) (hsv : G.Adj s v)
    (w : V) (hwz : w ≠ z) (hwS : w ∉ S) (hsw : G.Adj s w)
    (hij : f ⟨v, hvz, hvS⟩ ≠ f ⟨w, hwz, hwS⟩)
    (hge : 11 ≤ ((G.neighborFinset s ∩ (S ∪ {z})) ∪ (G.neighborFinset v ∩ (S ∪ {z}))
          ∪ (G.neighborFinset w ∩ (S ∪ {z}))).card
        + (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card
        + ((G.neighborFinset v ∩ delZ_s4_cutFiber z S f (f ⟨v, hvz, hvS⟩))
            \ (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z})))).card
        + ((G.neighborFinset w ∩ delZ_s4_cutFiber z S f (f ⟨w, hwz, hwS⟩))
            \ (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z})))).card) :
    ∃ (u v w : V), G.Adj u v ∧ G.Adj u w ∧ v ≠ w ∧
      11 ≤ ((insert u (insert v ({w} : Finset V))).biUnion (fun x => closedN G x)).card := by
  have hvw : v ≠ w := by
    intro h
    subst h
    exact hij rfl
  refine ⟨s, v, w, hsv, hsw, hvw, ?_⟩
  rw [s4w19_star3_S_formula G z S hzS f hno s hs v hvz hvS hsv w hwz hwS hsw hij]
  exact hge

/-- **No-witness inequality**: under `S4W19NoStar3 G`, the exact formula quantity for every
`S`-centred star with distinct-fibre leaves is `<= 10`. -/
theorem s4w19_noStar3_S_formula_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (S : Finset V) (hzS : z ∉ S)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hno3 : S4W19NoStar3 G)
    (s : V) (hs : s ∈ S)
    (v : V) (hvz : v ≠ z) (hvS : v ∉ S) (hsv : G.Adj s v)
    (w : V) (hwz : w ≠ z) (hwS : w ∉ S) (hsw : G.Adj s w)
    (hij : f ⟨v, hvz, hvS⟩ ≠ f ⟨w, hwz, hwS⟩) :
    ((G.neighborFinset s ∩ (S ∪ {z})) ∪ (G.neighborFinset v ∩ (S ∪ {z}))
          ∪ (G.neighborFinset w ∩ (S ∪ {z}))).card
        + (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card
        + ((G.neighborFinset v ∩ delZ_s4_cutFiber z S f (f ⟨v, hvz, hvS⟩))
            \ (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z})))).card
        + ((G.neighborFinset w ∩ delZ_s4_cutFiber z S f (f ⟨w, hwz, hwS⟩))
            \ (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z})))).card ≤ 10 := by
  have hvw : v ≠ w := by
    intro h
    subst h
    exact hij rfl
  have h := s4w19_noStar3_union_le G hno3 hsv hsw hvw
  rw [← s4w19_biUnion_triple G s v w] at h
  rwa [s4w19_star3_S_formula G z S hzS f hno s hs v hvz hvS hsv w hwz hwS hsw hij] at h

/-! ### 2. Reductions of `hstar3` to explicit combinatorial inputs -/

/-- **`hstar3` from `False` on every socket instance**: if every socket instance (with
`n != 11`) is contradictory, then the `hstar3` binder of `s4w18_socket_of_hstar3` holds. -/
theorem s4w19_hstar3_of_contra (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    (hcontra : ∀ (S : Finset V), z ∉ S → 3 ≤ S.card →
      (∀ s ∈ S, ∃ w : V, w ≠ z ∧ w ∉ S ∧ G.Adj s w) →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ IsConnectedSet G (S ∪ {z}) → Fintype.card V ≠ 11 → False) :
    ∀ (S : Finset V), z ∉ S → 3 ≤ S.card →
      (∀ s ∈ S, ∃ w : V, w ≠ z ∧ w ∉ S ∧ G.Adj s w) →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ IsConnectedSet G (S ∪ {z}) → Fintype.card V ≠ 11 →
      ∃ (u v w : V), G.Adj u v ∧ G.Adj u w ∧ v ≠ w ∧
        11 ≤ ((insert u (insert v ({w} : Finset V))).biUnion
          (fun x => closedN G x)).card := by
  intro S hzS hS3 hfib f hf hno hTdisc h11
  exact (hcontra S hzS hS3 hfib f hf hno hTdisc h11).elim

/-- **`hstar3` from connected surplus-8 sets**: if every socket instance (with `n != 11`)
admits a connected set `D0` with `|N[D0]| >= |D0| + 8`, then `hstar3` holds (via
`s4_connected_surplus_contra`). -/
theorem s4w19_hstar3_of_surplus (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hLs : Ls G < 8) (hn1 : 11 ≤ Fintype.card V)
    (hsurp : ∀ (S : Finset V), z ∉ S → 3 ≤ S.card →
      (∀ s ∈ S, ∃ w : V, w ≠ z ∧ w ∉ S ∧ G.Adj s w) →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ IsConnectedSet G (S ∪ {z}) → Fintype.card V ≠ 11 →
      ∃ D0 : Finset V, IsConnectedSet G D0 ∧
        D0.card + 8 ≤ (D0.biUnion (fun v => closedN G v)).card) :
    ∀ (S : Finset V), z ∉ S → 3 ≤ S.card →
      (∀ s ∈ S, ∃ w : V, w ≠ z ∧ w ∉ S ∧ G.Adj s w) →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ IsConnectedSet G (S ∪ {z}) → Fintype.card V ≠ 11 →
      ∃ (u v w : V), G.Adj u v ∧ G.Adj u w ∧ v ≠ w ∧
        11 ≤ ((insert u (insert v ({w} : Finset V))).biUnion
          (fun x => closedN G x)).card := by
  refine s4w19_hstar3_of_contra G z ?_
  intro S hzS hS3 hfib f hf hno hTdisc h11
  obtain ⟨D0, hD0conn, hN⟩ := hsurp S hzS hS3 hfib f hf hno hTdisc h11
  exact s4_connected_surplus_contra G hConn hLs hn1 D0 hD0conn hN

/-- **`hstar3` from small CDSs**: if every socket instance (with `n != 11`) admits a
connected dominating set of size `<= n - 8`, then `hstar3` holds (via
`delZ_s4_cds_contra`). -/
theorem s4w19_hstar3_of_cds (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hLs : Ls G < 8) (hn1 : 11 ≤ Fintype.card V)
    (hcds : ∀ (S : Finset V), z ∉ S → 3 ≤ S.card →
      (∀ s ∈ S, ∃ w : V, w ≠ z ∧ w ∉ S ∧ G.Adj s w) →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ IsConnectedSet G (S ∪ {z}) → Fintype.card V ≠ 11 →
      ∃ D : Finset V, D.card ≤ Fintype.card V - 8 ∧
        IsConnectedSet G D ∧ IsDomSet G D) :
    ∀ (S : Finset V), z ∉ S → 3 ≤ S.card →
      (∀ s ∈ S, ∃ w : V, w ≠ z ∧ w ∉ S ∧ G.Adj s w) →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ IsConnectedSet G (S ∪ {z}) → Fintype.card V ≠ 11 →
      ∃ (u v w : V), G.Adj u v ∧ G.Adj u w ∧ v ≠ w ∧
        11 ≤ ((insert u (insert v ({w} : Finset V))).biUnion
          (fun x => closedN G x)).card := by
  refine s4w19_hstar3_of_contra G z ?_
  intro S hzS hS3 hfib f hf hno hTdisc h11
  obtain ⟨D, hDc, hDconn, hDdom⟩ := hcds S hzS hS3 hfib f hf hno hTdisc h11
  exact delZ_s4_cds_contra G hLs hn1 D hDc hDconn hDdom

/-- **`hstar3` equivalent to "no socket instance is no-witness"** (the exact binder of
`s4w18_socket_of_hstar3`). -/
theorem s4w19_hstar3_iff_noStar3 (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) :
    (∀ (S : Finset V), z ∉ S → 3 ≤ S.card →
      (∀ s ∈ S, ∃ w : V, w ≠ z ∧ w ∉ S ∧ G.Adj s w) →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ IsConnectedSet G (S ∪ {z}) → Fintype.card V ≠ 11 →
      ∃ (u v w : V), G.Adj u v ∧ G.Adj u w ∧ v ≠ w ∧
        11 ≤ ((insert u (insert v ({w} : Finset V))).biUnion
          (fun x => closedN G x)).card)
    ↔
    (∀ (S : Finset V), z ∉ S → 3 ≤ S.card →
      (∀ s ∈ S, ∃ w : V, w ≠ z ∧ w ∉ S ∧ G.Adj s w) →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ IsConnectedSet G (S ∪ {z}) → Fintype.card V ≠ 11 →
      ¬ S4W19NoStar3 G) := by
  constructor
  · intro h S hzS hS3 hfib f hf hno hTdisc h11 hns
    obtain ⟨u, v, w, huv, huw, hvw, hc⟩ := h S hzS hS3 hfib f hf hno hTdisc h11
    exact not_le.mpr hc (hns u v w huv huw hvw)
  · intro h S hzS hS3 hfib f hf hno hTdisc h11
    have hns := h S hzS hS3 hfib f hf hno hTdisc h11
    unfold S4W19NoStar3 at hns
    push_neg at hns
    obtain ⟨u, v, w, huv, huw, hvw, hgt⟩ := hns
    exact ⟨u, v, w, huv, huw, hvw, by omega⟩

/-- **Socket wrapper**: plug `hstar3` (in `s4w19_hstar3_of_contra` form) into
`s4w18_socket_of_hstar3`, yielding the full `hTdisc` socket. -/
theorem s4w19_socket_of_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hn1 : 11 ≤ Fintype.card V) (hn2 : Fintype.card V ≤ 16)
    (hLs : Ls G < 8)
    (hcontra : ∀ (S : Finset V), z ∉ S → 3 ≤ S.card →
      (∀ s ∈ S, ∃ w : V, w ≠ z ∧ w ∉ S ∧ G.Adj s w) →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ IsConnectedSet G (S ∪ {z}) → Fintype.card V ≠ 11 → False) :
    ∀ (S : Finset V), z ∉ S → 3 ≤ S.card →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ IsConnectedSet G (S ∪ {z}) → IsTraceable G :=
  s4w18_socket_of_hstar3 G hConn z hrest hdz hn1 hn2 hLs
    (s4w19_hstar3_of_contra G z hcontra)

#check @WOWII190.s4w19_noStar3_union_le
#check @WOWII190.s4w19_noStar3_outside_le
#check @WOWII190.s4w19_noStar3_single_le
#check @WOWII190.s4w19_star3_S_formula
#check @WOWII190.s4w19_star3_of_formula_ge
#check @WOWII190.s4w19_noStar3_S_formula_le
#check @WOWII190.s4w19_hstar3_of_contra
#check @WOWII190.s4w19_hstar3_of_surplus
#check @WOWII190.s4w19_hstar3_of_cds
#check @WOWII190.s4w19_hstar3_iff_noStar3
#check @WOWII190.s4w19_socket_of_contra

#print axioms WOWII190.s4w19_noStar3_union_le
#print axioms WOWII190.s4w19_noStar3_outside_le
#print axioms WOWII190.s4w19_star3_S_formula
#print axioms WOWII190.s4w19_star3_of_formula_ge
#print axioms WOWII190.s4w19_noStar3_S_formula_le
#print axioms WOWII190.s4w19_hstar3_of_contra
#print axioms WOWII190.s4w19_hstar3_of_surplus
#print axioms WOWII190.s4w19_hstar3_of_cds
#print axioms WOWII190.s4w19_hstar3_iff_noStar3
#print axioms WOWII190.s4w19_socket_of_contra

end WOWII190
