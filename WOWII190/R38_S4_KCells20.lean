import WOWII190.R38_S4_KCells19

/-!
# `R38_S4_KCells20.lean` — `s = 4`, `k >= 3`, `hTdisc`: the `hstar3` reduction layer (session 3)

This file adds a *sharper* target interface for the only remaining block `hstar3`
(`12 <= n <= 16`, see `R38_S4_KCells18.s4w18_socket_of_hstar3` and
`R38_S4_KCells19.s4w19_hstar3_of_surplus`).

Main content:

1. `s4w20_surplus4_of_shape` — **connected surplus-8 4-set template**: a 4-element set
   `{z, s, x, y}` that carries the path `y - z - x - s` and has closed-neighbourhood union
   of size `>= 12` is a connected surplus-8 set (this is exactly the shape observed in every
   computed no-3-star-witness socket instance).  `s4w20_surplus4_of_shape_biUnion` is the
   `biUnion` form.
2. `s4w20_hstar3_of_conn4` — `hstar3` reduces to: every socket instance has a connected
   4-set with `|N[D0]| >= 12`.
3. `s4w20_hstar3_of_shape` — `hstar3` reduces to the existence of a *witness shape*
   `(s, x, y)` with `z ~ x`, `s ~ x`, `z ~ y`, all four distinct, and
   `|N{z,s,x,y}| >= 12`.
4. `s4w20_noStar3_S_simple_le` — formula corollary: for an `S`-centred 3-star with
   distinct-fibre leaves, `|N_T(s) U N_T(v) U N_T(w)| + |N_W(s)| <= 10`.
5. `s4w20_noStar3_coupling` — the **degree coupling inequality** obtained by comparing the
   formula with the degree bound `deg >= 4`:
   `|N_T(v) ∩ N_T(w)| + |N(v)∩F_v∩N_W(s)| + |N(w)∩F_w∩N_W(s)| + 2 >= |N_W(s)|`.
6. `s4w20_deg_split` — fibre closure gives `|N(a) ∩ F_a| + |N(a) ∩ T| = deg a`.
7. `s4w20_deep_fiber_card` / `s4w20_deep_fiber_universal` — a *deep* point (`N_T = ∅`) lives
   in a fibre of size `>= 5`, and in a fibre of size exactly `5` it is adjacent to every
   other point of the fibre.
8. `s4w20_deg_z_pos` — `0 < deg z` (connectivity, `n >= 2`).

No `sorry`, no `native_decide`, no new axioms.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### 0. Helpers -/

private lemma s4w20_biUnion_insert4 (f : V → Finset V) (a b c d : V) :
    ((insert a (insert b (insert c ({d} : Finset V)))).biUnion f)
      = f a ∪ f b ∪ f c ∪ f d := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
  constructor
  · rintro ⟨y, rfl | rfl | rfl | rfl, hx⟩
    · exact Or.inl (Or.inl (Or.inl hx))
    · exact Or.inl (Or.inl (Or.inr hx))
    · exact Or.inl (Or.inr hx)
    · exact Or.inr hx
  · rintro (((h | h) | h) | h)
    · exact ⟨a, Or.inl rfl, h⟩
    · exact ⟨b, Or.inr (Or.inl rfl), h⟩
    · exact ⟨c, Or.inr (Or.inr (Or.inl rfl)), h⟩
    · exact ⟨d, Or.inr (Or.inr (Or.inr rfl)), h⟩

private lemma s4w20_conn_singleton (G : SimpleGraph V) (x : V) :
    IsConnectedSet G ({x} : Finset V) := by
  refine ⟨⟨x, Finset.mem_singleton_self x⟩, ?_⟩
  intro u hu v hv
  rw [Finset.mem_singleton] at hu hv
  subst hv
  subst hu
  exact ⟨SimpleGraph.Walk.nil, by simp⟩

private lemma s4w20_quad_card {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset V).card = 4 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]),
      Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton]

/-! ### 1. Connected surplus-8 `4`-set template -/

/-- **Connected surplus-8 4-set template**: if `{z, s, x, y}` are four distinct vertices
carrying the edges `z ~ x`, `s ~ x`, `z ~ y` (so `y - z - x - s` is a path, hence the set is
connected) and the union of their closed neighbourhoods has at least `12` vertices, then
`{z, s, x, y}` is a connected surplus-8 set. -/
theorem s4w20_surplus4_of_shape (G : SimpleGraph V) [DecidableRel G.Adj]
    {z s x y : V}
    (hzs : z ≠ s) (hzx : z ≠ x) (hzy : z ≠ y)
    (hsx : s ≠ x) (hsy : s ≠ y) (hxy : x ≠ y)
    (hzxe : G.Adj z x) (hsxe : G.Adj s x) (hzye : G.Adj z y)
    (hcard : 12 ≤ (closedN G z ∪ closedN G s ∪ closedN G x ∪ closedN G y).card) :
    ∃ D0 : Finset V, D0.card = 4 ∧ IsConnectedSet G D0 ∧
      12 ≤ (D0.biUnion (fun v => closedN G v)).card := by
  refine ⟨({z, s, x, y} : Finset V), ?_, ?_, ?_⟩
  · exact s4w20_quad_card hzs hzx hzy hsx hsy hxy
  · have h1 : IsConnectedSet G ({z} : Finset V) := s4w20_conn_singleton G z
    have h2 : IsConnectedSet G (insert x ({z} : Finset V)) :=
      isConnectedSet_insert_of_adj G h1 (Finset.mem_singleton_self z) hzxe.symm
    have h3 : IsConnectedSet G (insert s (insert x ({z} : Finset V))) :=
      isConnectedSet_insert_of_adj G h2 (Finset.mem_insert_self x ({z} : Finset V)) hsxe
    have h4 : IsConnectedSet G (insert y (insert s (insert x ({z} : Finset V)))) :=
      isConnectedSet_insert_of_adj G h3
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self z)))
        hzye.symm
    have heq : insert y (insert s (insert x ({z} : Finset V)))
        = ({z, s, x, y} : Finset V) := by
      ext w
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    rwa [← heq]
  · rw [s4w20_biUnion_insert4 (fun v => closedN G v) z s x y]
    exact hcard

/-- `biUnion` form of the surplus-8 4-set template (the shape consumed directly by
`s4w19_hstar3_of_surplus`). -/
theorem s4w20_surplus4_of_shape_biUnion (G : SimpleGraph V) [DecidableRel G.Adj]
    {z s x y : V}
    (hzs : z ≠ s) (hzx : z ≠ x) (hzy : z ≠ y)
    (hsx : s ≠ x) (hsy : s ≠ y) (hxy : x ≠ y)
    (hzxe : G.Adj z x) (hsxe : G.Adj s x) (hzye : G.Adj z y)
    (hcard : 12 ≤ (closedN G z ∪ closedN G s ∪ closedN G x ∪ closedN G y).card) :
    ∃ D0 : Finset V, IsConnectedSet G D0 ∧
      D0.card + 8 ≤ (D0.biUnion (fun v => closedN G v)).card := by
  obtain ⟨D0, hD0card, hD0conn, hD0N⟩ :=
    s4w20_surplus4_of_shape G hzs hzx hzy hsx hsy hxy hzxe hsxe hzye hcard
  exact ⟨D0, hD0conn, by omega⟩

/-! ### 2. Sharper reductions of `hstar3` -/

/-- **`hstar3` from connected surplus-8 4-sets**: if every socket instance (with `n != 11`)
admits a connected set `D0` of size `4` whose closed-neighbourhood union has `>= 12`
vertices, then the `hstar3` binder of `s4w18_socket_of_hstar3` holds. -/
theorem s4w20_hstar3_of_conn4 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hLs : Ls G < 8) (hn1 : 11 ≤ Fintype.card V)
    (h4 : ∀ (S : Finset V), z ∉ S → 3 ≤ S.card →
      (∀ s ∈ S, ∃ w : V, w ≠ z ∧ w ∉ S ∧ G.Adj s w) →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ IsConnectedSet G (S ∪ {z}) → Fintype.card V ≠ 11 →
      ∃ D0 : Finset V, D0.card = 4 ∧ IsConnectedSet G D0 ∧
        12 ≤ (D0.biUnion (fun v => closedN G v)).card) :
    ∀ (S : Finset V), z ∉ S → 3 ≤ S.card →
      (∀ s ∈ S, ∃ w : V, w ≠ z ∧ w ∉ S ∧ G.Adj s w) →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ IsConnectedSet G (S ∪ {z}) → Fintype.card V ≠ 11 →
      ∃ (u v w : V), G.Adj u v ∧ G.Adj u w ∧ v ≠ w ∧
        11 ≤ ((insert u (insert v ({w} : Finset V))).biUnion
          (fun x => closedN G x)).card := by
  refine s4w19_hstar3_of_surplus G hConn z hLs hn1 ?_
  intro S hzS hS3 hfib f hf hno hTdisc h11
  obtain ⟨D0, hD0card, hD0conn, hD0N⟩ := h4 S hzS hS3 hfib f hf hno hTdisc h11
  exact ⟨D0, hD0conn, by omega⟩

/-- **`hstar3` from the witness shape**: if every socket instance (with `n != 11`) admits
four distinct vertices `z, s, x, y` with `z ~ x`, `s ~ x`, `z ~ y` and
`|N{z,s,x,y}| >= 12`, then `hstar3` holds (via `s4w20_surplus4_of_shape_biUnion` and
`s4w19_hstar3_of_surplus`). -/
theorem s4w20_hstar3_of_shape (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hLs : Ls G < 8) (hn1 : 11 ≤ Fintype.card V)
    (hshape : ∀ (S : Finset V), z ∉ S → 3 ≤ S.card →
      (∀ s ∈ S, ∃ w : V, w ≠ z ∧ w ∉ S ∧ G.Adj s w) →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ IsConnectedSet G (S ∪ {z}) → Fintype.card V ≠ 11 →
      ∃ s x y : V, z ≠ s ∧ z ≠ x ∧ z ≠ y ∧ s ≠ x ∧ s ≠ y ∧ x ≠ y ∧
        G.Adj z x ∧ G.Adj s x ∧ G.Adj z y ∧
        12 ≤ (closedN G z ∪ closedN G s ∪ closedN G x ∪ closedN G y).card) :
    ∀ (S : Finset V), z ∉ S → 3 ≤ S.card →
      (∀ s ∈ S, ∃ w : V, w ≠ z ∧ w ∉ S ∧ G.Adj s w) →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ IsConnectedSet G (S ∪ {z}) → Fintype.card V ≠ 11 →
      ∃ (u v w : V), G.Adj u v ∧ G.Adj u w ∧ v ≠ w ∧
        11 ≤ ((insert u (insert v ({w} : Finset V))).biUnion
          (fun x => closedN G x)).card := by
  refine s4w19_hstar3_of_surplus G hConn z hLs hn1 ?_
  intro S hzS hS3 hfib f hf hno hTdisc h11
  obtain ⟨s, x, y, hzs, hzx, hzy, hsx, hsy, hxy, e1, e2, e3, hc⟩ :=
    hshape S hzS hS3 hfib f hf hno hTdisc h11
  exact s4w20_surplus4_of_shape_biUnion G hzs hzx hzy hsx hsy hxy e1 e2 e3 hc

/-! ### 3. Formula corollary and the degree coupling inequality -/

/-- **Formula corollary**: under `S4W19NoStar3 G`, an `S`-centred star with two
distinct-fibre `W`-neighbours satisfies the simplified bound
`|N_T(s) U N_T(v) U N_T(w)| + |N_W(s)| <= 10` (the fibre-neighbour "extras" terms are
non-negative and may be dropped). -/
theorem s4w20_noStar3_S_simple_le (G : SimpleGraph V) [DecidableRel G.Adj]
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
        + (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card ≤ 10 := by
  have h := s4w19_noStar3_S_formula_le G z S hzS f hno hno3 s hs v hvz hvS hsv w hwz hwS hsw hij
  omega

/-- **Degree split from fibre closure**: for `a ∉ T`, the closed fibre split
`|N(a) ∩ F_a| + |N(a) ∩ T| = deg a` holds. -/
theorem s4w20_deg_split (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) (S : Finset V)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (a : V) (haz : a ≠ z) (haS : a ∉ S) :
    (G.neighborFinset a ∩ delZ_s4_cutFiber z S f (f ⟨a, haz, haS⟩)).card
      + (G.neighborFinset a ∩ (S ∪ {z})).card = G.degree a := by
  classical
  set F : Finset V := delZ_s4_cutFiber z S f (f ⟨a, haz, haS⟩) with hF
  have haF : a ∈ F := by
    rw [hF]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩
    exact ⟨⟨haz, haS⟩, rfl⟩
  have hFT : Disjoint F (S ∪ {z}) := by
    rw [Finset.disjoint_left]
    intro x hxF hxT
    rcases Finset.mem_union.mp hxT with hxS | hxz
    · exact (Finset.disjoint_left.mp
        (delZ_s4_cutFiber_disjoint_S z S f (f ⟨a, haz, haS⟩))) hxF hxS
    · have hxz' : x = z := Finset.mem_singleton.mp hxz
      rw [hxz'] at hxF
      exact delZ_s4_cutFiber_not_mem_z z S f (f ⟨a, haz, haS⟩) hxF
  have hsub : G.neighborFinset a ⊆ F ∪ (S ∪ {z}) := by
    intro x hx
    have hax : G.Adj a x := (G.mem_neighborFinset a x).mp hx
    rcases delZ_s4_cutFiber_closed G z S f hno (f ⟨a, haz, haS⟩) a haF x hax with h | h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ h)
    · rw [h]
      exact Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_singleton_self z))
  have hunion : G.neighborFinset a ∩ (F ∪ (S ∪ {z}))
      = (G.neighborFinset a ∩ F) ∪ (G.neighborFinset a ∩ (S ∪ {z})) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    tauto
  have hdisj : Disjoint (G.neighborFinset a ∩ F) (G.neighborFinset a ∩ (S ∪ {z})) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.disjoint_left.mp hFT) (Finset.mem_inter.mp hx1).2 (Finset.mem_inter.mp hx2).2
  rw [← G.card_neighborFinset_eq_degree]
  calc (G.neighborFinset a ∩ F).card + (G.neighborFinset a ∩ (S ∪ {z})).card
      = ((G.neighborFinset a ∩ F) ∪ (G.neighborFinset a ∩ (S ∪ {z}))).card :=
        (Finset.card_union_of_disjoint hdisj).symm
    _ = (G.neighborFinset a).card := by
        rw [← hunion, Finset.inter_eq_left.mpr hsub]

/-- **No-witness degree coupling inequality**: under `S4W19NoStar3 G`, an `S`-centred star
with distinct-fibre `W`-leaves `v, w` satisfies
```
|N_T(v) ∩ N_T(w)| + |N(v) ∩ F_v ∩ N_W(s)| + |N(w) ∩ F_w ∩ N_W(s)| + 2  >=  |N_W(s)| .
```
Derivation: the exact formula `<= 10`, `deg >= 4` on both leaves and
`|N_T(v) U N_T(w)| >= |N_T(v)| + |N_T(w)| - |N_T(v) ∩ N_T(w)|`. -/
theorem s4w20_noStar3_coupling (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hno3 : S4W19NoStar3 G)
    (s : V) (hs : s ∈ S)
    (v : V) (hvz : v ≠ z) (hvS : v ∉ S) (hsv : G.Adj s v)
    (w : V) (hwz : w ≠ z) (hwS : w ∉ S) (hsw : G.Adj s w)
    (hij : f ⟨v, hvz, hvS⟩ ≠ f ⟨w, hwz, hwS⟩) :
    ((G.neighborFinset v ∩ (S ∪ {z})) ∩ (G.neighborFinset w ∩ (S ∪ {z}))).card
      + ((G.neighborFinset v ∩ delZ_s4_cutFiber z S f (f ⟨v, hvz, hvS⟩))
          ∩ (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z})))).card
      + ((G.neighborFinset w ∩ delZ_s4_cutFiber z S f (f ⟨w, hwz, hwS⟩))
          ∩ (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z})))).card
      + 2
      ≥ (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card := by
  classical
  set T : Finset V := S ∪ {z} with hT
  set NW : Finset V := G.neighborFinset s ∩ (Finset.univ \ T) with hNWdef
  set Fv : Finset V := delZ_s4_cutFiber z S f (f ⟨v, hvz, hvS⟩) with hFvdef
  set Fw : Finset V := delZ_s4_cutFiber z S f (f ⟨w, hwz, hwS⟩) with hFwdef
  set NTv : Finset V := G.neighborFinset v ∩ T with hNTv
  set NTw : Finset V := G.neighborFinset w ∩ T with hNTw
  set NTs : Finset V := G.neighborFinset s ∩ T with hNTs
  have hNW : NW = G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z})) := by rw [hNWdef, hT]
  have hNTv' : NTv = G.neighborFinset v ∩ (S ∪ {z}) := by rw [hNTv, hT]
  have hNTw' : NTw = G.neighborFinset w ∩ (S ∪ {z}) := by rw [hNTw, hT]
  have hNTs' : NTs = G.neighborFinset s ∩ (S ∪ {z}) := by rw [hNTs, hT]
  -- the exact formula bound
  have hform := s4w19_noStar3_S_formula_le G z S hzS f hno hno3 s hs v hvz hvS hsv w hwz hwS hsw hij
  rw [← hNTs', ← hNTv', ← hNTw', ← hNW, ← hFvdef, ← hFwdef] at hform
  -- the degree splits
  have hdv := s4w20_deg_split G z S f hno v hvz hvS
  have hdw := s4w20_deg_split G z S f hno w hwz hwS
  rw [← hFvdef, ← hNTv'] at hdv
  rw [← hFwdef, ← hNTw'] at hdw
  have hdegv : 4 ≤ (G.neighborFinset v ∩ Fv).card + NTv.card := by
    rw [hdv]; exact hrest v hvz
  have hdegw : 4 ≤ (G.neighborFinset w ∩ Fw).card + NTw.card := by
    rw [hdw]; exact hrest w hwz
  -- split `|N(v) ∩ F_v|` into the `N_W(s)` part and the rest
  have hspv : ((G.neighborFinset v ∩ Fv) \ NW).card + ((G.neighborFinset v ∩ Fv) ∩ NW).card
      = (G.neighborFinset v ∩ Fv).card := Finset.card_sdiff_add_card_inter _ _
  have hspw : ((G.neighborFinset w ∩ Fw) \ NW).card + ((G.neighborFinset w ∩ Fw) ∩ NW).card
      = (G.neighborFinset w ∩ Fw).card := Finset.card_sdiff_add_card_inter _ _
  -- T-part of the formula is at least the union of the two leaf parts
  have h2 : NTv.card + NTw.card ≤ (NTs ∪ NTv ∪ NTw).card + (NTv ∩ NTw).card := by
    have hsub : NTv ∪ NTw ⊆ NTs ∪ NTv ∪ NTw := by
      intro x hx
      simp only [Finset.mem_union] at hx ⊢
      tauto
    have h1 : (NTv ∪ NTw).card ≤ (NTs ∪ NTv ∪ NTw).card := Finset.card_le_card hsub
    have h3 : (NTv ∪ NTw).card + (NTv ∩ NTw).card = NTv.card + NTw.card :=
      Finset.card_union_add_card_inter NTv NTw
    omega
  have h3v : ((G.neighborFinset v ∩ Fv) \ NW).card
      + ((G.neighborFinset v ∩ Fv) ∩ NW).card + NTv.card ≥ 4 := by omega
  have h3w : ((G.neighborFinset w ∩ Fw) \ NW).card
      + ((G.neighborFinset w ∩ Fw) ∩ NW).card + NTw.card ≥ 4 := by omega
  have hfinal : (NTv ∩ NTw).card + ((G.neighborFinset v ∩ Fv) ∩ NW).card
      + ((G.neighborFinset w ∩ Fw) ∩ NW).card + 2 ≥ NW.card := by omega
  exact hfinal

/-- **Singleton-leaf coupling**: if both leaves `v, w` of an `S`-centred star lie in
**singleton** fibres, then `|N_W(s)| <= |N_T(v) ∩ N_T(w)| + 2` (the two fibre-correction
terms of `s4w20_noStar3_coupling` vanish because `N(v) ∩ F_v = ∅`). -/
theorem s4w20_noStar3_coupling_singleton (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hno3 : S4W19NoStar3 G)
    (s : V) (hs : s ∈ S)
    (v : V) (hvz : v ≠ z) (hvS : v ∉ S) (hsv : G.Adj s v)
    (w : V) (hwz : w ≠ z) (hwS : w ∉ S) (hsw : G.Adj s w)
    (hij : f ⟨v, hvz, hvS⟩ ≠ f ⟨w, hwz, hwS⟩)
    (hFv1 : (delZ_s4_cutFiber z S f (f ⟨v, hvz, hvS⟩)).card = 1)
    (hFw1 : (delZ_s4_cutFiber z S f (f ⟨w, hwz, hwS⟩)).card = 1) :
    (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card
      ≤ ((G.neighborFinset v ∩ (S ∪ {z})) ∩ (G.neighborFinset w ∩ (S ∪ {z}))).card + 2 := by
  have h := s4w20_noStar3_coupling G z hrest S hzS f hno hno3 s hs v hvz hvS hsv w hwz hwS hsw hij
  have hcv : ((G.neighborFinset v ∩ delZ_s4_cutFiber z S f (f ⟨v, hvz, hvS⟩))
        ∩ (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z})))).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨hx1, _⟩ := Finset.mem_inter.mp hx
    obtain ⟨hxN, hxF⟩ := Finset.mem_inter.mp hx1
    have hvmem : v ∈ delZ_s4_cutFiber z S f (f ⟨v, hvz, hvS⟩) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
      exact ⟨⟨hvz, hvS⟩, rfl⟩
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hFv1
    have hva : v = a := by
      rw [ha] at hvmem
      exact Finset.mem_singleton.mp hvmem
    have hxa : x = a := by
      rw [ha] at hxF
      exact Finset.mem_singleton.mp hxF
    have hxv : x = v := hxa.trans hva.symm
    rw [hxv] at hxN
    exact G.loopless.irrefl v ((G.mem_neighborFinset v v).mp hxN)
  -- the `w` correction term vanishes
  have hcw : ((G.neighborFinset w ∩ delZ_s4_cutFiber z S f (f ⟨w, hwz, hwS⟩))
        ∩ (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z})))).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨hx1, _⟩ := Finset.mem_inter.mp hx
    obtain ⟨hxN, hxF⟩ := Finset.mem_inter.mp hx1
    have hwmem : w ∈ delZ_s4_cutFiber z S f (f ⟨w, hwz, hwS⟩) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
      exact ⟨⟨hwz, hwS⟩, rfl⟩
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hFw1
    have hwa : w = a := by
      rw [ha] at hwmem
      exact Finset.mem_singleton.mp hwmem
    have hxa : x = a := by
      rw [ha] at hxF
      exact Finset.mem_singleton.mp hxF
    have hxw : x = w := hxa.trans hwa.symm
    rw [hxw] at hxN
    exact G.loopless.irrefl w ((G.mem_neighborFinset w w).mp hxN)
  omega

/-- **Singleton-leaf bound in terms of `|S|`**: under the hypotheses of
`s4w20_noStar3_coupling_singleton`, `|N_W(s)| <= |S| + 3`. -/
theorem s4w20_noStar3_NW_le_singletons (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hno3 : S4W19NoStar3 G)
    (s : V) (hs : s ∈ S)
    (v : V) (hvz : v ≠ z) (hvS : v ∉ S) (hsv : G.Adj s v)
    (w : V) (hwz : w ≠ z) (hwS : w ∉ S) (hsw : G.Adj s w)
    (hij : f ⟨v, hvz, hvS⟩ ≠ f ⟨w, hwz, hwS⟩)
    (hFv1 : (delZ_s4_cutFiber z S f (f ⟨v, hvz, hvS⟩)).card = 1)
    (hFw1 : (delZ_s4_cutFiber z S f (f ⟨w, hwz, hwS⟩)).card = 1) :
    (G.neighborFinset s ∩ (Finset.univ \ (S ∪ {z}))).card ≤ S.card + 3 := by
  have h := s4w20_noStar3_coupling_singleton G z hrest S hzS f hno hno3 s hs v hvz hvS hsv w hwz
    hwS hsw hij hFv1 hFw1
  have hIle : ((G.neighborFinset v ∩ (S ∪ {z})) ∩ (G.neighborFinset w ∩ (S ∪ {z}))).card
      ≤ (S ∪ {z}).card := by
    refine Finset.card_le_card ?_
    intro x hx
    exact (Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).2
  have hTcard : (S ∪ {z}).card = S.card + 1 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hzS),
      Finset.card_singleton]
  omega

/-! ### 4. Deep points and `deg z` -/

/-- **A deep point lives in a fibre of size at least `5`**: if `w ∉ T` has no `T`-neighbour
then `5 <= |F_w|` (since `deg w >= 4` and all its neighbours lie in its fibre). -/
theorem s4w20_deep_fiber_card (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (w : V) (hwz : w ≠ z) (hwS : w ∉ S)
    (hdeep : (G.neighborFinset w ∩ (S ∪ {z})).card = 0) :
    5 ≤ (delZ_s4_cutFiber z S f (f ⟨w, hwz, hwS⟩)).card := by
  classical
  set F : Finset V := delZ_s4_cutFiber z S f (f ⟨w, hwz, hwS⟩) with hF
  have hwF : w ∈ F := by
    rw [hF]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
    exact ⟨⟨hwz, hwS⟩, rfl⟩
  have hempty : G.neighborFinset w ∩ (S ∪ {z}) = ∅ := Finset.card_eq_zero.mp hdeep
  have hNsub : G.neighborFinset w ⊆ F.erase w := by
    intro x hx
    have hwx : G.Adj w x := (G.mem_neighborFinset w x).mp hx
    rcases delZ_s4_cutFiber_closed G z S f hno (f ⟨w, hwz, hwS⟩) w hwF x hwx with h | h | h
    · refine Finset.mem_erase.mpr ⟨?_, h⟩
      intro hxw
      rw [hxw] at hwx
      exact G.loopless.irrefl w hwx
    · exfalso
      have hmem : x ∈ G.neighborFinset w ∩ (S ∪ {z}) :=
        Finset.mem_inter.mpr ⟨hx, Finset.mem_union_left _ h⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty x hmem
    · exfalso
      have hmem : x ∈ G.neighborFinset w ∩ (S ∪ {z}) :=
        Finset.mem_inter.mpr
          ⟨hx, Finset.mem_union_right _ (Finset.mem_singleton.mpr h)⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty x hmem
  have hcard : (G.neighborFinset w).card ≤ (F.erase w).card := Finset.card_le_card hNsub
  rw [Finset.card_erase_of_mem hwF] at hcard
  have hdeg : 4 ≤ G.degree w := hrest w hwz
  rw [← G.card_neighborFinset_eq_degree] at hdeg
  have hFpos : 1 ≤ F.card := Finset.card_pos.mpr ⟨w, hwF⟩
  omega

/-- **Deep point in a `5`-fibre is universal in the fibre**: if `w ∉ T` is deep and its fibre
has exactly `5` vertices, then `w` is adjacent to every other point of its fibre. -/
theorem s4w20_deep_fiber_universal (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (w : V) (hwz : w ≠ z) (hwS : w ∉ S)
    (hdeep : (G.neighborFinset w ∩ (S ∪ {z})).card = 0)
    (hF5 : (delZ_s4_cutFiber z S f (f ⟨w, hwz, hwS⟩)).card = 5) :
    ∀ x ∈ delZ_s4_cutFiber z S f (f ⟨w, hwz, hwS⟩), x ≠ w → G.Adj w x := by
  classical
  intro x hx hxw
  set F : Finset V := delZ_s4_cutFiber z S f (f ⟨w, hwz, hwS⟩) with hF
  have hwF : w ∈ F := by
    rw [hF]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
    exact ⟨⟨hwz, hwS⟩, rfl⟩
  have hempty : G.neighborFinset w ∩ (S ∪ {z}) = ∅ := Finset.card_eq_zero.mp hdeep
  have hNsub : G.neighborFinset w ⊆ F.erase w := by
    intro y hy
    have hwy : G.Adj w y := (G.mem_neighborFinset w y).mp hy
    rcases delZ_s4_cutFiber_closed G z S f hno (f ⟨w, hwz, hwS⟩) w hwF y hwy with h | h | h
    · refine Finset.mem_erase.mpr ⟨?_, h⟩
      intro hyw
      rw [hyw] at hwy
      exact G.loopless.irrefl w hwy
    · exfalso
      have hmem : y ∈ G.neighborFinset w ∩ (S ∪ {z}) :=
        Finset.mem_inter.mpr ⟨hy, Finset.mem_union_left _ h⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty y hmem
    · exfalso
      have hmem : y ∈ G.neighborFinset w ∩ (S ∪ {z}) :=
        Finset.mem_inter.mpr
          ⟨hy, Finset.mem_union_right _ (Finset.mem_singleton.mpr h)⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty y hmem
  have hFerase : (F.erase w).card = 4 := by
    rw [Finset.card_erase_of_mem hwF]; omega
  have hle : (F.erase w).card ≤ (G.neighborFinset w).card := by
    have hdeg : 4 ≤ G.degree w := hrest w hwz
    rw [← G.card_neighborFinset_eq_degree] at hdeg
    omega
  have heq : G.neighborFinset w = F.erase w := Finset.eq_of_subset_of_card_le hNsub hle
  have hx' : x ∈ F.erase w := Finset.mem_erase.mpr ⟨hxw, hx⟩
  have hxN : x ∈ G.neighborFinset w := by rw [heq]; exact hx'
  exact (G.mem_neighborFinset w x).mp hxN

/-- **`0 < deg z`**: in a connected graph with at least two vertices every vertex has a
neighbour (so for the socket data `deg z in {1,2,3}`). -/
theorem s4w20_deg_z_pos (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hn : 1 < Fintype.card V) (z : V) : 0 < G.degree z := by
  classical
  obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card hn z
  obtain ⟨p⟩ := hConn z y
  cases p with
  | nil => exact absurd rfl hy
  | @cons a b c hadj rest =>
    have hmem : b ∈ G.neighborFinset z := (G.mem_neighborFinset z b).mpr hadj
    have hpos : 0 < (G.neighborFinset z).card := Finset.card_pos.mpr ⟨b, hmem⟩
    rwa [G.card_neighborFinset_eq_degree] at hpos

#check @WOWII190.s4w20_surplus4_of_shape
#check @WOWII190.s4w20_surplus4_of_shape_biUnion
#check @WOWII190.s4w20_hstar3_of_conn4
#check @WOWII190.s4w20_hstar3_of_shape
#check @WOWII190.s4w20_noStar3_S_simple_le
#check @WOWII190.s4w20_deg_split
#check @WOWII190.s4w20_noStar3_coupling
#check @WOWII190.s4w20_noStar3_coupling_singleton
#check @WOWII190.s4w20_noStar3_NW_le_singletons
#check @WOWII190.s4w20_deep_fiber_card
#check @WOWII190.s4w20_deep_fiber_universal
#check @WOWII190.s4w20_deg_z_pos

#print axioms WOWII190.s4w20_surplus4_of_shape
#print axioms WOWII190.s4w20_surplus4_of_shape_biUnion
#print axioms WOWII190.s4w20_hstar3_of_conn4
#print axioms WOWII190.s4w20_hstar3_of_shape
#print axioms WOWII190.s4w20_noStar3_S_simple_le
#print axioms WOWII190.s4w20_deg_split
#print axioms WOWII190.s4w20_noStar3_coupling
#print axioms WOWII190.s4w20_noStar3_coupling_singleton
#print axioms WOWII190.s4w20_noStar3_NW_le_singletons
#print axioms WOWII190.s4w20_deep_fiber_card
#print axioms WOWII190.s4w20_deep_fiber_universal
#print axioms WOWII190.s4w20_deg_z_pos

end WOWII190
