import WOWII190.DelZ_S4_11to16_NonTough
import WOWII190.R38_S4_FiberDelta
import WOWII190.Absorption

/-!
# `R38_S4_KCells.lean` — `s = 4`, `δ < 4` window: the `k ≥ 3` CDS engine (R38 batch 9)

Closes the **easy region** of the `k = |S| ≥ 3` cells of the `s = 4` `δ < 4` window
(`11 ≤ n ≤ 16`, non-1-tough `G - z`).  The fibre decomposition is `S` (cutset, `|S| = k`),
`z` (the low vertex), fibres `F_0..F_k` with no cross edges and `N(v) ⊆ F_i ∪ S ∪ {z}`.

The reusable pieces shipped here:

1. `tree_two_endpoints_unique_nbr` — a tree on `≥ 2` vertices has two distinct
   endpoints of a longest path, each with a *unique* neighbour in the tree.
2. `reachIn_erase_leaf` — removing a vertex with a unique neighbour keeps the
   induced set connected (`ReachIn`-form).
3. `exists_connected_erase_of_connected_set` — every connected finset `T` with
   `2 ≤ T.card` and `z ∈ T` has a vertex `s ∈ T`, `s ≠ z`, with `T.erase s` still connected.
4. `delZ_s4_kge3_cds_e2_contra` — the **L1 CDS engine**: if `S.card ≥ 3`, every vertex
   outside `S ∪ {z}` has `≥ 2` neighbours in `S ∪ {z}`, `S ∪ {z}` is connected, and
   `S.card ≤ Fintype.card V - 8`, then `D := (S ∪ {z}).erase s` is a connected dominating
   set of size `S.card ≤ n - 8`, contradicting `Ls G < 8`.
5. `delZ_s4_fibers_le3_e2` — derives the `≥ 2`-external-neighbours hypothesis from
   `∀ i, |F_i| ≤ 3` (the `e(v) ≥ 5 - m_i` bound at `m_i ≤ 3`).

The hard region (big fibres `m_i ≥ 4`, `S ∪ {z}` disconnected, and the budget-`< k` cells
`k = 4, n = 11` / `k = 5, n = 12`) is **not** covered here; see `_w/out/R38_190/s4/`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Lift `ReachIn`-connectivity to induced-subgraph connectivity -/

omit [Fintype V] [DecidableEq V] in
private def induce_walk_of_support_kc {G : SimpleGraph V} {C : Finset V} :
    ∀ {a b : V} (p : G.Walk a b), (ha : a ∈ C) → (hb : b ∈ C) →
    (∀ z ∈ p.support, z ∈ C) → (G.induce (C : Set V)).Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, .nil, _, _, _ => .nil
  | _, _, .cons hadj rest, ha, hb, hp =>
    have hy : _ ∈ C := hp _ (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support rest))
    have hrest : ∀ w ∈ rest.support, w ∈ C := fun w hw => hp w (List.mem_cons_of_mem _ hw)
    .cons (show (G.induce (C : Set V)).Adj ⟨_, ha⟩ ⟨_, hy⟩ from hadj)
      (induce_walk_of_support_kc rest hy hb hrest)

omit [Fintype V] [DecidableEq V] in
private lemma induce_connected_of_isConnectedSet_kc {G : SimpleGraph V} [DecidableRel G.Adj]
    {C : Finset V} (hC : IsConnectedSet G C) : (G.induce (C : Set V)).Connected := by
  obtain ⟨⟨x0, hx0⟩, hreach⟩ := hC
  haveI : Nonempty (C : Set V) := ⟨⟨x0, hx0⟩⟩
  refine SimpleGraph.Connected.mk fun a b => ?_
  obtain ⟨p, hp⟩ := hreach a.1 a.2 b.1 b.2
  exact ⟨induce_walk_of_support_kc p a.2 b.2 hp⟩

/-! ### A vertex strictly inside a simple path has two distinct neighbours on it -/

omit [Fintype V] [DecidableEq V] in
private lemma path_internal_two_nbrs_kc {W : Type*} (H : SimpleGraph W) :
    ∀ {u v : W} (p : H.Walk u v), p.IsPath →
    ∀ w, w ∈ p.support → w ≠ u → w ≠ v →
      ∃ x y, x ≠ y ∧ x ∈ p.support ∧ y ∈ p.support ∧ H.Adj w x ∧ H.Adj w y := by
  intro u v p
  induction p with
  | nil =>
      intro hp w hw hwu hwv
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
      exact False.elim (hwu hw)
  | @cons ustart mid vend hadj rest ih =>
      intro hp w hw hwu hwv
      have hnd := hp.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      have hu_not_rest : ustart ∉ rest.support := hnd.1
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
      rcases hw with hwu' | hw_rest
      · exact False.elim (hwu hwu')
      · by_cases hwm : w = mid
        · subst w
          cases rest with
          | nil => exact False.elim (hwv rfl)
          | @cons _ mid2 _ hadj2 rest2 =>
              refine ⟨ustart, mid2, ?_, ?_, ?_, ?_, ?_⟩
              · intro h
                apply hu_not_rest
                rw [h, SimpleGraph.Walk.support_cons]
                exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support rest2)
              · rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_self
              · rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons]
                exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support rest2))
              · exact hadj.symm
              · exact hadj2
        · have hrest_path : rest.IsPath := by
            rw [SimpleGraph.Walk.isPath_def]
            exact hnd.2
          obtain ⟨x, y, hxy, hxr, hyr, hwx, hwy⟩ := ih hrest_path w hw_rest hwm hwv
          exact ⟨x, y, hxy,
            by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hxr,
            by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hyr,
            hwx, hwy⟩

/-! ### A tree on `≥ 2` vertices has two leaf endpoints (longest-path endpoints) -/

/-- The two endpoints of a longest path in a finite tree each have a unique neighbour. -/
lemma tree_two_endpoints_unique_nbr (G : SimpleGraph V) [DecidableRel G.Adj]
    (Tsp : Subgraph G) (hTree : IsTree Tsp.coe) (hT2 : 2 ≤ Tsp.verts.toFinset.card) :
    ∃ a b : Tsp.verts, a ≠ b ∧
      (∃ w : Tsp.verts, ∀ x : Tsp.verts, Tsp.coe.Adj a x ↔ x = w) ∧
      (∃ w : Tsp.verts, ∀ x : Tsp.verts, Tsp.coe.Adj b x ↔ x = w) := by
  classical
  have hcard : 2 ≤ Fintype.card Tsp.verts := by
    simpa [Set.toFinset_card] using hT2
  have h1lt : 1 < Fintype.card Tsp.verts := by omega
  obtain ⟨x0, y0, hxy0⟩ := Fintype.exists_pair_of_one_lt_card h1lt
  let lens : Finset ℕ := (Finset.range (Fintype.card Tsp.verts + 1)).filter
    (fun k => ∃ (a b : Tsp.verts) (p : Tsp.coe.Walk a b), p.IsPath ∧ p.length = k)
  have hpath_le : ∀ {a b : Tsp.verts} (p : Tsp.coe.Walk a b), p.IsPath →
      p.length < Fintype.card Tsp.verts := by
    intro a b p hp
    have h1 : p.support.length ≤ Fintype.card Tsp.verts := hp.support_nodup.length_le_card
    have h2 : p.support.length = p.length + 1 := SimpleGraph.Walk.length_support p
    omega
  have hlens_ne : lens.Nonempty := by
    obtain ⟨w⟩ := hTree.connected x0 y0
    let q := w.toPath
    refine ⟨q.1.length, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,
      ⟨x0, y0, q.1, q.2, rfl⟩⟩⟩
    have := hpath_le q.1 q.2; omega
  let kmax := lens.max' hlens_ne
  have hkmax_mem : kmax ∈ lens := Finset.max'_mem lens hlens_ne
  obtain ⟨a, b, p, hp, hplen⟩ := (Finset.mem_filter.mp hkmax_mem).2
  have hkmax_ge1 : 1 ≤ kmax := by
    obtain ⟨w⟩ := hTree.connected x0 y0
    let q := w.toPath
    have hne : x0 ≠ y0 := hxy0
    have hq_ge1 : 1 ≤ q.1.length := one_le_length_of_ne q.1 hne
    have hq_in : q.1.length ∈ lens := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := hpath_le q.1 q.2; omega),
       ⟨x0, y0, q.1, q.2, rfl⟩⟩
    exact hq_ge1.trans (Finset.le_max' lens _ hq_in)
  have hmax : ∀ (u v : Tsp.verts) (q : Tsp.coe.Walk u v), q.IsPath → q.length ≤ p.length := by
    intro u v q hq
    have hq_in : q.length ∈ lens := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := hpath_le q hq; omega), u, v, q, hq, rfl⟩
    rw [hplen]
    exact Finset.le_max' lens _ hq_in
  have huniq_a : ∃ w : Tsp.verts, ∀ x : Tsp.verts, Tsp.coe.Adj a x ↔ x = w :=
    unique_adj_start_of_max_path hTree p hp (by omega) hmax
  have huniq_b : ∃ w : Tsp.verts, ∀ x : Tsp.verts, Tsp.coe.Adj b x ↔ x = w := by
    apply unique_adj_start_of_max_path hTree p.reverse hp.reverse (by simp; omega)
    intro u v q hq
    rw [SimpleGraph.Walk.length_reverse]
    exact hmax u v q hq
  have hab_ne : a ≠ b := by
    intro heq
    subst heq
    have hnod := hp.support_nodup
    cases p with
    | nil => simp at hplen; omega
    | cons _ rest =>
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnod
      exact hnod.1 (SimpleGraph.Walk.end_mem_support rest)
  exact ⟨a, b, hab_ne, huniq_a, huniq_b⟩

/-! ### Removing a unique-neighbour vertex keeps the set connected -/

/-- If `a` has a unique neighbour `w` in the tree `Tsp` (with `Tsp.verts = T`), then any two
vertices of `T.erase a.1` remain `G`-connected inside `T.erase a.1`. -/
lemma reachIn_erase_leaf (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) (Tsp : Subgraph G) (hverts : Tsp.verts = (T : Set V))
    (hTree : IsTree Tsp.coe)
    (a w : Tsp.verts) (huniq : ∀ x : Tsp.verts, Tsp.coe.Adj a x ↔ x = w) :
    ∀ u ∈ T.erase a.1, ∀ v ∈ T.erase a.1, ReachIn G (T.erase a.1) u v := by
  classical
  intro u hu v hv
  have huT : u ∈ T := (Finset.mem_erase.mp hu).2
  have hvT : v ∈ T := (Finset.mem_erase.mp hv).2
  have hu_a : u ≠ a.1 := (Finset.mem_erase.mp hu).1
  have hv_a : v ≠ a.1 := (Finset.mem_erase.mp hv).1
  have huV : u ∈ Tsp.verts := by rw [hverts]; exact huT
  have hvV : v ∈ Tsp.verts := by rw [hverts]; exact hvT
  obtain ⟨p⟩ := hTree.connected ⟨u, huV⟩ ⟨v, hvV⟩
  obtain ⟨q, hq_path⟩ := p.toPath
  have h_a_not : a ∉ q.support := by
    intro hmem
    have htwo := path_internal_two_nbrs_kc Tsp.coe q hq_path a hmem
      (fun h => hu_a (congrArg Subtype.val h).symm) (fun h => hv_a (congrArg Subtype.val h).symm)
    obtain ⟨x, y, hxy, _, _, hxadj, hyadj⟩ := htwo
    have hxeq : x = w := (huniq x).mp hxadj
    have hyeq : y = w := (huniq y).mp hyadj
    exact hxy (hxeq.trans hyeq.symm)
  let f : Tsp.coe →g G := ⟨fun x => x.1, fun h => Tsp.adj_sub h⟩
  let qg := q.map f
  refine ⟨qg, ?_⟩
  intro x hx
  rw [SimpleGraph.Walk.support_map] at hx
  simp only [List.mem_map] at hx
  rcases hx with ⟨y, hy, rfl⟩
  have hyT : y.1 ∈ T := by
    have hySet : y.1 ∈ (T : Set V) := by rw [← hverts]; exact y.2
    exact hySet
  have hy_a : y.1 ≠ a.1 := by
    intro h
    have hy_eq : y = a := by apply Subtype.ext; exact h
    exact h_a_not (hy_eq ▸ hy)
  exact Finset.mem_erase.mpr ⟨hy_a, hyT⟩

/-! ### The non-cutpoint lemma -/

/-- Every connected finset `T` with `2 ≤ T.card` and `z ∈ T` has a vertex `s ≠ z` whose
removal keeps `T` connected. -/
lemma exists_connected_erase_of_connected_set (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) (hT2 : 2 ≤ T.card) (hTc : IsConnectedSet G T) (z : V) (hzT : z ∈ T) :
    ∃ s : V, s ∈ T ∧ s ≠ z ∧ IsConnectedSet G (T.erase s) := by
  classical
  have hTind : (G.induce (T : Set V)).Connected := induce_connected_of_isConnectedSet_kc hTc
  obtain ⟨Tsp, hTsp_tree, hTsp_verts⟩ :=
    exists_spanning_tree_of_connected_finset G T hTc.1 hTind
  have memT_of_mem_verts : ∀ x : V, x ∈ Tsp.verts → x ∈ T := fun x hx => by
    have hxSet : x ∈ (T : Set V) := by rw [← hTsp_verts]; exact hx
    exact hxSet
  have hTsp_card : 2 ≤ Tsp.verts.toFinset.card := by
    rw [hTsp_verts]
    simpa using hT2
  obtain ⟨a, b, hab_ne, huniq_a, huniq_b⟩ :=
    tree_two_endpoints_unique_nbr G Tsp hTsp_tree hTsp_card
  by_cases haz : a.1 = z
  · refine ⟨b.1, ?_, ?_, ?_⟩
    · exact memT_of_mem_verts b.1 b.2
    · intro hbz
      exact hab_ne (Subtype.ext (haz.trans hbz.symm))
    · obtain ⟨w, hw⟩ := huniq_b
      refine ⟨Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem (memT_of_mem_verts b.1 b.2)]
        omega), reachIn_erase_leaf G T Tsp hTsp_verts hTsp_tree b w hw⟩
  · refine ⟨a.1, ?_, ?_, ?_⟩
    · exact memT_of_mem_verts a.1 a.2
    · exact haz
    · obtain ⟨w, hw⟩ := huniq_a
      refine ⟨Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem (memT_of_mem_verts a.1 a.2)]
        omega), reachIn_erase_leaf G T Tsp hTsp_verts hTsp_tree a w hw⟩

/-! ### The L1 CDS engine -/

/-- **`k ≥ 3` CDS engine, easy region (L1).**  If `S.card ≥ 3`, every vertex outside
`S ∪ {z}` has at least two neighbours in `S ∪ {z}`, `S ∪ {z}` is connected, and
`S.card ≤ Fintype.card V - 8`, then `D := (S ∪ {z}).erase s` (for a non-cutpoint `s ∈ S`)
is a connected dominating set of size `S.card`, contradicting `Ls G < 8`. -/
theorem delZ_s4_kge3_cds_e2_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hLs : Ls G < 8) (hn11 : 11 ≤ Fintype.card V)
    (S : Finset V) (hzS : z ∉ S) (hS3 : 3 ≤ S.card)
    (he2 : ∀ v : V, v ≠ z → v ∉ S → 2 ≤ (G.neighborFinset v ∩ (S ∪ {z})).card)
    (hTc : IsConnectedSet G (S ∪ {z}))
    (hsize : S.card ≤ Fintype.card V - 8) : False := by
  classical
  let T : Finset V := S ∪ {z}
  have hzT : z ∈ T := by simp [T]
  have hdisj : Disjoint S ({z} : Finset V) := Finset.disjoint_left.mpr (by
    intro x hx hxz
    exact hzS (Finset.mem_singleton.mp hxz ▸ hx))
  have hTcard : T.card = S.card + 1 := by
    dsimp only [T]
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
  have hT2 : 2 ≤ T.card := by rw [hTcard]; omega
  have hTc' : IsConnectedSet G T := by simpa [T] using hTc
  obtain ⟨s, hsT, hsz, hTconn_s⟩ :=
    exists_connected_erase_of_connected_set G T hT2 hTc' z hzT
  have hsS : s ∈ S := by
    rcases Finset.mem_union.mp hsT with hsS | hsz'
    · exact hsS
    · exact False.elim (hsz (Finset.mem_singleton.mp hsz'))
  let D : Finset V := T.erase s
  have hDcard : D.card ≤ Fintype.card V - 8 := by
    have hDcard' : D.card = S.card := by
      dsimp only [D]
      rw [Finset.card_erase_of_mem hsT, hTcard]
      omega
    rw [hDcard']; exact hsize
  have hDconn : IsConnectedSet G D := by
    dsimp only [D]
    exact hTconn_s
  have hs_neighbor : ∃ t ∈ T, t ≠ s ∧ G.Adj s t := by
    obtain ⟨a, haT, b, hbT, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
    have ht0 : ∃ t0 ∈ T, t0 ≠ s := by
      by_cases has : a = s
      · exact ⟨b, hbT, (by intro h; exact hab (has.trans h.symm))⟩
      · exact ⟨a, haT, has⟩
    obtain ⟨t0, ht0T, ht0s⟩ := ht0
    obtain ⟨p, hp⟩ := hTc'.2 s hsT t0 ht0T
    have hlen : 1 ≤ p.length := one_le_length_of_ne p ht0s.symm
    cases p with
    | nil => simp at hlen
    | @cons s0 w t0w hst rest =>
        have hwT : w ∈ T := hp w (by
          rw [SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support rest))
        exact ⟨w, hwT, hst.ne.symm, hst⟩
  have hDdom : IsDomSet G D := by
    intro v
    by_cases hvD : v ∈ D
    · refine ⟨v, hvD, ?_⟩
      exact Finset.mem_insert_self v (G.neighborFinset v)
    · have hvT_or : v = s ∨ v ∉ T := by
        by_cases hvT : v ∈ T
        · left
          by_contra hvs
          have hvd' : v ∈ T.erase s := Finset.mem_erase.mpr ⟨hvs, hvT⟩
          have hvdD : v ∈ D := by dsimp only [D]; exact hvd'
          exact hvD hvdD
        · right; exact hvT
      rcases hvT_or with hvs | hvnT
      · subst v
        obtain ⟨t, htT, hts, hst⟩ := hs_neighbor
        refine ⟨t, ?_, ?_⟩
        · dsimp only [D]
          exact Finset.mem_erase.mpr ⟨hts, htT⟩
        · exact Finset.mem_insert_of_mem ((G.mem_neighborFinset s t).mpr hst)
      · have hvS : v ∉ S := by
          intro h; exact hvnT (by dsimp only [T]; exact Finset.mem_union_left _ h)
        have hvz : v ≠ z := by
          intro h; exact hvnT (by dsimp only [T]; exact Finset.mem_union_right S (by simp [h]))
        have h2 : 2 ≤ (G.neighborFinset v ∩ T).card := by
          simpa [T] using (he2 v hvz hvS)
        obtain ⟨a, haa, b, hbb, hab⟩ :=
          Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset v ∩ T).card)
        by_cases has : a = s
        · refine ⟨b, ?_, ?_⟩
          · have hbT : b ∈ T := (Finset.mem_inter.mp hbb).2
            have hbs : b ≠ s := by intro h; exact hab (has.trans h.symm)
            dsimp only [D]
            exact Finset.mem_erase.mpr ⟨hbs, hbT⟩
          · have hbv : G.Adj v b := (G.mem_neighborFinset v b).mp (Finset.mem_inter.mp hbb).1
            exact Finset.mem_insert_of_mem ((G.mem_neighborFinset v b).mpr hbv)
        · refine ⟨a, ?_, ?_⟩
          · have haT : a ∈ T := (Finset.mem_inter.mp haa).2
            dsimp only [D]
            exact Finset.mem_erase.mpr ⟨has, haT⟩
          · have hav : G.Adj v a := (G.mem_neighborFinset v a).mp (Finset.mem_inter.mp haa).1
            exact Finset.mem_insert_of_mem ((G.mem_neighborFinset v a).mpr hav)
  exact delZ_s4_cds_contra G hLs hn11 D hDcard hDconn hDdom

/-! ### Deriving the `e(v) ≥ 2` hypothesis from `|F_i| ≤ 3` -/

/-- If every fibre has size `≤ 3`, every vertex outside `S ∪ {z}` has `≥ 2` neighbours in
`S ∪ {z}` (the `e(v) ≥ 5 - m_i ≥ 2` bound). -/
lemma delZ_s4_fibers_le3_e2 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hfib_le3 : ∀ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card ≤ 3) :
    ∀ v : V, v ≠ z → v ∉ S → 2 ≤ (G.neighborFinset v ∩ (S ∪ {z})).card := by
  classical
  intro v hvz hvS
  let i : Fin (S.card + 1) := f ⟨v, hvz, hvS⟩
  let F : Finset V := delZ_s4_cutFiber z S f i
  have hvF : v ∈ F := by
    dsimp only [F, i, delZ_s4_cutFiber]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨⟨hvz, hvS⟩, rfl⟩⟩
  have hclosed := delZ_s4_cutFiber_closed G z S f hno i
  have hsub : G.neighborFinset v ⊆ (G.neighborFinset v ∩ (S ∪ {z})) ∪ F.erase v := by
    intro w hw
    have hadj := (G.mem_neighborFinset v w).mp hw
    have hc := hclosed v hvF w hadj
    rcases hc with hwF | hwS | hwz
    · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hadj.ne.symm, hwF⟩)
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, Finset.mem_union_left _ hwS⟩)
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, Finset.mem_union_right S (by simp [hwz])⟩)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have herase : (F.erase v).card ≤ 2 := by
    rw [Finset.card_erase_of_mem hvF]
    have hF3 : F.card ≤ 3 := hfib_le3 i
    omega
  have hdeg : 4 ≤ (G.neighborFinset v).card := by
    rw [G.card_neighborFinset_eq_degree]; exact hrest v hvz
  omega

#print axioms WOWII190.delZ_s4_kge3_cds_e2_contra
#print axioms WOWII190.delZ_s4_fibers_le3_e2
#print axioms WOWII190.exists_connected_erase_of_connected_set

end WOWII190
