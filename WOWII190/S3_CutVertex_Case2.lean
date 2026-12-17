import WOWII190.S3_CutVertex
import WOWII190.TreeExt
import WOWII190.DeadLeafUnified

/-!
# `S3_CutVertex_Case2.lean` — component lemma, Case 2 (0 sorry / 0 axiom)

Full `comp_cds_le_sub3` Case 2 machinery:

1. `internal_card_le` — `|C \ leafFinset T| ≤ |C| - |L(T)|` (equality).
2. `not_adj_leaves_of_tree` — a tree on `≥ 3` vertices has no two adjacent leaves.
3. `internal_dom_of_tree` — internal vertices `C \ leafFinset T` dominate `C`.
4. `support_subset_internal` — every vertex on a simple tree-path between two non-leaves is a
   non-leaf (internal vertex of a path has two distinct tree-neighbours).
5. `internal_conn_of_tree` — internal vertices of a spanning tree form a connected set.
6. `internal_cds_of_tree` — tree → `CompCDS` assembly (via `isConnectedSet_insert_of_adj`).
7. `walk_end_mem_of_closed_set` / `exists_edge_leaving_set` — edge leaving a proper nonempty
   subset of a connected set.
8. `comp_cds_le_sub3_case2` — greedy fill of the star at `x` over `N(x) ∩ C` to a spanning
   tree with `≥ 3` leaves, then `internal_cds_of_tree`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `E.card ≤ C.card - (leafFinset T).card` for `E := C \ leafFinset T` (equality holds). -/
lemma internal_card_le {G : SimpleGraph V} (T : Subgraph G) (C : Finset V)
    (hverts : T.verts.toFinset = C) :
    (C \ leafFinset T).card ≤ C.card - (leafFinset T).card := by
  have hsub : leafFinset T ⊆ C := by
    rw [← hverts, leafFinset]; exact Finset.filter_subset _ _
  have h := Finset.card_sdiff_add_card_eq_card hsub
  omega

/-- Two adjacent leaves in a tree on `≥ 3` vertices are impossible. -/
lemma not_adj_leaves_of_tree {G : SimpleGraph V} (T : Subgraph G) (hT : IsTree T.coe)
    (hcard : 3 ≤ T.verts.toFinset.card) {v w : V}
    (hvdeg : T.degree v = 1) (hwdeg : T.degree w = 1) (hvw : T.Adj v w) : False := by
  have hwv : T.Adj w v := T.adj_symm hvw
  have hvT : v ∈ T.verts := T.edge_vert hvw
  have hwT : w ∈ T.verts := T.edge_vert hwv
  -- a third vertex z distinct from v and w
  have hzex : ∃ z ∈ T.verts, z ≠ v ∧ z ≠ w := by
    by_contra hall
    have hsub : T.verts.toFinset ⊆ ({v, w} : Finset V) := by
      intro u hu
      have huT : u ∈ T.verts := Set.mem_toFinset.mp hu
      have hnot : ¬ (u ≠ v ∧ u ≠ w) := by
        intro h; exact hall ⟨u, huT, h⟩
      by_cases huv : u = v
      · simp [huv]
      · have huw : u = w := by by_contra huw; exact hnot ⟨huv, huw⟩
        simp [huv, huw]
    have hle := Finset.card_le_card hsub
    have hvw_ne : v ≠ w := G.ne_of_adj (T.adj_sub hvw)
    rw [Finset.card_insert_of_notMem (by intro hwv'; exact hvw_ne (by simpa using hwv')),
      Finset.card_singleton] at hle
    omega
  obtain ⟨z, hzT, hzv, hzw⟩ := hzex
  -- simple path from w to z
  obtain ⟨p⟩ := hT.connected ⟨w, hwT⟩ ⟨z, hzT⟩
  obtain ⟨q, hq_path⟩ := p.toPath
  have huniq_w : ∀ y : T.neighborSet w, y = ⟨v, hwv⟩ := by
    have hdeg : Fintype.card (T.neighborSet w) = 1 := by change T.degree w = 1; exact hwdeg
    obtain ⟨xv, huniq'⟩ := Fintype.card_eq_one_iff.mp hdeg
    intro y
    exact (huniq' y).trans (huniq' ⟨v, hwv⟩).symm
  have hqlen : 1 ≤ q.length := by
    exact one_le_length_of_ne q (fun h => hzw (congrArg Subtype.val h).symm)
  cases q with
  | nil => simp at hqlen
  | @cons _ mid _ h rest =>
      have hmid : mid = ⟨v, hvT⟩ := by
        have : (⟨mid.1, h⟩ : T.neighborSet w) = (⟨v, hwv⟩ : T.neighborSet w) :=
          huniq_w (⟨mid.1, h⟩ : T.neighborSet w)
        exact Subtype.ext (congrArg (fun p : T.neighborSet w => p.1) this)  -- F79
      subst hmid
      have huniq_v : ∀ y : T.neighborSet v, y = ⟨w, hvw⟩ := by
        have hdeg : Fintype.card (T.neighborSet v) = 1 := by change T.degree v = 1; exact hvdeg
        obtain ⟨xv, huniq'⟩ := Fintype.card_eq_one_iff.mp hdeg
        intro y
        exact (huniq' y).trans (huniq' ⟨w, hvw⟩).symm
      have hrestlen : 1 ≤ rest.length := by
        exact one_le_length_of_ne rest (fun h => hzv (congrArg Subtype.val h).symm)
      cases rest with
      | nil => simp at hrestlen
      | @cons _ mid2 _ h2 rest2 =>
          have hmid2 : mid2 = ⟨w, hwT⟩ := by
            have : (⟨mid2.1, h2⟩ : T.neighborSet v) = (⟨w, hvw⟩ : T.neighborSet v) :=
              huniq_v (⟨mid2.1, h2⟩ : T.neighborSet v)
            exact Subtype.ext (congrArg (fun p : T.neighborSet v => p.1) this)  -- F94
          subst hmid2
          have hnodup : (⟨w, hwT⟩ : T.verts) ∉ (SimpleGraph.Walk.cons h2 rest2).support := by
            have hn := hq_path.support_nodup
            rw [SimpleGraph.Walk.support_cons] at hn
            exact (List.nodup_cons.mp hn).1
          have hw_mem : (⟨w, hwT⟩ : T.verts) ∈ (SimpleGraph.Walk.cons h2 rest2).support := by
            rw [SimpleGraph.Walk.support_cons]
            exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support rest2)
          exact hnodup hw_mem

/-- Internal vertices `C \ leafFinset T` dominate `C`: every leaf's unique tree-neighbour is
internal (since adjacent leaves are impossible on `≥ 3` vertices). -/
lemma internal_dom_of_tree {G : SimpleGraph V} [DecidableRel G.Adj]
    (C : Finset V) (T : Subgraph G) (hverts : T.verts.toFinset = C)
    (hT : IsTree T.coe) (hcard : 3 ≤ C.card) :
    ∀ v ∈ C, ∃ d ∈ (C \ leafFinset T), d ∈ closedN G v := by
  intro v hvC
  have hvF : v ∈ T.verts.toFinset := by rw [hverts]; exact hvC
  have hvT : v ∈ T.verts := Set.mem_toFinset.mp hvF
  by_cases hvI : v ∈ leafFinset T
  · have hdeg : T.degree v = 1 := by
      rw [leafFinset] at hvI; exact (Finset.mem_filter.mp hvI).2
    have hdegc : Fintype.card (T.neighborSet v) = 1 := by change T.degree v = 1; exact hdeg
    obtain ⟨⟨w, hvw⟩, _⟩ := Fintype.card_eq_one_iff.mp hdegc
    have hwT : w ∈ T.verts := T.edge_vert (T.adj_symm hvw)
    have hwI : w ∉ leafFinset T := by
      intro hwL
      have hwdeg : T.degree w = 1 := by
        rw [leafFinset] at hwL; exact (Finset.mem_filter.mp hwL).2
      exact not_adj_leaves_of_tree T hT (by rw [hverts]; exact hcard) hdeg hwdeg hvw
    refine ⟨w, Finset.mem_sdiff.mpr ⟨by rw [← hverts]; exact Set.mem_toFinset.mpr hwT, hwI⟩, ?_⟩
    dsimp [closedN]
    exact Finset.mem_insert_of_mem ((G.mem_neighborFinset v w).mpr (T.adj_sub hvw))
  · refine ⟨v, Finset.mem_sdiff.mpr ⟨hvC, hvI⟩, ?_⟩
    dsimp [closedN]
    exact Finset.mem_insert_self v (G.neighborFinset v)

/-- Lift a walk in `T.coe` to a walk in `G` (subgraph inclusion). -/
noncomputable def liftWalkToG {G : SimpleGraph V} {T : Subgraph G} :
    ∀ {a b : T.verts}, T.coe.Walk a b → G.Walk a.1 b.1
  | _, _, .nil => .nil
  | a, _, .cons h rest => .cons (T.adj_sub h) (liftWalkToG rest)

lemma support_liftWalkToG {G : SimpleGraph V} {T : Subgraph G} {a b : T.verts}
    (q : T.coe.Walk a b) :
    (liftWalkToG q).support = q.support.map Subtype.val := by
  induction q with
  | nil => rfl
  | cons h rest ih => simp [liftWalkToG, ih]

/-- Every vertex on a simple `T`-path between two non-leaves is itself a non-leaf. -/
lemma support_subset_internal {G : SimpleGraph V} (T : Subgraph G)
    {a b : T.verts} (haI : a.1 ∉ leafFinset T) (hbI : b.1 ∉ leafFinset T)
    (p : T.coe.Walk a b) (hp : p.IsPath) :
    ∀ z ∈ p.support, z.1 ∉ leafFinset T := by
  have main : ∀ {c d : T.verts} (r : T.coe.Walk c d), r.IsPath →
      c.1 ∉ leafFinset T → d.1 ∉ leafFinset T → ∀ z ∈ r.support, z.1 ∉ leafFinset T := by
    intro c d r
    induction r with
    | nil =>
        intro _ _ _ z hz
        simp [SimpleGraph.Walk.support_nil] at hz
        subst z; assumption
    | @cons _ mid _ h rest ih =>
        rename_i cstart dend
        intro hrp hcI hdI z hz
        rw [SimpleGraph.Walk.support_cons] at hz
        rcases List.mem_cons.mp hz with rfl | hz_rest
        · exact hcI
        · have hmidI : mid.1 ∉ leafFinset T := by
            by_cases hmidL : mid.1 ∈ leafFinset T
            · have hmiddeg : T.degree mid.1 = 1 := by
                rw [leafFinset, Finset.mem_filter] at hmidL; convert hmidL.2
              have hnodup := hrp.support_nodup
              rw [SimpleGraph.Walk.support_cons] at hnodup
              have hc_not : cstart ∉ rest.support := (List.nodup_cons.mp hnodup).1
              cases rest with
              | nil => exact hdI
              | @cons _ mid2 _ h2 rest2 =>
                  have hmid2_in : mid2 ∈ rest2.support := SimpleGraph.Walk.start_mem_support rest2
                  have hmid2_in_rest : mid2 ∈ (SimpleGraph.Walk.cons h2 rest2).support := by
                    rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hmid2_in
                  have hc_ne_mid2 : cstart ≠ mid2 := fun h => hc_not (h ▸ hmid2_in_rest)
                  have hc_ne_mid2' : cstart.1 ≠ mid2.1 := fun h => hc_ne_mid2 (Subtype.ext h)
                  have hsub : ({cstart.1, mid2.1} : Finset V) ⊆ (T.neighborSet mid.1).toFinset := by
                    intro u hu
                    simp at hu
                    rcases hu with rfl | rfl
                    · rw [Set.mem_toFinset]; exact T.adj_symm h
                    · rw [Set.mem_toFinset]; exact h2
                  have hcard2 : ({cstart.1, mid2.1} : Finset V).card = 2 := by
                    simp [hc_ne_mid2']
                  have hge2 : 2 ≤ (T.neighborSet mid.1).toFinset.card := by
                    rw [← hcard2]; exact Finset.card_le_card hsub
                  have hdeg_ge2 : 2 ≤ T.degree mid.1 := by
                    change 2 ≤ Fintype.card (T.neighborSet mid.1)
                    rw [← Set.toFinset_card]
                    exact hge2
                  omega
            · exact hmidL
          have hrest_path : rest.IsPath := by
            rw [SimpleGraph.Walk.isPath_def]
            have hnodup := hrp.support_nodup
            rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
            exact hnodup.2
          exact ih hrest_path hmidI hdI z hz_rest
  exact main p hp haI hbI

/-- Internal vertices of a spanning tree of `C` form a connected set (given nonempty). -/
lemma internal_conn_of_tree {G : SimpleGraph V} (T : Subgraph G) (C : Finset V)
    (hverts : T.verts.toFinset = C) (hT : IsTree T.coe)
    (hEne : (C \ leafFinset T).Nonempty) :
    IsConnectedSet G (C \ leafFinset T) := by
  refine ⟨hEne, ?_⟩
  intro a ha b hb
  have haT : a ∈ T.verts := Set.mem_toFinset.mp (hverts.symm ▸ (Finset.mem_sdiff.mp ha).1)
  have hbT : b ∈ T.verts := Set.mem_toFinset.mp (hverts.symm ▸ (Finset.mem_sdiff.mp hb).1)
  have haI : a ∉ leafFinset T := (Finset.mem_sdiff.mp ha).2
  have hbI : b ∉ leafFinset T := (Finset.mem_sdiff.mp hb).2
  obtain ⟨p⟩ := hT.connected ⟨a, haT⟩ ⟨b, hbT⟩
  let q := p.toPath
  refine ⟨liftWalkToG q.1, ?_⟩
  intro w hw
  rw [support_liftWalkToG] at hw
  obtain ⟨z, hz, hzval⟩ := List.mem_map.mp hw
  have hzI : z.1 ∉ leafFinset T := support_subset_internal T haI hbI q.1 q.2 z hz
  have hzC : z.1 ∈ C := by rw [← hverts]; exact Set.mem_toFinset.mpr z.2
  exact Finset.mem_sdiff.mpr ⟨hzval ▸ hzC, hzval ▸ hzI⟩

/-- Tree → CDS assembly: internal vertices of a spanning tree with `≥ 3` leaves give `CompCDS`. -/
lemma internal_cds_of_tree {G : SimpleGraph V} [DecidableRel G.Adj]
    (C : Finset V) (u : V) (T : Subgraph G)
    (hverts : T.verts.toFinset = C) (hT : IsTree T.coe) (hcard : 3 ≤ C.card)
    (hleaf : 3 ≤ (leafFinset T).card)
    (hx : ∃ x ∈ C \ leafFinset T, G.Adj u x) :
    CompCDS G C u := by
  let E := C \ leafFinset T
  obtain ⟨x, hxE, hux⟩ := hx
  have hconn : IsConnectedSet G E := by
    dsimp [E]
    exact internal_conn_of_tree T C hverts hT ⟨x, hxE⟩
  have hdom : ∀ v ∈ C, ∃ d ∈ E, d ∈ closedN G v := internal_dom_of_tree C T hverts hT hcard
  have hcard_le : E.card ≤ C.card - 3 := by
    have h1 := internal_card_le T C hverts
    change (C \ leafFinset T).card ≤ C.card - 3
    omega
  refine ⟨E, (by intro z hz; exact (Finset.mem_sdiff.mp hz).1), hcard_le, ?_, ?_⟩
  · exact isConnectedSet_insert_of_adj G hconn hxE hux
  · intro v hv
    obtain ⟨d, hdE, hdclosed⟩ := hdom v hv
    exact ⟨d, Finset.mem_insert_of_mem hdE, hdclosed⟩

/-- If a walk starts in `A`, stays in `C`, and `A` is closed under adjacency within `C`,
then the walk ends in `A`. -/
lemma walk_end_mem_of_closed_set (G : SimpleGraph V) {C A : Finset V} :
    ∀ {x y : V} (p : G.Walk x y), x ∈ A → (∀ w ∈ p.support, w ∈ C) →
      (∀ a ∈ A, ∀ b, G.Adj a b → b ∈ C → b ∈ A) → y ∈ A := by
  intro x y p
  induction p with
  | nil => intro hx _ _; exact hx
  | @cons _ mid _ hab rest ih =>
      rename_i xstart yend
      intro hx hC hclosed
      have hrest_C : ∀ w ∈ rest.support, w ∈ C := fun w hw =>
        hC w (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hw)
      have hmid_C : mid ∈ C := hC mid (by
        rw [SimpleGraph.Walk.support_cons]
        exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support rest))
      exact ih (hclosed xstart hx mid hab hmid_C) hrest_C hclosed

/-- Given a connected set `C` and a proper nonempty subset `A ⊆ C`, there is an edge from `A`
to `C \ A`. -/
lemma exists_edge_leaving_set (G : SimpleGraph V) {C A : Finset V} (hC : IsConnectedSet G C)
    (hsub : A ⊆ C) (hAne : A.Nonempty) (hne : A ≠ C) :
    ∃ a ∈ A, ∃ b, b ∈ C ∧ b ∉ A ∧ G.Adj a b := by
  obtain ⟨x, hxA⟩ := hAne
  have hyex : ∃ y, y ∈ C ∧ y ∉ A := by
    by_contra hnone
    push_neg at hnone
    exact hne (Finset.Subset.antisymm hsub hnone)
  obtain ⟨y, hyC, hyA⟩ := hyex
  obtain ⟨p, hp⟩ := hC.2 x (hsub hxA) y hyC
  by_contra h
  have hclosed : ∀ a ∈ A, ∀ b, G.Adj a b → b ∈ C → b ∈ A := by
    intro a ha b hab hbC
    by_contra hbA
    exact h ⟨a, ha, b, hbC, hbA, hab⟩
  have hyA' : y ∈ A := walk_end_mem_of_closed_set G p hxA hp hclosed
  exact hyA hyA'

/-- **Case 2**: `x ∈ C`, `u ~ x`, `3 ≤ |N(x) ∩ C|`, `G[C]` connected ⇒ `CompCDS G C u`. -/
lemma comp_cds_le_sub3_case2 {G : SimpleGraph V} [DecidableRel G.Adj]
    (C : Finset V) (u : V) (hCcard : 3 ≤ C.card) (huC : u ∉ C)
    (hCconn : IsConnectedSet G C)
    (hx : ∃ x ∈ C, G.Adj u x ∧ 3 ≤ (G.neighborFinset x ∩ C).card) :
    CompCDS G C u := by
  classical
  obtain ⟨x, hxC, hux, hxdeg⟩ := hx
  let S : Finset V := G.neighborFinset x ∩ C
  have hS_adj : ∀ w ∈ S, G.Adj x w := fun w hw => (G.mem_neighborFinset x w).mp (Finset.mem_inter.mp hw).1
  have hS_card : 3 ≤ S.card := by simpa [S] using hxdeg
  -- base: single-vertex tree at x
  let T0 : Subgraph G := {
    verts := ({x} : Set V)
    Adj := fun _ _ => False
    adj_sub := by intro a b h; cases h
    edge_vert := by intro a b h; cases h
    symm := ⟨by intro a b h; cases h⟩ }
  have hxT0 : x ∈ T0.verts := by simp [T0]
  have hT0tree : IsTree T0.coe := by
    refine ⟨?_, ?_⟩
    · refine SimpleGraph.Connected.mk ?_
      rintro ⟨u, hu⟩ ⟨v, hv⟩
      have hu' : u = x := by simpa [T0] using hu
      have hv' : v = x := by simpa [T0] using hv
      rcases hu' with rfl; rcases hv' with rfl; exact SimpleGraph.Reachable.refl _
    · intro ⟨v, hv⟩ p hp
      cases p with
      | nil => exact hp.not_of_nil
      | @cons _ _ _ h rest => cases h
  have hS_disj0 : ∀ w ∈ S, w ∉ T0.verts := fun w hw hwT0 => by
    have hwx : w = x := by simpa [T0] using hwT0
    exact G.loopless.irrefl x (hwx.symm ▸ (hS_adj w hw))
  -- star at x over S
  let T1 := addStarSub T0 x hxT0 S hS_adj
  have hT1tree : IsTree T1.coe := isTree_addStarSub G T0 hT0tree x hxT0 S hS_disj0 hS_adj
  have hT1_leaf : 3 ≤ (leafFinset T1).card := by
    have heq : leafFinset T1 = S := by
      ext v; constructor
      · intro hvL
        rw [leafFinset, Finset.mem_filter] at hvL
        have hvx : v ≠ x := by
          intro h
          obtain ⟨_, hvLdeg⟩ := hvL
          rw [h] at hvLdeg
          have hdegx : T1.degree x = T0.degree x + S.card := by
            convert addStarSub_degree_center G T0 x hxT0 S hS_disj0 hS_adj
          have h0 : T0.degree x = 0 := by
            change Fintype.card (T0.neighborSet x) = 0
            rw [Fintype.card_eq_zero_iff]; exact ⟨fun ⟨_, h⟩ => False.elim h⟩
          rw [hdegx, h0] at hvLdeg; omega
        have hvT1 : v ∈ T1.verts := Set.mem_toFinset.mp hvL.1
        simp only [T1, addStarSub] at hvT1
        simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_setOf_eq] at hvT1
        rcases hvT1 with hvx' | hvS
        · exact absurd hvx' hvx
        · exact hvS
      · intro hvS
        rw [leafFinset, Finset.mem_filter]
        refine ⟨Set.mem_toFinset.mpr (by simp [T1, addStarSub, hvS]), ?_⟩
        exact addStarSub_degree_new G T0 x hxT0 S hS_disj0 hS_adj hvS
    rw [heq]; exact hS_card
  have hx_in_T1 : x ∈ T1.verts \ leafFinset T1 := by
    have hxT1 : x ∈ T1.verts := Or.inl hxT0
    have hmem : x ∈ T1.verts.toFinset \ leafFinset T1 := by
      refine Finset.mem_sdiff.mpr ⟨Set.mem_toFinset.mpr hxT1, ?_⟩
      intro hxL
      rw [leafFinset, Finset.mem_filter] at hxL
      obtain ⟨_, hxLdeg⟩ := hxL
      have hdegx : T1.degree x = T0.degree x + S.card := by
        convert addStarSub_degree_center G T0 x hxT0 S hS_disj0 hS_adj
      have h0 : T0.degree x = 0 := by
        change Fintype.card (T0.neighborSet x) = 0
        rw [Fintype.card_eq_zero_iff]; exact ⟨fun ⟨_, h⟩ => False.elim h⟩
      rw [hdegx, h0] at hxLdeg
      omega
    exact ⟨hxT1, (Finset.mem_sdiff.mp hmem).2⟩
  have hT1sub : T1.verts.toFinset ⊆ C := by
    intro z hz
    have hz' : z ∈ T1.verts := Set.mem_toFinset.mp hz
    rcases hz' with hzx | hzS
    · rw [hzx]; exact hxC
    · exact (Finset.mem_inter.mp hzS).2
  -- greedy fill of the remaining vertices of C
  have fill : ∀ (m : ℕ) (T : Subgraph G), IsTree T.coe → T.verts.toFinset ⊆ C →
      3 ≤ (leafFinset T).card → x ∈ T.verts \ leafFinset T →
      m = C.card - T.verts.toFinset.card →
      ∃ T' : Subgraph G, IsTree T'.coe ∧ T'.verts.toFinset = C ∧ 3 ≤ (leafFinset T').card ∧
        x ∈ T'.verts \ leafFinset T' := by
    intro m
    induction m with
    | zero =>
        intro T hTree hsub hleaf hxE hm
        have hdone : T.verts.toFinset = C := by
          have h0 : C.card - T.verts.toFinset.card = 0 := hm.symm
          have hle : C.card ≤ T.verts.toFinset.card := by omega
          exact Finset.eq_of_subset_of_card_le hsub hle
        exact ⟨T, hTree, hdone, hleaf, hxE⟩
    | succ m ih =>
        intro T hTree hsub hleaf hxE hm
        by_cases hdone : T.verts.toFinset = C
        · exact ⟨T, hTree, hdone, hleaf, hxE⟩
        · have hAne : T.verts.toFinset.Nonempty := ⟨x, Set.mem_toFinset.mpr hxE.1⟩
          obtain ⟨a, haA, b, hbC, hbA, hab⟩ := exists_edge_leaving_set G hCconn hsub hAne hdone
          have haT : a ∈ T.verts := Set.mem_toFinset.mp haA
          have hb_notT : b ∉ T.verts := fun hbT => hbA (Set.mem_toFinset.mpr hbT)
          let T' := addStarSub T a haT {b} (fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hab)
          have hT'tree : IsTree T'.coe := isTree_addStarSub G T hTree a haT {b}
            (fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hb_notT) (fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hab)
          have hT'card : T'.verts.toFinset.card = T.verts.toFinset.card + 1 :=
            card_verts_addStarSub G T a haT {b} (fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hb_notT) (fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hab)
          have hT'sub : T'.verts.toFinset ⊆ C := by
            intro z hz
            have hz' : z ∈ T'.verts := Set.mem_toFinset.mp hz
            rcases hz' with hzT | hzb
            · exact hsub (Set.mem_toFinset.mpr hzT)
            · rw [Finset.mem_singleton.mp (Finset.mem_coe.mp hzb)]; exact hbC
          have hleaf' : 3 ≤ (leafFinset T').card := by
            by_cases ha_leaf : T.degree a = 1
            · have hc := card_leaf_addStarSub_of_leaf G T a haT ha_leaf {b}
                (by simp) (fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hb_notT) (fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hab)
              have hS1 : ({b} : Finset V).card = 1 := Finset.card_singleton b
              simp only [hS1] at hc
              have hc' : (leafFinset T').card + 1 = (leafFinset T).card + 1 := by
                simpa [T'] using hc
              omega
            · have ha_int : 2 ≤ T.degree a := by
                have hpos : 1 ≤ T.degree a := tree_degree_pos_of_card_ge_two T hTree (by
                  have h1 : (leafFinset T).card ≤ T.verts.toFinset.card :=
                    Finset.card_le_card (fun y hy => (Finset.mem_filter.mp hy).1)
                  omega) haT
                omega
              have hc := card_leaf_addStarSub_of_internal G T a haT ha_int {b}
                (fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hb_notT) (fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hab)
              have hc' : (leafFinset T').card = (leafFinset T).card + 1 := by
                simpa [T', Finset.card_singleton] using hc
              omega
          have hxE' : x ∈ T'.verts \ leafFinset T' := by
            have hxT : x ∈ T.verts := hxE.1
            have hxL : x ∉ leafFinset T := fun h => hxE.2 (Finset.mem_coe.mpr h)
            have hxT1' : x ∈ T'.verts := Or.inl hxT
            have hmem : x ∈ T'.verts.toFinset \ leafFinset T' := by
              refine Finset.mem_sdiff.mpr ⟨Set.mem_toFinset.mpr hxT1', ?_⟩
              intro hxL'
              rw [leafFinset, Finset.mem_filter] at hxL'
              by_cases hax : a = x
              · subst a
                have hdegx' : T'.degree x = T.degree x + ({b} : Finset V).card := by
                  convert addStarSub_degree_center G T x hxT {b}
                    (fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hb_notT)
                    (fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hab)
                have hpos : 1 ≤ T.degree x := by
                  have ⟨l, hl⟩ := Finset.card_pos.mp (by omega : 0 < (leafFinset T).card)
                  have hl_ne : l ≠ x := fun h => hxL (h ▸ hl)
                  have hlT : l ∈ T.verts := Set.mem_toFinset.mp (Finset.mem_filter.mp hl).1
                  obtain ⟨p⟩ := hTree.isConnected ⟨x, hxT⟩ ⟨l, hlT⟩
                  cases p with
                  | nil => exact absurd rfl hl_ne
                  | @cons _ w _ hadj _ =>
                    change 1 ≤ Fintype.card (T.neighborSet x)
                    exact Fintype.card_pos_iff.mpr ⟨⟨w.1, hadj⟩⟩
                have hS1 : ({b} : Finset V).card = 1 := Finset.card_singleton b
                have hxL'2 : T'.degree x = 1 := hxL'.2
                omega
              · have hdegx' : T'.degree x = T.degree x := by
                  convert addStarSub_degree_other G T a haT {b}
                    (fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hb_notT)
                    (fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hab) hxT (Ne.symm hax)
                exact hxL (Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr hxT, hdegx' ▸ hxL'.2⟩)
            exact ⟨hxT1', (Finset.mem_sdiff.mp hmem).2⟩
          exact ih T' hT'tree hT'sub hleaf' hxE' (by omega)
  obtain ⟨T, hTree, hverts, hleaf, hxE⟩ := fill (C.card - T1.verts.toFinset.card) T1 hT1tree
    hT1sub hT1_leaf hx_in_T1 rfl
  have hxE' : x ∈ C \ leafFinset T := by
    have hxT : x ∈ T.verts := hxE.1
    have hxL : x ∉ leafFinset T := fun h => hxE.2 (Finset.mem_coe.mpr h)
    exact Finset.mem_sdiff.mpr ⟨by rw [← hverts]; exact Set.mem_toFinset.mpr hxT, hxL⟩
  exact internal_cds_of_tree C u T hverts hTree hCcard hleaf ⟨x, hxE', hux⟩

end WOWII190
