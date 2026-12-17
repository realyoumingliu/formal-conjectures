import WOWII190.R38_S4_KCells
import WOWII190.DelZ_S4_11to16_NonTough

/-!
# `R38_S4_EraseTwo.lean` — erase-two-leaves CDS lemma and the `budget < k` cells

If `T` is a connected finset with `3 ≤ |T|` and every vertex outside `T` has at least
`3` neighbours in `T`, then `T` minus two leaves of a spanning tree is a connected
dominating set of size `|T| - 2`.

Consequences for the `s = 4` window `11 ≤ n ≤ 16`:

* `k = 4`, `n = 11` (budget `3 = n - 8`, fibers `(2,1,1,1,1)`),
* `k = 5`, `n = 12` (budget `4 = n - 8`, six singleton fibers),

whenever `T = S ∪ {z}` is connected: `D := T.erase a.erase b` has size `k - 1 = n - 8`
and dominates the whole graph (`delZ_s4_kge3_smallfibers_erase2_contra`).

0 sorry, no custom axioms, no `native_decide`.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Induced walk / connectedness bridges (same pattern as `R38_S4_KCells`) -/

private def induce_walk_of_support_er2 {G : SimpleGraph V} {C : Finset V} :
    ∀ {a b : V} (p : G.Walk a b), (ha : a ∈ C) → (hb : b ∈ C) →
    (∀ z ∈ p.support, z ∈ C) → (G.induce (C : Set V)).Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, .nil, _, _, _ => .nil
  | _, _, .cons hadj rest, ha, hb, hp =>
    have hy : _ ∈ C := hp _ (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support rest))
    have hrest : ∀ w ∈ rest.support, w ∈ C := fun w hw => hp w (List.mem_cons_of_mem _ hw)
    .cons (show (G.induce (C : Set V)).Adj ⟨_, ha⟩ ⟨_, hy⟩ from hadj)
      (induce_walk_of_support_er2 rest hy hb hrest)

omit [Fintype V] [DecidableEq V] in
private lemma induce_connected_of_isConnectedSet_er2 {G : SimpleGraph V} [DecidableRel G.Adj]
    {C : Finset V} (hC : IsConnectedSet G C) : (G.induce (C : Set V)).Connected := by
  obtain ⟨⟨x0, hx0⟩, hreach⟩ := hC
  haveI : Nonempty (C : Set V) := ⟨⟨x0, hx0⟩⟩
  refine SimpleGraph.Connected.mk fun a b => ?_
  obtain ⟨p, hp⟩ := hreach a.1 a.2 b.1 b.2
  exact ⟨induce_walk_of_support_er2 p a.2 b.2 hp⟩

/-! ### A vertex strictly inside a simple path has two distinct neighbours on it -/

omit [Fintype V] [DecidableEq V] in
private lemma path_internal_two_nbrs_er2 {W : Type*} (H : SimpleGraph W) :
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

/-! ### Removing two leaves of a tree keeps the set connected -/

/-- If `a` and `b` are distinct vertices of a tree `Tsp` (spanning the finset `T`) each with a
unique neighbour in the tree, then any two vertices of `T.erase a.erase b` are `G`-connected
inside `T.erase a.erase b`. -/
lemma reachIn_erase_two_leaves (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) (Tsp : Subgraph G) (hverts : Tsp.verts = (T : Set V))
    (hTree : IsTree Tsp.coe)
    (a b : Tsp.verts) (hab : a ≠ b)
    (ha : ∃ w : Tsp.verts, ∀ x : Tsp.verts, Tsp.coe.Adj a x ↔ x = w)
    (hb : ∃ w : Tsp.verts, ∀ x : Tsp.verts, Tsp.coe.Adj b x ↔ x = w) :
    ∀ u ∈ (T.erase a.1).erase b.1, ∀ v ∈ (T.erase a.1).erase b.1,
      ReachIn G ((T.erase a.1).erase b.1) u v := by
  classical
  obtain ⟨wa, hwa⟩ := ha
  obtain ⟨wb, hwb⟩ := hb
  intro u hu v hv
  have hu_b : u ≠ b.1 := (Finset.mem_erase.mp hu).1
  have hu_a : u ≠ a.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
  have huT : u ∈ T := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).2
  have hv_b : v ≠ b.1 := (Finset.mem_erase.mp hv).1
  have hv_a : v ≠ a.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
  have hvT : v ∈ T := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).2
  have huV : u ∈ Tsp.verts := by rw [hverts]; exact huT
  have hvV : v ∈ Tsp.verts := by rw [hverts]; exact hvT
  obtain ⟨p⟩ := hTree.connected ⟨u, huV⟩ ⟨v, hvV⟩
  obtain ⟨q, hq_path⟩ := p.toPath
  have ha_not : (a : Tsp.verts) ∉ q.support := by
    intro hmem
    have htwo := path_internal_two_nbrs_er2 Tsp.coe q hq_path a hmem
      (fun h => hu_a (congrArg Subtype.val h).symm)
      (fun h => hv_a (congrArg Subtype.val h).symm)
    obtain ⟨x, y, hxy, _, _, hxadj, hyadj⟩ := htwo
    have hxeq : x = wa := (hwa x).mp hxadj
    have hyeq : y = wa := (hwa y).mp hyadj
    exact hxy (hxeq.trans hyeq.symm)
  have hb_not : (b : Tsp.verts) ∉ q.support := by
    intro hmem
    have htwo := path_internal_two_nbrs_er2 Tsp.coe q hq_path b hmem
      (fun h => hu_b (congrArg Subtype.val h).symm)
      (fun h => hv_b (congrArg Subtype.val h).symm)
    obtain ⟨x, y, hxy, _, _, hxadj, hyadj⟩ := htwo
    have hxeq : x = wb := (hwb x).mp hxadj
    have hyeq : y = wb := (hwb y).mp hyadj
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
    exact ha_not (Subtype.ext h ▸ hy)
  have hy_b : y.1 ≠ b.1 := by
    intro h
    exact hb_not (Subtype.ext h ▸ hy)
  exact Finset.mem_erase.mpr ⟨hy_b, Finset.mem_erase.mpr ⟨hy_a, hyT⟩⟩

/-! ### Erase-two-leaves CDS lemma -/

/-- **Erase-two-leaves CDS lemma.**  Let `T` be a connected finset with `3 ≤ |T|` such that
every vertex outside `T` has at least `3` neighbours in `T`.  Then `T` minus two leaves of a
spanning tree is a connected dominating set of size `|T| - 2`. -/
theorem delZ_s4_cds_erase_two_leaves (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) (hT3 : 3 ≤ T.card) (hTc : IsConnectedSet G T)
    (he : ∀ v : V, v ∉ T → 3 ≤ (G.neighborFinset v ∩ T).card) :
    ∃ D : Finset V, D.card = T.card - 2 ∧ D ⊆ T ∧ IsConnectedSet G D ∧ IsDomSet G D := by
  classical
  have hTind : (G.induce (T : Set V)).Connected := induce_connected_of_isConnectedSet_er2 hTc
  obtain ⟨Tsp, hTree, hverts⟩ := exists_spanning_tree_of_connected_finset G T hTc.1 hTind
  have hcardT : Tsp.verts.toFinset.card = T.card := by rw [hverts]; simp
  have hTsp2 : 2 ≤ Tsp.verts.toFinset.card := by rw [hcardT]; omega
  obtain ⟨a, b, hab, ha, hb⟩ := tree_two_endpoints_unique_nbr G Tsp hTree hTsp2
  obtain ⟨wa, hwa⟩ := ha
  obtain ⟨wb, hwb⟩ := hb
  have hab1 : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
  have memT : ∀ x : Tsp.verts, x.1 ∈ T := fun x => by
    have hx : x.1 ∈ (T : Set V) := by rw [← hverts]; exact x.2
    exact hx
  have hwa_ne_a : wa.1 ≠ a.1 := by
    intro h
    have hwa_eq : wa = a := Subtype.ext h
    exact Tsp.coe.irrefl ((hwa a).mpr hwa_eq.symm)
  have hwb_ne_b : wb.1 ≠ b.1 := by
    intro h
    have hwb_eq : wb = b := Subtype.ext h
    exact Tsp.coe.irrefl ((hwb b).mpr hwb_eq.symm)
  have hwa_ne_b : wa.1 ≠ b.1 := by
    intro h
    have hwa_eq : wa = b := Subtype.ext h
    have hab_adj : Tsp.coe.Adj a b := (hwa b).mpr hwa_eq.symm
    have hwb_a : wb = a := by
      have h1 : a = wb := (hwb a).mp hab_adj.symm
      exact h1.symm
    have hall : ∀ x : Tsp.verts, x = a ∨ x = b := by
      intro x
      obtain ⟨p⟩ := hTree.connected a x
      have key : ∀ {u v : Tsp.verts} (q : Tsp.coe.Walk u v),
          (u = a ∨ u = b) → (v = a ∨ v = b) := by
        intro u v q
        induction q with
        | nil => intro h; exact h
        | @cons u v w huv hvw ih =>
            intro hu
            have hv : v = a ∨ v = b := by
              rcases hu with rfl | rfl
              · exact Or.inr (hwa_eq ▸ (hwa v).mp huv)
              · exact Or.inl (hwb_a ▸ (hwb v).mp huv)
            exact ih hv
      exact key p (Or.inl rfl)
    have hsub : T ⊆ ({a.1, b.1} : Finset V) := by
      intro x hx
      have hxV : x ∈ Tsp.verts := by rw [hverts]; exact hx
      rcases hall ⟨x, hxV⟩ with h | h
      · rw [show x = a.1 from congrArg Subtype.val h]
        exact Finset.mem_insert_self _ _
      · rw [show x = b.1 from congrArg Subtype.val h]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hab1]), Finset.card_singleton] at hle
    omega
  have hwb_ne_a : wb.1 ≠ a.1 := by
    intro h
    have hwb_eq : wb = a := Subtype.ext h
    have hba_adj : Tsp.coe.Adj b a := (hwb a).mpr hwb_eq.symm
    have hwa_b : wa = b := by
      have h1 : b = wa := (hwa b).mp hba_adj.symm
      exact h1.symm
    have hall : ∀ x : Tsp.verts, x = a ∨ x = b := by
      intro x
      obtain ⟨p⟩ := hTree.connected b x
      have key : ∀ {u v : Tsp.verts} (q : Tsp.coe.Walk u v),
          (u = a ∨ u = b) → (v = a ∨ v = b) := by
        intro u v q
        induction q with
        | nil => intro h; exact h
        | @cons u v w huv hvw ih =>
            intro hu
            have hv : v = a ∨ v = b := by
              rcases hu with rfl | rfl
              · exact Or.inr (hwa_b ▸ (hwa v).mp huv)
              · exact Or.inl (hwb_eq ▸ (hwb v).mp huv)
            exact ih hv
      exact key p (Or.inr rfl)
    have hsub : T ⊆ ({a.1, b.1} : Finset V) := by
      intro x hx
      have hxV : x ∈ Tsp.verts := by rw [hverts]; exact hx
      rcases hall ⟨x, hxV⟩ with h | h
      · rw [show x = a.1 from congrArg Subtype.val h]
        exact Finset.mem_insert_self _ _
      · rw [show x = b.1 from congrArg Subtype.val h]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hab1]), Finset.card_singleton] at hle
    omega
  let D : Finset V := (T.erase a.1).erase b.1
  have haT : a.1 ∈ T := memT a
  have hbT : b.1 ∈ T := memT b
  have hbD : b.1 ∈ T.erase a.1 := Finset.mem_erase.mpr ⟨hab1.symm, hbT⟩
  have hDcard : D.card = T.card - 2 := by
    dsimp only [D]
    rw [Finset.card_erase_of_mem hbD, Finset.card_erase_of_mem haT]
    omega
  have hDsub : D ⊆ T := by
    intro x hx
    exact (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
  refine ⟨D, hDcard, hDsub, ?_, ?_⟩
  · refine ⟨Finset.card_pos.mp (by omega), ?_⟩
    intro u hu v hv
    exact reachIn_erase_two_leaves G T Tsp hverts hTree a b hab ⟨wa, hwa⟩ ⟨wb, hwb⟩ u hu v hv
  · intro v
    by_cases hvT : v ∈ T
    · by_cases hva : v = a.1
      · refine ⟨wa.1, ?_, ?_⟩
        · exact Finset.mem_erase.mpr ⟨hwa_ne_b, Finset.mem_erase.mpr ⟨hwa_ne_a, memT wa⟩⟩
        · rw [hva]
          exact Finset.mem_insert_of_mem ((G.mem_neighborFinset a.1 wa.1).mpr (Tsp.adj_sub ((hwa wa).mpr rfl)))
      · by_cases hvb : v = b.1
        · refine ⟨wb.1, ?_, ?_⟩
          · exact Finset.mem_erase.mpr ⟨hwb_ne_b, Finset.mem_erase.mpr ⟨hwb_ne_a, memT wb⟩⟩
          · rw [hvb]
            exact Finset.mem_insert_of_mem ((G.mem_neighborFinset b.1 wb.1).mpr (Tsp.adj_sub ((hwb wb).mpr rfl)))
        · refine ⟨v, ?_, Finset.mem_insert_self v _⟩
          exact Finset.mem_erase.mpr ⟨hvb, Finset.mem_erase.mpr ⟨hva, hvT⟩⟩
    · have he3 := he v hvT
      have hne : ((G.neighborFinset v ∩ T) \ ({a.1, b.1} : Finset V)).Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        have hsub : G.neighborFinset v ∩ T ⊆ ({a.1, b.1} : Finset V) := by
          intro x hx
          by_contra hx'
          exact Finset.notMem_empty x (by rw [← h]; exact Finset.mem_sdiff.mpr ⟨hx, hx'⟩)
        have hle := Finset.card_le_card hsub
        have hc2 : ({a.1, b.1} : Finset V).card = 2 := by
          rw [Finset.card_insert_of_notMem (by simp [hab1]), Finset.card_singleton]
        omega
      obtain ⟨u, hu⟩ := hne
      have hu1 : u ∈ G.neighborFinset v := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hu).1).1
      have hu2 : u ∈ T := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hu).1).2
      have hu3 : u ∉ ({a.1, b.1} : Finset V) := (Finset.mem_sdiff.mp hu).2
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hu3
      refine ⟨u, ?_, Finset.mem_insert_of_mem hu1⟩
      exact Finset.mem_erase.mpr ⟨hu3.2, Finset.mem_erase.mpr ⟨hu3.1, hu2⟩⟩

/-! ### `e(v) ≥ 3` when every fibre has size `≤ 2` -/

/-- If every fibre has size `≤ 2`, every vertex outside `S ∪ {z}` has `≥ 3` neighbours in
`S ∪ {z}` (the `e(v) ≥ 5 - m_i ≥ 3` bound). -/
lemma delZ_s4_fibers_le2_e3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hfib_le2 : ∀ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card ≤ 2) :
    ∀ v : V, v ≠ z → v ∉ S → 3 ≤ (G.neighborFinset v ∩ (S ∪ {z})).card := by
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
  have herase : (F.erase v).card ≤ 1 := by
    rw [Finset.card_erase_of_mem hvF]
    have hF2 : F.card ≤ 2 := hfib_le2 i
    omega
  have hdeg : 4 ≤ (G.neighborFinset v).card := by
    rw [G.card_neighborFinset_eq_degree]; exact hrest v hvz
  omega

/-! ### The `budget < k` cells (`k = 4, n = 11` and `k = 5, n = 12`) when `S ∪ {z}` is connected -/

/-- **`k ≥ 3`, all fibers `≤ 2`, `S ∪ {z}` connected, `S.card ≤ n - 7`.**  Then `T = S ∪ {z}`
has `|T| - 2 = |S| - 1 ≤ n - 8`, and `T` minus two leaves is a CDS of size `|S| - 1`,
contradicting `Ls G < 8`.  This closes the `k = 4, n = 11` and `k = 5, n = 12` budget cells
(the `T = S ∪ {z}` connected sub-case). -/
theorem delZ_s4_kge3_smallfibers_erase2_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hLs : Ls G < 8) (hn11 : 11 ≤ Fintype.card V)
    (S : Finset V) (hzS : z ∉ S) (hS3 : 3 ≤ S.card)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hfib_le2 : ∀ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card ≤ 2)
    (hTc : IsConnectedSet G (S ∪ {z}))
    (hbudget : S.card ≤ Fintype.card V - 7) : False := by
  classical
  have hTcard : (S ∪ {z}).card = S.card + 1 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hzS),
      Finset.card_singleton]
  have hT3 : 3 ≤ (S ∪ {z}).card := by omega
  have he := delZ_s4_fibers_le2_e3 G z hrest S hzS f hno hfib_le2
  have heT : ∀ v : V, v ∉ S ∪ {z} → 3 ≤ (G.neighborFinset v ∩ (S ∪ {z})).card := by
    intro v hv
    have hvz : v ≠ z := fun h => hv (Finset.mem_union_right _ (by simp [h]))
    have hvS : v ∉ S := fun h => hv (Finset.mem_union_left _ h)
    exact he v hvz hvS
  obtain ⟨D, hDcard, _, hDconn, hDdom⟩ :=
    delZ_s4_cds_erase_two_leaves G (S ∪ {z}) hT3 hTc heT
  exact delZ_s4_cds_contra G hLs hn11 D (by omega) hDconn hDdom

#print axioms WOWII190.delZ_s4_cds_erase_two_leaves
#print axioms WOWII190.delZ_s4_kge3_smallfibers_erase2_contra
#print axioms WOWII190.delZ_s4_fibers_le2_e3

end WOWII190
