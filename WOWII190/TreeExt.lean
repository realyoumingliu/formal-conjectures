import WOWII190.Defs

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

def liftWalkSub {G : SimpleGraph V} {T T' : Subgraph G}
    (hstep : ∀ {a b : T'.verts}, (ha : a.1 ∈ T.verts) → (hb : b.1 ∈ T.verts) →
      T'.coe.Adj a b → T.coe.Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩) :
    ∀ {a b : T'.verts} (q : T'.coe.Walk a b) (hq : ∀ w ∈ q.support, w.1 ∈ T.verts),
      T.coe.Walk ⟨a.1, hq a (Walk.start_mem_support q)⟩ ⟨b.1, hq b (Walk.end_mem_support q)⟩
  | _, _, .nil, _ => .nil
  | a, _, .cons h rest, hq =>
    have ha : a.1 ∈ T.verts := hq a (by simp)
    have hrest : ∀ w ∈ rest.support, w.1 ∈ T.verts := fun w hw => hq w (by simp [hw])
    .cons (hstep ha (hrest _ (Walk.start_mem_support rest)) h) (liftWalkSub hstep rest hrest)

omit [Fintype V] [DecidableEq V] in
lemma length_liftWalkSub {G : SimpleGraph V} {T T' : Subgraph G}
    (hstep : ∀ {a b : T'.verts}, (ha : a.1 ∈ T.verts) → (hb : b.1 ∈ T.verts) →
      T'.coe.Adj a b → T.coe.Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩)
    {a b : T'.verts} (q : T'.coe.Walk a b) (hq : ∀ w ∈ q.support, w.1 ∈ T.verts) :
    (liftWalkSub hstep q hq).length = q.length := by
  induction q with
  | nil => rfl
  | cons h rest ih => simp [liftWalkSub, ih]

omit [Fintype V] [DecidableEq V] in
lemma support_liftWalkSub {G : SimpleGraph V} {T T' : Subgraph G}
    (hstep : ∀ {a b : T'.verts}, (ha : a.1 ∈ T.verts) → (hb : b.1 ∈ T.verts) →
      T'.coe.Adj a b → T.coe.Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩)
    {a b : T'.verts} (q : T'.coe.Walk a b) (hq : ∀ w ∈ q.support, w.1 ∈ T.verts) :
    (liftWalkSub hstep q hq).support.map Subtype.val = q.support.map Subtype.val := by
  induction q with
  | nil => rfl
  | cons h rest ih => simp [liftWalkSub, ih]

omit [Fintype V] [DecidableEq V] in
lemma edges_liftWalkSub {G : SimpleGraph V} {T T' : Subgraph G}
    (hstep : ∀ {a b : T'.verts}, (ha : a.1 ∈ T.verts) → (hb : b.1 ∈ T.verts) →
      T'.coe.Adj a b → T.coe.Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩)
    {a b : T'.verts} (q : T'.coe.Walk a b) (hq : ∀ w ∈ q.support, w.1 ∈ T.verts) :
    (liftWalkSub hstep q hq).edges.map (Sym2.map Subtype.val) =
      q.edges.map (Sym2.map Subtype.val) := by
  induction q with
  | nil => rfl
  | cons h rest ih => simp [liftWalkSub, ih]

def addLeafSub {G : SimpleGraph V} (T : Subgraph G) (x y : V)
    (hy : y ∈ T.verts) (hadj : G.Adj x y) : Subgraph G where
  verts := insert x T.verts
  Adj := fun a b => T.Adj a b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x)
  adj_sub := by
    intro a b h
    rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact T.adj_sub h
    · exact hadj
    · exact hadj.symm
  edge_vert := by
    intro a b h
    rcases h with h | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Set.mem_insert_of_mem x (T.edge_vert h)
    · rw [ha]; exact Set.mem_insert x T.verts
    · rw [ha]; exact Set.mem_insert_of_mem x hy
  symm := ⟨fun a b h => by
    rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (T.adj_symm h)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩

lemma extend_tree_one_step (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Subgraph G) (hTree : IsTree T.coe)
    (x y : V) (hx : x ∉ T.verts) (hy : y ∈ T.verts) (hadj : G.Adj x y) :
    ∃ T' : Subgraph G,
      T'.verts = insert x T.verts ∧
      IsTree T'.coe ∧
      (T.verts.toFinset.filter (fun v => T.degree v = 1)).card ≤
      (T'.verts.toFinset.filter (fun v => T'.degree v = 1)).card := by
  let T' := addLeafSub T x y hy hadj
  have hverts : T'.verts = insert x T.verts := rfl
  have hx_adj : ∀ z : V, T'.Adj x z ↔ z = y := by
    intro z
    constructor
    · intro h
      rcases h with hT | ⟨_, rfl⟩ | ⟨hxy, _⟩
      · exact absurd (T.edge_vert hT) hx
      · rfl
      · exact absurd (hxy ▸ hy) hx
    · rintro rfl
      exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  have hT'_conn : T'.coe.Connected := by
    haveI : Nonempty T'.verts := ⟨⟨x, Set.mem_insert x T.verts⟩⟩
    have hT_reach : ∀ (a : T.verts) (b : T.verts),
        T'.coe.Reachable ⟨a.1, Set.mem_insert_of_mem x a.2⟩ ⟨b.1, Set.mem_insert_of_mem x b.2⟩ := by
      intro a b
      obtain ⟨p⟩ := hTree.connected a b
      let f : T.coe →g T'.coe :=
        ⟨fun v => ⟨v.1, Set.mem_insert_of_mem x v.2⟩, fun h => Or.inl h⟩
      exact ⟨p.map f⟩
    have h_to_y : ∀ a : T'.verts, T'.coe.Reachable a ⟨y, Set.mem_insert_of_mem x hy⟩ := by
      rintro ⟨a, ha⟩
      rcases ha with rfl | haT
      · exact SimpleGraph.Adj.reachable (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact hT_reach ⟨a, haT⟩ ⟨y, hy⟩
    exact SimpleGraph.Connected.mk fun a b => (h_to_y a).trans (h_to_y b).symm
  have hT'_acyc : T'.coe.IsAcyclic := by
    intro ⟨v, hv⟩ p hp
    have hno_x : ∀ w ∈ p.support, w.1 ∈ T.verts := by
      intro ⟨w, hw⟩ hwmem
      rcases hw with rfl | hwT
      · exfalso
        have huniq : ∀ a b : T'.verts, T'.coe.Adj ⟨w, Set.mem_insert w T.verts⟩ a →
            T'.coe.Adj ⟨w, Set.mem_insert w T.verts⟩ b → a = b := by
          intro ⟨a, _⟩ ⟨b, _⟩ ha hb
          have ha' : a = y := (hx_adj a).mp ha
          have hb' : b = y := (hx_adj b).mp hb
          exact Subtype.ext (ha'.trans hb'.symm)
        exact not_mem_support_of_isCycle_of_unique_adj p hp ⟨w, Set.mem_insert w T.verts⟩ huniq hwmem
      · exact hwT
    have hstep : ∀ {a b : T'.verts}, (ha : a.1 ∈ T.verts) → (hb : b.1 ∈ T.verts) →
        T'.coe.Adj a b → T.coe.Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
      intro a b ha hb h
      rcases h with hT | ⟨hax, _⟩ | ⟨_, hbx⟩
      · exact hT
      · exact absurd (hax ▸ ha) hx
      · exact absurd (hbx ▸ hb) hx
    let pT := liftWalkSub hstep p hno_x
    have hpT : pT.IsCycle := by
      have hne : pT ≠ .nil := by
        intro hnil
        have : pT.length = 0 := by rw [hnil]; rfl
        rw [length_liftWalkSub] at this
        have := hp.three_le_length; omega
      have hedges : pT.edges.Nodup := by
        have hnod := hp.edges_nodup.map (Sym2.map.injective Subtype.val_injective)
        rw [← edges_liftWalkSub hstep p hno_x] at hnod
        exact List.Nodup.of_map _ hnod
      have htail : pT.support.tail.Nodup := by
        have h1 : pT.support.tail.map Subtype.val = p.support.tail.map Subtype.val := by
          rw [List.map_tail, List.map_tail, support_liftWalkSub]
        have hnod := hp.support_nodup.map Subtype.val_injective
        rw [← h1] at hnod
        exact List.Nodup.of_map _ hnod
      exact ⟨⟨⟨hedges⟩, hne⟩, htail⟩
    exact hTree.isAcyclic pT hpT
  have hx_deg : ∀ (inst : Fintype (T'.neighborSet x)), @Subgraph.degree V G T' x inst = 1 := by
    intro inst
    have hns : T'.neighborSet x = {y} := by
      ext z; simp only [Subgraph.mem_neighborSet, Set.mem_singleton_iff]; exact hx_adj z
    change @Fintype.card (T'.neighborSet x) inst = 1
    rw [@Fintype.card_congr _ _ inst _ (Equiv.setCongr hns)]
    exact Fintype.card_unique
  have hother_deg : ∀ v ∈ T.verts, v ≠ y →
      ∀ (i1 : Fintype (T.neighborSet v)) (i2 : Fintype (T'.neighborSet v)),
        @Subgraph.degree V G T' v i2 = @Subgraph.degree V G T v i1 := by
    intro v hv hvy i1 i2
    have hns : T'.neighborSet v = T.neighborSet v := by
      ext z
      simp only [Subgraph.mem_neighborSet]
      constructor
      · intro h
        rcases h with hT | ⟨hvx, _⟩ | ⟨hvy', _⟩
        · exact hT
        · exact absurd (hvx ▸ hv) hx
        · exact absurd hvy' hvy
      · exact Or.inl
    change @Fintype.card (T'.neighborSet v) i2 = @Fintype.card (T.neighborSet v) i1
    exact @Fintype.card_congr _ _ i2 i1 (Equiv.setCongr hns)
  let L := T.verts.toFinset.filter (fun v => T.degree v = 1)
  let L' := T'.verts.toFinset.filter (fun v => T'.degree v = 1)
  have hxL' : x ∈ L' := by
    rw [Finset.mem_filter, Set.mem_toFinset]
    exact ⟨Set.mem_insert x T.verts, hx_deg _⟩
  have hsub : L.erase y ⊆ L'.erase x := by
    intro v hv
    rw [Finset.mem_erase] at hv ⊢
    rw [Finset.mem_filter, Set.mem_toFinset] at hv ⊢
    have hvx : v ≠ x := fun h => hx (h ▸ hv.2.1)
    refine ⟨hvx, Set.mem_insert_of_mem x hv.2.1, ?_⟩
    exact (hother_deg v hv.2.1 hv.1 _ _).trans hv.2.2
  have hcard : L.card ≤ L'.card := by
    have h1 : (L.erase y).card ≤ (L'.erase x).card := Finset.card_le_card hsub
    have h2 : (L'.erase x).card + 1 = L'.card := Finset.card_erase_add_one hxL'
    by_cases hyL : y ∈ L
    · have h3 : (L.erase y).card + 1 = L.card := Finset.card_erase_add_one hyL
      omega
    · rw [Finset.erase_eq_of_notMem hyL] at h1
      omega
  exact ⟨T', hverts, ⟨hT'_conn, hT'_acyc⟩, hcard⟩

theorem ls_ge_leaves_of_subtree (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (T0 : Subgraph G) (hTree : IsTree T0.coe) :
    ((T0.verts.toFinset.filter (fun v => T0.degree v = 1)).card : ℝ) ≤ Ls G := by
  suffices h : ∀ k : ℕ, ∀ T : Subgraph G, IsTree T.coe →
      Fintype.card V - T.verts.toFinset.card = k →
      ∃ T_full : Subgraph G, T_full.IsSpanning ∧ IsTree T_full.coe ∧
        (T.verts.toFinset.filter (fun v => T.degree v = 1)).card ≤
        (T_full.verts.toFinset.filter (fun v => T_full.degree v = 1)).card by
    obtain ⟨Tf, hSpan, hTr, hle⟩ := h (Fintype.card V - T0.verts.toFinset.card) T0 hTree rfl
    exact (Nat.cast_le.mpr hle).trans (ls_ge_card_leaves G Tf hSpan hTr)
  intro k
  induction k with
  | zero =>
    intro T hTr hk
    have hcard : T.verts.toFinset.card = Fintype.card V := by
      have := Finset.card_le_univ T.verts.toFinset; omega
    have huniv : T.verts.toFinset = Finset.univ :=
      Finset.eq_univ_of_card T.verts.toFinset hcard
    have hSpan : T.IsSpanning := fun v => Set.mem_toFinset.mp (huniv ▸ Finset.mem_univ v)
    exact ⟨T, hSpan, hTr, le_rfl⟩
  | succ k ih =>
    intro T hTr hk
    have hnot_univ : T.verts.toFinset ≠ Finset.univ := by
      intro heq; rw [heq, Finset.card_univ] at hk; omega
    obtain ⟨z0, hz0⟩ : ∃ z0 : V, z0 ∉ T.verts := by
      by_contra hall; push Not at hall; apply hnot_univ; ext v; simp [hall v]
    obtain ⟨⟨y0, hy0⟩⟩ := hTr.connected.nonempty
    let P (ℓ : ℕ) : Prop := ∃ y ∈ T.verts, ∃ x, x ∉ T.verts ∧ ∃ p : G.Walk y x, p.length = ℓ
    have hPex : ∃ ℓ, P ℓ := by
      obtain ⟨p⟩ := hG y0 z0
      exact ⟨p.length, y0, hy0, z0, hz0, p, rfl⟩
    let ℓ := Nat.find hPex
    obtain ⟨y, hy, x, hx, p, hplen⟩ := Nat.find_spec hPex
    have hmin : ∀ ℓ' < ℓ, ¬ P ℓ' := fun ℓ' hlt => Nat.find_min hPex hlt
    have hex_edge : ∃ y' ∈ T.verts, ∃ x', x' ∉ T.verts ∧ G.Adj x' y' := by
      cases p with
      | nil => exact absurd hy hx
      | @cons _ u _ hadj rest =>
        by_cases hu : u ∈ T.verts
        · exfalso; exact hmin rest.length (by simp at hplen; omega) ⟨u, hu, x, hx, rest, rfl⟩
        · exact ⟨y, hy, u, hu, hadj.symm⟩
    obtain ⟨y', hy', x', hx', hadj'⟩ := hex_edge
    obtain ⟨T', hverts', hTr', hle'⟩ := extend_tree_one_step G T hTr x' y' hx' hy' hadj'
    have hcard' : T'.verts.toFinset.card = T.verts.toFinset.card + 1 := by
      have heq : T'.verts.toFinset = insert x' T.verts.toFinset := by ext v; simp [hverts']
      rw [heq, Finset.card_insert_of_notMem (by simpa using hx')]
    have hk' : Fintype.card V - T'.verts.toFinset.card = k := by omega
    obtain ⟨Tf, hSpan, hTrf, hlef⟩ := ih T' hTr' hk'
    exact ⟨Tf, hSpan, hTrf, hle'.trans hlef⟩

end WOWII190
