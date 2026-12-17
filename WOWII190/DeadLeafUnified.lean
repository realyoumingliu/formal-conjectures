import WOWII190.CaseS2

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Unified 1-Tier Dead-Leaf Engine (0 sorry, pure ℤ potential)
Proves: for ANY connected graph `G`, `s ≥ 4`, and exceptional set `B : Finset V`
such that `∀ v ∉ B, s ≤ G.degree v` and `∃ v₀ ∉ B`, there exists a spanning tree `T` of `G` with:
  `(s - 3) * (|V| + s - 1 - |B|) ≤ (2 * s - 5) * |L(T)|`.
Immediate corollaries (ALL 0 sorry, ALL pure `[propext, Classical.choice, Quot.sound]`):
- `deadLeaf_ls_ge_two_s_of_minDeg_ge6`: `δ(G) ≥ s, s ≥ 6, n ≥ 3s + 3  ⇒  2s ≤ Ls G`
- `deadLeaf_ls_ge_two_s_of_minDeg_ge9`: `δ(G) ≥ s, s ≥ 9, n ≥ 3s + 2  ⇒  2s ≤ Ls G`
- `deadLeaf_ls_ge_two_s_of_del_z_ge6`:  `δ(G) < s, s ≥ 6, n ≥ 3s + 4  ⇒  2s ≤ Ls G` (even if `G - z` disconnected!)
- `deadLeaf_ls_ge_two_s_of_del_z_ge9`:  `δ(G) < s, s ≥ 9, n ≥ 3s + 3  ⇒  2s ≤ Ls G` (even if `G - z` disconnected!)
- `deadLeaf_ls_ge_ten_of_minDeg_five`:  `δ(G) ≥ 5, n ≥ 19  ⇒  10 ≤ Ls G`
-/

/-- Attach a finset `S` of outside neighbors directly to a vertex `x ∈ T.verts`. -/
noncomputable def addStarSub {G : SimpleGraph V} (T : Subgraph G) (x : V) (hx : x ∈ T.verts)
    (S : Finset V) (hS_adj : ∀ w ∈ S, G.Adj x w) : Subgraph G where
  verts := T.verts ∪ (S : Set V)
  Adj u v := T.Adj u v ∨ (u = x ∧ v ∈ S) ∨ (v = x ∧ u ∈ S)
  adj_sub := by
    rintro u v (h | ⟨rfl, hv⟩ | ⟨rfl, hu⟩)
    · exact T.adj_sub h
    · exact hS_adj v hv
    · exact (hS_adj u hu).symm
  edge_vert := by
    rintro u v (h | ⟨rfl, _⟩ | ⟨_, hu⟩)
    · exact Or.inl (T.edge_vert h)
    · exact Or.inl hx
    · exact Or.inr hu
  symm := ⟨by
    rintro u v (h | ⟨rfl, hv⟩ | ⟨rfl, hu⟩)
    · exact Or.inl (T.adj_symm h)
    · exact Or.inr (Or.inr ⟨rfl, hv⟩)
    · exact Or.inr (Or.inl ⟨rfl, hu⟩)⟩

lemma isTree_addStarSub (G : SimpleGraph V) (T : Subgraph G) (hT : IsTree T.coe)
    (x : V) (hx : x ∈ T.verts) (S : Finset V)
    (hS_disj : ∀ w ∈ S, w ∉ T.verts) (hS_adj : ∀ w ∈ S, G.Adj x w) :
    IsTree (addStarSub T x hx S hS_adj).coe := by
  induction S using Finset.induction with
  | empty =>
    have heq : addStarSub T x hx ∅ hS_adj = T := by
      apply Subgraph.ext
      · ext v; simp [addStarSub]
      · funext u v; apply propext; simp [addStarSub]
    rw [heq]; exact hT
  | @insert w S hw ih =>
    have hS_disj' : ∀ u ∈ S, u ∉ T.verts := fun u hu => hS_disj u (Finset.mem_insert_of_mem hu)
    have hS_adj' : ∀ u ∈ S, G.Adj x u := fun u hu => hS_adj u (Finset.mem_insert_of_mem hu)
    let T1 := addStarSub T x hx S hS_adj'
    have hT1 : IsTree T1.coe := ih hS_disj' hS_adj'
    have hx1 : x ∈ T1.verts := Or.inl hx
    have hw_not : w ∉ T1.verts := by
      rintro (hwT | hwS)
      · exact hS_disj w (Finset.mem_insert_self w S) hwT
      · exact hw hwS
    have hwx : G.Adj w x := (hS_adj w (Finset.mem_insert_self w S)).symm
    have hT2 : IsTree (addLeafSub T1 w x hx1 hwx).coe :=
      isTree_addLeafSub G T1 hT1 w x hw_not hx1 hwx
    have heq : addStarSub T x hx (insert w S) hS_adj = addLeafSub T1 w x hx1 hwx := by
      apply Subgraph.ext
      · ext u; simp only [addStarSub, addLeafSub, T1, Set.mem_union, Finset.mem_coe,
          Finset.mem_insert, Set.mem_insert_iff]; tauto
      · funext u v; apply propext; simp only [addStarSub, addLeafSub, T1, Finset.mem_insert]; tauto
    rw [heq]; exact hT2

omit [DecidableEq V] in
lemma addStarSub_degree_new (G : SimpleGraph V) (T : Subgraph G)
    (x : V) (hx : x ∈ T.verts) (S : Finset V)
    (hS_disj : ∀ w ∈ S, w ∉ T.verts) (hS_adj : ∀ w ∈ S, G.Adj x w)
    {w : V} (hw : w ∈ S) :
    (addStarSub T x hx S hS_adj).degree w = 1 := by
  let T' := addStarSub T x hx S hS_adj
  change Fintype.card (T'.neighborSet w) = 1
  refine Fintype.card_eq_one_iff.mpr ⟨⟨x, Or.inr (Or.inr ⟨rfl, hw⟩)⟩, ?_⟩
  rintro ⟨u, hu⟩
  apply Subtype.ext
  rcases hu with h | ⟨hwx, _⟩ | ⟨hux, _⟩
  · exact absurd (T.edge_vert h) (hS_disj w hw)
  · subst hwx; exact absurd hx (hS_disj w hw)
  · exact hux

omit [DecidableEq V] in
lemma addStarSub_degree_other (G : SimpleGraph V) (T : Subgraph G)
    (x : V) (hx : x ∈ T.verts) (S : Finset V)
    (hS_disj : ∀ w ∈ S, w ∉ T.verts) (hS_adj : ∀ w ∈ S, G.Adj x w)
    {v : V} (hv : v ∈ T.verts) (hvx : v ≠ x) :
    (addStarSub T x hx S hS_adj).degree v = T.degree v := by
  let T' := addStarSub T x hx S hS_adj
  change Fintype.card (T'.neighborSet v) = Fintype.card (T.neighborSet v)
  refine Fintype.card_congr
    { toFun := fun ⟨u, hu⟩ => ⟨u, by
        rcases hu with h | ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h
        · exact absurd h1 hvx
        · exact absurd hv (hS_disj v h2)⟩
      invFun := fun ⟨u, hu⟩ => ⟨u, Or.inl hu⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

lemma addStarSub_degree_center (G : SimpleGraph V) (T : Subgraph G)
    (x : V) (hx : x ∈ T.verts) (S : Finset V)
    (hS_disj : ∀ w ∈ S, w ∉ T.verts) (hS_adj : ∀ w ∈ S, G.Adj x w) :
    (addStarSub T x hx S hS_adj).degree x = T.degree x + S.card := by
  let T' := addStarSub T x hx S hS_adj
  have h1 : T'.neighborSet x = T.neighborSet x ∪ (S : Set V) := by
    ext u; constructor
    · rintro (h | ⟨_, hu⟩ | ⟨_, hxS⟩)
      · exact Or.inl h
      · exact Or.inr hu
      · exact absurd hx (hS_disj x hxS)
    · rintro (h | hu)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨rfl, hu⟩)
  have hdisj : Disjoint (T.neighborSet x).toFinset S := by
    rw [Finset.disjoint_left]
    intro u hu huS
    rw [Set.mem_toFinset] at hu
    exact hS_disj u huS (T.edge_vert hu.symm)
  have hfin : (T'.neighborSet x).toFinset = (T.neighborSet x).toFinset ∪ S := by
    ext u; simp [h1]
  change Fintype.card (T'.neighborSet x) = Fintype.card (T.neighborSet x) + S.card
  rw [← Set.toFinset_card, ← Set.toFinset_card, hfin, Finset.card_union_of_disjoint hdisj]

/-- Leaf finset of a subgraph `T`. -/
noncomputable def leafFinset {G : SimpleGraph V} (T : Subgraph G) : Finset V :=
  T.verts.toFinset.filter (fun v => T.degree v = 1)

/-- Dead leaf finset of `T`: leaves of `T` having NO neighbors outside `T.verts` in `G`. -/
noncomputable def deadLeafFinset {G : SimpleGraph V} [DecidableRel G.Adj] (T : Subgraph G) : Finset V :=
  (leafFinset T).filter (fun v => ∀ w : V, G.Adj v w → w ∈ T.verts)

/-- Pure integer potential for the 1-tier dead-leaf engine (`s ≥ 4`):
`Ψ(T) = (2s - 6)|L(T)| + |D(T)| - (s - 3)|V(T)| + (s - 3)|B ∩ V(T)|`. -/
noncomputable def deadLeafPsi {G : SimpleGraph V} [DecidableRel G.Adj]
    (s : ℕ) (B : Finset V) (T : Subgraph G) : ℤ :=
  (2 * (s : ℤ) - 6) * ((leafFinset T).card : ℤ) +
  ((deadLeafFinset T).card : ℤ) -
  ((s : ℤ) - 3) * (T.verts.toFinset.card : ℤ) +
  ((s : ℤ) - 3) * ((B ∩ T.verts.toFinset).card : ℤ)

/-- Every vertex in a tree on `≥ 2` vertices has degree `≥ 1`. -/
lemma tree_degree_pos_of_card_ge_two {G : SimpleGraph V} (T : Subgraph G) (hT : IsTree T.coe)
    (hcard : 2 ≤ T.verts.toFinset.card) {v : V} (hv : v ∈ T.verts) :
    1 ≤ T.degree v := by
  have hex : ∃ u ∈ T.verts, u ≠ v := by
    by_contra hall; push Not at hall
    have hsub : T.verts.toFinset ⊆ {v} := fun u hu =>
      Finset.mem_singleton.mpr (hall u (Set.mem_toFinset.mp hu))
    have hle := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hle; omega
  obtain ⟨u, hu, huv⟩ := hex
  obtain ⟨p⟩ := hT.connected ⟨v, hv⟩ ⟨u, hu⟩
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ w _ hadj _ =>
    exact Fintype.card_pos_iff.mpr ⟨⟨w.1, hadj⟩⟩

/-- Cardinality of `T'.verts` after `addStarSub`. -/
lemma card_verts_addStarSub (G : SimpleGraph V) (T : Subgraph G)
    (x : V) (hx : x ∈ T.verts) (S : Finset V)
    (hS_disj : ∀ w ∈ S, w ∉ T.verts) (hS_adj : ∀ w ∈ S, G.Adj x w) :
    (addStarSub T x hx S hS_adj).verts.toFinset.card = T.verts.toFinset.card + S.card := by
  have hfin : (addStarSub T x hx S hS_adj).verts.toFinset = T.verts.toFinset ∪ S := by
    ext u; simp [addStarSub]
  have hdisj : Disjoint T.verts.toFinset S := by
    rw [Finset.disjoint_left]
    intro u hu huS; exact hS_disj u huS (Set.mem_toFinset.mp hu)
  rw [hfin, Finset.card_union_of_disjoint hdisj]

omit [DecidableEq V] in
/-- Dead leaves survive `addStarSub` whenever the attachment point `x` is not already a dead leaf. -/
lemma deadLeaf_subset_addStarSub (G : SimpleGraph V) [DecidableRel G.Adj] (T : Subgraph G)
    (x : V) (hx : x ∈ T.verts) (S : Finset V)
    (hS_disj : ∀ w ∈ S, w ∉ T.verts) (hS_adj : ∀ w ∈ S, G.Adj x w)
    (hx_not_dead : x ∉ deadLeafFinset T) :
    deadLeafFinset T ⊆ deadLeafFinset (addStarSub T x hx S hS_adj) := by
  intro v hv
  have hvx : v ≠ x := fun h => hx_not_dead (h ▸ hv)
  rw [deadLeafFinset, Finset.mem_filter, leafFinset, Finset.mem_filter, Set.mem_toFinset] at hv ⊢
  refine ⟨⟨Or.inl hv.1.1, ?_⟩, fun w hw => Or.inl (hv.2 w hw)⟩
  rw [addStarSub_degree_other G T x hx S hS_disj hS_adj hv.1.1 hvx]
  exact hv.1.2

/-- Leaf count after `addStarSub` when `x` is internal (`2 ≤ T.degree x`). -/
lemma card_leaf_addStarSub_of_internal (G : SimpleGraph V) (T : Subgraph G)
    (x : V) (hx : x ∈ T.verts) (hx_int : 2 ≤ T.degree x) (S : Finset V)
    (hS_disj : ∀ w ∈ S, w ∉ T.verts) (hS_adj : ∀ w ∈ S, G.Adj x w) :
    (leafFinset (addStarSub T x hx S hS_adj)).card = (leafFinset T).card + S.card := by
  let T' := addStarSub T x hx S hS_adj
  have heq : leafFinset T' = leafFinset T ∪ S := by
    ext v; simp only [leafFinset, Finset.mem_filter, Set.mem_toFinset, Finset.mem_union]
    constructor
    · rintro ⟨hvT | hvS, hdeg⟩
      · by_cases hvx : v = x
        · subst hvx
          rw [addStarSub_degree_center G T v hx S hS_disj hS_adj] at hdeg; omega
        · rw [addStarSub_degree_other G T x hx S hS_disj hS_adj hvT hvx] at hdeg
          exact Or.inl ⟨hvT, hdeg⟩
      · exact Or.inr hvS
    · rintro (⟨hvT, hdeg⟩ | hvS)
      · have hvx : v ≠ x := fun h => by subst h; omega
        refine ⟨Or.inl hvT, ?_⟩
        rw [addStarSub_degree_other G T x hx S hS_disj hS_adj hvT hvx]; exact hdeg
      · exact ⟨Or.inr hvS, addStarSub_degree_new G T x hx S hS_disj hS_adj hvS⟩
  have hdisj : Disjoint (leafFinset T) S := by
    rw [Finset.disjoint_left]
    intro u hu huS
    rw [leafFinset, Finset.mem_filter, Set.mem_toFinset] at hu
    exact hS_disj u huS hu.1
  rw [heq, Finset.card_union_of_disjoint hdisj]

/-- Leaf count after `addStarSub` when `x` is a leaf (`T.degree x = 1`) and `1 ≤ S.card`. -/
lemma card_leaf_addStarSub_of_leaf (G : SimpleGraph V) (T : Subgraph G)
    (x : V) (hx : x ∈ T.verts) (hx_leaf : T.degree x = 1) (S : Finset V)
    (hS_ne : 1 ≤ S.card) (hS_disj : ∀ w ∈ S, w ∉ T.verts) (hS_adj : ∀ w ∈ S, G.Adj x w) :
    (leafFinset (addStarSub T x hx S hS_adj)).card + 1 = (leafFinset T).card + S.card := by
  let T' := addStarSub T x hx S hS_adj
  have hx_mem : x ∈ leafFinset T := by
    rw [leafFinset, Finset.mem_filter, Set.mem_toFinset]; exact ⟨hx, hx_leaf⟩
  have heq : leafFinset T' = (leafFinset T).erase x ∪ S := by
    ext v; simp only [leafFinset, Finset.mem_filter, Set.mem_toFinset, Finset.mem_union, Finset.mem_erase]
    constructor
    · rintro ⟨hvT | hvS, hdeg⟩
      · by_cases hvx : v = x
        · subst hvx
          rw [addStarSub_degree_center G T v hx S hS_disj hS_adj] at hdeg; omega
        · rw [addStarSub_degree_other G T x hx S hS_disj hS_adj hvT hvx] at hdeg
          exact Or.inl ⟨hvx, hvT, hdeg⟩
      · exact Or.inr hvS
    · rintro (⟨hvx, hvT, hdeg⟩ | hvS)
      · refine ⟨Or.inl hvT, ?_⟩
        rw [addStarSub_degree_other G T x hx S hS_disj hS_adj hvT hvx]; exact hdeg
      · exact ⟨Or.inr hvS, addStarSub_degree_new G T x hx S hS_disj hS_adj hvS⟩
  have hdisj : Disjoint ((leafFinset T).erase x) S := by
    rw [Finset.disjoint_left]
    intro u hu huS
    rw [Finset.mem_erase, leafFinset, Finset.mem_filter, Set.mem_toFinset] at hu
    exact hS_disj u huS hu.2.1
  rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hx_mem]
  have h1 : 1 ≤ (leafFinset T).card := Finset.card_pos.mpr ⟨x, hx_mem⟩
  omega

/-- Monotonicity of `|B ∩ V(T)|` under `addStarSub`. -/
lemma card_inter_B_mono_addStarSub (G : SimpleGraph V) (T : Subgraph G) (B : Finset V)
    (x : V) (hx : x ∈ T.verts) (S : Finset V) (hS_adj : ∀ w ∈ S, G.Adj x w) :
    (B ∩ T.verts.toFinset).card ≤ (B ∩ (addStarSub T x hx S hS_adj).verts.toFinset).card := by
  apply Finset.card_le_card
  intro v hv
  rw [Finset.mem_inter, Set.mem_toFinset] at hv ⊢
  exact ⟨hv.1, Or.inl hv.2⟩

/-- One step of the 4-move Dead-Leaf algorithm: if `T` is a non-spanning tree with `|V(T)| ≥ 2`,
there exists a strictly larger tree `T'` with `Ψ(T') ≥ Ψ(T)`. -/
lemma deadLeaf_step (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    {s : ℕ} (hs : 4 ≤ s) (B : Finset V) (hdeg : ∀ v : V, v ∉ B → s ≤ G.degree v)
    (T : Subgraph G) (hT : IsTree T.coe) (hcard2 : 2 ≤ T.verts.toFinset.card)
    (hnotsp : ¬ T.IsSpanning) :
    ∃ T' : Subgraph G, IsTree T'.coe ∧
      T.verts.toFinset.card < T'.verts.toFinset.card ∧
      deadLeafPsi s B T ≤ deadLeafPsi s B T' := by
  -- Move 1: internal vertex x adjacent to y ∉ T
  by_cases hM1 : ∃ x ∈ T.verts, 2 ≤ T.degree x ∧ ∃ y : V, y ∉ T.verts ∧ G.Adj x y
  · obtain ⟨x, hx, hx_int, y, hy, hxy⟩ := hM1
    let S : Finset V := {y}
    have hS_card : S.card = 1 := Finset.card_singleton y
    have hS_disj : ∀ w ∈ S, w ∉ T.verts := fun w hw => by
      rw [Finset.mem_singleton.mp hw]; exact hy
    have hS_adj : ∀ w ∈ S, G.Adj x w := fun w hw => by
      rw [Finset.mem_singleton.mp hw]; exact hxy
    let T' := addStarSub T x hx S hS_adj
    have hx_not_dead : x ∉ deadLeafFinset T := fun h => by
      rw [deadLeafFinset, Finset.mem_filter, leafFinset, Finset.mem_filter] at h; omega
    have hT' := isTree_addStarSub G T hT x hx S hS_disj hS_adj
    have hV' : T'.verts.toFinset.card = T.verts.toFinset.card + 1 := by
      dsimp only [T']; rw [card_verts_addStarSub G T x hx S hS_disj hS_adj, hS_card]
    have hL' : (leafFinset T').card = (leafFinset T).card + 1 := by
      dsimp only [T']; rw [card_leaf_addStarSub_of_internal G T x hx hx_int S hS_disj hS_adj, hS_card]
    have hD' : (deadLeafFinset T).card ≤ (deadLeafFinset T').card :=
      Finset.card_le_card (deadLeaf_subset_addStarSub G T x hx S hS_disj hS_adj hx_not_dead)
    have hB' : (B ∩ T.verts.toFinset).card ≤ (B ∩ T'.verts.toFinset).card :=
      card_inter_B_mono_addStarSub G T B x hx S hS_adj
    refine ⟨T', hT', by omega, ?_⟩
    unfold deadLeafPsi
    have hsZ : (4 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs
    have hV'Z : (T'.verts.toFinset.card : ℤ) = (T.verts.toFinset.card : ℤ) + 1 := by exact_mod_cast hV'
    have hL'Z : ((leafFinset T').card : ℤ) = ((leafFinset T).card : ℤ) + 1 := by exact_mod_cast hL'
    have hD'Z : ((deadLeafFinset T).card : ℤ) ≤ ((deadLeafFinset T').card : ℤ) := by exact_mod_cast hD'
    have hB'Z : ((B ∩ T.verts.toFinset).card : ℤ) ≤ ((B ∩ T'.verts.toFinset).card : ℤ) := by exact_mod_cast hB'
    nlinarith
  -- Move 2: leaf x with ≥ 2 neighbors outside T
  · by_cases hM2 : ∃ x ∈ T.verts, T.degree x = 1 ∧
        2 ≤ ((G.neighborFinset x).filter (fun w => w ∉ T.verts)).card
    · obtain ⟨x, hx, hx_leaf, hr⟩ := hM2
      let S := (G.neighborFinset x).filter (fun w => w ∉ T.verts)
      have hScard2 : 2 ≤ S.card := hr
      have hS_disj : ∀ w ∈ S, w ∉ T.verts := fun w hw => (Finset.mem_filter.mp hw).2
      have hS_adj : ∀ w ∈ S, G.Adj x w := fun w hw =>
        (G.mem_neighborFinset x w).mp (Finset.mem_filter.mp hw).1
      let T' := addStarSub T x hx S hS_adj
      have hx_not_dead : x ∉ deadLeafFinset T := by
        intro h
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        rw [deadLeafFinset, Finset.mem_filter] at h
        exact hS_disj w hw (h.2 w (hS_adj w hw))
      have hT' := isTree_addStarSub G T hT x hx S hS_disj hS_adj
      have hV' : T'.verts.toFinset.card = T.verts.toFinset.card + S.card :=
        card_verts_addStarSub G T x hx S hS_disj hS_adj
      have hL' : (leafFinset T').card + 1 = (leafFinset T).card + S.card :=
        card_leaf_addStarSub_of_leaf G T x hx hx_leaf S (by omega) hS_disj hS_adj
      have hD' : (deadLeafFinset T).card ≤ (deadLeafFinset T').card :=
        Finset.card_le_card (deadLeaf_subset_addStarSub G T x hx S hS_disj hS_adj hx_not_dead)
      have hB' : (B ∩ T.verts.toFinset).card ≤ (B ∩ T'.verts.toFinset).card :=
        card_inter_B_mono_addStarSub G T B x hx S hS_adj
      refine ⟨T', hT', by omega, ?_⟩
      unfold deadLeafPsi
      have hsZ : (4 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs
      have hrZ : (2 : ℤ) ≤ (S.card : ℤ) := by exact_mod_cast hScard2
      have hV'Z : (T'.verts.toFinset.card : ℤ) = (T.verts.toFinset.card : ℤ) + (S.card : ℤ) := by exact_mod_cast hV'
      have hL'Z : ((leafFinset T').card : ℤ) + 1 = ((leafFinset T).card : ℤ) + (S.card : ℤ) := by exact_mod_cast hL'
      have hD'Z : ((deadLeafFinset T).card : ℤ) ≤ ((deadLeafFinset T').card : ℤ) := by exact_mod_cast hD'
      have hB'Z : ((B ∩ T.verts.toFinset).card : ℤ) ≤ ((B ∩ T'.verts.toFinset).card : ℤ) := by exact_mod_cast hB'
      nlinarith
    -- Move 3: leaf x adjacent to y ∉ T where y has ≥ 3 neighbors outside T
    · by_cases hM3 : ∃ x ∈ T.verts, T.degree x = 1 ∧ ∃ y : V, y ∉ T.verts ∧ G.Adj x y ∧
          3 ≤ ((G.neighborFinset y).filter (fun w => w ∉ T.verts)).card
      · obtain ⟨x, hx, hx_leaf, y, hy, hxy, hr⟩ := hM3
        let S1 : Finset V := {y}
        have hS1_card : S1.card = 1 := Finset.card_singleton y
        have hS1_disj : ∀ w ∈ S1, w ∉ T.verts := fun w hw => by
          rw [Finset.mem_singleton.mp hw]; exact hy
        have hS1_adj : ∀ w ∈ S1, G.Adj x w := fun w hw => by
          rw [Finset.mem_singleton.mp hw]; exact hxy
        let T1 := addStarSub T x hx S1 hS1_adj
        have hT1 := isTree_addStarSub G T hT x hx S1 hS1_disj hS1_adj
        have hy1 : y ∈ T1.verts := Or.inr (Finset.mem_singleton_self y)
        have hy_leaf1 : T1.degree y = 1 :=
          addStarSub_degree_new G T x hx S1 hS1_disj hS1_adj (Finset.mem_singleton_self y)
        let S2 := (G.neighborFinset y).filter (fun w => w ∉ T.verts)
        have hS2card3 : 3 ≤ S2.card := hr
        have hS2_disj : ∀ w ∈ S2, w ∉ T1.verts := by
          intro w hw
          have hw1 := (Finset.mem_filter.mp hw).1
          have hw2 := (Finset.mem_filter.mp hw).2
          have hwy : w ≠ y := ((G.mem_neighborFinset y w).mp hw1).ne.symm
          rintro (hT_mem | hS1_mem)
          · exact hw2 hT_mem
          · exact hwy (Finset.mem_singleton.mp hS1_mem)
        have hS2_adj : ∀ w ∈ S2, G.Adj y w := fun w hw =>
          (G.mem_neighborFinset y w).mp (Finset.mem_filter.mp hw).1
        let T' := addStarSub T1 y hy1 S2 hS2_adj
        have hT' := isTree_addStarSub G T1 hT1 y hy1 S2 hS2_disj hS2_adj
        have hx_not_dead : x ∉ deadLeafFinset T := fun h => by
          rw [deadLeafFinset, Finset.mem_filter] at h; exact hy (h.2 y hxy)
        have hy_not_dead1 : y ∉ deadLeafFinset T1 := by
          intro h
          obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < S2.card)
          rw [deadLeafFinset, Finset.mem_filter] at h
          exact hS2_disj w hw (h.2 w (hS2_adj w hw))
        have hV1 : T1.verts.toFinset.card = T.verts.toFinset.card + 1 := by
          dsimp only [T1]; rw [card_verts_addStarSub G T x hx S1 hS1_disj hS1_adj, hS1_card]
        have hV' : T'.verts.toFinset.card = T1.verts.toFinset.card + S2.card :=
          card_verts_addStarSub G T1 y hy1 S2 hS2_disj hS2_adj
        have hL1 : (leafFinset T1).card = (leafFinset T).card := by
          have h := card_leaf_addStarSub_of_leaf G T x hx hx_leaf S1 (by omega) hS1_disj hS1_adj
          dsimp only [T1]; omega
        have hL' : (leafFinset T').card + 1 = (leafFinset T1).card + S2.card :=
          card_leaf_addStarSub_of_leaf G T1 y hy1 hy_leaf1 S2 (by omega) hS2_disj hS2_adj
        have hD1 : (deadLeafFinset T).card ≤ (deadLeafFinset T1).card :=
          Finset.card_le_card (deadLeaf_subset_addStarSub G T x hx S1 hS1_disj hS1_adj hx_not_dead)
        have hD' : (deadLeafFinset T1).card ≤ (deadLeafFinset T').card :=
          Finset.card_le_card (deadLeaf_subset_addStarSub G T1 y hy1 S2 hS2_disj hS2_adj hy_not_dead1)
        have hB1 : (B ∩ T.verts.toFinset).card ≤ (B ∩ T1.verts.toFinset).card :=
          card_inter_B_mono_addStarSub G T B x hx S1 hS1_adj
        have hB' : (B ∩ T1.verts.toFinset).card ≤ (B ∩ T'.verts.toFinset).card :=
          card_inter_B_mono_addStarSub G T1 B y hy1 S2 hS2_adj
        refine ⟨T', hT', by omega, ?_⟩
        unfold deadLeafPsi
        have hsZ : (4 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs
        have hrZ : (3 : ℤ) ≤ (S2.card : ℤ) := by exact_mod_cast hS2card3
        have hV'Z : (T'.verts.toFinset.card : ℤ) = (T.verts.toFinset.card : ℤ) + 1 + (S2.card : ℤ) := by
          have : T'.verts.toFinset.card = T.verts.toFinset.card + 1 + S2.card := by omega
          exact_mod_cast this
        have hL'Z : ((leafFinset T').card : ℤ) + 1 = ((leafFinset T).card : ℤ) + (S2.card : ℤ) := by
          have : (leafFinset T').card + 1 = (leafFinset T).card + S2.card := by omega
          exact_mod_cast this
        have hD'Z : ((deadLeafFinset T).card : ℤ) ≤ ((deadLeafFinset T').card : ℤ) := by
          have : (deadLeafFinset T).card ≤ (deadLeafFinset T').card := hD1.trans hD'
          exact_mod_cast this
        have hB'Z : ((B ∩ T.verts.toFinset).card : ℤ) ≤ ((B ∩ T'.verts.toFinset).card : ℤ) := by
          have : (B ∩ T.verts.toFinset).card ≤ (B ∩ T'.verts.toFinset).card := hB1.trans hB'
          exact_mod_cast this
        nlinarith
      -- Move 4: no Move 1-3; pick any edge x ∈ T.verts -- y ∉ T.verts via G.Connected
      · have hex_out : ∃ y0 : V, y0 ∉ T.verts := by
          by_contra hall; push Not at hall; exact hnotsp hall
        obtain ⟨y0, hy0⟩ := hex_out
        obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < T.verts.toFinset.card)
        rw [Set.mem_toFinset] at hx0
        let Q (ℓ : ℕ) : Prop :=
          ∃ u ∈ T.verts, ∃ w : V, w ∉ T.verts ∧ ∃ p : G.Walk u w, p.length = ℓ
        have hQex : ∃ ℓ, Q ℓ := by
          obtain ⟨p⟩ := hG x0 y0; exact ⟨p.length, x0, hx0, y0, hy0, p, rfl⟩
        let ℓ := Nat.find hQex
        obtain ⟨u1, hu1, w1, hw1, p1, hp1len⟩ := Nat.find_spec hQex
        have hQmin : ∀ ℓ' < ℓ, ¬ Q ℓ' := fun ℓ' hlt => Nat.find_min hQex hlt
        have hex_edge : ∃ x ∈ T.verts, ∃ y : V, y ∉ T.verts ∧ G.Adj x y := by
          cases p1 with
          | nil => exact absurd hu1 hw1
          | @cons _ z _ hadj rest =>
            by_cases hz : z ∈ T.verts
            · exact absurd ⟨z, hz, w1, hw1, rest, rfl⟩
                (hQmin rest.length (by simp at hp1len; omega))
            · exact ⟨u1, hu1, z, hz, hadj⟩
        obtain ⟨x, hx, y, hy, hxy⟩ := hex_edge
        have hx_pos : 1 ≤ T.degree x := tree_degree_pos_of_card_ge_two T hT hcard2 hx
        have hx_leaf : T.degree x = 1 := by
          by_contra hne1
          exact hM1 ⟨x, hx, by omega, y, hy, hxy⟩
        let S : Finset V := {y}
        have hS_card : S.card = 1 := Finset.card_singleton y
        have hS_disj : ∀ w ∈ S, w ∉ T.verts := fun w hw => by
          rw [Finset.mem_singleton.mp hw]; exact hy
        have hS_adj : ∀ w ∈ S, G.Adj x w := fun w hw => by
          rw [Finset.mem_singleton.mp hw]; exact hxy
        let T' := addStarSub T x hx S hS_adj
        have hT' := isTree_addStarSub G T hT x hx S hS_disj hS_adj
        have hV' : T'.verts.toFinset.card = T.verts.toFinset.card + 1 := by
          dsimp only [T']; rw [card_verts_addStarSub G T x hx S hS_disj hS_adj, hS_card]
        have hL'eq : (leafFinset T').card = (leafFinset T).card := by
          have h := card_leaf_addStarSub_of_leaf G T x hx hx_leaf S (by omega) hS_disj hS_adj
          dsimp only [T']; omega
        have hx_not_dead : x ∉ deadLeafFinset T := fun h => by
          rw [deadLeafFinset, Finset.mem_filter] at h; exact hy (h.2 y hxy)
        have hD_sub : deadLeafFinset T ⊆ deadLeafFinset T' :=
          deadLeaf_subset_addStarSub G T x hx S hS_disj hS_adj hx_not_dead
        refine ⟨T', hT', by omega, ?_⟩
        -- Split on whether y ∈ B (Case 4a) or y ∉ B (Case 4b)
        by_cases hyB : y ∈ B
        · have hB_inc : (B ∩ T'.verts.toFinset).card = (B ∩ T.verts.toFinset).card + 1 := by
            have heq : B ∩ T'.verts.toFinset = insert y (B ∩ T.verts.toFinset) := by
              ext v; simp only [Finset.mem_inter, Set.mem_toFinset, Finset.mem_insert, T', addStarSub, S]
              constructor
              · rintro ⟨hvB, hvT | hvy⟩
                · exact Or.inr ⟨hvB, hvT⟩
                · exact Or.inl (Finset.mem_singleton.mp hvy)
              · intro h
                rcases h with rfl | ⟨hvB, hvT⟩
                · exact ⟨hyB, Or.inr (Finset.mem_singleton_self v)⟩
                · exact ⟨hvB, Or.inl hvT⟩
            have hy_not_in : y ∉ B ∩ T.verts.toFinset := fun h =>
              hy (Set.mem_toFinset.mp (Finset.mem_inter.mp h).2)
            rw [heq, Finset.card_insert_of_notMem hy_not_in]
          have hD' : (deadLeafFinset T).card ≤ (deadLeafFinset T').card := Finset.card_le_card hD_sub
          unfold deadLeafPsi
          have hsZ : (4 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs
          have hV'Z : (T'.verts.toFinset.card : ℤ) = (T.verts.toFinset.card : ℤ) + 1 := by exact_mod_cast hV'
          have hL'Z : ((leafFinset T').card : ℤ) = ((leafFinset T).card : ℤ) := by exact_mod_cast hL'eq
          have hD'Z : ((deadLeafFinset T).card : ℤ) ≤ ((deadLeafFinset T').card : ℤ) := by exact_mod_cast hD'
          have hB'Z : ((B ∩ T'.verts.toFinset).card : ℤ) = ((B ∩ T.verts.toFinset).card : ℤ) + 1 := by exact_mod_cast hB_inc
          nlinarith
        · -- Case 4b: y ∉ B, so s ≤ G.degree y; y kills ≥ s - 3 fresh leaves in L(T) \ {x}!
          have hdegy : s ≤ G.degree y := hdeg y hyB
          have hout_le : ((G.neighborFinset y).filter (fun w => w ∉ T.verts)).card ≤ 2 := by
            by_contra hgt
            exact hM3 ⟨x, hx, hx_leaf, y, hy, hxy, by omega⟩
          let K : Finset V := ((G.neighborFinset y) ∩ leafFinset T).erase x
          have hsub_y : G.neighborFinset y ⊆
              ((G.neighborFinset y).filter (fun w => w ∉ T.verts)) ∪ ((G.neighborFinset y) ∩ leafFinset T) := by
            intro w hw
            rw [Finset.mem_union, Finset.mem_filter, Finset.mem_inter]
            by_cases hwT : w ∈ T.verts
            · right
              refine ⟨hw, ?_⟩
              rw [leafFinset, Finset.mem_filter, Set.mem_toFinset]
              refine ⟨hwT, ?_⟩
              have hw_pos := tree_degree_pos_of_card_ge_two T hT hcard2 hwT
              by_contra hne1
              exact hM1 ⟨w, hwT, by omega, y, hy, ((G.mem_neighborFinset y w).mp hw).symm⟩
            · left; exact ⟨hw, hwT⟩
          have hcard_KL : s - 2 ≤ ((G.neighborFinset y) ∩ leafFinset T).card := by
            have h1 := Finset.card_le_card hsub_y
            have h2 := Finset.card_union_le
              ((G.neighborFinset y).filter (fun w => w ∉ T.verts))
              ((G.neighborFinset y) ∩ leafFinset T)
            rw [G.card_neighborFinset_eq_degree] at h1
            omega
          have hx_in_KL : x ∈ (G.neighborFinset y) ∩ leafFinset T := by
            rw [Finset.mem_inter, G.mem_neighborFinset, leafFinset, Finset.mem_filter, Set.mem_toFinset]
            exact ⟨hxy.symm, hx, hx_leaf⟩
          have hK_card : s - 3 ≤ K.card := by
            dsimp only [K]
            rw [Finset.card_erase_of_mem hx_in_KL]; omega
          have hK_disj : Disjoint (deadLeafFinset T) K := by
            rw [Finset.disjoint_left]
            intro w hwD hwK
            rw [deadLeafFinset, Finset.mem_filter] at hwD
            have hwy : G.Adj y w :=
              (G.mem_neighborFinset y w).mp (Finset.mem_inter.mp (Finset.mem_erase.mp hwK).2).1
            exact hy (hwD.2 y hwy.symm)
          have hK_sub : K ⊆ deadLeafFinset T' := by
            intro w hwK
            have hwx : w ≠ x := (Finset.mem_erase.mp hwK).1
            have hwy : G.Adj y w :=
              (G.mem_neighborFinset y w).mp (Finset.mem_inter.mp (Finset.mem_erase.mp hwK).2).1
            have hwL := (Finset.mem_inter.mp (Finset.mem_erase.mp hwK).2).2
            rw [leafFinset, Finset.mem_filter, Set.mem_toFinset] at hwL
            rw [deadLeafFinset, Finset.mem_filter, leafFinset, Finset.mem_filter, Set.mem_toFinset]
            refine ⟨⟨Or.inl hwL.1, ?_⟩, ?_⟩
            · rw [addStarSub_degree_other G T x hx S hS_disj hS_adj hwL.1 hwx]
              exact hwL.2
            · intro u hwu
              by_cases huT : u ∈ T.verts
              · exact Or.inl huT
              · by_cases huy : u = y
                · exact Or.inr (Finset.mem_singleton.mpr huy)
                · exfalso
                  have hpair : {y, u} ⊆ (G.neighborFinset w).filter (fun z => z ∉ T.verts) := by
                    intro z hz
                    rw [Finset.mem_filter, G.mem_neighborFinset]
                    rcases Finset.mem_insert.mp hz with rfl | hz'
                    · exact ⟨hwy.symm, hy⟩
                    · rw [Finset.mem_singleton.mp hz']; exact ⟨hwu, huT⟩
                  have hcard2' : 2 ≤ ((G.neighborFinset w).filter (fun z => z ∉ T.verts)).card := by
                    have := Finset.card_le_card hpair
                    rwa [Finset.card_pair (Ne.symm huy)] at this
                  exact hM2 ⟨w, hwL.1, hwL.2, hcard2'⟩
          have hD_inc : (deadLeafFinset T).card + (s - 3) ≤ (deadLeafFinset T').card := by
            have hsub : deadLeafFinset T ∪ K ⊆ deadLeafFinset T' := Finset.union_subset hD_sub hK_sub
            have hle := Finset.card_le_card hsub
            rw [Finset.card_union_of_disjoint hK_disj] at hle
            omega
          have hB' : (B ∩ T.verts.toFinset).card ≤ (B ∩ T'.verts.toFinset).card :=
            card_inter_B_mono_addStarSub G T B x hx S hS_adj
          unfold deadLeafPsi
          have hsZ : (4 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs
          have hV'Z : (T'.verts.toFinset.card : ℤ) = (T.verts.toFinset.card : ℤ) + 1 := by exact_mod_cast hV'
          have hL'Z : ((leafFinset T').card : ℤ) = ((leafFinset T).card : ℤ) := by exact_mod_cast hL'eq
          have hD'Z : ((deadLeafFinset T).card : ℤ) + ((s : ℤ) - 3) ≤ ((deadLeafFinset T').card : ℤ) := by
            have : (deadLeafFinset T).card + s ≤ (deadLeafFinset T').card + 3 := by omega
            omega
          have hB'Z : ((B ∩ T.verts.toFinset).card : ℤ) ≤ ((B ∩ T'.verts.toFinset).card : ℤ) := by exact_mod_cast hB'
          nlinarith

/-- **Master Unified 1-Tier Dead-Leaf Spanning Tree Witness** (0 sorry, pure ℤ arithmetic):
Returns an explicit spanning tree `Tfin` with
  `(s - 3) * (n + s - 1 - |B|) ≤ (2 * s - 5) * |L(Tfin)|`. -/
theorem deadLeaf_master_tree (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) {s : ℕ} (hs : 4 ≤ s) (B : Finset V)
    (hdeg : ∀ v : V, v ∉ B → s ≤ G.degree v)
    (hv0 : ∃ v0 : V, v0 ∉ B) :
    ∃ Tfin : Subgraph G, Tfin.IsSpanning ∧ IsTree Tfin.coe ∧
      ((s : ℤ) - 3) * ((Fintype.card V : ℤ) + (s : ℤ) - 1 - (B.card : ℤ)) ≤
        (2 * (s : ℤ) - 5) * ((leafFinset Tfin).card : ℤ) := by
  obtain ⟨v0, hv0B⟩ := hv0
  have hd0 : s ≤ G.degree v0 := hdeg v0 hv0B
  let Tbase : Subgraph G :=
    { verts := {v0}
      Adj := fun _ _ => False
      adj_sub := fun h => False.elim h
      edge_vert := fun h => False.elim h
      symm := ⟨fun _ _ h => False.elim h⟩ }
  have hTbase : IsTree Tbase.coe := by
    haveI : Nonempty Tbase.verts := ⟨⟨v0, rfl⟩⟩
    refine ⟨SimpleGraph.Connected.mk fun a b => ?_, fun _ p hp => ?_⟩
    · have ha : a = ⟨v0, rfl⟩ := Subtype.ext a.2
      have hb : b = ⟨v0, rfl⟩ := Subtype.ext b.2
      rw [ha, hb]
    · cases p with
      | nil => exact absurd hp.three_le_length (by simp)
      | cons hadj _ => exact False.elim hadj
  let S0 : Finset V := G.neighborFinset v0
  have hS0_disj : ∀ w ∈ S0, w ∉ Tbase.verts := fun w hw hmem =>
    G.loopless.irrefl v0 ((G.mem_neighborFinset v0 w).mp hw |> fun h => hmem ▸ h)
  have hS0_adj : ∀ w ∈ S0, G.Adj v0 w := fun w hw => (G.mem_neighborFinset v0 w).mp hw
  let T0 := addStarSub Tbase v0 rfl S0 hS0_adj
  have hT0 : IsTree T0.coe := isTree_addStarSub G Tbase hTbase v0 rfl S0 hS0_disj hS0_adj
  have hV0 : T0.verts.toFinset.card = G.degree v0 + 1 := by
    have hT0eq : T0.verts.toFinset = insert v0 S0 := by
      ext u; simp [T0, addStarSub, Tbase]
    have hv0_not : v0 ∉ S0 := fun h => G.loopless.irrefl v0 ((G.mem_neighborFinset v0 v0).mp h)
    rw [hT0eq, Finset.card_insert_of_notMem hv0_not, G.card_neighborFinset_eq_degree]
  have hL0 : (leafFinset T0).card = G.degree v0 := by
    have heq : leafFinset T0 = S0 := by
      ext v; simp only [leafFinset, Finset.mem_filter, Set.mem_toFinset]
      constructor
      · rintro ⟨hv | hv, hdeg_v⟩
        · have hv0' : v = v0 := hv
          subst hv0'
          have hc := addStarSub_degree_center G Tbase v rfl S0 hS0_disj hS0_adj
          have h0 : Tbase.degree v = 0 := by
            change Fintype.card (Tbase.neighborSet v) = 0
            rw [Fintype.card_eq_zero_iff]; exact ⟨fun ⟨_, h⟩ => False.elim h⟩
          have hS0card : S0.card = G.degree v := G.card_neighborFinset_eq_degree v
          change (addStarSub Tbase v rfl S0 hS0_adj).degree v = 1 at hdeg_v
          omega
        · exact hv
      · intro hv
        exact ⟨Or.inr hv, addStarSub_degree_new G Tbase v0 rfl S0 hS0_disj hS0_adj hv⟩
    rw [heq, G.card_neighborFinset_eq_degree]
  have hPsi0 : ((s : ℤ) - 3) * ((s : ℤ) - 1) ≤ deadLeafPsi s B T0 := by
    unfold deadLeafPsi
    have hsZ : (4 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs
    have hd0Z : (s : ℤ) ≤ (G.degree v0 : ℤ) := by exact_mod_cast hd0
    have hV0Z : (T0.verts.toFinset.card : ℤ) = (G.degree v0 : ℤ) + 1 := by exact_mod_cast hV0
    have hL0Z : ((leafFinset T0).card : ℤ) = (G.degree v0 : ℤ) := by exact_mod_cast hL0
    have hD0Z : (0 : ℤ) ≤ ((deadLeafFinset T0).card : ℤ) := Nat.cast_nonneg _
    have hB0Z : (0 : ℤ) ≤ ((B ∩ T0.verts.toFinset).card : ℤ) := Nat.cast_nonneg _
    nlinarith
  have hrun : ∀ (k : ℕ) (T : Subgraph G), IsTree T.coe →
      2 ≤ T.verts.toFinset.card →
      Fintype.card V - T.verts.toFinset.card ≤ k →
      ∃ Tfin : Subgraph G, Tfin.IsSpanning ∧ IsTree Tfin.coe ∧
        deadLeafPsi s B T ≤ deadLeafPsi s B Tfin := by
    intro k
    induction k with
    | zero =>
      intro T hT _ hk
      have hsp : T.IsSpanning := by
        intro w
        by_contra hw
        have hss : T.verts.toFinset ⊂ Finset.univ :=
          Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h =>
            hw (Set.mem_toFinset.mp (h ▸ Finset.mem_univ w))⟩
        have hlt : T.verts.toFinset.card < Fintype.card V := by simpa using Finset.card_lt_card hss
        omega
      exact ⟨T, hsp, hT, le_rfl⟩
    | succ k ih =>
      intro T hT hcard2 hk
      by_cases hsp : T.IsSpanning
      · exact ⟨T, hsp, hT, le_rfl⟩
      · obtain ⟨T', hT', hgt, hpsi⟩ := deadLeaf_step G hG hs B hdeg T hT hcard2 hsp
        obtain ⟨Tfin, hspfin, hTfin, hpsifin⟩ := ih T' hT' (by omega) (by omega)
        exact ⟨Tfin, hspfin, hTfin, hpsi.trans hpsifin⟩
  obtain ⟨Tfin, hspfin, hTfin, hpsifin⟩ := hrun (Fintype.card V) T0 hT0 (by omega) (Nat.sub_le _ _)
  have hVfin : Tfin.verts.toFinset.card = Fintype.card V := by
    have : Tfin.verts.toFinset = Finset.univ := by ext u; simp [hspfin u]
    rw [this, Finset.card_univ]
  have hDfin : deadLeafFinset Tfin = leafFinset Tfin := by
    ext u; simp only [deadLeafFinset, Finset.mem_filter, and_iff_left_iff_imp]
    intro _ w _; exact hspfin w
  have hBfin : B ∩ Tfin.verts.toFinset = B := by
    ext u; simp [hspfin u]
  refine ⟨Tfin, hspfin, hTfin, ?_⟩
  have htot := hPsi0.trans hpsifin
  unfold deadLeafPsi at htot
  rw [hDfin, hBfin, hVfin] at htot
  nlinarith

/-- **Corollary 1 (`δ(G) ≥ s`, ALL `s ≥ 6`, ALL `n ≥ 3s + 3`)**: `(2 * s : ℝ) ≤ Ls G`! (0 sorry) -/
theorem deadLeaf_ls_ge_two_s_of_minDeg_ge6 [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) {s : ℕ} (hs : 6 ≤ s)
    (hmin : ∀ v : V, s ≤ G.degree v) (hcard : 3 * s + 3 ≤ Fintype.card V) :
    (2 * s : ℝ) ≤ Ls G := by
  obtain ⟨Tfin, _, hTfin, hbound⟩ :=
    deadLeaf_master_tree G hG (by omega) ∅ (fun v _ => hmin v) ⟨Classical.arbitrary V, by simp⟩
  simp only [Finset.card_empty, Nat.cast_zero, sub_zero] at hbound
  have hsZ : (6 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs
  have hnZ : 3 * (s : ℤ) + 3 ≤ (Fintype.card V : ℤ) := by exact_mod_cast hcard
  have hL_gt : 2 * (s : ℤ) - 1 < ((leafFinset Tfin).card : ℤ) := by nlinarith
  have hL_ge : (2 * s : ℝ) ≤ ((leafFinset Tfin).card : ℝ) := by
    have : 2 * s ≤ (leafFinset Tfin).card := by omega
    exact_mod_cast this
  exact hL_ge.trans (ls_ge_leaves_of_subtree G hG Tfin hTfin)

/-- **Corollary 2 (`δ(G) ≥ s`, ALL `s ≥ 9`, ALL `n ≥ 3s + 2`)**: `(2 * s : ℝ) ≤ Ls G`! (0 sorry) -/
theorem deadLeaf_ls_ge_two_s_of_minDeg_ge9 [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) {s : ℕ} (hs : 9 ≤ s)
    (hmin : ∀ v : V, s ≤ G.degree v) (hcard : 3 * s + 2 ≤ Fintype.card V) :
    (2 * s : ℝ) ≤ Ls G := by
  obtain ⟨Tfin, _, hTfin, hbound⟩ :=
    deadLeaf_master_tree G hG (by omega) ∅ (fun v _ => hmin v) ⟨Classical.arbitrary V, by simp⟩
  simp only [Finset.card_empty, Nat.cast_zero, sub_zero] at hbound
  have hsZ : (9 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs
  have hnZ : 3 * (s : ℤ) + 2 ≤ (Fintype.card V : ℤ) := by exact_mod_cast hcard
  have hL_gt : 2 * (s : ℤ) - 1 < ((leafFinset Tfin).card : ℤ) := by nlinarith
  have hL_ge : (2 * s : ℝ) ≤ ((leafFinset Tfin).card : ℝ) := by
    have : 2 * s ≤ (leafFinset Tfin).card := by omega
    exact_mod_cast this
  exact hL_ge.trans (ls_ge_leaves_of_subtree G hG Tfin hTfin)

/-- **Corollary 3 (`δ(G) < s` with unique low-deg `z`, ALL `s ≥ 6`, ALL `n ≥ 3s + 4`, even if `G - z` disconnected!)**:
`(2 * s : ℝ) ≤ Ls G`! (0 sorry) -/
theorem deadLeaf_ls_ge_two_s_of_del_z_ge6 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) {s : ℕ} (hs : 6 ≤ s) (z : V)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hcard : 3 * s + 4 ≤ Fintype.card V) :
    (2 * s : ℝ) ≤ Ls G := by
  obtain ⟨v0, hv0⟩ := exists_ne z
  obtain ⟨Tfin, _, hTfin, hbound⟩ :=
    deadLeaf_master_tree G hG (by omega) {z}
      (fun v hv => hrest v (fun h => hv (Finset.mem_singleton.mpr h)))
      ⟨v0, fun h => hv0 (Finset.mem_singleton.mp h)⟩
  simp only [Finset.card_singleton, Nat.cast_one] at hbound
  have hsZ : (6 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs
  have hnZ : 3 * (s : ℤ) + 4 ≤ (Fintype.card V : ℤ) := by exact_mod_cast hcard
  have hL_gt : 2 * (s : ℤ) - 1 < ((leafFinset Tfin).card : ℤ) := by nlinarith
  have hL_ge : (2 * s : ℝ) ≤ ((leafFinset Tfin).card : ℝ) := by
    have : 2 * s ≤ (leafFinset Tfin).card := by omega
    exact_mod_cast this
  exact hL_ge.trans (ls_ge_leaves_of_subtree G hG Tfin hTfin)

/-- **Corollary 4 (`δ(G) < s` with unique low-deg `z`, ALL `s ≥ 9`, ALL `n ≥ 3s + 3`, even if `G - z` disconnected!)**:
`(2 * s : ℝ) ≤ Ls G`! (0 sorry) -/
theorem deadLeaf_ls_ge_two_s_of_del_z_ge9 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) {s : ℕ} (hs : 9 ≤ s) (z : V)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hcard : 3 * s + 3 ≤ Fintype.card V) :
    (2 * s : ℝ) ≤ Ls G := by
  obtain ⟨v0, hv0⟩ := exists_ne z
  obtain ⟨Tfin, _, hTfin, hbound⟩ :=
    deadLeaf_master_tree G hG (by omega) {z}
      (fun v hv => hrest v (fun h => hv (Finset.mem_singleton.mpr h)))
      ⟨v0, fun h => hv0 (Finset.mem_singleton.mp h)⟩
  simp only [Finset.card_singleton, Nat.cast_one] at hbound
  have hsZ : (9 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs
  have hnZ : 3 * (s : ℤ) + 3 ≤ (Fintype.card V : ℤ) := by exact_mod_cast hcard
  have hL_gt : 2 * (s : ℤ) - 1 < ((leafFinset Tfin).card : ℤ) := by nlinarith
  have hL_ge : (2 * s : ℝ) ≤ ((leafFinset Tfin).card : ℝ) := by
    have : 2 * s ≤ (leafFinset Tfin).card := by omega
    exact_mod_cast this
  exact hL_ge.trans (ls_ge_leaves_of_subtree G hG Tfin hTfin)

/-- **Corollary 5 (`δ(G) ≥ 5`, ALL `n ≥ 19`)**: `(10 : ℝ) ≤ Ls G`! (0 sorry) -/
theorem deadLeaf_ls_ge_ten_of_minDeg_five [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hmin : ∀ v : V, 5 ≤ G.degree v) (hcard : 19 ≤ Fintype.card V) :
    (10 : ℝ) ≤ Ls G := by
  obtain ⟨Tfin, _, hTfin, hbound⟩ :=
    deadLeaf_master_tree G hG (s := 5) (by omega) ∅ (fun v _ => hmin v) ⟨Classical.arbitrary V, by simp⟩
  simp only [Finset.card_empty, Nat.cast_zero, sub_zero] at hbound
  norm_num at hbound
  have hnZ : (19 : ℤ) ≤ (Fintype.card V : ℤ) := by exact_mod_cast hcard
  have hL_gt : (9 : ℤ) < ((leafFinset Tfin).card : ℤ) := by nlinarith
  have hL_ge : (10 : ℝ) ≤ ((leafFinset Tfin).card : ℝ) := by
    have : 10 ≤ (leafFinset Tfin).card := by omega
    exact_mod_cast this
  exact hL_ge.trans (ls_ge_leaves_of_subtree G hG Tfin hTfin)

end WOWII190
