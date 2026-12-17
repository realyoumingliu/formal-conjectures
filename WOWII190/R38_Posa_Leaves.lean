import WOWII190.NonOneTough
import WOWII190.DeadLeafUnified
import WOWII190.TreeExt

/-!
# `R38_Posa_Leaves.lean` — leaf-number extraction (generic, no S3-specific names)

Leaf-count corollaries used by both the MissZ cell (C) and the cell-A
longest-path variant. All statements are generic over `V`.

Inputs (all public, 0 sorry):
- `ls_ge_external_nbrs` (`NonOneTough.lean`): `|N(D₀) \ D₀| ≤ Ls G`.
- `addStarSub` / `isTree_addStarSub` / `leafFinset` (`DeadLeafUnified.lean`).
- `ls_ge_leaves_of_subtree` (`TreeExt.lean`).
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A connected graph with a vertex of degree at least 6 has leaf number at least 6.
Witness: the singleton `D₀ = {v}` has `N(D₀) \ D₀ = N(v)` of size `G.degree v ≥ 6`. -/
theorem ls_ge_six_of_degree_ge_six (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (v : V) (hdeg : 6 ≤ G.degree v) : (6 : ℝ) ≤ Ls G := by
  have hconn1 : (G.induce (({v} : Finset V) : Set V)).Connected := by
    haveI : Nonempty (({v} : Finset V) : Set V) := ⟨⟨v, by simp⟩⟩
    exact SimpleGraph.Connected.mk fun a b => by
      have ha : a = ⟨v, by simp⟩ := Subtype.ext (by simpa using a.2)
      have hb : b = ⟨v, by simp⟩ := Subtype.ext (by simpa using b.2)
      rw [ha, hb]
  have hls := ls_ge_external_nbrs G hConn {v} (Finset.singleton_nonempty v) hconn1
  have heq : Finset.univ.filter (fun w : V => w ∉ ({v} : Finset V) ∧ ∃ u ∈ ({v} : Finset V), G.Adj u w) =
      G.neighborFinset v := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      exists_eq_left, G.mem_neighborFinset]
    exact ⟨fun h => h.2, fun h => ⟨h.ne.symm, h⟩⟩
  rw [heq, G.card_neighborFinset_eq_degree] at hls
  exact (show (6 : ℝ) ≤ (G.degree v : ℝ) by exact_mod_cast hdeg).trans hls

/-- A connected graph with a 5-star `s₀`-`S₀` plus a 2-star `w₀`-`S₁` (disjoint from
`S₀ ∪ {s₀}`) has leaf number at least 6. Builds a spanning tree
`addStarSub (addStarSub Tbase s₀ … S₀) w₀ … S₁` whose leaves cover `(S₀.erase w₀) ∪ S₁`,
which has cardinality ≥ 6. -/
theorem ls_ge_six_of_star_plus_leaf_star (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (s₀ : V) (S₀ : Finset V)
    (hS₀_adj : ∀ w ∈ S₀, G.Adj s₀ w)
    (hS₀_card : 5 ≤ S₀.card)
    {w₀ : V} (hw₀ : w₀ ∈ S₀) (S₁ : Finset V)
    (hS₁_adj : ∀ u ∈ S₁, G.Adj w₀ u)
    (hS₁_disj : ∀ u ∈ S₁, u ≠ s₀ ∧ u ∉ S₀)
    (hS₁_card : 2 ≤ S₁.card) : (6 : ℝ) ≤ Ls G := by
  let Tbase : Subgraph G :=
    { verts := {s₀}, Adj := fun _ _ => False, adj_sub := False.elim, edge_vert := False.elim,
      symm := ⟨fun _ _ => False.elim⟩ }
  have hTbase : IsTree Tbase.coe := by
    haveI : Nonempty Tbase.verts := ⟨⟨s₀, rfl⟩⟩
    refine ⟨SimpleGraph.Connected.mk fun a b => ?_, fun _ p hp => ?_⟩
    · have ha : a = ⟨s₀, rfl⟩ := Subtype.ext a.2; have hb : b = ⟨s₀, rfl⟩ := Subtype.ext b.2; rw [ha, hb]
    · cases p with | nil => exact hp.ne_nil rfl | cons hadj _ => exact False.elim hadj
  have hS₀_disj : ∀ w ∈ S₀, w ∉ Tbase.verts := fun w hw hmem =>
    G.loopless.irrefl s₀ ((hmem : w = s₀) ▸ hS₀_adj w hw)
  let T0 := addStarSub Tbase s₀ rfl S₀ hS₀_adj
  have hT0 : IsTree T0.coe := isTree_addStarSub G Tbase hTbase s₀ rfl S₀ hS₀_disj hS₀_adj
  have hw₀T0 : w₀ ∈ T0.verts := Or.inr hw₀
  have hS₁_disj0 : ∀ u ∈ S₁, u ∉ T0.verts := fun u hu hm => by
    rcases hm with hEq | huS₀
    · exact (hS₁_disj u hu).1 hEq
    · exact (hS₁_disj u hu).2 huS₀
  let T1 := addStarSub T0 w₀ hw₀T0 S₁ hS₁_adj
  have hT1 : IsTree T1.coe := isTree_addStarSub G T0 hT0 w₀ hw₀T0 S₁ hS₁_disj0 hS₁_adj
  let Lset : Finset V := S₀.erase w₀ ∪ S₁
  have hL_sub : Lset ⊆ leafFinset T1 := fun u hu => by
    rw [leafFinset, Finset.mem_filter, Set.mem_toFinset]
    rcases Finset.mem_union.mp hu with hu0 | hu1
    · have huw₀ : u ≠ w₀ := (Finset.mem_erase.mp hu0).1
      have huS₀ : u ∈ S₀ := (Finset.mem_erase.mp hu0).2
      have huT0 : u ∈ T0.verts := Or.inr huS₀
      refine ⟨Or.inl huT0, ?_⟩
      rw [addStarSub_degree_other G T0 w₀ hw₀T0 S₁ hS₁_disj0 hS₁_adj huT0 huw₀]
      exact addStarSub_degree_new G Tbase s₀ rfl S₀ hS₀_disj hS₀_adj huS₀
    · refine ⟨Or.inr hu1, ?_⟩
      exact addStarSub_degree_new G T0 w₀ hw₀T0 S₁ hS₁_disj0 hS₁_adj hu1
  have hdisj_L : Disjoint (S₀.erase w₀) S₁ := Finset.disjoint_left.mpr fun u hu0 hu1 =>
    (hS₁_disj u hu1).2 (Finset.mem_erase.mp hu0).2
  have hL6 : 6 ≤ (leafFinset T1).card := by
    have hc1 := Finset.card_le_card hL_sub
    rw [Finset.card_union_of_disjoint hdisj_L, Finset.card_erase_of_mem hw₀] at hc1
    omega
  have hLs := ls_ge_leaves_of_subtree G hConn T1 hT1
  exact (show (6 : ℝ) ≤ (leafFinset T1).card by exact_mod_cast hL6).trans hLs

/-- **Cell-A leaf extension**: a subtree `T` of `G` spanning `C1` with ≥ 5 leaves, plus a leaf
`z` attached to `u` (where `u` is attached to a non-leaf `a` of `T`), yields a spanning tree of
`G` with ≥ 6 leaves. -/
theorem ls_ge_six_of_subtree_C1_plus_leaf_z (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z u : V) (huz : G.Adj u z)
    (C1 : Finset V) (huzC1 : u ∉ C1) (hzC1 : z ∉ C1)
    (hcover : Finset.univ = insert z (insert u C1))
    (T : Subgraph G) (hTverts : T.verts = (C1 : Set V)) (hT : IsTree T.coe)
    (a : V) (hau : G.Adj a u) (haT : a ∈ T.verts) (ha_int : 2 ≤ T.degree a)
    (hL : 5 ≤ (leafFinset T).card) : (6 : ℝ) ≤ Ls G := by
  have hS_disj_u : ∀ w ∈ ({u} : Finset V), w ∉ T.verts := by
    intro w hw; rw [Finset.mem_singleton.mp hw]; rw [hTverts]; exact huzC1
  have hS_adj_u : ∀ w ∈ ({u} : Finset V), G.Adj a w := by
    intro w hw; rw [Finset.mem_singleton.mp hw]; exact hau
  let T1 := addStarSub T a haT {u} hS_adj_u
  have hT1 : IsTree T1.coe := isTree_addStarSub G T hT a haT {u} hS_disj_u hS_adj_u
  have huT1 : u ∈ T1.verts := Or.inr (Finset.mem_singleton_self u)
  have hu_leaf : T1.degree u = 1 := addStarSub_degree_new G T a haT {u} hS_disj_u hS_adj_u
    (Finset.mem_singleton_self u)
  have hS_disj_z : ∀ w ∈ ({z} : Finset V), w ∉ T1.verts := by
    intro w hw; rw [Finset.mem_singleton.mp hw]
    intro h
    rcases h with hzT | hzu
    · rw [hTverts] at hzT; exact hzC1 hzT
    · exact huz.ne (Finset.mem_singleton.mp hzu).symm
  have hS_adj_z : ∀ w ∈ ({z} : Finset V), G.Adj u w := by
    intro w hw; rw [Finset.mem_singleton.mp hw]; exact huz
  let T2 := addStarSub T1 u huT1 {z} hS_adj_z
  have hT2 : IsTree T2.coe := isTree_addStarSub G T1 hT1 u huT1 {z} hS_disj_z hS_adj_z
  have hL1 : (leafFinset T1).card = (leafFinset T).card + 1 := by
    dsimp [T1]
    simpa using (card_leaf_addStarSub_of_internal G T a haT ha_int {u} hS_disj_u hS_adj_u)
  have hL2 : (leafFinset T2).card = (leafFinset T1).card := by
    dsimp [T2]
    have h := card_leaf_addStarSub_of_leaf G T1 u huT1 hu_leaf {z} (by simp) hS_disj_z hS_adj_z
    simp at h
    omega
  have hL6 : 6 ≤ (leafFinset T2).card := by
    rw [hL2, hL1]; omega
  have hspan : T2.IsSpanning := by
    intro v
    have hv_univ : v ∈ (Finset.univ : Finset V) := Finset.mem_univ v
    rw [hcover] at hv_univ
    rcases Finset.mem_insert.mp hv_univ with hvz | hv
    · dsimp [T2, T1, addStarSub]; simp [hvz]
    · rcases Finset.mem_insert.mp hv with hvu | hvC1
      · dsimp [T2, T1, addStarSub]; simp [hvu]
      · dsimp [T2, T1, addStarSub]; simp [hTverts, hvC1]
  have hLs := ls_ge_leaves_of_subtree G hConn T2 hT2
  exact (show (6 : ℝ) ≤ (leafFinset T2).card by exact_mod_cast hL6).trans hLs

/-- **CDS → subtree with many leaves** (generic). A connected dominating set `D ⊆ C1` whose
closed neighbourhood covers `C1` yields a subtree `T` of `G` spanning `C1` with at least
`C1.card - D.card` leaves. -/
theorem exists_subtree_leaves_ge_of_cds (G : SimpleGraph V) [DecidableRel G.Adj]
    (C1 : Finset V) (D : Finset V) (hD_sub : D ⊆ C1) (hDne : D.Nonempty)
    (hDconn : (G.induce (D : Set V)).Connected)
    (hD_dom : ∀ v ∈ C1, v ∉ D → ∃ u ∈ D, G.Adj u v) :
    ∃ T : Subgraph G, IsTree T.coe ∧ T.verts = (C1 : Set V) ∧
      C1.card - D.card ≤ (leafFinset T).card := by
  let N1 := (C1 \ D).filter (fun v => ∃ u ∈ D, G.Adj u v)
  have hN1_eq : N1 = C1 \ D := by
    ext v; simp only [N1, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · intro h; exact h.1
    · intro hv; exact ⟨hv, hD_dom v hv.1 hv.2⟩
  obtain ⟨TD, hTD, hTDverts⟩ := exists_spanning_tree_of_connected_finset G D hDne hDconn
  have hattach : ∀ (S : Finset V), S ⊆ N1 →
      ∃ T : Subgraph G, IsTree T.coe ∧ T.verts = (D : Set V) ∪ (S : Set V) ∧
        ∀ w ∈ S, T.degree w = 1 := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro _
      exact ⟨TD, hTD, by simp [hTDverts], fun _ h => absurd h (Finset.notMem_empty _)⟩
    | @insert w S hw ih =>
      intro hsub
      obtain ⟨T, hT, hTverts, hTdeg⟩ := ih (Finset.Subset.trans (Finset.subset_insert w S) hsub)
      have hwN1 : w ∈ N1 := hsub (Finset.mem_insert_self w S)
      have hwD : w ∉ D := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hwN1).1).2
      obtain ⟨u, huD, huw⟩ := (Finset.mem_filter.mp hwN1).2
      have huT : u ∈ T.verts := by rw [hTverts]; exact Or.inl huD
      have hwT : w ∉ T.verts := by
        rw [hTverts]; rintro (h1 | h2)
        · exact hwD h1
        · exact hw h2
      let T' := addStarSub T u huT {w} (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact huw)
      have hdisj : ∀ z ∈ ({w} : Finset V), z ∉ T.verts := fun z hz => by
        rw [Finset.mem_singleton.mp hz]; exact hwT
      have hadj : ∀ z ∈ ({w} : Finset V), G.Adj u z := fun z hz => by
        rw [Finset.mem_singleton.mp hz]; exact huw
      refine ⟨T', isTree_addStarSub G T hT u huT {w} hdisj hadj, ?_, ?_⟩
      · ext v; simp only [T', addStarSub, hTverts, Set.mem_union, Finset.mem_coe,
          Finset.mem_insert, Finset.mem_singleton]; tauto
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzS
        · exact addStarSub_degree_new G T u huT {z} hdisj hadj (Finset.mem_singleton_self z)
        · have hzT : z ∈ T.verts := by rw [hTverts]; exact Or.inr hzS
          have hzu : z ≠ u := fun h => by
            subst h
            have hzN1 := hsub (Finset.mem_insert_of_mem hzS)
            exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hzN1).1).2 huD
          rw [addStarSub_degree_other G T u huT {w} hdisj hadj hzT hzu]
          exact hTdeg z hzS
  obtain ⟨T1, hT1, hT1verts, hT1deg⟩ := hattach N1 (Finset.Subset.refl N1)
  have hverts : T1.verts = (C1 : Set V) := by
    rw [hT1verts, hN1_eq]
    ext v; simp only [Set.mem_union, Finset.mem_coe, Finset.mem_sdiff]
    constructor
    · rintro (hD | hCD)
      · exact hD_sub hD
      · exact hCD.1
    · intro hvC1
      by_cases hvD : v ∈ D
      · exact Or.inl hvD
      · exact Or.inr ⟨hvC1, hvD⟩
  have hN1_sub : N1 ⊆ leafFinset T1 := by
    intro w hw
    rw [leafFinset, Finset.mem_filter, Set.mem_toFinset]
    exact ⟨by rw [hT1verts]; exact Or.inr hw, hT1deg w hw⟩
  have hle : N1.card ≤ (leafFinset T1).card := Finset.card_le_card hN1_sub
  refine ⟨T1, hT1, hverts, ?_⟩
  have hN1card : N1.card = C1.card - D.card := by
    rw [hN1_eq, Finset.card_sdiff]
    have hinter : D ∩ C1 = D := by
      ext x
      simp only [Finset.mem_inter]
      exact ⟨fun h => h.1, fun h => ⟨h, hD_sub h⟩⟩
    rw [hinter]
  rw [← hN1card]
  exact hle

/-- **Double-star**: a `u`-star on `S₀` (≥4 leaves) with bridge leaf `a`-`h`, an `h`-star on
`S₂` (≥2 leaves) with bridge leaf `w`, and a `w`-star on `S₃` (≥2 leaves) yields a subtree with
≥ `(4-1)+(2-1)+2 = 6` leaves. -/
theorem ls_ge_six_of_double_star (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected)
    (u : V) (S₀ : Finset V) (hS₀_adj : ∀ v ∈ S₀, G.Adj u v)
    {a : V} (haS₀ : a ∈ S₀)
    {h : V} (hah : G.Adj a h) (hh_not : h ≠ u ∧ h ∉ S₀)
    (S₂ : Finset V) (hS₂_adj : ∀ v ∈ S₂, G.Adj h v)
    {w : V} (hwS₂ : w ∈ S₂)
    (hS₂_disj : ∀ v ∈ S₂, v ≠ u ∧ v ∉ S₀ ∧ v ≠ h)
    (S₃ : Finset V) (hS₃_adj : ∀ v ∈ S₃, G.Adj w v)
    (hS₃_disj : ∀ v ∈ S₃, v ≠ u ∧ v ∉ S₀ ∧ v ≠ h ∧ v ∉ S₂ ∧ v ≠ w)
    (hS₀_card : 4 ≤ S₀.card) (hS₂_card : 2 ≤ S₂.card) (hS₃_card : 2 ≤ S₃.card) :
    (6 : ℝ) ≤ Ls G := by
  let Tbase : Subgraph G :=
    { verts := {u}, Adj := fun _ _ => False, adj_sub := False.elim, edge_vert := False.elim,
      symm := ⟨fun _ _ => False.elim⟩ }
  have hTbase : IsTree Tbase.coe := by
    haveI : Nonempty Tbase.verts := ⟨⟨u, rfl⟩⟩
    refine ⟨SimpleGraph.Connected.mk fun a b => ?_, fun _ p hp => ?_⟩
    · have ha : a = ⟨u, rfl⟩ := Subtype.ext a.2; have hb : b = ⟨u, rfl⟩ := Subtype.ext b.2; rw [ha, hb]
    · cases p with | nil => exact hp.ne_nil rfl | cons hadj _ => exact False.elim hadj
  have hS₀_disj : ∀ v ∈ S₀, v ∉ Tbase.verts := fun v hv hm =>
    G.loopless.irrefl u ((hm : v = u) ▸ hS₀_adj v hv)
  let T₀ := addStarSub Tbase u rfl S₀ hS₀_adj
  have hT₀ : IsTree T₀.coe := isTree_addStarSub G Tbase hTbase u rfl S₀ hS₀_disj hS₀_adj
  have haT₀ : a ∈ T₀.verts := Or.inr haS₀
  have hh_disj : ∀ v ∈ ({h} : Finset V), v ∉ T₀.verts := by
    intro v hv; rw [Finset.mem_singleton.mp hv]
    intro hm; rcases hm with hmu | hvS₀
    · exact hh_not.1 hmu
    · exact hh_not.2 hvS₀
  have hh_adj : ∀ v ∈ ({h} : Finset V), G.Adj a v := by
    intro v hv; rw [Finset.mem_singleton.mp hv]; exact hah
  let T₁ := addStarSub T₀ a haT₀ {h} hh_adj
  have hT₁ : IsTree T₁.coe := isTree_addStarSub G T₀ hT₀ a haT₀ {h} hh_disj hh_adj
  have hhT₁ : h ∈ T₁.verts := Or.inr (Finset.mem_singleton_self h)
  have hS₂_disj' : ∀ v ∈ S₂, v ∉ T₁.verts := by
    intro v hv hm
    rcases hm with hmT₀ | hmh
    · rcases hmT₀ with hmu | hvS₀
      · exact (hS₂_disj v hv).1 hmu
      · exact (hS₂_disj v hv).2.1 hvS₀
    · exact (hS₂_disj v hv).2.2 (Finset.mem_singleton.mp hmh)
  let T₂ := addStarSub T₁ h hhT₁ S₂ hS₂_adj
  have hT₂ : IsTree T₂.coe := isTree_addStarSub G T₁ hT₁ h hhT₁ S₂ hS₂_disj' hS₂_adj
  have hwT₂ : w ∈ T₂.verts := Or.inr hwS₂
  have hS₃_disj' : ∀ v ∈ S₃, v ∉ T₂.verts := by
    intro v hv hm
    rcases hm with hmT₁ | hmS₂
    · rcases hmT₁ with hmT₀ | hmh
      · rcases hmT₀ with hmu | hvS₀
        · exact (hS₃_disj v hv).1 hmu
        · exact (hS₃_disj v hv).2.1 hvS₀
      · exact (hS₃_disj v hv).2.2.1 (Finset.mem_singleton.mp hmh)
    · exact (hS₃_disj v hv).2.2.2.1 hmS₂
  let T₃ := addStarSub T₂ w hwT₂ S₃ hS₃_adj
  have hT₃ : IsTree T₃.coe := isTree_addStarSub G T₂ hT₂ w hwT₂ S₃ hS₃_disj' hS₃_adj
  let Lset : Finset V := S₀.erase a ∪ (S₂.erase w ∪ S₃)
  have hL_sub : Lset ⊆ leafFinset T₃ := fun v hv => by
    rw [leafFinset, Finset.mem_filter, Set.mem_toFinset]
    rcases Finset.mem_union.mp hv with hv0 | hv
    · have hva : v ≠ a := (Finset.mem_erase.mp hv0).1
      have hvS₀ : v ∈ S₀ := (Finset.mem_erase.mp hv0).2
      have hvh : v ≠ h := fun h => hh_not.2 (h ▸ hvS₀)
      have hvw : v ≠ w := fun h => (hS₂_disj w hwS₂).2.1 (h ▸ hvS₀)
      refine ⟨Or.inl (Or.inl (Or.inl (Or.inr hvS₀))), ?_⟩
      rw [addStarSub_degree_other G T₂ w hwT₂ S₃ hS₃_disj' hS₃_adj (Or.inl (Or.inl (Or.inr hvS₀))) hvw]
      rw [addStarSub_degree_other G T₁ h hhT₁ S₂ hS₂_disj' hS₂_adj (Or.inl (Or.inr hvS₀)) hvh]
      rw [addStarSub_degree_other G T₀ a haT₀ {h} hh_disj hh_adj (Or.inr hvS₀) hva]
      exact addStarSub_degree_new G Tbase u rfl S₀ hS₀_disj hS₀_adj hvS₀
    · rcases Finset.mem_union.mp hv with hvS₂ | hvS₃
      · have hvw : v ≠ w := (Finset.mem_erase.mp hvS₂).1
        have hvS₂' : v ∈ S₂ := (Finset.mem_erase.mp hvS₂).2
        have hvh : v ≠ h := (hS₂_disj v hvS₂').2.2
        refine ⟨Or.inl (Or.inr hvS₂'), ?_⟩
        rw [addStarSub_degree_other G T₂ w hwT₂ S₃ hS₃_disj' hS₃_adj (Or.inr hvS₂') hvw]
        exact addStarSub_degree_new G T₁ h hhT₁ S₂ hS₂_disj' hS₂_adj hvS₂'
      · refine ⟨Or.inr hvS₃, ?_⟩
        exact addStarSub_degree_new G T₂ w hwT₂ S₃ hS₃_disj' hS₃_adj hvS₃
  have hdisj01 : Disjoint (S₀.erase a) (S₂.erase w) := Finset.disjoint_left.mpr fun v hv0 hv2 =>
    (hS₂_disj v (Finset.mem_erase.mp hv2).2).2.1 (Finset.mem_erase.mp hv0).2
  have hdisj02 : Disjoint (S₀.erase a) S₃ := Finset.disjoint_left.mpr fun v hv0 hv3 =>
    (hS₃_disj v hv3).2.1 (Finset.mem_erase.mp hv0).2
  have hdisj12 : Disjoint (S₂.erase w) S₃ := Finset.disjoint_left.mpr fun v hv2 hv3 =>
    (hS₃_disj v hv3).2.2.2.1 (Finset.mem_erase.mp hv2).2
  have hdisj : Disjoint (S₀.erase a) (S₂.erase w ∪ S₃) := by
    rw [Finset.disjoint_union_right]
    exact ⟨hdisj01, hdisj02⟩
  have hL6 : 6 ≤ (leafFinset T₃).card := by
    have hc1 := Finset.card_le_card hL_sub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_union_of_disjoint hdisj12,
      Finset.card_erase_of_mem haS₀, Finset.card_erase_of_mem hwS₂] at hc1
    omega
  have hLs := ls_ge_leaves_of_subtree G hConn T₃ hT₃
  exact (show (6 : ℝ) ≤ (leafFinset T₃).card by exact_mod_cast hL6).trans hLs

end WOWII190
