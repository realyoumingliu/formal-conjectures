import WOWII190.KleitmanWest3
import WOWII190.JoinTough
import WOWII190.S3_CutVertex_Case2
import WOWII190.TheoremA_S3_N12_Part2

/-!
# `TheoremA_S4_BranchA_Cut.lean` — `s = 4, δ ≥ 4` Cut-Vertex & Longest-Cycle Building Blocks

Proves two unconditional building blocks (0 sorry, 0 custom axioms, no `native_decide`):
1. `s4_cut_vertex_ls_ge_8`:
   If `G` is connected, `δ(G) ≥ 4`, `n ∈ {15, 16}`, `JoinK1 G` is 1-tough, and `¬ IsTwoConnected G`,
   then `(8 : ℝ) ≤ Ls G`.
2. `s4_twoConn_longest_cycle_ge_8`:
   If `G` is 2-connected, `δ(G) ≥ 4`, `8 ≤ Fintype.card V`, and `C : CycleVec G ℓ` is a longest
   cycle of `G`, then `8 ≤ ℓ`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Section 1: Monotone-Root Kleitman–West Spanning Tree -/

section KW3Root

variable {W : Type*} [Fintype W] [DecidableEq W]

private lemma addStarSub_degree_ge (H : SimpleGraph W) [DecidableRel H.Adj]
    (T : Subgraph H) (x : W) (hx : x ∈ T.verts) (S : Finset W)
    (hS_disj : ∀ w ∈ S, w ∉ T.verts) (hS_adj : ∀ w ∈ S, H.Adj x w)
    {v₀ : W} (hv₀ : v₀ ∈ T.verts) :
    T.degree v₀ ≤ (addStarSub T x hx S hS_adj).degree v₀ := by
  by_cases h : v₀ = x
  · subst h
    have hc := addStarSub_degree_center H T v₀ hx S hS_disj hS_adj
    have hc' : (addStarSub T v₀ hx S hS_adj).degree v₀ = T.degree v₀ + S.card := by convert hc
    omega
  · have hc := addStarSub_degree_other H T x hx S hS_disj hS_adj hv₀ h
    have hc' : (addStarSub T x hx S hS_adj).degree v₀ = T.degree v₀ := by convert hc
    omega

private lemma kw_deadLeaf_addStarSub_spanning' {H : SimpleGraph W} [DecidableRel H.Adj]
    (T : Subgraph H) (x : W) (hx : x ∈ T.verts) (S : Finset W)
    (hS_disj : ∀ w ∈ S, w ∉ T.verts) (hS_adj : ∀ w ∈ S, H.Adj x w)
    (hx_not_dead : x ∉ deadLeafFinset T) (hsp : (addStarSub T x hx S hS_adj).IsSpanning) :
    (deadLeafFinset T).card + S.card ≤ (deadLeafFinset (addStarSub T x hx S hS_adj)).card := by
  have hD_sub := deadLeaf_subset_addStarSub H T x hx S hS_disj hS_adj hx_not_dead
  have hS_sub : S ⊆ deadLeafFinset (addStarSub T x hx S hS_adj) := fun w hw => by
    rw [deadLeafFinset, mem_filter, leafFinset, mem_filter, Set.mem_toFinset]
    exact ⟨⟨Or.inr hw, addStarSub_degree_new H T x hx S hS_disj hS_adj hw⟩, fun u _ => hsp u⟩
  have hdisj : Disjoint (deadLeafFinset T) S := Finset.disjoint_left.mpr fun w hwD hwS => by
    rw [deadLeafFinset, mem_filter, leafFinset, mem_filter, Set.mem_toFinset] at hwD
    exact hS_disj w hwS hwD.1.1
  have hle := card_le_card (union_subset hD_sub hS_sub)
  rwa [card_union_of_disjoint hdisj] at hle

private lemma tree_deg_pos_of_card_ge2' (H : SimpleGraph W) [DecidableRel H.Adj]
    (T : Subgraph H) (hT : IsTree T.coe) (hcard2 : 2 ≤ T.verts.toFinset.card)
    {x : W} (hx : x ∈ T.verts) : 1 ≤ T.degree x := by
  have hex : ∃ y ∈ T.verts.toFinset, y ≠ x := by
    by_contra hall; push Not at hall
    have hsub : T.verts.toFinset ⊆ {x} := fun y hy => mem_singleton.mpr (hall y hy)
    have := card_le_card hsub; rw [card_singleton] at this; omega
  obtain ⟨y, hy_mem, hyx⟩ := hex
  obtain ⟨p⟩ := hT.1 ⟨x, hx⟩ ⟨y, Set.mem_toFinset.mp hy_mem⟩
  cases p with
  | nil => exact absurd rfl hyx
  | @cons _ w _ hadj _ =>
    change 1 ≤ Fintype.card (T.neighborSet x)
    exact Fintype.card_pos_iff.mpr ⟨⟨w.1, hadj⟩⟩

private lemma kw3_step_mono (H : SimpleGraph W) [DecidableRel H.Adj] (hH : H.Connected)
    (T : Subgraph H) (hmin : ∀ v : W, v ∉ T.verts → 3 ≤ H.degree v)
    (hT : IsTree T.coe) (hcard2 : 2 ≤ T.verts.toFinset.card) (hnotsp : ¬ T.IsSpanning)
    (v₀ : W) (hv₀ : v₀ ∈ T.verts) (hv₀_int : 2 ≤ T.degree v₀) :
    ∃ T' : Subgraph H, IsTree T'.coe ∧ T.verts ⊆ T'.verts ∧
      T.verts.toFinset.card < T'.verts.toFinset.card ∧
      2 ≤ T'.degree v₀ ∧
      kwPsi H T + (if T'.IsSpanning then 2 else 0) ≤ kwPsi H T' := by
  by_cases hM1 : ∃ x ∈ T.verts, 2 ≤ T.degree x ∧ ∃ y : W, y ∉ T.verts ∧ H.Adj x y
  · obtain ⟨x, hx, hx_int, y, hy, hxy⟩ := hM1
    set S : Finset W := {y}
    have hS_disj : ∀ w ∈ S, w ∉ T.verts := fun w hw => by rw [mem_singleton.mp hw]; exact hy
    have hS_adj : ∀ w ∈ S, H.Adj x w := fun w hw => by rw [mem_singleton.mp hw]; exact hxy
    set T' := addStarSub T x hx S hS_adj
    have hx_nd : x ∉ deadLeafFinset T := fun h => by
      rw [deadLeafFinset, mem_filter, leafFinset, mem_filter] at h; omega
    have hT' := isTree_addStarSub H T hT x hx S hS_disj hS_adj
    have hV' : T'.verts.toFinset.card = T.verts.toFinset.card + 1 := by
      rw [card_verts_addStarSub H T x hx S hS_disj hS_adj, card_singleton]
    have hL' : (leafFinset T').card = (leafFinset T).card + 1 := by
      rw [card_leaf_addStarSub_of_internal H T x hx hx_int S hS_disj hS_adj, card_singleton]
    have hdeg_v₀ : 2 ≤ T'.degree v₀ :=
      hv₀_int.trans (addStarSub_degree_ge H T x hx S hS_disj hS_adj hv₀)
    refine ⟨T', hT', fun _ h => Or.inl h, by omega, hdeg_v₀, ?_⟩
    unfold kwPsi; split_ifs with hsp
    · have hD' := kw_deadLeaf_addStarSub_spanning' T x hx S hS_disj hS_adj hx_nd hsp
      have : (deadLeafFinset T).card + 1 ≤ (deadLeafFinset T').card := by simpa [T', S] using hD'
      omega
    · have hD' : (deadLeafFinset T).card ≤ (deadLeafFinset T').card :=
        card_le_card (deadLeaf_subset_addStarSub H T x hx S hS_disj hS_adj hx_nd)
      omega
  · by_cases hM2 : ∃ x ∈ T.verts, T.degree x = 1 ∧ 2 ≤ ((H.neighborFinset x).filter (fun w => w ∉ T.verts)).card
    · obtain ⟨x, hx, hx_leaf, hr⟩ := hM2
      set S := (H.neighborFinset x).filter (fun w => w ∉ T.verts)
      have hS_disj : ∀ w ∈ S, w ∉ T.verts := fun w hw => (mem_filter.mp hw).2
      have hS_adj : ∀ w ∈ S, H.Adj x w := fun w hw => (H.mem_neighborFinset x w).mp (mem_filter.mp hw).1
      set T' := addStarSub T x hx S hS_adj
      have hx_nd : x ∉ deadLeafFinset T := fun h => by
        obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < S.card)
        rw [deadLeafFinset, mem_filter] at h; exact hS_disj w hw (h.2 w (hS_adj w hw))
      have hT' := isTree_addStarSub H T hT x hx S hS_disj hS_adj
      have hV' : T'.verts.toFinset.card = T.verts.toFinset.card + S.card :=
        card_verts_addStarSub H T x hx S hS_disj hS_adj
      have hL' : (leafFinset T').card + 1 = (leafFinset T).card + S.card :=
        card_leaf_addStarSub_of_leaf H T x hx hx_leaf S (by omega) hS_disj hS_adj
      have hdeg_v₀ : 2 ≤ T'.degree v₀ :=
        hv₀_int.trans (addStarSub_degree_ge H T x hx S hS_disj hS_adj hv₀)
      refine ⟨T', hT', fun _ h => Or.inl h, by omega, hdeg_v₀, ?_⟩
      unfold kwPsi; split_ifs with hsp
      · have hD' : (deadLeafFinset T).card + S.card ≤ (deadLeafFinset T').card :=
          kw_deadLeaf_addStarSub_spanning' T x hx S hS_disj hS_adj hx_nd hsp
        omega
      · have hD' : (deadLeafFinset T).card ≤ (deadLeafFinset T').card :=
          card_le_card (deadLeaf_subset_addStarSub H T x hx S hS_disj hS_adj hx_nd)
        omega
    · by_cases hM3 : ∃ x ∈ T.verts, T.degree x = 1 ∧ ∃ y : W, y ∉ T.verts ∧ H.Adj x y ∧
          2 ≤ ((H.neighborFinset y).filter (fun w => w ∉ T.verts ∧ w ≠ y)).card
      · obtain ⟨x, hx, hx_leaf, y, hy, hxy, hr⟩ := hM3
        set S1 : Finset W := {y}
        have hS1_disj : ∀ w ∈ S1, w ∉ T.verts := fun w hw => by rw [mem_singleton.mp hw]; exact hy
        have hS1_adj : ∀ w ∈ S1, H.Adj x w := fun w hw => by rw [mem_singleton.mp hw]; exact hxy
        set T1 := addStarSub T x hx S1 hS1_adj
        have hx_nd : x ∉ deadLeafFinset T := fun h => by
          rw [deadLeafFinset, mem_filter] at h; exact hy (h.2 y hxy)
        have hT1 := isTree_addStarSub H T hT x hx S1 hS1_disj hS1_adj
        have hy1 : y ∈ T1.verts := Or.inr (mem_singleton_self y)
        have hy_leaf1 : T1.degree y = 1 := addStarSub_degree_new H T x hx S1 hS1_disj hS1_adj (mem_singleton_self y)
        set S2 := (H.neighborFinset y).filter (fun w => w ∉ T.verts ∧ w ≠ y)
        have hS2_disj : ∀ w ∈ S2, w ∉ T1.verts := fun w hw hm => by
          have ⟨h1, h2⟩ := (mem_filter.mp hw).2
          rcases hm with hT_in | hS1_in
          · exact h1 hT_in
          · exact h2 (mem_singleton.mp hS1_in)
        have hS2_adj : ∀ w ∈ S2, H.Adj y w := fun w hw => (H.mem_neighborFinset y w).mp (mem_filter.mp hw).1
        set T2 := addStarSub T1 y hy1 S2 hS2_adj
        have hy_nd1 : y ∉ deadLeafFinset T1 := fun h => by
          obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < S2.card)
          rw [deadLeafFinset, mem_filter] at h; exact hS2_disj w hw (h.2 w (hS2_adj w hw))
        have hT2 := isTree_addStarSub H T1 hT1 y hy1 S2 hS2_disj hS2_adj
        have hV1 : T1.verts.toFinset.card = T.verts.toFinset.card + 1 := by
          rw [card_verts_addStarSub H T x hx S1 hS1_disj hS1_adj, card_singleton]
        have hV2 : T2.verts.toFinset.card = T1.verts.toFinset.card + S2.card :=
          card_verts_addStarSub H T1 y hy1 S2 hS2_disj hS2_adj
        have hL1 : (leafFinset T1).card + 1 = (leafFinset T).card + 1 := by
          rw [card_leaf_addStarSub_of_leaf H T x hx hx_leaf S1 (by simp [S1]) hS1_disj hS1_adj, card_singleton]
        have hL2 : (leafFinset T2).card + 1 = (leafFinset T1).card + S2.card :=
          card_leaf_addStarSub_of_leaf H T1 y hy1 hy_leaf1 S2 (by omega) hS2_disj hS2_adj
        have hD1 : (deadLeafFinset T).card ≤ (deadLeafFinset T1).card :=
          card_le_card (deadLeaf_subset_addStarSub H T x hx S1 hS1_disj hS1_adj hx_nd)
        have hdeg_v₀1 : 2 ≤ T1.degree v₀ :=
          hv₀_int.trans (addStarSub_degree_ge H T x hx S1 hS1_disj hS1_adj hv₀)
        have hdeg_v₀2 : 2 ≤ T2.degree v₀ :=
          hdeg_v₀1.trans (addStarSub_degree_ge H T1 y hy1 S2 hS2_disj hS2_adj (Or.inl hv₀))
        refine ⟨T2, hT2, fun _ h => Or.inl (Or.inl h), by omega, hdeg_v₀2, ?_⟩
        unfold kwPsi; split_ifs with hsp
        · have hD2 : (deadLeafFinset T1).card + S2.card ≤ (deadLeafFinset T2).card :=
            kw_deadLeaf_addStarSub_spanning' T1 y hy1 S2 hS2_disj hS2_adj hy_nd1 hsp
          omega
        · have hD2 : (deadLeafFinset T1).card ≤ (deadLeafFinset T2).card :=
            card_le_card (deadLeaf_subset_addStarSub H T1 y hy1 S2 hS2_disj hS2_adj hy_nd1)
          omega
      · have hcross : ∃ x ∈ T.verts, ∃ y : W, y ∉ T.verts ∧ H.Adj x y := by
          obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < T.verts.toFinset.card)
          have ha' : a ∈ T.verts := Set.mem_toFinset.mp ha
          obtain ⟨b, hb⟩ : ∃ b : W, b ∉ T.verts := by by_contra hall; push Not at hall; exact hnotsp hall
          obtain ⟨p⟩ := hH a b
          have hstep : ∀ {u v : W} (q : H.Walk u v), u ∈ T.verts → v ∉ T.verts →
              ∃ x ∈ T.verts, ∃ y : W, y ∉ T.verts ∧ H.Adj x y := by
            intro u v q; induction q with
            | nil => intro hu hv; exact absurd hu hv
            | @cons u1 u2 u3 hadj rest ih =>
              intro hu1 hu3; by_cases hu2 : u2 ∈ T.verts
              · exact ih hu2 hu3
              · exact ⟨u1, hu1, u2, hu2, hadj⟩
          exact hstep p ha' hb
        obtain ⟨x, hx, y, hy, hxy⟩ := hcross
        have hx_pos := tree_deg_pos_of_card_ge2' H T hT hcard2 hx
        have hx_leaf : T.degree x = 1 := by by_contra hne; exact hM1 ⟨x, hx, by omega, y, hy, hxy⟩
        set S : Finset W := {y}
        have hS_disj : ∀ w ∈ S, w ∉ T.verts := fun w hw => by rw [mem_singleton.mp hw]; exact hy
        have hS_adj : ∀ w ∈ S, H.Adj x w := fun w hw => by rw [mem_singleton.mp hw]; exact hxy
        set T' := addStarSub T x hx S hS_adj
        have hx_nd : x ∉ deadLeafFinset T := fun h => by
          rw [deadLeafFinset, mem_filter] at h; exact hy (h.2 y hxy)
        have hT' := isTree_addStarSub H T hT x hx S hS_disj hS_adj
        have hV' : T'.verts.toFinset.card = T.verts.toFinset.card + 1 := by
          rw [card_verts_addStarSub H T x hx S hS_disj hS_adj, card_singleton]
        have hL' : (leafFinset T').card = (leafFinset T).card := by
          have h : (leafFinset T').card + 1 = (leafFinset T).card + S.card :=
            card_leaf_addStarSub_of_leaf H T x hx hx_leaf S (by simp [S]) hS_disj hS_adj
          rw [card_singleton] at h; omega
        set B := (H.neighborFinset y).filter (fun w => w ∈ T.verts ∧ w ≠ x)
        have hB_sub_D' : B ⊆ deadLeafFinset T' := by
          intro w hw
          have hwy : H.Adj y w := (H.mem_neighborFinset y w).mp (mem_filter.mp hw).1
          have ⟨hwT, hwx⟩ := (mem_filter.mp hw).2
          have hw_pos := tree_deg_pos_of_card_ge2' H T hT hcard2 hwT
          have hw_leaf : T.degree w = 1 := by by_contra hne; exact hM1 ⟨w, hwT, by omega, y, hy, hwy.symm⟩
          have hw_deg' : T'.degree w = 1 := by
            rw [addStarSub_degree_other H T x hx S hS_disj hS_adj hwT hwx, hw_leaf]
          rw [deadLeafFinset, mem_filter, leafFinset, mem_filter, Set.mem_toFinset]
          refine ⟨⟨Or.inl hwT, hw_deg'⟩, fun u hwu => ?_⟩
          by_cases huT : u ∈ T.verts
          · exact Or.inl huT
          · by_cases huy : u = y
            · exact Or.inr (huy ▸ mem_singleton_self y)
            · exfalso
              have h2 : 2 ≤ ((H.neighborFinset w).filter (fun v => v ∉ T.verts)).card := by
                have hsub : ({y, u} : Finset W) ⊆ (H.neighborFinset w).filter (fun v => v ∉ T.verts) := by
                  intro v hv; rcases mem_insert.mp hv with hv1 | hv'
                  · rw [hv1]; exact mem_filter.mpr ⟨(H.mem_neighborFinset w y).mpr hwy.symm, hy⟩
                  · rw [mem_singleton.mp hv']; exact mem_filter.mpr ⟨(H.mem_neighborFinset w u).mpr hwu, huT⟩
                have hc := card_le_card hsub; rw [card_pair (Ne.symm huy)] at hc; exact hc
              exact hM2 ⟨w, hwT, hw_leaf, h2⟩
        have hB_disj_D : Disjoint (deadLeafFinset T) B := Finset.disjoint_left.mpr fun w hwD hwB => by
          rw [deadLeafFinset, mem_filter] at hwD
          exact hy (hwD.2 y ((H.mem_neighborFinset y w).mp (mem_filter.mp hwB).1).symm)
        have hD_sub_D' : deadLeafFinset T ⊆ deadLeafFinset T' :=
          deadLeaf_subset_addStarSub H T x hx S hS_disj hS_adj hx_nd
        set Out := (H.neighborFinset y).filter (fun w => w ∉ T.verts ∧ w ≠ y)
        have hOut_le1 : Out.card ≤ 1 := by
          by_contra hgt
          have h2 : 2 ≤ ((H.neighborFinset y).filter (fun w => w ∉ T.verts ∧ w ≠ y)).card := by
            change 2 ≤ Out.card; omega
          exact hM3 ⟨x, hx, hx_leaf, y, hy, hxy, h2⟩
        have hNy_sub : H.neighborFinset y ⊆ insert x (B ∪ Out) := fun w hw => by
          have hwy : H.Adj y w := (H.mem_neighborFinset y w).mp hw
          by_cases hwx : w = x
          · rw [hwx]; exact mem_insert_self x _
          · refine mem_insert_of_mem ?_
            by_cases hwT : w ∈ T.verts
            · exact mem_union_left _ (mem_filter.mpr ⟨hw, hwT, hwx⟩)
            · exact mem_union_right _ (mem_filter.mpr ⟨hw, hwT, hwy.ne.symm⟩)
        have hdeg_y : 3 ≤ (H.neighborFinset y).card := by rw [H.card_neighborFinset_eq_degree]; exact hmin y hy
        have hB_Out : 3 ≤ 1 + B.card + Out.card := by
          have h1 := card_le_card hNy_sub; have h2 := card_insert_le x (B ∪ Out); have h3 := card_union_le B Out; omega
        have hdeg_v₀ : 2 ≤ T'.degree v₀ :=
          hv₀_int.trans (addStarSub_degree_ge H T x hx S hS_disj hS_adj hv₀)
        refine ⟨T', hT', fun _ h => Or.inl h, by omega, hdeg_v₀, ?_⟩
        unfold kwPsi; split_ifs with hsp
        · have hOut0 : Out.card = 0 := by
            rw [card_eq_zero, eq_empty_iff_forall_notMem]
            intro w hw; have ⟨hwT, hwy⟩ := (mem_filter.mp hw).2
            rcases hsp w with h1 | h2
            · exact hwT h1
            · exact hwy (mem_singleton.mp h2)
          have hy_in_D' : y ∈ deadLeafFinset T' := by
            rw [deadLeafFinset, mem_filter, leafFinset, mem_filter, Set.mem_toFinset]
            exact ⟨⟨Or.inr (mem_singleton_self y),
              addStarSub_degree_new H T x hx S hS_disj hS_adj (mem_singleton_self y)⟩, fun u _ => hsp u⟩
          have hy_not_DB : y ∉ deadLeafFinset T ∪ B := fun h => by
            rcases mem_union.mp h with hD | hB
            · rw [deadLeafFinset, mem_filter, leafFinset, mem_filter, Set.mem_toFinset] at hD; exact hy hD.1.1
            · exact hy (mem_filter.mp hB).2.1
          have hc := card_le_card (insert_subset hy_in_D' (union_subset hD_sub_D' hB_sub_D'))
          rw [card_insert_of_notMem hy_not_DB, card_union_of_disjoint hB_disj_D] at hc; omega
        · by_cases hOut0 : Out.card = 0
          · have hy_in_D' : y ∈ deadLeafFinset T' := by
              rw [deadLeafFinset, mem_filter, leafFinset, mem_filter, Set.mem_toFinset]
              refine ⟨⟨Or.inr (mem_singleton_self y),
                addStarSub_degree_new H T x hx S hS_disj hS_adj (mem_singleton_self y)⟩, fun u hyu => ?_⟩
              by_cases huT : u ∈ T.verts
              · exact Or.inl huT
              · exfalso
                have huOut : u ∈ Out := mem_filter.mpr ⟨(H.mem_neighborFinset y u).mpr hyu, huT, hyu.ne.symm⟩
                rw [card_eq_zero] at hOut0; rw [hOut0] at huOut; exact notMem_empty u huOut
            have hy_not_D : y ∉ deadLeafFinset T := fun hD => by
              rw [deadLeafFinset, mem_filter, leafFinset, mem_filter, Set.mem_toFinset] at hD; exact hy hD.1.1
            have hc := card_le_card (insert_subset hy_in_D' hD_sub_D')
            rw [card_insert_of_notMem hy_not_D] at hc; omega
          · have hB1 : 1 ≤ B.card := by omega
            have hc := card_le_card (union_subset hD_sub_D' hB_sub_D')
            rw [card_union_of_disjoint hB_disj_D] at hc; omega

private lemma kw3_leaf_bound_root_tree (H : SimpleGraph W) [DecidableRel H.Adj] (hH : H.Connected)
    (v₀ : W) {d : ℕ} (hd : 3 ≤ d) (hd0 : d ≤ H.degree v₀)
    (hmin_out : ∀ v : W, v ≠ v₀ → ¬ H.Adj v₀ v → 3 ≤ H.degree v) :
    ∃ Tfin : Subgraph H, Tfin.IsSpanning ∧ IsTree Tfin.coe ∧ 2 ≤ Tfin.degree v₀ ∧
      (Fintype.card W + (2 * d + 1) ≤ 4 * (leafFinset Tfin).card ∨
        (Fintype.card W ≤ H.degree v₀ + 1 ∧ H.degree v₀ ≤ (leafFinset Tfin).card)) := by
  let Tbase : Subgraph H :=
    { verts := {v₀}, Adj := fun _ _ => False, adj_sub := False.elim, edge_vert := False.elim,
      symm := ⟨fun _ _ => False.elim⟩ }
  have hTbase : IsTree Tbase.coe := by
    haveI : Nonempty Tbase.verts := ⟨⟨v₀, rfl⟩⟩
    refine ⟨SimpleGraph.Connected.mk fun a b => ?_, fun _ p hp => ?_⟩
    · have ha : a = ⟨v₀, rfl⟩ := Subtype.ext a.2; have hb : b = ⟨v₀, rfl⟩ := Subtype.ext b.2; rw [ha, hb]
    · cases p with | nil => exact hp.ne_nil rfl | cons hadj _ => exact False.elim hadj
  set S0 := H.neighborFinset v₀
  have hS0_disj : ∀ w ∈ S0, w ∉ Tbase.verts := fun w hw hm =>
    H.loopless.irrefl v₀ ((H.mem_neighborFinset v₀ w).mp hw |> fun h => hm ▸ h)
  have hS0_adj : ∀ w ∈ S0, H.Adj v₀ w := fun w hw => (H.mem_neighborFinset v₀ w).mp hw
  set T0 := addStarSub Tbase v₀ rfl S0 hS0_adj
  have hT0 : IsTree T0.coe := isTree_addStarSub H Tbase hTbase v₀ rfl S0 hS0_disj hS0_adj
  have hT0_deg : T0.degree v₀ = H.degree v₀ := by
    have hc := addStarSub_degree_center H Tbase v₀ rfl S0 hS0_disj hS0_adj
    have h0 : Tbase.degree v₀ = 0 := by
      change Fintype.card (Tbase.neighborSet v₀) = 0
      rw [Fintype.card_eq_zero_iff]; exact ⟨fun ⟨_, h⟩ => False.elim h⟩
    have hSc : S0.card = H.degree v₀ := H.card_neighborFinset_eq_degree v₀
    have hc' : T0.degree v₀ = Tbase.degree v₀ + S0.card := by convert hc
    omega
  have hV0 : T0.verts.toFinset.card = H.degree v₀ + 1 := by
    have h1 := card_verts_addStarSub H Tbase v₀ rfl S0 hS0_disj hS0_adj
    have htb : (@Set.toFinset W Tbase.verts _).card = 1 := by
      have heq : @Set.toFinset W Tbase.verts _ = {v₀} := by ext x; simp [Tbase]
      rw [heq, card_singleton]
    have hSc : S0.card = H.degree v₀ := H.card_neighborFinset_eq_degree v₀
    have h1' : T0.verts.toFinset.card = (@Set.toFinset W Tbase.verts _).card + S0.card := by convert h1
    omega
  have hL0 : (leafFinset T0).card = H.degree v₀ := by
    have heq : leafFinset T0 = S0 := by
      ext v; simp only [leafFinset, mem_filter, Set.mem_toFinset]
      constructor
      · rintro ⟨hv | hv, hdeg⟩
        · have hv0 : v = v₀ := hv; rw [hv0] at hdeg
          change T0.degree v₀ = 1 at hdeg; omega
        · exact hv
      · intro hv; exact ⟨Or.inr hv, addStarSub_degree_new H Tbase v₀ rfl S0 hS0_disj hS0_adj hv⟩
    rw [heq, H.card_neighborFinset_eq_degree]
  by_cases hsp0 : T0.IsSpanning
  · have hn_le : Fintype.card W ≤ H.degree v₀ + 1 := by
      have : T0.verts.toFinset = Finset.univ := by ext v; simp [hsp0 v]
      have hc := congrArg Finset.card this; rw [card_univ] at hc; omega
    exact ⟨T0, hsp0, hT0, by omega, Or.inr ⟨hn_le, by omega⟩⟩
  · have hPsi0 : (2 * (d : ℤ) - 1) ≤ kwPsi H T0 := by unfold kwPsi; omega
    have hrun : ∀ k : ℕ, ∀ T : Subgraph H, IsTree T.coe → T0.verts ⊆ T.verts →
        Fintype.card W - T.verts.toFinset.card ≤ k → ¬ T.IsSpanning →
        2 ≤ T.degree v₀ →
        2 * (d : ℤ) - 1 ≤ kwPsi H T →
        ∃ Tfin : Subgraph H, Tfin.IsSpanning ∧ IsTree Tfin.coe ∧ 2 ≤ Tfin.degree v₀ ∧
          2 * (d : ℤ) + 1 ≤ kwPsi H Tfin := by
      intro k; induction k with
      | zero =>
        intro T _ _ hk hnotsp _ _
        exfalso; apply hnotsp; intro v
        have heq : T.verts.toFinset = Finset.univ :=
          Finset.eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ]; omega)
        exact Set.mem_toFinset.mp (heq ▸ mem_univ v)
      | succ k ih =>
        intro T hT hsub hk hnotsp hdeg_v₀ hPsi
        have hminT : ∀ v : W, v ∉ T.verts → 3 ≤ H.degree v := fun v hv =>
          hmin_out v (fun h => hv (hsub (Or.inl h)))
            (fun h => hv (hsub (Or.inr ((H.mem_neighborFinset v₀ v).mpr h))))
        have hcard2 : 2 ≤ T.verts.toFinset.card := by
          have := card_le_card (show T0.verts.toFinset ⊆ T.verts.toFinset from
            fun u hu => Set.mem_toFinset.mpr (hsub (Set.mem_toFinset.mp hu)))
          omega
        have hv₀T : v₀ ∈ T.verts := hsub (Or.inl rfl)
        obtain ⟨T', hT', hsub', hlt, hdeg_v₀', hstep⟩ :=
          kw3_step_mono H hH T hminT hT hcard2 hnotsp v₀ hv₀T hdeg_v₀
        by_cases hsp' : T'.IsSpanning
        · rw [if_pos hsp'] at hstep; exact ⟨T', hsp', hT', hdeg_v₀', by omega⟩
        · rw [if_neg hsp', add_zero] at hstep
          exact ih T' hT' (hsub.trans hsub') (by omega) hsp' hdeg_v₀' (by omega)
    obtain ⟨Tfin, hspfin, hTfin, hdeg_fin, hPsifin⟩ :=
      hrun (Fintype.card W) T0 hT0 (Set.Subset.refl _) (Nat.sub_le _ _) hsp0 (by omega) hPsi0
    have hVfin : Tfin.verts.toFinset.card = Fintype.card W := by
      have : Tfin.verts.toFinset = Finset.univ := by ext v; simp [hspfin v]
      rw [this, card_univ]
    have hDfin : deadLeafFinset Tfin = leafFinset Tfin := by
      ext u; simp only [deadLeafFinset, mem_filter, and_iff_left_iff_imp]; intro _ w _; exact hspfin w
    unfold kwPsi at hPsifin; rw [hDfin, hVfin] at hPsifin
    exact ⟨Tfin, hspfin, hTfin, hdeg_fin, Or.inl (by omega)⟩

end KW3Root

/-! ## Section 2: Component Saving `CompSave` for `|C| ∈ {4, 5, 6, 7, 8, 9, 10, 11}` -/

/-- Component-level CDS saving `k`: `E ⊆ C` with `|E| + k ≤ |C|`, `insert u E` connected and
dominating every vertex of `C`. -/
private def CompSave (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (u : V) (k : ℕ) : Prop :=
  ∃ E ⊆ C, E.card + k ≤ C.card ∧ IsConnectedSet G (insert u E) ∧
    ∀ v ∈ C, ∃ d ∈ insert u E, d ∈ closedN G v

private def induce_walk_of_support {G : SimpleGraph V} {C : Finset V} :
    ∀ {a b : V} (p : G.Walk a b), (ha : a ∈ C) → (hb : b ∈ C) → (∀ z ∈ p.support, z ∈ C) →
    (G.induce (C : Set V)).Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, .nil, _, _, _ => .nil
  | _, _, .cons hadj rest, ha, hb, hp =>
    have hy : _ ∈ C := hp _ (List.mem_cons_of_mem _ (Walk.start_mem_support rest))
    have hrest : ∀ w ∈ rest.support, w ∈ C := fun w hw => hp w (List.mem_cons_of_mem _ hw)
    .cons (show (G.induce (C : Set V)).Adj ⟨_, ha⟩ ⟨_, hy⟩ from hadj)
      (induce_walk_of_support rest hy hb hrest)

omit [Fintype V] [DecidableEq V] in
private lemma induce_connected_of_isConnectedSet {G : SimpleGraph V} {C : Finset V}
    (hC : IsConnectedSet G C) : (G.induce (C : Set V)).Connected := by
  obtain ⟨⟨x0, hx0⟩, hreach⟩ := hC
  haveI : Nonempty (C : Set V) := ⟨⟨x0, hx0⟩⟩
  refine SimpleGraph.Connected.mk fun a b => ?_
  obtain ⟨p, hp⟩ := hreach a.1 a.2 b.1 b.2
  exact ⟨induce_walk_of_support p a.2 b.2 hp⟩

private lemma induce_degree_eq_card_inter {G : SimpleGraph V} [DecidableRel G.Adj]
    (C : Finset V) (v : (C : Set V)) :
    (G.induce (C : Set V)).degree v = (G.neighborFinset v.1 ∩ C).card := by
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  let e : (G.induce (C : Set V)).neighborSet v ≃ {w : V // w ∈ G.neighborFinset v.1 ∩ C} :=
    { toFun := fun w => ⟨w.1.1, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v.1 w.1.1).mpr w.2, w.1.2⟩⟩
      invFun := fun w => ⟨⟨w.1, (Finset.mem_inter.mp w.2).2⟩, (G.mem_neighborFinset v.1 w.1).mp (Finset.mem_inter.mp w.2).1⟩
      left_inv := fun w => by ext; rfl
      right_inv := fun w => by ext; rfl }
  rw [Fintype.card_congr e, Fintype.card_coe]

private lemma compSave_of_kw3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (u : V) (hCconn : IsConnectedSet G C)
    (a : V) (haC : a ∈ C) (hua : G.Adj u a)
    {d : ℕ} (hd : 3 ≤ d) (hda : d ≤ (G.neighborFinset a ∩ C).card)
    (hminC : ∀ v ∈ C, 3 ≤ (G.neighborFinset v ∩ C).card)
    (k : ℕ)
    (hk1 : ∀ L : ℕ, C.card + (2 * d + 1) ≤ 4 * L → k ≤ L)
    (hk2 : ∀ L : ℕ, C.card ≤ (G.neighborFinset a ∩ C).card + 1 →
      (G.neighborFinset a ∩ C).card ≤ L → k ≤ L) :
    CompSave G C u k := by
  let H := G.induce (C : Set V)
  have hHconn : H.Connected := induce_connected_of_isConnectedSet hCconn
  have hcardW : Fintype.card (C : Set V) = C.card := Fintype.card_coe C
  have hda' : d ≤ H.degree ⟨a, haC⟩ := by rwa [induce_degree_eq_card_inter]
  have hmin' : ∀ v : (C : Set V), v ≠ ⟨a, haC⟩ → ¬ H.Adj ⟨a, haC⟩ v → 3 ≤ H.degree v := fun v _ _ => by
    rw [induce_degree_eq_card_inter]; exact hminC v.1 v.2
  obtain ⟨T, hTsp, hTtree, hTa_deg, hTbound⟩ := kw3_leaf_bound_root_tree H hHconn ⟨a, haC⟩ hd hda' hmin'
  have hL_ge_k : k ≤ (leafFinset T).card := by
    rw [hcardW, induce_degree_eq_card_inter] at hTbound
    rcases hTbound with h1 | ⟨h2, h3⟩
    · exact hk1 _ h1
    · exact hk2 _ h2 h3
  -- Lift T : Subgraph H to T' : Subgraph G with T'.verts = {x | x ∈ C}
  let T' : Subgraph G :=
    { verts := {x : V | x ∈ C}
      Adj := fun x y => ∃ (hx : x ∈ C) (hy : y ∈ C), T.Adj ⟨x, hx⟩ ⟨y, hy⟩
      adj_sub := fun ⟨_, _, hadj⟩ => T.adj_sub hadj
      edge_vert := fun ⟨hx, _, _⟩ => hx
      symm := ⟨fun _ _ ⟨hx, hy, hadj⟩ => ⟨hy, hx, T.adj_symm hadj⟩⟩ }
  have hT'verts : ∀ (inst : Fintype T'.verts), @Set.toFinset V T'.verts inst = C := fun _ => by
    ext x; simp [T']
  haveI : Nonempty T'.verts := ⟨⟨a, haC⟩⟩
  -- Iso T.coe ≃g T'.coe
  let iso : T.coe ≃g T'.coe :=
    { toFun := fun x => ⟨x.1.1, x.1.2⟩
      invFun := fun x => ⟨⟨x.1, x.2⟩, hTsp ⟨x.1, x.2⟩⟩
      left_inv := fun x => by ext; rfl
      right_inv := fun x => by ext; rfl
      map_rel_iff' := by
        intro x y; constructor
        · rintro ⟨hx, hy, hadj⟩; exact hadj
        · intro hadj; exact ⟨x.1.2, y.1.2, hadj⟩ }
  have hT'tree : IsTree T'.coe := by
    refine ⟨?_, ?_⟩
    · exact SimpleGraph.Connected.mk fun x y => by
        obtain ⟨p⟩ := hTtree.connected (iso.symm x) (iso.symm y)
        exact ⟨by simpa using p.map iso.toHom⟩
    · intro x p hp
      have hp' : (p.map iso.symm.toHom).IsCycle := hp.map iso.symm.injective
      exact hTtree.isAcyclic _ hp'
  have hT'deg : ∀ x (hx : x ∈ C), ∀ (inst : Fintype (T'.neighborSet x)),
      @Subgraph.degree V G T' x inst = T.degree ⟨x, hx⟩ := by
    intro x hx inst
    change @Fintype.card (T'.neighborSet x) inst = Fintype.card (T.neighborSet ⟨x, hx⟩)
    let e : T'.neighborSet x ≃ T.neighborSet ⟨x, hx⟩ :=
      { toFun := fun w => ⟨⟨w.1, w.2.2.1⟩, w.2.2.2⟩
        invFun := fun w => ⟨w.1.1, ⟨hx, w.1.2, w.2⟩⟩
        left_inv := fun w => by ext; rfl
        right_inv := fun w => by ext; rfl }
    exact @Fintype.card_congr _ _ inst _ e
  have hLcard : (leafFinset T').card = (leafFinset T).card := by
    let f : ↥(C : Set V) → V := Subtype.val
    have himg : (leafFinset T).image f = leafFinset T' := by
      ext v
      simp only [Finset.mem_image, leafFinset, Finset.mem_filter, Set.mem_toFinset, f]
      constructor
      · rintro ⟨⟨x, hx⟩, ⟨_, hdeg⟩, rfl⟩
        exact ⟨hx, by rw [hT'deg x hx _]; exact hdeg⟩
      · rintro ⟨hv, hdeg⟩
        exact ⟨⟨v, hv⟩, ⟨hTsp ⟨v, hv⟩, by rw [← hT'deg v hv _]; exact hdeg⟩, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
  have ha_notL : a ∉ leafFinset T' := by
    intro hmem
    rw [leafFinset, Finset.mem_filter] at hmem
    have hdeg1 := hmem.2
    rw [hT'deg a haC _] at hdeg1
    omega
  have hCcard3 : 3 ≤ C.card := by
    have hsub : G.neighborFinset a ∩ C ⊆ C.erase a := fun w hw =>
      Finset.mem_erase.mpr ⟨((G.mem_neighborFinset a w).mp (Finset.mem_inter.mp hw).1).ne.symm,
        (Finset.mem_inter.mp hw).2⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem haC] at hle
    omega
  set E := C \ leafFinset T'
  have haE : a ∈ E := Finset.mem_sdiff.mpr ⟨haC, ha_notL⟩
  have hEconn : IsConnectedSet G E := internal_conn_of_tree T' C (hT'verts _) hT'tree ⟨a, haE⟩
  have hEdom : ∀ v ∈ C, ∃ d ∈ E, d ∈ closedN G v := internal_dom_of_tree C T' (hT'verts _) hT'tree hCcard3
  have hEcard : E.card + k ≤ C.card := by
    have hsub : leafFinset T' ⊆ C := fun v hv => by
      have hv1 := (Finset.mem_filter.mp hv).1
      rwa [hT'verts _] at hv1
    have hsum := Finset.card_sdiff_add_card_eq_card hsub
    change (C \ leafFinset T').card + k ≤ C.card
    omega
  refine ⟨E, Finset.sdiff_subset, hEcard, isConnectedSet_insert_of_adj G hEconn haE hua, ?_⟩
  intro v hv
  obtain ⟨d, hdE, hdcl⟩ := hEdom v hv
  exact ⟨d, Finset.mem_insert_of_mem hdE, hdcl⟩

private lemma degC_ge_three {G : SimpleGraph V} [DecidableRel G.Adj]
    {C : Finset V} {u : V} (hminC : ∀ v ∈ C, 4 ≤ (G.neighborFinset v ∩ insert u C).card)
    {v : V} (hv : v ∈ C) : 3 ≤ (G.neighborFinset v ∩ C).card := by
  have hsub : G.neighborFinset v ∩ insert u C ⊆ insert u (G.neighborFinset v ∩ C) := fun w hw => by
    rcases Finset.mem_insert.mp (Finset.mem_inter.mp hw).2 with hwu | hwC
    · rw [hwu]; exact Finset.mem_insert_self u _
    · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1, hwC⟩)
  have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have := hminC v hv
  omega

private lemma degC_ge_four_of_not_adj {G : SimpleGraph V} [DecidableRel G.Adj]
    {C : Finset V} {u : V} (hminC : ∀ v ∈ C, 4 ≤ (G.neighborFinset v ∩ insert u C).card)
    {v : V} (hv : v ∈ C) (hnu : ¬ G.Adj u v) : 4 ≤ (G.neighborFinset v ∩ C).card := by
  have heq : G.neighborFinset v ∩ insert u C = G.neighborFinset v ∩ C := by
    ext w; simp only [Finset.mem_inter, Finset.mem_insert, G.mem_neighborFinset]
    constructor
    · rintro ⟨hvw, rfl | hwC⟩
      · exact absurd hvw.symm hnu
      · exact ⟨hvw, hwC⟩
    · rintro ⟨hvw, hwC⟩; exact ⟨hvw, Or.inr hwC⟩
  rw [← heq]; exact hminC v hv

private lemma compSave_card_4 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (u : V) (hcard : C.card = 4)
    (huA : ∃ a ∈ C, G.Adj u a)
    (hminC : ∀ v ∈ C, 4 ≤ (G.neighborFinset v ∩ insert u C).card) :
    CompSave G C u 3 := by
  obtain ⟨a, haC, hua⟩ := huA
  refine ⟨{a}, Finset.singleton_subset_iff.mpr haC, by simp [hcard], ?_, ?_⟩
  · have hconn1 : IsConnectedSet G ({a} : Finset V) :=
      ⟨⟨a, Finset.mem_singleton_self a⟩, fun x hx y hy => by
        rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
        exact rIn_refl G {a} (Finset.mem_singleton_self a)⟩
    exact isConnectedSet_insert_of_adj G hconn1 (Finset.mem_singleton_self a) hua
  · intro v hv
    refine ⟨a, Finset.mem_insert_of_mem (Finset.mem_singleton_self a), ?_⟩
    dsimp [closedN]
    by_cases hva : v = a
    · rw [hva]; exact Finset.mem_insert_self a _
    · have hsub : G.neighborFinset a ∩ C ⊆ C.erase a := fun w hw =>
        Finset.mem_erase.mpr ⟨((G.mem_neighborFinset a w).mp (Finset.mem_inter.mp hw).1).ne.symm,
          (Finset.mem_inter.mp hw).2⟩
      have heq : G.neighborFinset a ∩ C = C.erase a :=
        Finset.eq_of_subset_of_card_le hsub (by
          rw [Finset.card_erase_of_mem haC, hcard]; exact degC_ge_three hminC haC)
      have hv_in : v ∈ G.neighborFinset a ∩ C := by rw [heq]; exact Finset.mem_erase.mpr ⟨hva, hv⟩
      have hav : G.Adj a v := (G.mem_neighborFinset a v).mp (Finset.mem_inter.mp hv_in).1
      exact Finset.mem_insert_of_mem ((G.mem_neighborFinset v a).mpr hav.symm)

private lemma compSave_card_5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (u : V) (hcard : C.card = 5)
    (huA : ∃ a ∈ C, G.Adj u a)
    (hminC : ∀ v ∈ C, 4 ≤ (G.neighborFinset v ∩ insert u C).card) :
    CompSave G C u 3 := by
  obtain ⟨a, haC, hua⟩ := huA
  set Na := G.neighborFinset a ∩ C
  set R := C \ insert a Na
  have ha_notNa : a ∉ Na := fun h => G.loopless.irrefl a ((G.mem_neighborFinset a a).mp (Finset.mem_inter.mp h).1)
  have hsubNa : insert a Na ⊆ C := Finset.insert_subset haC Finset.inter_subset_right
  have hNa3 : 3 ≤ Na.card := degC_ge_three hminC haC
  have hRcard : R.card ≤ 1 := by
    have hsum := Finset.card_sdiff_add_card_eq_card hsubNa
    rw [Finset.card_insert_of_notMem ha_notNa] at hsum
    change R.card + (Na.card + 1) = C.card at hsum
    omega
  by_cases hR0 : R = ∅
  · refine ⟨{a}, Finset.singleton_subset_iff.mpr haC, by simp [hcard], ?_, ?_⟩
    · have hconn1 : IsConnectedSet G ({a} : Finset V) :=
        ⟨⟨a, Finset.mem_singleton_self a⟩, fun x hx y hy => by
          rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
          exact rIn_refl G {a} (Finset.mem_singleton_self a)⟩
      exact isConnectedSet_insert_of_adj G hconn1 (Finset.mem_singleton_self a) hua
    · intro v hv
      have hv_in : v ∈ insert a Na := by
        by_contra hnot
        have : v ∈ R := Finset.mem_sdiff.mpr ⟨hv, hnot⟩
        rw [hR0] at this; exact Finset.notMem_empty v this
      refine ⟨a, Finset.mem_insert_of_mem (Finset.mem_singleton_self a), ?_⟩
      dsimp [closedN]
      rcases Finset.mem_insert.mp hv_in with hva | hvNa
      · rw [hva]; exact Finset.mem_insert_self a _
      · exact Finset.mem_insert_of_mem ((G.mem_neighborFinset v a).mpr
          ((G.mem_neighborFinset a v).mp (Finset.mem_inter.mp hvNa).1).symm)
  · obtain ⟨r, hrR⟩ := Finset.nonempty_iff_ne_empty.mpr hR0
    have hrC : r ∈ C := (Finset.mem_sdiff.mp hrR).1
    have hr_not : r ∉ insert a Na := (Finset.mem_sdiff.mp hrR).2
    have hReq : R = {r} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hrR, fun y hy => by
      by_contra hne
      have hsub : ({r, y} : Finset V) ⊆ R := by
        intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact hrR
        · rw [Finset.mem_singleton.mp hw']; exact hy
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_pair (Ne.symm hne)] at h2; omega⟩
    have hr_deg : 3 ≤ (G.neighborFinset r ∩ C).card := degC_ge_three hminC hrC
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset r ∩ C).card)
    have hrw : G.Adj r w := (G.mem_neighborFinset r w).mp (Finset.mem_inter.mp hw).1
    have hwC : w ∈ C := (Finset.mem_inter.mp hw).2
    have hw_notR : w ∉ R := fun h => hrw.ne (Finset.mem_singleton.mp (hReq ▸ h)).symm
    have hw_in : w ∈ insert a Na := by
      by_contra hnot; exact hw_notR (Finset.mem_sdiff.mpr ⟨hwC, hnot⟩)
    have hwa_ne : w ≠ a := fun h => hr_not (Finset.mem_insert_of_mem
      (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a r).mpr (h ▸ hrw.symm), hrC⟩))
    have hwNa : w ∈ Na := (Finset.mem_insert.mp hw_in).resolve_left hwa_ne
    have haw : G.Adj a w := (G.mem_neighborFinset a w).mp (Finset.mem_inter.mp hwNa).1
    set E : Finset V := {a, w}
    have hEsub : E ⊆ C := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact haC
      · rw [Finset.mem_singleton.mp hx']; exact hwC
    have hEcard : E.card + 3 ≤ C.card := by
      have : E.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
      omega
    have hEconn : IsConnectedSet G E := by
      refine ⟨⟨a, Finset.mem_insert_self a _⟩, fun x hx y hy => ?_⟩
      have hto_a : ∀ z ∈ E, ReachIn G E z a := fun z hz => by
        rcases Finset.mem_insert.mp hz with hza | hz'
        · rw [hza]; exact rIn_refl G E (Finset.mem_insert_self a _)
        · rw [Finset.mem_singleton.mp hz']
          exact rIn_step G E (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
            (Finset.mem_insert_self a _) haw.symm
      exact rIn_trans G E (hto_a x hx) (rIn_symm G E (hto_a y hy))
    refine ⟨E, hEsub, hEcard, isConnectedSet_insert_of_adj G hEconn (Finset.mem_insert_self a _) hua, ?_⟩
    intro v hv
    by_cases hvR : v ∈ R
    · have hvr : v = r := Finset.mem_singleton.mp (hReq ▸ hvR)
      rw [hvr]
      exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)),
        Finset.mem_insert_of_mem ((G.mem_neighborFinset r w).mpr hrw)⟩
    · have hv_in : v ∈ insert a Na := by
        by_contra hnot; exact hvR (Finset.mem_sdiff.mpr ⟨hv, hnot⟩)
      refine ⟨a, Finset.mem_insert_of_mem (Finset.mem_insert_self a _), ?_⟩
      dsimp [closedN]
      rcases Finset.mem_insert.mp hv_in with hva | hvNa
      · rw [hva]; exact Finset.mem_insert_self a _
      · exact Finset.mem_insert_of_mem ((G.mem_neighborFinset v a).mpr
          ((G.mem_neighborFinset a v).mp (Finset.mem_inter.mp hvNa).1).symm)

private lemma compSave_card_6 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (u : V) (hcard : C.card = 6)
    (huA : ∃ a ∈ C, G.Adj u a)
    (hminC : ∀ v ∈ C, 4 ≤ (G.neighborFinset v ∩ insert u C).card) :
    CompSave G C u 4 := by
  obtain ⟨a, haC, hua⟩ := huA
  set Na := G.neighborFinset a ∩ C
  set R := C \ insert a Na
  have ha_notNa : a ∉ Na := fun h => G.loopless.irrefl a ((G.mem_neighborFinset a a).mp (Finset.mem_inter.mp h).1)
  have hsubNa : insert a Na ⊆ C := Finset.insert_subset haC Finset.inter_subset_right
  have hNa3 : 3 ≤ Na.card := degC_ge_three hminC haC
  have hRsum : R.card + (Na.card + 1) = 6 := by
    have hsum := Finset.card_sdiff_add_card_eq_card hsubNa
    rw [Finset.card_insert_of_notMem ha_notNa] at hsum
    change R.card + (Na.card + 1) = C.card at hsum; omega
  -- Helper: if some w ∈ Na dominates all of R \ N(u), then E = {a, w} works
  have hpair : ∀ w ∈ Na, (∀ r ∈ R, G.Adj u r ∨ G.Adj w r) → CompSave G C u 4 := by
    intro w hwNa hdomR
    have hwC : w ∈ C := (Finset.mem_inter.mp hwNa).2
    have haw : G.Adj a w := (G.mem_neighborFinset a w).mp (Finset.mem_inter.mp hwNa).1
    set E : Finset V := {a, w}
    have hEsub : E ⊆ C := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact haC
      · rw [Finset.mem_singleton.mp hx']; exact hwC
    have hEcard : E.card + 4 ≤ C.card := by
      have : E.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp); omega
    have hEconn : IsConnectedSet G E := by
      refine ⟨⟨a, Finset.mem_insert_self a _⟩, fun x hx y hy => ?_⟩
      have hto : ∀ z ∈ E, ReachIn G E z a := fun z hz => by
        rcases Finset.mem_insert.mp hz with hza | hz'
        · rw [hza]; exact rIn_refl G E (Finset.mem_insert_self a _)
        · rw [Finset.mem_singleton.mp hz']
          exact rIn_step G E (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
            (Finset.mem_insert_self a _) haw.symm
      exact rIn_trans G E (hto x hx) (rIn_symm G E (hto y hy))
    refine ⟨E, hEsub, hEcard, isConnectedSet_insert_of_adj G hEconn (Finset.mem_insert_self a _) hua, ?_⟩
    intro v hv
    by_cases hvR : v ∈ R
    · rcases hdomR v hvR with huv | hwv
      · exact ⟨u, Finset.mem_insert_self u E, Finset.mem_insert_of_mem ((G.mem_neighborFinset v u).mpr huv.symm)⟩
      · exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)),
          Finset.mem_insert_of_mem ((G.mem_neighborFinset v w).mpr hwv.symm)⟩
    · have hv_in : v ∈ insert a Na := by by_contra hnot; exact hvR (Finset.mem_sdiff.mpr ⟨hv, hnot⟩)
      refine ⟨a, Finset.mem_insert_of_mem (Finset.mem_insert_self a _), ?_⟩
      dsimp [closedN]
      rcases Finset.mem_insert.mp hv_in with hva | hvNa
      · rw [hva]; exact Finset.mem_insert_self a _
      · exact Finset.mem_insert_of_mem ((G.mem_neighborFinset v a).mpr
          ((G.mem_neighborFinset a v).mp (Finset.mem_inter.mp hvNa).1).symm)
  let RB := R.filter (fun r => ¬ G.Adj u r)
  by_cases hRB0 : RB = ∅
  · obtain ⟨w, hwNa⟩ := Finset.card_pos.mp (by omega : 0 < Na.card)
    exact hpair w hwNa fun r hr => by
      by_contra hnot; push Not at hnot
      have : r ∈ RB := Finset.mem_filter.mpr ⟨hr, hnot.1⟩
      rw [hRB0] at this; exact Finset.notMem_empty r this
  · by_cases hRB1 : RB.card = 1
    · obtain ⟨r, hReq⟩ := Finset.card_eq_one.mp hRB1
      have hrRB : r ∈ RB := hReq ▸ Finset.mem_singleton_self r
      have hrR : r ∈ R := (Finset.mem_filter.mp hrRB).1
      have hrC : r ∈ C := (Finset.mem_sdiff.mp hrR).1
      have hr_not : r ∉ insert a Na := (Finset.mem_sdiff.mp hrR).2
      have hru : ¬ G.Adj u r := (Finset.mem_filter.mp hrRB).2
      have hr4 : 4 ≤ (G.neighborFinset r ∩ C).card := degC_ge_four_of_not_adj hminC hrC hru
      have hsub_r : G.neighborFinset r ∩ C ⊆ Na ∪ R.erase r := fun w hw => by
        have hrw : G.Adj r w := (G.mem_neighborFinset r w).mp (Finset.mem_inter.mp hw).1
        have hwC : w ∈ C := (Finset.mem_inter.mp hw).2
        by_cases hwR : w ∈ R
        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hrw.ne.symm, hwR⟩)
        · have hwin : w ∈ insert a Na := by by_contra hn; exact hwR (Finset.mem_sdiff.mpr ⟨hwC, hn⟩)
          have hwa : w ≠ a := fun h => hr_not (Finset.mem_insert_of_mem
            (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a r).mpr (h ▸ hrw.symm), hrC⟩))
          exact Finset.mem_union_left _ ((Finset.mem_insert.mp hwin).resolve_left hwa)
      have hex_w : ∃ w ∈ Na, G.Adj r w := by
        by_contra hno; push Not at hno
        have hsub2 : G.neighborFinset r ∩ C ⊆ R.erase r := fun w hw => by
          rcases Finset.mem_union.mp (hsub_r hw) with hwNa | hwR'
          · exact absurd ((G.mem_neighborFinset r w).mp (Finset.mem_inter.mp hw).1) (hno w hwNa)
          · exact hwR'
        have hle := Finset.card_le_card hsub2
        rw [Finset.card_erase_of_mem hrR] at hle; omega
      obtain ⟨w, hwNa, hrw⟩ := hex_w
      exact hpair w hwNa fun x hx => by
        by_cases hxu : G.Adj u x
        · exact Or.inl hxu
        · have hxRB : x ∈ RB := Finset.mem_filter.mpr ⟨hx, hxu⟩
          have hxr : x = r := Finset.mem_singleton.mp (hReq ▸ hxRB)
          exact Or.inr (hxr ▸ hrw.symm)
    · -- RB.card ≥ 2, so R.card = 2, Na.card = 3, and every r ∈ RB is adjacent to ALL of Na!
      have hRB_le : RB.card ≤ R.card := Finset.card_filter_le _ _
      have hRB_pos : 0 < RB.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hRB0)
      have hR2 : R.card = 2 := by omega
      have hNa3' : Na.card = 3 := by omega
      obtain ⟨w, hwNa⟩ := Finset.card_pos.mp (by omega : 0 < Na.card)
      refine hpair w hwNa fun r hr => ?_
      by_cases hru : G.Adj u r
      · exact Or.inl hru
      · right
        have hrC : r ∈ C := (Finset.mem_sdiff.mp hr).1
        have hr_not : r ∉ insert a Na := (Finset.mem_sdiff.mp hr).2
        have hr4 : 4 ≤ (G.neighborFinset r ∩ C).card := degC_ge_four_of_not_adj hminC hrC hru
        have hsub_r : G.neighborFinset r ∩ C ⊆ Na ∪ R.erase r := fun x hx => by
          have hrx : G.Adj r x := (G.mem_neighborFinset r x).mp (Finset.mem_inter.mp hx).1
          have hxC : x ∈ C := (Finset.mem_inter.mp hx).2
          by_cases hxR : x ∈ R
          · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hrx.ne.symm, hxR⟩)
          · have hxin : x ∈ insert a Na := by by_contra hn; exact hxR (Finset.mem_sdiff.mpr ⟨hxC, hn⟩)
            have hxa : x ≠ a := fun h => hr_not (Finset.mem_insert_of_mem
              (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a r).mpr (h ▸ hrx.symm), hrC⟩))
            exact Finset.mem_union_left _ ((Finset.mem_insert.mp hxin).resolve_left hxa)
        have hcard_rhs : (Na ∪ R.erase r).card ≤ 4 := by
          have := Finset.card_union_le Na (R.erase r)
          rw [Finset.card_erase_of_mem hr, hR2, hNa3'] at this; omega
        have heq_r : G.neighborFinset r ∩ C = Na ∪ R.erase r :=
          Finset.eq_of_subset_of_card_le hsub_r (by omega)
        have hw_in : w ∈ G.neighborFinset r ∩ C := by rw [heq_r]; exact Finset.mem_union_left _ hwNa
        exact ((G.mem_neighborFinset r w).mp (Finset.mem_inter.mp hw_in).1).symm

private lemma compSave_card_ge_7 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (u : V) (hcard : 7 ≤ C.card) (hCconn : IsConnectedSet G C)
    (huA : ∃ a ∈ C, G.Adj u a)
    (hminC : ∀ v ∈ C, 4 ≤ (G.neighborFinset v ∩ insert u C).card) :
    CompSave G C u 4 := by
  obtain ⟨a, haC, hua⟩ := huA
  exact compSave_of_kw3 G C u hCconn a haC hua (d := 3) (by omega) (degC_ge_three hminC haC)
    (fun v hv => degC_ge_three hminC hv) 4 (fun L hL => by omega) (fun L h1 h2 => by omega)

private lemma compSave_card_ge_10 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (u : V) (hcard : 10 ≤ C.card) (hCconn : IsConnectedSet G C)
    (huA : ∃ a ∈ C, G.Adj u a)
    (hminC : ∀ v ∈ C, 4 ≤ (G.neighborFinset v ∩ insert u C).card) :
    CompSave G C u 5 := by
  obtain ⟨a, haC, hua⟩ := huA
  exact compSave_of_kw3 G C u hCconn a haC hua (d := 3) (by omega) (degC_ge_three hminC haC)
    (fun v hv => degC_ge_three hminC hv) 5 (fun L hL => by omega) (fun L h1 h2 => by omega)

private lemma compSave_card_9 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (u : V) (hcard : C.card = 9) (hCconn : IsConnectedSet G C)
    (huA : ∃ a ∈ C, G.Adj u a)
    (hminC : ∀ v ∈ C, 4 ≤ (G.neighborFinset v ∩ insert u C).card) :
    CompSave G C u 5 := by
  by_cases hdeg4 : ∃ a ∈ C, G.Adj u a ∧ 4 ≤ (G.neighborFinset a ∩ C).card
  · obtain ⟨a, haC, hua, hda4⟩ := hdeg4
    exact compSave_of_kw3 G C u hCconn a haC hua (d := 4) (by omega) hda4
      (fun v hv => degC_ge_three hminC hv) 5 (fun L hL => by omega) (fun L h1 h2 => by omega)
  · push Not at hdeg4
    obtain ⟨a, haC, hua⟩ := huA
    set A := C.filter (fun v => G.Adj u v)
    set Na := G.neighborFinset a ∩ C
    have hNa3 : Na.card = 3 := by
      have h1 : 3 ≤ Na.card := degC_ge_three hminC haC
      have h2 : Na.card < 4 := hdeg4 a haC hua
      omega
    have ha_notNa : a ∉ Na := fun h => G.loopless.irrefl a ((G.mem_neighborFinset a a).mp (Finset.mem_inter.mp h).1)
    have hsubNa : insert a Na ⊆ C := Finset.insert_subset haC Finset.inter_subset_right
    set R := C \ insert a Na
    have hR5 : R.card = 5 := by
      have hsum := Finset.card_sdiff_add_card_eq_card hsubNa
      rw [Finset.card_insert_of_notMem ha_notNa, hNa3, hcard] at hsum
      change R.card + (3 + 1) = 9 at hsum; omega
    set RB := R \ A
    set U := C \ RB
    have hRB_sub_C : RB ⊆ C := Finset.sdiff_subset.trans Finset.sdiff_subset
    have hRB_le5 : RB.card ≤ 5 := (Finset.card_le_card Finset.sdiff_subset).trans (by omega)
    have hU_card : U.card + RB.card = 9 := by
      have hsum := Finset.card_sdiff_add_card_eq_card hRB_sub_C
      change U.card + RB.card = C.card at hsum; omega
    have hU_prop : ∀ w ∈ U, w = a ∨ G.Adj a w ∨ G.Adj u w := fun w hw => by
      have hwC : w ∈ C := (Finset.mem_sdiff.mp hw).1
      have hw_notRB : w ∉ RB := (Finset.mem_sdiff.mp hw).2
      by_cases hwR : w ∈ R
      · have hwA : w ∈ A := by by_contra hn; exact hw_notRB (Finset.mem_sdiff.mpr ⟨hwR, hn⟩)
        exact Or.inr (Or.inr (Finset.mem_filter.mp hwA).2)
      · have hwin : w ∈ insert a Na := by by_contra hn; exact hwR (Finset.mem_sdiff.mpr ⟨hwC, hn⟩)
        rcases Finset.mem_insert.mp hwin with rfl | hwNa
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ((G.mem_neighborFinset a w).mp (Finset.mem_inter.mp hwNa).1))
    have haU : a ∈ U := Finset.mem_sdiff.mpr ⟨haC, fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2
      (Finset.mem_insert_self a Na)⟩
    have hRB_deg4 : ∀ r ∈ RB, 4 ≤ (G.neighborFinset r ∩ C).card := fun r hr =>
      degC_ge_four_of_not_adj hminC (hRB_sub_C hr) (fun h => (Finset.mem_sdiff.mp hr).2 (Finset.mem_filter.mpr ⟨hRB_sub_C hr, h⟩))
    have hRB_not_a : ∀ r ∈ RB, r ≠ a ∧ ¬ G.Adj a r := fun r hr => by
      have hr_not : r ∉ insert a Na := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hr).1).2
      exact ⟨fun h => hr_not (h ▸ Finset.mem_insert_self a Na),
        fun h => hr_not (Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a r).mpr h, hRB_sub_C hr⟩))⟩
    -- Helper: if every x ∈ E reaches u inside insert u E, then insert u E is connected
    have hconn_of_reach : ∀ E : Finset V, (∀ x ∈ E, ReachIn G (insert u E) x u) →
        IsConnectedSet G (insert u E) := fun E hto => by
      refine ⟨⟨u, Finset.mem_insert_self u E⟩, fun x hx y hy => ?_⟩
      have h1 : ∀ z ∈ insert u E, ReachIn G (insert u E) z u := fun z hz => by
        rcases Finset.mem_insert.mp hz with hzu | hzE
        · rw [hzu]; exact rIn_refl G (insert u E) (Finset.mem_insert_self u E)
        · exact hto z hzE
      exact rIn_trans G (insert u E) (h1 x hx) (rIn_symm G (insert u E) (h1 y hy))
    -- Helper: U is dominated by {u, a}
    have hdomU : ∀ E : Finset V, a ∈ E → ∀ v ∈ U, ∃ d ∈ insert u E, d ∈ closedN G v := fun E haE v hv => by
      rcases hU_prop v hv with hva | hav | huv
      · rw [hva]; exact ⟨a, Finset.mem_insert_of_mem haE, Finset.mem_insert_self a _⟩
      · exact ⟨a, Finset.mem_insert_of_mem haE, Finset.mem_insert_of_mem ((G.mem_neighborFinset v a).mpr hav.symm)⟩
      · exact ⟨u, Finset.mem_insert_self u E, Finset.mem_insert_of_mem ((G.mem_neighborFinset v u).mpr huv.symm)⟩
    -- Case A: RB.card ≤ 2
    by_cases hRB2 : RB.card ≤ 2
    · have hex_nbr : ∀ r ∈ RB, ∃ w ∈ U, G.Adj r w := fun r hr => by
        by_contra hno; push Not at hno
        have hsub : G.neighborFinset r ∩ C ⊆ RB.erase r := fun x hx => by
          have hrx : G.Adj r x := (G.mem_neighborFinset r x).mp (Finset.mem_inter.mp hx).1
          have hxC : x ∈ C := (Finset.mem_inter.mp hx).2
          have hxRB : x ∈ RB := by
            by_contra hn; exact hno x (Finset.mem_sdiff.mpr ⟨hxC, hn⟩) hrx
          exact Finset.mem_erase.mpr ⟨hrx.ne.symm, hxRB⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hr] at hle
        have := hRB_deg4 r hr; omega
      let chooseW (r : V) : V := if h : r ∈ RB then Classical.choose (hex_nbr r h) else a
      have hchooseW : ∀ r ∈ RB, chooseW r ∈ U ∧ G.Adj r (chooseW r) := fun r hr => by
        dsimp [chooseW]; rw [dif_pos hr]; exact Classical.choose_spec (hex_nbr r hr)
      set E := insert a (RB.image chooseW)
      have hEsub : E ⊆ C := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact haC
        · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx'
          exact (Finset.mem_sdiff.mp (hchooseW r hr).1).1
      have hEcard : E.card + 5 ≤ C.card := by
        have h1 : E.card ≤ 1 + (RB.image chooseW).card := by
          have := Finset.card_insert_le a (RB.image chooseW)
          change E.card ≤ (RB.image chooseW).card + 1 at this; omega
        have h2 : (RB.image chooseW).card ≤ RB.card := Finset.card_image_le
        omega
      have haE : a ∈ E := Finset.mem_insert_self a _
      have hEconn : IsConnectedSet G (insert u E) := hconn_of_reach E fun x hx => by
        have hxU : x ∈ U := by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact haU
          · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx'; exact (hchooseW r hr).1
        rcases hU_prop x hxU with rfl | hax | hux
        · exact rIn_step G _ (Finset.mem_insert_of_mem haE) (Finset.mem_insert_self u E) hua.symm
        · exact rIn_trans G _
            (rIn_step G _ (Finset.mem_insert_of_mem hx) (Finset.mem_insert_of_mem haE) hax.symm)
            (rIn_step G _ (Finset.mem_insert_of_mem haE) (Finset.mem_insert_self u E) hua.symm)
        · exact rIn_step G _ (Finset.mem_insert_of_mem hx) (Finset.mem_insert_self u E) hux.symm
      refine ⟨E, hEsub, hEcard, hEconn, fun v hv => ?_⟩
      by_cases hvRB : v ∈ RB
      · exact ⟨chooseW v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem chooseW hvRB)),
          Finset.mem_insert_of_mem ((G.mem_neighborFinset v (chooseW v)).mpr (hchooseW v hvRB).2)⟩
      · exact hdomU E haE v (Finset.mem_sdiff.mpr ⟨hv, hvRB⟩)
    · -- Case B: 3 ≤ RB.card ≤ 5
      -- Subcase B1: ∃ w ∈ U.erase a, RB.card - 2 ≤ (G.neighborFinset w ∩ RB).card
      by_cases hB1 : ∃ w ∈ U.erase a, RB.card - 2 ≤ (G.neighborFinset w ∩ RB).card
      · obtain ⟨w, hwUa, hwRB⟩ := hB1
        have hwU : w ∈ U := (Finset.mem_erase.mp hwUa).2
        have hwC : w ∈ C := (Finset.mem_sdiff.mp hwU).1
        let R' := RB \ G.neighborFinset w
        have hR'card : R'.card ≤ 2 := by
          have hdisj : Disjoint (G.neighborFinset w ∩ RB) R' :=
            Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
          have hunion : (G.neighborFinset w ∩ RB) ∪ R' = RB := by
            ext x; simp only [R', Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
            by_cases h : x ∈ G.neighborFinset w <;> simp [h]
          have hsum : (G.neighborFinset w ∩ RB).card + R'.card = RB.card := by
            rw [← Finset.card_union_of_disjoint hdisj, hunion]
          omega
        have hex_z : ∀ r ∈ R', ∃ z ∈ C \ R', G.Adj r z := fun r hr => by
          by_contra hno; push Not at hno
          have hsub : G.neighborFinset r ∩ C ⊆ R'.erase r := fun x hx => by
            have hrx : G.Adj r x := (G.mem_neighborFinset r x).mp (Finset.mem_inter.mp hx).1
            have hxC : x ∈ C := (Finset.mem_inter.mp hx).2
            have hxR' : x ∈ R' := by
              by_contra hn; exact hno x (Finset.mem_sdiff.mpr ⟨hxC, hn⟩) hrx
            exact Finset.mem_erase.mpr ⟨hrx.ne.symm, hxR'⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hr] at hle
          have := hRB_deg4 r (Finset.mem_sdiff.mp hr).1; omega
        let chooseZ (r : V) : V := if h : r ∈ R' then Classical.choose (hex_z r h) else a
        have hchooseZ : ∀ r ∈ R', chooseZ r ∈ C \ R' ∧ G.Adj r (chooseZ r) := fun r hr => by
          dsimp [chooseZ]; rw [dif_pos hr]; exact Classical.choose_spec (hex_z r hr)
        let E := insert a (insert w (R'.image chooseZ))
        have hEsub : E ⊆ C := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx1
          · exact haC
          · rcases Finset.mem_insert.mp hx1 with rfl | hx2
            · exact hwC
            · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx2
              exact (Finset.mem_sdiff.mp (hchooseZ r hr).1).1
        have hEcard : E.card + 5 ≤ C.card := by
          have h1 : E.card ≤ (insert w (R'.image chooseZ)).card + 1 :=
            Finset.card_insert_le a (insert w (R'.image chooseZ))
          have h2 : (insert w (R'.image chooseZ)).card ≤ (R'.image chooseZ).card + 1 :=
            Finset.card_insert_le w (R'.image chooseZ)
          have h3 : (R'.image chooseZ).card ≤ R'.card := Finset.card_image_le
          omega
        have haE : a ∈ E := Finset.mem_insert_self a _
        have hwE : w ∈ E := Finset.mem_insert_of_mem (Finset.mem_insert_self w _)
        have hw_reach : ReachIn G (insert u E) w u := by
          rcases hU_prop w hwU with rfl | haw | huw
          · exact rIn_step G _ (Finset.mem_insert_of_mem haE) (Finset.mem_insert_self u E) hua.symm
          · exact rIn_trans G _
              (rIn_step G _ (Finset.mem_insert_of_mem hwE) (Finset.mem_insert_of_mem haE) haw.symm)
              (rIn_step G _ (Finset.mem_insert_of_mem haE) (Finset.mem_insert_self u E) hua.symm)
          · exact rIn_step G _ (Finset.mem_insert_of_mem hwE) (Finset.mem_insert_self u E) huw.symm
        have hEconn : IsConnectedSet G (insert u E) := hconn_of_reach E fun x hx => by
          rcases Finset.mem_insert.mp hx with rfl | hx1
          · exact rIn_step G _ (Finset.mem_insert_of_mem haE) (Finset.mem_insert_self u E) hua.symm
          · rcases Finset.mem_insert.mp hx1 with rfl | hx2
            · exact hw_reach
            · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx2
              have hz_in := (hchooseZ r hr).1
              have hzC : chooseZ r ∈ C := (Finset.mem_sdiff.mp hz_in).1
              have hz_notR' : chooseZ r ∉ R' := (Finset.mem_sdiff.mp hz_in).2
              by_cases hzRB : chooseZ r ∈ RB
              · have hzw : G.Adj w (chooseZ r) := by
                  have : chooseZ r ∈ G.neighborFinset w := by
                    by_contra hn; exact hz_notR' (Finset.mem_sdiff.mpr ⟨hzRB, hn⟩)
                  exact (G.mem_neighborFinset w _).mp this
                exact rIn_trans G _
                  (rIn_step G _ (Finset.mem_insert_of_mem hx) (Finset.mem_insert_of_mem hwE) hzw.symm)
                  hw_reach
              · have hzU : chooseZ r ∈ U := Finset.mem_sdiff.mpr ⟨hzC, hzRB⟩
                rcases hU_prop _ hzU with hza | haz | huz
                · rw [hza]
                  exact rIn_step G _ (Finset.mem_insert_of_mem haE) (Finset.mem_insert_self u E) hua.symm
                · exact rIn_trans G _
                    (rIn_step G _ (Finset.mem_insert_of_mem hx) (Finset.mem_insert_of_mem haE) haz.symm)
                    (rIn_step G _ (Finset.mem_insert_of_mem haE) (Finset.mem_insert_self u E) hua.symm)
                · exact rIn_step G _ (Finset.mem_insert_of_mem hx) (Finset.mem_insert_self u E) huz.symm
        refine ⟨E, hEsub, hEcard, hEconn, fun v hv => ?_⟩
        by_cases hvRB : v ∈ RB
        · by_cases hvR' : v ∈ R'
          · exact ⟨chooseZ v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_image_of_mem chooseZ hvR'))),
              Finset.mem_insert_of_mem ((G.mem_neighborFinset v (chooseZ v)).mpr (hchooseZ v hvR').2)⟩
          · have hvw : G.Adj w v := (G.mem_neighborFinset w v).mp (by
              by_contra hn; exact hvR' (Finset.mem_sdiff.mpr ⟨hvRB, hn⟩))
            exact ⟨w, Finset.mem_insert_of_mem hwE,
              Finset.mem_insert_of_mem ((G.mem_neighborFinset v w).mpr hvw.symm)⟩
        · exact hdomU E haE v (Finset.mem_sdiff.mpr ⟨hv, hvRB⟩)
      · -- Subcase B2: ∀ w ∈ U.erase a, (G.neighborFinset w ∩ RB).card ≤ RB.card - 3
        push Not at hB1
        have hB2 : ∀ w ∈ U.erase a, (G.neighborFinset w ∩ RB).card ≤ RB.card - 3 := fun w hw => by
          have := hB1 w hw; omega
        -- Check RB.card ∈ {3, 4, 5}
        by_cases hRB3 : RB.card = 3
        · exfalso
          obtain ⟨r, hr⟩ := Finset.card_pos.mp (by omega : 0 < RB.card)
          have hsub : G.neighborFinset r ∩ C ⊆ RB.erase r := fun x hx => by
            have hrx : G.Adj r x := (G.mem_neighborFinset r x).mp (Finset.mem_inter.mp hx).1
            have hxC : x ∈ C := (Finset.mem_inter.mp hx).2
            by_cases hxRB : x ∈ RB
            · exact Finset.mem_erase.mpr ⟨hrx.ne.symm, hxRB⟩
            · exfalso
              have hxU : x ∈ U := Finset.mem_sdiff.mpr ⟨hxC, hxRB⟩
              have hxa : x ≠ a := fun h => (hRB_not_a r hr).2 (h ▸ hrx.symm)
              have hxUa : x ∈ U.erase a := Finset.mem_erase.mpr ⟨hxa, hxU⟩
              have h0 := hB2 x hxUa
              have hr_in : r ∈ G.neighborFinset x ∩ RB :=
                Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x r).mpr hrx.symm, hr⟩
              have hpos := Finset.card_pos.mpr ⟨r, hr_in⟩
              omega
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hr] at hle
          have := hRB_deg4 r hr; omega
        · by_cases hRB4 : RB.card = 4
          · -- |U.erase a| = 4, each w ∈ U.erase a has ≤ 1 nbr in RB, each r ∈ RB has ≥ 1 nbr in U.erase a
            -- Double counting forces each r ∈ RB to have exactly 1 nbr in U.erase a and 3 nbrs in RB!
            have hUa_card : (U.erase a).card = 4 := by
              rw [Finset.card_erase_of_mem haU]; omega
            have hdeg_Ua_ge1 : ∀ r ∈ RB, 1 ≤ (G.neighborFinset r ∩ U.erase a).card := fun r hr => by
              have hsub : G.neighborFinset r ∩ C ⊆ (G.neighborFinset r ∩ U.erase a) ∪ RB.erase r := fun x hx => by
                have hrx : G.Adj r x := (G.mem_neighborFinset r x).mp (Finset.mem_inter.mp hx).1
                have hxC : x ∈ C := (Finset.mem_inter.mp hx).2
                by_cases hxRB : x ∈ RB
                · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hrx.ne.symm, hxRB⟩)
                · have hxa : x ≠ a := fun h => (hRB_not_a r hr).2 (h ▸ hrx.symm)
                  exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,
                    Finset.mem_erase.mpr ⟨hxa, Finset.mem_sdiff.mpr ⟨hxC, hxRB⟩⟩⟩)
              have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
              rw [Finset.card_erase_of_mem hr, hRB4] at hle
              have := hRB_deg4 r hr; omega
            have hsum_eq : ∑ r ∈ RB, (G.neighborFinset r ∩ U.erase a).card =
                ∑ w ∈ U.erase a, (G.neighborFinset w ∩ RB).card := by
              have hL : ∑ r ∈ RB, (G.neighborFinset r ∩ U.erase a).card =
                  ∑ r ∈ RB, ∑ w ∈ U.erase a, if G.Adj r w then 1 else 0 := by
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [← Finset.card_filter]; congr 1; ext w
                simp [Finset.mem_inter, G.mem_neighborFinset, and_comm]
              have hR' : ∑ w ∈ U.erase a, (G.neighborFinset w ∩ RB).card =
                  ∑ w ∈ U.erase a, ∑ r ∈ RB, if G.Adj r w then 1 else 0 := by
                refine Finset.sum_congr rfl fun w _ => ?_
                rw [← Finset.card_filter]; congr 1; ext r
                simp [Finset.mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
              rw [hL, hR', Finset.sum_comm]
            have hsum_ub : ∑ w ∈ U.erase a, (G.neighborFinset w ∩ RB).card ≤ 4 := by
              calc ∑ w ∈ U.erase a, (G.neighborFinset w ∩ RB).card
                  ≤ ∑ _w ∈ U.erase a, 1 := Finset.sum_le_sum fun w hw => by have := hB2 w hw; omega
                _ = 4 := by simp [hUa_card]
            obtain ⟨r0, hr0⟩ := Finset.card_pos.mp (by omega : 0 < RB.card)
            have hr0_Ua_eq1 : (G.neighborFinset r0 ∩ U.erase a).card = 1 := by
              have hge1 := hdeg_Ua_ge1 r0 hr0
              have hrest : 3 ≤ ∑ r ∈ RB.erase r0, (G.neighborFinset r ∩ U.erase a).card := by
                calc 3 = ∑ _r ∈ RB.erase r0, 1 := by simp [Finset.card_erase_of_mem hr0, hRB4]
                  _ ≤ ∑ r ∈ RB.erase r0, (G.neighborFinset r ∩ U.erase a).card :=
                    Finset.sum_le_sum fun r hr => hdeg_Ua_ge1 r (Finset.mem_erase.mp hr).2
              have hsplit := (Finset.add_sum_erase RB (fun r => (G.neighborFinset r ∩ U.erase a).card) hr0).symm
              omega
            obtain ⟨w, hw_in⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset r0 ∩ U.erase a).card)
            have hr0w : G.Adj r0 w := (G.mem_neighborFinset r0 w).mp (Finset.mem_inter.mp hw_in).1
            have hwUa : w ∈ U.erase a := (Finset.mem_inter.mp hw_in).2
            have hwU : w ∈ U := (Finset.mem_erase.mp hwUa).2
            have hwC : w ∈ C := (Finset.mem_sdiff.mp hwU).1
            have hr0_dom_RB : ∀ r ∈ RB, r = r0 ∨ G.Adj r0 r := by
              have hsub : G.neighborFinset r0 ∩ C ⊆ (G.neighborFinset r0 ∩ U.erase a) ∪ (G.neighborFinset r0 ∩ RB) :=
                fun x hx => by
                  have hrx : G.Adj r0 x := (G.mem_neighborFinset r0 x).mp (Finset.mem_inter.mp hx).1
                  have hxC : x ∈ C := (Finset.mem_inter.mp hx).2
                  by_cases hxRB : x ∈ RB
                  · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hxRB⟩)
                  · have hxa : x ≠ a := fun h => (hRB_not_a r0 hr0).2 (h ▸ hrx.symm)
                    exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,
                      Finset.mem_erase.mpr ⟨hxa, Finset.mem_sdiff.mpr ⟨hxC, hxRB⟩⟩⟩)
              have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
              have h3 : 3 ≤ (G.neighborFinset r0 ∩ RB).card := by have := hRB_deg4 r0 hr0; omega
              have hsub2 : G.neighborFinset r0 ∩ RB ⊆ RB.erase r0 := fun x hx =>
                Finset.mem_erase.mpr ⟨((G.mem_neighborFinset r0 x).mp (Finset.mem_inter.mp hx).1).ne.symm,
                  (Finset.mem_inter.mp hx).2⟩
              have heq2 : G.neighborFinset r0 ∩ RB = RB.erase r0 :=
                Finset.eq_of_subset_of_card_le hsub2 (by rw [Finset.card_erase_of_mem hr0, hRB4]; omega)
              intro r hr
              by_cases hrr0 : r = r0
              · exact Or.inl hrr0
              · right
                have : r ∈ G.neighborFinset r0 ∩ RB := by rw [heq2]; exact Finset.mem_erase.mpr ⟨hrr0, hr⟩
                exact (G.mem_neighborFinset r0 r).mp (Finset.mem_inter.mp this).1
            set E : Finset V := {a, w, r0}
            have hEsub : E ⊆ C := by
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx1
              · exact haC
              · rcases Finset.mem_insert.mp hx1 with rfl | hx2
                · exact hwC
                · rw [Finset.mem_singleton.mp hx2]; exact hRB_sub_C hr0
            have hEcard : E.card + 5 ≤ C.card := by
              have h1 : E.card ≤ ({w, r0} : Finset V).card + 1 := Finset.card_insert_le a ({w, r0} : Finset V)
              have h2 := Finset.card_insert_le w ({r0} : Finset V)
              simp at h2; omega
            have haE : a ∈ E := Finset.mem_insert_self a _
            have hwE : w ∈ E := Finset.mem_insert_of_mem (Finset.mem_insert_self w _)
            have hr0E : r0 ∈ E := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self r0))
            have hw_reach : ReachIn G (insert u E) w u := by
              rcases hU_prop w hwU with rfl | haw | huw
              · exact rIn_step G _ (Finset.mem_insert_of_mem haE) (Finset.mem_insert_self u E) hua.symm
              · exact rIn_trans G _
                  (rIn_step G _ (Finset.mem_insert_of_mem hwE) (Finset.mem_insert_of_mem haE) haw.symm)
                  (rIn_step G _ (Finset.mem_insert_of_mem haE) (Finset.mem_insert_self u E) hua.symm)
              · exact rIn_step G _ (Finset.mem_insert_of_mem hwE) (Finset.mem_insert_self u E) huw.symm
            have hEconn : IsConnectedSet G (insert u E) := hconn_of_reach E fun x hx => by
              rcases Finset.mem_insert.mp hx with rfl | hx1
              · exact rIn_step G _ (Finset.mem_insert_of_mem haE) (Finset.mem_insert_self u E) hua.symm
              · rcases Finset.mem_insert.mp hx1 with rfl | hx2
                · exact hw_reach
                · rw [Finset.mem_singleton.mp hx2]
                  exact rIn_trans G _
                    (rIn_step G _ (Finset.mem_insert_of_mem hr0E) (Finset.mem_insert_of_mem hwE) hr0w)
                    hw_reach
            refine ⟨E, hEsub, hEcard, hEconn, fun v hv => ?_⟩
            by_cases hvRB : v ∈ RB
            · rcases hr0_dom_RB v hvRB with hvr0 | hr0v
              · rw [hvr0]; exact ⟨r0, Finset.mem_insert_of_mem hr0E, Finset.mem_insert_self r0 _⟩
              · exact ⟨r0, Finset.mem_insert_of_mem hr0E,
                  Finset.mem_insert_of_mem ((G.mem_neighborFinset v r0).mpr hr0v.symm)⟩
            · exact hdomU E haE v (Finset.mem_sdiff.mpr ⟨hv, hvRB⟩)
          · -- RB.card = 5: RB = R, U = insert a Na, U.erase a = Na (card 3), each w ∈ Na has ≤ 2 nbrs in R
            have hRB5 : RB.card = 5 := by omega
            have hRB_eq_R : RB = R := Finset.eq_of_subset_of_card_le Finset.sdiff_subset (by omega)
            have hU_eq : U = insert a Na := by
              ext x; simp only [U, hRB_eq_R, R, Finset.mem_sdiff]
              constructor
              · rintro ⟨hxC, hnot⟩
                by_contra hn; exact hnot ⟨hxC, hn⟩
              · intro hxin
                exact ⟨hsubNa hxin, fun h => h.2 hxin⟩
            have hUa_eq : U.erase a = Na := by
              rw [hU_eq, Finset.erase_insert ha_notNa]
            have hNa_ub : ∀ w ∈ Na, (G.neighborFinset w ∩ R).card ≤ 2 := fun w hw => by
              have := hB2 w (hUa_eq.symm ▸ hw); rw [hRB_eq_R] at this; omega
            -- Sub-subcase (i): ∃ w ∈ Na, ∃ r0 ∈ G.neighborFinset w ∩ R, 3 ≤ (G.neighborFinset r0 ∩ R).card
            by_cases hsub1 : ∃ w ∈ Na, ∃ r0 ∈ G.neighborFinset w ∩ R, 3 ≤ (G.neighborFinset r0 ∩ R).card
            · obtain ⟨w, hwNa, r0, hr0_in, hr0_degR⟩ := hsub1
              have hwr0 : G.Adj w r0 := (G.mem_neighborFinset w r0).mp (Finset.mem_inter.mp hr0_in).1
              have hr0R : r0 ∈ R := (Finset.mem_inter.mp hr0_in).2
              have hwC : w ∈ C := (Finset.mem_inter.mp hwNa).2
              have haw : G.Adj a w := (G.mem_neighborFinset a w).mp (Finset.mem_inter.mp hwNa).1
              set R' := R \ insert r0 (G.neighborFinset r0 ∩ R)
              have hr0_not : r0 ∉ G.neighborFinset r0 ∩ R := fun h =>
                G.loopless.irrefl r0 ((G.mem_neighborFinset r0 r0).mp (Finset.mem_inter.mp h).1)
              have hsub_r0 : insert r0 (G.neighborFinset r0 ∩ R) ⊆ R :=
                Finset.insert_subset hr0R Finset.inter_subset_right
              have hR'le1 : R'.card ≤ 1 := by
                have hsum := Finset.card_sdiff_add_card_eq_card hsub_r0
                rw [Finset.card_insert_of_notMem hr0_not, hR5] at hsum
                change R'.card + ((G.neighborFinset r0 ∩ R).card + 1) = 5 at hsum; omega
              by_cases hR'0 : R' = ∅
              · set E : Finset V := {a, w, r0}
                have hEsub : E ⊆ C := by
                  intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx1
                  · exact haC
                  · rcases Finset.mem_insert.mp hx1 with rfl | hx2
                    · exact hwC
                    · rw [Finset.mem_singleton.mp hx2]; exact (Finset.mem_sdiff.mp hr0R).1
                have hEcard : E.card + 5 ≤ C.card := by
                  have h1 : E.card ≤ ({w, r0} : Finset V).card + 1 := Finset.card_insert_le a ({w, r0} : Finset V)
                  have h2 := Finset.card_insert_le w ({r0} : Finset V); simp at h2; omega
                have haE : a ∈ E := Finset.mem_insert_self a _
                have hwE : w ∈ E := Finset.mem_insert_of_mem (Finset.mem_insert_self w _)
                have hr0E : r0 ∈ E := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self r0))
                have hEconn : IsConnectedSet G (insert u E) := hconn_of_reach E fun x hx => by
                  rcases Finset.mem_insert.mp hx with rfl | hx1
                  · exact rIn_step G _ (Finset.mem_insert_of_mem haE) (Finset.mem_insert_self u E) hua.symm
                  · rcases Finset.mem_insert.mp hx1 with rfl | hx2
                    · exact rIn_trans G _
                        (rIn_step G _ (Finset.mem_insert_of_mem hwE) (Finset.mem_insert_of_mem haE) haw.symm)
                        (rIn_step G _ (Finset.mem_insert_of_mem haE) (Finset.mem_insert_self u E) hua.symm)
                    · rw [Finset.mem_singleton.mp hx2]
                      exact rIn_trans G _
                        (rIn_step G _ (Finset.mem_insert_of_mem hr0E) (Finset.mem_insert_of_mem hwE) hwr0.symm)
                        (rIn_trans G _
                          (rIn_step G _ (Finset.mem_insert_of_mem hwE) (Finset.mem_insert_of_mem haE) haw.symm)
                          (rIn_step G _ (Finset.mem_insert_of_mem haE) (Finset.mem_insert_self u E) hua.symm))
                refine ⟨E, hEsub, hEcard, hEconn, fun v hv => ?_⟩
                by_cases hvR : v ∈ R
                · have hvin : v ∈ insert r0 (G.neighborFinset r0 ∩ R) := by
                    by_contra hn
                    have : v ∈ R' := Finset.mem_sdiff.mpr ⟨hvR, hn⟩
                    rw [hR'0] at this; exact Finset.notMem_empty v this
                  rcases Finset.mem_insert.mp hvin with hvr0 | hvr0
                  · rw [hvr0]; exact ⟨r0, Finset.mem_insert_of_mem hr0E, Finset.mem_insert_self r0 _⟩
                  · exact ⟨r0, Finset.mem_insert_of_mem hr0E,
                      Finset.mem_insert_of_mem ((G.mem_neighborFinset v r0).mpr
                        ((G.mem_neighborFinset r0 v).mp (Finset.mem_inter.mp hvr0).1).symm)⟩
                · exact hdomU E haE v (Finset.mem_sdiff.mpr ⟨hv, hRB_eq_R.symm ▸ hvR⟩)
              · obtain ⟨r1, hr1R'⟩ := Finset.nonempty_iff_ne_empty.mpr hR'0
                have hR'eq : R' = {r1} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hr1R', fun y hy => by
                  by_contra hne
                  have hsub : ({r1, y} : Finset V) ⊆ R' := by
                    intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
                    · exact hr1R'
                    · rw [Finset.mem_singleton.mp hx']; exact hy
                  have h2 := Finset.card_le_card hsub
                  rw [Finset.card_pair (Ne.symm hne)] at h2; omega⟩
                have hr1R : r1 ∈ R := (Finset.mem_sdiff.mp hr1R').1
                have hr1_deg4 : 4 ≤ (G.neighborFinset r1 ∩ C).card := hRB_deg4 r1 (hRB_eq_R.symm ▸ hr1R)
                obtain ⟨z, hz_in⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset r1 ∩ C).card)
                have hr1z : G.Adj r1 z := (G.mem_neighborFinset r1 z).mp (Finset.mem_inter.mp hz_in).1
                have hzC : z ∈ C := (Finset.mem_inter.mp hz_in).2
                have hz_notR' : z ∉ R' := fun h => hr1z.ne (Finset.mem_singleton.mp (hR'eq ▸ h)).symm
                set E : Finset V := {a, w, r0, z}
                have hEsub : E ⊆ C := by
                  intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx1
                  · exact haC
                  · rcases Finset.mem_insert.mp hx1 with rfl | hx2
                    · exact hwC
                    · rcases Finset.mem_insert.mp hx2 with rfl | hx3
                      · exact (Finset.mem_sdiff.mp hr0R).1
                      · rw [Finset.mem_singleton.mp hx3]; exact hzC
                have hEcard : E.card + 5 ≤ C.card := by
                  have h1 : E.card ≤ ({w, r0, z} : Finset V).card + 1 := Finset.card_insert_le a ({w, r0, z} : Finset V)
                  have h2 := Finset.card_insert_le w ({r0, z} : Finset V)
                  have h3 := Finset.card_insert_le r0 ({z} : Finset V); simp at h3; omega
                have haE : a ∈ E := Finset.mem_insert_self a _
                have hwE : w ∈ E := Finset.mem_insert_of_mem (Finset.mem_insert_self w _)
                have hr0E : r0 ∈ E := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self r0 _))
                have hzE : z ∈ E := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self z)))
                have ha_reach : ReachIn G (insert u E) a u :=
                  rIn_step G _ (Finset.mem_insert_of_mem haE) (Finset.mem_insert_self u E) hua.symm
                have hw_reach : ReachIn G (insert u E) w u :=
                  rIn_trans G _ (rIn_step G _ (Finset.mem_insert_of_mem hwE) (Finset.mem_insert_of_mem haE) haw.symm) ha_reach
                have hr0_reach : ReachIn G (insert u E) r0 u :=
                  rIn_trans G _ (rIn_step G _ (Finset.mem_insert_of_mem hr0E) (Finset.mem_insert_of_mem hwE) hwr0.symm) hw_reach
                have hz_reach : ReachIn G (insert u E) z u := by
                  by_cases hzR : z ∈ R
                  · have hzin : z ∈ insert r0 (G.neighborFinset r0 ∩ R) := by
                      by_contra hn; exact hz_notR' (Finset.mem_sdiff.mpr ⟨hzR, hn⟩)
                    rcases Finset.mem_insert.mp hzin with rfl | hzr0
                    · exact hr0_reach
                    · have h1 := (G.mem_neighborFinset r0 z).mp (Finset.mem_inter.mp hzr0).1
                      exact rIn_trans G _
                        (rIn_step G _ (Finset.mem_insert_of_mem hzE) (Finset.mem_insert_of_mem hr0E) h1.symm) hr0_reach
                  · have hzU : z ∈ U := Finset.mem_sdiff.mpr ⟨hzC, hRB_eq_R.symm ▸ hzR⟩
                    rcases hU_prop z hzU with rfl | haz | huz
                    · exact ha_reach
                    · exact rIn_trans G _
                        (rIn_step G _ (Finset.mem_insert_of_mem hzE) (Finset.mem_insert_of_mem haE) haz.symm) ha_reach
                    · exact rIn_step G _ (Finset.mem_insert_of_mem hzE) (Finset.mem_insert_self u E) huz.symm
                have hEconn : IsConnectedSet G (insert u E) := hconn_of_reach E fun x hx => by
                  rcases Finset.mem_insert.mp hx with rfl | hx1
                  · exact ha_reach
                  · rcases Finset.mem_insert.mp hx1 with rfl | hx2
                    · exact hw_reach
                    · rcases Finset.mem_insert.mp hx2 with rfl | hx3
                      · exact hr0_reach
                      · rw [Finset.mem_singleton.mp hx3]; exact hz_reach
                refine ⟨E, hEsub, hEcard, hEconn, fun v hv => ?_⟩
                by_cases hvR : v ∈ R
                · by_cases hvR' : v ∈ R'
                  · have hvr1 : v = r1 := Finset.mem_singleton.mp (hR'eq ▸ hvR')
                    rw [hvr1]
                    exact ⟨z, Finset.mem_insert_of_mem hzE,
                      Finset.mem_insert_of_mem ((G.mem_neighborFinset r1 z).mpr hr1z)⟩
                  · have hvin : v ∈ insert r0 (G.neighborFinset r0 ∩ R) := by
                      by_contra hn; exact hvR' (Finset.mem_sdiff.mpr ⟨hvR, hn⟩)
                    rcases Finset.mem_insert.mp hvin with hvr0 | hvr0
                    · rw [hvr0]; exact ⟨r0, Finset.mem_insert_of_mem hr0E, Finset.mem_insert_self r0 _⟩
                    · exact ⟨r0, Finset.mem_insert_of_mem hr0E,
                        Finset.mem_insert_of_mem ((G.mem_neighborFinset v r0).mpr
                          ((G.mem_neighborFinset r0 v).mp (Finset.mem_inter.mp hvr0).1).symm)⟩
                · exact hdomU E haE v (Finset.mem_sdiff.mpr ⟨hv, hRB_eq_R.symm ▸ hvR⟩)
            · -- Sub-subcase (ii): every r ∈ R1 has ≤ 2 nbrs in R, hence ≥ 2 nbrs in Na
              push Not at hsub1
              set R1 := R.filter (fun r => (G.neighborFinset r ∩ Na).Nonempty)
              set R2 := R \ R1
              have hR1_deg : ∀ r ∈ R1, 2 ≤ (G.neighborFinset r ∩ Na).card := fun r hr => by
                have hrR : r ∈ R := (Finset.mem_filter.mp hr).1
                obtain ⟨w, hw_in⟩ := (Finset.mem_filter.mp hr).2
                have hrw : G.Adj r w := (G.mem_neighborFinset r w).mp (Finset.mem_inter.mp hw_in).1
                have hwNa : w ∈ Na := (Finset.mem_inter.mp hw_in).2
                have hrR_le2 : (G.neighborFinset r ∩ R).card ≤ 2 := by
                  have := hsub1 w hwNa r (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w r).mpr hrw.symm, hrR⟩)
                  omega
                have hsub : G.neighborFinset r ∩ C ⊆ (G.neighborFinset r ∩ Na) ∪ (G.neighborFinset r ∩ R) :=
                  fun x hx => by
                    have hrx : G.Adj r x := (G.mem_neighborFinset r x).mp (Finset.mem_inter.mp hx).1
                    have hxC : x ∈ C := (Finset.mem_inter.mp hx).2
                    by_cases hxR : x ∈ R
                    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hxR⟩)
                    · have hxin : x ∈ insert a Na := by by_contra hn; exact hxR (Finset.mem_sdiff.mpr ⟨hxC, hn⟩)
                      have hxa : x ≠ a := fun h => (hRB_not_a r (hRB_eq_R.symm ▸ hrR)).2 (h ▸ hrx.symm)
                      exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,
                        (Finset.mem_insert.mp hxin).resolve_left hxa⟩)
                have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
                have := hRB_deg4 r (hRB_eq_R.symm ▸ hrR); omega
              have hR1_le3 : R1.card ≤ 3 := by
                have hsum_eq : ∑ r ∈ R1, (G.neighborFinset r ∩ Na).card =
                    ∑ w ∈ Na, (G.neighborFinset w ∩ R1).card := by
                  have hL : ∑ r ∈ R1, (G.neighborFinset r ∩ Na).card =
                      ∑ r ∈ R1, ∑ w ∈ Na, if G.Adj r w then 1 else 0 := by
                    refine Finset.sum_congr rfl fun r _ => ?_
                    rw [← Finset.card_filter]; congr 1; ext w
                    simp [Finset.mem_inter, G.mem_neighborFinset, and_comm]
                  have hR' : ∑ w ∈ Na, (G.neighborFinset w ∩ R1).card =
                      ∑ w ∈ Na, ∑ r ∈ R1, if G.Adj r w then 1 else 0 := by
                    refine Finset.sum_congr rfl fun w _ => ?_
                    rw [← Finset.card_filter]; congr 1; ext r
                    simp [Finset.mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
                  rw [hL, hR', Finset.sum_comm]
                have hlb : 2 * R1.card ≤ ∑ r ∈ R1, (G.neighborFinset r ∩ Na).card := by
                  calc 2 * R1.card = ∑ _r ∈ R1, 2 := by simp [mul_comm]
                    _ ≤ ∑ r ∈ R1, (G.neighborFinset r ∩ Na).card := Finset.sum_le_sum hR1_deg
                have hub : ∑ w ∈ Na, (G.neighborFinset w ∩ R1).card ≤ 6 := by
                  calc ∑ w ∈ Na, (G.neighborFinset w ∩ R1).card
                      ≤ ∑ w ∈ Na, (G.neighborFinset w ∩ R).card :=
                        Finset.sum_le_sum fun w _ => Finset.card_le_card
                          (Finset.inter_subset_inter_left (Finset.filter_subset _ _))
                    _ ≤ ∑ _w ∈ Na, 2 := Finset.sum_le_sum hNa_ub
                    _ = 6 := by simp [hNa3]
                omega
              have hR2_pos : 0 < R2.card := by
                have hsum := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun r => (G.neighborFinset r ∩ Na).Nonempty) R)
                change R2.card + R1.card = R.card at hsum
                omega
              obtain ⟨r2, hr2R2⟩ := Finset.card_pos.mp hR2_pos
              have hr2R : r2 ∈ R := (Finset.mem_sdiff.mp hr2R2).1
              have hr2_notR1 : r2 ∉ R1 := (Finset.mem_sdiff.mp hr2R2).2
              -- R1 is nonempty since C is connected (edge leaving insert a Na into R)
              have hR1_ne : R1.Nonempty := by
                have hne : insert a Na ≠ C := fun h => by
                  have : r2 ∈ insert a Na := h ▸ (Finset.mem_sdiff.mp hr2R).1
                  exact (Finset.mem_sdiff.mp hr2R).2 this
                obtain ⟨x, hxIn, y, hyC, hyNot, hxy⟩ :=
                  exists_edge_leaving_set G hCconn hsubNa ⟨a, Finset.mem_insert_self a Na⟩ hne
                have hyR : y ∈ R := Finset.mem_sdiff.mpr ⟨hyC, hyNot⟩
                have hxa : x ≠ a := fun h => hyNot (Finset.mem_insert_of_mem
                  (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a y).mpr (h ▸ hxy), hyC⟩))
                have hxNa : x ∈ Na := (Finset.mem_insert.mp hxIn).resolve_left hxa
                exact ⟨y, Finset.mem_filter.mpr ⟨hyR, ⟨x, Finset.mem_inter.mpr
                  ⟨(G.mem_neighborFinset y x).mpr hxy.symm, hxNa⟩⟩⟩⟩
              obtain ⟨r0, hr0R1⟩ := hR1_ne
              have hr0R : r0 ∈ R := (Finset.mem_filter.mp hr0R1).1
              obtain ⟨w, hw_in⟩ := (Finset.mem_filter.mp hr0R1).2
              have hr0w : G.Adj r0 w := (G.mem_neighborFinset r0 w).mp (Finset.mem_inter.mp hw_in).1
              have hwNa : w ∈ Na := (Finset.mem_inter.mp hw_in).2
              have hwC : w ∈ C := (Finset.mem_inter.mp hwNa).2
              have haw : G.Adj a w := (G.mem_neighborFinset a w).mp (Finset.mem_inter.mp hwNa).1
              -- r2 has NO neighbors in Na or {a}, so G.neighborFinset r2 ∩ C = R.erase r2!
              have hr2_sub : G.neighborFinset r2 ∩ C ⊆ R.erase r2 := fun x hx => by
                have hrx : G.Adj r2 x := (G.mem_neighborFinset r2 x).mp (Finset.mem_inter.mp hx).1
                have hxC : x ∈ C := (Finset.mem_inter.mp hx).2
                by_cases hxR : x ∈ R
                · exact Finset.mem_erase.mpr ⟨hrx.ne.symm, hxR⟩
                · exfalso
                  have hxin : x ∈ insert a Na := by by_contra hn; exact hxR (Finset.mem_sdiff.mpr ⟨hxC, hn⟩)
                  have hxa : x ≠ a := fun h => (hRB_not_a r2 (hRB_eq_R.symm ▸ hr2R)).2 (h ▸ hrx.symm)
                  have hxNa : x ∈ Na := (Finset.mem_insert.mp hxin).resolve_left hxa
                  exact hr2_notR1 (Finset.mem_filter.mpr ⟨hr2R, ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hxNa⟩⟩⟩)
              have hr2_eq : G.neighborFinset r2 ∩ C = R.erase r2 :=
                Finset.eq_of_subset_of_card_le hr2_sub (by
                  rw [Finset.card_erase_of_mem hr2R, hR5]; exact hRB_deg4 r2 (hRB_eq_R.symm ▸ hr2R))
              have hr0_ne_r2 : r0 ≠ r2 := fun h => hr2_notR1 (h ▸ hr0R1)
              have hr2_adj_R : ∀ r ∈ R, r ≠ r2 → G.Adj r2 r := fun r hr hne => by
                have : r ∈ G.neighborFinset r2 ∩ C := by rw [hr2_eq]; exact Finset.mem_erase.mpr ⟨hne, hr⟩
                exact (G.mem_neighborFinset r2 r).mp (Finset.mem_inter.mp this).1
              have hr2r0 : G.Adj r2 r0 := hr2_adj_R r0 hr0R hr0_ne_r2
              set E : Finset V := {a, w, r0, r2}
              have hEsub : E ⊆ C := by
                intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx1
                · exact haC
                · rcases Finset.mem_insert.mp hx1 with rfl | hx2
                  · exact hwC
                  · rcases Finset.mem_insert.mp hx2 with rfl | hx3
                    · exact (Finset.mem_sdiff.mp hr0R).1
                    · rw [Finset.mem_singleton.mp hx3]; exact (Finset.mem_sdiff.mp hr2R).1
              have hEcard : E.card + 5 ≤ C.card := by
                have h1 : E.card ≤ ({w, r0, r2} : Finset V).card + 1 := Finset.card_insert_le a ({w, r0, r2} : Finset V)
                have h2 := Finset.card_insert_le w ({r0, r2} : Finset V)
                have h3 := Finset.card_insert_le r0 ({r2} : Finset V); simp at h3; omega
              have haE : a ∈ E := Finset.mem_insert_self a _
              have hwE : w ∈ E := Finset.mem_insert_of_mem (Finset.mem_insert_self w _)
              have hr0E : r0 ∈ E := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self r0 _))
              have hr2E : r2 ∈ E := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self r2)))
              have ha_reach : ReachIn G (insert u E) a u :=
                rIn_step G _ (Finset.mem_insert_of_mem haE) (Finset.mem_insert_self u E) hua.symm
              have hw_reach : ReachIn G (insert u E) w u :=
                rIn_trans G _ (rIn_step G _ (Finset.mem_insert_of_mem hwE) (Finset.mem_insert_of_mem haE) haw.symm) ha_reach
              have hr0_reach : ReachIn G (insert u E) r0 u :=
                rIn_trans G _ (rIn_step G _ (Finset.mem_insert_of_mem hr0E) (Finset.mem_insert_of_mem hwE) hr0w) hw_reach
              have hr2_reach : ReachIn G (insert u E) r2 u :=
                rIn_trans G _ (rIn_step G _ (Finset.mem_insert_of_mem hr2E) (Finset.mem_insert_of_mem hr0E) hr2r0) hr0_reach
              have hEconn : IsConnectedSet G (insert u E) := hconn_of_reach E fun x hx => by
                rcases Finset.mem_insert.mp hx with rfl | hx1
                · exact ha_reach
                · rcases Finset.mem_insert.mp hx1 with rfl | hx2
                  · exact hw_reach
                  · rcases Finset.mem_insert.mp hx2 with rfl | hx3
                    · exact hr0_reach
                    · rw [Finset.mem_singleton.mp hx3]; exact hr2_reach
              refine ⟨E, hEsub, hEcard, hEconn, fun v hv => ?_⟩
              by_cases hvR : v ∈ R
              · by_cases hvr2 : v = r2
                · rw [hvr2]; exact ⟨r2, Finset.mem_insert_of_mem hr2E, Finset.mem_insert_self r2 _⟩
                · exact ⟨r2, Finset.mem_insert_of_mem hr2E,
                    Finset.mem_insert_of_mem ((G.mem_neighborFinset v r2).mpr (hr2_adj_R v hvR hvr2).symm)⟩
              · exact hdomU E haE v (Finset.mem_sdiff.mpr ⟨hv, hRB_eq_R.symm ▸ hvR⟩)

/-! ## Section 3: Cut-Vertex Decomposition & `s4_cut_vertex_ls_ge_8` -/

private noncomputable def delComp' (G : SimpleGraph V) (u x : V) : Finset V :=
  (Finset.univ.erase u).filter (fun w => ReachIn G (Finset.univ.erase u) x w)

private lemma mem_delComp'_self (G : SimpleGraph V) {u x : V} (hx : x ∈ Finset.univ.erase u) :
    x ∈ delComp' G u x :=
  Finset.mem_filter.mpr ⟨hx, rIn_refl G (Finset.univ.erase u) hx⟩

private lemma delComp'_subset (G : SimpleGraph V) (u x : V) :
    delComp' G u x ⊆ Finset.univ.erase u :=
  Finset.filter_subset _ _

private lemma delComp'_closed_adj (G : SimpleGraph V) {u x v w : V}
    (hv : v ∈ delComp' G u x) (hw : w ∈ Finset.univ.erase u) (hvw : G.Adj v w) :
    w ∈ delComp' G u x := by
  have hvU : v ∈ Finset.univ.erase u := (Finset.mem_filter.mp hv).1
  have hxv : ReachIn G (Finset.univ.erase u) x v := (Finset.mem_filter.mp hv).2
  exact Finset.mem_filter.mpr ⟨hw, rIn_trans G _ hxv (rIn_step G _ hvU hw hvw)⟩

private lemma walk_support_in_delComp' (G : SimpleGraph V) {u x a b : V}
    (p : G.Walk a b) (ha : a ∈ delComp' G u x)
    (hp : ∀ z ∈ p.support, z ∈ Finset.univ.erase u) :
    ∀ z ∈ p.support, z ∈ delComp' G u x := by
  induction p with
  | nil =>
    intro z hz; simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ ha
  | @cons a1 a2 a3 hadj rest ih =>
    intro z hz; simp only [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hzrest
    · exact ha
    · have ha2U : a2 ∈ Finset.univ.erase u := hp a2 (List.mem_cons_of_mem _ (Walk.start_mem_support rest))
      exact ih (delComp'_closed_adj G ha ha2U hadj) (fun y hy => hp y (List.mem_cons_of_mem _ hy)) z hzrest

private lemma delComp'_isConnectedSet (G : SimpleGraph V) {u x : V}
    (hx : x ∈ Finset.univ.erase u) : IsConnectedSet G (delComp' G u x) := by
  have hxC : x ∈ delComp' G u x := mem_delComp'_self G hx
  have hreach : ∀ w ∈ delComp' G u x, ReachIn G (delComp' G u x) x w := fun w hw => by
    obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hw).2
    exact ⟨p, walk_support_in_delComp' G p hxC hp⟩
  refine ⟨⟨x, hxC⟩, fun a ha b hb => rIn_trans G _ (rIn_symm G _ (hreach a ha)) (hreach b hb)⟩

private lemma delComp'_disjoint (G : SimpleGraph V) {u x y : V}
    (hy : y ∈ Finset.univ.erase u) (hynot : y ∉ delComp' G u x) :
    Disjoint (delComp' G u x) (delComp' G u y) := by
  refine Finset.disjoint_left.mpr fun z hzx hzy => hynot ?_
  exact Finset.mem_filter.mpr ⟨hy, rIn_trans G _ (Finset.mem_filter.mp hzx).2 (rIn_symm G _ (Finset.mem_filter.mp hzy).2)⟩

private lemma delComp'_exists_adj_u (G : SimpleGraph V) (hConn : G.Connected)
    {u x : V} (hx : x ∈ Finset.univ.erase u) :
    ∃ y ∈ delComp' G u x, G.Adj u y := by
  obtain ⟨p⟩ := hConn x u
  have hstep : ∀ {a b : V} (q : G.Walk a b), b = u → a ∈ delComp' G u x →
      ∃ y ∈ delComp' G u x, G.Adj u y := by
    intro a b q; induction q with
    | nil =>
      intro hbu ha
      exact absurd rfl (Finset.mem_erase.mp (delComp'_subset G u x (hbu ▸ ha))).1
    | @cons a1 a2 _ hadj rest ih =>
      intro ha3u ha1
      by_cases ha2u : a2 = u
      · exact ⟨a1, ha1, ha2u ▸ hadj.symm⟩
      · exact ih ha3u (delComp'_closed_adj G ha1 (Finset.mem_erase.mpr ⟨ha2u, Finset.mem_univ a2⟩) hadj)
  exact hstep p rfl (mem_delComp'_self G hx)

private lemma ls_ge_of_compSave_pair (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) (C0 C1 : Finset V) (hdisj : Disjoint C0 C1)
    (hcover : Finset.univ.erase u = C0 ∪ C1)
    {k0 k1 : ℕ} (h0 : CompSave G C0 u k0) (h1 : CompSave G C1 u k1) :
    ((k0 + k1 : ℕ) : ℝ) ≤ Ls G := by
  obtain ⟨E0, hE0sub, hE0card, hE0conn, hE0dom⟩ := h0
  obtain ⟨E1, hE1sub, hE1card, hE1conn, hE1dom⟩ := h1
  let D : Finset V := insert u (E0 ∪ E1)
  have hu_not : u ∉ C0 ∪ C1 := fun h => (by simp : u ∉ Finset.univ.erase u) (hcover.symm ▸ h)
  have hu_notE : u ∉ E0 ∪ E1 := fun h => hu_not (Finset.union_subset_union hE0sub hE1sub h)
  have hdisjE : Disjoint E0 E1 := hdisj.mono hE0sub hE1sub
  have hE0subD : insert u E0 ⊆ D := fun z hz => by
    rcases Finset.mem_insert.mp hz with hzu | hz0
    · rw [hzu]; exact Finset.mem_insert_self u _
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left E1 hz0)
  have hE1subD : insert u E1 ⊆ D := fun z hz => by
    rcases Finset.mem_insert.mp hz with hzu | hz1
    · rw [hzu]; exact Finset.mem_insert_self u _
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right E0 hz1)
  have hreach_u : ∀ x ∈ D, ReachIn G D x u := fun x hx => by
    rcases Finset.mem_insert.mp hx with hxu | hxE
    · rw [hxu]; exact rIn_refl G D (Finset.mem_insert_self u _)
    · rcases Finset.mem_union.mp hxE with hx0 | hx1
      · exact reachIn_mono_sub G hE0subD (hE0conn.2 x (Finset.mem_insert_of_mem hx0) u (Finset.mem_insert_self u E0))
      · exact reachIn_mono_sub G hE1subD (hE1conn.2 x (Finset.mem_insert_of_mem hx1) u (Finset.mem_insert_self u E1))
  have hDconn : IsConnectedSet G D :=
    ⟨⟨u, Finset.mem_insert_self u _⟩, fun x hx y hy => rIn_trans G D (hreach_u x hx) (rIn_symm G D (hreach_u y hy))⟩
  have hDdom : IsDomSet G D := fun v => by
    by_cases hvu : v = u
    · rw [hvu]; exact ⟨u, Finset.mem_insert_self u _, Finset.mem_insert_self u _⟩
    · have hvU : v ∈ C0 ∪ C1 := hcover ▸ Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ v⟩
      rcases Finset.mem_union.mp hvU with hv0 | hv1
      · obtain ⟨d, hd, hcl⟩ := hE0dom v hv0
        exact ⟨d, hE0subD hd, hcl⟩
      · obtain ⟨d, hd, hcl⟩ := hE1dom v hv1
        exact ⟨d, hE1subD hd, hcl⟩
  have hcardV : Fintype.card V = 1 + C0.card + C1.card := by
    have h1 : (Finset.univ.erase u).card + 1 = Fintype.card V := by
      rw [Finset.card_erase_add_one (Finset.mem_univ u), Finset.card_univ]
    rw [hcover, Finset.card_union_of_disjoint hdisj] at h1
    omega
  have hcardD : D.card = 1 + E0.card + E1.card := by
    dsimp [D]
    rw [Finset.card_insert_of_notMem hu_notE, Finset.card_union_of_disjoint hdisjE]
    omega
  have hle : k0 + k1 ≤ Fintype.card V - D.card := by omega
  exact (Nat.cast_le.mpr hle).trans (ls_ge_of_cds G D hDconn hDdom)

/-- **Building Block 1 (`s = 4, δ ≥ 4, n ∈ {15, 16}`, cut vertex)**:
Every connected graph `G` with `δ(G) ≥ 4`, `n ∈ {15, 16}`, `IsOneTough (JoinK1 G)`, and
`¬ IsTwoConnected G` satisfies `(8 : ℝ) ≤ Ls G`. -/
theorem s4_cut_vertex_ls_ge_8 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hmin : ∀ v : V, 4 ≤ G.degree v)
    (hn : Fintype.card V = 15 ∨ Fintype.card V = 16)
    (htough : IsOneTough (JoinK1 G))
    (hnot2 : ¬ IsTwoConnected G) : (8 : ℝ) ≤ Ls G := by
  have hcut : ∃ u : V, ¬ IsConnectedSet G (Finset.univ.erase u) := by
    by_contra hall; push Not at hall; exact hnot2 ⟨hConn, hall⟩
  obtain ⟨u, hcut_u⟩ := hcut
  have hUcard : (Finset.univ.erase u).card = Fintype.card V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
  obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.erase u).card)
  let C0 := delComp' G u x0
  have hx1_ex : ∃ x1 ∈ Finset.univ.erase u, x1 ∉ C0 := by
    by_contra hall; push Not at hall
    have heq : Finset.univ.erase u = C0 :=
      Finset.Subset.antisymm (fun w hw => hall w hw) (delComp'_subset G u x0)
    exact hcut_u (heq ▸ delComp'_isConnectedSet G hx0)
  obtain ⟨x1, hx1, hx1_not0⟩ := hx1_ex
  let C1 := delComp' G u x1
  have hdisj01 : Disjoint C0 C1 := delComp'_disjoint G hx1 hx1_not0
  -- 1-toughness of JoinK1 G forces univ.erase u = C0 ∪ C1
  have hcover : Finset.univ.erase u = C0 ∪ C1 := by
    refine Finset.Subset.antisymm ?_ (Finset.union_subset (delComp'_subset G u x0) (delComp'_subset G u x1))
    by_contra hnsub
    rw [Finset.not_subset] at hnsub
    obtain ⟨x2, hx2, hx2_not⟩ := hnsub
    let S : Finset (Option V) := {none, some u}
    have hSne : S.Nonempty := ⟨none, Finset.mem_insert_self none _⟩
    have hScard : S.card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
    let f : {w : Option V // w ∉ S} → Fin (S.card + 1) := fun w =>
      match w.1 with
      | none => ⟨0, by omega⟩
      | some v =>
        if v ∈ C0 then ⟨0, by omega⟩
        else if v ∈ C1 then ⟨1, by omega⟩
        else ⟨2, by omega⟩
    have hsurj : Function.Surjective f := fun y => by
      have hy : y.1 = 0 ∨ y.1 = 1 ∨ y.1 = 2 := by omega
      rcases hy with hy0 | hy1 | hy2
      · have hx0_notS : some x0 ∉ S := by
          simp only [S, Finset.mem_insert, Finset.mem_singleton, Option.some.injEq, not_or]
          exact ⟨Option.some_ne_none x0, (Finset.mem_erase.mp hx0).1⟩
        refine ⟨⟨some x0, hx0_notS⟩, Fin.ext ?_⟩
        dsimp [f]; rw [if_pos (mem_delComp'_self G hx0)]; exact hy0.symm
      · have hx1_notS : some x1 ∉ S := by
          simp only [S, Finset.mem_insert, Finset.mem_singleton, Option.some.injEq, not_or]
          exact ⟨Option.some_ne_none x1, (Finset.mem_erase.mp hx1).1⟩
        refine ⟨⟨some x1, hx1_notS⟩, Fin.ext ?_⟩
        dsimp [f]; rw [if_neg hx1_not0, if_pos (mem_delComp'_self G hx1)]; exact hy1.symm
      · have hx2_notS : some x2 ∉ S := by
          simp only [S, Finset.mem_insert, Finset.mem_singleton, Option.some.injEq, not_or]
          exact ⟨Option.some_ne_none x2, (Finset.mem_erase.mp hx2).1⟩
        have hx2_not0 : x2 ∉ C0 := fun h => hx2_not (Finset.mem_union_left C1 h)
        have hx2_not1 : x2 ∉ C1 := fun h => hx2_not (Finset.mem_union_right C0 h)
        refine ⟨⟨some x2, hx2_notS⟩, Fin.ext ?_⟩
        dsimp [f]; rw [if_neg hx2_not0, if_neg hx2_not1]; exact hy2.symm
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hab, hne_f⟩ := htough S hSne f hsurj
    cases a with
    | none => exact ha (Finset.mem_insert_self none _)
    | some va =>
      cases b with
      | none => exact hb (Finset.mem_insert_self none _)
      | some vb =>
        have hva_u : va ≠ u := fun h => ha (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (congrArg some h)))
        have hvb_u : vb ≠ u := fun h => hb (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (congrArg some h)))
        have hvaU : va ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hva_u, Finset.mem_univ va⟩
        have hvbU : vb ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hvb_u, Finset.mem_univ vb⟩
        have hGadj : G.Adj va vb := hab
        have hiff0 : va ∈ C0 ↔ vb ∈ C0 :=
          ⟨fun h => delComp'_closed_adj G h hvbU hGadj, fun h => delComp'_closed_adj G h hvaU hGadj.symm⟩
        have hiff1 : va ∈ C1 ↔ vb ∈ C1 :=
          ⟨fun h => delComp'_closed_adj G h hvbU hGadj, fun h => delComp'_closed_adj G h hvaU hGadj.symm⟩
        apply hne_f
        dsimp only [f]
        by_cases h0 : va ∈ C0
        · rw [if_pos h0, if_pos (hiff0.mp h0)]
        · rw [if_neg h0, if_neg (fun h => h0 (hiff0.mpr h))]
          by_cases h1 : va ∈ C1
          · rw [if_pos h1, if_pos (hiff1.mp h1)]
          · rw [if_neg h1, if_neg (fun h => h1 (hiff1.mpr h))]
  -- Component properties (degree ≥ 4 into insert u C_i, size ≥ 4)
  have hcomp_props : ∀ (C : Finset V) (x : V), x ∈ Finset.univ.erase u → C = delComp' G u x →
      (∀ v ∈ C, 4 ≤ (G.neighborFinset v ∩ insert u C).card) ∧ 4 ≤ C.card := by
    intro C x hx hCeq
    subst hCeq
    have hNsub : ∀ v ∈ delComp' G u x, G.neighborFinset v ⊆ insert u (delComp' G u x) := fun v hv w hw => by
      have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hw
      by_cases hwu : w = u
      · rw [hwu]; exact Finset.mem_insert_self u _
      · exact Finset.mem_insert_of_mem (delComp'_closed_adj G hv (Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩) hvw)
    have hmin_i : ∀ v ∈ delComp' G u x, 4 ≤ (G.neighborFinset v ∩ insert u (delComp' G u x)).card := fun v hv => by
      have heq : G.neighborFinset v ∩ insert u (delComp' G u x) = G.neighborFinset v :=
        Finset.inter_eq_left.mpr (hNsub v hv)
      rw [heq, G.card_neighborFinset_eq_degree]; exact hmin v
    have hcard4 : 4 ≤ (delComp' G u x).card := by
      have hxC : x ∈ delComp' G u x := mem_delComp'_self G hx
      have h3 := degC_ge_three hmin_i hxC
      have hsub : G.neighborFinset x ∩ delComp' G u x ⊆ (delComp' G u x).erase x := fun w hw =>
        Finset.mem_erase.mpr ⟨((G.mem_neighborFinset x w).mp (Finset.mem_inter.mp hw).1).ne.symm,
          (Finset.mem_inter.mp hw).2⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hxC] at hle; omega
    exact ⟨hmin_i, hcard4⟩
  obtain ⟨hmin0, hC0_4⟩ := hcomp_props C0 x0 hx0 rfl
  obtain ⟨hmin1, hC1_4⟩ := hcomp_props C1 x1 hx1 rfl
  have hconn0 : IsConnectedSet G C0 := delComp'_isConnectedSet G hx0
  have hconn1 : IsConnectedSet G C1 := delComp'_isConnectedSet G hx1
  have huA0 : ∃ y ∈ C0, G.Adj u y := delComp'_exists_adj_u G hConn hx0
  have huA1 : ∃ y ∈ C1, G.Adj u y := delComp'_exists_adj_u G hConn hx1
  have hsum : C0.card + C1.card = 14 ∨ C0.card + C1.card = 15 := by
    have h1 := congrArg Finset.card hcover
    rw [hUcard, Finset.card_union_of_disjoint hdisj01] at h1
    omega
  -- Symmetric closure assuming Ca.card ≤ Cb.card
  have hsym : ∀ (Ca Cb : Finset V), Disjoint Ca Cb → Finset.univ.erase u = Ca ∪ Cb →
      IsConnectedSet G Ca → IsConnectedSet G Cb →
      (∃ y ∈ Ca, G.Adj u y) → (∃ y ∈ Cb, G.Adj u y) →
      (∀ v ∈ Ca, 4 ≤ (G.neighborFinset v ∩ insert u Ca).card) →
      (∀ v ∈ Cb, 4 ≤ (G.neighborFinset v ∩ insert u Cb).card) →
      4 ≤ Ca.card → Ca.card ≤ Cb.card → (Ca.card + Cb.card = 14 ∨ Ca.card + Cb.card = 15) →
      (8 : ℝ) ≤ Ls G := by
    intro Ca Cb hd hcov hca hcb hua hub hma hmb ha4 hab htot
    have ha7 : Ca.card ≤ 7 := by omega
    by_cases h4 : Ca.card = 4
    · have hb10 : 10 ≤ Cb.card := by omega
      have h := ls_ge_of_compSave_pair G u Ca Cb hd hcov
        (compSave_card_4 G Ca u h4 hua hma) (compSave_card_ge_10 G Cb u hb10 hcb hub hmb)
      norm_num at h; exact h
    · by_cases h5 : Ca.card = 5
      · by_cases hb9 : Cb.card = 9
        · have h := ls_ge_of_compSave_pair G u Ca Cb hd hcov
            (compSave_card_5 G Ca u h5 hua hma) (compSave_card_9 G Cb u hb9 hcb hub hmb)
          norm_num at h; exact h
        · have hb10 : 10 ≤ Cb.card := by omega
          have h := ls_ge_of_compSave_pair G u Ca Cb hd hcov
            (compSave_card_5 G Ca u h5 hua hma) (compSave_card_ge_10 G Cb u hb10 hcb hub hmb)
          norm_num at h; exact h
      · by_cases h6 : Ca.card = 6
        · have hb7 : 7 ≤ Cb.card := by omega
          have h := ls_ge_of_compSave_pair G u Ca Cb hd hcov
            (compSave_card_6 G Ca u h6 hua hma) (compSave_card_ge_7 G Cb u hb7 hcb hub hmb)
          norm_num at h; exact h
        · have ha7' : 7 ≤ Ca.card := by omega
          have hb7 : 7 ≤ Cb.card := by omega
          have h := ls_ge_of_compSave_pair G u Ca Cb hd hcov
            (compSave_card_ge_7 G Ca u ha7' hca hua hma) (compSave_card_ge_7 G Cb u hb7 hcb hub hmb)
          norm_num at h; exact h
  by_cases hle : C0.card ≤ C1.card
  · exact hsym C0 C1 hdisj01 hcover hconn0 hconn1 huA0 huA1 hmin0 hmin1 hC0_4 hle hsum
  · exact hsym C1 C0 hdisj01.symm (by rw [Finset.union_comm]; exact hcover)
      hconn1 hconn0 huA1 huA0 hmin1 hmin0 hC1_4 (by omega) (by omega)

/-! ## Section 4: `s4_twoConn_longest_cycle_ge_8` -/

private lemma no_consec_fin_card_bound' {ℓ : ℕ} (_hℓ : 2 ≤ ℓ) (J : Finset (Fin ℓ))
    (hno : ∀ i ∈ J, nextIdx i ∉ J) : 2 * J.card ≤ ℓ := by
  have hnext_inj : Function.Injective (nextIdx (ℓ := ℓ)) := by
    intro a b hab
    have hval := congrArg Fin.val hab
    dsimp [nextIdx] at hval
    have ha := a.2; have hb := b.2
    by_cases ha1 : a.1 + 1 < ℓ <;> by_cases hb1 : b.1 + 1 < ℓ
    · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at hval; exact Fin.ext (by omega)
    · have hb_eq : b.1 + 1 = ℓ := by omega
      rw [Nat.mod_eq_of_lt ha1, hb_eq, Nat.mod_self] at hval; omega
    · have ha_eq : a.1 + 1 = ℓ := by omega
      rw [ha_eq, Nat.mod_self, Nat.mod_eq_of_lt hb1] at hval; omega
    · exact Fin.ext (by omega)
  have hdisj : Disjoint J (J.image nextIdx) :=
    Finset.disjoint_left.mpr fun x hx himg => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp himg
      exact hno i hi hx
  have hcard : (J ∪ J.image nextIdx).card ≤ ℓ := by
    calc (J ∪ J.image nextIdx).card ≤ (Finset.univ : Finset (Fin ℓ)).card := Finset.card_le_univ _
      _ = ℓ := by simp
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hnext_inj] at hcard
  omega

private def pathVecOfIsPath' {G : SimpleGraph V} {a b : V} (p : G.Walk a b) (hp : p.IsPath) :
    PathVec G p.length where
  f i := p.getVert i.1
  inj i j hij := by
    have hnd : p.support.Nodup := hp.support_nodup
    have hi : i.1 < p.support.length := by rw [SimpleGraph.Walk.length_support]; exact i.2
    have hj : j.1 < p.support.length := by rw [SimpleGraph.Walk.length_support]; exact j.2
    have hgi : p.support[i.1]'hi = p.getVert i.1 :=
      (SimpleGraph.Walk.getVert_eq_support_getElem p (Nat.le_of_lt_succ i.2)).symm
    have hgj : p.support[j.1]'hj = p.getVert j.1 :=
      (SimpleGraph.Walk.getVert_eq_support_getElem p (Nat.le_of_lt_succ j.2)).symm
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (hgi.trans (hij.trans hgj.symm)))
  adj i := SimpleGraph.Walk.adj_getVert_succ p i.2

omit [Fintype V] in
private lemma exists_pathVec_of_reachIn' {G : SimpleGraph V} {S : Finset V} {u v : V}
    (h : ReachIn G S u v) :
    ∃ (p : ℕ) (P : PathVec G p), P.f 0 = u ∧ P.f (Fin.last p) = v ∧ ∀ t, P.f t ∈ S := by
  obtain ⟨w, hw⟩ := h
  let q := w.toPath
  refine ⟨q.1.length, pathVecOfIsPath' q.1 q.2, SimpleGraph.Walk.getVert_zero q.1,
    SimpleGraph.Walk.getVert_length q.1, fun t =>
      hw _ (SimpleGraph.Walk.support_toPath_subset_support w (SimpleGraph.Walk.getVert_mem_support q.1 t.1))⟩

private def pathVecAppendOne {G : SimpleGraph V} {p : ℕ} {S : Finset V}
    (P : PathVec G p) (hPS : ∀ t, P.f t ∈ S) {x : V} (hx : x ∉ S)
    (hadj : G.Adj (P.f (Fin.last p)) x) : PathVec G (p + 1) where
  f t := if h : t.1 ≤ p then P.f ⟨t.1, by omega⟩ else x
  inj a b hab := by
    dsimp only at hab
    by_cases ha : a.1 ≤ p <;> by_cases hb : b.1 ≤ p
    · rw [dif_pos ha, dif_pos hb] at hab
      have := congrArg Fin.val (P.inj hab); dsimp at this; exact Fin.ext this
    · rw [dif_pos ha, dif_neg hb] at hab; exact absurd (hab ▸ hPS _) hx
    · rw [dif_neg ha, dif_pos hb] at hab; exact absurd (hab.symm ▸ hPS _) hx
    · exact Fin.ext (by omega)
  adj t := by
    have h1 : (t.castSucc).1 ≤ p := by simp; omega
    rw [dif_pos h1]
    by_cases h2 : (t.succ).1 ≤ p
    · rw [dif_pos h2]
      have ht : t.1 < p := by simp at h2; omega
      have hpadj := P.adj ⟨t.1, ht⟩
      have hc : (⟨(t.castSucc).1, by omega⟩ : Fin (p + 1)) = (⟨t.1, ht⟩ : Fin p).castSucc := Fin.ext rfl
      have hs : (⟨(t.succ).1, by omega⟩ : Fin (p + 1)) = (⟨t.1, ht⟩ : Fin p).succ := Fin.ext rfl
      rw [hc, hs]; exact hpadj
    · rw [dif_neg h2]
      have ht : t.1 = p := by simp at h2; omega
      have hlast : (⟨(t.castSucc).1, by omega⟩ : Fin (p + 1)) = Fin.last p := Fin.ext (by simp [Fin.last, ht])
      rw [hlast]; exact hadj

private def pathVecPrependOne {G : SimpleGraph V} {p : ℕ} {S : Finset V}
    (P : PathVec G p) (hPS : ∀ t, P.f t ∈ S) {x : V} (hx : x ∉ S)
    (hadj : G.Adj x (P.f 0)) : PathVec G (p + 1) where
  f t := if h : t.1 = 0 then x else P.f ⟨t.1 - 1, by omega⟩
  inj a b hab := by
    dsimp only at hab
    by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
    · exact Fin.ext (by omega)
    · rw [dif_pos ha, dif_neg hb] at hab; exact absurd (hab.symm ▸ hPS _) hx
    · rw [dif_neg ha, dif_pos hb] at hab; exact absurd (hab ▸ hPS _) hx
    · rw [dif_neg ha, dif_neg hb] at hab
      have := congrArg Fin.val (P.inj hab); dsimp at this; exact Fin.ext (by omega)
  adj t := by
    have hsucc : (t.succ).1 ≠ 0 := by simp
    rw [dif_neg hsucc]
    by_cases h0 : (t.castSucc).1 = 0
    · rw [dif_pos h0]
      have hzero : (⟨(t.succ).1 - 1, by omega⟩ : Fin (p + 1)) = 0 := Fin.ext (by simp at h0 ⊢; omega)
      rw [hzero]; exact hadj
    · rw [dif_neg h0]
      have htne : t.1 ≠ 0 := by simpa [Fin.val_castSucc] using h0
      have ht1 : 1 ≤ t.1 := by omega
      have ht : t.1 - 1 < p := by omega
      have hpadj := P.adj ⟨t.1 - 1, ht⟩
      have hc : (⟨(t.castSucc).1 - 1, by rw [Fin.val_castSucc]; omega⟩ : Fin (p + 1)) =
          (⟨t.1 - 1, ht⟩ : Fin p).castSucc := Fin.ext (by simp)
      have hs : (⟨(t.succ).1 - 1, by rw [Fin.val_succ]; omega⟩ : Fin (p + 1)) =
          (⟨t.1 - 1, ht⟩ : Fin p).succ := Fin.ext (by simp; omega)
      rw [hc, hs]; exact hpadj

omit [Fintype V] [DecidableEq V] in
private lemma pathVecAppendOne_mem {G : SimpleGraph V} {p : ℕ} {S : Finset V}
    (P : PathVec G p) (hPS : ∀ t, P.f t ∈ S) {x : V} (hx : x ∉ S)
    (hadj : G.Adj (P.f (Fin.last p)) x) (t : Fin (p + 2)) :
    (pathVecAppendOne P hPS hx hadj).f t = x ∨ (pathVecAppendOne P hPS hx hadj).f t ∈ S := by
  dsimp [pathVecAppendOne]; split_ifs
  · exact Or.inr (hPS _)
  · exact Or.inl rfl

omit [Fintype V] [DecidableEq V] in
private lemma pathVecAppendOne_zero {G : SimpleGraph V} {p : ℕ} {S : Finset V}
    (P : PathVec G p) (hPS : ∀ t, P.f t ∈ S) {x : V} (hx : x ∉ S)
    (hadj : G.Adj (P.f (Fin.last p)) x) :
    (pathVecAppendOne P hPS hx hadj).f 0 = P.f 0 := by
  dsimp [pathVecAppendOne]

omit [Fintype V] [DecidableEq V] in
private lemma pathVecAppendOne_last {G : SimpleGraph V} {p : ℕ} {S : Finset V}
    (P : PathVec G p) (hPS : ∀ t, P.f t ∈ S) {x : V} (hx : x ∉ S)
    (hadj : G.Adj (P.f (Fin.last p)) x) :
    (pathVecAppendOne P hPS hx hadj).f (Fin.last (p + 1)) = x := by
  dsimp [pathVecAppendOne, Fin.last]; rw [dif_neg (by omega)]

omit [Fintype V] [DecidableEq V] in
private lemma pathVecPrependOne_mem {G : SimpleGraph V} {p : ℕ} {S : Finset V}
    (P : PathVec G p) (hPS : ∀ t, P.f t ∈ S) {x : V} (hx : x ∉ S)
    (hadj : G.Adj x (P.f 0)) (t : Fin (p + 2)) :
    (pathVecPrependOne P hPS hx hadj).f t = x ∨ (pathVecPrependOne P hPS hx hadj).f t ∈ S := by
  dsimp [pathVecPrependOne]; split_ifs
  · exact Or.inl rfl
  · exact Or.inr (hPS _)

omit [Fintype V] [DecidableEq V] in
private lemma pathVecPrependOne_zero {G : SimpleGraph V} {p : ℕ} {S : Finset V}
    (P : PathVec G p) (hPS : ∀ t, P.f t ∈ S) {x : V} (hx : x ∉ S)
    (hadj : G.Adj x (P.f 0)) :
    (pathVecPrependOne P hPS hx hadj).f 0 = x := by
  dsimp [pathVecPrependOne]

omit [Fintype V] [DecidableEq V] in
private lemma pathVecPrependOne_last {G : SimpleGraph V} {p : ℕ} {S : Finset V}
    (P : PathVec G p) (hPS : ∀ t, P.f t ∈ S) {x : V} (hx : x ∉ S)
    (hadj : G.Adj x (P.f 0)) :
    (pathVecPrependOne P hPS hx hadj).f (Fin.last (p + 1)) = P.f (Fin.last p) := by
  dsimp [pathVecPrependOne, Fin.last]

omit [Fintype V] [DecidableEq V] in
private lemma exists_edge_leaving_walk {G : SimpleGraph V} {A S : Finset V}
    {x y : V} (q : G.Walk x y) (hx : x ∈ A) (hy : y ∉ A) (hq : ∀ z ∈ q.support, z ∈ S) :
    ∃ a ∈ A, ∃ b ∈ S, b ∉ A ∧ G.Adj a b := by
  induction q with
  | nil => exact absurd hx hy
  | @cons u v w huv rest ih =>
    have hvS : v ∈ S := hq v (List.mem_cons_of_mem _ (Walk.start_mem_support rest))
    by_cases hvA : v ∈ A
    · exact ih hvA hy (fun z hz => hq z (List.mem_cons_of_mem _ hz))
    · exact ⟨u, hx, v, hvS, hvA, huv⟩

private lemma exists_first_hit_cycle' {G : SimpleGraph V} {ℓ : ℕ} (C : CycleVec G ℓ)
    (S : Finset V) {u c₀ : V} (w : G.Walk u c₀)
    (hu : u ∉ C.verts) (hc₀ : c₀ ∈ C.verts) (hw : ∀ x ∈ w.support, x ∈ S) :
    ∃ a ∈ (Finset.univ \ C.verts) ∩ S, ∃ c ∈ C.verts ∩ S, G.Adj a c ∧
      ReachIn G ((Finset.univ \ C.verts) ∩ S) u a := by
  induction w with
  | nil => exact absurd hc₀ hu
  | @cons x y z hadj rest ih =>
    have hxS : x ∈ S := hw x (by simp)
    have hyS : y ∈ S := hw y (by simp)
    have hxR : x ∈ (Finset.univ \ C.verts) ∩ S :=
      Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hu⟩, hxS⟩
    by_cases hyC : y ∈ C.verts
    · exact ⟨x, hxR, y, Finset.mem_inter.mpr ⟨hyC, hyS⟩, hadj, rIn_refl G _ hxR⟩
    · have hrest : ∀ v ∈ rest.support, v ∈ S := fun v hv => hw v (by simp [hv])
      obtain ⟨a, haRS, c, hcCS, hac, ⟨q, hq⟩⟩ := ih hyC hc₀ hrest
      refine ⟨a, haRS, c, hcCS, hac, ⟨SimpleGraph.Walk.cons hadj q, fun v hv => ?_⟩⟩
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
      rcases hv with rfl | hvq
      · exact hxR
      · exact hq v hvq

private lemma cycDist6_cases (i j : Fin 6) (h : 3 ≤ cycDistU 6 i.1 j.1) :
    j = ⟨(i.1 + 3) % 6, Nat.mod_lt _ (by omega)⟩ := by
  revert i j h; decide

private lemma cycDist7_cases (i j : Fin 7) (h : 3 ≤ cycDistU 7 i.1 j.1) :
    j = ⟨(i.1 + 3) % 7, Nat.mod_lt _ (by omega)⟩ ∨
    j = nextIdx (⟨(i.1 + 3) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) := by
  revert i j h; decide

private lemma cycDist_lt3_or_eq_67 {ℓ : ℕ} (hℓ : ℓ = 6 ∨ ℓ = 7) (i : Fin ℓ) (J : Finset (Fin ℓ))
    (hJ3 : 3 ≤ J.card) (hno : ∀ j ∈ J, nextIdx j ∉ J)
    (hdist : ∀ j ∈ J, j = i ∨ 3 ≤ cycDistU ℓ i.1 j.1) : False := by
  rcases hℓ with rfl | rfl
  · let b : Fin 6 := ⟨(i.1 + 3) % 6, Nat.mod_lt _ (by omega)⟩
    have hsub : J ⊆ {i, b} := fun j hj => by
      rcases hdist j hj with hji | hd
      · rw [hji]; exact Finset.mem_insert_self i _
      · rw [cycDist6_cases i j hd]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    simp at hle; omega
  · let a : Fin 7 := ⟨(i.1 + 3) % 7, Nat.mod_lt _ (by omega)⟩
    let b : Fin 7 := nextIdx a
    have hsub : J ⊆ {i, a, b} := fun j hj => by
      rcases hdist j hj with hji | hd
      · rw [hji]; exact Finset.mem_insert_self i _
      · rcases cycDist7_cases i j hd with hja | hjb
        · rw [hja]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self a _)
        · rw [hjb]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    by_cases haJ : a ∈ J
    · have hb_not : b ∉ J := hno a haJ
      have hsub2 : J ⊆ {i, a} := fun j hj => by
        rcases Finset.mem_insert.mp (hsub hj) with hji | h1
        · rw [hji]; exact Finset.mem_insert_self i _
        · rcases Finset.mem_insert.mp h1 with hja | h2
          · rw [hja]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self a)
          · exact absurd (Finset.mem_singleton.mp h2 ▸ hj) hb_not
      have hle := (Finset.card_le_card hsub2).trans (Finset.card_insert_le _ _); simp at hle; omega
    · have hsub2 : J ⊆ {i, b} := fun j hj => by
        rcases Finset.mem_insert.mp (hsub hj) with hji | h1
        · rw [hji]; exact Finset.mem_insert_self i _
        · rcases Finset.mem_insert.mp h1 with hja | h2
          · exact absurd (hja ▸ hj) haJ
          · exact Finset.mem_insert_of_mem h2
      have hle := (Finset.card_le_card hsub2).trans (Finset.card_insert_le _ _); simp at hle; omega

/-- **Building Block 2 (Dirac `d = 4` longest-cycle bound)**:
In any 2-connected graph `G` with `δ(G) ≥ 4` and `8 ≤ |V|`, every longest cycle `C` has length `8 ≤ ℓ`. -/
theorem s4_twoConn_longest_cycle_ge_8 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTwo : IsTwoConnected G) (hmin : ∀ v : V, 4 ≤ G.degree v)
    (hn : 8 ≤ Fintype.card V)
    {ℓ : ℕ} (C : CycleVec G ℓ)
    (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec G ℓ')) :
    8 ≤ ℓ := by
  by_contra hlt
  have hℓ7 : ℓ ≤ 7 := by omega
  have hℓ3 : 3 ≤ ℓ := C.hm
  let R := Finset.univ \ C.verts
  have hRcard : R.card = Fintype.card V - ℓ := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, C.card_verts]
  obtain ⟨x, hxR⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
  let K := R.filter (fun w => ReachIn G R x w)
  have hxK : x ∈ K := Finset.mem_filter.mpr ⟨hxR, rIn_refl G R hxR⟩
  have hK_sub_R : K ⊆ R := Finset.filter_subset _ _
  have hK_out : ∀ w ∈ K, w ∉ C.verts := fun w hw => (Finset.mem_sdiff.mp (hK_sub_R hw)).2
  have hK_closed : ∀ v ∈ K, ∀ w ∈ R, G.Adj v w → w ∈ K := fun v hv w hw hvw =>
    Finset.mem_filter.mpr ⟨hw, rIn_trans G R (Finset.mem_filter.mp hv).2 (rIn_step G R (hK_sub_R hv) hw hvw)⟩
  have hK_reach : ∀ a ∈ K, ∀ b ∈ K, ReachIn G K a b := by
    have hreach_x : ∀ w ∈ K, ReachIn G K x w := fun w hw => by
      obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hw).2
      refine ⟨p, ?_⟩
      have hwalk : ∀ {u v : V} (q : G.Walk u v), u ∈ K → (∀ z ∈ q.support, z ∈ R) →
          ∀ z ∈ q.support, z ∈ K := by
        intro u v q; induction q with
        | nil => intro hu _ z hz; simp at hz; exact hz ▸ hu
        | @cons a1 a2 _ hadj rest ih =>
          intro ha1 hq z hz; simp only [Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz'
          · exact ha1
          · have ha2R : a2 ∈ R := hq a2 (List.mem_cons_of_mem _ (Walk.start_mem_support rest))
            exact ih (hK_closed a1 ha1 a2 ha2R hadj) (fun y hy => hq y (List.mem_cons_of_mem _ hy)) z hz'
      exact hwalk p hxK hp
    intro a ha b hb
    exact rIn_trans G K (rIn_symm G K (hreach_x a ha)) (hreach_x b hb)
  -- Helper: cycle-neighbor set of a vertex w ∈ K
  have hno_p2 : ∀ (p : ℕ) (P : PathVec G p), 2 ≤ p → (∀ t, P.f t ∈ K) →
      ∀ (i j : Fin ℓ), i ≠ j → G.Adj (P.f 0) (C.f i) → G.Adj (P.f (Fin.last p)) (C.f j) → False := by
    intro p P hp hPK i j hij h1 h2
    have hd := longest_cycle_path_dist_ge C hmax P (fun t => hK_out _ (hPK t)) i j hij h1 h2
    have h2d := two_mul_cycDist_le i.2 j.2
    omega
  -- Split on K.card = 1, K.card = 2, or 3 ≤ K.card
  by_cases hK1 : K.card = 1
  · have hKeq : K = {x} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hxK, fun w hw => by
      by_contra hne
      have h2 := Finset.card_le_card (show ({x, w} : Finset V) ⊆ K from fun z hz => by
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hxK
        · rw [Finset.mem_singleton.mp hz']; exact hw)
      rw [Finset.card_pair (Ne.symm hne)] at h2; omega⟩
    have hNx_sub : G.neighborFinset x ⊆ C.verts := fun w hw => by
      by_contra hwNot
      have hwR : w ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwNot⟩
      have hwK : w ∈ K := hK_closed x hxK w hwR ((G.mem_neighborFinset x w).mp hw)
      exact ((G.mem_neighborFinset x w).mp hw).ne (Finset.mem_singleton.mp (hKeq ▸ hwK)).symm
    let J : Finset (Fin ℓ) := Finset.univ.filter (fun i => G.Adj x (C.f i))
    have hJcard : 4 ≤ J.card := by
      have himg : J.image C.f = G.neighborFinset x := by
        ext v; simp only [J, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, G.mem_neighborFinset]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hxv
          obtain ⟨i, rfl⟩ := (CycleVec.mem_verts C).mp (hNx_sub ((G.mem_neighborFinset x v).mpr hxv))
          exact ⟨i, hxv, rfl⟩
      rw [← Finset.card_image_of_injective J C.inj, himg, G.card_neighborFinset_eq_degree]
      exact hmin x
    have hno : ∀ i ∈ J, nextIdx i ∉ J := fun i hi hni =>
      no_consecutive_nbr_of_longest C hmax (hK_out x hxK) i
        ⟨(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hni).2⟩
    have hle := no_consec_fin_card_bound' (by omega) J hno
    omega
  · by_cases hK2 : K.card = 2
    · obtain ⟨y, hyE⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hxK, hK2]; omega : 0 < (K.erase x).card)
      have hyx : y ≠ x := (Finset.mem_erase.mp hyE).1
      have hyK : y ∈ K := (Finset.mem_erase.mp hyE).2
      have hKeq : K = {x, y} := Finset.eq_of_subset_of_card_le
        (fun w hw => by
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact hxK
          · rw [Finset.mem_singleton.mp hw']; exact hyK)
        (by rw [Finset.card_pair hyx.symm, hK2]) |> Eq.symm
      -- x and y are adjacent
      have hxy : G.Adj x y := by
        obtain ⟨p, P, hP0, hPe, hPK⟩ := exists_pathVec_of_reachIn' (hK_reach x hxK y hyK)
        have hp1 : 1 ≤ p := by
          by_contra h0; have hp0 : p = 0 := by omega
          subst hp0; exact hyx (hPe.symm.trans (by simpa [Fin.last] using hP0))
        have h1K : P.f ⟨1, by omega⟩ ∈ K := hPK _
        have h1ne : P.f ⟨1, by omega⟩ ≠ x := fun h => by
          have := congrArg Fin.val (P.inj (h.trans hP0.symm)); dsimp at this; omega
        have h1y : P.f ⟨1, by omega⟩ = y := by
          rw [hKeq, Finset.mem_insert, Finset.mem_singleton] at h1K
          exact h1K.resolve_left h1ne
        have hadj0 := P.adj ⟨0, by omega⟩
        have hc0 : (⟨0, by omega⟩ : Fin p).castSucc = 0 := Fin.ext rfl
        have hs0 : (⟨0, by omega⟩ : Fin p).succ = ⟨1, by omega⟩ := Fin.ext rfl
        rw [hc0, hs0, hP0, h1y] at hadj0; exact hadj0
      -- Both x and y have ≥ 3 neighbors on C
      have hdegC3 : ∀ z ∈ K, 3 ≤ (Finset.univ.filter (fun i : Fin ℓ => G.Adj z (C.f i))).card := fun z hzK => by
        let Jz := Finset.univ.filter (fun i : Fin ℓ => G.Adj z (C.f i))
        have himg : Jz.image C.f = G.neighborFinset z ∩ C.verts := by
          ext v; simp only [Jz, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_inter, G.mem_neighborFinset, CycleVec.mem_verts]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact ⟨hi, i, rfl⟩
          · rintro ⟨hzv, i, rfl⟩; exact ⟨i, hzv, rfl⟩
        have hsub : G.neighborFinset z ⊆ (G.neighborFinset z ∩ C.verts) ∪ K.erase z := fun w hw => by
          by_cases hwC : w ∈ C.verts
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, hwC⟩)
          · have hwR : w ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwC⟩
            have hwK : w ∈ K := hK_closed z hzK w hwR ((G.mem_neighborFinset z w).mp hw)
            exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨((G.mem_neighborFinset z w).mp hw).ne.symm, hwK⟩)
        have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        rw [G.card_neighborFinset_eq_degree, Finset.card_erase_of_mem hzK, hK2,
            ← himg, Finset.card_image_of_injective Jz C.inj] at hle
        change 3 ≤ Jz.card
        have := hmin z; omega
      let Ix := Finset.univ.filter (fun i : Fin ℓ => G.Adj x (C.f i))
      let Jy := Finset.univ.filter (fun i : Fin ℓ => G.Adj y (C.f i))
      have hIx3 : 3 ≤ Ix.card := hdegC3 x hxK
      have hJy3 : 3 ≤ Jy.card := hdegC3 y hyK
      have hnoJ : ∀ j ∈ Jy, nextIdx j ∉ Jy := fun j hj hnj =>
        no_consecutive_nbr_of_longest C hmax (hK_out y hyK) j
          ⟨(Finset.mem_filter.mp hj).2, (Finset.mem_filter.mp hnj).2⟩
      have hℓ6 : 6 ≤ ℓ := by have := no_consec_fin_card_bound' (by omega) Jy hnoJ; omega
      obtain ⟨i0, hi0⟩ := Finset.card_pos.mp (by omega : 0 < Ix.card)
      have hdist : ∀ j ∈ Jy, j = i0 ∨ 3 ≤ cycDistU ℓ i0.1 j.1 := fun j hj => by
        by_cases hji : j = i0
        · exact Or.inl hji
        · right
          let P1 : PathVec G 1 :=
            { f := fun t => if t.1 = 0 then x else y
              inj := fun a b hab => Fin.ext (by
                dsimp at hab; by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
                · omega
                · rw [if_pos ha, if_neg hb] at hab; exact absurd hab hyx.symm
                · rw [if_neg ha, if_pos hb] at hab; exact absurd hab hyx
                · omega)
              adj := fun t => by
                have h0 : (t.castSucc).1 = 0 := by simp
                have h1 : (t.succ).1 ≠ 0 := by simp
                rw [if_pos h0, if_neg h1]; exact hxy }
          have hP1out : ∀ t : Fin 2, P1.f t ∉ C.verts := fun t => by
            dsimp [P1]; split_ifs
            · exact hK_out x hxK
            · exact hK_out y hyK
          exact longest_cycle_path_dist_ge C hmax P1 hP1out i0 j (Ne.symm hji)
            (by simpa [P1] using (Finset.mem_filter.mp hi0).2)
            (by simpa [P1, Fin.last] using (Finset.mem_filter.mp hj).2)
      exact cycDist_lt3_or_eq_67 (by omega) i0 Jy hJy3 hnoJ hdist
    · -- Case 3: 3 ≤ K.card
      have hK3 : 3 ≤ K.card := by have := Finset.card_pos.mpr ⟨x, hxK⟩; omega
      let A := K.filter (fun w => ∃ c ∈ C.verts, G.Adj w c)
      let CA := C.verts.filter (fun c => ∃ w ∈ K, G.Adj w c)
      have hA2 : 2 ≤ A.card := twoConn_attach_card_ge_two hTwo C hxR (by change 2 ≤ K.card; omega)
      have hCA2 : 2 ≤ CA.card := by
        have hCAne : CA.Nonempty := by
          obtain ⟨a, haA⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
          obtain ⟨c, hcC, hac⟩ := (Finset.mem_filter.mp haA).2
          exact ⟨c, Finset.mem_filter.mpr ⟨hcC, a, (Finset.mem_filter.mp haA).1, hac⟩⟩
        by_contra hlt2
        have hCA1 : CA.card = 1 := by have := Finset.card_pos.mpr hCAne; omega
        obtain ⟨c0, hc0eq⟩ := Finset.card_eq_one.mp hCA1
        have hc0CA : c0 ∈ CA := hc0eq ▸ Finset.mem_singleton_self c0
        have hc0C : c0 ∈ C.verts := (Finset.mem_filter.mp hc0CA).1
        obtain ⟨c1, hc1E⟩ := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem hc0C, C.card_verts]; omega : 0 < (C.verts.erase c0).card)
        have hc1_ne : c1 ≠ c0 := (Finset.mem_erase.mp hc1E).1
        have hc1C : c1 ∈ C.verts := (Finset.mem_erase.mp hc1E).2
        have hx_er : x ∈ Finset.univ.erase c0 :=
          Finset.mem_erase.mpr ⟨fun h => hK_out x hxK (h ▸ hc0C), Finset.mem_univ x⟩
        have hc1_er : c1 ∈ Finset.univ.erase c0 := Finset.mem_erase.mpr ⟨hc1_ne, Finset.mem_univ c1⟩
        obtain ⟨p, hp⟩ := (hTwo.2 c0).2 x hx_er c1 hc1_er
        obtain ⟨w, hwRS, c, hcCS, hwc, hxw⟩ := exists_first_hit_cycle' C (Finset.univ.erase c0) p
          (hK_out x hxK) hc1C hp
        have hwR : w ∈ R := (Finset.mem_inter.mp hwRS).1
        have hxwR : ReachIn G R x w := reachIn_mono_sub G Finset.inter_subset_left hxw
        have hwK : w ∈ K := Finset.mem_filter.mpr ⟨hwR, hxwR⟩
        have hcC : c ∈ C.verts := (Finset.mem_inter.mp hcCS).1
        have hc_ne : c ≠ c0 := (Finset.mem_erase.mp (Finset.mem_inter.mp hcCS).2).1
        exact hc_ne (Finset.mem_singleton.mp (hc0eq ▸ Finset.mem_filter.mpr ⟨hcC, w, hwK, hwc⟩))
      -- Step 2: pick distinct a ≠ b ∈ K with distinct cycle neighbors i ≠ j : Fin ℓ
      have hex_pair : ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ ∃ i j : Fin ℓ, i ≠ j ∧ G.Adj a (C.f i) ∧ G.Adj b (C.f j) := by
        obtain ⟨a, haA⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
        have haK : a ∈ K := (Finset.mem_filter.mp haA).1
        obtain ⟨c1, hc1C, hac1⟩ := (Finset.mem_filter.mp haA).2
        have hc1CA : c1 ∈ CA := Finset.mem_filter.mpr ⟨hc1C, a, haK, hac1⟩
        obtain ⟨c2, hc2E⟩ := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem hc1CA]; omega : 0 < (CA.erase c1).card)
        have hc2_ne1 : c2 ≠ c1 := (Finset.mem_erase.mp hc2E).1
        have hc2CA : c2 ∈ CA := (Finset.mem_erase.mp hc2E).2
        have hc2C : c2 ∈ C.verts := (Finset.mem_filter.mp hc2CA).1
        obtain ⟨b', hb'K, hb'c2⟩ := (Finset.mem_filter.mp hc2CA).2
        by_cases hb'a : b' = a
        · rw [hb'a] at hb'c2
          obtain ⟨b, hbE⟩ := Finset.card_pos.mp (by
            rw [Finset.card_erase_of_mem haA]; omega : 0 < (A.erase a).card)
          have hba : b ≠ a := (Finset.mem_erase.mp hbE).1
          have hbA : b ∈ A := (Finset.mem_erase.mp hbE).2
          have hbK : b ∈ K := (Finset.mem_filter.mp hbA).1
          obtain ⟨c, hcC, hbc⟩ := (Finset.mem_filter.mp hbA).2
          obtain ⟨i1, rfl⟩ := (CycleVec.mem_verts C).mp hc1C
          obtain ⟨i2, rfl⟩ := (CycleVec.mem_verts C).mp hc2C
          obtain ⟨ic, rfl⟩ := (CycleVec.mem_verts C).mp hcC
          by_cases hci1 : ic = i1
          · exact ⟨a, haK, b, hbK, hba.symm, i2, ic, fun h => hc2_ne1 (by rw [h, hci1]), hb'c2, hbc⟩
          · exact ⟨a, haK, b, hbK, hba.symm, i1, ic, Ne.symm hci1, hac1, hbc⟩
        · obtain ⟨i1, rfl⟩ := (CycleVec.mem_verts C).mp hc1C
          obtain ⟨i2, rfl⟩ := (CycleVec.mem_verts C).mp hc2C
          exact ⟨a, haK, b', hb'K, Ne.symm hb'a, i1, i2, fun h => hc2_ne1 (by rw [h]), hac1, hb'c2⟩
      obtain ⟨a, haK, b, hbK, hab_ne, i, j, hij, hai, hbj⟩ := hex_pair
      -- Step 3: G.Adj a b
      have hab : G.Adj a b := by
        obtain ⟨p, P, hP0, hPe, hPK⟩ := exists_pathVec_of_reachIn' (hK_reach a haK b hbK)
        have hp1 : 1 ≤ p := by
          by_contra h0; have hp0 : p = 0 := by omega
          subst hp0; exact hab_ne (hP0.symm.trans (by simpa [Fin.last] using hPe))
        have hp_eq1 : p = 1 := by
          by_contra hne
          exact hno_p2 p P (by omega) hPK i j hij (hP0.symm ▸ hai) (hPe.symm ▸ hbj)
        subst hp_eq1
        have hadj0 := P.adj ⟨0, by omega⟩
        have hc0 : (⟨0, by omega⟩ : Fin 1).castSucc = 0 := Fin.ext rfl
        have hs0 : (⟨0, by omega⟩ : Fin 1).succ = Fin.last 1 := Fin.ext rfl
        rw [hc0, hs0, hP0, hPe] at hadj0; exact hadj0
      -- Step 4: pick z ∈ K \ {a, b} and its component Bz in K' = K \ {a, b}
      let K' := (K.erase a).erase b
      have hK'pos : 0 < K'.card := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab_ne.symm, hbK⟩),
            Finset.card_erase_of_mem haK]; omega
      obtain ⟨z, hzK'⟩ := Finset.card_pos.mp hK'pos
      let Bz := K'.filter (fun w => ReachIn G K' z w)
      have hzBz : z ∈ Bz := Finset.mem_filter.mpr ⟨hzK', rIn_refl G K' hzK'⟩
      have hBz_sub_K' : Bz ⊆ K' := Finset.filter_subset _ _
      have hBz_sub_K : Bz ⊆ K := hBz_sub_K'.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
      have ha_notBz : a ∉ Bz := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hBz_sub_K' h)).2).1 rfl
      have hb_notBz : b ∉ Bz := fun h => (Finset.mem_erase.mp (hBz_sub_K' h)).1 rfl
      have hBz_closed : ∀ v ∈ Bz, ∀ w ∈ K', G.Adj v w → w ∈ Bz := fun v hv w hw hvw =>
        Finset.mem_filter.mpr ⟨hw, rIn_trans G K' (Finset.mem_filter.mp hv).2 (rIn_step G K' (hBz_sub_K' hv) hw hvw)⟩
      have hBz_reach : ∀ u1 ∈ Bz, ∀ u2 ∈ Bz, ReachIn G Bz u1 u2 := by
        have hrx : ∀ w ∈ Bz, ReachIn G Bz z w := fun w hw => by
          obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hw).2
          refine ⟨p, ?_⟩
          have hwalk : ∀ {u1 u2 : V} (q : G.Walk u1 u2), u1 ∈ Bz → (∀ t ∈ q.support, t ∈ K') →
              ∀ t ∈ q.support, t ∈ Bz := by
            intro u1 u2 q; induction q with
            | nil => intro hu1 _ t ht; simp at ht; exact ht ▸ hu1
            | @cons v1 v2 _ hadj rest ih =>
              intro hv1 hq t ht; simp only [Walk.support_cons, List.mem_cons] at ht
              rcases ht with rfl | ht'
              · exact hv1
              · have hv2K' : v2 ∈ K' := hq v2 (List.mem_cons_of_mem _ (Walk.start_mem_support rest))
                exact ih (hBz_closed v1 hv1 v2 hv2K' hadj) (fun y hy => hq y (List.mem_cons_of_mem _ hy)) t ht'
          exact hwalk p hzBz hp
        intro u1 hu1 u2 hu2
        exact rIn_trans G Bz (rIn_symm G Bz (hrx u1 hu1)) (hrx u2 hu2)
      -- Step 5: Bz cannot touch BOTH a and b
      have hnot_both : ¬ ((∃ u1 ∈ Bz, G.Adj a u1) ∧ (∃ u2 ∈ Bz, G.Adj b u2)) := by
        rintro ⟨⟨u1, hu1, hau1⟩, ⟨u2, hu2, hbu2⟩⟩
        obtain ⟨q, Q, hQ0, hQe, hQBz⟩ := exists_pathVec_of_reachIn' (hBz_reach u1 hu1 u2 hu2)
        let Q1 := pathVecPrependOne Q hQBz ha_notBz (hQ0.symm ▸ hau1)
        have hQ1_in : ∀ t, Q1.f t ∈ insert a Bz := fun t => by
          rcases pathVecPrependOne_mem Q hQBz ha_notBz (hQ0.symm ▸ hau1) t with h | h
          · rw [show Q1.f t = a from h]; exact Finset.mem_insert_self a Bz
          · exact Finset.mem_insert_of_mem h
        have hb_not_ins : b ∉ insert a Bz := fun h => by
          rcases Finset.mem_insert.mp h with hba | hbBz
          · exact hab_ne hba.symm
          · exact hb_notBz hbBz
        have hQ1_last : Q1.f (Fin.last (q + 1)) = u2 :=
          (pathVecPrependOne_last Q hQBz ha_notBz (hQ0.symm ▸ hau1)).trans hQe
        let Q2 := pathVecAppendOne Q1 hQ1_in hb_not_ins (hQ1_last.symm ▸ hbu2.symm)
        have hQ2_K : ∀ t, Q2.f t ∈ K := fun t => by
          rcases pathVecAppendOne_mem Q1 hQ1_in hb_not_ins (hQ1_last.symm ▸ hbu2.symm) t with h | h
          · rw [show Q2.f t = b from h]; exact hbK
          · rcases Finset.mem_insert.mp h with h1 | h1
            · rw [h1]; exact haK
            · exact hBz_sub_K h1
        have hQ2_0 : Q2.f 0 = a :=
          (pathVecAppendOne_zero Q1 hQ1_in hb_not_ins _).trans (pathVecPrependOne_zero Q hQBz ha_notBz _)
        have hQ2_last : Q2.f (Fin.last (q + 2)) = b :=
          pathVecAppendOne_last Q1 hQ1_in hb_not_ins _
        exact hno_p2 (q + 2) Q2 (by omega) hQ2_K i j hij (hQ2_0.symm ▸ hai) (hQ2_last.symm ▸ hbj)
      -- Step 6: Bz touches at least one of a, b
      have htouch_ab : (∃ u0 ∈ Bz, G.Adj a u0) ∨ (∃ u0 ∈ Bz, G.Adj b u0) := by
        obtain ⟨p, hp⟩ := hK_reach z (hBz_sub_K hzBz) a haK
        obtain ⟨u0, hu0Bz, v, hvK, hvNot, hu0v⟩ := exists_edge_leaving_walk p hzBz ha_notBz hp
        by_cases hva : v = a
        · exact Or.inl ⟨u0, hu0Bz, hva ▸ hu0v.symm⟩
        · by_cases hvb : v = b
          · exact Or.inr ⟨u0, hu0Bz, hvb ▸ hu0v.symm⟩
          · exfalso
            have hvK' : v ∈ K' := Finset.mem_erase.mpr ⟨hvb, Finset.mem_erase.mpr ⟨hva, hvK⟩⟩
            exact hvNot (hBz_closed u0 hu0Bz v hvK' hu0v)
      -- Steps 7-10: symmetric closure given a0 touches Bz and b0 does not
      have hclose : ∀ (a0 b0 : V) (i0 j0 : Fin ℓ),
          a0 ∈ K → b0 ∈ K → a0 ≠ b0 → i0 ≠ j0 →
          G.Adj a0 b0 → G.Adj a0 (C.f i0) → G.Adj b0 (C.f j0) →
          a0 ∉ Bz → b0 ∉ Bz →
          (∀ v ∈ Bz, ∀ w ∈ K, w ≠ a0 → w ≠ b0 → G.Adj v w → w ∈ Bz) →
          (∃ u0 ∈ Bz, G.Adj a0 u0) → (∀ w ∈ Bz, ¬ G.Adj b0 w) → False := by
        intro a0 b0 i0 j0 ha0K hb0K ha0b0 hi0j0 ha0b0_adj ha0i0 hb0j0 ha0_notBz hb0_notBz hBz_cl ⟨u0, hu0Bz, ha0u0⟩ hno_b0
        -- Step 7: every cycle neighbor of w ∈ Bz must be C.f j0
        have honly_j0 : ∀ w ∈ Bz, ∀ k : Fin ℓ, G.Adj w (C.f k) → k = j0 := by
          intro w hwBz k hwk
          by_contra hkj0
          obtain ⟨q, Q, hQ0, hQe, hQBz⟩ := exists_pathVec_of_reachIn' (hBz_reach w hwBz u0 hu0Bz)
          let Q1 := pathVecAppendOne Q hQBz ha0_notBz (hQe.symm ▸ ha0u0.symm)
          have hQ1_in : ∀ t, Q1.f t ∈ insert a0 Bz := fun t => by
            rcases pathVecAppendOne_mem Q hQBz ha0_notBz (hQe.symm ▸ ha0u0.symm) t with h | h
            · rw [show Q1.f t = a0 from h]; exact Finset.mem_insert_self a0 Bz
            · exact Finset.mem_insert_of_mem h
          have hb0_not_ins : b0 ∉ insert a0 Bz := fun h => by
            rcases Finset.mem_insert.mp h with hba | hbBz
            · exact ha0b0 hba.symm
            · exact hb0_notBz hbBz
          have hQ1_last : Q1.f (Fin.last (q + 1)) = a0 :=
            pathVecAppendOne_last Q hQBz ha0_notBz _
          let Q2 := pathVecAppendOne Q1 hQ1_in hb0_not_ins (hQ1_last.symm ▸ ha0b0_adj)
          have hQ2_K : ∀ t, Q2.f t ∈ K := fun t => by
            rcases pathVecAppendOne_mem Q1 hQ1_in hb0_not_ins (hQ1_last.symm ▸ ha0b0_adj) t with h | h
            · rw [show Q2.f t = b0 from h]; exact hb0K
            · rcases Finset.mem_insert.mp h with h1 | h1
              · rw [h1]; exact ha0K
              · exact hBz_sub_K h1
          have hQ2_0 : Q2.f 0 = w :=
            (pathVecAppendOne_zero Q1 hQ1_in hb0_not_ins _).trans
              ((pathVecAppendOne_zero Q hQBz ha0_notBz _).trans hQ0)
          have hQ2_last : Q2.f (Fin.last (q + 2)) = b0 :=
            pathVecAppendOne_last Q1 hQ1_in hb0_not_ins _
          exact hno_p2 (q + 2) Q2 (by omega) hQ2_K k j0 hkj0 (hQ2_0.symm ▸ hwk) (hQ2_last.symm ▸ hb0j0)
        -- Step 8: G.neighborFinset w ⊆ insert a0 (insert (C.f j0) Bz) for all w ∈ Bz, so 3 ≤ Bz.card
        have hBz_nbr : ∀ w ∈ Bz, G.neighborFinset w ⊆ insert a0 (insert (C.f j0) Bz) := fun w hwBz v hv => by
          have hwv : G.Adj w v := (G.mem_neighborFinset w v).mp hv
          by_cases hvC : v ∈ C.verts
          · obtain ⟨k, rfl⟩ := (CycleVec.mem_verts C).mp hvC
            rw [honly_j0 w hwBz k hwv]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · have hvK : v ∈ K := hK_closed w (hBz_sub_K hwBz) v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvC⟩) hwv
            by_cases hva0 : v = a0
            · rw [hva0]; exact Finset.mem_insert_self a0 _
            · have hvb0 : v ≠ b0 := fun h => hno_b0 w hwBz (h ▸ hwv.symm)
              exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hBz_cl w hwBz v hvK hva0 hvb0 hwv))
        have hBz_card3 : 3 ≤ Bz.card := by
          have hsub : G.neighborFinset z ⊆ insert a0 (insert (C.f j0) (Bz.erase z)) := fun v hv => by
            have hv_in := hBz_nbr z hzBz hv
            rcases Finset.mem_insert.mp hv_in with hva0 | h1
            · rw [hva0]; exact Finset.mem_insert_self a0 _
            · rcases Finset.mem_insert.mp h1 with hvj0 | h2
              · rw [hvj0]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_erase.mpr ⟨((G.mem_neighborFinset z v).mp hv).ne.symm, h2⟩))
          have hle := Finset.card_le_card hsub
          have h1 := Finset.card_insert_le a0 (insert (C.f j0) (Bz.erase z))
          have h2 := Finset.card_insert_le (C.f j0) (Bz.erase z)
          rw [G.card_neighborFinset_eq_degree] at hle
          rw [Finset.card_erase_of_mem hzBz] at h2
          have := hmin z; omega
        -- Step 9: ∃ w1 ∈ Bz, G.Adj w1 (C.f j0) (via G - a0 connected)
        have hex_w1 : ∃ w1 ∈ Bz, G.Adj w1 (C.f j0) := by
          have hz_er : z ∈ Finset.univ.erase a0 :=
            Finset.mem_erase.mpr ⟨fun h => ha0_notBz (h ▸ hzBz), Finset.mem_univ z⟩
          have hb0_er : b0 ∈ Finset.univ.erase a0 :=
            Finset.mem_erase.mpr ⟨ha0b0.symm, Finset.mem_univ b0⟩
          obtain ⟨p, hp⟩ := (hTwo.2 a0).2 z hz_er b0 hb0_er
          obtain ⟨w1, hw1Bz, v, hv_er, hvNot, hw1v⟩ := exists_edge_leaving_walk p hzBz hb0_notBz hp
          have hv_in := hBz_nbr w1 hw1Bz ((G.mem_neighborFinset w1 v).mpr hw1v)
          have hva0 : v ≠ a0 := (Finset.mem_erase.mp hv_er).1
          rcases Finset.mem_insert.mp hv_in with rfl | h1
          · exact absurd rfl hva0
          · rcases Finset.mem_insert.mp h1 with rfl | hvBz
            · exact ⟨w1, hw1Bz, hw1v⟩
            · exact absurd hvBz hvNot
        obtain ⟨w1, hw1Bz, hw1j0⟩ := hex_w1
        -- Helper: path in Bz between distinct w, u with w ~ C.f j0 and u ~ a0 gives p ≥ 2 path!
        have hpath_wu : ∀ w ∈ Bz, ∀ u ∈ Bz, w ≠ u → G.Adj w (C.f j0) → G.Adj u a0 → False := by
          intro w hwBz u huBz hwu hwj0 hua0
          obtain ⟨q, Q, hQ0, hQe, hQBz⟩ := exists_pathVec_of_reachIn' (hBz_reach w hwBz u huBz)
          have hq1 : 1 ≤ q := by
            by_contra h0; have hq0 : q = 0 := by omega
            subst hq0; exact hwu (hQ0.symm.trans (by simpa [Fin.last] using hQe))
          let Q1 := pathVecAppendOne Q hQBz ha0_notBz (hQe.symm ▸ hua0)
          have hQ1_K : ∀ t, Q1.f t ∈ K := fun t => by
            rcases pathVecAppendOne_mem Q hQBz ha0_notBz (hQe.symm ▸ hua0) t with h | h
            · rw [show Q1.f t = a0 from h]; exact ha0K
            · exact hBz_sub_K h
          have hQ1_0 : Q1.f 0 = w := (pathVecAppendOne_zero Q hQBz ha0_notBz _).trans hQ0
          have hQ1_last : Q1.f (Fin.last (q + 1)) = a0 := pathVecAppendOne_last Q hQBz ha0_notBz _
          exact hno_p2 (q + 1) Q1 (by omega) hQ1_K j0 i0 hi0j0.symm (hQ1_0.symm ▸ hwj0) (hQ1_last.symm ▸ ha0i0)
        -- Step 10: either ∃ u1 ∈ Bz \ {w1}, u1 ~ a0, OR in G - w1 there is w2 ∈ Bz \ {w1} with w2 ~ C.f j0!
        by_cases hex_u1 : ∃ u1 ∈ Bz, u1 ≠ w1 ∧ G.Adj u1 a0
        · obtain ⟨u1, hu1Bz, hu1_ne, hu1a0⟩ := hex_u1
          exact hpath_wu w1 hw1Bz u1 hu1Bz hu1_ne.symm hw1j0 hu1a0
        · push Not at hex_u1
          have hw1a0 : G.Adj w1 a0 := by
            have hu0_eq : u0 = w1 := by by_contra hne; exact hex_u1 u0 hu0Bz hne ha0u0.symm
            exact hu0_eq ▸ ha0u0.symm
          obtain ⟨y, hyE⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hw1Bz]; omega : 0 < (Bz.erase w1).card)
          have hy_ne : y ≠ w1 := (Finset.mem_erase.mp hyE).1
          have hy_er : y ∈ Finset.univ.erase w1 := Finset.mem_erase.mpr ⟨hy_ne, Finset.mem_univ y⟩
          have hb0_er : b0 ∈ Finset.univ.erase w1 :=
            Finset.mem_erase.mpr ⟨fun h => hb0_notBz (h ▸ hw1Bz), Finset.mem_univ b0⟩
          have hb0_not_er : b0 ∉ Bz.erase w1 := fun h => hb0_notBz (Finset.mem_erase.mp h).2
          obtain ⟨p, hp⟩ := (hTwo.2 w1).2 y hy_er b0 hb0_er
          obtain ⟨w2, hw2E, v, hv_er, hvNot, hw2v⟩ := exists_edge_leaving_walk p hyE hb0_not_er hp
          have hw2_ne : w2 ≠ w1 := (Finset.mem_erase.mp hw2E).1
          have hw2Bz : w2 ∈ Bz := (Finset.mem_erase.mp hw2E).2
          have hvw1 : v ≠ w1 := (Finset.mem_erase.mp hv_er).1
          have hv_notBz : v ∉ Bz := fun h => hvNot (Finset.mem_erase.mpr ⟨hvw1, h⟩)
          have hv_in := hBz_nbr w2 hw2Bz ((G.mem_neighborFinset w2 v).mpr hw2v)
          rcases Finset.mem_insert.mp hv_in with rfl | h1
          · exact hex_u1 w2 hw2Bz hw2_ne hw2v
          · rcases Finset.mem_insert.mp h1 with rfl | hvBz
            · exact hpath_wu w2 hw2Bz w1 hw1Bz hw2_ne hw2v hw1a0
            · exact absurd hvBz hv_notBz
      rcases htouch_ab with hA_touch | hB_touch
      · have hno_b : ∀ w ∈ Bz, ¬ G.Adj b w := fun w hw hbw => hnot_both ⟨hA_touch, ⟨w, hw, hbw⟩⟩
        exact hclose a b i j haK hbK hab_ne hij hab hai hbj ha_notBz hb_notBz
          (fun v hv w hw hwa hwb hvw => hBz_closed v hv w (Finset.mem_erase.mpr ⟨hwb, Finset.mem_erase.mpr ⟨hwa, hw⟩⟩) hvw)
          hA_touch hno_b
      · have hno_a : ∀ w ∈ Bz, ¬ G.Adj a w := fun w hw haw => hnot_both ⟨⟨w, hw, haw⟩, hB_touch⟩
        exact hclose b a j i hbK haK hab_ne.symm hij.symm hab.symm hbj hai hb_notBz ha_notBz
          (fun v hv w hw hwb hwa hvw => hBz_closed v hv w (Finset.mem_erase.mpr ⟨hwb, Finset.mem_erase.mpr ⟨hwa, hw⟩⟩) hvw)
          hB_touch hno_a

end WOWII190
