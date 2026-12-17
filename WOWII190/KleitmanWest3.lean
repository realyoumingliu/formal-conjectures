import WOWII190.DeadLeafUnified

/-!
# `KleitmanWest3.lean` — Rooted Kleitman–West `+2` Dead-Leaf Potential (0 sorry)
Proves:
- `kw3_ls_ge_six_of_minDeg_three_13`: `s = 3, δ ≥ 3, ∀ n ≥ 13 ⟹ 6 ≤ Ls G`
- `kw3_ls_ge_six_of_n12_deg4`: `s = 3, δ ≥ 3, n = 12, ∃ v₀, deg(v₀) ≥ 4 ⟹ 6 ≤ Ls G`
- `kw3_ls_ge_six_delZ_14`: `s = 3, δ < 3, ∀ n ≥ 14 ⟹ 6 ≤ Ls G`
-/

namespace WOWII190
open SimpleGraph Finset Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def kwPsi (G : SimpleGraph V) [DecidableRel G.Adj] (T : Subgraph G) : ℤ :=
  3 * ((leafFinset T).card : ℤ) + ((deadLeafFinset T).card : ℤ) - (T.verts.toFinset.card : ℤ)

private lemma kw_deadLeaf_addStarSub_spanning {G : SimpleGraph V} [DecidableRel G.Adj]
    (T : Subgraph G) (x : V) (hx : x ∈ T.verts) (S : Finset V)
    (hS_disj : ∀ w ∈ S, w ∉ T.verts) (hS_adj : ∀ w ∈ S, G.Adj x w)
    (hx_not_dead : x ∉ deadLeafFinset T) (hsp : (addStarSub T x hx S hS_adj).IsSpanning) :
    (deadLeafFinset T).card + S.card ≤ (deadLeafFinset (addStarSub T x hx S hS_adj)).card := by
  have hD_sub := deadLeaf_subset_addStarSub G T x hx S hS_disj hS_adj hx_not_dead
  have hS_sub : S ⊆ deadLeafFinset (addStarSub T x hx S hS_adj) := fun w hw => by
    rw [deadLeafFinset, mem_filter, leafFinset, mem_filter, Set.mem_toFinset]
    exact ⟨⟨Or.inr hw, addStarSub_degree_new G T x hx S hS_disj hS_adj hw⟩, fun u _ => hsp u⟩
  have hdisj : Disjoint (deadLeafFinset T) S := Finset.disjoint_left.mpr fun w hwD hwS => by
    rw [deadLeafFinset, mem_filter, leafFinset, mem_filter, Set.mem_toFinset] at hwD
    exact hS_disj w hwS hwD.1.1
  have hle := card_le_card (union_subset hD_sub hS_sub)
  rwa [card_union_of_disjoint hdisj] at hle

private lemma tree_deg_pos_of_card_ge2 (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Subgraph G) (hT : IsTree T.coe) (hcard2 : 2 ≤ T.verts.toFinset.card)
    {x : V} (hx : x ∈ T.verts) : 1 ≤ T.degree x := by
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

lemma kw3_step (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (T : Subgraph G) (hmin : ∀ v : V, v ∉ T.verts → 3 ≤ G.degree v)
    (hT : IsTree T.coe) (hcard2 : 2 ≤ T.verts.toFinset.card) (hnotsp : ¬ T.IsSpanning) :
    ∃ T' : Subgraph G, IsTree T'.coe ∧ T.verts ⊆ T'.verts ∧
      T.verts.toFinset.card < T'.verts.toFinset.card ∧
      kwPsi G T + (if T'.IsSpanning then 2 else 0) ≤ kwPsi G T' := by
  by_cases hM1 : ∃ x ∈ T.verts, 2 ≤ T.degree x ∧ ∃ y : V, y ∉ T.verts ∧ G.Adj x y
  · obtain ⟨x, hx, hx_int, y, hy, hxy⟩ := hM1
    set S : Finset V := {y}
    have hS_disj : ∀ w ∈ S, w ∉ T.verts := fun w hw => by rw [mem_singleton.mp hw]; exact hy
    have hS_adj : ∀ w ∈ S, G.Adj x w := fun w hw => by rw [mem_singleton.mp hw]; exact hxy
    set T' := addStarSub T x hx S hS_adj
    have hx_nd : x ∉ deadLeafFinset T := fun h => by
      rw [deadLeafFinset, mem_filter, leafFinset, mem_filter] at h; omega
    have hT' := isTree_addStarSub G T hT x hx S hS_disj hS_adj
    have hV' : T'.verts.toFinset.card = T.verts.toFinset.card + 1 := by
      rw [card_verts_addStarSub G T x hx S hS_disj hS_adj, card_singleton]
    have hL' : (leafFinset T').card = (leafFinset T).card + 1 := by
      rw [card_leaf_addStarSub_of_internal G T x hx hx_int S hS_disj hS_adj, card_singleton]
    refine ⟨T', hT', fun _ h => Or.inl h, by omega, ?_⟩
    unfold kwPsi; split_ifs with hsp
    · have hD' := kw_deadLeaf_addStarSub_spanning T x hx S hS_disj hS_adj hx_nd hsp
      have : (deadLeafFinset T).card + 1 ≤ (deadLeafFinset T').card := by simpa [T', S] using hD'
      omega
    · have hD' : (deadLeafFinset T).card ≤ (deadLeafFinset T').card :=
        card_le_card (deadLeaf_subset_addStarSub G T x hx S hS_disj hS_adj hx_nd)
      omega
  · by_cases hM2 : ∃ x ∈ T.verts, T.degree x = 1 ∧ 2 ≤ ((G.neighborFinset x).filter (fun w => w ∉ T.verts)).card
    · obtain ⟨x, hx, hx_leaf, hr⟩ := hM2
      set S := (G.neighborFinset x).filter (fun w => w ∉ T.verts)
      have hS_disj : ∀ w ∈ S, w ∉ T.verts := fun w hw => (mem_filter.mp hw).2
      have hS_adj : ∀ w ∈ S, G.Adj x w := fun w hw => (G.mem_neighborFinset x w).mp (mem_filter.mp hw).1
      set T' := addStarSub T x hx S hS_adj
      have hx_nd : x ∉ deadLeafFinset T := fun h => by
        obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < S.card)
        rw [deadLeafFinset, mem_filter] at h; exact hS_disj w hw (h.2 w (hS_adj w hw))
      have hT' := isTree_addStarSub G T hT x hx S hS_disj hS_adj
      have hV' : T'.verts.toFinset.card = T.verts.toFinset.card + S.card :=
        card_verts_addStarSub G T x hx S hS_disj hS_adj
      have hL' : (leafFinset T').card + 1 = (leafFinset T).card + S.card :=
        card_leaf_addStarSub_of_leaf G T x hx hx_leaf S (by omega) hS_disj hS_adj
      refine ⟨T', hT', fun _ h => Or.inl h, by omega, ?_⟩
      unfold kwPsi; split_ifs with hsp
      · have hD' : (deadLeafFinset T).card + S.card ≤ (deadLeafFinset T').card :=
          kw_deadLeaf_addStarSub_spanning T x hx S hS_disj hS_adj hx_nd hsp
        omega
      · have hD' : (deadLeafFinset T).card ≤ (deadLeafFinset T').card :=
          card_le_card (deadLeaf_subset_addStarSub G T x hx S hS_disj hS_adj hx_nd)
        omega
    · by_cases hM3 : ∃ x ∈ T.verts, T.degree x = 1 ∧ ∃ y : V, y ∉ T.verts ∧ G.Adj x y ∧
          2 ≤ ((G.neighborFinset y).filter (fun w => w ∉ T.verts ∧ w ≠ y)).card
      · obtain ⟨x, hx, hx_leaf, y, hy, hxy, hr⟩ := hM3
        set S1 : Finset V := {y}
        have hS1_disj : ∀ w ∈ S1, w ∉ T.verts := fun w hw => by rw [mem_singleton.mp hw]; exact hy
        have hS1_adj : ∀ w ∈ S1, G.Adj x w := fun w hw => by rw [mem_singleton.mp hw]; exact hxy
        set T1 := addStarSub T x hx S1 hS1_adj
        have hx_nd : x ∉ deadLeafFinset T := fun h => by
          rw [deadLeafFinset, mem_filter] at h; exact hy (h.2 y hxy)
        have hT1 := isTree_addStarSub G T hT x hx S1 hS1_disj hS1_adj
        have hy1 : y ∈ T1.verts := Or.inr (mem_singleton_self y)
        have hy_leaf1 : T1.degree y = 1 := addStarSub_degree_new G T x hx S1 hS1_disj hS1_adj (mem_singleton_self y)
        set S2 := (G.neighborFinset y).filter (fun w => w ∉ T.verts ∧ w ≠ y)
        have hS2_disj : ∀ w ∈ S2, w ∉ T1.verts := fun w hw hm => by
          have ⟨h1, h2⟩ := (mem_filter.mp hw).2
          rcases hm with hT_in | hS1_in
          · exact h1 hT_in
          · exact h2 (mem_singleton.mp hS1_in)
        have hS2_adj : ∀ w ∈ S2, G.Adj y w := fun w hw => (G.mem_neighborFinset y w).mp (mem_filter.mp hw).1
        set T2 := addStarSub T1 y hy1 S2 hS2_adj
        have hy_nd1 : y ∉ deadLeafFinset T1 := fun h => by
          obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < S2.card)
          rw [deadLeafFinset, mem_filter] at h; exact hS2_disj w hw (h.2 w (hS2_adj w hw))
        have hT2 := isTree_addStarSub G T1 hT1 y hy1 S2 hS2_disj hS2_adj
        have hV1 : T1.verts.toFinset.card = T.verts.toFinset.card + 1 := by
          rw [card_verts_addStarSub G T x hx S1 hS1_disj hS1_adj, card_singleton]
        have hV2 : T2.verts.toFinset.card = T1.verts.toFinset.card + S2.card :=
          card_verts_addStarSub G T1 y hy1 S2 hS2_disj hS2_adj
        have hL1 : (leafFinset T1).card + 1 = (leafFinset T).card + 1 := by
          rw [card_leaf_addStarSub_of_leaf G T x hx hx_leaf S1 (by simp [S1]) hS1_disj hS1_adj, card_singleton]
        have hL2 : (leafFinset T2).card + 1 = (leafFinset T1).card + S2.card :=
          card_leaf_addStarSub_of_leaf G T1 y hy1 hy_leaf1 S2 (by omega) hS2_disj hS2_adj
        have hD1 : (deadLeafFinset T).card ≤ (deadLeafFinset T1).card :=
          card_le_card (deadLeaf_subset_addStarSub G T x hx S1 hS1_disj hS1_adj hx_nd)
        refine ⟨T2, hT2, fun _ h => Or.inl (Or.inl h), by omega, ?_⟩
        unfold kwPsi; split_ifs with hsp
        · have hD2 : (deadLeafFinset T1).card + S2.card ≤ (deadLeafFinset T2).card :=
            kw_deadLeaf_addStarSub_spanning T1 y hy1 S2 hS2_disj hS2_adj hy_nd1 hsp
          omega
        · have hD2 : (deadLeafFinset T1).card ≤ (deadLeafFinset T2).card :=
            card_le_card (deadLeaf_subset_addStarSub G T1 y hy1 S2 hS2_disj hS2_adj hy_nd1)
          omega
      · have hcross : ∃ x ∈ T.verts, ∃ y : V, y ∉ T.verts ∧ G.Adj x y := by
          obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < T.verts.toFinset.card)
          have ha' : a ∈ T.verts := Set.mem_toFinset.mp ha
          obtain ⟨b, hb⟩ : ∃ b : V, b ∉ T.verts := by by_contra hall; push Not at hall; exact hnotsp hall
          obtain ⟨p⟩ := hG a b
          have hstep : ∀ {u v : V} (q : G.Walk u v), u ∈ T.verts → v ∉ T.verts →
              ∃ x ∈ T.verts, ∃ y : V, y ∉ T.verts ∧ G.Adj x y := by
            intro u v q; induction q with
            | nil => intro hu hv; exact absurd hu hv
            | @cons u1 u2 u3 hadj rest ih =>
              intro hu1 hu3; by_cases hu2 : u2 ∈ T.verts
              · exact ih hu2 hu3
              · exact ⟨u1, hu1, u2, hu2, hadj⟩
          exact hstep p ha' hb
        obtain ⟨x, hx, y, hy, hxy⟩ := hcross
        have hx_pos := tree_deg_pos_of_card_ge2 G T hT hcard2 hx
        have hx_leaf : T.degree x = 1 := by by_contra hne; exact hM1 ⟨x, hx, by omega, y, hy, hxy⟩
        set S : Finset V := {y}
        have hS_disj : ∀ w ∈ S, w ∉ T.verts := fun w hw => by rw [mem_singleton.mp hw]; exact hy
        have hS_adj : ∀ w ∈ S, G.Adj x w := fun w hw => by rw [mem_singleton.mp hw]; exact hxy
        set T' := addStarSub T x hx S hS_adj
        have hx_nd : x ∉ deadLeafFinset T := fun h => by
          rw [deadLeafFinset, mem_filter] at h; exact hy (h.2 y hxy)
        have hT' := isTree_addStarSub G T hT x hx S hS_disj hS_adj
        have hV' : T'.verts.toFinset.card = T.verts.toFinset.card + 1 := by
          rw [card_verts_addStarSub G T x hx S hS_disj hS_adj, card_singleton]
        have hL' : (leafFinset T').card = (leafFinset T).card := by
          have h : (leafFinset T').card + 1 = (leafFinset T).card + S.card :=
            card_leaf_addStarSub_of_leaf G T x hx hx_leaf S (by simp [S]) hS_disj hS_adj
          rw [card_singleton] at h; omega
        set B := (G.neighborFinset y).filter (fun w => w ∈ T.verts ∧ w ≠ x)
        have hB_sub_D' : B ⊆ deadLeafFinset T' := by
          intro w hw
          have hwy : G.Adj y w := (G.mem_neighborFinset y w).mp (mem_filter.mp hw).1
          have ⟨hwT, hwx⟩ := (mem_filter.mp hw).2
          have hw_pos := tree_deg_pos_of_card_ge2 G T hT hcard2 hwT
          have hw_leaf : T.degree w = 1 := by by_contra hne; exact hM1 ⟨w, hwT, by omega, y, hy, hwy.symm⟩
          have hw_deg' : T'.degree w = 1 := by
            rw [addStarSub_degree_other G T x hx S hS_disj hS_adj hwT hwx, hw_leaf]
          rw [deadLeafFinset, mem_filter, leafFinset, mem_filter, Set.mem_toFinset]
          refine ⟨⟨Or.inl hwT, hw_deg'⟩, fun u hwu => ?_⟩
          by_cases huT : u ∈ T.verts
          · exact Or.inl huT
          · by_cases huy : u = y
            · exact Or.inr (huy ▸ mem_singleton_self y)
            · exfalso
              have h2 : 2 ≤ ((G.neighborFinset w).filter (fun v => v ∉ T.verts)).card := by
                have hsub : ({y, u} : Finset V) ⊆ (G.neighborFinset w).filter (fun v => v ∉ T.verts) := by
                  intro v hv; rcases mem_insert.mp hv with hv1 | hv'
                  · rw [hv1]; exact mem_filter.mpr ⟨(G.mem_neighborFinset w y).mpr hwy.symm, hy⟩
                  · rw [mem_singleton.mp hv']; exact mem_filter.mpr ⟨(G.mem_neighborFinset w u).mpr hwu, huT⟩
                have hc := card_le_card hsub; rw [card_pair (Ne.symm huy)] at hc; exact hc
              exact hM2 ⟨w, hwT, hw_leaf, h2⟩
        have hB_disj_D : Disjoint (deadLeafFinset T) B := Finset.disjoint_left.mpr fun w hwD hwB => by
          rw [deadLeafFinset, mem_filter] at hwD
          exact hy (hwD.2 y ((G.mem_neighborFinset y w).mp (mem_filter.mp hwB).1).symm)
        have hD_sub_D' : deadLeafFinset T ⊆ deadLeafFinset T' :=
          deadLeaf_subset_addStarSub G T x hx S hS_disj hS_adj hx_nd
        set Out := (G.neighborFinset y).filter (fun w => w ∉ T.verts ∧ w ≠ y)
        have hOut_le1 : Out.card ≤ 1 := by
          by_contra hgt
          have h2 : 2 ≤ ((G.neighborFinset y).filter (fun w => w ∉ T.verts ∧ w ≠ y)).card := by
            change 2 ≤ Out.card; omega
          exact hM3 ⟨x, hx, hx_leaf, y, hy, hxy, h2⟩
        have hNy_sub : G.neighborFinset y ⊆ insert x (B ∪ Out) := fun w hw => by
          have hwy : G.Adj y w := (G.mem_neighborFinset y w).mp hw
          by_cases hwx : w = x
          · rw [hwx]; exact mem_insert_self x _
          · refine mem_insert_of_mem ?_
            by_cases hwT : w ∈ T.verts
            · exact mem_union_left _ (mem_filter.mpr ⟨hw, hwT, hwx⟩)
            · exact mem_union_right _ (mem_filter.mpr ⟨hw, hwT, hwy.ne.symm⟩)
        have hdeg_y : 3 ≤ (G.neighborFinset y).card := by rw [G.card_neighborFinset_eq_degree]; exact hmin y hy
        have hB_Out : 3 ≤ 1 + B.card + Out.card := by
          have h1 := card_le_card hNy_sub; have h2 := card_insert_le x (B ∪ Out); have h3 := card_union_le B Out; omega
        refine ⟨T', hT', fun _ h => Or.inl h, by omega, ?_⟩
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
              addStarSub_degree_new G T x hx S hS_disj hS_adj (mem_singleton_self y)⟩, fun u _ => hsp u⟩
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
                addStarSub_degree_new G T x hx S hS_disj hS_adj (mem_singleton_self y)⟩, fun u hyu => ?_⟩
              by_cases huT : u ∈ T.verts
              · exact Or.inl huT
              · exfalso
                have huOut : u ∈ Out := mem_filter.mpr ⟨(G.mem_neighborFinset y u).mpr hyu, huT, hyu.ne.symm⟩
                rw [card_eq_zero] at hOut0; rw [hOut0] at huOut; exact notMem_empty u huOut
            have hy_not_D : y ∉ deadLeafFinset T := fun hD => by
              rw [deadLeafFinset, mem_filter, leafFinset, mem_filter, Set.mem_toFinset] at hD; exact hy hD.1.1
            have hc := card_le_card (insert_subset hy_in_D' hD_sub_D')
            rw [card_insert_of_notMem hy_not_D] at hc; omega
          · have hB1 : 1 ≤ B.card := by omega
            have hc := card_le_card (union_subset hD_sub_D' hB_sub_D')
            rw [card_union_of_disjoint hB_disj_D] at hc; omega

theorem kw3_leaf_bound_root (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (v₀ : V) {d : ℕ} (hd : 3 ≤ d) (hd0 : d ≤ G.degree v₀)
    (hmin_out : ∀ v : V, v ≠ v₀ → ¬ G.Adj v₀ v → 3 ≤ G.degree v) :
    ∃ L : ℕ, (L : ℝ) ≤ Ls G ∧
      (Fintype.card V + (2 * d + 1) ≤ 4 * L ∨ (Fintype.card V ≤ G.degree v₀ + 1 ∧ G.degree v₀ ≤ L)) := by
  let Tbase : Subgraph G :=
    { verts := {v₀}, Adj := fun _ _ => False, adj_sub := False.elim, edge_vert := False.elim,
      symm := ⟨fun _ _ => False.elim⟩ }
  have hTbase : IsTree Tbase.coe := by
    haveI : Nonempty Tbase.verts := ⟨⟨v₀, rfl⟩⟩
    refine ⟨SimpleGraph.Connected.mk fun a b => ?_, fun _ p hp => ?_⟩
    · have ha : a = ⟨v₀, rfl⟩ := Subtype.ext a.2; have hb : b = ⟨v₀, rfl⟩ := Subtype.ext b.2; rw [ha, hb]
    · cases p with | nil => exact hp.ne_nil rfl | cons hadj _ => exact False.elim hadj
  set S0 := G.neighborFinset v₀
  have hS0_disj : ∀ w ∈ S0, w ∉ Tbase.verts := fun w hw hm =>
    G.loopless.irrefl v₀ ((G.mem_neighborFinset v₀ w).mp hw |> fun h => hm ▸ h)
  have hS0_adj : ∀ w ∈ S0, G.Adj v₀ w := fun w hw => (G.mem_neighborFinset v₀ w).mp hw
  set T0 := addStarSub Tbase v₀ rfl S0 hS0_adj
  have hT0 : IsTree T0.coe := isTree_addStarSub G Tbase hTbase v₀ rfl S0 hS0_disj hS0_adj
  have hV0 : T0.verts.toFinset.card = G.degree v₀ + 1 := by
    have h1 := card_verts_addStarSub G Tbase v₀ rfl S0 hS0_disj hS0_adj
    have htb : (@Set.toFinset V Tbase.verts _).card = 1 := by
      have heq : @Set.toFinset V Tbase.verts _ = {v₀} := by ext x; simp [Tbase]
      rw [heq, card_singleton]
    have hSc : S0.card = G.degree v₀ := G.card_neighborFinset_eq_degree v₀
    have h1' : T0.verts.toFinset.card = (@Set.toFinset V Tbase.verts _).card + S0.card := by convert h1
    omega
  have hL0 : (leafFinset T0).card = G.degree v₀ := by
    have heq : leafFinset T0 = S0 := by
      ext v; simp only [leafFinset, mem_filter, Set.mem_toFinset]
      constructor
      · rintro ⟨hv | hv, hdeg⟩
        · have hv0 : v = v₀ := hv; rw [hv0] at hdeg
          have hc := addStarSub_degree_center G Tbase v₀ rfl S0 hS0_disj hS0_adj
          have h0 : Tbase.degree v₀ = 0 := by
            change Fintype.card (Tbase.neighborSet v₀) = 0
            rw [Fintype.card_eq_zero_iff]; exact ⟨fun ⟨_, h⟩ => False.elim h⟩
          have hSc : S0.card = G.degree v₀ := G.card_neighborFinset_eq_degree v₀
          have hc' : T0.degree v₀ = Tbase.degree v₀ + S0.card := by convert hc
          change T0.degree v₀ = 1 at hdeg; omega
        · exact hv
      · intro hv; exact ⟨Or.inr hv, addStarSub_degree_new G Tbase v₀ rfl S0 hS0_disj hS0_adj hv⟩
    rw [heq, G.card_neighborFinset_eq_degree]
  by_cases hsp0 : T0.IsSpanning
  · have hn_le : Fintype.card V ≤ G.degree v₀ + 1 := by
      have : T0.verts.toFinset = Finset.univ := by ext v; simp [hsp0 v]
      have hc := congrArg Finset.card this; rw [card_univ] at hc; omega
    exact ⟨(leafFinset T0).card, ls_ge_leaves_of_subtree G hG T0 hT0, Or.inr ⟨hn_le, by omega⟩⟩
  · have hPsi0 : (2 * (d : ℤ) - 1) ≤ kwPsi G T0 := by unfold kwPsi; omega
    have hrun : ∀ k : ℕ, ∀ T : Subgraph G, IsTree T.coe → T0.verts ⊆ T.verts →
        Fintype.card V - T.verts.toFinset.card ≤ k → ¬ T.IsSpanning →
        2 * (d : ℤ) - 1 ≤ kwPsi G T →
        ∃ Tfin : Subgraph G, Tfin.IsSpanning ∧ IsTree Tfin.coe ∧ 2 * (d : ℤ) + 1 ≤ kwPsi G Tfin := by
      intro k; induction k with
      | zero =>
        intro T _ _ hk hnotsp _
        exfalso; apply hnotsp; intro v
        have heq : T.verts.toFinset = Finset.univ :=
          Finset.eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ]; omega)
        exact Set.mem_toFinset.mp (heq ▸ mem_univ v)
      | succ k ih =>
        intro T hT hsub hk hnotsp hPsi
        have hminT : ∀ v : V, v ∉ T.verts → 3 ≤ G.degree v := fun v hv =>
          hmin_out v (fun h => hv (hsub (Or.inl h)))
            (fun h => hv (hsub (Or.inr ((G.mem_neighborFinset v₀ v).mpr h))))
        have hcard2 : 2 ≤ T.verts.toFinset.card := by
          have := card_le_card (show T0.verts.toFinset ⊆ T.verts.toFinset from
            fun u hu => Set.mem_toFinset.mpr (hsub (Set.mem_toFinset.mp hu)))
          omega
        obtain ⟨T', hT', hsub', hlt, hstep⟩ := kw3_step G hG T hminT hT hcard2 hnotsp
        by_cases hsp' : T'.IsSpanning
        · rw [if_pos hsp'] at hstep; exact ⟨T', hsp', hT', by omega⟩
        · rw [if_neg hsp', add_zero] at hstep
          exact ih T' hT' (hsub.trans hsub') (by omega) hsp' (by omega)
    obtain ⟨Tfin, hspfin, hTfin, hPsifin⟩ := hrun (Fintype.card V) T0 hT0 (Set.Subset.refl _) (Nat.sub_le _ _) hsp0 hPsi0
    have hVfin : Tfin.verts.toFinset.card = Fintype.card V := by
      have : Tfin.verts.toFinset = Finset.univ := by ext v; simp [hspfin v]
      rw [this, card_univ]
    have hDfin : deadLeafFinset Tfin = leafFinset Tfin := by
      ext u; simp only [deadLeafFinset, mem_filter, and_iff_left_iff_imp]; intro _ w _; exact hspfin w
    unfold kwPsi at hPsifin; rw [hDfin, hVfin] at hPsifin
    exact ⟨(leafFinset Tfin).card, ls_ge_leaves_of_subtree G hG Tfin hTfin, Or.inl (by omega)⟩

theorem kw3_ls_ge_six_of_minDeg_three_13 [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hmin : ∀ v : V, 3 ≤ G.degree v) (hn : 13 ≤ Fintype.card V) :
    (6 : ℝ) ≤ Ls G := by
  by_cases hn14 : 14 ≤ Fintype.card V
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    obtain ⟨L, hL, h1 | ⟨h2, h3⟩⟩ := kw3_leaf_bound_root G hG v₀ (d := 3) (by omega) (hmin v₀) (fun v _ _ => hmin v)
    · exact (show (6 : ℝ) ≤ (L : ℝ) by exact_mod_cast (by omega : 6 ≤ L)).trans hL
    · exact (show (6 : ℝ) ≤ (L : ℝ) by exact_mod_cast (by omega : 6 ≤ L)).trans hL
  · have hn13 : Fintype.card V = 13 := by omega
    have hex4 : ∃ v₀ : V, 4 ≤ G.degree v₀ := by
      by_contra hall; push Not at hall
      have hall3 : ∀ v : V, G.degree v = 3 := fun v => by have := hmin v; have := hall v; omega
      have hsum := G.sum_degrees_eq_twice_card_edges
      have h39 : ∑ v : V, G.degree v = 39 := by
        rw [Finset.sum_congr rfl fun v _ => hall3 v, Finset.sum_const, smul_eq_mul, Finset.card_univ, hn13]
      omega
    obtain ⟨v₀, hv₀⟩ := hex4
    obtain ⟨L, hL, h1 | ⟨h2, h3⟩⟩ := kw3_leaf_bound_root G hG v₀ (d := 4) (by omega) hv₀ (fun v _ _ => hmin v)
    · exact (show (6 : ℝ) ≤ (L : ℝ) by exact_mod_cast (by omega : 6 ≤ L)).trans hL
    · exact (show (6 : ℝ) ≤ (L : ℝ) by exact_mod_cast (by omega : 6 ≤ L)).trans hL

theorem kw3_ls_ge_six_of_n12_deg4 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hmin : ∀ v : V, 3 ≤ G.degree v) (hn : 12 ≤ Fintype.card V)
    (v₀ : V) (hv₀ : 4 ≤ G.degree v₀) : (6 : ℝ) ≤ Ls G := by
  obtain ⟨L, hL, h1 | ⟨h2, h3⟩⟩ := kw3_leaf_bound_root G hG v₀ (d := 4) (by omega) hv₀ (fun v _ _ => hmin v)
  · exact (show (6 : ℝ) ≤ (L : ℝ) by exact_mod_cast (by omega : 6 ≤ L)).trans hL
  · exact (show (6 : ℝ) ≤ (L : ℝ) by exact_mod_cast (by omega : 6 ≤ L)).trans hL

theorem kw3_ls_ge_six_delZ_14 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v) (hn : 14 ≤ Fintype.card V) :
    (6 : ℝ) ≤ Ls G := by
  obtain ⟨y, hyz⟩ := exists_ne z
  obtain ⟨p⟩ := hG z y
  have hex_adj : ∃ v₀ : V, G.Adj v₀ z := by
    cases p with | nil => exact absurd rfl hyz | @cons _ w _ hadj _ => exact ⟨w, hadj.symm⟩
  obtain ⟨v₀, hv₀z⟩ := hex_adj
  have hv₀_ne : v₀ ≠ z := fun h => G.loopless.irrefl z (h ▸ hv₀z)
  obtain ⟨L, hL, h1 | ⟨h2, h3⟩⟩ := kw3_leaf_bound_root G hG v₀ (d := 3) (by omega) (hrest v₀ hv₀_ne)
    (fun v _ hnot => hrest v (fun heq => hnot (heq ▸ hv₀z)))
  · exact (show (6 : ℝ) ≤ (L : ℝ) by exact_mod_cast (by omega : 6 ≤ L)).trans hL
  · exact (show (6 : ℝ) ≤ (L : ℝ) by exact_mod_cast (by omega : 6 ≤ L)).trans hL
end WOWII190
