import WOWII190.KleitmanWest3
import WOWII190.TheoremA_S3_N12_Part2
import WOWII190.Theorem_S3_N7N8
import WOWII190.TheoremC_SmallN_OneTough

set_option maxHeartbeats 1200000

/-!
# `R40_S3_TwoConn_11to13.lean` — Unconditional `s = 3, IsTwoConnected G, 11 ≤ n ≤ 13` Closure (0 sorry)

Closes `delZ_s3_11to13_twoConn` without importing `Theorem_S3_N9to13_TwoConn.lean`:
- Section 1: Generic `kw3` seed engine (`kw3_ls_ge_6_of_tree_seed`), degree bounds (`Δ ≤ 4`,
  `deg(a) = deg(b) = 3` at `n ≥ 12`, `deg = 3` at `n = 13`), double-star `Ls ≥ 6` lemma,
  and pure-arithmetic `oneTough_joinK1_of_s3_11to13`.
- Section 2: Shared longest-cycle exclusions (`ℓ ≤ n - 2`, `ℓ ≤ 5`, `ℓ = 6`, `ℓ = 7`).
- Section 3: `n = 13` closure via triangle contraction (`K₄-e` / `cubic6` / `cubic8`).
- Section 4: `n = 11` closure (`ℓ = 8`, `ℓ = 9`).
- Section 5: `n = 12` closure (`ℓ = 8`, `ℓ = 9`, `ℓ = 10`) & master theorem `delZ_s3_11to13_twoConn`.

0 sorry, 0 custom axioms, no `native_decide`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Section 1: Generic `kw3` Seed Engine, Degree Bounds, Double Star & `IsOneTough (JoinK1 G)` -/

private lemma twoConn_min_deg_two_s3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (h2 : IsTwoConnected G) (hn3 : 3 ≤ Fintype.card V) (v : V) : 2 ≤ G.degree v := by
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  by_contra hlt; push Not at hlt
  have hle1 : G.degree v ≤ 1 := by omega
  by_cases h0 : G.degree v = 0
  · obtain ⟨w, hwv⟩ := exists_ne v
    obtain ⟨p⟩ := h2.1 v w
    cases p with
    | nil => exact hwv rfl
    | @cons _ u _ huv _ =>
      have hmem : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr huv
      have hpos : 0 < G.degree v := by
        rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨u, hmem⟩
      omega
  · have h1 : G.degree v = 1 := by omega
    rw [← G.card_neighborFinset_eq_degree] at h1
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
    have huv : G.Adj v u := (G.mem_neighborFinset v u).mp (hu ▸ Finset.mem_singleton_self u)
    have hvu_ne : v ≠ u := G.ne_of_adj huv
    have hex_w : ∃ w : V, w ≠ v ∧ w ≠ u := by
      by_contra hall; push Not at hall
      have hsub : (Finset.univ : Finset V) ⊆ {v, u} := fun x _ => by
        by_cases hxv : x = v
        · exact hxv ▸ Finset.mem_insert_self v {u}
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (hall x hxv))
      have hc := Finset.card_le_card hsub
      have hpair := Finset.card_le_two (a := v) (b := u)
      rw [Finset.card_univ] at hc; omega
    obtain ⟨w, hwv, hwu⟩ := hex_w
    have hv_er : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hvu_ne, Finset.mem_univ v⟩
    have hw_er : w ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩
    obtain ⟨p, hp⟩ := (h2.2 u).2 v hv_er w hw_er
    cases p with
    | nil => exact hwv rfl
    | @cons _ x _ hvx rest =>
      have hxu : x = u := Finset.mem_singleton.mp (hu ▸ (G.mem_neighborFinset v x).mpr hvx)
      have hx_mem := hp x (List.mem_cons_of_mem v (Walk.start_mem_support rest))
      exact (Finset.mem_erase.mp hx_mem).1 hxu

private lemma z_nbrs_ab_s3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (h2 : IsTwoConnected G) (hn3 : 3 ≤ Fintype.card V) (z : V) (hdz : G.degree z < 3) :
    ∃ a b : V, a ≠ b ∧ G.Adj z a ∧ G.Adj z b ∧ G.neighborFinset z = {a, b} := by
  have hge2 := twoConn_min_deg_two_s3 G h2 hn3 z
  have h2eq : (G.neighborFinset z).card = 2 := by rw [G.card_neighborFinset_eq_degree]; omega
  obtain ⟨a, b, hab, hEq⟩ := Finset.card_eq_two.mp h2eq
  exact ⟨a, b, hab,
    (G.mem_neighborFinset z a).mp (hEq ▸ Finset.mem_insert_self a _),
    (G.mem_neighborFinset z b).mp (hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)), hEq⟩

private lemma tree_deg_pos_ge2_s3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Subgraph G) (hT : IsTree T.coe) (hcard : 2 ≤ T.verts.toFinset.card)
    {x : V} (hx : x ∈ T.verts) : 1 ≤ T.degree x := by
  obtain ⟨y, hy_mem, hyx⟩ : ∃ y ∈ T.verts.toFinset, y ≠ x := by
    by_contra hall; push Not at hall
    have hsub : T.verts.toFinset ⊆ {x} := fun u hu => Finset.mem_singleton.mpr (hall u hu)
    have hc := Finset.card_le_card hsub; rw [Finset.card_singleton] at hc; omega
  have hy : y ∈ T.verts := Set.mem_toFinset.mp hy_mem
  obtain ⟨p⟩ := hT.1 ⟨x, hx⟩ ⟨y, hy⟩
  cases p with
  | nil => exact absurd rfl hyx
  | @cons _ w _ hadj _ =>
    have hw : w.1 ∈ T.neighborSet x := hadj
    change 1 ≤ Fintype.card (T.neighborSet x)
    exact Fintype.card_pos_iff.mpr ⟨⟨w.1, hw⟩⟩

private lemma kw_deadLeaf_addStarSub_spanning_s3 {G : SimpleGraph V} [DecidableRel G.Adj]
    (T : Subgraph G) (x : V) (hx : x ∈ T.verts) (S : Finset V)
    (hS_disj : ∀ w ∈ S, w ∉ T.verts) (hS_adj : ∀ w ∈ S, G.Adj x w)
    (hx_not_dead : x ∉ deadLeafFinset T) (hsp : (addStarSub T x hx S hS_adj).IsSpanning) :
    (deadLeafFinset T).card + S.card ≤ (deadLeafFinset (addStarSub T x hx S hS_adj)).card := by
  set T' := addStarSub T x hx S hS_adj
  have h1 : deadLeafFinset T ⊆ deadLeafFinset T' :=
    deadLeaf_subset_addStarSub G T x hx S hS_disj hS_adj hx_not_dead
  have h2 : S ⊆ deadLeafFinset T' := fun w hw => by
    rw [deadLeafFinset, Finset.mem_filter, leafFinset, Finset.mem_filter, Set.mem_toFinset]
    exact ⟨⟨Or.inr hw, addStarSub_degree_new G T x hx S hS_disj hS_adj hw⟩, fun u _ => hsp u⟩
  have hdisj : Disjoint (deadLeafFinset T) S := Finset.disjoint_left.mpr fun w hwD hwS => by
    rw [deadLeafFinset, Finset.mem_filter, leafFinset, Finset.mem_filter, Set.mem_toFinset] at hwD
    exact hS_disj w hwS hwD.1.1
  calc (deadLeafFinset T).card + S.card
      = (deadLeafFinset T ∪ S).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ (deadLeafFinset T').card := Finset.card_le_card (Finset.union_subset h1 h2)

/-- `kw3` one-step potential evolution allowing ONE degree-2 vertex `z` outside `T`. -/
private lemma kw3_step_one_deg2_s3 (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (z : V) (hdz2 : 2 ≤ G.degree z) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (T : Subgraph G) (hz_not : z ∉ T.verts)
    (hT : IsTree T.coe) (hcard2 : 2 ≤ T.verts.toFinset.card) (hnotsp : ¬ T.IsSpanning) :
    ∃ T' : Subgraph G, IsTree T'.coe ∧ T.verts ⊆ T'.verts ∧
      T.verts.toFinset.card < T'.verts.toFinset.card ∧
      ((z ∈ T'.verts ∧ kwPsi G T + (if T'.IsSpanning then 1 else -1) ≤ kwPsi G T') ∨
       (z ∉ T'.verts ∧ kwPsi G T + (if T'.IsSpanning then 2 else 0) ≤ kwPsi G T')) := by
  by_cases hM1 : ∃ x ∈ T.verts, 2 ≤ T.degree x ∧ ∃ y : V, y ∉ T.verts ∧ G.Adj x y
  · obtain ⟨x, hx, hx_int, y, hy, hxy⟩ := hM1
    set S : Finset V := {y}
    have hS_disj : ∀ w ∈ S, w ∉ T.verts := fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hy
    have hS_adj : ∀ w ∈ S, G.Adj x w := fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hxy
    set T' := addStarSub T x hx S hS_adj
    have hx_nd : x ∉ deadLeafFinset T := fun h => by
      rw [deadLeafFinset, Finset.mem_filter, leafFinset, Finset.mem_filter] at h; omega
    have hT' := isTree_addStarSub G T hT x hx S hS_disj hS_adj
    have hV' : T'.verts.toFinset.card = T.verts.toFinset.card + 1 := by
      rw [card_verts_addStarSub G T x hx S hS_disj hS_adj, Finset.card_singleton]
    have hL' : (leafFinset T').card = (leafFinset T).card + 1 := by
      rw [card_leaf_addStarSub_of_internal G T x hx hx_int S hS_disj hS_adj, Finset.card_singleton]
    have hPsi_ok : kwPsi G T + (if T'.IsSpanning then 2 else 0) ≤ kwPsi G T' := by
      unfold kwPsi; split_ifs with hsp
      · have hD' := kw_deadLeaf_addStarSub_spanning_s3 T x hx S hS_disj hS_adj hx_nd hsp
        have : (deadLeafFinset T).card + 1 ≤ (deadLeafFinset T').card := by simpa [T', S] using hD'
        omega
      · have hD' : (deadLeafFinset T).card ≤ (deadLeafFinset T').card :=
          Finset.card_le_card (deadLeaf_subset_addStarSub G T x hx S hS_disj hS_adj hx_nd)
        omega
    refine ⟨T', hT', fun _ h => Or.inl h, by omega, ?_⟩
    by_cases hyz : y = z
    · left; refine ⟨Or.inr (hyz ▸ Finset.mem_singleton_self z), ?_⟩
      split_ifs at hPsi_ok ⊢ <;> omega
    · right; refine ⟨fun h => ?_, hPsi_ok⟩
      rcases h with h1 | h2
      · exact hz_not h1
      · exact hyz (Finset.mem_singleton.mp h2).symm
  · by_cases hM2 : ∃ x ∈ T.verts, T.degree x = 1 ∧ 2 ≤ ((G.neighborFinset x).filter (fun w => w ∉ T.verts)).card
    · obtain ⟨x, hx, hx_leaf, hr⟩ := hM2
      set S := (G.neighborFinset x).filter (fun w => w ∉ T.verts)
      have hS_disj : ∀ w ∈ S, w ∉ T.verts := fun w hw => (Finset.mem_filter.mp hw).2
      have hS_adj : ∀ w ∈ S, G.Adj x w := fun w hw => (G.mem_neighborFinset x w).mp (Finset.mem_filter.mp hw).1
      set T' := addStarSub T x hx S hS_adj
      have hx_nd : x ∉ deadLeafFinset T := fun h => by
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        rw [deadLeafFinset, Finset.mem_filter] at h; exact hS_disj w hw (h.2 w (hS_adj w hw))
      have hT' := isTree_addStarSub G T hT x hx S hS_disj hS_adj
      have hV' : T'.verts.toFinset.card = T.verts.toFinset.card + S.card :=
        card_verts_addStarSub G T x hx S hS_disj hS_adj
      have hL' : (leafFinset T').card + 1 = (leafFinset T).card + S.card :=
        card_leaf_addStarSub_of_leaf G T x hx hx_leaf S (by omega) hS_disj hS_adj
      have hPsi_ok : kwPsi G T + (if T'.IsSpanning then 2 else 0) ≤ kwPsi G T' := by
        unfold kwPsi; split_ifs with hsp
        · have hD' : (deadLeafFinset T).card + S.card ≤ (deadLeafFinset T').card :=
            kw_deadLeaf_addStarSub_spanning_s3 T x hx S hS_disj hS_adj hx_nd hsp
          omega
        · have hD' : (deadLeafFinset T).card ≤ (deadLeafFinset T').card :=
            Finset.card_le_card (deadLeaf_subset_addStarSub G T x hx S hS_disj hS_adj hx_nd)
          omega
      refine ⟨T', hT', fun _ h => Or.inl h, by omega, ?_⟩
      by_cases hzS : z ∈ S
      · left; refine ⟨Or.inr hzS, ?_⟩
        split_ifs at hPsi_ok ⊢ <;> omega
      · right; refine ⟨fun h => h.elim hz_not hzS, hPsi_ok⟩
    · by_cases hM3 : ∃ x ∈ T.verts, T.degree x = 1 ∧ ∃ y : V, y ∉ T.verts ∧ G.Adj x y ∧
          2 ≤ ((G.neighborFinset y).filter (fun w => w ∉ T.verts ∧ w ≠ y)).card
      · obtain ⟨x, hx, hx_leaf, y, hy, hxy, hr⟩ := hM3
        set S1 : Finset V := {y}
        have hS1_disj : ∀ w ∈ S1, w ∉ T.verts := fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hy
        have hS1_adj : ∀ w ∈ S1, G.Adj x w := fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hxy
        set T1 := addStarSub T x hx S1 hS1_adj
        have hx_nd : x ∉ deadLeafFinset T := fun h => by
          rw [deadLeafFinset, Finset.mem_filter] at h; exact hy (h.2 y hxy)
        have hT1 := isTree_addStarSub G T hT x hx S1 hS1_disj hS1_adj
        have hy1 : y ∈ T1.verts := Or.inr (Finset.mem_singleton_self y)
        have hy_leaf1 : T1.degree y = 1 := addStarSub_degree_new G T x hx S1 hS1_disj hS1_adj (Finset.mem_singleton_self y)
        set S2 := (G.neighborFinset y).filter (fun w => w ∉ T.verts ∧ w ≠ y)
        have hS2_disj : ∀ w ∈ S2, w ∉ T1.verts := fun w hw hm => by
          have ⟨h1, h2⟩ := (Finset.mem_filter.mp hw).2
          rcases hm with hT_in | hS1_in
          · exact h1 hT_in
          · exact h2 (Finset.mem_singleton.mp hS1_in)
        have hS2_adj : ∀ w ∈ S2, G.Adj y w := fun w hw => (G.mem_neighborFinset y w).mp (Finset.mem_filter.mp hw).1
        set T2 := addStarSub T1 y hy1 S2 hS2_adj
        have hy_nd1 : y ∉ deadLeafFinset T1 := fun h => by
          obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < S2.card)
          rw [deadLeafFinset, Finset.mem_filter] at h; exact hS2_disj w hw (h.2 w (hS2_adj w hw))
        have hT2 := isTree_addStarSub G T1 hT1 y hy1 S2 hS2_disj hS2_adj
        have hV1 : T1.verts.toFinset.card = T.verts.toFinset.card + 1 := by
          rw [card_verts_addStarSub G T x hx S1 hS1_disj hS1_adj, Finset.card_singleton]
        have hV2 : T2.verts.toFinset.card = T1.verts.toFinset.card + S2.card :=
          card_verts_addStarSub G T1 y hy1 S2 hS2_disj hS2_adj
        have hL1 : (leafFinset T1).card + 1 = (leafFinset T).card + 1 := by
          rw [card_leaf_addStarSub_of_leaf G T x hx hx_leaf S1 (by simp [S1]) hS1_disj hS1_adj, Finset.card_singleton]
        have hL2 : (leafFinset T2).card + 1 = (leafFinset T1).card + S2.card :=
          card_leaf_addStarSub_of_leaf G T1 y hy1 hy_leaf1 S2 (by omega) hS2_disj hS2_adj
        have hD1 : (deadLeafFinset T).card ≤ (deadLeafFinset T1).card :=
          Finset.card_le_card (deadLeaf_subset_addStarSub G T x hx S1 hS1_disj hS1_adj hx_nd)
        have hPsi_ok : kwPsi G T + (if T2.IsSpanning then 2 else 0) ≤ kwPsi G T2 := by
          unfold kwPsi; split_ifs with hsp
          · have hD2 : (deadLeafFinset T1).card + S2.card ≤ (deadLeafFinset T2).card :=
              kw_deadLeaf_addStarSub_spanning_s3 T1 y hy1 S2 hS2_disj hS2_adj hy_nd1 hsp
            omega
          · have hD2 : (deadLeafFinset T1).card ≤ (deadLeafFinset T2).card :=
              Finset.card_le_card (deadLeaf_subset_addStarSub G T1 y hy1 S2 hS2_disj hS2_adj hy_nd1)
            omega
        refine ⟨T2, hT2, fun _ h => Or.inl (Or.inl h), by omega, ?_⟩
        by_cases hz2 : z ∈ T2.verts
        · left; refine ⟨hz2, ?_⟩; split_ifs at hPsi_ok ⊢ <;> omega
        · right; exact ⟨hz2, hPsi_ok⟩
      · have hcross : ∃ x ∈ T.verts, ∃ y : V, y ∉ T.verts ∧ G.Adj x y := by
          obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < T.verts.toFinset.card)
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
        have hx_pos := tree_deg_pos_ge2_s3 G T hT hcard2 hx
        have hx_leaf : T.degree x = 1 := by by_contra hne; exact hM1 ⟨x, hx, by omega, y, hy, hxy⟩
        set S : Finset V := {y}
        have hS_disj : ∀ w ∈ S, w ∉ T.verts := fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hy
        have hS_adj : ∀ w ∈ S, G.Adj x w := fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hxy
        set T' := addStarSub T x hx S hS_adj
        have hx_nd : x ∉ deadLeafFinset T := fun h => by
          rw [deadLeafFinset, Finset.mem_filter] at h; exact hy (h.2 y hxy)
        have hT' := isTree_addStarSub G T hT x hx S hS_disj hS_adj
        have hV' : T'.verts.toFinset.card = T.verts.toFinset.card + 1 := by
          rw [card_verts_addStarSub G T x hx S hS_disj hS_adj, Finset.card_singleton]
        have hL' : (leafFinset T').card = (leafFinset T).card := by
          have h : (leafFinset T').card + 1 = (leafFinset T).card + S.card :=
            card_leaf_addStarSub_of_leaf G T x hx hx_leaf S (by simp [S]) hS_disj hS_adj
          rw [Finset.card_singleton] at h; omega
        set B := (G.neighborFinset y).filter (fun w => w ∈ T.verts ∧ w ≠ x)
        have hB_sub_D' : B ⊆ deadLeafFinset T' := by
          intro w hw
          have hwy : G.Adj y w := (G.mem_neighborFinset y w).mp (Finset.mem_filter.mp hw).1
          have ⟨hwT, hwx⟩ := (Finset.mem_filter.mp hw).2
          have hw_pos := tree_deg_pos_ge2_s3 G T hT hcard2 hwT
          have hw_leaf : T.degree w = 1 := by by_contra hne; exact hM1 ⟨w, hwT, by omega, y, hy, hwy.symm⟩
          have hw_deg' : T'.degree w = 1 := by
            rw [addStarSub_degree_other G T x hx S hS_disj hS_adj hwT hwx, hw_leaf]
          rw [deadLeafFinset, Finset.mem_filter, leafFinset, Finset.mem_filter, Set.mem_toFinset]
          refine ⟨⟨Or.inl hwT, hw_deg'⟩, fun u hwu => ?_⟩
          by_cases huT : u ∈ T.verts
          · exact Or.inl huT
          · by_cases huy : u = y
            · exact Or.inr (huy ▸ Finset.mem_singleton_self y)
            · exfalso
              have h2 : 2 ≤ ((G.neighborFinset w).filter (fun v => v ∉ T.verts)).card := by
                have hsub : ({y, u} : Finset V) ⊆ (G.neighborFinset w).filter (fun v => v ∉ T.verts) := by
                  intro v hv; rcases Finset.mem_insert.mp hv with hv1 | hv'
                  · rw [hv1]; exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset w y).mpr hwy.symm, hy⟩
                  · rw [Finset.mem_singleton.mp hv']; exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset w u).mpr hwu, huT⟩
                have hc := Finset.card_le_card hsub; rw [Finset.card_pair (Ne.symm huy)] at hc; exact hc
              exact hM2 ⟨w, hwT, hw_leaf, h2⟩
        have hB_disj_D : Disjoint (deadLeafFinset T) B := Finset.disjoint_left.mpr fun w hwD hwB => by
          rw [deadLeafFinset, Finset.mem_filter] at hwD
          exact hy (hwD.2 y ((G.mem_neighborFinset y w).mp (Finset.mem_filter.mp hwB).1).symm)
        have hD_sub_D' : deadLeafFinset T ⊆ deadLeafFinset T' :=
          deadLeaf_subset_addStarSub G T x hx S hS_disj hS_adj hx_nd
        set Out := (G.neighborFinset y).filter (fun w => w ∉ T.verts ∧ w ≠ y)
        have hOut_le1 : Out.card ≤ 1 := by
          by_contra hgt
          exact hM3 ⟨x, hx, hx_leaf, y, hy, hxy, by change 2 ≤ Out.card; omega⟩
        have hNy_sub : G.neighborFinset y ⊆ insert x (B ∪ Out) := fun w hw => by
          have hwy : G.Adj y w := (G.mem_neighborFinset y w).mp hw
          by_cases hwx : w = x
          · rw [hwx]; exact Finset.mem_insert_self x _
          · refine Finset.mem_insert_of_mem ?_
            by_cases hwT : w ∈ T.verts
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, hwT, hwx⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, hwT, hwy.ne.symm⟩)
        have h1_B_Out : G.degree y ≤ 1 + B.card + Out.card := by
          rw [← G.card_neighborFinset_eq_degree]
          have h1 := Finset.card_le_card hNy_sub
          have h2 := Finset.card_insert_le x (B ∪ Out)
          have h3 := Finset.card_union_le B Out
          omega
        refine ⟨T', hT', fun _ h => Or.inl h, by omega, ?_⟩
        by_cases hyz : y = z
        · left
          refine ⟨Or.inr (hyz ▸ Finset.mem_singleton_self z), ?_⟩
          have hdeg_y : 2 ≤ (G.neighborFinset y).card := by rw [G.card_neighborFinset_eq_degree]; exact hyz ▸ hdz2
          unfold kwPsi; split_ifs with hsp
          · have hOut0 : Out.card = 0 := by
              rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
              intro w hw; have ⟨hwT, hwy⟩ := (Finset.mem_filter.mp hw).2
              rcases hsp w with h1 | h2
              · exact hwT h1
              · exact hwy (Finset.mem_singleton.mp h2)
            have hB1 : 1 ≤ B.card := by rw [G.card_neighborFinset_eq_degree] at hdeg_y; omega
            have hy_in_D' : y ∈ deadLeafFinset T' := by
              rw [deadLeafFinset, Finset.mem_filter, leafFinset, Finset.mem_filter, Set.mem_toFinset]
              exact ⟨⟨Or.inr (Finset.mem_singleton_self y),
                addStarSub_degree_new G T x hx S hS_disj hS_adj (Finset.mem_singleton_self y)⟩, fun u _ => hsp u⟩
            have hy_not_DB : y ∉ deadLeafFinset T ∪ B := fun h => by
              rcases Finset.mem_union.mp h with hD | hB
              · rw [deadLeafFinset, Finset.mem_filter, leafFinset, Finset.mem_filter, Set.mem_toFinset] at hD; exact hy hD.1.1
              · exact hy (Finset.mem_filter.mp hB).2.1
            have hc := Finset.card_le_card (Finset.insert_subset hy_in_D' (Finset.union_subset hD_sub_D' hB_sub_D'))
            rw [Finset.card_insert_of_notMem hy_not_DB, Finset.card_union_of_disjoint hB_disj_D] at hc; omega
          · have hD : (deadLeafFinset T).card ≤ (deadLeafFinset T').card := Finset.card_le_card hD_sub_D'
            omega
        · right
          refine ⟨fun h => ?_, ?_⟩
          · rcases h with h1 | h2
            · exact hz_not h1
            · exact hyz (Finset.mem_singleton.mp h2).symm
          · have hdeg_y : 3 ≤ G.degree y := hrest y hyz
            unfold kwPsi; split_ifs with hsp
            · have hOut0 : Out.card = 0 := by
                rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
                intro w hw; have ⟨hwT, hwy⟩ := (Finset.mem_filter.mp hw).2
                rcases hsp w with h1 | h2
                · exact hwT h1
                · exact hwy (Finset.mem_singleton.mp h2)
              have hy_in_D' : y ∈ deadLeafFinset T' := by
                rw [deadLeafFinset, Finset.mem_filter, leafFinset, Finset.mem_filter, Set.mem_toFinset]
                exact ⟨⟨Or.inr (Finset.mem_singleton_self y),
                  addStarSub_degree_new G T x hx S hS_disj hS_adj (Finset.mem_singleton_self y)⟩, fun u _ => hsp u⟩
              have hy_not_DB : y ∉ deadLeafFinset T ∪ B := fun h => by
                rcases Finset.mem_union.mp h with hD | hB
                · rw [deadLeafFinset, Finset.mem_filter, leafFinset, Finset.mem_filter, Set.mem_toFinset] at hD; exact hy hD.1.1
                · exact hy (Finset.mem_filter.mp hB).2.1
              have hc := Finset.card_le_card (Finset.insert_subset hy_in_D' (Finset.union_subset hD_sub_D' hB_sub_D'))
              rw [Finset.card_insert_of_notMem hy_not_DB, Finset.card_union_of_disjoint hB_disj_D] at hc; omega
            · by_cases hOut0 : Out.card = 0
              · have hy_in_D' : y ∈ deadLeafFinset T' := by
                  rw [deadLeafFinset, Finset.mem_filter, leafFinset, Finset.mem_filter, Set.mem_toFinset]
                  refine ⟨⟨Or.inr (Finset.mem_singleton_self y),
                    addStarSub_degree_new G T x hx S hS_disj hS_adj (Finset.mem_singleton_self y)⟩, fun u hyu => ?_⟩
                  by_cases huT : u ∈ T.verts
                  · exact Or.inl huT
                  · exfalso
                    have huOut : u ∈ Out := Finset.mem_filter.mpr ⟨(G.mem_neighborFinset y u).mpr hyu, huT, hyu.ne.symm⟩
                    rw [Finset.card_eq_zero] at hOut0; rw [hOut0] at huOut; exact Finset.notMem_empty u huOut
                have hy_not_D : y ∉ deadLeafFinset T := fun hD => by
                  rw [deadLeafFinset, Finset.mem_filter, leafFinset, Finset.mem_filter, Set.mem_toFinset] at hD; exact hy hD.1.1
                have hc := Finset.card_le_card (Finset.insert_subset hy_in_D' hD_sub_D')
                rw [Finset.card_insert_of_notMem hy_not_D] at hc; omega
              · have hB1 : 1 ≤ B.card := by omega
                have hc := Finset.card_le_card (Finset.union_subset hD_sub_D' hB_sub_D')
                rw [Finset.card_union_of_disjoint hB_disj_D] at hc; omega

/-- **Generic `kw3` Seed Theorem**: from ANY non-spanning subtree `T₀` (`|V(T₀)| ≥ 2`),
    - if `z ∈ T₀.verts` and `21 ≤ n + kwPsi G T₀ + 2`, then `6 ≤ Ls G`;
    - if `z ∉ T₀.verts` and `21 ≤ n + kwPsi G T₀ + 1`, then `6 ≤ Ls G`. -/
private lemma kw3_ls_ge_6_of_tree_seed (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (z : V) (hdz2 : 2 ≤ G.degree z) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (T₀ : Subgraph G) (hT₀ : IsTree T₀.coe) (hcard2 : 2 ≤ T₀.verts.toFinset.card)
    (hVlt : T₀.verts.toFinset.card < Fintype.card V)
    (hbound : (z ∈ T₀.verts ∧ (21 : ℤ) ≤ (Fintype.card V : ℤ) + kwPsi G T₀ + 2) ∨
              ((21 : ℤ) ≤ (Fintype.card V : ℤ) + kwPsi G T₀ + 1)) :
    (6 : ℝ) ≤ Ls G := by
  have hsp0 : ¬ T₀.IsSpanning := fun hsp => by
    have heq : T₀.verts.toFinset = Finset.univ := by ext v; simp [hsp v]
    have hc := congrArg Finset.card heq; rw [Finset.card_univ] at hc; omega
  have hrun_in : ∀ k : ℕ, ∀ T : Subgraph G, IsTree T.coe → z ∈ T.verts →
        2 ≤ T.verts.toFinset.card → Fintype.card V - T.verts.toFinset.card ≤ k → ¬ T.IsSpanning →
        (21 : ℤ) ≤ (Fintype.card V : ℤ) + kwPsi G T + 2 →
        ∃ Tfin : Subgraph G, Tfin.IsSpanning ∧ IsTree Tfin.coe ∧
          (21 : ℤ) ≤ (Fintype.card V : ℤ) + kwPsi G Tfin := by
      intro k; induction k with
      | zero =>
        intro T _ _ _ hk hns _
        exfalso; apply hns; intro v
        have heq : T.verts.toFinset = Finset.univ :=
          Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [Finset.card_univ]; omega)
        exact Set.mem_toFinset.mp (heq ▸ Finset.mem_univ v)
      | succ k ih =>
        intro T hT hzT hc2 hk hns hPsi
        have hminT : ∀ v : V, v ∉ T.verts → 3 ≤ G.degree v := fun v hv => hrest v (fun h => hv (h ▸ hzT))
        obtain ⟨T', hT', hsub', hlt, hstep⟩ := kw3_step G hG T hminT hT hc2 hns
        by_cases hsp' : T'.IsSpanning
        · rw [if_pos hsp'] at hstep; exact ⟨T', hsp', hT', by omega⟩
        · rw [if_neg hsp', add_zero] at hstep
          exact ih T' hT' (hsub' hzT) (by omega) (by omega) hsp' (by omega)
  have hrun_out : ∀ k : ℕ, ∀ T : Subgraph G, IsTree T.coe →
        2 ≤ T.verts.toFinset.card → Fintype.card V - T.verts.toFinset.card ≤ k → ¬ T.IsSpanning →
        (21 : ℤ) ≤ (Fintype.card V : ℤ) + kwPsi G T + 1 →
        ∃ Tfin : Subgraph G, Tfin.IsSpanning ∧ IsTree Tfin.coe ∧
          (21 : ℤ) ≤ (Fintype.card V : ℤ) + kwPsi G Tfin := by
      intro k; induction k with
      | zero =>
        intro T _ _ hk hns _
        exfalso; apply hns; intro v
        have heq : T.verts.toFinset = Finset.univ :=
          Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [Finset.card_univ]; omega)
        exact Set.mem_toFinset.mp (heq ▸ Finset.mem_univ v)
      | succ k ih =>
        intro T hT hc2 hk hns hPsi
        by_cases hzT : z ∈ T.verts
        · exact hrun_in (k + 1) T hT hzT hc2 hk hns (by omega)
        · obtain ⟨T', hT', _, hlt, hbranch⟩ := kw3_step_one_deg2_s3 G hG z hdz2 hrest T hzT hT hc2 hns
          rcases hbranch with ⟨hzT', hstep⟩ | ⟨_, hstep⟩
          · by_cases hsp' : T'.IsSpanning
            · rw [if_pos hsp'] at hstep; exact ⟨T', hsp', hT', by omega⟩
            · rw [if_neg hsp'] at hstep
              exact hrun_in k T' hT' hzT' (by omega) (by omega) hsp' (by omega)
          · by_cases hsp' : T'.IsSpanning
            · rw [if_pos hsp'] at hstep; exact ⟨T', hsp', hT', by omega⟩
            · rw [if_neg hsp', add_zero] at hstep
              exact ih T' hT' (by omega) (by omega) hsp' (by omega)
  obtain ⟨Tfin, hspfin, hTfin, hPsifin⟩ :
      ∃ Tfin : Subgraph G, Tfin.IsSpanning ∧ IsTree Tfin.coe ∧
        (21 : ℤ) ≤ (Fintype.card V : ℤ) + kwPsi G Tfin := by
    rcases hbound with ⟨hz0, hb⟩ | hb
    · exact hrun_in (Fintype.card V) T₀ hT₀ hz0 hcard2 (Nat.sub_le _ _) hsp0 hb
    · exact hrun_out (Fintype.card V) T₀ hT₀ hcard2 (Nat.sub_le _ _) hsp0 hb
  have hVfin : Tfin.verts.toFinset.card = Fintype.card V := by
    have : Tfin.verts.toFinset = Finset.univ := by ext v; simp [hspfin v]
    rw [this, Finset.card_univ]
  have hDfin : deadLeafFinset Tfin = leafFinset Tfin := by
    ext u; simp only [deadLeafFinset, Finset.mem_filter, and_iff_left_iff_imp]; intro _ w _; exact hspfin w
  unfold kwPsi at hPsifin; rw [hDfin, hVfin] at hPsifin
  have hL6 : 6 ≤ (leafFinset Tfin).card := by omega
  exact (show (6 : ℝ) ≤ (leafFinset Tfin).card by exact_mod_cast hL6).trans
    (ls_ge_leaves_of_subtree G hG Tfin hTfin)

/-- Build a star subtree at `v₀` (`deg v₀ ≥ 2`) with exact `|V|`, `|L|`, leaf degrees, and `kwPsi ≥ 2 deg v₀ - 1`. -/
private lemma star_seed_kwPsi (G : SimpleGraph V) [DecidableRel G.Adj]
    (v₀ : V) (hdeg2 : 2 ≤ G.degree v₀) :
    ∃ T₀ : Subgraph G, IsTree T₀.coe ∧
      (∀ w, w ∈ T₀.verts ↔ w = v₀ ∨ G.Adj v₀ w) ∧
      (∀ w, G.Adj v₀ w → T₀.degree w = 1) ∧
      T₀.verts.toFinset.card = G.degree v₀ + 1 ∧
      (leafFinset T₀).card = G.degree v₀ ∧
      (2 * (G.degree v₀ : ℤ) - 1) ≤ kwPsi G T₀ := by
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
      rw [heq, Finset.card_singleton]
    have hSc : S0.card = G.degree v₀ := G.card_neighborFinset_eq_degree v₀
    have h1' : T0.verts.toFinset.card = (@Set.toFinset V Tbase.verts _).card + S0.card := by convert h1
    omega
  have hL0 : (leafFinset T0).card = G.degree v₀ := by
    have heq : leafFinset T0 = S0 := by
      ext v; simp only [leafFinset, Finset.mem_filter, Set.mem_toFinset]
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
  refine ⟨T0, hT0, fun w => ?_, fun w hw => addStarSub_degree_new G Tbase v₀ rfl S0 hS0_disj hS0_adj ((G.mem_neighborFinset v₀ w).mpr hw), hV0, hL0, by unfold kwPsi; omega⟩
  constructor
  · rintro (h | h); exact Or.inl h; exact Or.inr ((G.mem_neighborFinset v₀ w).mp h)
  · rintro (rfl | h); exact Or.inl rfl; exact Or.inr ((G.mem_neighborFinset v₀ w).mpr h)

/-- Build a double-star subtree on a triangle-free edge `u ~ w` (`N(u) ∩ N(w) = ∅`, `deg u, deg w ≥ 2`). -/
private lemma double_star_seed_kwPsi (G : SimpleGraph V) [DecidableRel G.Adj]
    (u w : V) (huw : G.Adj u w) (hdu : 2 ≤ G.degree u) (hdw : 2 ≤ G.degree w)
    (hdisj : Disjoint (G.neighborFinset u) (G.neighborFinset w)) :
    ∃ T₀ : Subgraph G, IsTree T₀.coe ∧
      (∀ x, x ∈ T₀.verts ↔ x = u ∨ G.Adj u x ∨ G.Adj w x) ∧
      T₀.verts.toFinset.card = G.degree u + G.degree w ∧
      (leafFinset T₀).card = G.degree u + G.degree w - 2 ∧
      (2 * ((G.degree u : ℤ) + (G.degree w : ℤ)) - 6) ≤ kwPsi G T₀ := by
  obtain ⟨T1, hT1, hmem1, hdeg1, hV1, hL1, _⟩ := star_seed_kwPsi G u hdu
  have hw1 : w ∈ T1.verts := (hmem1 w).mpr (Or.inr huw)
  have hw_leaf1 : T1.degree w = 1 := hdeg1 w huw
  set S2 := (G.neighborFinset w).erase u
  have hS2_card : S2.card = G.degree w - 1 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset w u).mpr huw.symm), G.card_neighborFinset_eq_degree]
  have hS2_disj : ∀ x ∈ S2, x ∉ T1.verts := fun x hx hx1 => by
    obtain ⟨hxu, hxw⟩ := Finset.mem_erase.mp hx
    rcases (hmem1 x).mp hx1 with rfl | hux
    · exact hxu rfl
    · exact Finset.disjoint_left.mp hdisj ((G.mem_neighborFinset u x).mpr hux) hxw
  have hS2_adj : ∀ x ∈ S2, G.Adj w x := fun x hx => (G.mem_neighborFinset w x).mp (Finset.mem_erase.mp hx).2
  set T2 := addStarSub T1 w hw1 S2 hS2_adj
  have hT2 := isTree_addStarSub G T1 hT1 w hw1 S2 hS2_disj hS2_adj
  have hV2 : T2.verts.toFinset.card = G.degree u + G.degree w := by
    rw [card_verts_addStarSub G T1 w hw1 S2 hS2_disj hS2_adj, hV1, hS2_card]; omega
  have hL2 : (leafFinset T2).card = G.degree u + G.degree w - 2 := by
    have h := card_leaf_addStarSub_of_leaf G T1 w hw1 hw_leaf1 S2 (by rw [hS2_card]; omega) hS2_disj hS2_adj
    change (leafFinset T2).card + 1 = _ at h; rw [hL1, hS2_card] at h; omega
  refine ⟨T2, hT2, fun x => ?_, hV2, hL2, by unfold kwPsi; rw [hV2, hL2]; omega⟩
  constructor
  · rintro (h | h)
    · rcases (hmem1 x).mp h with rfl | hux; exact Or.inl rfl; exact Or.inr (Or.inl hux)
    · exact Or.inr (Or.inr (hS2_adj x h))
  · rintro (hxu | hux | hwx)
    · exact Or.inl ((hmem1 x).mpr (Or.inl hxu))
    · exact Or.inl ((hmem1 x).mpr (Or.inr hux))
    · by_cases hxu' : x = u
      · exact Or.inl ((hmem1 x).mpr (Or.inl hxu'))
      · exact Or.inr (Finset.mem_erase.mpr ⟨hxu', (G.mem_neighborFinset w x).mpr hwx⟩)

/-- At `11 ≤ n ≤ 13, Ls G < 6`, every vertex has degree `≤ 4`. -/
private lemma s3_11to13_max_deg_le_4 (G : SimpleGraph V) [DecidableRel G.Adj]
    (h2 : IsTwoConnected G) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hn11 : 11 ≤ Fintype.card V) (hLs : Ls G < 6) : ∀ v : V, G.degree v ≤ 4 := by
  have hdz2 := twoConn_min_deg_two_s3 G h2 (by omega) z
  intro v; by_contra hgt; push Not at hgt
  by_cases h6 : 6 ≤ G.degree v
  · obtain ⟨T0, hT0, _, _, _, hL0, _⟩ := star_seed_kwPsi G v (by omega)
    have hLs6 := (show (6 : ℝ) ≤ (leafFinset T0).card by exact_mod_cast (by omega : 6 ≤ (leafFinset T0).card)).trans
      (ls_ge_leaves_of_subtree G h2.1 T0 hT0)
    linarith
  · have h5 : G.degree v = 5 := by omega
    obtain ⟨T0, hT0, _, _, hV0, _, hpsi0⟩ := star_seed_kwPsi G v (by omega)
    have h6' := kw3_ls_ge_6_of_tree_seed G h2.1 z hdz2 hrest T0 hT0 (by omega) (by omega) (Or.inr (by omega))
    linarith

/-- At `12 ≤ n ≤ 13, Ls G < 6`, both neighbors of `z` have degree `3`. -/
private lemma s3_12to13_deg_ab_eq_3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (h2 : IsTwoConnected G) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hn12 : 12 ≤ Fintype.card V) (hLs : Ls G < 6) {v : V} (hzv : G.Adj z v) :
    G.degree v = 3 := by
  have hvz : v ≠ z := (G.ne_of_adj hzv).symm
  have h3 := hrest v hvz
  have hle4 := s3_11to13_max_deg_le_4 G h2 z hrest (by omega) hLs v
  have hdz2 := twoConn_min_deg_two_s3 G h2 (by omega) z
  by_contra hne
  have h4 : G.degree v = 4 := by omega
  obtain ⟨T0, hT0, hmem0, _, hV0, _, hpsi0⟩ := star_seed_kwPsi G v (by omega)
  have hz0 : z ∈ T0.verts := (hmem0 z).mpr (Or.inr hzv.symm)
  have h6 := kw3_ls_ge_6_of_tree_seed G h2.1 z hdz2 hrest T0 hT0 (by omega) (by omega) (Or.inl ⟨hz0, by omega⟩)
  linarith

/-- At `n = 13, Ls G < 6`, EVERY vertex `v ≠ z` has degree `3`. -/
private lemma s3_13_all_deg3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (h2 : IsTwoConnected G) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hn13 : Fintype.card V = 13) (hLs : Ls G < 6) : ∀ v : V, v ≠ z → G.degree v = 3 := by
  have hdz2 := twoConn_min_deg_two_s3 G h2 (by omega) z
  have hle4 := s3_11to13_max_deg_le_4 G h2 z hrest (by omega) hLs
  intro v hvz
  have h3 := hrest v hvz
  have h4le := hle4 v
  by_contra hne
  have h4 : G.degree v = 4 := by omega
  obtain ⟨T0, hT0, _, _, hV0, _, hpsi0⟩ := star_seed_kwPsi G v (by omega)
  have h6 := kw3_ls_ge_6_of_tree_seed G h2.1 z hdz2 hrest T0 hT0 (by omega) (by omega) (Or.inr (by omega))
  linarith

/-- Double-star `Ls ≥ 6` knockout for triangle-free edges `u ~ w`. -/
private lemma s3_double_star_ls_ge_6 (G : SimpleGraph V) [DecidableRel G.Adj]
    (h2 : IsTwoConnected G) (z : V) (hn11 : 11 ≤ Fintype.card V)
    (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    {u w : V} (huw : G.Adj u w) (hdu : 2 ≤ G.degree u) (hdw : 2 ≤ G.degree w)
    (hdisj : Disjoint (G.neighborFinset u) (G.neighborFinset w))
    (hcond : ((G.Adj u z ∨ G.Adj w z) ∧ 25 ≤ Fintype.card V + 2 * (G.degree u + G.degree w)) ∨
             (26 ≤ Fintype.card V + 2 * (G.degree u + G.degree w))) :
    (6 : ℝ) ≤ Ls G := by
  have hdz2 := twoConn_min_deg_two_s3 G h2 (by omega) z
  obtain ⟨T0, hT0, hmem0, hV0, hL0, hpsi0⟩ := double_star_seed_kwPsi G u w huw hdu hdw hdisj
  by_cases hL6 : 6 ≤ (leafFinset T0).card
  · exact (show (6 : ℝ) ≤ (leafFinset T0).card by exact_mod_cast hL6).trans
      (ls_ge_leaves_of_subtree G h2.1 T0 hT0)
  · refine kw3_ls_ge_6_of_tree_seed G h2.1 z hdz2 hrest T0 hT0 (by omega) (by omega) ?_
    rcases hcond with ⟨hz, hb⟩ | hb
    · left; exact ⟨(hmem0 z).mpr (Or.inr hz), by omega⟩
    · right; omega

/-- **Pure-Arithmetic `IsOneTough (JoinK1 G)`** for ALL `11 ≤ n ≤ 13` with `Ls G < 6`! -/
private lemma oneTough_joinK1_of_s3_11to13 (G : SimpleGraph V) [DecidableRel G.Adj]
    (h2 : IsTwoConnected G) (z : V) (hdz : G.degree z < 3)
    (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hn11 : 11 ≤ Fintype.card V) (hn13 : Fintype.card V ≤ 13)
    (hLs : Ls G < 6) : IsOneTough (JoinK1 G) := by
  by_contra hnot
  obtain ⟨S, hSne, f, hsurj, hconst⟩ := exists_cut_of_not_oneTough_joinK1 G h2.1 hnot
  have hmax4 := s3_11to13_max_deg_le_4 G h2 z hrest hn11 hLs
  have hdz2 := twoConn_min_deg_two_s3 G h2 (by omega) z
  have hsum_card := sum_cutFiber_card_add_S S f
  have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr hSne
  -- `S.card ≠ 1` by 2-connectivity:
  have hS_ge2 : 2 ≤ S.card := by
    by_contra hlt
    have h1 : S.card = 1 := by omega
    obtain ⟨s₀, hSeq1⟩ := Finset.card_eq_one.mp h1
    obtain ⟨u, hu⟩ := cutFiber_nonempty S f hsurj ⟨0, by omega⟩
    obtain ⟨v, hv⟩ := cutFiber_nonempty S f hsurj ⟨1, by omega⟩
    obtain ⟨huS, hfu⟩ := (Finset.mem_filter.mp hu).2
    obtain ⟨hvS, hfv⟩ := (Finset.mem_filter.mp hv).2
    have hu_er : u ∈ Finset.univ.erase s₀ := Finset.mem_erase.mpr ⟨fun h => huS (hSeq1 ▸ h ▸ Finset.mem_singleton_self s₀), Finset.mem_univ u⟩
    have hv_er : v ∈ Finset.univ.erase s₀ := Finset.mem_erase.mpr ⟨fun h => hvS (hSeq1 ▸ h ▸ Finset.mem_singleton_self s₀), Finset.mem_univ v⟩
    obtain ⟨p, hp⟩ := (h2.2 s₀).2 u hu_er v hv_er
    have hwalk : ∀ a b : V, ∀ w : G.Walk a b, (∀ x ∈ w.support, x ∉ S) →
        ∀ ha : a ∉ S, ∀ hb : b ∉ S, f ⟨a, ha⟩ = f ⟨b, hb⟩ := by
      intro a b w; induction w with
      | nil => intro _ _ _; rfl
      | @cons a c b hac rest ih =>
        intro hw ha hb
        have hcS : c ∉ S := hw c (List.mem_cons_of_mem _ (Walk.start_mem_support rest))
        exact (hconst ⟨a, ha⟩ ⟨c, hcS⟩ hac).trans (ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)) hcS hb)
    have hEq := hwalk u v p (fun x hx hxS => (Finset.mem_erase.mp (hp x hx)).1 (Finset.mem_singleton.mp (hSeq1 ▸ hxS))) huS hvS
    have hval := congrArg Fin.val (hfu.symm.trans (hEq.trans hfv))
    simp at hval
  -- Upper bound on `S.card`: `S.card + (S.card + 2) ≤ n ≤ 13 ⇒ S.card ≤ 5`!
  have hS_le5 : S.card ≤ 5 := by
    have hge : S.card + 2 ≤ ∑ i : Fin (S.card + 2), (cutFiber S f i).card := by
      calc S.card + 2 = ∑ _i : Fin (S.card + 2), 1 := by simp
        _ ≤ ∑ i : Fin (S.card + 2), (cutFiber S f i).card :=
          Finset.sum_le_sum fun i _ => Finset.card_pos.mpr (cutFiber_nonempty S f hsurj i)
    omega
  -- Count edges `e(F_i, S) = ∑_{v ∈ F_i} |N(v) ∩ S|` for each fiber `F_i = cutFiber S f i`:
  let eToS : Fin (S.card + 2) → ℕ := fun i => ∑ v ∈ cutFiber S f i, (G.neighborFinset v ∩ S).card
  -- Every vertex `v ∈ F_i` has all its neighbors inside `F_i ∪ S`!
  have hnbr_sub : ∀ i : Fin (S.card + 2), ∀ v ∈ cutFiber S f i,
      G.neighborFinset v ⊆ cutFiber S f i ∪ S := fun i v hv w hw => by
    rw [Finset.mem_union]
    by_cases hwS : w ∈ S
    · exact Or.inr hwS
    · left
      obtain ⟨hvS, hfv⟩ := (Finset.mem_filter.mp hv).2
      have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwS, (hconst ⟨v, hvS⟩ ⟨w, hwS⟩ hvw).symm.trans hfv⟩
  -- For EVERY fiber `i`, `2 ≤ eToS i` (by 2-connectivity: `F_i` has ≥ 2 distinct neighbors in `S`!)
  have heToS_ge2 : ∀ i : Fin (S.card + 2), 2 ≤ eToS i := by
    intro i
    obtain ⟨u, hu⟩ := cutFiber_nonempty S f hsurj i
    -- Pick a vertex `v` in a DIFFERENT fiber `j ≠ i`:
    let j : Fin (S.card + 2) := if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hij : i ≠ j := by
      intro h; have := congrArg Fin.val h; dsimp [j] at this
      split_ifs at this with hi0
      · simp [hi0] at this
      · simp at this; exact hi0 (congrArg Fin.val this)
    obtain ⟨v, hv⟩ := cutFiber_nonempty S f hsurj j
    -- Suppose for contradiction all edges from `F_i` to `S` land in at most 1 vertex `s₀ ∈ S` (or 0):
    by_contra hlt; push Not at hlt
    have hle1 : eToS i ≤ 1 := by omega
    -- Find a single vertex `s₀ ∈ S` containing all neighbors of `F_i` in `S`:
    obtain ⟨s₀, hs₀⟩ : ∃ s₀ : V, ∀ x ∈ cutFiber S f i, ∀ w ∈ S, G.Adj x w → w = s₀ := by
      by_cases hex : ∃ x ∈ cutFiber S f i, ∃ w ∈ S, G.Adj x w
      · obtain ⟨x0, hx0, w0, hw0, hx0w0⟩ := hex
        refine ⟨w0, fun x hx w hw hxw => ?_⟩
        by_contra hne
        by_cases hxx : x = x0
        · have h2e : 2 ≤ (G.neighborFinset x ∩ S).card := by
            have hsub : ({w0, w} : Finset V) ⊆ G.neighborFinset x ∩ S := fun t ht => by
              rcases Finset.mem_insert.mp ht with htw | ht'
              · rw [htw]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x w0).mpr (hxx ▸ hx0w0), hw0⟩
              · rw [Finset.mem_singleton.mp ht']; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x w).mpr hxw, hw⟩
            have hc := Finset.card_le_card hsub; rw [Finset.card_pair (Ne.symm hne)] at hc; exact hc
          have hle := Finset.single_le_sum (f := fun t => (G.neighborFinset t ∩ S).card) (fun _ _ => Nat.zero_le _) hx
          change (G.neighborFinset x ∩ S).card ≤ eToS i at hle; omega
        · have h1 : 1 ≤ (G.neighborFinset x0 ∩ S).card :=
            Finset.card_pos.mpr ⟨w0, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x0 w0).mpr hx0w0, hw0⟩⟩
          have h2' : 1 ≤ (G.neighborFinset x ∩ S).card :=
            Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x w).mpr hxw, hw⟩⟩
          have hsub : ({x0, x} : Finset V) ⊆ cutFiber S f i := by
            intro t ht; rcases Finset.mem_insert.mp ht with rfl | ht'; exact hx0; rw [Finset.mem_singleton.mp ht']; exact hx
          have hle : ∑ t ∈ ({x0, x} : Finset V), (G.neighborFinset t ∩ S).card ≤ eToS i :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
          rw [Finset.sum_pair (Ne.symm hxx)] at hle; omega
      · push Not at hex; exact ⟨u, fun x hx w hw hxw => absurd hxw (hex x hx w hw)⟩
    have hus₀ : u ≠ s₀ := by
      intro h; subst h
      obtain ⟨p⟩ := h2.1 u v
      have hstay : ∀ {a b : V} (q : G.Walk a b), a ∈ cutFiber S f i → b ∈ cutFiber S f i := by
        intro a b q; induction q with
        | nil => intro ha; exact ha
        | @cons a c b hac rest ih =>
          intro ha
          have hc : c ∈ cutFiber S f i ∪ S := (hnbr_sub i a ha) ((G.mem_neighborFinset a c).mpr hac)
          rcases Finset.mem_union.mp hc with hcF | hcS
          · exact ih hcF
          · have : c = u := hs₀ a ha c hcS hac
            exact absurd (this ▸ hcS) (Finset.mem_filter.mp hu).2.1
      have hv_in : v ∈ cutFiber S f i := hstay p hu
      exact hij ((Finset.mem_filter.mp hv_in).2.2.symm.trans (Finset.mem_filter.mp hv).2.2)
    have hvs₀ : v ≠ s₀ := by
      intro h; subst h
      obtain ⟨p⟩ := h2.1 u v
      have hstay : ∀ {a b : V} (q : G.Walk a b), a ∈ cutFiber S f i → b ∈ cutFiber S f i := by
        intro a b q; induction q with
        | nil => intro ha; exact ha
        | @cons a c b hac rest ih =>
          intro ha
          rcases Finset.mem_union.mp ((hnbr_sub i a ha) ((G.mem_neighborFinset a c).mpr hac)) with hcF | hcS
          · exact ih hcF
          · have : c = v := hs₀ a ha c hcS hac
            exact absurd (this ▸ hcS) (Finset.mem_filter.mp hv).2.1
      exact hij ((Finset.mem_filter.mp (hstay p hu)).2.2.symm.trans (Finset.mem_filter.mp hv).2.2)
    obtain ⟨p, hp⟩ := (h2.2 s₀).2 u (Finset.mem_erase.mpr ⟨hus₀, Finset.mem_univ u⟩)
      v (Finset.mem_erase.mpr ⟨hvs₀, Finset.mem_univ v⟩)
    have hstay : ∀ {a b : V} (q : G.Walk a b), (∀ x ∈ q.support, x ≠ s₀) →
        a ∈ cutFiber S f i → b ∈ cutFiber S f i := by
      intro a b q; induction q with
      | nil => intro _ ha; exact ha
      | @cons a c b hac rest ih =>
        intro hq ha
        have hcne : c ≠ s₀ := hq c (List.mem_cons_of_mem a (Walk.start_mem_support rest))
        rcases Finset.mem_union.mp ((hnbr_sub i a ha) ((G.mem_neighborFinset a c).mpr hac)) with hcF | hcS
        · exact ih (fun x hx => hq x (List.mem_cons_of_mem a hx)) hcF
        · exact absurd (hs₀ a ha c hcS hac) hcne
    have hv_in := hstay p (fun x hx => (Finset.mem_erase.mp (hp x hx)).1) hu
    exact hij ((Finset.mem_filter.mp hv_in).2.2.symm.trans (Finset.mem_filter.mp hv).2.2)
  -- For EVERY fiber `i` avoiding `z` with `|F_i| ≤ 3`, `3 ≤ eToS i`!
  have heToS_small_ge3 : ∀ i : Fin (S.card + 2), z ∉ cutFiber S f i → (cutFiber S f i).card ≤ 3 →
      3 ≤ eToS i := by
    intro i hnz hle3
    have hsum_deg : ∑ v ∈ cutFiber S f i, G.degree v ≤
        (cutFiber S f i).card * ((cutFiber S f i).card - 1) + eToS i := by
      have h1 : ∀ v ∈ cutFiber S f i, G.degree v ≤ ((cutFiber S f i).card - 1) + (G.neighborFinset v ∩ S).card := by
        intro v hv
        have hsub : G.neighborFinset v ⊆ ((cutFiber S f i).erase v) ∪ (G.neighborFinset v ∩ S) := fun w hw => by
          rw [Finset.mem_union]
          by_cases hwS : w ∈ S
          · exact Or.inr (Finset.mem_inter.mpr ⟨hw, hwS⟩)
          · left
            have hvw := (G.mem_neighborFinset v w).mp hw
            have hwF : w ∈ cutFiber S f i := (Finset.mem_union.mp ((hnbr_sub i v hv) hw)).resolve_right hwS
            exact Finset.mem_erase.mpr ⟨hvw.ne.symm, hwF⟩
        have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        rw [G.card_neighborFinset_eq_degree, Finset.card_erase_of_mem hv] at hc; exact hc
      calc ∑ v ∈ cutFiber S f i, G.degree v
          ≤ ∑ v ∈ cutFiber S f i, (((cutFiber S f i).card - 1) + (G.neighborFinset v ∩ S).card) :=
            Finset.sum_le_sum h1
        _ = (cutFiber S f i).card * ((cutFiber S f i).card - 1) + eToS i := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    have hsum_lb : 3 * (cutFiber S f i).card ≤ ∑ v ∈ cutFiber S f i, G.degree v := by
      calc 3 * (cutFiber S f i).card = ∑ _v ∈ cutFiber S f i, 3 := by simp [mul_comm]
        _ ≤ ∑ v ∈ cutFiber S f i, G.degree v :=
          Finset.sum_le_sum fun v hv => hrest v (fun heq => hnz (heq ▸ hv))
    have hpos : 1 ≤ (cutFiber S f i).card := Finset.card_pos.mpr (cutFiber_nonempty S f hsurj i)
    -- `c = 1 ⇒ 3 ≤ 0 + e`; `c = 2 ⇒ 6 ≤ 2 + e`; `c = 3 ⇒ 9 ≤ 6 + e`!
    rcases (by omega : (cutFiber S f i).card = 1 ∨ (cutFiber S f i).card = 2 ∨ (cutFiber S f i).card = 3) with h1 | h2' | h3
    · rw [h1] at hsum_deg hsum_lb; omega
    · rw [h2'] at hsum_deg hsum_lb; omega
    · rw [h3] at hsum_deg hsum_lb; omega
  -- Total edges from all fibers to `S` is `≤ ∑_{s ∈ S} deg(s)`:
  have hsum_eToS_le : ∑ i : Fin (S.card + 2), eToS i ≤ ∑ s ∈ S, G.degree s := by
    have h1 : ∀ i, eToS i = ∑ v ∈ cutFiber S f i, ∑ s ∈ S, if G.Adj v s then 1 else 0 := fun i => by
      dsimp only [eToS]; apply Finset.sum_congr rfl; intro v _
      rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext s; simp [SimpleGraph.mem_neighborFinset, and_comm]
    simp_rw [h1]
    have h2 : ∑ i : Fin (S.card + 2), ∑ v ∈ cutFiber S f i, ∑ s ∈ S, (if G.Adj v s then 1 else 0)
        = ∑ s ∈ S, ∑ i : Fin (S.card + 2), ∑ v ∈ cutFiber S f i, (if G.Adj v s then 1 else 0) := by
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_comm]
    rw [h2]; apply Finset.sum_le_sum; intro s _
    -- BiUnion of `cutFiber S f i` is `univ \ S`:
    have hdisj_fib : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (S.card + 2))) (fun i => cutFiber S f i) := by
      intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]
      intro v hvi hvj; exact hij ((Finset.mem_filter.mp hvi).2.2.symm.trans (Finset.mem_filter.mp hvj).2.2)
    rw [← Finset.sum_biUnion hdisj_fib, Finset.sum_boole, Nat.cast_id, ← G.card_neighborFinset_eq_degree]
    apply Finset.card_le_card; intro v hv
    exact (G.mem_neighborFinset s v).mpr (Finset.mem_filter.mp hv).2.symm
  -- Partition `Fin (S.card + 2)` into: `Z` (containing `z`, card ≤ 1), `Sm` (`z ∉ F_i, |F_i| ≤ 3`), `Bg` (`z ∉ F_i, |F_i| ≥ 4`):
  let Z : Finset (Fin (S.card + 2)) := Finset.univ.filter (fun i => z ∈ cutFiber S f i)
  let Sm : Finset (Fin (S.card + 2)) := Finset.univ.filter (fun i => z ∉ cutFiber S f i ∧ (cutFiber S f i).card ≤ 3)
  let Bg : Finset (Fin (S.card + 2)) := Finset.univ.filter (fun i => z ∉ cutFiber S f i ∧ 4 ≤ (cutFiber S f i).card)
  have hZ_le1 : Z.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj => by
    have hzi := (Finset.mem_filter.mp hi).2; have hzj := (Finset.mem_filter.mp hj).2
    exact (Finset.mem_filter.mp hzi).2.2.symm.trans (Finset.mem_filter.mp hzj).2.2
  have hpart_card : Z.card + Sm.card + Bg.card = S.card + 2 := by
    have h1 : Disjoint Z Sm := Finset.disjoint_left.mpr fun i hi hj => (Finset.mem_filter.mp hj).2.1 (Finset.mem_filter.mp hi).2
    have h2' : Disjoint (Z ∪ Sm) Bg := Finset.disjoint_left.mpr fun i hi hj => by
      rcases Finset.mem_union.mp hi with hZ | hSm
      · exact (Finset.mem_filter.mp hj).2.1 (Finset.mem_filter.mp hZ).2
      · have := (Finset.mem_filter.mp hSm).2.2; have := (Finset.mem_filter.mp hj).2.2; omega
    have huniv : (Z ∪ Sm) ∪ Bg = Finset.univ := by
      ext i; simp only [Z, Sm, Bg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_cases hz : z ∈ cutFiber S f i; exact Or.inl (Or.inl hz)
      by_cases h3 : (cutFiber S f i).card ≤ 3; exact Or.inl (Or.inr ⟨hz, h3⟩); exact Or.inr ⟨hz, by omega⟩
    have hc := congrArg Finset.card huniv
    rw [Finset.card_union_of_disjoint h2', Finset.card_union_of_disjoint h1, Finset.card_univ, Fintype.card_fin] at hc
    exact hc
  have hsum_e_lb : 2 * Z.card + 3 * Sm.card + 2 * Bg.card ≤ ∑ i : Fin (S.card + 2), eToS i := by
    have h1 : Disjoint Z Sm := Finset.disjoint_left.mpr fun i hi hj => (Finset.mem_filter.mp hj).2.1 (Finset.mem_filter.mp hi).2
    have h2' : Disjoint (Z ∪ Sm) Bg := Finset.disjoint_left.mpr fun i hi hj => by
      rcases Finset.mem_union.mp hi with hZ | hSm
      · exact (Finset.mem_filter.mp hj).2.1 (Finset.mem_filter.mp hZ).2
      · have := (Finset.mem_filter.mp hSm).2.2; have := (Finset.mem_filter.mp hj).2.2; omega
    have huniv : (Z ∪ Sm) ∪ Bg = Finset.univ := by
      ext i; simp only [Z, Sm, Bg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_cases hz : z ∈ cutFiber S f i; exact Or.inl (Or.inl hz)
      by_cases h3 : (cutFiber S f i).card ≤ 3; exact Or.inl (Or.inr ⟨hz, h3⟩); exact Or.inr ⟨hz, by omega⟩
    rw [← huniv, Finset.sum_union h2', Finset.sum_union h1]
    have hZlb : 2 * Z.card ≤ ∑ i ∈ Z, eToS i := by
      calc 2 * Z.card = ∑ _i ∈ Z, 2 := by simp [mul_comm]
        _ ≤ ∑ i ∈ Z, eToS i := Finset.sum_le_sum fun i _ => heToS_ge2 i
    have hSmlb : 3 * Sm.card ≤ ∑ i ∈ Sm, eToS i := by
      calc 3 * Sm.card = ∑ _i ∈ Sm, 3 := by simp [mul_comm]
        _ ≤ ∑ i ∈ Sm, eToS i := Finset.sum_le_sum fun i hi =>
          heToS_small_ge3 i (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hi).2.2
    have hBglb : 2 * Bg.card ≤ ∑ i ∈ Bg, eToS i := by
      calc 2 * Bg.card = ∑ _i ∈ Bg, 2 := by simp [mul_comm]
        _ ≤ ∑ i ∈ Bg, eToS i := Finset.sum_le_sum fun i _ => heToS_ge2 i
    omega
  have hsum_v_lb : Z.card + Sm.card + 4 * Bg.card ≤ ∑ i : Fin (S.card + 2), (cutFiber S f i).card := by
    have h1 : Disjoint Z Sm := Finset.disjoint_left.mpr fun i hi hj => (Finset.mem_filter.mp hj).2.1 (Finset.mem_filter.mp hi).2
    have h2' : Disjoint (Z ∪ Sm) Bg := Finset.disjoint_left.mpr fun i hi hj => by
      rcases Finset.mem_union.mp hi with hZ | hSm
      · exact (Finset.mem_filter.mp hj).2.1 (Finset.mem_filter.mp hZ).2
      · have := (Finset.mem_filter.mp hSm).2.2; have := (Finset.mem_filter.mp hj).2.2; omega
    have huniv : (Z ∪ Sm) ∪ Bg = Finset.univ := by
      ext i; simp only [Z, Sm, Bg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_cases hz : z ∈ cutFiber S f i; exact Or.inl (Or.inl hz)
      by_cases h3 : (cutFiber S f i).card ≤ 3; exact Or.inl (Or.inr ⟨hz, h3⟩); exact Or.inr ⟨hz, by omega⟩
    rw [← huniv, Finset.sum_union h2', Finset.sum_union h1]
    have hZlb : Z.card ≤ ∑ i ∈ Z, (cutFiber S f i).card := by
      calc Z.card = ∑ _i ∈ Z, 1 := by simp
        _ ≤ ∑ i ∈ Z, (cutFiber S f i).card := Finset.sum_le_sum fun i _ => Finset.card_pos.mpr (cutFiber_nonempty S f hsurj i)
    have hSmlb : Sm.card ≤ ∑ i ∈ Sm, (cutFiber S f i).card := by
      calc Sm.card = ∑ _i ∈ Sm, 1 := by simp
        _ ≤ ∑ i ∈ Sm, (cutFiber S f i).card := Finset.sum_le_sum fun i _ => Finset.card_pos.mpr (cutFiber_nonempty S f hsurj i)
    have hBglb : 4 * Bg.card ≤ ∑ i ∈ Bg, (cutFiber S f i).card := by
      calc 4 * Bg.card = ∑ _i ∈ Bg, 4 := by simp [mul_comm]
        _ ≤ ∑ i ∈ Bg, (cutFiber S f i).card := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2.2
    omega
  -- Now finish by pure arithmetic on `n = 13` vs `n ≤ 12`!
  by_cases hn13eq : Fintype.card V = 13
  · -- At `n = 13`, EVERY `s ∈ S` has `deg s ≤ 3`!
    have hsumS : ∑ s ∈ S, G.degree s ≤ 3 * S.card := by
      calc ∑ s ∈ S, G.degree s ≤ ∑ _s ∈ S, 3 := Finset.sum_le_sum fun s _ => by
            by_cases hsz : s = z; subst hsz; omega; rw [s3_13_all_deg3 G h2 z hrest hn13eq hLs s hsz]
        _ = 3 * S.card := by simp [mul_comm]
    omega
  · -- `n ∈ {11, 12}`! First check `z ∈ S` vs `z ∉ S`:
    by_cases hzS : z ∈ S
    · have hZ0 : Z.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro i hi; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hi).2).2.1 hzS
      have hsumS : ∑ s ∈ S, G.degree s ≤ 4 * S.card - 2 := by
        rw [← Finset.add_sum_erase _ _ hzS]
        have hrestS : ∑ s ∈ S.erase z, G.degree s ≤ ∑ _s ∈ S.erase z, 4 := Finset.sum_le_sum fun s _ => hmax4 s
        rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hzS] at hrestS; omega
      omega
    · have hsumS : ∑ s ∈ S, G.degree s ≤ 4 * S.card := by
        calc ∑ s ∈ S, G.degree s ≤ ∑ _s ∈ S, 4 := Finset.sum_le_sum fun s _ => hmax4 s
          _ = 4 * S.card := by simp [mul_comm]
      by_cases hS5 : S.card = 5
      · -- Only possible at `n = 12`, `Z.card = 1`, `Sm.card = 6`, `Bg.card = 0` (all 7 fibers singletons)!
        -- Then `z` is a singleton fiber, so its neighbor `a ∈ S` has `deg a = 3` (by `s3_12to13_deg_ab_eq_3`)!
        have hn12 : Fintype.card V = 12 := by omega
        have hBg0 : Bg.card = 0 := by omega
        have hZ1 : Z.card = 1 := by omega
        obtain ⟨iz, hiz⟩ := Finset.card_eq_one.mp hZ1
        have hiz_mem : iz ∈ Z := by rw [hiz]; exact Finset.mem_singleton_self iz
        have hz_in : z ∈ cutFiber S f iz := (Finset.mem_filter.mp hiz_mem).2
        have hFz1 : (cutFiber S f iz).card = 1 := by
          have hall1 : ∀ i, 1 ≤ (cutFiber S f i).card := fun i => Finset.card_pos.mpr (cutFiber_nonempty S f hsurj i)
          by_contra hne
          have hge2 : 2 ≤ (cutFiber S f iz).card := by have := hall1 iz; omega
          have hge8 : 8 ≤ ∑ i : Fin (S.card + 2), (cutFiber S f i).card := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iz)]
            have hrest' : ∑ i ∈ (Finset.univ : Finset (Fin (S.card + 2))).erase iz, 1 ≤
                ∑ i ∈ (Finset.univ : Finset (Fin (S.card + 2))).erase iz, (cutFiber S f i).card :=
              Finset.sum_le_sum fun i _ => hall1 i
            simp [Finset.card_erase_of_mem] at hrest'; omega
          omega
        obtain ⟨a, _, _, hza, _, _⟩ := z_nbrs_ab_s3 G h2 (by omega) z hdz
        have haS : a ∈ S := by
          rcases Finset.mem_union.mp ((hnbr_sub iz z hz_in) ((G.mem_neighborFinset z a).mpr hza)) with haF | haS
          · have : a = z := Finset.card_le_one.mp (by omega) a haF z hz_in
            exact absurd this.symm (G.ne_of_adj hza)
          · exact haS
        have hdega : G.degree a = 3 := s3_12to13_deg_ab_eq_3 G h2 z hrest (by omega) hLs hza
        have hsumS' : ∑ s ∈ S, G.degree s ≤ 4 * S.card - 1 := by
          rw [← Finset.add_sum_erase _ _ haS]
          have hrestS : ∑ s ∈ S.erase a, G.degree s ≤ ∑ _s ∈ S.erase a, 4 := Finset.sum_le_sum fun s _ => hmax4 s
          rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem haS] at hrestS; omega
        omega
      · omega

/-! ### Section 2: Shared Longest-Cycle Exclusions (`ℓ ≤ n - 2`, `ℓ ≤ 5`, `ℓ = 6`, `ℓ = 7`) -/

/-- Build `IsTraceable G` from an injective `h : Fin n → V` (`n = |V| ≥ 1`) with consecutive edges. -/
private lemma isTraceable_of_fin_path_s3 [Nontrivial V] (G : SimpleGraph V)
    {n : ℕ} (hn : n = Fintype.card V) (h : Fin n → V) (hinj : Function.Injective h)
    (hadj : ∀ t : Fin (n - 1), G.Adj (h ⟨t.1, by omega⟩) (h ⟨t.1 + 1, by omega⟩)) :
    IsTraceable G := by
  have hn1 : 1 ≤ n := by have := Fintype.one_lt_card (α := V); omega
  let P : PathVec G (n - 1) := {
    f := fun t => h ⟨t.1, by omega⟩
    inj := fun t₁ t₂ heq => Fin.ext (by have := congrArg Fin.val (hinj heq); dsimp at this; omega)
    adj := fun t => hadj t
  }
  exact ⟨P.f 0, P.f (Fin.last (n - 1)), PathVec.toWalkAux (n - 1) P.f P.adj,
    P.isHamiltonian_of_card_eq (by omega)⟩

/-- If `G` is connected and not traceable, any cycle `C` of `G` has length `ℓ ≤ n - 2`. -/
private lemma longest_cycle_le_n_sub_2 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hnotT : ¬ IsTraceable G) {ℓ : ℕ} (C : CycleVec G ℓ) :
    ℓ + 2 ≤ Fintype.card V := by
  have hℓ_le : ℓ ≤ Fintype.card V := by
    have := Finset.card_le_card (Finset.subset_univ C.verts)
    rwa [C.card_verts, Finset.card_univ] at this
  have hℓ_pos : 0 < ℓ := by have := C.hm; omega
  have hshift_inj : ∀ (i₀ : Fin ℓ) (j₁ j₂ : Fin ℓ),
      shiftFwd hℓ_pos i₀ j₁.1 = shiftFwd hℓ_pos i₀ j₂.1 → j₁ = j₂ := by
    intro i₀ j₁ j₂ heq
    have hv := congrArg Fin.val heq; dsimp [shiftFwd] at hv
    have h1 := i₀.2; have h2 := j₁.2; have h3 := j₂.2
    apply Fin.ext
    by_cases c1 : i₀.1 + j₁.1 < ℓ <;> by_cases c2 : i₀.1 + j₂.1 < ℓ
    · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hv; omega
    · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt c2] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hshift_next : ∀ (i₀ : Fin ℓ) (j : ℕ), j + 1 < ℓ →
      nextIdx (shiftFwd hℓ_pos i₀ j) = shiftFwd hℓ_pos i₀ (j + 1) := by
    intro i₀ j _; apply Fin.ext; dsimp [nextIdx, shiftFwd]; rw [Nat.mod_add_mod, add_assoc]
  by_contra hgt
  rcases (by omega : ℓ = Fintype.card V ∨ ℓ + 1 = Fintype.card V) with hEq | hEq1
  · exact hnotT (isTraceable_of_fin_path_s3 G hEq C.f C.inj fun t => by
      have hnxt : (⟨t.1 + 1, by omega⟩ : Fin ℓ) = nextIdx ⟨t.1, by omega⟩ := by
        apply Fin.ext; dsimp [nextIdx]; rw [Nat.mod_eq_of_lt (by omega)]
      rw [hnxt]; exact C.adj _)
  · -- `|V \ C.verts| = 1`: unique missing vertex `x` has a neighbor `C.f i₀` on `C`!
    have hR1 : (Finset.univ \ C.verts).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, C.card_verts]; omega
    obtain ⟨x, hxEq⟩ := Finset.card_eq_one.mp hR1
    have hxC : x ∉ C.verts := (Finset.mem_sdiff.mp (hxEq ▸ Finset.mem_singleton_self x)).2
    have hall : ∀ y : V, y ≠ x → y ∈ C.verts := fun y hyx => by
      by_contra hyC
      have hyR : y ∈ Finset.univ \ C.verts := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyC⟩
      exact hyx (Finset.mem_singleton.mp (hxEq ▸ hyR))
    have hdeg_pos : 0 < G.degree x := degree_pos_of_connected G hConn x
    rw [← G.card_neighborFinset_eq_degree] at hdeg_pos
    obtain ⟨w, hwN⟩ := Finset.card_pos.mp hdeg_pos
    have hxw : G.Adj x w := (G.mem_neighborFinset x w).mp hwN
    have hwC : w ∈ C.verts := hall w (G.ne_of_adj hxw).symm
    rw [CycleVec.mem_verts] at hwC; obtain ⟨i₀, hi₀⟩ := hwC
    let h : Fin (ℓ + 1) → V := fun t => if ht : t.1 = 0 then x else C.f (shiftFwd hℓ_pos i₀ (t.1 - 1))
    apply hnotT
    refine isTraceable_of_fin_path_s3 G hEq1 h (fun t₁ t₂ heq => ?_) (fun t => ?_)
    · dsimp only [h] at heq
      by_cases h1 : t₁.1 = 0 <;> by_cases h2 : t₂.1 = 0
      · exact Fin.ext (by omega)
      · rw [dif_pos h1, dif_neg h2] at heq; exact absurd (heq ▸ (CycleVec.mem_verts (C := C)).mpr ⟨_, rfl⟩) hxC
      · rw [dif_neg h1, dif_pos h2] at heq; exact absurd (heq.symm ▸ (CycleVec.mem_verts (C := C)).mpr ⟨_, rfl⟩) hxC
      · rw [dif_neg h1, dif_neg h2] at heq
        have := congrArg Fin.val (hshift_inj i₀ ⟨t₁.1 - 1, by omega⟩ ⟨t₂.1 - 1, by omega⟩ (C.inj heq))
        dsimp at this; exact Fin.ext (by omega)
    · dsimp only [h]
      by_cases ht0 : t.1 = 0
      · rw [dif_pos ht0, dif_neg (by omega)]
        have h0 : shiftFwd hℓ_pos i₀ (t.1 + 1 - 1) = i₀ := by
          apply Fin.ext; dsimp [shiftFwd]; simp only [ht0, Nat.add_zero]; exact Nat.mod_eq_of_lt i₀.2
        rw [h0, hi₀]; exact hxw
      · rw [dif_neg ht0, dif_neg (by omega)]
        set j := t.1 - 1
        rw [show t.1 + 1 - 1 = j + 1 by omega, ← hshift_next i₀ j (by omega)]
        exact C.adj _

omit [Fintype V] [DecidableEq V] in
/-- Helper: build `CycleVec G k` from a list of `k ≥ 3` pairwise distinct vertices with cyclic edges. -/
private lemma exists_cycle_of_list (G : SimpleGraph V) (L : List V) (h3 : 3 ≤ L.length)
    (hnodup : L.Nodup)
    (hadj : ∀ i : Fin L.length, G.Adj (L.get i) (L.get (nextIdx i))) :
    Nonempty (CycleVec G L.length) :=
  ⟨{ hm := h3
     f := fun i => L.get i
     inj := fun _ _ hij => (List.Nodup.get_inj_iff hnodup).mp hij
     adj := fun i => hadj i }⟩

/-- Helper: on a cycle C of length ℓ, an independent set A ⊆ Fin ℓ (no consecutive mod ℓ) has 2 * |A| ≤ ℓ. -/
private lemma card_indep_on_cycle_le {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (A : Finset (Fin ℓ))
    (hind : ∀ i ∈ A, ∀ j ∈ A, nextIdx i ≠ j) : 2 * A.card ≤ ℓ := by
  let B : Finset (Fin ℓ) := A.image nextIdx
  have hnext_inj : Function.Injective (nextIdx (ℓ := ℓ)) := fun i j hij => by
    have := congrArg (prevIdx (ℓ := ℓ)) hij
    rwa [prevIdx_nextIdx (by omega), prevIdx_nextIdx (by omega)] at this
  have hBcard : B.card = A.card := Finset.card_image_of_injective A hnext_inj
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun j hjA hjB => by
    obtain ⟨i, hiA, hij⟩ := Finset.mem_image.mp hjB
    exact hind i hiA j hjA hij
  have hle := Finset.card_le_card (Finset.subset_univ (A ∪ B))
  rw [Finset.card_union_of_disjoint hdisj, hBcard, Finset.card_univ, Fintype.card_fin] at hle; omega

/-- Helper: for x ∉ C.verts with ALL neighbors of x in C.verts, A = {i : Fin ℓ | G.Adj x (C.f i)}
    has |A| = G.degree x and no two consecutive indices on C (when C is a longest cycle). -/
private lemma indep_nbrs_on_longest_cycle {G : SimpleGraph V} [DecidableRel G.Adj]
    {ℓ : ℕ} (C : CycleVec G ℓ) (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec G ℓ'))
    {x : V} (hxC : x ∉ C.verts) (hNsub : ∀ y, G.Adj x y → y ∈ C.verts) :
    let A : Finset (Fin ℓ) := Finset.univ.filter (fun i => G.Adj x (C.f i))
    A.card = G.degree x ∧ ∀ i ∈ A, ∀ j ∈ A, nextIdx i ≠ j := by
  intro A
  refine ⟨?_, ?_⟩
  · have hbij : A.image C.f = G.neighborFinset x := by
      ext y; simp only [Finset.mem_image, A, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨i, hxi, rfl⟩; exact hxi
      · intro hxy
        have hyC := hNsub y hxy
        rw [CycleVec.mem_verts] at hyC; obtain ⟨i, hi⟩ := hyC
        exact ⟨i, hi.symm ▸ hxy, hi⟩
    rw [← G.card_neighborFinset_eq_degree, ← hbij, Finset.card_image_of_injective A C.inj]
  · intro i hi j hj hnxt
    have hxi : G.Adj x (C.f i) := (Finset.mem_filter.mp hi).2
    have hxj : G.Adj x (C.f j) := (Finset.mem_filter.mp hj).2
    have hℓ := C.hm
    have hne : i ≠ j := by
      intro heq; rw [heq] at hnxt
      have hv := congrArg Fin.val hnxt; dsimp [nextIdx] at hv
      by_cases hlt : j.1 + 1 < ℓ
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · rw [show j.1 + 1 = ℓ by omega, Nat.mod_self] at hv; omega
    have hdist := longest_cycle_same_out_dist_ge2 C hmax hxC hne hxi hxj
    have h1 : cycDistU ℓ i.1 j.1 = 1 := by
      have hv := congrArg Fin.val hnxt; dsimp [nextIdx] at hv
      have hi_lt := i.2; have hj_lt := j.2
      dsimp [cycDistU]
      by_cases hlt : i.1 + 1 < ℓ
      · rw [Nat.mod_eq_of_lt hlt] at hv
        have hj_eq : j.1 = i.1 + 1 := hv.symm
        rw [hj_eq]
        have h1' : (i.1 + ℓ - (i.1 + 1)) % ℓ = ℓ - 1 := by
          rw [show i.1 + ℓ - (i.1 + 1) = ℓ - 1 by omega, Nat.mod_eq_of_lt (by omega)]
        have h2' : (i.1 + 1 + ℓ - i.1) % ℓ = 1 := by
          rw [show i.1 + 1 + ℓ - i.1 = 1 + ℓ by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1', h2']; omega
      · rw [show i.1 + 1 = ℓ by omega, Nat.mod_self] at hv
        have hj0 : j.1 = 0 := hv.symm; have hi1 : i.1 = ℓ - 1 := by omega
        rw [hj0, hi1]
        have h1' : (ℓ - 1 + ℓ - 0) % ℓ = ℓ - 1 := by
          rw [show ℓ - 1 + ℓ - 0 = (ℓ - 1) + ℓ by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h2' : (0 + ℓ - (ℓ - 1)) % ℓ = 1 := by
          rw [show 0 + ℓ - (ℓ - 1) = 1 by omega, Nat.mod_eq_of_lt (by omega)]
        rw [h1', h2']; omega
    omega

/-- Helper: edge_dist_ge3 for general graphs (given i ≠ j). -/
private lemma longest_cycle_edge_dist_ge3_s3 {G : SimpleGraph V} {ℓ : ℕ} (C : CycleVec G ℓ)
    (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec G ℓ'))
    {u v : V} (hu : u ∉ C.verts) (hv : v ∉ C.verts) (huv : G.Adj u v)
    {i j : Fin ℓ} (hij : i ≠ j) (h1 : G.Adj u (C.f i)) (h2 : G.Adj v (C.f j)) :
    3 ≤ cycDistU ℓ i.1 j.1 := by
  let P : PathVec G 1 := {
    f := fun t => if t.1 = 0 then u else v
    inj := fun a b hab => Fin.ext (by
      dsimp only at hab
      by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
      · omega
      · rw [if_pos ha, if_neg hb] at hab; exact absurd hab huv.ne
      · rw [if_neg ha, if_pos hb] at hab; exact absurd hab.symm huv.ne
      · omega)
    adj := fun t => by
      have ht0 : (t.castSucc).1 = 0 := by simp
      have ht1 : (t.succ).1 ≠ 0 := by simp
      rw [if_pos ht0, if_neg ht1]; exact huv
  }
  have hP_out : ∀ t : Fin 2, P.f t ∉ C.verts := fun t => by dsimp [P]; split_ifs <;> assumption
  exact longest_cycle_path_dist_ge C hmax P hP_out i j hij (by simpa [P] using h1) (by simpa [P, Fin.last] using h2)

omit [Fintype V] [DecidableEq V] in
/-- Small `ReachIn` combinators. -/
private lemma rIn_refl_s3 {G : SimpleGraph V} {S : Finset V} {u : V} (hu : u ∈ S) : ReachIn G S u u :=
  ⟨Walk.nil, fun x hx => by simp at hx; exact hx ▸ hu⟩

omit [Fintype V] [DecidableEq V] in
private lemma rIn_step_s3 {G : SimpleGraph V} {S : Finset V} {u v : V} (hu : u ∈ S) (hv : v ∈ S)
    (huv : G.Adj u v) : ReachIn G S u v :=
  ⟨Walk.cons huv Walk.nil, fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption⟩

omit [Fintype V] [DecidableEq V] in
private lemma rIn_symm_s3 {G : SimpleGraph V} {S : Finset V} {u v : V} (h : ReachIn G S u v) :
    ReachIn G S v u := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w.reverse, fun x hx => hw x (by rwa [Walk.support_reverse, List.mem_reverse] at hx)⟩

omit [Fintype V] [DecidableEq V] in
private lemma rIn_trans_s3 {G : SimpleGraph V} {S : Finset V} {u v w : V}
    (h1 : ReachIn G S u v) (h2 : ReachIn G S v w) : ReachIn G S u w := by
  obtain ⟨p, hp⟩ := h1; obtain ⟨q, hq⟩ := h2
  refine ⟨p.append q, fun x hx => ?_⟩
  rw [Walk.support_append] at hx
  rcases List.mem_append.mp hx with h | h
  · exact hp x h
  · exact hq x (List.mem_of_mem_tail h)

/-- Helper: if `K` is a component of `R = V \ C` with `|K| ≥ 2`, there exist two distinct `a ≠ b ∈ K`
    attaching to two distinct cycle vertices `C.f i ≠ C.f j`. -/
private lemma exists_two_diff_attach_of_K_ge2 (G : SimpleGraph V) [DecidableRel G.Adj]
    (h2 : IsTwoConnected G) {ℓ : ℕ} (C : CycleVec G ℓ)
    {x : V} (hxR : x ∈ Finset.univ \ C.verts)
    (hK2 : 2 ≤ ((Finset.univ \ C.verts).filter (fun w => ReachIn G (Finset.univ \ C.verts) x w)).card) :
    let K := (Finset.univ \ C.verts).filter (fun w => ReachIn G (Finset.univ \ C.verts) x w)
    ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ ∃ i j : Fin ℓ, i ≠ j ∧ G.Adj a (C.f i) ∧ G.Adj b (C.f j) := by
  let R := Finset.univ \ C.verts
  let K := R.filter (fun w => ReachIn G R x w)
  have hA2 := twoConn_attach_card_ge_two h2 C hxR hK2
  have h1lt : 1 < (K.filter (fun w => ∃ c ∈ C.verts, G.Adj w c)).card := Nat.lt_of_lt_of_le (by decide) hA2
  obtain ⟨u, huA, v, hvA, huv⟩ := Finset.one_lt_card.mp h1lt
  obtain ⟨huK, c1, hc1C, huc1⟩ := Finset.mem_filter.mp huA
  obtain ⟨hvK, c2, hc2C, hvc2⟩ := Finset.mem_filter.mp hvA
  rw [CycleVec.mem_verts] at hc1C hc2C
  obtain ⟨i1, rfl⟩ := hc1C; obtain ⟨i2, rfl⟩ := hc2C
  by_cases hi12 : i1 ≠ i2
  · exact ⟨u, huK, v, hvK, huv, i1, i2, hi12, huc1, hvc2⟩
  · push Not at hi12; subst hi12
    have hℓ := C.hm
    have hne_i : nextIdx i1 ≠ i1 := by
      intro h; have hv := congrArg Fin.val h; dsimp [nextIdx] at hv
      by_cases hlt : i1.1 + 1 < ℓ
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · rw [show i1.1 + 1 = ℓ by omega, Nat.mod_self] at hv; omega
    have hu_ne : u ≠ C.f i1 := fun h =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp huK).1).2 (h ▸ (CycleVec.mem_verts (C := C)).mpr ⟨i1, rfl⟩)
    have hco_ne : C.f (nextIdx i1) ≠ C.f i1 := fun h => hne_i (C.inj h)
    obtain ⟨p, hp⟩ := (h2.2 (C.f i1)).2 u (Finset.mem_erase.mpr ⟨hu_ne, Finset.mem_univ u⟩)
      (C.f (nextIdx i1)) (Finset.mem_erase.mpr ⟨hco_ne, Finset.mem_univ _⟩)
    have hexit : ∀ {a0 b0 : V} (q : G.Walk a0 b0), (∀ t ∈ q.support, t ≠ C.f i1) →
        a0 ∈ K → b0 ∈ C.verts → ∃ a ∈ K, ∃ j : Fin ℓ, j ≠ i1 ∧ G.Adj a (C.f j) := by
      intro a0 b0 q; induction q with
      | nil => intro _ ha hb; exact absurd hb (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).2
      | @cons a0 c0 b0 hac rest ih =>
        intro hq ha hb
        have hc_ne : c0 ≠ C.f i1 := hq c0 (List.mem_cons_of_mem a0 (Walk.start_mem_support rest))
        by_cases hcC : c0 ∈ C.verts
        · rw [CycleVec.mem_verts] at hcC; obtain ⟨j, rfl⟩ := hcC
          exact ⟨a0, ha, j, fun h => hc_ne (h ▸ rfl), hac⟩
        · have hcR : c0 ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ c0, hcC⟩
          have hcK : c0 ∈ K := Finset.mem_filter.mpr ⟨hcR,
            rIn_trans_s3 (Finset.mem_filter.mp ha).2 (rIn_step_s3 (Finset.mem_filter.mp ha).1 hcR hac)⟩
          exact ih (fun t ht => hq t (List.mem_cons_of_mem a0 ht)) hcK hb
    obtain ⟨a, haK, j, hji1, haj⟩ := hexit p (fun t ht => (Finset.mem_erase.mp (hp t ht)).1) huK
      ((CycleVec.mem_verts (C := C)).mpr ⟨_, rfl⟩)
    by_cases hau : a = u
    · exact ⟨a, haK, v, hvK, hau ▸ huv, j, i1, hji1, haj, hvc2⟩
    · exact ⟨a, haK, u, huK, hau, j, i1, hji1, haj, huc1⟩

/-- **Shared Exclusion: `ℓ ≤ 5` is impossible** for `11 ≤ n ≤ 13, Ls G < 6`. -/
private lemma longest_cycle_not_le_5_s3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (h2 : IsTwoConnected G) (z : V)
    (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hn11 : 11 ≤ Fintype.card V)
    {ℓ : ℕ} (C : CycleVec G ℓ) (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec G ℓ'))
    (hℓ5 : ℓ ≤ 5) : False := by
  let R := Finset.univ \ C.verts
  have hR6 : 6 ≤ R.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, C.card_verts]; omega
  have hR_indep : ∀ x ∈ R, ∀ y ∈ R, ¬ G.Adj x y := by
    intro x hxR y hyR hxy
    let K := R.filter (fun w => ReachIn G R x w)
    have hxK : x ∈ K := Finset.mem_filter.mpr ⟨hxR, rIn_refl_s3 hxR⟩
    have hyK : y ∈ K := Finset.mem_filter.mpr ⟨hyR, rIn_step_s3 hxR hyR hxy⟩
    have hK2 : 2 ≤ K.card :=
      (Finset.card_pair hxy.ne).symm.trans_le (Finset.card_le_card fun w hw => by
        rcases Finset.mem_insert.mp hw with rfl | hw'; exact hxK; rw [Finset.mem_singleton.mp hw']; exact hyK)
    obtain ⟨a, haK, b, hbK, hab, i, j, hij, hai, hbj⟩ := exists_two_diff_attach_of_K_ge2 G h2 C hxR hK2
    have hrab : ReachIn G R a b :=
      rIn_trans_s3 (rIn_symm_s3 (Finset.mem_filter.mp haK).2) (Finset.mem_filter.mp hbK).2
    obtain ⟨w, hw⟩ := hrab
    let q := w.toPath
    have hq_len : 1 ≤ q.1.length := by
      cases hq : q.1 with
      | nil => exact absurd rfl hab
      | cons _ _ => simp
    have hq_out : ∀ t ∈ q.1.support, t ∉ C.verts := fun t ht =>
      (Finset.mem_sdiff.mp (hw t (Walk.support_toPath_subset_support w ht))).2
    let P : PathVec G q.1.length := {
      f := fun k => q.1.getVert k.1
      inj := fun k1 k2 heq => Fin.ext (q.2.getVert_injOn (Fin.is_le k1) (Fin.is_le k2) heq)
      adj := fun k => q.1.adj_getVert_succ k.isLt
    }
    have hP0 : P.f 0 = a := q.1.getVert_zero
    have hPl : P.f (Fin.last q.1.length) = b := q.1.getVert_length
    have hPout : ∀ k : Fin (q.1.length + 1), P.f k ∉ C.verts := fun k => hq_out _ (Walk.getVert_mem_support q.1 k.1)
    have hdist := longest_cycle_path_dist_ge C hmax P hPout i j hij (hP0.symm ▸ hai) (hPl.symm ▸ hbj)
    have hhalf := two_mul_cycDist_le i.2 j.2
    omega
  obtain ⟨x, hxR, hxz⟩ : ∃ x ∈ R, x ≠ z := by
    have hne : (R.erase z).Nonempty := Finset.card_pos.mp (by have := Finset.pred_card_le_card_erase (s := R) (a := z); omega)
    obtain ⟨x, hx⟩ := hne; exact ⟨x, (Finset.mem_erase.mp hx).2, (Finset.mem_erase.mp hx).1⟩
  have hNsub : ∀ y, G.Adj x y → y ∈ C.verts := fun y hxy => by
    by_contra hyC; exact hR_indep x hxR y (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyC⟩) hxy
  obtain ⟨hAc, hAind⟩ := indep_nbrs_on_longest_cycle C hmax (Finset.mem_sdiff.mp hxR).2 hNsub
  have hle := card_indep_on_cycle_le C.hm _ hAind
  have h3 := hrest x hxz
  omega

/-! ### Section 3: Complete Closure of `n = 13` (`delZ_s3_n13_twoConn`) -/

/-- Helper: build `IsTraceable G` from a list `L` of length `Fintype.card V` that is `Nodup` and consecutive-adjacent. -/
private lemma isTraceable_of_list_s3 [Nontrivial V] (G : SimpleGraph V) (L : List V)
    (hlen : L.length = Fintype.card V) (hnodup : L.Nodup)
    (hadj : ∀ i : Fin (L.length - 1), G.Adj (L.get ⟨i.1, by omega⟩) (L.get ⟨i.1 + 1, by omega⟩)) :
    IsTraceable G :=
  isTraceable_of_fin_path_s3 G hlen (fun i => L.get i)
    (fun _ _ hij => (List.Nodup.get_inj_iff hnodup).mp hij) hadj

omit [Fintype V] in
/-- Helper: build a `PathVec G 4` spanning a `5`-vertex Finset `S`. -/
private lemma mkPathVec4_of_5 {G : SimpleGraph V} {S : Finset V} (hS5 : S.card = 5)
    (a0 a1 a2 a3 a4 : V)
    (hnd : [a0, a1, a2, a3, a4].Nodup)
    (hsub : a0 ∈ S ∧ a1 ∈ S ∧ a2 ∈ S ∧ a3 ∈ S ∧ a4 ∈ S)
    (h01 : G.Adj a0 a1) (h12 : G.Adj a1 a2) (h23 : G.Adj a2 a3) (h34 : G.Adj a3 a4) :
    ∃ P : PathVec G 4, (∀ v, (∃ i, P.f i = v) ↔ v ∈ S) ∧ P.f 0 = a0 ∧ P.f (Fin.last 4) = a4 := by
  let L : List V := [a0, a1, a2, a3, a4]
  let P : PathVec G 4 := {
    f := fun i => L.get ⟨i.1, by simp [L]⟩
    inj := fun i j hij => Fin.ext (by
      have := (List.Nodup.get_inj_iff hnd).mp hij
      exact congrArg Fin.val this)
    adj := fun i => by fin_cases i <;> simpa [L] using ‹_›
  }
  have htoF : Finset.univ.image P.f = S := Finset.eq_of_subset_of_card_le
    (fun v hv => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      fin_cases i <;> simp [P, L, hsub])
    (by rw [Finset.card_image_of_injective _ P.inj, Finset.card_univ, Fintype.card_fin, hS5])
  refine ⟨P, fun v => ?_, rfl, rfl⟩
  rw [← htoF, Finset.mem_image]; simp

omit [Fintype V] in
/-- Helper: build a `PathVec G 5` spanning a `6`-vertex Finset `S`. -/
private lemma mkPathVec5_of_6 {G : SimpleGraph V} {S : Finset V} (hS6 : S.card = 6)
    (a0 a1 a2 a3 a4 a5 : V)
    (hnd : [a0, a1, a2, a3, a4, a5].Nodup)
    (hsub : a0 ∈ S ∧ a1 ∈ S ∧ a2 ∈ S ∧ a3 ∈ S ∧ a4 ∈ S ∧ a5 ∈ S)
    (h01 : G.Adj a0 a1) (h12 : G.Adj a1 a2) (h23 : G.Adj a2 a3) (h34 : G.Adj a3 a4) (h45 : G.Adj a4 a5) :
    ∃ P : PathVec G 5, (∀ v, (∃ i, P.f i = v) ↔ v ∈ S) ∧ P.f 0 = a0 ∧ P.f (Fin.last 5) = a5 := by
  let L : List V := [a0, a1, a2, a3, a4, a5]
  let P : PathVec G 5 := {
    f := fun i => L.get ⟨i.1, by simp [L]⟩
    inj := fun i j hij => Fin.ext (by
      have := (List.Nodup.get_inj_iff hnd).mp hij
      exact congrArg Fin.val this)
    adj := fun i => by fin_cases i <;> simpa [L] using ‹_›
  }
  have htoF : Finset.univ.image P.f = S := Finset.eq_of_subset_of_card_le
    (fun v hv => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      fin_cases i <;> simp [P, L, hsub])
    (by rw [Finset.card_image_of_injective _ P.inj, Finset.card_univ, Fintype.card_fin, hS6])
  refine ⟨P, fun v => ?_, rfl, rfl⟩
  rw [← htoF, Finset.mem_image]; simp

omit [Fintype V] in
/-- Helper: prepend `v ∉ S5` (`v ~ P.f 0`) to a `PathVec G 4` spanning `S5 = S.erase v` to get a `PathVec G 5` spanning `S`. -/
private lemma prepend_pathVec4_s3 {G : SimpleGraph V} {S : Finset V} {v : V} (hvS : v ∈ S)
    (P : PathVec G 4) (hPmem : ∀ w, (∃ i, P.f i = w) ↔ w ∈ S.erase v)
    (hvx : G.Adj v (P.f 0)) :
    ∃ Q : PathVec G 5, (∀ w, (∃ i, Q.f i = w) ↔ w ∈ S) ∧ Q.f 0 = v ∧ Q.f (Fin.last 5) = P.f (Fin.last 4) := by
  have hv_not : ∀ i : Fin 5, P.f i ≠ v := fun i h => (Finset.mem_erase.mp ((hPmem v).mp ⟨i, h⟩)).1 rfl
  let Q : PathVec G 5 := {
    f := fun i => if hi : i.1 = 0 then v else P.f ⟨i.1 - 1, by omega⟩
    inj := fun i j hij => by
      dsimp only at hij
      by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
      · exact Fin.ext (by omega)
      · rw [dif_pos hi, dif_neg hj] at hij; exact absurd hij.symm (hv_not _)
      · rw [dif_neg hi, dif_pos hj] at hij; exact absurd hij (hv_not _)
      · rw [dif_neg hi, dif_neg hj] at hij
        have := congrArg Fin.val (P.inj hij); dsimp at this; exact Fin.ext (by omega)
    adj := fun i => by
      by_cases hi : i.1 = 0
      · rw [dif_pos (by simp [hi]), dif_neg (by simp [hi])]
        have h0 : (⟨(i.succ).1 - 1, by omega⟩ : Fin 5) = 0 := Fin.ext (by simp [hi])
        rw [h0]; exact hvx
      · rw [dif_neg (by simp [hi]), dif_neg (by simp)]
        have h1 : (⟨(i.castSucc).1 - 1, by omega⟩ : Fin 5) = (⟨i.1 - 1, by omega⟩ : Fin 4).castSucc := Fin.ext (by simp)
        have h2 : (⟨(i.succ).1 - 1, by omega⟩ : Fin 5) = (⟨i.1 - 1, by omega⟩ : Fin 4).succ := Fin.ext (by simp; omega)
        rw [h1, h2]; exact P.adj ⟨i.1 - 1, by omega⟩
  }
  refine ⟨Q, fun w => ?_, by simp [Q], by simp [Q, Fin.last]⟩
  constructor
  · rintro ⟨i, rfl⟩
    dsimp [Q]; split_ifs with hi
    · exact hvS
    · exact (Finset.mem_erase.mp ((hPmem _).mp ⟨_, rfl⟩)).2
  · intro hwS
    by_cases hwv : w = v
    · exact ⟨0, by simp [Q, hwv]⟩
    · obtain ⟨j, rfl⟩ := (hPmem w).mpr (Finset.mem_erase.mpr ⟨hwv, hwS⟩)
      exact ⟨⟨j.1 + 1, by omega⟩, by simp [Q]⟩

omit [Fintype V] [DecidableEq V] in
/-- Helper: reverse a `PathVec G k`, preserving membership and swapping endpoints. -/
private lemma rev_pathVec_mem {G : SimpleGraph V} {k : ℕ} {S : Finset V}
    (P : PathVec G k) (hPmem : ∀ w, (∃ i, P.f i = w) ↔ w ∈ S) :
    ∃ Q : PathVec G k, (∀ w, (∃ i, Q.f i = w) ↔ w ∈ S) ∧ Q.f 0 = P.f (Fin.last k) ∧ Q.f (Fin.last k) = P.f 0 := by
  let Q : PathVec G k := {
    f := fun i => P.f ⟨k - i.1, by omega⟩
    inj := fun i j hij => Fin.ext (by have := congrArg Fin.val (P.inj hij); dsimp at this; omega)
    adj := fun i => by
      have h1 : (⟨k - (i.castSucc).1, by omega⟩ : Fin (k + 1)) = (⟨k - 1 - i.1, by omega⟩ : Fin k).succ :=
        Fin.ext (by simp; omega)
      have h2 : (⟨k - (i.succ).1, by omega⟩ : Fin (k + 1)) = (⟨k - 1 - i.1, by omega⟩ : Fin k).castSucc :=
        Fin.ext (by simp; omega)
      rw [h1, h2]; exact (P.adj ⟨k - 1 - i.1, by omega⟩).symm
  }
  refine ⟨Q, fun w => ?_, by simp [Q, Fin.last], by dsimp [Q, Fin.last]; congr 1; apply Fin.ext; simp⟩
  rw [← hPmem w]; constructor
  · rintro ⟨i, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨i, rfl⟩; refine ⟨⟨k - i.1, by omega⟩, ?_⟩; dsimp [Q]; congr 1; apply Fin.ext; dsimp; omega

/-- `H₄` (`K₄ - e`) Hamiltonian path: on a `4`-vertex Finset `S` where `s ≠ t ∈ S`,
    and the other 2 vertices have `deg_S = 3`, there exist `x, y ∈ S` making `s - x - y - t` a Ham path of `S`. -/
private lemma hamPath_S4_s3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (hS4 : S.card = 4) {s t : V} (hs : s ∈ S) (ht : t ∈ S) (hst : s ≠ t)
    (hdeg : ∀ v ∈ S, v ≠ s → v ≠ t → (G.neighborFinset v ∩ S).card = 3) :
    ∃ x y : V, x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ x ≠ s ∧ x ≠ t ∧ y ≠ s ∧ y ≠ t ∧
      G.Adj s x ∧ G.Adj x y ∧ G.Adj y t := by
  have h2 : ((S.erase s).erase t).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hst.symm, ht⟩), Finset.card_erase_of_mem hs, hS4]
  obtain ⟨x, y, hxy, hEq⟩ := Finset.card_eq_two.mp h2
  have hx_mem : x ∈ (S.erase s).erase t := by rw [hEq]; simp
  have hy_mem : y ∈ (S.erase s).erase t := by rw [hEq]; simp
  have hxt : x ≠ t := (Finset.mem_erase.mp hx_mem).1
  have hxs : x ≠ s := (Finset.mem_erase.mp (Finset.mem_erase.mp hx_mem).2).1
  have hxS : x ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hx_mem).2).2
  have hyt : y ≠ t := (Finset.mem_erase.mp hy_mem).1
  have hys : y ≠ s := (Finset.mem_erase.mp (Finset.mem_erase.mp hy_mem).2).1
  have hyS : y ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hy_mem).2).2
  have hNx : G.neighborFinset x ∩ S = S.erase x :=
    Finset.eq_of_subset_of_card_le
      (fun w hw => Finset.mem_erase.mpr ⟨((G.mem_neighborFinset x w).mp (Finset.mem_inter.mp hw).1).ne.symm, (Finset.mem_inter.mp hw).2⟩)
      (by rw [Finset.card_erase_of_mem hxS, hS4, hdeg x hxS hxs hxt])
  have hNy : G.neighborFinset y ∩ S = S.erase y :=
    Finset.eq_of_subset_of_card_le
      (fun w hw => Finset.mem_erase.mpr ⟨((G.mem_neighborFinset y w).mp (Finset.mem_inter.mp hw).1).ne.symm, (Finset.mem_inter.mp hw).2⟩)
      (by rw [Finset.card_erase_of_mem hyS, hS4, hdeg y hyS hys hyt])
  have hsx : G.Adj s x := ((G.mem_neighborFinset x s).mp (Finset.mem_inter.mp (by rw [hNx]; exact Finset.mem_erase.mpr ⟨hxs.symm, hs⟩)).1).symm
  have hxy' : G.Adj x y := (G.mem_neighborFinset x y).mp (Finset.mem_inter.mp (by rw [hNx]; exact Finset.mem_erase.mpr ⟨hxy.symm, hyS⟩)).1
  have hyt' : G.Adj y t := (G.mem_neighborFinset y t).mp (Finset.mem_inter.mp (by rw [hNy]; exact Finset.mem_erase.mpr ⟨hyt.symm, ht⟩)).1
  exact ⟨x, y, hxS, hyS, hxy, hxs, hxt, hys, hyt, hsx, hxy', hyt'⟩

/-- `H₅` Hamiltonian path: on a `5`-vertex Finset `S` with 3 distinct vertices `d, f₁, f₂ ∈ S` of `deg_S = 2`
    and 2 remaining vertices of `deg_S = 3`, there is a `PathVec G 4` spanning `S` from `d` to `{f₁, f₂}`. -/
private lemma hamPath_S5_s3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (hS5 : S.card = 5) {d f₁ f₂ : V}
    (hd : d ∈ S) (hf₁ : f₁ ∈ S) (hf₂ : f₂ ∈ S) (hdf₁ : d ≠ f₁) (hdf₂ : d ≠ f₂) (hf₁₂ : f₁ ≠ f₂)
    (hdeg2 : (G.neighborFinset d ∩ S).card = 2 ∧ (G.neighborFinset f₁ ∩ S).card = 2 ∧ (G.neighborFinset f₂ ∩ S).card = 2)
    (hdeg3 : ∀ v ∈ S, v ≠ d → v ≠ f₁ → v ≠ f₂ → (G.neighborFinset v ∩ S).card = 3) :
    ∃ P : PathVec G 4, (∀ v, (∃ i, P.f i = v) ↔ v ∈ S) ∧ P.f 0 = d ∧ (P.f (Fin.last 4) = f₁ ∨ P.f (Fin.last 4) = f₂) := by
  have h2 : (((S.erase d).erase f₁).erase f₂).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hf₁₂.symm, Finset.mem_erase.mpr ⟨hdf₂.symm, hf₂⟩⟩),
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hdf₁.symm, hf₁⟩), Finset.card_erase_of_mem hd, hS5]
  obtain ⟨x, y, hxy, hEq⟩ := Finset.card_eq_two.mp h2
  have hx_m : x ∈ ((S.erase d).erase f₁).erase f₂ := by rw [hEq]; simp
  have hy_m : y ∈ ((S.erase d).erase f₁).erase f₂ := by rw [hEq]; simp
  have hxf₂ : x ≠ f₂ := (Finset.mem_erase.mp hx_m).1
  have hxf₁ : x ≠ f₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx_m).2).1
  have hxd : x ≠ d := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx_m).2).2).1
  have hxS : x ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx_m).2).2).2
  have hyf₂ : y ≠ f₂ := (Finset.mem_erase.mp hy_m).1
  have hyf₁ : y ≠ f₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hy_m).2).1
  have hyd : y ≠ d := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hy_m).2).2).1
  have hyS : y ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hy_m).2).2).2
  have hS_eq : S = {d, f₁, f₂, x, y} := by
    ext v; constructor
    · intro hv
      by_cases h1 : v = d; · simp [h1]
      by_cases h2' : v = f₁; · simp [h2']
      by_cases h3 : v = f₂; · simp [h3]
      have : v ∈ ({x, y} : Finset V) := by rw [← hEq]; exact Finset.mem_erase.mpr ⟨h3, Finset.mem_erase.mpr ⟨h2', Finset.mem_erase.mpr ⟨h1, hv⟩⟩⟩
      simp at this ⊢; tauto
    · intro hv; simp at hv; rcases hv with h | h | h | h | h <;> rw [h] <;> assumption
  have hdx3 := hdeg3 x hxS hxd hxf₁ hxf₂
  have hdy3 := hdeg3 y hyS hyd hyf₁ hyf₂
  let T : Finset V := {d, f₁, f₂}
  have hT3 : T.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hdf₁, hdf₂]), Finset.card_pair hf₁₂]
  have hTsub : T ⊆ S := fun v hv => by simp [T] at hv; rcases hv with h | h | h <;> rw [h] <;> assumption
  have hdegT : ∀ v ∈ T, (G.neighborFinset v ∩ S).card = 2 := fun v hv => by
    simp [T] at hv; rcases hv with h | h | h <;> rw [h] <;> tauto
  by_cases hxy_adj : G.Adj x y
  · have hNxT : (G.neighborFinset x ∩ T).card = 2 := by
      have hEqx : G.neighborFinset x ∩ S = insert y (G.neighborFinset x ∩ T) := by
        ext v; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, T, hS_eq]
        constructor
        · rintro ⟨hxv, h | h | h | h | h⟩
          · exact Or.inr ⟨hxv, Or.inl h⟩
          · exact Or.inr ⟨hxv, Or.inr (Or.inl h)⟩
          · exact Or.inr ⟨hxv, Or.inr (Or.inr h)⟩
          · rw [h] at hxv; exact absurd hxv (G.loopless.irrefl x)
          · exact Or.inl h
        · rintro (h | ⟨hxv, h | h | h⟩)
          · rw [h]; exact ⟨hxy_adj, by simp⟩
          · exact ⟨hxv, Or.inl h⟩
          · exact ⟨hxv, Or.inr (Or.inl h)⟩
          · exact ⟨hxv, Or.inr (Or.inr (Or.inl h))⟩
      have hyT : y ∉ G.neighborFinset x ∩ T := fun h => by
        have := (Finset.mem_inter.mp h).2; simp [T, hyd, hyf₁, hyf₂] at this
      rw [hEqx, Finset.card_insert_of_notMem hyT] at hdx3; omega
    have hNyT : (G.neighborFinset y ∩ T).card = 2 := by
      have hEqy : G.neighborFinset y ∩ S = insert x (G.neighborFinset y ∩ T) := by
        ext v; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, T, hS_eq]
        constructor
        · rintro ⟨hyv, h | h | h | h | h⟩
          · exact Or.inr ⟨hyv, Or.inl h⟩
          · exact Or.inr ⟨hyv, Or.inr (Or.inl h)⟩
          · exact Or.inr ⟨hyv, Or.inr (Or.inr h)⟩
          · exact Or.inl h
          · rw [h] at hyv; exact absurd hyv (G.loopless.irrefl y)
        · rintro (h | ⟨hyv, h | h | h⟩)
          · rw [h]; exact ⟨hxy_adj.symm, by simp⟩
          · exact ⟨hyv, Or.inl h⟩
          · exact ⟨hyv, Or.inr (Or.inl h)⟩
          · exact ⟨hyv, Or.inr (Or.inr (Or.inl h))⟩
      have hxT : x ∉ G.neighborFinset y ∩ T := fun h => by
        have := (Finset.mem_inter.mp h).2; simp [T, hxd, hxf₁, hxf₂] at this
      rw [hEqy, Finset.card_insert_of_notMem hxT] at hdy3; omega
    obtain ⟨mx, hmx⟩ := Finset.card_eq_one.mp (by rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hT3, hNxT] : (T \ (G.neighborFinset x ∩ T)).card = 1)
    obtain ⟨my, hmy⟩ := Finset.card_eq_one.mp (by rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hT3, hNyT] : (T \ (G.neighborFinset y ∩ T)).card = 1)
    have hmx_m : mx ∈ T \ (G.neighborFinset x ∩ T) := by rw [hmx]; simp
    have hmy_m : my ∈ T \ (G.neighborFinset y ∩ T) := by rw [hmy]; simp
    have hmxT : mx ∈ T := (Finset.mem_sdiff.mp hmx_m).1
    have hmyT : my ∈ T := (Finset.mem_sdiff.mp hmy_m).1
    have hmx_na : ¬ G.Adj x mx := fun h => (Finset.mem_sdiff.mp hmx_m).2 (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x mx).mpr h, hmxT⟩)
    have hmy_na : ¬ G.Adj y my := fun h => (Finset.mem_sdiff.mp hmy_m).2 (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y my).mpr h, hmyT⟩)
    have hx_adj : ∀ v ∈ T, v ≠ mx → G.Adj x v := fun v hv hvne => by
      by_contra hna
      have : v ∈ T \ (G.neighborFinset x ∩ T) := Finset.mem_sdiff.mpr ⟨hv, fun h => hna ((G.mem_neighborFinset x v).mp (Finset.mem_inter.mp h).1)⟩
      rw [hmx, Finset.mem_singleton] at this; exact hvne this
    have hy_adj : ∀ v ∈ T, v ≠ my → G.Adj y v := fun v hv hvne => by
      by_contra hna
      have : v ∈ T \ (G.neighborFinset y ∩ T) := Finset.mem_sdiff.mpr ⟨hv, fun h => hna ((G.mem_neighborFinset y v).mp (Finset.mem_inter.mp h).1)⟩
      rw [hmy, Finset.mem_singleton] at this; exact hvne this
    have hmx_ne_x : mx ≠ x := fun h => by have := h ▸ hmxT; simp [T, hxd, hxf₁, hxf₂] at this
    have hmx_ne_y : mx ≠ y := fun h => by have := h ▸ hmxT; simp [T, hyd, hyf₁, hyf₂] at this
    have hmx_ne_my : mx ≠ my := by
      intro heq; rw [← heq] at hmy_na
      have hsub : G.neighborFinset mx ∩ S ⊆ T.erase mx := fun v hv => by
        have hmv := (G.mem_neighborFinset mx v).mp (Finset.mem_inter.mp hv).1
        have hvS := (Finset.mem_inter.mp hv).2
        rw [hS_eq] at hvS; simp at hvS
        rcases hvS with h | h | h | h | h
        · rw [h]; exact Finset.mem_erase.mpr ⟨(h ▸ hmv).ne.symm, by simp [T]⟩
        · rw [h]; exact Finset.mem_erase.mpr ⟨(h ▸ hmv).ne.symm, by simp [T]⟩
        · rw [h]; exact Finset.mem_erase.mpr ⟨(h ▸ hmv).ne.symm, by simp [T]⟩
        · exact absurd (h ▸ hmv).symm hmx_na
        · exact absurd (h ▸ hmv).symm hmy_na
      have hEqm : G.neighborFinset mx ∩ S = T.erase mx :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem hmxT, hT3, hdegT mx hmxT])
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hmxT, hT3]; omega : 0 < (T.erase mx).card)
      have hwne : w ≠ mx := (Finset.mem_erase.mp hw).1
      have hwT : w ∈ T := (Finset.mem_erase.mp hw).2
      have hwm : G.Adj w mx := ((G.mem_neighborFinset mx w).mp (Finset.mem_inter.mp (by rw [hEqm]; exact hw)).1).symm
      have hwx : G.Adj w x := (hx_adj w hwT hwne).symm
      have hwy : G.Adj w y := (hy_adj w hwT (heq ▸ hwne)).symm
      have hsub3 : ({mx, x, y} : Finset V) ⊆ G.neighborFinset w ∩ S := fun u hu => by
        simp at hu; rcases hu with h | h | h
        · rw [h]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w mx).mpr hwm, hTsub hmxT⟩
        · rw [h]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w x).mpr hwx, hxS⟩
        · rw [h]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w y).mpr hwy, hyS⟩
      have hc := Finset.card_le_card hsub3
      rw [Finset.card_insert_of_notMem (by simp [hmx_ne_x, hmx_ne_y]), Finset.card_pair hxy, hdegT w hwT] at hc; omega
    have hmx_adj_my : G.Adj mx my := by
      have hy_in : y ∈ G.neighborFinset mx ∩ S :=
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset mx y).mpr (hy_adj mx hmxT hmx_ne_my).symm, hyS⟩
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hy_in, hdegT mx hmxT]; omega : 0 < ((G.neighborFinset mx ∩ S).erase y).card)
      have hwy : w ≠ y := (Finset.mem_erase.mp hw).1
      have hmw : G.Adj mx w := (G.mem_neighborFinset mx w).mp (Finset.mem_inter.mp (Finset.mem_erase.mp hw).2).1
      have hwS : w ∈ S := (Finset.mem_inter.mp (Finset.mem_erase.mp hw).2).2
      have hwx : w ≠ x := fun h => hmx_na (h ▸ hmw.symm)
      have hwT : w ∈ T := by
        rw [hS_eq] at hwS; simp at hwS
        rcases hwS with h | h | h | h | h
        · simp [T, h]
        · simp [T, h]
        · simp [T, h]
        · exact absurd h hwx
        · exact absurd h hwy
      by_cases hwmy : w = my
      · exact hwmy ▸ hmw
      · exfalso
        have hwx_a : G.Adj w x := (hx_adj w hwT hmw.ne.symm).symm
        have hwy_a : G.Adj w y := (hy_adj w hwT hwmy).symm
        have hsub3 : ({mx, x, y} : Finset V) ⊆ G.neighborFinset w ∩ S := fun u hu => by
          simp at hu; rcases hu with h | h | h
          · rw [h]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w mx).mpr hmw.symm, hTsub hmxT⟩
          · rw [h]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w x).mpr hwx_a, hxS⟩
          · rw [h]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w y).mpr hwy_a, hyS⟩
        have hc := Finset.card_le_card hsub3
        rw [Finset.card_insert_of_notMem (by simp [hmx_ne_x, hmx_ne_y]), Finset.card_pair hxy, hdegT w hwT] at hc; omega
    -- 6 cases on `mx, my ∈ T = {d, f₁, f₂}` (`mx ≠ my`):
    have hmx_cases : mx = d ∨ mx = f₁ ∨ mx = f₂ := by simpa [T] using hmxT
    have hmy_cases : my = d ∨ my = f₁ ∨ my = f₂ := by simpa [T] using hmyT
    rcases hmx_cases with hmx1 | hmx1 | hmx1 <;> rcases hmy_cases with hmy1 | hmy1 | hmy1
    · exact absurd (hmx1.trans hmy1.symm) hmx_ne_my
    · obtain ⟨P, hm, h0, hl⟩ := mkPathVec4_of_5 hS5 d y f₂ x f₁
        (by simp [hyd.symm, hdf₂, hxd.symm, hdf₁, hyf₂, hxy.symm, hyf₁, hxf₂.symm, hf₁₂.symm, hxf₁])
        ⟨hd, hyS, hf₂, hxS, hf₁⟩
        (hy_adj d (by simp [T]) (hmy1.symm ▸ hdf₁)).symm (hy_adj f₂ (by simp [T]) (hmy1.symm ▸ hf₁₂.symm))
        (hx_adj f₂ (by simp [T]) (hmx1.symm ▸ hdf₂.symm)).symm (hx_adj f₁ (by simp [T]) (hmx1.symm ▸ hdf₁.symm))
      exact ⟨P, hm, h0, Or.inl hl⟩
    · obtain ⟨P, hm, h0, hl⟩ := mkPathVec4_of_5 hS5 d y f₁ x f₂
        (by simp [hyd.symm, hdf₁, hxd.symm, hdf₂, hyf₁, hxy.symm, hyf₂, hxf₁.symm, hf₁₂, hxf₂])
        ⟨hd, hyS, hf₁, hxS, hf₂⟩
        (hy_adj d (by simp [T]) (hmy1.symm ▸ hdf₂)).symm (hy_adj f₁ (by simp [T]) (hmy1.symm ▸ hf₁₂))
        (hx_adj f₁ (by simp [T]) (hmx1.symm ▸ hdf₁.symm)).symm (hx_adj f₂ (by simp [T]) (hmx1.symm ▸ hdf₂.symm))
      exact ⟨P, hm, h0, Or.inr hl⟩
    · obtain ⟨P, hm, h0, hl⟩ := mkPathVec4_of_5 hS5 d x f₂ y f₁
        (by simp [hxd.symm, hdf₂, hyd.symm, hdf₁, hxf₂, hxy, hxf₁, hyf₂.symm, hf₁₂.symm, hyf₁])
        ⟨hd, hxS, hf₂, hyS, hf₁⟩
        (hx_adj d (by simp [T]) (hmx1.symm ▸ hdf₁)).symm (hx_adj f₂ (by simp [T]) (hmx1.symm ▸ hf₁₂.symm))
        (hy_adj f₂ (by simp [T]) (hmy1.symm ▸ hdf₂.symm)).symm (hy_adj f₁ (by simp [T]) (hmy1.symm ▸ hdf₁.symm))
      exact ⟨P, hm, h0, Or.inl hl⟩
    · exact absurd (hmx1.trans hmy1.symm) hmx_ne_my
    · obtain ⟨P, hm, h0, hl⟩ := mkPathVec4_of_5 hS5 d y x f₂ f₁
        (by simp [hyd.symm, hxd.symm, hdf₂, hdf₁, hxy.symm, hyf₂, hyf₁, hxf₂, hxf₁, hf₁₂.symm])
        ⟨hd, hyS, hxS, hf₂, hf₁⟩
        (hy_adj d (by simp [T]) (hmy1.symm ▸ hdf₂)).symm hxy_adj.symm
        (hx_adj f₂ (by simp [T]) (hmx1.symm ▸ hf₁₂.symm)) (by rw [← hmx1, ← hmy1]; exact hmx_adj_my.symm)
      exact ⟨P, hm, h0, Or.inl hl⟩
    · obtain ⟨P, hm, h0, hl⟩ := mkPathVec4_of_5 hS5 d x f₁ y f₂
        (by simp [hxd.symm, hdf₁, hyd.symm, hdf₂, hxf₁, hxy, hxf₂, hyf₁.symm, hf₁₂, hyf₂])
        ⟨hd, hxS, hf₁, hyS, hf₂⟩
        (hx_adj d (by simp [T]) (hmx1.symm ▸ hdf₂)).symm (hx_adj f₁ (by simp [T]) (hmx1.symm ▸ hf₁₂))
        (hy_adj f₁ (by simp [T]) (hmy1.symm ▸ hdf₁.symm)).symm (hy_adj f₂ (by simp [T]) (hmy1.symm ▸ hdf₂.symm))
      exact ⟨P, hm, h0, Or.inr hl⟩
    · obtain ⟨P, hm, h0, hl⟩ := mkPathVec4_of_5 hS5 d x y f₂ f₁
        (by simp [hxd.symm, hyd.symm, hdf₂, hdf₁, hxy, hxf₂, hxf₁, hyf₂, hyf₁, hf₁₂.symm])
        ⟨hd, hxS, hyS, hf₂, hf₁⟩
        (hx_adj d (by simp [T]) (hmx1.symm ▸ hdf₂)).symm hxy_adj
        (hy_adj f₂ (by simp [T]) (hmy1.symm ▸ hf₁₂.symm)) (by rw [← hmx1, ← hmy1]; exact hmx_adj_my)
      exact ⟨P, hm, h0, Or.inl hl⟩
    · exact absurd (hmx1.trans hmy1.symm) hmx_ne_my
  · -- `x ≁ y`: BOTH `x, y` adjacent to all of `{d, f₁, f₂}`!
    have hNx : G.neighborFinset x ∩ S = T := Finset.eq_of_subset_of_card_le
      (fun v hv => by
        have hxv := (G.mem_neighborFinset x v).mp (Finset.mem_inter.mp hv).1
        have hvS := (Finset.mem_inter.mp hv).2; rw [hS_eq] at hvS; simp at hvS
        rcases hvS with h | h | h | h | h
        · simp [T, h]
        · simp [T, h]
        · simp [T, h]
        · exact absurd (h ▸ hxv) (G.loopless.irrefl x)
        · exact absurd (h ▸ hxv) hxy_adj)
      (by rw [hT3, hdx3])
    have hNy : G.neighborFinset y ∩ S = T := Finset.eq_of_subset_of_card_le
      (fun v hv => by
        have hyv := (G.mem_neighborFinset y v).mp (Finset.mem_inter.mp hv).1
        have hvS := (Finset.mem_inter.mp hv).2; rw [hS_eq] at hvS; simp at hvS
        rcases hvS with h | h | h | h | h
        · simp [T, h]
        · simp [T, h]
        · simp [T, h]
        · exact absurd (h ▸ hyv).symm hxy_adj
        · exact absurd (h ▸ hyv) (G.loopless.irrefl y))
      (by rw [hT3, hdy3])
    have hdx_a : G.Adj d x := ((G.mem_neighborFinset x d).mp (Finset.mem_inter.mp (by rw [hNx]; simp [T])).1).symm
    have hxf1_a : G.Adj x f₁ := (G.mem_neighborFinset x f₁).mp (Finset.mem_inter.mp (by rw [hNx]; simp [T])).1
    have hf1y_a : G.Adj f₁ y := ((G.mem_neighborFinset y f₁).mp (Finset.mem_inter.mp (by rw [hNy]; simp [T])).1).symm
    have hyf2_a : G.Adj y f₂ := (G.mem_neighborFinset y f₂).mp (Finset.mem_inter.mp (by rw [hNy]; simp [T])).1
    obtain ⟨P, hm, h0, hl⟩ := mkPathVec4_of_5 hS5 d x f₁ y f₂
      (by simp [hxd.symm, hdf₁, hyd.symm, hdf₂, hxf₁, hxy, hxf₂, hyf₁.symm, hf₁₂, hyf₂])
      ⟨hd, hxS, hf₁, hyS, hf₂⟩ hdx_a hxf1_a hf1y_a hyf2_a
    exact ⟨P, hm, h0, Or.inr hl⟩

/-- `H₆` (8-edge) Hamiltonian path: on a `6`-vertex Finset `S` with `s ≠ t ∈ S`, `deg_S(s) = deg_S(t) = 2`,
    all other 4 vertices of `deg_S = 3` closed in `S`, there is a `PathVec G 5` spanning `S` from `s` to `t`. -/
private lemma hamPath_S6_two_deg2_s3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (h2 : IsTwoConnected G)
    (S : Finset V) (hS6 : S.card = 6) {s t : V} (hs : s ∈ S) (ht : t ∈ S) (hst : s ≠ t)
    (hdeg_st : (G.neighborFinset s ∩ S).card = 2 ∧ (G.neighborFinset t ∩ S).card = 2)
    (hdeg3 : ∀ v ∈ S, v ≠ s → v ≠ t → (G.neighborFinset v ∩ S).card = 3)
    (hclosed : ∀ v ∈ S, v ≠ s → v ≠ t → ∀ w, G.Adj v w → w ∈ S) :
    ∃ P : PathVec G 5, (∀ v, (∃ i, P.f i = v) ↔ v ∈ S) ∧ P.f 0 = s ∧ P.f (Fin.last 5) = t := by
  let X := (S.erase s).erase t
  have hX4 : X.card = 4 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hst.symm, ht⟩), Finset.card_erase_of_mem hs, hS6]
  by_cases hst_adj : G.Adj s t
  · have ht_in : t ∈ G.neighborFinset s ∩ S := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s t).mpr hst_adj, ht⟩
    have hs_in : s ∈ G.neighborFinset t ∩ S := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset t s).mpr hst_adj.symm, hs⟩
    obtain ⟨s', hs'Eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem ht_in, hdeg_st.1] : ((G.neighborFinset s ∩ S).erase t).card = 1)
    obtain ⟨t', ht'Eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hs_in, hdeg_st.2] : ((G.neighborFinset t ∩ S).erase s).card = 1)
    have hs'm : s' ∈ (G.neighborFinset s ∩ S).erase t := by rw [hs'Eq]; simp
    have ht'm : t' ∈ (G.neighborFinset t ∩ S).erase s := by rw [ht'Eq]; simp
    have hss' : G.Adj s s' := (G.mem_neighborFinset s s').mp (Finset.mem_inter.mp (Finset.mem_erase.mp hs'm).2).1
    have htt' : G.Adj t t' := (G.mem_neighborFinset t t').mp (Finset.mem_inter.mp (Finset.mem_erase.mp ht'm).2).1
    have hs'X : s' ∈ X := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hs'm).1, Finset.mem_erase.mpr ⟨hss'.ne.symm, (Finset.mem_inter.mp (Finset.mem_erase.mp hs'm).2).2⟩⟩
    have ht'X : t' ∈ X := Finset.mem_erase.mpr ⟨htt'.ne.symm, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ht'm).1, (Finset.mem_inter.mp (Finset.mem_erase.mp ht'm).2).2⟩⟩
    have hs'ne_t' : s' ≠ t' := by
      intro heq; rw [← heq] at ht'Eq
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hs'X, hX4]; omega : 0 < (X.erase s').card)
      have hws' : w ≠ s' := (Finset.mem_erase.mp hw).1
      obtain ⟨p, hp⟩ := (h2.2 s').2 w (Finset.mem_erase.mpr ⟨hws', Finset.mem_univ w⟩)
        s (Finset.mem_erase.mpr ⟨hss'.ne, Finset.mem_univ s⟩)
      have hstay : ∀ {a b : V} (q : G.Walk a b), (∀ u ∈ q.support, u ≠ s') → a ∈ X.erase s' → b ∈ X.erase s' := by
        intro a b q; induction q with
        | nil => intro _ ha; exact ha
        | @cons a c b hac rest ih =>
          intro hq ha
          have hc_ne : c ≠ s' := hq c (List.mem_cons_of_mem a (Walk.start_mem_support rest))
          have haX : a ∈ X := (Finset.mem_erase.mp ha).2
          have haS : a ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp haX).2).2
          have has : a ≠ s := (Finset.mem_erase.mp (Finset.mem_erase.mp haX).2).1
          have hat : a ≠ t := (Finset.mem_erase.mp haX).1
          have hcS : c ∈ S := hclosed a haS has hat c hac
          have hcs : c ≠ s := fun h => by
            have ha_in : a ∈ (G.neighborFinset s ∩ S).erase t :=
              Finset.mem_erase.mpr ⟨hat, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s a).mpr (h ▸ hac).symm, haS⟩⟩
            rw [hs'Eq, Finset.mem_singleton] at ha_in; exact (Finset.mem_erase.mp ha).1 ha_in
          have hct : c ≠ t := fun h => by
            have ha_in : a ∈ (G.neighborFinset t ∩ S).erase s :=
              Finset.mem_erase.mpr ⟨has, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset t a).mpr (h ▸ hac).symm, haS⟩⟩
            rw [ht'Eq, Finset.mem_singleton] at ha_in; exact (Finset.mem_erase.mp ha).1 ha_in
          exact ih (fun u hu => hq u (List.mem_cons_of_mem a hu))
            (Finset.mem_erase.mpr ⟨hc_ne, Finset.mem_erase.mpr ⟨hct, Finset.mem_erase.mpr ⟨hcs, hcS⟩⟩⟩)
      have hs_inX := hstay p (fun u hu => (Finset.mem_erase.mp (hp u hu)).1) hw
      exact (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hs_inX).2).2).1 rfl
    have hXdeg3 : ∀ v ∈ X, v ≠ s' → v ≠ t' → (G.neighborFinset v ∩ X).card = 3 := by
      intro v hvX hvs' hvt'
      have hvt : v ≠ t := (Finset.mem_erase.mp hvX).1
      have hvs : v ≠ s := (Finset.mem_erase.mp (Finset.mem_erase.mp hvX).2).1
      have hvS : v ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hvX).2).2
      have hEqX : G.neighborFinset v ∩ X = G.neighborFinset v ∩ S := by
        ext u; simp only [Finset.mem_inter, X, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        refine ⟨fun ⟨h1, _, _, h2'⟩ => ⟨h1, h2'⟩, fun ⟨hvu, huS⟩ => ⟨hvu, ?_, ?_, huS⟩⟩
        · intro hut
          have hv_in : v ∈ (G.neighborFinset t ∩ S).erase s :=
            Finset.mem_erase.mpr ⟨hvs, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset t v).mpr (hut ▸ hvu).symm, hvS⟩⟩
          rw [ht'Eq, Finset.mem_singleton] at hv_in; exact hvt' hv_in
        · intro hus
          have hv_in : v ∈ (G.neighborFinset s ∩ S).erase t :=
            Finset.mem_erase.mpr ⟨hvt, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s v).mpr (hus ▸ hvu).symm, hvS⟩⟩
          rw [hs'Eq, Finset.mem_singleton] at hv_in; exact hvs' hv_in
      rw [hEqX, hdeg3 v hvS hvs hvt]
    obtain ⟨x, y, hxX, hyX, hxy, hxs', hxt', hys', hyt', hs'x, hxy', hyt''⟩ :=
      hamPath_S4_s3 G X hX4 hs'X ht'X hs'ne_t' hXdeg3
    exact mkPathVec5_of_6 hS6 s s' x y t' t
      (by simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hs'X).2).1.symm,
                (Finset.mem_erase.mp (Finset.mem_erase.mp hxX).2).1.symm,
                (Finset.mem_erase.mp (Finset.mem_erase.mp hyX).2).1.symm,
                (Finset.mem_erase.mp (Finset.mem_erase.mp ht'X).2).1.symm, hst,
                hxs'.symm, hys'.symm, hs'ne_t', (Finset.mem_erase.mp hs'X).1,
                hxy, hxt', (Finset.mem_erase.mp hxX).1, hyt', (Finset.mem_erase.mp hyX).1, (Finset.mem_erase.mp ht'X).1])
      ⟨hs, (Finset.mem_erase.mp (Finset.mem_erase.mp hs'X).2).2, (Finset.mem_erase.mp (Finset.mem_erase.mp hxX).2).2,
       (Finset.mem_erase.mp (Finset.mem_erase.mp hyX).2).2, (Finset.mem_erase.mp (Finset.mem_erase.mp ht'X).2).2, ht⟩
      hss' hs'x hxy' hyt'' htt'.symm
  · let Ns := G.neighborFinset s ∩ S
    let Nt := G.neighborFinset t ∩ S
    have hNs_sub : Ns ⊆ X := fun v hv => by
      have hsv := (G.mem_neighborFinset s v).mp (Finset.mem_inter.mp hv).1
      exact Finset.mem_erase.mpr ⟨fun h => hst_adj (h ▸ hsv), Finset.mem_erase.mpr ⟨hsv.ne.symm, (Finset.mem_inter.mp hv).2⟩⟩
    have hNt_sub : Nt ⊆ X := fun v hv => by
      have htv := (G.mem_neighborFinset t v).mp (Finset.mem_inter.mp hv).1
      exact Finset.mem_erase.mpr ⟨htv.ne.symm, Finset.mem_erase.mpr ⟨fun h => hst_adj (h ▸ htv.symm), (Finset.mem_inter.mp hv).2⟩⟩
    obtain ⟨p₁, p₂, hp12, hNsEq⟩ := Finset.card_eq_two.mp hdeg_st.1
    obtain ⟨q₁, q₂, hq12, hNtEq⟩ := Finset.card_eq_two.mp hdeg_st.2
    have hp1Ns : p₁ ∈ Ns := by dsimp [Ns]; rw [hNsEq]; simp
    have hp2Ns : p₂ ∈ Ns := by dsimp [Ns]; rw [hNsEq]; simp
    have hq1Nt : q₁ ∈ Nt := by dsimp [Nt]; rw [hNtEq]; simp
    have hq2Nt : q₂ ∈ Nt := by dsimp [Nt]; rw [hNtEq]; simp
    have hp1X : p₁ ∈ X := hNs_sub hp1Ns
    have hp2X : p₂ ∈ X := hNs_sub hp2Ns
    have hq1X : q₁ ∈ X := hNt_sub hq1Nt
    have hq2X : q₂ ∈ X := hNt_sub hq2Nt
    have hsp1 : G.Adj s p₁ := (G.mem_neighborFinset s p₁).mp (Finset.mem_inter.mp hp1Ns).1
    have htq1 : G.Adj t q₁ := (G.mem_neighborFinset t q₁).mp (Finset.mem_inter.mp hq1Nt).1
    have htq2 : G.Adj t q₂ := (G.mem_neighborFinset t q₂).mp (Finset.mem_inter.mp hq2Nt).1
    have hdegX : ∀ v ∈ X, (G.neighborFinset v ∩ X).card + (if v ∈ Ns then 1 else 0) + (if v ∈ Nt then 1 else 0) = 3 := by
      intro v hvX
      have hvt : v ≠ t := (Finset.mem_erase.mp hvX).1
      have hvs : v ≠ s := (Finset.mem_erase.mp (Finset.mem_erase.mp hvX).2).1
      have hvS : v ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hvX).2).2
      have h3 := hdeg3 v hvS hvs hvt
      have hpart : G.neighborFinset v ∩ S = (G.neighborFinset v ∩ X) ∪ (G.neighborFinset v ∩ {s, t}) := by
        ext u; simp only [Finset.mem_inter, Finset.mem_union, X, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, huS⟩
          by_cases hut : u = t; · exact Or.inr ⟨h1, Or.inr hut⟩
          by_cases hus : u = s; · exact Or.inr ⟨h1, Or.inl hus⟩
          exact Or.inl ⟨h1, hut, hus, huS⟩
        · rintro (⟨h1, _, _, huS⟩ | ⟨h1, h | h⟩)
          · exact ⟨h1, huS⟩
          · exact ⟨h1, h ▸ hs⟩
          · exact ⟨h1, h ▸ ht⟩
      have hdisj : Disjoint (G.neighborFinset v ∩ X) (G.neighborFinset v ∩ {s, t}) :=
        Finset.disjoint_left.mpr fun u hu1 hu2 => by
          have huX := (Finset.mem_inter.mp hu1).2
          rcases Finset.mem_insert.mp (Finset.mem_inter.mp hu2).2 with h | h'
          · exact (Finset.mem_erase.mp (Finset.mem_erase.mp huX).2).1 h
          · exact (Finset.mem_erase.mp huX).1 (Finset.mem_singleton.mp h')
      rw [hpart, Finset.card_union_of_disjoint hdisj] at h3
      have hst_c : (G.neighborFinset v ∩ {s, t}).card = (if v ∈ Ns then 1 else 0) + (if v ∈ Nt then 1 else 0) := by
        have h1 : s ∈ G.neighborFinset v ∩ {s, t} ↔ v ∈ Ns := by simp [Ns, SimpleGraph.mem_neighborFinset, hvS, adj_comm]
        have h2' : t ∈ G.neighborFinset v ∩ {s, t} ↔ v ∈ Nt := by simp [Nt, SimpleGraph.mem_neighborFinset, hvS, adj_comm]
        have hsub : G.neighborFinset v ∩ {s, t} ⊆ {s, t} := Finset.inter_subset_right
        by_cases hvs' : v ∈ Ns <;> by_cases hvt' : v ∈ Nt
        · have heq : G.neighborFinset v ∩ {s, t} = {s, t} := Finset.eq_of_subset_of_card_le hsub (Finset.card_le_card fun u hu => by
            simp at hu; rcases hu with h | h <;> rw [h]; exact h1.mpr hvs'; exact h2'.mpr hvt')
          rw [heq, Finset.card_pair hst, if_pos hvs', if_pos hvt']
        · have heq : G.neighborFinset v ∩ {s, t} = {s} := by
            ext u; simp only [Finset.mem_singleton]; constructor
            · intro hu; rcases Finset.mem_insert.mp (hsub hu) with h | h'
              · exact h
              · rw [Finset.mem_singleton.mp h'] at hu; exact absurd (h2'.mp hu) hvt'
            · intro h; rw [h]; exact h1.mpr hvs'
          rw [heq, Finset.card_singleton, if_pos hvs', if_neg hvt']
        · have heq : G.neighborFinset v ∩ {s, t} = {t} := by
            ext u; simp only [Finset.mem_singleton]; constructor
            · intro hu; rcases Finset.mem_insert.mp (hsub hu) with h | h'
              · rw [h] at hu; exact absurd (h1.mp hu) hvs'
              · exact Finset.mem_singleton.mp h'
            · intro h; rw [h]; exact h2'.mpr hvt'
          rw [heq, Finset.card_singleton, if_neg hvs', if_pos hvt']
        · have heq : G.neighborFinset v ∩ {s, t} = ∅ := by
            ext u; simp only [Finset.notMem_empty, iff_false]; intro hu
            rcases Finset.mem_insert.mp (hsub hu) with h | h'
            · rw [h] at hu; exact hvs' (h1.mp hu)
            · rw [Finset.mem_singleton.mp h'] at hu; exact hvt' (h2'.mp hu)
          rw [heq, Finset.card_empty, if_neg hvs', if_neg hvt']
      omega
    have hinter_le : (Ns ∩ Nt).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_left).trans (by rw [hdeg_st.1])
    rcases (by omega : (Ns ∩ Nt).card = 2 ∨ (Ns ∩ Nt).card = 1 ∨ (Ns ∩ Nt).card = 0) with h2i | h1i | h0i
    · have hEq_l : Ns ∩ Nt = Ns := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hdeg_st.1, h2i])
      have hEq_st : Ns = Nt := Finset.eq_of_subset_of_card_le (by rw [← hEq_l]; exact Finset.inter_subset_right) (by rw [hdeg_st.1, hdeg_st.2])
      have htp2 : G.Adj t p₂ := (G.mem_neighborFinset t p₂).mp (Finset.mem_inter.mp (hEq_st ▸ hp2Ns)).1
      obtain ⟨r₁, r₂, hr1X, hr2X, hr12, hr1p1, hr1p2, hr2p1, hr2p2, hp1r1, hr1r2, hr2p2'⟩ :=
        hamPath_S4_s3 G X hX4 hp1X hp2X hp12 (fun v hvX hvp1 hvp2 => by
          have h1 : v ∉ Ns := by dsimp [Ns]; rw [hNsEq]; simp [hvp1, hvp2]
          have h2' : v ∉ Nt := hEq_st ▸ h1
          have := hdegX v hvX; rw [if_neg h1, if_neg h2'] at this; omega)
      exact mkPathVec5_of_6 hS6 s p₁ r₁ r₂ p₂ t
        (by simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hp1X).2).1.symm,
                  (Finset.mem_erase.mp (Finset.mem_erase.mp hr1X).2).1.symm,
                  (Finset.mem_erase.mp (Finset.mem_erase.mp hr2X).2).1.symm,
                  (Finset.mem_erase.mp (Finset.mem_erase.mp hp2X).2).1.symm, hst,
                  hr1p1.symm, hr2p1.symm, hp12, (Finset.mem_erase.mp hp1X).1,
                  hr12, hr1p2, (Finset.mem_erase.mp hr1X).1, hr2p2, (Finset.mem_erase.mp hr2X).1, (Finset.mem_erase.mp hp2X).1])
        ⟨hs, (Finset.mem_erase.mp (Finset.mem_erase.mp hp1X).2).2, (Finset.mem_erase.mp (Finset.mem_erase.mp hr1X).2).2,
         (Finset.mem_erase.mp (Finset.mem_erase.mp hr2X).2).2, (Finset.mem_erase.mp (Finset.mem_erase.mp hp2X).2).2, ht⟩
        hsp1 hp1r1 hr1r2 hr2p2' htp2.symm
    · obtain ⟨c, hcEq⟩ := Finset.card_eq_one.mp h1i
      have hc_in : c ∈ Ns ∩ Nt := by rw [hcEq]; simp
      have hcNs : c ∈ Ns := (Finset.mem_inter.mp hc_in).1
      have hcNt : c ∈ Nt := (Finset.mem_inter.mp hc_in).2
      have hcX : c ∈ X := hNs_sub hcNs
      obtain ⟨a, haEq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hcNs, hdeg_st.1] : (Ns.erase c).card = 1)
      obtain ⟨b, hbEq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hcNt, hdeg_st.2] : (Nt.erase c).card = 1)
      have ha_m : a ∈ Ns.erase c := by rw [haEq]; simp
      have hb_m : b ∈ Nt.erase c := by rw [hbEq]; simp
      have hac : a ≠ c := (Finset.mem_erase.mp ha_m).1
      have haNs : a ∈ Ns := (Finset.mem_erase.mp ha_m).2
      have hbc : b ≠ c := (Finset.mem_erase.mp hb_m).1
      have hbNt : b ∈ Nt := (Finset.mem_erase.mp hb_m).2
      have haNt : a ∉ Nt := fun h => by
        have : a ∈ Ns ∩ Nt := Finset.mem_inter.mpr ⟨haNs, h⟩; rw [hcEq, Finset.mem_singleton] at this; exact hac this
      have hbNs : b ∉ Ns := fun h => by
        have : b ∈ Ns ∩ Nt := Finset.mem_inter.mpr ⟨h, hbNt⟩; rw [hcEq, Finset.mem_singleton] at this; exact hbc this
      have hab : a ≠ b := fun h => hbNs (h ▸ haNs)
      have haX : a ∈ X := hNs_sub haNs
      have hbX : b ∈ X := hNt_sub hbNt
      obtain ⟨r, hrEq⟩ := Finset.card_eq_one.mp (by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_erase.mpr ⟨hbc, hbX⟩⟩),
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hac, haX⟩), Finset.card_erase_of_mem hcX, hX4] :
        (((X.erase c).erase a).erase b).card = 1)
      have hr_m : r ∈ ((X.erase c).erase a).erase b := by rw [hrEq]; simp
      have hrb : r ≠ b := (Finset.mem_erase.mp hr_m).1
      have hra : r ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hr_m).2).1
      have hrc : r ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hr_m).2).2).1
      have hrX : r ∈ X := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hr_m).2).2).2
      have hrNs : r ∉ Ns := fun h => by
        have : r ∈ Ns.erase c := Finset.mem_erase.mpr ⟨hrc, h⟩; rw [haEq, Finset.mem_singleton] at this; exact hra this
      have hrNt : r ∉ Nt := fun h => by
        have : r ∈ Nt.erase c := Finset.mem_erase.mpr ⟨hrc, h⟩; rw [hbEq, Finset.mem_singleton] at this; exact hrb this
      have hXeq : X = {c, a, b, r} := by
        ext v; constructor
        · intro hv
          by_cases h1 : v = c; · simp [h1]
          by_cases h2' : v = a; · simp [h2']
          by_cases h3 : v = b; · simp [h3]
          have hvr : v ∈ ((X.erase c).erase a).erase b := Finset.mem_erase.mpr ⟨h3, Finset.mem_erase.mpr ⟨h2', Finset.mem_erase.mpr ⟨h1, hv⟩⟩⟩
          have hvr' : v ∈ ({r} : Finset V) := by rw [← hrEq]; exact hvr
          simp [Finset.mem_singleton.mp hvr']
        · intro hv; simp at hv; rcases hv with h | h | h | h <;> rw [h] <;> assumption
      have hNr : G.neighborFinset r ∩ X = X.erase r :=
        Finset.eq_of_subset_of_card_le
          (fun u hu => Finset.mem_erase.mpr ⟨((G.mem_neighborFinset r u).mp (Finset.mem_inter.mp hu).1).ne.symm, (Finset.mem_inter.mp hu).2⟩)
          (by have := hdegX r hrX; rw [if_neg hrNs, if_neg hrNt] at this; rw [Finset.card_erase_of_mem hrX, hX4]; omega)
      have hrc_a : G.Adj r c := (G.mem_neighborFinset r c).mp (Finset.mem_inter.mp (by rw [hNr]; exact Finset.mem_erase.mpr ⟨hrc.symm, hcX⟩)).1
      have hra_a : G.Adj r a := (G.mem_neighborFinset r a).mp (Finset.mem_inter.mp (by rw [hNr]; exact Finset.mem_erase.mpr ⟨hra.symm, haX⟩)).1
      have hNc1 : (G.neighborFinset c ∩ X).card = 1 := by
        have := hdegX c hcX; rw [if_pos hcNs, if_pos hcNt] at this; omega
      have hNcEq : G.neighborFinset c ∩ X = {r} := (Finset.eq_of_subset_of_card_le
        (by rw [Finset.singleton_subset_iff]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset c r).mpr hrc_a.symm, hrX⟩)
        (by rw [Finset.card_singleton, hNc1])).symm
      have hac_na : ¬ G.Adj a c := fun h => by
        have : a ∈ G.neighborFinset c ∩ X := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset c a).mpr h.symm, haX⟩
        rw [hNcEq, Finset.mem_singleton] at this; exact hra this.symm
      have hNa2 : (G.neighborFinset a ∩ X).card = 2 := by
        have := hdegX a haX; rw [if_pos haNs, if_neg haNt] at this; omega
      have hNaSub : G.neighborFinset a ∩ X ⊆ {r, b} := fun u hu => by
        have hau := (G.mem_neighborFinset a u).mp (Finset.mem_inter.mp hu).1
        have huX := (Finset.mem_inter.mp hu).2; rw [hXeq] at huX; simp at huX
        rcases huX with h | h | h | h
        · exact absurd (h ▸ hau) hac_na
        · exact absurd (h ▸ hau) (G.loopless.irrefl a)
        · simp [h]
        · simp [h]
      have hNaEq : G.neighborFinset a ∩ X = {r, b} := Finset.eq_of_subset_of_card_le hNaSub (by rw [Finset.card_pair hrb, hNa2])
      have hab_a : G.Adj a b := (G.mem_neighborFinset a b).mp (Finset.mem_inter.mp (by rw [hNaEq]; simp)).1
      have hsc_a : G.Adj s c := (G.mem_neighborFinset s c).mp (Finset.mem_inter.mp hcNs).1
      have htb_a : G.Adj t b := (G.mem_neighborFinset t b).mp (Finset.mem_inter.mp hbNt).1
      exact mkPathVec5_of_6 hS6 s c r a b t
        (by simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hcX).2).1.symm,
                  (Finset.mem_erase.mp (Finset.mem_erase.mp hrX).2).1.symm,
                  (Finset.mem_erase.mp (Finset.mem_erase.mp haX).2).1.symm,
                  (Finset.mem_erase.mp (Finset.mem_erase.mp hbX).2).1.symm, hst,
                  hrc.symm, hac.symm, hbc.symm, (Finset.mem_erase.mp hcX).1,
                  hra, hrb, (Finset.mem_erase.mp hrX).1, hab, (Finset.mem_erase.mp haX).1, (Finset.mem_erase.mp hbX).1])
        ⟨hs, (Finset.mem_erase.mp (Finset.mem_erase.mp hcX).2).2, (Finset.mem_erase.mp (Finset.mem_erase.mp hrX).2).2,
         (Finset.mem_erase.mp (Finset.mem_erase.mp haX).2).2, (Finset.mem_erase.mp (Finset.mem_erase.mp hbX).2).2, ht⟩
        hsc_a hrc_a.symm hra_a hab_a htb_a.symm
    · have hdisj : Disjoint Ns Nt := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0i)
      have hp1_ne_q1 : p₁ ≠ q₁ := fun h => Finset.disjoint_left.mp hdisj hp1Ns (h ▸ hq1Nt)
      have hp1_ne_q2 : p₁ ≠ q₂ := fun h => Finset.disjoint_left.mp hdisj hp1Ns (h ▸ hq2Nt)
      have hp2_ne_q1 : p₂ ≠ q₁ := fun h => Finset.disjoint_left.mp hdisj hp2Ns (h ▸ hq1Nt)
      have hp2_ne_q2 : p₂ ≠ q₂ := fun h => Finset.disjoint_left.mp hdisj hp2Ns (h ▸ hq2Nt)
      have hXeq : X = {p₁, p₂, q₁, q₂} := (Finset.eq_of_subset_of_card_le
        (fun v hv => by simp at hv; rcases hv with h | h | h | h <;> rw [h] <;> assumption)
        (by rw [Finset.card_insert_of_notMem (by simp [hp12, hp1_ne_q1, hp1_ne_q2]),
                Finset.card_insert_of_notMem (by simp [hp2_ne_q1, hp2_ne_q2]), Finset.card_pair hq12, hX4])).symm
      have hXdeg2 : ∀ v ∈ X, (G.neighborFinset v ∩ X).card = 2 := fun v hvX => by
        have hv' := hvX; rw [hXeq] at hv'; simp at hv'
        rcases hv' with rfl | rfl | rfl | rfl
        · have := hdegX v hvX; rw [if_pos hp1Ns, if_neg (Finset.disjoint_left.mp hdisj hp1Ns)] at this; omega
        · have := hdegX v hvX; rw [if_pos hp2Ns, if_neg (Finset.disjoint_left.mp hdisj hp2Ns)] at this; omega
        · have := hdegX v hvX; rw [if_neg (Finset.disjoint_right.mp hdisj hq1Nt), if_pos hq1Nt] at this; omega
        · have := hdegX v hvX; rw [if_neg (Finset.disjoint_right.mp hdisj hq2Nt), if_pos hq2Nt] at this; omega
      by_cases hp12_a : G.Adj p₁ p₂
      · have hq12_a : G.Adj q₁ q₂ := by
          by_contra hna
          have hNq1 : G.neighborFinset q₁ ∩ X = {p₁, p₂} := Finset.eq_of_subset_of_card_le
            (fun u hu => by
              have hq1u := (G.mem_neighborFinset q₁ u).mp (Finset.mem_inter.mp hu).1
              have huX := (Finset.mem_inter.mp hu).2; rw [hXeq] at huX; simp at huX
              rcases huX with h | h | h | h
              · simp [h]
              · simp [h]
              · exact absurd (h ▸ hq1u) (G.loopless.irrefl q₁)
              · exact absurd (h ▸ hq1u) hna)
            (by rw [Finset.card_pair hp12, hXdeg2 q₁ hq1X])
          have hNq2 : G.neighborFinset q₂ ∩ X = {p₁, p₂} := Finset.eq_of_subset_of_card_le
            (fun u hu => by
              have hq2u := (G.mem_neighborFinset q₂ u).mp (Finset.mem_inter.mp hu).1
              have huX := (Finset.mem_inter.mp hu).2; rw [hXeq] at huX; simp at huX
              rcases huX with h | h | h | h
              · simp [h]
              · simp [h]
              · exact absurd (h ▸ hq2u).symm hna
              · exact absurd (h ▸ hq2u) (G.loopless.irrefl q₂))
            (by rw [Finset.card_pair hp12, hXdeg2 q₂ hq2X])
          have hp1q1 : G.Adj p₁ q₁ := ((G.mem_neighborFinset q₁ p₁).mp (Finset.mem_inter.mp (by rw [hNq1]; simp)).1).symm
          have hp1q2 : G.Adj p₁ q₂ := ((G.mem_neighborFinset q₂ p₁).mp (Finset.mem_inter.mp (by rw [hNq2]; simp)).1).symm
          have h3 : ({p₂, q₁, q₂} : Finset V) ⊆ G.neighborFinset p₁ ∩ X := fun u hu => by
            simp at hu; rcases hu with h | h | h <;> rw [h]
            · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset p₁ p₂).mpr hp12_a, hp2X⟩
            · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset p₁ q₁).mpr hp1q1, hq1X⟩
            · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset p₁ q₂).mpr hp1q2, hq2X⟩
          have hc := Finset.card_le_card h3
          rw [Finset.card_insert_of_notMem (by simp [hp2_ne_q1, hp2_ne_q2]), Finset.card_pair hq12, hXdeg2 p₁ hp1X] at hc; omega
        have hp2_q : G.Adj p₂ q₁ ∨ G.Adj p₂ q₂ := by
          have hp1_in : p₁ ∈ G.neighborFinset p₂ ∩ X := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset p₂ p₁).mpr hp12_a.symm, hp1X⟩
          obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hp1_in, hXdeg2 p₂ hp2X]; omega : 0 < ((G.neighborFinset p₂ ∩ X).erase p₁).card)
          have hwp1 : w ≠ p₁ := (Finset.mem_erase.mp hw).1
          have hp2w : G.Adj p₂ w := (G.mem_neighborFinset p₂ w).mp (Finset.mem_inter.mp (Finset.mem_erase.mp hw).2).1
          have hwX : w ∈ X := (Finset.mem_inter.mp (Finset.mem_erase.mp hw).2).2
          rw [hXeq] at hwX; simp at hwX
          rcases hwX with h | h | h | h
          · exact absurd h hwp1
          · exact absurd (h ▸ hp2w) (G.loopless.irrefl p₂)
          · exact Or.inl (h ▸ hp2w)
          · exact Or.inr (h ▸ hp2w)
        rcases hp2_q with hp2q1 | hp2q2
        · exact mkPathVec5_of_6 hS6 s p₁ p₂ q₁ q₂ t
            (by simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hp1X).2).1.symm,
                      (Finset.mem_erase.mp (Finset.mem_erase.mp hp2X).2).1.symm,
                      (Finset.mem_erase.mp (Finset.mem_erase.mp hq1X).2).1.symm,
                      (Finset.mem_erase.mp (Finset.mem_erase.mp hq2X).2).1.symm, hst,
                      hp12, hp1_ne_q1, hp1_ne_q2, (Finset.mem_erase.mp hp1X).1,
                      hp2_ne_q1, hp2_ne_q2, (Finset.mem_erase.mp hp2X).1, hq12,
                      (Finset.mem_erase.mp hq1X).1, (Finset.mem_erase.mp hq2X).1])
            ⟨hs, (Finset.mem_erase.mp (Finset.mem_erase.mp hp1X).2).2, (Finset.mem_erase.mp (Finset.mem_erase.mp hp2X).2).2,
             (Finset.mem_erase.mp (Finset.mem_erase.mp hq1X).2).2, (Finset.mem_erase.mp (Finset.mem_erase.mp hq2X).2).2, ht⟩
            hsp1 hp12_a hp2q1 hq12_a htq2.symm
        · exact mkPathVec5_of_6 hS6 s p₁ p₂ q₂ q₁ t
            (by simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hp1X).2).1.symm,
                      (Finset.mem_erase.mp (Finset.mem_erase.mp hp2X).2).1.symm,
                      (Finset.mem_erase.mp (Finset.mem_erase.mp hq2X).2).1.symm,
                      (Finset.mem_erase.mp (Finset.mem_erase.mp hq1X).2).1.symm, hst,
                      hp12, hp1_ne_q2, hp1_ne_q1, (Finset.mem_erase.mp hp1X).1,
                      hp2_ne_q2, hp2_ne_q1, (Finset.mem_erase.mp hp2X).1, hq12.symm,
                      (Finset.mem_erase.mp hq2X).1, (Finset.mem_erase.mp hq1X).1])
            ⟨hs, (Finset.mem_erase.mp (Finset.mem_erase.mp hp1X).2).2, (Finset.mem_erase.mp (Finset.mem_erase.mp hp2X).2).2,
             (Finset.mem_erase.mp (Finset.mem_erase.mp hq2X).2).2, (Finset.mem_erase.mp (Finset.mem_erase.mp hq1X).2).2, ht⟩
            hsp1 hp12_a hp2q2 hq12_a.symm htq1.symm
      · have hNp1 : G.neighborFinset p₁ ∩ X = {q₁, q₂} := Finset.eq_of_subset_of_card_le
          (fun u hu => by
            have hp1u := (G.mem_neighborFinset p₁ u).mp (Finset.mem_inter.mp hu).1
            have huX := (Finset.mem_inter.mp hu).2; rw [hXeq] at huX; simp at huX
            rcases huX with h | h | h | h
            · exact absurd (h ▸ hp1u) (G.loopless.irrefl p₁)
            · exact absurd (h ▸ hp1u) hp12_a
            · simp [h]
            · simp [h])
          (by rw [Finset.card_pair hq12, hXdeg2 p₁ hp1X])
        have hNp2 : G.neighborFinset p₂ ∩ X = {q₁, q₂} := Finset.eq_of_subset_of_card_le
          (fun u hu => by
            have hp2u := (G.mem_neighborFinset p₂ u).mp (Finset.mem_inter.mp hu).1
            have huX := (Finset.mem_inter.mp hu).2; rw [hXeq] at huX; simp at huX
            rcases huX with h | h | h | h
            · exact absurd (h ▸ hp2u).symm hp12_a
            · exact absurd (h ▸ hp2u) (G.loopless.irrefl p₂)
            · simp [h]
            · simp [h])
          (by rw [Finset.card_pair hq12, hXdeg2 p₂ hp2X])
        have hp1q1 : G.Adj p₁ q₁ := (G.mem_neighborFinset p₁ q₁).mp (Finset.mem_inter.mp (by rw [hNp1]; simp)).1
        have hq1p2 : G.Adj q₁ p₂ := ((G.mem_neighborFinset p₂ q₁).mp (Finset.mem_inter.mp (by rw [hNp2]; simp)).1).symm
        have hp2q2 : G.Adj p₂ q₂ := (G.mem_neighborFinset p₂ q₂).mp (Finset.mem_inter.mp (by rw [hNp2]; simp)).1
        exact mkPathVec5_of_6 hS6 s p₁ q₁ p₂ q₂ t
          (by simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hp1X).2).1.symm,
                    (Finset.mem_erase.mp (Finset.mem_erase.mp hq1X).2).1.symm,
                    (Finset.mem_erase.mp (Finset.mem_erase.mp hp2X).2).1.symm,
                    (Finset.mem_erase.mp (Finset.mem_erase.mp hq2X).2).1.symm, hst,
                    hp1_ne_q1, hp12, hp1_ne_q2, (Finset.mem_erase.mp hp1X).1,
                    hp2_ne_q1.symm, hq12, (Finset.mem_erase.mp hq1X).1,
                    hp2_ne_q2, (Finset.mem_erase.mp hp2X).1, (Finset.mem_erase.mp hq2X).1])
          ⟨hs, (Finset.mem_erase.mp (Finset.mem_erase.mp hp1X).2).2, (Finset.mem_erase.mp (Finset.mem_erase.mp hq1X).2).2,
           (Finset.mem_erase.mp (Finset.mem_erase.mp hp2X).2).2, (Finset.mem_erase.mp (Finset.mem_erase.mp hq2X).2).2, ht⟩
          hsp1 hp1q1 hq1p2 hp2q2 htq2.symm

/-- Helper for `hamPath_S6_four_stubs_s3`: Case A where `{e₁, e₂} ∩ {f₁, f₂} ≠ ∅`. -/
private lemma hamPath_S6_four_stubs_caseA (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (hS6 : S.card = 6)
    {e₁ e₂ f₁ f₂ v e' f' : V} (hvS : v ∈ S) (he'S : e' ∈ S) (hf'S : f' ∈ S)
    (hve' : v ≠ e') (hvf' : v ≠ f')
    (hv_e : v = e₁ ∨ v = e₂) (hv_f : v = f₁ ∨ v = f₂)
    (he'_e : e' = e₁ ∨ e' = e₂) (hf'_f : f' = f₁ ∨ f' = f₂)
    (hdeg_rewrite : ∀ w ∈ S, (G.neighborFinset w ∩ S).card +
      (if w = v then 1 else 0) + (if w = e' then 1 else 0) +
      (if w = v then 1 else 0) + (if w = f' then 1 else 0) = 3)
    (hconn_S : ∀ u ∈ S, ∀ w ∈ S, ReachIn G S u w) :
    ∃ P : PathVec G 5, (∀ w, (∃ i, P.f i = w) ↔ w ∈ S) ∧
      (P.f 0 = e₁ ∨ P.f 0 = e₂) ∧ (P.f (Fin.last 5) = f₁ ∨ P.f (Fin.last 5) = f₂) := by
  have hdv1 : (G.neighborFinset v ∩ S).card = 1 := by
    have := hdeg_rewrite v hvS; rw [if_pos rfl, if_neg hve', if_neg hvf'] at this; omega
  obtain ⟨u, huEq⟩ := Finset.card_eq_one.mp hdv1
  have hu_in : u ∈ G.neighborFinset v ∩ S := by rw [huEq]; simp
  have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp (Finset.mem_inter.mp hu_in).1
  have huS : u ∈ S := (Finset.mem_inter.mp hu_in).2
  have huv : u ≠ v := hvu.ne.symm
  let S5 := S.erase v
  have hS5 : S5.card = 5 := by rw [Finset.card_erase_of_mem hvS, hS6]
  have huS5 : u ∈ S5 := Finset.mem_erase.mpr ⟨huv, huS⟩
  have he'S5 : e' ∈ S5 := Finset.mem_erase.mpr ⟨hve'.symm, he'S⟩
  have hf'S5 : f' ∈ S5 := Finset.mem_erase.mpr ⟨hvf'.symm, hf'S⟩
  have hdegS5 : ∀ w ∈ S5, (G.neighborFinset w ∩ S5).card +
      (if w = u then 1 else 0) + (if w = e' then 1 else 0) + (if w = f' then 1 else 0) = 3 := by
    intro w hwS5
    have hwv : w ≠ v := (Finset.mem_erase.mp hwS5).1
    have hwS : w ∈ S := (Finset.mem_erase.mp hwS5).2
    have hvw_iff : G.Adj v w ↔ w = u := ⟨fun h => by
      have : w ∈ G.neighborFinset v ∩ S := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v w).mpr h, hwS⟩
      rw [huEq, Finset.mem_singleton] at this; exact this, fun h => h ▸ hvu⟩
    have hcard_er : (G.neighborFinset w ∩ S5).card + (if w = u then 1 else 0) = (G.neighborFinset w ∩ S).card := by
      have hEq : G.neighborFinset w ∩ S5 = (G.neighborFinset w ∩ S).erase v := by
        ext t
        exact ⟨fun h => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_inter.mp h).2).1,
            Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h).1, (Finset.mem_erase.mp (Finset.mem_inter.mp h).2).2⟩⟩,
          fun h => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_erase.mp h).2).1,
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp h).1, (Finset.mem_inter.mp (Finset.mem_erase.mp h).2).2⟩⟩⟩
      rw [hEq]
      by_cases hwu : w = u
      · have hv_in : v ∈ G.neighborFinset w ∩ S := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w v).mpr (hvw_iff.mpr hwu).symm, hvS⟩
        rw [if_pos hwu, Finset.card_erase_of_mem hv_in]
        have hpos : 1 ≤ (G.neighborFinset w ∩ S).card := Finset.card_pos.mpr ⟨v, hv_in⟩; omega
      · have hv_not : v ∉ G.neighborFinset w ∩ S := fun h => hwu (hvw_iff.mp ((G.mem_neighborFinset w v).mp (Finset.mem_inter.mp h).1).symm)
        rw [if_neg hwu, Finset.erase_eq_of_notMem hv_not]; omega
    have := hdeg_rewrite w hwS; rw [if_neg hwv] at this; omega
  have hlift5 : ∀ P : PathVec G 4, (∀ w, (∃ i, P.f i = w) ↔ w ∈ S5) →
      P.f 0 = u → (P.f (Fin.last 4) = e' ∨ P.f (Fin.last 4) = f') →
      ∃ Q : PathVec G 5, (∀ w, (∃ i, Q.f i = w) ↔ w ∈ S) ∧
        (Q.f 0 = e₁ ∨ Q.f 0 = e₂) ∧ (Q.f (Fin.last 5) = f₁ ∨ Q.f (Fin.last 5) = f₂) := by
    intro P hPmem hP0 hPl
    obtain ⟨Q, hQmem, hQ0, hQl⟩ := prepend_pathVec4_s3 hvS P hPmem (hP0.symm ▸ hvu)
    rcases hPl with hle | hlf
    · obtain ⟨R, hRmem, hR0, hRl⟩ := rev_pathVec_mem Q hQmem
      exact ⟨R, hRmem, (hR0.trans (hQl.trans hle)).symm ▸ he'_e, (hRl.trans hQ0).symm ▸ hv_f⟩
    · exact ⟨Q, hQmem, hQ0.symm ▸ hv_e, (hQl.trans hlf).symm ▸ hf'_f⟩
  by_cases h1 : u ≠ e' ∧ u ≠ f' ∧ e' ≠ f'
  · obtain ⟨hue', huf', he'f'⟩ := h1
    obtain ⟨P, hPmem, hP0, hPl⟩ := hamPath_S5_s3 G S5 hS5 huS5 he'S5 hf'S5 hue' huf' he'f'
      ⟨by have := hdegS5 u huS5; rw [if_pos rfl, if_neg hue', if_neg huf'] at this; omega,
       by have := hdegS5 e' he'S5; rw [if_neg hue'.symm, if_pos rfl, if_neg he'f'] at this; omega,
       by have := hdegS5 f' hf'S5; rw [if_neg huf'.symm, if_neg he'f'.symm, if_pos rfl] at this; omega⟩
      (fun w hw hwu hwe hwf => by have := hdegS5 w hw; rw [if_neg hwu, if_neg hwe, if_neg hwf] at this; omega)
    exact hlift5 P hPmem hP0 hPl
  · have hnot_all : ¬ (u = e' ∧ u = f') := by
      rintro ⟨he1, he2⟩
      have h0 : (G.neighborFinset u ∩ S5).card = 0 := by
        have := hdegS5 u huS5; rw [if_pos rfl, if_pos he1, if_pos he2] at this; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem huS5, hS5]; omega : 0 < (S5.erase u).card)
      have hwu : w ≠ u := (Finset.mem_erase.mp hw).1
      have hwS5 : w ∈ S5 := (Finset.mem_erase.mp hw).2
      have hwv : w ≠ v := (Finset.mem_erase.mp hwS5).1
      have hwS : w ∈ S := (Finset.mem_erase.mp hwS5).2
      obtain ⟨p, hp⟩ := hconn_S u huS w hwS
      have hstay : ∀ {a b : V} (q : G.Walk a b), (∀ t ∈ q.support, t ∈ S) → a ∈ ({v, u} : Finset V) → b ∈ ({v, u} : Finset V) := by
        intro a b q; induction q with
        | nil => intro _ ha; exact ha
        | @cons a c b hac rest ih =>
          intro hq ha
          have hcS : c ∈ S := hq c (List.mem_cons_of_mem a (Walk.start_mem_support rest))
          rcases Finset.mem_insert.mp ha with hav | ha'
          · have hc_in : c ∈ G.neighborFinset v ∩ S := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v c).mpr (hav ▸ hac), hcS⟩
            rw [huEq, Finset.mem_singleton] at hc_in
            exact ih (fun t ht => hq t (List.mem_cons_of_mem a ht)) (by simp [hc_in])
          · have hau : a = u := Finset.mem_singleton.mp ha'
            by_cases hcv : c = v
            · exact ih (fun t ht => hq t (List.mem_cons_of_mem a ht)) (by simp [hcv])
            · exfalso
              have hc_in : c ∈ G.neighborFinset u ∩ S5 :=
                Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u c).mpr (hau ▸ hac), Finset.mem_erase.mpr ⟨hcv, hcS⟩⟩
              rw [Finset.card_eq_zero] at h0; rw [h0] at hc_in; exact Finset.notMem_empty c hc_in
      have hw_in := hstay p hp (by simp)
      simp [hwv, hwu] at hw_in
    have hsub4 : ∀ p r : V, p ∈ S5 → r ∈ S5 → p ≠ r →
        (G.neighborFinset p ∩ S5).card = 1 → (G.neighborFinset r ∩ S5).card = 2 →
        (∀ w ∈ S5, w ≠ p → w ≠ r → (G.neighborFinset w ∩ S5).card = 3) →
        ∃ P : PathVec G 4, (∀ w, (∃ i, P.f i = w) ↔ w ∈ S5) ∧ P.f 0 = p ∧ P.f (Fin.last 4) = r := by
      intro p r hpS5 hrS5 hpr hdp1 hdr2 hrest3
      obtain ⟨q, hqEq⟩ := Finset.card_eq_one.mp hdp1
      have hq_in : q ∈ G.neighborFinset p ∩ S5 := by rw [hqEq]; simp
      have hpq : G.Adj p q := (G.mem_neighborFinset p q).mp (Finset.mem_inter.mp hq_in).1
      have hqS5 : q ∈ S5 := (Finset.mem_inter.mp hq_in).2
      have hqp : q ≠ p := hpq.ne.symm
      let S4 := S5.erase p
      have hS4 : S4.card = 4 := by rw [Finset.card_erase_of_mem hpS5, hS5]
      have hqS4 : q ∈ S4 := Finset.mem_erase.mpr ⟨hqp, hqS5⟩
      have hrS4 : r ∈ S4 := Finset.mem_erase.mpr ⟨hpr.symm, hrS5⟩
      have hqr : q ≠ r := by
        intro heq
        have hsub3 : S4.erase q ⊆ G.neighborFinset q ∩ S5 := fun t ht => by
          have htq : t ≠ q := (Finset.mem_erase.mp ht).1
          have htS4 : t ∈ S4 := (Finset.mem_erase.mp ht).2
          have htp : t ≠ p := (Finset.mem_erase.mp htS4).1
          have htS5 : t ∈ S5 := (Finset.mem_erase.mp htS4).2
          have htp_na : ¬ G.Adj p t := fun h => by
            have : t ∈ G.neighborFinset p ∩ S5 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset p t).mpr h, htS5⟩
            rw [hqEq, Finset.mem_singleton] at this; exact htq this
          have hNt : G.neighborFinset t ∩ S4 = S4.erase t := Finset.eq_of_subset_of_card_le
            (fun y hy => Finset.mem_erase.mpr ⟨((G.mem_neighborFinset t y).mp (Finset.mem_inter.mp hy).1).ne.symm, (Finset.mem_inter.mp hy).2⟩)
            (by
              have hEq : G.neighborFinset t ∩ S4 = G.neighborFinset t ∩ S5 := by
                ext y; simp only [Finset.mem_inter, S4, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
                exact ⟨fun ⟨h1, _, h2'⟩ => ⟨h1, h2'⟩, fun ⟨hty, hyS5⟩ => ⟨hty, fun h => htp_na (h ▸ hty.symm), hyS5⟩⟩
              rw [hEq, Finset.card_erase_of_mem htS4, hS4, hrest3 t htS5 htp (heq ▸ htq)])
          have htq_a : G.Adj t q := (G.mem_neighborFinset t q).mp (Finset.mem_inter.mp (by rw [hNt]; exact Finset.mem_erase.mpr ⟨htq.symm, hqS4⟩)).1
          exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset q t).mpr htq_a.symm, htS5⟩
        have hc := Finset.card_le_card hsub3; rw [Finset.card_erase_of_mem hqS4, hS4, heq, hdr2] at hc; omega
      have hS4_deg3 : ∀ w ∈ S4, w ≠ q → w ≠ r → (G.neighborFinset w ∩ S4).card = 3 := by
        intro w hwS4 hwq hwr
        have hwp : w ≠ p := (Finset.mem_erase.mp hwS4).1
        have hwS5 : w ∈ S5 := (Finset.mem_erase.mp hwS4).2
        have hwp_na : ¬ G.Adj p w := fun h => by
          have : w ∈ G.neighborFinset p ∩ S5 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset p w).mpr h, hwS5⟩
          rw [hqEq, Finset.mem_singleton] at this; exact hwq this
        have hEq : G.neighborFinset w ∩ S4 = G.neighborFinset w ∩ S5 := by
          ext y; simp only [Finset.mem_inter, S4, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
          exact ⟨fun ⟨h1, _, h2'⟩ => ⟨h1, h2'⟩, fun ⟨hwy, hyS5⟩ => ⟨hwy, fun h => hwp_na (h ▸ hwy.symm), hyS5⟩⟩
        rw [hEq, hrest3 w hwS5 hwp hwr]
      obtain ⟨x, y, hxS4, hyS4, hxy, hxq, hxr, hyq, hyr, hqx, hxy', hyr'⟩ :=
        hamPath_S4_s3 G S4 hS4 hqS4 hrS4 hqr hS4_deg3
      exact mkPathVec4_of_5 hS5 p q x y r
        (by simp [hqp.symm, Ne.symm (Finset.mem_erase.mp hxS4).1, Ne.symm (Finset.mem_erase.mp hyS4).1, hpr, hxq.symm, hyq.symm, hqr, hxy, hxr, hyr])
        ⟨hpS5, hqS5, (Finset.mem_erase.mp hxS4).2, (Finset.mem_erase.mp hyS4).2, hrS5⟩ hpq hqx hxy' hyr'
    by_cases hue' : u = e'
    · have huf' : u ≠ f' := fun h => hnot_all ⟨hue', h⟩
      obtain ⟨P, hPmem, hP0, hPl⟩ := hsub4 u f' huS5 hf'S5 huf'
        (by have := hdegS5 u huS5; rw [if_pos rfl, if_pos hue', if_neg huf'] at this; omega)
        (by have := hdegS5 f' hf'S5; rw [if_neg huf'.symm, if_neg (hue' ▸ huf'.symm), if_pos rfl] at this; omega)
        (fun w hw hwu hwf => by have := hdegS5 w hw; rw [if_neg hwu, if_neg (hue' ▸ hwu), if_neg hwf] at this; omega)
      exact hlift5 P hPmem hP0 (Or.inr hPl)
    · by_cases huf' : u = f'
      · obtain ⟨P, hPmem, hP0, hPl⟩ := hsub4 u e' huS5 he'S5 hue'
          (by have := hdegS5 u huS5; rw [if_pos rfl, if_neg hue', if_pos huf'] at this; omega)
          (by have := hdegS5 e' he'S5; rw [if_neg (Ne.symm hue'), if_pos rfl, if_neg (huf' ▸ Ne.symm hue')] at this; omega)
          (fun w hw hwu hwe => by have := hdegS5 w hw; rw [if_neg hwu, if_neg hwe, if_neg (huf' ▸ hwu)] at this; omega)
        exact hlift5 P hPmem hP0 (Or.inl hPl)
      · have he'f' : e' = f' := by tauto
        obtain ⟨P, hPmem, hP0, hPl⟩ := hsub4 e' u he'S5 huS5 (Ne.symm hue')
          (by have := hdegS5 e' he'S5; rw [if_neg (Ne.symm hue'), if_pos rfl, if_pos he'f'] at this; omega)
          (by have := hdegS5 u huS5; rw [if_pos rfl, if_neg hue', if_neg (he'f' ▸ hue')] at this; omega)
          (fun w hw hwe hwu => by have := hdegS5 w hw; rw [if_neg hwu, if_neg hwe, if_neg (he'f' ▸ hwe)] at this; omega)
        obtain ⟨Pr, hPrmem, hPr0, hPrl⟩ := rev_pathVec_mem P hPmem
        exact hlift5 Pr hPrmem (hPr0.trans hPl) (Or.inl (hPrl.trans hP0))

/-- Helper for `hamPath_S6_four_stubs_s3`: Case B (`{e₁, e₂} ∩ {f₁, f₂} = ∅`, `x ~ y`). -/
private lemma hamPath_S6_four_stubs_caseB2 (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (hS6 : S.card = 6) {e₁ e₂ f₁ f₂ x y : V}
    (Q : Finset V) (hQ_def : Q = {e₁, e₂, f₁, f₂}) (hQ4 : Q.card = 4) (hQsub : Q ⊆ S)
    (hxS : x ∈ S) (hyS : y ∈ S) (hxQ : x ∉ Q) (hyQ : y ∉ Q) (hxy : x ≠ y)
    (hxy_a : G.Adj x y)
    (hNxQ2 : (G.neighborFinset x ∩ Q).card = 2) (hNyQ2 : (G.neighborFinset y ∩ Q).card = 2)
    (hdegQ_in : ∀ v ∈ Q, (G.neighborFinset v ∩ Q).card +
      (if v ∈ G.neighborFinset x ∩ Q then 1 else 0) + (if v ∈ G.neighborFinset y ∩ Q then 1 else 0) = 2) :
    ∃ P : PathVec G 5, (∀ w, (∃ i, P.f i = w) ↔ w ∈ S) ∧
      (P.f 0 = e₁ ∨ P.f 0 = e₂) ∧ (P.f (Fin.last 5) = f₁ ∨ P.f (Fin.last 5) = f₂) := by
  let NxQ := G.neighborFinset x ∩ Q
  let NyQ := G.neighborFinset y ∩ Q
  have hne_x : ∀ w ∈ Q, x ≠ w := fun w hw h => hxQ (h ▸ hw)
  have hne_y : ∀ w ∈ Q, y ≠ w := fun w hw h => hyQ (h ▸ hw)
  have hpack_undir : ∀ a0 a1 a2 a3 a4 a5 : V, [a0, a1, a2, a3, a4, a5].Nodup →
      (a0 ∈ S ∧ a1 ∈ S ∧ a2 ∈ S ∧ a3 ∈ S ∧ a4 ∈ S ∧ a5 ∈ S) →
      (((a0 = e₁ ∨ a0 = e₂) ∧ (a5 = f₁ ∨ a5 = f₂)) ∨ ((a5 = e₁ ∨ a5 = e₂) ∧ (a0 = f₁ ∨ a0 = f₂))) →
      G.Adj a0 a1 → G.Adj a1 a2 → G.Adj a2 a3 → G.Adj a3 a4 → G.Adj a4 a5 →
      ∃ P : PathVec G 5, (∀ v, (∃ i, P.f i = v) ↔ v ∈ S) ∧
        (P.f 0 = e₁ ∨ P.f 0 = e₂) ∧ (P.f (Fin.last 5) = f₁ ∨ P.f (Fin.last 5) = f₂) := by
    intro a0 a1 a2 a3 a4 a5 hnd hsub hboth h01 h12 h23 h34 h45
    obtain ⟨P, hPmem, hP0, hPl⟩ := mkPathVec5_of_6 hS6 a0 a1 a2 a3 a4 a5 hnd hsub h01 h12 h23 h34 h45
    rcases hboth with ⟨hh, hl⟩ | ⟨hh, hl⟩
    · exact ⟨P, hPmem, hP0.symm ▸ hh, hPl.symm ▸ hl⟩
    · obtain ⟨P', hP'mem, hP'0, hP'l⟩ := rev_pathVec_mem P hPmem
      exact ⟨P', hP'mem, (hP'0.trans hPl).symm ▸ hh, (hP'l.trans hP0).symm ▸ hl⟩
  have hex_cross_bip : ∀ a b c d : V, ({a, b, c, d} : Finset V) = Q →
      a ≠ c → a ≠ d → c ≠ d →
      ∃ u v : V, (u = a ∨ u = b) ∧ (v = c ∨ v = d) ∧
        (((u = e₁ ∨ u = e₂) ∧ (v = f₁ ∨ v = f₂)) ∨ ((v = e₁ ∨ v = e₂) ∧ (u = f₁ ∨ u = f₂))) := by
    intro a b c d hEq hac had hcd
    have haQ : a ∈ Q := by rw [← hEq]; simp
    have hcQ : c ∈ Q := by rw [← hEq]; simp
    have hdQ : d ∈ Q := by rw [← hEq]; simp
    by_cases h1 : ((a = e₁ ∨ a = e₂) ∧ (c = f₁ ∨ c = f₂)) ∨ ((c = e₁ ∨ c = e₂) ∧ (a = f₁ ∨ a = f₂))
    · exact ⟨a, c, Or.inl rfl, Or.inl rfl, h1⟩
    by_cases h2' : ((a = e₁ ∨ a = e₂) ∧ (d = f₁ ∨ d = f₂)) ∨ ((d = e₁ ∨ d = e₂) ∧ (a = f₁ ∨ a = f₂))
    · exact ⟨a, d, Or.inl rfl, Or.inr rfl, h2'⟩
    exfalso
    have hside : ∀ u ∈ Q, (u = e₁ ∨ u = e₂) ∨ (u = f₁ ∨ u = f₂) := fun u hu => by rw [hQ_def] at hu; simp at hu; tauto
    rcases hside a haQ with haE | haF
    · have hcE := (hside c hcQ).resolve_right (fun hcF => h1 (Or.inl ⟨haE, hcF⟩))
      have hdE := (hside d hdQ).resolve_right (fun hdF => h2' (Or.inl ⟨haE, hdF⟩))
      rcases haE with rfl | rfl <;> rcases hcE with hc | hc <;> rcases hdE with hd | hd
      · exact hac hc.symm
      · exact hac hc.symm
      · exact had hd.symm
      · exact hcd (hc.trans hd.symm)
      · exact hcd (hc.trans hd.symm)
      · exact had hd.symm
      · exact hac hc.symm
      · exact hac hc.symm
    · have hcF := (hside c hcQ).resolve_left (fun hcE => h1 (Or.inr ⟨hcE, haF⟩))
      have hdF := (hside d hdQ).resolve_left (fun hdE => h2' (Or.inr ⟨hdE, haF⟩))
      rcases haF with rfl | rfl <;> rcases hcF with hc | hc <;> rcases hdF with hd | hd
      · exact hac hc.symm
      · exact hac hc.symm
      · exact had hd.symm
      · exact hcd (hc.trans hd.symm)
      · exact hcd (hc.trans hd.symm)
      · exact had hd.symm
      · exact hac hc.symm
      · exact hac hc.symm
  have hinter_le : (NxQ ∩ NyQ).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_left).trans (by rw [hNxQ2])
  rcases (by omega : (NxQ ∩ NyQ).card = 2 ∨ (NxQ ∩ NyQ).card = 1 ∨ (NxQ ∩ NyQ).card = 0) with h2i | h1i | h0i
  · exfalso
    have hEq_l : NxQ ∩ NyQ = NxQ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hNxQ2, h2i])
    have hEq_xy : NxQ = NyQ := Finset.eq_of_subset_of_card_le (by rw [← hEq_l]; exact Finset.inter_subset_right) (by rw [hNxQ2, hNyQ2])
    have hdiff2 : (Q \ NxQ).card = 2 := by rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hQ4, hNxQ2]
    obtain ⟨d₁, hd₁⟩ := Finset.card_pos.mp (by omega : 0 < (Q \ NxQ).card)
    have hd1Q : d₁ ∈ Q := (Finset.mem_sdiff.mp hd₁).1
    have hd1_not : d₁ ∉ NxQ := (Finset.mem_sdiff.mp hd₁).2
    have hd1_not' : d₁ ∉ NyQ := by rwa [← hEq_xy]
    have hd1_deg : (G.neighborFinset d₁ ∩ Q).card = 2 := by
      have := hdegQ_in d₁ hd1Q; rw [if_neg hd1_not, if_neg hd1_not'] at this; omega
    have hsub : G.neighborFinset d₁ ∩ Q ⊆ (Q \ NxQ).erase d₁ := fun u hu => by
      have hd1u := (G.mem_neighborFinset d₁ u).mp (Finset.mem_inter.mp hu).1
      have huQ := (Finset.mem_inter.mp hu).2
      have hu_not : u ∉ NxQ := fun huNx => by
        have huNy : u ∈ NyQ := by rwa [← hEq_xy]
        have := hdegQ_in u huQ; rw [if_pos huNx, if_pos huNy] at this
        have hpos : 1 ≤ (G.neighborFinset u ∩ Q).card :=
          Finset.card_pos.mpr ⟨d₁, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u d₁).mpr hd1u.symm, hd1Q⟩⟩
        omega
      exact Finset.mem_erase.mpr ⟨hd1u.ne.symm, Finset.mem_sdiff.mpr ⟨huQ, hu_not⟩⟩
    have hc := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hd₁, hdiff2, hd1_deg] at hc; omega
  · obtain ⟨c, hcEq⟩ := Finset.card_eq_one.mp h1i
    have hc_in : c ∈ NxQ ∩ NyQ := by rw [hcEq]; simp
    have hcNx : c ∈ NxQ := (Finset.mem_inter.mp hc_in).1
    have hcNy : c ∈ NyQ := (Finset.mem_inter.mp hc_in).2
    have hcQ : c ∈ Q := (Finset.mem_inter.mp hcNx).2
    obtain ⟨a, haEq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hcNx, hNxQ2] : (NxQ.erase c).card = 1)
    obtain ⟨b, hbEq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hcNy, hNyQ2] : (NyQ.erase c).card = 1)
    have ha_m : a ∈ NxQ.erase c := by rw [haEq]; simp
    have hb_m : b ∈ NyQ.erase c := by rw [hbEq]; simp
    have hac : a ≠ c := (Finset.mem_erase.mp ha_m).1
    have haNx : a ∈ NxQ := (Finset.mem_erase.mp ha_m).2
    have hbc : b ≠ c := (Finset.mem_erase.mp hb_m).1
    have hbNy : b ∈ NyQ := (Finset.mem_erase.mp hb_m).2
    have hbNx : b ∉ NxQ := fun h => by
      have : b ∈ NxQ ∩ NyQ := Finset.mem_inter.mpr ⟨h, hbNy⟩; rw [hcEq, Finset.mem_singleton] at this; exact hbc this
    have hab : a ≠ b := fun h => hbNx (h ▸ haNx)
    have haQ : a ∈ Q := (Finset.mem_inter.mp haNx).2
    have hbQ : b ∈ Q := (Finset.mem_inter.mp hbNy).2
    obtain ⟨d, hdEq⟩ := Finset.card_eq_one.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_erase.mpr ⟨hbc, hbQ⟩⟩),
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hac, haQ⟩), Finset.card_erase_of_mem hcQ, hQ4] :
      (((Q.erase c).erase a).erase b).card = 1)
    have hd_m : d ∈ ((Q.erase c).erase a).erase b := by rw [hdEq]; simp
    have hdb : d ≠ b := (Finset.mem_erase.mp hd_m).1
    have hda : d ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hd_m).2).1
    have hdc : d ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hd_m).2).2).1
    have hdQ : d ∈ Q := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hd_m).2).2).2
    have hdNx : d ∉ NxQ := fun h => by
      have : d ∈ NxQ.erase c := Finset.mem_erase.mpr ⟨hdc, h⟩; rw [haEq, Finset.mem_singleton] at this; exact hda this
    have hdNy : d ∉ NyQ := fun h => by
      have : d ∈ NyQ.erase c := Finset.mem_erase.mpr ⟨hdc, h⟩; rw [hbEq, Finset.mem_singleton] at this; exact hdb this
    have hQeq : ({c, d, a, b} : Finset V) = Q := Finset.eq_of_subset_of_card_le
      (fun v hv => by simp at hv; rcases hv with h | h | h | h <;> rw [h] <;> assumption)
      (by rw [Finset.card_insert_of_notMem (by simp [hdc.symm, hac.symm, hbc.symm]),
              Finset.card_insert_of_notMem (by simp [hda, hdb]), Finset.card_pair hab, hQ4])
    have hc_deg0 : (G.neighborFinset c ∩ Q).card = 0 := by have := hdegQ_in c hcQ; rw [if_pos hcNx, if_pos hcNy] at this; omega
    have hd_deg2 : (G.neighborFinset d ∩ Q).card = 2 := by have := hdegQ_in d hdQ; rw [if_neg hdNx, if_neg hdNy] at this; omega
    have hNd : G.neighborFinset d ∩ Q = {a, b} := Finset.eq_of_subset_of_card_le
      (fun u hu => by
        have hdu := (G.mem_neighborFinset d u).mp (Finset.mem_inter.mp hu).1
        have huQ := (Finset.mem_inter.mp hu).2; rw [← hQeq] at huQ; simp at huQ
        rcases huQ with h | h | h | h
        · exfalso
          have hc_in' : d ∈ G.neighborFinset c ∩ Q := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset c d).mpr (h ▸ hdu).symm, hdQ⟩
          rw [Finset.card_eq_zero] at hc_deg0; rw [hc_deg0] at hc_in'; exact Finset.notMem_empty d hc_in'
        · exact absurd (h ▸ hdu) (G.loopless.irrefl d)
        · simp [h]
        · simp [h])
      (by rw [Finset.card_pair hab, hd_deg2])
    have hda_a : G.Adj d a := (G.mem_neighborFinset d a).mp (Finset.mem_inter.mp (by rw [hNd]; simp)).1
    have hdb_a : G.Adj d b := (G.mem_neighborFinset d b).mp (Finset.mem_inter.mp (by rw [hNd]; simp)).1
    have hxc_a : G.Adj x c := (G.mem_neighborFinset x c).mp (Finset.mem_inter.mp hcNx).1
    have hyc_a : G.Adj y c := (G.mem_neighborFinset y c).mp (Finset.mem_inter.mp hcNy).1
    have hxa_a : G.Adj x a := (G.mem_neighborFinset x a).mp (Finset.mem_inter.mp haNx).1
    have hyb_a : G.Adj y b := (G.mem_neighborFinset y b).mp (Finset.mem_inter.mp hbNy).1
    obtain ⟨u, v, hu_cd, hv_ab, hcr⟩ := hex_cross_bip c d a b hQeq hac.symm hbc.symm hab
    rcases hu_cd with hu | hu <;> rcases hv_ab with hv | hv <;> rw [hu, hv] at hcr
    · exact hpack_undir c x y b d a
        (by simp [(hne_x c hcQ).symm, (hne_y c hcQ).symm, hbc.symm, hdc.symm, hac.symm, hxy, hne_x b hbQ, hne_x d hdQ, hne_x a haQ, hne_y b hbQ, hne_y d hdQ, hne_y a haQ, hdb.symm, hab.symm, hda])
        ⟨hQsub hcQ, hxS, hyS, hQsub hbQ, hQsub hdQ, hQsub haQ⟩ hcr hxc_a.symm hxy_a hyb_a hdb_a.symm hda_a
    · exact hpack_undir c y x a d b
        (by simp [(hne_y c hcQ).symm, (hne_x c hcQ).symm, hac.symm, hdc.symm, hbc.symm, hxy.symm, hne_y a haQ, hne_y d hdQ, hne_y b hbQ, hne_x a haQ, hne_x d hdQ, hne_x b hbQ, hda.symm, hab, hdb])
        ⟨hQsub hcQ, hyS, hxS, hQsub haQ, hQsub hdQ, hQsub hbQ⟩ hcr hyc_a.symm hxy_a.symm hxa_a hda_a.symm hdb_a
    · exact hpack_undir d b y c x a
        (by simp [hdb, (hne_y d hdQ).symm, hdc, (hne_x d hdQ).symm, hda, (hne_y b hbQ).symm, hbc, (hne_x b hbQ).symm, hab.symm, hne_y c hcQ, hxy.symm, hne_y a haQ, (hne_x c hcQ).symm, hac.symm, hne_x a haQ])
        ⟨hQsub hdQ, hQsub hbQ, hyS, hQsub hcQ, hxS, hQsub haQ⟩ hcr hdb_a hyb_a.symm hyc_a hxc_a.symm hxa_a
    · exact hpack_undir d a x c y b
        (by simp [hda, (hne_x d hdQ).symm, hdc, (hne_y d hdQ).symm, hdb, (hne_x a haQ).symm, hac, (hne_y a haQ).symm, hab, hne_x c hcQ, hxy, hne_x b hbQ, (hne_y c hcQ).symm, hbc.symm, hne_y b hbQ])
        ⟨hQsub hdQ, hQsub haQ, hxS, hQsub hcQ, hyS, hQsub hbQ⟩ hcr hda_a hxa_a.symm hxc_a hyc_a.symm hyb_a
  · have hdisj : Disjoint NxQ NyQ := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0i)
    obtain ⟨a₁, a₂, ha12, hNxEq⟩ := Finset.card_eq_two.mp hNxQ2
    obtain ⟨b₁, b₂, hb12, hNyEq⟩ := Finset.card_eq_two.mp hNyQ2
    have ha1Nx : a₁ ∈ NxQ := by dsimp [NxQ]; rw [hNxEq]; simp
    have ha2Nx : a₂ ∈ NxQ := by dsimp [NxQ]; rw [hNxEq]; simp
    have hb1Ny : b₁ ∈ NyQ := by dsimp [NyQ]; rw [hNyEq]; simp
    have hb2Ny : b₂ ∈ NyQ := by dsimp [NyQ]; rw [hNyEq]; simp
    have ha1Q : a₁ ∈ Q := (Finset.mem_inter.mp ha1Nx).2
    have ha2Q : a₂ ∈ Q := (Finset.mem_inter.mp ha2Nx).2
    have hb1Q : b₁ ∈ Q := (Finset.mem_inter.mp hb1Ny).2
    have hb2Q : b₂ ∈ Q := (Finset.mem_inter.mp hb2Ny).2
    have ha1b1 : a₁ ≠ b₁ := fun h => Finset.disjoint_left.mp hdisj ha1Nx (h ▸ hb1Ny)
    have ha1b2 : a₁ ≠ b₂ := fun h => Finset.disjoint_left.mp hdisj ha1Nx (h ▸ hb2Ny)
    have ha2b1 : a₂ ≠ b₁ := fun h => Finset.disjoint_left.mp hdisj ha2Nx (h ▸ hb1Ny)
    have ha2b2 : a₂ ≠ b₂ := fun h => Finset.disjoint_left.mp hdisj ha2Nx (h ▸ hb2Ny)
    have hQeq : ({a₁, a₂, b₁, b₂} : Finset V) = Q := Finset.eq_of_subset_of_card_le
      (fun v hv => by simp at hv; rcases hv with h | h | h | h <;> rw [h] <;> assumption)
      (by rw [Finset.card_insert_of_notMem (by simp [ha12, ha1b1, ha1b2]),
              Finset.card_insert_of_notMem (by simp [ha2b1, ha2b2]), Finset.card_pair hb12, hQ4])
    have hQdeg1 : ∀ v ∈ Q, (G.neighborFinset v ∩ Q).card = 1 := fun v hvQ => by
      have hv' := hvQ; rw [← hQeq] at hv'; simp at hv'
      rcases hv' with rfl | rfl | rfl | rfl
      · have := hdegQ_in v hvQ; rw [if_pos ha1Nx, if_neg (Finset.disjoint_left.mp hdisj ha1Nx)] at this; omega
      · have := hdegQ_in v hvQ; rw [if_pos ha2Nx, if_neg (Finset.disjoint_left.mp hdisj ha2Nx)] at this; omega
      · have := hdegQ_in v hvQ; rw [if_neg (Finset.disjoint_right.mp hdisj hb1Ny), if_pos hb1Ny] at this; omega
      · have := hdegQ_in v hvQ; rw [if_neg (Finset.disjoint_right.mp hdisj hb2Ny), if_pos hb2Ny] at this; omega
    have hxa1 : G.Adj x a₁ := (G.mem_neighborFinset x a₁).mp (Finset.mem_inter.mp ha1Nx).1
    have hxa2 : G.Adj x a₂ := (G.mem_neighborFinset x a₂).mp (Finset.mem_inter.mp ha2Nx).1
    have hyb1 : G.Adj y b₁ := (G.mem_neighborFinset y b₁).mp (Finset.mem_inter.mp hb1Ny).1
    have hyb2 : G.Adj y b₂ := (G.mem_neighborFinset y b₂).mp (Finset.mem_inter.mp hb2Ny).1
    obtain ⟨m₁, hm₁⟩ := Finset.card_eq_one.mp (hQdeg1 a₁ ha1Q)
    have hm1_in : m₁ ∈ G.neighborFinset a₁ ∩ Q := by rw [hm₁]; simp
    have ha1m1 : G.Adj a₁ m₁ := (G.mem_neighborFinset a₁ m₁).mp (Finset.mem_inter.mp hm1_in).1
    have hm1Q : m₁ ∈ Q := (Finset.mem_inter.mp hm1_in).2
    rw [← hQeq] at hm1Q; simp at hm1Q
    obtain ⟨u, v, hu_a, hv_b, hcr⟩ := hex_cross_bip a₁ a₂ b₁ b₂ hQeq ha1b1 ha1b2 hb12
    rcases hm1Q with hm | hm | hm | hm
    · rw [hm] at ha1m1; exact absurd ha1m1 (G.loopless.irrefl a₁)
    · have ha1a2 : G.Adj a₁ a₂ := hm ▸ ha1m1
      have hb1b2 : G.Adj b₁ b₂ := by
        obtain ⟨m, hm'⟩ := Finset.card_eq_one.mp (hQdeg1 b₁ hb1Q)
        have hm_in : m ∈ G.neighborFinset b₁ ∩ Q := by rw [hm']; simp
        have hb1m : G.Adj b₁ m := (G.mem_neighborFinset b₁ m).mp (Finset.mem_inter.mp hm_in).1
        have hmQ : m ∈ Q := (Finset.mem_inter.mp hm_in).2; rw [← hQeq] at hmQ; simp at hmQ
        rcases hmQ with h | h | h | h
        · exfalso
          have : b₁ ∈ G.neighborFinset a₁ ∩ Q := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a₁ b₁).mpr (h ▸ hb1m).symm, hb1Q⟩
          rw [hm₁, Finset.mem_singleton] at this; exact ha2b1 (hm.symm.trans this.symm)
        · exfalso
          have ha2_eq : G.neighborFinset a₂ ∩ Q = {a₁} := (Finset.eq_of_subset_of_card_le
            (by rw [Finset.singleton_subset_iff]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a₂ a₁).mpr ha1a2.symm, ha1Q⟩)
            (by rw [Finset.card_singleton, hQdeg1 a₂ ha2Q])).symm
          have : b₁ ∈ G.neighborFinset a₂ ∩ Q := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a₂ b₁).mpr (h ▸ hb1m).symm, hb1Q⟩
          rw [ha2_eq, Finset.mem_singleton] at this; exact ha1b1 this.symm
        · rw [h] at hb1m; exact absurd hb1m (G.loopless.irrefl b₁)
        · exact h ▸ hb1m
      rcases hu_a with hu | hu <;> rcases hv_b with hv | hv <;> rw [hu, hv] at hcr
      · exact hpack_undir a₁ a₂ x y b₂ b₁
          (by simp [ha12, (hne_x a₁ ha1Q).symm, (hne_y a₁ ha1Q).symm, ha1b2, ha1b1, (hne_x a₂ ha2Q).symm, (hne_y a₂ ha2Q).symm, ha2b2, ha2b1, hxy, hne_x b₂ hb2Q, hne_x b₁ hb1Q, hne_y b₂ hb2Q, hne_y b₁ hb1Q, hb12.symm])
          ⟨hQsub ha1Q, hQsub ha2Q, hxS, hyS, hQsub hb2Q, hQsub hb1Q⟩ hcr ha1a2 hxa2.symm hxy_a hyb2 hb1b2.symm
      · exact hpack_undir a₁ a₂ x y b₁ b₂
          (by simp [ha12, (hne_x a₁ ha1Q).symm, (hne_y a₁ ha1Q).symm, ha1b1, ha1b2, (hne_x a₂ ha2Q).symm, (hne_y a₂ ha2Q).symm, ha2b1, ha2b2, hxy, hne_x b₁ hb1Q, hne_x b₂ hb2Q, hne_y b₁ hb1Q, hne_y b₂ hb2Q, hb12])
          ⟨hQsub ha1Q, hQsub ha2Q, hxS, hyS, hQsub hb1Q, hQsub hb2Q⟩ hcr ha1a2 hxa2.symm hxy_a hyb1 hb1b2
      · exact hpack_undir a₂ a₁ x y b₂ b₁
          (by simp [ha12.symm, (hne_x a₂ ha2Q).symm, (hne_y a₂ ha2Q).symm, ha2b2, ha2b1, (hne_x a₁ ha1Q).symm, (hne_y a₁ ha1Q).symm, ha1b2, ha1b1, hxy, hne_x b₂ hb2Q, hne_x b₁ hb1Q, hne_y b₂ hb2Q, hne_y b₁ hb1Q, hb12.symm])
          ⟨hQsub ha2Q, hQsub ha1Q, hxS, hyS, hQsub hb2Q, hQsub hb1Q⟩ hcr ha1a2.symm hxa1.symm hxy_a hyb2 hb1b2.symm
      · exact hpack_undir a₂ a₁ x y b₁ b₂
          (by simp [ha12.symm, (hne_x a₂ ha2Q).symm, (hne_y a₂ ha2Q).symm, ha2b1, ha2b2, (hne_x a₁ ha1Q).symm, (hne_y a₁ ha1Q).symm, ha1b1, ha1b2, hxy, hne_x b₁ hb1Q, hne_x b₂ hb2Q, hne_y b₁ hb1Q, hne_y b₂ hb2Q, hb12])
          ⟨hQsub ha2Q, hQsub ha1Q, hxS, hyS, hQsub hb1Q, hQsub hb2Q⟩ hcr ha1a2.symm hxa1.symm hxy_a hyb1 hb1b2
    · have ha1b1_a : G.Adj a₁ b₁ := hm ▸ ha1m1
      have ha2b2_a : G.Adj a₂ b₂ := by
        obtain ⟨m, hm'⟩ := Finset.card_eq_one.mp (hQdeg1 a₂ ha2Q)
        have hm_in : m ∈ G.neighborFinset a₂ ∩ Q := by rw [hm']; simp
        have ha2m : G.Adj a₂ m := (G.mem_neighborFinset a₂ m).mp (Finset.mem_inter.mp hm_in).1
        have hmQ : m ∈ Q := (Finset.mem_inter.mp hm_in).2; rw [← hQeq] at hmQ; simp at hmQ
        rcases hmQ with h | h | h | h
        · exfalso
          have : a₂ ∈ G.neighborFinset a₁ ∩ Q := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a₁ a₂).mpr (h ▸ ha2m).symm, ha2Q⟩
          rw [hm₁, Finset.mem_singleton] at this; exact ha2b1 (this.trans hm)
        · rw [h] at ha2m; exact absurd ha2m (G.loopless.irrefl a₂)
        · exfalso
          have hb1_eq : G.neighborFinset b₁ ∩ Q = {a₁} := (Finset.eq_of_subset_of_card_le
            (by rw [Finset.singleton_subset_iff]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b₁ a₁).mpr ha1b1_a.symm, ha1Q⟩)
            (by rw [Finset.card_singleton, hQdeg1 b₁ hb1Q])).symm
          have : a₂ ∈ G.neighborFinset b₁ ∩ Q := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b₁ a₂).mpr (h ▸ ha2m).symm, ha2Q⟩
          rw [hb1_eq, Finset.mem_singleton] at this; exact ha12 this.symm
        · exact h ▸ ha2m
      rcases hu_a with hu | hu <;> rcases hv_b with hv | hv <;> rw [hu, hv] at hcr
      · exact hpack_undir a₁ x a₂ b₂ y b₁
          (by simp [(hne_x a₁ ha1Q).symm, ha12, ha1b2, (hne_y a₁ ha1Q).symm, ha1b1, hne_x a₂ ha2Q, hne_x b₂ hb2Q, hxy, hne_x b₁ hb1Q, ha2b2, (hne_y a₂ ha2Q).symm, ha2b1, (hne_y b₂ hb2Q).symm, hb12.symm, hne_y b₁ hb1Q])
          ⟨hQsub ha1Q, hxS, hQsub ha2Q, hQsub hb2Q, hyS, hQsub hb1Q⟩ hcr hxa1.symm hxa2 ha2b2_a hyb2.symm hyb1
      · exact hpack_undir a₁ b₁ y x a₂ b₂
          (by simp [ha1b1, (hne_y a₁ ha1Q).symm, (hne_x a₁ ha1Q).symm, ha12, ha1b2, (hne_y b₁ hb1Q).symm, (hne_x b₁ hb1Q).symm, ha2b1.symm, hb12, hxy.symm, hne_y a₂ ha2Q, hne_y b₂ hb2Q, hne_x a₂ ha2Q, hne_x b₂ hb2Q, ha2b2])
          ⟨hQsub ha1Q, hQsub hb1Q, hyS, hxS, hQsub ha2Q, hQsub hb2Q⟩ hcr ha1b1_a hyb1.symm hxy_a.symm hxa2 ha2b2_a
      · exact hpack_undir a₂ b₂ y x a₁ b₁
          (by simp [ha2b2, (hne_y a₂ ha2Q).symm, (hne_x a₂ ha2Q).symm, ha12.symm, ha2b1, (hne_y b₂ hb2Q).symm, (hne_x b₂ hb2Q).symm, ha1b2.symm, hb12.symm, hxy.symm, hne_y a₁ ha1Q, hne_y b₁ hb1Q, hne_x a₁ ha1Q, hne_x b₁ hb1Q, ha1b1])
          ⟨hQsub ha2Q, hQsub hb2Q, hyS, hxS, hQsub ha1Q, hQsub hb1Q⟩ hcr ha2b2_a hyb2.symm hxy_a.symm hxa1 ha1b1_a
      · exact hpack_undir a₂ x a₁ b₁ y b₂
          (by simp [(hne_x a₂ ha2Q).symm, ha12.symm, ha2b1, (hne_y a₂ ha2Q).symm, ha2b2, hne_x a₁ ha1Q, hne_x b₁ hb1Q, hxy, hne_x b₂ hb2Q, ha1b1, (hne_y a₁ ha1Q).symm, ha1b2, (hne_y b₁ hb1Q).symm, hb12, hne_y b₂ hb2Q])
          ⟨hQsub ha2Q, hxS, hQsub ha1Q, hQsub hb1Q, hyS, hQsub hb2Q⟩ hcr hxa2.symm hxa1 ha1b1_a hyb1.symm hyb2
    · have ha1b2_a : G.Adj a₁ b₂ := hm ▸ ha1m1
      have ha2b1_a : G.Adj a₂ b₁ := by
        obtain ⟨m, hm'⟩ := Finset.card_eq_one.mp (hQdeg1 a₂ ha2Q)
        have hm_in : m ∈ G.neighborFinset a₂ ∩ Q := by rw [hm']; simp
        have ha2m : G.Adj a₂ m := (G.mem_neighborFinset a₂ m).mp (Finset.mem_inter.mp hm_in).1
        have hmQ : m ∈ Q := (Finset.mem_inter.mp hm_in).2; rw [← hQeq] at hmQ; simp at hmQ
        rcases hmQ with h | h | h | h
        · exfalso
          have : a₂ ∈ G.neighborFinset a₁ ∩ Q := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a₁ a₂).mpr (h ▸ ha2m).symm, ha2Q⟩
          rw [hm₁, Finset.mem_singleton] at this; exact ha2b2 (this.trans hm)
        · rw [h] at ha2m; exact absurd ha2m (G.loopless.irrefl a₂)
        · exact h ▸ ha2m
        · exfalso
          have hb2_eq : G.neighborFinset b₂ ∩ Q = {a₁} := (Finset.eq_of_subset_of_card_le
            (by rw [Finset.singleton_subset_iff]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b₂ a₁).mpr ha1b2_a.symm, ha1Q⟩)
            (by rw [Finset.card_singleton, hQdeg1 b₂ hb2Q])).symm
          have : a₂ ∈ G.neighborFinset b₂ ∩ Q := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b₂ a₂).mpr (h ▸ ha2m).symm, ha2Q⟩
          rw [hb2_eq, Finset.mem_singleton] at this; exact ha12 this.symm
      rcases hu_a with hu | hu <;> rcases hv_b with hv | hv <;> rw [hu, hv] at hcr
      · exact hpack_undir a₁ b₂ y x a₂ b₁
          (by simp [ha1b2, (hne_y a₁ ha1Q).symm, (hne_x a₁ ha1Q).symm, ha12, ha1b1, (hne_y b₂ hb2Q).symm, (hne_x b₂ hb2Q).symm, ha2b2.symm, hb12.symm, hxy.symm, hne_y a₂ ha2Q, hne_y b₁ hb1Q, hne_x a₂ ha2Q, hne_x b₁ hb1Q, ha2b1])
          ⟨hQsub ha1Q, hQsub hb2Q, hyS, hxS, hQsub ha2Q, hQsub hb1Q⟩ hcr ha1b2_a hyb2.symm hxy_a.symm hxa2 ha2b1_a
      · exact hpack_undir a₁ x a₂ b₁ y b₂
          (by simp [(hne_x a₁ ha1Q).symm, ha12, ha1b1, (hne_y a₁ ha1Q).symm, ha1b2, hne_x a₂ ha2Q, hne_x b₁ hb1Q, hxy, hne_x b₂ hb2Q, ha2b1, (hne_y a₂ ha2Q).symm, ha2b2, (hne_y b₁ hb1Q).symm, hb12, hne_y b₂ hb2Q])
          ⟨hQsub ha1Q, hxS, hQsub ha2Q, hQsub hb1Q, hyS, hQsub hb2Q⟩ hcr hxa1.symm hxa2 ha2b1_a hyb1.symm hyb2
      · exact hpack_undir a₂ x a₁ b₂ y b₁
          (by simp [(hne_x a₂ ha2Q).symm, ha12.symm, ha2b2, (hne_y a₂ ha2Q).symm, ha2b1, hne_x a₁ ha1Q, hne_x b₂ hb2Q, hxy, hne_x b₁ hb1Q, ha1b2, (hne_y a₁ ha1Q).symm, ha1b1, (hne_y b₂ hb2Q).symm, hb12.symm, hne_y b₁ hb1Q])
          ⟨hQsub ha2Q, hxS, hQsub ha1Q, hQsub hb2Q, hyS, hQsub hb1Q⟩ hcr hxa2.symm hxa1 ha1b2_a hyb2.symm hyb1
      · exact hpack_undir a₂ b₁ y x a₁ b₂
          (by simp [ha2b1, (hne_y a₂ ha2Q).symm, (hne_x a₂ ha2Q).symm, ha12.symm, ha2b2, (hne_y b₁ hb1Q).symm, (hne_x b₁ hb1Q).symm, ha1b1.symm, hb12, hxy.symm, hne_y a₁ ha1Q, hne_y b₂ hb2Q, hne_x a₁ ha1Q, hne_x b₂ hb2Q, ha1b2])
          ⟨hQsub ha2Q, hQsub hb1Q, hyS, hxS, hQsub ha1Q, hQsub hb2Q⟩ hcr ha2b1_a hyb1.symm hxy_a.symm hxa1 ha1b2_a

/-- Helper for `hamPath_S6_four_stubs_s3`: Case B (`{e₁, e₂} ∩ {f₁, f₂} = ∅`, `x ≁ y`). -/
private lemma hamPath_S6_four_stubs_caseB1 (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (hS6 : S.card = 6) {e₁ e₂ f₁ f₂ x y : V}
    (Q : Finset V) (hQ_def : Q = {e₁, e₂, f₁, f₂}) (hQ4 : Q.card = 4) (hQsub : Q ⊆ S)
    (hxS : x ∈ S) (hyS : y ∈ S) (hxQ : x ∉ Q) (hyQ : y ∉ Q) (hxy : x ≠ y)
    (hNxQ3 : (G.neighborFinset x ∩ Q).card = 3) (hNyQ3 : (G.neighborFinset y ∩ Q).card = 3)
    (hdegQ_in : ∀ v ∈ Q, (G.neighborFinset v ∩ Q).card +
      (if v ∈ G.neighborFinset x ∩ Q then 1 else 0) + (if v ∈ G.neighborFinset y ∩ Q then 1 else 0) = 2) :
    ∃ P : PathVec G 5, (∀ w, (∃ i, P.f i = w) ↔ w ∈ S) ∧
      (P.f 0 = e₁ ∨ P.f 0 = e₂) ∧ (P.f (Fin.last 5) = f₁ ∨ P.f (Fin.last 5) = f₂) := by
  let NxQ := G.neighborFinset x ∩ Q
  let NyQ := G.neighborFinset y ∩ Q
  have hne_x : ∀ w ∈ Q, x ≠ w := fun w hw h => hxQ (h ▸ hw)
  have hne_y : ∀ w ∈ Q, y ≠ w := fun w hw h => hyQ (h ▸ hw)
  have hpack_undir : ∀ a0 a1 a2 a3 a4 a5 : V, [a0, a1, a2, a3, a4, a5].Nodup →
      (a0 ∈ S ∧ a1 ∈ S ∧ a2 ∈ S ∧ a3 ∈ S ∧ a4 ∈ S ∧ a5 ∈ S) →
      (((a0 = e₁ ∨ a0 = e₂) ∧ (a5 = f₁ ∨ a5 = f₂)) ∨ ((a5 = e₁ ∨ a5 = e₂) ∧ (a0 = f₁ ∨ a0 = f₂))) →
      G.Adj a0 a1 → G.Adj a1 a2 → G.Adj a2 a3 → G.Adj a3 a4 → G.Adj a4 a5 →
      ∃ P : PathVec G 5, (∀ v, (∃ i, P.f i = v) ↔ v ∈ S) ∧
        (P.f 0 = e₁ ∨ P.f 0 = e₂) ∧ (P.f (Fin.last 5) = f₁ ∨ P.f (Fin.last 5) = f₂) := by
    intro a0 a1 a2 a3 a4 a5 hnd hsub hboth h01 h12 h23 h34 h45
    obtain ⟨P, hPmem, hP0, hPl⟩ := mkPathVec5_of_6 hS6 a0 a1 a2 a3 a4 a5 hnd hsub h01 h12 h23 h34 h45
    rcases hboth with ⟨hh, hl⟩ | ⟨hh, hl⟩
    · exact ⟨P, hPmem, hP0.symm ▸ hh, hPl.symm ▸ hl⟩
    · obtain ⟨P', hP'mem, hP'0, hP'l⟩ := rev_pathVec_mem P hPmem
      exact ⟨P', hP'mem, (hP'0.trans hPl).symm ▸ hh, (hP'l.trans hP0).symm ▸ hl⟩
  have hex_cross_bip : ∀ a b c d : V, ({a, b, c, d} : Finset V) = Q →
      a ≠ c → a ≠ d → c ≠ d →
      ∃ u v : V, (u = a ∨ u = b) ∧ (v = c ∨ v = d) ∧
        (((u = e₁ ∨ u = e₂) ∧ (v = f₁ ∨ v = f₂)) ∨ ((v = e₁ ∨ v = e₂) ∧ (u = f₁ ∨ u = f₂))) := by
    intro a b c d hEq hac had hcd
    have haQ : a ∈ Q := by rw [← hEq]; simp
    have hcQ : c ∈ Q := by rw [← hEq]; simp
    have hdQ : d ∈ Q := by rw [← hEq]; simp
    by_cases h1 : ((a = e₁ ∨ a = e₂) ∧ (c = f₁ ∨ c = f₂)) ∨ ((c = e₁ ∨ c = e₂) ∧ (a = f₁ ∨ a = f₂))
    · exact ⟨a, c, Or.inl rfl, Or.inl rfl, h1⟩
    by_cases h2' : ((a = e₁ ∨ a = e₂) ∧ (d = f₁ ∨ d = f₂)) ∨ ((d = e₁ ∨ d = e₂) ∧ (a = f₁ ∨ a = f₂))
    · exact ⟨a, d, Or.inl rfl, Or.inr rfl, h2'⟩
    exfalso
    have hside : ∀ u ∈ Q, (u = e₁ ∨ u = e₂) ∨ (u = f₁ ∨ u = f₂) := fun u hu => by rw [hQ_def] at hu; simp at hu; tauto
    rcases hside a haQ with haE | haF
    · have hcE := (hside c hcQ).resolve_right (fun hcF => h1 (Or.inl ⟨haE, hcF⟩))
      have hdE := (hside d hdQ).resolve_right (fun hdF => h2' (Or.inl ⟨haE, hdF⟩))
      rcases haE with rfl | rfl <;> rcases hcE with hc | hc <;> rcases hdE with hd | hd
      · exact hac hc.symm
      · exact hac hc.symm
      · exact had hd.symm
      · exact hcd (hc.trans hd.symm)
      · exact hcd (hc.trans hd.symm)
      · exact had hd.symm
      · exact hac hc.symm
      · exact hac hc.symm
    · have hcF := (hside c hcQ).resolve_left (fun hcE => h1 (Or.inr ⟨hcE, haF⟩))
      have hdF := (hside d hdQ).resolve_left (fun hdE => h2' (Or.inr ⟨hdE, haF⟩))
      rcases haF with rfl | rfl <;> rcases hcF with hc | hc <;> rcases hdF with hd | hd
      · exact hac hc.symm
      · exact hac hc.symm
      · exact had hd.symm
      · exact hcd (hc.trans hd.symm)
      · exact hcd (hc.trans hd.symm)
      · exact had hd.symm
      · exact hac hc.symm
      · exact hac hc.symm
  obtain ⟨q, hqEq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hQ4, hNxQ3] : (Q \ NxQ).card = 1)
  obtain ⟨p, hpEq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hQ4, hNyQ3] : (Q \ NyQ).card = 1)
  have hq_in : q ∈ Q \ NxQ := by rw [hqEq]; simp
  have hp_in : p ∈ Q \ NyQ := by rw [hpEq]; simp
  have hqQ : q ∈ Q := (Finset.mem_sdiff.mp hq_in).1
  have hq_nNx : q ∉ NxQ := (Finset.mem_sdiff.mp hq_in).2
  have hpQ : p ∈ Q := (Finset.mem_sdiff.mp hp_in).1
  have hp_nNy : p ∉ NyQ := (Finset.mem_sdiff.mp hp_in).2
  have hpq : p ≠ q := by
    intro heq
    have hp2 : (G.neighborFinset p ∩ Q).card = 2 := by
      have := hdegQ_in p hpQ; rw [if_neg (heq ▸ hq_nNx), if_neg hp_nNy] at this; omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset p ∩ Q).card)
    have hpu := (G.mem_neighborFinset p u).mp (Finset.mem_inter.mp hu).1
    have huQ := (Finset.mem_inter.mp hu).2
    have huNx : u ∈ NxQ := by
      by_contra h; have : u ∈ Q \ NxQ := Finset.mem_sdiff.mpr ⟨huQ, h⟩
      rw [hqEq, Finset.mem_singleton] at this; exact hpu.ne.symm (this.trans heq.symm)
    have huNy : u ∈ NyQ := by
      by_contra h; have : u ∈ Q \ NyQ := Finset.mem_sdiff.mpr ⟨huQ, h⟩
      rw [hpEq, Finset.mem_singleton] at this; exact hpu.ne.symm this
    have := hdegQ_in u huQ; rw [if_pos huNx, if_pos huNy] at this
    have hpos : 1 ≤ (G.neighborFinset u ∩ Q).card :=
      Finset.card_pos.mpr ⟨p, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u p).mpr hpu.symm, hpQ⟩⟩
    omega
  have hpNx : p ∈ NxQ := by
    by_contra h; have : p ∈ Q \ NxQ := Finset.mem_sdiff.mpr ⟨hpQ, h⟩
    rw [hqEq, Finset.mem_singleton] at this; exact hpq this
  have hqNy : q ∈ NyQ := by
    by_contra h; have : q ∈ Q \ NyQ := Finset.mem_sdiff.mpr ⟨hqQ, h⟩
    rw [hpEq, Finset.mem_singleton] at this; exact hpq.symm this
  have h2rs : ((Q.erase p).erase q).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpq.symm, hqQ⟩), Finset.card_erase_of_mem hpQ, hQ4]
  obtain ⟨r, s, hrs, hrsEq⟩ := Finset.card_eq_two.mp h2rs
  have hr_m : r ∈ (Q.erase p).erase q := by rw [hrsEq]; simp
  have hs_m : s ∈ (Q.erase p).erase q := by rw [hrsEq]; simp
  have hrq : r ≠ q := (Finset.mem_erase.mp hr_m).1
  have hrp : r ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hr_m).2).1
  have hrQ : r ∈ Q := (Finset.mem_erase.mp (Finset.mem_erase.mp hr_m).2).2
  have hsq : s ≠ q := (Finset.mem_erase.mp hs_m).1
  have hsp : s ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hs_m).2).1
  have hsQ : s ∈ Q := (Finset.mem_erase.mp (Finset.mem_erase.mp hs_m).2).2
  have hrNx : r ∈ NxQ := by by_contra h; have : r ∈ Q \ NxQ := Finset.mem_sdiff.mpr ⟨hrQ, h⟩; rw [hqEq, Finset.mem_singleton] at this; exact hrq this
  have hrNy : r ∈ NyQ := by by_contra h; have : r ∈ Q \ NyQ := Finset.mem_sdiff.mpr ⟨hrQ, h⟩; rw [hpEq, Finset.mem_singleton] at this; exact hrp this
  have hsNx : s ∈ NxQ := by by_contra h; have : s ∈ Q \ NxQ := Finset.mem_sdiff.mpr ⟨hsQ, h⟩; rw [hqEq, Finset.mem_singleton] at this; exact hsq this
  have hsNy : s ∈ NyQ := by by_contra h; have : s ∈ Q \ NyQ := Finset.mem_sdiff.mpr ⟨hsQ, h⟩; rw [hpEq, Finset.mem_singleton] at this; exact hsp this
  have hQeq : ({p, q, r, s} : Finset V) = Q := Finset.eq_of_subset_of_card_le
    (fun v hv => by simp at hv; rcases hv with h | h | h | h <;> rw [h] <;> assumption)
    (by rw [Finset.card_insert_of_notMem (by simp [hpq, hrp.symm, hsp.symm]),
            Finset.card_insert_of_notMem (by simp [hrq.symm, hsq.symm]), Finset.card_pair hrs, hQ4])
  have hpq_a : G.Adj p q := by
    have hp1 : (G.neighborFinset p ∩ Q).card = 1 := by have := hdegQ_in p hpQ; rw [if_pos hpNx, if_neg hp_nNy] at this; omega
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hp1
    have hu_in : u ∈ G.neighborFinset p ∩ Q := by rw [hu]; simp
    have hpu : G.Adj p u := (G.mem_neighborFinset p u).mp (Finset.mem_inter.mp hu_in).1
    have huQ : u ∈ Q := (Finset.mem_inter.mp hu_in).2; rw [← hQeq] at huQ; simp at huQ
    rcases huQ with h | h | h | h
    · rw [h] at hpu; exact absurd hpu (G.loopless.irrefl p)
    · exact h ▸ hpu
    · exfalso; have := hdegQ_in r hrQ; rw [if_pos hrNx, if_pos hrNy] at this
      have hpos : 1 ≤ (G.neighborFinset r ∩ Q).card := Finset.card_pos.mpr ⟨p, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset r p).mpr (h ▸ hpu).symm, hpQ⟩⟩
      omega
    · exfalso; have := hdegQ_in s hsQ; rw [if_pos hsNx, if_pos hsNy] at this
      have hpos : 1 ≤ (G.neighborFinset s ∩ Q).card := Finset.card_pos.mpr ⟨p, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s p).mpr (h ▸ hpu).symm, hpQ⟩⟩
      omega
  have hxp : G.Adj x p := (G.mem_neighborFinset x p).mp (Finset.mem_inter.mp hpNx).1
  have hxr : G.Adj x r := (G.mem_neighborFinset x r).mp (Finset.mem_inter.mp hrNx).1
  have hxs : G.Adj x s := (G.mem_neighborFinset x s).mp (Finset.mem_inter.mp hsNx).1
  have hyq : G.Adj y q := (G.mem_neighborFinset y q).mp (Finset.mem_inter.mp hqNy).1
  have hyr : G.Adj y r := (G.mem_neighborFinset y r).mp (Finset.mem_inter.mp hrNy).1
  have hys : G.Adj y s := (G.mem_neighborFinset y s).mp (Finset.mem_inter.mp hsNy).1
  obtain ⟨u, v, hu_pq, hv_rs, hcr⟩ := hex_cross_bip p q r s hQeq hrp.symm hsp.symm hrs
  rcases hu_pq with hu | hu <;> rcases hv_rs with hv | hv <;> rw [hu, hv] at hcr
  · exact hpack_undir p q y s x r
      (by simp [hpq, (hne_y p hpQ).symm, hsp.symm, (hne_x p hpQ).symm, hrp.symm, (hne_y q hqQ).symm, hsq.symm, (hne_x q hqQ).symm, hrq.symm, hne_y s hsQ, hxy.symm, hne_y r hrQ, (hne_x s hsQ).symm, hrs.symm, hne_x r hrQ])
      ⟨hQsub hpQ, hQsub hqQ, hyS, hQsub hsQ, hxS, hQsub hrQ⟩ hcr hpq_a hyq.symm hys hxs.symm hxr
  · exact hpack_undir p q y r x s
      (by simp [hpq, (hne_y p hpQ).symm, hrp.symm, (hne_x p hpQ).symm, hsp.symm, (hne_y q hqQ).symm, hrq.symm, (hne_x q hqQ).symm, hsq.symm, hne_y r hrQ, hxy.symm, hne_y s hsQ, (hne_x r hrQ).symm, hrs, hne_x s hsQ])
      ⟨hQsub hpQ, hQsub hqQ, hyS, hQsub hrQ, hxS, hQsub hsQ⟩ hcr hpq_a hyq.symm hyr hxr.symm hxs
  · exact hpack_undir q p x s y r
      (by simp [hpq.symm, (hne_x q hqQ).symm, hsq.symm, (hne_y q hqQ).symm, hrq.symm, (hne_x p hpQ).symm, hsp.symm, (hne_y p hpQ).symm, hrp.symm, hne_x s hsQ, hxy, hne_x r hrQ, (hne_y s hsQ).symm, hrs.symm, hne_y r hrQ])
      ⟨hQsub hqQ, hQsub hpQ, hxS, hQsub hsQ, hyS, hQsub hrQ⟩ hcr hpq_a.symm hxp.symm hxs hys.symm hyr
  · exact hpack_undir q p x r y s
      (by simp [hpq.symm, (hne_x q hqQ).symm, hrq.symm, (hne_y q hqQ).symm, hsq.symm, (hne_x p hpQ).symm, hrp.symm, (hne_y p hpQ).symm, hsp.symm, hne_x r hrQ, hxy, hne_x s hsQ, (hne_y r hrQ).symm, hrs, hne_y s hsQ])
      ⟨hQsub hqQ, hQsub hpQ, hxS, hQsub hrQ, hyS, hQsub hsQ⟩ hcr hpq_a.symm hxp.symm hxr hyr.symm hys

/-- `H₆` (7-edge, 4-stub) Hamiltonian path wrapper combining `caseA`, `caseB1`, `caseB2`. -/
private lemma hamPath_S6_four_stubs_s3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (hS6 : S.card = 6)
    {e₁ e₂ f₁ f₂ : V} (he₁ : e₁ ∈ S) (he₂ : e₂ ∈ S) (hf₁ : f₁ ∈ S) (hf₂ : f₂ ∈ S)
    (he12 : e₁ ≠ e₂) (hf12 : f₁ ≠ f₂)
    (hdeg : ∀ v ∈ S, (G.neighborFinset v ∩ S).card +
      (if v = e₁ then 1 else 0) + (if v = e₂ then 1 else 0) +
      (if v = f₁ then 1 else 0) + (if v = f₂ then 1 else 0) = 3)
    (hconn_S : ∀ u ∈ S, ∀ v ∈ S, ReachIn G S u v) :
    ∃ P : PathVec G 5, (∀ v, (∃ i, P.f i = v) ↔ v ∈ S) ∧
      (P.f 0 = e₁ ∨ P.f 0 = e₂) ∧ (P.f (Fin.last 5) = f₁ ∨ P.f (Fin.last 5) = f₂) := by
  by_cases hover : e₁ = f₁ ∨ e₁ = f₂ ∨ e₂ = f₁ ∨ e₂ = f₂
  · obtain ⟨v, e', f', hvS, he'S, hf'S, hve', hvf', hv_e, hv_f, he'_e, hf'_f, hE_eq, hF_eq⟩ :
        ∃ v e' f' : V, v ∈ S ∧ e' ∈ S ∧ f' ∈ S ∧ v ≠ e' ∧ v ≠ f' ∧
          (v = e₁ ∨ v = e₂) ∧ (v = f₁ ∨ v = f₂) ∧ (e' = e₁ ∨ e' = e₂) ∧ (f' = f₁ ∨ f' = f₂) ∧
          ({e₁, e₂} : Finset V) = {v, e'} ∧ ({f₁, f₂} : Finset V) = {v, f'} := by
      rcases hover with h | h | h | h
      · exact ⟨e₁, e₂, f₂, he₁, he₂, hf₂, he12, h ▸ hf12, Or.inl rfl, Or.inl h, Or.inr rfl, Or.inr rfl, rfl, h ▸ rfl⟩
      · exact ⟨e₁, e₂, f₁, he₁, he₂, hf₁, he12, h ▸ hf12.symm, Or.inl rfl, Or.inr h, Or.inr rfl, Or.inl rfl, rfl, by rw [← h, Finset.pair_comm]⟩
      · exact ⟨e₂, e₁, f₂, he₂, he₁, hf₂, he12.symm, h ▸ hf12, Or.inr rfl, Or.inl h, Or.inl rfl, Or.inr rfl, Finset.pair_comm _ _, h ▸ rfl⟩
      · exact ⟨e₂, e₁, f₁, he₂, he₁, hf₁, he12.symm, h ▸ hf12.symm, Or.inr rfl, Or.inr h, Or.inl rfl, Or.inl rfl, Finset.pair_comm _ _, by rw [← h, Finset.pair_comm]⟩
    have hdeg_rewrite : ∀ w ∈ S, (G.neighborFinset w ∩ S).card +
        (if w = v then 1 else 0) + (if w = e' then 1 else 0) +
        (if w = v then 1 else 0) + (if w = f' then 1 else 0) = 3 := by
      intro w hwS
      have h1 : (if w = e₁ then 1 else 0) + (if w = e₂ then 1 else 0) =
                (if w = v then 1 else 0) + (if w = e' then 1 else 0) := by
        have hm : (w = e₁ ∨ w = e₂) ↔ (w = v ∨ w = e') := by simpa using congrArg (w ∈ ·) hE_eq
        by_cases c1 : w = e₁
        · rw [if_pos c1, if_neg (fun h => he12 (c1.symm.trans h))]
          rcases hm.mp (Or.inl c1) with c3 | c4
          · rw [if_pos c3, if_neg (fun h => hve' (c3.symm.trans h))]
          · rw [if_neg (fun h => hve' (h.symm.trans c4)), if_pos c4]
        · by_cases c2 : w = e₂
          · rw [if_neg c1, if_pos c2]
            rcases hm.mp (Or.inr c2) with c3 | c4
            · rw [if_pos c3, if_neg (fun h => hve' (c3.symm.trans h))]
            · rw [if_neg (fun h => hve' (h.symm.trans c4)), if_pos c4]
          · have hnot : ¬ (w = v ∨ w = e') := fun h => (hm.mpr h).elim c1 c2
            rw [if_neg c1, if_neg c2, if_neg (fun h => hnot (Or.inl h)), if_neg (fun h => hnot (Or.inr h))]
      have h2' : (if w = f₁ then 1 else 0) + (if w = f₂ then 1 else 0) =
                 (if w = v then 1 else 0) + (if w = f' then 1 else 0) := by
        have hm : (w = f₁ ∨ w = f₂) ↔ (w = v ∨ w = f') := by simpa using congrArg (w ∈ ·) hF_eq
        by_cases c1 : w = f₁
        · rw [if_pos c1, if_neg (fun h => hf12 (c1.symm.trans h))]
          rcases hm.mp (Or.inl c1) with c3 | c4
          · rw [if_pos c3, if_neg (fun h => hvf' (c3.symm.trans h))]
          · rw [if_neg (fun h => hvf' (h.symm.trans c4)), if_pos c4]
        · by_cases c2 : w = f₂
          · rw [if_neg c1, if_pos c2]
            rcases hm.mp (Or.inr c2) with c3 | c4
            · rw [if_pos c3, if_neg (fun h => hvf' (c3.symm.trans h))]
            · rw [if_neg (fun h => hvf' (h.symm.trans c4)), if_pos c4]
          · have hnot : ¬ (w = v ∨ w = f') := fun h => (hm.mpr h).elim c1 c2
            rw [if_neg c1, if_neg c2, if_neg (fun h => hnot (Or.inl h)), if_neg (fun h => hnot (Or.inr h))]
      have := hdeg w hwS; omega
    exact hamPath_S6_four_stubs_caseA G S hS6 hvS he'S hf'S hve' hvf' hv_e hv_f he'_e hf'_f hdeg_rewrite hconn_S
  · push Not at hover
    obtain ⟨he1f1, he1f2, he2f1, he2f2⟩ := hover
    let Q : Finset V := {e₁, e₂, f₁, f₂}
    have hQ4 : Q.card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [he12, he1f1, he1f2]),
          Finset.card_insert_of_notMem (by simp [he2f1, he2f2]), Finset.card_pair hf12]
    have hQsub : Q ⊆ S := fun v hv => by simp [Q] at hv; rcases hv with h | h | h | h <;> rw [h] <;> assumption
    have hSQ2 : (S \ Q).card = 2 := by rw [Finset.card_sdiff_of_subset hQsub, hS6, hQ4]
    obtain ⟨x, y, hxy, hSQEq⟩ := Finset.card_eq_two.mp hSQ2
    have hx_in : x ∈ S \ Q := by rw [hSQEq]; simp
    have hy_in : y ∈ S \ Q := by rw [hSQEq]; simp
    have hxS : x ∈ S := (Finset.mem_sdiff.mp hx_in).1
    have hxQ : x ∉ Q := (Finset.mem_sdiff.mp hx_in).2
    have hyS : y ∈ S := (Finset.mem_sdiff.mp hy_in).1
    have hyQ : y ∉ Q := (Finset.mem_sdiff.mp hy_in).2
    have hSeq : S = insert x (insert y Q) := by
      ext v; simp only [Finset.mem_insert]
      constructor
      · intro hvS
        by_cases hvQ : v ∈ Q; · exact Or.inr (Or.inr hvQ)
        have hv' : v ∈ S \ Q := Finset.mem_sdiff.mpr ⟨hvS, hvQ⟩
        rw [hSQEq] at hv'; simp at hv'; tauto
      · rintro (h | h | hvQ); exact h ▸ hxS; exact h ▸ hyS; exact hQsub hvQ
    have hdegQ2 : ∀ v ∈ Q, (G.neighborFinset v ∩ S).card = 2 := by
      intro v hvQ; have := hdeg v (hQsub hvQ)
      simp [Q] at hvQ; rcases hvQ with h | h | h | h <;> rw [h] at this ⊢
      · rw [if_pos rfl, if_neg he12, if_neg he1f1, if_neg he1f2] at this; omega
      · rw [if_neg he12.symm, if_pos rfl, if_neg he2f1, if_neg he2f2] at this; omega
      · rw [if_neg he1f1.symm, if_neg he2f1.symm, if_pos rfl, if_neg hf12] at this; omega
      · rw [if_neg he1f2.symm, if_neg he2f2.symm, if_neg hf12.symm, if_pos rfl] at this; omega
    have hdx3 : (G.neighborFinset x ∩ S).card = 3 := by
      have := hdeg x hxS
      have h1 : x ≠ e₁ ∧ x ≠ e₂ ∧ x ≠ f₁ ∧ x ≠ f₂ := by simpa [Q] using hxQ
      rw [if_neg h1.1, if_neg h1.2.1, if_neg h1.2.2.1, if_neg h1.2.2.2] at this; omega
    have hdy3 : (G.neighborFinset y ∩ S).card = 3 := by
      have := hdeg y hyS
      have h1 : y ≠ e₁ ∧ y ≠ e₂ ∧ y ≠ f₁ ∧ y ≠ f₂ := by simpa [Q] using hyQ
      rw [if_neg h1.1, if_neg h1.2.1, if_neg h1.2.2.1, if_neg h1.2.2.2] at this; omega
    have hdegQ_in : ∀ v ∈ Q, (G.neighborFinset v ∩ Q).card +
        (if v ∈ G.neighborFinset x ∩ Q then 1 else 0) + (if v ∈ G.neighborFinset y ∩ Q then 1 else 0) = 2 := by
      intro v hvQ
      have hv2 := hdegQ2 v hvQ
      have hpart : G.neighborFinset v ∩ S = (G.neighborFinset v ∩ Q) ∪ (G.neighborFinset v ∩ {x, y}) := by
        ext u; simp only [Finset.mem_inter, Finset.mem_union, hSeq, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h | h | huQ⟩; exact Or.inr ⟨h1, Or.inl h⟩; exact Or.inr ⟨h1, Or.inr h⟩; exact Or.inl ⟨h1, huQ⟩
        · rintro (⟨h1, huQ⟩ | ⟨h1, h | h⟩); exact ⟨h1, Or.inr (Or.inr huQ)⟩; exact ⟨h1, Or.inl h⟩; exact ⟨h1, Or.inr (Or.inl h)⟩
      have hdisj : Disjoint (G.neighborFinset v ∩ Q) (G.neighborFinset v ∩ {x, y}) :=
        Finset.disjoint_left.mpr fun u hu1 hu2 => by
          rcases Finset.mem_insert.mp (Finset.mem_inter.mp hu2).2 with h | h'
          · exact hxQ (h ▸ (Finset.mem_inter.mp hu1).2)
          · exact hyQ ((Finset.mem_singleton.mp h') ▸ (Finset.mem_inter.mp hu1).2)
      rw [hpart, Finset.card_union_of_disjoint hdisj] at hv2
      have hxy_c : (G.neighborFinset v ∩ {x, y}).card =
          (if v ∈ G.neighborFinset x ∩ Q then 1 else 0) + (if v ∈ G.neighborFinset y ∩ Q then 1 else 0) := by
        have h1 : x ∈ G.neighborFinset v ∩ {x, y} ↔ v ∈ G.neighborFinset x ∩ Q := by simp [SimpleGraph.mem_neighborFinset, hvQ, adj_comm]
        have h2' : y ∈ G.neighborFinset v ∩ {x, y} ↔ v ∈ G.neighborFinset y ∩ Q := by simp [SimpleGraph.mem_neighborFinset, hvQ, adj_comm]
        have hsub : G.neighborFinset v ∩ {x, y} ⊆ {x, y} := Finset.inter_subset_right
        by_cases hvx : v ∈ G.neighborFinset x ∩ Q <;> by_cases hvy : v ∈ G.neighborFinset y ∩ Q
        · have heq : G.neighborFinset v ∩ {x, y} = {x, y} := Finset.eq_of_subset_of_card_le hsub (Finset.card_le_card fun u hu => by
            simp at hu; rcases hu with h | h <;> rw [h]; exact h1.mpr hvx; exact h2'.mpr hvy)
          rw [heq, Finset.card_pair hxy, if_pos hvx, if_pos hvy]
        · have heq : G.neighborFinset v ∩ {x, y} = {x} := by
            ext u; simp only [Finset.mem_singleton]; constructor
            · intro hu; rcases Finset.mem_insert.mp (hsub hu) with h | h'; exact h
              rw [Finset.mem_singleton.mp h'] at hu; exact absurd (h2'.mp hu) hvy
            · intro h; rw [h]; exact h1.mpr hvx
          rw [heq, Finset.card_singleton, if_pos hvx, if_neg hvy]
        · have heq : G.neighborFinset v ∩ {x, y} = {y} := by
            ext u; simp only [Finset.mem_singleton]; constructor
            · intro hu; rcases Finset.mem_insert.mp (hsub hu) with h | h'
              rw [h] at hu; exact absurd (h1.mp hu) hvx; exact Finset.mem_singleton.mp h'
            · intro h; rw [h]; exact h2'.mpr hvy
          rw [heq, Finset.card_singleton, if_neg hvx, if_pos hvy]
        · have heq : G.neighborFinset v ∩ {x, y} = ∅ := by
            ext u; simp only [Finset.notMem_empty, iff_false]; intro hu
            rcases Finset.mem_insert.mp (hsub hu) with h | h'
            rw [h] at hu; exact hvx (h1.mp hu); rw [Finset.mem_singleton.mp h'] at hu; exact hvy (h2'.mp hu)
          rw [heq, Finset.card_empty, if_neg hvx, if_neg hvy]
      omega
    by_cases hxy_a : G.Adj x y
    · have hNxQ2 : (G.neighborFinset x ∩ Q).card = 2 := by
        have hEq : G.neighborFinset x ∩ S = insert y (G.neighborFinset x ∩ Q) := by
          ext v; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert, hSeq]
          constructor
          · rintro ⟨hxv, h | h | hvQ⟩
            · rw [h] at hxv; exact absurd hxv (G.loopless.irrefl x)
            · exact Or.inl h
            · exact Or.inr ⟨hxv, hvQ⟩
          · rintro (h | ⟨hxv, hvQ⟩); rw [h]; exact ⟨hxy_a, Or.inr (Or.inl rfl)⟩; exact ⟨hxv, Or.inr (Or.inr hvQ)⟩
        have hyNx : y ∉ G.neighborFinset x ∩ Q := fun h => hyQ (Finset.mem_inter.mp h).2
        rw [hEq, Finset.card_insert_of_notMem hyNx] at hdx3; omega
      have hNyQ2 : (G.neighborFinset y ∩ Q).card = 2 := by
        have hEq : G.neighborFinset y ∩ S = insert x (G.neighborFinset y ∩ Q) := by
          ext v; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert, hSeq]
          constructor
          · rintro ⟨hyv, h | h | hvQ⟩
            · exact Or.inl h
            · rw [h] at hyv; exact absurd hyv (G.loopless.irrefl y)
            · exact Or.inr ⟨hyv, hvQ⟩
          · rintro (h | ⟨hyv, hvQ⟩); rw [h]; exact ⟨hxy_a.symm, Or.inl rfl⟩; exact ⟨hyv, Or.inr (Or.inr hvQ)⟩
        have hxNy : x ∉ G.neighborFinset y ∩ Q := fun h => hxQ (Finset.mem_inter.mp h).2
        rw [hEq, Finset.card_insert_of_notMem hxNy] at hdy3; omega
      exact hamPath_S6_four_stubs_caseB2 G S hS6 Q rfl hQ4 hQsub hxS hyS hxQ hyQ hxy hxy_a hNxQ2 hNyQ2 hdegQ_in
    · have hNxQ3 : (G.neighborFinset x ∩ Q).card = 3 := by
        have hEq : G.neighborFinset x ∩ S = G.neighborFinset x ∩ Q := by
          ext v; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, hSeq, Finset.mem_insert]
          constructor
          · rintro ⟨hxv, h | h | hvQ⟩
            · rw [h] at hxv; exact absurd hxv (G.loopless.irrefl x)
            · rw [h] at hxv; exact absurd hxv hxy_a
            · exact ⟨hxv, hvQ⟩
          · rintro ⟨hxv, hvQ⟩; exact ⟨hxv, Or.inr (Or.inr hvQ)⟩
        rw [← hEq, hdx3]
      have hNyQ3 : (G.neighborFinset y ∩ Q).card = 3 := by
        have hEq : G.neighborFinset y ∩ S = G.neighborFinset y ∩ Q := by
          ext v; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, hSeq, Finset.mem_insert]
          constructor
          · rintro ⟨hyv, h | h | hvQ⟩
            · rw [h] at hyv; exact absurd hyv.symm hxy_a
            · rw [h] at hyv; exact absurd hyv (G.loopless.irrefl y)
            · exact ⟨hyv, hvQ⟩
          · rintro ⟨hyv, hvQ⟩; exact ⟨hyv, Or.inr (Or.inr hvQ)⟩
        rw [← hEq, hdy3]
      exact hamPath_S6_four_stubs_caseB1 G S hS6 Q rfl hQ4 hQsub hxS hyS hxQ hyQ hxy hNxQ3 hNyQ3 hdegQ_in

/-- Connectivity helper: a proper nonempty subset of a connected graph cannot be closed under adjacency. -/
private lemma no_closed_sub_s3 (G : SimpleGraph V) (hconn : G.Connected)
    (C : Finset V) (hCne : C.Nonempty) (hClt : C.card < Fintype.card V)
    (hCcl : ∀ u ∈ C, ∀ w, G.Adj u w → w ∈ C) : False := by
  have hcomp_pos : 0 < (Finset.univ \ C).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega
  obtain ⟨u0, hu0⟩ := hCne; obtain ⟨v0, hv0⟩ := Finset.card_pos.mp hcomp_pos
  obtain ⟨p⟩ := hconn u0 v0
  have hstay : ∀ {x y : V} (q : G.Walk x y), x ∈ C → y ∈ C := by
    intro x y q; induction q with | nil => exact id | @cons x c y hxc _ ih => intro hx; exact ih (hCcl x hx c hxc)
  exact (Finset.mem_sdiff.mp hv0).2 (hstay p hu0)

/-- 2-connectivity helper: removing a single vertex `cut` cannot disconnect `C \ {cut}` from `V \ (C ∪ {cut})`. -/
private lemma no_cut_sub_s3 (G : SimpleGraph V) (h2 : IsTwoConnected G)
    (C : Finset V) (cut u0 v0 : V) (hu0 : u0 ∈ C) (hu0c : u0 ≠ cut)
    (hv0 : v0 ∉ C) (hv0c : v0 ≠ cut)
    (hcl : ∀ x ∈ C, x ≠ cut → ∀ w, G.Adj x w → w ≠ cut → w ∈ C) : False := by
  obtain ⟨p, hp⟩ := (h2.2 cut).2 u0 (Finset.mem_erase.mpr ⟨hu0c, Finset.mem_univ u0⟩)
    v0 (Finset.mem_erase.mpr ⟨hv0c, Finset.mem_univ v0⟩)
  have hstay : ∀ {x y : V} (q : G.Walk x y), (∀ t ∈ q.support, t ≠ cut) → x ∈ C → y ∈ C := by
    intro x y q; induction q with
    | nil => intro _ hx; exact hx
    | @cons x c y hxc rest ih =>
      intro hq hx
      exact ih (fun t ht => hq t (List.mem_cons_of_mem x ht))
        (hcl x hx (hq x (Walk.start_mem_support _)) c hxc (hq c (List.mem_cons_of_mem x (Walk.start_mem_support rest))))
  exact hv0 (hstay p (fun t ht => (Finset.mem_erase.mp (hp t ht)).1) hu0)

/-- Helper for `n = 13`: lift a `PathVec G 5` spanning `R6 = univ \ Core` from `s` (`~ wi`) to `t` (`~ ui`)
    into `IsTraceable G` via `[z, a, w_other, wi, P.f 0, ..., P.f 5, ui, u_other, b]`. -/
private lemma lift_R6_to_traceable_n13 [Nontrivial V] (G : SimpleGraph V)
    (hn13 : Fintype.card V = 13)
    {z a b w_other wi ui u_other : V}
    (hCore7 : ({z, a, w_other, wi, ui, u_other, b} : Finset V).card = 7)
    (hza : G.Adj z a) (hawo : G.Adj a w_other) (hwowi : G.Adj w_other wi)
    (huiuo : G.Adj ui u_other) (huob : G.Adj u_other b)
    (P : PathVec G 5)
    (hPmem : ∀ v, (∃ i, P.f i = v) ↔ v ∈ Finset.univ \ ({z, a, w_other, wi, ui, u_other, b} : Finset V))
    (hwi0 : G.Adj wi (P.f 0)) (hui5 : G.Adj ui (P.f (Fin.last 5))) : IsTraceable G := by
  let Core : Finset V := {z, a, w_other, wi, ui, u_other, b}
  let full : List V := [z, a, w_other, wi, P.f 0, P.f 1, P.f 2, P.f 3, P.f 4, P.f 5, ui, u_other, b]
  have hnd_of_card : ∀ (L : List V), L.toFinset.card = L.length → L.Nodup := fun L h => by
    have hdl : L.dedup.length = L.length := by rwa [← List.card_toFinset]
    have heq : L.dedup = L := (List.dedup_sublist L).eq_of_length hdl
    rw [← heq]; exact List.nodup_dedup L
  have hnd_core : [z, a, w_other, wi, ui, u_other, b].Nodup :=
    hnd_of_card _ (by simpa [Core] using hCore7)
  have hnd_P : [P.f 0, P.f 1, P.f 2, P.f 3, P.f 4, P.f 5].Nodup := by
    have h6 : ([P.f 0, P.f 1, P.f 2, P.f 3, P.f 4, P.f 5] : List V).toFinset = Finset.univ.image P.f := by
      ext v; simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
        · exact ⟨4, rfl⟩
        · exact ⟨5, rfl⟩
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    have hc : ([P.f 0, P.f 1, P.f 2, P.f 3, P.f 4, P.f 5] : List V).toFinset.card = 6 := by
      rw [h6, Finset.card_image_of_injective _ P.inj, Finset.card_univ, Fintype.card_fin]
    exact hnd_of_card _ hc
  have hdisj : ∀ x ∈ [z, a, w_other, wi, ui, u_other, b], ∀ y ∈ [P.f 0, P.f 1, P.f 2, P.f 3, P.f 4, P.f 5], x ≠ y := by
    intro x hx y hy heq; subst heq
    have hxC : x ∈ Core := by simpa [Core] using hx
    have hxR : x ∈ Finset.univ \ Core := (hPmem x).mp (by
      simp at hy; rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩)
    exact (Finset.mem_sdiff.mp hxR).2 hxC
  have hfull_nd : full.Nodup := by
    have hnd1 : ([z, a, w_other, wi] ++ [ui, u_other, b]).Nodup := hnd_core
    have hndA := (List.nodup_append.mp hnd1).1
    have hndB := (List.nodup_append.mp hnd1).2.1
    have hdisjAB := (List.nodup_append.mp hnd1).2.2
    have h1 : ([z, a, w_other, wi] ++ [P.f 0, P.f 1, P.f 2, P.f 3, P.f 4, P.f 5]).Nodup :=
      List.nodup_append.mpr ⟨hndA, hnd_P, fun x hx y hy => hdisj x (by simp at hx ⊢; tauto) y hy⟩
    exact List.nodup_append.mpr ⟨h1, hndB, fun x hx y hy => by
      rcases List.mem_append.mp hx with hxA | hxP
      · exact hdisjAB x hxA y hy
      · exact (hdisj y (by simp at hy ⊢; tauto) x hxP).symm⟩
  refine isTraceable_of_list_s3 G full (by simp [full, hn13]) hfull_nd fun k => ?_
  fin_cases k <;> simp [full]
  · exact hza
  · exact hawo
  · exact hwowi
  · exact hwi0
  · exact P.adj 0
  · exact P.adj 1
  · exact P.adj 2
  · exact P.adj 3
  · exact P.adj 4
  · exact hui5.symm
  · exact huiuo
  · exact huob

/-- Helper for `n = 13`: 1-sided `K₄ - e` inside `R6` (`c` gets 2 stubs, `fA ≠ fB` get 1 stub each)
    gives a `PathVec G 5` spanning `R6` from `c` to `{fA, fB}`. -/
private lemma one_k4e_R6_path_n13 (G : SimpleGraph V) [DecidableRel G.Adj]
    (h2 : IsTwoConnected G) (z : V) (hall3 : ∀ v, v ≠ z → G.degree v = 3)
    (Core R6 : Finset V) (hR6_def : R6 = Finset.univ \ Core) (hR6_card : R6.card = 6) (hzC : z ∈ Core)
    {c fA fB : V} (hcR : c ∈ R6) (hfAR : fA ∈ R6) (hfBR : fB ∈ R6) (hfAB : fA ≠ fB)
    (hdegK : ∀ v ∈ R6, (G.neighborFinset v ∩ R6).card + (if v = c then 2 else 0) + (if v = fA then 1 else 0) + (if v = fB then 1 else 0) = 3) :
    ∃ P : PathVec G 5, (∀ v, (∃ i, P.f i = v) ↔ v ∈ R6) ∧ P.f 0 = c ∧ (P.f (Fin.last 5) = fA ∨ P.f (Fin.last 5) = fB) := by
  have hc_ne_f : ∀ f1 f2 : V, f1 ∈ R6 → f2 ∈ R6 → f1 ≠ f2 →
      (∀ v ∈ R6, (G.neighborFinset v ∩ R6).card + (if v = c then 2 else 0) + (if v = f1 then 1 else 0) + (if v = f2 then 1 else 0) = 3) →
      c ≠ f1 := by
    intro f1 f2 _ hf2R hf12 hdk heq
    have hc0 : (G.neighborFinset c ∩ R6).card = 0 := by have := hdk c hcR; rw [if_pos rfl, if_pos heq, if_neg (heq ▸ hf12)] at this; omega
    obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨(heq ▸ hf12).symm, hf2R⟩), Finset.card_erase_of_mem hcR, hR6_card]; omega :
      0 < ((R6.erase c).erase f2).card)
    have hv0f2 : v0 ≠ f2 := (Finset.mem_erase.mp hv0).1
    have hv0c : v0 ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp hv0).2).1
    have hv0R : v0 ∈ R6 := (Finset.mem_erase.mp (Finset.mem_erase.mp hv0).2).2
    have hv0C : v0 ∉ Core := (Finset.mem_sdiff.mp (hR6_def ▸ hv0R)).2
    have hzf2 : z ≠ f2 := fun h => (Finset.mem_sdiff.mp (hR6_def ▸ hf2R)).2 (h ▸ hzC)
    exact no_cut_sub_s3 G h2 (insert c Core) f2 z v0 (Finset.mem_insert_of_mem hzC) hzf2 (by simp [hv0c, hv0C]) hv0f2
      fun x hx _ w hxw hwf2 => by
        by_contra hw_not
        have hwR : w ∈ R6 := by rw [hR6_def]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun h => hw_not (Finset.mem_insert_of_mem h)⟩
        rcases Finset.mem_insert.mp hx with hxc | hxC
        · have hw_in : w ∈ G.neighborFinset c ∩ R6 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset c w).mpr (hxc ▸ hxw), hwR⟩
          rw [Finset.card_eq_zero] at hc0; rw [hc0] at hw_in; exact Finset.notMem_empty w hw_in
        · have hlt : (G.neighborFinset w ∩ R6).card < (G.neighborFinset w).card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, fun h => by
              have : x ∈ G.neighborFinset w ∩ R6 := h.symm ▸ (G.mem_neighborFinset w x).mpr hxw.symm
              exact (Finset.mem_sdiff.mp (hR6_def ▸ (Finset.mem_inter.mp this).2)).2 hxC⟩)
          have hwz : w ≠ z := fun h => (Finset.mem_sdiff.mp (hR6_def ▸ hwR)).2 (h ▸ hzC)
          rw [G.card_neighborFinset_eq_degree, hall3 w hwz] at hlt
          have hwc : w ≠ c := fun h => hw_not (h ▸ Finset.mem_insert_self c Core)
          have := hdk w hwR; rw [if_neg hwc, if_neg (heq ▸ hwc), if_neg hwf2] at this; omega
  have hcfA : c ≠ fA := hc_ne_f fA fB hfAR hfBR hfAB hdegK
  have hcfB : c ≠ fB := hc_ne_f fB fA hfBR hfAR hfAB.symm (fun v hv => by have := hdegK v hv; omega)
  have hdc1 : (G.neighborFinset c ∩ R6).card = 1 := by
    have := hdegK c hcR; rw [if_pos rfl, if_neg hcfA, if_neg hcfB] at this; omega
  obtain ⟨d, hdEq⟩ := Finset.card_eq_one.mp hdc1
  have hd_in : d ∈ G.neighborFinset c ∩ R6 := by rw [hdEq]; simp
  have hcd : G.Adj c d := (G.mem_neighborFinset c d).mp (Finset.mem_inter.mp hd_in).1
  have hdR6 : d ∈ R6 := (Finset.mem_inter.mp hd_in).2
  let R5 := R6.erase c
  have hR5 : R5.card = 5 := by rw [Finset.card_erase_of_mem hcR, hR6_card]
  have hdR5 : d ∈ R5 := Finset.mem_erase.mpr ⟨hcd.ne.symm, hdR6⟩
  have hfAR5 : fA ∈ R5 := Finset.mem_erase.mpr ⟨hcfA.symm, hfAR⟩
  have hfBR5 : fB ∈ R5 := Finset.mem_erase.mpr ⟨hcfB.symm, hfBR⟩
  have hdegR5 : ∀ v ∈ R5, (G.neighborFinset v ∩ R5).card + (if v = d then 1 else 0) + (if v = fA then 1 else 0) + (if v = fB then 1 else 0) = 3 := by
    intro v hvR5
    have hvc : v ≠ c := (Finset.mem_erase.mp hvR5).1
    have hvR6 : v ∈ R6 := (Finset.mem_erase.mp hvR5).2
    have hEq : G.neighborFinset v ∩ R5 = (G.neighborFinset v ∩ R6).erase c := by
      ext t
      exact ⟨fun h => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_inter.mp h).2).1,
          Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h).1, (Finset.mem_erase.mp (Finset.mem_inter.mp h).2).2⟩⟩,
        fun h => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_erase.mp h).2).1,
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp h).1, (Finset.mem_inter.mp (Finset.mem_erase.mp h).2).2⟩⟩⟩
    have hc_iff : c ∈ G.neighborFinset v ∩ R6 ↔ v = d := ⟨fun h => by
      have : v ∈ G.neighborFinset c ∩ R6 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset c v).mpr ((G.mem_neighborFinset v c).mp (Finset.mem_inter.mp h).1).symm, hvR6⟩
      rw [hdEq, Finset.mem_singleton] at this; exact this,
      fun h => h ▸ Finset.mem_inter.mpr ⟨(G.mem_neighborFinset d c).mpr hcd.symm, hcR⟩⟩
    have hcard_er : (G.neighborFinset v ∩ R5).card + (if v = d then 1 else 0) = (G.neighborFinset v ∩ R6).card := by
      rw [hEq]
      by_cases hvd : v = d
      · rw [if_pos hvd, Finset.card_erase_of_mem (hc_iff.mpr hvd)]
        have hpos : 1 ≤ (G.neighborFinset v ∩ R6).card := Finset.card_pos.mpr ⟨c, hc_iff.mpr hvd⟩; omega
      · rw [if_neg hvd, Finset.erase_eq_of_notMem (fun h => hvd (hc_iff.mp h))]; omega
    have := hdegK v hvR6; rw [if_neg hvc] at this; omega
  by_cases hd_sep : d ≠ fA ∧ d ≠ fB
  · obtain ⟨hdfA, hdfB⟩ := hd_sep
    obtain ⟨P, hPmem, hP0, hPl⟩ := hamPath_S5_s3 G R5 hR5 hdR5 hfAR5 hfBR5 hdfA hdfB hfAB
      ⟨by have := hdegR5 d hdR5; rw [if_pos rfl, if_neg hdfA, if_neg hdfB] at this; omega,
       by have := hdegR5 fA hfAR5; rw [if_neg hdfA.symm, if_pos rfl, if_neg hfAB] at this; omega,
       by have := hdegR5 fB hfBR5; rw [if_neg hdfB.symm, if_neg hfAB.symm, if_pos rfl] at this; omega⟩
      (fun v hv hvd hvfA hvfB => by have := hdegR5 v hv; rw [if_neg hvd, if_neg hvfA, if_neg hvfB] at this; omega)
    obtain ⟨Q, hQmem, hQ0, hQl⟩ := prepend_pathVec4_s3 hcR P hPmem (hP0.symm ▸ hcd)
    exact ⟨Q, hQmem, hQ0, hQl.symm ▸ hPl⟩
  · obtain ⟨f_other, hfO_R5, hdfO, hdeg_d1, hdeg_fO2, hdeg_rest3, hwhich⟩ :
        ∃ f_other : V, f_other ∈ R5 ∧ d ≠ f_other ∧
          (G.neighborFinset d ∩ R5).card = 1 ∧ (G.neighborFinset f_other ∩ R5).card = 2 ∧
          (∀ v ∈ R5, v ≠ d → v ≠ f_other → (G.neighborFinset v ∩ R5).card = 3) ∧
          (f_other = fA ∨ f_other = fB) := by
      by_cases h1 : d = fA
      · exact ⟨fB, hfBR5, h1 ▸ hfAB,
          by have := hdegR5 d hdR5; rw [if_pos rfl, if_pos h1, if_neg (h1 ▸ hfAB)] at this; omega,
          by have := hdegR5 fB hfBR5; rw [if_neg (h1 ▸ hfAB).symm, if_neg hfAB.symm, if_pos rfl] at this; omega,
          fun v hv hvd hvfB => by have := hdegR5 v hv; rw [if_neg hvd, if_neg (h1 ▸ hvd), if_neg hvfB] at this; omega,
          Or.inr rfl⟩
      · have h2' : d = fB := by tauto
        exact ⟨fA, hfAR5, h2' ▸ hfAB.symm,
          by have := hdegR5 d hdR5; rw [if_pos rfl, if_neg h1, if_pos h2'] at this; omega,
          by have := hdegR5 fA hfAR5; rw [if_neg (Ne.symm h1), if_pos rfl, if_neg hfAB] at this; omega,
          fun v hv hvd hvfA => by have := hdegR5 v hv; rw [if_neg hvd, if_neg hvfA, if_neg (h2' ▸ hvd)] at this; omega,
          Or.inl rfl⟩
    obtain ⟨v1, hv1Eq⟩ := Finset.card_eq_one.mp hdeg_d1
    have hv1_in : v1 ∈ G.neighborFinset d ∩ R5 := by rw [hv1Eq]; simp
    have hdv1 : G.Adj d v1 := (G.mem_neighborFinset d v1).mp (Finset.mem_inter.mp hv1_in).1
    have hv1R5 : v1 ∈ R5 := (Finset.mem_inter.mp hv1_in).2
    let R4 := R5.erase d
    have hR4 : R4.card = 4 := by rw [Finset.card_erase_of_mem hdR5, hR5]
    have hv1R4 : v1 ∈ R4 := Finset.mem_erase.mpr ⟨hdv1.ne.symm, hv1R5⟩
    have hfOR4 : f_other ∈ R4 := Finset.mem_erase.mpr ⟨hdfO.symm, hfO_R5⟩
    have hv1_ne_fO : v1 ≠ f_other := by
      intro heq
      have hsub3 : R4.erase v1 ⊆ G.neighborFinset v1 ∩ R5 := fun t ht => by
        have htv1 : t ≠ v1 := (Finset.mem_erase.mp ht).1
        have htR4 : t ∈ R4 := (Finset.mem_erase.mp ht).2
        have htd : t ≠ d := (Finset.mem_erase.mp htR4).1
        have htR5 : t ∈ R5 := (Finset.mem_erase.mp htR4).2
        have htd_na : ¬ G.Adj d t := fun h => by
          have : t ∈ G.neighborFinset d ∩ R5 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset d t).mpr h, htR5⟩
          rw [hv1Eq, Finset.mem_singleton] at this; exact htv1 this
        have hNt : G.neighborFinset t ∩ R4 = R4.erase t := Finset.eq_of_subset_of_card_le
          (fun y hy => Finset.mem_erase.mpr ⟨((G.mem_neighborFinset t y).mp (Finset.mem_inter.mp hy).1).ne.symm, (Finset.mem_inter.mp hy).2⟩)
          (by
            have hEq : G.neighborFinset t ∩ R4 = G.neighborFinset t ∩ R5 := by
              ext y; simp only [Finset.mem_inter, R4, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
              exact ⟨fun ⟨h1, _, h2'⟩ => ⟨h1, h2'⟩, fun ⟨hty, hyR5⟩ => ⟨hty, fun h => htd_na (h ▸ hty.symm), hyR5⟩⟩
            rw [hEq, Finset.card_erase_of_mem htR4, hR4, hdeg_rest3 t htR5 htd (heq ▸ htv1)])
        have htv1_a : G.Adj t v1 := (G.mem_neighborFinset t v1).mp (Finset.mem_inter.mp (by rw [hNt]; exact Finset.mem_erase.mpr ⟨htv1.symm, hv1R4⟩)).1
        exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v1 t).mpr htv1_a.symm, htR5⟩
      have hc := Finset.card_le_card hsub3; rw [Finset.card_erase_of_mem hv1R4, hR4, heq, hdeg_fO2] at hc; omega
    have hR4_deg3 : ∀ v ∈ R4, v ≠ v1 → v ≠ f_other → (G.neighborFinset v ∩ R4).card = 3 := by
      intro v hvR4 hvv1 hvfO
      have hvd : v ≠ d := (Finset.mem_erase.mp hvR4).1
      have hvR5 : v ∈ R5 := (Finset.mem_erase.mp hvR4).2
      have hvd_na : ¬ G.Adj d v := fun h => by
        have : v ∈ G.neighborFinset d ∩ R5 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset d v).mpr h, hvR5⟩
        rw [hv1Eq, Finset.mem_singleton] at this; exact hvv1 this
      have hEq : G.neighborFinset v ∩ R4 = G.neighborFinset v ∩ R5 := by
        ext y; simp only [Finset.mem_inter, R4, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        exact ⟨fun ⟨h1, _, h2'⟩ => ⟨h1, h2'⟩, fun ⟨hvy, hyR5⟩ => ⟨hvy, fun h => hvd_na (h ▸ hvy.symm), hyR5⟩⟩
      rw [hEq, hdeg_rest3 v hvR5 hvd hvfO]
    obtain ⟨x, y, hxR4, hyR4, hxy, hxv1, hxfO, hyv1, hyfO, hv1x, hxy', hyfO'⟩ :=
      hamPath_S4_s3 G R4 hR4 hv1R4 hfOR4 hv1_ne_fO hR4_deg3
    obtain ⟨P, hPmem, hP0, hPl⟩ := mkPathVec4_of_5 hR5 d v1 x y f_other
      (by simp [hdv1.ne, Ne.symm (Finset.mem_erase.mp hxR4).1, Ne.symm (Finset.mem_erase.mp hyR4).1, hdfO, hxv1.symm, hyv1.symm, hv1_ne_fO, hxy, hxfO, hyfO])
      ⟨hdR5, hv1R5, (Finset.mem_erase.mp hxR4).2, (Finset.mem_erase.mp hyR4).2, hfO_R5⟩ hdv1 hv1x hxy' hyfO'
    obtain ⟨Q, hQmem, hQ0, hQl⟩ := prepend_pathVec4_s3 hcR P hPmem (hP0.symm ▸ hcd)
    exact ⟨Q, hQmem, hQ0, (hQl.trans hPl).symm ▸ hwhich⟩

/-- Subcase 2.1 of `delZ_s3_n13_twoConn`: direct edge `wc ~ uc` between the two triangles. -/
private lemma n13_subcase_cross_s3 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h2 : IsTwoConnected G) (hn13 : Fintype.card V = 13)
    {z a b wc wf uc uf e_f f_f : V}
    (hall3 : ∀ v, v ≠ z → G.degree v = 3)
    (hza : G.Adj z a) (hawc : G.Adj a wc) (hwcwf : G.Adj wc wf)
    (hufuc : G.Adj uf uc) (hucb : G.Adj uc b) (hwf_ef : G.Adj wf e_f) (huf_ff : G.Adj uf f_f)
    (hCore7 : ({z, a, wc, wf, uf, uc, b} : Finset V).card = 7)
    (hNz : G.neighborFinset z = {a, b})
    (hNa : G.neighborFinset a = {z, wc, wf})
    (hNb : G.neighborFinset b = {z, uc, uf})
    (hNwc : G.neighborFinset wc = {a, wf, uc})
    (hNuc : G.neighborFinset uc = {b, uf, wc})
    (hNwf : G.neighborFinset wf = {a, wc, e_f})
    (hNuf : G.neighborFinset uf = {b, uc, f_f}) : IsTraceable G := by
  let Core : Finset V := {z, a, wc, wf, uf, uc, b}
  let R6 : Finset V := Finset.univ \ Core
  have hR6_card : R6.card = 6 := by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hn13, hCore7]
  have hnd_c : [z, a, wc, wf, uf, uc, b].Nodup := by
    have h7 : ([z, a, wc, wf, uf, uc, b] : List V).toFinset.card = 7 := by simpa [Core] using hCore7
    have hdl : ([z, a, wc, wf, uf, uc, b] : List V).dedup.length = 7 := by rwa [← List.card_toFinset]
    have heq := (List.dedup_sublist [z, a, wc, wf, uf, uc, b]).eq_of_length hdl
    rw [← heq]; exact List.nodup_dedup _
  have hwfz : wf ≠ z := by simp at hnd_c; exact Ne.symm hnd_c.1.2.2.1
  have hwf_a : wf ≠ a := by simp at hnd_c; exact Ne.symm hnd_c.2.1.2.1
  have hwf_wc : wf ≠ wc := by simp at hnd_c; exact Ne.symm hnd_c.2.2.1.1
  have hwf_uf : wf ≠ uf := by simp at hnd_c; exact hnd_c.2.2.2.1.1
  have hwf_uc : wf ≠ uc := by simp at hnd_c; exact hnd_c.2.2.2.1.2.1
  have hwf_b : wf ≠ b := by simp at hnd_c; exact hnd_c.2.2.2.1.2.2
  have hufz : uf ≠ z := by simp at hnd_c; exact Ne.symm hnd_c.1.2.2.2.1
  have huf_a : uf ≠ a := by simp at hnd_c; exact Ne.symm hnd_c.2.1.2.2.1
  have huf_wc : uf ≠ wc := by simp at hnd_c; exact Ne.symm hnd_c.2.2.1.2.1
  have huf_uc : uf ≠ uc := by simp at hnd_c; exact hnd_c.2.2.2.2.1.1
  have huf_b : uf ≠ b := by simp at hnd_c; exact hnd_c.2.2.2.2.1.2
  have hCore_c : Core.card = 7 := hCore7
  have hef_R6 : e_f ∈ R6 := by
    by_contra hnot
    have hefC : e_f ∈ Core := by by_contra h; exact hnot (Finset.mem_sdiff.mpr ⟨Finset.mem_univ e_f, h⟩)
    have hef_uf : e_f = uf := by
      simp only [Core, Finset.mem_insert, Finset.mem_singleton] at hefC
      rcases hefC with h | h | h | h | h | h | h
      · have hm : wf ∈ G.neighborFinset z := (G.mem_neighborFinset z wf).mpr (h ▸ hwf_ef).symm; rw [hNz] at hm; simp [hwf_a, hwf_b] at hm
      · exfalso; have hc : (G.neighborFinset wf).card ≤ 2 := by
          rw [hNwf, h]; have : ({a, wc, a} : Finset V) = {a, wc} := by ext x; simp; tauto
          rw [this]; exact Finset.card_le_two
        rw [G.card_neighborFinset_eq_degree, hall3 wf hwfz] at hc; omega
      · exfalso; have hc : (G.neighborFinset wf).card ≤ 2 := by
          rw [hNwf, h]; have : ({a, wc, wc} : Finset V) = {a, wc} := by ext x; simp
          rw [this]; exact Finset.card_le_two
        rw [G.card_neighborFinset_eq_degree, hall3 wf hwfz] at hc; omega
      · rw [h] at hwf_ef; exact absurd hwf_ef (G.loopless.irrefl wf)
      · exact h
      · have hm : wf ∈ G.neighborFinset uc := (G.mem_neighborFinset uc wf).mpr (h ▸ hwf_ef).symm
        rw [hNuc] at hm; simp [hwf_b, hwf_uf, hwf_wc] at hm
      · have hm : wf ∈ G.neighborFinset b := (G.mem_neighborFinset b wf).mpr (h ▸ hwf_ef).symm
        rw [hNb] at hm; simp [hwfz, hwf_uc, hwf_uf] at hm
    have hff_wf : f_f = wf := by
      have hm : wf ∈ G.neighborFinset uf := (G.mem_neighborFinset uf wf).mpr (hef_uf ▸ hwf_ef).symm
      rw [hNuf] at hm; simp [hwf_b, hwf_uc] at hm; exact hm.symm
    exact no_closed_sub_s3 G h2.1 Core ⟨z, by simp [Core]⟩ (by omega) fun x hx t hxt => by
      simp only [Core, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with h | h | h | h | h | h | h <;> rw [h] at hxt
      · have hm : t ∈ G.neighborFinset z := (G.mem_neighborFinset z t).mpr hxt; rw [hNz] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with h1 | h1 <;> simp [h1]
      · have hm : t ∈ G.neighborFinset a := (G.mem_neighborFinset a t).mpr hxt; rw [hNa] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with h1 | h1 | h1 <;> simp [h1]
      · have hm : t ∈ G.neighborFinset wc := (G.mem_neighborFinset wc t).mpr hxt; rw [hNwc] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with h1 | h1 | h1 <;> simp [h1]
      · have hm : t ∈ G.neighborFinset wf := (G.mem_neighborFinset wf t).mpr hxt; rw [hNwf, hef_uf] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with h1 | h1 | h1 <;> simp [h1]
      · have hm : t ∈ G.neighborFinset uf := (G.mem_neighborFinset uf t).mpr hxt; rw [hNuf, hff_wf] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with h1 | h1 | h1 <;> simp [h1]
      · have hm : t ∈ G.neighborFinset uc := (G.mem_neighborFinset uc t).mpr hxt; rw [hNuc] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with h1 | h1 | h1 <;> simp [h1]
      · have hm : t ∈ G.neighborFinset b := (G.mem_neighborFinset b t).mpr hxt; rw [hNb] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with h1 | h1 | h1 <;> simp [h1]
  have hff_R6 : f_f ∈ R6 := by
    by_contra hnot
    have hffC : f_f ∈ Core := by by_contra h; exact hnot (Finset.mem_sdiff.mpr ⟨Finset.mem_univ f_f, h⟩)
    simp only [Core, Finset.mem_insert, Finset.mem_singleton] at hffC
    rcases hffC with h | h | h | h | h | h | h
    · have hm : uf ∈ G.neighborFinset z := (G.mem_neighborFinset z uf).mpr (h ▸ huf_ff).symm; rw [hNz] at hm; simp [huf_a, huf_b] at hm
    · have hm : uf ∈ G.neighborFinset a := (G.mem_neighborFinset a uf).mpr (h ▸ huf_ff).symm; rw [hNa] at hm; simp [hufz, huf_wc, hwf_uf.symm] at hm
    · have hm : uf ∈ G.neighborFinset wc := (G.mem_neighborFinset wc uf).mpr (h ▸ huf_ff).symm; rw [hNwc] at hm; simp [huf_a, hwf_uf.symm, huf_uc] at hm
    · have hm : uf ∈ G.neighborFinset wf := (G.mem_neighborFinset wf uf).mpr (h ▸ huf_ff).symm; rw [hNwf] at hm; simp [huf_a, huf_wc] at hm
      exact (Finset.mem_sdiff.mp hef_R6).2 (hm ▸ by simp [Core])
    · rw [h] at huf_ff; exact absurd huf_ff (G.loopless.irrefl uf)
    · exfalso; have hc : (G.neighborFinset uf).card ≤ 2 := by
        rw [hNuf, h]; have : ({b, uc, uc} : Finset V) = {b, uc} := by ext x; simp
        rw [this]; exact Finset.card_le_two
      rw [G.card_neighborFinset_eq_degree, hall3 uf hufz] at hc; omega
    · exfalso; have hc : (G.neighborFinset uf).card ≤ 2 := by
        rw [hNuf, h]
        have : ({b, uc, b} : Finset V) = {b, uc} := by
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h1 => by rcases h1 with h2' | h2' | h2' <;> simp [h2'], fun h1 => by rcases h1 with h2' | h2' <;> simp [h2']⟩
        rw [this]; exact Finset.card_le_two
      rw [G.card_neighborFinset_eq_degree, hall3 uf hufz] at hc; omega
  have hCore_exit : ∀ x ∈ Core, ∀ y ∈ R6, G.Adj x y → (x = wf ∧ y = e_f) ∨ (x = uf ∧ y = f_f) := by
    intro x hx y hy hxy
    have hyC : y ∉ Core := (Finset.mem_sdiff.mp hy).2
    simp only [Core, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h | h | h | h | h | h <;> rw [h] at hxy
    · exfalso; apply hyC; have hm : y ∈ G.neighborFinset z := (G.mem_neighborFinset z y).mpr hxy; rw [hNz] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with h1 | h1 <;> simp [Core, h1]
    · exfalso; apply hyC; have hm : y ∈ G.neighborFinset a := (G.mem_neighborFinset a y).mpr hxy; rw [hNa] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with h1 | h1 | h1 <;> simp [Core, h1]
    · exfalso; apply hyC; have hm : y ∈ G.neighborFinset wc := (G.mem_neighborFinset wc y).mpr hxy; rw [hNwc] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with h1 | h1 | h1 <;> simp [Core, h1]
    · left; refine ⟨h, ?_⟩
      have hm : y ∈ G.neighborFinset wf := (G.mem_neighborFinset wf y).mpr hxy; rw [hNwf] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h1 | h1
      · exact absurd (by simp [Core, h1]) hyC
      · exact absurd (by simp [Core, h1]) hyC
      · exact h1
    · right; refine ⟨h, ?_⟩
      have hm : y ∈ G.neighborFinset uf := (G.mem_neighborFinset uf y).mpr hxy; rw [hNuf] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h1 | h1
      · exact absurd (by simp [Core, h1]) hyC
      · exact absurd (by simp [Core, h1]) hyC
      · exact h1
    · exfalso; apply hyC; have hm : y ∈ G.neighborFinset uc := (G.mem_neighborFinset uc y).mpr hxy; rw [hNuc] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with h1 | h1 | h1 <;> simp [Core, h1]
    · exfalso; apply hyC; have hm : y ∈ G.neighborFinset b := (G.mem_neighborFinset b y).mpr hxy; rw [hNb] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with h1 | h1 | h1 <;> simp [Core, h1]
  have hef_ne_ff : e_f ≠ f_f := by
    intro heq
    obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hef_R6, hR6_card]; omega : 0 < (R6.erase e_f).card)
    have hv0_ne : v0 ≠ e_f := (Finset.mem_erase.mp hv0).1
    have hv0_R6 : v0 ∈ R6 := (Finset.mem_erase.mp hv0).2
    have hz_ne : z ≠ e_f := fun h => (Finset.mem_sdiff.mp hef_R6).2 (h ▸ by simp [Core])
    exact no_cut_sub_s3 G h2 Core e_f z v0 (by simp [Core]) hz_ne (Finset.mem_sdiff.mp hv0_R6).2 hv0_ne
      fun x hx _ w hxw hwef => by
        by_contra hwC
        rcases hCore_exit x hx w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwC⟩) hxw with ⟨_, hw1⟩ | ⟨_, hw1⟩
        · exact hwef hw1
        · exact hwef (hw1.trans heq.symm)
  have hdeg_ef : (G.neighborFinset e_f ∩ R6).card = 2 := by
    have hEq : G.neighborFinset e_f \ R6 = {wf} := by
      ext x; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      constructor
      · rintro ⟨hefx, hxR6⟩
        have hxC : x ∈ Core := by by_contra h; exact hxR6 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, h⟩)
        rcases hCore_exit x hxC e_f hef_R6 hefx.symm with ⟨hx1, _⟩ | ⟨_, heq⟩
        · exact hx1
        · exact absurd heq hef_ne_ff
      · intro hx1; rw [hx1]; exact ⟨hwf_ef.symm, fun h => (Finset.mem_sdiff.mp h).2 (by simp [Core])⟩
    have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset e_f) R6
    rw [hEq, Finset.card_singleton, G.card_neighborFinset_eq_degree, hall3 e_f (fun h => (Finset.mem_sdiff.mp hef_R6).2 (h ▸ by simp [Core]))] at hpart; omega
  have hdeg_ff : (G.neighborFinset f_f ∩ R6).card = 2 := by
    have hEq : G.neighborFinset f_f \ R6 = {uf} := by
      ext x; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      constructor
      · rintro ⟨hffx, hxR6⟩
        have hxC : x ∈ Core := by by_contra h; exact hxR6 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, h⟩)
        rcases hCore_exit x hxC f_f hff_R6 hffx.symm with ⟨_, heq⟩ | ⟨hx1, _⟩
        · exact absurd heq.symm hef_ne_ff
        · exact hx1
      · intro hx1; rw [hx1]; exact ⟨huf_ff.symm, fun h => (Finset.mem_sdiff.mp h).2 (by simp [Core])⟩
    have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset f_f) R6
    rw [hEq, Finset.card_singleton, G.card_neighborFinset_eq_degree, hall3 f_f (fun h => (Finset.mem_sdiff.mp hff_R6).2 (h ▸ by simp [Core]))] at hpart; omega
  have hclosed_R6 : ∀ v ∈ R6, v ≠ e_f → v ≠ f_f → ∀ w, G.Adj v w → w ∈ R6 := by
    intro v hvR hve hvf w hvw; by_contra hwR6
    have hwC : w ∈ Core := by by_contra h; exact hwR6 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, h⟩)
    rcases hCore_exit w hwC v hvR hvw.symm with ⟨_, hv1⟩ | ⟨_, hv1⟩; exact hve hv1; exact hvf hv1
  have hdeg3_R6 : ∀ v ∈ R6, v ≠ e_f → v ≠ f_f → (G.neighborFinset v ∩ R6).card = 3 := by
    intro v hvR hve hvf
    have hEq : G.neighborFinset v ∩ R6 = G.neighborFinset v := Finset.inter_eq_left.mpr fun w hw => hclosed_R6 v hvR hve hvf w ((G.mem_neighborFinset v w).mp hw)
    rw [hEq, G.card_neighborFinset_eq_degree, hall3 v (fun h => (Finset.mem_sdiff.mp hvR).2 (h ▸ by simp [Core]))]
  obtain ⟨P, hPmem, hP0, hPl⟩ := hamPath_S6_two_deg2_s3 G h2 R6 hR6_card hef_R6 hff_R6 hef_ne_ff ⟨hdeg_ef, hdeg_ff⟩ hdeg3_R6 hclosed_R6
  exact lift_R6_to_traceable_n13 G hn13 hCore7 hza hawc hwcwf hufuc hucb P hPmem (hP0.symm ▸ hwf_ef) (hPl.symm ▸ huf_ff)

/-- Subcase 2.2 of `delZ_s3_n13_twoConn`: all four stubs `e₁, e₂, f₁, f₂` land in `R6`. -/
private lemma n13_subcase_four_stubs_s3 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h2 : IsTwoConnected G) (hn13 : Fintype.card V = 13)
    {z a b w₁ w₂ u₁ u₂ e₁ e₂ f₁ f₂ : V}
    (hall3 : ∀ v, v ≠ z → G.degree v = 3)
    (hza : G.Adj z a) (haw1 : G.Adj a w₁) (haw2 : G.Adj a w₂) (hw1w2 : G.Adj w₁ w₂)
    (hbu1 : G.Adj b u₁) (hbu2 : G.Adj b u₂) (hu1u2 : G.Adj u₁ u₂)
    (hw1e1 : G.Adj w₁ e₁) (hw2e2 : G.Adj w₂ e₂) (hu1f1 : G.Adj u₁ f₁) (hu2f2 : G.Adj u₂ f₂)
    (hw12 : w₁ ≠ w₂) (hu12 : u₁ ≠ u₂)
    (hw1u1 : w₁ ≠ u₁) (hw1u2 : w₁ ≠ u₂) (hw2u1 : w₂ ≠ u₁) (hw2u2 : w₂ ≠ u₂)
    (hCore7 : ({z, a, w₁, w₂, b, u₁, u₂} : Finset V).card = 7)
    (hNz : G.neighborFinset z = {a, b})
    (hNa : G.neighborFinset a = {z, w₁, w₂})
    (hNb : G.neighborFinset b = {z, u₁, u₂})
    (hNw1 : G.neighborFinset w₁ = {a, w₂, e₁})
    (hNw2 : G.neighborFinset w₂ = {a, w₁, e₂})
    (hNu1 : G.neighborFinset u₁ = {b, u₂, f₁})
    (hNu2 : G.neighborFinset u₂ = {b, u₁, f₂})
    (he1R6 : e₁ ∈ Finset.univ \ ({z, a, w₁, w₂, b, u₁, u₂} : Finset V))
    (he2R6 : e₂ ∈ Finset.univ \ ({z, a, w₁, w₂, b, u₁, u₂} : Finset V))
    (hf1R6 : f₁ ∈ Finset.univ \ ({z, a, w₁, w₂, b, u₁, u₂} : Finset V))
    (hf2R6 : f₂ ∈ Finset.univ \ ({z, a, w₁, w₂, b, u₁, u₂} : Finset V)) : IsTraceable G := by
  let Core : Finset V := {z, a, w₁, w₂, b, u₁, u₂}
  let R6 : Finset V := Finset.univ \ Core
  have hR6_card : R6.card = 6 := by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hn13, hCore7]
  have hlift_R6 : ∀ (P : PathVec G 5) (wi w_other ui u_other : V),
      ({wi, w_other} : Finset V) = {w₁, w₂} → wi ≠ w_other →
      ({ui, u_other} : Finset V) = {u₁, u₂} → ui ≠ u_other →
      (∀ v, (∃ i, P.f i = v) ↔ v ∈ R6) → G.Adj wi (P.f 0) → G.Adj ui (P.f (Fin.last 5)) → IsTraceable G := by
    intro P wi w_other ui u_other hW hWne hU hUne hPmem hwi0 hui5
    have hCore_eq : Core = {z, a, w_other, wi, ui, u_other, b} := by
      ext x; simp only [Core, Finset.mem_insert, Finset.mem_singleton]
      have hmW : (x = wi ∨ x = w_other) ↔ (x = w₁ ∨ x = w₂) := by simpa using congrArg (x ∈ ·) hW
      have hmU : (x = ui ∨ x = u_other) ↔ (x = u₁ ∨ x = u₂) := by simpa using congrArg (x ∈ ·) hU
      constructor
      · rintro (h | h | h | h | h | h | h)
        · simp [h]
        · simp [h]
        · rcases hmW.mpr (Or.inl h) with h' | h' <;> simp [h']
        · rcases hmW.mpr (Or.inr h) with h' | h' <;> simp [h']
        · simp [h]
        · rcases hmU.mpr (Or.inl h) with h' | h' <;> simp [h']
        · rcases hmU.mpr (Or.inr h) with h' | h' <;> simp [h']
      · rintro (h | h | h | h | h | h | h)
        · simp [h]
        · simp [h]
        · rcases hmW.mp (Or.inr h) with h' | h' <;> simp [h']
        · rcases hmW.mp (Or.inl h) with h' | h' <;> simp [h']
        · rcases hmU.mp (Or.inl h) with h' | h' <;> simp [h']
        · rcases hmU.mp (Or.inr h) with h' | h' <;> simp [h']
        · simp [h]
    have hwo_in : w_other ∈ ({w₁, w₂} : Finset V) := by rw [← hW]; simp
    have hwi_in : wi ∈ ({w₁, w₂} : Finset V) := by rw [← hW]; simp
    have hui_in : ui ∈ ({u₁, u₂} : Finset V) := by rw [← hU]; simp
    have huo_in : u_other ∈ ({u₁, u₂} : Finset V) := by rw [← hU]; simp
    have hawo : G.Adj a w_other := by simp at hwo_in; rcases hwo_in with h | h <;> rw [h]; exact haw1; exact haw2
    have hwowi : G.Adj w_other wi := by
      simp at hwo_in hwi_in; rcases hwo_in with h1 | h1 <;> rcases hwi_in with h2' | h2'
      · exact absurd (h1.trans h2'.symm) hWne.symm
      · rw [h1, h2']; exact hw1w2
      · rw [h1, h2']; exact hw1w2.symm
      · exact absurd (h1.trans h2'.symm) hWne.symm
    have huiuo : G.Adj ui u_other := by
      simp at hui_in huo_in; rcases hui_in with h1 | h1 <;> rcases huo_in with h2' | h2'
      · exact absurd (h1.trans h2'.symm) hUne
      · rw [h1, h2']; exact hu1u2
      · rw [h1, h2']; exact hu1u2.symm
      · exact absurd (h1.trans h2'.symm) hUne
    have huob : G.Adj u_other b := by simp at huo_in; rcases huo_in with h | h <;> rw [h]; exact hbu1.symm; exact hbu2.symm
    exact lift_R6_to_traceable_n13 G hn13 (hCore_eq ▸ hCore7) hza hawo hwowi huiuo huob P (hCore_eq ▸ hPmem) hwi0 hui5
  have hCore_exit : ∀ x ∈ Core, ∀ y ∈ R6, G.Adj x y →
      (x = w₁ ∧ y = e₁) ∨ (x = w₂ ∧ y = e₂) ∨ (x = u₁ ∧ y = f₁) ∨ (x = u₂ ∧ y = f₂) := by
    intro x hx y hy hxy
    have hyC : y ∉ Core := (Finset.mem_sdiff.mp hy).2
    simp only [Core, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h | h | h | h | h | h <;> rw [h] at hxy
    · exfalso; apply hyC; have hm : y ∈ G.neighborFinset z := (G.mem_neighborFinset z y).mpr hxy; rw [hNz] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with h1 | h1 <;> simp [Core, h1]
    · exfalso; apply hyC; have hm : y ∈ G.neighborFinset a := (G.mem_neighborFinset a y).mpr hxy; rw [hNa] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with h1 | h1 | h1 <;> simp [Core, h1]
    · left; refine ⟨h, ?_⟩; have hm : y ∈ G.neighborFinset w₁ := (G.mem_neighborFinset w₁ y).mpr hxy; rw [hNw1] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h1 | h1
      · exact absurd (by simp [Core, h1]) hyC
      · exact absurd (by simp [Core, h1]) hyC
      · exact h1
    · right; left; refine ⟨h, ?_⟩; have hm : y ∈ G.neighborFinset w₂ := (G.mem_neighborFinset w₂ y).mpr hxy; rw [hNw2] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h1 | h1
      · exact absurd (by simp [Core, h1]) hyC
      · exact absurd (by simp [Core, h1]) hyC
      · exact h1
    · exfalso; apply hyC; have hm : y ∈ G.neighborFinset b := (G.mem_neighborFinset b y).mpr hxy; rw [hNb] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with h1 | h1 | h1 <;> simp [Core, h1]
    · right; right; left; refine ⟨h, ?_⟩; have hm : y ∈ G.neighborFinset u₁ := (G.mem_neighborFinset u₁ y).mpr hxy; rw [hNu1] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h1 | h1
      · exact absurd (by simp [Core, h1]) hyC
      · exact absurd (by simp [Core, h1]) hyC
      · exact h1
    · right; right; right; refine ⟨h, ?_⟩; have hm : y ∈ G.neighborFinset u₂ := (G.mem_neighborFinset u₂ y).mpr hxy; rw [hNu2] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h1 | h1
      · exact absurd (by simp [Core, h1]) hyC
      · exact absurd (by simp [Core, h1]) hyC
      · exact h1
  have hdeg_R6 : ∀ v ∈ R6, (G.neighborFinset v ∩ R6).card +
      (if v = e₁ then 1 else 0) + (if v = e₂ then 1 else 0) +
      (if v = f₁ then 1 else 0) + (if v = f₂ then 1 else 0) = 3 := by
    intro v hvR
    have hvz : v ≠ z := fun h => (Finset.mem_sdiff.mp hvR).2 (h ▸ by simp [Core])
    have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset v) R6
    rw [G.card_neighborFinset_eq_degree, hall3 v hvz] at hpart
    have hsub : G.neighborFinset v \ R6 = ({w₁, w₂, u₁, u₂} : Finset V).filter (fun x => G.Adj v x) := by
      ext x; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hvx, hxR6⟩
        have hxC : x ∈ Core := by by_contra h; exact hxR6 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, h⟩)
        rcases hCore_exit x hxC v hvR hvx.symm with ⟨hx1, _⟩ | ⟨hx1, _⟩ | ⟨hx1, _⟩ | ⟨hx1, _⟩ <;> exact ⟨by simp [hx1], hvx⟩
      · rintro ⟨hx, hvx⟩; refine ⟨hvx, fun h => (Finset.mem_sdiff.mp h).2 ?_⟩
        rcases hx with h | h | h | h <;> rw [h] <;> simp [Core]
    have hcard_ext : (G.neighborFinset v \ R6).card =
        (if v = e₁ then 1 else 0) + (if v = e₂ then 1 else 0) +
        (if v = f₁ then 1 else 0) + (if v = f₂ then 1 else 0) := by
      rw [hsub]
      have h1 : G.Adj v w₁ ↔ v = e₁ := ⟨fun h => by
          rcases hCore_exit w₁ (by simp [Core]) v hvR h.symm with ⟨_, hv1⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩
          · exact hv1
          · exact absurd h' hw12
          · exact absurd h' hw1u1
          · exact absurd h' hw1u2, fun h => h ▸ hw1e1.symm⟩
      have h2' : G.Adj v w₂ ↔ v = e₂ := ⟨fun h => by
          rcases hCore_exit w₂ (by simp [Core]) v hvR h.symm with ⟨h', _⟩ | ⟨_, hv1⟩ | ⟨h', _⟩ | ⟨h', _⟩
          · exact absurd h' hw12.symm
          · exact hv1
          · exact absurd h' hw2u1
          · exact absurd h' hw2u2, fun h => h ▸ hw2e2.symm⟩
      have h3 : G.Adj v u₁ ↔ v = f₁ := ⟨fun h => by
          rcases hCore_exit u₁ (by simp [Core]) v hvR h.symm with ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, hv1⟩ | ⟨h', _⟩
          · exact absurd h' hw1u1.symm
          · exact absurd h' hw2u1.symm
          · exact hv1
          · exact absurd h' hu12, fun h => h ▸ hu1f1.symm⟩
      have h4 : G.Adj v u₂ ↔ v = f₂ := ⟨fun h => by
          rcases hCore_exit u₂ (by simp [Core]) v hvR h.symm with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, hv1⟩
          · exact absurd h' hw1u2.symm
          · exact absurd h' hw2u2.symm
          · exact absurd h' hu12.symm
          · exact hv1, fun h => h ▸ hu2f2.symm⟩
      rw [Finset.card_filter,
          Finset.sum_insert (by simp [hw12, hw1u1, hw1u2]),
          Finset.sum_insert (by simp [hw2u1, hw2u2]),
          Finset.sum_insert (by simp [hu12]), Finset.sum_singleton]
      simp only [h1, h2', h3, h4]; omega
    omega
  by_cases he12 : e₁ = e₂
  · by_cases hf12 : f₁ = f₂
    · have hef : e₁ ≠ f₁ := by
        intro heq; have := hdeg_R6 e₁ he1R6
        rw [if_pos rfl, if_pos he12, if_pos heq, if_pos (heq.trans hf12)] at this; omega
      have hde1 : (G.neighborFinset e₁ ∩ R6).card = 1 := by
        have := hdeg_R6 e₁ he1R6; rw [if_pos rfl, if_pos he12, if_neg hef, if_neg (hf12 ▸ hef)] at this; omega
      have hdf1 : (G.neighborFinset f₁ ∩ R6).card = 1 := by
        have := hdeg_R6 f₁ hf1R6; rw [if_neg hef.symm, if_neg (he12 ▸ hef.symm), if_pos rfl, if_pos hf12] at this; omega
      obtain ⟨d₁, hd1Eq⟩ := Finset.card_eq_one.mp hde1
      obtain ⟨d₂, hd2Eq⟩ := Finset.card_eq_one.mp hdf1
      have hd1_in : d₁ ∈ G.neighborFinset e₁ ∩ R6 := by rw [hd1Eq]; simp
      have hd2_in : d₂ ∈ G.neighborFinset f₁ ∩ R6 := by rw [hd2Eq]; simp
      have he1d1 : G.Adj e₁ d₁ := (G.mem_neighborFinset e₁ d₁).mp (Finset.mem_inter.mp hd1_in).1
      have hf1d2 : G.Adj f₁ d₂ := (G.mem_neighborFinset f₁ d₂).mp (Finset.mem_inter.mp hd2_in).1
      have hd1R6 : d₁ ∈ R6 := (Finset.mem_inter.mp hd1_in).2
      have hd2R6 : d₂ ∈ R6 := (Finset.mem_inter.mp hd2_in).2
      let R4 := (R6.erase e₁).erase f₁
      have hR4 : R4.card = 4 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hef.symm, hf1R6⟩), Finset.card_erase_of_mem he1R6, hR6_card]
      have hd1f1 : d₁ ≠ f₁ := by
        intro heq
        have hd2_eq : d₂ = e₁ := by
          have : e₁ ∈ G.neighborFinset f₁ ∩ R6 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset f₁ e₁).mpr (heq ▸ he1d1).symm, he1R6⟩
          rw [hd2Eq, Finset.mem_singleton] at this; exact this.symm
        have hcard9 : (insert f₁ (insert e₁ Core)).card < Fintype.card V := by
          have hCore_c : Core.card = 7 := hCore7
          have h1 := Finset.card_insert_le f₁ (insert e₁ Core); have h2' := Finset.card_insert_le e₁ Core; omega
        exact no_closed_sub_s3 G h2.1 (insert f₁ (insert e₁ Core)) ⟨z, by simp [Core]⟩ hcard9 fun x hx t hxt => by
          by_contra ht_not
          have htR : t ∈ R6 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, fun h => ht_not (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))⟩
          have hte1 : t ≠ e₁ := fun h => ht_not (by rw [h]; simp)
          have htf1 : t ≠ f₁ := fun h => ht_not (by rw [h]; simp)
          rcases Finset.mem_insert.mp hx with hx1 | hx'
          · have hm : t ∈ G.neighborFinset f₁ ∩ R6 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset f₁ t).mpr (hx1 ▸ hxt), htR⟩
            rw [hd2Eq, Finset.mem_singleton] at hm; exact hte1 (hm.trans hd2_eq)
          · rcases Finset.mem_insert.mp hx' with hx2 | hxC
            · have hm : t ∈ G.neighborFinset e₁ ∩ R6 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset e₁ t).mpr (hx2 ▸ hxt), htR⟩
              rw [hd1Eq, Finset.mem_singleton] at hm; exact htf1 (hm.trans heq)
            · rcases hCore_exit x hxC t htR hxt with ⟨_, ht1⟩ | ⟨_, ht1⟩ | ⟨_, ht1⟩ | ⟨_, ht1⟩
              · exact hte1 ht1
              · exact hte1 (ht1.trans he12.symm)
              · exact htf1 ht1
              · exact htf1 (ht1.trans hf12.symm)
      have hd2e1 : d₂ ≠ e₁ := fun h => by
        have hm : f₁ ∈ G.neighborFinset e₁ ∩ R6 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset e₁ f₁).mpr (h ▸ hf1d2).symm, hf1R6⟩
        rw [hd1Eq, Finset.mem_singleton] at hm; exact hd1f1 hm.symm
      have hd1R4 : d₁ ∈ R4 := Finset.mem_erase.mpr ⟨hd1f1, Finset.mem_erase.mpr ⟨he1d1.ne.symm, hd1R6⟩⟩
      have hd2R4 : d₂ ∈ R4 := Finset.mem_erase.mpr ⟨hf1d2.ne.symm, Finset.mem_erase.mpr ⟨hd2e1, hd2R6⟩⟩
      have hd1d2 : d₁ ≠ d₂ := by
        intro heq
        obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hd1R4, hR4]; omega : 0 < (R4.erase d₁).card)
        have hv0d1 : v0 ≠ d₁ := (Finset.mem_erase.mp hv0).1
        have hv0R4 : v0 ∈ R4 := (Finset.mem_erase.mp hv0).2
        have hv0f1 : v0 ≠ f₁ := (Finset.mem_erase.mp hv0R4).1
        have hv0e1 : v0 ≠ e₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hv0R4).2).1
        have hv0R6 : v0 ∈ R6 := (Finset.mem_erase.mp (Finset.mem_erase.mp hv0R4).2).2
        have hzd1 : z ≠ d₁ := fun h => (Finset.mem_sdiff.mp hd1R6).2 (h ▸ by simp [Core])
        exact no_cut_sub_s3 G h2 (insert f₁ (insert e₁ Core)) d₁ z v0 (by simp [Core]) hzd1
          (by simp [hv0f1, hv0e1, (Finset.mem_sdiff.mp hv0R6).2]) hv0d1 fun x hx _ t hxt htd1 => by
            by_contra ht_not
            have htR : t ∈ R6 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, fun h => ht_not (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))⟩
            have hte1 : t ≠ e₁ := fun h => ht_not (by rw [h]; simp)
            have htf1 : t ≠ f₁ := fun h => ht_not (by rw [h]; simp)
            rcases Finset.mem_insert.mp hx with hx1 | hx'
            · have hm : t ∈ G.neighborFinset f₁ ∩ R6 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset f₁ t).mpr (hx1 ▸ hxt), htR⟩
              rw [hd2Eq, Finset.mem_singleton] at hm; exact htd1 (hm.trans heq.symm)
            · rcases Finset.mem_insert.mp hx' with hx2 | hxC
              · have hm : t ∈ G.neighborFinset e₁ ∩ R6 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset e₁ t).mpr (hx2 ▸ hxt), htR⟩
                rw [hd1Eq, Finset.mem_singleton] at hm; exact htd1 hm
              · rcases hCore_exit x hxC t htR hxt with ⟨_, ht1⟩ | ⟨_, ht1⟩ | ⟨_, ht1⟩ | ⟨_, ht1⟩
                · exact hte1 ht1
                · exact hte1 (ht1.trans he12.symm)
                · exact htf1 ht1
                · exact htf1 (ht1.trans hf12.symm)
      have hR4_deg3 : ∀ v ∈ R4, v ≠ d₁ → v ≠ d₂ → (G.neighborFinset v ∩ R4).card = 3 := by
        intro v hvR4 hvd1 hvd2
        have hvf1 : v ≠ f₁ := (Finset.mem_erase.mp hvR4).1
        have hve1 : v ≠ e₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hvR4).2).1
        have hvR6 : v ∈ R6 := (Finset.mem_erase.mp (Finset.mem_erase.mp hvR4).2).2
        have he1v_na : ¬ G.Adj e₁ v := fun h => by
          have hm : v ∈ G.neighborFinset e₁ ∩ R6 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset e₁ v).mpr h, hvR6⟩
          rw [hd1Eq, Finset.mem_singleton] at hm; exact hvd1 hm
        have hf1v_na : ¬ G.Adj f₁ v := fun h => by
          have hm : v ∈ G.neighborFinset f₁ ∩ R6 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset f₁ v).mpr h, hvR6⟩
          rw [hd2Eq, Finset.mem_singleton] at hm; exact hvd2 hm
        have hEq : G.neighborFinset v ∩ R4 = G.neighborFinset v ∩ R6 := by
          ext y; simp only [Finset.mem_inter, R4, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
          exact ⟨fun ⟨h1, _, _, h2'⟩ => ⟨h1, h2'⟩, fun ⟨hvy, hyR6⟩ => ⟨hvy, fun h => hf1v_na (h ▸ hvy.symm), fun h => he1v_na (h ▸ hvy.symm), hyR6⟩⟩
        have := hdeg_R6 v hvR6; rw [if_neg hve1, if_neg (he12 ▸ hve1), if_neg hvf1, if_neg (hf12 ▸ hvf1)] at this; rw [hEq]; omega
      obtain ⟨x, y, hxR4, hyR4, hxy, hxd1, hxd2, hyd1, hyd2, hd1x, hxy', hyd2'⟩ :=
        hamPath_S4_s3 G R4 hR4 hd1R4 hd2R4 hd1d2 hR4_deg3
      obtain ⟨P, hPmem, hP0, hPl⟩ := mkPathVec5_of_6 hR6_card e₁ d₁ x y d₂ f₁
        (by simp [he1d1.ne, Ne.symm (Finset.mem_erase.mp (Finset.mem_erase.mp hxR4).2).1,
                  Ne.symm (Finset.mem_erase.mp (Finset.mem_erase.mp hyR4).2).1, hd2e1.symm, hef,
                  hxd1.symm, hyd1.symm, hd1d2, hd1f1, hxy, hxd2, (Finset.mem_erase.mp hxR4).1,
                  hyd2, (Finset.mem_erase.mp hyR4).1, hf1d2.ne.symm])
        ⟨he1R6, hd1R6, (Finset.mem_erase.mp (Finset.mem_erase.mp hxR4).2).2,
         (Finset.mem_erase.mp (Finset.mem_erase.mp hyR4).2).2, hd2R6, hf1R6⟩
        he1d1 hd1x hxy' hyd2' hf1d2.symm
      exact hlift_R6 P w₁ w₂ u₁ u₂ rfl hw12 rfl hu12 hPmem (hP0.symm ▸ hw1e1) (hPl.symm ▸ hu1f1)
    · obtain ⟨P, hPmem, hP0, hPl⟩ := one_k4e_R6_path_n13 G h2 z hall3 Core R6 rfl hR6_card (by simp [Core])
        he1R6 hf1R6 hf2R6 hf12 (fun v hv => by have := hdeg_R6 v hv; rw [← he12] at this; by_cases h : v = e₁ <;> simp [h] at this ⊢ <;> omega)
      rcases hPl with hPl1 | hPl2
      · exact hlift_R6 P w₁ w₂ u₁ u₂ rfl hw12 rfl hu12 hPmem (hP0.symm ▸ hw1e1) (hPl1.symm ▸ hu1f1)
      · exact hlift_R6 P w₁ w₂ u₂ u₁ rfl hw12 (Finset.pair_comm _ _) hu12.symm hPmem (hP0.symm ▸ hw1e1) (hPl2.symm ▸ hu2f2)
  · by_cases hf12 : f₁ = f₂
    · obtain ⟨P, hPmem, hP0, hPl⟩ := one_k4e_R6_path_n13 G h2 z hall3 Core R6 rfl hR6_card (by simp [Core])
        hf1R6 he1R6 he2R6 he12 (fun v hv => by have := hdeg_R6 v hv; rw [← hf12] at this; by_cases h : v = f₁ <;> simp [h] at this ⊢ <;> omega)
      obtain ⟨Pr, hPrmem, hPr0, hPrl⟩ := rev_pathVec_mem P hPmem
      rcases hPl with hPl1 | hPl2
      · exact hlift_R6 Pr w₁ w₂ u₁ u₂ rfl hw12 rfl hu12 hPrmem ((hPr0.trans hPl1).symm ▸ hw1e1) ((hPrl.trans hP0).symm ▸ hu1f1)
      · exact hlift_R6 Pr w₂ w₁ u₁ u₂ (Finset.pair_comm _ _) hw12.symm rfl hu12 hPrmem ((hPr0.trans hPl2).symm ▸ hw2e2) ((hPrl.trans hP0).symm ▸ hu1f1)
    · have hconn_R6 : ∀ u ∈ R6, ∀ v ∈ R6, ReachIn G R6 u v := by
        intro u huR6 v hvR6; by_contra hnot
        let C1 := R6.filter (fun w => ReachIn G R6 u w)
        let C2 := R6 \ C1
        have huC1 : u ∈ C1 := Finset.mem_filter.mpr ⟨huR6, rIn_refl_s3 huR6⟩
        have hvC2 : v ∈ C2 := Finset.mem_sdiff.mpr ⟨hvR6, fun h => hnot (Finset.mem_filter.mp h).2⟩
        have hC1_sub : C1 ⊆ R6 := Finset.filter_subset _ _
        have hC2_sub : C2 ⊆ R6 := Finset.sdiff_subset
        have hsum_card : C1.card + C2.card = 6 := by
          rw [Finset.card_sdiff_of_subset hC1_sub, hR6_card]; have := Finset.card_le_card hC1_sub; omega
        let stubs : V → ℕ := fun w =>
          (if w = e₁ then 1 else 0) + (if w = e₂ then 1 else 0) + (if w = f₁ then 1 else 0) + (if w = f₂ then 1 else 0)
        have hstubs_tot : ∑ w ∈ R6, stubs w = 4 := by
          dsimp only [stubs]
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq']
          rw [if_pos he1R6, if_pos he2R6, if_pos hf1R6, if_pos hf2R6]
        have hstubs_split : (∑ w ∈ C1, stubs w) + (∑ w ∈ C2, stubs w) = 4 := by
          rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hC1_sub, hstubs_tot]
        have hstubs_ge2 : ∀ K ⊆ R6, K.Nonempty → (∀ x ∈ K, ∀ y ∈ R6, G.Adj x y → y ∈ K) → 2 ≤ ∑ w ∈ K, stubs w := by
          intro K hKR6 hKne hKcl
          have hno0 : ∑ w ∈ K, stubs w ≠ 0 := fun h0 =>
            no_closed_sub_s3 G h2.1 K hKne (by have := Finset.card_le_card hKR6; omega) fun x hx w hxw => by
              by_cases hwR6 : w ∈ R6
              · exact hKcl x hx w hwR6 hxw
              · exfalso; have hwC : w ∈ Core := by by_contra h; exact hwR6 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, h⟩)
                have hle : stubs x ≤ ∑ t ∈ K, stubs t := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx
                have hpos : 1 ≤ stubs x := by
                  rcases hCore_exit w hwC x (hKR6 hx) hxw.symm with ⟨_, hx1⟩ | ⟨_, hx1⟩ | ⟨_, hx1⟩ | ⟨_, hx1⟩
                  · dsimp only [stubs]; rw [hx1, if_pos rfl]; omega
                  · dsimp only [stubs]; rw [hx1, if_pos rfl]; omega
                  · dsimp only [stubs]; rw [hx1, if_pos rfl]; omega
                  · dsimp only [stubs]; rw [hx1, if_pos rfl]; omega
                omega
          have hno1 : ∑ w ∈ K, stubs w ≠ 1 := fun h1 => by
            obtain ⟨k0, hk0K, hk0_pos⟩ : ∃ k0 ∈ K, 1 ≤ stubs k0 := by
              by_contra hall; push Not at hall
              have : ∑ w ∈ K, stubs w = 0 := Finset.sum_eq_zero fun w hw => by have := hall w hw; omega
              omega
            have hk0_only : ∀ w ∈ K, w ≠ k0 → stubs w = 0 := fun w hw hwk0 => by
              have hsub : ({k0, w} : Finset V) ⊆ K := fun t ht => by
                rcases Finset.mem_insert.mp ht with h | ht'; exact h ▸ hk0K; rw [Finset.mem_singleton.mp ht']; exact hw
              have hle : ∑ t ∈ ({k0, w} : Finset V), stubs t ≤ ∑ t ∈ K, stubs t :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
              rw [Finset.sum_pair (Ne.symm hwk0)] at hle; omega
            have hK_ge2 : 2 ≤ K.card := by
              by_contra hlt; have hK1 : K.card = 1 := by have := Finset.card_pos.mpr hKne; omega
              have hdeg0 : (G.neighborFinset k0 ∩ R6).card = 0 := by
                rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro w hw
                have hkw := (G.mem_neighborFinset k0 w).mp (Finset.mem_inter.mp hw).1
                exact hkw.ne (Finset.card_le_one.mp (by omega) w (hKcl k0 hk0K w (Finset.mem_inter.mp hw).2 hkw) k0 hk0K).symm
              have := hdeg_R6 k0 (hKR6 hk0K)
              have hle : stubs k0 ≤ 1 := by have := Finset.single_le_sum (f := stubs) (fun _ _ => Nat.zero_le _) hk0K; omega
              dsimp only [stubs] at hle; omega
            obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hk0K]; omega : 0 < (K.erase k0).card)
            have hzk0 : z ≠ k0 := fun h => (Finset.mem_sdiff.mp (hKR6 hk0K)).2 (h ▸ by simp [Core])
            exact no_cut_sub_s3 G h2 K k0 v0 z (Finset.mem_erase.mp hv0).2 (Finset.mem_erase.mp hv0).1
              (fun h => (Finset.mem_sdiff.mp (hKR6 h)).2 (by simp [Core])) hzk0 fun x hx hxk0 w hxw _ => by
                by_cases hwR6 : w ∈ R6
                · exact hKcl x hx w hwR6 hxw
                · exfalso; have hwC : w ∈ Core := by by_contra h; exact hwR6 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, h⟩)
                  have hs0 := hk0_only x hx hxk0
                  rcases hCore_exit w hwC x (hKR6 hx) hxw.symm with ⟨_, hx1⟩ | ⟨_, hx1⟩ | ⟨_, hx1⟩ | ⟨_, hx1⟩ <;>
                    (dsimp only [stubs] at hs0; rw [hx1] at hs0; simp at hs0)
          omega
        have hC1_cl : ∀ x ∈ C1, ∀ y ∈ R6, G.Adj x y → y ∈ C1 := fun x hx y hy hxy =>
          Finset.mem_filter.mpr ⟨hy, rIn_trans_s3 (Finset.mem_filter.mp hx).2 (rIn_step_s3 (hC1_sub hx) hy hxy)⟩
        have hC2_cl : ∀ x ∈ C2, ∀ y ∈ R6, G.Adj x y → y ∈ C2 := fun x hx y hy hxy =>
          Finset.mem_sdiff.mpr ⟨hy, fun hyC1 => (Finset.mem_sdiff.mp hx).2 (hC1_cl y hyC1 x (hC2_sub hx) hxy.symm)⟩
        have hs1_ge2 := hstubs_ge2 C1 hC1_sub ⟨u, huC1⟩ hC1_cl
        have hs2_ge2 := hstubs_ge2 C2 hC2_sub ⟨v, hvC2⟩ hC2_cl
        have hs1_eq2 : ∑ w ∈ C1, stubs w = 2 := by omega
        have hs2_eq2 : ∑ w ∈ C2, stubs w = 2 := by omega
        have hK_ge3 : ∀ K ⊆ R6, (∀ x ∈ K, ∀ y ∈ R6, G.Adj x y → y ∈ K) → ∑ w ∈ K, stubs w = 2 → 3 ≤ K.card := by
          intro K hKR6 hKcl hs2; by_contra hlt
          have hdeg_le : ∀ w ∈ K, (G.neighborFinset w ∩ R6).card ≤ K.card - 1 := fun w hw => by
            have hsub : G.neighborFinset w ∩ R6 ⊆ K.erase w := fun t ht => by
              have hwt := (G.mem_neighborFinset w t).mp (Finset.mem_inter.mp ht).1
              exact Finset.mem_erase.mpr ⟨hwt.ne.symm, hKcl w hw t (Finset.mem_inter.mp ht).2 hwt⟩
            have hc := Finset.card_le_card hsub; rwa [Finset.card_erase_of_mem hw] at hc
          have hsum_lb : K.card * (3 - (K.card - 1)) ≤ ∑ w ∈ K, stubs w := by
            calc K.card * (3 - (K.card - 1)) = ∑ _w ∈ K, (3 - (K.card - 1)) := by simp
              _ ≤ ∑ w ∈ K, stubs w := Finset.sum_le_sum fun w hw => by
                  have := hdeg_R6 w (hKR6 hw); have := hdeg_le w hw; dsimp only [stubs]; omega
          have hpos : 1 ≤ K.card := by
            by_contra h0; have : K = ∅ := Finset.card_eq_zero.mp (by omega); subst this; simp at hs2
          rcases (by omega : K.card = 1 ∨ K.card = 2) with h1 | h2'
          · rw [h1] at hsum_lb; omega
          · rw [h2'] at hsum_lb; omega
        have hC1_ge3 := hK_ge3 C1 hC1_sub hC1_cl hs1_eq2
        have hC2_ge3 := hK_ge3 C2 hC2_sub hC2_cl hs2_eq2
        have hC1_3 : C1.card = 3 := by omega
        have hsum_deg_C1 : ∑ w ∈ C1, (G.neighborFinset w ∩ C1).card = 7 := by
          have hEq : ∀ w ∈ C1, (G.neighborFinset w ∩ C1).card + stubs w = 3 := fun w hw => by
            have h1 : G.neighborFinset w ∩ C1 = G.neighborFinset w ∩ R6 := by
              ext t; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
              exact ⟨fun ⟨h1, h2'⟩ => ⟨h1, hC1_sub h2'⟩, fun ⟨h1, h2'⟩ => ⟨h1, hC1_cl w hw t h2' h1⟩⟩
            rw [h1]; dsimp only [stubs]; have := hdeg_R6 w (hC1_sub hw); omega
          have hsum := Finset.sum_congr rfl hEq
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hC1_3, hs1_eq2] at hsum; omega
        have heven : Even (∑ w ∈ C1, (G.neighborFinset w ∩ C1).card) := by
          let H : SimpleGraph C1 := G.induce C1
          have hEqH : ∑ w ∈ C1, (G.neighborFinset w ∩ C1).card = ∑ x : C1, H.degree x := by
            rw [← Finset.sum_coe_sort C1]
            apply Finset.sum_congr rfl; intro x _
            rw [← H.card_neighborFinset_eq_degree]
            refine Finset.card_bij (fun y hy => ⟨y, (Finset.mem_inter.mp hy).2⟩) (fun y hy => ?_) (fun _ _ _ _ h => congrArg Subtype.val h) (fun y hy => ?_)
            · exact (H.mem_neighborFinset x _).mpr ((G.mem_neighborFinset x.1 y).mp (Finset.mem_inter.mp hy).1)
            · exact ⟨y.1, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x.1 y.1).mpr ((H.mem_neighborFinset x y).mp hy), y.2⟩, rfl⟩
          rw [hEqH, H.sum_degrees_eq_twice_card_edges]; exact even_two_mul _
        rw [hsum_deg_C1] at heven; exact absurd heven (by decide)
      obtain ⟨P, hPmem, hP0, hPl⟩ := hamPath_S6_four_stubs_s3 G R6 hR6_card he1R6 he2R6 hf1R6 hf2R6 he12 hf12 hdeg_R6 hconn_R6
      rcases hP0 with h0 | h0 <;> rcases hPl with hl | hl
      · exact hlift_R6 P w₁ w₂ u₁ u₂ rfl hw12 rfl hu12 hPmem (h0.symm ▸ hw1e1) (hl.symm ▸ hu1f1)
      · exact hlift_R6 P w₁ w₂ u₂ u₁ rfl hw12 (Finset.pair_comm _ _) hu12.symm hPmem (h0.symm ▸ hw1e1) (hl.symm ▸ hu2f2)
      · exact hlift_R6 P w₂ w₁ u₁ u₂ (Finset.pair_comm _ _) hw12.symm rfl hu12 hPmem (h0.symm ▸ hw2e2) (hl.symm ▸ hu1f1)
      · exact hlift_R6 P w₂ w₁ u₂ u₁ (Finset.pair_comm _ _) hw12.symm (Finset.pair_comm _ _) hu12.symm hPmem (h0.symm ▸ hw2e2) (hl.symm ▸ hu2f2)

/-- **Complete Closure of `n = 13`**: every 2-connected 13-vertex graph with `deg z < 3`,
    `∀ v ≠ z, 3 ≤ deg v`, and `Ls G < 6` is traceable. -/
theorem delZ_s3_n13_twoConn [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h2 : IsTwoConnected G) (z : V) (hdz : G.degree z < 3)
    (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hn13 : Fintype.card V = 13) (hLs : Ls G < 6) : IsTraceable G := by
  have hall3 := s3_13_all_deg3 G h2 z hrest hn13 hLs
  obtain ⟨a, b, hab, hza, hzb, hNz⟩ := z_nbrs_ab_s3 G h2 (by omega) z hdz
  have haz : a ≠ z := (G.ne_of_adj hza).symm
  have hbz : b ≠ z := (G.ne_of_adj hzb).symm
  have hda3 : G.degree a = 3 := hall3 a haz
  have hdb3 : G.degree b = 3 := hall3 b hbz
  have htri_nbr : ∀ v w : V, G.Adj z v → G.Adj v w → w ≠ z → ∃ t : V, G.Adj v t ∧ G.Adj w t := by
    intro v w hzv hvw hwz
    have hvz : v ≠ z := (G.ne_of_adj hzv).symm
    by_contra hnone; push Not at hnone
    have hdisj : Disjoint (G.neighborFinset v) (G.neighborFinset w) :=
      Finset.disjoint_left.mpr fun t ht1 ht2 => hnone t ((G.mem_neighborFinset v t).mp ht1) ((G.mem_neighborFinset w t).mp ht2)
    have h6 := s3_double_star_ls_ge_6 G h2 z (by omega) hrest hvw
      (by rw [hall3 v hvz]; omega) (by rw [hall3 w hwz]; omega) hdisj
      (Or.inl ⟨Or.inl hzv.symm, by rw [hn13, hall3 v hvz, hall3 w hwz]⟩)
    linarith
  by_cases hab_adj : G.Adj a b
  · have hza_in : z ∈ G.neighborFinset a := (G.mem_neighborFinset a z).mpr hza.symm
    have hba_in : b ∈ (G.neighborFinset a).erase z := Finset.mem_erase.mpr ⟨hbz, (G.mem_neighborFinset a b).mpr hab_adj⟩
    obtain ⟨wa, hwaEq⟩ := Finset.card_eq_one.mp (by
      rw [Finset.card_erase_of_mem hba_in, Finset.card_erase_of_mem hza_in, G.card_neighborFinset_eq_degree, hda3] :
      (((G.neighborFinset a).erase z).erase b).card = 1)
    have hwa_m : wa ∈ ((G.neighborFinset a).erase z).erase b := by rw [hwaEq]; simp
    have hwab : wa ≠ b := (Finset.mem_erase.mp hwa_m).1
    have hwaz : wa ≠ z := (Finset.mem_erase.mp (Finset.mem_erase.mp hwa_m).2).1
    have hawa : G.Adj a wa := (G.mem_neighborFinset a wa).mp (Finset.mem_erase.mp (Finset.mem_erase.mp hwa_m).2).2
    obtain ⟨t, hat, hwat⟩ := htri_nbr a wa hza hawa hwaz
    have htz : t ≠ z := fun h => by
      have : wa ∈ G.neighborFinset z := (G.mem_neighborFinset z wa).mpr (h ▸ hwat).symm
      rw [hNz] at this; simp [hawa.ne.symm, hwab] at this
    have htb : t = b := by
      by_contra hne
      have ht_in : t ∈ ((G.neighborFinset a).erase z).erase b := Finset.mem_erase.mpr ⟨hne, Finset.mem_erase.mpr ⟨htz, (G.mem_neighborFinset a t).mpr hat⟩⟩
      rw [hwaEq, Finset.mem_singleton] at ht_in; exact hwat.ne.symm ht_in
    have hbwa : G.Adj b wa := (htb ▸ hwat).symm
    have hNa : G.neighborFinset a = {z, b, wa} := (Finset.eq_of_subset_of_card_le
      (fun u hu => by simp at hu; rcases hu with h | h | h <;> rw [h]; exact hza_in; exact (G.mem_neighborFinset a b).mpr hab_adj; exact (G.mem_neighborFinset a wa).mpr hawa)
      (by rw [Finset.card_insert_of_notMem (by simp [hbz.symm, hwaz.symm]), Finset.card_pair hwab.symm, G.card_neighborFinset_eq_degree, hda3])).symm
    have hNb : G.neighborFinset b = {z, a, wa} := (Finset.eq_of_subset_of_card_le
      (fun u hu => by simp at hu; rcases hu with h | h | h <;> rw [h]; exact (G.mem_neighborFinset b z).mpr hzb.symm; exact (G.mem_neighborFinset b a).mpr hab_adj.symm; exact (G.mem_neighborFinset b wa).mpr hbwa)
      (by rw [Finset.card_insert_of_notMem (by simp [haz.symm, hwaz.symm]), Finset.card_pair hawa.ne, G.card_neighborFinset_eq_degree, hdb3])).symm
    have hrest_pos : 0 < (Finset.univ \ ({z, a, b, wa} : Finset V)).card := by
      have hle4 : ({z, a, b, wa} : Finset V).card ≤ 4 := by
        calc ({z, a, b, wa} : Finset V).card ≤ ({a, b, wa} : Finset V).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({b, wa} : Finset V).card + 1 + 1 := by linarith [Finset.card_insert_le a ({b, wa} : Finset V)]
          _ ≤ 2 + 1 + 1 := by linarith [Finset.card_le_two (a := b) (b := wa)]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hn13]; omega
    obtain ⟨v0, hv0⟩ := Finset.card_pos.mp hrest_pos
    have hv0_not : v0 ∉ ({z, a, b, wa} : Finset V) := (Finset.mem_sdiff.mp hv0).2
    exfalso
    exact no_cut_sub_s3 G h2 {z, a, b} wa z v0 (by simp) hwaz.symm (fun h => hv0_not (by simp at h ⊢; tauto)) (fun h => hv0_not (by simp [h]))
      fun x hx _ w hxw hwwa => by
        simp at hx ⊢; rcases hx with h | h | h <;> rw [h] at hxw
        · have : w ∈ G.neighborFinset z := (G.mem_neighborFinset z w).mpr hxw; rw [hNz] at this; simp at this; tauto
        · have : w ∈ G.neighborFinset a := (G.mem_neighborFinset a w).mpr hxw; rw [hNa] at this; simp [hwwa] at this; tauto
        · have : w ∈ G.neighborFinset b := (G.mem_neighborFinset b w).mpr hxw; rw [hNb] at this; simp [hwwa] at this; tauto
  · have hza_in : z ∈ G.neighborFinset a := (G.mem_neighborFinset a z).mpr hza.symm
    have hzb_in : z ∈ G.neighborFinset b := (G.mem_neighborFinset b z).mpr hzb.symm
    obtain ⟨w₁, w₂, hw12, hNa_er⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem hza_in, G.card_neighborFinset_eq_degree, hda3] : ((G.neighborFinset a).erase z).card = 2)
    obtain ⟨u₁, u₂, hu12, hNb_er⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem hzb_in, G.card_neighborFinset_eq_degree, hdb3] : ((G.neighborFinset b).erase z).card = 2)
    have hw1_m : w₁ ∈ (G.neighborFinset a).erase z := by rw [hNa_er]; simp
    have hw2_m : w₂ ∈ (G.neighborFinset a).erase z := by rw [hNa_er]; simp
    have hu1_m : u₁ ∈ (G.neighborFinset b).erase z := by rw [hNb_er]; simp
    have hu2_m : u₂ ∈ (G.neighborFinset b).erase z := by rw [hNb_er]; simp
    have hw1z : w₁ ≠ z := (Finset.mem_erase.mp hw1_m).1
    have hw2z : w₂ ≠ z := (Finset.mem_erase.mp hw2_m).1
    have hu1z : u₁ ≠ z := (Finset.mem_erase.mp hu1_m).1
    have hu2z : u₂ ≠ z := (Finset.mem_erase.mp hu2_m).1
    have haw1 : G.Adj a w₁ := (G.mem_neighborFinset a w₁).mp (Finset.mem_erase.mp hw1_m).2
    have haw2 : G.Adj a w₂ := (G.mem_neighborFinset a w₂).mp (Finset.mem_erase.mp hw2_m).2
    have hbu1 : G.Adj b u₁ := (G.mem_neighborFinset b u₁).mp (Finset.mem_erase.mp hu1_m).2
    have hbu2 : G.Adj b u₂ := (G.mem_neighborFinset b u₂).mp (Finset.mem_erase.mp hu2_m).2
    have hw1a : w₁ ≠ a := haw1.ne.symm; have hw2a : w₂ ≠ a := haw2.ne.symm
    have hu1b : u₁ ≠ b := hbu1.ne.symm; have hu2b : u₂ ≠ b := hbu2.ne.symm
    have hw1b : w₁ ≠ b := fun h => hab_adj (h ▸ haw1); have hw2b : w₂ ≠ b := fun h => hab_adj (h ▸ haw2)
    have hu1a : u₁ ≠ a := fun h => hab_adj (h ▸ hbu1).symm; have hu2a : u₂ ≠ a := fun h => hab_adj (h ▸ hbu2).symm
    have hNa : G.neighborFinset a = {z, w₁, w₂} := by
      ext v; constructor
      · intro hv; by_cases hvz : v = z
        · simp [hvz]
        · have : v ∈ (G.neighborFinset a).erase z := Finset.mem_erase.mpr ⟨hvz, hv⟩; rw [hNa_er] at this; simp at this ⊢; tauto
      · intro hv; simp at hv; rcases hv with h | h | h <;> rw [h]
        · exact hza_in
        · exact (G.mem_neighborFinset a w₁).mpr haw1
        · exact (G.mem_neighborFinset a w₂).mpr haw2
    have hNb : G.neighborFinset b = {z, u₁, u₂} := by
      ext v; constructor
      · intro hv; by_cases hvz : v = z
        · simp [hvz]
        · have : v ∈ (G.neighborFinset b).erase z := Finset.mem_erase.mpr ⟨hvz, hv⟩; rw [hNb_er] at this; simp at this ⊢; tauto
      · intro hv; simp at hv; rcases hv with h | h | h <;> rw [h]
        · exact hzb_in
        · exact (G.mem_neighborFinset b u₁).mpr hbu1
        · exact (G.mem_neighborFinset b u₂).mpr hbu2
    have hw1w2 : G.Adj w₁ w₂ := by
      obtain ⟨t, hat, hw1t⟩ := htri_nbr a w₁ hza haw1 hw1z
      have htz : t ≠ z := fun h => by
        have : w₁ ∈ G.neighborFinset z := (G.mem_neighborFinset z w₁).mpr (h ▸ hw1t).symm; rw [hNz] at this; simp [hw1a, hw1b] at this
      have ht_in : t ∈ (G.neighborFinset a).erase z := Finset.mem_erase.mpr ⟨htz, (G.mem_neighborFinset a t).mpr hat⟩
      rw [hNa_er] at ht_in; simp [hw1t.ne.symm] at ht_in; exact ht_in ▸ hw1t
    have hu1u2 : G.Adj u₁ u₂ := by
      obtain ⟨t, hbt, hu1t⟩ := htri_nbr b u₁ hzb hbu1 hu1z
      have htz : t ≠ z := fun h => by
        have : u₁ ∈ G.neighborFinset z := (G.mem_neighborFinset z u₁).mpr (h ▸ hu1t).symm; rw [hNz] at this; simp [hu1a, hu1b] at this
      have ht_in : t ∈ (G.neighborFinset b).erase z := Finset.mem_erase.mpr ⟨htz, (G.mem_neighborFinset b t).mpr hbt⟩
      rw [hNb_er] at ht_in; simp [hu1t.ne.symm] at ht_in; exact ht_in ▸ hu1t
    have hdisj_wu : ∀ w ∈ ({w₁, w₂} : Finset V), ∀ u ∈ ({u₁, u₂} : Finset V), w ≠ u := by
      intro w hw u hu heq; subst heq
      have hwa : G.Adj w a := by simp at hw; rcases hw with h | h <;> rw [h]; exact haw1.symm; exact haw2.symm
      have hwb : G.Adj w b := by simp at hu; rcases hu with h | h <;> rw [h]; exact hbu1.symm; exact hbu2.symm
      have hwz' : w ≠ z := by simp at hw; rcases hw with h | h <;> rw [h]; exact hw1z; exact hw2z
      obtain ⟨w', hww', haw', hww'_a, hWeq⟩ : ∃ w', w' ≠ w ∧ G.Adj a w' ∧ G.Adj w w' ∧ ({w₁, w₂} : Finset V) = {w, w'} := by
        simp at hw; rcases hw with h | h <;> rw [h]
        · exact ⟨w₂, hw12.symm, haw2, hw1w2, rfl⟩
        · exact ⟨w₁, hw12, haw1, hw1w2.symm, Finset.pair_comm _ _⟩
      obtain ⟨u', huu', hbu', hwu'_a, hUeq⟩ : ∃ u', u' ≠ w ∧ G.Adj b u' ∧ G.Adj w u' ∧ ({u₁, u₂} : Finset V) = {w, u'} := by
        simp at hu; rcases hu with h | h <;> rw [h]
        · exact ⟨u₂, hu12.symm, hbu2, hu1u2, rfl⟩
        · exact ⟨u₁, hu12, hbu1, hu1u2.symm, Finset.pair_comm _ _⟩
      have hw'a : w' ≠ a := haw'.ne.symm; have hw'b : w' ≠ b := fun h => hab_adj (h ▸ haw')
      have hw'z : w' ≠ z := fun h => by
        have hm : w' ∈ ({w₁, w₂} : Finset V) := by rw [hWeq]; simp
        simp at hm; exact hm.elim (fun h1 => hw1z (h1.symm.trans h)) (fun h2' => hw2z (h2'.symm.trans h))
      have hNw : G.neighborFinset w = {a, b, w'} := (Finset.eq_of_subset_of_card_le
        (fun t ht => by simp at ht; rcases ht with h | h | h <;> rw [h]; exact (G.mem_neighborFinset w a).mpr hwa; exact (G.mem_neighborFinset w b).mpr hwb; exact (G.mem_neighborFinset w w').mpr hww'_a)
        (by rw [Finset.card_insert_of_notMem (by simp [hab, hw'a.symm]), Finset.card_pair hw'b.symm, G.card_neighborFinset_eq_degree, hall3 w hwz'])).symm
      have hu'_eq : u' = w' := by
        have hu'a : u' ≠ a := fun h => hab_adj (h ▸ hbu').symm
        have hm : u' ∈ G.neighborFinset w := (G.mem_neighborFinset w u').mpr hwu'_a
        rw [hNw] at hm; simp [hbu'.ne.symm, hu'a] at hm; exact hm
      have hbw' : G.Adj b w' := hu'_eq ▸ hbu'
      have hNw' : G.neighborFinset w' = {a, b, w} := (Finset.eq_of_subset_of_card_le
        (fun t ht => by simp at ht; rcases ht with h | h | h <;> rw [h]; exact (G.mem_neighborFinset w' a).mpr haw'.symm; exact (G.mem_neighborFinset w' b).mpr hbw'.symm; exact (G.mem_neighborFinset w' w).mpr hww'_a.symm)
        (by rw [Finset.card_insert_of_notMem (by simp [hab, hwa.ne.symm]), Finset.card_pair hwb.ne.symm, G.card_neighborFinset_eq_degree, hall3 w' hw'z])).symm
      have hcard5 : ({z, a, b, w, w'} : Finset V).card < Fintype.card V := by
        have h1 : ({z, a, b, w, w'} : Finset V).card ≤ 5 := by
          calc ({z, a, b, w, w'} : Finset V).card ≤ ({a, b, w, w'} : Finset V).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({b, w, w'} : Finset V).card + 1 + 1 := by linarith [Finset.card_insert_le a ({b, w, w'} : Finset V)]
            _ ≤ ({w, w'} : Finset V).card + 1 + 1 + 1 := by linarith [Finset.card_insert_le b ({w, w'} : Finset V)]
            _ ≤ 2 + 1 + 1 + 1 := by linarith [Finset.card_le_two (a := w) (b := w')]
        omega
      exact no_closed_sub_s3 G h2.1 {z, a, b, w, w'} ⟨z, by simp⟩ hcard5 fun x hx t hxt => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with h | h | h | h | h <;> rw [h] at hxt
        · have hm : t ∈ G.neighborFinset z := (G.mem_neighborFinset z t).mpr hxt
          rw [hNz] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with h1 | h1 <;> simp [h1]
        · have hm : t ∈ G.neighborFinset a := (G.mem_neighborFinset a t).mpr hxt
          rw [hNa] at hm; rcases Finset.mem_insert.mp hm with h1 | hm2
          · simp [h1]
          · rw [hWeq] at hm2; simp only [Finset.mem_insert, Finset.mem_singleton] at hm2; rcases hm2 with h1 | h1 <;> simp [h1]
        · have hm : t ∈ G.neighborFinset b := (G.mem_neighborFinset b t).mpr hxt
          rw [hNb] at hm; rcases Finset.mem_insert.mp hm with h1 | hm2
          · simp [h1]
          · rw [hUeq, hu'_eq] at hm2; simp only [Finset.mem_insert, Finset.mem_singleton] at hm2; rcases hm2 with h1 | h1 <;> simp [h1]
        · have hm : t ∈ G.neighborFinset w := (G.mem_neighborFinset w t).mpr hxt
          rw [hNw] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with h1 | h1 | h1 <;> simp [h1]
        · have hm : t ∈ G.neighborFinset w' := (G.mem_neighborFinset w' t).mpr hxt
          rw [hNw'] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with h1 | h1 | h1 <;> simp [h1]
    have hw1u1 : w₁ ≠ u₁ := hdisj_wu w₁ (by simp) u₁ (by simp)
    have hw1u2 : w₁ ≠ u₂ := hdisj_wu w₁ (by simp) u₂ (by simp)
    have hw2u1 : w₂ ≠ u₁ := hdisj_wu w₂ (by simp) u₁ (by simp)
    have hw2u2 : w₂ ≠ u₂ := hdisj_wu w₂ (by simp) u₂ (by simp)
    let Core : Finset V := {z, a, w₁, w₂, b, u₁, u₂}
    have hCore7 : Core.card = 7 := by
      rw [Finset.card_insert_of_notMem (by simp [haz.symm, hw1z.symm, hw2z.symm, hbz.symm, hu1z.symm, hu2z.symm]),
          Finset.card_insert_of_notMem (by simp [hw1a.symm, hw2a.symm, hab, hu1a.symm, hu2a.symm]),
          Finset.card_insert_of_notMem (by simp [hw12, hw1b, hw1u1, hw1u2]),
          Finset.card_insert_of_notMem (by simp [hw2b, hw2u1, hw2u2]),
          Finset.card_insert_of_notMem (by simp [hu1b.symm, hu2b.symm]), Finset.card_pair hu12]
    let R6 : Finset V := Finset.univ \ Core
    obtain ⟨e₁, he1Eq⟩ := Finset.card_eq_one.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hw2a, (G.mem_neighborFinset w₁ w₂).mpr hw1w2⟩),
          Finset.card_erase_of_mem ((G.mem_neighborFinset w₁ a).mpr haw1.symm), G.card_neighborFinset_eq_degree, hall3 w₁ hw1z] :
      (((G.neighborFinset w₁).erase a).erase w₂).card = 1)
    obtain ⟨e₂, he2Eq⟩ := Finset.card_eq_one.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hw1a, (G.mem_neighborFinset w₂ w₁).mpr hw1w2.symm⟩),
          Finset.card_erase_of_mem ((G.mem_neighborFinset w₂ a).mpr haw2.symm), G.card_neighborFinset_eq_degree, hall3 w₂ hw2z] :
      (((G.neighborFinset w₂).erase a).erase w₁).card = 1)
    obtain ⟨f₁, hf1Eq⟩ := Finset.card_eq_one.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu2b, (G.mem_neighborFinset u₁ u₂).mpr hu1u2⟩),
          Finset.card_erase_of_mem ((G.mem_neighborFinset u₁ b).mpr hbu1.symm), G.card_neighborFinset_eq_degree, hall3 u₁ hu1z] :
      (((G.neighborFinset u₁).erase b).erase u₂).card = 1)
    obtain ⟨f₂, hf2Eq⟩ := Finset.card_eq_one.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu1b, (G.mem_neighborFinset u₂ u₁).mpr hu1u2.symm⟩),
          Finset.card_erase_of_mem ((G.mem_neighborFinset u₂ b).mpr hbu2.symm), G.card_neighborFinset_eq_degree, hall3 u₂ hu2z] :
      (((G.neighborFinset u₂).erase b).erase u₁).card = 1)
    have he1_m : e₁ ∈ ((G.neighborFinset w₁).erase a).erase w₂ := by rw [he1Eq]; simp
    have he2_m : e₂ ∈ ((G.neighborFinset w₂).erase a).erase w₁ := by rw [he2Eq]; simp
    have hf1_m : f₁ ∈ ((G.neighborFinset u₁).erase b).erase u₂ := by rw [hf1Eq]; simp
    have hf2_m : f₂ ∈ ((G.neighborFinset u₂).erase b).erase u₁ := by rw [hf2Eq]; simp
    have hw1e1 : G.Adj w₁ e₁ := (G.mem_neighborFinset w₁ e₁).mp (Finset.mem_erase.mp (Finset.mem_erase.mp he1_m).2).2
    have hw2e2 : G.Adj w₂ e₂ := (G.mem_neighborFinset w₂ e₂).mp (Finset.mem_erase.mp (Finset.mem_erase.mp he2_m).2).2
    have hu1f1 : G.Adj u₁ f₁ := (G.mem_neighborFinset u₁ f₁).mp (Finset.mem_erase.mp (Finset.mem_erase.mp hf1_m).2).2
    have hu2f2 : G.Adj u₂ f₂ := (G.mem_neighborFinset u₂ f₂).mp (Finset.mem_erase.mp (Finset.mem_erase.mp hf2_m).2).2
    have hNw1 : G.neighborFinset w₁ = {a, w₂, e₁} := by
      ext v; constructor
      · intro hv; by_cases h1 : v = a
        · simp [h1]
        · by_cases h2' : v = w₂
          · simp [h2']
          · have hm : v ∈ ((G.neighborFinset w₁).erase a).erase w₂ := Finset.mem_erase.mpr ⟨h2', Finset.mem_erase.mpr ⟨h1, hv⟩⟩
            rw [he1Eq, Finset.mem_singleton] at hm; simp [hm]
      · intro hv; simp at hv; rcases hv with h | h | h <;> rw [h]
        · exact (G.mem_neighborFinset w₁ a).mpr haw1.symm
        · exact (G.mem_neighborFinset w₁ w₂).mpr hw1w2
        · exact (G.mem_neighborFinset w₁ e₁).mpr hw1e1
    have hNw2 : G.neighborFinset w₂ = {a, w₁, e₂} := by
      ext v; constructor
      · intro hv; by_cases h1 : v = a
        · simp [h1]
        · by_cases h2' : v = w₁
          · simp [h2']
          · have hm : v ∈ ((G.neighborFinset w₂).erase a).erase w₁ := Finset.mem_erase.mpr ⟨h2', Finset.mem_erase.mpr ⟨h1, hv⟩⟩
            rw [he2Eq, Finset.mem_singleton] at hm; simp [hm]
      · intro hv; simp at hv; rcases hv with h | h | h <;> rw [h]
        · exact (G.mem_neighborFinset w₂ a).mpr haw2.symm
        · exact (G.mem_neighborFinset w₂ w₁).mpr hw1w2.symm
        · exact (G.mem_neighborFinset w₂ e₂).mpr hw2e2
    have hNu1 : G.neighborFinset u₁ = {b, u₂, f₁} := by
      ext v; constructor
      · intro hv; by_cases h1 : v = b
        · simp [h1]
        · by_cases h2' : v = u₂
          · simp [h2']
          · have hm : v ∈ ((G.neighborFinset u₁).erase b).erase u₂ := Finset.mem_erase.mpr ⟨h2', Finset.mem_erase.mpr ⟨h1, hv⟩⟩
            rw [hf1Eq, Finset.mem_singleton] at hm; simp [hm]
      · intro hv; simp at hv; rcases hv with h | h | h <;> rw [h]
        · exact (G.mem_neighborFinset u₁ b).mpr hbu1.symm
        · exact (G.mem_neighborFinset u₁ u₂).mpr hu1u2
        · exact (G.mem_neighborFinset u₁ f₁).mpr hu1f1
    have hNu2 : G.neighborFinset u₂ = {b, u₁, f₂} := by
      ext v; constructor
      · intro hv; by_cases h1 : v = b
        · simp [h1]
        · by_cases h2' : v = u₁
          · simp [h2']
          · have hm : v ∈ ((G.neighborFinset u₂).erase b).erase u₁ := Finset.mem_erase.mpr ⟨h2', Finset.mem_erase.mpr ⟨h1, hv⟩⟩
            rw [hf2Eq, Finset.mem_singleton] at hm; simp [hm]
      · intro hv; simp at hv; rcases hv with h | h | h <;> rw [h]
        · exact (G.mem_neighborFinset u₂ b).mpr hbu2.symm
        · exact (G.mem_neighborFinset u₂ u₁).mpr hu1u2.symm
        · exact (G.mem_neighborFinset u₂ f₂).mpr hu2f2
    have he1_out : e₁ ∈ R6 ∨ e₁ = u₁ ∨ e₁ = u₂ := by
      by_cases hR : e₁ ∈ R6
      · exact Or.inl hR
      · have hC : e₁ ∈ Core := by by_contra h; exact hR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ e₁, h⟩)
        simp [Core] at hC; rcases hC with h | h | h | h | h | h | h
        · have hm : w₁ ∈ G.neighborFinset z := (G.mem_neighborFinset z w₁).mpr (h ▸ hw1e1).symm; rw [hNz] at hm; simp [hw1a, hw1b] at hm
        · exact absurd h (Finset.mem_erase.mp (Finset.mem_erase.mp he1_m).2).1
        · rw [h] at hw1e1; exact absurd hw1e1 (G.loopless.irrefl w₁)
        · exact absurd h (Finset.mem_erase.mp he1_m).1
        · have hm : w₁ ∈ G.neighborFinset b := (G.mem_neighborFinset b w₁).mpr (h ▸ hw1e1).symm; rw [hNb] at hm; simp [hw1z, hw1u1, hw1u2] at hm
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
    have he2_out : e₂ ∈ R6 ∨ e₂ = u₁ ∨ e₂ = u₂ := by
      by_cases hR : e₂ ∈ R6
      · exact Or.inl hR
      · have hC : e₂ ∈ Core := by by_contra h; exact hR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ e₂, h⟩)
        simp [Core] at hC; rcases hC with h | h | h | h | h | h | h
        · have hm : w₂ ∈ G.neighborFinset z := (G.mem_neighborFinset z w₂).mpr (h ▸ hw2e2).symm; rw [hNz] at hm; simp [hw2a, hw2b] at hm
        · exact absurd h (Finset.mem_erase.mp (Finset.mem_erase.mp he2_m).2).1
        · exact absurd h (Finset.mem_erase.mp he2_m).1
        · rw [h] at hw2e2; exact absurd hw2e2 (G.loopless.irrefl w₂)
        · have hm : w₂ ∈ G.neighborFinset b := (G.mem_neighborFinset b w₂).mpr (h ▸ hw2e2).symm; rw [hNb] at hm; simp [hw2z, hw2u1, hw2u2] at hm
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
    have hf1_out : f₁ ∈ R6 ∨ f₁ = w₁ ∨ f₁ = w₂ := by
      by_cases hR : f₁ ∈ R6
      · exact Or.inl hR
      · have hC : f₁ ∈ Core := by by_contra h; exact hR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ f₁, h⟩)
        simp [Core] at hC; rcases hC with h | h | h | h | h | h | h
        · have hm : u₁ ∈ G.neighborFinset z := (G.mem_neighborFinset z u₁).mpr (h ▸ hu1f1).symm; rw [hNz] at hm; simp [hu1a, hu1b] at hm
        · have hm : u₁ ∈ G.neighborFinset a := (G.mem_neighborFinset a u₁).mpr (h ▸ hu1f1).symm; rw [hNa] at hm; simp [hu1z, hw1u1.symm, hw2u1.symm] at hm
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact absurd h (Finset.mem_erase.mp (Finset.mem_erase.mp hf1_m).2).1
        · rw [h] at hu1f1; exact absurd hu1f1 (G.loopless.irrefl u₁)
        · exact absurd h (Finset.mem_erase.mp hf1_m).1
    have hf2_out : f₂ ∈ R6 ∨ f₂ = w₁ ∨ f₂ = w₂ := by
      by_cases hR : f₂ ∈ R6
      · exact Or.inl hR
      · have hC : f₂ ∈ Core := by by_contra h; exact hR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ f₂, h⟩)
        simp [Core] at hC; rcases hC with h | h | h | h | h | h | h
        · have hm : u₂ ∈ G.neighborFinset z := (G.mem_neighborFinset z u₂).mpr (h ▸ hu2f2).symm; rw [hNz] at hm; simp [hu2a, hu2b] at hm
        · have hm : u₂ ∈ G.neighborFinset a := (G.mem_neighborFinset a u₂).mpr (h ▸ hu2f2).symm; rw [hNa] at hm; simp [hu2z, hw1u2.symm, hw2u2.symm] at hm
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact absurd h (Finset.mem_erase.mp (Finset.mem_erase.mp hf2_m).2).1
        · exact absurd h (Finset.mem_erase.mp hf2_m).1
        · rw [h] at hu2f2; exact absurd hu2f2 (G.loopless.irrefl u₂)
    by_cases hcross_wu : e₁ ∉ R6 ∨ e₂ ∉ R6
    · have hcall_cross : ∀ (wc wf uc uf ef ff : V),
          ({wc, wf} : Finset V) = {w₁, w₂} → wc ≠ wf → ({uc, uf} : Finset V) = {u₁, u₂} → uc ≠ uf →
          G.Adj wc uc → G.Adj wf ef → G.Adj uf ff →
          G.neighborFinset wf = {a, wc, ef} → G.neighborFinset uf = {b, uc, ff} → IsTraceable G := by
        intro wc wf uc uf ef ff hW hWne hU hUne hwcuc hwfef hufff hNwf hNuf
        have hwc_in : wc ∈ ({w₁, w₂} : Finset V) := by rw [← hW]; simp
        have hwf_in : wf ∈ ({w₁, w₂} : Finset V) := by rw [← hW]; simp
        have huc_in : uc ∈ ({u₁, u₂} : Finset V) := by rw [← hU]; simp
        have huf_in : uf ∈ ({u₁, u₂} : Finset V) := by rw [← hU]; simp
        have hawc : G.Adj a wc := by simp at hwc_in; rcases hwc_in with h | h <;> rw [h]; exact haw1; exact haw2
        have hwcwf : G.Adj wc wf := by
          simp at hwc_in hwf_in; rcases hwc_in with h1 | h1 <;> rcases hwf_in with h2' | h2'
          · exact absurd (h1.trans h2'.symm) hWne
          · rw [h1, h2']; exact hw1w2
          · rw [h1, h2']; exact hw1w2.symm
          · exact absurd (h1.trans h2'.symm) hWne
        have hufuc : G.Adj uf uc := by
          simp at huf_in huc_in; rcases huf_in with h1 | h1 <;> rcases huc_in with h2' | h2'
          · exact absurd (h1.trans h2'.symm) hUne.symm
          · rw [h1, h2']; exact hu1u2
          · rw [h1, h2']; exact hu1u2.symm
          · exact absurd (h1.trans h2'.symm) hUne.symm
        have hucb : G.Adj uc b := by simp at huc_in; rcases huc_in with h | h <;> rw [h]; exact hbu1.symm; exact hbu2.symm
        have hNa' : G.neighborFinset a = {z, wc, wf} := by rw [hW]; exact hNa
        have hNb' : G.neighborFinset b = {z, uc, uf} := by rw [hU]; exact hNb
        have hCore_eq : Core = {z, a, wc, wf, uf, uc, b} := by
          ext x; simp only [Core, Finset.mem_insert, Finset.mem_singleton]
          have hmW : (x = wc ∨ x = wf) ↔ (x = w₁ ∨ x = w₂) := by simpa using congrArg (x ∈ ·) hW
          have hmU : (x = uc ∨ x = uf) ↔ (x = u₁ ∨ x = u₂) := by simpa using congrArg (x ∈ ·) hU
          constructor
          · rintro (h | h | h | h | h | h | h)
            · simp [h]
            · simp [h]
            · rcases hmW.mpr (Or.inl h) with h' | h' <;> simp [h']
            · rcases hmW.mpr (Or.inr h) with h' | h' <;> simp [h']
            · simp [h]
            · rcases hmU.mpr (Or.inl h) with h' | h' <;> simp [h']
            · rcases hmU.mpr (Or.inr h) with h' | h' <;> simp [h']
          · rintro (h | h | h | h | h | h | h)
            · simp [h]
            · simp [h]
            · rcases hmW.mp (Or.inl h) with h' | h' <;> simp [h']
            · rcases hmW.mp (Or.inr h) with h' | h' <;> simp [h']
            · rcases hmU.mp (Or.inr h) with h' | h' <;> simp [h']
            · rcases hmU.mp (Or.inl h) with h' | h' <;> simp [h']
            · simp [h]
        have hwcz : wc ≠ z := by simp at hwc_in; rcases hwc_in with h | h <;> rw [h]; exact hw1z; exact hw2z
        have hucz : uc ≠ z := by simp at huc_in; rcases huc_in with h | h <;> rw [h]; exact hu1z; exact hu2z
        have hawf : a ≠ wf := by simp at hwf_in; rcases hwf_in with h | h <;> rw [h]; exact hw1a.symm; exact hw2a.symm
        have hauc : a ≠ uc := by simp at huc_in; rcases huc_in with h | h <;> rw [h]; exact hu1a.symm; exact hu2a.symm
        have hbuf : b ≠ uf := by simp at huf_in; rcases huf_in with h | h <;> rw [h]; exact hu1b.symm; exact hu2b.symm
        have hbwc : b ≠ wc := by simp at hwc_in; rcases hwc_in with h | h <;> rw [h]; exact hw1b.symm; exact hw2b.symm
        have hNwc : G.neighborFinset wc = {a, wf, uc} := (Finset.eq_of_subset_of_card_le
          (fun v hv => by simp at hv; rcases hv with h | h | h <;> rw [h]; exact (G.mem_neighborFinset wc a).mpr hawc.symm; exact (G.mem_neighborFinset wc wf).mpr hwcwf; exact (G.mem_neighborFinset wc uc).mpr hwcuc)
          (by rw [Finset.card_insert_of_notMem (by simp [hawf, hauc]), Finset.card_pair (hdisj_wu wf hwf_in uc huc_in), G.card_neighborFinset_eq_degree, hall3 wc hwcz])).symm
        have hNuc : G.neighborFinset uc = {b, uf, wc} := (Finset.eq_of_subset_of_card_le
          (fun v hv => by simp at hv; rcases hv with h | h | h <;> rw [h]; exact (G.mem_neighborFinset uc b).mpr hucb; exact (G.mem_neighborFinset uc uf).mpr hufuc.symm; exact (G.mem_neighborFinset uc wc).mpr hwcuc.symm)
          (by rw [Finset.card_insert_of_notMem (by simp [hbuf, hbwc]), Finset.card_pair (hdisj_wu wc hwc_in uf huf_in).symm, G.card_neighborFinset_eq_degree, hall3 uc hucz])).symm
        exact n13_subcase_cross_s3 G h2 hn13 hall3 hza hawc hwcwf hufuc hucb hwfef hufff
          (hCore_eq ▸ hCore7) hNz hNa' hNb' hNwc hNuc hNwf hNuf
      rcases hcross_wu with h1 | h2'
      · rcases he1_out.resolve_left h1 with h | h
        · exact hcall_cross w₁ w₂ u₁ u₂ e₂ f₂ rfl hw12 rfl hu12 (h ▸ hw1e1) hw2e2 hu2f2 hNw2 hNu2
        · exact hcall_cross w₁ w₂ u₂ u₁ e₂ f₁ rfl hw12 (Finset.pair_comm _ _) hu12.symm (h ▸ hw1e1) hw2e2 hu1f1 hNw2 hNu1
      · rcases he2_out.resolve_left h2' with h | h
        · exact hcall_cross w₂ w₁ u₁ u₂ e₁ f₂ (Finset.pair_comm _ _) hw12.symm rfl hu12 (h ▸ hw2e2) hw1e1 hu2f2 hNw1 hNu2
        · exact hcall_cross w₂ w₁ u₂ u₁ e₁ f₁ (Finset.pair_comm _ _) hw12.symm (Finset.pair_comm _ _) hu12.symm (h ▸ hw2e2) hw1e1 hu1f1 hNw1 hNu1
    · push Not at hcross_wu
      obtain ⟨he1R6, he2R6⟩ := hcross_wu
      have hf1R6 : f₁ ∈ R6 := by
        rcases hf1_out with h | h | h
        · exact h
        · exfalso; have hm : u₁ ∈ G.neighborFinset w₁ := (G.mem_neighborFinset w₁ u₁).mpr (h ▸ hu1f1).symm
          rw [hNw1] at hm; simp [hu1a, hw2u1.symm] at hm; exact (Finset.mem_sdiff.mp he1R6).2 (hm ▸ by simp [Core])
        · exfalso; have hm : u₁ ∈ G.neighborFinset w₂ := (G.mem_neighborFinset w₂ u₁).mpr (h ▸ hu1f1).symm
          rw [hNw2] at hm; simp [hu1a, hw1u1.symm] at hm; exact (Finset.mem_sdiff.mp he2R6).2 (hm ▸ by simp [Core])
      have hf2R6 : f₂ ∈ R6 := by
        rcases hf2_out with h | h | h
        · exact h
        · exfalso; have hm : u₂ ∈ G.neighborFinset w₁ := (G.mem_neighborFinset w₁ u₂).mpr (h ▸ hu2f2).symm
          rw [hNw1] at hm; simp [hu2a, hw2u2.symm] at hm; exact (Finset.mem_sdiff.mp he1R6).2 (hm ▸ by simp [Core])
        · exfalso; have hm : u₂ ∈ G.neighborFinset w₂ := (G.mem_neighborFinset w₂ u₂).mpr (h ▸ hu2f2).symm
          rw [hNw2] at hm; simp [hu2a, hw1u2.symm] at hm; exact (Finset.mem_sdiff.mp he2R6).2 (hm ▸ by simp [Core])
      exact n13_subcase_four_stubs_s3 G h2 hn13 hall3 hza haw1 haw2 hw1w2 hbu1 hbu2 hu1u2
        hw1e1 hw2e2 hu1f1 hu2f2 hw12 hu12 hw1u1 hw1u2 hw2u1 hw2u2 hCore7
        hNz hNa hNb hNw1 hNw2 hNu1 hNu2 he1R6 he2R6 hf1R6 hf2R6

/-! ### Section 4: Complete closure of `n = 12` (`delZ_s3_n12_twoConn`) -/

/-- `H₅` (`≥`-degree) Hamiltonian path: on a `5`-vertex Finset `S` with 3 distinct vertices
    `d, f₁, f₂ ∈ S` having `deg_S ≥ 2` and the other 2 vertices having `deg_S ≥ 3`,
    there is a `PathVec G 4` spanning `S` from `d` to `{f₁, f₂}`. -/
private lemma hamPath_S5_ge_s3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (hS5 : S.card = 5)
    {d f₁ f₂ : V} (hd : d ∈ S) (hf₁ : f₁ ∈ S) (hf₂ : f₂ ∈ S)
    (hdf₁ : d ≠ f₁) (hdf₂ : d ≠ f₂) (hf12 : f₁ ≠ f₂)
    (hdeg2 : 2 ≤ (G.neighborFinset d ∩ S).card ∧ 2 ≤ (G.neighborFinset f₁ ∩ S).card ∧ 2 ≤ (G.neighborFinset f₂ ∩ S).card)
    (hdeg3 : ∀ v ∈ S, v ≠ d → v ≠ f₁ → v ≠ f₂ → 3 ≤ (G.neighborFinset v ∩ S).card) :
    ∃ P : PathVec G 4, (∀ v, (∃ i, P.f i = v) ↔ v ∈ S) ∧
      P.f 0 = d ∧ (P.f (Fin.last 4) = f₁ ∨ P.f (Fin.last 4) = f₂) := by
  let T : Finset V := {d, f₁, f₂}
  have hT3 : T.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hdf₁, hdf₂]), Finset.card_pair hf12]
  have hTsub : T ⊆ S := fun v hv => by simp [T] at hv; rcases hv with rfl | rfl | rfl <;> assumption
  have hdiff2 : (S \ T).card = 2 := by rw [Finset.card_sdiff_of_subset hTsub, hS5, hT3]
  obtain ⟨x, y, hxy, hST⟩ := Finset.card_eq_two.mp hdiff2
  have hx_in : x ∈ S \ T := by rw [hST]; simp
  have hy_in : y ∈ S \ T := by rw [hST]; simp
  have hxS : x ∈ S := (Finset.mem_sdiff.mp hx_in).1
  have hyS : y ∈ S := (Finset.mem_sdiff.mp hy_in).1
  have hxT : x ∉ T := (Finset.mem_sdiff.mp hx_in).2
  have hyT : y ∉ T := (Finset.mem_sdiff.mp hy_in).2
  have hxd : x ≠ d := fun h => hxT (by simp [T, h])
  have hxf1 : x ≠ f₁ := fun h => hxT (by simp [T, h])
  have hxf2 : x ≠ f₂ := fun h => hxT (by simp [T, h])
  have hyd : y ≠ d := fun h => hyT (by simp [T, h])
  have hyf1 : y ≠ f₁ := fun h => hyT (by simp [T, h])
  have hyf2 : y ≠ f₂ := fun h => hyT (by simp [T, h])
  have hS_eq : S = {d, f₁, f₂, x, y} := by
    ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hvS
      by_cases hvT : v ∈ T
      · simp [T] at hvT; tauto
      · have : v ∈ S \ T := Finset.mem_sdiff.mpr ⟨hvS, hvT⟩
        rw [hST] at this; simp at this; tauto
    · rintro (rfl | rfl | rfl | rfl | rfl) <;> assumption
  have hdx3 : 3 ≤ (G.neighborFinset x ∩ S).card := hdeg3 x hxS hxd hxf1 hxf2
  have hdy3 : 3 ≤ (G.neighborFinset y ∩ S).card := hdeg3 y hyS hyd hyf1 hyf2
  have hpack : ∀ a1 a2 a3 a4 : V, [d, a1, a2, a3, a4].Nodup →
      (a1 ∈ S ∧ a2 ∈ S ∧ a3 ∈ S ∧ a4 ∈ S) → (a4 = f₁ ∨ a4 = f₂) →
      G.Adj d a1 → G.Adj a1 a2 → G.Adj a2 a3 → G.Adj a3 a4 →
      ∃ P : PathVec G 4, (∀ v, (∃ i, P.f i = v) ↔ v ∈ S) ∧
        P.f 0 = d ∧ (P.f (Fin.last 4) = f₁ ∨ P.f (Fin.last 4) = f₂) := by
    intro a1 a2 a3 a4 hnd hsub hend h01 h12 h23 h34
    obtain ⟨P, hPm, hP0, hPl⟩ := mkPathVec4_of_5 hS5 d a1 a2 a3 a4 hnd ⟨hd, hsub⟩ h01 h12 h23 h34
    exact ⟨P, hPm, hP0, hPl.symm ▸ hend⟩
  have hNx_all : ¬ G.Adj x y → G.neighborFinset x ∩ T = T := fun hna => Finset.eq_of_subset_of_card_le
    Finset.inter_subset_right (by
      have hsub : G.neighborFinset x ∩ S ⊆ G.neighborFinset x ∩ T := fun v hv => by
        have hxv := (G.mem_neighborFinset x v).mp (Finset.mem_inter.mp hv).1
        have hvS := (Finset.mem_inter.mp hv).2; rw [hS_eq] at hvS; simp at hvS
        rcases hvS with rfl | rfl | rfl | rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x v).mpr hxv, by simp [T]⟩
        · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x v).mpr hxv, by simp [T]⟩
        · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x v).mpr hxv, by simp [T]⟩
        · exact absurd hxv (G.loopless.irrefl v)
        · exact absurd hxv hna
      have := Finset.card_le_card hsub; rw [hT3]; omega)
  have hNy_all : ¬ G.Adj x y → G.neighborFinset y ∩ T = T := fun hna => Finset.eq_of_subset_of_card_le
    Finset.inter_subset_right (by
      have hsub : G.neighborFinset y ∩ S ⊆ G.neighborFinset y ∩ T := fun v hv => by
        have hyv := (G.mem_neighborFinset y v).mp (Finset.mem_inter.mp hv).1
        have hvS := (Finset.mem_inter.mp hv).2; rw [hS_eq] at hvS; simp at hvS
        rcases hvS with rfl | rfl | rfl | rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y v).mpr hyv, by simp [T]⟩
        · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y v).mpr hyv, by simp [T]⟩
        · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y v).mpr hyv, by simp [T]⟩
        · exact absurd hyv.symm hna
        · exact absurd hyv (G.loopless.irrefl v)
      have := Finset.card_le_card hsub; rw [hT3]; omega)
  by_cases hxy_a : G.Adj x y
  · have hNxT2 : 2 ≤ (G.neighborFinset x ∩ T).card := by
      have hsub : G.neighborFinset x ∩ S ⊆ insert y (G.neighborFinset x ∩ T) := fun v hv => by
        have hxv := (G.mem_neighborFinset x v).mp (Finset.mem_inter.mp hv).1
        have hvS := (Finset.mem_inter.mp hv).2; rw [hS_eq] at hvS; simp at hvS
        rcases hvS with rfl | rfl | rfl | rfl | rfl
        · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x v).mpr hxv, by simp [T]⟩)
        · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x v).mpr hxv, by simp [T]⟩)
        · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x v).mpr hxv, by simp [T]⟩)
        · exact absurd hxv (G.loopless.irrefl v)
        · exact Finset.mem_insert_self v _
      have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _); omega
    have hNyT2 : 2 ≤ (G.neighborFinset y ∩ T).card := by
      have hsub : G.neighborFinset y ∩ S ⊆ insert x (G.neighborFinset y ∩ T) := fun v hv => by
        have hyv := (G.mem_neighborFinset y v).mp (Finset.mem_inter.mp hv).1
        have hvS := (Finset.mem_inter.mp hv).2; rw [hS_eq] at hvS; simp at hvS
        rcases hvS with rfl | rfl | rfl | rfl | rfl
        · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y v).mpr hyv, by simp [T]⟩)
        · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y v).mpr hyv, by simp [T]⟩)
        · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y v).mpr hyv, by simp [T]⟩)
        · exact Finset.mem_insert_self v _
        · exact absurd hyv (G.loopless.irrefl v)
      have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _); omega
    have htwo_of : ∀ u : V, 2 ≤ (G.neighborFinset u ∩ T).card →
        (G.Adj u d ∧ G.Adj u f₁) ∨ (G.Adj u d ∧ G.Adj u f₂) ∨ (G.Adj u f₁ ∧ G.Adj u f₂) := by
      intro u hu
      by_contra hnone; push Not at hnone
      have hle1 : (G.neighborFinset u ∩ T).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
        have haT := (Finset.mem_inter.mp ha).2; have hbT := (Finset.mem_inter.mp hb).2
        have hua := (G.mem_neighborFinset u a).mp (Finset.mem_inter.mp ha).1
        have hub := (G.mem_neighborFinset u b).mp (Finset.mem_inter.mp hb).1
        simp [T] at haT hbT
        rcases haT with rfl | rfl | rfl <;> rcases hbT with rfl | rfl | rfl <;> first | rfl | exact absurd hub (hnone.1 hua) | exact absurd hua (hnone.1 hub) | exact absurd hub (hnone.2.1 hua) | exact absurd hua (hnone.2.1 hub) | exact absurd hub (hnone.2.2 hua) | exact absurd hua (hnone.2.2 hub)
      omega
    -- Direct check of the 3 × 3 = 9 pairs of adjacent subsets of `T` for `(x, y)`!
    have hsym_f : ∀ a b : V, a ∈ S → b ∈ S → d ≠ a → d ≠ b → a ≠ b →
        x ≠ a → x ≠ b → y ≠ a → y ≠ b → (a = f₁ ∧ b = f₂ ∨ a = f₂ ∧ b = f₁) →
        G.Adj d x → G.Adj x a → G.Adj y a → G.Adj y b →
        ∃ P : PathVec G 4, (∀ v, (∃ i, P.f i = v) ↔ v ∈ S) ∧
          P.f 0 = d ∧ (P.f (Fin.last 4) = f₁ ∨ P.f (Fin.last 4) = f₂) := by
      intro a b haS hbS hda hdb hab hxa hxb hya hyb hfab hdx hxa' hya' hyb'
      exact hpack x a y b (by simp [hxd.symm, hda, hyd.symm, hdb, hxa, hxy, hxb, hya.symm, hab, hyb])
        ⟨hxS, haS, hyS, hbS⟩ (by rcases hfab with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> tauto) hdx hxa' hya'.symm hyb'
    have hsym_xy : ∀ u v : V, u ∈ S → v ∈ S → u ≠ v → u ≠ d → u ≠ f₁ → u ≠ f₂ →
        v ≠ d → v ≠ f₁ → v ≠ f₂ → G.Adj u v →
        (G.Adj u d ∧ G.Adj u f₁ ∧ G.Adj v f₁ ∧ G.Adj v f₂) ∨
        (G.Adj u d ∧ G.Adj u f₂ ∧ G.Adj v f₂ ∧ G.Adj v f₁) →
        ∃ P : PathVec G 4, (∀ w, (∃ i, P.f i = w) ↔ w ∈ S) ∧
          P.f 0 = d ∧ (P.f (Fin.last 4) = f₁ ∨ P.f (Fin.last 4) = f₂) := by
      intro u v huS hvS huv hud huf1 huf2 hvd hvf1 hvf2 _ hcases
      rcases hcases with ⟨h1, h2', h3, h4⟩ | ⟨h1, h2', h3, h4⟩
      · exact hpack u f₁ v f₂ (by simp [hud.symm, hdf₁, hvd.symm, hdf₂, huf1, huv, huf2, hvf1.symm, hf12, hvf2])
          ⟨huS, hf₁, hvS, hf₂⟩ (Or.inr rfl) h1.symm h2' h3.symm h4
      · exact hpack u f₂ v f₁ (by simp [hud.symm, hdf₂, hvd.symm, hdf₁, huf2, huv, huf1, hvf2.symm, hf12.symm, hvf1])
          ⟨huS, hf₂, hvS, hf₁⟩ (Or.inl rfl) h1.symm h2' h3.symm h4
    rcases htwo_of x hNxT2 with ⟨hxd_a, hxf1_a⟩ | ⟨hxd_a, hxf2_a⟩ | ⟨hxf1_a, hxf2_a⟩
    · rcases htwo_of y hNyT2 with ⟨hyd_a, hyf1_a⟩ | ⟨hyd_a, hyf2_a⟩ | ⟨hyf1_a, hyf2_a⟩
      · -- Both hit `{d, f₁}`! Check `f₂` (`deg_S(f₂) ≥ 2`)!
        by_cases hxf2_a : G.Adj x f₂
        · exact hpack y f₁ x f₂ (by simp [hyd.symm, hdf₁, hxd.symm, hdf₂, hyf1, hxy.symm, hyf2, hxf1.symm, hf12, hxf2])
            ⟨hyS, hf₁, hxS, hf₂⟩ (Or.inr rfl) hyd_a.symm hyf1_a hxf1_a.symm hxf2_a
        · by_cases hyf2_a : G.Adj y f₂
          · exact hpack x f₁ y f₂ (by simp [hxd.symm, hdf₁, hyd.symm, hdf₂, hxf1, hxy, hxf2, hyf1.symm, hf12, hyf2])
              ⟨hxS, hf₁, hyS, hf₂⟩ (Or.inr rfl) hxd_a.symm hxf1_a hyf1_a.symm hyf2_a
          · have hsub : G.neighborFinset f₂ ∩ S ⊆ {d, f₁} := fun v hv => by
              have hf2v := (G.mem_neighborFinset f₂ v).mp (Finset.mem_inter.mp hv).1
              have hvS := (Finset.mem_inter.mp hv).2; rw [hS_eq] at hvS; simp at hvS
              rcases hvS with rfl | rfl | rfl | rfl | rfl
              · simp
              · simp
              · exact absurd hf2v (G.loopless.irrefl v)
              · exact absurd hf2v.symm hxf2_a
              · exact absurd hf2v.symm hyf2_a
            have hEq : G.neighborFinset f₂ ∩ S = {d, f₁} :=
              Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hdf₁]; exact hdeg2.2.2)
            have hf2f1 : G.Adj f₂ f₁ := (G.mem_neighborFinset f₂ f₁).mp (Finset.mem_inter.mp (by rw [hEq]; simp)).1
            exact hpack x y f₁ f₂ (by simp [hxd.symm, hyd.symm, hdf₁, hdf₂, hxy, hxf1, hxf2, hyf1, hyf2, hf12])
              ⟨hxS, hyS, hf₁, hf₂⟩ (Or.inr rfl) hxd_a.symm hxy_a hyf1_a hf2f1.symm
      · -- `x ~ d, f₁` and `y ~ d, f₂`! Check `f₁ ~ f₂` vs `f₁ ~ d` vs `f₁ ~ y`!
        by_cases hyf1_a : G.Adj y f₁
        · exact hpack x f₁ y f₂ (by simp [hxd.symm, hdf₁, hyd.symm, hdf₂, hxf1, hxy, hxf2, hyf1.symm, hf12, hyf2])
            ⟨hxS, hf₁, hyS, hf₂⟩ (Or.inr rfl) hxd_a.symm hxf1_a hyf1_a.symm hyf2_a
        · by_cases hf1f2 : G.Adj f₁ f₂
          · exact hpack x y f₂ f₁ (by simp [hxd.symm, hyd.symm, hdf₂, hdf₁, hxy, hxf2, hxf1, hyf2, hyf1, hf12.symm])
              ⟨hxS, hyS, hf₂, hf₁⟩ (Or.inl rfl) hxd_a.symm hxy_a hyf2_a hf1f2.symm
          · have hsub : G.neighborFinset f₁ ∩ S ⊆ {d, x} := fun v hv => by
              have hf1v := (G.mem_neighborFinset f₁ v).mp (Finset.mem_inter.mp hv).1
              have hvS := (Finset.mem_inter.mp hv).2; rw [hS_eq] at hvS; simp at hvS
              rcases hvS with rfl | rfl | rfl | rfl | rfl
              · simp
              · exact absurd hf1v (G.loopless.irrefl v)
              · exact absurd hf1v hf1f2
              · simp
              · exact absurd hf1v.symm hyf1_a
            have hEq : G.neighborFinset f₁ ∩ S = {d, x} :=
              Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hxd.symm]; exact hdeg2.2.1)
            have hdf1_a : G.Adj d f₁ := ((G.mem_neighborFinset f₁ d).mp (Finset.mem_inter.mp (by rw [hEq]; simp)).1).symm
            exact hpack f₁ x y f₂ (by simp [hdf₁, hxd.symm, hyd.symm, hdf₂, hxf1.symm, hyf1.symm, hf12, hxy, hxf2, hyf2])
              ⟨hf₁, hxS, hyS, hf₂⟩ (Or.inr rfl) hdf1_a hxf1_a.symm hxy_a hyf2_a
      · exact hsym_xy x y hxS hyS hxy hxd hxf1 hxf2 hyd hyf1 hyf2 hxy_a (Or.inl ⟨hxd_a, hxf1_a, hyf1_a, hyf2_a⟩)
    · rcases htwo_of y hNyT2 with ⟨hyd_a, hyf1_a⟩ | ⟨hyd_a, hyf2_a⟩ | ⟨hyf1_a, hyf2_a⟩
      · -- `x ~ d, f₂` and `y ~ d, f₁`!
        by_cases hxf1_a : G.Adj x f₁
        · exact hpack y f₁ x f₂ (by simp [hyd.symm, hdf₁, hxd.symm, hdf₂, hyf1, hxy.symm, hyf2, hxf1.symm, hf12, hxf2])
            ⟨hyS, hf₁, hxS, hf₂⟩ (Or.inr rfl) hyd_a.symm hyf1_a hxf1_a.symm hxf2_a
        · by_cases hf1f2 : G.Adj f₁ f₂
          · exact hpack y x f₂ f₁ (by simp [hyd.symm, hxd.symm, hdf₂, hdf₁, hxy.symm, hyf2, hyf1, hxf2, hxf1, hf12.symm])
              ⟨hyS, hxS, hf₂, hf₁⟩ (Or.inl rfl) hyd_a.symm hxy_a.symm hxf2_a hf1f2.symm
          · have hsub : G.neighborFinset f₁ ∩ S ⊆ {d, y} := fun v hv => by
              have hf1v := (G.mem_neighborFinset f₁ v).mp (Finset.mem_inter.mp hv).1
              have hvS := (Finset.mem_inter.mp hv).2; rw [hS_eq] at hvS; simp at hvS
              rcases hvS with rfl | rfl | rfl | rfl | rfl
              · simp
              · exact absurd hf1v (G.loopless.irrefl v)
              · exact absurd hf1v hf1f2
              · exact absurd hf1v.symm hxf1_a
              · simp
            have hEq : G.neighborFinset f₁ ∩ S = {d, y} :=
              Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hyd.symm]; exact hdeg2.2.1)
            have hdf1_a : G.Adj d f₁ := ((G.mem_neighborFinset f₁ d).mp (Finset.mem_inter.mp (by rw [hEq]; simp)).1).symm
            exact hpack f₁ y x f₂ (by simp [hdf₁, hyd.symm, hxd.symm, hdf₂, hyf1.symm, hxf1.symm, hf12, hxy.symm, hyf2, hxf2])
              ⟨hf₁, hyS, hxS, hf₂⟩ (Or.inr rfl) hdf1_a hyf1_a.symm hxy_a.symm hxf2_a
      · -- Both hit `{d, f₂}`! Check `f₁` (`deg_S(f₁) ≥ 2`)!
        by_cases hxf1_a : G.Adj x f₁
        · exact hpack y f₂ x f₁ (by simp [hyd.symm, hdf₂, hxd.symm, hdf₁, hyf2, hxy.symm, hyf1, hxf2.symm, hf12.symm, hxf1])
            ⟨hyS, hf₂, hxS, hf₁⟩ (Or.inl rfl) hyd_a.symm hyf2_a hxf2_a.symm hxf1_a
        · by_cases hyf1_a : G.Adj y f₁
          · exact hpack x f₂ y f₁ (by simp [hxd.symm, hdf₂, hyd.symm, hdf₁, hxf2, hxy, hxf1, hyf2.symm, hf12.symm, hyf1])
              ⟨hxS, hf₂, hyS, hf₁⟩ (Or.inl rfl) hxd_a.symm hxf2_a hyf2_a.symm hyf1_a
          · have hsub : G.neighborFinset f₁ ∩ S ⊆ {d, f₂} := fun v hv => by
              have hf1v := (G.mem_neighborFinset f₁ v).mp (Finset.mem_inter.mp hv).1
              have hvS := (Finset.mem_inter.mp hv).2; rw [hS_eq] at hvS; simp at hvS
              rcases hvS with rfl | rfl | rfl | rfl | rfl
              · simp
              · exact absurd hf1v (G.loopless.irrefl v)
              · simp
              · exact absurd hf1v.symm hxf1_a
              · exact absurd hf1v.symm hyf1_a
            have hEq : G.neighborFinset f₁ ∩ S = {d, f₂} :=
              Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hdf₂]; exact hdeg2.2.1)
            have hf1f2 : G.Adj f₁ f₂ := (G.mem_neighborFinset f₁ f₂).mp (Finset.mem_inter.mp (by rw [hEq]; simp)).1
            exact hpack x y f₂ f₁ (by simp [hxd.symm, hyd.symm, hdf₂, hdf₁, hxy, hxf2, hxf1, hyf2, hyf1, hf12.symm])
              ⟨hxS, hyS, hf₂, hf₁⟩ (Or.inl rfl) hxd_a.symm hxy_a hyf2_a hf1f2.symm
      · exact hsym_xy x y hxS hyS hxy hxd hxf1 hxf2 hyd hyf1 hyf2 hxy_a (Or.inr ⟨hxd_a, hxf2_a, hyf2_a, hyf1_a⟩)
    · rcases htwo_of y hNyT2 with ⟨hyd_a, hyf1_a⟩ | ⟨hyd_a, hyf2_a⟩ | ⟨hyf1_a, hyf2_a⟩
      · exact hsym_xy y x hyS hxS hxy.symm hyd hyf1 hyf2 hxd hxf1 hxf2 hxy_a.symm (Or.inl ⟨hyd_a, hyf1_a, hxf1_a, hxf2_a⟩)
      · exact hsym_xy y x hyS hxS hxy.symm hyd hyf1 hyf2 hxd hxf1 hxf2 hxy_a.symm (Or.inr ⟨hyd_a, hyf2_a, hxf2_a, hxf1_a⟩)
      · -- Both hit `{f₁, f₂}`! Check `d` (`deg_S(d) ≥ 2`)!
        by_cases hxd_a : G.Adj x d
        · exact hpack x f₁ y f₂ (by simp [hxd.symm, hdf₁, hyd.symm, hdf₂, hxf1, hxy, hxf2, hyf1.symm, hf12, hyf2])
            ⟨hxS, hf₁, hyS, hf₂⟩ (Or.inr rfl) hxd_a.symm hxf1_a hyf1_a.symm hyf2_a
        · by_cases hyd_a : G.Adj y d
          · exact hpack y f₁ x f₂ (by simp [hyd.symm, hdf₁, hxd.symm, hdf₂, hyf1, hxy.symm, hyf2, hxf1.symm, hf12, hxf2])
              ⟨hyS, hf₁, hxS, hf₂⟩ (Or.inr rfl) hyd_a.symm hyf1_a hxf1_a.symm hxf2_a
          · have hsub : G.neighborFinset d ∩ S ⊆ {f₁, f₂} := fun v hv => by
              have hdv := (G.mem_neighborFinset d v).mp (Finset.mem_inter.mp hv).1
              have hvS := (Finset.mem_inter.mp hv).2; rw [hS_eq] at hvS; simp at hvS
              rcases hvS with rfl | rfl | rfl | rfl | rfl
              · exact absurd hdv (G.loopless.irrefl v)
              · simp
              · simp
              · exact absurd hdv.symm hxd_a
              · exact absurd hdv.symm hyd_a
            have hEq : G.neighborFinset d ∩ S = {f₁, f₂} :=
              Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hf12]; exact hdeg2.1)
            have hdf1_a : G.Adj d f₁ := (G.mem_neighborFinset d f₁).mp (Finset.mem_inter.mp (by rw [hEq]; simp)).1
            exact hpack f₁ x y f₂ (by simp [hdf₁, hxd.symm, hyd.symm, hdf₂, hxf1.symm, hyf1.symm, hf12, hxy, hxf2, hyf2])
              ⟨hf₁, hxS, hyS, hf₂⟩ (Or.inr rfl) hdf1_a hxf1_a.symm hxy_a hyf2_a
  · -- `x ≁ y`: BOTH `x` and `y` hit all 3 of `{d, f₁, f₂}`!
    have hNx := hNx_all hxy_a; have hNy := hNy_all hxy_a
    have hxd_a : G.Adj d x := ((G.mem_neighborFinset x d).mp (Finset.mem_inter.mp (by rw [hNx]; simp [T])).1).symm
    have hxf1_a : G.Adj x f₁ := (G.mem_neighborFinset x f₁).mp (Finset.mem_inter.mp (by rw [hNx]; simp [T])).1
    have hyf1_a : G.Adj y f₁ := (G.mem_neighborFinset y f₁).mp (Finset.mem_inter.mp (by rw [hNy]; simp [T])).1
    have hyf2_a : G.Adj y f₂ := (G.mem_neighborFinset y f₂).mp (Finset.mem_inter.mp (by rw [hNy]; simp [T])).1
    exact hpack x f₁ y f₂ (by simp [hxd.symm, hdf₁, hyd.symm, hdf₂, hxf1, hxy, hxf2, hyf1.symm, hf12, hyf2])
      ⟨hxS, hf₁, hyS, hf₂⟩ (Or.inr rfl) hxd_a hxf1_a hyf1_a.symm hyf2_a

/-- `B₅ = N[v₀]` Hamiltonian path: for `deg(v₀) = 4` where every `w ∈ N(v₀)` has a neighbor in `N(v₀)`,
    given disjoint `S₁, S₂ ⊆ N(v₀)` with either `(|S₁| = 2 ∧ |S₂| = 2)` or
    `(|S₁| = 1 ∧ |S₂| ≥ 2 ∧ ∀ w₁ ∈ S₁, (N(w₁) ∩ N(v₀)).card = 1)`,
    there is a `PathVec G 4` spanning `N[v₀]` from `S₁` to `S₂`. -/
private lemma hamPath_B5_s3 (G : SimpleGraph V) [DecidableRel G.Adj]
    {v₀ : V} (hdv0 : G.degree v₀ = 4)
    (hno_iso : ∀ w ∈ G.neighborFinset v₀, (G.neighborFinset w ∩ G.neighborFinset v₀).Nonempty)
    {S₁ S₂ : Finset V} (hS1_sub : S₁ ⊆ G.neighborFinset v₀) (hS2_sub : S₂ ⊆ G.neighborFinset v₀)
    (hdisj : Disjoint S₁ S₂) (hS1_ne : S₁.Nonempty) (hS2_ge2 : 2 ≤ S₂.card)
    (hcond : S₁.card = 2 ∨ ∀ w ∈ S₁, (G.neighborFinset w ∩ G.neighborFinset v₀).card = 1) :
    ∃ P : PathVec G 4, (∀ v, (∃ i, P.f i = v) ↔ v ∈ insert v₀ (G.neighborFinset v₀)) ∧
      P.f 0 ∈ S₁ ∧ P.f (Fin.last 4) ∈ S₂ := by
  let N0 := G.neighborFinset v₀
  let B5 := insert v₀ N0
  have hv0N : v₀ ∉ N0 := fun h => G.loopless.irrefl v₀ ((G.mem_neighborFinset v₀ v₀).mp h)
  have hN0_4 : N0.card = 4 := by rw [G.card_neighborFinset_eq_degree, hdv0]
  have hB5_5 : B5.card = 5 := by rw [Finset.card_insert_of_notMem hv0N, hN0_4]
  obtain ⟨x₁, hx1S1⟩ := hS1_ne
  have hx1N : x₁ ∈ N0 := hS1_sub hx1S1
  obtain ⟨x₂, hx2_in⟩ := hno_iso x₁ hx1N
  have hx1x2 : G.Adj x₁ x₂ := (G.mem_neighborFinset x₁ x₂).mp (Finset.mem_inter.mp hx2_in).1
  have hx2N : x₂ ∈ N0 := (Finset.mem_inter.mp hx2_in).2
  have h2rem : ((N0.erase x₁).erase x₂).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx1x2.ne.symm, hx2N⟩), Finset.card_erase_of_mem hx1N, hN0_4]
  obtain ⟨x₃, x₄, hx34, hremEq⟩ := Finset.card_eq_two.mp h2rem
  have hx3_m : x₃ ∈ (N0.erase x₁).erase x₂ := by rw [hremEq]; simp
  have hx4_m : x₄ ∈ (N0.erase x₁).erase x₂ := by rw [hremEq]; simp
  have hx32 : x₃ ≠ x₂ := (Finset.mem_erase.mp hx3_m).1
  have hx31 : x₃ ≠ x₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx3_m).2).1
  have hx3N : x₃ ∈ N0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx3_m).2).2
  have hx42 : x₄ ≠ x₂ := (Finset.mem_erase.mp hx4_m).1
  have hx41 : x₄ ≠ x₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx4_m).2).1
  have hx4N : x₄ ∈ N0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx4_m).2).2
  have hv0x1 : G.Adj v₀ x₁ := (G.mem_neighborFinset v₀ x₁).mp hx1N
  have hv0x2 : G.Adj v₀ x₂ := (G.mem_neighborFinset v₀ x₂).mp hx2N
  have hv0x3 : G.Adj v₀ x₃ := (G.mem_neighborFinset v₀ x₃).mp hx3N
  have hv0x4 : G.Adj v₀ x₄ := (G.mem_neighborFinset v₀ x₄).mp hx4N
  have hN0_eq : N0 = {x₁, x₂, x₃, x₄} := by
    ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hvN
      by_cases h1 : v = x₁
      · exact Or.inl h1
      · by_cases h2' : v = x₂
        · exact Or.inr (Or.inl h2')
        · have : v ∈ (N0.erase x₁).erase x₂ := Finset.mem_erase.mpr ⟨h2', Finset.mem_erase.mpr ⟨h1, hvN⟩⟩
          rw [hremEq] at this; simp at this; tauto
    · rintro (rfl | rfl | rfl | rfl) <;> assumption
  have hpack : ∀ a0 a1 a2 a3 a4 : V, [a0, a1, a2, a3, a4].Nodup →
      (a0 ∈ B5 ∧ a1 ∈ B5 ∧ a2 ∈ B5 ∧ a3 ∈ B5 ∧ a4 ∈ B5) → a0 ∈ S₁ → a4 ∈ S₂ →
      G.Adj a0 a1 → G.Adj a1 a2 → G.Adj a2 a3 → G.Adj a3 a4 →
      ∃ P : PathVec G 4, (∀ v, (∃ i, P.f i = v) ↔ v ∈ B5) ∧ P.f 0 ∈ S₁ ∧ P.f (Fin.last 4) ∈ S₂ := by
    intro a0 a1 a2 a3 a4 hnd hsub h0 h4 e01 e12 e23 e34
    obtain ⟨P, hPm, hP0, hPl⟩ := mkPathVec4_of_5 hB5_5 a0 a1 a2 a3 a4 hnd hsub e01 e12 e23 e34
    exact ⟨P, hPm, hP0.symm ▸ h0, hPl.symm ▸ h4⟩
  have hx1_notS2 : x₁ ∉ S₂ := Finset.disjoint_left.mp hdisj hx1S1
  have hhit34 : x₃ ∈ S₂ ∨ x₄ ∈ S₂ := by
    by_contra hnone; push Not at hnone
    have hsub : S₂ ⊆ {x₂} := fun v hv => by
      have hvN : v ∈ N0 := hS2_sub hv; rw [hN0_eq] at hvN; simp at hvN
      rcases hvN with rfl | rfl | rfl | rfl
      · exact absurd hv hx1_notS2
      · simp
      · exact absurd hv hnone.1
      · exact absurd hv hnone.2
    have := Finset.card_le_card hsub; rw [Finset.card_singleton] at this; omega
  by_cases hx34_a : G.Adj x₃ x₄
  · rcases hhit34 with hx3S2 | hx4S2
    · exact hpack x₁ x₂ v₀ x₄ x₃
        (by simp [hx1x2.ne, hv0x1.ne.symm, hx41.symm, hx31.symm, hv0x2.ne.symm, hx42.symm, hx32.symm, hv0x4.ne, hv0x3.ne, hx34.symm])
        ⟨Finset.mem_insert_of_mem hx1N, Finset.mem_insert_of_mem hx2N, Finset.mem_insert_self v₀ N0, Finset.mem_insert_of_mem hx4N, Finset.mem_insert_of_mem hx3N⟩
        hx1S1 hx3S2 hx1x2 hv0x2.symm hv0x4 hx34_a.symm
    · exact hpack x₁ x₂ v₀ x₃ x₄
        (by simp [hx1x2.ne, hv0x1.ne.symm, hx31.symm, hx41.symm, hv0x2.ne.symm, hx32.symm, hx42.symm, hv0x3.ne, hv0x4.ne, hx34])
        ⟨Finset.mem_insert_of_mem hx1N, Finset.mem_insert_of_mem hx2N, Finset.mem_insert_self v₀ N0, Finset.mem_insert_of_mem hx3N, Finset.mem_insert_of_mem hx4N⟩
        hx1S1 hx4S2 hx1x2 hv0x2.symm hv0x3 hx34_a
  · -- `x₃ ≁ x₄`: each of `x₃, x₄` hits `{x₁, x₂}`!
    have hx3_hit : G.Adj x₃ x₁ ∨ G.Adj x₃ x₂ := by
      obtain ⟨u, hu⟩ := hno_iso x₃ hx3N
      have h3u := (G.mem_neighborFinset x₃ u).mp (Finset.mem_inter.mp hu).1
      have huN : u ∈ N0 := (Finset.mem_inter.mp hu).2; rw [hN0_eq] at huN; simp at huN
      rcases huN with rfl | rfl | rfl | rfl
      · exact Or.inl h3u
      · exact Or.inr h3u
      · exact absurd h3u (G.loopless.irrefl u)
      · exact absurd h3u hx34_a
    have hx4_hit : G.Adj x₄ x₁ ∨ G.Adj x₄ x₂ := by
      obtain ⟨u, hu⟩ := hno_iso x₄ hx4N
      have h4u := (G.mem_neighborFinset x₄ u).mp (Finset.mem_inter.mp hu).1
      have huN : u ∈ N0 := (Finset.mem_inter.mp hu).2; rw [hN0_eq] at huN; simp at huN
      rcases huN with rfl | rfl | rfl | rfl
      · exact Or.inl h4u
      · exact Or.inr h4u
      · exact absurd h4u.symm hx34_a
      · exact absurd h4u (G.loopless.irrefl u)
    by_cases hboth2 : G.Adj x₃ x₂ ∧ G.Adj x₄ x₂
    · rcases hhit34 with hx3S2 | hx4S2
      · exact hpack x₁ x₂ x₄ v₀ x₃
          (by simp [hx1x2.ne, hx41.symm, hv0x1.ne.symm, hx31.symm, hx42.symm, hv0x2.ne.symm, hx32.symm, hv0x4.ne.symm, hx34.symm, hv0x3.ne])
          ⟨Finset.mem_insert_of_mem hx1N, Finset.mem_insert_of_mem hx2N, Finset.mem_insert_of_mem hx4N, Finset.mem_insert_self v₀ N0, Finset.mem_insert_of_mem hx3N⟩
          hx1S1 hx3S2 hx1x2 hboth2.2.symm hv0x4.symm hv0x3
      · exact hpack x₁ x₂ x₃ v₀ x₄
          (by simp [hx1x2.ne, hx31.symm, hv0x1.ne.symm, hx41.symm, hx32.symm, hv0x2.ne.symm, hx42.symm, hv0x3.ne.symm, hx34, hv0x4.ne])
          ⟨Finset.mem_insert_of_mem hx1N, Finset.mem_insert_of_mem hx2N, Finset.mem_insert_of_mem hx3N, Finset.mem_insert_self v₀ N0, Finset.mem_insert_of_mem hx4N⟩
          hx1S1 hx4S2 hx1x2 hboth2.1.symm hv0x3.symm hv0x4
    · rcases hx3_hit with hx31_a | hx32_a
      · rcases hx4_hit with hx41_a | hx42_a
        · -- `x₁` is adjacent to ALL of `{x₂, x₃, x₄}` → MUST have `|S₁| = 2`!
          have hS1_2 : S₁.card = 2 := hcond.resolve_right fun hdeg1 => by
            have h1 := hdeg1 x₁ hx1S1
            have hsub : ({x₂, x₃} : Finset V) ⊆ G.neighborFinset x₁ ∩ N0 := fun v hv => by
              simp at hv; rcases hv with h2 | h3
              · rw [h2]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x₁ x₂).mpr hx1x2, hx2N⟩
              · rw [h3]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x₁ x₃).mpr hx31_a.symm, hx3N⟩
            have := Finset.card_le_card hsub; rw [Finset.card_pair hx32.symm, h1] at this; omega
          obtain ⟨s, hsEq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hx1S1, hS1_2] : (S₁.erase x₁).card = 1)
          have hs_m : s ∈ S₁.erase x₁ := by rw [hsEq]; simp
          have hsx1 : s ≠ x₁ := (Finset.mem_erase.mp hs_m).1
          have hsS1 : s ∈ S₁ := (Finset.mem_erase.mp hs_m).2
          have hsN : s ∈ N0 := hS1_sub hsS1
          have hS2_eq : S₂ = (N0.erase x₁).erase s := Finset.eq_of_subset_of_card_le
            (fun v hv => Finset.mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp hdisj hsS1 (h ▸ hv),
              Finset.mem_erase.mpr ⟨fun h => hx1_notS2 (h ▸ hv), hS2_sub hv⟩⟩)
            (by rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hsx1, hsN⟩), Finset.card_erase_of_mem hx1N, hN0_4]; omega)
          obtain ⟨t₁, t₂, ht12, hS2pair⟩ := Finset.card_eq_two.mp (show S₂.card = 2 by
            rw [hS2_eq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hsx1, hsN⟩), Finset.card_erase_of_mem hx1N, hN0_4])
          have ht1S2 : t₁ ∈ S₂ := by rw [hS2pair]; simp
          have ht2S2 : t₂ ∈ S₂ := by rw [hS2pair]; simp
          have ht1N : t₁ ∈ N0 := hS2_sub ht1S2
          have ht2N : t₂ ∈ N0 := hS2_sub ht2S2
          have hall_x1 : ∀ u ∈ N0, u ≠ x₁ → G.Adj x₁ u := fun u hu hux1 => by
            rw [hN0_eq] at hu; simp [hux1] at hu
            rcases hu with rfl | rfl | rfl; exact hx1x2; exact hx31_a.symm; exact hx41_a.symm
          have ht1x1 : t₁ ≠ x₁ := fun h => hx1_notS2 (h ▸ ht1S2)
          have ht2x1 : t₂ ≠ x₁ := fun h => hx1_notS2 (h ▸ ht2S2)
          have hst1 : s ≠ t₁ := fun h => Finset.disjoint_left.mp hdisj hsS1 (h ▸ ht1S2)
          have hst2 : s ≠ t₂ := fun h => Finset.disjoint_left.mp hdisj hsS1 (h ▸ ht2S2)
          have hv0s : G.Adj v₀ s := (G.mem_neighborFinset v₀ s).mp hsN
          have hv0t1 : G.Adj v₀ t₁ := (G.mem_neighborFinset v₀ t₁).mp ht1N
          have hv0t2 : G.Adj v₀ t₂ := (G.mem_neighborFinset v₀ t₂).mp ht2N
          exact hpack s x₁ t₁ v₀ t₂
            (by simp [hsx1, hst1, hv0s.ne.symm, hst2, ht1x1.symm, hv0x1.ne.symm, ht2x1.symm, hv0t1.ne.symm, ht12, hv0t2.ne])
            ⟨Finset.mem_insert_of_mem hsN, Finset.mem_insert_of_mem hx1N, Finset.mem_insert_of_mem ht1N, Finset.mem_insert_self v₀ N0, Finset.mem_insert_of_mem ht2N⟩
            hsS1 ht2S2 (hall_x1 s hsN hsx1).symm (hall_x1 t₁ ht1N ht1x1) hv0t1.symm hv0t2
        · -- `x₃ ~ x₁` AND `x₄ ~ x₂`!
          rcases hhit34 with hx3S2 | hx4S2
          · exact hpack x₁ x₂ x₄ v₀ x₃
              (by simp [hx1x2.ne, hx41.symm, hv0x1.ne.symm, hx31.symm, hx42.symm, hv0x2.ne.symm, hx32.symm, hv0x4.ne.symm, hx34.symm, hv0x3.ne])
              ⟨Finset.mem_insert_of_mem hx1N, Finset.mem_insert_of_mem hx2N, Finset.mem_insert_of_mem hx4N, Finset.mem_insert_self v₀ N0, Finset.mem_insert_of_mem hx3N⟩
              hx1S1 hx3S2 hx1x2 hx42_a.symm hv0x4.symm hv0x3
          · exact hpack x₁ x₃ v₀ x₂ x₄
              (by simp [hx31.symm, hv0x1.ne.symm, hx1x2.ne, hx41.symm, hv0x3.ne.symm, hx32, hx34, hv0x2.ne, hv0x4.ne, hx42.symm])
              ⟨Finset.mem_insert_of_mem hx1N, Finset.mem_insert_of_mem hx3N, Finset.mem_insert_self v₀ N0, Finset.mem_insert_of_mem hx2N, Finset.mem_insert_of_mem hx4N⟩
              hx1S1 hx4S2 hx31_a.symm hv0x3.symm hv0x2 hx42_a.symm
      · -- `x₃ ~ x₂`, so MUST have `x₄ ~ x₁` (since `¬(x₃~x₂ ∧ x₄~x₂)`)!
        have hx41_a : G.Adj x₄ x₁ := hx4_hit.resolve_right (fun h => hboth2 ⟨hx32_a, h⟩)
        rcases hhit34 with hx3S2 | hx4S2
        · exact hpack x₁ x₄ v₀ x₂ x₃
            (by simp [hx41.symm, hv0x1.ne.symm, hx1x2.ne, hx31.symm, hv0x4.ne.symm, hx42, hx34.symm, hv0x2.ne, hv0x3.ne, hx32.symm])
            ⟨Finset.mem_insert_of_mem hx1N, Finset.mem_insert_of_mem hx4N, Finset.mem_insert_self v₀ N0, Finset.mem_insert_of_mem hx2N, Finset.mem_insert_of_mem hx3N⟩
            hx1S1 hx3S2 hx41_a.symm hv0x4.symm hv0x2 hx32_a.symm
        · exact hpack x₁ x₂ x₃ v₀ x₄
            (by simp [hx1x2.ne, hx31.symm, hv0x1.ne.symm, hx41.symm, hx32.symm, hv0x2.ne.symm, hx42.symm, hv0x3.ne.symm, hx34, hv0x4.ne])
            ⟨Finset.mem_insert_of_mem hx1N, Finset.mem_insert_of_mem hx2N, Finset.mem_insert_of_mem hx3N, Finset.mem_insert_self v₀ N0, Finset.mem_insert_of_mem hx4N⟩
            hx1S1 hx4S2 hx1x2 hx32_a.symm hv0x3.symm hv0x4

/-- Helper for `n = 12`: `Ls G < 6` forces `|N(w) \ N[v₀]| ≤ 1` for every degree-4 vertex `v₀` and `w ∈ N(v₀)`. -/
private lemma n12_ball_ext_le_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (h2 : IsTwoConnected G) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hn12 : Fintype.card V = 12) (hLs : Ls G < 6)
    {v₀ w : V} (hdv0 : G.degree v₀ = 4) (hv0w : G.Adj v₀ w) :
    (G.neighborFinset w \ insert v₀ (G.neighborFinset v₀)).card ≤ 1 := by
  have hdz2 := twoConn_min_deg_two_s3 G h2 (by omega) z
  let S1 := G.neighborFinset w \ insert v₀ (G.neighborFinset v₀)
  by_contra hgt; push Not at hgt
  change 1 < S1.card at hgt
  obtain ⟨T0, hT0, hmem0, hdeg0, hV0, hL0, _⟩ := star_seed_kwPsi G v₀ (by omega)
  have hw0 : w ∈ T0.verts := (hmem0 w).mpr (Or.inr hv0w)
  have hS1_disj : ∀ x ∈ S1, x ∉ T0.verts := fun x hx hm => by
    have hnot := (Finset.mem_sdiff.mp hx).2
    rcases (hmem0 x).mp hm with rfl | hv0x
    · exact hnot (Finset.mem_insert_self x _)
    · exact hnot (Finset.mem_insert_of_mem ((G.mem_neighborFinset v₀ x).mpr hv0x))
  have hS1_adj : ∀ x ∈ S1, G.Adj w x := fun x hx => (G.mem_neighborFinset w x).mp (Finset.mem_sdiff.mp hx).1
  let T1 := addStarSub T0 w hw0 S1 hS1_adj
  have hT1 := isTree_addStarSub G T0 hT0 w hw0 S1 hS1_disj hS1_adj
  have hV1 : T1.verts.toFinset.card = 5 + S1.card := by
    rw [card_verts_addStarSub G T0 w hw0 S1 hS1_disj hS1_adj, hV0, hdv0]
  have hL1 : (leafFinset T1).card = 3 + S1.card := by
    have h := card_leaf_addStarSub_of_leaf G T0 w hw0 (hdeg0 w hv0w) S1 (by omega) hS1_disj hS1_adj
    change (leafFinset T1).card + 1 = _ at h; rw [hL0, hdv0] at h; omega
  by_cases hL6 : 6 ≤ (leafFinset T1).card
  · exact absurd ((show (6 : ℝ) ≤ (leafFinset T1).card by exact_mod_cast hL6).trans (ls_ge_leaves_of_subtree G h2.1 T1 hT1)) (by linarith)
  · have hVlt : T1.verts.toFinset.card < Fintype.card V := by
      have hS1_le : S1.card ≤ G.degree w := (Finset.card_le_card Finset.sdiff_subset).trans (by rw [G.card_neighborFinset_eq_degree])
      have hdw4 := s3_11to13_max_deg_le_4 G h2 z hrest (by omega) hLs w
      omega
    have hpsi1 : (8 : ℤ) ≤ kwPsi G T1 := by unfold kwPsi; rw [hV1, hL1]; omega
    exact absurd (kw3_ls_ge_6_of_tree_seed G h2.1 z hdz2 hrest T1 hT1 (by omega) hVlt (Or.inr (by omega))) (by linarith)

/-- Helper for `n = 12`: `Ls G < 6` forces `|N(u) \ N[v₀]| ≤ 1` for every `u ∈ R₇` adjacent to `w ∈ N(v₀)`! -/
private lemma n12_target_ext_le_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (h2 : IsTwoConnected G) (z : V) (hdz : G.degree z < 3) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hn12 : Fintype.card V = 12) (hLs : Ls G < 6)
    {v₀ w u : V} (hdv0 : G.degree v₀ = 4) (hv0w : G.Adj v₀ w) (hwu : G.Adj w u)
    (huR : u ∉ insert v₀ (G.neighborFinset v₀)) :
    (G.neighborFinset u \ insert v₀ (G.neighborFinset v₀)).card ≤ 1 := by
  have hdz2 := twoConn_min_deg_two_s3 G h2 (by omega) z
  let B5 := insert v₀ (G.neighborFinset v₀)
  let S2 := G.neighborFinset u \ B5
  by_contra hgt; push Not at hgt
  change 1 < S2.card at hgt
  obtain ⟨T0, hT0, hmem0, hdeg0, hV0, hL0, _⟩ := star_seed_kwPsi G v₀ (by omega)
  have hT0_eq : T0.verts.toFinset = B5 := by
    ext x; simp only [Set.mem_toFinset, hmem0, B5, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
  have hw0 : w ∈ T0.verts := (hmem0 w).mpr (Or.inr hv0w)
  have hu0 : u ∉ T0.verts := fun hm => (show u ∉ B5 from huR) (by rw [← hT0_eq]; exact Set.mem_toFinset.mpr hm)
  let T1 := addStarSub T0 w hw0 {u} (fun x hx => (Finset.mem_singleton.mp hx) ▸ hwu)
  have hT1 := isTree_addStarSub G T0 hT0 w hw0 {u} (fun x hx => (Finset.mem_singleton.mp hx) ▸ hu0) (fun x hx => (Finset.mem_singleton.mp hx) ▸ hwu)
  have hV1 : T1.verts.toFinset.card = 6 := by
    rw [card_verts_addStarSub G T0 w hw0 {u} (fun x hx => (Finset.mem_singleton.mp hx) ▸ hu0) _, hV0, hdv0, Finset.card_singleton]
  have hL1 : (leafFinset T1).card = 4 := by
    have h := card_leaf_addStarSub_of_leaf G T0 w hw0 (hdeg0 w hv0w) {u} (by simp)
      (fun x hx => (Finset.mem_singleton.mp hx) ▸ hu0) (fun x hx => (Finset.mem_singleton.mp hx) ▸ hwu)
    change (leafFinset T1).card + 1 = _ at h; rw [hL0, hdv0, Finset.card_singleton] at h; omega
  have hu1 : u ∈ T1.verts := Or.inr (Finset.mem_singleton_self u)
  have hu_deg1 : T1.degree u = 1 :=
    addStarSub_degree_new G T0 w hw0 {u} (fun x hx => (Finset.mem_singleton.mp hx) ▸ hu0) _ (Finset.mem_singleton_self u)
  have hS2_disj : ∀ x ∈ S2, x ∉ T1.verts := fun x hx hm => by
    have hxu : x ≠ u := fun h => G.loopless.irrefl u (h ▸ (G.mem_neighborFinset u x).mp (Finset.mem_sdiff.mp hx).1)
    rcases hm with hm0 | hmu
    · exact (Finset.mem_sdiff.mp hx).2 (by rwa [← hT0_eq, Set.mem_toFinset])
    · exact hxu (Finset.mem_singleton.mp hmu)
  have hS2_adj : ∀ x ∈ S2, G.Adj u x := fun x hx => (G.mem_neighborFinset u x).mp (Finset.mem_sdiff.mp hx).1
  let T2 := addStarSub T1 u hu1 S2 hS2_adj
  have hT2 := isTree_addStarSub G T1 hT1 u hu1 S2 hS2_disj hS2_adj
  have hV2 : T2.verts.toFinset.card = 6 + S2.card := by
    rw [card_verts_addStarSub G T1 u hu1 S2 hS2_disj hS2_adj, hV1]
  have hL2 : (leafFinset T2).card = 3 + S2.card := by
    have h := card_leaf_addStarSub_of_leaf G T1 u hu1 hu_deg1 S2 (by omega) hS2_disj hS2_adj
    change (leafFinset T2).card + 1 = _ at h; rw [hL1] at h; omega
  -- If `|S2| ≥ 3`: `T2` ALREADY has `≥ 6` leaves!
  by_cases hS2_3 : 3 ≤ S2.card
  · exact absurd ((show (6 : ℝ) ≤ (leafFinset T2).card by exact_mod_cast (by omega : 6 ≤ (leafFinset T2).card)).trans
      (ls_ge_leaves_of_subtree G h2.1 T2 hT2)) (by linarith)
  · have hS2_eq2 : S2.card = 2 := by omega
    have hV2_8 : T2.verts.toFinset.card = 8 := by omega
    have hL2_5 : (leafFinset T2).card = 5 := by omega
    -- `z ∉ T2.verts` (else `12 + kwPsi(T2) + 2 = 12 + 7 + 2 = 21 → Ls ≥ 6`)!
    have hz_not_T2 : z ∉ T2.verts := fun hz2 => by
      have hpsi2 : (7 : ℤ) ≤ kwPsi G T2 := by unfold kwPsi; rw [hV2_8, hL2_5]; omega
      exact absurd (kw3_ls_ge_6_of_tree_seed G h2.1 z hdz2 hrest T2 hT2 (by omega) (by omega) (Or.inl ⟨hz2, by omega⟩)) (by linarith)
    let W4 := Finset.univ \ T2.verts.toFinset
    have hW4_4 : W4.card = 4 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hn12, hV2_8]
    have hzW4 : z ∈ W4 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun h => hz_not_T2 (Set.mem_toFinset.mp h)⟩
    -- Every edge between `T2` and `W4` hits a leaf `lf ∈ leafFinset T2`!
    have hT2_to_W4_leaf : ∀ x ∈ T2.verts.toFinset, ∀ p ∈ W4, G.Adj x p → x ∈ leafFinset T2 := by
      intro x hxT2 p hpW4 hxp
      have hp_notT2 : p ∉ T2.verts := fun hm => (Finset.mem_sdiff.mp hpW4).2 (Set.mem_toFinset.mpr hm)
      have hx_in : x ∈ T2.verts := Set.mem_toFinset.mp hxT2
      have hdeg_x : T2.degree x = 1 := by
        rcases hx_in with (hx0 | hxu) | hxS2
        · rcases (hmem0 x).mp hx0 with rfl | hv0x
          · exfalso; exact hp_notT2 (Or.inl (Or.inl ((hmem0 p).mpr (Or.inr hxp))))
          · by_cases hxw : x = w
            · exfalso
              have hp_in_S1 : p ∈ G.neighborFinset w \ B5 := Finset.mem_sdiff.mpr
                ⟨(G.mem_neighborFinset w p).mpr (hxw ▸ hxp), fun h => hp_notT2 (Or.inl (Or.inl (by rwa [← Set.mem_toFinset, hT0_eq])))⟩
              have hu_in_S1 : u ∈ G.neighborFinset w \ B5 := Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset w u).mpr hwu, huR⟩
              have hpu : p ≠ u := fun h => hp_notT2 (Or.inl (Or.inr (by rw [h]; simp)))
              have hle1 : (G.neighborFinset w \ B5).card ≤ 1 := n12_ball_ext_le_one G h2 z hrest hn12 hLs hdv0 hv0w
              have h2le : 2 ≤ (G.neighborFinset w \ B5).card := by
                calc 2 = ({p, u} : Finset V).card := (Finset.card_pair hpu).symm
                  _ ≤ (G.neighborFinset w \ B5).card := Finset.card_le_card (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> assumption)
              omega
            · have hdeg1 : T1.degree x = 1 := by
                rw [addStarSub_degree_other G T0 w hw0 {u} (fun t ht => (Finset.mem_singleton.mp ht) ▸ hu0) _ hx0 hxw]
                exact hdeg0 x hv0x
              have hxu' : x ≠ u := fun h => hu0 (h ▸ hx0)
              rw [addStarSub_degree_other G T1 u hu1 S2 hS2_disj hS2_adj (Or.inl hx0) hxu']
              exact hdeg1
        · exfalso
          have hxu' : x = u := Finset.mem_singleton.mp hxu
          have hp_in_S2 : p ∈ S2 := Finset.mem_sdiff.mpr
            ⟨(G.mem_neighborFinset u p).mpr (hxu' ▸ hxp), fun h => hp_notT2 (Or.inl (Or.inl (by rwa [← Set.mem_toFinset, hT0_eq])))⟩
          exact hp_notT2 (Or.inr hp_in_S2)
        · exact addStarSub_degree_new G T1 u hu1 S2 hS2_disj hS2_adj hxS2
      exact Finset.mem_filter.mpr ⟨hxT2, hdeg_x⟩
    -- Every leaf `lf ∈ leafFinset T2` has `|N(lf) ∩ W4| ≤ 1` (else `T2 + (N(lf) ∩ W4)` has `≥ 6` leaves)!
    have hleaf_le1 : ∀ lf ∈ leafFinset T2, (G.neighborFinset lf ∩ W4).card ≤ 1 := by
      intro lf hlf; by_contra hgt1; push Not at hgt1
      have hlf_v : lf ∈ T2.verts := Set.mem_toFinset.mp (Finset.mem_filter.mp hlf).1
      have hlf_d : T2.degree lf = 1 := (Finset.mem_filter.mp hlf).2
      let Sl := G.neighborFinset lf ∩ W4; change 1 < Sl.card at hgt1
      have hSl_disj : ∀ x ∈ Sl, x ∉ T2.verts := fun x hx hm => (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).2).2 (Set.mem_toFinset.mpr hm)
      have hSl_adj : ∀ x ∈ Sl, G.Adj lf x := fun x hx => (G.mem_neighborFinset lf x).mp (Finset.mem_inter.mp hx).1
      let T3 := addStarSub T2 lf hlf_v Sl hSl_adj
      have hT3 := isTree_addStarSub G T2 hT2 lf hlf_v Sl hSl_disj hSl_adj
      have hL3 := card_leaf_addStarSub_of_leaf G T2 lf hlf_v hlf_d Sl (by omega) hSl_disj hSl_adj
      change (leafFinset T3).card + 1 = _ at hL3; rw [hL2_5] at hL3
      exact absurd ((show (6 : ℝ) ≤ (leafFinset T3).card by exact_mod_cast (by omega : 6 ≤ (leafFinset T3).card)).trans
        (ls_ge_leaves_of_subtree G h2.1 T3 hT3)) (by linarith)
    -- Every `p ∈ W4` adjacent to `T2` has `|N(p) ∩ W4| ≤ 1` (else `T2 + {p} + (N(p) ∩ W4)` has `≥ 6` leaves)!
    have hp_W4_le1 : ∀ p ∈ W4, (∃ lf ∈ T2.verts.toFinset, G.Adj lf p) → (G.neighborFinset p ∩ W4).card ≤ 1 := by
      rintro p hpW4 ⟨lf, hlfT2, hlfp⟩; by_contra hgt1; push Not at hgt1
      have hlf_leaf := hT2_to_W4_leaf lf hlfT2 p hpW4 hlfp
      have hlf_v : lf ∈ T2.verts := Set.mem_toFinset.mp hlfT2
      have hlf_d : T2.degree lf = 1 := (Finset.mem_filter.mp hlf_leaf).2
      have hp_not2 : p ∉ T2.verts := fun hm => (Finset.mem_sdiff.mp hpW4).2 (Set.mem_toFinset.mpr hm)
      let T3 := addStarSub T2 lf hlf_v {p} (fun x hx => (Finset.mem_singleton.mp hx) ▸ hlfp)
      have hT3 := isTree_addStarSub G T2 hT2 lf hlf_v {p} (fun x hx => (Finset.mem_singleton.mp hx) ▸ hp_not2) (fun x hx => (Finset.mem_singleton.mp hx) ▸ hlfp)
      have hL3 : (leafFinset T3).card = 5 := by
        have h := card_leaf_addStarSub_of_leaf G T2 lf hlf_v hlf_d {p} (by simp)
          (fun x hx => (Finset.mem_singleton.mp hx) ▸ hp_not2) (fun x hx => (Finset.mem_singleton.mp hx) ▸ hlfp)
        change (leafFinset T3).card + 1 = _ at h; rw [hL2_5, Finset.card_singleton] at h; omega
      have hp3 : p ∈ T3.verts := Or.inr (Finset.mem_singleton_self p)
      have hp_deg3 : T3.degree p = 1 := addStarSub_degree_new G T2 lf hlf_v {p} (fun x hx => (Finset.mem_singleton.mp hx) ▸ hp_not2) (fun x hx => (Finset.mem_singleton.mp hx) ▸ hlfp) (Finset.mem_singleton_self p)
      let Sp := G.neighborFinset p ∩ W4; change 1 < Sp.card at hgt1
      have hSp_disj : ∀ x ∈ Sp, x ∉ T3.verts := fun x hx hm => by
        have hxp : x ≠ p := (G.ne_of_adj ((G.mem_neighborFinset p x).mp (Finset.mem_inter.mp hx).1)).symm
        rcases hm with hm2 | hmp
        · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).2).2 (Set.mem_toFinset.mpr hm2)
        · exact hxp (Finset.mem_singleton.mp hmp)
      have hSp_adj : ∀ x ∈ Sp, G.Adj p x := fun x hx => (G.mem_neighborFinset p x).mp (Finset.mem_inter.mp hx).1
      let T4 := addStarSub T3 p hp3 Sp hSp_adj
      have hT4 := isTree_addStarSub G T3 hT3 p hp3 Sp hSp_disj hSp_adj
      have hL4 := card_leaf_addStarSub_of_leaf G T3 p hp3 hp_deg3 Sp (by omega) hSp_disj hSp_adj
      change (leafFinset T4).card + 1 = _ at hL4; rw [hL3] at hL4
      exact absurd ((show (6 : ℝ) ≤ (leafFinset T4).card by exact_mod_cast (by omega : 6 ≤ (leafFinset T4).card)).trans
        (ls_ge_leaves_of_subtree G h2.1 T4 hT4)) (by linarith)
    -- Double-counting `e(W4, T2) ≤ 5`!
    have hsum_le5 : ∑ p ∈ W4, (G.neighborFinset p ∩ T2.verts.toFinset).card ≤ 5 := by
      have hswap : ∑ p ∈ W4, (G.neighborFinset p ∩ T2.verts.toFinset).card =
                   ∑ lf ∈ leafFinset T2, (G.neighborFinset lf ∩ W4).card := by
        simp only [Finset.card_eq_sum_ones]
        calc ∑ p ∈ W4, ∑ x ∈ G.neighborFinset p ∩ T2.verts.toFinset, 1
            = ∑ p ∈ W4, ∑ x ∈ leafFinset T2, if G.Adj x p then 1 else 0 := by
              refine Finset.sum_congr rfl fun p hp => ?_
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext x; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter]
              exact ⟨fun ⟨hpx, hxT2⟩ => ⟨hT2_to_W4_leaf x hxT2 p hp hpx.symm, hpx.symm⟩,
                     fun ⟨hxl, hxp⟩ => ⟨hxp.symm, (Finset.mem_filter.mp hxl).1⟩⟩
          _ = ∑ lf ∈ leafFinset T2, ∑ p ∈ W4, if G.Adj lf p then 1 else 0 := Finset.sum_comm
          _ = ∑ lf ∈ leafFinset T2, ∑ p ∈ G.neighborFinset lf ∩ W4, 1 := by
              refine Finset.sum_congr rfl fun lf _ => ?_
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext p; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter]; tauto
      rw [hswap]
      calc ∑ lf ∈ leafFinset T2, (G.neighborFinset lf ∩ W4).card
          ≤ ∑ _lf ∈ leafFinset T2, 1 := Finset.sum_le_sum fun lf hlf => hleaf_le1 lf hlf
        _ = 5 := by simp [hL2_5]
    have hdeg_split : ∀ p ∈ W4, (G.neighborFinset p ∩ W4).card + (G.neighborFinset p ∩ T2.verts.toFinset).card = G.degree p := by
      intro p _
      have hdisj : Disjoint (G.neighborFinset p ∩ W4) (G.neighborFinset p ∩ T2.verts.toFinset) :=
        Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx1).2).2 (Finset.mem_inter.mp hx2).2
      have hunion : (G.neighborFinset p ∩ W4) ∪ (G.neighborFinset p ∩ T2.verts.toFinset) = G.neighborFinset p := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter, W4, Finset.mem_sdiff, Finset.mem_univ, true_and]
        exact ⟨fun h => h.elim And.left And.left, fun hx => by by_cases h2' : x ∈ T2.verts.toFinset; exact Or.inr ⟨hx, h2'⟩; exact Or.inl ⟨hx, h2'⟩⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion, G.card_neighborFinset_eq_degree]
    -- Every `p ∈ W4` with `p ≠ z` MUST attach to `T2`!
    have hall_nonz_att : ∀ p0 ∈ W4, p0 ≠ z → ∃ lf ∈ T2.verts.toFinset, G.Adj lf p0 := by
      intro p0 hp0W4 hp0z; by_contra hp0_no; push Not at hp0_no
      have hp0_degT2 : (G.neighborFinset p0 ∩ T2.verts.toFinset).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro x hx
        exact hp0_no x (Finset.mem_inter.mp hx).2 ((G.mem_neighborFinset p0 x).mp (Finset.mem_inter.mp hx).1).symm
      have hp0_W4_3 : G.neighborFinset p0 ∩ W4 = W4.erase p0 := Finset.eq_of_subset_of_card_le
        (fun x hx => Finset.mem_erase.mpr ⟨((G.mem_neighborFinset p0 x).mp (Finset.mem_inter.mp hx).1).ne.symm, (Finset.mem_inter.mp hx).2⟩)
        (by rw [Finset.card_erase_of_mem hp0W4, hW4_4]; have := hdeg_split p0 hp0W4; have := hrest p0 hp0z; omega)
      have hex_q1 : ∃ q1 ∈ W4.erase p0, ∃ lf ∈ T2.verts.toFinset, G.Adj lf q1 := by
        by_contra hnone; push Not at hnone
        exact no_closed_sub_s3 G h2.1 W4 ⟨p0, hp0W4⟩ (by omega) fun x hx y hxy => by
          by_contra hyW4
          have hyT2 : y ∈ T2.verts.toFinset := by by_contra h; exact hyW4 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, h⟩)
          by_cases hxp0 : x = p0
          · exact hp0_no y hyT2 (hxp0 ▸ hxy).symm
          · exact hnone x (Finset.mem_erase.mpr ⟨hxp0, hx⟩) y hyT2 hxy.symm
      obtain ⟨q1, hq1_er, lf, hlfT2, hlfq1⟩ := hex_q1
      have hq1p0 : q1 ≠ p0 := (Finset.mem_erase.mp hq1_er).1
      have hq1W4 : q1 ∈ W4 := (Finset.mem_erase.mp hq1_er).2
      have hlf_leaf := hT2_to_W4_leaf lf hlfT2 q1 hq1W4 hlfq1
      have hlf_v : lf ∈ T2.verts := Set.mem_toFinset.mp hlfT2
      have hlf_d : T2.degree lf = 1 := (Finset.mem_filter.mp hlf_leaf).2
      have hq1_not2 : q1 ∉ T2.verts := fun hm => (Finset.mem_sdiff.mp hq1W4).2 (Set.mem_toFinset.mpr hm)
      let T3 := addStarSub T2 lf hlf_v {q1} (fun x hx => (Finset.mem_singleton.mp hx) ▸ hlfq1)
      have hT3 := isTree_addStarSub G T2 hT2 lf hlf_v {q1} (fun x hx => (Finset.mem_singleton.mp hx) ▸ hq1_not2) (fun x hx => (Finset.mem_singleton.mp hx) ▸ hlfq1)
      have hL3 : (leafFinset T3).card = 5 := by
        have h := card_leaf_addStarSub_of_leaf G T2 lf hlf_v hlf_d {q1} (by simp)
          (fun x hx => (Finset.mem_singleton.mp hx) ▸ hq1_not2) (fun x hx => (Finset.mem_singleton.mp hx) ▸ hlfq1)
        change (leafFinset T3).card + 1 = _ at h; rw [hL2_5, Finset.card_singleton] at h; omega
      have hq1_3 : q1 ∈ T3.verts := Or.inr (Finset.mem_singleton_self q1)
      have hq1_deg3 : T3.degree q1 = 1 := addStarSub_degree_new G T2 lf hlf_v {q1} (fun x hx => (Finset.mem_singleton.mp hx) ▸ hq1_not2) (fun x hx => (Finset.mem_singleton.mp hx) ▸ hlfq1) (Finset.mem_singleton_self q1)
      have hp0_not3 : p0 ∉ T3.verts := fun hm => by
        rcases hm with hm2 | hm1
        · exact (Finset.mem_sdiff.mp hp0W4).2 (Set.mem_toFinset.mpr hm2)
        · exact hq1p0 (Finset.mem_singleton.mp hm1).symm
      have hq1p0_a : G.Adj q1 p0 := ((G.mem_neighborFinset p0 q1).mp (Finset.mem_inter.mp (hp0_W4_3.symm ▸ hq1_er)).1).symm
      let T4 := addStarSub T3 q1 hq1_3 {p0} (fun x hx => (Finset.mem_singleton.mp hx) ▸ hq1p0_a)
      have hT4 := isTree_addStarSub G T3 hT3 q1 hq1_3 {p0} (fun x hx => (Finset.mem_singleton.mp hx) ▸ hp0_not3) (fun x hx => (Finset.mem_singleton.mp hx) ▸ hq1p0_a)
      have hL4 : (leafFinset T4).card = 5 := by
        have h := card_leaf_addStarSub_of_leaf G T3 q1 hq1_3 hq1_deg3 {p0} (by simp)
          (fun x hx => (Finset.mem_singleton.mp hx) ▸ hp0_not3) (fun x hx => (Finset.mem_singleton.mp hx) ▸ hq1p0_a)
        change (leafFinset T4).card + 1 = _ at h; rw [hL3, Finset.card_singleton] at h; omega
      have hp0_4 : p0 ∈ T4.verts := Or.inr (Finset.mem_singleton_self p0)
      have hp0_deg4 : T4.degree p0 = 1 := addStarSub_degree_new G T3 q1 hq1_3 {p0} (fun x hx => (Finset.mem_singleton.mp hx) ▸ hp0_not3) (fun x hx => (Finset.mem_singleton.mp hx) ▸ hq1p0_a) (Finset.mem_singleton_self p0)
      let Srem := (W4.erase p0).erase q1
      have hSrem_2 : Srem.card = 2 := by rw [Finset.card_erase_of_mem hq1_er, Finset.card_erase_of_mem hp0W4, hW4_4]
      have hSrem_disj : ∀ x ∈ Srem, x ∉ T4.verts := fun x hx hm => by
        have hxq1 : x ≠ q1 := (Finset.mem_erase.mp hx).1
        have hxp0 : x ≠ p0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        have hxW4 : x ∈ W4 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
        rcases hm with (hm2 | hm1) | hm0
        · exact (Finset.mem_sdiff.mp hxW4).2 (Set.mem_toFinset.mpr hm2)
        · exact hxq1 (Finset.mem_singleton.mp hm1)
        · exact hxp0 (Finset.mem_singleton.mp hm0)
      have hSrem_adj : ∀ x ∈ Srem, G.Adj p0 x := fun x hx =>
        (G.mem_neighborFinset p0 x).mp (Finset.mem_inter.mp (hp0_W4_3.symm ▸ (Finset.mem_erase.mp hx).2)).1
      let T5 := addStarSub T4 p0 hp0_4 Srem hSrem_adj
      have hT5 := isTree_addStarSub G T4 hT4 p0 hp0_4 Srem hSrem_disj hSrem_adj
      have hL5 := card_leaf_addStarSub_of_leaf G T4 p0 hp0_4 hp0_deg4 Srem (by omega) hSrem_disj hSrem_adj
      change (leafFinset T5).card + 1 = _ at hL5; rw [hL4, hSrem_2] at hL5
      exact absurd ((show (6 : ℝ) ≤ (leafFinset T5).card by exact_mod_cast (by omega : 6 ≤ (leafFinset T5).card)).trans
        (ls_ge_leaves_of_subtree G h2.1 T5 hT5)) (by linarith)
    -- Now check whether `z` attaches to `T2`!
    by_cases hz_att : ∃ lf ∈ T2.verts.toFinset, G.Adj lf z
    · have hpart : ∑ p ∈ W4, (G.neighborFinset p ∩ T2.verts.toFinset).card =
          (G.neighborFinset z ∩ T2.verts.toFinset).card + ∑ p ∈ W4.erase z, (G.neighborFinset p ∩ T2.verts.toFinset).card :=
        (Finset.add_sum_erase W4 _ hzW4).symm
      have hz1 : 1 ≤ (G.neighborFinset z ∩ T2.verts.toFinset).card := by
        have := hdeg_split z hzW4; have := hp_W4_le1 z hzW4 hz_att; omega
      have hrest_ge6 : 6 ≤ ∑ p ∈ W4.erase z, (G.neighborFinset p ∩ T2.verts.toFinset).card := by
        calc 6 = ∑ _p ∈ W4.erase z, 2 := by rw [Finset.sum_const, Finset.card_erase_of_mem hzW4, hW4_4]; rfl
          _ ≤ ∑ p ∈ W4.erase z, (G.neighborFinset p ∩ T2.verts.toFinset).card := Finset.sum_le_sum fun p hp => by
              have hpz : p ≠ z := (Finset.mem_erase.mp hp).1
              have hpW : p ∈ W4 := (Finset.mem_erase.mp hp).2
              have := hdeg_split p hpW; have := hp_W4_le1 p hpW (hall_nonz_att p hpW hpz); have := hrest p hpz; omega
      omega
    · push Not at hz_att
      have hz_degT2 : (G.neighborFinset z ∩ T2.verts.toFinset).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro x hx
        exact hz_att x (Finset.mem_inter.mp hx).2 ((G.mem_neighborFinset z x).mp (Finset.mem_inter.mp hx).1).symm
      have hz_W4_2 : (G.neighborFinset z ∩ W4).card = 2 := by
        have := hdeg_split z hzW4; omega
      obtain ⟨q1, q2, hq12, hzW4Eq⟩ := Finset.card_eq_two.mp hz_W4_2
      have hq1_in : q1 ∈ G.neighborFinset z ∩ W4 := by rw [hzW4Eq]; simp
      have hq2_in : q2 ∈ G.neighborFinset z ∩ W4 := by rw [hzW4Eq]; simp
      have hzq1 : G.Adj z q1 := (G.mem_neighborFinset z q1).mp (Finset.mem_inter.mp hq1_in).1
      have hzq2 : G.Adj z q2 := (G.mem_neighborFinset z q2).mp (Finset.mem_inter.mp hq2_in).1
      have hq1W4 : q1 ∈ W4 := (Finset.mem_inter.mp hq1_in).2
      have hq2W4 : q2 ∈ W4 := (Finset.mem_inter.mp hq2_in).2
      have hq1z : q1 ≠ z := hzq1.ne.symm
      have hq2z : q2 ≠ z := hzq2.ne.symm
      obtain ⟨r, hrEq⟩ := Finset.card_eq_one.mp (by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hq12.symm, Finset.mem_erase.mpr ⟨hq2z, hq2W4⟩⟩),
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hq1z, hq1W4⟩), Finset.card_erase_of_mem hzW4, hW4_4] :
        (((W4.erase z).erase q1).erase q2).card = 1)
      have hr_m : r ∈ ((W4.erase z).erase q1).erase q2 := by rw [hrEq]; simp
      have hrq2 : r ≠ q2 := (Finset.mem_erase.mp hr_m).1
      have hrq1 : r ≠ q1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr_m).2).1
      have hrz : r ≠ z := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hr_m).2).2).1
      have hrW4 : r ∈ W4 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hr_m).2).2).2
      -- `q1` and `q2` attach to `T2`, so their ONLY neighbor in `W4` is `z`!
      have hNq1 : G.neighborFinset q1 ∩ W4 = {z} := (Finset.eq_of_subset_of_card_le
        (by rw [Finset.singleton_subset_iff]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset q1 z).mpr hzq1.symm, hzW4⟩)
        (by rw [Finset.card_singleton]; exact hp_W4_le1 q1 hq1W4 (hall_nonz_att q1 hq1W4 hq1z))).symm
      have hNq2 : G.neighborFinset q2 ∩ W4 = {z} := (Finset.eq_of_subset_of_card_le
        (by rw [Finset.singleton_subset_iff]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset q2 z).mpr hzq2.symm, hzW4⟩)
        (by rw [Finset.card_singleton]; exact hp_W4_le1 q2 hq2W4 (hall_nonz_att q2 hq2W4 hq2z))).symm
      -- Hence `r` has NO neighbor in `W4`, so `|N(r) ∩ T2| ≥ 3`!
      have hr_W4_0 : (G.neighborFinset r ∩ W4).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro y hy
        have hry := (G.mem_neighborFinset r y).mp (Finset.mem_inter.mp hy).1
        have hyW4 := (Finset.mem_inter.mp hy).2
        by_cases hyz : y = z
        · have : r ∈ G.neighborFinset z ∩ W4 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z r).mpr (hyz ▸ hry).symm, hrW4⟩
          rw [hzW4Eq] at this; simp [hrq1, hrq2] at this
        · by_cases hyq1 : y = q1
          · have : r ∈ G.neighborFinset q1 ∩ W4 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset q1 r).mpr (hyq1 ▸ hry).symm, hrW4⟩
            rw [hNq1, Finset.mem_singleton] at this; exact hrz this
          · by_cases hyq2 : y = q2
            · have : r ∈ G.neighborFinset q2 ∩ W4 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset q2 r).mpr (hyq2 ▸ hry).symm, hrW4⟩
              rw [hNq2, Finset.mem_singleton] at this; exact hrz this
            · have : y ∈ ((W4.erase z).erase q1).erase q2 :=
                Finset.mem_erase.mpr ⟨hyq2, Finset.mem_erase.mpr ⟨hyq1, Finset.mem_erase.mpr ⟨hyz, hyW4⟩⟩⟩
              rw [hrEq, Finset.mem_singleton] at this; exact hry.ne.symm this
      have hr_T2_3 : 3 ≤ (G.neighborFinset r ∩ T2.verts.toFinset).card := by
        have := hdeg_split r hrW4; have := hrest r hrz; omega
      have hq1_T2_2 : 2 ≤ (G.neighborFinset q1 ∩ T2.verts.toFinset).card := by
        have := hdeg_split q1 hq1W4; rw [hNq1, Finset.card_singleton] at this; have := hrest q1 hq1z; omega
      have hq2_T2_2 : 2 ≤ (G.neighborFinset q2 ∩ T2.verts.toFinset).card := by
        have := hdeg_split q2 hq2W4; rw [hNq2, Finset.card_singleton] at this; have := hrest q2 hq2z; omega
      have hsub3 : ({r, q1, q2} : Finset V) ⊆ W4 := fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl <;> assumption
      have hsum_ge7 : 7 ≤ ∑ p ∈ W4, (G.neighborFinset p ∩ T2.verts.toFinset).card := by
        have hle := Finset.sum_le_sum_of_subset (f := fun p => (G.neighborFinset p ∩ T2.verts.toFinset).card) hsub3
        rw [Finset.sum_insert (by simp [hrq1, hrq2]), Finset.sum_pair hq12] at hle; omega
      omega

/-- Helper for `n = 12`: assemble a 12-vertex Hamiltonian path from `P_B5` (on `B5`, 5 vertices),
    two connector vertices `u₁ ≠ u₂ ∉ B5`, and `P_R5` (on `R5 = univ \ (B5 ∪ {u₁, u₂})`, 5 vertices). -/
private lemma lift_n12_traceable [Nontrivial V] (G : SimpleGraph V)
    (hn12 : Fintype.card V = 12)
    (B5 : Finset V) {u₁ u₂ : V}
    (PB : PathVec G 4) (hPBmem : ∀ v, (∃ i, PB.f i = v) ↔ v ∈ B5)
    (PR : PathVec G 4) (hPRmem : ∀ v, (∃ i, PR.f i = v) ↔ v ∈ Finset.univ \ insert u₁ (insert u₂ B5))
    (hu1B0 : G.Adj u₁ (PB.f 0)) (hB4u2 : G.Adj (PB.f (Fin.last 4)) u₂) (hu2R0 : G.Adj u₂ (PR.f 0)) :
    IsTraceable G := by
  let L : List V := [u₁, PB.f 0, PB.f 1, PB.f 2, PB.f 3, PB.f 4, u₂, PR.f 0, PR.f 1, PR.f 2, PR.f 3, PR.f 4]
  have hnd_of_card : ∀ (M : List V), M.toFinset.card = M.length → M.Nodup := fun M h => by
    have hdl : M.dedup.length = M.length := by rwa [← List.card_toFinset]
    have heq : M.dedup = M := (List.dedup_sublist M).eq_of_length hdl
    rw [← heq]; exact List.nodup_dedup M
  have hPB_set : ([PB.f 0, PB.f 1, PB.f 2, PB.f 3, PB.f 4] : List V).toFinset = B5 := by
    ext v; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false, ← hPBmem]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  have hPR_set : ([PR.f 0, PR.f 1, PR.f 2, PR.f 3, PR.f 4] : List V).toFinset = Finset.univ \ insert u₁ (insert u₂ B5) := by
    ext v; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false, ← hPRmem]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  have hL_set : L.toFinset = Finset.univ := by
    ext v; simp only [Finset.mem_univ, iff_true]
    have hEq : L = [u₁] ++ [PB.f 0, PB.f 1, PB.f 2, PB.f 3, PB.f 4] ++ [u₂] ++ [PR.f 0, PR.f 1, PR.f 2, PR.f 3, PR.f 4] := rfl
    rw [hEq]; simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, hPB_set, hPR_set, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases h1 : v = u₁
    · exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
    · by_cases h2' : v = u₂
      · exact Or.inl (Or.inr (Or.inl h2'))
      · by_cases h3 : v ∈ B5
        · exact Or.inl (Or.inl (Or.inr h3))
        · exact Or.inr (by simp [h1, h2', h3])
  have hL_nd : L.Nodup := hnd_of_card L (by rw [hL_set, Finset.card_univ, hn12]; rfl)
  refine isTraceable_of_list_s3 G L (by simp [L, hn12]) hL_nd fun k => ?_
  fin_cases k <;> simp [L]
  · exact hu1B0
  · exact PB.adj 0
  · exact PB.adj 1
  · exact PB.adj 2
  · exact PB.adj 3
  · exact hB4u2
  · exact hu2R0
  · exact PR.adj 0
  · exact PR.adj 1
  · exact PR.adj 2
  · exact PR.adj 3

/-- **Complete Closure of `n = 12`**: every 2-connected 12-vertex graph with `deg z < 3`,
    `∀ v ≠ z, 3 ≤ deg v`, and `Ls G < 6` is traceable. -/
theorem delZ_s3_n12_twoConn [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h2 : IsTwoConnected G) (z : V) (hdz : G.degree z < 3)
    (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hn12 : Fintype.card V = 12) (hLs : Ls G < 6) : IsTraceable G := by
  have hdz2 : G.degree z = 2 := by have := twoConn_min_deg_two_s3 G h2 (by omega) z; omega
  have hle4 := s3_11to13_max_deg_le_4 G h2 z hrest (by omega) hLs
  -- Handshaking: `∑ deg = 2 + 11*3 + (# deg-4 vertices)` is even, so `∃ v₀, deg v₀ = 4`!
  obtain ⟨v₀, hdv0⟩ : ∃ v₀ : V, G.degree v₀ = 4 := by
    by_contra hnone; push Not at hnone
    have hall3 : ∀ v : V, v ≠ z → G.degree v = 3 := fun v hv => by have := hrest v hv; have := hle4 v; have := hnone v; omega
    have hsum : ∑ v : V, G.degree v = 35 := by
      rw [← Finset.add_sum_erase Finset.univ (fun v => G.degree v) (Finset.mem_univ z), hdz2]
      have hrest3 : ∑ v ∈ Finset.univ.erase z, G.degree v = ∑ _v ∈ Finset.univ.erase z, 3 :=
        Finset.sum_congr rfl fun v hv => hall3 v (Finset.mem_erase.mp hv).1
      rw [hrest3, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, hn12]
    have heven : Even (∑ v : V, G.degree v) := by rw [G.sum_degrees_eq_twice_card_edges]; exact even_two_mul _
    rw [hsum] at heven; exact absurd heven (by decide)
  have hv0z : v₀ ≠ z := fun h => by rw [h, hdz2] at hdv0; omega
  have hv0_not_adj_z : ¬ G.Adj z v₀ := fun h => by
    have := s3_12to13_deg_ab_eq_3 G h2 z hrest (by omega) hLs h; omega
  let N0 := G.neighborFinset v₀
  let B5 := insert v₀ N0
  let R7 := Finset.univ \ B5
  have hv0N0 : v₀ ∉ N0 := fun h => G.loopless.irrefl v₀ ((G.mem_neighborFinset v₀ v₀).mp h)
  have hN0_4 : N0.card = 4 := by rw [G.card_neighborFinset_eq_degree, hdv0]
  have hB5_5 : B5.card = 5 := by rw [Finset.card_insert_of_notMem hv0N0, hN0_4]
  have hR7_7 : R7.card = 7 := by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hn12, hB5_5]
  have hzR7 : z ∈ R7 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun h => by
    rcases Finset.mem_insert.mp h with h1 | h2'
    · exact hv0z h1.symm
    · exact hv0_not_adj_z ((G.mem_neighborFinset v₀ z).mp h2').symm⟩
  -- Every `w ∈ N0` has `|N(w) ∩ R7| ≤ 1` and `≥ 1` neighbor in `N0`!
  have hball_le1 : ∀ w ∈ N0, (G.neighborFinset w ∩ R7).card ≤ 1 := fun w hw => by
    have hEq : G.neighborFinset w ∩ R7 = G.neighborFinset w \ B5 := by
      ext x; simp only [Finset.mem_inter, R7, Finset.mem_sdiff, Finset.mem_univ, true_and]
    rw [hEq]; exact n12_ball_ext_le_one G h2 z hrest hn12 hLs hdv0 ((G.mem_neighborFinset v₀ w).mp hw)
  have hno_iso : ∀ w ∈ N0, (G.neighborFinset w ∩ N0).Nonempty := fun w hw => by
    have hwz : w ≠ z := fun h => hv0_not_adj_z (h ▸ ((G.mem_neighborFinset v₀ w).mp hw).symm)
    have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset w) B5
    rw [G.card_neighborFinset_eq_degree] at hpart
    have hsdiff_le1 : (G.neighborFinset w \ B5).card ≤ 1 := n12_ball_ext_le_one G h2 z hrest hn12 hLs hdv0 ((G.mem_neighborFinset v₀ w).mp hw)
    have hv0_in : v₀ ∈ G.neighborFinset w ∩ B5 :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w v₀).mpr ((G.mem_neighborFinset v₀ w).mp hw).symm, Finset.mem_insert_self v₀ N0⟩
    have hEq : (G.neighborFinset w ∩ B5).erase v₀ = G.neighborFinset w ∩ N0 := by
      ext x; simp only [Finset.mem_erase, Finset.mem_inter, B5, Finset.mem_insert]
      exact ⟨fun ⟨hx0, h1, h2'⟩ => ⟨h1, h2'.resolve_left hx0⟩, fun ⟨h1, hxN⟩ => ⟨fun h => hv0N0 (h ▸ hxN), h1, Or.inr hxN⟩⟩
    have hc := Finset.card_erase_of_mem hv0_in; rw [hEq] at hc
    have h3 := hrest w hwz
    exact Finset.card_pos.mp (by omega)
  -- Let `U ⊆ R7` be the set of vertices in `R7` adjacent to `B5` (necessarily to `N0`)!
  let U := R7.filter (fun u => ∃ w ∈ N0, G.Adj w u)
  have hU_sub_R7 : U ⊆ R7 := Finset.filter_subset _ _
  have hB5_to_R7 : ∀ x ∈ B5, ∀ u ∈ R7, G.Adj x u → x ∈ N0 ∧ u ∈ U := fun x hx u hu hxu => by
    have hxN0 : x ∈ N0 := by
      rcases Finset.mem_insert.mp hx with hxv0 | hxN
      · exfalso; exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_insert_of_mem ((G.mem_neighborFinset v₀ u).mpr (hxv0 ▸ hxu)))
      · exact hxN
    exact ⟨hxN0, Finset.mem_filter.mpr ⟨hu, x, hxN0, hxu⟩⟩
  -- For every `u ∈ U`, `|N(u) ∩ R7| ≤ 1`, so `|N(u) ∩ N0| ≥ deg(u) - 1`!
  have hu_R7_le1 : ∀ u ∈ U, (G.neighborFinset u ∩ R7).card ≤ 1 := fun u hu => by
    obtain ⟨huR, w, hwN, hwu⟩ := Finset.mem_filter.mp hu
    have hEq : G.neighborFinset u ∩ R7 = G.neighborFinset u \ B5 := by
      ext x; simp only [Finset.mem_inter, R7, Finset.mem_sdiff, Finset.mem_univ, true_and]
    rw [hEq]
    exact n12_target_ext_le_one G h2 z hdz hrest hn12 hLs hdv0 ((G.mem_neighborFinset v₀ w).mp hwN) hwu (Finset.mem_sdiff.mp huR).2
  have hu_N0_ge : ∀ u ∈ U, G.degree u - 1 ≤ (G.neighborFinset u ∩ N0).card := fun u hu => by
    have huR : u ∈ R7 := hU_sub_R7 hu
    have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset u) R7
    rw [G.card_neighborFinset_eq_degree] at hpart
    have hEq : G.neighborFinset u \ R7 = G.neighborFinset u ∩ N0 := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_inter, R7, Finset.mem_univ, true_and, not_not, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨hux, hxB⟩; exact ⟨hux, (hB5_to_R7 x hxB u huR hux.symm).1⟩
      · rintro ⟨hux, hxN⟩; exact ⟨hux, Finset.mem_insert_of_mem hxN⟩
    rw [hEq] at hpart; have := hu_R7_le1 u hu; omega
  -- Double counting edges `e(U, N0) ≤ 4`!
  have he_UN0_le4 : ∑ u ∈ U, (G.neighborFinset u ∩ N0).card ≤ 4 := by
    have hswap : ∑ u ∈ U, (G.neighborFinset u ∩ N0).card = ∑ w ∈ N0, (G.neighborFinset w ∩ U).card := by
      simp only [Finset.card_eq_sum_ones]
      calc ∑ u ∈ U, ∑ w ∈ G.neighborFinset u ∩ N0, 1
          = ∑ u ∈ U, ∑ w ∈ N0, if G.Adj u w then 1 else 0 := Finset.sum_congr rfl fun u _ => by
              rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext w; simp [Finset.mem_inter, Finset.mem_filter, SimpleGraph.mem_neighborFinset]; tauto
        _ = ∑ w ∈ N0, ∑ u ∈ U, if G.Adj u w then 1 else 0 := Finset.sum_comm
        _ = ∑ w ∈ N0, ∑ u ∈ G.neighborFinset w ∩ U, 1 := Finset.sum_congr rfl fun w _ => by
              rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext u; simp [Finset.mem_inter, Finset.mem_filter, SimpleGraph.mem_neighborFinset, adj_comm]; tauto
    rw [hswap]
    calc ∑ w ∈ N0, (G.neighborFinset w ∩ U).card
        ≤ ∑ w ∈ N0, (G.neighborFinset w ∩ R7).card := Finset.sum_le_sum fun w _ => Finset.card_le_card (Finset.inter_subset_inter_left hU_sub_R7)
      _ ≤ ∑ _w ∈ N0, 1 := Finset.sum_le_sum fun w hw => hball_le1 w hw
      _ = 4 := by simp [hN0_4]
  -- By 2-connectivity of `G`, `2 ≤ U.card`!
  have hU_ge2 : 2 ≤ U.card := by
    by_contra hlt; push Not at hlt
    rcases (by omega : U.card = 0 ∨ U.card = 1) with h0 | h1
    · exact no_closed_sub_s3 G h2.1 B5 ⟨v₀, Finset.mem_insert_self v₀ N0⟩ (by omega) fun x hx y hxy => by
        by_contra hyB
        have hyU := (hB5_to_R7 x hx y (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyB⟩) hxy).2
        rw [Finset.card_eq_zero] at h0; rw [h0] at hyU; exact Finset.notMem_empty y hyU
    · obtain ⟨u0, hu0Eq⟩ := Finset.card_eq_one.mp h1
      have hu0R : u0 ∈ R7 := hU_sub_R7 (by rw [hu0Eq]; simp)
      obtain ⟨r0, hr0⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hu0R, hR7_7]; omega : 0 < (R7.erase u0).card)
      have hv0u0 : v₀ ≠ u0 := fun h => (Finset.mem_sdiff.mp hu0R).2 (h ▸ Finset.mem_insert_self v₀ N0)
      exact no_cut_sub_s3 G h2 B5 u0 v₀ r0 (Finset.mem_insert_self v₀ N0) hv0u0
        (Finset.mem_sdiff.mp (Finset.mem_erase.mp hr0).2).2 (Finset.mem_erase.mp hr0).1
        fun x hx _ y hxy hyu0 => by
          by_contra hyB
          have hyU := (hB5_to_R7 x hx y (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyB⟩) hxy).2
          rw [hu0Eq, Finset.mem_singleton] at hyU; exact hyu0 hyU
  -- Helper: in either case `U = {u₁, u₂}`, `u₁` and `u₂` have disjoint neighbor sets in `N0`!
  have hdisj_N0 : ∀ u1 u2 : V, u1 ∈ U → u2 ∈ U → u1 ≠ u2 → Disjoint (G.neighborFinset u1 ∩ N0) (G.neighborFinset u2 ∩ N0) := by
    intro u1 u2 hu1U hu2U hu12
    refine Finset.disjoint_left.mpr fun w hw1 hw2 => ?_
    have hwN : w ∈ N0 := (Finset.mem_inter.mp hw1).2
    have hwu1 : G.Adj w u1 := ((G.mem_neighborFinset u1 w).mp (Finset.mem_inter.mp hw1).1).symm
    have hwu2 : G.Adj w u2 := ((G.mem_neighborFinset u2 w).mp (Finset.mem_inter.mp hw2).1).symm
    have h2le : 2 ≤ (G.neighborFinset w ∩ R7).card := by
      calc 2 = ({u1, u2} : Finset V).card := (Finset.card_pair hu12).symm
        _ ≤ (G.neighborFinset w ∩ R7).card := Finset.card_le_card fun t ht => by
            simp at ht; rcases ht with h1 | h2
            · rw [h1]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w u1).mpr hwu1, hU_sub_R7 hu1U⟩
            · rw [h2]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w u2).mpr hwu2, hU_sub_R7 hu2U⟩
    have := hball_le1 w hwN; omega
  -- Split on `z ∈ U` vs `z ∉ U`!
  by_cases hzU : z ∈ U
  · -- **Case B (`z ∈ U`)**: `U = {z, u₁}`!
    have hU2 : U.card = 2 := by
      have hge : 1 + 2 * (U.card - 1) ≤ ∑ u ∈ U, (G.neighborFinset u ∩ N0).card := by
        rw [← Finset.add_sum_erase U _ hzU]
        have hz1 : 1 ≤ (G.neighborFinset z ∩ N0).card := by have := hu_N0_ge z hzU; omega
        have hrest2 : 2 * (U.card - 1) ≤ ∑ u ∈ U.erase z, (G.neighborFinset u ∩ N0).card := by
          calc 2 * (U.card - 1) = ∑ _u ∈ U.erase z, 2 := by rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hzU]; ring
            _ ≤ ∑ u ∈ U.erase z, (G.neighborFinset u ∩ N0).card := Finset.sum_le_sum fun u hu => by
                have := hu_N0_ge u (Finset.mem_erase.mp hu).2; have := hrest u (Finset.mem_erase.mp hu).1; omega
        omega
      omega
    obtain ⟨u₁, hu1Eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hzU, hU2] : (U.erase z).card = 1)
    have hu1_m : u₁ ∈ U.erase z := by rw [hu1Eq]; simp
    have hu1z : u₁ ≠ z := (Finset.mem_erase.mp hu1_m).1
    have hu1U : u₁ ∈ U := (Finset.mem_erase.mp hu1_m).2
    have hu1R7 : u₁ ∈ R7 := hU_sub_R7 hu1U
    have hU_eq : U = {z, u₁} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx; by_cases hxz : x = z
        · exact Or.inl hxz
        · have : x ∈ U.erase z := Finset.mem_erase.mpr ⟨hxz, hx⟩; rw [hu1Eq, Finset.mem_singleton] at this; exact Or.inr this
      · rintro (rfl | rfl); exact hzU; exact hu1U
    -- `z` has `|N(z) ∩ R7| = 1` (else `u₁` is a cut-vertex separating `B5 ∪ {z}` from `R7 \ {z, u₁}`)!
    let R5 := (R7.erase z).erase u₁
    have hR5_5 : R5.card = 5 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu1z, hu1R7⟩), Finset.card_erase_of_mem hzR7, hR7_7]
    have hR5_eq : R5 = Finset.univ \ insert u₁ (insert z B5) := by
      ext x; simp only [R5, R7, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert]; tauto
    have hz_R7_1 : (G.neighborFinset z ∩ R7).card = 1 := by
      have hle1 := hu_R7_le1 z hzU
      by_contra hne; have h0 : (G.neighborFinset z ∩ R7).card = 0 := by omega
      obtain ⟨r0, hr0⟩ := Finset.card_pos.mp (by omega : 0 < R5.card)
      have hr0_u1 : r0 ≠ u₁ := (Finset.mem_erase.mp hr0).1
      have hr0_z : r0 ≠ z := (Finset.mem_erase.mp (Finset.mem_erase.mp hr0).2).1
      have hr0_R7 : r0 ∈ R7 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr0).2).2
      have hv0u1 : v₀ ≠ u₁ := fun h => (Finset.mem_sdiff.mp hu1R7).2 (h ▸ Finset.mem_insert_self v₀ N0)
      exact no_cut_sub_s3 G h2 (insert z B5) u₁ v₀ r0 (Finset.mem_insert_of_mem (Finset.mem_insert_self v₀ N0)) hv0u1
        (by simp [hr0_z, (Finset.mem_sdiff.mp hr0_R7).2]) hr0_u1 fun x hx _ y hxy hyu1 => by
          by_contra hy_not
          have hyR7 : y ∈ R7 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun h => hy_not (Finset.mem_insert_of_mem h)⟩
          rcases Finset.mem_insert.mp hx with hxz | hxB
          · have : y ∈ G.neighborFinset z ∩ R7 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z y).mpr (by rwa [← hxz]), hyR7⟩
            rw [Finset.card_eq_zero] at h0; rw [h0] at this; exact Finset.notMem_empty y this
          · have hyU := (hB5_to_R7 x hxB y hyR7 hxy).2
            rw [hU_eq] at hyU; simp [hyu1] at hyU; exact hy_not (hyU ▸ Finset.mem_insert_self z B5)
    obtain ⟨b, hbEq⟩ := Finset.card_eq_one.mp hz_R7_1
    have hb_in : b ∈ G.neighborFinset z ∩ R7 := by rw [hbEq]; simp
    have hzb : G.Adj z b := (G.mem_neighborFinset z b).mp (Finset.mem_inter.mp hb_in).1
    have hbR7 : b ∈ R7 := (Finset.mem_inter.mp hb_in).2
    have hbu1 : b ≠ u₁ := by
      intro heq
      obtain ⟨r0, hr0⟩ := Finset.card_pos.mp (by omega : 0 < R5.card)
      have hv0u1 : v₀ ≠ u₁ := fun h => (Finset.mem_sdiff.mp hu1R7).2 (h ▸ Finset.mem_insert_self v₀ N0)
      exact no_cut_sub_s3 G h2 (insert z B5) u₁ v₀ r0 (Finset.mem_insert_of_mem (Finset.mem_insert_self v₀ N0)) hv0u1
        (by simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hr0).2).1, (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hr0).2).2).2])
        (Finset.mem_erase.mp hr0).1 fun x hx _ y hxy hyu1 => by
          by_contra hy_not
          have hyR7 : y ∈ R7 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun h => hy_not (Finset.mem_insert_of_mem h)⟩
          rcases Finset.mem_insert.mp hx with hxz | hxB
          · have : y ∈ G.neighborFinset z ∩ R7 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z y).mpr (by rwa [← hxz]), hyR7⟩
            rw [hbEq, Finset.mem_singleton] at this; exact hyu1 (this.trans heq)
          · have hyU := (hB5_to_R7 x hxB y hyR7 hxy).2
            rw [hU_eq] at hyU; simp [hyu1] at hyU; exact hy_not (hyU ▸ Finset.mem_insert_self z B5)
    have hbR5 : b ∈ R5 := Finset.mem_erase.mpr ⟨hbu1, Finset.mem_erase.mpr ⟨hzb.ne.symm, hbR7⟩⟩
    -- Also `u₁` has `1` neighbor `d₁ ∈ R5` (`d₁ ≠ b`, else `b` is a cut-vertex)!
    have hu1_R7_1 : (G.neighborFinset u₁ ∩ R7).card = 1 := by
      have hle1 := hu_R7_le1 u₁ hu1U
      by_contra hne; have h0 : (G.neighborFinset u₁ ∩ R7).card = 0 := by omega
      obtain ⟨r0, hr0⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hbR5, hR5_5]; omega : 0 < (R5.erase b).card)
      have hr0_b : r0 ≠ b := (Finset.mem_erase.mp hr0).1
      have hr0_R5 : r0 ∈ R5 := (Finset.mem_erase.mp hr0).2
      have hv0b : v₀ ≠ b := fun h => (Finset.mem_sdiff.mp hbR7).2 (h ▸ Finset.mem_insert_self v₀ N0)
      exact no_cut_sub_s3 G h2 (insert u₁ (insert z B5)) b v₀ r0 (by simp [B5]) hv0b
        (by rw [hR5_eq] at hr0_R5; exact (Finset.mem_sdiff.mp hr0_R5).2) hr0_b fun x hx _ y hxy hyb => by
          by_contra hy_not
          have hyR7 : y ∈ R7 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun h => hy_not (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))⟩
          rcases Finset.mem_insert.mp hx with hxu1 | hx'
          · have : y ∈ G.neighborFinset u₁ ∩ R7 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u₁ y).mpr (by rwa [← hxu1]), hyR7⟩
            rw [Finset.card_eq_zero] at h0; rw [h0] at this; exact Finset.notMem_empty y this
          · rcases Finset.mem_insert.mp hx' with hxz | hxB
            · have : y ∈ G.neighborFinset z ∩ R7 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z y).mpr (by rwa [← hxz]), hyR7⟩
              rw [hbEq, Finset.mem_singleton] at this; exact hyb this
            · have hyU := (hB5_to_R7 x hxB y hyR7 hxy).2
              rw [hU_eq] at hyU; simp at hyU
              rcases hyU with rfl | rfl; exact hy_not (by simp); exact hy_not (by simp)
    obtain ⟨d₁, hd1Eq⟩ := Finset.card_eq_one.mp hu1_R7_1
    have hd1_in : d₁ ∈ G.neighborFinset u₁ ∩ R7 := by rw [hd1Eq]; simp
    have hu1d1 : G.Adj u₁ d₁ := (G.mem_neighborFinset u₁ d₁).mp (Finset.mem_inter.mp hd1_in).1
    have hd1R7 : d₁ ∈ R7 := (Finset.mem_inter.mp hd1_in).2
    have hd1z : d₁ ≠ z := fun h => by
      have : u₁ ∈ G.neighborFinset z ∩ R7 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z u₁).mpr (h ▸ hu1d1).symm, hu1R7⟩
      rw [hbEq, Finset.mem_singleton] at this; exact hbu1 this.symm
    have hd1R5 : d₁ ∈ R5 := Finset.mem_erase.mpr ⟨hu1d1.ne.symm, Finset.mem_erase.mpr ⟨hd1z, hd1R7⟩⟩
    have hbd1 : b ≠ d₁ := by
      intro heq
      obtain ⟨r0, hr0⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hbR5, hR5_5]; omega : 0 < (R5.erase b).card)
      have hv0b : v₀ ≠ b := fun h => (Finset.mem_sdiff.mp hbR7).2 (h ▸ Finset.mem_insert_self v₀ N0)
      exact no_cut_sub_s3 G h2 (insert u₁ (insert z B5)) b v₀ r0 (by simp [B5]) hv0b
        (by have hr0R5 := (Finset.mem_erase.mp hr0).2; rw [hR5_eq] at hr0R5; exact (Finset.mem_sdiff.mp hr0R5).2)
        (Finset.mem_erase.mp hr0).1 fun x hx _ y hxy hyb => by
          by_contra hy_not
          have hyR7 : y ∈ R7 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun h => hy_not (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))⟩
          rcases Finset.mem_insert.mp hx with hxu1 | hx'
          · have : y ∈ G.neighborFinset u₁ ∩ R7 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u₁ y).mpr (by rwa [← hxu1]), hyR7⟩
            rw [hd1Eq, Finset.mem_singleton] at this; exact hyb (this.trans heq.symm)
          · rcases Finset.mem_insert.mp hx' with hxz | hxB
            · have : y ∈ G.neighborFinset z ∩ R7 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z y).mpr (by rwa [← hxz]), hyR7⟩
              rw [hbEq, Finset.mem_singleton] at this; exact hyb this
            · have hyU := (hB5_to_R7 x hxB y hyR7 hxy).2
              rw [hU_eq] at hyU; simp at hyU; rcases hyU with rfl | rfl; exact hy_not (by simp); exact hy_not (by simp)
    -- `B5` has a `PathVec G 4` from `S₁ = N(z) ∩ N0` (size 1, `deg_{N0}(w₁) = 1`) to `S₂ = N(u₁) ∩ N0` (size ≥ 2)!
    have hzN0_1 : (G.neighborFinset z ∩ N0).card = 1 := by
      have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset z) R7
      rw [G.card_neighborFinset_eq_degree, hdz2, hz_R7_1] at hpart
      have hEq : G.neighborFinset z \ R7 = G.neighborFinset z ∩ N0 := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_inter, R7, Finset.mem_univ, true_and, not_not, SimpleGraph.mem_neighborFinset]
        exact ⟨fun ⟨hzx, hxB⟩ => ⟨hzx, (hB5_to_R7 x hxB z hzR7 hzx.symm).1⟩, fun ⟨hzx, hxN⟩ => ⟨hzx, Finset.mem_insert_of_mem hxN⟩⟩
      rw [hEq] at hpart; omega
    have hu1N0_2 : 2 ≤ (G.neighborFinset u₁ ∩ N0).card := by have := hu_N0_ge u₁ hu1U; have := hrest u₁ hu1z; omega
    have hcondB : ∀ w ∈ G.neighborFinset z ∩ N0, (G.neighborFinset w ∩ N0).card = 1 := fun w hw => by
      have hzw : G.Adj z w := (G.mem_neighborFinset z w).mp (Finset.mem_inter.mp hw).1
      have hwN : w ∈ N0 := (Finset.mem_inter.mp hw).2
      have hdw3 : G.degree w = 3 := s3_12to13_deg_ab_eq_3 G h2 z hrest (by omega) hLs hzw
      have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset w) B5
      rw [G.card_neighborFinset_eq_degree, hdw3] at hpart
      have hs1 : 1 ≤ (G.neighborFinset w \ B5).card :=
        Finset.card_pos.mpr ⟨z, Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset w z).mpr hzw.symm, (Finset.mem_sdiff.mp hzR7).2⟩⟩
      have hs_le1 : (G.neighborFinset w \ B5).card ≤ 1 := n12_ball_ext_le_one G h2 z hrest hn12 hLs hdv0 ((G.mem_neighborFinset v₀ w).mp hwN)
      have hv0_in : v₀ ∈ G.neighborFinset w ∩ B5 :=
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w v₀).mpr ((G.mem_neighborFinset v₀ w).mp hwN).symm, Finset.mem_insert_self v₀ N0⟩
      have hEq : (G.neighborFinset w ∩ B5).erase v₀ = G.neighborFinset w ∩ N0 := by
        ext x; simp only [Finset.mem_erase, Finset.mem_inter, B5, Finset.mem_insert]
        exact ⟨fun ⟨hx0, h1, h2'⟩ => ⟨h1, h2'.resolve_left hx0⟩, fun ⟨h1, hxN⟩ => ⟨fun h => hv0N0 (h ▸ hxN), h1, Or.inr hxN⟩⟩
      have hc := Finset.card_erase_of_mem hv0_in; rw [hEq] at hc; omega
    obtain ⟨PB, hPBmem, hPB0, hPBl⟩ := hamPath_B5_s3 G hdv0 hno_iso Finset.inter_subset_right Finset.inter_subset_right
      (hdisj_N0 z u₁ hzU hu1U hu1z.symm) (Finset.card_pos.mp (by rw [hzN0_1]; omega)) hu1N0_2 (Or.inr hcondB)
    obtain ⟨PBr, hPBrmem, hPBr0, hPBrl⟩ := rev_pathVec_mem PB hPBmem
    -- Now `R5` has `deg_{R5}(b) ≥ 2`, `deg_{R5}(d₁) ≥ 2`, and the other 3 vertices have `deg_{R5} ≥ 3`!
    obtain ⟨f₂, hf2_m⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hbd1.symm, hd1R5⟩), Finset.card_erase_of_mem hbR5, hR5_5]; omega :
      0 < ((R5.erase b).erase d₁).card)
    have hf2d1 : f₂ ≠ d₁ := (Finset.mem_erase.mp hf2_m).1
    have hf2b : f₂ ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hf2_m).2).1
    have hf2R5 : f₂ ∈ R5 := (Finset.mem_erase.mp (Finset.mem_erase.mp hf2_m).2).2
    have hdeg_R5 : ∀ v ∈ R5, (G.neighborFinset v ∩ R5).card + (if v = b then 1 else 0) + (if v = d₁ then 1 else 0) = G.degree v := by
      intro v hvR5
      have hvR7 : v ∈ R7 := (Finset.mem_erase.mp (Finset.mem_erase.mp hvR5).2).2
      have hvu1 : v ≠ u₁ := (Finset.mem_erase.mp hvR5).1
      have hvz : v ≠ z := (Finset.mem_erase.mp (Finset.mem_erase.mp hvR5).2).1
      have hv_notU : v ∉ U := fun h => by rw [hU_eq] at h; simp [hvz, hvu1] at h
      have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset v) R5
      rw [G.card_neighborFinset_eq_degree] at hpart
      have hsub : G.neighborFinset v \ R5 = ({z, u₁} : Finset V).filter (fun x => G.Adj v x) := by
        ext x; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hvx, hxR5⟩
          by_cases hxB : x ∈ B5
          · exfalso; exact hv_notU (hB5_to_R7 x hxB v hvR7 hvx.symm).2
          · have hxR7 : x ∈ R7 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxB⟩
            by_cases hxz : x = z
            · exact ⟨Or.inl hxz, hvx⟩
            · by_cases hxu1 : x = u₁
              · exact ⟨Or.inr hxu1, hvx⟩
              · exact absurd (Finset.mem_erase.mpr ⟨hxu1, Finset.mem_erase.mpr ⟨hxz, hxR7⟩⟩) hxR5
        · rintro ⟨h1 | h1, hvx⟩
          · subst h1; exact ⟨hvx, fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl⟩
          · subst h1; exact ⟨hvx, fun h => (Finset.mem_erase.mp h).1 rfl⟩
      have h1 : G.Adj v z ↔ v = b := ⟨fun h => by
          have : v ∈ G.neighborFinset z ∩ R7 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z v).mpr h.symm, hvR7⟩
          rw [hbEq, Finset.mem_singleton] at this; exact this, fun h => h ▸ hzb.symm⟩
      have h2' : G.Adj v u₁ ↔ v = d₁ := ⟨fun h => by
          have : v ∈ G.neighborFinset u₁ ∩ R7 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u₁ v).mpr h.symm, hvR7⟩
          rw [hd1Eq, Finset.mem_singleton] at this; exact this, fun h => h ▸ hu1d1.symm⟩
      rw [hsub, Finset.card_filter, Finset.sum_pair hu1z.symm] at hpart
      simp only [h1, h2'] at hpart; omega
    obtain ⟨PR, hPRmem, hPR0, _⟩ := hamPath_S5_ge_s3 G R5 hR5_5 hbR5 hd1R5 hf2R5 hbd1 hf2b.symm hf2d1.symm
      ⟨by have := hdeg_R5 b hbR5; rw [if_pos rfl, if_neg hbd1] at this; have := hrest b hzb.ne.symm; omega,
       by have := hdeg_R5 d₁ hd1R5; rw [if_neg hbd1.symm, if_pos rfl] at this; have := hrest d₁ hd1z; omega,
       by have := hdeg_R5 f₂ hf2R5; rw [if_neg hf2b, if_neg hf2d1] at this; have := hrest f₂ (Finset.mem_erase.mp (Finset.mem_erase.mp hf2R5).2).1; omega⟩
      (fun v hv hvb hvd1 _ => by have := hdeg_R5 v hv; rw [if_neg hvb, if_neg hvd1] at this; have := hrest v (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1; omega)
    exact lift_n12_traceable G hn12 B5
      PBr hPBrmem PR (hR5_eq ▸ hPRmem)
      ((G.mem_neighborFinset u₁ _).mp (Finset.mem_inter.mp (hPBr0.symm ▸ hPBl)).1)
      ((G.mem_neighborFinset z _).mp (Finset.mem_inter.mp (hPBrl.symm ▸ hPB0)).1).symm
      (hPR0.symm ▸ hzb)
  · -- **Case A (`z ∉ U`)**: `U = {u₁, u₂}`, each with 2 stubs from `B5` and 1 neighbor in `R5`!
    have hU2 : U.card = 2 := by
      have hge : 2 * U.card ≤ ∑ u ∈ U, (G.neighborFinset u ∩ N0).card := by
        calc 2 * U.card = ∑ _u ∈ U, 2 := by rw [Finset.sum_const, smul_eq_mul]; ring
          _ ≤ ∑ u ∈ U, (G.neighborFinset u ∩ N0).card := Finset.sum_le_sum fun u hu => by
              have huz : u ≠ z := fun h => hzU (h ▸ hu)
              have := hu_N0_ge u hu; have := hrest u huz; omega
      omega
    obtain ⟨u₁, u₂, hu12, hU_eq⟩ := Finset.card_eq_two.mp hU2
    have hu1U : u₁ ∈ U := by rw [hU_eq]; simp
    have hu2U : u₂ ∈ U := by rw [hU_eq]; simp
    have hu1z : u₁ ≠ z := fun h => hzU (h ▸ hu1U)
    have hu2z : u₂ ≠ z := fun h => hzU (h ▸ hu2U)
    have hu1R7 : u₁ ∈ R7 := hU_sub_R7 hu1U
    have hu2R7 : u₂ ∈ R7 := hU_sub_R7 hu2U
    have hsum4 := he_UN0_le4; rw [hU_eq, Finset.sum_pair hu12] at hsum4
    have hu1N0_ge2 : 2 ≤ (G.neighborFinset u₁ ∩ N0).card := by have := hu_N0_ge u₁ hu1U; have := hrest u₁ hu1z; omega
    have hu2N0_ge2 : 2 ≤ (G.neighborFinset u₂ ∩ N0).card := by have := hu_N0_ge u₂ hu2U; have := hrest u₂ hu2z; omega
    have hu1N0_eq2 : (G.neighborFinset u₁ ∩ N0).card = 2 := by omega
    have hu2N0_eq2 : (G.neighborFinset u₂ ∩ N0).card = 2 := by omega
    let R5 := (R7.erase u₁).erase u₂
    have hR5_5 : R5.card = 5 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu12.symm, hu2R7⟩), Finset.card_erase_of_mem hu1R7, hR7_7]
    have hzR5 : z ∈ R5 := Finset.mem_erase.mpr ⟨hu2z.symm, Finset.mem_erase.mpr ⟨hu1z.symm, hzR7⟩⟩
    have hR5_eq : R5 = Finset.univ \ insert u₁ (insert u₂ B5) := by
      ext x; simp only [R5, R7, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert]; tauto
    -- Neither `u₁` nor `u₂` has 0 neighbors in `R7`, and `u₁ ≁ u₂`!
    have hu_R7_1 : ∀ u v : V, u ∈ U → v ∈ U → u ≠ v → (G.neighborFinset u ∩ R7).card = 1 := fun u v huU hvU huv => by
      have hle1 := hu_R7_le1 u huU
      have hvR7 := hU_sub_R7 hvU
      by_contra hne; have h0 : (G.neighborFinset u ∩ R7).card = 0 := by omega
      have hv0v : v₀ ≠ v := fun h => (Finset.mem_sdiff.mp hvR7).2 (h ▸ Finset.mem_insert_self v₀ N0)
      have hz_not_in : z ∉ insert u B5 := fun h => by rcases Finset.mem_insert.mp h with h1 | h2; exact hzU (h1 ▸ huU); exact (Finset.mem_sdiff.mp hzR7).2 h2
      have hzv : z ≠ v := fun h => hzU (h ▸ hvU)
      exact no_cut_sub_s3 G h2 (insert u B5) v v₀ z (Finset.mem_insert_of_mem (Finset.mem_insert_self v₀ N0)) hv0v
        hz_not_in hzv fun x hx _ y hxy hyv => by
          by_contra hy_not
          have hyR7 : y ∈ R7 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun h => hy_not (Finset.mem_insert_of_mem h)⟩
          rcases Finset.mem_insert.mp hx with hxz | hxB
          · have : y ∈ G.neighborFinset u ∩ R7 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u y).mpr (by rwa [← hxz]), hyR7⟩
            rw [Finset.card_eq_zero] at h0; rw [h0] at this; exact Finset.notMem_empty y this
          · have hyU := (hB5_to_R7 x hxB y hyR7 hxy).2
            have hy_u : y = u := by
              rw [hU_eq] at huU hvU hyU; simp at huU hvU hyU
              rcases huU with rfl | rfl <;> rcases hvU with rfl | rfl <;> rcases hyU with rfl | rfl <;> first | rfl | exact absurd rfl huv | exact absurd rfl hyv
            exact hy_not (hy_u ▸ Finset.mem_insert_self u B5)
    obtain ⟨d₁, hd1Eq⟩ := Finset.card_eq_one.mp (hu_R7_1 u₁ u₂ hu1U hu2U hu12)
    obtain ⟨d₂, hd2Eq⟩ := Finset.card_eq_one.mp (hu_R7_1 u₂ u₁ hu2U hu1U hu12.symm)
    have hd1_in : d₁ ∈ G.neighborFinset u₁ ∩ R7 := by rw [hd1Eq]; simp
    have hd2_in : d₂ ∈ G.neighborFinset u₂ ∩ R7 := by rw [hd2Eq]; simp
    have hu1d1 : G.Adj u₁ d₁ := (G.mem_neighborFinset u₁ d₁).mp (Finset.mem_inter.mp hd1_in).1
    have hu2d2 : G.Adj u₂ d₂ := (G.mem_neighborFinset u₂ d₂).mp (Finset.mem_inter.mp hd2_in).1
    have hd1R7 : d₁ ∈ R7 := (Finset.mem_inter.mp hd1_in).2
    have hd2R7 : d₂ ∈ R7 := (Finset.mem_inter.mp hd2_in).2
    have hd1u2 : d₁ ≠ u₂ := by
      intro heq
      have hd2u1 : d₂ = u₁ := by
        have : u₁ ∈ G.neighborFinset u₂ ∩ R7 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u₂ u₁).mpr (heq ▸ hu1d1).symm, hu1R7⟩
        rw [hd2Eq, Finset.mem_singleton] at this; exact this.symm
      have hcard7 : (insert u₁ (insert u₂ B5)).card < Fintype.card V := by
        rw [Finset.card_insert_of_notMem (by simp [hu12, (Finset.mem_sdiff.mp hu1R7).2]),
            Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hu2R7).2, hB5_5, hn12]; omega
      exact no_closed_sub_s3 G h2.1 (insert u₁ (insert u₂ B5)) ⟨v₀, by simp [B5]⟩ hcard7 fun x hx y hxy => by
        by_contra hy_not
        have hyR7 : y ∈ R7 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun h => hy_not (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))⟩
        rcases Finset.mem_insert.mp hx with hxu1 | hx'
        · have : y ∈ G.neighborFinset u₁ ∩ R7 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u₁ y).mpr (by rwa [← hxu1]), hyR7⟩
          rw [hd1Eq, Finset.mem_singleton] at this; exact hy_not (by rw [this, heq]; simp)
        · rcases Finset.mem_insert.mp hx' with hxz | hxB
          · have : y ∈ G.neighborFinset u₂ ∩ R7 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u₂ y).mpr (by rwa [← hxz]), hyR7⟩
            rw [hd2Eq, Finset.mem_singleton] at this; exact hy_not (by rw [this, hd2u1]; simp)
          · have hyU := (hB5_to_R7 x hxB y hyR7 hxy).2
            rw [hU_eq] at hyU; simp at hyU; rcases hyU with rfl | rfl; exact hy_not (by simp); exact hy_not (by simp)
    have hd2u1 : d₂ ≠ u₁ := fun h => by
      have : u₂ ∈ G.neighborFinset u₁ ∩ R7 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u₁ u₂).mpr (h ▸ hu2d2).symm, hu2R7⟩
      rw [hd1Eq, Finset.mem_singleton] at this; exact hd1u2 this.symm
    have hd1R5 : d₁ ∈ R5 := Finset.mem_erase.mpr ⟨hd1u2, Finset.mem_erase.mpr ⟨hu1d1.ne.symm, hd1R7⟩⟩
    have hd2R5 : d₂ ∈ R5 := Finset.mem_erase.mpr ⟨hu2d2.ne.symm, Finset.mem_erase.mpr ⟨hd2u1, hd2R7⟩⟩
    have hd12 : d₁ ≠ d₂ := by
      intro heq
      obtain ⟨r0, hr0⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hd1R5, hR5_5]; omega : 0 < (R5.erase d₁).card)
      have hv0d1 : v₀ ≠ d₁ := fun h => (Finset.mem_sdiff.mp hd1R7).2 (h ▸ Finset.mem_insert_self v₀ N0)
      exact no_cut_sub_s3 G h2 (insert u₁ (insert u₂ B5)) d₁ v₀ r0 (by simp [B5]) hv0d1
        (by have hr0R5 := (Finset.mem_erase.mp hr0).2; rw [hR5_eq] at hr0R5; exact (Finset.mem_sdiff.mp hr0R5).2)
        (Finset.mem_erase.mp hr0).1 fun x hx _ y hxy hyd1 => by
          by_contra hy_not
          have hyR7 : y ∈ R7 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun h => hy_not (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))⟩
          rcases Finset.mem_insert.mp hx with hxu1 | hx'
          · have : y ∈ G.neighborFinset u₁ ∩ R7 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u₁ y).mpr (by rwa [← hxu1]), hyR7⟩
            rw [hd1Eq, Finset.mem_singleton] at this; exact hyd1 this
          · rcases Finset.mem_insert.mp hx' with hxz | hxB
            · have : y ∈ G.neighborFinset u₂ ∩ R7 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u₂ y).mpr (by rwa [← hxz]), hyR7⟩
              rw [hd2Eq, Finset.mem_singleton] at this; exact hyd1 (this.trans heq.symm)
            · have hyU := (hB5_to_R7 x hxB y hyR7 hxy).2
              rw [hU_eq] at hyU; simp at hyU; rcases hyU with rfl | rfl; exact hy_not (by simp); exact hy_not (by simp)
    -- `B5` has a `PathVec G 4` from `N(u₁) ∩ N0` to `N(u₂) ∩ N0`!
    obtain ⟨PB, hPBmem, hPB0, hPBl⟩ := hamPath_B5_s3 G hdv0 hno_iso Finset.inter_subset_right Finset.inter_subset_right
      (hdisj_N0 u₁ u₂ hu1U hu2U hu12) (Finset.card_pos.mp (by rw [hu1N0_eq2]; omega)) (by rw [hu2N0_eq2]) (Or.inl hu1N0_eq2)
    have hdeg_R5 : ∀ v ∈ R5, (G.neighborFinset v ∩ R5).card + (if v = d₁ then 1 else 0) + (if v = d₂ then 1 else 0) = G.degree v := by
      intro v hvR5
      have hvR7 : v ∈ R7 := (Finset.mem_erase.mp (Finset.mem_erase.mp hvR5).2).2
      have hvu2 : v ≠ u₂ := (Finset.mem_erase.mp hvR5).1
      have hvu1 : v ≠ u₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hvR5).2).1
      have hv_notU : v ∉ U := fun h => by rw [hU_eq] at h; simp [hvu1, hvu2] at h
      have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset v) R5
      rw [G.card_neighborFinset_eq_degree] at hpart
      have hsub : G.neighborFinset v \ R5 = ({u₁, u₂} : Finset V).filter (fun x => G.Adj v x) := by
        ext x; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hvx, hxR5⟩
          by_cases hxB : x ∈ B5
          · exfalso; exact hv_notU (hB5_to_R7 x hxB v hvR7 hvx.symm).2
          · have hxR7 : x ∈ R7 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxB⟩
            by_cases hxu1 : x = u₁
            · exact ⟨Or.inl hxu1, hvx⟩
            · by_cases hxu2 : x = u₂
              · exact ⟨Or.inr hxu2, hvx⟩
              · exact absurd (Finset.mem_erase.mpr ⟨hxu2, Finset.mem_erase.mpr ⟨hxu1, hxR7⟩⟩) hxR5
        · rintro ⟨h1 | h1, hvx⟩
          · subst h1; exact ⟨hvx, fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl⟩
          · subst h1; exact ⟨hvx, fun h => (Finset.mem_erase.mp h).1 rfl⟩
      have h1 : G.Adj v u₁ ↔ v = d₁ := ⟨fun h => by
          have : v ∈ G.neighborFinset u₁ ∩ R7 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u₁ v).mpr h.symm, hvR7⟩
          rw [hd1Eq, Finset.mem_singleton] at this; exact this, fun h => h ▸ hu1d1.symm⟩
      have h2' : G.Adj v u₂ ↔ v = d₂ := ⟨fun h => by
          have : v ∈ G.neighborFinset u₂ ∩ R7 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u₂ v).mpr h.symm, hvR7⟩
          rw [hd2Eq, Finset.mem_singleton] at this; exact this, fun h => h ▸ hu2d2.symm⟩
      rw [hsub, Finset.card_filter, Finset.sum_pair hu12] at hpart
      simp only [h1, h2'] at hpart; omega
    -- Assemble from a `PathVec G 4` spanning `R5` starting at `d₁` or `d₂`!
    have hfinish : ∀ PR : PathVec G 4, (∀ v, (∃ i, PR.f i = v) ↔ v ∈ R5) →
        (PR.f 0 = d₁ ∨ PR.f 0 = d₂) → IsTraceable G := by
      intro PR hPRmem hPR0
      rcases hPR0 with hd1_0 | hd2_0
      · obtain ⟨PBr, hPBrmem, hPBr0, hPBrl⟩ := rev_pathVec_mem PB hPBmem
        have hR5_eq' : R5 = Finset.univ \ insert u₂ (insert u₁ B5) := by
          rw [hR5_eq]; ext x; simp [Finset.mem_sdiff, Finset.mem_insert]; tauto
        exact lift_n12_traceable G hn12 B5
          PBr hPBrmem PR (hR5_eq' ▸ hPRmem)
          ((G.mem_neighborFinset u₂ _).mp (Finset.mem_inter.mp (hPBr0.symm ▸ hPBl)).1)
          ((G.mem_neighborFinset u₁ _).mp (Finset.mem_inter.mp (hPBrl.symm ▸ hPB0)).1).symm
          (hd1_0.symm ▸ hu1d1)
      · exact lift_n12_traceable G hn12 B5
          PB hPBmem PR (hR5_eq ▸ hPRmem)
          ((G.mem_neighborFinset u₁ _).mp (Finset.mem_inter.mp hPB0).1)
          ((G.mem_neighborFinset u₂ _).mp (Finset.mem_inter.mp hPBl).1).symm
          (hd2_0.symm ▸ hu2d2)
    by_cases hz_sep : z ≠ d₁ ∧ z ≠ d₂
    · obtain ⟨hzd1, hzd2⟩ := hz_sep
      obtain ⟨PR, hPRmem, _, hPRl⟩ := hamPath_S5_ge_s3 G R5 hR5_5 hzR5 hd1R5 hd2R5 hzd1 hzd2 hd12
        ⟨by have := hdeg_R5 z hzR5; rw [if_neg hzd1, if_neg hzd2, hdz2] at this; omega,
         by have := hdeg_R5 d₁ hd1R5; rw [if_pos rfl, if_neg hd12] at this; have := hrest d₁ hzd1.symm; omega,
         by have := hdeg_R5 d₂ hd2R5; rw [if_neg hd12.symm, if_pos rfl] at this; have := hrest d₂ hzd2.symm; omega⟩
        (fun v hv hvz hvd1 hvd2 => by have := hdeg_R5 v hv; rw [if_neg hvd1, if_neg hvd2] at this; have := hrest v hvz; omega)
      obtain ⟨PRr, hPRrmem, hPRr0, _⟩ := rev_pathVec_mem PR hPRmem
      exact hfinish PRr hPRrmem (hPRr0.symm ▸ hPRl)
    · -- `z = d₁` or `z = d₂`: `deg_{R5}(z) = 1`, let `d_other` be the other of `{d₁, d₂}`!
      obtain ⟨d_o, hdoR5, hzdo, hdeg_o, hdeg_rest3, hwhich⟩ :
          ∃ d_o : V, d_o ∈ R5 ∧ z ≠ d_o ∧ 2 ≤ (G.neighborFinset d_o ∩ R5).card ∧
            (∀ v ∈ R5, v ≠ z → v ≠ d_o → 3 ≤ (G.neighborFinset v ∩ R5).card) ∧ (z = d₁ ∨ z = d₂) := by
        by_cases h1 : z = d₁
        · exact ⟨d₂, hd2R5, h1 ▸ hd12,
            by have := hdeg_R5 d₂ hd2R5; rw [if_neg hd12.symm, if_pos rfl] at this; have := hrest d₂ (h1 ▸ hd12).symm; omega,
            fun v hv hvz hvd2 => by have := hdeg_R5 v hv; rw [if_neg (h1 ▸ hvz), if_neg hvd2] at this; have := hrest v hvz; omega,
            Or.inl h1⟩
        · have h2' : z = d₂ := by tauto
          exact ⟨d₁, hd1R5, h2' ▸ hd12.symm,
            by have := hdeg_R5 d₁ hd1R5; rw [if_pos rfl, if_neg hd12] at this; have := hrest d₁ (h2' ▸ hd12.symm).symm; omega,
            fun v hv hvz hvd1 => by have := hdeg_R5 v hv; rw [if_neg hvd1, if_neg (h2' ▸ hvz)] at this; have := hrest v hvz; omega,
            Or.inr h2'⟩
      have hdz_R5_1 : (G.neighborFinset z ∩ R5).card = 1 := by
        have := hdeg_R5 z hzR5; rcases hwhich with h1 | h2'
        · rw [if_pos h1, if_neg (h1 ▸ hd12), hdz2] at this; omega
        · rw [if_neg (h2' ▸ hd12.symm), if_pos h2', hdz2] at this; omega
      obtain ⟨q, hqEq⟩ := Finset.card_eq_one.mp hdz_R5_1
      have hq_in : q ∈ G.neighborFinset z ∩ R5 := by rw [hqEq]; simp
      have hzq : G.Adj z q := (G.mem_neighborFinset z q).mp (Finset.mem_inter.mp hq_in).1
      have hqR5 : q ∈ R5 := (Finset.mem_inter.mp hq_in).2
      let R4 := R5.erase z
      have hR4_4 : R4.card = 4 := by rw [Finset.card_erase_of_mem hzR5, hR5_5]
      have hqR4 : q ∈ R4 := Finset.mem_erase.mpr ⟨hzq.ne.symm, hqR5⟩
      have hdoR4 : d_o ∈ R4 := Finset.mem_erase.mpr ⟨hzdo.symm, hdoR5⟩
      have hR4_deg3 : ∀ v ∈ R4, v ≠ q → v ≠ d_o → (G.neighborFinset v ∩ R4).card = 3 := fun v hvR4 hvq hvdo => by
        have hvz : v ≠ z := (Finset.mem_erase.mp hvR4).1
        have hvR5 : v ∈ R5 := (Finset.mem_erase.mp hvR4).2
        have hzv_na : ¬ G.Adj z v := fun h => by
          have : v ∈ G.neighborFinset z ∩ R5 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z v).mpr h, hvR5⟩
          rw [hqEq, Finset.mem_singleton] at this; exact hvq this
        have hEq : G.neighborFinset v ∩ R4 = G.neighborFinset v ∩ R5 := by
          ext y; simp only [Finset.mem_inter, R4, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
          exact ⟨fun ⟨h1, _, h2'⟩ => ⟨h1, h2'⟩, fun ⟨hvy, hyR5⟩ => ⟨hvy, fun h => hzv_na (h ▸ hvy.symm), hyR5⟩⟩
        have hle3 : (G.neighborFinset v ∩ R4).card ≤ 3 := by
          have hsub : G.neighborFinset v ∩ R4 ⊆ R4.erase v := fun y hy =>
            Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v y).mp (Finset.mem_inter.mp hy).1).ne.symm, (Finset.mem_inter.mp hy).2⟩
          have := Finset.card_le_card hsub; rwa [Finset.card_erase_of_mem hvR4, hR4_4] at this
        have hge3 := hdeg_rest3 v hvR5 hvz hvdo; rw [hEq] at hle3; rw [hEq]; omega
      by_cases hqdo : q = d_o
      · -- `q = d_o`: ALL 3 of `R4.erase q` have `deg_{R4} = 3` (they form a `K₄` with `q`!)
        obtain ⟨y1, hy1⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hqR4, hR4_4]; omega : 0 < (R4.erase q).card)
        have hy1q : y1 ≠ q := (Finset.mem_erase.mp hy1).1
        have hy1R4 : y1 ∈ R4 := (Finset.mem_erase.mp hy1).2
        obtain ⟨y2, y3, hy23, hy23Eq⟩ := Finset.card_eq_two.mp (by
          rw [Finset.card_erase_of_mem hy1, Finset.card_erase_of_mem hqR4, hR4_4] : ((R4.erase q).erase y1).card = 2)
        have hy2_m : y2 ∈ (R4.erase q).erase y1 := by rw [hy23Eq]; simp
        have hy3_m : y3 ∈ (R4.erase q).erase y1 := by rw [hy23Eq]; simp
        have hy21 : y2 ≠ y1 := (Finset.mem_erase.mp hy2_m).1
        have hy2q : y2 ≠ q := (Finset.mem_erase.mp (Finset.mem_erase.mp hy2_m).2).1
        have hy2R4 : y2 ∈ R4 := (Finset.mem_erase.mp (Finset.mem_erase.mp hy2_m).2).2
        have hy31 : y3 ≠ y1 := (Finset.mem_erase.mp hy3_m).1
        have hy3q : y3 ≠ q := (Finset.mem_erase.mp (Finset.mem_erase.mp hy3_m).2).1
        have hy3R4 : y3 ∈ R4 := (Finset.mem_erase.mp (Finset.mem_erase.mp hy3_m).2).2
        have hall_adj : ∀ u ∈ R4, u ≠ q → ∀ w ∈ R4, w ≠ u → G.Adj u w := fun u hu huq w hw hwu => by
          have hEq : G.neighborFinset u ∩ R4 = R4.erase u := Finset.eq_of_subset_of_card_le
            (fun t ht => Finset.mem_erase.mpr ⟨((G.mem_neighborFinset u t).mp (Finset.mem_inter.mp ht).1).ne.symm, (Finset.mem_inter.mp ht).2⟩)
            (by rw [Finset.card_erase_of_mem hu, hR4_4, hR4_deg3 u hu huq (hqdo ▸ huq)])
          exact (G.mem_neighborFinset u w).mp (Finset.mem_inter.mp (by rw [hEq]; exact Finset.mem_erase.mpr ⟨hwu, hw⟩)).1
        obtain ⟨PR, hPRmem, hPR0, _⟩ := mkPathVec4_of_5 hR5_5 z q y1 y2 y3
          (by simp [hzq.ne, Ne.symm (Finset.mem_erase.mp hy1R4).1, Ne.symm (Finset.mem_erase.mp hy2R4).1, Ne.symm (Finset.mem_erase.mp hy3R4).1,
                    hy1q.symm, hy2q.symm, hy3q.symm, hy21.symm, hy31.symm, hy23])
          ⟨hzR5, hqR5, (Finset.mem_erase.mp hy1R4).2, (Finset.mem_erase.mp hy2R4).2, (Finset.mem_erase.mp hy3R4).2⟩
          hzq (hall_adj y1 hy1R4 hy1q q hqR4 hy1q.symm).symm (hall_adj y1 hy1R4 hy1q y2 hy2R4 hy21) (hall_adj y2 hy2R4 hy2q y3 hy3R4 hy23.symm)
        exact hfinish PR hPRmem (hPR0.symm ▸ hwhich)
      · obtain ⟨x, y, hxR4, hyR4, hxy, hxq, hxdo, hyq, hydo, hqx, hxy', hydo'⟩ :=
          hamPath_S4_s3 G R4 hR4_4 hqR4 hdoR4 hqdo hR4_deg3
        obtain ⟨PR, hPRmem, hPR0, _⟩ := mkPathVec4_of_5 hR5_5 z q x y d_o
          (by simp [hzq.ne, Ne.symm (Finset.mem_erase.mp hxR4).1, Ne.symm (Finset.mem_erase.mp hyR4).1, hzdo,
                    hxq.symm, hyq.symm, hqdo, hxy, hxdo, hydo])
          ⟨hzR5, hqR5, (Finset.mem_erase.mp hxR4).2, (Finset.mem_erase.mp hyR4).2, hdoR5⟩ hzq hqx hxy' hydo'
        exact hfinish PR hPRmem (hPR0.symm ▸ hwhich)

/-! ### Section 5: Complete closure of `n = 11` (`delZ_s3_n11_twoConn`) and Master Theorem -/

omit [Fintype V] [DecidableEq V] in
/-- Build a `CycleVec G m` (`3 ≤ m`) directly from a nodup list `L` of length `m` whose cyclic
    consecutive elements are adjacent, contradicting maximality of `C : CycleVec G ℓ` when `ℓ < m`. -/
private lemma no_cycle_of_list_s3 (G : SimpleGraph V)
    {ℓ m : ℕ} (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec G ℓ'))
    (hm3 : 3 ≤ m) (hℓm : ℓ < m)
    (L : List V) (hlen : L.length = m) (hnd : L.Nodup)
    (hadj : ∀ k : Fin m, G.Adj (L.get ⟨k.val, hlen ▸ k.isLt⟩)
      (L.get ⟨(k.val + 1) % m, hlen ▸ Nat.mod_lt _ (by omega)⟩)) : False := by
  let f : Fin m → V := fun k => L.get ⟨k.val, hlen ▸ k.isLt⟩
  have hinj : Function.Injective f := fun i j hij => by
    have h1 : (⟨i.val, hlen ▸ i.isLt⟩ : Fin L.length) = ⟨j.val, hlen ▸ j.isLt⟩ :=
      (List.nodup_iff_injective_get.mp hnd) hij
    exact Fin.ext (Fin.mk.inj h1)
  have hadj' : ∀ i : Fin m, G.Adj (f i) (f (nextIdx i)) := fun i => by
    dsimp only [f, nextIdx]
    exact hadj i
  exact (hmax m hℓm).false ⟨hm3, f, hinj, hadj'⟩


omit [Fintype V] [DecidableEq V] in
/-- Ultra-fast cycle refutation from `L.IsChain G.Adj` and wrap-around edge `G.Adj (L.getLast _) (L.head _)`. -/
private lemma no_cycle_chain_s3 (G : SimpleGraph V)
    {ℓ m : ℕ} (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec G ℓ'))
    (hm3 : 3 ≤ m) (hℓm : ℓ < m)
    (L : List V) (hlen : L.length = m) (hnd : L.Nodup)
    (hch : L.IsChain G.Adj)
    (hwrap : G.Adj (L.getLast (List.ne_nil_of_length_pos (by omega))) (L.head (List.ne_nil_of_length_pos (by omega)))) : False := by
  refine no_cycle_of_list_s3 G hmax hm3 hℓm L hlen hnd fun k => ?_
  by_cases hlast : k.val + 1 < m
  · have hmod : (k.val + 1) % m = k.val + 1 := Nat.mod_eq_of_lt hlast
    have h1 := List.isChain_iff_getElem.mp hch k.val (by omega)
    simp only [List.get_eq_getElem, hmod]
    exact h1
  · have hk : k.val = m - 1 := by omega
    have hmod : (k.val + 1) % m = 0 := by rw [show k.val + 1 = m by omega, Nat.mod_self]
    simp only [List.get_eq_getElem, hmod]
    have hgl : L[k.val]'(by omega) = L.getLast (List.ne_nil_of_length_pos (by omega)) := by
      rw [List.getLast_eq_getElem]; congr 1; omega
    have hhd : L[0]'(by omega) = L.head (List.ne_nil_of_length_pos (by omega)) := (List.head_eq_getElem _).symm
    rw [hgl, hhd]; exact hwrap

/-- Contradict `IsOneTough (JoinK1 G)` via a cut `S : Finset V` and a surjective coloring
    `col : V → Fin (S.card + 2)` on `univ \ S` that is constant across edges outside `S`. -/
private lemma not_oneTough_joinK1_of_col_s3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (htough : IsOneTough (JoinK1 G))
    (S : Finset V) (col : V → Fin (S.card + 2))
    (hsurj : ∀ c : Fin (S.card + 2), ∃ v : V, v ∉ S ∧ col v = c)
    (hconst : ∀ u v : V, u ∉ S → v ∉ S → G.Adj u v → col u = col v) : False := by
  let TS : Finset (Option V) := insert (none : Option V) (S.image some)
  have hTS_card : TS.card = S.card + 1 := by
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective S (fun _ _ h => Option.some.inj h)]
  have hTS_ne : TS.Nonempty := ⟨none, Finset.mem_insert_self none _⟩
  let f : {w : Option V // w ∉ TS} → Fin (TS.card + 1) := fun x =>
    match x.val with
    | none => ⟨0, by omega⟩
    | some v => ⟨(col v).val, by have := (col v).isLt; omega⟩
  have hf_surj : Function.Surjective f := fun c => by
    obtain ⟨v, hvS, hvc⟩ := hsurj ⟨c.val, by have := c.isLt; omega⟩
    have hvTS : (some v : Option V) ∉ TS := by simp [TS, hvS]
    refine ⟨⟨some v, hvTS⟩, ?_⟩
    ext; dsimp only [f]; rw [hvc]
  obtain ⟨u, v, huv, hne⟩ := htough TS hTS_ne f hf_surj
  cases hu : u.val with
  | none => exact u.property (by simp [TS, hu])
  | some a =>
    cases hv : v.val with
    | none => exact v.property (by simp [TS, hv])
    | some b =>
      have haS : a ∉ S := fun h => u.property (by simp [TS, hu, h])
      have hbS : b ∉ S := fun h => v.property (by simp [TS, hv, h])
      have hab : G.Adj a b := by rw [hu, hv] at huv; exact huv
      apply hne; ext; simp only [f, hu, hv]; exact congrArg Fin.val (hconst a b haS hbS hab)

omit [Fintype V] [DecidableEq V] in
/-- Convert `ReachIn G S u v` into an explicit `PathVec G p` inside `S`. -/
private lemma reachIn_to_pathVec_s3 (G : SimpleGraph V) (S : Finset V) {u v : V}
    (hr : ReachIn G S u v) :
    ∃ (p : ℕ) (P : PathVec G p), (∀ k, P.f k ∈ S) ∧ P.f 0 = u ∧ P.f (Fin.last p) = v := by
  obtain ⟨w, hw⟩ := hr
  let q := w.toPath
  have hsub : ∀ x ∈ q.1.support, x ∈ S := fun x hx => hw x (Walk.support_toPath_subset_support w hx)
  let P : PathVec G q.1.length := {
    f := fun k => q.1.getVert k.1
    inj := fun k1 k2 heq => Fin.ext (q.2.getVert_injOn (Fin.is_le k1) (Fin.is_le k2) heq)
    adj := fun k => q.1.adj_getVert_succ k.isLt
  }
  exact ⟨q.1.length, P, fun k => hsub _ (Walk.getVert_mem_support q.1 k.1), q.1.getVert_zero, q.1.getVert_length⟩

omit [Fintype V] [DecidableEq V] in
private lemma prepend_pathVec_s3 {G : SimpleGraph V} {p : ℕ} (P : PathVec G p) (a : V)
    (hnot : ∀ k, P.f k ≠ a) (hadj : G.Adj a (P.f 0)) :
    ∃ Q : PathVec G (p + 1), Q.f 0 = a ∧ Q.f (Fin.last (p + 1)) = P.f (Fin.last p) ∧
      ∀ k, Q.f k = a ∨ ∃ j, Q.f k = P.f j := by
  let Q : PathVec G (p + 1) := {
    f := Fin.cons a P.f
    inj := by
      intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases (fun _ => rfl) (fun j' hij => ?_) j
        simp [Fin.cons] at hij; exact absurd hij.symm (hnot j')
      · refine Fin.cases (fun hij => ?_) (fun j' hij => ?_) j
        · simp [Fin.cons] at hij; exact absurd hij (hnot i')
        · simp [Fin.cons] at hij; exact congrArg Fin.succ (P.inj hij)
    adj := fun k => by
      refine Fin.cases ?_ (fun k' => ?_) k
      · exact hadj
      · exact P.adj k'
  }
  refine ⟨Q, rfl, by simp [Q, Fin.last, Fin.cons], fun k => ?_⟩
  refine Fin.cases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) k

omit [Fintype V] [DecidableEq V] in
private def revPathVec_s3 {G : SimpleGraph V} {p : ℕ} (P : PathVec G p) : PathVec G p where
  f k := P.f k.rev
  inj i j hij := Fin.rev_injective (P.inj hij)
  adj k := by
    have hk := k.isLt
    have h2 : k.succ.rev.val < p := by simp [Fin.rev]; omega
    have hadj := (P.adj ⟨k.succ.rev.val, h2⟩).symm
    have ha : (⟨k.succ.rev.val, h2⟩ : Fin p).castSucc = k.succ.rev := Fin.ext rfl
    have hb : (⟨k.succ.rev.val, h2⟩ : Fin p).succ = k.castSucc.rev := by ext; simp [Fin.rev]; omega
    rw [ha, hb] at hadj; exact hadj

omit [Fintype V] [DecidableEq V] in
private lemma append_pathVec_s3 {G : SimpleGraph V} {p : ℕ} (P : PathVec G p) (a : V)
    (hnot : ∀ k, P.f k ≠ a) (hadj : G.Adj (P.f (Fin.last p)) a) :
    ∃ Q : PathVec G (p + 1), Q.f 0 = P.f 0 ∧ Q.f (Fin.last (p + 1)) = a ∧
      ∀ k, Q.f k = a ∨ ∃ j, Q.f k = P.f j := by
  let Pr := revPathVec_s3 P
  have h0r : Pr.f 0 = P.f (Fin.last p) := congrArg P.f (Fin.ext (by simp [Fin.rev]))
  have hlr : Pr.f (Fin.last p) = P.f 0 := congrArg P.f (Fin.ext (by simp [Fin.rev]))
  obtain ⟨Qr, hQr0, hQrl, hQrm⟩ := prepend_pathVec_s3 Pr a (fun k => hnot k.rev) (h0r.symm ▸ hadj.symm)
  let Q := revPathVec_s3 Qr
  refine ⟨Q, ?_, ?_, fun k => ?_⟩
  · have : Q.f 0 = Qr.f (Fin.last (p + 1)) := congrArg Qr.f (Fin.ext (by simp [Fin.rev]))
    exact this.trans (hQrl.trans hlr)
  · have : Q.f (Fin.last (p + 1)) = Qr.f 0 := congrArg Qr.f (Fin.ext (by simp [Fin.rev]))
    exact this.trans hQr0
  · rcases hQrm k.rev with h1 | ⟨j, h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨j.rev, h2⟩

/-- Rotate a `CycleVec G ℓ` by `k : Fin ℓ` (`i ↦ i + k mod ℓ`). -/
private def rotCycle_s3 {G : SimpleGraph V} {ℓ : ℕ} (C : CycleVec G ℓ) (k : Fin ℓ) : CycleVec G ℓ where
  hm := C.hm
  f i := C.f ⟨(i.val + k.val) % ℓ, Nat.mod_lt _ (by have := C.hm; omega)⟩
  inj := fun i j hij => by
    have hℓ := C.hm
    have hmod : (i.val + k.val) % ℓ = (j.val + k.val) % ℓ := Fin.mk.inj (C.inj hij)
    ext
    have hi := i.isLt; have hj := j.isLt; have hk := k.isLt
    by_cases hia : i.val + k.val < ℓ <;> by_cases hja : j.val + k.val < ℓ
    · rw [Nat.mod_eq_of_lt hia, Nat.mod_eq_of_lt hja] at hmod; omega
    · rw [Nat.mod_eq_of_lt hia, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hja] at hmod; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
  adj := fun i => by
    have hℓ := C.hm
    have h1 := C.adj ⟨(i.val + k.val) % ℓ, Nat.mod_lt _ (by omega)⟩
    have hfin : nextIdx (⟨(i.val + k.val) % ℓ, Nat.mod_lt _ (by omega)⟩ : Fin ℓ) =
        ⟨((nextIdx i).val + k.val) % ℓ, Nat.mod_lt _ (by omega)⟩ := by
      ext; simp only [nextIdx]; rw [Nat.mod_add_mod, Nat.mod_add_mod]; congr 1; omega
    convert h1 using 2; exact hfin.symm

omit [Fintype V] in
private lemma rotCycle_verts_s3 {G : SimpleGraph V} {ℓ : ℕ} (C : CycleVec G ℓ) (k : Fin ℓ) :
    (rotCycle_s3 C k).verts = C.verts := by
  have hℓ := C.hm
  ext v; simp only [CycleVec.verts, Finset.mem_image, Finset.mem_univ, true_and, rotCycle_s3]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨j, rfl⟩
    refine ⟨⟨(j.val + ℓ - k.val) % ℓ, Nat.mod_lt _ (by omega)⟩, ?_⟩
    congr 1; ext; dsimp only
    have hj := j.isLt; have hk := k.isLt
    by_cases hjk : k.val ≤ j.val
    · have h1 : j.val + ℓ - k.val = (j.val - k.val) + ℓ := by omega
      have h2 : (j.val - k.val) % ℓ = j.val - k.val := Nat.mod_eq_of_lt (by omega)
      have h3 : (j.val - k.val) + k.val = j.val := by omega
      rw [h1, Nat.add_mod_right, h2, h3, Nat.mod_eq_of_lt hj]
    · have h1 : (j.val + ℓ - k.val) % ℓ = j.val + ℓ - k.val := Nat.mod_eq_of_lt (by omega)
      have h2 : (j.val + ℓ - k.val) + k.val = j.val + ℓ := by omega
      rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

/-- Reverse a `CycleVec G ℓ` keeping index `0` fixed (`i ↦ (ℓ - i) % ℓ`). -/
private def revCycle_s3 {G : SimpleGraph V} {ℓ : ℕ} (C : CycleVec G ℓ) : CycleVec G ℓ where
  hm := C.hm
  f i := C.f ⟨(ℓ - i.val) % ℓ, Nat.mod_lt _ (by have := C.hm; omega)⟩
  inj := fun i j hij => by
    have hℓ := C.hm
    have hmod : (ℓ - i.val) % ℓ = (ℓ - j.val) % ℓ := Fin.mk.inj (C.inj hij)
    ext; have hi := i.isLt; have hj := j.isLt
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
    · omega
    · rw [hi0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · rw [hj0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
  adj := fun i => by
    have hℓ := C.hm; have hi := i.isLt
    have hprev : nextIdx (⟨(ℓ - (nextIdx i).val) % ℓ, Nat.mod_lt _ (by omega)⟩ : Fin ℓ) =
        ⟨(ℓ - i.val) % ℓ, Nat.mod_lt _ (by omega)⟩ := by
      ext; simp only [nextIdx]
      by_cases hi0 : i.val = 0
      · have h1 : (0 + 1) % ℓ = 1 := Nat.mod_eq_of_lt (by omega)
        have h2 : (ℓ - 1) % ℓ = ℓ - 1 := Nat.mod_eq_of_lt (by omega)
        have h3 : ℓ - 1 + 1 = ℓ := by omega
        rw [hi0, h1, h2, h3, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
      · by_cases hi_last : i.val + 1 = ℓ
        · have h1 : (0 + 1) % ℓ = 1 := Nat.mod_eq_of_lt (by omega)
          have h2 : ℓ - i.val = 1 := by omega
          have h3 : 1 % ℓ = 1 := Nat.mod_eq_of_lt (by omega)
          rw [hi_last, Nat.mod_self, Nat.sub_zero, Nat.mod_self, h1, h2, h3]
        · have h1 : (i.val + 1) % ℓ = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          have h2 : (ℓ - (i.val + 1)) % ℓ = ℓ - (i.val + 1) := Nat.mod_eq_of_lt (by omega)
          have h3 : ℓ - (i.val + 1) + 1 = ℓ - i.val := by omega
          have h4 : (ℓ - i.val) % ℓ = ℓ - i.val := Nat.mod_eq_of_lt (by omega)
          rw [h1, h2, h3, h4]
    have hadj := (C.adj ⟨(ℓ - (nextIdx i).val) % ℓ, Nat.mod_lt _ (by omega)⟩).symm
    exact (congrArg C.f hprev) ▸ hadj

omit [Fintype V] in
private lemma revCycle_verts_s3 {G : SimpleGraph V} {ℓ : ℕ} (C : CycleVec G ℓ) :
    (revCycle_s3 C).verts = C.verts := by
  have hℓ := C.hm
  ext v; simp only [CycleVec.verts, Finset.mem_image, Finset.mem_univ, true_and, revCycle_s3]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨j, rfl⟩
    refine ⟨⟨(ℓ - j.val) % ℓ, Nat.mod_lt _ (by omega)⟩, ?_⟩
    congr 1; ext; dsimp only; have hj := j.isLt
    by_cases hj0 : j.val = 0
    · rw [hj0, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
    · have h1 : (ℓ - j.val) % ℓ = ℓ - j.val := Nat.mod_eq_of_lt (by omega)
      have h2 : ℓ - (ℓ - j.val) = j.val := by omega
      rw [h1, h2, Nat.mod_eq_of_lt hj]

/-- Every vertex `v ∈ C.verts` has `d_R(v) ≤ 2` when `∀ u, deg(u) ≤ 4`. -/
private lemma deg_R_le_two_of_deg_le_4 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hle4 : ∀ v : V, G.degree v ≤ 4) {ℓ : ℕ} (C : CycleVec G ℓ) (i : Fin ℓ) :
    (G.neighborFinset (C.f i) ∩ (Finset.univ \ C.verts)).card ≤ 2 := by
  have hℓ := C.hm
  have hnext : C.f (nextIdx i) ∈ G.neighborFinset (C.f i) ∩ C.verts :=
    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (C.adj i), Finset.mem_image.mpr ⟨nextIdx i, Finset.mem_univ _, rfl⟩⟩
  have hprev_i : ∃ p : Fin ℓ, nextIdx p = i := ⟨⟨(i.val + ℓ - 1) % ℓ, Nat.mod_lt _ (by omega)⟩, by
    ext; simp only [nextIdx]; have hi := i.isLt
    by_cases hi0 : i.val = 0
    · rw [hi0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : ℓ - 1 < ℓ), Nat.sub_add_cancel (by omega), Nat.mod_self]
    · have h1 : i.val + ℓ - 1 = (i.val - 1) + ℓ := by omega
      have h2 : (i.val - 1) % ℓ = i.val - 1 := Nat.mod_eq_of_lt (by omega)
      have h3 : i.val - 1 + 1 = i.val := by omega
      rw [h1, Nat.add_mod_right, h2, h3, Nat.mod_eq_of_lt hi]⟩
  obtain ⟨p, hp⟩ := hprev_i
  have hpi : G.Adj (C.f p) (C.f i) := by rw [← hp]; exact C.adj p
  have hprev : C.f p ∈ G.neighborFinset (C.f i) ∩ C.verts :=
    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hpi.symm, Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩⟩
  have hne : C.f (nextIdx i) ≠ C.f p := fun heq => by
    have hval : (nextIdx i).val = p.val := congrArg Fin.val (C.inj heq)
    have hval2 : (nextIdx p).val = i.val := congrArg Fin.val hp
    simp only [nextIdx] at hval hval2
    have hi := i.isLt; have hp' := p.isLt
    by_cases hi_last : i.val + 1 = ℓ <;> by_cases hp_last : p.val + 1 = ℓ
    · rw [hi_last, Nat.mod_self] at hval; omega
    · rw [hi_last, Nat.mod_self] at hval; rw [Nat.mod_eq_of_lt (by omega : p.val + 1 < ℓ)] at hval2; omega
    · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < ℓ)] at hval; rw [hp_last, Nat.mod_self] at hval2; omega
    · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < ℓ)] at hval; rw [Nat.mod_eq_of_lt (by omega : p.val + 1 < ℓ)] at hval2; omega
  have h2le : 2 ≤ (G.neighborFinset (C.f i) ∩ C.verts).card := by
    calc 2 = ({C.f (nextIdx i), C.f p} : Finset V).card := (Finset.card_pair hne).symm
      _ ≤ (G.neighborFinset (C.f i) ∩ C.verts).card := Finset.card_le_card fun t ht => by
          simp at ht; rcases ht with rfl | rfl; exact hnext; exact hprev
  have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset (C.f i)) C.verts
  rw [G.card_neighborFinset_eq_degree] at hpart
  have hEq : G.neighborFinset (C.f i) ∩ (Finset.univ \ C.verts) = G.neighborFinset (C.f i) \ C.verts := by
    ext x; simp [Finset.mem_inter, Finset.mem_sdiff]
  rw [hEq]; have := hle4 (C.f i); omega

/-- On a longest cycle `C` of length `ℓ ∈ {6, 7}` in a 2-connected graph with at most one vertex `z`
    of degree `< 3`, every component `K` of `G[univ \ C.verts]` has `|K| ≤ 2`. -/
private lemma comp_card_le_two_of_ell_6_7 (G : SimpleGraph V) [DecidableRel G.Adj]
    (h2 : IsTwoConnected G) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    {ℓ : ℕ} (hℓ67 : ℓ = 6 ∨ ℓ = 7) (C : CycleVec G ℓ)
    (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec G ℓ'))
    {x0 : V} (hx0R : x0 ∈ Finset.univ \ C.verts) :
    ((Finset.univ \ C.verts).filter (fun w => ReachIn G (Finset.univ \ C.verts) x0 w)).card ≤ 2 := by
  let R := Finset.univ \ C.verts
  let K := R.filter (fun w => ReachIn G R x0 w)
  have hK_sub : K ⊆ R := Finset.filter_subset _ _
  have hK_conn : ∀ u ∈ K, ∀ v ∈ K, ReachIn G K u v := fun u hu v hv => by
    obtain ⟨w, hw⟩ := rIn_trans_s3 (rIn_symm_s3 (Finset.mem_filter.mp hu).2) (Finset.mem_filter.mp hv).2
    refine ⟨w, fun t ht => Finset.mem_filter.mpr ⟨hw t ht, ?_⟩⟩
    have hreach : ReachIn G R u t := by
      have hsub : ∀ {a b : V} (p : G.Walk a b), (∀ x ∈ p.support, x ∈ R) → ∀ x ∈ p.support, ReachIn G R a x := by
        intro a b p; induction p with
        | nil => intro hp x hx; simp at hx; subst hx; exact rIn_refl_s3 (hp _ (by simp))
        | @cons a c b hac q ih =>
          intro hp x hx
          rcases List.mem_cons.mp hx with rfl | hxq
          · exact rIn_refl_s3 (hp _ (by simp))
          · exact rIn_trans_s3 (rIn_step_s3 (hp _ (by simp)) (hp _ (by simp)) hac)
              (ih (fun y hy => hp y (List.mem_cons_of_mem a hy)) x hxq)
      exact hsub w hw t ht
    exact rIn_trans_s3 (Finset.mem_filter.mp hu).2 hreach
  -- No path of length `≥ 2` in `R` between vertices attaching to distinct cycle indices `i ≠ j`!
  have hno_p2 : ∀ {p : ℕ}, 2 ≤ p → ∀ P : PathVec G p, (∀ k, P.f k ∈ R) →
      ∀ i j : Fin ℓ, i ≠ j → G.Adj (P.f 0) (C.f i) → G.Adj (P.f (Fin.last p)) (C.f j) → False := by
    intro p hp2 P hPR i j hij h0 hlast
    have hd := longest_cycle_path_dist_ge C hmax P (fun k => (Finset.mem_sdiff.mp (hPR k)).2) i j hij h0 hlast
    have hle3 : cycDistU ℓ i.1 j.1 ≤ 3 := by
      unfold cycDistU; rcases hℓ67 with rfl | rfl <;> omega
    omega
  by_contra hK3; push Not at hK3
  obtain ⟨x, hxK, y, hyK, hxy, i, j, hij, hxi, hyj⟩ :=
    exists_two_diff_attach_of_K_ge2 G h2 C hx0R (by omega)
  -- Shortest path from `x` to `y` in `K` must have length 1, so `G.Adj x y`!
  have hxy_adj : G.Adj x y := by
    obtain ⟨p, P, hPK, hP0, hPl⟩ := reachIn_to_pathVec_s3 G K (hK_conn x hxK y hyK)
    rcases (by omega : p = 0 ∨ p = 1 ∨ 2 ≤ p) with rfl | rfl | hp2
    · exact absurd (hP0.symm.trans hPl) hxy
    · rw [← hP0, ← hPl]; exact P.adj 0
    · exact absurd (hno_p2 hp2 P (fun k => hK_sub (hPK k)) i j hij (hP0.symm ▸ hxi) (hPl.symm ▸ hyj)) id
  -- `cycDistU ℓ i.1 j.1 = 3` (since `cycDistU ≥ 3` by `longest_cycle_edge_dist_ge3_s3`, and `≤ 3` since `ℓ ≤ 7`)!
  have hd_ij : cycDistU ℓ i.1 j.1 = 3 := by
    have hge := longest_cycle_edge_dist_ge3_s3 C hmax (Finset.mem_sdiff.mp (hK_sub hxK)).2 (Finset.mem_sdiff.mp (hK_sub hyK)).2 hxy_adj hij hxi hyj
    have hle : cycDistU ℓ i.1 j.1 ≤ 3 := by unfold cycDistU; rcases hℓ67 with rfl | rfl <;> omega
    omega
  -- Helper: any vertex `r ∈ K \ {a, b}` adjacent to `a` (where `a ~ b`, `a ~ c_a`, `b ~ c_b`, `c_a ≠ c_b`)
  -- forces `r = z ∧ G.Adj r (C.f cb)`!
  have hbranch_is_z : ∀ a b : V, ∀ ca cb : Fin ℓ, a ∈ K → b ∈ K → G.Adj a b → ca ≠ cb →
      G.Adj a (C.f ca) → G.Adj b (C.f cb) →
      ∀ r ∈ K, r ≠ a → r ≠ b → G.Adj a r → r = z ∧ G.Adj r (C.f cb) := by
    intro a b ca cb haK hbK hab hcab haca hbcb r hrK hra hrb har
    let Ka := K.erase a
    let Kr := Ka.filter (fun w => ReachIn G Ka r w)
    have hrKa : r ∈ Ka := Finset.mem_erase.mpr ⟨hra, hrK⟩
    have hrKr : r ∈ Kr := Finset.mem_filter.mpr ⟨hrKa, rIn_refl_s3 hrKa⟩
    -- `b ∉ Kr` (else path `a - r - ... - b` has length `≥ 2` in `R` from `a ~ ca` to `b ~ cb`!)
    have hb_notKr : b ∉ Kr := fun hbKr => by
      obtain ⟨p, P, hPKa, hP0, hPl⟩ := reachIn_to_pathVec_s3 G Ka (Finset.mem_filter.mp hbKr).2
      have ha_notP : ∀ k, P.f k ≠ a := fun k => (Finset.mem_erase.mp (hPKa k)).1
      obtain ⟨Q, hQ0, hQl, hQm⟩ := prepend_pathVec_s3 P a ha_notP (hP0.symm ▸ har)
      have hp1 : 1 ≤ p := by
        by_contra h0; have hp0 : p = 0 := by omega
        subst hp0; exact hrb (hP0.symm.trans hPl)
      have hQR : ∀ k, Q.f k ∈ R := fun k => by
        rcases hQm k with h1 | ⟨j, h2'⟩
        · exact h1.symm ▸ hK_sub haK
        · exact h2'.symm ▸ hK_sub (Finset.mem_erase.mp (hPKa j)).2
      exact hno_p2 (by omega) Q hQR ca cb hcab (hQ0.symm ▸ haca) ((hQl.trans hPl).symm ▸ hbcb)
    -- Every `t ∈ Kr` can ONLY attach to `cb` on `C` (since `t ~> r - a - b` has length `≥ 2` to `b ~ cb`)!
    have hKr_only_cb : ∀ t ∈ Kr, ∀ c : Fin ℓ, G.Adj t (C.f c) → c = cb := by
      intro t htKr c htc; by_contra hccb
      obtain ⟨p, P, hPKa, hP0, hPl⟩ := reachIn_to_pathVec_s3 G Ka (rIn_symm_s3 (Finset.mem_filter.mp htKr).2)
      have ha_notP : ∀ k, P.f k ≠ a := fun k => (Finset.mem_erase.mp (hPKa k)).1
      have hb_notP : ∀ k, P.f k ≠ b := fun k hkb => by
        have hprefix : ∀ m : ℕ, (hm : m ≤ p) → ReachIn G Ka t (P.f ⟨m, by omega⟩) := by
          intro m; induction m with
          | zero => intro _; exact hP0.symm ▸ rIn_refl_s3 (Finset.mem_filter.mp htKr).1
          | succ m ih =>
            intro hm
            exact rIn_trans_s3 (ih (by omega)) (rIn_step_s3 (hPKa _) (hPKa _) (P.adj ⟨m, by omega⟩))
        have ht_r : ReachIn G Ka r (P.f k) := rIn_trans_s3 (Finset.mem_filter.mp htKr).2 (hprefix k.val (Nat.le_of_lt_succ k.isLt))
        exact hb_notKr (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hab.ne.symm, hbK⟩, hkb ▸ ht_r⟩)
      obtain ⟨Q1, hQ1_0, hQ1_l, hQ1_m⟩ := append_pathVec_s3 P a ha_notP (hPl.symm ▸ har.symm)
      have hb_notQ1 : ∀ k, Q1.f k ≠ b := fun k hkb => by
        rcases hQ1_m k with h1 | ⟨j, h2'⟩
        · exact hab.ne (h1.symm.trans hkb)
        · exact hb_notP j (h2'.symm.trans hkb)
      obtain ⟨Q2, hQ2_0, hQ2_l, hQ2_m⟩ := append_pathVec_s3 Q1 b hb_notQ1 (hQ1_l.symm ▸ hab)
      have hQ2R : ∀ k, Q2.f k ∈ R := fun k => by
        rcases hQ2_m k with h1 | ⟨j, h2'⟩
        · exact h1.symm ▸ hK_sub hbK
        · rcases hQ1_m j with h3 | ⟨j2, h4⟩
          · exact (h2'.trans h3).symm ▸ hK_sub haK
          · exact (h2'.trans h4).symm ▸ hK_sub (Finset.mem_erase.mp (hPKa j2)).2
      exact hno_p2 (by omega) Q2 hQ2R c cb hccb ((hQ2_0.trans (hQ1_0.trans hP0)).symm ▸ htc) (hQ2_l.symm ▸ hbcb)
    -- Also NO `t ∈ Kr \ {r}` can attach to `cb` (else `t ~> r - a` has length `≥ 2` from `t ~ cb` to `a ~ ca`!)
    have hKr_ne_r_noC : ∀ t ∈ Kr, t ≠ r → ∀ c : Fin ℓ, ¬ G.Adj t (C.f c) := fun t htKr htr c htc => by
      have hc_cb := hKr_only_cb t htKr c htc
      obtain ⟨p, P, hPKa, hP0, hPl⟩ := reachIn_to_pathVec_s3 G Ka (rIn_symm_s3 (Finset.mem_filter.mp htKr).2)
      have hp1 : 1 ≤ p := by
        by_contra h0; have hp0 : p = 0 := by omega
        subst hp0; exact htr (hP0.symm.trans hPl)
      have ha_notP : ∀ k, P.f k ≠ a := fun k => (Finset.mem_erase.mp (hPKa k)).1
      obtain ⟨Q, hQ0, hQl, hQm⟩ := append_pathVec_s3 P a ha_notP (hPl.symm ▸ har.symm)
      have hQR : ∀ k, Q.f k ∈ R := fun k => by
        rcases hQm k with h1 | ⟨j, h2'⟩
        · exact h1.symm ▸ hK_sub haK
        · exact h2'.symm ▸ hK_sub (Finset.mem_erase.mp (hPKa j)).2
      exact hno_p2 (by omega) Q hQR cb ca hcab.symm ((hQ0.trans hP0).symm ▸ (hc_cb ▸ htc)) (hQl.symm ▸ haca)
    -- And NO `t ∈ Kr \ {r}` can attach to `a` (since `r` attaches to `cb` by 2-conn of `G - a`, giving `r ~> t - a` of length `≥ 2`!)
    have hr_cb : G.Adj r (C.f cb) := by
      by_contra hr_no
      exact no_cut_sub_s3 G h2 Kr a r (C.f ca) hrKr hra (fun hm => (Finset.mem_sdiff.mp (hK_sub (Finset.mem_erase.mp (Finset.mem_filter.mp hm).1).2)).2 (Finset.mem_image.mpr ⟨ca, Finset.mem_univ _, rfl⟩))
        (fun h => (Finset.mem_sdiff.mp (hK_sub haK)).2 (h ▸ Finset.mem_image.mpr ⟨ca, Finset.mem_univ _, rfl⟩))
        fun u hu _ v huv hva => by
          by_contra hvKr
          by_cases hvC : v ∈ C.verts
          · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hvC
            by_cases hur : u = r
            · exact hr_no ((hKr_only_cb u hu c huv) ▸ (hur ▸ huv))
            · exact hKr_ne_r_noC u hu hur c huv
          · have hvR : v ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvC⟩
            have hvK : v ∈ K := Finset.mem_filter.mpr ⟨hvR, rIn_trans_s3 (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hu).1).2).2 (rIn_step_s3 (hK_sub (Finset.mem_erase.mp (Finset.mem_filter.mp hu).1).2) hvR huv)⟩
            have hvKa : v ∈ Ka := Finset.mem_erase.mpr ⟨hva, hvK⟩
            exact hvKr (Finset.mem_filter.mpr ⟨hvKa, rIn_trans_s3 (Finset.mem_filter.mp hu).2 (rIn_step_s3 (Finset.mem_filter.mp hu).1 hvKa huv)⟩)
    -- Therefore `Kr = {r}` (if `∃ t ∈ Kr \ {r}`, `r` is a cut-vertex separating `Kr \ {r}` from `C.f ca`!)
    have hKr_eq : Kr = {r} := by
      by_contra hne
      obtain ⟨t, htKr, htr⟩ : ∃ t ∈ Kr, t ≠ r := by
        by_contra hall; push Not at hall
        exact hne (Finset.eq_singleton_iff_unique_mem.mpr ⟨hrKr, hall⟩)
      -- First check `¬ G.Adj u a` for every `u ∈ Kr \ {r}`!
      have hno_a : ∀ u ∈ Kr, u ≠ r → ¬ G.Adj u a := fun u huKr hur hua => by
        obtain ⟨p, P, hPKa, hP0, hPl⟩ := reachIn_to_pathVec_s3 G Ka (Finset.mem_filter.mp huKr).2
        have hp1 : 1 ≤ p := by
          by_contra h0; have hp0 : p = 0 := by omega
          subst hp0; exact hur (hPl.symm.trans hP0)
        have ha_notP : ∀ k, P.f k ≠ a := fun k => (Finset.mem_erase.mp (hPKa k)).1
        obtain ⟨Q, hQ0, hQl, hQm⟩ := append_pathVec_s3 P a ha_notP (hPl.symm ▸ hua)
        have hQR : ∀ k, Q.f k ∈ R := fun k => by
          rcases hQm k with h1 | ⟨j, h2'⟩
          · exact h1.symm ▸ hK_sub haK
          · exact h2'.symm ▸ hK_sub (Finset.mem_erase.mp (hPKa j)).2
        exact hno_p2 (by omega) Q hQR cb ca hcab.symm ((hQ0.trans hP0).symm ▸ hr_cb) (hQl.symm ▸ haca)
      exact no_cut_sub_s3 G h2 (Kr.erase r) r t a (Finset.mem_erase.mpr ⟨htr, htKr⟩) htr
        (fun hm => (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hm).2).1).1 rfl) hra.symm
        fun u hu _ v huv hvr => by
          by_contra hv_er
          have huKr := (Finset.mem_erase.mp hu).2
          have hur := (Finset.mem_erase.mp hu).1
          by_cases hvC : v ∈ C.verts
          · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hvC
            exact hKr_ne_r_noC u huKr hur c huv
          · by_cases hva : v = a
            · exact hno_a u huKr hur (hva ▸ huv)
            · have hvR : v ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvC⟩
              have hvK : v ∈ K := Finset.mem_filter.mpr ⟨hvR, rIn_trans_s3 (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_filter.mp huKr).1).2).2 (rIn_step_s3 (hK_sub (Finset.mem_erase.mp (Finset.mem_filter.mp huKr).1).2) hvR huv)⟩
              have hvKa : v ∈ Ka := Finset.mem_erase.mpr ⟨hva, hvK⟩
              exact hv_er (Finset.mem_erase.mpr ⟨hvr, Finset.mem_filter.mpr ⟨hvKa, rIn_trans_s3 (Finset.mem_filter.mp huKr).2 (rIn_step_s3 (Finset.mem_filter.mp huKr).1 hvKa huv)⟩⟩)
    -- Therefore `N(r) ⊆ {a, C.f cb}`, so `deg(r) ≤ 2`, forcing `r = z`!
    refine ⟨?_, hr_cb⟩
    by_contra hrz
    have hsub : G.neighborFinset r ⊆ {a, C.f cb} := fun v hv => by
      have hrv := (G.mem_neighborFinset r v).mp hv
      by_cases hvC : v ∈ C.verts
      · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hvC
        rw [hKr_only_cb r hrKr c hrv]; simp
      · by_cases hva : v = a
        · simp [hva]
        · have hvR : v ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvC⟩
          have hvK : v ∈ K := Finset.mem_filter.mpr ⟨hvR, rIn_trans_s3 (Finset.mem_filter.mp hrK).2 (rIn_step_s3 (hK_sub hrK) hvR hrv)⟩
          have hvKr : v ∈ Kr := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hva, hvK⟩, rIn_step_s3 hrKa (Finset.mem_erase.mpr ⟨hva, hvK⟩) hrv⟩
          rw [hKr_eq, Finset.mem_singleton] at hvKr
          exact absurd (hvKr ▸ hrv) (G.loopless.irrefl r)
    have hle2 : G.degree r ≤ 2 := by
      rw [← G.card_neighborFinset_eq_degree]
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
    have := hrest r hrz; omega
  -- Symmetric closer: given `a ~ b` in `K`, `a ~ ca`, `b ~ cb`, `ca ≠ cb`, `r ∈ K \ {a, b}` with `a ~ r`, derive `False`!
  have hclose_branch : ∀ a b : V, ∀ ca cb : Fin ℓ, a ∈ K → b ∈ K → G.Adj a b → ca ≠ cb →
      G.Adj a (C.f ca) → G.Adj b (C.f cb) → cycDistU ℓ ca.1 cb.1 = 3 →
      ∀ r ∈ K, r ≠ a → r ≠ b → G.Adj a r → False := by
    intro a b ca cb haK hbK hab hcab haca hbcb hd_ab r hrK hra hrb har
    obtain ⟨hrz, hrcb⟩ := hbranch_is_z a b ca cb haK hbK hab hcab haca hbcb r hrK hra hrb har
    have hb_only_cb : ∀ c : Fin ℓ, G.Adj b (C.f c) → c = cb := by
      intro c hbc; by_contra hccb
      by_cases hcca : c = ca
      · -- `r - a - b` is a `P_3` from `r ~ cb` to `b ~ ca`!
        let P3 : PathVec G 2 := {
          f := ![r, a, b]
          inj := fun u v h => by fin_cases u <;> fin_cases v <;> simp [hra, hrb, hab.ne, hra.symm, hrb.symm, hab.ne.symm] at h ⊢
          adj := fun k => by fin_cases k; exact har.symm; exact hab
        }
        exact hno_p2 le_rfl P3 (fun k => by fin_cases k; exact hK_sub hrK; exact hK_sub haK; exact hK_sub hbK)
          cb ca hcab.symm hrcb (hcca ▸ hbc)
      · have hd1 : 2 ≤ cycDistU ℓ c.1 cb.1 := longest_cycle_same_out_dist_ge2 C hmax (Finset.mem_sdiff.mp (hK_sub hbK)).2 hccb hbc hbcb
        have hd2 : 3 ≤ cycDistU ℓ c.1 ca.1 := longest_cycle_edge_dist_ge3_s3 C hmax (Finset.mem_sdiff.mp (hK_sub hbK)).2 (Finset.mem_sdiff.mp (hK_sub haK)).2 hab.symm hcca hbc haca
        unfold cycDistU at hd_ab hd1 hd2
        rcases hℓ67 with rfl | rfl <;> omega
    have hbz : b ≠ z := fun h => hrb (hrz.trans h.symm)
    have hdeg_b := hrest b hbz
    have hex_r' : ∃ r' ∈ K, r' ≠ a ∧ r' ≠ b ∧ G.Adj b r' := by
      by_contra hnone; push Not at hnone
      have hsub : G.neighborFinset b ⊆ {a, C.f cb} := fun v hv => by
        have hbv := (G.mem_neighborFinset b v).mp hv
        by_cases hvC : v ∈ C.verts
        · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hvC
          rw [hb_only_cb c hbv]; simp
        · by_cases hva : v = a
          · simp [hva]
          · have hvR : v ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvC⟩
            have hvK : v ∈ K := Finset.mem_filter.mpr ⟨hvR, rIn_trans_s3 (Finset.mem_filter.mp hbK).2 (rIn_step_s3 (hK_sub hbK) hvR hbv)⟩
            exact absurd hbv (hnone v hvK hva hbv.ne.symm)
      have hle2 : G.degree b ≤ 2 := by rw [← G.card_neighborFinset_eq_degree]; exact (Finset.card_le_card hsub).trans Finset.card_le_two
      omega
    obtain ⟨r', hr'K, hr'a, hr'b, hbr'⟩ := hex_r'
    have hr'z : r' = z := (hbranch_is_z b a cb ca hbK haK hab.symm hcab.symm hbcb haca r' hr'K hr'b hr'a hbr').1
    let P3 : PathVec G 2 := {
      f := ![a, r, b]
      inj := fun u v h => by fin_cases u <;> fin_cases v <;> simp [hra, hrb, hab.ne, hra.symm, hrb.symm, hab.ne.symm] at h ⊢
      adj := fun k => by fin_cases k; exact har; exact (hr'z.trans hrz.symm) ▸ hbr'.symm
    }
    exact hno_p2 le_rfl P3 (fun k => by fin_cases k; exact hK_sub haK; exact hK_sub hrK; exact hK_sub hbK) ca cb hcab haca hbcb
  -- Since `|K| ≥ 3` and `K` is connected, pick `r ∈ K \ {x, y}` adjacent to `x` or `y`!
  have hex_r : ∃ r ∈ K, r ≠ x ∧ r ≠ y ∧ (G.Adj x r ∨ G.Adj y r) := by
    obtain ⟨t, ht⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hyK⟩), Finset.card_erase_of_mem hxK]; omega : 0 < ((K.erase x).erase y).card)
    have hty : t ≠ y := (Finset.mem_erase.mp ht).1
    have htx : t ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
    have htK : t ∈ K := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).2
    obtain ⟨p, P, hPK, hP0, hPl⟩ := reachIn_to_pathVec_s3 G K (hK_conn x hxK t htK)
    have hex_step : ∃ m : Fin p, (P.f m.castSucc = x ∨ P.f m.castSucc = y) ∧ P.f m.succ ≠ x ∧ P.f m.succ ≠ y := by
      by_contra hnone; push Not at hnone
      have hall : ∀ m : ℕ, (hm : m ≤ p) → P.f ⟨m, by omega⟩ = x ∨ P.f ⟨m, by omega⟩ = y := fun m => by
        induction m with
        | zero => intro _; left; exact hP0
        | succ m ih =>
          intro hm
          have hprev := ih (by omega)
          have hstep := hnone ⟨m, by omega⟩ hprev
          by_cases hx' : P.f ⟨m + 1, by omega⟩ = x
          · exact Or.inl hx'
          · exact Or.inr (hstep hx')
      rcases hall p le_rfl with h1 | h2'
      · exact htx (hPl.symm.trans h1)
      · exact hty (hPl.symm.trans h2')
    obtain ⟨m, hmxy, hnx, hny⟩ := hex_step
    refine ⟨P.f m.succ, hPK _, hnx, hny, ?_⟩
    rcases hmxy with h1 | h2'
    · exact Or.inl (h1 ▸ P.adj m)
    · exact Or.inr (h2' ▸ P.adj m)
  obtain ⟨r, hrK, hrx, hry, hxr | hyr⟩ := hex_r
  · exact hclose_branch x y i j hxK hyK hxy_adj hij hxi hyj hd_ij r hrK hrx hry hxr
  · have hd_ji : cycDistU ℓ j.1 i.1 = 3 := by unfold cycDistU at hd_ij ⊢; rcases hℓ67 with rfl | rfl <;> omega
    exact hclose_branch y x j i hyK hxK hxy_adj.symm hij.symm hyj hxi hd_ji r hrK hry hrx hyr

/-- At `n = 11`, a longest cycle cannot have length `6`. -/
private lemma n11_longest_not_6 (G : SimpleGraph V) [DecidableRel G.Adj]
    (h2 : IsTwoConnected G) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hle4 : ∀ v : V, G.degree v ≤ 4) (hn11 : Fintype.card V = 11)
    (C : CycleVec G 6) (hmax : ∀ ℓ', 6 < ℓ' → IsEmpty (CycleVec G ℓ')) : False := by
  let R := Finset.univ \ C.verts
  have hR5 : R.card = 5 := by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hn11, C.card_verts]
  -- Helper: any vertex `v ∈ R` with `v ≠ z` and NO neighbor in `R` attaches to `{0, 2, 4}` or `{1, 3, 5}` on ANY `6`-cycle `C'` with `C'.verts = C.verts`!
  have hiso_att : ∀ (C' : CycleVec G 6), C'.verts = C.verts → ∀ v ∈ R, v ≠ z → (∀ u ∈ R, ¬ G.Adj v u) →
      (G.Adj v (C'.f 0) ∧ G.Adj v (C'.f 2) ∧ G.Adj v (C'.f 4)) ∨
      (G.Adj v (C'.f 1) ∧ G.Adj v (C'.f 3) ∧ G.Adj v (C'.f 5)) := by
    intro C' hCv v hvR hvz hnoR
    have hv_notC : v ∉ C'.verts := hCv ▸ (Finset.mem_sdiff.mp hvR).2
    let A := Finset.univ.filter (fun i : Fin 6 => G.Adj v (C'.f i))
    have hA_card : 3 ≤ A.card := by
      have hsub : G.neighborFinset v ⊆ A.image C'.f := fun w hw => by
        have hvw := (G.mem_neighborFinset v w).mp hw
        have hwC : w ∈ C'.verts := by
          by_contra hnc; exact hnoR w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hCv ▸ hnc⟩) hvw
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hwC
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvw⟩, rfl⟩
      have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
      rw [G.card_neighborFinset_eq_degree] at h1; have := hrest v hvz; omega
    have hind : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 2 ≤ cycDistU 6 i.1 j.1 := fun i hi j hj hij =>
      longest_cycle_same_out_dist_ge2 C' hmax hv_notC hij (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    -- On `Fin 6`, an independent set of size `≥ 3` is `{0, 2, 4}` or `{1, 3, 5}`!
    by_cases h0 : (0 : Fin 6) ∈ A
    · left
      have h1 : (1 : Fin 6) ∉ A := fun h => by have := hind 0 h0 1 h (by decide); unfold cycDistU at this; omega
      have h5 : (5 : Fin 6) ∉ A := fun h => by have := hind 0 h0 5 h (by decide); unfold cycDistU at this; omega
      have h3 : (3 : Fin 6) ∉ A := fun h => by
        have h2' : (2 : Fin 6) ∉ A := fun hm => by have := hind 2 hm 3 h (by decide); unfold cycDistU at this; omega
        have h4 : (4 : Fin 6) ∉ A := fun hm => by have := hind 3 h 4 hm (by decide); unfold cycDistU at this; omega
        have hsub : A ⊆ {0, 3} := fun i hi => by fin_cases i <;> simp_all
        have := Finset.card_le_card hsub; have := Finset.card_le_two (a := (0 : Fin 6)) (b := 3); omega
      have hsub : A ⊆ {0, 2, 4} := fun i hi => by fin_cases i <;> simp_all
      have hEq : A = {0, 2, 4} := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_insert_of_notMem (by decide), Finset.card_pair (by decide)]; omega)
      exact ⟨(Finset.mem_filter.mp (show (0 : Fin 6) ∈ A by rw [hEq]; simp)).2, (Finset.mem_filter.mp (show (2 : Fin 6) ∈ A by rw [hEq]; simp)).2, (Finset.mem_filter.mp (show (4 : Fin 6) ∈ A by rw [hEq]; simp)).2⟩
    · right
      have h2' : (2 : Fin 6) ∉ A := fun h => by
        have h1 : (1 : Fin 6) ∉ A := fun hm => by have := hind 1 hm 2 h (by decide); unfold cycDistU at this; omega
        have h3 : (3 : Fin 6) ∉ A := fun hm => by have := hind 2 h 3 hm (by decide); unfold cycDistU at this; omega
        have hsub : A ⊆ {2, 4, 5} := fun i hi => by fin_cases i <;> simp_all
        have h45 : ¬ ((4 : Fin 6) ∈ A ∧ (5 : Fin 6) ∈ A) := fun ⟨h4, h5⟩ => by have := hind 4 h4 5 h5 (by decide); unfold cycDistU at this; omega
        by_cases h4 : (4 : Fin 6) ∈ A
        · have hsub2 : A ⊆ {2, 4} := fun i hi => by have := hsub hi; simp at this; rcases this with rfl | rfl | rfl; simp; simp; exact absurd ⟨h4, hi⟩ h45
          have := (Finset.card_le_card hsub2).trans Finset.card_le_two; omega
        · have hsub2 : A ⊆ {2, 5} := fun i hi => by have := hsub hi; simp at this; rcases this with rfl | rfl | rfl; simp; exact absurd hi h4; simp
          have := (Finset.card_le_card hsub2).trans Finset.card_le_two; omega
      have h4 : (4 : Fin 6) ∉ A := fun h => by
        have h3 : (3 : Fin 6) ∉ A := fun hm => by have := hind 3 hm 4 h (by decide); unfold cycDistU at this; omega
        have h5 : (5 : Fin 6) ∉ A := fun hm => by have := hind 4 h 5 hm (by decide); unfold cycDistU at this; omega
        have hsub : A ⊆ {1, 4} := fun i hi => by fin_cases i <;> simp_all
        have := (Finset.card_le_card hsub).trans Finset.card_le_two; omega
      have hsub : A ⊆ {1, 3, 5} := fun i hi => by fin_cases i <;> simp_all
      have hEq : A = {1, 3, 5} := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_insert_of_notMem (by decide), Finset.card_pair (by decide)]; omega)
      exact ⟨(Finset.mem_filter.mp (show (1 : Fin 6) ∈ A by rw [hEq]; simp)).2, (Finset.mem_filter.mp (show (3 : Fin 6) ∈ A by rw [hEq]; simp)).2, (Finset.mem_filter.mp (show (5 : Fin 6) ∈ A by rw [hEq]; simp)).2⟩
  -- Helper: any edge `u ~ w` in `R` has `|K| = 2`, `A(u) ∪ A(w) = {i, i+3}` with `u ~ i, w ~ i+3`!
  have hedge_opp : ∀ u ∈ R, ∀ w ∈ R, G.Adj u w →
      ∃ i : Fin 6, G.Adj u (C.f i) ∧ G.Adj w (C.f ⟨(i.val + 3) % 6, Nat.mod_lt _ (by omega)⟩) ∧
        (∀ x ∈ R, x ≠ u → x ≠ w → ¬ G.Adj u x ∧ ¬ G.Adj w x) := by
    intro u huR w hwR huw
    let K := R.filter (fun t => ReachIn G R u t)
    have huK : u ∈ K := Finset.mem_filter.mpr ⟨huR, rIn_refl_s3 huR⟩
    have hwK : w ∈ K := Finset.mem_filter.mpr ⟨hwR, rIn_step_s3 huR hwR huw⟩
    have hK_le2 := comp_card_le_two_of_ell_6_7 G h2 z hrest (Or.inl rfl) C hmax huR
    have hK_eq : K = {u, w} := (Finset.eq_of_subset_of_card_le
      (fun t ht => by simp at ht; rcases ht with rfl | rfl; exact huK; exact hwK)
      (by rw [Finset.card_pair huw.ne]; exact hK_le2)).symm
    have hno_ext : ∀ x ∈ R, x ≠ u → x ≠ w → ¬ G.Adj u x ∧ ¬ G.Adj w x := fun x hxR hxu hxw => by
      refine ⟨fun hux => ?_, fun hwx => ?_⟩
      · have hxK : x ∈ K := Finset.mem_filter.mpr ⟨hxR, rIn_step_s3 huR hxR hux⟩
        rw [hK_eq] at hxK; simp [hxu, hxw] at hxK
      · have hxK : x ∈ K := Finset.mem_filter.mpr ⟨hxR, rIn_trans_s3 (rIn_step_s3 huR hwR huw) (rIn_step_s3 hwR hxR hwx)⟩
        rw [hK_eq] at hxK; simp [hxu, hxw] at hxK
    have hK_conn : ∀ a ∈ K, ∀ b ∈ K, ReachIn G K a b := fun a ha b hb => by
      rw [hK_eq] at ha hb; simp at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact rIn_refl_s3 huK
      · exact rIn_step_s3 huK hwK huw
      · exact rIn_step_s3 hwK huK huw.symm
      · exact rIn_refl_s3 hwK
    obtain ⟨a, haK, b, hbK, hab, ia, ib, hiab, haia, hbib⟩ :=
      exists_two_diff_attach_of_K_ge2 G h2 C huR (show 2 ≤ K.card by rw [hK_eq, Finset.card_pair huw.ne])
    have hd3 : cycDistU 6 ia.1 ib.1 = 3 := by
      have hge := longest_cycle_edge_dist_ge3_s3 C hmax (Finset.mem_sdiff.mp (Finset.filter_subset _ _ haK)).2
        (Finset.mem_sdiff.mp (Finset.filter_subset _ _ hbK)).2
        (by change a ∈ K at haK; change b ∈ K at hbK; rw [hK_eq] at haK hbK; simp at haK hbK; rcases haK with rfl | rfl <;> rcases hbK with rfl | rfl <;> first | exact absurd rfl hab | exact huw | exact huw.symm)
        hiab haia hbib
      unfold cycDistU at hge ⊢; omega
    have hib_eq : ib = ⟨(ia.val + 3) % 6, Nat.mod_lt _ (by omega)⟩ := by
      fin_cases ia <;> fin_cases ib <;> simp [cycDistU] at hd3 ⊢
    change a ∈ K at haK; change b ∈ K at hbK; rw [hK_eq] at haK hbK; simp at haK hbK
    rcases haK with rfl | rfl <;> rcases hbK with rfl | rfl
    · exact absurd rfl hab
    · exact ⟨ia, haia, hib_eq ▸ hbib, hno_ext⟩
    · refine ⟨ib, hbib, ?_, hno_ext⟩
      have hia_eq : ia = ⟨(ib.val + 3) % 6, Nat.mod_lt _ (by omega)⟩ := by ext; rw [hib_eq]; dsimp only; omega
      exact hia_eq ▸ haia
    · exact absurd rfl hab
  by_cases hedge : ∃ u ∈ R, ∃ w ∈ R, G.Adj u w
  · obtain ⟨x, hxR, y, hyR, hxy⟩ := hedge
    obtain ⟨ix, hxix, hyix, hno_xy⟩ := hedge_opp x hxR y hyR hxy
    let C' := rotCycle_s3 C ix
    have hCv : C'.verts = C.verts := rotCycle_verts_s3 C ix
    have hx0 : G.Adj x (C'.f 0) := by dsimp only [C', rotCycle_s3]; convert hxix using 2; ext; simp [Nat.mod_eq_of_lt ix.isLt]
    have hy3 : G.Adj y (C'.f 3) := by dsimp only [C', rotCycle_s3]; convert hyix using 2; ext; simp [Nat.add_comm]
    have hC'adj : ∀ k : Fin 6, G.Adj (C'.f k) (C'.f (nextIdx k)) := C'.adj
    have hx_notC : ∀ k : Fin 6, x ≠ C'.f k := fun k h => (Finset.mem_sdiff.mp hxR).2 (hCv ▸ h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
    have hCx : ∀ k : Fin 6, C'.f k ≠ x := fun k => (hx_notC k).symm
    have hy_notC : ∀ k : Fin 6, y ≠ C'.f k := fun k h => (Finset.mem_sdiff.mp hyR).2 (hCv ▸ h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
    have hCy : ∀ k : Fin 6, C'.f k ≠ y := fun k => (hy_notC k).symm
    let R3 := (R.erase x).erase y
    have hR3_3 : R3.card = 3 := by rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.ne.symm, hyR⟩), Finset.card_erase_of_mem hxR, hR5]
    by_cases hedge2 : ∃ u ∈ R3, ∃ w ∈ R3, G.Adj u w
    · obtain ⟨u, huR3, w, hwR3, huw⟩ := hedge2
      have huR : u ∈ R := (Finset.mem_erase.mp (Finset.mem_erase.mp huR3).2).2
      have hwR : w ∈ R := (Finset.mem_erase.mp (Finset.mem_erase.mp hwR3).2).2
      have hux : u ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp huR3).2).1
      have huy : u ≠ y := (Finset.mem_erase.mp huR3).1
      have hwx : w ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hwR3).2).1
      have hwy : w ≠ y := (Finset.mem_erase.mp hwR3).1
      obtain ⟨iu_orig, hu_orig, hw_orig, hno_uw⟩ := hedge_opp u huR w hwR huw
      -- Shift `iu_orig` into `C'` coordinates!
      obtain ⟨j, hj_eq⟩ : ∃ j : Fin 6, j = ⟨(iu_orig.val + 6 - ix.val) % 6, Nat.mod_lt _ (by omega)⟩ := ⟨_, rfl⟩
      have huj : G.Adj u (C'.f j) := by
        dsimp only [C', rotCycle_s3]; convert hu_orig using 2; ext; rw [hj_eq]; dsimp only; omega
      have hwj3 : G.Adj w (C'.f ⟨(j.val + 3) % 6, Nat.mod_lt _ (by omega)⟩) := by
        dsimp only [C', rotCycle_s3]; convert hw_orig using 2; ext; rw [hj_eq]; dsimp only; omega
      have hu_notC : ∀ k : Fin 6, u ≠ C'.f k := fun k h => (Finset.mem_sdiff.mp huR).2 (hCv ▸ h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
      have hCu : ∀ k : Fin 6, C'.f k ≠ u := fun k => (hu_notC k).symm
      have hw_notC : ∀ k : Fin 6, w ≠ C'.f k := fun k h => (Finset.mem_sdiff.mp hwR).2 (hCv ▸ h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
      have hCw : ∀ k : Fin 6, C'.f k ≠ w := fun k => (hw_notC k).symm
      -- fast cycle refutation via `no_cycle_chain_s3`
      fin_cases j
      · -- `j = 0`: `{x, y}` and `{u, w}` BOTH only attach to `{0, 3}` on `C'`!
        -- At least 3 of `{x, y, u, w}` are `≠ z`, so `d_R(C'.f 0) + d_R(C'.f 3) ≥ 2 + 2 + 2 + 1 = 7 > 4`!
        have honly03 : ∀ v ∈ ({x, y, u, w} : Finset V), ∀ c : Fin 6, G.Adj v (C'.f c) → c = 0 ∨ c = 3 := by
          intro v hv c hvc; simp at hv
          rcases hv with rfl | rfl | rfl | rfl
          · by_contra h03; push Not at h03
            have := longest_cycle_edge_dist_ge3_s3 C' hmax (hCv ▸ (Finset.mem_sdiff.mp hxR).2) (hCv ▸ (Finset.mem_sdiff.mp hyR).2) hxy h03.2 hvc hy3
            unfold cycDistU at this; fin_cases c <;> simp at this h03 <;> omega
          · by_contra h03; push Not at h03
            have := longest_cycle_edge_dist_ge3_s3 C' hmax (hCv ▸ (Finset.mem_sdiff.mp hyR).2) (hCv ▸ (Finset.mem_sdiff.mp hxR).2) hxy.symm h03.1 hvc hx0
            unfold cycDistU at this; fin_cases c <;> simp at this h03 <;> omega
          · by_contra h03; push Not at h03
            have hw3 : G.Adj w (C'.f 3) := hwj3
            have := longest_cycle_edge_dist_ge3_s3 C' hmax (hCv ▸ (Finset.mem_sdiff.mp huR).2) (hCv ▸ (Finset.mem_sdiff.mp hwR).2) huw h03.2 hvc hw3
            unfold cycDistU at this; fin_cases c <;> simp at this h03 <;> omega
          · by_contra h03; push Not at h03
            have := longest_cycle_edge_dist_ge3_s3 C' hmax (hCv ▸ (Finset.mem_sdiff.mp hwR).2) (hCv ▸ (Finset.mem_sdiff.mp huR).2) huw.symm h03.1 hvc huj
            unfold cycDistU at this; fin_cases c <;> simp at this h03 <;> omega
        have hdeg_ge : ∀ v ∈ ({x, y, u, w} : Finset V), v ≠ z → G.Adj v (C'.f 0) ∧ G.Adj v (C'.f 3) := by
          intro v hv hvz
          have hvR : v ∈ R := by simp at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption
          have hsub : G.neighborFinset v \ R ⊆ {C'.f 0, C'.f 3} := fun t ht => by
            have hvt := (G.mem_neighborFinset v t).mp (Finset.mem_sdiff.mp ht).1
            have htC : t ∈ C'.verts := by rw [hCv]; by_contra hnc; exact (Finset.mem_sdiff.mp ht).2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, hnc⟩)
            obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp htC
            rcases honly03 v hv c hvt with rfl | rfl <;> simp
          have hR_le1 : (G.neighborFinset v ∩ R).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
            have hva := (G.mem_neighborFinset v a).mp (Finset.mem_inter.mp ha).1
            have hvb := (G.mem_neighborFinset v b).mp (Finset.mem_inter.mp hb).1
            have haR := (Finset.mem_inter.mp ha).2; have hbR := (Finset.mem_inter.mp hb).2
            simp at hv; rcases hv with rfl | rfl | rfl | rfl
            · have ha' : a = y := by by_contra h; exact (hno_xy a haR hva.ne.symm h).1 hva
              have hb' : b = y := by by_contra h; exact (hno_xy b hbR hvb.ne.symm h).1 hvb
              rw [ha', hb']
            · have ha' : a = x := by by_contra h; exact (hno_xy a haR h hva.ne.symm).2 hva
              have hb' : b = x := by by_contra h; exact (hno_xy b hbR h hvb.ne.symm).2 hvb
              rw [ha', hb']
            · have ha' : a = w := by by_contra h; exact (hno_uw a haR hva.ne.symm h).1 hva
              have hb' : b = w := by by_contra h; exact (hno_uw b hbR hvb.ne.symm h).1 hvb
              rw [ha', hb']
            · have ha' : a = u := by by_contra h; exact (hno_uw a haR h hva.ne.symm).2 hva
              have hb' : b = u := by by_contra h; exact (hno_uw b hbR h hvb.ne.symm).2 hvb
              rw [ha', hb']
          have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset v) R
          rw [G.card_neighborFinset_eq_degree] at hpart
          have h3 := hrest v hvz
          have hEq : G.neighborFinset v \ R = {C'.f 0, C'.f 3} :=
            Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair (fun h => by have := congrArg Fin.val (C'.inj h); omega)]; omega)
          exact ⟨(G.mem_neighborFinset v (C'.f 0)).mp (Finset.mem_sdiff.mp (by rw [hEq]; simp)).1,
                 (G.mem_neighborFinset v (C'.f 3)).mp (Finset.mem_sdiff.mp (by rw [hEq]; simp)).1⟩
        let Q : Finset V := ({x, y, u, w} : Finset V).erase z
        have hQ3 : 3 ≤ Q.card := by
          have h4 : ({x, y, u, w} : Finset V).card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [hxy.ne, hux.symm, hwx.symm]),
                Finset.card_insert_of_notMem (by simp [huy.symm, hwy.symm]), Finset.card_pair huw.ne]
          have hpr := Finset.pred_card_le_card_erase (s := ({x, y, u, w} : Finset V)) (a := z); change 3 ≤ (({x, y, u, w} : Finset V).erase z).card; omega
        have hsub0 : Q ⊆ G.neighborFinset (C'.f 0) ∩ (Finset.univ \ C'.verts) := fun v hv => by
          have hv4 := (Finset.mem_erase.mp hv).2; have hvz := (Finset.mem_erase.mp hv).1
          refine Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (hdeg_ge v hv4 hvz).1.symm, ?_⟩
          rw [hCv]; simp at hv4; rcases hv4 with rfl | rfl | rfl | rfl <;> assumption
        have hle2 := deg_R_le_two_of_deg_le_4 G hle4 C' 0
        have := Finset.card_le_card hsub0; omega
      · -- `j = 1`: 10-cycle `[C'.f 0, x, y, C'.f 3, C'.f 2, C'.f 1, u, w, C'.f 4, C'.f 5]`!
        exact no_cycle_chain_s3 G hmax (m := 10) (by omega) (by omega) [C'.f 0, x, y, C'.f 3, C'.f 2, C'.f 1, u, w, C'.f 4, C'.f 5] rfl
          (by simp [hx_notC, hy_notC, hu_notC, hw_notC, hCx, hCy, hCu, hCw, C'.inj.eq_iff, hxy.ne, hux.symm, hwx.symm, huy.symm, hwy.symm, huw.ne])
          (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨hx0.symm, hxy, hy3, (hC'adj 2).symm, (hC'adj 1).symm, huj.symm, huw, hwj3, hC'adj 4⟩)
          (hC'adj 5)
      · -- `j = 2`: 10-cycle `[C'.f 0, x, y, C'.f 3, C'.f 4, C'.f 5, w, u, C'.f 2, C'.f 1]`!
        exact no_cycle_chain_s3 G hmax (m := 10) (by omega) (by omega) [C'.f 0, x, y, C'.f 3, C'.f 4, C'.f 5, w, u, C'.f 2, C'.f 1] rfl
          (by simp [hx_notC, hy_notC, hu_notC, hw_notC, hCx, hCy, hCu, hCw, C'.inj.eq_iff, hxy.ne, hux.symm, hwx.symm, huy.symm, hwy.symm, huw.ne.symm])
          (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨hx0.symm, hxy, hy3, hC'adj 3, hC'adj 4, hwj3.symm, huw.symm, huj, (hC'adj 1).symm⟩)
          (hC'adj 0).symm
      · -- `j = 3`: symmetric to `j = 0` (`u ~ 3, w ~ 0`)!
        have honly03 : ∀ v ∈ ({x, y, u, w} : Finset V), ∀ c : Fin 6, G.Adj v (C'.f c) → c = 0 ∨ c = 3 := by
          intro v hv c hvc; simp at hv
          rcases hv with rfl | rfl | rfl | rfl
          · by_contra h03; push Not at h03
            have := longest_cycle_edge_dist_ge3_s3 C' hmax (hCv ▸ (Finset.mem_sdiff.mp hxR).2) (hCv ▸ (Finset.mem_sdiff.mp hyR).2) hxy h03.2 hvc hy3
            unfold cycDistU at this; fin_cases c <;> simp at this h03 <;> omega
          · by_contra h03; push Not at h03
            have := longest_cycle_edge_dist_ge3_s3 C' hmax (hCv ▸ (Finset.mem_sdiff.mp hyR).2) (hCv ▸ (Finset.mem_sdiff.mp hxR).2) hxy.symm h03.1 hvc hx0
            unfold cycDistU at this; fin_cases c <;> simp at this h03 <;> omega
          · by_contra h03; push Not at h03
            have hw0 : G.Adj w (C'.f 0) := hwj3
            have := longest_cycle_edge_dist_ge3_s3 C' hmax (hCv ▸ (Finset.mem_sdiff.mp huR).2) (hCv ▸ (Finset.mem_sdiff.mp hwR).2) huw h03.1 hvc hw0
            unfold cycDistU at this; fin_cases c <;> simp at this h03 <;> omega
          · by_contra h03; push Not at h03
            have := longest_cycle_edge_dist_ge3_s3 C' hmax (hCv ▸ (Finset.mem_sdiff.mp hwR).2) (hCv ▸ (Finset.mem_sdiff.mp huR).2) huw.symm h03.2 hvc huj
            unfold cycDistU at this; fin_cases c <;> simp at this h03 <;> omega
        have hdeg_ge : ∀ v ∈ ({x, y, u, w} : Finset V), v ≠ z → G.Adj v (C'.f 0) ∧ G.Adj v (C'.f 3) := by
          intro v hv hvz
          have hvR : v ∈ R := by simp at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption
          have hsub : G.neighborFinset v \ R ⊆ {C'.f 0, C'.f 3} := fun t ht => by
            have hvt := (G.mem_neighborFinset v t).mp (Finset.mem_sdiff.mp ht).1
            have htC : t ∈ C'.verts := by rw [hCv]; by_contra hnc; exact (Finset.mem_sdiff.mp ht).2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, hnc⟩)
            obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp htC
            rcases honly03 v hv c hvt with rfl | rfl <;> simp
          have hR_le1 : (G.neighborFinset v ∩ R).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
            have hva := (G.mem_neighborFinset v a).mp (Finset.mem_inter.mp ha).1
            have hvb := (G.mem_neighborFinset v b).mp (Finset.mem_inter.mp hb).1
            have haR := (Finset.mem_inter.mp ha).2; have hbR := (Finset.mem_inter.mp hb).2
            simp at hv; rcases hv with rfl | rfl | rfl | rfl
            · have ha' : a = y := by by_contra h; exact (hno_xy a haR hva.ne.symm h).1 hva
              have hb' : b = y := by by_contra h; exact (hno_xy b hbR hvb.ne.symm h).1 hvb
              rw [ha', hb']
            · have ha' : a = x := by by_contra h; exact (hno_xy a haR h hva.ne.symm).2 hva
              have hb' : b = x := by by_contra h; exact (hno_xy b hbR h hvb.ne.symm).2 hvb
              rw [ha', hb']
            · have ha' : a = w := by by_contra h; exact (hno_uw a haR hva.ne.symm h).1 hva
              have hb' : b = w := by by_contra h; exact (hno_uw b hbR hvb.ne.symm h).1 hvb
              rw [ha', hb']
            · have ha' : a = u := by by_contra h; exact (hno_uw a haR h hva.ne.symm).2 hva
              have hb' : b = u := by by_contra h; exact (hno_uw b hbR h hvb.ne.symm).2 hvb
              rw [ha', hb']
          have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset v) R
          rw [G.card_neighborFinset_eq_degree] at hpart
          have h3 := hrest v hvz
          have hEq : G.neighborFinset v \ R = {C'.f 0, C'.f 3} :=
            Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair (fun h => by have := congrArg Fin.val (C'.inj h); omega)]; omega)
          exact ⟨(G.mem_neighborFinset v (C'.f 0)).mp (Finset.mem_sdiff.mp (by rw [hEq]; simp)).1,
                 (G.mem_neighborFinset v (C'.f 3)).mp (Finset.mem_sdiff.mp (by rw [hEq]; simp)).1⟩
        let Q : Finset V := ({x, y, u, w} : Finset V).erase z
        have hQ3 : 3 ≤ Q.card := by
          have h4 : ({x, y, u, w} : Finset V).card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [hxy.ne, hux.symm, hwx.symm]),
                Finset.card_insert_of_notMem (by simp [huy.symm, hwy.symm]), Finset.card_pair huw.ne]
          have hpr := Finset.pred_card_le_card_erase (s := ({x, y, u, w} : Finset V)) (a := z); change 3 ≤ (({x, y, u, w} : Finset V).erase z).card; omega
        have hsub0 : Q ⊆ G.neighborFinset (C'.f 0) ∩ (Finset.univ \ C'.verts) := fun v hv => by
          have hv4 := (Finset.mem_erase.mp hv).2; have hvz := (Finset.mem_erase.mp hv).1
          refine Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (hdeg_ge v hv4 hvz).1.symm, ?_⟩
          rw [hCv]; simp at hv4; rcases hv4 with rfl | rfl | rfl | rfl <;> assumption
        have hle2 := deg_R_le_two_of_deg_le_4 G hle4 C' 0
        have := Finset.card_le_card hsub0; omega
      · -- `j = 4`: 10-cycle `[C'.f 0, x, y, C'.f 3, C'.f 2, C'.f 1, w, u, C'.f 4, C'.f 5]`!
        exact no_cycle_chain_s3 G hmax (m := 10) (by omega) (by omega) [C'.f 0, x, y, C'.f 3, C'.f 2, C'.f 1, w, u, C'.f 4, C'.f 5] rfl
          (by simp [hx_notC, hy_notC, hu_notC, hw_notC, hCx, hCy, hCu, hCw, C'.inj.eq_iff, hxy.ne, hux.symm, hwx.symm, huy.symm, hwy.symm, huw.ne.symm])
          (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨hx0.symm, hxy, hy3, (hC'adj 2).symm, (hC'adj 1).symm, hwj3.symm, huw.symm, huj, hC'adj 4⟩)
          (hC'adj 5)
      · -- `j = 5`: 10-cycle `[C'.f 0, x, y, C'.f 3, C'.f 4, C'.f 5, u, w, C'.f 2, C'.f 1]`!
        exact no_cycle_chain_s3 G hmax (m := 10) (by omega) (by omega) [C'.f 0, x, y, C'.f 3, C'.f 4, C'.f 5, u, w, C'.f 2, C'.f 1] rfl
          (by simp [hx_notC, hy_notC, hu_notC, hw_notC, hCx, hCy, hCu, hCw, C'.inj.eq_iff, hxy.ne, hux.symm, hwx.symm, huy.symm, hwy.symm, huw.ne])
          (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨hx0.symm, hxy, hy3, hC'adj 3, hC'adj 4, huj.symm, huw, hwj3, (hC'adj 1).symm⟩)
          (hC'adj 0).symm
    · -- `R3` is independent (`|R3| = 3`), pick `w ∈ R3 \ {z}`!
      push Not at hedge2
      obtain ⟨w, hw_er⟩ := Finset.card_pos.mp (by have := Finset.pred_card_le_card_erase (s := R3) (a := z); omega : 0 < (R3.erase z).card)
      have hwz : w ≠ z := (Finset.mem_erase.mp hw_er).1
      have hwR3 : w ∈ R3 := (Finset.mem_erase.mp hw_er).2
      have hwy : w ≠ y := (Finset.mem_erase.mp hwR3).1
      have hwx : w ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hwR3).2).1
      have hwR : w ∈ R := (Finset.mem_erase.mp (Finset.mem_erase.mp hwR3).2).2
      have hw_noR : ∀ u ∈ R, ¬ G.Adj w u := fun u huR hwu => by
        by_cases hux : u = x
        · exact (hno_xy w hwR hwx hwy).1 (hux ▸ hwu).symm
        · by_cases huy : u = y
          · exact (hno_xy w hwR hwx hwy).2 (huy ▸ hwu).symm
          · exact hedge2 w hwR3 u (Finset.mem_erase.mpr ⟨huy, Finset.mem_erase.mpr ⟨hux, huR⟩⟩) hwu
      have hw_notC : ∀ k : Fin 6, w ≠ C'.f k := fun k h => (Finset.mem_sdiff.mp hwR).2 (hCv ▸ h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
      have hCw : ∀ k : Fin 6, C'.f k ≠ w := fun k => (hw_notC k).symm
      rcases hiso_att C' hCv w hwR hwz hw_noR with ⟨_, hw2, hw4⟩ | ⟨hw1, _, hw5⟩
      · exact no_cycle_chain_s3 G hmax (m := 8) (by omega) (by omega) [C'.f 0, x, y, C'.f 3, C'.f 2, w, C'.f 4, C'.f 5] rfl
          (by simp [hx_notC, hy_notC, hw_notC, hCx, hCy, hCw, C'.inj.eq_iff, hxy.ne, hwx.symm, hwy.symm])
          (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨hx0.symm, hxy, hy3, (hC'adj 2).symm, hw2.symm, hw4, hC'adj 4⟩)
          (hC'adj 5)
      · exact no_cycle_chain_s3 G hmax (m := 8) (by omega) (by omega) [C'.f 0, x, y, C'.f 3, C'.f 4, C'.f 5, w, C'.f 1] rfl
          (by simp [hx_notC, hy_notC, hw_notC, hCx, hCy, hCw, C'.inj.eq_iff, hxy.ne, hwx.symm, hwy.symm])
          (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨hx0.symm, hxy, hy3, hC'adj 3, hC'adj 4, hw5.symm, hw1⟩)
          (hC'adj 0).symm
  · -- `R` is independent (`|R| = 5`), so `R.erase z` has `≥ 4` vertices!
    push Not at hedge
    let Rnz := R.erase z
    have hRnz4 : 4 ≤ Rnz.card := by have := Finset.pred_card_le_card_erase (s := R) (a := z); change 4 ≤ (R.erase z).card; omega
    let E0 := Rnz.filter (fun v => G.Adj v (C.f 0) ∧ G.Adj v (C.f 2) ∧ G.Adj v (C.f 4))
    let E1 := Rnz.filter (fun v => G.Adj v (C.f 1) ∧ G.Adj v (C.f 3) ∧ G.Adj v (C.f 5))
    have hcover : Rnz ⊆ E0 ∪ E1 := fun v hv => by
      have hvz := (Finset.mem_erase.mp hv).1; have hvR := (Finset.mem_erase.mp hv).2
      rcases hiso_att C rfl v hvR hvz (fun u hu => hedge v hvR u hu) with h0 | h1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, h0⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, h1⟩)
    by_cases hboth : E0.Nonempty ∧ E1.Nonempty
    · obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hboth
      have ⟨hx0, hx2, _⟩ := (Finset.mem_filter.mp hx).2
      have ⟨hy1, hy3, _⟩ := (Finset.mem_filter.mp hy).2
      have hxR := (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).2
      have hyR := (Finset.mem_erase.mp (Finset.mem_filter.mp hy).1).2
      have hxy : x ≠ y := fun h => by
        have := longest_cycle_same_out_dist_ge2 C hmax (Finset.mem_sdiff.mp hxR).2 (by decide) hx0 (h ▸ hy1)
        unfold cycDistU at this; omega
      have hx_notC : ∀ k : Fin 6, x ≠ C.f k := fun k h => (Finset.mem_sdiff.mp hxR).2 (h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
      have hCx : ∀ k : Fin 6, C.f k ≠ x := fun k => (hx_notC k).symm
      have hy_notC : ∀ k : Fin 6, y ≠ C.f k := fun k h => (Finset.mem_sdiff.mp hyR).2 (h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
      have hCy : ∀ k : Fin 6, C.f k ≠ y := fun k => (hy_notC k).symm
      exact no_cycle_chain_s3 G hmax (m := 8) (by omega) (by omega) [C.f 0, x, C.f 2, C.f 1, y, C.f 3, C.f 4, C.f 5] rfl
        (by simp [hx_notC, hy_notC, hCx, hCy, C.inj.eq_iff, hxy])
        (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨hx0.symm, hx2, (C.adj 1).symm, hy1.symm, hy3, C.adj 3, C.adj 4⟩)
        (C.adj 5)
    · have hE0_le2 : E0.card ≤ 2 := (Finset.card_le_card fun v hv =>
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hv).2.1.symm, (Finset.mem_erase.mp (Finset.mem_filter.mp hv).1).2⟩).trans
        (deg_R_le_two_of_deg_le_4 G hle4 C 0)
      have hE1_le2 : E1.card ≤ 2 := (Finset.card_le_card fun v hv =>
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hv).2.1.symm, (Finset.mem_erase.mp (Finset.mem_filter.mp hv).1).2⟩).trans
        (deg_R_le_two_of_deg_le_4 G hle4 C 1)
      have hle := (Finset.card_le_card hcover).trans (Finset.card_union_le E0 E1)
      rw [not_and_or, Finset.not_nonempty_iff_eq_empty, Finset.not_nonempty_iff_eq_empty] at hboth
      rcases hboth with h0 | h1
      · simp [h0] at hle; omega
      · simp [h1] at hle; omega


private lemma indep3_fin7_has_ap : ∀ i j k : Fin 7,
    2 ≤ cycDistU 7 i.1 j.1 → 2 ≤ cycDistU 7 i.1 k.1 → 2 ≤ cycDistU 7 j.1 k.1 →
    ∃ c : Fin 7, c ∈ ({i, j, k} : Finset (Fin 7)) ∧
      (⟨(c.val + 2) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) ∈ ({i, j, k} : Finset (Fin 7)) ∧
      (⟨(c.val + 4) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) ∈ ({i, j, k} : Finset (Fin 7)) := by
  decide


/-- At `n = 11`, a longest cycle cannot have length `7`. -/
private lemma n11_longest_not_7 (G : SimpleGraph V) [DecidableRel G.Adj]
    (h2 : IsTwoConnected G) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hle4 : ∀ v : V, G.degree v ≤ 4) (hn11 : Fintype.card V = 11)
    (C : CycleVec G 7) (hmax : ∀ ℓ', 7 < ℓ' → IsEmpty (CycleVec G ℓ')) : False := by
  let R := Finset.univ \ C.verts
  have hR4 : R.card = 4 := by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hn11, C.card_verts]
  -- Helper: any isolated vertex `v ∈ R \ {z}` has `A(v) = {c, c+2, c+4}` for some `c : Fin 7`!
  have hiso_att7 : ∀ (C' : CycleVec G 7), C'.verts = C.verts → ∀ v ∈ R, v ≠ z → (∀ u ∈ R, ¬ G.Adj v u) →
      ∃ c : Fin 7, G.Adj v (C'.f c) ∧ G.Adj v (C'.f ⟨(c.val + 2) % 7, Nat.mod_lt _ (by omega)⟩) ∧
        G.Adj v (C'.f ⟨(c.val + 4) % 7, Nat.mod_lt _ (by omega)⟩) := by
    intro C' hCv v hvR hvz hnoR
    have hv_notC : v ∉ C'.verts := hCv ▸ (Finset.mem_sdiff.mp hvR).2
    let A := Finset.univ.filter (fun i : Fin 7 => G.Adj v (C'.f i))
    have hA_card : 3 ≤ A.card := by
      have hsub : G.neighborFinset v ⊆ A.image C'.f := fun w hw => by
        have hvw := (G.mem_neighborFinset v w).mp hw
        have hwC : w ∈ C'.verts := by
          by_contra hnc; exact hnoR w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hCv ▸ hnc⟩) hvw
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hwC
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvw⟩, rfl⟩
      have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
      rw [G.card_neighborFinset_eq_degree] at h1; have := hrest v hvz; omega
    have hind : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 2 ≤ cycDistU 7 i.1 j.1 := fun i hi j hj hij =>
      longest_cycle_same_out_dist_ge2 C' hmax hv_notC hij (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    -- Find `c ∈ Fin 7` such that `{c, c+2, c+4} ⊆ A` (by checking if ∃ `a ∈ A` with `a+2 ∈ A, a+4 ∈ A`)!
    by_contra hnone; push Not at hnone
    have hbad : ∀ c : Fin 7, ¬ (c ∈ A ∧ (⟨(c.val + 2) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) ∈ A ∧
        (⟨(c.val + 4) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) ∈ A) := fun c ⟨h1, h2', h3⟩ =>
      hnone c (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2').2 (Finset.mem_filter.mp h3).2
    -- Any 3 elements of `Fin 7` pairwise at distance `≥ 2` MUST be `{c, c+2, c+4}` for some `c`!
    obtain ⟨a, haA, b, hbA, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
    obtain ⟨d, hd_er⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hbA⟩), Finset.card_erase_of_mem haA]; omega : 0 < ((A.erase a).erase b).card)
    have hdb : d ≠ b := (Finset.mem_erase.mp hd_er).1
    have hda : d ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hd_er).2).1
    have hdA : d ∈ A := (Finset.mem_erase.mp (Finset.mem_erase.mp hd_er).2).2
    have h1 := hind a haA b hbA hab
    have h2' := hind a haA d hdA hda.symm
    have h3 := hind b hbA d hdA hdb.symm
    obtain ⟨c, hc1, hc2, hc3⟩ := indep3_fin7_has_ap a b d h1 h2' h3
    have hsub3 : ({a, b, d} : Finset (Fin 7)) ⊆ A := fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> assumption
    exact hbad c ⟨hsub3 hc1, hsub3 hc2, hsub3 hc3⟩
  -- Helper: any edge `u ~ w` in `R` has `K = {u, w}` and attaches to `{i, j}` with `cycDistU 7 i.1 j.1 = 3` (WLOG `j = (i+3)%7` by swapping `u, w`!)
  have hedge_d3 : ∀ u ∈ R, ∀ w ∈ R, G.Adj u w →
      ∃ i : Fin 7, ((G.Adj u (C.f i) ∧ G.Adj w (C.f ⟨(i.val + 3) % 7, Nat.mod_lt _ (by omega)⟩)) ∨
                    (G.Adj w (C.f i) ∧ G.Adj u (C.f ⟨(i.val + 3) % 7, Nat.mod_lt _ (by omega)⟩))) ∧
        (∀ x ∈ R, x ≠ u → x ≠ w → ¬ G.Adj u x ∧ ¬ G.Adj w x) := by
    intro u huR w hwR huw
    let K := R.filter (fun t => ReachIn G R u t)
    have huK : u ∈ K := Finset.mem_filter.mpr ⟨huR, rIn_refl_s3 huR⟩
    have hwK : w ∈ K := Finset.mem_filter.mpr ⟨hwR, rIn_step_s3 huR hwR huw⟩
    have hK_le2 := comp_card_le_two_of_ell_6_7 G h2 z hrest (Or.inr rfl) C hmax huR
    have hK_eq : K = {u, w} := (Finset.eq_of_subset_of_card_le
      (fun t ht => by simp at ht; rcases ht with rfl | rfl; exact huK; exact hwK)
      (by rw [Finset.card_pair huw.ne]; exact hK_le2)).symm
    have hno_ext : ∀ x ∈ R, x ≠ u → x ≠ w → ¬ G.Adj u x ∧ ¬ G.Adj w x := fun x hxR hxu hxw => by
      refine ⟨fun hux => ?_, fun hwx => ?_⟩
      · have hxK : x ∈ K := Finset.mem_filter.mpr ⟨hxR, rIn_step_s3 huR hxR hux⟩
        rw [hK_eq] at hxK; simp [hxu, hxw] at hxK
      · have hxK : x ∈ K := Finset.mem_filter.mpr ⟨hxR, rIn_trans_s3 (rIn_step_s3 huR hwR huw) (rIn_step_s3 hwR hxR hwx)⟩
        rw [hK_eq] at hxK; simp [hxu, hxw] at hxK
    have hK_conn : ∀ a ∈ K, ∀ b ∈ K, ReachIn G K a b := fun a ha b hb => by
      rw [hK_eq] at ha hb; simp at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact rIn_refl_s3 huK
      · exact rIn_step_s3 huK hwK huw
      · exact rIn_step_s3 hwK huK huw.symm
      · exact rIn_refl_s3 hwK
    obtain ⟨a, haK, b, hbK, hab, ia, ib, hiab, haia, hbib⟩ :=
      exists_two_diff_attach_of_K_ge2 G h2 C huR (show 2 ≤ K.card by rw [hK_eq, Finset.card_pair huw.ne])
    have hd3 : cycDistU 7 ia.1 ib.1 = 3 := by
      have hge := longest_cycle_edge_dist_ge3_s3 C hmax (Finset.mem_sdiff.mp (Finset.filter_subset _ _ haK)).2
        (Finset.mem_sdiff.mp (Finset.filter_subset _ _ hbK)).2
        (by change a ∈ K at haK; change b ∈ K at hbK; rw [hK_eq] at haK hbK; simp at haK hbK; rcases haK with rfl | rfl <;> rcases hbK with rfl | rfl <;> first | exact absurd rfl hab | exact huw | exact huw.symm)
        hiab haia hbib
      unfold cycDistU at hge ⊢; omega
    have hor : ib = ⟨(ia.val + 3) % 7, Nat.mod_lt _ (by omega)⟩ ∨ ia = ⟨(ib.val + 3) % 7, Nat.mod_lt _ (by omega)⟩ := by
      fin_cases ia <;> fin_cases ib <;> simp [cycDistU] at hd3 ⊢
    change a ∈ K at haK; change b ∈ K at hbK; rw [hK_eq] at haK hbK; simp at haK hbK
    rcases hor with hib | hia
    · rcases haK with rfl | rfl <;> rcases hbK with rfl | rfl
      · exact absurd rfl hab
      · exact ⟨ia, Or.inl ⟨haia, hib ▸ hbib⟩, hno_ext⟩
      · exact ⟨ia, Or.inr ⟨haia, hib ▸ hbib⟩, hno_ext⟩
      · exact absurd rfl hab
    · rcases haK with rfl | rfl <;> rcases hbK with rfl | rfl
      · exact absurd rfl hab
      · exact ⟨ib, Or.inr ⟨hbib, hia ▸ haia⟩, hno_ext⟩
      · exact ⟨ib, Or.inl ⟨hbib, hia ▸ haia⟩, hno_ext⟩
      · exact absurd rfl hab
  -- Helper: on any 7-cycle `C'`, if `x ~ y` is a `K_2` component with `x ~ C'.f i0, y ~ C'.f (i0+3)`, then any `v ∈ {x, y}` only attaches to `{i0, i0+3}` (and if `v ≠ z`, attaches to BOTH)!
  have hk2_both : ∀ (C' : CycleVec G 7), C'.verts = C.verts → ∀ x y : V, x ∈ R → y ∈ R → G.Adj x y →
      (∀ t ∈ R, t ≠ x → t ≠ y → ¬ G.Adj x t ∧ ¬ G.Adj y t) →
      ∀ i0 : Fin 7, G.Adj x (C'.f i0) → G.Adj y (C'.f ⟨(i0.val + 3) % 7, Nat.mod_lt _ (by omega)⟩) →
      (x ≠ z → G.Adj x (C'.f i0) ∧ G.Adj x (C'.f ⟨(i0.val + 3) % 7, Nat.mod_lt _ (by omega)⟩)) ∧
      (y ≠ z → G.Adj y (C'.f i0) ∧ G.Adj y (C'.f ⟨(i0.val + 3) % 7, Nat.mod_lt _ (by omega)⟩)) := by
    intro C' hCv x y hxR hyR hxy hno i0 hxi0 hyj0
    let j0 : Fin 7 := ⟨(i0.val + 3) % 7, Nat.mod_lt _ (by omega)⟩
    have hi0j0 : i0 ≠ j0 := fun h => by have := congrArg Fin.val h; dsimp only [j0] at this; omega
    have honly : ∀ v ∈ ({x, y} : Finset V), ∀ c : Fin 7, G.Adj v (C'.f c) → c = i0 ∨ c = j0 := by
      intro v hv c hvc; simp at hv
      rcases hv with rfl | rfl
      · by_contra h0; push Not at h0
        have d1 := longest_cycle_same_out_dist_ge2 C' hmax (hCv ▸ (Finset.mem_sdiff.mp hxR).2) h0.1 hvc hxi0
        have d2 := longest_cycle_edge_dist_ge3_s3 C' hmax (hCv ▸ (Finset.mem_sdiff.mp hxR).2) (hCv ▸ (Finset.mem_sdiff.mp hyR).2) hxy h0.2 hvc hyj0
        unfold cycDistU at d1 d2; dsimp only [j0] at d2; omega
      · by_contra h0; push Not at h0
        have d1 := longest_cycle_same_out_dist_ge2 C' hmax (hCv ▸ (Finset.mem_sdiff.mp hyR).2) h0.2 hvc hyj0
        have d2 := longest_cycle_edge_dist_ge3_s3 C' hmax (hCv ▸ (Finset.mem_sdiff.mp hyR).2) (hCv ▸ (Finset.mem_sdiff.mp hxR).2) hxy.symm h0.1 hvc hxi0
        unfold cycDistU at d1 d2; dsimp only [j0] at d1; omega
    have hboth : ∀ v ∈ ({x, y} : Finset V), v ≠ z → G.Adj v (C'.f i0) ∧ G.Adj v (C'.f j0) := by
      intro v hv hvz
      have hsub : G.neighborFinset v \ R ⊆ {C'.f i0, C'.f j0} := fun t ht => by
        have hvt := (G.mem_neighborFinset v t).mp (Finset.mem_sdiff.mp ht).1
        have htC : t ∈ C'.verts := by rw [hCv]; by_contra hnc; exact (Finset.mem_sdiff.mp ht).2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, hnc⟩)
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp htC
        rcases honly v hv c hvt with rfl | rfl <;> simp
      have hR_le1 : (G.neighborFinset v ∩ R).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
        have hva := (G.mem_neighborFinset v a).mp (Finset.mem_inter.mp ha).1
        have hvb := (G.mem_neighborFinset v b).mp (Finset.mem_inter.mp hb).1
        have haR := (Finset.mem_inter.mp ha).2; have hbR := (Finset.mem_inter.mp hb).2
        simp at hv; rcases hv with rfl | rfl
        · have ha' : a = y := by by_contra h; exact (hno a haR hva.ne.symm h).1 hva
          have hb' : b = y := by by_contra h; exact (hno b hbR hvb.ne.symm h).1 hvb
          rw [ha', hb']
        · have ha' : a = x := by by_contra h; exact (hno a haR h hva.ne.symm).2 hva
          have hb' : b = x := by by_contra h; exact (hno b hbR h hvb.ne.symm).2 hvb
          rw [ha', hb']
      have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset v) R
      rw [G.card_neighborFinset_eq_degree] at hpart
      have h3 := hrest v hvz
      have hEq : G.neighborFinset v \ R = {C'.f i0, C'.f j0} :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair (C'.inj.ne hi0j0)]; omega)
      exact ⟨(G.mem_neighborFinset v (C'.f i0)).mp (Finset.mem_sdiff.mp (by rw [hEq]; simp)).1,
             (G.mem_neighborFinset v (C'.f j0)).mp (Finset.mem_sdiff.mp (by rw [hEq]; simp)).1⟩
    exact ⟨hboth x (by simp), hboth y (by simp)⟩
  by_cases hedge : ∃ u ∈ R, ∃ w ∈ R, G.Adj u w
  · obtain ⟨x0, hx0R, y0, hy0R, hx0y0⟩ := hedge
    obtain ⟨ix, hor, hno_xy0⟩ := hedge_d3 x0 hx0R y0 hy0R hx0y0
    -- Orient `(x, y)` so `x ~ ix` and `y ~ ix + 3`!
    obtain ⟨x, y, hxR, hyR, hxy, hxix, hyix, hno_xy⟩ :
        ∃ x y : V, x ∈ R ∧ y ∈ R ∧ G.Adj x y ∧ G.Adj x (C.f ix) ∧
          G.Adj y (C.f ⟨(ix.val + 3) % 7, Nat.mod_lt _ (by omega)⟩) ∧
          (∀ t ∈ R, t ≠ x → t ≠ y → ¬ G.Adj x t ∧ ¬ G.Adj y t) := by
      rcases hor with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
      · exact ⟨x0, y0, hx0R, hy0R, hx0y0, h1, h2', hno_xy0⟩
      · exact ⟨y0, x0, hy0R, hx0R, hx0y0.symm, h1, h2', fun t ht hty htx => ⟨(hno_xy0 t ht htx hty).2, (hno_xy0 t ht htx hty).1⟩⟩
    let C' := rotCycle_s3 C ix
    have hCv : C'.verts = C.verts := rotCycle_verts_s3 C ix
    have hx0 : G.Adj x (C'.f 0) := by dsimp only [C', rotCycle_s3]; convert hxix using 2; ext; simp [Nat.mod_eq_of_lt ix.isLt]
    have hy3 : G.Adj y (C'.f 3) := by dsimp only [C', rotCycle_s3]; convert hyix using 2; ext; simp [Nat.add_comm]
    have hC'adj : ∀ k : Fin 7, G.Adj (C'.f k) (C'.f (nextIdx k)) := C'.adj
    have hx_notC : ∀ k : Fin 7, x ≠ C'.f k := fun k h => (Finset.mem_sdiff.mp hxR).2 (hCv ▸ h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
    have hCx : ∀ k : Fin 7, C'.f k ≠ x := fun k => (hx_notC k).symm
    have hy_notC : ∀ k : Fin 7, y ≠ C'.f k := fun k h => (Finset.mem_sdiff.mp hyR).2 (hCv ▸ h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
    have hCy : ∀ k : Fin 7, C'.f k ≠ y := fun k => (hy_notC k).symm
    have hR2 : ((R.erase x).erase y).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.ne.symm, hyR⟩), Finset.card_erase_of_mem hxR, hR4]
    obtain ⟨u0, w0, hu0w0, hR2_eq⟩ := Finset.card_eq_two.mp hR2
    have hu0_m : u0 ∈ (R.erase x).erase y := by rw [hR2_eq]; simp
    have hw0_m : w0 ∈ (R.erase x).erase y := by rw [hR2_eq]; simp
    have hu0y : u0 ≠ y := (Finset.mem_erase.mp hu0_m).1
    have hu0x : u0 ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hu0_m).2).1
    have hu0R : u0 ∈ R := (Finset.mem_erase.mp (Finset.mem_erase.mp hu0_m).2).2
    have hw0y : w0 ≠ y := (Finset.mem_erase.mp hw0_m).1
    have hw0x : w0 ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hw0_m).2).1
    have hw0R : w0 ∈ R := (Finset.mem_erase.mp (Finset.mem_erase.mp hw0_m).2).2
    by_cases huw0 : G.Adj u0 w0
    · obtain ⟨iu_orig, hor2, hno_uw0⟩ := hedge_d3 u0 hu0R w0 hw0R huw0
      obtain ⟨u, w, huR, hwR, huw, hux, huy, hwx, hwy, hu_o, hw_o, hno_uw⟩ :
          ∃ u w : V, u ∈ R ∧ w ∈ R ∧ G.Adj u w ∧ u ≠ x ∧ u ≠ y ∧ w ≠ x ∧ w ≠ y ∧
            G.Adj u (C.f iu_orig) ∧ G.Adj w (C.f ⟨(iu_orig.val + 3) % 7, Nat.mod_lt _ (by omega)⟩) ∧
            (∀ t ∈ R, t ≠ u → t ≠ w → ¬ G.Adj u t ∧ ¬ G.Adj w t) := by
        rcases hor2 with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
        · exact ⟨u0, w0, hu0R, hw0R, huw0, hu0x, hu0y, hw0x, hw0y, h1, h2', hno_uw0⟩
        · exact ⟨w0, u0, hw0R, hu0R, huw0.symm, hw0x, hw0y, hu0x, hu0y, h1, h2', fun t ht htw htu => ⟨(hno_uw0 t ht htu htw).2, (hno_uw0 t ht htu htw).1⟩⟩
      obtain ⟨j, hj_eq⟩ : ∃ j : Fin 7, j = ⟨(iu_orig.val + 7 - ix.val) % 7, Nat.mod_lt _ (by omega)⟩ := ⟨_, rfl⟩
      have huj : G.Adj u (C'.f j) := by dsimp only [C', rotCycle_s3]; convert hu_o using 2; ext; rw [hj_eq]; dsimp only; omega
      have hwj3 : G.Adj w (C'.f ⟨(j.val + 3) % 7, Nat.mod_lt _ (by omega)⟩) := by
        dsimp only [C', rotCycle_s3]; convert hw_o using 2; ext; rw [hj_eq]; dsimp only; omega
      have hu_notC : ∀ k : Fin 7, u ≠ C'.f k := fun k h => (Finset.mem_sdiff.mp huR).2 (hCv ▸ h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
      have hCu : ∀ k : Fin 7, C'.f k ≠ u := fun k => (hu_notC k).symm
      have hw_notC : ∀ k : Fin 7, w ≠ C'.f k := fun k h => (Finset.mem_sdiff.mp hwR).2 (hCv ▸ h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
      have hCw : ∀ k : Fin 7, C'.f k ≠ w := fun k => (hw_notC k).symm
      have hxy_both := hk2_both C' hCv x y hxR hyR hxy hno_xy 0 hx0 hy3
      have huw_both := hk2_both C' hCv u w huR hwR huw hno_uw j huj hwj3
      have hno3_R : ∀ c : Fin 7, ∀ a1 a2 a3 : V, a1 ∈ R → a2 ∈ R → a3 ∈ R →
          a1 ≠ a2 → a1 ≠ a3 → a2 ≠ a3 → G.Adj a1 (C'.f c) → G.Adj a2 (C'.f c) → G.Adj a3 (C'.f c) → False := by
        intro c a1 a2 a3 h1 h2' h3 h12 h13 h23 e1 e2 e3
        have hsub : ({a1, a2, a3} : Finset V) ⊆ G.neighborFinset (C'.f c) ∩ (Finset.univ \ C'.verts) := fun t ht => by
          simp at ht; rcases ht with rfl | rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e1.symm, hCv ▸ h1⟩
          · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e2.symm, hCv ▸ h2'⟩
          · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e3.symm, hCv ▸ h3⟩
        have hc3 : ({a1, a2, a3} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
        have := Finset.card_le_card hsub; have := deg_R_le_two_of_deg_le_4 G hle4 C' c; omega
      fin_cases j
      · -- `j = 0`: `{0, 3}` hit by `{x, y}` and `{u, w}` → at least 3 hit `0`!
        by_cases hxz : x = z
        · exact hno3_R 0 y u w hyR huR hwR huy.symm hwy.symm huw.ne (hxy_both.2 (hxz ▸ hxy.ne.symm)).1 (huw_both.1 (hxz ▸ hux)).1 (huw_both.2 (hxz ▸ hwx)).1
        · by_cases hyz : y = z
          · exact hno3_R 0 x u w hxR huR hwR hux.symm hwx.symm huw.ne hx0 (huw_both.1 (hyz ▸ huy)).1 (huw_both.2 (hyz ▸ hwy)).1
          · exact hno3_R 0 x y u hxR hyR huR hxy.ne hux.symm huy.symm hx0 (hxy_both.2 hyz).1 huj
      · -- `j = 1`: 11-cycle `[C'.f 0, x, y, C'.f 3, C'.f 2, C'.f 1, u, w, C'.f 4, C'.f 5, C'.f 6]`!
        exact no_cycle_chain_s3 G hmax (m := 11) (by omega) (by omega) [C'.f 0, x, y, C'.f 3, C'.f 2, C'.f 1, u, w, C'.f 4, C'.f 5, C'.f 6] rfl
          (by simp [hx_notC, hy_notC, hu_notC, hw_notC, hCx, hCy, hCu, hCw,
                    C'.inj.eq_iff, hxy.ne, hux.symm, hwx.symm, huy.symm, hwy.symm, huw.ne])
          (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨hx0.symm, hxy, hy3, (hC'adj 2).symm, (hC'adj 1).symm, huj.symm, huw, hwj3, hC'adj 4, hC'adj 5⟩) (hC'adj 6)
      · -- `j = 2`: 10-cycle `[C'.f 0, x, y, C'.f 3, C'.f 4, C'.f 5, w, u, C'.f 2, C'.f 1]`!
        exact no_cycle_chain_s3 G hmax (m := 10) (by omega) (by omega) [C'.f 0, x, y, C'.f 3, C'.f 4, C'.f 5, w, u, C'.f 2, C'.f 1] rfl
          (by simp [hx_notC, hy_notC, hu_notC, hw_notC, hCx, hCy, hCu, hCw,
                    C'.inj.eq_iff, hxy.ne, hux.symm, hwx.symm, huy.symm, hwy.symm, huw.ne.symm])
          (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨hx0.symm, hxy, hy3, hC'adj 3, hC'adj 4, hwj3.symm, huw.symm, huj, (hC'adj 1).symm⟩) ((hC'adj 0).symm)
      · -- `j = 3`: `3` hit by `{x, y}` and `{u, w}` (`d_R(3) ≥ 3`)!
        by_cases hxz : x = z
        · exact hno3_R 3 y u w hyR huR hwR huy.symm hwy.symm huw.ne hy3 huj (huw_both.2 (hxz ▸ hwx)).1
        · exact hno3_R 3 x y u hxR hyR huR hxy.ne hux.symm huy.symm (hxy_both.1 hxz).2 hy3 huj
      · -- `j = 4`: `0` hit by `{x, y}` and `{u, w}` (`d_R(0) ≥ 3`)!
        by_cases hyz : y = z
        · exact hno3_R 0 x u w hxR huR hwR hux.symm hwx.symm huw.ne hx0 (huw_both.1 (hyz ▸ huy)).2 hwj3
        · exact hno3_R 0 x y w hxR hyR hwR hxy.ne hwx.symm hwy.symm hx0 (hxy_both.2 hyz).1 hwj3
      · -- `j = 5`: 10-cycle `[C'.f 0, x, y, C'.f 3, C'.f 2, C'.f 1, w, u, C'.f 5, C'.f 6]`!
        exact no_cycle_chain_s3 G hmax (m := 10) (by omega) (by omega) [C'.f 0, x, y, C'.f 3, C'.f 2, C'.f 1, w, u, C'.f 5, C'.f 6] rfl
          (by simp [hx_notC, hy_notC, hu_notC, hw_notC, hCx, hCy, hCu, hCw,
                    C'.inj.eq_iff, hxy.ne, hux.symm, hwx.symm, huy.symm, hwy.symm, huw.ne.symm])
          (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨hx0.symm, hxy, hy3, (hC'adj 2).symm, (hC'adj 1).symm, hwj3.symm, huw.symm, huj, hC'adj 5⟩) (hC'adj 6)
      · -- `j = 6`: 11-cycle `[C'.f 0, x, y, C'.f 3, C'.f 4, C'.f 5, C'.f 6, u, w, C'.f 2, C'.f 1]`!
        exact no_cycle_chain_s3 G hmax (m := 11) (by omega) (by omega) [C'.f 0, x, y, C'.f 3, C'.f 4, C'.f 5, C'.f 6, u, w, C'.f 2, C'.f 1] rfl
          (by simp [hx_notC, hy_notC, hu_notC, hw_notC, hCx, hCy, hCu, hCw,
                    C'.inj.eq_iff, hxy.ne, hux.symm, hwx.symm, huy.symm, hwy.symm, huw.ne])
          (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨hx0.symm, hxy, hy3, hC'adj 3, hC'adj 4, hC'adj 5, huj.symm, huw, hwj3, (hC'adj 1).symm⟩) ((hC'adj 0).symm)
    · -- `u0 ≁ w0`: both `u0, w0` are isolated in `R`!
      have hiso_uw : ∀ v ∈ ({u0, w0} : Finset V), ∀ t ∈ R, ¬ G.Adj v t := fun v hv t ht hvt => by
        simp at hv
        rcases hv with hvu | hvw
        · have hvt' : G.Adj u0 t := hvu ▸ hvt
          by_cases htx : t = x
          · exact (hno_xy u0 hu0R hu0x hu0y).1 (htx ▸ hvt').symm
          by_cases hty : t = y
          · exact (hno_xy u0 hu0R hu0x hu0y).2 (hty ▸ hvt').symm
          have ht2 : t ∈ (R.erase x).erase y := Finset.mem_erase.mpr ⟨hty, Finset.mem_erase.mpr ⟨htx, ht⟩⟩
          rw [hR2_eq] at ht2; simp at ht2
          rcases ht2 with htu | htw
          · exact G.loopless.irrefl u0 (htu ▸ hvt')
          · exact huw0 (htw ▸ hvt')
        · have hvt' : G.Adj w0 t := hvw ▸ hvt
          by_cases htx : t = x
          · exact (hno_xy w0 hw0R hw0x hw0y).1 (htx ▸ hvt').symm
          by_cases hty : t = y
          · exact (hno_xy w0 hw0R hw0x hw0y).2 (hty ▸ hvt').symm
          have ht2 : t ∈ (R.erase x).erase y := Finset.mem_erase.mpr ⟨hty, Finset.mem_erase.mpr ⟨htx, ht⟩⟩
          rw [hR2_eq] at ht2; simp at ht2
          rcases ht2 with htu | htw
          · exact huw0 (htu ▸ hvt').symm
          · exact G.loopless.irrefl w0 (htw ▸ hvt')
      -- For any isolated `v ∈ {u0, w0}` with `v ≠ z`, its `c` MUST be `3` (i.e. `{0, 3, 5}`)!
      have hiso_must3 : ∀ v ∈ ({u0, w0} : Finset V), v ≠ z → G.Adj v (C'.f 0) ∧ G.Adj v (C'.f 3) := by
        intro v hv hvz
        have hvR : v ∈ R := by simp at hv; rcases hv with rfl | rfl; exact hu0R; exact hw0R
        have hvx : v ≠ x := by simp at hv; rcases hv with rfl | rfl; exact hu0x; exact hw0x
        have hvy : v ≠ y := by simp at hv; rcases hv with rfl | rfl; exact hu0y; exact hw0y
        have hv_notC : ∀ k : Fin 7, v ≠ C'.f k := fun k h => (Finset.mem_sdiff.mp hvR).2 (hCv ▸ h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
        have hCv_ne : ∀ k : Fin 7, C'.f k ≠ v := fun k => (hv_notC k).symm
        obtain ⟨c, hc0, hc2, hc4⟩ := hiso_att7 C' hCv v hvR hvz (hiso_uw v hv)
        fin_cases c
        · exact absurd (no_cycle_chain_s3 G hmax (m := 9) (by omega) (by omega) [C'.f 0, x, y, C'.f 3, C'.f 2, v, C'.f 4, C'.f 5, C'.f 6] rfl
            (by simp [hx_notC, hy_notC, hv_notC, hCx, hCy, hCv_ne, C'.inj.eq_iff, hxy.ne, hvx.symm, hvy.symm])
            (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨hx0.symm, hxy, hy3, (hC'adj 2).symm, hc2.symm, hc4, hC'adj 4, hC'adj 5⟩) (hC'adj 6)) id
        · exact absurd (no_cycle_chain_s3 G hmax (m := 9) (by omega) (by omega) [C'.f 0, x, y, C'.f 3, C'.f 2, C'.f 1, v, C'.f 5, C'.f 6] rfl
            (by simp [hx_notC, hy_notC, hv_notC, hCx, hCy, hCv_ne, C'.inj.eq_iff, hxy.ne, hvx.symm, hvy.symm])
            (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨hx0.symm, hxy, hy3, (hC'adj 2).symm, (hC'adj 1).symm, hc0.symm, hc4, hC'adj 5⟩) (hC'adj 6)) id
        · exact absurd (no_cycle_chain_s3 G hmax (m := 9) (by omega) (by omega) [C'.f 0, x, y, C'.f 3, C'.f 2, v, C'.f 4, C'.f 5, C'.f 6] rfl
            (by simp [hx_notC, hy_notC, hv_notC, hCx, hCy, hCv_ne, C'.inj.eq_iff, hxy.ne, hvx.symm, hvy.symm])
            (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨hx0.symm, hxy, hy3, (hC'adj 2).symm, hc0.symm, hc2, hC'adj 4, hC'adj 5⟩) (hC'adj 6)) id
        · exact ⟨hc4, hc0⟩
        · exact absurd (no_cycle_chain_s3 G hmax (m := 10) (by omega) (by omega) [C'.f 0, x, y, C'.f 3, C'.f 2, C'.f 1, v, C'.f 4, C'.f 5, C'.f 6] rfl
            (by simp [hx_notC, hy_notC, hv_notC, hCx, hCy, hCv_ne, C'.inj.eq_iff, hxy.ne, hvx.symm, hvy.symm])
            (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨hx0.symm, hxy, hy3, (hC'adj 2).symm, (hC'adj 1).symm, hc4.symm, hc0, hC'adj 4, hC'adj 5⟩) (hC'adj 6)) id
        · exact absurd (no_cycle_chain_s3 G hmax (m := 8) (by omega) (by omega) [C'.f 0, x, y, C'.f 3, C'.f 2, v, C'.f 5, C'.f 6] rfl
            (by simp [hx_notC, hy_notC, hv_notC, hCx, hCy, hCv_ne, C'.inj.eq_iff, hxy.ne, hvx.symm, hvy.symm])
            (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨hx0.symm, hxy, hy3, (hC'adj 2).symm, hc4.symm, hc0, hC'adj 5⟩) (hC'adj 6)) id
        · exact absurd (no_cycle_chain_s3 G hmax (m := 9) (by omega) (by omega) [C'.f 0, x, y, C'.f 3, C'.f 4, C'.f 5, C'.f 6, v, C'.f 1] rfl
            (by simp [hx_notC, hy_notC, hv_notC, hCx, hCy, hCv_ne, C'.inj.eq_iff, hxy.ne, hvx.symm, hvy.symm])
            (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨hx0.symm, hxy, hy3, hC'adj 3, hC'adj 4, hC'adj 5, hc0.symm, hc2⟩) ((hC'adj 0).symm)) id
      have hxy_both := hk2_both C' hCv x y hxR hyR hxy hno_xy 0 hx0 hy3
      have hno3_0 : ∀ a1 a2 a3 : V, a1 ∈ R → a2 ∈ R → a3 ∈ R →
          a1 ≠ a2 → a1 ≠ a3 → a2 ≠ a3 → G.Adj a1 (C'.f 0) → G.Adj a2 (C'.f 0) → G.Adj a3 (C'.f 0) → False := by
        intro a1 a2 a3 h1 h2' h3 h12 h13 h23 e1 e2 e3
        have hsub : ({a1, a2, a3} : Finset V) ⊆ G.neighborFinset (C'.f 0) ∩ (Finset.univ \ C'.verts) := fun t ht => by
          simp at ht; rcases ht with rfl | rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e1.symm, hCv ▸ h1⟩
          · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e2.symm, hCv ▸ h2'⟩
          · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e3.symm, hCv ▸ h3⟩
        have hc3 : ({a1, a2, a3} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
        have := Finset.card_le_card hsub; have := deg_R_le_two_of_deg_le_4 G hle4 C' 0; omega
      by_cases hyz : y = z
      · exact hno3_0 x u0 w0 hxR hu0R hw0R hu0x.symm hw0x.symm hu0w0 hx0
          (hiso_must3 u0 (by simp) (hyz ▸ hu0y)).1 (hiso_must3 w0 (by simp) (hyz ▸ hw0y)).1
      · by_cases hu0z : u0 = z
        · exact hno3_0 x y w0 hxR hyR hw0R hxy.ne hw0x.symm hw0y.symm hx0 (hxy_both.2 hyz).1
            (hiso_must3 w0 (by simp) (hu0z ▸ hu0w0.symm)).1
        · exact hno3_0 x y u0 hxR hyR hu0R hxy.ne hu0x.symm hu0y.symm hx0 (hxy_both.2 hyz).1
            (hiso_must3 u0 (by simp) hu0z).1
  · -- `R` is independent (`|R| = 4`): `R.erase z` has `≥ 3` vertices `{x, y, w}`!
    push Not at hedge
    have hRnz3 : 3 ≤ (R.erase z).card := by have := Finset.pred_card_le_card_erase (s := R) (a := z); omega
    obtain ⟨x, hx1⟩ := Finset.card_pos.mp (by omega : 0 < (R.erase z).card)
    obtain ⟨y, hy1⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx1]; omega : 0 < ((R.erase z).erase x).card)
    obtain ⟨w, hw1⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hy1, Finset.card_erase_of_mem hx1]; omega : 0 < (((R.erase z).erase x).erase y).card)
    have hxz : x ≠ z := (Finset.mem_erase.mp hx1).1
    have hxR : x ∈ R := (Finset.mem_erase.mp hx1).2
    have hyx : y ≠ x := (Finset.mem_erase.mp hy1).1
    have hyz : y ≠ z := (Finset.mem_erase.mp (Finset.mem_erase.mp hy1).2).1
    have hyR : y ∈ R := (Finset.mem_erase.mp (Finset.mem_erase.mp hy1).2).2
    have hwy : w ≠ y := (Finset.mem_erase.mp hw1).1
    have hwx : w ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hw1).2).1
    have hwz : w ≠ z := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hw1).2).2).1
    have hwR : w ∈ R := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hw1).2).2).2
    obtain ⟨cx, hcx0, hcx2, hcx4⟩ := hiso_att7 C rfl x hxR hxz (fun u hu => hedge x hxR u hu)
    let C' := rotCycle_s3 C cx
    have hCv : C'.verts = C.verts := rotCycle_verts_s3 C cx
    have hx0 : G.Adj x (C'.f 0) := by dsimp only [C', rotCycle_s3]; convert hcx0 using 2; ext; simp [Nat.mod_eq_of_lt cx.isLt]
    have hx2 : G.Adj x (C'.f 2) := by dsimp only [C', rotCycle_s3]; convert hcx2 using 2; ext; simp [Nat.add_comm]
    have hx4 : G.Adj x (C'.f 4) := by dsimp only [C', rotCycle_s3]; convert hcx4 using 2; ext; simp [Nat.add_comm]
    have hC'adj : ∀ k : Fin 7, G.Adj (C'.f k) (C'.f (nextIdx k)) := C'.adj
    have hx_notC : ∀ k : Fin 7, x ≠ C'.f k := fun k h => (Finset.mem_sdiff.mp hxR).2 (hCv ▸ h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
    have hCx : ∀ k : Fin 7, C'.f k ≠ x := fun k => (hx_notC k).symm
    -- Any other `v ∈ R \ {x, z}` MUST also have `c = 0` (`G.Adj v (C'.f 0)`), else `≥ 8`-cycle!
    have hmust0 : ∀ v ∈ R, v ≠ x → v ≠ z → G.Adj v (C'.f 0) := by
      intro v hvR hvx hvz
      have hv_notC : ∀ k : Fin 7, v ≠ C'.f k := fun k h => (Finset.mem_sdiff.mp hvR).2 (hCv ▸ h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
      have hCv_ne : ∀ k : Fin 7, C'.f k ≠ v := fun k => (hv_notC k).symm
      obtain ⟨c, hc0, hc2, hc4⟩ := hiso_att7 C' hCv v hvR hvz (fun u hu => hedge v hvR u hu)
      fin_cases c
      · exact hc0
      · exact absurd (no_cycle_chain_s3 G hmax (m := 9) (by omega) (by omega) [C'.f 0, x, C'.f 2, C'.f 1, v, C'.f 3, C'.f 4, C'.f 5, C'.f 6] rfl
          (by simp [hx_notC, hv_notC, hCx, hCv_ne, C'.inj.eq_iff, hvx, hvx.symm])
          (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨hx0.symm, hx2, (hC'adj 1).symm, hc0.symm, hc2, hC'adj 3, hC'adj 4, hC'adj 5⟩) (hC'adj 6)) id
      · exact absurd (no_cycle_chain_s3 G hmax (m := 8) (by omega) (by omega) [C'.f 0, x, C'.f 4, C'.f 5, C'.f 6, v, C'.f 2, C'.f 1] rfl
          (by simp [hx_notC, hv_notC, hCx, hCv_ne, C'.inj.eq_iff, hvx, hvx.symm])
          (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨hx0.symm, hx4, hC'adj 4, hC'adj 5, hc4.symm, hc0, (hC'adj 1).symm⟩) ((hC'adj 0).symm)) id
      · exact absurd (no_cycle_chain_s3 G hmax (m := 9) (by omega) (by omega) [C'.f 2, x, C'.f 4, C'.f 3, v, C'.f 5, C'.f 6, C'.f 0, C'.f 1] rfl
          (by simp [hx_notC, hv_notC, hCx, hCv_ne, C'.inj.eq_iff, hvx, hvx.symm])
          (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨hx2.symm, hx4, (hC'adj 3).symm, hc0.symm, hc2, hC'adj 5, hC'adj 6, hC'adj 0⟩) (hC'adj 1)) id
      · exact absurd (no_cycle_chain_s3 G hmax (m := 9) (by omega) (by omega) [C'.f 0, C'.f 1, v, C'.f 6, C'.f 5, C'.f 4, C'.f 3, C'.f 2, x] rfl
          (by simp [hx_notC, hv_notC, hCx, hCv_ne, C'.inj.eq_iff, hvx, hvx.symm])
          (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨hC'adj 0, hc4.symm, hc2, (hC'adj 5).symm, (hC'adj 4).symm, (hC'adj 3).symm, (hC'adj 2).symm, hx2.symm⟩) (hx0)) id
      · exact absurd (no_cycle_chain_s3 G hmax (m := 8) (by omega) (by omega) [C'.f 0, x, C'.f 4, C'.f 3, C'.f 2, v, C'.f 5, C'.f 6] rfl
          (by simp [hx_notC, hv_notC, hCx, hCv_ne, C'.inj.eq_iff, hvx, hvx.symm])
          (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨hx0.symm, hx4, (hC'adj 3).symm, (hC'adj 2).symm, hc4.symm, hc0, hC'adj 5⟩) (hC'adj 6)) id
      · exact absurd (no_cycle_chain_s3 G hmax (m := 9) (by omega) (by omega) [C'.f 0, x, C'.f 2, C'.f 1, v, C'.f 3, C'.f 4, C'.f 5, C'.f 6] rfl
          (by simp [hx_notC, hv_notC, hCx, hCv_ne, C'.inj.eq_iff, hvx, hvx.symm])
          (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨hx0.symm, hx2, (hC'adj 1).symm, hc2.symm, hc4, hC'adj 3, hC'adj 4, hC'adj 5⟩) (hC'adj 6)) id
    have hsub : ({x, y, w} : Finset V) ⊆ G.neighborFinset (C'.f 0) ∩ (Finset.univ \ C'.verts) := fun t ht => by
      simp at ht; rcases ht with htx | hty | htw
      · exact htx ▸ Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hx0.symm, (by rw [hCv]; exact hxR)⟩
      · exact hty ▸ Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (hmust0 y hyR hyx hyz).symm, (by rw [hCv]; exact hyR)⟩
      · exact htw ▸ Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (hmust0 w hwR hwx hwz).symm, (by rw [hCv]; exact hwR)⟩
    have hc3 : ({x, y, w} : Finset V).card = 3 := by rw [Finset.card_insert_of_notMem (by simp [hyx.symm, hwx.symm]), Finset.card_pair hwy.symm]
    have := Finset.card_le_card hsub; have := deg_R_le_two_of_deg_le_4 G hle4 C' 0; omega

/-- Ultra-fast traceability from a spanning nodup `L.IsChain G.Adj`. -/
private lemma isTraceable_chain_s3 [Nontrivial V] (G : SimpleGraph V)
    (L : List V) (hlen : L.length = Fintype.card V) (hnd : L.Nodup) (hch : L.IsChain G.Adj) :
    IsTraceable G :=
  isTraceable_of_fin_path_s3 G hlen (fun i => L.get i)
    (List.nodup_iff_injective_get.mp hnd)
    (fun k => by have h1 := List.isChain_iff_getElem.mp hch k.val (by omega); simp only [List.get_eq_getElem]; exact h1)

private lemma indep3_fin8_cases : ∀ a b c : Fin 8,
    2 ≤ cycDistU 8 a.1 b.1 → 2 ≤ cycDistU 8 a.1 c.1 → 2 ≤ cycDistU 8 b.1 c.1 →
    ∃ r : Fin 8,
      ((r ∈ ({a, b, c} : Finset (Fin 8)) ∧
        (⟨(r.val + 2) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) ∈ ({a, b, c} : Finset (Fin 8)) ∧
        (⟨(r.val + 4) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) ∈ ({a, b, c} : Finset (Fin 8))) ∨
       (r ∈ ({a, b, c} : Finset (Fin 8)) ∧
        (⟨(r.val + 2) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) ∈ ({a, b, c} : Finset (Fin 8)) ∧
        (⟨(r.val + 5) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) ∈ ({a, b, c} : Finset (Fin 8)))) := by
  decide

private lemma fin8_consec_of_lt2 : ∀ i j : Fin 8, i ≠ j → cycDistU 8 i.1 j.1 < 2 →
    nextIdx i = j ∨ nextIdx j = i := by
  decide

private lemma indep4_fin8_cases (A : Finset (Fin 8)) (h4 : A.card = 4)
    (hind : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 2 ≤ cycDistU 8 i.1 j.1) :
    A = {0, 2, 4, 6} ∨ A = {1, 3, 5, 7} := by
  have hcheck : ∀ S : Finset (Fin 8), S.card = 4 → (∀ i ∈ S, ∀ j ∈ S, i ≠ j → 2 ≤ cycDistU 8 i.1 j.1) →
      S = {0, 2, 4, 6} ∨ S = {1, 3, 5, 7} := by
    intro S hS hSi
    have hno : ∀ i : Fin 8, ¬ (i ∈ S ∧ nextIdx i ∈ S) := fun i ⟨h1, h2⟩ => by
      have hne : i ≠ nextIdx i := by fin_cases i <;> decide
      have hd := hSi i h1 (nextIdx i) h2 hne
      fin_cases i <;> simp [nextIdx, cycDistU] at hd
    have hpair : ∀ a b : Fin 8, nextIdx a = b → (S ∩ {a, b}).card ≤ 1 := fun a b hab =>
      Finset.card_le_one.mpr fun u hu v hv => by
        have hu2 := (Finset.mem_inter.mp hu).2; have hv2 := (Finset.mem_inter.mp hv).2; simp at hu2 hv2
        rcases hu2 with hua | hub <;> rcases hv2 with hva | hvb
        · exact hua.trans hva.symm
        · exact absurd ⟨hua ▸ (Finset.mem_inter.mp hu).1, hab.symm ▸ (hvb ▸ (Finset.mem_inter.mp hv).1)⟩ (hno a)
        · exact absurd ⟨hva ▸ (Finset.mem_inter.mp hv).1, hab.symm ▸ (hub ▸ (Finset.mem_inter.mp hu).1)⟩ (hno a)
        · exact hub.trans hvb.symm
    have hev : ∀ k : Fin 8, (k ∈ S → (⟨(k.val + 2) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) ∈ S) := by
      -- In fact: `S` hits EVERY adjacent pair `{a, nextIdx a}` AT LEAST ONCE (since 4 disjoint pairs cover `Fin 8` and `|S| = 4`, each pair has `≤ 1`, hence `= 1`!)!
      intro k hk
      have hkp : nextIdx k ∉ S := fun h => hno k ⟨hk, h⟩
      have hcov : ∀ a b c d e f g h : Fin 8,
          nextIdx a = b → nextIdx c = d → nextIdx e = f → nextIdx g = h →
          ({a, b, c, d, e, f, g, h} : Finset (Fin 8)) = Finset.univ →
          (S ∩ {a, b}).card = 1 := by
        intro a b c d e f g h hab hcd hef hgh huniv
        have h1 := hpair a b hab; have h2 := hpair c d hcd; have h3 := hpair e f hef; have h4' := hpair g h hgh
        have hsub : S ⊆ (S ∩ {a, b}) ∪ (S ∩ {c, d}) ∪ (S ∩ {e, f}) ∪ (S ∩ {g, h}) := fun t ht => by
          have htU : t ∈ ({a, b, c, d, e, f, g, h} : Finset (Fin 8)) := by rw [huniv]; exact Finset.mem_univ t
          simp at htU ⊢; rcases htU with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ht]
        have hc := Finset.card_le_card hsub
        have hu1 := Finset.card_union_le ((S ∩ {a, b}) ∪ (S ∩ {c, d}) ∪ (S ∩ {e, f})) (S ∩ {g, h})
        have hu2 := Finset.card_union_le ((S ∩ {a, b}) ∪ (S ∩ {c, d})) (S ∩ {e, f})
        have hu3 := Finset.card_union_le (S ∩ {a, b}) (S ∩ {c, d})
        omega
      have hhit : (S ∩ {nextIdx k, ⟨(k.val + 2) % 8, Nat.mod_lt _ (by omega)⟩}).card = 1 := by
        fin_cases k
        · exact hcov 1 2 3 4 5 6 7 0 rfl rfl rfl rfl (by decide)
        · exact hcov 2 3 4 5 6 7 0 1 rfl rfl rfl rfl (by decide)
        · exact hcov 3 4 5 6 7 0 1 2 rfl rfl rfl rfl (by decide)
        · exact hcov 4 5 6 7 0 1 2 3 rfl rfl rfl rfl (by decide)
        · exact hcov 5 6 7 0 1 2 3 4 rfl rfl rfl rfl (by decide)
        · exact hcov 6 7 0 1 2 3 4 5 rfl rfl rfl rfl (by decide)
        · exact hcov 7 0 1 2 3 4 5 6 rfl rfl rfl rfl (by decide)
        · exact hcov 0 1 2 3 4 5 6 7 rfl rfl rfl rfl (by decide)
      obtain ⟨t, ht⟩ := Finset.card_pos.mp (by omega : 0 < (S ∩ {nextIdx k, ⟨(k.val + 2) % 8, Nat.mod_lt _ (by omega)⟩}).card)
      have ht1 := (Finset.mem_inter.mp ht).1; have ht2 := (Finset.mem_inter.mp ht).2
      simp at ht2; rcases ht2 with rfl | rfl
      · exact absurd ht1 hkp
      · exact ht1
    by_cases h0 : (0 : Fin 8) ∈ S
    · left
      have h2 : (2 : Fin 8) ∈ S := hev 0 h0
      have h4' : (4 : Fin 8) ∈ S := hev 2 h2
      have h6 : (6 : Fin 8) ∈ S := hev 4 h4'
      have h4e : ({0, 2, 4, 6} : Finset (Fin 8)).card = 4 := by decide
      exact (Finset.eq_of_subset_of_card_le (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl | rfl <;> assumption)
        (by omega)).symm
    · right
      have h1 : (1 : Fin 8) ∈ S := by
        have h01 : (S ∩ {0, 1}).card = 1 := by
          have h1 := hpair 0 1 rfl; have h2 := hpair 2 3 rfl; have h3 := hpair 4 5 rfl; have h4' := hpair 6 7 rfl
          have hsub : S ⊆ (S ∩ {0, 1}) ∪ (S ∩ {2, 3}) ∪ (S ∩ {4, 5}) ∪ (S ∩ {6, 7}) := fun t ht => by
            fin_cases t <;> simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, ht, true_and] <;> decide
          have hc := Finset.card_le_card hsub
          have hu1 := Finset.card_union_le ((S ∩ {0, 1}) ∪ (S ∩ {2, 3}) ∪ (S ∩ {4, 5})) (S ∩ {6, 7})
          have hu2 := Finset.card_union_le ((S ∩ {0, 1}) ∪ (S ∩ {2, 3})) (S ∩ {4, 5})
          have hu3 := Finset.card_union_le (S ∩ {0, 1}) (S ∩ {2, 3})
          omega
        obtain ⟨t, ht⟩ := Finset.card_pos.mp (by omega : 0 < (S ∩ {0, 1}).card)
        have ht1 := (Finset.mem_inter.mp ht).1; have ht2 := (Finset.mem_inter.mp ht).2
        simp at ht2
        rcases ht2 with rfl | rfl
        · exact absurd ht1 h0
        · exact ht1
      have h3 : (3 : Fin 8) ∈ S := hev 1 h1
      have h5 : (5 : Fin 8) ∈ S := hev 3 h3
      have h7 : (7 : Fin 8) ∈ S := hev 5 h5
      have h4o : ({1, 3, 5, 7} : Finset (Fin 8)).card = 4 := by decide
      exact (Finset.eq_of_subset_of_card_le (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl | rfl <;> assumption)
        (by omega)).symm
  exact hcheck A h4 hind

/-- Helper for `C_8`: if `u ≠ v ∈ R`, `u ~ C.f 0`, `u ~ C.f 2`, `v ~ C.f 1`, then any `j ∈ A(v) \ {1}` MUST be `5`! -/
private lemma c8_d2_forbid_0 (G : SimpleGraph V)
    (C : CycleVec G 8) (hmax : ∀ ℓ', 8 < ℓ' → IsEmpty (CycleVec G ℓ'))
    {u v : V} (hu : u ∉ C.verts) (hv : v ∉ C.verts) (huv : u ≠ v)
    (hu0 : G.Adj u (C.f 0)) (hu2 : G.Adj u (C.f 2)) (hv1 : G.Adj v (C.f 1))
    {j : Fin 8} (hvj : G.Adj v (C.f j)) (hj1 : j ≠ 1) : j = 5 := by
  have huC : ∀ k : Fin 8, u ≠ C.f k := fun k h => hu (h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
  have hvC : ∀ k : Fin 8, v ≠ C.f k := fun k h => hv (h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
  have hCu : ∀ k : Fin 8, C.f k ≠ u := fun k => (huC k).symm
  have hCv : ∀ k : Fin 8, C.f k ≠ v := fun k => (hvC k).symm
  have hnd9 : ∀ L : List V, (hl : L.length = 9) → L.Nodup → L.IsChain G.Adj →
      G.Adj (L.getLast (List.ne_nil_of_length_pos (by rw [hl]; decide))) (L.head (List.ne_nil_of_length_pos (by rw [hl]; decide))) → False :=
    fun L hl hnd hch hw => no_cycle_chain_s3 G hmax (m := 9) (by omega) (by omega) L hl hnd hch hw
  have hnd10 : ∀ L : List V, (hl : L.length = 10) → L.Nodup → L.IsChain G.Adj →
      G.Adj (L.getLast (List.ne_nil_of_length_pos (by rw [hl]; decide))) (L.head (List.ne_nil_of_length_pos (by rw [hl]; decide))) → False :=
    fun L hl hnd hch hw => no_cycle_chain_s3 G hmax (m := 10) (by omega) (by omega) L hl hnd hch hw
  fin_cases j
  · exact absurd (longest_cycle_same_out_dist_ge2 C hmax hv (by decide) hvj hv1) (by decide)
  · exact absurd rfl hj1
  · exact absurd (longest_cycle_same_out_dist_ge2 C hmax hv (by decide) hvj hv1) (by decide)
  · exact absurd (hnd10 [C.f 0, u, C.f 2, C.f 1, v, C.f 3, C.f 4, C.f 5, C.f 6, C.f 7] rfl
      (by simp [huC, hvC, hCu, hCv, C.inj.eq_iff, huv])
      (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨hu0.symm, hu2, (C.adj 1).symm, hv1.symm, hvj, C.adj 3, C.adj 4, C.adj 5, C.adj 6⟩)
      (C.adj 7)) id
  · exact absurd (hnd9 [C.f 2, u, C.f 0, C.f 7, C.f 6, C.f 5, C.f 4, v, C.f 1] rfl
      (by simp [huC, hvC, hCu, hCv, C.inj.eq_iff, huv])
      (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨hu2.symm, hu0, (C.adj 7).symm, (C.adj 6).symm, (C.adj 5).symm, (C.adj 4).symm, hvj.symm, hv1⟩)
      (C.adj 1)) id
  · rfl
  · exact absurd (hnd9 [C.f 0, u, C.f 2, C.f 3, C.f 4, C.f 5, C.f 6, v, C.f 1] rfl
      (by simp [huC, hvC, hCu, hCv, C.inj.eq_iff, huv])
      (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨hu0.symm, hu2, C.adj 2, C.adj 3, C.adj 4, C.adj 5, hvj.symm, hv1⟩)
      (C.adj 0).symm) id
  · exact absurd (hnd10 [C.f 2, u, C.f 0, C.f 1, v, C.f 7, C.f 6, C.f 5, C.f 4, C.f 3] rfl
      (by simp [huC, hvC, hCu, hCv, C.inj.eq_iff, huv])
      (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨hu2.symm, hu0, C.adj 0, hv1.symm, hvj, (C.adj 6).symm, (C.adj 5).symm, (C.adj 4).symm, (C.adj 3).symm⟩)
      (C.adj 2).symm) id

/-- Subcase 8C (`n = 11, ℓ = 8`, `R = {x, y, w}` independent) when `A(x) ⊇ {0, 2, 4}`. -/
private lemma n11_ell8_indep_fam1 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v) (hle4 : ∀ v : V, G.degree v ≤ 4)
    (htough : IsOneTough (JoinK1 G)) (hn11 : Fintype.card V = 11)
    (C : CycleVec G 8) (hmax : ∀ ℓ', 8 < ℓ' → IsEmpty (CycleVec G ℓ'))
    {x y w : V} (hxR : x ∈ Finset.univ \ C.verts) (hyR : y ∈ Finset.univ \ C.verts) (hwR : w ∈ Finset.univ \ C.verts)
    (hxy : x ≠ y) (hxw : x ≠ w) (hyw : y ≠ w)
    (hR_eq : Finset.univ \ C.verts = {x, y, w})
    (hR_ind : ∀ u ∈ Finset.univ \ C.verts, ∀ v ∈ Finset.univ \ C.verts, ¬ G.Adj u v)
    (hxz : x ≠ z) (hyz : y ≠ z)
    (hx0 : G.Adj x (C.f 0)) (hx2 : G.Adj x (C.f 2)) (hx4 : G.Adj x (C.f 4))
    (hdeg_w : 2 ≤ G.degree w) : False := by
  let R := Finset.univ \ C.verts
  have hx_notC : x ∉ C.verts := (Finset.mem_sdiff.mp hxR).2
  have hy_notC : y ∉ C.verts := (Finset.mem_sdiff.mp hyR).2
  have hw_notC : w ∉ C.verts := (Finset.mem_sdiff.mp hwR).2
  have hxC : ∀ k : Fin 8, x ≠ C.f k := fun k h => hx_notC (h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
  have hyC : ∀ k : Fin 8, y ≠ C.f k := fun k h => hy_notC (h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
  have hwC : ∀ k : Fin 8, w ≠ C.f k := fun k h => hw_notC (h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
  have hCx : ∀ k : Fin 8, C.f k ≠ x := fun k => (hxC k).symm
  have hCy : ∀ k : Fin 8, C.f k ≠ y := fun k => (hyC k).symm
  have hCw : ∀ k : Fin 8, C.f k ≠ w := fun k => (hwC k).symm
  let A : V → Finset (Fin 8) := fun v => Finset.univ.filter (fun i : Fin 8 => G.Adj v (C.f i))
  have hA_card : ∀ v ∈ R, (A v).card = G.degree v := fun v hv => by
    rw [← G.card_neighborFinset_eq_degree]
    have hEq : (A v).image C.f = G.neighborFinset v := by
      ext t; simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨i, hvi, rfl⟩; exact hvi
      · intro hvt
        have htC : t ∈ C.verts := by by_contra hnc; exact hR_ind v hv t (Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, hnc⟩) hvt
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp htC; exact ⟨i, hvt, rfl⟩
    rw [← hEq, Finset.card_image_of_injective _ C.inj]
  have hAy_ge3 : 3 ≤ (A y).card := by rw [hA_card y hyR]; exact hrest y hyz
  have hAw_ge2 : 2 ≤ (A w).card := by rw [hA_card w hwR]; exact hdeg_w
  -- By `c8_d2_forbid_0` on `{0, 2}` and `{2, 4}`: `1 ∉ A(y)` and `3 ∉ A(y)`!
  have hy_not1 : ¬ G.Adj y (C.f 1) := fun hy1 => by
    have hsub : A y ⊆ {1, 5} := fun j hj => by
      by_cases hj1 : j = 1; · simp [hj1]
      · simp [c8_d2_forbid_0 G C hmax hx_notC hy_notC hxy hx0 hx2 hy1 (Finset.mem_filter.mp hj).2 hj1]
    have := (Finset.card_le_card hsub).trans Finset.card_le_two; omega
  have hy_not3 : ¬ G.Adj y (C.f 3) := fun hy3 => by
    let C2 := rotCycle_s3 C 2
    have hC2v : C2.verts = C.verts := rotCycle_verts_s3 C 2
    have hsub : A y ⊆ {3, 7} := fun j hj => by
      by_cases hj3 : j = 3; · simp [hj3]
      · have hj' := c8_d2_forbid_0 G C2 hmax (by rw [hC2v]; exact hx_notC) (by rw [hC2v]; exact hy_notC) hxy (by dsimp only [C2, rotCycle_s3]; exact hx2) (by dsimp only [C2, rotCycle_s3]; exact hx4) (by dsimp only [C2, rotCycle_s3]; exact hy3)
          (j := ⟨(j.val + 6) % 8, Nat.mod_lt _ (by omega)⟩)
          (by dsimp only [C2, rotCycle_s3]; convert (Finset.mem_filter.mp hj).2 using 2; ext; dsimp only; omega)
          (fun h => hj3 (by have := congrArg Fin.val h; dsimp only at this; ext; omega))
        have hval := congrArg Fin.val hj'; dsimp only at hval
        have hj7 : j = 7 := by ext; omega
        simp [hj7]
    have := (Finset.card_le_card hsub).trans Finset.card_le_two; omega
  -- `5 ∉ A(y)` and `7 ∉ A(y)`!
  have hy_not5 : ¬ G.Adj y (C.f 5) := fun hy5 => by
    have hy_n4 : ¬ G.Adj y (C.f 4) := fun h => by have := longest_cycle_same_out_dist_ge2 C hmax hy_notC (by decide) h hy5; unfold cycDistU at this; omega
    have hy_n6 : ¬ G.Adj y (C.f 6) := fun h => by have := longest_cycle_same_out_dist_ge2 C hmax hy_notC (by decide) hy5 h; unfold cycDistU at this; omega
    have hy2 : G.Adj y (C.f 2) := by
      by_contra hn2
      have hsub : A y ⊆ {0, 5, 7} := fun j hj => by have hyj := (Finset.mem_filter.mp hj).2; fin_cases j <;> first | decide | exact absurd hyj hy_not1 | exact absurd hyj hn2 | exact absurd hyj hy_not3 | exact absurd hyj hy_n4 | exact absurd hyj hy_n6
      have h07 : ¬ ((0 : Fin 8) ∈ A y ∧ (7 : Fin 8) ∈ A y) := fun ⟨h0, h7⟩ => by
        have := longest_cycle_same_out_dist_ge2 C hmax hy_notC (by decide) (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp h7).2
        unfold cycDistU at this; omega
      by_cases h0 : (0 : Fin 8) ∈ A y
      · have hs : A y ⊆ {0, 5} := fun j hj => by have := hsub hj; simp at this; rcases this with rfl | rfl | rfl; simp; simp; exact absurd ⟨h0, hj⟩ h07
        have := (Finset.card_le_card hs).trans Finset.card_le_two; omega
      · have hs : A y ⊆ {5, 7} := fun j hj => by have := hsub hj; simp at this; rcases this with rfl | rfl | rfl; exact absurd hj h0; simp; simp
        have := (Finset.card_le_card hs).trans Finset.card_le_two; omega
    exact no_cycle_chain_s3 G hmax (m := 9) (by omega) (by omega) [C.f 0, x, C.f 4, C.f 3, C.f 2, y, C.f 5, C.f 6, C.f 7] rfl
      (by simp [hxC, hyC, hCx, hCy, C.inj.eq_iff, hxy])
      (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨hx0.symm, hx4, (C.adj 3).symm, (C.adj 2).symm, hy2.symm, hy5, C.adj 5, C.adj 6⟩)
      (C.adj 7)
  have hy_not7 : ¬ G.Adj y (C.f 7) := fun hy7 => by
    have hy_n0 : ¬ G.Adj y (C.f 0) := fun h => by have := longest_cycle_same_out_dist_ge2 C hmax hy_notC (by decide) h hy7; unfold cycDistU at this; omega
    have hy_n6 : ¬ G.Adj y (C.f 6) := fun h => by have := longest_cycle_same_out_dist_ge2 C hmax hy_notC (by decide) h hy7; unfold cycDistU at this; omega
    have hy2 : G.Adj y (C.f 2) := by
      by_contra hn2
      have hsub : A y ⊆ {4, 7} := fun j hj => by have hyj := (Finset.mem_filter.mp hj).2; fin_cases j <;> first | decide | exact absurd hyj hy_n0 | exact absurd hyj hy_not1 | exact absurd hyj hn2 | exact absurd hyj hy_not3 | exact absurd hyj hy_not5 | exact absurd hyj hy_n6
      have := (Finset.card_le_card hsub).trans Finset.card_le_two; omega
    exact no_cycle_chain_s3 G hmax (m := 9) (by omega) (by omega) [C.f 4, x, C.f 0, C.f 1, C.f 2, y, C.f 7, C.f 6, C.f 5] rfl
      (by simp [hxC, hyC, hCx, hCy, C.inj.eq_iff, hxy])
      (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨hx4.symm, hx0, C.adj 0, C.adj 1, hy2.symm, hy7, (C.adj 6).symm, (C.adj 5).symm⟩)
      (C.adj 4).symm
  -- Hence `A y ⊆ {0, 2, 4, 6}` (size `≥ 3`), and `A x ⊆ {0, 2, 4, 6}` (since `x ~ 0, 2, 4` forbids `1, 3, 5, 7`!)!
  have hAy_even : A y ⊆ {0, 2, 4, 6} := fun j hj => by have hyj := (Finset.mem_filter.mp hj).2; fin_cases j <;> first | decide | exact absurd hyj hy_not1 | exact absurd hyj hy_not3 | exact absurd hyj hy_not5 | exact absurd hyj hy_not7
  have hAx_even : A x ⊆ {0, 2, 4, 6} := fun j hj => by
    have hxj := (Finset.mem_filter.mp hj).2
    fin_cases j
    · simp
    · exact absurd (longest_cycle_same_out_dist_ge2 C hmax hx_notC (by decide) hx0 hxj) (by decide)
    · simp
    · exact absurd (longest_cycle_same_out_dist_ge2 C hmax hx_notC (by decide) hx2 hxj) (by decide)
    · simp
    · exact absurd (longest_cycle_same_out_dist_ge2 C hmax hx_notC (by decide) hx4 hxj) (by decide)
    · simp
    · exact absurd (longest_cycle_same_out_dist_ge2 C hmax hx_notC (by decide) hx0 hxj) (by decide)
  -- Helper: `¬ (w ~ 1 ∧ w ~ 5)` and `¬ (w ~ 3 ∧ w ~ 7)`!
  have hw_not15 : ¬ (G.Adj w (C.f 1) ∧ G.Adj w (C.f 5)) := fun ⟨hw1, hw5⟩ => by
    have hor : (G.Adj y (C.f 0) ∧ G.Adj y (C.f 4)) ∨ (G.Adj y (C.f 2) ∧ G.Adj y (C.f 6)) := by
      by_contra hnone; push Not at hnone
      have h04 : ¬ ((0 : Fin 8) ∈ A y ∧ (4 : Fin 8) ∈ A y) := fun ⟨h0, h4⟩ => hnone.1 (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp h4).2
      have h26 : ¬ ((2 : Fin 8) ∈ A y ∧ (6 : Fin 8) ∈ A y) := fun ⟨h2, h6⟩ => hnone.2 (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h6).2
      have hle2 : (A y).card ≤ 2 := by
        have h1 : (A y ∩ {0, 4}).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
          have ha2 := (Finset.mem_inter.mp ha).2; have hb2 := (Finset.mem_inter.mp hb).2
          simp at ha2 hb2; rcases ha2 with rfl | rfl <;> rcases hb2 with rfl | rfl
          · rfl
          · exact absurd ⟨(Finset.mem_inter.mp ha).1, (Finset.mem_inter.mp hb).1⟩ h04
          · exact absurd ⟨(Finset.mem_inter.mp hb).1, (Finset.mem_inter.mp ha).1⟩ h04
          · rfl
        have h2 : (A y ∩ {2, 6}).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
          have ha2 := (Finset.mem_inter.mp ha).2; have hb2 := (Finset.mem_inter.mp hb).2
          simp at ha2 hb2; rcases ha2 with rfl | rfl <;> rcases hb2 with rfl | rfl
          · rfl
          · exact absurd ⟨(Finset.mem_inter.mp ha).1, (Finset.mem_inter.mp hb).1⟩ h26
          · exact absurd ⟨(Finset.mem_inter.mp hb).1, (Finset.mem_inter.mp ha).1⟩ h26
          · rfl
        have hu : A y ⊆ (A y ∩ {0, 4}) ∪ (A y ∩ {2, 6}) := fun j hj => by
          have := hAy_even hj; simp at this; rcases this with rfl | rfl | rfl | rfl <;> simp [hj]
        have hu' := Finset.card_union_le (A y ∩ {0, 4}) (A y ∩ {2, 6}); have hc := Finset.card_le_card hu; omega
      omega
    rcases hor with ⟨hy0, hy4⟩ | ⟨hy2, hy6⟩
    · exact no_cycle_chain_s3 G hmax (m := 10) (by omega) (by omega) [C.f 0, C.f 7, C.f 6, C.f 5, w, C.f 1, C.f 2, x, C.f 4, y] rfl
        (by simp [hxC, hyC, hwC, hCx, hCy, hCw, C.inj.eq_iff, hxy, hxw, hyw, hxy.symm, hxw.symm, hyw.symm])
        (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C.adj 7).symm, (C.adj 6).symm, (C.adj 5).symm, hw5.symm, hw1, C.adj 1, hx2.symm, hx4, hy4.symm⟩)
        hy0
    · exact no_cycle_chain_s3 G hmax (m := 10) (by omega) (by omega) [C.f 0, C.f 1, w, C.f 5, C.f 6, y, C.f 2, C.f 3, C.f 4, x] rfl
        (by simp [hxC, hyC, hwC, hCx, hCy, hCw, C.inj.eq_iff, hxy, hxw, hyw, hxy.symm, hxw.symm, hyw.symm])
        (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨C.adj 0, hw1.symm, hw5, C.adj 5, hy6.symm, hy2, C.adj 2, C.adj 3, hx4.symm⟩)
        hx0
  have hw_not37 : ¬ (G.Adj w (C.f 3) ∧ G.Adj w (C.f 7)) := fun ⟨hw3, hw7⟩ => by
    have hor : (G.Adj y (C.f 0) ∧ G.Adj y (C.f 4)) ∨ (G.Adj y (C.f 2) ∧ G.Adj y (C.f 6)) := by
      by_contra hnone; push Not at hnone
      have h04 : ¬ ((0 : Fin 8) ∈ A y ∧ (4 : Fin 8) ∈ A y) := fun ⟨h0, h4⟩ => hnone.1 (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp h4).2
      have h26 : ¬ ((2 : Fin 8) ∈ A y ∧ (6 : Fin 8) ∈ A y) := fun ⟨h2, h6⟩ => hnone.2 (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h6).2
      have hle2 : (A y).card ≤ 2 := by
        have h1 : (A y ∩ {0, 4}).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
          have ha2 := (Finset.mem_inter.mp ha).2; have hb2 := (Finset.mem_inter.mp hb).2
          simp at ha2 hb2; rcases ha2 with rfl | rfl <;> rcases hb2 with rfl | rfl
          · rfl
          · exact absurd ⟨(Finset.mem_inter.mp ha).1, (Finset.mem_inter.mp hb).1⟩ h04
          · exact absurd ⟨(Finset.mem_inter.mp hb).1, (Finset.mem_inter.mp ha).1⟩ h04
          · rfl
        have h2 : (A y ∩ {2, 6}).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
          have ha2 := (Finset.mem_inter.mp ha).2; have hb2 := (Finset.mem_inter.mp hb).2
          simp at ha2 hb2; rcases ha2 with rfl | rfl <;> rcases hb2 with rfl | rfl
          · rfl
          · exact absurd ⟨(Finset.mem_inter.mp ha).1, (Finset.mem_inter.mp hb).1⟩ h26
          · exact absurd ⟨(Finset.mem_inter.mp hb).1, (Finset.mem_inter.mp ha).1⟩ h26
          · rfl
        have hu : A y ⊆ (A y ∩ {0, 4}) ∪ (A y ∩ {2, 6}) := fun j hj => by
          have := hAy_even hj; simp at this; rcases this with rfl | rfl | rfl | rfl <;> simp [hj]
        have hu' := Finset.card_union_le (A y ∩ {0, 4}) (A y ∩ {2, 6}); have hc := Finset.card_le_card hu; omega
      omega
    rcases hor with ⟨hy0, hy4⟩ | ⟨hy2, hy6⟩
    · exact no_cycle_chain_s3 G hmax (m := 10) (by omega) (by omega) [C.f 4, C.f 5, C.f 6, C.f 7, w, C.f 3, C.f 2, x, C.f 0, y] rfl
        (by simp [hxC, hyC, hwC, hCx, hCy, hCw, C.inj.eq_iff, hxy, hxw, hyw, hxy.symm, hxw.symm, hyw.symm])
        (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨C.adj 4, C.adj 5, C.adj 6, hw7.symm, hw3, (C.adj 2).symm, hx2.symm, hx0, hy0.symm⟩)
        hy4
    · exact no_cycle_chain_s3 G hmax (m := 10) (by omega) (by omega) [C.f 4, C.f 3, w, C.f 7, C.f 6, y, C.f 2, C.f 1, C.f 0, x] rfl
        (by simp [hxC, hyC, hwC, hCx, hCy, hCw, C.inj.eq_iff, hxy, hxw, hyw, hxy.symm, hxw.symm, hyw.symm])
        (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C.adj 3).symm, hw3.symm, hw7, (C.adj 6).symm, hy6.symm, hy2, (C.adj 1).symm, (C.adj 0).symm, hx0.symm⟩)
        hx4
  -- Therefore `1 ∉ A(w)` and `3 ∉ A(w)`!
  have hw_not1 : ¬ G.Adj w (C.f 1) := fun hw1 => by
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by have h1 : (1 : Fin 8) ∈ A w := Finset.mem_filter.mpr ⟨Finset.mem_univ 1, hw1⟩; rw [Finset.card_erase_of_mem h1]; omega : 0 < ((A w).erase 1).card)
    have hj1 : j ≠ 1 := (Finset.mem_erase.mp hj).1
    have hwj : G.Adj w (C.f j) := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
    have hj5 : j = 5 := c8_d2_forbid_0 G C hmax hx_notC hw_notC hxw hx0 hx2 hw1 hwj hj1
    exact hw_not15 ⟨hw1, hj5 ▸ hwj⟩
  have hw_not3 : ¬ G.Adj w (C.f 3) := fun hw3 => by
    let C2 := rotCycle_s3 C 2
    have hC2v : C2.verts = C.verts := rotCycle_verts_s3 C 2
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by have h3 : (3 : Fin 8) ∈ A w := Finset.mem_filter.mpr ⟨Finset.mem_univ 3, hw3⟩; rw [Finset.card_erase_of_mem h3]; omega : 0 < ((A w).erase 3).card)
    have hj3 : j ≠ 3 := (Finset.mem_erase.mp hj).1
    have hwj : G.Adj w (C.f j) := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
    have hj' := c8_d2_forbid_0 G C2 hmax (by rw [hC2v]; exact hx_notC) (by rw [hC2v]; exact hw_notC) hxw (by dsimp only [C2, rotCycle_s3]; exact hx2) (by dsimp only [C2, rotCycle_s3]; exact hx4) (by dsimp only [C2, rotCycle_s3]; exact hw3)
      (j := ⟨(j.val + 6) % 8, Nat.mod_lt _ (by omega)⟩)
      (by dsimp only [C2, rotCycle_s3]; convert hwj using 2; ext; dsimp only; omega)
      (fun h => hj3 (by have := congrArg Fin.val h; dsimp only at this; ext; omega))
    have hval := congrArg Fin.val hj'; dsimp only at hval
    have hj7 : j = 7 := by ext; omega
    exact hw_not37 ⟨hw3, hj7 ▸ hwj⟩
  -- Check whether `A w ⊆ {0, 2, 4, 6}`!
  by_cases hw_even : A w ⊆ {0, 2, 4, 6}
  · -- ALL of `x, y, w` attach ONLY inside `{0, 2, 4, 6}`!
    -- Every pair `{i, j} ⊆ {0, 2, 4, 6}` (`i ≠ j`) lies in `A x`, `A y`, or `A w`!
    have hno3 : ∀ c : Fin 8, ¬ (c ∈ A x ∧ c ∈ A y ∧ c ∈ A w) := fun c ⟨h1, h2, h3⟩ => by
      have hsub : ({x, y, w} : Finset V) ⊆ G.neighborFinset (C.f c) ∩ R := fun t ht => by
        simp at ht; rcases ht with rfl | rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp h1).2.symm, hxR⟩
        · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp h2).2.symm, hyR⟩
        · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp h3).2.symm, hwR⟩
      have hc3 : ({x, y, w} : Finset V).card = 3 := by rw [Finset.card_insert_of_notMem (by simp [hxy, hxw]), Finset.card_pair hyw]
      have hle := Finset.card_le_card hsub; have h2' := deg_R_le_two_of_deg_le_4 G hle4 C c; change (G.neighborFinset (C.f c) ∩ R).card ≤ 2 at h2'; omega
    have hpair_cov : ∀ i ∈ ({0, 2, 4, 6} : Finset (Fin 8)), ∀ j ∈ ({0, 2, 4, 6} : Finset (Fin 8)), i ≠ j →
        ∃ r ∈ ({x, y, w} : Finset V), G.Adj r (C.f i) ∧ G.Adj r (C.f j) := by
      intro i hi j hj hij
      by_cases hxij : i ∈ A x ∧ j ∈ A x
      · exact ⟨x, by simp, (Finset.mem_filter.mp hxij.1).2, (Finset.mem_filter.mp hxij.2).2⟩
      · by_cases hyij : i ∈ A y ∧ j ∈ A y
        · exact ⟨y, by simp, (Finset.mem_filter.mp hyij.1).2, (Finset.mem_filter.mp hyij.2).2⟩
        · -- `A x` misses at most 1 of `{0,2,4,6}` (so misses `i` or `j`); `A y` misses at most 1 (so misses `i` or `j`)!
          -- Neither can miss the SAME vertex `k` (else `A x = A y = {0,2,4,6} \ {k}`, forcing `A w ⊆ {k}`, contradicting `|A w| ≥ 2`)!
          -- Therefore WLOG `A x` misses `i` and `A y` misses `j` → the other 2 elements of `{0,2,4,6}` are in `A x ∩ A y`, so `A w ⊆ {i, j}` with `|A w| ≥ 2` → `A w = {i, j}`!
          have hAx_ge3 : 3 ≤ (A x).card := by rw [hA_card x hxR]; exact hrest x hxz
          have hmiss : ∀ S : Finset (Fin 8), S ⊆ {0, 2, 4, 6} → 3 ≤ S.card → ∀ a ∈ ({0, 2, 4, 6} : Finset (Fin 8)), ∀ b ∈ ({0, 2, 4, 6} : Finset (Fin 8)), a ≠ b → a ∈ S ∨ b ∈ S := by
            intro S hS hSc a ha b hb hab
            by_contra hnone; push Not at hnone
            have hsub : S ⊆ (({0, 2, 4, 6} : Finset (Fin 8)).erase a).erase b := fun t ht =>
              Finset.mem_erase.mpr ⟨fun h => hnone.2 (h ▸ ht), Finset.mem_erase.mpr ⟨fun h => hnone.1 (h ▸ ht), hS ht⟩⟩
            have h4 : ({0, 2, 4, 6} : Finset (Fin 8)).card = 4 := by decide
            have hle := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩), Finset.card_erase_of_mem ha, h4] at hle; omega
          have hxi_or_j := hmiss (A x) hAx_even hAx_ge3 i hi j hj hij
          have hyi_or_j := hmiss (A y) hAy_even hAy_ge3 i hi j hj hij
          have hAw_sub : A w ⊆ {i, j} := fun k hk => by
            have hk4 := hw_even hk
            by_contra hkij; simp at hkij
            have hkx : k ∈ A x := by
              by_cases hxi : i ∈ A x
              · have hxj : j ∉ A x := fun h => hxij ⟨hxi, h⟩
                exact (hmiss (A x) hAx_even hAx_ge3 k hk4 j hj hkij.2).resolve_right hxj
              · exact (hmiss (A x) hAx_even hAx_ge3 k hk4 i hi hkij.1).resolve_right hxi
            have hky : k ∈ A y := by
              by_cases hyi : i ∈ A y
              · have hyj : j ∉ A y := fun h => hyij ⟨hyi, h⟩
                exact (hmiss (A y) hAy_even hAy_ge3 k hk4 j hj hkij.2).resolve_right hyj
              · exact (hmiss (A y) hAy_even hAy_ge3 k hk4 i hi hkij.1).resolve_right hyi
            exact hno3 k ⟨hkx, hky, hk⟩
          have hAw_eq : A w = {i, j} := Finset.eq_of_subset_of_card_le hAw_sub (by rw [Finset.card_pair hij]; exact hAw_ge2)
          exact ⟨w, by simp, (Finset.mem_filter.mp (show i ∈ A w by rw [hAw_eq]; simp)).2,
                             (Finset.mem_filter.mp (show j ∈ A w by rw [hAw_eq]; simp)).2⟩
    -- Therefore `{C.f 1, C.f 3, C.f 5, C.f 7}` is an independent set of `G`!
    have hodd_ind : ∀ a b : Fin 8, a ∈ ({1, 3, 5, 7} : Finset (Fin 8)) → b ∈ ({1, 3, 5, 7} : Finset (Fin 8)) → ¬ G.Adj (C.f a) (C.f b) := by
      intro a b ha hb hab
      have hne : a ≠ b := fun h => G.loopless.irrefl (C.f a) (h ▸ hab)
      obtain ⟨i, hi4, hnext_i⟩ : ∃ i : Fin 8, i ∈ ({0, 2, 4, 6} : Finset (Fin 8)) ∧ nextIdx i = a := by
        fin_cases a <;> simp at ha
        · exact ⟨0, by decide, rfl⟩
        · exact ⟨2, by decide, rfl⟩
        · exact ⟨4, by decide, rfl⟩
        · exact ⟨6, by decide, rfl⟩
      obtain ⟨j, hj4, hnext_j⟩ : ∃ j : Fin 8, j ∈ ({0, 2, 4, 6} : Finset (Fin 8)) ∧ nextIdx j = b := by
        fin_cases b <;> simp at hb
        · exact ⟨0, by decide, rfl⟩
        · exact ⟨2, by decide, rfl⟩
        · exact ⟨4, by decide, rfl⟩
        · exact ⟨6, by decide, rfl⟩
      have hij : i ≠ j := fun h => hne (hnext_i.symm.trans ((congrArg nextIdx h).trans hnext_j))
      obtain ⟨r, hr3, hri, hrj⟩ := hpair_cov i hi4 j hj4 hij
      have hrR : r ∈ R := by simp at hr3; rcases hr3 with rfl | rfl | rfl <;> assumption
      have hr_notC : r ∉ C.verts := (Finset.mem_sdiff.mp hrR).2
      -- Standard `A^+` 9-cycle: rotate `C` by `i` so `i = 0, a = 1`, `j ∈ {2, 4, 6}, b = j + 1`!
      let C' := rotCycle_s3 C i
      have hC'v : C'.verts = C.verts := rotCycle_verts_s3 C i
      have hrC' : ∀ k : Fin 8, r ≠ C'.f k := fun k h => hr_notC (hC'v ▸ h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
      have hC'r : ∀ k : Fin 8, C'.f k ≠ r := fun k => (hrC' k).symm
      have hr0 : G.Adj r (C'.f 0) := by dsimp only [C', rotCycle_s3]; convert hri using 2; ext; simp [Nat.mod_eq_of_lt i.isLt]
      obtain ⟨j', hj'_eq⟩ : ∃ j' : Fin 8, j' = ⟨(j.val + 8 - i.val) % 8, Nat.mod_lt _ (by omega)⟩ := ⟨_, rfl⟩
      have hrj' : G.Adj r (C'.f j') := by dsimp only [C', rotCycle_s3]; convert hrj using 2; ext; rw [hj'_eq]; dsimp only; omega
      have h1_b : G.Adj (C'.f 1) (C'.f ⟨(j'.val + 1) % 8, Nat.mod_lt _ (by omega)⟩) := by
        dsimp only [C', rotCycle_s3]; convert hab using 2
        · ext; rw [← hnext_i]; simp [nextIdx]; omega
        · ext; rw [← hnext_j, hj'_eq]; simp [nextIdx]; omega
      have hj'_even : j' = 2 ∨ j' = 4 ∨ j' = 6 := by
        have hv : j'.val = (j.val + 8 - i.val) % 8 := congrArg Fin.val hj'_eq
        have hval : j'.val = 2 ∨ j'.val = 4 ∨ j'.val = 6 := by
          fin_cases i <;> fin_cases j <;> simp at hi4 hj4 hij hv <;> omega
        rcases hval with h | h | h
        · left; exact Fin.ext h
        · right; left; exact Fin.ext h
        · right; right; exact Fin.ext h
      rcases hj'_even with rfl | rfl | rfl
      · exact no_cycle_chain_s3 G hmax (m := 9) (by omega) (by omega) [C'.f 0, r, C'.f 2, C'.f 1, C'.f 3, C'.f 4, C'.f 5, C'.f 6, C'.f 7] rfl
          (by simp [hrC', hC'r, C'.inj.eq_iff])
          (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨hr0.symm, hrj', (C'.adj 1).symm, h1_b, C'.adj 3, C'.adj 4, C'.adj 5, C'.adj 6⟩)
          (C'.adj 7)
      · exact no_cycle_chain_s3 G hmax (m := 9) (by omega) (by omega) [C'.f 0, r, C'.f 4, C'.f 3, C'.f 2, C'.f 1, C'.f 5, C'.f 6, C'.f 7] rfl
          (by simp [hrC', hC'r, C'.inj.eq_iff])
          (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨hr0.symm, hrj', (C'.adj 3).symm, (C'.adj 2).symm, (C'.adj 1).symm, h1_b, C'.adj 5, C'.adj 6⟩)
          (C'.adj 7)
      · exact no_cycle_chain_s3 G hmax (m := 9) (by omega) (by omega) [C'.f 0, r, C'.f 6, C'.f 5, C'.f 4, C'.f 3, C'.f 2, C'.f 1, C'.f 7] rfl
          (by simp [hrC', hC'r, C'.inj.eq_iff])
          (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨hr0.symm, hrj', (C'.adj 5).symm, (C'.adj 4).symm, (C'.adj 3).symm, (C'.adj 2).symm, (C'.adj 1).symm, h1_b⟩)
          (C'.adj 7)
    -- Now `G - {C.f 0, C.f 2, C.f 4, C.f 6}` has 7 isolated vertices (`6` colors for `|S| = 4` → `S.card + 2 = 6`!)!
    let S : Finset V := {C.f 0, C.f 2, C.f 4, C.f 6}
    have hS4 : S.card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [C.inj.eq_iff]),
          Finset.card_insert_of_notMem (by simp [C.inj.eq_iff]),
          Finset.card_pair (by simp [C.inj.eq_iff])]
    let col : V → Fin (S.card + 2) := fun v =>
      if v = x then ⟨0, by omega⟩
      else if v = y then ⟨1, by omega⟩
      else if v = w then ⟨2, by omega⟩
      else if v = C.f 1 then ⟨3, by omega⟩
      else if v = C.f 3 then ⟨4, by omega⟩
      else ⟨5, by omega⟩
    exact not_oneTough_joinK1_of_col_s3 G htough S col
      (fun c => by
        have hc : c.val < 6 := by have := c.isLt; omega
        interval_cases hcv : c.val
        · exact ⟨x, by simp [S, hxC], by ext; simp [col, hcv]⟩
        · exact ⟨y, by simp [S, hyC], by ext; simp [col, hxy.symm, hcv]⟩
        · exact ⟨w, by simp [S, hwC], by ext; simp [col, hxw.symm, hyw.symm, hcv]⟩
        · exact ⟨C.f 1, by simp [S, C.inj.eq_iff], by ext; simp [col, hCx, hCy, hCw, hcv]⟩
        · exact ⟨C.f 3, by simp [S, C.inj.eq_iff], by ext; simp [col, hCx, hCy, hCw, C.inj.eq_iff, hcv]⟩
        · exact ⟨C.f 5, by simp [S, C.inj.eq_iff], by ext; simp [col, hCx, hCy, hCw, C.inj.eq_iff, hcv]⟩)
      (fun u v huS hvS huv => by
        exfalso
        -- Neither `u` nor `v` is in `S`, so both are in `{x, y, w, C.f 1, C.f 3, C.f 5, C.f 7}`, an INDEPENDENT SET!
        have hmem_odd : ∀ t : V, t ∉ S → t ∈ R ∨ t = C.f 1 ∨ t = C.f 3 ∨ t = C.f 5 ∨ t = C.f 7 := fun t htS => by
          by_cases htC : t ∈ C.verts
          · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp htC
            fin_cases k <;> simp [S] at htS ⊢
          · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, htC⟩)
        have hR_no_odd : ∀ r ∈ R, ∀ k ∈ ({1, 3, 5, 7} : Finset (Fin 8)), ¬ G.Adj r (C.f k) := fun r hr k hk hrk => by
          change r ∈ Finset.univ \ C.verts at hr; rw [hR_eq] at hr; simp at hr
          have hkA : k ∈ A r := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hrk⟩
          rcases hr with rfl | rfl | rfl
          · have := hAx_even hkA; fin_cases k <;> simp at hk this
          · have := hAy_even hkA; fin_cases k <;> simp at hk this
          · have := hw_even hkA; fin_cases k <;> simp at hk this
        rcases hmem_odd u huS with huR | rfl | rfl | rfl | rfl <;> rcases hmem_odd v hvS with hvR | rfl | rfl | rfl | rfl
        · exact hR_ind u huR v hvR huv
        · exact hR_no_odd u huR 1 (by decide) huv
        · exact hR_no_odd u huR 3 (by decide) huv
        · exact hR_no_odd u huR 5 (by decide) huv
        · exact hR_no_odd u huR 7 (by decide) huv
        · exact hR_no_odd v hvR 1 (by decide) huv.symm
        · exact hodd_ind 1 1 (by decide) (by decide) huv
        · exact hodd_ind 1 3 (by decide) (by decide) huv
        · exact hodd_ind 1 5 (by decide) (by decide) huv
        · exact hodd_ind 1 7 (by decide) (by decide) huv
        · exact hR_no_odd v hvR 3 (by decide) huv.symm
        · exact hodd_ind 3 1 (by decide) (by decide) huv
        · exact hodd_ind 3 3 (by decide) (by decide) huv
        · exact hodd_ind 3 5 (by decide) (by decide) huv
        · exact hodd_ind 3 7 (by decide) (by decide) huv
        · exact hR_no_odd v hvR 5 (by decide) huv.symm
        · exact hodd_ind 5 1 (by decide) (by decide) huv
        · exact hodd_ind 5 3 (by decide) (by decide) huv
        · exact hodd_ind 5 5 (by decide) (by decide) huv
        · exact hodd_ind 5 7 (by decide) (by decide) huv
        · exact hR_no_odd v hvR 7 (by decide) huv.symm
        · exact hodd_ind 7 1 (by decide) (by decide) huv
        · exact hodd_ind 7 3 (by decide) (by decide) huv
        · exact hodd_ind 7 5 (by decide) (by decide) huv
        · exact hodd_ind 7 7 (by decide) (by decide) huv)
  · -- `A w` is NOT a subset of `{0, 2, 4, 6}` → since `1, 3 ∉ A w`, MUST have `5 ∈ A w` or `7 ∈ A w`!
    have hw_57 : G.Adj w (C.f 5) ∨ G.Adj w (C.f 7) := by
      by_contra hnone; push Not at hnone
      apply hw_even; intro j hj; have hwj := (Finset.mem_filter.mp hj).2; fin_cases j <;> first | decide | exact absurd hwj hw_not1 | exact absurd hwj hw_not3 | exact absurd hwj hnone.1 | exact absurd hwj hnone.2
    -- Neither `x` nor `y` can attach to `6`!
    have hx_not6 : ¬ G.Adj x (C.f 6) := fun hx6 => by
      rcases hw_57 with hw5 | hw7
      · let C4 := rotCycle_s3 C 4
        have hC4v : C4.verts = C.verts := rotCycle_verts_s3 C 4
        obtain ⟨j, hj⟩ := Finset.card_pos.mp (by have h5 : (5 : Fin 8) ∈ A w := Finset.mem_filter.mpr ⟨Finset.mem_univ 5, hw5⟩; rw [Finset.card_erase_of_mem h5]; omega : 0 < ((A w).erase 5).card)
        have hj5 : j ≠ 5 := (Finset.mem_erase.mp hj).1
        have hwj : G.Adj w (C.f j) := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
        have hj' := c8_d2_forbid_0 G C4 hmax (by rw [hC4v]; exact hx_notC) (by rw [hC4v]; exact hw_notC) hxw (by dsimp only [C4, rotCycle_s3]; exact hx4) (by dsimp only [C4, rotCycle_s3]; exact hx6) (by dsimp only [C4, rotCycle_s3]; exact hw5)
          (j := ⟨(j.val + 4) % 8, Nat.mod_lt _ (by omega)⟩)
          (by dsimp only [C4, rotCycle_s3]; convert hwj using 2; ext; dsimp only; omega)
          (fun h => hj5 (by have := congrArg Fin.val h; dsimp only at this; ext; omega))
        have hval := congrArg Fin.val hj'; dsimp only at hval
        exact hw_not1 ((show j = 1 by ext; omega) ▸ hwj)
      · let C6 := rotCycle_s3 C 6
        have hC6v : C6.verts = C.verts := rotCycle_verts_s3 C 6
        obtain ⟨j, hj⟩ := Finset.card_pos.mp (by have h7 : (7 : Fin 8) ∈ A w := Finset.mem_filter.mpr ⟨Finset.mem_univ 7, hw7⟩; rw [Finset.card_erase_of_mem h7]; omega : 0 < ((A w).erase 7).card)
        have hj7 : j ≠ 7 := (Finset.mem_erase.mp hj).1
        have hwj : G.Adj w (C.f j) := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
        have hj' := c8_d2_forbid_0 G C6 hmax (by rw [hC6v]; exact hx_notC) (by rw [hC6v]; exact hw_notC) hxw (by dsimp only [C6, rotCycle_s3]; exact hx6) (by dsimp only [C6, rotCycle_s3]; exact hx0) (by dsimp only [C6, rotCycle_s3]; exact hw7)
          (j := ⟨(j.val + 2) % 8, Nat.mod_lt _ (by omega)⟩)
          (by dsimp only [C6, rotCycle_s3]; convert hwj using 2; ext; dsimp only; omega)
          (fun h => hj7 (by have := congrArg Fin.val h; dsimp only at this; ext; omega))
        have hval := congrArg Fin.val hj'; dsimp only at hval
        exact hw_not3 ((show j = 3 by ext; omega) ▸ hwj)
    have hy_not6 : ¬ G.Adj y (C.f 6) := fun hy6 => by
      -- Since `|A y| ≥ 3` and `A y ⊆ {0, 2, 4, 6}` with `6 ∈ A y`, `y` hits `{4, 6}` OR `{6, 0}`!
      -- Even simpler: if `hw5` and `4 ∉ A y`, then `A y = {0, 2, 6}`, so `y ~ 6, 0` (if `hw7`) or `y ~ 0, 2, 6` + `x ~ 0, 2, 4` → `0, 2` saturated, wait:
      -- if `y ~ 0, 2, 6` and `w ~ 5`: `w` can't hit `0, 2` (saturated by `x, y`), can't hit `1, 3` (`hw_not1, hw_not3`), can't hit `4, 6` (adj to `5`) → `A w ⊆ {5, 7}` → `w ~ 7` TOO!
      -- And if `w ~ 7` and `y ~ 6, 0`, `c8_d2_forbid_0` on `y ~ 6, 0` forces `w ~ 3` (`hw_not3`!)!
      have hy0_or_4 : G.Adj y (C.f 0) ∧ G.Adj y (C.f 4) ∨ G.Adj y (C.f 0) ∧ G.Adj y (C.f 2) ∨ G.Adj y (C.f 2) ∧ G.Adj y (C.f 4) := by
        by_contra hnone; push Not at hnone
        have hsub : A y ⊆ {0, 6} ∨ A y ⊆ {2, 6} ∨ A y ⊆ {4, 6} := by
          by_cases h0 : (0 : Fin 8) ∈ A y
          · left; intro j hj; have := hAy_even hj; simp at this; rcases this with rfl | rfl | rfl | rfl
            · simp
            · exact absurd (Finset.mem_filter.mp hj).2 (hnone.2.1 (Finset.mem_filter.mp h0).2)
            · exact absurd (Finset.mem_filter.mp hj).2 (hnone.1 (Finset.mem_filter.mp h0).2)
            · simp
          · by_cases h2 : (2 : Fin 8) ∈ A y
            · right; left; intro j hj; have := hAy_even hj; simp at this; rcases this with rfl | rfl | rfl | rfl
              · exact absurd hj h0
              · simp
              · exact absurd (Finset.mem_filter.mp hj).2 (hnone.2.2 (Finset.mem_filter.mp h2).2)
              · simp
            · right; right; intro j hj; have := hAy_even hj; simp at this; rcases this with rfl | rfl | rfl | rfl
              · exact absurd hj h0
              · exact absurd hj h2
              · simp
              · simp
        rcases hsub with hs | hs | hs <;> have := (Finset.card_le_card hs).trans Finset.card_le_two <;> omega
      have hforb_60 : G.Adj y (C.f 0) → G.Adj w (C.f 7) → False := fun hy0 hw7 => by
        let C6 := rotCycle_s3 C 6; have hC6v : C6.verts = C.verts := rotCycle_verts_s3 C 6
        obtain ⟨j, hj⟩ := Finset.card_pos.mp (by have h7 : (7 : Fin 8) ∈ A w := Finset.mem_filter.mpr ⟨Finset.mem_univ 7, hw7⟩; rw [Finset.card_erase_of_mem h7]; omega : 0 < ((A w).erase 7).card)
        have hj7 : j ≠ 7 := (Finset.mem_erase.mp hj).1; have hwj : G.Adj w (C.f j) := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
        have hj' := c8_d2_forbid_0 G C6 hmax (by rw [hC6v]; exact hy_notC) (by rw [hC6v]; exact hw_notC) hyw (by dsimp only [C6, rotCycle_s3]; exact hy6) (by dsimp only [C6, rotCycle_s3]; exact hy0) (by dsimp only [C6, rotCycle_s3]; exact hw7)
          (j := ⟨(j.val + 2) % 8, Nat.mod_lt _ (by omega)⟩)
          (by dsimp only [C6, rotCycle_s3]; convert hwj using 2; ext; dsimp only; omega)
          (fun h => hj7 (by have := congrArg Fin.val h; dsimp only at this; ext; omega))
        have hval := congrArg Fin.val hj'; dsimp only at hval
        exact hw_not3 ((show j = 3 by ext; omega) ▸ hwj)
      have hforb_46 : G.Adj y (C.f 4) → G.Adj w (C.f 5) → False := fun hy4 hw5 => by
        let C4 := rotCycle_s3 C 4; have hC4v : C4.verts = C.verts := rotCycle_verts_s3 C 4
        obtain ⟨j, hj⟩ := Finset.card_pos.mp (by have h5 : (5 : Fin 8) ∈ A w := Finset.mem_filter.mpr ⟨Finset.mem_univ 5, hw5⟩; rw [Finset.card_erase_of_mem h5]; omega : 0 < ((A w).erase 5).card)
        have hj5 : j ≠ 5 := (Finset.mem_erase.mp hj).1; have hwj : G.Adj w (C.f j) := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
        have hj' := c8_d2_forbid_0 G C4 hmax (by rw [hC4v]; exact hy_notC) (by rw [hC4v]; exact hw_notC) hyw (by dsimp only [C4, rotCycle_s3]; exact hy4) (by dsimp only [C4, rotCycle_s3]; exact hy6) (by dsimp only [C4, rotCycle_s3]; exact hw5)
          (j := ⟨(j.val + 4) % 8, Nat.mod_lt _ (by omega)⟩)
          (by dsimp only [C4, rotCycle_s3]; convert hwj using 2; ext; dsimp only; omega)
          (fun h => hj5 (by have := congrArg Fin.val h; dsimp only at this; ext; omega))
        have hval := congrArg Fin.val hj'; dsimp only at hval
        exact hw_not1 ((show j = 1 by ext; omega) ▸ hwj)
      have hno3_c : ∀ c : Fin 8, G.Adj x (C.f c) → G.Adj y (C.f c) → ¬ G.Adj w (C.f c) := fun c hxc hyc hwc => by
        have hsub : ({x, y, w} : Finset V) ⊆ G.neighborFinset (C.f c) ∩ R := fun t ht => by
          simp at ht; rcases ht with rfl | rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hxc.symm, hxR⟩
          · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hyc.symm, hyR⟩
          · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hwc.symm, hwR⟩
        have hc3 : ({x, y, w} : Finset V).card = 3 := by rw [Finset.card_insert_of_notMem (by simp [hxy, hxw]), Finset.card_pair hyw]
        have hle := Finset.card_le_card hsub; have h2' := deg_R_le_two_of_deg_le_4 G hle4 C c; change (G.neighborFinset (C.f c) ∩ R).card ≤ 2 at h2'; omega
      rcases hy0_or_4 with ⟨hy0, hy4⟩ | ⟨hy0, hy2⟩ | ⟨hy2, hy4⟩
      · rcases hw_57 with hw5 | hw7; exact hforb_46 hy4 hw5; exact hforb_60 hy0 hw7
      · rcases hw_57 with hw5 | hw7
        · -- `w ~ 5`, `y ~ 0, 2, 6` → `0, 2` saturated, `4, 6` adj to `5`, `1, 3` forbidden → `A w ⊆ {5, 7}` → `w ~ 7` → `hforb_60`!
          have hw_sub : A w ⊆ {5, 7} := fun j hj => by
            have hwj := (Finset.mem_filter.mp hj).2
            fin_cases j
            · exact absurd hwj (hno3_c 0 hx0 hy0)
            · exact absurd hwj hw_not1
            · exact absurd hwj (hno3_c 2 hx2 hy2)
            · exact absurd hwj hw_not3
            · exact absurd (longest_cycle_same_out_dist_ge2 C hmax hw_notC (by decide) hwj hw5) (by decide)
            · simp
            · exact absurd (longest_cycle_same_out_dist_ge2 C hmax hw_notC (by decide) hw5 hwj) (by decide)
            · simp
          have hEq : A w = {5, 7} := Finset.eq_of_subset_of_card_le hw_sub (by rw [Finset.card_pair (by decide)]; exact hAw_ge2)
          exact hforb_60 hy0 (Finset.mem_filter.mp (show (7 : Fin 8) ∈ A w by rw [hEq]; simp)).2
        · exact hforb_60 hy0 hw7
      · rcases hw_57 with hw5 | hw7
        · exact hforb_46 hy4 hw5
        · -- `w ~ 7`, `y ~ 2, 4, 6` → `2, 4` saturated, `0, 6` adj to `7`, `1, 3` forbidden → `A w ⊆ {5, 7}` → `w ~ 5` → `hforb_46`!
          have hw_sub : A w ⊆ {5, 7} := fun j hj => by
            have hwj := (Finset.mem_filter.mp hj).2
            fin_cases j
            · exact absurd (longest_cycle_same_out_dist_ge2 C hmax hw_notC (by decide) hwj hw7) (by decide)
            · exact absurd hwj hw_not1
            · exact absurd hwj (hno3_c 2 hx2 hy2)
            · exact absurd hwj hw_not3
            · exact absurd hwj (hno3_c 4 hx4 hy4)
            · simp
            · exact absurd (longest_cycle_same_out_dist_ge2 C hmax hw_notC (by decide) hwj hw7) (by decide)
            · simp
          have hEq : A w = {5, 7} := Finset.eq_of_subset_of_card_le hw_sub (by rw [Finset.card_pair (by decide)]; exact hAw_ge2)
          exact hforb_46 hy4 (Finset.mem_filter.mp (show (5 : Fin 8) ∈ A w by rw [hEq]; simp)).2
    -- Therefore `A y = {0, 2, 4}` (so `0, 2, 4` are ALL saturated by `{x, y}`) and `A w = {5, 7}`!
    have hAy_eq : A y = {0, 2, 4} := Finset.eq_of_subset_of_card_le
      (fun j hj => by have := hAy_even hj; simp at this; rcases this with rfl | rfl | rfl | rfl; simp; simp; simp; exact absurd (Finset.mem_filter.mp hj).2 hy_not6)
      (by rw [Finset.card_insert_of_notMem (by decide), Finset.card_pair (by decide)]; exact hAy_ge3)
    have hy0 : G.Adj y (C.f 0) := (Finset.mem_filter.mp (show (0 : Fin 8) ∈ A y by rw [hAy_eq]; simp)).2
    have hy2 : G.Adj y (C.f 2) := (Finset.mem_filter.mp (show (2 : Fin 8) ∈ A y by rw [hAy_eq]; simp)).2
    have hy4 : G.Adj y (C.f 4) := (Finset.mem_filter.mp (show (4 : Fin 8) ∈ A y by rw [hAy_eq]; simp)).2
    have hno3_c : ∀ c : Fin 8, G.Adj x (C.f c) → G.Adj y (C.f c) → ¬ G.Adj w (C.f c) := fun c hxc hyc hwc => by
      have hsub : ({x, y, w} : Finset V) ⊆ G.neighborFinset (C.f c) ∩ R := fun t ht => by
        simp at ht; rcases ht with rfl | rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hxc.symm, hxR⟩
        · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hyc.symm, hyR⟩
        · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hwc.symm, hwR⟩
      have hc3 : ({x, y, w} : Finset V).card = 3 := by rw [Finset.card_insert_of_notMem (by simp [hxy, hxw]), Finset.card_pair hyw]
      have hle := Finset.card_le_card hsub; have h2' := deg_R_le_two_of_deg_le_4 G hle4 C c; change (G.neighborFinset (C.f c) ∩ R).card ≤ 2 at h2'; omega
    have hw_not6 : ¬ G.Adj w (C.f 6) := fun hw6 => by
      rcases hw_57 with hw5 | hw7
      · exact absurd (longest_cycle_same_out_dist_ge2 C hmax hw_notC (by decide) hw5 hw6) (by decide)
      · exact absurd (longest_cycle_same_out_dist_ge2 C hmax hw_notC (by decide) hw6 hw7) (by decide)
    have hAw_eq : A w = {5, 7} := Finset.eq_of_subset_of_card_le
      (fun j hj => by
        have hwj := (Finset.mem_filter.mp hj).2
        fin_cases j
        · exact absurd hwj (hno3_c 0 hx0 hy0)
        · exact absurd hwj hw_not1
        · exact absurd hwj (hno3_c 2 hx2 hy2)
        · exact absurd hwj hw_not3
        · exact absurd hwj (hno3_c 4 hx4 hy4)
        · simp
        · exact absurd hwj hw_not6
        · simp)
      (by rw [Finset.card_pair (by decide)]; exact hAw_ge2)
    have hw5 : G.Adj w (C.f 5) := (Finset.mem_filter.mp (show (5 : Fin 8) ∈ A w by rw [hAw_eq]; simp)).2
    have hw7 : G.Adj w (C.f 7) := (Finset.mem_filter.mp (show (7 : Fin 8) ∈ A w by rw [hAw_eq]; simp)).2
    -- `deg(w) = |A w| = 2`, so `w = z`, hence `C.f 1 ≠ z`, so `deg(C.f 1) ≥ 3`!
    have hwz : w = z := by
      by_contra hne; have := hrest w hne; rw [← hA_card w hwR, hAw_eq, Finset.card_pair (by decide)] at this; omega
    have h1z : C.f 1 ≠ z := hwz ▸ hCw 1
    -- Check EVERY vertex `t ∉ {C.f 0, C.f 2}` is NOT adjacent to `C.f 1`!
    have h1_sub : G.neighborFinset (C.f 1) ⊆ {C.f 0, C.f 2} := fun t ht => by
      have h1t := (G.mem_neighborFinset (C.f 1) t).mp ht
      by_cases htC : t ∈ C.verts
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp htC
        fin_cases k
        · simp
        · exact absurd h1t (G.loopless.irrefl _)
        · simp
        · exfalso; exact no_cycle_chain_s3 G hmax (m := 9) (by omega) (by omega) [C.f 0, x, C.f 2, C.f 1, C.f 3, C.f 4, C.f 5, C.f 6, C.f 7] rfl
            (by simp [hxC, hCx, C.inj.eq_iff])
            (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨hx0.symm, hx2, (C.adj 1).symm, h1t, C.adj 3, C.adj 4, C.adj 5, C.adj 6⟩)
            (C.adj 7)
        · exfalso -- `C.f 4` already has 4 neighbors `{C.f 3, C.f 5, x, y}`!
          have hsub5 : ({C.f 3, C.f 5, x, y, C.f 1} : Finset V) ⊆ G.neighborFinset (C.f 4) := fun s hs => by
            simp at hs; rcases hs with rfl | rfl | rfl | rfl | rfl
            · exact (G.mem_neighborFinset _ _).mpr (C.adj 3).symm
            · exact (G.mem_neighborFinset _ _).mpr (C.adj 4)
            · exact (G.mem_neighborFinset _ _).mpr hx4.symm
            · exact (G.mem_neighborFinset _ _).mpr hy4.symm
            · exact (G.mem_neighborFinset _ _).mpr h1t.symm
          have h5 : ({C.f 3, C.f 5, x, y, C.f 1} : Finset V).card = 5 := by
            rw [Finset.card_insert_of_notMem (by simp [C.inj.eq_iff, hCx, hCy]),
                Finset.card_insert_of_notMem (by simp [C.inj.eq_iff, hCx, hCy]),
                Finset.card_insert_of_notMem (by simp [hxC, hxy]),
                Finset.card_pair (hyC 1)]
          have := Finset.card_le_card hsub5; rw [G.card_neighborFinset_eq_degree] at this; have := hle4 (C.f 4); omega
        · exfalso; exact no_cycle_chain_s3 G hmax (m := 9) (by omega) (by omega) [C.f 0, C.f 7, w, C.f 5, C.f 1, C.f 2, x, C.f 4, y] rfl
            (by simp [hxC, hyC, hwC, hCx, hCy, hCw, C.inj.eq_iff, hxy, hxw, hyw, hxy.symm, hxw.symm, hyw.symm])
            (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C.adj 7).symm, hw7.symm, hw5, h1t.symm, C.adj 1, hx2.symm, hx4, hy4.symm⟩)
            hy0
        · exfalso; exact no_cycle_chain_s3 G hmax (m := 10) (by omega) (by omega) [C.f 0, C.f 7, w, C.f 5, C.f 6, C.f 1, C.f 2, x, C.f 4, y] rfl
            (by simp [hxC, hyC, hwC, hCx, hCy, hCw, C.inj.eq_iff, hxy, hxw, hyw, hxy.symm, hxw.symm, hyw.symm])
            (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C.adj 7).symm, hw7.symm, hw5, C.adj 5, h1t.symm, C.adj 1, hx2.symm, hx4, hy4.symm⟩)
            hy0
        · exfalso; exact no_cycle_chain_s3 G hmax (m := 9) (by omega) (by omega) [C.f 0, x, C.f 2, C.f 3, C.f 4, C.f 5, w, C.f 7, C.f 1] rfl
            (by simp [hxC, hwC, hCx, hCw, C.inj.eq_iff, hxw, hxw.symm])
            (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨hx0.symm, hx2, C.adj 2, C.adj 3, C.adj 4, hw5.symm, hw7, h1t.symm⟩)
            (C.adj 0).symm
      · exfalso
        have htR : t ∈ Finset.univ \ C.verts := Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, htC⟩
        rw [hR_eq] at htR; simp at htR
        rcases htR with rfl | rfl | rfl
        · exact absurd (longest_cycle_same_out_dist_ge2 C hmax hx_notC (by decide) hx0 h1t.symm) (by decide)
        · exact hy_not1 h1t.symm
        · exact hw_not1 h1t.symm
    have hle2 : G.degree (C.f 1) ≤ 2 := by rw [← G.card_neighborFinset_eq_degree]; exact (Finset.card_le_card h1_sub).trans Finset.card_le_two
    have := hrest (C.f 1) h1z; omega

/-- Subcase 8C Family 2 (`n = 11, ℓ = 8`, `R = {x, y, w}` independent) when `A(x) = {0, 2, 5}` and
    either `A(y) = {0, 2, 5}` or `A(y) = {0, 3, 5}`. -/
private lemma n11_ell8_indep_fam2 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hle4 : ∀ v : V, G.degree v ≤ 4)
    (C : CycleVec G 8) (hmax : ∀ ℓ', 8 < ℓ' → IsEmpty (CycleVec G ℓ'))
    {x y w : V} (hxR : x ∈ Finset.univ \ C.verts) (hyR : y ∈ Finset.univ \ C.verts) (hwR : w ∈ Finset.univ \ C.verts)
    (hxy : x ≠ y) (hxw : x ≠ w) (hyw : y ≠ w)
    (hR_ind : ∀ u ∈ Finset.univ \ C.verts, ∀ v ∈ Finset.univ \ C.verts, ¬ G.Adj u v)
    (hx0 : G.Adj x (C.f 0)) (hx2 : G.Adj x (C.f 2)) (hx5 : G.Adj x (C.f 5))
    (hy0 : G.Adj y (C.f 0)) (hy5 : G.Adj y (C.f 5))
    (hy23 : G.Adj y (C.f 2) ∨ G.Adj y (C.f 3))
    (hdeg_w : 2 ≤ G.degree w) : False := by
  let R := Finset.univ \ C.verts
  have hx_notC : x ∉ C.verts := (Finset.mem_sdiff.mp hxR).2
  have hy_notC : y ∉ C.verts := (Finset.mem_sdiff.mp hyR).2
  have hw_notC : w ∉ C.verts := (Finset.mem_sdiff.mp hwR).2
  have hxC : ∀ k : Fin 8, x ≠ C.f k := fun k h => hx_notC (h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
  have hyC : ∀ k : Fin 8, y ≠ C.f k := fun k h => hy_notC (h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
  have hwC : ∀ k : Fin 8, w ≠ C.f k := fun k h => hw_notC (h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
  have hCx : ∀ k : Fin 8, C.f k ≠ x := fun k => (hxC k).symm
  have hCy : ∀ k : Fin 8, C.f k ≠ y := fun k => (hyC k).symm
  have hCw : ∀ k : Fin 8, C.f k ≠ w := fun k => (hwC k).symm
  have hno3 : ∀ c : Fin 8, G.Adj x (C.f c) → G.Adj y (C.f c) → ¬ G.Adj w (C.f c) := fun c hxc hyc hwc => by
    have hsub : ({x, y, w} : Finset V) ⊆ G.neighborFinset (C.f c) ∩ R := fun t ht => by
      simp at ht; rcases ht with rfl | rfl | rfl
      · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hxc.symm, hxR⟩
      · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hyc.symm, hyR⟩
      · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hwc.symm, hwR⟩
    have hc3 : ({x, y, w} : Finset V).card = 3 := by rw [Finset.card_insert_of_notMem (by simp [hxy, hxw]), Finset.card_pair hyw]
    have hle := Finset.card_le_card hsub; have h2' := deg_R_le_two_of_deg_le_4 G hle4 C c; change (G.neighborFinset (C.f c) ∩ R).card ≤ 2 at h2'; omega
  have hw_not0 : ¬ G.Adj w (C.f 0) := hno3 0 hx0 hy0
  have hw_not5 : ¬ G.Adj w (C.f 5) := hno3 5 hx5 hy5
  let Aw := Finset.univ.filter (fun i : Fin 8 => G.Adj w (C.f i))
  have hAw_ge2 : 2 ≤ Aw.card := by
    have hEq : Aw.image C.f = G.neighborFinset w := by
      ext t; simp only [Aw, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨i, hwi, rfl⟩; exact hwi
      · intro hwt
        have htC : t ∈ C.verts := by by_contra hnc; exact hR_ind w hwR t (Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, hnc⟩) hwt
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp htC; exact ⟨i, hwt, rfl⟩
    rw [← G.card_neighborFinset_eq_degree, ← hEq, Finset.card_image_of_injective _ C.inj] at hdeg_w
    exact hdeg_w
  obtain ⟨a, haAw, b, hbAw, hab⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 2) hAw_ge2)
  have hwa : G.Adj w (C.f a) := (Finset.mem_filter.mp haAw).2
  have hwb : G.Adj w (C.f b) := (Finset.mem_filter.mp hbAw).2
  -- WLOG `a.val < b.val`!
  obtain ⟨i, j, hij, hwi, hwj⟩ : ∃ i j : Fin 8, i.val < j.val ∧ G.Adj w (C.f i) ∧ G.Adj w (C.f j) := by
    rcases Nat.lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with h | h
    · exact ⟨a, b, h, hwa, hwb⟩
    · exact ⟨b, a, h, hwb, hwa⟩
  have hd2 : 2 ≤ cycDistU 8 i.1 j.1 := longest_cycle_same_out_dist_ge2 C hmax hw_notC (fun h => by rw [h] at hij; omega) hwi hwj
  have hnd9 : ∀ L : List V, (hl : L.length = 9) → L.Nodup → L.IsChain G.Adj →
      G.Adj (L.getLast (List.ne_nil_of_length_pos (by rw [hl]; decide))) (L.head (List.ne_nil_of_length_pos (by rw [hl]; decide))) → False :=
    fun L hl hnd hch hw => no_cycle_chain_s3 G hmax (m := 9) (by omega) (by omega) L hl hnd hch hw
  have hnd10 : ∀ L : List V, (hl : L.length = 10) → L.Nodup → L.IsChain G.Adj →
      G.Adj (L.getLast (List.ne_nil_of_length_pos (by rw [hl]; decide))) (L.head (List.ne_nil_of_length_pos (by rw [hl]; decide))) → False :=
    fun L hl hnd hch hw => no_cycle_chain_s3 G hmax (m := 10) (by omega) (by omega) L hl hnd hch hw
  rcases hy23 with hy2 | hy3
  · have hw_not2 : ¬ G.Adj w (C.f 2) := hno3 2 hx2 hy2
    fin_cases i <;> fin_cases j <;> simp [cycDistU] at hij hd2
    all_goals first
      | exact absurd hwi hw_not0 | exact absurd hwj hw_not0
      | exact absurd hwi hw_not2 | exact absurd hwj hw_not2
      | exact absurd hwi hw_not5 | exact absurd hwj hw_not5
      | skip
    · -- (1, 3): [0, 7, 6, 5, y, 2, 3, w, 1]
      exact hnd9 [C.f 0, C.f 7, C.f 6, C.f 5, y, C.f 2, C.f 3, w, C.f 1] rfl
        (by simp [hyC, hwC, hCy, hCw, C.inj.eq_iff, hyw, hyw.symm])
        (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C.adj 7).symm, (C.adj 6).symm, (C.adj 5).symm, hy5.symm, hy2, C.adj 2, hwj.symm, hwi⟩)
        (C.adj 0).symm
    · -- (1, 4): [0, 7, 6, 5, y, 2, 3, 4, w, 1]
      exact hnd10 [C.f 0, C.f 7, C.f 6, C.f 5, y, C.f 2, C.f 3, C.f 4, w, C.f 1] rfl
        (by simp [hyC, hwC, hCy, hCw, C.inj.eq_iff, hyw, hyw.symm])
        (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C.adj 7).symm, (C.adj 6).symm, (C.adj 5).symm, hy5.symm, hy2, C.adj 2, C.adj 3, hwj.symm, hwi⟩)
        (C.adj 0).symm
    · -- (1, 6): [0, 7, 6, w, 1, 2, y, 5, x]
      exact hnd9 [C.f 0, C.f 7, C.f 6, w, C.f 1, C.f 2, y, C.f 5, x] rfl
        (by simp [hxC, hyC, hwC, hCx, hCy, hCw, C.inj.eq_iff, hxy, hxw, hyw, hxy.symm, hxw.symm, hyw.symm])
        (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C.adj 7).symm, (C.adj 6).symm, hwj.symm, hwi, C.adj 1, hy2.symm, hy5, hx5.symm⟩)
        hx0
    · -- (1, 7): [0, 7, w, 1, 2, 3, 4, 5, y]
      exact hnd9 [C.f 0, C.f 7, w, C.f 1, C.f 2, C.f 3, C.f 4, C.f 5, y] rfl
        (by simp [hyC, hwC, hCy, hCw, C.inj.eq_iff, hyw, hyw.symm])
        (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C.adj 7).symm, hwj.symm, hwi, C.adj 1, C.adj 2, C.adj 3, C.adj 4, hy5.symm⟩)
        hy0
    · -- (3, 6): [0, 7, 6, w, 3, 4, 5, y, 2, x]
      exact hnd10 [C.f 0, C.f 7, C.f 6, w, C.f 3, C.f 4, C.f 5, y, C.f 2, x] rfl
        (by simp [hxC, hyC, hwC, hCx, hCy, hCw, C.inj.eq_iff, hxy, hxw, hyw, hxy.symm, hxw.symm, hyw.symm])
        (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C.adj 7).symm, (C.adj 6).symm, hwj.symm, hwi, C.adj 3, C.adj 4, hy5.symm, hy2, hx2.symm⟩)
        hx0
    · -- (3, 7): [0, 7, w, 3, 4, 5, y, 2, x]
      exact hnd9 [C.f 0, C.f 7, w, C.f 3, C.f 4, C.f 5, y, C.f 2, x] rfl
        (by simp [hxC, hyC, hwC, hCx, hCy, hCw, C.inj.eq_iff, hxy, hxw, hyw, hxy.symm, hxw.symm, hyw.symm])
        (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C.adj 7).symm, hwj.symm, hwi, C.adj 3, C.adj 4, hy5.symm, hy2, hx2.symm⟩)
        hx0
    · -- (4, 6): [0, 7, 6, w, 4, 5, y, 2, x]
      exact hnd9 [C.f 0, C.f 7, C.f 6, w, C.f 4, C.f 5, y, C.f 2, x] rfl
        (by simp [hxC, hyC, hwC, hCx, hCy, hCw, C.inj.eq_iff, hxy, hxw, hyw, hxy.symm, hxw.symm, hyw.symm])
        (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C.adj 7).symm, (C.adj 6).symm, hwj.symm, hwi, C.adj 4, hy5.symm, hy2, hx2.symm⟩)
        hx0
    · -- (4, 7): [0, 7, w, 4, 3, 2, y, 5, x]
      exact hnd9 [C.f 0, C.f 7, w, C.f 4, C.f 3, C.f 2, y, C.f 5, x] rfl
        (by simp [hxC, hyC, hwC, hCx, hCy, hCw, C.inj.eq_iff, hxy, hxw, hyw, hxy.symm, hxw.symm, hyw.symm])
        (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C.adj 7).symm, hwj.symm, hwi, (C.adj 3).symm, (C.adj 2).symm, hy2.symm, hy5, hx5.symm⟩)
        hx0
  · -- `y ~ 3` (`A(y) = {0, 3, 5}`)!
    fin_cases i <;> fin_cases j <;> simp [cycDistU] at hij hd2
    all_goals first
      | exact absurd hwi hw_not0 | exact absurd hwj hw_not0
      | exact absurd hwi hw_not5 | exact absurd hwj hw_not5
      | skip
    · -- (1, 3): [0, 7, 6, 5, y, 3, w, 1, 2, x]
      exact hnd10 [C.f 0, C.f 7, C.f 6, C.f 5, y, C.f 3, w, C.f 1, C.f 2, x] rfl
        (by simp [hxC, hyC, hwC, hCx, hCy, hCw, C.inj.eq_iff, hxy, hxw, hyw, hxy.symm, hxw.symm, hyw.symm])
        (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C.adj 7).symm, (C.adj 6).symm, (C.adj 5).symm, hy5.symm, hy3, hwj.symm, hwi, C.adj 1, hx2.symm⟩)
        hx0
    · -- (1, 4): [0, 7, 6, 5, y, 3, 4, w, 1]
      exact hnd9 [C.f 0, C.f 7, C.f 6, C.f 5, y, C.f 3, C.f 4, w, C.f 1] rfl
        (by simp [hyC, hwC, hCy, hCw, C.inj.eq_iff, hyw, hyw.symm])
        (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C.adj 7).symm, (C.adj 6).symm, (C.adj 5).symm, hy5.symm, hy3, C.adj 3, hwj.symm, hwi⟩)
        (C.adj 0).symm
    · -- (1, 6): [0, 7, 6, w, 1, 2, x, 5, y]
      exact hnd9 [C.f 0, C.f 7, C.f 6, w, C.f 1, C.f 2, x, C.f 5, y] rfl
        (by simp [hxC, hyC, hwC, hCx, hCy, hCw, C.inj.eq_iff, hxy, hxw, hyw, hxy.symm, hxw.symm, hyw.symm])
        (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C.adj 7).symm, (C.adj 6).symm, hwj.symm, hwi, C.adj 1, hx2.symm, hx5, hy5.symm⟩)
        hy0
    · -- (1, 7): [0, 7, w, 1, 2, x, 5, 4, 3, y]
      exact hnd10 [C.f 0, C.f 7, w, C.f 1, C.f 2, x, C.f 5, C.f 4, C.f 3, y] rfl
        (by simp [hxC, hyC, hwC, hCx, hCy, hCw, C.inj.eq_iff, hxy, hxw, hyw, hxy.symm, hxw.symm, hyw.symm])
        (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C.adj 7).symm, hwj.symm, hwi, C.adj 1, hx2.symm, hx5, (C.adj 4).symm, (C.adj 3).symm, hy3.symm⟩)
        hy0
    · -- (2, 4): [0, 7, 6, 5, y, 3, 4, w, 2, x]
      exact hnd10 [C.f 0, C.f 7, C.f 6, C.f 5, y, C.f 3, C.f 4, w, C.f 2, x] rfl
        (by simp [hxC, hyC, hwC, hCx, hCy, hCw, C.inj.eq_iff, hxy, hxw, hyw, hxy.symm, hxw.symm, hyw.symm])
        (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C.adj 7).symm, (C.adj 6).symm, (C.adj 5).symm, hy5.symm, hy3, C.adj 3, hwj.symm, hwi, hx2.symm⟩)
        hx0
    · -- (2, 6): [0, 7, 6, w, 2, x, 5, 4, 3, y]
      exact hnd10 [C.f 0, C.f 7, C.f 6, w, C.f 2, x, C.f 5, C.f 4, C.f 3, y] rfl
        (by simp [hxC, hyC, hwC, hCx, hCy, hCw, C.inj.eq_iff, hxy, hxw, hyw, hxy.symm, hxw.symm, hyw.symm])
        (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C.adj 7).symm, (C.adj 6).symm, hwj.symm, hwi, hx2.symm, hx5, (C.adj 4).symm, (C.adj 3).symm, hy3.symm⟩)
        hy0
    · -- (2, 7): [0, 7, w, 2, x, 5, 4, 3, y]
      exact hnd9 [C.f 0, C.f 7, w, C.f 2, x, C.f 5, C.f 4, C.f 3, y] rfl
        (by simp [hxC, hyC, hwC, hCx, hCy, hCw, C.inj.eq_iff, hxy, hxw, hyw, hxy.symm, hxw.symm, hyw.symm])
        (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C.adj 7).symm, hwj.symm, hwi, hx2.symm, hx5, (C.adj 4).symm, (C.adj 3).symm, hy3.symm⟩)
        hy0
    · -- (3, 6): [0, 7, 6, w, 3, y, 5, x, 2, 1]
      exact hnd10 [C.f 0, C.f 7, C.f 6, w, C.f 3, y, C.f 5, x, C.f 2, C.f 1] rfl
        (by simp [hxC, hyC, hwC, hCx, hCy, hCw, C.inj.eq_iff, hxy, hxw, hyw, hxy.symm, hxw.symm, hyw.symm])
        (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C.adj 7).symm, (C.adj 6).symm, hwj.symm, hwi, hy3.symm, hy5, hx5.symm, hx2, (C.adj 1).symm⟩)
        (C.adj 0).symm
    · -- (3, 7): [0, 7, w, 3, y, 5, x, 2, 1]
      exact hnd9 [C.f 0, C.f 7, w, C.f 3, y, C.f 5, x, C.f 2, C.f 1] rfl
        (by simp [hxC, hyC, hwC, hCx, hCy, hCw, C.inj.eq_iff, hxy, hxw, hyw, hxy.symm, hxw.symm, hyw.symm])
        (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C.adj 7).symm, hwj.symm, hwi, hy3.symm, hy5, hx5.symm, hx2, (C.adj 1).symm⟩)
        (C.adj 0).symm
    · -- (4, 6): [0, 7, 6, w, 4, 5, y, 3, 2, x]
      exact hnd10 [C.f 0, C.f 7, C.f 6, w, C.f 4, C.f 5, y, C.f 3, C.f 2, x] rfl
        (by simp [hxC, hyC, hwC, hCx, hCy, hCw, C.inj.eq_iff, hxy, hxw, hyw, hxy.symm, hxw.symm, hyw.symm])
        (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C.adj 7).symm, (C.adj 6).symm, hwj.symm, hwi, C.adj 4, hy5.symm, hy3, (C.adj 2).symm, hx2.symm⟩)
        hx0
    · -- (4, 7): [0, 7, w, 4, 5, y, 3, 2, x]
      exact hnd9 [C.f 0, C.f 7, w, C.f 4, C.f 5, y, C.f 3, C.f 2, x] rfl
        (by simp [hxC, hyC, hwC, hCx, hCy, hCw, C.inj.eq_iff, hxy, hxw, hyw, hxy.symm, hxw.symm, hyw.symm])
        (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C.adj 7).symm, hwj.symm, hwi, C.adj 4, hy5.symm, hy3, (C.adj 2).symm, hx2.symm⟩)
        hx0

private lemma fin8_rev5_036 : ∀ i : Fin 8,
    (⟨(8 - (i.val + 5) % 8) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) ∈ ({0, 3, 6} : Finset (Fin 8)) ↔
    i ∈ ({0, 3, 5} : Finset (Fin 8)) := by
  decide

/-- Subcase 8B (`n = 11, ℓ = 8`): `R = {x, y, w}` with ONE edge `x ~ y` and `w` isolated in `R`. -/
private lemma n11_ell8_edge_iso [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h2 : IsTwoConnected G) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hle4 : ∀ v : V, G.degree v ≤ 4) (htough : IsOneTough (JoinK1 G))
    (hn11 : Fintype.card V = 11) (hnt : ¬ IsTraceable G)
    (C : CycleVec G 8) (hmax : ∀ ℓ', 8 < ℓ' → IsEmpty (CycleVec G ℓ'))
    {x y w : V} (hxR : x ∈ Finset.univ \ C.verts) (hyR : y ∈ Finset.univ \ C.verts) (hwR : w ∈ Finset.univ \ C.verts)
    (hxy : G.Adj x y) (hxw : x ≠ w) (hyw : y ≠ w)
    (hR_eq : Finset.univ \ C.verts = {x, y, w})
    (hnow : ∀ u ∈ Finset.univ \ C.verts, ¬ G.Adj w u) : False := by
  let R := Finset.univ \ C.verts
  have hx_notC : x ∉ C.verts := (Finset.mem_sdiff.mp hxR).2
  have hy_notC : y ∉ C.verts := (Finset.mem_sdiff.mp hyR).2
  have hw_notC : w ∉ C.verts := (Finset.mem_sdiff.mp hwR).2
  -- Helper: on ANY 8-cycle `C'` with `C'.verts = C.verts`, `A = A(x) ∪ A(y) ∪ A(w)` is independent, `A^+` is independent, `A^-` is independent!
  have hA_ind : ∀ (C' : CycleVec G 8), C'.verts = C.verts →
      ∀ i j : Fin 8, (G.Adj x (C'.f i) ∨ G.Adj y (C'.f i) ∨ G.Adj w (C'.f i)) →
      (G.Adj x (C'.f j) ∨ G.Adj y (C'.f j) ∨ G.Adj w (C'.f j)) → i ≠ j → 2 ≤ cycDistU 8 i.1 j.1 := by
    intro C' hCv i j hi hj hij
    have hxC : ∀ k : Fin 8, x ≠ C'.f k := fun k h => hx_notC (hCv ▸ h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
    have hyC : ∀ k : Fin 8, y ≠ C'.f k := fun k h => hy_notC (hCv ▸ h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
    have hwC : ∀ k : Fin 8, w ≠ C'.f k := fun k h => hw_notC (hCv ▸ h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
    have hCx : ∀ k : Fin 8, C'.f k ≠ x := fun k => (hxC k).symm
    have hCy : ∀ k : Fin 8, C'.f k ≠ y := fun k => (hyC k).symm
    have hCw : ∀ k : Fin 8, C'.f k ≠ w := fun k => (hwC k).symm
    have hno_consec_xy_w : ∀ (a b : V) (haC : ∀ k, a ≠ C'.f k) (hbC : ∀ k, b ≠ C'.f k),
        G.Adj a b → a ≠ w → b ≠ w → ∀ i0 : Fin 8, G.Adj a (C'.f i0) → G.Adj w (C'.f (nextIdx i0)) → False := by
      intro a b haC hbC hab haw hbw i0 hai0 hw1
      let C1 := rotCycle_s3 C' i0
      have hC1v : C1.verts = C'.verts := rotCycle_verts_s3 C' i0
      have ha1 : ∀ k, a ≠ C1.f k := fun k h => haC ⟨(k.val + i0.val) % 8, Nat.mod_lt _ (by omega)⟩ h
      have hb1 : ∀ k, b ≠ C1.f k := fun k h => hbC ⟨(k.val + i0.val) % 8, Nat.mod_lt _ (by omega)⟩ h
      have hw1' : ∀ k, w ≠ C1.f k := fun k h => hwC ⟨(k.val + i0.val) % 8, Nat.mod_lt _ (by omega)⟩ h
      have hCa1 : ∀ k, C1.f k ≠ a := fun k => (ha1 k).symm
      have hCb1 : ∀ k, C1.f k ≠ b := fun k => (hb1 k).symm
      have hCw1 : ∀ k, C1.f k ≠ w := fun k => (hw1' k).symm
      have ha0 : G.Adj a (C1.f 0) := by dsimp only [C1, rotCycle_s3]; convert hai0 using 2; ext; simp [Nat.mod_eq_of_lt i0.isLt]
      have hw_1 : G.Adj w (C1.f 1) := by dsimp only [C1, rotCycle_s3]; convert hw1 using 2; ext; simp [nextIdx, Nat.add_comm]
      exact hnt (isTraceable_chain_s3 G [b, a, C1.f 0, C1.f 7, C1.f 6, C1.f 5, C1.f 4, C1.f 3, C1.f 2, C1.f 1, w]
        (by simp [hn11])
        (by simp [ha1, hb1, hw1', hCa1, hCb1, hCw1, C1.inj.eq_iff, hab.ne, hab.ne.symm, haw, hbw, haw.symm, hbw.symm])
        (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨hab.symm, ha0, (C1.adj 7).symm, (C1.adj 6).symm, (C1.adj 5).symm, (C1.adj 4).symm, (C1.adj 3).symm, (C1.adj 2).symm, (C1.adj 1).symm, hw_1.symm⟩))
    have hno_consec_w_xy : ∀ (a b : V) (haC : ∀ k, a ≠ C'.f k) (hbC : ∀ k, b ≠ C'.f k),
        G.Adj a b → a ≠ w → b ≠ w → ∀ i0 : Fin 8, G.Adj w (C'.f i0) → G.Adj a (C'.f (nextIdx i0)) → False := by
      intro a b haC hbC hab haw hbw i0 hwi0 ha1'
      let C1 := rotCycle_s3 C' i0
      have ha1 : ∀ k, a ≠ C1.f k := fun k h => haC ⟨(k.val + i0.val) % 8, Nat.mod_lt _ (by omega)⟩ h
      have hb1 : ∀ k, b ≠ C1.f k := fun k h => hbC ⟨(k.val + i0.val) % 8, Nat.mod_lt _ (by omega)⟩ h
      have hw1' : ∀ k, w ≠ C1.f k := fun k h => hwC ⟨(k.val + i0.val) % 8, Nat.mod_lt _ (by omega)⟩ h
      have hCa1 : ∀ k, C1.f k ≠ a := fun k => (ha1 k).symm
      have hCb1 : ∀ k, C1.f k ≠ b := fun k => (hb1 k).symm
      have hCw1 : ∀ k, C1.f k ≠ w := fun k => (hw1' k).symm
      have hw0 : G.Adj w (C1.f 0) := by dsimp only [C1, rotCycle_s3]; convert hwi0 using 2; ext; simp [Nat.mod_eq_of_lt i0.isLt]
      have ha_1 : G.Adj a (C1.f 1) := by dsimp only [C1, rotCycle_s3]; convert ha1' using 2; ext; simp [nextIdx, Nat.add_comm]
      exact hnt (isTraceable_chain_s3 G [w, C1.f 0, C1.f 7, C1.f 6, C1.f 5, C1.f 4, C1.f 3, C1.f 2, C1.f 1, a, b]
        (by simp [hn11])
        (by simp [ha1, hb1, hw1', hCa1, hCb1, hCw1, C1.inj.eq_iff, hab.ne, hab.ne.symm, haw, hbw, haw.symm, hbw.symm])
        (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨hw0, (C1.adj 7).symm, (C1.adj 6).symm, (C1.adj 5).symm, (C1.adj 4).symm, (C1.adj 3).symm, (C1.adj 2).symm, (C1.adj 1).symm, ha_1.symm, hab⟩))
    rcases hi with hxi | hyi | hwi <;> rcases hj with hxj | hyj | hwj
    · exact longest_cycle_same_out_dist_ge2 C' hmax (hCv ▸ hx_notC) hij hxi hxj
    · have := longest_cycle_edge_dist_ge3_s3 C' hmax (hCv ▸ hx_notC) (hCv ▸ hy_notC) hxy hij hxi hyj; omega
    · by_contra hlt; push Not at hlt
      have hconsec := fin8_consec_of_lt2 i j hij hlt
      rcases hconsec with rfl | rfl
      · exact hno_consec_xy_w x y hxC hyC hxy hxw hyw i hxi hwj
      · exact hno_consec_w_xy x y hxC hyC hxy hxw hyw j hwj hxi
    · have := longest_cycle_edge_dist_ge3_s3 C' hmax (hCv ▸ hy_notC) (hCv ▸ hx_notC) hxy.symm hij hyi hxj; omega
    · exact longest_cycle_same_out_dist_ge2 C' hmax (hCv ▸ hy_notC) hij hyi hyj
    · by_contra hlt; push Not at hlt
      have hconsec := fin8_consec_of_lt2 i j hij hlt
      rcases hconsec with rfl | rfl
      · exact hno_consec_xy_w y x hyC hxC hxy.symm hyw hxw i hyi hwj
      · exact hno_consec_w_xy y x hyC hxC hxy.symm hyw hxw j hwj hyi
    · by_contra hlt; push Not at hlt
      have hconsec := fin8_consec_of_lt2 i j hij hlt
      rcases hconsec with rfl | rfl
      · exact hno_consec_w_xy x y hxC hyC hxy hxw hyw i hwi hxj
      · exact hno_consec_xy_w x y hxC hyC hxy hxw hyw j hxj hwi
    · by_contra hlt; push Not at hlt
      have hconsec := fin8_consec_of_lt2 i j hij hlt
      rcases hconsec with rfl | rfl
      · exact hno_consec_w_xy y x hyC hxC hxy.symm hyw hxw i hwi hyj
      · exact hno_consec_xy_w y x hyC hxC hxy.symm hyw hxw j hyj hwi
    · exact longest_cycle_same_out_dist_ge2 C' hmax (hCv ▸ hw_notC) hij hwi hwj
  -- Helper: `A^+` is independent in `G`!
  have hAplus_ind : ∀ (C' : CycleVec G 8), C'.verts = C.verts →
      ∀ i j : Fin 8, (G.Adj x (C'.f i) ∨ G.Adj y (C'.f i) ∨ G.Adj w (C'.f i)) →
      (G.Adj x (C'.f j) ∨ G.Adj y (C'.f j) ∨ G.Adj w (C'.f j)) → i ≠ j →
      ¬ G.Adj (C'.f (nextIdx i)) (C'.f (nextIdx j)) := by
    intro C' hCv i j hi hj hij hadj
    -- Rotate `C'` by `i` so `i = 0`, `nextIdx i = 1`, `j ∈ {2, 3, 4, 5, 6}`!
    let C1 := rotCycle_s3 C' i
    have hC1v : C1.verts = C.verts := (rotCycle_verts_s3 C' i).trans hCv
    obtain ⟨j', hj'_eq⟩ : ∃ j' : Fin 8, j' = ⟨(j.val + 8 - i.val) % 8, Nat.mod_lt _ (by omega)⟩ := ⟨_, rfl⟩
    have hj'0 : j' ≠ 0 := fun h => hij (by have := congrArg Fin.val (hj'_eq.symm.trans h); dsimp only at this; ext; omega)
    have h0_mem : G.Adj x (C1.f 0) ∨ G.Adj y (C1.f 0) ∨ G.Adj w (C1.f 0) := by
      have h0eq : C1.f 0 = C'.f i := by dsimp only [C1, rotCycle_s3]; congr 1; ext; simp [Nat.mod_eq_of_lt i.isLt]
      rwa [h0eq]
    have hj'_mem : G.Adj x (C1.f j') ∨ G.Adj y (C1.f j') ∨ G.Adj w (C1.f j') := by
      have hjeq : C1.f j' = C'.f j := by dsimp only [C1, rotCycle_s3]; congr 1; ext; rw [hj'_eq]; dsimp only; omega
      rwa [hjeq]
    have h1_j'1 : G.Adj (C1.f 1) (C1.f (nextIdx j')) := by
      dsimp only [C1, rotCycle_s3]; convert hadj using 2
      · ext; simp [nextIdx, Nat.add_comm]
      · ext; simp [nextIdx]; rw [hj'_eq]; dsimp only; omega
    have hd2 := hA_ind C1 hC1v 0 j' h0_mem hj'_mem hj'0.symm
    have hxC : ∀ k : Fin 8, x ≠ C1.f k := fun k h => hx_notC (hC1v ▸ h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
    have hyC : ∀ k : Fin 8, y ≠ C1.f k := fun k h => hy_notC (hC1v ▸ h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
    have hwC : ∀ k : Fin 8, w ≠ C1.f k := fun k h => hw_notC (hC1v ▸ h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
    have hCx : ∀ k : Fin 8, C1.f k ≠ x := fun k => (hxC k).symm
    have hCy : ∀ k : Fin 8, C1.f k ≠ y := fun k => (hyC k).symm
    have hCw : ∀ k : Fin 8, C1.f k ≠ w := fun k => (hwC k).symm
    -- Build the 8-vertex path `Q` on `C1` from `C1.f 0` to `C1.f j'` via `C1.f 1 ~ C1.f (j'+1)`!
    -- Specifically, `L_C = [0, 7, ..., j'+1, 1, 2, ..., j']` (length 8, visits all of `C1`, starts at `0`, ends at `j'`)!
    have hpath_C : ∃ P : PathVec G 7, (∀ k, P.f k ∈ C1.verts) ∧ P.f 0 = C1.f 0 ∧ P.f (Fin.last 7) = C1.f j' := by
      have hmk : ∀ L : List V, (hl : L.length = 8) → L.Nodup → (∀ v ∈ L, v ∈ C1.verts) → L.IsChain G.Adj →
          L.head (List.ne_nil_of_length_pos (by rw [hl]; decide)) = C1.f 0 →
          L.getLast (List.ne_nil_of_length_pos (by rw [hl]; decide)) = C1.f j' →
          ∃ P : PathVec G 7, (∀ k, P.f k ∈ C1.verts) ∧ P.f 0 = C1.f 0 ∧ P.f (Fin.last 7) = C1.f j' := by
        intro L hl hnd hsub hch hhd hgl
        let P : PathVec G 7 := {
          f := fun k => L.get ⟨k.val, hl ▸ k.isLt⟩
          inj := fun a b h => Fin.ext (Fin.mk.inj ((List.nodup_iff_injective_get.mp hnd) h))
          adj := fun k => by have := List.isChain_iff_getElem.mp hch k.val (by omega); simp only [List.get_eq_getElem]; exact this
        }
        refine ⟨P, fun k => hsub _ (List.get_mem L _), ?_, ?_⟩
        · dsimp only [P]; rw [List.get_eq_getElem, ← hhd, List.head_eq_getElem]; rfl
        · dsimp only [P]; rw [List.get_eq_getElem, ← hgl, List.getLast_eq_getElem]; congr 1; simp [Fin.last, hl]
      fin_cases j' <;> simp [cycDistU] at hd2
      · exact hmk [C1.f 0, C1.f 7, C1.f 6, C1.f 5, C1.f 4, C1.f 3, C1.f 1, C1.f 2] rfl
          (by simp [C1.inj.eq_iff]) (fun v hv => by simp at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
          (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C1.adj 7).symm, (C1.adj 6).symm, (C1.adj 5).symm, (C1.adj 4).symm, (C1.adj 3).symm, h1_j'1.symm, C1.adj 1⟩) rfl rfl
      · exact hmk [C1.f 0, C1.f 7, C1.f 6, C1.f 5, C1.f 4, C1.f 1, C1.f 2, C1.f 3] rfl
          (by simp [C1.inj.eq_iff]) (fun v hv => by simp at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
          (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C1.adj 7).symm, (C1.adj 6).symm, (C1.adj 5).symm, (C1.adj 4).symm, h1_j'1.symm, C1.adj 1, C1.adj 2⟩) rfl rfl
      · exact hmk [C1.f 0, C1.f 7, C1.f 6, C1.f 5, C1.f 1, C1.f 2, C1.f 3, C1.f 4] rfl
          (by simp [C1.inj.eq_iff]) (fun v hv => by simp at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
          (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C1.adj 7).symm, (C1.adj 6).symm, (C1.adj 5).symm, h1_j'1.symm, C1.adj 1, C1.adj 2, C1.adj 3⟩) rfl rfl
      · exact hmk [C1.f 0, C1.f 7, C1.f 6, C1.f 1, C1.f 2, C1.f 3, C1.f 4, C1.f 5] rfl
          (by simp [C1.inj.eq_iff]) (fun v hv => by simp at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
          (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C1.adj 7).symm, (C1.adj 6).symm, h1_j'1.symm, C1.adj 1, C1.adj 2, C1.adj 3, C1.adj 4⟩) rfl rfl
      · exact hmk [C1.f 0, C1.f 7, C1.f 1, C1.f 2, C1.f 3, C1.f 4, C1.f 5, C1.f 6] rfl
          (by simp [C1.inj.eq_iff]) (fun v hv => by simp at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
          (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C1.adj 7).symm, h1_j'1.symm, C1.adj 1, C1.adj 2, C1.adj 3, C1.adj 4, C1.adj 5⟩) rfl rfl
    obtain ⟨P, hPC, hP0, hPl⟩ := hpath_C
    have hP_ne : ∀ r ∉ C1.verts, ∀ k, P.f k ≠ r := fun r hr k h => hr (h ▸ hPC k)
    have hne_P : ∀ r ∉ C1.verts, ∀ k, r ≠ P.f k := fun r hr k => (hP_ne r hr k).symm
    have hP_list_nd : [P.f 0, P.f 1, P.f 2, P.f 3, P.f 4, P.f 5, P.f 6, P.f 7].Nodup := by
      simp [P.inj.eq_iff]
    have hP_ch : [P.f 0, P.f 1, P.f 2, P.f 3, P.f 4, P.f 5, P.f 6, P.f 7].IsChain G.Adj := by
      simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨P.adj 0, P.adj 1, P.adj 2, P.adj 3, P.adj 4, P.adj 5, P.adj 6⟩
    -- Close the 9-cycle (same endpoint), 10-cycle (`x` and `y`), or 11-Ham-path (`{x, y}` and `w`)!
    have hcyc9 : ∀ r ∉ C1.verts, G.Adj r (P.f 0) → G.Adj r (P.f (Fin.last 7)) → False := fun r hr hr0 hrl =>
      no_cycle_chain_s3 G hmax (m := 9) (by omega) (by omega) [r, P.f 0, P.f 1, P.f 2, P.f 3, P.f 4, P.f 5, P.f 6, P.f 7] rfl
        (by simp [P.inj.eq_iff, hP_ne r hr, hne_P r hr])
        (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨hr0, P.adj 0, P.adj 1, P.adj 2, P.adj 3, P.adj 4, P.adj 5, P.adj 6⟩)
        hrl.symm
    have hcyc10 : ∀ a b : V, a ∉ C1.verts → b ∉ C1.verts → G.Adj a b → G.Adj a (P.f 0) → G.Adj b (P.f (Fin.last 7)) → False := fun a b ha hb hab ha0 hbl =>
      no_cycle_chain_s3 G hmax (m := 10) (by omega) (by omega) [b, a, P.f 0, P.f 1, P.f 2, P.f 3, P.f 4, P.f 5, P.f 6, P.f 7] rfl
        (by simp [P.inj.eq_iff, hP_ne a ha, hP_ne b hb, hne_P a ha, hne_P b hb, hab.ne, hab.ne.symm])
        (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨hab.symm, ha0, P.adj 0, P.adj 1, P.adj 2, P.adj 3, P.adj 4, P.adj 5, P.adj 6⟩)
        hbl.symm
    have hham11_a : ∀ a b : V, a ∉ C1.verts → b ∉ C1.verts → G.Adj a b → a ≠ w → b ≠ w → G.Adj a (P.f 0) → G.Adj w (P.f (Fin.last 7)) → False :=
      fun a b ha hb hab haw hbw ha0 hwl =>
      hnt (isTraceable_chain_s3 G [b, a, P.f 0, P.f 1, P.f 2, P.f 3, P.f 4, P.f 5, P.f 6, P.f 7, w] (by simp [hn11])
        (by simp [P.inj.eq_iff, hP_ne a ha, hP_ne b hb, hP_ne w (by rw [hC1v]; exact hw_notC), hne_P a ha, hne_P b hb, hne_P w (by rw [hC1v]; exact hw_notC), hab.ne, hab.ne.symm, haw, hbw, haw.symm, hbw.symm])
        (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨hab.symm, ha0, P.adj 0, P.adj 1, P.adj 2, P.adj 3, P.adj 4, P.adj 5, P.adj 6, hwl.symm⟩))
    have hham11_b : ∀ a b : V, a ∉ C1.verts → b ∉ C1.verts → G.Adj a b → a ≠ w → b ≠ w → G.Adj w (P.f 0) → G.Adj a (P.f (Fin.last 7)) → False :=
      fun a b ha hb hab haw hbw hw0 hal =>
      hnt (isTraceable_chain_s3 G [w, P.f 0, P.f 1, P.f 2, P.f 3, P.f 4, P.f 5, P.f 6, P.f 7, a, b] (by simp [hn11])
        (by simp [P.inj.eq_iff, hP_ne a ha, hP_ne b hb, hP_ne w (by rw [hC1v]; exact hw_notC), hne_P a ha, hne_P b hb, hne_P w (by rw [hC1v]; exact hw_notC), hab.ne, hab.ne.symm, haw, hbw, haw.symm, hbw.symm])
        (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨hw0, P.adj 0, P.adj 1, P.adj 2, P.adj 3, P.adj 4, P.adj 5, P.adj 6, hal.symm, hab⟩))
    rcases h0_mem with hx0 | hy0 | hw0 <;> rcases hj'_mem with hxj | hyj | hwj
    · exact hcyc9 x (by rw [hC1v]; exact hx_notC) (by rw [hP0]; exact hx0) (by rw [hPl]; exact hxj)
    · exact hcyc10 x y (by rw [hC1v]; exact hx_notC) (by rw [hC1v]; exact hy_notC) hxy (by rw [hP0]; exact hx0) (by rw [hPl]; exact hyj)
    · exact hham11_a x y (by rw [hC1v]; exact hx_notC) (by rw [hC1v]; exact hy_notC) hxy hxw hyw (by rw [hP0]; exact hx0) (by rw [hPl]; exact hwj)
    · exact hcyc10 y x (by rw [hC1v]; exact hy_notC) (by rw [hC1v]; exact hx_notC) hxy.symm (by rw [hP0]; exact hy0) (by rw [hPl]; exact hxj)
    · exact hcyc9 y (by rw [hC1v]; exact hy_notC) (by rw [hP0]; exact hy0) (by rw [hPl]; exact hyj)
    · exact hham11_a y x (by rw [hC1v]; exact hy_notC) (by rw [hC1v]; exact hx_notC) hxy.symm hyw hxw (by rw [hP0]; exact hy0) (by rw [hPl]; exact hwj)
    · exact hham11_b x y (by rw [hC1v]; exact hx_notC) (by rw [hC1v]; exact hy_notC) hxy hxw hyw (by rw [hP0]; exact hw0) (by rw [hPl]; exact hxj)
    · exact hham11_b y x (by rw [hC1v]; exact hy_notC) (by rw [hC1v]; exact hx_notC) hxy.symm hyw hxw (by rw [hP0]; exact hw0) (by rw [hPl]; exact hyj)
    · exact hcyc9 w (by rw [hC1v]; exact hw_notC) (by rw [hP0]; exact hw0) (by rw [hPl]; exact hwj)
  -- `K = {x, y}` has 2 distinct attachments on `C`!
  let K := R.filter (fun t => ReachIn G R x t)
  have hK_eq : K = {x, y} := by
    ext t; simp only [K, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨htR, hr⟩
      change t ∈ Finset.univ \ C.verts at htR; rw [hR_eq] at htR; simp at htR
      rcases htR with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exfalso
        obtain ⟨p, P, hPR, hP0, hPl⟩ := reachIn_to_pathVec_s3 G R hr
        cases p with
        | zero => exact hxw (hP0.symm.trans hPl)
        | succ m => exact hnow (P.f (Fin.last m).castSucc) (hPR _) ((hPl ▸ P.adj (Fin.last m)).symm)
    · rintro (rfl | rfl)
      · exact ⟨hxR, rIn_refl_s3 hxR⟩
      · exact ⟨hyR, rIn_step_s3 hxR hyR hxy⟩
  obtain ⟨a, haK, b, hbK, hab, ia, ib, hiab, haia, hbib⟩ :=
    exists_two_diff_attach_of_K_ge2 G h2 C hxR (show 2 ≤ K.card by rw [hK_eq, Finset.card_pair hxy.ne])
  change a ∈ K at haK; change b ∈ K at hbK; rw [hK_eq] at haK hbK; simp at haK hbK
  -- Orient `(x', y')` = `(a, b)` and rotate + possibly reverse `C` so `a ~ C'.f 0, b ~ C'.f j0` with `j0 ∈ {3, 4}`!
  have hd_ab : 3 ≤ cycDistU 8 ia.1 ib.1 := longest_cycle_edge_dist_ge3_s3 C hmax
    (by rcases haK with rfl | rfl <;> assumption) (by rcases hbK with rfl | rfl <;> assumption)
    (by rcases haK with rfl | rfl <;> rcases hbK with rfl | rfl <;> first | exact absurd rfl hab | exact hxy | exact hxy.symm)
    hiab haia hbib
  let C1 := rotCycle_s3 C ia
  have hC1v : C1.verts = C.verts := rotCycle_verts_s3 C ia
  obtain ⟨j1, hj1_eq⟩ : ∃ j1 : Fin 8, j1 = ⟨(ib.val + 8 - ia.val) % 8, Nat.mod_lt _ (by omega)⟩ := ⟨_, rfl⟩
  have ha0_1 : G.Adj a (C1.f 0) := by dsimp only [C1, rotCycle_s3]; convert haia using 2; ext; simp [Nat.mod_eq_of_lt ia.isLt]
  have hbj1_1 : G.Adj b (C1.f j1) := by dsimp only [C1, rotCycle_s3]; convert hbib using 2; ext; rw [hj1_eq]; dsimp only; omega
  have hj1_range : j1 = 3 ∨ j1 = 4 ∨ j1 = 5 := by
    have hval := congrArg Fin.val hj1_eq; dsimp only at hval
    unfold cycDistU at hd_ab; fin_cases j1 <;> omega
  -- If `j1 = 5`, reverse `C1` so `j0 = 3`!
  obtain ⟨C', hC'v, j0, hj0_34, ha0, hbj0⟩ :
      ∃ (C' : CycleVec G 8), C'.verts = C.verts ∧ ∃ j0 : Fin 8, (j0 = 3 ∨ j0 = 4) ∧ G.Adj a (C'.f 0) ∧ G.Adj b (C'.f j0) := by
    rcases hj1_range with rfl | rfl | rfl
    · exact ⟨C1, hC1v, 3, Or.inl rfl, ha0_1, hbj1_1⟩
    · exact ⟨C1, hC1v, 4, Or.inr rfl, ha0_1, hbj1_1⟩
    · refine ⟨revCycle_s3 C1, (revCycle_verts_s3 C1).trans hC1v, 3, Or.inl rfl, ?_, ?_⟩
      · dsimp only [revCycle_s3]; exact ha0_1
      · dsimp only [revCycle_s3]; exact hbj1_1
  -- Let `A = {i : Fin 8 | x ~ C'.f i ∨ y ~ C'.f i ∨ w ~ C'.f i}`!
  let A : Finset (Fin 8) := Finset.univ.filter (fun i : Fin 8 => G.Adj x (C'.f i) ∨ G.Adj y (C'.f i) ∨ G.Adj w (C'.f i))
  have hA_ind' : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 2 ≤ cycDistU 8 i.1 j.1 := fun i hi j hj hij =>
    hA_ind C' hC'v i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 hij
  have hA_le4 : A.card ≤ 4 := by
    have hp : ∀ a b : Fin 8, cycDistU 8 a.1 b.1 < 2 → (A ∩ {a, b}).card ≤ 1 := fun a b hlt =>
      Finset.card_le_one.mpr fun u hu v hv => by
        have hu2 := (Finset.mem_inter.mp hu).2; have hv2 := (Finset.mem_inter.mp hv).2
        simp at hu2 hv2; by_contra huv
        have hd := hA_ind' u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1 huv
        rcases hu2 with hua | hub <;> rcases hv2 with hva | hvb
        · exact absurd (hua.trans hva.symm) huv
        · rw [hua, hvb] at hd; omega
        · rw [hub, hva] at hd; have : cycDistU 8 b.1 a.1 = cycDistU 8 a.1 b.1 := by unfold cycDistU; omega
          omega
        · exact absurd (hub.trans hvb.symm) huv
    have hcov : A ⊆ (A ∩ {0, 1}) ∪ (A ∩ {2, 3}) ∪ (A ∩ {4, 5}) ∪ (A ∩ {6, 7}) := fun i hi => by
      fin_cases i <;> simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, hi, true_and] <;> decide
    have h0 := hp 0 1 (by decide); have h1 := hp 2 3 (by decide)
    have h2' := hp 4 5 (by decide); have h3 := hp 6 7 (by decide)
    have hc := Finset.card_le_card hcov
    have hu1 := Finset.card_union_le ((A ∩ {0, 1}) ∪ (A ∩ {2, 3}) ∪ (A ∩ {4, 5})) (A ∩ {6, 7})
    have hu2 := Finset.card_union_le ((A ∩ {0, 1}) ∪ (A ∩ {2, 3})) (A ∩ {4, 5})
    have hu3 := Finset.card_union_le (A ∩ {0, 1}) (A ∩ {2, 3})
    omega
  -- If `A.card = 4`: `G - A` has 6 components (`{x,y}, {w}, 4` singletons on `C'`), contradicting `IsOneTough (JoinK1 G)`!
  by_cases hA4 : A.card = 4
  · have h0246 : A = {0, 2, 4, 6} := by
      have h0A : (0 : Fin 8) ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by rcases haK with rfl | rfl; exact Or.inl ha0; exact Or.inr (Or.inl ha0)⟩
      rcases indep4_fin8_cases A hA4 hA_ind' with h | h
      · exact h
      · exfalso; rw [h] at h0A; exact absurd h0A (by decide)
    -- Every `i ∈ {0, 2, 4, 6}` is in `A`, so `{1, 3, 5, 7} = A^+` is independent!
    let S : Finset V := {C'.f 0, C'.f 2, C'.f 4, C'.f 6}
    have hS4 : S.card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [C'.inj.eq_iff]),
          Finset.card_insert_of_notMem (by simp [C'.inj.eq_iff]),
          Finset.card_pair (by simp [C'.inj.eq_iff])]
    have hxC' : ∀ k : Fin 8, x ≠ C'.f k := fun k h => hx_notC (hC'v ▸ h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
    have hyC' : ∀ k : Fin 8, y ≠ C'.f k := fun k h => hy_notC (hC'v ▸ h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
    have hwC' : ∀ k : Fin 8, w ≠ C'.f k := fun k h => hw_notC (hC'v ▸ h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
    let col : V → Fin (S.card + 2) := fun v =>
      if v = x ∨ v = y then ⟨0, by omega⟩
      else if v = w then ⟨1, by omega⟩
      else if v = C'.f 1 then ⟨2, by omega⟩
      else if v = C'.f 3 then ⟨3, by omega⟩
      else if v = C'.f 5 then ⟨4, by omega⟩
      else ⟨5, by omega⟩
    exact not_oneTough_joinK1_of_col_s3 G htough S col
      (fun c => by
        have hc : c.val < 6 := by have := c.isLt; omega
        interval_cases hcv : c.val
        · exact ⟨x, by simp [S, hxC'], by ext; simp [col, hcv]⟩
        · exact ⟨w, by simp [S, hwC'], by ext; simp [col, hxw.symm, hyw.symm, hcv]⟩
        · exact ⟨C'.f 1, by simp [S, C'.inj.eq_iff], by ext; simp [col, (hxC' 1).symm, (hyC' 1).symm, (hwC' 1).symm, hcv]⟩
        · exact ⟨C'.f 3, by simp [S, C'.inj.eq_iff], by ext; simp [col, (hxC' 3).symm, (hyC' 3).symm, (hwC' 3).symm, C'.inj.eq_iff, hcv]⟩
        · exact ⟨C'.f 5, by simp [S, C'.inj.eq_iff], by ext; simp [col, (hxC' 5).symm, (hyC' 5).symm, (hwC' 5).symm, C'.inj.eq_iff, hcv]⟩
        · exact ⟨C'.f 7, by simp [S, C'.inj.eq_iff], by ext; simp [col, (hxC' 7).symm, (hyC' 7).symm, (hwC' 7).symm, C'.inj.eq_iff, hcv]⟩)
      (fun u v huS hvS huv => by
        have hmem_out : ∀ t : V, t ∉ S → t ∈ ({x, y, w} : Finset V) ∨ ∃ i ∈ ({0, 2, 4, 6} : Finset (Fin 8)), t = C'.f (nextIdx i) := fun t htS => by
          by_cases htC : t ∈ C'.verts
          · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp htC
            fin_cases k
            · exact absurd (by simp [S]) htS
            · exact Or.inr ⟨0, by decide, rfl⟩
            · exact absurd (by simp [S]) htS
            · exact Or.inr ⟨2, by decide, rfl⟩
            · exact absurd (by simp [S]) htS
            · exact Or.inr ⟨4, by decide, rfl⟩
            · exact absurd (by simp [S]) htS
            · exact Or.inr ⟨6, by decide, rfl⟩
          · have htR : t ∈ Finset.univ \ C.verts := Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, by rw [← hC'v]; exact htC⟩
            rw [hR_eq] at htR; exact Or.inl htR
        have hno_R_odd : ∀ r ∈ ({x, y, w} : Finset V), ∀ i ∈ ({0, 2, 4, 6} : Finset (Fin 8)), ¬ G.Adj r (C'.f (nextIdx i)) := fun r hr i hi hri => by
          have hkA : nextIdx i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp at hr; rcases hr with rfl | rfl | rfl; exact Or.inl hri; exact Or.inr (Or.inl hri); exact Or.inr (Or.inr hri)⟩
          rw [h0246] at hkA; fin_cases i <;> simp [nextIdx] at hi hkA
        have hno_odd : ∀ i j : Fin 8, i ∈ ({0, 2, 4, 6} : Finset (Fin 8)) → j ∈ ({0, 2, 4, 6} : Finset (Fin 8)) → i ≠ j → ¬ G.Adj (C'.f (nextIdx i)) (C'.f (nextIdx j)) :=
          fun i j hi hj hij => hAplus_ind C' hC'v i j (Finset.mem_filter.mp (show i ∈ A by rw [h0246]; exact hi)).2 (Finset.mem_filter.mp (show j ∈ A by rw [h0246]; exact hj)).2 hij
        rcases hmem_out u huS with huR | ⟨iu, hiu, rfl⟩ <;> rcases hmem_out v hvS with hvR | ⟨iv, hiv, rfl⟩
        · simp at huR hvR
          rcases huR with rfl | rfl | rfl <;> rcases hvR with rfl | rfl | rfl
          · exact absurd huv (G.loopless.irrefl _)
          · ext; simp [col]
          · exact absurd huv.symm (hnow _ hxR)
          · ext; simp [col]
          · exact absurd huv (G.loopless.irrefl _)
          · exact absurd huv.symm (hnow _ hyR)
          · exact absurd huv (hnow _ hxR)
          · exact absurd huv (hnow _ hyR)
          · exact absurd huv (G.loopless.irrefl _)
        · exact absurd huv (hno_R_odd u huR iv hiv)
        · exact absurd huv.symm (hno_R_odd v hvR iu hiu)
        · by_cases hij : iu = iv
          · subst hij; exact absurd huv (G.loopless.irrefl _)
          · exact absurd huv (hno_odd iu iv hiu hiv hij))
  · -- `A.card ≤ 3`! Check `j0 = 4` vs `j0 = 3`!
    have hA_le3 : A.card ≤ 3 := by omega
    have hAw_sub : ∀ k : Fin 8, G.Adj w (C'.f k) → k ∈ A := fun k hwk => Finset.mem_filter.mpr ⟨Finset.mem_univ k, Or.inr (Or.inr hwk)⟩
    have hAw_card : (Finset.univ.filter (fun k : Fin 8 => G.Adj w (C'.f k))).card = G.degree w := by
      rw [← G.card_neighborFinset_eq_degree]
      have hEq : (Finset.univ.filter (fun k : Fin 8 => G.Adj w (C'.f k))).image C'.f = G.neighborFinset w := by
        ext t; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨k, hwk, rfl⟩; exact hwk
        · intro hwt
          have htC : t ∈ C'.verts := by rw [hC'v]; by_contra hnc; exact hnow t (Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, hnc⟩) hwt
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp htC; exact ⟨k, hwt, rfl⟩
      rw [← hEq, Finset.card_image_of_injective _ C'.inj]
    have h0A : (0 : Fin 8) ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by rcases haK with rfl | rfl; exact Or.inl ha0; exact Or.inr (Or.inl ha0)⟩
    have hj0A : j0 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ j0, by rcases hbK with rfl | rfl; exact Or.inl hbj0; exact Or.inr (Or.inl hbj0)⟩
    rcases hj0_34 with rfl | rfl
    · -- `j0 = 3`: `0, 3 ∈ A` (`A` indep on `C_8`, `|A| ≤ 3`) → `A ⊆ {0, 3, 5, 6}`!
      have hA_sub4 : A ⊆ {0, 3, 5, 6} := fun k hk => by
        fin_cases k
        · simp
        · exact absurd (hA_ind' 0 h0A 1 hk (by decide)) (by unfold cycDistU; omega)
        · exact absurd (hA_ind' 2 hk 3 hj0A (by decide)) (by unfold cycDistU; omega)
        · simp
        · exact absurd (hA_ind' 3 hj0A 4 hk (by decide)) (by unfold cycDistU; omega)
        · simp
        · simp
        · exact absurd (hA_ind' 0 h0A 7 hk (by decide)) (by unfold cycDistU; omega)
      have h56_not_both : ¬ ((5 : Fin 8) ∈ A ∧ (6 : Fin 8) ∈ A) := fun ⟨h5, h6⟩ =>
        absurd (hA_ind' 5 h5 6 h6 (by decide)) (by unfold cycDistU; omega)
      -- At least one of `{5, 6}` is in `A` (else `A = {0, 3}` → `w = z` and `a, b ≠ z`, so `a, b` BOTH hit `0, 3` AND `w` hits `0, 3`, `d_R(0) ≥ 3`!)
      have h5or6 : (5 : Fin 8) ∈ A ∨ (6 : Fin 8) ∈ A := by
        by_contra hnone; push Not at hnone
        have hA03 : A ⊆ {0, 3} := fun k hk => by
          have := hA_sub4 hk; simp at this
          rcases this with rfl | rfl | rfl | rfl
          · simp
          · simp
          · exact absurd hk hnone.1
          · exact absurd hk hnone.2
        have hdw2 : 2 ≤ G.degree w := twoConn_min_deg_two_s3 G h2 (by omega) w
        have hAw03 : Finset.univ.filter (fun k : Fin 8 => G.Adj w (C'.f k)) = {0, 3} :=
          Finset.eq_of_subset_of_card_le (fun k hk => hA03 (hAw_sub k (Finset.mem_filter.mp hk).2))
            (by rw [Finset.card_pair (by decide), hAw_card]; exact hdw2)
        have hw0 : G.Adj w (C'.f 0) := (Finset.mem_filter.mp (show (0 : Fin 8) ∈ _ by rw [hAw03]; simp)).2
        have hwz : w = z := by by_contra hne; have := hrest w hne; rw [← hAw_card, hAw03, Finset.card_pair (by decide)] at this; omega
        have hbz : b ≠ z := fun h => by rcases hbK with rfl | rfl; exact hxw (h.trans hwz.symm); exact hyw (h.trans hwz.symm)
        have hb0 : G.Adj b (C'.f 0) := by
          have hb_sub : G.neighborFinset b ⊆ {a, C'.f 0, C'.f 3} := fun t ht => by
            have hbt := (G.mem_neighborFinset b t).mp ht
            by_cases htC : t ∈ C'.verts
            · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp htC
              have hkA : k ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ k, by rcases hbK with rfl | rfl; exact Or.inl hbt; exact Or.inr (Or.inl hbt)⟩
              have := hA03 hkA; simp at this; rcases this with rfl | rfl <;> simp
            · have htR : t ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, hC'v ▸ htC⟩
              change t ∈ Finset.univ \ C.verts at htR; rw [hR_eq] at htR; simp at htR
              rcases hbK with rfl | rfl <;> rcases haK with rfl | rfl <;> first | exact absurd rfl hab | skip
              · rcases htR with rfl | rfl | rfl; exact absurd hbt (G.loopless.irrefl _); simp; exact absurd hbt.symm (hnow _ hxR)
              · rcases htR with rfl | rfl | rfl; simp; exact absurd hbt (G.loopless.irrefl _); exact absurd hbt.symm (hnow _ hyR)
          have h3 := hrest b hbz
          have hEq : G.neighborFinset b = {a, C'.f 0, C'.f 3} := Finset.eq_of_subset_of_card_le hb_sub (by
            have ha_notC : a ∉ C'.verts := by rw [hC'v]; rcases haK with rfl | rfl; exact hx_notC; exact hy_notC
            rw [Finset.card_insert_of_notMem (by intro h; simp at h; rcases h with h | h <;> exact ha_notC (h ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)),
                Finset.card_pair (C'.inj.ne (by decide)), G.card_neighborFinset_eq_degree]; exact h3)
          exact (G.mem_neighborFinset b (C'.f 0)).mp (by rw [hEq]; simp)
        have hsub3 : ({a, b, w} : Finset V) ⊆ G.neighborFinset (C'.f 0) ∩ (Finset.univ \ C'.verts) := fun t ht => by
          simp at ht; rcases ht with rfl | rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ha0.symm, by rw [hC'v]; rcases haK with rfl | rfl; exact hxR; exact hyR⟩
          · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hb0.symm, by rw [hC'v]; rcases hbK with rfl | rfl; exact hxR; exact hyR⟩
          · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hw0.symm, by rw [hC'v]; exact hwR⟩
        have hc3 : ({a, b, w} : Finset V).card = 3 := by
          have haw : a ≠ w := by rcases haK with rfl | rfl; exact hxw; exact hyw
          have hbw : b ≠ w := by rcases hbK with rfl | rfl; exact hxw; exact hyw
          rw [Finset.card_insert_of_notMem (by simp [hab, haw]), Finset.card_pair hbw]
        have := Finset.card_le_card hsub3; have := deg_R_le_two_of_deg_le_4 G hle4 C' 0; omega
      -- Rotate/reflect so `A = {0, 3, 5}` with `a0 ~ 0, b0 ~ 3, b0 ~ 5, w ~ 0, 3, 5`!
      -- Notice: if `5 ∈ A`, then `A = {0, 3, 5}`; if `6 ∈ A`, `revCycle` shifted by 3 maps `0↦3, 3↦0, 6↦5` swapping `a ↔ b`!
      have hclose_035 : ∀ (C2 : CycleVec G 8), C2.verts = C.verts → ∀ (a2 b2 : V),
          (a2 = x ∧ b2 = y ∨ a2 = y ∧ b2 = x) →
          (∀ i : Fin 8, (G.Adj x (C2.f i) ∨ G.Adj y (C2.f i) ∨ G.Adj w (C2.f i)) ↔ i ∈ ({0, 3, 5} : Finset (Fin 8))) →
          G.Adj a2 (C2.f 0) → G.Adj b2 (C2.f 3) → False := by
        intro C2 hC2v a2 b2 hab2 hA2 ha2_0 hb2_3
        have ha2b2 : G.Adj a2 b2 := by rcases hab2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hxy; exact hxy.symm
        have ha2w : a2 ≠ w := by rcases hab2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hxw; exact hyw
        have hb2w : b2 ≠ w := by rcases hab2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hyw; exact hxw
        have ha2_notC : a2 ∉ C2.verts := by rw [hC2v]; rcases hab2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hx_notC; exact hy_notC
        have hb2_notC : b2 ∉ C2.verts := by rw [hC2v]; rcases hab2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hy_notC; exact hx_notC
        -- `a2` cannot attach to `3` or `5`? Wait: `a2` CAN'T attach to `5` (`cycDistU 8 5 3 = 2 < 3`!)!
        have ha2_not5 : ¬ G.Adj a2 (C2.f 5) := fun h => by
          have := longest_cycle_edge_dist_ge3_s3 C2 hmax ha2_notC hb2_notC ha2b2 (by decide) h hb2_3
          unfold cycDistU at this; omega
        -- Check `b2 ~ 5` AND `w ~ 0, 5` (actually: `5 ∈ A`, so `b2 ~ 5` or `w ~ 5`! Even better: `b2 ≁ 0` if `a2 ~ 3`? Check: we need `b2 ~ 5` AND `w ~ 0` AND `w ~ 5`!)
        -- Wait: `a2 ≁ 5`! What if `w ~ 5` and `b2 ≁ 5`? Then `N(b2) ⊆ {a2, C2.f 0, C2.f 3}`; if `a2 = z` then `b2 ≠ z` and `w ≠ z`:
        -- `w` has `|A(w)| ≥ 3`, so `w ~ 0, 3, 5`! AND if `b2 ~ 0` too, then `d_R(0) ≥ 3` (`a2, b2, w`!) — CONTRADICTION!
        -- So `b2 ≁ 0` → `b2 ~ 5`! And if `b2 = z` (`b2 ≁ 5`), then `a2 ≠ z` (`a2 ~ 0, 3`) AND `w ≠ z` (`w ~ 0, 3, 5`) → `d_R(3) ≥ 3` (`a2, b2, w`!) — CONTRADICTION!
        -- And if `w = z`: then `a2 ≠ z` (`a2 ~ 0, 3`) AND `b2 ≠ z` (`b2 ~ 0, 3, 5`, since `a2 ≁ 5` and `5 ∈ A`) → wait if `a2 ~ 3` AND `b2 ~ 3` AND `b2 ~ 0` AND `a2 ~ 0`: BOTH `0` AND `3` have `d_R = 2`, so `w` can ONLY hit `5` (`deg(w) = 1 < 2`) — CONTRADICTION!!
        -- THEREFORE ALWAYS: `a2 = z`, `b2 ~ 5`, AND `w ~ 0, 3, 5`!!
        have hno3_2 : ∀ c : Fin 8, G.Adj a2 (C2.f c) → G.Adj b2 (C2.f c) → ¬ G.Adj w (C2.f c) := fun c h1 h2' h3 => by
          have hsub : ({a2, b2, w} : Finset V) ⊆ G.neighborFinset (C2.f c) ∩ (Finset.univ \ C2.verts) := fun t ht => by
            simp at ht; rcases ht with rfl | rfl | rfl
            · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h1.symm, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha2_notC⟩⟩
            · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h2'.symm, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb2_notC⟩⟩
            · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h3.symm, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by rw [hC2v]; exact hw_notC⟩⟩
          have hc3 : ({a2, b2, w} : Finset V).card = 3 := by rw [Finset.card_insert_of_notMem (by simp [ha2b2.ne, ha2w]), Finset.card_pair hb2w]
          have := Finset.card_le_card hsub; have := deg_R_le_two_of_deg_le_4 G hle4 C2 c; omega
        have hsub_a2 : G.neighborFinset a2 ⊆ {b2, C2.f 0, C2.f 3} := fun t ht => by
          have h1 := (G.mem_neighborFinset a2 t).mp ht
          by_cases htC : t ∈ C2.verts
          · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp htC
            have hk : k ∈ ({0, 3, 5} : Finset (Fin 8)) := (hA2 k).mp (by rcases hab2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl h1; exact Or.inr (Or.inl h1))
            simp at hk; rcases hk with rfl | rfl | rfl
            · simp
            · simp
            · exact absurd h1 ha2_not5
          · have htR : t ∈ Finset.univ \ C.verts := Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, by rw [← hC2v]; exact htC⟩
            rw [hR_eq] at htR; simp at htR
            rcases hab2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases htR with htx | hty | htw
              · exact absurd (htx ▸ h1) (G.loopless.irrefl _)
              · simp [hty]
              · exact absurd (htw ▸ h1).symm (hnow _ hxR)
            · rcases htR with htx | hty | htw
              · simp [htx]
              · exact absurd (hty ▸ h1) (G.loopless.irrefl _)
              · exact absurd (htw ▸ h1).symm (hnow _ hyR)
        have hsub_b2 : G.neighborFinset b2 ⊆ {a2, C2.f 0, C2.f 3, C2.f 5} := fun t ht => by
          have h1 := (G.mem_neighborFinset b2 t).mp ht
          by_cases htC : t ∈ C2.verts
          · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp htC
            have hk : k ∈ ({0, 3, 5} : Finset (Fin 8)) := (hA2 k).mp (by rcases hab2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inr (Or.inl h1); exact Or.inl h1)
            simp at hk; rcases hk with rfl | rfl | rfl <;> simp
          · have htR : t ∈ Finset.univ \ C.verts := Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, by rw [← hC2v]; exact htC⟩
            rw [hR_eq] at htR; simp at htR
            rcases hab2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases htR with htx | hty | htw
              · simp [htx]
              · exact absurd (hty ▸ h1) (G.loopless.irrefl _)
              · exact absurd (htw ▸ h1).symm (hnow _ hyR)
            · rcases htR with htx | hty | htw
              · exact absurd (htx ▸ h1) (G.loopless.irrefl _)
              · simp [hty]
              · exact absurd (htw ▸ h1).symm (hnow _ hxR)
        have hsub_w : G.neighborFinset w ⊆ {C2.f 0, C2.f 3, C2.f 5} := fun t ht => by
          have h1 := (G.mem_neighborFinset w t).mp ht
          have htC : t ∈ C2.verts := by rw [hC2v]; by_contra hnc; exact hnow t (Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, hnc⟩) h1
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp htC
          have hk : k ∈ ({0, 3, 5} : Finset (Fin 8)) := (hA2 k).mp (Or.inr (Or.inr h1))
          simp at hk; rcases hk with rfl | rfl | rfl <;> simp
        have htriple : G.Adj w (C2.f 0) ∧ G.Adj w (C2.f 5) ∧ G.Adj b2 (C2.f 5) := by
          have ha2_3_of : a2 ≠ z → G.Adj a2 (C2.f 3) := fun hnz => by
            have h3 := hrest a2 hnz
            have hEq : G.neighborFinset a2 = {b2, C2.f 0, C2.f 3} := Finset.eq_of_subset_of_card_le hsub_a2 (by
              rw [Finset.card_insert_of_notMem (by intro h; simp at h; rcases h with h | h <;> exact hb2_notC (h ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)),
                  Finset.card_pair (C2.inj.ne (by decide)), G.card_neighborFinset_eq_degree]; exact h3)
            exact (G.mem_neighborFinset a2 (C2.f 3)).mp (by rw [hEq]; simp)
          have hb2_5_of : b2 ≠ z → ¬ G.Adj b2 (C2.f 0) → G.Adj b2 (C2.f 5) := fun hnz hno0 => by
            have h3 := hrest b2 hnz
            have hs3 : G.neighborFinset b2 ⊆ {a2, C2.f 3, C2.f 5} := fun t ht => by
              have h1 := hsub_b2 ht; simp at h1; rcases h1 with rfl | rfl | rfl | rfl
              · simp
              · exact absurd ((G.mem_neighborFinset b2 _).mp ht) hno0
              · simp
              · simp
            have hEq : G.neighborFinset b2 = {a2, C2.f 3, C2.f 5} := Finset.eq_of_subset_of_card_le hs3 (by
              rw [Finset.card_insert_of_notMem (by intro h; simp at h; rcases h with h | h <;> exact ha2_notC (h ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)),
                  Finset.card_pair (C2.inj.ne (by decide)), G.card_neighborFinset_eq_degree]; exact h3)
            exact (G.mem_neighborFinset b2 (C2.f 5)).mp (by rw [hEq]; simp)
          by_cases hwz : w = z
          · have ha2_3 := ha2_3_of (hwz ▸ ha2w)
            have hw_not3 := hno3_2 3 ha2_3 hb2_3
            have hsw2 : G.neighborFinset w ⊆ {C2.f 0, C2.f 5} := fun t ht => by
              have h1 := hsub_w ht; simp at h1; rcases h1 with rfl | rfl | rfl
              · simp
              · exact absurd ((G.mem_neighborFinset w _).mp ht) hw_not3
              · simp
            have hdw2 := twoConn_min_deg_two_s3 G h2 (by omega) w
            have hEqw : G.neighborFinset w = {C2.f 0, C2.f 5} := Finset.eq_of_subset_of_card_le hsw2 (by rw [Finset.card_pair (C2.inj.ne (by decide)), G.card_neighborFinset_eq_degree]; exact hdw2)
            have hw0 : G.Adj w (C2.f 0) := (G.mem_neighborFinset w (C2.f 0)).mp (by rw [hEqw]; simp)
            have hw5 : G.Adj w (C2.f 5) := (G.mem_neighborFinset w (C2.f 5)).mp (by rw [hEqw]; simp)
            exact ⟨hw0, hw5, hb2_5_of (hwz ▸ hb2w) (fun hb0 => hno3_2 0 ha2_0 hb0 hw0)⟩
          · have hdw3 := hrest w hwz
            have hEqw : G.neighborFinset w = {C2.f 0, C2.f 3, C2.f 5} := Finset.eq_of_subset_of_card_le hsub_w (by
              rw [Finset.card_insert_of_notMem (by simp [C2.inj.eq_iff]), Finset.card_pair (C2.inj.ne (by decide)), G.card_neighborFinset_eq_degree]; exact hdw3)
            have hw0 : G.Adj w (C2.f 0) := (G.mem_neighborFinset w (C2.f 0)).mp (by rw [hEqw]; simp)
            have hw3 : G.Adj w (C2.f 3) := (G.mem_neighborFinset w (C2.f 3)).mp (by rw [hEqw]; simp)
            have hw5 : G.Adj w (C2.f 5) := (G.mem_neighborFinset w (C2.f 5)).mp (by rw [hEqw]; simp)
            by_cases ha2z : a2 = z
            · exact ⟨hw0, hw5, hb2_5_of (ha2z ▸ ha2b2.ne.symm) (fun hb0 => hno3_2 0 ha2_0 hb0 hw0)⟩
            · exact absurd hw3 (hno3_2 3 (ha2_3_of ha2z) hb2_3)
        obtain ⟨hw0, hw5, hb2_5⟩ := htriple
        -- Now rule out all cross-edges between `{C2.f 4}`, `{C2.f 1, C2.f 2}`, `{C2.f 6, C2.f 7}`!
        have ha2C : ∀ k : Fin 8, a2 ≠ C2.f k := fun k h => ha2_notC (h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
        have hb2C : ∀ k : Fin 8, b2 ≠ C2.f k := fun k h => hb2_notC (h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
        have hw_notC2 : w ∉ C2.verts := by rw [hC2v]; exact hw_notC
        have hwC2 : ∀ k : Fin 8, w ≠ C2.f k := fun k h => hw_notC2 (h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
        have hCa2 : ∀ k : Fin 8, C2.f k ≠ a2 := fun k => (ha2C k).symm
        have hCb2 : ∀ k : Fin 8, C2.f k ≠ b2 := fun k => (hb2C k).symm
        have hCw2 : ∀ k : Fin 8, C2.f k ≠ w := fun k => (hwC2 k).symm
        have hA2_mem : ∀ i : Fin 8, i ∈ ({0, 3, 5} : Finset (Fin 8)) → G.Adj x (C2.f i) ∨ G.Adj y (C2.f i) ∨ G.Adj w (C2.f i) :=
          fun i hi => (hA2 i).mpr hi
        have h14 : ¬ G.Adj (C2.f 1) (C2.f 4) := hAplus_ind C2 hC2v 0 3 (hA2_mem 0 (by decide)) (hA2_mem 3 (by decide)) (by decide)
        have h16 : ¬ G.Adj (C2.f 1) (C2.f 6) := hAplus_ind C2 hC2v 0 5 (hA2_mem 0 (by decide)) (hA2_mem 5 (by decide)) (by decide)
        have h46 : ¬ G.Adj (C2.f 4) (C2.f 6) := hAplus_ind C2 hC2v 3 5 (hA2_mem 3 (by decide)) (hA2_mem 5 (by decide)) (by decide)
        -- `A^-` via `revCycle_s3 C2` (`rev.f 0 = 0, rev.f 1 = 7, rev.f 3 = 5, rev.f 4 = 4, rev.f 5 = 3, rev.f 6 = 2`)!
        let C2r := revCycle_s3 C2
        have hC2rv : C2r.verts = C.verts := (revCycle_verts_s3 C2).trans hC2v
        have h24 : ¬ G.Adj (C2.f 2) (C2.f 4) := fun h => hAplus_ind C2r hC2rv 5 3
          (by dsimp only [C2r, revCycle_s3]; exact hA2_mem 3 (by decide))
          (by dsimp only [C2r, revCycle_s3]; exact hA2_mem 5 (by decide)) (by decide) (by dsimp only [C2r, revCycle_s3]; exact h)
        have h27 : ¬ G.Adj (C2.f 2) (C2.f 7) := fun h => hAplus_ind C2r hC2rv 5 0
          (by dsimp only [C2r, revCycle_s3]; exact hA2_mem 3 (by decide))
          (by dsimp only [C2r, revCycle_s3]; exact hA2_mem 0 (by decide)) (by decide) (by dsimp only [C2r, revCycle_s3]; exact h)
        have h47 : ¬ G.Adj (C2.f 4) (C2.f 7) := fun h => hAplus_ind C2r hC2rv 3 0
          (by dsimp only [C2r, revCycle_s3]; exact hA2_mem 5 (by decide))
          (by dsimp only [C2r, revCycle_s3]; exact hA2_mem 0 (by decide)) (by decide) (by dsimp only [C2r, revCycle_s3]; exact h)
        have h17 : ¬ G.Adj (C2.f 1) (C2.f 7) := fun h =>
          hnt (isTraceable_chain_s3 G [C2.f 4, C2.f 3, C2.f 2, C2.f 1, C2.f 7, C2.f 6, C2.f 5, b2, a2, C2.f 0, w] (by simp [hn11])
            (by simp [ha2C, hb2C, hwC2, hCa2, hCb2, hCw2, C2.inj.eq_iff, ha2b2.ne, ha2b2.ne.symm, ha2w, hb2w, ha2w.symm, hb2w.symm])
            (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C2.adj 3).symm, (C2.adj 2).symm, (C2.adj 1).symm, h, (C2.adj 6).symm, (C2.adj 5).symm, hb2_5.symm, ha2b2.symm, ha2_0, hw0.symm⟩))
        have h26 : ¬ G.Adj (C2.f 2) (C2.f 6) := fun h =>
          hnt (isTraceable_chain_s3 G [w, C2.f 5, C2.f 4, C2.f 3, b2, a2, C2.f 0, C2.f 1, C2.f 2, C2.f 6, C2.f 7] (by simp [hn11])
            (by simp [ha2C, hb2C, hwC2, hCa2, hCb2, hCw2, C2.inj.eq_iff, ha2b2.ne, ha2b2.ne.symm, ha2w, hb2w, ha2w.symm, hb2w.symm])
            (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨hw5, (C2.adj 4).symm, (C2.adj 3).symm, hb2_3.symm, ha2b2.symm, ha2_0, C2.adj 0, C2.adj 1, h, C2.adj 6⟩))
        -- `G - {C2.f 0, C2.f 3, C2.f 5}` has 5 components (`{a2, b2}, {w}, {4}, {1, 2}, {6, 7}`)!
        let S : Finset V := {C2.f 0, C2.f 3, C2.f 5}
        have hS3 : S.card = 3 := by rw [Finset.card_insert_of_notMem (by simp [C2.inj.eq_iff]), Finset.card_pair (C2.inj.ne (by decide))]
        let col : V → Fin (S.card + 2) := fun v =>
          if v = a2 ∨ v = b2 then ⟨0, by omega⟩
          else if v = w then ⟨1, by omega⟩
          else if v = C2.f 4 then ⟨2, by omega⟩
          else if v = C2.f 1 ∨ v = C2.f 2 then ⟨3, by omega⟩
          else ⟨4, by omega⟩
        exact not_oneTough_joinK1_of_col_s3 G htough S col
          (fun c => by
            have hc : c.val < 5 := by have := c.isLt; omega
            interval_cases hcv : c.val
            · exact ⟨a2, by simp [S, ha2C], by ext; simp [col, hcv]⟩
            · exact ⟨w, by simp [S, hwC2], by ext; simp [col, ha2w.symm, hb2w.symm, hcv]⟩
            · exact ⟨C2.f 4, by simp [S, C2.inj.eq_iff], by ext; simp [col, (ha2C 4).symm, (hb2C 4).symm, (hwC2 4).symm, hcv]⟩
            · exact ⟨C2.f 1, by simp [S, C2.inj.eq_iff], by ext; simp [col, (ha2C 1).symm, (hb2C 1).symm, (hwC2 1).symm, C2.inj.eq_iff, hcv]⟩
            · exact ⟨C2.f 6, by simp [S, C2.inj.eq_iff], by ext; simp [col, (ha2C 6).symm, (hb2C 6).symm, (hwC2 6).symm, C2.inj.eq_iff, hcv]⟩)
          (fun u v huS hvS huv => by
            have hmem : ∀ t : V, t ∉ S → t ∈ ({a2, b2, w} : Finset V) ∨ ∃ k ∈ ({1, 2, 4, 6, 7} : Finset (Fin 8)), t = C2.f k := fun t htS => by
              by_cases htC : t ∈ C2.verts
              · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp htC
                fin_cases k
                · exact absurd (by simp [S]) htS
                · exact Or.inr ⟨1, by decide, rfl⟩
                · exact Or.inr ⟨2, by decide, rfl⟩
                · exact absurd (by simp [S]) htS
                · exact Or.inr ⟨4, by decide, rfl⟩
                · exact absurd (by simp [S]) htS
                · exact Or.inr ⟨6, by decide, rfl⟩
                · exact Or.inr ⟨7, by decide, rfl⟩
              · have htR : t ∈ Finset.univ \ C.verts := Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, by rw [← hC2v]; exact htC⟩
                rw [hR_eq] at htR; simp at htR
                apply Or.inl; rcases htR with rfl | rfl | rfl
                · rcases hab2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
                · rcases hab2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
                · simp
            have hno_R_C : ∀ r ∈ ({a2, b2, w} : Finset V), ∀ k ∈ ({1, 2, 4, 6, 7} : Finset (Fin 8)), ¬ G.Adj r (C2.f k) := fun r hr k hk hrk => by
              have hkA : k ∈ ({0, 3, 5} : Finset (Fin 8)) := (hA2 k).mp (by
                simp at hr; rcases hab2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hr with rfl | rfl | rfl
                · exact Or.inl hrk
                · exact Or.inr (Or.inl hrk)
                · exact Or.inr (Or.inr hrk)
                · exact Or.inr (Or.inl hrk)
                · exact Or.inl hrk
                · exact Or.inr (Or.inr hrk))
              fin_cases k <;> simp at hk hkA
            have ha2R : a2 ∈ R := by rcases hab2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hxR; exact hyR
            have hb2R : b2 ∈ R := by rcases hab2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hyR; exact hxR
            rcases hmem u huS with huR | ⟨ku, hku, rfl⟩ <;> rcases hmem v hvS with hvR | ⟨kv, hkv, rfl⟩
            · simp at huR hvR
              rcases huR with rfl | rfl | rfl <;> rcases hvR with rfl | rfl | rfl
              · exact absurd huv (G.loopless.irrefl _)
              · ext; simp [col]
              · exact absurd huv.symm (hnow _ ha2R)
              · ext; simp [col]
              · exact absurd huv (G.loopless.irrefl _)
              · exact absurd huv.symm (hnow _ hb2R)
              · exact absurd huv (hnow _ ha2R)
              · exact absurd huv (hnow _ hb2R)
              · exact absurd huv (G.loopless.irrefl _)
            · exact absurd huv (hno_R_C u huR kv hkv)
            · exact absurd huv.symm (hno_R_C v hvR ku hku)
            · fin_cases ku <;> simp at hku <;> fin_cases kv <;> simp at hkv
              · exact absurd huv (G.loopless.irrefl _)
              · ext; simp [col, (ha2C 1).symm, (hb2C 1).symm, (hwC2 1).symm, (ha2C 2).symm, (hb2C 2).symm, (hwC2 2).symm, C2.inj.eq_iff]
              · exact absurd huv h14
              · exact absurd huv h16
              · exact absurd huv h17
              · ext; simp [col, (ha2C 1).symm, (hb2C 1).symm, (hwC2 1).symm, (ha2C 2).symm, (hb2C 2).symm, (hwC2 2).symm, C2.inj.eq_iff]
              · exact absurd huv (G.loopless.irrefl _)
              · exact absurd huv h24
              · exact absurd huv h26
              · exact absurd huv h27
              · exact absurd huv.symm h14
              · exact absurd huv.symm h24
              · exact absurd huv (G.loopless.irrefl _)
              · exact absurd huv h46
              · exact absurd huv h47
              · exact absurd huv.symm h16
              · exact absurd huv.symm h26
              · exact absurd huv.symm h46
              · exact absurd huv (G.loopless.irrefl _)
              · ext; simp [col, (ha2C 6).symm, (hb2C 6).symm, (hwC2 6).symm, (ha2C 7).symm, (hb2C 7).symm, (hwC2 7).symm, C2.inj.eq_iff]
              · exact absurd huv.symm h17
              · exact absurd huv.symm h27
              · exact absurd huv.symm h47
              · ext; simp [col, (ha2C 6).symm, (hb2C 6).symm, (hwC2 6).symm, (ha2C 7).symm, (hb2C 7).symm, (hwC2 7).symm, C2.inj.eq_iff]
              · exact absurd huv (G.loopless.irrefl _))
      rcases h5or6 with h5 | h6
      · exact hclose_035 C' hC'v a b (by rcases haK with rfl | rfl <;> rcases hbK with rfl | rfl <;> first | exact absurd rfl hab | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩)
          (fun i => ⟨fun hi => by
              have hiA : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
              have := hA_sub4 hiA; simp at this; rcases this with rfl | rfl | rfl | rfl
              · simp
              · simp
              · simp
              · exact absurd ⟨h5, hiA⟩ h56_not_both,
            fun hi => by
              simp at hi; rcases hi with rfl | rfl | rfl
              · exact (Finset.mem_filter.mp h0A).2
              · exact (Finset.mem_filter.mp hj0A).2
              · exact (Finset.mem_filter.mp h5).2⟩)
          ha0 hbj0
      · -- `6 ∈ A`: reflect `C'` via `C2 := rotCycle_s3 (revCycle_s3 C') 5`? Check: `(revCycle_s3 C').f k = C'.f ((8-k)%8)`:
        -- `k=0 ↦ 0, k=3 ↦ 5, k=5 ↦ 3, k=2 ↦ 6`! Rotate `revCycle_s3 C'` by `5`:
        -- `f 0 = C'.f ((8-5)%8) = C'.f 3` (`~ b`!), `f 3 = C'.f ((8-0)%8) = C'.f 0` (`~ a`!), `f 5 = C'.f ((8-2)%8) = C'.f 6` (`∈ A`!)!
        let C2 := rotCycle_s3 (revCycle_s3 C') 5
        have hC2v : C2.verts = C.verts := (rotCycle_verts_s3 _ _).trans ((revCycle_verts_s3 C').trans hC'v)
        exact hclose_035 C2 hC2v b a (by rcases haK with rfl | rfl <;> rcases hbK with rfl | rfl <;> first | exact absurd rfl hab | exact Or.inr ⟨rfl, rfl⟩ | exact Or.inl ⟨rfl, rfl⟩)
          (fun i => by
            dsimp only [C2, rotCycle_s3, revCycle_s3]
            have hmem : ∀ k : Fin 8, (G.Adj x (C'.f k) ∨ G.Adj y (C'.f k) ∨ G.Adj w (C'.f k)) ↔ k ∈ ({0, 3, 6} : Finset (Fin 8)) := fun k =>
              ⟨fun hk => by
                have hkA : k ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
                have := hA_sub4 hkA; simp at this; rcases this with rfl | rfl | rfl | rfl
                · simp
                · simp
                · exact absurd ⟨hkA, h6⟩ h56_not_both
                · simp,
               fun hk => by
                simp at hk; rcases hk with rfl | rfl | rfl
                · exact (Finset.mem_filter.mp h0A).2
                · exact (Finset.mem_filter.mp hj0A).2
                · exact (Finset.mem_filter.mp h6).2⟩
            rw [hmem]; exact fin8_rev5_036 i)
          (by dsimp only [C2, rotCycle_s3, revCycle_s3]; exact hbj0)
          (by dsimp only [C2, rotCycle_s3, revCycle_s3]; exact ha0)
    · -- `j0 = 4`: `0, 4 ∈ A`, `A ⊆ {0, 2, 4, 6}` and `|A| ≤ 3`, so WLOG `6 ∉ A` (`A ⊆ {0, 2, 4}`) or `2 ∉ A` (`A ⊆ {0, 4, 6}`)!
      -- Either way `a` and `b` can ONLY attach to `{0, 4}` (since `2, 6` have `cycDistU = 2 < 3` from `0` and `4`!)!
      have hA_even : A ⊆ {0, 2, 4, 6} := fun k hk => by
        fin_cases k
        · simp
        · exact absurd (hA_ind' 0 h0A 1 hk (by decide)) (by unfold cycDistU; omega)
        · simp
        · exact absurd (hA_ind' 3 hk 4 hj0A (by decide)) (by unfold cycDistU; omega)
        · simp
        · exact absurd (hA_ind' 4 hj0A 5 hk (by decide)) (by unfold cycDistU; omega)
        · simp
        · exact absurd (hA_ind' 0 h0A 7 hk (by decide)) (by unfold cycDistU; omega)
      have ha_only04 : ∀ k : Fin 8, G.Adj a (C'.f k) → k = 0 ∨ k = 4 := fun k hak => by
        have hkA : k ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ k, by rcases haK with rfl | rfl; exact Or.inl hak; exact Or.inr (Or.inl hak)⟩
        have hke := hA_even hkA
        by_contra h04; push Not at h04
        have := longest_cycle_edge_dist_ge3_s3 C' hmax (by rw [hC'v]; rcases haK with rfl | rfl; exact hx_notC; exact hy_notC)
          (by rw [hC'v]; rcases hbK with rfl | rfl; exact hx_notC; exact hy_notC)
          (by rcases haK with rfl | rfl <;> rcases hbK with rfl | rfl <;> first | exact absurd rfl hab | exact hxy | exact hxy.symm)
          h04.2 hak hbj0
        fin_cases k <;> simp [cycDistU] at this h04 hke
      have hb_only04 : ∀ k : Fin 8, G.Adj b (C'.f k) → k = 0 ∨ k = 4 := fun k hbk => by
        have hkA : k ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ k, by rcases hbK with rfl | rfl; exact Or.inl hbk; exact Or.inr (Or.inl hbk)⟩
        have hke := hA_even hkA
        by_contra h04; push Not at h04
        have := longest_cycle_edge_dist_ge3_s3 C' hmax (by rw [hC'v]; rcases hbK with rfl | rfl; exact hx_notC; exact hy_notC)
          (by rw [hC'v]; rcases haK with rfl | rfl; exact hx_notC; exact hy_notC)
          (by rcases haK with rfl | rfl <;> rcases hbK with rfl | rfl <;> first | exact absurd rfl hab | exact hxy.symm | exact hxy)
          h04.1 hbk ha0
        fin_cases k <;> simp [cycDistU] at this h04 hke
      -- At most one of `{a, b, w}` is `z`!
      have hboth_of_nz : ∀ v : V, (v = a ∨ v = b) → v ≠ z → G.Adj v (C'.f 0) ∧ G.Adj v (C'.f 4) := by
        intro v hv hvz
        have hv_sub : G.neighborFinset v ⊆ {if v = a then b else a, C'.f 0, C'.f 4} := fun t ht => by
          have hvt := (G.mem_neighborFinset v t).mp ht
          by_cases htC : t ∈ C'.verts
          · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp htC
            rcases hv with rfl | rfl
            · rcases ha_only04 k hvt with rfl | rfl <;> simp
            · rcases hb_only04 k hvt with rfl | rfl <;> simp
          · have htR : t ∈ Finset.univ \ C.verts := Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, by rw [← hC'v]; exact htC⟩
            rw [hR_eq] at htR; simp at htR
            have hvR : v ∈ R := by
              rcases hv with rfl | rfl
              · rcases haK with rfl | rfl; exact hxR; exact hyR
              · rcases hbK with rfl | rfl; exact hxR; exact hyR
            have htw : t ≠ w := fun h => hnow v hvR (h ▸ hvt).symm
            have htv : t ≠ v := (G.ne_of_adj hvt).symm
            have htab : t = a ∨ t = b := by
              rcases haK with hax | hay <;> rcases hbK with hbx | hby
              · exact absurd (hax.trans hbx.symm) hab
              · rcases htR with htx | hty | htw'
                · exact Or.inl (htx.trans hax.symm)
                · exact Or.inr (hty.trans hby.symm)
                · exact absurd htw' htw
              · rcases htR with htx | hty | htw'
                · exact Or.inr (htx.trans hbx.symm)
                · exact Or.inl (hty.trans hay.symm)
                · exact absurd htw' htw
              · exact absurd (hay.trans hby.symm) hab
            rcases hv with rfl | rfl
            · rcases htab with hta | htb
              · exact absurd hta htv
              · simp [htb]
            · rcases htab with hta | htb
              · simp [hta, hab.symm]
              · exact absurd htb htv
        have h3 := hrest v hvz
        have hEq : G.neighborFinset v = {if v = a then b else a, C'.f 0, C'.f 4} := Finset.eq_of_subset_of_card_le hv_sub (by
          have ho_notC : (if v = a then b else a) ∉ C'.verts := by
            rw [hC'v]; split_ifs <;> (rcases haK with rfl | rfl <;> rcases hbK with rfl | rfl <;> first | exact hx_notC | exact hy_notC)
          rw [Finset.card_insert_of_notMem (by intro h; simp at h; rcases h with h | h <;> exact ho_notC (h ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)),
              Finset.card_pair (C'.inj.ne (by decide)), G.card_neighborFinset_eq_degree]; exact h3)
        exact ⟨(G.mem_neighborFinset v (C'.f 0)).mp (by rw [hEq]; simp), (G.mem_neighborFinset v (C'.f 4)).mp (by rw [hEq]; simp)⟩
      have hno3_c : ∀ c : Fin 8, G.Adj a (C'.f c) → G.Adj b (C'.f c) → ¬ G.Adj w (C'.f c) := fun c h1 h2' h3 => by
        have hsub : ({a, b, w} : Finset V) ⊆ G.neighborFinset (C'.f c) ∩ (Finset.univ \ C'.verts) := fun t ht => by
          simp at ht; rcases ht with rfl | rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h1.symm, by rw [hC'v]; rcases haK with rfl | rfl; exact hxR; exact hyR⟩
          · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h2'.symm, by rw [hC'v]; rcases hbK with rfl | rfl; exact hxR; exact hyR⟩
          · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h3.symm, by rw [hC'v]; exact hwR⟩
        have haw : a ≠ w := by rcases haK with rfl | rfl; exact hxw; exact hyw
        have hbw : b ≠ w := by rcases hbK with rfl | rfl; exact hxw; exact hyw
        have hc3 : ({a, b, w} : Finset V).card = 3 := by rw [Finset.card_insert_of_notMem (by simp [hab, haw]), Finset.card_pair hbw]
        have := Finset.card_le_card hsub; have := deg_R_le_two_of_deg_le_4 G hle4 C' c; omega
      by_cases hwz : w = z
      · have ha04 := hboth_of_nz a (Or.inl rfl) (by rw [← hwz]; rcases haK with rfl | rfl; exact hxw; exact hyw)
        have hb04 := hboth_of_nz b (Or.inr rfl) (by rw [← hwz]; rcases hbK with rfl | rfl; exact hxw; exact hyw)
        have hw_not0 := hno3_c 0 ha04.1 hb04.1
        have hw_not4 := hno3_c 4 ha04.2 hb04.2
        have hAw_sub26 : Finset.univ.filter (fun k : Fin 8 => G.Adj w (C'.f k)) ⊆ {2, 6} := fun k hk => by
          have hkA := hAw_sub k (Finset.mem_filter.mp hk).2
          have := hA_even hkA; simp at this; rcases this with rfl | rfl | rfl | rfl
          · exact absurd (Finset.mem_filter.mp hk).2 hw_not0
          · simp
          · exact absurd (Finset.mem_filter.mp hk).2 hw_not4
          · simp
        have hdw2 := twoConn_min_deg_two_s3 G h2 (by omega) w
        have hAw26 : Finset.univ.filter (fun k : Fin 8 => G.Adj w (C'.f k)) = {2, 6} :=
          Finset.eq_of_subset_of_card_le hAw_sub26 (by rw [Finset.card_pair (by decide), hAw_card]; exact hdw2)
        have h2A : (2 : Fin 8) ∈ A := hAw_sub 2 (Finset.mem_filter.mp (show (2 : Fin 8) ∈ _ by rw [hAw26]; simp)).2
        have h6A : (6 : Fin 8) ∈ A := hAw_sub 6 (Finset.mem_filter.mp (show (6 : Fin 8) ∈ _ by rw [hAw26]; simp)).2
        have h4le : 4 ≤ A.card := by
          have hs : ({0, 2, 4, 6} : Finset (Fin 8)) ⊆ A := fun k hk => by simp at hk; rcases hk with rfl | rfl | rfl | rfl <;> assumption
          exact (show ({0, 2, 4, 6} : Finset (Fin 8)).card = 4 by decide) ▸ Finset.card_le_card hs
        omega
      · -- `w ≠ z` → `|A w| ≥ 3`, AND `A.card ≤ 3`, so `A w = A` (`0, 4 ∈ A w`)!
        have hdw3 := hrest w hwz
        have hAw_eq_A : Finset.univ.filter (fun k : Fin 8 => G.Adj w (C'.f k)) = A :=
          Finset.eq_of_subset_of_card_le (fun k hk => hAw_sub k (Finset.mem_filter.mp hk).2) (by rw [hAw_card]; omega)
        have hw0 : G.Adj w (C'.f 0) := (Finset.mem_filter.mp (show (0 : Fin 8) ∈ _ by rw [hAw_eq_A]; exact h0A)).2
        have hw4 : G.Adj w (C'.f 4) := (Finset.mem_filter.mp (show (4 : Fin 8) ∈ _ by rw [hAw_eq_A]; exact hj0A)).2
        by_cases haz : a = z
        · have hb04 := hboth_of_nz b (Or.inr rfl) (haz ▸ hab.symm)
          exact hno3_c 0 ha0 hb04.1 hw0
        · have ha04 := hboth_of_nz a (Or.inl rfl) haz
          exact hno3_c 4 ha04.2 hbj0 hw4

/-- At `n = 11`, a nontraceable 2-connected graph with `Ls < 6` and `∀ v ≠ z, deg(v) ≥ 3`
    cannot have longest cycle `ℓ = 8`. -/
private lemma n11_longest_not_8 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h2 : IsTwoConnected G) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hle4 : ∀ v : V, G.degree v ≤ 4) (htough : IsOneTough (JoinK1 G))
    (hn11 : Fintype.card V = 11) (hnt : ¬ IsTraceable G)
    (C : CycleVec G 8) (hmax : ∀ ℓ', 8 < ℓ' → IsEmpty (CycleVec G ℓ')) : False := by
  let R := Finset.univ \ C.verts
  have hR_card : R.card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hn11, C.card_verts]
  obtain ⟨x, hxR⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
  obtain ⟨y, hyR'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hxR, hR_card]; omega : 0 < (R.erase x).card)
  obtain ⟨w, hwR'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hyR', Finset.card_erase_of_mem hxR, hR_card]; omega : 0 < ((R.erase x).erase y).card)
  have hxy : x ≠ y := (Finset.mem_erase.mp hyR').1.symm
  have hyR : y ∈ R := (Finset.mem_erase.mp hyR').2
  have hyw : y ≠ w := (Finset.mem_erase.mp hwR').1.symm
  have hxw : x ≠ w := (Finset.mem_erase.mp (Finset.mem_erase.mp hwR').2).1.symm
  have hwR : w ∈ R := (Finset.mem_erase.mp (Finset.mem_erase.mp hwR').2).2
  have hR_eq : R = {x, y, w} := (Finset.eq_of_subset_of_card_le
    (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> assumption)
    (by rw [Finset.card_insert_of_notMem (by simp [hxy, hxw]), Finset.card_pair hyw, hR_card])).symm
  -- Helper for Subcase 8A: any `P_3` (`u - m - v`) inside `R` immediately yields an 11-vertex Ham path!
  have hno_P3 : ∀ u m v : V, u ∈ R → m ∈ R → v ∈ R → u ≠ v → G.Adj u m → G.Adj m v → False := by
    intro u m v huR hmR hvR huv hum hmv
    have hR3 : R = {u, m, v} := (Finset.eq_of_subset_of_card_le
      (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> assumption)
      (by rw [Finset.card_insert_of_notMem (by simp [hum.ne, huv]), Finset.card_pair hmv.ne, hR_card])).symm
    -- By 2-connectivity (`G - m` connected!), `u` or `v` has an edge to `C.verts`!
    have hex_C : ∃ a b : V, ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) ∧ ∃ i : Fin 8, G.Adj a (C.f i) := by
      by_contra hnone; push Not at hnone
      have hu0_ne : C.f 0 ≠ u := fun h => (Finset.mem_sdiff.mp huR).2 (h ▸ Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
      have hv0_ne : C.f 0 ≠ v := fun h => (Finset.mem_sdiff.mp hvR).2 (h ▸ Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
      have hm0_ne : C.f 0 ≠ m := fun h => (Finset.mem_sdiff.mp hmR).2 (h ▸ Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
      exact no_cut_sub_s3 G h2 {u, v} m u (C.f 0) (by simp) hum.ne (by simp [hu0_ne, hv0_ne]) hm0_ne
        fun s hs _ t hst htm => by
          by_contra htuv
          by_cases htC : t ∈ C.verts
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp htC
            simp at hs; rcases hs with hsu | hsv
            · exact hnone u v (Or.inl ⟨rfl, rfl⟩) i (hsu ▸ hst)
            · exact hnone v u (Or.inr ⟨rfl, rfl⟩) i (hsv ▸ hst)
          · have htR : t ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, htC⟩
            rw [hR3] at htR; simp at htR; rcases htR with rfl | rfl | rfl
            · exact htuv (by simp)
            · exact htm rfl
            · exact htuv (by simp)
    obtain ⟨a, b, hab_uv, i, hai⟩ := hex_C
    let C' := rotCycle_s3 C i
    have hC'v : C'.verts = C.verts := rotCycle_verts_s3 C i
    have ha0 : G.Adj a (C'.f 0) := by dsimp only [C', rotCycle_s3]; convert hai using 2; ext; simp [Nat.mod_eq_of_lt i.isLt]
    have haR : a ∈ R := by rcases hab_uv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact huR; exact hvR
    have hbR : b ∈ R := by rcases hab_uv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hvR; exact huR
    have ham : G.Adj a m := by rcases hab_uv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hum; exact hmv.symm
    have hbm : G.Adj b m := by rcases hab_uv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hmv.symm; exact hum
    have hab : a ≠ b := by rcases hab_uv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact huv; exact huv.symm
    have haC : ∀ k : Fin 8, a ≠ C'.f k := fun k h => (Finset.mem_sdiff.mp haR).2 (hC'v ▸ h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
    have hmC : ∀ k : Fin 8, m ≠ C'.f k := fun k h => (Finset.mem_sdiff.mp hmR).2 (hC'v ▸ h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
    have hbC : ∀ k : Fin 8, b ≠ C'.f k := fun k h => (Finset.mem_sdiff.mp hbR).2 (hC'v ▸ h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
    have hCa' : ∀ k : Fin 8, C'.f k ≠ a := fun k => (haC k).symm
    have hCm' : ∀ k : Fin 8, C'.f k ≠ m := fun k => (hmC k).symm
    have hCb' : ∀ k : Fin 8, C'.f k ≠ b := fun k => (hbC k).symm
    exact hnt (isTraceable_chain_s3 G [b, m, a, C'.f 0, C'.f 1, C'.f 2, C'.f 3, C'.f 4, C'.f 5, C'.f 6, C'.f 7] (by simp [hn11])
      (by simp [haC, hmC, hbC, C'.inj.eq_iff, hab, hab.symm, ham.ne, ham.ne.symm, hbm.ne, hbm.ne.symm])
      (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨hbm, ham.symm, ha0, C'.adj 0, C'.adj 1, C'.adj 2, C'.adj 3, C'.adj 4, C'.adj 5, C'.adj 6⟩))
  -- Split by edges in `G[R]`:
  by_cases he : G.Adj x y ∨ G.Adj x w ∨ G.Adj y w
  · -- At least 1 edge in `R`! Since no `P_3`, it is a SINGLE edge + 1 isolated vertex → `n11_ell8_edge_iso`!
    rcases he with hxy_e | hxw_e | hyw_e
    · exact n11_ell8_edge_iso G h2 z hrest hle4 htough hn11 hnt C hmax hxR hyR hwR hxy_e hxw hyw hR_eq fun u hu hwu => by
        change u ∈ R at hu; rw [hR_eq] at hu; simp at hu; rcases hu with hux | huy | huw
        · exact hno_P3 w x y hwR hxR hyR hyw.symm (hux ▸ hwu) hxy_e
        · exact hno_P3 w y x hwR hyR hxR hxw.symm (huy ▸ hwu) hxy_e.symm
        · exact G.loopless.irrefl w (huw ▸ hwu)
    · exact n11_ell8_edge_iso G h2 z hrest hle4 htough hn11 hnt C hmax hxR hwR hyR hxw_e hxy hyw.symm
        (show Finset.univ \ C.verts = _ by change R = _; rw [hR_eq]; ext t; simp; tauto) fun u hu hyu => by
        change u ∈ R at hu; rw [hR_eq] at hu; simp at hu; rcases hu with hux | huy | huw
        · exact hno_P3 y x w hyR hxR hwR hyw (hux ▸ hyu) hxw_e
        · exact G.loopless.irrefl y (huy ▸ hyu)
        · exact hno_P3 y w x hyR hwR hxR hxy.symm (huw ▸ hyu) hxw_e.symm
    · exact n11_ell8_edge_iso G h2 z hrest hle4 htough hn11 hnt C hmax hyR hwR hxR hyw_e hxy.symm hxw.symm
        (show Finset.univ \ C.verts = _ by change R = _; rw [hR_eq]; ext t; simp; tauto) fun u hu hxu => by
        change u ∈ R at hu; rw [hR_eq] at hu; simp at hu; rcases hu with hux | huy | huw
        · exact G.loopless.irrefl x (hux ▸ hxu)
        · exact hno_P3 x y w hxR hyR hwR hxw (huy ▸ hxu) hyw_e
        · exact hno_P3 x w y hxR hwR hyR hxy (huw ▸ hxu) hyw_e.symm
  · -- Subcase 8C: `R = {x, y, w}` is an independent set!
    push Not at he
    have hR_ind : ∀ u ∈ R, ∀ v ∈ R, ¬ G.Adj u v := fun u hu v hv huv => by
      rw [hR_eq] at hu hv; simp at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        first | exact G.loopless.irrefl _ huv | exact he.1 huv | exact he.1 huv.symm | exact he.2.1 huv | exact he.2.1 huv.symm | exact he.2.2 huv | exact he.2.2 huv.symm
    -- Reorder `{x, y, w}` into `(u, v, t)` so `u ≠ z` and `v ≠ z`!
    obtain ⟨u, v, t, huR, hvR, htR, huv, hut, hvt, hR_eq', huz, hvz⟩ :
        ∃ u v t : V, u ∈ R ∧ v ∈ R ∧ t ∈ R ∧ u ≠ v ∧ u ≠ t ∧ v ≠ t ∧ R = {u, v, t} ∧ u ≠ z ∧ v ≠ z := by
      by_cases hxz : x = z
      · exact ⟨y, w, x, hyR, hwR, hxR, hyw, hxy.symm, hxw.symm, by rw [hR_eq]; ext s; simp; tauto, hxz ▸ hxy.symm, hxz ▸ hxw.symm⟩
      · by_cases hyz : y = z
        · exact ⟨x, w, y, hxR, hwR, hyR, hxw, hxy, hyw.symm, by rw [hR_eq]; ext s; simp; tauto, hxz, hyz ▸ hyw.symm⟩
        · exact ⟨x, y, w, hxR, hyR, hwR, hxy, hxw, hyw, hR_eq, hxz, hyz⟩
    have hdt2 : 2 ≤ G.degree t := twoConn_min_deg_two_s3 G h2 (by omega) t
    -- For ANY `q ∈ {u, v}`, `|A(q)| ≥ 3`, so by `indep3_fin8_cases` `A(q)` contains a rotation of `{0, 2, 4}` or `{0, 2, 5}`!
    have hclassify : ∀ q ∈ R, q ≠ z → ∃ r : Fin 8,
        ((G.Adj q (C.f r) ∧ G.Adj q (C.f ⟨(r.val + 2) % 8, Nat.mod_lt _ (by omega)⟩) ∧ G.Adj q (C.f ⟨(r.val + 4) % 8, Nat.mod_lt _ (by omega)⟩)) ∨
         (G.Adj q (C.f r) ∧ G.Adj q (C.f ⟨(r.val + 2) % 8, Nat.mod_lt _ (by omega)⟩) ∧ G.Adj q (C.f ⟨(r.val + 5) % 8, Nat.mod_lt _ (by omega)⟩))) := by
      intro q hqR hqz
      let Aq := Finset.univ.filter (fun i : Fin 8 => G.Adj q (C.f i))
      have hAq3 : 3 ≤ Aq.card := by
        have hEq : Aq.image C.f = G.neighborFinset q := by
          ext s; simp only [Aq, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
          constructor
          · rintro ⟨i, hqi, rfl⟩; exact hqi
          · intro hqs
            have hsC : s ∈ C.verts := by by_contra hnc; exact hR_ind q hqR s (Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hnc⟩) hqs
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hsC; exact ⟨i, hqs, rfl⟩
        rw [← Finset.card_image_of_injective _ C.inj, hEq, G.card_neighborFinset_eq_degree]; exact hrest q hqz
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < Aq.card)
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha]; omega : 0 < (Aq.erase a).card)
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega : 0 < ((Aq.erase a).erase b).card)
      have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm; have hbA : b ∈ Aq := (Finset.mem_erase.mp hb).2
      have hbc : b ≠ c := (Finset.mem_erase.mp hc).1.symm
      have hac : a ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1.symm
      have hcA : c ∈ Aq := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
      have hq_notC : q ∉ C.verts := (Finset.mem_sdiff.mp hqR).2
      obtain ⟨r, hr⟩ := indep3_fin8_cases a b c
        (longest_cycle_same_out_dist_ge2 C hmax hq_notC hab (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hbA).2)
        (longest_cycle_same_out_dist_ge2 C hmax hq_notC hac (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hcA).2)
        (longest_cycle_same_out_dist_ge2 C hmax hq_notC hbc (Finset.mem_filter.mp hbA).2 (Finset.mem_filter.mp hcA).2)
      have hmem : ∀ s : Fin 8, s ∈ ({a, b, c} : Finset (Fin 8)) → G.Adj q (C.f s) := fun s hs => by
        simp at hs; rcases hs with rfl | rfl | rfl
        · exact (Finset.mem_filter.mp ha).2
        · exact (Finset.mem_filter.mp hbA).2
        · exact (Finset.mem_filter.mp hcA).2
      refine ⟨r, ?_⟩
      rcases hr with ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩
      · exact Or.inl ⟨hmem _ h1, hmem _ h2', hmem _ h3⟩
      · exact Or.inr ⟨hmem _ h1, hmem _ h2', hmem _ h3⟩
    obtain ⟨ru, hru⟩ := hclassify u huR huz
    obtain ⟨rv, hrv⟩ := hclassify v hvR hvz
    rcases hru with ⟨hu0, hu2, hu4⟩ | ⟨hu0, hu2, hu5⟩
    · -- `u` is Family 1 (`rotCycle_s3 C ru`)!
      let C' := rotCycle_s3 C ru
      have hC'v : C'.verts = C.verts := rotCycle_verts_s3 C ru
      exact n11_ell8_indep_fam1 G z hrest hle4 htough hn11 C' hmax (by rw [hC'v]; exact huR) (by rw [hC'v]; exact hvR) (by rw [hC'v]; exact htR)
        huv hut hvt (by rw [hC'v]; exact hR_eq') (by rw [hC'v]; exact hR_ind) huz hvz
        (by dsimp only [C', rotCycle_s3]; convert hu0 using 2; ext; simp [Nat.mod_eq_of_lt ru.isLt])
        (by dsimp only [C', rotCycle_s3]; convert hu2 using 2; ext; dsimp only; omega)
        (by dsimp only [C', rotCycle_s3]; convert hu4 using 2; ext; dsimp only; omega) hdt2
    · rcases hrv with ⟨hv0, hv2, hv4⟩ | ⟨hv0, hv2, hv5⟩
      · -- `v` is Family 1 (`rotCycle_s3 C rv`)!
        let C' := rotCycle_s3 C rv
        have hC'v : C'.verts = C.verts := rotCycle_verts_s3 C rv
        exact n11_ell8_indep_fam1 G z hrest hle4 htough hn11 C' hmax (by rw [hC'v]; exact hvR) (by rw [hC'v]; exact huR) (by rw [hC'v]; exact htR)
          huv.symm hvt hut (by rw [hC'v]; change R = _; rw [hR_eq']; ext s; simp; tauto) (by rw [hC'v]; exact hR_ind) hvz huz
          (by dsimp only [C', rotCycle_s3]; convert hv0 using 2; ext; simp [Nat.mod_eq_of_lt rv.isLt])
          (by dsimp only [C', rotCycle_s3]; convert hv2 using 2; ext; dsimp only; omega)
          (by dsimp only [C', rotCycle_s3]; convert hv4 using 2; ext; dsimp only; omega) hdt2
      · -- BOTH `u` and `v` are Family 2! Rotate `C` by `ru` so `u ~ 0, 2, 5` and `v ~ c, c+2, c+5`!
        let C' := rotCycle_s3 C ru
        have hC'v : C'.verts = C.verts := rotCycle_verts_s3 C ru
        have hu0' : G.Adj u (C'.f 0) := by dsimp only [C', rotCycle_s3]; convert hu0 using 2; ext; simp [Nat.mod_eq_of_lt ru.isLt]
        have hu2' : G.Adj u (C'.f 2) := by dsimp only [C', rotCycle_s3]; convert hu2 using 2; ext; dsimp only; omega
        have hu5' : G.Adj u (C'.f 5) := by dsimp only [C', rotCycle_s3]; convert hu5 using 2; ext; dsimp only; omega
        obtain ⟨c, hc_eq⟩ : ∃ c : Fin 8, c = ⟨(rv.val + 8 - ru.val) % 8, Nat.mod_lt _ (by omega)⟩ := ⟨_, rfl⟩
        have hv0' : G.Adj v (C'.f c) := by dsimp only [C', rotCycle_s3]; convert hv0 using 2; ext; rw [hc_eq]; dsimp only; omega
        have hv2' : G.Adj v (C'.f ⟨(c.val + 2) % 8, Nat.mod_lt _ (by omega)⟩) := by dsimp only [C', rotCycle_s3]; convert hv2 using 2; ext; rw [hc_eq]; dsimp only; omega
        have hv5' : G.Adj v (C'.f ⟨(c.val + 5) % 8, Nat.mod_lt _ (by omega)⟩) := by dsimp only [C', rotCycle_s3]; convert hv5 using 2; ext; rw [hc_eq]; dsimp only; omega
        have hu_notC : u ∉ C'.verts := hC'v ▸ (Finset.mem_sdiff.mp huR).2
        have hv_notC : v ∉ C'.verts := hC'v ▸ (Finset.mem_sdiff.mp hvR).2
        have huC' : ∀ k : Fin 8, u ≠ C'.f k := fun k h => hu_notC (h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
        have hvC' : ∀ k : Fin 8, v ≠ C'.f k := fun k h => hv_notC (h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
        have hCu' : ∀ k : Fin 8, C'.f k ≠ u := fun k => (huC' k).symm
        have hCv' : ∀ k : Fin 8, C'.f k ≠ v := fun k => (hvC' k).symm
        fin_cases c
        · -- `c = 0`: `v ~ 0, 2, 5` → `n11_ell8_indep_fam2`!
          exact n11_ell8_indep_fam2 G hle4 C' hmax (by rw [hC'v]; exact huR) (by rw [hC'v]; exact hvR) (by rw [hC'v]; exact htR) huv hut hvt (by rw [hC'v]; exact hR_ind)
            hu0' hu2' hu5' hv0' hv5' (Or.inl hv2') hdt2
        · -- `c = 1`: `v ~ 1, 3, 6` → `c8_d2_forbid_0`!
          have h1 : G.Adj v (C'.f 1) := hv0'; have h3 : G.Adj v (C'.f 3) := hv2'; exact absurd (c8_d2_forbid_0 G C' hmax hu_notC hv_notC huv hu0' hu2' h1 h3 (by decide)) (by decide)
        · -- `c = 2`: `v ~ 2, 4, 7` → 10-cycle `[0, u, 5, 6, 7, v, 4, 3, 2, 1]`!
          exact no_cycle_chain_s3 G hmax (m := 10) (by omega) (by omega) [C'.f 0, u, C'.f 5, C'.f 6, C'.f 7, v, C'.f 4, C'.f 3, C'.f 2, C'.f 1] rfl
            (by simp [huC', hvC', hCu', hCv', C'.inj.eq_iff, huv, huv.symm])
            (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨hu0'.symm, hu5', C'.adj 5, C'.adj 6, hv5'.symm, hv2', (C'.adj 3).symm, (C'.adj 2).symm, (C'.adj 1).symm⟩)
            (C'.adj 0).symm
        · -- `c = 3`: `v ~ 3, 5, 0` → `n11_ell8_indep_fam2`!
          exact n11_ell8_indep_fam2 G hle4 C' hmax (by rw [hC'v]; exact huR) (by rw [hC'v]; exact hvR) (by rw [hC'v]; exact htR) huv hut hvt (by rw [hC'v]; exact hR_ind)
            hu0' hu2' hu5' hv5' hv2' (Or.inr hv0') hdt2
        · -- `c = 4`: `v ~ 4, 6, 1` → `c8_d2_forbid_0`!
          have h1 : G.Adj v (C'.f 1) := hv5'; have h4 : G.Adj v (C'.f 4) := hv0'; exact absurd (c8_d2_forbid_0 G C' hmax hu_notC hv_notC huv hu0' hu2' h1 h4 (by decide)) (by decide)
        · -- `c = 5`: `v ~ 5, 7, 2` → reflect `C'` via `C'' = rotCycle_s3 (revCycle_s3 C') 6` (`f 0 = 2, f 2 = 0, f 5 = 5, f 3 = 7`)!
          let C'' := rotCycle_s3 (revCycle_s3 C') 6
          have hC''v : C''.verts = C.verts := (rotCycle_verts_s3 _ _).trans ((revCycle_verts_s3 C').trans hC'v)
          exact n11_ell8_indep_fam2 G hle4 C'' hmax (by rw [hC''v]; exact huR) (by rw [hC''v]; exact hvR) (by rw [hC''v]; exact htR) huv hut hvt (by rw [hC''v]; exact hR_ind)
            (by dsimp only [C'', rotCycle_s3, revCycle_s3]; exact hu2')
            (by dsimp only [C'', rotCycle_s3, revCycle_s3]; exact hu0')
            (by dsimp only [C'', rotCycle_s3, revCycle_s3]; exact hu5')
            (by dsimp only [C'', rotCycle_s3, revCycle_s3]; exact hv5')
            (by dsimp only [C'', rotCycle_s3, revCycle_s3]; exact hv0')
            (Or.inr (by dsimp only [C'', rotCycle_s3, revCycle_s3]; exact hv2')) hdt2
        · -- `c = 6`: `v ~ 6, 0, 3` → 10-cycle `[0, 1, 2, u, 5, 4, 3, v, 6, 7]`!
          exact no_cycle_chain_s3 G hmax (m := 10) (by omega) (by omega) [C'.f 0, C'.f 1, C'.f 2, u, C'.f 5, C'.f 4, C'.f 3, v, C'.f 6, C'.f 7] rfl
            (by simp [huC', hvC', hCu', hCv', C'.inj.eq_iff, huv, huv.symm])
            (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨C'.adj 0, C'.adj 1, hu2'.symm, hu5', (C'.adj 4).symm, (C'.adj 3).symm, hv5'.symm, hv0', C'.adj 6⟩)
            (C'.adj 7)
        · -- `c = 7`: `v ~ 7, 1, 4` → `c8_d2_forbid_0`!
          have h1 : G.Adj v (C'.f 1) := hv2'; have h4 : G.Adj v (C'.f 4) := hv5'; exact absurd (c8_d2_forbid_0 G C' hmax hu_notC hv_notC huv hu0' hu2' h1 h4 (by decide)) (by decide)

/-! ### Section 5 (cont.): Exclusion of `ℓ = 9` at `n = 11` (`n11_longest_not_9`) -/

private lemma fin9_consec_of_lt2 : ∀ i j : Fin 9, i ≠ j → cycDistU 9 i.1 j.1 < 2 →
    nextIdx i = j ∨ nextIdx j = i := by
  decide

private lemma indep3_fin9_cases : ∀ a b c : Fin 9,
    2 ≤ cycDistU 9 a.1 b.1 → 2 ≤ cycDistU 9 a.1 c.1 → 2 ≤ cycDistU 9 b.1 c.1 →
    ∃ r : Fin 9,
      ((r ∈ ({a, b, c} : Finset (Fin 9)) ∧
        (⟨(r.val + 2) % 9, Nat.mod_lt _ (by omega)⟩ : Fin 9) ∈ ({a, b, c} : Finset (Fin 9)) ∧
        (⟨(r.val + 4) % 9, Nat.mod_lt _ (by omega)⟩ : Fin 9) ∈ ({a, b, c} : Finset (Fin 9))) ∨
       (r ∈ ({a, b, c} : Finset (Fin 9)) ∧
        (⟨(r.val + 3) % 9, Nat.mod_lt _ (by omega)⟩ : Fin 9) ∈ ({a, b, c} : Finset (Fin 9)) ∧
        (⟨(r.val + 6) % 9, Nat.mod_lt _ (by omega)⟩ : Fin 9) ∈ ({a, b, c} : Finset (Fin 9))) ∨
       (r ∈ ({a, b, c} : Finset (Fin 9)) ∧
        (⟨(r.val + 2) % 9, Nat.mod_lt _ (by omega)⟩ : Fin 9) ∈ ({a, b, c} : Finset (Fin 9)) ∧
        (⟨(r.val + 5) % 9, Nat.mod_lt _ (by omega)⟩ : Fin 9) ∈ ({a, b, c} : Finset (Fin 9))) ∨
       (r ∈ ({a, b, c} : Finset (Fin 9)) ∧
        (⟨(r.val + 2) % 9, Nat.mod_lt _ (by omega)⟩ : Fin 9) ∈ ({a, b, c} : Finset (Fin 9)) ∧
        (⟨(r.val + 6) % 9, Nat.mod_lt _ (by omega)⟩ : Fin 9) ∈ ({a, b, c} : Finset (Fin 9)))) := by
  decide

private lemma fin9_rot4_card : ∀ s : Fin 9, ({s, ⟨(s.val + 2) % 9, Nat.mod_lt _ (by omega)⟩,
    ⟨(s.val + 4) % 9, Nat.mod_lt _ (by omega)⟩,
    ⟨(s.val + 6) % 9, Nat.mod_lt _ (by omega)⟩} : Finset (Fin 9)).card = 4 := by
  decide

private lemma indep4_fin9_rot (A : Finset (Fin 9)) (h4 : A.card = 4)
    (hind : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 2 ≤ cycDistU 9 i.1 j.1) :
    ∃ r : Fin 9, A = {r, ⟨(r.val + 2) % 9, Nat.mod_lt _ (by omega)⟩,
                         ⟨(r.val + 4) % 9, Nat.mod_lt _ (by omega)⟩,
                         ⟨(r.val + 6) % 9, Nat.mod_lt _ (by omega)⟩} := by
  have hno : ∀ i : Fin 9, ¬ (i ∈ A ∧ nextIdx i ∈ A) := fun i ⟨h1, h2⟩ => by
    have hne : i ≠ nextIdx i := by fin_cases i <;> decide
    have hd := hind i h1 (nextIdx i) h2 hne
    fin_cases i <;> simp [nextIdx, cycDistU] at hd
  have hgap : ∃ g : Fin 9, g ∉ A ∧ nextIdx g ∉ A := by
    by_contra hnone; push Not at hnone
    -- If every `g ∉ A` has `nextIdx g ∈ A`, then the complement `Aᶜ` (size 5) injects into `A` (size 4) via `nextIdx`, contradiction!
    have hinj : Function.Injective (nextIdx : Fin 9 → Fin 9) := by
      intro a b h; fin_cases a <;> fin_cases b <;> simp [nextIdx] at h ⊢
    have hsub : (Finset.univ \ A).image nextIdx ⊆ A := fun t ht => by
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp ht
      exact hnone g (Finset.mem_sdiff.mp hg).2
    have h5 : (Finset.univ \ A).card = 5 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, h4]
    have := (Finset.card_le_card hsub); rw [Finset.card_image_of_injective _ hinj, h5, h4] at this; omega
  obtain ⟨g, hg1, hg2⟩ := hgap
  let r : Fin 9 := nextIdx (nextIdx g)
  have hpair : ∀ a b : Fin 9, nextIdx a = b → (A ∩ {a, b}).card ≤ 1 := fun a b hab =>
    Finset.card_le_one.mpr fun u hu v hv => by
      have hu2 := (Finset.mem_inter.mp hu).2; have hv2 := (Finset.mem_inter.mp hv).2; simp at hu2 hv2
      rcases hu2 with hua | hub <;> rcases hv2 with hva | hvb
      · exact hua.trans hva.symm
      · exact absurd ⟨hua ▸ (Finset.mem_inter.mp hu).1, hab.symm ▸ (hvb ▸ (Finset.mem_inter.mp hv).1)⟩ (hno a)
      · exact absurd ⟨hva ▸ (Finset.mem_inter.mp hv).1, hab.symm ▸ (hub ▸ (Finset.mem_inter.mp hu).1)⟩ (hno a)
      · exact hub.trans hvb.symm
  -- Shift everything cleanly by proving `r, r+2, r+4, r+6 ∈ A` (actually `g, nextIdx g ∉ A` leaves 7 consecutive vertices `r, r+1, ..., r+6` which contain 4 independent vertices → MUST be `{r, r+2, r+4, r+6}`!)
  have hshift : ∀ a0 a1 a2 a3 a4 a5 a6 b0 b1 : Fin 9,
      b0 ∉ A → b1 ∉ A →
      nextIdx a0 = a1 → nextIdx a1 = a2 → nextIdx a2 = a3 → nextIdx a3 = a4 → nextIdx a4 = a5 → nextIdx a5 = a6 →
      ({a0, a1, a2, a3, a4, a5, a6, b0, b1} : Finset (Fin 9)) = Finset.univ →
      a0 ∈ A ∧ a2 ∈ A ∧ a4 ∈ A ∧ a6 ∈ A := by
    intro a0 a1 a2 a3 a4 a5 a6 b0 b1 hb0 hb1 h01 h12 h23 h34 h45 h56 huniv
    have hcov_sub : ∀ s1 s2 s3 : Finset (Fin 9),
        (∀ t ∈ A, t ∈ s1 ∨ t ∈ s2 ∨ t ∈ s3) →
        s1.card ≤ 1 → s2.card ≤ 1 → s3.card ≤ 1 → False := by
      intro s1 s2 s3 hcov c1 c2 c3
      have hsub : A ⊆ s1 ∪ s2 ∪ s3 := fun t ht => by have := hcov t ht; simp; tauto
      have := Finset.card_le_card hsub
      have u2 := Finset.card_union_le (s1 ∪ s2) s3
      have u3 := Finset.card_union_le s1 s2
      omega
    have hmem9 : ∀ t ∈ A, t = a0 ∨ t = a1 ∨ t = a2 ∨ t = a3 ∨ t = a4 ∨ t = a5 ∨ t = a6 := fun t ht => by
      have htU : t ∈ ({a0, a1, a2, a3, a4, a5, a6, b0, b1} : Finset (Fin 9)) := by rw [huniv]; exact Finset.mem_univ t
      simp at htU; rcases htU with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      · exact absurd ht hb0
      · exact absurd ht hb1
    have ha0 : a0 ∈ A := by
      by_contra hna0
      exact hcov_sub (A ∩ {a1, a2}) (A ∩ {a3, a4}) (A ∩ {a5, a6})
        (fun t ht => by rcases hmem9 t ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl; exact absurd ht hna0; left; simp [ht]; left; simp [ht]; right; left; simp [ht]; right; left; simp [ht]; right; right; simp [ht]; right; right; simp [ht])
        (hpair a1 a2 h12) (hpair a3 a4 h34) (hpair a5 a6 h56)
    have ha1 : a1 ∉ A := fun h => hno a0 ⟨ha0, h01.symm ▸ h⟩
    have ha2 : a2 ∈ A := by
      by_contra hna2
      exact hcov_sub ({a0} : Finset (Fin 9)) (A ∩ {a3, a4}) (A ∩ {a5, a6})
        (fun t ht => by rcases hmem9 t ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl; left; simp; exact absurd ht ha1; exact absurd ht hna2; right; left; simp [ht]; right; left; simp [ht]; right; right; simp [ht]; right; right; simp [ht])
        (by simp) (hpair a3 a4 h34) (hpair a5 a6 h56)
    have ha3 : a3 ∉ A := fun h => hno a2 ⟨ha2, h23.symm ▸ h⟩
    have ha4 : a4 ∈ A := by
      by_contra hna4
      exact hcov_sub ({a0} : Finset (Fin 9)) ({a2} : Finset (Fin 9)) (A ∩ {a5, a6})
        (fun t ht => by rcases hmem9 t ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl; left; simp; exact absurd ht ha1; right; left; simp; exact absurd ht ha3; exact absurd ht hna4; right; right; simp [ht]; right; right; simp [ht])
        (by simp) (by simp) (hpair a5 a6 h56)
    have ha5 : a5 ∉ A := fun h => hno a4 ⟨ha4, h45.symm ▸ h⟩
    have ha6 : a6 ∈ A := by
      by_contra hna6
      exact hcov_sub ({a0} : Finset (Fin 9)) ({a2} : Finset (Fin 9)) ({a4} : Finset (Fin 9))
        (fun t ht => by rcases hmem9 t ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl; left; simp; exact absurd ht ha1; right; left; simp; exact absurd ht ha3; right; right; simp; exact absurd ht ha5; exact absurd ht hna6)
        (by simp) (by simp) (by simp)
    exact ⟨ha0, ha2, ha4, ha6⟩
  have h4in : r ∈ A ∧ (⟨(r.val + 2) % 9, Nat.mod_lt _ (by omega)⟩ : Fin 9) ∈ A ∧
      (⟨(r.val + 4) % 9, Nat.mod_lt _ (by omega)⟩ : Fin 9) ∈ A ∧
      (⟨(r.val + 6) % 9, Nat.mod_lt _ (by omega)⟩ : Fin 9) ∈ A := by
    dsimp only [r]; fin_cases g
    · exact hshift 2 3 4 5 6 7 8 0 1 hg1 hg2 rfl rfl rfl rfl rfl rfl (by decide)
    · exact hshift 3 4 5 6 7 8 0 1 2 hg1 hg2 rfl rfl rfl rfl rfl rfl (by decide)
    · exact hshift 4 5 6 7 8 0 1 2 3 hg1 hg2 rfl rfl rfl rfl rfl rfl (by decide)
    · exact hshift 5 6 7 8 0 1 2 3 4 hg1 hg2 rfl rfl rfl rfl rfl rfl (by decide)
    · exact hshift 6 7 8 0 1 2 3 4 5 hg1 hg2 rfl rfl rfl rfl rfl rfl (by decide)
    · exact hshift 7 8 0 1 2 3 4 5 6 hg1 hg2 rfl rfl rfl rfl rfl rfl (by decide)
    · exact hshift 8 0 1 2 3 4 5 6 7 hg1 hg2 rfl rfl rfl rfl rfl rfl (by decide)
    · exact hshift 0 1 2 3 4 5 6 7 8 hg1 hg2 rfl rfl rfl rfl rfl rfl (by decide)
    · exact hshift 1 2 3 4 5 6 7 8 0 hg1 hg2 rfl rfl rfl rfl rfl rfl (by decide)
  refine ⟨r, (Finset.eq_of_subset_of_card_le (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl | rfl; exact h4in.1; exact h4in.2.1; exact h4in.2.2.1; exact h4in.2.2.2) ?_).symm⟩
  have hc4 := fin9_rot4_card r
  omega

/-- Subcase `n = 11, ℓ = 9`, `R = {x, y}` independent, `A = {0, 3, 6}`, `x ~ 0, 3, 6`, `y ~ 0, 3`. -/
private lemma n11_ell9_A036 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v) (hle4 : ∀ v : V, G.degree v ≤ 4)
    (htough : IsOneTough (JoinK1 G)) (hn11 : Fintype.card V = 11) (hnt : ¬ IsTraceable G)
    (C : CycleVec G 9) (hmax : ∀ ℓ', 9 < ℓ' → IsEmpty (CycleVec G ℓ'))
    {x y : V} (hxR : x ∈ Finset.univ \ C.verts) (hyR : y ∈ Finset.univ \ C.verts)
    (hxy : x ≠ y) (hnoxy : ¬ G.Adj x y) (hR_eq : Finset.univ \ C.verts = {x, y})
    (hA_only : ∀ u ∈ ({x, y} : Finset V), ∀ k : Fin 9, G.Adj u (C.f k) → k = 0 ∨ k = 3 ∨ k = 6)
    (hx0 : G.Adj x (C.f 0)) (hx3 : G.Adj x (C.f 3)) (hx6 : G.Adj x (C.f 6))
    (hy0 : G.Adj y (C.f 0)) (hy3 : G.Adj y (C.f 3)) : False := by
  have hx_notC : x ∉ C.verts := (Finset.mem_sdiff.mp hxR).2
  have hy_notC : y ∉ C.verts := (Finset.mem_sdiff.mp hyR).2
  have hxC : ∀ k : Fin 9, x ≠ C.f k := fun k h => hx_notC (h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
  have hyC : ∀ k : Fin 9, y ≠ C.f k := fun k h => hy_notC (h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
  have hCx : ∀ k : Fin 9, C.f k ≠ x := fun k => (hxC k).symm
  have hCy : ∀ k : Fin 9, C.f k ≠ y := fun k => (hyC k).symm
  have hnd10 : ∀ L : List V, (hl : L.length = 10) → L.Nodup → L.IsChain G.Adj →
      G.Adj (L.getLast (List.ne_nil_of_length_pos (by rw [hl]; decide))) (L.head (List.ne_nil_of_length_pos (by rw [hl]; decide))) → False :=
    fun L hl hnd hch hw => no_cycle_chain_s3 G hmax (m := 10) (by omega) (by omega) L hl hnd hch hw
  -- Rule out ALL 11 cross-edges except `(5, 7)`:
  have h14 : ¬ G.Adj (C.f 1) (C.f 4) := fun h => hnd10 [C.f 0, C.f 8, C.f 7, C.f 6, C.f 5, C.f 4, C.f 1, C.f 2, C.f 3, x] rfl
    (by simp [hxC, hCx, C.inj.eq_iff]) (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C.adj 8).symm, (C.adj 7).symm, (C.adj 6).symm, (C.adj 5).symm, (C.adj 4).symm, h.symm, C.adj 1, C.adj 2, hx3.symm⟩) hx0
  have h15 : ¬ G.Adj (C.f 1) (C.f 5) := fun h => hnt (isTraceable_chain_s3 G [C.f 2, C.f 1, C.f 5, C.f 4, C.f 3, x, C.f 6, C.f 7, C.f 8, C.f 0, y] (by simp [hn11])
    (by simp [hxC, hyC, hCx, hCy, C.inj.eq_iff, hxy, hxy.symm]) (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C.adj 1).symm, h, (C.adj 4).symm, (C.adj 3).symm, hx3.symm, hx6, C.adj 6, C.adj 7, C.adj 8, hy0.symm⟩))
  have h24 : ¬ G.Adj (C.f 2) (C.f 4) := fun h => hnt (isTraceable_chain_s3 G [C.f 1, C.f 2, C.f 4, C.f 5, C.f 6, x, C.f 3, y, C.f 0, C.f 8, C.f 7] (by simp [hn11])
    (by simp [hxC, hyC, hCx, hCy, C.inj.eq_iff, hxy, hxy.symm]) (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨C.adj 1, h, C.adj 4, C.adj 5, hx6.symm, hx3, hy3.symm, hy0, (C.adj 8).symm, (C.adj 7).symm⟩))
  have h25 : ¬ G.Adj (C.f 2) (C.f 5) := fun h => hnd10 [C.f 0, C.f 8, C.f 7, C.f 6, x, C.f 3, C.f 4, C.f 5, C.f 2, C.f 1] rfl
    (by simp [hxC, hCx, C.inj.eq_iff]) (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C.adj 8).symm, (C.adj 7).symm, (C.adj 6).symm, hx6.symm, hx3, C.adj 3, C.adj 4, h.symm, (C.adj 1).symm⟩) (C.adj 0).symm
  have h17 : ¬ G.Adj (C.f 1) (C.f 7) := fun h => hnd10 [C.f 0, C.f 8, C.f 7, C.f 1, C.f 2, C.f 3, C.f 4, C.f 5, C.f 6, x] rfl
    (by simp [hxC, hCx, C.inj.eq_iff]) (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C.adj 8).symm, (C.adj 7).symm, h.symm, C.adj 1, C.adj 2, C.adj 3, C.adj 4, C.adj 5, hx6.symm⟩) hx0
  have h18 : ¬ G.Adj (C.f 1) (C.f 8) := fun h => hnt (isTraceable_chain_s3 G [C.f 2, C.f 1, C.f 8, C.f 7, C.f 6, x, C.f 0, y, C.f 3, C.f 4, C.f 5] (by simp [hn11])
    (by simp [hxC, hyC, hCx, hCy, C.inj.eq_iff, hxy, hxy.symm]) (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C.adj 1).symm, h, (C.adj 7).symm, (C.adj 6).symm, hx6.symm, hx0, hy0.symm, hy3, C.adj 3, C.adj 4⟩))
  have h27 : ¬ G.Adj (C.f 2) (C.f 7) := fun h => hnt (isTraceable_chain_s3 G [C.f 1, C.f 2, C.f 7, C.f 8, C.f 0, y, C.f 3, x, C.f 6, C.f 5, C.f 4] (by simp [hn11])
    (by simp [hxC, hyC, hCx, hCy, C.inj.eq_iff, hxy, hxy.symm]) (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨C.adj 1, h, C.adj 7, C.adj 8, hy0.symm, hy3, hx3.symm, hx6, (C.adj 5).symm, (C.adj 4).symm⟩))
  have h28 : ¬ G.Adj (C.f 2) (C.f 8) := fun h => hnd10 [C.f 0, C.f 1, C.f 2, C.f 8, C.f 7, C.f 6, C.f 5, C.f 4, C.f 3, x] rfl
    (by simp [hxC, hCx, C.inj.eq_iff]) (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨C.adj 0, C.adj 1, h, (C.adj 7).symm, (C.adj 6).symm, (C.adj 5).symm, (C.adj 4).symm, (C.adj 3).symm, hx3.symm⟩) hx0
  have h47 : ¬ G.Adj (C.f 4) (C.f 7) := fun h => hnd10 [C.f 0, C.f 8, C.f 7, C.f 4, C.f 5, C.f 6, x, C.f 3, C.f 2, C.f 1] rfl
    (by simp [hxC, hCx, C.inj.eq_iff]) (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C.adj 8).symm, (C.adj 7).symm, h.symm, C.adj 4, C.adj 5, hx6.symm, hx3, (C.adj 2).symm, (C.adj 1).symm⟩) (C.adj 0).symm
  have h48 : ¬ G.Adj (C.f 4) (C.f 8) := fun h => hnt (isTraceable_chain_s3 G [C.f 1, C.f 2, C.f 3, y, C.f 0, x, C.f 6, C.f 5, C.f 4, C.f 8, C.f 7] (by simp [hn11])
    (by simp [hxC, hyC, hCx, hCy, C.inj.eq_iff, hxy, hxy.symm]) (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨C.adj 1, C.adj 2, hy3.symm, hy0, hx0.symm, hx6, (C.adj 5).symm, (C.adj 4).symm, h, (C.adj 7).symm⟩))
  have h58 : ¬ G.Adj (C.f 5) (C.f 8) := fun h => hnd10 [C.f 0, C.f 1, C.f 2, C.f 3, C.f 4, C.f 5, C.f 8, C.f 7, C.f 6, x] rfl
    (by simp [hxC, hCx, C.inj.eq_iff]) (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨C.adj 0, C.adj 1, C.adj 2, C.adj 3, C.adj 4, h, (C.adj 7).symm, (C.adj 6).symm, hx6.symm⟩) hx0
  by_cases h57 : G.Adj (C.f 5) (C.f 7)
  · -- `5 ~ 7`: `y ≁ 6` (Ham path!), so `y = z`, so `deg(4) ≥ 3`; yet `N(4) ⊆ {3, 5}` (`0` saturated, `4 ≁ 6` C10)!
    have hy_not6 : ¬ G.Adj y (C.f 6) := fun hy6 =>
      hnt (isTraceable_chain_s3 G [C.f 1, C.f 2, C.f 3, x, C.f 6, y, C.f 0, C.f 8, C.f 7, C.f 5, C.f 4] (by simp [hn11])
        (by simp [hxC, hyC, hCx, hCy, C.inj.eq_iff, hxy, hxy.symm]) (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨C.adj 1, C.adj 2, hx3.symm, hx6, hy6.symm, hy0, (C.adj 8).symm, (C.adj 7).symm, h57.symm, (C.adj 4).symm⟩))
    have h4_not6 : ¬ G.Adj (C.f 4) (C.f 6) := fun h46 =>
      hnd10 [C.f 0, C.f 8, C.f 7, C.f 5, C.f 4, C.f 6, x, C.f 3, C.f 2, C.f 1] rfl
        (by simp [hxC, hCx, C.inj.eq_iff]) (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C.adj 8).symm, (C.adj 7).symm, h57.symm, (C.adj 4).symm, h46, hx6.symm, hx3, (C.adj 2).symm, (C.adj 1).symm⟩) (C.adj 0).symm
    have h4_not0 : ¬ G.Adj (C.f 4) (C.f 0) := fun h40 => by
      have hsub5 : ({C.f 1, C.f 8, x, y, C.f 4} : Finset V) ⊆ G.neighborFinset (C.f 0) := fun t ht => by
        simp at ht; rcases ht with rfl | rfl | rfl | rfl | rfl
        · exact (G.mem_neighborFinset _ _).mpr (C.adj 0)
        · exact (G.mem_neighborFinset _ _).mpr (C.adj 8).symm
        · exact (G.mem_neighborFinset _ _).mpr hx0.symm
        · exact (G.mem_neighborFinset _ _).mpr hy0.symm
        · exact (G.mem_neighborFinset _ _).mpr h40.symm
      have h5 : ({C.f 1, C.f 8, x, y, C.f 4} : Finset V).card = 5 := by
        rw [Finset.card_insert_of_notMem (by simp [C.inj.eq_iff, hCx, hCy]),
            Finset.card_insert_of_notMem (by simp [C.inj.eq_iff, hCx, hCy]),
            Finset.card_insert_of_notMem (by simp [hxC, hxy]), Finset.card_pair (hyC 4)]
      have := Finset.card_le_card hsub5; rw [G.card_neighborFinset_eq_degree] at this; have := hle4 (C.f 0); omega
    have hyz : y = z := by
      by_contra hne
      have hsub : G.neighborFinset y ⊆ {C.f 0, C.f 3} := fun t ht => by
        have hyt := (G.mem_neighborFinset y t).mp ht
        by_cases htC : t ∈ C.verts
        · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp htC
          rcases hA_only y (by simp) k hyt with rfl | rfl | rfl; simp; simp; exact absurd hyt hy_not6
        · have htR : t ∈ Finset.univ \ C.verts := Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, htC⟩
          rw [hR_eq] at htR; simp at htR; rcases htR with rfl | rfl; exact absurd hyt.symm hnoxy; exact absurd hyt (G.loopless.irrefl _)
      have hle2 : G.degree y ≤ 2 := by rw [← G.card_neighborFinset_eq_degree]; exact (Finset.card_le_card hsub).trans Finset.card_le_two
      have := hrest y hne; omega
    have h4_sub : G.neighborFinset (C.f 4) ⊆ {C.f 3, C.f 5} := fun t ht => by
      have h4t := (G.mem_neighborFinset (C.f 4) t).mp ht
      by_cases htC : t ∈ C.verts
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp htC
        fin_cases k
        · exact absurd h4t h4_not0
        · exact absurd h4t.symm h14
        · exact absurd h4t.symm h24
        · simp
        · exact absurd h4t (G.loopless.irrefl _)
        · simp
        · exact absurd h4t h4_not6
        · exact absurd h4t h47
        · exact absurd h4t h48
      · have htR : t ∈ Finset.univ \ C.verts := Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, htC⟩
        rw [hR_eq] at htR; simp at htR
        rcases htR with htx | hty
        · rcases hA_only x (by simp) 4 (htx ▸ h4t).symm with h | h | h <;> exact absurd h (by decide)
        · rcases hA_only y (by simp) 4 (hty ▸ h4t).symm with h | h | h <;> exact absurd h (by decide)
    have hle2 : G.degree (C.f 4) ≤ 2 := by rw [← G.card_neighborFinset_eq_degree]; exact (Finset.card_le_card h4_sub).trans Finset.card_le_two
    have := hrest (C.f 4) (hyz ▸ hCy 4); omega
  · -- `5 ≁ 7`: `G - {0, 3, 6}` has 5 components (`{x}, {y}, {1, 2}, {4, 5}, {7, 8}`)!
    let S : Finset V := {C.f 0, C.f 3, C.f 6}
    have hS3 : S.card = 3 := by dsimp only [S]; rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, C.inj.eq_iff]; decide), Finset.card_pair (C.inj.ne (by decide))]
    let col : V → Fin (S.card + 2) := fun v =>
      if v = x then ⟨0, by omega⟩
      else if v = y then ⟨1, by omega⟩
      else if v = C.f 1 ∨ v = C.f 2 then ⟨2, by omega⟩
      else if v = C.f 4 ∨ v = C.f 5 then ⟨3, by omega⟩
      else ⟨4, by omega⟩
    exact not_oneTough_joinK1_of_col_s3 G htough S col
      (fun c => by
        have hc : c.val < 5 := by have := c.isLt; omega
        interval_cases hcv : c.val
        · exact ⟨x, by simp [S, hxC], by ext; simp [col, hcv]⟩
        · exact ⟨y, by simp [S, hyC], by ext; simp [col, hxy.symm, hcv]⟩
        · exact ⟨C.f 1, by simp [S, C.inj.eq_iff], by ext; simp [col, hCx, hCy, hcv]⟩
        · exact ⟨C.f 4, by simp [S, C.inj.eq_iff], by ext; simp [col, hCx, hCy, C.inj.eq_iff, hcv]⟩
        · exact ⟨C.f 7, by simp [S, C.inj.eq_iff], by ext; simp [col, hCx, hCy, C.inj.eq_iff, hcv]⟩)
      (fun u v huS hvS huv => by
        have hmem : ∀ t : V, t ∉ S → t = x ∨ t = y ∨ t = C.f 1 ∨ t = C.f 2 ∨ t = C.f 4 ∨ t = C.f 5 ∨ t = C.f 7 ∨ t = C.f 8 := fun t htS => by
          by_cases htC : t ∈ C.verts
          · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp htC; fin_cases k <;> simp [S] at htS ⊢
          · have htR : t ∈ Finset.univ \ C.verts := Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, htC⟩
            rw [hR_eq] at htR; simp at htR; tauto
        have hno_RC : ∀ r ∈ ({x, y} : Finset V), ∀ k ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)), ¬ G.Adj r (C.f k) := fun r hr k hk hrk => by
          rcases hA_only r hr k hrk with rfl | rfl | rfl <;> exact absurd hk (by decide)
        rcases hmem u huS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hmem v hvS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first
          | exact absurd huv (G.loopless.irrefl _)
          | (ext; simp [col, hCx, hCy, C.inj.eq_iff]; done)
          | exact absurd huv hnoxy | exact absurd huv.symm hnoxy
          | exact absurd huv (hno_RC _ (Finset.mem_insert_self _ _) _ (by decide)) | exact absurd huv (hno_RC _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) _ (by decide))
          | exact absurd huv.symm (hno_RC _ (Finset.mem_insert_self _ _) _ (by decide)) | exact absurd huv.symm (hno_RC _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) _ (by decide))
          | exact absurd huv h14 | exact absurd huv.symm h14
          | exact absurd huv h15 | exact absurd huv.symm h15
          | exact absurd huv h24 | exact absurd huv.symm h24
          | exact absurd huv h25 | exact absurd huv.symm h25
          | exact absurd huv h17 | exact absurd huv.symm h17
          | exact absurd huv h18 | exact absurd huv.symm h18
          | exact absurd huv h27 | exact absurd huv.symm h27
          | exact absurd huv h28 | exact absurd huv.symm h28
          | exact absurd huv h47 | exact absurd huv.symm h47
          | exact absurd huv h48 | exact absurd huv.symm h48
          | exact absurd huv h57 | exact absurd huv.symm h57
          | exact absurd huv h58 | exact absurd huv.symm h58)

/-- Subcase `n = 11, ℓ = 9`, `R = {x, y}` independent, `A = {0, 2, 4}`, `x ~ 0, 2, 4`, `y` hits 2 of `{0, 2, 4}`. -/
private lemma n11_ell9_A024 (G : SimpleGraph V) [DecidableRel G.Adj]
    (htough : IsOneTough (JoinK1 G))
    (C : CycleVec G 9) (hmax : ∀ ℓ', 9 < ℓ' → IsEmpty (CycleVec G ℓ'))
    {x y : V} (hxR : x ∈ Finset.univ \ C.verts) (hyR : y ∈ Finset.univ \ C.verts)
    (hxy : x ≠ y) (hnoxy : ¬ G.Adj x y) (hR_eq : Finset.univ \ C.verts = {x, y})
    (hA_only : ∀ u ∈ ({x, y} : Finset V), ∀ k : Fin 9, G.Adj u (C.f k) → k = 0 ∨ k = 2 ∨ k = 4)
    (hx0 : G.Adj x (C.f 0)) (hx2 : G.Adj x (C.f 2)) (hx4 : G.Adj x (C.f 4))
    (hy_pair : (G.Adj y (C.f 0) ∧ G.Adj y (C.f 2)) ∨ (G.Adj y (C.f 0) ∧ G.Adj y (C.f 4)) ∨ (G.Adj y (C.f 2) ∧ G.Adj y (C.f 4))) : False := by
  have hx_notC : x ∉ C.verts := (Finset.mem_sdiff.mp hxR).2
  have hy_notC : y ∉ C.verts := (Finset.mem_sdiff.mp hyR).2
  have hxC : ∀ k : Fin 9, x ≠ C.f k := fun k h => hx_notC (h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
  have hyC : ∀ k : Fin 9, y ≠ C.f k := fun k h => hy_notC (h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
  have hCx : ∀ k : Fin 9, C.f k ≠ x := fun k => (hxC k).symm
  have hCy : ∀ k : Fin 9, C.f k ≠ y := fun k => (hyC k).symm
  have hnd10 : ∀ L : List V, (hl : L.length = 10) → L.Nodup → L.IsChain G.Adj →
      G.Adj (L.getLast (List.ne_nil_of_length_pos (by rw [hl]; decide))) (L.head (List.ne_nil_of_length_pos (by rw [hl]; decide))) → False :=
    fun L hl hnd hch hw => no_cycle_chain_s3 G hmax (m := 10) (by omega) (by omega) L hl hnd hch hw
  have h13 : ¬ G.Adj (C.f 1) (C.f 3) := fun h => hnd10 [C.f 0, C.f 8, C.f 7, C.f 6, C.f 5, C.f 4, x, C.f 2, C.f 3, C.f 1] rfl
    (by simp [hxC, hCx, C.inj.eq_iff]) (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C.adj 8).symm, (C.adj 7).symm, (C.adj 6).symm, (C.adj 5).symm, (C.adj 4).symm, hx4.symm, hx2, C.adj 2, h.symm⟩) (C.adj 0).symm
  have h15 : ¬ G.Adj (C.f 1) (C.f 5) := fun h => hnd10 [C.f 0, C.f 8, C.f 7, C.f 6, C.f 5, C.f 1, C.f 2, C.f 3, C.f 4, x] rfl
    (by simp [hxC, hCx, C.inj.eq_iff]) (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C.adj 8).symm, (C.adj 7).symm, (C.adj 6).symm, (C.adj 5).symm, h.symm, C.adj 1, C.adj 2, C.adj 3, hx4.symm⟩) hx0
  have h35 : ¬ G.Adj (C.f 3) (C.f 5) := fun h => hnd10 [C.f 0, C.f 8, C.f 7, C.f 6, C.f 5, C.f 3, C.f 4, x, C.f 2, C.f 1] rfl
    (by simp [hxC, hCx, C.inj.eq_iff]) (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C.adj 8).symm, (C.adj 7).symm, (C.adj 6).symm, (C.adj 5).symm, h.symm, C.adj 3, hx4.symm, hx2, (C.adj 1).symm⟩) (C.adj 0).symm
  have h38 : ¬ G.Adj (C.f 3) (C.f 8) := fun h => hnd10 [C.f 0, C.f 1, C.f 2, C.f 3, C.f 8, C.f 7, C.f 6, C.f 5, C.f 4, x] rfl
    (by simp [hxC, hCx, C.inj.eq_iff]) (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨C.adj 0, C.adj 1, C.adj 2, h, (C.adj 7).symm, (C.adj 6).symm, (C.adj 5).symm, (C.adj 4).symm, hx4.symm⟩) hx0
  have h18 : ¬ G.Adj (C.f 1) (C.f 8) := fun h => by
    rcases hy_pair with ⟨hy0, hy2⟩ | ⟨hy0, hy4⟩ | ⟨hy2, hy4⟩
    · exact hnd10 [C.f 0, C.f 1, C.f 8, C.f 7, C.f 6, C.f 5, C.f 4, x, C.f 2, y] rfl
        (by simp [hxC, hyC, hCx, hCy, C.inj.eq_iff, hxy, hxy.symm]) (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨C.adj 0, h, (C.adj 7).symm, (C.adj 6).symm, (C.adj 5).symm, (C.adj 4).symm, hx4.symm, hx2, hy2.symm⟩) hy0
    · exact hnd10 [C.f 0, C.f 1, C.f 8, C.f 7, C.f 6, C.f 5, C.f 4, C.f 3, C.f 2, x] rfl
        (by simp [hxC, hCx, C.inj.eq_iff]) (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨C.adj 0, h, (C.adj 7).symm, (C.adj 6).symm, (C.adj 5).symm, (C.adj 4).symm, (C.adj 3).symm, (C.adj 2).symm, hx2.symm⟩) hx0
    · exact hnd10 [C.f 0, C.f 1, C.f 8, C.f 7, C.f 6, C.f 5, C.f 4, y, C.f 2, x] rfl
        (by simp [hxC, hyC, hCx, hCy, C.inj.eq_iff, hxy, hxy.symm]) (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨C.adj 0, h, (C.adj 7).symm, (C.adj 6).symm, (C.adj 5).symm, (C.adj 4).symm, hy4.symm, hy2, hx2.symm⟩) hx0
  have hno_RC : ∀ r ∈ ({x, y} : Finset V), ∀ k ∈ ({1, 3, 5, 6, 7, 8} : Finset (Fin 9)), ¬ G.Adj r (C.f k) := fun r hr k hk hrk => by
    rcases hA_only r hr k hrk with rfl | rfl | rfl <;> exact absurd hk (by decide)
  by_cases h6 : G.Adj (C.f 1) (C.f 6) ∨ G.Adj (C.f 3) (C.f 6)
  · -- `6` touches `1` or `3`: then `7 ≁ 1, 7 ≁ 3, 5 ≁ 7, 5 ≁ 8`, so `G - {0, 2, 4, 6}` has 6 components (`{x}, {y}, {1}, {3}, {5}, {7, 8}`)!
    have h17 : ¬ G.Adj (C.f 1) (C.f 7) := fun h17' => by
      rcases h6 with h16 | h36
      · rcases hy_pair with ⟨hy0, hy2⟩ | ⟨hy0, hy4⟩ | ⟨hy2, hy4⟩
        · exact hnd10 [C.f 0, C.f 8, C.f 7, C.f 1, C.f 6, C.f 5, C.f 4, x, C.f 2, y] rfl
            (by simp [hxC, hyC, hCx, hCy, C.inj.eq_iff, hxy, hxy.symm]) (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C.adj 8).symm, (C.adj 7).symm, h17'.symm, h16, (C.adj 5).symm, (C.adj 4).symm, hx4.symm, hx2, hy2.symm⟩) hy0
        · exact hnd10 [C.f 0, C.f 8, C.f 7, C.f 1, C.f 6, C.f 5, C.f 4, C.f 3, C.f 2, x] rfl
            (by simp [hxC, hCx, C.inj.eq_iff]) (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C.adj 8).symm, (C.adj 7).symm, h17'.symm, h16, (C.adj 5).symm, (C.adj 4).symm, (C.adj 3).symm, (C.adj 2).symm, hx2.symm⟩) hx0
        · exact hnd10 [C.f 0, C.f 8, C.f 7, C.f 1, C.f 6, C.f 5, C.f 4, y, C.f 2, x] rfl
            (by simp [hxC, hyC, hCx, hCy, C.inj.eq_iff, hxy, hxy.symm]) (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C.adj 8).symm, (C.adj 7).symm, h17'.symm, h16, (C.adj 5).symm, (C.adj 4).symm, hy4.symm, hy2, hx2.symm⟩) hx0
      · exact hnd10 [C.f 0, C.f 8, C.f 7, C.f 1, C.f 2, C.f 3, C.f 6, C.f 5, C.f 4, x] rfl
          (by simp [hxC, hCx, C.inj.eq_iff]) (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C.adj 8).symm, (C.adj 7).symm, h17'.symm, C.adj 1, C.adj 2, h36, (C.adj 5).symm, (C.adj 4).symm, hx4.symm⟩) hx0
    have h37 : ¬ G.Adj (C.f 3) (C.f 7) := fun h37' => by
      rcases h6 with h16 | h36
      · exact hnd10 [C.f 0, C.f 8, C.f 7, C.f 3, C.f 2, C.f 1, C.f 6, C.f 5, C.f 4, x] rfl
          (by simp [hxC, hCx, C.inj.eq_iff]) (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C.adj 8).symm, (C.adj 7).symm, h37'.symm, (C.adj 2).symm, (C.adj 1).symm, h16, (C.adj 5).symm, (C.adj 4).symm, hx4.symm⟩) hx0
      · exact hnd10 [C.f 0, C.f 8, C.f 7, C.f 3, C.f 6, C.f 5, C.f 4, x, C.f 2, C.f 1] rfl
          (by simp [hxC, hCx, C.inj.eq_iff]) (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C.adj 8).symm, (C.adj 7).symm, h37'.symm, h36, (C.adj 5).symm, (C.adj 4).symm, hx4.symm, hx2, (C.adj 1).symm⟩) (C.adj 0).symm
    have h57 : ¬ G.Adj (C.f 5) (C.f 7) := fun h57' => by
      rcases h6 with h16 | h36
      · exact hnd10 [C.f 0, C.f 8, C.f 7, C.f 5, C.f 6, C.f 1, C.f 2, C.f 3, C.f 4, x] rfl
          (by simp [hxC, hCx, C.inj.eq_iff]) (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C.adj 8).symm, (C.adj 7).symm, h57'.symm, C.adj 5, h16.symm, C.adj 1, C.adj 2, C.adj 3, hx4.symm⟩) hx0
      · exact hnd10 [C.f 0, C.f 8, C.f 7, C.f 5, C.f 6, C.f 3, C.f 4, x, C.f 2, C.f 1] rfl
          (by simp [hxC, hCx, C.inj.eq_iff]) (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C.adj 8).symm, (C.adj 7).symm, h57'.symm, C.adj 5, h36.symm, C.adj 3, hx4.symm, hx2, (C.adj 1).symm⟩) (C.adj 0).symm
    have h58 : ¬ G.Adj (C.f 5) (C.f 8) := fun h58' => by
      rcases h6 with h16 | h36
      · rcases hy_pair with ⟨hy0, hy2⟩ | ⟨hy0, hy4⟩ | ⟨hy2, hy4⟩
        · exact hnd10 [C.f 0, C.f 1, C.f 6, C.f 7, C.f 8, C.f 5, C.f 4, x, C.f 2, y] rfl
            (by simp [hxC, hyC, hCx, hCy, C.inj.eq_iff, hxy, hxy.symm]) (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨C.adj 0, h16, C.adj 6, C.adj 7, h58'.symm, (C.adj 4).symm, hx4.symm, hx2, hy2.symm⟩) hy0
        · exact hnd10 [C.f 0, C.f 1, C.f 6, C.f 7, C.f 8, C.f 5, C.f 4, C.f 3, C.f 2, x] rfl
            (by simp [hxC, hCx, C.inj.eq_iff]) (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨C.adj 0, h16, C.adj 6, C.adj 7, h58'.symm, (C.adj 4).symm, (C.adj 3).symm, (C.adj 2).symm, hx2.symm⟩) hx0
        · exact hnd10 [C.f 0, C.f 1, C.f 6, C.f 7, C.f 8, C.f 5, C.f 4, y, C.f 2, x] rfl
            (by simp [hxC, hyC, hCx, hCy, C.inj.eq_iff, hxy, hxy.symm]) (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨C.adj 0, h16, C.adj 6, C.adj 7, h58'.symm, (C.adj 4).symm, hy4.symm, hy2, hx2.symm⟩) hx0
      · exact hnd10 [C.f 0, C.f 1, C.f 2, C.f 3, C.f 6, C.f 7, C.f 8, C.f 5, C.f 4, x] rfl
          (by simp [hxC, hCx, C.inj.eq_iff]) (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨C.adj 0, C.adj 1, C.adj 2, h36, C.adj 6, C.adj 7, h58'.symm, (C.adj 4).symm, hx4.symm⟩) hx0
    let S : Finset V := {C.f 0, C.f 2, C.f 4, C.f 6}
    have hS4 : S.card = 4 := by
      dsimp only [S]; rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, C.inj.eq_iff]; decide), Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, C.inj.eq_iff]; decide), Finset.card_pair (C.inj.ne (by decide))]
    let col : V → Fin (S.card + 2) := fun v =>
      if v = x then ⟨0, by omega⟩ else if v = y then ⟨1, by omega⟩ else if v = C.f 1 then ⟨2, by omega⟩
      else if v = C.f 3 then ⟨3, by omega⟩ else if v = C.f 5 then ⟨4, by omega⟩ else ⟨5, by omega⟩
    exact not_oneTough_joinK1_of_col_s3 G htough S col
      (fun c => by
        have hc : c.val < 6 := by have := c.isLt; omega
        interval_cases hcv : c.val
        · exact ⟨x, by simp [S, hxC], by ext; simp [col, hcv]⟩
        · exact ⟨y, by simp [S, hyC], by ext; simp [col, hxy.symm, hcv]⟩
        · exact ⟨C.f 1, by simp [S, C.inj.eq_iff], by ext; simp [col, hCx, hCy, hcv]⟩
        · exact ⟨C.f 3, by simp [S, C.inj.eq_iff], by ext; simp [col, hCx, hCy, C.inj.eq_iff, hcv]⟩
        · exact ⟨C.f 5, by simp [S, C.inj.eq_iff], by ext; simp [col, hCx, hCy, C.inj.eq_iff, hcv]⟩
        · exact ⟨C.f 7, by simp [S, C.inj.eq_iff], by ext; simp [col, hCx, hCy, C.inj.eq_iff, hcv]⟩)
      (fun u v huS hvS huv => by
        have hmem : ∀ t : V, t ∉ S → t = x ∨ t = y ∨ t = C.f 1 ∨ t = C.f 3 ∨ t = C.f 5 ∨ t = C.f 7 ∨ t = C.f 8 := fun t htS => by
          by_cases htC : t ∈ C.verts
          · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp htC; fin_cases k <;> simp [S] at htS ⊢
          · have htR : t ∈ Finset.univ \ C.verts := Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, htC⟩; rw [hR_eq] at htR; simp at htR; tauto
        rcases hmem u huS with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hmem v hvS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first
          | exact absurd huv (G.loopless.irrefl _) | (ext; simp [col, hCx, hCy, C.inj.eq_iff]; done)
          | exact absurd huv hnoxy | exact absurd huv.symm hnoxy
          | exact absurd huv (hno_RC _ (Finset.mem_insert_self _ _) _ (by decide)) | exact absurd huv (hno_RC _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) _ (by decide)) | exact absurd huv.symm (hno_RC _ (Finset.mem_insert_self _ _) _ (by decide)) | exact absurd huv.symm (hno_RC _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) _ (by decide))
          | exact absurd huv h13 | exact absurd huv.symm h13 | exact absurd huv h15 | exact absurd huv.symm h15
          | exact absurd huv h35 | exact absurd huv.symm h35 | exact absurd huv h17 | exact absurd huv.symm h17
          | exact absurd huv h18 | exact absurd huv.symm h18 | exact absurd huv h37 | exact absurd huv.symm h37
          | exact absurd huv h38 | exact absurd huv.symm h38 | exact absurd huv h57 | exact absurd huv.symm h57
          | exact absurd huv h58 | exact absurd huv.symm h58)
  · push Not at h6
    by_cases h7 : G.Adj (C.f 1) (C.f 7) ∨ G.Adj (C.f 3) (C.f 7)
    · -- `7` touches `1` or `3` (and `6` touches neither!): then `6 ≁ 8, 5 ≁ 8`, so `G - {0, 2, 4, 7}` has 6 components (`{x}, {y}, {1}, {3}, {5, 6}, {8}`)!
      have h68 : ¬ G.Adj (C.f 6) (C.f 8) := fun h68' => by
        rcases h7 with h17 | h37
        · rcases hy_pair with ⟨hy0, hy2⟩ | ⟨hy0, hy4⟩ | ⟨hy2, hy4⟩
          · exact hnd10 [C.f 0, C.f 1, C.f 7, C.f 8, C.f 6, C.f 5, C.f 4, x, C.f 2, y] rfl
              (by simp [hxC, hyC, hCx, hCy, C.inj.eq_iff, hxy, hxy.symm]) (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨C.adj 0, h17, C.adj 7, h68'.symm, (C.adj 5).symm, (C.adj 4).symm, hx4.symm, hx2, hy2.symm⟩) hy0
          · exact hnd10 [C.f 0, C.f 1, C.f 7, C.f 8, C.f 6, C.f 5, C.f 4, C.f 3, C.f 2, x] rfl
              (by simp [hxC, hCx, C.inj.eq_iff]) (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨C.adj 0, h17, C.adj 7, h68'.symm, (C.adj 5).symm, (C.adj 4).symm, (C.adj 3).symm, (C.adj 2).symm, hx2.symm⟩) hx0
          · exact hnd10 [C.f 0, C.f 1, C.f 7, C.f 8, C.f 6, C.f 5, C.f 4, y, C.f 2, x] rfl
              (by simp [hxC, hyC, hCx, hCy, C.inj.eq_iff, hxy, hxy.symm]) (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨C.adj 0, h17, C.adj 7, h68'.symm, (C.adj 5).symm, (C.adj 4).symm, hy4.symm, hy2, hx2.symm⟩) hx0
        · exact hnd10 [C.f 0, C.f 1, C.f 2, C.f 3, C.f 7, C.f 8, C.f 6, C.f 5, C.f 4, x] rfl
            (by simp [hxC, hCx, C.inj.eq_iff]) (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨C.adj 0, C.adj 1, C.adj 2, h37, C.adj 7, h68'.symm, (C.adj 5).symm, (C.adj 4).symm, hx4.symm⟩) hx0
      have h58 : ¬ G.Adj (C.f 5) (C.f 8) := fun h58' => by
        rcases h7 with h17 | h37
        · exact hnd10 [C.f 0, C.f 8, C.f 5, C.f 6, C.f 7, C.f 1, C.f 2, C.f 3, C.f 4, x] rfl
            (by simp [hxC, hCx, C.inj.eq_iff]) (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C.adj 8).symm, h58'.symm, C.adj 5, C.adj 6, h17.symm, C.adj 1, C.adj 2, C.adj 3, hx4.symm⟩) hx0
        · exact hnd10 [C.f 0, C.f 8, C.f 5, C.f 6, C.f 7, C.f 3, C.f 4, x, C.f 2, C.f 1] rfl
            (by simp [hxC, hCx, C.inj.eq_iff]) (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C.adj 8).symm, h58'.symm, C.adj 5, C.adj 6, h37.symm, C.adj 3, hx4.symm, hx2, (C.adj 1).symm⟩) (C.adj 0).symm
      let S : Finset V := {C.f 0, C.f 2, C.f 4, C.f 7}
      have hS4 : S.card = 4 := by
        dsimp only [S]; rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, C.inj.eq_iff]; decide), Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, C.inj.eq_iff]; decide), Finset.card_pair (C.inj.ne (by decide))]
      let col : V → Fin (S.card + 2) := fun v =>
        if v = x then ⟨0, by omega⟩ else if v = y then ⟨1, by omega⟩ else if v = C.f 1 then ⟨2, by omega⟩
        else if v = C.f 3 then ⟨3, by omega⟩ else if v = C.f 5 ∨ v = C.f 6 then ⟨4, by omega⟩ else ⟨5, by omega⟩
      exact not_oneTough_joinK1_of_col_s3 G htough S col
        (fun c => by
          have hc : c.val < 6 := by have := c.isLt; omega
          interval_cases hcv : c.val
          · exact ⟨x, by simp [S, hxC], by ext; simp [col, hcv]⟩
          · exact ⟨y, by simp [S, hyC], by ext; simp [col, hxy.symm, hcv]⟩
          · exact ⟨C.f 1, by simp [S, C.inj.eq_iff], by ext; simp [col, hCx, hCy, hcv]⟩
          · exact ⟨C.f 3, by simp [S, C.inj.eq_iff], by ext; simp [col, hCx, hCy, C.inj.eq_iff, hcv]⟩
          · exact ⟨C.f 5, by simp [S, C.inj.eq_iff], by ext; simp [col, hCx, hCy, C.inj.eq_iff, hcv]⟩
          · exact ⟨C.f 8, by simp [S, C.inj.eq_iff], by ext; simp [col, hCx, hCy, C.inj.eq_iff, hcv]⟩)
        (fun u v huS hvS huv => by
          have hmem : ∀ t : V, t ∉ S → t = x ∨ t = y ∨ t = C.f 1 ∨ t = C.f 3 ∨ t = C.f 5 ∨ t = C.f 6 ∨ t = C.f 8 := fun t htS => by
            by_cases htC : t ∈ C.verts
            · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp htC; fin_cases k <;> simp [S] at htS ⊢
            · have htR : t ∈ Finset.univ \ C.verts := Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, htC⟩; rw [hR_eq] at htR; simp at htR; tauto
          rcases hmem u huS with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hmem v hvS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals first
            | exact absurd huv (G.loopless.irrefl _) | (ext; simp [col, hCx, hCy, C.inj.eq_iff]; done)
            | exact absurd huv hnoxy | exact absurd huv.symm hnoxy
            | exact absurd huv (hno_RC _ (Finset.mem_insert_self _ _) _ (by decide)) | exact absurd huv (hno_RC _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) _ (by decide)) | exact absurd huv.symm (hno_RC _ (Finset.mem_insert_self _ _) _ (by decide)) | exact absurd huv.symm (hno_RC _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) _ (by decide))
            | exact absurd huv h13 | exact absurd huv.symm h13 | exact absurd huv h15 | exact absurd huv.symm h15
            | exact absurd huv h35 | exact absurd huv.symm h35 | exact absurd huv h6.1 | exact absurd huv.symm h6.1
            | exact absurd huv h6.2 | exact absurd huv.symm h6.2 | exact absurd huv h18 | exact absurd huv.symm h18
            | exact absurd huv h38 | exact absurd huv.symm h38 | exact absurd huv h58 | exact absurd huv.symm h58
            | exact absurd huv h68 | exact absurd huv.symm h68)
    · -- Neither `6` nor `7` touches `{1, 3}`: `G - {0, 2, 4}` has 5 components (`{x}, {y}, {1}, {3}, {5, 6, 7, 8}`)!
      push Not at h7
      let S : Finset V := {C.f 0, C.f 2, C.f 4}
      have hS3 : S.card = 3 := by dsimp only [S]; rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, C.inj.eq_iff]; decide), Finset.card_pair (C.inj.ne (by decide))]
      let col : V → Fin (S.card + 2) := fun v =>
        if v = x then ⟨0, by omega⟩ else if v = y then ⟨1, by omega⟩ else if v = C.f 1 then ⟨2, by omega⟩
        else if v = C.f 3 then ⟨3, by omega⟩ else ⟨4, by omega⟩
      exact not_oneTough_joinK1_of_col_s3 G htough S col
        (fun c => by
          have hc : c.val < 5 := by have := c.isLt; omega
          interval_cases hcv : c.val
          · exact ⟨x, by simp [S, hxC], by ext; simp [col, hcv]⟩
          · exact ⟨y, by simp [S, hyC], by ext; simp [col, hxy.symm, hcv]⟩
          · exact ⟨C.f 1, by simp [S, C.inj.eq_iff], by ext; simp [col, hCx, hCy, hcv]⟩
          · exact ⟨C.f 3, by simp [S, C.inj.eq_iff], by ext; simp [col, hCx, hCy, C.inj.eq_iff, hcv]⟩
          · exact ⟨C.f 5, by simp [S, C.inj.eq_iff], by ext; simp [col, hCx, hCy, C.inj.eq_iff, hcv]⟩)
        (fun u v huS hvS huv => by
          have hmem : ∀ t : V, t ∉ S → t = x ∨ t = y ∨ t = C.f 1 ∨ t = C.f 3 ∨ t = C.f 5 ∨ t = C.f 6 ∨ t = C.f 7 ∨ t = C.f 8 := fun t htS => by
            by_cases htC : t ∈ C.verts
            · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp htC; fin_cases k <;> simp [S] at htS ⊢
            · have htR : t ∈ Finset.univ \ C.verts := Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, htC⟩; rw [hR_eq] at htR; simp at htR; tauto
          rcases hmem u huS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hmem v hvS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals first
            | exact absurd huv (G.loopless.irrefl _) | (ext; simp [col, hCx, hCy, C.inj.eq_iff]; done)
            | exact absurd huv hnoxy | exact absurd huv.symm hnoxy
            | exact absurd huv (hno_RC _ (Finset.mem_insert_self _ _) _ (by decide)) | exact absurd huv (hno_RC _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) _ (by decide)) | exact absurd huv.symm (hno_RC _ (Finset.mem_insert_self _ _) _ (by decide)) | exact absurd huv.symm (hno_RC _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) _ (by decide))
            | exact absurd huv h13 | exact absurd huv.symm h13 | exact absurd huv h15 | exact absurd huv.symm h15
            | exact absurd huv h35 | exact absurd huv.symm h35 | exact absurd huv h6.1 | exact absurd huv.symm h6.1
            | exact absurd huv h6.2 | exact absurd huv.symm h6.2 | exact absurd huv h7.1 | exact absurd huv.symm h7.1
            | exact absurd huv h7.2 | exact absurd huv.symm h7.2 | exact absurd huv h18 | exact absurd huv.symm h18
            | exact absurd huv h38 | exact absurd huv.symm h38)

private lemma fin9_rot4_mem : ∀ r k : Fin 9,
    (⟨(k.val + r.val) % 9, Nat.mod_lt _ (by omega)⟩ : Fin 9) ∈
      ({r, ⟨(r.val + 2) % 9, Nat.mod_lt _ (by omega)⟩,
           ⟨(r.val + 4) % 9, Nat.mod_lt _ (by omega)⟩,
           ⟨(r.val + 6) % 9, Nat.mod_lt _ (by omega)⟩} : Finset (Fin 9)) ↔
    k ∈ ({0, 2, 4, 6} : Finset (Fin 9)) := by
  decide

private lemma fin9_rev4_mem : ∀ i : Fin 9, i ∈ ({0, 3, 5, 7} : Finset (Fin 9)) →
    (⟨(9 - i.val) % 9, Nat.mod_lt _ (by omega)⟩ : Fin 9) ∈ ({0, 2, 4, 6} : Finset (Fin 9)) := by
  decide

/-- Subcase `n = 11, ℓ = 9`, `R = {x, y}` independent, `A = {0, 2, 5}`, `x ~ 0, 2, 5`, `y` hits 2 of `{0, 2, 5}`. -/
private lemma n11_ell9_A025 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (htough : IsOneTough (JoinK1 G)) (hn11 : Fintype.card V = 11) (hnt : ¬ IsTraceable G)
    (C : CycleVec G 9) (hmax : ∀ ℓ', 9 < ℓ' → IsEmpty (CycleVec G ℓ'))
    {x y : V} (hxR : x ∈ Finset.univ \ C.verts) (hyR : y ∈ Finset.univ \ C.verts)
    (hxy : x ≠ y) (hnoxy : ¬ G.Adj x y) (hR_eq : Finset.univ \ C.verts = {x, y})
    (hA_only : ∀ u ∈ ({x, y} : Finset V), ∀ k : Fin 9, G.Adj u (C.f k) → k = 0 ∨ k = 2 ∨ k = 5)
    (hx0 : G.Adj x (C.f 0)) (hx2 : G.Adj x (C.f 2)) (hx5 : G.Adj x (C.f 5))
    (hy_pair : (G.Adj y (C.f 0) ∧ G.Adj y (C.f 2)) ∨ (G.Adj y (C.f 0) ∧ G.Adj y (C.f 5)) ∨ (G.Adj y (C.f 2) ∧ G.Adj y (C.f 5))) : False := by
  have hx_notC : x ∉ C.verts := (Finset.mem_sdiff.mp hxR).2
  have hy_notC : y ∉ C.verts := (Finset.mem_sdiff.mp hyR).2
  have hxC : ∀ k : Fin 9, x ≠ C.f k := fun k h => hx_notC (h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
  have hyC : ∀ k : Fin 9, y ≠ C.f k := fun k h => hy_notC (h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
  have hCx : ∀ k : Fin 9, C.f k ≠ x := fun k => (hxC k).symm
  have hCy : ∀ k : Fin 9, C.f k ≠ y := fun k => (hyC k).symm
  have hnd10 : ∀ L : List V, (hl : L.length = 10) → L.Nodup → L.IsChain G.Adj →
      G.Adj (L.getLast (List.ne_nil_of_length_pos (by rw [hl]; decide))) (L.head (List.ne_nil_of_length_pos (by rw [hl]; decide))) → False :=
    fun L hl hnd hch hw => no_cycle_chain_s3 G hmax (m := 10) (by omega) (by omega) L hl hnd hch hw
  have h13 : ¬ G.Adj (C.f 1) (C.f 3) := fun h => hnd10 [C.f 0, C.f 8, C.f 7, C.f 6, C.f 5, C.f 4, C.f 3, C.f 1, C.f 2, x] rfl
    (by simp [hxC, hCx, C.inj.eq_iff]) (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C.adj 8).symm, (C.adj 7).symm, (C.adj 6).symm, (C.adj 5).symm, (C.adj 4).symm, (C.adj 3).symm, h.symm, C.adj 1, hx2.symm⟩) hx0
  have h14 : ¬ G.Adj (C.f 1) (C.f 4) := fun h => hnd10 [C.f 0, C.f 8, C.f 7, C.f 6, C.f 5, x, C.f 2, C.f 3, C.f 4, C.f 1] rfl
    (by simp [hxC, hCx, C.inj.eq_iff]) (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C.adj 8).symm, (C.adj 7).symm, (C.adj 6).symm, (C.adj 5).symm, hx5.symm, hx2, C.adj 2, C.adj 3, h.symm⟩) (C.adj 0).symm
  have h16 : ¬ G.Adj (C.f 1) (C.f 6) := fun h => hnd10 [C.f 0, C.f 8, C.f 7, C.f 6, C.f 1, C.f 2, C.f 3, C.f 4, C.f 5, x] rfl
    (by simp [hxC, hCx, C.inj.eq_iff]) (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C.adj 8).symm, (C.adj 7).symm, (C.adj 6).symm, h.symm, C.adj 1, C.adj 2, C.adj 3, C.adj 4, hx5.symm⟩) hx0
  have h18 : ¬ G.Adj (C.f 1) (C.f 8) := fun h => hnd10 [C.f 0, C.f 1, C.f 8, C.f 7, C.f 6, C.f 5, C.f 4, C.f 3, C.f 2, x] rfl
    (by simp [hxC, hCx, C.inj.eq_iff]) (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨C.adj 0, h, (C.adj 7).symm, (C.adj 6).symm, (C.adj 5).symm, (C.adj 4).symm, (C.adj 3).symm, (C.adj 2).symm, hx2.symm⟩) hx0
  have h36 : ¬ G.Adj (C.f 3) (C.f 6) := fun h => hnd10 [C.f 0, C.f 8, C.f 7, C.f 6, C.f 3, C.f 4, C.f 5, x, C.f 2, C.f 1] rfl
    (by simp [hxC, hCx, C.inj.eq_iff]) (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C.adj 8).symm, (C.adj 7).symm, (C.adj 6).symm, h.symm, C.adj 3, C.adj 4, hx5.symm, hx2, (C.adj 1).symm⟩) (C.adj 0).symm
  have h38 : ¬ G.Adj (C.f 3) (C.f 8) := fun h => by
    rcases hy_pair with ⟨hy0, hy2⟩ | ⟨hy0, hy5⟩ | ⟨hy2, hy5⟩
    · exact hnt (isTraceable_chain_s3 G [C.f 1, C.f 0, y, C.f 2, x, C.f 5, C.f 4, C.f 3, C.f 8, C.f 7, C.f 6] (by simp [hn11])
        (by simp [hxC, hyC, hCx, hCy, C.inj.eq_iff, hxy, hxy.symm]) (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C.adj 0).symm, hy0.symm, hy2, hx2.symm, hx5, (C.adj 4).symm, (C.adj 3).symm, h, (C.adj 7).symm, (C.adj 6).symm⟩))
    · exact hnt (isTraceable_chain_s3 G [C.f 1, C.f 2, x, C.f 0, y, C.f 5, C.f 4, C.f 3, C.f 8, C.f 7, C.f 6] (by simp [hn11])
        (by simp [hxC, hyC, hCx, hCy, C.inj.eq_iff, hxy, hxy.symm]) (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨C.adj 1, hx2.symm, hx0, hy0.symm, hy5, (C.adj 4).symm, (C.adj 3).symm, h, (C.adj 7).symm, (C.adj 6).symm⟩))
    · exact hnt (isTraceable_chain_s3 G [C.f 1, C.f 0, x, C.f 2, y, C.f 5, C.f 4, C.f 3, C.f 8, C.f 7, C.f 6] (by simp [hn11])
        (by simp [hxC, hyC, hCx, hCy, C.inj.eq_iff, hxy, hxy.symm]) (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C.adj 0).symm, hx0.symm, hx2, hy2.symm, hy5, (C.adj 4).symm, (C.adj 3).symm, h, (C.adj 7).symm, (C.adj 6).symm⟩))
  have h48 : ¬ G.Adj (C.f 4) (C.f 8) := fun h => hnd10 [C.f 0, C.f 1, C.f 2, C.f 3, C.f 4, C.f 8, C.f 7, C.f 6, C.f 5, x] rfl
    (by simp [hxC, hCx, C.inj.eq_iff]) (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨C.adj 0, C.adj 1, C.adj 2, C.adj 3, h, (C.adj 7).symm, (C.adj 6).symm, (C.adj 5).symm, hx5.symm⟩) hx0
  have hno_RC : ∀ r ∈ ({x, y} : Finset V), ∀ k ∈ ({1, 3, 4, 6, 7, 8} : Finset (Fin 9)), ¬ G.Adj r (C.f k) := fun r hr k hk hrk => by
    rcases hA_only r hr k hrk with rfl | rfl | rfl <;> exact absurd hk (by decide)
  by_cases h46 : G.Adj (C.f 4) (C.f 6)
  · -- `4 ~ 6`: `y ≁ 5` (C10!), so `y = z`, so `deg(1) ≥ 3`, yet `1 ≁ 5, 1 ≁ 7` (both C10!) → `N(1) ⊆ {0, 2}`!
    have hy_not5 : ¬ G.Adj y (C.f 5) := fun hy5 => by
      have hy02 : G.Adj y (C.f 0) ∨ G.Adj y (C.f 2) := by
        rcases hy_pair with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h2, _⟩; exact Or.inl h0; exact Or.inl h0; exact Or.inr h2
      rcases hy02 with hy0 | hy2
      · exact hnd10 [C.f 0, C.f 8, C.f 7, C.f 6, C.f 4, C.f 3, C.f 2, x, C.f 5, y] rfl
          (by simp [hxC, hyC, hCx, hCy, C.inj.eq_iff, hxy, hxy.symm]) (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C.adj 8).symm, (C.adj 7).symm, (C.adj 6).symm, h46.symm, (C.adj 3).symm, (C.adj 2).symm, hx2.symm, hx5, hy5.symm⟩) hy0
      · exact hnd10 [C.f 0, C.f 8, C.f 7, C.f 6, C.f 4, C.f 3, C.f 2, y, C.f 5, x] rfl
          (by simp [hxC, hyC, hCx, hCy, C.inj.eq_iff, hxy, hxy.symm]) (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C.adj 8).symm, (C.adj 7).symm, (C.adj 6).symm, h46.symm, (C.adj 3).symm, (C.adj 2).symm, hy2.symm, hy5, hx5.symm⟩) hx0
    have hyz : y = z := by
      by_contra hne
      have hsub : G.neighborFinset y ⊆ {C.f 0, C.f 2} := fun t ht => by
        have hyt := (G.mem_neighborFinset y t).mp ht
        by_cases htC : t ∈ C.verts
        · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp htC
          rcases hA_only y (by simp) k hyt with rfl | rfl | rfl; simp; simp; exact absurd hyt hy_not5
        · have htR : t ∈ Finset.univ \ C.verts := Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, htC⟩
          rw [hR_eq] at htR; simp at htR; rcases htR with rfl | rfl; exact absurd hyt.symm hnoxy; exact absurd hyt (G.loopless.irrefl _)
      have hle2 : G.degree y ≤ 2 := by rw [← G.card_neighborFinset_eq_degree]; exact (Finset.card_le_card hsub).trans Finset.card_le_two
      have := hrest y hne; omega
    have h15 : ¬ G.Adj (C.f 1) (C.f 5) := fun h => hnd10 [C.f 0, C.f 8, C.f 7, C.f 6, C.f 4, C.f 3, C.f 2, C.f 1, C.f 5, x] rfl
      (by simp [hxC, hCx, C.inj.eq_iff]) (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C.adj 8).symm, (C.adj 7).symm, (C.adj 6).symm, h46.symm, (C.adj 3).symm, (C.adj 2).symm, (C.adj 1).symm, h, hx5.symm⟩) hx0
    have h17 : ¬ G.Adj (C.f 1) (C.f 7) := fun h => hnd10 [C.f 0, C.f 8, C.f 7, C.f 1, C.f 2, C.f 3, C.f 4, C.f 6, C.f 5, x] rfl
      (by simp [hxC, hCx, C.inj.eq_iff]) (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C.adj 8).symm, (C.adj 7).symm, h.symm, C.adj 1, C.adj 2, C.adj 3, h46, (C.adj 5).symm, hx5.symm⟩) hx0
    have h1_sub : G.neighborFinset (C.f 1) ⊆ {C.f 0, C.f 2} := fun t ht => by
      have h1t := (G.mem_neighborFinset (C.f 1) t).mp ht
      by_cases htC : t ∈ C.verts
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp htC
        fin_cases k
        · simp
        · exact absurd h1t (G.loopless.irrefl _)
        · simp
        · exact absurd h1t h13
        · exact absurd h1t h14
        · exact absurd h1t h15
        · exact absurd h1t h16
        · exact absurd h1t h17
        · exact absurd h1t h18
      · have htR : t ∈ Finset.univ \ C.verts := Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, htC⟩
        rw [hR_eq] at htR; simp at htR
        rcases htR with htx | hty
        · rcases hA_only x (by simp) 1 (htx ▸ h1t).symm with h | h | h <;> exact absurd h (by decide)
        · rcases hA_only y (by simp) 1 (hty ▸ h1t).symm with h | h | h <;> exact absurd h (by decide)
    have hle2 : G.degree (C.f 1) ≤ 2 := by rw [← G.card_neighborFinset_eq_degree]; exact (Finset.card_le_card h1_sub).trans Finset.card_le_two
    have := hrest (C.f 1) (hyz ▸ hCy 1); omega
  · -- `4 ≁ 6`: check if `7` touches `{1, 3, 4}`!
    by_cases h7 : G.Adj (C.f 1) (C.f 7) ∨ G.Adj (C.f 3) (C.f 7) ∨ G.Adj (C.f 4) (C.f 7)
    · -- `7` touches `{1, 3, 4}`: then `6 ≁ 8`, so `G - {0, 2, 5, 7}` has 6 components (`{x}, {y}, {1}, {3, 4}, {6}, {8}`)!
      have h68 : ¬ G.Adj (C.f 6) (C.f 8) := fun h68' => by
        rcases h7 with h17 | h37 | h47
        · exact hnd10 [C.f 0, C.f 8, C.f 6, C.f 7, C.f 1, C.f 2, C.f 3, C.f 4, C.f 5, x] rfl
            (by simp [hxC, hCx, C.inj.eq_iff]) (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C.adj 8).symm, h68'.symm, C.adj 6, h17.symm, C.adj 1, C.adj 2, C.adj 3, C.adj 4, hx5.symm⟩) hx0
        · exact hnd10 [C.f 0, C.f 8, C.f 6, C.f 7, C.f 3, C.f 4, C.f 5, x, C.f 2, C.f 1] rfl
            (by simp [hxC, hCx, C.inj.eq_iff]) (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C.adj 8).symm, h68'.symm, C.adj 6, h37.symm, C.adj 3, C.adj 4, hx5.symm, hx2, (C.adj 1).symm⟩) (C.adj 0).symm
        · exact hnd10 [C.f 0, C.f 1, C.f 2, C.f 3, C.f 4, C.f 7, C.f 8, C.f 6, C.f 5, x] rfl
            (by simp [hxC, hCx, C.inj.eq_iff]) (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨C.adj 0, C.adj 1, C.adj 2, C.adj 3, h47, C.adj 7, h68'.symm, (C.adj 5).symm, hx5.symm⟩) hx0
      let S : Finset V := {C.f 0, C.f 2, C.f 5, C.f 7}
      have hS4 : S.card = 4 := by
        dsimp only [S]
        rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, C.inj.eq_iff]; decide),
            Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, C.inj.eq_iff]; decide),
            Finset.card_pair (C.inj.ne (by decide))]
      let col : V → Fin (S.card + 2) := fun v =>
        if v = x then ⟨0, by omega⟩ else if v = y then ⟨1, by omega⟩ else if v = C.f 1 then ⟨2, by omega⟩
        else if v = C.f 3 ∨ v = C.f 4 then ⟨3, by omega⟩ else if v = C.f 6 then ⟨4, by omega⟩ else ⟨5, by omega⟩
      exact not_oneTough_joinK1_of_col_s3 G htough S col
        (fun c => by
          have hc : c.val < 6 := by have := c.isLt; omega
          interval_cases hcv : c.val
          · exact ⟨x, by simp [S, hxC], by ext; simp [col, hcv]⟩
          · exact ⟨y, by simp [S, hyC], by ext; simp [col, hxy.symm, hcv]⟩
          · exact ⟨C.f 1, by simp [S, C.inj.eq_iff], by ext; simp [col, hCx, hCy, hcv]⟩
          · exact ⟨C.f 3, by simp [S, C.inj.eq_iff], by ext; simp [col, hCx, hCy, C.inj.eq_iff, hcv]⟩
          · exact ⟨C.f 6, by simp [S, C.inj.eq_iff], by ext; simp [col, hCx, hCy, C.inj.eq_iff, hcv]⟩
          · exact ⟨C.f 8, by simp [S, C.inj.eq_iff], by ext; simp [col, hCx, hCy, C.inj.eq_iff, hcv]⟩)
        (fun u v huS hvS huv => by
          have hmem : ∀ t : V, t ∉ S → t = x ∨ t = y ∨ t = C.f 1 ∨ t = C.f 3 ∨ t = C.f 4 ∨ t = C.f 6 ∨ t = C.f 8 := fun t htS => by
            by_cases htC : t ∈ C.verts
            · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp htC; fin_cases k <;> simp [S] at htS ⊢
            · have htR : t ∈ Finset.univ \ C.verts := Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, htC⟩; rw [hR_eq] at htR; simp at htR; tauto
          rcases hmem u huS with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hmem v hvS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals first
            | exact absurd huv (G.loopless.irrefl _) | (ext; simp [col, hCx, hCy, C.inj.eq_iff]; done)
            | exact absurd huv hnoxy | exact absurd huv.symm hnoxy
            | exact absurd huv (hno_RC _ (Finset.mem_insert_self _ _) _ (by decide)) | exact absurd huv (hno_RC _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) _ (by decide)) | exact absurd huv.symm (hno_RC _ (Finset.mem_insert_self _ _) _ (by decide)) | exact absurd huv.symm (hno_RC _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) _ (by decide))
            | exact absurd huv h13 | exact absurd huv.symm h13 | exact absurd huv h14 | exact absurd huv.symm h14
            | exact absurd huv h16 | exact absurd huv.symm h16 | exact absurd huv h18 | exact absurd huv.symm h18
            | exact absurd huv h36 | exact absurd huv.symm h36 | exact absurd huv h38 | exact absurd huv.symm h38
            | exact absurd huv h46 | exact absurd huv.symm h46 | exact absurd huv h48 | exact absurd huv.symm h48
            | exact absurd huv h68 | exact absurd huv.symm h68)
    · -- `7` touches none of `{1, 3, 4}` (and `4 ≁ 6`): `G - {0, 2, 5}` has 5 components (`{x}, {y}, {1}, {3, 4}, {6, 7, 8}`)!
      push Not at h7
      let S : Finset V := {C.f 0, C.f 2, C.f 5}
      have hS3 : S.card = 3 := by
        dsimp only [S]
        rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, C.inj.eq_iff]; decide),
            Finset.card_pair (C.inj.ne (by decide))]
      let col : V → Fin (S.card + 2) := fun v =>
        if v = x then ⟨0, by omega⟩ else if v = y then ⟨1, by omega⟩ else if v = C.f 1 then ⟨2, by omega⟩
        else if v = C.f 3 ∨ v = C.f 4 then ⟨3, by omega⟩ else ⟨4, by omega⟩
      exact not_oneTough_joinK1_of_col_s3 G htough S col
        (fun c => by
          have hc : c.val < 5 := by have := c.isLt; omega
          interval_cases hcv : c.val
          · exact ⟨x, by simp [S, hxC], by ext; simp [col, hcv]⟩
          · exact ⟨y, by simp [S, hyC], by ext; simp [col, hxy.symm, hcv]⟩
          · exact ⟨C.f 1, by simp [S, C.inj.eq_iff], by ext; simp [col, hCx, hCy, hcv]⟩
          · exact ⟨C.f 3, by simp [S, C.inj.eq_iff], by ext; simp [col, hCx, hCy, C.inj.eq_iff, hcv]⟩
          · exact ⟨C.f 6, by simp [S, C.inj.eq_iff], by ext; simp [col, hCx, hCy, C.inj.eq_iff, hcv]⟩)
        (fun u v huS hvS huv => by
          have hmem : ∀ t : V, t ∉ S → t = x ∨ t = y ∨ t = C.f 1 ∨ t = C.f 3 ∨ t = C.f 4 ∨ t = C.f 6 ∨ t = C.f 7 ∨ t = C.f 8 := fun t htS => by
            by_cases htC : t ∈ C.verts
            · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp htC; fin_cases k <;> simp [S] at htS ⊢
            · have htR : t ∈ Finset.univ \ C.verts := Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, htC⟩; rw [hR_eq] at htR; simp at htR; tauto
          rcases hmem u huS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hmem v hvS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals first
            | exact absurd huv (G.loopless.irrefl _) | (ext; simp [col, hCx, hCy, C.inj.eq_iff]; done)
            | exact absurd huv hnoxy | exact absurd huv.symm hnoxy
            | exact absurd huv (hno_RC _ (Finset.mem_insert_self _ _) _ (by decide)) | exact absurd huv (hno_RC _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) _ (by decide)) | exact absurd huv.symm (hno_RC _ (Finset.mem_insert_self _ _) _ (by decide)) | exact absurd huv.symm (hno_RC _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) _ (by decide))
            | exact absurd huv h13 | exact absurd huv.symm h13 | exact absurd huv h14 | exact absurd huv.symm h14
            | exact absurd huv h16 | exact absurd huv.symm h16 | exact absurd huv h7.1 | exact absurd huv.symm h7.1
            | exact absurd huv h18 | exact absurd huv.symm h18 | exact absurd huv h36 | exact absurd huv.symm h36
            | exact absurd huv h7.2.1 | exact absurd huv.symm h7.2.1 | exact absurd huv h38 | exact absurd huv.symm h38
            | exact absurd huv h46 | exact absurd huv.symm h46 | exact absurd huv h7.2.2 | exact absurd huv.symm h7.2.2
            | exact absurd huv h48 | exact absurd huv.symm h48)

/-- At `n = 11`, a nontraceable 2-connected graph with `Ls < 6` and `∀ v ≠ z, deg(v) ≥ 3`
    cannot have longest cycle `ℓ = 9`. -/
private lemma n11_longest_not_9 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h2 : IsTwoConnected G) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hle4 : ∀ v : V, G.degree v ≤ 4) (htough : IsOneTough (JoinK1 G))
    (hn11 : Fintype.card V = 11) (hnt : ¬ IsTraceable G)
    (C : CycleVec G 9) (hmax : ∀ ℓ', 9 < ℓ' → IsEmpty (CycleVec G ℓ')) : False := by
  let R := Finset.univ \ C.verts
  have hR_card : R.card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hn11, C.card_verts]
  obtain ⟨u, v, huv, hR_uv⟩ := Finset.card_eq_two.mp hR_card
  have huR : u ∈ R := by rw [hR_uv]; simp
  have hvR : v ∈ R := by rw [hR_uv]; simp
  -- Subcase 9A: `G.Adj u v` → by 2-conn (`G - v` connected), `u` hits `C.f i`, giving `[v, u, C'.f 0, ..., C'.f 8]`!
  by_cases he : G.Adj u v
  · have hex_i : ∃ i : Fin 9, G.Adj u (C.f i) := by
      by_contra hnone; push Not at hnone
      have hdv2 : 2 ≤ G.degree u := twoConn_min_deg_two_s3 G h2 (by omega) u
      have hsub : G.neighborFinset u ⊆ {v} := fun t ht => by
        have hut := (G.mem_neighborFinset u t).mp ht
        by_cases htC : t ∈ C.verts
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp htC; exact absurd hut (hnone i)
        · have htR : t ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, htC⟩
          rw [hR_uv] at htR; simp at htR; rcases htR with rfl | rfl; exact absurd hut (G.loopless.irrefl _); simp
      have hle1 : G.degree u ≤ 1 := by rw [← G.card_neighborFinset_eq_degree]; exact (Finset.card_le_card hsub).trans (by simp)
      omega
    obtain ⟨i, hui⟩ := hex_i
    let C' := rotCycle_s3 C i
    have hC'v : C'.verts = C.verts := rotCycle_verts_s3 C i
    have hu0 : G.Adj u (C'.f 0) := by dsimp only [C', rotCycle_s3]; convert hui using 2; ext; simp [Nat.mod_eq_of_lt i.isLt]
    have huC : ∀ k : Fin 9, u ≠ C'.f k := fun k h => (Finset.mem_sdiff.mp huR).2 (hC'v ▸ h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
    have hvC : ∀ k : Fin 9, v ≠ C'.f k := fun k h => (Finset.mem_sdiff.mp hvR).2 (hC'v ▸ h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
    have hCu : ∀ k : Fin 9, C'.f k ≠ u := fun k => (huC k).symm
    have hCv : ∀ k : Fin 9, C'.f k ≠ v := fun k => (hvC k).symm
    exact hnt (isTraceable_chain_s3 G [v, u, C'.f 0, C'.f 1, C'.f 2, C'.f 3, C'.f 4, C'.f 5, C'.f 6, C'.f 7, C'.f 8] (by simp [hn11])
      (by simp [huC, hvC, hCu, hCv, C'.inj.eq_iff, huv, huv.symm])
      (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨he.symm, hu0, C'.adj 0, C'.adj 1, C'.adj 2, C'.adj 3, C'.adj 4, C'.adj 5, C'.adj 6, C'.adj 7⟩))
  · -- Subcase 9B: `¬ G.Adj u v`, reorder so `x ≠ z` (`deg(x) ≥ 3`, `deg(y) ≥ 2`)!
    obtain ⟨x, y, hxR, hyR, hxy, hnoxy, hR_eq, hxz⟩ :
        ∃ x y : V, x ∈ R ∧ y ∈ R ∧ x ≠ y ∧ ¬ G.Adj x y ∧ R = {x, y} ∧ x ≠ z := by
      by_cases huz : u = z
      · exact ⟨v, u, hvR, huR, huv.symm, fun h => he h.symm, by rw [hR_uv]; ext t; simp; tauto, huz ▸ huv.symm⟩
      · exact ⟨u, v, huR, hvR, huv, he, hR_uv, huz⟩
    have hx_notC : x ∉ C.verts := (Finset.mem_sdiff.mp hxR).2
    have hy_notC : y ∉ C.verts := (Finset.mem_sdiff.mp hyR).2
    let A : Finset (Fin 9) := Finset.univ.filter (fun i : Fin 9 => G.Adj x (C.f i) ∨ G.Adj y (C.f i))
    let Ax : Finset (Fin 9) := Finset.univ.filter (fun i : Fin 9 => G.Adj x (C.f i))
    let Ay : Finset (Fin 9) := Finset.univ.filter (fun i : Fin 9 => G.Adj y (C.f i))
    have hAx_card : Ax.card = G.degree x := by
      rw [← G.card_neighborFinset_eq_degree]
      have hEq : Ax.image C.f = G.neighborFinset x := by
        ext t; simp only [Ax, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨i, hxi, rfl⟩; exact hxi
        · intro hxt
          have htC : t ∈ C.verts := by
            by_contra hnc; have htR : t ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, hnc⟩
            rw [hR_eq] at htR; simp at htR; rcases htR with rfl | rfl; exact G.loopless.irrefl _ hxt; exact hnoxy hxt
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp htC; exact ⟨i, hxt, rfl⟩
      rw [← hEq, Finset.card_image_of_injective _ C.inj]
    have hAy_card : Ay.card = G.degree y := by
      rw [← G.card_neighborFinset_eq_degree]
      have hEq : Ay.image C.f = G.neighborFinset y := by
        ext t; simp only [Ay, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨i, hyi, rfl⟩; exact hyi
        · intro hyt
          have htC : t ∈ C.verts := by
            by_contra hnc; have htR : t ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, hnc⟩
            rw [hR_eq] at htR; simp at htR; rcases htR with rfl | rfl; exact hnoxy hyt.symm; exact G.loopless.irrefl _ hyt
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp htC; exact ⟨i, hyt, rfl⟩
      rw [← hEq, Finset.card_image_of_injective _ C.inj]
    have hAx_ge3 : 3 ≤ Ax.card := by rw [hAx_card]; exact hrest x hxz
    have hAy_ge2 : 2 ≤ Ay.card := by rw [hAy_card]; exact twoConn_min_deg_two_s3 G h2 (by omega) y
    -- `A` is independent on `C_9`!
    have hA_ind : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 2 ≤ cycDistU 9 i.1 j.1 := fun i hi j hj hij => by
      have hno_consec : ∀ a b : V, (a = x ∧ b = y ∨ a = y ∧ b = x) → ∀ i0 : Fin 9, G.Adj a (C.f i0) → G.Adj b (C.f (nextIdx i0)) → False := by
        intro a b hab i0 hai0 hb1
        let C1 := rotCycle_s3 C i0
        have hC1v : C1.verts = C.verts := rotCycle_verts_s3 C i0
        have ha0 : G.Adj a (C1.f 0) := by dsimp only [C1, rotCycle_s3]; convert hai0 using 2; ext; simp [Nat.mod_eq_of_lt i0.isLt]
        have hb1' : G.Adj b (C1.f 1) := by dsimp only [C1, rotCycle_s3]; convert hb1 using 2; ext; simp [nextIdx, Nat.add_comm]
        have ha_notC : a ∉ C.verts := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hx_notC; exact hy_notC
        have hb_notC : b ∉ C.verts := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hy_notC; exact hx_notC
        have haC : ∀ k : Fin 9, a ≠ C1.f k := fun k h => ha_notC (hC1v ▸ h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
        have hbC : ∀ k : Fin 9, b ≠ C1.f k := fun k h => hb_notC (hC1v ▸ h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
        have hCa : ∀ k : Fin 9, C1.f k ≠ a := fun k => (haC k).symm
        have hCb : ∀ k : Fin 9, C1.f k ≠ b := fun k => (hbC k).symm
        have hab_ne : a ≠ b := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hxy; exact hxy.symm
        exact hnt (isTraceable_chain_s3 G [a, C1.f 0, C1.f 8, C1.f 7, C1.f 6, C1.f 5, C1.f 4, C1.f 3, C1.f 2, C1.f 1, b] (by simp [hn11])
          (by simp [haC, hbC, hCa, hCb, C1.inj.eq_iff, hab_ne, hab_ne.symm])
          (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨ha0, (C1.adj 8).symm, (C1.adj 7).symm, (C1.adj 6).symm, (C1.adj 5).symm, (C1.adj 4).symm, (C1.adj 3).symm, (C1.adj 2).symm, (C1.adj 1).symm, hb1'.symm⟩))
      rcases (Finset.mem_filter.mp hi).2 with hxi | hyi <;> rcases (Finset.mem_filter.mp hj).2 with hxj | hyj
      · exact longest_cycle_same_out_dist_ge2 C hmax hx_notC hij hxi hxj
      · by_contra hlt; push Not at hlt
        rcases fin9_consec_of_lt2 i j hij hlt with rfl | rfl
        · exact hno_consec x y (Or.inl ⟨rfl, rfl⟩) i hxi hyj
        · exact hno_consec y x (Or.inr ⟨rfl, rfl⟩) j hyj hxi
      · by_contra hlt; push Not at hlt
        rcases fin9_consec_of_lt2 i j hij hlt with rfl | rfl
        · exact hno_consec y x (Or.inr ⟨rfl, rfl⟩) i hyi hxj
        · exact hno_consec x y (Or.inl ⟨rfl, rfl⟩) j hxj hyi
      · exact longest_cycle_same_out_dist_ge2 C hmax hy_notC hij hyi hyj
    -- `|A| ≤ 4` (on `C_9`, `A ∪ nextIdx(A)` is disjoint inside `Fin 9`, so `2 * |A| ≤ 9` → `|A| ≤ 4`!)
    have hA_le4 : A.card ≤ 4 := by
      have hinj : Function.Injective (nextIdx : Fin 9 → Fin 9) := fun a b h => by fin_cases a <;> fin_cases b <;> simp [nextIdx] at h ⊢
      have hdisj : Disjoint A (A.image nextIdx) := Finset.disjoint_left.mpr fun t ht1 ht2 => by
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht2
        have hne : s ≠ nextIdx s := by fin_cases s <;> decide
        have hd := hA_ind s hs (nextIdx s) ht1 hne
        fin_cases s <;> simp [nextIdx, cycDistU] at hd
      have hle9 := Finset.card_le_univ (A ∪ A.image nextIdx)
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj, Fintype.card_fin] at hle9; omega
    have hAx_sub_A : Ax ⊆ A := fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl (Finset.mem_filter.mp hi).2⟩
    have hAy_sub_A : Ay ⊆ A := fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inr (Finset.mem_filter.mp hi).2⟩
    have hA_ge3 : 3 ≤ A.card := hAx_ge3.trans (Finset.card_le_card hAx_sub_A)
    by_cases hA4 : A.card = 4
    · -- `|A| = 4`: rotate `C` so `A' = {0, 2, 4, 6}`! Then `A'^+ = {1, 3, 5, 7}` and `A'^- = {8, 1, 3, 5}` are independent → `G - {0, 2, 4, 6}` has 6 components!
      obtain ⟨r, hrA⟩ := indep4_fin9_rot A hA4 hA_ind
      let C' := rotCycle_s3 C r
      have hC'v : C'.verts = C.verts := rotCycle_verts_s3 C r
      have hxC' : ∀ k : Fin 9, x ≠ C'.f k := fun k h => hx_notC (hC'v ▸ h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
      have hyC' : ∀ k : Fin 9, y ≠ C'.f k := fun k h => hy_notC (hC'v ▸ h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
      have hCx' : ∀ k : Fin 9, C'.f k ≠ x := fun k => (hxC' k).symm
      have hCy' : ∀ k : Fin 9, C'.f k ≠ y := fun k => (hyC' k).symm
      have hA'_iff : ∀ k : Fin 9, (G.Adj x (C'.f k) ∨ G.Adj y (C'.f k)) ↔ k ∈ ({0, 2, 4, 6} : Finset (Fin 9)) := fun k => by
        have h1 : (G.Adj x (C'.f k) ∨ G.Adj y (C'.f k)) ↔ (⟨(k.val + r.val) % 9, Nat.mod_lt _ (by omega)⟩ : Fin 9) ∈ A := by
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, C', rotCycle_s3]
        rw [h1, hrA]; exact fin9_rot4_mem r k
      -- Helper: for ANY `i ≠ j ∈ {0, 2, 4, 6}`, `C'.f (nextIdx i) ≁ C'.f (nextIdx j)` (`A^+` independent) AND `C'.f (prev i) ≁ C'.f (prev j)` (`A^-` independent)!
      have hno_edge_plus : ∀ (C1 : CycleVec G 9), C1.verts = C.verts →
          ∀ i j : Fin 9, (G.Adj x (C1.f i) ∨ G.Adj y (C1.f i)) → (G.Adj x (C1.f j) ∨ G.Adj y (C1.f j)) →
          i ≠ j → 2 ≤ cycDistU 9 i.1 j.1 → ¬ G.Adj (C1.f (nextIdx i)) (C1.f (nextIdx j)) := by
        intro C1 hC1v i j hi hj hij hd2 hadj
        let C2 := rotCycle_s3 C1 i
        have hC2v : C2.verts = C.verts := (rotCycle_verts_s3 C1 i).trans hC1v
        obtain ⟨j', hj'_eq⟩ : ∃ j' : Fin 9, j' = ⟨(j.val + 9 - i.val) % 9, Nat.mod_lt _ (by omega)⟩ := ⟨_, rfl⟩
        have h0_m : G.Adj x (C2.f 0) ∨ G.Adj y (C2.f 0) := by
          have h0eq : C2.f 0 = C1.f i := by dsimp only [C2, rotCycle_s3]; congr 1; ext; simp [Nat.mod_eq_of_lt i.isLt]
          rwa [h0eq]
        have hj'_m : G.Adj x (C2.f j') ∨ G.Adj y (C2.f j') := by
          have hjeq : C2.f j' = C1.f j := by dsimp only [C2, rotCycle_s3]; congr 1; ext; rw [hj'_eq]; dsimp only; omega
          rwa [hjeq]
        have h1_j'1 : G.Adj (C2.f 1) (C2.f (nextIdx j')) := by
          dsimp only [C2, rotCycle_s3]; convert hadj using 2
          · ext; simp [nextIdx, Nat.add_comm]
          · ext; simp [nextIdx]; rw [hj'_eq]; dsimp only; omega
        have hj'_range : j' = 2 ∨ j' = 3 ∨ j' = 4 ∨ j' = 5 ∨ j' = 6 ∨ j' = 7 := by
          have hval := congrArg Fin.val hj'_eq; dsimp only at hval
          have hd' : 2 ≤ cycDistU 9 i.1 j.1 := hd2
          unfold cycDistU at hd'; fin_cases j' <;> omega
        have hmk : ∀ L : List V, (hl : L.length = 9) → L.Nodup → (∀ s ∈ L, s ∈ C2.verts) → L.IsChain G.Adj →
            L.head (List.ne_nil_of_length_pos (by rw [hl]; decide)) = C2.f 0 →
            L.getLast (List.ne_nil_of_length_pos (by rw [hl]; decide)) = C2.f j' → False := by
          intro L hl hnd hsub hch hhd hgl
          have hnotL : ∀ r ∉ C2.verts, ∀ s ∈ L, s ≠ r := fun r hr s hs h => hr (h ▸ hsub s hs)
          have hcyc10 : ∀ r ∉ C2.verts, G.Adj r (C2.f 0) → G.Adj r (C2.f j') → False := fun r hr hr0 hrj => by
            refine no_cycle_chain_s3 G hmax (m := 10) (by omega) (by omega) (r :: L) (by simp [hl])
              (List.nodup_cons.mpr ⟨fun hm => hnotL r hr r hm rfl, hnd⟩) ?_ ?_
            · cases L with
              | nil => simp at hl
              | cons a tl =>
                simp only [List.head_cons] at hhd
                exact List.isChain_cons_cons.mpr ⟨hhd ▸ hr0, hch⟩
            · cases L with
              | nil => simp at hl
              | cons a tl =>
                simp only [List.getLast_cons (List.cons_ne_nil a tl), List.head_cons]
                rw [hgl]; exact hrj.symm
          have hham11 : ∀ a b : V, a ∉ C2.verts → b ∉ C2.verts → a ≠ b → G.Adj a (C2.f 0) → G.Adj b (C2.f j') → False := fun a b ha hb hab ha0 hbj => by
            refine hnt (isTraceable_chain_s3 G ((a :: L) ++ [b]) (by simp [hl, hn11]) ?_ ?_)
            · rw [List.nodup_append]; refine ⟨List.nodup_cons.mpr ⟨fun hm => hnotL a ha a hm rfl, hnd⟩, List.nodup_singleton b, ?_⟩
              intro s hs t ht; simp at ht; rw [ht]; rcases List.mem_cons.mp hs with rfl | hsL; exact hab; exact hnotL b hb s hsL
            · cases L with
              | nil => simp at hl
              | cons c tl =>
                have hc1 : (a :: c :: tl).IsChain G.Adj := List.isChain_cons_cons.mpr ⟨(by simpa using hhd) ▸ ha0, hch⟩
                rw [List.isChain_append]
                refine ⟨hc1, List.isChain_singleton b, fun u hu v hv => ?_⟩
                simp at hv; rw [← hv]
                have hu' : u = (c :: tl).getLast (List.cons_ne_nil c tl) := by
                  have := List.getLast?_eq_some_getLast (List.cons_ne_nil a (c :: tl))
                  rw [this] at hu; injection hu with h; subst h; simp
                rw [hu', hgl]; exact hbj.symm
          rcases h0_m with hx0 | hy0 <;> rcases hj'_m with hxj | hyj
          · exact hcyc10 x (by rw [hC2v]; exact hx_notC) hx0 hxj
          · exact hham11 x y (by rw [hC2v]; exact hx_notC) (by rw [hC2v]; exact hy_notC) hxy hx0 hyj
          · exact hham11 y x (by rw [hC2v]; exact hy_notC) (by rw [hC2v]; exact hx_notC) hxy.symm hy0 hxj
          · exact hcyc10 y (by rw [hC2v]; exact hy_notC) hy0 hyj
        rcases hj'_range with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hmk [C2.f 0, C2.f 8, C2.f 7, C2.f 6, C2.f 5, C2.f 4, C2.f 3, C2.f 1, C2.f 2] rfl (by simp [C2.inj.eq_iff]) (fun s hs => by simp at hs; rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
            (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C2.adj 8).symm, (C2.adj 7).symm, (C2.adj 6).symm, (C2.adj 5).symm, (C2.adj 4).symm, (C2.adj 3).symm, h1_j'1.symm, C2.adj 1⟩) rfl rfl
        · exact hmk [C2.f 0, C2.f 8, C2.f 7, C2.f 6, C2.f 5, C2.f 4, C2.f 1, C2.f 2, C2.f 3] rfl (by simp [C2.inj.eq_iff]) (fun s hs => by simp at hs; rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
            (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C2.adj 8).symm, (C2.adj 7).symm, (C2.adj 6).symm, (C2.adj 5).symm, (C2.adj 4).symm, h1_j'1.symm, C2.adj 1, C2.adj 2⟩) rfl rfl
        · exact hmk [C2.f 0, C2.f 8, C2.f 7, C2.f 6, C2.f 5, C2.f 1, C2.f 2, C2.f 3, C2.f 4] rfl (by simp [C2.inj.eq_iff]) (fun s hs => by simp at hs; rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
            (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C2.adj 8).symm, (C2.adj 7).symm, (C2.adj 6).symm, (C2.adj 5).symm, h1_j'1.symm, C2.adj 1, C2.adj 2, C2.adj 3⟩) rfl rfl
        · exact hmk [C2.f 0, C2.f 8, C2.f 7, C2.f 6, C2.f 1, C2.f 2, C2.f 3, C2.f 4, C2.f 5] rfl (by simp [C2.inj.eq_iff]) (fun s hs => by simp at hs; rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
            (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C2.adj 8).symm, (C2.adj 7).symm, (C2.adj 6).symm, h1_j'1.symm, C2.adj 1, C2.adj 2, C2.adj 3, C2.adj 4⟩) rfl rfl
        · exact hmk [C2.f 0, C2.f 8, C2.f 7, C2.f 1, C2.f 2, C2.f 3, C2.f 4, C2.f 5, C2.f 6] rfl (by simp [C2.inj.eq_iff]) (fun s hs => by simp at hs; rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
            (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C2.adj 8).symm, (C2.adj 7).symm, h1_j'1.symm, C2.adj 1, C2.adj 2, C2.adj 3, C2.adj 4, C2.adj 5⟩) rfl rfl
        · exact hmk [C2.f 0, C2.f 8, C2.f 1, C2.f 2, C2.f 3, C2.f 4, C2.f 5, C2.f 6, C2.f 7] rfl (by simp [C2.inj.eq_iff]) (fun s hs => by simp at hs; rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
            (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨(C2.adj 8).symm, h1_j'1.symm, C2.adj 1, C2.adj 2, C2.adj 3, C2.adj 4, C2.adj 5, C2.adj 6⟩) rfl rfl
      have hplus : ∀ i j : Fin 9, i ∈ ({0, 2, 4, 6} : Finset (Fin 9)) → j ∈ ({0, 2, 4, 6} : Finset (Fin 9)) → i ≠ j →
          ¬ G.Adj (C'.f (nextIdx i)) (C'.f (nextIdx j)) := fun i j hi hj hij =>
        hno_edge_plus C' hC'v i j ((hA'_iff i).mpr hi) ((hA'_iff j).mpr hj) hij
          (by fin_cases i <;> fin_cases j <;> simp at hi hj hij <;> decide)
      -- `A'^-`: via `revCycle_s3 C'` (`rev.f 0 = 0, rev.f 3 = 6, rev.f 5 = 4, rev.f 7 = 2`, so `nextIdx` gives `8, 5, 3, 1`)!
      let C'r := revCycle_s3 C'
      have hC'rv : C'r.verts = C.verts := (revCycle_verts_s3 C').trans hC'v
      have hminus : ∀ i j : Fin 9, i ∈ ({0, 3, 5, 7} : Finset (Fin 9)) → j ∈ ({0, 3, 5, 7} : Finset (Fin 9)) → i ≠ j →
          ¬ G.Adj (C'r.f (nextIdx i)) (C'r.f (nextIdx j)) := fun i j hi hj hij =>
        hno_edge_plus C'r hC'rv i j
          ((hA'_iff _).mpr (fin9_rev4_mem i hi))
          ((hA'_iff _).mpr (fin9_rev4_mem j hj))
          hij (by fin_cases i <;> fin_cases j <;> simp at hi hj hij <;> decide)
      let S : Finset V := {C'.f 0, C'.f 2, C'.f 4, C'.f 6}
      have hS4 : S.card = 4 := by
        dsimp only [S]
        rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, C'.inj.eq_iff]; decide),
            Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, C'.inj.eq_iff]; decide),
            Finset.card_pair (C'.inj.ne (by decide))]
      let col : V → Fin (S.card + 2) := fun v =>
        if v = x then ⟨0, by omega⟩ else if v = y then ⟨1, by omega⟩ else if v = C'.f 1 then ⟨2, by omega⟩
        else if v = C'.f 3 then ⟨3, by omega⟩ else if v = C'.f 5 then ⟨4, by omega⟩ else ⟨5, by omega⟩
      exact not_oneTough_joinK1_of_col_s3 G htough S col
        (fun c => by
          have hc : c.val < 6 := by have := c.isLt; omega
          interval_cases hcv : c.val
          · exact ⟨x, by simp [S, hxC'], by ext; simp [col, hcv]⟩
          · exact ⟨y, by simp [S, hyC'], by ext; simp [col, hxy.symm, hcv]⟩
          · exact ⟨C'.f 1, by simp [S, C'.inj.eq_iff], by ext; simp [col, hCx', hCy', hcv]⟩
          · exact ⟨C'.f 3, by simp [S, C'.inj.eq_iff], by ext; simp [col, hCx', hCy', C'.inj.eq_iff, hcv]⟩
          · exact ⟨C'.f 5, by simp [S, C'.inj.eq_iff], by ext; simp [col, hCx', hCy', C'.inj.eq_iff, hcv]⟩
          · exact ⟨C'.f 7, by simp [S, C'.inj.eq_iff], by ext; simp [col, hCx', hCy', C'.inj.eq_iff, hcv]⟩)
        (fun u v huS hvS huv => by
          have hmem : ∀ t : V, t ∉ S → t = x ∨ t = y ∨ t = C'.f 1 ∨ t = C'.f 3 ∨ t = C'.f 5 ∨ t = C'.f 7 ∨ t = C'.f 8 := fun t htS => by
            by_cases htC : t ∈ C'.verts
            · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp htC; fin_cases k <;> simp [S] at htS ⊢
            · have htR : t ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, hC'v ▸ htC⟩; rw [hR_eq] at htR; simp at htR; tauto
          have hno_RC : ∀ r ∈ ({x, y} : Finset V), ∀ k ∈ ({1, 3, 5, 7, 8} : Finset (Fin 9)), ¬ G.Adj r (C'.f k) := fun r hr k hk hrk => by
            have hk4 : k ∈ ({0, 2, 4, 6} : Finset (Fin 9)) := (hA'_iff k).mp (by simp at hr; rcases hr with rfl | rfl; exact Or.inl hrk; exact Or.inr hrk)
            fin_cases k <;> simp at hk hk4
          have h13 : ¬ G.Adj (C'.f 1) (C'.f 3) := hplus 0 2 (by decide) (by decide) (by decide)
          have h15 : ¬ G.Adj (C'.f 1) (C'.f 5) := hplus 0 4 (by decide) (by decide) (by decide)
          have h17 : ¬ G.Adj (C'.f 1) (C'.f 7) := hplus 0 6 (by decide) (by decide) (by decide)
          have h35 : ¬ G.Adj (C'.f 3) (C'.f 5) := hplus 2 4 (by decide) (by decide) (by decide)
          have h37 : ¬ G.Adj (C'.f 3) (C'.f 7) := hplus 2 6 (by decide) (by decide) (by decide)
          have h57 : ¬ G.Adj (C'.f 5) (C'.f 7) := hplus 4 6 (by decide) (by decide) (by decide)
          have h18 : ¬ G.Adj (C'.f 1) (C'.f 8) := fun h => hminus 7 0 (by decide) (by decide) (by decide) (by dsimp only [C'r, revCycle_s3, nextIdx]; exact h)
          have h38 : ¬ G.Adj (C'.f 3) (C'.f 8) := fun h => hminus 5 0 (by decide) (by decide) (by decide) (by dsimp only [C'r, revCycle_s3, nextIdx]; exact h)
          have h58 : ¬ G.Adj (C'.f 5) (C'.f 8) := fun h => hminus 3 0 (by decide) (by decide) (by decide) (by dsimp only [C'r, revCycle_s3, nextIdx]; exact h)
          rcases hmem u huS with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hmem v hvS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals first
            | exact absurd huv (G.loopless.irrefl _) | (ext; simp [col, hCx', hCy', C'.inj.eq_iff]; done)
            | exact absurd huv hnoxy | exact absurd huv.symm hnoxy
            | exact absurd huv (hno_RC _ (Finset.mem_insert_self _ _) _ (by decide)) | exact absurd huv (hno_RC _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) _ (by decide)) | exact absurd huv.symm (hno_RC _ (Finset.mem_insert_self _ _) _ (by decide)) | exact absurd huv.symm (hno_RC _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) _ (by decide))
            | exact absurd huv h13 | exact absurd huv.symm h13 | exact absurd huv h15 | exact absurd huv.symm h15
            | exact absurd huv h17 | exact absurd huv.symm h17 | exact absurd huv h18 | exact absurd huv.symm h18
            | exact absurd huv h35 | exact absurd huv.symm h35 | exact absurd huv h37 | exact absurd huv.symm h37
            | exact absurd huv h38 | exact absurd huv.symm h38 | exact absurd huv h57 | exact absurd huv.symm h57
            | exact absurd huv h58 | exact absurd huv.symm h58)
    · -- `|A| = 3`, so `Ax = A`, `Ay ⊆ A` (`|Ay| ≥ 2`)!
      have hA3 : A.card = 3 := by omega
      have hAx_eq_A : Ax = A := Finset.eq_of_subset_of_card_le hAx_sub_A (by omega)
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha, hA3]; omega : 0 < (A.erase a).card)
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha, hA3]; omega : 0 < ((A.erase a).erase b).card)
      have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm; have hbA : b ∈ A := (Finset.mem_erase.mp hb).2
      have hbc : b ≠ c := (Finset.mem_erase.mp hc).1.symm
      have hac : a ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1.symm
      have hcA : c ∈ A := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
      have hA_eq3 : A = {a, b, c} := (Finset.eq_of_subset_of_card_le
        (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> assumption)
        (by rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc, hA3])).symm
      obtain ⟨r, hr⟩ := indep3_fin9_cases a b c (hA_ind a ha b hbA hab) (hA_ind a ha c hcA hac) (hA_ind b hbA c hcA hbc)
      let C' := rotCycle_s3 C r
      have hC'v : C'.verts = C.verts := rotCycle_verts_s3 C r
      have hx_in_A' : ∀ k : Fin 9, (⟨(k.val + r.val) % 9, Nat.mod_lt _ (by omega)⟩ : Fin 9) ∈ A → G.Adj x (C'.f k) := fun k hk => by
        rw [← hAx_eq_A] at hk; exact (Finset.mem_filter.mp hk).2
      have hA_sub_shift : ∀ i1 i2 i3 : Fin 9, i1 ≠ i2 → i1 ≠ i3 → i2 ≠ i3 →
          (⟨(i1.val + r.val) % 9, Nat.mod_lt _ (by omega)⟩ : Fin 9) ∈ A →
          (⟨(i2.val + r.val) % 9, Nat.mod_lt _ (by omega)⟩ : Fin 9) ∈ A →
          (⟨(i3.val + r.val) % 9, Nat.mod_lt _ (by omega)⟩ : Fin 9) ∈ A →
          (∀ u ∈ ({x, y} : Finset V), ∀ k : Fin 9, G.Adj u (C'.f k) → k = i1 ∨ k = i2 ∨ k = i3) ∧
          ((G.Adj y (C'.f i1) ∧ G.Adj y (C'.f i2)) ∨ (G.Adj y (C'.f i1) ∧ G.Adj y (C'.f i3)) ∨ (G.Adj y (C'.f i2) ∧ G.Adj y (C'.f i3))) := by
        intro i1 i2 i3 h12 h13 h23 hm1 hm2 hm3
        let j1 : Fin 9 := ⟨(i1.val + r.val) % 9, Nat.mod_lt _ (by omega)⟩
        let j2 : Fin 9 := ⟨(i2.val + r.val) % 9, Nat.mod_lt _ (by omega)⟩
        let j3 : Fin 9 := ⟨(i3.val + r.val) % 9, Nat.mod_lt _ (by omega)⟩
        have hj12 : j1 ≠ j2 := fun h => h12 (by have := congrArg Fin.val h; dsimp only [j1, j2] at this; ext; omega)
        have hj13 : j1 ≠ j3 := fun h => h13 (by have := congrArg Fin.val h; dsimp only [j1, j3] at this; ext; omega)
        have hj23 : j2 ≠ j3 := fun h => h23 (by have := congrArg Fin.val h; dsimp only [j2, j3] at this; ext; omega)
        have hA_j : A = {j1, j2, j3} := (Finset.eq_of_subset_of_card_le
          (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> assumption)
          (by rw [Finset.card_insert_of_notMem (by simp [hj12, hj13]), Finset.card_pair hj23, hA3])).symm
        constructor
        · intro u hu k huk
          have hkA : (⟨(k.val + r.val) % 9, Nat.mod_lt _ (by omega)⟩ : Fin 9) ∈ A :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp at hu; rcases hu with rfl | rfl; exact Or.inl huk; exact Or.inr huk⟩
          rw [hA_j] at hkA; simp at hkA
          rcases hkA with h | h | h
          · left; have := congrArg Fin.val h; dsimp only [j1] at this; ext; omega
          · right; left; have := congrArg Fin.val h; dsimp only [j2] at this; ext; omega
          · right; right; have := congrArg Fin.val h; dsimp only [j3] at this; ext; omega
        · obtain ⟨p1, hp1, p2, hp2, hp12⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 2) hAy_ge2)
          have h1 := hAy_sub_A hp1; have h2' := hAy_sub_A hp2
          rw [hA_j] at h1 h2'; simp at h1 h2'
          have hy1 : G.Adj y (C.f p1) := (Finset.mem_filter.mp hp1).2
          have hy2 : G.Adj y (C.f p2) := (Finset.mem_filter.mp hp2).2
          rcases h1 with rfl | rfl | rfl <;> rcases h2' with rfl | rfl | rfl
          · exact absurd rfl hp12
          · exact Or.inl ⟨hy1, hy2⟩
          · exact Or.inr (Or.inl ⟨hy1, hy2⟩)
          · exact Or.inl ⟨hy2, hy1⟩
          · exact absurd rfl hp12
          · exact Or.inr (Or.inr ⟨hy1, hy2⟩)
          · exact Or.inr (Or.inl ⟨hy2, hy1⟩)
          · exact Or.inr (Or.inr ⟨hy2, hy1⟩)
          · exact absurd rfl hp12
      rw [← hA_eq3] at hr
      rcases hr with ⟨hm0, hm2, hm4⟩ | ⟨hm0, hm3, hm6⟩ | ⟨hm0, hm2, hm5⟩ | ⟨hm0, hm2, hm6⟩
      · -- `A' = {0, 2, 4}`!
        have hm0' : (⟨((0 : Fin 9).val + r.val) % 9, Nat.mod_lt _ (by omega)⟩ : Fin 9) ∈ A := by convert hm0 using 1; ext; simp [Nat.mod_eq_of_lt r.isLt]
        have hm2' : (⟨((2 : Fin 9).val + r.val) % 9, Nat.mod_lt _ (by omega)⟩ : Fin 9) ∈ A := by convert hm2 using 1; ext; dsimp only; omega
        have hm4' : (⟨((4 : Fin 9).val + r.val) % 9, Nat.mod_lt _ (by omega)⟩ : Fin 9) ∈ A := by convert hm4 using 1; ext; dsimp only; omega
        obtain ⟨honly, hypair⟩ := hA_sub_shift 0 2 4 (by decide) (by decide) (by decide) hm0' hm2' hm4'
        exact n11_ell9_A024 G htough C' hmax (by rw [hC'v]; exact hxR) (by rw [hC'v]; exact hyR) hxy hnoxy (by rw [hC'v]; exact hR_eq)
          honly (hx_in_A' 0 hm0') (hx_in_A' 2 hm2') (hx_in_A' 4 hm4') hypair
      · -- `A' = {0, 3, 6}`! Rotate `C'` by `0`, `3`, or `6` so `y ~ 0, 3`!
        have hm0' : (⟨((0 : Fin 9).val + r.val) % 9, Nat.mod_lt _ (by omega)⟩ : Fin 9) ∈ A := by convert hm0 using 1; ext; simp [Nat.mod_eq_of_lt r.isLt]
        have hm3' : (⟨((3 : Fin 9).val + r.val) % 9, Nat.mod_lt _ (by omega)⟩ : Fin 9) ∈ A := by convert hm3 using 1; ext; dsimp only; omega
        have hm6' : (⟨((6 : Fin 9).val + r.val) % 9, Nat.mod_lt _ (by omega)⟩ : Fin 9) ∈ A := by convert hm6 using 1; ext; dsimp only; omega
        obtain ⟨honly, hypair⟩ := hA_sub_shift 0 3 6 (by decide) (by decide) (by decide) hm0' hm3' hm6'
        have hx0' := hx_in_A' 0 hm0'; have hx3' := hx_in_A' 3 hm3'; have hx6' := hx_in_A' 6 hm6'
        rcases hypair with ⟨hy0, hy3⟩ | ⟨hy0, hy6⟩ | ⟨hy3, hy6⟩
        · exact n11_ell9_A036 G z hrest hle4 htough hn11 hnt C' hmax (by rw [hC'v]; exact hxR) (by rw [hC'v]; exact hyR)
            hxy hnoxy (by rw [hC'v]; exact hR_eq) honly hx0' hx3' hx6' hy0 hy3
        · let C2 := rotCycle_s3 C' 6; have hC2v : C2.verts = C.verts := (rotCycle_verts_s3 _ _).trans hC'v
          exact n11_ell9_A036 G z hrest hle4 htough hn11 hnt C2 hmax (by rw [hC2v]; exact hxR) (by rw [hC2v]; exact hyR)
            hxy hnoxy (by rw [hC2v]; exact hR_eq)
            (fun u hu k huk => by rcases honly u hu ⟨(k.val + 6) % 9, Nat.mod_lt _ (by omega)⟩ huk with h | h | h <;> (have := congrArg Fin.val h; dsimp only at this; fin_cases k <;> simp at this ⊢))
            hx6' hx0' hx3' hy6 hy0
        · let C2 := rotCycle_s3 C' 3; have hC2v : C2.verts = C.verts := (rotCycle_verts_s3 _ _).trans hC'v
          exact n11_ell9_A036 G z hrest hle4 htough hn11 hnt C2 hmax (by rw [hC2v]; exact hxR) (by rw [hC2v]; exact hyR)
            hxy hnoxy (by rw [hC2v]; exact hR_eq)
            (fun u hu k huk => by rcases honly u hu ⟨(k.val + 3) % 9, Nat.mod_lt _ (by omega)⟩ huk with h | h | h <;> (have := congrArg Fin.val h; dsimp only at this; fin_cases k <;> simp at this ⊢))
            hx3' hx6' hx0' hy3 hy6
      · -- `A' = {0, 2, 5}`!
        have hm0' : (⟨((0 : Fin 9).val + r.val) % 9, Nat.mod_lt _ (by omega)⟩ : Fin 9) ∈ A := by convert hm0 using 1; ext; simp [Nat.mod_eq_of_lt r.isLt]
        have hm2' : (⟨((2 : Fin 9).val + r.val) % 9, Nat.mod_lt _ (by omega)⟩ : Fin 9) ∈ A := by convert hm2 using 1; ext; dsimp only; omega
        have hm5' : (⟨((5 : Fin 9).val + r.val) % 9, Nat.mod_lt _ (by omega)⟩ : Fin 9) ∈ A := by convert hm5 using 1; ext; dsimp only; omega
        obtain ⟨honly, hypair⟩ := hA_sub_shift 0 2 5 (by decide) (by decide) (by decide) hm0' hm2' hm5'
        exact n11_ell9_A025 G z hrest htough hn11 hnt C' hmax (by rw [hC'v]; exact hxR) (by rw [hC'v]; exact hyR)
          hxy hnoxy (by rw [hC'v]; exact hR_eq) honly (hx_in_A' 0 hm0') (hx_in_A' 2 hm2') (hx_in_A' 5 hm5') hypair
      · -- `A' = {0, 2, 6}`: reflect via `C2 := rotCycle_s3 (revCycle_s3 C') 7` (`f 0 = 2, f 2 = 0, f 5 = 6`)!
        have hm0' : (⟨((0 : Fin 9).val + r.val) % 9, Nat.mod_lt _ (by omega)⟩ : Fin 9) ∈ A := by convert hm0 using 1; ext; simp [Nat.mod_eq_of_lt r.isLt]
        have hm2' : (⟨((2 : Fin 9).val + r.val) % 9, Nat.mod_lt _ (by omega)⟩ : Fin 9) ∈ A := by convert hm2 using 1; ext; dsimp only; omega
        have hm6' : (⟨((6 : Fin 9).val + r.val) % 9, Nat.mod_lt _ (by omega)⟩ : Fin 9) ∈ A := by convert hm6 using 1; ext; dsimp only; omega
        obtain ⟨honly, hypair⟩ := hA_sub_shift 0 2 6 (by decide) (by decide) (by decide) hm0' hm2' hm6'
        let C2 := rotCycle_s3 (revCycle_s3 C') 7
        have hC2v : C2.verts = C.verts := (rotCycle_verts_s3 _ _).trans ((revCycle_verts_s3 C').trans hC'v)
        exact n11_ell9_A025 G z hrest htough hn11 hnt C2 hmax (by rw [hC2v]; exact hxR) (by rw [hC2v]; exact hyR)
          hxy hnoxy (by rw [hC2v]; exact hR_eq)
          (fun u hu k huk => by rcases honly u hu ⟨(9 - (k.val + 7) % 9) % 9, Nat.mod_lt _ (by omega)⟩ huk with h | h | h <;> (have := congrArg Fin.val h; dsimp only at this; fin_cases k <;> simp at this ⊢))
          (by dsimp only [C2, rotCycle_s3, revCycle_s3]; exact hx_in_A' 2 hm2')
          (by dsimp only [C2, rotCycle_s3, revCycle_s3]; exact hx_in_A' 0 hm0')
          (by dsimp only [C2, rotCycle_s3, revCycle_s3]; exact hx_in_A' 6 hm6')
          (by rcases hypair with ⟨h0, h2⟩ | ⟨h0, h6⟩ | ⟨h2, h6⟩
              · exact Or.inl ⟨by dsimp only [C2, rotCycle_s3, revCycle_s3]; exact h2, by dsimp only [C2, rotCycle_s3, revCycle_s3]; exact h0⟩
              · exact Or.inr (Or.inr ⟨by dsimp only [C2, rotCycle_s3, revCycle_s3]; exact h0, by dsimp only [C2, rotCycle_s3, revCycle_s3]; exact h6⟩)
              · exact Or.inr (Or.inl ⟨by dsimp only [C2, rotCycle_s3, revCycle_s3]; exact h2, by dsimp only [C2, rotCycle_s3, revCycle_s3]; exact h6⟩))

/-! ### Section 5 (cont.): Longest-cycle existence, `delZ_s3_n11_twoConn`, and master theorem `delZ_s3_11to13_twoConn` -/

/-- Every finite nonempty graph with `δ(G) ≥ 2` contains a longest cycle `C : CycleVec G ℓ` (`3 ≤ ℓ`). -/
private lemma exists_longest_cycle_s3 [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin2 : ∀ v : V, 2 ≤ G.degree v) :
    ∃ (ℓ : ℕ) (C : CycleVec G ℓ), ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec G ℓ') := by
  have hex3 : ∃ ℓ : ℕ, 3 ≤ ℓ ∧ Nonempty (CycleVec G ℓ) := by
    obtain ⟨k, P, hmax⟩ := exists_max_pathVec G
    have hN0_sub : G.neighborFinset (P.f 0) ⊆ Finset.univ.image P.f := by
      intro w hw
      have hadj : G.Adj (P.f 0) w := (G.mem_neighborFinset _ _).mp hw
      by_contra hnot
      have hw_range : w ∉ Set.range P.f := by
        rintro ⟨j, rfl⟩; exact hnot (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
      exact max_path_not_adj_outside_start P hmax hw_range hadj
    have hdeg0 : 2 ≤ (G.neighborFinset (P.f 0)).card := by
      rw [G.card_neighborFinset_eq_degree]; exact hmin2 (P.f 0)
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have hk0' : k = 0 := by omega
      have hle := Finset.card_le_card hN0_sub
      have himg : (Finset.univ.image P.f).card ≤ k + 1 := by
        calc (Finset.univ.image P.f).card ≤ (Finset.univ : Finset (Fin (k + 1))).card := Finset.card_image_le
          _ = k + 1 := by simp
      omega
    let S : Finset (Fin (k + 1)) := Finset.univ.filter (fun i : Fin (k + 1) => G.Adj (P.f 0) (P.f i))
    have hS_card : 2 ≤ S.card := by
      have hsub : G.neighborFinset (P.f 0) ⊆ S.image P.f := by
        intro w hw
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hN0_sub hw)
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.mem_neighborFinset _ _).mp hw⟩, rfl⟩
      have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
      omega
    have h0_notS : (0 : Fin (k + 1)) ∉ S := fun h => G.loopless.irrefl _ (Finset.mem_filter.mp h).2
    have hex_ge2 : ∃ i ∈ S, 2 ≤ i.1 := by
      by_contra hno; push Not at hno
      have hsub : S ⊆ {⟨1, by omega⟩} := by
        intro i hi
        have hlt := hno i hi
        have hne0 : i.1 ≠ 0 := fun h0 => h0_notS (by convert hi; exact Fin.ext h0.symm)
        rw [Finset.mem_singleton]; exact Fin.ext (by dsimp; omega)
      have := Finset.card_le_card hsub
      rw [Finset.card_singleton] at this; omega
    obtain ⟨j, hjS, hj2⟩ := hex_ge2
    have h0j : G.Adj (P.f 0) (P.f j) := (Finset.mem_filter.mp hjS).2
    refine ⟨j.1 + 1, by omega, ⟨{
      hm := by omega
      f := fun t => P.f ⟨t.1, by omega⟩
      inj := fun a b hab => Fin.ext (by have := congrArg Fin.val (P.inj hab); dsimp at this; exact this)
      adj := fun t => by
        by_cases ht : t.1 < j.1
        · have hmod : (t.1 + 1) % (j.1 + 1) = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
          have := P.adj ⟨t.1, by omega⟩
          convert this using 2 <;> (apply Fin.ext; simp [hmod])
        · have hteq : t.1 = j.1 := by omega
          have hmod : (t.1 + 1) % (j.1 + 1) = 0 := by rw [hteq, Nat.mod_self]
          convert h0j.symm using 2
          · apply Fin.ext; exact hteq
          · apply Fin.ext; simp [hmod]
    }⟩⟩
  let P : ℕ → Prop := fun m => Nonempty (CycleVec G m)
  have hle_n : ∀ m, P m → m ≤ Fintype.card V := fun m ⟨C⟩ => by
    have := Finset.card_le_card (Finset.subset_univ C.verts)
    rwa [C.card_verts, Finset.card_univ] at this
  obtain ⟨m0, _, hm0⟩ := hex3
  let ℓ := Nat.findGreatest P (Fintype.card V)
  have hℓP : P ℓ := Nat.findGreatest_spec (P := P) (hle_n m0 hm0) hm0
  obtain ⟨C⟩ := hℓP
  refine ⟨ℓ, C, fun ℓ' hgt => ⟨fun C' => ?_⟩⟩
  have hle' := hle_n ℓ' ⟨C'⟩
  have := Nat.le_findGreatest (P := P) hle' ⟨C'⟩
  omega

/-- **Complete Closure of `n = 11`**: every 2-connected 11-vertex graph with `deg z < 3`,
    `∀ v ≠ z, 3 ≤ deg v`, and `Ls G < 6` is traceable. -/
theorem delZ_s3_n11_twoConn [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h2 : IsTwoConnected G) (z : V) (hdz : G.degree z < 3)
    (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hn11 : Fintype.card V = 11) (hLs : Ls G < 6) : IsTraceable G := by
  by_contra hnt
  have hle4 := s3_11to13_max_deg_le_4 G h2 z hrest (by omega) hLs
  have htough := oneTough_joinK1_of_s3_11to13 G h2 z hdz hrest (by omega) (by omega) hLs
  have hmin2 : ∀ v : V, 2 ≤ G.degree v := fun v => twoConn_min_deg_two_s3 G h2 (by omega) v
  obtain ⟨ℓ, C, hmax⟩ := exists_longest_cycle_s3 G hmin2
  have hℓ_le9 : ℓ ≤ 9 := by
    have := longest_cycle_le_n_sub_2 G h2.1 hnt C; omega
  by_cases h5 : ℓ ≤ 5
  · exact longest_cycle_not_le_5_s3 G h2 z hrest (by omega) C hmax h5
  · have hrange : ℓ = 6 ∨ ℓ = 7 ∨ ℓ = 8 ∨ ℓ = 9 := by omega
    rcases hrange with rfl | rfl | rfl | rfl
    · exact n11_longest_not_6 G h2 z hrest hle4 hn11 C hmax
    · exact n11_longest_not_7 G h2 z hrest hle4 hn11 C hmax
    · exact n11_longest_not_8 G h2 z hrest hle4 htough hn11 hnt C hmax
    · exact n11_longest_not_9 G h2 z hrest hle4 htough hn11 hnt C hmax

/-- **Master Theorem (`s = 3`, `11 ≤ n ≤ 13`, 2-connected)**:
    Every 2-connected graph on `11 ≤ n ≤ 13` vertices with `deg(z) < 3`, `∀ v ≠ z, deg(v) ≥ 3`,
    and `Ls(G) < 6` is traceable. (0 sorry, 0 custom axioms.) -/
theorem delZ_s3_11to13_twoConn [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h2 : IsTwoConnected G) (z : V) (hdz : G.degree z < 3)
    (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hn11 : 11 ≤ Fintype.card V) (hn13 : Fintype.card V ≤ 13)
    (hLs : Ls G < 6) : IsTraceable G := by
  have hcases : Fintype.card V = 11 ∨ Fintype.card V = 12 ∨ Fintype.card V = 13 := by omega
  rcases hcases with h11 | h12 | h13
  · exact delZ_s3_n11_twoConn G h2 z hdz hrest h11 hLs
  · exact delZ_s3_n12_twoConn G h2 z hdz hrest h12 hLs
  · exact delZ_s3_n13_twoConn G h2 z hdz hrest h13 hLs

end WOWII190
