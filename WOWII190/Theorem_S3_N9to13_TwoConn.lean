import WOWII190.Theorem_S3_N7N8
import WOWII190.TheoremA_S3_N12_Part2
import WOWII190.TheoremC_SmallN_OneTough
import WOWII190.KleitmanWest3
import WOWII190.S3_CutVertex_Final
import WOWII190.R40_S3_MissZ_T1_Close
import WOWII190.R40_S3_MissZ_N10_Deg3

/-!
# `Theorem_S3_N9to13_TwoConn.lean` — Unconditional `s = 3, δ < 3, 9 ≤ n ≤ 13` 2-Connected Closure

Proves `delZ_s3_9to13_twoConn`:
Every 2-connected graph `G` on `9 ≤ n ≤ 13` vertices with `∃ z, G.degree z < 3 ∧ ∀ v ≠ z, 3 ≤ G.degree v`
and `Ls G < 6` is traceable (`IsTraceable G`).

0 `sorry`, 0 custom axioms, NO `native_decide`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Section 1: Basic Degree Bounds, `z`-Neighborhood `{a, b}`, and `kw3` Reductions -/

private lemma twoConn_min_deg_two (G : SimpleGraph V) [DecidableRel G.Adj]
    (h2 : IsTwoConnected G) (hn3 : 3 ≤ Fintype.card V) (v : V) :
    2 ≤ G.degree v := by
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  by_contra hlt
  have hpos : 1 ≤ G.degree v := degree_pos_of_connected G h2.1 v
  have h1 : G.degree v = 1 := by omega
  rw [← G.card_neighborFinset_eq_degree] at h1
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
  have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp (hw ▸ Finset.mem_singleton_self w)
  have hex : ∃ u : V, u ≠ v ∧ u ≠ w := by
    by_contra hall; push Not at hall
    have hsub : Finset.univ ⊆ ({v, w} : Finset V) := fun x _ => by
      by_cases hxv : x = v
      · subst hxv; exact Finset.mem_insert_self x _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (hall x hxv))
    have hc := Finset.card_le_card hsub
    have hpair := Finset.card_insert_le v {w}
    rw [Finset.card_singleton] at hpair
    rw [Finset.card_univ] at hc
    omega
  obtain ⟨u, huv, huw⟩ := hex
  have hconnW := h2.2 w
  have hu_mem : u ∈ Finset.univ.erase w := Finset.mem_erase.mpr ⟨huw, Finset.mem_univ u⟩
  have hv_mem : v ∈ Finset.univ.erase w := Finset.mem_erase.mpr ⟨hvw.ne, Finset.mem_univ v⟩
  obtain ⟨p, hp⟩ := hconnW.2 v hv_mem u hu_mem
  cases p with
  | nil => exact huv rfl
  | @cons _ y _ hadj rest =>
    have hyw : y = w := by
      have hyN : y ∈ ({w} : Finset V) := hw ▸ (G.mem_neighborFinset v y).mpr hadj
      exact Finset.mem_singleton.mp hyN
    have hy_mem : y ∈ Finset.univ.erase w :=
      hp y (List.mem_cons_of_mem _ (Walk.start_mem_support rest))
    exact (Finset.mem_erase.mp hy_mem).1 hyw

private lemma ls_lt_six_max_deg_five (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hLs : Ls G < 6) (v : V) :
    G.degree v ≤ 5 := by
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
  have hlt : (G.degree v : ℝ) < 6 := lt_of_le_of_lt hls hLs
  exact Nat.lt_succ_iff.mp (by exact_mod_cast hlt)

private lemma z_nbrs_ab (G : SimpleGraph V) [DecidableRel G.Adj]
    (h2 : IsTwoConnected G) (hn3 : 3 ≤ Fintype.card V)
    (z : V) (hdz : G.degree z < 3) :
    ∃ a b : V, a ≠ b ∧ a ≠ z ∧ b ≠ z ∧ G.neighborFinset z = {a, b} := by
  have hge2 := twoConn_min_deg_two G h2 hn3 z
  have hdz2 : G.degree z = 2 := by omega
  rw [← G.card_neighborFinset_eq_degree] at hdz2
  obtain ⟨a, b, hab, hNab⟩ := Finset.card_eq_two.mp hdz2
  have hza : G.Adj z a := (G.mem_neighborFinset z a).mp (hNab ▸ Finset.mem_insert_self a _)
  have hzb : G.Adj z b := (G.mem_neighborFinset z b).mp (hNab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  exact ⟨a, b, hab, hza.ne.symm, hzb.ne.symm, hNab⟩

private lemma step1_deg_ab_12_13 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hn12 : 12 ≤ Fintype.card V) (hLs : Ls G < 6)
    {v₀ : V} (hv₀z : G.Adj z v₀) : G.degree v₀ = 3 := by
  have hv₀_ne_z : v₀ ≠ z := hv₀z.ne.symm
  have h3 : 3 ≤ G.degree v₀ := hrest v₀ hv₀_ne_z
  by_contra hne
  have h4 : 4 ≤ G.degree v₀ := by omega
  have hmin_out : ∀ v : V, v ≠ v₀ → ¬ G.Adj v₀ v → 3 ≤ G.degree v := fun v _ hnv => by
    apply hrest v
    intro hvz
    rw [hvz] at hnv
    exact hnv hv₀z.symm
  obtain ⟨L, hLs_L, hbound⟩ := kw3_leaf_bound_root G hConn v₀ (d := 4) (by omega) h4 hmin_out
  rcases hbound with h4L | ⟨hle, _⟩
  · have h6L : (6 : ℝ) ≤ L := by exact_mod_cast (by omega : 6 ≤ L)
    linarith
  · have hle5 := ls_lt_six_max_deg_five G hConn hLs v₀
    omega

private lemma tree_deg_pos_ge2' (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Subgraph G) (hT : IsTree T.coe) (hcard2 : 2 ≤ T.verts.toFinset.card)
    {x : V} (hx : x ∈ T.verts) : 1 ≤ T.degree x := by
  have hex : ∃ y ∈ T.verts.toFinset, y ≠ x := by
    by_contra hall; push Not at hall
    have hsub : T.verts.toFinset ⊆ {x} := fun y hy => Finset.mem_singleton.mpr (hall y hy)
    have := Finset.card_le_card hsub; rw [Finset.card_singleton] at this; omega
  obtain ⟨y, hy_mem, hyx⟩ := hex
  obtain ⟨p⟩ := hT.1 ⟨x, hx⟩ ⟨y, Set.mem_toFinset.mp hy_mem⟩
  cases p with
  | nil => exact absurd rfl hyx
  | @cons _ w _ hadj _ =>
    change 1 ≤ Fintype.card (T.neighborSet x)
    exact Fintype.card_pos_iff.mpr ⟨⟨w.1, hadj⟩⟩

private lemma kw_deadLeaf_addStarSub_spanning' {G : SimpleGraph V} [DecidableRel G.Adj]
    (T : Subgraph G) (x : V) (hx : x ∈ T.verts) (S : Finset V)
    (hS_disj : ∀ w ∈ S, w ∉ T.verts) (hS_adj : ∀ w ∈ S, G.Adj x w)
    (hx_not_dead : x ∉ deadLeafFinset T) (hsp : (addStarSub T x hx S hS_adj).IsSpanning) :
    (deadLeafFinset T).card + S.card ≤ (deadLeafFinset (addStarSub T x hx S hS_adj)).card := by
  have hD_sub := deadLeaf_subset_addStarSub G T x hx S hS_disj hS_adj hx_not_dead
  have hS_sub : S ⊆ deadLeafFinset (addStarSub T x hx S hS_adj) := fun w hw => by
    rw [deadLeafFinset, Finset.mem_filter, leafFinset, Finset.mem_filter, Set.mem_toFinset]
    exact ⟨⟨Or.inr hw, addStarSub_degree_new G T x hx S hS_disj hS_adj hw⟩, fun u _ => hsp u⟩
  have hdisj : Disjoint (deadLeafFinset T) S := Finset.disjoint_left.mpr fun w hwD hwS => by
    rw [deadLeafFinset, Finset.mem_filter, leafFinset, Finset.mem_filter, Set.mem_toFinset] at hwD
    exact hS_disj w hwS hwD.1.1
  have hle := Finset.card_le_card (Finset.union_subset hD_sub hS_sub)
  rwa [Finset.card_union_of_disjoint hdisj] at hle

/-- One-vertex-degree-2 variant of `kw3_step`: if at most `z` can have degree `2`,
absorbing `z` happens at most once (`z ∈ T'` afterwards) and drops `kwPsi` by at most `1`
(or gains `+1` if `T'` becomes spanning). -/
private lemma kw3_step_one_deg2 (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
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
      · have hD' := kw_deadLeaf_addStarSub_spanning' T x hx S hS_disj hS_adj hx_nd hsp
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
            kw_deadLeaf_addStarSub_spanning' T x hx S hS_disj hS_adj hx_nd hsp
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
              kw_deadLeaf_addStarSub_spanning' T1 y hy1 S2 hS2_disj hS2_adj hy_nd1 hsp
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
        have hx_pos := tree_deg_pos_ge2' G T hT hcard2 hx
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
          have hw_pos := tree_deg_pos_ge2' G T hT hcard2 hwT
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
          have h2 : 2 ≤ ((G.neighborFinset y).filter (fun w => w ∉ T.verts ∧ w ≠ y)).card := by
            change 2 ≤ Out.card; omega
          exact hM3 ⟨x, hx, hx_leaf, y, hy, hxy, h2⟩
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

private lemma step1b_n13_all_deg3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (h2 : IsTwoConnected G) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hn13 : Fintype.card V = 13) (hLs : Ls G < 6) :
    ∀ v : V, v ≠ z → G.degree v = 3 := by
  have hdz2 : 2 ≤ G.degree z := twoConn_min_deg_two G h2 (by omega) z
  intro v₀ hv₀z
  by_contra hne
  have h3 : 3 ≤ G.degree v₀ := hrest v₀ hv₀z
  have h4 : 4 ≤ G.degree v₀ := by omega
  have hle5 : G.degree v₀ ≤ 5 := ls_lt_six_max_deg_five G h2.1 hLs v₀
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
  have hnotsp0 : ¬ T0.IsSpanning := by
    intro hsp
    have heq : T0.verts.toFinset = Finset.univ := by ext v; simp [hsp v]
    have hc := congrArg Finset.card heq; rw [Finset.card_univ, hn13] at hc; omega
  have hPsi0 : (7 : ℤ) ≤ kwPsi G T0 := by unfold kwPsi; omega
  have hrun_in : ∀ k : ℕ, ∀ T : Subgraph G, IsTree T.coe → z ∈ T.verts →
      Fintype.card V - T.verts.toFinset.card ≤ k → ¬ T.IsSpanning →
      (6 : ℤ) ≤ kwPsi G T →
      ∃ Tfin : Subgraph G, Tfin.IsSpanning ∧ IsTree Tfin.coe ∧ (8 : ℤ) ≤ kwPsi G Tfin := by
    intro k; induction k with
    | zero =>
      intro T _ _ hk hns _
      exfalso; apply hns; intro v
      have heq : T.verts.toFinset = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [Finset.card_univ]; omega)
      exact Set.mem_toFinset.mp (heq ▸ Finset.mem_univ v)
    | succ k ih =>
      intro T hT hzT hk hns hPsi
      have hminT : ∀ v : V, v ∉ T.verts → 3 ≤ G.degree v := fun v hv =>
        hrest v (fun h => hv (h ▸ hzT))
      have hcard2 : 2 ≤ T.verts.toFinset.card := by
        by_contra hlt
        have hz_in : z ∈ T.verts.toFinset := Set.mem_toFinset.mpr hzT
        have heq1 : T.verts.toFinset = {z} := Finset.eq_of_subset_of_card_le
          (fun w hw => by
            have := Finset.card_le_one.mp (by omega : T.verts.toFinset.card ≤ 1) w hw z hz_in
            exact Finset.mem_singleton.mpr this)
          (by rw [Finset.card_singleton]; exact Finset.card_pos.mpr ⟨z, hz_in⟩)
        -- Actually we only call hrun_in when 2 ≤ card, or check kwPsi ≥ 6!
        have hL_le : (leafFinset T).card ≤ 1 :=
          (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [heq1, Finset.card_singleton])
        have hD_le : (deadLeafFinset T).card ≤ 1 :=
          (Finset.card_le_card (Finset.filter_subset _ _)).trans hL_le
        unfold kwPsi at hPsi; omega
      obtain ⟨T', hT', hsub', hlt, hstep⟩ := kw3_step G h2.1 T hminT hT hcard2 hns
      by_cases hsp' : T'.IsSpanning
      · rw [if_pos hsp'] at hstep; exact ⟨T', hsp', hT', by omega⟩
      · rw [if_neg hsp', add_zero] at hstep
        exact ih T' hT' (hsub' hzT) (by omega) hsp' (by omega)
  have hrun_out : ∀ k : ℕ, ∀ T : Subgraph G, IsTree T.coe → T0.verts ⊆ T.verts →
      Fintype.card V - T.verts.toFinset.card ≤ k → ¬ T.IsSpanning →
      (7 : ℤ) ≤ kwPsi G T →
      ∃ Tfin : Subgraph G, Tfin.IsSpanning ∧ IsTree Tfin.coe ∧ (8 : ℤ) ≤ kwPsi G Tfin := by
    intro k; induction k with
    | zero =>
      intro T _ _ hk hns _
      exfalso; apply hns; intro v
      have heq : T.verts.toFinset = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [Finset.card_univ]; omega)
      exact Set.mem_toFinset.mp (heq ▸ Finset.mem_univ v)
    | succ k ih =>
      intro T hT hsub hk hns hPsi
      by_cases hzT : z ∈ T.verts
      · exact hrun_in (k + 1) T hT hzT hk hns (by omega)
      · have hcard2 : 2 ≤ T.verts.toFinset.card := by
          have := Finset.card_le_card (show T0.verts.toFinset ⊆ T.verts.toFinset from
            fun u hu => Set.mem_toFinset.mpr (hsub (Set.mem_toFinset.mp hu)))
          omega
        obtain ⟨T', hT', hsub', hlt, hbranch⟩ := kw3_step_one_deg2 G h2.1 z hdz2 hrest T hzT hT hcard2 hns
        rcases hbranch with ⟨hzT', hstep⟩ | ⟨_, hstep⟩
        · by_cases hsp' : T'.IsSpanning
          · rw [if_pos hsp'] at hstep; exact ⟨T', hsp', hT', by omega⟩
          · rw [if_neg hsp'] at hstep
            exact hrun_in k T' hT' hzT' (by omega) hsp' (by omega)
        · by_cases hsp' : T'.IsSpanning
          · rw [if_pos hsp'] at hstep; exact ⟨T', hsp', hT', by omega⟩
          · rw [if_neg hsp', add_zero] at hstep
            exact ih T' hT' (hsub.trans hsub') (by omega) hsp' (by omega)
  obtain ⟨Tfin, hspfin, hTfin, hPsifin⟩ :=
    hrun_out (Fintype.card V) T0 hT0 (Set.Subset.refl _) (Nat.sub_le _ _) hnotsp0 hPsi0
  have hVfin : Tfin.verts.toFinset.card = 13 := by
    have : Tfin.verts.toFinset = Finset.univ := by ext v; simp [hspfin v]
    rw [this, Finset.card_univ, hn13]
  have hDfin : deadLeafFinset Tfin = leafFinset Tfin := by
    ext u; simp only [deadLeafFinset, Finset.mem_filter, and_iff_left_iff_imp]; intro _ w _; exact hspfin w
  unfold kwPsi at hPsifin; rw [hDfin, hVfin] at hPsifin
  have hL6 : 6 ≤ (leafFinset Tfin).card := by omega
  have hLs_ge : ((leafFinset Tfin).card : ℝ) ≤ Ls G := ls_ge_leaves_of_subtree G h2.1 Tfin hTfin
  have h6R : (6 : ℝ) ≤ (leafFinset Tfin).card := by exact_mod_cast hL6
  linarith

/-! ## Section 3: `IsOneTough (G - z)` Branch (`8 ≤ n' ≤ 12`) -/

private lemma delZ_min_deg_two (G : SimpleGraph V) [DecidableRel G.Adj]
    (h2 : IsTwoConnected G) (hn3 : 3 ≤ Fintype.card V) (z : V)
    (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v) (v : ({v : V | v ≠ z} : Set V)) :
    2 ≤ (G.induce {v : V | v ≠ z}).degree v := by
  set G' := G.induce {v : V | v ≠ z}
  have h3 := hrest v.1 v.2
  have hsub : G.neighborFinset v.1 ⊆
      insert z ((G'.neighborFinset v).image Subtype.val) := fun w hw => by
    have hvw : G.Adj v.1 w := (G.mem_neighborFinset v.1 w).mp hw
    by_cases hwz : w = z
    · rw [hwz]; exact Finset.mem_insert_self z _
    · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨w, hwz⟩, ?_, rfl⟩)
      exact (G'.mem_neighborFinset v ⟨w, hwz⟩).mpr hvw
  have hle := Finset.card_le_card hsub
  have hcard_ins := Finset.card_insert_le z ((G'.neighborFinset v).image Subtype.val)
  have himg := Finset.card_image_of_injective (G'.neighborFinset v) Subtype.val_injective
  have hdegG' : (G'.neighborFinset v).card = G'.degree v := G'.card_neighborFinset_eq_degree v
  rw [G.card_neighborFinset_eq_degree] at hle
  change 2 ≤ G'.degree v
  omega

private lemma delZ_deg_ge_three_of_not_adj_z (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    {v : ({v : V | v ≠ z} : Set V)} (hnz : ¬ G.Adj z v.1) :
    3 ≤ (G.induce {v : V | v ≠ z}).degree v := by
  set G' := G.induce {v : V | v ≠ z}
  have h3 := hrest v.1 v.2
  have hsub : G.neighborFinset v.1 ⊆ (G'.neighborFinset v).image Subtype.val := fun w hw => by
    have hvw : G.Adj v.1 w := (G.mem_neighborFinset v.1 w).mp hw
    have hwz : w ≠ z := fun h => hnz (h ▸ hvw.symm)
    exact Finset.mem_image.mpr ⟨⟨w, hwz⟩, (G'.mem_neighborFinset v ⟨w, hwz⟩).mpr hvw, rfl⟩
  have hle := Finset.card_le_card hsub
  have himg := Finset.card_image_of_injective (G'.neighborFinset v) Subtype.val_injective
  have hdegG' : (G'.neighborFinset v).card = G'.degree v := G'.card_neighborFinset_eq_degree v
  rw [G.card_neighborFinset_eq_degree] at hle
  change 3 ≤ G'.degree v
  omega

private lemma isTwoConnected_of_isOneTough {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (htough : IsOneTough H)
    (hn3 : 3 ≤ Fintype.card W) (hmin2 : ∀ v : W, 2 ≤ H.degree v) :
    IsTwoConnected H := by
  have hconn : H.Connected := by
    by_contra hnot
    obtain ⟨u, v, huv_not⟩ : ∃ u v : W, ¬ H.Reachable u v := by
      rw [SimpleGraph.connected_iff_exists_forall_reachable] at hnot
      push Not at hnot
      haveI : Nonempty W := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨x⟩ := ‹Nonempty W›
      obtain ⟨y, hy⟩ := hnot x
      exact ⟨x, y, hy⟩
    let C := Finset.univ.filter (fun w : W => H.Reachable u w)
    have huC : u ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ u, SimpleGraph.Reachable.refl u⟩
    have hvC : v ∉ C := fun h => huv_not (Finset.mem_filter.mp h).2
    have hC2 : 2 ≤ C.card := by
      have h2 := hmin2 u
      rw [← H.card_neighborFinset_eq_degree] at h2
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (H.neighborFinset u).card)
      have huw : H.Adj u w := (H.mem_neighborFinset u w).mp hw
      have hwC : w ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ w, huw.reachable⟩
      have hsub : ({u, w} : Finset W) ⊆ C := fun x hx => by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact huC
        · rw [Finset.mem_singleton.mp hx']; exact hwC
      have hc := Finset.card_le_card hsub
      rw [Finset.card_pair huw.ne] at hc; exact hc
    obtain ⟨w, hwC_erase⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem huC]; omega : 0 < (C.erase u).card)
    have hwu : w ≠ u := (Finset.mem_erase.mp hwC_erase).1
    have hwC : w ∈ C := (Finset.mem_erase.mp hwC_erase).2
    let S : Finset W := {u}
    let f : {x : W // x ∉ S} → Fin (S.card + 1) := fun x =>
      if x.1 ∈ C then ⟨0, by simp [S]⟩ else ⟨1, by simp [S]⟩
    have hf_surj : Function.Surjective f := fun i => by
      have hi : i.1 = 0 ∨ i.1 = 1 := by have := i.2; simp [S] at this; omega
      rcases hi with h0 | h1
      · refine ⟨⟨w, fun h => hwu (Finset.mem_singleton.mp h)⟩, ?_⟩
        dsimp [f]; rw [if_pos hwC]; exact Fin.ext h0.symm
      · refine ⟨⟨v, fun h => hvC (Finset.mem_singleton.mp h ▸ huC)⟩, ?_⟩
        dsimp [f]; rw [if_neg hvC]; exact Fin.ext h1.symm
    obtain ⟨x, y, hxy, hfne⟩ := htough S (Finset.singleton_nonempty u) f hf_surj
    dsimp [f] at hfne
    by_cases hxC : x.1 ∈ C <;> by_cases hyC : y.1 ∈ C
    · rw [if_pos hxC, if_pos hyC] at hfne; exact hfne rfl
    · exact hyC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hxC).2.trans hxy.reachable⟩)
    · exact hxC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hyC).2.trans hxy.symm.reachable⟩)
    · rw [if_neg hxC, if_neg hyC] at hfne; exact hfne rfl
  refine ⟨hconn, fun u => ?_⟩
  by_contra hnot
  have hU_ne : (Finset.univ.erase u).Nonempty := by
    have := Finset.card_erase_of_mem (Finset.mem_univ u)
    rw [Finset.card_univ] at this
    exact Finset.card_pos.mp (by omega)
  obtain ⟨x, hxU⟩ := hU_ne
  let C0 := (Finset.univ.erase u).filter (fun w => ReachIn H (Finset.univ.erase u) x w)
  have hxC0 : x ∈ C0 := Finset.mem_filter.mpr ⟨hxU, rIn_refl H _ hxU⟩
  have hne_all : ∃ y ∈ Finset.univ.erase u, y ∉ C0 := by
    by_contra hall; push Not at hall
    have heq : Finset.univ.erase u = C0 :=
      Finset.Subset.antisymm hall (Finset.filter_subset _ _)
    have hC0conn : IsConnectedSet H C0 := by
      refine ⟨⟨x, hxC0⟩, fun a ha b hb => ?_⟩
      obtain ⟨pa, hpa⟩ := (Finset.mem_filter.mp ha).2
      obtain ⟨pb, hpb⟩ := (Finset.mem_filter.mp hb).2
      have hwa : ReachIn H C0 x a := ⟨pa, fun w hw => Finset.mem_filter.mpr ⟨hpa w hw, ?_⟩⟩
      · have hwb : ReachIn H C0 x b := ⟨pb, fun w hw => Finset.mem_filter.mpr ⟨hpb w hw, ?_⟩⟩
        · exact rIn_trans H C0 (rIn_symm H C0 hwa) hwb
        · exact (Finset.mem_filter.mp (hall w (hpb w hw))).2
      · exact (Finset.mem_filter.mp (hall w (hpa w hw))).2
    exact hnot (heq ▸ hC0conn)
  obtain ⟨y, hyU, hyC0⟩ := hne_all
  let S : Finset W := {u}
  let f : {w : W // w ∉ S} → Fin (S.card + 1) := fun w =>
    if w.1 ∈ C0 then ⟨0, by simp [S]⟩ else ⟨1, by simp [S]⟩
  have hf_surj : Function.Surjective f := fun i => by
    have hi : i.1 = 0 ∨ i.1 = 1 := by have := i.2; simp [S] at this; omega
    rcases hi with h0 | h1
    · refine ⟨⟨x, fun h => (Finset.mem_erase.mp hxU).1 (Finset.mem_singleton.mp h)⟩, ?_⟩
      dsimp [f]; rw [if_pos hxC0]; exact Fin.ext h0.symm
    · refine ⟨⟨y, fun h => (Finset.mem_erase.mp hyU).1 (Finset.mem_singleton.mp h)⟩, ?_⟩
      dsimp [f]; rw [if_neg hyC0]; exact Fin.ext h1.symm
  obtain ⟨w1, w2, hw12, hfne⟩ := htough S (Finset.singleton_nonempty u) f hf_surj
  have hw1U : w1.1 ∈ Finset.univ.erase u :=
    Finset.mem_erase.mpr ⟨fun h => w1.2 (Finset.mem_singleton.mpr h), Finset.mem_univ _⟩
  have hw2U : w2.1 ∈ Finset.univ.erase u :=
    Finset.mem_erase.mpr ⟨fun h => w2.2 (Finset.mem_singleton.mpr h), Finset.mem_univ _⟩
  dsimp [f] at hfne
  by_cases h1 : w1.1 ∈ C0 <;> by_cases h2 : w2.1 ∈ C0
  · rw [if_pos h1, if_pos h2] at hfne; exact hfne rfl
  · exact h2 (Finset.mem_filter.mpr ⟨hw2U, rIn_trans H _ (Finset.mem_filter.mp h1).2 (rIn_step H _ hw1U hw2U hw12)⟩)
  · exact h1 (Finset.mem_filter.mpr ⟨hw1U, rIn_trans H _ (Finset.mem_filter.mp h2).2 (rIn_step H _ hw2U hw1U hw12.symm)⟩)
  · rw [if_neg h1, if_neg h2] at hfne; exact hfne rfl

/-- Universal helper: if `C` is a cycle of `G' = G - z` missing only ONE vertex `x` (`ℓ = n' - 1`),
and `G.Adj z x`, and `∃ c ∈ C.verts, G'.Adj x c`, then `IsTraceable G`. -/
private lemma isTraceable_of_cycle_delZ_R1 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) {ℓ : ℕ} (C : CycleVec (G.induce {v : V | v ≠ z}) ℓ)
    (hn : ℓ + 2 = Fintype.card V)
    {x : ({v : V | v ≠ z} : Set V)} (hx : x ∉ C.verts) (hzx : G.Adj z x.1)
    {c : ({v : V | v ≠ z} : Set V)} (hc : c ∈ C.verts) (hxc : G.Adj x.1 c.1) :
    IsTraceable G := by
  have hℓ := C.hm
  obtain ⟨r, hr⟩ := C.mem_verts.mp hc
  let Cr := C.rotate r
  have hCr0 : Cr.f ⟨0, by omega⟩ = c := by
    have : Cr.f ⟨0, by omega⟩ = C.f r := by
      dsimp [Cr, CycleVec.rotate]; congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt r.2])
    rw [this, hr]
  let g : Fin (ℓ + 2) → V := fun t =>
    if h0 : t.1 = 0 then z
    else if h1 : t.1 = 1 then x.1
    else (Cr.f ⟨t.1 - 2, by omega⟩).1
  have hginj : Function.Injective g := by
    intro i j hij
    dsimp only [g] at hij
    split_ifs at hij with hi0 hj0 hj1 hi1 hj0 hj1 hi1 hj0 hj1
    · exact Fin.ext (by omega)
    · exact absurd hij.symm x.2
    · exact absurd hij.symm (Cr.f ⟨j.1 - 2, by omega⟩).2
    · exact absurd hij x.2
    · exact Fin.ext (by omega)
    · have : C.f ⟨(r.1 + (j.1 - 2)) % ℓ, Nat.mod_lt _ (by omega)⟩ = x := Subtype.ext hij.symm
      exact absurd (C.mem_verts.mpr ⟨_, this⟩) hx
    · exact absurd hij (Cr.f ⟨i.1 - 2, by omega⟩).2
    · have : C.f ⟨(r.1 + (i.1 - 2)) % ℓ, Nat.mod_lt _ (by omega)⟩ = x := Subtype.ext hij
      exact absurd (C.mem_verts.mpr ⟨_, this⟩) hx
    · have h := congrArg Fin.val (Cr.inj (Subtype.ext hij))
      dsimp at h; exact Fin.ext (by omega)
  have hgadj : ∀ t : Fin (ℓ + 1), G.Adj (g t.castSucc) (g t.succ) := by
    intro t
    dsimp only [g]
    simp only [Fin.val_castSucc, Fin.val_succ]
    by_cases ht0 : t.1 = 0
    · rw [dif_pos ht0, dif_neg (by omega), dif_pos (by omega)]; exact hzx
    · by_cases ht1 : t.1 = 1
      · rw [dif_neg ht0, dif_pos ht1, dif_neg (by omega), dif_neg (by omega)]
        convert hxc using 2
        have : (⟨t.1 + 1 - 2, by omega⟩ : Fin ℓ) = ⟨0, by omega⟩ := Fin.ext (by simp; omega)
        rw [this, hCr0]
      · rw [dif_neg ht0, dif_neg ht1, dif_neg (by omega), dif_neg (by omega)]
        have h := Cr.adj ⟨t.1 - 2, by omega⟩
        have hmod : (⟨(t.1 - 2 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩ : Fin ℓ) = ⟨t.1 + 1 - 2, by omega⟩ :=
          Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)
        rw [hmod] at h
        exact h
  let P : PathVec G (ℓ + 1) := ⟨g, hginj, hgadj⟩
  exact ⟨P.f 0, P.f (Fin.last (ℓ + 1)), PathVec.toWalkAux _ P.f P.adj,
    P.isHamiltonian_of_card_eq (by omega)⟩

/-- Universal helper: if `C` is a cycle of `G' = G - z` missing only `{a', b'}` (`ℓ = n' - 2`),
and `z ~ a, z ~ b`, and `∃ c ∈ C.verts, G.Adj b c`, then `IsTraceable G`. -/
private lemma isTraceable_of_cycle_delZ_R2_ab (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) {ℓ : ℕ} (C : CycleVec (G.induce {v : V | v ≠ z}) ℓ)
    (hn : ℓ + 3 = Fintype.card V)
    {a b : ({v : V | v ≠ z} : Set V)} (hab : a ≠ b)
    (ha : a ∉ C.verts) (hb : b ∉ C.verts) (hza : G.Adj z a.1) (hzb : G.Adj z b.1)
    {c : ({v : V | v ≠ z} : Set V)} (hc : c ∈ C.verts) (hbc : G.Adj b.1 c.1) :
    IsTraceable G := by
  have hℓ := C.hm
  obtain ⟨r, hr⟩ := C.mem_verts.mp hc
  let Cr := C.rotate r
  have hCr0 : Cr.f ⟨0, by omega⟩ = c := by
    have : Cr.f ⟨0, by omega⟩ = C.f r := by
      dsimp [Cr, CycleVec.rotate]; congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt r.2])
    rw [this, hr]
  let g : Fin (ℓ + 3) → V := fun t =>
    if h0 : t.1 = 0 then a.1
    else if h1 : t.1 = 1 then z
    else if h2 : t.1 = 2 then b.1
    else (Cr.f ⟨t.1 - 3, by omega⟩).1
  have hginj : Function.Injective g := by
    intro i j hij
    dsimp only [g] at hij
    split_ifs at hij with hi0 hj0 hj1 hj2 hi1 hj0 hj1 hj2 hi2 hj0 hj1 hj2 hj0 hj1 hj2
    · exact Fin.ext (by omega)
    · exact absurd hij a.2
    · exact absurd (Subtype.ext hij) hab
    · have : C.f ⟨(r.1 + (j.1 - 3)) % ℓ, Nat.mod_lt _ (by omega)⟩ = a := Subtype.ext hij.symm
      exact absurd (C.mem_verts.mpr ⟨_, this⟩) ha
    · exact absurd hij.symm a.2
    · exact Fin.ext (by omega)
    · exact absurd hij.symm b.2
    · exact absurd hij.symm (Cr.f ⟨j.1 - 3, by omega⟩).2
    · exact absurd (Subtype.ext hij.symm) hab
    · exact absurd hij b.2
    · exact Fin.ext (by omega)
    · have : C.f ⟨(r.1 + (j.1 - 3)) % ℓ, Nat.mod_lt _ (by omega)⟩ = b := Subtype.ext hij.symm
      exact absurd (C.mem_verts.mpr ⟨_, this⟩) hb
    · have : C.f ⟨(r.1 + (i.1 - 3)) % ℓ, Nat.mod_lt _ (by omega)⟩ = a := Subtype.ext hij
      exact absurd (C.mem_verts.mpr ⟨_, this⟩) ha
    · exact absurd hij (Cr.f ⟨i.1 - 3, by omega⟩).2
    · have : C.f ⟨(r.1 + (i.1 - 3)) % ℓ, Nat.mod_lt _ (by omega)⟩ = b := Subtype.ext hij
      exact absurd (C.mem_verts.mpr ⟨_, this⟩) hb
    · have h := congrArg Fin.val (Cr.inj (Subtype.ext hij))
      dsimp at h; exact Fin.ext (by omega)
  have hgadj : ∀ t : Fin (ℓ + 2), G.Adj (g t.castSucc) (g t.succ) := by
    intro t
    dsimp only [g]
    simp only [Fin.val_castSucc, Fin.val_succ]
    by_cases ht0 : t.1 = 0
    · rw [dif_pos ht0, dif_neg (by omega), dif_pos (by omega)]; exact hza.symm
    · by_cases ht1 : t.1 = 1
      · rw [dif_neg ht0, dif_pos ht1, dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]; exact hzb
      · by_cases ht2 : t.1 = 2
        · rw [dif_neg ht0, dif_neg ht1, dif_pos ht2, dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
          convert hbc using 2
          have : (⟨t.1 + 1 - 3, by omega⟩ : Fin ℓ) = ⟨0, by omega⟩ := Fin.ext (by simp; omega)
          rw [this, hCr0]
        · rw [dif_neg ht0, dif_neg ht1, dif_neg ht2, dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
          have h := Cr.adj ⟨t.1 - 3, by omega⟩
          have hmod : (⟨(t.1 - 3 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩ : Fin ℓ) = ⟨t.1 + 1 - 3, by omega⟩ :=
            Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)
          rw [hmod] at h
          exact h
  let P : PathVec G (ℓ + 2) := ⟨g, hginj, hgadj⟩
  exact ⟨P.f 0, P.f (Fin.last (ℓ + 2)), PathVec.toWalkAux _ P.f P.adj,
    P.isHamiltonian_of_card_eq (by omega)⟩

private lemma oneTough_n9 (G : SimpleGraph V) [DecidableRel G.Adj]
    (h2 : IsTwoConnected G) (z a b : V) (hab : a ≠ b) (hza : G.Adj z a) (hzb : G.Adj z b)
    (hNab : G.neighborFinset z = {a, b})
    (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hn9 : Fintype.card V = 9)
    (htough : IsOneTough (G.induce {v : V | v ≠ z})) : IsTraceable G := by
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  set G' := G.induce {v : V | v ≠ z}
  have hcardV' : Fintype.card ({v : V | v ≠ z} : Set V) = 8 := by
    rw [Fintype.card_of_subtype (Finset.univ.erase z) (by simp),
      Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, hn9]
  haveI : Nonempty ({v : V | v ≠ z} : Set V) := Fintype.card_pos_iff.mp (by omega)
  have hmin2 : ∀ v : ({v : V | v ≠ z} : Set V), 2 ≤ G'.degree v := delZ_min_deg_two G h2 (by omega) z hrest
  have hdeg_ge3_other : ∀ v : ({v : V | v ≠ z} : Set V), v.1 ≠ a → v.1 ≠ b → 3 ≤ G'.degree v := by
    intro v hva hvb
    refine delZ_deg_ge_three_of_not_adj_z G z hrest ?_
    intro hzv
    have hmem : v.1 ∈ ({a, b} : Finset V) := hNab ▸ (G.mem_neighborFinset z v.1).mpr hzv
    rcases Finset.mem_insert.mp hmem with h | h
    · exact hva h
    · exact hvb (Finset.mem_singleton.mp h)
  by_cases hadj_ab : G.Adj a b
  · have hsigma3 : ∀ x y w : ({v : V | v ≠ z} : Set V), x ≠ y → x ≠ w → y ≠ w →
        ¬ G'.Adj x y → ¬ G'.Adj x w → ¬ G'.Adj y w →
        8 ≤ G'.degree x + G'.degree y + G'.degree w := by
      intro x y w hxy hxw hyw nxy nxw nyw
      have not_both : ∀ u v : ({v : V | v ≠ z} : Set V), u ≠ v → ¬ G'.Adj u v →
          ¬ ((u.1 = a ∨ u.1 = b) ∧ (v.1 = a ∨ v.1 = b)) := by
        rintro u v huv nuv ⟨h1 | h1, h2 | h2⟩
        · exact huv (Subtype.ext (h1.trans h2.symm))
        · exact nuv (show G.Adj u.1 v.1 by rw [h1, h2]; exact hadj_ab)
        · exact nuv (show G.Adj u.1 v.1 by rw [h1, h2]; exact hadj_ab.symm)
        · exact huv (Subtype.ext (h1.trans h2.symm))
      by_cases hxab : x.1 = a ∨ x.1 = b
      · have hyab : y.1 ≠ a ∧ y.1 ≠ b := by have := not_both x y hxy nxy; tauto
        have hwab : w.1 ≠ a ∧ w.1 ≠ b := by have := not_both x w hxw nxw; tauto
        have := hmin2 x; have := hdeg_ge3_other y hyab.1 hyab.2; have := hdeg_ge3_other w hwab.1 hwab.2
        omega
      · have hdx := hdeg_ge3_other x (fun h => hxab (Or.inl h)) (fun h => hxab (Or.inr h))
        by_cases hyab : y.1 = a ∨ y.1 = b
        · have hwab : w.1 ≠ a ∧ w.1 ≠ b := by have := not_both y w hyw nyw; tauto
          have := hmin2 y; have := hdeg_ge3_other w hwab.1 hwab.2; omega
        · have hdy := hdeg_ge3_other y (fun h => hyab (Or.inl h)) (fun h => hyab (Or.inr h))
          have hdw := hmin2 w; omega
    obtain ⟨ℓ, C₀, hmax⟩ := exists_max_cycleVec G' (exists_cycle_of_minDeg_ge2 G' hmin2)
    have hℓ_le : ℓ ≤ 8 := by
      have hc := Finset.card_le_card (Finset.subset_univ C₀.verts)
      rwa [C₀.card_verts, Finset.card_univ, hcardV'] at hc
    by_cases hℓ8 : ℓ = 8
    · exact isTraceable_of_hamCycle_delZ G h2.1 z (hcardV'.symm ▸ hℓ8 ▸ C₀)
    · have hℓ_lt : ℓ < Fintype.card ({v : V | v ≠ z} : Set V) := by omega
      have hsigma3_n : ∀ x y w : ({v : V | v ≠ z} : Set V), x ≠ y → x ≠ w → y ≠ w →
          ¬ G'.Adj x y → ¬ G'.Adj x w → ¬ G'.Adj y w →
          Fintype.card ({v : V | v ≠ z} : Set V) ≤ G'.degree x + G'.degree y + G'.degree w := by
        rw [hcardV']; exact hsigma3
      by_cases hex_other : ∃ v₀ : ({v : V | v ≠ z} : Set V), v₀ ∉ C₀.verts ∧ v₀.1 ≠ a ∧ v₀.1 ≠ b
      · obtain ⟨v₀, hv₀, hv₀a, hv₀b⟩ := hex_other
        have hdom_all : ∀ C : CycleVec G' ℓ, ∀ x ∉ C.verts, ∀ y ∉ C.verts, ¬ G'.Adj x y := fun C x hx y hy =>
          bmsv_theorem5 G' htough hsigma3_n C hmax x y hx hy
        obtain ⟨I, hI_indep, hI_card, hNI_card⟩ :=
          hoa_theorem1 G' htough hmax hdom_all hℓ_lt (by omega) hsigma3 ⟨C₀, v₀, hv₀, by
            have := hdeg_ge3_other v₀ hv₀a hv₀b; omega⟩
        have hIne : I.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨x₀, hx₀I⟩ := hIne
        have hN_ne : (Finset.univ.filter (fun w : ({v : V | v ≠ z} : Set V) => ∃ x ∈ I, G'.Adj x w)).Nonempty := by
          have hd : 0 < G'.degree x₀ := by have := hmin2 x₀; omega
          rw [← G'.card_neighborFinset_eq_degree] at hd
          obtain ⟨y, hy⟩ := Finset.card_pos.mp hd
          exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, x₀, hx₀I, (G'.mem_neighborFinset x₀ y).mp hy⟩⟩
        exact False.elim (not_exists_oneTough_indep_tight G' htough I hI_indep hN_ne (Or.inl (by omega)))
      · push Not at hex_other
        let a' : ({v : V | v ≠ z} : Set V) := ⟨a, hza.ne.symm⟩
        let b' : ({v : V | v ≠ z} : Set V) := ⟨b, hzb.ne.symm⟩
        have ha'b' : a' ≠ b' := fun h => hab (congrArg Subtype.val h)
        have hRsub : Finset.univ \ C₀.verts ⊆ {a', b'} := fun w hw => by
          by_cases hwa : w.1 = a
          · rw [show w = a' from Subtype.ext hwa]; exact Finset.mem_insert_self a' _
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Subtype.ext (hex_other w (Finset.mem_sdiff.mp hw).2 hwa)))
        by_cases haC : a' ∈ C₀.verts
        · have hbC : b' ∉ C₀.verts := by
            by_contra hbC'
            have heq : C₀.verts = Finset.univ := Finset.eq_univ_iff_forall.mpr fun w => by
              by_contra hw
              rcases Finset.mem_insert.mp (hRsub (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩)) with rfl | hb'
              · exact hw haC
              · exact hw (Finset.mem_singleton.mp hb' ▸ hbC')
            have hc := congrArg Finset.card heq; rw [C₀.card_verts, Finset.card_univ, hcardV'] at hc; omega
          have hℓ7 : ℓ = 7 := by
            have heq : Finset.univ \ C₀.verts = {b'} := Finset.Subset.antisymm
              (fun w hw => by
                rcases Finset.mem_insert.mp (hRsub hw) with rfl | hb'
                · exact absurd haC (Finset.mem_sdiff.mp hw).2
                · exact hb')
              (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b', hbC⟩))
            have hc := congrArg Finset.card heq
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcardV',
              C₀.card_verts, Finset.card_singleton] at hc
            omega
          exact isTraceable_of_cycle_delZ_R1 G z C₀ (by omega) hbC hzb haC hadj_ab.symm
        · by_cases hbC : b' ∈ C₀.verts
          · have hℓ7 : ℓ = 7 := by
              have heq : Finset.univ \ C₀.verts = {a'} := Finset.Subset.antisymm
                (fun w hw => by
                  rcases Finset.mem_insert.mp (hRsub hw) with rfl | hb'
                  · exact Finset.mem_singleton_self a'
                  · exact absurd hbC (Finset.mem_singleton.mp hb' ▸ (Finset.mem_sdiff.mp hw).2))
                (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a', haC⟩))
              have hc := congrArg Finset.card heq
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcardV',
                C₀.card_verts, Finset.card_singleton] at hc
              omega
            exact isTraceable_of_cycle_delZ_R1 G z C₀ (by omega) haC hza hbC hadj_ab
          · have hℓ6 : ℓ = 6 := by
              have heq : Finset.univ \ C₀.verts = {a', b'} := Finset.Subset.antisymm hRsub
                (fun w hw => by
                  rcases Finset.mem_insert.mp hw with rfl | hw'
                  · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, haC⟩
                  · rw [Finset.mem_singleton.mp hw']; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hbC⟩)
              have hc := congrArg Finset.card heq
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcardV',
                C₀.card_verts, Finset.card_pair ha'b'] at hc
              omega
            have hdegb : 2 ≤ (G'.neighborFinset b').card := by rw [G'.card_neighborFinset_eq_degree]; exact hmin2 b'
            obtain ⟨c, hc⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ((G'.mem_neighborFinset b' a').mpr hadj_ab.symm)]; omega :
              0 < ((G'.neighborFinset b').erase a').card)
            have hca' : c ≠ a' := (Finset.mem_erase.mp hc).1
            have hbc' : G.Adj b c.1 := (G'.mem_neighborFinset b' c).mp (Finset.mem_erase.mp hc).2
            have hcC : c ∈ C₀.verts := by
              by_contra hnc
              rcases Finset.mem_insert.mp (hRsub (Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hnc⟩)) with h | h
              · exact hca' h
              · have hcb' : c = b' := Finset.mem_singleton.mp h
                rw [hcb'] at hbc'; exact G.loopless.irrefl b hbc'
            exact isTraceable_of_cycle_delZ_R2_ab G z C₀ (by omega) ha'b' haC hbC hza hzb hcC hbc'
  · -- `¬ G.Adj a b`: `Gstar = G' + (a, b)`
    let Gstar : SimpleGraph ({v : V | v ≠ z} : Set V) :=
      { Adj := fun u v => G'.Adj u v ∨ (u.1 = a ∧ v.1 = b) ∨ (u.1 = b ∧ v.1 = a)
        symm := ⟨fun u v h => by
          rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl h.symm
          · exact Or.inr (Or.inr ⟨h2, h1⟩)
          · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
        loopless := ⟨fun u h => by
          rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact G'.loopless.irrefl u h
          · exact hab (h1.symm.trans h2)
          · exact hab (h2.symm.trans h1)⟩ }
    have htough_star : IsOneTough Gstar := fun S hS f hf => by
      obtain ⟨u, v, huv, hfne⟩ := htough S hS f hf
      exact ⟨u, v, Or.inl huv, hfne⟩
    have hmin_star : ∀ v : ({v : V | v ≠ z} : Set V), 3 ≤ Gstar.degree v := by
      intro v
      by_cases hva : v.1 = a
      · let b' : ({v : V | v ≠ z} : Set V) := ⟨b, hzb.ne.symm⟩
        have hsub : insert b' (G'.neighborFinset v) ⊆ Gstar.neighborFinset v := fun w hw => by
          rw [Gstar.mem_neighborFinset]
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact Or.inr (Or.inl ⟨hva, rfl⟩)
          · exact Or.inl ((G'.mem_neighborFinset v w).mp hw')
        have hb'_not : b' ∉ G'.neighborFinset v := fun h => by
          have hadj : G.Adj a b := hva ▸ ((G'.mem_neighborFinset v b').mp h)
          exact hadj_ab hadj
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hb'_not, G'.card_neighborFinset_eq_degree,
          Gstar.card_neighborFinset_eq_degree] at hc
        have := hmin2 v; omega
      · by_cases hvb : v.1 = b
        · let a' : ({v : V | v ≠ z} : Set V) := ⟨a, hza.ne.symm⟩
          have hsub : insert a' (G'.neighborFinset v) ⊆ Gstar.neighborFinset v := fun w hw => by
            rw [Gstar.mem_neighborFinset]
            rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr ⟨hvb, rfl⟩)
            · exact Or.inl ((G'.mem_neighborFinset v w).mp hw')
          have ha'_not : a' ∉ G'.neighborFinset v := fun h => by
            have hadj : G.Adj b a := hvb ▸ ((G'.mem_neighborFinset v a').mp h)
            exact hadj_ab hadj.symm
          have hc := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem ha'_not, G'.card_neighborFinset_eq_degree,
            Gstar.card_neighborFinset_eq_degree] at hc
          have := hmin2 v; omega
        · have hsub : G'.neighborFinset v ⊆ Gstar.neighborFinset v := fun w hw =>
            (Gstar.mem_neighborFinset v w).mpr (Or.inl ((G'.mem_neighborFinset v w).mp hw))
          have hc := Finset.card_le_card hsub
          rw [G'.card_neighborFinset_eq_degree, Gstar.card_neighborFinset_eq_degree] at hc
          have := hdeg_ge3_other v hva hvb; omega
    obtain ⟨ℓ, C₀, hmax⟩ := exists_max_cycleVec Gstar
      (exists_cycle_of_minDeg_ge2 Gstar (fun v => by have := hmin_star v; omega))
    have hℓ_le : ℓ ≤ 8 := by
      have hc := Finset.card_le_card (Finset.subset_univ C₀.verts)
      rwa [C₀.card_verts, Finset.card_univ, hcardV'] at hc
    by_cases hℓ8 : ℓ = 8
    · exact isTraceable_of_hamCycle_delZ_addEdge G h2.1 z a b hza hzb Gstar
        (fun u v huv => huv) (hcardV'.symm ▸ hℓ8 ▸ C₀)
    · have hℓ_lt : ℓ < Fintype.card ({v : V | v ≠ z} : Set V) := by omega
      have hsigma3 : ∀ x y w : ({v : V | v ≠ z} : Set V), x ≠ y → x ≠ w → y ≠ w →
          ¬ Gstar.Adj x y → ¬ Gstar.Adj x w → ¬ Gstar.Adj y w →
          9 ≤ Gstar.degree x + Gstar.degree y + Gstar.degree w := fun x y w _ _ _ _ _ _ => by
        have := hmin_star x; have := hmin_star y; have := hmin_star w; omega
      have hsigma3_n : ∀ x y w : ({v : V | v ≠ z} : Set V), x ≠ y → x ≠ w → y ≠ w →
          ¬ Gstar.Adj x y → ¬ Gstar.Adj x w → ¬ Gstar.Adj y w →
          Fintype.card ({v : V | v ≠ z} : Set V) ≤ Gstar.degree x + Gstar.degree y + Gstar.degree w :=
        fun x y w h1 h2' h3 h4 h5 h6 => by rw [hcardV']; have := hsigma3 x y w h1 h2' h3 h4 h5 h6; omega
      obtain ⟨v₀, hv₀⟩ : ∃ v₀ : ({v : V | v ≠ z} : Set V), v₀ ∉ C₀.verts := by
        by_contra hall; push Not at hall
        have hc := congrArg Finset.card (Finset.eq_univ_iff_forall.mpr hall)
        rw [C₀.card_verts, Finset.card_univ] at hc; omega
      have hdom_all : ∀ C : CycleVec Gstar ℓ, ∀ x ∉ C.verts, ∀ y ∉ C.verts, ¬ Gstar.Adj x y := fun C x hx y hy =>
        bmsv_theorem5 Gstar htough_star hsigma3_n C hmax x y hx hy
      obtain ⟨I, hI_indep, hI_card, hNI_card⟩ :=
        hoa_theorem1 Gstar htough_star hmax hdom_all hℓ_lt (by omega) hsigma3 ⟨C₀, v₀, hv₀, by
          have := hmin_star v₀; omega⟩
      have hIne : I.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x₀, hx₀I⟩ := hIne
      have hN_ne : (Finset.univ.filter (fun w : ({v : V | v ≠ z} : Set V) => ∃ x ∈ I, Gstar.Adj x w)).Nonempty := by
        have hd : 0 < Gstar.degree x₀ := by have := hmin_star x₀; omega
        rw [← Gstar.card_neighborFinset_eq_degree] at hd
        obtain ⟨y, hy⟩ := Finset.card_pos.mp hd
        exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, x₀, hx₀I, (Gstar.mem_neighborFinset x₀ y).mp hy⟩⟩
      exact False.elim (not_exists_oneTough_indep_tight Gstar htough_star I hI_indep hN_ne (Or.inl (by omega)))

/-- Universal 1-toughness refutation: if `S` (`|S| = k ≥ 1`) separates `k` pairwise-disjoint
nonempty closed sets `parts : Fin k → Finset W` and at least one extra vertex `w₀ ∉ S ∪ ⋃ parts`,
then `¬ IsOneTough H`. -/
private lemma not_oneTough_of_closed_parts {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (htough : IsOneTough H)
    (S : Finset W) (hSne : S.Nonempty)
    (parts : Fin S.card → Finset W)
    (hne : ∀ i, (parts i).Nonempty)
    (hdisjS : ∀ i, Disjoint S (parts i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (parts i) (parts j))
    (hclosed : ∀ i, ∀ v ∈ parts i, ∀ w, H.Adj v w → w ∈ S ∨ w ∈ parts i)
    (hex : ∃ w₀ : W, w₀ ∉ S ∧ ∀ i, w₀ ∉ parts i) : False := by
  let f : {w : W // w ∉ S} → Fin (S.card + 1) := fun w =>
    if h : ∃ i, w.1 ∈ parts i then (Classical.choose h).castSucc else Fin.last S.card
  have hf_part : ∀ (w : {w : W // w ∉ S}) (i : Fin S.card), w.1 ∈ parts i → f w = i.castSucc := by
    intro w i hw
    have hex_i : ∃ j, w.1 ∈ parts j := ⟨i, hw⟩
    dsimp only [f]; rw [dif_pos hex_i]
    have hch := Classical.choose_spec hex_i
    have heq : Classical.choose hex_i = i := by
      by_contra hne_ij
      exact Finset.disjoint_left.mp (hdisj _ _ hne_ij) hch hw
    rw [heq]
  have hf_surj : Function.Surjective f := fun k => by
    by_cases hk : k.1 < S.card
    · let i : Fin S.card := ⟨k.1, hk⟩
      obtain ⟨v, hv⟩ := hne i
      have hvS : v ∉ S := fun h => Finset.disjoint_left.mp (hdisjS i) h hv
      refine ⟨⟨v, hvS⟩, ?_⟩
      rw [hf_part ⟨v, hvS⟩ i hv]
      exact Fin.ext rfl
    · obtain ⟨w₀, hw₀S, hw₀p⟩ := hex
      refine ⟨⟨w₀, hw₀S⟩, ?_⟩
      have hno : ¬ ∃ i, w₀ ∈ parts i := fun ⟨i, hi⟩ => hw₀p i hi
      dsimp only [f]; rw [dif_neg hno]
      exact Fin.ext (by simp [Fin.last]; omega)
  obtain ⟨u, v, huv, hne_f⟩ := htough S hSne f hf_surj
  by_cases hu : ∃ i, u.1 ∈ parts i
  · obtain ⟨i, hui⟩ := hu
    have hvi : v.1 ∈ parts i := by
      rcases hclosed i u.1 hui v.1 huv with hvS | hvp
      · exact absurd hvS v.2
      · exact hvp
    rw [hf_part u i hui, hf_part v i hvi] at hne_f
    exact hne_f rfl
  · by_cases hv : ∃ j, v.1 ∈ parts j
    · obtain ⟨j, hvj⟩ := hv
      have huj : u.1 ∈ parts j := by
        rcases hclosed j v.1 hvj u.1 huv.symm with huS | hup
        · exact absurd huS u.2
        · exact hup
      exact absurd ⟨j, huj⟩ hu
    · dsimp only [f] at hne_f
      rw [dif_neg hu, dif_neg hv] at hne_f
      exact hne_f rfl

private def pathVecOfIsPath' {W : Type*} {H : SimpleGraph W} {u v : W}
    (p : H.Walk u v) (hp : p.IsPath) : PathVec H p.length where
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

private lemma reachIn_to_pathVec {W : Type*} {H : SimpleGraph W} {S : Finset W}
    {u v : W} (hr : ReachIn H S u v) :
    ∃ (p : ℕ) (P : PathVec H p), P.f 0 = u ∧ P.f (Fin.last p) = v ∧ ∀ t, P.f t ∈ S := by
  obtain ⟨w, hw⟩ := hr
  let q := w.toPath
  refine ⟨q.1.length, pathVecOfIsPath' q.1 q.2, SimpleGraph.Walk.getVert_zero q.1,
    SimpleGraph.Walk.getVert_length q.1, fun t =>
      hw _ (SimpleGraph.Walk.support_toPath_subset_support w (SimpleGraph.Walk.getVert_mem_support q.1 t.1))⟩

private lemma oneTough_longest_le_5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (h2 : IsTwoConnected G) (z a b : V) (hNab : G.neighborFinset z = {a, b})
    (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hn10 : 10 ≤ Fintype.card V)
    (htough : IsOneTough (G.induce {v : V | v ≠ z}))
    {ℓ : ℕ} (C : CycleVec (G.induce {v : V | v ≠ z}) ℓ)
    (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec (G.induce {v : V | v ≠ z}) ℓ'))
    (hℓ5 : ℓ ≤ 5) : False := by
  set G' := G.induce {v : V | v ≠ z}
  have hcardV' : 9 ≤ Fintype.card ({v : V | v ≠ z} : Set V) := by
    rw [Fintype.card_of_subtype (Finset.univ.erase z) (by simp),
      Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]; omega
  have hmin2 := delZ_min_deg_two G h2 (by omega) z hrest
  have h2' := isTwoConnected_of_isOneTough G' htough (by omega) hmin2
  let R := Finset.univ \ C.verts
  have hR4 : 4 ≤ R.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, C.card_verts]
    omega
  by_cases hedge : ∃ x ∈ R, ∃ y ∈ R, G'.Adj x y
  · obtain ⟨x, hxR, y, hyR, hxy⟩ := hedge
    let K := R.filter (fun w => ReachIn G' R x w)
    have hxK : x ∈ K := Finset.mem_filter.mpr ⟨hxR, rIn_refl G' R hxR⟩
    have hyK : y ∈ K := Finset.mem_filter.mpr ⟨hyR, rIn_step G' R hxR hyR hxy⟩
    have hK2 : 2 ≤ K.card := by
      have hsub : ({x, y} : Finset _) ⊆ K := fun w hw => by
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact hxK
        · rw [Finset.mem_singleton.mp hw']; exact hyK
      exact (Finset.card_pair hxy.ne).symm.trans_le (Finset.card_le_card hsub)
    let A := K.filter (fun w => ∃ c ∈ C.verts, G'.Adj w c)
    have hA2 : 2 ≤ A.card := twoConn_attach_card_ge_two h2' C hxR hK2
    obtain ⟨u, huA⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    obtain ⟨c1, hc1C, huc1⟩ := (Finset.mem_filter.mp huA).2
    have hnot_all_c1 : ∃ v ∈ A, ∃ c2 ∈ C.verts, c2 ≠ c1 ∧ G'.Adj v c2 := by
      by_contra hall; push Not at hall
      have hC_ne : (C.verts.erase c1).Nonempty := Finset.card_pos.mp (by
        have := C.hm
        rw [Finset.card_erase_of_mem hc1C, C.card_verts]; omega)
      obtain ⟨c0, hc0⟩ := hC_ne
      have hc0C : c0 ∈ C.verts := (Finset.mem_erase.mp hc0).2
      have hc01 : c0 ≠ c1 := (Finset.mem_erase.mp hc0).1
      have hconn_c1 := (h2'.2 c1).2 x
        (Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hxR).2 (h ▸ hc1C), Finset.mem_univ x⟩)
        c0 (Finset.mem_erase.mpr ⟨hc01, Finset.mem_univ c0⟩)
      obtain ⟨p, hp⟩ := hconn_c1
      have hstay : ∀ {w1 w2 : ({v : V | v ≠ z} : Set V)} (q : G'.Walk w1 w2),
          w1 ∈ K → (∀ t ∈ q.support, t ≠ c1) → w2 ∈ K := by
        intro w1 w2 q; induction q with
        | nil => intro hw1 _; exact hw1
        | @cons a1 a2 _ hadj rest ih =>
          intro ha1 hne
          have ha2_ne : a2 ≠ c1 := hne a2 (List.mem_cons_of_mem _ (Walk.start_mem_support rest))
          have ha2R : a2 ∈ R := by
            by_contra ha2C
            have ha2inC : a2 ∈ C.verts := by
              by_contra hnot; exact ha2C (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
            have ha1A : a1 ∈ A := Finset.mem_filter.mpr ⟨ha1, a2, ha2inC, hadj⟩
            exact hall a1 ha1A a2 ha2inC ha2_ne hadj
          have ha2K : a2 ∈ K := Finset.mem_filter.mpr ⟨ha2R,
            rIn_trans G' R (Finset.mem_filter.mp ha1).2 (rIn_step G' R (Finset.mem_filter.mp ha1).1 ha2R hadj)⟩
          exact ih ha2K (fun t ht => hne t (List.mem_cons_of_mem _ ht))
      have hc0K : c0 ∈ K := hstay p hxK (fun t ht => (Finset.mem_erase.mp (hp t ht)).1)
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hc0K).1).2 hc0C
    obtain ⟨v', hv'A, c2, hc2C, hc21, hv'c2⟩ := hnot_all_c1
    have hpair : ∃ u1 ∈ A, ∃ v1 ∈ A, u1 ≠ v1 ∧
        ∃ d1 ∈ C.verts, ∃ d2 ∈ C.verts, d1 ≠ d2 ∧ G'.Adj u1 d1 ∧ G'.Adj v1 d2 := by
      by_cases huv' : u = v'
      · obtain ⟨w, hwE⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem huA]; omega : 0 < (A.erase u).card)
        have hwu : w ≠ u := (Finset.mem_erase.mp hwE).1
        have hwA : w ∈ A := (Finset.mem_erase.mp hwE).2
        obtain ⟨c3, hc3C, hwc3⟩ := (Finset.mem_filter.mp hwA).2
        by_cases hc31 : c3 = c1
        · exact ⟨v', hv'A, w, hwA, huv' ▸ hwu.symm, c2, hc2C, c3, hc3C, fun h => hc21 (hc31 ▸ h), hv'c2, hwc3⟩
        · exact ⟨u, huA, w, hwA, hwu.symm, c1, hc1C, c3, hc3C, fun h => hc31 h.symm, huc1, hwc3⟩
      · exact ⟨u, huA, v', hv'A, huv', c1, hc1C, c2, hc2C, hc21.symm, huc1, hv'c2⟩
    obtain ⟨u1, hu1A, v1, hv1A, hu1v1, d1, hd1C, d2, hd2C, hd12, hu1d1, hv1d2⟩ := hpair
    have hr_uv : ReachIn G' R u1 v1 :=
      rIn_trans G' R (rIn_symm G' R (Finset.mem_filter.mp (Finset.mem_filter.mp hu1A).1).2)
        (Finset.mem_filter.mp (Finset.mem_filter.mp hv1A).1).2
    obtain ⟨p, P, hP0, hPlast, hPR⟩ := reachIn_to_pathVec hr_uv
    have hp1 : 1 ≤ p := by
      by_contra hp0
      have hpz : p = 0 := by omega
      subst hpz; exact hu1v1 (hP0.symm.trans (by simpa [Fin.last] using hPlast))
    obtain ⟨i1, rfl⟩ := (CycleVec.mem_verts C).mp hd1C
    obtain ⟨i2, rfl⟩ := (CycleVec.mem_verts C).mp hd2C
    have hij : i1 ≠ i2 := fun h => hd12 (congrArg C.f h)
    have hdist := longest_cycle_path_dist_ge C hmax P (fun t => (Finset.mem_sdiff.mp (hPR t)).2)
      i1 i2 hij (hP0.symm ▸ hu1d1) (hPlast.symm ▸ hv1d2)
    have h2m := two_mul_cycDist_le i1.2 i2.2
    omega
  · push Not at hedge
    have hex_other : ∃ x ∈ R, x.1 ≠ a ∧ x.1 ≠ b := by
      by_contra hall; push Not at hall
      have hsub : R.image Subtype.val ⊆ {a, b} := fun w hw => by
        obtain ⟨x, hxR, rfl⟩ := Finset.mem_image.mp hw
        by_cases hxa : x.1 = a
        · rw [hxa]; exact Finset.mem_insert_self a _
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (hall x hxR hxa))
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective R Subtype.val_injective] at hc
      have hpair := Finset.card_insert_le a {b}
      rw [Finset.card_singleton] at hpair
      omega
    obtain ⟨x, hxR, hxa, hxb⟩ := hex_other
    have hdx : 3 ≤ G'.degree x := by
      refine delZ_deg_ge_three_of_not_adj_z G z hrest ?_
      intro hzx
      have hmem : x.1 ∈ ({a, b} : Finset V) := hNab ▸ (G.mem_neighborFinset z x.1).mpr hzx
      rcases Finset.mem_insert.mp hmem with h | h
      · exact hxa h
      · exact hxb (Finset.mem_singleton.mp h)
    let I : Finset (Fin ℓ) := Finset.univ.filter (fun i => G'.Adj x (C.f i))
    have hI_card : 3 ≤ I.card := by
      have himg : I.image C.f = G'.neighborFinset x := by
        ext w; simp only [I, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          G'.mem_neighborFinset]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hxw
          by_cases hwC : w ∈ C.verts
          · obtain ⟨i, hi⟩ := (CycleVec.mem_verts C).mp hwC; exact ⟨i, hi.symm ▸ hxw, hi⟩
          · exfalso; exact hedge x hxR w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwC⟩) hxw
      rw [← Finset.card_image_of_injective I C.inj, himg, G'.card_neighborFinset_eq_degree]
      exact hdx
    let J := I.image nextIdx
    have hdisj : Disjoint I J := Finset.disjoint_left.mpr fun i hiI hiJ => by
      obtain ⟨j, hjI, hij⟩ := Finset.mem_image.mp hiJ
      have hne_ji : j ≠ i := fun h => by
        subst h
        have := congrArg Fin.val hij
        dsimp [nextIdx] at this
        have hℓ := C.hm
        by_cases hjL : j.1 + 1 < ℓ
        · rw [Nat.mod_eq_of_lt hjL] at this; omega
        · rw [show j.1 + 1 = ℓ by omega, Nat.mod_self] at this; omega
      have hdist := longest_cycle_same_out_dist_ge2 C hmax (Finset.mem_sdiff.mp hxR).2
        hne_ji (Finset.mem_filter.mp hjI).2 (Finset.mem_filter.mp hiI).2
      have hij_val : i.1 = (j.1 + 1) % ℓ := congrArg Fin.val hij.symm
      have hℓ := C.hm
      have hd1 : cycDistU ℓ j.1 i.1 = 1 := by
        dsimp [cycDistU]
        rw [hij_val]
        by_cases hjL : j.1 + 1 < ℓ
        · rw [Nat.mod_eq_of_lt hjL]
          rw [show j.1 + ℓ - (j.1 + 1) = ℓ - 1 by omega, Nat.mod_eq_of_lt (by omega),
            show j.1 + 1 + ℓ - j.1 = ℓ + 1 by omega, show (ℓ + 1) % ℓ = 1 by
              rw [show ℓ + 1 = 1 + ℓ by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]
          omega
        · have hj_eq : j.1 = ℓ - 1 := by omega
          rw [hj_eq, show ℓ - 1 + 1 = ℓ by omega, Nat.mod_self]
          rw [show ℓ - 1 + ℓ - 0 = 2 * ℓ - 1 by omega,
            show 2 * ℓ - 1 = (ℓ - 1) + ℓ by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
            show 0 + ℓ - (ℓ - 1) = 1 by omega, Nat.mod_eq_of_lt (by omega)]
          omega
      omega
    have hJ_card : J.card = I.card := Finset.card_image_of_injective I (by
      intro a b hab
      have := congrArg Fin.val hab; dsimp [nextIdx] at this
      have hℓ := C.hm
      by_cases ha : a.1 + 1 < ℓ <;> by_cases hb : b.1 + 1 < ℓ
      · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this; exact Fin.ext (by omega)
      · rw [Nat.mod_eq_of_lt ha, show b.1 + 1 = ℓ by omega, Nat.mod_self] at this; omega
      · rw [show a.1 + 1 = ℓ by omega, Nat.mod_self, Nat.mod_eq_of_lt hb] at this; omega
      · exact Fin.ext (by omega))
    have hunion : (I ∪ J).card ≤ Fintype.card (Fin ℓ) := by
      rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_union_of_disjoint hdisj, hJ_card, Fintype.card_fin] at hunion
    omega

private lemma cycDist_lt_3_arc1_of_dist3 {ℓ : ℕ} (hℓ67 : ℓ = 6 ∨ ℓ = 7)
    (i1 i2 : Fin ℓ) (hdist : cycDistU ℓ i1.1 i2.1 = 3) :
    (i2.1 + ℓ - i1.1) % ℓ = 3 ∨ (ℓ = 7 ∧ (i2.1 + ℓ - i1.1) % ℓ = 4) := by
  dsimp [cycDistU] at hdist
  have hsum : (i1.1 + ℓ - i2.1) % ℓ + (i2.1 + ℓ - i1.1) % ℓ = ℓ := by
    by_cases heq : i1.1 = i2.1
    · have heqi : i1 = i2 := Fin.ext heq
      subst heqi; rw [show i1.1 + ℓ - i1.1 = ℓ by omega, Nat.mod_self] at hdist; omega
    · by_cases hle : i2.1 ≤ i1.1
      · rw [show i1.1 + ℓ - i2.1 = (i1.1 - i2.1) + ℓ by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega), show i2.1 + ℓ - i1.1 = ℓ - (i1.1 - i2.1) by omega,
          Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega), show i2.1 + ℓ - i1.1 = (i2.1 - i1.1) + ℓ by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  rcases hℓ67 with rfl | rfl <;> omega

/-- Core cycle-6/7 cross-path splice when `C.f 0` and `C.f 3` are bridged by `P` (`1 ≤ p`)
and `C.f j1` (`j1 ∈ {1, 2}`) and `C.f j2` (`3 < j2 < ℓ`) are bridged by `Q` (`1 ≤ q`). -/
private lemma cycle67_no_cross_path_norm {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) {ℓ : ℕ} (hℓ67 : ℓ = 6 ∨ ℓ = 7)
    (C : CycleVec H ℓ) (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    {p : ℕ} (hp1 : 1 ≤ p) (P : PathVec H p) (hPR : ∀ t, P.f t ∉ C.verts)
    (hP0 : H.Adj (P.f 0) (C.f ⟨0, by rcases hℓ67 with rfl | rfl <;> omega⟩))
    (hPlast : H.Adj (P.f (Fin.last p)) (C.f ⟨3, by rcases hℓ67 with rfl | rfl <;> omega⟩))
    {q : ℕ} (hq1 : 1 ≤ q) (Q : PathVec H q)
    (hQ_int : ∀ t : Fin (q + 1), t.1 ≠ 0 → t.1 ≠ q → Q.f t ∉ C.verts ∧ ∀ s, Q.f t ≠ P.f s)
    (j1 j2 : Fin ℓ) (hQ0 : Q.f 0 = C.f j1) (hQlast : Q.f (Fin.last q) = C.f j2)
    (hj1 : j1.1 = 1 ∨ j1.1 = 2) (hj2 : 4 ≤ j2.1) : False := by
  have hℓ_pos : 0 < ℓ := by rcases hℓ67 with rfl | rfl <;> omega
  have hℓ_lt8 : ℓ ≤ 7 := by rcases hℓ67 with rfl | rfl <;> omega
  have hj2_lt : j2.1 < ℓ := j2.2
  have hj1_cases : j1.1 = 1 ∨ j1.1 = 2 := hj1
  have hj1_le2 : j1.1 ≤ 2 := by rcases hj1_cases with h | h <;> omega
  have hj1_ge1 : 1 ≤ j1.1 := by rcases hj1_cases with h | h <;> omega
  let Cn : ℕ → W := fun k => C.f ⟨k % ℓ, Nat.mod_lt _ hℓ_pos⟩
  let Pn : ℕ → W := fun k => if h : k ≤ p then P.f ⟨k, Nat.lt_succ_of_le h⟩ else P.f 0
  let Qn : ℕ → W := fun k => if h : k ≤ q then Q.f ⟨k, Nat.lt_succ_of_le h⟩ else Q.f 0
  have hCn_eq : ∀ k (hk : k < ℓ), Cn k = C.f ⟨k, hk⟩ := fun k hk => by
    dsimp [Cn]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt hk)
  have hPn_eq : ∀ k (hk : k ≤ p), Pn k = P.f ⟨k, Nat.lt_succ_of_le hk⟩ := fun k hk => by
    dsimp [Pn]; exact dif_pos hk
  have hQn_eq : ∀ k (hk : k ≤ q), Qn k = Q.f ⟨k, Nat.lt_succ_of_le hk⟩ := fun k hk => by
    dsimp [Qn]; exact dif_pos hk
  have hCadj : ∀ k : ℕ, k + 1 < ℓ → H.Adj (Cn k) (Cn (k + 1)) := fun k hk => by
    rw [hCn_eq k (by omega), hCn_eq (k + 1) hk]
    have := C.adj ⟨k, by omega⟩
    rwa [show (⟨(k + 1) % ℓ, _⟩ : Fin ℓ) = ⟨k + 1, hk⟩ from Fin.ext (Nat.mod_eq_of_lt hk)] at this
  have hL_A : ℓ + 1 ≤ p + q + ℓ + 5 - j1.1 - j2.1 ∨ ℓ + 1 ≤ p + q + j1.1 + j2.1 - 1 := by omega
  rcases hL_A with hA | hB
  · let m : ℕ := p + q + ℓ + 5 - j1.1 - j2.1
    have hm_gt : ℓ < m := by omega
    have hm3 : 3 ≤ m := by omega
    let gn : ℕ → W := fun t =>
      if t = 0 then Cn 0
      else if t ≤ p + 1 then Pn (t - 1)
      else if t ≤ p + 5 - j1.1 then Cn (p + 5 - t)
      else if t ≤ p + q + 4 - j1.1 then Qn (t - (p + 5 - j1.1))
      else Cn (j2.1 + (t - (p + q + 5 - j1.1)))
    have hgn_inj : ∀ a b : Fin m, gn a.1 = gn b.1 → a = b := by
      intro a b hab
      have hPQ_disj : ∀ s : Fin (q + 1), s.1 ≠ 0 → s.1 ≠ q → ∀ u : Fin (p + 1), Q.f s ≠ P.f u :=
        fun s hs0 hsq u => (hQ_int s hs0 hsq).2 u
      have hQ_notC : ∀ t : Fin (q + 1), t.1 ≠ 0 → t.1 ≠ q → Q.f t ∉ C.verts :=
        fun t ht0 htq => (hQ_int t ht0 htq).1
      have hmem_C : ∀ t : ℕ, t < m → (t = 0 ∨ (p + 1 < t ∧ t ≤ p + 5 - j1.1) ∨
          p + q + 4 - j1.1 < t) → gn t ∈ C.verts := by
        intro t ht hbr; dsimp only [gn]
        rcases hbr with h0 | ⟨h1, h2⟩ | h3
        · rw [if_pos h0]; exact C.mem_verts.mpr ⟨_, rfl⟩
        · rw [if_neg (by omega), if_neg (by omega), if_pos h2]; exact C.mem_verts.mpr ⟨_, rfl⟩
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          exact C.mem_verts.mpr ⟨_, rfl⟩
      have hmem_P : ∀ t : ℕ, (0 < t ∧ t ≤ p + 1) → ∃ u, gn t = P.f u := by
        intro t ⟨h1, h2⟩; dsimp only [gn]; rw [if_neg (by omega), if_pos h2, hPn_eq _ (by omega)]; exact ⟨_, rfl⟩
      have hmem_Q : ∀ t : ℕ, (p + 5 - j1.1 < t ∧ t ≤ p + q + 4 - j1.1) →
          ∃ s : Fin (q + 1), s.1 ≠ 0 ∧ s.1 ≠ q ∧ gn t = Q.f s := by
        intro t ⟨h1, h2⟩; dsimp only [gn]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h2, hQn_eq _ (by omega)]
        exact ⟨⟨t - (p + 5 - j1.1), by omega⟩, by simp; omega, by simp; omega, rfl⟩
      by_cases ha0 : a.1 = 0 <;> by_cases hb0 : b.1 = 0
      · exact Fin.ext (ha0.trans hb0.symm)
      · exfalso
        by_cases hbP : b.1 ≤ p + 1
        · obtain ⟨u, hu⟩ := hmem_P b.1 ⟨by omega, hbP⟩
          have haC := hmem_C a.1 a.2 (Or.inl ha0); rw [hab, hu] at haC; exact hPR u haC
        · by_cases hbC1 : b.1 ≤ p + 5 - j1.1
          · dsimp only [gn] at hab; rw [if_pos ha0, if_neg hb0, if_neg hbP, if_pos hbC1,
              hCn_eq 0 (by omega), hCn_eq _ (by omega)] at hab
            have := congrArg Fin.val (C.inj hab); dsimp at this; omega
          · by_cases hbQ : b.1 ≤ p + q + 4 - j1.1
            · obtain ⟨s, hs0, hsq, hs⟩ := hmem_Q b.1 ⟨by omega, hbQ⟩
              have haC := hmem_C a.1 a.2 (Or.inl ha0); rw [hab, hs] at haC; exact hQ_notC s hs0 hsq haC
            · dsimp only [gn] at hab; rw [if_pos ha0, if_neg hb0, if_neg hbP, if_neg hbC1, if_neg hbQ,
                hCn_eq 0 (by omega), hCn_eq _ (by omega)] at hab
              have := congrArg Fin.val (C.inj hab); dsimp at this; omega
      · exfalso
        by_cases haP : a.1 ≤ p + 1
        · obtain ⟨u, hu⟩ := hmem_P a.1 ⟨by omega, haP⟩
          have hbC := hmem_C b.1 b.2 (Or.inl hb0); rw [← hab, hu] at hbC; exact hPR u hbC
        · by_cases haC1 : a.1 ≤ p + 5 - j1.1
          · dsimp only [gn] at hab; rw [if_neg ha0, if_neg haP, if_pos haC1, if_pos hb0,
              hCn_eq 0 (by omega), hCn_eq _ (by omega)] at hab
            have := congrArg Fin.val (C.inj hab); dsimp at this; omega
          · by_cases haQ : a.1 ≤ p + q + 4 - j1.1
            · obtain ⟨s, hs0, hsq, hs⟩ := hmem_Q a.1 ⟨by omega, haQ⟩
              have hbC := hmem_C b.1 b.2 (Or.inl hb0); rw [← hab, hs] at hbC; exact hQ_notC s hs0 hsq hbC
            · dsimp only [gn] at hab; rw [if_neg ha0, if_neg haP, if_neg haC1, if_neg haQ, if_pos hb0,
                hCn_eq 0 (by omega), hCn_eq _ (by omega)] at hab
              have := congrArg Fin.val (C.inj hab); dsimp at this; omega
      · by_cases haP : a.1 ≤ p + 1 <;> by_cases hbP : b.1 ≤ p + 1
        · dsimp only [gn] at hab; rw [if_neg ha0, if_pos haP, if_neg hb0, if_pos hbP,
            hPn_eq _ (by omega), hPn_eq _ (by omega)] at hab
          have := congrArg Fin.val (P.inj hab); dsimp at this; exact Fin.ext (by omega)
        · exfalso
          obtain ⟨u, hu⟩ := hmem_P a.1 ⟨by omega, haP⟩
          by_cases hbC1 : b.1 ≤ p + 5 - j1.1
          · have hbC := hmem_C b.1 b.2 (Or.inr (Or.inl ⟨by omega, hbC1⟩))
            rw [← hab, hu] at hbC; exact hPR u hbC
          · by_cases hbQ : b.1 ≤ p + q + 4 - j1.1
            · obtain ⟨s, hs0, hsq, hs⟩ := hmem_Q b.1 ⟨by omega, hbQ⟩
              rw [hu, hs] at hab; exact hPQ_disj s hs0 hsq u hab.symm
            · have hbC := hmem_C b.1 b.2 (Or.inr (Or.inr (by omega)))
              rw [← hab, hu] at hbC; exact hPR u hbC
        · exfalso
          obtain ⟨u, hu⟩ := hmem_P b.1 ⟨by omega, hbP⟩
          by_cases haC1 : a.1 ≤ p + 5 - j1.1
          · have haC := hmem_C a.1 a.2 (Or.inr (Or.inl ⟨by omega, haC1⟩))
            rw [hab, hu] at haC; exact hPR u haC
          · by_cases haQ : a.1 ≤ p + q + 4 - j1.1
            · obtain ⟨s, hs0, hsq, hs⟩ := hmem_Q a.1 ⟨by omega, haQ⟩
              rw [hu, hs] at hab; exact hPQ_disj s hs0 hsq u hab
            · have haC := hmem_C a.1 a.2 (Or.inr (Or.inr (by omega)))
              rw [hab, hu] at haC; exact hPR u haC
        · by_cases haC1 : a.1 ≤ p + 5 - j1.1 <;> by_cases hbC1 : b.1 ≤ p + 5 - j1.1
          · dsimp only [gn] at hab; rw [if_neg ha0, if_neg haP, if_pos haC1, if_neg hb0, if_neg hbP, if_pos hbC1,
              hCn_eq _ (by omega), hCn_eq _ (by omega)] at hab
            have := congrArg Fin.val (C.inj hab); dsimp at this; exact Fin.ext (by omega)
          · exfalso
            by_cases hbQ : b.1 ≤ p + q + 4 - j1.1
            · obtain ⟨s, hs0, hsq, hs⟩ := hmem_Q b.1 ⟨by omega, hbQ⟩
              have haC := hmem_C a.1 a.2 (Or.inr (Or.inl ⟨by omega, haC1⟩))
              rw [hab, hs] at haC; exact hQ_notC s hs0 hsq haC
            · dsimp only [gn] at hab
              rw [if_neg ha0, if_neg haP, if_pos haC1, if_neg hb0, if_neg hbP, if_neg hbC1, if_neg hbQ,
                hCn_eq _ (by omega), hCn_eq _ (by omega)] at hab
              have := congrArg Fin.val (C.inj hab); dsimp at this; omega
          · exfalso
            by_cases haQ : a.1 ≤ p + q + 4 - j1.1
            · obtain ⟨s, hs0, hsq, hs⟩ := hmem_Q a.1 ⟨by omega, haQ⟩
              have hbC := hmem_C b.1 b.2 (Or.inr (Or.inl ⟨by omega, hbC1⟩))
              rw [← hab, hs] at hbC; exact hQ_notC s hs0 hsq hbC
            · dsimp only [gn] at hab
              rw [if_neg ha0, if_neg haP, if_neg haC1, if_neg haQ, if_neg hb0, if_neg hbP, if_pos hbC1,
                hCn_eq _ (by omega), hCn_eq _ (by omega)] at hab
              have := congrArg Fin.val (C.inj hab); dsimp at this; omega
          · by_cases haQ : a.1 ≤ p + q + 4 - j1.1 <;> by_cases hbQ : b.1 ≤ p + q + 4 - j1.1
            · dsimp only [gn] at hab
              rw [if_neg ha0, if_neg haP, if_neg haC1, if_pos haQ, if_neg hb0, if_neg hbP, if_neg hbC1, if_pos hbQ,
                hQn_eq _ (by omega), hQn_eq _ (by omega)] at hab
              have := congrArg Fin.val (Q.inj hab); dsimp at this; exact Fin.ext (by omega)
            · exfalso
              obtain ⟨s, hs0, hsq, hs⟩ := hmem_Q a.1 ⟨by omega, haQ⟩
              have hbC := hmem_C b.1 b.2 (Or.inr (Or.inr (by omega)))
              rw [← hab, hs] at hbC; exact hQ_notC s hs0 hsq hbC
            · exfalso
              obtain ⟨s, hs0, hsq, hs⟩ := hmem_Q b.1 ⟨by omega, hbQ⟩
              have haC := hmem_C a.1 a.2 (Or.inr (Or.inr (by omega)))
              rw [hab, hs] at haC; exact hQ_notC s hs0 hsq haC
            · dsimp only [gn] at hab
              rw [if_neg ha0, if_neg haP, if_neg haC1, if_neg haQ, if_neg hb0, if_neg hbP, if_neg hbC1, if_neg hbQ,
                hCn_eq _ (by omega), hCn_eq _ (by omega)] at hab
              have := congrArg Fin.val (C.inj hab); dsimp at this; exact Fin.ext (by omega)
    have hgn_adj : ∀ t : Fin m, H.Adj (gn t.1) (gn ((t.1 + 1) % m)) := by
      intro t
      by_cases ht0 : t.1 = 0
      · have ht1 : (t.1 + 1) % m = 1 := by rw [ht0]; exact Nat.mod_eq_of_lt (by omega)
        rw [ht1]; dsimp only [gn]
        rw [if_pos ht0, if_neg (by omega), if_pos (by omega), hCn_eq 0 (by omega), hPn_eq 0 (by omega)]
        exact hP0.symm
      · by_cases htp : t.1 < p + 1
        · have ht1 : (t.1 + 1) % m = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
          rw [ht1]; dsimp only [gn]
          rw [if_neg ht0, if_pos (by omega), if_neg (by omega), if_pos (by omega),
            hPn_eq _ (by omega), hPn_eq _ (by omega)]
          have := P.adj ⟨t.1 - 1, by omega⟩
          rwa [show (⟨t.1 - 1, by omega⟩ : Fin p).castSucc = ⟨t.1 - 1, by omega⟩ from rfl,
            show (⟨t.1 - 1, by omega⟩ : Fin p).succ = ⟨t.1 + 1 - 1, by omega⟩ from
              Fin.ext (by simp; omega)] at this
        · by_cases htp1 : t.1 = p + 1
          · have ht1 : (t.1 + 1) % m = p + 2 := by rw [htp1]; exact Nat.mod_eq_of_lt (by omega)
            rw [ht1]; dsimp only [gn]
            rw [if_neg ht0, if_pos (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
              hPn_eq _ (by omega), hCn_eq _ (by omega)]
            have hleft : P.f ⟨t.1 - 1, by omega⟩ = P.f (Fin.last p) :=
              congrArg P.f (Fin.ext (by simp [Fin.last]; omega))
            have hright : C.f ⟨p + 5 - (p + 2), by omega⟩ = C.f ⟨3, by omega⟩ :=
              congrArg C.f (Fin.ext (by dsimp; omega))
            rw [hleft, hright]; exact hPlast
          · by_cases htC1 : t.1 < p + 5 - j1.1
            · have ht1 : (t.1 + 1) % m = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
              rw [ht1]; dsimp only [gn]
              rw [if_neg ht0, if_neg (by omega), if_pos (by omega),
                if_neg (by omega), if_neg (by omega), if_pos (by omega)]
              have := hCadj (p + 5 - (t.1 + 1)) (by omega)
              rw [show p + 5 - (t.1 + 1) + 1 = p + 5 - t.1 by omega] at this
              exact this.symm
            · by_cases htC1e : t.1 = p + 5 - j1.1
              · have ht1 : (t.1 + 1) % m = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
                rw [ht1]; dsimp only [gn]
                rw [if_neg ht0, if_neg (by omega), if_pos (by omega),
                  if_neg (by omega), if_neg (by omega), if_neg (by omega), hCn_eq _ (by omega)]
                have hleft : C.f ⟨p + 5 - t.1, by omega⟩ = Q.f 0 := by
                  rw [hQ0]; congr 1; exact Fin.ext (by simp; omega)
                by_cases hq1_eq : q = 1
                · rw [if_neg (by omega), hCn_eq _ (by omega)]
                  have hright : C.f ⟨j2.1 + (t.1 + 1 - (p + q + 5 - j1.1)), by omega⟩ = Q.f (Fin.last q) := by
                    rw [hQlast]; congr 1; exact Fin.ext (by simp; omega)
                  rw [hleft, hright]
                  have := Q.adj ⟨0, by omega⟩
                  rwa [show (⟨0, by omega⟩ : Fin q).castSucc = 0 by rfl,
                    show (⟨0, by omega⟩ : Fin q).succ = Fin.last q by exact Fin.ext (by simp [Fin.last, hq1_eq])] at this
                · rw [if_pos (by omega), hQn_eq _ (by omega), hleft]
                  have := Q.adj ⟨0, by omega⟩
                  rwa [show (⟨0, by omega⟩ : Fin q).castSucc = 0 by rfl,
                    show (⟨0, by omega⟩ : Fin q).succ = ⟨t.1 + 1 - (p + 5 - j1.1), by omega⟩ from
                      Fin.ext (by simp; omega)] at this
              · by_cases htQ : t.1 < p + q + 4 - j1.1
                · have ht1 : (t.1 + 1) % m = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
                  rw [ht1]; dsimp only [gn]
                  rw [if_neg ht0, if_neg (by omega), if_neg (by omega), if_pos (by omega),
                    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
                    hQn_eq _ (by omega), hQn_eq _ (by omega)]
                  have := Q.adj ⟨t.1 - (p + 5 - j1.1), by omega⟩
                  rwa [show (⟨t.1 - (p + 5 - j1.1), by omega⟩ : Fin q).castSucc =
                        ⟨t.1 - (p + 5 - j1.1), by omega⟩ from rfl,
                    show (⟨t.1 - (p + 5 - j1.1), by omega⟩ : Fin q).succ =
                        ⟨t.1 + 1 - (p + 5 - j1.1), by omega⟩ from Fin.ext (by simp; omega)] at this
                · by_cases htQe : t.1 = p + q + 4 - j1.1
                  · have ht1 : (t.1 + 1) % m = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
                    rw [ht1]; dsimp only [gn]
                    rw [if_neg ht0, if_neg (by omega), if_neg (by omega), if_pos (by omega),
                      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                      hQn_eq _ (by omega), hCn_eq _ (by omega)]
                    have hright : C.f ⟨j2.1 + (t.1 + 1 - (p + q + 5 - j1.1)), by omega⟩ = Q.f (Fin.last q) := by
                      rw [hQlast]; congr 1; exact Fin.ext (by simp; omega)
                    rw [hright]
                    have := Q.adj ⟨q - 1, by omega⟩
                    rwa [show (⟨q - 1, by omega⟩ : Fin q).castSucc = ⟨t.1 - (p + 5 - j1.1), by omega⟩ from
                          Fin.ext (by simp; omega),
                      show (⟨q - 1, by omega⟩ : Fin q).succ = Fin.last q from
                          Fin.ext (by simp [Fin.last]; omega)] at this
                  · by_cases htLast : t.1 + 1 < m
                    · have ht1 : (t.1 + 1) % m = t.1 + 1 := Nat.mod_eq_of_lt htLast
                      rw [ht1]; dsimp only [gn]
                      rw [if_neg ht0, if_neg (by omega), if_neg (by omega), if_neg (by omega),
                        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
                      have := hCadj (j2.1 + (t.1 - (p + q + 5 - j1.1))) (by omega)
                      rwa [show j2.1 + (t.1 - (p + q + 5 - j1.1)) + 1 =
                        j2.1 + (t.1 + 1 - (p + q + 5 - j1.1)) by omega] at this
                    · have htm : t.1 = m - 1 := by omega
                      have ht1 : (t.1 + 1) % m = 0 := by rw [htm, show m - 1 + 1 = m by omega, Nat.mod_self]
                      rw [ht1]; dsimp only [gn]
                      rw [if_neg ht0, if_neg (by omega), if_neg (by omega), if_neg (by omega),
                        if_pos rfl, hCn_eq _ (by omega), hCn_eq 0 (by omega)]
                      have := C.adj ⟨ℓ - 1, by omega⟩
                      have hmod : (⟨(ℓ - 1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩ : Fin ℓ) = ⟨0, by omega⟩ :=
                        Fin.ext (by simp [show ℓ - 1 + 1 = ℓ by omega])
                      rw [hmod] at this
                      rwa [show (⟨ℓ - 1, by omega⟩ : Fin ℓ) =
                          ⟨j2.1 + (t.1 - (p + q + 5 - j1.1)), by rcases hj1_cases with h1 | h1 <;> omega⟩ from
                          Fin.ext (by dsimp; rcases hj1_cases with h1 | h1 <;> omega)] at this
    exact (hmax m hm_gt).false ⟨hm3, fun t => gn t.1, hgn_inj, fun t => hgn_adj t⟩
  · let m : ℕ := p + q + j1.1 + j2.1 - 1
    have hm_gt : ℓ < m := by omega
    have hm3 : 3 ≤ m := by omega
    let gn : ℕ → W := fun t =>
      if t ≤ j1.1 then Cn t
      else if t ≤ j1.1 + q - 1 then Qn (t - j1.1)
      else if t ≤ j1.1 + q + j2.1 - 3 then Cn (j2.1 - (t - (j1.1 + q)))
      else Pn (p - (t - (j1.1 + q + j2.1 - 2)))
    have hgn_inj : ∀ a b : Fin m, gn a.1 = gn b.1 → a = b := by
      intro a b hab
      have hPQ_disj : ∀ s : Fin (q + 1), s.1 ≠ 0 → s.1 ≠ q → ∀ u : Fin (p + 1), Q.f s ≠ P.f u :=
        fun s hs0 hsq u => (hQ_int s hs0 hsq).2 u
      have hQ_notC : ∀ t : Fin (q + 1), t.1 ≠ 0 → t.1 ≠ q → Q.f t ∉ C.verts :=
        fun t ht0 htq => (hQ_int t ht0 htq).1
      have hmem_C : ∀ t : ℕ, t < m → (t ≤ j1.1 ∨ (j1.1 + q - 1 < t ∧ t ≤ j1.1 + q + j2.1 - 3)) →
          gn t ∈ C.verts := by
        intro t ht hbr; dsimp only [gn]
        rcases hbr with h1 | ⟨h1, h2⟩
        · rw [if_pos h1]; exact C.mem_verts.mpr ⟨_, rfl⟩
        · rw [if_neg (by omega), if_neg (by omega), if_pos h2]; exact C.mem_verts.mpr ⟨_, rfl⟩
      have hmem_P : ∀ t : ℕ, t < m → j1.1 + q + j2.1 - 3 < t → ∃ u, gn t = P.f u := by
        intro t ht h1; dsimp only [gn]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), hPn_eq _ (by omega)]
        exact ⟨_, rfl⟩
      have hmem_Q : ∀ t : ℕ, (j1.1 < t ∧ t ≤ j1.1 + q - 1) →
          ∃ s : Fin (q + 1), s.1 ≠ 0 ∧ s.1 ≠ q ∧ gn t = Q.f s := by
        intro t ⟨h1, h2⟩; dsimp only [gn]
        rw [if_neg (by omega), if_pos h2, hQn_eq _ (by omega)]
        exact ⟨⟨t - j1.1, by omega⟩, by simp; omega, by simp; omega, rfl⟩
      by_cases haC1 : a.1 ≤ j1.1 <;> by_cases hbC1 : b.1 ≤ j1.1
      · dsimp only [gn] at hab; rw [if_pos haC1, if_pos hbC1, hCn_eq _ (by omega), hCn_eq _ (by omega)] at hab
        have := congrArg Fin.val (C.inj hab); dsimp at this; exact Fin.ext this
      · exfalso
        by_cases hbQ : b.1 ≤ j1.1 + q - 1
        · obtain ⟨s, hs0, hsq, hs⟩ := hmem_Q b.1 ⟨by omega, hbQ⟩
          have haC := hmem_C a.1 a.2 (Or.inl haC1); rw [hab, hs] at haC; exact hQ_notC s hs0 hsq haC
        · by_cases hbC2 : b.1 ≤ j1.1 + q + j2.1 - 3
          · dsimp only [gn] at hab; rw [if_pos haC1, if_neg hbC1, if_neg hbQ, if_pos hbC2,
              hCn_eq _ (by omega), hCn_eq _ (by omega)] at hab
            have := congrArg Fin.val (C.inj hab); dsimp at this; omega
          · obtain ⟨u, hu⟩ := hmem_P b.1 b.2 (by omega)
            have haC := hmem_C a.1 a.2 (Or.inl haC1); rw [hab, hu] at haC; exact hPR u haC
      · exfalso
        by_cases haQ : a.1 ≤ j1.1 + q - 1
        · obtain ⟨s, hs0, hsq, hs⟩ := hmem_Q a.1 ⟨by omega, haQ⟩
          have hbC := hmem_C b.1 b.2 (Or.inl hbC1); rw [← hab, hs] at hbC; exact hQ_notC s hs0 hsq hbC
        · by_cases haC2 : a.1 ≤ j1.1 + q + j2.1 - 3
          · dsimp only [gn] at hab; rw [if_neg haC1, if_neg haQ, if_pos haC2, if_pos hbC1,
              hCn_eq _ (by omega), hCn_eq _ (by omega)] at hab
            have := congrArg Fin.val (C.inj hab); dsimp at this; omega
          · obtain ⟨u, hu⟩ := hmem_P a.1 a.2 (by omega)
            have hbC := hmem_C b.1 b.2 (Or.inl hbC1); rw [← hab, hu] at hbC; exact hPR u hbC
      · by_cases haQ : a.1 ≤ j1.1 + q - 1 <;> by_cases hbQ : b.1 ≤ j1.1 + q - 1
        · dsimp only [gn] at hab; rw [if_neg haC1, if_pos haQ, if_neg hbC1, if_pos hbQ,
            hQn_eq _ (by omega), hQn_eq _ (by omega)] at hab
          have := congrArg Fin.val (Q.inj hab); dsimp at this; exact Fin.ext (by omega)
        · exfalso
          obtain ⟨s, hs0, hsq, hs⟩ := hmem_Q a.1 ⟨by omega, haQ⟩
          by_cases hbC2 : b.1 ≤ j1.1 + q + j2.1 - 3
          · have hbC := hmem_C b.1 b.2 (Or.inr ⟨by omega, hbC2⟩); rw [← hab, hs] at hbC; exact hQ_notC s hs0 hsq hbC
          · obtain ⟨u, hu⟩ := hmem_P b.1 b.2 (by omega); rw [hs, hu] at hab; exact hPQ_disj s hs0 hsq u hab
        · exfalso
          obtain ⟨s, hs0, hsq, hs⟩ := hmem_Q b.1 ⟨by omega, hbQ⟩
          by_cases haC2 : a.1 ≤ j1.1 + q + j2.1 - 3
          · have haC := hmem_C a.1 a.2 (Or.inr ⟨by omega, haC2⟩); rw [hab, hs] at haC; exact hQ_notC s hs0 hsq haC
          · obtain ⟨u, hu⟩ := hmem_P a.1 a.2 (by omega); rw [hs, hu] at hab; exact hPQ_disj s hs0 hsq u hab.symm
        · by_cases haC2 : a.1 ≤ j1.1 + q + j2.1 - 3 <;> by_cases hbC2 : b.1 ≤ j1.1 + q + j2.1 - 3
          · dsimp only [gn] at hab; rw [if_neg haC1, if_neg haQ, if_pos haC2, if_neg hbC1, if_neg hbQ, if_pos hbC2,
              hCn_eq _ (by omega), hCn_eq _ (by omega)] at hab
            have := congrArg Fin.val (C.inj hab); dsimp at this; exact Fin.ext (by omega)
          · exfalso
            obtain ⟨u, hu⟩ := hmem_P b.1 b.2 (by omega); have haC := hmem_C a.1 a.2 (Or.inr ⟨by omega, haC2⟩)
            rw [hab, hu] at haC; exact hPR u haC
          · exfalso
            obtain ⟨u, hu⟩ := hmem_P a.1 a.2 (by omega); have hbC := hmem_C b.1 b.2 (Or.inr ⟨by omega, hbC2⟩)
            rw [← hab, hu] at hbC; exact hPR u hbC
          · dsimp only [gn] at hab
            rw [if_neg haC1, if_neg haQ, if_neg haC2, if_neg hbC1, if_neg hbQ, if_neg hbC2,
              hPn_eq _ (by omega), hPn_eq _ (by omega)] at hab
            have := congrArg Fin.val (P.inj hab); dsimp at this; exact Fin.ext (by omega)
    have hgn_adj : ∀ t : Fin m, H.Adj (gn t.1) (gn ((t.1 + 1) % m)) := by
      intro t
      by_cases ht1 : t.1 < j1.1
      · have ht_next : (t.1 + 1) % m = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
        rw [ht_next]; dsimp only [gn]; rw [if_pos (by omega), if_pos (by omega)]
        exact hCadj t.1 (by omega)
      · by_cases ht1e : t.1 = j1.1
        · have ht_next : (t.1 + 1) % m = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
          rw [ht_next]; dsimp only [gn]; rw [if_pos (by omega), if_neg (by omega), hCn_eq _ (by omega)]
          have hleft : C.f ⟨t.1, by omega⟩ = Q.f 0 := by rw [hQ0]; congr 1; exact Fin.ext (by simp; omega)
          by_cases hq1_eq : q = 1
          · rw [if_neg (by omega), if_pos (by omega), hCn_eq _ (by omega), hleft]
            have hright : C.f ⟨j2.1 - (t.1 + 1 - (j1.1 + q)), by omega⟩ = Q.f (Fin.last q) := by
              rw [hQlast]; congr 1; exact Fin.ext (by simp; omega)
            rw [hright]
            have := Q.adj ⟨0, by omega⟩
            rwa [show (⟨0, by omega⟩ : Fin q).castSucc = 0 by rfl,
              show (⟨0, by omega⟩ : Fin q).succ = Fin.last q by exact Fin.ext (by simp [Fin.last, hq1_eq])] at this
          · rw [if_pos (by omega), hQn_eq _ (by omega), hleft]
            have := Q.adj ⟨0, by omega⟩
            rwa [show (⟨0, by omega⟩ : Fin q).castSucc = 0 by rfl,
              show (⟨0, by omega⟩ : Fin q).succ = ⟨t.1 + 1 - j1.1, by omega⟩ from
                Fin.ext (by simp; omega)] at this
        · by_cases htQ : t.1 < j1.1 + q - 1
          · have ht_next : (t.1 + 1) % m = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
            rw [ht_next]; dsimp only [gn]
            rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega),
              hQn_eq _ (by omega), hQn_eq _ (by omega)]
            have := Q.adj ⟨t.1 - j1.1, by omega⟩
            rwa [show (⟨t.1 - j1.1, by omega⟩ : Fin q).castSucc = ⟨t.1 - j1.1, by omega⟩ from rfl,
              show (⟨t.1 - j1.1, by omega⟩ : Fin q).succ = ⟨t.1 + 1 - j1.1, by omega⟩ from
                Fin.ext (by simp; omega)] at this
          · by_cases htQe : t.1 = j1.1 + q - 1
            · have ht_next : (t.1 + 1) % m = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
              rw [ht_next]; dsimp only [gn]
              rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
                hQn_eq _ (by omega), hCn_eq _ (by omega)]
              have hright : C.f ⟨j2.1 - (t.1 + 1 - (j1.1 + q)), by omega⟩ = Q.f (Fin.last q) := by
                rw [hQlast]; congr 1; exact Fin.ext (by simp; omega)
              rw [hright]
              have := Q.adj ⟨q - 1, by omega⟩
              rwa [show (⟨q - 1, by omega⟩ : Fin q).castSucc = ⟨t.1 - j1.1, by omega⟩ from
                    Fin.ext (by simp; omega),
                show (⟨q - 1, by omega⟩ : Fin q).succ = Fin.last q from
                    Fin.ext (by simp [Fin.last]; omega)] at this
            · by_cases htC2 : t.1 < j1.1 + q + j2.1 - 3
              · have ht_next : (t.1 + 1) % m = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
                rw [ht_next]; dsimp only [gn]
                rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
                  if_neg (by omega), if_neg (by omega), if_pos (by omega)]
                have := hCadj (j2.1 - (t.1 + 1 - (j1.1 + q))) (by omega)
                rw [show j2.1 - (t.1 + 1 - (j1.1 + q)) + 1 = j2.1 - (t.1 - (j1.1 + q)) by omega] at this
                exact this.symm
              · by_cases htC2e : t.1 = j1.1 + q + j2.1 - 3
                · have ht_next : (t.1 + 1) % m = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
                  rw [ht_next]; dsimp only [gn]
                  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
                    if_neg (by omega), if_neg (by omega), if_neg (by omega),
                    hCn_eq _ (by omega), hPn_eq _ (by omega)]
                  have hleft : C.f ⟨j2.1 - (t.1 - (j1.1 + q)), by omega⟩ = C.f ⟨3, by omega⟩ := by
                    congr 1; exact Fin.ext (by simp; omega)
                  have hright : P.f ⟨p - (t.1 + 1 - (j1.1 + q + j2.1 - 2)), by omega⟩ = P.f (Fin.last p) := by
                    congr 1; exact Fin.ext (by simp [Fin.last]; omega)
                  rw [hleft, hright]; exact hPlast.symm
                · by_cases htLast : t.1 + 1 < m
                  · have ht_next : (t.1 + 1) % m = t.1 + 1 := Nat.mod_eq_of_lt htLast
                    rw [ht_next]; dsimp only [gn]
                    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
                      if_neg (by omega), if_neg (by omega), if_neg (by omega),
                      hPn_eq _ (by omega), hPn_eq _ (by omega)]
                    have := P.adj ⟨p - (t.1 + 1 - (j1.1 + q + j2.1 - 2)), by omega⟩
                    rw [show (⟨p - (t.1 + 1 - (j1.1 + q + j2.1 - 2)), by omega⟩ : Fin p).castSucc =
                          ⟨p - (t.1 + 1 - (j1.1 + q + j2.1 - 2)), by omega⟩ from rfl,
                      show (⟨p - (t.1 + 1 - (j1.1 + q + j2.1 - 2)), by omega⟩ : Fin p).succ =
                          ⟨p - (t.1 - (j1.1 + q + j2.1 - 2)), by omega⟩ from Fin.ext (by simp; omega)] at this
                    exact this.symm
                  · have htm : t.1 = m - 1 := by omega
                    have ht_next : (t.1 + 1) % m = 0 := by rw [htm, show m - 1 + 1 = m by omega, Nat.mod_self]
                    rw [ht_next]; dsimp only [gn]
                    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
                      if_pos (by omega), hPn_eq _ (by omega), hCn_eq 0 (by omega)]
                    have hleft : P.f ⟨p - (t.1 - (j1.1 + q + j2.1 - 2)), by omega⟩ = P.f 0 := by
                      congr 1; exact Fin.ext (by simp; omega)
                    rw [hleft]; exact hP0
    exact (hmax m hm_gt).false ⟨hm3, fun t => gn t.1, hgn_inj, fun t => hgn_adj t⟩

private lemma add_sub_add_mod_self (a b ℓ : ℕ) (ha : a < ℓ) (hb : b < ℓ) :
    (a + (b + ℓ - a) % ℓ) % ℓ = b := by
  by_cases hle : a ≤ b
  · have h1 : b + ℓ - a = (b - a) + ℓ := by omega
    have h2 : b - a < ℓ := by omega
    have h3 : a + (b - a) = b := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt h2, h3, Nat.mod_eq_of_lt hb]
  · have h2 : b + ℓ - a < ℓ := by omega
    have h3 : a + (b + ℓ - a) = b + ℓ := by omega
    rw [Nat.mod_eq_of_lt h2, h3, Nat.add_mod_right, Nat.mod_eq_of_lt hb]

private lemma sub_add_mod_eq_zero_iff (a b ℓ : ℕ) (ha : a < ℓ) (hb : b < ℓ) :
    (b + ℓ - a) % ℓ = 0 ↔ b = a := by
  by_cases hle : a ≤ b
  · have h1 : b + ℓ - a = (b - a) + ℓ := by omega
    have h2 : b - a < ℓ := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt h2]; omega
  · have h2 : b + ℓ - a < ℓ := by omega
    rw [Nat.mod_eq_of_lt h2]; omega

private lemma sub_add_mod_inj (a b c ℓ : ℕ) (ha : a < ℓ) (hb : b < ℓ) (hc : c < ℓ) :
    (b + ℓ - a) % ℓ = (c + ℓ - a) % ℓ ↔ b = c := by
  by_cases h1 : a ≤ b <;> by_cases h2 : a ≤ c
  · have hb1 : b + ℓ - a = (b - a) + ℓ := by omega
    have hc1 : c + ℓ - a = (c - a) + ℓ := by omega
    rw [hb1, hc1, Nat.add_mod_right, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show b - a < ℓ by omega), Nat.mod_eq_of_lt (show c - a < ℓ by omega)]; omega
  · have hb1 : b + ℓ - a = (b - a) + ℓ := by omega
    rw [hb1, Nat.add_mod_right, Nat.mod_eq_of_lt (show b - a < ℓ by omega),
      Nat.mod_eq_of_lt (show c + ℓ - a < ℓ by omega)]; omega
  · have hc1 : c + ℓ - a = (c - a) + ℓ := by omega
    rw [hc1, Nat.add_mod_right, Nat.mod_eq_of_lt (show b + ℓ - a < ℓ by omega),
      Nat.mod_eq_of_lt (show c - a < ℓ by omega)]; omega
  · rw [Nat.mod_eq_of_lt (show b + ℓ - a < ℓ by omega),
      Nat.mod_eq_of_lt (show c + ℓ - a < ℓ by omega)]; omega

/-- Universal path+Q cycle-gluing helper:
Given `B : PathVec H L` (`2 ≤ L`) from `u2` to `u1` with vertices inside `C.verts ∪ {x}` (`x ∉ C.verts`),
and `Q : PathVec H q` (`1 ≤ q`) from `u1` to `u2` whose interior avoids `C.verts` and `x`,
their concatenation gives a `CycleVec H (L + q)` (`L < L + q`). -/
private lemma cycle_of_path_and_Q {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) {ℓ L q : ℕ} (C : CycleVec H ℓ)
    (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ')) (hLℓ : ℓ ≤ L) (hq1 : 1 ≤ q)
    (x : W) (hxC : x ∉ C.verts)
    (u1 u2 : W) (hu12 : u1 ≠ u2)
    (B : PathVec H L) (hB0 : B.f 0 = u2) (hBL : B.f (Fin.last L) = u1)
    (hB_verts : ∀ t, B.f t ∈ C.verts ∨ B.f t = x)
    (Q : PathVec H q) (hQ0 : Q.f 0 = u1) (hQL : Q.f (Fin.last q) = u2)
    (hQ_int : ∀ t : Fin (q + 1), t.1 ≠ 0 → t.1 ≠ q → Q.f t ∉ C.verts ∧ Q.f t ≠ x) : False := by
  have hm_gt : ℓ < L + q := by omega
  have hℓ3 := C.hm
  have hm3 : 3 ≤ L + q := by omega
  let Bn : ℕ → W := fun k => if h : k ≤ L then B.f ⟨k, Nat.lt_succ_of_le h⟩ else B.f 0
  let Qn : ℕ → W := fun k => if h : k ≤ q then Q.f ⟨k, Nat.lt_succ_of_le h⟩ else Q.f 0
  have hBn : ∀ k (hk : k ≤ L), Bn k = B.f ⟨k, Nat.lt_succ_of_le hk⟩ := fun k hk => dif_pos hk
  have hQn : ∀ k (hk : k ≤ q), Qn k = Q.f ⟨k, Nat.lt_succ_of_le hk⟩ := fun k hk => dif_pos hk
  let gn : ℕ → W := fun t => if t ≤ L then Bn t else Qn (t - L)
  have hginj : ∀ a b : Fin (L + q), gn a.1 = gn b.1 → a = b := by
    intro a b hab
    by_cases ha : a.1 ≤ L <;> by_cases hb : b.1 ≤ L
    · dsimp only [gn] at hab; rw [if_pos ha, if_pos hb, hBn _ ha, hBn _ hb] at hab
      have := congrArg Fin.val (B.inj hab); dsimp at this; exact Fin.ext this
    · exfalso; dsimp only [gn] at hab
      rw [if_pos ha, if_neg hb, hBn _ ha, hQn _ (by omega)] at hab
      have hqt := hQ_int ⟨b.1 - L, by omega⟩ (by simp; omega) (by simp; omega)
      rcases hB_verts ⟨a.1, Nat.lt_succ_of_le ha⟩ with hC | hx
      · exact hqt.1 (hab ▸ hC)
      · exact hqt.2 (hab ▸ hx)
    · exfalso; dsimp only [gn] at hab
      rw [if_neg ha, if_pos hb, hBn _ hb, hQn _ (by omega)] at hab
      have hqt := hQ_int ⟨a.1 - L, by omega⟩ (by simp; omega) (by simp; omega)
      rcases hB_verts ⟨b.1, Nat.lt_succ_of_le hb⟩ with hC | hx
      · exact hqt.1 (hab.symm ▸ hC)
      · exact hqt.2 (hab.symm ▸ hx)
    · dsimp only [gn] at hab; rw [if_neg ha, if_neg hb, hQn _ (by omega), hQn _ (by omega)] at hab
      have := congrArg Fin.val (Q.inj hab); dsimp at this; exact Fin.ext (by omega)
  have hgadj : ∀ t : Fin (L + q), H.Adj (gn t.1) (gn ((t.1 + 1) % (L + q))) := by
    intro t
    by_cases htL : t.1 < L
    · have ht1 : (t.1 + 1) % (L + q) = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
      rw [ht1]; dsimp only [gn]; rw [if_pos (by omega), if_pos (by omega), hBn _ (by omega), hBn _ (by omega)]
      have := B.adj ⟨t.1, htL⟩
      rwa [show (⟨t.1, htL⟩ : Fin L).castSucc = ⟨t.1, Nat.lt_succ_of_le (by omega)⟩ from rfl,
        show (⟨t.1, htL⟩ : Fin L).succ = ⟨t.1 + 1, Nat.lt_succ_of_le (by omega)⟩ from Fin.ext rfl] at this
    · by_cases htLe : t.1 = L ∧ 1 < q
      · have ht1 : (t.1 + 1) % (L + q) = L + 1 := by
          rw [htLe.1]; exact Nat.mod_eq_of_lt (by omega)
        rw [ht1]; dsimp only [gn]; rw [if_pos (by omega), if_neg (by omega), hBn _ (by omega), hQn _ (by omega)]
        have hleft : B.f ⟨t.1, Nat.lt_succ_of_le (by omega)⟩ = Q.f 0 := by
          rw [hQ0, ← hBL]; congr 1; exact Fin.ext (by simp [Fin.last, htLe.1])
        rw [hleft]
        have := Q.adj ⟨0, by omega⟩
        rwa [show (⟨0, by omega⟩ : Fin q).castSucc = 0 from rfl,
          show (⟨0, by omega⟩ : Fin q).succ = ⟨L + 1 - L, by omega⟩ from Fin.ext (by simp [htLe.1])] at this
      · by_cases htLast : t.1 + 1 < L + q
        · have ht1 : (t.1 + 1) % (L + q) = t.1 + 1 := Nat.mod_eq_of_lt htLast
          rw [ht1]; dsimp only [gn]; rw [if_neg (by omega), if_neg (by omega), hQn _ (by omega), hQn _ (by omega)]
          have := Q.adj ⟨t.1 - L, by omega⟩
          rwa [show (⟨t.1 - L, by omega⟩ : Fin q).castSucc = ⟨t.1 - L, by omega⟩ from rfl,
            show (⟨t.1 - L, by omega⟩ : Fin q).succ = ⟨t.1 + 1 - L, by omega⟩ from Fin.ext (by simp; omega)] at this
        · have htm : t.1 = L + q - 1 := by omega
          have ht1 : (t.1 + 1) % (L + q) = 0 := by rw [htm, show L + q - 1 + 1 = L + q by omega, Nat.mod_self]
          rw [ht1]; dsimp only [gn]
          by_cases hq1_eq : q = 1
          · have htL_eq : t.1 = L := by omega
            rw [if_pos (by omega), if_pos (Nat.zero_le L), hBn _ (by omega), hBn _ (Nat.zero_le L)]
            have hleft : B.f ⟨t.1, Nat.lt_succ_of_le (by omega)⟩ = Q.f 0 := by
              rw [hQ0, ← hBL]; congr 1; exact Fin.ext (by simp [Fin.last, htL_eq])
            have hright : B.f ⟨0, Nat.lt_succ_of_le (Nat.zero_le L)⟩ = Q.f (Fin.last q) := by
              rw [hQL]; exact hB0
            rw [hleft, hright]
            have := Q.adj ⟨0, by omega⟩
            rwa [show (⟨0, by omega⟩ : Fin q).castSucc = 0 from rfl,
              show (⟨0, by omega⟩ : Fin q).succ = Fin.last q from Fin.ext (by simp [Fin.last, hq1_eq])] at this
          · rw [if_neg (by omega), if_pos (Nat.zero_le L), hQn _ (by omega), hBn _ (Nat.zero_le L)]
            have hright : B.f ⟨0, Nat.lt_succ_of_le (Nat.zero_le L)⟩ = Q.f (Fin.last q) := by
              rw [hQL]; exact hB0
            rw [hright]
            have := Q.adj ⟨q - 1, by omega⟩
            rwa [show (⟨q - 1, by omega⟩ : Fin q).castSucc = ⟨t.1 - L, by omega⟩ from Fin.ext (by simp; omega),
              show (⟨q - 1, by omega⟩ : Fin q).succ = Fin.last q from Fin.ext (by simp [Fin.last]; omega)] at this
  exact (hmax (L + q) hm_gt).false ⟨hm3, fun t => gn t.1, hginj, hgadj⟩

/-- General `ℓ ∈ {6, 7}` cross-path refutation for `P` (`1 ≤ p`, `P.f 0 ~ C.f i1`, `P.f last ~ C.f i2`)
and `Q` (`1 ≤ q`, interior disjoint from `C` and `P`) from `Arc1` to `Arc2`. -/
private lemma cycle67_no_cross_path {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) {ℓ : ℕ} (hℓ67 : ℓ = 6 ∨ ℓ = 7)
    (C : CycleVec H ℓ) (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    {p : ℕ} (hp1 : 1 ≤ p) (P : PathVec H p) (hPR : ∀ t, P.f t ∉ C.verts)
    (i1 i2 : Fin ℓ) (hi12 : i1 ≠ i2)
    (hP0 : H.Adj (P.f 0) (C.f i1)) (hPlast : H.Adj (P.f (Fin.last p)) (C.f i2))
    {q : ℕ} (hq1 : 1 ≤ q) (Q : PathVec H q)
    (hQ_int : ∀ t : Fin (q + 1), t.1 ≠ 0 → t.1 ≠ q → Q.f t ∉ C.verts ∧ ∀ s, Q.f t ≠ P.f s)
    (j1 j2 : Fin ℓ) (hQ0 : Q.f 0 = C.f j1) (hQlast : Q.f (Fin.last q) = C.f j2)
    (hj1 : 0 < (j1.1 + ℓ - i1.1) % ℓ ∧ (j1.1 + ℓ - i1.1) % ℓ < (i2.1 + ℓ - i1.1) % ℓ)
    (hj2 : (i2.1 + ℓ - i1.1) % ℓ < (j2.1 + ℓ - i1.1) % ℓ) : False := by
  have hℓ_pos : 0 < ℓ := by rcases hℓ67 with rfl | rfl <;> omega
  have hdist := longest_cycle_path_dist_ge C hmax P hPR i1 i2 hi12 hP0 hPlast
  have h2m := two_mul_cycDist_le i1.2 i2.2
  have hdist3 : cycDistU ℓ i1.1 i2.1 = 3 := by omega
  have hd_cases := cycDist_lt_3_arc1_of_dist3 hℓ67 i1 i2 hdist3
  rcases hd_cases with hd3 | ⟨rfl, hd4⟩
  · let C1 := C.rotate i1
    have hmax1 : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ') := hmax
    have hPR1 : ∀ t, P.f t ∉ C1.verts := fun t h => by
      obtain ⟨k, hk⟩ := (CycleVec.mem_verts C1).mp h
      exact hPR t (C.mem_verts.mpr ⟨_, hk⟩)
    let j1' : Fin ℓ := ⟨(j1.1 + ℓ - i1.1) % ℓ, Nat.mod_lt _ hℓ_pos⟩
    let j2' : Fin ℓ := ⟨(j2.1 + ℓ - i1.1) % ℓ, Nat.mod_lt _ hℓ_pos⟩
    have hC1_eq : ∀ k : Fin ℓ, C1.f k = C.f ⟨(i1.1 + k.1) % ℓ, Nat.mod_lt _ hℓ_pos⟩ := fun _ => rfl
    have hC1_0 : C1.f ⟨0, hℓ_pos⟩ = C.f i1 := by
      rw [hC1_eq]; congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt i1.2])
    have hC1_3 : C1.f ⟨3, by rcases hℓ67 with rfl | rfl <;> omega⟩ = C.f i2 := by
      rw [hC1_eq]; congr 1; exact Fin.ext (by
        dsimp
        rw [← hd3]; exact add_sub_add_mod_self i1.1 i2.1 ℓ i1.2 i2.2)
    have hC1_j1 : C1.f j1' = C.f j1 := by
      rw [hC1_eq]; congr 1; exact Fin.ext (add_sub_add_mod_self i1.1 j1.1 ℓ i1.2 j1.2)
    have hC1_j2 : C1.f j2' = C.f j2 := by
      rw [hC1_eq]; congr 1; exact Fin.ext (add_sub_add_mod_self i1.1 j2.1 ℓ i1.2 j2.2)
    exact cycle67_no_cross_path_norm H hℓ67 C1 hmax1 hp1 P hPR1
      (hC1_0.symm ▸ hP0) (hC1_3.symm ▸ hPlast) hq1 Q
      (fun t ht0 htq => ⟨fun h => (hQ_int t ht0 htq).1 (by
        obtain ⟨k, hk⟩ := (CycleVec.mem_verts C1).mp h; exact C.mem_verts.mpr ⟨_, hk⟩),
        (hQ_int t ht0 htq).2⟩)
      j1' j2' (hQ0.trans hC1_j1.symm) (hQlast.trans hC1_j2.symm)
      (by have := i1.2; have := i2.2; have := j1.2; dsimp [j1'] at *; omega)
      (by have := i1.2; have := i2.2; have := j2.2; dsimp [j2'] at *; omega)
  · -- `ℓ = 7`, `(i2 - i1) % 7 = 4`: rotate by `i2`, reverse `P` and `Q`!
    let C1 := C.rotate i2
    let Pr : PathVec H p :=
      { f := fun t => P.f ⟨p - t.1, by omega⟩
        inj := fun a b hab => by
          have := congrArg Fin.val (P.inj hab); dsimp at this; exact Fin.ext (by omega)
        adj := fun t => by
          have := P.adj ⟨p - t.1 - 1, by omega⟩
          rw [show (⟨p - t.1 - 1, by omega⟩ : Fin p).castSucc = ⟨p - t.succ.1, by omega⟩ from
                Fin.ext (by simp; omega),
              show (⟨p - t.1 - 1, by omega⟩ : Fin p).succ = ⟨p - t.castSucc.1, by omega⟩ from
                Fin.ext (by simp; omega)] at this
          exact this.symm }
    let Qr : PathVec H q :=
      { f := fun t => Q.f ⟨q - t.1, by omega⟩
        inj := fun a b hab => by
          have := congrArg Fin.val (Q.inj hab); dsimp at this; exact Fin.ext (by omega)
        adj := fun t => by
          have := Q.adj ⟨q - t.1 - 1, by omega⟩
          rw [show (⟨q - t.1 - 1, by omega⟩ : Fin q).castSucc = ⟨q - t.succ.1, by omega⟩ from
                Fin.ext (by simp; omega),
              show (⟨q - t.1 - 1, by omega⟩ : Fin q).succ = ⟨q - t.castSucc.1, by omega⟩ from
                Fin.ext (by simp; omega)] at this
          exact this.symm }
    have hPrR : ∀ t, Pr.f t ∉ C1.verts := fun t h => by
      obtain ⟨k, hk⟩ := (CycleVec.mem_verts C1).mp h
      exact hPR ⟨p - t.1, by omega⟩ (C.mem_verts.mpr ⟨_, hk⟩)
    let d_j1 : ℕ := (j1.1 + 7 - i1.1) % 7
    let d_j2 : ℕ := (j2.1 + 7 - i1.1) % 7
    let j2' : Fin 7 := ⟨(j2.1 + 7 - i2.1) % 7, Nat.mod_lt _ (by omega)⟩
    let j1' : Fin 7 := ⟨(j1.1 + 7 - i2.1) % 7, Nat.mod_lt _ (by omega)⟩
    have hC1_eq : ∀ k : Fin 7, C1.f k = C.f ⟨(i2.1 + k.1) % 7, Nat.mod_lt _ (by omega)⟩ := fun _ => rfl
    have hC1_0 : C1.f ⟨0, by omega⟩ = C.f i2 := by
      rw [hC1_eq]; congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt i2.2])
    have hC1_3 : C1.f ⟨3, by omega⟩ = C.f i1 := by
      rw [hC1_eq]; congr 1; exact Fin.ext (by
        dsimp
        have h1lt := i1.2; have h2lt := i2.2
        have h3eq : (i1.1 + 7 - i2.1) % 7 = 3 := by
          by_cases hle : i1.1 ≤ i2.1
          · rw [show i2.1 + 7 - i1.1 = (i2.1 - i1.1) + 7 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hd4
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hd4
            rw [show i1.1 + 7 - i2.1 = (i1.1 - i2.1) + 7 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
        rw [← h3eq]; exact add_sub_add_mod_self i2.1 i1.1 7 h2lt h1lt)
    have hC1_j2 : C1.f j2' = C.f j2 := by
      rw [hC1_eq]; congr 1; exact Fin.ext (add_sub_add_mod_self i2.1 j2.1 7 i2.2 j2.2)
    have hC1_j1 : C1.f j1' = C.f j1 := by
      rw [hC1_eq]; congr 1; exact Fin.ext (add_sub_add_mod_self i2.1 j1.1 7 i2.2 j1.2)
    have hPr0 : H.Adj (Pr.f 0) (C1.f ⟨0, by omega⟩) := by
      rw [hC1_0]; change H.Adj (P.f ⟨p - 0, _⟩) (C.f i2)
      rwa [show (⟨p - 0, by omega⟩ : Fin (p + 1)) = Fin.last p from Fin.ext (by simp [Fin.last])]
    have hPrLast : H.Adj (Pr.f (Fin.last p)) (C1.f ⟨3, by omega⟩) := by
      rw [hC1_3]; change H.Adj (P.f ⟨p - p, _⟩) (C.f i1)
      rwa [show (⟨p - p, by omega⟩ : Fin (p + 1)) = 0 from Fin.ext (by simp)]
    have hQr0 : Qr.f 0 = C1.f j2' := by
      rw [hC1_j2]; change Q.f ⟨q - 0, _⟩ = C.f j2
      rwa [show (⟨q - 0, by omega⟩ : Fin (q + 1)) = Fin.last q from Fin.ext (by simp [Fin.last])]
    have hQrLast : Qr.f (Fin.last q) = C1.f j1' := by
      rw [hC1_j1]; change Q.f ⟨q - q, _⟩ = C.f j1
      rwa [show (⟨q - q, by omega⟩ : Fin (q + 1)) = 0 from Fin.ext (by simp)]
    have hj2'_bd : j2'.1 = 1 ∨ j2'.1 = 2 := by
      have hi12_lt : i1.1 < 7 := i1.2; have hi2_lt : i2.1 < 7 := i2.2; have hj2_lt : j2.1 < 7 := j2.2
      dsimp [j2'] at *; omega
    have hj1'_bd : 4 ≤ j1'.1 := by
      have hi12_lt : i1.1 < 7 := i1.2; have hi2_lt : i2.1 < 7 := i2.2; have hj1_lt : j1.1 < 7 := j1.2
      dsimp [j1'] at *; omega
    exact cycle67_no_cross_path_norm H (Or.inr rfl) C1 hmax hp1 Pr hPrR hPr0 hPrLast hq1 Qr
      (fun t ht0 htq => ⟨fun h => (hQ_int ⟨q - t.1, by omega⟩ (by simp; omega) (by simp; omega)).1 (by
          obtain ⟨k, hk⟩ := (CycleVec.mem_verts C1).mp h; exact C.mem_verts.mpr ⟨_, hk⟩),
        fun s => (hQ_int ⟨q - t.1, by omega⟩ (by simp; omega) (by simp; omega)).2 ⟨p - s.1, by omega⟩⟩)
      j2' j1' hQr0 hQrLast hj2'_bd hj1'_bd

/-- Minimal cycle-bridge extraction: given `A ⊆ C.verts` and a walk `w` in `S_ok` from `x ∈ A` to `y ∈ C.verts \ A`,
there exists a simple path `Q : PathVec H q` (`1 ≤ q`) inside `S_ok` from `Q.f 0 ∈ A` to `Q.f (Fin.last q) ∈ C.verts \ A`
whose interior vertices are all outside `C.verts`. -/
private lemma pathVec_prefix_reachIn {W : Type*} {H : SimpleGraph W} {L : ℕ} (P : PathVec H L)
    (k : ℕ) (hk : k ≤ L) (S : Finset W) (hS : ∀ t : Fin (L + 1), t.1 ≤ k → P.f t ∈ S) :
    ReachIn H S (P.f 0) (P.f ⟨k, Nat.lt_succ_of_le hk⟩) := by
  induction k with
  | zero => exact rIn_refl H S (hS 0 (le_refl 0))
  | succ k ih =>
    have hk' : k ≤ L := Nat.le_of_succ_le hk
    have h1 := ih hk' (fun t ht => hS t (Nat.le_succ_of_le ht))
    have hadj : H.Adj (P.f ⟨k, Nat.lt_succ_of_le hk'⟩) (P.f ⟨k + 1, Nat.lt_succ_of_le hk⟩) := by
      have := P.adj ⟨k, hk⟩
      rwa [show (⟨k, hk⟩ : Fin L).castSucc = ⟨k, Nat.lt_succ_of_le hk'⟩ from rfl,
        show (⟨k, hk⟩ : Fin L).succ = ⟨k + 1, Nat.lt_succ_of_le hk⟩ from Fin.ext rfl] at this
    exact rIn_trans H S h1 (rIn_step H S (hS _ (Nat.le_succ k)) (hS _ (le_refl _)) hadj)

private lemma minimal_bridge_of_walk {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) {ℓ : ℕ} (C : CycleVec H ℓ)
    (A S_ok : Finset W) (x y : W) (hxA : x ∈ A) (hxC : x ∈ C.verts)
    (hyC : y ∈ C.verts) (hy_notA : y ∉ A)
    (hw : ReachIn H S_ok x y) :
    ∃ (q : ℕ) (Q : PathVec H q), 1 ≤ q ∧ Q.f 0 ∈ A ∧ Q.f (Fin.last q) ∈ C.verts ∧
      Q.f (Fin.last q) ∉ A ∧ (∀ t : Fin (q + 1), Q.f t ∈ S_ok) ∧
      (∀ t : Fin (q + 1), t.1 ≠ 0 → t.1 ≠ q → Q.f t ∉ C.verts) := by
  obtain ⟨L, P, hP0, hPL, hPS⟩ := reachIn_to_pathVec hw
  have hL1 : 1 ≤ L := by
    by_contra hL0
    have h0 : L = 0 := by omega
    subst h0; exact hy_notA (hPL ▸ (by simpa [Fin.last] using hP0) ▸ hxA)
  -- Find smallest t2 ≤ L with P.f t2 ∈ C.verts ∧ P.f t2 ∉ A:
  let T2 := Finset.univ.filter (fun t : Fin (L + 1) => P.f t ∈ C.verts ∧ P.f t ∉ A)
  have hL_mem : Fin.last L ∈ T2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPL.symm ▸ hyC, hPL.symm ▸ hy_notA⟩
  let t2 := T2.min' ⟨Fin.last L, hL_mem⟩
  have ht2_spec := Finset.mem_filter.mp (T2.min'_mem ⟨Fin.last L, hL_mem⟩)
  have ht2_pos : 0 < t2.1 := by
    by_contra h0
    have h0' : t2.1 = 0 := Nat.eq_zero_of_not_pos h0
    have hz : t2 = 0 := Fin.ext h0'
    have hnotA : P.f t2 ∉ A := ht2_spec.2.2
    rw [hz, hP0] at hnotA
    exact hnotA hxA
  -- Find largest t1 < t2 with P.f t1 ∈ C.verts:
  let T1 := Finset.univ.filter (fun t : Fin (L + 1) => t.1 < t2.1 ∧ P.f t ∈ C.verts)
  have h0_mem : (0 : Fin (L + 1)) ∈ T1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht2_pos, hP0.symm ▸ hxC⟩
  let t1 := T1.max' ⟨0, h0_mem⟩
  have ht1_spec := Finset.mem_filter.mp (T1.max'_mem ⟨0, h0_mem⟩)
  have ht1_A : P.f t1 ∈ A := by
    by_contra hnotA
    have ht1_T2 : t1 ∈ T2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht1_spec.2.2, hnotA⟩
    have hle := T2.min'_le t1 ht1_T2
    have : t2.1 ≤ t1.1 := hle
    omega
  let q : ℕ := t2.1 - t1.1
  have hq1 : 1 ≤ q := by omega
  let Q : PathVec H q :=
    { f := fun t => P.f ⟨t1.1 + t.1, by omega⟩
      inj := fun a b hab => by
        have := congrArg Fin.val (P.inj hab); dsimp at this; exact Fin.ext (by omega)
      adj := fun t => by
        have := P.adj ⟨t1.1 + t.1, by omega⟩
        rwa [show (⟨t1.1 + t.1, by omega⟩ : Fin L).castSucc = ⟨t1.1 + t.castSucc.1, by omega⟩ from rfl,
          show (⟨t1.1 + t.1, by omega⟩ : Fin L).succ = ⟨t1.1 + t.succ.1, by omega⟩ from Fin.ext (by simp; omega)] at this }
  refine ⟨q, Q, hq1, ?_, ?_, ?_, fun t => hPS _, fun t ht0 htq => ?_⟩
  · change P.f ⟨t1.1 + 0, _⟩ ∈ A; rwa [show (⟨t1.1 + 0, by omega⟩ : Fin (L + 1)) = t1 from Fin.ext (by simp)]
  · change P.f ⟨t1.1 + q, _⟩ ∈ C.verts
    rw [show (⟨t1.1 + q, by omega⟩ : Fin (L + 1)) = t2 from Fin.ext (by simp [q]; omega)]
    exact ht2_spec.2.1
  · change P.f ⟨t1.1 + q, _⟩ ∉ A
    rw [show (⟨t1.1 + q, by omega⟩ : Fin (L + 1)) = t2 from Fin.ext (by simp [q]; omega)]
    exact ht2_spec.2.2
  · intro hC
    let tmid : Fin (L + 1) := ⟨t1.1 + t.1, by omega⟩
    have hlt2 : tmid.1 < t2.1 := by dsimp [tmid]; omega
    have hmem1 : tmid ∈ T1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt2, hC⟩
    have hle := T1.le_max' tmid hmem1
    have : tmid.1 ≤ t1.1 := hle
    dsimp [tmid] at this; omega

/-- Helper for `ℓ = 6` with an independent vertex `x ∉ C.verts` adjacent to `{0, 2, 4}`:
no path `Q` (`1 ≤ q`, interior avoiding `C ∪ {x}`) can connect two distinct vertices of `{1, 3, 5}`. -/
private lemma cycle6_indep_x_no_cross {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (C : CycleVec H 6) (hmax : ∀ ℓ', 6 < ℓ' → IsEmpty (CycleVec H ℓ'))
    (x : W) (hxC : x ∉ C.verts)
    (hx0 : H.Adj x (C.f ⟨0, by omega⟩)) (hx2 : H.Adj x (C.f ⟨2, by omega⟩)) (hx4 : H.Adj x (C.f ⟨4, by omega⟩))
    {q : ℕ} (hq1 : 1 ≤ q) (Q : PathVec H q)
    (hQ_int : ∀ t : Fin (q + 1), t.1 ≠ 0 → t.1 ≠ q → Q.f t ∉ C.verts ∧ Q.f t ≠ x)
    (j1 j2 : Fin 6) (hj12 : j1 ≠ j2) (hQ0 : Q.f 0 = C.f j1) (hQlast : Q.f (Fin.last q) = C.f j2)
    (hj1 : j1.1 = 1 ∨ j1.1 = 3 ∨ j1.1 = 5) (hj2 : j2.1 = 1 ∨ j2.1 = 3 ∨ j2.1 = 5) : False := by
  have hCadj : ∀ a b : Fin 6, (a.1 + 1) % 6 = b.1 → H.Adj (C.f a) (C.f b) := fun a b h => by
    have := C.adj a
    rwa [show (⟨(a.1 + 1) % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) = b from Fin.ext h] at this
  have mkB : ∀ (seq : Fin 7 → ℕ), Function.Injective seq →
      (∀ t : Fin 7, seq t ≤ 6) →
      (∀ t : Fin 6, (seq t.castSucc < 6 ∧ seq t.succ < 6 ∧
        ((seq t.castSucc + 1) % 6 = seq t.succ ∨ (seq t.succ + 1) % 6 = seq t.castSucc)) ∨
        (seq t.castSucc = 6 ∧ (seq t.succ = 0 ∨ seq t.succ = 2 ∨ seq t.succ = 4)) ∨
        (seq t.succ = 6 ∧ (seq t.castSucc = 0 ∨ seq t.castSucc = 2 ∨ seq t.castSucc = 4))) →
      seq ⟨0, by omega⟩ = j2.1 → seq (Fin.last 6) = j1.1 → False := by
    intro seq hinj hle hadj hs0 hs6
    let B : PathVec H 6 :=
      { f := fun t => if h : seq t < 6 then C.f ⟨seq t, h⟩ else x
        inj := fun a b hab => by
          dsimp only at hab
          by_cases ha : seq a < 6 <;> by_cases hb : seq b < 6
          · rw [dif_pos ha, dif_pos hb] at hab
            have := congrArg Fin.val (C.inj hab); dsimp at this; exact hinj (by omega)
          · rw [dif_pos ha, dif_neg hb] at hab; exact absurd (hab ▸ C.mem_verts.mpr ⟨_, rfl⟩) hxC
          · rw [dif_neg ha, dif_pos hb] at hab; exact absurd (hab.symm ▸ C.mem_verts.mpr ⟨_, rfl⟩) hxC
          · have ha6 := hle a; have hb6 := hle b; exact hinj (by omega)
        adj := fun t => by
          rcases hadj t with ⟨ha, hb, hstep⟩ | ⟨ha, hb⟩ | ⟨hb, ha⟩
          · rw [dif_pos ha, dif_pos hb]
            rcases hstep with h1 | h1
            · exact hCadj ⟨seq t.castSucc, ha⟩ ⟨seq t.succ, hb⟩ h1
            · exact (hCadj ⟨seq t.succ, hb⟩ ⟨seq t.castSucc, ha⟩ h1).symm
          · have hna : ¬ seq t.castSucc < 6 := by omega
            have hb6 : seq t.succ < 6 := by rcases hb with h | h | h <;> omega
            rw [dif_neg hna, dif_pos hb6]
            rcases hb with h | h | h
            · convert hx0 using 2; exact Fin.ext h
            · convert hx2 using 2; exact Fin.ext h
            · convert hx4 using 2; exact Fin.ext h
          · have ha6 : seq t.castSucc < 6 := by rcases ha with h | h | h <;> omega
            have hnb : ¬ seq t.succ < 6 := by omega
            rw [dif_pos ha6, dif_neg hnb]
            rcases ha with h | h | h
            · convert hx0.symm using 2; exact Fin.ext h
            · convert hx2.symm using 2; exact Fin.ext h
            · convert hx4.symm using 2; exact Fin.ext h }
    have hB0 : B.f 0 = C.f j2 := by
      dsimp [B]; have h0 : seq 0 < 6 := by change seq ⟨0, by omega⟩ < 6; rw [hs0]; exact j2.2
      rw [dif_pos h0]; congr 1; exact Fin.ext hs0
    have hB6 : B.f (Fin.last 6) = C.f j1 := by
      dsimp [B]
      have hs6' : seq ⟨6, by omega⟩ = j1.1 := hs6
      have h6 : seq ⟨6, by omega⟩ < 6 := by rw [hs6']; exact j1.2
      change (if h : seq ⟨6, by omega⟩ < 6 then C.f ⟨seq ⟨6, by omega⟩, h⟩ else x) = C.f j1
      rw [dif_pos h6]; congr 1; exact Fin.ext hs6'
    have hB_verts : ∀ t, B.f t ∈ C.verts ∨ B.f t = x := fun t => by
      dsimp [B]; split_ifs with h
      · exact Or.inl (C.mem_verts.mpr ⟨_, rfl⟩)
      · exact Or.inr rfl
    exact cycle_of_path_and_Q H C hmax (le_refl 6) hq1 x hxC (C.f j1) (C.f j2)
      (fun h => hj12 (C.inj h)) B hB0 hB6 hB_verts Q hQ0 hQlast hQ_int
  have hj1_v : j1.1 = 1 ∨ j1.1 = 3 ∨ j1.1 = 5 := hj1
  have hj2_v : j2.1 = 1 ∨ j2.1 = 3 ∨ j2.1 = 5 := hj2
  have hne_v : j1.1 ≠ j2.1 := fun h => hj12 (Fin.ext h)
  rcases hj1_v with h1 | h1 | h1 <;> rcases hj2_v with h2 | h2 | h2
  · exact absurd (h1.trans h2.symm) hne_v
  · exact mkB ![3, 4, 5, 0, 6, 2, 1] (by decide) (by decide) (by decide) (by simpa using h2.symm) (by simpa using h1.symm)
  · exact mkB ![5, 4, 3, 2, 6, 0, 1] (by decide) (by decide) (by decide) (by simpa using h2.symm) (by simpa using h1.symm)
  · exact mkB ![1, 2, 6, 0, 5, 4, 3] (by decide) (by decide) (by decide) (by simpa using h2.symm) (by simpa using h1.symm)
  · exact absurd (h1.trans h2.symm) hne_v
  · exact mkB ![5, 0, 1, 2, 6, 4, 3] (by decide) (by decide) (by decide) (by simpa using h2.symm) (by simpa using h1.symm)
  · exact mkB ![1, 0, 6, 2, 3, 4, 5] (by decide) (by decide) (by decide) (by simpa using h2.symm) (by simpa using h1.symm)
  · exact mkB ![3, 4, 6, 2, 1, 0, 5] (by decide) (by decide) (by decide) (by simpa using h2.symm) (by simpa using h1.symm)
  · exact absurd (h1.trans h2.symm) hne_v

/-- Helper for `ℓ = 7` with an independent vertex `x ∉ C.verts` adjacent to `{0, 2, 4}`:
no path `Q` (`1 ≤ q`, interior avoiding `C ∪ {x}`) can connect two distinct arcs among `{1}`, `{3}`, `{5, 6}`. -/
private lemma cycle7_indep_x_no_cross {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (C : CycleVec H 7) (hmax : ∀ ℓ', 7 < ℓ' → IsEmpty (CycleVec H ℓ'))
    (x : W) (hxC : x ∉ C.verts)
    (hx0 : H.Adj x (C.f ⟨0, by omega⟩)) (hx2 : H.Adj x (C.f ⟨2, by omega⟩)) (hx4 : H.Adj x (C.f ⟨4, by omega⟩))
    {q : ℕ} (hq1 : 1 ≤ q) (Q : PathVec H q)
    (hQ_int : ∀ t : Fin (q + 1), t.1 ≠ 0 → t.1 ≠ q → Q.f t ∉ C.verts ∧ Q.f t ≠ x)
    (j1 j2 : Fin 7) (hQ0 : Q.f 0 = C.f j1) (hQlast : Q.f (Fin.last q) = C.f j2)
    (hj1 : j1.1 = 1 ∨ j1.1 = 3 ∨ j1.1 = 5 ∨ j1.1 = 6)
    (hj2 : j2.1 = 1 ∨ j2.1 = 3 ∨ j2.1 = 5 ∨ j2.1 = 6)
    (hdiff_arc : ¬ (j1.1 = j2.1) ∧ ¬ ((j1.1 = 5 ∨ j1.1 = 6) ∧ (j2.1 = 5 ∨ j2.1 = 6))) : False := by
  have hCadj : ∀ a b : Fin 7, (a.1 + 1) % 7 = b.1 → H.Adj (C.f a) (C.f b) := fun a b h => by
    have := C.adj a
    rwa [show (⟨(a.1 + 1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = b from Fin.ext h] at this
  have mkB : ∀ (seq : Fin 8 → ℕ), Function.Injective seq →
      (∀ t : Fin 8, seq t ≤ 7) →
      (∀ t : Fin 7, (seq t.castSucc < 7 ∧ seq t.succ < 7 ∧
        ((seq t.castSucc + 1) % 7 = seq t.succ ∨ (seq t.succ + 1) % 7 = seq t.castSucc)) ∨
        (seq t.castSucc = 7 ∧ (seq t.succ = 0 ∨ seq t.succ = 2 ∨ seq t.succ = 4)) ∨
        (seq t.succ = 7 ∧ (seq t.castSucc = 0 ∨ seq t.castSucc = 2 ∨ seq t.castSucc = 4))) →
      seq ⟨0, by omega⟩ = j2.1 → seq (Fin.last 7) = j1.1 → False := by
    intro seq hinj hle hadj hs0 hs7
    let B : PathVec H 7 :=
      { f := fun t => if h : seq t < 7 then C.f ⟨seq t, h⟩ else x
        inj := fun a b hab => by
          dsimp only at hab
          by_cases ha : seq a < 7 <;> by_cases hb : seq b < 7
          · rw [dif_pos ha, dif_pos hb] at hab
            have := congrArg Fin.val (C.inj hab); dsimp at this; exact hinj (by omega)
          · rw [dif_pos ha, dif_neg hb] at hab; exact absurd (hab ▸ C.mem_verts.mpr ⟨_, rfl⟩) hxC
          · rw [dif_neg ha, dif_pos hb] at hab; exact absurd (hab.symm ▸ C.mem_verts.mpr ⟨_, rfl⟩) hxC
          · have ha7 := hle a; have hb7 := hle b; exact hinj (by omega)
        adj := fun t => by
          rcases hadj t with ⟨ha, hb, hstep⟩ | ⟨ha, hb⟩ | ⟨hb, ha⟩
          · rw [dif_pos ha, dif_pos hb]
            rcases hstep with h1 | h1
            · exact hCadj ⟨seq t.castSucc, ha⟩ ⟨seq t.succ, hb⟩ h1
            · exact (hCadj ⟨seq t.succ, hb⟩ ⟨seq t.castSucc, ha⟩ h1).symm
          · have hna : ¬ seq t.castSucc < 7 := by omega
            have hb7 : seq t.succ < 7 := by rcases hb with h | h | h <;> omega
            rw [dif_neg hna, dif_pos hb7]
            rcases hb with h | h | h
            · convert hx0 using 2; exact Fin.ext h
            · convert hx2 using 2; exact Fin.ext h
            · convert hx4 using 2; exact Fin.ext h
          · have ha7 : seq t.castSucc < 7 := by rcases ha with h | h | h <;> omega
            have hnb : ¬ seq t.succ < 7 := by omega
            rw [dif_pos ha7, dif_neg hnb]
            rcases ha with h | h | h
            · convert hx0.symm using 2; exact Fin.ext h
            · convert hx2.symm using 2; exact Fin.ext h
            · convert hx4.symm using 2; exact Fin.ext h }
    have hB0 : B.f 0 = C.f j2 := by
      dsimp [B]; have h0 : seq 0 < 7 := by change seq ⟨0, by omega⟩ < 7; rw [hs0]; exact j2.2
      rw [dif_pos h0]; congr 1; exact Fin.ext hs0
    have hB7 : B.f (Fin.last 7) = C.f j1 := by
      dsimp [B]
      have hs7' : seq ⟨7, by omega⟩ = j1.1 := hs7
      have h7 : seq ⟨7, by omega⟩ < 7 := by rw [hs7']; exact j1.2
      change (if h : seq ⟨7, by omega⟩ < 7 then C.f ⟨seq ⟨7, by omega⟩, h⟩ else x) = C.f j1
      rw [dif_pos h7]; congr 1; exact Fin.ext hs7'
    have hB_verts : ∀ t, B.f t ∈ C.verts ∨ B.f t = x := fun t => by
      dsimp [B]; split_ifs with h
      · exact Or.inl (C.mem_verts.mpr ⟨_, rfl⟩)
      · exact Or.inr rfl
    exact cycle_of_path_and_Q H C hmax (le_refl 7) hq1 x hxC (C.f j1) (C.f j2)
      (fun h => hdiff_arc.1 (congrArg Fin.val (C.inj h))) B hB0 hB7 hB_verts Q hQ0 hQlast hQ_int
  rcases hj1 with h1 | h1 | h1 | h1 <;> rcases hj2 with h2 | h2 | h2 | h2
  · exact absurd (h1.trans h2.symm) hdiff_arc.1
  · exact mkB ![3, 2, 7, 4, 5, 6, 0, 1] (by decide) (by decide) (by decide) (by simpa using h2.symm) (by simpa using h1.symm)
  · exact mkB ![5, 6, 0, 7, 4, 3, 2, 1] (by decide) (by decide) (by decide) (by simpa using h2.symm) (by simpa using h1.symm)
  · exact mkB ![6, 5, 4, 3, 2, 7, 0, 1] (by decide) (by decide) (by decide) (by simpa using h2.symm) (by simpa using h1.symm)
  · exact mkB ![1, 0, 6, 5, 4, 7, 2, 3] (by decide) (by decide) (by decide) (by simpa using h2.symm) (by simpa using h1.symm)
  · exact absurd (h1.trans h2.symm) hdiff_arc.1
  · exact mkB ![5, 6, 0, 1, 2, 7, 4, 3] (by decide) (by decide) (by decide) (by simpa using h2.symm) (by simpa using h1.symm)
  · exact mkB ![6, 5, 4, 7, 0, 1, 2, 3] (by decide) (by decide) (by decide) (by simpa using h2.symm) (by simpa using h1.symm)
  · exact mkB ![1, 2, 3, 4, 7, 0, 6, 5] (by decide) (by decide) (by decide) (by simpa using h2.symm) (by simpa using h1.symm)
  · exact mkB ![3, 4, 7, 2, 1, 0, 6, 5] (by decide) (by decide) (by decide) (by simpa using h2.symm) (by simpa using h1.symm)
  · exact absurd (h1.trans h2.symm) hdiff_arc.1
  · exact absurd ⟨Or.inl h1, Or.inr h2⟩ hdiff_arc.2
  · exact mkB ![1, 0, 7, 2, 3, 4, 5, 6] (by decide) (by decide) (by decide) (by simpa using h2.symm) (by simpa using h1.symm)
  · exact mkB ![3, 2, 1, 0, 7, 4, 5, 6] (by decide) (by decide) (by decide) (by simpa using h2.symm) (by simpa using h1.symm)
  · exact absurd ⟨Or.inr h1, Or.inl h2⟩ hdiff_arc.2
  · exact absurd (h1.trans h2.symm) hdiff_arc.1

/-- No 1-tough `G' = G - z` (`10 ≤ |V|`, i.e. `9 ≤ |V'|`) with `deg(v) ≥ 3` off `{a, b}`
can have longest cycle length `ℓ ∈ {6, 7}` (unless `n' = 9, ℓ = 7, R = {a', b'}`, which makes `G` traceable). -/
private lemma oneTough_longest_6_7 (G : SimpleGraph V) [DecidableRel G.Adj]
    (h2 : IsTwoConnected G) (z a b : V) (hab : a ≠ b) (hza : G.Adj z a) (hzb : G.Adj z b)
    (hNab : G.neighborFinset z = {a, b})
    (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hn10 : 10 ≤ Fintype.card V)
    (htough : IsOneTough (G.induce {v : V | v ≠ z}))
    {ℓ : ℕ} (C : CycleVec (G.induce {v : V | v ≠ z}) ℓ)
    (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec (G.induce {v : V | v ≠ z}) ℓ'))
    (hℓ67 : ℓ = 6 ∨ ℓ = 7) : IsTraceable G := by
  set G' := G.induce {v : V | v ≠ z}
  have hcardV' : 9 ≤ Fintype.card ({v : V | v ≠ z} : Set V) := by
    rw [Fintype.card_of_subtype (Finset.univ.erase z) (by simp),
      Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]; omega
  have hmin2 := delZ_min_deg_two G h2 (by omega) z hrest
  have h2' := isTwoConnected_of_isOneTough G' htough (by omega) hmin2
  have hℓ_pos : 0 < ℓ := by rcases hℓ67 with rfl | rfl <;> omega
  let R := Finset.univ \ C.verts
  have hR2 : 2 ≤ R.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, C.card_verts]
    rcases hℓ67 with rfl | rfl <;> omega
  by_cases hedge : ∃ x ∈ R, ∃ y ∈ R, G'.Adj x y
  · exfalso
    obtain ⟨x, hxR, y, hyR, hxy⟩ := hedge
    let K := R.filter (fun w => ReachIn G' R x w)
    have hxK : x ∈ K := Finset.mem_filter.mpr ⟨hxR, rIn_refl G' R hxR⟩
    have hyK : y ∈ K := Finset.mem_filter.mpr ⟨hyR, rIn_step G' R hxR hyR hxy⟩
    have hK2 : 2 ≤ K.card := by
      have hsub : ({x, y} : Finset _) ⊆ K := fun w hw => by
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact hxK
        · rw [Finset.mem_singleton.mp hw']; exact hyK
      exact (Finset.card_pair hxy.ne).symm.trans_le (Finset.card_le_card hsub)
    let A := K.filter (fun w => ∃ c ∈ C.verts, G'.Adj w c)
    have hA2 : 2 ≤ A.card := twoConn_attach_card_ge_two h2' C hxR hK2
    obtain ⟨u, huA⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    obtain ⟨c1, hc1C, huc1⟩ := (Finset.mem_filter.mp huA).2
    have hnot_all_c1 : ∃ v ∈ A, ∃ c2 ∈ C.verts, c2 ≠ c1 ∧ G'.Adj v c2 := by
      by_contra hall; push Not at hall
      have hC_ne : (C.verts.erase c1).Nonempty := Finset.card_pos.mp (by
        have := C.hm; rw [Finset.card_erase_of_mem hc1C, C.card_verts]; omega)
      obtain ⟨c0, hc0⟩ := hC_ne
      have hc0C : c0 ∈ C.verts := (Finset.mem_erase.mp hc0).2
      have hc01 : c0 ≠ c1 := (Finset.mem_erase.mp hc0).1
      obtain ⟨p, hp⟩ := (h2'.2 c1).2 x
        (Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hxR).2 (h ▸ hc1C), Finset.mem_univ x⟩)
        c0 (Finset.mem_erase.mpr ⟨hc01, Finset.mem_univ c0⟩)
      have hstay : ∀ {w1 w2 : ({v : V | v ≠ z} : Set V)} (q : G'.Walk w1 w2),
          w1 ∈ K → (∀ t ∈ q.support, t ≠ c1) → w2 ∈ K := by
        intro w1 w2 q; induction q with
        | nil => intro hw1 _; exact hw1
        | @cons a1 a2 _ hadj rest ih =>
          intro ha1 hne
          have ha2_ne : a2 ≠ c1 := hne a2 (List.mem_cons_of_mem _ (Walk.start_mem_support rest))
          have ha2R : a2 ∈ R := by
            by_contra ha2C
            have ha2inC : a2 ∈ C.verts := by
              by_contra hnot; exact ha2C (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
            have ha1A : a1 ∈ A := Finset.mem_filter.mpr ⟨ha1, a2, ha2inC, hadj⟩
            exact hall a1 ha1A a2 ha2inC ha2_ne hadj
          have ha2K : a2 ∈ K := Finset.mem_filter.mpr ⟨ha2R,
            rIn_trans G' R (Finset.mem_filter.mp ha1).2 (rIn_step G' R (Finset.mem_filter.mp ha1).1 ha2R hadj)⟩
          exact ih ha2K (fun t ht => hne t (List.mem_cons_of_mem _ ht))
      have hc0K : c0 ∈ K := hstay p hxK (fun t ht => (Finset.mem_erase.mp (hp t ht)).1)
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hc0K).1).2 hc0C
    obtain ⟨v', hv'A, c2, hc2C, hc21, hv'c2⟩ := hnot_all_c1
    have hpair : ∃ u1 ∈ A, ∃ v1 ∈ A, u1 ≠ v1 ∧
        ∃ d1 ∈ C.verts, ∃ d2 ∈ C.verts, d1 ≠ d2 ∧ G'.Adj u1 d1 ∧ G'.Adj v1 d2 := by
      by_cases huv' : u = v'
      · obtain ⟨w, hwE⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem huA]; omega : 0 < (A.erase u).card)
        have hwu : w ≠ u := (Finset.mem_erase.mp hwE).1
        have hwA : w ∈ A := (Finset.mem_erase.mp hwE).2
        obtain ⟨c3, hc3C, hwc3⟩ := (Finset.mem_filter.mp hwA).2
        by_cases hc31 : c3 = c1
        · exact ⟨v', hv'A, w, hwA, huv' ▸ hwu.symm, c2, hc2C, c3, hc3C, fun h => hc21 (hc31 ▸ h), hv'c2, hwc3⟩
        · exact ⟨u, huA, w, hwA, hwu.symm, c1, hc1C, c3, hc3C, fun h => hc31 h.symm, huc1, hwc3⟩
      · exact ⟨u, huA, v', hv'A, huv', c1, hc1C, c2, hc2C, hc21.symm, huc1, hv'c2⟩
    obtain ⟨u1, hu1A, v1, hv1A, hu1v1, d1, hd1C, d2, hd2C, hd12, hu1d1, hv1d2⟩ := hpair
    have hr_uv : ReachIn G' R u1 v1 :=
      rIn_trans G' R (rIn_symm G' R (Finset.mem_filter.mp (Finset.mem_filter.mp hu1A).1).2)
        (Finset.mem_filter.mp (Finset.mem_filter.mp hv1A).1).2
    obtain ⟨p, P, hP0, hPlast, hPR⟩ := reachIn_to_pathVec hr_uv
    have hp1 : 1 ≤ p := by
      by_contra hp0; have hpz : p = 0 := by omega
      subst hpz; exact hu1v1 (hP0.symm.trans (by simpa [Fin.last] using hPlast))
    obtain ⟨i1, rfl⟩ := (CycleVec.mem_verts C).mp hd1C
    obtain ⟨i2, rfl⟩ := (CycleVec.mem_verts C).mp hd2C
    have hi12 : i1 ≠ i2 := fun h => hd12 (congrArg C.f h)
    have hP0' : G'.Adj (P.f 0) (C.f i1) := hP0.symm ▸ hu1d1
    have hPlast' : G'.Adj (P.f (Fin.last p)) (C.f i2) := hPlast.symm ▸ hv1d2
    have hPR' : ∀ t, P.f t ∉ C.verts := fun t => (Finset.mem_sdiff.mp (hPR t)).2
    have hdist12 := longest_cycle_path_dist_ge C hmax P hPR' i1 i2 hi12 hP0' hPlast'
    have h2m := two_mul_cycDist_le i1.2 i2.2
    have hdist3 : cycDistU ℓ i1.1 i2.1 = 3 := by omega
    -- No vertex in K can attach to C.f j for j ∉ {i1, i2}
    have hK_no_other : ∀ w ∈ K, ∀ j : Fin ℓ, G'.Adj w (C.f j) → j = i1 ∨ j = i2 := by
      intro w hwK j hwj
      by_contra hnot; push Not at hnot
      have hji1 : j ≠ i1 := hnot.1
      have hji2 : j ≠ i2 := hnot.2
      have hd1j : (w = u1 → 2 ≤ cycDistU ℓ i1.1 j.1) ∧ (w ≠ u1 → 3 ≤ cycDistU ℓ i1.1 j.1) := by
        constructor
        · intro hwu
          have hu1_notC : u1 ∉ C.verts := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu1A).1).1).2
          exact longest_cycle_same_out_dist_ge2 C hmax hu1_notC hji1.symm hu1d1 (hwu ▸ hwj)
        · intro hwu
          have hr_uw : ReachIn G' R u1 w :=
            rIn_trans G' R (rIn_symm G' R (Finset.mem_filter.mp (Finset.mem_filter.mp hu1A).1).2)
              (Finset.mem_filter.mp hwK).2
          obtain ⟨p', P', hP'0, hP'last, hP'R⟩ := reachIn_to_pathVec hr_uw
          have hp'1 : 1 ≤ p' := by
            by_contra hp0; have hpz : p' = 0 := by omega
            subst hpz; exact hwu (hP'last.symm.trans (by simpa [Fin.last] using hP'0))
          have h := longest_cycle_path_dist_ge C hmax P' (fun t => (Finset.mem_sdiff.mp (hP'R t)).2)
            i1 j hji1.symm (hP'0.symm ▸ hu1d1) (hP'last.symm ▸ hwj)
          omega
      have hd2j : (w = v1 → 2 ≤ cycDistU ℓ j.1 i2.1) ∧ (w ≠ v1 → 3 ≤ cycDistU ℓ j.1 i2.1) := by
        constructor
        · intro hwv
          have hv1_notC : v1 ∉ C.verts := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv1A).1).1).2
          exact longest_cycle_same_out_dist_ge2 C hmax hv1_notC hji2 (hwv ▸ hwj) hv1d2
        · intro hwv
          have hr_wv : ReachIn G' R w v1 :=
            rIn_trans G' R (rIn_symm G' R (Finset.mem_filter.mp hwK).2)
              (Finset.mem_filter.mp (Finset.mem_filter.mp hv1A).1).2
          obtain ⟨p', P', hP'0, hP'last, hP'R⟩ := reachIn_to_pathVec hr_wv
          have hp'1 : 1 ≤ p' := by
            by_contra hp0; have hpz : p' = 0 := by omega
            subst hpz; exact hwv (hP'0.symm.trans (by simpa [Fin.last] using hP'last))
          have h := longest_cycle_path_dist_ge C hmax P' (fun t => (Finset.mem_sdiff.mp (hP'R t)).2)
            j i2 hji2 (hP'0.symm ▸ hwj) (hP'last.symm ▸ hv1d2)
          omega
      have hwu_or : 3 ≤ cycDistU ℓ i1.1 j.1 ∨ (w = u1 ∧ 2 ≤ cycDistU ℓ i1.1 j.1) := by
        by_cases h : w = u1
        · exact Or.inr ⟨h, hd1j.1 h⟩
        · exact Or.inl (hd1j.2 h)
      have hwv_or : 3 ≤ cycDistU ℓ j.1 i2.1 ∨ (w = v1 ∧ 2 ≤ cycDistU ℓ j.1 i2.1) := by
        by_cases h : w = v1
        · exact Or.inr ⟨h, hd2j.1 h⟩
        · exact Or.inl (hd2j.2 h)
      rcases hwu_or with h3a | ⟨hwu_eq, h2a⟩ <;> rcases hwv_or with h3b | ⟨hwv_eq, h2b⟩
      · rcases hℓ67 with rfl | rfl
        · exact ((by decide : ∀ i1 i2 j : Fin 6, cycDistU 6 i1.1 i2.1 = 3 →
            3 ≤ cycDistU 6 i1.1 j.1 → 3 ≤ cycDistU 6 j.1 i2.1 → False)) i1 i2 j hdist3 h3a h3b
        · exact ((by decide : ∀ i1 i2 j : Fin 7, cycDistU 7 i1.1 i2.1 = 3 →
            3 ≤ cycDistU 7 i1.1 j.1 → 3 ≤ cycDistU 7 j.1 i2.1 → False)) i1 i2 j hdist3 h3a h3b
      · rcases hℓ67 with rfl | rfl
        · exact ((by decide : ∀ i1 i2 j : Fin 6, j ≠ i2 → cycDistU 6 i1.1 i2.1 = 3 →
            3 ≤ cycDistU 6 i1.1 j.1 → 2 ≤ cycDistU 6 j.1 i2.1 → False)) i1 i2 j hji2 hdist3 h3a h2b
        · exact ((by decide : ∀ i1 i2 j : Fin 7, j ≠ i2 → cycDistU 7 i1.1 i2.1 = 3 →
            3 ≤ cycDistU 7 i1.1 j.1 → 2 ≤ cycDistU 7 j.1 i2.1 → False)) i1 i2 j hji2 hdist3 h3a h2b
      · rcases hℓ67 with rfl | rfl
        · exact ((by decide : ∀ i1 i2 j : Fin 6, j ≠ i1 → cycDistU 6 i1.1 i2.1 = 3 →
            2 ≤ cycDistU 6 i1.1 j.1 → 3 ≤ cycDistU 6 j.1 i2.1 → False)) i1 i2 j hji1 hdist3 h2a h3b
        · exact ((by decide : ∀ i1 i2 j : Fin 7, j ≠ i1 → cycDistU 7 i1.1 i2.1 = 3 →
            2 ≤ cycDistU 7 i1.1 j.1 → 3 ≤ cycDistU 7 j.1 i2.1 → False)) i1 i2 j hji1 hdist3 h2a h3b
      · exact hu1v1 (hwu_eq.symm.trans hwv_eq)
    -- Separate G' \ {C.f i1, C.f i2} into Arc1-reach, Arc2-reach, and K
    let S : Finset ({v : V | v ≠ z} : Set V) := {C.f i1, C.f i2}
    have hSne : S.Nonempty := Finset.insert_nonempty _ _
    have hScard : S.card = 2 := Finset.card_pair (fun h => hi12 (C.inj h))
    let S_ok := Finset.univ \ S
    let Arc1 := Finset.univ.filter (fun j : Fin ℓ =>
      0 < (j.1 + ℓ - i1.1) % ℓ ∧ (j.1 + ℓ - i1.1) % ℓ < (i2.1 + ℓ - i1.1) % ℓ)
    let Arc2 := Finset.univ.filter (fun j : Fin ℓ =>
      (i2.1 + ℓ - i1.1) % ℓ < (j.1 + ℓ - i1.1) % ℓ)
    have hArc1_ne : Arc1.Nonempty := by
      let j : Fin ℓ := ⟨(i1.1 + 1) % ℓ, Nat.mod_lt _ hℓ_pos⟩
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      dsimp [j]; rcases hℓ67 with rfl | rfl
      · exact ((by decide : ∀ i1 i2 : Fin 6, cycDistU 6 i1.1 i2.1 = 3 →
          0 < ((i1.1 + 1) % 6 + 6 - i1.1) % 6 ∧ ((i1.1 + 1) % 6 + 6 - i1.1) % 6 < (i2.1 + 6 - i1.1) % 6)) i1 i2 hdist3
      · exact ((by decide : ∀ i1 i2 : Fin 7, cycDistU 7 i1.1 i2.1 = 3 →
          0 < ((i1.1 + 1) % 7 + 7 - i1.1) % 7 ∧ ((i1.1 + 1) % 7 + 7 - i1.1) % 7 < (i2.1 + 7 - i1.1) % 7)) i1 i2 hdist3
    have hArc2_ne : Arc2.Nonempty := by
      let j : Fin ℓ := ⟨(i2.1 + 1) % ℓ, Nat.mod_lt _ hℓ_pos⟩
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      dsimp [j]; rcases hℓ67 with rfl | rfl
      · exact ((by decide : ∀ i1 i2 : Fin 6, cycDistU 6 i1.1 i2.1 = 3 →
          (i2.1 + 6 - i1.1) % 6 < ((i2.1 + 1) % 6 + 6 - i1.1) % 6)) i1 i2 hdist3
      · exact ((by decide : ∀ i1 i2 : Fin 7, cycDistU 7 i1.1 i2.1 = 3 →
          (i2.1 + 7 - i1.1) % 7 < ((i2.1 + 1) % 7 + 7 - i1.1) % 7)) i1 i2 hdist3
    let A1_v := Arc1.image C.f
    let A2_v := Arc2.image C.f
    let P1 := S_ok.filter (fun w => ∃ a0 ∈ A1_v, ReachIn G' S_ok a0 w)
    let P2 := S_ok.filter (fun w => ∃ a0 ∈ A2_v, ReachIn G' S_ok a0 w)
    have hA1_sub_Sok : A1_v ⊆ S_ok := fun w hw => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
      have h12 := (Finset.mem_filter.mp hj).2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hS => ?_⟩
      rcases Finset.mem_insert.mp hS with h | h
      · have heq := congrArg Fin.val (C.inj h); rw [heq] at h12; simp at h12
      · have heq := congrArg Fin.val (C.inj (Finset.mem_singleton.mp h)); rw [heq] at h12; omega
    have hA2_sub_Sok : A2_v ⊆ S_ok := fun w hw => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
      have h2 := (Finset.mem_filter.mp hj).2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hS => ?_⟩
      rcases Finset.mem_insert.mp hS with h | h
      · have heq := congrArg Fin.val (C.inj h); rw [heq] at h2; simp at h2
      · have heq := congrArg Fin.val (C.inj (Finset.mem_singleton.mp h)); rw [heq] at h2; omega
    have hP1_ne : P1.Nonempty := by
      obtain ⟨j, hj⟩ := hArc1_ne
      have hmem : C.f j ∈ A1_v := Finset.mem_image.mpr ⟨j, hj, rfl⟩
      exact ⟨C.f j, Finset.mem_filter.mpr ⟨hA1_sub_Sok hmem, C.f j, hmem, rIn_refl G' S_ok (hA1_sub_Sok hmem)⟩⟩
    have hP2_ne : P2.Nonempty := by
      obtain ⟨j, hj⟩ := hArc2_ne
      have hmem : C.f j ∈ A2_v := Finset.mem_image.mpr ⟨j, hj, rfl⟩
      exact ⟨C.f j, Finset.mem_filter.mpr ⟨hA2_sub_Sok hmem, C.f j, hmem, rIn_refl G' S_ok (hA2_sub_Sok hmem)⟩⟩
    have hK_not_reach : ∀ w ∈ K, ∀ a0 ∈ A1_v ∪ A2_v, ¬ ReachIn G' S_ok a0 w := by
      intro w hwK a0 ha0 hreach
      obtain ⟨L, PL, hPL0, hPLL, hPLS⟩ := reachIn_to_pathVec (rIn_symm G' S_ok hreach)
      -- First vertex of PL in C.verts:
      let T := Finset.univ.filter (fun t : Fin (L + 1) => PL.f t ∈ C.verts)
      have ha0_C : a0 ∈ C.verts := by
        rcases Finset.mem_union.mp ha0 with h1 | h2
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h1; exact C.mem_verts.mpr ⟨j, rfl⟩
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h2; exact C.mem_verts.mpr ⟨j, rfl⟩
      have hL_T : Fin.last L ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPLL.symm ▸ ha0_C⟩
      let t0 := T.min' ⟨Fin.last L, hL_T⟩
      have ht0_spec := Finset.mem_filter.mp (T.min'_mem ⟨Fin.last L, hL_T⟩)
      have ht0_pos : 0 < t0.1 := by
        by_contra h0
        have h0' : t0.1 = 0 := Nat.eq_zero_of_not_pos h0
        have hz : t0 = 0 := Fin.ext h0'
        have hC : PL.f t0 ∈ C.verts := ht0_spec.2
        rw [hz, hPL0] at hC
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hwK).1).2 hC
      let prev := PL.f ⟨t0.1 - 1, by omega⟩
      have hprev_notC : prev ∉ C.verts := fun hC => by
        have hlt := T.min'_le ⟨t0.1 - 1, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC⟩)
        have : t0.1 ≤ t0.1 - 1 := hlt
        omega
      have hprev_R : prev ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hprev_notC⟩
      have hr_w_prev : ReachIn G' R w prev := by
        have hpr := pathVec_prefix_reachIn PL (t0.1 - 1) (by omega) R (fun t ht => by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hC => ?_⟩
          have hle := T.min'_le t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC⟩)
          have : t0.1 ≤ t.1 := hle
          omega)
        rwa [hPL0] at hpr
      have hprev_K : prev ∈ K := Finset.mem_filter.mpr ⟨hprev_R,
        rIn_trans G' R (Finset.mem_filter.mp hwK).2 hr_w_prev⟩
      have hadj_prev_t0 : G'.Adj prev (PL.f t0) := by
        have := PL.adj ⟨t0.1 - 1, by omega⟩
        rwa [show (⟨t0.1 - 1, by omega⟩ : Fin L).castSucc = ⟨t0.1 - 1, by omega⟩ from rfl,
          show (⟨t0.1 - 1, by omega⟩ : Fin L).succ = t0 from Fin.ext (by simp; omega)] at this
      obtain ⟨j, hj⟩ := (CycleVec.mem_verts C).mp ht0_spec.2
      have hj_eq := hK_no_other prev hprev_K j (hj.symm ▸ hadj_prev_t0)
      have ht0_S : PL.f t0 ∈ S_ok := hPLS t0
      have ht0_notS : PL.f t0 ∉ S := (Finset.mem_sdiff.mp ht0_S).2
      rcases hj_eq with rfl | rfl
      · exact ht0_notS (hj.symm ▸ Finset.mem_insert_self _ _)
      · exact ht0_notS (hj.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hP12_disj : Disjoint P1 P2 := Finset.disjoint_left.mpr fun w hw1 hw2 => by
      obtain ⟨a1, ha1, hr1⟩ := (Finset.mem_filter.mp hw1).2
      obtain ⟨a2, ha2, hr2⟩ := (Finset.mem_filter.mp hw2).2
      have hr12 : ReachIn G' S_ok a1 a2 := rIn_trans G' S_ok hr1 (rIn_symm G' S_ok hr2)
      have ha1C : a1 ∈ C.verts := by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha1; exact C.mem_verts.mpr ⟨j, rfl⟩
      have ha2C : a2 ∈ C.verts := by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha2; exact C.mem_verts.mpr ⟨j, rfl⟩
      have ha2_notA1 : a2 ∉ A1_v := fun h => by
        obtain ⟨j1, hj1, hje1⟩ := Finset.mem_image.mp h
        obtain ⟨j2, hj2, hje2⟩ := Finset.mem_image.mp ha2
        have heq := congrArg Fin.val (C.inj (hje1.trans hje2.symm))
        have h1 := (Finset.mem_filter.mp hj1).2; have h2 := (Finset.mem_filter.mp hj2).2
        rw [heq] at h1; omega
      obtain ⟨q, Q, hq1, hQ0, hQL_C, hQL_notA1, hQS, hQint⟩ :=
        minimal_bridge_of_walk G' C A1_v S_ok a1 a2 ha1 ha1C ha2C ha2_notA1 hr12
      obtain ⟨j1, hj1, hj1_eq⟩ := Finset.mem_image.mp hQ0
      obtain ⟨j2, hj2_eq⟩ := (CycleVec.mem_verts C).mp hQL_C
      have hj2_notS : C.f j2 ∉ S := (Finset.mem_sdiff.mp (by rw [hj2_eq]; exact hQS (Fin.last q))).2
      have hj1_bd := (Finset.mem_filter.mp hj1).2
      have hj2_bd : (i2.1 + ℓ - i1.1) % ℓ < (j2.1 + ℓ - i1.1) % ℓ := by
        have hne1 : j2 ≠ i1 := fun h => hj2_notS (h ▸ Finset.mem_insert_self _ _)
        have hne2 : j2 ≠ i2 := fun h => hj2_notS (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hnot1 : j2 ∉ Arc1 := fun h => hQL_notA1 (hj2_eq.symm ▸ Finset.mem_image.mpr ⟨j2, h, rfl⟩)
        simp only [Arc1, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hnot1
        have hj2_ne0 : (j2.1 + ℓ - i1.1) % ℓ ≠ 0 := fun hz =>
          hne1 (Fin.ext ((sub_add_mod_eq_zero_iff i1.1 j2.1 ℓ i1.2 j2.2).mp hz))
        have hj2_ne2 : (j2.1 + ℓ - i1.1) % ℓ ≠ (i2.1 + ℓ - i1.1) % ℓ := fun he =>
          hne2 (Fin.ext ((sub_add_mod_inj i1.1 j2.1 i2.1 ℓ i1.2 j2.2 i2.2).mp he))
        have hle := hnot1 (Nat.pos_of_ne_zero hj2_ne0)
        omega
      have hQ_disj_P : ∀ t : Fin (q + 1), t.1 ≠ 0 → t.1 ≠ q → Q.f t ∉ C.verts ∧ ∀ s, Q.f t ≠ P.f s := by
        intro t ht0 htq
        refine ⟨hQint t ht0 htq, fun s hqs => ?_⟩
        have hpr_Ps : ReachIn G' R u1 (P.f s) := by
          have hp := pathVec_prefix_reachIn P s.1 (Nat.le_of_lt_succ s.2) R
            (fun u _ => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hPR' u⟩)
          rwa [hP0] at hp
        have hPs_K : P.f s ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hPR' s⟩,
          rIn_trans G' R (Finset.mem_filter.mp (Finset.mem_filter.mp hu1A).1).2 hpr_Ps⟩
        have h1 : ReachIn G' S_ok (C.f j1) (Q.f t) := by
          have hp := pathVec_prefix_reachIn Q t.1 (Nat.le_of_lt_succ t.2) S_ok (fun u _ => hQS u)
          rwa [← hj1_eq] at hp
        have ha1_j1 : C.f j1 ∈ A1_v := Finset.mem_image.mpr ⟨j1, hj1, rfl⟩
        exact hK_not_reach (P.f s) hPs_K (C.f j1) (Finset.mem_union_left _ ha1_j1)
          (by rw [← hqs]; exact h1)
      exact cycle67_no_cross_path G' hℓ67 C hmax hp1 P hPR' i1 i2 hi12 hP0' hPlast'
        hq1 Q hQ_disj_P j1 j2 hj1_eq.symm hj2_eq.symm hj1_bd hj2_bd
    let parts : Fin S.card → Finset ({v : V | v ≠ z} : Set V) := fun idx =>
      if idx.1 = 0 then P1 else P2
    refine not_oneTough_of_closed_parts G' htough S hSne parts
      (fun idx => by dsimp [parts]; split_ifs <;> assumption)
      (fun idx => Finset.disjoint_left.mpr fun w hwS hwP => by
        dsimp [parts] at hwP; split_ifs at hwP
        · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hwP).1).2 hwS
        · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hwP).1).2 hwS)
      (fun idx1 idx2 hne => by
        have h01 : (idx1.1 = 0 ∧ idx2.1 = 1) ∨ (idx1.1 = 1 ∧ idx2.1 = 0) := by
          have h1 := idx1.2; have h2 := idx2.2; have hne' : idx1.1 ≠ idx2.1 := fun h => hne (Fin.ext h)
          omega
        dsimp [parts]
        rcases h01 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [h1, h2, hP12_disj]
        · simp [h1, h2, hP12_disj.symm])
      (fun idx v hv w hvw => by
        by_cases hwS : w ∈ S
        · exact Or.inl hwS
        · right
          have hwSok : w ∈ S_ok := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwS⟩
          dsimp [parts] at hv ⊢; split_ifs at hv ⊢
          · obtain ⟨a0, ha0, hra⟩ := (Finset.mem_filter.mp hv).2
            exact Finset.mem_filter.mpr ⟨hwSok, a0, ha0,
              rIn_trans G' S_ok hra (rIn_step G' S_ok (Finset.mem_filter.mp hv).1 hwSok hvw)⟩
          · obtain ⟨a0, ha0, hra⟩ := (Finset.mem_filter.mp hv).2
            exact Finset.mem_filter.mpr ⟨hwSok, a0, ha0,
              rIn_trans G' S_ok hra (rIn_step G' S_ok (Finset.mem_filter.mp hv).1 hwSok hvw)⟩)
      ⟨u1, fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu1A).1).1).2
        (by rcases Finset.mem_insert.mp h with h1 | h2
            · rw [h1]; exact C.mem_verts.mpr ⟨i1, rfl⟩
            · rw [Finset.mem_singleton.mp h2]; exact C.mem_verts.mpr ⟨i2, rfl⟩),
       fun idx hu => by
         dsimp [parts] at hu; split_ifs at hu
         · obtain ⟨a0, ha0, hra⟩ := (Finset.mem_filter.mp hu).2
           exact hK_not_reach u1 (Finset.mem_filter.mp hu1A).1 a0 (Finset.mem_union_left _ ha0) hra
         · obtain ⟨a0, ha0, hra⟩ := (Finset.mem_filter.mp hu).2
           exact hK_not_reach u1 (Finset.mem_filter.mp hu1A).1 a0 (Finset.mem_union_right _ ha0) hra⟩
  · -- `R` is independent
    push Not at hedge
    by_cases hex_other : ∃ x ∈ R, x.1 ≠ a ∧ x.1 ≠ b
    · exfalso
      obtain ⟨x, hxR, hxa, hxb⟩ := hex_other
      have hdx : 3 ≤ G'.degree x := by
        refine delZ_deg_ge_three_of_not_adj_z G z hrest ?_
        intro hzx
        have hmem : x.1 ∈ ({a, b} : Finset V) := hNab ▸ (G.mem_neighborFinset z x.1).mpr hzx
        rcases Finset.mem_insert.mp hmem with h | h
        · exact hxa h
        · exact hxb (Finset.mem_singleton.mp h)
      let I0 : Finset (Fin ℓ) := Finset.univ.filter (fun i => G'.Adj x (C.f i))
      have hI0_img : I0.image C.f = G'.neighborFinset x := by
        ext w; simp only [I0, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          G'.mem_neighborFinset]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hxw
          by_cases hwC : w ∈ C.verts
          · obtain ⟨i, hi⟩ := (CycleVec.mem_verts C).mp hwC; exact ⟨i, hi.symm ▸ hxw, hi⟩
          · exfalso; exact hedge x hxR w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwC⟩) hxw
      have hI0_card3 : 3 ≤ I0.card := by
        rw [← Finset.card_image_of_injective I0 C.inj, hI0_img, G'.card_neighborFinset_eq_degree]
        exact hdx
      have hI0_le3 : I0.card ≤ 3 := by
        let J0 := I0.image nextIdx
        have hdisj : Disjoint I0 J0 := Finset.disjoint_left.mpr fun i hiI hiJ => by
          obtain ⟨j, hjI, hij⟩ := Finset.mem_image.mp hiJ
          have hne_ji : j ≠ i := fun h => by
            subst h; have := congrArg Fin.val hij; dsimp [nextIdx] at this
            by_cases hjL : j.1 + 1 < ℓ
            · rw [Nat.mod_eq_of_lt hjL] at this; omega
            · rw [show j.1 + 1 = ℓ by omega, Nat.mod_self] at this; omega
          have hdist := longest_cycle_same_out_dist_ge2 C hmax (Finset.mem_sdiff.mp hxR).2
            hne_ji (Finset.mem_filter.mp hjI).2 (Finset.mem_filter.mp hiI).2
          have hij_val : i.1 = (j.1 + 1) % ℓ := congrArg Fin.val hij.symm
          have hd1 : cycDistU ℓ j.1 i.1 = 1 := by
            dsimp [cycDistU]; rw [hij_val]
            by_cases hjL : j.1 + 1 < ℓ
            · rw [Nat.mod_eq_of_lt hjL, show j.1 + ℓ - (j.1 + 1) = ℓ - 1 by omega,
                Nat.mod_eq_of_lt (by omega), show j.1 + 1 + ℓ - j.1 = ℓ + 1 by omega,
                show (ℓ + 1) % ℓ = 1 by rw [show ℓ + 1 = 1 + ℓ by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]
              omega
            · have hj_eq : j.1 = ℓ - 1 := by omega
              rw [hj_eq, show ℓ - 1 + 1 = ℓ by omega, Nat.mod_self,
                show ℓ - 1 + ℓ - 0 = 2 * ℓ - 1 by omega,
                show 2 * ℓ - 1 = (ℓ - 1) + ℓ by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
                show 0 + ℓ - (ℓ - 1) = 1 by omega, Nat.mod_eq_of_lt (by omega)]
              omega
          omega
        have hJ_card : J0.card = I0.card := Finset.card_image_of_injective I0 (fun a b hab => by
          have := congrArg Fin.val hab; dsimp [nextIdx] at this
          by_cases ha : a.1 + 1 < ℓ <;> by_cases hb : b.1 + 1 < ℓ
          · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this; exact Fin.ext (by omega)
          · rw [Nat.mod_eq_of_lt ha, show b.1 + 1 = ℓ by omega, Nat.mod_self] at this; omega
          · rw [show a.1 + 1 = ℓ by omega, Nat.mod_self, Nat.mod_eq_of_lt hb] at this; omega
          · exact Fin.ext (by omega))
        have hunion : (I0 ∪ J0).card ≤ Fintype.card (Fin ℓ) := by
          rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _)
        rw [Finset.card_union_of_disjoint hdisj, hJ_card, Fintype.card_fin] at hunion
        rcases hℓ67 with rfl | rfl <;> omega
      have hI0_eq3 : I0.card = 3 := by omega
      -- Normalize C by rotating so x is adjacent to {0, 2, 4}:
      obtain ⟨i0, hi0⟩ := Finset.card_pos.mp (by omega : 0 < I0.card)
      let C0 := C.rotate i0
      let I1 : Finset (Fin ℓ) := Finset.univ.filter (fun i => G'.Adj x (C0.f i))
      have hxC0 : x ∉ C0.verts := fun h => by
        obtain ⟨k, hk⟩ := (CycleVec.mem_verts C0).mp h
        exact (Finset.mem_sdiff.mp hxR).2 (C.mem_verts.mpr ⟨_, hk⟩)
      have h0_I1 : ⟨0, hℓ_pos⟩ ∈ I1 := by
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        change G'.Adj x (C.f ⟨(i0.1 + 0) % ℓ, _⟩)
        rw [show (⟨(i0.1 + 0) % ℓ, Nat.mod_lt _ hℓ_pos⟩ : Fin ℓ) = i0 from
          Fin.ext (by simp [Nat.mod_eq_of_lt i0.2])]
        exact (Finset.mem_filter.mp hi0).2
      have hI1_card : I1.card = 3 := by
        have himg : I1.image C0.f = G'.neighborFinset x := by
          ext w; simp only [I1, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            G'.mem_neighborFinset]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact hi
          · intro hxw
            have hwC0 : w ∈ C0.verts := by
              have hwC : w ∈ C.verts := by
                by_contra hnc; exact hedge x hxR w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hnc⟩) hxw
              obtain ⟨k, hk⟩ := (CycleVec.mem_verts C).mp hwC
              refine (CycleVec.mem_verts C0).mpr ⟨⟨(k.1 + ℓ - i0.1) % ℓ, Nat.mod_lt _ hℓ_pos⟩, ?_⟩
              change C.f ⟨(i0.1 + (k.1 + ℓ - i0.1) % ℓ) % ℓ, _⟩ = w
              rw [← hk]; congr 1; exact Fin.ext (add_sub_add_mod_self i0.1 k.1 ℓ i0.2 k.2)
            obtain ⟨i, hi⟩ := (CycleVec.mem_verts C0).mp hwC0; exact ⟨i, hi.symm ▸ hxw, hi⟩
        rw [← Finset.card_image_of_injective I1 C0.inj, himg, ← hI0_img,
          Finset.card_image_of_injective I0 C.inj]
        exact hI0_eq3
      have hI1_dist : ∀ i ∈ I1, ∀ j ∈ I1, i ≠ j → 2 ≤ cycDistU ℓ i.1 j.1 := fun i hi j hj hij =>
        longest_cycle_same_out_dist_ge2 C0 hmax hxC0 hij (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
      obtain ⟨j1, hj1_E⟩ := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem h0_I1, hI1_card]; omega : 0 < (I1.erase ⟨0, hℓ_pos⟩).card)
      obtain ⟨j2, hj2_E⟩ := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem hj1_E, Finset.card_erase_of_mem h0_I1, hI1_card]; omega :
          0 < ((I1.erase ⟨0, hℓ_pos⟩).erase j1).card)
      have hj1_I1 : j1 ∈ I1 := (Finset.mem_erase.mp hj1_E).2
      have hj1_ne0 : j1 ≠ ⟨0, hℓ_pos⟩ := (Finset.mem_erase.mp hj1_E).1
      have hj2_I1 : j2 ∈ I1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj2_E).2).2
      have hj2_ne0 : j2 ≠ ⟨0, hℓ_pos⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj2_E).2).1
      have hj2_ne1 : j2 ≠ j1 := (Finset.mem_erase.mp hj2_E).1
      have hd01 := hI1_dist ⟨0, hℓ_pos⟩ h0_I1 j1 hj1_I1 hj1_ne0.symm
      have hd02 := hI1_dist ⟨0, hℓ_pos⟩ h0_I1 j2 hj2_I1 hj2_ne0.symm
      have hd12 := hI1_dist j1 hj1_I1 j2 hj2_I1 hj2_ne1.symm
      have hrot_ex : ∃ r : Fin ℓ,
          G'.Adj x ((C0.rotate r).f ⟨0, hℓ_pos⟩) ∧
          G'.Adj x ((C0.rotate r).f ⟨2, by omega⟩) ∧
          G'.Adj x ((C0.rotate r).f ⟨4, by omega⟩) := by
        have hI1_0 := (Finset.mem_filter.mp h0_I1).2
        have hI1_1 := (Finset.mem_filter.mp hj1_I1).2
        have hI1_2 := (Finset.mem_filter.mp hj2_I1).2
        have rot_adj : ∀ r k : Fin ℓ,
            (C0.rotate r).f k = C0.f ⟨(r.1 + k.1) % ℓ, Nat.mod_lt _ hℓ_pos⟩ := fun _ _ => rfl
        have h1lt := j1.2; have h2lt := j2.2
        rcases hℓ67 with rfl | rfl
        · have hcases6 : (j1.1 = 2 ∧ j2.1 = 4) ∨ (j2.1 = 2 ∧ j1.1 = 4) := by
            exact ((by decide : ∀ j1 j2 : Fin 6, j1 ≠ 0 → j2 ≠ 0 → j2 ≠ j1 →
              2 ≤ cycDistU 6 0 j1.1 → 2 ≤ cycDistU 6 0 j2.1 → 2 ≤ cycDistU 6 j1.1 j2.1 →
              (j1.1 = 2 ∧ j2.1 = 4) ∨ (j2.1 = 2 ∧ j1.1 = 4))) j1 j2 hj1_ne0 hj2_ne0 hj2_ne1 hd01 hd02 hd12
          refine ⟨⟨0, by omega⟩, ?_, ?_, ?_⟩
          · rw [rot_adj]; simpa [Nat.mod_eq_of_lt] using hI1_0
          · rw [rot_adj]; rcases hcases6 with ⟨h1, _⟩ | ⟨h2, _⟩
            · convert hI1_1 using 2; exact Fin.ext (by simp [h1])
            · convert hI1_2 using 2; exact Fin.ext (by simp [h2])
          · rw [rot_adj]; rcases hcases6 with ⟨_, h2⟩ | ⟨_, h1⟩
            · convert hI1_2 using 2; exact Fin.ext (by simp [h2])
            · convert hI1_1 using 2; exact Fin.ext (by simp [h1])
        · have hcases : (j1.1 = 2 ∧ j2.1 = 4) ∨ (j2.1 = 2 ∧ j1.1 = 4) ∨
              (j1.1 = 2 ∧ j2.1 = 5) ∨ (j2.1 = 2 ∧ j1.1 = 5) ∨
              (j1.1 = 3 ∧ j2.1 = 5) ∨ (j2.1 = 3 ∧ j1.1 = 5) :=
            ((by decide : ∀ j1 j2 : Fin 7, j1 ≠ 0 → j2 ≠ 0 → j2 ≠ j1 →
              2 ≤ cycDistU 7 0 j1.1 → 2 ≤ cycDistU 7 0 j2.1 → 2 ≤ cycDistU 7 j1.1 j2.1 →
              (j1.1 = 2 ∧ j2.1 = 4) ∨ (j2.1 = 2 ∧ j1.1 = 4) ∨
              (j1.1 = 2 ∧ j2.1 = 5) ∨ (j2.1 = 2 ∧ j1.1 = 5) ∨
              (j1.1 = 3 ∧ j2.1 = 5) ∨ (j2.1 = 3 ∧ j1.1 = 5))) j1 j2 hj1_ne0 hj2_ne0 hj2_ne1 hd01 hd02 hd12
          rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · refine ⟨⟨0, by omega⟩, ?_, ?_, ?_⟩
            · rw [rot_adj]; simpa using hI1_0
            · rw [rot_adj]; convert hI1_1 using 2; exact Fin.ext (by simp [h1])
            · rw [rot_adj]; convert hI1_2 using 2; exact Fin.ext (by simp [h2])
          · refine ⟨⟨0, by omega⟩, ?_, ?_, ?_⟩
            · rw [rot_adj]; simpa using hI1_0
            · rw [rot_adj]; convert hI1_2 using 2; exact Fin.ext (by simp [h1])
            · rw [rot_adj]; convert hI1_1 using 2; exact Fin.ext (by simp [h2])
          · refine ⟨⟨5, by omega⟩, ?_, ?_, ?_⟩
            · rw [rot_adj]; convert hI1_2 using 2; exact Fin.ext (by simp [h2])
            · rw [rot_adj]; convert hI1_0 using 2; exact Fin.ext (by simp)
            · rw [rot_adj]; convert hI1_1 using 2; exact Fin.ext (by simp [h1])
          · refine ⟨⟨5, by omega⟩, ?_, ?_, ?_⟩
            · rw [rot_adj]; convert hI1_1 using 2; exact Fin.ext (by simp [h2])
            · rw [rot_adj]; convert hI1_0 using 2; exact Fin.ext (by simp)
            · rw [rot_adj]; convert hI1_2 using 2; exact Fin.ext (by simp [h1])
          · refine ⟨⟨3, by omega⟩, ?_, ?_, ?_⟩
            · rw [rot_adj]; convert hI1_1 using 2; exact Fin.ext (by simp [h1])
            · rw [rot_adj]; convert hI1_2 using 2; exact Fin.ext (by simp [h2])
            · rw [rot_adj]; convert hI1_0 using 2; exact Fin.ext (by simp)
          · refine ⟨⟨3, by omega⟩, ?_, ?_, ?_⟩
            · rw [rot_adj]; convert hI1_2 using 2; exact Fin.ext (by simp [h1])
            · rw [rot_adj]; convert hI1_1 using 2; exact Fin.ext (by simp [h2])
            · rw [rot_adj]; convert hI1_0 using 2; exact Fin.ext (by simp)
      obtain ⟨r, hx0, hx2, hx4⟩ := hrot_ex
      let C1 := C0.rotate r
      have hxC1 : x ∉ C1.verts := fun h => by
        obtain ⟨k, hk⟩ := (CycleVec.mem_verts C1).mp h
        exact hxC0 (C0.mem_verts.mpr ⟨_, hk⟩)
      have hx_deg3 : G'.degree x = 3 := by
        rw [← G'.card_neighborFinset_eq_degree, ← hI0_img, Finset.card_image_of_injective I0 C.inj]; exact hI0_eq3
      let c0 := C1.f ⟨0, hℓ_pos⟩
      let c2 := C1.f ⟨2, by omega⟩
      let c4 := C1.f ⟨4, by omega⟩
      let S : Finset ({v : V | v ≠ z} : Set V) := {c0, c2, c4}
      have hSne : S.Nonempty := Finset.insert_nonempty _ _
      have hc02 : c0 ≠ c2 := fun h => by have := congrArg Fin.val (C1.inj h); dsimp at this; omega
      have hc04 : c0 ≠ c4 := fun h => by have := congrArg Fin.val (C1.inj h); dsimp at this; omega
      have hc24 : c2 ≠ c4 := fun h => by have := congrArg Fin.val (C1.inj h); dsimp at this; omega
      have hScard : S.card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hc24]
        simp [hc02, hc04]
      have hNx_eq_S : G'.neighborFinset x = S := Finset.eq_of_subset_of_card_le
        (fun w hw => by
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact (G'.mem_neighborFinset x _).mpr hx0
          · rcases Finset.mem_insert.mp hw' with rfl | hw''
            · exact (G'.mem_neighborFinset x _).mpr hx2
            · rw [Finset.mem_singleton.mp hw'']; exact (G'.mem_neighborFinset x _).mpr hx4)
        (by rw [G'.card_neighborFinset_eq_degree, hx_deg3, hScard]) |>.symm
      let S_ok := Finset.univ \ S
      let A0 : Finset ({v : V | v ≠ z} : Set V) := {C1.f ⟨1, by omega⟩}
      let A1 : Finset ({v : V | v ≠ z} : Set V) := {C1.f ⟨3, by omega⟩}
      let A2 : Finset ({v : V | v ≠ z} : Set V) :=
        (Finset.univ.filter (fun j : Fin ℓ => 5 ≤ j.1)).image C1.f
      let P0 := S_ok.filter (fun w => ∃ a0 ∈ A0, ReachIn G' S_ok a0 w)
      let P1 := S_ok.filter (fun w => ∃ a0 ∈ A1, ReachIn G' S_ok a0 w)
      let P2 := S_ok.filter (fun w => ∃ a0 ∈ A2, ReachIn G' S_ok a0 w)
      have hA0_sub : A0 ⊆ S_ok := fun w hw => by
        rw [Finset.mem_singleton.mp hw]; refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hS => ?_⟩
        rcases Finset.mem_insert.mp hS with h | h'
        · have := congrArg Fin.val (C1.inj h); dsimp at this; omega
        · rcases Finset.mem_insert.mp h' with h | h''
          · have := congrArg Fin.val (C1.inj h); dsimp at this; omega
          · have := congrArg Fin.val (C1.inj (Finset.mem_singleton.mp h'')); dsimp at this; omega
      have hA1_sub : A1 ⊆ S_ok := fun w hw => by
        rw [Finset.mem_singleton.mp hw]; refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hS => ?_⟩
        rcases Finset.mem_insert.mp hS with h | h'
        · have := congrArg Fin.val (C1.inj h); dsimp at this; omega
        · rcases Finset.mem_insert.mp h' with h | h''
          · have := congrArg Fin.val (C1.inj h); dsimp at this; omega
          · have := congrArg Fin.val (C1.inj (Finset.mem_singleton.mp h'')); dsimp at this; omega
      have hA2_sub : A2 ⊆ S_ok := fun w hw => by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
        have hj5 := (Finset.mem_filter.mp hj).2
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hS => ?_⟩
        rcases Finset.mem_insert.mp hS with h | h'
        · have := congrArg Fin.val (C1.inj h); dsimp at this; omega
        · rcases Finset.mem_insert.mp h' with h | h''
          · have := congrArg Fin.val (C1.inj h); dsimp at this; omega
          · have := congrArg Fin.val (C1.inj (Finset.mem_singleton.mp h'')); dsimp at this; omega
      have hP0_ne : P0.Nonempty := ⟨C1.f ⟨1, by omega⟩, Finset.mem_filter.mpr
        ⟨hA0_sub (Finset.mem_singleton_self _), _, Finset.mem_singleton_self _,
          rIn_refl G' S_ok (hA0_sub (Finset.mem_singleton_self _))⟩⟩
      have hP1_ne : P1.Nonempty := ⟨C1.f ⟨3, by omega⟩, Finset.mem_filter.mpr
        ⟨hA1_sub (Finset.mem_singleton_self _), _, Finset.mem_singleton_self _,
          rIn_refl G' S_ok (hA1_sub (Finset.mem_singleton_self _))⟩⟩
      have hP2_ne : P2.Nonempty := by
        have h5 : C1.f ⟨5, by omega⟩ ∈ A2 := Finset.mem_image.mpr
          ⟨⟨5, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
        exact ⟨C1.f ⟨5, by omega⟩, Finset.mem_filter.mpr ⟨hA2_sub h5, _, h5, rIn_refl G' S_ok (hA2_sub h5)⟩⟩
      have hx_iso : ∀ w ∈ S_ok, ReachIn G' S_ok x w → w = x := fun w _ hr => by
        obtain ⟨p, hp⟩ := hr
        cases p with
        | nil => rfl
        | @cons _ y _ hxy rest =>
          exfalso
          have hyN : y ∈ G'.neighborFinset x := (G'.mem_neighborFinset x y).mpr hxy
          rw [hNx_eq_S] at hyN
          exact (Finset.mem_sdiff.mp (hp y (List.mem_cons_of_mem _ (Walk.start_mem_support rest)))).2 hyN
      have hbridge_false : ∀ (B1 B2 : Finset ({v : V | v ≠ z} : Set V)),
          B1 ⊆ S_ok → B2 ⊆ S_ok → Disjoint B1 B2 →
          (∀ w ∈ B1, ∃ j : Fin ℓ, w = C1.f j ∧ (j.1 = 1 ∨ j.1 = 3 ∨ 5 ≤ j.1)) →
          (∀ w ∈ B2, ∃ j : Fin ℓ, w = C1.f j ∧ (j.1 = 1 ∨ j.1 = 3 ∨ 5 ≤ j.1)) →
          (∀ w ∈ B1, ∀ j1 j2 : Fin ℓ, w = C1.f j1 → 5 ≤ j1.1 → 5 ≤ j2.1 → C1.f j2 ∈ B1) →
          ∀ w, ¬ (w ∈ S_ok ∧ (∃ a1 ∈ B1, ReachIn G' S_ok a1 w) ∧ (∃ a2 ∈ B2, ReachIn G' S_ok a2 w)) := by
        intro B1 B2 hB1S hB2S hBdisj hB1C hB2C hB1_56 w ⟨_, ⟨a1, ha1, hr1⟩, ⟨a2, ha2, hr2⟩⟩
        have hr12 := rIn_trans G' S_ok hr1 (rIn_symm G' S_ok hr2)
        obtain ⟨j1_0, hj1_eq, _⟩ := hB1C a1 ha1
        obtain ⟨j2_0, hj2_eq, _⟩ := hB2C a2 ha2
        have ha1C : a1 ∈ C1.verts := hj1_eq ▸ C1.mem_verts.mpr ⟨j1_0, rfl⟩
        have ha2C : a2 ∈ C1.verts := hj2_eq ▸ C1.mem_verts.mpr ⟨j2_0, rfl⟩
        have ha2_notB1 : a2 ∉ B1 := fun h => Finset.disjoint_left.mp hBdisj h ha2
        obtain ⟨q, Q, hq1, hQ0, hQL_C, hQL_notB1, hQS, hQint⟩ :=
          minimal_bridge_of_walk G' C1 B1 S_ok a1 a2 ha1 ha1C ha2C ha2_notB1 hr12
        obtain ⟨j1, hj1_eq, hj1_v⟩ := hB1C (Q.f 0) hQ0
        obtain ⟨j2, hj2_eq⟩ := (CycleVec.mem_verts C1).mp hQL_C
        have hj2_notS : C1.f j2 ∉ S := (Finset.mem_sdiff.mp (hj2_eq.symm ▸ hQS (Fin.last q))).2
        have hj12 : j1 ≠ j2 := fun h => hQL_notB1 (hj2_eq.symm ▸ h ▸ hj1_eq ▸ hQ0)
        have hQ_int' : ∀ t : Fin (q + 1), t.1 ≠ 0 → t.1 ≠ q → Q.f t ∉ C1.verts ∧ Q.f t ≠ x := by
          intro t ht0 htq
          refine ⟨hQint t ht0 htq, fun htx => ?_⟩
          have hxr : ReachIn G' S_ok x (Q.f 0) :=
            rIn_symm G' S_ok (htx ▸ pathVec_prefix_reachIn Q t.1 (Nat.le_of_lt_succ t.2) S_ok (fun u _ => hQS u))
          have hq0_x := hx_iso (Q.f 0) (hQS 0) hxr
          exact hxC1 (hq0_x ▸ hj1_eq ▸ C1.mem_verts.mpr ⟨j1, rfl⟩)
        have hj2_v : j2.1 = 1 ∨ j2.1 = 3 ∨ 5 ≤ j2.1 := by
          have hj2_lt := j2.2
          have h0 : j2.1 ≠ 0 := fun h => hj2_notS (by
            have : C1.f j2 = c0 := congrArg C1.f (Fin.ext h)
            rw [this]; exact Finset.mem_insert_self _ _)
          have h2 : j2.1 ≠ 2 := fun h => hj2_notS (by
            have : C1.f j2 = c2 := congrArg C1.f (Fin.ext h)
            rw [this]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          have h4 : j2.1 ≠ 4 := fun h => hj2_notS (by
            have : C1.f j2 = c4 := congrArg C1.f (Fin.ext h)
            rw [this]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          omega
        rcases hℓ67 with rfl | rfl
        · have hj1_6 : j1.1 = 1 ∨ j1.1 = 3 ∨ j1.1 = 5 := by have := j1.2; omega
          have hj2_6 : j2.1 = 1 ∨ j2.1 = 3 ∨ j2.1 = 5 := by have := j2.2; omega
          exact cycle6_indep_x_no_cross G' C1 hmax x hxC1 hx0 hx2 hx4 hq1 Q hQ_int'
            j1 j2 hj12 hj1_eq hj2_eq.symm hj1_6 hj2_6
        · have hj1_7 : j1.1 = 1 ∨ j1.1 = 3 ∨ j1.1 = 5 ∨ j1.1 = 6 := by have := j1.2; omega
          have hj2_7 : j2.1 = 1 ∨ j2.1 = 3 ∨ j2.1 = 5 ∨ j2.1 = 6 := by have := j2.2; omega
          have hdiff_arc : ¬ (j1.1 = j2.1) ∧ ¬ ((j1.1 = 5 ∨ j1.1 = 6) ∧ (j2.1 = 5 ∨ j2.1 = 6)) := by
            refine ⟨fun h => hj12 (Fin.ext h), fun ⟨ha, hb⟩ => ?_⟩
            have hj1_5 : 5 ≤ j1.1 := by omega
            have hj2_5 : 5 ≤ j2.1 := by omega
            exact hQL_notB1 (hj2_eq.symm ▸ hB1_56 (Q.f 0) hQ0 j1 j2 hj1_eq hj1_5 hj2_5)
          exact cycle7_indep_x_no_cross G' C1 hmax x hxC1 hx0 hx2 hx4 hq1 Q hQ_int'
            j1 j2 hj1_eq hj2_eq.symm hj1_7 hj2_7 hdiff_arc
      have hA0_C : ∀ w ∈ A0, ∃ j : Fin ℓ, w = C1.f j ∧ (j.1 = 1 ∨ j.1 = 3 ∨ 5 ≤ j.1) := fun w hw =>
        ⟨⟨1, by omega⟩, Finset.mem_singleton.mp hw, Or.inl rfl⟩
      have hA1_C : ∀ w ∈ A1, ∃ j : Fin ℓ, w = C1.f j ∧ (j.1 = 1 ∨ j.1 = 3 ∨ 5 ≤ j.1) := fun w hw =>
        ⟨⟨3, by omega⟩, Finset.mem_singleton.mp hw, Or.inr (Or.inl rfl)⟩
      have hA2_C : ∀ w ∈ A2, ∃ j : Fin ℓ, w = C1.f j ∧ (j.1 = 1 ∨ j.1 = 3 ∨ 5 ≤ j.1) := fun w hw => by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
        exact ⟨j, rfl, Or.inr (Or.inr (Finset.mem_filter.mp hj).2)⟩
      have hA01_disj : Disjoint A0 A1 := Finset.disjoint_left.mpr fun w h0 h1 => by
        have := congrArg Fin.val (C1.inj ((Finset.mem_singleton.mp h0).symm.trans (Finset.mem_singleton.mp h1)))
        dsimp at this; omega
      have hA02_disj : Disjoint A0 A2 := Finset.disjoint_left.mpr fun w h0 h2 => by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h2
        have := congrArg Fin.val (C1.inj (Finset.mem_singleton.mp h0))
        have hj5 := (Finset.mem_filter.mp hj).2; dsimp at this; omega
      have hA12_disj : Disjoint A1 A2 := Finset.disjoint_left.mpr fun w h1 h2 => by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h2
        have := congrArg Fin.val (C1.inj (Finset.mem_singleton.mp h1))
        have hj5 := (Finset.mem_filter.mp hj).2; dsimp at this; omega
      have hP01_disj : Disjoint P0 P1 := Finset.disjoint_left.mpr fun w hw0 hw1 =>
        hbridge_false A0 A1 hA0_sub hA1_sub hA01_disj hA0_C hA1_C
          (fun u hu j1 j2 hu1 hj15 _ => by
            obtain ⟨_, hj_eq, _⟩ := hA0_C u hu
            have := congrArg Fin.val (C1.inj ((Finset.mem_singleton.mp hu).symm.trans hu1))
            dsimp at this; omega)
          w ⟨(Finset.mem_filter.mp hw0).1, (Finset.mem_filter.mp hw0).2, (Finset.mem_filter.mp hw1).2⟩
      have hP02_disj : Disjoint P0 P2 := Finset.disjoint_left.mpr fun w hw0 hw2 =>
        hbridge_false A0 A2 hA0_sub hA2_sub hA02_disj hA0_C hA2_C
          (fun u hu j1 j2 hu1 hj15 _ => by
            have := congrArg Fin.val (C1.inj ((Finset.mem_singleton.mp hu).symm.trans hu1))
            dsimp at this; omega)
          w ⟨(Finset.mem_filter.mp hw0).1, (Finset.mem_filter.mp hw0).2, (Finset.mem_filter.mp hw2).2⟩
      have hP12_disj : Disjoint P1 P2 := Finset.disjoint_left.mpr fun w hw1 hw2 =>
        hbridge_false A1 A2 hA1_sub hA2_sub hA12_disj hA1_C hA2_C
          (fun u hu j1 j2 hu1 hj15 _ => by
            have := congrArg Fin.val (C1.inj ((Finset.mem_singleton.mp hu).symm.trans hu1))
            dsimp at this; omega)
          w ⟨(Finset.mem_filter.mp hw1).1, (Finset.mem_filter.mp hw1).2, (Finset.mem_filter.mp hw2).2⟩
      let parts : Fin S.card → Finset ({v : V | v ≠ z} : Set V) := fun idx =>
        if idx.1 = 0 then P0 else if idx.1 = 1 then P1 else P2
      have hpart_disjS : ∀ idx : Fin S.card, Disjoint S (parts idx) := fun idx =>
        Finset.disjoint_left.mpr fun w hwS hwP => by
          dsimp [parts] at hwP; split_ifs at hwP <;> exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hwP).1).2 hwS
      have hpart_closed : ∀ idx : Fin S.card, ∀ v ∈ parts idx, ∀ w, G'.Adj v w → w ∈ S ∨ w ∈ parts idx := by
        intro idx v hv w hvw
        by_cases hwS : w ∈ S
        · exact Or.inl hwS
        · right
          have hwSok : w ∈ S_ok := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwS⟩
          dsimp [parts] at hv ⊢; split_ifs at hv ⊢
          · obtain ⟨a0, ha0, hra⟩ := (Finset.mem_filter.mp hv).2
            exact Finset.mem_filter.mpr ⟨hwSok, a0, ha0,
              rIn_trans G' S_ok hra (rIn_step G' S_ok (Finset.mem_filter.mp hv).1 hwSok hvw)⟩
          · obtain ⟨a0, ha0, hra⟩ := (Finset.mem_filter.mp hv).2
            exact Finset.mem_filter.mpr ⟨hwSok, a0, ha0,
              rIn_trans G' S_ok hra (rIn_step G' S_ok (Finset.mem_filter.mp hv).1 hwSok hvw)⟩
          · obtain ⟨a0, ha0, hra⟩ := (Finset.mem_filter.mp hv).2
            exact Finset.mem_filter.mpr ⟨hwSok, a0, ha0,
              rIn_trans G' S_ok hra (rIn_step G' S_ok (Finset.mem_filter.mp hv).1 hwSok hvw)⟩
      have hx_notS : x ∉ S := fun h => by
        rcases Finset.mem_insert.mp h with h1 | h'
        · exact hxC1 (h1 ▸ C1.mem_verts.mpr ⟨_, rfl⟩)
        · rcases Finset.mem_insert.mp h' with h2 | h''
          · exact hxC1 (h2 ▸ C1.mem_verts.mpr ⟨_, rfl⟩)
          · exact hxC1 (Finset.mem_singleton.mp h'' ▸ C1.mem_verts.mpr ⟨_, rfl⟩)
      have hx_not_parts : ∀ idx : Fin S.card, x ∉ parts idx := fun idx hxP => by
        dsimp [parts] at hxP; split_ifs at hxP
        · obtain ⟨a0, ha0, hra⟩ := (Finset.mem_filter.mp hxP).2
          have := hx_iso a0 (hA0_sub ha0) (rIn_symm G' S_ok hra)
          exact hxC1 (this.symm ▸ (Finset.mem_singleton.mp ha0).symm ▸ C1.mem_verts.mpr ⟨_, rfl⟩)
        · obtain ⟨a0, ha0, hra⟩ := (Finset.mem_filter.mp hxP).2
          have := hx_iso a0 (hA1_sub ha0) (rIn_symm G' S_ok hra)
          exact hxC1 (this.symm ▸ (Finset.mem_singleton.mp ha0).symm ▸ C1.mem_verts.mpr ⟨_, rfl⟩)
        · obtain ⟨a0, ha0, hra⟩ := (Finset.mem_filter.mp hxP).2
          have := hx_iso a0 (hA2_sub ha0) (rIn_symm G' S_ok hra)
          obtain ⟨j, _, hj_eq⟩ := Finset.mem_image.mp ha0
          exact hxC1 (this.symm ▸ hj_eq.symm ▸ C1.mem_verts.mpr ⟨j, rfl⟩)
      exact not_oneTough_of_closed_parts G' htough S hSne parts
        (fun idx => by dsimp [parts]; split_ifs <;> assumption)
        hpart_disjS
        (fun i j hij => by
          have hi := i.2; have hj := j.2; have hij' : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
          dsimp [parts]; rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2) with h1 | h1 | h1 <;>
            rcases (by omega : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2) with h2 | h2 | h2
          · exact absurd (h1.trans h2.symm) hij'
          · simp [h1, h2, hP01_disj]
          · simp [h1, h2, hP02_disj]
          · simp [h1, h2, hP01_disj.symm]
          · exact absurd (h1.trans h2.symm) hij'
          · simp [h1, h2, hP12_disj]
          · simp [h1, h2, hP02_disj.symm]
          · simp [h1, h2, hP12_disj.symm]
          · exact absurd (h1.trans h2.symm) hij')
        hpart_closed ⟨x, hx_notS, hx_not_parts⟩
    · -- `R ⊆ {a', b'}` and `R` is independent ⇒ `n' = 9, ℓ = 7, R = {a', b'}`
      push Not at hex_other
      let a' : ({v : V | v ≠ z} : Set V) := ⟨a, hza.ne.symm⟩
      let b' : ({v : V | v ≠ z} : Set V) := ⟨b, hzb.ne.symm⟩
      have ha'b' : a' ≠ b' := fun h => hab (congrArg Subtype.val h)
      have hRsub : R ⊆ {a', b'} := fun w hw => by
        by_cases hwa : w.1 = a
        · rw [show w = a' from Subtype.ext hwa]; exact Finset.mem_insert_self a' _
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Subtype.ext (hex_other w hw hwa)))
      have hR_le2 : R.card ≤ 2 := (Finset.card_le_card hRsub).trans (Finset.card_pair ha'b' |>.le)
      have hR_eq2 : R.card = 2 := by omega
      have hR_eq : R = {a', b'} := Finset.eq_of_subset_of_card_le hRsub (by rw [Finset.card_pair ha'b', hR_eq2])
      have hcardV_eq : ℓ + 3 = Fintype.card V := by
        have hc := Finset.card_sdiff_of_subset (Finset.subset_univ C.verts)
        change R.card = Fintype.card ({v : V | v ≠ z} : Set V) - C.verts.card at hc
        rw [C.card_verts, hR_eq2, Fintype.card_of_subtype (Finset.univ.erase z) (by simp),
          Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ] at hc
        omega
      have haR : a' ∈ R := hR_eq ▸ Finset.mem_insert_self a' _
      have hbR : b' ∈ R := hR_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b')
      have haC : a' ∉ C.verts := (Finset.mem_sdiff.mp haR).2
      have hbC : b' ∉ C.verts := (Finset.mem_sdiff.mp hbR).2
      have hdegb : 2 ≤ (G'.neighborFinset b').card := by
        rw [G'.card_neighborFinset_eq_degree]; exact hmin2 b'
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < (G'.neighborFinset b').card)
      have hbc : G.Adj b c.1 := (G'.mem_neighborFinset b' c).mp hc
      have hcC : c ∈ C.verts := by
        by_contra hnc
        exact hedge b' hbR c (Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hnc⟩) hbc
      exact isTraceable_of_cycle_delZ_R2_ab G z C hcardV_eq ha'b' haC hbC hza hzb hcC hbc

/-! ## Section 4: `JoinK1` Non-1-Tough Exclusion and Complete `n = 9, 10` Closure -/

private lemma ls_ge_six_of_connected_ext (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (D₀ : Finset V) (hD₀ne : D₀.Nonempty)
    (hD₀conn : (G.induce (D₀ : Set V)).Connected)
    (h6 : 6 ≤ (Finset.univ.filter (fun v : V => v ∉ D₀ ∧ ∃ u ∈ D₀, G.Adj u v)).card) :
    (6 : ℝ) ≤ Ls G := by
  have h1 := ls_ge_external_nbrs G hConn D₀ hD₀ne hD₀conn
  have h2 : (6 : ℝ) ≤ ((Finset.univ.filter (fun v : V => v ∉ D₀ ∧ ∃ u ∈ D₀, G.Adj u v)).card : ℝ) := by
    exact_mod_cast h6
  exact h2.trans h1

private lemma ls_ge_six_of_star_plus_leaf_star_tc (G : SimpleGraph V) [DecidableRel G.Adj]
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
      change T1.degree u = 1
      rw [addStarSub_degree_other G T0 w₀ hw₀T0 S₁ hS₁_disj0 hS₁_adj huT0 huw₀]
      exact addStarSub_degree_new G Tbase s₀ rfl S₀ hS₀_disj hS₀_adj huS₀
    · refine ⟨Or.inr hu1, ?_⟩
      change T1.degree u = 1
      exact addStarSub_degree_new G T0 w₀ hw₀T0 S₁ hS₁_disj0 hS₁_adj hu1
  have hdisj_L : Disjoint (S₀.erase w₀) S₁ := Finset.disjoint_left.mpr fun u hu0 hu1 =>
    (hS₁_disj u hu1).2 (Finset.mem_erase.mp hu0).2
  have hL6 : 6 ≤ (leafFinset T1).card := by
    have hc1 := Finset.card_le_card hL_sub
    rw [Finset.card_union_of_disjoint hdisj_L, Finset.card_erase_of_mem hw₀] at hc1
    omega
  have hLs := ls_ge_leaves_of_subtree G hConn T1 hT1
  exact (show (6 : ℝ) ≤ (leafFinset T1).card by exact_mod_cast hL6).trans hLs

private lemma not_oneTough_joinK1_ls_ge_6 (G : SimpleGraph V) [DecidableRel G.Adj]
    (h2 : IsTwoConnected G) (z : V) (hdz : G.degree z < 3)
    (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hn9 : 9 ≤ Fintype.card V) (hn10 : Fintype.card V ≤ 10)
    (hnot : ¬ IsOneTough (JoinK1 G)) : (6 : ℝ) ≤ Ls G := by
  obtain ⟨S, hSne, f, hsurj, hconst⟩ := exists_cut_of_not_oneTough_joinK1 G h2.1 hnot
  have hsum := sum_cutFiber_card_add_S S f
  have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr hSne
  have hS_le4 : S.card ≤ 4 := by
    have hge1 : S.card + 2 ≤ ∑ i : Fin (S.card + 2), (cutFiber S f i).card := by
      calc S.card + 2 = ∑ _i : Fin (S.card + 2), 1 := by simp
        _ ≤ ∑ i : Fin (S.card + 2), (cutFiber S f i).card :=
          Finset.sum_le_sum fun i _ => Finset.card_pos.mpr (cutFiber_nonempty S f hsurj i)
    omega
  have hno_k1 : S.card ≠ 1 := fun h1 => by
    obtain ⟨s₀, hSeq1⟩ := Finset.card_eq_one.mp h1
    have hconn := (h2.2 s₀).2
    obtain ⟨u, hu⟩ := cutFiber_nonempty S f hsurj ⟨0, by omega⟩
    obtain ⟨v, hv⟩ := cutFiber_nonempty S f hsurj ⟨1, by omega⟩
    obtain ⟨huS, hfu⟩ := (Finset.mem_filter.mp hu).2
    obtain ⟨hvS, hfv⟩ := (Finset.mem_filter.mp hv).2
    have hu_er : u ∈ Finset.univ.erase s₀ := Finset.mem_erase.mpr ⟨fun h => huS (hSeq1 ▸ h ▸ Finset.mem_singleton_self s₀), Finset.mem_univ u⟩
    have hv_er : v ∈ Finset.univ.erase s₀ := Finset.mem_erase.mpr ⟨fun h => hvS (hSeq1 ▸ h ▸ Finset.mem_singleton_self s₀), Finset.mem_univ v⟩
    obtain ⟨p, hp⟩ := hconn u hu_er v hv_er
    have hwalk : ∀ a b : V, ∀ w : G.Walk a b, (∀ x ∈ w.support, x ∉ S) →
        ∀ ha : a ∉ S, ∀ hb : b ∉ S, f ⟨a, ha⟩ = f ⟨b, hb⟩ := by
      intro a b w; induction w with
      | nil => intro _ _ _; rfl
      | @cons a c b hac rest ih =>
        intro hw ha hb
        have hcS : c ∉ S := hw c (List.mem_cons_of_mem _ (Walk.start_mem_support rest))
        exact (hconst ⟨a, ha⟩ ⟨c, hcS⟩ hac).trans (ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)) hcS hb)
    have hEq := hwalk u v p (fun x hx => by
      have hx' := Finset.mem_erase.mp (hp x hx)
      exact fun hxS => hx'.1 (Finset.mem_singleton.mp (hSeq1 ▸ hxS))) huS hvS
    have hval := congrArg Fin.val (hfu.symm.trans (hEq.trans hfv))
    simp at hval
  -- Helper: every fiber `cutFiber S f i` avoiding `z` has `2 ≤ card` when `S.card ≤ 2`
  have hfiber_ge2 : ∀ i : Fin (S.card + 2), z ∉ cutFiber S f i → S.card = 2 →
      2 ≤ (cutFiber S f i).card := fun i hnz hS2 => by
    obtain ⟨u, hu⟩ := cutFiber_nonempty S f hsurj i
    obtain ⟨huS, hfu⟩ := (Finset.mem_filter.mp hu).2
    have huz : u ≠ z := fun h => hnz (h ▸ hu)
    have hsub : G.neighborFinset u ⊆ (cutFiber S f i).erase u ∪ S := fun w hw => by
      rw [G.mem_neighborFinset] at hw; rw [Finset.mem_union, Finset.mem_erase]
      by_cases hwS : w ∈ S
      · exact Or.inr hwS
      · exact Or.inl ⟨hw.ne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwS,
          (hconst ⟨u, huS⟩ ⟨w, hwS⟩ hw).symm.trans hfu⟩⟩
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [G.card_neighborFinset_eq_degree, Finset.card_erase_of_mem hu] at hle
    have := hrest u huz; have hpos : 1 ≤ (cutFiber S f i).card := Finset.card_pos.mpr ⟨u, hu⟩; omega
  rcases (by omega : S.card = 2 ∨ S.card = 3 ∨ S.card = 4) with hS2 | hS3 | hS4
  · -- `S.card = 2`, 4 fibers: at least 3 fibers avoid `z`, each has `≥ 2` vertices hitting `S`!
    obtain ⟨s1, s2, hs12, hSeq⟩ := Finset.card_eq_two.mp hS2
    -- Note `cutFiber` is closed in `G - S`, and connected components inside each fiber attach to `S` at ≥ 2 verts.
    -- Even simpler: pick one connected component inside `cutFiber S f i0` (containing `z` if `z ∉ S`, else `i0 = 0`), wait:
    -- Let `Hsub = G.induce ((Sᶜ : Finset V) : Set V)`. Actually each `cutFiber` has ≥ 1 vertex hitting `s1` and ≥ 1 hitting `s2`?
    -- Wait: a fiber could be disconnected in `G - S`, which gives EVEN MORE components!
    -- Use `Hsub := G.induce ((Sᶜ : Finset V) : Set V)` components `CType` directly!
    let Hsub := G.induce {v : V | v ∉ S}
    let CType := Hsub.ConnectedComponent
    let compVerts (q : CType) : Finset V :=
      Finset.univ.filter (fun v : V => ∃ hv : v ∉ S, Hsub.connectedComponentMk ⟨v, hv⟩ = q)
    have hcomp_disj_S : ∀ q : CType, Disjoint (compVerts q) S := fun q =>
      Finset.disjoint_left.mpr fun v hv hvS => (Finset.mem_filter.mp hv).2.1 hvS
    have hcomp_pw : Set.PairwiseDisjoint (Finset.univ : Finset CType) compVerts := by
      intro q₁ _ q₂ _ hne
      refine Finset.disjoint_left.mpr fun v hv₁ hv₂ => hne ?_
      rw [← (Finset.mem_filter.mp hv₁).2.2, ← (Finset.mem_filter.mp hv₂).2.2]
    have hcomp_ne : ∀ q : CType, (compVerts q).Nonempty := fun q => by
      obtain ⟨⟨v, hv⟩, rfl⟩ := q.exists_rep; exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv, rfl⟩⟩
    have hcomp_no_cross : ∀ q : CType, ∀ u ∈ compVerts q, ∀ v : V, G.Adj u v → v ∉ S → v ∈ compVerts q := by
      intro q u hu v huv hvS
      obtain ⟨huSc, hqu⟩ := (Finset.mem_filter.mp hu).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvS, ?_⟩
      rw [← hqu]
      exact (SimpleGraph.ConnectedComponent.eq.mpr
        (SimpleGraph.Adj.reachable (show Hsub.Adj ⟨u, huSc⟩ ⟨v, hvS⟩ from huv))).symm
    have hcomp_conn : ∀ q : CType, (G.induce (compVerts q : Set V)).Connected := fun q => by
      obtain ⟨u, hu⟩ := hcomp_ne q
      haveI : Nonempty (compVerts q : Set V) := ⟨⟨u, hu⟩⟩
      refine SimpleGraph.Connected.mk fun a b => ?_
      obtain ⟨haSc, hqa⟩ := (Finset.mem_filter.mp a.2).2
      obtain ⟨hbSc, hqb⟩ := (Finset.mem_filter.mp b.2).2
      have hreach : Hsub.Reachable ⟨a.1, haSc⟩ ⟨b.1, hbSc⟩ :=
        SimpleGraph.ConnectedComponent.eq.mp (hqa.trans hqb.symm)
      obtain ⟨w⟩ := hreach
      have hwalk : ∀ x y : {v : V | v ∉ S}, ∀ p : Hsub.Walk x y,
          ∀ hx : x.1 ∈ compVerts q, ∀ hy : y.1 ∈ compVerts q,
          (G.induce (compVerts q : Set V)).Reachable ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
        intro x y p; induction p with
        | nil => intro hx hy; exact SimpleGraph.Reachable.refl _
        | @cons x m y hxm _ ih =>
          intro hx hy
          have hm : m.1 ∈ compVerts q := hcomp_no_cross q x.1 hx m.1 hxm m.2
          exact (SimpleGraph.Adj.reachable (show (G.induce (compVerts q : Set V)).Adj ⟨x.1, hx⟩ ⟨m.1, hm⟩ from hxm)).trans
            (ih hm hy)
      exact hwalk ⟨a.1, haSc⟩ ⟨b.1, hbSc⟩ w a.2 b.2
    have hc4 : 4 ≤ Fintype.card CType := by
      let rep : Fin (S.card + 2) → CType := fun i =>
        let v := (cutFiber_nonempty S f hsurj i).choose
        have hv : v ∈ cutFiber S f i := (cutFiber_nonempty S f hsurj i).choose_spec
        Hsub.connectedComponentMk ⟨v, (Finset.mem_filter.mp hv).2.1⟩
      have hinj : Function.Injective rep := by
        intro i j hij
        let vi := (cutFiber_nonempty S f hsurj i).choose
        have hvi : vi ∈ cutFiber S f i := (cutFiber_nonempty S f hsurj i).choose_spec
        let vj := (cutFiber_nonempty S f hsurj j).choose
        have hvj : vj ∈ cutFiber S f j := (cutFiber_nonempty S f hsurj j).choose_spec
        have hreach : Hsub.Reachable ⟨vi, (Finset.mem_filter.mp hvi).2.1⟩
            ⟨vj, (Finset.mem_filter.mp hvj).2.1⟩ :=
          SimpleGraph.ConnectedComponent.eq.mp hij
        obtain ⟨w⟩ := hreach
        have hf_eq : ∀ a b : {v : V | v ∉ S}, Hsub.Walk a b → f a = f b := by
          intro a b w; induction w with
          | nil => rfl
          | @cons a m b ham _ ih => exact (hconst a m ham).trans ih
        have heq := hf_eq _ _ w
        exact (Finset.mem_filter.mp hvi).2.2.symm.trans (heq.trans (Finset.mem_filter.mp hvj).2.2)
      have hc := Fintype.card_le_of_injective rep hinj
      rw [Fintype.card_fin] at hc; omega
    have hq_hit_s' : ∀ q : CType, ∀ s ∈ S, ∃ u ∈ compVerts q, G.Adj s u := by
      intro q s hs
      obtain ⟨s', hs'S, hs'ne⟩ : ∃ s' ∈ S, s' ≠ s := by
        rw [hSeq] at hs; rcases Finset.mem_insert.mp hs with rfl | hs'
        · exact ⟨s2, hSeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self s2), hs12.symm⟩
        · rw [Finset.mem_singleton.mp hs']; exact ⟨s1, hSeq ▸ Finset.mem_insert_self s1 _, hs12⟩
      obtain ⟨u, hu⟩ := hcomp_ne q
      have hu_ne : u ≠ s' := fun h => Finset.disjoint_left.mp (hcomp_disj_S q) hu (h ▸ hs'S)
      obtain ⟨p, hp⟩ := (h2.2 s').2 u (Finset.mem_erase.mpr ⟨hu_ne, Finset.mem_univ u⟩)
        s (Finset.mem_erase.mpr ⟨hs'ne.symm, Finset.mem_univ s⟩)
      have hfirst : ∀ a b : V, ∀ w : G.Walk a b, a ∈ compVerts q → b = s →
          (∀ x ∈ w.support, x ≠ s') → ∃ v ∈ compVerts q, G.Adj s v := by
        intro a b w; induction w with
        | nil => intro ha hbs _; exact False.elim (Finset.disjoint_left.mp (hcomp_disj_S q) ha (hbs ▸ hs))
        | @cons a m b ham rest ih =>
          intro ha hbs hno
          by_cases hmS : m ∈ S
          · have hm_eq : m = s := by
              rw [hSeq] at hmS; rcases Finset.mem_insert.mp hmS with rfl | hm'
              · rcases Finset.mem_insert.mp (hSeq ▸ hs) with h1 | h1
                · exact h1.symm
                · have hne' := hno m (List.mem_cons_of_mem _ (Walk.start_mem_support rest))
                  exfalso; apply hne'; rw [Finset.mem_singleton.mp h1] at hs'ne
                  rcases Finset.mem_insert.mp (hSeq ▸ hs'S) with h2 | h2
                  · exact h2.symm
                  · exact absurd (Finset.mem_singleton.mp h2) hs'ne
              · have hm2 := Finset.mem_singleton.mp hm'
                rcases Finset.mem_insert.mp (hSeq ▸ hs) with h1 | h1
                · exfalso; apply hno m (List.mem_cons_of_mem _ (Walk.start_mem_support rest))
                  rcases Finset.mem_insert.mp (hSeq ▸ hs'S) with h2 | h2
                  · exact absurd (h2.trans h1.symm) hs'ne
                  · exact hm2.trans (Finset.mem_singleton.mp h2).symm
                · exact hm2.trans (Finset.mem_singleton.mp h1).symm
            exact ⟨a, ha, hm_eq ▸ ham.symm⟩
          · exact ih (hcomp_no_cross q a ha m ham hmS) hbs (fun x hx => hno x (List.mem_cons_of_mem _ hx))
      exact hfirst u s p hu rfl (fun x hx => (Finset.mem_erase.mp (hp x hx)).1)
    -- Every `q` avoiding `z` has `2 ≤ (compVerts q ∩ (N s1 ∪ N s2)).card`!
    have hq_att2 : ∀ q : CType, z ∉ compVerts q →
        2 ≤ (compVerts q ∩ (G.neighborFinset s1 ∪ G.neighborFinset s2)).card := fun q hnz => by
      let Aq := compVerts q ∩ (G.neighborFinset s1 ∪ G.neighborFinset s2)
      have hq2 : 2 ≤ (compVerts q).card := by
        obtain ⟨u, hu⟩ := hcomp_ne q
        have huz : u ≠ z := fun h => hnz (h ▸ hu)
        have hsub : G.neighborFinset u ⊆ (compVerts q).erase u ∪ S := fun w hw => by
          rw [G.mem_neighborFinset] at hw; rw [Finset.mem_union, Finset.mem_erase]
          by_cases hwS : w ∈ S
          · exact Or.inr hwS
          · exact Or.inl ⟨hw.ne.symm, hcomp_no_cross q u hu w hw hwS⟩
        have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        rw [G.card_neighborFinset_eq_degree, Finset.card_erase_of_mem hu] at hle
        have := hrest u huz; have hpos : 1 ≤ (compVerts q).card := Finset.card_pos.mpr ⟨u, hu⟩; omega
      obtain ⟨u0, hu0, hs1u0⟩ := hq_hit_s' q s1 (hSeq ▸ Finset.mem_insert_self s1 _)
      have hAne : Aq.Nonempty := ⟨u0, Finset.mem_inter.mpr
        ⟨hu0, Finset.mem_union_left _ ((G.mem_neighborFinset s1 u0).mpr hs1u0)⟩⟩
      by_contra hlt
      have hA1 : Aq.card = 1 := by have := Finset.card_pos.mpr hAne; dsimp [Aq] at *; omega
      obtain ⟨u, huEq⟩ := Finset.card_eq_one.mp hA1
      have huq : u ∈ compVerts q := (Finset.mem_inter.mp (huEq ▸ Finset.mem_singleton_self u)).1
      obtain ⟨w, hwE⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem huq]; omega : 0 < ((compVerts q).erase u).card)
      have hwu : w ≠ u := (Finset.mem_erase.mp hwE).1
      have hwq : w ∈ compVerts q := (Finset.mem_erase.mp hwE).2
      have hs1_ne : s1 ≠ u := fun h => Finset.disjoint_left.mp (hcomp_disj_S q) huq (h ▸ hSeq ▸ Finset.mem_insert_self s1 _)
      obtain ⟨p, hp⟩ := (h2.2 u).2 w (Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩)
        s1 (Finset.mem_erase.mpr ⟨hs1_ne, Finset.mem_univ s1⟩)
      have hfirst : ∀ a b : V, ∀ walk : G.Walk a b, a ∈ compVerts q → b ∈ S →
          (∀ x ∈ walk.support, x ≠ u) → ∃ v ∈ Aq, v ≠ u := by
        intro a b walk; induction walk with
        | nil => intro ha hb _; exact False.elim (Finset.disjoint_left.mp (hcomp_disj_S q) ha hb)
        | @cons a m b ham rest ih =>
          intro ha hb hno
          by_cases hmS : m ∈ S
          · refine ⟨a, Finset.mem_inter.mpr ⟨ha, ?_⟩, hno a (List.mem_cons_self)⟩
            rw [hSeq] at hmS; rcases Finset.mem_insert.mp hmS with rfl | hm'
            · exact Finset.mem_union_left _ ((G.mem_neighborFinset m a).mpr ham.symm)
            · have hm2 := Finset.mem_singleton.mp hm'
              exact Finset.mem_union_right _ (hm2 ▸ (G.mem_neighborFinset m a).mpr ham.symm)
          · exact ih (hcomp_no_cross q a ha m ham hmS) hb (fun x hx => hno x (List.mem_cons_of_mem _ hx))
      obtain ⟨v, hvAq, hvu⟩ := hfirst w s1 p hwq (hSeq ▸ Finset.mem_insert_self s1 _)
        (fun x hx => (Finset.mem_erase.mp (hp x hx)).1)
      rw [huEq, Finset.mem_singleton] at hvAq; exact hvu hvAq
    -- Pick `q₀` containing `z` if `z ∉ S`, else arbitrary `q₀`
    have hex_q0 : ∃ q₀ : CType, ∀ q : CType, q ≠ q₀ → z ∉ compVerts q := by
      by_cases hzS : z ∈ S
      · obtain ⟨q₀⟩ := show Nonempty CType from Fintype.card_pos_iff.mp (by omega)
        exact ⟨q₀, fun q _ hz => Finset.disjoint_left.mp (hcomp_disj_S q) hz hzS⟩
      · let q₀ := Hsub.connectedComponentMk ⟨z, hzS⟩
        refine ⟨q₀, fun q hne hz => hne ?_⟩
        exact (Finset.mem_filter.mp hz).2.2.symm
    obtain ⟨q₀, hq₀⟩ := hex_q0
    let D₀ : Finset V := S ∪ compVerts q₀
    have hD₀_ne : D₀.Nonempty := Finset.Nonempty.mono Finset.subset_union_left hSne
    have hD₀_conn : (G.induce (D₀ : Set V)).Connected := by
      obtain ⟨u1, hu1q, hs1u1⟩ := hq_hit_s' q₀ s1 (hSeq ▸ Finset.mem_insert_self s1 _)
      obtain ⟨u2, hu2q, hs2u2⟩ := hq_hit_s' q₀ s2 (hSeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self s2))
      have hu1D : u1 ∈ D₀ := Finset.mem_union_right _ hu1q
      haveI : Nonempty (D₀ : Set V) := ⟨⟨u1, hu1D⟩⟩
      have hmap : ∀ x y : (compVerts q₀ : Set V), (G.induce (compVerts q₀ : Set V)).Walk x y →
          (G.induce (D₀ : Set V)).Reachable ⟨x.1, Finset.mem_union_right _ x.2⟩ ⟨y.1, Finset.mem_union_right _ y.2⟩ := by
        intro x y p; induction p with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons x m y hxm _ ih =>
          exact (SimpleGraph.Adj.reachable (show (G.induce (D₀ : Set V)).Adj
            ⟨x.1, Finset.mem_union_right _ x.2⟩ ⟨m.1, Finset.mem_union_right _ m.2⟩ from hxm)).trans ih
      have hreach_u1 : ∀ x : (D₀ : Set V), (G.induce (D₀ : Set V)).Reachable ⟨u1, hu1D⟩ x := fun ⟨x, hxD⟩ => by
        rcases Finset.mem_union.mp hxD with hxS | hxq
        · rw [hSeq] at hxS; rcases Finset.mem_insert.mp hxS with rfl | hx'
          · exact (SimpleGraph.Adj.reachable (show (G.induce (D₀ : Set V)).Adj ⟨u1, hu1D⟩ ⟨x, hxD⟩ from hs1u1.symm))
          · rcases Finset.mem_singleton.mp hx' with rfl
            obtain ⟨p⟩ := (hcomp_conn q₀) ⟨u1, hu1q⟩ ⟨u2, hu2q⟩
            exact (hmap ⟨u1, hu1q⟩ ⟨u2, hu2q⟩ p).trans
              (SimpleGraph.Adj.reachable (show (G.induce (D₀ : Set V)).Adj ⟨u2, Finset.mem_union_right _ hu2q⟩ ⟨x, hxD⟩ from hs2u2.symm))
        · obtain ⟨p⟩ := (hcomp_conn q₀) ⟨u1, hu1q⟩ ⟨x, hxq⟩
          exact hmap ⟨u1, hu1q⟩ ⟨x, hxq⟩ p
      exact SimpleGraph.Connected.mk fun a b => (hreach_u1 a).symm.trans (hreach_u1 b)
    let others := (Finset.univ : Finset CType).erase q₀
    have hothers_card : 3 ≤ others.card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ q₀), Finset.card_univ]; omega
    let extSet := others.biUnion (fun q => compVerts q ∩ (G.neighborFinset s1 ∪ G.neighborFinset s2))
    have hext_sub : extSet ⊆ Finset.univ.filter (fun v : V => v ∉ D₀ ∧ ∃ u ∈ D₀, G.Adj u v) := fun v hv => by
      obtain ⟨q, hq, hvq⟩ := Finset.mem_biUnion.mp hv
      have hqne : q ≠ q₀ := (Finset.mem_erase.mp hq).1
      obtain ⟨hv_comp, hvN⟩ := Finset.mem_inter.mp hvq
      have hvnotS : v ∉ S := fun h => Finset.disjoint_left.mp (hcomp_disj_S q) hv_comp h
      have hvnotq0 : v ∉ compVerts q₀ := fun h =>
        Finset.disjoint_left.mp (hcomp_pw (Finset.mem_univ q) (Finset.mem_univ q₀) hqne) hv_comp h
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, fun h => (Finset.mem_union.mp h).elim hvnotS hvnotq0, ?_⟩
      rcases Finset.mem_union.mp hvN with h1 | h2v
      · exact ⟨s1, Finset.mem_union_left _ (hSeq ▸ Finset.mem_insert_self s1 _), (G.mem_neighborFinset s1 v).mp h1⟩
      · exact ⟨s2, Finset.mem_union_left _ (hSeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self s2)),
          (G.mem_neighborFinset s2 v).mp h2v⟩
    have hext_pw : Set.PairwiseDisjoint (others : Set CType)
        (fun q => compVerts q ∩ (G.neighborFinset s1 ∪ G.neighborFinset s2)) := fun q1 _ q2 _ hne =>
      Finset.disjoint_of_subset_left Finset.inter_subset_left
        (Finset.disjoint_of_subset_right Finset.inter_subset_left (hcomp_pw (Finset.mem_univ q1) (Finset.mem_univ q2) hne))
    have hext6 : 6 ≤ extSet.card := by
      rw [Finset.card_biUnion hext_pw]
      calc 6 ≤ 2 * others.card := by omega
        _ = ∑ _q ∈ others, 2 := by simp [mul_comm]
        _ ≤ ∑ q ∈ others, (compVerts q ∩ (G.neighborFinset s1 ∪ G.neighborFinset s2)).card :=
          Finset.sum_le_sum fun q hq => hq_att2 q (hq₀ q (Finset.mem_erase.mp hq).1)
    exact ls_ge_six_of_connected_ext G h2.1 D₀ hD₀_ne hD₀_conn (hext6.trans (Finset.card_le_card hext_sub))
  · -- `S.card = 3`, 5 fibers (`9 ≤ n ≤ 10`), so `3 + 5 = 8 ≤ n ≤ 10`!
    let cf : Fin 5 → Finset V := fun i => cutFiber S f ⟨i.1, by omega⟩
    have hcf_disj : ∀ {i j : Fin 5}, i ≠ j → Disjoint (cf i) (cf j) := fun hij =>
      cutFiber_disjoint S f (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h)))
    have hcf_ne : ∀ i : Fin 5, (cf i).Nonempty := fun i => cutFiber_nonempty S f hsurj ⟨i.1, by omega⟩
    let q1_nz := Finset.univ.filter (fun i : Fin 5 => (cf i).card = 1 ∧ z ∉ cf i)
    let q_z := Finset.univ.filter (fun i : Fin 5 => z ∈ cf i)
    have hqz_le1 : q_z.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj => by
      by_contra hij
      exact Finset.disjoint_left.mp (hcf_disj hij) (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    let q_ge2 := Finset.univ.filter (fun i : Fin 5 => 2 ≤ (cf i).card)
    have hq1nz_ge2 : 2 ≤ q1_nz.card := by
      let q1_all := Finset.univ.filter (fun i : Fin 5 => (cf i).card = 1)
      have hq1_ge3 : 3 ≤ q1_all.card := by
        by_contra hlt
        have hdisj : Disjoint q1_all q_ge2 := Finset.disjoint_left.mpr fun i h1 h2 => by
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
        have hun : q1_all ∪ q_ge2 = Finset.univ := by
          ext i; simp only [q1_all, q_ge2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          have := Finset.card_pos.mpr (hcf_ne i); omega
        have hc5 : q1_all.card + q_ge2.card = 5 := by
          rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_fin]
        have hsum_split : ∑ i : Fin 5, (cf i).card =
            (∑ i ∈ q1_all, (cf i).card) + (∑ i ∈ q_ge2, (cf i).card) := by
          rw [← Finset.sum_union hdisj, hun]
        have h1 : ∑ i ∈ q1_all, (cf i).card = q1_all.card := by
          calc ∑ i ∈ q1_all, (cf i).card = ∑ _i ∈ q1_all, 1 := Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
            _ = q1_all.card := by simp
        have h2' : 2 * q_ge2.card ≤ ∑ i ∈ q_ge2, (cf i).card :=
          (by simp [mul_comm] : 2 * q_ge2.card = ∑ _i ∈ q_ge2, 2).trans_le (Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2)
        have hsum' : ∑ i : Fin (S.card + 2), (cutFiber S f i).card = ∑ i : Fin 5, (cf i).card :=
          Finset.sum_equiv (finCongr (by omega : S.card + 2 = 5)) (by simp) (fun i _ => rfl)
        rw [hsum'] at hsum; omega
      have hsub : q1_all \ q_z ⊆ q1_nz := fun i hi => by
        obtain ⟨hi1, hiz⟩ := Finset.mem_sdiff.mp hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi1).2, fun h => hiz (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)⟩
      have hcard_sd : q1_all.card - q_z.card ≤ (q1_all \ q_z).card := by
        have := Finset.card_le_card_sdiff_add_card (s := q1_all) (t := q_z); omega
      exact (by omega : 2 ≤ q1_all.card - q_z.card).trans (hcard_sd.trans (Finset.card_le_card hsub))
    obtain ⟨i0, hi0⟩ := Finset.card_pos.mp (by omega : 0 < q1_nz.card)
    have hi0_1 : (cf i0).card = 1 := (Finset.mem_filter.mp hi0).2.1
    have hi0_nz : z ∉ cf i0 := (Finset.mem_filter.mp hi0).2.2
    obtain ⟨p₀, hp₀_eq⟩ := Finset.card_eq_one.mp hi0_1
    have hp₀_mem : p₀ ∈ cf i0 := hp₀_eq ▸ Finset.mem_singleton_self p₀
    have hp₀z : p₀ ≠ z := fun h => hi0_nz (h ▸ hp₀_mem)
    have hp₀S : p₀ ∉ S := (Finset.mem_filter.mp hp₀_mem).2.1
    have hNp₀_eq_S : G.neighborFinset p₀ = S := Finset.eq_of_subset_of_card_le
      (fun w hw => by
        by_contra hwS
        have hwm : w ∈ cf i0 := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwS,
          (hconst ⟨p₀, hp₀S⟩ ⟨w, hwS⟩ ((G.mem_neighborFinset p₀ w).mp hw)).symm.trans (Finset.mem_filter.mp hp₀_mem).2.2⟩
        rw [hp₀_eq, Finset.mem_singleton] at hwm
        exact G.loopless.irrefl p₀ (hwm ▸ (G.mem_neighborFinset p₀ w).mp hw))
      (by rw [G.card_neighborFinset_eq_degree, hS3]; exact hrest p₀ hp₀z)
    let D₀ : Finset V := insert p₀ S
    have hD₀_ne : D₀.Nonempty := ⟨p₀, Finset.mem_insert_self p₀ S⟩
    have hD₀_conn : (G.induce (D₀ : Set V)).Connected := by
      haveI : Nonempty (D₀ : Set V) := ⟨⟨p₀, Finset.mem_insert_self p₀ S⟩⟩
      refine SimpleGraph.Connected.mk fun a b => ?_
      have hreach : ∀ x : (D₀ : Set V), (G.induce (D₀ : Set V)).Reachable ⟨p₀, Finset.mem_insert_self p₀ S⟩ x := fun ⟨x, hx⟩ => by
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · exact SimpleGraph.Reachable.refl _
        · exact SimpleGraph.Adj.reachable (show (G.induce (D₀ : Set V)).Adj ⟨p₀, Finset.mem_insert_self p₀ S⟩ ⟨x, hx⟩ from
            (G.mem_neighborFinset p₀ x).mp (hNp₀_eq_S.symm ▸ hxS))
      exact (hreach a).symm.trans (hreach b)
    by_cases hq2_ge2 : 2 ≤ q_ge2.card
    · have hfib_hit2 : ∀ i ∈ q_ge2, 2 ≤ (cf i ∩ Finset.univ.filter (fun v => ∃ s ∈ S, G.Adj s v)).card := fun i hi => by
        have hci2 : 2 ≤ (cf i).card := (Finset.mem_filter.mp hi).2
        by_cases hzi : z ∈ cf i
        · have hci_eq2 : (cf i).card = 2 := by
            by_contra hne2
            have hci3 : 3 ≤ (cf i).card := by omega
            have hd : Disjoint q1_nz q_ge2 := Finset.disjoint_left.mpr fun j h1 h2 => by
              have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2; omega
            have hsum_sub : ∑ j ∈ q1_nz ∪ q_ge2, (cf j).card ≤ ∑ j : Fin 5, (cf j).card :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ _)
            rw [Finset.sum_union hd] at hsum_sub
            have h1' : q1_nz.card ≤ ∑ j ∈ q1_nz, (cf j).card := by
              calc q1_nz.card = ∑ _j ∈ q1_nz, 1 := by simp
                _ ≤ ∑ j ∈ q1_nz, (cf j).card := Finset.sum_le_sum fun j hj => by rw [(Finset.mem_filter.mp hj).2.1]
            have h2' : 2 * (q_ge2.erase i).card + (cf i).card ≤ ∑ j ∈ q_ge2, (cf j).card := by
              rw [← Finset.add_sum_erase q_ge2 (fun j => (cf j).card) hi]
              have := (by simp [mul_comm] : 2 * (q_ge2.erase i).card = ∑ _j ∈ q_ge2.erase i, 2).trans_le
                (Finset.sum_le_sum fun j hj => (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2)
              omega
            have he : (q_ge2.erase i).card = q_ge2.card - 1 := Finset.card_erase_of_mem hi
            have hsum' : ∑ j : Fin (S.card + 2), (cutFiber S f j).card = ∑ j : Fin 5, (cf j).card :=
              Finset.sum_equiv (finCongr (by omega : S.card + 2 = 5)) (by simp) (fun j _ => rfl)
            by_cases hq5 : (q1_nz ∪ q_ge2).card = 5
            · have hc_un : (q1_nz ∪ q_ge2).card = q1_nz.card + q_ge2.card := Finset.card_union_of_disjoint hd
              omega
            · have hc_un : (q1_nz ∪ q_ge2).card = q1_nz.card + q_ge2.card := Finset.card_union_of_disjoint hd
              obtain ⟨j, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card (by
                have := Finset.card_le_univ (q1_nz ∪ q_ge2); rw [Finset.card_univ]; exact lt_of_le_of_ne this hq5 :
                (q1_nz ∪ q_ge2).card < (Finset.univ : Finset (Fin 5)).card)
              have hj_pos : 1 ≤ (cf j).card := Finset.card_pos.mpr (hcf_ne j)
              have hsum5 : ∑ k : Fin 5, (cf k).card = Fintype.card V - S.card := by rw [← hsum']; omega
              have hsum_all : (∑ k ∈ q1_nz, (cf k).card) + (∑ k ∈ q_ge2, (cf k).card) + (cf j).card ≤ ∑ k : Fin 5, (cf k).card := by
                have hsub2 : insert j (q1_nz ∪ q_ge2) ⊆ Finset.univ := Finset.subset_univ _
                have hle2 : ∑ k ∈ insert j (q1_nz ∪ q_ge2), (cf k).card ≤ ∑ k ∈ (Finset.univ : Finset (Fin 5)), (cf k).card :=
                  Finset.sum_le_sum_of_subset hsub2
                rw [Finset.sum_insert hj.2, Finset.sum_union hd] at hle2; omega
              omega
          have hall_hit : cf i ⊆ Finset.univ.filter (fun v => ∃ s ∈ S, G.Adj s v) := fun w hw => by
            have hdeg2 : 2 ≤ (G.neighborFinset w).card := by
              rw [G.card_neighborFinset_eq_degree]; exact twoConn_min_deg_two G h2 (by omega) w
            have hex_S : ∃ s ∈ G.neighborFinset w, s ∈ S := by
              by_contra hno; push Not at hno
              have hsub : G.neighborFinset w ⊆ (cf i).erase w := fun x hx => by
                have hxw : G.Adj w x := (G.mem_neighborFinset w x).mp hx
                exact Finset.mem_erase.mpr ⟨hxw.ne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hno x hx,
                  (hconst ⟨w, (Finset.mem_filter.mp hw).2.1⟩ ⟨x, hno x hx⟩ hxw).symm.trans (Finset.mem_filter.mp hw).2.2⟩⟩
              have hle := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem hw, hci_eq2] at hle; omega
            obtain ⟨s, hsN, hsS⟩ := hex_S
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, s, hsS, ((G.mem_neighborFinset w s).mp hsN).symm⟩
          rw [Finset.inter_eq_left.mpr hall_hit]; exact hci2
        · let Aq := cf i ∩ Finset.univ.filter (fun v => ∃ s ∈ S, G.Adj s v)
          by_contra hlt
          by_cases hA0 : Aq.card = 0
          · obtain ⟨u, hu⟩ := hcf_ne i
            obtain ⟨s0, hs0S⟩ := hSne; obtain ⟨p⟩ := h2.1 u s0
            have hwalk : ∀ a b : V, ∀ w : G.Walk a b, a ∈ cf i → b ∈ S →
                ∃ v ∈ cf i, ∃ s ∈ S, G.Adj s v := by
              intro a b w; induction w with
              | nil => intro ha hb; exact False.elim ((Finset.mem_filter.mp ha).2.1 hb)
              | @cons a m b ham _ ih =>
                intro ha hb; by_cases hmS : m ∈ S
                · exact ⟨a, ha, m, hmS, ham.symm⟩
                · exact ih (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmS,
                    (hconst ⟨a, (Finset.mem_filter.mp ha).2.1⟩ ⟨m, hmS⟩ ham).symm.trans (Finset.mem_filter.mp ha).2.2⟩) hb
            obtain ⟨v, hv, s, hsS, hsv⟩ := hwalk u s0 p hu hs0S
            have hvAq : v ∈ Aq := Finset.mem_inter.mpr ⟨hv, Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨s, hsS, hsv⟩⟩⟩
            have := Finset.card_pos.mpr ⟨v, hvAq⟩; omega
          · have hA1 : Aq.card = 1 := by dsimp [Aq] at *; omega
            obtain ⟨u, huEq⟩ := Finset.card_eq_one.mp hA1
            have hu_mem : u ∈ Aq := huEq ▸ Finset.mem_singleton_self u
            have hu_fib : u ∈ cf i := (Finset.mem_inter.mp hu_mem).1
            obtain ⟨w, hwE⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hu_fib]; omega : 0 < ((cf i).erase u).card)
            have hwu : w ≠ u := (Finset.mem_erase.mp hwE).1
            have hw_fib : w ∈ cf i := (Finset.mem_erase.mp hwE).2
            obtain ⟨s0, hs0S⟩ := hSne
            have hs0_ne_u : s0 ≠ u := fun h => (Finset.mem_filter.mp hu_fib).2.1 (h ▸ hs0S)
            obtain ⟨p, hp⟩ := (h2.2 u).2 w (Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩)
              s0 (Finset.mem_erase.mpr ⟨hs0_ne_u, Finset.mem_univ s0⟩)
            have hwalk : ∀ a b : V, ∀ walk : G.Walk a b, a ∈ cf i → b ∈ S →
                (∀ x ∈ walk.support, x ≠ u) → ∃ v ∈ Aq, v ≠ u := by
              intro a b walk; induction walk with
              | nil => intro ha hb _; exact False.elim ((Finset.mem_filter.mp ha).2.1 hb)
              | @cons a m b ham _ ih =>
                intro ha hb hno; by_cases hmS : m ∈ S
                · exact ⟨a, Finset.mem_inter.mpr ⟨ha, Finset.mem_filter.mpr ⟨Finset.mem_univ a, m, hmS, ham.symm⟩⟩,
                    hno a (List.mem_cons_self)⟩
                · exact ih (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmS,
                    (hconst ⟨a, (Finset.mem_filter.mp ha).2.1⟩ ⟨m, hmS⟩ ham).symm.trans (Finset.mem_filter.mp ha).2.2⟩)
                    hb (fun x hx => hno x (List.mem_cons_of_mem _ hx))
            obtain ⟨v, hvAq, hvu⟩ := hwalk w s0 p hw_fib hs0S (fun x hx => (Finset.mem_erase.mp (hp x hx)).1)
            rw [huEq, Finset.mem_singleton] at hvAq; exact hvu hvAq
      let otherIdx := (Finset.univ : Finset (Fin 5)).erase i0
      let extSet := otherIdx.biUnion (fun i => cf i ∩ Finset.univ.filter (fun v => ∃ s ∈ S, G.Adj s v))
      have hext_sub : extSet ⊆ Finset.univ.filter (fun v : V => v ∉ D₀ ∧ ∃ u ∈ D₀, G.Adj u v) := fun v hv => by
        obtain ⟨i, hi, hv_int⟩ := Finset.mem_biUnion.mp hv
        have hine : i ≠ i0 := (Finset.mem_erase.mp hi).1
        have hvf : v ∈ cf i := (Finset.mem_inter.mp hv_int).1
        obtain ⟨s, hsS, hsv⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp hv_int).2).2
        have hvnotS : v ∉ S := (Finset.mem_filter.mp hvf).2.1
        have hvnotp0 : v ≠ p₀ := fun h => Finset.disjoint_left.mp (hcf_disj hine) hvf (h ▸ hp₀_mem)
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, fun h => (Finset.mem_insert.mp h).elim hvnotp0 hvnotS,
          s, Finset.mem_insert_of_mem hsS, hsv⟩
      have hext_pw : Set.PairwiseDisjoint (otherIdx : Set (Fin 5))
          (fun i => cf i ∩ Finset.univ.filter (fun v => ∃ s ∈ S, G.Adj s v)) := fun i1 _ i2 _ hne =>
        Finset.disjoint_of_subset_left Finset.inter_subset_left
          (Finset.disjoint_of_subset_right Finset.inter_subset_left (hcf_disj hne))
      have hext6 : 6 ≤ extSet.card := by
        rw [Finset.card_biUnion hext_pw]
        have hsub_ge2 : q_ge2 ⊆ otherIdx := fun j hj => Finset.mem_erase.mpr
          ⟨fun h => by have := (Finset.mem_filter.mp hj).2; rw [h, hi0_1] at this; omega, Finset.mem_univ j⟩
        have hsplit : ∑ i ∈ otherIdx, (cf i ∩ Finset.univ.filter (fun v => ∃ s ∈ S, G.Adj s v)).card =
            (∑ i ∈ q_ge2, (cf i ∩ Finset.univ.filter (fun v => ∃ s ∈ S, G.Adj s v)).card) +
            (∑ i ∈ otherIdx \ q_ge2, (cf i ∩ Finset.univ.filter (fun v => ∃ s ∈ S, G.Adj s v)).card) := by
          rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub_ge2]
        have hsumA : 2 * q_ge2.card ≤ ∑ i ∈ q_ge2, (cf i ∩ Finset.univ.filter (fun v => ∃ s ∈ S, G.Adj s v)).card :=
          (by simp [mul_comm] : 2 * q_ge2.card = ∑ _i ∈ q_ge2, 2).trans_le (Finset.sum_le_sum hfib_hit2)
        have hsumB : (otherIdx \ q_ge2).card ≤
            ∑ i ∈ otherIdx \ q_ge2, (cf i ∩ Finset.univ.filter (fun v => ∃ s ∈ S, G.Adj s v)).card := by
          calc (otherIdx \ q_ge2).card = ∑ _i ∈ otherIdx \ q_ge2, 1 := by simp
            _ ≤ ∑ i ∈ otherIdx \ q_ge2, (cf i ∩ Finset.univ.filter (fun v => ∃ s ∈ S, G.Adj s v)).card :=
              Finset.sum_le_sum fun i hi => by
                have hnot2 : i ∉ q_ge2 := (Finset.mem_sdiff.mp hi).2
                have hci1 : (cf i).card = 1 := by
                  have := Finset.card_pos.mpr (hcf_ne i)
                  by_contra hne1; exact hnot2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩)
                obtain ⟨u, huEq⟩ := Finset.card_eq_one.mp hci1
                have hu_fib : u ∈ cf i := huEq ▸ Finset.mem_singleton_self u
                have hdeg2 : 2 ≤ (G.neighborFinset u).card := by
                  rw [G.card_neighborFinset_eq_degree]; exact twoConn_min_deg_two G h2 (by omega) u
                obtain ⟨s, hsN⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset u).card)
                have hsu : G.Adj s u := ((G.mem_neighborFinset u s).mp hsN).symm
                have hsS : s ∈ S := by
                  by_contra hns
                  have hsm : s ∈ cf i := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hns,
                    (hconst ⟨u, (Finset.mem_filter.mp hu_fib).2.1⟩ ⟨s, hns⟩ hsu.symm).symm.trans
                      (Finset.mem_filter.mp hu_fib).2.2⟩
                  rw [huEq, Finset.mem_singleton] at hsm; exact G.loopless.irrefl u (hsm ▸ hsu)
                exact Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨hu_fib, Finset.mem_filter.mpr ⟨Finset.mem_univ u, s, hsS, hsu⟩⟩⟩
        have hc_oth : otherIdx.card = 4 := by rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
        have hc_sdiff : (otherIdx \ q_ge2).card = otherIdx.card - q_ge2.card := Finset.card_sdiff_of_subset hsub_ge2
        have hq2_le4 : q_ge2.card ≤ 4 := by rw [← hc_oth]; exact Finset.card_le_card hsub_ge2
        omega
      exact ls_ge_six_of_connected_ext G h2.1 D₀ hD₀_ne hD₀_conn (hext6.trans (Finset.card_le_card hext_sub))
    · push Not at hq2_ge2
      have hq1_nz_ge3 : 3 ≤ q1_nz.card := by
        let q1_all := Finset.univ.filter (fun i : Fin 5 => (cf i).card = 1)
        have hq1_ge4 : 4 ≤ q1_all.card := by
          have hd : Disjoint q1_all q_ge2 := Finset.disjoint_left.mpr fun i h1 h2 => by
            have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
          have hun : q1_all ∪ q_ge2 = Finset.univ := by
            ext i; simp only [q1_all, q_ge2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            have := Finset.card_pos.mpr (hcf_ne i); omega
          have hc5 : q1_all.card + q_ge2.card = 5 := by
            rw [← Finset.card_union_of_disjoint hd, hun, Finset.card_univ, Fintype.card_fin]
          omega
        have hsub : q1_all \ q_z ⊆ q1_nz := fun i hi => by
          obtain ⟨hi1, hiz⟩ := Finset.mem_sdiff.mp hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi1).2, fun h => hiz (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)⟩
        have hcard_sd : q1_all.card - q_z.card ≤ (q1_all \ q_z).card := by
          have := Finset.card_le_card_sdiff_add_card (s := q1_all) (t := q_z); omega
        exact (by omega : 3 ≤ q1_all.card - q_z.card).trans (hcard_sd.trans (Finset.card_le_card hsub))
      have he_sum : 13 ≤ ∑ s ∈ S, (G.neighborFinset s \ S).card := by
        have hswap : ∑ s ∈ S, (G.neighborFinset s \ S).card =
            ∑ i : Fin (S.card + 2), ∑ v ∈ cutFiber S f i, (G.neighborFinset v ∩ S).card := by
          calc ∑ s ∈ S, (G.neighborFinset s \ S).card
              = ∑ s ∈ S, ∑ v ∈ Sᶜ, (if G.Adj s v then 1 else 0) := by
                refine Finset.sum_congr rfl fun s _ => ?_
                rw [← Finset.card_filter]; congr 1; ext v
                simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_compl, G.mem_neighborFinset]; tauto
            _ = ∑ v ∈ Sᶜ, ∑ s ∈ S, (if G.Adj s v then 1 else 0) := Finset.sum_comm
            _ = ∑ v ∈ Sᶜ, (G.neighborFinset v ∩ S).card := by
                refine Finset.sum_congr rfl fun v _ => ?_
                rw [← Finset.card_filter]; congr 1; ext s
                simp only [Finset.mem_inter, Finset.mem_filter, G.mem_neighborFinset, adj_comm]; tauto
            _ = ∑ i : Fin (S.card + 2), ∑ v ∈ cutFiber S f i, (G.neighborFinset v ∩ S).card := by
                have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (S.card + 2))) (fun i => cutFiber S f i) :=
                  fun i _ j _ hij => cutFiber_disjoint S f hij
                have hun : Finset.univ.biUnion (fun i => cutFiber S f i) = Sᶜ := by
                  ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_compl, cutFiber, Finset.mem_filter]
                  exact ⟨fun ⟨_, hv, _⟩ => hv, fun hv => ⟨f ⟨v, hv⟩, hv, rfl⟩⟩
                rw [← hun, Finset.sum_biUnion hdisj]
        have hcast : ∑ i : Fin (S.card + 2), ∑ v ∈ cutFiber S f i, (G.neighborFinset v ∩ S).card =
            ∑ i : Fin 5, ∑ v ∈ cf i, (G.neighborFinset v ∩ S).card :=
          Finset.sum_equiv (finCongr (by omega : S.card + 2 = 5)) (by simp) (fun i _ => rfl)
        rw [hswap, hcast]
        have hq1_edge : ∀ i ∈ q1_nz, 3 ≤ ∑ v ∈ cf i, (G.neighborFinset v ∩ S).card := fun i hi => by
          obtain ⟨u, huEq⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hi).2.1
          have hu_fib : u ∈ cf i := huEq ▸ Finset.mem_singleton_self u
          have huz : u ≠ z := fun h => (Finset.mem_filter.mp hi).2.2 (h ▸ hu_fib)
          have hsub : G.neighborFinset u ⊆ S := fun w hw => by
            by_contra hwS
            have hwm : w ∈ cf i := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwS,
              (hconst ⟨u, (Finset.mem_filter.mp hu_fib).2.1⟩ ⟨w, hwS⟩ ((G.mem_neighborFinset u w).mp hw)).symm.trans
                (Finset.mem_filter.mp hu_fib).2.2⟩
            rw [huEq, Finset.mem_singleton] at hwm
            exact G.loopless.irrefl u (hwm ▸ (G.mem_neighborFinset u w).mp hw)
          rw [huEq, Finset.sum_singleton, Finset.inter_eq_left.mpr hsub, G.card_neighborFinset_eq_degree]
          exact hrest u huz
        have hother_edge : ∀ i : Fin 5, i ∉ q1_nz → 2 ≤ ∑ v ∈ cf i, (G.neighborFinset v ∩ S).card := fun i _ => by
          by_cases hci1 : (cf i).card = 1
          · obtain ⟨u, huEq⟩ := Finset.card_eq_one.mp hci1
            have hu_fib : u ∈ cf i := huEq ▸ Finset.mem_singleton_self u
            have hsub : G.neighborFinset u ⊆ S := fun w hw => by
              by_contra hwS
              have hwm : w ∈ cf i := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwS,
                (hconst ⟨u, (Finset.mem_filter.mp hu_fib).2.1⟩ ⟨w, hwS⟩ ((G.mem_neighborFinset u w).mp hw)).symm.trans
                  (Finset.mem_filter.mp hu_fib).2.2⟩
              rw [huEq, Finset.mem_singleton] at hwm
              exact G.loopless.irrefl u (hwm ▸ (G.mem_neighborFinset u w).mp hw)
            rw [huEq, Finset.sum_singleton, Finset.inter_eq_left.mpr hsub, G.card_neighborFinset_eq_degree]
            exact twoConn_min_deg_two G h2 (by omega) u
          · have hci2 : 2 ≤ (cf i).card := by
              have := Finset.card_pos.mpr (hcf_ne i); omega
            have h2hit : 2 ≤ (cf i ∩ Finset.univ.filter (fun v => ∃ s ∈ S, G.Adj s v)).card := by
              let Aq := cf i ∩ Finset.univ.filter (fun v => ∃ s ∈ S, G.Adj s v)
              by_contra hlt
              by_cases hA0 : Aq.card = 0
              · obtain ⟨u, hu⟩ := hcf_ne i
                obtain ⟨s0, hs0S⟩ := hSne; obtain ⟨p⟩ := h2.1 u s0
                have hwalk : ∀ a b : V, ∀ w : G.Walk a b, a ∈ cf i → b ∈ S →
                    ∃ v ∈ cf i, ∃ s ∈ S, G.Adj s v := by
                  intro a b w; induction w with
                  | nil => intro ha hb; exact False.elim ((Finset.mem_filter.mp ha).2.1 hb)
                  | @cons a m b ham _ ih =>
                    intro ha hb; by_cases hmS : m ∈ S
                    · exact ⟨a, ha, m, hmS, ham.symm⟩
                    · exact ih (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmS,
                        (hconst ⟨a, (Finset.mem_filter.mp ha).2.1⟩ ⟨m, hmS⟩ ham).symm.trans (Finset.mem_filter.mp ha).2.2⟩) hb
                obtain ⟨v, hv, s, hsS, hsv⟩ := hwalk u s0 p hu hs0S
                have hvAq : v ∈ Aq := Finset.mem_inter.mpr ⟨hv, Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨s, hsS, hsv⟩⟩⟩
                have := Finset.card_pos.mpr ⟨v, hvAq⟩; omega
              · have hA1 : Aq.card = 1 := by dsimp [Aq] at *; omega
                obtain ⟨u, huEq⟩ := Finset.card_eq_one.mp hA1
                have hu_fib : u ∈ cf i := (Finset.mem_inter.mp (huEq ▸ Finset.mem_singleton_self u)).1
                obtain ⟨w, hwE⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hu_fib]; omega : 0 < ((cf i).erase u).card)
                obtain ⟨s0, hs0S⟩ := hSne
                have hs0_ne_u : s0 ≠ u := fun h => (Finset.mem_filter.mp hu_fib).2.1 (h ▸ hs0S)
                obtain ⟨p, hp⟩ := (h2.2 u).2 w (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hwE).1, Finset.mem_univ w⟩)
                  s0 (Finset.mem_erase.mpr ⟨hs0_ne_u, Finset.mem_univ s0⟩)
                have hwalk : ∀ a b : V, ∀ walk : G.Walk a b, a ∈ cf i → b ∈ S →
                    (∀ x ∈ walk.support, x ≠ u) → ∃ v ∈ Aq, v ≠ u := by
                  intro a b walk; induction walk with
                  | nil => intro ha hb _; exact False.elim ((Finset.mem_filter.mp ha).2.1 hb)
                  | @cons a m b ham _ ih =>
                    intro ha hb hno; by_cases hmS : m ∈ S
                    · exact ⟨a, Finset.mem_inter.mpr ⟨ha, Finset.mem_filter.mpr ⟨Finset.mem_univ a, m, hmS, ham.symm⟩⟩, hno a (List.mem_cons_self)⟩
                    · exact ih (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmS,
                        (hconst ⟨a, (Finset.mem_filter.mp ha).2.1⟩ ⟨m, hmS⟩ ham).symm.trans (Finset.mem_filter.mp ha).2.2⟩)
                        hb (fun x hx => hno x (List.mem_cons_of_mem _ hx))
                obtain ⟨v, hvAq, hvu⟩ := hwalk w s0 p (Finset.mem_erase.mp hwE).2 hs0S (fun x hx => (Finset.mem_erase.mp (hp x hx)).1)
                rw [huEq, Finset.mem_singleton] at hvAq; exact hvu hvAq
            have hsub_sum : (cf i ∩ Finset.univ.filter (fun v => ∃ s ∈ S, G.Adj s v)).card ≤
                ∑ v ∈ cf i, (G.neighborFinset v ∩ S).card := by
              calc (cf i ∩ Finset.univ.filter (fun v => ∃ s ∈ S, G.Adj s v)).card
                  = ∑ _v ∈ cf i ∩ Finset.univ.filter (fun v => ∃ s ∈ S, G.Adj s v), 1 := by simp
                _ ≤ ∑ v ∈ cf i ∩ Finset.univ.filter (fun v => ∃ s ∈ S, G.Adj s v), (G.neighborFinset v ∩ S).card :=
                  Finset.sum_le_sum fun v hv => by
                    obtain ⟨s, hsS, hsv⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2
                    exact Finset.card_pos.mpr ⟨s, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v s).mpr hsv.symm, hsS⟩⟩
                _ ≤ ∑ v ∈ cf i, (G.neighborFinset v ∩ S).card :=
                  Finset.sum_le_sum_of_subset Finset.inter_subset_left
            omega
        have hsplit : ∑ i : Fin 5, ∑ v ∈ cf i, (G.neighborFinset v ∩ S).card =
            (∑ i ∈ q1_nz, ∑ v ∈ cf i, (G.neighborFinset v ∩ S).card) +
            (∑ i ∈ Finset.univ \ q1_nz, ∑ v ∈ cf i, (G.neighborFinset v ∩ S).card) := by
          rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
        have h1' : 3 * q1_nz.card ≤ ∑ i ∈ q1_nz, ∑ v ∈ cf i, (G.neighborFinset v ∩ S).card :=
          (by simp [mul_comm] : 3 * q1_nz.card = ∑ _i ∈ q1_nz, 3).trans_le (Finset.sum_le_sum hq1_edge)
        have h2' : 2 * (Finset.univ \ q1_nz).card ≤ ∑ i ∈ Finset.univ \ q1_nz, ∑ v ∈ cf i, (G.neighborFinset v ∩ S).card :=
          (by simp [mul_comm] : 2 * (Finset.univ \ q1_nz).card = ∑ _i ∈ Finset.univ \ q1_nz, 2).trans_le
            (Finset.sum_le_sum fun i hi => hother_edge i (Finset.mem_sdiff.mp hi).2)
        have hsd : (Finset.univ \ q1_nz).card = 5 - q1_nz.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      have hex_s0 : ∃ s₀ ∈ S, 5 ≤ (G.neighborFinset s₀ \ S).card := by
        by_contra hno; push Not at hno
        have hle : ∑ s ∈ S, (G.neighborFinset s \ S).card ≤ ∑ _s ∈ S, 4 :=
          Finset.sum_le_sum fun s hs => Nat.lt_succ_iff.mp (hno s hs)
        rw [Finset.sum_const, smul_eq_mul, hS3] at hle; omega
      obtain ⟨s₀, hs₀S, hs₀5⟩ := hex_s0
      have hp₀_adj_s₀ : G.Adj s₀ p₀ := ((G.mem_neighborFinset p₀ s₀).mp (hNp₀_eq_S.symm ▸ hs₀S)).symm
      have hp₀_in_ext : p₀ ∈ G.neighborFinset s₀ \ S :=
        Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset s₀ p₀).mpr hp₀_adj_s₀, hp₀S⟩
      let S₁ := S.erase s₀
      have hS₁_adj : ∀ u ∈ S₁, G.Adj p₀ u := fun u hu =>
        (G.mem_neighborFinset p₀ u).mp (hNp₀_eq_S.symm ▸ (Finset.mem_erase.mp hu).2)
      have hS₁_disj : ∀ u ∈ S₁, u ≠ s₀ ∧ u ∉ G.neighborFinset s₀ \ S := fun u hu =>
        ⟨(Finset.mem_erase.mp hu).1, fun hm => (Finset.mem_sdiff.mp hm).2 (Finset.mem_erase.mp hu).2⟩
      have hS₁_card : 2 ≤ S₁.card := by rw [Finset.card_erase_of_mem hs₀S, hS3]
      exact ls_ge_six_of_star_plus_leaf_star_tc G h2.1 s₀ (G.neighborFinset s₀ \ S)
        (fun w hw => (G.mem_neighborFinset s₀ w).mp (Finset.mem_sdiff.mp hw).1)
        hs₀5 hp₀_in_ext S₁ hS₁_adj hS₁_disj hS₁_card
  · -- `S.card = 4`: `hn10 = 10` (`4 + 6 = 10`), all 6 fibers are singletons (`5` of `≠ z`), `≥ 17` edges into `S`!
    let cf6 : Fin 6 → Finset V := fun i => cutFiber S f ⟨i.1, by omega⟩
    have hcf6_disj : ∀ {i j : Fin 6}, i ≠ j → Disjoint (cf6 i) (cf6 j) := fun hij =>
      cutFiber_disjoint S f (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h)))
    have hcf6_ne : ∀ i : Fin 6, (cf6 i).Nonempty := fun i => cutFiber_nonempty S f hsurj ⟨i.1, by omega⟩
    have hq_all1 : ∀ i : Fin 6, (cf6 i).card = 1 := fun i => by
      have hpos : ∀ j : Fin 6, 1 ≤ (cf6 j).card := fun j => Finset.card_pos.mpr (hcf6_ne j)
      have hsum6 : ∑ j : Fin 6, (cf6 j).card ≤ 6 := by
        have hsum' : ∑ j : Fin (S.card + 2), (cutFiber S f j).card = ∑ j : Fin 6, (cf6 j).card :=
          Finset.sum_equiv (finCongr (by omega : S.card + 2 = 6)) (by simp) (fun j _ => rfl)
        omega
      have hother : 5 ≤ ∑ j ∈ (Finset.univ : Finset (Fin 6)).erase i, (cf6 j).card := by
        calc 5 = ∑ _j ∈ (Finset.univ : Finset (Fin 6)).erase i, 1 := by
              rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          _ ≤ ∑ j ∈ (Finset.univ : Finset (Fin 6)).erase i, (cf6 j).card := Finset.sum_le_sum fun j _ => hpos j
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum6
      have := hpos i; omega
    have he_sum : 17 ≤ ∑ s ∈ S, (G.neighborFinset s \ S).card := by
      have hswap : ∑ s ∈ S, (G.neighborFinset s \ S).card =
          ∑ i : Fin 6, ∑ v ∈ cf6 i, (G.neighborFinset v ∩ S).card := by
        calc ∑ s ∈ S, (G.neighborFinset s \ S).card
            = ∑ v ∈ Sᶜ, (G.neighborFinset v ∩ S).card := by
              have h1 : ∑ s ∈ S, (G.neighborFinset s \ S).card = ∑ s ∈ S, ∑ v ∈ Sᶜ, (if G.Adj s v then 1 else 0) :=
                Finset.sum_congr rfl fun s _ => by
                  rw [← Finset.card_filter]; congr 1; ext v
                  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_compl, G.mem_neighborFinset]; tauto
              rw [h1, Finset.sum_comm]
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [← Finset.card_filter]; congr 1; ext s
              simp only [Finset.mem_inter, Finset.mem_filter, G.mem_neighborFinset, adj_comm]; tauto
          _ = ∑ i : Fin (S.card + 2), ∑ v ∈ cutFiber S f i, (G.neighborFinset v ∩ S).card := by
              have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (S.card + 2))) (fun i => cutFiber S f i) :=
                fun i _ j _ hij => cutFiber_disjoint S f hij
              have hun : Finset.univ.biUnion (fun i => cutFiber S f i) = Sᶜ := by
                ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_compl, cutFiber, Finset.mem_filter]
                exact ⟨fun ⟨_, hv, _⟩ => hv, fun hv => ⟨f ⟨v, hv⟩, hv, rfl⟩⟩
              rw [← hun, Finset.sum_biUnion hdisj]
          _ = ∑ i : Fin 6, ∑ v ∈ cf6 i, (G.neighborFinset v ∩ S).card :=
              Finset.sum_equiv (finCongr (by omega : S.card + 2 = 6)) (by simp) (fun i _ => rfl)
      rw [hswap]
      have hfiber_deg : ∀ i : Fin 6,
          (if z ∈ cf6 i then 2 else 3) ≤ ∑ v ∈ cf6 i, (G.neighborFinset v ∩ S).card := fun i => by
        obtain ⟨u, huEq⟩ := Finset.card_eq_one.mp (hq_all1 i)
        have hu_fib : u ∈ cf6 i := huEq ▸ Finset.mem_singleton_self u
        have hsub : G.neighborFinset u ⊆ S := fun w hw => by
          by_contra hwS
          have hwm : w ∈ cf6 i := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwS,
            (hconst ⟨u, (Finset.mem_filter.mp hu_fib).2.1⟩ ⟨w, hwS⟩ ((G.mem_neighborFinset u w).mp hw)).symm.trans
              (Finset.mem_filter.mp hu_fib).2.2⟩
          rw [huEq, Finset.mem_singleton] at hwm
          exact G.loopless.irrefl u (hwm ▸ (G.mem_neighborFinset u w).mp hw)
        rw [huEq, Finset.sum_singleton, Finset.inter_eq_left.mpr hsub, G.card_neighborFinset_eq_degree]
        split_ifs with hzi
        · exact twoConn_min_deg_two G h2 (by omega) u
        · exact hrest u (fun h => hzi (huEq ▸ h ▸ hu_fib))
      let q_z6 := Finset.univ.filter (fun i : Fin 6 => z ∈ cf6 i)
      have hqz6_le1 : q_z6.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj => by
        by_contra hij
        exact Finset.disjoint_left.mp (hcf6_disj hij) (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
      have hlb : ∑ i : Fin 6, (if z ∈ cf6 i then 2 else 3) = 18 - q_z6.card := by
        have hif : ∀ i : Fin 6, (if z ∈ cf6 i then 2 else 3) + (if z ∈ cf6 i then 1 else 0) = 3 := fun i => by
          split_ifs <;> omega
        have hsum_add : (∑ i : Fin 6, (if z ∈ cf6 i then 2 else 3)) +
            (∑ i : Fin 6, (if z ∈ cf6 i then 1 else 0)) = 18 := by
          rw [← Finset.sum_add_distrib]
          calc ∑ i : Fin 6, ((if z ∈ cf6 i then 2 else 3) + (if z ∈ cf6 i then 1 else 0))
              = ∑ _i : Fin 6, 3 := Finset.sum_congr rfl fun i _ => hif i
            _ = 18 := by simp
        have hqz_eq : ∑ i : Fin 6, (if z ∈ cf6 i then 1 else 0) = q_z6.card := by
          rw [← Finset.card_filter]
        omega
      have hge_lb : ∑ i : Fin 6, (if z ∈ cf6 i then 2 else 3) ≤
          ∑ i : Fin 6, ∑ v ∈ cf6 i, (G.neighborFinset v ∩ S).card :=
        Finset.sum_le_sum fun i _ => hfiber_deg i
      omega
    have hex_s0 : ∃ s₀ ∈ S, 5 ≤ (G.neighborFinset s₀ \ S).card := by
      by_contra hno; push Not at hno
      have hle : ∑ s ∈ S, (G.neighborFinset s \ S).card ≤ ∑ _s ∈ S, 4 :=
        Finset.sum_le_sum fun s hs => Nat.lt_succ_iff.mp (hno s hs)
      rw [Finset.sum_const, smul_eq_mul, hS4] at hle; omega
    obtain ⟨s₀, hs₀S, hs₀5⟩ := hex_s0
    have hex_w0 : ∃ w₀ ∈ G.neighborFinset s₀ \ S, w₀ ≠ z := by
      obtain ⟨w1, hw1⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset s₀ \ S).card)
      by_cases hw1z : w1 = z
      · obtain ⟨w2, hw2⟩ := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem hw1]; omega : 0 < ((G.neighborFinset s₀ \ S).erase w1).card)
        exact ⟨w2, (Finset.mem_erase.mp hw2).2, fun h => (Finset.mem_erase.mp hw2).1 (h.trans hw1z.symm)⟩
      · exact ⟨w1, hw1, hw1z⟩
    obtain ⟨w₀, hw₀_ext, hw₀z⟩ := hex_w0
    have hw₀_notS : w₀ ∉ S := (Finset.mem_sdiff.mp hw₀_ext).2
    have hNw₀_sub_S : G.neighborFinset w₀ ⊆ S := fun u hu => by
      by_contra huS
      let iw : Fin 6 := ⟨(f ⟨w₀, hw₀_notS⟩).1, by have := (f ⟨w₀, hw₀_notS⟩).2; omega⟩
      have hiw1 : (cf6 iw).card = 1 := hq_all1 iw
      have hw_fib : w₀ ∈ cf6 iw := Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, hw₀_notS, Fin.ext rfl⟩
      have hu_fib : u ∈ cf6 iw := Finset.mem_filter.mpr ⟨Finset.mem_univ u, huS,
        Fin.ext (congrArg Fin.val ((hconst ⟨w₀, hw₀_notS⟩ ⟨u, huS⟩ ((G.mem_neighborFinset w₀ u).mp hu)).symm))⟩
      have hweq : cf6 iw = {w₀} := Finset.eq_of_subset_of_card_le
        (fun x hx => by have := Finset.card_le_one.mp (by omega : (cf6 iw).card ≤ 1) x hx w₀ hw_fib; exact Finset.mem_singleton.mpr this)
        (by rw [Finset.card_singleton]; omega)
      rw [hweq, Finset.mem_singleton] at hu_fib
      exact G.loopless.irrefl w₀ (hu_fib ▸ (G.mem_neighborFinset w₀ u).mp hu)
    let S₁ := G.neighborFinset w₀ \ {s₀}
    have hS₁_adj : ∀ u ∈ S₁, G.Adj w₀ u := fun u hu =>
      (G.mem_neighborFinset w₀ u).mp (Finset.mem_sdiff.mp hu).1
    have hS₁_disj : ∀ u ∈ S₁, u ≠ s₀ ∧ u ∉ G.neighborFinset s₀ \ S := fun u hu =>
      ⟨fun h => (Finset.mem_sdiff.mp hu).2 (Finset.mem_singleton.mpr h),
        fun hm => (Finset.mem_sdiff.mp hm).2 (hNw₀_sub_S (Finset.mem_sdiff.mp hu).1)⟩
    have hS₁_card : 2 ≤ S₁.card := by
      have hs₀_in : s₀ ∈ G.neighborFinset w₀ :=
        (G.mem_neighborFinset w₀ s₀).mpr ((G.mem_neighborFinset s₀ w₀).mp (Finset.mem_sdiff.mp hw₀_ext).1).symm
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hs₀_in), Finset.card_singleton,
        G.card_neighborFinset_eq_degree]
      have := hrest w₀ hw₀z; omega
    exact ls_ge_six_of_star_plus_leaf_star_tc G h2.1 s₀ (G.neighborFinset s₀ \ S)
      (fun w hw => (G.mem_neighborFinset s₀ w).mp (Finset.mem_sdiff.mp hw).1)
      hs₀5 hw₀_ext S₁ hS₁_adj hS₁_disj hS₁_card

theorem delZ_s3_9_10_twoConn [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h2 : IsTwoConnected G) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hdz : G.degree z < 3) (hn9 : 9 ≤ Fintype.card V) (hn10 : Fintype.card V ≤ 10)
    (hLs : Ls G < 6) : IsTraceable G := by
  have htoughJ : IsOneTough (JoinK1 G) := by
    by_contra hnot
    have h6 := not_oneTough_joinK1_ls_ge_6 G h2 z hdz hrest hn9 hn10 hnot
    linarith
  let J := JoinK1 G
  have hcardJ : Fintype.card (Option V) = Fintype.card V + 1 := Fintype.card_option
  have hminJ : ∀ w : Option V, 3 ≤ J.degree w := fun w => by
    cases w with
    | none => rw [degree_joinK1_none]; omega
    | some v =>
      rw [degree_joinK1_some]
      by_cases hvz : v = z
      · rw [hvz]; have := twoConn_min_deg_two G h2 (by omega) z; omega
      · have := hrest v hvz; omega
  have hsigma3 : ∀ x y w : Option V, x ≠ y → x ≠ w → y ≠ w →
      ¬ J.Adj x y → ¬ J.Adj x w → ¬ J.Adj y w →
      11 ≤ J.degree x + J.degree y + J.degree w := by
    intro x y w hxy hxw hyw hnxy hnxw hnyw
    cases x with
    | none => cases y with | none => exact absurd rfl hxy | some _ => exact absurd (by trivial : J.Adj none (some _)) hnxy
    | some vx => cases y with
      | none => exact absurd (by trivial : J.Adj (some vx) none) hnxy
      | some vy => cases w with
        | none => exact absurd (by trivial : J.Adj (some vx) none) hnxw
        | some vw =>
          rw [degree_joinK1_some, degree_joinK1_some, degree_joinK1_some]
          have hdz2 : 2 ≤ G.degree z := twoConn_min_deg_two G h2 (by omega) z
          by_cases hxz : vx = z
          · have hyz : vy ≠ z := fun h => hxy (congrArg some (hxz.trans h.symm))
            have hwz : vw ≠ z := fun h => hxw (congrArg some (hxz.trans h.symm))
            have := hrest vy hyz; have := hrest vw hwz; rw [hxz]; omega
          · by_cases hyz : vy = z
            · have hwz : vw ≠ z := fun h => hyw (congrArg some (hyz.trans h.symm))
              have := hrest vx hxz; have := hrest vw hwz; rw [hyz]; omega
            · by_cases hwz : vw = z
              · have := hrest vx hxz; have := hrest vy hyz; rw [hwz]; omega
              · have := hrest vx hxz; have := hrest vy hyz; have := hrest vw hwz; omega
  have hsigma3_n : ∀ x y w : Option V, x ≠ y → x ≠ w → y ≠ w →
      ¬ J.Adj x y → ¬ J.Adj x w → ¬ J.Adj y w →
      Fintype.card (Option V) ≤ J.degree x + J.degree y + J.degree w := fun x y w h1 h2 h3 h4 h5 h6 => by
    have := hsigma3 x y w h1 h2 h3 h4 h5 h6; omega
  obtain ⟨ℓ, C₀, hmax⟩ := exists_max_cycleVec J (exists_cycle_of_minDeg_ge2 J (fun v => by have := hminJ v; omega))
  have hℓ_le : ℓ ≤ Fintype.card (Option V) := by
    have hc := Finset.card_le_card (Finset.subset_univ C₀.verts); rwa [C₀.card_verts, Finset.card_univ] at hc
  by_cases hℓ_eq : ℓ = Fintype.card (Option V)
  · exact isTraceable_of_hamCycle_joinK1 G (hℓ_eq ▸ C₀)
  · by_cases hex_v0 : ∃ v₀ : Option V, v₀ ∉ C₀.verts ∧ v₀ ≠ some z
    · exfalso
      have hℓ_lt : ℓ < Fintype.card (Option V) := by omega
      obtain ⟨v₀, hv₀, hv₀_nez⟩ := hex_v0
      have hv₀_deg : 11 ≤ 3 * J.degree v₀ := by
        cases v₀ with
        | none => rw [degree_joinK1_none]; omega
        | some v =>
          rw [degree_joinK1_some]
          have hvz : v ≠ z := fun h => hv₀_nez (congrArg some h)
          have := hrest v hvz; omega
      have hdom_all : ∀ C : CycleVec J ℓ, ∀ x ∉ C.verts, ∀ y ∉ C.verts, ¬ J.Adj x y := fun C x hx y hy =>
        bmsv_theorem5 J htoughJ hsigma3_n C hmax x y hx hy
      have hσ3_ge : Fintype.card (Option V) ≤ 11 := by omega
      obtain ⟨I, hI_indep, hI_card, hNI_card⟩ :=
        hoa_theorem1 J htoughJ hmax hdom_all hℓ_lt hσ3_ge hsigma3 ⟨C₀, v₀, hv₀, hv₀_deg⟩
      have hIne : I.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x₀, hx₀I⟩ := hIne
      have hN_ne : (Finset.univ.filter (fun w : Option V => ∃ x ∈ I, J.Adj x w)).Nonempty := by
        have hd : 0 < J.degree x₀ := by have := hminJ x₀; omega
        rw [← J.card_neighborFinset_eq_degree] at hd
        obtain ⟨y, hy⟩ := Finset.card_pos.mp hd
        exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, x₀, hx₀I, (J.mem_neighborFinset x₀ y).mp hy⟩⟩
      exact not_exists_oneTough_indep_tight J htoughJ I hI_indep hN_ne (Or.inl (by omega))
    · -- `Option V \ C₀.verts = {some z}`
      exfalso
      have hall_nez : ∀ v₀ : Option V, v₀ ≠ some z → v₀ ∈ C₀.verts := fun v₀ hv => by
        by_contra hnot
        exact hex_v0 ⟨v₀, hnot, hv⟩
      have hsub_er : Finset.univ.erase (some z) ⊆ C₀.verts := fun v₀ hv =>
        hall_nez v₀ (Finset.mem_erase.mp hv).1
      have hcard_er : (Finset.univ.erase (some z)).card = Fintype.card V := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_option]
        omega
      have hℓ_eq_n : ℓ = Fintype.card V := by
        have hc := Finset.card_le_card hsub_er
        rw [hcard_er, C₀.card_verts] at hc
        omega
      have hC₀_verts : C₀.verts = Finset.univ.erase (some z) :=
        (Finset.eq_of_subset_of_card_le hsub_er (by rw [hcard_er, C₀.card_verts, hℓ_eq_n])).symm
      -- Extract `IsTraceable (G.induce {v : V | v ≠ z})` from `C₀` by removing `none`
      have hnone_mem : (none : Option V) ∈ C₀.verts := hall_nez none (by simp)
      obtain ⟨r, hr⟩ := (CycleVec.mem_verts C₀).mp hnone_mem
      let m := ℓ - 1
      have hm_eq : m + 1 = ℓ := by omega
      let idx (t : Fin m) : Fin ℓ := ⟨(r.1 + 1 + t.1) % ℓ, Nat.mod_lt _ (by omega)⟩
      have hidx_inj : Function.Injective idx := by
        intro a b hab
        have h1 := congrArg Fin.val hab
        dsimp [idx] at h1
        by_cases ha : r.1 + 1 + a.1 < ℓ
        · by_cases hb : r.1 + 1 + b.1 < ℓ
          · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1; exact Fin.ext (by omega)
          · have hmb : (r.1 + 1 + b.1) % ℓ = r.1 + 1 + b.1 - ℓ := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [Nat.mod_eq_of_lt ha, hmb] at h1; exact Fin.ext (by omega)
        · by_cases hb : r.1 + 1 + b.1 < ℓ
          · have hma : (r.1 + 1 + a.1) % ℓ = r.1 + 1 + a.1 - ℓ := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hma, Nat.mod_eq_of_lt hb] at h1; exact Fin.ext (by omega)
          · have hma : (r.1 + 1 + a.1) % ℓ = r.1 + 1 + a.1 - ℓ := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            have hmb : (r.1 + 1 + b.1) % ℓ = r.1 + 1 + b.1 - ℓ := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hma, hmb] at h1; exact Fin.ext (by omega)
      have hidx_ne_none : ∀ t : Fin m, C₀.f (idx t) ≠ none := fun t heq => by
        have h1 := congrArg Fin.val (C₀.inj (heq.trans hr.symm))
        dsimp [idx] at h1
        by_cases hlt : r.1 + 1 + t.1 < ℓ
        · rw [Nat.mod_eq_of_lt hlt] at h1; omega
        · have hsub : (r.1 + 1 + t.1) % ℓ = r.1 + 1 + t.1 - ℓ := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at h1; omega
      have hidx_ne_z : ∀ t : Fin m, C₀.f (idx t) ≠ some z := fun t heq => by
        have hm : C₀.f (idx t) ∈ C₀.verts := (CycleVec.mem_verts C₀).mpr ⟨idx t, rfl⟩
        rw [heq, hC₀_verts] at hm
        exact (Finset.mem_erase.mp hm).1 rfl
      let g : Fin m → {v : V | v ≠ z} := fun t =>
        ⟨Option.get (C₀.f (idx t)) (Option.isSome_iff_ne_none.mpr (hidx_ne_none t)),
          fun hvz => hidx_ne_z t ((Option.some_get _).symm.trans (congrArg some hvz))⟩
      have hg_some : ∀ t : Fin m, some (g t).1 = C₀.f (idx t) := fun t => Option.some_get _
      have hginj : Function.Injective g := fun a b hab => by
        have h1 := congrArg some (congrArg Subtype.val hab)
        rw [hg_some a, hg_some b] at h1
        exact hidx_inj (C₀.inj h1)
      let k := m - 1
      have hk1 : k + 1 = m := by omega
      have hcardH : Fintype.card {v : V | v ≠ z} = m := by
        have hsub : (Finset.univ.filter fun x : V => x ∈ ({v : V | v ≠ z} : Set V)) =
            Finset.univ.erase z := by ext x; simp
        rw [Fintype.card_subtype, hsub, Finset.card_erase_of_mem (Finset.mem_univ z),
          Finset.card_univ]
        omega
      let P : PathVec (G.induce {v : V | v ≠ z}) k :=
        { f := fun t => g ⟨t.1, by omega⟩
          inj := fun a b h => Fin.ext (by have := congrArg Fin.val (hginj h); dsimp at this; exact this)
          adj := fun t => by
            have hadj := C₀.adj (idx ⟨t.1, by omega⟩)
            have hnext : (⟨((idx ⟨t.1, by omega⟩).1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩ : Fin ℓ) =
                idx ⟨t.1 + 1, by omega⟩ := by
              apply Fin.ext; dsimp [idx]
              rw [Nat.mod_add_mod]
              have : r.1 + 1 + t.1 + 1 = r.1 + 1 + (t.1 + 1) := by omega
              rw [this]
            rw [hnext, ← hg_some ⟨t.1, by omega⟩, ← hg_some ⟨t.1 + 1, by omega⟩] at hadj
            exact hadj }
      have htrH : IsTraceable (G.induce {v : V | v ≠ z}) := by
        have hk_card : k + 1 = Fintype.card {v : V | v ≠ z} := by omega
        exact ⟨P.f 0, P.f (Fin.last k), PathVec.toWalkAux k P.f P.adj,
          P.isHamiltonian_of_card_eq hk_card⟩
      -- Prove `¬ IsTraceable G` via `hmax` (`ℓ = n < n + 1`)
      have hntr : ¬ IsTraceable G := by
        rintro ⟨u, v, w, (hw : w.IsHamiltonian)⟩
        have hnd : w.support.Nodup := hw.isPath.support_nodup
        have hlen_sup : w.support.length = Fintype.card V := by
          have hsub : w.support.toFinset = Finset.univ := by
            ext x; simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
            exact hw.mem_support x
          have hc := congrArg Finset.card hsub
          rw [List.toFinset_card_of_nodup hnd, Finset.card_univ] at hc
          exact hc
        let gv : Fin (Fintype.card V) → V := fun i => w.support.get ⟨i.1, by omega⟩
        have hgv_inj : Function.Injective gv := fun i j hij => by
          have hsub : w.support[i.1]'(by omega) = w.support[j.1]'(by omega) := hij
          exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hsub)
        have hgv_adj : ∀ i : Fin (Fintype.card V - 1),
            G.Adj (gv ⟨i.1, by omega⟩) (gv ⟨i.1 + 1, by omega⟩) := fun i =>
          (List.isChain_iff_getElem.mp w.isChain_adj_support) i.1 (by omega)
        let C : CycleVec J (Fintype.card (Option V)) :=
          { hm := by rw [Fintype.card_option]; omega
            f := fun i => if hi : i.1 < Fintype.card V then some (gv ⟨i.1, hi⟩) else none
            inj := fun a b hab => by
              dsimp only at hab
              by_cases ha : a.1 < Fintype.card V <;> by_cases hb : b.1 < Fintype.card V
              · rw [dif_pos ha, dif_pos hb] at hab
                have := congrArg Fin.val (hgv_inj (Option.some.inj hab))
                exact Fin.ext (by simpa using this)
              · rw [dif_pos ha, dif_neg hb] at hab
                cases hab
              · rw [dif_neg ha, dif_pos hb] at hab
                cases hab
              · exact Fin.ext (by rw [Fintype.card_option] at a b; omega)
            adj := fun i => by
              have hcard_opt : Fintype.card (Option V) = Fintype.card V + 1 := Fintype.card_option
              by_cases hi1 : i.1 + 1 < Fintype.card V
              · have hi0 : i.1 < Fintype.card V := by omega
                have hmod : (i.1 + 1) % Fintype.card (Option V) = i.1 + 1 :=
                  Nat.mod_eq_of_lt (by omega)
                dsimp only
                rw [dif_pos hi0, dif_pos (by rw [hmod]; exact hi1)]
                have hidx1 : (⟨((i.1 + 1) % Fintype.card (Option V)), by rw [hmod]; exact hi1⟩ :
                    Fin (Fintype.card V)) = ⟨i.1 + 1, hi1⟩ := Fin.ext (by dsimp; exact hmod)
                rw [hidx1]
                exact hgv_adj ⟨i.1, by omega⟩
              · by_cases hi0 : i.1 < Fintype.card V
                · have hmod : (i.1 + 1) % Fintype.card (Option V) = Fintype.card V := by
                    rw [Nat.mod_eq_of_lt (by omega)]; omega
                  dsimp only
                  rw [dif_pos hi0, dif_neg (by rw [hmod]; omega)]
                  trivial
                · have hmod : (i.1 + 1) % Fintype.card (Option V) = 0 := by
                    have hie : i.1 = Fintype.card V := by omega
                    rw [hie, ← hcard_opt, Nat.mod_self]
                  dsimp only
                  rw [dif_neg hi0, dif_pos (by rw [hmod]; omega)]
                  trivial }
        exact (hmax (Fintype.card (Option V)) (by rw [hcardJ]; omega)).false C
      rcases (by omega : Fintype.card V = 9 ∨ Fintype.card V = 10) with hn9e | hn10e
      · exact missZ_false_of_ls_lt_six G z htrH hntr hLs
          (missZ_socket_n9 hn9e h2.1 h2.2 hrest hdz htoughJ)
      · exact missZ_false_of_ls_lt_six G z htrH hntr hLs
          (missZ_socket_n10 hn10e h2 hrest hdz hLs htoughJ)

end WOWII190
