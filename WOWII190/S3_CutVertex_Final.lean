import WOWII190.S3_CutVertex_Case3_Close
import WOWII190.ChvatalErdos_Main

open scoped BigOperators

/-!
# `S3_CutVertex_Final.lean` — κ = 1, δ ≥ 3: unconditional `6 ≤ Ls G`

Closes the last gap of the `s = 3` cut-vertex case (all 0-sorry):

1. `coe_degree_eq` — `T.coe.degree` of a subtype vertex equals `T.degree` of its value.
2. `tree_leaf_ge_two` — a tree on `≥ 2` vertices has `≥ 2` leaves.
3. `tree_nonleaf_degree_eq_two` — a 2-leaf tree has every non-leaf of `T`-degree `2`.
4. `path_internal_two_nbrs` — a vertex strictly inside a simple path has two distinct neighbours on it.
5. `pathVec_of_tree_two_leaves` — a 2-leaf spanning tree of `C` is a Hamiltonian path of `G[C]`.
6. `comp_cds_le_sub3` — the full component lemma (Case 1 + Case 2 + Case 3).
7. `s3_cut_vertex_uncond` — unconditional `6 ≤ Ls G` for `δ ≥ 3` cut-vertex graphs.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The `T.coe`-degree of a subtype vertex equals the `T`-degree of its value. -/
lemma coe_degree_eq {G : SimpleGraph V} (T : Subgraph G) (w : T.verts) :
    T.coe.degree w = T.degree w.1 := by
  classical
  let e : T.coe.neighborSet w ≃ T.neighborSet w.1 := {
    toFun := fun z => ⟨z.1, z.2⟩
    invFun := fun z => ⟨⟨z.1, T.edge_vert (T.adj_symm z.2)⟩, z.2⟩
    left_inv := by intro z; ext; rfl
    right_inv := by intro z; ext; rfl }
  rw [← T.coe.card_neighborSet_eq_degree]
  dsimp only [SimpleGraph.Subgraph.degree]
  convert Fintype.card_congr e

/-- A tree on `≥ 2` vertices has at least two leaves. -/
lemma tree_leaf_ge_two {G : SimpleGraph V} [DecidableRel G.Adj]
    (T : Subgraph G) (hT : IsTree T.coe) (hcard : 2 ≤ T.verts.toFinset.card) :
    2 ≤ (leafFinset T).card := by
  classical
  have hsumF : ∑ w ∈ T.verts.toFinset, T.degree w = 2 * (T.verts.toFinset.card - 1) := by
    have h1 : ∑ w ∈ T.verts.toFinset, T.degree w = ∑ w : T.verts, T.coe.degree w := by
      rw [← Finset.sum_coe_sort (T.verts.toFinset)]
      refine Fintype.sum_equiv (Equiv.subtypeEquivRight (fun _ => Set.mem_toFinset)) _ _ (fun w => ?_)
      have he := (coe_degree_eq T ((Equiv.subtypeEquivRight (fun _ => Set.mem_toFinset)) w)).symm
      dsimp only [SimpleGraph.Subgraph.degree] at he ⊢
      convert he using 1
      · congr 1; exact Subsingleton.elim _ _
      · rw [← T.coe.card_neighborSet_eq_degree, ← T.coe.card_neighborSet_eq_degree]; convert rfl
    have h2 : ∑ w : T.verts, T.coe.degree w = 2 * T.coe.edgeFinset.card := by
      have h2' := SimpleGraph.sum_degrees_eq_twice_card_edges T.coe
      convert h2' using 2
      rw [← T.coe.card_neighborSet_eq_degree, ← T.coe.card_neighborSet_eq_degree]
      convert rfl
    have h3 := hT.card_edgeFinset
    rw [← Set.toFinset_card] at h3
    omega
  have hpos : ∀ w ∈ T.verts.toFinset, 1 ≤ T.degree w := by
    intro w hw
    exact tree_degree_pos_of_card_ge_two T hT hcard (Set.mem_toFinset.mp hw)
  have hleaf_sub : leafFinset T ⊆ T.verts.toFinset := by
    intro w hw; exact (Finset.mem_filter.mp hw).1
  have hleaf_sum : ∑ w ∈ leafFinset T, T.degree w = (leafFinset T).card := by
    have h1 : ∑ w ∈ leafFinset T, T.degree w = (leafFinset T).sum (fun _ => 1) :=
      Finset.sum_congr rfl (fun w hw => (Finset.mem_filter.mp hw).2)
    rw [h1]; simp
  have hnonleaf_ge : 2 * (T.verts.toFinset \ leafFinset T).card ≤
      ∑ w ∈ T.verts.toFinset \ leafFinset T, T.degree w := by
    have hge2 : ∀ w ∈ T.verts.toFinset \ leafFinset T, 2 ≤ T.degree w := by
      intro w hw
      have hpos' := hpos w ((Finset.mem_sdiff.mp hw).1)
      have hne1 : T.degree w ≠ 1 := by
        intro h1
        exact (Finset.mem_sdiff.mp hw).2 (by rw [leafFinset, Finset.mem_filter]; exact ⟨(Finset.mem_sdiff.mp hw).1, h1⟩)
      omega
    calc 2 * (T.verts.toFinset \ leafFinset T).card
        = ∑ w ∈ T.verts.toFinset \ leafFinset T, 2 := by simp [mul_comm]
      _ ≤ ∑ w ∈ T.verts.toFinset \ leafFinset T, T.degree w :=
          Finset.sum_le_sum (fun w hw => hge2 w hw)
  have hsplit : ∑ w ∈ T.verts.toFinset, T.degree w =
      ∑ w ∈ leafFinset T, T.degree w + ∑ w ∈ T.verts.toFinset \ leafFinset T, T.degree w := by
    rw [← Finset.sum_sdiff hleaf_sub, add_comm]
  have hcard_sdiff : (T.verts.toFinset \ leafFinset T).card =
      T.verts.toFinset.card - (leafFinset T).card := by
    rw [Finset.card_sdiff_of_subset hleaf_sub]
  by_contra hlt
  have hle : (leafFinset T).card ≤ 1 := by omega
  have hge_total : 2 * (T.verts.toFinset.card - 1) ≥
      (leafFinset T).card + 2 * (T.verts.toFinset.card - (leafFinset T).card) := by
    rw [← hsumF, hsplit, hleaf_sum]
    omega
  omega

/-- In a tree on `≥ 2` vertices with exactly two leaves, every non-leaf vertex has degree `2`. -/
lemma tree_nonleaf_degree_eq_two {G : SimpleGraph V} [DecidableRel G.Adj]
    (T : Subgraph G) (hT : IsTree T.coe) (hleaf2 : (leafFinset T).card = 2)
    {v : V} (hvT : v ∈ T.verts) (hvL : v ∉ leafFinset T) :
    T.degree v = 2 := by
  classical
  have hcard2 : 2 ≤ T.verts.toFinset.card := by
    have hleaf_sub : leafFinset T ⊆ T.verts.toFinset := by
      intro w hw; exact (Finset.mem_filter.mp hw).1
    have hle := Finset.card_le_card hleaf_sub
    rw [hleaf2] at hle
    omega
  have hge2_all : ∀ w ∈ T.verts.toFinset, w ∉ leafFinset T → 2 ≤ T.degree w := by
    intro w hw hwL
    have hpos : 1 ≤ T.degree w := tree_degree_pos_of_card_ge_two T hT hcard2 (Set.mem_toFinset.mp hw)
    have hne1 : T.degree w ≠ 1 := by
      intro h1
      exact hwL (by rw [leafFinset, Finset.mem_filter]; exact ⟨hw, h1⟩)
    omega
  have hge2v : 2 ≤ T.degree v := hge2_all v (Set.mem_toFinset.mpr hvT) hvL
  obtain ⟨a, haL, b, hbL, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (leafFinset T).card)
  have ha1 : T.degree a = 1 := (Finset.mem_filter.mp haL).2
  have hb1 : T.degree b = 1 := (Finset.mem_filter.mp hbL).2
  have haTf : a ∈ T.verts.toFinset := (Finset.mem_filter.mp haL).1
  have hbTf : b ∈ T.verts.toFinset := (Finset.mem_filter.mp hbL).1
  have hleaf_eq : leafFinset T = {a, b} := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      have hwab : w = a ∨ w = b := by
        by_contra h'
        have hsub3 : ({a, b, w} : Finset V) ⊆ leafFinset T := by
          intro t ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl
          · exact haL
          · exact hbL
          · exact hw
        have hwa : w ≠ a := fun h => h' (Or.inl h)
        have hwb : w ≠ b := fun h => h' (Or.inr h)
        have hcard3 : 3 ≤ ({a, b, w} : Finset V).card := by
          rw [Finset.card_insert_of_notMem (by simp [hab, hwa.symm]),
              Finset.card_insert_of_notMem (Finset.mem_singleton.not.mpr hwb.symm),
              Finset.card_singleton]
        have hle := Finset.card_le_card hsub3
        rw [hleaf2] at hle
        omega
      rcases hwab with h | h <;> simp [h]
    · rw [hleaf2]; simp [hab]
  have hsumF : ∑ w ∈ T.verts.toFinset, T.degree w = 2 * (T.verts.toFinset.card - 1) := by
    have h1 : ∑ w ∈ T.verts.toFinset, T.degree w = ∑ w : T.verts, T.coe.degree w := by
      rw [← Finset.sum_coe_sort (T.verts.toFinset)]
      refine Fintype.sum_equiv (Equiv.subtypeEquivRight (fun _ => Set.mem_toFinset)) _ _ (fun w => ?_)
      have he := (coe_degree_eq T ((Equiv.subtypeEquivRight (fun _ => Set.mem_toFinset)) w)).symm
      dsimp only [SimpleGraph.Subgraph.degree] at he ⊢
      convert he using 1
      · congr 1; exact Subsingleton.elim _ _
      · rw [← T.coe.card_neighborSet_eq_degree, ← T.coe.card_neighborSet_eq_degree]; convert rfl
    have h2 : ∑ w : T.verts, T.coe.degree w = 2 * T.coe.edgeFinset.card := by
      have h2' := SimpleGraph.sum_degrees_eq_twice_card_edges T.coe
      convert h2' using 2
      rw [← T.coe.card_neighborSet_eq_degree, ← T.coe.card_neighborSet_eq_degree]
      convert rfl
    have h3 := hT.card_edgeFinset
    rw [← Set.toFinset_card] at h3
    omega
  have hsplitL : ∑ w ∈ T.verts.toFinset, T.degree w =
      1 + 1 + ∑ w ∈ T.verts.toFinset \ leafFinset T, T.degree w := by
    have h1 : ∑ w ∈ T.verts.toFinset, T.degree w =
        ∑ w ∈ leafFinset T, T.degree w +
          ∑ w ∈ T.verts.toFinset \ leafFinset T, T.degree w := by
      rw [← Finset.sum_sdiff (s₁ := leafFinset T) (s₂ := T.verts.toFinset) (fun w hw => (Finset.mem_filter.mp hw).1), add_comm]
    rw [h1, hleaf_eq, Finset.sum_pair hab, ha1, hb1]
  have hsumNL : ∑ w ∈ T.verts.toFinset \ leafFinset T, T.degree w =
      2 * (T.verts.toFinset.card - 2) := by
    rw [hsplitL] at hsumF
    omega
  have hvNL : v ∈ T.verts.toFinset \ leafFinset T :=
    Finset.mem_sdiff.mpr ⟨Set.mem_toFinset.mpr hvT, hvL⟩
  have hcardNL : (T.verts.toFinset \ leafFinset T).card = T.verts.toFinset.card - 2 := by
    rw [Finset.card_sdiff_of_subset (by intro w hw; exact (Finset.mem_filter.mp hw).1), hleaf2]
  have hsplitv : ∑ w ∈ T.verts.toFinset \ leafFinset T, T.degree w =
      T.degree v + ∑ w ∈ (T.verts.toFinset \ leafFinset T).erase v, T.degree w := by
    rw [← Finset.add_sum_erase _ _ hvNL]
  have hrest_ge : 2 * ((T.verts.toFinset \ leafFinset T).erase v).card ≤
      ∑ w ∈ (T.verts.toFinset \ leafFinset T).erase v, T.degree w := by
    have hge2_rest : ∀ w ∈ (T.verts.toFinset \ leafFinset T).erase v, 2 ≤ T.degree w := by
      intro w hw
      have hwNL : w ∈ T.verts.toFinset \ leafFinset T := (Finset.mem_erase.mp hw).2
      exact hge2_all w ((Finset.mem_sdiff.mp hwNL).1) (Finset.mem_sdiff.mp hwNL).2
    calc 2 * ((T.verts.toFinset \ leafFinset T).erase v).card
        = ∑ w ∈ (T.verts.toFinset \ leafFinset T).erase v, 2 := by simp [mul_comm]
      _ ≤ ∑ w ∈ (T.verts.toFinset \ leafFinset T).erase v, T.degree w :=
          Finset.sum_le_sum (fun w hw => hge2_rest w hw)
  have hcard_rest : ((T.verts.toFinset \ leafFinset T).erase v).card =
      T.verts.toFinset.card - 3 := by
    rw [Finset.card_erase_of_mem hvNL, hcardNL]
    omega
  have hle2 : T.degree v ≤ 2 := by
    rw [hcard_rest] at hrest_ge
    have h1 := hsplitv
    have h2 := hsumNL
    omega
  omega

/-- A vertex strictly inside a simple path has two distinct neighbours on the path. -/
lemma path_internal_two_nbrs {W : Type*} (H : SimpleGraph W) :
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

/-- A 2-leaf spanning tree of `C` is a Hamiltonian path of `G[C]`; extract the `PathVec`. -/
lemma pathVec_of_tree_two_leaves {G : SimpleGraph V} [DecidableRel G.Adj]
    (C : Finset V) (T : Subgraph G) (x : V)
    (hverts : T.verts.toFinset = C) (hT : IsTree T.coe)
    (hCcard : 4 ≤ C.card) (hleaf2 : (leafFinset T).card = 2)
    (hxE : x ∈ C \ leafFinset T) :
    ∃ P : PathVec G (C.card - 1),
      (∀ k : Fin ((C.card - 1) + 1), P.f k ∈ C) ∧
      (∀ v ∈ C, ∃ k, P.f k = v) ∧
      ∃ j : Fin ((C.card - 1) + 1), 2 ≤ j.1 ∧ j.1 < C.card - 1 ∧ P.f j = x := by
  classical
  obtain ⟨a, haL, b, hbL, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (leafFinset T).card)
  have haT : a ∈ T.verts := Set.mem_toFinset.mp (Finset.mem_filter.mp haL).1
  have hbT : b ∈ T.verts := Set.mem_toFinset.mp (Finset.mem_filter.mp hbL).1
  have ha1 : T.degree a = 1 := (Finset.mem_filter.mp haL).2
  have hb1 : T.degree b = 1 := (Finset.mem_filter.mp hbL).2
  have hxT : x ∈ T.verts := Set.mem_toFinset.mp (by rw [hverts]; exact (Finset.mem_sdiff.mp hxE).1)
  have hxL : x ∉ leafFinset T := (Finset.mem_sdiff.mp hxE).2
  obtain ⟨p⟩ := hT.connected ⟨a, haT⟩ ⟨b, hbT⟩
  obtain ⟨q, hq_path⟩ := p.toPath
  have hqlen : 1 ≤ q.length :=
    one_le_length_of_ne q (fun h => hab (congrArg Subtype.val h))
  let A : Finset T.verts := q.support.toFinset
  have haA : (⟨a, haT⟩ : T.verts) ∈ A := by
    dsimp [A]; rw [List.mem_toFinset]; exact SimpleGraph.Walk.start_mem_support q
  have hAclosed : ∀ w ∈ A, ∀ z : T.verts, T.coe.Adj w z → z ∈ A := by
    intro w hw z hwz
    dsimp [A] at hw ⊢
    rw [List.mem_toFinset] at hw ⊢
    by_cases hwa : w = ⟨a, haT⟩
    · subst w
      cases hqq : q with
      | nil => simp [hqq] at hqlen
      | @cons _ w0 _ hadj rest =>
          have ha_uniq : ∀ z : T.verts, T.coe.Adj ⟨a, haT⟩ z → z = w0 := by
            intro z hz
            have hdeg : Fintype.card (T.neighborSet a) = 1 := by
              dsimp only [SimpleGraph.Subgraph.degree] at ha1; convert ha1
            obtain ⟨y0, hy0⟩ := Fintype.card_eq_one_iff.mp hdeg
            have hz_in : (⟨z.1, hz⟩ : T.neighborSet a) = y0 := hy0 _
            have hw0_in : (⟨w0.1, hadj⟩ : T.neighborSet a) = y0 := hy0 _
            have heq : (⟨z.1, hz⟩ : T.neighborSet a) = (⟨w0.1, hadj⟩ : T.neighborSet a) :=
              hz_in.trans hw0_in.symm
            exact Subtype.ext (congrArg (fun p : T.neighborSet a => p.1) heq)
          have hzw0 : z = w0 := ha_uniq z hwz
          rw [hzw0]
          exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support rest)
    · by_cases hwb : w = ⟨b, hbT⟩
      · subst w
        have hqrev_path : q.reverse.IsPath := by
          rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_reverse]
          exact List.nodup_reverse.mpr hq_path.support_nodup
        cases hqr : q.reverse with
        | nil =>
            have : q.reverse.length = 0 := by rw [hqr]; rfl
            rw [SimpleGraph.Walk.length_reverse] at this
            omega
        | @cons _ w0 _ hadj rest =>
            have hb_uniq : ∀ z : T.verts, T.coe.Adj ⟨b, hbT⟩ z → z = w0 := by
              intro z hz
              have hdeg : Fintype.card (T.neighborSet b) = 1 := by
                dsimp only [SimpleGraph.Subgraph.degree] at hb1; convert hb1
              obtain ⟨y0, hy0⟩ := Fintype.card_eq_one_iff.mp hdeg
              have hz_in : (⟨z.1, hz⟩ : T.neighborSet b) = y0 := hy0 _
              have hw0_in : (⟨w0.1, hadj⟩ : T.neighborSet b) = y0 := hy0 _
              have heq : (⟨z.1, hz⟩ : T.neighborSet b) = (⟨w0.1, hadj⟩ : T.neighborSet b) :=
                hz_in.trans hw0_in.symm
              exact Subtype.ext (congrArg (fun p : T.neighborSet b => p.1) heq)
            have hzw0 : z = w0 := hb_uniq z hwz
            have hw0_rev : w0 ∈ q.reverse.support := by
              rw [hqr]
              exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support rest)
            rw [hzw0]
            rw [SimpleGraph.Walk.support_reverse] at hw0_rev
            exact List.mem_reverse.mp hw0_rev
      · have hwL : w.1 ∉ leafFinset T := by
          intro hwl
          have hleaf_eq : leafFinset T = {a, b} := by
            apply Finset.eq_of_subset_of_card_le
            · intro t ht
              by_contra hnot
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
              have hsub3 : ({a, b, t} : Finset V) ⊆ leafFinset T := by
                intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
                rcases hs with rfl | rfl | rfl <;> assumption
              have hcard3 : 3 ≤ ({a, b, t} : Finset V).card := by
                rw [Finset.card_insert_of_notMem (by simp [hab, Ne.symm hnot.1]),
                    Finset.card_insert_of_notMem (Finset.mem_singleton.not.mpr (Ne.symm hnot.2)),
                    Finset.card_singleton]
              have hle := Finset.card_le_card hsub3
              rw [hleaf2] at hle; omega
            · rw [hleaf2, Finset.card_pair hab]
          rw [hleaf_eq] at hwl
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwl
          rcases hwl with h | h
          · exact hwa (Subtype.ext h)
          · exact hwb (Subtype.ext h)
        have hwdeg : T.degree w.1 = 2 := by convert tree_nonleaf_degree_eq_two T hT hleaf2 w.2 hwL
        have hdegCoe : T.coe.degree w = 2 := by have hce := coe_degree_eq T w; rw [← hwdeg]; convert hce
        obtain ⟨p', s, hps, hp'q, hsq, hwp', hws⟩ :=
          path_internal_two_nbrs T.coe q hq_path w hw hwa hwb
        have hsub : ({p', s} : Finset T.verts) ⊆ T.coe.neighborFinset w := by
          intro t ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with htp | hts
          · rw [htp]; exact (T.coe.mem_neighborFinset w p').mpr hwp'
          · rw [hts]; exact (T.coe.mem_neighborFinset w s).mpr hws
        have hcard2 : ({p', s} : Finset T.verts).card = 2 := Finset.card_pair hps
        have hcardN : (T.coe.neighborFinset w).card = 2 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree]; convert hdegCoe
        have heq : T.coe.neighborFinset w = {p', s} :=
          (Finset.eq_of_subset_of_card_le hsub (by rw [hcard2, hcardN])).symm
        have hzN : z ∈ T.coe.neighborFinset w := (T.coe.mem_neighborFinset w z).mpr hwz
        have hzps : z ∈ ({p', s} : Finset T.verts) := by rwa [← heq]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzps
        rcases hzps with hzp | hzs
        · rwa [hzp]
        · rwa [hzs]
  have hcover' : ∀ v : T.verts, v ∈ A := by
    intro v
    obtain ⟨r⟩ := hT.connected ⟨a, haT⟩ v
    exact walk_end_mem_of_closed_set T.coe (C := ⊤) (A := A) r haA (by intro _ _; simp)
      (fun a ha b hb _ => hAclosed a ha b hb)
  let hqg := liftWalkToG q
  have hqg_path : hqg.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, support_liftWalkToG]
    exact List.Nodup.map Subtype.val_injective hq_path.support_nodup
  have hq_support_card : q.support.toFinset.card = T.verts.toFinset.card := by
    have huniv : q.support.toFinset = Finset.univ := by
      ext v; exact ⟨fun _ => Finset.mem_univ v, fun _ => List.mem_toFinset.mpr (by simpa [A] using hcover' v)⟩
    rw [huniv, Finset.card_univ, Set.toFinset_card]
  have hq_support_len : q.support.length = T.verts.toFinset.card := by
    rw [← List.toFinset_card_of_nodup hq_path.support_nodup]
    exact hq_support_card
  have hqlen_card : q.length = C.card - 1 := by
    have h1 : q.support.length = T.verts.toFinset.card := hq_support_len
    rw [SimpleGraph.Walk.length_support, hverts] at h1; omega
  have hqg_len : hqg.length = C.card - 1 := by
    have h2 : hqg.support.length = q.support.length := by
      rw [support_liftWalkToG, List.length_map]
    rw [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_support] at h2; omega
  let P0 := PathVec.ofIsPath hqg hqg_path
  let P : PathVec G (C.card - 1) := {
    f := fun k => P0.f ⟨k.1, by omega⟩
    inj := fun i j hij => Fin.ext (congrArg (fun x : Fin (hqg.length + 1) => x.1)
      (P0.inj (a₁ := ⟨i.1, by omega⟩) (a₂ := ⟨j.1, by omega⟩) hij))
    adj := fun i => P0.adj ⟨i.1, by omega⟩ }
  have hP_f : ∀ k : Fin ((C.card - 1) + 1), P.f k = hqg.getVert k.1 := fun k => rfl
  have hcover : ∀ k : Fin ((C.card - 1) + 1), P.f k ∈ C := by
    intro k
    rw [hP_f k]
    have hk_support : hqg.getVert k.1 ∈ hqg.support := SimpleGraph.Walk.getVert_mem_support hqg k.1
    have hk_map : hqg.getVert k.1 ∈ q.support.map Subtype.val := by rwa [← support_liftWalkToG]
    obtain ⟨v, _, hvval⟩ := List.mem_map.mp hk_map
    have hvC : v.1 ∈ C := by rw [← hverts]; exact Set.mem_toFinset.mpr v.2
    rwa [← hvval]
  have hsurj : ∀ v ∈ C, ∃ k : Fin ((C.card - 1) + 1), P.f k = v := by
    intro v hvC
    have hvT' : v ∈ T.verts := Set.mem_toFinset.mp (by rw [hverts]; exact hvC)
    have hv_support : (⟨v, hvT'⟩ : T.verts) ∈ q.support := by simpa [A] using hcover' ⟨v, hvT'⟩
    have hv_map : v ∈ q.support.map Subtype.val := List.mem_map.mpr ⟨⟨v, hvT'⟩, hv_support, rfl⟩
    have hv_hqg : v ∈ hqg.support := by rwa [support_liftWalkToG]
    obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hv_hqg
    have hi_le : i ≤ hqg.length := by rw [SimpleGraph.Walk.length_support] at hi_lt; omega
    refine ⟨⟨i, by omega⟩, ?_⟩
    rw [hP_f ⟨i, by omega⟩, SimpleGraph.Walk.getVert_eq_support_getElem hqg hi_le]
    exact hi_eq
  obtain ⟨jx, hjx⟩ := hsurj x (Finset.mem_sdiff.mp hxE).1
  have hjx0 : jx.1 ≠ 0 := by
    intro h
    have hxa : x = a := by
      have hP0 : P.f ⟨0, by omega⟩ = a := by
        rw [hP_f ⟨0, by omega⟩]; exact SimpleGraph.Walk.getVert_zero hqg
      have hjx' : jx = ⟨0, by omega⟩ := Fin.ext h
      rw [hjx', hP0] at hjx
      exact hjx.symm
    exact hxL (by rw [hxa]; exact haL)
  have hjxlast : jx.1 ≠ C.card - 1 := by
    intro h
    have hxb : x = b := by
      have hPlast : P.f ⟨C.card - 1, by omega⟩ = b := by
        rw [hP_f ⟨C.card - 1, by omega⟩]
        have h' := SimpleGraph.Walk.getVert_length hqg
        simpa [hqg_len] using h'
      have hjx' : jx = ⟨C.card - 1, by omega⟩ := Fin.ext h
      rw [hjx', hPlast] at hjx
      exact hjx.symm
    exact hxL (by rw [hxb]; exact hbL)
  by_cases hjx1 : jx.1 = 1
  · refine ⟨P.reverse, fun k => hcover k.rev, fun v hv => ?_, ⟨⟨C.card - 1 - 1, by omega⟩, by dsimp; omega, by dsimp; omega, ?_⟩⟩
    · obtain ⟨k, hk⟩ := hsurj v hv
      refine ⟨k.rev, ?_⟩
      simpa [PathVec.reverse] using hk
    · dsimp [PathVec.reverse]
      have hrev : (⟨C.card - 1 - 1, by omega⟩ : Fin ((C.card - 1) + 1)).rev = ⟨1, by omega⟩ := by
        apply Fin.ext; simp [Fin.rev]; omega
      rw [hrev]
      have hjx' : jx = ⟨1, by omega⟩ := Fin.ext hjx1
      rwa [← hjx']
  · exact ⟨P, hcover, hsurj, ⟨jx, by omega, by omega, hjx⟩⟩

/-- The full component lemma for `κ = 1`, `δ ≥ 3`. -/
lemma comp_cds_le_sub3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (u : V) (hCcard : 3 ≤ C.card) (huC : u ∉ C)
    (hCconn : IsConnectedSet G C)
    (huxC : ∃ x ∈ C, G.Adj u x)
    (hdeg3 : ∀ v ∈ C, 3 ≤ (G.neighborFinset v ∩ insert u C).card) :
    CompCDS G C u := by
  classical
  by_cases hsub : C ⊆ G.neighborFinset u
  · exact comp_cds_le_sub3_case1 G C u hCcard huC hsub
  · obtain ⟨x, hxC, hux⟩ := huxC
    by_cases hcase2 : ∃ y ∈ C, G.Adj u y ∧ 3 ≤ (G.neighborFinset y ∩ C).card
    · exact comp_cds_le_sub3_case2 C u hCcard huC hCconn hcase2
    · have hdeg2 : ∀ v ∈ C, G.Adj u v → (G.neighborFinset v ∩ C).card = 2 := by
        intro v hvC huv
        have h3 := hdeg3 v hvC
        have hInter : G.neighborFinset v ∩ insert u C = insert u (G.neighborFinset v ∩ C) := by
          ext w
          rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_insert, Finset.mem_inter]
          constructor
          · rintro ⟨hwN, hwC⟩
            by_cases hwu : w = u
            · exact Or.inl hwu
            · exact Or.inr ⟨hwN, hwC.elim (fun h => absurd h hwu) id⟩
          · rintro (hwu | ⟨hwN, hwC⟩)
            · rw [hwu]; exact ⟨(G.mem_neighborFinset v u).mpr huv.symm, Or.inl rfl⟩
            · exact ⟨hwN, Or.inr hwC⟩
        have hcardIns : (G.neighborFinset v ∩ insert u C).card =
            (G.neighborFinset v ∩ C).card + 1 := by
          rw [hInter, Finset.card_insert_of_notMem]
          intro h
          exact huC (Finset.mem_inter.mp h).2
        have hge2 : 2 ≤ (G.neighborFinset v ∩ C).card := by omega
        have hlt3 : ¬ 3 ≤ (G.neighborFinset v ∩ C).card := by
          intro h3'
          exact hcase2 ⟨v, hvC, huv, h3'⟩
        omega
      have hdegmin : ∀ v ∈ C, ¬ G.Adj u v → 3 ≤ (G.neighborFinset v ∩ C).card := by
        intro v hvC hnv
        have h3 := hdeg3 v hvC
        have hInter : G.neighborFinset v ∩ insert u C = G.neighborFinset v ∩ C := by
          ext w
          rw [Finset.mem_inter, Finset.mem_inter]
          constructor
          · rintro ⟨hwN, hwC⟩
            exact ⟨hwN, (Finset.mem_insert.mp hwC).elim (fun h => absurd ((G.mem_neighborFinset v u).mp (h ▸ hwN)).symm hnv) id⟩
          · rintro ⟨hwN, hwC⟩
            exact ⟨hwN, Finset.mem_insert_of_mem hwC⟩
        rwa [hInter] at h3
      have hdegCx : (G.neighborFinset x ∩ C).card = 2 := hdeg2 x hxC hux
      have hCcard4 : 4 ≤ C.card := by
        by_contra h'
        have hcard3 : C.card = 3 := by omega
        have hsubC : C ⊆ G.neighborFinset u := by
          intro v hv
          by_cases hvu : G.Adj u v
          · exact (G.mem_neighborFinset u v).mpr hvu
          · have hdegv : 3 ≤ (G.neighborFinset v ∩ C).card := hdegmin v hv hvu
            have hle : (G.neighborFinset v ∩ C).card ≤ 2 := by
              have hsub' : G.neighborFinset v ∩ C ⊆ C.erase v := by
                intro w hw
                have hwC : w ∈ C := (Finset.mem_inter.mp hw).2
                have hwN : w ∈ G.neighborFinset v := (Finset.mem_inter.mp hw).1
                have hwv : w ≠ v := fun h => G.irrefl (h ▸ (G.mem_neighborFinset v w).mp hwN)
                exact Finset.mem_erase.mpr ⟨hwv, hwC⟩
              have hle' := Finset.card_le_card hsub'
              rw [Finset.card_erase_of_mem hv, hcard3] at hle'
              omega
            omega
        exact hsub hsubC
      obtain ⟨T, hTree, hTverts, hxE⟩ := case3_step1_tree C x hxC hCconn hdegCx
      have hxEf : x ∈ C \ leafFinset T :=
        Finset.mem_sdiff.mpr ⟨by rw [← hTverts]; exact Set.mem_toFinset.mpr hxE.1, hxE.2⟩
      by_cases hleaf3 : 3 ≤ (leafFinset T).card
      · exact case3_close_of_three_leaves C u x T hTverts hTree hCcard hleaf3 hxEf hux
      · have hleaf_ge2 : 2 ≤ (leafFinset T).card := by
          have hcardT : 2 ≤ T.verts.toFinset.card := by
            rw [hTverts]; omega
          exact tree_leaf_ge_two T hTree hcardT
        have hleaf2 : (leafFinset T).card = 2 := by omega
        obtain ⟨P, hcover, hsurj, ⟨j, hj2, hjm, hxj⟩⟩ :=
          pathVec_of_tree_two_leaves C T x hTverts hTree hCcard4 hleaf2 hxEf
        exact case3_path_close C u x C.card P rfl huC hux hcover hsurj j hj2 hjm hxj
          hdegCx hdeg2 hdegmin

/-- Unconditional: `δ ≥ 3` and a cut vertex force `6 ≤ Ls G`. -/
theorem s3_cut_vertex_uncond (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : ∀ v : V, 3 ≤ G.degree v)
    (u : V) (C0 C1 : Finset V)
    (hC0ne : C0.Nonempty) (hC1ne : C1.Nonempty)
    (hdisj : Disjoint C0 C1)
    (hcover : Finset.univ.erase u = C0 ∪ C1)
    (hnocross : ∀ v ∈ C0, ∀ w ∈ C1, ¬ G.Adj v w)
    (huC0 : ∃ x ∈ C0, G.Adj u x) (huC1 : ∃ x ∈ C1, G.Adj u x)
    (hC0conn : IsConnectedSet G C0) (hC1conn : IsConnectedSet G C1) :
    (6 : ℝ) ≤ Ls G := by
  exact s3_cut_vertex_close G hmin
    (fun C u hCcard huC hCconn huxC hdeg3 =>
      comp_cds_le_sub3 G C u hCcard huC hCconn huxC hdeg3)
    u C0 C1 hC0ne hC1ne hdisj hcover hnocross huC0 huC1 hC0conn hC1conn

end WOWII190
