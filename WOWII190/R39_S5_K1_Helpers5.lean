import WOWII190.R39_S5_K1_Helpers4

set_option maxHeartbeats 2000000

/-!
# `R39_S5_K1_Helpers5.lean` — Final S5 `k = 1` Helpers

Provides:
1. `six_ore_cds2_s5`: 6-vertex Ore `C` with `δ ≥ 3` has `≤ 2`-CDS containing any `w0 ∈ C`.
2. `nine_cds_ub_ge4_le4_s5`: 9-vertex connected `C` with `|Ub| ≥ 4`, `|Zb| ≤ 3`, `δ ≥ 3`,
   `deg ≥ 4` outside `Ub`, `deg ≥ 5` outside `Zb ∪ Ub` has `Db ⊆ insert u C`, `u ∈ Db`, `Db.card ≤ 4`.
3. `nine_cds_ub_ge5_z_le4_s5`: 9-vertex `C` with `|Ub| ≥ 5`, `1 ≤ |Zb| ≤ 2`, `δ ≥ 4`,
   `deg ≥ 5` outside `Zb ∪ Ub` has `Db ⊆ insert u C`, `u ∈ Db`, `(Db ∩ Zb).Nonempty`, `Db.card ≤ 4`.
4. `eight_cycs_zu_of_ub_ge4_s5`: 8-cycle `C` with `Zb.Nonempty`, `4 ≤ Ub.card`,
   `5 ≤ deg + [Zb] + [Ub]` gives `PathVec G 7` from `zb ∈ Zb` to `ub ∈ Ub` (`zb ≠ ub`).
5. `nine_hampath_of_deg3_le3_s5`: 9-vertex `C` with `δ ≥ 3` and `≤ 3` degree-3 vertices has `PathVec 8`.
6. `eight_cyc_zu_1flip_or_cds3_s5`: 8-cycle `C` with `Zb.Nonempty`, `Ub.Nonempty`, `(Zb ∪ Ub).card ≥ 2`,
   `|Zb| ≤ 4`, `5 ≤ deg + [Zb] + [Ub]` gives `PathVec G 7 (zb → ub)` (`zb ≠ ub`) or `≤ 3`-CDS
   hitting `Zb` and `Ub`.

0 `sorry`, 0 custom axioms, no `native_decide`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma induce_deg_eq_inter_h5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (v : (C : Set V)) :
    (G.induce (C : Set V)).degree v = (G.neighborFinset v.1 ∩ C).card := by
  let H := G.induce (C : Set V)
  rw [← H.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
  · intro w hw; exact mem_inter.mpr ⟨(G.mem_neighborFinset v.1 w.1).mpr ((H.mem_neighborFinset v w).mp hw), w.2⟩
  · intro w1 _ w2 _ h; exact Subtype.ext h
  · intro w hw
    exact ⟨⟨w, (mem_inter.mp hw).2⟩, (H.mem_neighborFinset v ⟨w, (mem_inter.mp hw).2⟩).mpr
      ((G.mem_neighborFinset v.1 w).mp (mem_inter.mp hw).1), rfl⟩

/-- **Helper 1**: 6-vertex Ore `C` with `δ ≥ 3` has `D ⊆ C` with `w0 ∈ D`, `D.card ≤ 2`,
    `IsConnectedSet G D`, dominating `C`. -/
lemma six_ore_cds2_s5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hC6 : C.card = 6)
    (hdeg3 : ∀ v ∈ C, 3 ≤ (G.neighborFinset v ∩ C).card)
    (hOre : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ¬ G.Adj x y →
      C.card + 1 ≤ (G.neighborFinset x ∩ C).card + (G.neighborFinset y ∩ C).card)
    (w0 : V) (hw0C : w0 ∈ C) :
    ∃ D ⊆ C, w0 ∈ D ∧ D.card ≤ 2 ∧ IsConnectedSet G D ∧
      ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
  classical
  let N0 := G.neighborFinset w0 ∩ C
  let M := C \ insert w0 N0
  have hN0_sub : N0 ⊆ C := inter_subset_right
  have hw0_nN0 : w0 ∉ N0 := fun h => G.irrefl ((G.mem_neighborFinset w0 w0).mp (mem_inter.mp h).1)
  have hw0_3 := hdeg3 w0 hw0C
  have hM_card : M.card = 5 - N0.card := by
    rw [Finset.card_sdiff_of_subset (insert_subset hw0C hN0_sub), card_insert_of_notMem hw0_nN0, hC6]; omega
  by_cases hM0 : M.card = 0
  · refine ⟨{w0}, singleton_subset_iff.mpr hw0C, mem_singleton_self w0, by rw [card_singleton]; omega,
      isConnectedSet_singleton G w0, fun v hv => ?_⟩
    by_cases hvw0 : v = w0; exact Or.inl (by simp [hvw0])
    have hvN0 : v ∈ N0 := by
      by_contra hnv
      have hmem : v ∈ M := mem_sdiff.mpr ⟨hv, fun h => by rcases mem_insert.mp h with rfl | h'; exact hvw0 rfl; exact hnv h'⟩
      rw [card_eq_zero.mp hM0] at hmem; exact notMem_empty v hmem
    exact Or.inr ⟨w0, mem_singleton_self w0, (G.mem_neighborFinset w0 v).mp (mem_inter.mp hvN0).1⟩
  · have hM_pos : 0 < M.card := by omega
    by_cases hM1 : M.card = 1
    · obtain ⟨m, hmM⟩ := card_pos.mp hM_pos
      have hmC : m ∈ C := (mem_sdiff.mp hmM).1
      have hmw0 : m ≠ w0 := fun h => (mem_sdiff.mp hmM).2 (h ▸ mem_insert_self _ _)
      have hmN0 : m ∉ N0 := fun h => (mem_sdiff.mp hmM).2 (mem_insert_of_mem h)
      have hex : (N0 ∩ G.neighborFinset m).Nonempty := by
        by_contra h0; rw [not_nonempty_iff_eq_empty] at h0
        have hsub : G.neighborFinset m ∩ C ⊆ M.erase m := fun t ht => by
          have htC := (mem_inter.mp ht).2; have hmt := (G.mem_neighborFinset m t).mp (mem_inter.mp ht).1
          have htw0 : t ≠ w0 := fun h => hmN0 (mem_inter.mpr ⟨(G.mem_neighborFinset w0 m).mpr (h ▸ hmt).symm, hmC⟩)
          have htN0 : t ∉ N0 := fun h => notMem_empty t (h0 ▸ mem_inter.mpr ⟨h, (G.mem_neighborFinset m t).mpr hmt⟩)
          exact mem_erase.mpr ⟨hmt.ne.symm, mem_sdiff.mpr ⟨htC, fun h => by rcases mem_insert.mp h with heq | h'; exact htw0 heq; exact htN0 h'⟩⟩
        have := card_le_card hsub; rw [card_erase_of_mem hmM, hM1] at this; have := hdeg3 m hmC; omega
      obtain ⟨x, hx⟩ := hex
      have hxN0 := (mem_inter.mp hx).1; have hxm := (G.mem_neighborFinset m x).mp (mem_inter.mp hx).2
      have hxC := hN0_sub hxN0; have hw0x := (G.mem_neighborFinset w0 x).mp (mem_inter.mp hxN0).1
      refine ⟨{w0, x}, insert_subset hw0C (singleton_subset_iff.mpr hxC), mem_insert_self _ _,
        (card_insert_le _ _).trans (by rw [card_singleton]), isConnectedSet_pair_s5 G hw0x, fun v hv => ?_⟩
      by_cases hvw0 : v = w0; exact Or.inl (by simp [hvw0])
      by_cases hvN0 : v ∈ N0; exact Or.inr ⟨w0, mem_insert_self _ _, (G.mem_neighborFinset w0 v).mp (mem_inter.mp hvN0).1⟩
      have hvM : v ∈ M := mem_sdiff.mpr ⟨hv, fun h => by rcases mem_insert.mp h with heq | h'; exact hvw0 heq; exact hvN0 h'⟩
      have hvm : v = m := by
        by_contra hne
        have h2 := card_le_card (insert_subset hvM (singleton_subset_iff.mpr hmM))
        rw [card_insert_of_notMem (by simp [hne]), card_singleton] at h2; omega
      exact Or.inr ⟨x, mem_insert_of_mem (mem_singleton_self x), (hvm ▸ hxm).symm⟩
    · have hN0_ge3 : 3 ≤ N0.card := hw0_3
      have hM2 : M.card = 2 := by omega
      have hN0_3 : N0.card = 3 := by omega
      obtain ⟨m1, hm1M, m2, hm2M, hm12⟩ := Finset.one_lt_card.mp (by omega : 1 < M.card)
      have hm1C := (mem_sdiff.mp hm1M).1; have hm2C := (mem_sdiff.mp hm2M).1
      have hdeg_m : ∀ m ∈ M, 4 ≤ (G.neighborFinset m ∩ C).card := fun m hm => by
        have hmw0 : m ≠ w0 := fun h => (mem_sdiff.mp hm).2 (h ▸ mem_insert_self _ _)
        have hnm : ¬ G.Adj w0 m := fun h => (mem_sdiff.mp hm).2 (mem_insert_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset w0 m).mpr h, (mem_sdiff.mp hm).1⟩))
        have h1 := hOre w0 hw0C m (mem_sdiff.mp hm).1 hmw0.symm hnm
        change N0.card + (G.neighborFinset m ∩ C).card ≥ C.card + 1 at h1; rw [hC6] at h1; omega
      have hN0_hit : ∀ m ∈ M, 3 ≤ (N0 ∩ G.neighborFinset m).card := fun m hm => by
        have hsub : G.neighborFinset m ∩ C ⊆ (N0 ∩ G.neighborFinset m) ∪ M.erase m := fun t ht => by
          have htC := (mem_inter.mp ht).2; have hmt := (G.mem_neighborFinset m t).mp (mem_inter.mp ht).1
          by_cases htn : t ∈ insert w0 N0
          · rcases mem_insert.mp htn with htw0 | htN0
            · exact absurd (htw0 ▸ hmt).symm (fun h => (mem_sdiff.mp hm).2 (mem_insert_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset w0 m).mpr h, (mem_sdiff.mp hm).1⟩)))
            · exact mem_union_left _ (mem_inter.mpr ⟨htN0, (G.mem_neighborFinset m t).mpr hmt⟩)
          · exact mem_union_right _ (mem_erase.mpr ⟨hmt.ne.symm, mem_sdiff.mpr ⟨htC, htn⟩⟩)
        have h1 := (card_le_card hsub).trans (card_union_le _ _)
        rw [card_erase_of_mem hm, hM2] at h1; have := hdeg_m m hm; omega
      have hcomm : ((N0 ∩ G.neighborFinset m1) ∩ (N0 ∩ G.neighborFinset m2)).Nonempty := by
        have h1 := card_union_add_card_inter (N0 ∩ G.neighborFinset m1) (N0 ∩ G.neighborFinset m2)
        have h2 := card_le_card (union_subset inter_subset_left inter_subset_left : (N0 ∩ G.neighborFinset m1) ∪ (N0 ∩ G.neighborFinset m2) ⊆ N0)
        have hm1_3 := hN0_hit m1 hm1M; have hm2_3 := hN0_hit m2 hm2M
        exact card_pos.mp (by omega)
      obtain ⟨x, hx⟩ := hcomm
      have hxN0 := (mem_inter.mp (mem_inter.mp hx).1).1
      have hxm1 := (G.mem_neighborFinset m1 x).mp (mem_inter.mp (mem_inter.mp hx).1).2
      have hxm2 := (G.mem_neighborFinset m2 x).mp (mem_inter.mp (mem_inter.mp hx).2).2
      have hxC := hN0_sub hxN0; have hw0x := (G.mem_neighborFinset w0 x).mp (mem_inter.mp hxN0).1
      have hM_eq : M = {m1, m2} := by
        refine (eq_of_subset_of_card_le (insert_subset hm1M (singleton_subset_iff.mpr hm2M)) ?_).symm
        rw [card_insert_of_notMem (by simp [hm12]), card_singleton, hM2]
      refine ⟨{w0, x}, insert_subset hw0C (singleton_subset_iff.mpr hxC), mem_insert_self _ _,
        (card_insert_le _ _).trans (by rw [card_singleton]), isConnectedSet_pair_s5 G hw0x, fun v hv => ?_⟩
      by_cases hvw0 : v = w0; exact Or.inl (by simp [hvw0])
      by_cases hvN0 : v ∈ N0; exact Or.inr ⟨w0, mem_insert_self _ _, (G.mem_neighborFinset w0 v).mp (mem_inter.mp hvN0).1⟩
      have hvM : v ∈ M := mem_sdiff.mpr ⟨hv, fun h => by rcases mem_insert.mp h with heq | h'; exact hvw0 heq; exact hvN0 h'⟩
      rw [hM_eq] at hvM
      rcases mem_insert.mp hvM with rfl | h2
      · exact Or.inr ⟨x, mem_insert_of_mem (mem_singleton_self x), hxm1.symm⟩
      · rw [mem_singleton.mp h2]; exact Or.inr ⟨x, mem_insert_of_mem (mem_singleton_self x), hxm2.symm⟩

/-- **Helper 2**: 9-vertex connected `C` with `|Ub| ≥ 4`, `|Zb| ≤ 3`, `δ ≥ 3`,
    `deg ≥ 4` outside `Ub`, `deg ≥ 5` outside `Zb ∪ Ub` has `Db ⊆ insert u C`, `u ∈ Db`,
    `Db.card ≤ 4`, `IsConnectedSet G Db`, dominating `C`. -/
lemma nine_cds_ub_ge4_le4_s5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) (C Zb : Finset V) (_huC : u ∉ C) (hC9 : C.card = 9)
    (hCconn : (G.induce (C : Set V)).Connected)
    (_hZb_sub : Zb ⊆ C) (_hZb_le3 : Zb.card ≤ 3)
    (hUb_ge4 : 4 ≤ (G.neighborFinset u ∩ C).card)
    (hdeg4_nU : ∀ v ∈ C \ (G.neighborFinset u ∩ C), 4 ≤ (G.neighborFinset v ∩ C).card)
    (_hdeg5 : ∀ v ∈ C \ (Zb ∪ (G.neighborFinset u ∩ C)), 5 ≤ (G.neighborFinset v ∩ C).card) :
    ∃ Db ⊆ insert u C, u ∈ Db ∧ Db.card ≤ 4 ∧ IsConnectedSet G Db ∧
      ∀ v ∈ C, v ∈ Db ∨ ∃ d ∈ Db, G.Adj d v := by
  classical
  let Ub := G.neighborFinset u ∩ C
  have hUb_sub : Ub ⊆ C := inter_subset_right
  let M := C \ Ub
  have hM_sub : M ⊆ C := sdiff_subset
  have hM_card : M.card = 9 - Ub.card := by
    rw [Finset.card_sdiff_of_subset hUb_sub, hC9]
  have hUb_ge4' : 4 ≤ Ub.card := hUb_ge4
  have hM_le5 : M.card ≤ 5 := by omega
  have hM_deg4 : ∀ m ∈ M, 4 ≤ (G.neighborFinset m ∩ C).card := fun m hm => hdeg4_nU m hm
  have hconn_of : ∀ S : Finset V, S ⊆ Ub → S.card ≤ 3 →
      (∀ m ∈ M, ∃ s ∈ S, G.Adj s m) →
      ∃ Db ⊆ insert u C, u ∈ Db ∧ Db.card ≤ 4 ∧ IsConnectedSet G Db ∧
        ∀ v ∈ C, v ∈ Db ∨ ∃ d ∈ Db, G.Adj d v := fun S hSU hSc hSdom => by
    refine ⟨insert u S, insert_subset (mem_insert_self _ _) (fun x hx => mem_insert_of_mem (hUb_sub (hSU hx))),
      mem_insert_self _ _, (card_insert_le _ _).trans (by omega), ?_, fun v hv => ?_⟩
    · refine ⟨⟨u, mem_insert_self _ _⟩, ?_⟩
      have hru : ∀ x ∈ insert u S, ReachIn G (insert u S) x u := fun x hx => by
        rcases mem_insert.mp hx with rfl | hxS; exact reachIn_refl (mem_insert_self _ _)
        have hux : G.Adj u x := (G.mem_neighborFinset u x).mp (mem_inter.mp (hSU hxS)).1
        exact ⟨Walk.cons hux.symm Walk.nil, fun t ht => by
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false] at ht
          rcases ht with rfl | rfl; exact mem_insert_of_mem hxS; exact mem_insert_self _ _⟩
      intro x hx y hy; exact reachIn_trans (hru x hx) (reachIn_symm (hru y hy))
    · by_cases hvU : v ∈ Ub
      · exact Or.inr ⟨u, mem_insert_self _ _, (G.mem_neighborFinset u v).mp (mem_inter.mp hvU).1⟩
      · obtain ⟨s, hsS, hsv⟩ := hSdom v (mem_sdiff.mpr ⟨hv, hvU⟩)
        exact Or.inr ⟨s, mem_insert_of_mem hsS, hsv⟩
  by_cases hM3 : M.card ≤ 3
  · have hhit : ∀ m ∈ M, ∃ u1 ∈ Ub, G.Adj u1 m := fun m hm => by
      by_contra hno; push Not at hno
      have hsub : G.neighborFinset m ∩ C ⊆ M.erase m := fun t ht => by
        have htC := (mem_inter.mp ht).2; have hmt := (G.mem_neighborFinset m t).mp (mem_inter.mp ht).1
        refine mem_erase.mpr ⟨hmt.ne.symm, mem_sdiff.mpr ⟨htC, fun htU => hno t htU hmt.symm⟩⟩
      have h1 := card_le_card hsub; rw [card_erase_of_mem hm] at h1; have := hM_deg4 m hm; omega
    let S := M.attach.image (fun m => (hhit m.1 m.2).choose)
    have hSU : S ⊆ Ub := fun x hx => by
      obtain ⟨m, _, rfl⟩ := mem_image.mp hx; exact (hhit m.1 m.2).choose_spec.1
    have hSc : S.card ≤ 3 := (card_image_le).trans (by rw [card_attach]; exact hM3)
    exact hconn_of S hSU hSc fun m hm =>
      ⟨(hhit m hm).choose, mem_image.mpr ⟨⟨m, hm⟩, mem_attach _ _, rfl⟩, (hhit m hm).choose_spec.2⟩
  · by_cases hM4 : M.card = 4
    · have hhit : ∀ m ∈ M, 1 ≤ (Ub ∩ G.neighborFinset m).card := fun m hm => by
        have hsub : G.neighborFinset m ∩ C ⊆ (Ub ∩ G.neighborFinset m) ∪ M.erase m := fun t ht => by
          have htC := (mem_inter.mp ht).2; have hmt := (G.mem_neighborFinset m t).mp (mem_inter.mp ht).1
          by_cases htU : t ∈ Ub
          · exact mem_union_left _ (mem_inter.mpr ⟨htU, (G.mem_neighborFinset m t).mpr hmt⟩)
          · exact mem_union_right _ (mem_erase.mpr ⟨hmt.ne.symm, mem_sdiff.mpr ⟨htC, htU⟩⟩)
        have h1 := (card_le_card hsub).trans (card_union_le _ _)
        rw [card_erase_of_mem hm, hM4] at h1; have := hM_deg4 m hm; omega
      by_cases hex_u : ∃ u0 ∈ Ub, 2 ≤ (M.filter (fun m => G.Adj u0 m)).card
      · obtain ⟨u0, hu0U, hu0h⟩ := hex_u
        let M' := M \ M.filter (fun m => G.Adj u0 m)
        have hM'_le2 : M'.card ≤ 2 := by
          rw [Finset.card_sdiff_of_subset (filter_subset _ _), hM4]; omega
        let S := insert u0 (M'.attach.image (fun m =>
          (card_pos.mp (hhit m.1 (sdiff_subset m.2))).choose))
        have hSU : S ⊆ Ub := insert_subset hu0U fun x hx => by
          obtain ⟨m, _, rfl⟩ := mem_image.mp hx
          exact (mem_inter.mp (card_pos.mp (hhit m.1 (sdiff_subset m.2))).choose_spec).1
        have hSc : S.card ≤ 3 := (card_insert_le _ _).trans (Nat.succ_le_succ ((card_image_le).trans (by rw [card_attach]; exact hM'_le2)))
        refine hconn_of S hSU hSc fun m hm => ?_
        by_cases hm_u0 : G.Adj u0 m
        · exact ⟨u0, mem_insert_self _ _, hm_u0⟩
        · have hmM' : m ∈ M' := mem_sdiff.mpr ⟨hm, fun h => hm_u0 (mem_filter.mp h).2⟩
          let w := (card_pos.mp (hhit m (sdiff_subset hmM'))).choose
          have hw := (card_pos.mp (hhit m (sdiff_subset hmM'))).choose_spec
          have hwS : w ∈ S := mem_insert_of_mem (mem_image.mpr ⟨⟨m, hmM'⟩, mem_attach _ _, rfl⟩)
          exact ⟨w, hwS, ((G.mem_neighborFinset m w).mp (mem_inter.mp hw).2).symm⟩
      · push Not at hex_u
        have hUb5 : Ub.card = 5 := by omega
        have hM_sum_ub : ∑ m ∈ M, (Ub.filter (fun u0 => G.Adj u0 m)).card ≤ 5 := by
          have hcomm : ∑ m ∈ M, (Ub.filter (fun u0 => G.Adj u0 m)).card =
              ∑ u0 ∈ Ub, (M.filter (fun m => G.Adj u0 m)).card := by
            simp only [Finset.card_filter]; exact Finset.sum_comm
          rw [hcomm]
          calc ∑ u0 ∈ Ub, (M.filter (fun m => G.Adj u0 m)).card
              ≤ ∑ _u0 ∈ Ub, 1 := Finset.sum_le_sum fun u0 hu0 => by have := hex_u u0 hu0; omega
            _ = 5 := by simp [hUb5]
        have hhit' : ∀ m ∈ M, 1 ≤ (Ub.filter (fun u0 => G.Adj u0 m)).card := fun m hm => by
          have h1 := hhit m hm
          have heq : Ub ∩ G.neighborFinset m = Ub.filter (fun u0 => G.Adj u0 m) := by
            ext t; simp [mem_inter, mem_filter, G.mem_neighborFinset, G.adj_comm]
          rwa [heq] at h1
        have hex_m2 : ∃ m2 ∈ M, (Ub.filter (fun u0 => G.Adj u0 m2)).card = 1 := by
          by_contra hno; push Not at hno
          have hlb : 8 ≤ ∑ m ∈ M, (Ub.filter (fun u0 => G.Adj u0 m)).card := by
            calc 8 = ∑ _m ∈ M, 2 := by simp [hM4]
              _ ≤ ∑ m ∈ M, (Ub.filter (fun u0 => G.Adj u0 m)).card := Finset.sum_le_sum fun m hm => by
                have h1 := hhit' m hm; have h2 := hno m hm; omega
          omega
        obtain ⟨m2, hm2M, hm2_1⟩ := hex_m2
        have hm2C := hM_sub hm2M
        obtain ⟨u2, hu2⟩ := card_pos.mp (by omega : 0 < (Ub.filter (fun u0 => G.Adj u0 m2)).card)
        have hu2U := (mem_filter.mp hu2).1; have hu2m2 := (mem_filter.mp hu2).2
        have hm2_all : M.erase m2 ⊆ G.neighborFinset m2 ∩ C := by
          have hsub : G.neighborFinset m2 ∩ C ⊆ insert u2 (M.erase m2) := fun t ht => by
            have htC := (mem_inter.mp ht).2; have hmt := (G.mem_neighborFinset m2 t).mp (mem_inter.mp ht).1
            by_cases htU : t ∈ Ub
            · have ht_in : t ∈ Ub.filter (fun u0 => G.Adj u0 m2) := mem_filter.mpr ⟨htU, hmt.symm⟩
              have heq : ({u2} : Finset V) = Ub.filter (fun u0 => G.Adj u0 m2) :=
                eq_of_subset_of_card_le (singleton_subset_iff.mpr hu2) (by rw [card_singleton, hm2_1])
              rw [← heq, mem_singleton] at ht_in; exact ht_in ▸ mem_insert_self _ _
            · exact mem_insert_of_mem (mem_erase.mpr ⟨hmt.ne.symm, mem_sdiff.mpr ⟨htC, htU⟩⟩)
          have hu2n : u2 ∉ M.erase m2 := fun h => (mem_sdiff.mp (erase_subset _ _ h)).2 hu2U
          have hm2_4 := hM_deg4 m2 hm2M
          have heq := eq_of_subset_of_card_le hsub (by
            rw [card_insert_of_notMem hu2n, card_erase_of_mem hm2M, hM4]; omega)
          intro t ht
          have hmem : t ∈ G.neighborFinset m2 ∩ C := heq ▸ mem_insert_of_mem ht
          exact hmem
        have hu2C := hUb_sub hu2U; have huu2 : G.Adj u u2 := (G.mem_neighborFinset u u2).mp (mem_inter.mp hu2U).1
        refine ⟨{u, u2, m2}, insert_subset (mem_insert_self _ _) (insert_subset (mem_insert_of_mem hu2C) (singleton_subset_iff.mpr (mem_insert_of_mem hm2C))),
          mem_insert_self _ _, (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton]; omega))), ?_, ?_⟩
        · have h1 := isConnectedSet_pair_s5 G huu2
          have h2 : IsConnectedSet G {m2, u, u2} := isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self u2)) hu2m2.symm
          have hset : ({m2, u, u2} : Finset V) = {u, u2, m2} := by ext t; simp [or_comm, or_left_comm]
          rwa [← hset]
        · intro v hv
          by_cases hvU : v ∈ Ub
          · exact Or.inr ⟨u, mem_insert_self _ _, (G.mem_neighborFinset u v).mp (mem_inter.mp hvU).1⟩
          · have hvM : v ∈ M := mem_sdiff.mpr ⟨hv, hvU⟩
            by_cases hvm2 : v = m2
            · exact Or.inl (by simp [hvm2])
            · exact Or.inr ⟨m2, by simp, (G.mem_neighborFinset m2 v).mp (mem_inter.mp (hm2_all (mem_erase.mpr ⟨hvm2, hvM⟩))).1⟩
    · have hM5 : M.card = 5 := by omega
      have hUb4 : Ub.card = 4 := by omega
      by_cases hex_m0 : ∃ m0 ∈ M, (Ub.filter (fun u0 => G.Adj u0 m0)).card = 0
      · obtain ⟨m0, hm0M, hm0_0⟩ := hex_m0
        have hm0C := hM_sub hm0M
        have hm0_all : M.erase m0 ⊆ G.neighborFinset m0 ∩ C := by
          have hsub : G.neighborFinset m0 ∩ C ⊆ M.erase m0 := fun t ht => by
            have htC := (mem_inter.mp ht).2; have hmt := (G.mem_neighborFinset m0 t).mp (mem_inter.mp ht).1
            by_cases htU : t ∈ Ub
            · exfalso
              have hmem : t ∈ Ub.filter (fun u0 => G.Adj u0 m0) := mem_filter.mpr ⟨htU, hmt.symm⟩
              rw [card_eq_zero.mp hm0_0] at hmem; exact notMem_empty t hmem
            · exact mem_erase.mpr ⟨hmt.ne.symm, mem_sdiff.mpr ⟨htC, htU⟩⟩
          have heq := eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hm0M, hM5]; have := hM_deg4 m0 hm0M; omega)
          exact heq ▸ Subset.rfl
        obtain ⟨u0⟩ := card_pos.mp (by omega : 0 < Ub.card)
        obtain ⟨c, hcU, b, hbC, hbNU, hcb⟩ := exists_edge_leaving_sub_s5 G C Ub hCconn hUb_sub
          (card_pos.mp (by omega : 0 < Ub.card)).choose_spec hm0C (mem_sdiff.mp hm0M).2
        have hbM : b ∈ M := mem_sdiff.mpr ⟨hbC, hbNU⟩
        have hb_ne_m0 : b ≠ m0 := fun h => by
          have hmem : c ∈ Ub.filter (fun u0 => G.Adj u0 m0) := mem_filter.mpr ⟨hcU, h ▸ hcb⟩
          rw [card_eq_zero.mp hm0_0] at hmem; exact notMem_empty c hmem
        have hbm0 : G.Adj b m0 := ((G.mem_neighborFinset m0 b).mp (mem_inter.mp (hm0_all (mem_erase.mpr ⟨hb_ne_m0, hbM⟩))).1).symm
        have hcC := hUb_sub hcU; have huc : G.Adj u c := (G.mem_neighborFinset u c).mp (mem_inter.mp hcU).1
        refine ⟨{u, c, b, m0}, insert_subset (mem_insert_self _ _) (insert_subset (mem_insert_of_mem hcC)
          (insert_subset (mem_insert_of_mem hbC) (singleton_subset_iff.mpr (mem_insert_of_mem hm0C)))), mem_insert_self _ _,
          (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton]))))), ?_, ?_⟩
        · have h1 := isConnectedSet_pair_s5 G huc
          have h2 : IsConnectedSet G {b, u, c} := isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self c)) hcb.symm
          have h3 : IsConnectedSet G {m0, b, u, c} := isConnectedSet_insert_of_adj G h2 (mem_insert_self b _) hbm0.symm
          have hset : ({m0, b, u, c} : Finset V) = {u, c, b, m0} := by ext t; simp [or_comm, or_left_comm]
          rwa [← hset]
        · intro v hv
          by_cases hvU : v ∈ Ub
          · exact Or.inr ⟨u, mem_insert_self _ _, (G.mem_neighborFinset u v).mp (mem_inter.mp hvU).1⟩
          · have hvM : v ∈ M := mem_sdiff.mpr ⟨hv, hvU⟩
            by_cases hvm0 : v = m0; exact Or.inl (by simp [hvm0])
            exact Or.inr ⟨m0, by simp, (G.mem_neighborFinset m0 v).mp (mem_inter.mp (hm0_all (mem_erase.mpr ⟨hvm0, hvM⟩))).1⟩
      · push Not at hex_m0
        have hhit : ∀ m ∈ M, 1 ≤ (Ub.filter (fun u0 => G.Adj u0 m)).card := fun m hm =>
          Nat.pos_of_ne_zero (hex_m0 m hm)
        by_cases hex_u3 : ∃ u0 ∈ Ub, 3 ≤ (M.filter (fun m => G.Adj u0 m)).card
        · obtain ⟨u0, hu0U, hu0h⟩ := hex_u3
          let M' := M \ M.filter (fun m => G.Adj u0 m)
          have hM'_le2 : M'.card ≤ 2 := by rw [Finset.card_sdiff_of_subset (filter_subset _ _), hM5]; omega
          let S := insert u0 (M'.attach.image (fun m => (card_pos.mp (hhit m.1 (sdiff_subset m.2))).choose))
          have hSU : S ⊆ Ub := insert_subset hu0U fun x hx => by
            obtain ⟨m, _, rfl⟩ := mem_image.mp hx; exact (mem_filter.mp (card_pos.mp (hhit m.1 (sdiff_subset m.2))).choose_spec).1
          have hSc : S.card ≤ 3 := (card_insert_le _ _).trans (Nat.succ_le_succ ((card_image_le).trans (by rw [card_attach]; exact hM'_le2)))
          refine hconn_of S hSU hSc fun m hm => ?_
          by_cases hm_u0 : G.Adj u0 m; exact ⟨u0, mem_insert_self _ _, hm_u0⟩
          have hmM' : m ∈ M' := mem_sdiff.mpr ⟨hm, fun h => hm_u0 (mem_filter.mp h).2⟩
          let w := (card_pos.mp (hhit m (sdiff_subset hmM'))).choose
          exact ⟨w, mem_insert_of_mem (mem_image.mpr ⟨⟨m, hmM'⟩, mem_attach _ _, rfl⟩),
            (mem_filter.mp (card_pos.mp (hhit m (sdiff_subset hmM'))).choose_spec).2⟩
        · push Not at hex_u3
          have hsum_ub : ∑ m ∈ M, (Ub.filter (fun u0 => G.Adj u0 m)).card ≤ 8 := by
            have hcomm : ∑ m ∈ M, (Ub.filter (fun u0 => G.Adj u0 m)).card =
                ∑ u0 ∈ Ub, (M.filter (fun m => G.Adj u0 m)).card := by
              simp only [Finset.card_filter]; exact Finset.sum_comm
            rw [hcomm]
            calc ∑ u0 ∈ Ub, (M.filter (fun m => G.Adj u0 m)).card
                ≤ ∑ _u0 ∈ Ub, 2 := Finset.sum_le_sum fun u0 hu0 => by have := hex_u3 u0 hu0; omega
              _ = 8 := by simp [hUb4]
          have hex_m1 : ∃ m1 ∈ M, (Ub.filter (fun u0 => G.Adj u0 m1)).card = 1 := by
            by_contra hno; push Not at hno
            have hlb : 10 ≤ ∑ m ∈ M, (Ub.filter (fun u0 => G.Adj u0 m)).card := by
              calc 10 = ∑ _m ∈ M, 2 := by simp [hM5]
                _ ≤ ∑ m ∈ M, (Ub.filter (fun u0 => G.Adj u0 m)).card := Finset.sum_le_sum fun m hm => by
                  have h1 := hhit m hm; have h2 := hno m hm; omega
            omega
          obtain ⟨m1, hm1M, hm1_1⟩ := hex_m1
          have hm1C := hM_sub hm1M
          obtain ⟨u1, hu1⟩ := card_pos.mp (by omega : 0 < (Ub.filter (fun u0 => G.Adj u0 m1)).card)
          have hu1U := (mem_filter.mp hu1).1; have hu1m1 := (mem_filter.mp hu1).2
          have hu1C := hUb_sub hu1U; have huu1 : G.Adj u u1 := (G.mem_neighborFinset u u1).mp (mem_inter.mp hu1U).1
          have hm1_M_ge3 : 3 ≤ (M.filter (fun t => G.Adj m1 t)).card := by
            have hsub : G.neighborFinset m1 ∩ C ⊆ Ub.filter (fun u0 => G.Adj u0 m1) ∪ M.filter (fun t => G.Adj m1 t) := fun t ht => by
              have htC := (mem_inter.mp ht).2; have hmt := (G.mem_neighborFinset m1 t).mp (mem_inter.mp ht).1
              by_cases htU : t ∈ Ub
              · exact mem_union_left _ (mem_filter.mpr ⟨htU, hmt.symm⟩)
              · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨htC, htU⟩, hmt⟩)
            have h1 := (card_le_card hsub).trans (card_union_le _ _); have := hM_deg4 m1 hm1M; omega
          let R1 := M \ insert m1 (M.filter (fun t => G.Adj m1 t))
          have hm1n : m1 ∉ M.filter (fun t => G.Adj m1 t) := fun h => G.irrefl (mem_filter.mp h).2
          have hR1_le1 : R1.card ≤ 1 := by
            rw [Finset.card_sdiff_of_subset (insert_subset hm1M (filter_subset _ _)), card_insert_of_notMem hm1n, hM5]; omega
          by_cases hR1_0 : R1.card = 0
          · refine ⟨{u, u1, m1}, insert_subset (mem_insert_self _ _) (insert_subset (mem_insert_of_mem hu1C) (singleton_subset_iff.mpr (mem_insert_of_mem hm1C))),
              mem_insert_self _ _, (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton]; omega))), ?_, ?_⟩
            · have h1 := isConnectedSet_pair_s5 G huu1
              have h2 : IsConnectedSet G {m1, u, u1} := isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self u1)) hu1m1.symm
              have hset : ({m1, u, u1} : Finset V) = {u, u1, m1} := by ext t; simp [or_comm, or_left_comm]
              rwa [← hset]
            · intro v hv
              by_cases hvU : v ∈ Ub; exact Or.inr ⟨u, mem_insert_self _ _, (G.mem_neighborFinset u v).mp (mem_inter.mp hvU).1⟩
              have hvM : v ∈ M := mem_sdiff.mpr ⟨hv, hvU⟩
              by_cases hvm1 : v = m1; exact Or.inl (by simp [hvm1])
              by_cases hadj : G.Adj m1 v; exact Or.inr ⟨m1, by simp, hadj⟩
              exfalso
              have hmem : v ∈ R1 := mem_sdiff.mpr ⟨hvM, fun h => by rcases mem_insert.mp h with heq | h'; exact hvm1 heq; exact hadj (mem_filter.mp h').2⟩
              rw [card_eq_zero.mp hR1_0] at hmem; exact notMem_empty v hmem
          · obtain ⟨m2, hm2R1⟩ := card_pos.mp (by omega : 0 < R1.card)
            have hm2M : m2 ∈ M := (mem_sdiff.mp hm2R1).1
            obtain ⟨u2, hu2⟩ := card_pos.mp (hhit m2 hm2M)
            have hu2U := (mem_filter.mp hu2).1; have hu2m2 := (mem_filter.mp hu2).2
            have hu2C := hUb_sub hu2U; have huu2 : G.Adj u u2 := (G.mem_neighborFinset u u2).mp (mem_inter.mp hu2U).1
            refine ⟨{u, u1, u2, m1}, insert_subset (mem_insert_self _ _) (insert_subset (mem_insert_of_mem hu1C)
              (insert_subset (mem_insert_of_mem hu2C) (singleton_subset_iff.mpr (mem_insert_of_mem hm1C)))), mem_insert_self _ _,
              (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton]))))), ?_, ?_⟩
            · have h1 := isConnectedSet_pair_s5 G huu1
              have h2 : IsConnectedSet G {u2, u, u1} := isConnectedSet_insert_of_adj G h1 (mem_insert_self u _) huu2.symm
              have h3 : IsConnectedSet G {m1, u2, u, u1} := isConnectedSet_insert_of_adj G h2 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self u1))) hu1m1.symm
              have hset : ({m1, u2, u, u1} : Finset V) = {u, u1, u2, m1} := by ext t; simp [or_comm, or_left_comm]
              rwa [← hset]
            · intro v hv
              by_cases hvU : v ∈ Ub; exact Or.inr ⟨u, mem_insert_self _ _, (G.mem_neighborFinset u v).mp (mem_inter.mp hvU).1⟩
              have hvM : v ∈ M := mem_sdiff.mpr ⟨hv, hvU⟩
              by_cases hvm1 : v = m1; exact Or.inl (by simp [hvm1])
              by_cases hadj : G.Adj m1 v; exact Or.inr ⟨m1, by simp, hadj⟩
              have hvR1 : v ∈ R1 := mem_sdiff.mpr ⟨hvM, fun h => by rcases mem_insert.mp h with heq | h'; exact hvm1 heq; exact hadj (mem_filter.mp h').2⟩
              have heq : v = m2 := by
                by_contra hne
                have h2 := card_le_card (insert_subset hvR1 (singleton_subset_iff.mpr hm2R1))
                rw [card_insert_of_notMem (by simp [hne]), card_singleton] at h2; omega
              exact Or.inr ⟨u2, by simp, (heq ▸ hu2m2)⟩

/-- **Helper 3**: 9-vertex `C` with `|Ub| ≥ 5`, `1 ≤ |Zb| ≤ 2`, `δ ≥ 4`, `deg ≥ 5` outside `Zb ∪ Ub`
    has `Db ⊆ insert u C` with `u ∈ Db`, `(Db ∩ Zb).Nonempty`, `Db.card ≤ 4`, `IsConnectedSet G Db`, dominating `C`. -/
lemma nine_cds_ub_ge5_z_le4_s5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) (C Zb : Finset V) (huC : u ∉ C) (hC9 : C.card = 9)
    (hZb_sub : Zb ⊆ C) (hZb_ne : Zb.Nonempty) (hZb_le2 : Zb.card ≤ 2)
    (hUb_ge5 : 5 ≤ (G.neighborFinset u ∩ C).card)
    (hdeg4 : ∀ v ∈ C, 4 ≤ (G.neighborFinset v ∩ C).card)
    (hdeg5 : ∀ v ∈ C \ (Zb ∪ (G.neighborFinset u ∩ C)), 5 ≤ (G.neighborFinset v ∩ C).card) :
    ∃ Db ⊆ insert u C, u ∈ Db ∧ (Db ∩ Zb).Nonempty ∧ Db.card ≤ 4 ∧ IsConnectedSet G Db ∧
      ∀ v ∈ C, v ∈ Db ∨ ∃ d ∈ Db, G.Adj d v := by
  classical
  let Ub := G.neighborFinset u ∩ C
  have hUb_sub : Ub ⊆ C := inter_subset_right
  let M := C \ Ub
  have hM_sub : M ⊆ C := sdiff_subset
  have hM_card : M.card = 9 - Ub.card := by rw [Finset.card_sdiff_of_subset hUb_sub, hC9]
  have hUb_ge5' : 5 ≤ Ub.card := hUb_ge5
  have hUb_le9 : Ub.card ≤ 9 := (card_le_card hUb_sub).trans hC9.le
  have hM_le4 : M.card ≤ 4 := by omega
  have hUb_eq : Ub.card + M.card = 9 := by omega
  obtain ⟨z0, hz0Z⟩ := hZb_ne
  have hz0C := hZb_sub hz0Z
  have hret_3 : ∀ u1 m1 : V, u1 ∈ Ub → G.Adj u1 m1 → m1 ∈ M → z0 ∈ Ub →
      (∀ m ∈ M, m = m1 ∨ G.Adj m1 m ∨ G.Adj z0 m) →
      ∃ Db ⊆ insert u C, u ∈ Db ∧ (Db ∩ Zb).Nonempty ∧ Db.card ≤ 4 ∧ IsConnectedSet G Db ∧
        ∀ v ∈ C, v ∈ Db ∨ ∃ d ∈ Db, G.Adj d v := fun u1 m1 hu1U hu1m1 hm1M hz0U hdom => by
    have huu1 : G.Adj u u1 := (G.mem_neighborFinset u u1).mp (mem_inter.mp hu1U).1
    have huz0 : G.Adj u z0 := (G.mem_neighborFinset u z0).mp (mem_inter.mp hz0U).1
    have hu1C := hUb_sub hu1U; have hm1C := hM_sub hm1M
    refine ⟨{u, z0, u1, m1}, insert_subset (mem_insert_self _ _) (insert_subset (mem_insert_of_mem hz0C)
      (insert_subset (mem_insert_of_mem hu1C) (singleton_subset_iff.mpr (mem_insert_of_mem hm1C)))),
      mem_insert_self _ _, ⟨z0, mem_inter.mpr ⟨by simp, hz0Z⟩⟩,
      (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton]))))), ?_, ?_⟩
    · have h1 := isConnectedSet_pair_s5 G huu1
      have h2 : IsConnectedSet G {z0, u, u1} := isConnectedSet_insert_of_adj G h1 (mem_insert_self u _) huz0.symm
      have h3 : IsConnectedSet G {m1, z0, u, u1} := isConnectedSet_insert_of_adj G h2 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self u1))) hu1m1.symm
      have hset : ({m1, z0, u, u1} : Finset V) = {u, z0, u1, m1} := by ext t; simp [or_comm, or_left_comm]
      rwa [← hset]
    · intro v hv
      by_cases hvU : v ∈ Ub; exact Or.inr ⟨u, mem_insert_self _ _, (G.mem_neighborFinset u v).mp (mem_inter.mp hvU).1⟩
      rcases hdom v (mem_sdiff.mpr ⟨hv, hvU⟩) with rfl | h1 | h2
      · exact Or.inl (by simp)
      · exact Or.inr ⟨m1, by simp, h1⟩
      · exact Or.inr ⟨z0, by simp, h2⟩
  have hret_u1u2 : ∀ u1 u2 : V, u1 ∈ Ub → u2 ∈ Ub → G.Adj u1 z0 →
      (∀ m ∈ M.erase z0, G.Adj z0 m ∨ G.Adj u1 m ∨ G.Adj u2 m) →
      ∃ Db ⊆ insert u C, u ∈ Db ∧ (Db ∩ Zb).Nonempty ∧ Db.card ≤ 4 ∧ IsConnectedSet G Db ∧
        ∀ v ∈ C, v ∈ Db ∨ ∃ d ∈ Db, G.Adj d v := fun u1 u2 hu1U hu2U hu1z0 hdom => by
    have huu1 : G.Adj u u1 := (G.mem_neighborFinset u u1).mp (mem_inter.mp hu1U).1
    have huu2 : G.Adj u u2 := (G.mem_neighborFinset u u2).mp (mem_inter.mp hu2U).1
    have hu1C := hUb_sub hu1U; have hu2C := hUb_sub hu2U
    refine ⟨{u, u1, z0, u2}, insert_subset (mem_insert_self _ _) (insert_subset (mem_insert_of_mem hu1C)
      (insert_subset (mem_insert_of_mem hz0C) (singleton_subset_iff.mpr (mem_insert_of_mem hu2C)))),
      mem_insert_self _ _, ⟨z0, mem_inter.mpr ⟨by simp, hz0Z⟩⟩,
      (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton]))))), ?_, ?_⟩
    · have h1 := isConnectedSet_pair_s5 G huu1
      have h2 : IsConnectedSet G {z0, u, u1} := isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self u1)) hu1z0.symm
      have h3 : IsConnectedSet G {u2, z0, u, u1} := isConnectedSet_insert_of_adj G h2 (mem_insert_of_mem (mem_insert_self u _)) huu2.symm
      have hset : ({u2, z0, u, u1} : Finset V) = {u, u1, z0, u2} := by ext t; simp [or_comm, or_left_comm]
      rwa [← hset]
    · intro v hv
      by_cases hvU : v ∈ Ub; exact Or.inr ⟨u, mem_insert_self _ _, (G.mem_neighborFinset u v).mp (mem_inter.mp hvU).1⟩
      by_cases hvz : v = z0; exact Or.inl (by simp [hvz])
      rcases hdom v (mem_erase.mpr ⟨hvz, mem_sdiff.mpr ⟨hv, hvU⟩⟩) with h1 | h2 | h3
      · exact Or.inr ⟨z0, by simp, h1⟩
      · exact Or.inr ⟨u1, by simp, h2⟩
      · exact Or.inr ⟨u2, by simp, h3⟩
  have hM_hit : ∀ m ∈ M, 1 ≤ (Ub.filter (fun u1 => G.Adj u1 m)).card := fun m hm => by
    have hsub : G.neighborFinset m ∩ C ⊆ Ub.filter (fun u1 => G.Adj u1 m) ∪ M.erase m := fun t ht => by
      have htC := (mem_inter.mp ht).2; have hmt := (G.mem_neighborFinset m t).mp (mem_inter.mp ht).1
      by_cases htU : t ∈ Ub; exact mem_union_left _ (mem_filter.mpr ⟨htU, hmt.symm⟩)
      exact mem_union_right _ (mem_erase.mpr ⟨hmt.ne.symm, mem_sdiff.mpr ⟨htC, htU⟩⟩)
    have h1 := (card_le_card hsub).trans (card_union_le _ _); rw [card_erase_of_mem hm] at h1; have := hdeg4 m (hM_sub hm); omega
  by_cases hz0U : z0 ∈ Ub
  · have huz0 : G.Adj u z0 := (G.mem_neighborFinset u z0).mp (mem_inter.mp hz0U).1
    let M' := M.filter (fun m => ¬ G.Adj z0 m)
    by_cases hM'2 : M'.card ≤ 2
    · let S : Finset V := insert u (insert z0 (M'.attach.image (fun m => (card_pos.mp (hM_hit m.1 (filter_subset _ _ m.2))).choose)))
      have hSU : S ⊆ insert u C := insert_subset (mem_insert_self _ _) (insert_subset (mem_insert_of_mem hz0C) fun x hx => by
        obtain ⟨m, _, rfl⟩ := mem_image.mp hx; exact mem_insert_of_mem (hUb_sub (mem_filter.mp (card_pos.mp (hM_hit m.1 (filter_subset _ _ m.2))).choose_spec).1))
      have hSc : S.card ≤ 4 := (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_image_le).trans (by rw [card_attach]; exact hM'2)))))
      refine ⟨S, hSU, mem_insert_self _ _, ⟨z0, mem_inter.mpr ⟨by simp [S], hz0Z⟩⟩, hSc, ?_, fun v hv => ?_⟩
      · refine ⟨⟨u, mem_insert_self _ _⟩, ?_⟩
        have hru : ∀ x ∈ S, ReachIn G S x u := fun x hx => by
          rcases mem_insert.mp hx with rfl | h1; exact reachIn_refl (mem_insert_self _ _)
          rcases mem_insert.mp h1 with hxz | h2
          · rw [hxz]
            exact ⟨Walk.cons huz0.symm Walk.nil, fun t ht => by
              simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false] at ht
              rcases ht with rfl | rfl <;> simp [S]⟩
          · obtain ⟨m, _, rfl⟩ := mem_image.mp h2
            let w := (card_pos.mp (hM_hit m.1 (filter_subset _ _ m.2))).choose
            have hwU := (mem_filter.mp (card_pos.mp (hM_hit m.1 (filter_subset _ _ m.2))).choose_spec).1
            have huw : G.Adj u w := (G.mem_neighborFinset u w).mp (mem_inter.mp hwU).1
            exact ⟨Walk.cons huw.symm Walk.nil, fun t ht => by
              simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false] at ht
              rcases ht with rfl | rfl; exact mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨m, mem_attach _ _, rfl⟩)); exact mem_insert_self _ _⟩
        intro x hx y hy; exact reachIn_trans (hru x hx) (reachIn_symm (hru y hy))
      · by_cases hvU : v ∈ Ub; exact Or.inr ⟨u, mem_insert_self _ _, (G.mem_neighborFinset u v).mp (mem_inter.mp hvU).1⟩
        have hvM : v ∈ M := mem_sdiff.mpr ⟨hv, hvU⟩
        by_cases hvz : G.Adj z0 v; exact Or.inr ⟨z0, by simp [S], hvz⟩
        have hvM' : v ∈ M' := mem_filter.mpr ⟨hvM, hvz⟩
        let w := (card_pos.mp (hM_hit v hvM)).choose
        exact Or.inr ⟨w, mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨⟨v, hvM'⟩, mem_attach _ _, rfl⟩)),
          (mem_filter.mp (card_pos.mp (hM_hit v hvM)).choose_spec).2⟩
    · have hM'3 : 3 ≤ M'.card := by omega
      have hM'_le_M : M'.card ≤ M.card := card_le_card (filter_subset _ _)
      have hM'4 : M'.card ≤ 4 := hM'_le_M.trans hM_le4
      have hM_34 : M.card = 3 ∨ M.card = 4 := by omega
      let Ub' := Ub.erase z0
      have hUb'_card : Ub'.card = Ub.card - 1 := card_erase_of_mem hz0U
      have hM'_sub_Ub' : ∀ m ∈ M', (Ub'.filter (fun u1 => G.Adj u1 m)).card = (Ub.filter (fun u1 => G.Adj u1 m)).card := fun m hm => by
        congr 1; ext u1; simp only [mem_filter]
        exact ⟨fun h => ⟨erase_subset _ _ h.1, h.2⟩, fun h => ⟨mem_erase.mpr ⟨fun heq => (mem_filter.mp hm).2 (heq ▸ h.2), h.1⟩, h.2⟩⟩
      have hm_deg5_ub : ∀ m ∈ M', m ∉ Zb → 5 - (M.card - 1) ≤ (Ub.filter (fun u1 => G.Adj u1 m)).card := fun m hm hmZ => by
        have hmM := (mem_filter.mp hm).1
        have hsub : G.neighborFinset m ∩ C ⊆ Ub.filter (fun u1 => G.Adj u1 m) ∪ M.erase m := fun t ht => by
          have htC := (mem_inter.mp ht).2; have hmt := (G.mem_neighborFinset m t).mp (mem_inter.mp ht).1
          by_cases htU : t ∈ Ub; exact mem_union_left _ (mem_filter.mpr ⟨htU, hmt.symm⟩)
          exact mem_union_right _ (mem_erase.mpr ⟨hmt.ne.symm, mem_sdiff.mpr ⟨htC, htU⟩⟩)
        have h1 := (card_le_card hsub).trans (card_union_le _ _); rw [card_erase_of_mem hmM] at h1
        have hm_5 := hdeg5 m (mem_sdiff.mpr ⟨hM_sub hmM, fun h => by
          rcases mem_union.mp h with h1' | h2'; exact hmZ h1'; exact (mem_sdiff.mp hmM).2 h2'⟩)
        omega
      have hex_u1_cover :
          (∃ u1 ∈ Ub', (M'.filter (fun m => G.Adj u1 m)).card ≥ M'.card - 1) →
          ∃ Db ⊆ insert u C, u ∈ Db ∧ (Db ∩ Zb).Nonempty ∧ Db.card ≤ 4 ∧ IsConnectedSet G Db ∧
            ∀ v ∈ C, v ∈ Db ∨ ∃ d ∈ Db, G.Adj d v := fun ⟨u1, hu1', hu1c⟩ => by
        have hu1U := erase_subset _ _ hu1'
        let R := M' \ M'.filter (fun m => G.Adj u1 m)
        have hR1 : R.card ≤ 1 := by rw [Finset.card_sdiff_of_subset (filter_subset _ _)]; omega
        by_cases hR0 : R.card = 0
        · refine ⟨{u, z0, u1}, insert_subset (mem_insert_self _ _) (insert_subset (mem_insert_of_mem hz0C)
            (singleton_subset_iff.mpr (mem_insert_of_mem (hUb_sub hu1U)))),
            mem_insert_self _ _, ⟨z0, mem_inter.mpr ⟨by simp, hz0Z⟩⟩,
            (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton]; omega))), ?_, fun v hv => ?_⟩
          · have h1 := isConnectedSet_pair_s5 G huz0
            have huu1 : G.Adj u u1 := (G.mem_neighborFinset u u1).mp (mem_inter.mp hu1U).1
            have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self u _) huu1.symm
            have hset : ({u1, u, z0} : Finset V) = {u, z0, u1} := by ext t; simp [or_comm, or_left_comm]
            rwa [← hset]
          · by_cases hvU : v ∈ Ub; exact Or.inr ⟨u, mem_insert_self _ _, (G.mem_neighborFinset u v).mp (mem_inter.mp hvU).1⟩
            have hvM : v ∈ M := mem_sdiff.mpr ⟨hv, hvU⟩
            by_cases hvz : G.Adj z0 v; exact Or.inr ⟨z0, by simp, hvz⟩
            have hvM' : v ∈ M' := mem_filter.mpr ⟨hvM, hvz⟩
            by_cases hvu1 : G.Adj u1 v; exact Or.inr ⟨u1, by simp, hvu1⟩
            exfalso
            have hmem : v ∈ R := mem_sdiff.mpr ⟨hvM', fun h => hvu1 (mem_filter.mp h).2⟩
            rw [card_eq_zero.mp hR0] at hmem; exact notMem_empty v hmem
        · obtain ⟨m0, hm0R⟩ := card_pos.mp (by omega : 0 < R.card)
          have hm0M' := (mem_sdiff.mp hm0R).1; have hm0M := (mem_filter.mp hm0M').1
          obtain ⟨u2, hu2⟩ := card_pos.mp (hM_hit m0 hm0M)
          have hu2U := (mem_filter.mp hu2).1; have hu2m0 := (mem_filter.mp hu2).2
          have huu1 : G.Adj u u1 := (G.mem_neighborFinset u u1).mp (mem_inter.mp hu1U).1
          have huu2 : G.Adj u u2 := (G.mem_neighborFinset u u2).mp (mem_inter.mp hu2U).1
          refine ⟨{u, z0, u1, u2}, insert_subset (mem_insert_self _ _) (insert_subset (mem_insert_of_mem hz0C)
            (insert_subset (mem_insert_of_mem (hUb_sub hu1U)) (singleton_subset_iff.mpr (mem_insert_of_mem (hUb_sub hu2U))))),
            mem_insert_self _ _, ⟨z0, mem_inter.mpr ⟨by simp, hz0Z⟩⟩,
            (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton]))))), ?_, fun v hv => ?_⟩
          · have h1 := isConnectedSet_pair_s5 G huz0
            have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self u _) huu1.symm
            have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_of_mem (mem_insert_self u _)) huu2.symm
            have hset : ({u2, u1, u, z0} : Finset V) = {u, z0, u1, u2} := by ext t; simp [or_comm, or_left_comm]
            rwa [← hset]
          · by_cases hvU : v ∈ Ub; exact Or.inr ⟨u, mem_insert_self _ _, (G.mem_neighborFinset u v).mp (mem_inter.mp hvU).1⟩
            have hvM : v ∈ M := mem_sdiff.mpr ⟨hv, hvU⟩
            by_cases hvz : G.Adj z0 v; exact Or.inr ⟨z0, by simp, hvz⟩
            have hvM' : v ∈ M' := mem_filter.mpr ⟨hvM, hvz⟩
            by_cases hvu1 : G.Adj u1 v; exact Or.inr ⟨u1, by simp, hvu1⟩
            have hvR : v ∈ R := mem_sdiff.mpr ⟨hvM', fun h => hvu1 (mem_filter.mp h).2⟩
            have heq : v = m0 := by
              by_contra hne
              have h2 := card_le_card (insert_subset hvR (singleton_subset_iff.mpr hm0R))
              rw [card_insert_of_notMem (by simp [hne]), card_singleton] at h2; omega
            exact Or.inr ⟨u2, by simp, heq ▸ hu2m0⟩
      rcases hM_34 with hM3 | hM4
      · have hUb6 : Ub.card = 6 := by omega
        have hUb'5 : Ub'.card = 5 := by omega
        have hM'3 : M'.card = 3 := by omega
        have hm2 : ∀ m ∈ M', 2 ≤ (Ub'.filter (fun u1 => G.Adj u1 m)).card := fun m hm => by
          rw [hM'_sub_Ub' m hm]
          have hmM := (mem_filter.mp hm).1
          have hsub : G.neighborFinset m ∩ C ⊆ Ub.filter (fun u1 => G.Adj u1 m) ∪ M.erase m := fun t ht => by
            have htC := (mem_inter.mp ht).2; have hmt := (G.mem_neighborFinset m t).mp (mem_inter.mp ht).1
            by_cases htU : t ∈ Ub; exact mem_union_left _ (mem_filter.mpr ⟨htU, hmt.symm⟩)
            exact mem_union_right _ (mem_erase.mpr ⟨hmt.ne.symm, mem_sdiff.mpr ⟨htC, htU⟩⟩)
          have h1 := (card_le_card hsub).trans (card_union_le _ _); rw [card_erase_of_mem hmM, hM3] at h1
          have := hdeg4 m (hM_sub hmM); omega
        refine hex_u1_cover ?_
        by_contra hno; push Not at hno
        have hsum_ub : ∑ m ∈ M', (Ub'.filter (fun u1 => G.Adj u1 m)).card ≤ 5 := by
          have hcomm : ∑ m ∈ M', (Ub'.filter (fun u1 => G.Adj u1 m)).card = ∑ u1 ∈ Ub', (M'.filter (fun m => G.Adj u1 m)).card := by
            simp only [Finset.card_filter]; exact Finset.sum_comm
          rw [hcomm]
          calc ∑ u1 ∈ Ub', (M'.filter (fun m => G.Adj u1 m)).card ≤ ∑ _u1 ∈ Ub', 1 := Finset.sum_le_sum fun u1 hu1 => by have := hno u1 hu1; omega
            _ = 5 := by simp [hUb'5]
        have hlb : 6 ≤ ∑ m ∈ M', (Ub'.filter (fun u1 => G.Adj u1 m)).card := by
          calc 6 = ∑ _m ∈ M', 2 := by simp [hM'3]
            _ ≤ ∑ m ∈ M', (Ub'.filter (fun u1 => G.Adj u1 m)).card := Finset.sum_le_sum fun m hm => hm2 m hm
        omega
      · have hUb5 : Ub.card = 5 := by omega
        have hUb'4 : Ub'.card = 4 := by omega
        by_cases hM'3 : M'.card = 3
        · have hsum_lb : 5 ≤ ∑ m ∈ M', (Ub'.filter (fun u1 => G.Adj u1 m)).card := by
            have hZM'_le1 : (M'.filter (fun m => m ∈ Zb)).card ≤ 1 := by
              have hsub : insert z0 (M'.filter (fun m => m ∈ Zb)) ⊆ Zb := insert_subset hz0Z fun x hx => (mem_filter.mp hx).2
              have hz0n : z0 ∉ M'.filter (fun m => m ∈ Zb) := fun h => (mem_sdiff.mp (filter_subset _ _ (mem_filter.mp h).1)).2 hz0U
              have := card_le_card hsub; rw [card_insert_of_notMem hz0n] at this; omega
            have hnonZ : 2 ≤ (M'.filter (fun m => m ∉ Zb)).card := by
              have hpart := Finset.card_filter_add_card_filter_not (s := M') (fun m => m ∈ Zb)
              rw [hM'3] at hpart; omega
            have hpart2 : (M'.filter (fun m => m ∈ Zb)).card + (M'.filter (fun m => m ∉ Zb)).card = 3 := by
              rw [← hM'3]; exact Finset.card_filter_add_card_filter_not (s := M') (fun m => m ∈ Zb)
            calc 5 = 2 * 2 + 1 := by norm_num
              _ ≤ (M'.filter (fun m => m ∉ Zb)).card * 2 + (M'.filter (fun m => m ∈ Zb)).card * 1 := by omega
              _ = ∑ _m ∈ M'.filter (fun m => m ∉ Zb), 2 + ∑ _m ∈ M'.filter (fun m => m ∈ Zb), 1 := by simp [Finset.sum_const, smul_eq_mul]
              _ ≤ ∑ m ∈ M'.filter (fun m => m ∉ Zb), (Ub'.filter (fun u1 => G.Adj u1 m)).card +
                  ∑ m ∈ M'.filter (fun m => m ∈ Zb), (Ub'.filter (fun u1 => G.Adj u1 m)).card := by
                refine add_le_add (Finset.sum_le_sum fun m hm => ?_) (Finset.sum_le_sum fun m hm => ?_)
                · rw [hM'_sub_Ub' m (mem_filter.mp hm).1]
                  have := hm_deg5_ub m (mem_filter.mp hm).1 (mem_filter.mp hm).2; omega
                · rw [hM'_sub_Ub' m (mem_filter.mp hm).1]
                  exact hM_hit m (filter_subset _ _ (mem_filter.mp hm).1)
              _ = ∑ m ∈ M', (Ub'.filter (fun u1 => G.Adj u1 m)).card := by
                rw [add_comm]; exact Finset.sum_filter_add_sum_filter_not M' (fun m => m ∈ Zb) _
          refine hex_u1_cover ?_
          by_contra hno; push Not at hno
          have hsum_ub : ∑ m ∈ M', (Ub'.filter (fun u1 => G.Adj u1 m)).card ≤ 4 := by
            have hcomm : ∑ m ∈ M', (Ub'.filter (fun u1 => G.Adj u1 m)).card = ∑ u1 ∈ Ub', (M'.filter (fun m => G.Adj u1 m)).card := by
              simp only [Finset.card_filter]; exact Finset.sum_comm
            rw [hcomm]
            calc ∑ u1 ∈ Ub', (M'.filter (fun m => G.Adj u1 m)).card ≤ ∑ _u1 ∈ Ub', 1 := Finset.sum_le_sum fun u1 hu1 => by have := hno u1 hu1; omega
              _ = 4 := by simp [hUb'4]
          omega
        · have hM'4 : M'.card = 4 := by omega
          by_cases hex_m1 : ∃ m1 ∈ M', (Ub'.filter (fun u1 => G.Adj u1 m1)).card = 1 ∨
              (m1 ∉ Zb ∧ (Ub'.filter (fun u1 => G.Adj u1 m1)).card = 2)
          · obtain ⟨m1, hm1M', hm1c⟩ := hex_m1
            have hm1M := (mem_filter.mp hm1M').1
            obtain ⟨u1, hu1⟩ := card_pos.mp (hM_hit m1 hm1M)
            have hu1U := (mem_filter.mp hu1).1; have hu1m1 := (mem_filter.mp hu1).2
            refine hret_3 u1 m1 hu1U hu1m1 hm1M hz0U fun m hm => ?_
            by_cases hmm1 : m = m1; exact Or.inl hmm1
            by_contra hno; push Not at hno
            have hsub : G.neighborFinset m1 ∩ C ⊆ Ub'.filter (fun u1 => G.Adj u1 m1) ∪ (M.erase m1).erase m := fun t ht => by
              have htC := (mem_inter.mp ht).2; have hmt := (G.mem_neighborFinset m1 t).mp (mem_inter.mp ht).1
              by_cases htU : t ∈ Ub
              · have htz : t ≠ z0 := fun h => (mem_filter.mp hm1M').2 (h ▸ hmt).symm
                exact mem_union_left _ (mem_filter.mpr ⟨mem_erase.mpr ⟨htz, htU⟩, hmt.symm⟩)
              · have htm : t ≠ m := fun h => hno.2.1 (h ▸ hmt)
                exact mem_union_right _ (mem_erase.mpr ⟨htm, mem_erase.mpr ⟨hmt.ne.symm, mem_sdiff.mpr ⟨htC, htU⟩⟩⟩)
            have h1 := (card_le_card hsub).trans (card_union_le _ _)
            have hm_in : m ∈ M.erase m1 := mem_erase.mpr ⟨hmm1, hm⟩
            rw [card_erase_of_mem hm_in, card_erase_of_mem hm1M, hM4] at h1
            rcases hm1c with h_1 | ⟨hm1Z, h_2⟩
            · have := hdeg4 m1 (hM_sub hm1M); omega
            · have := hdeg5 m1 (mem_sdiff.mpr ⟨hM_sub hm1M, fun h => by
                rcases mem_union.mp h with h1' | h2'; exact hm1Z h1'; exact (mem_sdiff.mp hm1M).2 h2'⟩); omega
          · push Not at hex_m1
            refine hex_u1_cover ?_
            by_contra hno; push Not at hno
            have hsum_ub : ∑ m ∈ M', (Ub'.filter (fun u1 => G.Adj u1 m)).card ≤ 8 := by
              have hcomm : ∑ m ∈ M', (Ub'.filter (fun u1 => G.Adj u1 m)).card = ∑ u1 ∈ Ub', (M'.filter (fun m => G.Adj u1 m)).card := by
                simp only [Finset.card_filter]; exact Finset.sum_comm
              rw [hcomm]
              calc ∑ u1 ∈ Ub', (M'.filter (fun m => G.Adj u1 m)).card ≤ ∑ _u1 ∈ Ub', 2 := Finset.sum_le_sum fun u1 hu1 => by have := hno u1 hu1; omega
                _ = 8 := by simp [hUb'4]
            have hZM'_le1 : (M'.filter (fun m => m ∈ Zb)).card ≤ 1 := by
              have hsub : insert z0 (M'.filter (fun m => m ∈ Zb)) ⊆ Zb := insert_subset hz0Z fun x hx => (mem_filter.mp hx).2
              have hz0n : z0 ∉ M'.filter (fun m => m ∈ Zb) := fun h => (mem_sdiff.mp (filter_subset _ _ (mem_filter.mp h).1)).2 hz0U
              have := card_le_card hsub; rw [card_insert_of_notMem hz0n] at this; omega
            have hnonZ : 3 ≤ (M'.filter (fun m => m ∉ Zb)).card := by
              have hpart := Finset.card_filter_add_card_filter_not (s := M') (fun m => m ∈ Zb); omega
            have hlb : 9 ≤ ∑ m ∈ M', (Ub'.filter (fun u1 => G.Adj u1 m)).card := by
              calc 9 = 3 * 3 := by norm_num
                _ ≤ (M'.filter (fun m => m ∉ Zb)).card * 3 := by omega
                _ = ∑ _m ∈ M'.filter (fun m => m ∉ Zb), 3 := by simp [Finset.sum_const, smul_eq_mul]
                _ ≤ ∑ m ∈ M'.filter (fun m => m ∉ Zb), (Ub'.filter (fun u1 => G.Adj u1 m)).card := Finset.sum_le_sum fun m hm => by
                  have hmM' := (mem_filter.mp hm).1; have hmZ := (mem_filter.mp hm).2
                  have h1 := hM_hit m (filter_subset _ _ hmM'); rw [← hM'_sub_Ub' m hmM'] at h1
                  have h2 := hm_deg5_ub m hmM' hmZ; rw [← hM'_sub_Ub' m hmM'] at h2
                  have h3 := (hex_m1 m hmM').1; have h4 := (hex_m1 m hmM').2 hmZ; omega
                _ ≤ ∑ m ∈ M', (Ub'.filter (fun u1 => G.Adj u1 m)).card := Finset.sum_le_sum_of_subset (filter_subset _ _)
            omega
  · have hz0M : z0 ∈ M := mem_sdiff.mpr ⟨hz0C, hz0U⟩
    let M' := M.erase z0
    have hM'3 : M'.card = M.card - 1 := card_erase_of_mem hz0M
    have hz0_U_ge1 : 1 ≤ (Ub.filter (fun u0 => G.Adj u0 z0)).card := hM_hit z0 hz0M
    obtain ⟨u0, hu0⟩ := card_pos.mp hz0_U_ge1
    have hu0U := (mem_filter.mp hu0).1; have hu0z0 := (mem_filter.mp hu0).2
    let R := M'.filter (fun m => ¬ G.Adj z0 m)
    by_cases hR1 : R.card ≤ 1
    · by_cases hR0 : R.card = 0
      · exact hret_u1u2 u0 u0 hu0U hu0U hu0z0 fun m hm => by
          by_cases hzm : G.Adj z0 m; exact Or.inl hzm
          exfalso; have hmem : m ∈ R := mem_filter.mpr ⟨hm, hzm⟩
          rw [card_eq_zero.mp hR0] at hmem; exact notMem_empty m hmem
      · obtain ⟨m1, hm1R⟩ := card_pos.mp (by omega : 0 < R.card)
        have hm1M := erase_subset _ _ (mem_filter.mp hm1R).1
        obtain ⟨u2, hu2⟩ := card_pos.mp (hM_hit m1 hm1M)
        exact hret_u1u2 u0 u2 hu0U (mem_filter.mp hu2).1 hu0z0 fun m hm => by
          by_cases hzm : G.Adj z0 m; exact Or.inl hzm
          have hmR : m ∈ R := mem_filter.mpr ⟨hm, hzm⟩
          have heq : m = m1 := by
            by_contra hne
            have h2 := card_le_card (insert_subset hmR (singleton_subset_iff.mpr hm1R))
            rw [card_insert_of_notMem (by simp [hne]), card_singleton] at h2; omega
          exact Or.inr (Or.inr (heq ▸ (mem_filter.mp hu2).2))
    · have hR_ge2 : 2 ≤ R.card := by omega
      have hR_le_M' : R.card ≤ M'.card := card_le_card (filter_subset _ _)
      have hz0_U_lb : 4 - (M'.card - R.card) ≤ (Ub.filter (fun u1 => G.Adj u1 z0)).card := by
        have hsub : G.neighborFinset z0 ∩ C ⊆ Ub.filter (fun u1 => G.Adj u1 z0) ∪ (M' \ R) := fun t ht => by
          have htC := (mem_inter.mp ht).2; have hzt := (G.mem_neighborFinset z0 t).mp (mem_inter.mp ht).1
          by_cases htU : t ∈ Ub; exact mem_union_left _ (mem_filter.mpr ⟨htU, hzt.symm⟩)
          exact mem_union_right _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hzt.ne.symm, mem_sdiff.mpr ⟨htC, htU⟩⟩, fun h => (mem_filter.mp h).2 hzt⟩)
        have h1 := (card_le_card hsub).trans (card_union_le _ _)
        have hRs : (M' \ R).card = M'.card - R.card := Finset.card_sdiff_of_subset (filter_subset _ _)
        rw [hRs] at h1
        have := hdeg4 z0 hz0C; omega
      have hm_U_ge : ∀ m ∈ R, m ∉ Zb → 5 - (M'.card - 1) ≤ (Ub.filter (fun u1 => G.Adj u1 m)).card := fun m hm hmZ => by
        have hmM' := (mem_filter.mp hm).1; have hmM := erase_subset _ _ hmM'
        have hnmz : ¬ G.Adj z0 m := (mem_filter.mp hm).2
        have hsub : G.neighborFinset m ∩ C ⊆ Ub.filter (fun u1 => G.Adj u1 m) ∪ M'.erase m := fun t ht => by
          have htC := (mem_inter.mp ht).2; have hmt := (G.mem_neighborFinset m t).mp (mem_inter.mp ht).1
          by_cases htU : t ∈ Ub; exact mem_union_left _ (mem_filter.mpr ⟨htU, hmt.symm⟩)
          exact mem_union_right _ (mem_erase.mpr ⟨hmt.ne.symm, mem_erase.mpr ⟨fun h => hnmz (h ▸ hmt).symm, mem_sdiff.mpr ⟨htC, htU⟩⟩⟩)
        have h1 := (card_le_card hsub).trans (card_union_le _ _)
        rw [card_erase_of_mem hmM'] at h1
        have := hdeg5 m (mem_sdiff.mpr ⟨hM_sub hmM, fun h => by
          rcases mem_union.mp h with h1' | h2'; exact hmZ h1'; exact (mem_sdiff.mp hmM).2 h2'⟩); omega
      have hRZ_le1 : (R.filter (fun m => m ∈ Zb)).card ≤ 1 := by
        have hsub : insert z0 (R.filter (fun m => m ∈ Zb)) ⊆ Zb := insert_subset hz0Z fun x hx => (mem_filter.mp hx).2
        have hz0n : z0 ∉ R.filter (fun m => m ∈ Zb) := fun h => (mem_erase.mp (mem_filter.mp (mem_filter.mp h).1).1).1 rfl
        have := card_le_card hsub; rw [card_insert_of_notMem hz0n] at this; omega
      have hR_nonZ : R.card - 1 ≤ (R.filter (fun m => m ∉ Zb)).card := by
        have hpart := Finset.card_filter_add_card_filter_not (s := R) (fun m => m ∈ Zb); omega
      by_cases hR2 : R.card = 2
      · obtain ⟨m1, hm1⟩ := card_pos.mp (by omega : 0 < (R.filter (fun m => m ∉ Zb)).card)
        have hm1R := (mem_filter.mp hm1).1; have hm1Z := (mem_filter.mp hm1).2
        have hm1_lb := hm_U_ge m1 hm1R hm1Z
        have hcomm_u1 : (Ub.filter (fun u1 => G.Adj u1 z0) ∩ Ub.filter (fun u1 => G.Adj u1 m1)).Nonempty := by
          have h1 := card_union_add_card_inter (Ub.filter (fun u1 => G.Adj u1 z0)) (Ub.filter (fun u1 => G.Adj u1 m1))
          have h2 := card_le_card (union_subset (filter_subset _ _) (filter_subset _ _) :
            Ub.filter (fun u1 => G.Adj u1 z0) ∪ Ub.filter (fun u1 => G.Adj u1 m1) ⊆ Ub)
          have hUb_def : Ub.card = 9 - M.card := by omega
          rw [hR2] at hz0_U_lb
          exact card_pos.mp (by omega)
        obtain ⟨u1, hu1⟩ := hcomm_u1
        have hu1U := (mem_filter.mp (mem_inter.mp hu1).1).1
        have hu1z0 := (mem_filter.mp (mem_inter.mp hu1).1).2
        have hu1m1 := (mem_filter.mp (mem_inter.mp hu1).2).2
        obtain ⟨m2, hm2_er⟩ := card_pos.mp (by rw [card_erase_of_mem hm1R, hR2]; norm_num : 0 < (R.erase m1).card)
        have hm2_ne := (mem_erase.mp hm2_er).1; have hm2R := (mem_erase.mp hm2_er).2
        obtain ⟨u2, hu2⟩ := card_pos.mp (hM_hit m2 (erase_subset _ _ (mem_filter.mp hm2R).1))
        refine hret_u1u2 u1 u2 hu1U (mem_filter.mp hu2).1 hu1z0 fun m hm => ?_
        by_cases hzm : G.Adj z0 m; exact Or.inl hzm
        have hmR : m ∈ R := mem_filter.mpr ⟨hm, hzm⟩
        by_cases hmm1 : m = m1; exact Or.inr (Or.inl (hmm1 ▸ hu1m1))
        have hmm2 : m = m2 := by
          by_contra hne
          have h3 := card_le_card (insert_subset hmR (insert_subset hm1R (singleton_subset_iff.mpr hm2R)))
          rw [card_insert_of_notMem (by simp [hmm1, hne]), card_insert_of_notMem (by simp [hm2_ne.symm]), card_singleton] at h3; omega
        exact Or.inr (Or.inr (hmm2 ▸ (mem_filter.mp hu2).2))
      · have hR3 : R.card = 3 := by omega
        have hM'3' : M'.card = 3 := by omega
        have hM4 : M.card = 4 := by omega
        have hUb5 : Ub.card = 5 := by omega
        obtain ⟨m1, hm1⟩ := card_pos.mp (by omega : 0 < (R.filter (fun m => m ∉ Zb)).card)
        have hm1R := (mem_filter.mp hm1).1; have hm1Z := (mem_filter.mp hm1).2
        let R' := (R.filter (fun m => m ∉ Zb)).erase m1
        obtain ⟨m2, hm2_er⟩ := card_pos.mp (by rw [card_erase_of_mem hm1]; omega : 0 < R'.card)
        have hm2_ne1 := (mem_erase.mp hm2_er).1; have hm2R := (mem_filter.mp (mem_erase.mp hm2_er).2).1
        have hm2Z := (mem_filter.mp (mem_erase.mp hm2_er).2).2
        obtain ⟨m3, hm3_er⟩ := card_pos.mp (by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hm2_ne1, hm2R⟩), card_erase_of_mem hm1R, hR3]; norm_num :
          0 < ((R.erase m1).erase m2).card)
        have hm3_ne2 := (mem_erase.mp hm3_er).1
        have hm3_ne1 := (mem_erase.mp (mem_erase.mp hm3_er).2).1
        have hm3R := (mem_erase.mp (mem_erase.mp hm3_er).2).2
        have hm3_2 : 2 ≤ (Ub.filter (fun u1 => G.Adj u1 m3)).card := by
          have hm3M' := (mem_filter.mp hm3R).1; have hm3M := erase_subset _ _ hm3M'
          have hnmz : ¬ G.Adj z0 m3 := (mem_filter.mp hm3R).2
          have hsub : G.neighborFinset m3 ∩ C ⊆ Ub.filter (fun u1 => G.Adj u1 m3) ∪ M'.erase m3 := fun t ht => by
            have htC := (mem_inter.mp ht).2; have hmt := (G.mem_neighborFinset m3 t).mp (mem_inter.mp ht).1
            by_cases htU : t ∈ Ub; exact mem_union_left _ (mem_filter.mpr ⟨htU, hmt.symm⟩)
            exact mem_union_right _ (mem_erase.mpr ⟨hmt.ne.symm, mem_erase.mpr ⟨fun h => hnmz (h ▸ hmt).symm, mem_sdiff.mpr ⟨htC, htU⟩⟩⟩)
          have h1 := (card_le_card hsub).trans (card_union_le _ _)
          rw [card_erase_of_mem hm3M', hM'3'] at h1; have := hdeg4 m3 (hM_sub hm3M); omega
        let A1 := Ub.filter (fun u1 => G.Adj u1 z0) ∩ Ub.filter (fun u1 => G.Adj u1 m1)
        let A2 := Ub.filter (fun u1 => G.Adj u1 z0) ∩ Ub.filter (fun u1 => G.Adj u1 m2)
        have hA1_2 : 2 ≤ A1.card := by
          have h1 := card_union_add_card_inter (Ub.filter (fun u1 => G.Adj u1 z0)) (Ub.filter (fun u1 => G.Adj u1 m1))
          have h2 := card_le_card (union_subset (filter_subset _ _) (filter_subset _ _) :
            Ub.filter (fun u1 => G.Adj u1 z0) ∪ Ub.filter (fun u1 => G.Adj u1 m1) ⊆ Ub)
          have h3 := hm_U_ge m1 hm1R hm1Z
          change 2 ≤ (Ub.filter (fun u1 => G.Adj u1 z0) ∩ Ub.filter (fun u1 => G.Adj u1 m1)).card; omega
        have hA2_2 : 2 ≤ A2.card := by
          have h1 := card_union_add_card_inter (Ub.filter (fun u1 => G.Adj u1 z0)) (Ub.filter (fun u1 => G.Adj u1 m2))
          have h2 := card_le_card (union_subset (filter_subset _ _) (filter_subset _ _) :
            Ub.filter (fun u1 => G.Adj u1 z0) ∪ Ub.filter (fun u1 => G.Adj u1 m2) ⊆ Ub)
          have h3 := hm_U_ge m2 hm2R hm2Z
          change 2 ≤ (Ub.filter (fun u1 => G.Adj u1 z0) ∩ Ub.filter (fun u1 => G.Adj u1 m2)).card; omega
        have hcover_m : ∀ (u1 u2 : V), u1 ∈ Ub → u2 ∈ Ub → G.Adj u1 z0 →
            (G.Adj u1 m1 ∨ G.Adj u2 m1) → (G.Adj u1 m2 ∨ G.Adj u2 m2) → (G.Adj u1 m3 ∨ G.Adj u2 m3) →
            ∃ Db ⊆ insert u C, u ∈ Db ∧ (Db ∩ Zb).Nonempty ∧ Db.card ≤ 4 ∧ IsConnectedSet G Db ∧
              ∀ v ∈ C, v ∈ Db ∨ ∃ d ∈ Db, G.Adj d v := fun u1 u2 hu1U hu2U hu1z0 h1 h2 h3 =>
          hret_u1u2 u1 u2 hu1U hu2U hu1z0 fun m hm => by
            by_cases hzm : G.Adj z0 m; exact Or.inl hzm
            have hmR : m ∈ R := mem_filter.mpr ⟨hm, hzm⟩
            by_cases hmm1 : m = m1; rcases h1 with h | h <;> [exact Or.inr (Or.inl (hmm1 ▸ h)); exact Or.inr (Or.inr (hmm1 ▸ h))]
            by_cases hmm2 : m = m2; rcases h2 with h | h <;> [exact Or.inr (Or.inl (hmm2 ▸ h)); exact Or.inr (Or.inr (hmm2 ▸ h))]
            have hmm3 : m = m3 := by
              by_contra hne
              have h4 := card_le_card (insert_subset hmR (insert_subset hm1R (insert_subset hm2R (singleton_subset_iff.mpr hm3R))))
              rw [card_insert_of_notMem (by simp [hmm1, hmm2, hne]), card_insert_of_notMem (by simp [hm2_ne1.symm, hm3_ne1.symm]),
                card_insert_of_notMem (by simp [hm3_ne2.symm]), card_singleton] at h4; omega
            rcases h3 with h | h <;> [exact Or.inr (Or.inl (hmm3 ▸ h)); exact Or.inr (Or.inr (hmm3 ▸ h))]
        by_cases hA12 : (A1 ∩ A2).Nonempty
        · obtain ⟨u1, hu1⟩ := hA12
          have hu1A1 := (mem_inter.mp hu1).1; have hu1A2 := (mem_inter.mp hu1).2
          obtain ⟨u2, hu2⟩ := card_pos.mp (hM_hit m3 (erase_subset _ _ (mem_filter.mp hm3R).1))
          exact hcover_m u1 u2 (mem_filter.mp (mem_inter.mp hu1A1).1).1 (mem_filter.mp hu2).1
            (mem_filter.mp (mem_inter.mp hu1A1).1).2
            (Or.inl (mem_filter.mp (mem_inter.mp hu1A1).2).2)
            (Or.inl (mem_filter.mp (mem_inter.mp hu1A2).2).2)
            (Or.inr (mem_filter.mp hu2).2)
        · have hA12_eq0 : (A1 ∩ A2).card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hA12)
          have hA12_4 : 4 ≤ (A1 ∪ A2).card := by
            have := card_union_add_card_inter A1 A2; omega
          have hcomm3 : ((A1 ∪ A2) ∩ Ub.filter (fun u1 => G.Adj u1 m3)).Nonempty := by
            have h1 := card_union_add_card_inter (A1 ∪ A2) (Ub.filter (fun u1 => G.Adj u1 m3))
            have h2 := card_le_card (union_subset (union_subset (inter_subset_left.trans (filter_subset _ _))
              (inter_subset_left.trans (filter_subset _ _))) (filter_subset _ _) :
              (A1 ∪ A2) ∪ Ub.filter (fun u1 => G.Adj u1 m3) ⊆ Ub)
            exact card_pos.mp (by omega)
          obtain ⟨u1, hu1⟩ := hcomm3
          have hu1_12 := (mem_inter.mp hu1).1; have hu1m3 := (mem_filter.mp (mem_inter.mp hu1).2).2
          rcases mem_union.mp hu1_12 with hu1A1 | hu1A2
          · obtain ⟨u2, hu2⟩ := card_pos.mp (hM_hit m2 (erase_subset _ _ (mem_filter.mp hm2R).1))
            exact hcover_m u1 u2 (mem_filter.mp (mem_inter.mp hu1A1).1).1 (mem_filter.mp hu2).1
              (mem_filter.mp (mem_inter.mp hu1A1).1).2
              (Or.inl (mem_filter.mp (mem_inter.mp hu1A1).2).2)
              (Or.inr (mem_filter.mp hu2).2) (Or.inl hu1m3)
          · obtain ⟨u2, hu2⟩ := card_pos.mp (hM_hit m1 (erase_subset _ _ (mem_filter.mp hm1R).1))
            exact hcover_m u1 u2 (mem_filter.mp (mem_inter.mp hu1A2).1).1 (mem_filter.mp hu2).1
              (mem_filter.mp (mem_inter.mp hu1A2).1).2
              (Or.inr (mem_filter.mp hu2).2)
              (Or.inl (mem_filter.mp (mem_inter.mp hu1A2).2).2) (Or.inl hu1m3)

/-- **Helper 4**: 8-cycle `C` with `Zb.Nonempty`, `4 ≤ Ub.card`, `5 ≤ deg + [Zb] + [Ub]`
    gives `PathVec G 7` from `zb ∈ Zb` to `ub ∈ Ub` (`zb ≠ ub`). -/
lemma eight_cycs_zu_of_ub_ge4_s5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C Zb Ub : Finset V) (hC8 : C.card = 8)
    (hZb_sub : Zb ⊆ C) (hUb_sub : Ub ⊆ C)
    (hZb_ne : Zb.Nonempty) (hUb_ge4 : 4 ≤ Ub.card)
    (hdegC : ∀ v ∈ C, 5 ≤ (G.neighborFinset v ∩ C).card + (if v ∈ Zb then 1 else 0) + (if v ∈ Ub then 1 else 0))
    (Cyc : CycleVec (G.induce (C : Set V)) 8) :
    ∃ (zb ub : V) (P : PathVec G 7),
      zb ∈ Zb ∧ ub ∈ Ub ∧ zb ≠ ub ∧ P.f 0 = zb ∧ P.f (Fin.last 7) = ub ∧ ∀ i, P.f i ∈ C := by
  classical
  let H := G.induce (C : Set V)
  have hcardC : Fintype.card (C : Set V) = 8 := (Fintype.card_coe C).trans hC8
  have hdegH : ∀ v : (C : Set V), H.degree v = (G.neighborFinset v.1 ∩ C).card := induce_deg_eq_inter_h5 G C
  have hpath_of_cyc : ∀ (z1 u1 : V) (hz1 : z1 ∈ Zb) (hu1 : u1 ∈ Ub) (hne : z1 ≠ u1)
      (P : PathVec H 7), (P.f 0).1 = z1 → (P.f (Fin.last 7)).1 = u1 →
      ∃ (zb ub : V) (Q : PathVec G 7),
        zb ∈ Zb ∧ ub ∈ Ub ∧ zb ≠ ub ∧ Q.f 0 = zb ∧ Q.f (Fin.last 7) = ub ∧ ∀ i, Q.f i ∈ C :=
    fun z1 u1 hz1 hu1 hne P hP0 hP7 =>
      ⟨z1, u1, ⟨fun i => (P.f i).1, fun a b hab => P.inj (Subtype.ext hab), fun i => P.adj i⟩,
        hz1, hu1, hne, hP0, hP7, fun i => (P.f i).2⟩
  obtain ⟨z0, hz0Z⟩ := hZb_ne
  have hz0C := hZb_sub hz0Z
  have hran : (⟨z0, hz0C⟩ : (C : Set V)) ∈ Set.range Cyc.f := by
    have himg : (Finset.univ.image Cyc.f).card = 8 := by rw [card_image_of_injective _ Cyc.inj, card_univ, Fintype.card_fin]
    have heq : Finset.univ.image Cyc.f = Finset.univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, hcardC, himg])
    obtain ⟨i, _, hi⟩ := mem_image.mp (heq ▸ mem_univ (⟨z0, hz0C⟩ : (C : Set V))); exact ⟨i, hi⟩
  obtain ⟨i0, hi0⟩ := hran
  let R := Cyc.rotate i0
  have hR0 : (R.f 0).1 = z0 := by
    have h0 : R.f 0 = Cyc.f i0 := congrArg Cyc.f (Fin.ext (by simp [Nat.mod_eq_of_lt i0.isLt]))
    rw [h0, hi0]
  let P0 : PathVec H 7 := {
    f := fun i => R.f ⟨i.1, by omega⟩
    inj := fun a b hab => Fin.ext (by have := congrArg Fin.val (R.inj hab); dsimp at this; exact this)
    adj := fun t => by
      have hadj := R.adj ⟨t.1, by omega⟩
      have hmod : (⟨(t.1 + 1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = ⟨t.succ.1, by simp; omega⟩ :=
        Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : t.1 + 1 < 8)])
      rwa [hmod] at hadj
  }
  by_cases h1U : (R.f 1).1 ∈ Ub
  · have h01 : z0 ≠ (R.f 1).1 := fun h => by
      have := congrArg Fin.val (R.inj (Subtype.ext (hR0.trans h))); simp at this
    refine hpath_of_cyc z0 (R.f 1).1 hz0Z h1U h01
      ⟨fun i => R.f ⟨(8 - i.1) % 8, Nat.mod_lt _ (by omega)⟩,
        fun a b hab => Fin.ext (by have := congrArg Fin.val (R.inj hab); dsimp at this; omega),
        fun t => by
          have ha := R.adj ⟨(8 - t.succ.1) % 8, Nat.mod_lt _ (by omega)⟩
          have hm : (⟨((⟨(8 - t.succ.1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8).1 + 1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) =
              ⟨(8 - t.1) % 8, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp; omega)
          rw [hm] at ha; exact ha.symm⟩
      (by dsimp; convert hR0 using 2) rfl
  · by_cases h7U : (R.f 7).1 ∈ Ub
    · have h07 : z0 ≠ (R.f 7).1 := fun h => by
        have := congrArg Fin.val (R.inj (Subtype.ext (hR0.trans h))); simp at this
      exact hpath_of_cyc z0 (R.f 7).1 hz0Z h7U h07 P0 (by simp [P0, hR0]) (by simp [P0])
    · let U' := (Finset.Icc (2 : ℕ) 6).filter (fun k => ∃ hk : k < 8, (R.f ⟨k, hk⟩).1 ∈ Ub)
      have hU'_ge3 : 3 ≤ U'.card := by
        have hsub : Ub.erase z0 ⊆ U'.image (fun k => if hk : k < 8 then (R.f ⟨k, hk⟩).1 else z0) := fun w hw => by
          have hwne := (mem_erase.mp hw).1; have hwU := (mem_erase.mp hw).2; have hwC := hUb_sub hwU
          have hran_w : (⟨w, hwC⟩ : (C : Set V)) ∈ Set.range R.f := by
            have himg : (Finset.univ.image R.f).card = 8 := by rw [card_image_of_injective _ R.inj, card_univ, Fintype.card_fin]
            have heq : Finset.univ.image R.f = Finset.univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, hcardC, himg])
            obtain ⟨j, _, hj⟩ := mem_image.mp (heq ▸ mem_univ (⟨w, hwC⟩ : (C : Set V))); exact ⟨j, hj⟩
          obtain ⟨j, hj⟩ := hran_w
          have hj0 : j.1 ≠ 0 := fun h => by
            have hjeq : j = 0 := Fin.ext h
            subst hjeq; exact hwne (by rw [← hR0]; exact (congrArg (fun x => x.1) hj).symm)
          have hj1 : j.1 ≠ 1 := fun h => by
            have hjeq : j = 1 := Fin.ext h
            subst hjeq; exact h1U (by rw [congrArg (fun x => x.1) hj]; exact hwU)
          have hj7 : j.1 ≠ 7 := fun h => by
            have hjeq : j = 7 := Fin.ext h
            subst hjeq; exact h7U (by rw [congrArg (fun x => x.1) hj]; exact hwU)
          refine mem_image.mpr ⟨j.1, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, j.2, by rw [hj]; exact hwU⟩, ?_⟩
          rw [dif_pos j.2, hj]
        have h1 := (card_le_card hsub).trans card_image_le
        have h2 : Ub.card - 1 ≤ (Ub.erase z0).card := by
          by_cases h : z0 ∈ Ub; rw [card_erase_of_mem h]; rw [erase_eq_of_notMem h]; omega
        omega
      have hflip_hit : ∀ (P : PathVec H 7), (P.f 0).1 ∈ Zb →
          ∀ (S : Finset ℕ), S ⊆ Finset.Icc (1 : ℕ) 5 →
          (∀ j ∈ S, ∀ hj : j + 1 < 8, (P.f ⟨j + 1, hj⟩).1 = (R.f ⟨j + 1, hj⟩).1) →
          (∀ j ∈ S, ∃ hj : j < 8, H.Adj (P.f ⟨j, by omega⟩) (P.f (Fin.last 7))) →
          (S.image (fun j => j + 1) ∩ U').Nonempty →
          ∃ (zb ub : V) (Q : PathVec G 7),
            zb ∈ Zb ∧ ub ∈ Ub ∧ zb ≠ ub ∧ Q.f 0 = zb ∧ Q.f (Fin.last 7) = ub ∧ ∀ i, Q.f i ∈ C :=
        fun P hP0 S hSI hPj hSadj ⟨k, hk⟩ => by
          have hkS1 := (mem_inter.mp hk).1; have hkU' := (mem_inter.mp hk).2
          obtain ⟨j, hjS, hjk⟩ := mem_image.mp hkS1
          have hjIcc := hSI hjS; have hj1 := (mem_Icc.mp hjIcc).1; have hj5 := (mem_Icc.mp hjIcc).2
          have hj_adj := (hSadj j hjS).choose_spec
          obtain ⟨Q, hQ0, hQ7, _⟩ := pathVec_flip_right_s5 P ⟨j, by omega⟩ hj_adj
          have hk_lt : k < 8 := by omega
          have hkU : (R.f ⟨k, hk_lt⟩).1 ∈ Ub := (mem_filter.mp hkU').2.choose_spec
          have hQ7' : (Q.f (Fin.last 7)).1 = (R.f ⟨k, hk_lt⟩).1 := by
            rw [hQ7]
            have hsuc : (⟨j, by omega⟩ : Fin 7).succ = ⟨j + 1, by omega⟩ := Fin.ext (by simp)
            rw [hsuc]; exact (hPj j hjS (by omega)).trans (congrArg (fun x => x.1) (congrArg R.f (Fin.ext (by omega))))
          have hne : (Q.f 0).1 ≠ (Q.f (Fin.last 7)).1 := fun h => by
            have := congrArg Fin.val (Q.inj (Subtype.ext h)); simp [Fin.last] at this
          exact hpath_of_cyc (Q.f 0).1 (Q.f (Fin.last 7)).1 (hQ0 ▸ hP0) (hQ7' ▸ hkU) hne Q rfl rfl
      by_cases h7Z : (R.f 7).1 ∈ Zb
      · by_cases h6U : (R.f 6).1 ∈ Ub
        · have h76 : (R.f 7).1 ≠ (R.f 6).1 := fun h => by
            have := congrArg Fin.val (R.inj (Subtype.ext h)); simp at this
          exact hpath_of_cyc (R.f 7).1 (R.f 6).1 h7Z h6U h76
            ⟨fun i => R.f ⟨(7 + i.1) % 8, Nat.mod_lt _ (by omega)⟩,
              fun a b hab => Fin.ext (by have := congrArg Fin.val (R.inj hab); dsimp at this; omega),
              fun t => by
                have ha := R.adj ⟨(7 + t.1) % 8, Nat.mod_lt _ (by omega)⟩
                have hm : (⟨((⟨(7 + t.1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8).1 + 1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) =
                    ⟨(7 + t.succ.1) % 8, Nat.mod_lt _ (by omega)⟩ :=
                  Fin.ext (by dsimp; omega)
                rwa [hm] at ha⟩
            rfl rfl
        · have hU'5 : U' ⊆ Finset.Icc (2 : ℕ) 5 := fun k hk => by
            have hk1 := (mem_Icc.mp (mem_filter.mp hk).1).1; have hk2 := (mem_Icc.mp (mem_filter.mp hk).1).2
            have hne6 : k ≠ 6 := fun h => h6U (by
              have h' := (mem_filter.mp hk).2.choose_spec
              rwa [show (⟨k, (mem_filter.mp hk).2.choose⟩ : Fin 8) = 6 from Fin.ext (by simp [h])] at h')
            exact mem_Icc.mpr ⟨hk1, by omega⟩
          have hdeg7 : 4 ≤ H.degree (R.f 7) := by
            rw [hdegH]; have := hdegC (R.f 7).1 (R.f 7).2; simp only [h7Z, h7U, ↓reduceIte] at this; omega
          let S7 := (Finset.Icc (1 : ℕ) 5).filter (fun j => ∃ hj : j < 8, H.Adj (R.f 7) (R.f ⟨j, hj⟩))
          have hS7_ge2 : 2 ≤ S7.card := by
            have hsub : H.neighborFinset (R.f 7) ⊆ insert (R.f 0) (insert (R.f 6) (S7.image (fun j => if hj : j < 8 then R.f ⟨j, hj⟩ else R.f 0))) := fun w hw => by
              have hadj := (H.mem_neighborFinset (R.f 7) w).mp hw
              have himg : (Finset.univ.image R.f).card = 8 := by rw [card_image_of_injective _ R.inj, card_univ, Fintype.card_fin]
              have heq : Finset.univ.image R.f = Finset.univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, hcardC, himg])
              obtain ⟨j, _, hj⟩ := mem_image.mp (heq ▸ mem_univ w)
              by_cases hj0 : j.1 = 0; rw [← hj, (Fin.ext hj0 : j = 0)]; exact mem_insert_self _ _
              by_cases hj6 : j.1 = 6; rw [← hj, (Fin.ext hj6 : j = 6)]; exact mem_insert_of_mem (mem_insert_self _ _)
              have hj7 : j.1 ≠ 7 := fun h => hadj.ne (by rw [← hj, (Fin.ext h : j = 7)])
              refine mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨j.1, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, j.2, by rw [hj]; exact hadj⟩, ?_⟩))
              rw [dif_pos j.2, hj]
            have h1 := (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ card_image_le))))
            rw [H.card_neighborFinset_eq_degree] at h1; omega
          by_cases hhit7 : ((S7.filter (fun j => j ≤ 4)).image (fun j => j + 1) ∩ U').Nonempty
          · exact hflip_hit P0 (by simp [P0, hR0, hz0Z]) (S7.filter (fun j => j ≤ 4))
              (fun j hj => mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp (mem_filter.mp hj).1).1).1, by have := (mem_filter.mp hj).2; omega⟩)
              (fun j _ hj => by simp [P0])
              (fun j hj => ⟨by have := (mem_filter.mp hj).2; omega, ((mem_filter.mp (mem_filter.mp hj).1).2.choose_spec).symm⟩) hhit7
          · have h5_S7 : 5 ∈ S7 := by
              by_contra h5n
              have hsub : S7 ⊆ S7.filter (fun j => j ≤ 4) := fun j hj =>
                mem_filter.mpr ⟨hj, by
                  have hle := (mem_Icc.mp (mem_filter.mp hj).1).2
                  exact Nat.lt_succ_iff.mp (lt_of_le_of_ne hle (fun h => by subst h; exact h5n hj))⟩
              have hge2 : 2 ≤ (S7.filter (fun j => j ≤ 4)).card := hS7_ge2.trans (card_le_card hsub)
              have h1 := card_union_add_card_inter ((S7.filter (fun j => j ≤ 4)).image (fun j => j + 1)) U'
              have h2 := card_le_card (union_subset (fun x hx => by
                obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
                exact mem_Icc.mpr ⟨by have := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hj).1).1).1; omega, by have := (mem_filter.mp hj).2; omega⟩) hU'5 :
                (S7.filter (fun j => j ≤ 4)).image (fun j => j + 1) ∪ U' ⊆ Finset.Icc (2 : ℕ) 5)
              have hIcc : (Finset.Icc (2 : ℕ) 5).card = 4 := by decide
              rw [card_image_of_injective _ (fun a b h => by omega), not_nonempty_iff_eq_empty.mp hhit7, card_empty] at h1
              omega
            have h57 : H.Adj (R.f 5) (R.f 7) := ((mem_filter.mp h5_S7).2.choose_spec).symm
            let Q5 : PathVec H 7 := {
              f := fun i => if i.1 ≤ 5 then R.f ⟨i.1, by omega⟩ else if i.1 = 6 then R.f 7 else R.f 6
              inj := fun a b hab => Fin.ext (by
                dsimp at hab
                by_cases ha5 : a.1 ≤ 5 <;> by_cases hb5 : b.1 ≤ 5
                · rw [if_pos ha5, if_pos hb5] at hab
                  exact congrArg Fin.val (R.inj hab)
                · by_cases hb6 : b.1 = 6
                  · rw [if_pos ha5, if_neg hb5, if_pos hb6] at hab
                    have := congrArg Fin.val (R.inj hab); dsimp at this; omega
                  · rw [if_pos ha5, if_neg hb5, if_neg hb6] at hab
                    have := congrArg Fin.val (R.inj hab); dsimp at this; omega
                · by_cases ha6 : a.1 = 6
                  · rw [if_neg ha5, if_pos ha6, if_pos hb5] at hab
                    have := congrArg Fin.val (R.inj hab); dsimp at this; omega
                  · rw [if_neg ha5, if_neg ha6, if_pos hb5] at hab
                    have := congrArg Fin.val (R.inj hab); dsimp at this; omega
                · by_cases ha6 : a.1 = 6 <;> by_cases hb6 : b.1 = 6
                  · omega
                  · rw [if_neg ha5, if_pos ha6, if_neg hb5, if_neg hb6] at hab
                    have := congrArg Fin.val (R.inj hab); dsimp at this; omega
                  · rw [if_neg ha5, if_neg ha6, if_neg hb5, if_pos hb6] at hab
                    have := congrArg Fin.val (R.inj hab); dsimp at this; omega
                  · omega)
              adj := fun t => by
                dsimp
                by_cases ht4 : t.1 ≤ 4
                · simp only [show t.1 ≤ 5 by omega, show t.1 + 1 ≤ 5 by omega, ↓reduceIte]
                  have ha := R.adj ⟨t.1, by omega⟩
                  have hm : (⟨(t.1 + 1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = ⟨t.1 + 1, by omega⟩ :=
                    Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : t.1 + 1 < 8)])
                  rwa [hm] at ha
                · by_cases ht5 : t.1 = 5
                  · simp only [show t.1 ≤ 5 by omega, show t.1 + 1 = 6 by omega, ↓reduceIte]
                    have hL : R.f ⟨t.1, by omega⟩ = R.f 5 := congrArg R.f (Fin.ext ht5)
                    rw [hL]; exact h57
                  · have ht6 : t.1 = 6 := by omega
                    simp only [ht6, ↓reduceIte]
                    have ha := R.adj 6
                    have hm : (⟨((6 : Fin 8).1 + 1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = 7 := Fin.ext (by norm_num)
                    rw [hm] at ha; exact ha.symm
            }
            have hQ5_0 : (Q5.f 0).1 = z0 := hR0
            have hQ5_j : ∀ j ∈ Finset.Icc (1 : ℕ) 4, ∀ hj : j + 1 < 8, (Q5.f ⟨j + 1, hj⟩).1 = (R.f ⟨j + 1, hj⟩).1 := fun j hj hj8 => by
              have hj4 := (mem_Icc.mp hj).2; dsimp [Q5]; rw [if_pos (by omega)]
            by_cases h6Z : (R.f 6).1 ∈ Zb
            · by_cases h5U : (R.f 5).1 ∈ Ub
              · have h65 : (R.f 6).1 ≠ (R.f 5).1 := fun h => by have := congrArg Fin.val (R.inj (Subtype.ext h)); simp at this
                refine hpath_of_cyc (R.f 6).1 (R.f 5).1 h6Z h5U h65
                  ⟨fun i => R.f ⟨(6 + i.1) % 8, Nat.mod_lt _ (by omega)⟩,
                    fun a b hab => Fin.ext (by have := congrArg Fin.val (R.inj hab); dsimp at this; omega),
                    fun t => by
                      have ha := R.adj ⟨(6 + t.1) % 8, Nat.mod_lt _ (by omega)⟩
                      have hm : (⟨((⟨(6 + t.1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8).1 + 1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) =
                          ⟨(6 + t.succ.1) % 8, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp; omega)
                      rwa [hm] at ha⟩
                  rfl rfl
              · have hU'4 : U' ⊆ Finset.Icc (2 : ℕ) 4 := fun k hk => by
                  have hk1 := (mem_Icc.mp (mem_filter.mp hk).1).1; have hk5 := (mem_Icc.mp (hU'5 hk)).2
                  have hne5 : k ≠ 5 := fun h => h5U (by
                    have h' := (mem_filter.mp hk).2.choose_spec
                    rwa [show (⟨k, (mem_filter.mp hk).2.choose⟩ : Fin 8) = 5 from Fin.ext (by simp [h])] at h')
                  exact mem_Icc.mpr ⟨hk1, by omega⟩
                have hU'3 : U' = Finset.Icc (2 : ℕ) 4 := by
                  have hIcc : (Finset.Icc (2 : ℕ) 4).card = 3 := by decide
                  exact eq_of_subset_of_card_le hU'4 (by omega)
                have hdeg6 : 4 ≤ H.degree (R.f 6) := by
                  rw [hdegH]; have := hdegC (R.f 6).1 (R.f 6).2; simp only [h6Z, h6U, ↓reduceIte] at this; omega
                let S6 := (Finset.Icc (0 : ℕ) 4).filter (fun j => ∃ hj : j < 8, H.Adj (R.f 6) (R.f ⟨j, hj⟩))
                have hS6_ge2 : 2 ≤ S6.card := by
                  have hsub : H.neighborFinset (R.f 6) ⊆ insert (R.f 5) (insert (R.f 7) (S6.image (fun j => if hj : j < 8 then R.f ⟨j, hj⟩ else R.f 0))) := fun w hw => by
                    have hadj := (H.mem_neighborFinset (R.f 6) w).mp hw
                    have himg : (Finset.univ.image R.f).card = 8 := by rw [card_image_of_injective _ R.inj, card_univ, Fintype.card_fin]
                    have heq : Finset.univ.image R.f = Finset.univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, hcardC, himg])
                    obtain ⟨j, _, hj⟩ := mem_image.mp (heq ▸ mem_univ w)
                    by_cases hj5 : j.1 = 5; rw [← hj, (Fin.ext hj5 : j = 5)]; exact mem_insert_self _ _
                    by_cases hj7 : j.1 = 7; rw [← hj, (Fin.ext hj7 : j = 7)]; exact mem_insert_of_mem (mem_insert_self _ _)
                    have hj6 : j.1 ≠ 6 := fun h => hadj.ne (by rw [← hj, (Fin.ext h : j = 6)])
                    refine mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨j.1, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, j.2, by rw [hj]; exact hadj⟩, ?_⟩))
                    rw [dif_pos j.2, hj]
                  have h1 := (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ card_image_le))))
                  rw [H.card_neighborFinset_eq_degree] at h1; omega
                by_cases hex123 : ∃ j ∈ Finset.Icc (1 : ℕ) 3, j ∈ S6
                · obtain ⟨j, hjI, hjS⟩ := hex123
                  have hj1 := (mem_Icc.mp hjI).1; have hj3 := (mem_Icc.mp hjI).2
                  have hkU' : j + 1 ∈ U' := by rw [hU'3]; exact mem_Icc.mpr ⟨by omega, by omega⟩
                  have hj_adj : H.Adj (Q5.f ⟨j, by omega⟩) (Q5.f (Fin.last 7)) := by
                    have h1 : H.Adj (R.f ⟨j, by omega⟩) (R.f 6) := ((mem_filter.mp hjS).2.choose_spec).symm
                    have hq1 : Q5.f ⟨j, by omega⟩ = R.f ⟨j, by omega⟩ := by dsimp [Q5]; rw [if_pos (by omega)]
                    have hq7 : Q5.f (Fin.last 7) = R.f 6 := rfl
                    rw [hq1, hq7]; exact h1
                  obtain ⟨Q, hQ0, hQ7, _⟩ := pathVec_flip_right_s5 Q5 ⟨j, by omega⟩ hj_adj
                  have hQ0' : (Q.f 0).1 = z0 := hQ0 ▸ hQ5_0
                  have hkU : (R.f ⟨j + 1, by omega⟩).1 ∈ Ub := (mem_filter.mp hkU').2.choose_spec
                  have hQ7' : (Q.f (Fin.last 7)).1 = (R.f ⟨j + 1, by omega⟩).1 := by
                    rw [hQ7]
                    have hq1 : Q5.f (⟨j, by omega⟩ : Fin 7).succ = R.f ⟨j + 1, by omega⟩ := by
                      dsimp [Q5]; split_ifs <;> first | rfl | omega
                    rw [hq1]
                  have hne : z0 ≠ (R.f ⟨j + 1, by omega⟩).1 := fun h => by
                    have := congrArg Fin.val (R.inj (Subtype.ext (hR0.trans h))); dsimp at this; omega
                  exact hpath_of_cyc z0 (R.f ⟨j + 1, by omega⟩).1 hz0Z hkU hne Q hQ0' hQ7'
                · push Not at hex123
                  have hS6_sub : S6 ⊆ {0, 4} := fun j hj => by
                    have hj0 := (mem_Icc.mp (mem_filter.mp hj).1).1; have hj4 := (mem_Icc.mp (mem_filter.mp hj).1).2
                    by_cases hj_0 : j = 0; simp [hj_0]
                    by_cases hj_4 : j = 4; simp [hj_4]
                    exact absurd hj (hex123 j (mem_Icc.mpr ⟨by omega, by omega⟩))
                  have hS6_eq : S6 = {0, 4} := eq_of_subset_of_card_le hS6_sub (by rw [card_insert_of_notMem (by decide), card_singleton]; exact hS6_ge2)
                  have h60 : H.Adj (R.f 6) (R.f 0) := (mem_filter.mp (hS6_eq ▸ mem_insert_self 0 {4})).2.choose_spec
                  have h4U : (R.f 4).1 ∈ Ub := by
                    have hmem : 4 ∈ U' := by rw [hU'3]; decide
                    exact (mem_filter.mp hmem).2.choose_spec
                  have h74 : (R.f 7).1 ≠ (R.f 4).1 := fun h => by have := congrArg Fin.val (R.inj (Subtype.ext h)); simp at this
                  refine hpath_of_cyc (R.f 7).1 (R.f 4).1 h7Z h4U h74
                    ⟨fun i => if i.1 = 0 then R.f 7 else if i.1 = 1 then R.f 5 else if i.1 = 2 then R.f 6 else R.f ⟨i.1 - 3, by omega⟩,
                      fun a b hab => Fin.ext (by
                        dsimp at hab
                        by_cases ha0 : a.1 = 0 <;> by_cases hb0 : b.1 = 0
                        · omega
                        · rw [if_pos ha0, if_neg hb0] at hab; split_ifs at hab <;> have := congrArg Fin.val (R.inj hab) <;> dsimp at this <;> omega
                        · rw [if_neg ha0, if_pos hb0] at hab; split_ifs at hab <;> have := congrArg Fin.val (R.inj hab) <;> dsimp at this <;> omega
                        · rw [if_neg ha0, if_neg hb0] at hab
                          by_cases ha1 : a.1 = 1 <;> by_cases hb1 : b.1 = 1
                          · omega
                          · rw [if_pos ha1, if_neg hb1] at hab; split_ifs at hab <;> have := congrArg Fin.val (R.inj hab) <;> dsimp at this <;> omega
                          · rw [if_neg ha1, if_pos hb1] at hab; split_ifs at hab <;> have := congrArg Fin.val (R.inj hab) <;> dsimp at this <;> omega
                          · rw [if_neg ha1, if_neg hb1] at hab
                            by_cases ha2 : a.1 = 2 <;> by_cases hb2 : b.1 = 2
                            · omega
                            · rw [if_pos ha2, if_neg hb2] at hab; have := congrArg Fin.val (R.inj hab); dsimp at this; omega
                            · rw [if_neg ha2, if_pos hb2] at hab; have := congrArg Fin.val (R.inj hab); dsimp at this; omega
                            · rw [if_neg ha2, if_neg hb2] at hab; have := congrArg Fin.val (R.inj hab); dsimp at this; omega),
                      fun t => by
                        dsimp
                        by_cases ht0 : t.1 = 0
                        · simp only [ht0, ↓reduceIte]; exact h57.symm
                        · by_cases ht1 : t.1 = 1
                          · simp only [ht0, ht1, ↓reduceIte]
                            have ha := R.adj 5
                            have hm : (⟨((5 : Fin 8).1 + 1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = 6 := Fin.ext (by norm_num)
                            rw [hm] at ha; exact ha
                          · by_cases ht2 : t.1 = 2
                            · simp only [ht0, ht1, ht2, ↓reduceIte]
                              have hR : R.f ⟨2 + 1 - 3, by omega⟩ = R.f 0 := congrArg R.f (Fin.ext (by norm_num))
                              rw [hR]; exact h60
                            · simp only [ht0, ht1, ht2, ↓reduceIte,
                                show ¬ (t.1 + 1 = 0) by omega, show ¬ (t.1 + 1 = 1) by omega, show ¬ (t.1 + 1 = 2) by omega]
                              have ha := R.adj ⟨t.1 - 3, by omega⟩
                              have hm : (⟨((⟨t.1 - 3, by omega⟩ : Fin 8).1 + 1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = ⟨t.1 + 1 - 3, by omega⟩ :=
                                Fin.ext (by dsimp; omega)
                              rwa [hm] at ha⟩
                    rfl rfl
            · have hdeg6 : 5 ≤ H.degree (R.f 6) := by
                rw [hdegH]; have := hdegC (R.f 6).1 (R.f 6).2; simp only [h6Z, h6U, ↓reduceIte] at this; omega
              let S6 := (Finset.Icc (1 : ℕ) 4).filter (fun j => ∃ hj : j < 8, H.Adj (R.f 6) (R.f ⟨j, hj⟩))
              have hS6_ge2 : 2 ≤ S6.card := by
                have hsub : H.neighborFinset (R.f 6) ⊆ insert (R.f 0) (insert (R.f 5) (insert (R.f 7) (S6.image (fun j => if hj : j < 8 then R.f ⟨j, hj⟩ else R.f 0)))) := fun w hw => by
                  have hadj := (H.mem_neighborFinset (R.f 6) w).mp hw
                  have himg : (Finset.univ.image R.f).card = 8 := by rw [card_image_of_injective _ R.inj, card_univ, Fintype.card_fin]
                  have heq : Finset.univ.image R.f = Finset.univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, hcardC, himg])
                  obtain ⟨j, _, hj⟩ := mem_image.mp (heq ▸ mem_univ w)
                  by_cases hj0 : j.1 = 0; rw [← hj, (Fin.ext hj0 : j = 0)]; exact mem_insert_self _ _
                  by_cases hj5 : j.1 = 5; rw [← hj, (Fin.ext hj5 : j = 5)]; exact mem_insert_of_mem (mem_insert_self _ _)
                  by_cases hj7 : j.1 = 7; rw [← hj, (Fin.ext hj7 : j = 7)]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
                  have hj6 : j.1 ≠ 6 := fun h => hadj.ne (by rw [← hj, (Fin.ext h : j = 6)])
                  refine mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨j.1, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, j.2, by rw [hj]; exact hadj⟩, ?_⟩)))
                  rw [dif_pos j.2, hj]
                have h1 := (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ card_image_le))))))
                rw [H.card_neighborFinset_eq_degree] at h1; omega
              have hcomm6 : (S6.image (fun j => j + 1) ∩ U').Nonempty := by
                have h1 := card_union_add_card_inter (S6.image (fun j => j + 1)) U'
                have h2 := card_le_card (union_subset (fun x hx => by
                  obtain ⟨j, hj, rfl⟩ := mem_image.mp hx; exact mem_Icc.mpr ⟨by have := (mem_Icc.mp (mem_filter.mp hj).1).1; omega, by have := (mem_Icc.mp (mem_filter.mp hj).1).2; omega⟩)
                  hU'5 : S6.image (fun j => j + 1) ∪ U' ⊆ Finset.Icc (2 : ℕ) 5)
                have hIcc : (Finset.Icc (2 : ℕ) 5).card = 4 := by decide
                rw [card_image_of_injective _ (fun a b h => by omega)] at h1
                exact card_pos.mp (by omega)
              exact hflip_hit Q5 (hQ5_0 ▸ hz0Z) S6 (fun j hj => mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hj).1).1, by have := (mem_Icc.mp (mem_filter.mp hj).1).2; omega⟩)
                (fun j hj hj8 => hQ5_j j (mem_filter.mp hj).1 hj8)
                (fun j hj => by
                  have hj4 : j ≤ 4 := (mem_Icc.mp (mem_filter.mp hj).1).2
                  refine ⟨by omega, ?_⟩
                  have h1 : H.Adj (R.f ⟨j, (mem_filter.mp hj).2.choose⟩) (R.f 6) := ((mem_filter.mp hj).2.choose_spec).symm
                  have hq1 : Q5.f ⟨j, by omega⟩ = R.f ⟨j, by omega⟩ := by dsimp [Q5]; rw [if_pos (by omega)]
                  have hq7 : Q5.f (Fin.last 7) = R.f 6 := rfl
                  rw [hq1, hq7]; exact h1) hcomm6
      · have hdeg7 : 5 ≤ H.degree (R.f 7) := by
          rw [hdegH]; have := hdegC (R.f 7).1 (R.f 7).2; simp only [h7Z, h7U, ↓reduceIte] at this; omega
        let S := (Finset.Icc (1 : ℕ) 5).filter (fun j => ∃ hj : j < 8, H.Adj (R.f 7) (R.f ⟨j, hj⟩))
        have hS7_ge3 : 3 ≤ S.card := by
          have hsub : H.neighborFinset (R.f 7) ⊆ insert (R.f 0) (insert (R.f 6) (S.image (fun j => if hj : j < 8 then R.f ⟨j, hj⟩ else R.f 0))) := fun w hw => by
            have hadj := (H.mem_neighborFinset (R.f 7) w).mp hw
            have himg : (Finset.univ.image R.f).card = 8 := by rw [card_image_of_injective _ R.inj, card_univ, Fintype.card_fin]
            have heq : Finset.univ.image R.f = Finset.univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, hcardC, himg])
            obtain ⟨j, _, hj⟩ := mem_image.mp (heq ▸ mem_univ w)
            by_cases hj0 : j.1 = 0; rw [← hj, (Fin.ext hj0 : j = 0)]; exact mem_insert_self _ _
            by_cases hj6 : j.1 = 6; rw [← hj, (Fin.ext hj6 : j = 6)]; exact mem_insert_of_mem (mem_insert_self _ _)
            have hj7 : j.1 ≠ 7 := fun h => hadj.ne (by rw [← hj, (Fin.ext h : j = 7)])
            refine mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨j.1, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, j.2, by rw [hj]; exact hadj⟩, ?_⟩))
            rw [dif_pos j.2, hj]
          have h1 := (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ card_image_le))))
          rw [H.card_neighborFinset_eq_degree] at h1; omega
        have hcomm : (S.image (fun j => j + 1) ∩ U').Nonempty := by
          have h1 := card_union_add_card_inter (S.image (fun j => j + 1)) U'
          have h2 := card_le_card (union_subset (fun x hx => by
            obtain ⟨j, hj, rfl⟩ := mem_image.mp hx; exact mem_Icc.mpr ⟨by have := (mem_Icc.mp (mem_filter.mp hj).1).1; omega, by have := (mem_Icc.mp (mem_filter.mp hj).1).2; omega⟩)
            (filter_subset _ _) : S.image (fun j => j + 1) ∪ U' ⊆ Finset.Icc (2 : ℕ) 6)
          have hIcc : (Finset.Icc (2 : ℕ) 6).card = 5 := by decide
          rw [card_image_of_injective _ (fun a b h => by omega)] at h1
          exact card_pos.mp (by omega)
        exact hflip_hit P0 (by simp [P0, hR0, hz0Z]) S (filter_subset _ _) (fun j _ hj => by simp [P0])
          (fun j hj => ⟨by have := (mem_Icc.mp (mem_filter.mp hj).1).2; omega, ((mem_filter.mp hj).2.choose_spec).symm⟩) hcomm

private lemma fin6_no_consec_h5 :
    ∀ S : Finset (Fin 6), 3 ≤ S.card →
      (∀ a : Fin 6, (ha : a.1 < 5) → ¬ (a ∈ S ∧ ⟨a.1 + 1, by omega⟩ ∈ S)) →
      S = {0, 2, 4} ∨ S = {0, 2, 5} ∨ S = {0, 3, 5} ∨ S = {1, 3, 5} := by
  decide

/-- **Helper 5**: Every 9-vertex graph with `δ ≥ 3` and at most 3 vertices of degree 3 has a Hamiltonian path (`PathVec` of length 8). -/
lemma nine_hampath_of_deg3_le3_s5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hC9 : C.card = 9)
    (hdeg3 : ∀ v ∈ C, 3 ≤ (G.neighborFinset v ∩ C).card)
    (hdeg3_le3 : (C.filter (fun v => (G.neighborFinset v ∩ C).card = 3)).card ≤ 3) :
    Nonempty (PathVec (G.induce (C : Set V)) 8) := by
  classical
  let H := G.induce (C : Set V)
  have hcardC : Fintype.card (C : Set V) = 9 := (Fintype.card_coe C).trans hC9
  have hdegH : ∀ v : (C : Set V), H.degree v = (G.neighborFinset v.1 ∩ C).card :=
    induce_deg_eq_inter_h5 G C
  have hH_min : ∀ v : (C : Set V), 3 ≤ H.degree v := fun v => by rw [hdegH]; exact hdeg3 v.1 v.2
  haveI : Nonempty (C : Set V) := Fintype.card_pos_iff.mp (by rw [hcardC]; omega)
  have hCconn : H.Connected := by
    obtain ⟨v0⟩ := ‹Nonempty (C : Set V)›
    let K := Finset.univ.filter (fun w : (C : Set V) => H.Reachable v0 w)
    have hcomp4 : ∀ A : Finset (C : Set V), A.Nonempty →
        (∀ x ∈ A, ∀ y : (C : Set V), H.Adj x y → y ∈ A) → 4 ≤ A.card := fun A ⟨a0, ha0⟩ hcl => by
      have hsub : insert a0 (H.neighborFinset a0) ⊆ A := fun w hw => by
        rcases mem_insert.mp hw with rfl | hw'
        · exact ha0
        · exact hcl a0 ha0 w ((H.mem_neighborFinset a0 w).mp hw')
      have ha0n : a0 ∉ H.neighborFinset a0 := fun h => H.irrefl ((H.mem_neighborFinset a0 a0).mp h)
      have h1 := card_le_card hsub; rw [card_insert_of_notMem ha0n, H.card_neighborFinset_eq_degree] at h1
      have := hH_min a0; omega
    have hK4 : 4 ≤ K.card := hcomp4 K ⟨v0, mem_filter.mpr ⟨mem_univ _, SimpleGraph.Reachable.refl v0⟩⟩
      fun x hx y hxy => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.trans hxy.reachable⟩
    by_contra hnc
    obtain ⟨w0, hw0⟩ : ∃ w0 : (C : Set V), w0 ∉ K := by
      by_contra hall; push Not at hall
      exact hnc (SimpleGraph.Connected.mk fun a b => ((mem_filter.mp (hall a)).2).symm.trans (mem_filter.mp (hall b)).2)
    let Kc := Finset.univ \ K
    have hKc4 : 4 ≤ Kc.card := hcomp4 Kc ⟨w0, mem_sdiff.mpr ⟨mem_univ _, hw0⟩⟩ fun x hx y hxy =>
      mem_sdiff.mpr ⟨mem_univ _, fun hyK => (mem_sdiff.mp hx).2
        (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hyK).2.trans hxy.symm.reachable⟩)⟩
    have hsum : K.card + Kc.card = 9 := by
      rw [Finset.card_sdiff_of_subset (subset_univ K), card_univ, hcardC]; have := card_le_card (subset_univ K); rw [card_univ, hcardC] at this; omega
    have h4_imp : ∀ A : Finset (C : Set V), A.card = 4 →
        (∀ x ∈ A, ∀ y : (C : Set V), H.Adj x y → y ∈ A) → False := fun A hA4 hcl => by
      have hsub : A.image (fun x : (C : Set V) => x.1) ⊆ C.filter (fun v => (G.neighborFinset v ∩ C).card = 3) := fun v hv => by
        obtain ⟨x, hxA, rfl⟩ := mem_image.mp hv
        have hNx : H.neighborFinset x ⊆ A.erase x := fun y hy =>
          mem_erase.mpr ⟨(H.ne_of_adj ((H.mem_neighborFinset x y).mp hy)).symm, hcl x hxA y ((H.mem_neighborFinset x y).mp hy)⟩
        have h1 := (card_le_card hNx).trans (by rw [card_erase_of_mem hxA, hA4])
        rw [H.card_neighborFinset_eq_degree, hdegH] at h1
        have h2 := hdeg3 x.1 x.2
        exact mem_filter.mpr ⟨x.2, by omega⟩
      have h1 := (card_le_card hsub).trans hdeg3_le3
      rw [card_image_of_injective _ (fun a b h => Subtype.ext h), hA4] at h1; omega
    by_cases hK_4 : K.card = 4
    · exact h4_imp K hK_4 fun x hx y hxy => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.trans hxy.reachable⟩
    · exact h4_imp Kc (by omega) fun x hx y hxy => mem_sdiff.mpr ⟨mem_univ _, fun hyK =>
        (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hyK).2.trans hxy.symm.reachable⟩)⟩
  obtain ⟨k, P, hmax⟩ := exists_max_pathVec H
  have hk_ge6 : 6 ≤ k := max_path_len_ge6_of_deg3_s5 G C (by omega) hCconn hdeg3 P hmax
  have hk_le8 : k ≤ 8 := by
    have := Fintype.card_le_of_injective P.f P.inj; rw [Fintype.card_fin, hcardC] at this; omega
  have hdeg3_le3_H : (Finset.univ.filter (fun v : (C : Set V) => H.degree v = 3)).card ≤ 3 := by
    have hsub : (Finset.univ.filter (fun v : (C : Set V) => H.degree v = 3)).image (fun v : (C : Set V) => v.1) ⊆
        C.filter (fun v => (G.neighborFinset v ∩ C).card = 3) := fun v hv => by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
      exact mem_filter.mpr ⟨x.2, by rw [← hdegH]; exact (mem_filter.mp hx).2⟩
    have h1 := (card_le_card hsub).trans hdeg3_le3
    rwa [card_image_of_injective _ (fun a b h => Subtype.ext h)] at h1
  by_cases hk8 : k = 8
  · exact ⟨hk8 ▸ P⟩
  · exfalso
    by_cases hk6 : k = 6
    · subst hk6
      have hmax6 : ∀ Q : PathVec H 6, H.degree (Q.f 0) = 3 ∧ H.degree (Q.f (Fin.last 6)) = 3 ∧
          ¬ H.Adj (Q.f 0) (Q.f (Fin.last 6)) := fun Q => by
        have h0_in : ∀ w, H.Adj (Q.f 0) w → w ∈ Set.range Q.f := fun w hw => by
          by_contra hnt; exact max_path_not_adj_outside_start Q hmax hnt hw
        have h6_in : ∀ w, H.Adj (Q.f (Fin.last 6)) w → w ∈ Set.range Q.f := fun w hw => by
          by_contra hnt
          have hrev_nt : w ∉ Set.range Q.reverse.f := fun ⟨t, ht⟩ => hnt ⟨t.rev, ht⟩
          exact max_path_not_adj_outside_start Q.reverse hmax hrev_nt (by rw [Q.reverse_zero]; exact hw)
        have hsum_le6 : H.degree (Q.f 0) + H.degree (Q.f (Fin.last 6)) ≤ 6 := by
          by_contra hsum7
          obtain ⟨mFin, w, hw, hmadj⟩ := exists_edge_from_path_outside H hCconn Q (by omega : 6 + 1 ≠ Fintype.card (C : Set V))
          have hm1 : 1 ≤ mFin.1 := by
            by_contra h0; have hm0 : mFin = 0 := Fin.ext (by change mFin.1 = 0; omega)
            rw [hm0] at hmadj; exact max_path_not_adj_outside_start Q hmax hw hmadj
          have hm6 : mFin.1 < 6 := by
            by_contra hge; have hm_eq : mFin = Fin.last 6 := Fin.ext (by simp [Fin.last]; omega)
            rw [hm_eq] at hmadj
            have hrev_nt : w ∉ Set.range Q.reverse.f := fun ⟨t, ht⟩ => hw ⟨t.rev, ht⟩
            exact max_path_not_adj_outside_start Q.reverse hmax hrev_nt (by rw [Q.reverse_zero]; exact hmadj)
          obtain ⟨i, h0i, hi6⟩ := ore_pigeonhole_on_path H Q h0_in h6_in (by omega)
          exact max_path_no_ore_swap Q hmax hw mFin.2 hmadj i ⟨h0i, hi6⟩
        have h06_n : ¬ H.Adj (Q.f 0) (Q.f (Fin.last 6)) := fun h06 => by
          let Cyc7 : CycleVec H 7 := {
            hm := by omega
            f := Q.f
            inj := Q.inj
            adj := fun t => by
              by_cases ht : t.1 < 6
              · have hm : (⟨(t.1 + 1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = (⟨t.1, ht⟩ : Fin 6).succ :=
                  Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : t.1 + 1 < 7)])
                rw [hm]; exact Q.adj ⟨t.1, ht⟩
              · have ht6 : t.1 = 6 := by omega
                convert h06.symm using 2
                · exact Fin.ext (by simp [Fin.last, ht6])
                · exact Fin.ext (by simp [ht6])
          }
          obtain ⟨mFin, w, hw, hmadj⟩ := exists_edge_from_path_outside H hCconn Q (by omega : 6 + 1 ≠ Fintype.card (C : Set V))
          let R7 := Cyc7.rotate mFin
          let hP7 : PathVec H 7 := {
            f := fun i => if i.1 = 0 then w else R7.f ⟨i.1 - 1, by omega⟩
            inj := fun a b hab => Fin.ext (by
              dsimp at hab
              by_cases ha0 : a.1 = 0 <;> by_cases hb0 : b.1 = 0
              · omega
              · rw [if_pos ha0, if_neg hb0] at hab
                have hk : Q.f ⟨(mFin.1 + (b.1 - 1)) % 7, Nat.mod_lt _ (by omega)⟩ = w := hab.symm
                exact absurd ⟨_, hk⟩ hw
              · rw [if_neg ha0, if_pos hb0] at hab
                have hk : Q.f ⟨(mFin.1 + (a.1 - 1)) % 7, Nat.mod_lt _ (by omega)⟩ = w := hab
                exact absurd ⟨_, hk⟩ hw
              · rw [if_neg ha0, if_neg hb0] at hab
                have := congrArg Fin.val (R7.inj hab); dsimp at this; omega)
            adj := fun t => by
              dsimp
              by_cases ht0 : t.1 = 0
              · simp only [ht0, ↓reduceIte]
                have hR : R7.f t = Cyc7.f mFin :=
                  congrArg Cyc7.f (Fin.ext (by dsimp [R7]; rw [ht0, add_zero, Nat.mod_eq_of_lt mFin.isLt]))
                rw [hR]; exact hmadj.symm
              · simp only [ht0, ↓reduceIte]
                have ha := R7.adj ⟨t.1 - 1, by omega⟩
                have hm : (⟨((⟨t.1 - 1, by omega⟩ : Fin 7).1 + 1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = ⟨t.1 + 1 - 1, by omega⟩ :=
                  Fin.ext (by dsimp; simp [Nat.mod_eq_of_lt (by omega : t.1 - 1 + 1 < 7)]; omega)
                rwa [hm] at ha
          }
          have := hmax 7 hP7; omega
        have := hH_min (Q.f 0); have := hH_min (Q.f (Fin.last 6))
        exact ⟨by omega, by omega, h06_n⟩
      obtain ⟨hP0_3, _, hP06_n⟩ := hmax6 P
      let S0 := (Finset.Icc (1 : ℕ) 4).filter (fun i => ∃ hi : i + 1 < 7, H.Adj (P.f 0) (P.f ⟨i + 1, hi⟩))
      have hS0_ge2 : 2 ≤ S0.card := by
        have hsub : H.neighborFinset (P.f 0) ⊆ insert (P.f 1) (S0.image (fun i => if hi : i + 1 < 7 then P.f ⟨i + 1, hi⟩ else P.f 0)) := fun w hw => by
          have hadj := (H.mem_neighborFinset (P.f 0) w).mp hw
          have hwin : w ∈ Set.range P.f := by by_contra hnt; exact max_path_not_adj_outside_start P hmax hnt hadj
          obtain ⟨j, hj⟩ := hwin
          have hj0 : j.1 ≠ 0 := fun h => H.irrefl (by rw [← hj, (Fin.ext h : j = 0)] at hadj; exact hadj)
          have hj6 : j.1 ≠ 6 := fun h => hP06_n (by rw [← hj, (Fin.ext (by simp [Fin.last, h]) : j = Fin.last 6)] at hadj; exact hadj)
          by_cases hj1 : j.1 = 1
          · rw [← hj, (Fin.ext hj1 : j = 1)]; exact mem_insert_self _ _
          · refine mem_insert_of_mem (mem_image.mpr ⟨j.1 - 1, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by omega, by
              have : (⟨j.1 - 1 + 1, by omega⟩ : Fin 7) = j := Fin.ext (by simp; omega)
              rw [this, hj]; exact hadj⟩, ?_⟩)
            rw [dif_pos (by omega)]; exact (congrArg P.f (Fin.ext (by simp; omega))).trans hj
        have h1 := (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.succ_le_succ card_image_le))
        rw [H.card_neighborFinset_eq_degree, hP0_3] at h1; omega
      obtain ⟨i1, hi1, i2, hi2, hi12⟩ := one_lt_card.mp (by omega : 1 < S0.card)
      have hi1_Icc := (mem_filter.mp hi1).1; have hi2_Icc := (mem_filter.mp hi2).1
      have hi1_le4 : i1 ≤ 4 := (mem_Icc.mp hi1_Icc).2; have hi2_le4 : i2 ≤ 4 := (mem_Icc.mp hi2_Icc).2
      have hi1_ge1 : 1 ≤ i1 := (mem_Icc.mp hi1_Icc).1; have hi2_ge1 : 1 ≤ i2 := (mem_Icc.mp hi2_Icc).1
      obtain ⟨Q1, hQ1_0, _, _⟩ := pathVec_flip_left_s5 P ⟨i1, by omega⟩ ((mem_filter.mp hi1).2.choose_spec)
      obtain ⟨Q2, hQ2_0, _, _⟩ := pathVec_flip_left_s5 P ⟨i2, by omega⟩ ((mem_filter.mp hi2).2.choose_spec)
      have hd1 : H.degree (P.f ⟨i1, by omega⟩) = 3 := by
        have := (hmax6 Q1).1; rw [hQ1_0] at this; exact this
      have hd2 : H.degree (P.f ⟨i2, by omega⟩) = 3 := by
        have := (hmax6 Q2).1; rw [hQ2_0] at this; exact this
      have hP6_3 : H.degree (P.f (Fin.last 6)) = 3 := (hmax6 P).2.1
      let D4 : Finset (C : Set V) := {P.f 0, P.f (Fin.last 6), P.f ⟨i1, by omega⟩, P.f ⟨i2, by omega⟩}
      have hD4_sub : D4 ⊆ Finset.univ.filter (fun v : (C : Set V) => H.degree v = 3) := fun x hx => by
        rcases mem_insert.mp hx with rfl | hx1
        · exact mem_filter.mpr ⟨mem_univ _, hP0_3⟩
        · rcases mem_insert.mp hx1 with rfl | hx2
          · exact mem_filter.mpr ⟨mem_univ _, hP6_3⟩
          · rcases mem_insert.mp hx2 with rfl | hx3
            · exact mem_filter.mpr ⟨mem_univ _, hd1⟩
            · rw [mem_singleton.mp hx3]; exact mem_filter.mpr ⟨mem_univ _, hd2⟩
      have hD4_card : D4.card = 4 := by
        have h06 : P.f 0 ≠ P.f 6 := fun h => by have := congrArg Fin.val (P.inj h); simp at this
        have h01 : P.f 0 ≠ P.f ⟨i1, by omega⟩ := fun h => by have := congrArg Fin.val (P.inj h); dsimp at this; omega
        have h02 : P.f 0 ≠ P.f ⟨i2, by omega⟩ := fun h => by have := congrArg Fin.val (P.inj h); dsimp at this; omega
        have h61 : P.f 6 ≠ P.f ⟨i1, by omega⟩ := fun h => by have := congrArg Fin.val (P.inj h); simp at this; omega
        have h62 : P.f 6 ≠ P.f ⟨i2, by omega⟩ := fun h => by have := congrArg Fin.val (P.inj h); simp at this; omega
        have h12 : P.f ⟨i1, by omega⟩ ≠ P.f ⟨i2, by omega⟩ := fun h => hi12 (by have := congrArg Fin.val (P.inj h); dsimp at this; omega)
        change ({P.f 0, P.f 6, P.f ⟨i1, by omega⟩, P.f ⟨i2, by omega⟩} : Finset (C : Set V)).card = 4
        rw [card_insert_of_notMem (by simp [h06, h01, h02]),
            card_insert_of_notMem (by simp [h61, h62]),
            card_insert_of_notMem (by simp [h12]), card_singleton]
      have := (card_le_card hD4_sub).trans hdeg3_le3_H; omega
    · have hk7 : k = 7 := by omega
      subst hk7
      have hy_of : ∀ Q : PathVec H 7, ∃ y : (C : Set V), y ∉ Set.range Q.f ∧
          ∀ w : (C : Set V), w ≠ y → w ∈ Set.range Q.f := fun Q => by
        have himg : (Finset.univ.image Q.f).card = 8 := by rw [card_image_of_injective _ Q.inj, card_univ, Fintype.card_fin]
        have hsub : Finset.univ.image Q.f ⊆ Finset.univ := subset_univ _
        have hsdiff : (Finset.univ \ Finset.univ.image Q.f).card = 1 := by
          rw [Finset.card_sdiff_of_subset hsub, card_univ, hcardC, himg]
        obtain ⟨y, hy⟩ := card_eq_one.mp hsdiff
        have hy_mem : y ∈ Finset.univ \ Finset.univ.image Q.f := hy ▸ mem_singleton_self y
        refine ⟨y, fun ⟨i, hi⟩ => (mem_sdiff.mp hy_mem).2 (mem_image.mpr ⟨i, mem_univ _, hi⟩), fun w hwy => ?_⟩
        by_contra hwn
        have hw_mem : w ∈ Finset.univ \ Finset.univ.image Q.f :=
          mem_sdiff.mpr ⟨mem_univ _, fun hm => by obtain ⟨i, _, hi⟩ := mem_image.mp hm; exact hwn ⟨i, hi⟩⟩
        rw [hy] at hw_mem; exact hwy (mem_singleton.mp hw_mem)
      have hy_ran_of : ∀ (Q : PathVec H 7) (y : (C : Set V)), y ∉ Set.range Q.f →
          ∀ w : (C : Set V), w ≠ y → w ∈ Set.range Q.f := fun Q y hy w hwy => by
        obtain ⟨y', _, hy'ran⟩ := hy_of Q
        have hyy' : y' = y := by_contra fun hne => hy (hy'ran y (Ne.symm hne))
        exact hy'ran w (hyy' ▸ hwy)
      have h_no_y_end : ∀ (Q : PathVec H 7) (y : (C : Set V)), y ∉ Set.range Q.f →
          ¬ H.Adj y (Q.f 0) ∧ ¬ H.Adj y (Q.f (Fin.last 7)) := fun Q y hy =>
        ⟨fun h => max_path_not_adj_outside_start Q hmax hy h.symm,
         fun h => by
          have hrev_nt : y ∉ Set.range Q.reverse.f := fun ⟨t, ht⟩ => hy ⟨t.rev, ht⟩
          exact max_path_not_adj_outside_start Q.reverse hmax hrev_nt (by rw [Q.reverse_zero]; exact h.symm)⟩
      have h_no_y_consec : ∀ (Q : PathVec H 7) (y : (C : Set V)), y ∉ Set.range Q.f →
          ∀ i : Fin 7, ¬ (H.Adj y (Q.f i.castSucc) ∧ H.Adj y (Q.f i.succ)) := fun Q y hy i ⟨ha, hb⟩ => by
        have hi7 : i.1 < 7 := i.isLt
        let Q8 : PathVec H 8 := {
          f := fun t => if h1 : t.1 ≤ i.1 then Q.f ⟨t.1, by omega⟩ else if t.1 = i.1 + 1 then y else Q.f ⟨t.1 - 1, by omega⟩
          inj := fun a b hab => Fin.ext (by
            dsimp at hab
            split_ifs at hab
            · have := congrArg Fin.val (Q.inj hab); dsimp at this; exact this
            · exact absurd ⟨_, hab⟩ hy
            · have := congrArg Fin.val (Q.inj hab); dsimp at this; omega
            · exact absurd ⟨_, hab.symm⟩ hy
            · omega
            · exact absurd ⟨_, hab.symm⟩ hy
            · have := congrArg Fin.val (Q.inj hab); dsimp at this; omega
            · exact absurd ⟨_, hab⟩ hy
            · have := congrArg Fin.val (Q.inj hab); dsimp at this; omega)
          adj := fun t => by
            simp only [Fin.val_castSucc, Fin.val_succ]
            by_cases ht1 : t.1 < i.1
            · simp only [show t.1 ≤ i.1 by omega, show t.1 + 1 ≤ i.1 by omega, ↓reduceDIte]
              exact Q.adj ⟨t.1, by omega⟩
            · by_cases hti : t.1 = i.1
              · simp only [hti, le_refl, ↓reduceDIte, show ¬ (i.1 + 1 ≤ i.1) by omega, ↓reduceIte]
                have hL : Q.f ⟨i.1, by omega⟩ = Q.f i.castSucc := rfl
                rw [hL]; exact ha.symm
              · by_cases hti1 : t.1 = i.1 + 1
                · simp only [hti1, show ¬ (i.1 + 1 ≤ i.1) by omega, show ¬ (i.1 + 1 + 1 ≤ i.1) by omega,
                    show ¬ (i.1 + 1 + 1 = i.1 + 1) by omega, ↓reduceDIte, ↓reduceIte]
                  have hR : Q.f ⟨i.1 + 1 + 1 - 1, by omega⟩ = Q.f i.succ := congrArg Q.f (Fin.ext (by simp))
                  rw [hR]; exact hb
                · simp only [show ¬ (t.1 ≤ i.1) by omega, hti1, show ¬ (t.1 + 1 ≤ i.1) by omega,
                    show ¬ (t.1 + 1 = i.1 + 1) by omega, ↓reduceDIte, ↓reduceIte]
                  have hR : Q.f ⟨t.1 + 1 - 1, by omega⟩ = Q.f (⟨t.1 - 1, by omega⟩ : Fin 7).succ :=
                    congrArg Q.f (Fin.ext (by simp; omega))
                  rw [hR]; exact Q.adj ⟨t.1 - 1, by omega⟩
        }
        have := hmax 8 Q8; omega
      have h_no_end_adj : ∀ (Q : PathVec H 7) (y : (C : Set V)), y ∉ Set.range Q.f →
          ¬ H.Adj (Q.f 0) (Q.f (Fin.last 7)) := fun Q y hy h07 => by
        let Cyc8 : CycleVec H 8 := {
          hm := by omega
          f := Q.f
          inj := Q.inj
          adj := fun t => by
            by_cases ht : t.1 < 7
            · have hm : (⟨(t.1 + 1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = (⟨t.1, ht⟩ : Fin 7).succ :=
                Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : t.1 + 1 < 8)])
              rw [hm]; exact Q.adj ⟨t.1, ht⟩
            · have ht7 : t.1 = 7 := by omega
              convert h07.symm using 2
              · exact Fin.ext (by simp [Fin.last, ht7])
              · exact Fin.ext (by simp [ht7])
        }
        have hyn0 : ∃ j : Fin 8, H.Adj y (Cyc8.f j) := by
          have hy_deg := hH_min y
          obtain ⟨w, hw⟩ := card_pos.mp (by rw [H.card_neighborFinset_eq_degree]; omega : 0 < (H.neighborFinset y).card)
          have hwy : w ≠ y := (H.ne_of_adj ((H.mem_neighborFinset y w).mp hw)).symm
          obtain ⟨j, hj⟩ := hy_ran_of Q y hy w hwy
          exact ⟨j, by change H.Adj y (Q.f j); rw [hj]; exact (H.mem_neighborFinset y w).mp hw⟩
        obtain ⟨j, hj⟩ := hyn0
        let R8 := Cyc8.rotate j
        let P8 : PathVec H 8 := {
          f := fun t => if t.1 = 0 then y else R8.f ⟨t.1 - 1, by omega⟩
          inj := fun a b hab => Fin.ext (by
            dsimp at hab
            by_cases ha0 : a.1 = 0 <;> by_cases hb0 : b.1 = 0
            · omega
            · rw [if_pos ha0, if_neg hb0] at hab
              have hk : Q.f ⟨(j.1 + (b.1 - 1)) % 8, Nat.mod_lt _ (by omega)⟩ = y := hab.symm
              exact absurd ⟨_, hk⟩ hy
            · rw [if_neg ha0, if_pos hb0] at hab
              have hk : Q.f ⟨(j.1 + (a.1 - 1)) % 8, Nat.mod_lt _ (by omega)⟩ = y := hab
              exact absurd ⟨_, hk⟩ hy
            · rw [if_neg ha0, if_neg hb0] at hab; have := congrArg Fin.val (R8.inj hab); dsimp at this; omega)
          adj := fun t => by
            dsimp
            by_cases ht0 : t.1 = 0
            · simp only [ht0, ↓reduceIte]
              have hR : R8.f t = Cyc8.f j :=
                congrArg Cyc8.f (Fin.ext (by dsimp [R8]; rw [ht0, add_zero, Nat.mod_eq_of_lt j.isLt]))
              rw [hR]; exact hj
            · simp only [ht0, ↓reduceIte]
              have ha := R8.adj ⟨t.1 - 1, by omega⟩
              have hm : (⟨((⟨t.1 - 1, by omega⟩ : Fin 8).1 + 1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = ⟨t.1 + 1 - 1, by omega⟩ :=
                Fin.ext (by dsimp; simp [Nat.mod_eq_of_lt (by omega : t.1 - 1 + 1 < 8)]; omega)
              rwa [hm] at ha
        }
        have := hmax 8 P8; omega
      have h_Sy_props : ∀ (Q : PathVec H 7) (y : (C : Set V)), y ∉ Set.range Q.f →
          H.degree y = 3 ∧
          (∀ i : ℕ, (hi : i < 8) → H.Adj y (Q.f ⟨i, hi⟩) → 1 ≤ i ∧ i ≤ 6) ∧
          let Sy := (Finset.Icc (1 : ℕ) 6).filter (fun i => ∃ hi : i < 8, H.Adj y (Q.f ⟨i, hi⟩))
          Sy = {1, 3, 5} ∨ Sy = {1, 3, 6} ∨ Sy = {1, 4, 6} ∨ Sy = {2, 4, 6} := by
        intro Q y hy
        let Sy := (Finset.Icc (1 : ℕ) 6).filter (fun i => ∃ hi : i < 8, H.Adj y (Q.f ⟨i, hi⟩))
        have hSy_sub : H.neighborFinset y ⊆ Sy.image (fun i => if hi : i < 8 then Q.f ⟨i, hi⟩ else y) := fun w hw => by
          have hadj := (H.mem_neighborFinset y w).mp hw
          have hwy : w ≠ y := (H.ne_of_adj hadj).symm
          obtain ⟨j, hj⟩ := hy_ran_of Q y hy w hwy
          have hj0 : j.1 ≠ 0 := fun h => (h_no_y_end Q y hy).1 (by rw [← hj, (Fin.ext h : j = 0)] at hadj; exact hadj)
          have hj7 : j.1 ≠ 7 := fun h => (h_no_y_end Q y hy).2 (by rw [← hj, (Fin.ext (by simp [Fin.last, h]) : j = Fin.last 7)] at hadj; exact hadj)
          refine mem_image.mpr ⟨j.1, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, j.2, by rw [hj]; exact hadj⟩, ?_⟩
          rw [dif_pos j.2, hj]
        have hSy_ge3 : 3 ≤ Sy.card := by
          have h1 := (card_le_card hSy_sub).trans card_image_le
          rw [H.card_neighborFinset_eq_degree] at h1; have := hH_min y; omega
        have hSy_noc : ∀ i ∈ Sy, i + 1 ∉ Sy := fun i hi hi1 => by
          have hiI := mem_Icc.mp (mem_filter.mp hi).1
          have hi1I := mem_Icc.mp (mem_filter.mp hi1).1
          exact h_no_y_consec Q y hy ⟨i, by omega⟩
            ⟨(mem_filter.mp hi).2.choose_spec, (mem_filter.mp hi1).2.choose_spec⟩
        let S' : Finset (Fin 6) := Finset.univ.filter (fun a : Fin 6 => a.1 + 1 ∈ Sy)
        have hS'_card : S'.card = Sy.card := by
          refine Finset.card_bij (fun a _ => a.1 + 1) ?_ ?_ ?_
          · intro a ha; exact (mem_filter.mp ha).2
          · intro a _ b _ hab; exact Fin.ext (by omega)
          · intro i hi; have := mem_Icc.mp (mem_filter.mp hi).1
            exact ⟨⟨i - 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; rwa [Nat.sub_add_cancel (by omega)]⟩, by dsimp; omega⟩
        have hS'_noc : ∀ a : Fin 6, (ha : a.1 < 5) → ¬ (a ∈ S' ∧ ⟨a.1 + 1, by omega⟩ ∈ S') := fun a ha ⟨h1, h2⟩ =>
          hSy_noc (a.1 + 1) (mem_filter.mp h1).2 (mem_filter.mp h2).2
        have hSy_le3 : Sy.card ≤ 3 := by
          rcases fin6_no_consec_h5 S' (by omega) hS'_noc with h | h | h | h <;>
            · have : S'.card = 3 := by rw [h]; decide
              omega
        have hdeg_y : H.degree y = 3 := by
          have h1 := (card_le_card hSy_sub).trans card_image_le
          rw [H.card_neighborFinset_eq_degree] at h1; have := hH_min y; omega
        refine ⟨hdeg_y, fun i hi hadj => by
          have hi0 : i ≠ 0 := fun h => (h_no_y_end Q y hy).1 (by
            have h' : (⟨i, hi⟩ : Fin 8) = 0 := Fin.ext h
            rw [h'] at hadj; exact hadj)
          have hi7 : i ≠ 7 := fun h => (h_no_y_end Q y hy).2 (by
            have h' : (⟨i, hi⟩ : Fin 8) = Fin.last 7 := Fin.ext (by simp [Fin.last, h])
            rw [h'] at hadj; exact hadj)
          omega, ?_⟩
        have hback : ∀ T : Finset (Fin 6), S' = T →
            Sy = T.image (fun a : Fin 6 => a.1 + 1) := fun T hST => by
          ext i; constructor
          · intro hi; have hiI := mem_Icc.mp (mem_filter.mp hi).1
            have ha : ⟨i - 1, by omega⟩ ∈ S' := mem_filter.mpr ⟨mem_univ _, by dsimp; rwa [Nat.sub_add_cancel (by omega)]⟩
            rw [hST] at ha; exact mem_image.mpr ⟨⟨i - 1, by omega⟩, ha, by dsimp; omega⟩
          · intro hi; obtain ⟨a, ha, rfl⟩ := mem_image.mp hi; rw [← hST] at ha; exact (mem_filter.mp ha).2
        change Sy = {1, 3, 5} ∨ Sy = {1, 3, 6} ∨ Sy = {1, 4, 6} ∨ Sy = {2, 4, 6}
        rcases fin6_no_consec_h5 S' (by omega) hS'_noc with h | h | h | h
        · left; rw [hback {0, 2, 4} h]; decide
        · right; left; rw [hback {0, 2, 5} h]; decide
        · right; right; left; rw [hback {0, 3, 5} h]; decide
        · right; right; right; rw [hback {1, 3, 5} h]; decide
      let flipL (R : PathVec H 7) (i : Fin 7) (ha : H.Adj (R.f 0) (R.f i.succ)) : PathVec H 7 := {
        f := fun t => if t.1 ≤ i.1 then R.f ⟨i.1 - t.1, by omega⟩ else R.f t
        inj := fun a b hab => Fin.ext (by
          dsimp at hab
          by_cases ha1 : a.1 ≤ i.1 <;> by_cases hb1 : b.1 ≤ i.1
          · rw [if_pos ha1, if_pos hb1] at hab; have := congrArg Fin.val (R.inj hab); dsimp at this; omega
          · rw [if_pos ha1, if_neg hb1] at hab; have := congrArg Fin.val (R.inj hab); dsimp at this; omega
          · rw [if_neg ha1, if_pos hb1] at hab; have := congrArg Fin.val (R.inj hab); dsimp at this; omega
          · rw [if_neg ha1, if_neg hb1] at hab; exact congrArg Fin.val (R.inj hab))
        adj := fun t => by
          dsimp
          by_cases ht1 : t.1 < i.1
          · simp only [show t.1 ≤ i.1 by omega, show t.1 + 1 ≤ i.1 by omega, ↓reduceIte]
            have h1 := R.adj ⟨i.1 - (t.1 + 1), by omega⟩
            have hL : (⟨i.1 - (t.1 + 1), by omega⟩ : Fin 7).castSucc = ⟨i.1 - (t.1 + 1), by omega⟩ := rfl
            have hR : (⟨i.1 - (t.1 + 1), by omega⟩ : Fin 7).succ = ⟨i.1 - t.1, by omega⟩ := Fin.ext (by simp; omega)
            rw [hL, hR] at h1; exact h1.symm
          · by_cases hti : t.1 = i.1
            · simp only [show t.1 ≤ i.1 by omega, show ¬ (t.1 + 1 ≤ i.1) by omega, ↓reduceIte]
              have hL : R.f ⟨i.1 - t.1, by omega⟩ = R.f 0 := congrArg R.f (Fin.ext (by simp [hti]))
              have hR : R.f t.succ = R.f i.succ := congrArg R.f (Fin.ext (by simp [hti]))
              rw [hL, hR]; exact ha
            · simp only [show ¬ (t.1 ≤ i.1) by omega, show ¬ (t.1 + 1 ≤ i.1) by omega, ↓reduceIte]
              exact R.adj t
      }
      have hy_flipL : ∀ (R : PathVec H 7) (y : (C : Set V)) (hy : y ∉ Set.range R.f)
          (i : Fin 7) (ha : H.Adj (R.f 0) (R.f i.succ)), y ∉ Set.range (flipL R i ha).f := by
        intro R y hy i ha ⟨t, ht⟩
        dsimp [flipL] at ht; split_ifs at ht <;> exact hy ⟨_, ht⟩
      have hk7_135 : ∀ (R : PathVec H 7) (y : (C : Set V)), y ∉ Set.range R.f →
          H.Adj y (R.f 1) → H.Adj y (R.f 3) → H.Adj y (R.f 5) → False := by
        intro R y hy h1 h3 h5
        have hdeg0 : ∀ (Q : PathVec H 7), y ∉ Set.range Q.f →
            H.Adj y (Q.f 1) → H.Adj y (Q.f 3) → H.Adj y (Q.f 5) →
            H.degree (Q.f 0) = 3 ∧ H.Adj (Q.f 0) (Q.f 3) ∧ H.Adj (Q.f 0) (Q.f 5) := fun Q hyQ hq1 hq3 hq5 => by
          have hno2 : ¬ H.Adj (Q.f 0) (Q.f 2) := fun hadj => by
            let Q' := flipL Q 1 hadj
            exact (h_no_y_end Q' y (hy_flipL Q y hyQ 1 hadj)).1 hq1
          have hno4 : ¬ H.Adj (Q.f 0) (Q.f 4) := fun hadj => by
            let Q' := flipL Q 3 hadj
            exact (h_no_y_end Q' y (hy_flipL Q y hyQ 3 hadj)).1 hq3
          have hno6 : ¬ H.Adj (Q.f 0) (Q.f 6) := fun hadj => by
            let Q' := flipL Q 5 hadj
            exact (h_no_y_end Q' y (hy_flipL Q y hyQ 5 hadj)).1 hq5
          have hnoy : ¬ H.Adj (Q.f 0) y := fun hadj => (h_no_y_end Q y hyQ).1 hadj.symm
          have hno7 : ¬ H.Adj (Q.f 0) (Q.f 7) := h_no_end_adj Q y hyQ
          have hsub : H.neighborFinset (Q.f 0) ⊆ {Q.f 1, Q.f 3, Q.f 5} := fun w hw => by
            have hadj := (H.mem_neighborFinset (Q.f 0) w).mp hw
            have hwy : w ≠ y := fun h => hnoy (h ▸ hadj)
            obtain ⟨j, hj⟩ := hy_ran_of Q y hyQ w hwy
            subst hj
            have hj0 : j.1 ≠ 0 := fun h => H.irrefl (by rw [show j = 0 from Fin.ext h] at hadj; exact hadj)
            have hj2 : j.1 ≠ 2 := fun h => hno2 (by rw [show j = 2 from Fin.ext h] at hadj; exact hadj)
            have hj4 : j.1 ≠ 4 := fun h => hno4 (by rw [show j = 4 from Fin.ext h] at hadj; exact hadj)
            have hj6 : j.1 ≠ 6 := fun h => hno6 (by rw [show j = 6 from Fin.ext h] at hadj; exact hadj)
            have hj7 : j.1 ≠ 7 := fun h => hno7 (by rw [show j = 7 from Fin.ext h] at hadj; exact hadj)
            have hj135 : j.1 = 1 ∨ j.1 = 3 ∨ j.1 = 5 := by omega
            rcases hj135 with h | h | h
            · rw [show j = 1 from Fin.ext h]; exact mem_insert_self _ _
            · rw [show j = 3 from Fin.ext h]; exact mem_insert_of_mem (mem_insert_self _ _)
            · rw [show j = 5 from Fin.ext h]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
          have h135 : H.degree (Q.f 0) = 3 := by
            have hle := card_le_card hsub
            have hle3 : ({Q.f 1, Q.f 3, Q.f 5} : Finset (C : Set V)).card ≤ 3 :=
              (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ (card_singleton _).le)))
            rw [H.card_neighborFinset_eq_degree] at hle; have := hH_min (Q.f 0); omega
          refine ⟨h135, ?_, ?_⟩
          · by_contra hna
            have hsub2 : H.neighborFinset (Q.f 0) ⊆ {Q.f 1, Q.f 5} := fun w hw => by
              have hm := hsub hw
              rcases mem_insert.mp hm with rfl | hm1
              · exact mem_insert_self _ _
              · rcases mem_insert.mp hm1 with rfl | hm2
                · exact absurd ((H.mem_neighborFinset _ _).mp hw) hna
                · rw [mem_singleton.mp hm2]; exact mem_insert_of_mem (mem_singleton_self _)
            have hle := (card_le_card hsub2).trans ((card_insert_le _ _).trans (Nat.succ_le_succ (card_singleton _).le))
            rw [H.card_neighborFinset_eq_degree, h135] at hle; omega
          · by_contra hna
            have hsub2 : H.neighborFinset (Q.f 0) ⊆ {Q.f 1, Q.f 3} := fun w hw => by
              have hm := hsub hw
              rcases mem_insert.mp hm with rfl | hm1
              · exact mem_insert_self _ _
              · rcases mem_insert.mp hm1 with rfl | hm2
                · exact mem_insert_of_mem (mem_singleton_self _)
                · rw [mem_singleton.mp hm2] at hw; exact absurd ((H.mem_neighborFinset _ _).mp hw) hna
            have hle := (card_le_card hsub2).trans ((card_insert_le _ _).trans (Nat.succ_le_succ (card_singleton _).le))
            rw [H.card_neighborFinset_eq_degree, h135] at hle; omega
        obtain ⟨hd0, h03, h05⟩ := hdeg0 R hy h1 h3 h5
        let R2 := flipL R 2 h03
        have hd2 : H.degree (R.f 2) = 3 := by
          have hR2_0 : R2.f 0 = R.f 2 := rfl
          have hR2_1 : R2.f 1 = R.f 1 := rfl
          have hR2_3 : R2.f 3 = R.f 3 := rfl
          have hR2_5 : R2.f 5 = R.f 5 := rfl
          have := (hdeg0 R2 (hy_flipL R y hy 2 h03) (hR2_1 ▸ h1) (hR2_3 ▸ h3) (hR2_5 ▸ h5)).1
          rwa [hR2_0] at this
        let R4 := flipL R 4 h05
        have hd4 : H.degree (R.f 4) = 3 := by
          have hR4_0 : R4.f 0 = R.f 4 := rfl
          have hR4_1 : R4.f 1 = R.f 3 := rfl
          have hR4_3 : R4.f 3 = R.f 1 := rfl
          have hR4_5 : R4.f 5 = R.f 5 := rfl
          have := (hdeg0 R4 (hy_flipL R y hy 4 h05) (hR4_1 ▸ h3) (hR4_3 ▸ h1) (hR4_5 ▸ h5)).1
          rwa [hR4_0] at this
        have hdy : H.degree y = 3 := (h_Sy_props R y hy).1
        let D4 : Finset (C : Set V) := {y, R.f 0, R.f 2, R.f 4}
        have hD4_sub : D4 ⊆ Finset.univ.filter (fun v : (C : Set V) => H.degree v = 3) := fun x hx => by
          rcases mem_insert.mp hx with rfl | hx1
          · exact mem_filter.mpr ⟨mem_univ _, hdy⟩
          · rcases mem_insert.mp hx1 with rfl | hx2
            · exact mem_filter.mpr ⟨mem_univ _, hd0⟩
            · rcases mem_insert.mp hx2 with rfl | hx3
              · exact mem_filter.mpr ⟨mem_univ _, hd2⟩
              · rw [mem_singleton.mp hx3]; exact mem_filter.mpr ⟨mem_univ _, hd4⟩
        have hD4_card : D4.card = 4 := by
          have hy0 : y ≠ R.f 0 := fun h => hy ⟨0, h.symm⟩
          have hy2 : y ≠ R.f 2 := fun h => hy ⟨2, h.symm⟩
          have hy4 : y ≠ R.f 4 := fun h => hy ⟨4, h.symm⟩
          have h02 : R.f 0 ≠ R.f 2 := fun h => by have := congrArg Fin.val (R.inj h); simp at this
          have h04 : R.f 0 ≠ R.f 4 := fun h => by have := congrArg Fin.val (R.inj h); simp at this
          have h24 : R.f 2 ≠ R.f 4 := fun h => by have := congrArg Fin.val (R.inj h); simp at this
          rw [card_insert_of_notMem (by simp [hy0, hy2, hy4]),
              card_insert_of_notMem (by simp [h02, h04]),
              card_insert_of_notMem (by simp [h24]), card_singleton]
        have := (card_le_card hD4_sub).trans hdeg3_le3_H; omega
      have hk7_136 : ∀ (R : PathVec H 7) (y : (C : Set V)), y ∉ Set.range R.f →
          H.Adj y (R.f 1) → H.Adj y (R.f 3) → H.Adj y (R.f 6) → False := by
        intro R y hy h1 h3 h6
        have hdeg0 : ∀ (Q : PathVec H 7), y ∉ Set.range Q.f →
            H.Adj y (Q.f 1) → H.Adj y (Q.f 3) → H.Adj y (Q.f 6) →
            H.degree (Q.f 0) = 3 ∧ H.Adj (Q.f 0) (Q.f 3) ∧ H.Adj (Q.f 0) (Q.f 5) := fun Q hyQ hq1 hq3 hq6 => by
          have hno2 : ¬ H.Adj (Q.f 0) (Q.f 2) := fun hadj => by
            let Q' := flipL Q 1 hadj
            exact (h_no_y_end Q' y (hy_flipL Q y hyQ 1 hadj)).1 hq1
          have hno4 : ¬ H.Adj (Q.f 0) (Q.f 4) := fun hadj => by
            let Q' := flipL Q 3 hadj
            exact (h_no_y_end Q' y (hy_flipL Q y hyQ 3 hadj)).1 hq3
          have hno6 : ¬ H.Adj (Q.f 0) (Q.f 6) := fun hadj => by
            let Q' := flipL Q 5 hadj
            have hyQ' : y ∉ Set.range Q'.reverse.f := fun ⟨t, ht⟩ =>
              hy_flipL Q y hyQ 5 hadj ⟨t.rev, ht⟩
            have hQ'r1 : Q'.reverse.f 1 = Q.f 6 := rfl
            have hQ'r3 : Q'.reverse.f 3 = Q.f 1 := rfl
            have hQ'r5 : Q'.reverse.f 5 = Q.f 3 := rfl
            exact hk7_135 Q'.reverse y hyQ' (hQ'r1 ▸ hq6) (hQ'r3 ▸ hq1) (hQ'r5 ▸ hq3)
          have hnoy : ¬ H.Adj (Q.f 0) y := fun hadj => (h_no_y_end Q y hyQ).1 hadj.symm
          have hno7 : ¬ H.Adj (Q.f 0) (Q.f 7) := h_no_end_adj Q y hyQ
          have hsub : H.neighborFinset (Q.f 0) ⊆ {Q.f 1, Q.f 3, Q.f 5} := fun w hw => by
            have hadj := (H.mem_neighborFinset (Q.f 0) w).mp hw
            have hwy : w ≠ y := fun h => hnoy (h ▸ hadj)
            obtain ⟨j, hj⟩ := hy_ran_of Q y hyQ w hwy
            subst hj
            have hj0 : j.1 ≠ 0 := fun h => H.irrefl (by rw [show j = 0 from Fin.ext h] at hadj; exact hadj)
            have hj2 : j.1 ≠ 2 := fun h => hno2 (by rw [show j = 2 from Fin.ext h] at hadj; exact hadj)
            have hj4 : j.1 ≠ 4 := fun h => hno4 (by rw [show j = 4 from Fin.ext h] at hadj; exact hadj)
            have hj6 : j.1 ≠ 6 := fun h => hno6 (by rw [show j = 6 from Fin.ext h] at hadj; exact hadj)
            have hj7 : j.1 ≠ 7 := fun h => hno7 (by rw [show j = 7 from Fin.ext h] at hadj; exact hadj)
            have hj135 : j.1 = 1 ∨ j.1 = 3 ∨ j.1 = 5 := by omega
            rcases hj135 with h | h | h
            · rw [show j = 1 from Fin.ext h]; exact mem_insert_self _ _
            · rw [show j = 3 from Fin.ext h]; exact mem_insert_of_mem (mem_insert_self _ _)
            · rw [show j = 5 from Fin.ext h]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
          have h135 : H.degree (Q.f 0) = 3 := by
            have hle := card_le_card hsub
            have hle3 : ({Q.f 1, Q.f 3, Q.f 5} : Finset (C : Set V)).card ≤ 3 :=
              (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ (card_singleton _).le)))
            rw [H.card_neighborFinset_eq_degree] at hle; have := hH_min (Q.f 0); omega
          refine ⟨h135, ?_, ?_⟩
          · by_contra hna
            have hsub2 : H.neighborFinset (Q.f 0) ⊆ {Q.f 1, Q.f 5} := fun w hw => by
              have hm := hsub hw
              rcases mem_insert.mp hm with rfl | hm1
              · exact mem_insert_self _ _
              · rcases mem_insert.mp hm1 with rfl | hm2
                · exact absurd ((H.mem_neighborFinset _ _).mp hw) hna
                · rw [mem_singleton.mp hm2]; exact mem_insert_of_mem (mem_singleton_self _)
            have hle := (card_le_card hsub2).trans ((card_insert_le _ _).trans (Nat.succ_le_succ (card_singleton _).le))
            rw [H.card_neighborFinset_eq_degree, h135] at hle; omega
          · by_contra hna
            have hsub2 : H.neighborFinset (Q.f 0) ⊆ {Q.f 1, Q.f 3} := fun w hw => by
              have hm := hsub hw
              rcases mem_insert.mp hm with rfl | hm1
              · exact mem_insert_self _ _
              · rcases mem_insert.mp hm1 with rfl | hm2
                · exact mem_insert_of_mem (mem_singleton_self _)
                · rw [mem_singleton.mp hm2] at hw; exact absurd ((H.mem_neighborFinset _ _).mp hw) hna
            have hle := (card_le_card hsub2).trans ((card_insert_le _ _).trans (Nat.succ_le_succ (card_singleton _).le))
            rw [H.card_neighborFinset_eq_degree, h135] at hle; omega
        obtain ⟨hd0, h03, h05⟩ := hdeg0 R hy h1 h3 h6
        let R2 := flipL R 2 h03
        have hd2 : H.degree (R.f 2) = 3 := by
          have := (hdeg0 R2 (hy_flipL R y hy 2 h03) h1 h3 h6).1
          exact this
        let R4 := flipL R 4 h05
        have hd4 : H.degree (R.f 4) = 3 := by
          have := (hdeg0 R4 (hy_flipL R y hy 4 h05) h3 h1 h6).1
          exact this
        have hdy : H.degree y = 3 := (h_Sy_props R y hy).1
        let D4 : Finset (C : Set V) := {y, R.f 0, R.f 2, R.f 4}
        have hD4_sub : D4 ⊆ Finset.univ.filter (fun v : (C : Set V) => H.degree v = 3) := fun x hx => by
          rcases mem_insert.mp hx with rfl | hx1
          · exact mem_filter.mpr ⟨mem_univ _, hdy⟩
          · rcases mem_insert.mp hx1 with rfl | hx2
            · exact mem_filter.mpr ⟨mem_univ _, hd0⟩
            · rcases mem_insert.mp hx2 with rfl | hx3
              · exact mem_filter.mpr ⟨mem_univ _, hd2⟩
              · rw [mem_singleton.mp hx3]; exact mem_filter.mpr ⟨mem_univ _, hd4⟩
        have hD4_card : D4.card = 4 := by
          have hy0 : y ≠ R.f 0 := fun h => hy ⟨0, h.symm⟩
          have hy2 : y ≠ R.f 2 := fun h => hy ⟨2, h.symm⟩
          have hy4 : y ≠ R.f 4 := fun h => hy ⟨4, h.symm⟩
          have h02 : R.f 0 ≠ R.f 2 := fun h => by have := congrArg Fin.val (R.inj h); simp at this
          have h04 : R.f 0 ≠ R.f 4 := fun h => by have := congrArg Fin.val (R.inj h); simp at this
          have h24 : R.f 2 ≠ R.f 4 := fun h => by have := congrArg Fin.val (R.inj h); simp at this
          rw [card_insert_of_notMem (by simp [hy0, hy2, hy4]),
              card_insert_of_notMem (by simp [h02, h04]),
              card_insert_of_notMem (by simp [h24]), card_singleton]
        have := (card_le_card hD4_sub).trans hdeg3_le3_H; omega
      obtain ⟨y, hy, _⟩ := hy_of P
      have hy_rev : y ∉ Set.range P.reverse.f := fun ⟨t, ht⟩ => hy ⟨t.rev, ht⟩
      rcases (h_Sy_props P y hy).2.2 with hS | hS | hS | hS
      · have h1 : H.Adj y (P.f 1) := (mem_filter.mp (hS.symm ▸ (by decide : 1 ∈ ({1, 3, 5} : Finset ℕ)))).2.choose_spec
        have h3 : H.Adj y (P.f 3) := (mem_filter.mp (hS.symm ▸ (by decide : 3 ∈ ({1, 3, 5} : Finset ℕ)))).2.choose_spec
        have h5 : H.Adj y (P.f 5) := (mem_filter.mp (hS.symm ▸ (by decide : 5 ∈ ({1, 3, 5} : Finset ℕ)))).2.choose_spec
        exact hk7_135 P y hy h1 h3 h5
      · have h1 : H.Adj y (P.f 1) := (mem_filter.mp (hS.symm ▸ (by decide : 1 ∈ ({1, 3, 6} : Finset ℕ)))).2.choose_spec
        have h3 : H.Adj y (P.f 3) := (mem_filter.mp (hS.symm ▸ (by decide : 3 ∈ ({1, 3, 6} : Finset ℕ)))).2.choose_spec
        have h6 : H.Adj y (P.f 6) := (mem_filter.mp (hS.symm ▸ (by decide : 6 ∈ ({1, 3, 6} : Finset ℕ)))).2.choose_spec
        exact hk7_136 P y hy h1 h3 h6
      · have h1 : H.Adj y (P.f 1) := (mem_filter.mp (hS.symm ▸ (by decide : 1 ∈ ({1, 4, 6} : Finset ℕ)))).2.choose_spec
        have h4 : H.Adj y (P.f 4) := (mem_filter.mp (hS.symm ▸ (by decide : 4 ∈ ({1, 4, 6} : Finset ℕ)))).2.choose_spec
        have h6 : H.Adj y (P.f 6) := (mem_filter.mp (hS.symm ▸ (by decide : 6 ∈ ({1, 4, 6} : Finset ℕ)))).2.choose_spec
        exact hk7_136 P.reverse y hy_rev h6 h4 h1
      · have h2 : H.Adj y (P.f 2) := (mem_filter.mp (hS.symm ▸ (by decide : 2 ∈ ({2, 4, 6} : Finset ℕ)))).2.choose_spec
        have h4 : H.Adj y (P.f 4) := (mem_filter.mp (hS.symm ▸ (by decide : 4 ∈ ({2, 4, 6} : Finset ℕ)))).2.choose_spec
        have h6 : H.Adj y (P.f 6) := (mem_filter.mp (hS.symm ▸ (by decide : 6 ∈ ({2, 4, 6} : Finset ℕ)))).2.choose_spec
        exact hk7_135 P.reverse y hy_rev h6 h4 h2

private lemma fin4_cover_pair_h5 :
    ∀ S0 S1 S2 : Finset (Fin 4),
      S0 ∪ S1 ∪ S2 = Finset.univ →
      6 ≤ S0.card + S1.card + S2.card →
      ((Finset.univ : Finset (Fin 4)).filter (fun m =>
        (if m ∈ S0 then 1 else 0) + (if m ∈ S1 then 1 else 0) + (if m ∈ S2 then 1 else 0) ≤ 1)).card ≤ 2 →
      S0 ∪ S1 = Finset.univ ∨ S0 ∪ S2 = Finset.univ ∨ S1 ∪ S2 = Finset.univ := by
  decide

/-- **Helper 6**: Every 8-vertex `C` with `1 ≤ |Zb| ≤ 3`, `1 ≤ |Ub| ≤ 3`, and `deg_C(v) ≥ 5 - [v ∈ Zb] - [v ∈ Ub]`
    admits `Db ⊆ insert u C` (`u ∈ Db`, `(Db ∩ Zb).Nonempty`, `Db.card ≤ 4`, `IsConnectedSet G Db`) dominating `C`. -/
lemma eight_cds_zu_le4_s5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) (C Zb : Finset V) (huC : u ∉ C) (hC8 : C.card = 8)
    (hZb_sub : Zb ⊆ C) (hZb_ne : Zb.Nonempty) (hZb_le3 : Zb.card ≤ 3)
    (hUb_ne : (G.neighborFinset u ∩ C).Nonempty)
    (hdegC : ∀ v ∈ C, 5 ≤ (G.neighborFinset v ∩ C).card + (if v ∈ Zb then 1 else 0) +
      (if v ∈ G.neighborFinset u ∩ C then 1 else 0)) :
    ∃ Db ⊆ insert u C, u ∈ Db ∧ (Db ∩ Zb).Nonempty ∧ Db.card ≤ 4 ∧ IsConnectedSet G Db ∧
      ∀ v ∈ C, v ∈ Db ∨ ∃ d ∈ Db, G.Adj d v := by
  classical
  let Ub := G.neighborFinset u ∩ C
  have hUb_sub : Ub ⊆ C := inter_subset_right
  have hU_adj : ∀ x ∈ Ub, G.Adj u x := fun x hx => (G.mem_neighborFinset u x).mp (mem_inter.mp hx).1
  have hC_deg3 : ∀ v ∈ C, 3 ≤ (G.neighborFinset v ∩ C).card := fun v hv => by
    have := hdegC v hv; split_ifs at this <;> omega
  by_cases hZU : (Zb ∩ Ub).Nonempty
  · obtain ⟨w0, hw0⟩ := hZU
    have hw0Z : w0 ∈ Zb := (mem_inter.mp hw0).1
    have hw0U : w0 ∈ Ub := (mem_inter.mp hw0).2
    have hw0C : w0 ∈ C := hZb_sub hw0Z
    let Nw0 := G.neighborFinset w0 ∩ C
    let R := (Nw0 ∪ Ub).erase w0
    let M := C \ insert w0 R
    have hR_sub : R ⊆ C := fun x hx => by
      rcases mem_union.mp (mem_erase.mp hx).2 with h | h
      · exact (mem_inter.mp h).2
      · exact hUb_sub h
    have hw0_nR : w0 ∉ R := notMem_erase _ _
    have hR_conn : ∀ x ∈ R, G.Adj w0 x ∨ G.Adj u x := fun x hx => by
      rcases mem_union.mp (mem_erase.mp hx).2 with h | h
      · exact Or.inl ((G.mem_neighborFinset w0 x).mp (mem_inter.mp h).1)
      · exact Or.inr (hU_adj x h)
    have h_dom_w0 : ∀ v ∈ insert w0 R, v ∈ ({u, w0} : Finset V) ∨
        ∃ d ∈ ({u, w0} : Finset V), G.Adj d v := fun v hv => by
      rcases mem_insert.mp hv with rfl | hvR
      · exact Or.inl (mem_insert_of_mem (mem_singleton_self _))
      · rcases hR_conn v hvR with h | h
        · exact Or.inr ⟨w0, mem_insert_of_mem (mem_singleton_self _), h⟩
        · exact Or.inr ⟨u, mem_insert_self _ _, h⟩
    have hNw0_3 : 3 ≤ Nw0.card := hC_deg3 w0 hw0C
    have hR_ge3 : 3 ≤ R.card := by
      have hsub : Nw0 ⊆ R := fun x hx => mem_erase.mpr
        ⟨(G.ne_of_adj ((G.mem_neighborFinset w0 x).mp (mem_inter.mp hx).1)).symm, mem_union_left _ hx⟩
      exact hNw0_3.trans (card_le_card hsub)
    have hM_card : M.card + R.card + 1 = 8 := by
      have h1 := card_sdiff_of_subset (insert_subset hw0C hR_sub)
      change M.card = C.card - (insert w0 R).card at h1
      rw [card_insert_of_notMem hw0_nR, hC8] at h1
      have hle := card_le_card (insert_subset hw0C hR_sub)
      rw [card_insert_of_notMem hw0_nR, hC8] at hle; omega
    have hm_nU : ∀ m ∈ M, m ∉ Ub := fun m hm hmu =>
      (mem_sdiff.mp hm).2 (mem_insert_of_mem (mem_erase.mpr
        ⟨fun h => (mem_sdiff.mp hm).2 (h ▸ mem_insert_self _ _), mem_union_right _ hmu⟩))
    have hm_deg4 : ∀ m ∈ M, 4 ≤ (G.neighborFinset m ∩ C).card := fun m hm => by
      have hmC := (mem_sdiff.mp hm).1
      have := hdegC m hmC; rw [if_neg (hm_nU m hm)] at this; split_ifs at this <;> omega
    have hm_to_R : ∀ m ∈ M, ∀ t ∈ G.neighborFinset m ∩ C, t ∈ M.erase m ∨ t ∈ R := fun m hm t ht => by
      have htC := (mem_inter.mp ht).2
      have htm : t ≠ m := (G.ne_of_adj ((G.mem_neighborFinset m t).mp (mem_inter.mp ht).1)).symm
      by_cases htR : t ∈ R
      · exact Or.inr htR
      · refine Or.inl (mem_erase.mpr ⟨htm, mem_sdiff.mpr ⟨htC, fun h => ?_⟩⟩)
        rcases mem_insert.mp h with heq | h'
        · have hm0 : G.Adj m w0 := heq ▸ (G.mem_neighborFinset m t).mp (mem_inter.mp ht).1
          exact (mem_sdiff.mp hm).2 (mem_insert_of_mem (mem_erase.mpr
            ⟨G.ne_of_adj hm0, mem_union_left _ (mem_inter.mpr ⟨(G.mem_neighborFinset w0 m).mpr hm0.symm, (mem_sdiff.mp hm).1⟩)⟩))
        · exact htR h'
    have h_conn_R : ∀ T : Finset V, T ⊆ R → IsConnectedSet G (T ∪ {u, w0}) := fun T => by
      induction T using Finset.induction with
      | empty =>
        intro _; simpa using isConnectedSet_insert_of_adj G (isConnectedSet_singleton G w0)
          (mem_singleton_self w0) (hU_adj w0 hw0U)
      | @insert a T' haT' ih =>
        intro hsub
        rw [insert_union]
        have haR : a ∈ R := hsub (mem_insert_self _ _)
        have hconn' := ih (fun x hx => hsub (mem_insert_of_mem hx))
        rcases hR_conn a haR with ha_w0 | ha_u
        · exact isConnectedSet_insert_of_adj G hconn' (mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))) ha_w0.symm
        · exact isConnectedSet_insert_of_adj G hconn' (mem_union_right _ (mem_insert_self _ _)) ha_u.symm
    have h_build2 : ∀ (S : Finset V), S ⊆ R → S.card ≤ 2 →
        (∀ m ∈ M, ∃ x ∈ S, G.Adj x m) →
        ∃ Db ⊆ insert u C, u ∈ Db ∧ (Db ∩ Zb).Nonempty ∧ Db.card ≤ 4 ∧ IsConnectedSet G Db ∧
          ∀ v ∈ C, v ∈ Db ∨ ∃ d ∈ Db, G.Adj d v := fun S hSR hS2 hSdom => by
      let Db := S ∪ ({u, w0} : Finset V)
      have hDb_sub : Db ⊆ insert u C := union_subset (hSR.trans (fun x hx => mem_insert_of_mem (hR_sub hx)))
        (insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr (mem_insert_of_mem hw0C)))
      have hDb_u : u ∈ Db := mem_union_right _ (mem_insert_self _ _)
      have hDb_Z : (Db ∩ Zb).Nonempty := ⟨w0, mem_inter.mpr ⟨mem_union_right _ (mem_insert_of_mem (mem_singleton_self _)), hw0Z⟩⟩
      have hDb_card : Db.card ≤ 4 :=
        (card_union_le _ _).trans (by
          have h2 : ({u, w0} : Finset V).card ≤ 2 := (card_insert_le _ _).trans (Nat.succ_le_succ (card_singleton _).le)
          omega)
      have hDb_dom : ∀ v ∈ C, v ∈ Db ∨ ∃ d ∈ Db, G.Adj d v := fun v hv => by
        by_cases hvM : v ∈ M
        · obtain ⟨x, hxS, hxv⟩ := hSdom v hvM
          exact Or.inr ⟨x, mem_union_left _ hxS, hxv⟩
        · have hvR : v ∈ insert w0 R := by by_contra hnt; exact hvM (mem_sdiff.mpr ⟨hv, hnt⟩)
          rcases h_dom_w0 v hvR with hv2 | ⟨d, hd2, hdv⟩
          · exact Or.inl (mem_union_right _ hv2)
          · exact Or.inr ⟨d, mem_union_right _ hd2, hdv⟩
      exact ⟨Db, hDb_sub, hDb_u, hDb_Z, hDb_card, h_conn_R S hSR, hDb_dom⟩
    by_cases hM0 : M.card = 0
    · have hMe : ∀ m ∈ M, ∃ x ∈ (∅ : Finset V), G.Adj x m := fun m hm => by
        rw [card_eq_zero.mp hM0] at hm; simp at hm
      exact h_build2 ∅ (empty_subset _) (by simp) hMe
    · by_cases hM1 : M.card = 1
      · obtain ⟨m, hm_eq⟩ := card_eq_one.mp hM1
        have hmM : m ∈ M := hm_eq ▸ mem_singleton_self m
        have h_non : (G.neighborFinset m ∩ R).Nonempty := by
          have hsub : G.neighborFinset m ∩ C ⊆ R := fun t ht => by
            rcases hm_to_R m hmM t ht with h1 | h2
            · have htM := (mem_erase.mp h1).2; rw [hm_eq, mem_singleton] at htM
              exact absurd htM (mem_erase.mp h1).1
            · exact h2
          have := (hm_deg4 m hmM).trans (card_le_card (fun t ht => mem_inter.mpr
            ⟨(mem_inter.mp ht).1, hsub ht⟩ : G.neighborFinset m ∩ C ⊆ G.neighborFinset m ∩ R))
          exact card_pos.mp (by omega)
        obtain ⟨x, hx⟩ := h_non
        exact h_build2 {x} (singleton_subset_iff.mpr (mem_inter.mp hx).2) (by simp) fun m' hm' => by
          rw [hm_eq, mem_singleton] at hm'; rw [hm']
          exact ⟨x, mem_singleton_self x, ((G.mem_neighborFinset m x).mp (mem_inter.mp hx).1).symm⟩
      · by_cases hM2 : M.card = 2
        · obtain ⟨m1, m2, hm12, hm_eq⟩ := card_eq_two.mp hM2
          have hm1M : m1 ∈ M := hm_eq ▸ mem_insert_self m1 {m2}
          have hm2M : m2 ∈ M := hm_eq ▸ mem_insert_of_mem (mem_singleton_self m2)
          have hNm_R : ∀ m ∈ M, 3 ≤ (G.neighborFinset m ∩ R).card := fun m hm => by
            have hsub : G.neighborFinset m ∩ C ⊆ M.erase m ∪ (G.neighborFinset m ∩ R) := fun t ht => by
              rcases hm_to_R m hm t ht with h1 | h2
              · exact mem_union_left _ h1
              · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, h2⟩)
            have h1 := (card_le_card hsub).trans (card_union_le _ _)
            rw [card_erase_of_mem hm, hM2] at h1; have := hm_deg4 m hm; omega
          have hinter : (G.neighborFinset m1 ∩ R ∩ (G.neighborFinset m2 ∩ R)).Nonempty := by
            have h1 := card_union_add_card_inter (G.neighborFinset m1 ∩ R) (G.neighborFinset m2 ∩ R)
            have h2 := card_le_card (union_subset inter_subset_right inter_subset_right :
              G.neighborFinset m1 ∩ R ∪ G.neighborFinset m2 ∩ R ⊆ R)
            have h3 := hNm_R m1 hm1M; have h4 := hNm_R m2 hm2M
            exact card_pos.mp (by omega)
          obtain ⟨x, hx⟩ := hinter
          have hxR := (mem_inter.mp (mem_inter.mp hx).1).2
          have hx1 : G.Adj x m1 := ((G.mem_neighborFinset m1 x).mp (mem_inter.mp (mem_inter.mp hx).1).1).symm
          have hx2 : G.Adj x m2 := ((G.mem_neighborFinset m2 x).mp (mem_inter.mp (mem_inter.mp hx).2).1).symm
          exact h_build2 {x} (singleton_subset_iff.mpr hxR) (by simp) fun m' hm' => by
            rw [hm_eq] at hm'; rcases mem_insert.mp hm' with hm'1 | hm'2
            · rw [hm'1]; exact ⟨x, mem_singleton_self x, hx1⟩
            · rw [mem_singleton.mp hm'2]; exact ⟨x, mem_singleton_self x, hx2⟩
        · by_cases hM3 : M.card = 3
          · have hR4 : R.card = 4 := by omega
            have hNm_R : ∀ m ∈ M, 2 ≤ (G.neighborFinset m ∩ R).card := fun m hm => by
              have hsub : G.neighborFinset m ∩ C ⊆ M.erase m ∪ (G.neighborFinset m ∩ R) := fun t ht => by
                rcases hm_to_R m hm t ht with h1 | h2
                · exact mem_union_left _ h1
                · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, h2⟩)
              have h1 := (card_le_card hsub).trans (card_union_le _ _)
              rw [card_erase_of_mem hm, hM3] at h1; have := hm_deg4 m hm; omega
            have hsum : (∑ x ∈ R, (G.neighborFinset x ∩ M).card) = ∑ m ∈ M, (G.neighborFinset m ∩ R).card := by
              have hL : (∑ x ∈ R, (G.neighborFinset x ∩ M).card) =
                  ∑ x ∈ R, ∑ m ∈ M, if G.Adj x m then 1 else 0 := Finset.sum_congr rfl fun x _ => by
                rw [show G.neighborFinset x ∩ M = M.filter (fun m => G.Adj x m) from by
                  ext m; simp [mem_inter, mem_filter, G.mem_neighborFinset, and_comm]]
                rw [Finset.card_filter]
              have hR' : (∑ m ∈ M, (G.neighborFinset m ∩ R).card) =
                  ∑ m ∈ M, ∑ x ∈ R, if G.Adj x m then 1 else 0 := Finset.sum_congr rfl fun m _ => by
                rw [show G.neighborFinset m ∩ R = R.filter (fun x => G.Adj x m) from by
                  ext x; simp [mem_inter, mem_filter, G.mem_neighborFinset, and_comm, adj_comm]]
                rw [Finset.card_filter]
              rw [hL, hR', Finset.sum_comm]
            have hsum6 : 6 ≤ ∑ x ∈ R, (G.neighborFinset x ∩ M).card := by
              rw [hsum]; have := Finset.sum_le_sum (s := M) (fun m hm => hNm_R m hm)
              simp only [Finset.sum_const, smul_eq_mul, hM3] at this; omega
            have hex_x1 : ∃ x1 ∈ R, 2 ≤ (G.neighborFinset x1 ∩ M).card := by
              by_contra hall; push Not at hall
              have h1 := Finset.sum_le_sum (s := R) (fun x hx => Nat.lt_succ_iff.mp (hall x hx))
              simp only [Finset.sum_const, smul_eq_mul, hR4] at h1; omega
            obtain ⟨x1, hx1R, hx1_2⟩ := hex_x1
            let Mrem := M \ (G.neighborFinset x1 ∩ M)
            have hMrem_1 : Mrem.card ≤ 1 := by
              have h1 := card_sdiff_of_subset (inter_subset_right : G.neighborFinset x1 ∩ M ⊆ M)
              change Mrem.card = M.card - (G.neighborFinset x1 ∩ M).card at h1
              omega
            by_cases hMrem0 : Mrem.card = 0
            · exact h_build2 {x1} (singleton_subset_iff.mpr hx1R) (by simp) fun m hm => by
                have hm1 : m ∈ G.neighborFinset x1 ∩ M := by
                  by_contra hnt; have : m ∈ Mrem := mem_sdiff.mpr ⟨hm, hnt⟩
                  rw [card_eq_zero.mp hMrem0] at this; simp at this
                exact ⟨x1, mem_singleton_self x1, (G.mem_neighborFinset x1 m).mp (mem_inter.mp hm1).1⟩
            · obtain ⟨m3, hm3_eq⟩ := card_eq_one.mp (by omega : Mrem.card = 1)
              have hm3M : m3 ∈ M := (mem_sdiff.mp (hm3_eq ▸ mem_singleton_self m3)).1
              obtain ⟨x2, hx2⟩ := card_pos.mp (by have := hNm_R m3 hm3M; omega : 0 < (G.neighborFinset m3 ∩ R).card)
              have hx2R := (mem_inter.mp hx2).2
              exact h_build2 {x1, x2} (insert_subset hx1R (singleton_subset_iff.mpr hx2R))
                ((card_insert_le _ _).trans (Nat.succ_le_succ (card_singleton _).le)) fun m hm => by
                  by_cases hm_x1 : m ∈ G.neighborFinset x1 ∩ M
                  · exact ⟨x1, mem_insert_self _ _, (G.mem_neighborFinset x1 m).mp (mem_inter.mp hm_x1).1⟩
                  · have hm_eq3 : m = m3 := by
                      have : m ∈ Mrem := mem_sdiff.mpr ⟨hm, hm_x1⟩
                      rwa [hm3_eq, mem_singleton] at this
                    rw [hm_eq3]
                    exact ⟨x2, mem_insert_of_mem (mem_singleton_self x2), ((G.mem_neighborFinset m3 x2).mp (mem_inter.mp hx2).1).symm⟩
          · have hM4 : M.card = 4 := by omega
            have hR3 : R.card = 3 := by omega
            obtain ⟨r0, r1, r2, hr01, hr02, hr12, hR_eq⟩ := card_eq_three.mp hR3
            let eM := M.equivFin.trans (Fin.castOrderIso hM4).toEquiv
            let S_of : V → Finset (Fin 4) := fun r => Finset.univ.filter (fun j : Fin 4 => G.Adj r (eM.symm j).1)
            have hm_in_M : ∀ j : Fin 4, (eM.symm j).1 ∈ M := fun j => (eM.symm j).2
            have hm_deg5 : ∀ m ∈ M \ Zb, 5 ≤ (G.neighborFinset m ∩ C).card := fun m hm => by
              have hmM := (mem_sdiff.mp hm).1; have hmZ := (mem_sdiff.mp hm).2
              have := hdegC m (mem_sdiff.mp hmM).1; rw [if_neg hmZ, if_neg (hm_nU m hmM)] at this; omega
            have h_edge_count : ∀ m ∈ M, 1 ≤ (G.neighborFinset m ∩ R).card ∧
                (m ∉ Zb → 2 ≤ (G.neighborFinset m ∩ R).card) := fun m hm => by
              have hsub : G.neighborFinset m ∩ C ⊆ M.erase m ∪ (G.neighborFinset m ∩ R) := fun t ht => by
                rcases hm_to_R m hm t ht with h1 | h2
                · exact mem_union_left _ h1
                · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, h2⟩)
              have h1 := (card_le_card hsub).trans (card_union_le _ _)
              rw [card_erase_of_mem hm, hM4] at h1
              refine ⟨by have := hm_deg4 m hm; omega, fun hmZ => by
                have := hm_deg5 m (mem_sdiff.mpr ⟨hm, hmZ⟩); omega⟩
            have hM_noZ_ge2 : 2 ≤ (M \ Zb).card := by
              have hw0_nM : w0 ∉ M := fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)
              have hsub : M ∩ Zb ⊆ Zb.erase w0 := fun x hx =>
                mem_erase.mpr ⟨fun h => hw0_nM (h ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩
              have h1 : (M ∩ Zb).card ≤ Zb.card - 1 := (card_le_card hsub).trans (by rw [card_erase_of_mem hw0Z])
              have h2 := card_sdiff_add_card_inter M Zb
              omega
            have h_cover : S_of r0 ∪ S_of r1 ∪ S_of r2 = Finset.univ := by
              ext j; simp only [S_of, mem_union, mem_filter, mem_univ, true_and, iff_true]
              have hm := hm_in_M j
              obtain ⟨x, hx⟩ := card_pos.mp (by have := (h_edge_count _ hm).1; omega : 0 < (G.neighborFinset (eM.symm j).1 ∩ R).card)
              have hxR := (mem_inter.mp hx).2
              have hadj : G.Adj x (eM.symm j).1 := ((G.mem_neighborFinset _ _).mp (mem_inter.mp hx).1).symm
              rw [hR_eq] at hxR; rcases mem_insert.mp hxR with hxr0 | hx1
              · rw [hxr0] at hadj; exact Or.inl (Or.inl hadj)
              · rcases mem_insert.mp hx1 with hxr1 | hx2
                · rw [hxr1] at hadj; exact Or.inl (Or.inr hadj)
                · rw [mem_singleton.mp hx2] at hadj; exact Or.inr hadj
            have h_deg_S : ∀ j : Fin 4, (G.neighborFinset (eM.symm j).1 ∩ R).card =
                (if j ∈ S_of r0 then 1 else 0) + (if j ∈ S_of r1 then 1 else 0) + (if j ∈ S_of r2 then 1 else 0) := fun j => by
              have hr_adj : ∀ r, (j ∈ S_of r ↔ r ∈ G.neighborFinset (eM.symm j).1) := fun r => by
                simp only [S_of, mem_filter, mem_univ, true_and, G.mem_neighborFinset]; exact adj_comm G r (eM.symm j).1
              have h_filt : G.neighborFinset (eM.symm j).1 ∩ R =
                  R.filter (fun r => r ∈ G.neighborFinset (eM.symm j).1) := by ext r; simp [and_comm]
              rw [h_filt, hR_eq, filter_insert, filter_insert, filter_singleton]
              simp only [hr_adj r0, hr_adj r1, hr_adj r2]
              by_cases h0 : r0 ∈ G.neighborFinset (eM.symm j).1 <;>
              by_cases h1 : r1 ∈ G.neighborFinset (eM.symm j).1 <;>
              by_cases h2 : r2 ∈ G.neighborFinset (eM.symm j).1 <;>
              simp [h0, h1, h2, hr01, hr02, hr12]
            have h_sum_ge6 : 6 ≤ (S_of r0).card + (S_of r1).card + (S_of r2).card := by
              have hsb : ∀ S : Finset (Fin 4), ∑ j : Fin 4, (if j ∈ S then 1 else 0) = S.card := fun S => by
                rw [← Finset.card_filter]; congr 1; ext j; simp
              have h_eq : (S_of r0).card + (S_of r1).card + (S_of r2).card =
                  ∑ j : Fin 4, ((if j ∈ S_of r0 then 1 else 0) + (if j ∈ S_of r1 then 1 else 0) + (if j ∈ S_of r2 then 1 else 0)) := by
                simp only [Finset.sum_add_distrib, hsb]
              rw [h_eq]
              have hsum' : ∑ j : Fin 4, (G.neighborFinset (eM.symm j).1 ∩ R).card ≥ 6 := by
                have h_bij : (∑ j : Fin 4, (G.neighborFinset (eM.symm j).1 ∩ R).card) =
                    ∑ m ∈ M, (G.neighborFinset m ∩ R).card := by
                  refine Finset.sum_bij (fun j _ => (eM.symm j).1) ?_ ?_ ?_ ?_
                  · intro j _; exact (eM.symm j).2
                  · intro a _ b _ hab; exact eM.symm.injective (Subtype.ext hab)
                  · intro m hm; exact ⟨eM ⟨m, hm⟩, mem_univ _, by simp⟩
                  · intro j _; rfl
                rw [h_bij]
                have hsplit : ∑ m ∈ M \ (M ∩ Zb), (G.neighborFinset m ∩ R).card +
                    ∑ m ∈ M ∩ Zb, (G.neighborFinset m ∩ R).card =
                    ∑ m ∈ M, (G.neighborFinset m ∩ R).card := Finset.sum_sdiff inter_subset_left
                have hMZ : M \ (M ∩ Zb) = M \ Zb := by ext x; simp [mem_sdiff, mem_inter]
                rw [hMZ] at hsplit
                have h1 := Finset.sum_le_sum (s := M \ Zb) (fun m hm => (h_edge_count m (mem_sdiff.mp hm).1).2 (mem_sdiff.mp hm).2)
                have h2 := Finset.sum_le_sum (s := M ∩ Zb) (fun m hm => (h_edge_count m (mem_inter.mp hm).1).1)
                simp only [Finset.sum_const, smul_eq_mul] at h1 h2
                have h3 : (M \ Zb).card + (M ∩ Zb).card = 4 := by rw [card_sdiff_add_card_inter, hM4]
                omega
              refine le_trans hsum' (Finset.sum_le_sum fun j _ => ?_); rw [h_deg_S j]
            have h_le2 : ((Finset.univ : Finset (Fin 4)).filter (fun j =>
                (if j ∈ S_of r0 then 1 else 0) + (if j ∈ S_of r1 then 1 else 0) + (if j ∈ S_of r2 then 1 else 0) ≤ 1)).card ≤ 2 := by
              let F := (Finset.univ : Finset (Fin 4)).filter (fun j =>
                (if j ∈ S_of r0 then 1 else 0) + (if j ∈ S_of r1 then 1 else 0) + (if j ∈ S_of r2 then 1 else 0) ≤ 1)
              have hsub : F.image (fun j => (eM.symm j).1) ⊆ M ∩ Zb := fun m hm => by
                obtain ⟨j, hjF, rfl⟩ := mem_image.mp hm
                have hjle := (mem_filter.mp hjF).2
                have hmM := hm_in_M j
                refine mem_inter.mpr ⟨hmM, by_contra fun hmZ => ?_⟩
                have h2 := (h_edge_count _ hmM).2 hmZ
                rw [h_deg_S j] at h2; omega
              have h1 := card_le_card hsub
              rw [card_image_of_injective _ (fun a b h => eM.symm.injective (Subtype.ext h))] at h1
              have h3 : (M \ Zb).card + (M ∩ Zb).card = 4 := by rw [card_sdiff_add_card_inter, hM4]
              change F.card ≤ 2; omega
            have hr_mem : ∀ r, r ∈ R → r = r0 ∨ r = r1 ∨ r = r2 := fun r hr => by
              rw [hR_eq] at hr; rcases mem_insert.mp hr with rfl | h1
              · exact Or.inl rfl
              · rcases mem_insert.mp h1 with rfl | h2
                · exact Or.inr (Or.inl rfl)
                · rw [mem_singleton.mp h2]; exact Or.inr (Or.inr rfl)
            have hpair_done : ∀ a b, a ∈ R → b ∈ R → S_of a ∪ S_of b = Finset.univ →
                ∃ Db ⊆ insert u C, u ∈ Db ∧ (Db ∩ Zb).Nonempty ∧ Db.card ≤ 4 ∧ IsConnectedSet G Db ∧
                  ∀ v ∈ C, v ∈ Db ∨ ∃ d ∈ Db, G.Adj d v := fun a b haR hbR hcov =>
              h_build2 {a, b} (insert_subset haR (singleton_subset_iff.mpr hbR))
                ((card_insert_le _ _).trans (Nat.succ_le_succ (card_singleton _).le)) fun m hm => by
                  let j := eM ⟨m, hm⟩
                  have hj : j ∈ S_of a ∪ S_of b := hcov ▸ mem_univ j
                  have hjm : (eM.symm j).1 = m := congrArg Subtype.val (eM.symm_apply_apply ⟨m, hm⟩)
                  rcases mem_union.mp hj with hj1 | hj2
                  · exact ⟨a, mem_insert_self _ _, hjm ▸ (mem_filter.mp hj1).2⟩
                  · exact ⟨b, mem_insert_of_mem (mem_singleton_self b), hjm ▸ (mem_filter.mp hj2).2⟩
            rcases fin4_cover_pair_h5 (S_of r0) (S_of r1) (S_of r2) h_cover h_sum_ge6 h_le2 with h | h | h
            · exact hpair_done r0 r1 (by rw [hR_eq]; exact mem_insert_self _ _) (by rw [hR_eq]; exact mem_insert_of_mem (mem_insert_self _ _)) h
            · exact hpair_done r0 r2 (by rw [hR_eq]; exact mem_insert_self _ _) (by rw [hR_eq]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))) h
            · exact hpair_done r1 r2 (by rw [hR_eq]; exact mem_insert_of_mem (mem_insert_self _ _)) (by rw [hR_eq]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))) h
  · -- Case B: `Zb ∩ Ub = ∅`
    have hdisj : Disjoint Zb Ub := Finset.disjoint_left.mpr fun w hwZ hwU => hZU ⟨w, mem_inter.mpr ⟨hwZ, hwU⟩⟩
    have hC_deg4 : ∀ v ∈ C, 4 ≤ (G.neighborFinset v ∩ C).card := fun v hv => by
      have := hdegC v hv
      by_cases hvZ : v ∈ Zb
      · have hvU : v ∉ Ub := Finset.disjoint_left.mp hdisj hvZ
        change v ∉ G.neighborFinset u ∩ C at hvU
        simp only [hvZ, hvU, ↓reduceIte] at this; omega
      · split_ifs at this <;> omega
    have hC_deg5 : ∀ v ∈ C \ (Zb ∪ Ub), 5 ≤ (G.neighborFinset v ∩ C).card := fun v hv => by
      have hvC := (mem_sdiff.mp hv).1; have hvn := (mem_sdiff.mp hv).2
      have hvZ : v ∉ Zb := fun h => hvn (mem_union_left _ h)
      have hvU : v ∉ Ub := fun h => hvn (mem_union_right _ h)
      change v ∉ G.neighborFinset u ∩ C at hvU
      have := hdegC v hvC; simp only [hvZ, hvU, ↓reduceIte] at this; omega
    by_cases hex_adj : ∃ a ∈ Ub, ∃ z0 ∈ Zb, G.Adj a z0
    · obtain ⟨a, haU, z0, hz0Z, haz⟩ := hex_adj
      have haC := hUb_sub haU; have hz0C := hZb_sub hz0Z
      have haz_ne : a ≠ z0 := G.ne_of_adj haz
      let Na := G.neighborFinset a ∩ C
      let Nz := G.neighborFinset z0 ∩ C
      let R := (Na ∪ Nz ∪ Ub) \ {a, z0}
      let M := C \ ({a, z0} ∪ R)
      have hR_sub : R ⊆ C := fun x hx => by
        rcases mem_union.mp (mem_sdiff.mp hx).1 with h1 | h2
        · rcases mem_union.mp h1 with h | h
          · exact (mem_inter.mp h).2
          · exact (mem_inter.mp h).2
        · exact hUb_sub h2
      have ha_nR : a ∉ R := fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)
      have hz0_nR : z0 ∉ R := fun h => (mem_sdiff.mp h).2 (mem_insert_of_mem (mem_singleton_self _))
      have hR_ge3 : 3 ≤ R.card := by
        have hsub : Na.erase z0 ⊆ R := fun x hx => mem_sdiff.mpr
          ⟨mem_union_left _ (mem_union_left _ (mem_erase.mp hx).2), fun h => by
            rcases mem_insert.mp h with hxa | hx'
            · rw [hxa] at hx; exact G.loopless.irrefl a ((G.mem_neighborFinset a a).mp (mem_inter.mp (mem_erase.mp hx).2).1)
            · exact (mem_erase.mp hx).1 (mem_singleton.mp hx')⟩
        have hz0Na : z0 ∈ Na := mem_inter.mpr ⟨(G.mem_neighborFinset a z0).mpr haz, hz0C⟩
        have h1 := card_le_card hsub; rw [card_erase_of_mem hz0Na] at h1
        have h2 := hC_deg4 a haC; change 4 ≤ Na.card at h2; omega
      have hM_card : M.card + R.card + 2 = 8 := by
        have hdj1 : Disjoint ({a, z0} : Finset V) R := Finset.disjoint_left.mpr fun x hx1 hx2 => (mem_sdiff.mp hx2).2 hx1
        have hsub : ({a, z0} : Finset V) ∪ R ⊆ C := union_subset (insert_subset haC (singleton_subset_iff.mpr hz0C)) hR_sub
        have h1 := card_sdiff_of_subset hsub; have hle := card_le_card hsub
        change M.card = C.card - (({a, z0} : Finset V) ∪ R).card at h1
        rw [card_union_of_disjoint hdj1, card_insert_of_notMem (by simp [haz_ne]), card_singleton, hC8] at h1 hle
        omega
      have h_conn_az : IsConnectedSet G ({u, a, z0} : Finset V) :=
        isConnectedSet_insert_of_adj G
          (isConnectedSet_insert_of_adj G (isConnectedSet_singleton G z0) (mem_singleton_self z0) haz)
          (mem_insert_self a _) (hU_adj a haU)
      have h_build_az : ∀ (S : Finset V), S ⊆ R → S.card ≤ 1 →
          (∀ m ∈ M, m ∈ S ∨ ∃ x ∈ S, G.Adj x m) →
          ∃ Db ⊆ insert u C, u ∈ Db ∧ (Db ∩ Zb).Nonempty ∧ Db.card ≤ 4 ∧ IsConnectedSet G Db ∧
            ∀ v ∈ C, v ∈ Db ∨ ∃ d ∈ Db, G.Adj d v := fun S hSR hS1 hSdom => by
        let Db := S ∪ ({u, a, z0} : Finset V)
        have hDb_sub : Db ⊆ insert u C := union_subset (hSR.trans (fun x hx => mem_insert_of_mem (hR_sub hx)))
          (insert_subset (mem_insert_self _ _) (insert_subset (mem_insert_of_mem haC) (singleton_subset_iff.mpr (mem_insert_of_mem hz0C))))
        have hDb_card : Db.card ≤ 4 := (card_union_le _ _).trans (by
          have h3 : ({u, a, z0} : Finset V).card ≤ 3 :=
            (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ (card_singleton _).le)))
          omega)
        have hDb_conn : IsConnectedSet G Db := by
          by_cases hSe : S = ∅
          · subst hSe; simpa [Db] using h_conn_az
          · obtain ⟨x, hx⟩ := card_eq_one.mp (by have := card_pos.mpr (nonempty_iff_ne_empty.mpr hSe); omega : S.card = 1)
            subst hx
            have hxR : x ∈ R := hSR (mem_singleton_self x)
            have hux_or : G.Adj a x ∨ G.Adj z0 x ∨ G.Adj u x := by
              rcases mem_union.mp (mem_sdiff.mp hxR).1 with h1 | h2
              · rcases mem_union.mp h1 with h | h
                · exact Or.inl ((G.mem_neighborFinset a x).mp (mem_inter.mp h).1)
                · exact Or.inr (Or.inl ((G.mem_neighborFinset z0 x).mp (mem_inter.mp h).1))
              · exact Or.inr (Or.inr (hU_adj x h2))
            dsimp only [Db]; rw [singleton_union]
            rcases hux_or with h | h | h
            · exact isConnectedSet_insert_of_adj G h_conn_az (mem_insert_of_mem (mem_insert_self _ _)) h.symm
            · exact isConnectedSet_insert_of_adj G h_conn_az (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))) h.symm
            · exact isConnectedSet_insert_of_adj G h_conn_az (mem_insert_self _ _) h.symm
        have hDb_dom : ∀ v ∈ C, v ∈ Db ∨ ∃ d ∈ Db, G.Adj d v := fun v hv => by
          by_cases hvM : v ∈ M
          · rcases hSdom v hvM with h1 | ⟨x, hxS, hxv⟩
            · exact Or.inl (mem_union_left _ h1)
            · exact Or.inr ⟨x, mem_union_left _ hxS, hxv⟩
          · have hvR : v ∈ ({a, z0} : Finset V) ∪ R := by by_contra hnt; exact hvM (mem_sdiff.mpr ⟨hv, hnt⟩)
            rcases mem_union.mp hvR with hv2 | hvR'
            · rcases mem_insert.mp hv2 with hva | hvz
              · rw [hva]; exact Or.inl (mem_union_right _ (mem_insert_of_mem (mem_insert_self _ _)))
              · rw [mem_singleton.mp hvz]; exact Or.inl (mem_union_right _ (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
            · rcases mem_union.mp (mem_sdiff.mp hvR').1 with h1 | h2
              · rcases mem_union.mp h1 with h | h
                · exact Or.inr ⟨a, mem_union_right _ (mem_insert_of_mem (mem_insert_self _ _)), (G.mem_neighborFinset a v).mp (mem_inter.mp h).1⟩
                · exact Or.inr ⟨z0, mem_union_right _ (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))), (G.mem_neighborFinset z0 v).mp (mem_inter.mp h).1⟩
              · exact Or.inr ⟨u, mem_union_right _ (mem_insert_self _ _), hU_adj v h2⟩
        exact ⟨Db, hDb_sub, mem_union_right _ (mem_insert_self _ _),
          ⟨z0, mem_inter.mpr ⟨mem_union_right _ (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))), hz0Z⟩⟩,
          hDb_card, hDb_conn, hDb_dom⟩
      have hm_to_R : ∀ m ∈ M, ∀ t ∈ G.neighborFinset m ∩ C, t ∈ M.erase m ∨ t ∈ R := fun m hm t ht => by
        have htC := (mem_inter.mp ht).2
        have htm : t ≠ m := (G.ne_of_adj ((G.mem_neighborFinset m t).mp (mem_inter.mp ht).1)).symm
        by_cases htR : t ∈ R
        · exact Or.inr htR
        · refine Or.inl (mem_erase.mpr ⟨htm, mem_sdiff.mpr ⟨htC, fun h => ?_⟩⟩)
          rcases mem_union.mp h with h2 | htR'
          · rcases mem_insert.mp h2 with hta | htz
            · rw [hta] at ht
              have hma : G.Adj a m := ((G.mem_neighborFinset m a).mp (mem_inter.mp ht).1).symm
              exact (mem_sdiff.mp hm).2 (mem_union_right _ (mem_sdiff.mpr ⟨mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨(G.mem_neighborFinset a m).mpr hma, (mem_sdiff.mp hm).1⟩)),
                fun h' => by rcases mem_insert.mp h' with heq | heq; exact G.loopless.irrefl a (heq ▸ hma); exact (mem_sdiff.mp hm).2 (mem_union_left _ (mem_insert_of_mem heq))⟩))
            · rw [mem_singleton.mp htz] at ht
              have hmz : G.Adj z0 m := ((G.mem_neighborFinset m z0).mp (mem_inter.mp ht).1).symm
              exact (mem_sdiff.mp hm).2 (mem_union_right _ (mem_sdiff.mpr ⟨mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨(G.mem_neighborFinset z0 m).mpr hmz, (mem_sdiff.mp hm).1⟩)),
                fun h' => by rcases mem_insert.mp h' with heq | heq; exact (mem_sdiff.mp hm).2 (mem_union_left _ (heq ▸ mem_insert_self _ _)); exact G.loopless.irrefl z0 (mem_singleton.mp heq ▸ hmz)⟩))
          · exact htR htR'
      by_cases hM0 : M.card = 0
      · exact h_build_az ∅ (empty_subset _) (by simp) fun m hm => by rw [card_eq_zero.mp hM0] at hm; simp at hm
      · by_cases hM1 : M.card = 1
        · obtain ⟨m, hm_eq⟩ := card_eq_one.mp hM1
          have hmM : m ∈ M := hm_eq ▸ mem_singleton_self m
          have hsub : G.neighborFinset m ∩ C ⊆ G.neighborFinset m ∩ R := fun t ht => by
            rcases hm_to_R m hmM t ht with h1 | h2
            · have htM := (mem_erase.mp h1).2; rw [hm_eq, mem_singleton] at htM; exact absurd htM (mem_erase.mp h1).1
            · exact mem_inter.mpr ⟨(mem_inter.mp ht).1, h2⟩
          obtain ⟨x, hx⟩ := card_pos.mp (by have := card_le_card hsub; have := hC_deg4 m (mem_sdiff.mp hmM).1; omega : 0 < (G.neighborFinset m ∩ R).card)
          exact h_build_az {x} (singleton_subset_iff.mpr (mem_inter.mp hx).2) (by simp) fun m' hm' => by
            rw [hm_eq, mem_singleton] at hm'; rw [hm']
            exact Or.inr ⟨x, mem_singleton_self x, ((G.mem_neighborFinset m x).mp (mem_inter.mp hx).1).symm⟩
        · by_cases hM2 : M.card = 2
          · obtain ⟨m1, m2, hm12, hm_eq⟩ := card_eq_two.mp hM2
            have hm1M : m1 ∈ M := hm_eq ▸ mem_insert_self m1 {m2}
            have hm2M : m2 ∈ M := hm_eq ▸ mem_insert_of_mem (mem_singleton_self m2)
            have hR4 : R.card = 4 := by omega
            have hNm_R : ∀ m ∈ M, 3 ≤ (G.neighborFinset m ∩ R).card := fun m hm => by
              have hsub : G.neighborFinset m ∩ C ⊆ M.erase m ∪ (G.neighborFinset m ∩ R) := fun t ht => by
                rcases hm_to_R m hm t ht with h1 | h2
                · exact mem_union_left _ h1
                · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, h2⟩)
              have h1 := (card_le_card hsub).trans (card_union_le _ _)
              rw [card_erase_of_mem hm, hM2] at h1; have := hC_deg4 m (mem_sdiff.mp hm).1; omega
            have hinter : (G.neighborFinset m1 ∩ R ∩ (G.neighborFinset m2 ∩ R)).Nonempty := by
              have h1 := card_union_add_card_inter (G.neighborFinset m1 ∩ R) (G.neighborFinset m2 ∩ R)
              have h2 := card_le_card (union_subset inter_subset_right inter_subset_right :
                G.neighborFinset m1 ∩ R ∪ G.neighborFinset m2 ∩ R ⊆ R)
              have h3 := hNm_R m1 hm1M; have h4 := hNm_R m2 hm2M; exact card_pos.mp (by omega)
            obtain ⟨x, hx⟩ := hinter
            exact h_build_az {x} (singleton_subset_iff.mpr (mem_inter.mp (mem_inter.mp hx).1).2) (by simp) fun m' hm' => by
              rw [hm_eq] at hm'; rcases mem_insert.mp hm' with hm'1 | hm'2
              · rw [hm'1]; exact Or.inr ⟨x, mem_singleton_self x, ((G.mem_neighborFinset m1 x).mp (mem_inter.mp (mem_inter.mp hx).1).1).symm⟩
              · rw [mem_singleton.mp hm'2]
                exact Or.inr ⟨x, mem_singleton_self x, ((G.mem_neighborFinset m2 x).mp (mem_inter.mp (mem_inter.mp hx).2).1).symm⟩
          · have hM3 : M.card = 3 := by omega
            have hR3 : R.card = 3 := by omega
            have hm_nU : ∀ m ∈ M, m ∉ Ub := fun m hm hmu =>
              (mem_sdiff.mp hm).2 (mem_union_right _ (mem_sdiff.mpr ⟨mem_union_right _ hmu, fun h => by
                rcases mem_insert.mp h with heq | heq
                · exact (mem_sdiff.mp hm).2 (mem_union_left _ (heq ▸ mem_insert_self _ _))
                · exact (mem_sdiff.mp hm).2 (mem_union_left _ (mem_insert_of_mem heq))⟩))
            have hMnZ_ne : (M \ Zb).Nonempty := by
              have hz0_nM : z0 ∉ M := fun h => (mem_sdiff.mp h).2 (mem_union_left _ (mem_insert_of_mem (mem_singleton_self _)))
              have hsub : M ∩ Zb ⊆ Zb.erase z0 := fun x hx =>
                mem_erase.mpr ⟨fun h => hz0_nM (h ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩
              have h1 : (M ∩ Zb).card ≤ Zb.card - 1 := (card_le_card hsub).trans (by rw [card_erase_of_mem hz0Z])
              have h2 := card_sdiff_add_card_inter M Zb
              exact card_pos.mp (by omega)
            obtain ⟨m1, hm1⟩ := hMnZ_ne
            have hm1M := (mem_sdiff.mp hm1).1
            have hm1_deg5 : 5 ≤ (G.neighborFinset m1 ∩ C).card :=
              hC_deg5 m1 (mem_sdiff.mpr ⟨(mem_sdiff.mp hm1M).1, fun h => by
                rcases mem_union.mp h with hZ | hU
                · exact (mem_sdiff.mp hm1).2 hZ
                · exact hm_nU m1 hm1M hU⟩)
            have hm1_allR : G.neighborFinset m1 ∩ R = R := eq_of_subset_of_card_le inter_subset_right (by
              have hsub : G.neighborFinset m1 ∩ C ⊆ M.erase m1 ∪ (G.neighborFinset m1 ∩ R) := fun t ht => by
                rcases hm_to_R m1 hm1M t ht with h1 | h2
                · exact mem_union_left _ h1
                · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, h2⟩)
              have h1 := (card_le_card hsub).trans (card_union_le _ _)
              rw [card_erase_of_mem hm1M, hM3] at h1; omega)
            obtain ⟨m2, m3, hm23, hm_er⟩ := card_eq_two.mp (by rw [card_erase_of_mem hm1M, hM3] : (M.erase m1).card = 2)
            have hm2M : m2 ∈ M := (mem_erase.mp (hm_er ▸ mem_insert_self m2 {m3})).2
            have hm3M : m3 ∈ M := (mem_erase.mp (hm_er ▸ mem_insert_of_mem (mem_singleton_self m3))).2
            have hNm_R : ∀ m ∈ M, 2 ≤ (G.neighborFinset m ∩ R).card := fun m hm => by
              have hsub : G.neighborFinset m ∩ C ⊆ M.erase m ∪ (G.neighborFinset m ∩ R) := fun t ht => by
                rcases hm_to_R m hm t ht with h1 | h2
                · exact mem_union_left _ h1
                · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, h2⟩)
              have h1 := (card_le_card hsub).trans (card_union_le _ _)
              rw [card_erase_of_mem hm, hM3] at h1; have := hC_deg4 m (mem_sdiff.mp hm).1; omega
            have hinter : (G.neighborFinset m2 ∩ R ∩ (G.neighborFinset m3 ∩ R)).Nonempty := by
              have h1 := card_union_add_card_inter (G.neighborFinset m2 ∩ R) (G.neighborFinset m3 ∩ R)
              have h2 := card_le_card (union_subset inter_subset_right inter_subset_right :
                G.neighborFinset m2 ∩ R ∪ G.neighborFinset m3 ∩ R ⊆ R)
              have h3 := hNm_R m2 hm2M; have h4 := hNm_R m3 hm3M; exact card_pos.mp (by omega)
            obtain ⟨x, hx⟩ := hinter
            have hxR := (mem_inter.mp (mem_inter.mp hx).1).2
            have hx1 : G.Adj x m1 := ((G.mem_neighborFinset m1 x).mp (mem_inter.mp (hm1_allR ▸ hxR)).1).symm
            have hx2 : G.Adj x m2 := ((G.mem_neighborFinset m2 x).mp (mem_inter.mp (mem_inter.mp hx).1).1).symm
            have hx3 : G.Adj x m3 := ((G.mem_neighborFinset m3 x).mp (mem_inter.mp (mem_inter.mp hx).2).1).symm
            exact h_build_az {x} (singleton_subset_iff.mpr hxR) (by simp) fun m' hm' => by
              by_cases hm'1 : m' = m1
              · exact Or.inr ⟨x, mem_singleton_self x, hm'1 ▸ hx1⟩
              · have hm'er : m' ∈ M.erase m1 := mem_erase.mpr ⟨hm'1, hm'⟩
                rw [hm_er] at hm'er; rcases mem_insert.mp hm'er with rfl | hm'3
                · exact Or.inr ⟨x, mem_singleton_self x, hx2⟩
                · rw [mem_singleton.mp hm'3]; exact Or.inr ⟨x, mem_singleton_self x, hx3⟩
    · -- Subcase B2: `∀ a ∈ Ub, ∀ z0 ∈ Zb, ¬ G.Adj a z0`
      push Not at hex_adj
      obtain ⟨a, haU⟩ := hUb_ne; obtain ⟨z0, hz0Z⟩ := hZb_ne
      have haC := hUb_sub haU; have hz0C := hZb_sub hz0Z
      have haz_ne : a ≠ z0 := fun h => (Finset.disjoint_left.mp hdisj) hz0Z (h ▸ haU)
      have haz_n : ¬ G.Adj a z0 := hex_adj a haU z0 hz0Z
      let Na := G.neighborFinset a ∩ C
      let Nz := G.neighborFinset z0 ∩ C
      let R := Na ∩ Nz
      let U' := Na ∪ Nz
      let M := C \ insert a (insert z0 U')
      have hNa_sub : Na ⊆ C \ {a, z0} := fun x hx => mem_sdiff.mpr
        ⟨(mem_inter.mp hx).2, fun h => by
          rcases mem_insert.mp h with hxa | hxz
          · rw [hxa] at hx; exact G.loopless.irrefl a ((G.mem_neighborFinset a a).mp (mem_inter.mp hx).1)
          · rw [mem_singleton.mp hxz] at hx; exact haz_n ((G.mem_neighborFinset a z0).mp (mem_inter.mp hx).1)⟩
      have hNz_sub : Nz ⊆ C \ {a, z0} := fun x hx => mem_sdiff.mpr
        ⟨(mem_inter.mp hx).2, fun h => by
          rcases mem_insert.mp h with hxa | hxz
          · exact haz_n ((G.mem_neighborFinset z0 a).mp (hxa ▸ (mem_inter.mp hx).1)).symm
          · rw [mem_singleton.mp hxz] at hx; exact G.loopless.irrefl z0 ((G.mem_neighborFinset z0 z0).mp (mem_inter.mp hx).1)⟩
      have hU'_sub : U' ⊆ C \ {a, z0} := union_subset hNa_sub hNz_sub
      have hU'_card : U'.card ≤ 6 := by
        have h1 := card_le_card hU'_sub
        have h2 := card_sdiff_of_subset (insert_subset haC (singleton_subset_iff.mpr hz0C))
        rw [card_insert_of_notMem (by simp [haz_ne]), card_singleton, hC8] at h2; omega
      have hU'_ge4 : 4 ≤ U'.card := (hC_deg4 a haC).trans (card_le_card subset_union_left)
      have hR_ge : 8 ≤ R.card + U'.card := by
        have h1 := card_union_add_card_inter Na Nz
        change U'.card + R.card = Na.card + Nz.card at h1
        have h2 := hC_deg4 a haC; have h3 := hC_deg4 z0 hz0C; change 4 ≤ Na.card at h2; change 4 ≤ Nz.card at h3; omega
      have ha_nU' : a ∉ U' := fun h => (mem_sdiff.mp (hU'_sub h)).2 (mem_insert_self _ _)
      have hz0_nU' : z0 ∉ U' := fun h => (mem_sdiff.mp (hU'_sub h)).2 (mem_insert_of_mem (mem_singleton_self _))
      have hM_card : M.card + U'.card + 2 = 8 := by
        have hsub : insert a (insert z0 U') ⊆ C := insert_subset haC (insert_subset hz0C (hU'_sub.trans sdiff_subset))
        have h1 := card_sdiff_of_subset hsub; have hle := card_le_card hsub
        change M.card = C.card - (insert a (insert z0 U')).card at h1
        rw [card_insert_of_notMem (by simp [haz_ne, ha_nU']), card_insert_of_notMem hz0_nU', hC8] at h1 hle; omega
      have h_build_x : ∀ x ∈ R, (∀ m ∈ M \ Ub, G.Adj x m) →
          ∃ Db ⊆ insert u C, u ∈ Db ∧ (Db ∩ Zb).Nonempty ∧ Db.card ≤ 4 ∧ IsConnectedSet G Db ∧
            ∀ v ∈ C, v ∈ Db ∨ ∃ d ∈ Db, G.Adj d v := fun x hxR hxM => by
        have hxNa := (mem_inter.mp hxR).1; have hxNz := (mem_inter.mp hxR).2
        have hax : G.Adj a x := (G.mem_neighborFinset a x).mp (mem_inter.mp hxNa).1
        have hzx : G.Adj z0 x := (G.mem_neighborFinset z0 x).mp (mem_inter.mp hxNz).1
        have hxC := (mem_inter.mp hxNa).2
        let Db : Finset V := {u, a, x, z0}
        have hDb_sub : Db ⊆ insert u C :=
          insert_subset (mem_insert_self _ _) (insert_subset (mem_insert_of_mem haC)
            (insert_subset (mem_insert_of_mem hxC) (singleton_subset_iff.mpr (mem_insert_of_mem hz0C))))
        have hDb_card : Db.card ≤ 4 :=
          (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
            (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ (card_singleton _).le)))))
        have hDb_conn : IsConnectedSet G Db :=
          isConnectedSet_insert_of_adj G
            (isConnectedSet_insert_of_adj G
              (isConnectedSet_insert_of_adj G (isConnectedSet_singleton G z0) (mem_singleton_self z0) hzx.symm)
              (mem_insert_self x _) hax)
            (mem_insert_self a _) (hU_adj a haU)
        have hDb_dom : ∀ v ∈ C, v ∈ Db ∨ ∃ d ∈ Db, G.Adj d v := fun v hv => by
          by_cases hvU' : v ∈ insert a (insert z0 U')
          · rcases mem_insert.mp hvU' with rfl | hv1
            · exact Or.inl (mem_insert_of_mem (mem_insert_self _ _))
            · rcases mem_insert.mp hv1 with rfl | hv2
              · exact Or.inl (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
              · rcases mem_union.mp hv2 with h | h
                · exact Or.inr ⟨a, mem_insert_of_mem (mem_insert_self _ _), (G.mem_neighborFinset a v).mp (mem_inter.mp h).1⟩
                · exact Or.inr ⟨z0, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))),
                    (G.mem_neighborFinset z0 v).mp (mem_inter.mp h).1⟩
          · have hvM : v ∈ M := mem_sdiff.mpr ⟨hv, hvU'⟩
            by_cases hvU : v ∈ Ub
            · exact Or.inr ⟨u, mem_insert_self _ _, hU_adj v hvU⟩
            · exact Or.inr ⟨x, mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)), hxM v (mem_sdiff.mpr ⟨hvM, hvU⟩)⟩
        exact ⟨Db, hDb_sub, mem_insert_self _ _,
          ⟨z0, mem_inter.mpr ⟨mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))), hz0Z⟩⟩,
          hDb_card, hDb_conn, hDb_dom⟩
      have hm_to_U' : ∀ m ∈ M, ∀ t ∈ G.neighborFinset m ∩ C, t ∈ M.erase m ∨ t ∈ U' := fun m hm t ht => by
        have htC := (mem_inter.mp ht).2
        have htm : t ≠ m := (G.ne_of_adj ((G.mem_neighborFinset m t).mp (mem_inter.mp ht).1)).symm
        by_cases htU' : t ∈ U'
        · exact Or.inr htU'
        · refine Or.inl (mem_erase.mpr ⟨htm, mem_sdiff.mpr ⟨htC, fun h => ?_⟩⟩)
          rcases mem_insert.mp h with hta | h1
          · rw [hta] at ht
            exact (mem_sdiff.mp hm).2 (mem_insert_of_mem (mem_insert_of_mem (mem_union_left _
              (mem_inter.mpr ⟨(G.mem_neighborFinset a m).mpr ((G.mem_neighborFinset m a).mp (mem_inter.mp ht).1).symm, (mem_sdiff.mp hm).1⟩))))
          · rcases mem_insert.mp h1 with htz | htU''
            · rw [htz] at ht
              exact (mem_sdiff.mp hm).2 (mem_insert_of_mem (mem_insert_of_mem (mem_union_right _
                (mem_inter.mpr ⟨(G.mem_neighborFinset z0 m).mpr ((G.mem_neighborFinset m z0).mp (mem_inter.mp ht).1).symm, (mem_sdiff.mp hm).1⟩))))
            · exact htU' htU''
      by_cases hM'0 : (M \ Ub).card = 0
      · obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < R.card)
        exact h_build_x x hx fun m hm => by rw [card_eq_zero.mp hM'0] at hm; simp at hm
      · by_cases hM'1 : (M \ Ub).card = 1
        · obtain ⟨m, hm_eq⟩ := card_eq_one.mp hM'1
          have hmM := (mem_sdiff.mp (hm_eq ▸ mem_singleton_self m)).1
          have hsub : G.neighborFinset m ∩ C ⊆ M.erase m ∪ (G.neighborFinset m ∩ U') := fun t ht => by
            rcases hm_to_U' m hmM t ht with h1 | h2
            · exact mem_union_left _ h1
            · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, h2⟩)
          have hNm_U' : 3 ≤ (G.neighborFinset m ∩ U').card := by
            have h1 := (card_le_card hsub).trans (card_union_le _ _)
            rw [card_erase_of_mem hmM] at h1; have := hC_deg4 m (mem_sdiff.mp hmM).1; omega
          have hM_ge1 : 1 ≤ M.card := by
            have : (M \ Ub).card ≤ M.card := card_le_card sdiff_subset; omega
          have hinter : (G.neighborFinset m ∩ U' ∩ R).Nonempty := by
            have h1 := card_union_add_card_inter (G.neighborFinset m ∩ U') R
            have h2 := card_le_card (union_subset inter_subset_right (inter_subset_left.trans subset_union_left) :
              G.neighborFinset m ∩ U' ∪ R ⊆ U')
            exact card_pos.mp (by omega)
          obtain ⟨x, hx⟩ := hinter
          exact h_build_x x (mem_inter.mp hx).2 fun m' hm' => by
            rw [hm_eq, mem_singleton] at hm'; rw [hm']
            exact ((G.mem_neighborFinset m x).mp (mem_inter.mp (mem_inter.mp hx).1).1).symm
        · have hM2 : M.card = 2 := by
            have : (M \ Ub).card ≤ M.card := card_le_card sdiff_subset
            omega
          have hM_eq' : M \ Ub = M := eq_of_subset_of_card_le sdiff_subset (by omega)
          obtain ⟨m1, m2, hm12, hm_eq⟩ := card_eq_two.mp hM2
          have hm1M : m1 ∈ M := hm_eq ▸ mem_insert_self m1 {m2}
          have hm2M : m2 ∈ M := hm_eq ▸ mem_insert_of_mem (mem_singleton_self m2)
          have hR4 : R.card = 4 := by
            have hle := card_le_card (inter_subset_left.trans subset_union_left : R ⊆ U')
            change R.card ≤ U'.card at hle; omega
          have hRU' : R = U' := eq_of_subset_of_card_le (inter_subset_left.trans subset_union_left) (by omega)
          have hNm_R : ∀ m ∈ M, 3 ≤ (G.neighborFinset m ∩ R).card := fun m hm => by
            rw [hRU']
            have hsub : G.neighborFinset m ∩ C ⊆ M.erase m ∪ (G.neighborFinset m ∩ U') := fun t ht => by
              rcases hm_to_U' m hm t ht with h1 | h2
              · exact mem_union_left _ h1
              · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, h2⟩)
            have h1 := (card_le_card hsub).trans (card_union_le _ _)
            rw [card_erase_of_mem hm, hM2] at h1; have := hC_deg4 m (mem_sdiff.mp hm).1; omega
          have hinter : (G.neighborFinset m1 ∩ R ∩ (G.neighborFinset m2 ∩ R)).Nonempty := by
            have h1 := card_union_add_card_inter (G.neighborFinset m1 ∩ R) (G.neighborFinset m2 ∩ R)
            have h2 := card_le_card (union_subset inter_subset_right inter_subset_right :
              G.neighborFinset m1 ∩ R ∪ G.neighborFinset m2 ∩ R ⊆ R)
            have h3 := hNm_R m1 hm1M; have h4 := hNm_R m2 hm2M; exact card_pos.mp (by omega)
          obtain ⟨x, hx⟩ := hinter
          exact h_build_x x (mem_inter.mp (mem_inter.mp hx).1).2 fun m' hm' => by
            have hm'M := (mem_sdiff.mp hm').1
            rw [hm_eq] at hm'M; rcases mem_insert.mp hm'M with hm'1 | hm'2
            · rw [hm'1]; exact ((G.mem_neighborFinset m1 x).mp (mem_inter.mp (mem_inter.mp hx).1).1).symm
            · rw [mem_singleton.mp hm'2]
              exact ((G.mem_neighborFinset m2 x).mp (mem_inter.mp (mem_inter.mp hx).2).1).symm

end WOWII190
