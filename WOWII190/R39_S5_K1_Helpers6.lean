import WOWII190.R39_S5_K1_Helpers5

set_option maxHeartbeats 2000000

/-!
# `R39_S5_K1_Helpers6.lean` — Final Tiny CDS Helpers for `s = 5, k = 1`

Provides:
1. `conn_dom_deg3_le9_full_s5`: 9-vertex connected `C` with `δ ≥ 3`, `deg_C(w0) = 3` gives `D ⊆ C`
   with `w0 ∈ D`, `D.card ≤ 4`, `IsConnectedSet G D`, dominating all `deg ≠ 3` vertices of `C` (in fact all of `C` if `deg=3` vertices are handled externally, or extend to all `C` when `D.card + ...`).
   Actually `extend_cds_keep_h6` extends `D` from `conn_dom_deg3_le9_s5` so `D' ⊆ C` has `w0 ∈ D'`, `D'.card ≤ 4`, `IsConnectedSet G D'`, dominating ALL `C`? Wait: `conn_dom_deg3_le9_s5` gives `D.card + R3.card ≤ 4` where `R3` only counts `deg ≠ 3`, so extending over `C` ONLY guarantees dominating `deg ≠ 3` unless all `deg = 3` are in `Ub` (`insert u D` dominates `Ub`!). Let's expose `conn_dom_deg3_le9_ub_s5` directly: if `∀ v ∈ C, deg_C(v) = 3 → v ∈ Ub`, then `∃ D ⊆ insert u C, u ∈ D ∧ w0 ∈ D ∧ D.card ≤ 5 ∧ IsConnectedSet G D ∧ ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v`!
2. `seven_cds_zu_le4_s5`: 7-vertex `C` with `Zb ≠ ∅` (`|Zb| ≤ 4`), `Ub ≠ ∅` gives `Db ⊆ insert u C`
   with `u ∈ Db`, `(Db ∩ Zb).Nonempty`, `Db.card ≤ 4`, `IsConnectedSet G Db`, dominating `C`.
3. `eight_cds_zu_le5_s5`: 8-vertex `C` with `Zb ≠ ∅` (`|Zb| ≤ 4`), `Ub ≠ ∅` gives `Db ⊆ insert u C`
   with `u ∈ Db`, `(Db ∩ Zb).Nonempty`, `Db.card ≤ 5`, `IsConnectedSet G Db`, dominating `C`.
4. `no_ub_cds_s5`: 7- or 8-vertex `C` with `Ub = ∅`, `Zb ≠ ∅`, `5 ≤ deg + [Zb]` gives `D ⊆ insert z C`
   with `z ∈ D`, `D.card ≤ C.card - 4`, `IsConnectedSet G D`, dominating `C`.

0 `sorry`, 0 custom axioms, no `native_decide`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma extend_cds_keep_h6 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hCconn : (G.induce (C : Set V)).Connected) (w0 : V) (hw0C : w0 ∈ C) :
    ∀ (k : ℕ) (D : Finset V), D ⊆ C → w0 ∈ D → IsConnectedSet G D →
      (C.filter (fun v => v ∉ D ∧ ∀ d ∈ D, ¬ G.Adj d v)).card ≤ k →
      ∃ D' ⊆ C, D ⊆ D' ∧ D'.card ≤ D.card + k ∧ IsConnectedSet G D' ∧
        ∀ v ∈ C, v ∈ D' ∨ ∃ d ∈ D', G.Adj d v := by
  intro k
  induction k with
  | zero =>
    intro D hDC hw0D hDconn hU0
    refine ⟨D, hDC, Subset.rfl, by omega, hDconn, fun v hv => ?_⟩
    by_cases hvD : v ∈ D; exact Or.inl hvD
    by_cases hvA : ∃ d ∈ D, G.Adj d v; exact Or.inr hvA
    exfalso; push Not at hvA
    have hmem : v ∈ C.filter (fun x => x ∉ D ∧ ∀ d ∈ D, ¬ G.Adj d x) := mem_filter.mpr ⟨hv, hvD, hvA⟩
    rw [card_eq_zero.mp (by omega : (C.filter _).card = 0)] at hmem; exact notMem_empty v hmem
  | succ k ih =>
    intro D hDC hw0D hDconn hUk
    let U := C.filter (fun v => v ∉ D ∧ ∀ d ∈ D, ¬ G.Adj d v)
    by_cases hU0 : U.card = 0
    · exact ⟨D, hDC, Subset.rfl, by omega, hDconn, fun v hv => by
        by_cases hvD : v ∈ D; exact Or.inl hvD
        by_cases hvA : ∃ d ∈ D, G.Adj d v; exact Or.inr hvA
        exfalso; push Not at hvA
        have hmem : v ∈ U := mem_filter.mpr ⟨hv, hvD, hvA⟩
        rw [card_eq_zero.mp hU0] at hmem; exact notMem_empty v hmem⟩
    · obtain ⟨u, huU⟩ := card_pos.mp (by omega : 0 < U.card)
      have huC := (mem_filter.mp huU).1
      let Cov := C \ U
      have hCov_sub : Cov ⊆ C := sdiff_subset
      have hw0Cov : w0 ∈ Cov := mem_sdiff.mpr ⟨hw0C, fun h => (mem_filter.mp h).2.1 hw0D⟩
      have huNCov : u ∉ Cov := fun h => (mem_sdiff.mp h).2 huU
      obtain ⟨c, hcCov, b, hbC, hbNCov, hcb⟩ :=
        exists_edge_leaving_sub_s5 G C Cov hCconn hCov_sub hw0Cov huC huNCov
      have hcC := hCov_sub hcCov; have hcNU := (mem_sdiff.mp hcCov).2
      have hc_dom : c ∈ D ∨ ∃ d ∈ D, G.Adj d c := by
        by_contra hno; push Not at hno; exact hcNU (mem_filter.mpr ⟨hcC, hno⟩)
      have hbU : b ∈ U := by by_contra hnb; exact hbNCov (mem_sdiff.mpr ⟨hbC, hnb⟩)
      have hcDconn : IsConnectedSet G (insert c D) := by
        rcases hc_dom with hcD | ⟨d, hdD, hdc⟩
        · rwa [insert_eq_of_mem hcD]
        · exact isConnectedSet_insert_of_adj G hDconn hdD hdc.symm
      have hU'_sub : C.filter (fun v => v ∉ insert c D ∧ ∀ d ∈ insert c D, ¬ G.Adj d v) ⊆ U.erase b := by
        intro v hv
        have hvC := (mem_filter.mp hv).1; have hvNID := (mem_filter.mp hv).2.1; have hvNo := (mem_filter.mp hv).2.2
        refine mem_erase.mpr ⟨fun hvb => ?_, mem_filter.mpr ⟨hvC, fun hvD => hvNID (mem_insert_of_mem hvD),
          fun d hd => hvNo d (mem_insert_of_mem hd)⟩⟩
        rw [hvb] at hvNo; exact hvNo c (mem_insert_self c D) hcb
      have hU'_le : (C.filter (fun v => v ∉ insert c D ∧ ∀ d ∈ insert c D, ¬ G.Adj d v)).card ≤ k := by
        have h1 := card_le_card hU'_sub; rw [card_erase_of_mem hbU] at h1
        change U.card ≤ k + 1 at hUk; omega
      obtain ⟨D', hD'C, hsubD', hD'c, hD'conn, hD'dom⟩ :=
        ih (insert c D) (insert_subset hcC hDC) (mem_insert_of_mem hw0D) hcDconn hU'_le
      refine ⟨D', hD'C, fun x hx => hsubD' (mem_insert_of_mem hx), ?_, hD'conn, hD'dom⟩
      have := card_insert_le c D; omega

/-- **Helper 1**: For 9-vertex `C` with `δ ≥ 3`, `w0 ∈ Zb ∩ Ub`, `deg_C(w0) = 3`,
    if all deg-3 vertices of `C` lie in `Ub`, gives `Db ⊆ insert u C` (`u ∈ Db, w0 ∈ Db, Db.card ≤ 5`). -/
lemma conn_dom_deg3_le9_ub_s5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) (C Zb : Finset V) (huC : u ∉ C) (hC9 : C.card = 9)
    (hC_conn : (G.induce (C : Set V)).Connected)
    (hdeg3 : ∀ v ∈ C, 3 ≤ (G.neighborFinset v ∩ C).card)
    (hdeg3_inU : ∀ v ∈ C, (G.neighborFinset v ∩ C).card = 3 → v ∈ Zb ∧ G.Adj u v)
    (w0 : V) (hw0C : w0 ∈ C) (hw0_3 : (G.neighborFinset w0 ∩ C).card = 3) :
    ∃ Db ⊆ insert u C, u ∈ Db ∧ w0 ∈ Db ∧ Db.card ≤ 5 ∧ IsConnectedSet G Db ∧
      ∀ v ∈ C, v ∈ Db ∨ ∃ d ∈ Db, G.Adj d v := by
  classical
  obtain ⟨D, hDC, hw0D, hD4, hDconn, hDR⟩ := conn_dom_deg3_le9_s5 G C hC9 hC_conn hdeg3 w0 hw0C hw0_3
  have hC_u_conn : (G.induce ((insert u C : Finset V) : Set V)).Connected :=
    isConnectedSet_to_induce_s5 G (isConnectedSet_insert_of_adj G
      ⟨⟨w0, hw0C⟩, fun x hx y hy => reachIn_of_induce hC_conn hx hy⟩ hw0C (hdeg3_inU w0 hw0C hw0_3).2)
  let Du := insert u D
  have hDu_sub : Du ⊆ insert u C := insert_subset_insert u hDC
  have hDu_conn : IsConnectedSet G Du :=
    isConnectedSet_insert_of_adj G hDconn hw0D (hdeg3_inU w0 hw0C hw0_3).2
  have hU_sub : (insert u C).filter (fun v => v ∉ Du ∧ ∀ d ∈ Du, ¬ G.Adj d v) ⊆
      (C \ D).filter (fun v => (G.neighborFinset v ∩ C).card ≠ 3 ∧ ∀ d ∈ D, ¬ G.Adj d v) := fun v hv => by
    have hvC' := (mem_filter.mp hv).1; have hvNDu := (mem_filter.mp hv).2.1; have hvNo := (mem_filter.mp hv).2.2
    have hvu : v ≠ u := fun h => hvNDu (h ▸ mem_insert_self _ _)
    have hvC : v ∈ C := (mem_insert.mp hvC').resolve_left hvu
    have hvND : v ∉ D := fun h => hvNDu (mem_insert_of_mem h)
    have hv3 : (G.neighborFinset v ∩ C).card ≠ 3 := fun h3 =>
      hvNo u (mem_insert_self _ _) (hdeg3_inU v hvC h3).2
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvC, hvND⟩, hv3, fun d hd => hvNo d (mem_insert_of_mem hd)⟩
  have hU_le : ((insert u C).filter (fun v => v ∉ Du ∧ ∀ d ∈ Du, ¬ G.Adj d v)).card ≤
      ((C \ D).filter (fun v => (G.neighborFinset v ∩ C).card ≠ 3 ∧ ∀ d ∈ D, ¬ G.Adj d v)).card :=
    card_le_card hU_sub
  obtain ⟨D', hD'sub, hDu_D', hD'c, hD'conn, hD'dom⟩ :=
    extend_cds_keep_h6 G (insert u C) hC_u_conn u (mem_insert_self _ _) _ Du hDu_sub
      (mem_insert_self _ _) hDu_conn hU_le
  have hDu_c : Du.card ≤ D.card + 1 := card_insert_le u D
  exact ⟨D', hD'sub, hDu_D' (mem_insert_self _ _), hDu_D' (mem_insert_of_mem hw0D),
    by omega, hD'conn, fun v hv => hD'dom v (mem_insert_of_mem hv)⟩

/-- **Helper 2**: Any 7-vertex `C` with `Zb ≠ ∅` (`|Zb| ≤ 4`), `Ub ≠ ∅`, `5 ≤ deg + [Zb] + [Ub]`
    admits `Db ⊆ insert u C` (`u ∈ Db`, `(Db ∩ Zb).Nonempty`, `Db.card ≤ 4`, `IsConnectedSet G Db`) dominating `C`. -/
lemma seven_cds_zu_le4_s5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) (C Zb : Finset V) (_huC : u ∉ C) (hC7 : C.card = 7)
    (hZb_sub : Zb ⊆ C) (hZb_ne : Zb.Nonempty) (hZb_le4 : Zb.card ≤ 4)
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
    have hw0Z := (mem_inter.mp hw0).1; have hw0U := (mem_inter.mp hw0).2
    have hw0C := hZb_sub hw0Z
    let Nw0 := G.neighborFinset w0 ∩ C
    let R := (Nw0 ∪ Ub).erase w0
    let M := C \ insert w0 R
    have hR_sub : R ⊆ C := fun x hx => by
      rcases mem_union.mp (mem_erase.mp hx).2 with h | h; exact (mem_inter.mp h).2; exact hUb_sub h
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
    have hR_ge3 : 3 ≤ R.card := by
      have hsub : Nw0 ⊆ R := fun x hx => mem_erase.mpr
        ⟨(G.ne_of_adj ((G.mem_neighborFinset w0 x).mp (mem_inter.mp hx).1)).symm, mem_union_left _ hx⟩
      exact (hC_deg3 w0 hw0C).trans (card_le_card hsub)
    have hM_card : M.card + R.card + 1 = 7 := by
      have h1 := card_sdiff_of_subset (insert_subset hw0C hR_sub)
      change M.card = C.card - (insert w0 R).card at h1
      rw [card_insert_of_notMem hw0_nR, hC7] at h1
      have hle := card_le_card (insert_subset hw0C hR_sub)
      rw [card_insert_of_notMem hw0_nR, hC7] at hle; omega
    have hm_nU : ∀ m ∈ M, m ∉ Ub := fun m hm hmu =>
      (mem_sdiff.mp hm).2 (mem_insert_of_mem (mem_erase.mpr
        ⟨fun h => (mem_sdiff.mp hm).2 (h ▸ mem_insert_self _ _), mem_union_right _ hmu⟩))
    have hm_deg4 : ∀ m ∈ M, 4 ≤ (G.neighborFinset m ∩ C).card := fun m hm => by
      have := hdegC m (mem_sdiff.mp hm).1
      have hmU : m ∉ G.neighborFinset u ∩ C := hm_nU m hm
      rw [if_neg hmU] at this; split_ifs at this <;> omega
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
    have h_build2 : ∀ (S : Finset V), S ⊆ R → S.card ≤ 2 →
        (∀ m ∈ M, m ∈ S ∨ ∃ x ∈ S, G.Adj x m) →
        ∃ Db ⊆ insert u C, u ∈ Db ∧ (Db ∩ Zb).Nonempty ∧ Db.card ≤ 4 ∧ IsConnectedSet G Db ∧
          ∀ v ∈ C, v ∈ Db ∨ ∃ d ∈ Db, G.Adj d v := fun S hSR hS2 hSdom => by
      let Db := S ∪ ({u, w0} : Finset V)
      have hDb_sub : Db ⊆ insert u C := union_subset (hSR.trans (fun x hx => mem_insert_of_mem (hR_sub hx)))
        (insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr (mem_insert_of_mem hw0C)))
      have hDb_card : Db.card ≤ 4 := (card_union_le _ _).trans (by
        have h2 : ({u, w0} : Finset V).card ≤ 2 := (card_insert_le _ _).trans (Nat.succ_le_succ (card_singleton _).le)
        omega)
      have h_conn_R : ∀ T : Finset V, T ⊆ R → IsConnectedSet G (T ∪ {u, w0}) := fun T => by
        induction T using Finset.induction with
        | empty =>
          intro _; simpa using isConnectedSet_insert_of_adj G (isConnectedSet_singleton G w0)
            (mem_singleton_self w0) (hU_adj w0 hw0U)
        | @insert a T' haT' ih =>
          intro hsub; rw [insert_union]
          have haR : a ∈ R := hsub (mem_insert_self _ _)
          have hconn' := ih (fun x hx => hsub (mem_insert_of_mem hx))
          rcases hR_conn a haR with ha_w0 | ha_u
          · exact isConnectedSet_insert_of_adj G hconn' (mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))) ha_w0.symm
          · exact isConnectedSet_insert_of_adj G hconn' (mem_union_right _ (mem_insert_self _ _)) ha_u.symm
      have hDb_dom : ∀ v ∈ C, v ∈ Db ∨ ∃ d ∈ Db, G.Adj d v := fun v hv => by
        by_cases hvM : v ∈ M
        · rcases hSdom v hvM with h1 | ⟨x, hxS, hxv⟩
          · exact Or.inl (mem_union_left _ h1)
          · exact Or.inr ⟨x, mem_union_left _ hxS, hxv⟩
        · have hvR : v ∈ insert w0 R := by by_contra hnt; exact hvM (mem_sdiff.mpr ⟨hv, hnt⟩)
          rcases h_dom_w0 v hvR with hv2 | ⟨d, hd2, hdv⟩
          · exact Or.inl (mem_union_right _ hv2)
          · exact Or.inr ⟨d, mem_union_right _ hd2, hdv⟩
      exact ⟨Db, hDb_sub, mem_union_right _ (mem_insert_self _ _),
        ⟨w0, mem_inter.mpr ⟨mem_union_right _ (mem_insert_of_mem (mem_singleton_self _)), hw0Z⟩⟩,
        hDb_card, h_conn_R S hSR, hDb_dom⟩
    by_cases hM0 : M.card = 0
    · exact h_build2 ∅ (empty_subset _) (by simp) fun m hm => by rw [card_eq_zero.mp hM0] at hm; simp at hm
    · by_cases hM1 : M.card = 1
      · obtain ⟨m, hm_eq⟩ := card_eq_one.mp hM1
        have hmM := hm_eq ▸ mem_singleton_self m
        have hsub : G.neighborFinset m ∩ C ⊆ G.neighborFinset m ∩ R := fun t ht => by
          rcases hm_to_R m hmM t ht with h1 | h2
          · have htM := (mem_erase.mp h1).2; rw [hm_eq, mem_singleton] at htM; exact absurd htM (mem_erase.mp h1).1
          · exact mem_inter.mpr ⟨(mem_inter.mp ht).1, h2⟩
        obtain ⟨x, hx⟩ := card_pos.mp (by have := card_le_card hsub; have := hm_deg4 m hmM; omega : 0 < (G.neighborFinset m ∩ R).card)
        exact h_build2 {x} (singleton_subset_iff.mpr (mem_inter.mp hx).2) (by simp) fun m' hm' => by
          rw [hm_eq, mem_singleton] at hm'; rw [hm']
          exact Or.inr ⟨x, mem_singleton_self x, ((G.mem_neighborFinset m x).mp (mem_inter.mp hx).1).symm⟩
      · by_cases hM2 : M.card = 2
        · obtain ⟨m1, m2, hm12, hm_eq⟩ := card_eq_two.mp hM2
          have hm1M : m1 ∈ M := hm_eq ▸ mem_insert_self m1 {m2}
          have hm2M : m2 ∈ M := hm_eq ▸ mem_insert_of_mem (mem_singleton_self m2)
          have hNm_R : ∀ m ∈ M, 3 ≤ (G.neighborFinset m ∩ R).card := fun m hm => by
            have hsub : G.neighborFinset m ∩ C ⊆ M.erase m ∪ (G.neighborFinset m ∩ R) := fun t ht => by
              rcases hm_to_R m hm t ht with h1 | h2; exact mem_union_left _ h1
              exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, h2⟩)
            have h1 := (card_le_card hsub).trans (card_union_le _ _)
            rw [card_erase_of_mem hm, hM2] at h1; have := hm_deg4 m hm; omega
          have hR4 : R.card = 4 := by omega
          have hinter : (G.neighborFinset m1 ∩ R ∩ (G.neighborFinset m2 ∩ R)).Nonempty := by
            have h1 := card_union_add_card_inter (G.neighborFinset m1 ∩ R) (G.neighborFinset m2 ∩ R)
            have h2 := card_le_card (union_subset inter_subset_right inter_subset_right :
              G.neighborFinset m1 ∩ R ∪ G.neighborFinset m2 ∩ R ⊆ R)
            have h3 := hNm_R m1 hm1M; have h4 := hNm_R m2 hm2M; exact card_pos.mp (by omega)
          obtain ⟨x, hx⟩ := hinter
          exact h_build2 {x} (singleton_subset_iff.mpr (mem_inter.mp (mem_inter.mp hx).1).2) (by simp) fun m' hm' => by
            rw [hm_eq] at hm'; rcases mem_insert.mp hm' with hm'1 | hm'2
            · rw [hm'1]; exact Or.inr ⟨x, mem_singleton_self x, ((G.mem_neighborFinset m1 x).mp (mem_inter.mp (mem_inter.mp hx).1).1).symm⟩
            · rw [mem_singleton.mp hm'2]
              exact Or.inr ⟨x, mem_singleton_self x, ((G.mem_neighborFinset m2 x).mp (mem_inter.mp (mem_inter.mp hx).2).1).symm⟩
        · have hM3 : M.card = 3 := by omega
          have hR3 : R.card = 3 := by omega
          have hNm_R : ∀ m ∈ M, 2 ≤ (G.neighborFinset m ∩ R).card := fun m hm => by
            have hsub : G.neighborFinset m ∩ C ⊆ M.erase m ∪ (G.neighborFinset m ∩ R) := fun t ht => by
              rcases hm_to_R m hm t ht with h1 | h2; exact mem_union_left _ h1
              exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, h2⟩)
            have h1 := (card_le_card hsub).trans (card_union_le _ _)
            rw [card_erase_of_mem hm, hM3] at h1; have := hm_deg4 m hm; omega
          obtain ⟨m1, m2, m3, hm12, hm13, hm23, hm_eq⟩ := card_eq_three.mp hM3
          have hm1M : m1 ∈ M := hm_eq ▸ mem_insert_self _ _
          have hm2M : m2 ∈ M := hm_eq ▸ mem_insert_of_mem (mem_insert_self _ _)
          have hm3M : m3 ∈ M := hm_eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
          have hinter12 : (G.neighborFinset m1 ∩ R ∩ (G.neighborFinset m2 ∩ R)).Nonempty := by
            have h1 := card_union_add_card_inter (G.neighborFinset m1 ∩ R) (G.neighborFinset m2 ∩ R)
            have h2 := card_le_card (union_subset inter_subset_right inter_subset_right :
              G.neighborFinset m1 ∩ R ∪ G.neighborFinset m2 ∩ R ⊆ R)
            have h3 := hNm_R m1 hm1M; have h4 := hNm_R m2 hm2M; exact card_pos.mp (by omega)
          obtain ⟨x1, hx1⟩ := hinter12
          have hx1R := (mem_inter.mp (mem_inter.mp hx1).1).2
          have hx1_1 : G.Adj x1 m1 := ((G.mem_neighborFinset m1 x1).mp (mem_inter.mp (mem_inter.mp hx1).1).1).symm
          have hx1_2 : G.Adj x1 m2 := ((G.mem_neighborFinset m2 x1).mp (mem_inter.mp (mem_inter.mp hx1).2).1).symm
          obtain ⟨x2, hx2⟩ := card_pos.mp (by have := hNm_R m3 hm3M; omega : 0 < (G.neighborFinset m3 ∩ R).card)
          have hx2R := (mem_inter.mp hx2).2
          have hx2_3 : G.Adj x2 m3 := ((G.mem_neighborFinset m3 x2).mp (mem_inter.mp hx2).1).symm
          exact h_build2 {x1, x2} (insert_subset hx1R (singleton_subset_iff.mpr hx2R))
            ((card_insert_le _ _).trans (Nat.succ_le_succ (card_singleton _).le)) fun m' hm' => by
              rw [hm_eq] at hm'; rcases mem_insert.mp hm' with hm'1 | hm'23
              · rw [hm'1]; exact Or.inr ⟨x1, mem_insert_self _ _, hx1_1⟩
              · rcases mem_insert.mp hm'23 with hm'2 | hm'3
                · rw [hm'2]; exact Or.inr ⟨x1, mem_insert_self _ _, hx1_2⟩
                · rw [mem_singleton.mp hm'3]; exact Or.inr ⟨x2, mem_insert_of_mem (mem_singleton_self x2), hx2_3⟩
  · -- `Zb ∩ Ub = ∅`, so `4 ≤ deg_C(v)` for all `v ∈ C`!
    have hdisj : Disjoint Zb Ub := Finset.disjoint_left.mpr fun w hwZ hwU => hZU ⟨w, mem_inter.mpr ⟨hwZ, hwU⟩⟩
    have hC_deg4 : ∀ v ∈ C, 4 ≤ (G.neighborFinset v ∩ C).card := fun v hv => by
      have := hdegC v hv
      by_cases hvZ : v ∈ Zb
      · have hvU : v ∉ Ub := Finset.disjoint_left.mp hdisj hvZ
        change v ∉ G.neighborFinset u ∩ C at hvU
        simp only [hvZ, hvU, ↓reduceIte] at this; omega
      · split_ifs at this <;> omega
    by_cases hex_adj : ∃ a ∈ Ub, ∃ z0 ∈ Zb, G.Adj a z0
    · obtain ⟨a, haU, z0, hz0Z, haz⟩ := hex_adj
      have haC := hUb_sub haU; have hz0C := hZb_sub hz0Z; have haz_ne : a ≠ z0 := G.ne_of_adj haz
      let Na := G.neighborFinset a ∩ C; let Nz := G.neighborFinset z0 ∩ C
      let R := (Na ∪ Nz ∪ Ub) \ {a, z0}; let M := C \ ({a, z0} ∪ R)
      have hR_sub : R ⊆ C := fun x hx => by
        rcases mem_union.mp (mem_sdiff.mp hx).1 with h1 | h2
        · rcases mem_union.mp h1 with h | h; exact (mem_inter.mp h).2; exact (mem_inter.mp h).2
        · exact hUb_sub h2
      have hR_ge3 : 3 ≤ R.card := by
        have hsub : Na.erase z0 ⊆ R := fun x hx => mem_sdiff.mpr
          ⟨mem_union_left _ (mem_union_left _ (mem_erase.mp hx).2), fun h => by
            rcases mem_insert.mp h with hxa | hx'
            · rw [hxa] at hx; exact G.loopless.irrefl a ((G.mem_neighborFinset a a).mp (mem_inter.mp (mem_erase.mp hx).2).1)
            · exact (mem_erase.mp hx).1 (mem_singleton.mp hx')⟩
        have hz0Na : z0 ∈ Na := mem_inter.mpr ⟨(G.mem_neighborFinset a z0).mpr haz, hz0C⟩
        have h1 := card_le_card hsub; rw [card_erase_of_mem hz0Na] at h1
        have h2 := hC_deg4 a haC; change 4 ≤ Na.card at h2; omega
      have hM_card : M.card + R.card + 2 = 7 := by
        have hdj1 : Disjoint ({a, z0} : Finset V) R := Finset.disjoint_left.mpr fun x hx1 hx2 => (mem_sdiff.mp hx2).2 hx1
        have hsub : ({a, z0} : Finset V) ∪ R ⊆ C := union_subset (insert_subset haC (singleton_subset_iff.mpr hz0C)) hR_sub
        have h1 := card_sdiff_of_subset hsub; have hle := card_le_card hsub
        change M.card = C.card - (({a, z0} : Finset V) ∪ R).card at h1
        rw [card_union_of_disjoint hdj1, card_insert_of_notMem (by simp [haz_ne]), card_singleton, hC7] at h1 hle; omega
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
          · rcases hSdom v hvM with h1 | ⟨x, hxS, hxv⟩; exact Or.inl (mem_union_left _ h1); exact Or.inr ⟨x, mem_union_left _ hxS, hxv⟩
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
        by_cases htR : t ∈ R; exact Or.inr htR
        refine Or.inl (mem_erase.mpr ⟨htm, mem_sdiff.mpr ⟨htC, fun h => ?_⟩⟩)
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
          have hmM := hm_eq ▸ mem_singleton_self m
          have hsub : G.neighborFinset m ∩ C ⊆ G.neighborFinset m ∩ R := fun t ht => by
            rcases hm_to_R m hmM t ht with h1 | h2
            · have htM := (mem_erase.mp h1).2; rw [hm_eq, mem_singleton] at htM; exact absurd htM (mem_erase.mp h1).1
            · exact mem_inter.mpr ⟨(mem_inter.mp ht).1, h2⟩
          obtain ⟨x, hx⟩ := card_pos.mp (by have := card_le_card hsub; have := hC_deg4 m (mem_sdiff.mp hmM).1; omega : 0 < (G.neighborFinset m ∩ R).card)
          exact h_build_az {x} (singleton_subset_iff.mpr (mem_inter.mp hx).2) (by simp) fun m' hm' => by
            rw [hm_eq, mem_singleton] at hm'; rw [hm']
            exact Or.inr ⟨x, mem_singleton_self x, ((G.mem_neighborFinset m x).mp (mem_inter.mp hx).1).symm⟩
        · have hM2 : M.card = 2 := by omega
          have hR3 : R.card = 3 := by omega
          obtain ⟨m1, m2, hm12, hm_eq⟩ := card_eq_two.mp hM2
          have hm1M : m1 ∈ M := hm_eq ▸ mem_insert_self m1 {m2}
          have hm2M : m2 ∈ M := hm_eq ▸ mem_insert_of_mem (mem_singleton_self m2)
          have hNm_R : ∀ m ∈ M, 3 ≤ (G.neighborFinset m ∩ R).card := fun m hm => by
            have hsub : G.neighborFinset m ∩ C ⊆ M.erase m ∪ (G.neighborFinset m ∩ R) := fun t ht => by
              rcases hm_to_R m hm t ht with h1 | h2; exact mem_union_left _ h1
              exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, h2⟩)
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
    · push Not at hex_adj
      obtain ⟨a, haU⟩ := hUb_ne; obtain ⟨z0, hz0Z⟩ := hZb_ne
      have haC := hUb_sub haU; have hz0C := hZb_sub hz0Z
      have haz_ne : a ≠ z0 := fun h => (Finset.disjoint_left.mp hdisj) hz0Z (h ▸ haU)
      have haz_n : ¬ G.Adj a z0 := hex_adj a haU z0 hz0Z
      let Na := G.neighborFinset a ∩ C; let Nz := G.neighborFinset z0 ∩ C
      let R := Na ∩ Nz; let U' := Na ∪ Nz; let M := C \ insert a (insert z0 U')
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
      have hU'_card : U'.card ≤ 5 := by
        have h1 := card_le_card hU'_sub
        have h2 := card_sdiff_of_subset (insert_subset haC (singleton_subset_iff.mpr hz0C))
        rw [card_insert_of_notMem (by simp [haz_ne]), card_singleton, hC7] at h2; omega
      have hU'_ge4 : 4 ≤ U'.card := (hC_deg4 a haC).trans (card_le_card subset_union_left)
      have hR_ge : 8 ≤ R.card + U'.card := by
        have h1 := card_union_add_card_inter Na Nz
        change U'.card + R.card = Na.card + Nz.card at h1
        have h2 := hC_deg4 a haC; have h3 := hC_deg4 z0 hz0C; change 4 ≤ Na.card at h2; change 4 ≤ Nz.card at h3; omega
      have ha_nU' : a ∉ U' := fun h => (mem_sdiff.mp (hU'_sub h)).2 (mem_insert_self _ _)
      have hz0_nU' : z0 ∉ U' := fun h => (mem_sdiff.mp (hU'_sub h)).2 (mem_insert_of_mem (mem_singleton_self _))
      have hM_card : M.card + U'.card + 2 = 7 := by
        have hsub : insert a (insert z0 U') ⊆ C := insert_subset haC (insert_subset hz0C (hU'_sub.trans sdiff_subset))
        have h1 := card_sdiff_of_subset hsub; have hle := card_le_card hsub
        change M.card = C.card - (insert a (insert z0 U')).card at h1
        rw [card_insert_of_notMem (by simp [haz_ne, ha_nU']), card_insert_of_notMem hz0_nU', hC7] at h1 hle; omega
      have h_build_x : ∀ x ∈ R, (∀ m ∈ M, G.Adj x m) →
          ∃ Db ⊆ insert u C, u ∈ Db ∧ (Db ∩ Zb).Nonempty ∧ Db.card ≤ 4 ∧ IsConnectedSet G Db ∧
            ∀ v ∈ C, v ∈ Db ∨ ∃ d ∈ Db, G.Adj d v := fun x hxR hxM => by
        have hxNa := (mem_inter.mp hxR).1; have hxNz := (mem_inter.mp hxR).2
        have hax := (G.mem_neighborFinset a x).mp (mem_inter.mp hxNa).1
        have hzx := (G.mem_neighborFinset z0 x).mp (mem_inter.mp hxNz).1
        let Db : Finset V := {u, a, x, z0}
        have hDb_sub : Db ⊆ insert u C :=
          insert_subset (mem_insert_self _ _) (insert_subset (mem_insert_of_mem haC)
            (insert_subset (mem_insert_of_mem (mem_inter.mp hxNa).2) (singleton_subset_iff.mpr (mem_insert_of_mem hz0C))))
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
          · exact Or.inr ⟨x, mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)), hxM v (mem_sdiff.mpr ⟨hv, hvU'⟩)⟩
        exact ⟨Db, hDb_sub, mem_insert_self _ _,
          ⟨z0, mem_inter.mpr ⟨mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))), hz0Z⟩⟩,
          hDb_card, hDb_conn, hDb_dom⟩
      by_cases hM0 : M.card = 0
      · obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < R.card)
        exact h_build_x x hx fun m hm => by rw [card_eq_zero.mp hM0] at hm; simp at hm
      · have hM1 : M.card = 1 := by omega
        have hR4 : R.card = 4 := by
          have := card_le_card (inter_subset_left.trans subset_union_left : R ⊆ U')
          change R.card ≤ U'.card at this; omega
        have hRU' : R = U' := eq_of_subset_of_card_le (inter_subset_left.trans subset_union_left) (by omega)
        obtain ⟨m, hm_eq⟩ := card_eq_one.mp hM1
        have hmM := hm_eq ▸ mem_singleton_self m
        have hsub : G.neighborFinset m ∩ C ⊆ G.neighborFinset m ∩ R := fun t ht => by
          have htC := (mem_inter.mp ht).2
          have htm : t ≠ m := (G.ne_of_adj ((G.mem_neighborFinset m t).mp (mem_inter.mp ht).1)).symm
          refine mem_inter.mpr ⟨(mem_inter.mp ht).1, ?_⟩
          rw [hRU']; by_contra htU'
          have hta : t ≠ a := fun h => (mem_sdiff.mp hmM).2 (mem_insert_of_mem (mem_insert_of_mem (mem_union_left _
            (mem_inter.mpr ⟨(G.mem_neighborFinset a m).mpr ((h ▸ (G.mem_neighborFinset m t).mp (mem_inter.mp ht).1)).symm, (mem_sdiff.mp hmM).1⟩))))
          have htz : t ≠ z0 := fun h => (mem_sdiff.mp hmM).2 (mem_insert_of_mem (mem_insert_of_mem (mem_union_right _
            (mem_inter.mpr ⟨(G.mem_neighborFinset z0 m).mpr ((h ▸ (G.mem_neighborFinset m t).mp (mem_inter.mp ht).1)).symm, (mem_sdiff.mp hmM).1⟩))))
          have htM : t ∈ M := mem_sdiff.mpr ⟨htC, fun h => by
            rcases mem_insert.mp h with h1 | h2; exact hta h1
            rcases mem_insert.mp h2 with h1 | h3; exact htz h1; exact htU' h3⟩
          rw [hm_eq, mem_singleton] at htM; exact htm htM
        obtain ⟨x, hx⟩ := card_pos.mp (by have := card_le_card hsub; have := hC_deg4 m (mem_sdiff.mp hmM).1; omega : 0 < (G.neighborFinset m ∩ R).card)
        exact h_build_x x (mem_inter.mp hx).2 fun m' hm' => by
          rw [hm_eq, mem_singleton] at hm'; rw [hm']
          exact ((G.mem_neighborFinset m x).mp (mem_inter.mp hx).1).symm

/-- **Helper 3**: Any 8-vertex `C` with `Zb ≠ ∅` (`|Zb| ≤ 4`), `Ub ≠ ∅`, `5 ≤ deg + [Zb] + [Ub]`
    admits `Db ⊆ insert u C` (`u ∈ Db`, `(Db ∩ Zb).Nonempty`, `Db.card ≤ 5`, `IsConnectedSet G Db`) dominating `C`. -/
lemma eight_cds_zu_le5_s5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) (C Zb : Finset V) (huC : u ∉ C) (hC8 : C.card = 8)
    (hZb_sub : Zb ⊆ C) (hZb_ne : Zb.Nonempty) (hZb_le4 : Zb.card ≤ 4)
    (hUb_ne : (G.neighborFinset u ∩ C).Nonempty)
    (hdegC : ∀ v ∈ C, 5 ≤ (G.neighborFinset v ∩ C).card + (if v ∈ Zb then 1 else 0) +
      (if v ∈ G.neighborFinset u ∩ C then 1 else 0)) :
    ∃ Db ⊆ insert u C, u ∈ Db ∧ (Db ∩ Zb).Nonempty ∧ Db.card ≤ 5 ∧ IsConnectedSet G Db ∧
      ∀ v ∈ C, v ∈ Db ∨ ∃ d ∈ Db, G.Adj d v := by
  classical
  let Ub := G.neighborFinset u ∩ C
  have hUb_sub : Ub ⊆ C := inter_subset_right
  have hU_adj : ∀ x ∈ Ub, G.Adj u x := fun x hx => (G.mem_neighborFinset u x).mp (mem_inter.mp hx).1
  have hC_deg3 : ∀ v ∈ C, 3 ≤ (G.neighborFinset v ∩ C).card := fun v hv => by
    have := hdegC v hv; split_ifs at this <;> omega
  by_cases hsmall : Zb.card ≤ 3 ∧ Ub.card ≤ 3
  · obtain ⟨Db, h1, h2, h3, h4, h5, h6⟩ := eight_cds_zu_le4_s5 G u C Zb huC hC8 hZb_sub hZb_ne hsmall.1 hUb_ne hdegC
    exact ⟨Db, h1, h2, h3, by omega, h5, h6⟩
  · by_cases hZU : (Zb ∩ Ub).Nonempty
    · obtain ⟨w0, hw0⟩ := hZU
      have hw0Z := (mem_inter.mp hw0).1; have hw0U := (mem_inter.mp hw0).2; have hw0C := hZb_sub hw0Z
      let Nw0 := G.neighborFinset w0 ∩ C; let R := (Nw0 ∪ Ub).erase w0; let M := C \ insert w0 R
      have hR_sub : R ⊆ C := fun x hx => by
        rcases mem_union.mp (mem_erase.mp hx).2 with h | h; exact (mem_inter.mp h).2; exact hUb_sub h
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
      have hR_ge3 : 3 ≤ R.card := by
        have hsub : Nw0 ⊆ R := fun x hx => mem_erase.mpr
          ⟨(G.ne_of_adj ((G.mem_neighborFinset w0 x).mp (mem_inter.mp hx).1)).symm, mem_union_left _ hx⟩
        exact (hC_deg3 w0 hw0C).trans (card_le_card hsub)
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
        have := hdegC m (mem_sdiff.mp hm).1
        have hmU : m ∉ G.neighborFinset u ∩ C := hm_nU m hm
        rw [if_neg hmU] at this; split_ifs at this <;> omega
      have hm_to_R : ∀ m ∈ M, ∀ t ∈ G.neighborFinset m ∩ C, t ∈ M.erase m ∨ t ∈ R := fun m hm t ht => by
        have htC := (mem_inter.mp ht).2
        have htm : t ≠ m := (G.ne_of_adj ((G.mem_neighborFinset m t).mp (mem_inter.mp ht).1)).symm
        by_cases htR : t ∈ R; exact Or.inr htR
        refine Or.inl (mem_erase.mpr ⟨htm, mem_sdiff.mpr ⟨htC, fun h => ?_⟩⟩)
        rcases mem_insert.mp h with heq | h'
        · have hm0 : G.Adj m w0 := heq ▸ (G.mem_neighborFinset m t).mp (mem_inter.mp ht).1
          exact (mem_sdiff.mp hm).2 (mem_insert_of_mem (mem_erase.mpr
            ⟨G.ne_of_adj hm0, mem_union_left _ (mem_inter.mpr ⟨(G.mem_neighborFinset w0 m).mpr hm0.symm, (mem_sdiff.mp hm).1⟩)⟩))
        · exact htR h'
      have h_build3 : ∀ (S : Finset V), S ⊆ R → S.card ≤ 3 →
          (∀ m ∈ M, m ∈ S ∨ ∃ x ∈ S, G.Adj x m) →
          ∃ Db ⊆ insert u C, u ∈ Db ∧ (Db ∩ Zb).Nonempty ∧ Db.card ≤ 5 ∧ IsConnectedSet G Db ∧
            ∀ v ∈ C, v ∈ Db ∨ ∃ d ∈ Db, G.Adj d v := fun S hSR hS3 hSdom => by
        let Db := S ∪ ({u, w0} : Finset V)
        have hDb_sub : Db ⊆ insert u C := union_subset (hSR.trans (fun x hx => mem_insert_of_mem (hR_sub hx)))
          (insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr (mem_insert_of_mem hw0C)))
        have hDb_card : Db.card ≤ 5 := (card_union_le _ _).trans (by
          have h2 : ({u, w0} : Finset V).card ≤ 2 := (card_insert_le _ _).trans (Nat.succ_le_succ (card_singleton _).le)
          omega)
        have h_conn_R : ∀ T : Finset V, T ⊆ R → IsConnectedSet G (T ∪ {u, w0}) := fun T => by
          induction T using Finset.induction with
          | empty =>
            intro _; simpa using isConnectedSet_insert_of_adj G (isConnectedSet_singleton G w0)
              (mem_singleton_self w0) (hU_adj w0 hw0U)
          | @insert a T' haT' ih =>
            intro hsub; rw [insert_union]
            have haR : a ∈ R := hsub (mem_insert_self _ _)
            have hconn' := ih (fun x hx => hsub (mem_insert_of_mem hx))
            rcases hR_conn a haR with ha_w0 | ha_u
            · exact isConnectedSet_insert_of_adj G hconn' (mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))) ha_w0.symm
            · exact isConnectedSet_insert_of_adj G hconn' (mem_union_right _ (mem_insert_self _ _)) ha_u.symm
        have hDb_dom : ∀ v ∈ C, v ∈ Db ∨ ∃ d ∈ Db, G.Adj d v := fun v hv => by
          by_cases hvM : v ∈ M
          · rcases hSdom v hvM with h1 | ⟨x, hxS, hxv⟩; exact Or.inl (mem_union_left _ h1); exact Or.inr ⟨x, mem_union_left _ hxS, hxv⟩
          · have hvR : v ∈ insert w0 R := by by_contra hnt; exact hvM (mem_sdiff.mpr ⟨hv, hnt⟩)
            rcases h_dom_w0 v hvR with hv2 | ⟨d, hd2, hdv⟩
            · exact Or.inl (mem_union_right _ hv2)
            · exact Or.inr ⟨d, mem_union_right _ hd2, hdv⟩
        exact ⟨Db, hDb_sub, mem_union_right _ (mem_insert_self _ _),
          ⟨w0, mem_inter.mpr ⟨mem_union_right _ (mem_insert_of_mem (mem_singleton_self _)), hw0Z⟩⟩,
          hDb_card, h_conn_R S hSR, hDb_dom⟩
      by_cases hM4 : M.card = 4
      · have hR3 : R.card = 3 := by omega
        exact h_build3 R Subset.rfl hR3.le fun m hm => by
          have hsub : G.neighborFinset m ∩ C ⊆ M.erase m ∪ (G.neighborFinset m ∩ R) := fun t ht => by
            rcases hm_to_R m hm t ht with h1 | h2; exact mem_union_left _ h1
            exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, h2⟩)
          have h1 := (card_le_card hsub).trans (card_union_le _ _)
          rw [card_erase_of_mem hm, hM4] at h1
          obtain ⟨x, hx⟩ := card_pos.mp (by have := hm_deg4 m hm; omega : 0 < (G.neighborFinset m ∩ R).card)
          exact Or.inr ⟨x, (mem_inter.mp hx).2, ((G.mem_neighborFinset m x).mp (mem_inter.mp hx).1).symm⟩
      · have hM3 : M.card ≤ 3 := by omega
        have h_each : ∀ m ∈ M, ∃ x ∈ R, G.Adj x m := fun m hm => by
          have hsub : G.neighborFinset m ∩ C ⊆ M.erase m ∪ (G.neighborFinset m ∩ R) := fun t ht => by
            rcases hm_to_R m hm t ht with h1 | h2; exact mem_union_left _ h1
            exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, h2⟩)
          have h1 := (card_le_card hsub).trans (card_union_le _ _)
          rw [card_erase_of_mem hm] at h1
          obtain ⟨x, hx⟩ := card_pos.mp (by have := hm_deg4 m hm; have := card_le_card (erase_subset m M); omega : 0 < (G.neighborFinset m ∩ R).card)
          exact ⟨x, (mem_inter.mp hx).2, ((G.mem_neighborFinset m x).mp (mem_inter.mp hx).1).symm⟩
        let S := M.attach.image (fun m => (h_each m.1 m.2).choose)
        have hSR : S ⊆ R := fun x hx => by obtain ⟨m, _, rfl⟩ := mem_image.mp hx; exact (h_each m.1 m.2).choose_spec.1
        have hS3 : S.card ≤ 3 := (card_image_le).trans (by rw [card_attach]; exact hM3)
        exact h_build3 S hSR hS3 fun m hm =>
          Or.inr ⟨(h_each m hm).choose, mem_image.mpr ⟨⟨m, hm⟩, mem_attach _ _, rfl⟩, (h_each m hm).choose_spec.2⟩
    · -- `Zb ∩ Ub = ∅`
      have hdisj : Disjoint Zb Ub := Finset.disjoint_left.mpr fun w hwZ hwU => hZU ⟨w, mem_inter.mpr ⟨hwZ, hwU⟩⟩
      have hC_deg4 : ∀ v ∈ C, 4 ≤ (G.neighborFinset v ∩ C).card := fun v hv => by
        have := hdegC v hv
        by_cases hvZ : v ∈ Zb
        · have hvU : v ∉ Ub := Finset.disjoint_left.mp hdisj hvZ
          change v ∉ G.neighborFinset u ∩ C at hvU; simp only [hvZ, hvU, ↓reduceIte] at this; omega
        · split_ifs at this <;> omega
      by_cases hex_adj : ∃ a ∈ Ub, ∃ z0 ∈ Zb, G.Adj a z0
      · obtain ⟨a, haU, z0, hz0Z, haz⟩ := hex_adj
        have haC := hUb_sub haU; have hz0C := hZb_sub hz0Z; have haz_ne : a ≠ z0 := G.ne_of_adj haz
        let Na := G.neighborFinset a ∩ C; let Nz := G.neighborFinset z0 ∩ C
        let R := (Na ∪ Nz ∪ Ub) \ {a, z0}; let M := C \ ({a, z0} ∪ R)
        have hR_sub : R ⊆ C := fun x hx => by
          rcases mem_union.mp (mem_sdiff.mp hx).1 with h1 | h2
          · rcases mem_union.mp h1 with h | h; exact (mem_inter.mp h).2; exact (mem_inter.mp h).2
          · exact hUb_sub h2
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
          rw [card_union_of_disjoint hdj1, card_insert_of_notMem (by simp [haz_ne]), card_singleton, hC8] at h1 hle; omega
        have h_conn_az : IsConnectedSet G ({u, a, z0} : Finset V) :=
          isConnectedSet_insert_of_adj G
            (isConnectedSet_insert_of_adj G (isConnectedSet_singleton G z0) (mem_singleton_self z0) haz)
            (mem_insert_self a _) (hU_adj a haU)
        have h_build_az2 : ∀ (S : Finset V), S ⊆ R → S.card ≤ 2 →
            (∀ m ∈ M, m ∈ S ∨ ∃ x ∈ S, G.Adj x m) →
            ∃ Db ⊆ insert u C, u ∈ Db ∧ (Db ∩ Zb).Nonempty ∧ Db.card ≤ 5 ∧ IsConnectedSet G Db ∧
              ∀ v ∈ C, v ∈ Db ∨ ∃ d ∈ Db, G.Adj d v := fun S hSR hS2 hSdom => by
          let Db := S ∪ ({u, a, z0} : Finset V)
          have hDb_sub : Db ⊆ insert u C := union_subset (hSR.trans (fun x hx => mem_insert_of_mem (hR_sub hx)))
            (insert_subset (mem_insert_self _ _) (insert_subset (mem_insert_of_mem haC) (singleton_subset_iff.mpr (mem_insert_of_mem hz0C))))
          have hDb_card : Db.card ≤ 5 := (card_union_le _ _).trans (by
            have h3 : ({u, a, z0} : Finset V).card ≤ 3 :=
              (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ (card_singleton _).le)))
            omega)
          have h_conn_R : ∀ T : Finset V, T ⊆ R → IsConnectedSet G (T ∪ {u, a, z0}) := fun T => by
            induction T using Finset.induction with
            | empty => intro _; simpa using h_conn_az
            | @insert x T' hxT' ih =>
              intro hsub; rw [insert_union]
              have hxR : x ∈ R := hsub (mem_insert_self _ _)
              have hconn' := ih (fun t ht => hsub (mem_insert_of_mem ht))
              rcases mem_union.mp (mem_sdiff.mp hxR).1 with h1 | h2
              · rcases mem_union.mp h1 with h | h
                · exact isConnectedSet_insert_of_adj G hconn' (mem_union_right _ (mem_insert_of_mem (mem_insert_self _ _)))
                    ((G.mem_neighborFinset a x).mp (mem_inter.mp h).1).symm
                · exact isConnectedSet_insert_of_adj G hconn' (mem_union_right _ (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
                    ((G.mem_neighborFinset z0 x).mp (mem_inter.mp h).1).symm
              · exact isConnectedSet_insert_of_adj G hconn' (mem_union_right _ (mem_insert_self _ _)) (hU_adj x h2).symm
          have hDb_dom : ∀ v ∈ C, v ∈ Db ∨ ∃ d ∈ Db, G.Adj d v := fun v hv => by
            by_cases hvM : v ∈ M
            · rcases hSdom v hvM with h1 | ⟨x, hxS, hxv⟩; exact Or.inl (mem_union_left _ h1); exact Or.inr ⟨x, mem_union_left _ hxS, hxv⟩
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
            hDb_card, h_conn_R S hSR, hDb_dom⟩
        have hm_to_R : ∀ m ∈ M, ∀ t ∈ G.neighborFinset m ∩ C, t ∈ M.erase m ∨ t ∈ R := fun m hm t ht => by
          have htC := (mem_inter.mp ht).2
          have htm : t ≠ m := (G.ne_of_adj ((G.mem_neighborFinset m t).mp (mem_inter.mp ht).1)).symm
          by_cases htR : t ∈ R; exact Or.inr htR
          refine Or.inl (mem_erase.mpr ⟨htm, mem_sdiff.mpr ⟨htC, fun h => ?_⟩⟩)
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
        by_cases hM3 : M.card = 3
        · have hR3 : R.card = 3 := by omega
          have hNm_R : ∀ m ∈ M, 2 ≤ (G.neighborFinset m ∩ R).card := fun m hm => by
            have hsub : G.neighborFinset m ∩ C ⊆ M.erase m ∪ (G.neighborFinset m ∩ R) := fun t ht => by
              rcases hm_to_R m hm t ht with h1 | h2; exact mem_union_left _ h1
              exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, h2⟩)
            have h1 := (card_le_card hsub).trans (card_union_le _ _)
            rw [card_erase_of_mem hm, hM3] at h1; have := hC_deg4 m (mem_sdiff.mp hm).1; omega
          obtain ⟨m1, m2, m3, hm12, hm13, hm23, hm_eq⟩ := card_eq_three.mp hM3
          have hm1M : m1 ∈ M := hm_eq ▸ mem_insert_self _ _
          have hm2M : m2 ∈ M := hm_eq ▸ mem_insert_of_mem (mem_insert_self _ _)
          have hm3M : m3 ∈ M := hm_eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
          have hinter : (G.neighborFinset m1 ∩ R ∩ (G.neighborFinset m2 ∩ R)).Nonempty := by
            have h1 := card_union_add_card_inter (G.neighborFinset m1 ∩ R) (G.neighborFinset m2 ∩ R)
            have h2 := card_le_card (union_subset inter_subset_right inter_subset_right :
              G.neighborFinset m1 ∩ R ∪ G.neighborFinset m2 ∩ R ⊆ R)
            have h3 := hNm_R m1 hm1M; have h4 := hNm_R m2 hm2M; exact card_pos.mp (by omega)
          obtain ⟨r1, hr1⟩ := hinter
          have hr1R := (mem_inter.mp (mem_inter.mp hr1).1).2
          have hr1_1 : G.Adj r1 m1 := ((G.mem_neighborFinset m1 r1).mp (mem_inter.mp (mem_inter.mp hr1).1).1).symm
          have hr1_2 : G.Adj r1 m2 := ((G.mem_neighborFinset m2 r1).mp (mem_inter.mp (mem_inter.mp hr1).2).1).symm
          obtain ⟨r2, hr2⟩ := card_pos.mp (by have := hNm_R m3 hm3M; omega : 0 < (G.neighborFinset m3 ∩ R).card)
          have hr2R := (mem_inter.mp hr2).2
          have hr2_3 : G.Adj r2 m3 := ((G.mem_neighborFinset m3 r2).mp (mem_inter.mp hr2).1).symm
          exact h_build_az2 {r1, r2} (insert_subset hr1R (singleton_subset_iff.mpr hr2R))
            ((card_insert_le _ _).trans (Nat.succ_le_succ (card_singleton _).le)) fun m' hm' => by
              rw [hm_eq] at hm'; rcases mem_insert.mp hm' with hm'1 | hm'23
              · rw [hm'1]; exact Or.inr ⟨r1, mem_insert_self _ _, hr1_1⟩
              · rcases mem_insert.mp hm'23 with hm'2 | hm'3
                · rw [hm'2]; exact Or.inr ⟨r1, mem_insert_self _ _, hr1_2⟩
                · rw [mem_singleton.mp hm'3]; exact Or.inr ⟨r2, mem_insert_of_mem (mem_singleton_self r2), hr2_3⟩
        · have hM2 : M.card ≤ 2 := by omega
          have h_each : ∀ m ∈ M, ∃ x ∈ R, G.Adj x m := fun m hm => by
            have hsub : G.neighborFinset m ∩ C ⊆ M.erase m ∪ (G.neighborFinset m ∩ R) := fun t ht => by
              rcases hm_to_R m hm t ht with h1 | h2; exact mem_union_left _ h1
              exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, h2⟩)
            have h1 := (card_le_card hsub).trans (card_union_le _ _)
            rw [card_erase_of_mem hm] at h1
            obtain ⟨x, hx⟩ := card_pos.mp (by have := hC_deg4 m (mem_sdiff.mp hm).1; have := card_le_card (erase_subset m M); omega : 0 < (G.neighborFinset m ∩ R).card)
            exact ⟨x, (mem_inter.mp hx).2, ((G.mem_neighborFinset m x).mp (mem_inter.mp hx).1).symm⟩
          let S := M.attach.image (fun m => (h_each m.1 m.2).choose)
          have hSR : S ⊆ R := fun x hx => by obtain ⟨m, _, rfl⟩ := mem_image.mp hx; exact (h_each m.1 m.2).choose_spec.1
          have hS2 : S.card ≤ 2 := (card_image_le).trans (by rw [card_attach]; exact hM2)
          exact h_build_az2 S hSR hS2 fun m hm =>
            Or.inr ⟨(h_each m hm).choose, mem_image.mpr ⟨⟨m, hm⟩, mem_attach _ _, rfl⟩, (h_each m hm).choose_spec.2⟩
      · -- Subcase 2b: identical to `eight_cds_zu_le4_s5` Subcase B2!
        push Not at hex_adj
        obtain ⟨a, haU⟩ := hUb_ne; obtain ⟨z0, hz0Z⟩ := hZb_ne
        have haC := hUb_sub haU; have hz0C := hZb_sub hz0Z
        have haz_ne : a ≠ z0 := fun h => (Finset.disjoint_left.mp hdisj) hz0Z (h ▸ haU)
        have haz_n : ¬ G.Adj a z0 := hex_adj a haU z0 hz0Z
        let Na := G.neighborFinset a ∩ C; let Nz := G.neighborFinset z0 ∩ C
        let R := Na ∩ Nz; let U' := Na ∪ Nz; let M := C \ insert a (insert z0 U')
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
            ∃ Db ⊆ insert u C, u ∈ Db ∧ (Db ∩ Zb).Nonempty ∧ Db.card ≤ 5 ∧ IsConnectedSet G Db ∧
              ∀ v ∈ C, v ∈ Db ∨ ∃ d ∈ Db, G.Adj d v := fun x hxR hxM => by
          have hxNa := (mem_inter.mp hxR).1; have hxNz := (mem_inter.mp hxR).2
          have hax := (G.mem_neighborFinset a x).mp (mem_inter.mp hxNa).1
          have hzx := (G.mem_neighborFinset z0 x).mp (mem_inter.mp hxNz).1
          let Db : Finset V := {u, a, x, z0}
          have hDb_sub : Db ⊆ insert u C :=
            insert_subset (mem_insert_self _ _) (insert_subset (mem_insert_of_mem haC)
              (insert_subset (mem_insert_of_mem (mem_inter.mp hxNa).2) (singleton_subset_iff.mpr (mem_insert_of_mem hz0C))))
          have hDb_card : Db.card ≤ 5 := by
            have h1 := card_insert_le u {a, x, z0}
            have h2 := card_insert_le a {x, z0}
            have h3 := card_insert_le x {z0}
            have h4 : ({z0} : Finset V).card = 1 := card_singleton _
            dsimp only [Db]; omega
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
          by_cases htU' : t ∈ U'; exact Or.inr htU'
          refine Or.inl (mem_erase.mpr ⟨htm, mem_sdiff.mpr ⟨htC, fun h => ?_⟩⟩)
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
              rcases hm_to_U' m hmM t ht with h1 | h2; exact mem_union_left _ h1
              exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, h2⟩)
            have hNm_U' : 3 ≤ (G.neighborFinset m ∩ U').card := by
              have h1 := (card_le_card hsub).trans (card_union_le _ _)
              rw [card_erase_of_mem hmM] at h1; have := hC_deg4 m (mem_sdiff.mp hmM).1; omega
            have hM_ge1 : 1 ≤ M.card := by have : (M \ Ub).card ≤ M.card := card_le_card sdiff_subset; omega
            have hinter : (G.neighborFinset m ∩ U' ∩ R).Nonempty := by
              have h1 := card_union_add_card_inter (G.neighborFinset m ∩ U') R
              have h2 := card_le_card (union_subset inter_subset_right (inter_subset_left.trans subset_union_left) :
                G.neighborFinset m ∩ U' ∪ R ⊆ U')
              exact card_pos.mp (by omega)
            obtain ⟨x, hx⟩ := hinter
            exact h_build_x x (mem_inter.mp hx).2 fun m' hm' => by
              rw [hm_eq, mem_singleton] at hm'; rw [hm']
              exact ((G.mem_neighborFinset m x).mp (mem_inter.mp (mem_inter.mp hx).1).1).symm
          · have hM2 : M.card = 2 := by have : (M \ Ub).card ≤ M.card := card_le_card sdiff_subset; omega
            have hM_eq' : M \ Ub = M := eq_of_subset_of_card_le sdiff_subset (by omega)
            obtain ⟨m1, m2, hm12, hm_eq⟩ := card_eq_two.mp hM2
            have hm1M := hm_eq ▸ mem_insert_self m1 {m2}
            have hm2M := hm_eq ▸ mem_insert_of_mem (mem_singleton_self m2)
            have hR4 : R.card = 4 := by
              have hle := card_le_card (inter_subset_left.trans subset_union_left : R ⊆ U')
              change R.card ≤ U'.card at hle; omega
            have hRU' : R = U' := eq_of_subset_of_card_le (inter_subset_left.trans subset_union_left) (by omega)
            have hNm_R : ∀ m ∈ M, 3 ≤ (G.neighborFinset m ∩ R).card := fun m hm => by
              rw [hRU']
              have hsub : G.neighborFinset m ∩ C ⊆ M.erase m ∪ (G.neighborFinset m ∩ U') := fun t ht => by
                rcases hm_to_U' m hm t ht with h1 | h2; exact mem_union_left _ h1
                exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, h2⟩)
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

/-- **Helper 4**: 7- or 8-vertex `C` with `Ub = ∅`, `Zb ≠ ∅`, `5 ≤ deg_C + [Zb]` has `D ⊆ insert z C`
    (`z ∈ D`, `D.card ≤ C.card - 4`, `IsConnectedSet G D`) dominating `C`. -/
lemma no_ub_cds_s5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (C : Finset V) (_hzC : z ∉ C) (hC78 : C.card = 7 ∨ C.card = 8)
    (hZb_ne : (G.neighborFinset z ∩ C).Nonempty)
    (hdeg4 : ∀ v ∈ C, 4 ≤ (G.neighborFinset v ∩ C).card)
    (hdeg5 : ∀ v ∈ C \ (G.neighborFinset z ∩ C), 5 ≤ (G.neighborFinset v ∩ C).card) :
    ∃ D ⊆ insert z C, z ∈ D ∧ D.card ≤ C.card - 4 ∧ IsConnectedSet G D ∧
      ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
  classical
  let Zb := G.neighborFinset z ∩ C
  have hZb_sub : Zb ⊆ C := inter_subset_right
  obtain ⟨z0, hz0Z⟩ := hZb_ne
  have hz0C := hZb_sub hz0Z
  have hzz0 : G.Adj z z0 := (G.mem_neighborFinset z z0).mp (mem_inter.mp hz0Z).1
  let N0 := G.neighborFinset z0 ∩ C
  let R := (Zb ∪ N0).erase z0
  let M := C \ insert z0 R
  have hz0_nN0 : z0 ∉ N0 := fun h => G.loopless.irrefl z0 ((G.mem_neighborFinset z0 z0).mp (mem_inter.mp h).1)
  have hz0_nR : z0 ∉ R := notMem_erase _ _
  have hR_sub : R ⊆ C := fun x hx => by
    rcases mem_union.mp (mem_erase.mp hx).2 with h | h; exact hZb_sub h; exact (mem_inter.mp h).2
  have hR_conn : ∀ x ∈ R, G.Adj z0 x ∨ G.Adj z x := fun x hx => by
    rcases mem_union.mp (mem_erase.mp hx).2 with h | h
    · exact Or.inr ((G.mem_neighborFinset z x).mp (mem_inter.mp h).1)
    · exact Or.inl ((G.mem_neighborFinset z0 x).mp (mem_inter.mp h).1)
  have hM_sub : M ⊆ C := sdiff_subset
  have hN0_ge4 : 4 ≤ N0.card := hdeg4 z0 hz0C
  have hR_ge4 : 4 ≤ R.card := by
    have hsub : N0 ⊆ R := fun x hx => mem_erase.mpr
      ⟨(G.ne_of_adj ((G.mem_neighborFinset z0 x).mp (mem_inter.mp hx).1)).symm, mem_union_right _ hx⟩
    exact hN0_ge4.trans (card_le_card hsub)
  have hM_card : M.card + R.card + 1 = C.card := by
    have hsub : insert z0 R ⊆ C := insert_subset hz0C hR_sub
    have h1 := card_sdiff_of_subset hsub; have hle := card_le_card hsub
    change M.card = C.card - (insert z0 R).card at h1
    rw [card_insert_of_notMem hz0_nR] at h1 hle; omega
  have hm_deg5 : ∀ m ∈ M, 5 ≤ (G.neighborFinset m ∩ C).card := fun m hm => by
    have hmC := (mem_sdiff.mp hm).1; have hm_n := (mem_sdiff.mp hm).2
    have hmZ : m ∉ Zb := fun h => by
      by_cases hmz0 : m = z0
      · exact hm_n (hmz0 ▸ mem_insert_self _ _)
      · exact hm_n (mem_insert_of_mem (mem_erase.mpr ⟨hmz0, mem_union_left _ h⟩))
    exact hdeg5 m (mem_sdiff.mpr ⟨hmC, hmZ⟩)
  have hm_to_R : ∀ m ∈ M, ∀ t ∈ G.neighborFinset m ∩ C, t ∈ M.erase m ∨ t ∈ R := fun m hm t ht => by
    have htC := (mem_inter.mp ht).2
    have htm : t ≠ m := (G.ne_of_adj ((G.mem_neighborFinset m t).mp (mem_inter.mp ht).1)).symm
    by_cases htR : t ∈ R; exact Or.inr htR
    refine Or.inl (mem_erase.mpr ⟨htm, mem_sdiff.mpr ⟨htC, fun h => ?_⟩⟩)
    rcases mem_insert.mp h with htz | htR'
    · have hm0 : G.Adj z0 m := (htz ▸ (G.mem_neighborFinset m t).mp (mem_inter.mp ht).1).symm
      exact (mem_sdiff.mp hm).2 (mem_insert_of_mem (mem_erase.mpr
        ⟨G.ne_of_adj hm0.symm, mem_union_right _ (mem_inter.mpr ⟨(G.mem_neighborFinset z0 m).mpr hm0, (mem_sdiff.mp hm).1⟩)⟩))
    · exact htR htR'
  have h_build : ∀ (S : Finset V), S ⊆ R → S.card + 2 ≤ C.card - 4 →
      (∀ m ∈ M, ∃ x ∈ S, G.Adj x m) →
      ∃ D ⊆ insert z C, z ∈ D ∧ D.card ≤ C.card - 4 ∧ IsConnectedSet G D ∧
        ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := fun S hSR hSc hSdom => by
    let D := S ∪ ({z, z0} : Finset V)
    have hD_sub : D ⊆ insert z C := union_subset (hSR.trans (fun x hx => mem_insert_of_mem (hR_sub hx)))
      (insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr (mem_insert_of_mem hz0C)))
    have hD_card : D.card ≤ C.card - 4 := (card_union_le _ _).trans (by
      have h2 : ({z, z0} : Finset V).card ≤ 2 := (card_insert_le _ _).trans (Nat.succ_le_succ (card_singleton _).le)
      omega)
    have h_conn_R : ∀ T : Finset V, T ⊆ R → IsConnectedSet G (T ∪ {z, z0}) := fun T => by
      induction T using Finset.induction with
      | empty => intro _; simpa using isConnectedSet_insert_of_adj G (isConnectedSet_singleton G z0) (mem_singleton_self z0) hzz0
      | @insert a T' haT' ih =>
        intro hsub; rw [insert_union]
        have haR : a ∈ R := hsub (mem_insert_self _ _)
        have hconn' := ih (fun x hx => hsub (mem_insert_of_mem hx))
        rcases hR_conn a haR with ha_z0 | ha_z
        · exact isConnectedSet_insert_of_adj G hconn' (mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))) ha_z0.symm
        · exact isConnectedSet_insert_of_adj G hconn' (mem_union_right _ (mem_insert_self _ _)) ha_z.symm
    have hD_dom : ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := fun v hv => by
      by_cases hvM : v ∈ M
      · obtain ⟨x, hxS, hxv⟩ := hSdom v hvM; exact Or.inr ⟨x, mem_union_left _ hxS, hxv⟩
      · have hvR : v ∈ insert z0 R := by by_contra hnt; exact hvM (mem_sdiff.mpr ⟨hv, hnt⟩)
        rcases mem_insert.mp hvR with rfl | hvR'
        · exact Or.inl (mem_union_right _ (mem_insert_of_mem (mem_singleton_self _)))
        · rcases hR_conn v hvR' with h | h
          · exact Or.inr ⟨z0, mem_union_right _ (mem_insert_of_mem (mem_singleton_self _)), h⟩
          · exact Or.inr ⟨z, mem_union_right _ (mem_insert_self _ _), h⟩
    exact ⟨D, hD_sub, mem_union_right _ (mem_insert_self _ _), hD_card, h_conn_R S hSR, hD_dom⟩
  by_cases hM0 : M.card = 0
  · exact h_build ∅ (empty_subset _) (by rw [card_empty]; rcases hC78 with h | h <;> omega)
      fun m hm => by rw [card_eq_zero.mp hM0] at hm; simp at hm
  · by_cases hM1 : M.card = 1
    · obtain ⟨m, hm_eq⟩ := card_eq_one.mp hM1
      have hmM := hm_eq ▸ mem_singleton_self m
      have hsub : G.neighborFinset m ∩ C ⊆ G.neighborFinset m ∩ R := fun t ht => by
        rcases hm_to_R m hmM t ht with h1 | h2
        · have htM := (mem_erase.mp h1).2; rw [hm_eq, mem_singleton] at htM; exact absurd htM (mem_erase.mp h1).1
        · exact mem_inter.mpr ⟨(mem_inter.mp ht).1, h2⟩
      obtain ⟨x, hx⟩ := card_pos.mp (by have := card_le_card hsub; have := hm_deg5 m hmM; omega : 0 < (G.neighborFinset m ∩ R).card)
      exact h_build {x} (singleton_subset_iff.mpr (mem_inter.mp hx).2) (by rcases hC78 with h | h <;> simp <;> omega) fun m' hm' => by
        rw [hm_eq, mem_singleton] at hm'; rw [hm']
        exact ⟨x, mem_singleton_self x, ((G.mem_neighborFinset m x).mp (mem_inter.mp hx).1).symm⟩
    · by_cases hM2 : M.card = 2
      · obtain ⟨m1, m2, hm12, hm_eq⟩ := card_eq_two.mp hM2
        have hm1M := hm_eq ▸ mem_insert_self m1 {m2}
        have hm2M := hm_eq ▸ mem_insert_of_mem (mem_singleton_self m2)
        have hNm_R : ∀ m ∈ M, 4 ≤ (G.neighborFinset m ∩ R).card := fun m hm => by
          have hsub : G.neighborFinset m ∩ C ⊆ M.erase m ∪ (G.neighborFinset m ∩ R) := fun t ht => by
            rcases hm_to_R m hm t ht with h1 | h2; exact mem_union_left _ h1
            exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, h2⟩)
          have h1 := (card_le_card hsub).trans (card_union_le _ _)
          rw [card_erase_of_mem hm, hM2] at h1; have := hm_deg5 m hm; omega
        have hinter : (G.neighborFinset m1 ∩ R ∩ (G.neighborFinset m2 ∩ R)).Nonempty := by
          have h1 := card_union_add_card_inter (G.neighborFinset m1 ∩ R) (G.neighborFinset m2 ∩ R)
          have h2 := card_le_card (union_subset inter_subset_right inter_subset_right :
            G.neighborFinset m1 ∩ R ∪ G.neighborFinset m2 ∩ R ⊆ R)
          have h3 := hNm_R m1 hm1M; have h4 := hNm_R m2 hm2M
          rcases hC78 with h | h <;> exact card_pos.mp (by omega)
        obtain ⟨x, hx⟩ := hinter
        exact h_build {x} (singleton_subset_iff.mpr (mem_inter.mp (mem_inter.mp hx).1).2)
          (by rcases hC78 with h | h <;> simp <;> omega) fun m' hm' => by
            rw [hm_eq] at hm'; rcases mem_insert.mp hm' with hm'1 | hm'2
            · rw [hm'1]; exact ⟨x, mem_singleton_self x, ((G.mem_neighborFinset m1 x).mp (mem_inter.mp (mem_inter.mp hx).1).1).symm⟩
            · rw [mem_singleton.mp hm'2]; exact ⟨x, mem_singleton_self x, ((G.mem_neighborFinset m2 x).mp (mem_inter.mp (mem_inter.mp hx).2).1).symm⟩
      · have hC8 : C.card = 8 := by rcases hC78 with h | h <;> omega
        have hM3 : M.card = 3 := by omega
        have hR4 : R.card = 4 := by omega
        have hNm_R : ∀ m ∈ M, 3 ≤ (G.neighborFinset m ∩ R).card := fun m hm => by
          have hsub : G.neighborFinset m ∩ C ⊆ M.erase m ∪ (G.neighborFinset m ∩ R) := fun t ht => by
            rcases hm_to_R m hm t ht with h1 | h2; exact mem_union_left _ h1
            exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, h2⟩)
          have h1 := (card_le_card hsub).trans (card_union_le _ _)
          rw [card_erase_of_mem hm, hM3] at h1; have := hm_deg5 m hm; omega
        obtain ⟨m1, m2, m3, hm12, hm13, hm23, hm_eq⟩ := card_eq_three.mp hM3
        have hm1M := hm_eq ▸ mem_insert_self _ _
        have hm2M := hm_eq ▸ mem_insert_of_mem (mem_insert_self _ _)
        have hm3M := hm_eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
        have hinter : (G.neighborFinset m1 ∩ R ∩ (G.neighborFinset m2 ∩ R)).Nonempty := by
          have h1 := card_union_add_card_inter (G.neighborFinset m1 ∩ R) (G.neighborFinset m2 ∩ R)
          have h2 := card_le_card (union_subset inter_subset_right inter_subset_right :
            G.neighborFinset m1 ∩ R ∪ G.neighborFinset m2 ∩ R ⊆ R)
          have h3 := hNm_R m1 hm1M; have h4 := hNm_R m2 hm2M; exact card_pos.mp (by omega)
        obtain ⟨r1, hr1⟩ := hinter
        have hr1R := (mem_inter.mp (mem_inter.mp hr1).1).2
        have hr1_1 : G.Adj r1 m1 := ((G.mem_neighborFinset m1 r1).mp (mem_inter.mp (mem_inter.mp hr1).1).1).symm
        have hr1_2 : G.Adj r1 m2 := ((G.mem_neighborFinset m2 r1).mp (mem_inter.mp (mem_inter.mp hr1).2).1).symm
        obtain ⟨r2, hr2⟩ := card_pos.mp (by have := hNm_R m3 hm3M; omega : 0 < (G.neighborFinset m3 ∩ R).card)
        have hr2R := (mem_inter.mp hr2).2
        have hr2_3 : G.Adj r2 m3 := ((G.mem_neighborFinset m3 r2).mp (mem_inter.mp hr2).1).symm
        exact h_build {r1, r2} (insert_subset hr1R (singleton_subset_iff.mpr hr2R))
          (by have := card_insert_le r1 {r2}; rw [card_singleton] at this; omega) fun m' hm' => by
            rw [hm_eq] at hm'; rcases mem_insert.mp hm' with hm'1 | hm'23
            · rw [hm'1]; exact ⟨r1, mem_insert_self _ _, hr1_1⟩
            · rcases mem_insert.mp hm'23 with hm'2 | hm'3
              · rw [hm'2]; exact ⟨r1, mem_insert_self _ _, hr1_2⟩
              · rw [mem_singleton.mp hm'3]; exact ⟨r2, mem_insert_of_mem (mem_singleton_self r2), hr2_3⟩

end WOWII190
