import WOWII190.R39_S6_NonTough_K1_HelpersA

namespace WOWII190
open SimpleGraph Finset Classical
set_option maxHeartbeats 800000
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma extend_cds_sub_s6 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hCconn : (G.induce (C : Set V)).Connected) (w0 : V) (hw0C : w0 ∈ C) :
    ∀ (k : ℕ) (D : Finset V), D ⊆ C → w0 ∈ D → IsConnectedSet G D →
      (C.filter (fun v => v ∉ D ∧ ∀ d ∈ D, ¬ G.Adj d v)).card ≤ k →
      ∃ D' ⊆ C, D ⊆ D' ∧ D'.card ≤ D.card + k ∧ IsConnectedSet G D' ∧
        ∀ v ∈ C, v ∈ D' ∨ ∃ d ∈ D', G.Adj d v := by
  intro k
  induction k with
  | zero =>
    intro D hDC _ hDconn hU0
    refine ⟨D, hDC, subset_refl _, by omega, hDconn, fun v hv => ?_⟩
    by_cases hvD : v ∈ D; exact Or.inl hvD
    by_cases hvA : ∃ d ∈ D, G.Adj d v; exact Or.inr hvA
    exfalso; push Not at hvA
    have hmem : v ∈ C.filter (fun x => x ∉ D ∧ ∀ d ∈ D, ¬ G.Adj d x) := mem_filter.mpr ⟨hv, hvD, hvA⟩
    rw [card_eq_zero.mp (by omega : (C.filter _).card = 0)] at hmem; exact notMem_empty v hmem
  | succ k ih =>
    intro D hDC hw0D hDconn hUk
    let U := C.filter (fun v => v ∉ D ∧ ∀ d ∈ D, ¬ G.Adj d v)
    by_cases hU0 : U.card = 0
    · exact ⟨D, hDC, subset_refl _, by omega, hDconn, fun v hv => by
        by_cases hvD : v ∈ D; exact Or.inl hvD
        by_cases hvA : ∃ d ∈ D, G.Adj d v; exact Or.inr hvA
        exfalso; push Not at hvA
        have hmem : v ∈ U := mem_filter.mpr ⟨hv, hvD, hvA⟩
        rw [card_eq_zero.mp hU0] at hmem; exact notMem_empty v hmem⟩
    · obtain ⟨u, huU⟩ := card_pos.mp (by omega : 0 < U.card)
      have huC : u ∈ C := (mem_filter.mp huU).1; have huND : u ∉ D := (mem_filter.mp huU).2.1
      let Cov := C \ U
      have hCov_sub : Cov ⊆ C := sdiff_subset
      have hw0Cov : w0 ∈ Cov := mem_sdiff.mpr ⟨hw0C, fun h => (mem_filter.mp h).2.1 hw0D⟩
      have huNCov : u ∉ Cov := fun h => (mem_sdiff.mp h).2 huU
      obtain ⟨c, hcCov, b, hbC, hbNCov, hcb⟩ :=
        exists_edge_leaving_sub_s6 G C Cov hCconn hCov_sub hw0Cov huC huNCov
      have hcC : c ∈ C := hCov_sub hcCov
      have hc_dom : c ∈ D ∨ ∃ d ∈ D, G.Adj d c := by
        by_contra hno; push Not at hno; exact (mem_sdiff.mp hcCov).2 (mem_filter.mpr ⟨hcC, hno⟩)
      have hbU : b ∈ U := by by_contra hnb; exact hbNCov (mem_sdiff.mpr ⟨hbC, hnb⟩)
      have hcDconn : IsConnectedSet G (insert c D) := by
        rcases hc_dom with hcD | ⟨d, hdD, hdc⟩
        · rwa [insert_eq_of_mem hcD]
        · exact isConnectedSet_insert_of_adj G hDconn hdD hdc.symm
      have hcND : c ∉ D := by
        intro hcD; exact (mem_filter.mp hbU).2.2 c hcD hcb
      let U' := C.filter (fun v => v ∉ insert c D ∧ ∀ d ∈ insert c D, ¬ G.Adj d v)
      have hU'sub : U' ⊆ U.erase b := fun v hv => by
        have hvU : v ∈ U := mem_filter.mpr ⟨(mem_filter.mp hv).1, fun h => (mem_filter.mp hv).2.1 (mem_insert_of_mem h),
          fun d hd => (mem_filter.mp hv).2.2 d (mem_insert_of_mem hd)⟩
        exact mem_erase.mpr ⟨fun h => (mem_filter.mp hv).2.2 c (mem_insert_self c D) (h ▸ hcb), hvU⟩
      change U.card ≤ k + 1 at hUk; have hU'le : U'.card ≤ k := by have := card_le_card hU'sub; rw [card_erase_of_mem hbU] at this; omega
      obtain ⟨D', hD'C, hsubD, hD'c, hD'conn, hD'dom⟩ :=
        ih (insert c D) (insert_subset hcC hDC) (mem_insert_of_mem hw0D) hcDconn hU'le
      exact ⟨D', hD'C, (subset_insert c D).trans hsubD,
        by rw [card_insert_of_notMem hcND] at hD'c; omega, hD'conn, hD'dom⟩

lemma conn_dom_11_12_disjoint (G : SimpleGraph V) [DecidableRel G.Adj]
    (C nz nu : Finset V) (hC11 : 11 ≤ C.card) (hC12 : C.card ≤ 12)
    (hCconn : (G.induce (C : Set V)).Connected)
    (hnzC : nz ⊆ C) (hnuC : nu ⊆ C) (hnz_ne : nz.Nonempty) (hnu_ne : nu.Nonempty)
    (hdeg5 : ∀ v ∈ C, 5 ≤ (G.neighborFinset v ∩ C).card) :
    ∃ D ⊆ C, D.card ≤ C.card - 7 ∧ IsConnectedSet G D ∧ (D ∩ nz).Nonempty ∧ (D ∩ nu).Nonempty ∧
      ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
  classical
  obtain ⟨x, hx⟩ := hnz_ne; obtain ⟨y, hy⟩ := hnu_ne
  have hxC := hnzC hx; have hyC := hnuC hy
  let Nx := G.neighborFinset x ∩ C; let Ny := G.neighborFinset y ∩ C
  have hNx5 : 5 ≤ Nx.card := hdeg5 x hxC; have hNy5 : 5 ≤ Ny.card := hdeg5 y hyC
  by_cases hxy : x = y
  · obtain ⟨D, hDC, hxD, hDc, hDconn, hDdom⟩ := conn_dom_deg5_10_12 G C hCconn x hxC (by omega) hC12
      (fun v hv => by have := hdeg5 v hv; omega) (hdeg5 x hxC)
    exact ⟨D, hDC, hDc, hDconn, ⟨x, mem_inter.mpr ⟨hxD, hx⟩⟩, ⟨x, mem_inter.mpr ⟨hxD, hxy ▸ hy⟩⟩, hDdom⟩
  · have hfinish : ∀ (D0 : Finset V), D0 ⊆ C → x ∈ D0 → y ∈ D0 → IsConnectedSet G D0 →
        ∀ k : ℕ, D0.card + k ≤ C.card - 7 →
        (C.filter (fun v => v ∉ D0 ∧ ∀ d ∈ D0, ¬ G.Adj d v)).card ≤ k →
        ∃ D ⊆ C, D.card ≤ C.card - 7 ∧ IsConnectedSet G D ∧ (D ∩ nz).Nonempty ∧ (D ∩ nu).Nonempty ∧
          ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
      intro D0 hD0C hx0 hy0 hD0c k hbud hU
      obtain ⟨D, hDC, hsub, hDc, hDconn, hDdom⟩ := extend_cds_sub_s6 G C hCconn x hxC k D0 hD0C hx0 hD0c hU
      exact ⟨D, hDC, by omega, hDconn, ⟨x, mem_inter.mpr ⟨hsub hx0, hx⟩⟩, ⟨y, mem_inter.mpr ⟨hsub hy0, hy⟩⟩, hDdom⟩
    let Nxy := Nx ∪ Ny
    have hNxy_sub : Nxy ⊆ C := union_subset inter_subset_right inter_subset_right
    have hUncov_eq : ∀ (D0 : Finset V), x ∈ D0 → y ∈ D0 → ({x, y} ∪ Nxy) ⊆ C →
        (∀ v ∈ D0, v = x ∨ v = y ∨ v ∈ Nxy) →
        C.filter (fun v => v ∉ D0 ∧ ∀ d ∈ D0, ¬ G.Adj d v) ⊆ C \ ({x, y} ∪ Nxy) := by
      intro D0 hx0 hy0 _ _ v hv
      refine mem_sdiff.mpr ⟨(mem_filter.mp hv).1, fun h => ?_⟩
      rcases mem_union.mp h with h1 | h2
      · rcases mem_insert.mp h1 with rfl | h1'; exact (mem_filter.mp hv).2.1 hx0
        rw [mem_singleton.mp h1'] at hv; exact (mem_filter.mp hv).2.1 hy0
      · rcases mem_union.mp h2 with hnx | hny
        · exact (mem_filter.mp hv).2.2 x hx0 ((G.mem_neighborFinset x v).mp (mem_inter.mp hnx).1)
        · exact (mem_filter.mp hv).2.2 y hy0 ((G.mem_neighborFinset y v).mp (mem_inter.mp hny).1)
    by_cases hadj_xy : G.Adj x y
    · let N0 := Nxy \ {x, y}
      let U0 := C \ ({x, y} ∪ N0)
      have hxNy : x ∈ Ny := mem_inter.mpr ⟨(G.mem_neighborFinset y x).mpr hadj_xy.symm, hxC⟩
      have hyNx : y ∈ Nx := mem_inter.mpr ⟨(G.mem_neighborFinset x y).mpr hadj_xy, hyC⟩
      have hxNxy : x ∈ Nxy := mem_union_right _ hxNy
      have hyNxy : y ∈ Nxy := mem_union_left _ hyNx
      have hNxy_eq : ({x, y} ∪ N0) = Nxy := by
        ext t; simp only [N0, mem_union, mem_insert, mem_singleton, mem_sdiff]
        exact ⟨fun h => by rcases h with (rfl | rfl) | ⟨h1, _⟩; exact hxNxy; exact hyNxy; exact h1,
          fun h => by by_cases htx : t = x; exact Or.inl (Or.inl htx); by_cases hty : t = y; exact Or.inl (Or.inr hty); exact Or.inr ⟨h, fun h' => by rcases h' with rfl | rfl <;> contradiction⟩⟩
      have hN0_sub_C : N0 ⊆ C := sdiff_subset.trans hNxy_sub
      have hN0_disj : Disjoint ({x, y} : Finset V) N0 := Finset.disjoint_left.mpr fun t h1 h2 => (mem_sdiff.mp h2).2 h1
      have hN0_ge4 : 4 ≤ N0.card := by
        have h1 : Nx.erase y ⊆ N0 := fun t ht => mem_sdiff.mpr ⟨mem_union_left _ (erase_subset _ _ ht), fun h => by
          rcases mem_insert.mp h with hrf | h'; rcases hrf.symm with rfl; exact G.irrefl ((G.mem_neighborFinset x x).mp (mem_inter.mp (erase_subset _ _ ht)).1)
          exact (mem_erase.mp ht).1 (mem_singleton.mp h')⟩
        have := card_le_card h1; rw [card_erase_of_mem hyNx] at this; omega
      have hU0_card : U0.card + N0.card + 2 = C.card := by
        have hsub : {x, y} ∪ N0 ⊆ C := union_subset (insert_subset hxC (singleton_subset_iff.mpr hyC)) hN0_sub_C
        have h1 : U0.card = C.card - ({x, y} ∪ N0).card := card_sdiff_of_subset hsub
        rw [card_union_of_disjoint hN0_disj, card_pair hxy] at h1
        have h2 := card_le_card hsub; rw [card_union_of_disjoint hN0_disj, card_pair hxy] at h2; omega
      have hU0_sub_all : ∀ D0 : Finset V, x ∈ D0 → y ∈ D0 →
          C.filter (fun v => v ∉ D0 ∧ ∀ d ∈ D0, ¬ G.Adj d v) ⊆ U0 := fun D0 hx0 hy0 v hv => by
        have hvC := (mem_filter.mp hv).1; have hvND := (mem_filter.mp hv).2.1; have hvNo := (mem_filter.mp hv).2.2
        refine mem_sdiff.mpr ⟨hvC, fun h => ?_⟩
        rw [hNxy_eq] at h; rcases mem_union.mp h with h1 | h2
        · exact hvNo x hx0 ((G.mem_neighborFinset x v).mp (mem_inter.mp h1).1)
        · exact hvNo y hy0 ((G.mem_neighborFinset y v).mp (mem_inter.mp h2).1)
      by_cases hU0_le : U0.card ≤ C.card - 9
      · exact hfinish {x, y} (insert_subset hxC (singleton_subset_iff.mpr hyC)) (mem_insert_self _ _)
          (mem_insert_of_mem (mem_singleton_self _)) (isConnectedSet_pair_s6 G hadj_xy)
          U0.card (by rw [card_pair hxy]; omega) (card_le_card (hU0_sub_all {x, y} (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))))
      · have hN0_le6 : N0.card ≤ 6 := by omega
        have hU0_split : ∀ u ∈ U0, (G.neighborFinset u ∩ U0).card + (G.neighborFinset u ∩ N0).card ≥ 5 := fun u hu => by
          have huC := (mem_sdiff.mp hu).1; have huN := (mem_sdiff.mp hu).2
          have hsub : G.neighborFinset u ∩ C ⊆ (G.neighborFinset u ∩ U0) ∪ (G.neighborFinset u ∩ N0) := fun t ht => by
            have htC := (mem_inter.mp ht).2; have hut := (G.mem_neighborFinset u t).mp (mem_inter.mp ht).1
            by_cases htu : t ∈ U0; exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htu⟩)
            have ht2 : t ∈ {x, y} ∪ N0 := by by_contra hno; exact htu (mem_sdiff.mpr ⟨htC, hno⟩)
            rcases mem_union.mp ht2 with h1 | h2
            · exfalso; rw [hNxy_eq] at huN; apply huN
              rcases mem_insert.mp h1 with hrf | h1'
              · rcases hrf.symm with rfl; exact mem_union_left _ (mem_inter.mpr ⟨(G.mem_neighborFinset x u).mpr hut.symm, huC⟩)
              · rw [mem_singleton.mp h1'] at hut; exact mem_union_right _ (mem_inter.mpr ⟨(G.mem_neighborFinset y u).mpr hut.symm, huC⟩)
            · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, h2⟩)
          have h1 := (card_le_card hsub).trans (card_union_le _ _); have := hdeg5 u huC; omega
        have hN0_conn_3 : ∀ w ∈ N0, IsConnectedSet G {x, y, w} ∧ ({x, y, w} : Finset V).card ≤ 3 ∧
            {x, y, w} ⊆ C ∧ x ∈ ({x, y, w} : Finset V) ∧ y ∈ ({x, y, w} : Finset V) := by
          intro w hw
          have hwC := hN0_sub_C hw
          have hconn : IsConnectedSet G {x, y, w} := by
            rcases mem_union.mp (mem_sdiff.mp hw).1 with h1 | h2
            · exact isConnectedSet_insert_of_adj G (isConnectedSet_pair_s6 G hadj_xy) (mem_insert_self _ _)
                ((G.mem_neighborFinset x w).mp (mem_inter.mp h1).1).symm |> fun h => by convert h using 1; ext t; simp only [mem_insert, mem_singleton]; tauto
            · exact isConnectedSet_insert_of_adj G (isConnectedSet_pair_s6 G hadj_xy) (mem_insert_of_mem (mem_singleton_self _))
                ((G.mem_neighborFinset y w).mp (mem_inter.mp h2).1).symm |> fun h => by convert h using 1; ext t; simp only [mem_insert, mem_singleton]; tauto
          have hcard : ({x, y, w} : Finset V).card ≤ 3 := by
            have h1 := card_insert_le x ({y, w} : Finset V); have h2 := card_insert_le y ({w} : Finset V); simp at h2; omega
          exact ⟨hconn, hcard, insert_subset hxC (insert_subset hyC (singleton_subset_iff.mpr hwC)), by simp, by simp⟩
        have hsum_eq : ∑ w ∈ N0, (G.neighborFinset w ∩ U0).card = ∑ u ∈ U0, (G.neighborFinset u ∩ N0).card :=
          card_bipartite_eq_s6 G N0 U0
        have hw_finish : ∀ w ∈ N0, ∀ k : ℕ, 3 + k ≤ C.card - 7 →
            (U0 \ (G.neighborFinset w ∩ U0)).card ≤ k →
            ∃ D ⊆ C, D.card ≤ C.card - 7 ∧ IsConnectedSet G D ∧ (D ∩ nz).Nonempty ∧ (D ∩ nu).Nonempty ∧
              ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
          intro w hw k hbud hrem
          obtain ⟨hc, hcd, hsubC, hx3, hy3⟩ := hN0_conn_3 w hw
          refine hfinish {x, y, w} hsubC hx3 hy3 hc k (by omega) ?_
          refine (card_le_card fun v hv => ?_).trans hrem
          have hvU := hU0_sub_all {x, y, w} hx3 hy3 hv
          exact mem_sdiff.mpr ⟨hvU, fun h => (mem_filter.mp hv).2.2 w (by simp) ((G.mem_neighborFinset w v).mp (mem_inter.mp h).1)⟩
        have hww_finish : ∀ w1 ∈ N0, ∀ w2 ∈ N0, ∀ k : ℕ, 4 + k ≤ C.card - 7 →
            ((U0 \ (G.neighborFinset w1 ∩ U0)) \ (G.neighborFinset w2 ∩ U0)).card ≤ k →
            ∃ D ⊆ C, D.card ≤ C.card - 7 ∧ IsConnectedSet G D ∧ (D ∩ nz).Nonempty ∧ (D ∩ nu).Nonempty ∧
              ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
          intro w1 hw1 w2 hw2 k hbud hrem
          obtain ⟨hc1, _, hsub1, hx3, hy3⟩ := hN0_conn_3 w1 hw1
          have hw2_adj : G.Adj x w2 ∨ G.Adj y w2 := by
            rcases mem_union.mp (mem_sdiff.mp hw2).1 with h1 | h2
            · exact Or.inl ((G.mem_neighborFinset x w2).mp (mem_inter.mp h1).1)
            · exact Or.inr ((G.mem_neighborFinset y w2).mp (mem_inter.mp h2).1)
          have hc2 : IsConnectedSet G {x, y, w1, w2} := by
            have hconn : IsConnectedSet G (insert w2 {x, y, w1}) := by
              rcases hw2_adj with h | h
              · exact isConnectedSet_insert_of_adj G hc1 (mem_insert_self _ _) h.symm
              · exact isConnectedSet_insert_of_adj G hc1 (mem_insert_of_mem (mem_insert_self _ _)) h.symm
            convert hconn using 1; ext t; simp only [mem_insert, mem_singleton]
            by_cases h1 : t = x <;> by_cases h2 : t = y <;> by_cases h3 : t = w1 <;> by_cases h4 : t = w2 <;> simp [h1, h2, h3, h4]
          have hcd2 : ({x, y, w1, w2} : Finset V).card ≤ 4 := by
            have h1 := card_insert_le x ({y, w1, w2} : Finset V); have h2 := card_insert_le y ({w1, w2} : Finset V)
            have h3 := card_insert_le w1 ({w2} : Finset V); simp at h3; omega
          refine hfinish {x, y, w1, w2} (insert_subset hxC (insert_subset hyC (insert_subset (hN0_sub_C hw1) (singleton_subset_iff.mpr (hN0_sub_C hw2)))))
            (by simp) (by simp) hc2 k (by omega) ?_
          refine (card_le_card fun v hv => ?_).trans hrem
          have hvU := hU0_sub_all {x, y, w1, w2} (by simp) (by simp) hv
          exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hvU, fun h => (mem_filter.mp hv).2.2 w1 (by simp) ((G.mem_neighborFinset w1 v).mp (mem_inter.mp h).1)⟩,
            fun h => (mem_filter.mp hv).2.2 w2 (by simp) ((G.mem_neighborFinset w2 v).mp (mem_inter.mp h).1)⟩
        have hwu_finish : ∀ u ∈ U0, ∀ w ∈ N0, G.Adj w u → ∀ k : ℕ, 4 + k ≤ C.card - 7 →
            ((U0.erase u) \ (G.neighborFinset u ∩ U0)).card ≤ k →
            ∃ D ⊆ C, D.card ≤ C.card - 7 ∧ IsConnectedSet G D ∧ (D ∩ nz).Nonempty ∧ (D ∩ nu).Nonempty ∧
              ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
          intro u hu w hw hwu k hbud hrem
          obtain ⟨hc1, _, hsub1, _, _⟩ := hN0_conn_3 w hw
          have hc2 : IsConnectedSet G {x, y, w, u} := by
            have hconn := isConnectedSet_insert_of_adj G hc1 (by simp : w ∈ ({x, y, w} : Finset V)) hwu.symm
            convert hconn using 1; ext t; simp only [mem_insert, mem_singleton]; tauto
          have hcd2 : ({x, y, w, u} : Finset V).card ≤ 4 := by
            have h1 := card_insert_le x ({y, w, u} : Finset V); have h2 := card_insert_le y ({w, u} : Finset V)
            have h3 := card_insert_le w ({u} : Finset V); simp at h3; omega
          refine hfinish {x, y, w, u} (insert_subset hxC (insert_subset hyC (insert_subset (hN0_sub_C hw) (singleton_subset_iff.mpr (mem_sdiff.mp hu).1))))
            (by simp) (by simp) hc2 k (by omega) ?_
          refine (card_le_card fun v hv => ?_).trans hrem
          have hvU := hU0_sub_all {x, y, w, u} (by simp) (by simp) hv
          exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => (mem_filter.mp hv).2.1 (by simp [h]), hvU⟩,
            fun h => (mem_filter.mp hv).2.2 u (by simp) ((G.mem_neighborFinset u v).mp (mem_inter.mp h).1)⟩
        have hU0_hit_N : ∀ u ∈ U0, (G.neighborFinset u ∩ U0).card ≤ U0.card - 1 := fun u hu =>
          (card_le_card fun t ht => mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset u t).mp (mem_inter.mp ht).1)).symm, (mem_inter.mp ht).2⟩).trans
            (by rw [card_erase_of_mem hu])
        by_cases hC11' : C.card = 11
        · have hU_cases : U0.card = 3 ∨ U0.card = 4 ∨ U0.card = 5 := by omega
          rcases hU_cases with h3 | h4 | h5
          · have hN6 : N0.card = 6 := by omega
            have hsum_ge9 : 9 ≤ ∑ u ∈ U0, (G.neighborFinset u ∩ N0).card := by
              calc 9 = ∑ _u ∈ U0, 3 := by rw [sum_const, smul_eq_mul, h3]
                _ ≤ _ := sum_le_sum fun u hu => by have := hU0_split u hu; have := hU0_hit_N u hu; omega
            have hex_w2 : ∃ w ∈ N0, 2 ≤ (G.neighborFinset w ∩ U0).card := by
              by_contra hno; push Not at hno
              have hle6 : ∑ w ∈ N0, (G.neighborFinset w ∩ U0).card ≤ 6 := by
                calc _ ≤ ∑ _w ∈ N0, 1 := sum_le_sum fun w hw => by have := hno w hw; omega
                  _ = 6 := by simp [hN6]
              omega
            obtain ⟨w, hw, hw2⟩ := hex_w2
            exact hw_finish w hw 1 (by omega) (by rw [card_sdiff_of_subset inter_subset_right]; omega)
          · have hN5 : N0.card = 5 := by omega
            by_cases hex_u3 : ∃ u ∈ U0, 3 ≤ (G.neighborFinset u ∩ U0).card
            · obtain ⟨u, hu, hu3⟩ := hex_u3
              have hN_ge2 : 2 ≤ (G.neighborFinset u ∩ N0).card := by have := hU0_split u hu; have := hU0_hit_N u hu; omega
              obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset u ∩ N0).card)
              exact hwu_finish u hu w (mem_inter.mp hw).2 ((G.mem_neighborFinset u w).mp (mem_inter.mp hw).1).symm 0 (by omega)
                (by rw [card_sdiff_of_subset (fun t ht => mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset u t).mp (mem_inter.mp ht).1)).symm, (mem_inter.mp ht).2⟩),
                  card_erase_of_mem hu]; omega)
            · push Not at hex_u3
              have hsum_ge12 : 12 ≤ ∑ u ∈ U0, (G.neighborFinset u ∩ N0).card := by
                calc 12 = ∑ _u ∈ U0, 3 := by rw [sum_const, smul_eq_mul, h4]
                  _ ≤ _ := sum_le_sum fun u hu => by have := hU0_split u hu; have := hex_u3 u hu; omega
              have hex_w3 : ∃ w ∈ N0, 3 ≤ (G.neighborFinset w ∩ U0).card := by
                by_contra hno; push Not at hno
                have hle10 : ∑ w ∈ N0, (G.neighborFinset w ∩ U0).card ≤ 10 := by
                  calc _ ≤ ∑ _w ∈ N0, 2 := sum_le_sum fun w hw => by have := hno w hw; omega
                    _ = 10 := by simp [hN5]
                omega
              obtain ⟨w, hw, hw3⟩ := hex_w3
              exact hw_finish w hw 1 (by omega) (by rw [card_sdiff_of_subset inter_subset_right]; omega)
          · have hN4 : N0.card = 4 := by omega
            by_cases hex_u4 : ∃ u ∈ U0, 4 ≤ (G.neighborFinset u ∩ U0).card
            · obtain ⟨u, hu, hu4⟩ := hex_u4
              have hN_ge1 : 1 ≤ (G.neighborFinset u ∩ N0).card := by have := hU0_split u hu; have := hU0_hit_N u hu; omega
              obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset u ∩ N0).card)
              exact hwu_finish u hu w (mem_inter.mp hw).2 ((G.mem_neighborFinset u w).mp (mem_inter.mp hw).1).symm 0 (by omega)
                (by rw [card_sdiff_of_subset (fun t ht => mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset u t).mp (mem_inter.mp ht).1)).symm, (mem_inter.mp ht).2⟩),
                  card_erase_of_mem hu]; omega)
            · push Not at hex_u4
              have hu_ge2 : ∀ u ∈ U0, 2 ≤ (G.neighborFinset u ∩ N0).card := fun u hu => by
                have := hU0_split u hu; have := hex_u4 u hu; omega
              have hsum_ge10 : 10 ≤ ∑ u ∈ U0, (G.neighborFinset u ∩ N0).card := by
                calc 10 = ∑ _u ∈ U0, 2 := by rw [sum_const, smul_eq_mul, h5]
                  _ ≤ _ := sum_le_sum hu_ge2
              have hex_w3 : ∃ w ∈ N0, 3 ≤ (G.neighborFinset w ∩ U0).card := by
                by_contra hno; push Not at hno
                have hle8 : ∑ w ∈ N0, (G.neighborFinset w ∩ U0).card ≤ 8 := by
                  calc _ ≤ ∑ _w ∈ N0, 2 := sum_le_sum fun w hw => by have := hno w hw; omega
                    _ = 8 := by simp [hN4]
                omega
              obtain ⟨w1, hw1, hw1_3⟩ := hex_w3
              let R := U0 \ (G.neighborFinset w1 ∩ U0)
              have hR_le2 : R.card ≤ 2 := by rw [card_sdiff_of_subset inter_subset_right]; omega
              by_cases hR1 : R.card ≤ 1
              · exact hw_finish w1 hw1 1 (by omega) hR1
              · have hR2 : R.card = 2 := by omega
                obtain ⟨r1, hr1, r2, hr2, hr12⟩ := one_lt_card.mp (by omega : 1 < R.card)
                have hr1U := (mem_sdiff.mp hr1).1; have hr2U := (mem_sdiff.mp hr2).1
                have hr1_nw : w1 ∉ G.neighborFinset r1 ∩ N0 := fun h =>
                  (mem_sdiff.mp hr1).2 (mem_inter.mpr ⟨(G.mem_neighborFinset w1 r1).mpr ((G.mem_neighborFinset r1 w1).mp (mem_inter.mp h).1).symm, hr1U⟩)
                have hr2_nw : w1 ∉ G.neighborFinset r2 ∩ N0 := fun h =>
                  (mem_sdiff.mp hr2).2 (mem_inter.mpr ⟨(G.mem_neighborFinset w1 r2).mpr ((G.mem_neighborFinset r2 w1).mp (mem_inter.mp h).1).symm, hr2U⟩)
                have hsub1 : G.neighborFinset r1 ∩ N0 ⊆ N0.erase w1 := fun t ht => mem_erase.mpr ⟨fun h => hr1_nw (h ▸ ht), (mem_inter.mp ht).2⟩
                have hsub2 : G.neighborFinset r2 ∩ N0 ⊆ N0.erase w1 := fun t ht => mem_erase.mpr ⟨fun h => hr2_nw (h ▸ ht), (mem_inter.mp ht).2⟩
                have hex_w2 : ((G.neighborFinset r1 ∩ N0) ∩ (G.neighborFinset r2 ∩ N0)).Nonempty := by
                  by_contra h0; rw [not_nonempty_iff_eq_empty] at h0
                  have hdj : Disjoint (G.neighborFinset r1 ∩ N0) (G.neighborFinset r2 ∩ N0) :=
                    Finset.disjoint_left.mpr fun t h1 h2 => notMem_empty t (h0 ▸ mem_inter.mpr ⟨h1, h2⟩)
                  have h1 := card_le_card (union_subset hsub1 hsub2)
                  rw [card_union_of_disjoint hdj, card_erase_of_mem hw1, hN4] at h1
                  have := hu_ge2 r1 hr1U; have := hu_ge2 r2 hr2U; omega
                obtain ⟨w2, hw2⟩ := hex_w2
                have hw2N := (mem_inter.mp (mem_inter.mp hw2).1).2
                have hw2r1 := (G.mem_neighborFinset w2 r1).mpr ((G.mem_neighborFinset r1 w2).mp (mem_inter.mp (mem_inter.mp hw2).1).1).symm
                have hw2r2 := (G.mem_neighborFinset w2 r2).mpr ((G.mem_neighborFinset r2 w2).mp (mem_inter.mp (mem_inter.mp hw2).2).1).symm
                exact hww_finish w1 hw1 w2 hw2N 0 (by omega) (by
                  rw [card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun t ht => by
                    have htR : t ∈ ({r1, r2} : Finset V) := (eq_of_subset_of_card_le (insert_subset hr1 (singleton_subset_iff.mpr hr2))
                      (by rw [card_pair hr12, hR2])).symm ▸ (mem_sdiff.mp ht).1
                    rcases mem_insert.mp htR with htr1 | h'
                    · exact (mem_sdiff.mp ht).2 (mem_inter.mpr ⟨htr1 ▸ hw2r1, htr1 ▸ hr1U⟩)
                    · have htr2 := mem_singleton.mp h'; exact (mem_sdiff.mp ht).2 (mem_inter.mpr ⟨htr2 ▸ hw2r2, htr2 ▸ hr2U⟩))])
        · have hC12' : C.card = 12 := by omega
          have hU_cases : U0.card = 4 ∨ U0.card = 5 ∨ U0.card = 6 := by omega
          rcases hU_cases with h4 | h5 | h6
          · have hN6 : N0.card = 6 := by omega
            have hsum_ge8 : 8 ≤ ∑ u ∈ U0, (G.neighborFinset u ∩ N0).card := by
              calc 8 = ∑ _u ∈ U0, 2 := by rw [sum_const, smul_eq_mul, h4]
                _ ≤ _ := sum_le_sum fun u hu => by have := hU0_split u hu; have := hU0_hit_N u hu; omega
            have hex_w2 : ∃ w ∈ N0, 2 ≤ (G.neighborFinset w ∩ U0).card := by
              by_contra hno; push Not at hno
              have hle6 : ∑ w ∈ N0, (G.neighborFinset w ∩ U0).card ≤ 6 := by
                calc _ ≤ ∑ _w ∈ N0, 1 := sum_le_sum fun w hw => by have := hno w hw; omega
                  _ = 6 := by simp [hN6]
              omega
            obtain ⟨w, hw, hw2⟩ := hex_w2
            exact hw_finish w hw 2 (by omega) (by rw [card_sdiff_of_subset inter_subset_right]; omega)
          · have hN5 : N0.card = 5 := by omega
            by_cases hex_u4 : ∃ u ∈ U0, 4 ≤ (G.neighborFinset u ∩ U0).card
            · obtain ⟨u, hu, hu4⟩ := hex_u4
              have hN_ge1 : 1 ≤ (G.neighborFinset u ∩ N0).card := by have := hU0_split u hu; have := hU0_hit_N u hu; omega
              obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset u ∩ N0).card)
              exact hwu_finish u hu w (mem_inter.mp hw).2 ((G.mem_neighborFinset u w).mp (mem_inter.mp hw).1).symm 0 (by omega)
                (by rw [card_sdiff_of_subset (fun t ht => mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset u t).mp (mem_inter.mp ht).1)).symm, (mem_inter.mp ht).2⟩),
                  card_erase_of_mem hu]; omega)
            · push Not at hex_u4
              have hu_ge2 : ∀ u ∈ U0, 2 ≤ (G.neighborFinset u ∩ N0).card := fun u hu => by have := hU0_split u hu; have := hex_u4 u hu; omega
              have hsum_ge10 : 10 ≤ ∑ u ∈ U0, (G.neighborFinset u ∩ N0).card := by
                calc 10 = ∑ _u ∈ U0, 2 := by rw [sum_const, smul_eq_mul, h5]
                  _ ≤ _ := sum_le_sum hu_ge2
              have hex_w2 : ∃ w ∈ N0, 2 ≤ (G.neighborFinset w ∩ U0).card := by
                by_contra hno; push Not at hno
                have hle5 : ∑ w ∈ N0, (G.neighborFinset w ∩ U0).card ≤ 5 := by
                  calc _ ≤ ∑ _w ∈ N0, 1 := sum_le_sum fun w hw => by have := hno w hw; omega
                    _ = 5 := by simp [hN5]
                omega
              obtain ⟨w1, hw1, hw1_2⟩ := hex_w2
              let R := U0 \ (G.neighborFinset w1 ∩ U0)
              have hR_le3 : R.card ≤ 3 := by rw [card_sdiff_of_subset inter_subset_right]; omega
              by_cases hR2 : R.card ≤ 2
              · exact hw_finish w1 hw1 2 (by omega) hR2
              · have hR3 : R.card = 3 := by omega
                have hsum_R : ∑ w ∈ N0.erase w1, (G.neighborFinset w ∩ R).card = ∑ r ∈ R, (G.neighborFinset r ∩ N0.erase w1).card :=
                  card_bipartite_eq_s6 G (N0.erase w1) R
                have hR_ge6 : 6 ≤ ∑ r ∈ R, (G.neighborFinset r ∩ N0.erase w1).card := by
                  calc 6 = ∑ _r ∈ R, 2 := by rw [sum_const, smul_eq_mul, hR3]
                    _ ≤ _ := sum_le_sum fun r hr => by
                        have hrU := (mem_sdiff.mp hr).1
                        have heq : G.neighborFinset r ∩ N0.erase w1 = G.neighborFinset r ∩ N0 := by
                          ext t; simp only [mem_inter, mem_erase, G.mem_neighborFinset]
                          exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, fun h => (mem_sdiff.mp hr).2
                            (mem_inter.mpr ⟨(G.mem_neighborFinset w1 r).mpr (h ▸ h1).symm, hrU⟩), h2⟩⟩
                        rw [heq]; exact hu_ge2 r hrU
                have hex_w2 : ∃ w2 ∈ N0.erase w1, 2 ≤ (G.neighborFinset w2 ∩ R).card := by
                  by_contra hno; push Not at hno
                  have hle4 : ∑ w ∈ N0.erase w1, (G.neighborFinset w ∩ R).card ≤ 4 := by
                    calc _ ≤ ∑ _w ∈ N0.erase w1, 1 := sum_le_sum fun w hw => by have := hno w hw; omega
                      _ = 4 := by simp [card_erase_of_mem hw1, hN5]
                  omega
                obtain ⟨w2, hw2, hw2_2⟩ := hex_w2
                exact hww_finish w1 hw1 w2 (mem_erase.mp hw2).2 1 (by omega) (by
                  have heq : R \ (G.neighborFinset w2 ∩ U0) = R \ (G.neighborFinset w2 ∩ R) := by ext t; simp only [mem_sdiff, mem_inter]; constructor <;> rintro ⟨h1, h2⟩ <;> [exact ⟨h1, fun ⟨h3, _⟩ => h2 ⟨h3, (mem_sdiff.mp h1).1⟩⟩; exact ⟨h1, fun ⟨h3, h4⟩ => h2 ⟨h3, h1⟩⟩]
                  rw [heq, card_sdiff_of_subset inter_subset_right]; have := hw2_2; omega)
          · have hN4 : N0.card = 4 := by omega
            by_cases hex_u4 : ∃ u ∈ U0, 4 ≤ (G.neighborFinset u ∩ U0).card
            · obtain ⟨u, hu, hu4⟩ := hex_u4
              by_cases hN_pos : 0 < (G.neighborFinset u ∩ N0).card
              · obtain ⟨w, hw⟩ := card_pos.mp hN_pos
                exact hwu_finish u hu w (mem_inter.mp hw).2 ((G.mem_neighborFinset u w).mp (mem_inter.mp hw).1).symm 1 (by omega)
                  (by rw [card_sdiff_of_subset (fun t ht => mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset u t).mp (mem_inter.mp ht).1)).symm, (mem_inter.mp ht).2⟩),
                    card_erase_of_mem hu]; omega)
              · have hN0_0 : (G.neighborFinset u ∩ N0).card = 0 := by omega
                have hu5 : (G.neighborFinset u ∩ U0).card = 5 := by have := hU0_split u hu; have := hU0_hit_N u hu; omega
                have hsub_all : G.neighborFinset u ∩ U0 = U0.erase u := eq_of_subset_of_card_le
                  (fun t ht => mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset u t).mp (mem_inter.mp ht).1)).symm, (mem_inter.mp ht).2⟩)
                  (by rw [card_erase_of_mem hu, h6, hu5])
                obtain ⟨x', hx'Cov, v, hvC, hvnCov, hx'v⟩ := exists_edge_leaving_sub_s6 G C ({x, y} ∪ N0) hCconn
                  (union_subset (insert_subset hxC (singleton_subset_iff.mpr hyC)) hN0_sub_C) (mem_union_left _ (mem_insert_self _ _)) (mem_sdiff.mp hu).1 (mem_sdiff.mp hu).2
                have hvU : v ∈ U0 := mem_sdiff.mpr ⟨hvC, hvnCov⟩
                have hx'N : x' ∈ N0 := by
                  rcases mem_union.mp hx'Cov with hxy' | hN'
                  · exfalso; apply hvnCov; rw [hNxy_eq]
                    rcases mem_insert.mp hxy' with hx'x | hy'
                    · exact mem_union_left _ (mem_inter.mpr ⟨(G.mem_neighborFinset x v).mpr (hx'x ▸ hx'v), hvC⟩)
                    · rw [mem_singleton.mp hy'] at hx'v; exact mem_union_right _ (mem_inter.mpr ⟨(G.mem_neighborFinset y v).mpr hx'v, hvC⟩)
                  · exact hN'
                have hvu : v ≠ u := fun h => by
                  rw [h] at hx'v; exact absurd (card_pos.mpr ⟨x', mem_inter.mpr ⟨(G.mem_neighborFinset u x').mpr hx'v.symm, hx'N⟩⟩) (by omega)
                have huv_adj : G.Adj v u := ((G.mem_neighborFinset u v).mp (mem_inter.mp (hsub_all ▸ mem_erase.mpr ⟨hvu, hvU⟩)).1).symm
                obtain ⟨hc3, _, hsub3, hx3, hy3⟩ := hN0_conn_3 x' hx'N
                have hc5 : IsConnectedSet G {x, y, x', v, u} := by
                  have hc4' : IsConnectedSet G (insert v {x, y, x'}) := isConnectedSet_insert_of_adj G hc3 (by simp) hx'v.symm
                  have hc5' : IsConnectedSet G (insert u (insert v {x, y, x'})) := isConnectedSet_insert_of_adj G hc4' (mem_insert_self _ _) huv_adj.symm
                  convert hc5' using 1; ext t; simp only [mem_insert, mem_singleton]; by_cases c1 : t = x <;> by_cases c2 : t = y <;> by_cases c3 : t = x' <;> by_cases c4 : t = v <;> by_cases c5 : t = u <;> simp [c1, c2, c3, c4, c5]
                have hd5 : ({x, y, x', v, u} : Finset V).card ≤ 5 := by
                  have h1' := card_insert_le x ({y, x', v, u} : Finset V); have h2' := card_insert_le y ({x', v, u} : Finset V)
                  have h3' := card_insert_le x' ({v, u} : Finset V); have h4' := card_insert_le v ({u} : Finset V); simp at h4'; omega
                refine hfinish {x, y, x', v, u} (insert_subset hxC (insert_subset hyC (insert_subset (hN0_sub_C hx'N) (insert_subset hvC (singleton_subset_iff.mpr (mem_sdiff.mp hu).1)))))
                  (by simp) (by simp) hc5 0 (by omega) ?_
                rw [card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun t ht => by
                  have htU := hU0_sub_all {x, y, x', v, u} (by simp) (by simp) ht
                  by_cases htu : t = u; exact (mem_filter.mp ht).2.1 (by simp [htu])
                  exact (mem_filter.mp ht).2.2 u (by simp) ((G.mem_neighborFinset u t).mp (mem_inter.mp (hsub_all ▸ mem_erase.mpr ⟨htu, htU⟩)).1))]
            · push Not at hex_u4
              have hu_ge2 : ∀ u ∈ U0, 2 ≤ (G.neighborFinset u ∩ N0).card := fun u hu => by have := hU0_split u hu; have := hex_u4 u hu; omega
              have hsum_ge12 : 12 ≤ ∑ u ∈ U0, (G.neighborFinset u ∩ N0).card := by
                calc 12 = ∑ _u ∈ U0, 2 := by rw [sum_const, smul_eq_mul, h6]
                  _ ≤ _ := sum_le_sum hu_ge2
              have hex_w3 : ∃ w ∈ N0, 3 ≤ (G.neighborFinset w ∩ U0).card := by
                by_contra hno; push Not at hno
                have hle8 : ∑ w ∈ N0, (G.neighborFinset w ∩ U0).card ≤ 8 := by
                  calc _ ≤ ∑ _w ∈ N0, 2 := sum_le_sum fun w hw => by have := hno w hw; omega
                    _ = 8 := by simp [hN4]
                omega
              obtain ⟨w1, hw1, hw1_3⟩ := hex_w3
              let R := U0 \ (G.neighborFinset w1 ∩ U0)
              have hR_le3 : R.card ≤ 3 := by rw [card_sdiff_of_subset inter_subset_right]; omega
              by_cases hR2 : R.card ≤ 2
              · exact hw_finish w1 hw1 2 (by omega) hR2
              · have hR3 : R.card = 3 := by omega
                have hsum_R : ∑ w ∈ N0.erase w1, (G.neighborFinset w ∩ R).card = ∑ r ∈ R, (G.neighborFinset r ∩ N0.erase w1).card :=
                  card_bipartite_eq_s6 G (N0.erase w1) R
                have hR_ge6 : 6 ≤ ∑ r ∈ R, (G.neighborFinset r ∩ N0.erase w1).card := by
                  calc 6 = ∑ _r ∈ R, 2 := by rw [sum_const, smul_eq_mul, hR3]
                    _ ≤ _ := sum_le_sum fun r hr => by
                        have hrU := (mem_sdiff.mp hr).1
                        have heq : G.neighborFinset r ∩ N0.erase w1 = G.neighborFinset r ∩ N0 := by
                          ext t; simp only [mem_inter, mem_erase, G.mem_neighborFinset]
                          exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, fun h => (mem_sdiff.mp hr).2
                            (mem_inter.mpr ⟨(G.mem_neighborFinset w1 r).mpr (h ▸ h1).symm, hrU⟩), h2⟩⟩
                        rw [heq]; exact hu_ge2 r hrU
                have hex_w2 : ∃ w2 ∈ N0.erase w1, 2 ≤ (G.neighborFinset w2 ∩ R).card := by
                  by_contra hno; push Not at hno
                  have hle3 : ∑ w ∈ N0.erase w1, (G.neighborFinset w ∩ R).card ≤ 3 := by
                    calc _ ≤ ∑ _w ∈ N0.erase w1, 1 := sum_le_sum fun w hw => by have := hno w hw; omega
                      _ = 3 := by simp [card_erase_of_mem hw1, hN4]
                  omega
                obtain ⟨w2, hw2, hw2_2⟩ := hex_w2
                exact hww_finish w1 hw1 w2 (mem_erase.mp hw2).2 1 (by omega) (by
                  have heq : R \ (G.neighborFinset w2 ∩ U0) = R \ (G.neighborFinset w2 ∩ R) := by ext t; simp only [mem_sdiff, mem_inter]; constructor <;> rintro ⟨h1, h2⟩ <;> [exact ⟨h1, fun ⟨h3, _⟩ => h2 ⟨h3, (mem_sdiff.mp h1).1⟩⟩; exact ⟨h1, fun ⟨h3, h4⟩ => h2 ⟨h3, h1⟩⟩]
                  rw [heq, card_sdiff_of_subset inter_subset_right]; have := hw2_2; omega)
    · -- ¬ G.Adj x y:
      by_cases hex_a : (Nx ∩ Ny).Nonempty
      · obtain ⟨a, ha⟩ := hex_a
        have hax : G.Adj a x := ((G.mem_neighborFinset x a).mp (mem_inter.mp (mem_inter.mp ha).1).1).symm
        have hay : G.Adj a y := ((G.mem_neighborFinset y a).mp (mem_inter.mp (mem_inter.mp ha).2).1).symm
        have haC : a ∈ C := (mem_inter.mp (mem_inter.mp ha).1).2
        have hax_ne : a ≠ x := hax.ne; have hay_ne : a ≠ y := hay.ne
        let U0 := C \ ({x, a, y} ∪ Nxy)
        have hx_nNxy : x ∉ Nxy := fun h => by
          rcases mem_union.mp h with h1 | h2
          · exact G.irrefl ((G.mem_neighborFinset x x).mp (mem_inter.mp h1).1)
          · exact hadj_xy ((G.mem_neighborFinset y x).mp (mem_inter.mp h2).1).symm
        have hy_nNxy : y ∉ Nxy := fun h => by
          rcases mem_union.mp h with h1 | h2
          · exact hadj_xy ((G.mem_neighborFinset x y).mp (mem_inter.mp h1).1)
          · exact G.irrefl ((G.mem_neighborFinset y y).mp (mem_inter.mp h2).1)
        have ha_in_Nxy : a ∈ Nxy := mem_union_left _ (mem_inter.mp ha).1
        have hU0_eq : ({x, a, y} ∪ Nxy) = insert x (insert y Nxy) := by
          ext t; simp only [mem_union, mem_insert, mem_singleton]
          exact ⟨fun h => by rcases h with (rfl | rfl | rfl) | h'; exact Or.inl rfl; exact Or.inr (Or.inr ha_in_Nxy); exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr h'),
            fun h => by rcases h with rfl | rfl | h'; exact Or.inl (Or.inl rfl); exact Or.inl (Or.inr (Or.inr rfl)); exact Or.inr h'⟩
        have hNxy_ge5 : 5 ≤ Nxy.card := hNx5.trans (card_le_card subset_union_left)
        have hU0_card : U0.card + Nxy.card + 2 = C.card := by
          have hsub : insert x (insert y Nxy) ⊆ C := insert_subset hxC (insert_subset hyC hNxy_sub)
          have h1 : U0.card = C.card - (insert x (insert y Nxy)).card := by dsimp only [U0]; rw [hU0_eq]; exact card_sdiff_of_subset hsub
          rw [card_insert_of_notMem (by simp [hxy, hx_nNxy]), card_insert_of_notMem hy_nNxy] at h1
          have h2 := card_le_card hsub; rw [card_insert_of_notMem (by simp [hxy, hx_nNxy]), card_insert_of_notMem hy_nNxy] at h2; omega
        have hU0_sub_all : ∀ D0 : Finset V, x ∈ D0 → y ∈ D0 →
            C.filter (fun v => v ∉ D0 ∧ ∀ d ∈ D0, ¬ G.Adj d v) ⊆ U0 := fun D0 hx0 hy0 v hv => by
          have hvC := (mem_filter.mp hv).1; have hvND := (mem_filter.mp hv).2.1; have hvNo := (mem_filter.mp hv).2.2
          refine mem_sdiff.mpr ⟨hvC, fun h => ?_⟩
          rw [hU0_eq] at h; rcases mem_insert.mp h with rfl | h1; exact hvND hx0
          rcases mem_insert.mp h1 with rfl | h2; exact hvND hy0
          rcases mem_union.mp h2 with h1' | h2'
          · exact hvNo x hx0 ((G.mem_neighborFinset x v).mp (mem_inter.mp h1').1)
          · exact hvNo y hy0 ((G.mem_neighborFinset y v).mp (mem_inter.mp h2').1)
        have ha3_conn : ∀ a' ∈ Nx ∩ Ny, IsConnectedSet G {x, a', y} := fun a' ha' => by
          have h1 := ((G.mem_neighborFinset x a').mp (mem_inter.mp (mem_inter.mp ha').1).1)
          have h2 := ((G.mem_neighborFinset y a').mp (mem_inter.mp (mem_inter.mp ha').2).1)
          have hc : IsConnectedSet G (insert y {x, a'}) := isConnectedSet_insert_of_adj G (isConnectedSet_pair_s6 G h1) (mem_insert_of_mem (mem_singleton_self _)) h2
          convert hc using 1; ext t; simp only [mem_insert, mem_singleton]
          by_cases c1 : t = x <;> by_cases c2 : t = a' <;> by_cases c3 : t = y <;> simp [c1, c2, c3]
        have h3_card : ∀ a' : V, ({x, a', y} : Finset V).card ≤ 3 := fun a' => by
          have h1 := card_insert_le x ({a', y} : Finset V); have h2 := card_insert_le a' ({y} : Finset V); simp at h2; omega
        by_cases hU0_le : U0.card ≤ C.card - 10
        · exact hfinish {x, a, y} (insert_subset hxC (insert_subset haC (singleton_subset_iff.mpr hyC)))
            (by simp) (by simp) (ha3_conn a ha) U0.card (by have := h3_card a; omega)
            (card_le_card (hU0_sub_all {x, a, y} (by simp) (by simp)))
        · have hNxy_le7 : Nxy.card ≤ 7 := by omega
          have hU0_split : ∀ u ∈ U0, (G.neighborFinset u ∩ U0).card + (G.neighborFinset u ∩ Nxy).card ≥ 5 := fun u hu => by
            have huC := (mem_sdiff.mp hu).1; have huN := (mem_sdiff.mp hu).2
            have hsub : G.neighborFinset u ∩ C ⊆ (G.neighborFinset u ∩ U0) ∪ (G.neighborFinset u ∩ Nxy) := fun t ht => by
              have htC := (mem_inter.mp ht).2; have hut := (G.mem_neighborFinset u t).mp (mem_inter.mp ht).1
              by_cases htu : t ∈ U0; exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htu⟩)
              have ht2 : t ∈ insert x (insert y Nxy) := by rw [← hU0_eq]; by_contra hno; exact htu (mem_sdiff.mpr ⟨htC, hno⟩)
              rcases mem_insert.mp ht2 with htx | h1
              · exfalso; apply huN; rw [hU0_eq]; exact mem_insert_of_mem (mem_insert_of_mem (mem_union_left _
                  (mem_inter.mpr ⟨(G.mem_neighborFinset x u).mpr (htx ▸ hut).symm, huC⟩)))
              · rcases mem_insert.mp h1 with hty | h2
                · exfalso; apply huN; rw [hU0_eq]; exact mem_insert_of_mem (mem_insert_of_mem (mem_union_right _
                    (mem_inter.mpr ⟨(G.mem_neighborFinset y u).mpr (hty ▸ hut).symm, huC⟩)))
                · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, h2⟩)
            have h1 := (card_le_card hsub).trans (card_union_le _ _); have := hdeg5 u huC; omega
          have hU0_hit_N : ∀ u ∈ U0, (G.neighborFinset u ∩ U0).card ≤ U0.card - 1 := fun u hu =>
            (card_le_card fun t ht => mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset u t).mp (mem_inter.mp ht).1)).symm, (mem_inter.mp ht).2⟩).trans
              (by rw [card_erase_of_mem hu])
          have hw4_finish : ∀ a' ∈ Nx ∩ Ny, ∀ w ∈ Nxy, ∀ k : ℕ, 4 + k ≤ C.card - 7 →
              (U0 \ (G.neighborFinset w ∩ U0)).card ≤ k →
              ∃ D ⊆ C, D.card ≤ C.card - 7 ∧ IsConnectedSet G D ∧ (D ∩ nz).Nonempty ∧ (D ∩ nu).Nonempty ∧
                ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
            intro a' ha' w hw k hbud hrem
            have hw_adj : G.Adj x w ∨ G.Adj y w := by
              rcases mem_union.mp hw with h1 | h2
              · exact Or.inl ((G.mem_neighborFinset x w).mp (mem_inter.mp h1).1)
              · exact Or.inr ((G.mem_neighborFinset y w).mp (mem_inter.mp h2).1)
            have hc4 : IsConnectedSet G {x, a', y, w} := by
              have hc : IsConnectedSet G (insert w {x, a', y}) := by
                rcases hw_adj with h | h
                · exact isConnectedSet_insert_of_adj G (ha3_conn a' ha') (mem_insert_self _ _) h.symm
                · exact isConnectedSet_insert_of_adj G (ha3_conn a' ha') (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))) h.symm
              convert hc using 1; ext t; simp only [mem_insert, mem_singleton]
              by_cases c1 : t = x <;> by_cases c2 : t = a' <;> by_cases c3 : t = y <;> by_cases c4 : t = w <;> simp [c1, c2, c3, c4]
            have hd4 : ({x, a', y, w} : Finset V).card ≤ 4 := by
              have h1 := card_insert_le x ({a', y, w} : Finset V); have h2 := card_insert_le a' ({y, w} : Finset V)
              have h3 := card_insert_le y ({w} : Finset V); simp at h3; omega
            have ha'C := (mem_inter.mp (mem_inter.mp ha').1).2
            refine hfinish {x, a', y, w} (insert_subset hxC (insert_subset ha'C (insert_subset hyC (singleton_subset_iff.mpr (hNxy_sub hw)))))
              (by simp) (by simp) hc4 k (by omega) ?_
            refine (card_le_card fun v hv => ?_).trans hrem
            have hvU := hU0_sub_all {x, a', y, w} (by simp) (by simp) hv
            exact mem_sdiff.mpr ⟨hvU, fun h => (mem_filter.mp hv).2.2 w (by simp) ((G.mem_neighborFinset w v).mp (mem_inter.mp h).1)⟩
          have hsum_eq : ∑ w ∈ Nxy, (G.neighborFinset w ∩ U0).card = ∑ u ∈ U0, (G.neighborFinset u ∩ Nxy).card :=
            card_bipartite_eq_s6 G Nxy U0
          have hN5_eq : Nxy.card = 5 → ∀ w ∈ Nxy, w ∈ Nx ∧ w ∈ Ny := fun h5 w hw => by
            have h1 : Nx = Nxy := eq_of_subset_of_card_le subset_union_left (by omega)
            have h2 : Ny = Nxy := eq_of_subset_of_card_le subset_union_right (by omega)
            exact ⟨h1 ▸ hw, h2 ▸ hw⟩
          by_cases hC11' : C.card = 11
          · have hU_cases : U0.card = 2 ∨ U0.card = 3 ∨ U0.card = 4 := by omega
            rcases hU_cases with h2 | h3 | h4
            · have hN7 : Nxy.card = 7 := by omega
              have hsum_ge8 : 8 ≤ ∑ u ∈ U0, (G.neighborFinset u ∩ Nxy).card := by
                calc 8 = ∑ _u ∈ U0, 4 := by rw [sum_const, smul_eq_mul, h2]
                  _ ≤ _ := sum_le_sum fun u hu => by have := hU0_split u hu; have := hU0_hit_N u hu; omega
              have hex_w2 : ∃ w ∈ Nxy, 2 ≤ (G.neighborFinset w ∩ U0).card := by
                by_contra hno; push Not at hno
                have hle7 : ∑ w ∈ Nxy, (G.neighborFinset w ∩ U0).card ≤ 7 := by
                  calc _ ≤ ∑ _w ∈ Nxy, 1 := sum_le_sum fun w hw => by have := hno w hw; omega
                    _ = 7 := by simp [hN7]
                omega
              obtain ⟨w, hw, hw2⟩ := hex_w2
              exact hw4_finish a ha w hw 0 (by omega) (by rw [card_sdiff_of_subset inter_subset_right]; omega)
            · have hN6 : Nxy.card = 6 := by omega
              have hInt_ge4 : 4 ≤ (Nx ∩ Ny).card := by
                have := card_union_add_card_inter Nx Ny; change Nxy.card + (Nx ∩ Ny).card = Nx.card + Ny.card at this; omega
              by_cases hex_a2 : ∃ a' ∈ Nx ∩ Ny, 2 ≤ (G.neighborFinset a' ∩ U0).card
              · obtain ⟨a', ha', ha'2⟩ := hex_a2
                have ha'C := (mem_inter.mp (mem_inter.mp ha').1).2
                refine hfinish {x, a', y} (insert_subset hxC (insert_subset ha'C (singleton_subset_iff.mpr hyC)))
                  (by simp) (by simp) (ha3_conn a' ha') 1 (by have := h3_card a'; omega) ?_
                refine (card_le_card fun v hv => ?_).trans (by rw [card_sdiff_of_subset inter_subset_right]; omega : (U0 \ (G.neighborFinset a' ∩ U0)).card ≤ 1)
                have hvU := hU0_sub_all {x, a', y} (by simp) (by simp) hv
                exact mem_sdiff.mpr ⟨hvU, fun h => (mem_filter.mp hv).2.2 a' (by simp) ((G.mem_neighborFinset a' v).mp (mem_inter.mp h).1)⟩
              · push Not at hex_a2
                have hsum_ge9 : 9 ≤ ∑ w ∈ Nxy, (G.neighborFinset w ∩ U0).card := by
                  rw [hsum_eq]
                  calc 9 = ∑ _u ∈ U0, 3 := by rw [sum_const, smul_eq_mul, h3]
                    _ ≤ _ := sum_le_sum fun u hu => by have := hU0_split u hu; have := hU0_hit_N u hu; omega
                have hsp := sum_sdiff (f := fun w => (G.neighborFinset w ∩ U0).card) (inter_subset_left.trans subset_union_left : Nx ∩ Ny ⊆ Nxy)
                have hsum_int : ∑ w ∈ Nx ∩ Ny, (G.neighborFinset w ∩ U0).card ≤ (Nx ∩ Ny).card := by
                  calc _ ≤ ∑ _w ∈ Nx ∩ Ny, 1 := sum_le_sum fun w hw => by have := hex_a2 w hw; omega
                    _ = _ := by simp
                have hdiff_le2 : (Nxy \ (Nx ∩ Ny)).card ≤ 2 := by
                  rw [card_sdiff_of_subset (inter_subset_left.trans subset_union_left)]; change Nxy.card - (Nx ∩ Ny).card ≤ 2; omega
                have hex_w3 : ∃ w ∈ Nxy \ (Nx ∩ Ny), 3 ≤ (G.neighborFinset w ∩ U0).card := by
                  by_contra hno; push Not at hno
                  have hle : ∑ w ∈ Nxy \ (Nx ∩ Ny), (G.neighborFinset w ∩ U0).card ≤ 2 * (Nxy \ (Nx ∩ Ny)).card := by
                    calc _ ≤ ∑ _w ∈ Nxy \ (Nx ∩ Ny), 2 := sum_le_sum fun w hw => by have := hno w hw; omega
                      _ = 2 * _ := by rw [sum_const, smul_eq_mul, mul_comm]
                  have hle6 : 2 * (Nxy \ (Nx ∩ Ny)).card ≤ 4 := by omega
                  have hsum_card : (Nxy \ (Nx ∩ Ny)).card + (Nx ∩ Ny).card = 6 := by
                    have := card_sdiff_add_card_inter Nxy (Nx ∩ Ny)
                    rw [inter_eq_right.mpr (inter_subset_left.trans subset_union_left), hN6] at this; exact this
                  have hInt_le6 : (Nx ∩ Ny).card ≤ 6 := (card_le_card inter_subset_left).trans (by omega)
                  omega
                obtain ⟨w, hw, hw3⟩ := hex_w3
                exact hw4_finish a ha w (mem_sdiff.mp hw).1 0 (by omega)
                  (by rw [card_sdiff_of_subset inter_subset_right]; omega)
            · have hN5 : Nxy.card = 5 := by omega
              have hw_mem : ∀ w ∈ Nxy, w ∈ Nx ∩ Ny := fun w hw => mem_inter.mpr (hN5_eq hN5 w hw)
              by_cases hex_u3 : ∃ u ∈ U0, 3 ≤ (G.neighborFinset u ∩ U0).card
              · obtain ⟨u, hu, hu3⟩ := hex_u3
                have hN_ge1 : 1 ≤ (G.neighborFinset u ∩ Nxy).card := by have := hU0_split u hu; have := hU0_hit_N u hu; omega
                obtain ⟨w, hw⟩ := card_pos.mp hN_ge1
                have hwN := (mem_inter.mp hw).2; have hwu := ((G.mem_neighborFinset u w).mp (mem_inter.mp hw).1).symm
                have hc4 : IsConnectedSet G {x, w, y, u} := by
                  have hc' : IsConnectedSet G (insert u {x, w, y}) := isConnectedSet_insert_of_adj G (ha3_conn w (hw_mem w hwN)) (by simp : w ∈ ({x, w, y} : Finset V)) hwu.symm
                  convert hc' using 1; ext t; simp only [mem_insert, mem_singleton]; by_cases c1 : t = x <;> by_cases c2 : t = w <;> by_cases c3 : t = y <;> by_cases c4 : t = u <;> simp [c1, c2, c3, c4]
                have hd4 : ({x, w, y, u} : Finset V).card ≤ 4 := by
                  have h1 := card_insert_le x ({w, y, u} : Finset V); have h2 := card_insert_le w ({y, u} : Finset V); have h3' := card_insert_le y ({u} : Finset V); simp at h3'; omega
                refine hfinish {x, w, y, u} (insert_subset hxC (insert_subset (hNxy_sub hwN) (insert_subset hyC (singleton_subset_iff.mpr (mem_sdiff.mp hu).1))))
                  (by simp) (by simp) hc4 0 (by omega) ?_
                have hsub0 : C.filter (fun v => v ∉ ({x, w, y, u} : Finset V) ∧ ∀ d ∈ ({x, w, y, u} : Finset V), ¬ G.Adj d v) ⊆ (U0.erase u) \ (G.neighborFinset u ∩ U0) := fun v hv =>
                  mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => (mem_filter.mp hv).2.1 (by simp [h]), hU0_sub_all _ (by simp) (by simp) hv⟩, fun h => (mem_filter.mp hv).2.2 u (by simp) ((G.mem_neighborFinset u v).mp (mem_inter.mp h).1)⟩
                have hcard0 := card_le_card hsub0
                rw [card_sdiff_of_subset (fun t ht => mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset u t).mp (mem_inter.mp ht).1)).symm, (mem_inter.mp ht).2⟩), card_erase_of_mem hu] at hcard0; omega
              · push Not at hex_u3
                by_cases hex_u2 : ∃ u ∈ U0, (G.neighborFinset u ∩ U0).card = 2
                · obtain ⟨u, hu, hu2⟩ := hex_u2
                  have hu_n3 : 3 ≤ (G.neighborFinset u ∩ Nxy).card := by have := hU0_split u hu; omega
                  let RemU := (U0.erase u) \ (G.neighborFinset u ∩ U0)
                  have hRem1 : RemU.card = 1 := by
                    rw [card_sdiff_of_subset (fun t ht => mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset u t).mp (mem_inter.mp ht).1)).symm, (mem_inter.mp ht).2⟩), card_erase_of_mem hu]; omega
                  obtain ⟨v, hv_eq⟩ := card_eq_one.mp hRem1
                  have hvR : v ∈ RemU := hv_eq ▸ mem_singleton_self v; have hvU := (mem_erase.mp (mem_sdiff.mp hvR).1).2
                  have hv_n3 : 3 ≤ (G.neighborFinset v ∩ Nxy).card := by have := hU0_split v hvU; have := hex_u3 v hvU; omega
                  have hex_w : ((G.neighborFinset u ∩ Nxy) ∩ (G.neighborFinset v ∩ Nxy)).Nonempty := by
                    by_contra h0; rw [not_nonempty_iff_eq_empty] at h0
                    have h1 := card_le_card (union_subset inter_subset_right inter_subset_right : (G.neighborFinset u ∩ Nxy) ∪ (G.neighborFinset v ∩ Nxy) ⊆ Nxy)
                    rw [card_union_of_disjoint (Finset.disjoint_left.mpr fun t h1 h2 => notMem_empty t (h0 ▸ mem_inter.mpr ⟨h1, h2⟩))] at h1; omega
                  obtain ⟨w, hw⟩ := hex_w
                  have hwN := (mem_inter.mp (mem_inter.mp hw).1).2
                  have hwu := ((G.mem_neighborFinset u w).mp (mem_inter.mp (mem_inter.mp hw).1).1).symm
                  have hwv := ((G.mem_neighborFinset v w).mp (mem_inter.mp (mem_inter.mp hw).2).1).symm
                  have hc4 : IsConnectedSet G {x, w, y, u} := by
                    have hc' : IsConnectedSet G (insert u {x, w, y}) := isConnectedSet_insert_of_adj G (ha3_conn w (hw_mem w hwN)) (by simp : w ∈ ({x, w, y} : Finset V)) hwu.symm
                    convert hc' using 1; ext t; simp only [mem_insert, mem_singleton]; by_cases c1 : t = x <;> by_cases c2 : t = w <;> by_cases c3 : t = y <;> by_cases c4 : t = u <;> simp [c1, c2, c3, c4]
                  have hd4 : ({x, w, y, u} : Finset V).card ≤ 4 := by
                    have h1 := card_insert_le x ({w, y, u} : Finset V); have h2 := card_insert_le w ({y, u} : Finset V); have h3' := card_insert_le y ({u} : Finset V); simp at h3'; omega
                  refine hfinish {x, w, y, u} (insert_subset hxC (insert_subset (hNxy_sub hwN) (insert_subset hyC (singleton_subset_iff.mpr (mem_sdiff.mp hu).1))))
                    (by simp) (by simp) hc4 0 (by omega) ?_
                  rw [card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun t ht => by
                    have htU := hU0_sub_all {x, w, y, u} (by simp) (by simp) ht
                    by_cases htu : t = u; exact (mem_filter.mp ht).2.1 (by simp [htu])
                    by_cases htNu : t ∈ G.neighborFinset u ∩ U0; exact (mem_filter.mp ht).2.2 u (by simp) ((G.mem_neighborFinset u t).mp (mem_inter.mp htNu).1)
                    have htv : t = v := mem_singleton.mp (hv_eq ▸ mem_sdiff.mpr ⟨mem_erase.mpr ⟨htu, htU⟩, htNu⟩)
                    exact (mem_filter.mp ht).2.2 w (by simp) (htv ▸ hwv))]
                · push Not at hex_u2
                  have hu_ge4 : ∀ u ∈ U0, 4 ≤ (G.neighborFinset u ∩ Nxy).card := fun u hu => by have := hU0_split u hu; have := hex_u3 u hu; have := hex_u2 u hu; omega
                  have hsum_ge16 : 16 ≤ ∑ w ∈ Nxy, (G.neighborFinset w ∩ U0).card := by
                    rw [hsum_eq]; calc 16 = ∑ _u ∈ U0, 4 := by rw [sum_const, smul_eq_mul, h4]
                      _ ≤ _ := sum_le_sum hu_ge4
                  have hex_w4 : ∃ w ∈ Nxy, 4 ≤ (G.neighborFinset w ∩ U0).card := by
                    by_contra hno; push Not at hno
                    have hle15 : ∑ w ∈ Nxy, (G.neighborFinset w ∩ U0).card ≤ 15 := by
                      calc _ ≤ ∑ _w ∈ Nxy, 3 := sum_le_sum fun w hw => by have := hno w hw; omega
                        _ = 15 := by simp [hN5]
                    omega
                  obtain ⟨w, hw, hw4⟩ := hex_w4
                  have hwC := hNxy_sub hw
                  refine hfinish {x, w, y} (insert_subset hxC (insert_subset hwC (singleton_subset_iff.mpr hyC)))
                    (by simp) (by simp) (ha3_conn w (hw_mem w hw)) 0 (by have := h3_card w; omega) ?_
                  rw [card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun t ht => by
                    have htU := hU0_sub_all {x, w, y} (by simp) (by simp) ht
                    have hsubW : G.neighborFinset w ∩ U0 ⊆ U0 := inter_subset_right
                    have heqW : G.neighborFinset w ∩ U0 = U0 := eq_of_subset_of_card_le hsubW (by omega)
                    exact (mem_filter.mp ht).2.2 w (by simp) ((G.mem_neighborFinset w t).mp (mem_inter.mp (heqW ▸ htU)).1))]
          · have hC12' : C.card = 12 := by omega
            have hU_cases : U0.card = 3 ∨ U0.card = 4 ∨ U0.card = 5 := by omega
            rcases hU_cases with h3 | h4 | h5
            · have hN7 : Nxy.card = 7 := by omega
              have hsum_ge9 : 9 ≤ ∑ u ∈ U0, (G.neighborFinset u ∩ Nxy).card := by
                calc 9 = ∑ _u ∈ U0, 3 := by rw [sum_const, smul_eq_mul, h3]
                  _ ≤ _ := sum_le_sum fun u hu => by have := hU0_split u hu; have := hU0_hit_N u hu; omega
              have hex_w2 : ∃ w ∈ Nxy, 2 ≤ (G.neighborFinset w ∩ U0).card := by
                by_contra hno; push Not at hno
                have hle7 : ∑ w ∈ Nxy, (G.neighborFinset w ∩ U0).card ≤ 7 := by
                  calc _ ≤ ∑ _w ∈ Nxy, 1 := sum_le_sum fun w hw => by have := hno w hw; omega
                    _ = 7 := by simp [hN7]
                omega
              obtain ⟨w, hw, hw2⟩ := hex_w2
              exact hw4_finish a ha w hw 1 (by omega) (by rw [card_sdiff_of_subset inter_subset_right]; omega)
            · have hN6 : Nxy.card = 6 := by omega
              by_cases hex_w3 : ∃ w ∈ Nxy, 3 ≤ (G.neighborFinset w ∩ U0).card
              · obtain ⟨w, hw, hw3⟩ := hex_w3
                exact hw4_finish a ha w hw 1 (by omega) (by rw [card_sdiff_of_subset inter_subset_right]; omega)
              · push Not at hex_w3
                by_cases hex_u3 : ∃ u ∈ U0, 3 ≤ (G.neighborFinset u ∩ U0).card
                · obtain ⟨u, hu, hu3⟩ := hex_u3
                  have hN_ge2 : 2 ≤ (G.neighborFinset u ∩ Nxy).card := by have := hU0_split u hu; have := hU0_hit_N u hu; omega
                  obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset u ∩ Nxy).card)
                  have hwNxy := (mem_inter.mp hw).2; have hwu := ((G.mem_neighborFinset u w).mp (mem_inter.mp hw).1).symm
                  have hw_adj : G.Adj x w ∨ G.Adj y w := by
                    rcases mem_union.mp hwNxy with h1 | h2
                    · exact Or.inl ((G.mem_neighborFinset x w).mp (mem_inter.mp h1).1)
                    · exact Or.inr ((G.mem_neighborFinset y w).mp (mem_inter.mp h2).1)
                  have hc5 : IsConnectedSet G {x, a, y, w, u} := by
                    have hc4 : IsConnectedSet G {x, a, y, w} := by
                      have hc : IsConnectedSet G (insert w {x, a, y}) := by
                        rcases hw_adj with h | h
                        · exact isConnectedSet_insert_of_adj G (ha3_conn a ha) (mem_insert_self _ _) h.symm
                        · exact isConnectedSet_insert_of_adj G (ha3_conn a ha) (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))) h.symm
                      convert hc using 1; ext t; simp only [mem_insert, mem_singleton]
                      by_cases c1 : t = x <;> by_cases c2 : t = a <;> by_cases c3 : t = y <;> by_cases c4 : t = w <;> simp [c1, c2, c3, c4]
                    have hc' : IsConnectedSet G (insert u {x, a, y, w}) := isConnectedSet_insert_of_adj G hc4 (by simp : w ∈ ({x, a, y, w} : Finset V)) hwu.symm
                    convert hc' using 1; ext t; simp only [mem_insert, mem_singleton]
                    by_cases c1 : t = x <;> by_cases c2 : t = a <;> by_cases c3 : t = y <;> by_cases c4 : t = w <;> by_cases c5 : t = u <;> simp [c1, c2, c3, c4, c5]
                  have hd5 : ({x, a, y, w, u} : Finset V).card ≤ 5 := by
                    have h1 := card_insert_le x ({a, y, w, u} : Finset V); have h2 := card_insert_le a ({y, w, u} : Finset V)
                    have h3 := card_insert_le y ({w, u} : Finset V); have h4' := card_insert_le w ({u} : Finset V); simp at h4'; omega
                  refine hfinish {x, a, y, w, u} (insert_subset hxC (insert_subset haC (insert_subset hyC (insert_subset (hNxy_sub hwNxy) (singleton_subset_iff.mpr (mem_sdiff.mp hu).1)))))
                    (by simp) (by simp) hc5 0 (by omega) ?_
                  have hsub0 : C.filter (fun v => v ∉ ({x, a, y, w, u} : Finset V) ∧ ∀ d ∈ ({x, a, y, w, u} : Finset V), ¬ G.Adj d v) ⊆
                      (U0.erase u) \ (G.neighborFinset u ∩ U0) := fun v hv =>
                    mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => (mem_filter.mp hv).2.1 (by simp [h]), hU0_sub_all _ (by simp) (by simp) hv⟩,
                      fun h => (mem_filter.mp hv).2.2 u (by simp) ((G.mem_neighborFinset u v).mp (mem_inter.mp h).1)⟩
                  have hcard0 := card_le_card hsub0
                  rw [card_sdiff_of_subset (fun t ht => mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset u t).mp (mem_inter.mp ht).1)).symm, (mem_inter.mp ht).2⟩),
                    card_erase_of_mem hu] at hcard0
                  omega
                · push Not at hex_u3
                  have hu_ge3 : ∀ u ∈ U0, 3 ≤ (G.neighborFinset u ∩ Nxy).card := fun u hu => by have := hU0_split u hu; have := hex_u3 u hu; omega
                  have hsum_ge12 : 12 ≤ ∑ w ∈ Nxy, (G.neighborFinset w ∩ U0).card := by
                    rw [hsum_eq]; calc 12 = ∑ _u ∈ U0, 3 := by rw [sum_const, smul_eq_mul, h4]
                      _ ≤ _ := sum_le_sum hu_ge3
                  have hw_eq2 : ∀ w ∈ Nxy, (G.neighborFinset w ∩ U0).card = 2 := fun w hw => by
                    by_contra hne; have hlt : (G.neighborFinset w ∩ U0).card ≤ 1 := by have := hex_w3 w hw; omega
                    have hsp := add_sum_erase Nxy (fun t => (G.neighborFinset t ∩ U0).card) hw
                    have hrem : ∑ t ∈ Nxy.erase w, (G.neighborFinset t ∩ U0).card ≤ 10 := by
                      calc _ ≤ ∑ _t ∈ Nxy.erase w, 2 := sum_le_sum fun t ht => by have := hex_w3 t (mem_erase.mp ht).2; omega
                        _ = 10 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hw, hN6]
                    omega
                  obtain ⟨w1, hw1⟩ := card_pos.mp (by omega : 0 < Nxy.card)
                  let R := U0 \ (G.neighborFinset w1 ∩ U0)
                  have hR2 : R.card = 2 := by rw [card_sdiff_of_subset inter_subset_right, h4, hw_eq2 w1 hw1]
                  obtain ⟨r1, hr1, r2, hr2, hr12⟩ := one_lt_card.mp (by omega : 1 < R.card)
                  have hr1U := (mem_sdiff.mp hr1).1; have hr2U := (mem_sdiff.mp hr2).1
                  have hr1_nw : w1 ∉ G.neighborFinset r1 ∩ Nxy := fun h =>
                    (mem_sdiff.mp hr1).2 (mem_inter.mpr ⟨(G.mem_neighborFinset w1 r1).mpr ((G.mem_neighborFinset r1 w1).mp (mem_inter.mp h).1).symm, hr1U⟩)
                  have hr2_nw : w1 ∉ G.neighborFinset r2 ∩ Nxy := fun h =>
                    (mem_sdiff.mp hr2).2 (mem_inter.mpr ⟨(G.mem_neighborFinset w1 r2).mpr ((G.mem_neighborFinset r2 w1).mp (mem_inter.mp h).1).symm, hr2U⟩)
                  have hsub1 : G.neighborFinset r1 ∩ Nxy ⊆ Nxy.erase w1 := fun t ht => mem_erase.mpr ⟨fun h => hr1_nw (h ▸ ht), (mem_inter.mp ht).2⟩
                  have hsub2 : G.neighborFinset r2 ∩ Nxy ⊆ Nxy.erase w1 := fun t ht => mem_erase.mpr ⟨fun h => hr2_nw (h ▸ ht), (mem_inter.mp ht).2⟩
                  have hex_w2 : ((G.neighborFinset r1 ∩ Nxy) ∩ (G.neighborFinset r2 ∩ Nxy)).Nonempty := by
                    by_contra h0; rw [not_nonempty_iff_eq_empty] at h0
                    have hdj : Disjoint (G.neighborFinset r1 ∩ Nxy) (G.neighborFinset r2 ∩ Nxy) :=
                      Finset.disjoint_left.mpr fun t h1 h2 => notMem_empty t (h0 ▸ mem_inter.mpr ⟨h1, h2⟩)
                    have h1 := card_le_card (union_subset hsub1 hsub2)
                    rw [card_union_of_disjoint hdj, card_erase_of_mem hw1, hN6] at h1
                    have := hu_ge3 r1 hr1U; have := hu_ge3 r2 hr2U; omega
                  obtain ⟨w2, hw2⟩ := hex_w2
                  have hw2N := (mem_inter.mp (mem_inter.mp hw2).1).2
                  have hw2r1 := ((G.mem_neighborFinset r1 w2).mp (mem_inter.mp (mem_inter.mp hw2).1).1).symm
                  have hw2r2 := ((G.mem_neighborFinset r2 w2).mp (mem_inter.mp (mem_inter.mp hw2).2).1).symm
                  have hw1_adj : G.Adj x w1 ∨ G.Adj y w1 := by
                    rcases mem_union.mp hw1 with h1' | h2'
                    · exact Or.inl ((G.mem_neighborFinset x w1).mp (mem_inter.mp h1').1)
                    · exact Or.inr ((G.mem_neighborFinset y w1).mp (mem_inter.mp h2').1)
                  have hw2_adj : G.Adj x w2 ∨ G.Adj y w2 := by
                    rcases mem_union.mp hw2N with h1' | h2'
                    · exact Or.inl ((G.mem_neighborFinset x w2).mp (mem_inter.mp h1').1)
                    · exact Or.inr ((G.mem_neighborFinset y w2).mp (mem_inter.mp h2').1)
                  have hc5 : IsConnectedSet G {x, a, y, w1, w2} := by
                    have hc4 : IsConnectedSet G {x, a, y, w1} := by
                      have hc : IsConnectedSet G (insert w1 {x, a, y}) := by
                        rcases hw1_adj with h | h
                        · exact isConnectedSet_insert_of_adj G (ha3_conn a ha) (mem_insert_self _ _) h.symm
                        · exact isConnectedSet_insert_of_adj G (ha3_conn a ha) (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))) h.symm
                      convert hc using 1; ext t; simp only [mem_insert, mem_singleton]
                      by_cases c1 : t = x <;> by_cases c2 : t = a <;> by_cases c3 : t = y <;> by_cases c4 : t = w1 <;> simp [c1, c2, c3, c4]
                    have hc' : IsConnectedSet G (insert w2 {x, a, y, w1}) := by
                      rcases hw2_adj with h | h
                      · exact isConnectedSet_insert_of_adj G hc4 (mem_insert_self _ _) h.symm
                      · exact isConnectedSet_insert_of_adj G hc4 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) h.symm
                    convert hc' using 1; ext t; simp only [mem_insert, mem_singleton]
                    by_cases c1 : t = x <;> by_cases c2 : t = a <;> by_cases c3 : t = y <;> by_cases c4 : t = w1 <;> by_cases c5 : t = w2 <;> simp [c1, c2, c3, c4, c5]
                  have hd5 : ({x, a, y, w1, w2} : Finset V).card ≤ 5 := by
                    have h1 := card_insert_le x ({a, y, w1, w2} : Finset V); have h2 := card_insert_le a ({y, w1, w2} : Finset V)
                    have h3 := card_insert_le y ({w1, w2} : Finset V); have h4' := card_insert_le w1 ({w2} : Finset V); simp at h4'; omega
                  refine hfinish {x, a, y, w1, w2} (insert_subset hxC (insert_subset haC (insert_subset hyC (insert_subset (hNxy_sub hw1) (singleton_subset_iff.mpr (hNxy_sub hw2N))))))
                    (by simp) (by simp) hc5 0 (by omega) ?_
                  rw [card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => by
                    have hvU := hU0_sub_all {x, a, y, w1, w2} (by simp) (by simp) hv
                    by_cases hvw1 : v ∈ G.neighborFinset w1 ∩ U0
                    · exact (mem_filter.mp hv).2.2 w1 (by simp) ((G.mem_neighborFinset w1 v).mp (mem_inter.mp hvw1).1)
                    · have hvR : v ∈ ({r1, r2} : Finset V) := (eq_of_subset_of_card_le (insert_subset hr1 (singleton_subset_iff.mpr hr2))
                        (by rw [card_pair hr12, hR2])).symm ▸ mem_sdiff.mpr ⟨hvU, hvw1⟩
                      rcases mem_insert.mp hvR with rfl | h'
                      · exact (mem_filter.mp hv).2.2 w2 (by simp) hw2r1
                      · rw [mem_singleton.mp h'] at hv; exact (mem_filter.mp hv).2.2 w2 (by simp) hw2r2)]
            · have hN5 : Nxy.card = 5 := by omega
              have hw_mem : ∀ w ∈ Nxy, w ∈ Nx ∩ Ny := fun w hw => mem_inter.mpr (hN5_eq hN5 w hw)
              by_cases hex_u4 : ∃ u ∈ U0, 4 ≤ (G.neighborFinset u ∩ U0).card
              · obtain ⟨u, hu, hu4⟩ := hex_u4
                have hN_ge1 : 1 ≤ (G.neighborFinset u ∩ Nxy).card := by have := hU0_split u hu; have := hU0_hit_N u hu; omega
                obtain ⟨w, hw⟩ := card_pos.mp hN_ge1
                have hwN := (mem_inter.mp hw).2; have hwu := ((G.mem_neighborFinset u w).mp (mem_inter.mp hw).1).symm
                have hc4 : IsConnectedSet G {x, w, y, u} := by
                  have hc' : IsConnectedSet G (insert u {x, w, y}) := isConnectedSet_insert_of_adj G (ha3_conn w (hw_mem w hwN)) (by simp : w ∈ ({x, w, y} : Finset V)) hwu.symm
                  convert hc' using 1; ext t; simp only [mem_insert, mem_singleton]; by_cases c1 : t = x <;> by_cases c2 : t = w <;> by_cases c3 : t = y <;> by_cases c4 : t = u <;> simp [c1, c2, c3, c4]
                have hd4 : ({x, w, y, u} : Finset V).card ≤ 4 := by
                  have h1 := card_insert_le x ({w, y, u} : Finset V); have h2 := card_insert_le w ({y, u} : Finset V); have h3' := card_insert_le y ({u} : Finset V); simp at h3'; omega
                refine hfinish {x, w, y, u} (insert_subset hxC (insert_subset (hNxy_sub hwN) (insert_subset hyC (singleton_subset_iff.mpr (mem_sdiff.mp hu).1))))
                  (by simp) (by simp) hc4 0 (by omega) ?_
                have hsub0 : C.filter (fun v => v ∉ ({x, w, y, u} : Finset V) ∧ ∀ d ∈ ({x, w, y, u} : Finset V), ¬ G.Adj d v) ⊆ (U0.erase u) \ (G.neighborFinset u ∩ U0) := fun v hv =>
                  mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => (mem_filter.mp hv).2.1 (by simp [h]), hU0_sub_all _ (by simp) (by simp) hv⟩, fun h => (mem_filter.mp hv).2.2 u (by simp) ((G.mem_neighborFinset u v).mp (mem_inter.mp h).1)⟩
                have hcard0 := card_le_card hsub0
                rw [card_sdiff_of_subset (fun t ht => mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset u t).mp (mem_inter.mp ht).1)).symm, (mem_inter.mp ht).2⟩), card_erase_of_mem hu] at hcard0; omega
              · push Not at hex_u4
                by_cases hex_u3 : ∃ u ∈ U0, (G.neighborFinset u ∩ U0).card = 3
                · obtain ⟨u, hu, hu3⟩ := hex_u3
                  have hN_ge2 : 2 ≤ (G.neighborFinset u ∩ Nxy).card := by have := hU0_split u hu; omega
                  let RemU := (U0.erase u) \ (G.neighborFinset u ∩ U0)
                  have hRem1 : RemU.card = 1 := by
                    rw [card_sdiff_of_subset (fun t ht => mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset u t).mp (mem_inter.mp ht).1)).symm, (mem_inter.mp ht).2⟩), card_erase_of_mem hu]; omega
                  obtain ⟨v, hv_eq⟩ := card_eq_one.mp hRem1
                  have hvR : v ∈ RemU := hv_eq ▸ mem_singleton_self v; have hvU := (mem_erase.mp (mem_sdiff.mp hvR).1).2
                  have hv_n2 : 2 ≤ (G.neighborFinset v ∩ Nxy).card := by have := hU0_split v hvU; have := hex_u4 v hvU; omega
                  obtain ⟨w1, hw1⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset u ∩ Nxy).card)
                  obtain ⟨w2, hw2⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset v ∩ Nxy).card)
                  have hw1N := (mem_inter.mp hw1).2; have hw1u := ((G.mem_neighborFinset u w1).mp (mem_inter.mp hw1).1).symm
                  have hw2N := (mem_inter.mp hw2).2; have hw2v := ((G.mem_neighborFinset v w2).mp (mem_inter.mp hw2).1).symm
                  have hc5 : IsConnectedSet G {x, w1, y, u, w2} := by
                    have hc4 : IsConnectedSet G {x, w1, y, u} := by
                      have hc' : IsConnectedSet G (insert u {x, w1, y}) := isConnectedSet_insert_of_adj G (ha3_conn w1 (hw_mem w1 hw1N)) (by simp : w1 ∈ ({x, w1, y} : Finset V)) hw1u.symm
                      convert hc' using 1; ext t; simp only [mem_insert, mem_singleton]; by_cases c1 : t = x <;> by_cases c2 : t = w1 <;> by_cases c3 : t = y <;> by_cases c4 : t = u <;> simp [c1, c2, c3, c4]
                    have hw2x : G.Adj w2 x := ((G.mem_neighborFinset x w2).mp (mem_inter.mp (mem_inter.mp (hw_mem w2 hw2N)).1).1).symm
                    have hc' : IsConnectedSet G (insert w2 {x, w1, y, u}) := isConnectedSet_insert_of_adj G hc4 (mem_insert_self _ _) hw2x
                    convert hc' using 1; ext t; simp only [mem_insert, mem_singleton]; by_cases c1 : t = x <;> by_cases c2 : t = w1 <;> by_cases c3 : t = y <;> by_cases c4 : t = u <;> by_cases c5 : t = w2 <;> simp [c1, c2, c3, c4, c5]
                  have hd5 : ({x, w1, y, u, w2} : Finset V).card ≤ 5 := by
                    have h1 := card_insert_le x ({w1, y, u, w2} : Finset V); have h2 := card_insert_le w1 ({y, u, w2} : Finset V); have h3' := card_insert_le y ({u, w2} : Finset V); have h4' := card_insert_le u ({w2} : Finset V); simp at h4'; omega
                  refine hfinish {x, w1, y, u, w2} (insert_subset hxC (insert_subset (hNxy_sub hw1N) (insert_subset hyC (insert_subset (mem_sdiff.mp hu).1 (singleton_subset_iff.mpr (hNxy_sub hw2N)))))) (by simp) (by simp) hc5 0 (by omega) ?_
                  rw [card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun t ht => by
                    have htU := hU0_sub_all {x, w1, y, u, w2} (by simp) (by simp) ht
                    by_cases htu : t = u; exact (mem_filter.mp ht).2.1 (by simp [htu])
                    by_cases htNu : t ∈ G.neighborFinset u ∩ U0; exact (mem_filter.mp ht).2.2 u (by simp) ((G.mem_neighborFinset u t).mp (mem_inter.mp htNu).1)
                    have htv : t = v := mem_singleton.mp (hv_eq ▸ mem_sdiff.mpr ⟨mem_erase.mpr ⟨htu, htU⟩, htNu⟩)
                    exact (mem_filter.mp ht).2.2 w2 (by simp) (htv ▸ hw2v))]
                · push Not at hex_u3
                  have hu_ge3 : ∀ u ∈ U0, 3 ≤ (G.neighborFinset u ∩ Nxy).card := fun u hu => by have := hU0_split u hu; have := hex_u4 u hu; have := hex_u3 u hu; omega
                  have hsum_ge15 : 15 ≤ ∑ w ∈ Nxy, (G.neighborFinset w ∩ U0).card := by
                    rw [hsum_eq]; calc 15 = ∑ _u ∈ U0, 3 := by rw [sum_const, smul_eq_mul, h5]
                      _ ≤ _ := sum_le_sum hu_ge3
                  have hex_w3 : ∃ w ∈ Nxy, 3 ≤ (G.neighborFinset w ∩ U0).card := by
                    by_contra hno; push Not at hno
                    have hle10 : ∑ w ∈ Nxy, (G.neighborFinset w ∩ U0).card ≤ 10 := by
                      calc _ ≤ ∑ _w ∈ Nxy, 2 := sum_le_sum fun w hw => by have := hno w hw; omega
                        _ = 10 := by simp [hN5]
                    omega
                  obtain ⟨w1, hw1, hw1_3⟩ := hex_w3
                  let R := U0 \ (G.neighborFinset w1 ∩ U0)
                  have hR_le2 : R.card ≤ 2 := by rw [card_sdiff_of_subset inter_subset_right]; omega
                  by_cases hR0 : R.card = 0
                  · refine hfinish {x, w1, y} (insert_subset hxC (insert_subset (hNxy_sub hw1) (singleton_subset_iff.mpr hyC))) (by simp) (by simp) (ha3_conn w1 (hw_mem w1 hw1)) 0 (by have := h3_card w1; omega) ?_
                    rw [card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun t ht => by
                      have htU := hU0_sub_all {x, w1, y} (by simp) (by simp) ht
                      by_contra hno; have hmem : t ∈ R := mem_sdiff.mpr ⟨htU, fun h => (mem_filter.mp ht).2.2 w1 (by simp) ((G.mem_neighborFinset w1 t).mp (mem_inter.mp h).1)⟩
                      rw [card_eq_zero.mp hR0] at hmem; exact notMem_empty t hmem)]
                  · by_cases hR1 : R.card = 1
                    · obtain ⟨v, hv_eq⟩ := card_eq_one.mp hR1
                      have hvU := (mem_sdiff.mp (hv_eq ▸ mem_singleton_self v)).1
                      obtain ⟨w2, hw2⟩ := card_pos.mp (by have := hu_ge3 v hvU; omega : 0 < (G.neighborFinset v ∩ Nxy).card)
                      have hw2N := (mem_inter.mp hw2).2; have hw2v := ((G.mem_neighborFinset v w2).mp (mem_inter.mp hw2).1).symm
                      have hc4 : IsConnectedSet G {x, w1, y, w2} := by
                        have hw2x : G.Adj w2 x := ((G.mem_neighborFinset x w2).mp (mem_inter.mp (mem_inter.mp (hw_mem w2 hw2N)).1).1).symm
                        have hc' : IsConnectedSet G (insert w2 {x, w1, y}) := isConnectedSet_insert_of_adj G (ha3_conn w1 (hw_mem w1 hw1)) (mem_insert_self _ _) hw2x
                        convert hc' using 1; ext t; simp only [mem_insert, mem_singleton]; by_cases c1 : t = x <;> by_cases c2 : t = w1 <;> by_cases c3 : t = y <;> by_cases c4 : t = w2 <;> simp [c1, c2, c3, c4]
                      have hd4 : ({x, w1, y, w2} : Finset V).card ≤ 4 := by
                        have h1 := card_insert_le x ({w1, y, w2} : Finset V); have h2 := card_insert_le w1 ({y, w2} : Finset V); have h3' := card_insert_le y ({w2} : Finset V); simp at h3'; omega
                      refine hfinish {x, w1, y, w2} (insert_subset hxC (insert_subset (hNxy_sub hw1) (insert_subset hyC (singleton_subset_iff.mpr (hNxy_sub hw2N))))) (by simp) (by simp) hc4 0 (by omega) ?_
                      rw [card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun t ht => by
                        have htU := hU0_sub_all {x, w1, y, w2} (by simp) (by simp) ht
                        by_cases htw1 : t ∈ G.neighborFinset w1 ∩ U0; exact (mem_filter.mp ht).2.2 w1 (by simp) ((G.mem_neighborFinset w1 t).mp (mem_inter.mp htw1).1)
                        have htv : t = v := mem_singleton.mp (hv_eq ▸ mem_sdiff.mpr ⟨htU, htw1⟩)
                        exact (mem_filter.mp ht).2.2 w2 (by simp) (htv ▸ hw2v))]
                    · have hR2 : R.card = 2 := by omega
                      obtain ⟨r1, hr1, r2, hr2, hr12⟩ := one_lt_card.mp (by omega : 1 < R.card)
                      have hr1U := (mem_sdiff.mp hr1).1; have hr2U := (mem_sdiff.mp hr2).1
                      have hex_w2 : ((G.neighborFinset r1 ∩ Nxy) ∩ (G.neighborFinset r2 ∩ Nxy)).Nonempty := by
                        by_contra h0; rw [not_nonempty_iff_eq_empty] at h0
                        have h1 := card_le_card (union_subset inter_subset_right inter_subset_right : (G.neighborFinset r1 ∩ Nxy) ∪ (G.neighborFinset r2 ∩ Nxy) ⊆ Nxy)
                        rw [card_union_of_disjoint (Finset.disjoint_left.mpr fun t h1 h2 => notMem_empty t (h0 ▸ mem_inter.mpr ⟨h1, h2⟩))] at h1
                        have := hu_ge3 r1 hr1U; have := hu_ge3 r2 hr2U; omega
                      obtain ⟨w2, hw2⟩ := hex_w2
                      have hw2N := (mem_inter.mp (mem_inter.mp hw2).1).2
                      have hw2r1 := ((G.mem_neighborFinset r1 w2).mp (mem_inter.mp (mem_inter.mp hw2).1).1).symm
                      have hw2r2 := ((G.mem_neighborFinset r2 w2).mp (mem_inter.mp (mem_inter.mp hw2).2).1).symm
                      have hc4 : IsConnectedSet G {x, w1, y, w2} := by
                        have hw2x : G.Adj w2 x := ((G.mem_neighborFinset x w2).mp (mem_inter.mp (mem_inter.mp (hw_mem w2 hw2N)).1).1).symm
                        have hc' : IsConnectedSet G (insert w2 {x, w1, y}) := isConnectedSet_insert_of_adj G (ha3_conn w1 (hw_mem w1 hw1)) (mem_insert_self _ _) hw2x
                        convert hc' using 1; ext t; simp only [mem_insert, mem_singleton]; by_cases c1 : t = x <;> by_cases c2 : t = w1 <;> by_cases c3 : t = y <;> by_cases c4 : t = w2 <;> simp [c1, c2, c3, c4]
                      have hd4 : ({x, w1, y, w2} : Finset V).card ≤ 4 := by
                        have h1 := card_insert_le x ({w1, y, w2} : Finset V); have h2 := card_insert_le w1 ({y, w2} : Finset V); have h3' := card_insert_le y ({w2} : Finset V); simp at h3'; omega
                      refine hfinish {x, w1, y, w2} (insert_subset hxC (insert_subset (hNxy_sub hw1) (insert_subset hyC (singleton_subset_iff.mpr (hNxy_sub hw2N))))) (by simp) (by simp) hc4 0 (by omega) ?_
                      rw [card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun t ht => by
                        have htU := hU0_sub_all {x, w1, y, w2} (by simp) (by simp) ht
                        by_cases htw1 : t ∈ G.neighborFinset w1 ∩ U0; exact (mem_filter.mp ht).2.2 w1 (by simp) ((G.mem_neighborFinset w1 t).mp (mem_inter.mp htw1).1)
                        have htR : t ∈ ({r1, r2} : Finset V) := (eq_of_subset_of_card_le (insert_subset hr1 (singleton_subset_iff.mpr hr2)) (by rw [card_pair hr12, hR2])).symm ▸ mem_sdiff.mpr ⟨htU, htw1⟩
                        rcases mem_insert.mp htR with htr1 | h'
                        · exact (mem_filter.mp ht).2.2 w2 (by simp) (htr1 ▸ hw2r1)
                        · exact (mem_filter.mp ht).2.2 w2 (by simp) ((mem_singleton.mp h') ▸ hw2r2))]
      · -- Nx ∩ Ny = ∅: |{x} ∪ Nx| ≥ 6 and |{y} ∪ Ny| ≥ 6 disjoint -> C.card = 12 and C = ({x} ∪ Nx) ∪ ({y} ∪ Ny)!
        rw [not_nonempty_iff_eq_empty] at hex_a
        have hxNy : x ∉ Ny := fun h => hadj_xy ((G.mem_neighborFinset y x).mp (mem_inter.mp h).1).symm
        have hyNx : y ∉ Nx := fun h => hadj_xy ((G.mem_neighborFinset x y).mp (mem_inter.mp h).1)
        have hxNx : x ∉ Nx := fun h => G.irrefl ((G.mem_neighborFinset x x).mp (mem_inter.mp h).1)
        have hyNy : y ∉ Ny := fun h => G.irrefl ((G.mem_neighborFinset y y).mp (mem_inter.mp h).1)
        have hdj_xy : Disjoint (insert x Nx) (insert y Ny) := Finset.disjoint_left.mpr fun t h1 h2 => by
          rcases mem_insert.mp h1 with rfl | ht1 <;> rcases mem_insert.mp h2 with rfl | ht2
          · exact hxy rfl
          · exact hxNy ht2
          · exact hyNx ht1
          · exact notMem_empty t (hex_a ▸ mem_inter.mpr ⟨ht1, ht2⟩)
        have hun_sub : insert x Nx ∪ insert y Ny ⊆ C := union_subset (insert_subset hxC inter_subset_right) (insert_subset hyC inter_subset_right)
        have hc_un := card_le_card hun_sub
        rw [card_union_of_disjoint hdj_xy, card_insert_of_notMem hxNx, card_insert_of_notMem hyNy] at hc_un
        have hC12' : C.card = 12 := by omega
        have hun_eq : insert x Nx ∪ insert y Ny = C := eq_of_subset_of_card_le hun_sub (by
          rw [card_union_of_disjoint hdj_xy, card_insert_of_notMem hxNx, card_insert_of_notMem hyNy]; omega)
        obtain ⟨a, haS, b, hbC, hbnS, hab⟩ := exists_edge_leaving_sub_s6 G C (insert x Nx) hCconn
          (insert_subset hxC inter_subset_right) (mem_insert_self _ _) hyC (fun h => by
            rcases mem_insert.mp h with h1 | h2; exact hxy h1.symm; exact hyNx h2)
        have hb_mem : b ∈ insert y Ny := by
          rcases mem_union.mp (hun_eq.symm ▸ hbC) with h1 | h2; exact absurd h1 hbnS; exact h2
        have haC : a ∈ C := (insert_subset hxC inter_subset_right) haS
        have hc4 : IsConnectedSet G {x, a, b, y} := by
          have hc_xa : IsConnectedSet G {x, a} := by
            rcases mem_insert.mp haS with hax | haNx
            · convert isConnectedSet_singleton G x using 1; ext t; simp [hax]
            · exact isConnectedSet_pair_s6 G ((G.mem_neighborFinset x a).mp (mem_inter.mp haNx).1)
          have hc_xab : IsConnectedSet G {x, a, b} := by
            have h' := isConnectedSet_insert_of_adj G hc_xa (mem_insert_of_mem (mem_singleton_self a)) hab.symm
            convert h' using 1; ext t; simp only [mem_insert, mem_singleton]; by_cases c1 : t = x <;> by_cases c2 : t = a <;> by_cases c3 : t = b <;> simp [c1, c2, c3]
          rcases mem_insert.mp hb_mem with hby | hbNy
          · have heq : ({x, a, b, y} : Finset V) = {x, a, b} := by ext t; simp only [mem_insert, mem_singleton]; by_cases c1 : t = x <;> by_cases c2 : t = a <;> by_cases c3 : t = b <;> simp [c1, c2, c3, hby]
            rw [heq]; exact hc_xab
          · have h' := isConnectedSet_insert_of_adj G hc_xab (by simp : b ∈ ({x, a, b} : Finset V))
              ((G.mem_neighborFinset y b).mp (mem_inter.mp hbNy).1)
            convert h' using 1; ext t; simp only [mem_insert, mem_singleton]; by_cases c1 : t = x <;> by_cases c2 : t = a <;> by_cases c3 : t = b <;> by_cases c4 : t = y <;> simp [c1, c2, c3, c4]
        have hd4 : ({x, a, b, y} : Finset V).card ≤ 4 := by
          have h1 := card_insert_le x ({a, b, y} : Finset V); have h2 := card_insert_le a ({b, y} : Finset V)
          have h3 := card_insert_le b ({y} : Finset V); simp at h3; omega
        refine hfinish {x, a, b, y} (insert_subset hxC (insert_subset haC (insert_subset hbC (singleton_subset_iff.mpr hyC))))
          (by simp) (by simp) hc4 0 (by omega) ?_
        rw [card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => by
          rcases mem_union.mp (hun_eq.symm ▸ (mem_filter.mp hv).1) with h1 | h2
          · rcases mem_insert.mp h1 with rfl | hvNx; exact (mem_filter.mp hv).2.1 (by simp)
            exact (mem_filter.mp hv).2.2 x (by simp) ((G.mem_neighborFinset x v).mp (mem_inter.mp hvNx).1)
          · rcases mem_insert.mp h2 with rfl | hvNy; exact (mem_filter.mp hv).2.1 (by simp)
            exact (mem_filter.mp hv).2.2 y (by simp) ((G.mem_neighborFinset y v).mp (mem_inter.mp hvNy).1))]

lemma conn_dom_11_12_deg4_root (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hC11 : 11 ≤ C.card) (hC12 : C.card ≤ 12)
    (hCconn : (G.induce (C : Set V)).Connected) (a0 : V) (ha0C : a0 ∈ C)
    (hdeg_a0 : (G.neighborFinset a0 ∩ C).card = 4)
    (hdeg4 : ∀ v ∈ C, 4 ≤ (G.neighborFinset v ∩ C).card)
    (hcnt4 : (C.filter (fun v => (G.neighborFinset v ∩ C).card = 4)).card ≤ 5) :
    ∃ D ⊆ C, a0 ∈ D ∧ D.card ≤ C.card - 7 ∧ IsConnectedSet G D ∧
      ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
  classical
  let N0 := G.neighborFinset a0 ∩ C
  let M0 := (C.erase a0) \ N0
  have hN0_sub : N0 ⊆ C.erase a0 := fun x hx =>
    mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset a0 x).mp (mem_inter.mp hx).1)).symm, (mem_inter.mp hx).2⟩
  have hN4 : N0.card = 4 := hdeg_a0
  have hM0_card : M0.card = C.card - 5 := by
    have h1 : M0.card = (C.erase a0).card - N0.card := by dsimp only [M0]; rw [card_sdiff, inter_eq_left.mpr hN0_sub]
    rw [card_erase_of_mem ha0C, hN4] at h1; exact h1
  have hM0_sub_C : M0 ⊆ C := fun m hm => (mem_erase.mp (mem_sdiff.mp hm).1).2
  have hpart_C : ∀ v ∈ C, v = a0 ∨ v ∈ N0 ∨ v ∈ M0 := fun v hv => by
    by_cases hvw : v = a0; exact Or.inl hvw
    by_cases hvN : v ∈ N0; exact Or.inr (Or.inl hvN)
    exact Or.inr (Or.inr (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvw, hv⟩, hvN⟩))
  have hN0_cov : ∀ v ∈ N0, G.Adj a0 v := fun v hv => (G.mem_neighborFinset a0 v).mp (mem_inter.mp hv).1
  have hfinish_D : ∀ D : Finset V, D ⊆ C → a0 ∈ D → IsConnectedSet G D →
      (∀ v ∈ N0, v ∈ D ∨ ∃ d ∈ D, G.Adj d v) →
      (∃ covM : Finset V, covM ⊆ M0 ∧ D.card + (M0.card - covM.card) ≤ C.card - 7 ∧
        (∀ m ∈ covM, m ∈ D ∨ ∃ d ∈ D, G.Adj d m)) →
      ∃ D' ⊆ C, a0 ∈ D' ∧ D'.card ≤ C.card - 7 ∧
        IsConnectedSet G D' ∧ ∀ v ∈ C, v ∈ D' ∨ ∃ d ∈ D', G.Adj d v := by
    intro D hDC ha0D hDconn hN0cov ⟨covM, hcovM_sub, hbud, hcovM⟩
    have hU_sub : C.filter (fun v => v ∉ D ∧ ∀ d ∈ D, ¬ G.Adj d v) ⊆ M0 \ covM := fun v hv => by
      have hvC := (mem_filter.mp hv).1; have hvND := (mem_filter.mp hv).2.1; have hvNo := (mem_filter.mp hv).2.2
      rcases hpart_C v hvC with rfl | hvN | hvM
      · exact absurd ha0D hvND
      · exfalso; rcases hN0cov v hvN with h | ⟨d, hdD, hdv⟩; exact hvND h; exact hvNo d hdD hdv
      · refine mem_sdiff.mpr ⟨hvM, fun hmc => ?_⟩
        rcases hcovM v hmc with h | ⟨d, hdD, hdv⟩; exact hvND h; exact hvNo d hdD hdv
    have hU_le : (C.filter (fun v => v ∉ D ∧ ∀ d ∈ D, ¬ G.Adj d v)).card ≤ M0.card - covM.card := by
      have h1 := card_le_card hU_sub
      have h2 : (M0 \ covM).card = M0.card - covM.card := by rw [card_sdiff_of_subset hcovM_sub]
      omega
    obtain ⟨D', hD'C, ha0D', hD'c, hD'conn, hD'dom⟩ := extend_cds_s6 G C hCconn a0 ha0C _ D hDC ha0D hDconn hU_le
    exact ⟨D', hD'C, ha0D', by omega, hD'conn, hD'dom⟩
  have hm_split : ∀ m ∈ M0, (G.neighborFinset m ∩ M0).card + (G.neighborFinset m ∩ N0).card ≥ 4 := fun m hmM => by
    have hsub : G.neighborFinset m ∩ C ⊆ (G.neighborFinset m ∩ M0) ∪ (G.neighborFinset m ∩ N0) := fun t ht => by
      have htC := (mem_inter.mp ht).2; have hmt := (G.mem_neighborFinset m t).mp (mem_inter.mp ht).1
      rcases hpart_C t htC with hrf | htN | htM
      · rcases hrf.symm with rfl; exfalso; exact (mem_sdiff.mp hmM).2 (mem_inter.mpr ⟨(G.mem_neighborFinset a0 m).mpr hmt.symm, hM0_sub_C hmM⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htN⟩)
      · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htM⟩)
    have h1 := (card_le_card hsub).trans (card_union_le _ _); have := hdeg4 m (hM0_sub_C hmM); omega
  let Sreach := M0.filter (fun m => ∃ a ∈ N0, G.Adj a m)
  by_cases hc1 : ∃ a ∈ N0, 4 ≤ (G.neighborFinset a ∩ M0).card
  · obtain ⟨a, haN, ha4⟩ := hc1
    refine hfinish_D {a0, a} (insert_subset ha0C (singleton_subset_iff.mpr (inter_subset_right haN)))
      (by simp) (isConnectedSet_pair_s6 G (hN0_cov a haN))
      (fun v hv => Or.inr ⟨a0, by simp, hN0_cov v hv⟩)
      ⟨G.neighborFinset a ∩ M0, inter_subset_right, by have := card_insert_le a0 ({a} : Finset V); simp at this; omega,
        fun m hm => Or.inr ⟨a, by simp, (G.mem_neighborFinset a m).mp (mem_inter.mp hm).1⟩⟩
  · push Not at hc1
    by_cases hc3 : ∃ x ∈ Sreach, C.card - 6 ≤ (insert x (G.neighborFinset x ∩ M0)).card
    · obtain ⟨x, hxS, hx_big⟩ := hc3
      have hxM := (mem_filter.mp hxS).1; obtain ⟨a, haN, hax⟩ := (mem_filter.mp hxS).2
      have hDc : ({a0, a, x} : Finset V).card ≤ 3 := by
        have h1 := card_insert_le a0 ({a, x} : Finset V); have h2 := card_insert_le a ({x} : Finset V); simp at h2; omega
      have hDconn : IsConnectedSet G ({a0, a, x} : Finset V) := by
        have hc1 : IsConnectedSet G {a, a0} := isConnectedSet_insert_of_adj G (isConnectedSet_singleton G a0) (mem_singleton_self a0) (hN0_cov a haN).symm
        have hc2 : IsConnectedSet G {x, a, a0} := isConnectedSet_insert_of_adj G hc1 (mem_insert_self a _) hax.symm
        convert hc2 using 1; ext t; simp only [mem_insert, mem_singleton]
        by_cases h1 : t = a0 <;> by_cases h2 : t = a <;> by_cases h3 : t = x <;> simp [h1, h2, h3]
      refine hfinish_D {a0, a, x}
        (insert_subset ha0C (insert_subset (inter_subset_right haN) (singleton_subset_iff.mpr (hM0_sub_C hxM))))
        (by simp) hDconn
        (fun v hv => Or.inr ⟨a0, by simp, hN0_cov v hv⟩)
        ⟨insert x (G.neighborFinset x ∩ M0), insert_subset hxM inter_subset_right, by omega, fun m hm => by
          rcases mem_insert.mp hm with rfl | hm'; exact Or.inl (by simp)
          exact Or.inr ⟨x, by simp, (G.mem_neighborFinset x m).mp (mem_inter.mp hm').1⟩⟩
    · push Not at hc3
      by_cases hfar : (M0 \ Sreach).Nonempty
      · let Cov0 := insert a0 (N0 ∪ Sreach)
        have hCov0_sub : Cov0 ⊆ C := insert_subset ha0C (union_subset inter_subset_right
          (fun m hm => hM0_sub_C (mem_filter.mp hm).1))
        have hfar_noN0 : ∀ y ∈ M0 \ Sreach, ∀ a ∈ N0, ¬ G.Adj a y := fun y hy a ha hay =>
          (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1, a, ha, hay⟩)
        have hfar_degM : ∀ y ∈ M0 \ Sreach, 4 ≤ (G.neighborFinset y ∩ M0).card := fun y hy => by
          have := hm_split y (mem_sdiff.mp hy).1
          have h0 : G.neighborFinset y ∩ N0 = ∅ := eq_empty_iff_forall_notMem.mpr fun a ha =>
            hfar_noN0 y hy a (mem_inter.mp ha).2 ((G.mem_neighborFinset y a).mp (mem_inter.mp ha).1).symm
          rw [h0, card_empty] at this; omega
        by_cases hfar_big : ∃ y ∈ M0 \ Sreach, C.card - 6 ≤ (insert y (G.neighborFinset y ∩ M0)).card
        · obtain ⟨y, hyfar, hy_big⟩ := hfar_big
          have hyM := (mem_sdiff.mp hyfar).1
          by_cases hy_hitS : (G.neighborFinset y ∩ Sreach).Nonempty
          · obtain ⟨x, hx⟩ := hy_hitS
            have hxS := (mem_inter.mp hx).2; have hxy := ((G.mem_neighborFinset y x).mp (mem_inter.mp hx).1).symm
            have hxM := (mem_filter.mp hxS).1; obtain ⟨a, haN, hax⟩ := (mem_filter.mp hxS).2
            have hDc : ({a0, a, x, y} : Finset V).card ≤ 4 := by
              have h1 := card_insert_le a0 ({a, x, y} : Finset V); have h2 := card_insert_le a ({x, y} : Finset V)
              have h3 := card_insert_le x ({y} : Finset V); simp at h3; omega
            have hDconn : IsConnectedSet G ({a0, a, x, y} : Finset V) := by
              have hc2' : IsConnectedSet G {a, a0} := isConnectedSet_insert_of_adj G (isConnectedSet_singleton G a0) (mem_singleton_self a0) (hN0_cov a haN).symm
              have hc3' : IsConnectedSet G {x, a, a0} := isConnectedSet_insert_of_adj G hc2' (mem_insert_self a _) hax.symm
              have hc4' : IsConnectedSet G {y, x, a, a0} := isConnectedSet_insert_of_adj G hc3' (mem_insert_self x _) hxy.symm
              convert hc4' using 1; ext t; simp only [mem_insert, mem_singleton]
              by_cases h1 : t = a0 <;> by_cases h2 : t = a <;> by_cases h3 : t = x <;> by_cases h4 : t = y <;> simp [h1, h2, h3, h4]
            have hsub_yM : insert y (G.neighborFinset y ∩ M0) ⊆ M0 := insert_subset hyM inter_subset_right
            have hcard_yM := card_le_card hsub_yM
            by_cases hC12_or_full : C.card = 12 ∨ (insert y (G.neighborFinset y ∩ M0)).card = M0.card
            · refine hfinish_D {a0, a, x, y}
                (insert_subset ha0C (insert_subset (inter_subset_right haN) (insert_subset (hM0_sub_C hxM) (singleton_subset_iff.mpr (hM0_sub_C hyM)))))
                (by simp) hDconn
                (fun v hv => Or.inr ⟨a0, by simp, hN0_cov v hv⟩)
                ⟨insert y (G.neighborFinset y ∩ M0), hsub_yM, by rcases hC12_or_full with h12 | hf <;> omega, fun m hm => by
                  rcases mem_insert.mp hm with rfl | hm'; exact Or.inl (by simp)
                  exact Or.inr ⟨y, by simp, (G.mem_neighborFinset y m).mp (mem_inter.mp hm').1⟩⟩
            · have hC11' : C.card = 11 := by omega
              have hM6 : M0.card = 6 := by omega
              have hyM5 : (insert y (G.neighborFinset y ∩ M0)).card = 5 := by omega
              have hy_degM4 : (G.neighborFinset y ∩ M0).card = 4 := by
                have hny : y ∉ G.neighborFinset y ∩ M0 := fun h => G.irrefl ((G.mem_neighborFinset y y).mp (mem_inter.mp h).1)
                rw [card_insert_of_notMem hny] at hyM5; omega
              have hRem1 : (M0 \ insert y (G.neighborFinset y ∩ M0)).card = 1 := by rw [card_sdiff_of_subset hsub_yM]; omega
              obtain ⟨m1, hm1_eq⟩ := card_eq_one.mp hRem1
              have hm1_diff : m1 ∈ M0 \ insert y (G.neighborFinset y ∩ M0) := hm1_eq ▸ mem_singleton_self m1
              have hm1M := (mem_sdiff.mp hm1_diff).1
              have hm1_ny : m1 ≠ y ∧ ¬ G.Adj y m1 := ⟨fun h => (mem_sdiff.mp hm1_diff).2 (by simp [h]),
                fun h => (mem_sdiff.mp hm1_diff).2 (mem_insert_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset y m1).mpr h, hm1M⟩))⟩
              let M4 := G.neighborFinset y ∩ M0
              have hM4_sub : M4 ⊆ (M0.erase y).erase m1 := fun t ht =>
                mem_erase.mpr ⟨fun h => (mem_sdiff.mp hm1_diff).2 (mem_insert_of_mem (h ▸ ht)),
                  mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset y t).mp (mem_inter.mp ht).1)).symm, (mem_inter.mp ht).2⟩⟩
              have hM4_eq : M4 = (M0.erase y).erase m1 := eq_of_subset_of_card_le hM4_sub
                (by rw [card_erase_of_mem (mem_erase.mpr ⟨hm1_ny.1, hm1M⟩), card_erase_of_mem hyM, hM6, hy_degM4])
              have hm1_ne_y := hm1_ny.1
              have hM4_mem : ∀ v ∈ M4, v ∈ M0 ∧ v ≠ y ∧ v ≠ m1 ∧ G.Adj y v := fun v hv =>
                ⟨(mem_inter.mp hv).2, (mem_erase.mp (mem_erase.mp (hM4_eq ▸ hv)).2).1, (mem_erase.mp (hM4_eq ▸ hv)).1,
                  (G.mem_neighborFinset y v).mp (mem_inter.mp hv).1⟩
              have hxM4 : x ∈ M4 := mem_inter.mpr ⟨(G.mem_neighborFinset y x).mpr hxy.symm, hxM⟩
              by_cases hcase1 : ∃ v ∈ M4, ∃ b ∈ N0, G.Adj b v ∧ (G.Adj v m1 ∨ G.Adj b m1)
              · obtain ⟨v, hvM4, b, hbN, hbv, hvm1⟩ := hcase1
                have hvM := (hM4_mem v hvM4).1; have hyv := (hM4_mem v hvM4).2.2.2
                have hc4 : ({a0, b, v, y} : Finset V).card ≤ 4 := by
                  have h1 := card_insert_le a0 ({b, v, y} : Finset V); have h2 := card_insert_le b ({v, y} : Finset V)
                  have h3 := card_insert_le v ({y} : Finset V); simp at h3; omega
                have hDconn' : IsConnectedSet G ({a0, b, v, y} : Finset V) := by
                  have hc2' : IsConnectedSet G {b, a0} := isConnectedSet_insert_of_adj G (isConnectedSet_singleton G a0) (mem_singleton_self a0) (hN0_cov b hbN).symm
                  have hc3' : IsConnectedSet G {v, b, a0} := isConnectedSet_insert_of_adj G hc2' (mem_insert_self b _) hbv.symm
                  have hc4' : IsConnectedSet G {y, v, b, a0} := isConnectedSet_insert_of_adj G hc3' (mem_insert_self v _) hyv
                  convert hc4' using 1; ext t; simp only [mem_insert, mem_singleton]; by_cases c1 : t = a0 <;> by_cases c2 : t = b <;> by_cases c3 : t = v <;> by_cases c4 : t = y <;> simp [c1, c2, c3, c4]
                refine hfinish_D {a0, b, v, y} (insert_subset ha0C (insert_subset (inter_subset_right hbN) (insert_subset (hM0_sub_C hvM) (singleton_subset_iff.mpr (hM0_sub_C hyM))))) (by simp) hDconn' (fun u hu => Or.inr ⟨a0, by simp, hN0_cov u hu⟩)
                  ⟨M0, subset_refl _, by omega, fun m hm => by
                    by_cases hmy : m = y; exact Or.inl (by simp [hmy])
                    by_cases hmm1 : m = m1; rcases hvm1 with h | h; exact Or.inr ⟨v, by simp, hmm1 ▸ h⟩; exact Or.inr ⟨b, by simp, hmm1 ▸ h⟩
                    exact Or.inr ⟨y, by simp, (hM4_mem m (hM4_eq ▸ mem_erase.mpr ⟨hmm1, mem_erase.mpr ⟨hmy, hm⟩⟩)).2.2.2⟩⟩
              · push Not at hcase1
                by_cases hcase2 : ∃ b ∈ N0, G.Adj b m1 ∧ ∃ z ∈ M0, G.Adj m1 z ∧ (insert z (G.neighborFinset z ∩ M0)).card = 6
                · obtain ⟨b, hbN, hbm1, z, hzM, hm1z, hz6⟩ := hcase2
                  have hc4 : ({a0, b, m1, z} : Finset V).card ≤ 4 := by
                    have h1 := card_insert_le a0 ({b, m1, z} : Finset V); have h2 := card_insert_le b ({m1, z} : Finset V); have h3 := card_insert_le m1 ({z} : Finset V); simp at h3; omega
                  have hDconn' : IsConnectedSet G ({a0, b, m1, z} : Finset V) := by
                    have hc2' : IsConnectedSet G {b, a0} := isConnectedSet_insert_of_adj G (isConnectedSet_singleton G a0) (mem_singleton_self a0) (hN0_cov b hbN).symm
                    have hc3' : IsConnectedSet G {m1, b, a0} := isConnectedSet_insert_of_adj G hc2' (mem_insert_self b _) hbm1.symm
                    have hc4' : IsConnectedSet G {z, m1, b, a0} := isConnectedSet_insert_of_adj G hc3' (mem_insert_self m1 _) hm1z.symm
                    convert hc4' using 1; ext t; simp only [mem_insert, mem_singleton]; by_cases c1 : t = a0 <;> by_cases c2 : t = b <;> by_cases c3 : t = m1 <;> by_cases c4 : t = z <;> simp [c1, c2, c3, c4]
                  have heqz : insert z (G.neighborFinset z ∩ M0) = M0 := eq_of_subset_of_card_le (insert_subset hzM inter_subset_right) (by omega)
                  refine hfinish_D {a0, b, m1, z} (insert_subset ha0C (insert_subset (inter_subset_right hbN) (insert_subset (hM0_sub_C hm1M) (singleton_subset_iff.mpr (hM0_sub_C hzM))))) (by simp) hDconn' (fun u hu => Or.inr ⟨a0, by simp, hN0_cov u hu⟩)
                    ⟨M0, subset_refl _, by omega, fun m hm => by
                      rcases mem_insert.mp (heqz ▸ hm) with rfl | hm'; exact Or.inl (by simp)
                      exact Or.inr ⟨z, by simp, (G.mem_neighborFinset z m).mp (mem_inter.mp hm').1⟩⟩
                · push Not at hcase2
                  by_cases hcase3 : ∃ v ∈ M4, ∃ b ∈ N0, G.Adj b v ∧ ∃ z ∈ M4, G.Adj m1 z ∧ G.Adj v z ∧ ∀ w ∈ M0, w = v ∨ w = z ∨ G.Adj v w ∨ G.Adj z w
                  · obtain ⟨v, hvM4, b, hbN, hbv, z, hzM4, hm1z, hvz, hdom⟩ := hcase3
                    have hvM := (hM4_mem v hvM4).1; have hzM := (hM4_mem z hzM4).1
                    have hc4 : ({a0, b, v, z} : Finset V).card ≤ 4 := by
                      have h1 := card_insert_le a0 ({b, v, z} : Finset V); have h2 := card_insert_le b ({v, z} : Finset V); have h3 := card_insert_le v ({z} : Finset V); simp at h3; omega
                    have hDconn' : IsConnectedSet G ({a0, b, v, z} : Finset V) := by
                      have hc2' : IsConnectedSet G {b, a0} := isConnectedSet_insert_of_adj G (isConnectedSet_singleton G a0) (mem_singleton_self a0) (hN0_cov b hbN).symm
                      have hc3' : IsConnectedSet G {v, b, a0} := isConnectedSet_insert_of_adj G hc2' (mem_insert_self b _) hbv.symm
                      have hc4' : IsConnectedSet G {z, v, b, a0} := isConnectedSet_insert_of_adj G hc3' (mem_insert_self v _) hvz.symm
                      convert hc4' using 1; ext t; simp only [mem_insert, mem_singleton]; by_cases c1 : t = a0 <;> by_cases c2 : t = b <;> by_cases c3 : t = v <;> by_cases c4 : t = z <;> simp [c1, c2, c3, c4]
                    refine hfinish_D {a0, b, v, z} (insert_subset ha0C (insert_subset (inter_subset_right hbN) (insert_subset (hM0_sub_C hvM) (singleton_subset_iff.mpr (hM0_sub_C hzM))))) (by simp) hDconn' (fun u hu => Or.inr ⟨a0, by simp, hN0_cov u hu⟩)
                      ⟨M0, subset_refl _, by omega, fun m hm => by
                        rcases hdom m hm with rfl | rfl | h | h
                        · exact Or.inl (by simp)
                        · exact Or.inl (by simp)
                        · exact Or.inr ⟨v, by simp, h⟩
                        · exact Or.inr ⟨z, by simp, h⟩⟩
                  · exfalso
                    let Nm1 := G.neighborFinset m1 ∩ N0
                    let S4 := M4 ∩ Sreach
                    have hxS4 : x ∈ S4 := mem_inter.mpr ⟨hxM4, hxS⟩
                    have hS4_pos : 1 ≤ S4.card := card_pos.mpr ⟨x, hxS4⟩
                    have hm1_noS : ∀ v ∈ S4, ¬ G.Adj m1 v := fun v hv hmv => by
                      obtain ⟨b, hbN, hbv⟩ := (mem_filter.mp (mem_inter.mp hv).2).2
                      exact (hcase1 v (mem_inter.mp hv).1 b hbN hbv).1 hmv.symm
                    have hm1_sub : G.neighborFinset m1 ∩ C ⊆ Nm1 ∪ (M4 \ S4) := fun t ht => by
                      have htC := (mem_inter.mp ht).2; have hmt := (G.mem_neighborFinset m1 t).mp (mem_inter.mp ht).1
                      rcases hpart_C t htC with hta0 | htN | htM
                      · exfalso; exact (mem_sdiff.mp hm1M).2 (mem_inter.mpr ⟨(G.mem_neighborFinset a0 m1).mpr (hta0 ▸ hmt).symm, hM0_sub_C hm1M⟩)
                      · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htN⟩)
                      · by_cases hty : t = y; exact absurd (hty ▸ hmt).symm hm1_ny.2
                        by_cases htm : t = m1; exact absurd (htm ▸ hmt) G.irrefl
                        have htM4 : t ∈ M4 := hM4_eq ▸ mem_erase.mpr ⟨htm, mem_erase.mpr ⟨hty, htM⟩⟩
                        exact mem_union_right _ (mem_sdiff.mpr ⟨htM4, fun h => hm1_noS t h hmt⟩)
                    have hm1_deg_le : (G.neighborFinset m1 ∩ C).card ≤ Nm1.card + (M4 \ S4).card := (card_le_card hm1_sub).trans (card_union_le _ _)
                    have hS4_diff : (M4 \ S4).card = 4 - S4.card := by rw [card_sdiff_of_subset inter_subset_left, hy_degM4]
                    have hm1_ge4 := hdeg4 m1 (hM0_sub_C hm1M)
                    have hNm1_pos : 1 ≤ Nm1.card := by
                      by_contra h0; have hNm1_0 : Nm1.card = 0 := by omega
                      rw [card_eq_zero.mp hNm1_0] at hm1_sub
                      have hsub_all : G.neighborFinset m1 ∩ C ⊆ M4 \ S4 := fun t ht => by have := hm1_sub ht; simp at this; exact mem_sdiff.mpr this
                      have h1 := card_le_card hsub_all; have h2 : (M4 \ S4).card ≤ 3 := by omega
                      omega
                    have hv_degN : ∀ v ∈ S4, G.neighborFinset v ∩ N0 ⊆ N0 \ Nm1 := fun v hv b hb => by
                      obtain ⟨b0, hb0N, hbv⟩ := (mem_filter.mp (mem_inter.mp hv).2).2
                      refine mem_sdiff.mpr ⟨(mem_inter.mp hb).2, fun hm1b => ?_⟩
                      exact (hcase1 v (mem_inter.mp hv).1 b (mem_inter.mp hb).2 ((G.mem_neighborFinset v b).mp (mem_inter.mp hb).1).symm).2 ((G.mem_neighborFinset m1 b).mp (mem_inter.mp hm1b).1).symm
                    have hv_deg_le : ∀ v ∈ S4, (G.neighborFinset v ∩ C).card ≤ 7 - Nm1.card := fun v hv => by
                      have hvM4 := (mem_inter.mp hv).1; have hvS := (mem_inter.mp hv).2; have hvM := (hM4_mem v hvM4).1
                      have hvc : (G.neighborFinset v ∩ M0).card ≤ 3 := by
                        have hnot := hc3 v hvS; have hv_ni : v ∉ G.neighborFinset v ∩ M0 := fun h => G.irrefl ((G.mem_neighborFinset v v).mp (mem_inter.mp h).1)
                        rw [card_insert_of_notMem hv_ni] at hnot; omega
                      have hsub : G.neighborFinset v ∩ C ⊆ (G.neighborFinset v ∩ M0) ∪ (G.neighborFinset v ∩ N0) := fun t ht => by
                        rcases hpart_C t (mem_inter.mp ht).2 with hta0 | htN | htM
                        · exfalso; exact (mem_sdiff.mp hvM).2 (mem_inter.mpr ⟨(G.mem_neighborFinset a0 v).mpr (hta0 ▸ (G.mem_neighborFinset v t).mp (mem_inter.mp ht).1).symm, hM0_sub_C hvM⟩)
                        · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htN⟩)
                        · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htM⟩)
                      have h1 := (card_le_card hsub).trans (card_union_le _ _)
                      have h2 := (card_le_card (hv_degN v hv)).trans (by rw [card_sdiff_of_subset inter_subset_right, hN4])
                      have hNm1_le4 : Nm1.card ≤ 4 := (card_le_card inter_subset_right).trans (by rw [hN4])
                      dsimp only [Nm1] at *; omega
                    have hz_deg4 : ∀ z ∈ M4 \ S4, (G.neighborFinset z ∩ C).card = 4 := fun z hz => by
                      have hzM4 := (mem_sdiff.mp hz).1; have hz_nS := (mem_sdiff.mp hz).2; have hzM := (hM4_mem z hzM4).1
                      have hsub : G.neighborFinset z ∩ C ⊆ G.neighborFinset z ∩ M0 := fun t ht => by
                        rcases hpart_C t (mem_inter.mp ht).2 with hta0 | htN | htM
                        · exfalso; exact (mem_sdiff.mp hzM).2 (mem_inter.mpr ⟨(G.mem_neighborFinset a0 z).mpr (hta0 ▸ (G.mem_neighborFinset z t).mp (mem_inter.mp ht).1).symm, hM0_sub_C hzM⟩)
                        · exfalso; exact hz_nS (mem_inter.mpr ⟨hzM4, mem_filter.mpr ⟨hzM, t, htN, ((G.mem_neighborFinset z t).mp (mem_inter.mp ht).1).symm⟩⟩)
                        · exact mem_inter.mpr ⟨(mem_inter.mp ht).1, htM⟩
                      have h1 := card_le_card hsub; have hge := hdeg4 z (hM0_sub_C hzM)
                      by_cases hm1z : G.Adj m1 z
                      · obtain ⟨b0, hb0⟩ := card_pos.mp (by omega : 0 < Nm1.card)
                        have hnot := hcase2 b0 (mem_inter.mp hb0).2 ((G.mem_neighborFinset m1 b0).mp (mem_inter.mp hb0).1).symm z hzM hm1z
                        have hni : z ∉ G.neighborFinset z ∩ M0 := fun h => G.irrefl ((G.mem_neighborFinset z z).mp (mem_inter.mp h).1)
                        have hle5 : (insert z (G.neighborFinset z ∩ M0)).card ≤ 5 := by
                          have hlt := card_le_card (insert_subset hzM inter_subset_right : insert z (G.neighborFinset z ∩ M0) ⊆ M0); omega
                        rw [card_insert_of_notMem hni] at hnot hle5; omega
                      · have hsub2 : G.neighborFinset z ∩ M0 ⊆ (M0.erase z).erase m1 := fun t ht =>
                          mem_erase.mpr ⟨fun h => hm1z (h ▸ (G.mem_neighborFinset z t).mp (mem_inter.mp ht).1).symm,
                            mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset z t).mp (mem_inter.mp ht).1)).symm, (mem_inter.mp ht).2⟩⟩
                        have h2 := card_le_card hsub2; rw [card_erase_of_mem (mem_erase.mpr ⟨(hM4_mem z hzM4).2.2.1.symm, hm1M⟩), card_erase_of_mem hzM, hM6] at h2; omega
                    have ha0_nM4 : a0 ∉ M4 := fun h => (mem_erase.mp (mem_sdiff.mp (hM4_mem a0 h).1).1).1 rfl
                    have hy_nM4 : y ∉ M4 := fun h => (hM4_mem y h).2.1 rfl
                    have ha0_ne_y : a0 ≠ y := fun h => (mem_erase.mp (mem_sdiff.mp hyM).1).1 h.symm
                    have hy_degC4 : (G.neighborFinset y ∩ C).card = 4 := by
                      have heq : G.neighborFinset y ∩ C = M4 := by
                        ext t; simp only [M4, mem_inter, G.mem_neighborFinset]; constructor
                        · intro ⟨hyt, htC⟩; refine ⟨hyt, ?_⟩
                          rcases hpart_C t htC with hta0 | htN | htM; exact absurd (hta0 ▸ hyt).symm (fun h => (mem_sdiff.mp hyM).2 (mem_inter.mpr ⟨(G.mem_neighborFinset a0 y).mpr h, hM0_sub_C hyM⟩))
                          exact absurd hyt.symm (fun h => (mem_sdiff.mp hyfar).2 (mem_filter.mpr ⟨hyM, t, htN, h⟩)); exact htM
                        · intro ⟨hyt, htM⟩; exact ⟨hyt, hM0_sub_C htM⟩
                      rw [heq, hy_degM4]
                    let F4 := C.filter (fun v => (G.neighborFinset v ∩ C).card = 4)
                    have hF4_le5 : F4.card ≤ 5 := hcnt4
                    have hbase_sub : insert a0 (insert y (M4 \ S4)) ⊆ F4 := fun t ht => by
                      rcases mem_insert.mp ht with rfl | ht1; exact mem_filter.mpr ⟨ha0C, hdeg_a0⟩
                      rcases mem_insert.mp ht1 with rfl | ht2; exact mem_filter.mpr ⟨hM0_sub_C hyM, hy_degC4⟩
                      exact mem_filter.mpr ⟨hM0_sub_C (hM4_mem t (mem_sdiff.mp ht2).1).1, hz_deg4 t ht2⟩
                    have ha0_nMS : a0 ∉ M4 \ S4 := fun h => ha0_nM4 (mem_sdiff.mp h).1
                    have hy_nMS : y ∉ M4 \ S4 := fun h => hy_nM4 (mem_sdiff.mp h).1
                    have hNm1_le3 : Nm1.card ≤ 3 := by
                      by_contra h4; have hNm1_ge4 : 4 ≤ Nm1.card := by omega
                      have hS4_subF : S4 ⊆ F4 := fun v hv => mem_filter.mpr ⟨hM0_sub_C (hM4_mem v (mem_inter.mp hv).1).1, by have := hv_deg_le v hv; have := hdeg4 v (hM0_sub_C (hM4_mem v (mem_inter.mp hv).1).1); omega⟩
                      have hun_sub : insert a0 (insert y M4) ⊆ F4 := fun t ht => by
                        rcases mem_insert.mp ht with rfl | ht1; exact mem_filter.mpr ⟨ha0C, hdeg_a0⟩
                        rcases mem_insert.mp ht1 with rfl | ht2; exact mem_filter.mpr ⟨hM0_sub_C hyM, hy_degC4⟩
                        by_cases hts : t ∈ S4; exact hS4_subF hts; exact hbase_sub (mem_insert_of_mem (mem_insert_of_mem (mem_sdiff.mpr ⟨ht2, hts⟩)))
                      have h1 := card_le_card hun_sub; rw [card_insert_of_notMem (by simp [ha0_ne_y, ha0_nM4]), card_insert_of_notMem hy_nM4, hy_degM4] at h1; omega
                    have hm1_nbase : m1 ∉ insert a0 (insert y (M4 \ S4)) := fun h => by
                      rcases mem_insert.mp h with h | h1; exact (mem_erase.mp (mem_sdiff.mp hm1M).1).1 h
                      rcases mem_insert.mp h1 with h | h2; exact hm1_ny.1 h
                      exact (hM4_mem m1 (mem_sdiff.mp h2).1).2.2.1 rfl
                    have hNm1_ne1 : Nm1.card ≠ 1 := fun h1 => by
                      have hS1 : S4.card = 1 := by omega
                      have hm1_eq4 : (G.neighborFinset m1 ∩ C).card = 4 := by omega
                      have hsub : insert m1 (insert a0 (insert y (M4 \ S4))) ⊆ F4 := fun t ht => by
                        rcases mem_insert.mp ht with rfl | ht'; exact mem_filter.mpr ⟨hM0_sub_C hm1M, hm1_eq4⟩; exact hbase_sub ht'
                      have hc := card_le_card hsub; rw [card_insert_of_notMem hm1_nbase, card_insert_of_notMem (by simp [ha0_ne_y, ha0_nMS]), card_insert_of_notMem hy_nMS, hS4_diff, hS1] at hc; omega
                    have hNm1_ne3 : Nm1.card ≠ 3 := fun h3 => by
                      have hS4_subF : S4 ⊆ F4 := fun v hv => mem_filter.mpr ⟨hM0_sub_C (hM4_mem v (mem_inter.mp hv).1).1, by have := hv_deg_le v hv; have := hdeg4 v (hM0_sub_C (hM4_mem v (mem_inter.mp hv).1).1); omega⟩
                      have hun_sub : insert a0 (insert y M4) ⊆ F4 := fun t ht => by
                        rcases mem_insert.mp ht with rfl | ht1; exact mem_filter.mpr ⟨ha0C, hdeg_a0⟩
                        rcases mem_insert.mp ht1 with rfl | ht2; exact mem_filter.mpr ⟨hM0_sub_C hyM, hy_degC4⟩
                        by_cases hts : t ∈ S4; exact hS4_subF hts; exact hbase_sub (mem_insert_of_mem (mem_insert_of_mem (mem_sdiff.mpr ⟨ht2, hts⟩)))
                      have h1 := card_le_card hun_sub; rw [card_insert_of_notMem (by simp [ha0_ne_y, ha0_nM4]), card_insert_of_notMem hy_nM4, hy_degM4] at h1; omega
                    have hNm1_2 : Nm1.card = 2 := by omega
                    have hS4_le2 : S4.card ≤ 2 := by omega
                    by_cases hS2 : S4.card = 2
                    · have hm1_eq4 : (G.neighborFinset m1 ∩ C).card = 4 := by omega
                      have hm1_all_diff : M4 \ S4 ⊆ G.neighborFinset m1 ∩ C := by
                        by_contra hno; rw [not_subset] at hno; obtain ⟨z0, hz0_diff, hz0_n⟩ := hno
                        have hsub2 : G.neighborFinset m1 ∩ C ⊆ Nm1 ∪ ((M4 \ S4).erase z0) := fun t ht => by
                          rcases mem_union.mp (hm1_sub ht) with h1 | h2; exact mem_union_left _ h1
                          exact mem_union_right _ (mem_erase.mpr ⟨fun h => hz0_n (h ▸ ht), h2⟩)
                        have h1 := (card_le_card hsub2).trans (card_union_le _ _); rw [card_erase_of_mem hz0_diff, hS4_diff, hS2, hNm1_2] at h1; omega
                      have hS_deg5 : ∀ v ∈ S4, 5 ≤ (G.neighborFinset v ∩ C).card := fun v hv => by
                        by_contra hlt; have hveq4 : (G.neighborFinset v ∩ C).card = 4 := by have := hdeg4 v (hM0_sub_C (hM4_mem v (mem_inter.mp hv).1).1); omega
                        have hv_nbase : v ∉ insert m1 (insert a0 (insert y (M4 \ S4))) := fun h => by
                          rcases mem_insert.mp h with h1 | h2; exact (hM4_mem v (mem_inter.mp hv).1).2.2.1 h1
                          rcases mem_insert.mp h2 with h1 | h2; exact ha0_nM4 (h1 ▸ (mem_inter.mp hv).1)
                          rcases mem_insert.mp h2 with h1 | h2; exact hy_nM4 (h1 ▸ (mem_inter.mp hv).1)
                          exact (mem_sdiff.mp h2).2 hv
                        have hsub : insert v (insert m1 (insert a0 (insert y (M4 \ S4)))) ⊆ F4 := fun t ht => by
                          rcases mem_insert.mp ht with htv | ht'; exact mem_filter.mpr ⟨htv ▸ hM0_sub_C (hM4_mem v (mem_inter.mp hv).1).1, htv ▸ hveq4⟩
                          rcases mem_insert.mp ht' with rfl | ht''; exact mem_filter.mpr ⟨hM0_sub_C hm1M, hm1_eq4⟩; exact hbase_sub ht''
                        have hc := card_le_card hsub; rw [card_insert_of_notMem hv_nbase, card_insert_of_notMem hm1_nbase, card_insert_of_notMem (by simp [ha0_ne_y, ha0_nMS]), card_insert_of_notMem hy_nMS, hS4_diff, hS2] at hc; omega
                      have hx_degM3 : (G.neighborFinset x ∩ M0).card = 3 := by
                        have hsub : G.neighborFinset x ∩ C ⊆ (G.neighborFinset x ∩ M0) ∪ (G.neighborFinset x ∩ N0) := fun t ht => by
                          rcases hpart_C t (mem_inter.mp ht).2 with hta0 | htN | htM
                          · exfalso; exact (mem_sdiff.mp hxM).2 (mem_inter.mpr ⟨(G.mem_neighborFinset a0 x).mpr (hta0 ▸ (G.mem_neighborFinset x t).mp (mem_inter.mp ht).1).symm, hM0_sub_C hxM⟩)
                          · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htN⟩)
                          · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htM⟩)
                        have h1 := (card_le_card hsub).trans (card_union_le _ _)
                        have h2 := (card_le_card (hv_degN x hxS4)).trans (by rw [card_sdiff_of_subset inter_subset_right, hN4])
                        have hNm1_le4 : Nm1.card ≤ 4 := (card_le_card inter_subset_right).trans (by rw [hN4])
                        have hnot := hc3 x hxS; have hx_ni : x ∉ G.neighborFinset x ∩ M0 := fun h => G.irrefl ((G.mem_neighborFinset x x).mp (mem_inter.mp h).1)
                        have := hS_deg5 x hxS4; rw [card_insert_of_notMem hx_ni] at hnot; dsimp only [Nm1] at *; omega
                      have hx_hit_diff : ((G.neighborFinset x ∩ M0) ∩ (M4 \ S4)).Nonempty := by
                        by_contra h0; rw [not_nonempty_iff_eq_empty] at h0
                        have hsub' : (G.neighborFinset x ∩ M0).erase y ⊆ S4.erase x := fun t ht => by
                          have ht' := (mem_erase.mp ht).2; have hty := (mem_erase.mp ht).1
                          have htM := (mem_inter.mp ht').2; have htx : t ≠ x := (G.ne_of_adj ((G.mem_neighborFinset x t).mp (mem_inter.mp ht').1)).symm
                          have htm1 : t ≠ m1 := fun h => hm1_noS x hxS4 (h ▸ (G.mem_neighborFinset x t).mp (mem_inter.mp ht').1).symm
                          have htM4 : t ∈ M4 := hM4_eq ▸ mem_erase.mpr ⟨htm1, mem_erase.mpr ⟨hty, htM⟩⟩
                          exact mem_erase.mpr ⟨htx, by by_contra hns; exact notMem_empty t (h0 ▸ mem_inter.mpr ⟨ht', mem_sdiff.mpr ⟨htM4, hns⟩⟩)⟩
                        have hc := card_le_card hsub'; rw [card_erase_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset x y).mpr hxy, hyM⟩), card_erase_of_mem hxS4, hx_degM3, hS2] at hc; omega
                      obtain ⟨z, hz⟩ := hx_hit_diff
                      have hxz : G.Adj x z := (G.mem_neighborFinset x z).mp (mem_inter.mp (mem_inter.mp hz).1).1
                      have hz_diff := (mem_inter.mp hz).2; have hzM4 := (mem_sdiff.mp hz_diff).1; have hzM := (hM4_mem z hzM4).1
                      have hm1z : G.Adj m1 z := (G.mem_neighborFinset m1 z).mp (mem_inter.mp (hm1_all_diff hz_diff)).1
                      apply hcase3; refine ⟨x, hxM4, a, haN, hax, z, hzM4, hm1z, hxz, fun w hw => ?_⟩
                      by_cases hwx : w = x; exact Or.inl hwx
                      by_cases hwz : w = z; exact Or.inr (Or.inl hwz)
                      by_cases hwy : w = y; exact Or.inr (Or.inr (Or.inl (hwy ▸ hxy)))
                      by_cases hwm1 : w = m1; exact Or.inr (Or.inr (Or.inr (hwm1 ▸ hm1z.symm)))
                      have hwM4 : w ∈ M4 := hM4_eq ▸ mem_erase.mpr ⟨hwm1, mem_erase.mpr ⟨hwy, hw⟩⟩
                      by_cases hwS : w ∈ S4
                      · by_contra hno; push Not at hno
                        have hw_degM3 : (G.neighborFinset w ∩ M0).card = 3 := by
                          have hsub : G.neighborFinset w ∩ C ⊆ (G.neighborFinset w ∩ M0) ∪ (G.neighborFinset w ∩ N0) := fun t ht => by
                            rcases hpart_C t (mem_inter.mp ht).2 with hta0 | htN | htM
                            · exfalso; exact (mem_sdiff.mp hw).2 (mem_inter.mpr ⟨(G.mem_neighborFinset a0 w).mpr (hta0 ▸ (G.mem_neighborFinset w t).mp (mem_inter.mp ht).1).symm, hM0_sub_C hw⟩)
                            · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htN⟩)
                            · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htM⟩)
                          have h1 := (card_le_card hsub).trans (card_union_le _ _)
                          have h2 := (card_le_card (hv_degN w hwS)).trans (by rw [card_sdiff_of_subset inter_subset_right, hN4])
                          have hNm1_le4 : Nm1.card ≤ 4 := (card_le_card inter_subset_right).trans (by rw [hN4])
                          have hnot := hc3 w (mem_inter.mp hwS).2; have hw_ni : w ∉ G.neighborFinset w ∩ M0 := fun h => G.irrefl ((G.mem_neighborFinset w w).mp (mem_inter.mp h).1)
                          have := hS_deg5 w hwS; rw [card_insert_of_notMem hw_ni] at hnot; dsimp only [Nm1] at *; omega
                        have hsub_w : G.neighborFinset w ∩ M0 ⊆ (((M0.erase w).erase m1).erase x).erase z := fun t ht =>
                          mem_erase.mpr ⟨fun h => hno.2.2.2 (h ▸ ((G.mem_neighborFinset w t).mp (mem_inter.mp ht).1).symm),
                            mem_erase.mpr ⟨fun h => hno.2.2.1 (h ▸ ((G.mem_neighborFinset w t).mp (mem_inter.mp ht).1).symm),
                              mem_erase.mpr ⟨fun h => hm1_noS w hwS (h ▸ (G.mem_neighborFinset w t).mp (mem_inter.mp ht).1).symm,
                                mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset w t).mp (mem_inter.mp ht).1)).symm, (mem_inter.mp ht).2⟩⟩⟩⟩
                        have hz_n_x : z ≠ x := fun h => G.irrefl (h ▸ hxz)
                        have h1 := card_le_card hsub_w
                        rw [card_erase_of_mem (mem_erase.mpr ⟨hz_n_x, mem_erase.mpr ⟨(hM4_mem z hzM4).2.2.1, mem_erase.mpr ⟨Ne.symm hwz, hzM⟩⟩⟩),
                          card_erase_of_mem (mem_erase.mpr ⟨(hM4_mem x hxM4).2.2.1, mem_erase.mpr ⟨Ne.symm hwx, hxM⟩⟩),
                          card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hwm1, hm1M⟩), card_erase_of_mem hw, hM6] at h1; omega
                      · by_contra hno; push Not at hno
                        have hw_diff : w ∈ M4 \ S4 := mem_sdiff.mpr ⟨hwM4, hwS⟩
                        have hsub_w : G.neighborFinset w ∩ C ⊆ ((M0.erase w).erase x).erase z := fun t ht => by
                          have htC := (mem_inter.mp ht).2; have hwt := (G.mem_neighborFinset w t).mp (mem_inter.mp ht).1
                          rcases hpart_C t htC with hta0 | htN | htM
                          · exfalso; exact (mem_sdiff.mp hw).2 (mem_inter.mpr ⟨(G.mem_neighborFinset a0 w).mpr (hta0 ▸ hwt).symm, hM0_sub_C hw⟩)
                          · exfalso; exact hwS (mem_inter.mpr ⟨hwM4, mem_filter.mpr ⟨hw, t, htN, hwt.symm⟩⟩)
                          · exact mem_erase.mpr ⟨fun h => hno.2.2.2 (h ▸ hwt.symm), mem_erase.mpr ⟨fun h => hno.2.2.1 (h ▸ hwt.symm), mem_erase.mpr ⟨hwt.ne.symm, htM⟩⟩⟩
                        have hz_n_x : z ≠ x := fun h => G.irrefl (h ▸ hxz)
                        have h1' := card_le_card hsub_w
                        rw [card_erase_of_mem (mem_erase.mpr ⟨hz_n_x, mem_erase.mpr ⟨Ne.symm hwz, hzM⟩⟩), card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hwx, hxM⟩), card_erase_of_mem hw, hM6] at h1'
                        have := hdeg4 w (hM0_sub_C hw); omega
                    · have hS1 : S4.card = 1 := by omega
                      have hS4_eq : S4 = {x} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hxS4) (by rw [card_singleton, hS1])).symm
                      have hDiff3 : (M4 \ S4).card = 3 := by omega
                      have hm1_deg5 : 5 ≤ (G.neighborFinset m1 ∩ C).card := by
                        by_contra hlt; have hm1_eq4 : (G.neighborFinset m1 ∩ C).card = 4 := by omega
                        have hsub : insert m1 (insert a0 (insert y (M4 \ S4))) ⊆ F4 := fun t ht => by
                          rcases mem_insert.mp ht with rfl | ht'; exact mem_filter.mpr ⟨hM0_sub_C hm1M, hm1_eq4⟩; exact hbase_sub ht'
                        have hc := card_le_card hsub; rw [card_insert_of_notMem hm1_nbase, card_insert_of_notMem (by simp [ha0_ne_y, ha0_nMS]), card_insert_of_notMem hy_nMS, hDiff3] at hc; omega
                      have hm1_all_diff : M4 \ S4 ⊆ G.neighborFinset m1 ∩ C := by
                        by_contra hno; rw [not_subset] at hno; obtain ⟨z0, hz0_diff, hz0_n⟩ := hno
                        have hsub2 : G.neighborFinset m1 ∩ C ⊆ Nm1 ∪ ((M4 \ S4).erase z0) := fun t ht => by
                          rcases mem_union.mp (hm1_sub ht) with h1 | h2; exact mem_union_left _ h1
                          exact mem_union_right _ (mem_erase.mpr ⟨fun h => hz0_n (h ▸ ht), h2⟩)
                        have h1 := (card_le_card hsub2).trans (card_union_le _ _); rw [card_erase_of_mem hz0_diff, hDiff3, hNm1_2] at h1; omega
                      have hx_deg5 : 5 ≤ (G.neighborFinset x ∩ C).card := by
                        by_contra hlt; have hx_eq4 : (G.neighborFinset x ∩ C).card = 4 := by have := hdeg4 x (hM0_sub_C hxM); omega
                        have hx_nbase : x ∉ insert a0 (insert y (M4 \ S4)) := fun h => by
                          rcases mem_insert.mp h with h1 | h2; exact ha0_nM4 (h1 ▸ hxM4)
                          rcases mem_insert.mp h2 with h1 | h2; exact hy_nM4 (h1 ▸ hxM4)
                          exact (mem_sdiff.mp h2).2 hxS4
                        have hsub : insert x (insert a0 (insert y (M4 \ S4))) ⊆ F4 := fun t ht => by
                          rcases mem_insert.mp ht with rfl | ht'; exact mem_filter.mpr ⟨hM0_sub_C hxM, hx_eq4⟩; exact hbase_sub ht'
                        have hc := card_le_card hsub; rw [card_insert_of_notMem hx_nbase, card_insert_of_notMem (by simp [ha0_ne_y, ha0_nMS]), card_insert_of_notMem hy_nMS, hDiff3] at hc; omega
                      have hx_degM3 : (G.neighborFinset x ∩ M0).card = 3 := by
                        have hsub : G.neighborFinset x ∩ C ⊆ (G.neighborFinset x ∩ M0) ∪ (G.neighborFinset x ∩ N0) := fun t ht => by
                          rcases hpart_C t (mem_inter.mp ht).2 with hta0 | htN | htM
                          · exfalso; exact (mem_sdiff.mp hxM).2 (mem_inter.mpr ⟨(G.mem_neighborFinset a0 x).mpr (hta0 ▸ (G.mem_neighborFinset x t).mp (mem_inter.mp ht).1).symm, hM0_sub_C hxM⟩)
                          · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htN⟩)
                          · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htM⟩)
                        have h1 := (card_le_card hsub).trans (card_union_le _ _)
                        have h2 := (card_le_card (hv_degN x hxS4)).trans (by rw [card_sdiff_of_subset inter_subset_right, hN4])
                        have hNm1_le4 : Nm1.card ≤ 4 := (card_le_card inter_subset_right).trans (by rw [hN4])
                        have hnot := hc3 x hxS; have hx_ni : x ∉ G.neighborFinset x ∩ M0 := fun h => G.irrefl ((G.mem_neighborFinset x x).mp (mem_inter.mp h).1)
                        rw [card_insert_of_notMem hx_ni] at hnot; dsimp only [Nm1] at *; omega
                      have hx_diff2 : ((G.neighborFinset x ∩ M0) ∩ (M4 \ S4)).card = 2 := by
                        have hsub : (G.neighborFinset x ∩ M0).erase y ⊆ M4 \ S4 := fun t ht => by
                          have ht' := (mem_erase.mp ht).2; have hty := (mem_erase.mp ht).1
                          have htx : t ≠ x := (G.ne_of_adj ((G.mem_neighborFinset x t).mp (mem_inter.mp ht').1)).symm
                          have htm1 : t ≠ m1 := fun h => hm1_noS x hxS4 (h ▸ (G.mem_neighborFinset x t).mp (mem_inter.mp ht').1).symm
                          have htM4 : t ∈ M4 := hM4_eq ▸ mem_erase.mpr ⟨htm1, mem_erase.mpr ⟨hty, (mem_inter.mp ht').2⟩⟩
                          exact mem_sdiff.mpr ⟨htM4, fun h => htx (mem_singleton.mp (hS4_eq ▸ h))⟩
                        have heq : (G.neighborFinset x ∩ M0) ∩ (M4 \ S4) = (G.neighborFinset x ∩ M0).erase y := by
                          ext t; simp only [mem_inter, mem_erase, mem_sdiff]; constructor
                          · intro ⟨ht, ht4, _⟩; exact ⟨(hM4_mem t ht4).2.1, ht⟩
                          · intro ⟨hty, ht⟩; exact ⟨ht, mem_sdiff.mp (hsub (mem_erase.mpr ⟨hty, mem_inter.mpr ht⟩))⟩
                        rw [heq, card_erase_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset x y).mpr hxy, hyM⟩), hx_degM3]
                      obtain ⟨z1, hz1, z2, hz2, hz12⟩ := one_lt_card.mp (by omega : 1 < ((G.neighborFinset x ∩ M0) ∩ (M4 \ S4)).card)
                      have hsub12 : {z1, z2} ⊆ M4 \ S4 := insert_subset (mem_inter.mp hz1).2 (singleton_subset_iff.mpr (mem_inter.mp hz2).2)
                      have hrem1 : ((M4 \ S4) \ {z1, z2}).card = 1 := by rw [card_sdiff_of_subset hsub12, card_pair hz12, hDiff3]
                      obtain ⟨z3, hz3_eq⟩ := card_eq_one.mp hrem1
                      have hz3_diff := (mem_sdiff.mp (hz3_eq ▸ mem_singleton_self z3)).1
                      have hz3_n12 := (mem_sdiff.mp (hz3_eq ▸ mem_singleton_self z3)).2
                      have hz3_nx : ¬ G.Adj x z3 := fun h => hz3_n12 (by
                        have hmem : z3 ∈ (G.neighborFinset x ∩ M0) ∩ (M4 \ S4) := mem_inter.mpr ⟨mem_inter.mpr ⟨(G.mem_neighborFinset x z3).mpr h, (hM4_mem z3 (mem_sdiff.mp hz3_diff).1).1⟩, hz3_diff⟩
                        have hcard3 := card_le_card (insert_subset hmem (insert_subset hz1 (singleton_subset_iff.mpr hz2)))
                        rw [card_insert_of_notMem hz3_n12, card_pair hz12, hx_diff2] at hcard3; omega)
                      have hz3_sub : G.neighborFinset z3 ∩ C ⊆ {y, m1, z1, z2} := fun t ht => by
                        have htC := (mem_inter.mp ht).2; have hz3t := (G.mem_neighborFinset z3 t).mp (mem_inter.mp ht).1
                        have hz3M4 := (mem_sdiff.mp hz3_diff).1; have hz3M := (hM4_mem z3 hz3M4).1
                        rcases hpart_C t htC with hta0 | htN | htM
                        · exfalso; exact (mem_sdiff.mp hz3M).2 (mem_inter.mpr ⟨(G.mem_neighborFinset a0 z3).mpr (hta0 ▸ hz3t).symm, hM0_sub_C hz3M⟩)
                        · exfalso; exact (mem_sdiff.mp hz3_diff).2 (mem_inter.mpr ⟨hz3M4, mem_filter.mpr ⟨hz3M, t, htN, hz3t.symm⟩⟩)
                        · by_cases hty : t = y; simp [hty]
                          by_cases htm : t = m1; simp [htm]
                          have htx : t ≠ x := fun h => hz3_nx (h ▸ hz3t.symm)
                          have htz3 : t ≠ z3 := hz3t.ne.symm
                          have htM4 : t ∈ M4 := hM4_eq ▸ mem_erase.mpr ⟨htm, mem_erase.mpr ⟨hty, htM⟩⟩
                          have ht_diff : t ∈ M4 \ S4 := mem_sdiff.mpr ⟨htM4, fun h => htx (mem_singleton.mp (hS4_eq ▸ h))⟩
                          by_contra hno; exact htz3 (mem_singleton.mp (hz3_eq ▸ mem_sdiff.mpr ⟨ht_diff, fun h => hno (by simp [h])⟩))
                      have hz3_hit12 : G.Adj z1 z3 ∧ G.Adj z2 z3 := by
                        have hz3_4 := hdeg4 z3 (hM0_sub_C (hM4_mem z3 (mem_sdiff.mp hz3_diff).1).1)
                        have hsub_1 : z1 ∈ G.neighborFinset z3 ∩ C := by
                          by_contra hno; have hsub' : G.neighborFinset z3 ∩ C ⊆ {y, m1, z2} := fun t ht => by
                            rcases mem_insert.mp (hz3_sub ht) with rfl | ht1; simp
                            rcases mem_insert.mp ht1 with rfl | ht2; simp
                            rcases mem_insert.mp ht2 with rfl | ht3; exact absurd ht hno; simp [mem_singleton.mp ht3]
                          have h1 := (card_le_card hsub').trans ((card_insert_le y ({m1, z2} : Finset V)).trans (Nat.succ_le_succ ((card_insert_le m1 ({z2} : Finset V)).trans (by rw [card_singleton])))); omega
                        have hsub_2 : z2 ∈ G.neighborFinset z3 ∩ C := by
                          by_contra hno; have hsub' : G.neighborFinset z3 ∩ C ⊆ {y, m1, z1} := fun t ht => by
                            rcases mem_insert.mp (hz3_sub ht) with rfl | ht1; simp
                            rcases mem_insert.mp ht1 with rfl | ht2; simp
                            rcases mem_insert.mp ht2 with rfl | ht3; simp
                            exact absurd (mem_singleton.mp ht3 ▸ ht) hno
                          have h1 := (card_le_card hsub').trans ((card_insert_le y ({m1, z1} : Finset V)).trans (Nat.succ_le_succ ((card_insert_le m1 ({z1} : Finset V)).trans (by rw [card_singleton])))); omega
                        exact ⟨((G.mem_neighborFinset z3 z1).mp (mem_inter.mp hsub_1).1).symm, ((G.mem_neighborFinset z3 z2).mp (mem_inter.mp hsub_2).1).symm⟩
                      have hxz1 : G.Adj x z1 := (G.mem_neighborFinset x z1).mp (mem_inter.mp (mem_inter.mp hz1).1).1
                      have hxz2 : G.Adj x z2 := (G.mem_neighborFinset x z2).mp (mem_inter.mp (mem_inter.mp hz2).1).1
                      have hm1z1 : G.Adj m1 z1 := (G.mem_neighborFinset m1 z1).mp (mem_inter.mp (hm1_all_diff (mem_inter.mp hz1).2)).1
                      apply hcase3; refine ⟨x, hxM4, a, haN, hax, z1, (mem_sdiff.mp (mem_inter.mp hz1).2).1, hm1z1, hxz1, fun w hw => ?_⟩
                      by_cases hwx : w = x; exact Or.inl hwx
                      by_cases hwz1 : w = z1; exact Or.inr (Or.inl hwz1)
                      by_cases hwy : w = y; exact Or.inr (Or.inr (Or.inl (hwy ▸ hxy)))
                      by_cases hwm1 : w = m1; exact Or.inr (Or.inr (Or.inr (hwm1 ▸ hm1z1.symm)))
                      by_cases hwz2 : w = z2; exact Or.inr (Or.inr (Or.inl (hwz2 ▸ hxz2)))
                      have hwM4 : w ∈ M4 := hM4_eq ▸ mem_erase.mpr ⟨hwm1, mem_erase.mpr ⟨hwy, hw⟩⟩
                      have hw_diff : w ∈ M4 \ S4 := mem_sdiff.mpr ⟨hwM4, fun h => hwx (mem_singleton.mp (hS4_eq ▸ h))⟩
                      have hwz3 : w = z3 := mem_singleton.mp (hz3_eq ▸ mem_sdiff.mpr ⟨hw_diff, by simp [hwz1, hwz2]⟩)
                      exact Or.inr (Or.inr (Or.inr (hwz3 ▸ hz3_hit12.1)))
          · rw [not_nonempty_iff_eq_empty] at hy_hitS
            have hS_sub : Sreach ⊆ M0 \ insert y (G.neighborFinset y ∩ M0) := fun t ht =>
              mem_sdiff.mpr ⟨(mem_filter.mp ht).1, fun h => by
                rcases mem_insert.mp h with rfl | ht'
                · exact (mem_sdiff.mp hyfar).2 ht
                · exact notMem_empty t (hy_hitS ▸ mem_inter.mpr ⟨(mem_inter.mp ht').1, ht⟩)⟩
            have hS_le1 : Sreach.card ≤ 1 := by
              have h1 := card_le_card hS_sub
              rw [card_sdiff_of_subset (insert_subset hyM inter_subset_right)] at h1; omega
            have hy_nCov : y ∉ Cov0 := fun h => by
              rcases mem_insert.mp h with rfl | h2; exact (mem_erase.mp (mem_sdiff.mp hyM).1).1 rfl
              rcases mem_union.mp h2 with hN | hS; exact (mem_sdiff.mp hyM).2 hN; exact (mem_sdiff.mp hyfar).2 hS
            obtain ⟨x, hxCov, y', hy'C, hy'nCov, hxy'⟩ :=
              exists_edge_leaving_sub_s6 G C Cov0 hCconn hCov0_sub (mem_insert_self _ _) (hM0_sub_C hyM) hy_nCov
            have hy'M : y' ∈ M0 := mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hy'nCov (h ▸ mem_insert_self _ _), hy'C⟩,
              fun h => hy'nCov (mem_insert_of_mem (mem_union_left _ h))⟩
            have hy'_nS : y' ∉ Sreach := fun h => hy'nCov (mem_insert_of_mem (mem_union_right _ h))
            have hxS : x ∈ Sreach := by
              rcases mem_insert.mp hxCov with hrf | h2
              · rcases hrf.symm with rfl; exact absurd ((G.mem_neighborFinset a0 y').mpr hxy') fun h => hy'nCov (mem_insert_of_mem (mem_union_left _ (mem_inter.mpr ⟨h, hy'C⟩)))
              · rcases mem_union.mp h2 with hxN | hxS
                · exact absurd (mem_filter.mpr ⟨hy'M, x, hxN, hxy'⟩) hy'_nS
                · exact hxS
            have hxM := (mem_filter.mp hxS).1; obtain ⟨a, haN, hax⟩ := (mem_filter.mp hxS).2
            have hS_eq : Sreach = {x} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hxS) (by rw [card_singleton]; exact hS_le1)).symm
            have hMy_eq : insert y (G.neighborFinset y ∩ M0) = M0.erase x := eq_of_subset_of_card_le
              (fun t ht => mem_erase.mpr ⟨fun h => (mem_sdiff.mp (hS_sub (hS_eq ▸ mem_singleton_self x))).2 (h ▸ ht),
                (insert_subset hyM inter_subset_right) ht⟩)
              (by rw [card_erase_of_mem hxM]; omega)
            have hy'_ne_y : y' ≠ y := fun h => by
              rcases h.symm with rfl; exact notMem_empty x (hy_hitS ▸ mem_inter.mpr ⟨(G.mem_neighborFinset y x).mpr hxy'.symm, hxS⟩)
            have hy'_in_Ny : y' ∈ G.neighborFinset y ∩ M0 := by
              have h1 : y' ∈ M0.erase x := mem_erase.mpr ⟨fun h => G.irrefl (h ▸ hxy'), hy'M⟩
              rw [← hMy_eq] at h1; rcases mem_insert.mp h1 with h | h; exact absurd h hy'_ne_y; exact h
            have hyy' := (G.mem_neighborFinset y y').mp (mem_inter.mp hy'_in_Ny).1
            by_cases hC12' : C.card = 12
            · have hDc : ({a0, a, x, y', y} : Finset V).card ≤ 5 := by
                have h1 := card_insert_le a0 ({a, x, y', y} : Finset V); have h2 := card_insert_le a ({x, y', y} : Finset V)
                have h3 := card_insert_le x ({y', y} : Finset V); have h4 := card_insert_le y' ({y} : Finset V); simp at h4; omega
              have hDconn : IsConnectedSet G ({a0, a, x, y', y} : Finset V) := by
                have hc2' : IsConnectedSet G {a, a0} := isConnectedSet_insert_of_adj G (isConnectedSet_singleton G a0) (mem_singleton_self a0) (hN0_cov a haN).symm
                have hc3' : IsConnectedSet G {x, a, a0} := isConnectedSet_insert_of_adj G hc2' (mem_insert_self a _) hax.symm
                have hc4' : IsConnectedSet G {y', x, a, a0} := isConnectedSet_insert_of_adj G hc3' (mem_insert_self x _) hxy'.symm
                have hc5' : IsConnectedSet G {y, y', x, a, a0} := isConnectedSet_insert_of_adj G hc4' (mem_insert_self y' _) hyy'
                convert hc5' using 1; ext t; simp only [mem_insert, mem_singleton]
                by_cases h1 : t = a0 <;> by_cases h2 : t = a <;> by_cases h3 : t = x <;> by_cases h4 : t = y' <;> by_cases h5 : t = y <;> simp [h1, h2, h3, h4, h5]
              refine hfinish_D {a0, a, x, y', y}
                (insert_subset ha0C (insert_subset (inter_subset_right haN) (insert_subset (hM0_sub_C hxM)
                  (insert_subset (hM0_sub_C hy'M) (singleton_subset_iff.mpr (hM0_sub_C hyM))))))
                (by simp) hDconn
                (fun v hv => Or.inr ⟨a0, by simp, hN0_cov v hv⟩)
                ⟨M0, subset_refl _, by omega, fun m hm => by
                  by_cases hmx : m = x; exact Or.inl (by simp [hmx])
                  have hm' : m ∈ M0.erase x := mem_erase.mpr ⟨hmx, hm⟩
                  rw [← hMy_eq] at hm'
                  rcases mem_insert.mp hm' with rfl | hm''; exact Or.inl (by simp)
                  exact Or.inr ⟨y, by simp, (G.mem_neighborFinset y m).mp (mem_inter.mp hm'').1⟩⟩
            · have hC11' : C.card = 11 := by omega
              have hM6 : M0.card = 6 := by omega
              have hDc : ({a0, a, x, y'} : Finset V).card ≤ 4 := by
                have h1 := card_insert_le a0 ({a, x, y'} : Finset V); have h2 := card_insert_le a ({x, y'} : Finset V)
                have h3 := card_insert_le x ({y'} : Finset V); simp at h3; omega
              have hDconn : IsConnectedSet G ({a0, a, x, y'} : Finset V) := by
                have hc2' : IsConnectedSet G {a, a0} := isConnectedSet_insert_of_adj G (isConnectedSet_singleton G a0) (mem_singleton_self a0) (hN0_cov a haN).symm
                have hc3' : IsConnectedSet G {x, a, a0} := isConnectedSet_insert_of_adj G hc2' (mem_insert_self a _) hax.symm
                have hc4' : IsConnectedSet G {y', x, a, a0} := isConnectedSet_insert_of_adj G hc3' (mem_insert_self x _) hxy'.symm
                convert hc4' using 1; ext t; simp only [mem_insert, mem_singleton]
                by_cases c1 : t = a0 <;> by_cases c2 : t = a <;> by_cases c3 : t = x <;> by_cases c4 : t = y' <;> simp [c1, c2, c3, c4]
              refine hfinish_D {a0, a, x, y'}
                (insert_subset ha0C (insert_subset (inter_subset_right haN) (insert_subset (hM0_sub_C hxM) (singleton_subset_iff.mpr (hM0_sub_C hy'M)))))
                (by simp) hDconn
                (fun v hv => Or.inr ⟨a0, by simp, hN0_cov v hv⟩)
                ⟨M0, subset_refl _, by omega, fun m hm => by
                  by_cases hmx : m = x; exact Or.inl (by simp [hmx])
                  by_cases hmy' : m = y'; exact Or.inl (by simp [hmy'])
                  by_cases hadj_x : G.Adj x m; exact Or.inr ⟨x, by simp, hadj_x⟩
                  by_cases hadj_y' : G.Adj y' m; exact Or.inr ⟨y', by simp, hadj_y'⟩
                  exfalso
                  have hm_nS : m ∉ Sreach := fun h => hmx (mem_singleton.mp (hS_eq ▸ h))
                  have hm_deg := hfar_degM m (mem_sdiff.mpr ⟨hm, hm_nS⟩)
                  have hsub : G.neighborFinset m ∩ M0 ⊆ ((M0.erase m).erase x).erase y' := fun t ht =>
                    mem_erase.mpr ⟨fun h => hadj_y' (h ▸ ((G.mem_neighborFinset m t).mp (mem_inter.mp ht).1)).symm,
                      mem_erase.mpr ⟨fun h => hadj_x (h ▸ ((G.mem_neighborFinset m t).mp (mem_inter.mp ht).1)).symm,
                        mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset m t).mp (mem_inter.mp ht).1)).symm, (mem_inter.mp ht).2⟩⟩⟩
                  have h1 := card_le_card hsub
                  have hx_ne_m : x ≠ m := Ne.symm hmx; have hy'_ne_m : y' ≠ m := Ne.symm hmy'; have hy'_ne_x : y' ≠ x := fun h => G.irrefl (h ▸ hxy')
                  rw [card_erase_of_mem (mem_erase.mpr ⟨hy'_ne_x, mem_erase.mpr ⟨hy'_ne_m, hy'M⟩⟩),
                    card_erase_of_mem (mem_erase.mpr ⟨hx_ne_m, hxM⟩), card_erase_of_mem hm, hM6] at h1
                  omega⟩
        · push Not at hfar_big
          obtain ⟨y₀, hy₀far⟩ := hfar
          have hy₀M := (mem_sdiff.mp hy₀far).1
          have hy₀_nCov : y₀ ∉ Cov0 := fun h => by
            rcases mem_insert.mp h with rfl | h2; exact (mem_erase.mp (mem_sdiff.mp hy₀M).1).1 rfl
            rcases mem_union.mp h2 with hN | hS; exact (mem_sdiff.mp hy₀M).2 hN; exact (mem_sdiff.mp hy₀far).2 hS
          obtain ⟨x0, hx0Cov, y, hyC, hynCov, hx0y⟩ :=
            exists_edge_leaving_sub_s6 G C Cov0 hCconn hCov0_sub (mem_insert_self _ _) (hM0_sub_C hy₀M) hy₀_nCov
          have hyM : y ∈ M0 := mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hynCov (h ▸ mem_insert_self _ _), hyC⟩,
            fun h => hynCov (mem_insert_of_mem (mem_union_left _ h))⟩
          have hy_nS : y ∉ Sreach := fun h => hynCov (mem_insert_of_mem (mem_union_right _ h))
          have hyfar : y ∈ M0 \ Sreach := mem_sdiff.mpr ⟨hyM, hy_nS⟩
          have hy_degM4 : (G.neighborFinset y ∩ M0).card = 4 := by
            have h1 := hfar_degM y hyfar; have h2 := hfar_big y hyfar
            have h3 : y ∉ G.neighborFinset y ∩ M0 := fun h => G.irrefl ((G.mem_neighborFinset y y).mp (mem_inter.mp h).1)
            rw [card_insert_of_notMem h3] at h2; omega
          have hy_degC4 : (G.neighborFinset y ∩ C).card = 4 := by
            have h0 : G.neighborFinset y ∩ C = G.neighborFinset y ∩ M0 := by
              ext t; simp only [mem_inter, G.mem_neighborFinset]; constructor
              · intro ⟨hyt, htC⟩; refine ⟨hyt, ?_⟩
                rcases hpart_C t htC with hta0 | htN | htM
                · exfalso; exact (mem_sdiff.mp hyM).2 (mem_inter.mpr ⟨(G.mem_neighborFinset a0 y).mpr (hta0 ▸ hyt).symm, hyC⟩)
                · exfalso; exact hfar_noN0 y hyfar t htN hyt.symm
                · exact htM
              · intro ⟨hyt, htM⟩; exact ⟨hyt, hM0_sub_C htM⟩
            rw [h0, hy_degM4]
          let R := G.neighborFinset y ∩ M0
          have hR4 : R.card = 4 := hy_degM4
          have hR_sub : R ⊆ M0.erase y := fun t ht => mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset y t).mp (mem_inter.mp ht).1)).symm, (mem_inter.mp ht).2⟩
          have hx0S : x0 ∈ Sreach := by
            rcases mem_insert.mp hx0Cov with hx0a0 | h2
            · exact absurd ((G.mem_neighborFinset a0 y).mpr (hx0a0 ▸ hx0y)) fun h => hynCov (mem_insert_of_mem (mem_union_left _ (mem_inter.mpr ⟨h, hyC⟩)))
            · rcases mem_union.mp h2 with hxN | hxS
              · exact absurd (mem_filter.mpr ⟨hyM, x0, hxN, hx0y⟩) hy_nS
              · exact hxS
          have hx0_in_R : x0 ∈ R ∩ Sreach := mem_inter.mpr ⟨mem_inter.mpr ⟨(G.mem_neighborFinset y x0).mpr hx0y.symm, (mem_filter.mp hx0S).1⟩, hx0S⟩
          let Rem := (M0.erase y) \ R
          have hRem_card : Rem.card = C.card - 10 := by
            dsimp only [Rem]; rw [card_sdiff_of_subset hR_sub, card_erase_of_mem hyM, hM0_card, hR4]; omega
          let NR := N0.filter (fun a => ∃ x ∈ R ∩ Sreach, G.Adj a x)
          have hNR_sub : NR ⊆ N0 := filter_subset _ _
          have hNR_ne : NR.Nonempty := by
            obtain ⟨a, haN, hax⟩ := (mem_filter.mp hx0S).2
            exact ⟨a, mem_filter.mpr ⟨haN, x0, hx0_in_R, hax⟩⟩
          by_cases hC11' : C.card = 11
          · have hM6 : M0.card = 6 := by omega
            have hRem1 : Rem.card = 1 := by omega
            obtain ⟨m1, hm1_eq⟩ := card_eq_one.mp hRem1
            have hm1_Rem : m1 ∈ Rem := hm1_eq ▸ mem_singleton_self m1
            have hm1M := (mem_erase.mp (mem_sdiff.mp hm1_Rem).1).2
            have hm1_ne_y : m1 ≠ y := (mem_erase.mp (mem_sdiff.mp hm1_Rem).1).1
            have hm1_nR : m1 ∉ R := (mem_sdiff.mp hm1_Rem).2
            have hm1_ny : ¬ G.Adj y m1 := fun h => hm1_nR (mem_inter.mpr ⟨(G.mem_neighborFinset y m1).mpr h, hm1M⟩)
            by_cases hex_cov : ∃ x ∈ R ∩ Sreach, ∃ a ∈ N0, G.Adj a x ∧ (G.Adj x m1 ∨ G.Adj a m1)
            · obtain ⟨x, hxRS, a, haN, hax, hxm1⟩ := hex_cov
              have hxR := (mem_inter.mp hxRS).1; have hxM := (mem_inter.mp hxR).2
              have hyx : G.Adj y x := (G.mem_neighborFinset y x).mp (mem_inter.mp hxR).1
              have hDc : ({a0, a, x, y} : Finset V).card ≤ 4 := by
                have h1 := card_insert_le a0 ({a, x, y} : Finset V); have h2 := card_insert_le a ({x, y} : Finset V)
                have h3 := card_insert_le x ({y} : Finset V); simp at h3; omega
              have hDconn : IsConnectedSet G ({a0, a, x, y} : Finset V) := by
                have hc3' := isConnectedSet_insert_of_adj G
                  (isConnectedSet_insert_of_adj G (isConnectedSet_singleton G a0) (mem_singleton_self a0) (hN0_cov a haN).symm)
                  (mem_insert_self a _) hax.symm
                have hc4' := isConnectedSet_insert_of_adj G hc3' (mem_insert_self x _) hyx
                convert hc4' using 1; ext t; simp only [mem_insert, mem_singleton]; by_cases c1 : t = a0 <;> by_cases c2 : t = a <;> by_cases c3 : t = x <;> by_cases c4 : t = y <;> simp [c1, c2, c3, c4]
              refine hfinish_D {a0, a, x, y}
                (insert_subset ha0C (insert_subset (inter_subset_right haN) (insert_subset (hM0_sub_C hxM) (singleton_subset_iff.mpr (hM0_sub_C hyM)))))
                (by simp) hDconn
                (fun v hv => Or.inr ⟨a0, by simp, hN0_cov v hv⟩)
                ⟨M0, subset_refl _, by omega, fun m hm => by
                  by_cases hmy : m = y; exact Or.inl (by simp [hmy])
                  by_cases hmR : m ∈ R; exact Or.inr ⟨y, by simp, (G.mem_neighborFinset y m).mp (mem_inter.mp hmR).1⟩
                  have hm_eq : m = m1 := mem_singleton.mp (hm1_eq ▸ mem_sdiff.mpr ⟨mem_erase.mpr ⟨hmy, hm⟩, hmR⟩)
                  rw [hm_eq]; rcases hxm1 with h | h; exact Or.inr ⟨x, by simp, h⟩; exact Or.inr ⟨a, by simp, h⟩⟩
            · push Not at hex_cov
              have hm1_no_RS : ∀ x ∈ R ∩ Sreach, ¬ G.Adj x m1 := fun x hxRS hxm => by
                obtain ⟨a, haN, hax⟩ := (mem_filter.mp (mem_inter.mp hxRS).2).2
                exact (hex_cov x hxRS a haN hax).1 hxm
              have hm1_no_NR : ∀ a ∈ NR, ¬ G.Adj a m1 := fun a haNR ham => by
                obtain ⟨x, hxRS, hax⟩ := (mem_filter.mp haNR).2
                exact (hex_cov x hxRS a (mem_filter.mp haNR).1 hax).2 ham
              let RS := R ∩ Sreach; let RnS := R \ Sreach
              have hRS_ge1 : 1 ≤ RS.card := card_pos.mpr ⟨x0, hx0_in_R⟩
              have hRnS_add : RS.card + RnS.card = 4 := by
                have := card_sdiff_add_card_inter R Sreach; rw [add_comm] at this; dsimp only [RS, RnS]; rw [← hR4]; exact this
              have hm1_split : (G.neighborFinset m1 ∩ RnS).card + (G.neighborFinset m1 ∩ (N0 \ NR)).card ≥ 4 := by
                have hsub : G.neighborFinset m1 ∩ C ⊆ (G.neighborFinset m1 ∩ RnS) ∪ (G.neighborFinset m1 ∩ (N0 \ NR)) := fun t ht => by
                  have htC := (mem_inter.mp ht).2; have hmt := (G.mem_neighborFinset m1 t).mp (mem_inter.mp ht).1
                  rcases hpart_C t htC with hta0 | htN | htM
                  · exfalso; exact (mem_sdiff.mp hm1M).2 (mem_inter.mpr ⟨(G.mem_neighborFinset a0 m1).mpr (hta0 ▸ hmt).symm, hm1M |> hM0_sub_C⟩)
                  · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, mem_sdiff.mpr ⟨htN, fun h => hm1_no_NR t h hmt.symm⟩⟩)
                  · by_cases hty : t = y; subst hty; exact absurd hmt.symm hm1_ny
                    have htR : t ∈ R := by
                      by_contra hntR
                      have ht_eq : t = m1 := mem_singleton.mp (hm1_eq ▸ mem_sdiff.mpr ⟨mem_erase.mpr ⟨hty, htM⟩, hntR⟩)
                      exact G.irrefl (ht_eq ▸ hmt)
                    exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, mem_sdiff.mpr ⟨htR, fun htS => hm1_no_RS t (mem_inter.mpr ⟨htR, htS⟩) hmt.symm⟩⟩)
                have h1 := (card_le_card hsub).trans (card_union_le _ _); have := hdeg4 m1 (hM0_sub_C hm1M); omega
              have hRnS_ge1 : 1 ≤ RnS.card := by
                have h1 : (G.neighborFinset m1 ∩ RnS).card ≤ RnS.card := card_le_card inter_subset_right
                have h2 : (G.neighborFinset m1 ∩ (N0 \ NR)).card ≤ (N0 \ NR).card := card_le_card inter_subset_right
                have h3 : (N0 \ NR).card ≤ 3 := by
                  rw [card_sdiff_of_subset hNR_sub, hN4]; have := card_pos.mpr hNR_ne; omega
                omega
              have hm1_S : (G.neighborFinset m1 ∩ (N0 \ NR)).Nonempty := by
                rw [← card_pos]; have : (G.neighborFinset m1 ∩ RnS).card ≤ RnS.card := card_le_card inter_subset_right; omega
              obtain ⟨a1, ha1_int⟩ := hm1_S
              have ha1_diff := (mem_inter.mp ha1_int).2
              have ha1N := (mem_sdiff.mp ha1_diff).1; have ha1_nNR := (mem_sdiff.mp ha1_diff).2
              have ha1m1 := ((G.mem_neighborFinset m1 a1).mp (mem_inter.mp ha1_int).1).symm
              have haxz_finish : ∀ a ∈ N0, ∀ x ∈ R, G.Adj a x → ∀ z ∈ R, G.Adj x z → G.Adj z m1 →
                  (∀ t ∈ R, t = x ∨ t = z ∨ G.Adj a t ∨ G.Adj x t ∨ G.Adj z t) →
                  ∃ D' ⊆ C, a0 ∈ D' ∧ D'.card ≤ C.card - 7 ∧ IsConnectedSet G D' ∧
                    ∀ v ∈ C, v ∈ D' ∨ ∃ d ∈ D', G.Adj d v := by
                intro a haN x hxR hax z hzR hxz hzm1 hcovR
                have hxM := (mem_inter.mp hxR).2; have hzM := (mem_inter.mp hzR).2
                have hzy : G.Adj z y := ((G.mem_neighborFinset y z).mp (mem_inter.mp hzR).1).symm
                have hDc : ({a0, a, x, z} : Finset V).card ≤ 4 := by
                  have h1 := card_insert_le a0 ({a, x, z} : Finset V); have h2 := card_insert_le a ({x, z} : Finset V)
                  have h3 := card_insert_le x ({z} : Finset V); simp at h3; omega
                have hDconn : IsConnectedSet G ({a0, a, x, z} : Finset V) := by
                  have hc3' := isConnectedSet_insert_of_adj G
                    (isConnectedSet_insert_of_adj G (isConnectedSet_singleton G a0) (mem_singleton_self a0) (hN0_cov a haN).symm)
                    (mem_insert_self a _) hax.symm
                  have hc4' := isConnectedSet_insert_of_adj G hc3' (mem_insert_self x _) hxz.symm
                  convert hc4' using 1; ext t; simp only [mem_insert, mem_singleton]; by_cases c1 : t = a0 <;> by_cases c2 : t = a <;> by_cases c3 : t = x <;> by_cases c4 : t = z <;> simp [c1, c2, c3, c4]
                refine hfinish_D {a0, a, x, z}
                  (insert_subset ha0C (insert_subset (inter_subset_right haN) (insert_subset (hM0_sub_C hxM) (singleton_subset_iff.mpr (hM0_sub_C hzM)))))
                  (by simp) hDconn
                  (fun v hv => Or.inr ⟨a0, by simp, hN0_cov v hv⟩)
                  ⟨M0, subset_refl _, by omega, fun m hm => by
                    by_cases hmy : m = y; exact Or.inr ⟨z, by simp, hmy ▸ hzy⟩
                    by_cases hm_eq : m = m1; exact Or.inr ⟨z, by simp, hm_eq ▸ hzm1⟩
                    have hmR : m ∈ R := by
                      by_contra hnt; exact hm_eq (mem_singleton.mp (hm1_eq ▸ mem_sdiff.mpr ⟨mem_erase.mpr ⟨hmy, hm⟩, hnt⟩))
                    rcases hcovR m hmR with rfl | rfl | ha_m | hx_m | hz_m
                    · exact Or.inl (by simp)
                    · exact Or.inl (by simp)
                    · exact Or.inr ⟨a, by simp, ha_m⟩
                    · exact Or.inr ⟨x, by simp, hx_m⟩
                    · exact Or.inr ⟨z, by simp, hz_m⟩⟩
              have ha1mz_finish : ∀ z ∈ RnS, G.Adj m1 z →
                  (∀ t ∈ R, t = z ∨ G.Adj m1 t ∨ G.Adj z t) →
                  ∃ D' ⊆ C, a0 ∈ D' ∧ D'.card ≤ C.card - 7 ∧ IsConnectedSet G D' ∧
                    ∀ v ∈ C, v ∈ D' ∨ ∃ d ∈ D', G.Adj d v := by
                intro z hzRnS hm1z hcovR
                have hzR := (mem_sdiff.mp hzRnS).1; have hzM := (mem_inter.mp hzR).2
                have hzy : G.Adj z y := ((G.mem_neighborFinset y z).mp (mem_inter.mp hzR).1).symm
                have hDc : ({a0, a1, m1, z} : Finset V).card ≤ 4 := by
                  have h1 := card_insert_le a0 ({a1, m1, z} : Finset V); have h2 := card_insert_le a1 ({m1, z} : Finset V)
                  have h3 := card_insert_le m1 ({z} : Finset V); simp at h3; omega
                have hDconn : IsConnectedSet G ({a0, a1, m1, z} : Finset V) := by
                  have hc3' := isConnectedSet_insert_of_adj G
                    (isConnectedSet_insert_of_adj G (isConnectedSet_singleton G a0) (mem_singleton_self a0) (hN0_cov a1 ha1N).symm)
                    (mem_insert_self a1 _) ha1m1.symm
                  have hc4' := isConnectedSet_insert_of_adj G hc3' (mem_insert_self m1 _) hm1z.symm
                  convert hc4' using 1; ext t; simp only [mem_insert, mem_singleton]; by_cases c1 : t = a0 <;> by_cases c2 : t = a1 <;> by_cases c3 : t = m1 <;> by_cases c4 : t = z <;> simp [c1, c2, c3, c4]
                refine hfinish_D {a0, a1, m1, z}
                  (insert_subset ha0C (insert_subset (inter_subset_right ha1N) (insert_subset (hM0_sub_C hm1M) (singleton_subset_iff.mpr (hM0_sub_C hzM)))))
                  (by simp) hDconn
                  (fun v hv => Or.inr ⟨a0, by simp, hN0_cov v hv⟩)
                  ⟨M0, subset_refl _, by omega, fun m hm => by
                    by_cases hmy : m = y; exact Or.inr ⟨z, by simp, hmy ▸ hzy⟩
                    by_cases hmm : m = m1; exact Or.inl (by simp [hmm])
                    have hmR : m ∈ R := by
                      by_contra hnt; exact hmm (mem_singleton.mp (hm1_eq ▸ mem_sdiff.mpr ⟨mem_erase.mpr ⟨hmy, hm⟩, hnt⟩))
                    rcases hcovR m hmR with rfl | hm1_t | hz_t
                    · exact Or.inl (by simp)
                    · exact Or.inr ⟨m1, by simp, hm1_t⟩
                    · exact Or.inr ⟨z, by simp, hz_t⟩⟩
              have hRnS_cases : RnS.card = 1 ∨ RnS.card = 2 ∨ RnS.card = 3 := by omega
              rcases hRnS_cases with hR1 | hR2 | hR3
              · obtain ⟨z, hz_eq⟩ := card_eq_one.mp hR1
                have hz_RnS : z ∈ RnS := hz_eq ▸ mem_singleton_self z
                have hzR := (mem_sdiff.mp hz_RnS).1; have hzM := (mem_inter.mp hzR).2
                have hzm1 : G.Adj z m1 := by
                  have h1 : (G.neighborFinset m1 ∩ (N0 \ NR)).card ≤ 3 := (card_le_card inter_subset_right).trans
                    (by rw [card_sdiff_of_subset hNR_sub, hN4]; have := card_pos.mpr hNR_ne; omega)
                  obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset m1 ∩ RnS).card)
                  exact (mem_singleton.mp (hz_eq ▸ (mem_inter.mp hw).2)) ▸ ((G.mem_neighborFinset m1 w).mp (mem_inter.mp hw).1).symm
                have hm1_deg4 : (G.neighborFinset m1 ∩ C).card = 4 := by
                  have hle1 : (G.neighborFinset m1 ∩ RnS).card ≤ 1 := (card_le_card inter_subset_right).trans (by rw [hR1])
                  have hle3 : (G.neighborFinset m1 ∩ (N0 \ NR)).card ≤ 3 := (card_le_card inter_subset_right).trans
                    (by rw [card_sdiff_of_subset hNR_sub, hN4]; have := card_pos.mpr hNR_ne; omega)
                  have hsub : G.neighborFinset m1 ∩ C ⊆ (G.neighborFinset m1 ∩ RnS) ∪ (G.neighborFinset m1 ∩ (N0 \ NR)) := fun t ht => by
                    have htC := (mem_inter.mp ht).2; have hmt := (G.mem_neighborFinset m1 t).mp (mem_inter.mp ht).1
                    rcases hpart_C t htC with hta0 | htN | htM
                    · exfalso; exact (mem_sdiff.mp hm1M).2 (mem_inter.mpr ⟨(G.mem_neighborFinset a0 m1).mpr (hta0 ▸ hmt).symm, hM0_sub_C hm1M⟩)
                    · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, mem_sdiff.mpr ⟨htN, fun h => hm1_no_NR t h hmt.symm⟩⟩)
                    · by_cases hty : t = y; subst hty; exact absurd hmt.symm hm1_ny
                      have htR : t ∈ R := by by_contra hnt; have hmem : t ∈ Rem := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hty, htM⟩, hnt⟩; rw [hm1_eq] at hmem; exact G.irrefl (mem_singleton.mp hmem ▸ hmt)
                      exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, mem_sdiff.mpr ⟨htR, fun htS => hm1_no_RS t (mem_inter.mpr ⟨htR, htS⟩) hmt.symm⟩⟩)
                  have hle4 := (card_le_card hsub).trans (card_union_le _ _); have := hdeg4 m1 (hM0_sub_C hm1M); omega
                have hNR1 : NR.card = 1 := by
                  have hle1 : (G.neighborFinset m1 ∩ RnS).card ≤ 1 := (card_le_card inter_subset_right).trans (by rw [hR1])
                  have hge3 : 3 ≤ (N0 \ NR).card := (by omega : 3 ≤ (G.neighborFinset m1 ∩ (N0 \ NR)).card).trans (card_le_card inter_subset_right)
                  rw [card_sdiff_of_subset hNR_sub, hN4] at hge3; have := card_pos.mpr hNR_ne; omega
                have hex_x5 : ∃ x ∈ RS, 5 ≤ (G.neighborFinset x ∩ C).card := by
                  by_contra hno; push Not at hno
                  have hRS_sub4 : RS ⊆ C.filter (fun v => (G.neighborFinset v ∩ C).card = 4) := fun x hx =>
                    mem_filter.mpr ⟨hM0_sub_C (mem_inter.mp (mem_inter.mp hx).1).2,
                      by have := hdeg4 x (hM0_sub_C (mem_inter.mp (mem_inter.mp hx).1).2); have := hno x hx; omega⟩
                  have h3_set : ({a0, y, m1} : Finset V) ⊆ C.filter (fun v => (G.neighborFinset v ∩ C).card = 4) :=
                    insert_subset (mem_filter.mpr ⟨ha0C, hdeg_a0⟩)
                      (insert_subset (mem_filter.mpr ⟨hM0_sub_C hyM, hy_degC4⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hM0_sub_C hm1M, hm1_deg4⟩)))
                  have hdj : Disjoint ({a0, y, m1} : Finset V) RS := Finset.disjoint_left.mpr fun t h1 h2 => by
                    have htR := (mem_inter.mp h2).1; have htM := (mem_inter.mp htR).2
                    rcases mem_insert.mp h1 with rfl | h1'; exact (mem_erase.mp (mem_sdiff.mp htM).1).1 rfl
                    rcases mem_insert.mp h1' with rfl | h1''; exact (mem_erase.mp (hR_sub htR)).1 rfl
                    rw [mem_singleton.mp h1''] at htR; exact hm1_nR htR
                  have h3c : ({a0, y, m1} : Finset V).card = 3 := by
                    rw [card_insert_of_notMem (by simp [(mem_erase.mp (mem_sdiff.mp hyM).1).1.symm,
                        (mem_erase.mp (mem_sdiff.mp hm1M).1).1.symm]), card_pair hm1_ne_y.symm]
                  have hc := card_le_card (union_subset h3_set hRS_sub4)
                  rw [card_union_of_disjoint hdj, h3c] at hc; omega
                obtain ⟨x, hxRS, hx5⟩ := hex_x5
                have hxR := (mem_inter.mp hxRS).1; have hxS := (mem_inter.mp hxRS).2
                obtain ⟨a, haN, hax⟩ := (mem_filter.mp hxS).2
                have hxNR : a ∈ NR := mem_filter.mpr ⟨haN, x, hxRS, hax⟩
                have hNR_eq : NR = {a} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hxNR) (by rw [card_singleton, hNR1])).symm
                have hx_sub : G.neighborFinset x ∩ C ⊆ insert a (insert y (insert z (RS.erase x))) := fun t ht => by
                  have htC := (mem_inter.mp ht).2; have hxt := (G.mem_neighborFinset x t).mp (mem_inter.mp ht).1
                  rcases hpart_C t htC with hta0 | htN | htM
                  · exfalso; exact (mem_sdiff.mp (mem_inter.mp hxR).2).2 (mem_inter.mpr ⟨(G.mem_neighborFinset a0 x).mpr (hta0 ▸ hxt).symm, hM0_sub_C (mem_inter.mp hxR).2⟩)
                  · have htNR : t ∈ NR := mem_filter.mpr ⟨htN, x, hxRS, hxt.symm⟩
                    have hta := mem_singleton.mp (hNR_eq ▸ htNR); rw [hta]; exact mem_insert_self _ _
                  · by_cases hty : t = y; subst hty; exact mem_insert_of_mem (mem_insert_self _ _)
                    have htR : t ∈ R := by
                      by_contra hnt
                      have hmem : t ∈ Rem := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hty, htM⟩, hnt⟩; rw [hm1_eq] at hmem; exact hm1_no_RS x hxRS (mem_singleton.mp hmem ▸ hxt)
                    by_cases htz : t = z; subst htz; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
                    have htRS : t ∈ RS := mem_inter.mpr ⟨htR, by by_contra hnt; exact htz (mem_singleton.mp (hz_eq ▸ mem_sdiff.mpr ⟨htR, hnt⟩))⟩
                    exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨(G.ne_of_adj hxt).symm, htRS⟩)))
                have hall5 : (insert a (insert y (insert z (RS.erase x)))).card ≤ 5 := by
                  have h1 := card_insert_le a (insert y (insert z (RS.erase x))); have h2 := card_insert_le y (insert z (RS.erase x))
                  have h3 := card_insert_le z (RS.erase x); rw [card_erase_of_mem hxRS] at h3; omega
                have hx_eq : G.neighborFinset x ∩ C = insert a (insert y (insert z (RS.erase x))) :=
                  eq_of_subset_of_card_le hx_sub (by omega)
                have hxz : G.Adj x z := (G.mem_neighborFinset x z).mp (mem_inter.mp (hx_eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))).1
                exact haxz_finish a haN x hxR hax z hzR hxz hzm1 fun t htR => by
                  by_cases htx : t = x; exact Or.inl htx
                  by_cases htz : t = z; exact Or.inr (Or.inl htz)
                  have htRS : t ∈ RS.erase x := mem_erase.mpr ⟨htx, mem_inter.mpr ⟨htR, by by_contra hnt; exact htz (mem_singleton.mp (hz_eq ▸ mem_sdiff.mpr ⟨htR, hnt⟩))⟩⟩
                  exact Or.inr (Or.inr (Or.inr (Or.inl ((G.mem_neighborFinset x t).mp (mem_inter.mp (hx_eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem htRS)))).1))))
              · obtain ⟨z1, hz1, z2, hz2, hz12⟩ := one_lt_card.mp (by omega : 1 < RnS.card)
                have hRnS_eq : RnS = {z1, z2} := (eq_of_subset_of_card_le (insert_subset hz1 (singleton_subset_iff.mpr hz2))
                  (by rw [card_pair hz12, hR2])).symm
                obtain ⟨z, hz, hzm1⟩ : ∃ z ∈ RnS, G.Adj z m1 := by
                  have h1 : (G.neighborFinset m1 ∩ (N0 \ NR)).card ≤ 3 := (card_le_card inter_subset_right).trans
                    (by rw [card_sdiff_of_subset hNR_sub, hN4]; have := card_pos.mpr hNR_ne; omega)
                  obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset m1 ∩ RnS).card)
                  exact ⟨w, (mem_inter.mp hw).2, ((G.mem_neighborFinset m1 w).mp (mem_inter.mp hw).1).symm⟩
                let z' := if z = z1 then z2 else z1
                have hz'_mem : z' ∈ RnS := by dsimp [z']; split_ifs; exact hz2; exact hz1
                have hzz' : z ≠ z' := by dsimp [z']; split_ifs with h; exact h ▸ hz12; exact fun h' => h (h' ▸ rfl)
                have hRnS_eq' : RnS = {z, z'} := (eq_of_subset_of_card_le (insert_subset hz (singleton_subset_iff.mpr hz'_mem))
                  (by rw [card_pair hzz', hR2])).symm
                have hzR := (mem_sdiff.mp hz).1
                obtain ⟨x1, hx1, x2, hx2, hx12⟩ := one_lt_card.mp (by omega : 1 < RS.card)
                have hRS2 : RS.card = 2 := by omega
                have hRS_eq : RS = {x1, x2} := (eq_of_subset_of_card_le (insert_subset hx1 (singleton_subset_iff.mpr hx2))
                  (by rw [card_pair hx12, hRS2])).symm
                by_cases hzz'_adj : G.Adj z z'
                · have hex_xz : ∃ x ∈ RS, G.Adj x z := by
                    by_contra hno; push Not at hno
                    have hsub' : G.neighborFinset z ∩ C ⊆ {y, m1, z'} := fun t ht => by
                      have htC := (mem_inter.mp ht).2; have hzt := (G.mem_neighborFinset z t).mp (mem_inter.mp ht).1
                      rcases hpart_C t htC with hta0 | htN | htM
                      · exfalso; exact (mem_sdiff.mp (mem_inter.mp hzR).2).2 (mem_inter.mpr ⟨(G.mem_neighborFinset a0 z).mpr (hta0 ▸ hzt).symm, hM0_sub_C (mem_inter.mp hzR).2⟩)
                      · exfalso; exact (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_inter.mp hzR).2, t, htN, hzt.symm⟩)
                      · by_cases hty : t = y; subst hty; simp
                        by_cases htm : t = m1; subst htm; simp
                        have htR : t ∈ R := by by_contra hnt; exact htm (mem_singleton.mp (hm1_eq ▸ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hty, htM⟩, hnt⟩ : t ∈ Rem)))
                        by_cases htS : t ∈ Sreach; exact absurd hzt.symm (hno t (mem_inter.mpr ⟨htR, htS⟩))
                        have htRnS : t ∈ RnS := mem_sdiff.mpr ⟨htR, htS⟩
                        rw [hRnS_eq'] at htRnS; rcases mem_insert.mp htRnS with rfl | h'
                        · exact absurd hzt G.irrefl
                        · rw [mem_singleton.mp h']; simp
                    have hc3 := (card_le_card hsub').trans ((card_insert_le y ({m1, z'} : Finset V)).trans (Nat.succ_le_succ ((card_insert_le m1 ({z'} : Finset V)).trans (by rw [card_singleton]))))
                    have := hdeg4 z (hM0_sub_C (mem_inter.mp hzR).2); omega
                  obtain ⟨x, hxRS, hxz⟩ := hex_xz
                  obtain ⟨a, haN, hax⟩ := (mem_filter.mp (mem_inter.mp hxRS).2).2
                  let x' := if x = x1 then x2 else x1
                  have hx'_RS : x' ∈ RS := by dsimp [x']; split_ifs; exact hx2; exact hx1
                  have hxx' : x ≠ x' := by dsimp [x']; split_ifs with h; exact h ▸ hx12; exact fun h' => h (h' ▸ rfl)
                  have hRS2' : RS.card = 2 := by omega
                  have hRS_eq' : RS = {x, x'} := (eq_of_subset_of_card_le (insert_subset hxRS (singleton_subset_iff.mpr hx'_RS))
                    (by rw [card_pair hxx', hRS2'])).symm
                  have hx'_hit : G.Adj a x' ∨ G.Adj x x' ∨ G.Adj z x' := by
                    by_contra hno; push Not at hno
                    have hx'R := (mem_inter.mp hx'_RS).1; have hx'M := (mem_inter.mp hx'R).2
                    have hsub : G.neighborFinset x' ∩ C ⊆ {y, z'} ∪ (NR.erase a) := fun t ht => by
                      have htC := (mem_inter.mp ht).2; have hx't := (G.mem_neighborFinset x' t).mp (mem_inter.mp ht).1
                      rcases hpart_C t htC with hta0 | htN | htM
                      · exfalso; exact (mem_sdiff.mp hx'M).2 (mem_inter.mpr ⟨(G.mem_neighborFinset a0 x').mpr (hta0 ▸ hx't).symm, hM0_sub_C hx'M⟩)
                      · exact mem_union_right _ (mem_erase.mpr ⟨fun h => hno.1 (h ▸ hx't.symm), mem_filter.mpr ⟨htN, x', hx'_RS, hx't.symm⟩⟩)
                      · by_cases hty : t = y; subst hty; simp
                        by_cases htm : t = m1; subst htm; exact absurd hx't (hm1_no_RS x' hx'_RS)
                        have htR : t ∈ R := by by_contra hnt; exact htm (mem_singleton.mp (hm1_eq ▸ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hty, htM⟩, hnt⟩ : t ∈ Rem)))
                        by_cases htS : t ∈ Sreach
                        · have htRS : t ∈ ({x, x'} : Finset V) := hRS_eq' ▸ mem_inter.mpr ⟨htR, htS⟩
                          rcases mem_insert.mp htRS with rfl | h'; exact absurd hx't.symm hno.2.1; rw [mem_singleton.mp h'] at hx't; exact absurd hx't G.irrefl
                        · have htRnS : t ∈ ({z, z'} : Finset V) := hRnS_eq' ▸ mem_sdiff.mpr ⟨htR, htS⟩
                          rcases mem_insert.mp htRnS with rfl | h'; exact absurd hx't.symm hno.2.2; rw [mem_singleton.mp h']; simp
                    have haNR : a ∈ NR := mem_filter.mpr ⟨haN, x, hxRS, hax⟩
                    have hNR_le2 : NR.card ≤ 2 := by
                      have hge2 : 2 ≤ (N0 \ NR).card := (by
                        have hle2 : (G.neighborFinset m1 ∩ RnS).card ≤ 2 := (card_le_card inter_subset_right).trans (by rw [hR2])
                        omega : 2 ≤ (G.neighborFinset m1 ∩ (N0 \ NR)).card).trans (card_le_card inter_subset_right)
                      rw [card_sdiff_of_subset hNR_sub, hN4] at hge2; omega
                    have hyz' : y ≠ z' := (mem_erase.mp (hR_sub (mem_sdiff.mp hz'_mem).1)).1.symm
                    have hc3 := (card_le_card hsub).trans ((card_union_le _ _).trans (by
                      rw [card_pair hyz', card_erase_of_mem haNR]))
                    have := hdeg4 x' (hM0_sub_C hx'M); omega
                  exact haxz_finish a haN x (mem_inter.mp hxRS).1 hax z hzR hxz hzm1 fun t htR => by
                    by_cases htS : t ∈ Sreach
                    · have htRS : t ∈ ({x, x'} : Finset V) := hRS_eq' ▸ mem_inter.mpr ⟨htR, htS⟩
                      rcases mem_insert.mp htRS with rfl | h'; exact Or.inl rfl
                      rw [mem_singleton.mp h']; rcases hx'_hit with h | h | h
                      · exact Or.inr (Or.inr (Or.inl h))
                      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
                      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
                    · have htRnS : t ∈ ({z, z'} : Finset V) := hRnS_eq' ▸ mem_sdiff.mpr ⟨htR, htS⟩
                      rcases mem_insert.mp htRnS with rfl | h'; exact Or.inr (Or.inl rfl)
                      rw [mem_singleton.mp h']; exact Or.inr (Or.inr (Or.inr (Or.inr hzz'_adj)))
                · have hz'R := (mem_sdiff.mp hz'_mem).1; have hz'M := (mem_inter.mp hz'R).2
                  have hz'_all : ∀ t ∈ ({y, m1, x1, x2} : Finset V), G.Adj z' t := fun t ht => by
                    by_contra hnt
                    have hsub : G.neighborFinset z' ∩ C ⊆ ({y, m1, x1, x2} : Finset V).erase t := fun w hw => by
                      have hwC := (mem_inter.mp hw).2; have hzw := (G.mem_neighborFinset z' w).mp (mem_inter.mp hw).1
                      rcases hpart_C w hwC with hwa0 | hwN | hwM
                      · exfalso; exact (mem_sdiff.mp hz'M).2 (mem_inter.mpr ⟨(G.mem_neighborFinset a0 z').mpr (hwa0 ▸ hzw).symm, hM0_sub_C hz'M⟩)
                      · exfalso; exact (mem_sdiff.mp hz'_mem).2 (mem_filter.mpr ⟨hz'M, w, hwN, hzw.symm⟩)
                      · refine mem_erase.mpr ⟨fun h => hnt (h ▸ hzw), ?_⟩
                        by_cases hwy : w = y; subst hwy; simp
                        by_cases hwm : w = m1; subst hwm; simp
                        have hwR : w ∈ R := by by_contra hnw; exact hwm (mem_singleton.mp (hm1_eq ▸ mem_sdiff.mpr ⟨mem_erase.mpr ⟨hwy, hwM⟩, hnw⟩))
                        by_cases hwS : w ∈ Sreach
                        · have hwRS : w ∈ ({x1, x2} : Finset V) := hRS_eq ▸ mem_inter.mpr ⟨hwR, hwS⟩
                          rcases mem_insert.mp hwRS with rfl | h'; simp; rw [mem_singleton.mp h']; simp
                        · have hwRnS : w ∈ ({z, z'} : Finset V) := hRnS_eq' ▸ mem_sdiff.mpr ⟨hwR, hwS⟩
                          rcases mem_insert.mp hwRnS with rfl | h'; exact absurd hzw.symm hzz'_adj; rw [mem_singleton.mp h'] at hzw; exact absurd hzw G.irrefl
                    have h1 := card_le_card hsub
                    have hle4 : ({y, m1, x1, x2} : Finset V).card ≤ 4 := by
                      have h1' := card_insert_le y ({m1, x1, x2} : Finset V); have h2' := card_insert_le m1 ({x1, x2} : Finset V)
                      have h3' := card_insert_le x1 ({x2} : Finset V); simp at h3'; omega
                    rw [card_erase_of_mem ht] at h1; have := hdeg4 z' (hM0_sub_C hz'M); omega
                  exact ha1mz_finish z' hz'_mem (hz'_all m1 (by simp)).symm fun t htR => by
                    by_cases htS : t ∈ Sreach
                    · have htRS : t ∈ ({x1, x2} : Finset V) := hRS_eq ▸ mem_inter.mpr ⟨htR, htS⟩
                      rcases mem_insert.mp htRS with htx1 | h'; exact htx1 ▸ Or.inr (Or.inr (hz'_all x1 (by simp)))
                      rw [mem_singleton.mp h']; exact Or.inr (Or.inr (hz'_all x2 (by simp)))
                    · have htRnS : t ∈ ({z, z'} : Finset V) := hRnS_eq' ▸ mem_sdiff.mpr ⟨htR, htS⟩
                      rcases mem_insert.mp htRnS with rfl | h'; exact Or.inr (Or.inl hzm1.symm)
                      rw [mem_singleton.mp h']; exact Or.inl rfl
              · have hRS1 : RS.card = 1 := by omega
                have hRS_eq : RS = {x0} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hx0_in_R) (by rw [card_singleton, hRS1])).symm
                have hx0R := (mem_inter.mp hx0_in_R).1; have hx0M := (mem_inter.mp hx0R).2
                obtain ⟨a, haN, hax0⟩ := (mem_filter.mp hx0S).2
                have hx0_n_m1 := hm1_no_RS x0 hx0_in_R
                have hx0_sub : G.neighborFinset x0 ∩ C ⊆ insert y (NR ∪ (G.neighborFinset x0 ∩ RnS)) := fun t ht => by
                  have htC := (mem_inter.mp ht).2; have hxt := (G.mem_neighborFinset x0 t).mp (mem_inter.mp ht).1
                  rcases hpart_C t htC with hta0 | htN | htM
                  · exfalso; exact (mem_sdiff.mp hx0M).2 (mem_inter.mpr ⟨(G.mem_neighborFinset a0 x0).mpr (hta0 ▸ hxt).symm, hM0_sub_C hx0M⟩)
                  · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨htN, x0, hx0_in_R, hxt.symm⟩))
                  · by_cases hty : t = y; subst hty; exact mem_insert_self _ _
                    have htR : t ∈ R := by
                      by_contra hnt; have hmem : t ∈ Rem := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hty, htM⟩, hnt⟩; rw [hm1_eq] at hmem; exact hx0_n_m1 (mem_singleton.mp hmem ▸ hxt)
                    by_cases htS : t ∈ Sreach
                    · have htRS : t ∈ RS := mem_inter.mpr ⟨htR, htS⟩; rw [hRS_eq] at htRS; have htx0 : t = x0 := mem_singleton.mp htRS
                      exact absurd (htx0 ▸ hxt) G.irrefl
                    · exact mem_insert_of_mem (mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, mem_sdiff.mpr ⟨htR, htS⟩⟩))
                have hx0_deg_ge4 := hdeg4 x0 (hM0_sub_C hx0M)
                have hx0_cnt : 4 ≤ 1 + NR.card + (G.neighborFinset x0 ∩ RnS).card := by
                  have h1 := hx0_deg_ge4.trans (card_le_card hx0_sub)
                  have h2 := card_insert_le y (NR ∪ (G.neighborFinset x0 ∩ RnS))
                  have h3 := card_union_le NR (G.neighborFinset x0 ∩ RnS); omega
                have hNR_le3 : NR.card ≤ 3 := by
                  by_contra h4
                  have hNR_eq : NR = N0 := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
                  exact hm1_no_NR a1 (hNR_eq ▸ ha1N) ha1m1
                have hz_cov : ∀ z ∈ RnS, G.Adj x0 z → G.Adj z m1 →
                    (∀ t ∈ RnS, t = z ∨ G.Adj x0 t ∨ G.Adj z t) := fun z hzRnS hx0z hzm1' t htRnS => by
                  by_cases htz : t = z; exact Or.inl htz
                  by_cases hx0t : G.Adj x0 t; exact Or.inr (Or.inl hx0t)
                  by_cases hzt : G.Adj z t; exact Or.inr (Or.inr hzt)
                  exfalso
                  have htR := (mem_sdiff.mp htRnS).1; have htM := (mem_inter.mp htR).2
                  have hsub : G.neighborFinset t ∩ C ⊆ insert y (insert m1 ((RnS.erase t).erase z)) := fun w hw => by
                    have hwC := (mem_inter.mp hw).2; have htw := (G.mem_neighborFinset t w).mp (mem_inter.mp hw).1
                    rcases hpart_C w hwC with hwa0 | hwN | hwM
                    · exfalso; exact (mem_sdiff.mp htM).2 (mem_inter.mpr ⟨(G.mem_neighborFinset a0 t).mpr (hwa0 ▸ htw).symm, hM0_sub_C htM⟩)
                    · exfalso; exact (mem_sdiff.mp htRnS).2 (mem_filter.mpr ⟨htM, w, hwN, htw.symm⟩)
                    · by_cases hwy : w = y; subst hwy; exact mem_insert_self _ _
                      by_cases hwm : w = m1; subst hwm; exact mem_insert_of_mem (mem_insert_self _ _)
                      have hwR : w ∈ R := by by_contra hnw; exact hwm (mem_singleton.mp (hm1_eq ▸ mem_sdiff.mpr ⟨mem_erase.mpr ⟨hwy, hwM⟩, hnw⟩))
                      by_cases hwS : w ∈ Sreach
                      · have hwx0 : w = x0 := mem_singleton.mp (hRS_eq ▸ mem_inter.mpr ⟨hwR, hwS⟩)
                        exact absurd (hwx0 ▸ htw).symm hx0t
                      · exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨fun h => hzt (h ▸ htw).symm,
                          mem_erase.mpr ⟨(G.ne_of_adj htw).symm, mem_sdiff.mpr ⟨hwR, hwS⟩⟩⟩))
                  have h1 := card_le_card hsub
                  have h2 := card_insert_le y (insert m1 ((RnS.erase t).erase z))
                  have h3 := card_insert_le m1 ((RnS.erase t).erase z)
                  rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm htz, hzRnS⟩), card_erase_of_mem htRnS, hR3] at h3
                  have := hdeg4 t (hM0_sub_C htM); omega
                have hz_finish : ∀ z ∈ RnS, G.Adj x0 z → G.Adj z m1 →
                    ∃ D' ⊆ C, a0 ∈ D' ∧ D'.card ≤ C.card - 7 ∧ IsConnectedSet G D' ∧
                      ∀ v ∈ C, v ∈ D' ∨ ∃ d ∈ D', G.Adj d v := fun z hz hx0z hzm1' =>
                  haxz_finish a haN x0 hx0R hax0 z (mem_sdiff.mp hz).1 hx0z hzm1' fun t htR => by
                    by_cases htS : t ∈ Sreach
                    · exact Or.inl (mem_singleton.mp (hRS_eq ▸ mem_inter.mpr ⟨htR, htS⟩))
                    · rcases hz_cov z hz hx0z hzm1' t (mem_sdiff.mpr ⟨htR, htS⟩) with rfl | h | h
                      · exact Or.inr (Or.inl rfl)
                      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
                      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
                by_cases hhit : ((G.neighborFinset x0 ∩ RnS) ∩ (G.neighborFinset m1 ∩ RnS)).Nonempty
                · obtain ⟨z, hz⟩ := hhit
                  exact hz_finish z (mem_inter.mp (mem_inter.mp hz).1).2
                    ((G.mem_neighborFinset x0 z).mp (mem_inter.mp (mem_inter.mp hz).1).1)
                    ((G.mem_neighborFinset m1 z).mp (mem_inter.mp (mem_inter.mp hz).2).1).symm
                · rw [not_nonempty_iff_eq_empty] at hhit
                  have hdj_xm : Disjoint (G.neighborFinset x0 ∩ RnS) (G.neighborFinset m1 ∩ RnS) :=
                    Finset.disjoint_left.mpr fun t h1 h2 => notMem_empty t (hhit ▸ mem_inter.mpr ⟨h1, h2⟩)
                  have hsum_xm : (G.neighborFinset x0 ∩ RnS).card + (G.neighborFinset m1 ∩ RnS).card ≤ 3 := by
                    rw [← card_union_of_disjoint hdj_xm]; exact (card_le_card (union_subset inter_subset_right inter_subset_right)).trans (by rw [hR3])
                  have hm1_N0_le : (G.neighborFinset m1 ∩ (N0 \ NR)).card ≤ 4 - NR.card :=
                    (card_le_card inter_subset_right).trans (by rw [card_sdiff_of_subset hNR_sub, hN4])
                  have hRnS_no : ∀ z ∈ RnS, ¬ G.Adj x0 z →
                      (G.neighborFinset z ∩ C ⊆ insert y (insert m1 (RnS.erase z))) := fun z hz hnx0 t ht => by
                    have htC := (mem_inter.mp ht).2; have hzt := (G.mem_neighborFinset z t).mp (mem_inter.mp ht).1
                    have hzM := (mem_inter.mp (mem_sdiff.mp hz).1).2
                    rcases hpart_C t htC with hta0 | htN | htM
                    · exfalso; exact (mem_sdiff.mp hzM).2 (mem_inter.mpr ⟨(G.mem_neighborFinset a0 z).mpr (hta0 ▸ hzt).symm, hM0_sub_C hzM⟩)
                    · exfalso; exact (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨hzM, t, htN, hzt.symm⟩)
                    · by_cases hty : t = y; subst hty; exact mem_insert_self _ _
                      by_cases htm : t = m1; subst htm; exact mem_insert_of_mem (mem_insert_self _ _)
                      have htR : t ∈ R := by by_contra hnt; exact htm (mem_singleton.mp (hm1_eq ▸ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hty, htM⟩, hnt⟩ : t ∈ Rem)))
                      by_cases htS : t ∈ Sreach
                      · have htRS : t ∈ RS := mem_inter.mpr ⟨htR, htS⟩; rw [hRS_eq] at htRS; have htx0 : t = x0 := mem_singleton.mp htRS
                        exact absurd (htx0 ▸ hzt).symm hnx0
                      · exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨(G.ne_of_adj hzt).symm, mem_sdiff.mpr ⟨htR, htS⟩⟩))
                  have hz_deg4_if : ∀ z ∈ RnS, ¬ G.Adj x0 z → (G.neighborFinset z ∩ C).card = 4 := fun z hz hnx0 => by
                    have hzM := (mem_inter.mp (mem_sdiff.mp hz).1).2
                    have h1 := card_le_card (hRnS_no z hz hnx0)
                    have h2 := card_insert_le y (insert m1 (RnS.erase z))
                    have h3 := card_insert_le m1 (RnS.erase z)
                    rw [card_erase_of_mem hz, hR3] at h3
                    have := hdeg4 z (hM0_sub_C hzM); omega
                  exfalso
                  have hNR_cases : NR.card = 1 ∨ NR.card = 2 ∨ NR.card = 3 := by have := card_pos.mpr hNR_ne; omega
                  rcases hNR_cases with hNR1 | hNR2 | hNR3
                  · have hx0_2 : (G.neighborFinset x0 ∩ RnS).card = 2 := by omega
                    have hm1_1 : (G.neighborFinset m1 ∩ RnS).card = 1 := by omega
                    have hx0_deg4 : (G.neighborFinset x0 ∩ C).card = 4 := by
                      have h1 := card_le_card hx0_sub; have h2 := card_insert_le y (NR ∪ (G.neighborFinset x0 ∩ RnS))
                      have h3 := card_union_le NR (G.neighborFinset x0 ∩ RnS); omega
                    have hm1_deg4 : (G.neighborFinset m1 ∩ C).card = 4 := by
                      have hsub : G.neighborFinset m1 ∩ C ⊆ (G.neighborFinset m1 ∩ RnS) ∪ (G.neighborFinset m1 ∩ (N0 \ NR)) := fun t ht => by
                        have htC := (mem_inter.mp ht).2; have hmt := (G.mem_neighborFinset m1 t).mp (mem_inter.mp ht).1
                        rcases hpart_C t htC with hta0 | htN | htM
                        · exfalso; exact (mem_sdiff.mp hm1M).2 (mem_inter.mpr ⟨(G.mem_neighborFinset a0 m1).mpr (hta0 ▸ hmt).symm, hM0_sub_C hm1M⟩)
                        · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, mem_sdiff.mpr ⟨htN, fun h => hm1_no_NR t h hmt.symm⟩⟩)
                        · by_cases hty : t = y; subst hty; exact absurd hmt.symm hm1_ny
                          have htR : t ∈ R := by by_contra hnt; have hmem : t ∈ Rem := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hty, htM⟩, hnt⟩; rw [hm1_eq] at hmem; exact G.irrefl (mem_singleton.mp hmem ▸ hmt)
                          exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, mem_sdiff.mpr ⟨htR, fun htS => hm1_no_RS t (mem_inter.mpr ⟨htR, htS⟩) hmt.symm⟩⟩)
                      have h1 := (card_le_card hsub).trans (card_union_le _ _); have := hdeg4 m1 (hM0_sub_C hm1M); omega
                    obtain ⟨z3, hz3⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset m1 ∩ RnS).card)
                    have hz3_RnS := (mem_inter.mp hz3).2
                    have hz3_nx0 : ¬ G.Adj x0 z3 := fun h => notMem_empty z3 (hhit ▸ mem_inter.mpr ⟨mem_inter.mpr ⟨(G.mem_neighborFinset x0 z3).mpr h, hz3_RnS⟩, hz3⟩)
                    have hz3_deg4 := hz_deg4_if z3 hz3_RnS hz3_nx0
                    have hz3_ne_x0 : z3 ≠ x0 := fun h => (mem_sdiff.mp hz3_RnS).2 (h ▸ hx0S)
                    have hA4_5 : ({a0, y, m1, x0, z3} : Finset V).card = 5 := by
                      have hz3_ne_y : z3 ≠ y := (mem_erase.mp (hR_sub (mem_sdiff.mp hz3_RnS).1)).1
                      have hz3_ne_a0 : z3 ≠ a0 := (mem_erase.mp (mem_sdiff.mp (mem_inter.mp (mem_sdiff.mp hz3_RnS).1).2).1).1
                      have hz3_ne_m1 : z3 ≠ m1 := fun h => hm1_nR (h ▸ (mem_sdiff.mp hz3_RnS).1)
                      have hx0_ne_y : x0 ≠ y := (mem_erase.mp (hR_sub hx0R)).1
                      have hx0_ne_a0 : x0 ≠ a0 := (mem_erase.mp (mem_sdiff.mp hx0M).1).1
                      have hx0_ne_m1 : x0 ≠ m1 := fun h => hm1_nR (h ▸ hx0R)
                      have hy_ne_a0 : y ≠ a0 := (mem_erase.mp (mem_sdiff.mp hyM).1).1
                      have hm1_ne_a0 : m1 ≠ a0 := (mem_erase.mp (mem_sdiff.mp hm1M).1).1
                      rw [card_insert_of_notMem (by simp [hy_ne_a0.symm, hm1_ne_a0.symm, hx0_ne_a0.symm, hz3_ne_a0.symm]),
                        card_insert_of_notMem (by simp [hm1_ne_y.symm, hx0_ne_y.symm, hz3_ne_y.symm]),
                        card_insert_of_notMem (by simp [hx0_ne_m1.symm, hz3_ne_m1.symm]), card_pair hz3_ne_x0.symm]
                    have h5_sub : ({a0, y, m1, x0, z3} : Finset V) ⊆ C.filter (fun v => (G.neighborFinset v ∩ C).card = 4) :=
                      insert_subset (mem_filter.mpr ⟨ha0C, hdeg_a0⟩) (insert_subset (mem_filter.mpr ⟨hM0_sub_C hyM, hy_degC4⟩)
                        (insert_subset (mem_filter.mpr ⟨hM0_sub_C hm1M, hm1_deg4⟩) (insert_subset (mem_filter.mpr ⟨hM0_sub_C hx0M, hx0_deg4⟩)
                          (singleton_subset_iff.mpr (mem_filter.mpr ⟨hM0_sub_C (mem_inter.mp (mem_sdiff.mp hz3_RnS).1).2, hz3_deg4⟩)))))
                    have hcnt_le := (card_le_card h5_sub).trans hcnt4
                    -- Wait: 5 <= 5 doesn't contradict! We need one of z1, z2 in G.neighborFinset x0 ∩ RnS -> z1 has deg_C(z1) <= 4 AND z1 ∉ {a0, y, m1, x0, z3}!!
                    -- Indeed z1 ≁ m1 (since z1 ∈ G.neighborFinset x0 ∩ RnS and hhit = ∅)! So z1 only hits {y, x0, z2, z3} (deg_C = 4 -> 6th vertex in A_4!)
                    obtain ⟨z1, hz1⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset x0 ∩ RnS).card)
                    have hz1_RnS := (mem_inter.mp hz1).2; have hz1R := (mem_sdiff.mp hz1_RnS).1; have hz1M := (mem_inter.mp hz1R).2
                    have hz1_nm1 : ¬ G.Adj z1 m1 := fun h => notMem_empty z1 (hhit ▸ mem_inter.mpr ⟨hz1, mem_inter.mpr ⟨(G.mem_neighborFinset m1 z1).mpr h.symm, hz1_RnS⟩⟩)
                    have hz1_sub : G.neighborFinset z1 ∩ C ⊆ insert y (insert x0 (RnS.erase z1)) := fun t ht => by
                      have htC := (mem_inter.mp ht).2; have hzt := (G.mem_neighborFinset z1 t).mp (mem_inter.mp ht).1
                      rcases hpart_C t htC with hta0 | htN | htM
                      · exfalso; exact (mem_sdiff.mp hz1M).2 (mem_inter.mpr ⟨(G.mem_neighborFinset a0 z1).mpr (hta0 ▸ hzt).symm, hM0_sub_C hz1M⟩)
                      · exfalso; exact (mem_sdiff.mp hz1_RnS).2 (mem_filter.mpr ⟨hz1M, t, htN, hzt.symm⟩)
                      · by_cases hty : t = y; subst hty; exact mem_insert_self _ _
                        by_cases htm : t = m1; subst htm; exact absurd hzt hz1_nm1
                        have htR : t ∈ R := by by_contra hnt; exact htm (mem_singleton.mp (hm1_eq ▸ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hty, htM⟩, hnt⟩ : t ∈ Rem)))
                        by_cases htS : t ∈ Sreach
                        · have htRS : t ∈ RS := mem_inter.mpr ⟨htR, htS⟩; rw [hRS_eq] at htRS; have htx0 := mem_singleton.mp htRS; rw [htx0]; exact mem_insert_of_mem (mem_insert_self _ _)
                        · exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨(G.ne_of_adj hzt).symm, mem_sdiff.mpr ⟨htR, htS⟩⟩))
                    have hz1_deg4 : (G.neighborFinset z1 ∩ C).card = 4 := by
                      have h1 := card_le_card hz1_sub; have h2 := card_insert_le y (insert x0 (RnS.erase z1))
                      have h3 := card_insert_le x0 (RnS.erase z1); rw [card_erase_of_mem hz1_RnS, hR3] at h3
                      have := hdeg4 z1 (hM0_sub_C hz1M); omega
                    have hz1_ne_z3 : z1 ≠ z3 := fun h => hz3_nx0 (h ▸ (G.mem_neighborFinset x0 z1).mp (mem_inter.mp hz1).1)
                    have hz1_nin : z1 ∉ ({a0, y, m1, x0, z3} : Finset V) := by
                      simp only [mem_insert, mem_singleton, not_or]
                      exact ⟨(mem_erase.mp (mem_sdiff.mp hz1M).1).1, (mem_erase.mp (hR_sub hz1R)).1,
                        fun h => hm1_nR (h ▸ hz1R), fun h => (mem_sdiff.mp hz1_RnS).2 (h ▸ hx0S), hz1_ne_z3⟩
                    have h6_sub : insert z1 ({a0, y, m1, x0, z3} : Finset V) ⊆ C.filter (fun v => (G.neighborFinset v ∩ C).card = 4) :=
                      insert_subset (mem_filter.mpr ⟨hM0_sub_C hz1M, hz1_deg4⟩) h5_sub
                    have h6c := card_le_card h6_sub; rw [card_insert_of_notMem hz1_nin, hA4_5] at h6c; omega
                  · have hx0_1 : (G.neighborFinset x0 ∩ RnS).card = 1 := by omega
                    have hm1_2 : (G.neighborFinset m1 ∩ RnS).card = 2 := by omega
                    have hx0_deg4 : (G.neighborFinset x0 ∩ C).card = 4 := by
                      have h1 := card_le_card hx0_sub; have h2 := card_insert_le y (NR ∪ (G.neighborFinset x0 ∩ RnS))
                      have h3 := card_union_le NR (G.neighborFinset x0 ∩ RnS); omega
                    obtain ⟨z2, hz2, z3, hz3, hz23⟩ := one_lt_card.mp (by omega : 1 < (G.neighborFinset m1 ∩ RnS).card)
                    have hz2_RnS := (mem_inter.mp hz2).2; have hz3_RnS := (mem_inter.mp hz3).2
                    have hz2_nx0 : ¬ G.Adj x0 z2 := fun h => notMem_empty z2 (hhit ▸ mem_inter.mpr ⟨mem_inter.mpr ⟨(G.mem_neighborFinset x0 z2).mpr h, hz2_RnS⟩, hz2⟩)
                    have hz3_nx0 : ¬ G.Adj x0 z3 := fun h => notMem_empty z3 (hhit ▸ mem_inter.mpr ⟨mem_inter.mpr ⟨(G.mem_neighborFinset x0 z3).mpr h, hz3_RnS⟩, hz3⟩)
                    have hz2_deg4 := hz_deg4_if z2 hz2_RnS hz2_nx0
                    have hz3_deg4 := hz_deg4_if z3 hz3_RnS hz3_nx0
                    have h5_sub : ({a0, y, x0, z2, z3} : Finset V) ⊆ C.filter (fun v => (G.neighborFinset v ∩ C).card = 4) :=
                      insert_subset (mem_filter.mpr ⟨ha0C, hdeg_a0⟩) (insert_subset (mem_filter.mpr ⟨hM0_sub_C hyM, hy_degC4⟩)
                        (insert_subset (mem_filter.mpr ⟨hM0_sub_C hx0M, hx0_deg4⟩)
                          (insert_subset (mem_filter.mpr ⟨hM0_sub_C (mem_inter.mp (mem_sdiff.mp hz2_RnS).1).2, hz2_deg4⟩)
                            (singleton_subset_iff.mpr (mem_filter.mpr ⟨hM0_sub_C (mem_inter.mp (mem_sdiff.mp hz3_RnS).1).2, hz3_deg4⟩)))))
                    have hz2_ne_y : z2 ≠ y := (mem_erase.mp (hR_sub (mem_sdiff.mp hz2_RnS).1)).1
                    have hz3_ne_y : z3 ≠ y := (mem_erase.mp (hR_sub (mem_sdiff.mp hz3_RnS).1)).1
                    have hz2_ne_a0 : z2 ≠ a0 := (mem_erase.mp (mem_sdiff.mp (mem_inter.mp (mem_sdiff.mp hz2_RnS).1).2).1).1
                    have hz3_ne_a0 : z3 ≠ a0 := (mem_erase.mp (mem_sdiff.mp (mem_inter.mp (mem_sdiff.mp hz3_RnS).1).2).1).1
                    have hz2_ne_x0 : z2 ≠ x0 := fun h => (mem_sdiff.mp hz2_RnS).2 (h ▸ hx0S)
                    have hz3_ne_x0 : z3 ≠ x0 := fun h => (mem_sdiff.mp hz3_RnS).2 (h ▸ hx0S)
                    have hx0_ne_y : x0 ≠ y := (mem_erase.mp (hR_sub hx0R)).1
                    have hx0_ne_a0 : x0 ≠ a0 := (mem_erase.mp (mem_sdiff.mp hx0M).1).1
                    have hy_ne_a0 : y ≠ a0 := (mem_erase.mp (mem_sdiff.mp hyM).1).1
                    have h5c : ({a0, y, x0, z2, z3} : Finset V).card = 5 := by
                      rw [card_insert_of_notMem (by simp [hy_ne_a0.symm, hx0_ne_a0.symm, hz2_ne_a0.symm, hz3_ne_a0.symm]),
                        card_insert_of_notMem (by simp [hx0_ne_y.symm, hz2_ne_y.symm, hz3_ne_y.symm]),
                        card_insert_of_notMem (by simp [hz2_ne_x0.symm, hz3_ne_x0.symm]), card_pair hz23]
                    have hm1_5 : 5 ≤ (G.neighborFinset m1 ∩ C).card := by
                      by_contra hm1_lt5
                      have hm1_4 : (G.neighborFinset m1 ∩ C).card = 4 := by have := hdeg4 m1 (hM0_sub_C hm1M); omega
                      have hm1_nin : m1 ∉ ({a0, y, x0, z2, z3} : Finset V) := by
                        simp only [mem_insert, mem_singleton, not_or]
                        exact ⟨(mem_erase.mp (mem_sdiff.mp hm1M).1).1, hm1_ne_y,
                          fun h => hm1_nR (h ▸ hx0R), fun h => hm1_nR (h ▸ (mem_sdiff.mp hz2_RnS).1), fun h => hm1_nR (h ▸ (mem_sdiff.mp hz3_RnS).1)⟩
                      have h6c := card_le_card (insert_subset (mem_filter.mpr ⟨hM0_sub_C hm1M, hm1_4⟩) h5_sub)
                      rw [card_insert_of_notMem hm1_nin, h5c] at h6c; omega
                    have hsub_m1 : G.neighborFinset m1 ∩ C ⊆ (G.neighborFinset m1 ∩ RnS) ∪ (G.neighborFinset m1 ∩ (N0 \ NR)) := fun t ht => by
                      have htC := (mem_inter.mp ht).2; have hmt := (G.mem_neighborFinset m1 t).mp (mem_inter.mp ht).1
                      rcases hpart_C t htC with hta0 | htN | htM
                      · exfalso; exact (mem_sdiff.mp hm1M).2 (mem_inter.mpr ⟨(G.mem_neighborFinset a0 m1).mpr (hta0 ▸ hmt).symm, hM0_sub_C hm1M⟩)
                      · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, mem_sdiff.mpr ⟨htN, fun h => hm1_no_NR t h hmt.symm⟩⟩)
                      · by_cases hty : t = y; subst hty; exact absurd hmt.symm hm1_ny
                        have htR : t ∈ R := by by_contra hnt; have hmem : t ∈ Rem := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hty, htM⟩, hnt⟩; rw [hm1_eq] at hmem; exact G.irrefl (mem_singleton.mp hmem ▸ hmt)
                        exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, mem_sdiff.mpr ⟨htR, fun htS => hm1_no_RS t (mem_inter.mpr ⟨htR, htS⟩) hmt.symm⟩⟩)
                    have hle4 := (card_le_card hsub_m1).trans (card_union_le _ _); omega
                  · -- NR.card = 3 -> N0\NR = {a1}, m1 hits ALL 3 of RnS + a1 (deg = 4), so hx0 hits 0 of RnS -> z1, z2, z3 all have deg = 4 -> 7 vertices in A4!
                    have hm1_3 : (G.neighborFinset m1 ∩ RnS).card = 3 := by omega
                    have hm1_eq3 : G.neighborFinset m1 ∩ RnS = RnS := eq_of_subset_of_card_le inter_subset_right (by omega)
                    have hx0_0 : (G.neighborFinset x0 ∩ RnS).card = 0 := by omega
                    have hx0_no_RnS : ∀ z ∈ RnS, ¬ G.Adj x0 z := fun z hz h => by
                      have := card_pos.mpr ⟨z, mem_inter.mpr ⟨(G.mem_neighborFinset x0 z).mpr h, hz⟩⟩; omega
                    have hRnS_deg4 : ∀ z ∈ RnS, (G.neighborFinset z ∩ C).card = 4 := fun z hz => hz_deg4_if z hz (hx0_no_RnS z hz)
                    have hsub_all : insert a0 (insert y RnS) ⊆ C.filter (fun v => (G.neighborFinset v ∩ C).card = 4) :=
                      insert_subset (mem_filter.mpr ⟨ha0C, hdeg_a0⟩)
                        (insert_subset (mem_filter.mpr ⟨hM0_sub_C hyM, hy_degC4⟩) fun z hz =>
                          mem_filter.mpr ⟨hM0_sub_C (mem_inter.mp (mem_sdiff.mp hz).1).2, hRnS_deg4 z hz⟩)
                    have ha0_nin : a0 ∉ insert y RnS := fun h => by
                      rcases mem_insert.mp h with rfl | h'; exact (mem_erase.mp (mem_sdiff.mp hyM).1).1 rfl
                      exact (mem_erase.mp (mem_sdiff.mp (mem_inter.mp (mem_sdiff.mp h').1).2).1).1 rfl
                    have hy_nin : y ∉ RnS := fun h => (mem_erase.mp (hR_sub (mem_sdiff.mp h).1)).1 rfl
                    have h5_eq : (insert a0 (insert y RnS)).card = 5 := by rw [card_insert_of_notMem ha0_nin, card_insert_of_notMem hy_nin, hR3]
                    -- Plus m1 (deg 4) gives 6th vertex!
                    have hm1_deg4 : (G.neighborFinset m1 ∩ C).card = 4 := by
                      have hsub : G.neighborFinset m1 ∩ C ⊆ RnS ∪ (G.neighborFinset m1 ∩ (N0 \ NR)) := fun t ht => by
                        have htC := (mem_inter.mp ht).2; have hmt := (G.mem_neighborFinset m1 t).mp (mem_inter.mp ht).1
                        rcases hpart_C t htC with hta0 | htN | htM
                        · exfalso; exact (mem_sdiff.mp hm1M).2 (mem_inter.mpr ⟨(G.mem_neighborFinset a0 m1).mpr (hta0 ▸ hmt).symm, hM0_sub_C hm1M⟩)
                        · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, mem_sdiff.mpr ⟨htN, fun h => hm1_no_NR t h hmt.symm⟩⟩)
                        · by_cases hty : t = y; subst hty; exact absurd hmt.symm hm1_ny
                          have htR : t ∈ R := by by_contra hnt; have hmem : t ∈ Rem := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hty, htM⟩, hnt⟩; rw [hm1_eq] at hmem; exact G.irrefl (mem_singleton.mp hmem ▸ hmt)
                          exact mem_union_left _ (mem_sdiff.mpr ⟨htR, fun htS => hm1_no_RS t (mem_inter.mpr ⟨htR, htS⟩) hmt.symm⟩)
                      have h1 := (card_le_card hsub).trans (card_union_le _ _); have := hdeg4 m1 (hM0_sub_C hm1M); omega
                    have hm1_nin : m1 ∉ insert a0 (insert y RnS) := by
                      simp only [mem_insert, not_or]
                      exact ⟨(mem_erase.mp (mem_sdiff.mp hm1M).1).1, hm1_ne_y, fun h => hm1_nR (mem_sdiff.mp h).1⟩
                    have h6c := card_le_card (insert_subset (mem_filter.mpr ⟨hM0_sub_C hm1M, hm1_deg4⟩) hsub_all)
                    rw [card_insert_of_notMem hm1_nin, h5_eq] at h6c; omega
          · have hC12' : C.card = 12 := by omega
            have hM7 : M0.card = 7 := by omega
            have hRem2 : Rem.card = 2 := by omega
            obtain ⟨m1, hm1_Rem, m2, hm2_Rem, hm12⟩ := one_lt_card.mp (by omega : 1 < Rem.card)
            have hRem_eq : Rem = {m1, m2} := (eq_of_subset_of_card_le (insert_subset hm1_Rem (singleton_subset_iff.mpr hm2_Rem))
              (by rw [card_pair hm12, hRem2])).symm
            have hm1M := (mem_erase.mp (mem_sdiff.mp hm1_Rem).1).2; have hm2M := (mem_erase.mp (mem_sdiff.mp hm2_Rem).1).2
            have hm1_ne_y := (mem_erase.mp (mem_sdiff.mp hm1_Rem).1).1; have hm2_ne_y := (mem_erase.mp (mem_sdiff.mp hm2_Rem).1).1
            have hm1_nR := (mem_sdiff.mp hm1_Rem).2; have hm2_nR := (mem_sdiff.mp hm2_Rem).2
            have hm1_ny : ¬ G.Adj y m1 := fun h => hm1_nR (mem_inter.mpr ⟨(G.mem_neighborFinset y m1).mpr h, hm1M⟩)
            have hm2_ny : ¬ G.Adj y m2 := fun h => hm2_nR (mem_inter.mpr ⟨(G.mem_neighborFinset y m2).mpr h, hm2M⟩)
            by_cases hex_cov1 : ∃ x ∈ R ∩ Sreach, ∃ a ∈ N0, G.Adj a x ∧ (G.Adj x m1 ∨ G.Adj a m1 ∨ G.Adj x m2 ∨ G.Adj a m2)
            · obtain ⟨x, hxRS, a, haN, hax, hxm⟩ := hex_cov1
              have hxR := (mem_inter.mp hxRS).1; have hxM := (mem_inter.mp hxR).2
              have hyx : G.Adj y x := (G.mem_neighborFinset y x).mp (mem_inter.mp hxR).1
              have hDc : ({a0, a, x, y} : Finset V).card ≤ 4 := by
                have h1 := card_insert_le a0 ({a, x, y} : Finset V); have h2 := card_insert_le a ({x, y} : Finset V)
                have h3 := card_insert_le x ({y} : Finset V); simp at h3; omega
              have hDconn : IsConnectedSet G ({a0, a, x, y} : Finset V) := by
                have hc3' := isConnectedSet_insert_of_adj G
                  (isConnectedSet_insert_of_adj G (isConnectedSet_singleton G a0) (mem_singleton_self a0) (hN0_cov a haN).symm)
                  (mem_insert_self a _) hax.symm
                have hc4' := isConnectedSet_insert_of_adj G hc3' (mem_insert_self x _) hyx
                convert hc4' using 1; ext t; simp only [mem_insert, mem_singleton]; by_cases c1 : t = a0 <;> by_cases c2 : t = a <;> by_cases c3 : t = x <;> by_cases c4 : t = y <;> simp [c1, c2, c3, c4]
              have hcov_one : ({m1, m2} : Finset V).filter (fun m => G.Adj x m ∨ G.Adj a m) |>.Nonempty := by
                rcases hxm with h | h | h | h
                · exact ⟨m1, mem_filter.mpr ⟨mem_insert_self _ _, Or.inl h⟩⟩
                · exact ⟨m1, mem_filter.mpr ⟨mem_insert_self _ _, Or.inr h⟩⟩
                · exact ⟨m2, mem_filter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), Or.inl h⟩⟩
                · exact ⟨m2, mem_filter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), Or.inr h⟩⟩
              obtain ⟨mcov, hmcov⟩ := hcov_one
              refine hfinish_D {a0, a, x, y}
                (insert_subset ha0C (insert_subset (inter_subset_right haN) (insert_subset (hM0_sub_C hxM) (singleton_subset_iff.mpr (hM0_sub_C hyM)))))
                (by simp) hDconn
                (fun v hv => Or.inr ⟨a0, by simp, hN0_cov v hv⟩)
                ⟨M0.erase (if mcov = m1 then m2 else m1), erase_subset _ _,
                  by rw [card_erase_of_mem (by split_ifs; exact hm2M; exact hm1M), hM7]; omega,
                  fun m hm => by
                    have hmM := erase_subset _ _ hm
                    by_cases hmy : m = y; exact Or.inl (by simp [hmy])
                    by_cases hmR : m ∈ R; exact Or.inr ⟨y, by simp, (G.mem_neighborFinset y m).mp (mem_inter.mp hmR).1⟩
                    have hm_Rem : m ∈ ({m1, m2} : Finset V) := hRem_eq ▸ mem_sdiff.mpr ⟨mem_erase.mpr ⟨hmy, hmM⟩, hmR⟩
                    have hm_eq : m = mcov := by
                      have hne := (mem_erase.mp hm).1
                      rcases mem_insert.mp hm_Rem with hmm1 | h'
                      · by_cases hc1 : mcov = m1; exact hmm1.trans hc1.symm
                        have hmc2 : mcov = m2 := by rcases mem_insert.mp (mem_filter.mp hmcov).1 with h1 | h2; exact absurd h1 hc1; exact mem_singleton.mp h2
                        have hif : (if mcov = m1 then m2 else m1) = m1 := if_neg hc1
                        exact absurd (hmm1.trans hif.symm) hne
                      · have hmm2 := mem_singleton.mp h'
                        by_cases hc1 : mcov = m1
                        · have hif : (if mcov = m1 then m2 else m1) = m2 := if_pos hc1
                          exact absurd (hmm2.trans hif.symm) hne
                        · have hmc2 : mcov = m2 := by rcases mem_insert.mp (mem_filter.mp hmcov).1 with h1 | h2; exact absurd h1 hc1; exact mem_singleton.mp h2
                          exact hmm2.trans hmc2.symm
                    rw [hm_eq]; rcases (mem_filter.mp hmcov).2 with h | h; exact Or.inr ⟨x, by simp, h⟩; exact Or.inr ⟨a, by simp, h⟩⟩
            · push Not at hex_cov1
              by_cases hex_a' : ∃ a' ∈ N0, G.Adj a' m1 ∧ G.Adj a' m2
              · obtain ⟨a', ha'N, ha'm1, ha'm2⟩ := hex_a'
                obtain ⟨a, haN, hax0⟩ := (mem_filter.mp hx0S).2
                have hx0R := (mem_inter.mp hx0_in_R).1; have hx0M := (mem_inter.mp hx0R).2
                have hyx0 : G.Adj y x0 := (G.mem_neighborFinset y x0).mp (mem_inter.mp hx0R).1
                have hDc : ({a0, a, x0, y, a'} : Finset V).card ≤ 5 := by
                  have h1 := card_insert_le a0 ({a, x0, y, a'} : Finset V); have h2 := card_insert_le a ({x0, y, a'} : Finset V)
                  have h3 := card_insert_le x0 ({y, a'} : Finset V); have h4 := card_insert_le y ({a'} : Finset V); simp at h4; omega
                have hDconn : IsConnectedSet G ({a0, a, x0, y, a'} : Finset V) := by
                  have hc3' := isConnectedSet_insert_of_adj G
                    (isConnectedSet_insert_of_adj G (isConnectedSet_singleton G a0) (mem_singleton_self a0) (hN0_cov a haN).symm)
                    (mem_insert_self a _) hax0.symm
                  have hc4' := isConnectedSet_insert_of_adj G hc3' (mem_insert_self x0 _) hyx0
                  have hc5' := isConnectedSet_insert_of_adj G hc4' (by simp : a0 ∈ ({y, x0, a, a0} : Finset V)) (hN0_cov a' ha'N).symm
                  convert hc5' using 1; ext t; simp only [mem_insert, mem_singleton]; by_cases c1 : t = a0 <;> by_cases c2 : t = a <;> by_cases c3 : t = x0 <;> by_cases c4 : t = y <;> by_cases c5 : t = a' <;> simp [c1, c2, c3, c4, c5]
                refine hfinish_D {a0, a, x0, y, a'}
                  (insert_subset ha0C (insert_subset (inter_subset_right haN) (insert_subset (hM0_sub_C hx0M)
                    (insert_subset (hM0_sub_C hyM) (singleton_subset_iff.mpr (inter_subset_right ha'N))))))
                  (by simp) hDconn
                  (fun v hv => Or.inr ⟨a0, by simp, hN0_cov v hv⟩)
                  ⟨M0, subset_refl _, by omega, fun m hm => by
                    by_cases hmy : m = y; exact Or.inl (by simp [hmy])
                    by_cases hmR : m ∈ R; exact Or.inr ⟨y, by simp, (G.mem_neighborFinset y m).mp (mem_inter.mp hmR).1⟩
                    have hm_Rem : m ∈ ({m1, m2} : Finset V) := hRem_eq ▸ mem_sdiff.mpr ⟨mem_erase.mpr ⟨hmy, hm⟩, hmR⟩
                    rcases mem_insert.mp hm_Rem with rfl | h'; exact Or.inr ⟨a', by simp, ha'm1⟩
                    rw [mem_singleton.mp h']; exact Or.inr ⟨a', by simp, ha'm2⟩⟩
              · push Not at hex_a'
                have hm_no_RS : ∀ m ∈ Rem, ∀ x ∈ R ∩ Sreach, ¬ G.Adj x m := fun m hm x hxRS hxm => by
                  obtain ⟨a, haN, hax⟩ := (mem_filter.mp (mem_inter.mp hxRS).2).2
                  rcases mem_insert.mp (hRem_eq ▸ hm) with hmm1 | h'
                  · exact (hex_cov1 x hxRS a haN hax).1 (hmm1 ▸ hxm)
                  · exact (hex_cov1 x hxRS a haN hax).2.2.1 ((mem_singleton.mp h') ▸ hxm)
                have hm_no_NR : ∀ m ∈ Rem, ∀ a ∈ NR, ¬ G.Adj a m := fun m hm a haNR ham => by
                  obtain ⟨x, hxRS, hax⟩ := (mem_filter.mp haNR).2
                  rcases mem_insert.mp (hRem_eq ▸ hm) with hmm1 | h'
                  · exact (hex_cov1 x hxRS a (mem_filter.mp haNR).1 hax).2.1 (hmm1 ▸ ham)
                  · exact (hex_cov1 x hxRS a (mem_filter.mp haNR).1 hax).2.2.2 ((mem_singleton.mp h') ▸ ham)
                have hdj_N : Disjoint (G.neighborFinset m1 ∩ N0) (G.neighborFinset m2 ∩ N0) :=
                  Finset.disjoint_left.mpr fun a h1 h2 => hex_a' a (mem_inter.mp h1).2
                    ((G.mem_neighborFinset m1 a).mp (mem_inter.mp h1).1).symm ((G.mem_neighborFinset m2 a).mp (mem_inter.mp h2).1).symm
                have hN_sub1 : G.neighborFinset m1 ∩ N0 ⊆ N0 \ NR := fun a ha =>
                  mem_sdiff.mpr ⟨(mem_inter.mp ha).2, fun h => hm_no_NR m1 hm1_Rem a h ((G.mem_neighborFinset m1 a).mp (mem_inter.mp ha).1).symm⟩
                have hN_sub2 : G.neighborFinset m2 ∩ N0 ⊆ N0 \ NR := fun a ha =>
                  mem_sdiff.mpr ⟨(mem_inter.mp ha).2, fun h => hm_no_NR m2 hm2_Rem a h ((G.mem_neighborFinset m2 a).mp (mem_inter.mp ha).1).symm⟩
                have hsum_N_le3 : (G.neighborFinset m1 ∩ N0).card + (G.neighborFinset m2 ∩ N0).card ≤ (N0 \ NR).card := by
                  rw [← card_union_of_disjoint hdj_N]; exact card_le_card (union_subset hN_sub1 hN_sub2)
                have hNR_ge1 : 1 ≤ NR.card := card_pos.mpr hNR_ne
                have hN_rem_le3 : (N0 \ NR).card ≤ 3 := by rw [card_sdiff_of_subset hNR_sub, hN4]; omega
                have hwlog_m : ∀ (p q : V), p ∈ Rem → q ∈ Rem → p ≠ q → (G.neighborFinset p ∩ N0).card ≤ 1 →
                    ∃ D' ⊆ C, a0 ∈ D' ∧ D'.card ≤ C.card - 7 ∧ IsConnectedSet G D' ∧
                      ∀ v ∈ C, v ∈ D' ∨ ∃ d ∈ D', G.Adj d v := by
                  intro p q hpRem hqRem hpq hpN_le1
                  have hpM := (mem_erase.mp (mem_sdiff.mp hpRem).1).2; have hqM := (mem_erase.mp (mem_sdiff.mp hqRem).1).2
                  have hp_ne_y := (mem_erase.mp (mem_sdiff.mp hpRem).1).1; have hq_ne_y := (mem_erase.mp (mem_sdiff.mp hqRem).1).1
                  have hp_nR := (mem_sdiff.mp hpRem).2; have hq_nR := (mem_sdiff.mp hqRem).2
                  have hp_ny : ¬ G.Adj y p := fun h => hp_nR (mem_inter.mpr ⟨(G.mem_neighborFinset y p).mpr h, hpM⟩)
                  have hq_ny : ¬ G.Adj y q := fun h => hq_nR (mem_inter.mpr ⟨(G.mem_neighborFinset y q).mpr h, hqM⟩)
                  have hRem_pq : Rem = {p, q} := (eq_of_subset_of_card_le (insert_subset hpRem (singleton_subset_iff.mpr hqRem))
                    (by rw [card_pair hpq, hRem2])).symm
                  let RnS := R \ Sreach; let RS := R ∩ Sreach
                  have hRnS_add : RS.card + RnS.card = 4 := by
                    have := card_sdiff_add_card_inter R Sreach; rw [add_comm] at this; dsimp only [RS, RnS]; rw [← hR4]; exact this
                  have hRS_ge1 : 1 ≤ RS.card := card_pos.mpr ⟨x0, hx0_in_R⟩
                  have hp_sub : G.neighborFinset p ∩ C ⊆ insert q (G.neighborFinset p ∩ RnS) ∪ (G.neighborFinset p ∩ N0) := fun t ht => by
                    have htC := (mem_inter.mp ht).2; have hpt := (G.mem_neighborFinset p t).mp (mem_inter.mp ht).1
                    rcases hpart_C t htC with hta0 | htN | htM
                    · exfalso; exact (mem_sdiff.mp hpM).2 (mem_inter.mpr ⟨(G.mem_neighborFinset a0 p).mpr (hta0 ▸ hpt).symm, hM0_sub_C hpM⟩)
                    · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htN⟩)
                    · by_cases hty : t = y; subst hty; exact absurd hpt.symm hp_ny
                      by_cases htR : t ∈ R
                      · exact mem_union_left _ (mem_insert_of_mem (mem_inter.mpr ⟨(mem_inter.mp ht).1,
                          mem_sdiff.mpr ⟨htR, fun htS => hm_no_RS p hpRem t (mem_inter.mpr ⟨htR, htS⟩) hpt.symm⟩⟩))
                      · have ht_pq : t ∈ ({p, q} : Finset V) := hRem_pq ▸ mem_sdiff.mpr ⟨mem_erase.mpr ⟨hty, htM⟩, htR⟩
                        rcases mem_insert.mp ht_pq with rfl | h'; exact absurd hpt G.irrefl
                        rw [mem_singleton.mp h']; exact mem_union_left _ (mem_insert_self _ _)
                  have hp_RnS_ge : 4 - (if G.Adj p q then 1 else 0) - (G.neighborFinset p ∩ N0).card ≤ (G.neighborFinset p ∩ RnS).card := by
                    have hsub' : G.neighborFinset p ∩ C ⊆ (if G.Adj p q then insert q (G.neighborFinset p ∩ RnS) else G.neighborFinset p ∩ RnS) ∪ (G.neighborFinset p ∩ N0) := fun t ht => by
                      have h1 := hp_sub ht
                      split_ifs with hpq_adj
                      · exact h1
                      · rcases mem_union.mp h1 with h1' | h2'
                        · rcases mem_insert.mp h1' with htq | h1''; exact absurd ((G.mem_neighborFinset p q).mp (htq ▸ (mem_inter.mp ht).1)) hpq_adj; exact mem_union_left _ h1''
                        · exact mem_union_right _ h2'
                    have h1 := (card_le_card hsub').trans (card_union_le _ _); have := hdeg4 p (hM0_sub_C hpM)
                    split_ifs at h1 ⊢ <;> [have := card_insert_le q (G.neighborFinset p ∩ RnS); skip] <;> omega
                  by_cases hex_z_pq : ∃ z ∈ RnS, G.Adj z p ∧ G.Adj z q
                  · obtain ⟨z, hzRnS, hzp, hzq⟩ := hex_z_pq
                    have hzR := (mem_sdiff.mp hzRnS).1; have hzM := (mem_inter.mp hzR).2
                    have hzy : G.Adj z y := ((G.mem_neighborFinset y z).mp (mem_inter.mp hzR).1).symm
                    obtain ⟨a, haN, hax0⟩ := (mem_filter.mp hx0S).2
                    have hx0R := (mem_inter.mp hx0_in_R).1; have hx0M := (mem_inter.mp hx0R).2
                    have hyx0 : G.Adj y x0 := (G.mem_neighborFinset y x0).mp (mem_inter.mp hx0R).1
                    have hDc : ({a0, a, x0, y, z} : Finset V).card ≤ 5 := by
                      have h1 := card_insert_le a0 ({a, x0, y, z} : Finset V); have h2 := card_insert_le a ({x0, y, z} : Finset V)
                      have h3 := card_insert_le x0 ({y, z} : Finset V); have h4 := card_insert_le y ({z} : Finset V); simp at h4; omega
                    have hDconn : IsConnectedSet G ({a0, a, x0, y, z} : Finset V) := by
                      have hc3' := isConnectedSet_insert_of_adj G
                        (isConnectedSet_insert_of_adj G (isConnectedSet_singleton G a0) (mem_singleton_self a0) (hN0_cov a haN).symm)
                        (mem_insert_self a _) hax0.symm
                      have hc4' := isConnectedSet_insert_of_adj G hc3' (mem_insert_self x0 _) hyx0
                      have hc5' := isConnectedSet_insert_of_adj G hc4' (mem_insert_self y _) hzy
                      convert hc5' using 1; ext t; simp only [mem_insert, mem_singleton]; by_cases c1 : t = a0 <;> by_cases c2 : t = a <;> by_cases c3 : t = x0 <;> by_cases c4 : t = y <;> by_cases c5 : t = z <;> simp [c1, c2, c3, c4, c5]
                    exact hfinish_D {a0, a, x0, y, z}
                      (insert_subset ha0C (insert_subset (inter_subset_right haN) (insert_subset (hM0_sub_C hx0M)
                        (insert_subset (hM0_sub_C hyM) (singleton_subset_iff.mpr (hM0_sub_C hzM))))))
                      (by simp) hDconn
                      (fun v hv => Or.inr ⟨a0, by simp, hN0_cov v hv⟩)
                      ⟨M0, subset_refl _, by omega, fun m hm => by
                        by_cases hmy : m = y; exact Or.inl (by simp [hmy])
                        by_cases hmR : m ∈ R; exact Or.inr ⟨y, by simp, (G.mem_neighborFinset y m).mp (mem_inter.mp hmR).1⟩
                        have hm_pq : m ∈ ({p, q} : Finset V) := hRem_pq ▸ mem_sdiff.mpr ⟨mem_erase.mpr ⟨hmy, hm⟩, hmR⟩
                        rcases mem_insert.mp hm_pq with rfl | h'; exact Or.inr ⟨z, by simp, hzp⟩
                        rw [mem_singleton.mp h']; exact Or.inr ⟨z, by simp, hzq⟩⟩
                  · push Not at hex_z_pq
                    by_cases hp_inS_and_adj : (G.neighborFinset p ∩ N0).Nonempty ∧ G.Adj p q ∧ (G.neighborFinset p ∩ RnS).Nonempty
                    · obtain ⟨⟨ap, hap⟩, hpq_adj, ⟨z, hz⟩⟩ := hp_inS_and_adj
                      have hapN := (mem_inter.mp hap).2; have happ := ((G.mem_neighborFinset p ap).mp (mem_inter.mp hap).1).symm
                      have hzRnS := (mem_inter.mp hz).2; have hzR := (mem_sdiff.mp hzRnS).1; have hzM := (mem_inter.mp hzR).2
                      have hpz := (G.mem_neighborFinset p z).mp (mem_inter.mp hz).1
                      have hzy : G.Adj z y := ((G.mem_neighborFinset y z).mp (mem_inter.mp hzR).1).symm
                      have hDc : ({a0, ap, p, z, y} : Finset V).card ≤ 5 := by
                        have h1 := card_insert_le a0 ({ap, p, z, y} : Finset V); have h2 := card_insert_le ap ({p, z, y} : Finset V)
                        have h3 := card_insert_le p ({z, y} : Finset V); have h4 := card_insert_le z ({y} : Finset V); simp at h4; omega
                      have hDconn : IsConnectedSet G ({a0, ap, p, z, y} : Finset V) := by
                        have hc3' := isConnectedSet_insert_of_adj G
                          (isConnectedSet_insert_of_adj G (isConnectedSet_singleton G a0) (mem_singleton_self a0) (hN0_cov ap hapN).symm)
                          (mem_insert_self ap _) happ.symm
                        have hc4' := isConnectedSet_insert_of_adj G hc3' (mem_insert_self p _) hpz.symm
                        have hc5' := isConnectedSet_insert_of_adj G hc4' (mem_insert_self z _) hzy.symm
                        convert hc5' using 1; ext t; simp only [mem_insert, mem_singleton]; by_cases c1 : t = a0 <;> by_cases c2 : t = ap <;> by_cases c3 : t = p <;> by_cases c4 : t = z <;> by_cases c5 : t = y <;> simp [c1, c2, c3, c4, c5]
                      exact hfinish_D {a0, ap, p, z, y}
                        (insert_subset ha0C (insert_subset (inter_subset_right hapN) (insert_subset (hM0_sub_C hpM)
                          (insert_subset (hM0_sub_C hzM) (singleton_subset_iff.mpr (hM0_sub_C hyM))))))
                        (by simp) hDconn
                        (fun v hv => Or.inr ⟨a0, by simp, hN0_cov v hv⟩)
                        ⟨M0, subset_refl _, by omega, fun m hm => by
                          by_cases hmy : m = y; exact Or.inl (by simp [hmy])
                          by_cases hmR : m ∈ R; exact Or.inr ⟨y, by simp, (G.mem_neighborFinset y m).mp (mem_inter.mp hmR).1⟩
                          have hm_pq : m ∈ ({p, q} : Finset V) := hRem_pq ▸ mem_sdiff.mpr ⟨mem_erase.mpr ⟨hmy, hm⟩, hmR⟩
                          rcases mem_insert.mp hm_pq with rfl | h'; exact Or.inl (by simp)
                          rw [mem_singleton.mp h']; exact Or.inr ⟨p, by simp, hpq_adj⟩⟩
                    · -- Either (p ∈ Sreach ∧ ¬ p ~ q) or p ∉ Sreach:
                      have hRnS3 : RnS.card = 3 ∧ G.neighborFinset p ∩ RnS = RnS := by
                        have hle3 : (G.neighborFinset p ∩ RnS).card ≤ RnS.card := card_le_card inter_subset_right
                        have hRnS_le3 : RnS.card ≤ 3 := by omega
                        have hge3 : 3 ≤ (G.neighborFinset p ∩ RnS).card := by
                          by_cases hpS : (G.neighborFinset p ∩ N0).Nonempty
                          · have hpN1 : (G.neighborFinset p ∩ N0).card = 1 := by have := card_pos.mpr hpS; omega
                            by_cases hpq_adj : G.Adj p q
                            · have h0 : (G.neighborFinset p ∩ RnS).card = 0 := by
                                by_contra hpos; exact hp_inS_and_adj ⟨hpS, hpq_adj, card_pos.mp (Nat.pos_of_ne_zero hpos)⟩
                              simp only [hpq_adj, ↓reduceIte] at hp_RnS_ge; omega
                            · simp only [hpq_adj, ↓reduceIte] at hp_RnS_ge; omega
                          · rw [not_nonempty_iff_eq_empty] at hpS
                            have hpN0 : (G.neighborFinset p ∩ N0).card = 0 := by rw [hpS, card_empty]
                            rw [hpN0] at hp_RnS_ge; split_ifs at hp_RnS_ge <;> omega
                        exact ⟨by omega, eq_of_subset_of_card_le inter_subset_right (by omega)⟩
                      have hRS1 : RS.card = 1 := by omega
                      have hRS_eq : RS = {x0} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hx0_in_R) (by rw [card_singleton, hRS1])).symm
                      have hq_no_RnS : ∀ z ∈ RnS, ¬ G.Adj z q := fun z hz hzq =>
                        hex_z_pq z hz ((G.mem_neighborFinset p z).mp (mem_inter.mp (hRnS3.2 ▸ hz)).1).symm hzq
                      have hq_sub : G.neighborFinset q ∩ C ⊆ (if G.Adj q p then {p} else ∅) ∪ (N0 \ NR) := fun t ht => by
                        have htC := (mem_inter.mp ht).2; have hqt := (G.mem_neighborFinset q t).mp (mem_inter.mp ht).1
                        rcases hpart_C t htC with hta0 | htN | htM
                        · exfalso; exact (mem_sdiff.mp hqM).2 (mem_inter.mpr ⟨(G.mem_neighborFinset a0 q).mpr (hta0 ▸ hqt).symm, hM0_sub_C hqM⟩)
                        · exact mem_union_right _ (mem_sdiff.mpr ⟨htN, fun h => hm_no_NR q hqRem t h hqt.symm⟩)
                        · by_cases hty : t = y; subst hty; exact absurd hqt.symm hq_ny
                          by_cases htR : t ∈ R
                          · by_cases htS : t ∈ Sreach
                            · exact absurd hqt.symm (hm_no_RS q hqRem t (mem_inter.mpr ⟨htR, htS⟩))
                            · exact absurd hqt.symm (hq_no_RnS t (mem_sdiff.mpr ⟨htR, htS⟩))
                          · have ht_pq : t ∈ ({p, q} : Finset V) := hRem_pq ▸ mem_sdiff.mpr ⟨mem_erase.mpr ⟨hty, htM⟩, htR⟩
                            rcases mem_insert.mp ht_pq with htp | h'
                            · split_ifs with hqp; exact mem_union_left _ (htp ▸ (mem_singleton_self p : p ∈ ({p} : Finset V))); exact absurd (htp ▸ hqt) hqp
                            · rw [mem_singleton.mp h'] at hqt; exact absurd hqt G.irrefl
                      have hq_adj_p : G.Adj p q := by
                        by_contra hnpq
                        have hnqp : ¬ G.Adj q p := fun h => hnpq h.symm
                        have hsub' : G.neighborFinset q ∩ C ⊆ N0 \ NR := fun t ht => by
                          have h1 := hq_sub ht; simp only [hnqp, ↓reduceIte, empty_union] at h1; exact h1
                        have h1 := (card_le_card hsub').trans hN_rem_le3; have := hdeg4 q (hM0_sub_C hqM); omega
                      have hp_no_N0 : (G.neighborFinset p ∩ N0).card = 0 := by
                        by_contra hne
                        exact hp_inS_and_adj ⟨card_pos.mp (by omega), hq_adj_p,
                          card_pos.mp (by rw [hRnS3.2, hRnS3.1]; omega)⟩
                      have hNR1 : NR.card = 1 := by
                        have h1 := (card_le_card hq_sub).trans (card_union_le _ _)
                        simp only [hq_adj_p.symm, ↓reduceIte, card_singleton] at h1
                        have h3 : (N0 \ NR).card = 4 - NR.card := by rw [card_sdiff_of_subset hNR_sub, hN4]
                        have := hdeg4 q (hM0_sub_C hqM); omega
                      obtain ⟨a, haN, hax0⟩ := (mem_filter.mp hx0S).2
                      have haNR : a ∈ NR := mem_filter.mpr ⟨haN, x0, hx0_in_R, hax0⟩
                      have hNR_eq : NR = {a} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr haNR) (by rw [card_singleton, hNR1])).symm
                      have hx0R := (mem_inter.mp hx0_in_R).1; have hx0M := (mem_inter.mp hx0R).2
                      have hx0_sub : G.neighborFinset x0 ∩ C ⊆ {a, y} ∪ (G.neighborFinset x0 ∩ RnS) := fun t ht => by
                        have htC := (mem_inter.mp ht).2; have hxt := (G.mem_neighborFinset x0 t).mp (mem_inter.mp ht).1
                        rcases hpart_C t htC with hta0 | htN | htM
                        · exfalso; exact (mem_sdiff.mp hx0M).2 (mem_inter.mpr ⟨(G.mem_neighborFinset a0 x0).mpr (hta0 ▸ hxt).symm, hM0_sub_C hx0M⟩)
                        · have htNR : t ∈ NR := mem_filter.mpr ⟨htN, x0, hx0_in_R, hxt.symm⟩
                          have hta := mem_singleton.mp (hNR_eq ▸ htNR); rw [hta]; exact mem_union_left _ (mem_insert_self _ _)
                        · by_cases hty : t = y; subst hty; exact mem_union_left _ (mem_insert_of_mem (mem_singleton_self _))
                          by_cases htR : t ∈ R
                          · by_cases htS : t ∈ Sreach
                            · have htRS : t ∈ RS := mem_inter.mpr ⟨htR, htS⟩; rw [hRS_eq] at htRS; have htx0 := mem_singleton.mp htRS; rw [htx0] at hxt; exact absurd hxt G.irrefl
                            · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, mem_sdiff.mpr ⟨htR, htS⟩⟩)
                          · have ht_pq : t ∈ ({p, q} : Finset V) := hRem_pq ▸ mem_sdiff.mpr ⟨mem_erase.mpr ⟨hty, htM⟩, htR⟩
                            rcases mem_insert.mp ht_pq with htp | h'
                            · exact absurd (htp ▸ hxt) (hm_no_RS p hpRem x0 hx0_in_R)
                            · rw [mem_singleton.mp h'] at hxt; exact absurd hxt (hm_no_RS q hqRem x0 hx0_in_R)
                      have hx0_RnS_ne : (G.neighborFinset x0 ∩ RnS).Nonempty := by
                        rw [← card_pos]; have h1 := (card_le_card hx0_sub).trans (card_union_le _ _)
                        have h2 := card_insert_le a ({y} : Finset V); simp at h2; have := hdeg4 x0 (hM0_sub_C hx0M); omega
                      obtain ⟨z, hz⟩ := hx0_RnS_ne
                      have hzRnS := (mem_inter.mp hz).2; have hzR := (mem_sdiff.mp hzRnS).1; have hzM := (mem_inter.mp hzR).2
                      have hx0z := (G.mem_neighborFinset x0 z).mp (mem_inter.mp hz).1
                      have hzp : G.Adj z p := ((G.mem_neighborFinset p z).mp (mem_inter.mp (hRnS3.2 ▸ hzRnS)).1).symm
                      have hzy : G.Adj z y := ((G.mem_neighborFinset y z).mp (mem_inter.mp hzR).1).symm
                      have hDc : ({a0, a, x0, z, p} : Finset V).card ≤ 5 := by
                        have h1 := card_insert_le a0 ({a, x0, z, p} : Finset V); have h2 := card_insert_le a ({x0, z, p} : Finset V)
                        have h3 := card_insert_le x0 ({z, p} : Finset V); have h4 := card_insert_le z ({p} : Finset V); simp at h4; omega
                      have hDconn : IsConnectedSet G ({a0, a, x0, z, p} : Finset V) := by
                        have hc3' := isConnectedSet_insert_of_adj G
                          (isConnectedSet_insert_of_adj G (isConnectedSet_singleton G a0) (mem_singleton_self a0) (hN0_cov a haN).symm)
                          (mem_insert_self a _) hax0.symm
                        have hc4' := isConnectedSet_insert_of_adj G hc3' (mem_insert_self x0 _) hx0z.symm
                        have hc5' := isConnectedSet_insert_of_adj G hc4' (mem_insert_self z _) hzp.symm
                        convert hc5' using 1; ext t; simp only [mem_insert, mem_singleton]; by_cases c1 : t = a0 <;> by_cases c2 : t = a <;> by_cases c3 : t = x0 <;> by_cases c4 : t = z <;> by_cases c5 : t = p <;> simp [c1, c2, c3, c4, c5]
                      exact hfinish_D {a0, a, x0, z, p}
                        (insert_subset ha0C (insert_subset (inter_subset_right haN) (insert_subset (hM0_sub_C hx0M)
                          (insert_subset (hM0_sub_C hzM) (singleton_subset_iff.mpr (hM0_sub_C hpM))))))
                        (by simp) hDconn
                        (fun v hv => Or.inr ⟨a0, by simp, hN0_cov v hv⟩)
                        ⟨M0, subset_refl _, by omega, fun m hm => by
                          by_cases hmy : m = y; exact Or.inr ⟨z, by simp, hmy ▸ hzy⟩
                          by_cases hmR : m ∈ R
                          · by_cases hmS : m ∈ Sreach
                            · have hmRS : m ∈ RS := mem_inter.mpr ⟨hmR, hmS⟩; rw [hRS_eq] at hmRS; have hmx0 := mem_singleton.mp hmRS; rw [hmx0]; exact Or.inl (by simp)
                            · have hmRnS : m ∈ RnS := mem_sdiff.mpr ⟨hmR, hmS⟩; rw [← hRnS3.2] at hmRnS; exact Or.inr ⟨p, by simp, (G.mem_neighborFinset p m).mp (mem_inter.mp hmRnS).1⟩
                          · have hm_pq : m ∈ ({p, q} : Finset V) := hRem_pq ▸ mem_sdiff.mpr ⟨mem_erase.mpr ⟨hmy, hm⟩, hmR⟩
                            rcases mem_insert.mp hm_pq with rfl | h'; exact Or.inl (by simp)
                            rw [mem_singleton.mp h']; exact Or.inr ⟨p, by simp, hq_adj_p⟩⟩
                by_cases hm1_le1 : (G.neighborFinset m1 ∩ N0).card ≤ 1
                · exact hwlog_m m1 m2 hm1_Rem hm2_Rem hm12 hm1_le1
                · exact hwlog_m m2 m1 hm2_Rem hm1_Rem hm12.symm (by omega)
      · -- Sreach = M0:
        push Not at hfar
        have hS_eq : Sreach = M0 := eq_of_subset_of_card_le (filter_subset _ _) (by
          have := card_sdiff_of_subset (filter_subset _ _ : Sreach ⊆ M0); rw [hfar, card_empty] at this
          have := card_le_card (filter_subset (fun m => ∃ a ∈ N0, G.Adj a m) M0); dsimp only [Sreach] at *; omega)
        have hstar_conn : ∀ s : Finset V, (∀ v ∈ s, G.Adj a0 v) → IsConnectedSet G (insert a0 s) := fun s hs => by
          induction s using Finset.induction_on with
          | empty => simpa using isConnectedSet_singleton G a0
          | @insert u s' hu ih =>
            rw [Finset.insert_comm]
            exact isConnectedSet_insert_of_adj G (ih fun w hw => hs w (mem_insert_of_mem hw)) (mem_insert_self a0 s') (hs u (mem_insert_self u s')).symm
        have hm_degM_le : ∀ m ∈ M0, (G.neighborFinset m ∩ M0).card ≤ C.card - 8 := fun m hm => by
          have h1 := hc3 m (hS_eq ▸ hm)
          have h2 : m ∉ G.neighborFinset m ∩ M0 := fun h => G.irrefl ((G.mem_neighborFinset m m).mp (mem_inter.mp h).1)
          rw [card_insert_of_notMem h2] at h1; omega
        by_cases hC12' : C.card = 12
        · have hDc : (insert a0 N0).card ≤ 5 := by rw [card_insert_of_notMem (fun h => (mem_erase.mp (hN0_sub h)).1 rfl), hN4]
          have hDconn : IsConnectedSet G (insert a0 N0) := hstar_conn N0 hN0_cov
          refine ⟨insert a0 N0, insert_subset ha0C inter_subset_right, mem_insert_self _ _, by omega, hDconn, fun v hv => ?_⟩
          rcases hpart_C v hv with rfl | hvN | hvM
          · exact Or.inl (mem_insert_self _ _)
          · exact Or.inl (mem_insert_of_mem hvN)
          · obtain ⟨a, haN, hav⟩ := (mem_filter.mp (hS_eq ▸ hvM)).2
            exact Or.inr ⟨a, mem_insert_of_mem haN, hav⟩
        · have hC11' : C.card = 11 := by omega
          have hM6 : M0.card = 6 := by omega
          have hN3_or_priv : (∃ a ∈ N0, ∀ m ∈ M0, ∃ a' ∈ N0.erase a, G.Adj a' m) ∨
              ∀ a ∈ N0, ∃ m ∈ M0, G.neighborFinset m ∩ N0 = {a} := by
            by_contra hno; push Not at hno
            obtain ⟨a, haN, ha_priv⟩ := hno.2
            obtain ⟨m, hm, hm_no⟩ := hno.1 a haN
            obtain ⟨b, hbN, hbm⟩ := (mem_filter.mp (hS_eq ▸ hm)).2
            by_cases hba : b = a
            · subst hba
              have hne : G.neighborFinset m ∩ N0 ≠ {b} := fun heq => ha_priv m hm heq
              have hge1 : 1 ≤ (G.neighborFinset m ∩ N0).card := card_pos.mpr ⟨b, mem_inter.mpr ⟨(G.mem_neighborFinset m b).mpr hbm.symm, hbN⟩⟩
              have hge2 : 2 ≤ (G.neighborFinset m ∩ N0).card := by
                by_contra hlt1
                have h1 : (G.neighborFinset m ∩ N0).card = 1 := by omega
                obtain ⟨c, hc⟩ := card_eq_one.mp h1
                have hbc : b = c := mem_singleton.mp (hc ▸ mem_inter.mpr ⟨(G.mem_neighborFinset m b).mpr hbm.symm, hbN⟩)
                exact hne (hc.trans (by rw [hbc]))
              obtain ⟨c, hc⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset m b).mpr hbm.symm, hbN⟩)]; omega :
                0 < ((G.neighborFinset m ∩ N0).erase b).card)
              exact hm_no c (mem_erase.mpr ⟨(mem_erase.mp hc).1, (mem_inter.mp (mem_erase.mp hc).2).2⟩)
                ((G.mem_neighborFinset m c).mp (mem_inter.mp (mem_erase.mp hc).2).1).symm
            · exact hm_no b (mem_erase.mpr ⟨hba, hbN⟩) hbm
          rcases hN3_or_priv with ⟨a_out, ha_out, hcov3⟩ | hpriv
          · have hDc : (insert a0 (N0.erase a_out)).card ≤ 4 := by
              rw [card_insert_of_notMem (fun h => (mem_erase.mp (hN0_sub (erase_subset _ _ h))).1 rfl), card_erase_of_mem ha_out, hN4]
            have hDconn : IsConnectedSet G (insert a0 (N0.erase a_out)) :=
              hstar_conn (N0.erase a_out) fun v hv => hN0_cov v (erase_subset _ _ hv)
            refine ⟨insert a0 (N0.erase a_out), insert_subset ha0C ((erase_subset _ _).trans inter_subset_right),
              mem_insert_self _ _, by omega, hDconn, fun v hv => ?_⟩
            rcases hpart_C v hv with rfl | hvN | hvM
            · exact Or.inl (mem_insert_self _ _)
            · by_cases hva : v = a_out; exact Or.inr ⟨a0, mem_insert_self _ _, hN0_cov v hvN⟩
              exact Or.inl (mem_insert_of_mem (mem_erase.mpr ⟨hva, hvN⟩))
            · obtain ⟨a', ha', ha'v⟩ := hcov3 v hvM
              exact Or.inr ⟨a', mem_insert_of_mem ha', ha'v⟩
          · -- Every a ∈ N0 has a private m_a ∈ M0!
            -- Clean direct finish: either (∃ a ∈ N0, ∃ x z ∈ M0, G.Adj a x ∧ G.Adj x z ∧ {a0, a, x, z} covers M0) -> DONE,
            -- or prove contradiction via P4 = {m ∈ M0 : deg_{N0}(m) = 1} (P4.card = 4) and U2 = M0 \ P4 (U2.card = 2):
            by_cases hex_n1m2 : ∃ a ∈ N0, ∃ x ∈ M0, G.Adj a x ∧ ∃ z ∈ M0, G.Adj x z ∧
                ∀ m ∈ M0, m = x ∨ m = z ∨ G.Adj a m ∨ G.Adj x m ∨ G.Adj z m
            · obtain ⟨a, haN, x, hxM, hax, z, hzM, hxz, hcovM⟩ := hex_n1m2
              have hDc : ({a0, a, x, z} : Finset V).card ≤ 4 := by
                have h1 := card_insert_le a0 ({a, x, z} : Finset V); have h2 := card_insert_le a ({x, z} : Finset V)
                have h3 := card_insert_le x ({z} : Finset V); simp at h3; omega
              have hDconn : IsConnectedSet G ({a0, a, x, z} : Finset V) := by
                have hc3' := isConnectedSet_insert_of_adj G
                  (isConnectedSet_insert_of_adj G (isConnectedSet_singleton G a0) (mem_singleton_self a0) (hN0_cov a haN).symm)
                  (mem_insert_self a _) hax.symm
                have hc4' := isConnectedSet_insert_of_adj G hc3' (mem_insert_self x _) hxz.symm
                convert hc4' using 1; ext t; simp only [mem_insert, mem_singleton]; by_cases c1 : t = a0 <;> by_cases c2 : t = a <;> by_cases c3 : t = x <;> by_cases c4 : t = z <;> simp [c1, c2, c3, c4]
              exact hfinish_D {a0, a, x, z}
                (insert_subset ha0C (insert_subset (inter_subset_right haN) (insert_subset (hM0_sub_C hxM) (singleton_subset_iff.mpr (hM0_sub_C hzM)))))
                (by simp) hDconn
                (fun v hv => Or.inr ⟨a0, by simp, hN0_cov v hv⟩)
                ⟨M0, subset_refl _, by omega, fun m hm => by
                  rcases hcovM m hm with rfl | rfl | ha_m | hx_m | hz_m
                  · exact Or.inl (by simp)
                  · exact Or.inl (by simp)
                  · exact Or.inr ⟨a, by simp, ha_m⟩
                  · exact Or.inr ⟨x, by simp, hx_m⟩
                  · exact Or.inr ⟨z, by simp, hz_m⟩⟩
            · push Not at hex_n1m2
              exfalso
              have hex_n1m2' : ∀ a ∈ N0, ∀ x ∈ M0, G.Adj a x → ∀ z ∈ M0, G.Adj x z →
                  (∀ m ∈ M0, m = x ∨ m = z ∨ G.Adj a m ∨ G.Adj x m ∨ G.Adj z m) → False := by
                intro a haN x hxM hax z hzM hxz hcov
                obtain ⟨m, hmM, hmx, hmz, ham, hxm, hzm⟩ := hex_n1m2 a haN x hxM hax z hzM hxz
                rcases hcov m hmM with rfl | rfl | h | h | h <;> contradiction
              let P4 := M0.filter (fun m => (G.neighborFinset m ∩ N0).card = 1)
              let privFn : {a : V // a ∈ N0} → V := fun a => (hpriv a.1 a.2).choose
              have hprivFn_spec : ∀ a : {a : V // a ∈ N0}, privFn a ∈ M0 ∧ G.neighborFinset (privFn a) ∩ N0 = {a.1} :=
                fun a => (hpriv a.1 a.2).choose_spec
              have hpriv_inj : Function.Injective privFn := fun a1 a2 heq => by
                have h1 := (hprivFn_spec a1).2; have h2 := (hprivFn_spec a2).2
                rw [heq] at h1; have h12 : ({a1.1} : Finset V) = {a2.1} := h1.symm.trans h2
                exact Subtype.ext (mem_singleton.mp (h12 ▸ mem_singleton_self a1.1))
              have hP4_ge4 : 4 ≤ P4.card := by
                have himg : N0.attach.image privFn ⊆ P4 := fun m hm => by
                  obtain ⟨a, _, rfl⟩ := mem_image.mp hm
                  exact mem_filter.mpr ⟨(hprivFn_spec a).1, by rw [(hprivFn_spec a).2, card_singleton]⟩
                have hc := card_le_card himg
                rw [card_image_of_injective N0.attach hpriv_inj, card_attach, hN4] at hc; exact hc
              have hP4_deg4 : ∀ m ∈ P4, (G.neighborFinset m ∩ M0).card = 3 ∧ (G.neighborFinset m ∩ C).card = 4 := fun m hm => by
                have hmM := (mem_filter.mp hm).1; have hmN1 := (mem_filter.mp hm).2
                have hmM_le3 : (G.neighborFinset m ∩ M0).card ≤ 3 := by have := hm_degM_le m hmM; omega
                have hm_sp := hm_split m hmM
                have hsub : G.neighborFinset m ∩ C ⊆ (G.neighborFinset m ∩ M0) ∪ (G.neighborFinset m ∩ N0) := fun t ht => by
                  have htC := (mem_inter.mp ht).2; have hmt := (G.mem_neighborFinset m t).mp (mem_inter.mp ht).1
                  rcases hpart_C t htC with hta0 | htN | htM
                  · exfalso; exact (mem_sdiff.mp hmM).2 (mem_inter.mpr ⟨(G.mem_neighborFinset a0 m).mpr (hta0 ▸ hmt).symm, hM0_sub_C hmM⟩)
                  · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htN⟩)
                  · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htM⟩)
                have hc := (card_le_card hsub).trans (card_union_le _ _); have := hdeg4 m (hM0_sub_C hmM); omega
              have hP4_eq4 : P4.card = 4 := by
                have hsub : insert a0 P4 ⊆ C.filter (fun v => (G.neighborFinset v ∩ C).card = 4) :=
                  insert_subset (mem_filter.mpr ⟨ha0C, hdeg_a0⟩) fun m hm =>
                    mem_filter.mpr ⟨hM0_sub_C (mem_filter.mp hm).1, (hP4_deg4 m hm).2⟩
                have ha0_nin : a0 ∉ P4 := fun h => (mem_erase.mp (mem_sdiff.mp (mem_filter.mp h).1).1).1 rfl
                have hc := (card_le_card hsub).trans hcnt4
                rw [card_insert_of_notMem ha0_nin] at hc; omega
              let U2 := M0 \ P4
              have hU2_card : U2.card = 2 := by rw [card_sdiff, inter_eq_left.mpr (filter_subset _ _), hM6, hP4_eq4]
              obtain ⟨u, huU, v, hvU, huv⟩ := one_lt_card.mp (by omega : 1 < U2.card)
              have hU2_eq : U2 = {u, v} := (eq_of_subset_of_card_le (insert_subset huU (singleton_subset_iff.mpr hvU))
                (by rw [card_pair huv, hU2_card])).symm
              have hU2_deg5 : ∀ x ∈ U2, 5 ≤ (G.neighborFinset x ∩ C).card := fun x hx => by
                by_contra hlt
                have hxM := (mem_sdiff.mp hx).1; have hx4 : (G.neighborFinset x ∩ C).card = 4 := by have := hdeg4 x (hM0_sub_C hxM); omega
                have hsub : insert a0 (insert x P4) ⊆ C.filter (fun v => (G.neighborFinset v ∩ C).card = 4) :=
                  insert_subset (mem_filter.mpr ⟨ha0C, hdeg_a0⟩) (insert_subset (mem_filter.mpr ⟨hM0_sub_C hxM, hx4⟩)
                    fun m hm => mem_filter.mpr ⟨hM0_sub_C (mem_filter.mp hm).1, (hP4_deg4 m hm).2⟩)
                have ha0_nin : a0 ∉ insert x P4 := fun h => by
                  rcases mem_insert.mp h with rfl | h'; exact (mem_erase.mp (mem_sdiff.mp hxM).1).1 rfl
                  exact (mem_erase.mp (mem_sdiff.mp (mem_filter.mp h').1).1).1 rfl
                have hc := (card_le_card hsub).trans hcnt4
                rw [card_insert_of_notMem ha0_nin, card_insert_of_notMem (mem_sdiff.mp hx).2, hP4_eq4] at hc; omega
              have hU2_N_ge2 : ∀ x ∈ U2, 2 ≤ (G.neighborFinset x ∩ N0).card := fun x hx => by
                have hxM := (mem_sdiff.mp hx).1
                have hsub : G.neighborFinset x ∩ C ⊆ (G.neighborFinset x ∩ M0) ∪ (G.neighborFinset x ∩ N0) := fun t ht => by
                  have htC := (mem_inter.mp ht).2; have hxt := (G.mem_neighborFinset x t).mp (mem_inter.mp ht).1
                  rcases hpart_C t htC with hta0 | htN | htM
                  · exfalso; exact (mem_sdiff.mp hxM).2 (mem_inter.mpr ⟨(G.mem_neighborFinset a0 x).mpr (hta0 ▸ hxt).symm, hM0_sub_C hxM⟩)
                  · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htN⟩)
                  · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htM⟩)
                have h1 := (card_le_card hsub).trans (card_union_le _ _)
                have h2 := hU2_deg5 x hx; have h3 := hm_degM_le x hxM; omega
              have hN_priv_adj : ∀ a ∈ N0, ∀ m ∈ P4, G.Adj a m → ∀ x ∈ U2, G.Adj a x → G.Adj m x := by
                intro a haN m hmP ham x hxU hax
                by_contra hnm_x
                have hmM := (mem_filter.mp hmP).1; have hxM := (mem_sdiff.mp hxU).1
                have hm_n_x : m ≠ x := fun h => (mem_sdiff.mp hxU).2 (h ▸ hmP)
                let Rm := M0 \ insert m (G.neighborFinset m ∩ M0)
                have hm_nin : m ∉ G.neighborFinset m ∩ M0 := fun h => G.irrefl ((G.mem_neighborFinset m m).mp (mem_inter.mp h).1)
                have hRm2 : Rm.card = 2 := by
                  rw [card_sdiff, inter_eq_left.mpr (insert_subset hmM inter_subset_right),
                    card_insert_of_notMem hm_nin, (hP4_deg4 m hmP).1, hM6]
                have hxRm : x ∈ Rm := mem_sdiff.mpr ⟨hxM, fun h => by
                  rcases mem_insert.mp h with h1 | h2; exact hm_n_x h1.symm
                  exact hnm_x ((G.mem_neighborFinset m x).mp (mem_inter.mp h2).1)⟩
                obtain ⟨q, hq⟩ := card_pos.mp (by rw [card_erase_of_mem hxRm, hRm2]; omega : 0 < (Rm.erase x).card)
                have hqRm := (mem_erase.mp hq).2; have hxq := (mem_erase.mp hq).1.symm
                have hqM := (mem_sdiff.mp hqRm).1
                have hRm_eq : Rm = {x, q} := (eq_of_subset_of_card_le (insert_subset hxRm (singleton_subset_iff.mpr hqRm))
                  (by rw [card_pair hxq, hRm2])).symm
                have hq_no_Nm : ∀ z ∈ G.neighborFinset m ∩ M0, ¬ G.Adj z q := fun z hz hzq => by
                  refine hex_n1m2' a haN m hmM ham z (mem_inter.mp hz).2 ((G.mem_neighborFinset m z).mp (mem_inter.mp hz).1) fun t ht => ?_
                  by_cases htm : t = m; exact Or.inl htm
                  by_cases htz : t = z; exact Or.inr (Or.inl htz)
                  by_cases htm_t : t ∈ G.neighborFinset m ∩ M0
                  · exact Or.inr (Or.inr (Or.inr (Or.inl ((G.mem_neighborFinset m t).mp (mem_inter.mp htm_t).1))))
                  · have htRm : t ∈ ({x, q} : Finset V) := hRm_eq ▸ mem_sdiff.mpr ⟨ht, fun h => by
                      rcases mem_insert.mp h with h1 | h2; exact htm h1; exact htm_t h2⟩
                    rcases mem_insert.mp htRm with rfl | h'; exact Or.inr (Or.inr (Or.inl hax))
                    rw [mem_singleton.mp h']; exact Or.inr (Or.inr (Or.inr (Or.inr hzq)))
                have hq_subM : G.neighborFinset q ∩ M0 ⊆ {x} := fun t ht => by
                  have htM := (mem_inter.mp ht).2; have hqt := (G.mem_neighborFinset q t).mp (mem_inter.mp ht).1
                  by_cases htx : t = x; simp [htx]
                  exfalso
                  by_cases htm : t = m
                  · subst htm; exact (mem_sdiff.mp hqRm).2 (mem_insert_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset t q).mpr hqt.symm, hqM⟩))
                  · by_cases htnm : t ∈ G.neighborFinset m ∩ M0
                    · exact hq_no_Nm t htnm hqt.symm
                    · have htRm : t ∈ ({x, q} : Finset V) := hRm_eq ▸ mem_sdiff.mpr ⟨htM, fun h => by
                        rcases mem_insert.mp h with h1 | h2; exact htm h1; exact htnm h2⟩
                      rcases mem_insert.mp htRm with h1 | h2; exact htx h1
                      rw [mem_singleton.mp h2] at hqt; exact G.irrefl hqt
                have hq_M_le1 : (G.neighborFinset q ∩ M0).card ≤ 1 := (card_le_card hq_subM).trans (by rw [card_singleton])
                have hq_nP4 : q ∉ P4 := fun h => by have := (hP4_deg4 q h).1; omega
                have hqU : q ∈ U2 := mem_sdiff.mpr ⟨hqM, hq_nP4⟩
                have hq_N4 : (G.neighborFinset q ∩ N0).card = 4 := by
                  have hsub : G.neighborFinset q ∩ C ⊆ (G.neighborFinset q ∩ M0) ∪ (G.neighborFinset q ∩ N0) := fun t ht => by
                    have htC := (mem_inter.mp ht).2; have hqt := (G.mem_neighborFinset q t).mp (mem_inter.mp ht).1
                    rcases hpart_C t htC with hta0 | htN | htM
                    · exfalso; exact (mem_sdiff.mp hqM).2 (mem_inter.mpr ⟨(G.mem_neighborFinset a0 q).mpr (hta0 ▸ hqt).symm, hM0_sub_C hqM⟩)
                    · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htN⟩)
                    · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htM⟩)
                  have h1 := (card_le_card hsub).trans (card_union_le _ _); have h2 := hU2_deg5 q hqU
                  have h3 : (G.neighborFinset q ∩ N0).card ≤ 4 := (card_le_card inter_subset_right).trans (by rw [hN4])
                  omega
                have hq_N_eq : G.neighborFinset q ∩ N0 = N0 := eq_of_subset_of_card_le inter_subset_right (by omega)
                have haq : G.Adj a q := ((G.mem_neighborFinset q a).mp (mem_inter.mp (hq_N_eq ▸ haN)).1).symm
                obtain ⟨z, hz⟩ := card_pos.mp (by rw [(hP4_deg4 m hmP).1]; omega : 0 < (G.neighborFinset m ∩ M0).card)
                refine hex_n1m2' a haN m hmM ham z (mem_inter.mp hz).2 ((G.mem_neighborFinset m z).mp (mem_inter.mp hz).1) fun t ht => ?_
                by_cases htm : t = m; exact Or.inl htm
                by_cases htnm : t ∈ G.neighborFinset m ∩ M0
                · exact Or.inr (Or.inr (Or.inr (Or.inl ((G.mem_neighborFinset m t).mp (mem_inter.mp htnm).1))))
                · have htRm : t ∈ ({x, q} : Finset V) := hRm_eq ▸ mem_sdiff.mpr ⟨ht, fun h => by
                    rcases mem_insert.mp h with h1 | h2; exact htm h1; exact htnm h2⟩
                  rcases mem_insert.mp htRm with rfl | h'; exact Or.inr (Or.inr (Or.inl hax))
                  rw [mem_singleton.mp h']; exact Or.inr (Or.inr (Or.inl haq))
              have hpriv_of_adj : ∀ a ∈ N0, ∃ m ∈ P4, G.Adj a m ∧ G.neighborFinset m ∩ N0 = {a} := fun a haN =>
                ⟨privFn ⟨a, haN⟩, mem_filter.mpr ⟨(hprivFn_spec ⟨a, haN⟩).1, by rw [(hprivFn_spec ⟨a, haN⟩).2, card_singleton]⟩,
                  ((G.mem_neighborFinset (privFn ⟨a, haN⟩) a).mp (mem_inter.mp ((hprivFn_spec ⟨a, haN⟩).2 ▸ mem_singleton_self a)).1).symm,
                  (hprivFn_spec ⟨a, haN⟩).2⟩
              have hU2_cov_priv : ∀ x ∈ U2, ∀ (a : V) (haN : a ∈ N0), G.Adj a x → G.Adj x (privFn ⟨a, haN⟩) := fun x hxU a haN hax =>
                (hN_priv_adj a haN (privFn ⟨a, haN⟩)
                  (mem_filter.mpr ⟨(hprivFn_spec ⟨a, haN⟩).1, by rw [(hprivFn_spec ⟨a, haN⟩).2, card_singleton]⟩)
                  ((G.mem_neighborFinset (privFn ⟨a, haN⟩) a).mp (mem_inter.mp ((hprivFn_spec ⟨a, haN⟩).2 ▸ mem_singleton_self a)).1).symm
                  x hxU hax).symm
              -- Notice: if x ∈ U2 hits >= 2 of N0, then x hits >= 2 distinct privFn(a)!
              -- Wait: if deg_N0(u) >= 3, then u hits 3 privFn(a), so N(u) & M0 = those 3 privFn(a)!
              -- And v hits >= 2 of N0, so v hits at least one a1 of N(u) & N0!
              have hP4_eq_img : N0.attach.image privFn = P4 := eq_of_subset_of_card_le
                (fun m hm => by obtain ⟨a, _, rfl⟩ := mem_image.mp hm; exact mem_filter.mpr ⟨(hprivFn_spec a).1, by rw [(hprivFn_spec a).2, card_singleton]⟩)
                (by rw [card_image_of_injective N0.attach hpriv_inj, card_attach, hN4, hP4_eq4])
              have hdeg3_case : ∀ x y' : V, x ∈ U2 → y' ∈ U2 → x ≠ y' → 3 ≤ (G.neighborFinset x ∩ N0).card → False := by
                intro x y' hxU hy'U hxy' hx3
                have hxM := (mem_sdiff.mp hxU).1; have hy'M := (mem_sdiff.mp hy'U).1
                have hU2_xy' : U2 = {x, y'} := (eq_of_subset_of_card_le (insert_subset hxU (singleton_subset_iff.mpr hy'U))
                  (by rw [card_pair hxy', hU2_card])).symm
                let Px := (G.neighborFinset x ∩ N0).attach.image (fun a => privFn ⟨a.1, (mem_inter.mp a.2).2⟩)
                have hPx_sub_P4 : Px ⊆ P4 := fun m hm => by
                  obtain ⟨a, _, rfl⟩ := mem_image.mp hm; rw [← hP4_eq_img]; exact mem_image_of_mem privFn (mem_attach N0 ⟨a.1, (mem_inter.mp a.2).2⟩)
                have hPx_sub : Px ⊆ G.neighborFinset x ∩ M0 := fun m hm => by
                  obtain ⟨a, _, rfl⟩ := mem_image.mp hm
                  have hx_a : G.Adj a.1 x := ((G.mem_neighborFinset x a.1).mp (mem_inter.mp a.2).1).symm
                  exact mem_inter.mpr ⟨(G.mem_neighborFinset x _).mpr (hU2_cov_priv x hxU a.1 (mem_inter.mp a.2).2 hx_a),
                    (hprivFn_spec ⟨a.1, (mem_inter.mp a.2).2⟩).1⟩
                have hPx_inj : Function.Injective (fun a : {t : V // t ∈ G.neighborFinset x ∩ N0} => privFn ⟨a.1, (mem_inter.mp a.2).2⟩) :=
                  fun a1 a2 h => Subtype.ext (congrArg (Subtype.val : {t : V // t ∈ N0} → V) (hpriv_inj h))
                have hPx_card : Px.card = (G.neighborFinset x ∩ N0).card := by
                  dsimp only [Px]; rw [card_image_of_injective _ hPx_inj, card_attach]
                have hPx_M_le : Px.card ≤ (G.neighborFinset x ∩ M0).card := card_le_card hPx_sub
                have hx_M_le : (G.neighborFinset x ∩ M0).card ≤ 3 := by have := hm_degM_le x hxM; omega
                have hx_N_eq3 : (G.neighborFinset x ∩ N0).card = 3 := by omega
                have hPx_eq : Px = G.neighborFinset x ∩ M0 := eq_of_subset_of_card_le hPx_sub (by omega)
                have hy'_int : ((G.neighborFinset x ∩ N0) ∩ (G.neighborFinset y' ∩ N0)).Nonempty := by
                  rw [← card_pos]; by_contra h0; rw [not_lt, Nat.le_zero, card_eq_zero] at h0
                  have hdj : Disjoint (G.neighborFinset x ∩ N0) (G.neighborFinset y' ∩ N0) :=
                    Finset.disjoint_left.mpr fun t h1 h2 => notMem_empty t (h0 ▸ mem_inter.mpr ⟨h1, h2⟩)
                  have h1 := card_le_card (union_subset inter_subset_right inter_subset_right :
                    (G.neighborFinset x ∩ N0) ∪ (G.neighborFinset y' ∩ N0) ⊆ N0)
                  rw [card_union_of_disjoint hdj, hN4] at h1; have := hU2_N_ge2 y' hy'U; omega
                obtain ⟨a1, ha1⟩ := hy'_int
                have ha1N := (mem_inter.mp (mem_inter.mp ha1).1).2
                have ha1x := ((G.mem_neighborFinset x a1).mp (mem_inter.mp (mem_inter.mp ha1).1).1).symm
                have ha1y' := ((G.mem_neighborFinset y' a1).mp (mem_inter.mp (mem_inter.mp ha1).2).1).symm
                let m1 := privFn ⟨a1, ha1N⟩
                have hm1_Px : m1 ∈ Px := mem_image_of_mem _ (mem_attach _ ⟨a1, (mem_inter.mp ha1).1⟩)
                have hm1M := (hprivFn_spec ⟨a1, ha1N⟩).1
                have ha1m1 : G.Adj a1 m1 := ((G.mem_neighborFinset m1 a1).mp (mem_inter.mp ((hprivFn_spec ⟨a1, ha1N⟩).2 ▸ mem_singleton_self a1)).1).symm
                have hm1x := hU2_cov_priv x hxU a1 ha1N ha1x
                have hm1y' := hU2_cov_priv y' hy'U a1 ha1N ha1y'
                obtain ⟨a4, ha4_int⟩ := card_pos.mp (by
                  rw [card_sdiff, inter_eq_left.mpr inter_subset_right, hN4, hx_N_eq3]; omega : 0 < (N0 \ (G.neighborFinset x ∩ N0)).card)
                have ha4N := (mem_sdiff.mp ha4_int).1; have ha4_nx : a4 ∉ G.neighborFinset x ∩ N0 := (mem_sdiff.mp ha4_int).2
                let m4 := privFn ⟨a4, ha4N⟩
                have hm4P : m4 ∈ P4 := by rw [← hP4_eq_img]; exact mem_image_of_mem privFn (mem_attach N0 ⟨a4, ha4N⟩)
                have hm4M := (hprivFn_spec ⟨a4, ha4N⟩).1
                have hm4_nPx : m4 ∉ Px := fun h => by
                  obtain ⟨a', _, heq⟩ := mem_image.mp h
                  exact ha4_nx ((show a'.1 = a4 from congrArg (Subtype.val : {t : V // t ∈ N0} → V) (hpriv_inj heq)) ▸ a'.2)
                have hm4_nx : ¬ G.Adj x m4 := fun h => hm4_nPx (hPx_eq ▸ mem_inter.mpr ⟨(G.mem_neighborFinset x m4).mpr h, hm4M⟩)
                have hP4_eq_ins : insert m4 Px = P4 := eq_of_subset_of_card_le (insert_subset hm4P hPx_sub_P4)
                  (by rw [card_insert_of_notMem hm4_nPx, hPx_card, hx_N_eq3, hP4_eq4])
                by_cases hm14 : G.Adj m1 m4
                · exact hex_n1m2' a1 ha1N m1 hm1M ha1m1 x hxM hm1x.symm fun t ht => by
                    by_cases htm1 : t = m1; exact Or.inl htm1
                    by_cases htx : t = x; exact Or.inr (Or.inl htx)
                    by_cases hty' : t = y'; subst hty'; exact Or.inr (Or.inr (Or.inl ha1y'))
                    have htP4 : t ∈ P4 := by by_contra hno; have htu : t ∈ U2 := mem_sdiff.mpr ⟨ht, hno⟩; rw [hU2_xy'] at htu; rcases mem_insert.mp htu with h1 | h2; exact htx h1; exact hty' (mem_singleton.mp h2)
                    rw [← hP4_eq_ins] at htP4
                    rcases mem_insert.mp htP4 with htm4 | htPx
                    · exact Or.inr (Or.inr (Or.inr (Or.inl (htm4 ▸ hm14))))
                    · exact Or.inr (Or.inr (Or.inr (Or.inr ((G.mem_neighborFinset x t).mp (mem_inter.mp (hPx_eq ▸ htPx)).1))))
                · have hm4_all : ∀ t ∈ insert y' (Px.erase m1), G.Adj m4 t := fun t ht => by
                    by_contra hnt
                    have hsub : G.neighborFinset m4 ∩ M0 ⊆ (insert y' (Px.erase m1)).erase t := fun w hw => by
                      have hwM := (mem_inter.mp hw).2; have hmw := (G.mem_neighborFinset m4 w).mp (mem_inter.mp hw).1
                      refine mem_erase.mpr ⟨fun h => hnt (h ▸ hmw), ?_⟩
                      by_cases hwy' : w = y'; subst hwy'; exact mem_insert_self _ _
                      by_cases hwx : w = x; subst hwx; exact absurd hmw.symm hm4_nx
                      have hwP4 : w ∈ P4 := by by_contra hno; have hwu : w ∈ U2 := mem_sdiff.mpr ⟨hwM, hno⟩; rw [hU2_xy'] at hwu; rcases mem_insert.mp hwu with h1 | h2; exact hwx h1; exact hwy' (mem_singleton.mp h2)
                      rw [← hP4_eq_ins] at hwP4
                      rcases mem_insert.mp hwP4 with hwm4 | hwPx; exact absurd (hwm4 ▸ hmw) G.irrefl
                      by_cases hwm1 : w = m1; subst hwm1; exact absurd hmw.symm hm14
                      exact mem_insert_of_mem (mem_erase.mpr ⟨hwm1, hwPx⟩)
                    have h1 := card_le_card hsub
                    have hy'_nPx : y' ∉ Px.erase m1 := fun h => (mem_sdiff.mp hy'U).2 (hPx_sub_P4 (erase_subset _ _ h))
                    rw [card_erase_of_mem ht, card_insert_of_notMem hy'_nPx, card_erase_of_mem hm1_Px, hPx_card, hx_N_eq3] at h1
                    have := (hP4_deg4 m4 hm4P).1; omega
                  obtain ⟨m2, hm2⟩ := card_pos.mp (by rw [card_erase_of_mem hm1_Px, hPx_card, hx_N_eq3]; omega : 0 < (Px.erase m1).card)
                  have hm2_Px := (mem_erase.mp hm2).2
                  have hm2M := (mem_inter.mp (hPx_eq ▸ hm2_Px)).2
                  have hxm2 := (G.mem_neighborFinset x m2).mp (mem_inter.mp (hPx_eq ▸ hm2_Px)).1
                  exact hex_n1m2' a1 ha1N x hxM ha1x m2 hm2M hxm2 fun t ht => by
                    by_cases htx : t = x; exact Or.inl htx
                    by_cases htm2 : t = m2; exact Or.inr (Or.inl htm2)
                    by_cases hty' : t = y'; subst hty'; exact Or.inr (Or.inr (Or.inl ha1y'))
                    have htP4 : t ∈ P4 := by by_contra hno; have htu : t ∈ U2 := mem_sdiff.mpr ⟨ht, hno⟩; rw [hU2_xy'] at htu; rcases mem_insert.mp htu with h1 | h2; exact htx h1; exact hty' (mem_singleton.mp h2)
                    rw [← hP4_eq_ins] at htP4
                    rcases mem_insert.mp htP4 with htm4 | htPx
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (htm4 ▸ (hm4_all m2 (mem_insert_of_mem hm2)).symm))))
                    · exact Or.inr (Or.inr (Or.inr (Or.inl ((G.mem_neighborFinset x t).mp (mem_inter.mp (hPx_eq ▸ htPx)).1))))
              have hu_N2 : (G.neighborFinset u ∩ N0).card = 2 := by
                have := hU2_N_ge2 u huU; by_contra hne; exact hdeg3_case u v huU hvU huv (by omega)
              have hv_N2 : (G.neighborFinset v ∩ N0).card = 2 := by
                have := hU2_N_ge2 v hvU; by_contra hne; exact hdeg3_case v u hvU huU huv.symm (by omega)
              have huM := (mem_sdiff.mp huU).1; have hvM := (mem_sdiff.mp hvU).1
              have hu_degM3 : (G.neighborFinset u ∩ M0).card = 3 := by
                have hsub : G.neighborFinset u ∩ C ⊆ (G.neighborFinset u ∩ M0) ∪ (G.neighborFinset u ∩ N0) := fun t ht => by
                  have htC := (mem_inter.mp ht).2; have hut := (G.mem_neighborFinset u t).mp (mem_inter.mp ht).1
                  rcases hpart_C t htC with hta0 | htN | htM
                  · exfalso; exact (mem_sdiff.mp huM).2 (mem_inter.mpr ⟨(G.mem_neighborFinset a0 u).mpr (hta0 ▸ hut).symm, hM0_sub_C huM⟩)
                  · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htN⟩)
                  · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htM⟩)
                have h1 := (card_le_card hsub).trans (card_union_le _ _); have h2 := hU2_deg5 u huU; have h3 := hm_degM_le u huM; omega
              have hv_degM3 : (G.neighborFinset v ∩ M0).card = 3 := by
                have hsub : G.neighborFinset v ∩ C ⊆ (G.neighborFinset v ∩ M0) ∪ (G.neighborFinset v ∩ N0) := fun t ht => by
                  have htC := (mem_inter.mp ht).2; have hvt := (G.mem_neighborFinset v t).mp (mem_inter.mp ht).1
                  rcases hpart_C t htC with hta0 | htN | htM
                  · exfalso; exact (mem_sdiff.mp hvM).2 (mem_inter.mpr ⟨(G.mem_neighborFinset a0 v).mpr (hta0 ▸ hvt).symm, hM0_sub_C hvM⟩)
                  · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htN⟩)
                  · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htM⟩)
                have h1 := (card_le_card hsub).trans (card_union_le _ _); have h2 := hU2_deg5 v hvU; have h3 := hm_degM_le v hvM; omega
              by_cases h_uv_int : ((G.neighborFinset u ∩ N0) ∩ (G.neighborFinset v ∩ N0)).Nonempty
              · obtain ⟨a1, ha1⟩ := h_uv_int
                have ha1N := (mem_inter.mp (mem_inter.mp ha1).1).2
                have ha1u := ((G.mem_neighborFinset u a1).mp (mem_inter.mp (mem_inter.mp ha1).1).1).symm
                have ha1v := ((G.mem_neighborFinset v a1).mp (mem_inter.mp (mem_inter.mp ha1).2).1).symm
                let m1 := privFn ⟨a1, ha1N⟩
                have hm1P : m1 ∈ P4 := by rw [← hP4_eq_img]; exact mem_image_of_mem privFn (mem_attach N0 ⟨a1, ha1N⟩)
                have hm1M := (hprivFn_spec ⟨a1, ha1N⟩).1
                have ha1m1 : G.Adj a1 m1 := ((G.mem_neighborFinset m1 a1).mp (mem_inter.mp ((hprivFn_spec ⟨a1, ha1N⟩).2 ▸ mem_singleton_self a1)).1).symm
                have hm1u : G.Adj u m1 := hU2_cov_priv u huU a1 ha1N ha1u
                have hm1v : G.Adj v m1 := hU2_cov_priv v hvU a1 ha1N ha1v
                obtain ⟨a2, ha2⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_inter.mp ha1).1, hu_N2]; omega :
                  0 < ((G.neighborFinset u ∩ N0).erase a1).card)
                have ha21 := (mem_erase.mp ha2).1; have ha2N := (mem_inter.mp (mem_erase.mp ha2).2).2
                have ha2u := ((G.mem_neighborFinset u a2).mp (mem_inter.mp (mem_erase.mp ha2).2).1).symm
                let m2 := privFn ⟨a2, ha2N⟩
                have hm2P : m2 ∈ P4 := by rw [← hP4_eq_img]; exact mem_image_of_mem privFn (mem_attach N0 ⟨a2, ha2N⟩)
                have hm2M := (hprivFn_spec ⟨a2, ha2N⟩).1
                have hum2 := hU2_cov_priv u huU a2 ha2N ha2u
                have hm12 : m1 ≠ m2 := fun h => ha21 (Subtype.ext_iff.mp (hpriv_inj h)).symm
                let R34 := (P4.erase m1).erase m2
                have hR34_2 : R34.card = 2 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hm12.symm, hm2P⟩), card_erase_of_mem hm1P, hP4_eq4]
                obtain ⟨m3, hm3_R, m4, hm4_R, hm34⟩ := one_lt_card.mp (by omega : 1 < R34.card)
                have hm3P := erase_subset _ _ (erase_subset _ _ hm3_R); have hm4P := erase_subset _ _ (erase_subset _ _ hm4_R)
                have hm3M := (mem_filter.mp hm3P).1; have hm4M := (mem_filter.mp hm4P).1
                have hm3_ne1 : m3 ≠ m1 := (mem_erase.mp (erase_subset _ _ hm3_R)).1; have hm3_ne2 : m3 ≠ m2 := (mem_erase.mp hm3_R).1
                have hm4_ne1 : m4 ≠ m1 := (mem_erase.mp (erase_subset _ _ hm4_R)).1; have hm4_ne2 : m4 ≠ m2 := (mem_erase.mp hm4_R).1
                have hR34_eq : R34 = {m3, m4} := (eq_of_subset_of_card_le (insert_subset hm3_R (singleton_subset_iff.mpr hm4_R))
                  (by rw [card_pair hm34, hR34_2])).symm
                have hP4_eq4' : P4 = {m1, m2, m3, m4} := by
                  ext t; simp only [mem_insert, mem_singleton]; constructor
                  · intro ht; by_cases h1 : t = m1; exact Or.inl h1; by_cases h2 : t = m2; exact Or.inr (Or.inl h2)
                    have htR : t ∈ ({m3, m4} : Finset V) := hR34_eq ▸ mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, ht⟩⟩
                    rcases mem_insert.mp htR with rfl | h'; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr (mem_singleton.mp h')))
                  · intro h; rcases h with rfl | rfl | rfl | rfl <;> assumption
                have hM0_cov_all : ∀ t ∈ M0, t = u ∨ t = v ∨ t = m1 ∨ t = m2 ∨ t = m3 ∨ t = m4 := fun t ht => by
                  by_cases htU : t ∈ U2
                  · rw [hU2_eq] at htU; rcases mem_insert.mp htU with rfl | h'; exact Or.inl rfl; exact Or.inr (Or.inl (mem_singleton.mp h'))
                  · have htP4 : t ∈ P4 := by by_contra hno; exact htU (mem_sdiff.mpr ⟨ht, hno⟩)
                    rw [hP4_eq4'] at htP4; rcases mem_insert.mp htP4 with rfl | h1
                    · exact Or.inr (Or.inr (Or.inl rfl))
                    · rcases mem_insert.mp h1 with rfl | h2; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                      rcases mem_insert.mp h2 with rfl | h3; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
                      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mem_singleton.mp h3)))))
                have hu_hit_rem : ∀ m m', (m = m3 ∧ m' = m4) ∨ (m = m4 ∧ m' = m3) → G.Adj u m → ¬ G.Adj u m' → False := by
                  intro m m' hpair hum hunm'
                  have hmP : m ∈ P4 := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
                  have hmM : m ∈ M0 := (mem_filter.mp hmP).1
                  have hm'P : m' ∈ P4 := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
                  have hm'M : m' ∈ M0 := (mem_filter.mp hm'P).1
                  have hm'u : ¬ G.Adj m' u := fun h => hunm' h.symm
                  have hm'm2_or_m : G.Adj m' m2 ∨ G.Adj m' m := by
                    by_contra hno; push Not at hno
                    have hsub : G.neighborFinset m' ∩ M0 ⊆ {m1, v} := fun t ht => by
                      have htM := (mem_inter.mp ht).2; have hm't := (G.mem_neighborFinset m' t).mp (mem_inter.mp ht).1
                      rcases hM0_cov_all t htM with rfl | rfl | rfl | rfl | rfl | rfl
                      · exact absurd hm't hm'u
                      · simp
                      · simp
                      · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd hm't hno.1
                      · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact absurd hm't hno.2; exact absurd hm't G.irrefl
                      · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact absurd hm't G.irrefl; exact absurd hm't hno.2
                    have h1 := (card_le_card hsub).trans (by have := card_insert_le m1 ({v} : Finset V); simp at this; omega)
                    have := (hP4_deg4 m' hm'P).1; omega
                  rcases hm'm2_or_m with hm'm2 | hm'm
                  · exact hex_n1m2' a1 ha1N u huM ha1u m2 hm2M hum2 fun t ht => by
                      rcases hM0_cov_all t ht with htu | htv | htm1 | htm2 | htm3 | htm4
                      · exact Or.inl htu
                      · exact Or.inr (Or.inr (Or.inl (htv ▸ ha1v)))
                      · exact Or.inr (Or.inr (Or.inl (htm1 ▸ ha1m1)))
                      · exact Or.inr (Or.inl htm2)
                      · rcases hpair with ⟨hm3, hm'4⟩ | ⟨hm4, hm'3⟩
                        · exact Or.inr (Or.inr (Or.inr (Or.inl (htm3 ▸ hm3 ▸ hum))))
                        · exact Or.inr (Or.inr (Or.inr (Or.inr (htm3 ▸ hm'3 ▸ hm'm2.symm))))
                      · rcases hpair with ⟨hm3, hm'4⟩ | ⟨hm4, hm'3⟩
                        · exact Or.inr (Or.inr (Or.inr (Or.inr (htm4 ▸ hm'4 ▸ hm'm2.symm))))
                        · exact Or.inr (Or.inr (Or.inr (Or.inl (htm4 ▸ hm4 ▸ hum))))
                  · exact hex_n1m2' a1 ha1N u huM ha1u m hmM hum fun t ht => by
                      rcases hM0_cov_all t ht with htu | htv | htm1 | htm2 | htm3 | htm4
                      · exact Or.inl htu
                      · exact Or.inr (Or.inr (Or.inl (htv ▸ ha1v)))
                      · exact Or.inr (Or.inr (Or.inl (htm1 ▸ ha1m1)))
                      · exact Or.inr (Or.inr (Or.inr (Or.inl (htm2 ▸ hum2))))
                      · rcases hpair with ⟨hm3, hm'4⟩ | ⟨hm4, hm'3⟩
                        · exact Or.inr (Or.inl (htm3.trans hm3.symm))
                        · exact Or.inr (Or.inr (Or.inr (Or.inr (htm3 ▸ hm'3 ▸ hm'm.symm))))
                      · rcases hpair with ⟨hm3, hm'4⟩ | ⟨hm4, hm'3⟩
                        · exact Or.inr (Or.inr (Or.inr (Or.inr (htm4 ▸ hm'4 ▸ hm'm.symm))))
                        · exact Or.inr (Or.inl (htm4.trans hm4.symm))
                have hum3_no : ¬ G.Adj u m3 := by
                  intro hum3
                  by_cases hum4 : G.Adj u m4
                  · have hsub : insert v (insert m1 (insert m2 ({m3, m4} : Finset V))) ⊆ insert v (G.neighborFinset u ∩ M0) :=
                      insert_subset (mem_insert_self _ _) fun t ht => mem_insert_of_mem (by
                        rcases mem_insert.mp ht with htm1 | h1; exact htm1 ▸ mem_inter.mpr ⟨(G.mem_neighborFinset u m1).mpr hm1u, hm1M⟩
                        rcases mem_insert.mp h1 with htm2 | h2; exact htm2 ▸ mem_inter.mpr ⟨(G.mem_neighborFinset u m2).mpr hum2, hm2M⟩
                        rcases mem_insert.mp h2 with htm3 | h3; exact htm3 ▸ mem_inter.mpr ⟨(G.mem_neighborFinset u m3).mpr hum3, hm3M⟩
                        exact (mem_singleton.mp h3) ▸ mem_inter.mpr ⟨(G.mem_neighborFinset u m4).mpr hum4, hm4M⟩)
                    -- Actually m1, m2, m3, m4 are 4 distinct neighbors of u in M0 -> deg_M0(u) >= 4!
                    have h4_sub : ({m1, m2, m3, m4} : Finset V) ⊆ G.neighborFinset u ∩ M0 := by
                      intro t ht; rcases mem_insert.mp ht with htm1 | h1; exact htm1 ▸ mem_inter.mpr ⟨(G.mem_neighborFinset u m1).mpr hm1u, hm1M⟩
                      rcases mem_insert.mp h1 with htm2 | h2; exact htm2 ▸ mem_inter.mpr ⟨(G.mem_neighborFinset u m2).mpr hum2, hm2M⟩
                      rcases mem_insert.mp h2 with htm3 | h3; exact htm3 ▸ mem_inter.mpr ⟨(G.mem_neighborFinset u m3).mpr hum3, hm3M⟩
                      exact (mem_singleton.mp h3) ▸ mem_inter.mpr ⟨(G.mem_neighborFinset u m4).mpr hum4, hm4M⟩
                    have hc4 := card_le_card h4_sub; rw [← hP4_eq4', hP4_eq4] at hc4; omega
                  · exact hu_hit_rem m3 m4 (Or.inl ⟨rfl, rfl⟩) hum3 hum4
                have hum4_no : ¬ G.Adj u m4 := by
                  intro hum4; exact hu_hit_rem m4 m3 (Or.inr ⟨rfl, rfl⟩) hum4 hum3_no
                -- So N(u) & M0 = {m1, m2, v}, u ~ v!
                have huv_adj : G.Adj u v := by
                  by_contra hnuv
                  have hsub : G.neighborFinset u ∩ M0 ⊆ {m1, m2} := fun t ht => by
                    have htM := (mem_inter.mp ht).2; have hut := (G.mem_neighborFinset u t).mp (mem_inter.mp ht).1
                    rcases hM0_cov_all t htM with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact absurd hut G.irrefl
                    · exact absurd hut hnuv
                    · simp
                    · simp
                    · exact absurd hut hum3_no
                    · exact absurd hut hum4_no
                  have h1 := (card_le_card hsub).trans (by rw [card_pair hm12]); omega
                have hvm_no : ∃ m ∈ R34, ¬ G.Adj v m := by
                  by_contra hno; push Not at hno
                  have h4_sub : ({u, m1, m3, m4} : Finset V) ⊆ G.neighborFinset v ∩ M0 := fun t ht => by
                    rcases mem_insert.mp ht with htu | h1; exact htu ▸ mem_inter.mpr ⟨(G.mem_neighborFinset v u).mpr huv_adj.symm, huM⟩
                    rcases mem_insert.mp h1 with htm1 | h2; exact htm1 ▸ mem_inter.mpr ⟨(G.mem_neighborFinset v m1).mpr hm1v, hm1M⟩
                    rcases mem_insert.mp h2 with htm3 | h3; exact htm3 ▸ mem_inter.mpr ⟨(G.mem_neighborFinset v m3).mpr (hno m3 hm3_R), hm3M⟩
                    exact (mem_singleton.mp h3) ▸ mem_inter.mpr ⟨(G.mem_neighborFinset v m4).mpr (hno m4 hm4_R), hm4M⟩
                  have hu_nP4 : u ∉ P4 := (mem_sdiff.mp huU).2
                  have h4c : ({u, m1, m3, m4} : Finset V).card = 4 := by
                    rw [card_insert_of_notMem (by simp [show u ≠ m1 from fun h => hu_nP4 (h ▸ hm1P),
                        show u ≠ m3 from fun h => hu_nP4 (h ▸ hm3P), show u ≠ m4 from fun h => hu_nP4 (h ▸ hm4P)]),
                      card_insert_of_notMem (by simp [hm3_ne1.symm, hm4_ne1.symm]), card_pair hm34]
                  have hc4 := card_le_card h4_sub; rw [h4c] at hc4; omega
                obtain ⟨mq, hmqR, hvmq⟩ := hvm_no
                have hmqP := erase_subset _ _ (erase_subset _ _ hmqR)
                have hmqM := (mem_filter.mp hmqP).1
                have hu_nmq : ¬ G.Adj u mq := by
                  rcases mem_insert.mp (hR34_eq ▸ hmqR) with rfl | h'; exact hum3_no; rw [mem_singleton.mp h']; exact hum4_no
                have hmq_all : ∀ t ∈ ({m1, m2, m3, m4} : Finset V).erase mq, G.Adj mq t := fun t ht => by
                  by_contra hnt
                  have hsub : G.neighborFinset mq ∩ M0 ⊆ (({m1, m2, m3, m4} : Finset V).erase mq).erase t := fun w hw => by
                    have hwM := (mem_inter.mp hw).2; have hqt := (G.mem_neighborFinset mq w).mp (mem_inter.mp hw).1
                    refine mem_erase.mpr ⟨fun h => hnt (h ▸ hqt), mem_erase.mpr ⟨(G.ne_of_adj hqt).symm, ?_⟩⟩
                    rcases hM0_cov_all w hwM with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact absurd hqt.symm hu_nmq
                    · exact absurd hqt.symm hvmq
                    · simp
                    · simp
                    · simp
                    · simp
                  have h1 := card_le_card hsub; rw [card_erase_of_mem ht, card_erase_of_mem (hP4_eq4' ▸ hmqP), ← hP4_eq4', hP4_eq4] at h1
                  have := (hP4_deg4 mq hmqP).1; omega
                have hmq_m1 : G.Adj m1 mq := (hmq_all m1 (mem_erase.mpr ⟨(mem_erase.mp (erase_subset _ _ hmqR)).1.symm, by simp⟩)).symm
                exact hex_n1m2' a1 ha1N m1 hm1M ha1m1 mq hmqM hmq_m1 fun t ht => by
                  rcases hM0_cov_all t ht with htu | htv | htm1 | htm2 | htm3 | htm4
                  · exact Or.inr (Or.inr (Or.inl (htu ▸ ha1u)))
                  · exact Or.inr (Or.inr (Or.inl (htv ▸ ha1v)))
                  · exact Or.inl htm1
                  · exact htm2 ▸ Or.inr (Or.inr (Or.inr (Or.inr (hmq_all m2 (mem_erase.mpr ⟨(mem_erase.mp hmqR).1.symm, by simp⟩)))))
                  · by_cases h3 : m3 = mq; exact Or.inr (Or.inl (htm3.trans h3))
                    exact htm3 ▸ Or.inr (Or.inr (Or.inr (Or.inr (hmq_all m3 (mem_erase.mpr ⟨h3, by simp⟩)))))
                  · by_cases h4 : m4 = mq; exact Or.inr (Or.inl (htm4.trans h4))
                    exact htm4 ▸ Or.inr (Or.inr (Or.inr (Or.inr (hmq_all m4 (mem_erase.mpr ⟨h4, by simp⟩)))))
              · rw [not_nonempty_iff_eq_empty] at h_uv_int
                have hdj_uv : Disjoint (G.neighborFinset u ∩ N0) (G.neighborFinset v ∩ N0) :=
                  Finset.disjoint_left.mpr fun t h1 h2 => notMem_empty t (h_uv_int ▸ mem_inter.mpr ⟨h1, h2⟩)
                let Pu := (G.neighborFinset u ∩ N0).attach.image (fun a => privFn ⟨a.1, (mem_inter.mp a.2).2⟩)
                let Pv := (G.neighborFinset v ∩ N0).attach.image (fun a => privFn ⟨a.1, (mem_inter.mp a.2).2⟩)
                have hPu_sub : Pu ⊆ G.neighborFinset u ∩ M0 := fun m hm => by
                  obtain ⟨a, _, rfl⟩ := mem_image.mp hm
                  exact mem_inter.mpr ⟨(G.mem_neighborFinset u _).mpr (hU2_cov_priv u huU a.1 (mem_inter.mp a.2).2
                    ((G.mem_neighborFinset u a.1).mp (mem_inter.mp a.2).1).symm), (hprivFn_spec ⟨a.1, (mem_inter.mp a.2).2⟩).1⟩
                have hPv_sub : Pv ⊆ G.neighborFinset v ∩ M0 := fun m hm => by
                  obtain ⟨a, _, rfl⟩ := mem_image.mp hm
                  exact mem_inter.mpr ⟨(G.mem_neighborFinset v _).mpr (hU2_cov_priv v hvU a.1 (mem_inter.mp a.2).2
                    ((G.mem_neighborFinset v a.1).mp (mem_inter.mp a.2).1).symm), (hprivFn_spec ⟨a.1, (mem_inter.mp a.2).2⟩).1⟩
                have hPu_inj : Function.Injective (fun a : {t : V // t ∈ G.neighborFinset u ∩ N0} => privFn ⟨a.1, (mem_inter.mp a.2).2⟩) :=
                  fun a1 a2 h => Subtype.ext (congrArg (Subtype.val : {t : V // t ∈ N0} → V) (hpriv_inj h))
                have hPv_inj : Function.Injective (fun a : {t : V // t ∈ G.neighborFinset v ∩ N0} => privFn ⟨a.1, (mem_inter.mp a.2).2⟩) :=
                  fun a1 a2 h => Subtype.ext (congrArg (Subtype.val : {t : V // t ∈ N0} → V) (hpriv_inj h))
                have hPu2 : Pu.card = 2 := by
                  dsimp only [Pu]; rw [card_image_of_injective _ hPu_inj, card_attach, hu_N2]
                have hPv2 : Pv.card = 2 := by
                  dsimp only [Pv]; rw [card_image_of_injective _ hPv_inj, card_attach, hv_N2]
                have hdj_Puv : Disjoint Pu Pv := Finset.disjoint_left.mpr fun m h1 h2 => by
                  obtain ⟨a1, _, rfl⟩ := mem_image.mp h1; obtain ⟨a2, _, heq⟩ := mem_image.mp h2
                  have ha_eq := Subtype.ext_iff.mp (hpriv_inj heq)
                  exact Finset.disjoint_left.mp hdj_uv a1.2 (ha_eq ▸ a2.2)
                have hPuv_eq : Pu ∪ Pv = P4 := eq_of_subset_of_card_le
                  (union_subset
                    (fun m hm => by obtain ⟨a, _, rfl⟩ := mem_image.mp hm; rw [← hP4_eq_img]; exact mem_image_of_mem privFn (mem_attach N0 ⟨a.1, (mem_inter.mp a.2).2⟩))
                    (fun m hm => by obtain ⟨a, _, rfl⟩ := mem_image.mp hm; rw [← hP4_eq_img]; exact mem_image_of_mem privFn (mem_attach N0 ⟨a.1, (mem_inter.mp a.2).2⟩)))
                  (by rw [card_union_of_disjoint hdj_Puv, hPu2, hPv2, hP4_eq4])
                obtain ⟨a1, ha1_u⟩ := card_pos.mp (by rw [hu_N2]; omega : 0 < (G.neighborFinset u ∩ N0).card)
                have ha1N := (mem_inter.mp ha1_u).2; have ha1u := ((G.mem_neighborFinset u a1).mp (mem_inter.mp ha1_u).1).symm
                by_cases huv_adj : G.Adj u v
                · exact hex_n1m2' a1 ha1N u huM ha1u v hvM huv_adj fun t ht => by
                    by_cases htU : t ∈ U2
                    · rw [hU2_eq] at htU; rcases mem_insert.mp htU with htu | h'; exact Or.inl htu; exact Or.inr (Or.inl (mem_singleton.mp h'))
                    · have htP4 : t ∈ P4 := by by_contra hno; exact htU (mem_sdiff.mpr ⟨ht, hno⟩)
                      rw [← hPuv_eq] at htP4
                      rcases mem_union.mp htP4 with h1 | h2
                      · exact Or.inr (Or.inr (Or.inr (Or.inl ((G.mem_neighborFinset u t).mp (mem_inter.mp (hPu_sub h1)).1))))
                      · exact Or.inr (Or.inr (Or.inr (Or.inr ((G.mem_neighborFinset v t).mp (mem_inter.mp (hPv_sub h2)).1))))
                · have hu_hit_Pv : (G.neighborFinset u ∩ Pv).Nonempty := by
                    rw [← card_pos]; by_contra h0; rw [not_lt, Nat.le_zero, card_eq_zero] at h0
                    have hsub : G.neighborFinset u ∩ M0 ⊆ Pu := fun t ht => by
                      have htM := (mem_inter.mp ht).2; have hut := (G.mem_neighborFinset u t).mp (mem_inter.mp ht).1
                      by_cases htU : t ∈ U2
                      · rw [hU2_eq] at htU; rcases mem_insert.mp htU with rfl | h'; exact absurd hut G.irrefl
                        rw [mem_singleton.mp h'] at hut; exact absurd hut huv_adj
                      · have htP4 : t ∈ P4 := by by_contra hno; exact htU (mem_sdiff.mpr ⟨htM, hno⟩)
                        rw [← hPuv_eq] at htP4
                        rcases mem_union.mp htP4 with h1 | h2; exact h1
                        exfalso; exact notMem_empty t (h0 ▸ mem_inter.mpr ⟨(mem_inter.mp ht).1, h2⟩)
                    have h1 := card_le_card hsub; rw [hPu2, hu_degM3] at h1; omega
                  have hv_hit_Pu : (G.neighborFinset v ∩ Pu).Nonempty := by
                    rw [← card_pos]; by_contra h0; rw [not_lt, Nat.le_zero, card_eq_zero] at h0
                    have hsub : G.neighborFinset v ∩ M0 ⊆ Pv := fun t ht => by
                      have htM := (mem_inter.mp ht).2; have hvt := (G.mem_neighborFinset v t).mp (mem_inter.mp ht).1
                      by_cases htU : t ∈ U2
                      · rw [hU2_eq] at htU; rcases mem_insert.mp htU with rfl | h'; exact absurd hvt.symm huv_adj
                        rw [mem_singleton.mp h'] at hvt; exact absurd hvt G.irrefl
                      · have htP4 : t ∈ P4 := by by_contra hno; exact htU (mem_sdiff.mpr ⟨htM, hno⟩)
                        rw [← hPuv_eq] at htP4
                        rcases mem_union.mp htP4 with h1 | h2
                        · exfalso; exact notMem_empty t (h0 ▸ mem_inter.mpr ⟨(mem_inter.mp ht).1, h1⟩)
                        · exact h2
                    have h1 := card_le_card hsub; rw [hPv2, hv_degM3] at h1; omega
                  obtain ⟨m, hm_uPv⟩ := hu_hit_Pv
                  have hmPv := (mem_inter.mp hm_uPv).2; have hum := (G.mem_neighborFinset u m).mp (mem_inter.mp hm_uPv).1
                  have hmM := (mem_inter.mp (hPv_sub hmPv)).2; have hmv := ((G.mem_neighborFinset v m).mp (mem_inter.mp (hPv_sub hmPv)).1).symm
                  obtain ⟨m', hm'_Pv⟩ := card_pos.mp (by rw [card_erase_of_mem hmPv, hPv2]; omega : 0 < (Pv.erase m).card)
                  -- Wait: (Pv.erase m) has card 1!
                  have hm'Pv := (mem_erase.mp hm'_Pv).2; have hmm' : m' ≠ m := (mem_erase.mp hm'_Pv).1
                  have hm'v := ((G.mem_neighborFinset v m').mp (mem_inter.mp (hPv_sub hm'Pv)).1).symm
                  have hm'P : m' ∈ P4 := hPuv_eq ▸ mem_union_right _ hm'Pv
                  have hm'M := (mem_filter.mp hm'P).1
                  have hPv_eq : Pv = {m, m'} := (eq_of_subset_of_card_le (insert_subset hmPv (singleton_subset_iff.mpr hm'Pv))
                    (by rw [card_pair hmm'.symm, hPv2])).symm
                  by_cases hmm'_adj : G.Adj m m'
                  · exact hex_n1m2' a1 ha1N u huM ha1u m hmM hum fun t ht => by
                      by_cases htU : t ∈ U2
                      · rw [hU2_eq] at htU; rcases mem_insert.mp htU with htu | h'; exact Or.inl htu
                        rw [mem_singleton.mp h']; exact Or.inr (Or.inr (Or.inr (Or.inr hmv)))
                      · have htP4 : t ∈ P4 := by by_contra hno; exact htU (mem_sdiff.mpr ⟨ht, hno⟩)
                        rw [← hPuv_eq] at htP4
                        rcases mem_union.mp htP4 with h1 | h2
                        · exact Or.inr (Or.inr (Or.inr (Or.inl ((G.mem_neighborFinset u t).mp (mem_inter.mp (hPu_sub h1)).1))))
                        · rw [hPv_eq] at h2; rcases mem_insert.mp h2 with htm | h'; exact Or.inr (Or.inl htm)
                          rw [mem_singleton.mp h']; exact Or.inr (Or.inr (Or.inr (Or.inr hmm'_adj)))
                  · have hu_nm' : ¬ G.Adj u m' := fun h => by
                      have hsub : ({m} ∪ insert m' Pu) ⊆ G.neighborFinset u ∩ M0 := union_subset
                        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(G.mem_neighborFinset u m).mpr hum, hmM⟩))
                        (insert_subset (mem_inter.mpr ⟨(G.mem_neighborFinset u m').mpr h, hm'M⟩) hPu_sub)
                      have hdj1 : Disjoint ({m} : Finset V) (insert m' Pu) := Finset.disjoint_left.mpr fun t h1 h2 => by
                        have htm := mem_singleton.mp h1; rw [htm] at h2; rcases mem_insert.mp h2 with h2' | h2'
                        exact hmm'.symm h2'; exact Finset.disjoint_left.mp hdj_Puv h2' hmPv
                      have hm'_nPu : m' ∉ Pu := fun h' => Finset.disjoint_left.mp hdj_Puv h' hm'Pv
                      have hc4 := card_le_card hsub; rw [card_union_of_disjoint hdj1, card_singleton, card_insert_of_notMem hm'_nPu, hPu2] at hc4; omega
                    have hm'_all : ∀ t ∈ insert v Pu, G.Adj m' t := fun t ht => by
                      by_contra hnt
                      have hsub : G.neighborFinset m' ∩ M0 ⊆ (insert v Pu).erase t := fun w hw => by
                        have hwM := (mem_inter.mp hw).2; have hm'w := (G.mem_neighborFinset m' w).mp (mem_inter.mp hw).1
                        refine mem_erase.mpr ⟨fun h => hnt (h ▸ hm'w), ?_⟩
                        by_cases htU : w ∈ U2
                        · rw [hU2_eq] at htU; rcases mem_insert.mp htU with rfl | h'; exact absurd hm'w.symm hu_nm'
                          rw [mem_singleton.mp h']; exact mem_insert_self _ _
                        · have hwP4 : w ∈ P4 := by by_contra hno; exact htU (mem_sdiff.mpr ⟨hwM, hno⟩)
                          rw [← hPuv_eq] at hwP4
                          rcases mem_union.mp hwP4 with h1 | h2; exact mem_insert_of_mem h1
                          rw [hPv_eq] at h2; rcases mem_insert.mp h2 with rfl | h'
                          · exact absurd hm'w.symm hmm'_adj
                          · rw [mem_singleton.mp h'] at hm'w; exact absurd hm'w G.irrefl
                      have hv_nPu : v ∉ Pu := fun h => (mem_sdiff.mp hvU).2 (hPuv_eq ▸ mem_union_left _ h)
                      have h1 := card_le_card hsub; rw [card_erase_of_mem ht, card_insert_of_notMem hv_nPu, hPu2] at h1
                      have := (hP4_deg4 m' hm'P).1; omega
                    obtain ⟨w, hw_vPu⟩ := hv_hit_Pu
                    have hwPu := (mem_inter.mp hw_vPu).2
                    obtain ⟨aw, _, haw_eq⟩ := mem_image.mp hwPu
                    have hawN := (mem_inter.mp aw.2).2
                    have hawu := ((G.mem_neighborFinset u aw.1).mp (mem_inter.mp aw.2).1).symm
                    have hwM := (mem_inter.mp (hPu_sub hwPu)).2
                    have huw := (G.mem_neighborFinset u w).mp (mem_inter.mp (hPu_sub hwPu)).1
                    exact hex_n1m2' aw.1 hawN u huM hawu w hwM huw fun t ht => by
                      by_cases htU : t ∈ U2
                      · rw [hU2_eq] at htU; rcases mem_insert.mp htU with htu | h'; exact Or.inl htu
                        rw [mem_singleton.mp h']; exact Or.inr (Or.inr (Or.inr (Or.inr ((G.mem_neighborFinset v w).mp (mem_inter.mp hw_vPu).1).symm)))
                      · have htP4 : t ∈ P4 := by by_contra hno; exact htU (mem_sdiff.mpr ⟨ht, hno⟩)
                        rw [← hPuv_eq] at htP4
                        rcases mem_union.mp htP4 with h1 | h2
                        · exact Or.inr (Or.inr (Or.inr (Or.inl ((G.mem_neighborFinset u t).mp (mem_inter.mp (hPu_sub h1)).1))))
                        · rw [hPv_eq] at h2; rcases mem_insert.mp h2 with htm | h'
                          · exact Or.inr (Or.inr (Or.inr (Or.inl (htm ▸ hum))))
                          · rw [mem_singleton.mp h']; exact Or.inr (Or.inr (Or.inr (Or.inr (hm'_all w (mem_insert_of_mem hwPu)).symm)))

lemma conn_dom_11_12_of_nz_nu (G : SimpleGraph V) [DecidableRel G.Adj]
    (C nz nu : Finset V) (hC11 : 11 ≤ C.card) (hC12 : C.card ≤ 12)
    (hCconn : (G.induce (C : Set V)).Connected)
    (hnzC : nz ⊆ C) (hnuC : nu ⊆ C) (hnz_ne : nz.Nonempty) (hnu_ne : nu.Nonempty)
    (hnz_le : nz.card ≤ 5)
    (hdegC : ∀ v ∈ C, 6 ≤ (G.neighborFinset v ∩ C).card + (if v ∈ nz then 1 else 0) + (if v ∈ nu then 1 else 0)) :
    ∃ D ⊆ C, D.card ≤ C.card - 7 ∧ IsConnectedSet G D ∧ (D ∩ nz).Nonempty ∧ (D ∩ nu).Nonempty ∧
      ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
  classical
  have hdeg4 : ∀ v ∈ C, 4 ≤ (G.neighborFinset v ∩ C).card := fun v hv => by
    have := hdegC v hv; split_ifs at this <;> omega
  by_cases h5 : ∃ w0 ∈ nz ∩ nu, 5 ≤ (G.neighborFinset w0 ∩ C).card
  · obtain ⟨w0, hw0, hw0_5⟩ := h5
    have hw0C := hnzC (mem_inter.mp hw0).1
    obtain ⟨D, hDC, hw0D, hDc, hDconn, hDdom⟩ := conn_dom_deg5_10_12 G C hCconn w0 hw0C (by omega) hC12 hdeg4 hw0_5
    exact ⟨D, hDC, hDc, hDconn, ⟨w0, mem_inter.mpr ⟨hw0D, (mem_inter.mp hw0).1⟩⟩,
      ⟨w0, mem_inter.mpr ⟨hw0D, (mem_inter.mp hw0).2⟩⟩, hDdom⟩
  · push Not at h5
    by_cases h_int : (nz ∩ nu).Nonempty
    · obtain ⟨a0, ha0⟩ := h_int
      have ha0z := (mem_inter.mp ha0).1; have ha0u := (mem_inter.mp ha0).2
      have ha0C := hnzC ha0z
      have ha0_deg4 : (G.neighborFinset a0 ∩ C).card = 4 := by
        have h1 := h5 a0 ha0; have h2 := hdeg4 a0 ha0C; omega
      have hcnt4 : (C.filter (fun v => (G.neighborFinset v ∩ C).card = 4)).card ≤ 5 := by
        have hsub : C.filter (fun v => (G.neighborFinset v ∩ C).card = 4) ⊆ nz := fun v hv => by
          have hvC := (mem_filter.mp hv).1; have hv4 := (mem_filter.mp hv).2
          have := hdegC v hvC; split_ifs at this with h1 h2
          · exact h1
          · omega
          · omega
          · omega
        exact (card_le_card hsub).trans hnz_le
      obtain ⟨D, hDC, ha0D, hDc, hDconn, hDdom⟩ :=
        conn_dom_11_12_deg4_root G C hC11 hC12 hCconn a0 ha0C ha0_deg4 hdeg4 hcnt4
      exact ⟨D, hDC, hDc, hDconn, ⟨a0, mem_inter.mpr ⟨ha0D, ha0z⟩⟩, ⟨a0, mem_inter.mpr ⟨ha0D, ha0u⟩⟩, hDdom⟩
    · rw [not_nonempty_iff_eq_empty] at h_int
      have hdeg5 : ∀ v ∈ C, 5 ≤ (G.neighborFinset v ∩ C).card := fun v hv => by
        have := hdegC v hv
        by_cases hz : v ∈ nz <;> by_cases hu : v ∈ nu
        · exact absurd (mem_inter.mpr ⟨hz, hu⟩) (h_int ▸ notMem_empty v)
        · simp [hz, hu] at this; omega
        · simp [hz, hu] at this; omega
        · simp [hz, hu] at this; omega
      exact conn_dom_11_12_disjoint G C nz nu hC11 hC12 hCconn hnzC hnuC hnz_ne hnu_ne hdeg5

lemma exists_hamCycle_8_of_deg4_le3 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard8 : Fintype.card W = 8)
    (hmin4 : ∀ v : W, 4 ≤ H.degree v)
    (hle3 : (Finset.univ.filter (fun v : W => H.degree v = 4)).card ≤ 3) :
    Nonempty (CycleVec H 8) := by
  classical
  have hbound : ∀ K : SimpleGraph W, [DecidableRel K.Adj] → K.edgeFinset.card ≤ 28 := fun K _ => by
    have hsum := K.sum_degrees_eq_twice_card_edges
    have hle : ∑ v : W, K.degree v ≤ 56 := by
      calc _ ≤ ∑ _v : W, 7 := sum_le_sum fun v _ => by have := K.degree_lt_card_verts v; omega
        _ = 56 := by simp [hcard8]
    have h2 : 2 * K.edgeFinset.card = ∑ v : W, K.degree v := by convert hsum.symm
    omega
  suffices hgen : ∀ m : ℕ, ∀ (K : SimpleGraph W) [DecidableRel K.Adj],
      28 - K.edgeFinset.card ≤ m →
      (∀ v : W, 4 ≤ K.degree v) →
      (Finset.univ.filter (fun v : W => K.degree v = 4)).card ≤ 3 →
      Nonempty (CycleVec K 8) from hgen (28 - H.edgeFinset.card) H (le_refl _) hmin4 hle3
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro K _ hm hK4 hK_le3
    by_cases hclosed : ∀ u v : W, u ≠ v → ¬ K.Adj u v → K.degree u + K.degree v ≤ 7
    · let A := Finset.univ.filter (fun v : W => K.degree v = 4)
      let B := Finset.univ \ A
      have hB_univ : ∀ b ∈ B, K.degree b = 7 := fun b hb => by
        have hb5 : 5 ≤ K.degree b := by
          have hne : K.degree b ≠ 4 := fun h => (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨mem_univ b, h⟩)
          have := hK4 b; omega
        have hsub : Finset.univ.erase b ⊆ K.neighborFinset b := fun w hw => by
          have hne : b ≠ w := (mem_erase.mp hw).1.symm
          by_contra hna; have := hclosed b w hne ((K.mem_neighborFinset b w).not.mp hna)
          have := hK4 w; omega
        have h1 := card_le_card hsub; rw [card_erase_of_mem (mem_univ b), card_univ, hcard8, K.card_neighborFinset_eq_degree] at h1
        have := K.degree_lt_card_verts b; omega
      have hB_adj : ∀ b ∈ B, ∀ w : W, b ≠ w → K.Adj b w := fun b hb w hbw => by
        have hsub : Finset.univ.erase b ⊆ K.neighborFinset b := fun t ht => by
          by_contra hna; have := hclosed b t (mem_erase.mp ht).1.symm ((K.mem_neighborFinset b t).not.mp hna)
          have hb5 : 5 ≤ K.degree b := by
            have hne : K.degree b ≠ 4 := fun h => (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨mem_univ b, h⟩)
            have := hK4 b; omega
          have := hK4 t; omega
        have heq := eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem (mem_univ b), card_univ, hcard8, K.card_neighborFinset_eq_degree, hB_univ b hb])
        exact (K.mem_neighborFinset b w).mp (heq ▸ mem_erase.mpr ⟨hbw.symm, mem_univ w⟩)
      have hAB_card : A.card + B.card = 8 := by
        have := card_sdiff_add_card_inter Finset.univ A; rw [univ_inter, card_univ, hcard8] at this; dsimp only [B]; omega
      have hcyc_list : ∀ (L : List W) (hlen : L.length = 8), L.Nodup →
          (∀ i : Fin 8, K.Adj (L[i.1]'(by rw [hlen]; omega)) (L[(i.1 + 1) % 8]'(by rw [hlen]; omega))) →
          Nonempty (CycleVec K 8) := fun L hlen hnd hadj => ⟨{
        hm := by decide
        f := fun i => L[i.1]'(by omega)
        inj := fun a b hab => Fin.ext (by have hget := List.nodup_iff_injective_getElem.mp hnd; have hb' : (fun i : Fin L.length => L[i]) ⟨a.1, by omega⟩ = (fun i : Fin L.length => L[i]) ⟨b.1, by omega⟩ := hab; simpa using congrArg Fin.val (hget hb'))
          -- (patched: nodup injectivity applied to hab)
        adj := hadj
      }⟩
      have hcyc_interleave : ∀ (P : List W), 2 ≤ P.length → P.length ≤ 7 → P.Nodup →
          (∀ i : ℕ, (hi : i + 1 < P.length) → K.Adj (P[i]'(by omega)) (P[i + 1]'(by omega))) →
          (∀ h0 : 0 < P.length, P[0]'h0 ∈ B) → (∀ hl : P.length - 1 < P.length, P[P.length - 1]'hl ∈ B) →
          ∀ (B' : Finset W), B' ⊆ B → (∀ b ∈ B', b ∉ P) → P.length + B'.card = 8 →
          Nonempty (CycleVec K 8) := by
        intro P hP2 hP6 hPnd hPadj hP0B hPlB B' hB'sub hB'disj hlen
        let Clist : List W := P ++ B'.toList
        have hC_len : Clist.length = 8 := by simp [Clist, hlen]
        have hC_nd : Clist.Nodup := List.nodup_append.mpr ⟨hPnd, Finset.nodup_toList B', fun x hx y hy hxy => by
          subst hxy; exact hB'disj x (Finset.mem_toList.mp hy) hx⟩
        have hB'_pos : 0 < B'.toList.length := by rw [Finset.length_toList]; omega
        refine hcyc_list Clist hC_len hC_nd fun i => ?_
        have hi8 := i.2
        by_cases h1 : i.1 + 1 < P.length
        · have hstep : (i.1 + 1) % 8 = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
          have hP' : i.1 < P.length := by omega
          simp only [Clist, List.getElem_append_left hP', List.getElem_append_left h1, hstep]
          exact hPadj i.1 h1
        · by_cases h2 : i.1 + 1 = P.length
          · have hstep : (i.1 + 1) % 8 = P.length := by rw [h2]; exact Nat.mod_eq_of_lt (by omega)
            have hP' : i.1 < P.length := by omega
            have hle_P : P.length ≤ P.length := le_refl _
            simp only [Clist, hstep, List.getElem_append_left hP', List.getElem_append_right hle_P, Nat.sub_self]
            have hb_mem : B'.toList[0]'hB'_pos ∈ B := hB'sub (Finset.mem_toList.mp (List.getElem_mem hB'_pos))
            have hne : P[i.1]'hP' ≠ B'.toList[0]'hB'_pos := fun h => hB'disj _ (Finset.mem_toList.mp (List.getElem_mem hB'_pos)) (h ▸ List.getElem_mem hP')
            have hlast : P[i.1]'hP' ∈ B := by have := hPlB (by omega); convert this using 2; omega
            exact hB_adj _ hlast _ hne
          · by_cases h3 : i.1 + 1 < 8
            · have hstep : (i.1 + 1) % 8 = i.1 + 1 := Nat.mod_eq_of_lt h3
              have hge1 : P.length ≤ i.1 := by omega
              have hge2 : P.length ≤ i.1 + 1 := by omega
              simp only [Clist, hstep, List.getElem_append_right hge1, List.getElem_append_right hge2]
              have hb1 : B'.toList[i.1 - P.length]'(by rw [Finset.length_toList]; omega) ∈ B :=
                hB'sub (Finset.mem_toList.mp (List.getElem_mem _))
              have hne : B'.toList[i.1 - P.length]'(by rw [Finset.length_toList]; omega) ≠
                  B'.toList[i.1 + 1 - P.length]'(by rw [Finset.length_toList]; omega) := fun h => by
                have := (List.nodup_iff_injective_getElem.mp (Finset.nodup_toList B'))
                  (a₁ := ⟨i.1 - P.length, by rw [Finset.length_toList]; omega⟩)
                  (a₂ := ⟨i.1 + 1 - P.length, by rw [Finset.length_toList]; omega⟩) h
                have := congrArg Fin.val this; dsimp at this; omega
              exact hB_adj _ hb1 _ hne
            · have hi7 : i.1 = 7 := by omega
              have hstep : (i.1 + 1) % 8 = 0 := by rw [hi7]
              have hge1 : P.length ≤ i.1 := by omega
              simp only [Clist, hstep, List.getElem_append_right hge1, List.getElem_append_left (by omega : 0 < P.length)]
              have hb1 : B'.toList[i.1 - P.length]'(by rw [Finset.length_toList]; omega) ∈ B :=
                hB'sub (Finset.mem_toList.mp (List.getElem_mem _))
              have hne : B'.toList[i.1 - P.length]'(by rw [Finset.length_toList]; omega) ≠ P[0]'(by omega) := fun h =>
                hB'disj _ (Finset.mem_toList.mp (List.getElem_mem (by rw [Finset.length_toList]; omega : i.1 - P.length < B'.toList.length))) (h ▸ List.getElem_mem (by omega : 0 < P.length))
              exact hB_adj _ hb1 _ hne
      have hAle3 := hK_le3; change A.card ≤ 3 at hAle3
      rcases (show A.card = 0 ∨ A.card = 1 ∨ A.card = 2 ∨ A.card = 3 by omega) with hA0 | hA1 | hA2 | hA3
      · have h5 : ∀ v : W, 5 ≤ K.degree v := fun v => by
          have hne : K.degree v ≠ 4 := fun h => by
            have hpos : 0 < (Finset.univ.filter (fun w : W => K.degree w = 4)).card := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h⟩⟩; change 0 < A.card at hpos; omega
          have := hK4 v; omega
        have ⟨C⟩ := exists_hamCycle_of_ore K (by omega) (fun u v _ _ => by have := h5 u; have := h5 v; omega)
        exact ⟨hcard8 ▸ C⟩
      · obtain ⟨a0, ha0_eq⟩ := card_eq_one.mp hA1
        have ha0 : a0 ∈ A := ha0_eq ▸ mem_singleton_self a0
        obtain ⟨b0, hb0, b1, hb1, hb01⟩ := one_lt_card.mp (by omega : 1 < B.card)
        have hne_a : ∀ b ∈ B, b ≠ a0 := fun b hb h => (mem_sdiff.mp hb).2 (h ▸ ha0)
        refine hcyc_interleave [b0, a0, b1] (by simp) (by simp)
          (by simp [hne_a b0 hb0, (hne_a b0 hb0).symm, hb01, hne_a b1 hb1, (hne_a b1 hb1).symm])
          (fun i hi => by
            have : i = 0 ∨ i = 1 := by simp at hi; omega
            rcases this with rfl | rfl
            · exact hB_adj b0 hb0 a0 (hne_a b0 hb0)
            · exact (hB_adj b1 hb1 a0 (hne_a b1 hb1)).symm)
          (fun _ => hb0) (fun _ => hb1) ((B.erase b0).erase b1)
          ((erase_subset _ _).trans (erase_subset _ _))
          (fun b hb => by
            have hbB := erase_subset _ _ (erase_subset _ _ hb)
            simp [hne_a b hbB, (mem_erase.mp (erase_subset _ _ hb)).1, (mem_erase.mp hb).1])
          (by rw [card_erase_of_mem (mem_erase.mpr ⟨hb01.symm, hb1⟩), card_erase_of_mem hb0]; have hB7 : B.card = 7 := (by omega); simp only [List.length_cons, List.length_nil]; omega)
      · obtain ⟨a0, ha0, a1, ha1, ha01⟩ := one_lt_card.mp (by omega : 1 < A.card)
        have hB6 : B.card = 6 := by omega
        obtain ⟨b0, hb0⟩ := card_pos.mp (by omega : 0 < B.card)
        obtain ⟨b1, hb1⟩ := card_pos.mp (by rw [card_erase_of_mem hb0, hB6]; omega : 0 < (B.erase b0).card)
        obtain ⟨b2, hb2⟩ := card_pos.mp (by rw [card_erase_of_mem hb1, card_erase_of_mem hb0, hB6]; omega : 0 < ((B.erase b0).erase b1).card)
        have hb1B := (mem_erase.mp hb1).2; have hb01 : b0 ≠ b1 := (mem_erase.mp hb1).1.symm
        have hb2B := (mem_erase.mp (mem_erase.mp hb2).2).2; have hb02 : b0 ≠ b2 := (mem_erase.mp (mem_erase.mp hb2).2).1.symm
        have hb12 : b1 ≠ b2 := (mem_erase.mp hb2).1.symm
        have hne_a : ∀ b ∈ B, b ≠ a0 ∧ b ≠ a1 := fun b hb => ⟨fun h => (mem_sdiff.mp hb).2 (h ▸ ha0), fun h => (mem_sdiff.mp hb).2 (h ▸ ha1)⟩
        refine hcyc_interleave [b0, a0, b1, a1, b2] (by simp) (by simp)
          (by simp [(hne_a b0 hb0).1, (hne_a b0 hb0).1.symm, hb01, (hne_a b0 hb0).2, (hne_a b0 hb0).2.symm, hb02, (hne_a b1 hb1B).1, (hne_a b1 hb1B).1.symm, ha01, hb12, (hne_a b2 hb2B).1, (hne_a b2 hb2B).1.symm, (hne_a b1 hb1B).2, (hne_a b1 hb1B).2.symm, (hne_a b2 hb2B).2, (hne_a b2 hb2B).2.symm])
          (fun i hi => by
            have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp at hi; omega
            rcases this with rfl | rfl | rfl | rfl
            · exact hB_adj b0 hb0 a0 (hne_a b0 hb0).1
            · exact (hB_adj b1 hb1B a0 (hne_a b1 hb1B).1).symm
            · exact hB_adj b1 hb1B a1 (hne_a b1 hb1B).2
            · exact (hB_adj b2 hb2B a1 (hne_a b2 hb2B).2).symm)
          (fun _ => hb0) (fun _ => hb2B) (((B.erase b0).erase b1).erase b2)
          ((erase_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _)))
          (fun b hb => by
            have hbB := erase_subset _ _ (erase_subset _ _ (erase_subset _ _ hb))
            simp [(hne_a b hbB).1, (hne_a b hbB).2, (mem_erase.mp (erase_subset _ _ (erase_subset _ _ hb))).1,
              (mem_erase.mp (erase_subset _ _ hb)).1, (mem_erase.mp hb).1])
          (by rw [card_erase_of_mem (mem_erase.mpr ⟨hb12.symm, mem_erase.mpr ⟨hb02.symm, hb2B⟩⟩),
              card_erase_of_mem (mem_erase.mpr ⟨hb01.symm, hb1B⟩), card_erase_of_mem hb0, hB6]; simp)
      · obtain ⟨a0, ha0⟩ := card_pos.mp (by omega : 0 < A.card)
        obtain ⟨a1, ha1, a2, ha2, ha12⟩ := one_lt_card.mp (by rw [card_erase_of_mem ha0, hA3]; omega : 1 < (A.erase a0).card)
        have ha1A := (mem_erase.mp ha1).2; have ha01 : a0 ≠ a1 := (mem_erase.mp ha1).1.symm
        have ha2A := (mem_erase.mp ha2).2; have ha02 : a0 ≠ a2 := (mem_erase.mp ha2).1.symm
        have hB5 : B.card = 5 := by omega
        obtain ⟨b0, hb0⟩ := card_pos.mp (by omega : 0 < B.card)
        obtain ⟨b1, hb1⟩ := card_pos.mp (by rw [card_erase_of_mem hb0, hB5]; omega : 0 < (B.erase b0).card)
        obtain ⟨b2, hb2⟩ := card_pos.mp (by rw [card_erase_of_mem hb1, card_erase_of_mem hb0, hB5]; omega : 0 < ((B.erase b0).erase b1).card)
        obtain ⟨b3, hb3⟩ := card_pos.mp (by rw [card_erase_of_mem hb2, card_erase_of_mem hb1, card_erase_of_mem hb0, hB5]; omega :
          0 < (((B.erase b0).erase b1).erase b2).card)
        have hb1B := (mem_erase.mp hb1).2; have hb01 : b0 ≠ b1 := (mem_erase.mp hb1).1.symm
        have hb2B := (mem_erase.mp (mem_erase.mp hb2).2).2; have hb02 : b0 ≠ b2 := (mem_erase.mp (mem_erase.mp hb2).2).1.symm
        have hb12 : b1 ≠ b2 := (mem_erase.mp hb2).1.symm
        have hb3B := (mem_erase.mp (mem_erase.mp (mem_erase.mp hb3).2).2).2
        have hb03 : b0 ≠ b3 := (mem_erase.mp (mem_erase.mp (mem_erase.mp hb3).2).2).1.symm
        have hb13 : b1 ≠ b3 := (mem_erase.mp (mem_erase.mp hb3).2).1.symm
        have hb23 : b2 ≠ b3 := (mem_erase.mp hb3).1.symm
        have hne_a : ∀ b ∈ B, b ≠ a0 ∧ b ≠ a1 ∧ b ≠ a2 := fun b hb =>
          ⟨fun h => (mem_sdiff.mp hb).2 (h ▸ ha0), fun h => (mem_sdiff.mp hb).2 (h ▸ ha1A), fun h => (mem_sdiff.mp hb).2 (h ▸ ha2A)⟩
        refine hcyc_interleave [b0, a0, b1, a1, b2, a2, b3] (by simp) (by simp)
          (by simp [(hne_a b0 hb0).1, (hne_a b0 hb0).2.1, (hne_a b0 hb0).2.2, hb01, hb02, hb03,
            (hne_a b1 hb1B).1, (hne_a b1 hb1B).1.symm, (hne_a b1 hb1B).2.1, (hne_a b1 hb1B).2.1.symm, (hne_a b1 hb1B).2.2, (hne_a b1 hb1B).2.2.symm, ha01, hb12, hb13,
            (hne_a b2 hb2B).1, (hne_a b2 hb2B).1.symm, (hne_a b2 hb2B).2.1, (hne_a b2 hb2B).2.1.symm, (hne_a b2 hb2B).2.2, (hne_a b2 hb2B).2.2.symm, ha02, ha12, hb23,
            (hne_a b3 hb3B).1, (hne_a b3 hb3B).1.symm, (hne_a b3 hb3B).2.1, (hne_a b3 hb3B).2.1.symm, (hne_a b3 hb3B).2.2, (hne_a b3 hb3B).2.2.symm])
          (fun i hi => by
            have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by simp at hi; omega
            rcases this with rfl | rfl | rfl | rfl | rfl | rfl
            · exact hB_adj b0 hb0 a0 (hne_a b0 hb0).1
            · exact (hB_adj b1 hb1B a0 (hne_a b1 hb1B).1).symm
            · exact hB_adj b1 hb1B a1 (hne_a b1 hb1B).2.1
            · exact (hB_adj b2 hb2B a1 (hne_a b2 hb2B).2.1).symm
            · exact hB_adj b2 hb2B a2 (hne_a b2 hb2B).2.2
            · exact (hB_adj b3 hb3B a2 (hne_a b3 hb3B).2.2).symm)
          (fun _ => hb0) (fun _ => hb3B)
          ((((B.erase b0).erase b1).erase b2).erase b3)
          ((erase_subset _ _).trans ((erase_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _))))
          (fun b hb => by
            have hbB := erase_subset _ _ (erase_subset _ _ (erase_subset _ _ (erase_subset _ _ hb)))
            simp [(hne_a b hbB).1, (hne_a b hbB).2.1, (hne_a b hbB).2.2,
              (mem_erase.mp (erase_subset _ _ (erase_subset _ _ (erase_subset _ _ hb)))).1,
              (mem_erase.mp (erase_subset _ _ (erase_subset _ _ hb))).1,
              (mem_erase.mp (erase_subset _ _ hb)).1, (mem_erase.mp hb).1])
          (by rw [card_erase_of_mem (mem_erase.mpr ⟨hb23.symm, mem_erase.mpr ⟨hb13.symm, mem_erase.mpr ⟨hb03.symm, hb3B⟩⟩⟩),
              card_erase_of_mem (mem_erase.mpr ⟨hb12.symm, mem_erase.mpr ⟨hb02.symm, hb2B⟩⟩),
              card_erase_of_mem (mem_erase.mpr ⟨hb01.symm, hb1B⟩), card_erase_of_mem hb0, hB5]; simp)
    · push Not at hclosed
      obtain ⟨u, v, huv, hnuv, hdeg_ge8⟩ := hclosed
      let K' : SimpleGraph W := {
        Adj := fun x y => K.Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)
        symm := ⟨fun {x y} h => by rcases h with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl h1.symm; exact Or.inr (Or.inr ⟨rfl, rfl⟩); exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        loopless := ⟨fun x h => by rcases h with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩; exact K.loopless.irrefl x h1; exact huv (h1.symm.trans h2); exact huv (h2.symm.trans h1)⟩
      }
      have hK'_deg : ∀ w : W, K.degree w ≤ K'.degree w := fun w => by
        rw [← K.card_neighborFinset_eq_degree, ← K'.card_neighborFinset_eq_degree]
        exact card_le_card fun t ht => (K'.mem_neighborFinset w t).mpr (Or.inl ((K.mem_neighborFinset w t).mp ht))
      have hK'4 : ∀ w : W, 4 ≤ K'.degree w := fun w => (hK4 w).trans (hK'_deg w)
      have hK'_le3 : (Finset.univ.filter (fun w : W => K'.degree w = 4)).card ≤ 3 :=
        (card_le_card fun w hw => mem_filter.mpr ⟨mem_univ w, by
          have := (mem_filter.mp hw).2; have := hK'_deg w; have := hK4 w; omega⟩).trans hK_le3
      have hK'_edge : K'.edgeFinset.card = K.edgeFinset.card + 1 := by
        have heq : K'.edgeFinset = insert s(u, v) K.edgeFinset := by
          ext e; induction e using Sym2.ind with
          | _ x y =>
            simp only [mem_insert, mem_edgeFinset, Sym2.eq_iff]
            exact ⟨fun h => by rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inr h; exact Or.inl (Or.inl ⟨rfl, rfl⟩); exact Or.inl (Or.inr ⟨rfl, rfl⟩),
              fun h => by rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | h; exact Or.inr (Or.inl ⟨rfl, rfl⟩); exact Or.inr (Or.inr ⟨rfl, rfl⟩); exact Or.inl h⟩
        rw [heq, card_insert_of_notMem (fun h => hnuv (K.mem_edgeFinset.mp h))]
      have hm' : 28 - K'.edgeFinset.card < m := by have := hbound K; have := hbound K'; omega
      obtain ⟨C⟩ := ih (28 - K'.edgeFinset.card) hm' K' (le_refl _) hK'4 hK'_le3
      by_cases hC_ok : ∀ i : Fin 8, K.Adj (C.f i) (C.f ⟨(i.1 + 1) % 8, Nat.mod_lt _ (by omega)⟩)
      · exact ⟨{ hm := C.hm, f := C.f, inj := C.inj, adj := hC_ok }⟩
      · push Not at hC_ok
        obtain ⟨i0, hi0⟩ := hC_ok
        let r : Fin 8 := ⟨(i0.1 + 1) % 8, Nat.mod_lt _ (by omega)⟩
        let R := C.rotate r
        have hP_adj : ∀ t : Fin 7, K.Adj (R.f ⟨t.1, by omega⟩) (R.f ⟨t.1 + 1, by omega⟩) := fun t => by
          have ht := t.2; have hadj := R.adj ⟨t.1, by omega⟩
          have hstep : (⟨(t.1 + 1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = ⟨t.1 + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
          rw [hstep] at hadj
          have hC_uv : (C.f i0 = u ∧ C.f r = v) ∨ (C.f i0 = v ∧ C.f r = u) := by
            rcases C.adj i0 with hK0 | ⟨h1', h2'⟩ | ⟨h1', h2'⟩; exact absurd hK0 hi0; exact Or.inl ⟨h1', h2'⟩; exact Or.inr ⟨h1', h2'⟩
          have hR0 : R.f 0 = C.f r := by dsimp [R, CycleVec.rotate]; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt r.2]
          have hR7 : R.f ⟨7, by decide⟩ = C.f i0 := by
            dsimp [R, CycleVec.rotate]; congr 1; apply Fin.ext; dsimp [r]; have := i0.2; omega
          rcases hadj with hK | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hK
          · exfalso; rcases hC_uv with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
            · have := congrArg Fin.val (R.inj (h1.trans (hc1.symm.trans hR7.symm))); dsimp at this; omega
            · have hA := congrArg Fin.val (R.inj (h1.trans (hc2.symm.trans hR0.symm)))
              have hB := congrArg Fin.val (R.inj (h2.trans (hc1.symm.trans hR7.symm))); dsimp at hA hB; omega
          · exfalso; rcases hC_uv with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
            · have hA := congrArg Fin.val (R.inj (h1.trans (hc2.symm.trans hR0.symm)))
              have hB := congrArg Fin.val (R.inj (h2.trans (hc1.symm.trans hR7.symm))); dsimp at hA hB; omega
            · have := congrArg Fin.val (R.inj (h1.trans (hc1.symm.trans hR7.symm))); dsimp at this; omega
        let P : PathVec K 7 := {
          f := fun t => R.f ⟨t.1, by omega⟩
          inj := fun a b hab => Fin.ext (by have := congrArg Fin.val (R.inj hab); dsimp at this; exact this)
          adj := fun t => hP_adj t
        }
        have hP0_uv : (P.f 0 = u ∧ P.f (Fin.last 7) = v) ∨ (P.f 0 = v ∧ P.f (Fin.last 7) = u) := by
          have hC_uv : (C.f i0 = u ∧ C.f r = v) ∨ (C.f i0 = v ∧ C.f r = u) := by
            rcases C.adj i0 with hK0 | ⟨h1', h2'⟩ | ⟨h1', h2'⟩; exact absurd hK0 hi0; exact Or.inl ⟨h1', h2'⟩; exact Or.inr ⟨h1', h2'⟩
          have hP0 : P.f 0 = C.f r := by dsimp [P, R, CycleVec.rotate]; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt r.2]
          have hPl : P.f (Fin.last 7) = C.f i0 := by
            dsimp [P, R, CycleVec.rotate, Fin.last]; congr 1
            apply Fin.ext; dsimp [r]; have := i0.2
            by_cases h7 : i0.1 = 7
            · rw [h7]
            · rw [show (i0.1 + 1) % 8 = i0.1 + 1 from Nat.mod_eq_of_lt (by omega), Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
          rw [hP0, hPl]; tauto
        have hdeg_sum : 8 ≤ K.degree (P.f 0) + K.degree (P.f (Fin.last 7)) := by
          rcases hP0_uv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> omega
        have hP_bij : Function.Bijective P.f := (Fintype.bijective_iff_injective_and_card P.f).mpr ⟨P.inj, by rw [Fintype.card_fin, hcard8]⟩
        obtain ⟨j, h0j, hj7⟩ := ore_pigeonhole_on_path K P (fun w _ => hP_bij.2 w) (fun w _ => hP_bij.2 w) hdeg_sum
        exact ⟨{
          hm := by decide
          f := fun i => if h : i.1 ≤ j.1 then P.f ⟨i.1, by have := i.2; have := j.2; omega⟩ else P.f ⟨7 + j.1 + 1 - i.1, by have := i.2; have := j.2; omega⟩
          inj := fun a b hab => by
            dsimp at hab
            by_cases ha : a.1 ≤ j.1 <;> by_cases hb : b.1 ≤ j.1
            · rw [dif_pos ha, dif_pos hb] at hab; exact Fin.ext (by have := congrArg Fin.val (P.inj hab); dsimp at this; exact this)
            · rw [dif_pos ha, dif_neg hb] at hab; have := congrArg Fin.val (P.inj hab); dsimp at this; omega
            · rw [dif_neg ha, dif_pos hb] at hab; have := congrArg Fin.val (P.inj hab); dsimp at this; omega
            · rw [dif_neg ha, dif_neg hb] at hab; have := congrArg Fin.val (P.inj hab); dsimp at this; omega
          adj := fun i => by
            dsimp
            by_cases hi : i.1 < j.1
            · have hmod : (i.1 + 1) % 8 = i.1 + 1 := Nat.mod_eq_of_lt (by have := i.2; omega)
              simp only [hmod]; rw [dif_pos (by omega), dif_pos (by omega)]
              exact P.adj ⟨i.1, by omega⟩
            · by_cases hij : i.1 = j.1
              · have hmod : (i.1 + 1) % 8 = j.1 + 1 := by rw [hij]; exact Nat.mod_eq_of_lt (by have := j.2; omega)
                simp only [hmod]; rw [dif_pos (by omega), dif_neg (by omega)]
                have heq : (⟨7 + j.1 + 1 - (j.1 + 1), by have := j.2; omega⟩ : Fin 8) = Fin.last 7 := Fin.ext (by simp [Fin.last])
                have hi_eq : i = j.castSucc := Fin.ext hij; rw [heq, hi_eq]; exact hj7
              · by_cases h7 : i.1 = 7
                · have hmod : (i.1 + 1) % 8 = 0 := by rw [h7]
                  simp only [hmod]; rw [dif_neg (by omega), dif_pos (Nat.zero_le _)]
                  have heq : (⟨7 + j.1 + 1 - i.1, by have := i.2; have := j.2; omega⟩ : Fin 8) = ⟨j.1 + 1, by have := j.2; omega⟩ := Fin.ext (by simp; omega)
                  rw [heq]; exact h0j.symm
                · have hmod : (i.1 + 1) % 8 = i.1 + 1 := Nat.mod_eq_of_lt (by have := i.2; omega)
                  simp only [hmod]; rw [dif_neg (by omega), dif_neg (by omega)]
                  have ha := P.adj ⟨7 + j.1 + 1 - (i.1 + 1), by have := i.2; have := j.2; omega⟩
                  convert ha.symm using 2 <;> exact Fin.ext (by simp [Fin.castSucc, Fin.succ]; try omega)
        }⟩

lemma conn_dom_deg5_8_le2 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hC8 : C.card = 8) (w0 : V) (hw0C : w0 ∈ C)
    (hdeg5 : ∀ v ∈ C, 5 ≤ (G.neighborFinset v ∩ C).card) :
    ∃ D ⊆ C, w0 ∈ D ∧ D.card ≤ 2 ∧ IsConnectedSet G D ∧ ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
  classical
  let N0 := G.neighborFinset w0 ∩ C
  let M0 := (C.erase w0) \ N0
  have hN0_sub : N0 ⊆ C.erase w0 := fun x hx =>
    mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset w0 x).mp (mem_inter.mp hx).1)).symm, (mem_inter.mp hx).2⟩
  have hN0_ge5 : 5 ≤ N0.card := hdeg5 w0 hw0C
  have hM0_le2 : M0.card ≤ 2 := by
    have h1 : M0.card = (C.erase w0).card - N0.card := by dsimp only [M0]; rw [card_sdiff_of_subset hN0_sub]
    have h2 : (C.erase w0).card = 7 := by rw [card_erase_of_mem hw0C, hC8]
    omega
  by_cases hM0e : M0 = ∅
  · refine ⟨{w0}, singleton_subset_iff.mpr hw0C, mem_singleton_self w0, by rw [card_singleton]; omega,
      isConnectedSet_singleton G w0, fun v hv => ?_⟩
    by_cases hvw : v = w0; exact Or.inl (by simp [hvw])
    have hvN : v ∈ N0 := by by_contra hnv; exact notMem_empty v (hM0e ▸ mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvw, hv⟩, hnv⟩)
    exact Or.inr ⟨w0, mem_singleton_self w0, (G.mem_neighborFinset w0 v).mp (mem_inter.mp hvN).1⟩
  · have hM0_ne : M0.Nonempty := nonempty_iff_ne_empty.mpr hM0e
    have hM0_sub : M0 ⊆ C := fun m hm => (mem_erase.mp (mem_sdiff.mp hm).1).2
    have hM_pos : 1 ≤ M0.card := card_pos.mpr hM0_ne
    have hN_eq : N0.card + M0.card = 7 := by
      have h1 := card_sdiff_add_card_inter (C.erase w0) N0
      rw [inter_comm, inter_eq_left.mpr hN0_sub, card_erase_of_mem hw0C, hC8] at h1; change M0.card + N0.card = 7 at h1; omega
    have hmiss_le : ∀ m ∈ M0, (N0.filter (fun a => ¬ G.Adj a m)).card ≤ 1 := fun m hm => by
      have hsubN : G.neighborFinset m ∩ C ⊆ M0.erase m ∪ G.neighborFinset m ∩ N0 := fun t ht => by
        have htC := (mem_inter.mp ht).2; have hmt := (G.mem_neighborFinset m t).mp (mem_inter.mp ht).1
        by_cases htw : t = w0
        · rcases htw.symm with rfl; exact absurd ((G.mem_neighborFinset w0 m).mpr hmt.symm) (fun h => (mem_sdiff.mp hm).2 (mem_inter.mpr ⟨h, hM0_sub hm⟩))
        · by_cases htN : t ∈ N0
          · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htN⟩)
          · exact mem_union_left _ (mem_erase.mpr ⟨hmt.ne.symm, mem_sdiff.mpr ⟨mem_erase.mpr ⟨htw, htC⟩, htN⟩⟩)
      have h2 := (card_le_card hsubN).trans (card_union_le _ _); rw [card_erase_of_mem hm] at h2
      have := hdeg5 m (hM0_sub hm)
      have h3 := card_filter_add_card_filter_not (fun a => G.Adj a m) (s := N0)
      have h4 : G.neighborFinset m ∩ N0 = N0.filter (fun a => G.Adj a m) := by
        ext a; simp only [mem_inter, mem_filter, G.mem_neighborFinset]; exact ⟨fun ⟨h1', h2'⟩ => ⟨h2', h1'.symm⟩, fun ⟨h1', h2'⟩ => ⟨h2'.symm, h1'⟩⟩
      have hM_pos : 1 ≤ M0.card := card_pos.mpr hM0_ne; rw [h4] at h2; omega
    obtain ⟨a, haN, ha0⟩ := exists_single_avg G N0 M0 (r := 1) (m := 0) hmiss_le (by omega)
    have ha_dom : ∀ m ∈ M0, G.Adj a m := fun m hm => by
      by_contra hna; have hpos : 0 < (M0.filter (fun t => ¬ G.Adj a t)).card := card_pos.mpr ⟨m, mem_filter.mpr ⟨hm, hna⟩⟩; omega
    refine ⟨{w0, a}, insert_subset hw0C (singleton_subset_iff.mpr ((inter_subset_right : N0 ⊆ C) haN)),
      mem_insert_self _ _, card_insert_le _ _ |>.trans (by rw [card_singleton]),
      isConnectedSet_pair_s6 G ((G.mem_neighborFinset w0 a).mp (mem_inter.mp haN).1), fun v hv => ?_⟩
    by_cases hvw : v = w0; exact Or.inl (by simp [hvw])
    by_cases hvN : v ∈ N0; exact Or.inr ⟨w0, mem_insert_self _ _, (G.mem_neighborFinset w0 v).mp (mem_inter.mp hvN).1⟩
    exact Or.inr ⟨a, mem_insert_of_mem (mem_singleton_self a), ha_dom v (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvw, hv⟩, hvN⟩)⟩

lemma conn_dom_10_le4_of_nz_nu (G : SimpleGraph V) [DecidableRel G.Adj]
    (C nz nu : Finset V) (hC10 : C.card = 10)
    (hCconn : (G.induce (C : Set V)).Connected)
    (hnzC : nz ⊆ C) (hnuC : nu ⊆ C) (hnz_ne : nz.Nonempty) (hnu_ne : nu.Nonempty)
    (hdegC : ∀ v ∈ C, 6 ≤ (G.neighborFinset v ∩ C).card + (if v ∈ nz then 1 else 0) + (if v ∈ nu then 1 else 0)) :
    ∃ D ⊆ C, D.card ≤ 4 ∧ IsConnectedSet G D ∧ (D ∩ nz).Nonempty ∧ (D ∩ nu).Nonempty ∧
      ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
  classical
  have hdeg4 : ∀ v ∈ C, 4 ≤ (G.neighborFinset v ∩ C).card := fun v hv => by
    have := hdegC v hv; split_ifs at this <;> omega
  by_cases h_int : (nz ∩ nu).Nonempty
  · obtain ⟨w0, hw0⟩ := h_int
    have hw0z := (mem_inter.mp hw0).1; have hw0u := (mem_inter.mp hw0).2; have hw0C := hnzC hw0z
    by_cases hw05 : 5 ≤ (G.neighborFinset w0 ∩ C).card
    · obtain ⟨D, hDC, hw0D, hDc, hDconn, hDdom⟩ := conn_dom_deg5_10_12 G C hCconn w0 hw0C (by omega) (by omega) hdeg4 hw05
      exact ⟨D, hDC, by omega, hDconn, ⟨w0, mem_inter.mpr ⟨hw0D, hw0z⟩⟩, ⟨w0, mem_inter.mpr ⟨hw0D, hw0u⟩⟩, hDdom⟩
    · let N0 := G.neighborFinset w0 ∩ C
      let M0 := (C.erase w0) \ N0
      have hN0_sub : N0 ⊆ C.erase w0 := fun x hx =>
        mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset w0 x).mp (mem_inter.mp hx).1)).symm, (mem_inter.mp hx).2⟩
      have hN4 : N0.card = 4 := by dsimp only [N0] at *; have := hdeg4 w0 hw0C; omega
      have hM5 : M0.card = 5 := by
        have h1 : M0.card = (C.erase w0).card - N0.card := by dsimp only [M0]; rw [card_sdiff_of_subset hN0_sub]
        rw [card_erase_of_mem hw0C, hC10, hN4] at h1; exact h1
      have hN0_cov : ∀ a ∈ N0, G.Adj w0 a := fun a ha => (G.mem_neighborFinset w0 a).mp (mem_inter.mp ha).1
      have hM0_sub_C : M0 ⊆ C := fun m hm => (mem_erase.mp (mem_sdiff.mp hm).1).2
      have hpart_C : ∀ v ∈ C, v = w0 ∨ v ∈ N0 ∨ v ∈ M0 := fun v hv => by
        by_cases hvw : v = w0; exact Or.inl hvw
        by_cases hvN : v ∈ N0; exact Or.inr (Or.inl hvN)
        exact Or.inr (Or.inr (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvw, hv⟩, hvN⟩))
      have hfinish : ∀ D ⊆ C, w0 ∈ D → IsConnectedSet G D → (∀ v ∈ insert w0 N0, v ∈ D ∨ ∃ d ∈ D, G.Adj d v) →
          (∃ covM ⊆ M0, D.card + (M0.card - covM.card) ≤ 4 ∧ ∀ m ∈ covM, m ∈ D ∨ ∃ d ∈ D, G.Adj d m) →
          ∃ D' ⊆ C, D'.card ≤ 4 ∧ IsConnectedSet G D' ∧ (D' ∩ nz).Nonempty ∧ (D' ∩ nu).Nonempty ∧
            ∀ v ∈ C, v ∈ D' ∨ ∃ d ∈ D', G.Adj d v := by
        intro D hDC hw0D hDconn hDN ⟨covM, hcovM_sub, hbud, hcovM⟩
        have hU_sub : C.filter (fun v => v ∉ D ∧ ∀ d ∈ D, ¬ G.Adj d v) ⊆ M0 \ covM := fun v hv => by
          have hvC := (mem_filter.mp hv).1; have hvND := (mem_filter.mp hv).2.1; have hvNo := (mem_filter.mp hv).2.2
          rcases hpart_C v hvC with rfl | hvN | hvM
          · exact absurd hw0D hvND
          · exfalso; rcases hDN v (mem_insert_of_mem hvN) with h | ⟨d, hdD, hdv⟩; exact hvND h; exact hvNo d hdD hdv
          · refine mem_sdiff.mpr ⟨hvM, fun hmc => ?_⟩
            rcases hcovM v hmc with h | ⟨d, hdD, hdv⟩; exact hvND h; exact hvNo d hdD hdv
        have hU_le : (C.filter (fun v => v ∉ D ∧ ∀ d ∈ D, ¬ G.Adj d v)).card ≤ (M0 \ covM).card := card_le_card hU_sub
        obtain ⟨D', hD'C, hDD', hD'c, hD'conn, hD'dom⟩ := extend_cds_sub_s6 G C hCconn w0 hw0C (M0 \ covM).card D hDC hw0D hDconn hU_le
        have hsd : (M0 \ covM).card = M0.card - covM.card := by rw [card_sdiff_of_subset hcovM_sub]
        have hw0D' : w0 ∈ D' := hDD' hw0D
        exact ⟨D', hD'C, by omega, hD'conn, ⟨w0, mem_inter.mpr ⟨hw0D', hw0z⟩⟩, ⟨w0, mem_inter.mpr ⟨hw0D', hw0u⟩⟩, hD'dom⟩
      let Sreach := M0.filter (fun m => ∃ a ∈ N0, G.Adj a m)
      by_cases hc1 : ∃ a ∈ N0, 3 ≤ (G.neighborFinset a ∩ M0).card
      · obtain ⟨a, haN, ha3⟩ := hc1
        have hDconn := isConnectedSet_pair_s6 G (hN0_cov a haN)
        exact hfinish {w0, a} (insert_subset hw0C (singleton_subset_iff.mpr (inter_subset_right haN))) (mem_insert_self _ _)
          hDconn (fun v hv => by
            rcases mem_insert.mp hv with rfl | hv'; exact Or.inl (mem_insert_self _ _)
            exact Or.inr ⟨w0, mem_insert_self _ _, hN0_cov v hv'⟩)
          ⟨G.neighborFinset a ∩ M0, inter_subset_right,
            by have := card_insert_le w0 ({a} : Finset V); rw [card_singleton] at this; omega,
            fun m hm => Or.inr ⟨a, mem_insert_of_mem (mem_singleton_self a), (G.mem_neighborFinset a m).mp (mem_inter.mp hm).1⟩⟩
      · push Not at hc1
        by_cases hc3 : ∃ x ∈ Sreach, 3 ≤ (G.neighborFinset x ∩ M0).card
        · obtain ⟨x, hxS, hx3⟩ := hc3
          have hxM := (mem_filter.mp hxS).1; obtain ⟨a, haN, hax⟩ := (mem_filter.mp hxS).2
          have hDconn : IsConnectedSet G ({w0, a, x} : Finset V) := by
            have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_pair_s6 G (hN0_cov a haN)) (mem_insert_of_mem (mem_singleton_self a)) hax.symm
            convert h1 using 1; ext t; simp only [mem_insert, mem_singleton]; tauto
          exact hfinish {w0, a, x} (insert_subset hw0C (insert_subset (inter_subset_right haN) (singleton_subset_iff.mpr (hM0_sub_C hxM))))
            (by simp) hDconn (fun v hv => by
              rcases mem_insert.mp hv with rfl | hv'; exact Or.inl (by simp)
              exact Or.inr ⟨w0, by simp, hN0_cov v hv'⟩)
            ⟨insert x (G.neighborFinset x ∩ M0), insert_subset hxM inter_subset_right,
              by have h1 := card_insert_le w0 ({a, x} : Finset V); have h2 := card_insert_le a ({x} : Finset V); rw [card_singleton] at h2
                 have hxn : x ∉ G.neighborFinset x ∩ M0 := fun h => G.irrefl ((G.mem_neighborFinset x x).mp (mem_inter.mp h).1)
                 rw [card_insert_of_notMem hxn]; omega,
              fun m hm => by
                rcases mem_insert.mp hm with rfl | hm'; exact Or.inl (by simp)
                exact Or.inr ⟨x, by simp, (G.mem_neighborFinset x m).mp (mem_inter.mp hm').1⟩⟩
        · push Not at hc3
          by_cases hfar : (M0 \ Sreach).Nonempty
          · obtain ⟨y, hy⟩ := hfar
            have hyM := (mem_sdiff.mp hy).1; have hynS := (mem_sdiff.mp hy).2
            have hy_degM4 : (G.neighborFinset y ∩ M0).card = 4 := by
              have hsub : G.neighborFinset y ∩ C ⊆ G.neighborFinset y ∩ M0 := fun t ht => by
                have htC := (mem_inter.mp ht).2; have hyt := (G.mem_neighborFinset y t).mp (mem_inter.mp ht).1
                rcases hpart_C t htC with hrf | htN | htM
                · rcases hrf.symm with rfl; exfalso; exact (mem_sdiff.mp hyM).2 (mem_inter.mpr ⟨(G.mem_neighborFinset w0 y).mpr hyt.symm, hM0_sub_C hyM⟩)
                · exfalso; exact hynS (mem_filter.mpr ⟨hyM, t, htN, hyt.symm⟩)
                · exact mem_inter.mpr ⟨(mem_inter.mp ht).1, htM⟩
              have h1 := card_le_card hsub; have := hdeg4 y (hM0_sub_C hyM)
              have hsub2 : G.neighborFinset y ∩ M0 ⊆ M0.erase y := fun t ht =>
                mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset y t).mp (mem_inter.mp ht).1)).symm, (mem_inter.mp ht).2⟩
              have h2 := card_le_card hsub2; rw [card_erase_of_mem hyM, hM5] at h2; omega
            have hy_eq : G.neighborFinset y ∩ M0 = M0.erase y := eq_of_subset_of_card_le
              (fun t ht => mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset y t).mp (mem_inter.mp ht).1)).symm, (mem_inter.mp ht).2⟩)
              (by rw [card_erase_of_mem hyM, hM5, hy_degM4])
            obtain ⟨x, hxS⟩ : Sreach.Nonempty := by
              obtain ⟨p⟩ := hCconn ⟨y, hM0_sub_C hyM⟩ ⟨w0, hw0C⟩
              -- Easier: exists_edge_leaving_sub_s6 on C \ insert w0 N0? No, S = insert w0 N0 ∪ (Sreach)!
              -- Actually exists_edge_leaving_sub_s6 on M0 \ Sreach -> wait: C \ (M0 \ Sreach) = insert w0 N0 ∪ Sreach!
              have hsubS : M0 \ Sreach ⊆ C := fun t ht => hM0_sub_C (mem_sdiff.mp ht).1
              have hy_in : y ∈ M0 \ Sreach := mem_sdiff.mpr ⟨hyM, hynS⟩
              have hw0_nin : w0 ∉ M0 \ Sreach := fun h => (mem_erase.mp (mem_sdiff.mp (mem_sdiff.mp h).1).1).1 rfl
              obtain ⟨y', hy', x, hxC, hxn, hy'x⟩ := exists_edge_leaving_sub_s6 G C (M0 \ Sreach) hCconn hsubS hy_in hw0C hw0_nin
              have hy'M := (mem_sdiff.mp hy').1; have hy'nS := (mem_sdiff.mp hy').2
              have hxM : x ∈ M0 := by
                rcases hpart_C x hxC with hrf | hxN | hxM
                · rcases hrf.symm with rfl; exfalso; exact (mem_sdiff.mp hy'M).2 (mem_inter.mpr ⟨(G.mem_neighborFinset w0 y').mpr hy'x.symm, hM0_sub_C hy'M⟩)
                · exfalso; exact hy'nS (mem_filter.mpr ⟨hy'M, x, hxN, hy'x.symm⟩)
                · exact hxM
              have hxS : x ∈ Sreach := by by_contra hnx; exact hxn (mem_sdiff.mpr ⟨hxM, hnx⟩)
              exact ⟨x, hxS⟩
            -- Wait: if y hits ALL 4 of M0.erase y, and x ∈ Sreach (⊆ M0.erase y!), then y ~ x!
            have hxM := (mem_filter.mp hxS).1; obtain ⟨a, haN, hax⟩ := (mem_filter.mp hxS).2
            have hxy : x ≠ y := fun h => hynS (h ▸ hxS)
            have hyx : G.Adj y x := (G.mem_neighborFinset y x).mp (mem_inter.mp (hy_eq ▸ mem_erase.mpr ⟨hxy, hxM⟩)).1
            have hDconn : IsConnectedSet G ({w0, a, x, y} : Finset V) := by
              have h1 := isConnectedSet_insert_of_adj G
                (isConnectedSet_insert_of_adj G (isConnectedSet_pair_s6 G (hN0_cov a haN))
                  (mem_insert_of_mem (mem_singleton_self a)) hax.symm)
                (mem_insert_self x _) hyx
              convert h1 using 1; ext t; simp only [mem_insert, mem_singleton]; tauto
            exact hfinish {w0, a, x, y}
              (insert_subset hw0C (insert_subset (inter_subset_right haN) (insert_subset (hM0_sub_C hxM) (singleton_subset_iff.mpr (hM0_sub_C hyM)))))
              (by simp) hDconn
              (fun v hv => by rcases mem_insert.mp hv with rfl | hv'; exact Or.inl (by simp); exact Or.inr ⟨w0, by simp, hN0_cov v hv'⟩)
              ⟨M0, subset_refl _, by
                have h1 := card_insert_le w0 ({a, x, y} : Finset V); have h2 := card_insert_le a ({x, y} : Finset V)
                have h3 := card_insert_le x ({y} : Finset V); simp at h3; omega,
                fun m hm => by
                  by_cases hmy : m = y; exact Or.inl (by simp [hmy])
                  exact Or.inr ⟨y, by simp, (G.mem_neighborFinset y m).mp (mem_inter.mp (hy_eq ▸ mem_erase.mpr ⟨hmy, hm⟩)).1⟩⟩
          · push Not at hfar
            exfalso
            have hS_eq : Sreach = M0 := eq_of_subset_of_card_le (filter_subset _ _) (by
              have h1' := card_sdiff_of_subset (filter_subset (fun m => ∃ a ∈ N0, G.Adj a m) M0); rw [hfar, card_empty] at h1'
              have h2' := card_le_card (filter_subset (fun m => ∃ a ∈ N0, G.Adj a m) M0); change Sreach.card ≤ M0.card at h2'; change 0 = M0.card - Sreach.card at h1'; omega)
            have hm_degN2 : ∀ m ∈ M0, 2 ≤ (G.neighborFinset m ∩ N0).card := fun m hm => by
              have hmM_le2 : (G.neighborFinset m ∩ M0).card ≤ 2 := by have := hc3 m (hS_eq ▸ hm); omega
              have hsub : G.neighborFinset m ∩ C ⊆ (G.neighborFinset m ∩ M0) ∪ (G.neighborFinset m ∩ N0) := fun t ht => by
                have htC := (mem_inter.mp ht).2; have hmt := (G.mem_neighborFinset m t).mp (mem_inter.mp ht).1
                rcases hpart_C t htC with hrf | htN | htM
                · rcases hrf.symm with rfl; exfalso; exact (mem_sdiff.mp hm).2 (mem_inter.mpr ⟨(G.mem_neighborFinset w0 m).mpr hmt.symm, hM0_sub_C hm⟩)
                · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htN⟩)
                · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htM⟩)
              have h1 := (card_le_card hsub).trans (card_union_le _ _); have := hdeg4 m (hM0_sub_C hm); omega
            have h1 : 10 ≤ ∑ m ∈ M0, (G.neighborFinset m ∩ N0).card := by
              calc 10 = ∑ _m ∈ M0, 2 := by simp [hM5]
                _ ≤ ∑ m ∈ M0, (G.neighborFinset m ∩ N0).card := sum_le_sum fun m hm => hm_degN2 m hm
            have h2 : ∑ a ∈ N0, (G.neighborFinset a ∩ M0).card ≤ 8 := by
              calc ∑ a ∈ N0, (G.neighborFinset a ∩ M0).card ≤ ∑ _a ∈ N0, 2 := sum_le_sum fun a ha => by have := hc1 a ha; omega
                _ = 8 := by simp [hN4]
            have h_eq := card_bipartite_eq_s6 G M0 N0
            omega
  · rw [not_nonempty_iff_eq_empty] at h_int
    have hdeg5 : ∀ v ∈ C, 5 ≤ (G.neighborFinset v ∩ C).card := fun v hv => by
      have := hdegC v hv
      by_cases hz : v ∈ nz <;> by_cases hu : v ∈ nu
      · exact absurd (mem_inter.mpr ⟨hz, hu⟩) (h_int ▸ notMem_empty v)
      · simp [hz, hu] at this; omega
      · simp [hz, hu] at this; omega
      · simp [hz, hu] at this; omega
    obtain ⟨x, hx⟩ := hnz_ne; obtain ⟨y, hy⟩ := hnu_ne
    have hxC := hnzC hx; have hyC := hnuC hy
    obtain ⟨D0, hD0C, hxD0, hD0c, hD0conn, hD0dom⟩ :=
      conn_dom_deg5_10_12 G C hCconn x hxC (by omega) (by omega) (fun v hv => by have := hdeg5 v hv; omega) (hdeg5 x hxC)
    by_cases hyD0 : y ∈ D0
    · exact ⟨D0, hD0C, by omega, hD0conn, ⟨x, mem_inter.mpr ⟨hxD0, hx⟩⟩, ⟨y, mem_inter.mpr ⟨hyD0, hy⟩⟩, hD0dom⟩
    · rcases hD0dom y hyC with h | ⟨d, hd, hdy⟩
      · exact absurd h hyD0
      · exact ⟨insert y D0, insert_subset hyC hD0C, (card_insert_le y D0).trans (by omega),
          isConnectedSet_insert_of_adj G hD0conn hd hdy.symm,
          ⟨x, mem_inter.mpr ⟨mem_insert_of_mem hxD0, hx⟩⟩,
          ⟨y, mem_inter.mpr ⟨mem_insert_self y D0, hy⟩⟩,
          fun v hv => by rcases hD0dom v hv with h1 | ⟨d', hd', hd'v⟩; exact Or.inl (mem_insert_of_mem h1); exact Or.inr ⟨d', mem_insert_of_mem hd', hd'v⟩⟩

lemma exists_hamCycle_12_or_cut_deg5 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard12 : Fintype.card W = 12)
    (hmin5 : ∀ v : W, 5 ≤ H.degree v)
    (hle5 : (Finset.univ.filter (fun v : W => H.degree v = 5)).card ≤ 5) :
    Nonempty (CycleVec H 12) ∨
    ∃ (A5 B11 B6 : Finset W), A5 = Finset.univ.filter (fun v : W => H.degree v = 5) ∧
      A5.card = 5 ∧ 1 ≤ B11.card ∧ B11.card ≤ 5 ∧ B11.card ≠ 4 ∧ B6.card = 7 - B11.card ∧
      Disjoint A5 B11 ∧ Disjoint A5 B6 ∧ Disjoint B11 B6 ∧ A5 ∪ B11 ∪ B6 = Finset.univ ∧
      (∀ b ∈ B6, ∀ b' ∈ B11 ∪ B6, b ≠ b' → H.Adj b b') ∧
      (∀ b ∈ B11, ∀ a ∈ A5, H.Adj b a) ∧
      (∀ a ∈ A5, ∀ b ∈ B6, ¬ H.Adj a b) := by
  classical
  have hbound : ∀ K : SimpleGraph W, [DecidableRel K.Adj] → K.edgeFinset.card ≤ 66 := fun K _ => by
    have hsum := K.sum_degrees_eq_twice_card_edges
    have hle : ∑ v : W, K.degree v ≤ 132 := by
      calc _ ≤ ∑ _v : W, 11 := sum_le_sum fun v _ => by have := K.degree_lt_card_verts v; omega
        _ = 132 := by simp [hcard12]
    have h2 : 2 * K.edgeFinset.card = ∑ v : W, K.degree v := by convert hsum.symm
    omega
  have hclosed_fn : ∀ (K : SimpleGraph W) [DecidableRel K.Adj],
      (∀ v : W, 5 ≤ K.degree v) → (Finset.univ.filter (fun v : W => K.degree v = 5)).card ≤ 5 →
      (∀ u v : W, u ≠ v → ¬ K.Adj u v → K.degree u + K.degree v ≤ 11) →
      Nonempty (CycleVec K 12) ∨
      ∃ (A5 B11 B6 : Finset W), A5 = Finset.univ.filter (fun v : W => K.degree v = 5) ∧
        A5.card = 5 ∧ 1 ≤ B11.card ∧ B11.card ≤ 5 ∧ B11.card ≠ 4 ∧ B6.card = 7 - B11.card ∧
        Disjoint A5 B11 ∧ Disjoint A5 B6 ∧ Disjoint B11 B6 ∧ A5 ∪ B11 ∪ B6 = Finset.univ ∧
        (∀ b ∈ B6, ∀ b' ∈ B11 ∪ B6, b ≠ b' → K.Adj b b') ∧
        (∀ b ∈ B11, ∀ a ∈ A5, K.Adj b a) ∧
        (∀ a ∈ A5, ∀ b ∈ B6, ¬ K.Adj a b) := by
    intro K _ hK5 hK_le5 hclosed
    let A := Finset.univ.filter (fun v : W => K.degree v = 5)
    let B := Finset.univ \ A
    have hAB : A.card + B.card = 12 := by
      have := card_sdiff_add_card_inter Finset.univ A; rw [univ_inter, card_univ, hcard12] at this; dsimp only [B]; omega
    have hB_ge6 : ∀ b ∈ B, 6 ≤ K.degree b := fun b hb => by
      have hne : K.degree b ≠ 5 := fun h => (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨mem_univ b, h⟩)
      have := hK5 b; omega
    have hB_clique : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → K.Adj x y := fun x hx y hy hxy => by
      by_contra hna; have := hclosed x y hxy hna; have := hB_ge6 x hx; have := hB_ge6 y hy; omega
    let B11 := B.filter (fun b => 7 ≤ K.degree b)
    let B6 := B \ B11
    have hB11_univ : ∀ b ∈ B11, K.degree b = 11 := fun b hb => by
      have hb7 := (mem_filter.mp hb).2
      have hsub : Finset.univ.erase b ⊆ K.neighborFinset b := fun w hw => by
        by_contra hna; have := hclosed b w (mem_erase.mp hw).1.symm ((K.mem_neighborFinset b w).not.mp hna)
        have := hK5 w; omega
      have h1 := card_le_card hsub; rw [card_erase_of_mem (mem_univ b), card_univ, hcard12, K.card_neighborFinset_eq_degree] at h1
      have := K.degree_lt_card_verts b; omega
    have hB11_adj : ∀ b ∈ B11, ∀ w : W, b ≠ w → K.Adj b w := fun b hb w hbw => by
      have hsub : Finset.univ.erase b ⊆ K.neighborFinset b := fun t ht => by
        by_contra hna; have := hclosed b t (mem_erase.mp ht).1.symm ((K.mem_neighborFinset b t).not.mp hna)
        have hb7 := (mem_filter.mp hb).2; have := hK5 t; omega
      have heq := eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem (mem_univ b), card_univ, hcard12, K.card_neighborFinset_eq_degree, hB11_univ b hb])
      exact (K.mem_neighborFinset b w).mp (heq ▸ mem_erase.mpr ⟨hbw.symm, mem_univ w⟩)
    have hB6_deg : ∀ b ∈ B6, K.degree b = 6 := fun b hb => by
      have h1 := hB_ge6 b (mem_sdiff.mp hb).1
      have h2 : ¬ (7 ≤ K.degree b) := fun h => (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨(mem_sdiff.mp hb).1, h⟩)
      omega
    have hB6_noA : ∀ a ∈ A, ∀ b ∈ B6, ¬ K.Adj a b := fun a ha b hb hab => by
      have hsub : B.erase b ⊆ K.neighborFinset b := fun t ht =>
        (K.mem_neighborFinset b t).mpr (hB_clique b (mem_sdiff.mp hb).1 t (erase_subset _ _ ht) (mem_erase.mp ht).1.symm)
      have ha_in : a ∈ K.neighborFinset b := (K.mem_neighborFinset b a).mpr hab.symm
      have ha_nB : a ∉ B.erase b := fun h => (mem_sdiff.mp (erase_subset _ _ h)).2 ha
      have h1 := card_le_card (insert_subset ha_in hsub)
      rw [card_insert_of_notMem ha_nB, card_erase_of_mem (mem_sdiff.mp hb).1, K.card_neighborFinset_eq_degree, hB6_deg b hb] at h1
      -- Wait: if B.card = 7, B.erase b has 6 -> 7 <= 6! What if B.card >= 8? Then B.erase b ALREADY has >= 7 -> 7 <= 6!
      have hA_le5 : A.card ≤ 5 := hK_le5; have hB_ge7 : 7 ≤ B.card := by omega
      omega
    have hcyc_list : ∀ (L : List W) (hlen : L.length = 12), L.Nodup →
        (∀ i : Fin 12, K.Adj (L[i.1]'(by rw [hlen]; omega)) (L[(i.1 + 1) % 12]'(by rw [hlen]; omega))) →
        Nonempty (CycleVec K 12) := fun L hlen hnd hadj => ⟨{
      hm := by decide
      f := fun i => L[i.1]'(by omega)
      inj := fun a b hab => Fin.ext (by have hget := List.nodup_iff_injective_getElem.mp hnd; have hb' : (fun i : Fin L.length => L[i]) ⟨a.1, by omega⟩ = (fun i : Fin L.length => L[i]) ⟨b.1, by omega⟩ := hab; simpa using congrArg Fin.val (hget hb'))
        -- (patched: nodup injectivity applied to hab)
      adj := hadj
    }⟩
    have hcyc_tailB : ∀ (P : List W), 2 ≤ P.length → P.length ≤ 11 → P.Nodup →
        (∀ i : ℕ, (hi : i + 1 < P.length) → K.Adj (P[i]'(by omega)) (P[i + 1]'(by omega))) →
        (∀ h0 : 0 < P.length, P[0]'h0 ∈ B11) → (∀ hl : P.length - 1 < P.length, P[P.length - 1]'hl ∈ B) →
        ∀ (B' : Finset W), B' ⊆ B → (∀ b ∈ B', b ∉ P) → P.length + B'.card = 12 →
        Nonempty (CycleVec K 12) := by
      intro P hP2 hP11 hPnd hPadj hP0 hPl B' hB'sub hB'disj hlen
      let Clist : List W := P ++ B'.toList
      have hC_len : Clist.length = 12 := by simp [Clist, hlen]
      have hC_nd : Clist.Nodup := List.nodup_append.mpr ⟨hPnd, Finset.nodup_toList B', fun x hx y hy hxy => by
        subst hxy; exact hB'disj x (Finset.mem_toList.mp hy) hx⟩
      have hB'_pos : 0 < B'.toList.length := by rw [Finset.length_toList]; omega
      refine hcyc_list Clist hC_len hC_nd fun i => ?_
      have hi12 := i.2
      by_cases h1 : i.1 + 1 < P.length
      · have hstep : (i.1 + 1) % 12 = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
        have hP' : i.1 < P.length := by omega
        simp only [Clist, List.getElem_append_left hP', List.getElem_append_left h1, hstep]; exact hPadj i.1 h1
      · by_cases h2 : i.1 + 1 = P.length
        · have hstep : (i.1 + 1) % 12 = P.length := by rw [h2]; exact Nat.mod_eq_of_lt (by omega)
          have hP' : i.1 < P.length := by omega
          simp only [Clist, hstep, List.getElem_append_left hP', List.getElem_append_right (le_refl P.length), Nat.sub_self]
          have hb_mem := hB'sub (Finset.mem_toList.mp (List.getElem_mem hB'_pos))
          have hne : P[i.1]'hP' ≠ B'.toList[0]'hB'_pos := fun h => hB'disj _ (Finset.mem_toList.mp (List.getElem_mem hB'_pos)) (h ▸ List.getElem_mem hP')
          have hlast : P[i.1]'hP' ∈ B := by have := hPl (by omega); convert this using 2; omega
          exact hB_clique _ hlast _ hb_mem hne
        · by_cases h3 : i.1 + 1 < 12
          · have hstep : (i.1 + 1) % 12 = i.1 + 1 := Nat.mod_eq_of_lt h3
            simp only [Clist, hstep, List.getElem_append_right (by omega : P.length ≤ i.1), List.getElem_append_right (by omega : P.length ≤ i.1 + 1)]
            have hb1 := hB'sub (Finset.mem_toList.mp (List.getElem_mem (by rw [Finset.length_toList]; omega : i.1 - P.length < B'.toList.length)))
            have hb2 := hB'sub (Finset.mem_toList.mp (List.getElem_mem (by rw [Finset.length_toList]; omega : i.1 + 1 - P.length < B'.toList.length)))
            have hne : B'.toList[i.1 - P.length]'(by rw [Finset.length_toList]; omega) ≠
                B'.toList[i.1 + 1 - P.length]'(by rw [Finset.length_toList]; omega) := fun h => by
              have := (List.nodup_iff_injective_getElem.mp (Finset.nodup_toList B'))
                (a₁ := ⟨i.1 - P.length, by rw [Finset.length_toList]; omega⟩) (a₂ := ⟨i.1 + 1 - P.length, by rw [Finset.length_toList]; omega⟩) h
              have := congrArg Fin.val this; dsimp at this; omega
            exact hB_clique _ hb1 _ hb2 hne
          · have hi11 : i.1 = 11 := by omega
            have hstep : (i.1 + 1) % 12 = 0 := by rw [hi11]
            simp only [Clist, hstep, List.getElem_append_right (by omega : P.length ≤ i.1), List.getElem_append_left (by omega : 0 < P.length)]
            have hne : B'.toList[i.1 - P.length]'(by rw [Finset.length_toList]; omega) ≠ P[0]'(by omega) := fun h =>
              hB'disj _ (Finset.mem_toList.mp (List.getElem_mem (by rw [Finset.length_toList]; omega : i.1 - P.length < B'.toList.length))) (h ▸ List.getElem_mem (by omega : 0 < P.length))
            exact (hB11_adj _ (hP0 (by omega)) _ hne.symm).symm
    have hA_degB11 : ∀ a ∈ A, (K.neighborFinset a ∩ B11).card + (K.neighborFinset a ∩ A).card = 5 := fun a ha => by
      have hsub : K.neighborFinset a ⊆ B11 ∪ A := fun t ht => by
        by_cases htA : t ∈ A; exact mem_union_right _ htA
        have htB : t ∈ B := mem_sdiff.mpr ⟨mem_univ t, htA⟩
        by_cases ht11 : t ∈ B11; exact mem_union_left _ ht11
        exact absurd ((K.mem_neighborFinset a t).mp ht) (hB6_noA a ha t (mem_sdiff.mpr ⟨htB, ht11⟩))
      have hun : (K.neighborFinset a ∩ B11) ∪ (K.neighborFinset a ∩ A) = K.neighborFinset a := by
        ext t; simp only [mem_union, mem_inter]; constructor
        · rintro (h | h) <;> exact h.1
        · intro h; rcases mem_union.mp (hsub h) with h1 | h2; exact Or.inl ⟨h, h1⟩; exact Or.inr ⟨h, h2⟩
      have hdj : Disjoint (K.neighborFinset a ∩ B11) (K.neighborFinset a ∩ A) :=
        Finset.disjoint_left.mpr fun t h1 h2 => (mem_sdiff.mp (mem_filter.mp (mem_inter.mp h1).2).1).2 (mem_inter.mp h2).2
      have hc := card_union_of_disjoint hdj
      rw [hun, K.card_neighborFinset_eq_degree, (mem_filter.mp ha).2] at hc; exact hc.symm
    by_cases hB11_ge_A : A.card ≤ B11.card
    · -- General interleave of A (card <= 5) with A.card elements of B11, plus B \ used!
      -- Wait: if A.card = 0 -> exists_hamCycle_of_ore! If 1 <= A.card <= 5 and A.card <= B11.card (at A.card = 5, B11.card >= 5 -> if B11.card >= 6, wait if A.card = 5 and B11.card = 5, B \ used = B6 (card 2)!):
      by_cases hA0 : A.card = 0
      · have h6 : ∀ v : W, 6 ≤ K.degree v := fun v => by
          have hne : K.degree v ≠ 5 := fun h => by have hpos : 0 < (Finset.univ.filter (fun w : W => K.degree w = 5)).card := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h⟩⟩; change 0 < A.card at hpos; omega
          have := hK5 v; omega
        obtain ⟨C⟩ := exists_hamCycle_of_ore K (by omega) (fun u v _ _ => by have := h6 u; have := h6 v; omega)
        exact Or.inl ⟨hcard12 ▸ C⟩
      · by_cases hA5_and_B11_5 : A.card = 5 ∧ B11.card ≤ 5
        · --Wait: if A.card = 5 and B11.card = 5, we CAN either return Or.inr OR HamCycle! Returning Or.inr is allowed by the disjunction!
          -- Check if A.card = 5 and B11.card = 5 returns Or.inr cleanly:
          have hA5 := hA5_and_B11_5.1; have hB11_5 := hA5_and_B11_5.2
          have hB7 : B.card = 7 := by omega
          have hB11_pos : 1 ≤ B11.card := by
            by_contra h0
            obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < A.card)
            have h1 := hA_degB11 a ha
            have h2 : (K.neighborFinset a ∩ B11).card = 0 := by have := card_le_card (inter_subset_right : K.neighborFinset a ∩ B11 ⊆ B11); omega
            have h3 : K.neighborFinset a ∩ A ⊆ A.erase a := fun t ht => mem_erase.mpr ⟨(K.ne_of_adj ((K.mem_neighborFinset a t).mp (mem_inter.mp ht).1)).symm, (mem_inter.mp ht).2⟩
            have h4 := card_le_card h3; rw [card_erase_of_mem ha, hA5] at h4; omega
          have hB11_ne4 : B11.card ≠ 4 := by
            intro h4
            have hdegA1 : ∀ a ∈ A, (K.neighborFinset a ∩ A).card = 1 := fun a ha => by
              have h1 := hA_degB11 a ha
              have h2 : (K.neighborFinset a ∩ B11).card ≤ 4 := (card_le_card inter_subset_right).trans (by omega)
              have h3 : (K.neighborFinset a ∩ B11).card = 4 := by
                have hsub : B11 ⊆ K.neighborFinset a := fun b hb => (K.mem_neighborFinset a b).mpr (hB11_adj b hb a (fun h => (mem_sdiff.mp (mem_filter.mp hb).1).2 (h ▸ ha))).symm
                rw [inter_eq_right.mpr hsub]; exact h4
              omega
            let KA := K.induce (A : Set W)
            have hKA_deg : ∀ x : A, KA.degree x = 1 := fun ⟨a, ha⟩ => by
              rw [← KA.card_neighborFinset_eq_degree]
              have heq : (KA.neighborFinset ⟨a, ha⟩).map ⟨Subtype.val, Subtype.val_injective⟩ = K.neighborFinset a ∩ A := by
                ext t; simp only [mem_map, Function.Embedding.coeFn_mk, Subtype.exists, mem_inter, K.mem_neighborFinset]
                exact ⟨fun ⟨w, hw, hwt, heq⟩ => ⟨heq ▸ (KA.mem_neighborFinset ⟨a, ha⟩ ⟨w, hw⟩).mp hwt, heq ▸ hw⟩,
                  fun ⟨hat, htA⟩ => ⟨t, htA, (KA.mem_neighborFinset ⟨a, ha⟩ ⟨t, htA⟩).mpr hat, rfl⟩⟩
              rw [← card_map ⟨Subtype.val, Subtype.val_injective⟩, heq, hdegA1 a ha]
            have hsum := KA.sum_degrees_eq_twice_card_edges
            have hsum5 : ∑ x : A, KA.degree x = 5 := by simp [hKA_deg, Fintype.card_coe, hA5]
            have h2 : 2 * KA.edgeFinset.card = ∑ x : A, KA.degree x := by convert hsum.symm
            omega
          refine Or.inr ⟨A, B11, B6, rfl, hA5, hB11_pos, hB11_5, hB11_ne4,
            by rw [card_sdiff_of_subset (filter_subset _ _), hB7],
            Finset.disjoint_left.mpr fun t h1 h2 => (mem_sdiff.mp (mem_filter.mp h2).1).2 h1,
            Finset.disjoint_left.mpr fun t h1 h2 => (mem_sdiff.mp (mem_sdiff.mp h2).1).2 h1,
            Finset.disjoint_left.mpr fun t h1 h2 => (mem_sdiff.mp h2).2 h1,
            by ext t; simp only [mem_union, mem_sdiff, mem_univ, true_and, iff_true]; by_cases h1 : t ∈ A; exact Or.inl (Or.inl h1); by_cases h2 : 7 ≤ K.degree t; exact Or.inl (Or.inr (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ t, h1⟩, h2⟩)); exact Or.inr (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ t, h1⟩, fun h => h2 (mem_filter.mp h).2⟩),
            fun b hb b' hb' hbb' => hB_clique b (mem_sdiff.mp hb).1 b' (by rcases mem_union.mp hb' with h1 | h2; exact (mem_filter.mp h1).1; exact (mem_sdiff.mp h2).1) hbb',
            fun b hb a ha => hB11_adj b hb a (fun h => (mem_sdiff.mp (mem_filter.mp hb).1).2 (h ▸ ha)),
            hB6_noA⟩
        · have hB6_A5 : B6.Nonempty → A.card = 5 := fun ⟨b, hb⟩ => by
            have hsub : B.erase b ⊆ K.neighborFinset b := fun t ht => (K.mem_neighborFinset b t).mpr (hB_clique b (mem_sdiff.mp hb).1 t (mem_erase.mp ht).2 (mem_erase.mp ht).1.symm)
            have h1 := card_le_card hsub; rw [card_erase_of_mem (mem_sdiff.mp hb).1, K.card_neighborFinset_eq_degree, hB6_deg b hb] at h1
            have hA_le5 : A.card ≤ 5 := hK_le5; omega
          have hB11_gt_A : A.card + 1 ≤ B11.card := by
            by_cases h6e : B6.Nonempty
            · have := hB6_A5 h6e; omega
            · rw [not_nonempty_iff_eq_empty] at h6e
              have hB11_eq : B11 = B := by ext t; simp only [B6, sdiff_eq_empty_iff_subset] at h6e; exact ⟨fun h => (mem_filter.mp h).1, fun h => h6e h⟩
              have hA_le5 : A.card ≤ 5 := hK_le5; rw [hB11_eq]; omega
          have h_gt := hB11_gt_A
          obtain ⟨B_sub, hB_sub, hB_card⟩ := Finset.exists_subset_card_eq h_gt
          have hB_sub_B : B_sub ⊆ B := hB_sub.trans (filter_subset _ _)
          let LA := A.toList; let LB := B_sub.toList
          have hLA : LA.length = A.card := Finset.length_toList A
          have hLB : LB.length = A.card + 1 := by rw [Finset.length_toList, hB_card]
          let P : List W := List.ofFn (fun i : Fin (2 * A.card + 1) =>
            if h : i.1 % 2 = 0 then LB[i.1 / 2]'(by omega) else LA[i.1 / 2]'(by omega))
          have hP_len : P.length = 2 * A.card + 1 := List.length_ofFn
          have hP_get : ∀ (i : ℕ) (hi : i < P.length), P[i]'hi =
              if h : i % 2 = 0 then LB[i / 2]'(by rw [hLB]; rw [hP_len] at hi; omega) else LA[i / 2]'(by rw [hLA]; rw [hP_len] at hi; omega) := by
            intro i hi; simp only [P, List.getElem_ofFn]
          have hA_B : ∀ x ∈ A, ∀ y ∈ B, x ≠ y := fun x hx y hy h => (mem_sdiff.mp hy).2 (h ▸ hx)
          have hP_nd : P.Nodup := List.nodup_iff_injective_getElem.mpr fun a b hab => by
            have ha' : a.1 < 2 * A.card + 1 := hP_len ▸ a.2; have hb' : b.1 < 2 * A.card + 1 := hP_len ▸ b.2
            dsimp only at hab
            have hab' := (hP_get a.1 a.2).symm.trans (hab.trans (hP_get b.1 b.2))
            by_cases ha2 : a.1 % 2 = 0 <;> by_cases hb2 : b.1 % 2 = 0
            · rw [dif_pos ha2, dif_pos hb2] at hab'
              have := (List.nodup_iff_injective_getElem.mp (Finset.nodup_toList B_sub))
                (a₁ := ⟨a.1 / 2, by rw [Finset.length_toList, hB_card]; omega⟩) (a₂ := ⟨b.1 / 2, by rw [Finset.length_toList, hB_card]; omega⟩) hab'
              have := congrArg Fin.val this; dsimp at this; exact Fin.ext (by omega)
            · rw [dif_pos ha2, dif_neg hb2] at hab'
              exact absurd hab'.symm (hA_B _ (Finset.mem_toList.mp (List.getElem_mem (by rw [hLA]; omega : b.1 / 2 < LA.length))) _ (hB_sub_B (Finset.mem_toList.mp (List.getElem_mem (by rw [hLB]; omega : a.1 / 2 < LB.length)))))
            · rw [dif_neg ha2, dif_pos hb2] at hab'
              exact absurd hab' (hA_B _ (Finset.mem_toList.mp (List.getElem_mem (by rw [hLA]; omega : a.1 / 2 < LA.length))) _ (hB_sub_B (Finset.mem_toList.mp (List.getElem_mem (by rw [hLB]; omega : b.1 / 2 < LB.length)))))
            · rw [dif_neg ha2, dif_neg hb2] at hab'
              have := (List.nodup_iff_injective_getElem.mp (Finset.nodup_toList A))
                (a₁ := ⟨a.1 / 2, by rw [Finset.length_toList]; omega⟩) (a₂ := ⟨b.1 / 2, by rw [Finset.length_toList]; omega⟩) hab'
              have := congrArg Fin.val this; dsimp at this; exact Fin.ext (by omega)
          have hP_adj : ∀ i : ℕ, (hi : i + 1 < P.length) → K.Adj (P[i]'(by omega)) (P[i + 1]'hi) := fun i hi => by
            have hne : P[i]'(by omega) ≠ P[i + 1]'hi := fun h => by
              have := (List.nodup_iff_injective_getElem.mp hP_nd) (a₁ := ⟨i, by omega⟩) (a₂ := ⟨i + 1, hi⟩) h
              have := congrArg Fin.val this; dsimp at this; omega
            have hi' : i < 2 * A.card + 1 := by rw [hP_len] at *; omega
            refine Eq.mp (congrArg₂ K.Adj (hP_get i (by omega)).symm (hP_get (i + 1) hi).symm) ?_
            have hne' : (if h : i % 2 = 0 then LB[i / 2]'(by rw [hLB]; omega) else LA[i / 2]'(by rw [hLA]; omega)) ≠
                (if h : (i + 1) % 2 = 0 then LB[(i + 1) / 2]'(by rw [hLB]; omega) else LA[(i + 1) / 2]'(by rw [hLA]; omega)) :=
              fun h => hne ((hP_get i (by omega)).trans (h.trans (hP_get (i + 1) hi).symm))
            by_cases hi2 : i % 2 = 0
            · rw [dif_pos hi2, dif_neg (by omega)] at hne' ⊢
              exact hB11_adj _ (hB_sub (Finset.mem_toList.mp (List.getElem_mem (by rw [hLB]; omega : i / 2 < LB.length)))) _ hne'
            · rw [dif_neg hi2, dif_pos (by omega)] at hne' ⊢
              exact (hB11_adj _ (hB_sub (Finset.mem_toList.mp (List.getElem_mem (by rw [hLB]; omega : (i + 1) / 2 < LB.length)))) _ hne'.symm).symm
          have hB11_le : B11.card ≤ B.card := card_le_card (filter_subset _ _); have hA_le5 : A.card ≤ 5 := hK_le5
          refine Or.inl (hcyc_tailB P (by rw [hP_len]; omega) (by rw [hP_len]; omega) hP_nd hP_adj
            (fun h0 => by rw [hP_get 0 h0, dif_pos (by decide)]; exact hB_sub (Finset.mem_toList.mp (List.getElem_mem _)))
            (fun hl => by rw [hP_get (P.length - 1) hl, dif_pos (by rw [hP_len]; omega)]; exact hB_sub_B (Finset.mem_toList.mp (List.getElem_mem _)))
            (B \ B_sub) sdiff_subset (fun b hb hmem => by
              obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
              rw [hP_get i hi] at hb; split_ifs at hb
              · exact (mem_sdiff.mp hb).2 (Finset.mem_toList.mp (List.getElem_mem _))
              · exact (mem_sdiff.mp (mem_sdiff.mp hb).1).2 (Finset.mem_toList.mp (List.getElem_mem _)))
            (by rw [hP_len, card_sdiff_of_subset hB_sub_B, hB_card]; omega))
    · have hA_ge_2 : ∀ a ∈ A, 6 - A.card ≤ B11.card := fun a ha => by
        have h1 := hA_degB11 a ha
        have h2 : (K.neighborFinset a ∩ A).card ≤ A.card - 1 := (card_le_card fun t ht => mem_erase.mpr
          ⟨(K.ne_of_adj ((K.mem_neighborFinset a t).mp (mem_inter.mp ht).1)).symm, (mem_inter.mp ht).2⟩).trans (by rw [card_erase_of_mem ha])
        have h3 := card_le_card (inter_subset_right : K.neighborFinset a ∩ B11 ⊆ B11); omega
      have hA_ne0 : A.card ≠ 0 := by omega
      obtain ⟨a_ex, ha_ex⟩ := card_pos.mp (by omega : 0 < A.card)
      have hB11_ge_6A := hA_ge_2 a_ex ha_ex
      have hB6_A5 : B6.Nonempty → A.card = 5 := fun ⟨b, hb⟩ => by
        have hsub : B.erase b ⊆ K.neighborFinset b := fun t ht => (K.mem_neighborFinset b t).mpr (hB_clique b (mem_sdiff.mp hb).1 t (mem_erase.mp ht).2 (mem_erase.mp ht).1.symm)
        have h1 := card_le_card hsub; rw [card_erase_of_mem (mem_sdiff.mp hb).1, K.card_neighborFinset_eq_degree, hB6_deg b hb] at h1
        have hA_le5 : A.card ≤ 5 := hK_le5; omega
      have h6e : B6.Nonempty := by
        by_contra h0; rw [not_nonempty_iff_eq_empty] at h0
        have hB11_eq : B11 = B := by ext t; simp only [B6, sdiff_eq_empty_iff_subset] at h0; exact ⟨fun h => (mem_filter.mp h).1, fun h => h0 h⟩
        have hA_le5 : A.card ≤ 5 := hK_le5; rw [hB11_eq] at hB11_ge_A; omega
      have hA5_only := hB6_A5 h6e
      have hcases : (A.card = 5 ∧ B11.card ≤ 5) := ⟨hA5_only, by omega⟩
      obtain ⟨hA5, hB11_5⟩ := hcases
      have hB7 : B.card = 7 := by omega
      have hB11_pos : 1 ≤ B11.card := by omega
      have hB11_ne4 : B11.card ≠ 4 := by
        intro h4
        have hdegA1 : ∀ a ∈ A, (K.neighborFinset a ∩ A).card = 1 := fun a ha => by
          have h1 := hA_degB11 a ha
          have hsub : B11 ⊆ K.neighborFinset a := fun b hb => (K.mem_neighborFinset a b).mpr (hB11_adj b hb a (fun h => (mem_sdiff.mp (mem_filter.mp hb).1).2 (h ▸ ha))).symm
          have h3 : (K.neighborFinset a ∩ B11).card = 4 := by rw [inter_eq_right.mpr hsub]; exact h4
          omega
        let KA := K.induce (A : Set W)
        have hKA_deg : ∀ x : A, KA.degree x = 1 := fun ⟨a, ha⟩ => by
          rw [← KA.card_neighborFinset_eq_degree]
          have heq : (KA.neighborFinset ⟨a, ha⟩).map ⟨Subtype.val, Subtype.val_injective⟩ = K.neighborFinset a ∩ A := by
            ext t; simp only [mem_map, Function.Embedding.coeFn_mk, Subtype.exists, mem_inter, K.mem_neighborFinset]
            exact ⟨fun ⟨w, hw, hwt, heq⟩ => ⟨heq ▸ (KA.mem_neighborFinset ⟨a, ha⟩ ⟨w, hw⟩).mp hwt, heq ▸ hw⟩,
              fun ⟨hat, htA⟩ => ⟨t, htA, (KA.mem_neighborFinset ⟨a, ha⟩ ⟨t, htA⟩).mpr hat, rfl⟩⟩
          rw [← card_map ⟨Subtype.val, Subtype.val_injective⟩, heq, hdegA1 a ha]
        have hsum := KA.sum_degrees_eq_twice_card_edges
        have hsum5 : ∑ x : A, KA.degree x = 5 := by simp [hKA_deg, Fintype.card_coe, hA5]
        have h2 : 2 * KA.edgeFinset.card = ∑ x : A, KA.degree x := by convert hsum.symm
        omega
      refine Or.inr ⟨A, B11, B6, rfl, hA5, hB11_pos, hB11_5, hB11_ne4,
        by rw [card_sdiff_of_subset (filter_subset _ _), hB7],
        Finset.disjoint_left.mpr fun t h1 h2 => (mem_sdiff.mp (mem_filter.mp h2).1).2 h1,
        Finset.disjoint_left.mpr fun t h1 h2 => (mem_sdiff.mp (mem_sdiff.mp h2).1).2 h1,
        Finset.disjoint_left.mpr fun t h1 h2 => (mem_sdiff.mp h2).2 h1,
        by ext t; simp only [mem_union, mem_sdiff, mem_univ, true_and, iff_true]; by_cases h1 : t ∈ A; exact Or.inl (Or.inl h1); by_cases h2 : 7 ≤ K.degree t; exact Or.inl (Or.inr (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ t, h1⟩, h2⟩)); exact Or.inr (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ t, h1⟩, fun h => h2 (mem_filter.mp h).2⟩),
        fun b hb b' hb' hbb' => hB_clique b (mem_sdiff.mp hb).1 b' (by rcases mem_union.mp hb' with h1 | h2; exact (mem_filter.mp h1).1; exact (mem_sdiff.mp h2).1) hbb',
        fun b hb a ha => hB11_adj b hb a (fun h => (mem_sdiff.mp (mem_filter.mp hb).1).2 (h ▸ ha)),
        hB6_noA⟩
  suffices hgen : ∀ m : ℕ, ∀ (K : SimpleGraph W) [DecidableRel K.Adj],
      66 - K.edgeFinset.card ≤ m →
      (∀ v : W, 5 ≤ K.degree v) →
      (Finset.univ.filter (fun v : W => K.degree v = 5)).card ≤ 5 →
      (∀ x y : W, H.Adj x y → K.Adj x y) →
      Nonempty (CycleVec K 12) ∨
      ∃ (A5 B11 B6 : Finset W), A5 = Finset.univ.filter (fun v : W => H.degree v = 5) ∧
        A5.card = 5 ∧ 1 ≤ B11.card ∧ B11.card ≤ 5 ∧ B11.card ≠ 4 ∧ B6.card = 7 - B11.card ∧
        Disjoint A5 B11 ∧ Disjoint A5 B6 ∧ Disjoint B11 B6 ∧ A5 ∪ B11 ∪ B6 = Finset.univ ∧
        (∀ b ∈ B6, ∀ b' ∈ B11 ∪ B6, b ≠ b' → H.Adj b b') ∧
        (∀ b ∈ B11, ∀ a ∈ A5, H.Adj b a) ∧
        (∀ a ∈ A5, ∀ b ∈ B6, ¬ H.Adj a b) from
    hgen (66 - H.edgeFinset.card) H (le_refl _) hmin5 hle5 (fun _ _ h => h)
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro K _ hm hK5 hK_le5 hHK
    have hK_cut_to_H : ∀ (A5 B11 B6 : Finset W), A5 = Finset.univ.filter (fun v : W => K.degree v = 5) →
        A5.card = 5 → 1 ≤ B11.card → B11.card ≤ 5 → B11.card ≠ 4 → B6.card = 7 - B11.card →
        Disjoint A5 B11 → Disjoint A5 B6 → Disjoint B11 B6 → A5 ∪ B11 ∪ B6 = Finset.univ →
        (∀ b ∈ B6, ∀ b' ∈ B11 ∪ B6, b ≠ b' → K.Adj b b') →
        (∀ b ∈ B11, ∀ a ∈ A5, K.Adj b a) →
        (∀ a ∈ A5, ∀ b ∈ B6, ¬ K.Adj a b) →
        ∃ (A5' B11' B6' : Finset W), A5' = Finset.univ.filter (fun v : W => H.degree v = 5) ∧
          A5'.card = 5 ∧ 1 ≤ B11'.card ∧ B11'.card ≤ 5 ∧ B11'.card ≠ 4 ∧ B6'.card = 7 - B11'.card ∧
          Disjoint A5' B11' ∧ Disjoint A5' B6' ∧ Disjoint B11' B6' ∧ A5' ∪ B11' ∪ B6' = Finset.univ ∧
          (∀ b ∈ B6', ∀ b' ∈ B11' ∪ B6', b ≠ b' → H.Adj b b') ∧
          (∀ b ∈ B11', ∀ a ∈ A5', H.Adj b a) ∧
          (∀ a ∈ A5', ∀ b ∈ B6', ¬ H.Adj a b) := by
      intro A5 B11 B6 hAeq hA5 hB11_1 hB11_5 hB11_4 hB6 hdj1 hdj2 hdj3 hun hB6adj hB11adj hno
      have hH_deg_le : ∀ w : W, H.degree w ≤ K.degree w := fun w => by
        rw [← H.card_neighborFinset_eq_degree, ← K.card_neighborFinset_eq_degree]
        exact card_le_card fun t ht => (K.mem_neighborFinset w t).mpr (hHK w t ((H.mem_neighborFinset w t).mp ht))
      have hA5_sub : A5 ⊆ Finset.univ.filter (fun v : W => H.degree v = 5) := fun a ha =>
        mem_filter.mpr ⟨mem_univ a, by have := (mem_filter.mp (hAeq ▸ ha)).2; have := hH_deg_le a; have := hmin5 a; omega⟩
      have hA5_H : A5 = Finset.univ.filter (fun v : W => H.degree v = 5) := eq_of_subset_of_card_le hA5_sub (by omega)
      have hA5_nbr : ∀ a ∈ A5, H.neighborFinset a = K.neighborFinset a := fun a ha => eq_of_subset_of_card_le
        (fun t ht => (K.mem_neighborFinset a t).mpr (hHK a t ((H.mem_neighborFinset a t).mp ht)))
        (by rw [H.card_neighborFinset_eq_degree, K.card_neighborFinset_eq_degree]; have hH := (mem_filter.mp (hA5_H ▸ ha)).2; have hK := (mem_filter.mp (hAeq ▸ ha)).2; omega)
      have hno_H : ∀ a ∈ A5, ∀ b ∈ B6, ¬ H.Adj a b := fun a ha b hb h => hno a ha b hb (hHK a b h)
      have hB11_H : ∀ b ∈ B11, ∀ a ∈ A5, H.Adj b a := fun b hb a ha =>
        ((H.mem_neighborFinset a b).mp (hA5_nbr a ha ▸ (K.mem_neighborFinset a b).mpr (hB11adj b hb a ha).symm)).symm
      have hB6_H : ∀ b ∈ B6, ∀ b' ∈ B11 ∪ B6, b ≠ b' → H.Adj b b' := fun b hb b' hb' hbb' => by
        have hb_deg : 6 ≤ H.degree b := by
          by_contra hlt; have hb5 : H.degree b = 5 := by have := hmin5 b; omega
          exact Finset.disjoint_left.mp hdj2 (hA5_H ▸ mem_filter.mpr ⟨mem_univ b, hb5⟩) hb
        have hsub : H.neighborFinset b ⊆ (B11 ∪ B6).erase b := fun t ht => by
          refine mem_erase.mpr ⟨(H.ne_of_adj ((H.mem_neighborFinset b t).mp ht)).symm, ?_⟩
          by_contra hnt
          have htA : t ∈ A5 := by
            have hun' : t ∈ A5 ∪ B11 ∪ B6 := hun ▸ mem_univ t
            rcases mem_union.mp hun' with h1 | h2
            · rcases mem_union.mp h1 with h1' | h1''; exact h1'; exact absurd (mem_union_left _ h1'') hnt
            · exact absurd (mem_union_right _ h2) hnt
          exact hno_H t htA b hb ((H.mem_neighborFinset b t).mp ht).symm
        have hc : ((B11 ∪ B6).erase b).card = 6 := by
          rw [card_erase_of_mem (mem_union_right _ hb), card_union_of_disjoint hdj3]; omega
        have heq := eq_of_subset_of_card_le hsub (by rw [H.card_neighborFinset_eq_degree, hc]; exact hb_deg)
        exact (H.mem_neighborFinset b b').mp (heq ▸ mem_erase.mpr ⟨hbb'.symm, hb'⟩)
      exact ⟨A5, B11, B6, hA5_H, hA5, hB11_1, hB11_5, hB11_4, hB6, hdj1, hdj2, hdj3, hun, hB6_H, hB11_H, hno_H⟩
    by_cases hclosed : ∀ u v : W, u ≠ v → ¬ K.Adj u v → K.degree u + K.degree v ≤ 11
    · rcases hclosed_fn K hK5 hK_le5 hclosed with ⟨⟨C⟩⟩ | ⟨A5, B11, B6, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
      · exact Or.inl ⟨C⟩
      · exact Or.inr (hK_cut_to_H A5 B11 B6 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13)
    · push Not at hclosed
      obtain ⟨u, v, huv, hnuv, hdeg_ge12⟩ := hclosed
      let K' : SimpleGraph W := {
        Adj := fun x y => K.Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)
        symm := ⟨fun {x y} h => by rcases h with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl h1.symm; exact Or.inr (Or.inr ⟨rfl, rfl⟩); exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        loopless := ⟨fun x h => by rcases h with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩; exact K.loopless.irrefl x h1; exact huv (h1.symm.trans h2); exact huv (h2.symm.trans h1)⟩
      }
      have hK'_deg : ∀ w : W, K.degree w ≤ K'.degree w := fun w => by
        rw [← K.card_neighborFinset_eq_degree, ← K'.card_neighborFinset_eq_degree]
        exact card_le_card fun t ht => (K'.mem_neighborFinset w t).mpr (Or.inl ((K.mem_neighborFinset w t).mp ht))
      have hK'5 : ∀ w : W, 5 ≤ K'.degree w := fun w => (hK5 w).trans (hK'_deg w)
      have hK'_le5 : (Finset.univ.filter (fun w : W => K'.degree w = 5)).card ≤ 5 :=
        (card_le_card fun w hw => mem_filter.mpr ⟨mem_univ w, by
          have := (mem_filter.mp hw).2; have := hK'_deg w; have := hK5 w; omega⟩).trans hK_le5
      have hK'_edge : K'.edgeFinset.card = K.edgeFinset.card + 1 := by
        have heq : K'.edgeFinset = insert s(u, v) K.edgeFinset := by
          ext e; induction e using Sym2.ind with
          | _ x y =>
            simp only [mem_insert, mem_edgeFinset, Sym2.eq_iff]
            exact ⟨fun h => by rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inr h; exact Or.inl (Or.inl ⟨rfl, rfl⟩); exact Or.inl (Or.inr ⟨rfl, rfl⟩),
              fun h => by rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | h; exact Or.inr (Or.inl ⟨rfl, rfl⟩); exact Or.inr (Or.inr ⟨rfl, rfl⟩); exact Or.inl h⟩
        rw [heq, card_insert_of_notMem (fun h => hnuv (K.mem_edgeFinset.mp h))]
      have hm' : 66 - K'.edgeFinset.card < m := by have := hbound K; have := hbound K'; omega
      rcases ih (66 - K'.edgeFinset.card) hm' K' (le_refl _) hK'5 hK'_le5 (fun x y h => Or.inl (hHK x y h)) with ⟨⟨C⟩⟩ | hcut
      · by_cases hC_ok : ∀ i : Fin 12, K.Adj (C.f i) (C.f ⟨(i.1 + 1) % 12, Nat.mod_lt _ (by omega)⟩)
        · exact Or.inl ⟨{ hm := C.hm, f := C.f, inj := C.inj, adj := hC_ok }⟩
        · push Not at hC_ok
          obtain ⟨i0, hi0⟩ := hC_ok
          let r : Fin 12 := ⟨(i0.1 + 1) % 12, Nat.mod_lt _ (by omega)⟩
          let R := C.rotate r
          have hP_adj : ∀ t : Fin 11, K.Adj (R.f ⟨t.1, by omega⟩) (R.f ⟨t.1 + 1, by omega⟩) := fun t => by
            have ht := t.2; have hadj := R.adj ⟨t.1, by omega⟩
            have hstep : (⟨(t.1 + 1) % 12, Nat.mod_lt _ (by omega)⟩ : Fin 12) = ⟨t.1 + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
            rw [hstep] at hadj
            have hC_uv : (C.f i0 = u ∧ C.f r = v) ∨ (C.f i0 = v ∧ C.f r = u) := by
              rcases C.adj i0 with hK0 | ⟨h1', h2'⟩ | ⟨h1', h2'⟩; exact absurd hK0 hi0; exact Or.inl ⟨h1', h2'⟩; exact Or.inr ⟨h1', h2'⟩
            have hR0 : R.f 0 = C.f r := by dsimp [R, CycleVec.rotate]; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt r.2]
            have hR11 : R.f ⟨11, by decide⟩ = C.f i0 := by
              dsimp [R, CycleVec.rotate]; congr 1; apply Fin.ext; dsimp [r]; have := i0.2; omega
            rcases hadj with hK | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hK
            · exfalso; rcases hC_uv with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
              · have := congrArg Fin.val (R.inj (h1.trans (hc1.symm.trans hR11.symm))); dsimp at this; omega
              · have hA := congrArg Fin.val (R.inj (h1.trans (hc2.symm.trans hR0.symm)))
                have hB := congrArg Fin.val (R.inj (h2.trans (hc1.symm.trans hR11.symm))); dsimp at hA hB; omega
            · exfalso; rcases hC_uv with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
              · have hA := congrArg Fin.val (R.inj (h1.trans (hc2.symm.trans hR0.symm)))
                have hB := congrArg Fin.val (R.inj (h2.trans (hc1.symm.trans hR11.symm))); dsimp at hA hB; omega
              · have := congrArg Fin.val (R.inj (h1.trans (hc1.symm.trans hR11.symm))); dsimp at this; omega
          let P : PathVec K 11 := {
            f := fun t => R.f ⟨t.1, by omega⟩
            inj := fun a b hab => Fin.ext (by have := congrArg Fin.val (R.inj hab); dsimp at this; exact this)
            adj := fun t => hP_adj t
          }
          have hP0_uv : (P.f 0 = u ∧ P.f (Fin.last 11) = v) ∨ (P.f 0 = v ∧ P.f (Fin.last 11) = u) := by
            have hC_uv : (C.f i0 = u ∧ C.f r = v) ∨ (C.f i0 = v ∧ C.f r = u) := by
              rcases C.adj i0 with hK0 | ⟨h1', h2'⟩ | ⟨h1', h2'⟩; exact absurd hK0 hi0; exact Or.inl ⟨h1', h2'⟩; exact Or.inr ⟨h1', h2'⟩
            have hP0 : P.f 0 = C.f r := by dsimp [P, R, CycleVec.rotate]; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt r.2]
            have hPl : P.f (Fin.last 11) = C.f i0 := by
              dsimp [P, R, CycleVec.rotate, Fin.last]; congr 1
              apply Fin.ext; dsimp [r]; have := i0.2
              by_cases h11 : i0.1 = 11
              · rw [h11]
              · rw [show (i0.1 + 1) % 12 = i0.1 + 1 from Nat.mod_eq_of_lt (by omega), Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
            rw [hP0, hPl]; tauto
          have hdeg_sum : 12 ≤ K.degree (P.f 0) + K.degree (P.f (Fin.last 11)) := by
            rcases hP0_uv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> omega
          have hP_bij : Function.Bijective P.f := (Fintype.bijective_iff_injective_and_card P.f).mpr ⟨P.inj, by rw [Fintype.card_fin, hcard12]⟩
          obtain ⟨j, h0j, hj11⟩ := ore_pigeonhole_on_path K P (fun w _ => hP_bij.2 w) (fun w _ => hP_bij.2 w) hdeg_sum
          exact Or.inl ⟨{
            hm := by decide
            f := fun i => if h : i.1 ≤ j.1 then P.f ⟨i.1, by have := i.2; have := j.2; omega⟩ else P.f ⟨11 + j.1 + 1 - i.1, by have := i.2; have := j.2; omega⟩
            inj := fun a b hab => by
              dsimp at hab
              by_cases ha : a.1 ≤ j.1 <;> by_cases hb : b.1 ≤ j.1
              · rw [dif_pos ha, dif_pos hb] at hab; exact Fin.ext (by have := congrArg Fin.val (P.inj hab); dsimp at this; exact this)
              · rw [dif_pos ha, dif_neg hb] at hab; have := congrArg Fin.val (P.inj hab); dsimp at this; omega
              · rw [dif_neg ha, dif_pos hb] at hab; have := congrArg Fin.val (P.inj hab); dsimp at this; omega
              · rw [dif_neg ha, dif_neg hb] at hab; have := congrArg Fin.val (P.inj hab); dsimp at this; omega
            adj := fun i => by
              dsimp
              by_cases hi : i.1 < j.1
              · have hmod : (i.1 + 1) % 12 = i.1 + 1 := Nat.mod_eq_of_lt (by have := i.2; omega)
                simp only [hmod]; rw [dif_pos (by omega), dif_pos (by omega)]
                exact P.adj ⟨i.1, by omega⟩
              · by_cases hij : i.1 = j.1
                · have hmod : (i.1 + 1) % 12 = j.1 + 1 := by rw [hij]; exact Nat.mod_eq_of_lt (by have := j.2; omega)
                  simp only [hmod]; rw [dif_pos (by omega), dif_neg (by omega)]
                  have heq : (⟨11 + j.1 + 1 - (j.1 + 1), by have := j.2; omega⟩ : Fin 12) = Fin.last 11 := Fin.ext (by simp [Fin.last])
                  have hi_eq : i = j.castSucc := Fin.ext hij; rw [heq, hi_eq]; exact hj11
                · by_cases h11 : i.1 = 11
                  · have hmod : (i.1 + 1) % 12 = 0 := by rw [h11]
                    simp only [hmod]; rw [dif_neg (by omega), dif_pos (Nat.zero_le _)]
                    have heq : (⟨11 + j.1 + 1 - i.1, by have := i.2; have := j.2; omega⟩ : Fin 12) = ⟨j.1 + 1, by have := j.2; omega⟩ := Fin.ext (by simp; omega)
                    rw [heq]; exact h0j.symm
                  · have hmod : (i.1 + 1) % 12 = i.1 + 1 := Nat.mod_eq_of_lt (by have := i.2; omega)
                    simp only [hmod]; rw [dif_neg (by omega), dif_neg (by omega)]
                    have ha := P.adj ⟨11 + j.1 + 1 - (i.1 + 1), by have := i.2; have := j.2; omega⟩
                    convert ha.symm using 2 <;> exact Fin.ext (by simp [Fin.castSucc, Fin.succ]; try omega)
          }⟩
      · exact Or.inr hcut


end WOWII190
