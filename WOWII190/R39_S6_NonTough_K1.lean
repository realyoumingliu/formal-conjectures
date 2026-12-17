import WOWII190.R39_S6_NonTough_K1_HelpersB

namespace WOWII190
open SimpleGraph Finset Classical
set_option maxHeartbeats 10000000
variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma conn_dom_deg5_9_le3 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (u1 : V)
    (hu1C : u1 ∈ C) (hC9 : C.card = 9)
    (hC5 : ∀ v ∈ C, 5 ≤ (G.neighborFinset v ∩ C).card) :
    ∃ D ⊆ C, u1 ∈ D ∧ D.card ≤ 3 ∧ IsConnectedSet G D ∧
      ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
  let N := G.neighborFinset u1 ∩ C
  let W := C \ insert u1 N
  have hNC : N ⊆ C := inter_subset_right
  have hWC : W ⊆ C := sdiff_subset
  have hu1_nN : u1 ∉ N := fun h => G.irrefl ((G.mem_neighborFinset u1 u1).mp (mem_inter.mp h).1)
  have hinsC : insert u1 N ⊆ C := insert_subset hu1C hNC
  have hN_ge5 : 5 ≤ N.card := hC5 u1 hu1C
  have hW_sum : (insert u1 N).card + W.card = 9 := by
    dsimp [W]; have := card_sdiff_of_subset hinsC; have := card_le_card hinsC; omega
  have hins_c : (insert u1 N).card = N.card + 1 := card_insert_of_notMem hu1_nN
  have hW_le3 : W.card ≤ 3 := by omega
  have h_nbr_N : ∀ w ∈ W, 6 - W.card ≤ (G.neighborFinset w ∩ N).card := fun w hw => by
    have hwC := hWC hw
    have hw_nN : w ∉ N := fun h => (mem_sdiff.mp hw).2 (mem_insert_of_mem h)
    have hwu1 : w ≠ u1 := fun h => (mem_sdiff.mp hw).2 (h ▸ mem_insert_self u1 N)
    have hsub : G.neighborFinset w ∩ C ⊆ (G.neighborFinset w ∩ N) ∪ W.erase w := fun t ht => by
      have htC := (mem_inter.mp ht).2; have hwt := (G.mem_neighborFinset w t).mp (mem_inter.mp ht).1
      by_cases htN : t ∈ N
      · exact mem_union_left _ (mem_inter.mpr ⟨(G.mem_neighborFinset w t).mpr hwt, htN⟩)
      · have htu1 : t ≠ u1 := fun h => hw_nN (mem_inter.mpr ⟨(G.mem_neighborFinset u1 w).mpr (h ▸ hwt.symm), hwC⟩)
        exact mem_union_right _ (mem_erase.mpr ⟨(G.ne_of_adj hwt).symm, mem_sdiff.mpr ⟨htC, by simp [htu1, htN]⟩⟩)
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have hW1 : 1 ≤ W.card := card_pos.mpr ⟨w, hw⟩
    rw [card_erase_of_mem hw] at h1; have := hC5 w hwC; omega
  by_cases hW0 : W.card = 0
  · refine ⟨{u1}, singleton_subset_iff.mpr hu1C, mem_singleton_self u1, by rw [card_singleton]; omega, isConnectedSet_singleton G u1, fun v hv => ?_⟩
    by_cases hvu : v = u1; exact Or.inl (by simp [hvu])
    have hvN : v ∈ N := by by_contra hnv; have h1 : v ∈ W := mem_sdiff.mpr ⟨hv, by simp [hvu, hnv]⟩; have := card_pos.mpr ⟨v, h1⟩; omega
    exact Or.inr ⟨u1, mem_singleton_self u1, (G.mem_neighborFinset u1 v).mp (mem_inter.mp hvN).1⟩
  · by_cases hW_le2 : W.card ≤ 2
    · obtain ⟨w1, hw1⟩ := card_pos.mp (by omega : 0 < W.card)
      have hw1_N : 4 ≤ (G.neighborFinset w1 ∩ N).card := by have := h_nbr_N w1 hw1; omega
      by_cases hW1 : W.card = 1
      · obtain ⟨d, hd⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset w1 ∩ N).card)
        have hdN := (mem_inter.mp hd).2; have hu1d := (G.mem_neighborFinset u1 d).mp (mem_inter.mp hdN).1
        refine ⟨{u1, d}, insert_subset hu1C (singleton_subset_iff.mpr (hNC hdN)), mem_insert_self _ _,
          (card_insert_le _ _).trans (by rw [card_singleton]; omega), isConnectedSet_pair_s6 G hu1d, fun v hv => ?_⟩
        by_cases hvu : v = u1; exact Or.inl (by simp [hvu])
        by_cases hvN : v ∈ N; exact Or.inr ⟨u1, mem_insert_self _ _, (G.mem_neighborFinset u1 v).mp (mem_inter.mp hvN).1⟩
        have hvW : v ∈ W := mem_sdiff.mpr ⟨hv, by simp [hvu, hvN]⟩
        have hvw1 : v = w1 := by
          by_contra hne; have h2 := card_le_card (insert_subset hw1 (singleton_subset_iff.mpr hvW))
          rw [card_insert_of_notMem (fun h => hne (mem_singleton.mp h).symm), card_singleton] at h2; omega
        exact Or.inr ⟨d, mem_insert_of_mem (mem_singleton_self _), hvw1 ▸ ((G.mem_neighborFinset w1 d).mp (mem_inter.mp hd).1).symm⟩
      · have hW2 : W.card = 2 := by omega
        obtain ⟨w2, hw2⟩ := card_pos.mp (by rw [card_erase_of_mem hw1, hW2]; omega : 0 < (W.erase w1).card)
        have hw2W := erase_subset _ _ hw2; have hw2_ne : w2 ≠ w1 := (mem_erase.mp hw2).1
        have hw2_N : 4 ≤ (G.neighborFinset w2 ∩ N).card := by have := h_nbr_N w2 hw2W; omega
        have hinter : ((G.neighborFinset w1 ∩ N) ∩ (G.neighborFinset w2 ∩ N)).Nonempty := by
          by_contra h0; rw [not_nonempty_iff_eq_empty] at h0
          have hdisj : Disjoint (G.neighborFinset w1 ∩ N) (G.neighborFinset w2 ∩ N) := disjoint_iff_inter_eq_empty.mpr h0
          have hu := card_le_card (union_subset inter_subset_right inter_subset_right :
            (G.neighborFinset w1 ∩ N) ∪ (G.neighborFinset w2 ∩ N) ⊆ N)
          rw [card_union_of_disjoint hdisj] at hu; omega
        obtain ⟨d, hd⟩ := hinter; have hd1 := (mem_inter.mp hd).1; have hd2 := (mem_inter.mp hd).2
        have hdN := (mem_inter.mp hd1).2; have hu1d := (G.mem_neighborFinset u1 d).mp (mem_inter.mp hdN).1
        refine ⟨{u1, d}, insert_subset hu1C (singleton_subset_iff.mpr (hNC hdN)), mem_insert_self _ _,
          (card_insert_le _ _).trans (by rw [card_singleton]; omega), isConnectedSet_pair_s6 G hu1d, fun v hv => ?_⟩
        by_cases hvu : v = u1; exact Or.inl (by simp [hvu])
        by_cases hvN : v ∈ N; exact Or.inr ⟨u1, mem_insert_self _ _, (G.mem_neighborFinset u1 v).mp (mem_inter.mp hvN).1⟩
        have hvW : v ∈ W := mem_sdiff.mpr ⟨hv, by simp [hvu, hvN]⟩
        by_cases hvw1 : v = w1
        · exact Or.inr ⟨d, mem_insert_of_mem (mem_singleton_self _), hvw1 ▸ ((G.mem_neighborFinset w1 d).mp (mem_inter.mp hd1).1).symm⟩
        · have hvw2 : v = w2 := by
            by_contra hne; have h3 := card_le_card (insert_subset hvW (insert_subset hw2W (singleton_subset_iff.mpr hw1)))
            rw [card_insert_of_notMem (by simp [hne, hvw1]), card_insert_of_notMem (by simp [hw2_ne]), card_singleton] at h3; omega
          exact Or.inr ⟨d, mem_insert_of_mem (mem_singleton_self _), hvw2 ▸ ((G.mem_neighborFinset w2 d).mp (mem_inter.mp hd2).1).symm⟩
    · have hW3 : W.card = 3 := by omega
      have hN5 : N.card = 5 := by omega
      obtain ⟨w1, hw1⟩ := card_pos.mp (by omega : 0 < W.card)
      obtain ⟨w2, hw2⟩ := card_pos.mp (by rw [card_erase_of_mem hw1, hW3]; omega : 0 < (W.erase w1).card)
      have hw2W := erase_subset _ _ hw2; have hw21 : w2 ≠ w1 := (mem_erase.mp hw2).1
      obtain ⟨w3, hw3⟩ := card_pos.mp (by rw [card_erase_of_mem hw2, card_erase_of_mem hw1, hW3]; omega : 0 < ((W.erase w1).erase w2).card)
      have hw3W := erase_subset _ _ (erase_subset _ _ hw3)
      have hw32 : w3 ≠ w2 := (mem_erase.mp hw3).1; have hw31 : w3 ≠ w1 := (mem_erase.mp (mem_erase.mp hw3).2).1
      have hw1_N : 3 ≤ (G.neighborFinset w1 ∩ N).card := by have := h_nbr_N w1 hw1; omega
      have hw2_N : 3 ≤ (G.neighborFinset w2 ∩ N).card := by have := h_nbr_N w2 hw2W; omega
      have hw3_N : 3 ≤ (G.neighborFinset w3 ∩ N).card := by have := h_nbr_N w3 hw3W; omega
      have hinter : ((G.neighborFinset w1 ∩ N) ∩ (G.neighborFinset w2 ∩ N)).Nonempty := by
        by_contra h0; rw [not_nonempty_iff_eq_empty] at h0
        have hdisj : Disjoint (G.neighborFinset w1 ∩ N) (G.neighborFinset w2 ∩ N) := disjoint_iff_inter_eq_empty.mpr h0
        have hu := card_le_card (union_subset inter_subset_right inter_subset_right :
          (G.neighborFinset w1 ∩ N) ∪ (G.neighborFinset w2 ∩ N) ⊆ N)
        rw [card_union_of_disjoint hdisj] at hu; omega
      obtain ⟨d1, hd1⟩ := hinter; have hd11 := (mem_inter.mp hd1).1; have hd12 := (mem_inter.mp hd1).2
      have hd1N := (mem_inter.mp hd11).2; have hu1d1 := (G.mem_neighborFinset u1 d1).mp (mem_inter.mp hd1N).1
      obtain ⟨d2, hd2⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset w3 ∩ N).card)
      have hd2N := (mem_inter.mp hd2).2; have hu1d2 := (G.mem_neighborFinset u1 d2).mp (mem_inter.mp hd2N).1
      refine ⟨{d2, u1, d1}, insert_subset (hNC hd2N) (insert_subset hu1C (singleton_subset_iff.mpr (hNC hd1N))),
        mem_insert_of_mem (mem_insert_self _ _), (card_insert_le _ _).trans (by have := card_insert_le u1 {d1}; simp at this; omega),
        isConnectedSet_insert_of_adj G (isConnectedSet_pair_s6 G hu1d1) (mem_insert_self u1 {d1}) hu1d2.symm, fun v hv => ?_⟩
      by_cases hvu : v = u1; exact Or.inl (by simp [hvu])
      by_cases hvN : v ∈ N; exact Or.inr ⟨u1, mem_insert_of_mem (mem_insert_self _ _), (G.mem_neighborFinset u1 v).mp (mem_inter.mp hvN).1⟩
      have hvW : v ∈ W := mem_sdiff.mpr ⟨hv, by simp [hvu, hvN]⟩
      by_cases hvw1 : v = w1
      · exact Or.inr ⟨d1, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)), hvw1 ▸ ((G.mem_neighborFinset w1 d1).mp (mem_inter.mp hd11).1).symm⟩
      · by_cases hvw2 : v = w2
        · exact Or.inr ⟨d1, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)), hvw2 ▸ ((G.mem_neighborFinset w2 d1).mp (mem_inter.mp hd12).1).symm⟩
        · have hvw3 : v = w3 := by
            by_contra hne
            have h4 := card_le_card (insert_subset hvW (insert_subset hw3W (insert_subset hw2W (singleton_subset_iff.mpr hw1))))
            rw [card_insert_of_notMem (by simp [hne, hvw2, hvw1]), card_insert_of_notMem (by simp [hw32, hw31]),
              card_insert_of_notMem (by simp [hw21]), card_singleton] at h4; omega
          exact Or.inr ⟨d2, mem_insert_self _ _, hvw3 ▸ ((G.mem_neighborFinset w3 d2).mp (mem_inter.mp hd2).1).symm⟩

private lemma k1_join3_cds {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (z u : V) (Δ : ℕ)
    (Ca Cb A1 Db : Finset V) (u1 : V)
    (hp : ∀ v : V, v ≠ z → v ≠ u → v ∈ Ca ∨ v ∈ Cb)
    (hLs_cds : ∀ D : Finset V, D.card ≤ Δ → IsConnectedSet G D → IsDomSet G D → False)
    (hu_u1 : G.Adj u u1) (hu1Db : u1 ∈ Db)
    (hDbconn : IsConnectedSet G Db) (hDbdom : ∀ v ∈ Cb, v ∈ Db ∨ ∃ d ∈ Db, G.Adj d v)
    (D1 D2 : Finset V) (v1 v2 z0 : V)
    (hv1D : v1 ∈ D1) (hu_v1 : G.Adj u v1) (hv2D : v2 ∈ D2) (hu_v2 : G.Adj u v2)
    (hz0D : z0 ∈ insert u (D1 ∪ D2 ∪ Db))
    (hzu_if : z0 = u → G.Adj z u) (hz0_if : z0 ≠ u → G.Adj z z0)
    (hDc_le : D1.card + D2.card + Db.card + 1 ≤ Δ)
    (hD1conn : IsConnectedSet G D1) (hD2conn : IsConnectedSet G D2)
    (hD1dom : ∀ t ∈ A1, t ∈ D1 ∨ ∃ d ∈ D1, G.Adj d t)
    (hD2dom : ∀ t ∈ Ca \ A1, t ∈ D2 ∨ ∃ d ∈ D2, G.Adj d t) : False := by
  let D := insert u (D1 ∪ D2 ∪ Db)
  have hDc : D.card ≤ Δ := by
    have h1 := card_insert_le u (D1 ∪ D2 ∪ Db); have h2 := card_union_le (D1 ∪ D2) Db
    have h3 := card_union_le D1 D2; dsimp [D]; omega
  have hDconn : IsConnectedSet G D := by
    refine ⟨⟨u, by simp [D]⟩, ?_⟩
    have hr : ∀ t ∈ D, ReachIn G D t u := fun t ht => by
      rcases mem_insert.mp ht with rfl | h1; exact rIn_refl G D (by simp [D])
      rcases mem_union.mp h1 with h12 | hDb
      · rcases mem_union.mp h12 with hD1 | hD2
        · obtain ⟨p, hp1⟩ := hD1conn.2 t hD1 v1 hv1D
          exact rIn_trans G D ⟨p, fun s hs => mem_insert_of_mem (mem_union_left _ (mem_union_left _ (hp1 s hs)))⟩
            ⟨Walk.cons hu_v1.symm Walk.nil, fun s hs => by simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false] at hs; rcases hs with rfl | rfl <;> (simp only [D, mem_insert, mem_union]; tauto)⟩
        · obtain ⟨p, hp2⟩ := hD2conn.2 t hD2 v2 hv2D
          exact rIn_trans G D ⟨p, fun s hs => mem_insert_of_mem (mem_union_left _ (mem_union_right _ (hp2 s hs)))⟩
            ⟨Walk.cons hu_v2.symm Walk.nil, fun s hs => by simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false] at hs; rcases hs with rfl | rfl <;> (simp only [D, mem_insert, mem_union]; tauto)⟩
      · obtain ⟨p, hpb⟩ := hDbconn.2 t hDb u1 hu1Db
        exact rIn_trans G D ⟨p, fun s hs => mem_insert_of_mem (mem_union_right _ (hpb s hs))⟩
          ⟨Walk.cons hu_u1.symm Walk.nil, fun s hs => by simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false] at hs; rcases hs with rfl | rfl <;> (simp only [D, mem_insert, mem_union]; tauto)⟩
    intro a ha b hb; exact rIn_trans G D (hr a ha) (rIn_symm G D (hr b hb))
  have hDdom : IsDomSet G D := fun v => by
    by_cases hvz : v = z
    · by_cases hzu' : z0 = u
      · exact ⟨u, by simp [D], by rw [hvz]; exact mem_insert_of_mem ((G.mem_neighborFinset z u).mpr (hzu_if hzu'))⟩
      · exact ⟨z0, hz0D, by rw [hvz]; exact mem_insert_of_mem ((G.mem_neighborFinset z z0).mpr (hz0_if hzu'))⟩
    by_cases hvu : v = u; exact ⟨u, by simp [D], by rw [hvu]; exact mem_insert_self _ _⟩
    rcases hp v hvz hvu with hva | hvb
    · by_cases hvA1 : v ∈ A1
      · rcases hD1dom v hvA1 with h1 | ⟨d, hd, hdv⟩; exact ⟨v, by simp [D, h1], mem_insert_self _ _⟩
        exact ⟨d, by simp [D, hd], mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
      · rcases hD2dom v (mem_sdiff.mpr ⟨hva, hvA1⟩) with h1 | ⟨d, hd, hdv⟩; exact ⟨v, by simp [D, h1], mem_insert_self _ _⟩
        exact ⟨d, by simp [D, hd], mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
    · rcases hDbdom v hvb with h1 | ⟨d, hd, hdv⟩; exact ⟨v, by simp [D, h1], mem_insert_self _ _⟩
      exact ⟨d, by simp [D, hd], mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
  exact hLs_cds D hDc hDconn hDdom

theorem delZ_k1_s6_17to20 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {Δ : ℕ}
    (hΔ5 : 5 ≤ Δ) (hΔ8 : Δ ≤ 8) (hn : Fintype.card V = 12 + Δ)
    (hrest : ∀ v : V, v ≠ z → 6 ≤ G.degree v)
    (hdz : G.degree z < 6) (hLs : Ls G < 12)
    (S : Finset V) (hzS : z ∉ S) (hScard : S.card = 1)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 2)
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    IsTraceable G := by
  classical
  obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hScard
  have huz : u ≠ z := fun h => hzS (h ▸ mem_singleton_self u)
  let C0 : Finset V := Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ ({u} : Finset V), f ⟨w, h⟩ = 0)
  let C1 : Finset V := Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ ({u} : Finset V), f ⟨w, h⟩ = 1)
  have hz0 : z ∉ C0 := fun h => by simp only [C0, mem_filter] at h; exact h.2.choose.1 rfl
  have hz1 : z ∉ C1 := fun h => by simp only [C1, mem_filter] at h; exact h.2.choose.1 rfl
  have hu0 : u ∉ C0 := fun h => by simp only [C0, mem_filter] at h; exact h.2.choose.2 (mem_singleton_self u)
  have hu1 : u ∉ C1 := fun h => by simp only [C1, mem_filter] at h; exact h.2.choose.2 (mem_singleton_self u)
  have hdisj : Disjoint C0 C1 := by
    rw [Finset.disjoint_left]; intro w h0 h1
    simp only [C0, C1, mem_filter, mem_univ, true_and] at h0 h1
    exact absurd (h0.choose_spec.symm.trans h1.choose_spec) (by decide)
  have hpart : ∀ v : V, v ≠ z → v ≠ u → v ∈ C0 ∨ v ∈ C1 := fun v hvz hvu => by
    have hvn : v ∉ ({u} : Finset V) := fun h => hvu (mem_singleton.mp h)
    have := (f ⟨v, hvz, hvn⟩).isLt
    rcases (show (f ⟨v, hvz, hvn⟩).1 = 0 ∨ (f ⟨v, hvz, hvn⟩).1 = 1 by omega) with h0 | h1
    · exact Or.inl (mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvn⟩, Fin.ext h0⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvn⟩, Fin.ext h1⟩)
  have hno01 : ∀ a ∈ C0, ∀ b ∈ C1, ¬ G.Adj a b := fun a ha b hb hadj => by
    simp only [C0, C1, mem_filter, mem_univ, true_and] at ha hb
    obtain ⟨ha', e0⟩ := ha; obtain ⟨hb', e1⟩ := hb
    exact absurd (e0.symm.trans ((hno ⟨a, ha'⟩ ⟨b, hb'⟩ hadj).trans e1)) (by decide)
  have hcard_sum : C0.card + C1.card + 2 = Fintype.card V := by
    have hun : insert z (insert u (C0 ∪ C1)) = Finset.univ := by
      ext v; simp only [mem_insert, mem_union, mem_univ, iff_true]
      by_cases hvz : v = z; exact Or.inl hvz
      by_cases hvu : v = u; exact Or.inr (Or.inl hvu)
      exact Or.inr (Or.inr (hpart v hvz hvu))
    have h := congrArg Finset.card hun
    rw [card_insert_of_notMem (by simp [huz.symm, hz0, hz1]),
        card_insert_of_notMem (by simp [hu0, hu1]),
        card_union_of_disjoint hdisj, card_univ] at h
    omega
  have hside_deg : ∀ (Ca Cb : Finset V), z ∉ Ca → u ∉ Ca → (∀ v : V, v ≠ z → v ≠ u → v ∈ Ca ∨ v ∈ Cb) →
      (∀ a ∈ Ca, ∀ b ∈ Cb, ¬ G.Adj a b) →
      ∀ v ∈ Ca, 6 ≤ (G.neighborFinset v ∩ Ca).card +
        (if v ∈ G.neighborFinset z ∩ Ca then 1 else 0) + (if v ∈ G.neighborFinset u ∩ Ca then 1 else 0) := by
    intro Ca Cb hza hua hp hnab v hv
    have hsub : G.neighborFinset v ⊆ (G.neighborFinset v ∩ Ca) ∪
        (if v ∈ G.neighborFinset z ∩ Ca then {z} else ∅) ∪ (if v ∈ G.neighborFinset u ∩ Ca then {u} else ∅) := fun t ht => by
      have hadj := (G.mem_neighborFinset v t).mp ht
      by_cases htz : t = z
      · rcases htz.symm with rfl; rw [if_pos (mem_inter.mpr ⟨(G.mem_neighborFinset z v).mpr hadj.symm, hv⟩)]
        exact mem_union_left _ (mem_union_right _ (mem_singleton_self _))
      · by_cases htu : t = u
        · rcases htu.symm with rfl; rw [if_pos (mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr hadj.symm, hv⟩)]
          exact mem_union_right _ (mem_singleton_self _)
        · rcases hp t htz htu with hta | htb
          · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨ht, hta⟩))
          · exact absurd hadj (hnab v hv t htb)
    have h1 : (G.neighborFinset v).card ≤ (G.neighborFinset v ∩ Ca).card +
        (if v ∈ G.neighborFinset z ∩ Ca then 1 else 0) + (if v ∈ G.neighborFinset u ∩ Ca then 1 else 0) := by
      have hc := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
      have hz_le : (if v ∈ G.neighborFinset z ∩ Ca then ({z} : Finset V) else ∅).card ≤ if v ∈ G.neighborFinset z ∩ Ca then 1 else 0 := by split_ifs <;> simp
      have hu_le : (if v ∈ G.neighborFinset u ∩ Ca then ({u} : Finset V) else ∅).card ≤ if v ∈ G.neighborFinset u ∩ Ca then 1 else 0 := by split_ifs <;> simp
      omega
    have hdeg := hrest v (fun h => hza (h ▸ hv)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  have hC0_min : ∀ v ∈ C0, 4 ≤ (G.neighborFinset v ∩ C0).card := fun v hv => by
    have := hside_deg C0 C1 hz0 hu0 hpart hno01 v hv; split_ifs at this <;> omega
  have hC1_min : ∀ v ∈ C1, 4 ≤ (G.neighborFinset v ∩ C1).card := fun v hv => by
    have := hside_deg C1 C0 hz1 hu1 (fun v hvz hvu => (hpart v hvz hvu).symm)
      (fun a ha b hb h => hno01 b hb a ha h.symm) v hv
    split_ifs at this <;> omega
  have hC0_ge : 5 ≤ C0.card := by
    obtain ⟨w, hw⟩ := hf 0
    have hwC0 : w.1 ∈ C0 := mem_filter.mpr ⟨mem_univ w.1, w.2, hw⟩
    have hsub : G.neighborFinset w.1 ∩ C0 ⊆ C0.erase w.1 := fun y hy =>
      mem_erase.mpr ⟨((G.mem_neighborFinset w.1 y).mp (mem_inter.mp hy).1).ne.symm, (mem_inter.mp hy).2⟩
    have h1 := card_le_card hsub; rw [card_erase_of_mem hwC0] at h1
    have := hC0_min w.1 hwC0; omega
  have hC1_ge : 5 ≤ C1.card := by
    obtain ⟨w, hw⟩ := hf 1
    have hwC1 : w.1 ∈ C1 := mem_filter.mpr ⟨mem_univ w.1, w.2, hw⟩
    have hsub : G.neighborFinset w.1 ∩ C1 ⊆ C1.erase w.1 := fun y hy =>
      mem_erase.mpr ⟨((G.mem_neighborFinset w.1 y).mp (mem_inter.mp hy).1).ne.symm, (mem_inter.mp hy).2⟩
    have h1 := card_le_card hsub; rw [card_erase_of_mem hwC1] at h1
    have := hC1_min w.1 hwC1; omega
  have hLs_cds : ∀ (D : Finset V), D.card ≤ Δ → IsConnectedSet G D → IsDomSet G D → False := fun D hDc hDconn hDdom => by
    have hls := ls_ge_of_cds G D hDconn hDdom
    have hle : (12 : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
      exact_mod_cast (show 12 ≤ Fintype.card V - D.card by omega)
    linarith
  have hZ_sum : ∀ (Ca Cb : Finset V), Disjoint Ca Cb →
      (G.neighborFinset z ∩ Ca).card + (G.neighborFinset z ∩ Cb).card ≤ 5 := fun Ca Cb hdj => by
    have h1 : (G.neighborFinset z ∩ Ca).card + (G.neighborFinset z ∩ Cb).card ≤ (G.neighborFinset z).card := by
      rw [← card_union_of_disjoint (Finset.disjoint_left.mpr fun t h1 h2 =>
        Finset.disjoint_left.mp hdj (mem_inter.mp h1).2 (mem_inter.mp h2).2)]
      exact card_le_card (union_subset inter_subset_left inter_subset_left)
    rw [G.card_neighborFinset_eq_degree] at h1; omega
  have h_conn_le9 : ∀ (A : Finset V), A.Nonempty → A.card ≤ 9 → (∀ v ∈ A, 4 ≤ (G.neighborFinset v ∩ A).card) →
      (G.induce (A : Set V)).Connected := fun A hAne hA9 hA4 =>
    haveI : Nonempty (A : Set V) := hAne.to_subtype
    SimpleGraph.Connected.mk fun ⟨x, hx⟩ ⟨y, hy⟩ => by
      by_cases hxy : x = y; subst hxy; rfl
      by_cases hadj : G.Adj x y; exact SimpleGraph.Adj.reachable hadj
      have hdisj : ((G.neighborFinset x ∩ A) ∩ (G.neighborFinset y ∩ A)).Nonempty := by
        rw [← card_pos]; by_contra h0
        have hdj : Disjoint (G.neighborFinset x ∩ A) (G.neighborFinset y ∩ A) :=
          Finset.disjoint_left.mpr fun t h1 h2 => by exact absurd (Finset.card_pos.mpr ⟨t, mem_inter.mpr ⟨h1, h2⟩⟩) h0
        have hsub : (G.neighborFinset x ∩ A) ∪ (G.neighborFinset y ∩ A) ⊆ (A.erase x).erase y := union_subset
          (fun t ht => mem_erase.mpr ⟨fun h => hadj (h ▸ (G.mem_neighborFinset x t).mp (mem_inter.mp ht).1),
            mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset x t).mp (mem_inter.mp ht).1)).symm, (mem_inter.mp ht).2⟩⟩)
          (fun t ht => mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset y t).mp (mem_inter.mp ht).1)).symm,
            mem_erase.mpr ⟨fun h => hadj (h ▸ (G.mem_neighborFinset y t).mp (mem_inter.mp ht).1).symm, (mem_inter.mp ht).2⟩⟩)
        have h1 := card_le_card hsub
        rw [card_union_of_disjoint hdj, card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hxy, hy⟩), card_erase_of_mem hx] at h1
        have := hA4 x hx; have := hA4 y hy; omega
      obtain ⟨w, hw⟩ := hdisj
      have hwA := (mem_inter.mp (mem_inter.mp hw).1).2
      have hxw : (G.induce (A : Set V)).Adj ⟨x, hx⟩ ⟨w, hwA⟩ := (G.mem_neighborFinset x w).mp (mem_inter.mp (mem_inter.mp hw).1).1
      have hwy : (G.induce (A : Set V)).Adj ⟨w, hwA⟩ ⟨y, hy⟩ := ((G.mem_neighborFinset y w).mp (mem_inter.mp (mem_inter.mp hw).2).1).symm
      exact hxw.reachable.trans hwy.reachable
  have hconn_of_hamCycle : ∀ (C : Finset V) {k : ℕ} (hk : 1 ≤ k) (Cyc : CycleVec (G.induce (C : Set V)) k),
      C.card = k → (G.induce (C : Set V)).Connected := fun C {k} hk Cyc hCk =>
    haveI : Nonempty (C : Set V) := ⟨Cyc.f ⟨0, by omega⟩⟩
    SimpleGraph.Connected.mk fun x y => by
      have hbij : Function.Bijective Cyc.f :=
        (Fintype.bijective_iff_injective_and_card Cyc.f).mpr ⟨Cyc.inj, by simp [hCk]⟩
      obtain ⟨ix, hix⟩ := hbij.2 x; obtain ⟨iy, hiy⟩ := hbij.2 y
      have hfrom0 : ∀ (m : ℕ) (hm : m < k), (G.induce (C : Set V)).Reachable (Cyc.f ⟨0, by omega⟩) (Cyc.f ⟨m, hm⟩) := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m ih =>
          intro hm
          have hadj := Cyc.adj ⟨m, by omega⟩
          have hstep : (⟨(m + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨m + 1, hm⟩ := Fin.ext (Nat.mod_eq_of_lt hm)
          rw [hstep] at hadj
          exact (ih (by omega)).trans hadj.reachable
      rw [← hix, ← hiy]
      exact (hfrom0 ix.1 ix.2).symm.trans (hfrom0 iy.1 iy.2)
  have hdeg_induce : ∀ (C : Finset V) (v : (C : Set V)),
      (G.induce (C : Set V)).degree v = (G.neighborFinset v.1 ∩ C).card := fun C v => by
    rw [← (G.induce (C : Set V)).card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
    · intro w hw; exact mem_inter.mpr ⟨(G.mem_neighborFinset v.1 w.1).mpr (((G.induce (C : Set V)).mem_neighborFinset v w).mp hw), w.2⟩
    · intro a _ b _ h; exact Subtype.ext h
    · intro w hw; exact ⟨⟨w, (mem_inter.mp hw).2⟩, ((G.induce (C : Set V)).mem_neighborFinset v ⟨w, (mem_inter.mp hw).2⟩).mpr ((G.mem_neighborFinset v.1 w).mp (mem_inter.mp hw).1), rfl⟩
  have hUnivConn : (G.induce ((Finset.univ : Finset V) : Set V)).Connected := by
    haveI : Nonempty ((Finset.univ : Finset V) : Set V) := ⟨⟨z, mem_univ z⟩⟩
    exact SimpleGraph.Connected.mk fun ⟨a, _⟩ ⟨b, _⟩ => by
      obtain ⟨p⟩ := hConn.preconnected a b
      exact ⟨p.map ({ toFun := fun v => ⟨v, mem_univ v⟩, map_rel' := fun h => h } : G →g G.induce ((Finset.univ : Finset V) : Set V))⟩
  have hCb_ne5 : ∀ (Ca Cb : Finset V), z ∉ Ca → z ∉ Cb → u ∉ Ca → u ∉ Cb → Disjoint Ca Cb →
      (∀ v : V, v ≠ z → v ≠ u → v ∈ Ca ∨ v ∈ Cb) →
      Ca.card + Cb.card + 2 = Fintype.card V → (∀ a ∈ Ca, ∀ b ∈ Cb, ¬ G.Adj a b) →
      5 ≤ Ca.card → 5 ≤ Cb.card → (∀ v ∈ Ca, 4 ≤ (G.neighborFinset v ∩ Ca).card) →
      (∀ v ∈ Cb, 4 ≤ (G.neighborFinset v ∩ Cb).card) → Cb.card ≠ 5 := by
    intro Ca Cb hza hzb hua hub hdj hp hcs hnab hCa_ge hCb_ge hCa_min hCb_min hCb5
    have hCb_sub_Nz : Cb ⊆ G.neighborFinset z := fun w hw => by
      by_contra hnz
      have hsub : G.neighborFinset w ⊆ insert u (Cb.erase w) := fun t ht => by
        have hadj := (G.mem_neighborFinset w t).mp ht
        by_cases htz : t = z; exact False.elim (hnz ((G.mem_neighborFinset z w).mpr (htz ▸ hadj).symm))
        by_cases htu : t = u; rw [htu]; exact mem_insert_self u _
        rcases hp t htz htu with hta | htb
        · exact absurd hadj.symm (hnab t hta w hw)
        · exact mem_insert_of_mem (mem_erase.mpr ⟨hadj.ne.symm, htb⟩)
      have h1 := (card_le_card hsub).trans (card_insert_le u (Cb.erase w))
      rw [card_erase_of_mem hw] at h1
      have hdeg := hrest w (fun h => hzb (h ▸ hw)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
    have hNz_eq : G.neighborFinset z = Cb :=
      (Finset.eq_of_subset_of_card_le hCb_sub_Nz (by rw [G.card_neighborFinset_eq_degree]; omega)).symm
    have hCb_sub_Nu : Cb ⊆ G.neighborFinset u := fun w hw => by
      by_contra hnu
      have hsub : G.neighborFinset w ⊆ insert z (Cb.erase w) := fun t ht => by
        have hadj := (G.mem_neighborFinset w t).mp ht
        by_cases htz : t = z; rw [htz]; exact mem_insert_self z _
        by_cases htu : t = u; exact False.elim (hnu ((G.mem_neighborFinset u w).mpr (htu ▸ hadj).symm))
        rcases hp t htz htu with hta | htb
        · exact absurd hadj.symm (hnab t hta w hw)
        · exact mem_insert_of_mem (mem_erase.mpr ⟨hadj.ne.symm, htb⟩)
      have h1 := (card_le_card hsub).trans (card_insert_le z (Cb.erase w))
      rw [card_erase_of_mem hw] at h1
      have hdeg := hrest w (fun h => hzb (h ▸ hw)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
    have hCa_no_z : ∀ v ∈ Ca, ¬ G.Adj z v := fun v hv hzv =>
      Finset.disjoint_left.mp hdj hv (hNz_eq ▸ (G.mem_neighborFinset z v).mpr hzv)
    have hCa_min5 : ∀ v ∈ Ca, 5 ≤ (G.neighborFinset v ∩ Ca).card := fun v hv => by
      have h1 := hside_deg Ca Cb hza hua hp hnab v hv
      have hnz' : v ∉ G.neighborFinset z ∩ Ca := fun h => hCa_no_z v hv ((G.mem_neighborFinset z v).mp (mem_inter.mp h).1)
      simp only [hnz', ↓reduceIte] at h1; split_ifs at h1 <;> omega
    have hCa_ge10 : 10 ≤ Ca.card := by omega
    have hCa_le13 : Ca.card ≤ 13 := by omega
    obtain ⟨w, hwCb⟩ := card_pos.mp (by omega : 0 < Cb.card)
    have hwz : G.Adj z w := (G.mem_neighborFinset z w).mp (hNz_eq ▸ hwCb)
    have hwu : G.Adj u w := (G.mem_neighborFinset u w).mp (hCb_sub_Nu hwCb)
    have hw_dom_Cb : ∀ t ∈ Cb, t = w ∨ G.Adj w t := fun t ht => by
      by_cases htw : t = w; exact Or.inl htw
      have hsub : G.neighborFinset w ∩ Cb ⊆ Cb.erase w := fun s hs =>
        mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset w s).mp (mem_inter.mp hs).1)).symm, (mem_inter.mp hs).2⟩
      have heq := eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hwCb, hCb5]; exact hCb_min w hwCb)
      exact Or.inr ((G.mem_neighborFinset w t).mp (mem_inter.mp (heq ▸ mem_erase.mpr ⟨htw, ht⟩)).1)
    have hUa_ne : (G.neighborFinset u ∩ Ca).Nonempty := by
      obtain ⟨a0, ha0⟩ := card_pos.mp (by omega : 0 < Ca.card)
      have ha0_nCb : a0 ∉ Cb := Finset.disjoint_left.mp hdj ha0
      have hu_nCa : u ∉ Ca := hua
      obtain ⟨y, hy, x, hx, hnx, hyx⟩ := exists_edge_leaving_sub_s6 G Finset.univ Ca hUnivConn (subset_univ Ca) ha0 (mem_univ u) hua
      by_cases hxz : x = z
      · subst hxz; exact absurd hyx.symm (hCa_no_z y hy)
      · by_cases hxu : x = u
        · rcases hxu.symm with rfl; exact ⟨y, mem_inter.mpr ⟨(G.mem_neighborFinset u y).mpr hyx.symm, hy⟩⟩
        · rcases hp x hxz hxu with hxCa | hxCb
          · exact absurd hxCa hnx
          · exact absurd hyx (hnab y hy x hxCb)
    obtain ⟨wa, hwa⟩ := hUa_ne
    have hwaC := (mem_inter.mp hwa).2; have huwa := (G.mem_neighborFinset u wa).mp (mem_inter.mp hwa).1
    by_cases hCa_conn : (G.induce (Ca : Set V)).Connected
    · obtain ⟨Da, hDaC, hwaDa, hDac, hDaconn, hDadom⟩ : ∃ D ⊆ Ca, wa ∈ D ∧ D.card ≤ Ca.card - 7 ∧ IsConnectedSet G D ∧
          ∀ v ∈ Ca, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
        by_cases h13 : Ca.card = 13
        · obtain ⟨D, hDC, hwaD, hDc, hDconn, hDdom⟩ := conn_dom_deg5_13 G Ca hCa_conn wa hwaC h13 hCa_min5
          exact ⟨D, hDC, hwaD, by omega, hDconn, hDdom⟩
        · exact conn_dom_deg5_10_12 G Ca hCa_conn wa hwaC hCa_ge10 (by omega) (fun v hv => by have := hCa_min5 v hv; omega) (hCa_min5 wa hwaC)
      let D := insert u (insert w Da)
      have hDc : D.card ≤ Δ := by
        have h1 := card_insert_le u (insert w Da); have h2 := card_insert_le w Da; dsimp [D]; omega
      have hDconn : IsConnectedSet G D := by
        have hc1 := isConnectedSet_insert_of_adj G hDaconn hwaDa huwa
        have hc2 := isConnectedSet_insert_of_adj G hc1 (mem_insert_self u _) hwu.symm
        convert hc2 using 1; ext t; simp only [mem_insert]; by_cases c1 : t = u <;> by_cases c2 : t = w <;> simp [D, c1, c2]
      have hDdom : IsDomSet G D := fun v => by
        by_cases hvz : v = z; exact ⟨w, by simp [D], by rw [hvz]; exact mem_insert_of_mem ((G.mem_neighborFinset z w).mpr hwz)⟩
        by_cases hvu : v = u; exact ⟨u, by simp [D], by rw [hvu]; exact mem_insert_self _ _⟩
        rcases hp v hvz hvu with hva | hvb
        · rcases hDadom v hva with h1 | ⟨d, hd, hdv⟩
          · exact ⟨v, mem_insert_of_mem (mem_insert_of_mem h1), mem_insert_self _ _⟩
          · exact ⟨d, mem_insert_of_mem (mem_insert_of_mem hd), mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
        · rcases hw_dom_Cb v hvb with hrf | hwt
          · rcases hrf.symm with rfl; exact ⟨w, by simp [D], mem_insert_self _ _⟩
          · exact ⟨w, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v w).mpr hwt.symm)⟩
      exact hLs_cds D hDc hDconn hDdom
    · -- Clean via exists_edge_leaving_sub_s6: pick A1 = component of wa using Classical.propDecidable!
      have hex_comp : ∃ A1 ⊆ Ca, wa ∈ A1 ∧ 6 ≤ A1.card ∧ 6 ≤ (Ca \ A1).card ∧
          (∀ x ∈ A1, ∀ y ∈ Ca \ A1, ¬ G.Adj x y) := by
        let A1' : Finset V := Ca.attach.filter (fun y => (G.induce (Ca : Set V)).Reachable ⟨wa, hwaC⟩ ⟨y.1, y.2⟩) |>.map
          ⟨Subtype.val, Subtype.val_injective⟩
        have hA1'_sub : A1' ⊆ Ca := fun t ht => by obtain ⟨y, _, rfl⟩ := mem_map.mp ht; exact y.2
        have hwa_A1' : wa ∈ A1' := mem_map.mpr ⟨⟨wa, hwaC⟩, mem_filter.mpr ⟨mem_attach _ _, SimpleGraph.Reachable.refl _⟩, rfl⟩
        have hno_edge : ∀ x ∈ A1', ∀ y ∈ Ca \ A1', ¬ G.Adj x y := fun x hx y hy hxy => by
          obtain ⟨⟨x', hx'⟩, hx1, rfl⟩ := mem_map.mp hx
          have hyC := (mem_sdiff.mp hy).1; have hyn := (mem_sdiff.mp hy).2
          have hr := (mem_filter.mp hx1).2
          have hadj : (G.induce (Ca : Set V)).Adj ⟨x', hx'⟩ ⟨y, hyC⟩ := hxy
          exact hyn (mem_map.mpr ⟨⟨y, hyC⟩, mem_filter.mpr ⟨mem_attach _ _, hr.trans hadj.reachable⟩, rfl⟩)
        have hA2_ne : (Ca \ A1').Nonempty := by
          by_contra h0; rw [not_nonempty_iff_eq_empty] at h0
          have hCa_eq : A1' = Ca := eq_of_subset_of_card_le hA1'_sub (by have := card_sdiff_of_subset hA1'_sub; rw [h0, card_empty] at this; omega)
          apply hCa_conn
          haveI : Nonempty (Ca : Set V) := ⟨⟨wa, hwaC⟩⟩
          refine SimpleGraph.Connected.mk fun x y => ?_
          have hx1 : x.1 ∈ A1' := by rw [hCa_eq]; exact x.2
          have hy1 : y.1 ∈ A1' := by rw [hCa_eq]; exact y.2
          obtain ⟨⟨x', hx'⟩, hx1', hxe⟩ := mem_map.mp hx1
          obtain ⟨⟨y', hy'⟩, hy1', hye⟩ := mem_map.mp hy1
          have hsub_r : ∀ {a b : (Ca : Set V)}, a = b → (G.induce (Ca : Set V)).Reachable a b := fun h => h ▸ SimpleGraph.Reachable.refl _
          exact (hsub_r (Subtype.ext hxe.symm)).trans ((mem_filter.mp hx1').2.symm.trans ((mem_filter.mp hy1').2.trans (hsub_r (Subtype.ext hye))))
        have hA1'_6 : 6 ≤ A1'.card := by
          have hsub : insert wa (G.neighborFinset wa ∩ Ca) ⊆ A1' := insert_subset hwa_A1' fun t ht => by
            by_contra hnt; exact hno_edge wa hwa_A1' t (mem_sdiff.mpr ⟨(mem_inter.mp ht).2, hnt⟩) ((G.mem_neighborFinset wa t).mp (mem_inter.mp ht).1)
          have hwn : wa ∉ G.neighborFinset wa ∩ Ca := fun h => G.irrefl ((G.mem_neighborFinset wa wa).mp (mem_inter.mp h).1)
          have h1 := card_le_card hsub; rw [card_insert_of_notMem hwn] at h1; have := hCa_min5 wa hwaC; omega
        have hA2_6 : 6 ≤ (Ca \ A1').card := by
          obtain ⟨y, hy⟩ := hA2_ne; have hyC := (mem_sdiff.mp hy).1
          have hsub : insert y (G.neighborFinset y ∩ Ca) ⊆ Ca \ A1' := insert_subset hy fun t ht => by
            refine mem_sdiff.mpr ⟨(mem_inter.mp ht).2, fun htA1 => ?_⟩
            exact hno_edge t htA1 y hy ((G.mem_neighborFinset y t).mp (mem_inter.mp ht).1).symm
          have hyn : y ∉ G.neighborFinset y ∩ Ca := fun h => G.irrefl ((G.mem_neighborFinset y y).mp (mem_inter.mp h).1)
          have h1 := card_le_card hsub; rw [card_insert_of_notMem hyn] at h1; have := hCa_min5 y hyC; omega
        exact ⟨A1', hA1'_sub, hwa_A1', hA1'_6, hA2_6, hno_edge⟩
      obtain ⟨A1, hA1C, hwaA1, hA1_6, hA2_6, hno12⟩ := hex_comp
      let A2 := Ca \ A1
      have hA2_6' : 6 ≤ A2.card := hA2_6
      have hA_sum : A1.card + A2.card = Ca.card := by dsimp only [A2]; have := card_le_card hA1C; rw [card_sdiff_of_subset hA1C]; omega
      have hA1_le7 : A1.card ≤ 7 := by omega
      have hA2_le7 : A2.card ≤ 7 := by omega
      obtain ⟨v2, hv2⟩ : (G.neighborFinset u ∩ A2).Nonempty := by
        obtain ⟨y0, hy0⟩ := card_pos.mp (by omega : 0 < A2.card)
        obtain ⟨y, hy, x, hx, hnx, hyx⟩ := exists_edge_leaving_sub_s6 G Finset.univ A2 hUnivConn (subset_univ A2) hy0 (mem_univ u) (fun h => hua (sdiff_subset h))
        by_cases hxz : x = z; rw [hxz] at hyx; exact absurd hyx.symm (hCa_no_z y (sdiff_subset hy))
        by_cases hxu : x = u; rw [hxu] at hyx; exact ⟨y, mem_inter.mpr ⟨(G.mem_neighborFinset u y).mpr hyx.symm, hy⟩⟩
        rcases hp x hxz hxu with hxCa | hxCb
        · have hxA1 : x ∈ A1 := by by_contra hnxA1; exact hnx (mem_sdiff.mpr ⟨hxCa, hnxA1⟩)
          exact absurd hyx.symm (hno12 x hxA1 y hy)
        · exact absurd hyx (hnab y (sdiff_subset hy) x hxCb)
      have hv2A2 := (mem_inter.mp hv2).2; have huv2 := (G.mem_neighborFinset u v2).mp (mem_inter.mp hv2).1
      have hA1_min5 : ∀ v ∈ A1, 5 ≤ (G.neighborFinset v ∩ A1).card := fun v hv => by
        have heq : G.neighborFinset v ∩ A1 = G.neighborFinset v ∩ Ca := by
          ext t; simp only [mem_inter]; constructor
          · exact fun ⟨h1, h2⟩ => ⟨h1, hA1C h2⟩
          · intro ⟨h1, h2⟩; refine ⟨h1, ?_⟩
            by_contra hnt; exact hno12 v hv t (mem_sdiff.mpr ⟨h2, hnt⟩) ((G.mem_neighborFinset v t).mp h1)
        rw [heq]; exact hCa_min5 v (hA1C hv)
      have hA2_min5 : ∀ v ∈ A2, 5 ≤ (G.neighborFinset v ∩ A2).card := fun v hv => by
        have heq : G.neighborFinset v ∩ A2 = G.neighborFinset v ∩ Ca := by
          ext t; simp only [mem_inter]; constructor
          · exact fun ⟨h1, h2⟩ => ⟨h1, sdiff_subset h2⟩
          · intro ⟨h1, h2⟩; refine ⟨h1, mem_sdiff.mpr ⟨h2, fun ht1 => ?_⟩⟩
            exact hno12 t ht1 v hv ((G.mem_neighborFinset v t).mp h1).symm
        rw [heq]; exact hCa_min5 v (sdiff_subset hv)
      obtain ⟨D1, hD1A1, hwaD1, hD1c, hD1conn, hD1dom⟩ := conn_dom_deg4_le8 G A1 wa hwaA1 (by omega) fun v hv => by have := hA1_min5 v hv; omega
      obtain ⟨D2, hD2A2, hv2D2, hD2c, hD2conn, hD2dom⟩ := conn_dom_deg4_le8 G A2 v2 hv2A2 (by omega) fun v hv => by have := hA2_min5 v hv; omega
      have hD1c' : D1.card ≤ 2 := by simp [hA1_le7] at hD1c; exact hD1c
      have hD2c' : D2.card ≤ 2 := by simp [hA2_le7] at hD2c; exact hD2c
      let D := insert u (insert w (D1 ∪ D2))
      have hDc : D.card ≤ Δ := by
        have h1 := card_insert_le u (insert w (D1 ∪ D2)); have h2 := card_insert_le w (D1 ∪ D2)
        have h3 := card_union_le D1 D2; dsimp [D]; omega
      have hDconn : IsConnectedSet G D := by
        refine ⟨⟨u, by simp [D]⟩, ?_⟩
        have hreach : ∀ t ∈ D, ReachIn G D t u := fun t ht => by
          rcases mem_insert.mp ht with rfl | h1; exact rIn_refl G D (by simp [D])
          rcases mem_insert.mp h1 with rfl | h2
          · exact ⟨Walk.cons hwu.symm Walk.nil, fun s hs => by simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false] at hs; rcases hs with rfl | rfl <;> (simp only [D, mem_insert, mem_union]; tauto)⟩
          · rcases mem_union.mp h2 with hD1 | hD2
            · obtain ⟨p, hp⟩ := hD1conn.2 t hD1 wa hwaD1
              have hpD : ReachIn G D t wa := ⟨p, fun s hs => mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ (hp s hs)))⟩
              exact rIn_trans G D hpD ⟨Walk.cons huwa.symm Walk.nil, fun s hs => by simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false] at hs; rcases hs with rfl | rfl; exact mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ hwaD1)); exact mem_insert_self _ _⟩
            · obtain ⟨p, hp⟩ := hD2conn.2 t hD2 v2 hv2D2
              have hpD : ReachIn G D t v2 := ⟨p, fun s hs => mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ (hp s hs)))⟩
              exact rIn_trans G D hpD ⟨Walk.cons huv2.symm Walk.nil, fun s hs => by simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false] at hs; rcases hs with rfl | rfl; exact mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ hv2D2)); exact mem_insert_self _ _⟩
        intro x hx y hy; exact rIn_trans G D (hreach x hx) (rIn_symm G D (hreach y hy))
      have hDdom : IsDomSet G D := fun v => by
        by_cases hvz : v = z; exact ⟨w, by simp [D], by rw [hvz]; exact mem_insert_of_mem ((G.mem_neighborFinset z w).mpr hwz)⟩
        by_cases hvu : v = u; exact ⟨u, by simp [D], by rw [hvu]; exact mem_insert_self _ _⟩
        rcases hp v hvz hvu with hva | hvb
        · by_cases hvA1 : v ∈ A1
          · rcases hD1dom v hvA1 with h1 | ⟨d, hd, hdv⟩
            · exact ⟨v, mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ h1)), mem_insert_self _ _⟩
            · exact ⟨d, mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ hd)), mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
          · rcases hD2dom v (mem_sdiff.mpr ⟨hva, hvA1⟩) with h1 | ⟨d, hd, hdv⟩
            · exact ⟨v, mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ h1)), mem_insert_self _ _⟩
            · exact ⟨d, mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ hd)), mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
        · rcases hw_dom_Cb v hvb with hvw | hwt
          · exact ⟨w, by simp [D], by rw [hvw]; exact mem_insert_self _ _⟩
          · exact ⟨w, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v w).mpr hwt.symm)⟩
      exact hLs_cds D hDc hDconn hDdom
  have hC0_6 : 6 ≤ C0.card := by
    by_contra hlt; have h5 : C0.card = 5 := by omega
    exact hCb_ne5 C1 C0 hz1 hz0 hu1 hu0 hdisj.symm (fun v hvz hvu => (hpart v hvz hvu).symm)
      (by omega) (fun a ha b hb h => hno01 b hb a ha h.symm) hC1_ge hC0_ge hC1_min hC0_min h5
  have hC1_6 : 6 ≤ C1.card := by
    by_contra hlt; have h5 : C1.card = 5 := by omega
    exact hCb_ne5 C0 C1 hz0 hz1 hu0 hu1 hdisj hpart hcard_sum hno01 hC0_ge hC1_ge hC0_min hC1_min h5
  -- Helper: Ua = ∅ case (Ca has 0 edges to u -> Ca.card >= 7, Cb.card <= 11):
  have hU_empty : ∀ (Ca Cb : Finset V), z ∉ Ca → z ∉ Cb → u ∉ Ca → u ∉ Cb → Disjoint Ca Cb →
      (∀ v : V, v ≠ z → v ≠ u → v ∈ Ca ∨ v ∈ Cb) →
      Ca.card + Cb.card + 2 = Fintype.card V → (∀ a ∈ Ca, ∀ b ∈ Cb, ¬ G.Adj a b) →
      6 ≤ Ca.card → 6 ≤ Cb.card →
      (∀ v ∈ Ca, 4 ≤ (G.neighborFinset v ∩ Ca).card) → (∀ v ∈ Cb, 4 ≤ (G.neighborFinset v ∩ Cb).card) →
      G.neighborFinset u ∩ Ca = ∅ → IsTraceable G := by
    intro Ca Cb hza hzb hua hub hdj hp hcs hnab hCa6 hCb6 hCa_min hCb_min hUa_e
    have hCa_no_u : ∀ v ∈ Ca, ¬ G.Adj u v := fun v hv huv =>
      notMem_empty v (hUa_e ▸ mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr huv, hv⟩)
    have hCa_min5 : ∀ v ∈ Ca, 5 ≤ (G.neighborFinset v ∩ Ca).card := fun v hv => by
      have h1 := hside_deg Ca Cb hza hua hp hnab v hv
      have hnu : v ∉ G.neighborFinset u ∩ Ca := fun h => hCa_no_u v hv ((G.mem_neighborFinset u v).mp (mem_inter.mp h).1)
      simp only [hnu, ↓reduceIte] at h1; split_ifs at h1 <;> omega
    have hCa_min6_off : ∀ v ∈ Ca, ¬ G.Adj z v → 6 ≤ (G.neighborFinset v ∩ Ca).card := fun v hv hnz => by
      have h1 := hside_deg Ca Cb hza hua hp hnab v hv
      have hnu : v ∉ G.neighborFinset u ∩ Ca := fun h => hCa_no_u v hv ((G.mem_neighborFinset u v).mp (mem_inter.mp h).1)
      have hnz' : v ∉ G.neighborFinset z ∩ Ca := fun h => hnz ((G.mem_neighborFinset z v).mp (mem_inter.mp h).1)
      simp only [hnu, hnz', ↓reduceIte] at h1; exact h1
    have hZa_ne : (G.neighborFinset z ∩ Ca).Nonempty := by
      obtain ⟨a0, ha0⟩ := card_pos.mp (by omega : 0 < Ca.card)
      obtain ⟨y, hy, x, hx, hnx, hyx⟩ := exists_edge_leaving_sub_s6 G Finset.univ Ca hUnivConn (subset_univ Ca) ha0 (mem_univ z) hza
      by_cases hxz : x = z; rw [hxz] at hyx; exact ⟨y, mem_inter.mpr ⟨(G.mem_neighborFinset z y).mpr hyx.symm, hy⟩⟩
      by_cases hxu : x = u; rw [hxu] at hyx; exact absurd hyx.symm (hCa_no_u y hy)
      rcases hp x hxz hxu with hxCa | hxCb; exact absurd hxCa hnx; exact absurd hyx (hnab y hy x hxCb)
    have hZa_le5 : (G.neighborFinset z ∩ Ca).card ≤ 5 := by have := hZ_sum Ca Cb hdj; omega
    have hCa_ge7 : 7 ≤ Ca.card := by
      by_contra hlt; have hCa_6 : Ca.card = 6 := by omega
      have hsub : Ca ⊆ G.neighborFinset z ∩ Ca := fun v hv => by
        by_contra hnv
        have hnz : ¬ G.Adj z v := fun h => hnv (mem_inter.mpr ⟨(G.mem_neighborFinset z v).mpr h, hv⟩)
        have h1 := hCa_min6_off v hv hnz
        have h2 : G.neighborFinset v ∩ Ca ⊆ Ca.erase v := fun t ht =>
          mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset v t).mp (mem_inter.mp ht).1)).symm, (mem_inter.mp ht).2⟩
        have h3 := card_le_card h2; rw [card_erase_of_mem hv, hCa_6] at h3; omega
      have hc := card_le_card hsub; omega
    have hCb_le11 : Cb.card ≤ 11 := by omega
    have hUb_ge5 : 5 ≤ (G.neighborFinset u ∩ Cb).card := by
      have hsub : G.neighborFinset u ⊆ insert z (G.neighborFinset u ∩ Cb) := fun t ht => by
        have hadj := (G.mem_neighborFinset u t).mp ht
        by_cases htz : t = z; rw [htz]; exact mem_insert_self _ _
        have htu : t ≠ u := hadj.ne.symm
        rcases hp t htz htu with hta | htb
        · exact absurd hadj (hCa_no_u t hta)
        · exact mem_insert_of_mem (mem_inter.mpr ⟨ht, htb⟩)
      have h1 := (card_le_card hsub).trans (card_insert_le z (G.neighborFinset u ∩ Cb))
      have hdeg := hrest u huz; rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
    have hZb_le4 : (G.neighborFinset z ∩ Cb).card ≤ 4 := by
      have := hZ_sum Ca Cb hdj; have := card_pos.mpr hZa_ne; omega
    have hCb_deg4_le4 : ((Cb : Finset V).filter (fun v => (G.neighborFinset v ∩ Cb).card = 4)).card ≤ 4 := by
      have hsub : Cb.filter (fun v => (G.neighborFinset v ∩ Cb).card = 4) ⊆ G.neighborFinset z ∩ Cb := fun v hv => by
        have hvC := (mem_filter.mp hv).1; have hv4 := (mem_filter.mp hv).2
        have h1 := hside_deg Cb Ca hzb hub (fun w hwz hwu => (hp w hwz hwu).symm)
          (fun a ha b hb h => hnab b hb a ha h.symm) v hvC
        by_contra hnv; simp only [hv4, hnv, ↓reduceIte] at h1; split_ifs at h1 <;> omega
      exact (card_le_card hsub).trans hZb_le4
    -- Helper: if Ca.card = 11, Ca has a HamCycle (or we prove exists_hamCycle_11 inline via exists_hamCycle_of_ore when closed!):
    have hCa_ham_end : ∃ z0 ∈ G.neighborFinset z ∩ Ca,
        ∃ Pa : PathVec G (Ca.card - 1), Pa.f (Fin.last _) = z0 ∧ ∀ i, Pa.f i ∈ Ca := by
      obtain ⟨z0, hz0_int⟩ := hZa_ne
      have hz0C := (mem_inter.mp hz0_int).2
      by_cases hCa10 : Ca.card ≤ 10
      · have hCyc : Nonempty (CycleVec (G.induce (Ca : Set V)) Ca.card) := by
          have ⟨Cyc⟩ := exists_hamCycle_of_ore (G.induce (Ca : Set V)) (by simp; omega)
            (fun x y _ _ => by
              simp [hdeg_induce]
              have := hCa_min5 x.1 x.2; have := hCa_min5 y.1 y.2; omega)
          exact ⟨(by simp : Fintype.card (Ca : Set V) = Ca.card) ▸ Cyc⟩
        obtain ⟨Cyc⟩ := hCyc
        exact ⟨z0, hz0_int, hamPath_end_of_hamCycle G Ca (by omega) Cyc z0 hz0C⟩
      · by_cases hCa11 : Ca.card = 11
        · let W := (Ca : Set V); let H := G.induce (Ca : Set V)
          have hcard11 : Fintype.card W = 11 := (by simp [hCa11] : Fintype.card (Ca : Set V) = 11)
          have hH5 : ∀ v : W, 5 ≤ H.degree v := fun v => by rw [hdeg_induce]; exact hCa_min5 v.1 v.2
          have hH_le5 : (Finset.univ.filter (fun v : W => H.degree v = 5)).card ≤ 5 := by
            have hsub : Finset.univ.filter (fun v : W => H.degree v = 5) ⊆
                (G.neighborFinset z ∩ Ca).attach.image (fun x => ⟨x.1, (mem_inter.mp x.2).2⟩) := fun v hv => by
              have hv5 := (mem_filter.mp hv).2; rw [hdeg_induce] at hv5
              have hvZ : v.1 ∈ G.neighborFinset z ∩ Ca := by
                by_contra hnv; have := hCa_min6_off v.1 v.2 (fun h => hnv (mem_inter.mpr ⟨(G.mem_neighborFinset z v.1).mpr h, v.2⟩)); omega
              exact mem_image.mpr ⟨⟨v.1, hvZ⟩, mem_attach _ _, Subtype.ext rfl⟩
            exact (card_le_card hsub).trans (card_image_le.trans (by rw [card_attach]; exact hZa_le5))
          have hbound : ∀ K : SimpleGraph W, [DecidableRel K.Adj] → K.edgeFinset.card ≤ 55 := fun K _ => by
            have hsum := K.sum_degrees_eq_twice_card_edges
            have hle : ∑ v : W, K.degree v ≤ 110 := by
              calc _ ≤ ∑ _v : W, 10 := sum_le_sum fun v _ => by have := K.degree_lt_card_verts v; omega
                _ = 110 := by simp [hcard11]
            have hsum' : ∑ v : W, K.degree v = 2 * K.edgeFinset.card := by convert K.sum_degrees_eq_twice_card_edges
            have hle' : 2 * K.edgeFinset.card ≤ 2 * 55 := by simpa [hsum'] using hle
            exact Nat.le_of_mul_le_mul_left hle' (by decide)
          have hCyc : Nonempty (CycleVec H 11) := by
            suffices hgen : ∀ m : ℕ, ∀ (K : SimpleGraph W) [DecidableRel K.Adj],
                55 - K.edgeFinset.card ≤ m → (∀ v : W, 5 ≤ K.degree v) →
                (Finset.univ.filter (fun v : W => K.degree v = 5)).card ≤ 5 → Nonempty (CycleVec K 11) from
              hgen (55 - H.edgeFinset.card) H (le_refl _) hH5 hH_le5
            intro m; induction m using Nat.strong_induction_on with
            | h m ih =>
              intro K _ hm hK5 hK_le5
              by_cases hclosed : ∀ x y : W, x ≠ y → ¬ K.Adj x y → K.degree x + K.degree y ≤ 10
              · let B := Finset.univ.filter (fun v : W => 6 ≤ K.degree v)
                have hB_ge6 : 6 ≤ B.card := by
                  have hdisj : Disjoint B (Finset.univ.filter (fun v : W => K.degree v = 5)) :=
                    Finset.disjoint_left.mpr fun t h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
                  have hun : B ∪ Finset.univ.filter (fun v : W => K.degree v = 5) = Finset.univ := by
                    ext t; simp only [B, mem_union, mem_filter, mem_univ, true_and, iff_true]; have := hK5 t; omega
                  have h1 := card_union_of_disjoint hdisj; rw [hun, card_univ, hcard11] at h1; omega
                have hB_univ : ∀ b ∈ B, K.degree b = 10 := fun b hb => by
                  have hsub : Finset.univ.erase b ⊆ K.neighborFinset b := fun t ht => by
                    by_contra hna; have := hclosed b t (mem_erase.mp ht).1.symm ((K.mem_neighborFinset b t).not.mp hna)
                    have := (mem_filter.mp hb).2; have := hK5 t; omega
                  have h1 := card_le_card hsub; rw [card_erase_of_mem (mem_univ b), card_univ, hcard11, K.card_neighborFinset_eq_degree] at h1
                  have := K.degree_lt_card_verts b; omega
                have hAll6 : ∀ v : W, 6 ≤ K.degree v := fun v => by
                  have hsub : B.erase v ⊆ K.neighborFinset v := fun t ht => by
                    by_contra hna; have := hclosed v t (mem_erase.mp ht).1.symm ((K.mem_neighborFinset v t).not.mp hna)
                    have := hB_univ t (erase_subset _ _ ht); have := hK5 v; omega
                  have h1 := card_le_card hsub; rw [K.card_neighborFinset_eq_degree] at h1
                  by_cases hvB : v ∈ B; rw [hB_univ v hvB]; omega
                  rw [erase_eq_of_notMem hvB] at h1; omega
                obtain ⟨C⟩ := exists_hamCycle_of_ore K (by omega) (fun x y _ _ => by have := hAll6 x; have := hAll6 y; omega)
                exact ⟨hcard11 ▸ C⟩
              · push Not at hclosed; obtain ⟨x, y, hxy, hnxy, hdeg11⟩ := hclosed
                let K' : SimpleGraph W := {
                  Adj := fun a b => K.Adj a b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x)
                  symm := ⟨fun a b h => by rcases h with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl h1.symm; exact Or.inr (Or.inr ⟨rfl, rfl⟩); exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
                  loopless := ⟨fun a h => by rcases h with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩; exact K.loopless.irrefl a h1; exact hxy (h1.symm.trans h2); exact hxy (h2.symm.trans h1)⟩
                }
                have hK'_deg : ∀ w : W, K.degree w ≤ K'.degree w := fun w => by
                  rw [← K.card_neighborFinset_eq_degree, ← K'.card_neighborFinset_eq_degree]
                  exact card_le_card fun t ht => (K'.mem_neighborFinset w t).mpr (Or.inl ((K.mem_neighborFinset w t).mp ht))
                have hK'5 : ∀ w : W, 5 ≤ K'.degree w := fun w => (hK5 w).trans (hK'_deg w)
                have hK'_le5 : (Finset.univ.filter (fun w : W => K'.degree w = 5)).card ≤ 5 :=
                  (card_le_card fun w hw => mem_filter.mpr ⟨mem_univ w, by
                    have := (mem_filter.mp hw).2; have := hK'_deg w; have := hK5 w; omega⟩).trans hK_le5
                have hK'_edge : K'.edgeFinset.card = K.edgeFinset.card + 1 := by
                  have heq : K'.edgeFinset = insert s(x, y) K.edgeFinset := by
                    ext e; induction e using Sym2.ind with
                    | _ a b =>
                      simp only [mem_insert, mem_edgeFinset, Sym2.eq_iff]
                      exact ⟨fun h => by rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inr h; exact Or.inl (Or.inl ⟨rfl, rfl⟩); exact Or.inl (Or.inr ⟨rfl, rfl⟩),
                        fun h => by rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | h; exact Or.inr (Or.inl ⟨rfl, rfl⟩); exact Or.inr (Or.inr ⟨rfl, rfl⟩); exact Or.inl h⟩
                  rw [heq, card_insert_of_notMem (fun h => hnxy (SimpleGraph.mem_edgeFinset.mp h))]
                have hm' : 55 - K'.edgeFinset.card < m := by have := hbound K; have := hbound K'; omega
                obtain ⟨C⟩ := ih (55 - K'.edgeFinset.card) hm' K' (le_refl _) hK'5 hK'_le5
                by_cases hC_ok : ∀ i : Fin 11, K.Adj (C.f i) (C.f ⟨(i.1 + 1) % 11, Nat.mod_lt _ (by omega)⟩)
                · exact ⟨{ hm := C.hm, f := C.f, inj := C.inj, adj := hC_ok }⟩
                · push Not at hC_ok; obtain ⟨i0, hi0⟩ := hC_ok
                  let r : Fin 11 := ⟨(i0.1 + 1) % 11, Nat.mod_lt _ (by omega)⟩
                  let R := C.rotate r
                  have hP_adj : ∀ t : Fin 10, K.Adj (R.f ⟨t.1, by omega⟩) (R.f ⟨t.1 + 1, by omega⟩) := fun t => by
                    have ht := t.2; have hadj := R.adj ⟨t.1, by omega⟩
                    have hstep : (⟨(t.1 + 1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = ⟨t.1 + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
                    rw [hstep] at hadj; rcases hadj with hK | ⟨h1, h2⟩ | ⟨h1, h2⟩
                    · exact hK
                    · exfalso
                      have hC_uv : (C.f i0 = x ∧ C.f r = y) ∨ (C.f i0 = y ∧ C.f r = x) := by
                        rcases C.adj i0 with hK0 | ⟨h1', h2'⟩ | ⟨h1', h2'⟩; exact absurd hK0 hi0; exact Or.inl ⟨h1', h2'⟩; exact Or.inr ⟨h1', h2'⟩
                      have hR_t : (R.f ⟨t.1, by omega⟩) = C.f ⟨(r.1 + t.1) % 11, Nat.mod_lt _ (by omega)⟩ := rfl
                      have he1 : (⟨(r.1 + t.1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = i0 ∨
                          (⟨(r.1 + t.1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = r := by
                        rcases hC_uv with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
                        · left; exact C.inj (hR_t.symm.trans (h1.trans hc1.symm))
                        · right; exact C.inj (hR_t.symm.trans (h1.trans hc2.symm))
                      rcases he1 with he | he
                      · have hval := congrArg Fin.val he; dsimp [r] at hval; have hi11 : i0.1 < 11 := i0.2; have ht10 : t.1 < 10 := t.2
                        rw [Nat.mod_add_mod] at hval
                        by_cases hlt : i0.1 + 1 + t.1 < 11; · rw [Nat.mod_eq_of_lt hlt] at hval; omega
                        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
                      · have hval := congrArg Fin.val he; dsimp at hval; have hr11 : r.1 < 11 := r.2; have ht10 : t.1 < 10 := t.2
                        have ht0 : t.1 = 0 := by
                          by_cases hlt : r.1 + t.1 < 11; · rw [Nat.mod_eq_of_lt hlt] at hval; omega
                          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
                        have hCr : C.f r = x := by rw [← he, ← hR_t]; exact h1
                        have hCi0 : C.f i0 = y := by rcases hC_uv with ⟨_, hc2⟩ | ⟨hc1, _⟩; exact absurd (hCr.symm.trans hc2) hxy; exact hc1
                        have hR1 : R.f ⟨t.1 + 1, by omega⟩ = C.f ⟨(r.1 + (t.1 + 1)) % 11, Nat.mod_lt _ (by omega)⟩ := rfl
                        have he2 : (⟨(r.1 + (t.1 + 1)) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = i0 := C.inj (hR1.symm.trans (h2.trans hCi0.symm))
                        have hval2 := congrArg Fin.val he2; dsimp [r] at hval2; have hi11 : i0.1 < 11 := i0.2
                        rw [Nat.mod_add_mod, ht0] at hval2
                        by_cases hlt2 : i0.1 + 1 + (0 + 1) < 11; · rw [Nat.mod_eq_of_lt hlt2] at hval2; omega
                        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval2; omega
                    · exfalso
                      have hC_uv : (C.f i0 = x ∧ C.f r = y) ∨ (C.f i0 = y ∧ C.f r = x) := by
                        rcases C.adj i0 with hK0 | ⟨h1', h2'⟩ | ⟨h1', h2'⟩; exact absurd hK0 hi0; exact Or.inl ⟨h1', h2'⟩; exact Or.inr ⟨h1', h2'⟩
                      have hR_t : (R.f ⟨t.1, by omega⟩) = C.f ⟨(r.1 + t.1) % 11, Nat.mod_lt _ (by omega)⟩ := rfl
                      have he1 : (⟨(r.1 + t.1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = i0 ∨
                          (⟨(r.1 + t.1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = r := by
                        rcases hC_uv with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
                        · right; exact C.inj (hR_t.symm.trans (h1.trans hc2.symm))
                        · left; exact C.inj (hR_t.symm.trans (h1.trans hc1.symm))
                      rcases he1 with he | he
                      · have hval := congrArg Fin.val he; dsimp [r] at hval; have hi11 : i0.1 < 11 := i0.2; have ht10 : t.1 < 10 := t.2
                        rw [Nat.mod_add_mod] at hval
                        by_cases hlt : i0.1 + 1 + t.1 < 11; · rw [Nat.mod_eq_of_lt hlt] at hval; omega
                        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
                      · have hval := congrArg Fin.val he; dsimp at hval; have hr11 : r.1 < 11 := r.2; have ht10 : t.1 < 10 := t.2
                        have ht0 : t.1 = 0 := by
                          by_cases hlt : r.1 + t.1 < 11; · rw [Nat.mod_eq_of_lt hlt] at hval; omega
                          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
                        have hCr : C.f r = y := by rw [← he, ← hR_t]; exact h1
                        have hCi0 : C.f i0 = x := by rcases hC_uv with ⟨hc1, _⟩ | ⟨_, hc2⟩; exact hc1; exact absurd (hc2.symm.trans hCr) hxy
                        have hR1 : R.f ⟨t.1 + 1, by omega⟩ = C.f ⟨(r.1 + (t.1 + 1)) % 11, Nat.mod_lt _ (by omega)⟩ := rfl
                        have he2 : (⟨(r.1 + (t.1 + 1)) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = i0 := C.inj (hR1.symm.trans (h2.trans hCi0.symm))
                        have hval2 := congrArg Fin.val he2; dsimp [r] at hval2; have hi11 : i0.1 < 11 := i0.2
                        rw [Nat.mod_add_mod, ht0] at hval2
                        by_cases hlt2 : i0.1 + 1 + (0 + 1) < 11; · rw [Nat.mod_eq_of_lt hlt2] at hval2; omega
                        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval2; omega
                  let P : PathVec K 10 := {
                    f := fun t => R.f ⟨t.1, by omega⟩
                    inj := fun a b hab => Fin.ext (by have := congrArg Fin.val (R.inj hab); dsimp at this; exact this)
                    adj := fun t => hP_adj t
                  }
                  have hP0_uv : (P.f 0 = x ∧ P.f (Fin.last 10) = y) ∨ (P.f 0 = y ∧ P.f (Fin.last 10) = x) := by
                    have hC_uv : (C.f i0 = x ∧ C.f r = y) ∨ (C.f i0 = y ∧ C.f r = x) := by
                      rcases C.adj i0 with hK0 | ⟨h1', h2'⟩ | ⟨h1', h2'⟩; exact absurd hK0 hi0; exact Or.inl ⟨h1', h2'⟩; exact Or.inr ⟨h1', h2'⟩
                    have hP0 : P.f 0 = C.f r := by dsimp [P, R, CycleVec.rotate]; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt r.2]
                    have hPl : P.f (Fin.last 10) = C.f i0 := by
                      dsimp [P, R, CycleVec.rotate, Fin.last]; congr 1; apply Fin.ext; dsimp [r]; have := i0.2
                      have h1 : ((i0.1 + 1) % 11 + 10) % 11 = (i0.1 + 1 + 10) % 11 := Nat.mod_add_mod _ _ _
                      have h2 : (i0.1 + 1 + 10) % 11 = i0.1 := by rw [show i0.1 + 1 + 10 = i0.1 + 11 by omega, Nat.add_mod_right]; exact Nat.mod_eq_of_lt i0.2
                      rw [h1, h2]
                    rw [hP0, hPl]; rcases hC_uv with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩; exact Or.inr ⟨hc2, hc1⟩; exact Or.inl ⟨hc2, hc1⟩
                  have hdeg_sum : 11 ≤ K.degree (P.f 0) + K.degree (P.f (Fin.last 10)) := by
                    rcases hP0_uv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> omega
                  have hP_bij : Function.Bijective P.f := (Fintype.bijective_iff_injective_and_card P.f).mpr ⟨P.inj, by simp [hcard11]⟩
                  obtain ⟨j, h0j, hj10⟩ := ore_pigeonhole_on_path K P (fun u _ => hP_bij.2 u) (fun u _ => hP_bij.2 u) hdeg_sum
                  exact ⟨{
                    hm := by decide
                    f := fun i => if h : i.1 ≤ j.1 then P.f ⟨i.1, by omega⟩ else P.f ⟨10 + j.1 + 1 - i.1, by omega⟩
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
                      · have hi1 : i.1 + 1 ≤ j.1 := by omega
                        have hmod : (i.1 + 1) % 11 = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
                        simp only [hmod]; rw [dif_pos (by omega : i.1 ≤ j.1), dif_pos hi1]; exact P.adj ⟨i.1, by omega⟩
                      · by_cases hij : i.1 = j.1
                        · have h1 : ¬ (j.1 + 1 ≤ j.1) := by omega
                          have hmod : (i.1 + 1) % 11 = j.1 + 1 := by rw [hij]; exact Nat.mod_eq_of_lt (by omega)
                          simp only [hmod]; rw [dif_pos (by omega : i.1 ≤ j.1), dif_neg h1]
                          convert hj10 using 2; exact Fin.ext hij; exact Fin.ext (by simp [Fin.last])
                        · by_cases h10 : i.1 = 10
                          · have h1 : ¬ (i.1 ≤ j.1) := by omega
                            have h0 : (0 : ℕ) ≤ j.1 := Nat.zero_le _
                            have hmod : (i.1 + 1) % 11 = 0 := by rw [h10]
                            simp only [hmod]; rw [dif_neg h1, dif_pos h0]
                            have heq : (⟨10 + j.1 + 1 - i.1, by omega⟩ : Fin 11) = j.succ := Fin.ext (by simp; omega)
                            have heq0 : (⟨0, by omega⟩ : Fin 11) = 0 := rfl
                            rw [heq, heq0]; exact h0j.symm
                          · have h1 : ¬ (i.1 ≤ j.1) := by omega
                            have h2 : ¬ (i.1 + 1 ≤ j.1) := by omega
                            have hmod : (i.1 + 1) % 11 = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
                            simp only [hmod]; rw [dif_neg h1, dif_neg h2]
                            have ha := P.adj ⟨10 + j.1 + 1 - (i.1 + 1), by omega⟩
                            convert ha.symm using 2
                            · exact Fin.ext (by simp; omega)
                            · exact Fin.ext rfl
                  }⟩
          obtain ⟨Cyc⟩ := hCyc
          exact ⟨z0, hz0_int, hamPath_end_of_hamCycle G Ca (by omega) (hCa11 ▸ Cyc) z0 hz0C⟩
        · have hCa12 : Ca.card = 12 := by omega
          have hCb6 : Cb.card = 6 := by omega
          have hΔ8 : Δ = 8 := by omega
          let W := (Ca : Set V); let H := G.induce (Ca : Set V)
          have hcard12 : Fintype.card W = 12 := (by simp [hCa12] : Fintype.card (Ca : Set V) = 12)
          have hH5 : ∀ v : W, 5 ≤ H.degree v := fun v => by rw [hdeg_induce]; exact hCa_min5 v.1 v.2
          have hH_le5 : (Finset.univ.filter (fun v : W => H.degree v = 5)).card ≤ 5 := by
            have hsub : Finset.univ.filter (fun v : W => H.degree v = 5) ⊆
                (G.neighborFinset z ∩ Ca).attach.image (fun x => ⟨x.1, (mem_inter.mp x.2).2⟩) := fun v hv => by
              have hv5 := (mem_filter.mp hv).2; rw [hdeg_induce] at hv5
              have hvZ : v.1 ∈ G.neighborFinset z ∩ Ca := by
                by_contra hnv; have := hCa_min6_off v.1 v.2 (fun h => hnv (mem_inter.mpr ⟨(G.mem_neighborFinset z v.1).mpr h, v.2⟩)); omega
              exact mem_image.mpr ⟨⟨v.1, hvZ⟩, mem_attach _ _, Subtype.ext rfl⟩
            exact (card_le_card hsub).trans (card_image_le.trans (by rw [card_attach]; exact hZa_le5))
          rcases exists_hamCycle_12_or_cut_deg5 H hcard12 hH5 hH_le5 with hC | ⟨A5, B11, B6, hAeq, hA5, hB11_1, hB11_5, hB11_4, hB6c, hdj12, hdj13, hdj23, hun, hB6adj, hB11adj, _⟩
          · obtain ⟨Cyc⟩ := hC; exact ⟨z0, hz0_int, hamPath_end_of_hamCycle G Ca (by omega) (hCa12 ▸ Cyc) z0 hz0C⟩
          · exfalso
            have hA5_Z : A5.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ G.neighborFinset z ∩ Ca := fun v hv => by
              obtain ⟨w, hw, rfl⟩ := mem_map.mp hv
              have hw5 := (mem_filter.mp (hAeq ▸ hw)).2; rw [hdeg_induce] at hw5
              by_contra hnv; have := hCa_min6_off w.1 w.2 (fun h => hnv (mem_inter.mpr ⟨(G.mem_neighborFinset z w.1).mpr h, w.2⟩)); omega
            have hZa_eq5 : (G.neighborFinset z ∩ Ca).card = 5 := by
              have := card_le_card hA5_Z; rw [card_map, hA5] at this; omega
            have hZb_e : G.neighborFinset z ∩ Cb = ∅ := eq_empty_iff_forall_notMem.mpr fun w hw => by
              have h1 := hZ_sum Ca Cb hdj; have h2 := card_pos.mpr ⟨w, hw⟩; omega
            have hzu : G.Adj z u := by
              obtain ⟨y, hy, x, hx, hnx, hyx⟩ := exists_edge_leaving_sub_s6 G Finset.univ (insert u Cb) hUnivConn
                (subset_univ _) (mem_insert_self u Cb) (mem_univ z) (by simp [huz.symm, hzb])
              rcases mem_insert.mp hy with hyu | hyCb
              · by_cases hxz : x = z; rw [hxz, hyu] at hyx; exact hyx.symm
                by_cases hxu : x = u; exact absurd (hxu.trans hyu.symm) (G.ne_of_adj hyx).symm
                rcases hp x hxz hxu with hxa | hxb
                · exact absurd (hyu ▸ hyx) (hCa_no_u x hxa)
                · exact absurd (mem_insert_of_mem hxb) hnx
              · by_cases hxz : x = z
                · rw [hxz] at hyx; exact absurd (mem_inter.mpr ⟨(G.mem_neighborFinset z y).mpr hyx.symm, hyCb⟩) (hZb_e ▸ notMem_empty y)
                · by_cases hxu : x = u
                  · exact absurd (hxu ▸ mem_insert_self u Cb) hnx
                  · rcases hp x hxz hxu with hxa | hxb
                    · exact absurd hyx.symm (hnab x hxa y hyCb)
                    · exact absurd (mem_insert_of_mem hxb) hnx
            have hCb_all_u : ∀ w ∈ Cb, G.Adj u w := fun w hw => by
              by_contra hnw
              have hsub : G.neighborFinset w ⊆ Cb.erase w := fun t ht => by
                have hwt := (G.mem_neighborFinset w t).mp ht
                by_cases htz : t = z; rw [htz] at hwt; exact absurd (mem_inter.mpr ⟨(G.mem_neighborFinset z w).mpr hwt.symm, hw⟩) (hZb_e ▸ notMem_empty w)
                by_cases htu : t = u; subst htu; exact absurd hwt.symm hnw
                rcases hp t htz htu with hta | htb; exact absurd hwt.symm (hnab t hta w hw)
                exact mem_erase.mpr ⟨hwt.ne.symm, htb⟩
              have h1 := card_le_card hsub; rw [card_erase_of_mem hw, hCb6] at h1
              have hdeg := hrest w (fun h => hzb (h ▸ hw)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
            obtain ⟨b1, hb1⟩ := card_pos.mp (by omega : 0 < B11.card)
            obtain ⟨x, hxB6⟩ := card_pos.mp (by omega : 0 < B6.card)
            obtain ⟨a0, ha0A5⟩ := card_pos.mp (by omega : 0 < A5.card)
            have hA5_eq_Z : A5.map ⟨Subtype.val, Subtype.val_injective⟩ = G.neighborFinset z ∩ Ca :=
              eq_of_subset_of_card_le hA5_Z (by rw [card_map, hA5, hZa_eq5])
            have ha0_Z : a0.1 ∈ G.neighborFinset z ∩ Ca := hA5_eq_Z ▸ mem_map.mpr ⟨a0, ha0A5, rfl⟩
            have hza0 : G.Adj z a0.1 := (G.mem_neighborFinset z a0.1).mp (mem_inter.mp ha0_Z).1
            have hb1x : G.Adj b1.1 x.1 := (hB6adj x hxB6 b1 (mem_union_left _ hb1) (fun h => Finset.disjoint_left.mp hdj23 hb1 (h ▸ hxB6))).symm
            have hb1a0 : G.Adj b1.1 a0.1 := hB11adj b1 hb1 a0 ha0A5
            let D : Finset V := {b1.1, x.1, a0.1, z, u}
            have hDc : D.card ≤ Δ := by
              have h1 := card_insert_le b1.1 {x.1, a0.1, z, u}; have h2 := card_insert_le x.1 {a0.1, z, u}
              have h3 := card_insert_le a0.1 {z, u}; have h4 := card_insert_le z {u}; simp at h4; dsimp [D]; omega
            have hDconn : IsConnectedSet G D := by
              have hc1 := isConnectedSet_pair_s6 G hb1x
              have hc2 := isConnectedSet_insert_of_adj G hc1 (mem_insert_self b1.1 _) hb1a0.symm
              have hc3 := isConnectedSet_insert_of_adj G hc2 (mem_insert_self a0.1 _) hza0
              have hc4 := isConnectedSet_insert_of_adj G hc3 (mem_insert_self z _) hzu.symm
              convert hc4 using 1; ext t; simp only [D, mem_insert, mem_singleton]; by_cases c1 : t = u <;> by_cases c2 : t = z <;> by_cases c3 : t = a0.1 <;> by_cases c4 : t = b1.1 <;> by_cases c5 : t = x.1 <;> simp [c1, c2, c3, c4, c5]
            have hDdom : IsDomSet G D := fun v => by
              by_cases hvz : v = z; exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self _ _⟩
              by_cases hvu : v = u; exact ⟨u, by simp [D], by rw [hvu]; exact mem_insert_self _ _⟩
              rcases hp v hvz hvu with hva | hvb
              · have hvw : (⟨v, hva⟩ : W) ∈ A5 ∪ B11 ∪ B6 := hun ▸ mem_univ _
                rcases mem_union.mp hvw with h1 | hvB6
                · rcases mem_union.mp h1 with hvA5 | hvB11
                  · exact ⟨b1.1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v b1.1).mpr (hB11adj b1 hb1 ⟨v, hva⟩ hvA5).symm)⟩
                  · by_cases hvb1 : (⟨v, hva⟩ : W) = b1
                    · exact ⟨b1.1, by simp [D], by rw [show v = b1.1 from congrArg Subtype.val hvb1]; exact mem_insert_self _ _⟩
                    · exact ⟨x.1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v x.1).mpr (hB6adj x hxB6 ⟨v, hva⟩ (mem_union_left _ hvB11) (fun h => Finset.disjoint_left.mp hdj23 hvB11 (h ▸ hxB6))).symm)⟩
                · by_cases hvx : (⟨v, hva⟩ : W) = x
                  · exact ⟨x.1, by simp [D], by rw [show v = x.1 from congrArg Subtype.val hvx]; exact mem_insert_self _ _⟩
                  · exact ⟨x.1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v x.1).mpr (hB6adj x hxB6 ⟨v, hva⟩ (mem_union_right _ hvB6) (Ne.symm hvx)).symm)⟩
              · exact ⟨u, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v u).mpr (hCb_all_u v hvb).symm)⟩
            exact hLs_cds D hDc hDconn hDdom
    obtain ⟨z0, hz0_int, Pa, hPa_end, hPaC⟩ := hCa_ham_end
    have hz0C := (mem_inter.mp hz0_int).2; have hzz0 := (G.mem_neighborFinset z z0).mp (mem_inter.mp hz0_int).1
    have hsplice_zu : ∀ (u1 : V), u1 ∈ Cb → G.Adj u u1 → G.Adj z u →
        (∃ Pb : PathVec G (Cb.card - 1), Pb.f 0 = u1 ∧ ∀ i, Pb.f i ∈ Cb) → IsTraceable G := by
      intro u1 hu1C huu1 hzu ⟨Pb, hPb0, hPbC⟩
      let Qa := Pa.snocTail z (fun i h => hza (h ▸ hPaC i)) (hPa_end ▸ hzz0.symm)
      let Qb := Pb.consHead u (fun i h => hub (h ▸ hPbC i)) (hPb0 ▸ huu1)
      have hQal : Qa.f (Fin.last _) = z := by simp [Qa, PathVec.snocTail]
      have hQb0 : Qb.f 0 = u := by simp [Qb, PathVec.consHead]
      have hQdisj : ∀ i j, Qa.f i ≠ Qb.f j := fun i j => by
        dsimp only [Qa, Qb, PathVec.snocTail, PathVec.consHead]
        split_ifs with h1 h2 h2
        · exact fun h => hua (h ▸ hPaC _)
        · exact fun h => (Finset.disjoint_left.mp hdj) (hPaC _) (h ▸ hPbC _)
        · exact huz.symm
        · exact fun h => hzb (h ▸ hPbC _)
      exact isTraceable_of_pathVec_card G (Qa.appendEdge Qb hQdisj (by rw [hQal, hQb0]; exact hzu)) (by omega)
    have hsplice_z_Cb_u : ∀ (z1 u1 : V), z1 ∈ Cb → u1 ∈ Cb → G.Adj z z1 → G.Adj u u1 →
        (∃ Pb : PathVec G (Cb.card - 1), Pb.f 0 = z1 ∧ Pb.f (Fin.last _) = u1 ∧ ∀ i, Pb.f i ∈ Cb) → IsTraceable G := by
      intro z1 u1 hz1C hu1C hzz1 huu1 ⟨Pb, hPb0, hPbl, hPbC⟩
      let Qa := Pa.snocTail z (fun i h => hza (h ▸ hPaC i)) (hPa_end ▸ hzz0.symm)
      let Qb := Pb.snocTail u (fun i h => hub (h ▸ hPbC i)) (hPbl ▸ huu1.symm)
      have hQal : Qa.f (Fin.last _) = z := by simp [Qa, PathVec.snocTail]
      have hQb0 : Qb.f 0 = z1 := by
        dsimp only [Qb, PathVec.snocTail]
        rw [dif_pos (by simp)]; convert hPb0 using 2; exact Fin.ext (by simp)
      have hQdisj : ∀ i j, Qa.f i ≠ Qb.f j := fun i j => by
        dsimp only [Qa, Qb, PathVec.snocTail]
        split_ifs with h1 h2 h2
        · exact fun h => (Finset.disjoint_left.mp hdj) (hPaC _) (h ▸ hPbC _)
        · exact fun h => hua (h ▸ hPaC _)
        · exact fun h => hzb (h ▸ hPbC _)
        · exact huz.symm
      exact isTraceable_of_pathVec_card G (Qa.appendEdge Qb hQdisj (by rw [hQal, hQb0]; exact hzz1)) (by omega)
    by_cases hzu : G.Adj z u
    · by_cases hCb_le9 : Cb.card ≤ 9
      · obtain ⟨u1, hu1⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset u ∩ Cb).card)
        have hu1C := (mem_inter.mp hu1).2; have huu1 := (G.mem_neighborFinset u u1).mp (mem_inter.mp hu1).1
        have hCyc_or_path : ∃ Pb : PathVec G (Cb.card - 1), Pb.f 0 = u1 ∧ ∀ i, Pb.f i ∈ Cb := by
          by_cases hCb8 : Cb.card ≤ 8
          · have ⟨Cyc⟩ := exists_hamCycle_of_ore (G.induce (Cb : Set V)) (by simp; omega)
              (fun x y _ _ => by simp [hdeg_induce]; have := hCb_min x.1 x.2; have := hCb_min y.1 y.2; omega)
            exact hamPath_start_of_hamCycle G Cb (by omega) ((by simp : Fintype.card (Cb : Set V) = Cb.card) ▸ Cyc) u1 hu1C
          · have hCb9 : Cb.card = 9 := by omega
            have hH4 : ∀ v : (Cb : Set V), 4 ≤ (G.induce (Cb : Set V)).degree v := fun v => by rw [hdeg_induce]; exact hCb_min v.1 v.2
            have hH_le4 : (Finset.univ.filter (fun v : (Cb : Set V) => (G.induce (Cb : Set V)).degree v = 4)).card ≤ 4 := by
              have hsub : Finset.univ.filter (fun v : (Cb : Set V) => (G.induce (Cb : Set V)).degree v = 4) ⊆
                  (Cb.filter (fun v => (G.neighborFinset v ∩ Cb).card = 4)).attach.image (fun x => ⟨x.1, (mem_filter.mp x.2).1⟩) := fun v hv => by
                have hv4 := (mem_filter.mp hv).2; rw [hdeg_induce] at hv4
                exact mem_image.mpr ⟨⟨v.1, mem_filter.mpr ⟨v.2, hv4⟩⟩, mem_attach _ _, Subtype.ext rfl⟩
              exact (card_le_card hsub).trans (card_image_le.trans (by rw [card_attach]; exact hCb_deg4_le4))
            obtain ⟨Cyc⟩ := exists_hamCycle_9_of_deg4_le4 (G.induce (Cb : Set V)) (by simp [hCb9] : Fintype.card (Cb : Set V) = 9) hH4 hH_le4
            exact hamPath_start_of_hamCycle G Cb (by omega) (hCb9 ▸ Cyc) u1 hu1C
        exact hsplice_zu u1 hu1C huu1 hzu hCyc_or_path
      · by_cases hCb10 : Cb.card = 10
        · by_cases hZb_e : G.neighborFinset z ∩ Cb = ∅
          · have hCb_min5 : ∀ v ∈ Cb, 5 ≤ (G.neighborFinset v ∩ Cb).card := fun v hv => by
              have h1 := hside_deg Cb Ca hzb hub (fun w hwz hwu => (hp w hwz hwu).symm) (fun a ha b hb h => hnab b hb a ha h.symm) v hv
              have hnv : v ∉ G.neighborFinset z ∩ Cb := fun h => notMem_empty v (hZb_e ▸ h)
              simp only [hnv, ↓reduceIte] at h1; split_ifs at h1 <;> omega
            obtain ⟨Cyc⟩ := exists_hamCycle_of_ore (G.induce (Cb : Set V)) (by simp [hCb10])
              (fun x y _ _ => by simp [hdeg_induce, hCb10]; have := hCb_min5 x.1 x.2; have := hCb_min5 y.1 y.2; omega)
            obtain ⟨u1, hu1⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset u ∩ Cb).card)
            exact hsplice_zu u1 (mem_inter.mp hu1).2 ((G.mem_neighborFinset u u1).mp (mem_inter.mp hu1).1) hzu
              (hamPath_start_of_hamCycle G Cb (by omega) ((by simp : Fintype.card (Cb : Set V) = Cb.card) ▸ Cyc) u1 (mem_inter.mp hu1).2)
          · have hZb_ne : (G.neighborFinset z ∩ Cb).Nonempty := nonempty_iff_ne_empty.mpr hZb_e
            have hCb_conn : (G.induce (Cb : Set V)).Connected := by
              by_contra hnc
              obtain ⟨z1, hz1⟩ := hZb_ne
              let A1' : Finset V := (Cb.attach.filter (fun y => (G.induce (Cb : Set V)).Reachable
                ⟨z1, (mem_inter.mp hz1).2⟩ ⟨y.1, y.2⟩)).map ⟨Subtype.val, Subtype.val_injective⟩
              have hA1'_sub : A1' ⊆ Cb := fun t ht => by obtain ⟨y, _, rfl⟩ := mem_map.mp ht; exact y.2
              have hno12 : ∀ x ∈ A1', ∀ y ∈ Cb \ A1', ¬ G.Adj x y := fun x hx y hy hxy => by
                obtain ⟨⟨x', hx'⟩, hx1, rfl⟩ := mem_map.mp hx
                have hyC := (mem_sdiff.mp hy).1; have hyn := (mem_sdiff.mp hy).2
                have hadj : (G.induce (Cb : Set V)).Adj ⟨x', hx'⟩ ⟨y, hyC⟩ := hxy
                exact hyn (mem_map.mpr ⟨⟨y, hyC⟩, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hx1).2.trans hadj.reachable⟩, rfl⟩)
              have hA2_ne : (Cb \ A1').Nonempty := by
                by_contra h0; rw [not_nonempty_iff_eq_empty] at h0
                have heq : A1' = Cb := eq_of_subset_of_card_le hA1'_sub (by have := card_sdiff_of_subset hA1'_sub; rw [h0, card_empty] at this; omega)
                apply hnc; haveI : Nonempty (Cb : Set V) := ⟨⟨z1, (mem_inter.mp hz1).2⟩⟩; refine SimpleGraph.Connected.mk fun x y => ?_
                have hxA : x.1 ∈ A1' := by rw [heq]; exact x.2
                have hyA : y.1 ∈ A1' := by rw [heq]; exact y.2
                obtain ⟨⟨x', hx'⟩, hx1', hxe⟩ := mem_map.mp hxA
                obtain ⟨⟨y', hy'⟩, hy1', hye⟩ := mem_map.mp hyA
                have hsub_r : ∀ {a b : (Cb : Set V)}, a = b → (G.induce (Cb : Set V)).Reachable a b := fun h => h ▸ SimpleGraph.Reachable.refl _
                exact (hsub_r (Subtype.ext hxe.symm)).trans ((mem_filter.mp hx1').2.symm.trans ((mem_filter.mp hy1').2.trans (hsub_r (Subtype.ext hye))))
              have hA1_5 : 5 ≤ A1'.card := by
                have hz1A : z1 ∈ A1' := mem_map.mpr ⟨⟨z1, (mem_inter.mp hz1).2⟩, mem_filter.mpr ⟨mem_attach _ _, SimpleGraph.Reachable.refl _⟩, rfl⟩
                have hsub : insert z1 (G.neighborFinset z1 ∩ Cb) ⊆ A1' := insert_subset hz1A fun t ht => by
                  by_contra hnt; exact hno12 z1 hz1A t (mem_sdiff.mpr ⟨(mem_inter.mp ht).2, hnt⟩) ((G.mem_neighborFinset z1 t).mp (mem_inter.mp ht).1)
                have hzn : z1 ∉ G.neighborFinset z1 ∩ Cb := fun h => G.irrefl ((G.mem_neighborFinset z1 z1).mp (mem_inter.mp h).1)
                have h1 := card_le_card hsub; rw [card_insert_of_notMem hzn] at h1; have := hCb_min z1 (mem_inter.mp hz1).2; omega
              have hA2_5 : 5 ≤ (Cb \ A1').card := by
                obtain ⟨y, hy⟩ := hA2_ne
                have hsub : insert y (G.neighborFinset y ∩ Cb) ⊆ Cb \ A1' := insert_subset hy fun t ht =>
                  mem_sdiff.mpr ⟨(mem_inter.mp ht).2, fun ht1 => hno12 t ht1 y hy ((G.mem_neighborFinset y t).mp (mem_inter.mp ht).1).symm⟩
                have hyn : y ∉ G.neighborFinset y ∩ Cb := fun h => G.irrefl ((G.mem_neighborFinset y y).mp (mem_inter.mp h).1)
                have h1 := card_le_card hsub; rw [card_insert_of_notMem hyn] at h1; have := hCb_min y (mem_sdiff.mp hy).1; omega
              have hA1_eq5 : A1'.card = 5 := by have := card_sdiff_of_subset hA1'_sub; omega
              have hsub4 : A1' ⊆ Cb.filter (fun v => (G.neighborFinset v ∩ Cb).card = 4) := fun v hv => by
                have hsub : G.neighborFinset v ∩ Cb ⊆ A1'.erase v := fun t ht =>
                  mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset v t).mp (mem_inter.mp ht).1)).symm,
                    by by_contra hnt; exact hno12 v hv t (mem_sdiff.mpr ⟨(mem_inter.mp ht).2, hnt⟩) ((G.mem_neighborFinset v t).mp (mem_inter.mp ht).1)⟩
                have h1 := card_le_card hsub; rw [card_erase_of_mem hv, hA1_eq5] at h1; have := hCb_min v (hA1'_sub hv)
                exact mem_filter.mpr ⟨hA1'_sub hv, by omega⟩
              have hc := (card_le_card hsub4).trans hCb_deg4_le4; omega
            rcases exists_hamCycle_or_cds_10 G Cb (G.neighborFinset z ∩ Cb) (G.neighborFinset u ∩ Cb) hCb10 hCb_conn
                inter_subset_right inter_subset_right hZb_ne (card_pos.mp (by omega)) (by omega)
                (fun v hv => hside_deg Cb Ca hzb hub (fun w hwz hwu => (hp w hwz hwu).symm) (fun a ha b hb h => hnab b hb a ha h.symm) v hv) with hC | ⟨Db, hDbC, hDbc, hDbconn, hDbz, hDbu, hDbdom⟩
            · obtain ⟨Cyc⟩ := hC; obtain ⟨u1, hu1⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset u ∩ Cb).card)
              exact hsplice_zu u1 (mem_inter.mp hu1).2 ((G.mem_neighborFinset u u1).mp (mem_inter.mp hu1).1) hzu (hamPath_start_of_hamCycle G Cb (by omega) (hCb10 ▸ Cyc) u1 (mem_inter.mp hu1).2)
            · exfalso
              have hCa_le8 : Ca.card ≤ 8 := by omega
              have hCa_conn := h_conn_le9 Ca (card_pos.mp (by omega : 0 < Ca.card)) (by omega) hCa_min
              obtain ⟨Da, hDaC, hz0Da, hDac, hDaconn, hDadom⟩ : ∃ D ⊆ Ca, z0 ∈ D ∧ D.card ≤ Ca.card - 5 ∧ IsConnectedSet G D ∧
                  ∀ v ∈ Ca, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
                obtain ⟨D, hDC, hz0D, hDc, hDconn, hDdom⟩ := conn_dom_deg4_le8 G Ca z0 hz0C hCa_le8 hCa_min
                refine ⟨D, hDC, hz0D, ?_, hDconn, hDdom⟩
                by_cases hCa7 : Ca.card ≤ 7; simp [hCa7] at hDc; omega
                have hCa8 : Ca.card = 8 := by omega
                have := hCa_min5 z0 hz0C; simp [hCa8, this] at hDc; omega
              let D := insert z (Da ∪ Db)
              have hDc : D.card ≤ Δ := by have := card_insert_le z (Da ∪ Db); have := card_union_le Da Db; dsimp [D]; omega
              obtain ⟨z1, hz1⟩ := hDbz
              have hz1D := (mem_inter.mp hz1).1; have hzz1 := (G.mem_neighborFinset z z1).mp (mem_inter.mp (mem_inter.mp hz1).2).1
              have hDconn : IsConnectedSet G D := by
                refine ⟨⟨z, by simp [D]⟩, ?_⟩
                have hr : ∀ t ∈ D, ReachIn G D t z := fun t ht => by
                  rcases mem_insert.mp ht with rfl | h1; exact rIn_refl G D (by simp [D])
                  rcases mem_union.mp h1 with hDa | hDb
                  · obtain ⟨p, hp⟩ := hDaconn.2 t hDa z0 hz0Da
                    exact rIn_trans G D ⟨p, fun s hs => mem_insert_of_mem (mem_union_left _ (hp s hs))⟩
                      ⟨Walk.cons hzz0.symm Walk.nil, fun s hs => by simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false] at hs; rcases hs with rfl | rfl <;> (simp only [D, mem_insert, mem_union]; tauto)⟩
                  · obtain ⟨p, hp⟩ := hDbconn.2 t hDb z1 hz1D
                    exact rIn_trans G D ⟨p, fun s hs => mem_insert_of_mem (mem_union_right _ (hp s hs))⟩
                      ⟨Walk.cons hzz1.symm Walk.nil, fun s hs => by simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false] at hs; rcases hs with rfl | rfl <;> (simp only [D, mem_insert, mem_union]; tauto)⟩
                intro x hx y hy; exact rIn_trans G D (hr x hx) (rIn_symm G D (hr y hy))
              obtain ⟨u1, hu1⟩ := hDbu
              have hu1D := (mem_inter.mp hu1).1; have huu1 := (G.mem_neighborFinset u u1).mp (mem_inter.mp (mem_inter.mp hu1).2).1
              have hDdom : IsDomSet G D := fun v => by
                by_cases hvz : v = z; exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self _ _⟩
                by_cases hvu : v = u; exact ⟨u1, mem_insert_of_mem (mem_union_right _ hu1D), by rw [hvu]; exact mem_insert_of_mem ((G.mem_neighborFinset u u1).mpr huu1)⟩
                rcases hp v hvz hvu with hva | hvb
                · rcases hDadom v hva with h1 | ⟨d, hd, hdv⟩
                  · exact ⟨v, mem_insert_of_mem (mem_union_left _ h1), mem_insert_self _ _⟩
                  · exact ⟨d, mem_insert_of_mem (mem_union_left _ hd), mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
                · rcases hDbdom v hvb with h1 | ⟨d, hd, hdv⟩
                  · exact ⟨v, mem_insert_of_mem (mem_union_right _ h1), mem_insert_self _ _⟩
                  · exact ⟨d, mem_insert_of_mem (mem_union_right _ hd), mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
              exact hLs_cds D hDc hDconn hDdom
        · have hCb11 : Cb.card = 11 := by omega
          have hCa7 : Ca.card = 7 := by omega
          have hΔ8 : Δ = 8 := by omega
          have hCa_conn := h_conn_le9 Ca (card_pos.mp (by omega : 0 < Ca.card)) (by omega) hCa_min
          obtain ⟨Da, hDaC, hz0Da, hDac, hDaconn, hDadom⟩ := conn_dom_deg4_le8 G Ca z0 hz0C (by omega) hCa_min
          have hDac' : Da.card ≤ 2 := by simp [hCa7] at hDac; exact hDac
          have hCb_conn : (G.induce (Cb : Set V)).Connected := by
            by_contra hnc
            obtain ⟨u1, hu1⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset u ∩ Cb).card)
            let A1' : Finset V := (Cb.attach.filter (fun y => (G.induce (Cb : Set V)).Reachable
              ⟨u1, (mem_inter.mp hu1).2⟩ ⟨y.1, y.2⟩)).map ⟨Subtype.val, Subtype.val_injective⟩
            have hA1'_sub : A1' ⊆ Cb := fun t ht => by obtain ⟨y, _, rfl⟩ := mem_map.mp ht; exact y.2
            have hno12 : ∀ x ∈ A1', ∀ y ∈ Cb \ A1', ¬ G.Adj x y := fun x hx y hy hxy => by
              obtain ⟨⟨x', hx'⟩, hx1, rfl⟩ := mem_map.mp hx
              have hyC := (mem_sdiff.mp hy).1; have hyn := (mem_sdiff.mp hy).2
              have hadj : (G.induce (Cb : Set V)).Adj ⟨x', hx'⟩ ⟨y, hyC⟩ := hxy
              exact hyn (mem_map.mpr ⟨⟨y, hyC⟩, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hx1).2.trans hadj.reachable⟩, rfl⟩)
            have hA2_ne : (Cb \ A1').Nonempty := by
              by_contra h0; rw [not_nonempty_iff_eq_empty] at h0
              have heq : A1' = Cb := eq_of_subset_of_card_le hA1'_sub (by have := card_sdiff_of_subset hA1'_sub; rw [h0, card_empty] at this; omega)
              apply hnc; haveI : Nonempty (Cb : Set V) := ⟨⟨u1, (mem_inter.mp hu1).2⟩⟩; refine SimpleGraph.Connected.mk fun x y => ?_
              have hxA : x.1 ∈ A1' := by rw [heq]; exact x.2
              have hyA : y.1 ∈ A1' := by rw [heq]; exact y.2
              obtain ⟨⟨x', hx'⟩, hx1', hxe⟩ := mem_map.mp hxA
              obtain ⟨⟨y', hy'⟩, hy1', hye⟩ := mem_map.mp hyA
              have hsub_r : ∀ {a b : (Cb : Set V)}, a = b → (G.induce (Cb : Set V)).Reachable a b := fun h => h ▸ SimpleGraph.Reachable.refl _
              exact (hsub_r (Subtype.ext hxe.symm)).trans ((mem_filter.mp hx1').2.symm.trans ((mem_filter.mp hy1').2.trans (hsub_r (Subtype.ext hye))))
            have hA1_5 : 5 ≤ A1'.card := by
              have hu1A : u1 ∈ A1' := mem_map.mpr ⟨⟨u1, (mem_inter.mp hu1).2⟩, mem_filter.mpr ⟨mem_attach _ _, SimpleGraph.Reachable.refl _⟩, rfl⟩
              have hsub : insert u1 (G.neighborFinset u1 ∩ Cb) ⊆ A1' := insert_subset hu1A fun t ht => by
                by_contra hnt; exact hno12 u1 hu1A t (mem_sdiff.mpr ⟨(mem_inter.mp ht).2, hnt⟩) ((G.mem_neighborFinset u1 t).mp (mem_inter.mp ht).1)
              have hun : u1 ∉ G.neighborFinset u1 ∩ Cb := fun h => G.irrefl ((G.mem_neighborFinset u1 u1).mp (mem_inter.mp h).1)
              have h1 := card_le_card hsub; rw [card_insert_of_notMem hun] at h1; have := hCb_min u1 (mem_inter.mp hu1).2; omega
            have hA2_5 : 5 ≤ (Cb \ A1').card := by
              obtain ⟨y, hy⟩ := hA2_ne
              have hsub : insert y (G.neighborFinset y ∩ Cb) ⊆ Cb \ A1' := insert_subset hy fun t ht =>
                mem_sdiff.mpr ⟨(mem_inter.mp ht).2, fun ht1 => hno12 t ht1 y hy ((G.mem_neighborFinset y t).mp (mem_inter.mp ht).1).symm⟩
              have hyn : y ∉ G.neighborFinset y ∩ Cb := fun h => G.irrefl ((G.mem_neighborFinset y y).mp (mem_inter.mp h).1)
              have h1 := card_le_card hsub; rw [card_insert_of_notMem hyn] at h1; have := hCb_min y (mem_sdiff.mp hy).1; omega
            have hsmall : ∀ (A : Finset V), A ⊆ Cb → A.card = 5 → (∀ x ∈ A, ∀ y ∈ Cb \ A, ¬ G.Adj x y) → False := fun A hAC hA5 hnoA => by
              have hsub4 : A ⊆ Cb.filter (fun v => (G.neighborFinset v ∩ Cb).card = 4) := fun v hv => by
                have hsub : G.neighborFinset v ∩ Cb ⊆ A.erase v := fun t ht =>
                  mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset v t).mp (mem_inter.mp ht).1)).symm,
                    by by_contra hnt; exact hnoA v hv t (mem_sdiff.mpr ⟨(mem_inter.mp ht).2, hnt⟩) ((G.mem_neighborFinset v t).mp (mem_inter.mp ht).1)⟩
                have h1 := card_le_card hsub; rw [card_erase_of_mem hv, hA5] at h1; have := hCb_min v (hAC hv)
                exact mem_filter.mpr ⟨hAC hv, by omega⟩
              have hc := (card_le_card hsub4).trans hCb_deg4_le4; omega
            have hsd : A1'.card + (Cb \ A1').card = 11 := by have := card_sdiff_of_subset hA1'_sub; omega
            by_cases h5 : A1'.card = 5; exact hsmall A1' hA1'_sub h5 hno12
            have h5' : (Cb \ A1').card = 5 := by omega
            exact hsmall (Cb \ A1') sdiff_subset h5' fun x hx y hy hxy => hno12 y (by
              have hyC : y ∈ Cb := (mem_sdiff.mp hy).1
              by_contra hny; exact (mem_sdiff.mp hy).2 (mem_sdiff.mpr ⟨hyC, hny⟩)) x hx hxy.symm
          -- Wait clean up that last line in hsmall (Cb \ A1') via sdiff_sdiff_eq_self:
          exfalso
          by_cases hZb_e : G.neighborFinset z ∩ Cb = ∅
          · have hCb_min5 : ∀ v ∈ Cb, 5 ≤ (G.neighborFinset v ∩ Cb).card := fun v hv => by
              have h1 := hside_deg Cb Ca hzb hub (fun w hwz hwu => (hp w hwz hwu).symm) (fun a ha b hb h => hnab b hb a ha h.symm) v hv
              have hnv : v ∉ G.neighborFinset z ∩ Cb := fun h => notMem_empty v (hZb_e ▸ h)
              simp only [hnv, ↓reduceIte] at h1; split_ifs at h1 <;> omega
            obtain ⟨u1, hu1⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset u ∩ Cb).card)
            obtain ⟨Db, hDbC, hu1Db, hDbc, hDbconn, hDbdom⟩ :=
              conn_dom_deg5_10_12 G Cb hCb_conn u1 (mem_inter.mp hu1).2 (by omega) (by omega) (fun v hv => by have := hCb_min5 v hv; omega) (hCb_min5 u1 (mem_inter.mp hu1).2)
            let D := insert z (insert u (Da ∪ Db))
            have hDc : D.card ≤ Δ := by have := card_insert_le z (insert u (Da ∪ Db)); have := card_insert_le u (Da ∪ Db); have := card_union_le Da Db; dsimp [D]; omega
            have hDconn : IsConnectedSet G D := by
              refine ⟨⟨z, by simp [D]⟩, ?_⟩
              have hr : ∀ t ∈ D, ReachIn G D t z := fun t ht => by
                rcases mem_insert.mp ht with rfl | h1; exact rIn_refl G D (by simp [D])
                rcases mem_insert.mp h1 with rfl | h2
                · exact ⟨Walk.cons hzu.symm Walk.nil, fun s hs => by simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false] at hs; rcases hs with rfl | rfl <;> (simp only [D, mem_insert, mem_union]; tauto)⟩
                · rcases mem_union.mp h2 with hDa | hDb
                  · obtain ⟨p, hp⟩ := hDaconn.2 t hDa z0 hz0Da
                    exact rIn_trans G D ⟨p, fun s hs => mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ (hp s hs)))⟩
                      ⟨Walk.cons hzz0.symm Walk.nil, fun s hs => by simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false] at hs; rcases hs with rfl | rfl <;> (simp only [D, mem_insert, mem_union]; tauto)⟩
                  · obtain ⟨p, hp⟩ := hDbconn.2 t hDb u1 hu1Db
                    have htu1 : ReachIn G D t u1 := ⟨p, fun s hs => mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ (hp s hs)))⟩
                    have hu1u : ReachIn G D u1 u := ⟨Walk.cons ((G.mem_neighborFinset u u1).mp (mem_inter.mp hu1).1).symm Walk.nil,
                      fun s hs => by simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false] at hs; rcases hs with rfl | rfl <;> (simp only [D, mem_insert, mem_union]; tauto)⟩
                    have huz_r : ReachIn G D u z := ⟨Walk.cons hzu.symm Walk.nil, fun s hs => by simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false] at hs; rcases hs with rfl | rfl <;> (simp only [D, mem_insert, mem_union]; tauto)⟩
                    exact rIn_trans G D htu1 (rIn_trans G D hu1u huz_r)
              intro x hx y hy; exact rIn_trans G D (hr x hx) (rIn_symm G D (hr y hy))
            have hDdom : IsDomSet G D := fun v => by
              by_cases hvz : v = z; exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self _ _⟩
              by_cases hvu : v = u; exact ⟨u, by simp [D], by rw [hvu]; exact mem_insert_self _ _⟩
              rcases hp v hvz hvu with hva | hvb
              · rcases hDadom v hva with h1 | ⟨d, hd, hdv⟩; exact ⟨v, by simp [D, h1], mem_insert_self _ _⟩
                exact ⟨d, by simp [D, hd], mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
              · rcases hDbdom v hvb with h1 | ⟨d, hd, hdv⟩; exact ⟨v, by simp [D, h1], mem_insert_self _ _⟩
                exact ⟨d, by simp [D, hd], mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
            exact hLs_cds D hDc hDconn hDdom
          · have hZb_ne : (G.neighborFinset z ∩ Cb).Nonempty := nonempty_iff_ne_empty.mpr hZb_e
            obtain ⟨Db, hDbC, hDbc, hDbconn, hDbz, hDbu, hDbdom⟩ := conn_dom_11_12_of_nz_nu G Cb
              (G.neighborFinset z ∩ Cb) (G.neighborFinset u ∩ Cb) (by omega) (by omega) hCb_conn
              inter_subset_right inter_subset_right hZb_ne (card_pos.mp (by omega)) (by omega)
              (fun v hv => hside_deg Cb Ca hzb hub (fun w hwz hwu => (hp w hwz hwu).symm) (fun a ha b hb h => hnab b hb a ha h.symm) v hv)
            let D := insert z (Da ∪ Db)
            have hDc : D.card ≤ Δ := by have := card_insert_le z (Da ∪ Db); have := card_union_le Da Db; dsimp [D]; omega
            obtain ⟨z1, hz1⟩ := hDbz; have hz1D := (mem_inter.mp hz1).1; have hzz1 := (G.mem_neighborFinset z z1).mp (mem_inter.mp (mem_inter.mp hz1).2).1
            obtain ⟨u1, hu1⟩ := hDbu; have hu1D := (mem_inter.mp hu1).1; have huu1 := (G.mem_neighborFinset u u1).mp (mem_inter.mp (mem_inter.mp hu1).2).1
            have hDconn : IsConnectedSet G D := by
              refine ⟨⟨z, by simp [D]⟩, ?_⟩
              have hr : ∀ t ∈ D, ReachIn G D t z := fun t ht => by
                rcases mem_insert.mp ht with rfl | h1; exact rIn_refl G D (by simp [D])
                rcases mem_union.mp h1 with hDa | hDb
                · obtain ⟨p, hp⟩ := hDaconn.2 t hDa z0 hz0Da
                  exact rIn_trans G D ⟨p, fun s hs => mem_insert_of_mem (mem_union_left _ (hp s hs))⟩
                    ⟨Walk.cons hzz0.symm Walk.nil, fun s hs => by simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false] at hs; rcases hs with rfl | rfl <;> (simp only [D, mem_insert, mem_union]; tauto)⟩
                · obtain ⟨p, hp⟩ := hDbconn.2 t hDb z1 hz1D
                  exact rIn_trans G D ⟨p, fun s hs => mem_insert_of_mem (mem_union_right _ (hp s hs))⟩
                    ⟨Walk.cons hzz1.symm Walk.nil, fun s hs => by simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false] at hs; rcases hs with rfl | rfl <;> (simp only [D, mem_insert, mem_union]; tauto)⟩
              intro x hx y hy; exact rIn_trans G D (hr x hx) (rIn_symm G D (hr y hy))
            have hDdom : IsDomSet G D := fun v => by
              by_cases hvz : v = z; exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self _ _⟩
              by_cases hvu : v = u; exact ⟨u1, by simp [D, hu1D], by rw [hvu]; exact mem_insert_of_mem ((G.mem_neighborFinset u u1).mpr huu1)⟩
              rcases hp v hvz hvu with hva | hvb
              · rcases hDadom v hva with h1 | ⟨d, hd, hdv⟩; exact ⟨v, by simp [D, h1], mem_insert_self _ _⟩
                exact ⟨d, by simp [D, hd], mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
              · rcases hDbdom v hvb with h1 | ⟨d, hd, hdv⟩; exact ⟨v, by simp [D, h1], mem_insert_self _ _⟩
                exact ⟨d, by simp [D, hd], mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
            exact hLs_cds D hDc hDconn hDdom
    · have hZb_ne : (G.neighborFinset z ∩ Cb).Nonempty := by
        obtain ⟨b0, hb0⟩ := card_pos.mp (by omega : 0 < Cb.card)
        obtain ⟨y, hy, x, hx, hnx, hyx⟩ := exists_edge_leaving_sub_s6 G Finset.univ (insert u Cb) hUnivConn
          (subset_univ _) (mem_insert_of_mem hb0) (mem_univ z) (by simp [huz.symm, hzb])
        rcases mem_insert.mp hy with hyu | hyCb
        · by_cases hxz : x = z; rw [hxz, hyu] at hyx; exact absurd hyx.symm hzu
          by_cases hxu : x = u; exact absurd (hxu.trans hyu.symm) (G.ne_of_adj hyx).symm
          rcases hp x hxz hxu with hxa | hxb; exact absurd (hyu ▸ hyx) (hCa_no_u x hxa); exact absurd (mem_insert_of_mem hxb) hnx
        · by_cases hxz : x = z; rw [hxz] at hyx; exact ⟨y, mem_inter.mpr ⟨(G.mem_neighborFinset z y).mpr hyx.symm, hyCb⟩⟩
          by_cases hxu : x = u; exact absurd (hxu ▸ mem_insert_self u Cb) hnx
          rcases hp x hxz hxu with hxa | hxb; exact absurd hyx.symm (hnab x hxa y hyCb); exact absurd (mem_insert_of_mem hxb) hnx
      by_cases hCb_le7 : Cb.card ≤ 7
      · obtain ⟨z1, hz1⟩ := hZb_ne
        have hz1C := (mem_inter.mp hz1).2; have hzz1 := (G.mem_neighborFinset z z1).mp (mem_inter.mp hz1).1
        obtain ⟨u1, hu1⟩ := card_pos.mp (by
          by_cases hz1u : z1 ∈ G.neighborFinset u ∩ Cb
          · rw [card_erase_of_mem hz1u]; omega
          · rw [erase_eq_of_notMem hz1u]; omega : 0 < ((G.neighborFinset u ∩ Cb).erase z1).card)
        have hu1_int := (mem_erase.mp hu1).2; have hzu1 : z1 ≠ u1 := (mem_erase.mp hu1).1.symm
        have hu1C := (mem_inter.mp hu1_int).2; have huu1 := (G.mem_neighborFinset u u1).mp (mem_inter.mp hu1_int).1
        refine hsplice_z_Cb_u z1 u1 hz1C hu1C hzz1 huu1 ?_
        exact hamPath_in_finset_of_ore G Cb (by omega)
          (fun x hx y hy _ _ => by have := hCb_min x hx; have := hCb_min y hy; omega)
          hz1C hu1C hzu1
      · by_cases hCb8 : Cb.card = 8
        · obtain ⟨Cyc⟩ := exists_hamCycle_of_ore (G.induce (Cb : Set V)) (by simp [hCb8])
            (fun x y _ _ => by simp [hdeg_induce, hCb8]; have := hCb_min x.1 x.2; have := hCb_min y.1 y.2; omega)
          have hCyc8 : CycleVec (G.induce (Cb : Set V)) 8 := (by simp [hCb8] : Fintype.card (Cb : Set V) = 8) ▸ Cyc
          obtain ⟨z1, hz1⟩ := hZb_ne; have hz1C := (mem_inter.mp hz1).2; have hzz1 := (G.mem_neighborFinset z z1).mp (mem_inter.mp hz1).1
          have hbij : Function.Bijective hCyc8.f :=
            (Fintype.bijective_iff_injective_and_card hCyc8.f).mpr ⟨hCyc8.inj, by simp [hCb8]⟩
          obtain ⟨rz, hrz⟩ := hbij.2 ⟨z1, hz1C⟩
          let R := hCyc8.rotate rz
          have hR0 : (R.f 0).1 = z1 := by
            have h0 : (⟨rz.1 % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = rz := Fin.ext (Nat.mod_eq_of_lt rz.2)
            dsimp [R, CycleVec.rotate]; rw [h0, hrz]
          let Ub := G.neighborFinset u ∩ Cb
          have hR_bij : Function.Bijective R.f := (Fintype.bijective_iff_injective_and_card R.f).mpr ⟨R.inj, by simp [hCb8]⟩
          have hR_injV : Function.Injective (fun k : Fin 8 => (R.f k).1) := fun a b h => R.inj (Subtype.ext h)
          have h7_eq : Cb.card - 1 = 7 := by omega
          by_cases hu1 : (R.f 1).1 ∈ Ub
          · exact hsplice_z_Cb_u z1 (R.f 1).1 hz1C (R.f 1).2 hzz1 ((G.mem_neighborFinset u _).mp (mem_inter.mp hu1).1) (h7_eq.symm ▸ (⟨{
              f := fun i => if h : i.1 = 0 then (R.f 0).1 else (R.f ⟨8 - i.1, by omega⟩).1
              inj := fun a b hab => by
                dsimp at hab
                by_cases ha0 : a.1 = 0 <;> by_cases hb0 : b.1 = 0
                · exact Fin.ext (ha0.trans hb0.symm)
                · rw [dif_pos ha0, dif_neg hb0] at hab; have := congrArg Fin.val (hR_injV hab); dsimp at this; omega
                · rw [dif_neg ha0, dif_pos hb0] at hab; have := congrArg Fin.val (hR_injV hab); dsimp at this; omega
                · rw [dif_neg ha0, dif_neg hb0] at hab; have := congrArg Fin.val (hR_injV hab); dsimp at this; exact Fin.ext (by omega)
              adj := fun i => by
                change G.Adj (if h : i.1 = 0 then (R.f 0).1 else (R.f ⟨8 - i.1, by omega⟩).1) (if h : i.1 + 1 = 0 then (R.f 0).1 else (R.f ⟨8 - (i.1 + 1), by omega⟩).1)
                by_cases hi0 : i.1 = 0
                · rw [dif_pos hi0, dif_neg (by omega : ¬ (i.1 + 1 = 0))]
                  have ha := R.adj 7
                  have hstep : (⟨((7 : Fin 8).1 + 1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = 0 := Fin.ext (by norm_num)
                  rw [hstep] at ha
                  have h7 : (⟨8 - (i.1 + 1), by omega⟩ : Fin 8) = 7 := Fin.ext (by dsimp; omega)
                  rw [h7]; exact ha.symm
                · rw [dif_neg hi0, dif_neg (by omega : ¬ (i.1 + 1 = 0))]
                  have ha := R.adj ⟨8 - (i.1 + 1), by omega⟩
                  have hlt : ((⟨8 - (i.1 + 1), by omega⟩ : Fin 8).1 + 1) < 8 := by dsimp; omega
                  have hstep : (⟨((⟨8 - (i.1 + 1), by omega⟩ : Fin 8).1 + 1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = ⟨8 - i.1, by omega⟩ :=
                    Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt hlt]; dsimp; omega)
                  rw [hstep] at ha; exact ha.symm
            }, hR0, by dsimp [Fin.last], fun i => by dsimp; split_ifs <;> exact (R.f _).2⟩ : ∃ Pb : PathVec G 7, Pb.f 0 = z1 ∧ Pb.f (Fin.last 7) = (R.f 1).1 ∧ ∀ i, Pb.f i ∈ Cb))
          · by_cases hu7 : (R.f 7).1 ∈ Ub
            · exact hsplice_z_Cb_u z1 (R.f 7).1 hz1C (R.f 7).2 hzz1 ((G.mem_neighborFinset u _).mp (mem_inter.mp hu7).1) (h7_eq.symm ▸ (⟨{
                f := fun i => (R.f ⟨i.1, by omega⟩).1
                inj := fun a b hab => Fin.ext (by have := congrArg Fin.val (hR_injV hab); dsimp at this; exact this)
                adj := fun i => by
                  have ha := R.adj ⟨i.1, by omega⟩
                  have hstep : (⟨(i.1 + 1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = ⟨i.1 + 1, by omega⟩ :=
                    Fin.ext (Nat.mod_eq_of_lt (by omega))
                  rw [hstep] at ha; exact ha
              }, hR0, rfl, fun i => (R.f _).2⟩ : ∃ Pb : PathVec G 7, Pb.f 0 = z1 ∧ Pb.f (Fin.last 7) = (R.f 7).1 ∧ ∀ i, Pb.f i ∈ Cb))
            · let Mid5 : Finset (Fin 8) := ({2, 3, 4, 5, 6} : Finset (Fin 8))
              let Miss5 := Mid5.filter (fun k => (R.f k).1 ∉ Ub)
              have hMiss5_le1 : Miss5.card ≤ 1 := by
                have hsub : (Miss5 ∪ {1, 7}).image (fun k => (R.f k).1) ⊆ Cb \ Ub := fun t ht => by
                  obtain ⟨k, hk, rfl⟩ := mem_image.mp ht
                  rcases mem_union.mp hk with hk5 | hk17
                  · exact mem_sdiff.mpr ⟨(R.f k).2, (mem_filter.mp hk5).2⟩
                  · rcases mem_insert.mp hk17 with rfl | h7
                    · exact mem_sdiff.mpr ⟨(R.f 1).2, hu1⟩
                    · rw [mem_singleton.mp h7]; exact mem_sdiff.mpr ⟨(R.f 7).2, hu7⟩
                have hdisj : Disjoint Miss5 ({1, 7} : Finset (Fin 8)) := Finset.disjoint_left.mpr fun k hk1 hk2 => by
                  have hkM := (mem_filter.mp hk1).1
                  rcases mem_insert.mp hk2 with rfl | h7 <;> [revert hkM; (rw [mem_singleton.mp h7] at hkM; revert hkM)] <;> decide
                have h1 := card_le_card hsub
                rw [card_image_of_injective _ hR_injV, card_union_of_disjoint hdisj] at h1
                have h17c : ({1, 7} : Finset (Fin 8)).card = 2 := by decide
                have hUb5 : 5 ≤ Ub.card := hUb_ge5
                rw [h17c] at h1
                have hsd : (Cb \ Ub).card = Cb.card - Ub.card := by have := card_sdiff_of_subset (inter_subset_right : Ub ⊆ Cb); omega
                omega
              by_cases h17 : G.Adj (R.f 1).1 (R.f 7).1
              · by_cases hu2 : (R.f 2).1 ∈ Ub
                · let seq : Fin 8 → Fin 8 := ![0, 1, 7, 6, 5, 4, 3, 2]
                  have hseq_inj : Function.Injective seq := by decide
                  have hseq_adj : ∀ i : Fin 7, G.Adj (R.f (seq ⟨i.1, by omega⟩)).1 (R.f (seq ⟨i.1 + 1, by omega⟩)).1 := fun i => by
                    fin_cases i
                    · exact R.adj 0
                    · exact h17
                    · exact (R.adj 6).symm
                    · exact (R.adj 5).symm
                    · exact (R.adj 4).symm
                    · exact (R.adj 3).symm
                    · exact (R.adj 2).symm
                  exact hsplice_z_Cb_u z1 (R.f 2).1 hz1C (R.f 2).2 hzz1 ((G.mem_neighborFinset u _).mp (mem_inter.mp hu2).1) (h7_eq.symm ▸ (⟨{
                    f := fun i => (R.f (seq i)).1
                    inj := fun a b hab => hseq_inj (hR_injV hab)
                    adj := fun i => hseq_adj i
                  }, hR0, rfl, fun i => (R.f _).2⟩ : ∃ Pb : PathVec G 7, Pb.f 0 = z1 ∧ Pb.f (Fin.last 7) = (R.f 2).1 ∧ ∀ i, Pb.f i ∈ Cb))
                · have hu6 : (R.f 6).1 ∈ Ub := by
                    by_contra h6
                    have h2M : (2 : Fin 8) ∈ Miss5 := mem_filter.mpr ⟨by decide, hu2⟩
                    have h6M : (6 : Fin 8) ∈ Miss5 := mem_filter.mpr ⟨by decide, h6⟩
                    have h2le := card_le_card (insert_subset h2M (singleton_subset_iff.mpr h6M))
                    have : ({2, 6} : Finset (Fin 8)).card = 2 := by decide
                    omega
                  let seq : Fin 8 → Fin 8 := ![0, 7, 1, 2, 3, 4, 5, 6]
                  have hseq_inj : Function.Injective seq := by decide
                  have hseq_adj : ∀ i : Fin 7, G.Adj (R.f (seq ⟨i.1, by omega⟩)).1 (R.f (seq ⟨i.1 + 1, by omega⟩)).1 := fun i => by
                    fin_cases i
                    · exact (R.adj 7).symm
                    · exact h17.symm
                    · exact R.adj 1
                    · exact R.adj 2
                    · exact R.adj 3
                    · exact R.adj 4
                    · exact R.adj 5
                  exact hsplice_z_Cb_u z1 (R.f 6).1 hz1C (R.f 6).2 hzz1 ((G.mem_neighborFinset u _).mp (mem_inter.mp hu6).1) (h7_eq.symm ▸ (⟨{
                    f := fun i => (R.f (seq i)).1
                    inj := fun a b hab => hseq_inj (hR_injV hab)
                    adj := fun i => hseq_adj i
                  }, hR0, rfl, fun i => (R.f _).2⟩ : ∃ Pb : PathVec G 7, Pb.f 0 = z1 ∧ Pb.f (Fin.last 7) = (R.f 6).1 ∧ ∀ i, Pb.f i ∈ Cb))
              · let N1 := ({3, 4, 5, 6} : Finset (Fin 8)).filter (fun k => G.Adj (R.f 1).1 (R.f k).1)
                have hN1_ge2 : 2 ≤ N1.card := by
                  have hsub : G.neighborFinset (R.f 1).1 ∩ Cb ⊆ (N1.image (fun k => (R.f k).1)) ∪ {(R.f 0).1, (R.f 2).1} := fun t ht => by
                    have htC := (mem_inter.mp ht).2; have h1t := (G.mem_neighborFinset (R.f 1).1 t).mp (mem_inter.mp ht).1
                    obtain ⟨k, hk⟩ := hR_bij.2 ⟨t, htC⟩
                    have hkt : (R.f k).1 = t := congrArg Subtype.val hk
                    rw [← hkt] at h1t ⊢
                    fin_cases k
                    · exact mem_union_right _ (mem_insert_self _ _)
                    · exact absurd h1t G.irrefl
                    · exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))
                    · exact mem_union_left _ (mem_image.mpr ⟨3, mem_filter.mpr ⟨by decide, h1t⟩, rfl⟩)
                    · exact mem_union_left _ (mem_image.mpr ⟨4, mem_filter.mpr ⟨by decide, h1t⟩, rfl⟩)
                    · exact mem_union_left _ (mem_image.mpr ⟨5, mem_filter.mpr ⟨by decide, h1t⟩, rfl⟩)
                    · exact mem_union_left _ (mem_image.mpr ⟨6, mem_filter.mpr ⟨by decide, h1t⟩, rfl⟩)
                    · exact absurd h1t h17
                  have h1 := (card_le_card hsub).trans (card_union_le _ _)
                  have h2 : ({(R.f 0).1, (R.f 2).1} : Finset V).card ≤ 2 := (card_insert_le _ _).trans (by rw [card_singleton])
                  have h3 := card_image_le (s := N1) (f := fun k : Fin 8 => (R.f k).1)
                  have h4 := hCb_min (R.f 1).1 (R.f 1).2; omega
                have hN1_good : (N1.filter (fun k => (R.f ⟨k.1 - 1, by omega⟩).1 ∈ Ub)).Nonempty := by
                  by_contra h0; rw [not_nonempty_iff_eq_empty] at h0
                  have hbad : N1.image (fun k : Fin 8 => (⟨k.1 - 1, by omega⟩ : Fin 8)) ⊆ Miss5 := fun m hm => by
                    obtain ⟨k, hk, rfl⟩ := mem_image.mp hm
                    have hk36 : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by have := (mem_filter.mp hk).1; simp only [mem_insert, mem_singleton] at this; exact this
                    have hkm : (R.f ⟨k.1 - 1, by omega⟩).1 ∉ Ub := fun hmem =>
                      notMem_empty k (h0 ▸ mem_filter.mpr ⟨hk, hmem⟩)
                    exact mem_filter.mpr ⟨by rcases hk36 with rfl | rfl | rfl | rfl <;> simp [Mid5], hkm⟩
                  have hinj : ∀ a ∈ N1, ∀ b ∈ N1, (⟨a.1 - 1, by omega⟩ : Fin 8) = ⟨b.1 - 1, by omega⟩ → a = b := fun a ha b hb heq => by
                    have ha36 : a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 := by have := (mem_filter.mp ha).1; simp only [mem_insert, mem_singleton] at this; exact this
                    have hb36 : b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 := by have := (mem_filter.mp hb).1; simp only [mem_insert, mem_singleton] at this; exact this
                    have hval := congrArg Fin.val heq; dsimp at hval
                    rcases ha36 with rfl | rfl | rfl | rfl <;> rcases hb36 with rfl | rfl | rfl | rfl <;> first | rfl | (exfalso; simp at hval)
                  have h1 := card_le_card hbad; rw [card_image_of_injOn (fun a ha b hb h => hinj a ha b hb h)] at h1; omega
                obtain ⟨k, hk⟩ := hN1_good
                have hk_N := (mem_filter.mp hk).1; have hkm_ub := (mem_filter.mp hk).2
                have hk_adj : G.Adj (R.f 1).1 (R.f k).1 := (mem_filter.mp hk_N).2
                have hk36 : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by have := (mem_filter.mp hk_N).1; simp only [mem_insert, mem_singleton] at this; exact this
                have hk3 : 3 ≤ k.1 := by rcases hk36 with rfl | rfl | rfl | rfl <;> simp
                have hk6 : k.1 ≤ 6 := by rcases hk36 with rfl | rfl | rfl | rfl <;> simp
                let km : Fin 8 := ⟨k.1 - 1, by omega⟩
                exact hsplice_z_Cb_u z1 (R.f km).1 hz1C (R.f km).2 hzz1 ((G.mem_neighborFinset u _).mp (mem_inter.mp hkm_ub).1) (h7_eq.symm ▸ (⟨{
                  f := fun i => if h0 : i.1 = 0 then (R.f 0).1 else if h1 : i.1 ≤ 8 - k.1 then (R.f ⟨8 - i.1, by omega⟩).1 else (R.f ⟨i.1 - (8 - k.1), by omega⟩).1
                  inj := fun a b hab => by
                    dsimp at hab
                    by_cases ha0 : a.1 = 0 <;> by_cases hb0 : b.1 = 0
                    · exact Fin.ext (ha0.trans hb0.symm)
                    · rw [dif_pos ha0, dif_neg hb0] at hab
                      by_cases hb1 : b.1 ≤ 8 - k.1 <;> [rw [dif_pos hb1] at hab; rw [dif_neg hb1] at hab] <;>
                        [have := congrArg Fin.val (hR_injV hab); have := congrArg Fin.val (hR_injV hab)] <;> dsimp at this <;> omega
                    · rw [dif_neg ha0, dif_pos hb0] at hab
                      by_cases ha1 : a.1 ≤ 8 - k.1 <;> [rw [dif_pos ha1] at hab; rw [dif_neg ha1] at hab] <;>
                        [have := congrArg Fin.val (hR_injV hab); have := congrArg Fin.val (hR_injV hab)] <;> dsimp at this <;> omega
                    · rw [dif_neg ha0, dif_neg hb0] at hab
                      by_cases ha1 : a.1 ≤ 8 - k.1 <;> by_cases hb1 : b.1 ≤ 8 - k.1
                      · rw [dif_pos ha1, dif_pos hb1] at hab; have := congrArg Fin.val (hR_injV hab); dsimp at this; exact Fin.ext (by omega)
                      · rw [dif_pos ha1, dif_neg hb1] at hab; have := congrArg Fin.val (hR_injV hab); dsimp at this; omega
                      · rw [dif_neg ha1, dif_pos hb1] at hab; have := congrArg Fin.val (hR_injV hab); dsimp at this; omega
                      · rw [dif_neg ha1, dif_neg hb1] at hab; have := congrArg Fin.val (hR_injV hab); dsimp at this; exact Fin.ext (by omega)
                  adj := fun i => by
                    change G.Adj (if h0 : i.1 = 0 then (R.f 0).1 else if h1 : i.1 ≤ 8 - k.1 then (R.f ⟨8 - i.1, by omega⟩).1 else (R.f ⟨i.1 - (8 - k.1), by omega⟩).1) (if h0 : i.1 + 1 = 0 then (R.f 0).1 else if h1 : i.1 + 1 ≤ 8 - k.1 then (R.f ⟨8 - (i.1 + 1), by omega⟩).1 else (R.f ⟨i.1 + 1 - (8 - k.1), by omega⟩).1)
                    by_cases hi0 : i.1 = 0
                    · rw [dif_pos hi0, dif_neg (by omega : ¬ (i.1 + 1 = 0)), dif_pos (by omega : i.1 + 1 ≤ 8 - k.1)]
                      have ha := R.adj 7
                      have hstep : (⟨((7 : Fin 8).1 + 1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = 0 := Fin.ext (by norm_num)
                      rw [hstep] at ha
                      have h7 : (⟨8 - (i.1 + 1), by omega⟩ : Fin 8) = 7 := Fin.ext (by dsimp; omega)
                      rw [h7]; exact ha.symm
                    · rw [dif_neg hi0, dif_neg (by omega : ¬ (i.1 + 1 = 0))]
                      by_cases hi1 : i.1 < 8 - k.1
                      · rw [dif_pos (by omega : i.1 ≤ 8 - k.1), dif_pos (by omega : i.1 + 1 ≤ 8 - k.1)]
                        have ha := R.adj ⟨8 - (i.1 + 1), by omega⟩
                        have hlt : ((⟨8 - (i.1 + 1), by omega⟩ : Fin 8).1 + 1) < 8 := by dsimp; omega
                        have hstep : (⟨((⟨8 - (i.1 + 1), by omega⟩ : Fin 8).1 + 1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = ⟨8 - i.1, by omega⟩ := Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt hlt]; dsimp; omega)
                        rw [hstep] at ha; exact ha.symm
                      · by_cases hi_eq : i.1 = 8 - k.1
                        · rw [dif_pos (by omega : i.1 ≤ 8 - k.1), dif_neg (by omega : ¬ (i.1 + 1 ≤ 8 - k.1))]
                          have hl : (⟨8 - i.1, by omega⟩ : Fin 8) = k := Fin.ext (by dsimp; omega)
                          have hr : (⟨i.1 + 1 - (8 - k.1), by omega⟩ : Fin 8) = 1 := Fin.ext (by dsimp; omega)
                          rw [hl, hr]; exact hk_adj.symm
                        · rw [dif_neg (by omega : ¬ (i.1 ≤ 8 - k.1)), dif_neg (by omega : ¬ (i.1 + 1 ≤ 8 - k.1))]
                          have ha := R.adj ⟨i.1 - (8 - k.1), by omega⟩
                          have hlt : ((⟨i.1 - (8 - k.1), by omega⟩ : Fin 8).1 + 1) < 8 := by dsimp; omega
                          have hstep : (⟨((⟨i.1 - (8 - k.1), by omega⟩ : Fin 8).1 + 1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = ⟨i.1 + 1 - (8 - k.1), by omega⟩ := Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt hlt]; dsimp; omega)
                          rw [hstep] at ha; exact ha
                }, hR0, by
                  dsimp [Fin.last]
                  have hnotle : ¬ ((7 : ℕ) ≤ 8 - k.1) := by omega
                  rw [dif_neg hnotle]; congr 2; exact Fin.ext (by dsimp [km]; omega), fun i => by dsimp; split_ifs <;> exact (R.f _).2⟩ : ∃ Pb : PathVec G 7, Pb.f 0 = z1 ∧ Pb.f (Fin.last 7) = (R.f km).1 ∧ ∀ i, Pb.f i ∈ Cb))
        · exfalso
          have hCa_le9 : Ca.card ≤ 9 := by omega
          have hCa_conn := h_conn_le9 Ca (card_pos.mp (by omega : 0 < Ca.card)) hCa_le9 hCa_min
          obtain ⟨Da, hDaC, hz0Da, hDac, hDaconn, hDadom⟩ : ∃ D ⊆ Ca, z0 ∈ D ∧ D.card ≤ (if Ca.card ≤ 8 then 2 else 3) ∧ IsConnectedSet G D ∧
              ∀ v ∈ Ca, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
            by_cases hCa7 : Ca.card = 7
            · obtain ⟨D, hDC, hz0D, hDc, hDconn, hDdom⟩ := conn_dom_deg4_le8 G Ca z0 hz0C (by omega) hCa_min
              exact ⟨D, hDC, hz0D, by simp [hCa7] at hDc ⊢; omega, hDconn, hDdom⟩
            · by_cases hCa8 : Ca.card = 8
              · obtain ⟨D, hDC, hz0D, hDc, hDconn, hDdom⟩ := conn_dom_deg5_8_le2 G Ca hCa8 z0 hz0C hCa_min5
                exact ⟨D, hDC, hz0D, by simp [hCa8]; omega, hDconn, hDdom⟩
              · have hCa9 : Ca.card = 9 := by omega
                obtain ⟨D, hDC, hz0D, hDc, hDconn, hDdom⟩ := conn_dom_deg5_9_le3 G Ca z0 hz0C hCa9 hCa_min5
                exact ⟨D, hDC, hz0D, by simp [hCa9]; omega, hDconn, hDdom⟩
          obtain ⟨Db, hDbC, hDbc, hDbconn, hDbz, hDbu, hDbdom⟩ : ∃ D ⊆ Cb, D.card ≤ (if Cb.card = 9 then 3 else 4) ∧ IsConnectedSet G D ∧
              (D ∩ (G.neighborFinset z ∩ Cb)).Nonempty ∧ (D ∩ (G.neighborFinset u ∩ Cb)).Nonempty ∧
              ∀ v ∈ Cb, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
            by_cases hCb9 : Cb.card = 9
            · obtain ⟨D, hDC, hDc, hDconn, hDz, hDu, hDdom⟩ := conn_dom_9_of_nz_nu G Cb (G.neighborFinset z ∩ Cb) (G.neighborFinset u ∩ Cb) hCb9
                inter_subset_right inter_subset_right hZb_ne (card_pos.mp (by omega))
                (fun v hv => hside_deg Cb Ca hzb hub (fun w hwz hwu => (hp w hwz hwu).symm) (fun a ha b hb h => hnab b hb a ha h.symm) v hv)
              exact ⟨D, hDC, by simp [hCb9]; omega, hDconn, hDz, hDu, hDdom⟩
            · have hCb_ge10 : 10 ≤ Cb.card := by omega
              have hCb_conn : (G.induce (Cb : Set V)).Connected := by
                by_contra hnc
                obtain ⟨z1, hz1⟩ := hZb_ne
                let A1' : Finset V := (Cb.attach.filter (fun y => (G.induce (Cb : Set V)).Reachable
                  ⟨z1, (mem_inter.mp hz1).2⟩ ⟨y.1, y.2⟩)).map ⟨Subtype.val, Subtype.val_injective⟩
                have hA1'_sub : A1' ⊆ Cb := fun t ht => by obtain ⟨y, _, rfl⟩ := mem_map.mp ht; exact y.2
                have hno12 : ∀ x ∈ A1', ∀ y ∈ Cb \ A1', ¬ G.Adj x y := fun x hx y hy hxy => by
                  obtain ⟨⟨x', hx'⟩, hx1, rfl⟩ := mem_map.mp hx
                  have hyC := (mem_sdiff.mp hy).1; have hyn := (mem_sdiff.mp hy).2
                  have hadj : (G.induce (Cb : Set V)).Adj ⟨x', hx'⟩ ⟨y, hyC⟩ := hxy
                  exact hyn (mem_map.mpr ⟨⟨y, hyC⟩, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hx1).2.trans hadj.reachable⟩, rfl⟩)
                have hA2_ne : (Cb \ A1').Nonempty := by
                  by_contra h0; rw [not_nonempty_iff_eq_empty] at h0
                  have heq : A1' = Cb := eq_of_subset_of_card_le hA1'_sub (by have := card_sdiff_of_subset hA1'_sub; rw [h0, card_empty] at this; omega)
                  apply hnc; haveI : Nonempty (Cb : Set V) := ⟨⟨z1, (mem_inter.mp hz1).2⟩⟩; refine SimpleGraph.Connected.mk fun x y => ?_
                  have hxA : x.1 ∈ A1' := by rw [heq]; exact x.2
                  have hyA : y.1 ∈ A1' := by rw [heq]; exact y.2
                  obtain ⟨⟨x', hx'⟩, hx1', hxe⟩ := mem_map.mp hxA; obtain ⟨⟨y', hy'⟩, hy1', hye⟩ := mem_map.mp hyA
                  have hsub_r : ∀ {a b : (Cb : Set V)}, a = b → (G.induce (Cb : Set V)).Reachable a b := fun h => h ▸ SimpleGraph.Reachable.refl _
                  exact (hsub_r (Subtype.ext hxe.symm)).trans ((mem_filter.mp hx1').2.symm.trans ((mem_filter.mp hy1').2.trans (hsub_r (Subtype.ext hye))))
                have hA1_5 : 5 ≤ A1'.card := by
                  have hz1A : z1 ∈ A1' := mem_map.mpr ⟨⟨z1, (mem_inter.mp hz1).2⟩, mem_filter.mpr ⟨mem_attach _ _, SimpleGraph.Reachable.refl _⟩, rfl⟩
                  have hsub : insert z1 (G.neighborFinset z1 ∩ Cb) ⊆ A1' := insert_subset hz1A fun t ht => by
                    by_contra hnt; exact hno12 z1 hz1A t (mem_sdiff.mpr ⟨(mem_inter.mp ht).2, hnt⟩) ((G.mem_neighborFinset z1 t).mp (mem_inter.mp ht).1)
                  have hzn : z1 ∉ G.neighborFinset z1 ∩ Cb := fun h => G.irrefl ((G.mem_neighborFinset z1 z1).mp (mem_inter.mp h).1)
                  have h1 := card_le_card hsub; rw [card_insert_of_notMem hzn] at h1; have := hCb_min z1 (mem_inter.mp hz1).2; omega
                have hA2_5 : 5 ≤ (Cb \ A1').card := by
                  obtain ⟨y, hy⟩ := hA2_ne
                  have hsub : insert y (G.neighborFinset y ∩ Cb) ⊆ Cb \ A1' := insert_subset hy fun t ht =>
                    mem_sdiff.mpr ⟨(mem_inter.mp ht).2, fun ht1 => hno12 t ht1 y hy ((G.mem_neighborFinset y t).mp (mem_inter.mp ht).1).symm⟩
                  have hyn : y ∉ G.neighborFinset y ∩ Cb := fun h => G.irrefl ((G.mem_neighborFinset y y).mp (mem_inter.mp h).1)
                  have h1 := card_le_card hsub; rw [card_insert_of_notMem hyn] at h1; have := hCb_min y (mem_sdiff.mp hy).1; omega
                have hsmall : ∀ (A : Finset V), A ⊆ Cb → A.card = 5 → (∀ x ∈ A, ∀ y ∈ Cb \ A, ¬ G.Adj x y) → False := fun A hAC hA5 hnoA => by
                  have hsub4 : A ⊆ Cb.filter (fun v => (G.neighborFinset v ∩ Cb).card = 4) := fun v hv => by
                    have hsub : G.neighborFinset v ∩ Cb ⊆ A.erase v := fun t ht =>
                      mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset v t).mp (mem_inter.mp ht).1)).symm,
                        by by_contra hnt; exact hnoA v hv t (mem_sdiff.mpr ⟨(mem_inter.mp ht).2, hnt⟩) ((G.mem_neighborFinset v t).mp (mem_inter.mp ht).1)⟩
                    have h1 := card_le_card hsub; rw [card_erase_of_mem hv, hA5] at h1; have := hCb_min v (hAC hv)
                    exact mem_filter.mpr ⟨hAC hv, by omega⟩
                  have hc := (card_le_card hsub4).trans hCb_deg4_le4; omega
                have hsd : A1'.card + (Cb \ A1').card = Cb.card := by have := card_sdiff_of_subset hA1'_sub; omega
                by_cases h5 : A1'.card = 5; exact hsmall A1' hA1'_sub h5 hno12
                have h5' : (Cb \ A1').card = 5 := by omega
                exact hsmall (Cb \ A1') sdiff_subset h5' fun x hx y hy hxy => hno12 y (by
                  have hyC : y ∈ Cb := (mem_sdiff.mp hy).1
                  by_contra hny; exact (mem_sdiff.mp hy).2 (mem_sdiff.mpr ⟨hyC, hny⟩)) x hx hxy.symm
              by_cases hCb10 : Cb.card = 10
              · obtain ⟨D, hDC, hDc, hDconn, hDz, hDu, hDdom⟩ := conn_dom_10_le4_of_nz_nu G Cb (G.neighborFinset z ∩ Cb) (G.neighborFinset u ∩ Cb) hCb10 hCb_conn
                  inter_subset_right inter_subset_right hZb_ne (card_pos.mp (by omega))
                  (fun v hv => hside_deg Cb Ca hzb hub (fun w hwz hwu => (hp w hwz hwu).symm) (fun a ha b hb h => hnab b hb a ha h.symm) v hv)
                exact ⟨D, hDC, by simp [hCb9]; omega, hDconn, hDz, hDu, hDdom⟩
              · obtain ⟨D, hDC, hDc, hDconn, hDz, hDu, hDdom⟩ := conn_dom_11_12_of_nz_nu G Cb (G.neighborFinset z ∩ Cb) (G.neighborFinset u ∩ Cb) (by omega) (by omega) hCb_conn
                  inter_subset_right inter_subset_right hZb_ne (card_pos.mp (by omega)) (by omega)
                  (fun v hv => hside_deg Cb Ca hzb hub (fun w hwz hwu => (hp w hwz hwu).symm) (fun a ha b hb h => hnab b hb a ha h.symm) v hv)
                exact ⟨D, hDC, by simp [hCb9]; omega, hDconn, hDz, hDu, hDdom⟩
          let D := insert z (Da ∪ Db)
          have hDc : D.card ≤ Δ := by have := card_insert_le z (Da ∪ Db); have := card_union_le Da Db; split_ifs at hDac hDbc <;> dsimp [D] <;> omega
          obtain ⟨z1, hz1⟩ := hDbz; have hz1D := (mem_inter.mp hz1).1; have hzz1 := (G.mem_neighborFinset z z1).mp (mem_inter.mp (mem_inter.mp hz1).2).1
          obtain ⟨u1, hu1⟩ := hDbu; have hu1D := (mem_inter.mp hu1).1; have huu1 := (G.mem_neighborFinset u u1).mp (mem_inter.mp (mem_inter.mp hu1).2).1
          have hDconn : IsConnectedSet G D := by
            refine ⟨⟨z, by simp [D]⟩, ?_⟩
            have hr : ∀ t ∈ D, ReachIn G D t z := fun t ht => by
              rcases mem_insert.mp ht with rfl | h1; exact rIn_refl G D (by simp [D])
              rcases mem_union.mp h1 with hDa | hDb
              · obtain ⟨p, hp⟩ := hDaconn.2 t hDa z0 hz0Da
                exact rIn_trans G D ⟨p, fun s hs => mem_insert_of_mem (mem_union_left _ (hp s hs))⟩
                  ⟨Walk.cons hzz0.symm Walk.nil, fun s hs => by simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false] at hs; rcases hs with rfl | rfl <;> (simp only [D, mem_insert, mem_union]; tauto)⟩
              · obtain ⟨p, hp⟩ := hDbconn.2 t hDb z1 hz1D
                exact rIn_trans G D ⟨p, fun s hs => mem_insert_of_mem (mem_union_right _ (hp s hs))⟩
                  ⟨Walk.cons hzz1.symm Walk.nil, fun s hs => by simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false] at hs; rcases hs with rfl | rfl <;> (simp only [D, mem_insert, mem_union]; tauto)⟩
            intro x hx y hy; exact rIn_trans G D (hr x hx) (rIn_symm G D (hr y hy))
          have hDdom : IsDomSet G D := fun v => by
            by_cases hvz : v = z; exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self _ _⟩
            by_cases hvu : v = u; exact ⟨u1, by simp [D, hu1D], by rw [hvu]; exact mem_insert_of_mem ((G.mem_neighborFinset u u1).mpr huu1)⟩
            rcases hp v hvz hvu with hva | hvb
            · rcases hDadom v hva with h1 | ⟨d, hd, hdv⟩; exact ⟨v, by simp [D, h1], mem_insert_self _ _⟩
              exact ⟨d, by simp [D, hd], mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
            · rcases hDbdom v hvb with h1 | ⟨d, hd, hdv⟩; exact ⟨v, by simp [D, h1], mem_insert_self _ _⟩
              exact ⟨d, by simp [D, hd], mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
          exact hLs_cds D hDc hDconn hDdom
  let U0 := G.neighborFinset u ∩ C0
  let U1 := G.neighborFinset u ∩ C1
  by_cases hU0_e : U0 = ∅
  · exact hU_empty C0 C1 hz0 hz1 hu0 hu1 hdisj hpart hcard_sum hno01 hC0_6 hC1_6 hC0_min hC1_min hU0_e
  · by_cases hU1_e : U1 = ∅
    · exact hU_empty C1 C0 hz1 hz0 hu1 hu0 hdisj.symm (fun v hvz hvu => (hpart v hvz hvu).symm)
        (by omega) (fun a ha b hb h => hno01 b hb a ha h.symm) hC1_6 hC0_6 hC1_min hC0_min hU1_e
    · have hU0_ne : U0.Nonempty := nonempty_iff_ne_empty.mpr hU0_e
      have hU1_ne : U1.Nonempty := nonempty_iff_ne_empty.mpr hU1_e
      have h_disconn_split : ∀ (C : Finset V) (w0 : V), w0 ∈ C → (∀ v ∈ C, 4 ≤ (G.neighborFinset v ∩ C).card) →
          ¬ (G.induce (C : Set V)).Connected →
          ∃ A1 ⊆ C, w0 ∈ A1 ∧ 5 ≤ A1.card ∧ 5 ≤ (C \ A1).card ∧ (∀ x ∈ A1, ∀ y ∈ C \ A1, ¬ G.Adj x y) := by
        intro C w0 hw0C hC4 hnc
        let A1 : Finset V := (C.attach.filter (fun y => (G.induce (C : Set V)).Reachable ⟨w0, hw0C⟩ ⟨y.1, y.2⟩)).map
          ⟨Subtype.val, Subtype.val_injective⟩
        have hA1_sub : A1 ⊆ C := fun t ht => by obtain ⟨y, _, rfl⟩ := mem_map.mp ht; exact y.2
        have hw0_A1 : w0 ∈ A1 := mem_map.mpr ⟨⟨w0, hw0C⟩, mem_filter.mpr ⟨mem_attach _ _, SimpleGraph.Reachable.refl _⟩, rfl⟩
        have hno12 : ∀ x ∈ A1, ∀ y ∈ C \ A1, ¬ G.Adj x y := fun x hx y hy hxy => by
          obtain ⟨⟨x', hx'⟩, hx1, rfl⟩ := mem_map.mp hx
          have hyC := (mem_sdiff.mp hy).1; have hyn := (mem_sdiff.mp hy).2
          have hadj : (G.induce (C : Set V)).Adj ⟨x', hx'⟩ ⟨y, hyC⟩ := hxy
          exact hyn (mem_map.mpr ⟨⟨y, hyC⟩, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hx1).2.trans hadj.reachable⟩, rfl⟩)
        have hA2_ne : (C \ A1).Nonempty := by
          by_contra h0; rw [not_nonempty_iff_eq_empty] at h0
          have heq : A1 = C := eq_of_subset_of_card_le hA1_sub (by have := card_sdiff_of_subset hA1_sub; rw [h0, card_empty] at this; omega)
          apply hnc; haveI : Nonempty (C : Set V) := ⟨⟨w0, hw0C⟩⟩; refine SimpleGraph.Connected.mk fun x y => ?_
          have hxA : x.1 ∈ A1 := by rw [heq]; exact x.2
          have hyA : y.1 ∈ A1 := by rw [heq]; exact y.2
          obtain ⟨⟨x', hx'⟩, hx1', hxe⟩ := mem_map.mp hxA; obtain ⟨⟨y', hy'⟩, hy1', hye⟩ := mem_map.mp hyA
          have hsub_r : ∀ {a b : (C : Set V)}, a = b → (G.induce (C : Set V)).Reachable a b := fun h => h ▸ SimpleGraph.Reachable.refl _
          exact (hsub_r (Subtype.ext hxe.symm)).trans ((mem_filter.mp hx1').2.symm.trans ((mem_filter.mp hy1').2.trans (hsub_r (Subtype.ext hye))))
        have hA1_5 : 5 ≤ A1.card := by
          have hsub : insert w0 (G.neighborFinset w0 ∩ C) ⊆ A1 := insert_subset hw0_A1 fun t ht => by
            by_contra hnt; exact hno12 w0 hw0_A1 t (mem_sdiff.mpr ⟨(mem_inter.mp ht).2, hnt⟩) ((G.mem_neighborFinset w0 t).mp (mem_inter.mp ht).1)
          have hwn : w0 ∉ G.neighborFinset w0 ∩ C := fun h => G.irrefl ((G.mem_neighborFinset w0 w0).mp (mem_inter.mp h).1)
          have h1 := card_le_card hsub; rw [card_insert_of_notMem hwn] at h1; have := hC4 w0 hw0C; omega
        have hA2_5 : 5 ≤ (C \ A1).card := by
          obtain ⟨y, hy⟩ := hA2_ne
          have hsub : insert y (G.neighborFinset y ∩ C) ⊆ C \ A1 := insert_subset hy fun t ht =>
            mem_sdiff.mpr ⟨(mem_inter.mp ht).2, fun ht1 => hno12 t ht1 y hy ((G.mem_neighborFinset y t).mp (mem_inter.mp ht).1).symm⟩
          have hyn : y ∉ G.neighborFinset y ∩ C := fun h => G.irrefl ((G.mem_neighborFinset y y).mp (mem_inter.mp h).1)
          have h1 := card_le_card hsub; rw [card_insert_of_notMem hyn] at h1; have := hC4 y (mem_sdiff.mp hy).1; omega
        exact ⟨A1, hA1_sub, hw0_A1, hA1_5, hA2_5, hno12⟩
      have h_single_side_cds_5 : ∀ (C : Finset V) (u1 : V), u1 ∈ C → 6 ≤ C.card → C.card ≤ 11 →
          (∀ v ∈ C, 5 ≤ (G.neighborFinset v ∩ C).card) →
          ∃ D ⊆ C, u1 ∈ D ∧ D.card ≤ (if C.card ≤ 7 then C.card - 5 else if C.card ≤ 9 then C.card - 6 else C.card - 7) ∧
            IsConnectedSet G D ∧ ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
        intro C u1 hu1C hC6 hC12 hC5
        by_cases hC6' : C.card = 6
        · refine ⟨{u1}, singleton_subset_iff.mpr hu1C, mem_singleton_self u1, by simp [hC6'], isConnectedSet_singleton G u1, fun v hv => ?_⟩
          by_cases hvu : v = u1; exact Or.inl (by simp [hvu])
          have hsub : G.neighborFinset u1 ∩ C ⊆ C.erase u1 := fun t ht =>
            mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset u1 t).mp (mem_inter.mp ht).1)).symm, (mem_inter.mp ht).2⟩
          have heq := eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hu1C, hC6']; exact hC5 u1 hu1C)
          exact Or.inr ⟨u1, mem_singleton_self u1, (G.mem_neighborFinset u1 v).mp (mem_inter.mp (heq ▸ mem_erase.mpr ⟨hvu, hv⟩)).1⟩
        · by_cases hC7 : C.card = 7
          · obtain ⟨D, hDC, hu1D, hDc, hDconn, hDdom⟩ := conn_dom_deg4_le8 G C u1 hu1C (by omega) fun v hv => by have := hC5 v hv; omega
            exact ⟨D, hDC, hu1D, by simp [hC7] at hDc ⊢; omega, hDconn, hDdom⟩
          · by_cases hC8 : C.card = 8
            · obtain ⟨D, hDC, hu1D, hDc, hDconn, hDdom⟩ := conn_dom_deg5_8_le2 G C hC8 u1 hu1C hC5
              exact ⟨D, hDC, hu1D, by simp [hC8]; omega, hDconn, hDdom⟩
            · by_cases hC9 : C.card = 9
              · obtain ⟨D, hDC, hu1D, hDc, hDconn, hDdom⟩ := conn_dom_deg5_9_le3 G C u1 hu1C hC9 hC5
                exact ⟨D, hDC, hu1D, by simp [hC9]; omega, hDconn, hDdom⟩
              · have hC_ge10 : 10 ≤ C.card := by omega
                by_cases hC_conn : (G.induce (C : Set V)).Connected
                · obtain ⟨D, hDC, hu1D, hDc, hDconn, hDdom⟩ := conn_dom_deg5_10_12 G C hC_conn u1 hu1C hC_ge10 (by omega)
                    (fun v hv => by have := hC5 v hv; omega) (hC5 u1 hu1C)
                  exact ⟨D, hDC, hu1D, by split_ifs <;> omega, hDconn, hDdom⟩
                · obtain ⟨A1, hA1C, hu1A1, hA1_5, hA2_5, hno12⟩ := h_disconn_split C u1 hu1C (fun v hv => by have := hC5 v hv; omega) hC_conn
                  have hA1_6 : 6 ≤ A1.card := by
                    by_contra hlt; have h5 : A1.card = 5 := by omega
                    have hsub : G.neighborFinset u1 ∩ C ⊆ A1.erase u1 := fun t ht =>
                      mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset u1 t).mp (mem_inter.mp ht).1)).symm,
                        by by_contra hnt; exact hno12 u1 hu1A1 t (mem_sdiff.mpr ⟨(mem_inter.mp ht).2, hnt⟩) ((G.mem_neighborFinset u1 t).mp (mem_inter.mp ht).1)⟩
                    have := card_le_card hsub; rw [card_erase_of_mem hu1A1, h5] at this; have := hC5 u1 hu1C; omega
                  have hA2_6 : 6 ≤ (C \ A1).card := by
                    obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < (C \ A1).card)
                    by_contra hlt; have h5 : (C \ A1).card = 5 := by omega
                    have hsub : G.neighborFinset y ∩ C ⊆ (C \ A1).erase y := fun t ht =>
                      mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset y t).mp (mem_inter.mp ht).1)).symm,
                        mem_sdiff.mpr ⟨(mem_inter.mp ht).2, fun ht1 => hno12 t ht1 y hy ((G.mem_neighborFinset y t).mp (mem_inter.mp ht).1).symm⟩⟩
                    have := card_le_card hsub; rw [card_erase_of_mem hy, h5] at this; have := hC5 y (mem_sdiff.mp hy).1; omega
                  have hsd : A1.card + (C \ A1).card = C.card := by have := card_sdiff_of_subset hA1C; omega
                  exfalso; omega
      have h_single_side_cds_5_disconn : ∀ (C : Finset V) (u1 : V), u1 ∈ C → 6 ≤ C.card → C.card ≤ 11 →
          (∀ v ∈ C, 5 ≤ (G.neighborFinset v ∩ C).card) →
          ∃ D ⊆ C, u1 ∈ D ∧ D.card ≤ (if C.card ≤ 7 then C.card - 5 else if C.card ≤ 9 then C.card - 6 else C.card - 7) ∧
            IsConnectedSet G D ∧ ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v :=
        fun C u1 hu1C hC6 hC11 hC5 => h_single_side_cds_5 C u1 hu1C hC6 hC11 hC5
      -- Helper for hglue_diff / hglue_zu:
      have hglue_diff : ∀ (Ca Cb : Finset V), 3 ≤ Ca.card → 3 ≤ Cb.card → Disjoint Ca Cb →
          z ∉ Ca → z ∉ Cb → u ∉ Ca → u ∉ Cb → Ca.card + Cb.card + 2 = Fintype.card V →
          (∀ a ∈ Ca, ∀ b ∈ Ca, a ≠ b →
            ∃ P : PathVec G (Ca.card - 1), P.f 0 = a ∧ P.f (Fin.last _) = b ∧ ∀ i, P.f i ∈ Ca) →
          (∀ a ∈ Cb, ∀ b ∈ Cb, a ≠ b →
            ∃ P : PathVec G (Cb.card - 1), P.f 0 = a ∧ P.f (Fin.last _) = b ∧ ∀ i, P.f i ∈ Cb) →
          (G.neighborFinset u ∩ Cb).Nonempty →
          (∃ za ∈ Ca, ∃ ua ∈ Ca, za ≠ ua ∧ G.Adj z za ∧ G.Adj u ua) → IsTraceable G := by
        intro Ca Cb hCa3 hCb3 hdj hza hzb hua hub hcs hHCa hHCb hUb ⟨za, hzaC, ua, huaC, hne, hadj_z, hadj_u⟩
        obtain ⟨ub, hub'⟩ := hUb
        have hubC : ub ∈ Cb := (mem_inter.mp hub').2; have hadj_ub : G.Adj u ub := (G.mem_neighborFinset u ub).mp (mem_inter.mp hub').1
        obtain ⟨bb, hbb⟩ := card_pos.mp (by rw [card_erase_of_mem hubC]; omega : 0 < (Cb.erase ub).card)
        obtain ⟨Pa, hPa0, hPal, hPaC⟩ := hHCa za hzaC ua huaC hne
        obtain ⟨Pb, hPb0, _, hPbC⟩ := hHCb ub hubC bb (mem_erase.mp hbb).2 (mem_erase.mp hbb).1.symm
        let Qa := Pa.consHead z (fun i h => hza (h ▸ hPaC i)) (hPa0 ▸ hadj_z)
        let Qb := Pb.consHead u (fun i h => hub (h ▸ hPbC i)) (hPb0 ▸ hadj_ub)
        have hQal : Qa.f (Fin.last _) = ua := by
          dsimp only [Qa, PathVec.consHead]; have hnz : ¬ ((Fin.last (Ca.card - 1 + 1)).1 = 0) := by simp
          simp only [hnz, ↓reduceDIte]; convert hPal using 2; exact Fin.ext (by simp)
        have hQb0 : Qb.f 0 = u := by simp [Qb, PathVec.consHead]
        have hQdisj : ∀ i j, Qa.f i ≠ Qb.f j := fun i j => by
          by_cases h1 : i.1 = 0 <;> by_cases h2 : j.1 = 0 <;>
            simp only [Qa, Qb, PathVec.consHead, h1, h2, ↓reduceDIte]
          · exact huz.symm
          · exact fun h => hzb (h ▸ hPbC _)
          · exact fun h => hua (h ▸ hPaC _)
          · exact fun h => (Finset.disjoint_left.mp hdj) (hPaC _) (h ▸ hPbC _)
        exact isTraceable_of_pathVec_card G (Qa.appendEdge Qb hQdisj (by rw [hQal, hQb0]; exact hadj_u.symm)) (by omega)
      have hglue_zu : ∀ (Ca Cb : Finset V), 3 ≤ Ca.card → 3 ≤ Cb.card → Disjoint Ca Cb →
          z ∉ Ca → z ∉ Cb → u ∉ Ca → u ∉ Cb → Ca.card + Cb.card + 2 = Fintype.card V →
          (∀ a ∈ Ca, ∀ b ∈ Ca, a ≠ b →
            ∃ P : PathVec G (Ca.card - 1), P.f 0 = a ∧ P.f (Fin.last _) = b ∧ ∀ i, P.f i ∈ Ca) →
          (∀ a ∈ Cb, ∀ b ∈ Cb, a ≠ b →
            ∃ P : PathVec G (Cb.card - 1), P.f 0 = a ∧ P.f (Fin.last _) = b ∧ ∀ i, P.f i ∈ Cb) →
          (G.neighborFinset u ∩ Cb).Nonempty →
          (∃ za ∈ Ca, G.Adj z za) → G.Adj z u → IsTraceable G := by
        intro Ca Cb hCa3 hCb3 hdj hza hzb hua hub hcs hHCa hHCb hUb ⟨za, hzaC, hadj_z⟩ hadj_zu
        obtain ⟨aa, haa⟩ := card_pos.mp (by rw [card_erase_of_mem hzaC]; omega : 0 < (Ca.erase za).card)
        obtain ⟨ub, hub'⟩ := hUb; have hubC : ub ∈ Cb := (mem_inter.mp hub').2
        have hadj_ub : G.Adj u ub := (G.mem_neighborFinset u ub).mp (mem_inter.mp hub').1
        obtain ⟨bb, hbb⟩ := card_pos.mp (by rw [card_erase_of_mem hubC]; omega : 0 < (Cb.erase ub).card)
        obtain ⟨Pa, _, hPal, hPaC⟩ := hHCa aa (mem_erase.mp haa).2 za hzaC (mem_erase.mp haa).1
        obtain ⟨Pb, hPb0, _, hPbC⟩ := hHCb ub hubC bb (mem_erase.mp hbb).2 (mem_erase.mp hbb).1.symm
        let Qa := Pa.snocTail z (fun i h => hza (h ▸ hPaC i)) (hPal ▸ hadj_z.symm)
        let Qb := Pb.consHead u (fun i h => hub (h ▸ hPbC i)) (hPb0 ▸ hadj_ub)
        have hQal : Qa.f (Fin.last _) = z := by simp [Qa, PathVec.snocTail]
        have hQb0 : Qb.f 0 = u := by simp [Qb, PathVec.consHead]
        have hQdisj : ∀ i j, Qa.f i ≠ Qb.f j := fun i j => by
          dsimp only [Qa, Qb, PathVec.snocTail, PathVec.consHead]
          split_ifs with h1 h2 h2
          · exact fun h => hua (h ▸ hPaC _)
          · exact fun h => (Finset.disjoint_left.mp hdj) (hPaC _) (h ▸ hPbC _)
          · exact huz.symm
          · exact fun h => hzb (h ▸ hPbC _)
        exact isTraceable_of_pathVec_card G (Qa.appendEdge Qb hQdisj (by rw [hQal, hQb0]; exact hadj_zu)) (by omega)
      have hsingle_absurd_17to20 : ∀ (Ca Cb : Finset V) (za : V),
          z ∉ Ca → z ∉ Cb → u ∉ Ca → u ∉ Cb → Disjoint Ca Cb →
          (∀ v : V, v ≠ z → v ≠ u → v ∈ Ca ∨ v ∈ Cb) →
          Ca.card + Cb.card = 10 + Δ → (∀ a ∈ Ca, ∀ b ∈ Cb, ¬ G.Adj a b) →
          6 ≤ Ca.card → 6 ≤ Cb.card → (∀ v ∈ Ca, 4 ≤ (G.neighborFinset v ∩ Ca).card) →
          za ∈ Ca → G.Adj z za → G.Adj u za →
          (∀ w ∈ Ca, G.Adj z w → w = za) → (∀ w ∈ Ca, G.Adj u w → w = za) →
          (∀ w ∈ Cb, ¬ G.Adj z w) → (G.neighborFinset u ∩ Cb).Nonempty → ¬ G.Adj z u → False := by
        intro Ca Cb za hza hzb hua hub hdj hp hcs hnab hCa6 hCb6 hCa_min hzaC hzza huza hZa hUa hZb hUb_ne hnzu
        have hCa_off6 : ∀ w ∈ Ca, w ≠ za → 6 ≤ (G.neighborFinset w ∩ Ca).card := fun w hw hwne => by
          have h1 := hside_deg Ca Cb hza hua hp hnab w hw
          have hnz' : w ∉ G.neighborFinset z ∩ Ca := fun h => hwne (hZa w hw ((G.mem_neighborFinset z w).mp (mem_inter.mp h).1))
          have hnu' : w ∉ G.neighborFinset u ∩ Ca := fun h => hwne (hUa w hw ((G.mem_neighborFinset u w).mp (mem_inter.mp h).1))
          simp only [hnz', hnu', ↓reduceIte] at h1; exact h1
        have hCa_ge7 : 7 ≤ Ca.card := by
          obtain ⟨w, hw⟩ := card_pos.mp (by rw [card_erase_of_mem hzaC]; omega : 0 < (Ca.erase za).card)
          have hsub : G.neighborFinset w ∩ Ca ⊆ Ca.erase w := fun t ht =>
            mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset w t).mp (mem_inter.mp ht).1)).symm, (mem_inter.mp ht).2⟩
          have := card_le_card hsub; rw [card_erase_of_mem (erase_subset _ _ hw)] at this
          have := hCa_off6 w (erase_subset _ _ hw) (mem_erase.mp hw).1; omega
        have hCb_le11 : Cb.card ≤ 11 := by omega
        have hCb_min5 : ∀ w ∈ Cb, 5 ≤ (G.neighborFinset w ∩ Cb).card := fun w hw => by
          have h1 := hside_deg Cb Ca hzb hub (fun t htz htu => (hp t htz htu).symm) (fun a ha b hb h => hnab b hb a ha h.symm) w hw
          have hnz' : w ∉ G.neighborFinset z ∩ Cb := fun h => hZb w hw ((G.mem_neighborFinset z w).mp (mem_inter.mp h).1)
          simp only [hnz', ↓reduceIte] at h1; split_ifs at h1 <;> omega
        obtain ⟨Da, hDaC, hzaDa, hDac, hDaconn, hDadom⟩ : ∃ D ⊆ Ca, za ∈ D ∧
            D.card ≤ (if Ca.card ≤ 8 then 2 else if Ca.card = 9 then 3 else Ca.card - 7) ∧
            IsConnectedSet G D ∧ ∀ v ∈ Ca, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
          by_cases hCa8 : Ca.card ≤ 8
          · let Na := G.neighborFinset za ∩ Ca
            let Ba := (Ca.erase za) \ Na
            have hNa4 : 4 ≤ Na.card := hCa_min za hzaC
            have hNa_sub : Na ⊆ Ca.erase za := fun t ht =>
              mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset za t).mp (mem_inter.mp ht).1)).symm, (mem_inter.mp ht).2⟩
            have hBa_le3 : Ba.card ≤ 3 := by
              have h1 : Ba.card = (Ca.erase za).card - Na.card := by dsimp only [Ba]; rw [card_sdiff, inter_eq_left.mpr hNa_sub]
              rw [card_erase_of_mem hzaC] at h1; omega
            by_cases hBae : Ba = ∅
            · refine ⟨{za}, singleton_subset_iff.mpr hzaC, mem_singleton_self za, by simp [hCa8], isConnectedSet_singleton G za, fun v hv => ?_⟩
              by_cases hvz : v = za; exact Or.inl (by simp [hvz])
              have hvN : v ∈ Na := by by_contra hnv; exact notMem_empty v (hBae ▸ mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvz, hv⟩, hnv⟩)
              exact Or.inr ⟨za, mem_singleton_self za, (G.mem_neighborFinset za v).mp (mem_inter.mp hvN).1⟩
            · have hBa_ne : Ba.Nonempty := nonempty_iff_ne_empty.mpr hBae
              have hmiss : ∀ w ∈ Ba, (Na.filter (fun x => ¬ G.Adj x w)).card ≤ 1 := fun w hw => by
                have hwC := (mem_erase.mp (mem_sdiff.mp hw).1).2; have hwne := (mem_erase.mp (mem_sdiff.mp hw).1).1
                have hsub : Na.filter (fun x => ¬ G.Adj x w) ⊆ (Ca.erase w) \ (G.neighborFinset w ∩ Ca) := fun t ht => by
                  have htN := (mem_filter.mp ht).1; have htw : t ≠ w := fun h => (mem_sdiff.mp hw).2 (h ▸ htN)
                  exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨htw, (inter_subset_right : Na ⊆ Ca) htN⟩,
                    fun h => (mem_filter.mp ht).2 ((G.mem_neighborFinset w t).mp (mem_inter.mp h).1).symm⟩
                have hsub2 : G.neighborFinset w ∩ Ca ⊆ Ca.erase w := fun t ht =>
                  mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset w t).mp (mem_inter.mp ht).1)).symm, (mem_inter.mp ht).2⟩
                have h1 := card_le_card hsub; rw [card_sdiff, inter_eq_left.mpr hsub2, card_erase_of_mem hwC] at h1
                have := hCa_off6 w hwC hwne; omega
              obtain ⟨va, hvaNa, hva0⟩ := exists_single_avg G Na Ba (r := 1) (m := 0) hmiss (by omega)
              have hva_dom : ∀ w ∈ Ba, G.Adj va w := fun w hw => by
                by_contra hna; have hpos : 0 < (Ba.filter (fun t => ¬ G.Adj va t)).card := card_pos.mpr ⟨w, mem_filter.mpr ⟨hw, hna⟩⟩; omega
              refine ⟨{za, va}, insert_subset hzaC (singleton_subset_iff.mpr ((inter_subset_right : Na ⊆ Ca) hvaNa)),
                mem_insert_self _ _, (card_insert_le _ _).trans (by rw [card_singleton]; simp [hCa8]),
                isConnectedSet_pair_s6 G ((G.mem_neighborFinset za va).mp (mem_inter.mp hvaNa).1), fun v hv => ?_⟩
              by_cases hvz : v = za; exact Or.inl (by simp [hvz])
              by_cases hvN : v ∈ Na; exact Or.inr ⟨za, mem_insert_self _ _, (G.mem_neighborFinset za v).mp (mem_inter.mp hvN).1⟩
              exact Or.inr ⟨va, mem_insert_of_mem (mem_singleton_self va), hva_dom v (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvz, hv⟩, hvN⟩)⟩
          · by_cases hCa9 : Ca.card = 9
            · obtain ⟨D, hDC, hDc, hDconn, hDz, _, hDdom⟩ := conn_dom_9_of_nz_nu G Ca {za} {za} hCa9
                (singleton_subset_iff.mpr hzaC) (singleton_subset_iff.mpr hzaC) (singleton_nonempty za) (singleton_nonempty za)
                fun v hv => by
                  by_cases hvz : v = za
                  · subst hvz; simp only [mem_singleton, ↓reduceIte]; have := hCa_min v hv; omega
                  · have := hCa_off6 v hv hvz; simp only [mem_singleton, hvz, ↓reduceIte]; omega
              obtain ⟨w, hw⟩ := hDz; rw [mem_singleton.mp (mem_inter.mp hw).2] at hw
              exact ⟨D, hDC, (mem_inter.mp hw).1, by simp [hCa8, hCa9]; omega, hDconn, hDdom⟩
            · have hCa_ge10 : 10 ≤ Ca.card := by omega
              have hCa_le12 : Ca.card ≤ 12 := by omega
              have hCa_conn : (G.induce (Ca : Set V)).Connected := by
                by_contra hnc
                obtain ⟨A1, hA1C, hzaA1, hA1_5, hA2_5, hno12⟩ := h_disconn_split Ca za hzaC hCa_min hnc
                obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < (Ca \ A1).card)
                have hyne : y ≠ za := fun h => (mem_sdiff.mp hy).2 (h ▸ hzaA1)
                have hA2_7 : 7 ≤ (Ca \ A1).card := by
                  have hsub : insert y (G.neighborFinset y ∩ Ca) ⊆ Ca \ A1 := insert_subset hy fun t ht =>
                    mem_sdiff.mpr ⟨(mem_inter.mp ht).2, fun ht1 => hno12 t ht1 y hy ((G.mem_neighborFinset y t).mp (mem_inter.mp ht).1).symm⟩
                  have hyn : y ∉ G.neighborFinset y ∩ Ca := fun h => G.irrefl ((G.mem_neighborFinset y y).mp (mem_inter.mp h).1)
                  have h1 := card_le_card hsub; rw [card_insert_of_notMem hyn] at h1; have := hCa_off6 y (mem_sdiff.mp hy).1 hyne; omega
                have hA1_eq5 : A1.card = 5 := by have := card_sdiff_of_subset hA1C; omega
                obtain ⟨w, hw⟩ := card_pos.mp (by rw [card_erase_of_mem hzaA1, hA1_eq5]; omega : 0 < (A1.erase za).card)
                have hsub : G.neighborFinset w ∩ Ca ⊆ A1.erase w := fun t ht =>
                  mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset w t).mp (mem_inter.mp ht).1)).symm,
                    by by_contra hnt; exact hno12 w (erase_subset _ _ hw) t (mem_sdiff.mpr ⟨(mem_inter.mp ht).2, hnt⟩) ((G.mem_neighborFinset w t).mp (mem_inter.mp ht).1)⟩
                have h1 := card_le_card hsub; rw [card_erase_of_mem (erase_subset _ _ hw), hA1_eq5] at h1
                have := hCa_off6 w (hA1C (erase_subset _ _ hw)) (mem_erase.mp hw).1; omega
              obtain ⟨D, hDC, hzaD, hDc, hDconn, hDdom⟩ := conn_dom_deg4_sub2_strong G Ca hCa_conn za hzaC hCa_ge10 hCa_le12 (hCa_min za hzaC) (fun w hw => hCa_off6 w (mem_erase.mp hw).2 (mem_erase.mp hw).1)
              exact ⟨D, hDC, hzaD, by simp [show ¬ (Ca.card ≤ 8) by omega, hCa9]; omega, hDconn, hDdom⟩
        obtain ⟨ub, hub⟩ := hUb_ne
        obtain ⟨Db, hDbC, hubDb, hDbc, hDbconn, hDbdom⟩ := h_single_side_cds_5 Cb ub (mem_inter.mp hub).2 hCb6 (by omega) hCb_min5
        let D := insert u (Da ∪ Db)
        have hDc : D.card ≤ Δ := by
          have := card_insert_le u (Da ∪ Db); have := card_union_le Da Db; dsimp [D]
          split_ifs at hDac hDbc <;> omega
        have hu_ub : G.Adj u ub := (G.mem_neighborFinset u ub).mp (mem_inter.mp hub).1
        have hDconn : IsConnectedSet G D := by
          refine ⟨⟨u, by simp [D]⟩, ?_⟩
          have hr : ∀ t ∈ D, ReachIn G D t u := fun t ht => by
            rcases mem_insert.mp ht with rfl | h1; exact rIn_refl G D (by simp [D])
            rcases mem_union.mp h1 with hDa | hDb
            · obtain ⟨p, hp⟩ := hDaconn.2 t hDa za hzaDa
              exact rIn_trans G D ⟨p, fun s hs => mem_insert_of_mem (mem_union_left _ (hp s hs))⟩
                ⟨Walk.cons huza.symm Walk.nil, fun s hs => by simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false] at hs; rcases hs with rfl | rfl <;> (simp only [D, mem_insert, mem_union]; tauto)⟩
            · obtain ⟨p, hp⟩ := hDbconn.2 t hDb ub hubDb
              exact rIn_trans G D ⟨p, fun s hs => mem_insert_of_mem (mem_union_right _ (hp s hs))⟩
                ⟨Walk.cons hu_ub.symm Walk.nil, fun s hs => by simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false] at hs; rcases hs with rfl | rfl <;> (simp only [D, mem_insert, mem_union]; tauto)⟩
          intro x hx y hy; exact rIn_trans G D (hr x hx) (rIn_symm G D (hr y hy))
        have hDdom : IsDomSet G D := fun v => by
          by_cases hvz : v = z; exact ⟨za, by simp [D, hzaDa], by rw [hvz]; exact mem_insert_of_mem ((G.mem_neighborFinset z za).mpr hzza)⟩
          by_cases hvu : v = u; exact ⟨u, by simp [D], by rw [hvu]; exact mem_insert_self _ _⟩
          rcases hp v hvz hvu with hva | hvb
          · rcases hDadom v hva with h1 | ⟨d, hd, hdv⟩; exact ⟨v, by simp [D, h1], mem_insert_self _ _⟩
            exact ⟨d, by simp [D, hd], mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
          · rcases hDbdom v hvb with h1 | ⟨d, hd, hdv⟩; exact ⟨v, by simp [D, h1], mem_insert_self _ _⟩
            exact ⟨d, by simp [D, hd], mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
        exact hLs_cds D hDc hDconn hDdom
      by_cases hOre_both : (∀ x ∈ C0, ∀ y ∈ C0, x ≠ y → ¬ G.Adj x y →
            C0.card + 1 ≤ (G.neighborFinset x ∩ C0).card + (G.neighborFinset y ∩ C0).card) ∧
          (∀ x ∈ C1, ∀ y ∈ C1, x ≠ y → ¬ G.Adj x y →
            C1.card + 1 ≤ (G.neighborFinset x ∩ C1).card + (G.neighborFinset y ∩ C1).card)
      · have hHC0 := fun (a : V) (ha : a ∈ C0) (b : V) (hb : b ∈ C0) (hab : a ≠ b) =>
          hamPath_in_finset_of_ore G C0 (by omega) hOre_both.1 ha hb hab
        have hHC1 := fun (a : V) (ha : a ∈ C1) (b : V) (hb : b ∈ C1) (hab : a ≠ b) =>
          hamPath_in_finset_of_ore G C1 (by omega) hOre_both.2 ha hb hab
        by_cases h0d : ∃ z0 ∈ C0, ∃ u0 ∈ C0, z0 ≠ u0 ∧ G.Adj z z0 ∧ G.Adj u u0
        · exact hglue_diff C0 C1 (by omega) (by omega) hdisj hz0 hz1 hu0 hu1 hcard_sum hHC0 hHC1 hU1_ne h0d
        · by_cases h1d : ∃ z1 ∈ C1, ∃ u1 ∈ C1, z1 ≠ u1 ∧ G.Adj z z1 ∧ G.Adj u u1
          · exact hglue_diff C1 C0 (by omega) (by omega) hdisj.symm hz1 hz0 hu1 hu0 (by omega) hHC1 hHC0 hU0_ne h1d
          · by_cases hzC0 : ∃ z0 ∈ C0, G.Adj z z0
            · by_cases hzu : G.Adj z u
              · exact hglue_zu C0 C1 (by omega) (by omega) hdisj hz0 hz1 hu0 hu1 hcard_sum hHC0 hHC1 hU1_ne hzC0 hzu
              · exfalso; obtain ⟨z0, hz0C, hadj_zz0⟩ := hzC0; push Not at h0d h1d
                have hU0_eq : ∀ w ∈ C0, G.Adj u w → w = z0 := fun w hw haw => by by_contra hne; exact h0d z0 hz0C w hw (Ne.symm hne) hadj_zz0 haw
                obtain ⟨u0, hu0'⟩ := hU0_ne
                have hu0_eq : u0 = z0 := hU0_eq u0 (mem_inter.mp hu0').2 ((G.mem_neighborFinset u u0).mp (mem_inter.mp hu0').1)
                have hadj_uz0 : G.Adj u z0 := hu0_eq ▸ (G.mem_neighborFinset u u0).mp (mem_inter.mp hu0').1
                have hZ0_eq : ∀ w ∈ C0, G.Adj z w → w = z0 := fun w hw haw => by by_contra hne; exact h0d w hw z0 hz0C hne haw hadj_uz0
                have hU0_card1 : U0.card = 1 := by
                  have heq : U0 = {z0} := by ext w; simp only [U0, mem_inter, G.mem_neighborFinset, mem_singleton]; exact ⟨fun ⟨haw, hw0⟩ => hU0_eq w hw0 haw, fun h => h ▸ ⟨hadj_uz0, hz0C⟩⟩
                  rw [heq, card_singleton]
                have hU1_ge4 : 4 ≤ U1.card := by
                  have hsub : G.neighborFinset u ⊆ insert z (U0 ∪ U1) := fun y hy => by
                    have hadj := (G.mem_neighborFinset u y).mp hy
                    by_cases hyz : y = z; rw [hyz]; exact mem_insert_self _ _
                    rcases hpart y hyz hadj.ne.symm with hy0 | hy1
                    · exact mem_insert_of_mem (mem_union_left _ (mem_inter.mpr ⟨hy, hy0⟩))
                    · exact mem_insert_of_mem (mem_union_right _ (mem_inter.mpr ⟨hy, hy1⟩))
                  have h1 := (card_le_card hsub).trans (card_insert_le z (U0 ∪ U1)); have h2 := card_union_le U0 U1
                  have hdeg := hrest u huz; rw [← G.card_neighborFinset_eq_degree] at hdeg
                  have hnz_u : z ∉ G.neighborFinset u := fun h => hzu ((G.mem_neighborFinset u z).mp h).symm
                  have hsub' : G.neighborFinset u ⊆ U0 ∪ U1 := fun y hy => by
                    rcases mem_insert.mp (hsub hy) with rfl | h'; exact absurd hy hnz_u; exact h'
                  have h3 := (card_le_card hsub').trans (card_union_le U0 U1); omega
                have hZ1_empty : ∀ w ∈ C1, ¬ G.Adj z w := fun w hw haw => by
                  have hpos : 0 < (U1.erase w).card := by by_cases hm : w ∈ U1; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
                  obtain ⟨u1, hu1'⟩ := card_pos.mp hpos
                  exact h1d w hw u1 (mem_inter.mp (mem_erase.mp hu1').2).2 (mem_erase.mp hu1').1.symm
                    haw ((G.mem_neighborFinset u u1).mp (mem_inter.mp (mem_erase.mp hu1').2).1)
                exact hsingle_absurd_17to20 C0 C1 z0 hz0 hz1 hu0 hu1 hdisj hpart (by omega) hno01 hC0_6 hC1_6 hC0_min
                  hz0C hadj_zz0 hadj_uz0 hZ0_eq hU0_eq hZ1_empty hU1_ne hzu
            · by_cases hzC1 : ∃ z1 ∈ C1, G.Adj z z1
              · by_cases hzu : G.Adj z u
                · exact hglue_zu C1 C0 (by omega) (by omega) hdisj.symm hz1 hz0 hu1 hu0 (by omega) hHC1 hHC0 hU0_ne hzC1 hzu
                · exfalso; obtain ⟨z1, hz1C, hadj_zz1⟩ := hzC1; push Not at h0d h1d hzC0
                  have hU1_eq : ∀ w ∈ C1, G.Adj u w → w = z1 := fun w hw haw => by by_contra hne; exact h1d z1 hz1C w hw (Ne.symm hne) hadj_zz1 haw
                  obtain ⟨u1, hu1'⟩ := hU1_ne
                  have hu1_eq : u1 = z1 := hU1_eq u1 (mem_inter.mp hu1').2 ((G.mem_neighborFinset u u1).mp (mem_inter.mp hu1').1)
                  have hadj_uz1 : G.Adj u z1 := hu1_eq ▸ (G.mem_neighborFinset u u1).mp (mem_inter.mp hu1').1
                  have hZ1_eq : ∀ w ∈ C1, G.Adj z w → w = z1 := fun w hw haw => by by_contra hne; exact h1d w hw z1 hz1C hne haw hadj_uz1
                  exact hsingle_absurd_17to20 C1 C0 z1 hz1 hz0 hu1 hu0 hdisj.symm
                    (fun v hvz hvu => (hpart v hvz hvu).symm) (by omega)
                    (fun a ha b hb h => hno01 b hb a ha h.symm) hC1_6 hC0_6 hC1_min
                    hz1C hadj_zz1 hadj_uz1 hZ1_eq hU1_eq hzC0 hU0_ne hzu
              · exfalso; push Not at hzC0 hzC1
                have hzu : G.Adj z u := by
                  obtain ⟨p⟩ := hConn z u
                  cases p with
                  | nil => exact absurd rfl huz.symm
                  | cons hzw _ =>
                    rename_i w _
                    by_cases hwz : w = z; exact absurd (hwz ▸ hzw) G.irrefl
                    by_cases hwu : w = u; exact hwu ▸ hzw
                    rcases hpart w hwz hwu with hw0 | hw1; exact absurd hzw (hzC0 w hw0); exact absurd hzw (hzC1 w hw1)
                have hC0_min5 : ∀ v ∈ C0, 5 ≤ (G.neighborFinset v ∩ C0).card := fun v hv => by
                  have h1 := hside_deg C0 C1 hz0 hu0 hpart hno01 v hv
                  have hnv : v ∉ G.neighborFinset z ∩ C0 := fun h => hzC0 v hv ((G.mem_neighborFinset z v).mp (mem_inter.mp h).1)
                  simp only [hnv, ↓reduceIte] at h1; split_ifs at h1 <;> omega
                have hC1_min5 : ∀ v ∈ C1, 5 ≤ (G.neighborFinset v ∩ C1).card := fun v hv => by
                  have h1 := hside_deg C1 C0 hz1 hu1 (fun t htz htu => (hpart t htz htu).symm) (fun a ha b hb h => hno01 b hb a ha h.symm) v hv
                  have hnv : v ∉ G.neighborFinset z ∩ C1 := fun h => hzC1 v hv ((G.mem_neighborFinset z v).mp (mem_inter.mp h).1)
                  simp only [hnv, ↓reduceIte] at h1; split_ifs at h1 <;> omega
                have hC_ge8 : 8 ≤ C0.card ∨ 8 ≤ C1.card := by omega
                have hboth_5 : ∀ (Ca Cb : Finset V), z ∉ Ca → z ∉ Cb → u ∉ Ca → u ∉ Cb → Disjoint Ca Cb →
                    (∀ v : V, v ≠ z → v ≠ u → v ∈ Ca ∨ v ∈ Cb) → Ca.card + Cb.card = 10 + Δ →
                    (∀ a ∈ Ca, ∀ b ∈ Cb, ¬ G.Adj a b) → 8 ≤ Ca.card → 6 ≤ Cb.card → Ca.card ≤ 12 → Cb.card ≤ 12 →
                    (∀ v ∈ Ca, ¬ G.Adj z v) →
                    (∀ v ∈ Ca, 5 ≤ (G.neighborFinset v ∩ Ca).card) → (∀ v ∈ Cb, 5 ≤ (G.neighborFinset v ∩ Cb).card) →
                    (G.neighborFinset u ∩ Ca).Nonempty → (G.neighborFinset u ∩ Cb).Nonempty → False := by
                  intro Ca Cb hza hzb hua hub hdj hp hcs hnab hCa8 hCb6 hCa12 hCb12 hCa_nz hCa5 hCb5 hUa hUb
                  by_cases hCa_12_disconn : Ca.card = 12 ∧ ¬ (G.induce (Ca : Set V)).Connected
                  · obtain ⟨hCa12, hnc⟩ := hCa_12_disconn
                    have hCb6' : Cb.card = 6 := by omega
                    have hΔ8 : Δ = 8 := by omega
                    obtain ⟨u0, hu0'⟩ := hUa; have hu0C := (mem_inter.mp hu0').2
                    obtain ⟨A1, hA1C, hu0A1, _, _, hno12⟩ := h_disconn_split Ca u0 hu0C (fun v hv => by have := hCa5 v hv; omega) hnc
                    have hA1_5 : ∀ v ∈ A1, 5 ≤ (G.neighborFinset v ∩ A1).card := fun v hv => by
                      have heq : G.neighborFinset v ∩ A1 = G.neighborFinset v ∩ Ca := eq_of_subset_of_card_le
                        (inter_subset_inter Subset.rfl hA1C) (card_le_card fun t ht => mem_inter.mpr ⟨(mem_inter.mp ht).1, by
                          by_contra hnt; exact hno12 v hv t (mem_sdiff.mpr ⟨(mem_inter.mp ht).2, hnt⟩) ((G.mem_neighborFinset v t).mp (mem_inter.mp ht).1)⟩)
                      rw [heq]; exact hCa5 v (hA1C hv)
                    have hA2_5 : ∀ v ∈ Ca \ A1, 5 ≤ (G.neighborFinset v ∩ (Ca \ A1)).card := fun v hv => by
                      have heq : G.neighborFinset v ∩ (Ca \ A1) = G.neighborFinset v ∩ Ca := eq_of_subset_of_card_le
                        (inter_subset_inter Subset.rfl sdiff_subset) (card_le_card fun t ht => mem_inter.mpr ⟨(mem_inter.mp ht).1,
                          mem_sdiff.mpr ⟨(mem_inter.mp ht).2, fun ht1 => hno12 t ht1 v hv ((G.mem_neighborFinset v t).mp (mem_inter.mp ht).1).symm⟩⟩)
                      rw [heq]; exact hCa5 v (sdiff_subset hv)
                    have hA1_6 : A1.card = 6 := by
                      have h1 : 6 ≤ A1.card := by
                        have hsub : G.neighborFinset u0 ∩ A1 ⊆ A1.erase u0 := fun t ht =>
                          mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset u0 t).mp (mem_inter.mp ht).1)).symm, (mem_inter.mp ht).2⟩
                        have := card_le_card hsub; rw [card_erase_of_mem hu0A1] at this; have := hA1_5 u0 hu0A1; omega
                      have h2 : 6 ≤ (Ca \ A1).card := by
                        obtain ⟨y, hy⟩ := card_pos.mp (by have := (h_disconn_split Ca u0 hu0C (fun v hv => by have := hCa5 v hv; omega) hnc).choose_spec; omega : 0 < (Ca \ A1).card)
                        have hsub : G.neighborFinset y ∩ (Ca \ A1) ⊆ (Ca \ A1).erase y := fun t ht =>
                          mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset y t).mp (mem_inter.mp ht).1)).symm, (mem_inter.mp ht).2⟩
                        have := card_le_card hsub; rw [card_erase_of_mem hy] at this; have := hA2_5 y hy; omega
                      have hsd : A1.card + (Ca \ A1).card = 12 := by have := card_sdiff_of_subset hA1C; have := card_le_card hA1C; omega
                      omega
                    have hA2_6 : (Ca \ A1).card = 6 := by have := card_sdiff_of_subset hA1C; omega
                    obtain ⟨u2, hu2A2⟩ := card_pos.mp (by omega : 0 < (Ca \ A1).card)
                    have hA2_all_u : ∀ v ∈ Ca \ A1, G.Adj u v := fun v hv => by
                      have h1 := hside_deg Ca Cb hza hua hp hnab v (sdiff_subset hv)
                      have hnz' : v ∉ G.neighborFinset z ∩ Ca := fun h => hCa_nz v (sdiff_subset hv) ((G.mem_neighborFinset z v).mp (mem_inter.mp h).1)
                      have hsub : G.neighborFinset v ∩ (Ca \ A1) ⊆ (Ca \ A1).erase v := fun t ht =>
                        mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset v t).mp (mem_inter.mp ht).1)).symm, (mem_inter.mp ht).2⟩
                      have hle5 := (card_le_card hsub).trans (by rw [card_erase_of_mem hv, hA2_6])
                      have heq : G.neighborFinset v ∩ (Ca \ A1) = G.neighborFinset v ∩ Ca := eq_of_subset_of_card_le
                        (inter_subset_inter Subset.rfl sdiff_subset) (card_le_card fun t ht => mem_inter.mpr ⟨(mem_inter.mp ht).1,
                          mem_sdiff.mpr ⟨(mem_inter.mp ht).2, fun ht1 => hno12 t ht1 v hv ((G.mem_neighborFinset v t).mp (mem_inter.mp ht).1).symm⟩⟩)
                      have h5' : (G.neighborFinset v ∩ Ca).card ≤ 5 := heq ▸ hle5
                      simp only [hnz', ↓reduceIte] at h1
                      by_contra hnu; have hnu' : v ∉ G.neighborFinset u ∩ Ca := fun h => hnu ((G.mem_neighborFinset u v).mp (mem_inter.mp h).1)
                      simp only [hnu', ↓reduceIte] at h1; omega
                    obtain ⟨u1, hu1'⟩ := hUb; have hu1Cb := (mem_inter.mp hu1').2
                    have hu_u0 := (G.mem_neighborFinset u u0).mp (mem_inter.mp hu0').1
                    have hu_u2 := hA2_all_u u2 hu2A2
                    have hu_u1 := (G.mem_neighborFinset u u1).mp (mem_inter.mp hu1').1
                    have hA1_dom : ∀ v ∈ A1, v = u0 ∨ G.Adj u0 v := fun v hv => by
                      by_cases hvu : v = u0; exact Or.inl hvu
                      have hsub : G.neighborFinset u0 ∩ A1 ⊆ A1.erase u0 := fun t ht =>
                        mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset u0 t).mp (mem_inter.mp ht).1)).symm, (mem_inter.mp ht).2⟩
                      have heq := eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hu0A1, hA1_6]; exact hA1_5 u0 hu0A1)
                      exact Or.inr ((G.mem_neighborFinset u0 v).mp (mem_inter.mp (heq ▸ mem_erase.mpr ⟨hvu, hv⟩)).1)
                    have hA2_dom : ∀ v ∈ Ca \ A1, v = u2 ∨ G.Adj u2 v := fun v hv => by
                      by_cases hvu : v = u2; exact Or.inl hvu
                      have hsub : G.neighborFinset u2 ∩ (Ca \ A1) ⊆ (Ca \ A1).erase u2 := fun t ht =>
                        mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset u2 t).mp (mem_inter.mp ht).1)).symm, (mem_inter.mp ht).2⟩
                      have heq := eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hu2A2, hA2_6]; exact hA2_5 u2 hu2A2)
                      exact Or.inr ((G.mem_neighborFinset u2 v).mp (mem_inter.mp (heq ▸ mem_erase.mpr ⟨hvu, hv⟩)).1)
                    have hCb_dom : ∀ v ∈ Cb, v = u1 ∨ G.Adj u1 v := fun v hv => by
                      by_cases hvu : v = u1; exact Or.inl hvu
                      have hsub : G.neighborFinset u1 ∩ Cb ⊆ Cb.erase u1 := fun t ht =>
                        mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset u1 t).mp (mem_inter.mp ht).1)).symm, (mem_inter.mp ht).2⟩
                      have heq := eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hu1Cb, hCb6']; exact hCb5 u1 hu1Cb)
                      exact Or.inr ((G.mem_neighborFinset u1 v).mp (mem_inter.mp (heq ▸ mem_erase.mpr ⟨hvu, hv⟩)).1)
                    let D : Finset V := {u, u0, u2, u1}
                    have hDc : D.card ≤ Δ := by
                      have h1 := card_insert_le u {u0, u2, u1}; have h2 := card_insert_le u0 {u2, u1}
                      have h3 := card_insert_le u2 {u1}; simp at h3; dsimp [D]; omega
                    have hDconn : IsConnectedSet G D := by
                      have hc1 := isConnectedSet_pair_s6 G hu_u0
                      have hc2 := isConnectedSet_insert_of_adj G hc1 (mem_insert_self u _) hu_u2.symm
                      have hc3 := isConnectedSet_insert_of_adj G hc2 (mem_insert_of_mem (mem_insert_self u _)) hu_u1.symm
                      convert hc3 using 1; ext t; simp only [D, mem_insert, mem_singleton]; by_cases c1 : t = u <;> by_cases c2 : t = u0 <;> by_cases c3 : t = u2 <;> by_cases c4 : t = u1 <;> simp [c1, c2, c3, c4]
                    have hDdom : IsDomSet G D := fun v => by
                      by_cases hvz : v = z; exact ⟨u, by simp [D], by rw [hvz]; exact mem_insert_of_mem ((G.mem_neighborFinset z u).mpr hzu)⟩
                      by_cases hvu : v = u; exact ⟨u, by simp [D], by rw [hvu]; exact mem_insert_self _ _⟩
                      rcases hp v hvz hvu with hva | hvb
                      · by_cases hvA1 : v ∈ A1
                        · rcases hA1_dom v hvA1 with hvu0 | h'
                          · exact ⟨u0, by simp [D], by rw [hvu0]; exact mem_insert_self _ _⟩
                          · exact ⟨u0, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v u0).mpr h'.symm)⟩
                        · rcases hA2_dom v (mem_sdiff.mpr ⟨hva, hvA1⟩) with hvu2 | h'
                          · exact ⟨u2, by simp [D], by rw [hvu2]; exact mem_insert_self _ _⟩
                          · exact ⟨u2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v u2).mpr h'.symm)⟩
                      · rcases hCb_dom v hvb with hvu1 | h'
                        · exact ⟨u1, by simp [D], by rw [hvu1]; exact mem_insert_self _ _⟩
                        · exact ⟨u1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v u1).mpr h'.symm)⟩
                    exact hLs_cds D hDc hDconn hDdom
                  · obtain ⟨u0, hu0'⟩ := hUa; obtain ⟨u1, hu1'⟩ := hUb
                    have hCa_le12 : Ca.card ≤ 12 := hCa12
                    obtain ⟨Da, hDaC, hu0Da, hDac, hDaconn, hDadom⟩ :
                        ∃ D ⊆ Ca, u0 ∈ D ∧ D.card ≤ (if Ca.card = 12 then 5 else (if Ca.card ≤ 7 then Ca.card - 5 else if Ca.card ≤ 9 then Ca.card - 6 else Ca.card - 7)) ∧
                          IsConnectedSet G D ∧ ∀ v ∈ Ca, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
                      by_cases hCa12' : Ca.card = 12
                      · have hCa_conn : (G.induce (Ca : Set V)).Connected := by by_contra hnc; exact hCa_12_disconn ⟨hCa12', hnc⟩
                        obtain ⟨D, hDC, hu0D, hDc, hDconn, hDdom⟩ := conn_dom_deg5_10_12 G Ca hCa_conn u0 (mem_inter.mp hu0').2 (by omega) hCa12 (fun v hv => by have := hCa5 v hv; omega) (hCa5 u0 (mem_inter.mp hu0').2)
                        exact ⟨D, hDC, hu0D, by rw [if_pos hCa12']; omega, hDconn, hDdom⟩
                      · rw [if_neg hCa12']
                        exact h_single_side_cds_5_disconn Ca u0 (mem_inter.mp hu0').2 (by omega) (by omega) hCa5
                    obtain ⟨Db, hDbC, hu1Db, hDbc, hDbconn, hDbdom⟩ := h_single_side_cds_5 Cb u1 (mem_inter.mp hu1').2 hCb6 (by omega) hCb5
                    let D := insert u (Da ∪ Db)
                    have hDc : D.card ≤ Δ := by
                      have := card_insert_le u (Da ∪ Db); have := card_union_le Da Db; dsimp [D]
                      split_ifs at hDac hDbc <;> omega
                    have huu0 := (G.mem_neighborFinset u u0).mp (mem_inter.mp hu0').1
                    have huu1 := (G.mem_neighborFinset u u1).mp (mem_inter.mp hu1').1
                    have hDconn : IsConnectedSet G D := by
                      refine ⟨⟨u, by simp [D]⟩, ?_⟩
                      have hr : ∀ t ∈ D, ReachIn G D t u := fun t ht => by
                        rcases mem_insert.mp ht with rfl | h1; exact rIn_refl G D (by simp [D])
                        rcases mem_union.mp h1 with hDa | hDb
                        · obtain ⟨p, hp⟩ := hDaconn.2 t hDa u0 hu0Da
                          exact rIn_trans G D ⟨p, fun s hs => mem_insert_of_mem (mem_union_left _ (hp s hs))⟩
                            ⟨Walk.cons huu0.symm Walk.nil, fun s hs => by simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false] at hs; rcases hs with rfl | rfl <;> (simp only [D, mem_insert, mem_union]; tauto)⟩
                        · obtain ⟨p, hp⟩ := hDbconn.2 t hDb u1 hu1Db
                          exact rIn_trans G D ⟨p, fun s hs => mem_insert_of_mem (mem_union_right _ (hp s hs))⟩
                            ⟨Walk.cons huu1.symm Walk.nil, fun s hs => by simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false] at hs; rcases hs with rfl | rfl <;> (simp only [D, mem_insert, mem_union]; tauto)⟩
                      intro x hx y hy; exact rIn_trans G D (hr x hx) (rIn_symm G D (hr y hy))
                    have hDdom : IsDomSet G D := fun v => by
                      by_cases hvz : v = z; exact ⟨u, by simp [D], by rw [hvz]; exact mem_insert_of_mem ((G.mem_neighborFinset z u).mpr hzu)⟩
                      by_cases hvu : v = u; exact ⟨u, by simp [D], by rw [hvu]; exact mem_insert_self _ _⟩
                      rcases hp v hvz hvu with hva | hvb
                      · rcases hDadom v hva with h1 | ⟨d, hd, hdv⟩; exact ⟨v, by simp [D, h1], mem_insert_self _ _⟩
                        exact ⟨d, by simp [D, hd], mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
                      · rcases hDbdom v hvb with h1 | ⟨d, hd, hdv⟩; exact ⟨v, by simp [D, h1], mem_insert_self _ _⟩
                        exact ⟨d, by simp [D, hd], mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
                    exact hLs_cds D hDc hDconn hDdom
                rcases hC_ge8 with h08 | h18
                · exact hboth_5 C0 C1 hz0 hz1 hu0 hu1 hdisj hpart (by omega) hno01 h08 hC1_6 (by omega) (by omega) hzC0 hC0_min5 hC1_min5 hU0_ne hU1_ne
                · exact hboth_5 C1 C0 hz1 hz0 hu1 hu0 hdisj.symm (fun v hvz hvu => (hpart v hvz hvu).symm) (by omega)
                    (fun a ha b hb h => hno01 b hb a ha h.symm) h18 hC0_6 (by omega) (by omega) hzC1 hC1_min5 hC0_min5 hU1_ne hU0_ne
      · have h_fail_ore : ∀ (Ca Cb : Finset V), z ∉ Ca → z ∉ Cb → u ∉ Ca → u ∉ Cb → Disjoint Ca Cb →
            (∀ v : V, v ≠ z → v ≠ u → v ∈ Ca ∨ v ∈ Cb) → Ca.card + Cb.card = 10 + Δ →
            (∀ a ∈ Ca, ∀ b ∈ Cb, ¬ G.Adj a b) → 6 ≤ Ca.card → 6 ≤ Cb.card →
            (∀ v ∈ Ca, 4 ≤ (G.neighborFinset v ∩ Ca).card) → (∀ v ∈ Cb, 4 ≤ (G.neighborFinset v ∩ Cb).card) →
            (G.neighborFinset u ∩ Ca).Nonempty → (G.neighborFinset u ∩ Cb).Nonempty →
            (∃ x ∈ Ca, ∃ y ∈ Ca, x ≠ y ∧ ¬ G.Adj x y ∧ (G.neighborFinset x ∩ Ca).card + (G.neighborFinset y ∩ Ca).card ≤ Ca.card) →
            IsTraceable G := by
          intro Ca Cb hza hzb hua hub hdj hp hcs hnab hCa6 hCb6 hCa_min hCb_min hUa hUb ⟨x, hxC, y, hyC, hxy, hnxy, hsum_le⟩
          have hx4 := hCa_min x hxC; have hy4 := hCa_min y hyC
          have hCa_ge8 : 8 ≤ Ca.card := by omega
          have hCa_le12 : Ca.card ≤ 12 := by omega
          have hCb_le10 : Cb.card ≤ 10 := by omega
          have hZa_le5 : (G.neighborFinset z ∩ Ca).card ≤ 5 := by have := hZ_sum Ca Cb hdj; omega
          have hZb_le5 : (G.neighborFinset z ∩ Cb).card ≤ 5 := by have := hZ_sum Ca Cb hdj; omega
          have hCb_conn_le9 : Cb.card ≤ 9 → (G.induce (Cb : Set V)).Connected := fun h9 =>
            h_conn_le9 Cb (card_pos.mp (by omega : 0 < Cb.card)) h9 hCb_min
          have hDb_u_only : ∀ (u1 : V), u1 ∈ Cb → Cb.card ≤ 9 →
              ∃ D ⊆ Cb, u1 ∈ D ∧ D.card ≤ (if Cb.card ≤ 7 then 2 else 3) ∧ IsConnectedSet G D ∧
                ∀ v ∈ Cb, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
            intro u1 hu1 hCb9
            by_cases hCb8 : Cb.card ≤ 8
            · have := hCb_conn_le9 hCb9
              obtain ⟨D, hDC, hu1D, hDc, hDconn, hDdom⟩ := conn_dom_deg4_le8 G Cb u1 hu1 hCb8 hCb_min
              exact ⟨D, hDC, hu1D, by split_ifs at hDc ⊢ <;> omega, hDconn, hDdom⟩
            · have hCb9' : Cb.card = 9 := by omega
              have := hCb_conn_le9 hCb9
              obtain ⟨D, hDC, hu1D, hDc, hDconn, hDdom⟩ := conn_dom_deg4_sub2 G Cb this u1 hu1 (by omega) hCb_min
              exact ⟨D, hDC, hu1D, by simp [show ¬ (Cb.card ≤ 7) by omega]; omega, hDconn, hDdom⟩
          have h_cds_join_z_in_a : ∀ (Da Db : Finset V), Da ⊆ Ca → Db ⊆ Cb →
              (Da ∩ (G.neighborFinset z ∩ Ca)).Nonempty → (Da ∩ (G.neighborFinset u ∩ Ca)).Nonempty →
              (Db ∩ (G.neighborFinset u ∩ Cb)).Nonempty → Da.card + Db.card + 1 ≤ Δ →
              IsConnectedSet G Da → IsConnectedSet G Db →
              (∀ v ∈ Ca, v ∈ Da ∨ ∃ d ∈ Da, G.Adj d v) → (∀ v ∈ Cb, v ∈ Db ∨ ∃ d ∈ Db, G.Adj d v) → False := by
            intro Da Db hDaC hDbC hDaz hDau hDbu hDc hDaconn hDbconn hDadom hDbdom
            obtain ⟨z0, hz0⟩ := hDaz; have hz0D := (mem_inter.mp hz0).1; have hzz0 := (G.mem_neighborFinset z z0).mp (mem_inter.mp (mem_inter.mp hz0).2).1
            obtain ⟨u0, hu0⟩ := hDau; have hu0D := (mem_inter.mp hu0).1; have huu0 := (G.mem_neighborFinset u u0).mp (mem_inter.mp (mem_inter.mp hu0).2).1
            obtain ⟨u1, hu1⟩ := hDbu; have hu1D := (mem_inter.mp hu1).1; have huu1 := (G.mem_neighborFinset u u1).mp (mem_inter.mp (mem_inter.mp hu1).2).1
            let D := insert u (Da ∪ Db)
            have hDcard : D.card ≤ Δ := by have := card_insert_le u (Da ∪ Db); have := card_union_le Da Db; dsimp [D]; omega
            have hDconn : IsConnectedSet G D := by
              refine ⟨⟨u, by simp [D]⟩, ?_⟩
              have hr : ∀ t ∈ D, ReachIn G D t u := fun t ht => by
                rcases mem_insert.mp ht with rfl | h1; exact rIn_refl G D (by simp [D])
                rcases mem_union.mp h1 with hDa | hDb
                · obtain ⟨p, hp⟩ := hDaconn.2 t hDa u0 hu0D
                  exact rIn_trans G D ⟨p, fun s hs => mem_insert_of_mem (mem_union_left _ (hp s hs))⟩
                    ⟨Walk.cons huu0.symm Walk.nil, fun s hs => by simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false] at hs; rcases hs with rfl | rfl <;> (simp only [D, mem_insert, mem_union]; tauto)⟩
                · obtain ⟨p, hp⟩ := hDbconn.2 t hDb u1 hu1D
                  exact rIn_trans G D ⟨p, fun s hs => mem_insert_of_mem (mem_union_right _ (hp s hs))⟩
                    ⟨Walk.cons huu1.symm Walk.nil, fun s hs => by simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false] at hs; rcases hs with rfl | rfl <;> (simp only [D, mem_insert, mem_union]; tauto)⟩
              intro a ha b hb; exact rIn_trans G D (hr a ha) (rIn_symm G D (hr b hb))
            have hDdom : IsDomSet G D := fun v => by
              by_cases hvz : v = z; exact ⟨z0, by simp [D, hz0D], by rw [hvz]; exact mem_insert_of_mem ((G.mem_neighborFinset z z0).mpr hzz0)⟩
              by_cases hvu : v = u; exact ⟨u, by simp [D], by rw [hvu]; exact mem_insert_self _ _⟩
              rcases hp v hvz hvu with hva | hvb
              · rcases hDadom v hva with h1 | ⟨d, hd, hdv⟩; exact ⟨v, by simp [D, h1], mem_insert_self _ _⟩
                exact ⟨d, by simp [D, hd], mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
              · rcases hDbdom v hvb with h1 | ⟨d, hd, hdv⟩; exact ⟨v, by simp [D, h1], mem_insert_self _ _⟩
                exact ⟨d, by simp [D, hd], mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
            exact hLs_cds D hDcard hDconn hDdom
          have h_cds_join_z_in_b : ∀ (Da Db : Finset V), Da ⊆ Ca → Db ⊆ Cb →
              (Da ∩ (G.neighborFinset u ∩ Ca)).Nonempty →
              (Db ∩ (G.neighborFinset z ∩ Cb)).Nonempty → (Db ∩ (G.neighborFinset u ∩ Cb)).Nonempty →
              Da.card + Db.card + 1 ≤ Δ → IsConnectedSet G Da → IsConnectedSet G Db →
              (∀ v ∈ Ca, v ∈ Da ∨ ∃ d ∈ Da, G.Adj d v) → (∀ v ∈ Cb, v ∈ Db ∨ ∃ d ∈ Db, G.Adj d v) → False := by
            intro Da Db hDaC hDbC hDau hDbz hDbu hDc hDaconn hDbconn hDadom hDbdom
            obtain ⟨u0, hu0⟩ := hDau; have hu0D := (mem_inter.mp hu0).1; have huu0 := (G.mem_neighborFinset u u0).mp (mem_inter.mp (mem_inter.mp hu0).2).1
            obtain ⟨z1, hz1⟩ := hDbz; have hz1D := (mem_inter.mp hz1).1; have hzz1 := (G.mem_neighborFinset z z1).mp (mem_inter.mp (mem_inter.mp hz1).2).1
            obtain ⟨u1, hu1⟩ := hDbu; have hu1D := (mem_inter.mp hu1).1; have huu1 := (G.mem_neighborFinset u u1).mp (mem_inter.mp (mem_inter.mp hu1).2).1
            let D := insert u (Da ∪ Db)
            have hDcard : D.card ≤ Δ := by have := card_insert_le u (Da ∪ Db); have := card_union_le Da Db; dsimp [D]; omega
            have hDconn : IsConnectedSet G D := by
              refine ⟨⟨u, by simp [D]⟩, ?_⟩
              have hr : ∀ t ∈ D, ReachIn G D t u := fun t ht => by
                rcases mem_insert.mp ht with rfl | h1; exact rIn_refl G D (by simp [D])
                rcases mem_union.mp h1 with hDa | hDb
                · obtain ⟨p, hp⟩ := hDaconn.2 t hDa u0 hu0D
                  exact rIn_trans G D ⟨p, fun s hs => mem_insert_of_mem (mem_union_left _ (hp s hs))⟩
                    ⟨Walk.cons huu0.symm Walk.nil, fun s hs => by simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false] at hs; rcases hs with rfl | rfl <;> (simp only [D, mem_insert, mem_union]; tauto)⟩
                · obtain ⟨p, hp⟩ := hDbconn.2 t hDb u1 hu1D
                  exact rIn_trans G D ⟨p, fun s hs => mem_insert_of_mem (mem_union_right _ (hp s hs))⟩
                    ⟨Walk.cons huu1.symm Walk.nil, fun s hs => by simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false] at hs; rcases hs with rfl | rfl <;> (simp only [D, mem_insert, mem_union]; tauto)⟩
              intro a ha b hb; exact rIn_trans G D (hr a ha) (rIn_symm G D (hr b hb))
            have hDdom : IsDomSet G D := fun v => by
              by_cases hvz : v = z; exact ⟨z1, by simp [D, hz1D], by rw [hvz]; exact mem_insert_of_mem ((G.mem_neighborFinset z z1).mpr hzz1)⟩
              by_cases hvu : v = u; exact ⟨u, by simp [D], by rw [hvu]; exact mem_insert_self _ _⟩
              rcases hp v hvz hvu with hva | hvb
              · rcases hDadom v hva with h1 | ⟨d, hd, hdv⟩; exact ⟨v, by simp [D, h1], mem_insert_self _ _⟩
                exact ⟨d, by simp [D, hd], mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
              · rcases hDbdom v hvb with h1 | ⟨d, hd, hdv⟩; exact ⟨v, by simp [D, h1], mem_insert_self _ _⟩
                exact ⟨d, by simp [D, hd], mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
            exact hLs_cds D hDcard hDconn hDdom
          have hCa_cyc_Cb_ore_splice :
              (∃ Cyc : CycleVec (G.induce (Ca : Set V)) Ca.card, True) →
              (∀ a ∈ Cb, ∀ b ∈ Cb, a ≠ b → ¬ G.Adj a b → Cb.card + 1 ≤ (G.neighborFinset a ∩ Cb).card + (G.neighborFinset b ∩ Cb).card) →
              ((∃ z1 ∈ Cb, ∃ u1 ∈ Cb, z1 ≠ u1 ∧ G.Adj z z1 ∧ G.Adj u u1) ∨ (G.Adj z u ∧ (G.neighborFinset z ∩ Ca).Nonempty)) →
              IsTraceable G := by
            intro ⟨Cyc, _⟩ hCb_ore hcond
            obtain ⟨u0, hu0'⟩ := hUa; have hu0C := (mem_inter.mp hu0').2; have huu0 := (G.mem_neighborFinset u u0).mp (mem_inter.mp hu0').1
            rcases hcond with ⟨z1, hz1C, u1, hu1C, hne, hzz1, huu1⟩ | ⟨hzu, z0, hz0'⟩
            · obtain ⟨Pa, hPa0, hPaC⟩ := hamPath_start_of_hamCycle G Ca (by omega) ((by simp : Fintype.card (Ca : Set V) = Ca.card) ▸ Cyc) u0 hu0C
              obtain ⟨Pb, hPb0, hPbl, hPbC⟩ := hamPath_in_finset_of_ore G Cb (by omega) hCb_ore hz1C hu1C hne
              let Qa := Pb.consHead z (fun i h => hzb (h ▸ hPbC i)) (hPb0 ▸ hzz1)
              let Qb := Pa.consHead u (fun i h => hua (h ▸ hPaC i)) (hPa0 ▸ huu0)
              have hQal : Qa.f (Fin.last _) = u1 := by
                dsimp only [Qa, PathVec.consHead]; have hnz : ¬ ((Fin.last (Cb.card - 1 + 1)).1 = 0) := by simp
                simp only [hnz, ↓reduceDIte]; convert hPbl using 2; exact Fin.ext (by simp)
              have hQb0 : Qb.f 0 = u := by simp [Qb, PathVec.consHead]
              have hQdisj : ∀ i j, Qa.f i ≠ Qb.f j := fun i j => by
                by_cases h1 : i.1 = 0 <;> by_cases h2 : j.1 = 0 <;>
                  simp only [Qa, Qb, PathVec.consHead, h1, h2, ↓reduceDIte]
                · exact huz.symm
                · exact fun h => hza (h ▸ hPaC _)
                · exact fun h => hub (h ▸ hPbC _)
                · exact fun h => (Finset.disjoint_left.mp hdj) (hPaC _) (h ▸ hPbC _)
              exact isTraceable_of_pathVec_card G (Qa.appendEdge Qb hQdisj (by rw [hQal, hQb0]; exact huu1.symm)) (by omega)
            · have hz0C := (mem_inter.mp hz0').2; have hzz0 := (G.mem_neighborFinset z z0).mp (mem_inter.mp hz0').1
              obtain ⟨Pa, hPal, hPaC⟩ := hamPath_end_of_hamCycle G Ca (by omega) ((by simp : Fintype.card (Ca : Set V) = Ca.card) ▸ Cyc) z0 hz0C
              obtain ⟨u1, hu1'⟩ := hUb; have hu1C := (mem_inter.mp hu1').2; have huu1 := (G.mem_neighborFinset u u1).mp (mem_inter.mp hu1').1
              obtain ⟨b1, hb1⟩ := card_pos.mp (by rw [card_erase_of_mem hu1C]; omega : 0 < (Cb.erase u1).card)
              obtain ⟨Pb, hPb0, _, hPbC⟩ := hamPath_in_finset_of_ore G Cb (by omega) hCb_ore hu1C (mem_erase.mp hb1).2 (mem_erase.mp hb1).1.symm
              let Qa := Pa.snocTail z (fun i h => hza (h ▸ hPaC i)) (hPal ▸ hzz0.symm)
              let Qb := Pb.consHead u (fun i h => hub (h ▸ hPbC i)) (hPb0 ▸ huu1)
              have hQal : Qa.f (Fin.last _) = z := by simp [Qa, PathVec.snocTail]
              have hQb0 : Qb.f 0 = u := by simp [Qb, PathVec.consHead]
              have hQdisj : ∀ i j, Qa.f i ≠ Qb.f j := fun i j => by
                dsimp only [Qa, Qb, PathVec.snocTail, PathVec.consHead]
                split_ifs with h1 h2 h2
                · exact fun h => hua (h ▸ hPaC _)
                · exact fun h => (Finset.disjoint_left.mp hdj) (hPaC _) (h ▸ hPbC _)
                · exact huz.symm
                · exact fun h => hzb (h ▸ hPbC _)
              exact isTraceable_of_pathVec_card G (Qa.appendEdge Qb hQdisj (by rw [hQal, hQb0]; exact hzu)) (by omega)
          by_cases hCa8 : Ca.card = 8
          · have hx_eq4 : (G.neighborFinset x ∩ Ca).card = 4 := by omega
            have hy_eq4 : (G.neighborFinset y ∩ Ca).card = 4 := by omega
            have hx_zu := hside_deg Ca Cb hza hua hp hnab x hxC
            have hy_zu := hside_deg Ca Cb hza hua hp hnab y hyC
            have hxz : G.Adj z x := by by_contra h; have h1 : x ∉ G.neighborFinset z ∩ Ca := fun h' => h ((G.mem_neighborFinset z x).mp (mem_inter.mp h').1); simp only [h1, ↓reduceIte] at hx_zu; split_ifs at hx_zu <;> omega
            have hxu : G.Adj u x := by by_contra h; have h1 : x ∉ G.neighborFinset u ∩ Ca := fun h' => h ((G.mem_neighborFinset u x).mp (mem_inter.mp h').1); simp only [h1, ↓reduceIte] at hx_zu; split_ifs at hx_zu <;> omega
            have hyz : G.Adj z y := by by_contra h; have h1 : y ∉ G.neighborFinset z ∩ Ca := fun h' => h ((G.mem_neighborFinset z y).mp (mem_inter.mp h').1); simp only [h1, ↓reduceIte] at hy_zu; split_ifs at hy_zu <;> omega
            have hyu : G.Adj u y := by by_contra h; have h1 : y ∉ G.neighborFinset u ∩ Ca := fun h' => h ((G.mem_neighborFinset u y).mp (mem_inter.mp h').1); simp only [h1, ↓reduceIte] at hy_zu; split_ifs at hy_zu <;> omega
            have hZa_ge2 : 2 ≤ (G.neighborFinset z ∩ Ca).card := one_lt_card.mpr ⟨x, mem_inter.mpr ⟨(G.mem_neighborFinset z x).mpr hxz, hxC⟩,
              y, mem_inter.mpr ⟨(G.mem_neighborFinset z y).mpr hyz, hyC⟩, hxy⟩
            have hZb_le3 : (G.neighborFinset z ∩ Cb).card ≤ 3 := by have := hZ_sum Ca Cb hdj; omega
            have hCb_deg4_le3 : (Cb.filter (fun v => (G.neighborFinset v ∩ Cb).card = 4)).card ≤ 3 := by
              have hsub : Cb.filter (fun v => (G.neighborFinset v ∩ Cb).card = 4) ⊆ G.neighborFinset z ∩ Cb := fun v hv => by
                have hvC := (mem_filter.mp hv).1; have hv4 := (mem_filter.mp hv).2
                have h1 := hside_deg Cb Ca hzb hub (fun w hwz hwu => (hp w hwz hwu).symm) (fun a ha b hb h => hnab b hb a ha h.symm) v hvC
                by_contra hnv; simp only [hv4, hnv, ↓reduceIte] at h1; split_ifs at h1 <;> omega
              exact (card_le_card hsub).trans hZb_le3
            have hCb_ge7 : 7 ≤ Cb.card := by omega
            have hCa_conn8 : (G.induce (Ca : Set V)).Connected :=
              h_conn_le9 Ca (card_pos.mp (by omega : 0 < Ca.card)) (by omega) hCa_min
            obtain ⟨Da, hDaC, hxDa, hDac, hDaconn, hDadom⟩ := conn_dom_deg4_le8 G Ca x hxC (by omega) hCa_min
            have hDac' : Da.card ≤ 3 := by split_ifs at hDac <;> omega
            have hDa_z : (Da ∩ (G.neighborFinset z ∩ Ca)).Nonempty := ⟨x, mem_inter.mpr ⟨hxDa, mem_inter.mpr ⟨(G.mem_neighborFinset z x).mpr hxz, hxC⟩⟩⟩
            have hDa_u : (Da ∩ (G.neighborFinset u ∩ Ca)).Nonempty := ⟨x, mem_inter.mpr ⟨hxDa, mem_inter.mpr ⟨(G.mem_neighborFinset u x).mpr hxu, hxC⟩⟩⟩
            by_cases hCb_le9 : Cb.card ≤ 9
            · have hPath_b : ∀ ub ∈ Cb, G.Adj u ub → ∃ Pb : PathVec G (Cb.card - 1), Pb.f 0 = ub ∧ ∀ i, Pb.f i ∈ Cb := by
                intro ub hubC _
                by_cases hCb7 : Cb.card = 7
                · obtain ⟨Cyc⟩ := exists_hamCycle_of_ore (G.induce (Cb : Set V)) (by simp; omega)
                    fun a b _ _ => by simp [hdeg_induce]; have := hCb_min a.1 a.2; have := hCb_min b.1 b.2; omega
                  exact hamPath_start_of_hamCycle G Cb (by omega) ((by simp : Fintype.card (Cb : Set V) = Cb.card) ▸ Cyc) ub hubC
                · by_cases hCb8 : Cb.card = 8
                  · obtain ⟨Cyc⟩ := exists_hamCycle_of_ore (G.induce (Cb : Set V)) (by simp [hCb8])
                      fun a b _ _ => by simp [hdeg_induce, hCb8]; have := hCb_min a.1 a.2; have := hCb_min b.1 b.2; omega
                    exact hamPath_start_of_hamCycle G Cb (by omega) ((by simp : Fintype.card (Cb : Set V) = Cb.card) ▸ Cyc) ub hubC
                  · have hCb9 : Cb.card = 9 := by omega
                    have hH4 : ∀ v : (Cb : Set V), 4 ≤ (G.induce (Cb : Set V)).degree v := fun v => by rw [hdeg_induce]; exact hCb_min v.1 v.2
                    have hH_le4 : (Finset.univ.filter (fun v : (Cb : Set V) => (G.induce (Cb : Set V)).degree v = 4)).card ≤ 4 := by
                      have hsub : Finset.univ.filter (fun v : (Cb : Set V) => (G.induce (Cb : Set V)).degree v = 4) ⊆
                          (Cb.filter (fun v => (G.neighborFinset v ∩ Cb).card = 4)).attach.image (fun t => ⟨t.1, (mem_filter.mp t.2).1⟩) := fun v hv => by
                        have hv4 := (mem_filter.mp hv).2; rw [hdeg_induce] at hv4
                        exact mem_image.mpr ⟨⟨v.1, mem_filter.mpr ⟨v.2, hv4⟩⟩, mem_attach _ _, Subtype.ext rfl⟩
                      exact (card_le_card hsub).trans (card_image_le.trans (by rw [card_attach]; omega))
                    obtain ⟨Cyc⟩ := exists_hamCycle_9_of_deg4_le4 (G.induce (Cb : Set V)) (by simp [hCb9] : Fintype.card (Cb : Set V) = 9) hH4 hH_le4
                    exact hamPath_start_of_hamCycle G Cb (by omega) (hCb9 ▸ Cyc) ub hubC
              exact k1_nonOre8_traceable_gen G z u huz hrest Ca Cb hza hzb hua hub hdj hp (by omega) hnab hCa8 (by omega) hCa_min hUb hPath_b x y hxC hyC hxy hxz hxu hyz hyu
            · have hCb10 : Cb.card = 10 := by omega
              have hΔ8 : Δ = 8 := by omega
              by_cases hZb_e : G.neighborFinset z ∩ Cb = ∅
              · have hCb_min5 : ∀ v ∈ Cb, 5 ≤ (G.neighborFinset v ∩ Cb).card := fun v hv => by
                  have h1 := hside_deg Cb Ca hzb hub (fun w hwz hwu => (hp w hwz hwu).symm) (fun a ha b hb h => hnab b hb a ha h.symm) v hv
                  have hnv : v ∉ G.neighborFinset z ∩ Cb := fun h => notMem_empty v (hZb_e ▸ h)
                  simp only [hnv, ↓reduceIte] at h1; split_ifs at h1 <;> omega
                obtain ⟨Cyc⟩ := exists_hamCycle_of_ore (G.induce (Cb : Set V)) (by simp [hCb10])
                  fun a b _ _ => by simp [hdeg_induce, hCb10]; have := hCb_min5 a.1 a.2; have := hCb_min5 b.1 b.2; omega
                exact k1_nonOre8_traceable_gen G z u huz hrest Ca Cb hza hzb hua hub hdj hp (by omega) hnab hCa8 (by omega) hCa_min hUb
                  (fun ub hubC _ => hamPath_start_of_hamCycle G Cb (by omega) ((by simp : Fintype.card (Cb : Set V) = Cb.card) ▸ Cyc) ub hubC) x y hxC hyC hxy hxz hxu hyz hyu
              · have hZb_ne : (G.neighborFinset z ∩ Cb).Nonempty := nonempty_iff_ne_empty.mpr hZb_e
                have hCb_conn : (G.induce (Cb : Set V)).Connected := by
                  by_contra hnc
                  obtain ⟨z1, hz1⟩ := hZb_ne
                  obtain ⟨A1, hA1C, _, hA1_5, hA2_5, hno12⟩ := h_disconn_split Cb z1 (mem_inter.mp hz1).2 hCb_min hnc
                  have hA1_eq5 : A1.card = 5 := by have := card_sdiff_of_subset hA1C; omega
                  have hsub4 : A1 ⊆ Cb.filter (fun v => (G.neighborFinset v ∩ Cb).card = 4) := fun v hv => by
                    have hsub : G.neighborFinset v ∩ Cb ⊆ A1.erase v := fun t ht =>
                      mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset v t).mp (mem_inter.mp ht).1)).symm,
                        by by_contra hnt; exact hno12 v hv t (mem_sdiff.mpr ⟨(mem_inter.mp ht).2, hnt⟩) ((G.mem_neighborFinset v t).mp (mem_inter.mp ht).1)⟩
                    have := card_le_card hsub; rw [card_erase_of_mem hv, hA1_eq5] at this; have := hCb_min v (hA1C hv)
                    exact mem_filter.mpr ⟨hA1C hv, by omega⟩
                  have := (card_le_card hsub4).trans hCb_deg4_le3; omega
                rcases exists_hamCycle_or_cds_10 G Cb (G.neighborFinset z ∩ Cb) (G.neighborFinset u ∩ Cb) hCb10 hCb_conn
                    inter_subset_right inter_subset_right hZb_ne hUb (by omega)
                    (fun v hv => hside_deg Cb Ca hzb hub (fun w hwz hwu => (hp w hwz hwu).symm) (fun a ha b hb h => hnab b hb a ha h.symm) v hv) with hCyc | ⟨Db, hDbC, hDbc, hDbconn, _, hDbu, hDbdom⟩
                · obtain ⟨Cyc⟩ := hCyc
                  exact k1_nonOre8_traceable_gen G z u huz hrest Ca Cb hza hzb hua hub hdj hp (by omega) hnab hCa8 (by omega) hCa_min hUb
                    (fun ub hubC _ => hamPath_start_of_hamCycle G Cb (by omega) (hCb10.symm ▸ Cyc) ub hubC) x y hxC hyC hxy hxz hxu hyz hyu
                · exact absurd (h_cds_join_z_in_a Da Db hDaC hDbC hDa_z hDa_u hDbu (by omega) hDaconn hDbconn hDadom hDbdom) id
          · by_cases hCa9 : Ca.card = 9
            · have hCb_le9 : Cb.card ≤ 9 := by omega
              have hCa_conn := h_conn_le9 Ca (card_pos.mp (by omega : 0 < Ca.card)) (by omega) hCa_min
              have hZa_ne : (G.neighborFinset z ∩ Ca).Nonempty := by
                by_contra h0; rw [not_nonempty_iff_eq_empty] at h0
                have h5 : ∀ v ∈ Ca, 5 ≤ (G.neighborFinset v ∩ Ca).card := fun v hv => by
                  have h1 := hside_deg Ca Cb hza hua hp hnab v hv
                  have hnv : v ∉ G.neighborFinset z ∩ Ca := fun h => notMem_empty v (h0 ▸ h)
                  simp only [hnv, ↓reduceIte] at h1; split_ifs at h1 <;> omega
                have := h5 x hxC; have := h5 y hyC; omega
              obtain ⟨Da, hDaC, hDac, hDaconn, hDaz, hDau, hDadom⟩ := conn_dom_9_of_nz_nu G Ca (G.neighborFinset z ∩ Ca) (G.neighborFinset u ∩ Ca)
                hCa9 inter_subset_right inter_subset_right hZa_ne hUa (fun v hv => hside_deg Ca Cb hza hua hp hnab v hv)
              by_cases hCb6 : Cb.card = 6
              · have hΔ5 : Δ = 5 := by omega
                by_cases hZb_e : G.neighborFinset z ∩ Cb = ∅
                · obtain ⟨u1, hu1'⟩ := hUb; have hu1C := (mem_inter.mp hu1').2
                  have hCb_min5 : ∀ v ∈ Cb, 5 ≤ (G.neighborFinset v ∩ Cb).card := fun v hv => by
                    have h1 := hside_deg Cb Ca hzb hub (fun w hwz hwu => (hp w hwz hwu).symm) (fun a ha b hb h => hnab b hb a ha h.symm) v hv
                    have hnv : v ∉ G.neighborFinset z ∩ Cb := fun h => notMem_empty v (hZb_e ▸ h)
                    simp only [hnv, ↓reduceIte] at h1; split_ifs at h1 <;> omega
                  have hDb_dom : ∀ v ∈ Cb, v ∈ ({u1} : Finset V) ∨ ∃ d ∈ ({u1} : Finset V), G.Adj d v := fun v hv => by
                    by_cases hvu : v = u1; exact Or.inl (by simp [hvu])
                    have hsub : G.neighborFinset u1 ∩ Cb ⊆ Cb.erase u1 := fun t ht =>
                      mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset u1 t).mp (mem_inter.mp ht).1)).symm, (mem_inter.mp ht).2⟩
                    have heq := eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hu1C, hCb6]; exact hCb_min5 u1 hu1C)
                    exact Or.inr ⟨u1, mem_singleton_self u1, (G.mem_neighborFinset u1 v).mp (mem_inter.mp (heq ▸ mem_erase.mpr ⟨hvu, hv⟩)).1⟩
                  exact absurd (h_cds_join_z_in_a Da {u1} hDaC (singleton_subset_iff.mpr hu1C) hDaz hDau
                    ⟨u1, mem_inter.mpr ⟨mem_singleton_self u1, hu1'⟩⟩ (by rw [card_singleton]; omega) hDaconn (isConnectedSet_singleton G u1) hDadom hDb_dom) id
                · have hZb_ne : (G.neighborFinset z ∩ Cb).Nonempty := nonempty_iff_ne_empty.mpr hZb_e
                  have hZa_le4 : (G.neighborFinset z ∩ Ca).card ≤ 4 := by have := hZ_sum Ca Cb hdj; have := card_pos.mpr hZb_ne; omega
                  have hH4 : ∀ v : (Ca : Set V), 4 ≤ (G.induce (Ca : Set V)).degree v := fun v => by rw [hdeg_induce]; exact hCa_min v.1 v.2
                  have hH_le4 : (Finset.univ.filter (fun v : (Ca : Set V) => (G.induce (Ca : Set V)).degree v = 4)).card ≤ 4 := by
                    have hsub : Finset.univ.filter (fun v : (Ca : Set V) => (G.induce (Ca : Set V)).degree v = 4) ⊆
                        (G.neighborFinset z ∩ Ca).attach.image (fun t => ⟨t.1, (mem_inter.mp t.2).2⟩) := fun v hv => by
                      have hv4 := (mem_filter.mp hv).2; rw [hdeg_induce] at hv4
                      have hvZ : v.1 ∈ G.neighborFinset z ∩ Ca := by
                        by_contra hnv; have h1 := hside_deg Ca Cb hza hua hp hnab v.1 v.2; simp only [hnv, ↓reduceIte] at h1; split_ifs at h1 <;> omega
                      exact mem_image.mpr ⟨⟨v.1, hvZ⟩, mem_attach _ _, Subtype.ext rfl⟩
                    exact (card_le_card hsub).trans (card_image_le.trans (by rw [card_attach]; exact hZa_le4))
                  obtain ⟨Cyc⟩ := exists_hamCycle_9_of_deg4_le4 (G.induce (Ca : Set V)) (by simp [hCa9] : Fintype.card (Ca : Set V) = 9) hH4 hH_le4
                  obtain ⟨z1, hz1⟩ := hZb_ne; have hz1C := (mem_inter.mp hz1).2; have hzz1 := (G.mem_neighborFinset z z1).mp (mem_inter.mp hz1).1
                  by_cases hdiff : ∃ z' ∈ Cb, ∃ u' ∈ Cb, z' ≠ u' ∧ G.Adj z z' ∧ G.Adj u u'
                  · exact hCa_cyc_Cb_ore_splice ⟨hCa9 ▸ Cyc, trivial⟩
                      (fun a ha b hb _ _ => by have := hCb_min a ha; have := hCb_min b hb; omega) (Or.inl hdiff)
                  · push Not at hdiff
                    obtain ⟨u1, hu1'⟩ := hUb; have hu1C := (mem_inter.mp hu1').2; have huu1 := (G.mem_neighborFinset u u1).mp (mem_inter.mp hu1').1
                    have hz1_eq_u1 : z1 = u1 := by by_contra hne; exact hdiff z1 hz1C u1 hu1C hne hzz1 huu1
                    obtain ⟨w, hw⟩ := card_pos.mp (by rw [card_erase_of_mem hu1C, hCb6]; omega : 0 < (Cb.erase u1).card)
                    have hwC := (mem_erase.mp hw).2; have hwne : w ≠ u1 := (mem_erase.mp hw).1
                    have hwu : ¬ G.Adj u w := fun hadj => hdiff z1 hz1C w hwC (hz1_eq_u1.symm ▸ hwne.symm) hzz1 hadj
                    have hwz : G.Adj z w := by
                      have h1 := hside_deg Cb Ca hzb hub (fun t htz htu => (hp t htz htu).symm) (fun a ha b hb h => hnab b hb a ha h.symm) w hwC
                      have hnu' : w ∉ G.neighborFinset u ∩ Cb := fun h => hwu ((G.mem_neighborFinset u w).mp (mem_inter.mp h).1)
                      have hsub : G.neighborFinset w ∩ Cb ⊆ Cb.erase w := fun t ht =>
                        mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset w t).mp (mem_inter.mp ht).1)).symm, (mem_inter.mp ht).2⟩
                      have hle5 := (card_le_card hsub).trans (by rw [card_erase_of_mem hwC, hCb6])
                      simp only [hnu', ↓reduceIte] at h1
                      by_contra hnz; have hnz' : w ∉ G.neighborFinset z ∩ Cb := fun h => hnz ((G.mem_neighborFinset z w).mp (mem_inter.mp h).1)
                      simp only [hnz', ↓reduceIte] at h1; omega
                    exact absurd (hdiff w hwC u1 hu1C hwne hwz huu1) id
              · obtain ⟨u1, hu1'⟩ := hUb
                obtain ⟨Db, hDbC, _, hDbc, hDbconn, hDbdom⟩ := hDb_u_only u1 (mem_inter.mp hu1').2 (by omega)
                exact absurd (h_cds_join_z_in_a Da Db hDaC hDbC hDaz hDau
                  ⟨u1, mem_inter.mpr ⟨‹_›, hu1'⟩⟩ (by split_ifs at hDbc <;> omega) hDaconn hDbconn hDadom hDbdom) id
            · by_cases hCa10 : Ca.card = 10
              · have hCb_le8 : Cb.card ≤ 8 := by omega
                have hCa_conn : (G.induce (Ca : Set V)).Connected := by
                  by_contra hnc
                  obtain ⟨x0, hx0⟩ := hUa
                  obtain ⟨A1, hA1C, _, hA1_5, hA2_5, hno12⟩ := h_disconn_split Ca x0 (mem_inter.mp hx0).2 hCa_min hnc
                  have hsd : A1.card + (Ca \ A1).card = 10 := by have := card_sdiff_of_subset hA1C; omega
                  have hA1_eq5 : A1.card = 5 := by omega
                  have hA2_eq5 : (Ca \ A1).card = 5 := by omega
                  have hsubZ : Ca ⊆ G.neighborFinset z ∩ Ca := fun v hv => by
                    have hv4 : (G.neighborFinset v ∩ Ca).card = 4 := by
                      by_cases hvA1 : v ∈ A1
                      · have hsub : G.neighborFinset v ∩ Ca ⊆ A1.erase v := fun t ht =>
                          mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset v t).mp (mem_inter.mp ht).1)).symm,
                            by by_contra hnt; exact hno12 v hvA1 t (mem_sdiff.mpr ⟨(mem_inter.mp ht).2, hnt⟩) ((G.mem_neighborFinset v t).mp (mem_inter.mp ht).1)⟩
                        have := card_le_card hsub; rw [card_erase_of_mem hvA1, hA1_eq5] at this; have := hCa_min v hv; omega
                      · have hvA2 : v ∈ Ca \ A1 := mem_sdiff.mpr ⟨hv, hvA1⟩
                        have hsub : G.neighborFinset v ∩ Ca ⊆ (Ca \ A1).erase v := fun t ht =>
                          mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset v t).mp (mem_inter.mp ht).1)).symm,
                            mem_sdiff.mpr ⟨(mem_inter.mp ht).2, fun ht1 => hno12 t ht1 v hvA2 ((G.mem_neighborFinset v t).mp (mem_inter.mp ht).1).symm⟩⟩
                        have := card_le_card hsub; rw [card_erase_of_mem hvA2, hA2_eq5] at this; have := hCa_min v hv; omega
                    have h1 := hside_deg Ca Cb hza hua hp hnab v hv
                    by_contra hnv; simp only [hv4, hnv, ↓reduceIte] at h1; split_ifs at h1 <;> omega
                  have := (card_le_card hsubZ).trans hZa_le5; omega
                have hCa10_from_cyc : CycleVec (G.induce (Ca : Set V)) 10 → IsTraceable G := fun Cyc => by
                  by_cases hCb8_fail : ∃ a ∈ Cb, ∃ b ∈ Cb, a ≠ b ∧ ¬ G.Adj a b ∧
                      (G.neighborFinset a ∩ Cb).card + (G.neighborFinset b ∩ Cb).card ≤ Cb.card
                  · obtain ⟨a, haC, b, hbC, hab, hnab', hsum'⟩ := hCb8_fail
                    have hCb8 : Cb.card = 8 := by have := hCb_min a haC; have := hCb_min b hbC; omega
                    have ha_zu := hside_deg Cb Ca hzb hub (fun w hwz hwu => (hp w hwz hwu).symm) (fun s hs t ht h => hnab t ht s hs h.symm) a haC
                    have hb_zu := hside_deg Cb Ca hzb hub (fun w hwz hwu => (hp w hwz hwu).symm) (fun s hs t ht h => hnab t ht s hs h.symm) b hbC
                    have ha4 : (G.neighborFinset a ∩ Cb).card = 4 := by have := hCb_min a haC; have := hCb_min b hbC; omega
                    have hb4 : (G.neighborFinset b ∩ Cb).card = 4 := by have := hCb_min a haC; have := hCb_min b hbC; omega
                    have haz : G.Adj z a := by by_contra h; have h1 : a ∉ G.neighborFinset z ∩ Cb := fun h' => h ((G.mem_neighborFinset z a).mp (mem_inter.mp h').1); simp only [h1, ↓reduceIte] at ha_zu; split_ifs at ha_zu <;> omega
                    have hau : G.Adj u a := by by_contra h; have h1 : a ∉ G.neighborFinset u ∩ Cb := fun h' => h ((G.mem_neighborFinset u a).mp (mem_inter.mp h').1); simp only [h1, ↓reduceIte] at ha_zu; split_ifs at ha_zu <;> omega
                    have hbz : G.Adj z b := by by_contra h; have h1 : b ∉ G.neighborFinset z ∩ Cb := fun h' => h ((G.mem_neighborFinset z b).mp (mem_inter.mp h').1); simp only [h1, ↓reduceIte] at hb_zu; split_ifs at hb_zu <;> omega
                    have hbu : G.Adj u b := by by_contra h; have h1 : b ∉ G.neighborFinset u ∩ Cb := fun h' => h ((G.mem_neighborFinset u b).mp (mem_inter.mp h').1); simp only [h1, ↓reduceIte] at hb_zu; split_ifs at hb_zu <;> omega
                    exact k1_nonOre8_traceable_gen G z u huz hrest Cb Ca hzb hza hub hua hdj.symm
                      (fun v hvz hvu => (hp v hvz hvu).symm) (by omega) (fun s hs t ht h => hnab t ht s hs h.symm) hCb8 (by omega) hCb_min hUa
                      (fun ua huaC _ => hamPath_start_of_hamCycle G Ca (by omega) (hCa10 ▸ Cyc) ua huaC) a b haC hbC hab haz hau hbz hbu
                  · push Not at hCb8_fail
                    by_cases hdiff : ∃ z1 ∈ Cb, ∃ u1 ∈ Cb, z1 ≠ u1 ∧ G.Adj z z1 ∧ G.Adj u u1
                    · exact hCa_cyc_Cb_ore_splice ⟨hCa10 ▸ Cyc, trivial⟩ hCb8_fail (Or.inl hdiff)
                    · by_cases hzu_za : G.Adj z u ∧ (G.neighborFinset z ∩ Ca).Nonempty
                      · exact hCa_cyc_Cb_ore_splice ⟨hCa10 ▸ Cyc, trivial⟩ hCb8_fail (Or.inr hzu_za)
                      · exfalso; push Not at hdiff
                        by_cases hZa_e : G.neighborFinset z ∩ Ca = ∅
                        · have hCa_min5 : ∀ v ∈ Ca, 5 ≤ (G.neighborFinset v ∩ Ca).card := fun v hv => by
                            have h1 := hside_deg Ca Cb hza hua hp hnab v hv
                            have hnv : v ∉ G.neighborFinset z ∩ Ca := fun h => notMem_empty v (hZa_e ▸ h)
                            simp only [hnv, ↓reduceIte] at h1; split_ifs at h1 <;> omega
                          obtain ⟨u0, hu0'⟩ := hUa; have hu0C := (mem_inter.mp hu0').2
                          obtain ⟨Da, hDaC, hu0Da, hDac, hDaconn, hDadom⟩ :=
                            conn_dom_deg5_10_12 G Ca hCa_conn u0 hu0C (by omega) (by omega) (fun v hv => by have := hCa_min5 v hv; omega) (hCa_min5 u0 hu0C)
                          by_cases hZb_e : G.neighborFinset z ∩ Cb = ∅
                          · have hzu : G.Adj z u := by
                              obtain ⟨p⟩ := hConn z u
                              cases p with
                              | nil => exact absurd rfl huz.symm
                              | cons hzw _ =>
                                rename_i w _
                                by_cases hwz : w = z; exact absurd (hwz ▸ hzw) G.irrefl
                                by_cases hwu : w = u; exact hwu ▸ hzw
                                rcases hp w hwz hwu with hwa | hwb
                                · exact absurd (mem_inter.mpr ⟨(G.mem_neighborFinset z w).mpr hzw, hwa⟩) (hZa_e ▸ notMem_empty w)
                                · exact absurd (mem_inter.mpr ⟨(G.mem_neighborFinset z w).mpr hzw, hwb⟩) (hZb_e ▸ notMem_empty w)
                            have hCb_min5 : ∀ v ∈ Cb, 5 ≤ (G.neighborFinset v ∩ Cb).card := fun v hv => by
                              have h1 := hside_deg Cb Ca hzb hub (fun w hwz hwu => (hp w hwz hwu).symm) (fun a ha b hb h => hnab b hb a ha h.symm) v hv
                              have hnv : v ∉ G.neighborFinset z ∩ Cb := fun h => notMem_empty v (hZb_e ▸ h)
                              simp only [hnv, ↓reduceIte] at h1; split_ifs at h1 <;> omega
                            obtain ⟨u1, hu1'⟩ := hUb; have hu1C := (mem_inter.mp hu1').2
                            obtain ⟨Db, hDbC, hu1Db, hDbc, hDbconn, hDbdom⟩ := h_single_side_cds_5 Cb u1 hu1C hCb6 (by omega) hCb_min5
                            have hDbc' : Db.card ≤ 2 := by split_ifs at hDbc <;> omega
                            let D := insert u (Da ∪ Db)
                            have hDc : D.card ≤ Δ := by have := card_insert_le u (Da ∪ Db); have := card_union_le Da Db; dsimp [D]; omega
                            have huu0 := (G.mem_neighborFinset u u0).mp (mem_inter.mp hu0').1
                            have huu1 := (G.mem_neighborFinset u u1).mp (mem_inter.mp hu1').1
                            have hDconn : IsConnectedSet G D := by
                              refine ⟨⟨u, by simp [D]⟩, ?_⟩
                              have hr : ∀ t ∈ D, ReachIn G D t u := fun t ht => by
                                rcases mem_insert.mp ht with rfl | h1; exact rIn_refl G D (by simp [D])
                                rcases mem_union.mp h1 with hDa | hDb
                                · obtain ⟨p, hp⟩ := hDaconn.2 t hDa u0 hu0Da
                                  exact rIn_trans G D ⟨p, fun s hs => mem_insert_of_mem (mem_union_left _ (hp s hs))⟩
                                    ⟨Walk.cons huu0.symm Walk.nil, fun s hs => by simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false] at hs; rcases hs with rfl | rfl <;> (simp only [D, mem_insert, mem_union]; tauto)⟩
                                · obtain ⟨p, hp⟩ := hDbconn.2 t hDb u1 hu1Db
                                  exact rIn_trans G D ⟨p, fun s hs => mem_insert_of_mem (mem_union_right _ (hp s hs))⟩
                                    ⟨Walk.cons huu1.symm Walk.nil, fun s hs => by simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false] at hs; rcases hs with rfl | rfl <;> (simp only [D, mem_insert, mem_union]; tauto)⟩
                              intro a ha b hb; exact rIn_trans G D (hr a ha) (rIn_symm G D (hr b hb))
                            have hDdom : IsDomSet G D := fun v => by
                              by_cases hvz : v = z; exact ⟨u, by simp [D], by rw [hvz]; exact mem_insert_of_mem ((G.mem_neighborFinset z u).mpr hzu)⟩
                              by_cases hvu : v = u; exact ⟨u, by simp [D], by rw [hvu]; exact mem_insert_self _ _⟩
                              rcases hp v hvz hvu with hva | hvb
                              · rcases hDadom v hva with h1 | ⟨d, hd, hdv⟩; exact ⟨v, by simp [D, h1], mem_insert_self _ _⟩
                                exact ⟨d, by simp [D, hd], mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
                              · rcases hDbdom v hvb with h1 | ⟨d, hd, hdv⟩; exact ⟨v, by simp [D, h1], mem_insert_self _ _⟩
                                exact ⟨d, by simp [D, hd], mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
                            exact hLs_cds D hDc hDconn hDdom
                          · obtain ⟨z1, hz1'⟩ := nonempty_iff_ne_empty.mpr hZb_e
                            have hz1C := (mem_inter.mp hz1').2; have hzz1 := (G.mem_neighborFinset z z1).mp (mem_inter.mp hz1').1
                            obtain ⟨u1, hu1'⟩ := hUb; have hu1C := (mem_inter.mp hu1').2; have huu1 := (G.mem_neighborFinset u u1).mp (mem_inter.mp hu1').1
                            have hz1_eq_u1 : z1 = u1 := by by_contra hne; exact hdiff z1 hz1C u1 hu1C hne hzz1 huu1
                            subst hz1_eq_u1
                            obtain ⟨Db, hDbC, hz1Db, hDbc, hDbconn, hDbdom⟩ := hDb_u_only z1 hz1C (by omega)
                            have hDelta_eq : Δ = Cb.card := by omega
                            exact h_cds_join_z_in_b Da Db hDaC hDbC
                              ⟨u0, mem_inter.mpr ⟨hu0Da, hu0'⟩⟩ ⟨z1, mem_inter.mpr ⟨hz1Db, hz1'⟩⟩ ⟨z1, mem_inter.mpr ⟨hz1Db, hu1'⟩⟩
                              (by split_ifs at hDbc <;> omega) hDaconn hDbconn hDadom hDbdom
                        · have hZa_ne : (G.neighborFinset z ∩ Ca).Nonempty := nonempty_iff_ne_empty.mpr hZa_e
                          have hnzu : ¬ G.Adj z u := fun h => hzu_za ⟨h, hZa_ne⟩
                          obtain ⟨Da, hDaC, hDac, hDaconn, hDaz, hDau, hDadom⟩ := conn_dom_10_le4_of_nz_nu G Ca
                            (G.neighborFinset z ∩ Ca) (G.neighborFinset u ∩ Ca) hCa10 hCa_conn
                            inter_subset_right inter_subset_right hZa_ne hUa (fun v hv => hside_deg Ca Cb hza hua hp hnab v hv)
                          by_cases hZb_e : G.neighborFinset z ∩ Cb = ∅
                          · have hCb_min5 : ∀ v ∈ Cb, 5 ≤ (G.neighborFinset v ∩ Cb).card := fun v hv => by
                              have h1 := hside_deg Cb Ca hzb hub (fun w hwz hwu => (hp w hwz hwu).symm) (fun a ha b hb h => hnab b hb a ha h.symm) v hv
                              have hnv : v ∉ G.neighborFinset z ∩ Cb := fun h => notMem_empty v (hZb_e ▸ h)
                              simp only [hnv, ↓reduceIte] at h1; split_ifs at h1 <;> omega
                            obtain ⟨u1, hu1'⟩ := hUb; have hu1C := (mem_inter.mp hu1').2
                            obtain ⟨Db, hDbC, hu1Db, hDbc, hDbconn, hDbdom⟩ := h_single_side_cds_5 Cb u1 hu1C hCb6 (by omega) hCb_min5
                            have hDbc' : Db.card ≤ Cb.card - 5 := by
                              by_cases hCb7 : Cb.card ≤ 7; · simp [hCb7] at hDbc; omega
                              · have hCb8 : Cb.card = 8 := by omega
                                simp [show ¬ (Cb.card ≤ 7) by omega, hCb8] at hDbc; omega
                            exact h_cds_join_z_in_a Da Db hDaC hDbC hDaz hDau
                              ⟨u1, mem_inter.mpr ⟨hu1Db, hu1'⟩⟩ (by omega) hDaconn hDbconn hDadom hDbdom
                          · obtain ⟨z1, hz1'⟩ := nonempty_iff_ne_empty.mpr hZb_e
                            have hz1C := (mem_inter.mp hz1').2; have hzz1 := (G.mem_neighborFinset z z1).mp (mem_inter.mp hz1').1
                            obtain ⟨u1, hu1'⟩ := hUb; have hu1C := (mem_inter.mp hu1').2; have huu1 := (G.mem_neighborFinset u u1).mp (mem_inter.mp hu1').1
                            have hz1_eq_u1 : z1 = u1 := by by_contra hne; exact hdiff z1 hz1C u1 hu1C hne hzz1 huu1
                            subst hz1_eq_u1
                            by_cases hCb6 : Cb.card = 6
                            · obtain ⟨w, hw⟩ := card_pos.mp (by rw [card_erase_of_mem hz1C, hCb6]; omega : 0 < (Cb.erase z1).card)
                              have hwC := (mem_erase.mp hw).2; have hwne : w ≠ z1 := (mem_erase.mp hw).1
                              have hwz : ¬ G.Adj z w := fun h => hdiff w hwC z1 hz1C hwne h huu1
                              have hwu : ¬ G.Adj u w := fun h => hdiff z1 hz1C w hwC hwne.symm hzz1 h
                              have h1 := hside_deg Cb Ca hzb hub (fun t htz htu => (hp t htz htu).symm) (fun a ha b hb h => hnab b hb a ha h.symm) w hwC
                              have hnz' : w ∉ G.neighborFinset z ∩ Cb := fun h => hwz ((G.mem_neighborFinset z w).mp (mem_inter.mp h).1)
                              have hnu' : w ∉ G.neighborFinset u ∩ Cb := fun h => hwu ((G.mem_neighborFinset u w).mp (mem_inter.mp h).1)
                              simp only [hnz', hnu', ↓reduceIte] at h1
                              have hsub : G.neighborFinset w ∩ Cb ⊆ Cb.erase w := fun t ht =>
                                mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset w t).mp (mem_inter.mp ht).1)).symm, (mem_inter.mp ht).2⟩
                              have := (card_le_card hsub).trans (by rw [card_erase_of_mem hwC, hCb6]); omega
                            · obtain ⟨Db, hDbC, hz1Db, hDbc, hDbconn, hDbdom⟩ := hDb_u_only z1 hz1C (by omega)
                              have hDelta_eq : Δ = Cb.card := by omega
                              exact h_cds_join_z_in_a Da Db hDaC hDbC hDaz hDau
                                ⟨z1, mem_inter.mpr ⟨hz1Db, hu1'⟩⟩ (by split_ifs at hDbc <;> omega) hDaconn hDbconn hDadom hDbdom
                by_cases hZa_e : G.neighborFinset z ∩ Ca = ∅
                · have hCa_min5 : ∀ v ∈ Ca, 5 ≤ (G.neighborFinset v ∩ Ca).card := fun v hv => by
                    have h1 := hside_deg Ca Cb hza hua hp hnab v hv
                    have hnv : v ∉ G.neighborFinset z ∩ Ca := fun h => notMem_empty v (hZa_e ▸ h)
                    simp only [hnv, ↓reduceIte] at h1; split_ifs at h1 <;> omega
                  obtain ⟨Cyc⟩ := exists_hamCycle_of_ore (G.induce (Ca : Set V)) (by simp [hCa10])
                    fun a b _ _ => by simp [hdeg_induce, hCa10]; have := hCa_min5 a.1 a.2; have := hCa_min5 b.1 b.2; omega
                  exact hCa10_from_cyc ((by simp [hCa10] : Fintype.card (Ca : Set V) = 10) ▸ Cyc)
                · have hZa_ne : (G.neighborFinset z ∩ Ca).Nonempty := nonempty_iff_ne_empty.mpr hZa_e
                  rcases exists_hamCycle_or_cds_10 G Ca (G.neighborFinset z ∩ Ca) (G.neighborFinset u ∩ Ca) hCa10 hCa_conn
                      inter_subset_right inter_subset_right hZa_ne hUa hZa_le5
                      (fun v hv => hside_deg Ca Cb hza hua hp hnab v hv) with hCyc | ⟨Da, hDaC, hDac, hDaconn, hDaz, hDau, hDadom⟩
                  · obtain ⟨Cyc⟩ := hCyc; exact hCa10_from_cyc Cyc
                  · obtain ⟨u1, hu1'⟩ := hUb
                    obtain ⟨Db, hDbC, hu1Db, hDbc, hDbconn, hDbdom⟩ := hDb_u_only u1 (mem_inter.mp hu1').2 (by omega)
                    have hDelta_eq : Δ = Cb.card := by omega
                    exact absurd (h_cds_join_z_in_a Da Db hDaC hDbC hDaz hDau
                      ⟨u1, mem_inter.mpr ⟨hu1Db, hu1'⟩⟩ (by split_ifs at hDbc <;> omega) hDaconn hDbconn hDadom hDbdom) id
              · exfalso
                have hCa_ge11 : 11 ≤ Ca.card := by omega
                have hCb_le7 : Cb.card ≤ 7 := by omega
                by_cases hCa_conn : (G.induce (Ca : Set V)).Connected
                · by_cases hZa_e : G.neighborFinset z ∩ Ca = ∅
                  · have hCa_min5 : ∀ v ∈ Ca, 5 ≤ (G.neighborFinset v ∩ Ca).card := fun v hv => by
                      have h1 := hside_deg Ca Cb hza hua hp hnab v hv
                      have hnv : v ∉ G.neighborFinset z ∩ Ca := fun h => notMem_empty v (hZa_e ▸ h)
                      simp only [hnv, ↓reduceIte] at h1; split_ifs at h1 <;> omega
                    obtain ⟨u0, hu0'⟩ := hUa; have hu0C := (mem_inter.mp hu0').2
                    obtain ⟨Da, hDaC, hu0Da, hDac, hDaconn, hDadom⟩ :=
                      conn_dom_deg5_10_12 G Ca hCa_conn u0 hu0C (by omega) hCa_le12 (fun v hv => by have := hCa_min5 v hv; omega) (hCa_min5 u0 hu0C)
                    by_cases hZb_e : G.neighborFinset z ∩ Cb = ∅
                    · have hzu : G.Adj z u := by
                        obtain ⟨p⟩ := hConn z u
                        cases p with
                        | nil => exact absurd rfl huz.symm
                        | cons hzw _ =>
                          rename_i w _
                          by_cases hwz : w = z; exact absurd (hwz ▸ hzw) G.irrefl
                          by_cases hwu : w = u; exact hwu ▸ hzw
                          rcases hp w hwz hwu with hwa | hwb
                          · exact absurd (mem_inter.mpr ⟨(G.mem_neighborFinset z w).mpr hzw, hwa⟩) (hZa_e ▸ notMem_empty w)
                          · exact absurd (mem_inter.mpr ⟨(G.mem_neighborFinset z w).mpr hzw, hwb⟩) (hZb_e ▸ notMem_empty w)
                      have hCb_min5 : ∀ v ∈ Cb, 5 ≤ (G.neighborFinset v ∩ Cb).card := fun v hv => by
                        have h1 := hside_deg Cb Ca hzb hub (fun w hwz hwu => (hp w hwz hwu).symm) (fun a ha b hb h => hnab b hb a ha h.symm) v hv
                        have hnv : v ∉ G.neighborFinset z ∩ Cb := fun h => notMem_empty v (hZb_e ▸ h)
                        simp only [hnv, ↓reduceIte] at h1; split_ifs at h1 <;> omega
                      obtain ⟨u1, hu1'⟩ := hUb; have hu1C := (mem_inter.mp hu1').2
                      obtain ⟨Db, hDbC, hu1Db, hDbc, hDbconn, hDbdom⟩ := h_single_side_cds_5 Cb u1 hu1C hCb6 (by omega) hCb_min5
                      have hDbc' : Db.card ≤ Cb.card - 5 := by simp [hCb_le7] at hDbc; omega
                      let D := insert u (Da ∪ Db)
                      have hDc : D.card ≤ Δ := by have := card_insert_le u (Da ∪ Db); have := card_union_le Da Db; dsimp [D]; omega
                      have huu0 := (G.mem_neighborFinset u u0).mp (mem_inter.mp hu0').1
                      have huu1 := (G.mem_neighborFinset u u1).mp (mem_inter.mp hu1').1
                      have hDconn : IsConnectedSet G D := by
                        refine ⟨⟨u, by simp [D]⟩, ?_⟩
                        have hr : ∀ t ∈ D, ReachIn G D t u := fun t ht => by
                          rcases mem_insert.mp ht with rfl | h1; exact rIn_refl G D (by simp [D])
                          rcases mem_union.mp h1 with hDa | hDb
                          · obtain ⟨p, hp⟩ := hDaconn.2 t hDa u0 hu0Da
                            exact rIn_trans G D ⟨p, fun s hs => mem_insert_of_mem (mem_union_left _ (hp s hs))⟩
                              ⟨Walk.cons huu0.symm Walk.nil, fun s hs => by simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false] at hs; rcases hs with rfl | rfl <;> (simp only [D, mem_insert, mem_union]; tauto)⟩
                          · obtain ⟨p, hp⟩ := hDbconn.2 t hDb u1 hu1Db
                            exact rIn_trans G D ⟨p, fun s hs => mem_insert_of_mem (mem_union_right _ (hp s hs))⟩
                              ⟨Walk.cons huu1.symm Walk.nil, fun s hs => by simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false] at hs; rcases hs with rfl | rfl <;> (simp only [D, mem_insert, mem_union]; tauto)⟩
                        intro a ha b hb; exact rIn_trans G D (hr a ha) (rIn_symm G D (hr b hb))
                      have hDdom : IsDomSet G D := fun v => by
                        by_cases hvz : v = z; exact ⟨u, by simp [D], by rw [hvz]; exact mem_insert_of_mem ((G.mem_neighborFinset z u).mpr hzu)⟩
                        by_cases hvu : v = u; exact ⟨u, by simp [D], by rw [hvu]; exact mem_insert_self _ _⟩
                        rcases hp v hvz hvu with hva | hvb
                        · rcases hDadom v hva with h1 | ⟨d, hd, hdv⟩; exact ⟨v, by simp [D, h1], mem_insert_self _ _⟩
                          exact ⟨d, by simp [D, hd], mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
                        · rcases hDbdom v hvb with h1 | ⟨d, hd, hdv⟩; exact ⟨v, by simp [D, h1], mem_insert_self _ _⟩
                          exact ⟨d, by simp [D, hd], mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
                      exact hLs_cds D hDc hDconn hDdom
                    · obtain ⟨z1, hz1'⟩ := nonempty_iff_ne_empty.mpr hZb_e
                      have hz1C := (mem_inter.mp hz1').2; have hzz1 := (G.mem_neighborFinset z z1).mp (mem_inter.mp hz1').1
                      obtain ⟨u1, hu1'⟩ := hUb; have hu1C := (mem_inter.mp hu1').2; have huu1 := (G.mem_neighborFinset u u1).mp (mem_inter.mp hu1').1
                      by_cases hzu_eq : z1 = u1
                      · subst hzu_eq
                        obtain ⟨Db, hDbC, hz1Db, hDbc, hDbconn, hDbdom⟩ := hDb_u_only z1 hz1C (by omega)
                        have hDbc' : Db.card ≤ 2 := by simp [hCb_le7] at hDbc; omega
                        exact h_cds_join_z_in_b Da Db hDaC hDbC ⟨u0, mem_inter.mpr ⟨hu0Da, hu0'⟩⟩
                          ⟨z1, mem_inter.mpr ⟨hz1Db, hz1'⟩⟩ ⟨z1, mem_inter.mpr ⟨hz1Db, hu1'⟩⟩ (by omega) hDaconn hDbconn hDadom hDbdom
                      · by_cases hCb6 : Cb.card = 6
                        · obtain ⟨Db, hDbC, hDbc, hDbconn, hDbz, hDbu, hDbdom⟩ : ∃ Db ⊆ Cb, Db.card ≤ 2 ∧ IsConnectedSet G Db ∧
                              (Db ∩ (G.neighborFinset z ∩ Cb)).Nonempty ∧ (Db ∩ (G.neighborFinset u ∩ Cb)).Nonempty ∧
                              ∀ v ∈ Cb, v ∈ Db ∨ ∃ d ∈ Db, G.Adj d v := by
                            by_cases hz1u : G.Adj u z1
                            · obtain ⟨D, hDC, hz1D, hDc, hDconn, hDdom⟩ := conn_dom_deg4_le8 G Cb z1 hz1C (by omega) hCb_min
                              exact ⟨D, hDC, by simp [hCb6] at hDc; omega, hDconn,
                                ⟨z1, mem_inter.mpr ⟨hz1D, hz1'⟩⟩,
                                ⟨z1, mem_inter.mpr ⟨hz1D, mem_inter.mpr ⟨(G.mem_neighborFinset u z1).mpr hz1u, hz1C⟩⟩⟩, hDdom⟩
                            · have hz1_5 : 5 ≤ (G.neighborFinset z1 ∩ Cb).card := by
                                have h1 := hside_deg Cb Ca hzb hub (fun w hwz hwu => (hp w hwz hwu).symm) (fun a ha b hb h => hnab b hb a ha h.symm) z1 hz1C
                                have hnu' : z1 ∉ G.neighborFinset u ∩ Cb := fun h => hz1u ((G.mem_neighborFinset u z1).mp (mem_inter.mp h).1)
                                simp only [hnu', ↓reduceIte] at h1; split_ifs at h1 <;> omega
                              have hz1_all : ∀ v ∈ Cb, v = z1 ∨ G.Adj z1 v := fun v hv => by
                                by_cases hvz : v = z1; exact Or.inl hvz
                                have hsub : G.neighborFinset z1 ∩ Cb ⊆ Cb.erase z1 := fun t ht =>
                                  mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset z1 t).mp (mem_inter.mp ht).1)).symm, (mem_inter.mp ht).2⟩
                                have heq := eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hz1C, hCb6]; exact hz1_5)
                                exact Or.inr ((G.mem_neighborFinset z1 v).mp (mem_inter.mp (heq ▸ mem_erase.mpr ⟨hvz, hv⟩)).1)
                              have hz1u1 : G.Adj z1 u1 := (hz1_all u1 hu1C).resolve_left (Ne.symm hzu_eq)
                              refine ⟨{z1, u1}, insert_subset hz1C (singleton_subset_iff.mpr hu1C), (card_insert_le _ _).trans (by rw [card_singleton]),
                                isConnectedSet_pair_s6 G hz1u1,
                                ⟨z1, mem_inter.mpr ⟨mem_insert_self _ _, hz1'⟩⟩,
                                ⟨u1, mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), hu1'⟩⟩,
                                fun v hv => ?_⟩
                              rcases hz1_all v hv with rfl | h'; exact Or.inl (mem_insert_self _ _)
                              exact Or.inr ⟨z1, mem_insert_self _ _, h'⟩
                          exact h_cds_join_z_in_b Da Db hDaC hDbC ⟨u0, mem_inter.mpr ⟨hu0Da, hu0'⟩⟩ hDbz hDbu
                            (by omega) hDaconn hDbconn hDadom hDbdom
                        · have hCb7 : Cb.card = 7 := by omega
                          have hCa11 : Ca.card = 11 := by omega
                          have hΔ8 : Δ = 8 := by omega
                          obtain ⟨D0, hD0C, hu1D0, hD0c, hD0conn, hD0dom⟩ := conn_dom_deg4_le8 G Cb u1 hu1C (by omega) hCb_min
                          have hD0c' : D0.card ≤ 2 := by simp [hCb7] at hD0c; omega
                          let Db := insert z1 D0
                          have hDb_conn : IsConnectedSet G Db := by
                            by_cases hz1D0 : z1 ∈ D0
                            · convert hD0conn using 1; exact insert_eq_of_mem hz1D0
                            · rcases hD0dom z1 hz1C with h' | ⟨d, hd, hdz1⟩; exact absurd h' hz1D0
                              exact isConnectedSet_insert_of_adj G hD0conn hd hdz1.symm
                          have hDbc' : Db.card ≤ 3 := (card_insert_le _ _).trans (by omega)
                          exact h_cds_join_z_in_b Da Db hDaC (insert_subset hz1C hD0C) ⟨u0, mem_inter.mpr ⟨hu0Da, hu0'⟩⟩
                            ⟨z1, mem_inter.mpr ⟨mem_insert_self _ _, hz1'⟩⟩
                            ⟨u1, mem_inter.mpr ⟨mem_insert_of_mem hu1D0, hu1'⟩⟩
                            (by omega) hDaconn hDb_conn hDadom fun v hv => by
                              rcases hD0dom v hv with h' | ⟨d, hd, hdv⟩; exact Or.inl (mem_insert_of_mem h')
                              exact Or.inr ⟨d, mem_insert_of_mem hd, hdv⟩
                  · have hZa_ne : (G.neighborFinset z ∩ Ca).Nonempty := nonempty_iff_ne_empty.mpr hZa_e
                    obtain ⟨Da, hDaC, hDac, hDaconn, hDaz, hDau, hDadom⟩ := conn_dom_11_12_of_nz_nu G Ca
                      (G.neighborFinset z ∩ Ca) (G.neighborFinset u ∩ Ca) hCa_ge11 hCa_le12 hCa_conn
                      inter_subset_right inter_subset_right hZa_ne hUa hZa_le5
                      (fun v hv => hside_deg Ca Cb hza hua hp hnab v hv)
                    obtain ⟨u1, hu1'⟩ := hUb
                    obtain ⟨Db, hDbC, hu1Db, hDbc, hDbconn, hDbdom⟩ := hDb_u_only u1 (mem_inter.mp hu1').2 (by omega)
                    have hDbc' : Db.card ≤ 2 := by simp [hCb_le7] at hDbc; omega
                    exact h_cds_join_z_in_a Da Db hDaC hDbC hDaz hDau
                      ⟨u1, mem_inter.mpr ⟨hu1Db, hu1'⟩⟩ (by omega) hDaconn hDbconn hDadom hDbdom
                · obtain ⟨u0, hu0'⟩ := hUa; have hu0C := (mem_inter.mp hu0').2
                  obtain ⟨A1, hA1C, hu0A1, hA1_5, hA2_5, hno12⟩ := h_disconn_split Ca u0 hu0C hCa_min hCa_conn
                  have hsd : A1.card + (Ca \ A1).card = Ca.card := by have := card_sdiff_of_subset hA1C; omega
                  have hcomp_dom : ∀ (A : Finset V) (w : V), A ⊆ Ca → w ∈ A → A.card ≤ 7 → (∀ a ∈ A, ∀ b ∈ Ca \ A, ¬ G.Adj a b) →
                      ∃ D ⊆ A, w ∈ D ∧ D.card ≤ (if A.card = 5 then 1 else 2) ∧ IsConnectedSet G D ∧
                        ∀ v ∈ A, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
                    intro A w hAC hwA hA7 hnoA
                    have hA_min4 : ∀ v ∈ A, 4 ≤ (G.neighborFinset v ∩ A).card := fun v hv => by
                      have heq : G.neighborFinset v ∩ A = G.neighborFinset v ∩ Ca := eq_of_subset_of_card_le
                        (inter_subset_inter Subset.rfl hAC) (card_le_card fun t ht => mem_inter.mpr ⟨(mem_inter.mp ht).1, by
                          by_contra hnt; exact hnoA v hv t (mem_sdiff.mpr ⟨(mem_inter.mp ht).2, hnt⟩) ((G.mem_neighborFinset v t).mp (mem_inter.mp ht).1)⟩)
                      rw [heq]; exact hCa_min v (hAC hv)
                    by_cases hA5 : A.card = 5
                    · refine ⟨{w}, singleton_subset_iff.mpr hwA, mem_singleton_self w, by simp [hA5], isConnectedSet_singleton G w, fun v hv => ?_⟩
                      by_cases hvw : v = w; exact Or.inl (by simp [hvw])
                      have hsub : G.neighborFinset w ∩ A ⊆ A.erase w := fun t ht =>
                        mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset w t).mp (mem_inter.mp ht).1)).symm, (mem_inter.mp ht).2⟩
                      have heq := eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hwA, hA5]; exact hA_min4 w hwA)
                      exact Or.inr ⟨w, mem_singleton_self w, (G.mem_neighborFinset w v).mp (mem_inter.mp (heq ▸ mem_erase.mpr ⟨hvw, hv⟩)).1⟩
                    · have hA_conn : (G.induce (A : Set V)).Connected :=
                        h_conn_le9 A ⟨w, hwA⟩ (by omega) hA_min4
                      obtain ⟨D, hDA, hwD, hDc, hDconn, hDdom⟩ := conn_dom_deg4_le8 G A w hwA (by omega) hA_min4
                      exact ⟨D, hDA, hwD, by simp [hA5, hA7] at hDc ⊢; omega, hDconn, hDdom⟩
                  have hA2_sub : ∀ x ∈ Ca \ A1, ∀ y ∈ Ca \ (Ca \ A1), ¬ G.Adj x y := fun x hx y hy hxy =>
                    hno12 y (by have hyC : y ∈ Ca := (mem_sdiff.mp hy).1; by_contra hny; exact (mem_sdiff.mp hy).2 (mem_sdiff.mpr ⟨hyC, hny⟩)) x hx hxy.symm
                  have hcomp5_zu : ∀ (A : Finset V), A ⊆ Ca → A.card = 5 → (∀ a ∈ A, ∀ b ∈ Ca \ A, ¬ G.Adj a b) →
                      ∀ v ∈ A, G.Adj z v ∧ G.Adj u v := fun A hAC hA5 hnoA v hv => by
                    have hsub : G.neighborFinset v ∩ Ca ⊆ A.erase v := fun t ht =>
                      mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset v t).mp (mem_inter.mp ht).1)).symm,
                        by by_contra hnt; exact hnoA v hv t (mem_sdiff.mpr ⟨(mem_inter.mp ht).2, hnt⟩) ((G.mem_neighborFinset v t).mp (mem_inter.mp ht).1)⟩
                    have hle4 := (card_le_card hsub).trans (by rw [card_erase_of_mem hv, hA5])
                    have h1 := hside_deg Ca Cb hza hua hp hnab v (hAC hv)
                    constructor <;> (by_contra hn; first
                      | have hn' : v ∉ G.neighborFinset z ∩ Ca := fun h => hn ((G.mem_neighborFinset z v).mp (mem_inter.mp h).1)
                      | have hn' : v ∉ G.neighborFinset u ∩ Ca := fun h => hn ((G.mem_neighborFinset u v).mp (mem_inter.mp h).1)) <;>
                      (simp only [hn', ↓reduceIte] at h1; split_ifs at h1 <;> omega)
                  have hcomp6_u : ∀ (A : Finset V), A ⊆ Ca → A.card = 6 → (∀ a ∈ A, ∀ b ∈ Ca \ A, ¬ G.Adj a b) →
                      ∃ v ∈ A, G.Adj u v := fun A hAC hA6 hnoA => by
                    by_contra hnu; push Not at hnu
                    have hsub : A ⊆ G.neighborFinset z ∩ Ca := fun v hv => by
                      have hsub' : G.neighborFinset v ∩ Ca ⊆ A.erase v := fun t ht =>
                        mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset v t).mp (mem_inter.mp ht).1)).symm,
                          by by_contra hnt; exact hnoA v hv t (mem_sdiff.mpr ⟨(mem_inter.mp ht).2, hnt⟩) ((G.mem_neighborFinset v t).mp (mem_inter.mp ht).1)⟩
                      have hle5 := (card_le_card hsub').trans (by rw [card_erase_of_mem hv, hA6])
                      have h1 := hside_deg Ca Cb hza hua hp hnab v (hAC hv)
                      have hnu' : v ∉ G.neighborFinset u ∩ Ca := fun h => hnu v hv ((G.mem_neighborFinset u v).mp (mem_inter.mp h).1)
                      simp only [hnu', ↓reduceIte] at h1
                      by_contra hnz; simp only [hnz, ↓reduceIte] at h1; omega
                    have hle := (card_le_card hsub).trans hZa_le5; rw [hA6] at hle; omega
                  have hcomp7_u : ∀ (A : Finset V), A ⊆ Ca → A.card = 7 → 5 ≤ (Ca \ A).card → (∀ a ∈ A, ∀ b ∈ Ca \ A, ¬ G.Adj a b) →
                      ∃ v ∈ A, G.Adj u v := fun A hAC hA7 hB_ge5 hnoA => by
                    by_contra hnu; push Not at hnu
                    have hB5 : (Ca \ A).card = 5 := by have := card_sdiff_of_subset hAC; omega
                    have hB_sub : Ca \ A ⊆ G.neighborFinset z ∩ Ca := fun w hw =>
                      mem_inter.mpr ⟨(G.mem_neighborFinset z w).mpr (hcomp5_zu (Ca \ A) sdiff_subset hB5
                        (fun x hx y hy hxy => hnoA y (by have hyC := (mem_sdiff.mp hy).1; by_contra hny; exact (mem_sdiff.mp hy).2 (mem_sdiff.mpr ⟨hyC, hny⟩)) x hx hxy.symm) w hw).1, sdiff_subset hw⟩
                    have hB_eq := eq_of_subset_of_card_le hB_sub (by rw [hB5]; exact hZa_le5)
                    obtain ⟨w0, hw0A⟩ := card_pos.mp (by omega : 0 < A.card)
                    obtain ⟨y, hyA, x, hx, hnx, hyx⟩ := exists_edge_leaving_sub_s6 G Finset.univ A hUnivConn (subset_univ A) hw0A (mem_univ z) (fun h => hza (hAC h))
                    by_cases hxz : x = z
                    · have hxB : y ∈ Ca \ A := hB_eq.symm ▸ mem_inter.mpr ⟨(G.mem_neighborFinset z y).mpr (hxz ▸ hyx.symm), hAC hyA⟩
                      exact (mem_sdiff.mp hxB).2 hyA
                    by_cases hxu : x = u; exact hnu y hyA (hxu ▸ hyx.symm)
                    rcases hp x hxz hxu with hxCa | hxCb
                    · exact hnoA y hyA x (mem_sdiff.mpr ⟨hxCa, hnx⟩) hyx
                    · exact hnab y (hAC hyA) x hxCb hyx
                  obtain ⟨u1, hu1'⟩ := hUb; have hu1C := (mem_inter.mp hu1').2
                  obtain ⟨Db, hDbC, hu1Db, hDbc, hDbconn, hDbdom⟩ := hDb_u_only u1 hu1C (by omega)
                  have hDbc' : Db.card ≤ 2 := by simp [hCb_le7] at hDbc; omega
                  have hjoin_3 : ∀ (D1 D2 : Finset V) (v1 v2 z0 : V), D1 ⊆ A1 → D2 ⊆ Ca \ A1 →
                      v1 ∈ D1 → G.Adj u v1 → v2 ∈ D2 → G.Adj u v2 →
                      z0 ∈ insert u (D1 ∪ D2 ∪ Db) → (z0 = u → G.Adj z u) → (z0 ≠ u → G.Adj z z0) →
                      D1.card + D2.card + Db.card + 1 ≤ Δ → IsConnectedSet G D1 → IsConnectedSet G D2 →
                      (∀ t ∈ A1, t ∈ D1 ∨ ∃ d ∈ D1, G.Adj d t) →
                      (∀ t ∈ Ca \ A1, t ∈ D2 ∨ ∃ d ∈ D2, G.Adj d t) → False :=
                    fun D1 D2 v1 v2 z0 _ _ hv1D hu_v1 hv2D hu_v2 hz0D hzu_if hz0_if hDc_le hD1conn hD2conn hD1dom hD2dom =>
                      k1_join3_cds G z u Δ Ca Cb A1 Db u1 hp hLs_cds ((G.mem_neighborFinset u u1).mp (mem_inter.mp hu1').1) hu1Db
                        hDbconn hDbdom D1 D2 v1 v2 z0 hv1D hu_v1 hv2D hu_v2 hz0D hzu_if hz0_if hDc_le hD1conn hD2conn hD1dom hD2dom
                  by_cases hA1_5' : A1.card = 5
                  · have hA2_le7 : (Ca \ A1).card ≤ 7 := by omega
                    obtain ⟨v2, hv2A2, huv2⟩ : ∃ v ∈ Ca \ A1, G.Adj u v := by
                      by_cases hA2_6 : (Ca \ A1).card = 6; exact hcomp6_u (Ca \ A1) sdiff_subset hA2_6 hA2_sub
                      exact hcomp7_u (Ca \ A1) sdiff_subset (by omega) (by have := card_sdiff_of_subset (sdiff_subset : Ca \ A1 ⊆ Ca); omega) hA2_sub
                    obtain ⟨D1, hD1A, hu0D1, hD1c, hD1conn, hD1dom⟩ := hcomp_dom A1 u0 hA1C hu0A1 (by omega) hno12
                    obtain ⟨D2, hD2A, hv2D2, hD2c, hD2conn, hD2dom⟩ := hcomp_dom (Ca \ A1) v2 sdiff_subset hv2A2 hA2_le7 hA2_sub
                    have hD1c' : D1.card ≤ 1 := by simp [hA1_5'] at hD1c; exact hD1c
                    have hD2c' : D2.card ≤ 2 := by split_ifs at hD2c <;> omega
                    exact hjoin_3 D1 D2 u0 v2 u0 hD1A hD2A hu0D1 ((G.mem_neighborFinset u u0).mp (mem_inter.mp hu0').1)
                      hv2D2 huv2 (mem_insert_of_mem (mem_union_left _ (mem_union_left _ hu0D1)))
                      (fun h => absurd h (fun h' => hua (h' ▸ hA1C hu0A1)))
                      (fun _ => (hcomp5_zu A1 hA1C hA1_5' hno12 u0 hu0A1).1)
                      (by omega) hD1conn hD2conn hD1dom hD2dom
                  · by_cases hA2_5' : (Ca \ A1).card = 5
                    · obtain ⟨v2, hv2A2⟩ := card_pos.mp (by omega : 0 < (Ca \ A1).card)
                      obtain ⟨D1, hD1A, hu0D1, hD1c, hD1conn, hD1dom⟩ := hcomp_dom A1 u0 hA1C hu0A1 (by omega) hno12
                      obtain ⟨D2, hD2A, hv2D2, hD2c, hD2conn, hD2dom⟩ := hcomp_dom (Ca \ A1) v2 sdiff_subset hv2A2 (by omega) hA2_sub
                      have hD1c' : D1.card ≤ 2 := by split_ifs at hD1c <;> omega
                      have hD2c' : D2.card ≤ 1 := by simp [hA2_5'] at hD2c; exact hD2c
                      exact hjoin_3 D1 D2 u0 v2 v2 hD1A hD2A hu0D1 ((G.mem_neighborFinset u u0).mp (mem_inter.mp hu0').1)
                        hv2D2 (hcomp5_zu (Ca \ A1) sdiff_subset hA2_5' hA2_sub v2 hv2A2).2
                        (mem_insert_of_mem (mem_union_left _ (mem_union_right _ hv2D2)))
                        (fun h => absurd h (fun h' => hua (h' ▸ sdiff_subset hv2A2)))
                        (fun _ => (hcomp5_zu (Ca \ A1) sdiff_subset hA2_5' hA2_sub v2 hv2A2).1)
                        (by omega) hD1conn hD2conn hD1dom hD2dom
                    · have hA1_6 : A1.card = 6 := by omega
                      have hA2_6 : (Ca \ A1).card = 6 := by omega
                      have hCa12 : Ca.card = 12 := by omega
                      have hCb6 : Cb.card = 6 := by omega
                      have hΔ8 : Δ = 8 := by omega
                      obtain ⟨v2, hv2A2, huv2⟩ := hcomp6_u (Ca \ A1) sdiff_subset hA2_6 hA2_sub
                      have h6_z_or_all : ∀ (A : Finset V) (uA : V), A ⊆ Ca → uA ∈ A → G.Adj u uA → A.card = 6 →
                          (∀ a ∈ A, ∀ b ∈ Ca \ A, ¬ G.Adj a b) →
                          (∀ v ∈ A, ¬ G.Adj z v) ∨
                          ∃ D ⊆ A, uA ∈ D ∧ D.card ≤ 3 ∧ IsConnectedSet G D ∧
                            (∃ z0 ∈ D, G.Adj z z0) ∧ ∀ v ∈ A, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
                        intro A uA hAC huAA huuA hA6 hnoA
                        have hA4 : ∀ v ∈ A, 4 ≤ (G.neighborFinset v ∩ A).card := fun v hv => by
                          have heq : G.neighborFinset v ∩ A = G.neighborFinset v ∩ Ca := eq_of_subset_of_card_le
                            (inter_subset_inter Subset.rfl hAC) (card_le_card fun t ht => mem_inter.mpr ⟨(mem_inter.mp ht).1, by
                              by_contra hnt; exact hnoA v hv t (mem_sdiff.mpr ⟨(mem_inter.mp ht).2, hnt⟩) ((G.mem_neighborFinset v t).mp (mem_inter.mp ht).1)⟩)
                          rw [heq]; exact hCa_min v (hAC hv)
                        by_cases hAz : ∃ z0 ∈ A, G.Adj z z0
                        · obtain ⟨z0, hz0A, hzz0⟩ := hAz
                          by_cases heq_zu : z0 = uA
                          · subst heq_zu
                            obtain ⟨D, hDA, hz0D, hDc, hDconn, hDdom⟩ := hcomp_dom A z0 hAC hz0A (by omega) hnoA
                            have hDc' : D.card ≤ 2 := by simp [show A.card ≠ 5 by omega] at hDc; exact hDc
                            exact Or.inr ⟨D, hDA, hz0D, by omega, hDconn, ⟨z0, hz0D, hzz0⟩, hDdom⟩
                          · by_cases hadj_zu : G.Adj z0 uA
                            · right
                              by_cases h_miss : ∃ v ∈ A, v ≠ z0 ∧ v ≠ uA ∧ ¬ G.Adj z0 v ∧ ¬ G.Adj uA v
                              · obtain ⟨v, hvA, hvz, hvu, hnzv, hnuv⟩ := h_miss
                                have hsub : G.neighborFinset v ∩ A ⊆ ((A.erase z0).erase uA).erase v := fun t ht =>
                                  mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset v t).mp (mem_inter.mp ht).1)).symm,
                                    mem_erase.mpr ⟨fun h => hnuv (h ▸ (G.mem_neighborFinset v t).mp (mem_inter.mp ht).1).symm,
                                      mem_erase.mpr ⟨fun h => hnzv (h ▸ (G.mem_neighborFinset v t).mp (mem_inter.mp ht).1).symm, (mem_inter.mp ht).2⟩⟩⟩
                                have h1 := card_le_card hsub
                                rw [card_erase_of_mem (mem_erase.mpr ⟨hvu, mem_erase.mpr ⟨hvz, hvA⟩⟩),
                                    card_erase_of_mem (mem_erase.mpr ⟨Ne.symm heq_zu, huAA⟩), card_erase_of_mem hz0A, hA6] at h1
                                have := hA4 v hvA; omega
                              · push Not at h_miss
                                refine ⟨{z0, uA}, insert_subset hz0A (singleton_subset_iff.mpr huAA), mem_insert_of_mem (mem_singleton_self _),
                                  (card_insert_le _ _).trans (by rw [card_singleton]; omega), isConnectedSet_pair_s6 G hadj_zu,
                                  ⟨z0, mem_insert_self _ _, hzz0⟩, fun v hv => ?_⟩
                                by_cases hvz : v = z0; exact Or.inl (by simp [hvz])
                                by_cases hvu : v = uA; exact Or.inl (by simp [hvu])
                                by_cases hzv : G.Adj z0 v; exact Or.inr ⟨z0, mem_insert_self _ _, hzv⟩
                                exact Or.inr ⟨uA, mem_insert_of_mem (mem_singleton_self _), h_miss v hv hvz hvu hzv⟩
                            · right
                              have hsub_z : G.neighborFinset z0 ∩ A ⊆ (A.erase z0).erase uA := fun t ht =>
                                mem_erase.mpr ⟨fun h => hadj_zu (h ▸ (G.mem_neighborFinset z0 t).mp (mem_inter.mp ht).1),
                                  mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset z0 t).mp (mem_inter.mp ht).1)).symm, (mem_inter.mp ht).2⟩⟩
                              have heq_z := eq_of_subset_of_card_le hsub_z (by
                                rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm heq_zu, huAA⟩), card_erase_of_mem hz0A, hA6]; exact hA4 z0 hz0A)
                              obtain ⟨w, hw⟩ := card_pos.mp (by
                                rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm heq_zu, huAA⟩), card_erase_of_mem hz0A, hA6]; omega :
                                0 < ((A.erase z0).erase uA).card)
                              have hwA := erase_subset _ _ (erase_subset _ _ hw)
                              have hzw : G.Adj z0 w := (G.mem_neighborFinset z0 w).mp (mem_inter.mp (heq_z ▸ hw)).1
                              have hsub_u : G.neighborFinset uA ∩ A ⊆ (A.erase z0).erase uA := fun t ht =>
                                mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset uA t).mp (mem_inter.mp ht).1)).symm,
                                  mem_erase.mpr ⟨fun h => hadj_zu (h ▸ (G.mem_neighborFinset uA t).mp (mem_inter.mp ht).1).symm, (mem_inter.mp ht).2⟩⟩
                              have heq_u := eq_of_subset_of_card_le hsub_u (by
                                rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm heq_zu, huAA⟩), card_erase_of_mem hz0A, hA6]; exact hA4 uA huAA)
                              have huw : G.Adj uA w := (G.mem_neighborFinset uA w).mp (mem_inter.mp (heq_u ▸ hw)).1
                              refine ⟨{z0, w, uA}, insert_subset hz0A (insert_subset hwA (singleton_subset_iff.mpr huAA)),
                                mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)),
                                (card_insert_le _ _).trans (by have := card_insert_le w {uA}; simp at this; omega),
                                isConnectedSet_insert_of_adj G (isConnectedSet_pair_s6 G huw.symm) (mem_insert_self w {uA}) hzw,
                                ⟨z0, mem_insert_self _ _, hzz0⟩, fun v hv => ?_⟩
                              by_cases hvz : v = z0; exact Or.inl (by simp [hvz])
                              by_cases hvu : v = uA; exact Or.inl (by simp [hvu])
                              exact Or.inr ⟨z0, mem_insert_self _ _, (G.mem_neighborFinset z0 v).mp (mem_inter.mp (heq_z ▸ mem_erase.mpr ⟨hvu, mem_erase.mpr ⟨hvz, hv⟩⟩)).1⟩
                        · push Not at hAz; exact Or.inl hAz
                      rcases h6_z_or_all A1 u0 hA1C hu0A1 ((G.mem_neighborFinset u u0).mp (mem_inter.mp hu0').1) hA1_6 hno12 with hA1_nz |
                          ⟨D1, hD1A, hu0D1, hD1c, hD1conn, ⟨z0, hz0D1, hzz0⟩, hD1dom⟩
                      · rcases h6_z_or_all (Ca \ A1) v2 sdiff_subset hv2A2 huv2 hA2_6 hA2_sub with hA2_nz |
                            ⟨D2, hD2A, hv2D2, hD2c, hD2conn, ⟨z0, hz0D2, hzz0⟩, hD2dom⟩
                        · obtain ⟨D1, hD1A, hu0D1, hD1c, hD1conn, hD1dom⟩ := hcomp_dom A1 u0 hA1C hu0A1 (by omega) hno12
                          obtain ⟨D2, hD2A, hv2D2, hD2c, hD2conn, hD2dom⟩ := hcomp_dom (Ca \ A1) v2 sdiff_subset hv2A2 (by omega) hA2_sub
                          have hD1c' : D1.card ≤ 2 := by simp [show A1.card ≠ 5 by omega] at hD1c; exact hD1c
                          have hD2c' : D2.card ≤ 2 := by simp [show (Ca \ A1).card ≠ 5 by omega] at hD2c; exact hD2c
                          by_cases hZb_e : G.neighborFinset z ∩ Cb = ∅
                          · have hzu : G.Adj z u := by
                              obtain ⟨p⟩ := hConn z u
                              cases p with
                              | nil => exact absurd rfl huz.symm
                              | cons hzw _ =>
                                rename_i w _
                                by_cases hwz : w = z; exact absurd (hwz ▸ hzw) G.irrefl
                                by_cases hwu : w = u; exact hwu ▸ hzw
                                rcases hp w hwz hwu with hwa | hwb
                                · by_cases hwA1 : w ∈ A1; exact absurd hzw (hA1_nz w hwA1)
                                  exact absurd hzw (hA2_nz w (mem_sdiff.mpr ⟨hwa, hwA1⟩))
                                · exact absurd (mem_inter.mpr ⟨(G.mem_neighborFinset z w).mpr hzw, hwb⟩) (hZb_e ▸ notMem_empty w)
                            exact hjoin_3 D1 D2 u0 v2 u hD1A hD2A hu0D1 ((G.mem_neighborFinset u u0).mp (mem_inter.mp hu0').1)
                              hv2D2 huv2 (mem_insert_self _ _) (fun _ => hzu) (fun h => absurd rfl h) (by omega) hD1conn hD2conn hD1dom hD2dom
                          · obtain ⟨z1, hz1'⟩ := nonempty_iff_ne_empty.mpr hZb_e
                            have hz1C := (mem_inter.mp hz1').2; have hzz1 := (G.mem_neighborFinset z z1).mp (mem_inter.mp hz1').1
                            have huu1 := (G.mem_neighborFinset u u1).mp (mem_inter.mp hu1').1
                            obtain ⟨Db', hDb'C, hDb'c, hDb'conn, ⟨z1', hz1'b⟩, ⟨u1', hu1'b⟩, hDb'dom⟩ :
                                ∃ Db' ⊆ Cb, Db'.card ≤ 2 ∧ IsConnectedSet G Db' ∧
                                  (Db' ∩ (G.neighborFinset z ∩ Cb)).Nonempty ∧ (Db' ∩ (G.neighborFinset u ∩ Cb)).Nonempty ∧
                                  ∀ v ∈ Cb, v ∈ Db' ∨ ∃ d ∈ Db', G.Adj d v := by
                              by_cases hz1u : G.Adj u z1
                              · obtain ⟨D, hDC, hz1D, hDc, hDconn, hDdom⟩ := conn_dom_deg4_le8 G Cb z1 hz1C (by omega) hCb_min
                                exact ⟨D, hDC, by simp [hCb6] at hDc; omega, hDconn,
                                  ⟨z1, mem_inter.mpr ⟨hz1D, hz1'⟩⟩,
                                  ⟨z1, mem_inter.mpr ⟨hz1D, mem_inter.mpr ⟨(G.mem_neighborFinset u z1).mpr hz1u, hz1C⟩⟩⟩, hDdom⟩
                              · have hz1_5 : 5 ≤ (G.neighborFinset z1 ∩ Cb).card := by
                                  have h1 := hside_deg Cb Ca hzb hub (fun w hwz hwu => (hp w hwz hwu).symm) (fun a ha b hb h => hnab b hb a ha h.symm) z1 hz1C
                                  have hnu' : z1 ∉ G.neighborFinset u ∩ Cb := fun h => hz1u ((G.mem_neighborFinset u z1).mp (mem_inter.mp h).1)
                                  simp only [hnu', ↓reduceIte] at h1; split_ifs at h1 <;> omega
                                have hz1_all : ∀ v ∈ Cb, v = z1 ∨ G.Adj z1 v := fun v hv => by
                                  by_cases hvz : v = z1; exact Or.inl hvz
                                  have hsub : G.neighborFinset z1 ∩ Cb ⊆ Cb.erase z1 := fun t ht =>
                                    mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset z1 t).mp (mem_inter.mp ht).1)).symm, (mem_inter.mp ht).2⟩
                                  have heq := eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hz1C, hCb6]; exact hz1_5)
                                  exact Or.inr ((G.mem_neighborFinset z1 v).mp (mem_inter.mp (heq ▸ mem_erase.mpr ⟨hvz, hv⟩)).1)
                                have hz1_ne_u1 : z1 ≠ u1 := fun h => hz1u (h ▸ huu1)
                                have hz1u1 : G.Adj z1 u1 := (hz1_all u1 hu1C).resolve_left hz1_ne_u1.symm
                                refine ⟨{z1, u1}, insert_subset hz1C (singleton_subset_iff.mpr hu1C), (card_insert_le _ _).trans (by rw [card_singleton]),
                                  isConnectedSet_pair_s6 G hz1u1,
                                  ⟨z1, mem_inter.mpr ⟨mem_insert_self _ _, hz1'⟩⟩,
                                  ⟨u1, mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), hu1'⟩⟩,
                                  fun v hv => ?_⟩
                                rcases hz1_all v hv with rfl | h'; exact Or.inl (mem_insert_self _ _)
                                exact Or.inr ⟨z1, mem_insert_self _ _, h'⟩
                            let D := insert u (D1 ∪ D2 ∪ Db')
                            have hDc : D.card ≤ Δ := by
                              have h1 := card_insert_le u (D1 ∪ D2 ∪ Db'); have h2 := card_union_le (D1 ∪ D2) Db'
                              have h3 := card_union_le D1 D2; dsimp [D]; omega
                            have hu1'D := (mem_inter.mp hu1'b).1; have huu1' := (G.mem_neighborFinset u u1').mp (mem_inter.mp (mem_inter.mp hu1'b).2).1
                            have hz1'D := (mem_inter.mp hz1'b).1; have hzz1' := (G.mem_neighborFinset z z1').mp (mem_inter.mp (mem_inter.mp hz1'b).2).1
                            have hDconn : IsConnectedSet G D := by
                              refine ⟨⟨u, by simp [D]⟩, ?_⟩
                              have hr : ∀ t ∈ D, ReachIn G D t u := fun t ht => by
                                rcases mem_insert.mp ht with rfl | h1; exact rIn_refl G D (by simp [D])
                                rcases mem_union.mp h1 with h12 | hDb'
                                · rcases mem_union.mp h12 with hD1 | hD2
                                  · obtain ⟨p, hp⟩ := hD1conn.2 t hD1 u0 hu0D1
                                    exact rIn_trans G D ⟨p, fun s hs => mem_insert_of_mem (mem_union_left _ (mem_union_left _ (hp s hs)))⟩
                                      ⟨Walk.cons ((G.mem_neighborFinset u u0).mp (mem_inter.mp hu0').1).symm Walk.nil,
                                        fun s hs => by simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false] at hs; rcases hs with rfl | rfl <;> (simp only [D, mem_insert, mem_union]; tauto)⟩
                                  · obtain ⟨p, hp⟩ := hD2conn.2 t hD2 v2 hv2D2
                                    exact rIn_trans G D ⟨p, fun s hs => mem_insert_of_mem (mem_union_left _ (mem_union_right _ (hp s hs)))⟩
                                      ⟨Walk.cons huv2.symm Walk.nil,
                                        fun s hs => by simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false] at hs; rcases hs with rfl | rfl <;> (simp only [D, mem_insert, mem_union]; tauto)⟩
                                · obtain ⟨p, hp⟩ := hDb'conn.2 t hDb' u1' hu1'D
                                  exact rIn_trans G D ⟨p, fun s hs => mem_insert_of_mem (mem_union_right _ (hp s hs))⟩
                                    ⟨Walk.cons huu1'.symm Walk.nil,
                                      fun s hs => by simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false] at hs; rcases hs with rfl | rfl <;> (simp only [D, mem_insert, mem_union]; tauto)⟩
                              intro a ha b hb; exact rIn_trans G D (hr a ha) (rIn_symm G D (hr b hb))
                            have hDdom : IsDomSet G D := fun v => by
                              by_cases hvz : v = z; exact ⟨z1', by simp [D, hz1'D], by rw [hvz]; exact mem_insert_of_mem ((G.mem_neighborFinset z z1').mpr hzz1')⟩
                              by_cases hvu : v = u; exact ⟨u, by simp [D], by rw [hvu]; exact mem_insert_self _ _⟩
                              rcases hp v hvz hvu with hva | hvb
                              · by_cases hvA1 : v ∈ A1
                                · rcases hD1dom v hvA1 with h1 | ⟨d, hd, hdv⟩; exact ⟨v, by simp [D, h1], mem_insert_self _ _⟩
                                  exact ⟨d, by simp [D, hd], mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
                                · rcases hD2dom v (mem_sdiff.mpr ⟨hva, hvA1⟩) with h1 | ⟨d, hd, hdv⟩; exact ⟨v, by simp [D, h1], mem_insert_self _ _⟩
                                  exact ⟨d, by simp [D, hd], mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
                              · rcases hDb'dom v hvb with h1 | ⟨d, hd, hdv⟩; exact ⟨v, by simp [D, h1], mem_insert_self _ _⟩
                                exact ⟨d, by simp [D, hd], mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩
                            exact hLs_cds D hDc hDconn hDdom
                        · obtain ⟨D1, hD1A, hu0D1, hD1c, hD1conn, hD1dom⟩ := hcomp_dom A1 u0 hA1C hu0A1 (by omega) hno12
                          have hD1c' : D1.card ≤ 2 := by simp [show A1.card ≠ 5 by omega] at hD1c; exact hD1c
                          exact hjoin_3 D1 D2 u0 v2 z0 hD1A hD2A hu0D1 ((G.mem_neighborFinset u u0).mp (mem_inter.mp hu0').1)
                            hv2D2 huv2 (mem_insert_of_mem (mem_union_left _ (mem_union_right _ hz0D2)))
                            (fun h => absurd h (fun h' => hua (h' ▸ sdiff_subset (hD2A hz0D2)))) (fun _ => hzz0)
                            (by omega) hD1conn hD2conn hD1dom hD2dom
                      · obtain ⟨D2, hD2A, hv2D2, hD2c, hD2conn, hD2dom⟩ := hcomp_dom (Ca \ A1) v2 sdiff_subset hv2A2 (by omega) hA2_sub
                        have hD2c' : D2.card ≤ 2 := by simp [show (Ca \ A1).card ≠ 5 by omega] at hD2c; exact hD2c
                        exact hjoin_3 D1 D2 u0 v2 z0 hD1A hD2A hu0D1 ((G.mem_neighborFinset u u0).mp (mem_inter.mp hu0').1)
                          hv2D2 huv2 (mem_insert_of_mem (mem_union_left _ (mem_union_left _ hz0D1)))
                          (fun h => absurd h (fun h' => hua (h' ▸ hA1C (hD1A hz0D1)))) (fun _ => hzz0)
                          (by omega) hD1conn hD2conn hD1dom hD2dom
        push Not at hOre_both
        by_cases h0_fail : ∃ x ∈ C0, ∃ y ∈ C0, x ≠ y ∧ ¬ G.Adj x y ∧ (G.neighborFinset x ∩ C0).card + (G.neighborFinset y ∩ C0).card ≤ C0.card
        · exact h_fail_ore C0 C1 hz0 hz1 hu0 hu1 hdisj hpart (by omega) hno01 hC0_6 hC1_6 hC0_min hC1_min hU0_ne hU1_ne h0_fail
        · push Not at h0_fail
          have h1_fail := hOre_both h0_fail
          exact h_fail_ore C1 C0 hz1 hz0 hu1 hu0 hdisj.symm (fun v hvz hvu => (hpart v hvz hvu).symm)
            (by omega) (fun a ha b hb h => hno01 b hb a ha h.symm) hC1_6 hC0_6 hC1_min hC0_min hU1_ne hU0_ne (by obtain ⟨x, hx, y, hy, hne, hadj, hsum⟩ := h1_fail; exact ⟨x, hx, y, hy, hne, hadj, by omega⟩)


#print axioms WOWII190.delZ_k1_s6_17to20

end WOWII190
