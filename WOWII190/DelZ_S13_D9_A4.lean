import WOWII190.DelZ_OneTough_Part1

/-!
# `DelZ_S13_D9_A4.lean` — Constructive CDS closure of `(s = 13, Δ = 9, a = 4)` (0 sorry)
Closes `(s = 13, Δ = 9, a = 4)` (`n = 35, |S| = 16, t = 17`) by directly constructing a
connected dominating set `D` of size `≤ 9`, giving `26 ≤ Ls G`.
-/

namespace WOWII190
open SimpleGraph Finset Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem delZ_s13_d9_a4_close [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V)
    (hn : Fintype.card V = 35) (hrest : ∀ v : V, v ≠ z → 13 ≤ G.degree v)
    (hdz : G.degree z < 13)
    (S : Finset V) (hzS : z ∉ S) (hScard : S.card = 16)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 17) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    (26 : ℝ) ≤ Ls G := by
  let F : Fin 17 → Finset V := fun i =>
    Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = i)
  have hF_pos : ∀ i : Fin 17, 1 ≤ (F i).card := fun i => by
    obtain ⟨⟨w, hw⟩, hfw⟩ := hf i
    exact Finset.card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_univ w, hw, hfw⟩⟩
  have hF_disj : ∀ i j : Fin 17, i ≠ j → Disjoint (F i) (F j) := fun i j hij =>
    Finset.disjoint_left.mpr fun w hwi hwj => by
      obtain ⟨h1, e1⟩ := (mem_filter.mp hwi).2; obtain ⟨h2, e2⟩ := (mem_filter.mp hwj).2
      exact hij (e1.symm.trans e2)
  have hF_biUnion : Finset.univ.biUnion F = (Finset.univ.erase z) \ S := by
    ext w; simp only [mem_biUnion, mem_univ, true_and, mem_filter, mem_sdiff, mem_erase, and_true, F]
    exact ⟨fun ⟨_, ⟨hwz, hwS⟩, _⟩ => ⟨hwz, hwS⟩,
      fun ⟨hwz, hwS⟩ => ⟨f ⟨w, hwz, hwS⟩, ⟨hwz, hwS⟩, rfl⟩⟩
  have hS_sub_ez : S ⊆ Finset.univ.erase z := fun x hx => mem_erase.mpr ⟨fun h => hzS (h ▸ hx), mem_univ x⟩
  have hF_sum : ∑ i : Fin 17, (F i).card = 18 := by
    rw [← card_biUnion (fun i _ j _ hij => hF_disj i j hij), hF_biUnion,
        card_sdiff, inter_eq_left.mpr hS_sub_ez, card_erase_of_mem (mem_univ z), card_univ]; omega
  have hex_ge2 : ∃ i0 : Fin 17, 2 ≤ (F i0).card := by
    by_contra hall; push Not at hall
    have hle1 : ∀ i : Fin 17, (F i).card ≤ 1 := fun i => by have := hall i; omega
    have h17 : ∑ i : Fin 17, (F i).card ≤ 17 := by
      calc ∑ i : Fin 17, (F i).card ≤ ∑ _i : Fin 17, 1 := sum_le_sum fun i _ => hle1 i
        _ = 17 := by simp
    omega
  obtain ⟨i0, hi0_ge2⟩ := hex_ge2
  have hother_eq1 : ∀ i : Fin 17, i ≠ i0 → (F i).card = 1 := fun i hi => by
    have hsplit := sum_erase_add Finset.univ (fun j : Fin 17 => (F j).card) (mem_univ i0)
    have hsplit2 := sum_erase_add (Finset.univ.erase i0) (fun j : Fin 17 => (F j).card) (mem_erase.mpr ⟨hi, mem_univ i⟩)
    have hrem : ∑ j ∈ (Finset.univ.erase i0).erase i, (F j).card ≥ 15 := by
      calc 15 = ∑ _j ∈ (Finset.univ.erase i0).erase i, 1 := by
            rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_erase.mpr ⟨hi, mem_univ i⟩),
                card_erase_of_mem (mem_univ i0), card_univ]; simp
        _ ≤ _ := sum_le_sum fun j _ => hF_pos j
    have := hF_pos i; omega
  have hi0_eq2 : (F i0).card = 2 := by
    have hsplit := sum_erase_add Finset.univ (fun j : Fin 17 => (F j).card) (mem_univ i0)
    have h16 : ∑ j ∈ Finset.univ.erase i0, (F j).card = 16 := by
      rw [sum_congr rfl fun j hj => hother_eq1 j (mem_erase.mp hj).1]; simp
    omega
  set W : Finset V := (Finset.univ.erase i0).biUnion F
  set R2 : Finset V := F i0
  have hW_card : W.card = 16 := by
    rw [card_biUnion (fun i _ j _ hij => hF_disj i j hij),
        sum_congr rfl fun j hj => hother_eq1 j (mem_erase.mp hj).1]; simp
  have hW_nbr_S : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S := fun w hw u hu => by
    obtain ⟨i, hi, hwi⟩ := mem_biUnion.mp hw
    obtain ⟨⟨hwz, hwS⟩, hfw⟩ := (mem_filter.mp hwi).2
    obtain ⟨huz, huN⟩ := mem_erase.mp hu
    have hwu : G.Adj w u := (G.mem_neighborFinset w u).mp huN
    by_contra huS
    have hfu : f ⟨u, huz, huS⟩ = i := (hno ⟨w, hwz, hwS⟩ ⟨u, huz, huS⟩ hwu).symm.trans hfw
    have huFi : u ∈ F i := mem_filter.mpr ⟨mem_univ u, ⟨huz, huS⟩, hfu⟩
    have h1 : (F i).card = 1 := hother_eq1 i (mem_erase.mp hi).1
    obtain ⟨x, hx⟩ := card_eq_one.mp h1
    have hwx : w = x := mem_singleton.mp (hx ▸ hwi)
    have hux : u = x := mem_singleton.mp (hx ▸ huFi)
    exact hwu.ne (hwx.trans hux.symm)
  have hW_not_z : z ∉ W := fun h => by
    obtain ⟨_, _, hwi⟩ := mem_biUnion.mp h; exact (mem_filter.mp hwi).2.1.1 rfl
  have hR2_not_z : z ∉ R2 := fun h => (mem_filter.mp h).2.1.1 rfl
  have hV_part : ∀ v : V, v = z ∨ v ∈ S ∨ v ∈ W ∨ v ∈ R2 := fun v => by
    by_cases hvz : v = z
    · exact Or.inl hvz
    · by_cases hvS : v ∈ S
      · exact Or.inr (Or.inl hvS)
      · have hmem : v ∈ Finset.univ.biUnion F := by
          rw [hF_biUnion]; exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvz, mem_univ v⟩, hvS⟩
        obtain ⟨i, _, hvi⟩ := mem_biUnion.mp hmem
        by_cases hi : i = i0
        · subst hi; exact Or.inr (Or.inr (Or.inr hvi))
        · exact Or.inr (Or.inr (Or.inl (mem_biUnion.mpr ⟨i, mem_erase.mpr ⟨hi, mem_univ i⟩, hvi⟩)))
  have hex_b1 : ∃ b1 ∈ W, ¬ G.Adj b1 z := by
    by_contra hall; push Not at hall
    have hsub : W ⊆ G.neighborFinset z := fun w hw => (G.mem_neighborFinset z w).mpr (hall w hw).symm
    have := card_le_card hsub; rw [G.card_neighborFinset_eq_degree] at this; omega
  obtain ⟨b1, hb1W, hb1_notz⟩ := hex_b1
  set N1 : Finset V := G.neighborFinset b1
  have hN1_sub_S : N1 ⊆ S := fun u hu =>
    hW_nbr_S b1 hb1W (mem_erase.mpr ⟨fun h => hb1_notz (h ▸ (G.mem_neighborFinset b1 u).mp hu), hu⟩)
  have hN1_ge13 : 13 ≤ N1.card := by rw [G.card_neighborFinset_eq_degree]; exact hrest b1 (fun h => hW_not_z (h ▸ hb1W))
  have hSN1_le3 : (S \ N1).card ≤ 3 := by rw [card_sdiff, inter_eq_left.mpr hN1_sub_S]; omega
  obtain ⟨u1, u2, hu12, hR2_eq⟩ := Finset.card_eq_two.mp hi0_eq2
  have hu_nbr_N1 : ∀ u ∈ R2, N1.card - 5 ≤ (G.neighborFinset u ∩ N1).card := fun u hu => by
    have hu_sub : G.neighborFinset u ⊆ S ∪ insert z (R2.erase u) := fun v hv => by
      have huv : G.Adj u v := (G.mem_neighborFinset u v).mp hv
      by_cases hvS : v ∈ S
      · exact mem_union_left _ hvS
      · refine mem_union_right _ ?_
        by_cases hvz : v = z
        · rw [hvz]; exact mem_insert_self z _
        · refine mem_insert_of_mem (mem_erase.mpr ⟨huv.ne.symm, ?_⟩)
          obtain ⟨⟨huz, huS⟩, hfu⟩ := (mem_filter.mp hu).2
          exact mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvS⟩, (hno ⟨u, huz, huS⟩ ⟨v, hvz, hvS⟩ huv).symm.trans hfu⟩
    have hdeg : 13 ≤ (G.neighborFinset u).card := by
      rw [G.card_neighborFinset_eq_degree]; exact hrest u (fun h => hR2_not_z (h ▸ hu))
    have hS_cnt : 11 ≤ (G.neighborFinset u ∩ S).card := by
      have hsub2 : G.neighborFinset u ⊆ (G.neighborFinset u ∩ S) ∪ insert z (R2.erase u) := fun v hv => by
        rcases mem_union.mp (hu_sub hv) with hvS | h2
        · exact mem_union_left _ (mem_inter.mpr ⟨hv, hvS⟩)
        · exact mem_union_right _ h2
      have h1 := card_le_card hsub2
      have h2 := card_union_le (G.neighborFinset u ∩ S) (insert z (R2.erase u))
      have h3 := card_insert_le z (R2.erase u)
      have h4 : (R2.erase u).card = 1 := by rw [card_erase_of_mem hu]; omega
      omega
    have hsub3 : G.neighborFinset u ∩ S ⊆ (G.neighborFinset u ∩ N1) ∪ (S \ N1) := fun v hv => by
      have ⟨hvN, hvS⟩ := mem_inter.mp hv
      by_cases hvN1 : v ∈ N1
      · exact mem_union_left _ (mem_inter.mpr ⟨hvN, hvN1⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hvS, hvN1⟩)
    have h1 := card_le_card hsub3; have h2 := card_union_le (G.neighborFinset u ∩ N1) (S \ N1)
    have hN1_le16 : N1.card ≤ 16 := by rw [← hScard]; exact card_le_card hN1_sub_S
    have h3 : (S \ N1).card = 16 - N1.card := by rw [card_sdiff, inter_eq_left.mpr hN1_sub_S]; omega
    omega
  have hex_v12 : ∃ v12 ∈ N1, G.Adj u1 v12 ∧ G.Adj u2 v12 := by
    have h1 := hu_nbr_N1 u1 (hR2_eq ▸ mem_insert_self u1 {u2})
    have h2 := hu_nbr_N1 u2 (hR2_eq ▸ mem_insert_of_mem (mem_singleton_self u2))
    have hun : (G.neighborFinset u1 ∩ N1) ∪ (G.neighborFinset u2 ∩ N1) ⊆ N1 :=
      union_subset inter_subset_right inter_subset_right
    have hcap := card_union_add_card_inter (G.neighborFinset u1 ∩ N1) (G.neighborFinset u2 ∩ N1)
    have hle := card_le_card hun
    obtain ⟨v12, hv12⟩ := card_pos.mp (by omega : 0 < ((G.neighborFinset u1 ∩ N1) ∩ (G.neighborFinset u2 ∩ N1)).card)
    have ⟨ha, hb⟩ := mem_inter.mp hv12
    exact ⟨v12, (mem_inter.mp ha).2, (G.mem_neighborFinset u1 v12).mp (mem_inter.mp ha).1,
      (G.mem_neighborFinset u2 v12).mp (mem_inter.mp hb).1⟩
  obtain ⟨v12, hv12_N1, hv12_u1, hv12_u2⟩ := hex_v12
  set Bad := (S \ N1).filter (fun r => (G.neighborFinset r ∩ N1).Nonempty)
  set NoN1 := (S \ N1) \ Bad
  have hBad_NoN1 : Bad.card + NoN1.card = (S \ N1).card := by
    rw [← card_union_of_disjoint disjoint_sdiff, union_sdiff_of_subset (filter_subset _ _)]
  let φ : V → V := fun r => if h : (G.neighborFinset r ∩ N1).Nonempty then h.choose else v12
  have hφ_mem : ∀ r ∈ Bad, φ r ∈ N1 ∧ G.Adj r (φ r) := fun r hr => by
    have hne := (mem_filter.mp hr).2
    dsimp only [φ]; rw [dif_pos hne]
    exact ⟨(mem_inter.mp hne.choose_spec).2, (G.mem_neighborFinset r _).mp (mem_inter.mp hne.choose_spec).1⟩
  set U0 : Finset V := insert v12 (Bad.image φ)
  have hU0_sub : U0 ⊆ N1 := insert_subset hv12_N1 (by
    intro x hx; obtain ⟨r, hr, rfl⟩ := mem_image.mp hx; exact (hφ_mem r hr).1)
  have hU0_le4 : U0.card ≤ 4 := by
    have h1 : U0.card ≤ (Bad.image φ).card + 1 := card_insert_le v12 (Bad.image φ)
    have h2 := card_image_le (f := φ) (s := Bad)
    have h3 : Bad.card ≤ (S \ N1).card := card_le_card (filter_subset _ _)
    omega
  obtain ⟨Uext, hUext_sub, hUext_card⟩ := Finset.exists_subset_card_eq
    (show 5 - U0.card ≤ (N1 \ U0).card by rw [card_sdiff, inter_eq_left.mpr hU0_sub]; omega)
  set U : Finset V := U0 ∪ Uext
  have hU_disj : Disjoint U0 Uext := Disjoint.mono_right hUext_sub disjoint_sdiff
  have hU_card : U.card = 5 := by rw [card_union_of_disjoint hU_disj, hUext_card]; omega
  have hU_sub_N1 : U ⊆ N1 := union_subset hU0_sub (hUext_sub.trans sdiff_subset)
  have hU_sub_S : U ⊆ S := hU_sub_N1.trans hN1_sub_S
  have hW_dom_U : ∀ w ∈ W, ∃ u ∈ U, G.Adj u w := fun w hw => by
    by_contra hno; push Not at hno
    have hsub : (G.neighborFinset w).erase z ⊆ S \ U := fun u hu =>
      mem_sdiff.mpr ⟨hW_nbr_S w hw hu, fun huU => hno u huU ((G.mem_neighborFinset w u).mp (mem_erase.mp hu).2).symm⟩
    have hle := card_le_card hsub
    rw [card_sdiff, inter_eq_left.mpr hU_sub_S] at hle
    have hdw := hrest w (fun h => hW_not_z (h ▸ hw))
    rw [← G.card_neighborFinset_eq_degree] at hdw
    by_cases hz : z ∈ G.neighborFinset w
    · have := card_erase_of_mem hz; omega
    · rw [erase_eq_of_notMem hz] at hle; omega
  have hNoN1_W : ∀ r ∈ NoN1, 8 ≤ (G.neighborFinset r ∩ W).card := fun r hr => by
    have hr_SN1 : r ∈ S \ N1 := (mem_sdiff.mp hr).1
    have hr_S : r ∈ S := (mem_sdiff.mp hr_SN1).1
    have hr_no_N1 : Disjoint (G.neighborFinset r) N1 := Finset.disjoint_left.mpr fun x hxr hxN1 =>
      (mem_sdiff.mp hr).2 (mem_filter.mpr ⟨hr_SN1, ⟨x, mem_inter.mpr ⟨hxr, hxN1⟩⟩⟩)
    have hsub : G.neighborFinset r ⊆ (G.neighborFinset r ∩ W) ∪ insert z (R2 ∪ (S \ N1).erase r) := fun x hx => by
      have hrx : G.Adj r x := (G.mem_neighborFinset r x).mp hx
      rcases hV_part x with rfl | hxS | hxW | hxR2
      · exact mem_union_right _ (mem_insert_self x _)
      · refine mem_union_right _ (mem_insert_of_mem (mem_union_right _ (mem_erase.mpr ⟨hrx.ne.symm, mem_sdiff.mpr ⟨hxS, ?_⟩⟩)))
        exact Finset.disjoint_left.mp hr_no_N1 hx
      · exact mem_union_left _ (mem_inter.mpr ⟨hx, hxW⟩)
      · exact mem_union_right _ (mem_insert_of_mem (mem_union_left _ hxR2))
    have hdeg : 13 ≤ (G.neighborFinset r).card := by
      rw [G.card_neighborFinset_eq_degree]; exact hrest r (fun h => hzS (h ▸ hr_S))
    have h1 := card_le_card hsub
    have h2 := card_union_le (G.neighborFinset r ∩ W) (insert z (R2 ∪ (S \ N1).erase r))
    have h3 := card_insert_le z (R2 ∪ (S \ N1).erase r)
    have h4 := card_union_le R2 ((S \ N1).erase r)
    have h5 : ((S \ N1).erase r).card = (S \ N1).card - 1 := card_erase_of_mem hr_SN1
    omega
  have hex_Wadd : ∃ Wadd : Finset V, Wadd ⊆ W ∧ Wadd.card ≤ 2 ∧ ∀ r ∈ NoN1, ∃ w ∈ Wadd, G.Adj w r := by
    have hle3 : NoN1.card ≤ 3 := by omega
    by_cases h0 : NoN1.card = 0
    · exact ⟨∅, empty_subset W, by simp, fun r hr => absurd (card_pos.mpr ⟨r, hr⟩) (by omega)⟩
    · by_cases h1 : NoN1.card = 1
      · obtain ⟨r1, hr1_eq⟩ := card_eq_one.mp h1
        have hr1 : r1 ∈ NoN1 := hr1_eq ▸ mem_singleton_self r1
        obtain ⟨w1, hw1⟩ := card_pos.mp (by have := hNoN1_W r1 hr1; omega : 0 < (G.neighborFinset r1 ∩ W).card)
        exact ⟨{w1}, singleton_subset_iff.mpr (mem_inter.mp hw1).2, by simp, fun r hr => by
          rw [hr1_eq] at hr; rw [mem_singleton.mp hr]
          exact ⟨w1, mem_singleton_self w1, ((G.mem_neighborFinset r1 w1).mp (mem_inter.mp hw1).1).symm⟩⟩
      · obtain ⟨r1, hr1⟩ := card_pos.mp (by omega : 0 < NoN1.card)
        obtain ⟨r2, hr2_er⟩ := card_pos.mp (by rw [card_erase_of_mem hr1]; omega : 0 < (NoN1.erase r1).card)
        have hr2 : r2 ∈ NoN1 := mem_of_mem_erase hr2_er
        by_cases h2 : NoN1.card = 2
        · have hNoN1_eq : NoN1 = {r1, r2} := by
            refine (eq_of_subset_of_card_le ?_ (by rw [card_pair (mem_erase.mp hr2_er).1.symm]; omega)).symm
            exact insert_subset hr1 (singleton_subset_iff.mpr hr2)
          obtain ⟨w1, hw1⟩ := card_pos.mp (by have := hNoN1_W r1 hr1; omega : 0 < (G.neighborFinset r1 ∩ W).card)
          obtain ⟨w2, hw2⟩ := card_pos.mp (by have := hNoN1_W r2 hr2; omega : 0 < (G.neighborFinset r2 ∩ W).card)
          refine ⟨{w1, w2}, insert_subset (mem_inter.mp hw1).2 (singleton_subset_iff.mpr (mem_inter.mp hw2).2),
            (card_insert_le _ _).trans (by simp), fun r hr => ?_⟩
          rw [hNoN1_eq] at hr; rcases mem_insert.mp hr with hr1' | hr'
          · rw [hr1']; exact ⟨w1, mem_insert_self _ _, ((G.mem_neighborFinset r1 w1).mp (mem_inter.mp hw1).1).symm⟩
          · rw [mem_singleton.mp hr']
            exact ⟨w2, mem_insert_of_mem (mem_singleton_self _), ((G.mem_neighborFinset r2 w2).mp (mem_inter.mp hw2).1).symm⟩
        · have h3 : NoN1.card = 3 := by omega
          have hsub12 : ({r1, r2} : Finset V) ⊆ NoN1 := insert_subset hr1 (singleton_subset_iff.mpr hr2)
          obtain ⟨r3, hr3_sd⟩ := card_pos.mp (show 0 < (NoN1 \ {r1, r2}).card by
            rw [card_sdiff, inter_eq_left.mpr hsub12, card_pair (mem_erase.mp hr2_er).1.symm]; omega)
          have hr3 : r3 ∈ NoN1 := (mem_sdiff.mp hr3_sd).1
          have hNoN1_eq : NoN1 = {r1, r2, r3} := by
            have h3ne1 : r3 ≠ r1 := fun h => (mem_sdiff.mp hr3_sd).2 (by rw [h]; exact mem_insert_self r1 _)
            have h3ne2 : r3 ≠ r2 := fun h => (mem_sdiff.mp hr3_sd).2 (by rw [h]; exact mem_insert_of_mem (mem_singleton_self r2))
            refine (eq_of_subset_of_card_le ?_ ?_).symm
            · exact insert_subset hr1 (insert_subset hr2 (singleton_subset_iff.mpr hr3))
            · rw [card_insert_of_notMem (by simp [Ne.symm (mem_erase.mp hr2_er).1, h3ne1.symm]),
                  card_pair h3ne2.symm]; omega
          set A1 := G.neighborFinset r1 ∩ W
          set A2 := G.neighborFinset r2 ∩ W
          set A3 := G.neighborFinset r3 ∩ W
          have hA1 : 8 ≤ A1.card := hNoN1_W r1 hr1
          have hA2 : 8 ≤ A2.card := hNoN1_W r2 hr2
          have hA3 : 8 ≤ A3.card := hNoN1_W r3 hr3
          have hpair : (A1 ∩ A2).Nonempty ∨ (A1 ∩ A3).Nonempty ∨ (A2 ∩ A3).Nonempty := by
            by_contra hno; push Not at hno
            obtain ⟨h12, h13, h23⟩ := hno
            have hd12 : Disjoint A1 A2 := Finset.disjoint_iff_inter_eq_empty.mpr h12
            have hd13 : Disjoint A1 A3 := Finset.disjoint_iff_inter_eq_empty.mpr h13
            have hd23 : Disjoint A2 A3 := Finset.disjoint_iff_inter_eq_empty.mpr h23
            have hsub : A1 ∪ (A2 ∪ A3) ⊆ W := union_subset inter_subset_right (union_subset inter_subset_right inter_subset_right)
            have hle := card_le_card hsub
            rw [card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd12, hd13⟩), card_union_of_disjoint hd23] at hle
            omega
          rcases hpair with ⟨ws, hws⟩ | ⟨ws, hws⟩ | ⟨ws, hws⟩
          · obtain ⟨wt, hwt⟩ := card_pos.mp (by omega : 0 < A3.card)
            refine ⟨{ws, wt}, insert_subset (mem_inter.mp (mem_inter.mp hws).1).2 (singleton_subset_iff.mpr (mem_inter.mp hwt).2),
              (card_insert_le _ _).trans (by simp), fun r hr => ?_⟩
            rw [hNoN1_eq] at hr; rcases mem_insert.mp hr with hr1' | hr'
            · rw [hr1']; exact ⟨ws, mem_insert_self _ _, ((G.mem_neighborFinset r1 ws).mp (mem_inter.mp (mem_inter.mp hws).1).1).symm⟩
            · rcases mem_insert.mp hr' with hr2' | hr''
              · rw [hr2']; exact ⟨ws, mem_insert_self _ _, ((G.mem_neighborFinset r2 ws).mp (mem_inter.mp (mem_inter.mp hws).2).1).symm⟩
              · rw [mem_singleton.mp hr'']; exact ⟨wt, mem_insert_of_mem (mem_singleton_self _), ((G.mem_neighborFinset r3 wt).mp (mem_inter.mp hwt).1).symm⟩
          · obtain ⟨wt, hwt⟩ := card_pos.mp (by omega : 0 < A2.card)
            refine ⟨{ws, wt}, insert_subset (mem_inter.mp (mem_inter.mp hws).1).2 (singleton_subset_iff.mpr (mem_inter.mp hwt).2),
              (card_insert_le _ _).trans (by simp), fun r hr => ?_⟩
            rw [hNoN1_eq] at hr; rcases mem_insert.mp hr with hr1' | hr'
            · rw [hr1']; exact ⟨ws, mem_insert_self _ _, ((G.mem_neighborFinset r1 ws).mp (mem_inter.mp (mem_inter.mp hws).1).1).symm⟩
            · rcases mem_insert.mp hr' with hr2' | hr''
              · rw [hr2']; exact ⟨wt, mem_insert_of_mem (mem_singleton_self _), ((G.mem_neighborFinset r2 wt).mp (mem_inter.mp hwt).1).symm⟩
              · rw [mem_singleton.mp hr'']; exact ⟨ws, mem_insert_self _ _, ((G.mem_neighborFinset r3 ws).mp (mem_inter.mp (mem_inter.mp hws).2).1).symm⟩
          · obtain ⟨wt, hwt⟩ := card_pos.mp (by omega : 0 < A1.card)
            refine ⟨{ws, wt}, insert_subset (mem_inter.mp (mem_inter.mp hws).1).2 (singleton_subset_iff.mpr (mem_inter.mp hwt).2),
              (card_insert_le _ _).trans (by simp), fun r hr => ?_⟩
            rw [hNoN1_eq] at hr; rcases mem_insert.mp hr with hr1' | hr'
            · rw [hr1']; exact ⟨wt, mem_insert_of_mem (mem_singleton_self _), ((G.mem_neighborFinset r1 wt).mp (mem_inter.mp hwt).1).symm⟩
            · rcases mem_insert.mp hr' with hr2' | hr''
              · rw [hr2']; exact ⟨ws, mem_insert_self _ _, ((G.mem_neighborFinset r2 ws).mp (mem_inter.mp (mem_inter.mp hws).1).1).symm⟩
              · rw [mem_singleton.mp hr'']; exact ⟨ws, mem_insert_self _ _, ((G.mem_neighborFinset r3 ws).mp (mem_inter.mp (mem_inter.mp hws).2).1).symm⟩
  obtain ⟨Wadd, hWadd_sub, hWadd_le2, hWadd_dom⟩ := hex_Wadd
  set D1 : Finset V := insert b1 (U ∪ Wadd)
  have hD1_le8 : D1.card ≤ 8 := by
    have h1 : D1.card ≤ (U ∪ Wadd).card + 1 := card_insert_le b1 (U ∪ Wadd)
    have h2 := card_union_le U Wadd; omega
  have hD1_dom : ∀ v : V, v ≠ z → v ∈ D1 ∨ ∃ d ∈ D1, G.Adj d v := fun v hvz => by
    rcases hV_part v with rfl | hvS | hvW | hvR2
    · exact absurd rfl hvz
    · by_cases hvN1 : v ∈ N1
      · exact Or.inr ⟨b1, mem_insert_self _ _, (G.mem_neighborFinset b1 v).mp hvN1⟩
      · have hvSN1 : v ∈ S \ N1 := mem_sdiff.mpr ⟨hvS, hvN1⟩
        by_cases hvBad : v ∈ Bad
        · exact Or.inr ⟨φ v, mem_insert_of_mem (mem_union_left _ (mem_union_left _ (mem_insert_of_mem (mem_image_of_mem φ hvBad)))),
            (hφ_mem v hvBad).2.symm⟩
        · obtain ⟨w, hw, hwr⟩ := hWadd_dom v (mem_sdiff.mpr ⟨hvSN1, hvBad⟩)
          exact Or.inr ⟨w, mem_insert_of_mem (mem_union_right _ hw), hwr⟩
    · obtain ⟨u, huU, huw⟩ := hW_dom_U v hvW
      exact Or.inr ⟨u, mem_insert_of_mem (mem_union_left _ huU), huw⟩
    · rw [hR2_eq] at hvR2
      have hv12_D1 : v12 ∈ D1 := mem_insert_of_mem (mem_union_left _ (mem_union_left _ (mem_insert_self v12 _)))
      rcases mem_insert.mp hvR2 with hu1' | hv2
      · rw [hu1']; exact Or.inr ⟨v12, hv12_D1, hv12_u1.symm⟩
      · rw [mem_singleton.mp hv2]; exact Or.inr ⟨v12, hv12_D1, hv12_u2.symm⟩
  obtain ⟨y0, hy0z⟩ := exists_ne z
  obtain ⟨pz⟩ := hConn z y0
  have hex_yz : ∃ yz : V, G.Adj z yz := by
    cases pz with | nil => exact absurd rfl hy0z | @cons _ w _ hadj _ => exact ⟨w, hadj⟩
  obtain ⟨yz, hyz⟩ := hex_yz
  set D : Finset V := insert yz D1
  have hD_le9 : D.card ≤ 9 := (card_insert_le yz D1).trans (by omega)
  have hD_conn : (G.induce (D : Set V)).Connected := by
    have hb1D : b1 ∈ D := mem_insert_of_mem (mem_insert_self _ _)
    haveI : Nonempty (D : Set V) := ⟨⟨b1, hb1D⟩⟩
    have hreach_D1 : ∀ x : V, ∀ hx : x ∈ D1, (G.induce (D : Set V)).Reachable ⟨b1, hb1D⟩ ⟨x, mem_insert_of_mem hx⟩ := by
      intro x hx
      rcases mem_insert.mp hx with hxb1 | hxUW
      · have heq : (⟨x, mem_insert_of_mem hx⟩ : (D : Set V)) = ⟨b1, hb1D⟩ := Subtype.ext hxb1
        rw [heq]
      · rcases mem_union.mp hxUW with hxU | hxWadd
        · exact SimpleGraph.Adj.reachable ((G.mem_neighborFinset b1 x).mp (hU_sub_N1 hxU))
        · obtain ⟨u, huU, hux⟩ := hW_dom_U x (hWadd_sub hxWadd)
          have huD : u ∈ D := mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ huU))
          exact (@SimpleGraph.Adj.reachable _ (G.induce (D : Set V)) ⟨b1, hb1D⟩ ⟨u, huD⟩
            ((G.mem_neighborFinset b1 u).mp (hU_sub_N1 huU))).trans
            (@SimpleGraph.Adj.reachable _ (G.induce (D : Set V)) ⟨u, huD⟩ ⟨x, mem_insert_of_mem hx⟩ hux)
    have hreach_yz : (G.induce (D : Set V)).Reachable ⟨b1, hb1D⟩ ⟨yz, mem_insert_self _ _⟩ := by
      rcases hD1_dom yz hyz.ne.symm with hyzD1 | ⟨d, hdD1, hdyz⟩
      · exact hreach_D1 yz hyzD1
      · exact (hreach_D1 d hdD1).trans (SimpleGraph.Adj.reachable hdyz)
    refine SimpleGraph.Connected.mk fun a b => ?_
    have ha : (G.induce (D : Set V)).Reachable ⟨b1, hb1D⟩ a := by
      rcases mem_insert.mp a.2 with h1 | h2
      · have ha_eq : a = ⟨yz, mem_insert_self _ _⟩ := Subtype.ext h1; rw [ha_eq]; exact hreach_yz
      · exact hreach_D1 a.1 h2
    have hb : (G.induce (D : Set V)).Reachable ⟨b1, hb1D⟩ b := by
      rcases mem_insert.mp b.2 with h1 | h2
      · have hb_eq : b = ⟨yz, mem_insert_self _ _⟩ := Subtype.ext h1; rw [hb_eq]; exact hreach_yz
      · exact hreach_D1 b.1 h2
    exact ha.symm.trans hb
  have hD_dom : ∀ v : V, v ∉ D → ∃ d ∈ D, G.Adj d v := fun v hvD => by
    by_cases hvz : v = z
    · exact ⟨yz, mem_insert_self _ _, (hvz ▸ hyz).symm⟩
    · rcases hD1_dom v hvz with hvD1 | ⟨d, hdD1, hdv⟩
      · exact absurd (mem_insert_of_mem hvD1) hvD
      · exact ⟨d, mem_insert_of_mem hdD1, hdv⟩
  have hR_empty : (Finset.univ \ D).filter (fun v => ∀ w ∈ D, ¬ G.Adj w v) = ∅ := by
    rw [eq_empty_iff_forall_notMem]; intro v hv
    obtain ⟨d, hdD, hdv⟩ := hD_dom v (mem_sdiff.mp (mem_filter.mp hv).1).2
    exact (mem_filter.mp hv).2 d hdD hdv
  have habs := cds_absorption G hConn D ⟨yz, mem_insert_self _ _⟩ hD_conn
  have hR0 : ((Finset.univ \ D).filter (fun v => ∀ w ∈ D, ¬ G.Adj w v)).card = 0 := by rw [hR_empty, card_empty]
  have h26 : (26 : ℝ) ≤ ((Fintype.card V - D.card - ((Finset.univ \ D).filter (fun v => ∀ w ∈ D, ¬ G.Adj w v)).card : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 26 ≤ Fintype.card V - D.card - ((Finset.univ \ D).filter (fun v => ∀ w ∈ D, ¬ G.Adj w v)).card)
  linarith

end WOWII190
