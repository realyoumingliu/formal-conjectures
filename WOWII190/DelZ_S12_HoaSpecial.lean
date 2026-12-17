import WOWII190.DelZ_Absorption_Split

/-!
# `DelZ_S12_HoaSpecial.lean` — Special Hoa-window closures for `s = 12` (0 sorry)
Closes the 4 remaining `(Δ, a)` cells at `s = 12`:
1. `delZ_hoa_branchII_12_a3`: Branch II (`∀ w ∈ W, G.Adj w z`) for `(12, 8, 3)` AND `(12, 9, 3)`.
2. `delZ_hoa_branchI_12_9_2`: Branch I for `(12, 9, 2)` (`728 < 880` + any 3-subset dominates `W`).
3. `delZ_hoa_branchI_12_8_3`: Branch I for `(12, 8, 3)` (`350 < 495` + `6 + 28 = 34 < 55`).
-/

namespace WOWII190
open SimpleGraph Finset Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem delZ_hoa_branchII_12_a3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {Δ : ℕ} (hΔ89 : Δ = 8 ∨ Δ = 9)
    (hrest : ∀ v : V, v ≠ z → 12 ≤ G.degree v)
    (hn : Fintype.card V = 24 + Δ)
    (W S_W : Finset V) (hW_ne : W.Nonempty) (hdisj : Disjoint W S_W)
    (hzW : z ∉ W) (hzSW : z ∉ S_W)
    (hW_nbr : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W)
    (hW_lb : 15 ≤ W.card + Δ) (hSW_eq : S_W.card = 14)
    (hW_all_z : ∀ w ∈ W, G.Adj w z) :
    (24 : ℝ) ≤ Ls G := by
  obtain ⟨w₀, hw₀W⟩ := hW_ne
  let T := (Finset.univ.erase z) \ (W ∪ S_W)
  let Nw := (G.neighborFinset w₀).erase z
  let M := S_W \ Nw
  have hNw_sub : Nw ⊆ S_W := hW_nbr w₀ hw₀W
  have hNw_card : 11 ≤ Nw.card := by
    have hz_in : z ∈ G.neighborFinset w₀ := (G.mem_neighborFinset w₀ z).mpr (hW_all_z w₀ hw₀W)
    have hdeg := hrest w₀ (fun h => hzW (h ▸ hw₀W)); rw [← G.card_neighborFinset_eq_degree] at hdeg
    dsimp only [Nw]; rw [card_erase_of_mem hz_in]; omega
  have hM_card : M.card = S_W.card - Nw.card := by dsimp only [M]; rw [card_sdiff, inter_eq_left.mpr hNw_sub]
  have hM_le3 : M.card ≤ 3 := by omega
  have hz_not_WSW : z ∉ W ∪ S_W := fun h => (mem_union.mp h).elim hzW hzSW
  have hWSW_sub : W ∪ S_W ⊆ Finset.univ.erase z := fun x hx => mem_erase.mpr ⟨fun h => hz_not_WSW (h ▸ hx), mem_univ x⟩
  have hT_card_eq : T.card = 23 + Δ - (W.card + 14) := by
    dsimp only [T]
    rw [card_sdiff, inter_eq_left.mpr hWSW_sub, card_erase_of_mem (mem_univ z), card_univ, card_union_of_disjoint hdisj]; omega
  have hT_le : T.card ≤ 2 * Δ - 6 := by omega
  have hT_no_W : ∀ x ∈ T, ∀ w ∈ W, ¬ G.Adj x w := fun x hxT w hwW hxw => by
    have hxz : x ≠ z := (mem_erase.mp (mem_sdiff.mp hxT).1).1
    exact (mem_sdiff.mp hxT).2 (mem_union_right _ (hW_nbr w hwW (mem_erase.mpr ⟨hxz, (G.mem_neighborFinset w x).mpr hxw.symm⟩)))
  have hW_hit_4 : ∀ U : Finset V, U ⊆ S_W → 4 ≤ U.card → ∀ w ∈ W, ∃ u ∈ U, G.Adj u w := fun U hUsub hU4 w hwW => by
    by_contra hno; push Not at hno
    have hsub : (G.neighborFinset w).erase z ⊆ S_W \ U := fun u hu =>
      mem_sdiff.mpr ⟨hW_nbr w hwW hu, fun huU => hno u huU ((G.mem_neighborFinset w u).mp (mem_erase.mp hu).2).symm⟩
    have hle := card_le_card hsub; rw [card_sdiff, inter_eq_left.mpr hUsub] at hle
    have hz_in : z ∈ G.neighborFinset w := (G.mem_neighborFinset w z).mpr (hW_all_z w hwW)
    have hdw := hrest w (fun h => hzW (h ▸ hwW)); rw [← G.card_neighborFinset_eq_degree] at hdw
    rw [card_erase_of_mem hz_in] at hle; omega
  by_cases hall : ∀ x ∈ T, (Nw \ G.neighborFinset x).card ≤ Δ - 2
  · let Pu := Nw.powersetCard 4
    let RT (U : Finset V) := T.filter (fun x => ∀ u ∈ U, ¬ G.Adj u x)
    have hsum_eq : ∑ U ∈ Pu, (RT U).card = ∑ x ∈ T, ((Nw \ G.neighborFinset x).powersetCard 4).card := by
      have h1 : ∀ U ∈ Pu, (RT U).card = ∑ x ∈ T, if U ⊆ Nw \ G.neighborFinset x then 1 else 0 := fun U hU => by
        have hUsub := (mem_powersetCard.mp hU).1
        rw [card_filter]; refine sum_congr rfl fun x _ => ?_
        have hiff : (∀ u ∈ U, ¬ G.Adj u x) ↔ U ⊆ Nw \ G.neighborFinset x :=
          ⟨fun h u hu => mem_sdiff.mpr ⟨hUsub hu, fun hxu => h u hu ((G.mem_neighborFinset x u).mp hxu).symm⟩,
           fun h u hu hux => (mem_sdiff.mp (h hu)).2 ((G.mem_neighborFinset x u).mpr hux.symm)⟩
        simp [hiff]
      rw [sum_congr rfl h1, sum_comm]; refine sum_congr rfl fun x _ => ?_
      have h2 : (Nw \ G.neighborFinset x).powersetCard 4 = Pu.filter (fun U => U ⊆ Nw \ G.neighborFinset x) := by
        ext U; simp only [Pu, mem_powersetCard, mem_filter]
        exact ⟨fun ⟨hs, hc⟩ => ⟨⟨hs.trans sdiff_subset, hc⟩, hs⟩, fun ⟨⟨_, hc⟩, hs⟩ => ⟨hs, hc⟩⟩
      rw [h2, card_filter]
    have hineq : (2 * Δ - 6) * Nat.choose (Δ - 2) 4 < (Δ - 7) * Nat.choose Nw.card 4 := by
      have h11 : Nat.choose 11 4 ≤ Nat.choose Nw.card 4 := Nat.choose_le_choose 4 hNw_card
      rcases hΔ89 with rfl | rfl
      · exact (show 10 * Nat.choose 6 4 < 1 * Nat.choose 11 4 by decide).trans_le (Nat.mul_le_mul_left 1 h11)
      · exact (show 12 * Nat.choose 7 4 < 2 * Nat.choose 11 4 by decide).trans_le (Nat.mul_le_mul_left 2 h11)
    have hexU : ∃ U ∈ Pu, (RT U).card < Δ - 7 := by
      by_contra hno; push Not at hno
      have hge : (Δ - 7) * Pu.card ≤ ∑ U ∈ Pu, (RT U).card := by
        calc (Δ - 7) * Pu.card = ∑ _U ∈ Pu, (Δ - 7) := by simp [mul_comm]
          _ ≤ ∑ U ∈ Pu, (RT U).card := sum_le_sum hno
      have hle1 : ∑ x ∈ T, ((Nw \ G.neighborFinset x).powersetCard 4).card ≤ T.card * Nat.choose (Δ - 2) 4 := by
        calc ∑ x ∈ T, ((Nw \ G.neighborFinset x).powersetCard 4).card
            = ∑ x ∈ T, Nat.choose (Nw \ G.neighborFinset x).card 4 := sum_congr rfl fun x _ => card_powersetCard 4 _
          _ ≤ ∑ _x ∈ T, Nat.choose (Δ - 2) 4 := sum_le_sum fun x hx => Nat.choose_le_choose 4 (hall x hx)
          _ = T.card * Nat.choose (Δ - 2) 4 := by simp
      have hle2 : T.card * Nat.choose (Δ - 2) 4 ≤ (2 * Δ - 6) * Nat.choose (Δ - 2) 4 := Nat.mul_le_mul_right _ hT_le
      have hPu : Pu.card = Nat.choose Nw.card 4 := card_powersetCard 4 Nw
      rw [hPu, hsum_eq] at hge
      omega
    obtain ⟨U, hUPu, hRT_lt⟩ := hexU
    obtain ⟨hUsub, hUc⟩ := mem_powersetCard.mp hUPu
    let D := insert w₀ U
    have hD_card : D.card ≤ 5 := by dsimp only [D]; have := card_insert_le w₀ U; omega
    have hD_conn : (G.induce (D : Set V)).Connected :=
      connected_insert_star G w₀ U fun u hu => (G.mem_neighborFinset w₀ u).mp (mem_erase.mp (hUsub hu)).2
    let R := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
    have hR_sub : R ⊆ M ∪ RT U := fun v hv => by
      have hvno := (mem_filter.mp hv).2
      by_cases hvz : v = z
      · exfalso; exact hvno w₀ (mem_insert_self _ _) (hvz ▸ hW_all_z w₀ hw₀W)
      · by_cases hvW : v ∈ W
        · exfalso; obtain ⟨u, huU, huv⟩ := hW_hit_4 U (hUsub.trans hNw_sub) (by omega) v hvW
          exact hvno u (mem_insert_of_mem huU) huv
        · by_cases hvSW : v ∈ S_W
          · by_cases hvNw : v ∈ Nw
            · exfalso; exact hvno w₀ (mem_insert_self _ _) ((G.mem_neighborFinset w₀ v).mp (mem_erase.mp hvNw).2)
            · exact mem_union_left _ (mem_sdiff.mpr ⟨hvSW, hvNw⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvz, mem_univ v⟩,
              fun h => (mem_union.mp h).elim hvW hvSW⟩, fun u hu => hvno u (mem_insert_of_mem hu)⟩)
    have hR_card : R.card ≤ M.card + (RT U).card := (card_le_card hR_sub).trans (card_union_le _ _)
    have habs := cds_absorption G hConn D ⟨w₀, mem_insert_self _ _⟩ hD_conn
    have h24 : 24 ≤ Fintype.card V - D.card - R.card := by omega
    exact (show (24 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h24).trans habs
  · push Not at hall
    obtain ⟨x₀, hx₀T, hx₀_miss⟩ := hall
    have hx₀z : x₀ ≠ z := (mem_erase.mp (mem_sdiff.mp hx₀T).1).1
    have hTM_disj : Disjoint T M := Finset.disjoint_left.mpr fun x hxT hxM =>
      (mem_sdiff.mp hxT).2 (mem_union_right _ (mem_sdiff.mp hxM).1)
    have hTM_card : (T ∪ M).card = T.card + M.card := card_union_of_disjoint hTM_disj
    have hNb_le : Nw.card ≤ S_W.card := card_le_card hNw_sub
    have hmiss_eq : (Nw \ G.neighborFinset x₀).card = Nw.card - (Nw ∩ G.neighborFinset x₀).card := by rw [card_sdiff, inter_comm]
    have hNwx_le : (Nw ∩ G.neighborFinset x₀).card ≤ Nw.card := card_le_card inter_subset_left
    let Cov := insert x₀ (G.neighborFinset x₀ ∩ (T ∪ M))
    have hCov_sub : Cov ⊆ T ∪ M := insert_subset (mem_union_left _ hx₀T) inter_subset_right
    have hCov_card : Cov.card = (G.neighborFinset x₀ ∩ (T ∪ M)).card + 1 :=
      card_insert_of_notMem fun h => G.loopless.irrefl x₀ ((G.mem_neighborFinset x₀ x₀).mp (mem_inter.mp h).1)
    by_cases hx₀_adjz : G.Adj x₀ z
    · let D : Finset V := {x₀, z, w₀}
      have hD_card : D.card ≤ 3 := by
        dsimp only [D]; have h1 := card_insert_le x₀ ({z, w₀} : Finset V); have h2 := card_insert_le z ({w₀} : Finset V); simp at h2; omega
      have hD_conn : (G.induce (D : Set V)).Connected :=
        connected_insert_of_adj G {z, w₀} (connected_insert_star G z {w₀} fun v hv => by rw [mem_singleton.mp hv]; exact (hW_all_z w₀ hw₀W).symm)
          x₀ z (mem_insert_self _ _) hx₀_adjz.symm
      have hsub_nx : G.neighborFinset x₀ ⊆ insert z ((Nw ∩ G.neighborFinset x₀) ∪ (G.neighborFinset x₀ ∩ (T ∪ M))) := fun v hv => by
        have hxv := (G.mem_neighborFinset x₀ v).mp hv
        by_cases hvz : v = z
        · exact hvz ▸ mem_insert_self _ _
        · refine mem_insert_of_mem ?_
          by_cases hvNw : v ∈ Nw
          · exact mem_union_left _ (mem_inter.mpr ⟨hvNw, hv⟩)
          · refine mem_union_right _ (mem_inter.mpr ⟨hv, ?_⟩)
            by_cases hvSW : v ∈ S_W
            · exact mem_union_right _ (mem_sdiff.mpr ⟨hvSW, hvNw⟩)
            · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvz, mem_univ v⟩, fun h => (mem_union.mp h).elim (fun hW => hT_no_W x₀ hx₀T v hW hxv) hvSW⟩)
      have h1 := (card_le_card hsub_nx).trans ((card_insert_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) 1))
      have hdeg := hrest x₀ hx₀z; rw [← G.card_neighborFinset_eq_degree] at hdeg
      let R := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
      have hR_sub : R ⊆ (T ∪ M) \ Cov := fun v hv => by
        have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
        refine mem_sdiff.mpr ⟨?_, fun hvCov => ?_⟩
        · by_cases hvz : v = z
          · exfalso; exact hvnotD (hvz ▸ mem_insert_of_mem (mem_insert_self _ _))
          · by_cases hvW : v ∈ W
            · exfalso; exact hvno z (mem_insert_of_mem (mem_insert_self _ _)) (hW_all_z v hvW).symm
            · by_cases hvSW : v ∈ S_W
              · by_cases hvNw : v ∈ Nw
                · exfalso; exact hvno w₀ (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))) ((G.mem_neighborFinset w₀ v).mp (mem_erase.mp hvNw).2)
                · exact mem_union_right _ (mem_sdiff.mpr ⟨hvSW, hvNw⟩)
              · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvz, mem_univ v⟩, fun h => (mem_union.mp h).elim hvW hvSW⟩)
        · rcases mem_insert.mp hvCov with hvx | hvN
          · exact hvnotD (hvx ▸ mem_insert_self _ _)
          · exact hvno x₀ (mem_insert_self _ _) ((G.mem_neighborFinset x₀ v).mp (mem_inter.mp hvN).1)
      have hR_card : R.card ≤ (T ∪ M).card - Cov.card := by have := card_le_card hR_sub; rwa [card_sdiff, inter_eq_left.mpr hCov_sub] at this
      have habs := cds_absorption G hConn D ⟨x₀, mem_insert_self _ _⟩ hD_conn
      have h24 : 24 ≤ Fintype.card V - D.card - R.card := by omega
      exact (show (24 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h24).trans habs
    · by_cases hx₀_pos : 0 < (Nw ∩ G.neighborFinset x₀).card
      · obtain ⟨u₀, hu₀⟩ := card_pos.mp hx₀_pos
        have hu₀Nw : u₀ ∈ Nw := (mem_inter.mp hu₀).1
        have hx₀u₀ : G.Adj x₀ u₀ := (G.mem_neighborFinset x₀ u₀).mp (mem_inter.mp hu₀).2
        have hw₀u₀ : G.Adj w₀ u₀ := (G.mem_neighborFinset w₀ u₀).mp (mem_erase.mp hu₀Nw).2
        let D : Finset V := {x₀, u₀, w₀, z}
        have hD_card : D.card ≤ 4 := by
          dsimp only [D]
          have h1 := card_insert_le x₀ ({u₀, w₀, z} : Finset V); have h2 := card_insert_le u₀ ({w₀, z} : Finset V)
          have h3 := card_insert_le w₀ ({z} : Finset V); simp at h3; omega
        have hD_conn : (G.induce (D : Set V)).Connected :=
          connected_insert_of_adj G {u₀, w₀, z}
            (connected_insert_of_adj G {w₀, z}
              (connected_insert_star G w₀ {z} fun v hv => by rw [mem_singleton.mp hv]; exact hW_all_z w₀ hw₀W)
              u₀ w₀ (mem_insert_self _ _) hw₀u₀)
            x₀ u₀ (mem_insert_self _ _) hx₀u₀.symm
        have hsub_nx : G.neighborFinset x₀ ⊆ (Nw ∩ G.neighborFinset x₀) ∪ (G.neighborFinset x₀ ∩ (T ∪ M)) := fun v hv => by
          have hxv := (G.mem_neighborFinset x₀ v).mp hv
          by_cases hvz : v = z
          · exact absurd (hvz ▸ hxv) hx₀_adjz
          · by_cases hvNw : v ∈ Nw
            · exact mem_union_left _ (mem_inter.mpr ⟨hvNw, hv⟩)
            · refine mem_union_right _ (mem_inter.mpr ⟨hv, ?_⟩)
              by_cases hvSW : v ∈ S_W
              · exact mem_union_right _ (mem_sdiff.mpr ⟨hvSW, hvNw⟩)
              · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvz, mem_univ v⟩, fun h => (mem_union.mp h).elim (fun hW => hT_no_W x₀ hx₀T v hW hxv) hvSW⟩)
        have h1 := (card_le_card hsub_nx).trans (card_union_le _ _)
        have hdeg := hrest x₀ hx₀z; rw [← G.card_neighborFinset_eq_degree] at hdeg
        let R := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
        have hR_sub : R ⊆ (T ∪ M) \ Cov := fun v hv => by
          have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
          refine mem_sdiff.mpr ⟨?_, fun hvCov => ?_⟩
          · by_cases hvz : v = z
            · exfalso; exact hvnotD (hvz ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
            · by_cases hvW : v ∈ W
              · exfalso; exact hvno z (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))) (hW_all_z v hvW).symm
              · by_cases hvSW : v ∈ S_W
                · by_cases hvNw : v ∈ Nw
                  · exfalso; exact hvno w₀ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) ((G.mem_neighborFinset w₀ v).mp (mem_erase.mp hvNw).2)
                  · exact mem_union_right _ (mem_sdiff.mpr ⟨hvSW, hvNw⟩)
                · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvz, mem_univ v⟩, fun h => (mem_union.mp h).elim hvW hvSW⟩)
          · rcases mem_insert.mp hvCov with hvx | hvN
            · exact hvnotD (hvx ▸ mem_insert_self _ _)
            · exact hvno x₀ (mem_insert_self _ _) ((G.mem_neighborFinset x₀ v).mp (mem_inter.mp hvN).1)
        have hR_card : R.card ≤ (T ∪ M).card - Cov.card := by have := card_le_card hR_sub; rwa [card_sdiff, inter_eq_left.mpr hCov_sub] at this
        have habs := cds_absorption G hConn D ⟨x₀, mem_insert_self _ _⟩ hD_conn
        have h24 : 24 ≤ Fintype.card V - D.card - R.card := by omega
        exact (show (24 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h24).trans habs
      · have hx₀_zero : ∀ u ∈ Nw, ¬ G.Adj x₀ u := fun u hu hxu =>
          hx₀_pos (card_pos.mpr ⟨u, mem_inter.mpr ⟨hu, (G.mem_neighborFinset x₀ u).mpr hxu⟩⟩)
        have h24 := delZ_case2b_branchII G hConn z (s := 12) (Δ := Δ)
          hrest (by omega) W S_W hdisj hzW hzSW hW_all_z hW_nbr (by omega)
          w₀ hw₀W x₀ hx₀T hx₀_zero (by omega)
        norm_num at h24; exact h24

/-- **Branch I closure for `(s = 12, Δ = 9, a = 2)` (0 sorry)**:
    `13 * C(8, 3) = 728 < 4 * C(12, 3) = 880`; if `∃ x₀ ∈ T, miss(x₀) ≥ 9`, any 3-subset
    `U ⊆ Nb1` dominates ALL of `W` (`|S_W| = 13`), giving `|D| ≤ 5, |R| ≤ 4`! -/
theorem delZ_hoa_branchI_12_9_2 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V)
    (hrest : ∀ v : V, v ≠ z → 12 ≤ G.degree v)
    (hn : Fintype.card V = 33)
    (W S_W : Finset V) (hW_ne : W.Nonempty) (hdisj : Disjoint W S_W)
    (hzW : z ∉ W) (hzSW : z ∉ S_W)
    (hW_nbr : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W)
    (hW_lb : 15 ≤ W.card + 9) (hSW_eq : S_W.card = 13)
    (b₁ : V) (hb₁W : b₁ ∈ W) (hb₁_notz : ¬ G.Adj b₁ z) :
    (24 : ℝ) ≤ Ls G := by
  let T := (Finset.univ.erase z) \ (W ∪ S_W)
  let Nb1 := G.neighborFinset b₁
  let M := S_W \ Nb1
  have hNb1_sub : Nb1 ⊆ S_W := fun u hu =>
    hW_nbr b₁ hb₁W (mem_erase.mpr ⟨fun h => hb₁_notz (h ▸ (G.mem_neighborFinset b₁ u).mp hu), hu⟩)
  have hNb1_card : 12 ≤ Nb1.card := by rw [G.card_neighborFinset_eq_degree]; exact hrest b₁ (fun h => hzW (h ▸ hb₁W))
  have hNb_le : Nb1.card ≤ S_W.card := card_le_card hNb1_sub
  have hM_card : M.card = S_W.card - Nb1.card := by dsimp only [M]; rw [card_sdiff, inter_eq_left.mpr hNb1_sub]
  have hM_le1 : M.card ≤ 1 := by omega
  have hz_not_WSW : z ∉ W ∪ S_W := fun h => (mem_union.mp h).elim hzW hzSW
  have hWSW_sub : W ∪ S_W ⊆ Finset.univ.erase z := fun x hx => mem_erase.mpr ⟨fun h => hz_not_WSW (h ▸ hx), mem_univ x⟩
  have hT_card_eq : T.card = 32 - (W.card + 13) := by
    dsimp only [T]
    rw [card_sdiff, inter_eq_left.mpr hWSW_sub, card_erase_of_mem (mem_univ z), card_univ, card_union_of_disjoint hdisj]; omega
  have hT_le13 : T.card ≤ 13 := by omega
  have hT_no_W : ∀ x ∈ T, ∀ w ∈ W, ¬ G.Adj x w := fun x hxT w hwW hxw => by
    have hxz : x ≠ z := (mem_erase.mp (mem_sdiff.mp hxT).1).1
    exact (mem_sdiff.mp hxT).2 (mem_union_right _ (hW_nbr w hwW (mem_erase.mpr ⟨hxz, (G.mem_neighborFinset w x).mpr hxw.symm⟩)))
  have hTM_disj : Disjoint T M := Finset.disjoint_left.mpr fun x hxT hxM =>
    (mem_sdiff.mp hxT).2 (mem_union_right _ (mem_sdiff.mp hxM).1)
  have hTMz_card : (insert z (T ∪ M)).card = T.card + M.card + 1 := by
    have hz_not_TM : z ∉ T ∪ M := fun h => (mem_union.mp h).elim
      (fun hT => (mem_erase.mp (mem_sdiff.mp hT).1).1 rfl) (fun hM => hzSW (mem_sdiff.mp hM).1)
    rw [card_insert_of_notMem hz_not_TM, card_union_of_disjoint hTM_disj]
  have hW_hit_3 : ∀ U : Finset V, U ⊆ S_W → 3 ≤ U.card → ∀ w ∈ W, ∃ u ∈ U, G.Adj u w := fun U hUsub hU3 w hwW => by
    by_contra hno; push Not at hno
    have hsub : (G.neighborFinset w).erase z ⊆ S_W \ U := fun u hu =>
      mem_sdiff.mpr ⟨hW_nbr w hwW hu, fun huU => hno u huU ((G.mem_neighborFinset w u).mp (mem_erase.mp hu).2).symm⟩
    have hle := card_le_card hsub; rw [card_sdiff, inter_eq_left.mpr hUsub] at hle
    have hdw := hrest w (fun h => hzW (h ▸ hwW)); rw [← G.card_neighborFinset_eq_degree] at hdw
    by_cases hz : z ∈ G.neighborFinset w
    · have := card_erase_of_mem hz; omega
    · rw [erase_eq_of_notMem hz] at hle; omega
  by_cases hall8 : ∀ x ∈ T, (Nb1 \ G.neighborFinset x).card ≤ 8
  · let Pu := Nb1.powersetCard 3
    let RT (U : Finset V) := T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)
    have hsum_eq : ∑ U ∈ Pu, (RT U).card = ∑ x ∈ T, ((Nb1 \ G.neighborFinset x).powersetCard 3).card := by
      have h1 : ∀ U ∈ Pu, (RT U).card = ∑ x ∈ T, if U ⊆ Nb1 \ G.neighborFinset x then 1 else 0 := fun U hU => by
        have hUsub := (mem_powersetCard.mp hU).1
        rw [card_filter]; refine sum_congr rfl fun x _ => ?_
        have hiff : (∀ w ∈ U, ¬ G.Adj w x) ↔ U ⊆ Nb1 \ G.neighborFinset x :=
          ⟨fun h w hw => mem_sdiff.mpr ⟨hUsub hw, fun hwx => h w hw ((G.mem_neighborFinset x w).mp hwx).symm⟩,
           fun h w hw hwx => (mem_sdiff.mp (h hw)).2 ((G.mem_neighborFinset x w).mpr hwx.symm)⟩
        simp [hiff]
      rw [sum_congr rfl h1, sum_comm]; refine sum_congr rfl fun x _ => ?_
      have h2 : (Nb1 \ G.neighborFinset x).powersetCard 3 = Pu.filter (fun U => U ⊆ Nb1 \ G.neighborFinset x) := by
        ext U; simp only [Pu, mem_powersetCard, mem_filter]
        exact ⟨fun ⟨hs, hc⟩ => ⟨⟨hs.trans sdiff_subset, hc⟩, hs⟩, fun ⟨⟨_, hc⟩, hs⟩ => ⟨hs, hc⟩⟩
      rw [h2, card_filter]
    have hexU : ∃ U ∈ Pu, (RT U).card < 4 := by
      by_contra hno; push Not at hno
      have hge : 4 * Pu.card ≤ ∑ U ∈ Pu, (RT U).card := by
        calc 4 * Pu.card = ∑ _U ∈ Pu, 4 := by simp [mul_comm]
          _ ≤ ∑ U ∈ Pu, (RT U).card := sum_le_sum hno
      have hle1 : ∑ x ∈ T, ((Nb1 \ G.neighborFinset x).powersetCard 3).card ≤ T.card * Nat.choose 8 3 := by
        calc ∑ x ∈ T, ((Nb1 \ G.neighborFinset x).powersetCard 3).card
            = ∑ x ∈ T, Nat.choose (Nb1 \ G.neighborFinset x).card 3 := sum_congr rfl fun x _ => card_powersetCard 3 _
          _ ≤ ∑ _x ∈ T, Nat.choose 8 3 := sum_le_sum fun x hx => Nat.choose_le_choose 3 (hall8 x hx)
          _ = T.card * Nat.choose 8 3 := by simp
      have hle2 : T.card * Nat.choose 8 3 ≤ 13 * Nat.choose 8 3 := Nat.mul_le_mul_right _ hT_le13
      have hPu : Pu.card = Nat.choose Nb1.card 3 := card_powersetCard 3 Nb1
      have h12 : Nat.choose 12 3 ≤ Nat.choose Nb1.card 3 := Nat.choose_le_choose 3 hNb1_card
      have hineq : 13 * Nat.choose 8 3 < 4 * Nat.choose 12 3 := by decide
      omega
    obtain ⟨U, hUPu, hRT_lt⟩ := hexU
    obtain ⟨hUsub, hUc⟩ := mem_powersetCard.mp hUPu
    let D := insert b₁ U
    have hD_card : D.card ≤ 4 := by dsimp only [D]; have := card_insert_le b₁ U; omega
    have hD_conn : (G.induce (D : Set V)).Connected :=
      connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (hUsub hw)
    let R := (Finset.univ \ D).filter (fun v => ∀ w ∈ D, ¬ G.Adj w v)
    have hR_sub : R ⊆ insert z (M ∪ RT U) := fun v hv => by
      have hvno := (mem_filter.mp hv).2
      by_cases hvz : v = z
      · rw [hvz]; exact mem_insert_self _ _
      · refine mem_insert_of_mem ?_
        by_cases hvW : v ∈ W
        · obtain ⟨u, huU, huv⟩ := hW_hit_3 U (hUsub.trans hNb1_sub) (by omega) v hvW
          exact absurd huv (hvno u (mem_insert_of_mem huU))
        · by_cases hvSW : v ∈ S_W
          · by_cases hvNb : v ∈ Nb1
            · exact absurd ((G.mem_neighborFinset b₁ v).mp hvNb) (hvno b₁ (mem_insert_self _ _))
            · exact mem_union_left _ (mem_sdiff.mpr ⟨hvSW, hvNb⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvz, mem_univ v⟩,
              fun h => (mem_union.mp h).elim hvW hvSW⟩, fun w hw => hvno w (mem_insert_of_mem hw)⟩)
    have hR_card : R.card ≤ M.card + (RT U).card + 1 := by
      have h1 := card_le_card hR_sub; have h2 := card_insert_le z (M ∪ RT U); have h3 := card_union_le M (RT U); omega
    have habs := cds_absorption G hConn D ⟨b₁, mem_insert_self _ _⟩ hD_conn
    have h24 : 24 ≤ Fintype.card V - D.card - R.card := by omega
    exact (show (24 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h24).trans habs
  · push Not at hall8
    have hCov_ge : ∀ x ∈ T, 12 + (Nb1 \ G.neighborFinset x).card + 1 ≤
        (insert x (G.neighborFinset x ∩ insert z (T ∪ M))).card + Nb1.card := fun x hxT => by
      have hxz : x ≠ z := (mem_erase.mp (mem_sdiff.mp hxT).1).1
      have hsub : G.neighborFinset x ⊆ (Nb1 ∩ G.neighborFinset x) ∪ (G.neighborFinset x ∩ insert z (T ∪ M)) := fun w hw => by
        have hxw := (G.mem_neighborFinset x w).mp hw
        by_cases hwNb : w ∈ Nb1
        · exact mem_union_left _ (mem_inter.mpr ⟨hwNb, hw⟩)
        · refine mem_union_right _ (mem_inter.mpr ⟨hw, ?_⟩)
          by_cases hwz : w = z
          · rw [hwz]; exact mem_insert_self _ _
          · refine mem_insert_of_mem ?_
            by_cases hwSW : w ∈ S_W
            · exact mem_union_right _ (mem_sdiff.mpr ⟨hwSW, hwNb⟩)
            · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hwz, mem_univ w⟩, fun h => (mem_union.mp h).elim (fun hW => hT_no_W x hxT w hW hxw) hwSW⟩)
      have h1 := (card_le_card hsub).trans (card_union_le _ _)
      have h2 : (Nb1 \ G.neighborFinset x).card = Nb1.card - (Nb1 ∩ G.neighborFinset x).card := by rw [card_sdiff, inter_comm]
      have h3 : (Nb1 ∩ G.neighborFinset x).card ≤ Nb1.card := card_le_card inter_subset_left
      have h4 : 12 ≤ (G.neighborFinset x).card := by rw [G.card_neighborFinset_eq_degree]; exact hrest x hxz
      have h5 : (insert x (G.neighborFinset x ∩ insert z (T ∪ M))).card = (G.neighborFinset x ∩ insert z (T ∪ M)).card + 1 :=
        card_insert_of_notMem fun h => G.loopless.irrefl x ((G.mem_neighborFinset x x).mp (mem_inter.mp h).1)
      omega
    have hClose_x : ∀ x₀ ∈ T, ∀ u₀ ∈ Nb1, G.Adj x₀ u₀ →
        ∀ U : Finset V, U ⊆ Nb1 → u₀ ∈ U → U.card = 3 →
        (∃ extra : Finset V, extra ⊆ insert z (T ∪ M) \ insert x₀ (G.neighborFinset x₀ ∩ insert z (T ∪ M)) ∧
          (∀ v ∈ extra, ∃ u ∈ U, G.Adj u v) ∧
          (insert z (T ∪ M)).card - (insert x₀ (G.neighborFinset x₀ ∩ insert z (T ∪ M))).card - extra.card ≤ 4) →
        (24 : ℝ) ≤ Ls G := by
      intro x₀ hx₀T u₀ hu₀Nb1 hx₀u₀ U hUsub hu₀U hU3 ⟨extra, hexSub, hexDom, hrem4⟩
      let D := insert x₀ (insert b₁ U)
      have hD_card : D.card ≤ 5 := by dsimp only [D]; have h1 := card_insert_le x₀ (insert b₁ U); have h2 := card_insert_le b₁ U; omega
      have hD_conn : (G.induce (D : Set V)).Connected :=
        connected_insert_of_adj G (insert b₁ U)
          (connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (hUsub hw))
          x₀ u₀ (mem_insert_of_mem hu₀U) hx₀u₀.symm
      let Cov := insert x₀ (G.neighborFinset x₀ ∩ insert z (T ∪ M))
      have hCov_sub : Cov ⊆ insert z (T ∪ M) := insert_subset (mem_insert_of_mem (mem_union_left _ hx₀T)) inter_subset_right
      let R := (Finset.univ \ D).filter (fun v => ∀ w ∈ D, ¬ G.Adj w v)
      have hR_sub : R ⊆ (insert z (T ∪ M) \ Cov) \ extra := fun v hv => by
        have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
        refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨?_, fun hvCov => ?_⟩, fun hvEx => ?_⟩
        · by_cases hvz : v = z
          · rw [hvz]; exact mem_insert_self _ _
          · refine mem_insert_of_mem ?_
            by_cases hvW : v ∈ W
            · obtain ⟨u, huU, huv⟩ := hW_hit_3 U (hUsub.trans hNb1_sub) (by omega) v hvW
              exact absurd huv (hvno u (mem_insert_of_mem (mem_insert_of_mem huU)))
            · by_cases hvSW : v ∈ S_W
              · by_cases hvNb : v ∈ Nb1
                · exact absurd ((G.mem_neighborFinset b₁ v).mp hvNb) (hvno b₁ (mem_insert_of_mem (mem_insert_self _ _)))
                · exact mem_union_right _ (mem_sdiff.mpr ⟨hvSW, hvNb⟩)
              · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvz, mem_univ v⟩, fun h => (mem_union.mp h).elim hvW hvSW⟩)
        · rcases mem_insert.mp hvCov with hvx | hvN
          · exact hvnotD (hvx ▸ mem_insert_self _ _)
          · exact hvno x₀ (mem_insert_self _ _) ((G.mem_neighborFinset x₀ v).mp (mem_inter.mp hvN).1)
        · obtain ⟨u, huU, huv⟩ := hexDom v hvEx; exact hvno u (mem_insert_of_mem (mem_insert_of_mem huU)) huv
      have hR_le4 : R.card ≤ 4 := by
        have h1 := card_le_card hR_sub
        rw [card_sdiff, inter_eq_left.mpr hexSub, card_sdiff, inter_eq_left.mpr hCov_sub] at h1
        dsimp only [Cov] at h1; omega
      have habs := cds_absorption G hConn D ⟨x₀, mem_insert_self _ _⟩ hD_conn
      have h24 : 24 ≤ Fintype.card V - D.card - R.card := by omega
      exact (show (24 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h24).trans habs
    have hDo_ge10 : ∀ x₀ ∈ T, 10 ≤ (Nb1 \ G.neighborFinset x₀).card → (24 : ℝ) ≤ Ls G := fun x₀ hx₀T hx₀_m10 => by
      by_cases hx₀_pos : 0 < (Nb1 ∩ G.neighborFinset x₀).card
      · obtain ⟨u₀, hu₀⟩ := card_pos.mp hx₀_pos
        have hu₀Nb1 : u₀ ∈ Nb1 := (mem_inter.mp hu₀).1
        have hx₀u₀ : G.Adj x₀ u₀ := (G.mem_neighborFinset x₀ u₀).mp (mem_inter.mp hu₀).2
        obtain ⟨U0, hU0sub, hU0c⟩ := exists_subset_card_eq (show 2 ≤ (Nb1.erase u₀).card by rw [card_erase_of_mem hu₀Nb1]; omega)
        have hu₀_not : u₀ ∉ U0 := fun h => (mem_erase.mp (hU0sub h)).1 rfl
        refine hClose_x x₀ hx₀T u₀ hu₀Nb1 hx₀u₀ (insert u₀ U0) (insert_subset hu₀Nb1 (hU0sub.trans (erase_subset _ _)))
          (mem_insert_self _ _) (by rw [card_insert_of_notMem hu₀_not, hU0c])
          ⟨∅, empty_subset _, fun _ h => absurd h (notMem_empty _), ?_⟩
        have := hCov_ge x₀ hx₀T; rw [card_empty, Nat.sub_zero]; omega
      · have hx₀_zero : ∀ u ∈ Nb1, ¬ G.Adj x₀ u := fun u hu hxu =>
          hx₀_pos (card_pos.mpr ⟨u, mem_inter.mpr ⟨hu, (G.mem_neighborFinset x₀ u).mpr hxu⟩⟩)
        have h24 := delZ_case2b_branchI G hConn z (s := 12) (Δ := 9) (a := 2)
          hrest hn W S_W hdisj hzW hzSW hW_nbr hW_lb (by omega) (by omega) b₁ hb₁W hb₁_notz
          hNb1_sub hNb1_card (by omega) (by change M.card ≤ 1; omega) x₀ hx₀T hx₀_zero (by omega)
        norm_num at h24; exact h24
    by_cases hge10 : ∃ x₀ ∈ T, 10 ≤ (Nb1 \ G.neighborFinset x₀).card
    · obtain ⟨x₀, hx₀T, hx₀m10⟩ := hge10; exact hDo_ge10 x₀ hx₀T hx₀m10
    · push Not at hge10
      obtain ⟨x₀, hx₀T, hx₀m9⟩ := hall8
      have hx₀_pos : 0 < (Nb1 ∩ G.neighborFinset x₀).card := by
        have h1 : (Nb1 \ G.neighborFinset x₀).card = Nb1.card - (Nb1 ∩ G.neighborFinset x₀).card := by rw [card_sdiff, inter_comm]
        have h2 := hge10 x₀ hx₀T; omega
      obtain ⟨u₀, hu₀⟩ := card_pos.mp hx₀_pos
      have hu₀Nb1 : u₀ ∈ Nb1 := (mem_inter.mp hu₀).1
      have hx₀u₀ : G.Adj x₀ u₀ := (G.mem_neighborFinset x₀ u₀).mp (mem_inter.mp hu₀).2
      let Cov := insert x₀ (G.neighborFinset x₀ ∩ insert z (T ∪ M))
      have hCov_sub : Cov ⊆ insert z (T ∪ M) := insert_subset (mem_insert_of_mem (mem_union_left _ hx₀T)) inter_subset_right
      have hRem_le5 : (insert z (T ∪ M) \ Cov).card ≤ 5 := by
        have := hCov_ge x₀ hx₀T; rw [card_sdiff, inter_eq_left.mpr hCov_sub]; dsimp only [Cov]; omega
      by_cases hRem4 : (insert z (T ∪ M) \ Cov).card ≤ 4
      · obtain ⟨U0, hU0sub, hU0c⟩ := exists_subset_card_eq (show 2 ≤ (Nb1.erase u₀).card by rw [card_erase_of_mem hu₀Nb1]; omega)
        have hu₀_not : u₀ ∉ U0 := fun h => (mem_erase.mp (hU0sub h)).1 rfl
        refine hClose_x x₀ hx₀T u₀ hu₀Nb1 hx₀u₀ (insert u₀ U0) (insert_subset hu₀Nb1 (hU0sub.trans (erase_subset _ _)))
          (mem_insert_self _ _) (by rw [card_insert_of_notMem hu₀_not, hU0c])
          ⟨∅, empty_subset _, fun _ h => absurd h (notMem_empty _), ?_⟩
        rw [card_sdiff, inter_eq_left.mpr hCov_sub] at hRem4; dsimp only [Cov] at hRem4; rw [card_empty, Nat.sub_zero]; omega
      · have hex_y : ∃ y ∈ insert z (T ∪ M) \ Cov, y ∈ T := by
          by_contra hno; push Not at hno
          have hsub : insert z (T ∪ M) \ Cov ⊆ insert z M := fun v hv => by
            rcases mem_insert.mp (mem_sdiff.mp hv).1 with hvz | hvTM
            · rw [hvz]; exact mem_insert_self _ _
            · rcases mem_union.mp hvTM with hvT | hvM
              · exact absurd hvT (hno v hv)
              · exact mem_insert_of_mem hvM
          have h1 := card_le_card hsub; have h2 := card_insert_le z M; omega
        obtain ⟨y, hyRem, hyT⟩ := hex_y
        have hy_miss9 : ((Nb1.erase u₀) \ G.neighborFinset y).card ≤ 9 :=
          (card_le_card (sdiff_subset_sdiff (erase_subset _ _) (Subset.refl _))).trans (by have := hge10 y hyT; omega)
        obtain ⟨u₁, hu₁⟩ := card_pos.mp (show 0 < ((Nb1.erase u₀) ∩ G.neighborFinset y).card by
          have h1 : ((Nb1.erase u₀) \ G.neighborFinset y).card = (Nb1.erase u₀).card - ((Nb1.erase u₀) ∩ G.neighborFinset y).card := by rw [card_sdiff, inter_comm]
          have h2 : (Nb1.erase u₀).card = Nb1.card - 1 := card_erase_of_mem hu₀Nb1; omega)
        have hu₁er : u₁ ∈ Nb1.erase u₀ := (mem_inter.mp hu₁).1
        have hu₁y : G.Adj u₁ y := ((G.mem_neighborFinset y u₁).mp (mem_inter.mp hu₁).2).symm
        obtain ⟨u₂, hu₂⟩ := card_pos.mp (show 0 < ((Nb1.erase u₀).erase u₁).card by
          rw [card_erase_of_mem hu₁er, card_erase_of_mem hu₀Nb1]; omega)
        have hu₁ne : u₁ ≠ u₀ := (mem_erase.mp hu₁er).1
        have hu₂ne1 : u₂ ≠ u₁ := (mem_erase.mp hu₂).1
        have hu₂ne0 : u₂ ≠ u₀ := (mem_erase.mp (mem_of_mem_erase hu₂)).1
        let U : Finset V := {u₀, u₁, u₂}
        have hUsub : U ⊆ Nb1 := insert_subset hu₀Nb1 (insert_subset (mem_of_mem_erase hu₁er) (singleton_subset_iff.mpr (mem_of_mem_erase (mem_of_mem_erase hu₂))))
        have hU3 : U.card = 3 := by
          dsimp only [U]
          rw [card_insert_of_notMem (by simp [hu₁ne.symm, hu₂ne0.symm]), card_insert_of_notMem (by simp [hu₂ne1.symm]), card_singleton]
        refine hClose_x x₀ hx₀T u₀ hu₀Nb1 hx₀u₀ U hUsub (mem_insert_self _ _) hU3
          ⟨{y}, singleton_subset_iff.mpr hyRem, fun v hv => by rw [mem_singleton.mp hv]; exact ⟨u₁, mem_insert_of_mem (mem_insert_self _ _), hu₁y⟩, ?_⟩
        rw [card_sdiff, inter_eq_left.mpr hCov_sub] at hRem_le5; dsimp only [Cov] at hRem_le5; rw [card_singleton]; omega

/-- **Branch I closure for `(s = 12, Δ = 8, a = 3)` (0 sorry)**:
    `10 * C(7, 4) = 350 < 1 * C(12, 4) = 495`; if `∃ x₀ ∈ T, miss(x₀) ≥ 8`,
    `BadW + BadY ≤ 6 + C(8, 2) = 34 < 55`, giving `|D| ≤ 5, |R| ≤ 3`! -/
theorem delZ_hoa_branchI_12_8_3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V)
    (hrest : ∀ v : V, v ≠ z → 12 ≤ G.degree v)
    (hn : Fintype.card V = 32)
    (W S_W : Finset V) (hW_ne : W.Nonempty) (hdisj : Disjoint W S_W)
    (hzW : z ∉ W) (hzSW : z ∉ S_W)
    (hW_nbr : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W)
    (hW_lb : 15 ≤ W.card + 8) (hSW_eq : S_W.card = 14)
    (b₁ : V) (hb₁W : b₁ ∈ W) (hb₁_notz : ¬ G.Adj b₁ z) :
    (24 : ℝ) ≤ Ls G := by
  let T := (Finset.univ.erase z) \ (W ∪ S_W)
  let Nb1 := G.neighborFinset b₁
  let M := S_W \ Nb1
  have hNb1_sub : Nb1 ⊆ S_W := fun u hu =>
    hW_nbr b₁ hb₁W (mem_erase.mpr ⟨fun h => hb₁_notz (h ▸ (G.mem_neighborFinset b₁ u).mp hu), hu⟩)
  have hNb1_card : 12 ≤ Nb1.card := by rw [G.card_neighborFinset_eq_degree]; exact hrest b₁ (fun h => hzW (h ▸ hb₁W))
  have hNb_le : Nb1.card ≤ S_W.card := card_le_card hNb1_sub
  have hM_card : M.card = S_W.card - Nb1.card := by dsimp only [M]; rw [card_sdiff, inter_eq_left.mpr hNb1_sub]
  have hM_le2 : M.card ≤ 2 := by omega
  have hz_not_WSW : z ∉ W ∪ S_W := fun h => (mem_union.mp h).elim hzW hzSW
  have hWSW_sub : W ∪ S_W ⊆ Finset.univ.erase z := fun x hx => mem_erase.mpr ⟨fun h => hz_not_WSW (h ▸ hx), mem_univ x⟩
  have hT_card_eq : T.card = 31 - (W.card + 14) := by
    dsimp only [T]
    rw [card_sdiff, inter_eq_left.mpr hWSW_sub, card_erase_of_mem (mem_univ z), card_univ, card_union_of_disjoint hdisj]; omega
  have hT_le10 : T.card ≤ 10 := by omega
  have hT_no_W : ∀ x ∈ T, ∀ w ∈ W, ¬ G.Adj x w := fun x hxT w hwW hxw => by
    have hxz : x ≠ z := (mem_erase.mp (mem_sdiff.mp hxT).1).1
    exact (mem_sdiff.mp hxT).2 (mem_union_right _ (hW_nbr w hwW (mem_erase.mpr ⟨hxz, (G.mem_neighborFinset w x).mpr hxw.symm⟩)))
  have hTM_disj : Disjoint T M := Finset.disjoint_left.mpr fun x hxT hxM =>
    (mem_sdiff.mp hxT).2 (mem_union_right _ (mem_sdiff.mp hxM).1)
  have hTMz_card : (insert z (T ∪ M)).card = T.card + M.card + 1 := by
    have hz_not_TM : z ∉ T ∪ M := fun h => (mem_union.mp h).elim
      (fun hT => (mem_erase.mp (mem_sdiff.mp hT).1).1 rfl) (fun hM => hzSW (mem_sdiff.mp hM).1)
    rw [card_insert_of_notMem hz_not_TM, card_union_of_disjoint hTM_disj]
  have hW_hit_4 : ∀ U : Finset V, U ⊆ S_W → 4 ≤ U.card → ∀ w ∈ W, ∃ u ∈ U, G.Adj u w := fun U hUsub hU4 w hwW => by
    by_contra hno; push Not at hno
    have hsub : (G.neighborFinset w).erase z ⊆ S_W \ U := fun u hu =>
      mem_sdiff.mpr ⟨hW_nbr w hwW hu, fun huU => hno u huU ((G.mem_neighborFinset w u).mp (mem_erase.mp hu).2).symm⟩
    have hle := card_le_card hsub; rw [card_sdiff, inter_eq_left.mpr hUsub] at hle
    have hdw := hrest w (fun h => hzW (h ▸ hwW)); rw [← G.card_neighborFinset_eq_degree] at hdw
    by_cases hz : z ∈ G.neighborFinset w
    · have := card_erase_of_mem hz; omega
    · rw [erase_eq_of_notMem hz] at hle; omega
  by_cases hall7 : ∀ x ∈ T, (Nb1 \ G.neighborFinset x).card ≤ 7
  · let Pu := Nb1.powersetCard 4
    let RT (U : Finset V) := T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)
    have hsum_eq : ∑ U ∈ Pu, (RT U).card = ∑ x ∈ T, ((Nb1 \ G.neighborFinset x).powersetCard 4).card := by
      have h1 : ∀ U ∈ Pu, (RT U).card = ∑ x ∈ T, if U ⊆ Nb1 \ G.neighborFinset x then 1 else 0 := fun U hU => by
        have hUsub := (mem_powersetCard.mp hU).1
        rw [card_filter]; refine sum_congr rfl fun x _ => ?_
        have hiff : (∀ w ∈ U, ¬ G.Adj w x) ↔ U ⊆ Nb1 \ G.neighborFinset x :=
          ⟨fun h w hw => mem_sdiff.mpr ⟨hUsub hw, fun hwx => h w hw ((G.mem_neighborFinset x w).mp hwx).symm⟩,
           fun h w hw hwx => (mem_sdiff.mp (h hw)).2 ((G.mem_neighborFinset x w).mpr hwx.symm)⟩
        simp [hiff]
      rw [sum_congr rfl h1, sum_comm]; refine sum_congr rfl fun x _ => ?_
      have h2 : (Nb1 \ G.neighborFinset x).powersetCard 4 = Pu.filter (fun U => U ⊆ Nb1 \ G.neighborFinset x) := by
        ext U; simp only [Pu, mem_powersetCard, mem_filter]
        exact ⟨fun ⟨hs, hc⟩ => ⟨⟨hs.trans sdiff_subset, hc⟩, hs⟩, fun ⟨⟨_, hc⟩, hs⟩ => ⟨hs, hc⟩⟩
      rw [h2, card_filter]
    have hexU : ∃ U ∈ Pu, (RT U).card < 1 := by
      by_contra hno; push Not at hno
      have hge : 1 * Pu.card ≤ ∑ U ∈ Pu, (RT U).card := by
        calc 1 * Pu.card = ∑ _U ∈ Pu, 1 := by simp [mul_comm]
          _ ≤ ∑ U ∈ Pu, (RT U).card := sum_le_sum hno
      have hle1 : ∑ x ∈ T, ((Nb1 \ G.neighborFinset x).powersetCard 4).card ≤ T.card * Nat.choose 7 4 := by
        calc ∑ x ∈ T, ((Nb1 \ G.neighborFinset x).powersetCard 4).card
            = ∑ x ∈ T, Nat.choose (Nb1 \ G.neighborFinset x).card 4 := sum_congr rfl fun x _ => card_powersetCard 4 _
          _ ≤ ∑ _x ∈ T, Nat.choose 7 4 := sum_le_sum fun x hx => Nat.choose_le_choose 4 (hall7 x hx)
          _ = T.card * Nat.choose 7 4 := by simp
      have hle2 : T.card * Nat.choose 7 4 ≤ 10 * Nat.choose 7 4 := Nat.mul_le_mul_right _ hT_le10
      have hPu : Pu.card = Nat.choose Nb1.card 4 := card_powersetCard 4 Nb1
      have h12 : Nat.choose 12 4 ≤ Nat.choose Nb1.card 4 := Nat.choose_le_choose 4 hNb1_card
      have hineq : 10 * Nat.choose 7 4 < 1 * Nat.choose 12 4 := by decide
      omega
    obtain ⟨U, hUPu, hRT_lt⟩ := hexU
    obtain ⟨hUsub, hUc⟩ := mem_powersetCard.mp hUPu
    let D := insert b₁ U
    have hD_card : D.card ≤ 5 := by dsimp only [D]; have := card_insert_le b₁ U; omega
    have hD_conn : (G.induce (D : Set V)).Connected :=
      connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (hUsub hw)
    let R := (Finset.univ \ D).filter (fun v => ∀ w ∈ D, ¬ G.Adj w v)
    have hR_sub : R ⊆ insert z (M ∪ RT U) := fun v hv => by
      have hvno := (mem_filter.mp hv).2
      by_cases hvz : v = z
      · rw [hvz]; exact mem_insert_self _ _
      · refine mem_insert_of_mem ?_
        by_cases hvW : v ∈ W
        · obtain ⟨u, huU, huv⟩ := hW_hit_4 U (hUsub.trans hNb1_sub) (by omega) v hvW
          exact absurd huv (hvno u (mem_insert_of_mem huU))
        · by_cases hvSW : v ∈ S_W
          · by_cases hvNb : v ∈ Nb1
            · exact absurd ((G.mem_neighborFinset b₁ v).mp hvNb) (hvno b₁ (mem_insert_self _ _))
            · exact mem_union_left _ (mem_sdiff.mpr ⟨hvSW, hvNb⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvz, mem_univ v⟩,
              fun h => (mem_union.mp h).elim hvW hvSW⟩, fun w hw => hvno w (mem_insert_of_mem hw)⟩)
    have hR_card : R.card ≤ M.card + (RT U).card + 1 := by
      have h1 := card_le_card hR_sub; have h2 := card_insert_le z (M ∪ RT U); have h3 := card_union_le M (RT U); omega
    have habs := cds_absorption G hConn D ⟨b₁, mem_insert_self _ _⟩ hD_conn
    have h24 : 24 ≤ Fintype.card V - D.card - R.card := by omega
    exact (show (24 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h24).trans habs
  · push Not at hall7
    have hCov_ge : ∀ x ∈ T, 12 + (Nb1 \ G.neighborFinset x).card + 1 ≤
        (insert x (G.neighborFinset x ∩ insert z (T ∪ M))).card + Nb1.card := fun x hxT => by
      have hxz : x ≠ z := (mem_erase.mp (mem_sdiff.mp hxT).1).1
      have hsub : G.neighborFinset x ⊆ (Nb1 ∩ G.neighborFinset x) ∪ (G.neighborFinset x ∩ insert z (T ∪ M)) := fun w hw => by
        have hxw := (G.mem_neighborFinset x w).mp hw
        by_cases hwNb : w ∈ Nb1
        · exact mem_union_left _ (mem_inter.mpr ⟨hwNb, hw⟩)
        · refine mem_union_right _ (mem_inter.mpr ⟨hw, ?_⟩)
          by_cases hwz : w = z
          · rw [hwz]; exact mem_insert_self _ _
          · refine mem_insert_of_mem ?_
            by_cases hwSW : w ∈ S_W
            · exact mem_union_right _ (mem_sdiff.mpr ⟨hwSW, hwNb⟩)
            · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hwz, mem_univ w⟩, fun h => (mem_union.mp h).elim (fun hW => hT_no_W x hxT w hW hxw) hwSW⟩)
      have h1 := (card_le_card hsub).trans (card_union_le _ _)
      have h2 : (Nb1 \ G.neighborFinset x).card = Nb1.card - (Nb1 ∩ G.neighborFinset x).card := by rw [card_sdiff, inter_comm]
      have h3 : (Nb1 ∩ G.neighborFinset x).card ≤ Nb1.card := card_le_card inter_subset_left
      have h4 : 12 ≤ (G.neighborFinset x).card := by rw [G.card_neighborFinset_eq_degree]; exact hrest x hxz
      have h5 : (insert x (G.neighborFinset x ∩ insert z (T ∪ M))).card = (G.neighborFinset x ∩ insert z (T ∪ M)).card + 1 :=
        card_insert_of_notMem fun h => G.loopless.irrefl x ((G.mem_neighborFinset x x).mp (mem_inter.mp h).1)
      omega
    have hClose_D5 : ∀ x₀ ∈ T, ∀ u₀ ∈ Nb1, G.Adj x₀ u₀ →
        ∀ U : Finset V, U ⊆ Nb1 → u₀ ∈ U → U.card = 3 → (∀ w ∈ W, ∃ u ∈ U, G.Adj u w) →
        (∃ extra : Finset V, extra ⊆ insert z (T ∪ M) \ insert x₀ (G.neighborFinset x₀ ∩ insert z (T ∪ M)) ∧
          (∀ v ∈ extra, ∃ u ∈ U, G.Adj u v) ∧
          (insert z (T ∪ M)).card - (insert x₀ (G.neighborFinset x₀ ∩ insert z (T ∪ M))).card - extra.card ≤ 3) →
        (24 : ℝ) ≤ Ls G := by
      intro x₀ hx₀T u₀ hu₀Nb1 hx₀u₀ U hUsub hu₀U hU3 hUdomW ⟨extra, hexSub, hexDom, hrem3⟩
      let D := insert x₀ (insert b₁ U)
      have hD_card : D.card ≤ 5 := by dsimp only [D]; have h1 := card_insert_le x₀ (insert b₁ U); have h2 := card_insert_le b₁ U; omega
      have hD_conn : (G.induce (D : Set V)).Connected :=
        connected_insert_of_adj G (insert b₁ U)
          (connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (hUsub hw))
          x₀ u₀ (mem_insert_of_mem hu₀U) hx₀u₀.symm
      let Cov := insert x₀ (G.neighborFinset x₀ ∩ insert z (T ∪ M))
      have hCov_sub : Cov ⊆ insert z (T ∪ M) := insert_subset (mem_insert_of_mem (mem_union_left _ hx₀T)) inter_subset_right
      let R := (Finset.univ \ D).filter (fun v => ∀ w ∈ D, ¬ G.Adj w v)
      have hR_sub : R ⊆ (insert z (T ∪ M) \ Cov) \ extra := fun v hv => by
        have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
        refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨?_, fun hvCov => ?_⟩, fun hvEx => ?_⟩
        · by_cases hvz : v = z
          · rw [hvz]; exact mem_insert_self _ _
          · refine mem_insert_of_mem ?_
            by_cases hvW : v ∈ W
            · obtain ⟨u, huU, huv⟩ := hUdomW v hvW
              exact absurd huv (hvno u (mem_insert_of_mem (mem_insert_of_mem huU)))
            · by_cases hvSW : v ∈ S_W
              · by_cases hvNb : v ∈ Nb1
                · exact absurd ((G.mem_neighborFinset b₁ v).mp hvNb) (hvno b₁ (mem_insert_of_mem (mem_insert_self _ _)))
                · exact mem_union_right _ (mem_sdiff.mpr ⟨hvSW, hvNb⟩)
              · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvz, mem_univ v⟩, fun h => (mem_union.mp h).elim hvW hvSW⟩)
        · rcases mem_insert.mp hvCov with hvx | hvN
          · exact hvnotD (hvx ▸ mem_insert_self _ _)
          · exact hvno x₀ (mem_insert_self _ _) ((G.mem_neighborFinset x₀ v).mp (mem_inter.mp hvN).1)
        · obtain ⟨u, huU, huv⟩ := hexDom v hvEx; exact hvno u (mem_insert_of_mem (mem_insert_of_mem huU)) huv
      have hR_le3 : R.card ≤ 3 := by
        have h1 := card_le_card hR_sub
        rw [card_sdiff, inter_eq_left.mpr hexSub, card_sdiff, inter_eq_left.mpr hCov_sub] at h1
        dsimp only [Cov] at h1; omega
      have habs := cds_absorption G hConn D ⟨x₀, mem_insert_self _ _⟩ hD_conn
      have h24 : 24 ≤ Fintype.card V - D.card - R.card := by omega
      exact (show (24 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h24).trans habs
    have hBadPairs_le : ∀ u₀ ∈ Nb1, ∀ (B : Finset V), B ⊆ W.filter (fun w => ¬ G.Adj u₀ w) →
        (((Nb1.erase u₀).powersetCard 2).filter (fun U0 => ∃ w ∈ B, ∀ u ∈ U0, ¬ G.Adj u w)).card ≤ B.card := by
      intro u₀ hu₀Nb1 B hBsub
      have hmissB : ∀ w ∈ B, ((Nb1.erase u₀) \ G.neighborFinset w).card ≤ 2 := fun w hw => by
        have hwW : w ∈ W := (mem_filter.mp (hBsub hw)).1
        have hwu : ¬ G.Adj u₀ w := (mem_filter.mp (hBsub hw)).2
        have hsub : (G.neighborFinset w).erase z ⊆ (G.neighborFinset w ∩ Nb1.erase u₀) ∪ M := fun y hy => by
          have hySW : y ∈ S_W := hW_nbr w hwW hy; have hyN : y ∈ G.neighborFinset w := (mem_erase.mp hy).2
          by_cases hyNb : y ∈ Nb1
          · exact mem_union_left _ (mem_inter.mpr ⟨hyN, mem_erase.mpr ⟨fun h => hwu (h ▸ (G.mem_neighborFinset w y).mp hyN).symm, hyNb⟩⟩)
          · exact mem_union_right _ (mem_sdiff.mpr ⟨hySW, hyNb⟩)
        have hdw := hrest w (fun h => hzW (h ▸ hwW)); rw [← G.card_neighborFinset_eq_degree] at hdw
        have h1 := (card_le_card hsub).trans (card_union_le _ _)
        have h2 : (Nb1.erase u₀ \ G.neighborFinset w).card = (Nb1.erase u₀).card - (G.neighborFinset w ∩ Nb1.erase u₀).card := by rw [card_sdiff]
        have her : (Nb1.erase u₀).card = Nb1.card - 1 := card_erase_of_mem hu₀Nb1
        rw [h2, her]
        by_cases hz : z ∈ G.neighborFinset w
        · have := card_erase_of_mem hz; omega
        · rw [erase_eq_of_notMem hz] at h1; omega
      have hsub : ((Nb1.erase u₀).powersetCard 2).filter (fun U0 => ∃ w ∈ B, ∀ u ∈ U0, ¬ G.Adj u w) ⊆
          B.biUnion (fun w => ((Nb1.erase u₀) \ G.neighborFinset w).powersetCard 2) := fun U0 hU0 => by
        obtain ⟨hU0Pu, w, hwB, hwNo⟩ := mem_filter.mp hU0; obtain ⟨hU0sub, hU0c⟩ := mem_powersetCard.mp hU0Pu
        exact mem_biUnion.mpr ⟨w, hwB, mem_powersetCard.mpr ⟨fun u hu => mem_sdiff.mpr ⟨hU0sub hu,
          fun hwu => hwNo u hu ((G.mem_neighborFinset w u).mp hwu).symm⟩, hU0c⟩⟩
      calc (((Nb1.erase u₀).powersetCard 2).filter (fun U0 => ∃ w ∈ B, ∀ u ∈ U0, ¬ G.Adj u w)).card
          ≤ (B.biUnion (fun w => ((Nb1.erase u₀) \ G.neighborFinset w).powersetCard 2)).card := card_le_card hsub
        _ ≤ ∑ w ∈ B, (((Nb1.erase u₀) \ G.neighborFinset w).powersetCard 2).card := card_biUnion_le
        _ = ∑ w ∈ B, Nat.choose ((Nb1.erase u₀) \ G.neighborFinset w).card 2 := sum_congr rfl fun w _ => card_powersetCard 2 _
        _ ≤ ∑ _w ∈ B, Nat.choose 2 2 := sum_le_sum fun w hw => Nat.choose_le_choose 2 (hmissB w hw)
        _ = B.card := by simp
    by_cases hge9 : ∃ x₀ ∈ T, 9 ≤ (Nb1 \ G.neighborFinset x₀).card
    · obtain ⟨x₀, hx₀T, hx₀_m9⟩ := hge9
      by_cases hx₀_pos : 0 < (Nb1 ∩ G.neighborFinset x₀).card
      · obtain ⟨u₀, hu₀⟩ := card_pos.mp hx₀_pos
        have hu₀Nb1 : u₀ ∈ Nb1 := (mem_inter.mp hu₀).1
        have hx₀u₀ : G.Adj x₀ u₀ := (G.mem_neighborFinset x₀ u₀).mp (mem_inter.mp hu₀).2
        let B := W.filter (fun w => ¬ G.Adj u₀ w)
        have hB_le17 : B.card ≤ 17 := by have h1 : B.card ≤ W.card := card_le_card (filter_subset _ _); have hTpos : 1 ≤ T.card := card_pos.mpr ⟨x₀, hx₀T⟩; omega
        have hPu_ge55 : 55 ≤ ((Nb1.erase u₀).powersetCard 2).card := by
          rw [card_powersetCard, card_erase_of_mem hu₀Nb1]
          have : Nat.choose 11 2 ≤ Nat.choose (Nb1.card - 1) 2 := Nat.choose_le_choose 2 (by omega)
          have h55 : Nat.choose 11 2 = 55 := by decide
          omega
        have hbad := hBadPairs_le u₀ hu₀Nb1 B (Subset.refl _)
        obtain ⟨U0, hU0_sd⟩ := card_pos.mp (show 0 < (((Nb1.erase u₀).powersetCard 2) \
            (((Nb1.erase u₀).powersetCard 2).filter (fun U0 => ∃ w ∈ B, ∀ u ∈ U0, ¬ G.Adj u w))).card by
          rw [card_sdiff, inter_eq_left.mpr (filter_subset _ _)]; omega)
        have hU0Pu := (mem_sdiff.mp hU0_sd).1
        have hU0ok : ∀ w ∈ B, ∃ u ∈ U0, G.Adj u w := by by_contra hno; push Not at hno; exact (mem_sdiff.mp hU0_sd).2 (mem_filter.mpr ⟨hU0Pu, hno⟩)
        obtain ⟨hU0sub, hU0c⟩ := mem_powersetCard.mp hU0Pu
        have hu₀_not : u₀ ∉ U0 := fun h => (mem_erase.mp (hU0sub h)).1 rfl
        refine hClose_D5 x₀ hx₀T u₀ hu₀Nb1 hx₀u₀ (insert u₀ U0) (insert_subset hu₀Nb1 (hU0sub.trans (erase_subset _ _)))
          (mem_insert_self _ _) (by rw [card_insert_of_notMem hu₀_not, hU0c]) (fun w hwW => ?_)
          ⟨∅, empty_subset _, fun _ h => absurd h (notMem_empty _), ?_⟩
        · by_cases hwu : G.Adj u₀ w
          · exact ⟨u₀, mem_insert_self _ _, hwu⟩
          · obtain ⟨u, hu, huv⟩ := hU0ok w (mem_filter.mpr ⟨hwW, hwu⟩); exact ⟨u, mem_insert_of_mem hu, huv⟩
        · have := hCov_ge x₀ hx₀T; rw [card_empty, Nat.sub_zero]; omega
      · have hx₀_zero : ∀ u ∈ Nb1, ¬ G.Adj x₀ u := fun u hu hxu =>
          hx₀_pos (card_pos.mpr ⟨u, mem_inter.mpr ⟨hu, (G.mem_neighborFinset x₀ u).mpr hxu⟩⟩)
        have h24 := delZ_case2b_branchI G hConn z (s := 12) (Δ := 8) (a := 3)
          hrest hn W S_W hdisj hzW hzSW hW_nbr hW_lb (by omega) (by omega) b₁ hb₁W hb₁_notz
          hNb1_sub hNb1_card (by omega) (by change M.card ≤ 2; omega) x₀ hx₀T hx₀_zero (by omega)
        norm_num at h24; exact h24
    · push Not at hge9
      obtain ⟨x₀, hx₀T, hx₀_m8⟩ := hall7
      have hx₀_pos : 0 < (Nb1 ∩ G.neighborFinset x₀).card := by
        have h1 : (Nb1 \ G.neighborFinset x₀).card = Nb1.card - (Nb1 ∩ G.neighborFinset x₀).card := by rw [card_sdiff, inter_comm]
        have h2 := hge9 x₀ hx₀T; omega
      obtain ⟨u₀, hu₀⟩ := card_pos.mp hx₀_pos
      have hu₀Nb1 : u₀ ∈ Nb1 := (mem_inter.mp hu₀).1
      have hx₀u₀ : G.Adj x₀ u₀ := (G.mem_neighborFinset x₀ u₀).mp (mem_inter.mp hu₀).2
      let B := W.filter (fun w => ¬ G.Adj u₀ w)
      have hPu_ge55 : 55 ≤ ((Nb1.erase u₀).powersetCard 2).card := by
        rw [card_powersetCard, card_erase_of_mem hu₀Nb1]
        have : Nat.choose 11 2 ≤ Nat.choose (Nb1.card - 1) 2 := Nat.choose_le_choose 2 (by omega)
        have h55 : Nat.choose 11 2 = 55 := by decide
        omega
      let Cov := insert x₀ (G.neighborFinset x₀ ∩ insert z (T ∪ M))
      have hCov_sub : Cov ⊆ insert z (T ∪ M) := insert_subset (mem_insert_of_mem (mem_union_left _ hx₀T)) inter_subset_right
      have hRem_le4 : (insert z (T ∪ M) \ Cov).card ≤ 4 := by
        have := hCov_ge x₀ hx₀T; rw [card_sdiff, inter_eq_left.mpr hCov_sub]; dsimp only [Cov]; omega
      by_cases hRem3 : (insert z (T ∪ M) \ Cov).card ≤ 3
      · have hB_le17 : B.card ≤ 17 := by have h1 : B.card ≤ W.card := card_le_card (filter_subset _ _); have hTpos : 1 ≤ T.card := card_pos.mpr ⟨x₀, hx₀T⟩; omega
        have hbad := hBadPairs_le u₀ hu₀Nb1 B (Subset.refl _)
        obtain ⟨U0, hU0_sd⟩ := card_pos.mp (show 0 < (((Nb1.erase u₀).powersetCard 2) \
            (((Nb1.erase u₀).powersetCard 2).filter (fun U0 => ∃ w ∈ B, ∀ u ∈ U0, ¬ G.Adj u w))).card by
          rw [card_sdiff, inter_eq_left.mpr (filter_subset _ _)]; omega)
        have hU0Pu := (mem_sdiff.mp hU0_sd).1
        have hU0ok : ∀ w ∈ B, ∃ u ∈ U0, G.Adj u w := by by_contra hno; push Not at hno; exact (mem_sdiff.mp hU0_sd).2 (mem_filter.mpr ⟨hU0Pu, hno⟩)
        obtain ⟨hU0sub, hU0c⟩ := mem_powersetCard.mp hU0Pu
        have hu₀_not : u₀ ∉ U0 := fun h => (mem_erase.mp (hU0sub h)).1 rfl
        refine hClose_D5 x₀ hx₀T u₀ hu₀Nb1 hx₀u₀ (insert u₀ U0) (insert_subset hu₀Nb1 (hU0sub.trans (erase_subset _ _)))
          (mem_insert_self _ _) (by rw [card_insert_of_notMem hu₀_not, hU0c]) (fun w hwW => ?_)
          ⟨∅, empty_subset _, fun _ h => absurd h (notMem_empty _), ?_⟩
        · by_cases hwu : G.Adj u₀ w
          · exact ⟨u₀, mem_insert_self _ _, hwu⟩
          · obtain ⟨u, hu, huv⟩ := hU0ok w (mem_filter.mpr ⟨hwW, hwu⟩); exact ⟨u, mem_insert_of_mem hu, huv⟩
        · rw [card_sdiff, inter_eq_left.mpr hCov_sub] at hRem3; dsimp only [Cov] at hRem3; rw [card_empty, Nat.sub_zero]; omega
      · have hRem4 : (insert z (T ∪ M) \ Cov).card = 4 := by omega
        have hT10 : T.card = 10 := by have := hCov_ge x₀ hx₀T; rw [card_sdiff, inter_eq_left.mpr hCov_sub] at hRem4; dsimp only [Cov] at hRem4; omega
        have hB_le6 : B.card ≤ 6 := by
          have hb1_notB : b₁ ∉ B := fun h => (mem_filter.mp h).2 ((G.mem_neighborFinset b₁ u₀).mp hu₀Nb1).symm
          have hsub : B ⊆ W.erase b₁ := fun w hw => mem_erase.mpr ⟨fun h => hb1_notB (h ▸ hw), (mem_filter.mp hw).1⟩
          have := card_le_card hsub; rw [card_erase_of_mem hb₁W] at this; omega
        have hex_y : ∃ y ∈ insert z (T ∪ M) \ Cov, y ∈ T := by
          by_contra hno; push Not at hno
          have hsub : insert z (T ∪ M) \ Cov ⊆ insert z M := fun v hv => by
            rcases mem_insert.mp (mem_sdiff.mp hv).1 with hvz | hvTM
            · rw [hvz]; exact mem_insert_self _ _
            · rcases mem_union.mp hvTM with hvT | hvM
              · exact absurd hvT (hno v hv)
              · exact mem_insert_of_mem hvM
          have h1 := card_le_card hsub; have h2 := card_insert_le z M; omega
        obtain ⟨y, hyRem, hyT⟩ := hex_y
        have hy_miss8 : ((Nb1.erase u₀) \ G.neighborFinset y).card ≤ 8 :=
          (card_le_card (sdiff_subset_sdiff (erase_subset _ _) (Subset.refl _))).trans (by have := hge9 y hyT; omega)
        let BadW := ((Nb1.erase u₀).powersetCard 2).filter (fun U0 => ∃ w ∈ B, ∀ u ∈ U0, ¬ G.Adj u w)
        let BadY := ((Nb1.erase u₀) \ G.neighborFinset y).powersetCard 2
        have hBadW_le6 : BadW.card ≤ 6 := (hBadPairs_le u₀ hu₀Nb1 B (Subset.refl _)).trans hB_le6
        have hBadY_le28 : BadY.card ≤ 28 := by
          rw [card_powersetCard]
          have : Nat.choose ((Nb1.erase u₀) \ G.neighborFinset y).card 2 ≤ Nat.choose 8 2 := Nat.choose_le_choose 2 hy_miss8
          have h28 : Nat.choose 8 2 = 28 := by decide
          omega
        have hBad_sub : BadW ∪ BadY ⊆ (Nb1.erase u₀).powersetCard 2 := union_subset (filter_subset _ _)
          (fun U0 hU0 => by obtain ⟨hs, hc⟩ := mem_powersetCard.mp hU0; exact mem_powersetCard.mpr ⟨hs.trans sdiff_subset, hc⟩)
        obtain ⟨U0, hU0_sd⟩ := card_pos.mp (show 0 < (((Nb1.erase u₀).powersetCard 2) \ (BadW ∪ BadY)).card by
          rw [card_sdiff, inter_eq_left.mpr hBad_sub]; have := card_union_le BadW BadY; omega)
        have hU0Pu := (mem_sdiff.mp hU0_sd).1
        have hU0_notBadW : U0 ∉ BadW := fun h => (mem_sdiff.mp hU0_sd).2 (mem_union_left _ h)
        have hU0_notBadY : U0 ∉ BadY := fun h => (mem_sdiff.mp hU0_sd).2 (mem_union_right _ h)
        obtain ⟨hU0sub, hU0c⟩ := mem_powersetCard.mp hU0Pu
        have hu₀_not : u₀ ∉ U0 := fun h => (mem_erase.mp (hU0sub h)).1 rfl
        have hU0_hit_y : ∃ u ∈ U0, G.Adj u y := by
          by_contra hno; push Not at hno
          exact hU0_notBadY (mem_powersetCard.mpr ⟨fun u hu => mem_sdiff.mpr ⟨hU0sub hu,
            fun hyu => hno u hu ((G.mem_neighborFinset y u).mp hyu).symm⟩, hU0c⟩)
        refine hClose_D5 x₀ hx₀T u₀ hu₀Nb1 hx₀u₀ (insert u₀ U0) (insert_subset hu₀Nb1 (hU0sub.trans (erase_subset _ _)))
          (mem_insert_self _ _) (by rw [card_insert_of_notMem hu₀_not, hU0c]) (fun w hwW => ?_)
          ⟨{y}, singleton_subset_iff.mpr hyRem, fun v hv => by
            rw [mem_singleton.mp hv]; obtain ⟨u, hu, huy⟩ := hU0_hit_y; exact ⟨u, mem_insert_of_mem hu, huy⟩, ?_⟩
        · by_cases hwu : G.Adj u₀ w
          · exact ⟨u₀, mem_insert_self _ _, hwu⟩
          · by_contra hno; push Not at hno
            exact hU0_notBadW (mem_filter.mpr ⟨hU0Pu, w, mem_filter.mpr ⟨hwW, hwu⟩, fun u hu => hno u (mem_insert_of_mem hu)⟩)
        · rw [card_sdiff, inter_eq_left.mpr hCov_sub] at hRem4; dsimp only [Cov] at hRem4; rw [card_singleton]; omega

end WOWII190
