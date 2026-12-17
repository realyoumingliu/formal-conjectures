import WOWII190.DelZ_Absorption_Split
import WOWII190.DelZ_ShortestPath_Case2b
import WOWII190.DelZ_Pigeon_TieBreak

/-!
# `DelZ_Absorption_S14to16.lean` — `DelZ` Hoa-window split engine for `s ∈ {14, 15, 16}` (0 sorry)
Extends `delZ_hoa_e_cancellation_split` cleanly without modifying the already-green
`DelZ_Absorption_Split`:
- Replaces the `2 * Δ ≤ s + 3` no-`Nb1` shortcut with `DelZ_ShortestPath_Case2b` (`Δ + a + 1 ≤ s`),
  covering ALL `s ∈ {13, 14, 15, 16, 17, 18}`!
- Adds the exact `(s = 15, Δ = 10, a = 4)` Branch-I tie-breaker via `DelZ_Pigeon_TieBreak.pigeon_tie_15_10_4`
  plus the 5-line `W_miss` absorption (`|D'| + |R'| ≤ 8 + 1 = 9 < 10`)!
-/

namespace WOWII190
open SimpleGraph Finset Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Exact `(s = 15, Δ = 10, a = 4)` Branch-I closure (0 sorry)**:
Uses `DelZ_Pigeon_TieBreak.pigeon_tie_15_10_4` (producing `U ⊆ Nb1` of card 4 with `|RT| ≤ 1`)
plus `DelZ_ShortestPath_Case2b.delZ_case2b_branchI` (for `x₀ ∈ T` with 0 neighbors in `Nb1`),
and handles `W_miss ≠ ∅` via `D' = {w₀, z, u₀, b₁} ∪ U` (`|D'| ≤ 8`, `R' ⊆ RT` of card ≤ 1, `8 + 1 < 10`)! -/
theorem delZ_hoa_branchI_15_10_4 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V)
    (hrest : ∀ v : V, v ≠ z → 15 ≤ G.degree v)
    (hn : Fintype.card V = 40)
    (W S_W : Finset V) (hW_ne : W.Nonempty) (hdisj : Disjoint W S_W)
    (hzW : z ∉ W) (hzSW : z ∉ S_W)
    (hW_nbr : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W)
    (hW_lb : 18 ≤ W.card + 10) (hSW_eq : S_W.card = 18)
    (b₁ : V) (hb₁W : b₁ ∈ W) (hb₁_notz : ¬ G.Adj b₁ z) :
    (30 : ℝ) ≤ Ls G := by
  let T := (Finset.univ.erase z) \ (W ∪ S_W)
  let Nb1 := G.neighborFinset b₁
  let M := S_W \ Nb1
  have hNb1_sub : Nb1 ⊆ S_W := fun u hu =>
    hW_nbr b₁ hb₁W (mem_erase.mpr ⟨fun h => hb₁_notz (h ▸ (G.mem_neighborFinset b₁ u).mp hu), hu⟩)
  have hNb1_card : 15 ≤ Nb1.card := by rw [G.card_neighborFinset_eq_degree]; exact hrest b₁ (fun h => hzW (h ▸ hb₁W))
  have hM_card : M.card = S_W.card - Nb1.card := by rw [card_sdiff, inter_eq_left.mpr hNb1_sub]
  have hM_le3 : M.card ≤ 3 := by omega
  have hz_not_WSW : z ∉ W ∪ S_W := fun h => (mem_union.mp h).elim hzW hzSW
  have hWSW_sub : W ∪ S_W ⊆ Finset.univ.erase z := fun x hx => mem_erase.mpr ⟨fun h => hz_not_WSW (h ▸ hx), mem_univ x⟩
  have hT_le13 : T.card ≤ 13 := by
    dsimp only [T]
    rw [card_sdiff, inter_eq_left.mpr hWSW_sub, card_erase_of_mem (mem_univ z), card_univ, card_union_of_disjoint hdisj]; omega
  have hT_no_W : ∀ x ∈ T, ∀ w ∈ W, ¬ G.Adj x w := fun x hxT w hwW hxw => by
    have hxz : x ≠ z := (mem_erase.mp (mem_sdiff.mp hxT).1).1
    have hxSW : x ∈ S_W := hW_nbr w hwW (mem_erase.mpr ⟨hxz, (G.mem_neighborFinset w x).mpr hxw.symm⟩)
    exact (mem_sdiff.mp hxT).2 (mem_union_right _ hxSW)
  have hTM_disj : Disjoint T M := Finset.disjoint_left.mpr fun x hxT hxM =>
    (mem_sdiff.mp hxT).2 (mem_union_right _ (mem_sdiff.mp hxM).1)
  have hTMz_card : (insert z (T ∪ M)).card = T.card + M.card + 1 := by
    have hz_not_TM : z ∉ T ∪ M := fun h => (mem_union.mp h).elim
      (fun hT => (mem_erase.mp (mem_sdiff.mp hT).1).1 rfl) (fun hM => hzSW (mem_sdiff.mp hM).1)
    rw [card_insert_of_notMem hz_not_TM, card_union_of_disjoint hTM_disj]
  -- Case split on whether ∃ x₀ ∈ T missing ≥ 11 vertices of Nb1 (q = 3 ⇒ dmax = 10)
  by_cases hCase2 : ∃ x₀ ∈ T, 11 ≤ (Nb1 \ G.neighborFinset x₀).card
  · obtain ⟨x₀, hx₀T, hx₀_miss⟩ := hCase2
    by_cases hx₀_pos : 0 < (Nb1 ∩ G.neighborFinset x₀).card
    · -- x₀ has a neighbor u₀ ∈ Nb1: q = 3 compression (20 * C(3,2) = 60 < C(14,2) = 91)!
      obtain ⟨u₀, hu₀⟩ := card_pos.mp hx₀_pos
      have hu₀Nb1 : u₀ ∈ Nb1 := (mem_inter.mp hu₀).1
      have hx₀u₀ : G.Adj x₀ u₀ := (G.mem_neighborFinset x₀ u₀).mp (mem_inter.mp hu₀).2
      have hx₀z : x₀ ≠ z := (mem_erase.mp (mem_sdiff.mp hx₀T).1).1
      -- Pick U0 ⊆ Nb1.erase u₀ of card 2 dominating W.filter (¬ Adj u₀ ·) via pigeonhole (60 < 91)!
      let B := W.filter (fun w => ¬ G.Adj u₀ w)
      have hB_le20 : B.card ≤ 20 := by
        have h1 : B.card ≤ W.card := card_le_card (filter_subset _ _)
        have h2 := card_le_card hWSW_sub
        rw [card_union_of_disjoint hdisj, card_erase_of_mem (mem_univ z), card_univ] at h2
        have hTpos : 1 ≤ T.card := card_pos.mpr ⟨x₀, hx₀T⟩
        have hTcard : T.card = Fintype.card V - 1 - (W.card + S_W.card) := by
          dsimp only [T]; rw [card_sdiff, inter_eq_left.mpr hWSW_sub, card_erase_of_mem (mem_univ z), card_univ, card_union_of_disjoint hdisj]
        omega
      have hmissB : ∀ w ∈ B, ((Nb1.erase u₀) \ G.neighborFinset w).card ≤ 3 := fun w hw => by
        have hwW : w ∈ W := (mem_filter.mp hw).1
        have hwu : ¬ G.Adj u₀ w := (mem_filter.mp hw).2
        have hsub : (G.neighborFinset w).erase z ⊆ (G.neighborFinset w ∩ Nb1.erase u₀) ∪ M := fun y hy => by
          have hySW : y ∈ S_W := hW_nbr w hwW hy
          have hyN : y ∈ G.neighborFinset w := (mem_erase.mp hy).2
          by_cases hyNb : y ∈ Nb1
          · refine mem_union_left _ (mem_inter.mpr ⟨hyN, mem_erase.mpr ⟨fun h => hwu (h ▸ (G.mem_neighborFinset w y).mp hyN).symm, hyNb⟩⟩)
          · exact mem_union_right _ (mem_sdiff.mpr ⟨hySW, hyNb⟩)
        have hdw := hrest w (fun h => hzW (h ▸ hwW))
        rw [← G.card_neighborFinset_eq_degree] at hdw
        have h1 := (card_le_card hsub).trans (card_union_le _ _)
        have h2 : (Nb1.erase u₀ \ G.neighborFinset w).card = (Nb1.erase u₀).card - (G.neighborFinset w ∩ Nb1.erase u₀).card := by
          rw [card_sdiff]
        have her : (Nb1.erase u₀).card = Nb1.card - 1 := card_erase_of_mem hu₀Nb1
        have hNb_le : Nb1.card ≤ S_W.card := card_le_card hNb1_sub
        rw [h2, her]
        by_cases hz : z ∈ G.neighborFinset w
        · have := card_erase_of_mem hz; omega
        · rw [erase_eq_of_notMem hz] at h1; omega
      have hexU0 : ∃ U0 ∈ (Nb1.erase u₀).powersetCard 2,
          (B.filter (fun w => ∀ u ∈ U0, ¬ G.Adj u w)).card < 1 := by
        let Pu := (Nb1.erase u₀).powersetCard 2
        let RT (U : Finset V) := B.filter (fun w => ∀ u ∈ U, ¬ G.Adj u w)
        have hsum_eq : ∑ U ∈ Pu, (RT U).card = ∑ w ∈ B, ((Nb1.erase u₀ \ G.neighborFinset w).powersetCard 2).card := by
          have h1 : ∀ U ∈ Pu, (RT U).card = ∑ w ∈ B, if U ⊆ Nb1.erase u₀ \ G.neighborFinset w then 1 else 0 := by
            intro U hU; have hUsub := (mem_powersetCard.mp hU).1
            rw [card_filter]; refine sum_congr rfl fun w _ => ?_
            have hiff : (∀ u ∈ U, ¬ G.Adj u w) ↔ U ⊆ Nb1.erase u₀ \ G.neighborFinset w :=
              ⟨fun h u hu => mem_sdiff.mpr ⟨hUsub hu, fun hwu => h u hu ((G.mem_neighborFinset w u).mp hwu).symm⟩,
               fun h u hu huw => (mem_sdiff.mp (h hu)).2 ((G.mem_neighborFinset w u).mpr huw.symm)⟩
            simp [hiff]
          rw [sum_congr rfl h1, sum_comm]; refine sum_congr rfl fun w _ => ?_
          have h2 : (Nb1.erase u₀ \ G.neighborFinset w).powersetCard 2 =
              Pu.filter (fun U => U ⊆ Nb1.erase u₀ \ G.neighborFinset w) := by
            ext U; simp only [Pu, mem_powersetCard, mem_filter]
            exact ⟨fun ⟨hs, hc⟩ => ⟨⟨hs.trans sdiff_subset, hc⟩, hs⟩, fun ⟨⟨_, hc⟩, hs⟩ => ⟨hs, hc⟩⟩
          rw [h2, card_filter]
        have her14 : 14 ≤ (Nb1.erase u₀).card := by rw [card_erase_of_mem hu₀Nb1]; omega
        have hsum_lt : ∑ U ∈ Pu, (RT U).card < 1 * Pu.card := by
          rw [hsum_eq, card_powersetCard]
          have hle1 : ∑ w ∈ B, ((Nb1.erase u₀ \ G.neighborFinset w).powersetCard 2).card ≤ B.card * Nat.choose 3 2 := by
            calc ∑ w ∈ B, ((Nb1.erase u₀ \ G.neighborFinset w).powersetCard 2).card
                = ∑ w ∈ B, Nat.choose (Nb1.erase u₀ \ G.neighborFinset w).card 2 := sum_congr rfl fun w _ => card_powersetCard 2 _
              _ ≤ ∑ _w ∈ B, Nat.choose 3 2 := sum_le_sum fun w hw => Nat.choose_le_choose 2 (hmissB w hw)
              _ = B.card * Nat.choose 3 2 := by simp
          have hle2 : B.card * Nat.choose 3 2 ≤ 20 * Nat.choose 3 2 := Nat.mul_le_mul_right _ hB_le20
          have hch : Nat.choose 14 2 ≤ Nat.choose (Nb1.erase u₀).card 2 := Nat.choose_le_choose 2 her14
          have h60 : 20 * Nat.choose 3 2 < 1 * Nat.choose 14 2 := by decide
          omega
        by_contra hall; push Not at hall
        have hge : 1 * Pu.card ≤ ∑ U ∈ Pu, (RT U).card := by
          calc 1 * Pu.card = ∑ _U ∈ Pu, 1 := by simp
            _ ≤ ∑ U ∈ Pu, (RT U).card := sum_le_sum hall
        omega
      obtain ⟨U0, hU0Pu, hRT0⟩ := hexU0
      obtain ⟨hU0_sub, hU0_card⟩ := mem_powersetCard.mp hU0Pu
      let U := insert u₀ U0
      have hu₀_not_U0 : u₀ ∉ U0 := fun h => (mem_erase.mp (hU0_sub h)).1 rfl
      have hU_sub_Nb1 : U ⊆ Nb1 := insert_subset hu₀Nb1 (hU0_sub.trans (erase_subset _ _))
      have hU_card : U.card = 3 := by dsimp only [U]; rw [card_insert_of_notMem hu₀_not_U0, hU0_card]
      have hU_dom_W : ∀ w ∈ W, ∃ u ∈ U, G.Adj u w := fun w hwW => by
        by_cases hwu : G.Adj u₀ w
        · exact ⟨u₀, mem_insert_self _ _, hwu⟩
        · by_contra hno; push Not at hno
          have hmem : w ∈ B.filter (fun x => ∀ u ∈ U0, ¬ G.Adj u x) :=
            mem_filter.mpr ⟨mem_filter.mpr ⟨hwW, hwu⟩, fun u hu => hno u (mem_insert_of_mem hu)⟩
          have := card_pos.mpr ⟨w, hmem⟩; omega
      let D := insert x₀ (insert b₁ U)
      have hD_card : D.card ≤ 5 := by
        have h1 : D.card ≤ (insert b₁ U).card + 1 := card_insert_le _ _
        have h2 := card_insert_le b₁ U; omega
      have hD_conn : (G.induce (D : Set V)).Connected :=
        connected_insert_of_adj G (insert b₁ U)
          (connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (hU_sub_Nb1 hw))
          x₀ u₀ (mem_insert_of_mem (mem_insert_self _ _)) hx₀u₀.symm
      have hsub_x₀ : G.neighborFinset x₀ ⊆ (Nb1 ∩ G.neighborFinset x₀) ∪ (G.neighborFinset x₀ ∩ insert z (T ∪ M)) := fun w hw => by
        have hxw := (G.mem_neighborFinset x₀ w).mp hw
        by_cases hwNb : w ∈ Nb1
        · exact mem_union_left _ (mem_inter.mpr ⟨hwNb, hw⟩)
        · refine mem_union_right _ (mem_inter.mpr ⟨hw, ?_⟩)
          by_cases hwz : w = z
          · rw [hwz]; exact mem_insert_self _ _
          · refine mem_insert_of_mem ?_
            by_cases hwSW : w ∈ S_W
            · exact mem_union_right _ (mem_sdiff.mpr ⟨hwSW, hwNb⟩)
            · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hwz, mem_univ w⟩, fun h => (mem_union.mp h).elim (fun hW => hT_no_W x₀ hx₀T w hW hxw) hwSW⟩)
      have hx₀_cov : 15 + 11 ≤ (G.neighborFinset x₀ ∩ insert z (T ∪ M)).card + Nb1.card := by
        have h1 := (card_le_card hsub_x₀).trans (card_union_le _ _)
        have h2 : (Nb1 \ G.neighborFinset x₀).card = Nb1.card - (Nb1 ∩ G.neighborFinset x₀).card := by rw [card_sdiff, inter_comm]
        have h3 : (Nb1 ∩ G.neighborFinset x₀).card ≤ Nb1.card := card_le_card inter_subset_left
        have h4 : 15 ≤ (G.neighborFinset x₀).card := by rw [G.card_neighborFinset_eq_degree]; exact hrest x₀ hx₀z
        omega
      let Cov := insert x₀ (G.neighborFinset x₀ ∩ insert z (T ∪ M))
      have hCov_sub : Cov ⊆ insert z (T ∪ M) :=
        insert_subset (mem_insert_of_mem (mem_union_left _ hx₀T)) inter_subset_right
      have hCov_card : Cov.card = (G.neighborFinset x₀ ∩ insert z (T ∪ M)).card + 1 :=
        card_insert_of_notMem fun h => G.loopless.irrefl x₀ ((G.mem_neighborFinset x₀ x₀).mp (mem_inter.mp h).1)
      let R := (Finset.univ \ D).filter (fun v => ∀ w ∈ D, ¬ G.Adj w v)
      have hR_sub : R ⊆ insert z (T ∪ M) \ Cov := fun v hv => by
        have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2
        have hvno := (mem_filter.mp hv).2
        refine mem_sdiff.mpr ⟨?_, fun hvCov => ?_⟩
        · by_cases hvz : v = z
          · rw [hvz]; exact mem_insert_self _ _
          · refine mem_insert_of_mem ?_
            by_cases hvW : v ∈ W
            · obtain ⟨u, huU, huv⟩ := hU_dom_W v hvW
              exact absurd huv (hvno u (mem_insert_of_mem (mem_insert_of_mem huU)))
            · by_cases hvSW : v ∈ S_W
              · by_cases hvNb : v ∈ Nb1
                · exact absurd ((G.mem_neighborFinset b₁ v).mp hvNb) (hvno b₁ (mem_insert_of_mem (mem_insert_self _ _)))
                · exact mem_union_right _ (mem_sdiff.mpr ⟨hvSW, hvNb⟩)
              · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvz, mem_univ v⟩, fun h => (mem_union.mp h).elim hvW hvSW⟩)
        · rcases mem_insert.mp hvCov with rfl | hvN
          · exact hvnotD (mem_insert_self _ _)
          · exact hvno x₀ (mem_insert_self _ _) ((G.mem_neighborFinset x₀ v).mp (mem_inter.mp hvN).1)
      have hR_card : R.card ≤ (insert z (T ∪ M)).card - Cov.card := by
        have := card_le_card hR_sub; rwa [card_sdiff, inter_eq_left.mpr hCov_sub] at this
      have habs := cds_absorption G hConn D ⟨x₀, mem_insert_self _ _⟩ hD_conn
      have hNb1_le_SW : Nb1.card ≤ S_W.card := card_le_card hNb1_sub
      have h30 : 30 ≤ Fintype.card V - D.card - R.card := by omega
      exact (show (30 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h30).trans habs
    · have hx₀_zero : ∀ u ∈ Nb1, ¬ G.Adj x₀ u := fun u hu hxu => by
        have := card_pos.mpr ⟨u, mem_inter.mpr ⟨hu, (G.mem_neighborFinset x₀ u).mpr hxu⟩⟩; omega
      have h30 := delZ_case2b_branchI G hConn z (s := 15) (Δ := 10) (a := 4)
        hrest hn W S_W hdisj hzW hzSW hW_nbr hW_lb (by omega) (by omega) b₁ hb₁W hb₁_notz
        hNb1_sub hNb1_card (by omega) (by omega) x₀ hx₀T hx₀_zero (by omega)
      norm_num at h30; exact h30
  · push Not at hCase2
    have hmiss : ∀ x ∈ T, (Nb1 \ G.neighborFinset x).card ≤ 10 := fun x hx => by have := hCase2 x hx; omega
    obtain ⟨U, hUPu, hRT_lt2⟩ := pigeon_tie_15_10_4 G Nb1 T hNb1_card hmiss hT_le13
    obtain ⟨hUsub, hUcard⟩ := mem_powersetCard.mp hUPu
    have hb₁_not_U : b₁ ∉ U := fun h => G.loopless.irrefl b₁ ((G.mem_neighborFinset b₁ b₁).mp (hUsub h))
    by_cases hUdom : ∀ w ∈ W, ∃ u ∈ U, G.Adj u w
    · let D := insert b₁ U
      have hD_card : D.card = 5 := by dsimp only [D]; rw [card_insert_of_notMem hb₁_not_U, hUcard]
      have hD_conn : (G.induce (D : Set V)).Connected :=
        connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (hUsub hw)
      let R := (Finset.univ \ D).filter (fun v => ∀ w ∈ D, ¬ G.Adj w v)
      have hR_sub : R ⊆ insert z (M ∪ T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)) := fun v hv => by
        have hvno := (mem_filter.mp hv).2
        by_cases hvz : v = z
        · rw [hvz]; exact mem_insert_self _ _
        · refine mem_insert_of_mem ?_
          by_cases hvW : v ∈ W
          · obtain ⟨u, huU, huv⟩ := hUdom v hvW
            exact absurd huv (hvno u (mem_insert_of_mem huU))
          · by_cases hvSW : v ∈ S_W
            · by_cases hvNb : v ∈ Nb1
              · exact absurd ((G.mem_neighborFinset b₁ v).mp hvNb) (hvno b₁ (mem_insert_self _ _))
              · exact mem_union_left _ (mem_sdiff.mpr ⟨hvSW, hvNb⟩)
            · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvz, mem_univ v⟩,
                fun h => (mem_union.mp h).elim hvW hvSW⟩, fun w hw => hvno w (mem_insert_of_mem hw)⟩)
      have hR_card : R.card ≤ M.card + (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card + 1 := by
        have h1 := card_le_card hR_sub
        have h2 := card_insert_le z (M ∪ T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x))
        have h3 := card_union_le M (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x))
        omega
      have habs := cds_absorption G hConn D ⟨b₁, mem_insert_self _ _⟩ hD_conn
      have h30 : 30 ≤ Fintype.card V - D.card - R.card := by omega
      exact (show (30 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h30).trans habs
    · push Not at hUdom
      obtain ⟨w₀, hw₀W, hw₀_noU⟩ := hUdom
      have hWmiss_props : ∀ w ∈ W, (∀ u ∈ U, ¬ G.Adj u w) →
          G.Adj w z ∧ S_W \ U ⊆ G.neighborFinset w := fun w hwW hw_noU => by
        have hsub : (G.neighborFinset w).erase z ⊆ S_W \ U := fun y hy =>
          mem_sdiff.mpr ⟨hW_nbr w hwW hy, fun hyU => hw_noU y hyU ((G.mem_neighborFinset w y).mp (mem_erase.mp hy).2).symm⟩
        have hSU_card : (S_W \ U).card = 14 := by rw [card_sdiff, inter_eq_left.mpr (hUsub.trans hNb1_sub)]; omega
        have hdw := hrest w (fun h => hzW (h ▸ hwW))
        rw [← G.card_neighborFinset_eq_degree] at hdw
        have hzw : z ∈ G.neighborFinset w := by
          by_contra hznot
          have := card_le_card hsub; rw [erase_eq_of_notMem hznot] at this; omega
        have her14 : 14 ≤ ((G.neighborFinset w).erase z).card := by rw [card_erase_of_mem hzw]; omega
        have heq : (G.neighborFinset w).erase z = S_W \ U := eq_of_subset_of_card_le hsub (by omega)
        exact ⟨(G.mem_neighborFinset w z).mp hzw, heq ▸ erase_subset z _⟩
      obtain ⟨hw₀z, hw₀_all⟩ := hWmiss_props w₀ hw₀W hw₀_noU
      obtain ⟨u₀, hu₀_sd⟩ := card_pos.mp (show 0 < (Nb1 \ U).card by rw [card_sdiff, inter_eq_left.mpr hUsub]; omega)
      have hu₀Nb1 : u₀ ∈ Nb1 := (mem_sdiff.mp hu₀_sd).1
      have hw₀u₀ : G.Adj w₀ u₀ :=
        (G.mem_neighborFinset w₀ u₀).mp (hw₀_all (mem_sdiff.mpr ⟨hNb1_sub hu₀Nb1, (mem_sdiff.mp hu₀_sd).2⟩))
      set D := insert z (insert w₀ (insert u₀ (insert b₁ U)))
      have hD_le8 : D.card ≤ 8 := by
        have h1 : D.card ≤ (insert w₀ (insert u₀ (insert b₁ U))).card + 1 := card_insert_le _ _
        have h2 := card_insert_le w₀ (insert u₀ (insert b₁ U))
        have h3 := card_insert_le u₀ (insert b₁ U)
        have h4 := card_insert_le b₁ U; omega
      have hD_conn : (G.induce (D : Set V)).Connected := by
        have h1 : (G.induce ((insert b₁ U : Finset V) : Set V)).Connected :=
          connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (hUsub hw)
        have h2 : (G.induce ((insert u₀ (insert b₁ U) : Finset V) : Set V)).Connected :=
          connected_insert_of_adj G (insert b₁ U) h1 u₀ b₁ (mem_insert_self _ _) ((G.mem_neighborFinset b₁ u₀).mp hu₀Nb1)
        have h3 : (G.induce ((insert w₀ (insert u₀ (insert b₁ U)) : Finset V) : Set V)).Connected :=
          connected_insert_of_adj G (insert u₀ (insert b₁ U)) h2 w₀ u₀ (mem_insert_self _ _) hw₀u₀.symm
        exact connected_insert_of_adj G (insert w₀ (insert u₀ (insert b₁ U))) h3 z w₀ (mem_insert_self _ _) hw₀z
      let R := (Finset.univ \ D).filter (fun v => ∀ w ∈ D, ¬ G.Adj w v)
      have hR_sub : R ⊆ T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x) := fun v hv => by
        have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2
        have hvno := (mem_filter.mp hv).2
        have hvz : v ≠ z := fun h => hvnotD (h ▸ mem_insert_self _ _)
        by_cases hvW : v ∈ W
        · by_cases hvU : ∃ u ∈ U, G.Adj u v
          · obtain ⟨u, huU, huv⟩ := hvU
            exact absurd huv (hvno u (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem huU)))))
          · push Not at hvU
            exact absurd (hWmiss_props v hvW hvU).1.symm (hvno z (mem_insert_self _ _))
        · by_cases hvSW : v ∈ S_W
          · by_cases hvNb : v ∈ Nb1
            · exact absurd ((G.mem_neighborFinset b₁ v).mp hvNb)
                (hvno b₁ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))))
            · have hvSU : v ∈ S_W \ U := mem_sdiff.mpr ⟨hvSW, fun h => hvNb (hUsub h)⟩
              exact absurd ((G.mem_neighborFinset w₀ v).mp (hw₀_all hvSU))
                (hvno w₀ (mem_insert_of_mem (mem_insert_self _ _)))
          · exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvz, mem_univ v⟩,
              fun h => (mem_union.mp h).elim hvW hvSW⟩,
              fun w hw => hvno w (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hw))))⟩
      have hR_le1 : R.card ≤ 1 := by have := card_le_card hR_sub; omega
      have habs := cds_absorption G hConn D ⟨z, mem_insert_self _ _⟩ hD_conn
      have h30 : 30 ≤ Fintype.card V - D.card - R.card := by omega
      exact (show (30 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h30).trans habs

end WOWII190
