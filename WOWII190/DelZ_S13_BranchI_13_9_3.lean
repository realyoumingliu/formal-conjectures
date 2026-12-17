import WOWII190.DelZ_Absorption_Split

/-!
# `DelZ_S13_BranchI_13_9_3.lean` — Zero-tiebreak closure of `(s = 13, Δ = 9, a = 3)` (0 sorry)
Closes Branch I at `(s = 13, Δ = 9, a = 3)` (`n = 35, |S_W| = 15, b₁ ∈ W \ N_G(z)`):
- If `|T| ≤ 11` or `|Nb1| ≥ 14`: standard pigeonhole `11 * C(9,4) = 1386 < 2 * C(13,4) = 1430`
  (or `12 * C(9,4) = 1512 < 2 * C(14,4) = 2002`) + `q = 3` Case 2 (`18 < 66`).
- If `|T| = 12, |Nb1| = 13, |M| = 2, |W| = 7`:
  * If `∀ x ∈ T, (Nb1 \ N(x)).card ≤ 8`: `12 * C(8,4) = 840 < 2 * C(13,4) = 1430`!
  * Otherwise `∃ x₀ ∈ T, 9 ≤ (Nb1 \ N(x₀)).card`: pick `u₀ ∈ Nb1 ∩ N(x₀)` (else `delZ_case2b_branchI`).
    Among all `C(12,2) = 66` pairs `U0 ⊆ Nb1.erase u₀`, at most `6` miss some `w ∈ W \ N(u₀)` and
    at most `C(9,2) = 36` miss an uncovered `y ∈ T \ Cov`; since `36 + 6 = 42 < 66`,
    `D = {x₀, b₁, u₀} ∪ U0` has `|D| ≤ 5` and `|R| ≤ 4`, giving `|D| + |R| ≤ 9 = Δ`!
-/

namespace WOWII190
open SimpleGraph Finset Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem delZ_hoa_branchI_13_9_3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V)
    (hrest : ∀ v : V, v ≠ z → 13 ≤ G.degree v)
    (hn : Fintype.card V = 35)
    (W S_W : Finset V) (hW_ne : W.Nonempty) (hdisj : Disjoint W S_W)
    (hzW : z ∉ W) (hzSW : z ∉ S_W)
    (hW_nbr : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W)
    (hW_lb : 16 ≤ W.card + 9) (hSW_eq : S_W.card = 15)
    (b₁ : V) (hb₁W : b₁ ∈ W) (hb₁_notz : ¬ G.Adj b₁ z) :
    (26 : ℝ) ≤ Ls G := by
  let T := (Finset.univ.erase z) \ (W ∪ S_W)
  let Nb1 := G.neighborFinset b₁
  let M := S_W \ Nb1
  have hNb1_sub : Nb1 ⊆ S_W := fun u hu =>
    hW_nbr b₁ hb₁W (mem_erase.mpr ⟨fun h => hb₁_notz (h ▸ (G.mem_neighborFinset b₁ u).mp hu), hu⟩)
  have hNb1_card : 13 ≤ Nb1.card := by rw [G.card_neighborFinset_eq_degree]; exact hrest b₁ (fun h => hzW (h ▸ hb₁W))
  have hM_card : M.card = S_W.card - Nb1.card := by rw [card_sdiff, inter_eq_left.mpr hNb1_sub]
  have hM_le2 : M.card ≤ 2 := by omega
  have hz_not_WSW : z ∉ W ∪ S_W := fun h => (mem_union.mp h).elim hzW hzSW
  have hWSW_sub : W ∪ S_W ⊆ Finset.univ.erase z := fun x hx => mem_erase.mpr ⟨fun h => hz_not_WSW (h ▸ hx), mem_univ x⟩
  have hT_card_eq : T.card = 34 - (W.card + 15) := by
    dsimp only [T]
    rw [card_sdiff, inter_eq_left.mpr hWSW_sub, card_erase_of_mem (mem_univ z), card_univ, card_union_of_disjoint hdisj]; omega
  have hT_le12 : T.card ≤ 12 := by omega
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
  have hW_hit_4 : ∀ U : Finset V, U ⊆ S_W → 4 ≤ U.card → ∀ w ∈ W, ∃ u ∈ U, G.Adj u w := fun U hUsub hU4 w hwW => by
    by_contra hno; push Not at hno
    have hsub : (G.neighborFinset w).erase z ⊆ S_W \ U := fun u hu =>
      mem_sdiff.mpr ⟨hW_nbr w hwW hu, fun huU => hno u huU ((G.mem_neighborFinset w u).mp (mem_erase.mp hu).2).symm⟩
    have hle := card_le_card hsub; rw [card_sdiff, inter_eq_left.mpr hUsub] at hle
    have hdw := hrest w (fun h => hzW (h ▸ hwW)); rw [← G.card_neighborFinset_eq_degree] at hdw
    by_cases hz : z ∈ G.neighborFinset w
    · have := card_erase_of_mem hz; omega
    · rw [erase_eq_of_notMem hz] at hle; omega
  -- Helper: standard powersetCard pigeonhole on Nb1 of size 4 giving ∃ U ∈ Nb1.powersetCard 4, |RT U| < 2
  have hPigeon4 : ∀ (dmax c : ℕ), (∀ x ∈ T, (Nb1 \ G.neighborFinset x).card ≤ dmax) →
      T.card ≤ c → c * Nat.choose dmax 4 < 2 * Nat.choose Nb1.card 4 → (26 : ℝ) ≤ Ls G := by
    intro dmax c hmiss hTc hineq
    let Pu := Nb1.powersetCard 4
    let RT (U : Finset V) := T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)
    have hsum_eq : ∑ U ∈ Pu, (RT U).card = ∑ x ∈ T, ((Nb1 \ G.neighborFinset x).powersetCard 4).card := by
      have h1 : ∀ U ∈ Pu, (RT U).card = ∑ x ∈ T, if U ⊆ Nb1 \ G.neighborFinset x then 1 else 0 := by
        intro U hU; have hUsub := (mem_powersetCard.mp hU).1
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
    have hexU : ∃ U ∈ Pu, (RT U).card < 2 := by
      by_contra hall; push Not at hall
      have hge : 2 * Pu.card ≤ ∑ U ∈ Pu, (RT U).card := by
        calc 2 * Pu.card = ∑ _U ∈ Pu, 2 := by simp [mul_comm]
          _ ≤ ∑ U ∈ Pu, (RT U).card := sum_le_sum hall
      have hle1 : ∑ x ∈ T, ((Nb1 \ G.neighborFinset x).powersetCard 4).card ≤ T.card * Nat.choose dmax 4 := by
        calc ∑ x ∈ T, ((Nb1 \ G.neighborFinset x).powersetCard 4).card
            = ∑ x ∈ T, Nat.choose (Nb1 \ G.neighborFinset x).card 4 := sum_congr rfl fun x _ => card_powersetCard 4 _
          _ ≤ ∑ _x ∈ T, Nat.choose dmax 4 := sum_le_sum fun x hx => Nat.choose_le_choose 4 (hmiss x hx)
          _ = T.card * Nat.choose dmax 4 := by simp
      have hle2 : T.card * Nat.choose dmax 4 ≤ c * Nat.choose dmax 4 := Nat.mul_le_mul_right _ hTc
      have hPu : Pu.card = Nat.choose Nb1.card 4 := card_powersetCard 4 Nb1
      omega
    obtain ⟨U, hUPu, hRT_lt⟩ := hexU
    obtain ⟨hUsub, hUcard⟩ := mem_powersetCard.mp hUPu
    have hb₁_not_U : b₁ ∉ U := fun h => G.loopless.irrefl b₁ ((G.mem_neighborFinset b₁ b₁).mp (hUsub h))
    let D := insert b₁ U
    have hD_card : D.card = 5 := by dsimp only [D]; rw [card_insert_of_notMem hb₁_not_U, hUcard]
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
      have h1 := card_le_card hR_sub
      have h2 := card_insert_le z (M ∪ RT U)
      have h3 := card_union_le M (RT U); omega
    have habs := cds_absorption G hConn D ⟨b₁, mem_insert_self _ _⟩ hD_conn
    have h26 : 26 ≤ Fintype.card V - D.card - R.card := by omega
    exact (show (26 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h26).trans habs
  -- Helper: given u₀ ∈ Nb1, every w ∈ W \ N(u₀) misses ≤ 2 of Nb1.erase u₀
  have hmissB_gen : ∀ u₀ ∈ Nb1, ∀ w ∈ W.filter (fun w => ¬ G.Adj u₀ w),
      ((Nb1.erase u₀) \ G.neighborFinset w).card ≤ 2 := fun u₀ hu₀Nb1 w hw => by
    have hwW : w ∈ W := (mem_filter.mp hw).1
    have hwu : ¬ G.Adj u₀ w := (mem_filter.mp hw).2
    have hsub : (G.neighborFinset w).erase z ⊆ (G.neighborFinset w ∩ Nb1.erase u₀) ∪ M := fun y hy => by
      have hySW : y ∈ S_W := hW_nbr w hwW hy
      have hyN : y ∈ G.neighborFinset w := (mem_erase.mp hy).2
      by_cases hyNb : y ∈ Nb1
      · exact mem_union_left _ (mem_inter.mpr ⟨hyN, mem_erase.mpr ⟨fun h => hwu (h ▸ (G.mem_neighborFinset w y).mp hyN).symm, hyNb⟩⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hySW, hyNb⟩)
    have hdw := hrest w (fun h => hzW (h ▸ hwW)); rw [← G.card_neighborFinset_eq_degree] at hdw
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h2 : (Nb1.erase u₀ \ G.neighborFinset w).card = (Nb1.erase u₀).card - (G.neighborFinset w ∩ Nb1.erase u₀).card := by rw [card_sdiff]
    have her : (Nb1.erase u₀).card = Nb1.card - 1 := card_erase_of_mem hu₀Nb1
    have hNb_le : Nb1.card ≤ S_W.card := card_le_card hNb1_sub
    rw [h2, her]
    by_cases hz : z ∈ G.neighborFinset w
    · have := card_erase_of_mem hz; omega
    · rw [erase_eq_of_notMem hz] at h1; omega
  -- Helper: given x₀ ∈ T and U ⊆ Nb1 of card 3 dominating W with u₀ ∈ U ∩ N(x₀), build D = {x₀, b₁} ∪ U
  have hClose_D5 : ∀ (x₀ : V), x₀ ∈ T → ∀ (u₀ : V), u₀ ∈ Nb1 → G.Adj x₀ u₀ →
      ∀ (U : Finset V), U ⊆ Nb1 → u₀ ∈ U → U.card = 3 → (∀ w ∈ W, ∃ u ∈ U, G.Adj u w) →
      (∃ (extra : Finset V), extra ⊆ insert z (T ∪ M) \ insert x₀ (G.neighborFinset x₀ ∩ insert z (T ∪ M)) ∧
        (∀ v ∈ extra, ∃ u ∈ U, G.Adj u v) ∧
        (insert z (T ∪ M)).card - (insert x₀ (G.neighborFinset x₀ ∩ insert z (T ∪ M))).card - extra.card ≤ 4) →
      (26 : ℝ) ≤ Ls G := by
    intro x₀ hx₀T u₀ hu₀Nb1 hx₀u₀ U hUsub hu₀U hUcard hU_dom_W ⟨extra, hextra_sub, hextra_dom, hrem_le4⟩
    let D := insert x₀ (insert b₁ U)
    have hD_card : D.card ≤ 5 := by
      have h1 : D.card ≤ (insert b₁ U).card + 1 := card_insert_le _ _
      have h2 := card_insert_le b₁ U; omega
    have hD_conn : (G.induce (D : Set V)).Connected :=
      connected_insert_of_adj G (insert b₁ U)
        (connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (hUsub hw))
        x₀ u₀ (mem_insert_of_mem hu₀U) hx₀u₀.symm
    let Cov := insert x₀ (G.neighborFinset x₀ ∩ insert z (T ∪ M))
    have hCov_sub : Cov ⊆ insert z (T ∪ M) := insert_subset (mem_insert_of_mem (mem_union_left _ hx₀T)) inter_subset_right
    let R := (Finset.univ \ D).filter (fun v => ∀ w ∈ D, ¬ G.Adj w v)
    have hR_sub : R ⊆ (insert z (T ∪ M) \ Cov) \ extra := fun v hv => by
      have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2
      have hvno := (mem_filter.mp hv).2
      refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨?_, fun hvCov => ?_⟩, fun hvEx => ?_⟩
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
      · obtain ⟨u, huU, huv⟩ := hextra_dom v hvEx
        exact hvno u (mem_insert_of_mem (mem_insert_of_mem huU)) huv
    have hR_le4 : R.card ≤ 4 := by
      have h1 := card_le_card hR_sub
      rw [card_sdiff, inter_eq_left.mpr hextra_sub, card_sdiff, inter_eq_left.mpr hCov_sub] at h1
      dsimp only [Cov] at h1
      omega
    have habs := cds_absorption G hConn D ⟨x₀, mem_insert_self _ _⟩ hD_conn
    have h26 : 26 ≤ Fintype.card V - D.card - R.card := by omega
    exact (show (26 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h26).trans habs
  -- Helper: count pairs in (Nb1.erase u₀).powersetCard 2 missing any w ∈ B is ≤ B.card
  have hBadPairs_le : ∀ u₀ ∈ Nb1, ∀ (B : Finset V), B ⊆ W.filter (fun w => ¬ G.Adj u₀ w) →
      (((Nb1.erase u₀).powersetCard 2).filter (fun U0 => ∃ w ∈ B, ∀ u ∈ U0, ¬ G.Adj u w)).card ≤ B.card := by
    intro u₀ hu₀Nb1 B hBsub
    have hsub : ((Nb1.erase u₀).powersetCard 2).filter (fun U0 => ∃ w ∈ B, ∀ u ∈ U0, ¬ G.Adj u w) ⊆
        B.biUnion (fun w => ((Nb1.erase u₀) \ G.neighborFinset w).powersetCard 2) := fun U0 hU0 => by
      obtain ⟨hU0Pu, w, hwB, hwNo⟩ := mem_filter.mp hU0
      obtain ⟨hU0sub, hU0c⟩ := mem_powersetCard.mp hU0Pu
      exact mem_biUnion.mpr ⟨w, hwB, mem_powersetCard.mpr ⟨fun u hu => mem_sdiff.mpr ⟨hU0sub hu,
        fun hwu => hwNo u hu ((G.mem_neighborFinset w u).mp hwu).symm⟩, hU0c⟩⟩
    calc (((Nb1.erase u₀).powersetCard 2).filter (fun U0 => ∃ w ∈ B, ∀ u ∈ U0, ¬ G.Adj u w)).card
        ≤ (B.biUnion (fun w => ((Nb1.erase u₀) \ G.neighborFinset w).powersetCard 2)).card := card_le_card hsub
      _ ≤ ∑ w ∈ B, (((Nb1.erase u₀) \ G.neighborFinset w).powersetCard 2).card := card_biUnion_le
      _ = ∑ w ∈ B, Nat.choose ((Nb1.erase u₀) \ G.neighborFinset w).card 2 := sum_congr rfl fun w _ => card_powersetCard 2 _
      _ ≤ ∑ _w ∈ B, Nat.choose 2 2 := sum_le_sum fun w hw => Nat.choose_le_choose 2 (hmissB_gen u₀ hu₀Nb1 w (hBsub hw))
      _ = B.card := by simp
  have hCov_ge : ∀ x₀ ∈ T, 13 + (Nb1 \ G.neighborFinset x₀).card + 1 ≤
      (insert x₀ (G.neighborFinset x₀ ∩ insert z (T ∪ M))).card + Nb1.card := fun x₀ hx₀T => by
    have hx₀z : x₀ ≠ z := (mem_erase.mp (mem_sdiff.mp hx₀T).1).1
    have hsub : G.neighborFinset x₀ ⊆ (Nb1 ∩ G.neighborFinset x₀) ∪ (G.neighborFinset x₀ ∩ insert z (T ∪ M)) := fun w hw => by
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
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h2 : (Nb1 \ G.neighborFinset x₀).card = Nb1.card - (Nb1 ∩ G.neighborFinset x₀).card := by rw [card_sdiff, inter_comm]
    have h3 : (Nb1 ∩ G.neighborFinset x₀).card ≤ Nb1.card := card_le_card inter_subset_left
    have h4 : 13 ≤ (G.neighborFinset x₀).card := by rw [G.card_neighborFinset_eq_degree]; exact hrest x₀ hx₀z
    have h5 : (insert x₀ (G.neighborFinset x₀ ∩ insert z (T ∪ M))).card = (G.neighborFinset x₀ ∩ insert z (T ∪ M)).card + 1 :=
      card_insert_of_notMem fun h => G.loopless.irrefl x₀ ((G.mem_neighborFinset x₀ x₀).mp (mem_inter.mp h).1)
    omega
  by_cases hge10 : ∃ x₀ ∈ T, 10 ≤ (Nb1 \ G.neighborFinset x₀).card
  · obtain ⟨x₀, hx₀T, hx₀_miss⟩ := hge10
    by_cases hx₀_pos : 0 < (Nb1 ∩ G.neighborFinset x₀).card
    · obtain ⟨u₀, hu₀⟩ := card_pos.mp hx₀_pos
      have hu₀Nb1 : u₀ ∈ Nb1 := (mem_inter.mp hu₀).1
      have hx₀u₀ : G.Adj x₀ u₀ := (G.mem_neighborFinset x₀ u₀).mp (mem_inter.mp hu₀).2
      let B := W.filter (fun w => ¬ G.Adj u₀ w)
      have hB_le18 : B.card ≤ 18 := by
        have h1 : B.card ≤ W.card := card_le_card (filter_subset _ _)
        have hTpos : 1 ≤ T.card := card_pos.mpr ⟨x₀, hx₀T⟩; omega
      have hPu_ge66 : 66 ≤ ((Nb1.erase u₀).powersetCard 2).card := by
        rw [card_powersetCard, card_erase_of_mem hu₀Nb1]
        have : Nat.choose 12 2 ≤ Nat.choose (Nb1.card - 1) 2 := Nat.choose_le_choose 2 (by omega)
        have h66 : Nat.choose 12 2 = 66 := by decide
        omega
      have hbad := hBadPairs_le u₀ hu₀Nb1 B (Subset.refl _)
      obtain ⟨U0, hU0_sd⟩ := card_pos.mp (show 0 < (((Nb1.erase u₀).powersetCard 2) \
          (((Nb1.erase u₀).powersetCard 2).filter (fun U0 => ∃ w ∈ B, ∀ u ∈ U0, ¬ G.Adj u w))).card by
        rw [card_sdiff, inter_eq_left.mpr (filter_subset _ _)]; omega)
      have hU0Pu := (mem_sdiff.mp hU0_sd).1
      have hU0ok : ∀ w ∈ B, ∃ u ∈ U0, G.Adj u w := by
        by_contra hno; push Not at hno
        exact (mem_sdiff.mp hU0_sd).2 (mem_filter.mpr ⟨hU0Pu, hno⟩)
      obtain ⟨hU0sub, hU0c⟩ := mem_powersetCard.mp hU0Pu
      have hu₀_not : u₀ ∉ U0 := fun h => (mem_erase.mp (hU0sub h)).1 rfl
      refine hClose_D5 x₀ hx₀T u₀ hu₀Nb1 hx₀u₀ (insert u₀ U0)
        (insert_subset hu₀Nb1 (hU0sub.trans (erase_subset _ _))) (mem_insert_self _ _)
        (by rw [card_insert_of_notMem hu₀_not, hU0c]) (fun w hwW => ?_) ⟨∅, empty_subset _, fun _ h => absurd h (notMem_empty _), ?_⟩
      · by_cases hwu : G.Adj u₀ w
        · exact ⟨u₀, mem_insert_self _ _, hwu⟩
        · obtain ⟨u, hu, huv⟩ := hU0ok w (mem_filter.mpr ⟨hwW, hwu⟩); exact ⟨u, mem_insert_of_mem hu, huv⟩
      · have := hCov_ge x₀ hx₀T; have hNb_le : Nb1.card ≤ S_W.card := card_le_card hNb1_sub; rw [card_empty, Nat.sub_zero]; omega
    · have hx₀_zero : ∀ u ∈ Nb1, ¬ G.Adj x₀ u := fun u hu hxu =>
        hx₀_pos (card_pos.mpr ⟨u, mem_inter.mpr ⟨hu, (G.mem_neighborFinset x₀ u).mpr hxu⟩⟩)
      have h26 := delZ_case2b_branchI G hConn z (s := 13) (Δ := 9) (a := 3)
        hrest hn W S_W hdisj hzW hzSW hW_nbr hW_lb (by omega) (by omega) b₁ hb₁W hb₁_notz
        hNb1_sub hNb1_card (by omega) (by change M.card ≤ 2; rw [hM_card, hSW_eq]; omega) x₀ hx₀T hx₀_zero (by omega)
      norm_num at h26; exact h26
  · push Not at hge10
    have hmiss9 : ∀ x ∈ T, (Nb1 \ G.neighborFinset x).card ≤ 9 := fun x hx => by have := hge10 x hx; omega
    by_cases hT11 : T.card ≤ 11
    · exact hPigeon4 9 11 hmiss9 hT11 (by
        have h1 : 11 * Nat.choose 9 4 < 2 * Nat.choose 13 4 := by decide
        have h2 : Nat.choose 13 4 ≤ Nat.choose Nb1.card 4 := Nat.choose_le_choose 4 hNb1_card
        omega)
    · by_cases hNb14 : 14 ≤ Nb1.card
      · exact hPigeon4 9 12 hmiss9 hT_le12 (by
          have h1 : 12 * Nat.choose 9 4 < 2 * Nat.choose 14 4 := by decide
          have h2 : Nat.choose 14 4 ≤ Nat.choose Nb1.card 4 := Nat.choose_le_choose 4 hNb14
          omega)
      · have hT12 : T.card = 12 := by omega
        have hNb13 : Nb1.card = 13 := by omega
        have hW7 : W.card = 7 := by omega
        by_cases hmiss8 : ∀ x ∈ T, (Nb1 \ G.neighborFinset x).card ≤ 8
        · exact hPigeon4 8 12 hmiss8 hT_le12 (by rw [hNb13]; decide)
        · push Not at hmiss8
          obtain ⟨x₀, hx₀T, hx₀_m9⟩ := hmiss8
          have hx₀_pos : 0 < (Nb1 ∩ G.neighborFinset x₀).card := by
            have h1 : (Nb1 \ G.neighborFinset x₀).card = Nb1.card - (Nb1 ∩ G.neighborFinset x₀).card := by rw [card_sdiff, inter_comm]
            have h2 := hmiss9 x₀ hx₀T; omega
          obtain ⟨u₀, hu₀⟩ := card_pos.mp hx₀_pos
          have hu₀Nb1 : u₀ ∈ Nb1 := (mem_inter.mp hu₀).1
          have hx₀u₀ : G.Adj x₀ u₀ := (G.mem_neighborFinset x₀ u₀).mp (mem_inter.mp hu₀).2
          let B := W.filter (fun w => ¬ G.Adj u₀ w)
          have hB_le6 : B.card ≤ 6 := by
            have hb1_notB : b₁ ∉ B := fun h => (mem_filter.mp h).2 ((G.mem_neighborFinset b₁ u₀).mp hu₀Nb1).symm
            have hsub : B ⊆ W.erase b₁ := fun w hw => mem_erase.mpr ⟨fun h => hb1_notB (h ▸ hw), (mem_filter.mp hw).1⟩
            have := card_le_card hsub; rw [card_erase_of_mem hb₁W] at this; omega
          have hPu66 : ((Nb1.erase u₀).powersetCard 2).card = 66 := by
            rw [card_powersetCard, card_erase_of_mem hu₀Nb1, hNb13]; decide
          let Cov := insert x₀ (G.neighborFinset x₀ ∩ insert z (T ∪ M))
          have hCov_ge10 : 10 ≤ Cov.card := by have := hCov_ge x₀ hx₀T; dsimp only [Cov]; omega
          have hRem_le5 : (insert z (T ∪ M) \ Cov).card ≤ 5 := by
            have hCov_sub : Cov ⊆ insert z (T ∪ M) := insert_subset (mem_insert_of_mem (mem_union_left _ hx₀T)) inter_subset_right
            rw [card_sdiff, inter_eq_left.mpr hCov_sub]; omega
          by_cases hRem4 : (insert z (T ∪ M) \ Cov).card ≤ 4
          · have hbad := hBadPairs_le u₀ hu₀Nb1 B (Subset.refl _)
            obtain ⟨U0, hU0_sd⟩ := card_pos.mp (show 0 < (((Nb1.erase u₀).powersetCard 2) \
                (((Nb1.erase u₀).powersetCard 2).filter (fun U0 => ∃ w ∈ B, ∀ u ∈ U0, ¬ G.Adj u w))).card by
              rw [card_sdiff, inter_eq_left.mpr (filter_subset _ _)]; omega)
            have hU0Pu := (mem_sdiff.mp hU0_sd).1
            have hU0ok : ∀ w ∈ B, ∃ u ∈ U0, G.Adj u w := by
              by_contra hno; push Not at hno; exact (mem_sdiff.mp hU0_sd).2 (mem_filter.mpr ⟨hU0Pu, hno⟩)
            obtain ⟨hU0sub, hU0c⟩ := mem_powersetCard.mp hU0Pu
            have hu₀_not : u₀ ∉ U0 := fun h => (mem_erase.mp (hU0sub h)).1 rfl
            refine hClose_D5 x₀ hx₀T u₀ hu₀Nb1 hx₀u₀ (insert u₀ U0)
              (insert_subset hu₀Nb1 (hU0sub.trans (erase_subset _ _))) (mem_insert_self _ _)
              (by rw [card_insert_of_notMem hu₀_not, hU0c]) (fun w hwW => ?_) ⟨∅, empty_subset _, fun _ h => absurd h (notMem_empty _), ?_⟩
            · by_cases hwu : G.Adj u₀ w
              · exact ⟨u₀, mem_insert_self _ _, hwu⟩
              · obtain ⟨u, hu, huv⟩ := hU0ok w (mem_filter.mpr ⟨hwW, hwu⟩); exact ⟨u, mem_insert_of_mem hu, huv⟩
            · have hCov_sub : Cov ⊆ insert z (T ∪ M) := insert_subset (mem_insert_of_mem (mem_union_left _ hx₀T)) inter_subset_right
              rw [card_sdiff, inter_eq_left.mpr hCov_sub] at hRem4; dsimp only [Cov] at hRem4; rw [card_empty, Nat.sub_zero]; omega
          · have hRem5 : (insert z (T ∪ M) \ Cov).card = 5 := by omega
            have hex_y : ∃ y ∈ insert z (T ∪ M) \ Cov, y ∈ T := by
              by_contra hno; push Not at hno
              have hsub : insert z (T ∪ M) \ Cov ⊆ insert z M := fun v hv => by
                rcases mem_insert.mp (mem_sdiff.mp hv).1 with rfl | hvTM
                · exact mem_insert_self _ _
                · rcases mem_union.mp hvTM with hvT | hvM
                  · exact absurd hvT (hno v hv)
                  · exact mem_insert_of_mem hvM
              have h1 := card_le_card hsub; have h2 := card_insert_le z M; omega
            obtain ⟨y, hyRem, hyT⟩ := hex_y
            have hy_miss9 : ((Nb1.erase u₀) \ G.neighborFinset y).card ≤ 9 :=
              (card_le_card (sdiff_subset_sdiff (erase_subset _ _) (Subset.refl _))).trans (hmiss9 y hyT)
            let BadW := ((Nb1.erase u₀).powersetCard 2).filter (fun U0 => ∃ w ∈ B, ∀ u ∈ U0, ¬ G.Adj u w)
            let BadY := ((Nb1.erase u₀) \ G.neighborFinset y).powersetCard 2
            have hBadW_le6 : BadW.card ≤ 6 := (hBadPairs_le u₀ hu₀Nb1 B (Subset.refl _)).trans hB_le6
            have hBadY_le36 : BadY.card ≤ 36 := by
              rw [card_powersetCard]
              have : Nat.choose ((Nb1.erase u₀) \ G.neighborFinset y).card 2 ≤ Nat.choose 9 2 := Nat.choose_le_choose 2 hy_miss9
              have h36 : Nat.choose 9 2 = 36 := by decide
              omega
            have hBad_sub : BadW ∪ BadY ⊆ (Nb1.erase u₀).powersetCard 2 := union_subset (filter_subset _ _)
              (fun U0 hU0 => by obtain ⟨hs, hc⟩ := mem_powersetCard.mp hU0; exact mem_powersetCard.mpr ⟨hs.trans sdiff_subset, hc⟩)
            obtain ⟨U0, hU0_sd⟩ := card_pos.mp (show 0 < (((Nb1.erase u₀).powersetCard 2) \ (BadW ∪ BadY)).card by
              rw [card_sdiff, inter_eq_left.mpr hBad_sub]
              have := card_union_le BadW BadY; omega)
            have hU0Pu := (mem_sdiff.mp hU0_sd).1
            have hU0_notBadW : U0 ∉ BadW := fun h => (mem_sdiff.mp hU0_sd).2 (mem_union_left _ h)
            have hU0_notBadY : U0 ∉ BadY := fun h => (mem_sdiff.mp hU0_sd).2 (mem_union_right _ h)
            obtain ⟨hU0sub, hU0c⟩ := mem_powersetCard.mp hU0Pu
            have hu₀_not : u₀ ∉ U0 := fun h => (mem_erase.mp (hU0sub h)).1 rfl
            have hU0_hit_y : ∃ u ∈ U0, G.Adj u y := by
              by_contra hno; push Not at hno
              exact hU0_notBadY (mem_powersetCard.mpr ⟨fun u hu => mem_sdiff.mpr ⟨hU0sub hu,
                fun hyu => hno u hu ((G.mem_neighborFinset y u).mp hyu).symm⟩, hU0c⟩)
            refine hClose_D5 x₀ hx₀T u₀ hu₀Nb1 hx₀u₀ (insert u₀ U0)
              (insert_subset hu₀Nb1 (hU0sub.trans (erase_subset _ _))) (mem_insert_self _ _)
              (by rw [card_insert_of_notMem hu₀_not, hU0c]) (fun w hwW => ?_)
              ⟨{y}, singleton_subset_iff.mpr hyRem, fun v hv => by
                rw [mem_singleton.mp hv]; obtain ⟨u, hu, huy⟩ := hU0_hit_y; exact ⟨u, mem_insert_of_mem hu, huy⟩, ?_⟩
            · by_cases hwu : G.Adj u₀ w
              · exact ⟨u₀, mem_insert_self _ _, hwu⟩
              · by_contra hno; push Not at hno
                exact hU0_notBadW (mem_filter.mpr ⟨hU0Pu, w, mem_filter.mpr ⟨hwW, hwu⟩, fun u hu => hno u (mem_insert_of_mem hu)⟩)
            · have hCov_sub : Cov ⊆ insert z (T ∪ M) := insert_subset (mem_insert_of_mem (mem_union_left _ hx₀T)) inter_subset_right
              rw [card_sdiff, inter_eq_left.mpr hCov_sub] at hRem5; dsimp only [Cov] at hRem5; rw [card_singleton]; omega

end WOWII190
