import WOWII190.DelZ_Window
import WOWII190.TheoremA_Sge10

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Sharpened `delZ` Hoa Absorption & Complete `s ≥ 19` 1-Tough Closure (`DelZ_Absorption.lean`, 0 sorry)
Proves:
1. `delZ_hoa_e_cancellation`: For `2 * Δ ≤ s + 3`, `4 ≤ Δ`, given `(W, S_W)` avoiding `z` with
   `∀ w ∈ W, (N_G(w)).erase z ⊆ S_W`, `s + 3 ≤ W.card + Δ`, `2 * S_W.card + 4 ≤ 2 * s + Δ`,
   and the `F2` (`F1` in Branch I, `F1 ∨ z-in-D` in Branch II) binomial condition at
   `a = S_W.card - (s - 1)`, we get `2s ≤ Ls G`.
2. `delZ_f1_binom_ge_55`: Pure algebraic `u = a + 1` certificate for ALL `s ≥ 55`, `3 * Δ ≤ s + 12`.
3. `delZ_f2_19to54`: Decidable `F2` certificate for ALL `19 ≤ s ≤ 54`, `4 ≤ Δ ≤ dCapDelZ s`.
4. `delZ_close_ge19_of_oneTough`: For ALL `s ≥ 19`, connected `G` with `∀ v ≠ z, s ≤ G.degree v`,
   `G.degree z < s`, `2s + 1 ≤ n`, `IsOneTough (G - z)`, and `Ls G < 2s`, `G` is traceable!
-/

/-- **Core `F2` Absorption Theorem for `δ(G) < s` (`2 * Δ ≤ s + 3`, 0 sorry!)**:
Directly yields `(2 * s : ℝ) ≤ Ls G` from any valid `(W, S_W)` pair avoiding `z`. -/
theorem delZ_hoa_e_cancellation (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s Δ : ℕ} (hs : 6 ≤ s) (hΔ : 4 ≤ Δ)
    (h2Δ : 2 * Δ ≤ s + 3)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hn : Fintype.card V = 2 * s + Δ)
    (W S_W : Finset V) (hWne : W.Nonempty) (hdisj : Disjoint W S_W)
    (hzW : z ∉ W) (hzSW : z ∉ S_W)
    (hW_nbr : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W)
    (hW_card : s + 3 ≤ W.card + Δ)
    (hSW_hi : 2 * S_W.card + 4 ≤ 2 * s + Δ)
    (hF2_I : 1 ≤ S_W.card - (s - 1) →
      ∃ u : ℕ, (S_W.card - (s - 1)) + 1 ≤ u ∧ u + (S_W.card - (s - 1)) + 1 ≤ Δ ∧ u ≤ s ∧
        (2 * Δ - 3 - (S_W.card - (s - 1))) * Nat.choose (Δ + (S_W.card - (s - 1)) - 2) u <
          (Δ - u - (S_W.card - (s - 1))) * Nat.choose s u)
    (hF2_II :
      (∃ u : ℕ, (S_W.card - (s - 1)) + 1 ≤ u ∧ u + (S_W.card - (s - 1)) + 1 ≤ Δ ∧ u ≤ s - 1 ∧
        (2 * Δ - 3 - (S_W.card - (s - 1))) * Nat.choose (Δ + (S_W.card - (s - 1)) - 2) u <
          (Δ - u - (S_W.card - (s - 1))) * Nat.choose (s - 1) u) ∨
      (∃ u : ℕ, 1 ≤ u ∧ u + (S_W.card - (s - 1)) + 2 ≤ Δ ∧ u ≤ s - 1 ∧
        (2 * Δ - 3 - (S_W.card - (s - 1))) * Nat.choose (Δ - 1) u <
          (Δ - u - (S_W.card - (s - 1)) - 1) * Nat.choose (s - 1) u)) :
    (2 * s : ℝ) ≤ Ls G := by
  have hSW_lo : s - 1 ≤ S_W.card := by
    clear hF2_I hF2_II
    obtain ⟨w₀, hw₀⟩ := hWne
    have h1 := Finset.card_le_card (hW_nbr w₀ hw₀)
    have h2 := hrest w₀ (fun h => hzW (h ▸ hw₀))
    rw [← G.card_neighborFinset_eq_degree] at h2
    by_cases hz : z ∈ G.neighborFinset w₀
    · have := Finset.card_erase_of_mem hz; omega
    · rw [Finset.erase_eq_of_notMem hz] at h1; omega
  set a := S_W.card - (s - 1)
  have hSW_eq : S_W.card = s - 1 + a := by clear hF2_I hF2_II; omega
  have h2a_le : 2 * a + 2 ≤ Δ := by clear hF2_I hF2_II; omega
  let T := (Finset.univ.erase z) \ (W ∪ S_W)
  have hz_not_WSW : z ∉ W ∪ S_W := fun h => (Finset.mem_union.mp h).elim hzW hzSW
  have hWSW_sub : W ∪ S_W ⊆ Finset.univ.erase z := fun x hx =>
    Finset.mem_erase.mpr ⟨fun h => hz_not_WSW (h ▸ hx), Finset.mem_univ x⟩
  have hT_card : T.card = 2 * s + Δ - 1 - W.card - S_W.card := by
    clear hF2_I hF2_II
    dsimp [T]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hWSW_sub,
        Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ,
        Finset.card_union_of_disjoint hdisj]; omega
  have hT_le : T.card ≤ 2 * Δ - 3 - a := by clear hF2_I hF2_II; omega
  have hT_no_W : ∀ x ∈ T, ∀ w ∈ W, ¬ G.Adj x w := by
    intro x hxT w hwW hxw
    have hxz : x ≠ z := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hxT).1).1
    have hxSW : x ∈ S_W := hW_nbr w hwW (Finset.mem_erase.mpr ⟨hxz, (G.mem_neighborFinset w x).mpr hxw.symm⟩)
    exact (Finset.mem_sdiff.mp hxT).2 (Finset.mem_union_right _ hxSW)
  have hW_hit_U : ∀ U : Finset V, U ⊆ S_W → a + 1 ≤ U.card → ∀ w ∈ W, ∃ u ∈ U, G.Adj u w := by
    clear hF2_I hF2_II
    intro U hUsub hUcard w hwW
    by_contra hno; push Not at hno
    have hsub : (G.neighborFinset w).erase z ⊆ S_W \ U := fun u hu =>
      Finset.mem_sdiff.mpr ⟨hW_nbr w hwW hu, fun huU =>
        hno u huU ((G.mem_neighborFinset w u).mp (Finset.mem_erase.mp hu).2).symm⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hUsub] at hle
    have hdw := hrest w (fun h => hzW (h ▸ hwW))
    rw [← G.card_neighborFinset_eq_degree] at hdw
    have her : s - 1 ≤ ((G.neighborFinset w).erase z).card := by
      by_cases hz : z ∈ G.neighborFinset w
      · have := Finset.card_erase_of_mem hz; omega
      · rw [Finset.erase_eq_of_notMem hz]; omega
    omega
  have hPigeon : ∀ (Nb1 : Finset V) (u dmax bnd : ℕ),
      (∀ x ∈ T, (Nb1 \ G.neighborFinset x).card ≤ dmax) →
      (2 * Δ - 3 - a) * Nat.choose dmax u < bnd * Nat.choose Nb1.card u →
      ∃ U ∈ Nb1.powersetCard u, (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card < bnd := by
    clear hF2_I hF2_II
    intro Nb1 u dmax bnd hmiss hineq
    let Pu := Nb1.powersetCard u
    let RT (U : Finset V) := T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)
    have hsum_eq : ∑ U ∈ Pu, (RT U).card =
        ∑ x ∈ T, ((Nb1 \ G.neighborFinset x).powersetCard u).card := by
      have h1 : ∀ U ∈ Pu, (RT U).card = ∑ x ∈ T, if U ⊆ Nb1 \ G.neighborFinset x then 1 else 0 := by
        intro U hU
        have hUsub := (Finset.mem_powersetCard.mp hU).1
        rw [Finset.card_filter]; refine Finset.sum_congr rfl fun x _ => ?_
        have hiff : (∀ w ∈ U, ¬ G.Adj w x) ↔ U ⊆ Nb1 \ G.neighborFinset x :=
          ⟨fun h w hw => Finset.mem_sdiff.mpr ⟨hUsub hw, fun hwx => h w hw ((G.mem_neighborFinset x w).mp hwx).symm⟩,
           fun h w hw hwx => (Finset.mem_sdiff.mp (h hw)).2 ((G.mem_neighborFinset x w).mpr hwx.symm)⟩
        simp [hiff]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      have h2 : (Nb1 \ G.neighborFinset x).powersetCard u =
          Pu.filter (fun U => U ⊆ Nb1 \ G.neighborFinset x) := by
        ext U; simp only [Pu, Finset.mem_powersetCard, Finset.mem_filter]
        exact ⟨fun ⟨hs, hc⟩ => ⟨⟨hs.trans Finset.sdiff_subset, hc⟩, hs⟩, fun ⟨⟨_, hc⟩, hs⟩ => ⟨hs, hc⟩⟩
      rw [h2, Finset.card_filter]
    have hsum_lt : ∑ U ∈ Pu, (RT U).card < bnd * Pu.card := by
      rw [hsum_eq, Finset.card_powersetCard]
      have hle1 : ∑ x ∈ T, ((Nb1 \ G.neighborFinset x).powersetCard u).card ≤
          T.card * Nat.choose dmax u := by
        calc ∑ x ∈ T, ((Nb1 \ G.neighborFinset x).powersetCard u).card
            = ∑ x ∈ T, Nat.choose (Nb1 \ G.neighborFinset x).card u :=
              Finset.sum_congr rfl fun x _ => Finset.card_powersetCard u _
          _ ≤ ∑ _x ∈ T, Nat.choose dmax u :=
              Finset.sum_le_sum fun x hx => Nat.choose_le_choose u (hmiss x hx)
          _ = T.card * Nat.choose dmax u := by simp
      have hle2 : T.card * Nat.choose dmax u ≤ (2 * Δ - 3 - a) * Nat.choose dmax u :=
        Nat.mul_le_mul_right _ hT_le
      exact lt_of_le_of_lt (hle1.trans hle2) hineq
    by_contra hall; push Not at hall
    have hge : bnd * Pu.card ≤ ∑ U ∈ Pu, (RT U).card := by
      calc bnd * Pu.card = ∑ _U ∈ Pu, bnd := by simp [mul_comm]
        _ ≤ ∑ U ∈ Pu, (RT U).card := Finset.sum_le_sum hall
    omega
  by_cases hBranchI : ∃ b₁ ∈ W, ¬ G.Adj b₁ z
  · -- Branch I: ∃ b₁ ∈ W \ N_G(z) ⇒ |Nb1| ≥ s, |M| ≤ a - 1, a ≥ 1
    clear hF2_II
    obtain ⟨b₁, hb₁W, hb₁_notz⟩ := hBranchI
    let Nb1 := G.neighborFinset b₁
    have hNb1_sub : Nb1 ⊆ S_W := by
      intro u hu
      have huz : u ≠ z := fun h => hb₁_notz (h ▸ (G.mem_neighborFinset b₁ u).mp hu)
      exact hW_nbr b₁ hb₁W (Finset.mem_erase.mpr ⟨huz, hu⟩)
    have hNb1_card : s ≤ Nb1.card := by
      rw [G.card_neighborFinset_eq_degree]; exact hrest b₁ (fun h => hzW (h ▸ hb₁W))
    have ha1 : 1 ≤ a := by clear hF2_I; have := Finset.card_le_card hNb1_sub; omega
    let M := S_W \ Nb1
    have hM_card : M.card = S_W.card - Nb1.card := by
      dsimp [M]; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hNb1_sub]
    have hTM_disj : Disjoint T M := Finset.disjoint_left.mpr fun x hxT hxM =>
      (Finset.mem_sdiff.mp hxT).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp hxM).1)
    have hTMz_card : (insert z (T ∪ M)).card = T.card + M.card + 1 := by
      have hz_not_TM : z ∉ T ∪ M := fun h => by
        rcases Finset.mem_union.mp h with hT | hM
        · exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hT).1).1 rfl
        · exact hzSW (Finset.mem_sdiff.mp hM).1
      rw [Finset.card_insert_of_notMem hz_not_TM, Finset.card_union_of_disjoint hTM_disj]
    by_cases hCase2 : ∃ x₀ ∈ T, Δ + a - 1 ≤ (Nb1 \ G.neighborFinset x₀).card
    · clear hF2_I
      obtain ⟨x₀, hx₀T, hmiss_hi⟩ := hCase2
      have hx₀z : x₀ ≠ z := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx₀T).1).1
      have hsub_x₀ : G.neighborFinset x₀ ⊆
          (Nb1 ∩ G.neighborFinset x₀) ∪ (G.neighborFinset x₀ ∩ (insert z (T ∪ M))) := by
        intro w hw
        have hxw := (G.mem_neighborFinset x₀ w).mp hw
        by_cases hwNb1 : w ∈ Nb1
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hwNb1, hw⟩)
        · refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw, ?_⟩)
          by_cases hwz : w = z
          · exact hwz ▸ Finset.mem_insert_self _ _
          · apply Finset.mem_insert_of_mem
            by_cases hwSW : w ∈ S_W
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwSW, hwNb1⟩)
            · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hwz, Finset.mem_univ w⟩, fun hm => ?_⟩)
              exact (Finset.mem_union.mp hm).elim (fun hwW => hT_no_W x₀ hx₀T w hwW hxw) hwSW
      have hx₀_deg : s ≤ (G.neighborFinset x₀).card := by
        rw [G.card_neighborFinset_eq_degree]; exact hrest x₀ hx₀z
      have hx₀_cov_card : s + (Δ + a - 1) ≤ (G.neighborFinset x₀ ∩ insert z (T ∪ M)).card + Nb1.card := by
        have hle := (Finset.card_le_card hsub_x₀).trans (Finset.card_union_le _ _)
        have hdiff : (Nb1 \ G.neighborFinset x₀).card = Nb1.card - (Nb1 ∩ G.neighborFinset x₀).card := by
          rw [Finset.card_sdiff, Finset.inter_comm]
        have hle_Nb1 : (Nb1 ∩ G.neighborFinset x₀).card ≤ Nb1.card := Finset.card_le_card Finset.inter_subset_left
        omega
      have hx₀_not_in_N : x₀ ∉ G.neighborFinset x₀ ∩ insert z (T ∪ M) := fun h =>
        G.loopless.irrefl x₀ ((G.mem_neighborFinset x₀ x₀).mp (Finset.mem_inter.mp h).1)
      have hx₀_Nb1_pos : 0 < (Nb1 ∩ G.neighborFinset x₀).card := by
        by_contra h0
        have h0' : (Nb1 ∩ G.neighborFinset x₀).card = 0 := by omega
        have hsub2 : G.neighborFinset x₀ ∩ insert z (T ∪ M) ⊆ (insert z (T ∪ M)).erase x₀ := fun w hw =>
          Finset.mem_erase.mpr ⟨fun h => hx₀_not_in_N (h ▸ hw), (Finset.mem_inter.mp hw).2⟩
        have hle2 := Finset.card_le_card hsub2
        rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx₀T)), hTMz_card] at hle2
        have hle1 := (Finset.card_le_card hsub_x₀).trans (Finset.card_union_le _ _)
        omega
      obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hx₀_Nb1_pos
      have hu₀Nb1 : u₀ ∈ Nb1 := (Finset.mem_inter.mp hu₀).1
      have hx₀u₀ : G.Adj x₀ u₀ := (G.mem_neighborFinset x₀ u₀).mp (Finset.mem_inter.mp hu₀).2
      have ha_le_er : a ≤ (Nb1.erase u₀).card := by rw [Finset.card_erase_of_mem hu₀Nb1]; omega
      obtain ⟨U0, hU0_sub, hU0_card⟩ := Finset.exists_subset_card_eq ha_le_er
      let U := insert u₀ U0
      have hu₀_not_U0 : u₀ ∉ U0 := fun h => (Finset.mem_erase.mp (hU0_sub h)).1 rfl
      have hU_sub_Nb1 : U ⊆ Nb1 := Finset.insert_subset hu₀Nb1 (hU0_sub.trans (Finset.erase_subset _ _))
      have hU_card : U.card = a + 1 := by dsimp [U]; rw [Finset.card_insert_of_notMem hu₀_not_U0, hU0_card]
      let D := insert x₀ (insert b₁ U)
      have hD_card : D.card ≤ a + 3 := by
        calc D.card ≤ (insert b₁ U).card + 1 := Finset.card_insert_le _ _
          _ ≤ U.card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
          _ = a + 3 := by omega
      have hD_conn : (G.induce (D : Set V)).Connected :=
        connected_insert_of_adj G (insert b₁ U)
          (connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (hU_sub_Nb1 hw))
          x₀ u₀ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hx₀u₀.symm
      let Cov := insert x₀ (G.neighborFinset x₀ ∩ insert z (T ∪ M))
      have hCov_sub : Cov ⊆ insert z (T ∪ M) :=
        Finset.insert_subset (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx₀T)) Finset.inter_subset_right
      have hCov_card : Cov.card = (G.neighborFinset x₀ ∩ insert z (T ∪ M)).card + 1 :=
        Finset.card_insert_of_notMem hx₀_not_in_N
      let R := (Finset.univ \ D).filter (fun v => ∀ w ∈ D, ¬ G.Adj w v)
      have hR_sub : R ⊆ insert z (T ∪ M) \ Cov := by
        intro v hv
        have hvnotD := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
        have hvno := (Finset.mem_filter.mp hv).2
        refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
        · by_cases hvz : v = z
          · exact hvz ▸ Finset.mem_insert_self _ _
          · apply Finset.mem_insert_of_mem
            by_cases hvW : v ∈ W
            · obtain ⟨u, huU, huv⟩ := hW_hit_U U (hU_sub_Nb1.trans hNb1_sub) (by omega) v hvW
              exact False.elim (hvno u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huU)) huv)
            · by_cases hvSW : v ∈ S_W
              · by_cases hvNb1 : v ∈ Nb1
                · exact False.elim (hvno b₁ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
                    ((G.mem_neighborFinset b₁ v).mp hvNb1))
                · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvSW, hvNb1⟩)
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩,
                  fun h => (Finset.mem_union.mp h).elim hvW hvSW⟩)
        · intro hvCov
          rcases Finset.mem_insert.mp hvCov with rfl | hvN
          · exact hvnotD (Finset.mem_insert_self _ _)
          · exact hvno x₀ (Finset.mem_insert_self _ _) ((G.mem_neighborFinset x₀ v).mp (Finset.mem_inter.mp hvN).1)
      have hR_card : R.card ≤ (insert z (T ∪ M)).card - Cov.card := by
        have := Finset.card_le_card hR_sub
        rwa [Finset.card_sdiff, Finset.inter_eq_left.mpr hCov_sub] at this
      have hNb1_le_SW : Nb1.card ≤ S_W.card := Finset.card_le_card hNb1_sub
      have habs := cds_absorption G hConn D ⟨x₀, Finset.mem_insert_self _ _⟩ hD_conn
      have h2s_le : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
      exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s_le).trans habs
    · push Not at hCase2
      obtain ⟨u, hu_lo, hu_hi, hu_le_s, hu_ineq⟩ := hF2_I ha1
      clear hF2_I
      have hmiss : ∀ x ∈ T, (Nb1 \ G.neighborFinset x).card ≤ Δ + a - 2 := fun x hx => by
        have := hCase2 x hx; omega
      have hch_le : Nat.choose s u ≤ Nat.choose Nb1.card u := Nat.choose_le_choose u hNb1_card
      have hineq' : (2 * Δ - 3 - a) * Nat.choose (Δ + a - 2) u < (Δ - u - a) * Nat.choose Nb1.card u :=
        lt_of_lt_of_le hu_ineq (Nat.mul_le_mul_left _ hch_le)
      obtain ⟨U, hUPu, hRT_lt⟩ := hPigeon Nb1 u (Δ + a - 2) (Δ - u - a) hmiss hineq'
      obtain ⟨hUsub, hUcard⟩ := Finset.mem_powersetCard.mp hUPu
      let D := insert b₁ U
      have hb₁_not_U : b₁ ∉ U := fun h => G.loopless.irrefl b₁ ((G.mem_neighborFinset b₁ b₁).mp (hUsub h))
      have hD_card : D.card = u + 1 := by dsimp [D]; rw [Finset.card_insert_of_notMem hb₁_not_U, hUcard]
      have hD_conn : (G.induce (D : Set V)).Connected :=
        connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (hUsub hw)
      let R := (Finset.univ \ D).filter (fun v => ∀ w ∈ D, ¬ G.Adj w v)
      have hR_sub : R ⊆ insert z (M ∪ T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)) := by
        intro v hv
        have hvno := (Finset.mem_filter.mp hv).2
        by_cases hvz : v = z
        · exact hvz ▸ Finset.mem_insert_self _ _
        · apply Finset.mem_insert_of_mem
          by_cases hvW : v ∈ W
          · obtain ⟨u', hu'U, hu'v⟩ := hW_hit_U U (hUsub.trans hNb1_sub) (by omega) v hvW
            exact False.elim (hvno u' (Finset.mem_insert_of_mem hu'U) hu'v)
          · by_cases hvSW : v ∈ S_W
            · by_cases hvNb1 : v ∈ Nb1
              · exact False.elim (hvno b₁ (Finset.mem_insert_self _ _) ((G.mem_neighborFinset b₁ v).mp hvNb1))
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hvSW, hvNb1⟩)
            · have hvT : v ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩,
                fun h => (Finset.mem_union.mp h).elim hvW hvSW⟩
              exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvT, fun w hw =>
                hvno w (Finset.mem_insert_of_mem hw)⟩)
      have hR_card : R.card ≤ M.card + (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card + 1 := by
        have h1 := Finset.card_le_card hR_sub
        have h2 := Finset.card_insert_le z (M ∪ T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x))
        have h3 := Finset.card_union_le M (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x))
        omega
      have habs := cds_absorption G hConn D ⟨b₁, Finset.mem_insert_self _ _⟩ hD_conn
      have h2s_le : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
      exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s_le).trans habs
  · -- Branch II: ∀ w ∈ W, G.Adj w z
    clear hF2_I
    push Not at hBranchI
    obtain ⟨b₁, hb₁W⟩ := hWne
    have hb₁z : G.Adj b₁ z := hBranchI b₁ hb₁W
    let Nb1 := (G.neighborFinset b₁).erase z
    have hNb1_sub : Nb1 ⊆ S_W := hW_nbr b₁ hb₁W
    have hNb1_le_SW : Nb1.card ≤ S_W.card := Finset.card_le_card hNb1_sub
    have hNb1_card : s - 1 ≤ Nb1.card := by
      clear hF2_II
      have hdb1 := hrest b₁ (fun h => hzW (h ▸ hb₁W))
      rw [← G.card_neighborFinset_eq_degree] at hdb1
      have hz_in : z ∈ G.neighborFinset b₁ := (G.mem_neighborFinset b₁ z).mpr hb₁z
      dsimp [Nb1]; rw [Finset.card_erase_of_mem hz_in]; omega
    let M := S_W \ Nb1
    have hM_card : M.card = S_W.card - Nb1.card := by
      dsimp [M]; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hNb1_sub]
    have hTM_disj : Disjoint T M := Finset.disjoint_left.mpr fun x hxT hxM =>
      (Finset.mem_sdiff.mp hxT).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp hxM).1)
    have hTM_card : (T ∪ M).card = T.card + M.card := Finset.card_union_of_disjoint hTM_disj
    have hBranchII_noNb1 : ∀ x₀ ∈ T, (Nb1 ∩ G.neighborFinset x₀).card = 0 → (2 * s : ℝ) ≤ Ls G := by
      clear hF2_II
      intro x₀ hx₀T hzero
      have hx₀z : x₀ ≠ z := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx₀T).1).1
      have hsub_x₀ : G.neighborFinset x₀ ⊆
          (Nb1 ∩ G.neighborFinset x₀) ∪ (G.neighborFinset x₀ ∩ (T ∪ M).erase x₀) ∪ ({z} ∩ G.neighborFinset x₀) := by
        intro w hw
        have hxw := (G.mem_neighborFinset x₀ w).mp hw
        by_cases hwz : w = z
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_singleton.mpr hwz, hw⟩)
        · apply Finset.mem_union_left
          by_cases hwNb1 : w ∈ Nb1
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hwNb1, hw⟩)
          · refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw, Finset.mem_erase.mpr ⟨G.ne_of_adj hxw.symm, ?_⟩⟩)
            by_cases hwSW : w ∈ S_W
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwSW, hwNb1⟩)
            · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hwz, Finset.mem_univ w⟩, fun hm => ?_⟩)
              exact (Finset.mem_union.mp hm).elim (fun hwW => hT_no_W x₀ hx₀T w hwW hxw) hwSW
      have hle_tot := (Finset.card_le_card hsub_x₀).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      have hdx₀ : s ≤ (G.neighborFinset x₀).card := by
        rw [G.card_neighborFinset_eq_degree]; exact hrest x₀ hx₀z
      have hTMer : ((T ∪ M).erase x₀).card = T.card + M.card - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_union_left _ hx₀T), hTM_card]
      have hle_TM : (G.neighborFinset x₀ ∩ (T ∪ M).erase x₀).card ≤ ((T ∪ M).erase x₀).card :=
        Finset.card_le_card Finset.inter_subset_right
      have hle_z : ({z} ∩ G.neighborFinset x₀).card ≤ 1 :=
        (Finset.card_le_card Finset.inter_subset_left).trans (by simp)
      have hx₀_adj_z : G.Adj x₀ z := by
        have hpos : 1 ≤ ({z} ∩ G.neighborFinset x₀).card := by omega
        obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
        exact (Finset.mem_singleton.mp (Finset.mem_inter.mp hu).1) ▸
          (G.mem_neighborFinset x₀ u).mp (Finset.mem_inter.mp hu).2
      have hdom_TM : (T ∪ M).erase x₀ ⊆ G.neighborFinset x₀ := by
        have heq : G.neighborFinset x₀ ∩ (T ∪ M).erase x₀ = (T ∪ M).erase x₀ :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        exact heq ▸ Finset.inter_subset_left
      let D : Finset V := insert x₀ (insert z {b₁})
      have hD_card : D.card ≤ 3 := by
        calc D.card ≤ (insert z ({b₁} : Finset V)).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({b₁} : Finset V).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
          _ = 3 := by simp
      have hD_conn : (G.induce (D : Set V)).Connected :=
        connected_insert_of_adj G (insert z {b₁})
          (connected_insert_star G z {b₁} fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hb₁z.symm)
          x₀ z (Finset.mem_insert_self _ _) hx₀_adj_z.symm
      let R := (Finset.univ \ D).filter (fun v => ∀ w ∈ D, ¬ G.Adj w v)
      have hR_empty : R = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
        have hvnotD := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
        have hvno := (Finset.mem_filter.mp hv).2
        have hvz : v ≠ z := fun h => hvnotD (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        have hvx₀ : v ≠ x₀ := fun h => hvnotD (h ▸ Finset.mem_insert_self _ _)
        by_cases hvW : v ∈ W
        · exact hvno z (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (hBranchI v hvW).symm
        · by_cases hvSW : v ∈ S_W
          · by_cases hvNb1 : v ∈ Nb1
            · exact hvno b₁ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
                ((G.mem_neighborFinset b₁ v).mp (Finset.mem_erase.mp hvNb1).2)
            · have hvM : v ∈ (T ∪ M).erase x₀ := Finset.mem_erase.mpr ⟨hvx₀, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvSW, hvNb1⟩)⟩
              exact hvno x₀ (Finset.mem_insert_self _ _) ((G.mem_neighborFinset x₀ v).mp (hdom_TM hvM))
          · have hvT : v ∈ (T ∪ M).erase x₀ := Finset.mem_erase.mpr ⟨hvx₀, Finset.mem_union_left _
              (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩, fun h => (Finset.mem_union.mp h).elim hvW hvSW⟩)⟩
            exact hvno x₀ (Finset.mem_insert_self _ _) ((G.mem_neighborFinset x₀ v).mp (hdom_TM hvT))
      have habs := cds_absorption G hConn D ⟨x₀, Finset.mem_insert_self _ _⟩ hD_conn
      have hR0 : R.card = 0 := by rw [hR_empty, Finset.card_empty]
      have h2s_le : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
      exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s_le).trans habs
    have hcov_TM : ∀ x₀ ∈ T, s - 1 ≤ (G.neighborFinset x₀ ∩ (T ∪ M)).card + (Nb1 ∩ G.neighborFinset x₀).card := by
      clear hF2_II
      intro x₀ hx₀T
      have hx₀z : x₀ ≠ z := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx₀T).1).1
      have hsub_x₀ : G.neighborFinset x₀ ⊆
          (Nb1 ∩ G.neighborFinset x₀) ∪ (G.neighborFinset x₀ ∩ (T ∪ M)) ∪ ({z} ∩ G.neighborFinset x₀) := by
        intro w hw
        have hxw := (G.mem_neighborFinset x₀ w).mp hw
        by_cases hwz : w = z
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_singleton.mpr hwz, hw⟩)
        · apply Finset.mem_union_left
          by_cases hwNb1 : w ∈ Nb1
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hwNb1, hw⟩)
          · refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw, ?_⟩)
            by_cases hwSW : w ∈ S_W
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwSW, hwNb1⟩)
            · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hwz, Finset.mem_univ w⟩, fun hm => ?_⟩)
              exact (Finset.mem_union.mp hm).elim (fun hwW => hT_no_W x₀ hx₀T w hwW hxw) hwSW
      have hle := (Finset.card_le_card hsub_x₀).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      have hdx₀ : s ≤ (G.neighborFinset x₀).card := by
        rw [G.card_neighborFinset_eq_degree]; exact hrest x₀ hx₀z
      have hle_z : ({z} ∩ G.neighborFinset x₀).card ≤ 1 :=
        (Finset.card_le_card Finset.inter_subset_left).trans (by simp)
      omega
    rcases hF2_II with hF1_II | hZinD
    · by_cases hCase2 : ∃ x₀ ∈ T, Δ + a - 1 ≤ (Nb1 \ G.neighborFinset x₀).card
      · clear hF1_II
        obtain ⟨x₀, hx₀T, hmiss_hi⟩ := hCase2
        by_cases h0 : (Nb1 ∩ G.neighborFinset x₀).card = 0
        · exact hBranchII_noNb1 x₀ hx₀T h0
        · obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
          have hu₀Nb1 : u₀ ∈ Nb1 := (Finset.mem_inter.mp hu₀).1
          have hx₀u₀ : G.Adj x₀ u₀ := (G.mem_neighborFinset x₀ u₀).mp (Finset.mem_inter.mp hu₀).2
          have ha_le_er : a ≤ (Nb1.erase u₀).card := by rw [Finset.card_erase_of_mem hu₀Nb1]; omega
          obtain ⟨U0, hU0_sub, hU0_card⟩ := Finset.exists_subset_card_eq ha_le_er
          let U := insert u₀ U0
          have hu₀_not_U0 : u₀ ∉ U0 := fun h => (Finset.mem_erase.mp (hU0_sub h)).1 rfl
          have hU_sub_Nb1 : U ⊆ Nb1 := Finset.insert_subset hu₀Nb1 (hU0_sub.trans (Finset.erase_subset _ _))
          have hU_card : U.card = a + 1 := by dsimp [U]; rw [Finset.card_insert_of_notMem hu₀_not_U0, hU0_card]
          let D := insert x₀ (insert b₁ U)
          have hD_card : D.card ≤ a + 3 := by
            calc D.card ≤ (insert b₁ U).card + 1 := Finset.card_insert_le _ _
              _ ≤ U.card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
              _ = a + 3 := by omega
          have hD_conn : (G.induce (D : Set V)).Connected :=
            connected_insert_of_adj G (insert b₁ U)
              (connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (Finset.mem_erase.mp (hU_sub_Nb1 hw)).2)
              x₀ u₀ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hx₀u₀.symm
          let Cov := insert x₀ (G.neighborFinset x₀ ∩ (T ∪ M))
          have hx₀_not_in : x₀ ∉ G.neighborFinset x₀ ∩ (T ∪ M) := fun h =>
            G.loopless.irrefl x₀ ((G.mem_neighborFinset x₀ x₀).mp (Finset.mem_inter.mp h).1)
          have hCov_sub : Cov ⊆ T ∪ M :=
            Finset.insert_subset (Finset.mem_union_left _ hx₀T) Finset.inter_subset_right
          have hCov_card : Cov.card = (G.neighborFinset x₀ ∩ (T ∪ M)).card + 1 :=
            Finset.card_insert_of_notMem hx₀_not_in
          have hdiff : (Nb1 \ G.neighborFinset x₀).card = Nb1.card - (Nb1 ∩ G.neighborFinset x₀).card := by
            rw [Finset.card_sdiff, Finset.inter_comm]
          have hle_Nb1 : (Nb1 ∩ G.neighborFinset x₀).card ≤ Nb1.card := Finset.card_le_card Finset.inter_subset_left
          have hcov_lo := hcov_TM x₀ hx₀T
          let R := (Finset.univ \ D).filter (fun v => ∀ w ∈ D, ¬ G.Adj w v)
          have hR_sub : R ⊆ (T ∪ M) \ Cov := by
            intro v hv
            have hvnotD := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
            have hvno := (Finset.mem_filter.mp hv).2
            refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
            · by_cases hvz : v = z
              · exact False.elim (hvno b₁ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (hvz ▸ hb₁z))
              · by_cases hvW : v ∈ W
                · obtain ⟨u, huU, huv⟩ := hW_hit_U U (hU_sub_Nb1.trans hNb1_sub) (by omega) v hvW
                  exact False.elim (hvno u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huU)) huv)
                · by_cases hvSW : v ∈ S_W
                  · by_cases hvNb1 : v ∈ Nb1
                    · exact False.elim (hvno b₁ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
                        ((G.mem_neighborFinset b₁ v).mp (Finset.mem_erase.mp hvNb1).2))
                    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvSW, hvNb1⟩)
                  · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩,
                      fun h => (Finset.mem_union.mp h).elim hvW hvSW⟩)
            · intro hvCov
              rcases Finset.mem_insert.mp hvCov with rfl | hvN
              · exact hvnotD (Finset.mem_insert_self _ _)
              · exact hvno x₀ (Finset.mem_insert_self _ _) ((G.mem_neighborFinset x₀ v).mp (Finset.mem_inter.mp hvN).1)
          have hR_card : R.card ≤ (T ∪ M).card - Cov.card := by
            have := Finset.card_le_card hR_sub
            rwa [Finset.card_sdiff, Finset.inter_eq_left.mpr hCov_sub] at this
          have habs := cds_absorption G hConn D ⟨x₀, Finset.mem_insert_self _ _⟩ hD_conn
          have h2s_le : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
          exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s_le).trans habs
      · push Not at hCase2
        obtain ⟨u, hu_lo, hu_hi, hu_le, hu_ineq⟩ := hF1_II
        have hmiss : ∀ x ∈ T, (Nb1 \ G.neighborFinset x).card ≤ Δ + a - 2 := fun x hx => by
          have := hCase2 x hx; omega
        have hch_le : Nat.choose (s - 1) u ≤ Nat.choose Nb1.card u := Nat.choose_le_choose u hNb1_card
        have hineq' : (2 * Δ - 3 - a) * Nat.choose (Δ + a - 2) u < (Δ - u - a) * Nat.choose Nb1.card u :=
          lt_of_lt_of_le hu_ineq (Nat.mul_le_mul_left _ hch_le)
        obtain ⟨U, hUPu, hRT_lt⟩ := hPigeon Nb1 u (Δ + a - 2) (Δ - u - a) hmiss hineq'
        obtain ⟨hUsub, hUcard⟩ := Finset.mem_powersetCard.mp hUPu
        let D := insert b₁ U
        have hb₁_not_U : b₁ ∉ U := fun h =>
          G.loopless.irrefl b₁ ((G.mem_neighborFinset b₁ b₁).mp (Finset.mem_erase.mp (hUsub h)).2)
        have hD_card : D.card = u + 1 := by dsimp [D]; rw [Finset.card_insert_of_notMem hb₁_not_U, hUcard]
        have hD_conn : (G.induce (D : Set V)).Connected :=
          connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (Finset.mem_erase.mp (hUsub hw)).2
        let R := (Finset.univ \ D).filter (fun v => ∀ w ∈ D, ¬ G.Adj w v)
        have hR_sub : R ⊆ M ∪ T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x) := by
          intro v hv
          have hvno := (Finset.mem_filter.mp hv).2
          by_cases hvz : v = z
          · exact False.elim (hvno b₁ (Finset.mem_insert_self _ _) (hvz ▸ hb₁z))
          · by_cases hvW : v ∈ W
            · obtain ⟨u', hu'U, hu'v⟩ := hW_hit_U U (hUsub.trans hNb1_sub) (by omega) v hvW
              exact False.elim (hvno u' (Finset.mem_insert_of_mem hu'U) hu'v)
            · by_cases hvSW : v ∈ S_W
              · by_cases hvNb1 : v ∈ Nb1
                · exact False.elim (hvno b₁ (Finset.mem_insert_self _ _)
                    ((G.mem_neighborFinset b₁ v).mp (Finset.mem_erase.mp hvNb1).2))
                · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hvSW, hvNb1⟩)
              · have hvT : v ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩,
                  fun h => (Finset.mem_union.mp h).elim hvW hvSW⟩
                exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvT, fun w hw =>
                  hvno w (Finset.mem_insert_of_mem hw)⟩)
        have hR_card : R.card ≤ M.card + (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card :=
          (Finset.card_le_card hR_sub).trans (Finset.card_union_le _ _)
        have habs := cds_absorption G hConn D ⟨b₁, Finset.mem_insert_self _ _⟩ hD_conn
        have h2s_le : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
        exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s_le).trans habs
    · by_cases hCase2 : ∃ x₀ ∈ T, Δ ≤ (Nb1 \ G.neighborFinset x₀).card
      · clear hZinD
        obtain ⟨x₀, hx₀T, hmiss_hi⟩ := hCase2
        by_cases h0 : (Nb1 ∩ G.neighborFinset x₀).card = 0
        · exact hBranchII_noNb1 x₀ hx₀T h0
        · obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
          have hu₀Nb1 : u₀ ∈ Nb1 := (Finset.mem_inter.mp hu₀).1
          have hx₀u₀ : G.Adj x₀ u₀ := (G.mem_neighborFinset x₀ u₀).mp (Finset.mem_inter.mp hu₀).2
          let D : Finset V := insert x₀ (insert z (insert b₁ {u₀}))
          have hD_card : D.card ≤ 4 := by
            calc D.card ≤ (insert z (insert b₁ ({u₀} : Finset V))).card + 1 := Finset.card_insert_le _ _
              _ ≤ (insert b₁ ({u₀} : Finset V)).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
              _ ≤ ({u₀} : Finset V).card + 1 + 1 + 1 := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
              _ = 4 := by simp
          have hD_conn : (G.induce (D : Set V)).Connected :=
            connected_insert_of_adj G (insert z (insert b₁ {u₀}))
              (connected_insert_of_adj G (insert b₁ {u₀})
                (connected_insert_star G b₁ {u₀} fun w hw => by
                  rw [Finset.mem_singleton.mp hw]; exact (G.mem_neighborFinset b₁ u₀).mp (Finset.mem_erase.mp hu₀Nb1).2)
                z b₁ (Finset.mem_insert_self _ _) hb₁z)
              x₀ u₀ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) hx₀u₀.symm
          let Cov := insert x₀ (G.neighborFinset x₀ ∩ (T ∪ M))
          have hx₀_not_in : x₀ ∉ G.neighborFinset x₀ ∩ (T ∪ M) := fun h =>
            G.loopless.irrefl x₀ ((G.mem_neighborFinset x₀ x₀).mp (Finset.mem_inter.mp h).1)
          have hCov_sub : Cov ⊆ T ∪ M :=
            Finset.insert_subset (Finset.mem_union_left _ hx₀T) Finset.inter_subset_right
          have hCov_card : Cov.card = (G.neighborFinset x₀ ∩ (T ∪ M)).card + 1 :=
            Finset.card_insert_of_notMem hx₀_not_in
          have hdiff : (Nb1 \ G.neighborFinset x₀).card = Nb1.card - (Nb1 ∩ G.neighborFinset x₀).card := by
            rw [Finset.card_sdiff, Finset.inter_comm]
          have hle_Nb1 : (Nb1 ∩ G.neighborFinset x₀).card ≤ Nb1.card := Finset.card_le_card Finset.inter_subset_left
          have hcov_lo := hcov_TM x₀ hx₀T
          let R := (Finset.univ \ D).filter (fun v => ∀ w ∈ D, ¬ G.Adj w v)
          have hR_sub : R ⊆ (T ∪ M) \ Cov := by
            intro v hv
            have hvnotD := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
            have hvno := (Finset.mem_filter.mp hv).2
            refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
            · have hvz : v ≠ z := fun h => hvnotD (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
              by_cases hvW : v ∈ W
              · exact False.elim (hvno z (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (hBranchI v hvW).symm)
              · by_cases hvSW : v ∈ S_W
                · by_cases hvNb1 : v ∈ Nb1
                  · exact False.elim (hvno b₁ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
                      ((G.mem_neighborFinset b₁ v).mp (Finset.mem_erase.mp hvNb1).2))
                  · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvSW, hvNb1⟩)
                · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩,
                    fun h => (Finset.mem_union.mp h).elim hvW hvSW⟩)
            · intro hvCov
              rcases Finset.mem_insert.mp hvCov with rfl | hvN
              · exact hvnotD (Finset.mem_insert_self _ _)
              · exact hvno x₀ (Finset.mem_insert_self _ _) ((G.mem_neighborFinset x₀ v).mp (Finset.mem_inter.mp hvN).1)
          have hR_card : R.card ≤ (T ∪ M).card - Cov.card := by
            have := Finset.card_le_card hR_sub
            rwa [Finset.card_sdiff, Finset.inter_eq_left.mpr hCov_sub] at this
          have habs := cds_absorption G hConn D ⟨x₀, Finset.mem_insert_self _ _⟩ hD_conn
          have h2s_le : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
          exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s_le).trans habs
      · push Not at hCase2
        obtain ⟨u, hu1, hu_hi, hu_le, hu_ineq⟩ := hZinD
        have hmiss : ∀ x ∈ T, (Nb1 \ G.neighborFinset x).card ≤ Δ - 1 := fun x hx => by
          have := hCase2 x hx; omega
        have hch_le : Nat.choose (s - 1) u ≤ Nat.choose Nb1.card u := Nat.choose_le_choose u hNb1_card
        have hineq' : (2 * Δ - 3 - a) * Nat.choose (Δ - 1) u < (Δ - u - a - 1) * Nat.choose Nb1.card u :=
          lt_of_lt_of_le hu_ineq (Nat.mul_le_mul_left _ hch_le)
        obtain ⟨U, hUPu, hRT_lt⟩ := hPigeon Nb1 u (Δ - 1) (Δ - u - a - 1) hmiss hineq'
        obtain ⟨hUsub, hUcard⟩ := Finset.mem_powersetCard.mp hUPu
        let D := insert z (insert b₁ U)
        have hD_card : D.card ≤ u + 2 := by
          calc D.card ≤ (insert b₁ U).card + 1 := Finset.card_insert_le _ _
            _ ≤ U.card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
            _ = u + 2 := by omega
        have hD_conn : (G.induce (D : Set V)).Connected :=
          connected_insert_of_adj G (insert b₁ U)
            (connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (Finset.mem_erase.mp (hUsub hw)).2)
            z b₁ (Finset.mem_insert_self _ _) hb₁z
        let R := (Finset.univ \ D).filter (fun v => ∀ w ∈ D, ¬ G.Adj w v)
        have hR_sub : R ⊆ M ∪ T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x) := by
          intro v hv
          have hvnotD := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
          have hvno := (Finset.mem_filter.mp hv).2
          have hvz : v ≠ z := fun h => hvnotD (h ▸ Finset.mem_insert_self _ _)
          by_cases hvW : v ∈ W
          · exact False.elim (hvno z (Finset.mem_insert_self _ _) (hBranchI v hvW).symm)
          · by_cases hvSW : v ∈ S_W
            · by_cases hvNb1 : v ∈ Nb1
              · exact False.elim (hvno b₁ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
                  ((G.mem_neighborFinset b₁ v).mp (Finset.mem_erase.mp hvNb1).2))
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hvSW, hvNb1⟩)
            · have hvT : v ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩,
                fun h => (Finset.mem_union.mp h).elim hvW hvSW⟩
              exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvT, fun w hw =>
                hvno w (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))⟩)
        have hR_card : R.card ≤ M.card + (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card :=
          (Finset.card_le_card hR_sub).trans (Finset.card_union_le _ _)
        have habs := cds_absorption G hConn D ⟨z, Finset.mem_insert_self _ _⟩ hD_conn
        have h2s_le : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
        exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s_le).trans habs

/-! ### Arithmetic Certificates for `s ≥ 19` (`decide` for `19 ≤ s ≤ 54`, pure algebra for `s ≥ 55`) -/

private lemma seven_mul_pow3_lt_pow5 : ∀ a : ℕ, 7 ≤ a → 7 * a * 3 ^ (a + 1) < 5 ^ (a + 1) := by
  intro a ha
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hpow : 0 < 3 ^ (k + 1) := Nat.pos_of_ne_zero (by positivity)
    have h1 : 21 * 3 ^ (k + 1) < 2 * (7 * k * 3 ^ (k + 1)) := by nlinarith only [hk, hpow]
    calc 7 * (k + 1) * 3 ^ (k + 2)
        = 3 * (7 * k * 3 ^ (k + 1)) + 21 * 3 ^ (k + 1) := by ring
      _ < 3 * (7 * k * 3 ^ (k + 1)) + 2 * (7 * k * 3 ^ (k + 1)) := Nat.add_lt_add_left h1 _
      _ = 5 * (7 * k * 3 ^ (k + 1)) := by ring
      _ < 5 * 5 ^ (k + 1) := Nat.mul_lt_mul_of_pos_left ih (by omega)
      _ = 5 ^ (k + 2) := by ring

private lemma four_mul_pow3_lt_pow5 : ∀ u : ℕ, 3 ≤ u → 4 * 3 ^ u < 5 ^ u := by
  intro u hu
  induction u, hu using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    calc 4 * 3 ^ (k + 1) = 3 * (4 * 3 ^ k) := by ring
      _ < 3 * 5 ^ k := Nat.mul_lt_mul_of_pos_left ih (by omega)
      _ < 5 * 5 ^ k := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = 5 ^ (k + 1) := by ring

/-- Universal `F1` (`u = a + 1`) binomial bound for ALL `s ≥ 55`, `4 ≤ Δ`, `3 * Δ ≤ s + 12`, `2 * a + 2 ≤ Δ`. -/
lemma delZ_f1_binom_ge_55 {s Δ a : ℕ}
    (hs : 55 ≤ s) (hΔ : 4 ≤ Δ) (hcap : 3 * Δ ≤ s + 12) (ha : 2 * a + 2 ≤ Δ) :
    (2 * Δ - 3 - a) * Nat.choose (Δ + a - 2) (a + 1) <
      (Δ - (a + 1) - a) * Nat.choose (s - 1) (a + 1) := by
  rcases a with _ | _ | k
  · -- a = 0, u = 1
    change (2 * Δ - 3) * Nat.choose (Δ - 2) 1 < (Δ - 1) * Nat.choose (s - 1) 1
    rw [Nat.choose_one_right, Nat.choose_one_right]
    have h1 : 2 * Δ - 3 < s - 1 := by omega
    have h2 : Δ - 2 < Δ - 1 := by omega
    calc (2 * Δ - 3) * (Δ - 2) < (s - 1) * (Δ - 2) := Nat.mul_lt_mul_of_pos_right h1 (by omega)
      _ < (s - 1) * (Δ - 1) := Nat.mul_lt_mul_of_pos_left h2 (by omega)
      _ = (Δ - 1) * (s - 1) := by ring
  · -- a = 1, u = 2
    change (2 * Δ - 3 - 1) * Nat.choose (Δ + 1 - 2) 2 < (Δ - 2 - 1) * Nat.choose (s - 1) 2
    rw [Nat.choose_two_right, Nat.choose_two_right]
    set m1 := Δ + 1 - 2
    obtain ⟨qm, hqm⟩ := Nat.even_mul_pred_self m1 |>.two_dvd
    obtain ⟨qs, hqs⟩ := Nat.even_mul_pred_self (s - 1) |>.two_dvd
    have hdm : m1 * (m1 - 1) / 2 = qm := by omega
    have hds : (s - 1) * (s - 1 - 1) / 2 = qs := by omega
    rw [hdm, hds]
    have hmul : (2 * Δ - 3 - 1) * (m1 * (m1 - 1)) < (Δ - 2 - 1) * ((s - 1) * (s - 1 - 1)) := by
      have hcoef : 2 * Δ - 3 - 1 ≤ 4 * (Δ - 2 - 1) := by omega
      have hsq : 4 * (m1 * (m1 - 1)) < (s - 1) * (s - 1 - 1) := by
        have h1 : 2 * m1 < s - 1 := by omega
        have h2 : 2 * (m1 - 1) < s - 1 - 1 := by omega
        calc 4 * (m1 * (m1 - 1)) = (2 * m1) * (2 * (m1 - 1)) := by ring
          _ < (s - 1) * (s - 1 - 1) := Nat.mul_lt_mul_of_lt_of_lt h1 h2
      calc (2 * Δ - 3 - 1) * (m1 * (m1 - 1))
          ≤ 4 * (Δ - 2 - 1) * (m1 * (m1 - 1)) := Nat.mul_le_mul_right _ hcoef
        _ = (Δ - 2 - 1) * (4 * (m1 * (m1 - 1))) := by ring
        _ < (Δ - 2 - 1) * ((s - 1) * (s - 1 - 1)) := Nat.mul_lt_mul_of_pos_left hsq (by omega)
    rw [hqm, hqs] at hmul
    nlinarith only [hmul]
  · -- a = k + 2 ≥ 2, u = k + 3 ≥ 3
    set a := k + 2
    set m := Δ + a - 2
    set u := a + 1
    have hms : m ≤ s - 1 := by omega
    have hratio : ∀ p q : ℕ, 0 < p → p * m ≤ q * (s - 1) →
        p ^ u * Nat.choose m u ≤ q ^ u * Nat.choose (s - 1) u := by
      intro p q _ hpq
      have hch := choose_mul_pow_le (m := m) (s := s - 1) hms u
      have hpow : (p * m) ^ u ≤ (q * (s - 1)) ^ u := Nat.pow_le_pow_left hpq u
      rw [mul_pow, mul_pow] at hpow
      have hmul : p ^ u * Nat.choose m u * m ^ u ≤ q ^ u * Nat.choose (s - 1) u * m ^ u := by
        calc p ^ u * Nat.choose m u * m ^ u
            = Nat.choose m u * (p ^ u * m ^ u) := by ring
          _ ≤ Nat.choose m u * (q ^ u * (s - 1) ^ u) := Nat.mul_le_mul_left _ hpow
          _ = q ^ u * (Nat.choose m u * (s - 1) ^ u) := by ring
          _ ≤ q ^ u * (m ^ u * Nat.choose (s - 1) u) := Nat.mul_le_mul_left _ hch
          _ = q ^ u * Nat.choose (s - 1) u * m ^ u := by ring
      exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by omega : 0 < m))
    rcases Nat.eq_zero_or_pos (Nat.choose m u) with hzero | hpos
    · rw [hzero, Nat.mul_zero]
      exact Nat.mul_pos (by omega) (Nat.choose_pos (by omega))
    · by_cases h4a : 4 * a ≤ Δ
      · have hr := hratio 5 3 (by omega) (by omega)
        have hc1 : 2 * Δ - 3 - a ≤ 4 * (Δ - u - a) := by omega
        have hc2 : 4 * 3 ^ u < 5 ^ u := four_mul_pow3_lt_pow5 u (by omega)
        have hlt : (2 * Δ - 3 - a) * 3 ^ u < (Δ - u - a) * 5 ^ u := by
          calc (2 * Δ - 3 - a) * 3 ^ u ≤ 4 * (Δ - u - a) * 3 ^ u := Nat.mul_le_mul_right _ hc1
            _ = (Δ - u - a) * (4 * 3 ^ u) := by ring
            _ < (Δ - u - a) * 5 ^ u := Nat.mul_lt_mul_of_pos_left hc2 (by omega)
        apply Nat.lt_of_mul_lt_mul_left (a := 5 ^ u)
        calc 5 ^ u * ((2 * Δ - 3 - a) * Nat.choose m u)
            = (2 * Δ - 3 - a) * (5 ^ u * Nat.choose m u) := by ring
          _ ≤ (2 * Δ - 3 - a) * (3 ^ u * Nat.choose (s - 1) u) := Nat.mul_le_mul_left _ hr
          _ = ((2 * Δ - 3 - a) * 3 ^ u) * Nat.choose (s - 1) u := by ring
          _ < ((Δ - u - a) * 5 ^ u) * Nat.choose (s - 1) u :=
              Nat.mul_lt_mul_of_pos_right hlt (Nat.choose_pos (by omega))
          _ = 5 ^ u * ((Δ - u - a) * Nat.choose (s - 1) u) := by ring
      · by_cases ha7 : 7 ≤ a
        · have hr := hratio 5 3 (by omega) (by omega)
          have hc1 : 2 * Δ - 3 - a ≤ 7 * a := by omega
          have hc2 : 7 * a * 3 ^ u < 5 ^ u := seven_mul_pow3_lt_pow5 a ha7
          have hlt : (2 * Δ - 3 - a) * 3 ^ u < (Δ - u - a) * 5 ^ u := by
            calc (2 * Δ - 3 - a) * 3 ^ u ≤ 7 * a * 3 ^ u := Nat.mul_le_mul_right _ hc1
              _ < 5 ^ u := hc2
              _ ≤ (Δ - u - a) * 5 ^ u := Nat.le_mul_of_pos_left _ (by omega)
          apply Nat.lt_of_mul_lt_mul_left (a := 5 ^ u)
          calc 5 ^ u * ((2 * Δ - 3 - a) * Nat.choose m u)
              = (2 * Δ - 3 - a) * (5 ^ u * Nat.choose m u) := by ring
            _ ≤ (2 * Δ - 3 - a) * (3 ^ u * Nat.choose (s - 1) u) := Nat.mul_le_mul_left _ hr
            _ = ((2 * Δ - 3 - a) * 3 ^ u) * Nat.choose (s - 1) u := by ring
            _ < ((Δ - u - a) * 5 ^ u) * Nat.choose (s - 1) u :=
                Nat.mul_lt_mul_of_pos_right hlt (Nat.choose_pos (by omega))
            _ = 5 ^ u * ((Δ - u - a) * Nat.choose (s - 1) u) := by ring
        · by_cases ha5 : 5 ≤ a
          · have hr := hratio 2 1 (by omega) (by omega)
            rw [one_pow, one_mul] at hr
            have hlt : 2 * Δ - 3 - a < (Δ - u - a) * 2 ^ u := by
              have h64 : 64 ≤ 2 ^ u := by
                have : 2 ^ 6 ≤ 2 ^ u := Nat.pow_le_pow_right (by omega) (by omega)
                simpa using this
              have h1 : 2 * Δ - 3 - a < 64 := by omega
              calc 2 * Δ - 3 - a < 64 := h1
                _ ≤ 2 ^ u := h64
                _ ≤ (Δ - u - a) * 2 ^ u := Nat.le_mul_of_pos_left _ (by omega)
            calc (2 * Δ - 3 - a) * Nat.choose m u
                < (Δ - u - a) * 2 ^ u * Nat.choose m u := Nat.mul_lt_mul_of_pos_right hlt hpos
              _ = (Δ - u - a) * (2 ^ u * Nat.choose m u) := by ring
              _ ≤ (Δ - u - a) * Nat.choose (s - 1) u := Nat.mul_le_mul_left _ hr
          · have hr := hratio 3 1 (by omega) (by omega)
            rw [one_pow, one_mul] at hr
            have hlt : 2 * Δ - 3 - a < (Δ - u - a) * 3 ^ u := by
              have h27 : 27 ≤ 3 ^ u := by
                have : 3 ^ 3 ≤ 3 ^ u := Nat.pow_le_pow_right (by omega) (by omega)
                simpa using this
              have h1 : 2 * Δ - 3 - a < 27 := by omega
              calc 2 * Δ - 3 - a < 27 := h1
                _ ≤ 3 ^ u := h27
                _ ≤ (Δ - u - a) * 3 ^ u := Nat.le_mul_of_pos_left _ (by omega)
            calc (2 * Δ - 3 - a) * Nat.choose m u
                < (Δ - u - a) * 3 ^ u * Nat.choose m u := Nat.mul_lt_mul_of_pos_right hlt hpos
              _ = (Δ - u - a) * (3 ^ u * Nat.choose m u) := by ring
              _ ≤ (Δ - u - a) * Nat.choose (s - 1) u := Nat.mul_le_mul_left _ hr

/-- Exact `D_cap(s)` for `delZ` (`s ≥ 19`). -/
def dCapDelZ (s : ℕ) : ℕ :=
  match s with
  | 19 => 11 | 20 => 11 | 21 => 11 | 22 => 11
  | 23 => 12 | 24 => 12 | 25 => 12 | 26 => 13 | 27 => 13 | 28 => 13
  | 29 => 14 | 30 => 14 | 31 => 14
  | _ => (s + 12) / 3

private lemma nv3Bound_delZ_small {s : ℕ} (hs19 : 19 ≤ s) (hs31 : s ≤ 31) :
    nv3Bound s (point3Weights s (by omega)) < (2 * s + dCapDelZ s + 1 : ℚ) := by
  interval_cases s <;> (unfold nv3Bound point3Weights dCapDelZ; norm_num)

private def checkF2_I (s Δ a : ℕ) : Bool :=
  (List.range' (a + 1) (Δ - 2 * a - 1)).any fun u =>
    decide (u ≤ s) &&
    decide ((2 * Δ - 3 - a) * Nat.choose (Δ + a - 2) u < (Δ - u - a) * Nat.choose s u)

private def checkF2_II (s Δ a : ℕ) : Bool :=
  ((List.range' (a + 1) (Δ - 2 * a - 1)).any fun u =>
    decide (u ≤ s - 1) &&
    decide ((2 * Δ - 3 - a) * Nat.choose (Δ + a - 2) u < (Δ - u - a) * Nat.choose (s - 1) u)) ||
  ((List.range' 1 (Δ - a - 2)).any fun u =>
    decide (u ≤ s - 1) &&
    decide ((2 * Δ - 3 - a) * Nat.choose (Δ - 1) u < (Δ - u - a - 1) * Nat.choose (s - 1) u))

private def checkDelZ19to54 : Bool :=
  (List.range' 19 36).all fun s =>
    (List.range' 4 (dCapDelZ s - 3)).all fun Δ =>
      (List.range ((Δ - 2) / 2 + 1)).all fun a =>
        (decide (a = 0) || checkF2_I s Δ a) && checkF2_II s Δ a

private lemma checkDelZ19to54_eq_true : checkDelZ19to54 = true := by decide

private lemma delZ_f2_19to54 {s Δ a : ℕ}
    (hs19 : 19 ≤ s) (hs54 : s ≤ 54) (hΔ4 : 4 ≤ Δ) (hΔcap : Δ ≤ dCapDelZ s)
    (ha : 2 * a + 2 ≤ Δ) :
    (1 ≤ a → ∃ u : ℕ, a + 1 ≤ u ∧ u + a + 1 ≤ Δ ∧ u ≤ s ∧
      (2 * Δ - 3 - a) * Nat.choose (Δ + a - 2) u < (Δ - u - a) * Nat.choose s u) ∧
    ((∃ u : ℕ, a + 1 ≤ u ∧ u + a + 1 ≤ Δ ∧ u ≤ s - 1 ∧
      (2 * Δ - 3 - a) * Nat.choose (Δ + a - 2) u < (Δ - u - a) * Nat.choose (s - 1) u) ∨
     (∃ u : ℕ, 1 ≤ u ∧ u + a + 2 ≤ Δ ∧ u ≤ s - 1 ∧
      (2 * Δ - 3 - a) * Nat.choose (Δ - 1) u < (Δ - u - a - 1) * Nat.choose (s - 1) u)) := by
  have hcheck := checkDelZ19to54_eq_true
  unfold checkDelZ19to54 at hcheck
  rw [List.all_eq_true] at hcheck
  have h1 := hcheck s (List.mem_range'_1.mpr ⟨hs19, by omega⟩)
  rw [List.all_eq_true] at h1
  have h2 := h1 Δ (List.mem_range'_1.mpr ⟨hΔ4, by omega⟩)
  rw [List.all_eq_true] at h2
  have h3 := h2 a (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h3
  refine ⟨?_, ?_⟩
  · intro ha1
    have hI : checkF2_I s Δ a = true := h3.1.elim (fun h0 => by omega) id
    unfold checkF2_I at hI
    rw [List.any_eq_true] at hI
    obtain ⟨u, hu_mem, hu_ok⟩ := hI
    rw [List.mem_range'_1] at hu_mem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hu_ok
    exact ⟨u, hu_mem.1, by omega, hu_ok.1, hu_ok.2⟩
  · have hII : checkF2_II s Δ a = true := h3.2
    unfold checkF2_II at hII
    rw [Bool.or_eq_true] at hII
    rcases hII with hA | hB
    · left
      rw [List.any_eq_true] at hA
      obtain ⟨u, hu_mem, hu_ok⟩ := hA
      rw [List.mem_range'_1] at hu_mem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hu_ok
      exact ⟨u, hu_mem.1, by omega, hu_ok.1, hu_ok.2⟩
    · right
      rw [List.any_eq_true] at hB
      obtain ⟨u, hu_mem, hu_ok⟩ := hB
      rw [List.mem_range'_1] at hu_mem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hu_ok
      exact ⟨u, hu_mem.1, by omega, hu_ok.1, hu_ok.2⟩

/-- **`2 * dCapDelZ s ≤ s + 3` for `s ≥ 19`** (the `2Δ ≤ s+3` side condition of the
Hoa window engine, uniformly in `s`). -/
lemma two_mul_dCapDelZ_le {s : ℕ} (hs : 19 ≤ s) : 2 * dCapDelZ s ≤ s + 3 := by
  rcases Nat.lt_or_ge s 32 with hlt | hge
  · interval_cases s <;> decide
  · have hcap32 : dCapDelZ s = (s + 12) / 3 := by
      unfold dCapDelZ
      match s, hge with
      | n + 32, _ => rfl
    rw [hcap32]
    have h3 : 3 * ((s + 12) / 3) ≤ s + 12 := Nat.mul_div_le (s + 12) 3
    omega

/-- **`dCapDelZ s ≤ s - 2` for `s ≥ 19`** (the `Δ ≤ s - 2` side condition of the
window extractor). -/
lemma dCapDelZ_le_s_sub_two {s : ℕ} (hs : 19 ≤ s) : dCapDelZ s ≤ s - 2 := by
  rcases Nat.lt_or_ge s 32 with hlt | hge
  · interval_cases s <;> decide
  · have hcap32 : dCapDelZ s = (s + 12) / 3 := by
      unfold dCapDelZ
      match s, hge with
      | n + 32, _ => rfl
    rw [hcap32]
    have h3 : 3 * ((s + 12) / 3) ≤ s + 12 := Nat.mul_div_le (s + 12) 3
    omega

/-- **Cardinality window for `19 ≤ s` (0 sorry, no `htough`!)**: a connected `G` with
`∀ v ≠ z, s ≤ G.degree v` and `Ls G < 2s` has at most `2s + dCapDelZ s` vertices. -/
theorem delZ_card_le_two_s_add_dCapDelZ [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s : ℕ} (hs : 19 ≤ s)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hLs : Ls G < 2 * (s : ℝ)) :
    Fintype.card V ≤ 2 * s + dCapDelZ s := by
  by_contra hle
  push Not at hle
  set Δ := Fintype.card V - 2 * s with hΔdef
  have hΔ : dCapDelZ s < Δ := by omega
  have hcard_gt : nv3Bound s (point3Weights s (by omega)) < (Fintype.card V : ℚ) := by
    by_cases hs32 : 32 ≤ s
    · have hcap32 : dCapDelZ s = (s + 12) / 3 := by
        unfold dCapDelZ
        match s, hs32 with
        | n + 32, _ => rfl
      have h1 := nv3Bound_point3_lt_s_ge_32 hs32
      have h2 : (7 * (s : ℚ) + 13) / 3 ≤ (Fintype.card V : ℚ) := by
        have : 7 * s + 13 ≤ 3 * Fintype.card V := by omega
        have hq : (7 * (s : ℚ) + 13) ≤ 3 * (Fintype.card V : ℚ) := by exact_mod_cast this
        linarith
      exact lt_of_lt_of_le h1 h2
    · have h1 := nv3Bound_delZ_small hs (by omega)
      have h2 : (2 * s + dCapDelZ s + 1 : ℚ) ≤ (Fintype.card V : ℚ) := by
        exact_mod_cast (show 2 * s + dCapDelZ s + 1 ≤ Fintype.card V by omega)
      exact lt_of_lt_of_le h1 h2
  have hLs2 := deadLeaf3_ls_ge_two_s_delZ G hConn (by omega) z hrest hcard_gt
  linarith

/-- **Hoa-window absurdity, `19 ≤ s` (0 sorry, no `htough`!)**: given the extracted
window `(W, S_W)` (or any window with the same three incidence/cardinality bounds) there
is no such graph. Abstracted out of `delZ_close_ge19_of_oneTough`. -/
theorem delZ_absurd_of_hoa_window_ge19 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s Δ : ℕ} (hs : 19 ≤ s) (hΔ4 : 4 ≤ Δ)
    (hΔcap : Δ ≤ dCapDelZ s) (hn : Fintype.card V = 2 * s + Δ)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v) (hdz : G.degree z < s)
    (hLs : Ls G < 2 * (s : ℝ))
    (W S_W : Finset V) (hW_ne : W.Nonempty) (hdisj : Disjoint W S_W)
    (hzW : z ∉ W) (hzSW : z ∉ S_W)
    (hW_nbr : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W)
    (hW_lb : s + 3 ≤ W.card + Δ) (hSW_ub : 2 * S_W.card + 4 ≤ 2 * s + Δ) : False := by
  have h2Δ : 2 * Δ ≤ s + 3 := by
    have := two_mul_dCapDelZ_le hs
    omega
  have hSW_lo : s - 1 ≤ S_W.card := by
    obtain ⟨w₀, hw₀⟩ := hW_ne
    have h1 := Finset.card_le_card (hW_nbr w₀ hw₀)
    have h2 := hrest w₀ (fun h => hzW (h ▸ hw₀))
    rw [← G.card_neighborFinset_eq_degree] at h2
    by_cases hz : z ∈ G.neighborFinset w₀
    · have := Finset.card_erase_of_mem hz; omega
    · rw [Finset.erase_eq_of_notMem hz] at h1; omega
  set a := S_W.card - (s - 1) with ha_def
  have ha : 2 * a + 2 ≤ Δ := by omega
  by_cases hs55 : 55 ≤ s
  · have hcap3 : 3 * Δ ≤ s + 12 := by
      have hcap32 : dCapDelZ s = (s + 12) / 3 := by
        unfold dCapDelZ
        match s, (by omega : 32 ≤ s) with
        | n + 32, _ => rfl
      have hle : Δ ≤ (s + 12) / 3 := by omega
      have h1 : 3 * Δ ≤ 3 * ((s + 12) / 3) := Nat.mul_le_mul_left 3 hle
      have h2 : 3 * ((s + 12) / 3) ≤ s + 12 := Nat.mul_div_le (s + 12) 3
      omega
    have hf1 := delZ_f1_binom_ge_55 hs55 (by omega) hcap3 ha
    have hLs2 : (2 * s : ℝ) ≤ Ls G :=
      delZ_hoa_e_cancellation G hConn z (by omega) (by omega) h2Δ hrest hn
        W S_W hW_ne hdisj hzW hzSW hW_nbr hW_lb hSW_ub
        (fun _ => ⟨a + 1, le_rfl, by omega, by omega,
          lt_of_lt_of_le hf1 (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega)))⟩)
        (Or.inl ⟨a + 1, le_rfl, by omega, by omega, hf1⟩)
    linarith
  · have hs54 : s ≤ 54 := by omega
    obtain ⟨hI, hII⟩ := delZ_f2_19to54 hs hs54 (by omega) hΔcap ha
    have hLs2 : (2 * s : ℝ) ≤ Ls G :=
      delZ_hoa_e_cancellation G hConn z (by omega) (by omega) h2Δ hrest hn
        W S_W hW_ne hdisj hzW hzSW hW_nbr hW_lb hSW_ub hI hII
    linarith

/-- **Complete 1-Tough `δ(G) < s` Closure for ALL `s ≥ 19` (0 sorry!)**:
For any connected graph `G` with `19 ≤ s`, `∀ v ≠ z, s ≤ G.degree v`, `G.degree z < s`,
`2s + 1 ≤ |V|`, `IsOneTough (G - z)`, and `Ls G < 2s`, `G` is traceable! -/
theorem delZ_close_ge19_of_oneTough [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s : ℕ} (hs : 19 ≤ s)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hdz : G.degree z < s)
    (hn_lo : 2 * s + 1 ≤ Fintype.card V)
    (htough : IsOneTough (G.induce {v : V | v ≠ z}))
    (hLs : Ls G < 2 * (s : ℝ)) :
    IsTraceable G := by
  by_cases hn4 : Fintype.card V ≤ 2 * s + 4
  · exact delZ_close_2s1_to_2s4 G hConn z (by omega) hrest hdz hn_lo hn4 htough hLs
  · by_contra hnotT
    have hcap := delZ_card_le_two_s_add_dCapDelZ G hConn z hs hrest hLs
    set Δ := Fintype.card V - 2 * s with hΔdef
    have hn_eq : Fintype.card V = 2 * s + Δ := by omega
    have hΔcap : Δ ≤ dCapDelZ s := by omega
    have hΔle : Δ ≤ s - 2 := by
      have := dCapDelZ_le_s_sub_two hs
      omega
    obtain ⟨W, S_W, hWne, hdisj, hzW, hzSW, hW_nbr, hW_card, hSW_hi⟩ :=
      delZ_hoa_window_extract G hConn z (by omega) (by omega) hΔle hrest hn_eq htough hnotT
    exact False.elim (delZ_absurd_of_hoa_window_ge19 G hConn z hs (by omega) hΔcap hn_eq
      hrest hdz hLs W S_W hWne hdisj hzW hzSW hW_nbr hW_card hSW_hi)

end WOWII190
