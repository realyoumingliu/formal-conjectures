import WOWII190.HoaClosure
import WOWII190.TheoremA_Sge86

/-! # `TheoremA_S34_Small.lean` — Unconditional `δ ≥ s`, `s ∈ {3, 4}`, `n ≤ 2s + 5` (0 sorry) -/

namespace WOWII190
open SimpleGraph Finset Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem nonOneTough_k_mid_impossible_s34 (G : SimpleGraph V) [DecidableRel G.Adj]
    {s : ℕ} (hs3 : 3 ≤ s) (hs4 : s ≤ 4) (hmin : ∀ v : V, s ≤ G.degree v)
    (hcard : Fintype.card V ≤ 2 * s + 5) (S : Finset V) (hk_lo : 2 ≤ S.card) (hk_hi : S.card ≤ s - 2)
    (f : {v : V // v ∉ S} → Fin (S.card + 2)) (hsurj : Function.Surjective f)
    (hconst : ∀ u v : {v : V // v ∉ S}, G.Adj u.1 v.1 → f u = f v) : False := by
  have hsum := sum_cutFiber_card_add_S S f
  have heach : ∀ i : Fin (S.card + 2), 3 ≤ (cutFiber S f i).card := fun i => by
    obtain ⟨u, hu⟩ := cutFiber_nonempty S f hsurj i
    have := cutFiber_card_lower G S f hconst hmin i hu; omega
  have hlb : (S.card + 2) * 3 ≤ ∑ i : Fin (S.card + 2), (cutFiber S f i).card :=
    (by simp : (S.card + 2) * 3 = ∑ _i : Fin (S.card + 2), 3).trans_le (Finset.sum_le_sum fun i _ => heach i)
  omega

theorem nonOneTough_k_pred_ge2 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) {s : ℕ} (hs : 2 ≤ s) (hmin : ∀ v : V, s ≤ G.degree v)
    (hcard : Fintype.card V ≤ 3 * s + 2) (S : Finset V) (hk : S.card = s - 1)
    (f : {v : V // v ∉ S} → Fin (S.card + 2)) (hsurj : Function.Surjective f)
    (hconst : ∀ u v : {v : V // v ∉ S}, G.Adj u.1 v.1 → f u = f v) : (2 * s : ℝ) ≤ Ls G := by
  obtain ⟨v0, hv0S⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hge2 : ∀ i : Fin (S.card + 2), 2 ≤ (cutFiber S f i).card := fun i => by
    obtain ⟨u, hu⟩ := cutFiber_nonempty S f hsurj i
    have := cutFiber_card_lower G S f hconst hmin i hu; omega
  let smallIdx := Finset.univ.filter (fun i : Fin (S.card + 2) => (cutFiber S f i).card = 2)
  have hsmall_card : s ≤ smallIdx.card := by
    by_contra hlt
    have hbig : ∀ i ∈ Finset.univ \ smallIdx, 3 ≤ (cutFiber S f i).card := fun i hi => by
      have hne2 : (cutFiber S f i).card ≠ 2 := fun h =>
        (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      have := hge2 i; omega
    have hsplit : ∑ i : Fin (S.card + 2), (cutFiber S f i).card =
        (∑ i ∈ smallIdx, (cutFiber S f i).card) + (∑ i ∈ Finset.univ \ smallIdx, (cutFiber S f i).card) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    have h1 : ∑ i ∈ smallIdx, (cutFiber S f i).card = 2 * smallIdx.card := by
      calc ∑ i ∈ smallIdx, (cutFiber S f i).card
          = ∑ _i ∈ smallIdx, (2 : ℕ) := Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2)
        _ = 2 * smallIdx.card := by simp [mul_comm]
    have h2 : 3 * (Finset.univ \ smallIdx).card ≤ ∑ i ∈ Finset.univ \ smallIdx, (cutFiber S f i).card :=
      (by simp [mul_comm] : 3 * (Finset.univ \ smallIdx).card = ∑ _i ∈ Finset.univ \ smallIdx, 3).trans_le
        (Finset.sum_le_sum hbig)
    have hdiff : (Finset.univ \ smallIdx).card = (S.card + 2) - smallIdx.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hsum := sum_cutFiber_card_add_S S f
    have hle_sm : smallIdx.card ≤ S.card + 2 := by simpa using Finset.card_le_univ smallIdx
    omega
  have hadj_v0 : ∀ i ∈ smallIdx, ∀ u ∈ cutFiber S f i, G.Adj v0 u := by
    intro i hi u hu
    have hci : (cutFiber S f i).card = 2 := (Finset.mem_filter.mp hi).2
    obtain ⟨huS, hfu⟩ := (Finset.mem_filter.mp hu).2
    have hsub : G.neighborFinset u ⊆ (cutFiber S f i).erase u ∪ S := fun w hw => by
      rw [G.mem_neighborFinset] at hw; rw [Finset.mem_union, Finset.mem_erase]
      by_cases hwS : w ∈ S
      · exact Or.inr hwS
      · exact Or.inl ⟨hw.ne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwS,
          (hconst ⟨u, huS⟩ ⟨w, hwS⟩ hw).symm.trans hfu⟩⟩
    have hSsub : S ⊆ G.neighborFinset u := by
      by_contra hnot; rw [Finset.not_subset] at hnot; obtain ⟨w, hwS, hwnot⟩ := hnot
      have hsub2 : G.neighborFinset u ⊆ (cutFiber S f i).erase u ∪ S.erase w := fun x hx =>
        (Finset.mem_union.mp (hsub hx)).elim (Finset.mem_union_left _)
          (fun h2 => Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨fun hxw => hwnot (hxw ▸ hx), h2⟩))
      have hle := (Finset.card_le_card hsub2).trans (Finset.card_union_le _ _)
      rw [G.card_neighborFinset_eq_degree, Finset.card_erase_of_mem hu, Finset.card_erase_of_mem hwS] at hle
      have := hmin u; omega
    exact ((G.mem_neighborFinset u v0).mp (hSsub hv0S)).symm
  let U := smallIdx.biUnion (fun i => cutFiber S f i)
  have hU_sub : U ⊆ G.neighborFinset v0 := fun u hu => by
    obtain ⟨i, hi, hui⟩ := Finset.mem_biUnion.mp hu
    exact (G.mem_neighborFinset v0 u).mpr (hadj_v0 i hi u hui)
  have hU_card : 2 * s ≤ U.card := by
    rw [Finset.card_biUnion fun i _ j _ hij => cutFiber_disjoint S f hij]
    have hsum : ∑ i ∈ smallIdx, (cutFiber S f i).card = 2 * smallIdx.card := by
      calc ∑ i ∈ smallIdx, (cutFiber S f i).card
          = ∑ _i ∈ smallIdx, (2 : ℕ) := Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2)
        _ = 2 * smallIdx.card := by simp [mul_comm]
    omega
  have hdeg_v0 : 2 * s ≤ G.degree v0 := by
    rw [← G.card_neighborFinset_eq_degree]; exact hU_card.trans (Finset.card_le_card hU_sub)
  let Tbase : Subgraph G :=
    { verts := {v0}, Adj := fun _ _ => False, adj_sub := False.elim, edge_vert := False.elim,
      symm := ⟨fun _ _ => False.elim⟩ }
  have hTbase : IsTree Tbase.coe := by
    haveI : Nonempty Tbase.verts := ⟨⟨v0, rfl⟩⟩
    refine ⟨SimpleGraph.Connected.mk fun a b => ?_, fun _ p hp => ?_⟩
    · have ha : a = ⟨v0, rfl⟩ := Subtype.ext a.2; have hb : b = ⟨v0, rfl⟩ := Subtype.ext b.2; rw [ha, hb]
    · cases p with
    | nil => exact absurd hp.three_le_length (by simp)
    | cons hadj _ => exact False.elim hadj
  let S0 := G.neighborFinset v0
  have hS0_disj : ∀ w ∈ S0, w ∉ Tbase.verts := fun w hw hmem =>
    G.loopless.irrefl v0 ((G.mem_neighborFinset v0 w).mp hw |> fun h => hmem ▸ h)
  have hS0_adj : ∀ w ∈ S0, G.Adj v0 w := fun w hw => (G.mem_neighborFinset v0 w).mp hw
  let T0 := addStarSub Tbase v0 rfl S0 hS0_adj
  have hT0 : IsTree T0.coe := isTree_addStarSub G Tbase hTbase v0 rfl S0 hS0_disj hS0_adj
  have hL0 : G.degree v0 ≤ (leafFinset T0).card := by
    rw [← G.card_neighborFinset_eq_degree]
    refine Finset.card_le_card fun w hw => ?_
    rw [leafFinset, Finset.mem_filter, Set.mem_toFinset]
    exact ⟨Or.inr hw, addStarSub_degree_new G Tbase v0 rfl S0 hS0_disj hS0_adj hw⟩
  exact (show (2 * s : ℝ) ≤ ((leafFinset T0).card : ℝ) by exact_mod_cast hdeg_v0.trans hL0).trans
    (ls_ge_leaves_of_subtree G hG T0 hT0)

theorem joinK1_isOneTough_s34 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) {s : ℕ} (hs3 : 3 ≤ s) (hs4 : s ≤ 4)
    (hmin : ∀ v : V, s ≤ G.degree v) (hn : Fintype.card V ≤ 2 * s + 5)
    (hLs : Ls G < 2 * (s : ℝ)) : IsOneTough (JoinK1 G) := by
  by_contra hnot
  obtain ⟨S, hSne, f, hsurj, hconst⟩ := exists_cut_of_not_oneTough_joinK1 G hConn hnot
  have hScard_pos : 1 ≤ S.card := Finset.card_pos.mpr hSne
  have hn3 : Fintype.card V ≤ 3 * s + 2 := by omega
  have h2s_le : (2 * s : ℝ) ≤ Ls G := by
    by_cases h1 : S.card = 1
    · obtain ⟨v₀, rfl⟩ := Finset.card_eq_one.mp h1
      exact nonOneTough_k1 G hConn hs3 hmin v₀ f hsurj hconst
    · by_cases hmid : S.card ≤ s - 2
      · exact False.elim (nonOneTough_k_mid_impossible_s34 G hs3 hs4 hmin hn S (by omega) hmid f hsurj hconst)
      · by_cases hpred : S.card = s - 1
        · exact nonOneTough_k_pred_ge2 G hConn (by omega) hmin hn3 S hpred f hsurj hconst
        · exact nonOneTough_t_ge_s_ls_ge_two_s G hConn hs3 hmin hn3 S (by omega)
            (card_connectedComponent_ge_of_surj_cut G S f hsurj hconst)
  linarith

theorem isTraceable_of_minDeg_le_2s5_s34 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) {s : ℕ} (hs3 : 3 ≤ s) (hs4 : s ≤ 4)
    (hmin : ∀ v : V, s ≤ G.degree v) (hn : Fintype.card V ≤ 2 * s + 5)
    (hLs : Ls G < 2 * (s : ℝ)) : IsTraceable G := by
  by_contra hnot_tr
  have hn3 : Fintype.card V ≤ 3 * s + 2 := by omega
  have htough := joinK1_isOneTough_s34 G hConn hs3 hs4 hmin hn hLs
  obtain ⟨I, hI_indep, hI_card, hNI_le⟩ :=
    joinK1_hoa_indep_of_not_traceable G hConn hmin hn3 htough hnot_tr (joinK1_dom_bmsv G hmin hn3 htough)
  exact not_exists_hoa_indep_of_n_le_2s5 G (by omega) hn htough I hI_indep hI_card hNI_le

end WOWII190
