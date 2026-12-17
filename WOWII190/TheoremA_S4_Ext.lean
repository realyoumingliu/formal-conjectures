import WOWII190.TheoremA_S34_Small
import WOWII190.DeadLeafPlus2

/-! # `TheoremA_S4_Ext.lean` — Unconditional `s = 4, δ ≥ 4` for `n = 14` and `n ≥ 17` (0 sorry)
Combined with `TheoremA_S34_Small` (`n ≤ 13`), leaves ONLY `n ∈ {15, 16}` for `s = 4, δ ≥ 4`! -/

namespace WOWII190
open SimpleGraph Finset Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem nonOneTough_s4_k2_n14 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hmin : ∀ v : V, 4 ≤ G.degree v) (hcard : Fintype.card V = 14)
    (S : Finset V) (hk : S.card = 2)
    (f : {v : V // v ∉ S} → Fin (S.card + 2)) (hsurj : Function.Surjective f)
    (hconst : ∀ u v : {v : V // v ∉ S}, G.Adj u.1 v.1 → f u = f v) : (8 : ℝ) ≤ Ls G := by
  obtain ⟨v0, hv0S⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hge3 : ∀ i : Fin (S.card + 2), 3 ≤ (cutFiber S f i).card := fun i => by
    obtain ⟨u, hu⟩ := cutFiber_nonempty S f hsurj i
    have := cutFiber_card_lower G S f hconst hmin i hu; omega
  have heq3 : ∀ i : Fin (S.card + 2), (cutFiber S f i).card = 3 := fun i => by
    by_contra hne
    have hgt : 4 ≤ (cutFiber S f i).card := by have := hge3 i; omega
    have hsum := sum_cutFiber_card_add_S S f
    have hrest : 3 * (Finset.univ.erase i).card ≤ ∑ j ∈ Finset.univ.erase i, (cutFiber S f j).card :=
      (by simp [mul_comm] : 3 * (Finset.univ.erase i).card = ∑ _j ∈ Finset.univ.erase i, 3).trans_le
        (Finset.sum_le_sum fun j _ => hge3 j)
    have hsplit : ∑ j : Fin (S.card + 2), (cutFiber S f j).card =
        (cutFiber S f i).card + ∑ j ∈ Finset.univ.erase i, (cutFiber S f j).card :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    have her : (Finset.univ.erase i).card = S.card + 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; omega
    omega
  have hadj_v0 : ∀ u : V, u ∉ S → G.Adj v0 u := by
    intro u huS
    let i := f ⟨u, huS⟩
    have hu : u ∈ cutFiber S f i := Finset.mem_filter.mpr ⟨Finset.mem_univ u, huS, rfl⟩
    have hci : (cutFiber S f i).card = 3 := heq3 i
    have hsub : G.neighborFinset u ⊆ (cutFiber S f i).erase u ∪ S := fun w hw => by
      rw [G.mem_neighborFinset] at hw; rw [Finset.mem_union, Finset.mem_erase]
      by_cases hwS : w ∈ S
      · exact Or.inr hwS
      · exact Or.inl ⟨hw.ne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwS,
          (hconst ⟨u, huS⟩ ⟨w, hwS⟩ hw).symm⟩⟩
    have hSsub : S ⊆ G.neighborFinset u := by
      by_contra hnot; rw [Finset.not_subset] at hnot; obtain ⟨w, hwS, hwnot⟩ := hnot
      have hsub2 : G.neighborFinset u ⊆ (cutFiber S f i).erase u ∪ S.erase w := fun x hx =>
        (Finset.mem_union.mp (hsub hx)).elim (Finset.mem_union_left _)
          (fun h2 => Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨fun hxw => hwnot (hxw ▸ hx), h2⟩))
      have hle := (Finset.card_le_card hsub2).trans (Finset.card_union_le _ _)
      rw [G.card_neighborFinset_eq_degree, Finset.card_erase_of_mem hu, Finset.card_erase_of_mem hwS] at hle
      have := hmin u; omega
    exact ((G.mem_neighborFinset u v0).mp (hSsub hv0S)).symm
  have hdeg_v0 : 8 ≤ G.degree v0 := by
    rw [← G.card_neighborFinset_eq_degree]
    have hsub : Sᶜ ⊆ G.neighborFinset v0 := fun u hu =>
      (G.mem_neighborFinset v0 u).mpr (hadj_v0 u (Finset.mem_compl.mp hu))
    have hc : Sᶜ.card = 12 := by rw [Finset.card_compl]; omega
    exact (by omega : 8 ≤ Sᶜ.card).trans (Finset.card_le_card hsub)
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
  exact (show (8 : ℝ) ≤ ((leafFinset T0).card : ℝ) by exact_mod_cast hdeg_v0.trans hL0).trans
    (ls_ge_leaves_of_subtree G hG T0 hT0)

theorem theoremA_s4_n14 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hmin : ∀ v : V, 4 ≤ G.degree v)
    (hn : Fintype.card V = 14) (hLs : Ls G < 8) : IsTraceable G := by
  by_contra hnot_tr
  have htough : IsOneTough (JoinK1 G) := by
    by_contra hnot
    obtain ⟨S, hSne, f, hsurj, hconst⟩ := exists_cut_of_not_oneTough_joinK1 G hConn hnot
    have hScard_pos : 1 ≤ S.card := Finset.card_pos.mpr hSne
    have h8 : (8 : ℝ) ≤ Ls G := by
      by_cases h1 : S.card = 1
      · obtain ⟨v₀, rfl⟩ := Finset.card_eq_one.mp h1
        have h := nonOneTough_k1 G hConn (s := 4) (by omega) hmin v₀ f hsurj hconst
        norm_num at h; exact h
      · by_cases h2 : S.card = 2
        · exact nonOneTough_s4_k2_n14 G hConn hmin hn S h2 f hsurj hconst
        · by_cases h3 : S.card = 3
          · have h := nonOneTough_k_pred_ge2 G hConn (s := 4) (by omega) hmin (by omega) S (by omega) f hsurj hconst
            norm_num at h; exact h
          · have h := nonOneTough_t_ge_s_ls_ge_two_s G hConn (s := 4) (by omega) hmin (by omega) S (by omega)
              (card_connectedComponent_ge_of_surj_cut G S f hsurj hconst)
            norm_num at h; exact h
    linarith
  obtain ⟨W, S_W, hWne, hWSW_disj, hW_nbr, hW_card, hS_bound⟩ :=
    joinK1_hoa_window_extract G hConn (s := 4) (Δ := 6) (by omega) hmin (by omega) htough hnot_tr
      (joinK1_dom_bmsv G (s := 4) hmin (by omega) htough)
  have ⟨w₀, hw₀⟩ := hWne
  have hs_le_SW : 4 ≤ S_W.card := by
    have h1 := hmin w₀; rw [← G.card_neighborFinset_eq_degree] at h1
    exact le_trans h1 (Finset.card_le_card (hW_nbr w₀ hw₀))
  have ha_le : S_W.card - 4 ≤ 1 := by omega
  have hbinom : ∃ u : ℕ, (S_W.card - 4) + 1 ≤ u ∧ u + (S_W.card - 4) + 1 ≤ 6 ∧
      (2 * 6 - 7 - (S_W.card - 4)) * Nat.choose (6 - 4 + (S_W.card - 4)) u <
        (6 - u - (S_W.card - 4)) * Nat.choose 4 u := by
    refine ⟨2, by omega, by omega, ?_⟩
    set a := S_W.card - 4
    interval_cases a <;> decide
  have h8 : (2 * (4 : ℕ) : ℝ) ≤ Ls G :=
    hoa_e_cancellation_ls_ge_two_s G hConn (s := 4) (Δ := 6) (by omega) (by omega) hmin (by omega)
      W S_W hWne hWSW_disj hW_nbr hW_card (by omega) hbinom
  norm_num at h8; linarith

theorem theoremA_s4_n_ge_17 [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hmin : ∀ v : V, 4 ≤ G.degree v) (hcard : 17 ≤ Fintype.card V) :
    (8 : ℝ) ≤ Ls G := by
  have h := deadLeaf_ls_ge_two_s_of_plus2 G hG (s := 4) (by omega) hmin (by
    have hnZ : (17 : ℤ) ≤ (Fintype.card V : ℤ) := by exact_mod_cast hcard
    norm_num; linarith)
  norm_num at h; exact h

theorem theoremC_s4_delZ_n_ge_17 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v) (hcard : 17 ≤ Fintype.card V) :
    (8 : ℝ) ≤ Ls G := by
  have h := deadLeaf_ls_ge_two_s_of_plus2_delZ G hG (s := 4) (by omega) z hrest (by
    have hnZ : (17 : ℤ) ≤ (Fintype.card V : ℤ) := by exact_mod_cast hcard
    norm_num; linarith)
  norm_num at h; exact h

end WOWII190
