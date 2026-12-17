import WOWII190.BMSVThm5Case2Prep

namespace WOWII190

open SimpleGraph Finset Classical

variable {W : Type*} [Fintype W] [DecidableEq W]

section BMSV5Case2Core

/-- **BMSV Theorem 5, Case 2.2.2 Core Structure** (L818–851) -/
lemma bmsv5_case2_2_2_core (H : SimpleGraph W) [DecidableRel H.Adj]
    {ℓ : ℕ} (C : CycleVec H ℓ)
    (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    (hsigma3 : ∀ x y z : W, x ≠ y → x ≠ z → y ≠ z →
      ¬ H.Adj x y → ¬ H.Adj x z → ¬ H.Adj y z →
      Fintype.card W ≤ H.degree x + H.degree y + H.degree z)
    {K : Finset W} (hKne : K.Nonempty)
    (hK_out : ∀ z ∈ K, z ∉ C.verts)
    (hK_closed : ∀ x ∈ K, ∀ y, H.Adj x y → y ∉ C.verts → y ∈ K)
    {A_idx : Finset (Fin ℓ)} (hne : A_idx.Nonempty) (hA2 : 2 ≤ A_idx.card)
    (hA_def : ∀ i : Fin ℓ, i ∈ A_idx ↔ ∃ h ∈ K, H.Adj h (C.f i))
    (hA_no_consec : ∀ a ∈ A_idx, nextIdx a ∉ A_idx)
    (hA_gap2 : ∀ a ∈ A_idx, nextIdx (nextIdx a) ∉ A_idx)
    (hall2 : ∀ i ∈ A_idx, ∀ j ∈ A_idx, i ≠ j → HasKPath H C K 2 i j)
    {r s x_r y_r : Fin ℓ}
    (hr : r ∈ A_idx) (hs : s ∈ A_idx) (hrs : r ≠ s)
    (hxr : IsSegVertex H C A_idx hne r x_r)
    (hxy : nextIdx x_r = y_r) (hyr_notA : y_r ∉ A_idx) (hyr_seg : segStart A_idx hne y_r = r)
    (hreach : ReachOut H C (nextIdx s) y_r)
    (hus_s' : H.Adj (C.f (nextIdx s)) (C.f (nextA A_idx hA2 s))) :
    let s' := nextA A_idx hA2 s
    let w_s := prevIdx s'
    let r' := nextA A_idx hA2 r
    let w_r := prevIdx r'
    H.Adj (C.f w_s) (C.f y_r) ∧
    nextIdx y_r = prevIdx w_r ∧
    ¬ H.Adj (C.f (nextIdx s)) (C.f (nextIdx y_r)) ∧
    (∀ v : Fin ℓ, 0 < cycDist s v → cycDist s v ≤ cycDist s s' → v ≠ nextIdx s →
      H.Adj (C.f (nextIdx s)) (C.f v)) ∧
    (∀ v : Fin ℓ, 0 < cycDist r v → cycDist r v ≤ cycDist r y_r → v ≠ nextIdx r →
      H.Adj (C.f (nextIdx r)) (C.f v)) := by
  have hℓ := C.hm
  let s' := nextA A_idx hA2 s
  let w_s := prevIdx s'
  let r' := nextA A_idx hA2 r
  let w_r := prevIdx r'
  have hs'_mem : s' ∈ A_idx := nextA_mem A_idx hA2 s
  have hs'_ne : s' ≠ s := nextA_ne A_idx hA2 s
  have hr'_mem : r' ∈ A_idx := nextA_mem A_idx hA2 r
  have hr'_ne : r' ≠ r := nextA_ne A_idx hA2 r
  have hr'_ne_s' : r' ≠ s' := fun h => hrs (nextA_injective A_idx hA2 hr hs h)
  obtain ⟨hws_notA, hws_seg, hws_next, hws_ne_us, _, _⟩ :=
    segEnd_props hℓ A_idx hne hA2 hA_no_consec hA_gap2 hs
  change w_s ∉ A_idx at hws_notA
  change segStart A_idx hne w_s = s at hws_seg
  change nextIdx w_s = s' at hws_next
  change w_s ≠ nextIdx s at hws_ne_us
  obtain ⟨hwr_notA, hwr_seg, hwr_next, hwr_ne_ur, hpwr_notA, hpwr_seg⟩ :=
    segEnd_props hℓ A_idx hne hA2 hA_no_consec hA_gap2 hr
  change w_r ∉ A_idx at hwr_notA
  change segStart A_idx hne w_r = r at hwr_seg
  change nextIdx w_r = r' at hwr_next
  change w_r ≠ nextIdx r at hwr_ne_ur
  change prevIdx w_r ∉ A_idx at hpwr_notA
  change segStart A_idx hne (prevIdx w_r) = r at hpwr_seg
  have hur := isSegVertex_nextIdx C A_idx hne hr (hA_no_consec r hr)
  have hus := isSegVertex_nextIdx C A_idx hne hs (hA_no_consec s hs)
  have hws_sv : IsSegVertex H C A_idx hne s w_s := ⟨hws_notA, hws_seg, hws_next.symm ▸ hus_s'⟩
  have ⟨hc_xr, hc_ny, hc_yr_wr, hc_wr_r', hc_r'_s, hc_us, hc_ws, hc_ws_end⟩ :
      cycDist s' x_r + 1 = cycDist s' y_r ∧
      cycDist s' y_r + 1 = cycDist s' (nextIdx y_r) ∧
      cycDist s' y_r ≤ cycDist s' w_r ∧
      cycDist s' w_r + 1 = cycDist s' r' ∧
      cycDist s' r' ≤ cycDist s' s ∧
      cycDist s' s + 1 = cycDist s' (nextIdx s) ∧
      cycDist s' (nextIdx s) < cycDist s' w_s ∧
      cycDist s' w_s = ℓ - 1 := by
    have hd_s'w : cycDist s' w_s = ℓ - 1 := by
      have h1 : cycDist w_s s' = 1 := by
        have := cycDist_nextIdx_right hℓ w_s w_s (nextIdx_ne_self hℓ w_s); rw [cycDist_self, hws_next] at this; exact this
      have h2 := cycDist_add_symm s' w_s (fun h => hws_notA (h.symm ▸ hs'_mem))
      omega
    have hmin_s : cycDist s s' ≤ cycDist s r := nextA_min A_idx hA2 hr hrs
    have hadd_s := cycDist_add_of_le s s' r hmin_s
    have hsym_ss' := cycDist_add_symm s s' hs'_ne.symm
    have hlt_sr := cycDist_lt (by omega : 0 < ℓ) s r
    have hle_rs : cycDist s' r ≤ cycDist s' s := by omega
    have h_yr_bet := (segStart_iff_between A_idx hne hA2 hr).mp ⟨hyr_notA, hyr_seg⟩
    change 0 < cycDist r y_r ∧ cycDist r y_r < cycDist r r' at h_yr_bet
    have h_r_na_le : cycDist r r' ≤ cycDist r s := nextA_min A_idx hA2 hs hrs.symm
    have hadd_r_s := cycDist_add_of_le s' r s hle_rs
    have hlt_l := cycDist_lt (by omega : 0 < ℓ) s' s
    have hle_r_r' : cycDist s' r ≤ cycDist s' r' := by
      by_contra hgt
      have h2 := cycDist_add_of_le s' r' r (by omega)
      have hsym_rr' := cycDist_add_symm r r' hr'_ne.symm
      omega
    have hadd_r_r' := cycDist_add_of_le s' r r' hle_r_r'
    have hle_r_yr : cycDist s' r ≤ cycDist s' y_r := by
      by_contra hgt
      have h2 := cycDist_add_of_le s' y_r r (by omega)
      have hsym_ry := cycDist_add_symm r y_r (fun h => hyr_notA (h.symm ▸ hr))
      omega
    have hadd_r_yr := cycDist_add_of_le s' r y_r hle_r_yr
    have hyr_ne_s' : y_r ≠ s' := fun h => hyr_notA (h ▸ hs'_mem)
    have hny_ne_s' : nextIdx y_r ≠ s' := fun h => by
      have : y_r = w_s := nextIdx_injective hℓ (h.trans hws_next.symm)
      exact hrs (hyr_seg.symm.trans (this ▸ hws_seg))
    have h1 := cycDist_nextIdx_right hℓ s' x_r (by rw [hxy]; exact hyr_ne_s')
    rw [hxy] at h1
    have h2 := cycDist_nextIdx_right hℓ s' y_r hny_ne_s'
    have h3 := cycDist_nextIdx_right hℓ s' w_r (by rw [hwr_next]; exact hr'_ne_s')
    rw [hwr_next] at h3
    have h4 := cycDist_nextIdx_right hℓ s' s (fun h => hA_no_consec s hs (h ▸ hs'_mem))
    have h5 : cycDist s' (nextIdx s) < cycDist s' w_s := by
      have hlt_w := cycDist_lt (by omega : 0 < ℓ) s' (nextIdx s)
      have hne_d : cycDist s' (nextIdx s) ≠ cycDist s' w_s := fun h => hws_ne_us.symm (cycDist_eq_of_eq_mod h)
      omega
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, h5, hd_s'w⟩
  have hno_xr_ny : ¬ H.Adj (C.f x_r) (C.f (nextIdx y_r)) :=
    bmsv5_obs3_reachOut_yr C hmax hK_out hK_closed hne hA_def hA_no_consec hr hs hrs
      (hall2 r hr s hs hrs) hxr hxy hyr_notA hreach
  have hno_xr_nny : ¬ H.Adj (C.f x_r) (C.f (nextIdx (nextIdx y_r))) :=
    bmsv5_obs4_reachOut_yr C hmax hK_out hK_closed hne hA_def hA_no_consec hall2
      hr hs hrs hxr hxy hyr_notA hreach
  have hno_ws_ny : ¬ H.Adj (C.f w_s) (C.f (nextIdx y_r)) := fun hadj =>
    bmsv5_obs10_reachOut C hmax hK_out hK_closed hA_def (hall2 s hs s' hs'_mem hs'_ne.symm) hyr_notA
      (by omega) (by omega) (by omega) (by omega) (by omega) hreach hadj
  have hxr_ne_ws : x_r ≠ w_s := fun h => hrs (by rw [← hxr.2.1, h, hws_seg])
  have hy_arc1 : cycDist x_r y_r < cycDist x_r w_s :=
    (cycDist_arc1_iff_base s' x_r w_s y_r (by omega)).mpr ⟨by omega, by omega⟩
  have hny_arc1 : cycDist x_r (nextIdx y_r) < cycDist x_r w_s :=
    (cycDist_arc1_iff_base s' x_r w_s (nextIdx y_r) (by omega)).mpr ⟨by omega, by omega⟩
  have hny_out_xw : nextIdx y_r ∉ BSet H C x_r w_s := by
    rw [mem_BSet_arc1 C hxr_ne_ws hny_arc1]; push Not; exact ⟨hno_xr_nny, hno_ws_ny⟩
  have hy_notu : ∀ i ∈ A_idx, i ≠ r → i ≠ s → y_r ≠ nextIdx i := by
    intro i hi hir _ hEq
    have := segStart_nextIdx_of_mem hℓ A_idx hne hi (hA_no_consec i hi)
    rw [← hEq, hyr_seg] at this; exact hir this.symm
  have hny_notu : ∀ i ∈ A_idx, i ≠ r → i ≠ s → nextIdx y_r ≠ nextIdx i := by
    intro i hi hir _ hEq
    by_cases hnyA : nextIdx y_r ∈ A_idx
    · exact hA_no_consec i hi (hEq ▸ hnyA)
    · have := segStart_nextIdx_of_notMem hℓ A_idx hne y_r hnyA
      rw [hyr_seg, hEq, segStart_nextIdx_of_mem hℓ A_idx hne hi (hA_no_consec i hi)] at this
      exact hir this
  have hws_yr : H.Adj (C.f w_s) (C.f y_r) := by
    by_contra hno
    have hy_out_xw : y_r ∉ BSet H C x_r w_s := by
      rw [mem_BSet_arc1 C hxr_ne_ws hy_arc1]; push Not; exact ⟨hno_xr_ny, hno⟩
    exact bmsv5_obs7 H C hmax hsigma3 hKne hK_out hK_closed hne hA_def hA_no_consec hall2
      hr hs hrs hxr hws_sv (nextIdx_ne_self hℓ y_r).symm hy_notu hny_notu hy_out_xw hny_out_xw
  have hno_xr_wr : ¬ H.Adj (C.f x_r) (C.f w_r) := by
    intro hadj
    obtain ⟨P, hneP, hPlen, hPnd, hPch, hPK, hPhd, hPlt⟩ := hall2 r' hr'_mem s' hs'_mem hr'_ne_s'
    let a1 := arcFwd C s' x_r
    let a2 := arcRev C w_r y_r
    let a3 := arcRev C w_s r'
    have hne1 : a1 ≠ [] := by intro h; have := congrArg List.length h; simp [a1, arcFwd_length] at this
    have hne2 : a2 ≠ [] := by intro h; have := congrArg List.length h; simp [a2, arcRev_length] at this
    have hne3 : a3 ≠ [] := by intro h; have := congrArg List.length h; simp [a3, arcRev_length] at this
    have ht2 := cycDist_add_of_le s' y_r w_r hc_yr_wr
    have ht3 := cycDist_add_of_le s' r' w_s (by omega)
    let L : List W := P ++ a1 ++ a2 ++ a3
    have hlenL : L.length = P.length + ℓ := by
      simp only [L, a1, a2, a3, List.length_append, arcFwd_length, arcRev_length]; omega
    have hneL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL; omega
    have hndL : L.Nodup := by
      have heq : L = ([P, a1, a2, a3]).flatten := by simp [L, List.append_assoc]
      rw [heq]
      apply nodup_concat_of_pairwise_disj
      · intro B hB; simp at hB
        rcases hB with rfl | rfl | rfl | rfl
        · exact hPnd
        · exact arcFwd_nodup C _ _
        · exact arcRev_nodup C _ _
        · exact arcRev_nodup C _ _
      · have hd0 : cycDist s' s' = 0 := cycDist_self _
        have hi1 := arcFwd_in_interval C (base := s') (p := s') (q := x_r) (by rw [hd0]; exact Nat.zero_le _)
        have hi2 := arcRev_in_interval C (base := s') (p := y_r) (q := w_r) hc_yr_wr
        have hi3 := arcRev_in_interval C (base := s') (p := r') (q := w_s) (by omega)
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, List.Pairwise.nil, and_true]
        exact ⟨⟨list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcFwd_verts C _ _ hz),
                list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcRev_verts C _ _ hz),
                list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcRev_verts C _ _ hz)⟩,
               ⟨disj_of_cycDist_intervals C hi1 hi2 (by omega),
                disj_of_cycDist_intervals C hi1 hi3 (by omega)⟩,
               disj_of_cycDist_intervals C hi2 hi3 (by omega),
               fun _ h => False.elim h⟩
    have hc1 : (P ++ a1).IsChain H.Adj :=
      isChain_append_of_adj hPch (arcFwd_isChain C _ _) hneP hne1
        (by simp only [a1, arcFwd_head]; exact hPlt)
    have hc2 : (P ++ a1 ++ a2).IsChain H.Adj :=
      isChain_append_of_adj hc1 (arcRev_isChain C _ _)
        (List.append_ne_nil_of_right_ne_nil _ hne1) hne2
        (by rw [List.getLast_append_of_ne_nil _ hne1]; simp only [a1, a2, arcFwd_getLast, arcRev_head]; exact hadj)
    have hcL : L.IsChain H.Adj :=
      isChain_append_of_adj hc2 (arcRev_isChain C _ _)
        (List.append_ne_nil_of_right_ne_nil _ hne2) hne3
        (by rw [List.getLast_append_of_ne_nil _ hne2]; simp only [a2, a3, arcRev_getLast, arcRev_head]; exact hws_yr.symm)
    have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
      have hlast : L.getLast hneL = C.f r' := by
        dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hne3]; exact arcRev_getLast C _ _
      have hhead : L.head hneL = P.head hneP :=
        head_of_eq_append hneL hneP (R := a1 ++ (a2 ++ a3)) (by simp only [L, List.append_assoc])
      rw [hlast, hhead]; exact hPhd
    exact (hmax L.length (by omega)).false (CycleVec.ofList L (by omega) hndL hcL hwrapL)
  have hyr_ne_wr : y_r ≠ w_r := fun h => hno_xr_wr (h ▸ hxy ▸ C.adj x_r)
  have hd_pwr : cycDist s' (prevIdx w_r) + 1 = cycDist s' w_r := by
    have h1 := cycDist_nextIdx_right hℓ s' (prevIdx w_r) (by rw [nextIdx_prevIdx hℓ w_r]; exact fun h => hwr_notA (h ▸ hs'_mem))
    rw [nextIdx_prevIdx hℓ w_r] at h1; omega
  have hno_ws_pwr : ¬ H.Adj (C.f w_s) (C.f (prevIdx w_r)) := by
    intro hadj
    obtain ⟨P, hneP, hPlen, hPnd, hPch, hPK, hPhd, hPlt⟩ := hall2 r' hr'_mem s' hs'_mem hr'_ne_s'
    let a1 := arcFwd C s' (prevIdx w_r)
    let a2 := arcRev C w_s r'
    have hne1 : a1 ≠ [] := by intro h; have := congrArg List.length h; simp [a1, arcFwd_length] at this
    have hne2 : a2 ≠ [] := by intro h; have := congrArg List.length h; simp [a2, arcRev_length] at this
    have ht2 := cycDist_add_of_le s' r' w_s (by omega)
    let L : List W := P ++ a1 ++ a2
    have hlenL : L.length = P.length + (ℓ - 1) := by
      simp only [L, a1, a2, List.length_append, arcFwd_length, arcRev_length]; omega
    have hneL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL; omega
    have hndL : L.Nodup := by
      have heq : L = ([P, a1, a2]).flatten := by simp [L, List.append_assoc]
      rw [heq]
      apply nodup_concat_of_pairwise_disj
      · intro B hB; simp at hB
        rcases hB with rfl | rfl | rfl
        · exact hPnd
        · exact arcFwd_nodup C _ _
        · exact arcRev_nodup C _ _
      · have hd0 : cycDist s' s' = 0 := cycDist_self _
        have hi1 := arcFwd_in_interval C (base := s') (p := s') (q := prevIdx w_r) (by rw [hd0]; exact Nat.zero_le _)
        have hi2 := arcRev_in_interval C (base := s') (p := r') (q := w_s) (by omega)
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, List.Pairwise.nil, and_true]
        exact ⟨⟨list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcFwd_verts C _ _ hz),
                list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcRev_verts C _ _ hz)⟩,
               disj_of_cycDist_intervals C hi1 hi2 (by omega),
               fun _ h => False.elim h⟩
    have hc1 : (P ++ a1).IsChain H.Adj :=
      isChain_append_of_adj hPch (arcFwd_isChain C _ _) hneP hne1
        (by simp only [a1, arcFwd_head]; exact hPlt)
    have hcL : L.IsChain H.Adj :=
      isChain_append_of_adj hc1 (arcRev_isChain C _ _)
        (List.append_ne_nil_of_right_ne_nil _ hne1) hne2
        (by rw [List.getLast_append_of_ne_nil _ hne1]; simp only [a1, a2, arcFwd_getLast, arcRev_head]; exact hadj.symm)
    have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
      have hlast : L.getLast hneL = C.f r' := by
        dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hne2]; exact arcRev_getLast C _ _
      have hhead : L.head hneL = P.head hneP :=
        head_of_eq_append hneL hneP (R := a1 ++ a2) (by simp only [L, List.append_assoc])
      rw [hlast, hhead]; exact hPhd
    exact (hmax L.length (by omega)).false (CycleVec.ofList L (by omega) hndL hcL hwrapL)
  have hny_eq_pwr : nextIdx y_r = prevIdx w_r := by
    by_contra hne_np
    have hlt_y_wr : cycDist s' y_r < cycDist s' w_r :=
      lt_of_le_of_ne hc_yr_wr (fun h => hyr_ne_wr (cycDist_eq_of_eq_mod h))
    have hpwr_arc1 : cycDist x_r (prevIdx w_r) < cycDist x_r w_s :=
      (cycDist_arc1_iff_base s' x_r w_s (prevIdx w_r) (by omega)).mpr ⟨by omega, by omega⟩
    have hpwr_out_xw : prevIdx w_r ∉ BSet H C x_r w_s := by
      rw [mem_BSet_arc1 C hxr_ne_ws hpwr_arc1]; push Not
      rw [nextIdx_prevIdx hℓ w_r]; exact ⟨hno_xr_wr, hno_ws_pwr⟩
    have hpwr_notu : ∀ i ∈ A_idx, i ≠ r → i ≠ s → prevIdx w_r ≠ nextIdx i := by
      intro i hi hir _ hEq
      have := segStart_nextIdx_of_mem hℓ A_idx hne hi (hA_no_consec i hi)
      rw [← hEq, hpwr_seg] at this; exact hir this.symm
    exact bmsv5_obs7 H C hmax hsigma3 hKne hK_out hK_closed hne hA_def hA_no_consec hall2
      hr hs hrs hxr hws_sv hne_np hny_notu hpwr_notu hny_out_xw hpwr_out_xw
  have hno_us_ny : ¬ H.Adj (C.f (nextIdx s)) (C.f (nextIdx y_r)) := fun hadj =>
    bmsv5_obs89_splice C hmax hK_out (hall2 s hs s' hs'_mem hs'_ne.symm)
      (by omega) (by omega) (by omega) (by omega) (by omega) hadj hws_yr
  have hno_ur_wr : ¬ H.Adj (C.f (nextIdx r)) (C.f w_r) := by
    intro hadj
    have hwr_eq : nextIdx (nextIdx y_r) = w_r := by rw [hny_eq_pwr, nextIdx_prevIdx hℓ w_r]
    have hle1 : cycDist (nextIdx r) (nextIdx r) ≤ cycDist (nextIdx r) y_r := by rw [cycDist_self]; exact Nat.zero_le _
    have hlt2 : cycDist (nextIdx r) y_r + 2 ≤ cycDist (nextIdx r) w_s := by
      have h1 := (segStart_iff_between A_idx hne hA2 hr).mp ⟨hyr_notA, hyr_seg⟩
      change 0 < cycDist r y_r ∧ cycDist r y_r < cycDist r r' at h1
      have h2 : cycDist r (nextIdx r) = 1 := by
        have := cycDist_nextIdx_right hℓ r r (nextIdx_ne_self hℓ r); rwa [cycDist_self] at this
      have h3 := cycDist_add_of_le r (nextIdx r) y_r (by omega)
      have h4 : cycDist r r' ≤ cycDist r s := nextA_min A_idx hA2 hs hrs.symm
      have h5 : cycDist r s + 2 ≤ cycDist r w_s := by
        have hws_bet := (segStart_iff_between A_idx hne hA2 hs).mp ⟨hws_notA, hws_seg⟩
        change 0 < cycDist s w_s ∧ cycDist s w_s < cycDist s s' at hws_bet
        have hmin_sr : cycDist s s' ≤ cycDist s r := nextA_min A_idx hA2 hr hrs
        have hadd_sw := cycDist_add_of_le s w_s r (by omega)
        have hsym_rs := cycDist_add_symm r s hrs
        have hsym_rw := cycDist_add_symm r w_s (fun h => hws_notA (h.symm ▸ hr))
        have h1' : cycDist s (nextIdx s) = 1 := by
          have := cycDist_nextIdx_right hℓ s s (nextIdx_ne_self hℓ s); rwa [cycDist_self] at this
        have hne_1 : cycDist s w_s ≠ 1 := fun h => hws_ne_us (cycDist_eq_of_eq_mod (h.trans h1'.symm))
        omega
      have h6 := cycDist_add_of_le r (nextIdx r) w_s (by omega)
      omega
    exact bmsv5_obs4 C hmax hK_out hne hA_no_consec hr hs hrs (hall2 r hr s hs hrs) hur hws_sv
      hle1 hlt2 (hwr_eq.symm ▸ hadj) hws_yr
  have hur_ne_us : nextIdx r ≠ nextIdx s := fun h => hrs (nextIdx_injective hℓ h)
  have hny_arc1_uu : cycDist (nextIdx r) (nextIdx y_r) < cycDist (nextIdx r) (nextIdx s) := by
    have h1 := (segStart_iff_between A_idx hne hA2 hr).mp ⟨hyr_notA, hyr_seg⟩
    change 0 < cycDist r y_r ∧ cycDist r y_r < cycDist r r' at h1
    have h2 : cycDist r (nextIdx r) = 1 := by
      have := cycDist_nextIdx_right hℓ r r (nextIdx_ne_self hℓ r); rwa [cycDist_self] at this
    have h3 := cycDist_add_of_le r (nextIdx r) y_r (by omega)
    have h4 : cycDist r r' ≤ cycDist r s := nextA_min A_idx hA2 hs hrs.symm
    have hs_pos : 0 < cycDist r s := by by_contra h0; exact hrs ((cycDist_eq_zero_iff r s).mp (by omega))
    have h5 := cycDist_add_of_le r (nextIdx r) s (by omega)
    have h6 := cycDist_nextIdx_right hℓ (nextIdx r) s hur_ne_us.symm
    have h7 := cycDist_nextIdx_right hℓ (nextIdx r) y_r (fun h => hyr_notA ((nextIdx_injective hℓ h) ▸ hr))
    omega
  have hny_out_uu : nextIdx y_r ∉ BSet H C (nextIdx r) (nextIdx s) := by
    rw [mem_BSet_arc1 C hur_ne_us hny_arc1_uu]; push Not
    rw [hny_eq_pwr, nextIdx_prevIdx hℓ w_r]; exact ⟨hno_ur_wr, hny_eq_pwr ▸ hno_us_ny⟩
  -- Property (11)
  have hprop11 : ∀ v : Fin ℓ, 0 < cycDist s v → cycDist s v ≤ cycDist s s' → v ≠ nextIdx s →
      H.Adj (C.f (nextIdx s)) (C.f v) := by
    by_contra hnot; push Not at hnot
    let bad := Finset.univ.filter (fun v : Fin ℓ =>
      0 < cycDist s v ∧ cycDist s v ≤ cycDist s s' ∧ v ≠ nextIdx s ∧ ¬ H.Adj (C.f (nextIdx s)) (C.f v))
    have hbad_ne : bad.Nonempty := by
      obtain ⟨v0, h1, h2, h3, h4⟩ := hnot
      exact ⟨v0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3, h4⟩⟩
    obtain ⟨v, hv_mem, hv_max⟩ := Finset.exists_max_image bad (fun z => cycDist s z) hbad_ne
    obtain ⟨hv_pos, hv_le, hv_ne_us, hno_us_v⟩ := (Finset.mem_filter.mp hv_mem).2
    have hv_ne_s' : v ≠ s' := fun h => hno_us_v (h ▸ hus_s')
    have hv_lt : cycDist s v < cycDist s s' :=
      lt_of_le_of_ne hv_le (fun h => hv_ne_s' (cycDist_eq_of_eq_mod h))
    have hv_seg := (segStart_iff_between A_idx hne hA2 hs).mpr ⟨hv_pos, hv_lt⟩
    have hnv_ne_s : nextIdx v ≠ s := fun h => by
      have : v = prevIdx s := nextIdx_injective hℓ (h.trans (nextIdx_prevIdx hℓ s).symm)
      have ha1 : cycDist (prevIdx s) s = 1 := by
        have := cycDist_nextIdx_right hℓ (prevIdx s) (prevIdx s) (nextIdx_ne_self hℓ (prevIdx s))
        rw [cycDist_self, nextIdx_prevIdx hℓ s] at this; exact this
      have ha2 := cycDist_add_symm s (prevIdx s) (fun hh =>
        nextIdx_ne_self hℓ (prevIdx s) (by rw [nextIdx_prevIdx hℓ s]; exact hh))
      have hlt_l := cycDist_lt (by omega : 0 < ℓ) s s'
      rw [this] at hv_lt; omega
    have hd_nv := cycDist_nextIdx_right hℓ s v hnv_ne_s
    have hnv_ne_us : nextIdx v ≠ nextIdx s := fun h => hv_seg.1 ((nextIdx_injective hℓ h) ▸ hs)
    have hus_nv : H.Adj (C.f (nextIdx s)) (C.f (nextIdx v)) := by
      by_contra hno
      have hnv_bad : nextIdx v ∈ bad :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega, hnv_ne_us, hno⟩
      have := hv_max (nextIdx v) hnv_bad; omega
    have hpv_ne_s : prevIdx v ≠ s := fun h => hv_ne_us (by rw [← nextIdx_prevIdx hℓ v, h])
    have hd_s_us : cycDist s (nextIdx s) = 1 := by
      have := cycDist_nextIdx_right hℓ s s (nextIdx_ne_self hℓ s); rwa [cycDist_self] at this
    have hd_pv := cycDist_nextIdx_right hℓ s (prevIdx v) (by rw [nextIdx_prevIdx hℓ v]; exact fun h => hv_seg.1 (h ▸ hs))
    rw [nextIdx_prevIdx hℓ v] at hd_pv
    have hpv_pos : 0 < cycDist s (prevIdx v) := by
      by_contra h0; exact hpv_ne_s ((cycDist_eq_zero_iff s _).mp (by omega)).symm
    have hpv_seg := (segStart_iff_between A_idx hne hA2 hs).mpr ⟨hpv_pos, by change cycDist s (prevIdx v) < cycDist s s'; omega⟩
    have hpv_arc2_gap : cycDist (nextIdx s) (prevIdx v) + 2 ≤ cycDist (nextIdx s) (nextIdx r) := by
      have h1 := cycDist_add_of_le s (nextIdx s) (prevIdx v) (by omega)
      have h2 : cycDist s s' ≤ cycDist s r := nextA_min A_idx hA2 hr hrs
      have hr_pos : 0 < cycDist s r := by by_contra h0; exact hrs.symm ((cycDist_eq_zero_iff s r).mp (by omega))
      have h3 := cycDist_add_of_le s (nextIdx s) r (by omega)
      have h4 := cycDist_nextIdx_right hℓ (nextIdx s) r hur_ne_us
      omega
    have hno_ur_pv : ¬ H.Adj (C.f (nextIdx r)) (C.f (prevIdx v)) := fun hadj =>
      bmsv5_obs4 C hmax hK_out hne hA_no_consec hs hr hrs.symm (hall2 s hs r hr hrs.symm) hus hur
        (by rw [cycDist_self]; exact Nat.zero_le _) hpv_arc2_gap
        (by rw [nextIdx_prevIdx hℓ v]; exact hus_nv) hadj
    have hpv_out : prevIdx v ∉ BSet H C (nextIdx r) (nextIdx s) := by
      rw [mem_BSet_arc2 C hur_ne_us (by omega)]; push Not
      rw [nextIdx_prevIdx hℓ v]; exact ⟨hno_ur_pv, hno_us_v⟩
    have hne_pv_ny : prevIdx v ≠ nextIdx y_r := fun h => hrs (by
      rw [hny_eq_pwr] at h; rw [← hpv_seg.2, h, hpwr_seg])
    have hpv_notu : ∀ i ∈ A_idx, i ≠ r → i ≠ s → prevIdx v ≠ nextIdx i := by
      intro i hi _ his hEq
      have := segStart_nextIdx_of_mem hℓ A_idx hne hi (hA_no_consec i hi)
      rw [← hEq, hpv_seg.2] at this; exact his this.symm
    exact bmsv5_obs7 H C hmax hsigma3 hKne hK_out hK_closed hne hA_def hA_no_consec hall2
      hr hs hrs hur hus hne_pv_ny hpv_notu hny_notu hpv_out hny_out_uu
  -- Property (12)
  have hprop12 : ∀ v : Fin ℓ, 0 < cycDist r v → cycDist r v ≤ cycDist r y_r → v ≠ nextIdx r →
      H.Adj (C.f (nextIdx r)) (C.f v) := by
    by_contra hnot; push Not at hnot
    let bad := Finset.univ.filter (fun v : Fin ℓ =>
      0 < cycDist r v ∧ cycDist r v ≤ cycDist r y_r ∧ v ≠ nextIdx r ∧ ¬ H.Adj (C.f (nextIdx r)) (C.f v))
    have hbad_ne : bad.Nonempty := by
      obtain ⟨v0, h1, h2, h3, h4⟩ := hnot
      exact ⟨v0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3, h4⟩⟩
    obtain ⟨v, hv_mem, hv_max⟩ := Finset.exists_max_image bad (fun z => cycDist r z) hbad_ne
    obtain ⟨hv_pos, hv_le, hv_ne_ur, hno_ur_v⟩ := (Finset.mem_filter.mp hv_mem).2
    have hur_yr : H.Adj (C.f (nextIdx r)) (C.f y_r) := hxy ▸ hxr.2.2
    have hv_ne_yr : v ≠ y_r := fun h => hno_ur_v (h ▸ hur_yr)
    have hv_lt : cycDist r v < cycDist r y_r :=
      lt_of_le_of_ne hv_le (fun h => hv_ne_yr (cycDist_eq_of_eq_mod h))
    have h_yr_bet := (segStart_iff_between A_idx hne hA2 hr).mp ⟨hyr_notA, hyr_seg⟩
    have hv_seg := (segStart_iff_between A_idx hne hA2 hr).mpr ⟨hv_pos, by omega⟩
    have hnv_ne_r : nextIdx v ≠ r := fun h => by
      have : v = prevIdx r := nextIdx_injective hℓ (h.trans (nextIdx_prevIdx hℓ r).symm)
      have ha1 : cycDist (prevIdx r) r = 1 := by
        have := cycDist_nextIdx_right hℓ (prevIdx r) (prevIdx r) (nextIdx_ne_self hℓ (prevIdx r))
        rw [cycDist_self, nextIdx_prevIdx hℓ r] at this; exact this
      have ha2 := cycDist_add_symm r (prevIdx r) (fun hh =>
        nextIdx_ne_self hℓ (prevIdx r) (by rw [nextIdx_prevIdx hℓ r]; exact hh))
      have hlt_l := cycDist_lt (by omega : 0 < ℓ) r (nextA A_idx hA2 r)
      rw [this] at hv_lt; omega
    have hd_nv := cycDist_nextIdx_right hℓ r v hnv_ne_r
    have hnv_ne_ur : nextIdx v ≠ nextIdx r := fun h => hv_seg.1 ((nextIdx_injective hℓ h) ▸ hr)
    have hur_nv : H.Adj (C.f (nextIdx r)) (C.f (nextIdx v)) := by
      by_contra hno
      have hnv_bad : nextIdx v ∈ bad :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega, hnv_ne_ur, hno⟩
      have := hv_max (nextIdx v) hnv_bad; omega
    have hpv_ne_r : prevIdx v ≠ r := fun h => hv_ne_ur (by rw [← nextIdx_prevIdx hℓ v, h])
    have hd_r_ur : cycDist r (nextIdx r) = 1 := by
      have := cycDist_nextIdx_right hℓ r r (nextIdx_ne_self hℓ r); rwa [cycDist_self] at this
    have hd_pv := cycDist_nextIdx_right hℓ r (prevIdx v) (by rw [nextIdx_prevIdx hℓ v]; exact fun h => hv_seg.1 (h ▸ hr))
    rw [nextIdx_prevIdx hℓ v] at hd_pv
    have hpv_pos : 0 < cycDist r (prevIdx v) := by
      by_contra h0; exact hpv_ne_r ((cycDist_eq_zero_iff r _).mp (by omega)).symm
    have hpv_seg := (segStart_iff_between A_idx hne hA2 hr).mpr ⟨hpv_pos, by omega⟩
    have hpv_arc1_gap : cycDist (nextIdx r) (prevIdx v) + 2 ≤ cycDist (nextIdx r) (nextIdx s) := by
      have h1 := cycDist_add_of_le r (nextIdx r) (prevIdx v) (by omega)
      have h2 := nextA_min A_idx hA2 hs hrs.symm
      have hs_pos : 0 < cycDist r s := by by_contra h0; exact hrs ((cycDist_eq_zero_iff r s).mp (by omega))
      have h3 := cycDist_add_of_le r (nextIdx r) s (by omega)
      have h4 := cycDist_nextIdx_right hℓ (nextIdx r) s hur_ne_us.symm
      omega
    have hno_us_pv : ¬ H.Adj (C.f (nextIdx s)) (C.f (prevIdx v)) := fun hadj =>
      bmsv5_obs4 C hmax hK_out hne hA_no_consec hr hs hrs (hall2 r hr s hs hrs) hur hus
        (by rw [cycDist_self]; exact Nat.zero_le _) hpv_arc1_gap
        (by rw [nextIdx_prevIdx hℓ v]; exact hur_nv) hadj
    have hpv_out : prevIdx v ∉ BSet H C (nextIdx r) (nextIdx s) := by
      rw [mem_BSet_arc1 C hur_ne_us (by omega)]; push Not
      rw [nextIdx_prevIdx hℓ v]; exact ⟨hno_ur_v, hno_us_pv⟩
    have hne_pv_ny : prevIdx v ≠ nextIdx y_r := fun h => by
      have h1 := cycDist_nextIdx_right hℓ r y_r (fun h0 => by
        rw [hny_eq_pwr] at h0; exact hpwr_notA (h0 ▸ hr))
      have : cycDist r (prevIdx v) = cycDist r (nextIdx y_r) := congrArg _ h
      omega
    have hpv_notu : ∀ i ∈ A_idx, i ≠ r → i ≠ s → prevIdx v ≠ nextIdx i := by
      intro i hi hir _ hEq
      have := segStart_nextIdx_of_mem hℓ A_idx hne hi (hA_no_consec i hi)
      rw [← hEq, hpv_seg.2] at this; exact hir this.symm
    exact bmsv5_obs7 H C hmax hsigma3 hKne hK_out hK_closed hne hA_def hA_no_consec hall2
      hr hs hrs hur hus hne_pv_ny hpv_notu hny_notu hpv_out hny_out_uu
  exact ⟨hws_yr, hny_eq_pwr, hno_us_ny, hprop11, hprop12⟩

omit [Fintype W] in
/-- **Step E, Subcase II.a** (L887–896) -/
lemma bmsv5_stepE_no_reachOut_other {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ)
    (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    {K : Finset W} (hK_out : ∀ z ∈ K, z ∉ C.verts)
    (hK_closed : ∀ x ∈ K, ∀ y, H.Adj x y → y ∉ C.verts → y ∈ K)
    {A_idx : Finset (Fin ℓ)} (hne : A_idx.Nonempty) (hA2 : 2 ≤ A_idx.card)
    (hA_def : ∀ i : Fin ℓ, i ∈ A_idx ↔ ∃ h ∈ K, H.Adj h (C.f i))
    (hA_no_consec : ∀ a ∈ A_idx, nextIdx a ∉ A_idx)
    (hA_gap2 : ∀ a ∈ A_idx, nextIdx (nextIdx a) ∉ A_idx)
    (hall2 : ∀ a ∈ A_idx, ∀ b ∈ A_idx, a ≠ b → HasKPath H C K 2 a b)
    {r i y_r x y : Fin ℓ}
    (hr : r ∈ A_idx) (hi : i ∈ A_idx) (hir : i ≠ r)
    (hyr_notA : y_r ∉ A_idx) (hyr_seg : segStart A_idx hne y_r = r)
    (hny_eq : nextIdx y_r = prevIdx (prevIdx (nextA A_idx hA2 r)))
    (hx_notA : x ∉ A_idx) (hx_seg : segStart A_idx hne x = i)
    (hui_yr : H.Adj (C.f (nextIdx i)) (C.f y_r))
    (hwi_yr : H.Adj (C.f (prevIdx (nextA A_idx hA2 i))) (C.f y_r))
    (hui_nx : x ≠ prevIdx (nextA A_idx hA2 i) → H.Adj (C.f (nextIdx i)) (C.f (nextIdx x)))
    (hy_mem : y = nextIdx y_r ∨ y = nextIdx (nextIdx y_r)) :
    ¬ ReachOut H C x y := by
  intro hreach
  have hℓ := C.hm
  let i' := nextA A_idx hA2 i
  let w_i := prevIdx i'
  let r' := nextA A_idx hA2 r
  let w_r := prevIdx r'
  have hi'_mem : i' ∈ A_idx := nextA_mem A_idx hA2 i
  have hi'_ne : i' ≠ i := nextA_ne A_idx hA2 i
  have hr'_mem : r' ∈ A_idx := nextA_mem A_idx hA2 r
  have hr'_ne : r' ≠ r := nextA_ne A_idx hA2 r
  obtain ⟨hwi_notA, hwi_seg, hwi_next, hwi_ne_ui, _, _⟩ :=
    segEnd_props hℓ A_idx hne hA2 hA_no_consec hA_gap2 hi
  change w_i ∉ A_idx at hwi_notA; change segStart A_idx hne w_i = i at hwi_seg
  change nextIdx w_i = i' at hwi_next; change w_i ≠ nextIdx i at hwi_ne_ui
  obtain ⟨hwr_notA, hwr_seg, hwr_next, _, hpwr_notA, _⟩ :=
    segEnd_props hℓ A_idx hne hA2 hA_no_consec hA_gap2 hr
  change w_r ∉ A_idx at hwr_notA; change segStart A_idx hne w_r = r at hwr_seg
  change nextIdx w_r = r' at hwr_next; change prevIdx w_r ∉ A_idx at hpwr_notA
  have hny_w : nextIdx (nextIdx y_r) = w_r := by rw [hny_eq, nextIdx_prevIdx hℓ w_r]
  have ⟨hd_yr_y, hd_y_gap, hd_y_i, hd_i_ui, hd_ui_x, hd_x_wi, hd_wi_end⟩ :
      cycDist i' y_r < cycDist i' y ∧
      cycDist i' y ≤ cycDist i' y_r + 2 ∧
      cycDist i' y ≤ cycDist i' i ∧
      cycDist i' i + 1 = cycDist i' (nextIdx i) ∧
      cycDist i' (nextIdx i) ≤ cycDist i' x ∧
      cycDist i' x ≤ cycDist i' w_i ∧
      cycDist i' w_i = ℓ - 1 := by
    have hd_i'w : cycDist i' w_i = ℓ - 1 := by
      have h1 : cycDist w_i i' = 1 := by
        have := cycDist_nextIdx_right hℓ w_i w_i (nextIdx_ne_self hℓ w_i); rw [cycDist_self, hwi_next] at this; exact this
      have h2 := cycDist_add_symm i' w_i (fun h => hwi_notA (h.symm ▸ hi'_mem))
      omega
    have hmin_i : cycDist i i' ≤ cycDist i r := nextA_min A_idx hA2 hr hir.symm
    have hadd_i := cycDist_add_of_le i i' r hmin_i
    have hsym_ii' := cycDist_add_symm i i' hi'_ne.symm
    have hlt_ir := cycDist_lt (by omega : 0 < ℓ) i r
    have hle_ri : cycDist i' r ≤ cycDist i' i := by omega
    have h_yr_bet := (segStart_iff_between A_idx hne hA2 hr).mp ⟨hyr_notA, hyr_seg⟩
    change 0 < cycDist r y_r ∧ cycDist r y_r < cycDist r r' at h_yr_bet
    have h_r_na_le : cycDist r r' ≤ cycDist r i := nextA_min A_idx hA2 hi hir
    have hadd_r_i := cycDist_add_of_le i' r i hle_ri
    have hlt_l := cycDist_lt (by omega : 0 < ℓ) i' i
    have hle_r_r' : cycDist i' r ≤ cycDist i' r' := by
      by_contra hgt
      have h2 := cycDist_add_of_le i' r' r (by omega)
      have hsym_rr' := cycDist_add_symm r r' hr'_ne.symm
      omega
    have hadd_r_r' := cycDist_add_of_le i' r r' hle_r_r'
    have hle_r_yr : cycDist i' r ≤ cycDist i' y_r := by
      by_contra hgt
      have h2 := cycDist_add_of_le i' y_r r (by omega)
      have hsym_ry := cycDist_add_symm r y_r (fun h => hyr_notA (h.symm ▸ hr))
      omega
    have hadd_r_yr := cycDist_add_of_le i' r y_r hle_r_yr
    have hny_ne_i' : nextIdx y_r ≠ i' := fun h => hpwr_notA (hny_eq ▸ h ▸ hi'_mem)
    have hwr_ne_i' : w_r ≠ i' := fun h => hwr_notA (h ▸ hi'_mem)
    have h1 := cycDist_nextIdx_right hℓ i' y_r hny_ne_i'
    have h2 := cycDist_nextIdx_right hℓ i' (nextIdx y_r) (by rw [hny_w]; exact hwr_ne_i')
    have h3 := cycDist_nextIdx_right hℓ i' w_r (by rw [hwr_next]; exact fun h => hir (nextA_injective A_idx hA2 hi hr h.symm))
    rw [hwr_next] at h3
    have h4 := cycDist_nextIdx_right hℓ i' i (fun h => hA_no_consec i hi (h ▸ hi'_mem))
    have hx_bet := (segStart_iff_between A_idx hne hA2 hi).mp ⟨hx_notA, hx_seg⟩
    change 0 < cycDist i x ∧ cycDist i x < cycDist i i' at hx_bet
    have hlt_x := cycDist_lt (by omega : 0 < ℓ) i' x
    have hle_i_x : cycDist i' i ≤ cycDist i' x := by
      by_contra hgt
      have h9 := cycDist_add_of_le i' x i (by omega)
      have hsym_ix' := cycDist_add_symm i x (fun h => hx_notA (h.symm ▸ hi))
      omega
    have hadd_i_x := cycDist_add_of_le i' i x hle_i_x
    rcases hy_mem with rfl | rfl
    · exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, hd_i'w⟩
    · rw [hny_w] at h2 ⊢; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, hd_i'w⟩
  obtain ⟨Q, hQnd, hQch, hQout, hQlink⟩ := hreach
  have hQdisjK : ∀ z ∈ Q, z ∉ K := reachOut_disj_K hK_closed hA_def hx_notA hQch hQout
    (fun q0 qs h => by subst h; exact hQlink.1)
  obtain ⟨P, hneP, hPlen, hPnd, hPch, hPK, hPhd, hPlt⟩ := hall2 i hi i' hi'_mem hi'_ne.symm
  by_cases hx_wi : x = w_i
  · have hd_x_end : cycDist i' x = ℓ - 1 := by rw [hx_wi, hd_wi_end]
    let a1 := arcFwd C i' y_r
    let a2 := arcFwd C (nextIdx i) x
    let a3 := arcFwd C y i
    have hne1 : a1 ≠ [] := by intro h; have := congrArg List.length h; simp [a1, arcFwd_length] at this
    have hne2 : a2 ≠ [] := by intro h; have := congrArg List.length h; simp [a2, arcFwd_length] at this
    have hne3 : a3 ≠ [] := by intro h; have := congrArg List.length h; simp [a3, arcFwd_length] at this
    have ht2 := cycDist_add_of_le i' (nextIdx i) x hd_ui_x
    have ht3 := cycDist_add_of_le i' y i hd_y_i
    let L : List W := P ++ a1 ++ a2 ++ Q ++ a3
    have hlenL : L.length = P.length + Q.length + (cycDist i' y_r + 1) + (cycDist (nextIdx i) x + 1) + (cycDist y i + 1) := by
      simp only [L, a1, a2, a3, List.length_append, arcFwd_length]; omega
    have hneL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL
    have hndL : L.Nodup := by
      have heq : L = ([P, a1, a2, Q, a3]).flatten := by simp [L, List.append_assoc]
      rw [heq]
      apply nodup_concat_of_pairwise_disj
      · intro B hB; simp at hB
        rcases hB with rfl | rfl | rfl | rfl | rfl
        · exact hPnd
        · exact arcFwd_nodup C _ _
        · exact arcFwd_nodup C _ _
        · exact hQnd
        · exact arcFwd_nodup C _ _
      · have hd0 : cycDist i' i' = 0 := cycDist_self _
        have hi1 := arcFwd_in_interval C (base := i') (p := i') (q := y_r) (by rw [hd0]; exact Nat.zero_le _)
        have hi2 := arcFwd_in_interval C (base := i') (p := nextIdx i) (q := x) hd_ui_x
        have hi3 := arcFwd_in_interval C (base := i') (p := y) (q := i) hd_y_i
        have hPQ : List.Disjoint P Q := fun z hzP hzQ => hQdisjK z hzQ (hPK z hzP)
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, List.Pairwise.nil, and_true]
        exact ⟨⟨list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcFwd_verts C _ _ hz),
                list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcFwd_verts C _ _ hz),
                hPQ,
                list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcFwd_verts C _ _ hz)⟩,
               ⟨disj_of_cycDist_intervals C hi1 hi2 (by omega),
                (list_disjoint_of_out C hQout (fun z hz => mem_arcFwd_verts C _ _ hz)).symm,
                disj_of_cycDist_intervals C hi1 hi3 (by omega)⟩,
               ⟨(list_disjoint_of_out C hQout (fun z hz => mem_arcFwd_verts C _ _ hz)).symm,
                disj_of_cycDist_intervals C hi2 hi3 (by omega)⟩,
               list_disjoint_of_out C hQout (fun z hz => mem_arcFwd_verts C _ _ hz),
               fun _ h => False.elim h⟩
    have hc1 : (P ++ a1).IsChain H.Adj :=
      isChain_append_of_adj hPch (arcFwd_isChain C _ _) hneP hne1
        (by simp only [a1, arcFwd_head]; exact hPlt)
    have hc2 : (P ++ a1 ++ a2).IsChain H.Adj :=
      isChain_append_of_adj hc1 (arcFwd_isChain C _ _)
        (List.append_ne_nil_of_right_ne_nil _ hne1) hne2
        (by rw [List.getLast_append_of_ne_nil _ hne1]; simp only [a1, a2, arcFwd_getLast, arcFwd_head]; exact hui_yr.symm)
    have hcL : L.IsChain H.Adj := by
      cases Q with
      | nil =>
        simp only [L, List.append_nil]
        exact isChain_append_of_adj hc2 (arcFwd_isChain C _ _)
          (List.append_ne_nil_of_right_ne_nil _ hne2) hne3
          (by rw [List.getLast_append_of_ne_nil _ hne2]; simp only [a2, a3, arcFwd_getLast, arcFwd_head]; exact hQlink)
      | cons q0 qs =>
        have hneQ : q0 :: qs ≠ [] := List.cons_ne_nil _ _
        have hc2q : (P ++ a1 ++ a2 ++ (q0 :: qs)).IsChain H.Adj :=
          isChain_append_of_adj hc2 hQch (List.append_ne_nil_of_right_ne_nil _ hne2) hneQ
            (by rw [List.getLast_append_of_ne_nil _ hne2]; simp only [a2, arcFwd_getLast, List.head_cons]; exact hQlink.1)
        exact isChain_append_of_adj hc2q (arcFwd_isChain C _ _)
          (List.append_ne_nil_of_right_ne_nil _ hneQ) hne3
          (by rw [List.getLast_append_of_ne_nil _ hneQ]; simp only [a3, arcFwd_head]; exact hQlink.2)
    have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
      have hlast : L.getLast hneL = C.f i := by
        dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hne3]; exact arcFwd_getLast C _ _
      have hhead : L.head hneL = P.head hneP :=
        head_of_eq_append hneL hneP (R := a1 ++ (a2 ++ (Q ++ a3))) (by simp only [L, List.append_assoc])
      rw [hlast, hhead]; exact hPhd
    exact (hmax L.length (by omega)).false (CycleVec.ofList L (by omega) hndL hcL hwrapL)
  · have hnx_ne_i' : nextIdx x ≠ i' := fun h => hx_wi (nextIdx_injective hℓ (h.trans hwi_next.symm))
    have hd_nx := cycDist_nextIdx_right hℓ i' x hnx_ne_i'
    have hle_nx_wi : cycDist i' (nextIdx x) ≤ cycDist i' w_i := by
      have hlt : cycDist i' x < cycDist i' w_i :=
        lt_of_le_of_ne hd_x_wi (fun h => hx_wi (cycDist_eq_of_eq_mod h))
      omega
    let a1 := arcFwd C i' y_r
    let a2 := arcRev C w_i (nextIdx x)
    let a3 := arcFwd C (nextIdx i) x
    let a4 := arcFwd C y i
    have hne1 : a1 ≠ [] := by intro h; have := congrArg List.length h; simp [a1, arcFwd_length] at this
    have hne2 : a2 ≠ [] := by intro h; have := congrArg List.length h; simp [a2, arcRev_length] at this
    have hne3 : a3 ≠ [] := by intro h; have := congrArg List.length h; simp [a3, arcFwd_length] at this
    have hne4 : a4 ≠ [] := by intro h; have := congrArg List.length h; simp [a4, arcFwd_length] at this
    have ht2 := cycDist_add_of_le i' (nextIdx x) w_i hle_nx_wi
    have ht3 := cycDist_add_of_le i' (nextIdx i) x hd_ui_x
    have ht4 := cycDist_add_of_le i' y i hd_y_i
    let L : List W := P ++ a1 ++ a2 ++ a3 ++ Q ++ a4
    have hlenL : L.length = P.length + Q.length + (cycDist i' y_r + 1) + (cycDist (nextIdx x) w_i + 1) + (cycDist (nextIdx i) x + 1) + (cycDist y i + 1) := by
      simp only [L, a1, a2, a3, a4, List.length_append, arcFwd_length, arcRev_length]; omega
    have hneL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL
    have hndL : L.Nodup := by
      have heq : L = ([P, a1, a2, a3, Q, a4]).flatten := by simp [L, List.append_assoc]
      rw [heq]
      apply nodup_concat_of_pairwise_disj
      · intro B hB; simp at hB
        rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hPnd
        · exact arcFwd_nodup C _ _
        · exact arcRev_nodup C _ _
        · exact arcFwd_nodup C _ _
        · exact hQnd
        · exact arcFwd_nodup C _ _
      · have hd0 : cycDist i' i' = 0 := cycDist_self _
        have hi1 := arcFwd_in_interval C (base := i') (p := i') (q := y_r) (by rw [hd0]; exact Nat.zero_le _)
        have hi2 := arcRev_in_interval C (base := i') (p := nextIdx x) (q := w_i) hle_nx_wi
        have hi3 := arcFwd_in_interval C (base := i') (p := nextIdx i) (q := x) hd_ui_x
        have hi4 := arcFwd_in_interval C (base := i') (p := y) (q := i) hd_y_i
        have hPQ : List.Disjoint P Q := fun z hzP hzQ => hQdisjK z hzQ (hPK z hzP)
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, List.Pairwise.nil, and_true]
        exact ⟨⟨list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcFwd_verts C _ _ hz),
                list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcRev_verts C _ _ hz),
                list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcFwd_verts C _ _ hz),
                hPQ,
                list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcFwd_verts C _ _ hz)⟩,
               ⟨disj_of_cycDist_intervals C hi1 hi2 (by omega),
                disj_of_cycDist_intervals C hi1 hi3 (by omega),
                (list_disjoint_of_out C hQout (fun z hz => mem_arcFwd_verts C _ _ hz)).symm,
                disj_of_cycDist_intervals C hi1 hi4 (by omega)⟩,
               ⟨disj_of_cycDist_intervals C hi2 hi3 (by omega),
                (list_disjoint_of_out C hQout (fun z hz => mem_arcRev_verts C _ _ hz)).symm,
                disj_of_cycDist_intervals C hi2 hi4 (by omega)⟩,
               ⟨(list_disjoint_of_out C hQout (fun z hz => mem_arcFwd_verts C _ _ hz)).symm,
                disj_of_cycDist_intervals C hi3 hi4 (by omega)⟩,
               list_disjoint_of_out C hQout (fun z hz => mem_arcFwd_verts C _ _ hz),
               fun _ h => False.elim h⟩
    have hc1 : (P ++ a1).IsChain H.Adj :=
      isChain_append_of_adj hPch (arcFwd_isChain C _ _) hneP hne1
        (by simp only [a1, arcFwd_head]; exact hPlt)
    have hc2 : (P ++ a1 ++ a2).IsChain H.Adj :=
      isChain_append_of_adj hc1 (arcRev_isChain C _ _)
        (List.append_ne_nil_of_right_ne_nil _ hne1) hne2
        (by rw [List.getLast_append_of_ne_nil _ hne1]; simp only [a1, a2, arcFwd_getLast, arcRev_head]; exact hwi_yr.symm)
    have hc3 : (P ++ a1 ++ a2 ++ a3).IsChain H.Adj :=
      isChain_append_of_adj hc2 (arcFwd_isChain C _ _)
        (List.append_ne_nil_of_right_ne_nil _ hne2) hne3
        (by rw [List.getLast_append_of_ne_nil _ hne2]; simp only [a2, a3, arcRev_getLast, arcFwd_head]; exact (hui_nx hx_wi).symm)
    have hcL : L.IsChain H.Adj := by
      cases Q with
      | nil =>
        simp only [L, List.append_nil]
        exact isChain_append_of_adj hc3 (arcFwd_isChain C _ _)
          (List.append_ne_nil_of_right_ne_nil _ hne3) hne4
          (by rw [List.getLast_append_of_ne_nil _ hne3]; simp only [a3, a4, arcFwd_getLast, arcFwd_head]; exact hQlink)
      | cons q0 qs =>
        have hneQ : q0 :: qs ≠ [] := List.cons_ne_nil _ _
        have hc3q : (P ++ a1 ++ a2 ++ a3 ++ (q0 :: qs)).IsChain H.Adj :=
          isChain_append_of_adj hc3 hQch (List.append_ne_nil_of_right_ne_nil _ hne3) hneQ
            (by rw [List.getLast_append_of_ne_nil _ hne3]; simp only [a3, arcFwd_getLast, List.head_cons]; exact hQlink.1)
        exact isChain_append_of_adj hc3q (arcFwd_isChain C _ _)
          (List.append_ne_nil_of_right_ne_nil _ hneQ) hne4
          (by rw [List.getLast_append_of_ne_nil _ hneQ]; simp only [a4, arcFwd_head]; exact hQlink.2)
    have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
      have hlast : L.getLast hneL = C.f i := by
        dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hne4]; exact arcFwd_getLast C _ _
      have hhead : L.head hneL = P.head hneP :=
        head_of_eq_append hneL hneP (R := a1 ++ (a2 ++ (a3 ++ (Q ++ a4)))) (by simp only [L, List.append_assoc])
      rw [hlast, hhead]; exact hPhd
    exact (hmax L.length (by omega)).false (CycleVec.ofList L (by omega) hndL hcL hwrapL)

omit [Fintype W] in
/-- **Step E, Subcase II.b** (L887–896) -/
lemma bmsv5_stepE_no_reachOut_r {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ)
    (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    {K : Finset W} (hK_out : ∀ z ∈ K, z ∉ C.verts)
    (hK_closed : ∀ x ∈ K, ∀ y, H.Adj x y → y ∉ C.verts → y ∈ K)
    {A_idx : Finset (Fin ℓ)} (hne : A_idx.Nonempty) (hA2 : 2 ≤ A_idx.card)
    (hA_def : ∀ i : Fin ℓ, i ∈ A_idx ↔ ∃ h ∈ K, H.Adj h (C.f i))
    (hA_no_consec : ∀ a ∈ A_idx, nextIdx a ∉ A_idx)
    (hA_gap2 : ∀ a ∈ A_idx, nextIdx (nextIdx a) ∉ A_idx)
    (hall2 : ∀ a ∈ A_idx, ∀ b ∈ A_idx, a ≠ b → HasKPath H C K 2 a b)
    {r s y_r x y : Fin ℓ}
    (hr : r ∈ A_idx) (hs : s ∈ A_idx) (hrs : r ≠ s)
    (hyr_notA : y_r ∉ A_idx) (hyr_seg : segStart A_idx hne y_r = r)
    (hny_eq : nextIdx y_r = prevIdx (prevIdx (nextA A_idx hA2 r)))
    (hx_sv : IsSegVertex H C A_idx hne r x)
    (hx_lt_yr : cycDist r x < cycDist r y_r)
    (hus_yr : H.Adj (C.f (nextIdx s)) (C.f y_r))
    (hy_mem : y = nextIdx y_r ∨ y = nextIdx (nextIdx y_r)) :
    ¬ ReachOut H C x y := by
  intro hreach
  have hℓ := C.hm
  let r' := nextA A_idx hA2 r
  let w_r := prevIdx r'
  obtain ⟨hwr_notA, _, hwr_next, hwr_ne_ur, hpwr_notA, _⟩ :=
    segEnd_props hℓ A_idx hne hA2 hA_no_consec hA_gap2 hr
  change w_r ∉ A_idx at hwr_notA; change nextIdx w_r = r' at hwr_next
  change w_r ≠ nextIdx r at hwr_ne_ur; change prevIdx w_r ∉ A_idx at hpwr_notA
  have hny_w : nextIdx (nextIdx y_r) = w_r := by rw [hny_eq, nextIdx_prevIdx hℓ w_r]
  have hus := isSegVertex_nextIdx C A_idx hne hs (hA_no_consec s hs)
  obtain ⟨hd_nx, _, hd_us, _, _, _, hd_ur_r⟩ := bmsv5_seg_coords C hne hr hs hrs hx_sv hus
  have ⟨hd_nx_yr, hd_yr_y, hd_y_gap, hd_y_s, hd_us_r⟩ :
      cycDist (nextIdx r) (nextIdx x) ≤ cycDist (nextIdx r) y_r ∧
      cycDist (nextIdx r) y_r < cycDist (nextIdx r) y ∧
      cycDist (nextIdx r) y ≤ cycDist (nextIdx r) y_r + 2 ∧
      cycDist (nextIdx r) y ≤ cycDist (nextIdx r) s ∧
      cycDist (nextIdx r) (nextIdx s) ≤ cycDist (nextIdx r) r := by
    have h_yr_bet := (segStart_iff_between A_idx hne hA2 hr).mp ⟨hyr_notA, hyr_seg⟩
    change 0 < cycDist r y_r ∧ cycDist r y_r < cycDist r r' at h_yr_bet
    have h_x_bet := (segStart_iff_between A_idx hne hA2 hr).mp ⟨hx_sv.1, hx_sv.2.1⟩
    have h1 : cycDist r (nextIdx r) = 1 := by
      have := cycDist_nextIdx_right hℓ r r (nextIdx_ne_self hℓ r); rwa [cycDist_self] at this
    have h2 := cycDist_add_of_le r (nextIdx r) x (by omega)
    have h3 := cycDist_add_of_le r (nextIdx r) y_r (by omega)
    have h4 : cycDist r r' ≤ cycDist r s := nextA_min A_idx hA2 hs hrs.symm
    have hs_pos : 0 < cycDist r s := by by_contra h0; exact hrs ((cycDist_eq_zero_iff r s).mp (by omega))
    have h5 := cycDist_add_of_le r (nextIdx r) s (by omega)
    have h6 := cycDist_add_of_le r (nextIdx r) r' (by omega)
    have hny_ne_ur : nextIdx y_r ≠ nextIdx r := fun h => hyr_notA ((nextIdx_injective hℓ h) ▸ hr)
    have h7 := cycDist_nextIdx_right hℓ (nextIdx r) y_r hny_ne_ur
    have h8 := cycDist_nextIdx_right hℓ (nextIdx r) (nextIdx y_r) (by rw [hny_w]; exact hwr_ne_ur)
    have h9 := cycDist_nextIdx_right hℓ (nextIdx r) w_r (by rw [hwr_next]; exact fun h => hA_no_consec r hr (h ▸ nextA_mem A_idx hA2 r))
    rw [hwr_next] at h9
    have hlt_s := cycDist_lt (by omega : 0 < ℓ) (nextIdx r) s
    rcases hy_mem with rfl | rfl
    · exact ⟨by omega, by omega, by omega, by omega, by omega⟩
    · rw [hny_w] at h8 ⊢; exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨Q, hQnd, hQch, hQout, hQlink⟩ := ReachOut.symm hreach
  have hy_notA : y ∉ A_idx := by
    rcases hy_mem with rfl | rfl; exact hny_eq ▸ hpwr_notA; exact hny_w ▸ hwr_notA
  have hQdisjK : ∀ z ∈ Q, z ∉ K := reachOut_disj_K hK_closed hA_def hy_notA hQch hQout
    (fun q0 qs h => by subst h; exact hQlink.1)
  obtain ⟨P, hneP, hPlen, hPnd, hPch, hPK, hPhd, hPlt⟩ := hall2 r hr s hs hrs
  let a1 := arcRev C s y
  let a2 := arcRev C x (nextIdx r)
  let a3 := arcFwd C (nextIdx x) y_r
  let a4 := arcFwd C (nextIdx s) r
  have hne1 : a1 ≠ [] := by intro h; have := congrArg List.length h; simp [a1, arcRev_length] at this
  have hne2 : a2 ≠ [] := by intro h; have := congrArg List.length h; simp [a2, arcRev_length] at this
  have hne3 : a3 ≠ [] := by intro h; have := congrArg List.length h; simp [a3, arcFwd_length] at this
  have hne4 : a4 ≠ [] := by intro h; have := congrArg List.length h; simp [a4, arcFwd_length] at this
  have ht1 := cycDist_add_of_le (nextIdx r) y s hd_y_s
  have ht3 := cycDist_add_of_le (nextIdx r) (nextIdx x) y_r hd_nx_yr
  have ht4 := cycDist_add_of_le (nextIdx r) (nextIdx s) r hd_us_r
  let L : List W := P ++ a1 ++ Q ++ a2 ++ a3 ++ a4
  have hlenL : L.length = P.length + Q.length + (cycDist y s + 1) + (cycDist (nextIdx r) x + 1) + (cycDist (nextIdx x) y_r + 1) + (cycDist (nextIdx s) r + 1) := by
    simp only [L, a1, a2, a3, a4, List.length_append, arcFwd_length, arcRev_length]; omega
  have hneL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL
  have hndL : L.Nodup := by
    have heq : L = ([P, a1, Q, a2, a3, a4]).flatten := by simp [L, List.append_assoc]
    rw [heq]
    apply nodup_concat_of_pairwise_disj
    · intro B hB; simp at hB
      rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hPnd
      · exact arcRev_nodup C _ _
      · exact hQnd
      · exact arcRev_nodup C _ _
      · exact arcFwd_nodup C _ _
      · exact arcFwd_nodup C _ _
    · have hd0 : cycDist (nextIdx r) (nextIdx r) = 0 := cycDist_self _
      have hi1 := arcRev_in_interval C (base := nextIdx r) (p := y) (q := s) hd_y_s
      have hi2 := arcRev_in_interval C (base := nextIdx r) (p := nextIdx r) (q := x) (by rw [hd0]; exact Nat.zero_le _)
      have hi3 := arcFwd_in_interval C (base := nextIdx r) (p := nextIdx x) (q := y_r) hd_nx_yr
      have hi4 := arcFwd_in_interval C (base := nextIdx r) (p := nextIdx s) (q := r) hd_us_r
      have hPQ : List.Disjoint P Q := fun z hzP hzQ => hQdisjK z hzQ (hPK z hzP)
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true]
      exact ⟨⟨list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcRev_verts C _ _ hz),
              hPQ,
              list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcRev_verts C _ _ hz),
              list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcFwd_verts C _ _ hz),
              list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcFwd_verts C _ _ hz)⟩,
             ⟨(list_disjoint_of_out C hQout (fun z hz => mem_arcRev_verts C _ _ hz)).symm,
              disj_of_cycDist_intervals C hi1 hi2 (by omega),
              disj_of_cycDist_intervals C hi1 hi3 (by omega),
              disj_of_cycDist_intervals C hi1 hi4 (by omega)⟩,
             ⟨list_disjoint_of_out C hQout (fun z hz => mem_arcRev_verts C _ _ hz),
              list_disjoint_of_out C hQout (fun z hz => mem_arcFwd_verts C _ _ hz),
              list_disjoint_of_out C hQout (fun z hz => mem_arcFwd_verts C _ _ hz)⟩,
             ⟨disj_of_cycDist_intervals C hi2 hi3 (by omega),
              disj_of_cycDist_intervals C hi2 hi4 (by omega)⟩,
             disj_of_cycDist_intervals C hi3 hi4 (by omega),
             fun _ h => False.elim h⟩
  have hc1 : (P ++ a1).IsChain H.Adj :=
    isChain_append_of_adj hPch (arcRev_isChain C _ _) hneP hne1
      (by simp only [a1, arcRev_head]; exact hPlt)
  have hc2 : (P ++ a1 ++ Q ++ a2).IsChain H.Adj := by
    cases Q with
    | nil =>
      simp only [List.append_nil]
      exact isChain_append_of_adj hc1 (arcRev_isChain C _ _)
        (List.append_ne_nil_of_right_ne_nil _ hne1) hne2
        (by rw [List.getLast_append_of_ne_nil _ hne1]; simp only [a1, a2, arcRev_getLast, arcRev_head]; exact hQlink)
    | cons q0 qs =>
      have hneQ : q0 :: qs ≠ [] := List.cons_ne_nil _ _
      have hc1q : (P ++ a1 ++ (q0 :: qs)).IsChain H.Adj :=
        isChain_append_of_adj hc1 hQch (List.append_ne_nil_of_right_ne_nil _ hne1) hneQ
          (by rw [List.getLast_append_of_ne_nil _ hne1]; simp only [a1, arcRev_getLast, List.head_cons]; exact hQlink.1)
      exact isChain_append_of_adj hc1q (arcRev_isChain C _ _)
        (List.append_ne_nil_of_right_ne_nil _ hneQ) hne2
        (by rw [List.getLast_append_of_ne_nil _ hneQ]; simp only [a2, arcRev_head]; exact hQlink.2)
  have hc3 : (P ++ a1 ++ Q ++ a2 ++ a3).IsChain H.Adj :=
    isChain_append_of_adj hc2 (arcFwd_isChain C _ _)
      (List.append_ne_nil_of_right_ne_nil _ hne2) hne3
      (by rw [List.getLast_append_of_ne_nil _ hne2]; simp only [a2, a3, arcRev_getLast, arcFwd_head]; exact hx_sv.2.2)
  have hcL : L.IsChain H.Adj :=
    isChain_append_of_adj hc3 (arcFwd_isChain C _ _)
      (List.append_ne_nil_of_right_ne_nil _ hne3) hne4
      (by rw [List.getLast_append_of_ne_nil _ hne3]; simp only [a3, a4, arcFwd_getLast, arcFwd_head]; exact hus_yr.symm)
  have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
    have hlast : L.getLast hneL = C.f r := by
      dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hne4]; exact arcFwd_getLast C _ _
    have hhead : L.head hneL = P.head hneP :=
      head_of_eq_append hneL hneP (R := a1 ++ (Q ++ (a2 ++ (a3 ++ a4)))) (by simp only [L, List.append_assoc])
    rw [hlast, hhead]; exact hPhd
  exact (hmax L.length (by omega)).false (CycleVec.ofList L (by omega) hndL hcL hwrapL)

end BMSV5Case2Core

end WOWII190
