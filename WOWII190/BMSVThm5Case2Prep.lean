import WOWII190.BMSVThm5Case1

namespace WOWII190

open SimpleGraph Finset Classical

variable {W : Type*} [Fintype W] [DecidableEq W]

section BMSV5Case2Prep

/-! ### Part A: `nextA` and `segEnd` (`v_{i+1}` and `w_i`) API -/

omit [Fintype W] [DecidableEq W] in
noncomputable def nextA {ℓ : ℕ} (A_idx : Finset (Fin ℓ)) (hA2 : 2 ≤ A_idx.card) (a : Fin ℓ) : Fin ℓ :=
  have hne : (A_idx.erase a).Nonempty := by
    have hc : 1 ≤ (A_idx.erase a).card := by
      by_cases ha : a ∈ A_idx
      · rw [Finset.card_erase_of_mem ha]; omega
      · rw [Finset.erase_eq_of_notMem ha]; omega
    exact Finset.card_pos.mp hc
  Classical.choose (Finset.exists_min_image (A_idx.erase a) (fun b => cycDist a b) hne)

omit [Fintype W] [DecidableEq W] in
lemma nextA_spec {ℓ : ℕ} (A_idx : Finset (Fin ℓ)) (hA2 : 2 ≤ A_idx.card) (a : Fin ℓ) :
    nextA A_idx hA2 a ∈ A_idx.erase a ∧
    ∀ b ∈ A_idx.erase a, cycDist a (nextA A_idx hA2 a) ≤ cycDist a b := by
  have hne : (A_idx.erase a).Nonempty := by
    have hc : 1 ≤ (A_idx.erase a).card := by
      by_cases ha : a ∈ A_idx
      · rw [Finset.card_erase_of_mem ha]; omega
      · rw [Finset.erase_eq_of_notMem ha]; omega
    exact Finset.card_pos.mp hc
  exact Classical.choose_spec (Finset.exists_min_image (A_idx.erase a) (fun b => cycDist a b) hne)

omit [Fintype W] [DecidableEq W] in
lemma nextA_mem {ℓ : ℕ} (A_idx : Finset (Fin ℓ)) (hA2 : 2 ≤ A_idx.card) (a : Fin ℓ) :
    nextA A_idx hA2 a ∈ A_idx :=
  Finset.mem_of_mem_erase (nextA_spec A_idx hA2 a).1

omit [Fintype W] [DecidableEq W] in
lemma nextA_ne {ℓ : ℕ} (A_idx : Finset (Fin ℓ)) (hA2 : 2 ≤ A_idx.card) (a : Fin ℓ) :
    nextA A_idx hA2 a ≠ a :=
  (Finset.mem_erase.mp (nextA_spec A_idx hA2 a).1).1

omit [Fintype W] [DecidableEq W] in
lemma nextA_min {ℓ : ℕ} (A_idx : Finset (Fin ℓ)) (hA2 : 2 ≤ A_idx.card) {a b : Fin ℓ}
    (hb : b ∈ A_idx) (hba : b ≠ a) :
    cycDist a (nextA A_idx hA2 a) ≤ cycDist a b :=
  (nextA_spec A_idx hA2 a).2 b (Finset.mem_erase.mpr ⟨hba, hb⟩)

omit [Fintype W] [DecidableEq W] in
lemma segStart_iff_between {ℓ : ℕ} (A_idx : Finset (Fin ℓ)) (hne : A_idx.Nonempty)
    (hA2 : 2 ≤ A_idx.card) {a x : Fin ℓ} (ha : a ∈ A_idx) :
    (x ∉ A_idx ∧ segStart A_idx hne x = a) ↔
      (0 < cycDist a x ∧ cycDist a x < cycDist a (nextA A_idx hA2 a)) := by
  have hna_mem := nextA_mem A_idx hA2 a
  have hna_ne := nextA_ne A_idx hA2 a
  constructor
  · rintro ⟨hxA, hseg⟩
    have hxa : x ≠ a := fun h => hxA (h ▸ ha)
    have hpos : 0 < cycDist a x := by
      by_contra h0; exact hxa ((cycDist_eq_zero_iff a x).mp (by omega)).symm
    refine ⟨hpos, ?_⟩
    by_contra hge
    have hadd := cycDist_add_of_le a (nextA A_idx hA2 a) x (by omega)
    have hpos_na : 0 < cycDist a (nextA A_idx hA2 a) := by
      by_contra h0; exact hna_ne ((cycDist_eq_zero_iff a _).mp (by omega)).symm
    have hmin := segStart_min A_idx hne x (nextA A_idx hA2 a) hna_mem
    rw [hseg] at hmin; omega
  · rintro ⟨hpos, hlt⟩
    have hxA : x ∉ A_idx := by
      intro hxmem
      have hxa : x ≠ a := fun h => by subst h; rw [cycDist_self] at hpos; omega
      have := nextA_min A_idx hA2 hxmem hxa; omega
    refine ⟨hxA, ?_⟩
    set t := segStart A_idx hne x
    have ht : t ∈ A_idx := segStart_mem A_idx hne x
    by_contra hta
    have hmin_at : cycDist a (nextA A_idx hA2 a) ≤ cycDist a t := nextA_min A_idx hA2 ht hta
    have hadd := cycDist_add_of_le a x t (by omega)
    have hxt : x ≠ t := fun h => hxA (h ▸ ht)
    have hsym := cycDist_add_symm x t hxt
    have hmin_t : cycDist t x ≤ cycDist a x := segStart_min A_idx hne x a ha
    have hpos_l : 0 < ℓ := by have := a.2; omega
    have hlt_t := cycDist_lt hpos_l a t
    omega

omit [Fintype W] [DecidableEq W] in
lemma nextA_injective {ℓ : ℕ} (A_idx : Finset (Fin ℓ)) (hA2 : 2 ≤ A_idx.card)
    {a b : Fin ℓ} (ha : a ∈ A_idx) (hb : b ∈ A_idx)
    (heq : nextA A_idx hA2 a = nextA A_idx hA2 b) : a = b := by
  by_contra hab
  set c := nextA A_idx hA2 a
  have hc_b : c = nextA A_idx hA2 b := heq
  have hca : c ≠ a := nextA_ne A_idx hA2 a
  have hcb : c ≠ b := hc_b ▸ nextA_ne A_idx hA2 b
  have h1 : cycDist a c ≤ cycDist a b := nextA_min A_idx hA2 hb (Ne.symm hab)
  have h2 : cycDist b c ≤ cycDist b a := hc_b ▸ nextA_min A_idx hA2 ha hab
  have hsym := cycDist_add_symm a b hab
  have hadd1 := cycDist_add_of_le a c b h1
  have hadd2 := cycDist_add_of_le b c a h2
  have hsym_ca := cycDist_add_symm a c hca.symm
  have hsym_cb := cycDist_add_symm b c hcb.symm
  have hpos_l : 0 < ℓ := by have := a.2; omega
  have hlt1 := cycDist_lt hpos_l a c
  have hlt2 := cycDist_lt hpos_l b c
  omega

omit [Fintype W] [DecidableEq W] in
lemma segEnd_props {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (A_idx : Finset (Fin ℓ)) (hne : A_idx.Nonempty)
    (hA2 : 2 ≤ A_idx.card)
    (hA_no_consec : ∀ i ∈ A_idx, nextIdx i ∉ A_idx)
    (hA_gap2 : ∀ i ∈ A_idx, nextIdx (nextIdx i) ∉ A_idx)
    {a : Fin ℓ} (ha : a ∈ A_idx) :
    let w := prevIdx (nextA A_idx hA2 a)
    w ∉ A_idx ∧ segStart A_idx hne w = a ∧ nextIdx w = nextA A_idx hA2 a ∧
    w ≠ nextIdx a ∧ prevIdx w ∉ A_idx ∧ segStart A_idx hne (prevIdx w) = a := by
  let c := nextA A_idx hA2 a
  let w := prevIdx c
  have hcA : c ∈ A_idx := nextA_mem A_idx hA2 a
  have hca : c ≠ a := nextA_ne A_idx hA2 a
  have hnw : nextIdx w = c := nextIdx_prevIdx hℓ c
  have hd_c : cycDist a c = cycDist a w + 1 := by
    have := cycDist_nextIdx_right hℓ a w (by rw [hnw]; exact hca)
    rwa [hnw] at this
  have hd_na : cycDist a (nextIdx a) = 1 := by
    have := cycDist_nextIdx_right hℓ a a (nextIdx_ne_self hℓ a); rwa [cycDist_self] at this
  have hna_ne_c : nextIdx a ≠ c := fun h => hA_no_consec a ha (h.symm ▸ hcA)
  have hnna_ne_c : nextIdx (nextIdx a) ≠ c := fun h => hA_gap2 a ha (h.symm ▸ hcA)
  have h1 : 1 < cycDist a c := by
    have hpos : 0 < cycDist a c := by by_contra h0; exact hca ((cycDist_eq_zero_iff a c).mp (by omega)).symm
    have hne1 : cycDist a c ≠ 1 := fun h => hna_ne_c (cycDist_eq_of_eq_mod (by omega : cycDist a (nextIdx a) = cycDist a c))
    omega
  have h2 : 2 < cycDist a c := by
    have hnn_ne_a : nextIdx (nextIdx a) ≠ a := fun h => by
      have hsub := cycDist_add_symm a (nextIdx a) (nextIdx_ne_self hℓ a).symm
      have hback : cycDist (nextIdx a) a = 1 := by
        have := cycDist_nextIdx_right hℓ (nextIdx a) (nextIdx a) (nextIdx_ne_self hℓ (nextIdx a))
        rw [h, cycDist_self] at this; exact this
      omega
    have hd_nna : cycDist a (nextIdx (nextIdx a)) = 2 := by
      have := cycDist_nextIdx_right hℓ a (nextIdx a) hnn_ne_a; omega
    have hne2 : cycDist a c ≠ 2 := fun h => hnna_ne_c (cycDist_eq_of_eq_mod (by omega : cycDist a (nextIdx (nextIdx a)) = cycDist a c))
    omega
  have hw_between : 0 < cycDist a w ∧ cycDist a w < cycDist a c := by omega
  have hw_seg := (segStart_iff_between A_idx hne hA2 ha).mpr hw_between
  have hw_ne_na : w ≠ nextIdx a := fun h => by
    have : cycDist a w = cycDist a (nextIdx a) := congrArg _ h; omega
  have hpw_ne_a : w ≠ a := fun h => hw_seg.1 (h.symm ▸ ha)
  have hd_w : cycDist a w = cycDist a (prevIdx w) + 1 := by
    have := cycDist_nextIdx_right hℓ a (prevIdx w) (by rw [nextIdx_prevIdx hℓ w]; exact hpw_ne_a)
    rwa [nextIdx_prevIdx hℓ w] at this
  have hpw_between : 0 < cycDist a (prevIdx w) ∧ cycDist a (prevIdx w) < cycDist a c := by omega
  have hpw_seg := (segStart_iff_between A_idx hne hA2 ha).mpr hpw_between
  exact ⟨hw_seg.1, hw_seg.2, hnw, hw_ne_na, hpw_seg.1, hpw_seg.2⟩

/-! ### Part B: `ReachOut`-lifted Observations (2), (3), (4), (8/9), (10) -/

omit [Fintype W] in
lemma bmsv5_obs2_not_reachOut {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ)
    (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    {K : Finset W} (hK_out : ∀ z ∈ K, z ∉ C.verts)
    (hK_closed : ∀ x ∈ K, ∀ y, H.Adj x y → y ∉ C.verts → y ∈ K)
    {A_idx : Finset (Fin ℓ)} (hne : A_idx.Nonempty)
    (hA_def : ∀ i : Fin ℓ, i ∈ A_idx ↔ ∃ h ∈ K, H.Adj h (C.f i))
    (hA_no_consec : ∀ a ∈ A_idx, nextIdx a ∉ A_idx)
    {r s x_r : Fin ℓ}
    (hr : r ∈ A_idx) (hs : s ∈ A_idx) (hrs : r ≠ s)
    (hP : HasKPath H C K 2 r s)
    (hxr : IsSegVertex H C A_idx hne r x_r) :
    ¬ ReachOut H C x_r (nextIdx (nextIdx s)) := by
  intro hreach
  have hℓ := C.hm
  have hus := isSegVertex_nextIdx C A_idx hne hs (hA_no_consec s hs)
  obtain ⟨hd_nxr, hle_nxr_s, hd_us, hle_us_xs, hd_nxs, hle_nxs_r, hd_ur_r⟩ :=
    bmsv5_seg_coords C hne hr hs hrs hxr hus
  obtain ⟨Q, hQnd, hQch, hQout, hQlink⟩ := hreach
  have hQdisjK : ∀ z ∈ Q, z ∉ K := reachOut_disj_K hK_closed hA_def hxr.1 hQch hQout
    (fun q qs h => by subst h; exact hQlink.1)
  obtain ⟨P, hneP, hPlen, hPnd, hPch, hPK, hPhd, hPlt⟩ := hP
  let a1 := arcRev C s (nextIdx x_r)
  let a2 := arcFwd C (nextIdx r) x_r
  let a3 := arcFwd C (nextIdx (nextIdx s)) r
  have hne1 : a1 ≠ [] := by intro h; have := congrArg List.length h; simp [a1, arcRev_length] at this
  have hne2 : a2 ≠ [] := by intro h; have := congrArg List.length h; simp [a2, arcFwd_length] at this
  have hne3 : a3 ≠ [] := by intro h; have := congrArg List.length h; simp [a3, arcFwd_length] at this
  have ht1 := cycDist_add_of_le (nextIdx r) (nextIdx x_r) s hle_nxr_s
  have ht3 := cycDist_add_of_le (nextIdx r) (nextIdx (nextIdx s)) r hle_nxs_r
  let L : List W := P ++ a1 ++ a2 ++ Q ++ a3
  have hlenL : L.length = P.length + Q.length + (ℓ - 1) := by
    simp only [L, a1, a2, a3, List.length_append, arcFwd_length, arcRev_length]; omega
  have hneL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL; omega
  have hndL : L.Nodup := by
    have heq : L = ([P, a1, a2, Q, a3]).flatten := by simp [L, List.append_assoc]
    rw [heq]
    apply nodup_concat_of_pairwise_disj
    · intro B hB; simp at hB
      rcases hB with rfl | rfl | rfl | rfl | rfl
      · exact hPnd
      · exact arcRev_nodup C _ _
      · exact arcFwd_nodup C _ _
      · exact hQnd
      · exact arcFwd_nodup C _ _
    · have hd0 : cycDist (nextIdx r) (nextIdx r) = 0 := cycDist_self _
      have hi1 := arcRev_in_interval C (base := nextIdx r) (p := nextIdx x_r) (q := s) hle_nxr_s
      have hi2 := arcFwd_in_interval C (base := nextIdx r) (p := nextIdx r) (q := x_r) (by rw [hd0]; exact Nat.zero_le _)
      have hi3 := arcFwd_in_interval C (base := nextIdx r) (p := nextIdx (nextIdx s)) (q := r) hle_nxs_r
      have hPQ : List.Disjoint P Q := fun z hzP hzQ => hQdisjK z hzQ (hPK z hzP)
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true]
      exact ⟨⟨list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcRev_verts C _ _ hz),
              list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcFwd_verts C _ _ hz),
              hPQ,
              list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcFwd_verts C _ _ hz)⟩,
             ⟨disj_of_cycDist_intervals C hi1 hi2 (by omega),
              (list_disjoint_of_out C hQout (fun z hz => mem_arcRev_verts C _ _ hz)).symm,
              disj_of_cycDist_intervals C hi1 hi3 (by omega)⟩,
             ⟨(list_disjoint_of_out C hQout (fun z hz => mem_arcFwd_verts C _ _ hz)).symm,
              disj_of_cycDist_intervals C hi2 hi3 (by omega)⟩,
             list_disjoint_of_out C hQout (fun z hz => mem_arcFwd_verts C _ _ hz),
             fun _ h => False.elim h⟩
  have hc1 : (P ++ a1).IsChain H.Adj :=
    isChain_append_of_adj hPch (arcRev_isChain C _ _) hneP hne1
      (by simp only [a1, arcRev_head]; exact hPlt)
  have hc2 : (P ++ a1 ++ a2).IsChain H.Adj :=
    isChain_append_of_adj hc1 (arcFwd_isChain C _ _)
      (List.append_ne_nil_of_right_ne_nil _ hne1) hne2
      (by rw [List.getLast_append_of_ne_nil _ hne1]; simp only [a1, a2, arcRev_getLast, arcFwd_head]; exact hxr.2.2.symm)
  have hcL : L.IsChain H.Adj := by
    cases Q with
    | nil =>
      simp only [L, List.append_nil]
      exact isChain_append_of_adj hc2 (arcFwd_isChain C _ _)
        (List.append_ne_nil_of_right_ne_nil _ hne2) hne3
        (by rw [List.getLast_append_of_ne_nil _ hne2]; simp only [a2, a3, arcFwd_getLast, arcFwd_head]; exact hQlink)
    | cons q qs =>
      have hneQ : q :: qs ≠ [] := List.cons_ne_nil _ _
      have hc2q : (P ++ a1 ++ a2 ++ (q :: qs)).IsChain H.Adj :=
        isChain_append_of_adj hc2 hQch (List.append_ne_nil_of_right_ne_nil _ hne2) hneQ
          (by rw [List.getLast_append_of_ne_nil _ hne2]; simp only [a2, arcFwd_getLast, List.head_cons]; exact hQlink.1)
      exact isChain_append_of_adj hc2q (arcFwd_isChain C _ _)
        (List.append_ne_nil_of_right_ne_nil _ hneQ) hne3
        (by rw [List.getLast_append_of_ne_nil _ hneQ]; simp only [a3, arcFwd_head]; exact hQlink.2)
  have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
    have hlast : L.getLast hneL = C.f r := by
      dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hne3]; exact arcFwd_getLast C _ _
    have hhead : L.head hneL = P.head hneP :=
      head_of_eq_append hneL hneP (R := a1 ++ (a2 ++ (Q ++ a3))) (by simp only [L, List.append_assoc])
    rw [hlast, hhead]; exact hPhd
  exact (hmax L.length (by omega)).false (CycleVec.ofList L (by omega) hndL hcL hwrapL)

omit [Fintype W] in
lemma bmsv5_obs3_reachOut_yr {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ)
    (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    {K : Finset W} (hK_out : ∀ z ∈ K, z ∉ C.verts)
    (hK_closed : ∀ x ∈ K, ∀ y, H.Adj x y → y ∉ C.verts → y ∈ K)
    {A_idx : Finset (Fin ℓ)} (hne : A_idx.Nonempty)
    (hA_def : ∀ i : Fin ℓ, i ∈ A_idx ↔ ∃ h ∈ K, H.Adj h (C.f i))
    (hA_no_consec : ∀ a ∈ A_idx, nextIdx a ∉ A_idx)
    {r s x_r y_r : Fin ℓ}
    (hr : r ∈ A_idx) (hs : s ∈ A_idx) (hrs : r ≠ s)
    (hP : HasKPath H C K 2 r s)
    (hxr : IsSegVertex H C A_idx hne r x_r)
    (hxy : nextIdx x_r = y_r) (hyr_notA : y_r ∉ A_idx)
    (hreach : ReachOut H C (nextIdx s) y_r)
    (hadj : H.Adj (C.f x_r) (C.f (nextIdx y_r))) : False := by
  have hℓ := C.hm
  have hus := isSegVertex_nextIdx C A_idx hne hs (hA_no_consec s hs)
  obtain ⟨hd_nxr, hle_nxr_s, hd_us, _, _, hle_nxs_r, hd_ur_r⟩ :=
    bmsv5_seg_coords C hne hr hs hrs hxr hus
  rw [hxy] at hd_nxr hle_nxr_s
  have hyr_ne_s : y_r ≠ s := fun h => hyr_notA (h ▸ hs)
  have hnyr_ne_ur : nextIdx y_r ≠ nextIdx r := fun h => hyr_notA ((nextIdx_injective hℓ h) ▸ hr)
  have hd_nyr : cycDist (nextIdx r) (nextIdx y_r) = cycDist (nextIdx r) y_r + 1 :=
    cycDist_nextIdx_right hℓ (nextIdx r) y_r hnyr_ne_ur
  have hle_nyr_s : cycDist (nextIdx r) (nextIdx y_r) ≤ cycDist (nextIdx r) s := by
    have hlt : cycDist (nextIdx r) y_r < cycDist (nextIdx r) s :=
      lt_of_le_of_ne hle_nxr_s (fun h => hyr_ne_s (cycDist_eq_of_eq_mod h))
    omega
  obtain ⟨Q, hQnd, hQch, hQout, hQlink⟩ := ReachOut.symm hreach
  have hQdisjK : ∀ z ∈ Q, z ∉ K := reachOut_disj_K hK_closed hA_def hyr_notA hQch hQout
    (fun q qs h => by subst h; exact hQlink.1)
  obtain ⟨P, hneP, hPlen, hPnd, hPch, hPK, hPhd, hPlt⟩ := hP
  let a1 := arcRev C s (nextIdx y_r)
  let a2 := arcRev C x_r (nextIdx r)
  let a3 := [C.f y_r]
  let a4 := arcFwd C (nextIdx s) r
  have hne1 : a1 ≠ [] := by intro h; have := congrArg List.length h; simp [a1, arcRev_length] at this
  have hne2 : a2 ≠ [] := by intro h; have := congrArg List.length h; simp [a2, arcRev_length] at this
  have hne3 : a3 ≠ [] := List.cons_ne_nil _ _
  have hne4 : a4 ≠ [] := by intro h; have := congrArg List.length h; simp [a4, arcFwd_length] at this
  have ht1 := cycDist_add_of_le (nextIdx r) (nextIdx y_r) s hle_nyr_s
  have ht4 := cycDist_add_of_le (nextIdx r) (nextIdx s) r (by omega)
  let L : List W := P ++ a1 ++ a2 ++ a3 ++ Q ++ a4
  have hlenL : L.length = P.length + Q.length + ℓ := by
    simp only [L, a1, a2, a3, a4, List.length_append, List.length_singleton, arcFwd_length, arcRev_length]; omega
  have hneL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL; omega
  have hndL : L.Nodup := by
    have heq : L = ([P, a1, a2, a3, Q, a4]).flatten := by simp [L, List.append_assoc]
    rw [heq]
    apply nodup_concat_of_pairwise_disj
    · intro B hB; simp at hB
      rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hPnd
      · exact arcRev_nodup C _ _
      · exact arcRev_nodup C _ _
      · exact List.nodup_singleton _
      · exact hQnd
      · exact arcFwd_nodup C _ _
    · have hd0 : cycDist (nextIdx r) (nextIdx r) = 0 := cycDist_self _
      have hi1 := arcRev_in_interval C (base := nextIdx r) (p := nextIdx y_r) (q := s) hle_nyr_s
      have hi2 := arcRev_in_interval C (base := nextIdx r) (p := nextIdx r) (q := x_r) (by rw [hd0]; exact Nat.zero_le _)
      have hi3 : ∀ z ∈ a3, ∃ k : Fin ℓ, C.f k = z ∧ cycDist (nextIdx r) y_r ≤ cycDist (nextIdx r) k ∧ cycDist (nextIdx r) k ≤ cycDist (nextIdx r) y_r := by
        intro z hz; rw [List.mem_singleton.mp hz]; exact ⟨y_r, rfl, le_refl _, le_refl _⟩
      have hi4 := arcFwd_in_interval C (base := nextIdx r) (p := nextIdx s) (q := r) (by omega)
      have hPQ : List.Disjoint P Q := fun z hzP hzQ => hQdisjK z hzQ (hPK z hzP)
      have h3v : ∀ z ∈ a3, z ∈ C.verts := fun z hz => by rw [List.mem_singleton.mp hz]; exact C.mem_verts.mpr ⟨y_r, rfl⟩
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true]
      exact ⟨⟨list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcRev_verts C _ _ hz),
              list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcRev_verts C _ _ hz),
              list_disjoint_of_K C hK_out hPK h3v,
              hPQ,
              list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcFwd_verts C _ _ hz)⟩,
             ⟨disj_of_cycDist_intervals C hi1 hi2 (by omega),
              disj_of_cycDist_intervals C hi1 hi3 (by omega),
              (list_disjoint_of_out C hQout (fun z hz => mem_arcRev_verts C _ _ hz)).symm,
              disj_of_cycDist_intervals C hi1 hi4 (by omega)⟩,
             ⟨disj_of_cycDist_intervals C hi2 hi3 (by omega),
              (list_disjoint_of_out C hQout (fun z hz => mem_arcRev_verts C _ _ hz)).symm,
              disj_of_cycDist_intervals C hi2 hi4 (by omega)⟩,
             ⟨(list_disjoint_of_out C hQout h3v).symm,
              disj_of_cycDist_intervals C hi3 hi4 (by omega)⟩,
             list_disjoint_of_out C hQout (fun z hz => mem_arcFwd_verts C _ _ hz),
             fun _ h => False.elim h⟩
  have hc1 : (P ++ a1).IsChain H.Adj :=
    isChain_append_of_adj hPch (arcRev_isChain C _ _) hneP hne1
      (by simp only [a1, arcRev_head]; exact hPlt)
  have hc2 : (P ++ a1 ++ a2).IsChain H.Adj :=
    isChain_append_of_adj hc1 (arcRev_isChain C _ _)
      (List.append_ne_nil_of_right_ne_nil _ hne1) hne2
      (by rw [List.getLast_append_of_ne_nil _ hne1]; simp only [a1, a2, arcRev_getLast, arcRev_head]; exact hadj.symm)
  have hc3 : (P ++ a1 ++ a2 ++ a3).IsChain H.Adj :=
    isChain_append_of_adj hc2 (List.isChain_singleton _)
      (List.append_ne_nil_of_right_ne_nil _ hne2) hne3
      (by rw [List.getLast_append_of_ne_nil _ hne2]; simp only [a2, a3, arcRev_getLast, List.head_cons]; exact hxy ▸ hxr.2.2)
  have hcL : L.IsChain H.Adj := by
    cases Q with
    | nil =>
      simp only [L, List.append_nil]
      exact isChain_append_of_adj hc3 (arcFwd_isChain C _ _)
        (List.append_ne_nil_of_right_ne_nil _ hne3) hne4
        (by rw [List.getLast_append_of_ne_nil _ hne3]; simp only [a3, a4, List.getLast_singleton, arcFwd_head]; exact hQlink)
    | cons q qs =>
      have hneQ : q :: qs ≠ [] := List.cons_ne_nil _ _
      have hc3q : (P ++ a1 ++ a2 ++ a3 ++ (q :: qs)).IsChain H.Adj :=
        isChain_append_of_adj hc3 hQch (List.append_ne_nil_of_right_ne_nil _ hne3) hneQ
          (by rw [List.getLast_append_of_ne_nil _ hne3]; simp only [a3, List.getLast_singleton, List.head_cons]; exact hQlink.1)
      exact isChain_append_of_adj hc3q (arcFwd_isChain C _ _)
        (List.append_ne_nil_of_right_ne_nil _ hneQ) hne4
        (by rw [List.getLast_append_of_ne_nil _ hneQ]; simp only [a4, arcFwd_head]; exact hQlink.2)
  have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
    have hlast : L.getLast hneL = C.f r := by
      dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hne4]; exact arcFwd_getLast C _ _
    have hhead : L.head hneL = P.head hneP :=
      head_of_eq_append hneL hneP (R := a1 ++ (a2 ++ (a3 ++ (Q ++ a4)))) (by simp only [L, List.append_assoc])
    rw [hlast, hhead]; exact hPhd
  exact (hmax L.length (by omega)).false (CycleVec.ofList L (by omega) hndL hcL hwrapL)

omit [Fintype W] in
lemma bmsv5_obs4_reachOut_yr {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ)
    (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    {K : Finset W} (hK_out : ∀ z ∈ K, z ∉ C.verts)
    (hK_closed : ∀ x ∈ K, ∀ y, H.Adj x y → y ∉ C.verts → y ∈ K)
    {A_idx : Finset (Fin ℓ)} (hne : A_idx.Nonempty)
    (hA_def : ∀ i : Fin ℓ, i ∈ A_idx ↔ ∃ h ∈ K, H.Adj h (C.f i))
    (hA_no_consec : ∀ a ∈ A_idx, nextIdx a ∉ A_idx)
    (hall2 : ∀ i ∈ A_idx, ∀ j ∈ A_idx, i ≠ j → HasKPath H C K 2 i j)
    {r s x_r y_r : Fin ℓ}
    (hr : r ∈ A_idx) (hs : s ∈ A_idx) (hrs : r ≠ s)
    (hxr : IsSegVertex H C A_idx hne r x_r)
    (hxy : nextIdx x_r = y_r) (hyr_notA : y_r ∉ A_idx)
    (hreach : ReachOut H C (nextIdx s) y_r)
    (hadj : H.Adj (C.f x_r) (C.f (nextIdx (nextIdx y_r)))) : False := by
  have hℓ := C.hm
  by_cases hnyA : nextIdx y_r ∈ A_idx
  · have hny_ne_r : nextIdx y_r ≠ r := fun h => by
      have hus := isSegVertex_nextIdx C A_idx hne hs (hA_no_consec s hs)
      obtain ⟨hd_nxr, hle_nxr_s, _, _, _, _, hd_ur_r⟩ := bmsv5_seg_coords C hne hr hs hrs hxr hus
      rw [hxy] at hd_nxr hle_nxr_s
      have hne_s : y_r ≠ s := fun h' => hyr_notA (h' ▸ hs)
      have h1 : cycDist (nextIdx r) y_r < cycDist (nextIdx r) s :=
        lt_of_le_of_ne hle_nxr_s (fun h' => hne_s (cycDist_eq_of_eq_mod h'))
      have h2 := cycDist_nextIdx_right hℓ (nextIdx r) y_r (by rw [h]; exact (nextIdx_ne_self hℓ r).symm)
      rw [h] at h2
      have hlt_s := cycDist_lt (by omega : 0 < ℓ) (nextIdx r) s
      omega
    exact bmsv5_obs1_no_adj C hmax hK_out hne (by omega) hr hnyA hny_ne_r.symm
      (hall2 r hr (nextIdx y_r) hnyA hny_ne_r.symm) hxr
      (isSegVertex_nextIdx C A_idx hne hnyA (hA_no_consec _ hnyA)) hadj
  · have hus := isSegVertex_nextIdx C A_idx hne hs (hA_no_consec s hs)
    obtain ⟨hd_nxr, hle_nxr_s, hd_us, _, _, _, hd_ur_r⟩ := bmsv5_seg_coords C hne hr hs hrs hxr hus
    rw [hxy] at hd_nxr hle_nxr_s
    have hyr_ne_s : y_r ≠ s := fun h => hyr_notA (h ▸ hs)
    have hny_ne_s : nextIdx y_r ≠ s := fun h => hnyA (h ▸ hs)
    have hny_ne_ur : nextIdx y_r ≠ nextIdx r := fun h => hyr_notA ((nextIdx_injective hℓ h) ▸ hr)
    have hnny_ne_ur : nextIdx (nextIdx y_r) ≠ nextIdx r := fun h => hnyA ((nextIdx_injective hℓ h) ▸ hr)
    have hd_ny := cycDist_nextIdx_right hℓ (nextIdx r) y_r hny_ne_ur
    have hd_nny := cycDist_nextIdx_right hℓ (nextIdx r) (nextIdx y_r) hnny_ne_ur
    have hlt1 : cycDist (nextIdx r) y_r < cycDist (nextIdx r) s :=
      lt_of_le_of_ne hle_nxr_s (fun h => hyr_ne_s (cycDist_eq_of_eq_mod h))
    have hlt2 : cycDist (nextIdx r) (nextIdx y_r) < cycDist (nextIdx r) s :=
      lt_of_le_of_ne (by omega) (fun h => hny_ne_s (cycDist_eq_of_eq_mod h))
    have hle_nny_s : cycDist (nextIdx r) (nextIdx (nextIdx y_r)) ≤ cycDist (nextIdx r) s := by omega
    obtain ⟨Q, hQnd, hQch, hQout, hQlink⟩ := ReachOut.symm hreach
    have hQdisjK : ∀ z ∈ Q, z ∉ K := reachOut_disj_K hK_closed hA_def hyr_notA hQch hQout
      (fun q qs h => by subst h; exact hQlink.1)
    obtain ⟨P, hneP, hPlen, hPnd, hPch, hPK, hPhd, hPlt⟩ := hall2 r hr s hs hrs
    let a1 := arcRev C s (nextIdx (nextIdx y_r))
    let a2 := arcRev C x_r (nextIdx r)
    let a3 := [C.f y_r]
    let a4 := arcFwd C (nextIdx s) r
    have hne1 : a1 ≠ [] := by intro h; have := congrArg List.length h; simp [a1, arcRev_length] at this
    have hne2 : a2 ≠ [] := by intro h; have := congrArg List.length h; simp [a2, arcRev_length] at this
    have hne3 : a3 ≠ [] := List.cons_ne_nil _ _
    have hne4 : a4 ≠ [] := by intro h; have := congrArg List.length h; simp [a4, arcFwd_length] at this
    have ht1 := cycDist_add_of_le (nextIdx r) (nextIdx (nextIdx y_r)) s hle_nny_s
    have ht4 := cycDist_add_of_le (nextIdx r) (nextIdx s) r (by omega)
    let L : List W := P ++ a1 ++ a2 ++ a3 ++ Q ++ a4
    have hlenL : L.length = P.length + Q.length + (ℓ - 1) := by
      simp only [L, a1, a2, a3, a4, List.length_append, List.length_singleton, arcFwd_length, arcRev_length]; omega
    have hneL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL; omega
    have hndL : L.Nodup := by
      have heq : L = ([P, a1, a2, a3, Q, a4]).flatten := by simp [L, List.append_assoc]
      rw [heq]
      apply nodup_concat_of_pairwise_disj
      · intro B hB; simp at hB
        rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hPnd
        · exact arcRev_nodup C _ _
        · exact arcRev_nodup C _ _
        · exact List.nodup_singleton _
        · exact hQnd
        · exact arcFwd_nodup C _ _
      · have hd0 : cycDist (nextIdx r) (nextIdx r) = 0 := cycDist_self _
        have hi1 := arcRev_in_interval C (base := nextIdx r) (p := nextIdx (nextIdx y_r)) (q := s) hle_nny_s
        have hi2 := arcRev_in_interval C (base := nextIdx r) (p := nextIdx r) (q := x_r) (by rw [hd0]; exact Nat.zero_le _)
        have hi3 : ∀ z ∈ a3, ∃ k : Fin ℓ, C.f k = z ∧ cycDist (nextIdx r) y_r ≤ cycDist (nextIdx r) k ∧ cycDist (nextIdx r) k ≤ cycDist (nextIdx r) y_r := by
          intro z hz; rw [List.mem_singleton.mp hz]; exact ⟨y_r, rfl, le_refl _, le_refl _⟩
        have hi4 := arcFwd_in_interval C (base := nextIdx r) (p := nextIdx s) (q := r) (by omega)
        have hPQ : List.Disjoint P Q := fun z hzP hzQ => hQdisjK z hzQ (hPK z hzP)
        have h3v : ∀ z ∈ a3, z ∈ C.verts := fun z hz => by rw [List.mem_singleton.mp hz]; exact C.mem_verts.mpr ⟨y_r, rfl⟩
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, List.Pairwise.nil, and_true]
        exact ⟨⟨list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcRev_verts C _ _ hz),
                list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcRev_verts C _ _ hz),
                list_disjoint_of_K C hK_out hPK h3v,
                hPQ,
                list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcFwd_verts C _ _ hz)⟩,
               ⟨disj_of_cycDist_intervals C hi1 hi2 (by omega),
                disj_of_cycDist_intervals C hi1 hi3 (by omega),
                (list_disjoint_of_out C hQout (fun z hz => mem_arcRev_verts C _ _ hz)).symm,
                disj_of_cycDist_intervals C hi1 hi4 (by omega)⟩,
               ⟨disj_of_cycDist_intervals C hi2 hi3 (by omega),
                (list_disjoint_of_out C hQout (fun z hz => mem_arcRev_verts C _ _ hz)).symm,
                disj_of_cycDist_intervals C hi2 hi4 (by omega)⟩,
               ⟨(list_disjoint_of_out C hQout h3v).symm,
                disj_of_cycDist_intervals C hi3 hi4 (by omega)⟩,
               list_disjoint_of_out C hQout (fun z hz => mem_arcFwd_verts C _ _ hz),
               fun _ h => False.elim h⟩
    have hc1 : (P ++ a1).IsChain H.Adj :=
      isChain_append_of_adj hPch (arcRev_isChain C _ _) hneP hne1
        (by simp only [a1, arcRev_head]; exact hPlt)
    have hc2 : (P ++ a1 ++ a2).IsChain H.Adj :=
      isChain_append_of_adj hc1 (arcRev_isChain C _ _)
        (List.append_ne_nil_of_right_ne_nil _ hne1) hne2
        (by rw [List.getLast_append_of_ne_nil _ hne1]; simp only [a1, a2, arcRev_getLast, arcRev_head]; exact hadj.symm)
    have hc3 : (P ++ a1 ++ a2 ++ a3).IsChain H.Adj :=
      isChain_append_of_adj hc2 (List.isChain_singleton _)
        (List.append_ne_nil_of_right_ne_nil _ hne2) hne3
        (by rw [List.getLast_append_of_ne_nil _ hne2]; simp only [a2, a3, arcRev_getLast, List.head_cons]; exact hxy ▸ hxr.2.2)
    have hcL : L.IsChain H.Adj := by
      cases Q with
      | nil =>
        simp only [L, List.append_nil]
        exact isChain_append_of_adj hc3 (arcFwd_isChain C _ _)
          (List.append_ne_nil_of_right_ne_nil _ hne3) hne4
          (by rw [List.getLast_append_of_ne_nil _ hne3]; simp only [a3, a4, List.getLast_singleton, arcFwd_head]; exact hQlink)
      | cons q qs =>
        have hneQ : q :: qs ≠ [] := List.cons_ne_nil _ _
        have hc3q : (P ++ a1 ++ a2 ++ a3 ++ (q :: qs)).IsChain H.Adj :=
          isChain_append_of_adj hc3 hQch (List.append_ne_nil_of_right_ne_nil _ hne3) hneQ
            (by rw [List.getLast_append_of_ne_nil _ hne3]; simp only [a3, List.getLast_singleton, List.head_cons]; exact hQlink.1)
        exact isChain_append_of_adj hc3q (arcFwd_isChain C _ _)
          (List.append_ne_nil_of_right_ne_nil _ hneQ) hne4
          (by rw [List.getLast_append_of_ne_nil _ hneQ]; simp only [a4, arcFwd_head]; exact hQlink.2)
    have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
      have hlast : L.getLast hneL = C.f r := by
        dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hne4]; exact arcFwd_getLast C _ _
      have hhead : L.head hneL = P.head hneP :=
        head_of_eq_append hneL hneP (R := a1 ++ (a2 ++ (a3 ++ (Q ++ a4)))) (by simp only [L, List.append_assoc])
      rw [hlast, hhead]; exact hPhd
    exact (hmax L.length (by omega)).false (CycleVec.ofList L (by omega) hndL hcL hwrapL)

omit [Fintype W] in
lemma bmsv5_obs89_reachOut {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ)
    (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    {K : Finset W} (hK_out : ∀ z ∈ K, z ∉ C.verts)
    (hK_closed : ∀ x ∈ K, ∀ y, H.Adj x y → y ∉ C.verts → y ∈ K)
    {A_idx : Finset (Fin ℓ)} (hA_def : ∀ i : Fin ℓ, i ∈ A_idx ↔ ∃ h ∈ K, H.Adj h (C.f i))
    {s s' p v q : Fin ℓ}
    (hP : HasKPath H C K 2 s s')
    (hv_notA : v ∉ A_idx)
    (h_pv : cycDist s' p < cycDist s' v)
    (h_vs : cycDist s' v ≤ cycDist s' s)
    (h_su : cycDist s' s < cycDist s' (nextIdx s))
    (h_uq : cycDist s' (nextIdx s) ≤ cycDist s' q)
    (h_len : ℓ - 1 ≤ (cycDist s' p + 1) + (cycDist s' q - cycDist s' (nextIdx s) + 1) + (cycDist s' s - cycDist s' v + 1))
    (hus_v : ReachOut H C (nextIdx s) v)
    (hq_p : H.Adj (C.f q) (C.f p)) : False := by
  have hℓ := C.hm
  obtain ⟨Q, hQnd, hQch, hQout, hQlink⟩ := hus_v
  have hQdisjK : ∀ z ∈ Q, z ∉ K := by
    intro z hzQ hzK
    cases Q with
    | nil => cases hzQ
    | cons q0 qs =>
      have hglK : (q0 :: qs).getLast (List.cons_ne_nil q0 qs) ∈ K :=
        chain_mem_K_of_head_or_mem hK_closed hQch hQout hzQ hzK _ (List.getLast_mem _)
      exact hv_notA ((hA_def v).mpr ⟨_, hglK, hQlink.2⟩)
  obtain ⟨P, hneP, hPlen, hPnd, hPch, hPK, hPhd, hPlt⟩ := hP
  let a1 := arcFwd C s' p
  let a2 := arcRev C q (nextIdx s)
  let a3 := arcFwd C v s
  have hne1 : a1 ≠ [] := by intro h; have := congrArg List.length h; simp [a1, arcFwd_length] at this
  have hne2 : a2 ≠ [] := by intro h; have := congrArg List.length h; simp [a2, arcRev_length] at this
  have hne3 : a3 ≠ [] := by intro h; have := congrArg List.length h; simp [a3, arcFwd_length] at this
  have ht2 := cycDist_add_of_le s' (nextIdx s) q h_uq
  have ht3 := cycDist_add_of_le s' v s h_vs
  let L : List W := P ++ a1 ++ a2 ++ Q ++ a3
  have hlenL : L.length = P.length + Q.length + (cycDist s' p + 1) + (cycDist (nextIdx s) q + 1) + (cycDist v s + 1) := by
    simp only [L, a1, a2, a3, List.length_append, arcFwd_length, arcRev_length]; omega
  have hneL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL
  have hndL : L.Nodup := by
    have heq : L = ([P, a1, a2, Q, a3]).flatten := by simp [L, List.append_assoc]
    rw [heq]
    apply nodup_concat_of_pairwise_disj
    · intro B hB; simp at hB
      rcases hB with rfl | rfl | rfl | rfl | rfl
      · exact hPnd
      · exact arcFwd_nodup C _ _
      · exact arcRev_nodup C _ _
      · exact hQnd
      · exact arcFwd_nodup C _ _
    · have hd0 : cycDist s' s' = 0 := cycDist_self _
      have hi1 := arcFwd_in_interval C (base := s') (p := s') (q := p) (by rw [hd0]; exact Nat.zero_le _)
      have hi2 := arcRev_in_interval C (base := s') (p := nextIdx s) (q := q) h_uq
      have hi3 := arcFwd_in_interval C (base := s') (p := v) (q := s) h_vs
      have hPQ : List.Disjoint P Q := fun z hzP hzQ => hQdisjK z hzQ (hPK z hzP)
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true]
      exact ⟨⟨list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcFwd_verts C _ _ hz),
              list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcRev_verts C _ _ hz),
              hPQ,
              list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcFwd_verts C _ _ hz)⟩,
             ⟨disj_of_cycDist_intervals C hi1 hi2 (by omega),
              (list_disjoint_of_out C hQout (fun z hz => mem_arcFwd_verts C _ _ hz)).symm,
              disj_of_cycDist_intervals C hi1 hi3 (by omega)⟩,
             ⟨(list_disjoint_of_out C hQout (fun z hz => mem_arcRev_verts C _ _ hz)).symm,
              disj_of_cycDist_intervals C hi2 hi3 (by omega)⟩,
             list_disjoint_of_out C hQout (fun z hz => mem_arcFwd_verts C _ _ hz),
             fun _ h => False.elim h⟩
  have hc1 : (P ++ a1).IsChain H.Adj :=
    isChain_append_of_adj hPch (arcFwd_isChain C _ _) hneP hne1
      (by simp only [a1, arcFwd_head]; exact hPlt)
  have hc2 : (P ++ a1 ++ a2).IsChain H.Adj :=
    isChain_append_of_adj hc1 (arcRev_isChain C _ _)
      (List.append_ne_nil_of_right_ne_nil _ hne1) hne2
      (by rw [List.getLast_append_of_ne_nil _ hne1]; simp only [a1, a2, arcFwd_getLast, arcRev_head]; exact hq_p.symm)
  have hcL : L.IsChain H.Adj := by
    cases Q with
    | nil =>
      simp only [L, List.append_nil]
      exact isChain_append_of_adj hc2 (arcFwd_isChain C _ _)
        (List.append_ne_nil_of_right_ne_nil _ hne2) hne3
        (by rw [List.getLast_append_of_ne_nil _ hne2]; simp only [a2, a3, arcRev_getLast, arcFwd_head]; exact hQlink)
    | cons q0 qs =>
      have hneQ : q0 :: qs ≠ [] := List.cons_ne_nil _ _
      have hc2q : (P ++ a1 ++ a2 ++ (q0 :: qs)).IsChain H.Adj :=
        isChain_append_of_adj hc2 hQch (List.append_ne_nil_of_right_ne_nil _ hne2) hneQ
          (by rw [List.getLast_append_of_ne_nil _ hne2]; simp only [a2, arcRev_getLast, List.head_cons]; exact hQlink.1)
      exact isChain_append_of_adj hc2q (arcFwd_isChain C _ _)
        (List.append_ne_nil_of_right_ne_nil _ hneQ) hne3
        (by rw [List.getLast_append_of_ne_nil _ hneQ]; simp only [a3, arcFwd_head]; exact hQlink.2)
  have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
    have hlast : L.getLast hneL = C.f s := by
      dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hne3]; exact arcFwd_getLast C _ _
    have hhead : L.head hneL = P.head hneP :=
      head_of_eq_append hneL hneP (R := a1 ++ (a2 ++ (Q ++ a3))) (by simp only [L, List.append_assoc])
    rw [hlast, hhead]; exact hPhd
  exact (hmax L.length (by omega)).false (CycleVec.ofList L (by omega) hndL hcL hwrapL)

omit [Fintype W] in
lemma bmsv5_obs10_reachOut {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ)
    (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    {K : Finset W} (hK_out : ∀ z ∈ K, z ∉ C.verts)
    (hK_closed : ∀ x ∈ K, ∀ y, H.Adj x y → y ∉ C.verts → y ∈ K)
    {A_idx : Finset (Fin ℓ)} (hA_def : ∀ i : Fin ℓ, i ∈ A_idx ↔ ∃ h ∈ K, H.Adj h (C.f i))
    {s s' v q : Fin ℓ}
    (hP : HasKPath H C K 2 s s')
    (hv_notA : v ∉ A_idx)
    (h_vnv : cycDist s' v < cycDist s' (nextIdx v))
    (h_nvs : cycDist s' (nextIdx v) ≤ cycDist s' s)
    (h_su : cycDist s' s < cycDist s' (nextIdx s))
    (h_uq : cycDist s' (nextIdx s) ≤ cycDist s' q)
    (h_len : ℓ - 1 ≤ (cycDist s' v + 1) + (cycDist s' q - cycDist s' (nextIdx s) + 1) + (cycDist s' s - cycDist s' (nextIdx v) + 1))
    (hus_v : ReachOut H C (nextIdx s) v)
    (hq_nv : H.Adj (C.f q) (C.f (nextIdx v))) : False := by
  have hℓ := C.hm
  obtain ⟨Q, hQnd, hQch, hQout, hQlink⟩ := ReachOut.symm hus_v
  have hQdisjK : ∀ z ∈ Q, z ∉ K := reachOut_disj_K hK_closed hA_def hv_notA hQch hQout
    (fun q0 qs h => by subst h; exact hQlink.1)
  obtain ⟨P, hneP, hPlen, hPnd, hPch, hPK, hPhd, hPlt⟩ := hP
  let a1 := arcFwd C s' v
  let a2 := arcFwd C (nextIdx s) q
  let a3 := arcFwd C (nextIdx v) s
  have hne1 : a1 ≠ [] := by intro h; have := congrArg List.length h; simp [a1, arcFwd_length] at this
  have hne2 : a2 ≠ [] := by intro h; have := congrArg List.length h; simp [a2, arcFwd_length] at this
  have hne3 : a3 ≠ [] := by intro h; have := congrArg List.length h; simp [a3, arcFwd_length] at this
  have ht2 := cycDist_add_of_le s' (nextIdx s) q h_uq
  have ht3 := cycDist_add_of_le s' (nextIdx v) s h_nvs
  let L : List W := P ++ a1 ++ Q ++ a2 ++ a3
  have hlenL : L.length = P.length + Q.length + (cycDist s' v + 1) + (cycDist (nextIdx s) q + 1) + (cycDist (nextIdx v) s + 1) := by
    simp only [L, a1, a2, a3, List.length_append, arcFwd_length]; omega
  have hneL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL
  have hndL : L.Nodup := by
    have heq : L = ([P, a1, Q, a2, a3]).flatten := by simp [L, List.append_assoc]
    rw [heq]
    apply nodup_concat_of_pairwise_disj
    · intro B hB; simp at hB
      rcases hB with rfl | rfl | rfl | rfl | rfl
      · exact hPnd
      · exact arcFwd_nodup C _ _
      · exact hQnd
      · exact arcFwd_nodup C _ _
      · exact arcFwd_nodup C _ _
    · have hd0 : cycDist s' s' = 0 := cycDist_self _
      have hi1 := arcFwd_in_interval C (base := s') (p := s') (q := v) (by rw [hd0]; exact Nat.zero_le _)
      have hi2 := arcFwd_in_interval C (base := s') (p := nextIdx s) (q := q) h_uq
      have hi3 := arcFwd_in_interval C (base := s') (p := nextIdx v) (q := s) h_nvs
      have hPQ : List.Disjoint P Q := fun z hzP hzQ => hQdisjK z hzQ (hPK z hzP)
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true]
      exact ⟨⟨list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcFwd_verts C _ _ hz),
              hPQ,
              list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcFwd_verts C _ _ hz),
              list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcFwd_verts C _ _ hz)⟩,
             ⟨(list_disjoint_of_out C hQout (fun z hz => mem_arcFwd_verts C _ _ hz)).symm,
              disj_of_cycDist_intervals C hi1 hi2 (by omega),
              disj_of_cycDist_intervals C hi1 hi3 (by omega)⟩,
             ⟨list_disjoint_of_out C hQout (fun z hz => mem_arcFwd_verts C _ _ hz),
              list_disjoint_of_out C hQout (fun z hz => mem_arcFwd_verts C _ _ hz)⟩,
             disj_of_cycDist_intervals C hi2 hi3 (by omega),
             fun _ h => False.elim h⟩
  have hc1 : (P ++ a1).IsChain H.Adj :=
    isChain_append_of_adj hPch (arcFwd_isChain C _ _) hneP hne1
      (by simp only [a1, arcFwd_head]; exact hPlt)
  have hc2 : (P ++ a1 ++ Q ++ a2).IsChain H.Adj := by
    cases Q with
    | nil =>
      simp only [List.append_nil]
      exact isChain_append_of_adj hc1 (arcFwd_isChain C _ _)
        (List.append_ne_nil_of_right_ne_nil _ hne1) hne2
        (by rw [List.getLast_append_of_ne_nil _ hne1]; simp only [a1, a2, arcFwd_getLast, arcFwd_head]; exact hQlink)
    | cons q0 qs =>
      have hneQ : q0 :: qs ≠ [] := List.cons_ne_nil _ _
      have hc1q : (P ++ a1 ++ (q0 :: qs)).IsChain H.Adj :=
        isChain_append_of_adj hc1 hQch (List.append_ne_nil_of_right_ne_nil _ hne1) hneQ
          (by rw [List.getLast_append_of_ne_nil _ hne1]; simp only [a1, arcFwd_getLast, List.head_cons]; exact hQlink.1)
      exact isChain_append_of_adj hc1q (arcFwd_isChain C _ _)
        (List.append_ne_nil_of_right_ne_nil _ hneQ) hne2
        (by rw [List.getLast_append_of_ne_nil _ hneQ]; simp only [a2, arcFwd_head]; exact hQlink.2)
  have hcL : L.IsChain H.Adj :=
    isChain_append_of_adj hc2 (arcFwd_isChain C _ _)
      (List.append_ne_nil_of_right_ne_nil _ hne2) hne3
      (by rw [List.getLast_append_of_ne_nil _ hne2]; simp only [a2, a3, arcFwd_getLast, arcFwd_head]; exact hq_nv)
  have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
    have hlast : L.getLast hneL = C.f s := by
      dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hne3]; exact arcFwd_getLast C _ _
    have hhead : L.head hneL = P.head hneP :=
      head_of_eq_append hneL hneP (R := a1 ++ (Q ++ (a2 ++ a3))) (by simp only [L, List.append_assoc])
    rw [hlast, hhead]; exact hPhd
  exact (hmax L.length (by omega)).false (CycleVec.ofList L (by omega) hndL hcL hwrapL)

/-! ### Part C: BMSV Case 2.1 (`nextIdx x_r = prevIdx y_r`) & Case 2.2.1 (`¬ H.Adj u_s (nextA s)`) -/

/-- **BMSV Theorem 5, Case 2.1** (L752–780) -/
lemma bmsv5_case2_1_false (H : SimpleGraph W) [DecidableRel H.Adj]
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
    (hyr_notA : y_r ∉ A_idx) (hyr_seg : segStart A_idx hne y_r = r)
    (hreach : ReachOut H C (nextIdx s) y_r)
    (h_gap : nextIdx x_r = prevIdx y_r)
    (hno_ur_yr : ¬ H.Adj (C.f (nextIdx r)) (C.f y_r))
    (hno_us_py : ¬ H.Adj (C.f (nextIdx s)) (C.f (prevIdx y_r))) : False := by
  have hℓ := C.hm
  let s' := nextA A_idx hA2 s
  let w_s := prevIdx s'
  have hs'_mem : s' ∈ A_idx := nextA_mem A_idx hA2 s
  have hs'_ne : s' ≠ s := nextA_ne A_idx hA2 s
  obtain ⟨hws_notA, hws_seg, hws_next, hws_ne_us, _, _⟩ :=
    segEnd_props hℓ A_idx hne hA2 hA_no_consec hA_gap2 hs
  change w_s ∉ A_idx at hws_notA
  change segStart A_idx hne w_s = s at hws_seg
  change nextIdx w_s = s' at hws_next
  change w_s ≠ nextIdx s at hws_ne_us
  have hur := isSegVertex_nextIdx C A_idx hne hr (hA_no_consec r hr)
  have hus := isSegVertex_nextIdx C A_idx hne hs (hA_no_consec s hs)
  have hy_ne_ur : y_r ≠ nextIdx r := fun h =>
    bmsv5_obs1_not_reachOut C hmax hK_out hK_closed hne hA_def (by omega) hs hr hrs.symm
      (hall2 s hs r hr hrs.symm) hus hur (h ▸ hreach)
  have hpy_notA : prevIdx y_r ∉ A_idx := by
    have := (segStart_iff_between A_idx hne hA2 hr).mp ⟨hyr_notA, hyr_seg⟩
    have hpy_ne_r : prevIdx y_r ≠ r := fun h => hy_ne_ur (by rw [← nextIdx_prevIdx hℓ y_r, h])
    have hd_y := cycDist_nextIdx_right hℓ r (prevIdx y_r) (by rw [nextIdx_prevIdx hℓ y_r]; exact fun h => hyr_notA (h ▸ hr))
    rw [nextIdx_prevIdx hℓ y_r] at hd_y
    have hpos : 0 < cycDist r (prevIdx y_r) := by
      by_contra h0; exact hpy_ne_r ((cycDist_eq_zero_iff r _).mp (by omega)).symm
    exact ((segStart_iff_between A_idx hne hA2 hr).mpr ⟨hpos, by omega⟩).1
  have hpy_seg : segStart A_idx hne (prevIdx y_r) = r := by
    have := segStart_nextIdx_of_notMem hℓ A_idx hne (prevIdx y_r) (by rw [nextIdx_prevIdx hℓ y_r]; exact hyr_notA)
    rw [nextIdx_prevIdx hℓ y_r, hyr_seg] at this; exact this.symm
  have ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩ :
      cycDist s' (prevIdx y_r) + 1 = cycDist s' y_r ∧
      cycDist s' x_r + 1 = cycDist s' (prevIdx y_r) ∧
      cycDist s' y_r + 1 = cycDist s' (nextIdx y_r) ∧
      cycDist s' (nextIdx y_r) ≤ cycDist s' s ∧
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
    have h_r_na_le : cycDist r (nextA A_idx hA2 r) ≤ cycDist r s := nextA_min A_idx hA2 hs hrs.symm
    have hadd_r_s := cycDist_add_of_le s' r s hle_rs
    have hadd_r_yr := cycDist_add_of_le s' r y_r (by
      have hlt_l := cycDist_lt (by omega : 0 < ℓ) s' s
      by_contra hgt
      have h2 := cycDist_add_of_le s' y_r r (by omega)
      have hsym_ry := cycDist_add_symm r y_r (fun h => hyr_notA (h.symm ▸ hr))
      omega)
    have hyr_ne_s' : y_r ≠ s' := fun h => hyr_notA (h ▸ hs'_mem)
    have hpy_ne_s' : prevIdx y_r ≠ s' := fun h => hpy_notA (h ▸ hs'_mem)
    have hny_ne_s' : nextIdx y_r ≠ s' := fun h => by
      have : y_r = w_s := nextIdx_injective hℓ (h.trans hws_next.symm)
      exact hrs (hyr_seg.symm.trans (this ▸ hws_seg))
    have h1 := cycDist_nextIdx_right hℓ s' (prevIdx y_r) (by rw [nextIdx_prevIdx hℓ y_r]; exact hyr_ne_s')
    rw [nextIdx_prevIdx hℓ y_r] at h1
    have h2 := cycDist_nextIdx_right hℓ s' x_r (by rw [h_gap]; exact hpy_ne_s')
    rw [h_gap] at h2
    have h3 := cycDist_nextIdx_right hℓ s' y_r hny_ne_s'
    have h4 := cycDist_nextIdx_right hℓ s' s (fun h => hA_no_consec s hs (h ▸ hs'_mem))
    have h5 : cycDist s' (nextIdx s) < cycDist s' w_s := by
      have hlt_w := cycDist_lt (by omega : 0 < ℓ) s' (nextIdx s)
      have hne_d : cycDist s' (nextIdx s) ≠ cycDist s' w_s := fun h => hws_ne_us.symm (cycDist_eq_of_eq_mod h)
      omega
    exact ⟨by omega, by omega, by omega, by omega, by omega, h5, hd_s'w⟩
  have hno_ur_nny : ¬ H.Adj (C.f (nextIdx r)) (C.f (nextIdx (nextIdx y_r))) := by
    intro hadj
    by_cases hnyA : nextIdx y_r ∈ A_idx
    · have hny_ne_r : nextIdx y_r ≠ r := fun h => by
        have hbet := (segStart_iff_between A_idx hne hA2 hr).mp ⟨hyr_notA, hyr_seg⟩
        have hlt_l := cycDist_lt (by omega : 0 < ℓ) r (nextA A_idx hA2 r)
        have hy_eq : y_r = prevIdx r := nextIdx_injective hℓ (h.trans (nextIdx_prevIdx hℓ r).symm)
        have ha1 : cycDist (prevIdx r) r = 1 := by
          have := cycDist_nextIdx_right hℓ (prevIdx r) (prevIdx r) (nextIdx_ne_self hℓ (prevIdx r))
          rw [cycDist_self, nextIdx_prevIdx hℓ r] at this; exact this
        have ha2 := cycDist_add_symm r (prevIdx r) (fun hh =>
          nextIdx_ne_self hℓ (prevIdx r) (by rw [nextIdx_prevIdx hℓ r]; exact hh))
        rw [hy_eq] at hbet; omega
      exact bmsv5_obs1_no_adj C hmax hK_out hne (by omega) hr hnyA hny_ne_r.symm
        (hall2 r hr (nextIdx y_r) hnyA hny_ne_r.symm) hur
        (isSegVertex_nextIdx C A_idx hne hnyA (hA_no_consec _ hnyA)) hadj
    · exact bmsv5_obs4_reachOut C hmax hK_out hK_closed hne hA_def hA_no_consec hs hr hrs.symm
        (hall2 r hr s hs hrs) hus hyr_notA hyr_seg hnyA hreach hadj
  have hno_ws_py : ¬ H.Adj (C.f w_s) (C.f (prevIdx y_r)) := fun hadj =>
    bmsv5_obs89_reachOut C hmax hK_out hK_closed hA_def (hall2 s hs s' hs'_mem hs'_ne.symm) hyr_notA
      (by omega) (by omega) (by omega) (by omega) (by omega) hreach hadj
  have hno_ws_ny : ¬ H.Adj (C.f w_s) (C.f (nextIdx y_r)) := fun hadj =>
    bmsv5_obs10_reachOut C hmax hK_out hK_closed hA_def (hall2 s hs s' hs'_mem hs'_ne.symm) hyr_notA
      (by omega) (by omega) (by omega) (by omega) (by omega) hreach hadj
  have hno_us_s' : ¬ H.Adj (C.f (nextIdx s)) (C.f s') := by
    intro hus_s'
    have hws_sv : IsSegVertex H C A_idx hne s w_s := ⟨hws_notA, hws_seg, hws_next.symm ▸ hus_s'⟩
    have hur_ne_ws : nextIdx r ≠ w_s := fun h => hrs (by
      have := segStart_nextIdx_of_mem hℓ A_idx hne hr (hA_no_consec r hr)
      rw [h, hws_seg] at this; exact this.symm)
    obtain ⟨hd_nxr, hle_nxr_s, hd_us, hle_us_ws, _, _, _⟩ := bmsv5_seg_coords C hne hr hs hrs hxr hws_sv
    have hpy_arc : cycDist (nextIdx r) (prevIdx y_r) < cycDist (nextIdx r) w_s := by
      rw [← h_gap]; omega
    have hny_arc : cycDist (nextIdx r) (nextIdx y_r) < cycDist (nextIdx r) w_s := by
      have h1 := cycDist_nextIdx_right hℓ (nextIdx r) (prevIdx y_r) (by rw [nextIdx_prevIdx hℓ y_r]; exact hy_ne_ur)
      rw [nextIdx_prevIdx hℓ y_r, ← h_gap] at h1
      have h2 := cycDist_nextIdx_right hℓ (nextIdx r) y_r (fun h => hyr_notA ((nextIdx_injective hℓ h) ▸ hr))
      have hlt_ys : cycDist (nextIdx r) y_r < cycDist (nextIdx r) s := by
        have := (segStart_iff_between A_idx hne hA2 hr).mp ⟨hyr_notA, hyr_seg⟩
        have h_rna := nextA_min A_idx hA2 hs hrs.symm
        have h1' : cycDist r (nextIdx r) = 1 := by
          have := cycDist_nextIdx_right hℓ r r (nextIdx_ne_self hℓ r); rwa [cycDist_self] at this
        have hs_p : 0 < cycDist r s := by by_contra h0; exact hrs ((cycDist_eq_zero_iff r s).mp (by omega))
        have ha1 := cycDist_add_of_le r (nextIdx r) y_r (by omega)
        have ha2 := cycDist_add_of_le r (nextIdx r) s (by omega)
        omega
      omega
    have hpy_out : prevIdx y_r ∉ BSet H C (nextIdx r) w_s := by
      rw [mem_BSet_arc1 C hur_ne_ws hpy_arc]; push Not
      rw [nextIdx_prevIdx hℓ y_r]; exact ⟨hno_ur_yr, hno_ws_py⟩
    have hny_out : nextIdx y_r ∉ BSet H C (nextIdx r) w_s := by
      rw [mem_BSet_arc1 C hur_ne_ws hny_arc]; push Not
      exact ⟨hno_ur_nny, hno_ws_ny⟩
    have hne_py_ny : prevIdx y_r ≠ nextIdx y_r := fun h => by
      have : cycDist s' (prevIdx y_r) = cycDist s' (nextIdx y_r) := congrArg _ h; omega
    have hpy_notu : ∀ i ∈ A_idx, i ≠ r → i ≠ s → prevIdx y_r ≠ nextIdx i := by
      intro i hi hir _ hEq
      have := segStart_nextIdx_of_mem hℓ A_idx hne hi (hA_no_consec i hi)
      rw [← hEq, hpy_seg] at this; exact hir this.symm
    have hny_notu : ∀ i ∈ A_idx, i ≠ r → i ≠ s → nextIdx y_r ≠ nextIdx i := by
      intro i hi hir _ hEq
      by_cases hnyA : nextIdx y_r ∈ A_idx
      · exact hA_no_consec i hi (hEq ▸ hnyA)
      · have := segStart_nextIdx_of_notMem hℓ A_idx hne y_r hnyA
        rw [hyr_seg, hEq, segStart_nextIdx_of_mem hℓ A_idx hne hi (hA_no_consec i hi)] at this
        exact hir this
    exact bmsv5_obs7 H C hmax hsigma3 hKne hK_out hK_closed hne hA_def hA_no_consec hall2
      hr hs hrs hur hws_sv hne_py_ny hpy_notu hny_notu hpy_out hny_out
  have hur_ws : H.Adj (C.f (nextIdx r)) (C.f w_s) := by
    by_contra hno_ur_ws
    have hur_ne_us : nextIdx r ≠ nextIdx s := fun h => hrs (nextIdx_injective hℓ h)
    have hpy_arc : cycDist (nextIdx r) (prevIdx y_r) < cycDist (nextIdx r) (nextIdx s) := by
      obtain ⟨_, _, _, _, _, _, _⟩ := bmsv5_seg_coords C hne hr hs hrs hxr hus
      rw [← h_gap]; omega
    have hws_arc : cycDist (nextIdx s) w_s < cycDist (nextIdx s) (nextIdx r) := by
      have h1 := (segStart_iff_between A_idx hne hA2 hs).mp ⟨hws_notA, hws_seg⟩
      have h2 := nextA_min A_idx hA2 hr hrs
      have h3 : cycDist s (nextIdx s) = 1 := by
        have := cycDist_nextIdx_right hℓ s s (nextIdx_ne_self hℓ s); rwa [cycDist_self] at this
      have h4 := cycDist_add_of_le s (nextIdx s) w_s (by omega)
      have hr_pos : 0 < cycDist s r := by by_contra h0; exact hrs.symm ((cycDist_eq_zero_iff s r).mp (by omega))
      have h5 := cycDist_add_of_le s (nextIdx s) r (by omega)
      have h6 := cycDist_nextIdx_right hℓ (nextIdx s) r hur_ne_us
      omega
    have hpy_out : prevIdx y_r ∉ BSet H C (nextIdx r) (nextIdx s) := by
      rw [mem_BSet_arc1 C hur_ne_us hpy_arc]; push Not
      rw [nextIdx_prevIdx hℓ y_r]; exact ⟨hno_ur_yr, hno_us_py⟩
    have hws_out : w_s ∉ BSet H C (nextIdx r) (nextIdx s) := by
      rw [mem_BSet_arc2 C hur_ne_us hws_arc]; push Not
      rw [hws_next]; exact ⟨hno_ur_ws, hno_us_s'⟩
    have hne_py_ws : prevIdx y_r ≠ w_s := fun h => hrs (by rw [← hpy_seg, h, hws_seg])
    have hpy_notu : ∀ i ∈ A_idx, i ≠ r → i ≠ s → prevIdx y_r ≠ nextIdx i := by
      intro i hi hir _ hEq
      have := segStart_nextIdx_of_mem hℓ A_idx hne hi (hA_no_consec i hi)
      rw [← hEq, hpy_seg] at this; exact hir this.symm
    have hws_notu : ∀ i ∈ A_idx, i ≠ r → i ≠ s → w_s ≠ nextIdx i := by
      intro i hi _ his hEq
      have := segStart_nextIdx_of_mem hℓ A_idx hne hi (hA_no_consec i hi)
      rw [← hEq, hws_seg] at this; exact his this.symm
    exact bmsv5_obs7 H C hmax hsigma3 hKne hK_out hK_closed hne hA_def hA_no_consec hall2
      hr hs hrs hur hus hne_py_ws hpy_notu hws_notu hpy_out hws_out
  have hno_xr_ws : ¬ H.Adj (C.f x_r) (C.f w_s) := fun hadj =>
    bmsv5_obs89_reachOut C hmax hK_out hK_closed hA_def (hall2 s hs s' hs'_mem hs'_ne.symm) hyr_notA
      (by omega) (by omega) (by omega) (by omega) (by omega) hreach hadj.symm
  have hno_xr_s' : ¬ H.Adj (C.f x_r) (C.f s') := by
    intro hadj
    obtain ⟨Q, hQnd, hQch, hQout, hQlink⟩ := ReachOut.symm hreach
    have hQdisjK : ∀ z ∈ Q, z ∉ K := reachOut_disj_K hK_closed hA_def hyr_notA hQch hQout
      (fun q0 qs h => by subst h; exact hQlink.1)
    obtain ⟨P, hneP, hPlen, hPnd, hPch, hPK, hPhd, hPlt⟩ := hall2 r hr s hs hrs
    have hle_s'r : cycDist s' r ≤ cycDist s' x_r := by
      have hmin_s : cycDist s s' ≤ cycDist s r := nextA_min A_idx hA2 hr hrs
      have hadd_s := cycDist_add_of_le s s' r hmin_s
      have hsym_ss' := cycDist_add_symm s s' hs'_ne.symm
      have hlt_sr := cycDist_lt (by omega : 0 < ℓ) s r
      have hle_rs : cycDist s' r ≤ cycDist s' s := by omega
      have h1 := (segStart_iff_between A_idx hne hA2 hr).mp ⟨hxr.1, hxr.2.1⟩
      have h2 := nextA_min A_idx hA2 hs hrs.symm
      have hadd_rs := cycDist_add_of_le s' r s hle_rs
      have hlt_l := cycDist_lt (by omega : 0 < ℓ) s' s
      by_contra hgt
      have h3 := cycDist_add_of_le s' x_r r (by omega)
      have hsym_rx := cycDist_add_symm r x_r (fun h => hxr.1 (h.symm ▸ hr))
      omega
    have hd_ur : cycDist s' (nextIdx r) = cycDist s' r + 1 :=
      cycDist_nextIdx_right hℓ s' r (fun h => hA_no_consec r hr (h ▸ hs'_mem))
    have hxr_ne_r : x_r ≠ r := fun h => hxr.1 (h ▸ hr)
    have hle_ur_xr : cycDist s' (nextIdx r) ≤ cycDist s' x_r := by
      have hne_d : cycDist s' r ≠ cycDist s' x_r := fun h => hxr_ne_r.symm (cycDist_eq_of_eq_mod h)
      omega
    let a1 := arcRev C s y_r
    let a2 := arcFwd C (nextIdx s) w_s
    let a3 := arcFwd C (nextIdx r) x_r
    let a4 := arcFwd C s' r
    have hne1 : a1 ≠ [] := by intro h; have := congrArg List.length h; simp [a1, arcRev_length] at this
    have hne2 : a2 ≠ [] := by intro h; have := congrArg List.length h; simp [a2, arcFwd_length] at this
    have hne3 : a3 ≠ [] := by intro h; have := congrArg List.length h; simp [a3, arcFwd_length] at this
    have hne4 : a4 ≠ [] := by intro h; have := congrArg List.length h; simp [a4, arcFwd_length] at this
    have ht1 := cycDist_add_of_le s' y_r s (by omega)
    have ht2 := cycDist_add_of_le s' (nextIdx s) w_s (by omega)
    have ht3 := cycDist_add_of_le s' (nextIdx r) x_r hle_ur_xr
    let L : List W := P ++ a1 ++ Q ++ a2 ++ a3 ++ a4
    have hlenL : L.length = P.length + Q.length + (ℓ - 1) := by
      simp only [L, a1, a2, a3, a4, List.length_append, arcFwd_length, arcRev_length]; omega
    have hneL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL; omega
    have hndL : L.Nodup := by
      have heq : L = ([P, a1, Q, a2, a3, a4]).flatten := by simp [L, List.append_assoc]
      rw [heq]
      apply nodup_concat_of_pairwise_disj
      · intro B hB; simp at hB
        rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hPnd
        · exact arcRev_nodup C _ _
        · exact hQnd
        · exact arcFwd_nodup C _ _
        · exact arcFwd_nodup C _ _
        · exact arcFwd_nodup C _ _
      · have hd0 : cycDist s' s' = 0 := cycDist_self _
        have hi1 := arcRev_in_interval C (base := s') (p := y_r) (q := s) (by omega)
        have hi2 := arcFwd_in_interval C (base := s') (p := nextIdx s) (q := w_s) (by omega)
        have hi3 := arcFwd_in_interval C (base := s') (p := nextIdx r) (q := x_r) hle_ur_xr
        have hi4 := arcFwd_in_interval C (base := s') (p := s') (q := r) (by rw [hd0]; exact Nat.zero_le _)
        have hPQ : List.Disjoint P Q := fun z hzP hzQ => hQdisjK z hzQ (hPK z hzP)
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, List.Pairwise.nil, and_true]
        exact ⟨⟨list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcRev_verts C _ _ hz),
                hPQ,
                list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcFwd_verts C _ _ hz),
                list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcFwd_verts C _ _ hz),
                list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcFwd_verts C _ _ hz)⟩,
               ⟨(list_disjoint_of_out C hQout (fun z hz => mem_arcRev_verts C _ _ hz)).symm,
                disj_of_cycDist_intervals C hi1 hi2 (by omega),
                disj_of_cycDist_intervals C hi1 hi3 (by omega),
                disj_of_cycDist_intervals C hi1 hi4 (by omega)⟩,
               ⟨list_disjoint_of_out C hQout (fun z hz => mem_arcFwd_verts C _ _ hz),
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
        exact isChain_append_of_adj hc1 (arcFwd_isChain C _ _)
          (List.append_ne_nil_of_right_ne_nil _ hne1) hne2
          (by rw [List.getLast_append_of_ne_nil _ hne1]; simp only [a1, a2, arcRev_getLast, arcFwd_head]; exact hQlink)
      | cons q0 qs =>
        have hneQ : q0 :: qs ≠ [] := List.cons_ne_nil _ _
        have hc1q : (P ++ a1 ++ (q0 :: qs)).IsChain H.Adj :=
          isChain_append_of_adj hc1 hQch (List.append_ne_nil_of_right_ne_nil _ hne1) hneQ
            (by rw [List.getLast_append_of_ne_nil _ hne1]; simp only [a1, arcRev_getLast, List.head_cons]; exact hQlink.1)
        exact isChain_append_of_adj hc1q (arcFwd_isChain C _ _)
          (List.append_ne_nil_of_right_ne_nil _ hneQ) hne2
          (by rw [List.getLast_append_of_ne_nil _ hneQ]; simp only [a2, arcFwd_head]; exact hQlink.2)
    have hc3 : (P ++ a1 ++ Q ++ a2 ++ a3).IsChain H.Adj :=
      isChain_append_of_adj hc2 (arcFwd_isChain C _ _)
        (List.append_ne_nil_of_right_ne_nil _ hne2) hne3
        (by rw [List.getLast_append_of_ne_nil _ hne2]; simp only [a2, a3, arcFwd_getLast, arcFwd_head]; exact hur_ws.symm)
    have hcL : L.IsChain H.Adj :=
      isChain_append_of_adj hc3 (arcFwd_isChain C _ _)
        (List.append_ne_nil_of_right_ne_nil _ hne3) hne4
        (by rw [List.getLast_append_of_ne_nil _ hne3]; simp only [a3, a4, arcFwd_getLast, arcFwd_head]; exact hadj)
    have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
      have hlast : L.getLast hneL = C.f r := by
        dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hne4]; exact arcFwd_getLast C _ _
      have hhead : L.head hneL = P.head hneP :=
        head_of_eq_append hneL hneP (R := a1 ++ (Q ++ (a2 ++ (a3 ++ a4)))) (by simp only [L, List.append_assoc])
      rw [hlast, hhead]; exact hPhd
    exact (hmax L.length (by omega)).false (CycleVec.ofList L (by omega) hndL hcL hwrapL)
  have hno_us_ns' : ¬ H.Adj (C.f (nextIdx s)) (C.f (nextIdx s')) :=
    bmsv5_obs1_no_adj C hmax hK_out hne (by omega) hs hs'_mem hs'_ne.symm
      (hall2 s hs s' hs'_mem hs'_ne.symm) hus
      (isSegVertex_nextIdx C A_idx hne hs'_mem (hA_no_consec s' hs'_mem))
  have hxr_ne_us : x_r ≠ nextIdx s := fun h => hrs (by
    have := segStart_nextIdx_of_mem hℓ A_idx hne hs (hA_no_consec s hs)
    rw [← h, hxr.2.1] at this; exact this)
  have hws_arc2 : cycDist (nextIdx s) w_s < cycDist (nextIdx s) x_r := by
    have h1 := (segStart_iff_between A_idx hne hA2 hs).mp ⟨hws_notA, hws_seg⟩
    change 0 < cycDist s w_s ∧ cycDist s w_s < cycDist s s' at h1
    have h3 : cycDist s (nextIdx s) = 1 := by
      have := cycDist_nextIdx_right hℓ s s (nextIdx_ne_self hℓ s); rwa [cycDist_self] at this
    have h4 := cycDist_add_of_le s (nextIdx s) w_s (by omega)
    have hxr_gt : cycDist s s' < cycDist s x_r := by
      by_contra hle
      have hpos : 0 < cycDist s x_r := by by_contra h0; exact hxr.1 (((cycDist_eq_zero_iff s x_r).mp (by omega)).symm ▸ hs)
      have hlt : cycDist s x_r < cycDist s s' := lt_of_le_of_ne (by omega) (fun h => hxr.1 ((cycDist_eq_of_eq_mod h) ▸ hs'_mem))
      have hseg := (segStart_iff_between A_idx hne hA2 hs).mpr ⟨hpos, hlt⟩
      exact hrs (hxr.2.1.symm.trans hseg.2)
    have h5 := cycDist_add_of_le s (nextIdx s) x_r (by omega)
    omega
  have hs'_arc2 : cycDist (nextIdx s) s' < cycDist (nextIdx s) x_r := by
    have hd_s' := cycDist_nextIdx_right hℓ (nextIdx s) w_s (by rw [hws_next]; exact fun h => hA_no_consec s hs (h ▸ hs'_mem))
    rw [hws_next] at hd_s'
    have hne' : cycDist (nextIdx s) w_s + 1 ≠ cycDist (nextIdx s) x_r := fun h =>
      hxr.1 ((cycDist_eq_of_eq_mod (hd_s'.trans h)).symm ▸ hs'_mem)
    omega
  have hws_out : w_s ∉ BSet H C x_r (nextIdx s) := by
    rw [mem_BSet_arc2 C hxr_ne_us hws_arc2]; push Not; rw [hws_next]; exact ⟨hno_xr_ws, hno_us_s'⟩
  have hs'_out : s' ∉ BSet H C x_r (nextIdx s) := by
    rw [mem_BSet_arc2 C hxr_ne_us hs'_arc2]; push Not; exact ⟨hno_xr_s', hno_us_ns'⟩
  have hws_notu : ∀ i ∈ A_idx, i ≠ r → i ≠ s → w_s ≠ nextIdx i := by
    intro i hi _ his hEq
    have := segStart_nextIdx_of_mem hℓ A_idx hne hi (hA_no_consec i hi)
    rw [← hEq, hws_seg] at this; exact his this.symm
  have hs'_notu : ∀ i ∈ A_idx, i ≠ r → i ≠ s → s' ≠ nextIdx i := fun i hi _ _ hEq =>
    hA_no_consec i hi (hEq ▸ hs'_mem)
  exact bmsv5_obs7 H C hmax hsigma3 hKne hK_out hK_closed hne hA_def hA_no_consec hall2
    hr hs hrs hxr hus (fun (h : w_s = s') => hws_notA (h ▸ hs'_mem)) hws_notu hs'_notu hws_out hs'_out

/-- **BMSV Theorem 5, Case 2.2.1** (L782–817) -/
lemma bmsv5_case2_2_1_false (H : SimpleGraph W) [DecidableRel H.Adj]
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
    (hno_us_s' : ¬ H.Adj (C.f (nextIdx s)) (C.f (nextA A_idx hA2 s))) : False := by
  have hℓ := C.hm
  let s' := nextA A_idx hA2 s
  let w_s := prevIdx s'
  let pw_s := prevIdx w_s
  have hs'_mem : s' ∈ A_idx := nextA_mem A_idx hA2 s
  have hs'_ne : s' ≠ s := nextA_ne A_idx hA2 s
  obtain ⟨hws_notA, hws_seg, hws_next, hws_ne_us, hpws_notA, hpws_seg⟩ :=
    segEnd_props hℓ A_idx hne hA2 hA_no_consec hA_gap2 hs
  change w_s ∉ A_idx at hws_notA
  change segStart A_idx hne w_s = s at hws_seg
  change nextIdx w_s = s' at hws_next
  change w_s ≠ nextIdx s at hws_ne_us
  change pw_s ∉ A_idx at hpws_notA
  change segStart A_idx hne pw_s = s at hpws_seg
  have hus := isSegVertex_nextIdx C A_idx hne hs (hA_no_consec s hs)
  have ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩ :
      cycDist s' x_r + 1 = cycDist s' y_r ∧
      cycDist s' y_r + 1 = cycDist s' (nextIdx y_r) ∧
      cycDist s' (nextIdx y_r) ≤ cycDist s' s ∧
      cycDist s' s + 1 = cycDist s' (nextIdx s) ∧
      cycDist s' (nextIdx s) ≤ cycDist s' pw_s ∧
      cycDist s' pw_s + 1 = cycDist s' w_s ∧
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
    have h_r_na_le : cycDist r (nextA A_idx hA2 r) ≤ cycDist r s := nextA_min A_idx hA2 hs hrs.symm
    have hadd_r_s := cycDist_add_of_le s' r s hle_rs
    have hadd_r_yr := cycDist_add_of_le s' r y_r (by
      have hlt_l := cycDist_lt (by omega : 0 < ℓ) s' s
      by_contra hgt
      have h2 := cycDist_add_of_le s' y_r r (by omega)
      have hsym_ry := cycDist_add_symm r y_r (fun h => hyr_notA (h.symm ▸ hr))
      omega)
    have hyr_ne_s' : y_r ≠ s' := fun h => hyr_notA (h ▸ hs'_mem)
    have hny_ne_s' : nextIdx y_r ≠ s' := fun h => by
      have : y_r = w_s := nextIdx_injective hℓ (h.trans hws_next.symm)
      exact hrs (hyr_seg.symm.trans (this ▸ hws_seg))
    have h1 := cycDist_nextIdx_right hℓ s' x_r (by rw [hxy]; exact hyr_ne_s')
    rw [hxy] at h1
    have h2 := cycDist_nextIdx_right hℓ s' y_r hny_ne_s'
    have h3 := cycDist_nextIdx_right hℓ s' s (fun h => hA_no_consec s hs (h ▸ hs'_mem))
    have h4 := cycDist_nextIdx_right hℓ s' pw_s (by rw [nextIdx_prevIdx hℓ w_s]; exact fun h => hws_notA (h ▸ hs'_mem))
    rw [nextIdx_prevIdx hℓ w_s] at h4
    have hlt_us_w : cycDist s' (nextIdx s) < cycDist s' w_s := by
      have hlt_w := cycDist_lt (by omega : 0 < ℓ) s' (nextIdx s)
      have hne_d : cycDist s' (nextIdx s) ≠ cycDist s' w_s := fun h => hws_ne_us.symm (cycDist_eq_of_eq_mod h)
      omega
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, hd_s'w⟩
  have hno_xr_ws : ¬ H.Adj (C.f x_r) (C.f w_s) := fun hadj =>
    bmsv5_obs89_reachOut C hmax hK_out hK_closed hA_def (hall2 s hs s' hs'_mem hs'_ne.symm) hyr_notA
      (by omega) (by omega) (by omega) (by omega) (by omega) hreach hadj.symm
  have hno_xr_pws : ¬ H.Adj (C.f x_r) (C.f pw_s) := fun hadj =>
    bmsv5_obs89_reachOut C hmax hK_out hK_closed hA_def (hall2 s hs s' hs'_mem hs'_ne.symm) hyr_notA
      (by omega) (by omega) (by omega) (by omega) (by omega) hreach hadj.symm
  have hxr_ne_us : x_r ≠ nextIdx s := fun h => hrs (by
    have := segStart_nextIdx_of_mem hℓ A_idx hne hs (hA_no_consec s hs)
    rw [← h, hxr.2.1] at this; exact this)
  have hws_arc2 : cycDist (nextIdx s) w_s < cycDist (nextIdx s) x_r := by
    have h1 := (segStart_iff_between A_idx hne hA2 hs).mp ⟨hws_notA, hws_seg⟩
    change 0 < cycDist s w_s ∧ cycDist s w_s < cycDist s s' at h1
    have h3 : cycDist s (nextIdx s) = 1 := by
      have := cycDist_nextIdx_right hℓ s s (nextIdx_ne_self hℓ s); rwa [cycDist_self] at this
    have h4 := cycDist_add_of_le s (nextIdx s) w_s (by omega)
    have hxr_gt : cycDist s s' < cycDist s x_r := by
      by_contra hle
      have hpos : 0 < cycDist s x_r := by by_contra h0; exact hxr.1 (((cycDist_eq_zero_iff s x_r).mp (by omega)).symm ▸ hs)
      have hlt : cycDist s x_r < cycDist s s' := lt_of_le_of_ne (by omega) (fun h => hxr.1 ((cycDist_eq_of_eq_mod h) ▸ hs'_mem))
      exact hrs (hxr.2.1.symm.trans ((segStart_iff_between A_idx hne hA2 hs).mpr ⟨hpos, hlt⟩).2)
    have h5 := cycDist_add_of_le s (nextIdx s) x_r (by omega)
    omega
  have hpws_arc2 : cycDist (nextIdx s) pw_s < cycDist (nextIdx s) x_r := by
    have h1 := cycDist_nextIdx_right hℓ (nextIdx s) pw_s (by rw [nextIdx_prevIdx hℓ w_s]; exact hws_ne_us)
    rw [nextIdx_prevIdx hℓ w_s] at h1; omega
  have hws_out : w_s ∉ BSet H C x_r (nextIdx s) := by
    rw [mem_BSet_arc2 C hxr_ne_us hws_arc2]; push Not; rw [hws_next]; exact ⟨hno_xr_ws, hno_us_s'⟩
  have hws_notu : ∀ i ∈ A_idx, i ≠ r → i ≠ s → w_s ≠ nextIdx i := by
    intro i hi _ his hEq
    have := segStart_nextIdx_of_mem hℓ A_idx hne hi (hA_no_consec i hi)
    rw [← hEq, hws_seg] at this; exact his this.symm
  have hpws_notu : ∀ i ∈ A_idx, i ≠ r → i ≠ s → pw_s ≠ nextIdx i := by
    intro i hi _ his hEq
    have := segStart_nextIdx_of_mem hℓ A_idx hne hi (hA_no_consec i hi)
    rw [← hEq, hpws_seg] at this; exact his this.symm
  have hus_ws : H.Adj (C.f (nextIdx s)) (C.f w_s) := by
    by_contra hno
    have hpws_out : pw_s ∉ BSet H C x_r (nextIdx s) := by
      rw [mem_BSet_arc2 C hxr_ne_us hpws_arc2]; push Not
      rw [nextIdx_prevIdx hℓ w_s]; exact ⟨hno_xr_pws, hno⟩
    exact bmsv5_obs7 H C hmax hsigma3 hKne hK_out hK_closed hne hA_def hA_no_consec hall2
      hr hs hrs hxr hus (by rw [← nextIdx_prevIdx hℓ w_s]; exact (nextIdx_ne_self hℓ pw_s).symm)
      hpws_notu hws_notu hpws_out hws_out
  have hpws_sv : IsSegVertex H C A_idx hne s pw_s := ⟨hpws_notA, hpws_seg, by rw [nextIdx_prevIdx hℓ w_s]; exact hus_ws⟩
  have hno_xr_ny : ¬ H.Adj (C.f x_r) (C.f (nextIdx y_r)) :=
    bmsv5_obs3_reachOut_yr C hmax hK_out hK_closed hne hA_def hA_no_consec hr hs hrs
      (hall2 r hr s hs hrs) hxr hxy hyr_notA hreach
  have hno_xr_nny : ¬ H.Adj (C.f x_r) (C.f (nextIdx (nextIdx y_r))) :=
    bmsv5_obs4_reachOut_yr C hmax hK_out hK_closed hne hA_def hA_no_consec hall2
      hr hs hrs hxr hxy hyr_notA hreach
  have hny_arc1 : cycDist x_r (nextIdx y_r) < cycDist x_r (nextIdx s) := by
    exact (cycDist_arc1_iff_base s' x_r (nextIdx s) (nextIdx y_r) (by omega)).mpr ⟨by omega, by omega⟩
  have hny_notu : ∀ i ∈ A_idx, i ≠ r → i ≠ s → nextIdx y_r ≠ nextIdx i := by
    intro i hi hir _ hEq
    by_cases hnyA : nextIdx y_r ∈ A_idx
    · exact hA_no_consec i hi (hEq ▸ hnyA)
    · have := segStart_nextIdx_of_notMem hℓ A_idx hne y_r hnyA
      rw [hyr_seg, hEq, segStart_nextIdx_of_mem hℓ A_idx hne hi (hA_no_consec i hi)] at this
      exact hir this
  have hus_ny : H.Adj (C.f (nextIdx s)) (C.f (nextIdx y_r)) := by
    by_contra hno
    have hny_out : nextIdx y_r ∉ BSet H C x_r (nextIdx s) := by
      rw [mem_BSet_arc1 C hxr_ne_us hny_arc1]; push Not; exact ⟨hno_xr_nny, hno⟩
    have hne_ny_ws : nextIdx y_r ≠ w_s := fun h => by
      have : cycDist s' (nextIdx y_r) = cycDist s' w_s := congrArg _ h; omega
    exact bmsv5_obs7 H C hmax hsigma3 hKne hK_out hK_closed hne hA_def hA_no_consec hall2
      hr hs hrs hxr hus hne_ny_ws hny_notu hws_notu hny_out hws_out
  have hno_pws_yr : ¬ H.Adj (C.f pw_s) (C.f y_r) := fun hadj =>
    bmsv5_obs89_splice C hmax hK_out (hall2 s hs s' hs'_mem hs'_ne.symm)
      (by omega) (by omega) (by omega) (by omega) (by omega) hus_ny hadj
  have hno_pws_ny : ¬ H.Adj (C.f pw_s) (C.f (nextIdx y_r)) := fun hadj =>
    bmsv5_obs10_reachOut C hmax hK_out hK_closed hA_def (hall2 s hs s' hs'_mem hs'_ne.symm) hyr_notA
      (by omega) (by omega) (by omega) (by omega) (by omega) hreach hadj
  have hxr_ne_pws : x_r ≠ pw_s := fun h => hrs (by rw [← hxr.2.1, h, hpws_seg])
  have hy_arc1_p : cycDist x_r y_r < cycDist x_r pw_s :=
    (cycDist_arc1_iff_base s' x_r pw_s y_r (by omega)).mpr ⟨by omega, by omega⟩
  have hny_arc1_p : cycDist x_r (nextIdx y_r) < cycDist x_r pw_s :=
    (cycDist_arc1_iff_base s' x_r pw_s (nextIdx y_r) (by omega)).mpr ⟨by omega, by omega⟩
  have hy_out : y_r ∉ BSet H C x_r pw_s := by
    rw [mem_BSet_arc1 C hxr_ne_pws hy_arc1_p]; push Not; exact ⟨hno_xr_ny, hno_pws_yr⟩
  have hny_out : nextIdx y_r ∉ BSet H C x_r pw_s := by
    rw [mem_BSet_arc1 C hxr_ne_pws hny_arc1_p]; push Not; exact ⟨hno_xr_nny, hno_pws_ny⟩
  have hy_notu : ∀ i ∈ A_idx, i ≠ r → i ≠ s → y_r ≠ nextIdx i := by
    intro i hi hir _ hEq
    have := segStart_nextIdx_of_mem hℓ A_idx hne hi (hA_no_consec i hi)
    rw [← hEq, hyr_seg] at this; exact hir this.symm
  exact bmsv5_obs7 H C hmax hsigma3 hKne hK_out hK_closed hne hA_def hA_no_consec hall2
    hr hs hrs hxr hpws_sv (nextIdx_ne_self hℓ y_r).symm hy_notu hny_notu hy_out hny_out

end BMSV5Case2Prep

end WOWII190
