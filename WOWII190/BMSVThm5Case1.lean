import WOWII190.BMSVThm5Part2

namespace WOWII190

open SimpleGraph Finset Classical

variable {W : Type*} [Fintype W] [DecidableEq W]

section BMSV5Case1

omit [Fintype W] [DecidableEq W] in
lemma cycDist_left_inj {ℓ : ℕ} {a b c : Fin ℓ} (h : cycDist a c = cycDist b c) : a = b := by
  by_cases hab : a = b
  · exact hab
  · exfalso
    by_cases h1 : a = c
    · subst h1; rw [cycDist_self] at h; exact hab ((cycDist_eq_zero_iff b a).mp h.symm).symm
    · by_cases h2 : b = c
      · subst h2; rw [cycDist_self] at h; exact hab ((cycDist_eq_zero_iff a b).mp h)
      · have s1 := cycDist_add_symm a c h1
        have s2 := cycDist_add_symm b c h2
        exact hab (cycDist_eq_of_eq_mod (by omega : cycDist c a = cycDist c b))

omit [Fintype W] [DecidableEq W] in
/-- If `nextIdx y ∉ A_idx`, then `segStart A_idx hne (nextIdx y) = segStart A_idx hne y`. -/
lemma segStart_nextIdx_of_notMem {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (A_idx : Finset (Fin ℓ))
    (hne : A_idx.Nonempty) (y : Fin ℓ) (hny : nextIdx y ∉ A_idx) :
    segStart A_idx hne (nextIdx y) = segStart A_idx hne y := by
  have hs : segStart A_idx hne y ∈ A_idx := segStart_mem A_idx hne y
  have ht : segStart A_idx hne (nextIdx y) ∈ A_idx := segStart_mem A_idx hne (nextIdx y)
  have hs_ne : nextIdx y ≠ segStart A_idx hne y := fun h => hny (h ▸ hs)
  have ht_ne : nextIdx y ≠ segStart A_idx hne (nextIdx y) := fun h => hny (h ▸ ht)
  have h1 := cycDist_nextIdx_right hℓ (segStart A_idx hne y) y hs_ne
  have h2 := cycDist_nextIdx_right hℓ (segStart A_idx hne (nextIdx y)) y ht_ne
  have hmin1 := segStart_min A_idx hne y (segStart A_idx hne (nextIdx y)) ht
  have hmin2 := segStart_min A_idx hne (nextIdx y) (segStart A_idx hne y) hs
  exact cycDist_left_inj (c := y) (by omega)

omit [Fintype W] [DecidableEq W] in
private lemma getLast_of_eq {α : Type*} {L₁ L₂ : List α} (h1 : L₁ ≠ []) (h2 : L₂ ≠ [])
    (heq : L₁ = L₂) : L₁.getLast h1 = L₂.getLast h2 := by
  subst heq; rfl

/-- `ReachOut H C x y` (`y ∈ N'(x)` in BMSV L644–650): there is a `(C.f x, C.f y)`-path of length ≥ 1
with all internal vertices outside `C.verts`. -/
def ReachOut {W' : Type*} [DecidableEq W'] (H : SimpleGraph W') {ℓ : ℕ} (C : CycleVec H ℓ) (x y : Fin ℓ) : Prop :=
  ∃ Q : List W', Q.Nodup ∧ Q.IsChain H.Adj ∧ (∀ z ∈ Q, z ∉ C.verts) ∧
    match Q with
    | [] => H.Adj (C.f x) (C.f y)
    | q :: qs => H.Adj (C.f x) q ∧ H.Adj ((q :: qs).getLast (List.cons_ne_nil q qs)) (C.f y)

omit [Fintype W] in
lemma ReachOut.of_adj {H : SimpleGraph W} {ℓ : ℕ} {C : CycleVec H ℓ} {x y : Fin ℓ}
    (h : H.Adj (C.f x) (C.f y)) : ReachOut H C x y :=
  ⟨[], List.nodup_nil, List.isChain_nil, fun _ hz => (List.not_mem_nil hz).elim, h⟩

omit [Fintype W] in
lemma ReachOut.symm {H : SimpleGraph W} {ℓ : ℕ} {C : CycleVec H ℓ} {x y : Fin ℓ}
    (h : ReachOut H C x y) : ReachOut H C y x := by
  obtain ⟨Q, hnd, hch, hout, hlink⟩ := h
  cases Q with
  | nil => exact ReachOut.of_adj hlink.symm
  | cons q qs =>
    have hne : (q :: qs).reverse ≠ [] := by simp
    cases hrev : (q :: qs).reverse with
    | nil => exact False.elim (hne hrev)
    | cons r rs =>
      refine ⟨r :: rs, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← hrev]; exact List.nodup_reverse.mpr hnd
      · rw [← hrev]; exact List.isChain_reverse.mpr (hch.imp (fun _ _ h => h.symm))
      · intro z hz; rw [← hrev, List.mem_reverse] at hz; exact hout z hz
      · have hhd : r = (q :: qs).getLast (List.cons_ne_nil q qs) := by
          have := List.head_reverse (l := q :: qs) hne
          simp only [hrev, List.head_cons] at this; exact this
        rw [hhd]; exact hlink.2.symm
      · have hlt : (r :: rs).getLast (List.cons_ne_nil r rs) = q := by
          have := List.getLast_reverse (l := q :: qs) hne
          simp only [hrev, List.head_cons] at this; exact this
        rw [hlt]; exact hlink.1.symm

omit [Fintype W] in
lemma chain_mem_K_of_head_or_mem {H : SimpleGraph W} {ℓ : ℕ} {C : CycleVec H ℓ}
    {K : Finset W} (hK_closed : ∀ x ∈ K, ∀ y, H.Adj x y → y ∉ C.verts → y ∈ K)
    {Q : List W} (hch : Q.IsChain H.Adj) (hout : ∀ z ∈ Q, z ∉ C.verts)
    {z : W} (hzQ : z ∈ Q) (hzK : z ∈ K) : ∀ w ∈ Q, w ∈ K := by
  induction Q generalizing z with
  | nil => cases hzQ
  | cons a as ih =>
    cases as with
    | nil =>
      intro w hw
      rw [List.mem_singleton.mp hw, ← List.mem_singleton.mp hzQ]; exact hzK
    | cons b bs =>
      have hab : H.Adj a b := (List.isChain_cons_cons.mp hch).1
      have hch' : (b :: bs).IsChain H.Adj := (List.isChain_cons_cons.mp hch).2
      have hout' : ∀ u ∈ b :: bs, u ∉ C.verts := fun u hu => hout u (List.mem_cons_of_mem a hu)
      have ha_out : a ∉ C.verts := hout a List.mem_cons_self
      have hb_out : b ∉ C.verts := hout b (List.mem_cons_of_mem a List.mem_cons_self)
      rcases List.mem_cons.mp hzQ with rfl | hz'
      · have hbK : b ∈ K := hK_closed z hzK b hab hb_out
        have hall := ih hch' hout' List.mem_cons_self hbK
        intro w hw; rcases List.mem_cons.mp hw with rfl | hw'; exact hzK; exact hall w hw'
      · have hall := ih hch' hout' hz' hzK
        have hbK : b ∈ K := hall b List.mem_cons_self
        have haK : a ∈ K := hK_closed b hbK a hab.symm ha_out
        intro w hw; rcases List.mem_cons.mp hw with rfl | hw'; exact haK; exact hall w hw'

omit [Fintype W] in
lemma reachOut_disj_K {H : SimpleGraph W} {ℓ : ℕ} {C : CycleVec H ℓ}
    {K : Finset W} (hK_closed : ∀ x ∈ K, ∀ y, H.Adj x y → y ∉ C.verts → y ∈ K)
    {A_idx : Finset (Fin ℓ)} (hA_def : ∀ i : Fin ℓ, i ∈ A_idx ↔ ∃ h ∈ K, H.Adj h (C.f i))
    {x : Fin ℓ} (hx : x ∉ A_idx)
    {Q : List W} (hch : Q.IsChain H.Adj) (hout : ∀ z ∈ Q, z ∉ C.verts)
    (hhead : ∀ q qs, Q = q :: qs → H.Adj (C.f x) q) :
    ∀ z ∈ Q, z ∉ K := by
  intro z hzQ hzK
  cases Q with
  | nil => cases hzQ
  | cons q qs =>
    have hqK : q ∈ K := chain_mem_K_of_head_or_mem hK_closed hch hout hzQ hzK q List.mem_cons_self
    exact hx ((hA_def x).mpr ⟨q, hqK, (hhead q qs rfl).symm⟩)

omit [Fintype W] in
lemma bmsv5_obs1_not_reachOut {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ)
    (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    {K : Finset W} (hK_out : ∀ z ∈ K, z ∉ C.verts)
    (hK_closed : ∀ x ∈ K, ∀ y, H.Adj x y → y ∉ C.verts → y ∈ K)
    {A_idx : Finset (Fin ℓ)} (hne : A_idx.Nonempty)
    (hA_def : ∀ i : Fin ℓ, i ∈ A_idx ↔ ∃ h ∈ K, H.Adj h (C.f i))
    {r s x_r x_s : Fin ℓ} {m : ℕ} (hm : 1 ≤ m)
    (hr : r ∈ A_idx) (hs : s ∈ A_idx) (hrs : r ≠ s)
    (hP : HasKPath H C K m r s)
    (hxr : IsSegVertex H C A_idx hne r x_r) (hxs : IsSegVertex H C A_idx hne s x_s) :
    ¬ ReachOut H C x_r x_s := by
  rintro ⟨Q, hnd, hch, hout, hlink⟩
  have hdisjK : ∀ z ∈ Q, z ∉ K := reachOut_disj_K hK_closed hA_def hxr.1 hch hout
    (fun q qs h => by subst h; exact hlink.1)
  cases Q with
  | nil => exact bmsv5_obs1_no_path C hmax hK_out hne hm hr hs hrs hP hxr hxs [] hnd hch hout hdisjK hlink
  | cons q qs => exact bmsv5_obs1_no_path C hmax hK_out hne hm hr hs hrs hP hxr hxs (q :: qs) hnd hch hout hdisjK hlink

omit [Fintype W] in
lemma bmsv5_obs4_reachOut {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ)
    (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    {K : Finset W} (hK_out : ∀ z ∈ K, z ∉ C.verts)
    (hK_closed : ∀ x ∈ K, ∀ y, H.Adj x y → y ∉ C.verts → y ∈ K)
    {A_idx : Finset (Fin ℓ)} (hne : A_idx.Nonempty)
    (hA_def : ∀ i : Fin ℓ, i ∈ A_idx ↔ ∃ h ∈ K, H.Adj h (C.f i))
    (hA_no_consec : ∀ a ∈ A_idx, nextIdx a ∉ A_idx)
    {r s x_r y : Fin ℓ}
    (hr : r ∈ A_idx) (hs : s ∈ A_idx) (hrs : r ≠ s)
    (hP : HasKPath H C K 2 s r)
    (hxr : IsSegVertex H C A_idx hne r x_r)
    (hy_notA : y ∉ A_idx) (hy_seg : segStart A_idx hne y = s)
    (hny_notA : nextIdx y ∉ A_idx)
    (hreach : ReachOut H C x_r y)
    (hus_nny : H.Adj (C.f (nextIdx s)) (C.f (nextIdx (nextIdx y)))) : False := by
  have hℓ := C.hm
  have hny_seg : segStart A_idx hne (nextIdx y) = s := by
    have h1 := segStart_nextIdx_of_notMem hℓ A_idx hne y hny_notA
    rwa [hy_seg] at h1
  have hny_sv : IsSegVertex H C A_idx hne s (nextIdx y) := ⟨hny_notA, hny_seg, hus_nny⟩
  obtain ⟨hd_nny, hle_nny_r, hd_ur, hle_ur_xr, hd_nxr, hle_nxr_s, hd_us_s⟩ :=
    bmsv5_seg_coords C hne hs hr hrs.symm hny_sv hxr
  have hy_ne_us : y ≠ nextIdx s := fun h =>
    bmsv5_obs1_not_reachOut C hmax hK_out hK_closed hne hA_def (by omega) hr hs hrs hP.symm hxr
      (isSegVertex_nextIdx C A_idx hne hs (hA_no_consec s hs)) (h ▸ hreach)
  have hny_ne_us : nextIdx y ≠ nextIdx s := fun h => hy_notA ((nextIdx_injective hℓ h) ▸ hs)
  have hd_ny_eq : cycDist (nextIdx s) (nextIdx y) = cycDist (nextIdx s) y + 1 :=
    cycDist_nextIdx_right hℓ (nextIdx s) y hny_ne_us
  obtain ⟨Q, hQnd, hQch, hQout, hQlink⟩ := ReachOut.symm hreach
  have hQdisjK : ∀ z ∈ Q, z ∉ K := reachOut_disj_K hK_closed hA_def hy_notA hQch hQout
    (fun q qs h => by subst h; exact hQlink.1)
  obtain ⟨P, hneP, hPlen, hPnd, hPch, hPK, hPhd, hPlt⟩ := hP
  let a1 := arcRev C r (nextIdx (nextIdx y))
  let a2 := arcFwd C (nextIdx s) y
  let a3 := arcRev C x_r (nextIdx r)
  let a4 := arcFwd C (nextIdx x_r) s
  have hne1 : a1 ≠ [] := by intro h; have := congrArg List.length h; simp [a1, arcRev_length] at this
  have hne2 : a2 ≠ [] := by intro h; have := congrArg List.length h; simp [a2, arcFwd_length] at this
  have hne3 : a3 ≠ [] := by intro h; have := congrArg List.length h; simp [a3, arcRev_length] at this
  have hne4 : a4 ≠ [] := by intro h; have := congrArg List.length h; simp [a4, arcFwd_length] at this
  have ht1 := cycDist_add_of_le (nextIdx s) (nextIdx (nextIdx y)) r hle_nny_r
  have ht3 := cycDist_add_of_le (nextIdx s) (nextIdx r) x_r hle_ur_xr
  have ht4 := cycDist_add_of_le (nextIdx s) (nextIdx x_r) s hle_nxr_s
  let L : List W := P ++ a1 ++ a2 ++ Q ++ a3 ++ a4
  have hlenL : L.length = P.length + Q.length + (ℓ - 1) := by
    simp only [L, a1, a2, a3, a4, List.length_append, arcFwd_length, arcRev_length]; omega
  have hneL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL; omega
  have hndL : L.Nodup := by
    have heq : L = ([P, a1, a2, Q, a3, a4]).flatten := by simp [L, List.append_assoc]
    rw [heq]
    apply nodup_concat_of_pairwise_disj
    · intro B hB; simp at hB
      rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hPnd
      · exact arcRev_nodup C _ _
      · exact arcFwd_nodup C _ _
      · exact hQnd
      · exact arcRev_nodup C _ _
      · exact arcFwd_nodup C _ _
    · have hd0 : cycDist (nextIdx s) (nextIdx s) = 0 := cycDist_self _
      have hi1 := arcRev_in_interval C (base := nextIdx s) (p := nextIdx (nextIdx y)) (q := r) hle_nny_r
      have hi2 := arcFwd_in_interval C (base := nextIdx s) (p := nextIdx s) (q := y) (by rw [hd0]; exact Nat.zero_le _)
      have hi3 := arcRev_in_interval C (base := nextIdx s) (p := nextIdx r) (q := x_r) hle_ur_xr
      have hi4 := arcFwd_in_interval C (base := nextIdx s) (p := nextIdx x_r) (q := s) hle_nxr_s
      have hPQ : List.Disjoint P Q := fun z hzP hzQ => hQdisjK z hzQ (hPK z hzP)
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true]
      exact ⟨⟨list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcRev_verts C _ _ hz),
              list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcFwd_verts C _ _ hz),
              hPQ,
              list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcRev_verts C _ _ hz),
              list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcFwd_verts C _ _ hz)⟩,
             ⟨disj_of_cycDist_intervals C hi1 hi2 (by omega),
              (list_disjoint_of_out C hQout (fun z hz => mem_arcRev_verts C _ _ hz)).symm,
              disj_of_cycDist_intervals C hi1 hi3 (by omega),
              disj_of_cycDist_intervals C hi1 hi4 (by omega)⟩,
             ⟨(list_disjoint_of_out C hQout (fun z hz => mem_arcFwd_verts C _ _ hz)).symm,
              disj_of_cycDist_intervals C hi2 hi3 (by omega),
              disj_of_cycDist_intervals C hi2 hi4 (by omega)⟩,
             ⟨list_disjoint_of_out C hQout (fun z hz => mem_arcRev_verts C _ _ hz),
              list_disjoint_of_out C hQout (fun z hz => mem_arcFwd_verts C _ _ hz)⟩,
             disj_of_cycDist_intervals C hi3 hi4 (by omega),
             fun _ h => False.elim h⟩
  have hc1 : (P ++ a1).IsChain H.Adj :=
    isChain_append_of_adj hPch (arcRev_isChain C _ _) hneP hne1
      (by simp only [a1, arcRev_head]; exact hPlt)
  have hc2 : (P ++ a1 ++ a2).IsChain H.Adj :=
    isChain_append_of_adj hc1 (arcFwd_isChain C _ _)
      (List.append_ne_nil_of_right_ne_nil _ hne1) hne2
      (by rw [List.getLast_append_of_ne_nil _ hne1]; simp only [a1, a2, arcRev_getLast, arcFwd_head]; exact hus_nny.symm)
  have hc3 : (P ++ a1 ++ a2 ++ Q ++ a3).IsChain H.Adj := by
    cases Q with
    | nil =>
      simp only [List.append_nil]
      exact isChain_append_of_adj hc2 (arcRev_isChain C _ _)
        (List.append_ne_nil_of_right_ne_nil _ hne2) hne3
        (by rw [List.getLast_append_of_ne_nil _ hne2]; simp only [a2, a3, arcFwd_getLast, arcRev_head]; exact hQlink)
    | cons q qs =>
      have hneQ : q :: qs ≠ [] := List.cons_ne_nil _ _
      have hc2q : (P ++ a1 ++ a2 ++ (q :: qs)).IsChain H.Adj :=
        isChain_append_of_adj hc2 hQch (List.append_ne_nil_of_right_ne_nil _ hne2) hneQ
          (by rw [List.getLast_append_of_ne_nil _ hne2]; simp only [a2, arcFwd_getLast, List.head_cons]; exact hQlink.1)
      exact isChain_append_of_adj hc2q (arcRev_isChain C _ _)
        (List.append_ne_nil_of_right_ne_nil _ hneQ) hne3
        (by rw [List.getLast_append_of_ne_nil _ hneQ]; simp only [a3, arcRev_head]; exact hQlink.2)
  have hcL : L.IsChain H.Adj :=
    isChain_append_of_adj hc3 (arcFwd_isChain C _ _)
      (List.append_ne_nil_of_right_ne_nil _ hne3) hne4
      (by rw [List.getLast_append_of_ne_nil _ hne3]; simp only [a3, a4, arcRev_getLast, arcFwd_head]; exact hxr.2.2)
  have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
    have hlast : L.getLast hneL = C.f s := by
      dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hne4]; exact arcFwd_getLast C _ _
    have hhead : L.head hneL = P.head hneP :=
      head_of_eq_append hneL hneP (R := a1 ++ (a2 ++ (Q ++ (a3 ++ a4)))) (by simp only [L, List.append_assoc])
    rw [hlast, hhead]; exact hPhd
  exact (hmax L.length (by omega)).false (CycleVec.ofList L (by omega) hndL hcL hwrapL)

omit [DecidableEq W] in
/-- **Universal 1-Toughness Cut Contradiction** -/
lemma bmsv5_oneTough_of_seeds {H : SimpleGraph W} (htough : IsOneTough H)
    (S : Finset W) (hSne : S.Nonempty)
    (K : Finset W) (hKne : K.Nonempty) (hKS : Disjoint K S)
    (hK_closed_S : ∀ x ∈ K, ∀ y, H.Adj x y → y ∉ S → y ∈ K)
    (seeds : Fin S.card → W)
    (hseeds_notS : ∀ j, seeds j ∉ S)
    (hseeds_notK : ∀ j, seeds j ∉ K)
    (hseeds_sep : ∀ j₁ j₂, j₁ ≠ j₂ →
      ¬ (H.induce {w | w ∉ S}).Reachable ⟨seeds j₁, hseeds_notS j₁⟩ ⟨seeds j₂, hseeds_notS j₂⟩) :
    False := by
  let HS := H.induce {w | w ∉ S}
  let sV : Fin S.card → {w : W // w ∈ ({x | x ∉ S} : Set W)} := fun j => ⟨seeds j, hseeds_notS j⟩
  have hK_no_reach : ∀ (x y : {w : W // w ∈ ({x | x ∉ S} : Set W)}),
      HS.Reachable x y → x.1 ∈ K → y.1 ∈ K := by
    intro x y hreach hxK
    obtain ⟨p⟩ := hreach
    induction p with
    | nil => exact hxK
    | @cons a b c hab _ ih => exact ih (hK_closed_S a.1 hxK b.1 hab b.2)
  let f : {w // w ∉ S} → Fin (S.card + 1) := fun w =>
    if h : ∃ j : Fin S.card, HS.Reachable (sV j) w then
      ⟨(Classical.choose h).1 + 1, by omega⟩
    else
      ⟨0, by omega⟩
  have hf_uniq : ∀ (w : {w // w ∉ S}) (j : Fin S.card),
      HS.Reachable (sV j) w → f w = ⟨j.1 + 1, by omega⟩ := by
    intro w j hj
    dsimp only [f]
    split_ifs with h'
    · have hch := Classical.choose_spec h'
      have heq : Classical.choose h' = j := by
        by_contra hne
        exact hseeds_sep (Classical.choose h') j hne (hch.trans hj.symm)
      exact Fin.ext (congrArg (fun t : Fin S.card => t.1 + 1) heq)
    · exact False.elim (h' ⟨j, hj⟩)
  have hf_none : ∀ (w : {w // w ∉ S}),
      (¬ ∃ j : Fin S.card, HS.Reachable (sV j) w) → f w = ⟨0, by omega⟩ := by
    intro w hno
    dsimp only [f]
    split_ifs
    rfl
  have hsurj : Function.Surjective f := by
    intro ⟨m, hm⟩
    by_cases hm0 : m = 0
    · subst hm0
      obtain ⟨k₀, hk₀K⟩ := hKne
      have hk₀S : k₀ ∉ S := Finset.disjoint_left.mp hKS hk₀K
      refine ⟨⟨k₀, hk₀S⟩, ?_⟩
      apply hf_none
      rintro ⟨j, hr⟩
      exact hseeds_notK j (hK_no_reach ⟨k₀, hk₀S⟩ (sV j) hr.symm hk₀K)
    · let j : Fin S.card := ⟨m - 1, by omega⟩
      refine ⟨⟨seeds j, hseeds_notS j⟩, ?_⟩
      rw [hf_uniq ⟨seeds j, hseeds_notS j⟩ j (SimpleGraph.Reachable.refl _)]
      exact Fin.ext (by dsimp [j]; omega)
  obtain ⟨x, y, hxy, hne_f⟩ := htough S hSne f hsurj
  have hxy_r : HS.Reachable x y := SimpleGraph.Adj.reachable hxy
  by_cases hx : ∃ j : Fin S.card, HS.Reachable (sV j) x
  · obtain ⟨j, hj⟩ := hx
    exact hne_f ((hf_uniq x j hj).trans (hf_uniq y j (hj.trans hxy_r)).symm)
  · have hy : ¬ ∃ j : Fin S.card, HS.Reachable (sV j) y := by
      rintro ⟨j, hj⟩; exact hx ⟨j, hj.trans hxy_r.symm⟩
    exact hne_f ((hf_none x hx).trans (hf_none y hy).symm)

omit [Fintype W] in
/-- **Walk-to-`ReachOut` Bridge** -/
lemma bmsv5_reachOut_of_walk_diff {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ)
    {S : Finset W} {α : Type*} (part : Fin ℓ → α)
    {a b : Fin ℓ} (haS : C.f a ∉ S) (hbS : C.f b ∉ S) (hab : part a ≠ part b)
    (hreach : (H.induce {w | w ∉ S}).Reachable ⟨C.f a, haS⟩ ⟨C.f b, hbS⟩) :
    ∃ x y : Fin ℓ, C.f x ∉ S ∧ C.f y ∉ S ∧ part x ≠ part y ∧ ReachOut H C x y := by
  let HS := H.induce {w | w ∉ S}
  obtain ⟨p⟩ := hreach
  obtain ⟨L, hne, hnd, hch, hhd, hlt, _⟩ := walk_to_nodup_chain p
  suffices ∀ n : ℕ, ∀ (M : List {w // w ∉ S}) (hneM : M ≠ []), M.length ≤ n →
      M.Nodup → M.IsChain HS.Adj →
      ∀ (x₀ y₀ : Fin ℓ), (M.head hneM).1 = C.f x₀ → (M.getLast hneM).1 = C.f y₀ →
      part x₀ ≠ part y₀ →
      ∃ x y : Fin ℓ, C.f x ∉ S ∧ C.f y ∉ S ∧ part x ≠ part y ∧ ReachOut H C x y by
    exact this L.length L hne (le_refl _) hnd hch a b (congrArg Subtype.val hhd) (congrArg Subtype.val hlt) hab
  intro n
  induction n with
  | zero =>
    intro M hneM hlen; cases M with | nil => exact False.elim (hneM rfl) | cons _ _ => simp at hlen
  | succ k ih =>
    intro M hneM hlen hndM hchM x₀ y₀ hhdM hltM hpart
    cases M with
    | nil => exact False.elim (hneM rfl)
    | cons m₀ ms =>
      cases ms with
      | nil =>
        simp only [List.head_cons, List.getLast_singleton] at hhdM hltM
        exact False.elim (hpart (congrArg part (C.inj (hhdM.symm.trans hltM))))
      | cons m₁ ms' =>
        by_cases hm₁C : m₁.1 ∈ C.verts
        · obtain ⟨z, hz⟩ := C.mem_verts.mp hm₁C
          by_cases hpz : part x₀ = part z
          · have hne' : m₁ :: ms' ≠ [] := List.cons_ne_nil _ _
            have hlt' : ((m₁ :: ms').getLast hne').1 = C.f y₀ := by simpa using hltM
            exact ih (m₁ :: ms') hne' (by simp at hlen ⊢; omega) (List.nodup_cons.mp hndM).2
              (List.isChain_cons_cons.mp hchM).2 z y₀ hz.symm hlt' (hpz ▸ hpart)
          · have hadj : H.Adj (C.f x₀) (C.f z) := by
              have h1 := (List.isChain_cons_cons.mp hchM).1
              change H.Adj m₀.1 m₁.1 at h1
              simp only [List.head_cons] at hhdM
              rwa [hhdM, ← hz] at h1
            exact ⟨x₀, z, hhdM ▸ m₀.2, hz ▸ m₁.2, hpz, ReachOut.of_adj hadj⟩
        · by_cases hint : ∃ u ∈ (m₁ :: ms').dropLast, u.1 ∈ C.verts
          · obtain ⟨u, hu_mem, huC⟩ := hint
            obtain ⟨z, hz⟩ := C.mem_verts.mp huC
            obtain ⟨L₁, L₂, hsplit⟩ := List.append_of_mem hu_mem
            have hne1 : m₁ :: ms' ≠ [] := List.cons_ne_nil _ _
            set last_el := (m₁ :: ms').getLast hne1
            have heq_ms : m₁ :: ms' = (L₁ ++ u :: L₂) ++ [last_el] := by
              rw [← hsplit]; exact (List.dropLast_append_getLast hne1).symm
            let M₁ := m₀ :: (L₁ ++ [u])
            let M₂ := u :: (L₂ ++ [last_el])
            have hM_eq : m₀ :: m₁ :: ms' = M₁ ++ (L₂ ++ [last_el]) := by
              rw [heq_ms]; dsimp only [M₁]; simp [List.append_assoc]
            have hM_eq2 : m₀ :: m₁ :: ms' = (m₀ :: L₁) ++ M₂ := by
              rw [heq_ms]; dsimp only [M₂]; simp [List.append_assoc]
            have hlen1 : M₁.length ≤ k := by
              have hc := congrArg List.length hM_eq; simp at hc hlen; omega
            have hlen2 : M₂.length ≤ k := by
              have hc := congrArg List.length hM_eq2; simp at hc hlen; omega
            by_cases hpz : part x₀ = part z
            · have hnd2 : M₂.Nodup := (List.nodup_append.mp (hM_eq2 ▸ hndM)).2.1
              have hch2 : M₂.IsChain HS.Adj := (List.isChain_append.mp (hM_eq2 ▸ hchM)).2.1
              have hlt2 : (M₂.getLast (List.cons_ne_nil _ _)).1 = C.f y₀ := by
                have : M₂.getLast (List.cons_ne_nil _ _) = last_el := by simp [M₂]
                rw [this]; simpa [last_el] using hltM
              exact ih M₂ (List.cons_ne_nil _ _) hlen2 hnd2 hch2 z y₀ hz.symm hlt2 (hpz ▸ hpart)
            · have hnd1 : M₁.Nodup := (List.nodup_append.mp (hM_eq ▸ hndM)).1
              have hch1 : M₁.IsChain HS.Adj := (List.isChain_append.mp (hM_eq ▸ hchM)).1
              have hlt1 : (M₁.getLast (List.cons_ne_nil _ _)).1 = C.f z := by
                have : M₁.getLast (List.cons_ne_nil _ _) = u := by simp [M₁]
                rw [this]; exact hz.symm
              exact ih M₁ (List.cons_ne_nil _ _) hlen1 hnd1 hch1 x₀ z hhdM hlt1 hpz
          · push Not at hint
            have hne1 : m₁ :: ms' ≠ [] := List.cons_ne_nil _ _
            have hdrop_ne : (m₁ :: ms').dropLast ≠ [] := by
              cases ms' with
              | nil =>
                exfalso; simp only [List.getLast_cons_cons, List.getLast_singleton] at hltM
                exact hm₁C (C.mem_verts.mpr ⟨y₀, hltM.symm⟩)
              | cons _ _ => simp
            let Q₀ := (m₁ :: ms').dropLast
            let Q := Q₀.map Subtype.val
            have hQ_ne : Q ≠ [] := fun h => hdrop_ne (List.map_eq_nil_iff.mp h)
            have hsplit : m₀ :: m₁ :: ms' = m₀ :: (Q₀ ++ [(m₁ :: ms').getLast hne1]) := by
              rw [List.dropLast_append_getLast hne1]
            have hQ₀_nd : Q₀.Nodup := by
              have h1 := (List.nodup_cons.mp (hsplit ▸ hndM)).2
              exact (List.nodup_append.mp h1).1
            have hQ₀_ch : Q₀.IsChain HS.Adj := by
              have h1 := List.isChain_cons.mp (hsplit ▸ hchM)
              exact (List.isChain_append.mp h1.2).1
            have hQ_nd : Q.Nodup := hQ₀_nd.map Subtype.val_injective
            have hQ_ch : Q.IsChain H.Adj := by rw [List.isChain_map]; exact hQ₀_ch
            have hQ_out : ∀ z ∈ Q, z ∉ C.verts := by
              intro z hz; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz; exact hint u hu
            have hm₀_S : C.f x₀ ∉ S := hhdM ▸ m₀.2
            have hy₀_S : C.f y₀ ∉ S := by
              rw [← hltM]; exact ((m₀ :: m₁ :: ms').getLast hneM).2
            refine ⟨x₀, y₀, hm₀_S, hy₀_S, hpart, Q, hQ_nd, hQ_ch, hQ_out, ?_⟩
            cases hQeq : Q with
            | nil => exact False.elim (hQ_ne hQeq)
            | cons q qs =>
              constructor
              · have hq_eq : q = m₁.1 := by
                  have hhdQ : Q.head hQ_ne = (Q₀.head hdrop_ne).1 := List.head_map _
                  have hhdQ₀ : Q₀.head hdrop_ne = m₁ := by
                    cases ms' with
                    | nil => simp at hdrop_ne
                    | cons _ _ => simp [Q₀]
                  rw [hhdQ₀] at hhdQ; simp only [hQeq, List.head_cons] at hhdQ; exact hhdQ
                have h1 := (List.isChain_cons_cons.mp hchM).1
                change H.Adj m₀.1 m₁.1 at h1
                simp only [List.head_cons] at hhdM
                rwa [hhdM, ← hq_eq] at h1
              · have hgl_eq : (q :: qs).getLast (List.cons_ne_nil q qs) = (Q₀.getLast hdrop_ne).1 := by
                  have h1 : (q :: qs).getLast (List.cons_ne_nil q qs) = Q.getLast hQ_ne :=
                    getLast_of_eq (List.cons_ne_nil q qs) hQ_ne hQeq.symm
                  rw [h1]; exact List.getLast_map hQ_ne
                have hch_tail : (Q₀ ++ [(m₁ :: ms').getLast hne1]).IsChain HS.Adj :=
                  (List.isChain_cons.mp (hsplit ▸ hchM)).2
                have hrel := (List.isChain_append.mp hch_tail).2.2
                  (Q₀.getLast hdrop_ne) (List.getLast?_eq_some_getLast hdrop_ne)
                  ((m₁ :: ms').getLast hne1) rfl
                change H.Adj (Q₀.getLast hdrop_ne).1 ((m₁ :: ms').getLast hne1).1 at hrel
                have hlast_eq : ((m₁ :: ms').getLast hne1).1 = C.f y₀ := by simpa using hltM
                rw [hgl_eq, ← hlast_eq]; exact hrel

/-- **BMSV Theorem 5, Case 1** (L654–705) -/
theorem bmsv5_case1_false (H : SimpleGraph W) [DecidableRel H.Adj]
    (htough : IsOneTough H) {ℓ : ℕ} (C : CycleVec H ℓ)
    (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    (hsigma3 : ∀ x y z : W, x ≠ y → x ≠ z → y ≠ z →
      ¬ H.Adj x y → ¬ H.Adj x z → ¬ H.Adj y z →
      Fintype.card W ≤ H.degree x + H.degree y + H.degree z)
    {K : Finset W} (hKne : K.Nonempty)
    (hK_out : ∀ z ∈ K, z ∉ C.verts)
    (hK_closed : ∀ x ∈ K, ∀ y, H.Adj x y → y ∉ C.verts → y ∈ K)
    {A_idx : Finset (Fin ℓ)} (hne : A_idx.Nonempty)
    (hA_def : ∀ i : Fin ℓ, i ∈ A_idx ↔ ∃ h ∈ K, H.Adj h (C.f i))
    (hA_no_consec : ∀ a ∈ A_idx, nextIdx a ∉ A_idx)
    (hall2 : ∀ i ∈ A_idx, ∀ j ∈ A_idx, i ≠ j → HasKPath H C K 2 i j)
    (hcase1_u : ∀ i ∈ A_idx, ∀ y ∉ A_idx, ReachOut H C (nextIdx i) y → segStart A_idx hne y = i)
    (hcase1_w : ∀ i ∈ A_idx, ∀ w ∉ A_idx, segStart A_idx hne w = i → nextIdx w ∈ A_idx →
      ∀ y ∉ A_idx, ReachOut H C w y → segStart A_idx hne y = i) :
    False := by
  have hℓ := C.hm
  have hno_cross : ∀ x y : Fin ℓ, x ∉ A_idx → y ∉ A_idx →
      segStart A_idx hne x ≠ segStart A_idx hne y → ¬ ReachOut H C x y := by
    intro x y hxA hyA hseg hreach
    let r := segStart A_idx hne x
    let s := segStart A_idx hne y
    have hr : r ∈ A_idx := segStart_mem A_idx hne x
    have hs : s ∈ A_idx := segStart_mem A_idx hne y
    have hrs : r ≠ s := hseg
    have hur := isSegVertex_nextIdx C A_idx hne hr (hA_no_consec r hr)
    have hus := isSegVertex_nextIdx C A_idx hne hs (hA_no_consec s hs)
    have hur_ne_us : nextIdx r ≠ nextIdx s := fun h => hrs (nextIdx_injective hℓ h)
    have hno_ur_y : ¬ H.Adj (C.f (nextIdx r)) (C.f y) := fun h =>
      hrs.symm (hcase1_u r hr y hyA (ReachOut.of_adj h))
    have hno_us_x : ¬ H.Adj (C.f (nextIdx s)) (C.f x) := fun h =>
      hrs (hcase1_u s hs x hxA (ReachOut.of_adj h))
    have hx_arc1 : cycDist (nextIdx r) x < cycDist (nextIdx r) (nextIdx s) := by
      have hmin_r := segStart_min A_idx hne x s hs
      change cycDist r x ≤ cycDist s x at hmin_r
      have hlt_rs : cycDist r x < cycDist r s := by
        by_contra hge
        have h1 := cycDist_add_of_le r s x (by omega)
        have hpos : 0 < cycDist r s := by by_contra h0; exact hrs ((cycDist_eq_zero_iff r s).mp (by omega))
        omega
      have hx_ne_r : x ≠ r := fun h => hxA (h ▸ hr)
      have h1 : cycDist r (nextIdx r) = 1 := by
        have := cycDist_nextIdx_right hℓ r r (nextIdx_ne_self hℓ r); rw [cycDist_self] at this; exact this
      have hsh_x : cycDist r x = 1 + cycDist (nextIdx r) x := by
        have hpos : 0 < cycDist r x := by by_contra h0; exact hx_ne_r ((cycDist_eq_zero_iff r x).mp (by omega)).symm
        have := cycDist_add_of_le r (nextIdx r) x (by omega); omega
      have hsh_s : cycDist r s = 1 + cycDist (nextIdx r) s := by
        have hpos : 0 < cycDist r s := by by_contra h0; exact hrs ((cycDist_eq_zero_iff r s).mp (by omega))
        have := cycDist_add_of_le r (nextIdx r) s (by omega); omega
      have hd_us := cycDist_nextIdx_right hℓ (nextIdx r) s hur_ne_us.symm
      omega
    have hy_arc2 : cycDist (nextIdx s) y < cycDist (nextIdx s) (nextIdx r) := by
      have hmin_s := segStart_min A_idx hne y r hr
      change cycDist s y ≤ cycDist r y at hmin_s
      have hlt_sr : cycDist s y < cycDist s r := by
        by_contra hge
        have h1 := cycDist_add_of_le s r y (by omega)
        have hpos : 0 < cycDist s r := by by_contra h0; exact hrs.symm ((cycDist_eq_zero_iff s r).mp (by omega))
        omega
      have hy_ne_s : y ≠ s := fun h => hyA (h ▸ hs)
      have h1 : cycDist s (nextIdx s) = 1 := by
        have := cycDist_nextIdx_right hℓ s s (nextIdx_ne_self hℓ s); rw [cycDist_self] at this; exact this
      have hsh_y : cycDist s y = 1 + cycDist (nextIdx s) y := by
        have hpos : 0 < cycDist s y := by by_contra h0; exact hy_ne_s ((cycDist_eq_zero_iff s y).mp (by omega)).symm
        have := cycDist_add_of_le s (nextIdx s) y (by omega); omega
      have hsh_r : cycDist s r = 1 + cycDist (nextIdx s) r := by
        have hpos : 0 < cycDist s r := by by_contra h0; exact hrs.symm ((cycDist_eq_zero_iff s r).mp (by omega))
        have := cycDist_add_of_le s (nextIdx s) r (by omega); omega
      have hd_ur := cycDist_nextIdx_right hℓ (nextIdx s) r hur_ne_us
      omega
    have hxy_ne : x ≠ y := fun h => hrs (by simp [r, s, h])
    have hx_notu' : ∀ i ∈ A_idx, i ≠ r → i ≠ s → x ≠ nextIdx i := by
      intro i hi hir _ hEq
      have := segStart_nextIdx_of_mem hℓ A_idx hne hi (hA_no_consec i hi)
      rw [← hEq] at this; exact hir this.symm
    have hy_notu' : ∀ i ∈ A_idx, i ≠ r → i ≠ s → y ≠ nextIdx i := by
      intro i hi _ his hEq
      have := segStart_nextIdx_of_mem hℓ A_idx hne hi (hA_no_consec i hi)
      rw [← hEq] at this; exact his this.symm
    have hkill : ∀ {r' s' x' y' : Fin ℓ},
        r' ∈ A_idx → s' ∈ A_idx → r' ≠ s' →
        x' ∉ A_idx → y' ∉ A_idx →
        segStart A_idx hne x' = r' → segStart A_idx hne y' = s' →
        cycDist (nextIdx s') y' < cycDist (nextIdx s') (nextIdx r') →
        IsSegVertex H C A_idx hne r' x' →
        ReachOut H C x' y' → False := by
      intro r' s' x' y' hr' hs' hrs' hx'A hy'A hx'seg hy'seg hy'arc hx'sv hrc
      have hny'A : nextIdx y' ∉ A_idx := fun hmem =>
        hrs' (hx'seg.symm.trans (hcase1_w s' hs' y' hy'A hy'seg hmem x' hx'A (ReachOut.symm hrc)))
      have hny'seg : segStart A_idx hne (nextIdx y') = s' := by
        have := segStart_nextIdx_of_notMem hℓ A_idx hne y' hny'A; rwa [hy'seg] at this
      have hur'_ne_us' : nextIdx r' ≠ nextIdx s' := fun h => hrs' (nextIdx_injective hℓ h)
      have hno_ur'_y' : ¬ H.Adj (C.f (nextIdx r')) (C.f y') := fun h =>
        hrs'.symm (hcase1_u r' hr' y' hy'A (ReachOut.of_adj h) |>.symm.trans hy'seg).symm
      have hno_ur'_ny' : ¬ H.Adj (C.f (nextIdx r')) (C.f (nextIdx y')) := fun h =>
        hrs'.symm (hcase1_u r' hr' (nextIdx y') hny'A (ReachOut.of_adj h) |>.symm.trans hny'seg).symm
      have hno_us'_ny' : ¬ H.Adj (C.f (nextIdx s')) (C.f (nextIdx y')) := fun h =>
        bmsv5_obs1_not_reachOut C hmax hK_out hK_closed hne hA_def (by omega) hr' hs' hrs'
          (hall2 r' hr' s' hs' hrs') hx'sv ⟨hy'A, hy'seg, h⟩ hrc
      have hno_us'_nny' : ¬ H.Adj (C.f (nextIdx s')) (C.f (nextIdx (nextIdx y'))) := fun h =>
        bmsv5_obs4_reachOut C hmax hK_out hK_closed hne hA_def hA_no_consec hr' hs' hrs'
          (hall2 s' hs' r' hr' hrs'.symm) hx'sv hy'A hy'seg hny'A hrc h
      have hny'_ne_us' : nextIdx y' ≠ nextIdx s' := fun h => hy'A ((nextIdx_injective hℓ h) ▸ hs')
      have hny'_ne_ur' : nextIdx y' ≠ nextIdx r' := fun h => hy'A ((nextIdx_injective hℓ h) ▸ hr')
      have hd_ny' := cycDist_nextIdx_right hℓ (nextIdx s') y' hny'_ne_us'
      have hny'arc : cycDist (nextIdx s') (nextIdx y') < cycDist (nextIdx s') (nextIdx r') := by
        have hne' : cycDist (nextIdx s') y' + 1 ≠ cycDist (nextIdx s') (nextIdx r') := fun h =>
          hny'_ne_ur' (cycDist_eq_of_eq_mod (hd_ny'.trans h))
        omega
      have hy'_out : y' ∉ BSet H C (nextIdx r') (nextIdx s') := by
        rw [mem_BSet_arc2 C hur'_ne_us' hy'arc]; push Not; exact ⟨hno_ur'_y', hno_us'_ny'⟩
      have hny'_out : nextIdx y' ∉ BSet H C (nextIdx r') (nextIdx s') := by
        rw [mem_BSet_arc2 C hur'_ne_us' hny'arc]; push Not; exact ⟨hno_ur'_ny', hno_us'_nny'⟩
      have hy'_notu : ∀ i ∈ A_idx, i ≠ r' → i ≠ s' → y' ≠ nextIdx i := by
        intro i hi _ his' hEq
        have := segStart_nextIdx_of_mem hℓ A_idx hne hi (hA_no_consec i hi)
        rw [← hEq, hy'seg] at this; exact his' this.symm
      have hny'_notu : ∀ i ∈ A_idx, i ≠ r' → i ≠ s' → nextIdx y' ≠ nextIdx i := by
        intro i hi _ his' hEq
        have := segStart_nextIdx_of_mem hℓ A_idx hne hi (hA_no_consec i hi)
        rw [← hEq, hny'seg] at this; exact his' this.symm
      exact bmsv5_obs7 H C hmax hsigma3 hKne hK_out hK_closed hne hA_def hA_no_consec hall2
        hr' hs' hrs' (isSegVertex_nextIdx C A_idx hne hr' (hA_no_consec r' hr'))
        (isSegVertex_nextIdx C A_idx hne hs' (hA_no_consec s' hs'))
        (nextIdx_ne_self hℓ y').symm hy'_notu hny'_notu hy'_out hny'_out
    by_cases hxB : x ∈ BSet H C (nextIdx r) (nextIdx s)
    · have h1 := (mem_BSet_arc1 C hur_ne_us hx_arc1).mp hxB
      exact hkill hr hs hrs hxA hyA rfl rfl hy_arc2 ⟨hxA, rfl, h1.resolve_right hno_us_x⟩ hreach
    · by_cases hyB : y ∈ BSet H C (nextIdx r) (nextIdx s)
      · have h1 := (mem_BSet_arc2 C hur_ne_us hy_arc2).mp hyB
        exact hkill hs hr hrs.symm hyA hxA rfl rfl hx_arc1 ⟨hyA, rfl, h1.resolve_left hno_ur_y⟩ (ReachOut.symm hreach)
      · exact bmsv5_obs7 H C hmax hsigma3 hKne hK_out hK_closed hne hA_def hA_no_consec hall2
          hr hs hrs hur hus hxy_ne hx_notu' hy_notu' hxB hyB
  let S : Finset W := A_idx.image C.f
  have hSne : S.Nonempty := hne.image C.f
  have hScard : S.card = A_idx.card := Finset.card_image_of_injective A_idx C.inj
  have hKS : Disjoint K S := by
    rw [Finset.disjoint_left]; intro z hzK hzS
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hzS
    exact hK_out _ hzK (C.mem_verts.mpr ⟨a, rfl⟩)
  have hK_closed_S : ∀ x ∈ K, ∀ y, H.Adj x y → y ∉ S → y ∈ K := by
    intro x hxK y hxy hyS
    by_cases hyC : y ∈ C.verts
    · obtain ⟨j, rfl⟩ := C.mem_verts.mp hyC
      exact False.elim (hyS (Finset.mem_image.mpr ⟨j, (hA_def j).mpr ⟨x, hxK, hxy⟩, rfl⟩))
    · exact hK_closed x hxK y hxy hyC
  let e : Fin S.card ≃ A_idx := (Finset.equivFinOfCardEq hScard.symm).symm
  let seeds : Fin S.card → W := fun j => C.f (nextIdx (e j).1)
  have hseeds_notS : ∀ j, seeds j ∉ S := by
    intro j hm; obtain ⟨a, haA, heq⟩ := Finset.mem_image.mp hm
    exact hA_no_consec (e j).1 (e j).2 ((C.inj heq) ▸ haA)
  have hseeds_notK : ∀ j, seeds j ∉ K := fun j hm =>
    hK_out _ hm (C.mem_verts.mpr ⟨nextIdx (e j).1, rfl⟩)
  have hseeds_sep : ∀ j₁ j₂, j₁ ≠ j₂ →
      ¬ (H.induce {w | w ∉ S}).Reachable ⟨seeds j₁, hseeds_notS j₁⟩ ⟨seeds j₂, hseeds_notS j₂⟩ := by
    intro j₁ j₂ hj12 hreach
    have ha1 := (e j₁).2; have ha2 := (e j₂).2
    have hne_a : (e j₁).1 ≠ (e j₂).1 := fun h => hj12 (e.injective (Subtype.ext h))
    have hp1 : segStart A_idx hne (nextIdx (e j₁).1) = (e j₁).1 :=
      segStart_nextIdx_of_mem hℓ A_idx hne ha1 (hA_no_consec _ ha1)
    have hp2 : segStart A_idx hne (nextIdx (e j₂).1) = (e j₂).1 :=
      segStart_nextIdx_of_mem hℓ A_idx hne ha2 (hA_no_consec _ ha2)
    obtain ⟨x, y, hxS, hyS, hpxy, hro⟩ :=
      bmsv5_reachOut_of_walk_diff C (segStart A_idx hne) (hseeds_notS j₁) (hseeds_notS j₂)
        (by rw [hp1, hp2]; exact hne_a) hreach
    have hxA : x ∉ A_idx := fun h => hxS (Finset.mem_image.mpr ⟨x, h, rfl⟩)
    have hyA : y ∉ A_idx := fun h => hyS (Finset.mem_image.mpr ⟨y, h, rfl⟩)
    exact hno_cross x y hxA hyA hpxy hro
  exact bmsv5_oneTough_of_seeds htough S hSne K hKne hKS hK_closed_S seeds hseeds_notS hseeds_notK hseeds_sep

end BMSV5Case1

end WOWII190
