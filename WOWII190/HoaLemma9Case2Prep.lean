import WOWII190.HoaLemma9Case1

namespace WOWII190

open SimpleGraph Finset Classical

variable {W : Type*} [Fintype W] [DecidableEq W]

section Case2Splices

omit [Fintype W] in
/-- **Case 2 Splice A (L535)**: `u_i ~ q` (`i ≠ t`) ⟹ `u_t ≁ w_t`. -/
lemma hoa9_c2_no_ut_wt {H : SimpleGraph W} {ℓ : ℕ}
    (C : CycleVec H ℓ) (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    {v : W} (hv : v ∉ C.verts) {t i : Fin ℓ}
    (hvt : H.Adj v (C.f t)) (hvi : H.Adj v (C.f i))
    (hℓ7 : 7 ≤ ℓ)
    (hd_ut_p : cycDist (nextIdx t) (nextIdx (nextIdx t)) = 1)
    (hd_ut_q : cycDist (nextIdx t) (nextIdx (nextIdx (nextIdx t))) = 2)
    (hd_ut_wt : cycDist (nextIdx t) (nextIdx (nextIdx (nextIdx (nextIdx t)))) = 3)
    (hd_ut_i_lo : 4 ≤ cycDist (nextIdx t) i)
    (hd_ut_i_hi : cycDist (nextIdx t) i ≤ ℓ - 3)
    (hd_ut_ui : cycDist (nextIdx t) (nextIdx i) = cycDist (nextIdx t) i + 1)
    (hd_ut_t : cycDist (nextIdx t) t = ℓ - 1)
    (hui_q : H.Adj (C.f (nextIdx i)) (C.f (nextIdx (nextIdx (nextIdx t)))))
    (hadj : H.Adj (C.f (nextIdx t)) (C.f (nextIdx (nextIdx (nextIdx (nextIdx t)))))) : False := by
  let u_t := nextIdx t; let p := nextIdx u_t; let q := nextIdx p; let w_t := nextIdx q
  change cycDist u_t p = 1 at hd_ut_p
  change cycDist u_t q = 2 at hd_ut_q
  change cycDist u_t w_t = 3 at hd_ut_wt
  change 4 ≤ cycDist u_t i at hd_ut_i_lo
  change cycDist u_t i ≤ ℓ - 3 at hd_ut_i_hi
  change cycDist u_t (nextIdx i) = cycDist u_t i + 1 at hd_ut_ui
  change cycDist u_t t = ℓ - 1 at hd_ut_t
  let p1 := arcRev C t (nextIdx i)
  let p2 := arcRev C q u_t
  let p3 := arcFwd C w_t i
  have hne1 : p1 ≠ [] := by intro h; have := congrArg List.length h; simp [p1, arcRev_length] at this
  have hne2 : p2 ≠ [] := by intro h; have := congrArg List.length h; simp [p2, arcRev_length] at this
  have hne3 : p3 ≠ [] := by intro h; have := congrArg List.length h; simp [p3, arcFwd_length] at this
  have ht1 := cycDist_add_of_le u_t (nextIdx i) t (by omega)
  have ht3 := cycDist_add_of_le u_t w_t i (by omega)
  let L : List W := [v] ++ p1 ++ p2 ++ p3
  have hlenL : L.length = ℓ + 1 := by
    simp only [L, p1, p2, p3, List.length_append, List.length_singleton, arcRev_length, arcFwd_length]; omega
  have hneL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL
  have hnodupL : L.Nodup := by
    have heq : L = ([[v], p1, p2, p3]).flatten := by simp [L, List.append_assoc]
    rw [heq]
    apply nodup_concat_of_pairwise_disj
    · intro B hB; simp at hB
      rcases hB with rfl | rfl | rfl | rfl
      · exact List.nodup_singleton v
      · exact arcRev_nodup C _ _
      · exact arcRev_nodup C _ _
      · exact arcFwd_nodup C _ _
    · have hd0 : cycDist u_t u_t = 0 := cycDist_self _
      have hi1 := arcRev_in_interval C (base := u_t) (p := nextIdx i) (q := t) (by omega)
      have hi2 := arcRev_in_interval C (base := u_t) (p := u_t) (q := q) (by rw [hd0]; exact Nat.zero_le _)
      have hi3 := arcFwd_in_interval C (base := u_t) (p := w_t) (q := i) (by omega)
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true]
      exact ⟨⟨not_mem_of_in_interval C hv hi1, not_mem_of_in_interval C hv hi2, not_mem_of_in_interval C hv hi3⟩,
             ⟨disj_of_cycDist_intervals C hi1 hi2 (by omega), disj_of_cycDist_intervals C hi1 hi3 (by omega)⟩,
             disj_of_cycDist_intervals C hi2 hi3 (by omega), fun _ h => False.elim h⟩
  have hc1 : ([v] ++ p1).IsChain H.Adj :=
    isChain_append_of_adj (List.isChain_singleton v) (arcRev_isChain C _ _)
      (List.cons_ne_nil _ _) hne1 (by simp [p1, arcRev_head]; exact hvt)
  have hc2 : ([v] ++ p1 ++ p2).IsChain H.Adj :=
    isChain_append_of_adj hc1 (arcRev_isChain C _ _)
      (by simp) hne2 (by rw [List.getLast_append_of_ne_nil _ hne1]; simp [p1, p2, arcRev_getLast, arcRev_head]; exact hui_q)
  have hcL : L.IsChain H.Adj :=
    isChain_append_of_adj hc2 (arcFwd_isChain C _ _)
      (by simp) hne3 (by rw [List.getLast_append_of_ne_nil _ hne2]; simp [p2, p3, arcRev_getLast, arcFwd_head]; exact hadj)
  have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
    have hlast : L.getLast hneL = C.f i := by
      dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hne3]; exact arcFwd_getLast C _ _
    have hhead : L.head hneL = v := by dsimp only [L]; simp
    rw [hlast, hhead]; exact hvi.symm
  have hC' := CycleVec.ofList L (by omega) hnodupL hcL hwrapL
  rw [hlenL] at hC'
  exact (hmax (ℓ + 1) (by omega)).false hC'

omit [Fintype W] in
/-- **Case 2 Splice B (L546)**: `u_i ~ q`, `p ~ prevIdx b`, `b ∈ Nv`, `cycDist q i < cycDist q b` ⟹ `False`. -/
lemma hoa9_c2_b_le_i {H : SimpleGraph W} {ℓ : ℕ}
    (C : CycleVec H ℓ) (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    {v : W} (hv : v ∉ C.verts) {t i b : Fin ℓ}
    (hvi : H.Adj v (C.f i)) (hvb : H.Adj v (C.f b))
    (hℓ7 : 7 ≤ ℓ)
    (hd_qp : cycDist (nextIdx (nextIdx (nextIdx t))) (nextIdx (nextIdx t)) = ℓ - 1)
    (hd_qi_lo : 2 ≤ cycDist (nextIdx (nextIdx (nextIdx t))) i)
    (hd_qui : cycDist (nextIdx (nextIdx (nextIdx t))) (nextIdx i) =
              cycDist (nextIdx (nextIdx (nextIdx t))) i + 1)
    (hd_qpb : cycDist (nextIdx (nextIdx (nextIdx t))) (prevIdx b) + 1 =
              cycDist (nextIdx (nextIdx (nextIdx t))) b)
    (hd_qb_hi : cycDist (nextIdx (nextIdx (nextIdx t))) b ≤ ℓ - 3)
    (hd_ui_lt_b : cycDist (nextIdx (nextIdx (nextIdx t))) (nextIdx i) <
                  cycDist (nextIdx (nextIdx (nextIdx t))) b)
    (hui_q : H.Adj (C.f (nextIdx i)) (C.f (nextIdx (nextIdx (nextIdx t)))))
    (hp_pb : H.Adj (C.f (nextIdx (nextIdx t))) (C.f (prevIdx b))) : False := by
  let u_t := nextIdx t; let p := nextIdx u_t; let q := nextIdx p
  change cycDist q p = ℓ - 1 at hd_qp
  change 2 ≤ cycDist q i at hd_qi_lo
  change cycDist q (nextIdx i) = cycDist q i + 1 at hd_qui
  change cycDist q (prevIdx b) + 1 = cycDist q b at hd_qpb
  change cycDist q b ≤ ℓ - 3 at hd_qb_hi
  change cycDist q (nextIdx i) < cycDist q b at hd_ui_lt_b
  let p1 := arcFwd C b p
  let p2 := arcRev C (prevIdx b) (nextIdx i)
  let p3 := arcFwd C q i
  have hne1 : p1 ≠ [] := by intro h; have := congrArg List.length h; simp [p1, arcFwd_length] at this
  have hne2 : p2 ≠ [] := by intro h; have := congrArg List.length h; simp [p2, arcRev_length] at this
  have hne3 : p3 ≠ [] := by intro h; have := congrArg List.length h; simp [p3, arcFwd_length] at this
  have ht1 := cycDist_add_of_le q b p (by omega)
  have ht2 := cycDist_add_of_le q (nextIdx i) (prevIdx b) (by omega)
  let L : List W := [v] ++ p1 ++ p2 ++ p3
  have hlenL : L.length = ℓ + 1 := by
    simp only [L, p1, p2, p3, List.length_append, List.length_singleton, arcFwd_length, arcRev_length]; omega
  have hneL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL
  have hnodupL : L.Nodup := by
    have heq : L = ([[v], p1, p2, p3]).flatten := by simp [L, List.append_assoc]
    rw [heq]
    apply nodup_concat_of_pairwise_disj
    · intro B hB; simp at hB
      rcases hB with rfl | rfl | rfl | rfl
      · exact List.nodup_singleton v
      · exact arcFwd_nodup C _ _
      · exact arcRev_nodup C _ _
      · exact arcFwd_nodup C _ _
    · have hd0 : cycDist q q = 0 := cycDist_self _
      have hi1 := arcFwd_in_interval C (base := q) (p := b) (q := p) (by omega)
      have hi2 := arcRev_in_interval C (base := q) (p := nextIdx i) (q := prevIdx b) (by omega)
      have hi3 := arcFwd_in_interval C (base := q) (p := q) (q := i) (by rw [hd0]; exact Nat.zero_le _)
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true]
      exact ⟨⟨not_mem_of_in_interval C hv hi1, not_mem_of_in_interval C hv hi2, not_mem_of_in_interval C hv hi3⟩,
             ⟨disj_of_cycDist_intervals C hi1 hi2 (by omega), disj_of_cycDist_intervals C hi1 hi3 (by omega)⟩,
             disj_of_cycDist_intervals C hi2 hi3 (by omega), fun _ h => False.elim h⟩
  have hc1 : ([v] ++ p1).IsChain H.Adj :=
    isChain_append_of_adj (List.isChain_singleton v) (arcFwd_isChain C _ _)
      (List.cons_ne_nil _ _) hne1 (by simp [p1, arcFwd_head]; exact hvb)
  have hc2 : ([v] ++ p1 ++ p2).IsChain H.Adj :=
    isChain_append_of_adj hc1 (arcRev_isChain C _ _)
      (by simp) hne2 (by rw [List.getLast_append_of_ne_nil _ hne1]; simp [p1, p2, arcFwd_getLast, arcRev_head]; exact hp_pb)
  have hcL : L.IsChain H.Adj :=
    isChain_append_of_adj hc2 (arcFwd_isChain C _ _)
      (by simp) hne3 (by rw [List.getLast_append_of_ne_nil _ hne2]; simp [p2, p3, arcRev_getLast, arcFwd_head]; exact hui_q)
  have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
    have hlast : L.getLast hneL = C.f i := by
      dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hne3]; exact arcFwd_getLast C _ _
    have hhead : L.head hneL = v := by dsimp only [L]; simp
    rw [hlast, hhead]; exact hvi.symm
  have hC' := CycleVec.ofList L (by omega) hnodupL hcL hwrapL
  rw [hlenL] at hC'
  exact (hmax (ℓ + 1) (by omega)).false hC'

/-- **Case 2 Step 2 (`hoa9_c2_exists_b`)**: 1-toughness on `S_cut = {q} ∪ N(v)` + Case 1 + `u_t ≁ w_t`
yields `∃ b ∈ Nv, p ~ prevIdx b`. -/
lemma hoa9_c2_exists_b (H : SimpleGraph W) [DecidableRel H.Adj]
    (htough : IsOneTough H)
    {ℓ σ₃ μ : ℕ} (C : CycleVec H ℓ) (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    (hdom_all : ∀ C₀ : CycleVec H ℓ, ∀ x ∉ C₀.verts, ∀ y ∉ C₀.verts, ¬ H.Adj x y)
    (hℓ_lt : ℓ < Fintype.card W)
    (hσ3_ge : Fintype.card W ≤ σ₃)
    (hsigma3 : ∀ x y z : W, x ≠ y → x ≠ z → y ≠ z →
      ¬ H.Adj x y → ¬ H.Adj x z → ¬ H.Adj y z →
      σ₃ ≤ H.degree x + H.degree y + H.degree z)
    (hμ_max : ∀ (C₀ : CycleVec H ℓ) (x : W), x ∉ C₀.verts → H.degree x ≤ μ)
    (hμ_ge : σ₃ ≤ 3 * μ)
    (hcontra : ∀ (C₀ : CycleVec H ℓ) (x : W), x ∉ C₀.verts → H.degree x = μ →
      (Finset.univ.filter (fun i : Fin ℓ => H.Adj x (C₀.f (prevIdx i)) ∧ H.Adj x (C₀.f (nextIdx i)))).card +
        Fintype.card W ≤ σ₃ + 3)
    {v : W} (hv : v ∉ C.verts) (hdegv : H.degree v = μ) (hdegv2 : 2 ≤ H.degree v)
    {t : Fin ℓ}
    (ht_mem : t ∈ Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a)))
    (hTC_eq : Finset.univ \ (Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a)) ∪
      (Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a))).image nextIdx ∪
      (Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a))).image prevIdx) =
      {nextIdx (nextIdx t), nextIdx (nextIdx (nextIdx t))})
    (hv5_mem : nextIdx (nextIdx (nextIdx (nextIdx (nextIdx t)))) ∈
      Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a)))
    (hℓ8 : 8 ≤ ℓ)
    (hnot_ut_wt : ¬ H.Adj (C.f (nextIdx t)) (C.f (nextIdx (nextIdx (nextIdx (nextIdx t)))))) :
    ∃ b ∈ Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a)),
      H.Adj (C.f (nextIdx (nextIdx t))) (C.f (prevIdx b)) := by
  have hℓ := C.hm
  let Nv := Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a))
  let T_C := Finset.univ \ (Nv ∪ Nv.image nextIdx ∪ Nv.image prevIdx)
  let u_t := nextIdx t; let p := nextIdx u_t; let q := nextIdx p; let w_t := nextIdx q; let vt1 := nextIdx w_t
  have hTC_eq_raw := hTC_eq
  change T_C = {p, q} at hTC_eq
  change ¬ H.Adj (C.f u_t) (C.f w_t) at hnot_ut_wt
  have hdom : ∀ x ∉ C.verts, ∀ y ∉ C.verts, ¬ H.Adj x y := hdom_all C
  have hsigma3_n : ∀ x y z : W, x ≠ y → x ≠ z → y ≠ z →
      ¬ H.Adj x y → ¬ H.Adj x z → ¬ H.Adj y z →
      Fintype.card W ≤ H.degree x + H.degree y + H.degree z :=
    fun x y z h1 h2 h3 h4 h5 h6 => hσ3_ge.trans (hsigma3 x y z h1 h2 h3 h4 h5 h6)
  have hNv_card : Nv.card = H.degree v := by
    rw [← H.card_neighborFinset_eq_degree]
    have hbij : Nv.image C.f = H.neighborFinset v := by
      ext w
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, H.mem_neighborFinset, Nv]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · intro hvw
        have hwC : w ∈ C.verts := by by_contra hnot; exact hdom v hv w hnot hvw
        obtain ⟨a, rfl⟩ := C.mem_verts.mp hwC
        exact ⟨a, hvw, rfl⟩
    rw [← hbij, Finset.card_image_of_injective _ C.inj]
  have hne : Nv.Nonempty := ⟨t, ht_mem⟩
  have hcl2 := hoa9_claim2_empty_J H htough C hmax hdom_all hℓ_lt hσ3_ge hsigma3 hμ_max hμ_ge hcontra hv hdegv hdegv2 hne
  have hcl34 := hoa9_claim3_and_claim4 H htough C hmax hdom_all hℓ_lt hσ3_ge hsigma3 hμ_max hμ_ge hcontra hv hdegv hdegv2
  have hℓ_eq : ℓ = Fintype.card W - 1 := hcl34.2.2.1
  have hL3 := bmsv_lemma8_indep H C hmax hdom hsigma3_n hv hdegv2
  have hL4_prev := hoa_lemma4_indep_prev H C hmax hdom hsigma3_n hv hdegv2
  have hvt : H.Adj v (C.f t) := (Finset.mem_filter.mp ht_mem).2
  have hv5 : H.Adj v (C.f vt1) := (Finset.mem_filter.mp hv5_mem).2
  have hp_in_T : p ∈ T_C := by rw [hTC_eq]; exact Finset.mem_insert_self _ _
  have hq_in_T : q ∈ T_C := by rw [hTC_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hnp : ¬ H.Adj v (C.f p) := fun h => (Finset.mem_sdiff.mp hp_in_T).2
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
  have hnq : ¬ H.Adj v (C.f q) := fun h => (Finset.mem_sdiff.mp hq_in_T).2
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
  have hnut : ¬ H.Adj v (C.f u_t) := fun h => max_cycle_no_consec_nbr C hmax hv t hvt h
  have hnwt : ¬ H.Adj v (C.f w_t) := fun h => max_cycle_no_consec_nbr C hmax hv w_t h hv5
  have hd_qw : cycDist q w_t = 1 := by
    have := cycDist_nextIdx_right hℓ q q (nextIdx_ne_self hℓ q); rw [cycDist_self] at this; exact this
  have hvt1_ne_q : vt1 ≠ q := fun h => hnq (h ▸ hv5)
  have hd_qvt1 : cycDist q vt1 = 2 := by
    have := cycDist_nextIdx_right hℓ q w_t hvt1_ne_q
    change cycDist q vt1 = cycDist q w_t + 1 at this; omega
  have hp_ne_q : p ≠ q := (nextIdx_ne_self hℓ p).symm
  have hd_qp : cycDist q p = ℓ - 1 := by
    have h1 : cycDist p q = 1 := by
      have := cycDist_nextIdx_right hℓ p p (nextIdx_ne_self hℓ p); rw [cycDist_self] at this; exact this
    have := cycDist_add_symm p q hp_ne_q; omega
  have hut_ne_q : u_t ≠ q := fun h => hnq (by
    have h2 : q = vt1 := congrArg (fun x => nextIdx (nextIdx x)) h
    rw [h2]; exact hv5)
  have hd_qut : cycDist q u_t = ℓ - 2 := by
    have := cycDist_nextIdx_right hℓ q u_t hp_ne_q
    change cycDist q p = cycDist q u_t + 1 at this; omega
  have ht_ne_q : t ≠ q := fun h => hnq (h ▸ hvt)
  have hd_qt : cycDist q t = ℓ - 3 := by
    have := cycDist_nextIdx_right hℓ q t hut_ne_q
    change cycDist q u_t = cycDist q t + 1 at this; omega
  have hall_on_C : ∀ w : W, w ≠ v → w ∈ C.verts := fun w hwv => by
    by_contra hwC
    have hsub : insert v (insert w C.verts) ⊆ Finset.univ := Finset.subset_univ _
    have h1 : v ∉ insert w C.verts := by simp only [Finset.mem_insert, not_or]; exact ⟨hwv.symm, hv⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem hwC, C.card_verts, Finset.card_univ] at hc
    omega
  have hseg_t_iff : ∀ k : Fin ℓ, k ∉ Nv → (segStart Nv hne k = t ↔ k = u_t ∨ k = p ∨ k = q ∨ k = w_t) := by
    intro k hkN
    have hna_not : ∀ a ∈ Nv, nextIdx a ∉ Nv := fun a ha h =>
      max_cycle_no_consec_nbr C hmax hv a (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp h).2
    have h_ut : segStart Nv hne u_t = t := segStart_nextIdx_of_mem hℓ Nv hne ht_mem (hna_not t ht_mem)
    have hpN : p ∉ Nv := fun h => hnp (Finset.mem_filter.mp h).2
    have hqN : q ∉ Nv := fun h => hnq (Finset.mem_filter.mp h).2
    have hwtN : w_t ∉ Nv := fun h => hnwt (Finset.mem_filter.mp h).2
    have h_p : segStart Nv hne p = t := (segStart_nextIdx_of_not_mem hℓ Nv hne hpN).trans h_ut
    have h_q : segStart Nv hne q = t := (segStart_nextIdx_of_not_mem hℓ Nv hne hqN).trans h_p
    have h_wt : segStart Nv hne w_t = t := (segStart_nextIdx_of_not_mem hℓ Nv hne hwtN).trans h_q
    constructor
    · intro hst
      by_contra hnone; push Not at hnone
      have hmin := segStart_min Nv hne k vt1 hv5_mem
      rw [hst] at hmin
      have hdk_rng : 3 ≤ cycDist q k ∧ cycDist q k ≤ ℓ - 3 := by
        have hlt := cycDist_lt (by omega : 0 < ℓ) q k
        have h0 : cycDist q k ≠ 0 := fun h => hnone.2.2.1 ((cycDist_eq_zero_iff _ _).mp h).symm
        have h1 : cycDist q k ≠ 1 := fun h => hnone.2.2.2 (cycDist_eq_of_eq_mod (hd_qw.trans h.symm)).symm
        have h2 : cycDist q k ≠ 2 := fun h => hkN (cycDist_eq_of_eq_mod (hd_qvt1.trans h.symm) ▸ hv5_mem)
        have hm1 : cycDist q k ≠ ℓ - 1 := fun h => hnone.2.1 (cycDist_eq_of_eq_mod (hd_qp.trans h.symm)).symm
        have hm2 : cycDist q k ≠ ℓ - 2 := fun h => hnone.1 (cycDist_eq_of_eq_mod (hd_qut.trans h.symm)).symm
        omega
      have hadd_v := cycDist_add_of_le q vt1 k (by omega)
      have hadd_t := cycDist_add_of_le q k t (by omega)
      have hsym_t := cycDist_add_symm k t (fun h => hkN (h ▸ ht_mem))
      omega
    · rintro (rfl | rfl | rfl | rfl)
      · exact h_ut
      · exact h_p
      · exact h_q
      · exact h_wt
  let S_cut : Finset W := insert (C.f q) (Nv.image C.f)
  have hq_not_Nv : C.f q ∉ Nv.image C.f := by
    intro hm; obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp hm
    exact hnq (C.inj hae ▸ (Finset.mem_filter.mp ha).2)
  have hScut_card : S_cut.card = Nv.card + 1 := by
    rw [Finset.card_insert_of_notMem hq_not_Nv, Finset.card_image_of_injective _ C.inj]
  let Nv_nt := Nv.erase t
  have hNv_nt_card : Nv_nt.card = Nv.card - 1 := Finset.card_erase_of_mem ht_mem
  let e_nt : Nv_nt ≃ Fin (Nv.card - 1) := (Finset.equivFin Nv_nt).trans (finCongr hNv_nt_card)
  have hmem_Nv_of_not_Scut : ∀ k : Fin ℓ, C.f k ∉ S_cut → k ∉ Nv ∧ k ≠ q := fun k hk =>
    ⟨fun hN => hk (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, hN, rfl⟩)),
     fun hkq => hk (hkq ▸ Finset.mem_insert_self _ _)⟩
  have hidx_fn : ∀ w : {w // w ∉ S_cut}, ∃ m : ℕ, m < S_cut.card + 1 ∧
      ((w.1 = v ∧ m = 0) ∨
       (w.1 = C.f w_t ∧ m = 1) ∨
       ((w.1 = C.f u_t ∨ w.1 = C.f p) ∧ m = 2) ∨
       (∃ k : Fin ℓ, ∃ hst : segStart Nv hne k ≠ t, w.1 = C.f k ∧ k ∉ Nv ∧
          m = 3 + (e_nt ⟨segStart Nv hne k, Finset.mem_erase.mpr ⟨hst, segStart_mem Nv hne k⟩⟩).1)) := by
    intro ⟨w, hwS⟩
    by_cases hwv : w = v
    · exact ⟨0, by omega, Or.inl ⟨hwv, rfl⟩⟩
    · obtain ⟨k, rfl⟩ := C.mem_verts.mp (hall_on_C w hwv)
      have ⟨hkN, hkq⟩ := hmem_Nv_of_not_Scut k hwS
      by_cases hst : segStart Nv hne k = t
      · rcases (hseg_t_iff k hkN).mp hst with rfl | rfl | hkq' | rfl
        · exact ⟨2, by omega, Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, rfl⟩))⟩
        · exact ⟨2, by omega, Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, rfl⟩))⟩
        · exact False.elim (hkq hkq')
        · exact ⟨1, by omega, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      · let a : Nv_nt := ⟨segStart Nv hne k, Finset.mem_erase.mpr ⟨hst, segStart_mem Nv hne k⟩⟩
        exact ⟨3 + (e_nt a).1, by have := (e_nt a).2; omega, Or.inr (Or.inr (Or.inr ⟨k, hst, rfl, hkN, rfl⟩))⟩
  let f : {w // w ∉ S_cut} → Fin (S_cut.card + 1) := fun w => ⟨(hidx_fn w).choose, (hidx_fn w).choose_spec.1⟩
  have hf_spec : ∀ w : {w // w ∉ S_cut},
      ((w.1 = v ∧ (f w).1 = 0) ∨
       (w.1 = C.f w_t ∧ (f w).1 = 1) ∨
       ((w.1 = C.f u_t ∨ w.1 = C.f p) ∧ (f w).1 = 2) ∨
       (∃ k : Fin ℓ, ∃ hst : segStart Nv hne k ≠ t, w.1 = C.f k ∧ k ∉ Nv ∧
          (f w).1 = 3 + (e_nt ⟨segStart Nv hne k, Finset.mem_erase.mpr ⟨hst, segStart_mem Nv hne k⟩⟩).1)) :=
    fun w => (hidx_fn w).choose_spec.2
  have hsurj : Function.Surjective f := by
    intro ⟨m, hm⟩
    by_cases hm0 : m = 0
    · have hvS : v ∉ S_cut := by
        intro hmem; rcases Finset.mem_insert.mp hmem with h1 | h2
        · exact hv (h1 ▸ C.mem_verts.mpr ⟨q, rfl⟩)
        · obtain ⟨a, _, hae⟩ := Finset.mem_image.mp h2; exact hv (hae ▸ C.mem_verts.mpr ⟨a, rfl⟩)
      refine ⟨⟨v, hvS⟩, Fin.ext ?_⟩
      dsimp only
      rcases hf_spec ⟨v, hvS⟩ with ⟨_, h0⟩ | ⟨h1, _⟩ | ⟨h2 | h2, _⟩ | ⟨k, _, hk, _⟩
      · omega
      · exact False.elim (hv (by dsimp only at h1; rw [h1]; exact C.mem_verts.mpr ⟨w_t, rfl⟩))
      · exact False.elim (hv (by dsimp only at h2; rw [h2]; exact C.mem_verts.mpr ⟨u_t, rfl⟩))
      · exact False.elim (hv (by dsimp only at h2; rw [h2]; exact C.mem_verts.mpr ⟨p, rfl⟩))
      · exact False.elim (hv (by dsimp only at hk; rw [hk]; exact C.mem_verts.mpr ⟨k, rfl⟩))
    · by_cases hm1 : m = 1
      · have hwtS : C.f w_t ∉ S_cut := by
          intro hmem; rcases Finset.mem_insert.mp hmem with h1 | h2
          · exact nextIdx_ne_self hℓ q (C.inj h1)
          · obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp h2; exact hnwt (C.inj hae ▸ (Finset.mem_filter.mp ha).2)
        refine ⟨⟨C.f w_t, hwtS⟩, Fin.ext ?_⟩
        dsimp only
        rcases hf_spec ⟨C.f w_t, hwtS⟩ with ⟨h0, _⟩ | ⟨_, h1⟩ | ⟨h2 | h2, _⟩ | ⟨k, hst, hk, hkN, _⟩
        · exact False.elim (hv (by dsimp only at h0; rw [← h0]; exact C.mem_verts.mpr ⟨w_t, rfl⟩))
        · omega
        · exact False.elim (by have h := C.inj h2; have := congrArg (cycDist q) h; omega)
        · exact False.elim (by have h := C.inj h2; have := congrArg (cycDist q) h; omega)
        · exact False.elim (hst ((hseg_t_iff k hkN).mpr (Or.inr (Or.inr (Or.inr (C.inj hk).symm)))))
      · by_cases hm2 : m = 2
        · have hpS : C.f p ∉ S_cut := by
            intro hmem; rcases Finset.mem_insert.mp hmem with h1 | h2
            · exact nextIdx_ne_self hℓ p (C.inj h1).symm
            · obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp h2; exact hnp (C.inj hae ▸ (Finset.mem_filter.mp ha).2)
          refine ⟨⟨C.f p, hpS⟩, Fin.ext ?_⟩
          dsimp only
          rcases hf_spec ⟨C.f p, hpS⟩ with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨k, hst, hk, hkN, _⟩
          · exact False.elim (hv (by dsimp only at h0; rw [← h0]; exact C.mem_verts.mpr ⟨p, rfl⟩))
          · exact False.elim (by have h := C.inj h1; have := congrArg (cycDist q) h; omega)
          · omega
          · exact False.elim (hst ((hseg_t_iff k hkN).mpr (Or.inr (Or.inl (C.inj hk).symm))))
        · let a := e_nt.symm ⟨m - 3, by omega⟩
          have ha_nt : a.1 ≠ t := (Finset.mem_erase.mp a.2).1
          have ha_Nv : a.1 ∈ Nv := (Finset.mem_erase.mp a.2).2
          have hna_not_Nv : nextIdx a.1 ∉ Nv := fun h =>
            max_cycle_no_consec_nbr C hmax hv a.1 (Finset.mem_filter.mp ha_Nv).2 (Finset.mem_filter.mp h).2
          have hna_ne_q : nextIdx a.1 ≠ q := fun h => hnp (by have : a.1 = p := nextIdx_injective hℓ h; exact this ▸ (Finset.mem_filter.mp ha_Nv).2)
          have hnaS : C.f (nextIdx a.1) ∉ S_cut := by
            intro hmem; rcases Finset.mem_insert.mp hmem with h1 | h2
            · exact hna_ne_q (C.inj h1)
            · obtain ⟨c, hc, hce⟩ := Finset.mem_image.mp h2; exact hna_not_Nv (C.inj hce ▸ hc)
          have hseg_na : segStart Nv hne (nextIdx a.1) = a.1 :=
            segStart_nextIdx_of_mem hℓ Nv hne ha_Nv hna_not_Nv
          refine ⟨⟨C.f (nextIdx a.1), hnaS⟩, Fin.ext ?_⟩
          dsimp only
          rcases hf_spec ⟨C.f (nextIdx a.1), hnaS⟩ with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2 | h2, _⟩ | ⟨k, hst, hk, hkN, hm_eq⟩
          · exact False.elim (hv (by dsimp only at h0; rw [← h0]; exact C.mem_verts.mpr ⟨nextIdx a.1, rfl⟩))
          · exact False.elim (ha_nt (hseg_na.symm.trans ((hseg_t_iff (nextIdx a.1) hna_not_Nv).mpr (Or.inr (Or.inr (Or.inr (C.inj h1)))))))
          · exact False.elim (ha_nt (nextIdx_injective hℓ (C.inj h2)))
          · exact False.elim (ha_nt (hseg_na.symm.trans ((hseg_t_iff (nextIdx a.1) hna_not_Nv).mpr (Or.inr (Or.inl (C.inj h2))))))
          · have hkeq : k = nextIdx a.1 := (C.inj hk).symm
            have hsubeq : (⟨segStart Nv hne k, Finset.mem_erase.mpr ⟨hst, segStart_mem Nv hne k⟩⟩ : Nv_nt) = a :=
              Subtype.ext (hkeq ▸ hseg_na)
            rw [hm_eq, hsubeq, Equiv.apply_symm_apply]; dsimp; omega
  obtain ⟨x, y, hxy_adj, hxy_ne⟩ := htough S_cut ⟨C.f q, Finset.mem_insert_self _ _⟩ f hsurj
  have hseg_nt_Np_Nm : ∀ k : Fin ℓ, k ∉ Nv → segStart Nv hne k ≠ t →
      k ∈ Nv.image nextIdx ∨ k ∈ Nv.image prevIdx := fun k hkN hst => by
    by_contra hnot; push Not at hnot
    have hkT : k ∈ T_C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, fun hm => by
      rcases Finset.mem_union.mp hm with h1 | h2
      · rcases Finset.mem_union.mp h1 with hN | hP
        · exact hkN hN
        · exact hnot.1 hP
      · exact hnot.2 h2⟩
    rw [hTC_eq] at hkT; simp only [Finset.mem_insert, Finset.mem_singleton] at hkT
    rcases hkT with rfl | rfl
    · exact hst ((hseg_t_iff p hkN).mpr (Or.inr (Or.inl rfl)))
    · exact hst ((hseg_t_iff q hkN).mpr (Or.inr (Or.inr (Or.inl rfl))))
  have hno_cross_NpNm : ∀ k₁ k₂ : Fin ℓ, k₁ ∉ Nv → k₂ ∉ Nv →
      (k₁ ∈ Nv.image nextIdx ∨ k₁ ∈ Nv.image prevIdx) →
      (k₂ ∈ Nv.image nextIdx ∨ k₂ ∈ Nv.image prevIdx) →
      segStart Nv hne k₁ ≠ segStart Nv hne k₂ → ¬ H.Adj (C.f k₁) (C.f k₂) := by
    intro k₁ k₂ _ _ h1 h2 hseg hadj
    rcases h1 with h1p | h1m <;> rcases h2 with h2p | h2m
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1p
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h2p
      exact hL3 _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩))
                _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩)) hadj
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1p
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h2m
      exact hcl2 a ha b hb hseg hadj
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1m
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h2p
      exact hcl2 b hb a ha hseg.symm hadj.symm
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1m
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h2m
      exact hL4_prev _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)))
                     _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩))) hadj
  have hno_v : ∀ z : {w // w ∉ S_cut}, ∀ z' : {w // w ∉ S_cut}, z.1 = v → ¬ H.Adj z.1 z'.1 := fun z z' hzv hadj => by
    rw [hzv] at hadj
    have hz'C : z'.1 ∈ C.verts := hall_on_C z'.1 (fun h => H.loopless.irrefl v (h ▸ hadj))
    obtain ⟨k, hk⟩ := C.mem_verts.mp hz'C
    exact z'.2 (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk ▸ hadj⟩, hk⟩))
  have hp_adj_other : H.Adj (C.f p) (C.f w_t) ∨ ∃ k : Fin ℓ, k ∉ Nv ∧ segStart Nv hne k ≠ t ∧ H.Adj (C.f p) (C.f k) := by
    have h_ut_in_Np : u_t ∈ Nv.image nextIdx := Finset.mem_image.mpr ⟨t, ht_mem, rfl⟩
    have h_wt_in_Nm : w_t ∈ Nv.image prevIdx := Finset.mem_image.mpr ⟨vt1, hv5_mem, prevIdx_nextIdx hℓ w_t⟩
    have h_ut_notN : u_t ∉ Nv := fun h => hnut (Finset.mem_filter.mp h).2
    have h_wt_notN : w_t ∉ Nv := fun h => hnwt (Finset.mem_filter.mp h).2
    have h_ut_seg : segStart Nv hne u_t = t := (hseg_t_iff u_t h_ut_notN).mpr (Or.inl rfl)
    have h_wt_seg : segStart Nv hne w_t = t := (hseg_t_iff w_t h_wt_notN).mpr (Or.inr (Or.inr (Or.inr rfl)))
    rcases hf_spec x with ⟨hxv, _⟩ | ⟨hxwt, hx1⟩ | ⟨hxut | hxp, hx2⟩ | ⟨kx, hkx_st, hxk, hkxN, hx3⟩
    · exact False.elim (hno_v x y hxv hxy_adj)
    · rcases hf_spec y with ⟨hyv, _⟩ | ⟨_, hy1⟩ | ⟨hyut | hyp, _⟩ | ⟨ky, hky_st, hyk, hkyN, _⟩
      · exact False.elim (hno_v y x hyv hxy_adj.symm)
      · exact False.elim (hxy_ne (Fin.ext (hx1.trans hy1.symm)))
      · exact False.elim (hnot_ut_wt (hxwt ▸ hyut ▸ hxy_adj.symm))
      · exact Or.inl (hxwt ▸ hyp ▸ hxy_adj.symm)
      · exact False.elim (hno_cross_NpNm w_t ky h_wt_notN hkyN (Or.inr h_wt_in_Nm)
          (hseg_nt_Np_Nm ky hkyN hky_st) (h_wt_seg.symm ▸ hky_st.symm) (hxwt ▸ hyk ▸ hxy_adj))
    · rcases hf_spec y with ⟨hyv, _⟩ | ⟨hywt, _⟩ | ⟨_, hy2⟩ | ⟨ky, hky_st, hyk, hkyN, _⟩
      · exact False.elim (hno_v y x hyv hxy_adj.symm)
      · exact False.elim (hnot_ut_wt (hxut ▸ hywt ▸ hxy_adj))
      · exact False.elim (hxy_ne (Fin.ext (hx2.trans hy2.symm)))
      · exact False.elim (hno_cross_NpNm u_t ky h_ut_notN hkyN (Or.inl h_ut_in_Np)
          (hseg_nt_Np_Nm ky hkyN hky_st) (h_ut_seg.symm ▸ hky_st.symm) (hxut ▸ hyk ▸ hxy_adj))
    · rcases hf_spec y with ⟨hyv, _⟩ | ⟨hywt, _⟩ | ⟨_, hy2⟩ | ⟨ky, hky_st, hyk, hkyN, _⟩
      · exact False.elim (hno_v y x hyv hxy_adj.symm)
      · exact Or.inl (hxp ▸ hywt ▸ hxy_adj)
      · exact False.elim (hxy_ne (Fin.ext (hx2.trans hy2.symm)))
      · exact Or.inr ⟨ky, hkyN, hky_st, hxp ▸ hyk ▸ hxy_adj⟩
    · rcases hf_spec y with ⟨hyv, _⟩ | ⟨hywt, _⟩ | ⟨hyut | hyp, _⟩ | ⟨ky, hky_st, hyk, hkyN, hy3⟩
      · exact False.elim (hno_v y x hyv hxy_adj.symm)
      · exact False.elim (hno_cross_NpNm kx w_t hkxN h_wt_notN (hseg_nt_Np_Nm kx hkxN hkx_st)
          (Or.inr h_wt_in_Nm) (h_wt_seg.symm ▸ hkx_st) (hxk ▸ hywt ▸ hxy_adj))
      · exact False.elim (hno_cross_NpNm kx u_t hkxN h_ut_notN (hseg_nt_Np_Nm kx hkxN hkx_st)
          (Or.inl h_ut_in_Np) (h_ut_seg.symm ▸ hkx_st) (hxk ▸ hyut ▸ hxy_adj))
      · exact Or.inr ⟨kx, hkxN, hkx_st, hxk ▸ hyp ▸ hxy_adj.symm⟩
      · have hseg_ne : segStart Nv hne kx ≠ segStart Nv hne ky := fun h => by
          have hsubeq : (⟨segStart Nv hne kx, Finset.mem_erase.mpr ⟨hkx_st, segStart_mem Nv hne kx⟩⟩ : Nv_nt) =
                        ⟨segStart Nv hne ky, Finset.mem_erase.mpr ⟨hky_st, segStart_mem Nv hne ky⟩⟩ := Subtype.ext h
          exact hxy_ne (Fin.ext (by rw [hx3, hy3, hsubeq]))
        exact False.elim (hno_cross_NpNm kx ky hkxN hkyN (hseg_nt_Np_Nm kx hkxN hkx_st)
          (hseg_nt_Np_Nm ky hkyN hky_st) hseg_ne (hxk ▸ hyk ▸ hxy_adj))
  rcases hp_adj_other with hp_wt | ⟨k, hkN, hkst, hpk⟩
  · exact ⟨vt1, hv5_mem, by rw [prevIdx_nextIdx hℓ]; exact hp_wt⟩
  · rcases hseg_nt_Np_Nm k hkN hkst with hkp | hkm
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hkp
      have ha_ne_t : a ≠ t := fun h => hkst ((hseg_t_iff (nextIdx a) hkN).mpr (Or.inl (congrArg nextIdx h)))
      exact False.elim (hoa9_case1_false H htough C hmax hdom_all hℓ_lt hσ3_ge hsigma3
        hμ_max hμ_ge hcontra hv hdegv hdegv2 ht_mem hTC_eq_raw hv5_mem ha ha_ne_t hpk.symm)
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hkm
      exact ⟨b, hb, hpk⟩

end Case2Splices

end WOWII190
