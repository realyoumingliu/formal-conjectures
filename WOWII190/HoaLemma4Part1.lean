import WOWII190.BMSVLemma8

namespace WOWII190

open SimpleGraph Finset Classical

variable {W : Type*} [Fintype W] [DecidableEq W]

/-! ## Hoa (1998) Lemma 4 Part 1: Splices V, (4a) + Reusable Block-Nodup / Interval Bounds (0 sorry) -/

lemma prevIdx_ne_self {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (i : Fin ℓ) : prevIdx i ≠ i := fun h =>
  nextIdx_ne_self hℓ (prevIdx i) (by rw [nextIdx_prevIdx hℓ, h])

lemma prevIdx_ne_nextIdx {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (i : Fin ℓ) : prevIdx i ≠ nextIdx i := by
  intro heq
  have h1 : cycDist (prevIdx i) i = 1 := by
    have := cycDist_nextIdx_right hℓ (prevIdx i) (prevIdx i) (nextIdx_ne_self hℓ _)
    rw [cycDist_self, nextIdx_prevIdx hℓ] at this; exact this
  have h2 : cycDist i (nextIdx i) = 1 := by
    have := cycDist_nextIdx_right hℓ i i (nextIdx_ne_self hℓ _); rw [cycDist_self] at this; exact this
  have h4 := cycDist_add_symm (prevIdx i) i (prevIdx_ne_self hℓ i)
  have h5 : cycDist i (prevIdx i) = ℓ - 1 := by omega
  rw [heq] at h5; omega

lemma cycDist_eq_of_eq_mod {ℓ : ℕ} {a b c : Fin ℓ} (h : cycDist a b = cycDist a c) : b = c := by
  apply Fin.ext
  rw [← add_cycDist_mod a b, h, add_cycDist_mod a c]

omit [Fintype W] [DecidableEq W] in
lemma CycleVec.adj_prev {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ) (i : Fin ℓ) :
    H.Adj (C.f (prevIdx i)) (C.f i) := by
  have hstep := C.adj (prevIdx i)
  have hEq : (⟨((prevIdx i).1 + 1) % ℓ, Nat.mod_lt _ (by have := C.hm; omega)⟩ : Fin ℓ) = i :=
    nextIdx_prevIdx C.hm i
  simpa only [hEq] using hstep

omit [Fintype W] [DecidableEq W] in
/-- **Coordinate interval characterization of `arcFwd C p q` measured from `base`**:
If `cycDist base p ≤ cycDist base q`, then every `C.f k ∈ arcFwd C p q` satisfies
`cycDist base p ≤ cycDist base k ≤ cycDist base q`. -/
lemma mem_arcFwd_cycDist_bounds {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ)
    {base p q k : Fin ℓ} (hpq : cycDist base p ≤ cycDist base q)
    (hk : C.f k ∈ arcFwd C p q) :
    cycDist base p ≤ cycDist base k ∧ cycDist base k ≤ cycDist base q := by
  have hℓ := C.hm
  rw [mem_arcFwd_iff] at hk
  obtain ⟨m, hm, hle⟩ := hk
  have hmk : m = k := C.inj hm
  subst hmk
  have htri := cycDist_add_of_le base p q hpq
  have hlt_q : cycDist base q < ℓ := cycDist_lt (by omega) base q
  have hlt_m : cycDist p m < ℓ := cycDist_lt (by omega) p m
  have hmod : (base.1 + (cycDist base p + cycDist p m)) % ℓ = m.1 := by
    rw [← add_assoc, Nat.add_mod, add_cycDist_mod base p, Nat.mod_eq_of_lt hlt_m, add_cycDist_mod p m]
  have hshift : shiftFwd (by omega) base (cycDist base p + cycDist p m) = m := Fin.ext hmod
  have hdm : cycDist base m = cycDist base p + cycDist p m := by
    calc cycDist base m = cycDist base (shiftFwd (by omega) base _) := by rw [hshift]
      _ = cycDist base p + cycDist p m := cycDist_shiftFwd (by omega) _ (by omega)
  omega

omit [Fintype W] [DecidableEq W] in
lemma mem_arcRev_cycDist_bounds {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ)
    {base p q k : Fin ℓ} (hpq : cycDist base p ≤ cycDist base q)
    (hk : C.f k ∈ arcRev C q p) :
    cycDist base p ≤ cycDist base k ∧ cycDist base k ≤ cycDist base q := by
  dsimp only [arcRev] at hk; rw [List.mem_reverse] at hk
  exact mem_arcFwd_cycDist_bounds C hpq hk

omit [Fintype W] in
/-- **Hoa4 Splice V**: If `u_i = C.f i` is a 1-segment of `v ∉ C.verts` (`v ~ prevIdx i`, `v ~ nextIdx i`),
and `u_i ~ C.f b` with `b ≠ prevIdx i`, then `¬ H.Adj v (C.f (nextIdx b))`. -/
lemma hoa4_splice_v_not_adj_succ {H : SimpleGraph W} {ℓ : ℕ}
    (C : CycleVec H ℓ) (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    {v : W} (hv : v ∉ C.verts) {i b : Fin ℓ}
    (hv_prev : H.Adj v (C.f (prevIdx i)))
    (hv_next : H.Adj v (C.f (nextIdx i)))
    (hb_ne_prev : b ≠ prevIdx i)
    (hub : H.Adj (C.f i) (C.f b)) :
    ¬ H.Adj v (C.f (nextIdx b)) := by
  intro hv_nb
  have hℓ := C.hm
  have hb_ne_i : b ≠ i := fun h => H.loopless.irrefl (C.f i) (h ▸ hub)
  by_cases hb_next : b = nextIdx i
  · rw [hb_next] at hv_nb
    exact max_cycle_no_consec_nbr C hmax hv (nextIdx i) hv_next hv_nb
  · let vi := prevIdx i
    let vi1 := nextIdx i
    let a1 := arcFwd C (nextIdx b) vi
    let a2 := arcRev C b vi1
    let L : List W := [v] ++ a1 ++ [C.f i] ++ a2
    have hne1 : a1 ≠ [] := by intro h; have := congrArg List.length h; simp [a1, arcFwd_length] at this
    have hne2 : a2 ≠ [] := by intro h; have := congrArg List.length h; simp [a2, arcRev_length] at this
    have hd_vi1_i : cycDist vi1 i = ℓ - 1 := by
      have h1 : cycDist i vi1 = 1 := by
        have := cycDist_nextIdx_right hℓ i i (nextIdx_ne_self hℓ i); rw [cycDist_self] at this; exact this
      have := cycDist_add_symm i vi1 (nextIdx_ne_self hℓ i).symm; omega
    have hd_vi1_vi : cycDist vi1 vi = ℓ - 2 := by
      have h := cycDist_prevIdx_right hℓ vi1 i (nextIdx_ne_self hℓ i)
      change cycDist vi1 vi + 1 = cycDist vi1 i at h
      omega
    have hd_vi1_b_pos : 1 ≤ cycDist vi1 b := by
      by_contra h0; exact hb_next ((cycDist_eq_zero_iff vi1 b).mp (by omega)).symm
    have hd_vi1_b_lt_vi : cycDist vi1 b < ℓ - 2 := by
      have hlt := cycDist_lt (by omega : 0 < ℓ) vi1 b
      have hne1' : cycDist vi1 b ≠ ℓ - 1 := fun heq => hb_ne_i (cycDist_eq_of_eq_mod (heq.trans hd_vi1_i.symm))
      have hne2' : cycDist vi1 b ≠ ℓ - 2 := fun heq => hb_ne_prev (cycDist_eq_of_eq_mod (heq.trans hd_vi1_vi.symm))
      omega
    have hnb_ne_vi1 : nextIdx b ≠ vi1 := fun h => hb_ne_i (nextIdx_injective hℓ h)
    have hd_vi1_nb : cycDist vi1 (nextIdx b) = cycDist vi1 b + 1 :=
      cycDist_nextIdx_right hℓ vi1 b hnb_ne_vi1
    have htri := cycDist_add_of_le vi1 (nextIdx b) vi (by omega)
    have hlenL : L.length = ℓ + 1 := by
      simp only [L, a1, a2, List.length_append, List.length_singleton, arcFwd_length, arcRev_length]; omega
    have hneL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL
    have hd_21 : List.Disjoint a2 a1 :=
      disjoint_arcRev_arcFwd C (by omega : cycDist vi1 b < cycDist vi1 (nextIdx b))
        (by omega : cycDist vi1 (nextIdx b) ≤ cycDist vi1 vi)
    have hi_not_a1 : C.f i ∉ a1 := fun h => by
      have := mem_arcFwd_cycDist_bounds C (base := vi1) (by omega) h; omega
    have hi_not_a2 : C.f i ∉ a2 := fun h => by
      have := mem_arcRev_cycDist_bounds C (base := vi1) (by rw [cycDist_self]; exact Nat.zero_le _) h; omega
    have hnodupL : L.Nodup := by
      dsimp only [L]
      rw [List.nodup_append, List.nodup_append, List.nodup_append]
      refine ⟨⟨⟨List.nodup_singleton v, arcFwd_nodup C (nextIdx b) vi, ?_⟩,
        List.nodup_singleton (C.f i), ?_⟩, arcRev_nodup C b vi1, ?_⟩
      · intro x hx y hy hxy; subst hxy; simp at hx; subst hx; exact not_mem_arcFwd_of_not_mem_verts C hv _ _ hy
      · intro x hx y hy hxy; subst hxy; simp at hy; subst hy
        rcases List.mem_append.mp hx with hx0 | hx1
        · simp at hx0; exact hv (hx0 ▸ C.mem_verts.mpr ⟨i, rfl⟩)
        · exact hi_not_a1 hx1
      · intro x hx y hy hxy; subst hxy
        rcases List.mem_append.mp hx with hx01 | hx2
        · rcases List.mem_append.mp hx01 with hx0 | hx1
          · simp at hx0; subst hx0; exact not_mem_arcRev_of_not_mem_verts C hv _ _ hy
          · exact hd_21 hy hx1
        · simp at hx2; subst hx2; exact hi_not_a2 hy
    have hc1 : ([v] ++ a1).IsChain H.Adj :=
      isChain_append_of_adj (List.isChain_singleton v) (arcFwd_isChain C (nextIdx b) vi)
        (List.cons_ne_nil _ _) hne1 (by simp [a1, arcFwd_head]; exact hv_nb)
    have hc2 : ([v] ++ a1 ++ [C.f i]).IsChain H.Adj :=
      isChain_append_of_adj hc1 (List.isChain_singleton (C.f i))
        (by simp) (List.cons_ne_nil _ _) (by
          rw [List.getLast_append_of_ne_nil _ hne1]; simp [a1, arcFwd_getLast, vi]; exact C.adj_prev i)
    have hcL : L.IsChain H.Adj :=
      isChain_append_of_adj hc2 (arcRev_isChain C b vi1)
        (by simp) hne2 (by
          rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; simp [a2, arcRev_head]; exact hub)
    have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
      have hlast : L.getLast hneL = C.f vi1 := by
        dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hne2]; exact arcRev_getLast C _ _
      have hhead : L.head hneL = v := by dsimp only [L]; simp
      rw [hlast, hhead]; exact hv_next.symm
    have hC' := CycleVec.ofList L (by omega) hnodupL hcL hwrapL
    rw [hlenL] at hC'
    exact (hmax (ℓ + 1) (by omega)).false hC'

omit [Fintype W] in
/-- **Hoa4 Splice (4a)**: For `i ∈ S_idx`, `v ~ C.f a` (`a ≠ prevIdx i`), `C.f i ~ C.f b` (`b ≠ prevIdx i`), `a ≠ b`:
`¬ H.Adj (C.f (nextIdx a)) (C.f (nextIdx b))`. -/
lemma hoa4_splice_4a {H : SimpleGraph W} {ℓ : ℕ}
    (C : CycleVec H ℓ) (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    {v : W} (hv : v ∉ C.verts) {i a b : Fin ℓ}
    (hv_prev : H.Adj v (C.f (prevIdx i)))
    (hv_next : H.Adj v (C.f (nextIdx i)))
    (ha : H.Adj v (C.f a)) (hb : H.Adj (C.f i) (C.f b))
    (ha_ne_prev : a ≠ prevIdx i) (hb_ne_prev : b ≠ prevIdx i)
    (hab : a ≠ b) :
    ¬ H.Adj (C.f (nextIdx a)) (C.f (nextIdx b)) := by
  intro hna_nb
  have hℓ := C.hm
  let vi := prevIdx i
  let vi1 := nextIdx i
  have ha_ne_i : a ≠ i := fun h =>
    max_cycle_no_consec_nbr C hmax hv (prevIdx i) hv_prev (by rw [nextIdx_prevIdx hℓ, ← h]; exact ha)
  have hb_ne_i : b ≠ i := fun h => H.loopless.irrefl (C.f i) (h ▸ hb)
  have ha_ne_vi1 : a ≠ vi1 := fun h => by
    let Ci := C.swapAt v hv i hv_prev.symm hv_next
    have hui_not : C.f i ∉ Ci.verts := C.not_mem_swapAt_verts v hv i hv_prev.symm hv_next
    have hCi_vi1 : Ci.f vi1 = C.f vi1 := if_neg (nextIdx_ne_self hℓ i)
    have hCi_b : Ci.f b = C.f b := if_neg hb_ne_i
    have hCi_nvi1 : Ci.f (nextIdx vi1) = C.f (nextIdx vi1) := by
      refine if_neg (fun heq => ?_)
      have hprev : vi1 = prevIdx i := by rw [← heq, prevIdx_nextIdx hℓ]
      exact prevIdx_ne_nextIdx hℓ i hprev.symm
    have hCi_nb : Ci.f (nextIdx b) = C.f (nextIdx b) :=
      if_neg (fun heq => hb_ne_prev (by rw [← heq, prevIdx_nextIdx hℓ]))
    have hu_vi1 : H.Adj (C.f i) (Ci.f vi1) := by rw [hCi_vi1]; exact C.adj i
    have hu_b : H.Adj (C.f i) (Ci.f b) := by rw [hCi_b]; exact hb
    have hne_vi1_b : vi1 ≠ b := by rw [← h]; exact hab
    have hbad : H.Adj (Ci.f (nextIdx vi1)) (Ci.f (nextIdx b)) := by
      rw [hCi_nvi1, hCi_nb, ← h]; exact hna_nb
    exact max_cycle_succ_not_adj Ci hmax hui_not hne_vi1_b hu_vi1 hu_b hbad
  have ha_ne_nb : a ≠ nextIdx b := fun h =>
    hoa4_splice_v_not_adj_succ C hmax hv hv_prev hv_next hb_ne_prev hb (h ▸ ha)
  have hd_vi1_i : cycDist vi1 i = ℓ - 1 := by
    have h1 : cycDist i vi1 = 1 := by
      have := cycDist_nextIdx_right hℓ i i (nextIdx_ne_self hℓ i); rw [cycDist_self] at this; exact this
    have := cycDist_add_symm i vi1 (nextIdx_ne_self hℓ i).symm; omega
  have hd_vi1_vi : cycDist vi1 vi = ℓ - 2 := by
    have h := cycDist_prevIdx_right hℓ vi1 i (nextIdx_ne_self hℓ i)
    change cycDist vi1 vi + 1 = cycDist vi1 i at h
    omega
  have hd_vi1_a_pos : 1 ≤ cycDist vi1 a := by
    by_contra h0; exact ha_ne_vi1 ((cycDist_eq_zero_iff vi1 a).mp (by omega)).symm
  have hd_vi1_a_lt : cycDist vi1 a < ℓ - 2 := by
    have hlt := cycDist_lt (by omega : 0 < ℓ) vi1 a
    have h1 : cycDist vi1 a ≠ ℓ - 1 := fun h => ha_ne_i (cycDist_eq_of_eq_mod (h.trans hd_vi1_i.symm))
    have h2 : cycDist vi1 a ≠ ℓ - 2 := fun h => ha_ne_prev (cycDist_eq_of_eq_mod (h.trans hd_vi1_vi.symm))
    omega
  have hd_vi1_b_lt : cycDist vi1 b < ℓ - 2 := by
    have hlt := cycDist_lt (by omega : 0 < ℓ) vi1 b
    have h1 : cycDist vi1 b ≠ ℓ - 1 := fun h => hb_ne_i (cycDist_eq_of_eq_mod (h.trans hd_vi1_i.symm))
    have h2 : cycDist vi1 b ≠ ℓ - 2 := fun h => hb_ne_prev (cycDist_eq_of_eq_mod (h.trans hd_vi1_vi.symm))
    omega
  have hna_ne_vi1 : nextIdx a ≠ vi1 := fun h => ha_ne_i (nextIdx_injective hℓ h)
  have hnb_ne_vi1 : nextIdx b ≠ vi1 := fun h => hb_ne_i (nextIdx_injective hℓ h)
  have hd_vi1_na : cycDist vi1 (nextIdx a) = cycDist vi1 a + 1 := cycDist_nextIdx_right hℓ vi1 a hna_ne_vi1
  have hd_vi1_nb : cycDist vi1 (nextIdx b) = cycDist vi1 b + 1 := cycDist_nextIdx_right hℓ vi1 b hnb_ne_vi1
  have hd_ne_ab : cycDist vi1 a ≠ cycDist vi1 b := fun h => hab (cycDist_eq_of_eq_mod h)
  rcases lt_or_gt_of_ne hd_ne_ab with hab_lt | hba_lt
  · let p1 := arcRev C vi (nextIdx b)
    let p2 := arcFwd C (nextIdx a) b
    let p3 := arcFwd C vi1 a
    let L : List W := [v] ++ p1 ++ p2 ++ [C.f i] ++ p3
    have hne1 : p1 ≠ [] := by intro h; have := congrArg List.length h; simp [p1, arcRev_length] at this
    have hne2 : p2 ≠ [] := by intro h; have := congrArg List.length h; simp [p2, arcFwd_length] at this
    have hne3 : p3 ≠ [] := by intro h; have := congrArg List.length h; simp [p3, arcFwd_length] at this
    have ht1 := cycDist_add_of_le vi1 (nextIdx b) vi (by omega)
    have ht2 := cycDist_add_of_le vi1 (nextIdx a) b (by omega)
    have hlenL : L.length = ℓ + 1 := by
      simp only [L, p1, p2, p3, List.length_append, List.length_singleton, arcRev_length, arcFwd_length]; omega
    have hneL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL
    have hd_32 : List.Disjoint p3 p2 :=
      disjoint_arcFwd_of_cyclic_order C (by omega : cycDist vi1 a < cycDist vi1 (nextIdx a)) (by omega)
    have hd_31 : List.Disjoint p3 p1 := by
      intro x hx3 hx1; dsimp only [p1, arcRev] at hx1; rw [List.mem_reverse] at hx1
      exact disjoint_arcFwd_of_cyclic_order C (by omega : cycDist vi1 a < cycDist vi1 (nextIdx b)) (by omega) hx3 hx1
    have hd_21 : List.Disjoint p2 p1 := by
      intro x hx2 hx1
      have ⟨k, hk, _⟩ := (mem_arcFwd_iff C (nextIdx a) b x).mp hx2
      subst hk
      have h1 := mem_arcRev_cycDist_bounds C (base := vi1) (by omega) hx1
      have h2 := mem_arcFwd_cycDist_bounds C (base := vi1) (by omega) hx2
      omega
    have hi_not_p1 : C.f i ∉ p1 := fun h => by have := mem_arcRev_cycDist_bounds C (base := vi1) (by omega) h; omega
    have hi_not_p2 : C.f i ∉ p2 := fun h => by have := mem_arcFwd_cycDist_bounds C (base := vi1) (by omega) h; omega
    have hi_not_p3 : C.f i ∉ p3 := fun h => by
      have := mem_arcFwd_cycDist_bounds C (base := vi1) (by rw [cycDist_self]; exact Nat.zero_le _) h; omega
    have hnodupL : L.Nodup := by
      dsimp only [L]
      rw [List.nodup_append, List.nodup_append, List.nodup_append, List.nodup_append]
      refine ⟨⟨⟨⟨List.nodup_singleton v, arcRev_nodup C vi (nextIdx b), ?_⟩,
        arcFwd_nodup C (nextIdx a) b, ?_⟩, List.nodup_singleton (C.f i), ?_⟩, arcFwd_nodup C vi1 a, ?_⟩
      · intro x hx y hy hxy; subst hxy; simp at hx; subst hx; exact not_mem_arcRev_of_not_mem_verts C hv _ _ hy
      · intro x hx y hy hxy; subst hxy
        rcases List.mem_append.mp hx with hx0 | hx1
        · simp at hx0; subst hx0; exact not_mem_arcFwd_of_not_mem_verts C hv _ _ hy
        · exact hd_21 hy hx1
      · intro x hx y hy hxy; subst hxy; simp at hy; subst hy
        rcases List.mem_append.mp hx with hx01 | hx2
        · rcases List.mem_append.mp hx01 with hx0 | hx1
          · simp at hx0; exact hv (hx0 ▸ C.mem_verts.mpr ⟨i, rfl⟩)
          · exact hi_not_p1 hx1
        · exact hi_not_p2 hx2
      · intro x hx y hy hxy; subst hxy
        rcases List.mem_append.mp hx with hx012 | hx3
        · rcases List.mem_append.mp hx012 with hx01 | hx2
          · rcases List.mem_append.mp hx01 with hx0 | hx1
            · simp at hx0; subst hx0; exact not_mem_arcFwd_of_not_mem_verts C hv _ _ hy
            · exact hd_31 hy hx1
          · exact hd_32 hy hx2
        · simp at hx3; subst hx3; exact hi_not_p3 hy
    have hc1 : ([v] ++ p1).IsChain H.Adj :=
      isChain_append_of_adj (List.isChain_singleton v) (arcRev_isChain C vi (nextIdx b))
        (List.cons_ne_nil _ _) hne1 (by simp [p1, arcRev_head, vi]; exact hv_prev)
    have hc2 : ([v] ++ p1 ++ p2).IsChain H.Adj :=
      isChain_append_of_adj hc1 (arcFwd_isChain C (nextIdx a) b)
        (by simp) hne2 (by rw [List.getLast_append_of_ne_nil _ hne1]; simp [p1, p2, arcRev_getLast, arcFwd_head]; exact hna_nb.symm)
    have hc3 : ([v] ++ p1 ++ p2 ++ [C.f i]).IsChain H.Adj :=
      isChain_append_of_adj hc2 (List.isChain_singleton (C.f i))
        (by simp) (List.cons_ne_nil _ _) (by rw [List.getLast_append_of_ne_nil _ hne2]; simp [p2, arcFwd_getLast]; exact hb.symm)
    have hcL : L.IsChain H.Adj :=
      isChain_append_of_adj hc3 (arcFwd_isChain C vi1 a)
        (by simp) hne3 (by
          rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; simp [p3, arcFwd_head, vi1]; exact C.adj i)
    have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
      have hlast : L.getLast hneL = C.f a := by
        dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hne3]; exact arcFwd_getLast C _ _
      have hhead : L.head hneL = v := by dsimp only [L]; simp
      rw [hlast, hhead]; exact ha.symm
    have hC' := CycleVec.ofList L (by omega) hnodupL hcL hwrapL
    rw [hlenL] at hC'
    exact (hmax (ℓ + 1) (by omega)).false hC'
  · let p1 := arcFwd C vi1 b
    let p2 := arcRev C vi (nextIdx a)
    let p3 := arcFwd C (nextIdx b) a
    let L : List W := [v] ++ p1 ++ [C.f i] ++ p2 ++ p3
    have hne1 : p1 ≠ [] := by intro h; have := congrArg List.length h; simp [p1, arcFwd_length] at this
    have hne2 : p2 ≠ [] := by intro h; have := congrArg List.length h; simp [p2, arcRev_length] at this
    have hne3 : p3 ≠ [] := by intro h; have := congrArg List.length h; simp [p3, arcFwd_length] at this
    have ht2 := cycDist_add_of_le vi1 (nextIdx a) vi (by omega)
    have ht3 := cycDist_add_of_le vi1 (nextIdx b) a (by omega)
    have hlenL : L.length = ℓ + 1 := by
      simp only [L, p1, p2, p3, List.length_append, List.length_singleton, arcFwd_length, arcRev_length]; omega
    have hneL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL
    have hd_13 : List.Disjoint p1 p3 :=
      disjoint_arcFwd_of_cyclic_order C (by omega : cycDist vi1 b < cycDist vi1 (nextIdx b)) (by omega)
    have hd_12 : List.Disjoint p1 p2 := by
      intro x hx1 hx2; dsimp only [p2, arcRev] at hx2; rw [List.mem_reverse] at hx2
      exact disjoint_arcFwd_of_cyclic_order C (by omega : cycDist vi1 b < cycDist vi1 (nextIdx a)) (by omega) hx1 hx2
    have hd_32 : List.Disjoint p3 p2 := by
      intro x hx3 hx2
      have ⟨k, hk, _⟩ := (mem_arcFwd_iff C (nextIdx b) a x).mp hx3
      subst hk
      have h1 := mem_arcRev_cycDist_bounds C (base := vi1) (by omega) hx2
      have h2 := mem_arcFwd_cycDist_bounds C (base := vi1) (by omega) hx3
      omega
    have hi_not_p1 : C.f i ∉ p1 := fun h => by
      have := mem_arcFwd_cycDist_bounds C (base := vi1) (by rw [cycDist_self]; exact Nat.zero_le _) h; omega
    have hi_not_p2 : C.f i ∉ p2 := fun h => by have := mem_arcRev_cycDist_bounds C (base := vi1) (by omega) h; omega
    have hi_not_p3 : C.f i ∉ p3 := fun h => by have := mem_arcFwd_cycDist_bounds C (base := vi1) (by omega) h; omega
    have hnodupL : L.Nodup := by
      dsimp only [L]
      rw [List.nodup_append, List.nodup_append, List.nodup_append, List.nodup_append]
      refine ⟨⟨⟨⟨List.nodup_singleton v, arcFwd_nodup C vi1 b, ?_⟩,
        List.nodup_singleton (C.f i), ?_⟩, arcRev_nodup C vi (nextIdx a), ?_⟩, arcFwd_nodup C (nextIdx b) a, ?_⟩
      · intro x hx y hy hxy; subst hxy; simp at hx; subst hx; exact not_mem_arcFwd_of_not_mem_verts C hv _ _ hy
      · intro x hx y hy hxy; subst hxy; simp at hy; subst hy
        rcases List.mem_append.mp hx with hx0 | hx1
        · simp at hx0; exact hv (hx0 ▸ C.mem_verts.mpr ⟨i, rfl⟩)
        · exact hi_not_p1 hx1
      · intro x hx y hy hxy; subst hxy
        rcases List.mem_append.mp hx with hx01 | hx2
        · rcases List.mem_append.mp hx01 with hx0 | hx1
          · simp at hx0; subst hx0; exact not_mem_arcRev_of_not_mem_verts C hv _ _ hy
          · exact hd_12 hx1 hy
        · simp at hx2; subst hx2; exact hi_not_p2 hy
      · intro x hx y hy hxy; subst hxy
        rcases List.mem_append.mp hx with hx012 | hx3
        · rcases List.mem_append.mp hx012 with hx01 | hx2
          · rcases List.mem_append.mp hx01 with hx0 | hx1
            · simp at hx0; subst hx0; exact not_mem_arcFwd_of_not_mem_verts C hv _ _ hy
            · exact hd_13 hx1 hy
          · simp at hx2; subst hx2; exact hi_not_p3 hy
        · exact hd_32 hy hx3
    have hc1 : ([v] ++ p1).IsChain H.Adj :=
      isChain_append_of_adj (List.isChain_singleton v) (arcFwd_isChain C vi1 b)
        (List.cons_ne_nil _ _) hne1 (by simp [p1, arcFwd_head, vi1]; exact hv_next)
    have hc2 : ([v] ++ p1 ++ [C.f i]).IsChain H.Adj :=
      isChain_append_of_adj hc1 (List.isChain_singleton (C.f i))
        (by simp) (List.cons_ne_nil _ _) (by rw [List.getLast_append_of_ne_nil _ hne1]; simp [p1, arcFwd_getLast]; exact hb.symm)
    have hc3 : ([v] ++ p1 ++ [C.f i] ++ p2).IsChain H.Adj :=
      isChain_append_of_adj hc2 (arcRev_isChain C vi (nextIdx a))
        (by simp) hne2 (by
          rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; simp [p2, arcRev_head, vi]
          exact (C.adj_prev i).symm)
    have hcL : L.IsChain H.Adj :=
      isChain_append_of_adj hc3 (arcFwd_isChain C (nextIdx b) a)
        (by simp) hne3 (by rw [List.getLast_append_of_ne_nil _ hne2]; simp [p2, p3, arcRev_getLast, arcFwd_head]; exact hna_nb)
    have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
      have hlast : L.getLast hneL = C.f a := by
        dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hne3]; exact arcFwd_getLast C _ _
      have hhead : L.head hneL = v := by dsimp only [L]; simp
      rw [hlast, hhead]; exact ha.symm
    have hC' := CycleVec.ofList L (by omega) hnodupL hcL hwrapL
    rw [hlenL] at hC'
    exact (hmax (ℓ + 1) (by omega)).false hC'

omit [Fintype W] in
lemma nodup_concat_of_pairwise_disj {α : Type*} :
    ∀ (Bs : List (List α)),
      (∀ B ∈ Bs, B.Nodup) →
      Bs.Pairwise List.Disjoint →
      Bs.flatten.Nodup
  | [], _, _ => List.nodup_nil
  | B :: rest, hnd, hpw => by
      simp only [List.flatten_cons, List.nodup_append]
      rw [List.pairwise_cons] at hpw
      refine ⟨hnd B (List.mem_cons_self ..),
        nodup_concat_of_pairwise_disj rest (fun X hX => hnd X (List.mem_cons_of_mem _ hX)) hpw.2, ?_⟩
      intro x hx y hy hxy; subst hxy
      rw [List.mem_flatten] at hy
      obtain ⟨Y, hY, hxY⟩ := hy
      exact hpw.1 Y hY hx hxY

end WOWII190
