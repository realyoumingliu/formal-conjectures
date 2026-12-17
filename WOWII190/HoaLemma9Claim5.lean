import WOWII190.HoaLemma9Part1

namespace WOWII190

open SimpleGraph Finset Classical

variable {W : Type*} [Fintype W] [DecidableEq W]

/-! ## Hoa (1998) Lemma 9 Claim 5 (`HoaLemma9Claim5.lean`, 0 sorry)
Proves **Claim 5**: under the Lemma 9 contradiction hypothesis, for every longest cycle `C`
avoiding `v` with `deg v = μ` and every 1-segment `u ∈ S_idx`,
  **`H.neighborFinset (C.f u) = H.neighborFinset v`**!
-/

section Claim5Splices

omit [Fintype W] in
/-- Helper: for a 4-segment `t, u_t, p, q, w_t, v_{t+1}` with `u_t, p, q, w_t ∉ Nv` and
`u ∈ S_idx` (`prevIdx u ∈ Nv`, `nextIdx u ∈ Nv`), we have `7 ≤ ℓ` and exact `cycDist q` coordinates! -/
private lemma hoa9_4seg_coords {H : SimpleGraph W} {ℓ : ℕ}
    (C : CycleVec H ℓ) (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    {v : W} (hv : v ∉ C.verts) {t u : Fin ℓ}
    (hvt : H.Adj v (C.f t))
    (hnp : ¬ H.Adj v (C.f (nextIdx (nextIdx t))))
    (hnq : ¬ H.Adj v (C.f (nextIdx (nextIdx (nextIdx t)))))
    (hv5 : H.Adj v (C.f (nextIdx (nextIdx (nextIdx (nextIdx (nextIdx t)))))))
    (hvp : H.Adj v (C.f (prevIdx u))) (hvn : H.Adj v (C.f (nextIdx u))) :
    7 ≤ ℓ ∧
    cycDist (nextIdx (nextIdx (nextIdx t))) (nextIdx (nextIdx (nextIdx (nextIdx t)))) = 1 ∧
    cycDist (nextIdx (nextIdx (nextIdx t))) (nextIdx (nextIdx (nextIdx (nextIdx (nextIdx t))))) = 2 ∧
    cycDist (nextIdx (nextIdx (nextIdx t))) t = ℓ - 3 ∧
    cycDist (nextIdx (nextIdx (nextIdx t))) (nextIdx t) = ℓ - 2 ∧
    cycDist (nextIdx (nextIdx (nextIdx t))) (nextIdx (nextIdx t)) = ℓ - 1 ∧
    (∀ x : Fin ℓ, H.Adj v (C.f x) →
      2 ≤ cycDist (nextIdx (nextIdx (nextIdx t))) x ∧
      cycDist (nextIdx (nextIdx (nextIdx t))) x ≤ ℓ - 3) ∧
    cycDist (nextIdx (nextIdx (nextIdx t))) u = cycDist (nextIdx (nextIdx (nextIdx t))) (prevIdx u) + 1 ∧
    cycDist (nextIdx (nextIdx (nextIdx t))) (nextIdx u) = cycDist (nextIdx (nextIdx (nextIdx t))) u + 1 := by
  let u_t := nextIdx t; let p := nextIdx u_t; let q := nextIdx p; let w_t := nextIdx q; let vt1 := nextIdx w_t
  have hℓ := C.hm
  change ¬ H.Adj v (C.f p) at hnp
  change ¬ H.Adj v (C.f q) at hnq
  change H.Adj v (C.f vt1) at hv5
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
  have hut_ne_q : u_t ≠ q := fun h => by
    have h1 : nextIdx u_t = nextIdx q := congrArg nextIdx h
    have h2 : p = w_t := h1
    have h3 : q = vt1 := congrArg nextIdx h2
    exact hnq (h3 ▸ hv5)
  have hd_qut : cycDist q u_t = ℓ - 2 := by
    have := cycDist_nextIdx_right hℓ q u_t hp_ne_q
    change cycDist q p = cycDist q u_t + 1 at this; omega
  have ht_ne_q : t ≠ q := fun h => hnq (h ▸ hvt)
  have hd_qt : cycDist q t = ℓ - 3 := by
    have := cycDist_nextIdx_right hℓ q t hut_ne_q
    change cycDist q u_t = cycDist q t + 1 at this; omega
  have hNv_rng : ∀ x : Fin ℓ, H.Adj v (C.f x) → 2 ≤ cycDist q x ∧ cycDist q x ≤ ℓ - 3 := by
    intro x hvx
    have hlt := cycDist_lt (by omega : 0 < ℓ) q x
    have h0 : cycDist q x ≠ 0 := fun h => hnq ((cycDist_eq_zero_iff _ _).mp h ▸ hvx)
    have h1 : cycDist q x ≠ 1 := fun h => hnwt (cycDist_eq_of_eq_mod (hd_qw.trans h.symm) ▸ hvx)
    have h_m1 : cycDist q x ≠ ℓ - 1 := fun h => hnp (cycDist_eq_of_eq_mod (hd_qp.trans h.symm) ▸ hvx)
    have h_m2 : cycDist q x ≠ ℓ - 2 := fun h => hnut (cycDist_eq_of_eq_mod (hd_qut.trans h.symm) ▸ hvx)
    omega
  have hpu_rng := hNv_rng (prevIdx u) hvp
  have hnu_rng := hNv_rng (nextIdx u) hvn
  have hu_ne_q : u ≠ q := fun h => by
    have h1 : prevIdx u = p := by rw [h]; exact prevIdx_nextIdx hℓ p
    exact hnp (h1 ▸ hvp)
  have hdu : cycDist q u = cycDist q (prevIdx u) + 1 := by
    have := cycDist_nextIdx_right hℓ q (prevIdx u) (by rw [nextIdx_prevIdx hℓ]; exact hu_ne_q)
    rwa [nextIdx_prevIdx hℓ] at this
  have hdnu : cycDist q (nextIdx u) = cycDist q u + 1 :=
    cycDist_nextIdx_right hℓ q u (fun h => hnq (h ▸ hvn))
  exact ⟨by omega, hd_qw, hd_qvt1, hd_qt, hd_qut, hd_qp, hNv_rng, hdu, hdnu⟩

omit [Fintype W] in
/-- **Claim 5 Splice 1 (L399)**: `u ~ p` ⟹ `u_t ≁ w_t`. -/
lemma hoa9_c5_no_ut_wt {H : SimpleGraph W} {ℓ : ℕ}
    (C : CycleVec H ℓ) (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    {v : W} (hv : v ∉ C.verts) {t u : Fin ℓ}
    (hvt : H.Adj v (C.f t))
    (hnp : ¬ H.Adj v (C.f (nextIdx (nextIdx t))))
    (hnq : ¬ H.Adj v (C.f (nextIdx (nextIdx (nextIdx t)))))
    (hv5 : H.Adj v (C.f (nextIdx (nextIdx (nextIdx (nextIdx (nextIdx t)))))))
    (hvp : H.Adj v (C.f (prevIdx u))) (hvn : H.Adj v (C.f (nextIdx u)))
    (hup : H.Adj (C.f u) (C.f (nextIdx (nextIdx t))))
    (hadj : H.Adj (C.f (nextIdx t)) (C.f (nextIdx (nextIdx (nextIdx (nextIdx t)))))) : False := by
  let u_t := nextIdx t; let p := nextIdx u_t; let q := nextIdx p; let w_t := nextIdx q; let vt1 := nextIdx w_t
  have hcoords : 7 ≤ ℓ ∧ cycDist q w_t = 1 ∧ cycDist q vt1 = 2 ∧
      cycDist q t = ℓ - 3 ∧ cycDist q u_t = ℓ - 2 ∧ cycDist q p = ℓ - 1 ∧
      (∀ x : Fin ℓ, H.Adj v (C.f x) → 2 ≤ cycDist q x ∧ cycDist q x ≤ ℓ - 3) ∧
      cycDist q u = cycDist q (prevIdx u) + 1 ∧ cycDist q (nextIdx u) = cycDist q u + 1 :=
    hoa9_4seg_coords C hmax hv hvt hnp hnq hv5 hvp hvn
  obtain ⟨hℓ7, hd_qw, hd_qvt1, hd_qt, hd_qut, hd_qp, hNv_rng, hdu, hdnu⟩ := hcoords
  have hℓ := C.hm
  have hpu_rng := hNv_rng (prevIdx u) hvp
  have hnu_rng := hNv_rng (nextIdx u) hvn
  have hadd_u := cycDist_add_of_le q vt1 u (by omega)
  have hadd_nu := cycDist_add_of_le q vt1 (nextIdx u) (by omega)
  have hadd_ut := cycDist_add_of_le q vt1 u_t (by omega)
  have hadd_p := cycDist_add_of_le q vt1 p (by omega)
  have hdb_wt : cycDist vt1 w_t = ℓ - 1 := by
    have h1 : cycDist w_t vt1 = 1 := by
      have := cycDist_nextIdx_right hℓ w_t w_t (nextIdx_ne_self hℓ _); rw [cycDist_self] at this; exact this
    have := cycDist_add_symm w_t vt1 (nextIdx_ne_self hℓ w_t).symm; omega
  let p1 := arcFwd C (nextIdx u) u_t
  let p2 := arcRev C w_t p
  let p3 := arcRev C u vt1
  have hne1 : p1 ≠ [] := by intro h; have := congrArg List.length h; simp [p1, arcFwd_length] at this
  have hne2 : p2 ≠ [] := by intro h; have := congrArg List.length h; simp [p2, arcRev_length] at this
  have hne3 : p3 ≠ [] := by intro h; have := congrArg List.length h; simp [p3, arcRev_length] at this
  have ht1 := cycDist_add_of_le vt1 (nextIdx u) u_t (by omega)
  have ht2 := cycDist_add_of_le vt1 p w_t (by omega)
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
      · exact arcRev_nodup C _ _
    · have hd0 : cycDist vt1 vt1 = 0 := cycDist_self _
      have hi1 := arcFwd_in_interval C (base := vt1) (p := nextIdx u) (q := u_t) (by omega)
      have hi2 := arcRev_in_interval C (base := vt1) (p := p) (q := w_t) (by omega)
      have hi3 := arcRev_in_interval C (base := vt1) (p := vt1) (q := u) (by rw [hd0]; exact Nat.zero_le _)
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true]
      exact ⟨⟨not_mem_of_in_interval C hv hi1, not_mem_of_in_interval C hv hi2, not_mem_of_in_interval C hv hi3⟩,
             ⟨disj_of_cycDist_intervals C hi1 hi2 (by omega), disj_of_cycDist_intervals C hi1 hi3 (by omega)⟩,
             disj_of_cycDist_intervals C hi2 hi3 (by omega), fun _ h => False.elim h⟩
  have hc1 : ([v] ++ p1).IsChain H.Adj :=
    isChain_append_of_adj (List.isChain_singleton v) (arcFwd_isChain C _ _)
      (List.cons_ne_nil _ _) hne1 (by simp [p1, arcFwd_head]; exact hvn)
  have hc2 : ([v] ++ p1 ++ p2).IsChain H.Adj :=
    isChain_append_of_adj hc1 (arcRev_isChain C _ _)
      (by simp) hne2 (by rw [List.getLast_append_of_ne_nil _ hne1]; simp [p1, p2, arcFwd_getLast, arcRev_head]; exact hadj)
  have hcL : L.IsChain H.Adj :=
    isChain_append_of_adj hc2 (arcRev_isChain C _ _)
      (by simp) hne3 (by rw [List.getLast_append_of_ne_nil _ hne2]; simp [p2, p3, arcRev_getLast, arcRev_head]; exact hup.symm)
  have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
    have hlast : L.getLast hneL = C.f vt1 := by
      dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hne3]; exact arcRev_getLast C _ _
    have hhead : L.head hneL = v := by dsimp only [L]; simp
    rw [hlast, hhead]; exact hv5.symm
  have hC' := CycleVec.ofList L (by omega) hnodupL hcL hwrapL
  rw [hlenL] at hC'
  exact (hmax (ℓ + 1) (by omega)).false hC'

omit [Fintype W] in
/-- **Claim 5 Splice 2 (L406)**: `u ~ p` ⟹ `u_t ≁ q`. -/
lemma hoa9_c5_no_ut_q {H : SimpleGraph W} {ℓ : ℕ}
    (C : CycleVec H ℓ) (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    {v : W} (hv : v ∉ C.verts) {t u : Fin ℓ}
    (hvt : H.Adj v (C.f t))
    (hnp : ¬ H.Adj v (C.f (nextIdx (nextIdx t))))
    (hnq : ¬ H.Adj v (C.f (nextIdx (nextIdx (nextIdx t)))))
    (hv5 : H.Adj v (C.f (nextIdx (nextIdx (nextIdx (nextIdx (nextIdx t)))))))
    (hvp : H.Adj v (C.f (prevIdx u))) (hvn : H.Adj v (C.f (nextIdx u)))
    (hup : H.Adj (C.f u) (C.f (nextIdx (nextIdx t))))
    (hadj : H.Adj (C.f (nextIdx t)) (C.f (nextIdx (nextIdx (nextIdx t))))) : False := by
  let u_t := nextIdx t; let p := nextIdx u_t; let q := nextIdx p; let w_t := nextIdx q; let vt1 := nextIdx w_t
  have hcoords : 7 ≤ ℓ ∧ cycDist q w_t = 1 ∧ cycDist q vt1 = 2 ∧
      cycDist q t = ℓ - 3 ∧ cycDist q u_t = ℓ - 2 ∧ cycDist q p = ℓ - 1 ∧
      (∀ x : Fin ℓ, H.Adj v (C.f x) → 2 ≤ cycDist q x ∧ cycDist q x ≤ ℓ - 3) ∧
      cycDist q u = cycDist q (prevIdx u) + 1 ∧ cycDist q (nextIdx u) = cycDist q u + 1 :=
    hoa9_4seg_coords C hmax hv hvt hnp hnq hv5 hvp hvn
  obtain ⟨hℓ7, hd_qw, hd_qvt1, hd_qt, hd_qut, hd_qp, hNv_rng, hdu, hdnu⟩ := hcoords
  have hpu_rng := hNv_rng (prevIdx u) hvp
  have hnu_rng := hNv_rng (nextIdx u) hvn
  let p1 := arcRev C (prevIdx u) q
  let p2 := arcFwd C u_t p
  let p3 := arcFwd C u t
  have hne1 : p1 ≠ [] := by intro h; have := congrArg List.length h; simp [p1, arcRev_length] at this
  have hne2 : p2 ≠ [] := by intro h; have := congrArg List.length h; simp [p2, arcFwd_length] at this
  have hne3 : p3 ≠ [] := by intro h; have := congrArg List.length h; simp [p3, arcFwd_length] at this
  have ht2 := cycDist_add_of_le q u_t p (by omega)
  have ht3 := cycDist_add_of_le q u t (by omega)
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
      · exact arcFwd_nodup C _ _
      · exact arcFwd_nodup C _ _
    · have hd0 : cycDist q q = 0 := cycDist_self _
      have hi1 := arcRev_in_interval C (base := q) (p := q) (q := prevIdx u) (by rw [hd0]; exact Nat.zero_le _)
      have hi2 := arcFwd_in_interval C (base := q) (p := u_t) (q := p) (by omega)
      have hi3 := arcFwd_in_interval C (base := q) (p := u) (q := t) (by omega)
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true]
      exact ⟨⟨not_mem_of_in_interval C hv hi1, not_mem_of_in_interval C hv hi2, not_mem_of_in_interval C hv hi3⟩,
             ⟨disj_of_cycDist_intervals C hi1 hi2 (by omega), disj_of_cycDist_intervals C hi1 hi3 (by omega)⟩,
             disj_of_cycDist_intervals C hi2 hi3 (by omega), fun _ h => False.elim h⟩
  have hc1 : ([v] ++ p1).IsChain H.Adj :=
    isChain_append_of_adj (List.isChain_singleton v) (arcRev_isChain C _ _)
      (List.cons_ne_nil _ _) hne1 (by simp [p1, arcRev_head]; exact hvp)
  have hc2 : ([v] ++ p1 ++ p2).IsChain H.Adj :=
    isChain_append_of_adj hc1 (arcFwd_isChain C _ _)
      (by simp) hne2 (by rw [List.getLast_append_of_ne_nil _ hne1]; simp [p1, p2, arcRev_getLast, arcFwd_head]; exact hadj.symm)
  have hcL : L.IsChain H.Adj :=
    isChain_append_of_adj hc2 (arcFwd_isChain C _ _)
      (by simp) hne3 (by rw [List.getLast_append_of_ne_nil _ hne2]; simp [p2, p3, arcFwd_getLast, arcFwd_head]; exact hup.symm)
  have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
    have hlast : L.getLast hneL = C.f t := by
      dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hne3]; exact arcFwd_getLast C _ _
    have hhead : L.head hneL = v := by dsimp only [L]; simp
    rw [hlast, hhead]; exact hvt.symm
  have hC' := CycleVec.ofList L (by omega) hnodupL hcL hwrapL
  rw [hlenL] at hC'
  exact (hmax (ℓ + 1) (by omega)).false hC'

omit [Fintype W] in
/-- **Claim 5 Splice 3 (L420 & L431)**: `u ~ p`, `j ∈ Nv`, `j ≠ t` ⟹ `q ≁ nextIdx j`. -/
lemma hoa9_c5_no_q_uj {H : SimpleGraph W} {ℓ : ℕ}
    (C : CycleVec H ℓ) (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    {v : W} (hv : v ∉ C.verts) {t u j : Fin ℓ}
    (hvt : H.Adj v (C.f t))
    (hnp : ¬ H.Adj v (C.f (nextIdx (nextIdx t))))
    (hnq : ¬ H.Adj v (C.f (nextIdx (nextIdx (nextIdx t)))))
    (hv5 : H.Adj v (C.f (nextIdx (nextIdx (nextIdx (nextIdx (nextIdx t)))))))
    (hvp : H.Adj v (C.f (prevIdx u))) (hvn : H.Adj v (C.f (nextIdx u)))
    (hvj : H.Adj v (C.f j)) (hj_ne_t : j ≠ t)
    (hup : H.Adj (C.f u) (C.f (nextIdx (nextIdx t))))
    (hadj : H.Adj (C.f (nextIdx (nextIdx (nextIdx t)))) (C.f (nextIdx j))) : False := by
  let u_t := nextIdx t; let p := nextIdx u_t; let q := nextIdx p; let w_t := nextIdx q; let vt1 := nextIdx w_t
  have hcoords : 7 ≤ ℓ ∧ cycDist q w_t = 1 ∧ cycDist q vt1 = 2 ∧
      cycDist q t = ℓ - 3 ∧ cycDist q u_t = ℓ - 2 ∧ cycDist q p = ℓ - 1 ∧
      (∀ x : Fin ℓ, H.Adj v (C.f x) → 2 ≤ cycDist q x ∧ cycDist q x ≤ ℓ - 3) ∧
      cycDist q u = cycDist q (prevIdx u) + 1 ∧ cycDist q (nextIdx u) = cycDist q u + 1 :=
    hoa9_4seg_coords C hmax hv hvt hnp hnq hv5 hvp hvn
  obtain ⟨hℓ7, hd_qw, hd_qvt1, hd_qt, hd_qut, hd_qp, hNv_rng, hdu, hdnu⟩ := hcoords
  have hℓ := C.hm
  change ¬ H.Adj v (C.f p) at hnp
  have hpu_rng := hNv_rng (prevIdx u) hvp
  have hnu_rng := hNv_rng (nextIdx u) hvn
  have hj_rng := hNv_rng j hvj
  have hdj_lt_t : cycDist q j < ℓ - 3 := by
    have : cycDist q j ≠ ℓ - 3 := fun h => hj_ne_t (cycDist_eq_of_eq_mod (h.trans hd_qt.symm))
    omega
  have hdnj : cycDist q (nextIdx j) = cycDist q j + 1 :=
    cycDist_nextIdx_right hℓ q j (fun h => by
      have : j = p := by rw [← prevIdx_nextIdx hℓ j, h]; exact prevIdx_nextIdx hℓ p
      exact hnp (this ▸ hvj))
  by_cases hcase : cycDist q (nextIdx j) ≤ cycDist q u
  · let p1 := arcFwd C (nextIdx u) p
    let p2 := arcRev C u (nextIdx j)
    let p3 := arcFwd C q j
    have hne1 : p1 ≠ [] := by intro h; have := congrArg List.length h; simp [p1, arcFwd_length] at this
    have hne2 : p2 ≠ [] := by intro h; have := congrArg List.length h; simp [p2, arcRev_length] at this
    have hne3 : p3 ≠ [] := by intro h; have := congrArg List.length h; simp [p3, arcFwd_length] at this
    have ht1 := cycDist_add_of_le q (nextIdx u) p (by omega)
    have ht2 := cycDist_add_of_le q (nextIdx j) u hcase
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
        have hi1 := arcFwd_in_interval C (base := q) (p := nextIdx u) (q := p) (by omega)
        have hi2 := arcRev_in_interval C (base := q) hcase
        have hi3 := arcFwd_in_interval C (base := q) (p := q) (q := j) (by rw [hd0]; exact Nat.zero_le _)
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, List.Pairwise.nil, and_true]
        exact ⟨⟨not_mem_of_in_interval C hv hi1, not_mem_of_in_interval C hv hi2, not_mem_of_in_interval C hv hi3⟩,
               ⟨disj_of_cycDist_intervals C hi1 hi2 (by omega), disj_of_cycDist_intervals C hi1 hi3 (by omega)⟩,
               disj_of_cycDist_intervals C hi2 hi3 (by omega), fun _ h => False.elim h⟩
    have hc1 : ([v] ++ p1).IsChain H.Adj :=
      isChain_append_of_adj (List.isChain_singleton v) (arcFwd_isChain C _ _)
        (List.cons_ne_nil _ _) hne1 (by simp [p1, arcFwd_head]; exact hvn)
    have hc2 : ([v] ++ p1 ++ p2).IsChain H.Adj :=
      isChain_append_of_adj hc1 (arcRev_isChain C _ _)
        (by simp) hne2 (by rw [List.getLast_append_of_ne_nil _ hne1]; simp [p1, p2, arcFwd_getLast, arcRev_head]; exact hup.symm)
    have hcL : L.IsChain H.Adj :=
      isChain_append_of_adj hc2 (arcFwd_isChain C _ _)
        (by simp) hne3 (by rw [List.getLast_append_of_ne_nil _ hne2]; simp [p2, p3, arcRev_getLast, arcFwd_head]; exact hadj.symm)
    have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
      have hlast : L.getLast hneL = C.f j := by
        dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hne3]; exact arcFwd_getLast C _ _
      have hhead : L.head hneL = v := by dsimp only [L]; simp
      rw [hlast, hhead]; exact hvj.symm
    have hC' := CycleVec.ofList L (by omega) hnodupL hcL hwrapL
    rw [hlenL] at hC'
    exact (hmax (ℓ + 1) (by omega)).false hC'
  · have hj_ne_u : j ≠ u := fun h => max_cycle_no_consec_nbr C hmax hv (prevIdx u) hvp (by rw [nextIdx_prevIdx hℓ]; exact h ▸ hvj)
    have hdu_lt_j : cycDist q u < cycDist q j := by
      have : cycDist q j ≠ cycDist q u := fun h => hj_ne_u (cycDist_eq_of_eq_mod h)
      omega
    let p1 := arcRev C j u
    let p2 := arcRev C p (nextIdx j)
    let p3 := arcFwd C q (prevIdx u)
    have hne1 : p1 ≠ [] := by intro h; have := congrArg List.length h; simp [p1, arcRev_length] at this
    have hne2 : p2 ≠ [] := by intro h; have := congrArg List.length h; simp [p2, arcRev_length] at this
    have hne3 : p3 ≠ [] := by intro h; have := congrArg List.length h; simp [p3, arcFwd_length] at this
    have ht1 := cycDist_add_of_le q u j (by omega)
    have ht2 := cycDist_add_of_le q (nextIdx j) p (by omega)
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
      · have hd0 : cycDist q q = 0 := cycDist_self _
        have hi1 := arcRev_in_interval C (base := q) (p := u) (q := j) (by omega)
        have hi2 := arcRev_in_interval C (base := q) (p := nextIdx j) (q := p) (by omega)
        have hi3 := arcFwd_in_interval C (base := q) (p := q) (q := prevIdx u) (by rw [hd0]; exact Nat.zero_le _)
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, List.Pairwise.nil, and_true]
        exact ⟨⟨not_mem_of_in_interval C hv hi1, not_mem_of_in_interval C hv hi2, not_mem_of_in_interval C hv hi3⟩,
               ⟨disj_of_cycDist_intervals C hi1 hi2 (by omega), disj_of_cycDist_intervals C hi1 hi3 (by omega)⟩,
               disj_of_cycDist_intervals C hi2 hi3 (by omega), fun _ h => False.elim h⟩
    have hc1 : ([v] ++ p1).IsChain H.Adj :=
      isChain_append_of_adj (List.isChain_singleton v) (arcRev_isChain C _ _)
        (List.cons_ne_nil _ _) hne1 (by simp [p1, arcRev_head]; exact hvj)
    have hc2 : ([v] ++ p1 ++ p2).IsChain H.Adj :=
      isChain_append_of_adj hc1 (arcRev_isChain C _ _)
        (by simp) hne2 (by rw [List.getLast_append_of_ne_nil _ hne1]; simp [p1, p2, arcRev_getLast, arcRev_head]; exact hup)
    have hcL : L.IsChain H.Adj :=
      isChain_append_of_adj hc2 (arcFwd_isChain C _ _)
        (by simp) hne3 (by rw [List.getLast_append_of_ne_nil _ hne2]; simp [p2, p3, arcRev_getLast, arcFwd_head]; exact hadj.symm)
    have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
      have hlast : L.getLast hneL = C.f (prevIdx u) := by
        dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hne3]; exact arcFwd_getLast C _ _
      have hhead : L.head hneL = v := by dsimp only [L]; simp
      rw [hlast, hhead]; exact hvp.symm
    have hC' := CycleVec.ofList L (by omega) hnodupL hcL hwrapL
    rw [hlenL] at hC'
    exact (hmax (ℓ + 1) (by omega)).false hC'

omit [Fintype W] in
/-- **Claim 5 Splice 4 (L449)**: `u ~ p`, `q ~ prevIdx bj`, `prevIdx bj ≠ u`, `bj ≠ vt1`
⟹ `cycDist q (prevIdx bj) + 1 = cycDist q bj` and `cycDist q bj ≤ cycDist q (prevIdx u)`. -/
lemma hoa9_c5_wj_before_u {H : SimpleGraph W} {ℓ : ℕ}
    (C : CycleVec H ℓ) (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    {v : W} (hv : v ∉ C.verts) {t u bj : Fin ℓ}
    (hvt : H.Adj v (C.f t))
    (hnp : ¬ H.Adj v (C.f (nextIdx (nextIdx t))))
    (hnq : ¬ H.Adj v (C.f (nextIdx (nextIdx (nextIdx t)))))
    (hv5 : H.Adj v (C.f (nextIdx (nextIdx (nextIdx (nextIdx (nextIdx t)))))))
    (hvp : H.Adj v (C.f (prevIdx u))) (hvn : H.Adj v (C.f (nextIdx u)))
    (hvbj : H.Adj v (C.f bj)) (hbj_ne_vt1 : bj ≠ nextIdx (nextIdx (nextIdx (nextIdx (nextIdx t)))))
    (hwj_ne_u : prevIdx bj ≠ u)
    (hup : H.Adj (C.f u) (C.f (nextIdx (nextIdx t))))
    (hqwj : H.Adj (C.f (nextIdx (nextIdx (nextIdx t)))) (C.f (prevIdx bj))) :
    cycDist (nextIdx (nextIdx (nextIdx t))) (prevIdx bj) + 1 =
      cycDist (nextIdx (nextIdx (nextIdx t))) bj ∧
    cycDist (nextIdx (nextIdx (nextIdx t))) bj ≤
      cycDist (nextIdx (nextIdx (nextIdx t))) (prevIdx u) := by
  let u_t := nextIdx t; let p := nextIdx u_t; let q := nextIdx p; let w_t := nextIdx q; let vt1 := nextIdx w_t
  have hcoords : 7 ≤ ℓ ∧ cycDist q w_t = 1 ∧ cycDist q vt1 = 2 ∧
      cycDist q t = ℓ - 3 ∧ cycDist q u_t = ℓ - 2 ∧ cycDist q p = ℓ - 1 ∧
      (∀ x : Fin ℓ, H.Adj v (C.f x) → 2 ≤ cycDist q x ∧ cycDist q x ≤ ℓ - 3) ∧
      cycDist q u = cycDist q (prevIdx u) + 1 ∧ cycDist q (nextIdx u) = cycDist q u + 1 :=
    hoa9_4seg_coords C hmax hv hvt hnp hnq hv5 hvp hvn
  obtain ⟨hℓ7, hd_qw, hd_qvt1, hd_qt, hd_qut, hd_qp, hNv_rng, hdu, hdnu⟩ := hcoords
  have hℓ := C.hm
  change ¬ H.Adj v (C.f q) at hnq
  change bj ≠ vt1 at hbj_ne_vt1
  have hpu_rng := hNv_rng (prevIdx u) hvp
  have hbj_rng := hNv_rng bj hvbj
  have hbj_ne_q : bj ≠ q := fun h => hnq (h ▸ hvbj)
  have hdwj : cycDist q (prevIdx bj) + 1 = cycDist q bj := cycDist_prevIdx_right hℓ q bj hbj_ne_q.symm
  have hdbj_ge3 : 3 ≤ cycDist q bj := by
    have : cycDist q bj ≠ 2 := fun h => hbj_ne_vt1 (cycDist_eq_of_eq_mod (h.trans hd_qvt1.symm))
    omega
  refine ⟨hdwj, ?_⟩
  change cycDist q bj ≤ cycDist q (prevIdx u)
  by_contra hgt
  have hbj_ne_u : bj ≠ u := fun h => max_cycle_no_consec_nbr C hmax hv (prevIdx u) hvp
    (by rw [nextIdx_prevIdx hℓ]; exact h ▸ hvbj)
  have hne_dbj_u : cycDist q bj ≠ cycDist q u := fun h => hbj_ne_u (cycDist_eq_of_eq_mod h)
  have hne_dwj_u : cycDist q (prevIdx bj) ≠ cycDist q u := fun h => hwj_ne_u (cycDist_eq_of_eq_mod h)
  have hdu_le_wj : cycDist q u < cycDist q (prevIdx bj) := by omega
  let p1 := arcFwd C bj p
  let p2 := arcFwd C u (prevIdx bj)
  let p3 := arcFwd C q (prevIdx u)
  have hne1 : p1 ≠ [] := by intro h; have := congrArg List.length h; simp [p1, arcFwd_length] at this
  have hne2 : p2 ≠ [] := by intro h; have := congrArg List.length h; simp [p2, arcFwd_length] at this
  have hne3 : p3 ≠ [] := by intro h; have := congrArg List.length h; simp [p3, arcFwd_length] at this
  have ht1 := cycDist_add_of_le q bj p (by omega)
  have ht2 := cycDist_add_of_le q u (prevIdx bj) (by omega)
  let L : List W := [v] ++ p1 ++ p2 ++ p3
  have hlenL : L.length = ℓ + 1 := by
    simp only [L, p1, p2, p3, List.length_append, List.length_singleton, arcFwd_length]; omega
  have hneL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL
  have hnodupL : L.Nodup := by
    have heq : L = ([[v], p1, p2, p3]).flatten := by simp [L, List.append_assoc]
    rw [heq]
    apply nodup_concat_of_pairwise_disj
    · intro B hB; simp at hB
      rcases hB with rfl | rfl | rfl | rfl
      · exact List.nodup_singleton v
      · exact arcFwd_nodup C _ _
      · exact arcFwd_nodup C _ _
      · exact arcFwd_nodup C _ _
    · have hd0 : cycDist q q = 0 := cycDist_self _
      have hi1 := arcFwd_in_interval C (base := q) (p := bj) (q := p) (by omega)
      have hi2 := arcFwd_in_interval C (base := q) (p := u) (q := prevIdx bj) (by omega)
      have hi3 := arcFwd_in_interval C (base := q) (p := q) (q := prevIdx u) (by rw [hd0]; exact Nat.zero_le _)
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true]
      exact ⟨⟨not_mem_of_in_interval C hv hi1, not_mem_of_in_interval C hv hi2, not_mem_of_in_interval C hv hi3⟩,
             ⟨disj_of_cycDist_intervals C hi1 hi2 (by omega), disj_of_cycDist_intervals C hi1 hi3 (by omega)⟩,
             disj_of_cycDist_intervals C hi2 hi3 (by omega), fun _ h => False.elim h⟩
  have hc1 : ([v] ++ p1).IsChain H.Adj :=
    isChain_append_of_adj (List.isChain_singleton v) (arcFwd_isChain C _ _)
      (List.cons_ne_nil _ _) hne1 (by simp [p1, arcFwd_head]; exact hvbj)
  have hc2 : ([v] ++ p1 ++ p2).IsChain H.Adj :=
    isChain_append_of_adj hc1 (arcFwd_isChain C _ _)
      (by simp) hne2 (by rw [List.getLast_append_of_ne_nil _ hne1]; simp [p1, p2, arcFwd_getLast, arcFwd_head]; exact hup.symm)
  have hcL : L.IsChain H.Adj :=
    isChain_append_of_adj hc2 (arcFwd_isChain C _ _)
      (by simp) hne3 (by rw [List.getLast_append_of_ne_nil _ hne2]; simp [p2, p3, arcFwd_getLast, arcFwd_head]; exact hqwj.symm)
  have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
    have hlast : L.getLast hneL = C.f (prevIdx u) := by
      dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hne3]; exact arcFwd_getLast C _ _
    have hhead : L.head hneL = v := by dsimp only [L]; simp
    rw [hlast, hhead]; exact hvp.symm
  have hC' := CycleVec.ofList L (by omega) hnodupL hcL hwrapL
  rw [hlenL] at hC'
  exact (hmax (ℓ + 1) (by omega)).false hC'

omit [Fintype W] in
/-- **Claim 5 Splices 5, 6, 7 (L459, L467, L477)**:
Under `u ~ p`, `q ~ prevIdx bj`, `2 ≤ d_q(prevIdx bj)` and `d_q(bj) ≤ d_q(prevIdx u)`:
`w_t ≁ nextIdx u`, `w_t ≁ bj`, AND `w_t ≁ p`! -/
lemma hoa9_c5_wt_non_adjs {H : SimpleGraph W} {ℓ : ℕ}
    (C : CycleVec H ℓ) (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    {v : W} (hv : v ∉ C.verts) {t u bj : Fin ℓ}
    (hvt : H.Adj v (C.f t))
    (hnp : ¬ H.Adj v (C.f (nextIdx (nextIdx t))))
    (hnq : ¬ H.Adj v (C.f (nextIdx (nextIdx (nextIdx t)))))
    (hv5 : H.Adj v (C.f (nextIdx (nextIdx (nextIdx (nextIdx (nextIdx t)))))))
    (hvp : H.Adj v (C.f (prevIdx u))) (hvn : H.Adj v (C.f (nextIdx u)))
    (hvbj : H.Adj v (C.f bj))
    (hup : H.Adj (C.f u) (C.f (nextIdx (nextIdx t))))
    (hqwj : H.Adj (C.f (nextIdx (nextIdx (nextIdx t)))) (C.f (prevIdx bj)))
    (hdwj : cycDist (nextIdx (nextIdx (nextIdx t))) (prevIdx bj) + 1 =
            cycDist (nextIdx (nextIdx (nextIdx t))) bj)
    (h2_le_wj : 2 ≤ cycDist (nextIdx (nextIdx (nextIdx t))) (prevIdx bj))
    (hbj_le_pu : cycDist (nextIdx (nextIdx (nextIdx t))) bj ≤
                 cycDist (nextIdx (nextIdx (nextIdx t))) (prevIdx u)) :
    ¬ H.Adj (C.f (nextIdx (nextIdx (nextIdx (nextIdx t))))) (C.f (nextIdx u)) ∧
    ¬ H.Adj (C.f (nextIdx (nextIdx (nextIdx (nextIdx t))))) (C.f bj) ∧
    ¬ H.Adj (C.f (nextIdx (nextIdx (nextIdx (nextIdx t))))) (C.f (nextIdx (nextIdx t))) := by
  let u_t := nextIdx t; let p := nextIdx u_t; let q := nextIdx p; let w_t := nextIdx q; let vt1 := nextIdx w_t
  have hcoords : 7 ≤ ℓ ∧ cycDist q w_t = 1 ∧ cycDist q vt1 = 2 ∧
      cycDist q t = ℓ - 3 ∧ cycDist q u_t = ℓ - 2 ∧ cycDist q p = ℓ - 1 ∧
      (∀ x : Fin ℓ, H.Adj v (C.f x) → 2 ≤ cycDist q x ∧ cycDist q x ≤ ℓ - 3) ∧
      cycDist q u = cycDist q (prevIdx u) + 1 ∧ cycDist q (nextIdx u) = cycDist q u + 1 :=
    hoa9_4seg_coords C hmax hv hvt hnp hnq hv5 hvp hvn
  obtain ⟨hℓ7, hd_qw, hd_qvt1, hd_qt, hd_qut, hd_qp, hNv_rng, hdu, hdnu⟩ := hcoords
  change cycDist q (prevIdx bj) + 1 = cycDist q bj at hdwj
  change 2 ≤ cycDist q (prevIdx bj) at h2_le_wj
  change cycDist q bj ≤ cycDist q (prevIdx u) at hbj_le_pu
  have hpu_rng := hNv_rng (prevIdx u) hvp
  have hnu_rng := hNv_rng (nextIdx u) hvn
  have hbj_rng := hNv_rng bj hvbj
  have ht_vt1_wj := cycDist_add_of_le q vt1 (prevIdx bj) (by omega)
  have hd0 : cycDist q q = 0 := cycDist_self _
  let q3 := arcRev C w_t q
  let q4 := arcRev C (prevIdx bj) vt1
  have hne3 : q3 ≠ [] := by intro h; have := congrArg List.length h; simp [q3, arcRev_length] at this
  have hne4 : q4 ≠ [] := by intro h; have := congrArg List.length h; simp [q4, arcRev_length] at this
  have hi3 := arcRev_in_interval C (base := q) (p := q) (q := w_t) (by rw [hd0]; exact Nat.zero_le _)
  have hi4 := arcRev_in_interval C (base := q) (p := vt1) (q := prevIdx bj) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro hadj
    let p1 := arcFwd C bj u
    let p2 := arcRev C p (nextIdx u)
    have hne1 : p1 ≠ [] := by intro h; have := congrArg List.length h; simp [p1, arcFwd_length] at this
    have hne2 : p2 ≠ [] := by intro h; have := congrArg List.length h; simp [p2, arcRev_length] at this
    have ht1 := cycDist_add_of_le q bj u (by omega)
    have ht2 := cycDist_add_of_le q (nextIdx u) p (by omega)
    let L : List W := [v] ++ p1 ++ p2 ++ q3 ++ q4
    have hlenL : L.length = ℓ + 1 := by
      simp only [L, p1, p2, q3, q4, List.length_append, List.length_singleton, arcFwd_length, arcRev_length]; omega
    have hneL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL
    have hnodupL : L.Nodup := by
      have heq : L = ([[v], p1, p2, q3, q4]).flatten := by simp [L, List.append_assoc]
      rw [heq]
      apply nodup_concat_of_pairwise_disj
      · intro B hB; simp at hB
        rcases hB with rfl | rfl | rfl | rfl | rfl
        · exact List.nodup_singleton v
        · exact arcFwd_nodup C _ _
        · exact arcRev_nodup C _ _
        · exact arcRev_nodup C _ _
        · exact arcRev_nodup C _ _
      · have hi1 := arcFwd_in_interval C (base := q) (p := bj) (q := u) (by omega)
        have hi2 := arcRev_in_interval C (base := q) (p := nextIdx u) (q := p) (by omega)
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, List.Pairwise.nil, and_true]
        exact ⟨⟨not_mem_of_in_interval C hv hi1, not_mem_of_in_interval C hv hi2,
                not_mem_of_in_interval C hv hi3, not_mem_of_in_interval C hv hi4⟩,
               ⟨disj_of_cycDist_intervals C hi1 hi2 (by omega), disj_of_cycDist_intervals C hi1 hi3 (by omega),
                disj_of_cycDist_intervals C hi1 hi4 (by omega)⟩,
               ⟨disj_of_cycDist_intervals C hi2 hi3 (by omega), disj_of_cycDist_intervals C hi2 hi4 (by omega)⟩,
               disj_of_cycDist_intervals C hi3 hi4 (by omega), fun _ h => False.elim h⟩
    have hc1 : ([v] ++ p1).IsChain H.Adj :=
      isChain_append_of_adj (List.isChain_singleton v) (arcFwd_isChain C _ _)
        (List.cons_ne_nil _ _) hne1 (by simp [p1, arcFwd_head]; exact hvbj)
    have hc2 : ([v] ++ p1 ++ p2).IsChain H.Adj :=
      isChain_append_of_adj hc1 (arcRev_isChain C _ _)
        (by simp) hne2 (by rw [List.getLast_append_of_ne_nil _ hne1]; simp [p1, p2, arcFwd_getLast, arcRev_head]; exact hup)
    have hc3 : ([v] ++ p1 ++ p2 ++ q3).IsChain H.Adj :=
      isChain_append_of_adj hc2 (arcRev_isChain C _ _)
        (by simp) hne3 (by rw [List.getLast_append_of_ne_nil _ hne2]; simp [p2, q3, arcRev_getLast, arcRev_head]; exact hadj.symm)
    have hcL : L.IsChain H.Adj :=
      isChain_append_of_adj hc3 (arcRev_isChain C _ _)
        (by simp) hne4 (by rw [List.getLast_append_of_ne_nil _ hne3]; simp [q3, q4, arcRev_getLast, arcRev_head]; exact hqwj)
    have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
      have hlast : L.getLast hneL = C.f vt1 := by
        dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hne4]; exact arcRev_getLast C _ _
      have hhead : L.head hneL = v := by dsimp only [L]; simp
      rw [hlast, hhead]; exact hv5.symm
    have hC' := CycleVec.ofList L (by omega) hnodupL hcL hwrapL
    rw [hlenL] at hC'
    exact (hmax (ℓ + 1) (by omega)).false hC'
  · intro hadj
    let p1 := arcFwd C (nextIdx u) p
    let p2 := arcRev C u bj
    have hne1 : p1 ≠ [] := by intro h; have := congrArg List.length h; simp [p1, arcFwd_length] at this
    have hne2 : p2 ≠ [] := by intro h; have := congrArg List.length h; simp [p2, arcRev_length] at this
    have ht1 := cycDist_add_of_le q (nextIdx u) p (by omega)
    have ht2 := cycDist_add_of_le q bj u (by omega)
    let L : List W := [v] ++ p1 ++ p2 ++ q3 ++ q4
    have hlenL : L.length = ℓ + 1 := by
      simp only [L, p1, p2, q3, q4, List.length_append, List.length_singleton, arcFwd_length, arcRev_length]; omega
    have hneL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL
    have hnodupL : L.Nodup := by
      have heq : L = ([[v], p1, p2, q3, q4]).flatten := by simp [L, List.append_assoc]
      rw [heq]
      apply nodup_concat_of_pairwise_disj
      · intro B hB; simp at hB
        rcases hB with rfl | rfl | rfl | rfl | rfl
        · exact List.nodup_singleton v
        · exact arcFwd_nodup C _ _
        · exact arcRev_nodup C _ _
        · exact arcRev_nodup C _ _
        · exact arcRev_nodup C _ _
      · have hi1 := arcFwd_in_interval C (base := q) (p := nextIdx u) (q := p) (by omega)
        have hi2 := arcRev_in_interval C (base := q) (p := bj) (q := u) (by omega)
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, List.Pairwise.nil, and_true]
        exact ⟨⟨not_mem_of_in_interval C hv hi1, not_mem_of_in_interval C hv hi2,
                not_mem_of_in_interval C hv hi3, not_mem_of_in_interval C hv hi4⟩,
               ⟨disj_of_cycDist_intervals C hi1 hi2 (by omega), disj_of_cycDist_intervals C hi1 hi3 (by omega),
                disj_of_cycDist_intervals C hi1 hi4 (by omega)⟩,
               ⟨disj_of_cycDist_intervals C hi2 hi3 (by omega), disj_of_cycDist_intervals C hi2 hi4 (by omega)⟩,
               disj_of_cycDist_intervals C hi3 hi4 (by omega), fun _ h => False.elim h⟩
    have hc1 : ([v] ++ p1).IsChain H.Adj :=
      isChain_append_of_adj (List.isChain_singleton v) (arcFwd_isChain C _ _)
        (List.cons_ne_nil _ _) hne1 (by simp [p1, arcFwd_head]; exact hvn)
    have hc2 : ([v] ++ p1 ++ p2).IsChain H.Adj :=
      isChain_append_of_adj hc1 (arcRev_isChain C _ _)
        (by simp) hne2 (by rw [List.getLast_append_of_ne_nil _ hne1]; simp [p1, p2, arcFwd_getLast, arcRev_head]; exact hup.symm)
    have hc3 : ([v] ++ p1 ++ p2 ++ q3).IsChain H.Adj :=
      isChain_append_of_adj hc2 (arcRev_isChain C _ _)
        (by simp) hne3 (by rw [List.getLast_append_of_ne_nil _ hne2]; simp [p2, q3, arcRev_getLast, arcRev_head]; exact hadj.symm)
    have hcL : L.IsChain H.Adj :=
      isChain_append_of_adj hc3 (arcRev_isChain C _ _)
        (by simp) hne4 (by rw [List.getLast_append_of_ne_nil _ hne3]; simp [q3, q4, arcRev_getLast, arcRev_head]; exact hqwj)
    have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
      have hlast : L.getLast hneL = C.f vt1 := by
        dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hne4]; exact arcRev_getLast C _ _
      have hhead : L.head hneL = v := by dsimp only [L]; simp
      rw [hlast, hhead]; exact hv5.symm
    have hC' := CycleVec.ofList L (by omega) hnodupL hcL hwrapL
    rw [hlenL] at hC'
    exact (hmax (ℓ + 1) (by omega)).false hC'
  · intro hadj
    let p1 := arcFwd C bj p
    have hne1 : p1 ≠ [] := by intro h; have := congrArg List.length h; simp [p1, arcFwd_length] at this
    have ht1 := cycDist_add_of_le q bj p (by omega)
    let L : List W := [v] ++ p1 ++ q3 ++ q4
    have hlenL : L.length = ℓ + 1 := by
      simp only [L, p1, q3, q4, List.length_append, List.length_singleton, arcFwd_length, arcRev_length]; omega
    have hneL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL
    have hnodupL : L.Nodup := by
      have heq : L = ([[v], p1, q3, q4]).flatten := by simp [L, List.append_assoc]
      rw [heq]
      apply nodup_concat_of_pairwise_disj
      · intro B hB; simp at hB
        rcases hB with rfl | rfl | rfl | rfl
        · exact List.nodup_singleton v
        · exact arcFwd_nodup C _ _
        · exact arcRev_nodup C _ _
        · exact arcRev_nodup C _ _
      · have hi1 := arcFwd_in_interval C (base := q) (p := bj) (q := p) (by omega)
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, List.Pairwise.nil, and_true]
        exact ⟨⟨not_mem_of_in_interval C hv hi1, not_mem_of_in_interval C hv hi3, not_mem_of_in_interval C hv hi4⟩,
               ⟨disj_of_cycDist_intervals C hi1 hi3 (by omega), disj_of_cycDist_intervals C hi1 hi4 (by omega)⟩,
               disj_of_cycDist_intervals C hi3 hi4 (by omega), fun _ h => False.elim h⟩
    have hc1 : ([v] ++ p1).IsChain H.Adj :=
      isChain_append_of_adj (List.isChain_singleton v) (arcFwd_isChain C _ _)
        (List.cons_ne_nil _ _) hne1 (by simp [p1, arcFwd_head]; exact hvbj)
    have hc2 : ([v] ++ p1 ++ q3).IsChain H.Adj :=
      isChain_append_of_adj hc1 (arcRev_isChain C _ _)
        (by simp) hne3 (by rw [List.getLast_append_of_ne_nil _ hne1]; simp [p1, q3, arcFwd_getLast, arcRev_head]; exact hadj.symm)
    have hcL : L.IsChain H.Adj :=
      isChain_append_of_adj hc2 (arcRev_isChain C _ _)
        (by simp) hne4 (by rw [List.getLast_append_of_ne_nil _ hne3]; simp [q3, q4, arcRev_getLast, arcRev_head]; exact hqwj)
    have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
      have hlast : L.getLast hneL = C.f vt1 := by
        dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hne4]; exact arcRev_getLast C _ _
      have hhead : L.head hneL = v := by dsimp only [L]; simp
      rw [hlast, hhead]; exact hv5.symm
    have hC' := CycleVec.ofList L (by omega) hnodupL hcL hwrapL
    rw [hlenL] at hC'
    exact (hmax (ℓ + 1) (by omega)).false hC'

end Claim5Splices

/-- **Claim 5 One-Direction Core**:
Under the Lemma 9 contradiction hypothesis, NO `u ∈ S_idx` can be adjacent to `p = u_t⁺`! -/
private lemma hoa9_claim5_no_u_adj_p (H : SimpleGraph W) [DecidableRel H.Adj]
    (htough : IsOneTough H)
    {ℓ σ₃ μ : ℕ} (C : CycleVec H ℓ) (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    (hdom_all : ∀ C' : CycleVec H ℓ, ∀ x ∉ C'.verts, ∀ y ∉ C'.verts, ¬ H.Adj x y)
    (hℓ_lt : ℓ < Fintype.card W)
    (hσ3_ge : Fintype.card W ≤ σ₃)
    (hsigma3 : ∀ x y z : W, x ≠ y → x ≠ z → y ≠ z →
      ¬ H.Adj x y → ¬ H.Adj x z → ¬ H.Adj y z →
      σ₃ ≤ H.degree x + H.degree y + H.degree z)
    (hμ_max : ∀ (C' : CycleVec H ℓ) (w : W), w ∉ C'.verts → H.degree w ≤ μ)
    (hμ_ge : σ₃ ≤ 3 * μ)
    (hcontra : ∀ (C' : CycleVec H ℓ) (w : W), w ∉ C'.verts → H.degree w = μ →
      (Finset.univ.filter (fun i : Fin ℓ => H.Adj w (C'.f (prevIdx i)) ∧ H.Adj w (C'.f (nextIdx i)))).card +
        Fintype.card W ≤ σ₃ + 3)
    {v : W} (hv : v ∉ C.verts) (hdegv : H.degree v = μ) (hdegv2 : 2 ≤ H.degree v)
    {t u : Fin ℓ}
    (ht_mem : t ∈ Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a)))
    (hTC_eq : Finset.univ \ (Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a)) ∪
      (Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a))).image nextIdx ∪
      (Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a))).image prevIdx) =
      {nextIdx (nextIdx t), nextIdx (nextIdx (nextIdx t))})
    (hv5_mem : nextIdx (nextIdx (nextIdx (nextIdx (nextIdx t)))) ∈
      Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a)))
    (huS : u ∈ Finset.univ.filter (fun i : Fin ℓ => H.Adj v (C.f (prevIdx i)) ∧ H.Adj v (C.f (nextIdx i)))) :
    ¬ H.Adj (C.f u) (C.f (nextIdx (nextIdx t))) := by
  intro hup
  have hℓ := C.hm
  let Nv := Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a))
  let T_C := Finset.univ \ (Nv ∪ Nv.image nextIdx ∪ Nv.image prevIdx)
  let u_t := nextIdx t; let p := nextIdx u_t; let q := nextIdx p; let w_t := nextIdx q; let vt1 := nextIdx w_t
  change T_C = {p, q} at hTC_eq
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
  have hne : Nv.Nonempty := Finset.card_pos.mp (by omega)
  have hcl2 := hoa9_claim2_empty_J H htough C hmax hdom_all hℓ_lt hσ3_ge hsigma3 hμ_max hμ_ge hcontra hv hdegv hdegv2 hne
  have hcl34 := hoa9_claim3_and_claim4 H htough C hmax hdom_all hℓ_lt hσ3_ge hsigma3 hμ_max hμ_ge hcontra hv hdegv hdegv2
  have hℓ_eq : ℓ = Fintype.card W - 1 := hcl34.2.2.1
  have hdeg_wt : μ ≤ H.degree (C.f w_t) := by
    have := hcl34.2.2.2.2.2.2.1 vt1 hv5_mem
    rwa [prevIdx_nextIdx hℓ] at this
  have hL3 := bmsv_lemma8_indep H C hmax hdom hsigma3_n hv hdegv2
  have hL4_prev := hoa_lemma4_indep_prev H C hmax hdom hsigma3_n hv hdegv2
  have hvt : H.Adj v (C.f t) := (Finset.mem_filter.mp ht_mem).2
  have hv5 : H.Adj v (C.f vt1) := (Finset.mem_filter.mp hv5_mem).2
  have hvp : H.Adj v (C.f (prevIdx u)) := (Finset.mem_filter.mp huS).2.1
  have hvn : H.Adj v (C.f (nextIdx u)) := (Finset.mem_filter.mp huS).2.2
  have hp_in_T : p ∈ T_C := by rw [hTC_eq]; exact Finset.mem_insert_self _ _
  have hq_in_T : q ∈ T_C := by rw [hTC_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hnp : ¬ H.Adj v (C.f p) := fun h => (Finset.mem_sdiff.mp hp_in_T).2
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
  have hnq : ¬ H.Adj v (C.f q) := fun h => (Finset.mem_sdiff.mp hq_in_T).2
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
  have hcoords : 7 ≤ ℓ ∧ cycDist q w_t = 1 ∧ cycDist q vt1 = 2 ∧
      cycDist q t = ℓ - 3 ∧ cycDist q u_t = ℓ - 2 ∧ cycDist q p = ℓ - 1 ∧
      (∀ x : Fin ℓ, H.Adj v (C.f x) → 2 ≤ cycDist q x ∧ cycDist q x ≤ ℓ - 3) ∧
      cycDist q u = cycDist q (prevIdx u) + 1 ∧ cycDist q (nextIdx u) = cycDist q u + 1 :=
    hoa9_4seg_coords C hmax hv hvt hnp hnq hv5 hvp hvn
  obtain ⟨hℓ7, hd_qw, hd_qvt1, hd_qt, hd_qut, hd_qp, hNv_rng, hdu, hdnu⟩ := hcoords
  have hnot_ut_wt : ¬ H.Adj (C.f u_t) (C.f w_t) :=
    hoa9_c5_no_ut_wt C hmax hv hvt hnp hnq hv5 hvp hvn hup
  have hnot_ut_q : ¬ H.Adj (C.f u_t) (C.f q) :=
    hoa9_c5_no_ut_q C hmax hv hvt hnp hnq hv5 hvp hvn hup
  have hall_on_C : ∀ w : W, w ≠ v → w ∈ C.verts := fun w hwv => by
    by_contra hwC
    have hsub : insert v (insert w C.verts) ⊆ Finset.univ := Finset.subset_univ _
    have h1 : v ∉ insert w C.verts := by
      simp only [Finset.mem_insert, not_or]; exact ⟨hwv.symm, hv⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem hwC, C.card_verts, Finset.card_univ] at hc
    omega
  let S_cut : Finset W := insert (C.f p) (Nv.image C.f)
  have hp_not_Nv : C.f p ∉ Nv.image C.f := by
    intro hm; obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp hm
    exact hnp (C.inj hae ▸ (Finset.mem_filter.mp ha).2)
  have hScut_card : S_cut.card = Nv.card + 1 := by
    rw [Finset.card_insert_of_notMem hp_not_Nv, Finset.card_image_of_injective _ C.inj]
  let Nv_nt := Nv.erase t
  have hNv_nt_card : Nv_nt.card = Nv.card - 1 := Finset.card_erase_of_mem ht_mem
  let e_nt : Nv_nt ≃ Fin (Nv.card - 1) := (Finset.equivFin Nv_nt).trans (finCongr hNv_nt_card)
  have hmem_Nv_of_not_Scut : ∀ k : Fin ℓ, C.f k ∉ S_cut → k ∉ Nv ∧ k ≠ p := fun k hk =>
    ⟨fun hN => hk (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, hN, rfl⟩)),
     fun hkp => hk (hkp ▸ Finset.mem_insert_self _ _)⟩
  have hseg_t_iff : ∀ k : Fin ℓ, k ∉ Nv → (segStart Nv hne k = t ↔ k = u_t ∨ k = p ∨ k = q ∨ k = w_t) := by
    intro k hkN
    have hna_not : ∀ a ∈ Nv, nextIdx a ∉ Nv := fun a ha h =>
      max_cycle_no_consec_nbr C hmax hv a (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp h).2
    have h_ut : segStart Nv hne u_t = t := segStart_nextIdx_of_mem hℓ Nv hne ht_mem (hna_not t ht_mem)
    have hpN : p ∉ Nv := fun h => hnp (Finset.mem_filter.mp h).2
    have hqN : q ∉ Nv := fun h => hnq (Finset.mem_filter.mp h).2
    have hwtN : w_t ∉ Nv := fun h => max_cycle_no_consec_nbr C hmax hv w_t (Finset.mem_filter.mp h).2 hv5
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
  have hidx_fn : ∀ w : {w // w ∉ S_cut}, ∃ m : ℕ, m < S_cut.card + 1 ∧
      ((w.1 = v ∧ m = 0) ∨
       (w.1 = C.f u_t ∧ m = 1) ∨
       ((w.1 = C.f q ∨ w.1 = C.f w_t) ∧ m = 2) ∨
       (∃ k : Fin ℓ, ∃ hst : segStart Nv hne k ≠ t, w.1 = C.f k ∧ k ∉ Nv ∧
          m = 3 + (e_nt ⟨segStart Nv hne k, Finset.mem_erase.mpr ⟨hst, segStart_mem Nv hne k⟩⟩).1)) := by
    intro ⟨w, hwS⟩
    by_cases hwv : w = v
    · exact ⟨0, by omega, Or.inl ⟨hwv, rfl⟩⟩
    · obtain ⟨k, rfl⟩ := C.mem_verts.mp (hall_on_C w hwv)
      have ⟨hkN, hkp⟩ := hmem_Nv_of_not_Scut k hwS
      by_cases hst : segStart Nv hne k = t
      · rcases (hseg_t_iff k hkN).mp hst with rfl | hkp' | rfl | rfl
        · exact ⟨1, by omega, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        · exact False.elim (hkp hkp')
        · exact ⟨2, by omega, Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, rfl⟩))⟩
        · exact ⟨2, by omega, Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, rfl⟩))⟩
      · let a : Nv_nt := ⟨segStart Nv hne k, Finset.mem_erase.mpr ⟨hst, segStart_mem Nv hne k⟩⟩
        exact ⟨3 + (e_nt a).1, by have := (e_nt a).2; omega, Or.inr (Or.inr (Or.inr ⟨k, hst, rfl, hkN, rfl⟩))⟩
  let f : {w // w ∉ S_cut} → Fin (S_cut.card + 1) := fun w => ⟨(hidx_fn w).choose, (hidx_fn w).choose_spec.1⟩
  have hf_spec : ∀ w : {w // w ∉ S_cut},
      ((w.1 = v ∧ (f w).1 = 0) ∨
       (w.1 = C.f u_t ∧ (f w).1 = 1) ∨
       ((w.1 = C.f q ∨ w.1 = C.f w_t) ∧ (f w).1 = 2) ∨
       (∃ k : Fin ℓ, ∃ hst : segStart Nv hne k ≠ t, w.1 = C.f k ∧ k ∉ Nv ∧
          (f w).1 = 3 + (e_nt ⟨segStart Nv hne k, Finset.mem_erase.mpr ⟨hst, segStart_mem Nv hne k⟩⟩).1)) :=
    fun w => (hidx_fn w).choose_spec.2
  have hsurj : Function.Surjective f := by
    intro ⟨m, hm⟩
    by_cases hm0 : m = 0
    · have hvS : v ∉ S_cut := by
        intro hmem; rcases Finset.mem_insert.mp hmem with h1 | h2
        · exact hv (h1 ▸ C.mem_verts.mpr ⟨p, rfl⟩)
        · obtain ⟨a, _, hae⟩ := Finset.mem_image.mp h2; exact hv (hae ▸ C.mem_verts.mpr ⟨a, rfl⟩)
      refine ⟨⟨v, hvS⟩, Fin.ext ?_⟩
      dsimp only
      rcases hf_spec ⟨v, hvS⟩ with ⟨_, h0⟩ | ⟨h1, _⟩ | ⟨h2 | h2, _⟩ | ⟨k, _, hk, _⟩
      · omega
      · exact False.elim (hv (by dsimp only at h1; rw [h1]; exact C.mem_verts.mpr ⟨u_t, rfl⟩))
      · exact False.elim (hv (by dsimp only at h2; rw [h2]; exact C.mem_verts.mpr ⟨q, rfl⟩))
      · exact False.elim (hv (by dsimp only at h2; rw [h2]; exact C.mem_verts.mpr ⟨w_t, rfl⟩))
      · exact False.elim (hv (by dsimp only at hk; rw [hk]; exact C.mem_verts.mpr ⟨k, rfl⟩))
    · by_cases hm1 : m = 1
      · have hutS : C.f u_t ∉ S_cut := by
          intro hmem; rcases Finset.mem_insert.mp hmem with h1 | h2
          · exact nextIdx_ne_self hℓ u_t (C.inj h1).symm
          · obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp h2
            have hae' : a = nextIdx t := C.inj hae
            exact max_cycle_no_consec_nbr C hmax hv t hvt (hae' ▸ (Finset.mem_filter.mp ha).2)
        refine ⟨⟨C.f u_t, hutS⟩, Fin.ext ?_⟩
        dsimp only
        rcases hf_spec ⟨C.f u_t, hutS⟩ with ⟨h0, _⟩ | ⟨_, h1⟩ | ⟨h2 | h2, _⟩ | ⟨k, hst, hk, hkN, _⟩
        · exact False.elim (hv (by dsimp only at h0; rw [← h0]; exact C.mem_verts.mpr ⟨u_t, rfl⟩))
        · omega
        · exact False.elim (by have h := C.inj h2; have := congrArg (cycDist q) h; rw [cycDist_self] at this; omega)
        · exact False.elim (by have h := C.inj h2; have := congrArg (cycDist q) h; omega)
        · exact False.elim (hst ((hseg_t_iff k hkN).mpr (Or.inl (C.inj hk).symm)))
      · by_cases hm2 : m = 2
        · have hqS : C.f q ∉ S_cut := by
            intro hmem; rcases Finset.mem_insert.mp hmem with h1 | h2
            · exact nextIdx_ne_self hℓ p (C.inj h1)
            · obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp h2; exact hnq (C.inj hae ▸ (Finset.mem_filter.mp ha).2)
          refine ⟨⟨C.f q, hqS⟩, Fin.ext ?_⟩
          dsimp only
          rcases hf_spec ⟨C.f q, hqS⟩ with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨k, hst, hk, hkN, _⟩
          · exact False.elim (hv (by dsimp only at h0; rw [← h0]; exact C.mem_verts.mpr ⟨q, rfl⟩))
          · exact False.elim (by have h := C.inj h1; have := congrArg (cycDist q) h; rw [cycDist_self] at this; omega)
          · omega
          · exact False.elim (hst ((hseg_t_iff k hkN).mpr (Or.inr (Or.inr (Or.inl (C.inj hk).symm)))))
        · let a := e_nt.symm ⟨m - 3, by omega⟩
          have ha_nt : a.1 ≠ t := (Finset.mem_erase.mp a.2).1
          have ha_Nv : a.1 ∈ Nv := (Finset.mem_erase.mp a.2).2
          have hna_not_Nv : nextIdx a.1 ∉ Nv := fun h =>
            max_cycle_no_consec_nbr C hmax hv a.1 (Finset.mem_filter.mp ha_Nv).2 (Finset.mem_filter.mp h).2
          have hna_ne_p : nextIdx a.1 ≠ p := fun h => by
            have ha_ut : a.1 = nextIdx t := nextIdx_injective hℓ h
            exact max_cycle_no_consec_nbr C hmax hv t hvt (ha_ut ▸ (Finset.mem_filter.mp ha_Nv).2)
          have hnaS : C.f (nextIdx a.1) ∉ S_cut := by
            intro hmem; rcases Finset.mem_insert.mp hmem with h1 | h2
            · exact hna_ne_p (C.inj h1)
            · obtain ⟨c, hc, hce⟩ := Finset.mem_image.mp h2; exact hna_not_Nv (C.inj hce ▸ hc)
          have hseg_na : segStart Nv hne (nextIdx a.1) = a.1 :=
            segStart_nextIdx_of_mem hℓ Nv hne ha_Nv hna_not_Nv
          refine ⟨⟨C.f (nextIdx a.1), hnaS⟩, Fin.ext ?_⟩
          dsimp only
          rcases hf_spec ⟨C.f (nextIdx a.1), hnaS⟩ with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2 | h2, _⟩ | ⟨k, hst, hk, hkN, hm_eq⟩
          · exact False.elim (hv (by dsimp only at h0; rw [← h0]; exact C.mem_verts.mpr ⟨nextIdx a.1, rfl⟩))
          · exact False.elim (ha_nt (nextIdx_injective hℓ (C.inj h1)))
          · exact False.elim (ha_nt (hseg_na.symm.trans ((hseg_t_iff (nextIdx a.1) hna_not_Nv).mpr (Or.inr (Or.inr (Or.inl (C.inj h2)))))))
          · exact False.elim (ha_nt (hseg_na.symm.trans ((hseg_t_iff (nextIdx a.1) hna_not_Nv).mpr (Or.inr (Or.inr (Or.inr (C.inj h2)))))))
          · have hkeq : k = nextIdx a.1 := (C.inj hk).symm
            have hsubeq : (⟨segStart Nv hne k, Finset.mem_erase.mpr ⟨hst, segStart_mem Nv hne k⟩⟩ : Nv_nt) = a :=
              Subtype.ext (hkeq ▸ hseg_na)
            rw [hm_eq, hsubeq, Equiv.apply_symm_apply]; dsimp; omega
  obtain ⟨x, y, hxy_adj, hxy_ne⟩ := htough S_cut ⟨C.f p, Finset.mem_insert_self _ _⟩ f hsurj
  have hseg_nt_Np_Nm : ∀ k : Fin ℓ, k ∉ Nv → segStart Nv hne k ≠ t →
      k ∈ Nv.image nextIdx ∨ k ∈ Nv.image prevIdx := fun k hkN hst => by
    by_contra hnot; push Not at hnot
    have hkT : k ∈ T_C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, fun hm => by
      rcases Finset.mem_union.mp hm with h1 | h2
      · rcases Finset.mem_union.mp h1 with hN | hP
        · exact hkN hN
        · exact hnot.1 hP
      · exact hnot.2 h2⟩
    rw [hTC_eq] at hkT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hkT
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
  have hq_adj_nt : ∃ k : Fin ℓ, k ∉ Nv ∧ segStart Nv hne k ≠ t ∧ H.Adj (C.f q) (C.f k) := by
    have h_ut_in_Np : u_t ∈ Nv.image nextIdx := Finset.mem_image.mpr ⟨t, ht_mem, rfl⟩
    have h_wt_in_Nm : w_t ∈ Nv.image prevIdx := Finset.mem_image.mpr ⟨vt1, hv5_mem, prevIdx_nextIdx hℓ w_t⟩
    have h_ut_notN : u_t ∉ Nv := fun h => max_cycle_no_consec_nbr C hmax hv t hvt (Finset.mem_filter.mp h).2
    have h_wt_notN : w_t ∉ Nv := fun h => max_cycle_no_consec_nbr C hmax hv w_t (Finset.mem_filter.mp h).2 hv5
    have h_ut_seg : segStart Nv hne u_t = t := (hseg_t_iff u_t h_ut_notN).mpr (Or.inl rfl)
    have h_wt_seg : segStart Nv hne w_t = t := (hseg_t_iff w_t h_wt_notN).mpr (Or.inr (Or.inr (Or.inr rfl)))
    rcases hf_spec x with ⟨hxv, _⟩ | ⟨hxut, hx1⟩ | ⟨hxq | hxwt, hx2⟩ | ⟨kx, hkx_st, hxk, hkxN, hx3⟩
    · exact False.elim (hno_v x y hxv hxy_adj)
    · rcases hf_spec y with ⟨hyv, _⟩ | ⟨_, hy1⟩ | ⟨hyq | hywt, _⟩ | ⟨ky, hky_st, hyk, hkyN, _⟩
      · exact False.elim (hno_v y x hyv hxy_adj.symm)
      · exact False.elim (hxy_ne (Fin.ext (hx1.trans hy1.symm)))
      · exact False.elim (hnot_ut_q (hxut ▸ hyq ▸ hxy_adj))
      · exact False.elim (hnot_ut_wt (hxut ▸ hywt ▸ hxy_adj))
      · exact False.elim (hno_cross_NpNm u_t ky h_ut_notN hkyN (Or.inl h_ut_in_Np)
          (hseg_nt_Np_Nm ky hkyN hky_st) (h_ut_seg.symm ▸ hky_st.symm) (hxut ▸ hyk ▸ hxy_adj))
    · rcases hf_spec y with ⟨hyv, _⟩ | ⟨hyut, _⟩ | ⟨_, hy2⟩ | ⟨ky, hky_st, hyk, hkyN, _⟩
      · exact False.elim (hno_v y x hyv hxy_adj.symm)
      · exact False.elim (hnot_ut_q (hxq ▸ hyut ▸ hxy_adj.symm))
      · exact False.elim (hxy_ne (Fin.ext (hx2.trans hy2.symm)))
      · exact ⟨ky, hkyN, hky_st, hxq ▸ hyk ▸ hxy_adj⟩
    · rcases hf_spec y with ⟨hyv, _⟩ | ⟨hyut, _⟩ | ⟨_, hy2⟩ | ⟨ky, hky_st, hyk, hkyN, _⟩
      · exact False.elim (hno_v y x hyv hxy_adj.symm)
      · exact False.elim (hnot_ut_wt (hxwt ▸ hyut ▸ hxy_adj.symm))
      · exact False.elim (hxy_ne (Fin.ext (hx2.trans hy2.symm)))
      · exact False.elim (hno_cross_NpNm w_t ky h_wt_notN hkyN (Or.inr h_wt_in_Nm)
          (hseg_nt_Np_Nm ky hkyN hky_st) (h_wt_seg.symm ▸ hky_st.symm) (hxwt ▸ hyk ▸ hxy_adj))
    · rcases hf_spec y with ⟨hyv, _⟩ | ⟨hyut, _⟩ | ⟨hyq | hywt, _⟩ | ⟨ky, hky_st, hyk, hkyN, hy3⟩
      · exact False.elim (hno_v y x hyv hxy_adj.symm)
      · exact False.elim (hno_cross_NpNm kx u_t hkxN h_ut_notN (hseg_nt_Np_Nm kx hkxN hkx_st)
          (Or.inl h_ut_in_Np) (h_ut_seg.symm ▸ hkx_st) (hxk ▸ hyut ▸ hxy_adj))
      · exact ⟨kx, hkxN, hkx_st, hxk ▸ hyq ▸ hxy_adj.symm⟩
      · exact False.elim (hno_cross_NpNm kx w_t hkxN h_wt_notN (hseg_nt_Np_Nm kx hkxN hkx_st)
          (Or.inr h_wt_in_Nm) (h_wt_seg.symm ▸ hkx_st) (hxk ▸ hywt ▸ hxy_adj))
      · have hseg_ne : segStart Nv hne kx ≠ segStart Nv hne ky := fun h => by
          have hsubeq : (⟨segStart Nv hne kx, Finset.mem_erase.mpr ⟨hkx_st, segStart_mem Nv hne kx⟩⟩ : Nv_nt) =
                        ⟨segStart Nv hne ky, Finset.mem_erase.mpr ⟨hky_st, segStart_mem Nv hne ky⟩⟩ := Subtype.ext h
          exact hxy_ne (Fin.ext (by rw [hx3, hy3, hsubeq]))
        exact False.elim (hno_cross_NpNm kx ky hkxN hkyN (hseg_nt_Np_Nm kx hkxN hkx_st)
          (hseg_nt_Np_Nm ky hkyN hky_st) hseg_ne (hxk ▸ hyk ▸ hxy_adj))
  obtain ⟨k, hkN, hkst, hqk⟩ := hq_adj_nt
  have hk_in_Nm : k ∈ Nv.image prevIdx := by
    rcases hseg_nt_Np_Nm k hkN hkst with hkp | hkm
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hkp
      have hj_ne_t : j ≠ t := fun h => hkst ((hseg_t_iff (nextIdx j) hkN).mpr (Or.inl (congrArg nextIdx h)))
      exact False.elim (hoa9_c5_no_q_uj C hmax hv hvt hnp hnq hv5 hvp hvn (Finset.mem_filter.mp hj).2 hj_ne_t hup hqk)
    · exact hkm
  obtain ⟨bj, hbj_mem, rfl⟩ := Finset.mem_image.mp hk_in_Nm
  have hvbj : H.Adj v (C.f bj) := (Finset.mem_filter.mp hbj_mem).2
  have hbj_ne_vt1 : bj ≠ vt1 := fun h => hkst ((hseg_t_iff (prevIdx bj) hkN).mpr
    (Or.inr (Or.inr (Or.inr (by rw [h, prevIdx_nextIdx hℓ])))))
  have hwj_ne_u : prevIdx bj ≠ u := fun h => by
    have ha_ne_t : prevIdx u ≠ t := fun h' => by
      have : u = u_t := by rw [← nextIdx_prevIdx hℓ u, h']
      exact hnp (by rw [show p = nextIdx u_t from rfl, ← this]; exact hvn)
    have hq_u : H.Adj (C.f q) (C.f (nextIdx (prevIdx u))) := by rw [nextIdx_prevIdx hℓ, ← h]; exact hqk
    exact hoa9_c5_no_q_uj C hmax hv hvt hnp hnq hv5 hvp hvn hvp ha_ne_t hup hq_u
  have hbefore : cycDist q (prevIdx bj) + 1 = cycDist q bj ∧ cycDist q bj ≤ cycDist q (prevIdx u) :=
    hoa9_c5_wj_before_u C hmax hv hvt hnp hnq hv5 hvp hvn hvbj hbj_ne_vt1 hwj_ne_u hup hqk
  obtain ⟨hdwj, hbj_le_pu⟩ := hbefore
  have hbj_rng := hNv_rng bj hvbj
  have h2_le_wj : 2 ≤ cycDist q (prevIdx bj) := by
    have : cycDist q bj ≠ 2 := fun h => hbj_ne_vt1 (cycDist_eq_of_eq_mod (h.trans hd_qvt1.symm))
    omega
  have hwt_na : ¬ H.Adj (C.f w_t) (C.f (nextIdx u)) ∧ ¬ H.Adj (C.f w_t) (C.f bj) ∧ ¬ H.Adj (C.f w_t) (C.f p) :=
    hoa9_c5_wt_non_adjs C hmax hv hvt hnp hnq hv5 hvp hvn hvbj hup hqk hdwj h2_le_wj hbj_le_pu
  obtain ⟨hwt_n_nu, hwt_n_bj, hwt_n_p⟩ := hwt_na
  have hwt_sub : H.neighborFinset (C.f w_t) ⊆ insert (C.f q) (((Nv.erase (nextIdx u)).erase bj).image C.f) := by
    intro z hz
    have hadj : H.Adj (C.f w_t) z := (H.mem_neighborFinset _ _).mp hz
    have hzv : z ≠ v := fun h => max_cycle_no_consec_nbr C hmax hv w_t (h ▸ hadj.symm) hv5
    obtain ⟨m, rfl⟩ := C.mem_verts.mp (hall_on_C z hzv)
    by_cases hmN : m ∈ Nv
    · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨m, ?_, rfl⟩)
      refine Finset.mem_erase.mpr ⟨fun h1 => hwt_n_bj (h1 ▸ hadj),
        Finset.mem_erase.mpr ⟨fun h2 => hwt_n_nu (h2 ▸ hadj), hmN⟩⟩
    · by_cases hmNp : m ∈ Nv.image nextIdx
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hmNp
        by_cases hat : a = t
        · exact False.elim (hnot_ut_wt (by subst hat; exact hadj.symm))
        · have hseg_ne : segStart Nv hne (nextIdx a) ≠ segStart Nv hne (prevIdx vt1) := by
            rw [segStart_nextIdx_of_mem hℓ Nv hne ha hmN, prevIdx_nextIdx hℓ,
                (hseg_t_iff w_t (fun h => max_cycle_no_consec_nbr C hmax hv w_t (Finset.mem_filter.mp h).2 hv5)).mpr (Or.inr (Or.inr (Or.inr rfl)))]
            exact hat
          exact False.elim (hcl2 a ha vt1 hv5_mem hseg_ne (by rw [prevIdx_nextIdx hℓ]; exact hadj.symm))
      · by_cases hmNm : m ∈ Nv.image prevIdx
        · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hmNm
          exact False.elim (hL4_prev _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨vt1, hv5_mem, by rw [prevIdx_nextIdx hℓ]⟩)))
            _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩))) hadj)
        · have hmT : m ∈ T_C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ m, fun hm => by
            rcases Finset.mem_union.mp hm with h1 | h2
            · rcases Finset.mem_union.mp h1 with hN | hP
              · exact hmN hN
              · exact hmNp hP
            · exact hmNm h2⟩
          rw [hTC_eq] at hmT
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmT
          rcases hmT with rfl | rfl
          · exact False.elim (hwt_n_p hadj)
          · exact Finset.mem_insert_self _ _
  have hbj_ne_nu : bj ≠ nextIdx u := fun h => by
    have := congrArg (cycDist q) h; omega
  have hnu_mem : nextIdx u ∈ Nv := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvn⟩
  have hcard_le : H.degree (C.f w_t) ≤ 1 + (Nv.card - 2) := by
    calc H.degree (C.f w_t)
        = (H.neighborFinset (C.f w_t)).card := (H.card_neighborFinset_eq_degree _).symm
      _ ≤ (insert (C.f q) (((Nv.erase (nextIdx u)).erase bj).image C.f)).card := Finset.card_le_card hwt_sub
      _ ≤ 1 + (((Nv.erase (nextIdx u)).erase bj).image C.f).card := by
          have := Finset.card_insert_le (C.f q) (((Nv.erase (nextIdx u)).erase bj).image C.f); omega
      _ = 1 + ((Nv.erase (nextIdx u)).erase bj).card := by rw [Finset.card_image_of_injective _ C.inj]
      _ = 1 + (Nv.card - 2) := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hbj_ne_nu, hbj_mem⟩),
              Finset.card_erase_of_mem hnu_mem]; omega
  omega

/-- **Hoa Lemma 9 Claim 5 (`hoa9_claim5_nbr_eq`, Full 0-Sorry)**:
Under the Lemma 9 contradiction hypothesis, for every longest cycle `C` avoiding `v` with
`deg v = μ` and every 1-segment `u ∈ S_idx`,
  **`H.neighborFinset (C.f u) = H.neighborFinset v`**! -/
theorem hoa9_claim5_nbr_eq (H : SimpleGraph W) [DecidableRel H.Adj]
    (htough : IsOneTough H)
    {ℓ σ₃ μ : ℕ} (C : CycleVec H ℓ) (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    (hdom_all : ∀ C' : CycleVec H ℓ, ∀ x ∉ C'.verts, ∀ y ∉ C'.verts, ¬ H.Adj x y)
    (hℓ_lt : ℓ < Fintype.card W)
    (hσ3_ge : Fintype.card W ≤ σ₃)
    (hsigma3 : ∀ x y z : W, x ≠ y → x ≠ z → y ≠ z →
      ¬ H.Adj x y → ¬ H.Adj x z → ¬ H.Adj y z →
      σ₃ ≤ H.degree x + H.degree y + H.degree z)
    (hμ_max : ∀ (C' : CycleVec H ℓ) (w : W), w ∉ C'.verts → H.degree w ≤ μ)
    (hμ_ge : σ₃ ≤ 3 * μ)
    (hcontra : ∀ (C' : CycleVec H ℓ) (w : W), w ∉ C'.verts → H.degree w = μ →
      (Finset.univ.filter (fun i : Fin ℓ => H.Adj w (C'.f (prevIdx i)) ∧ H.Adj w (C'.f (nextIdx i)))).card +
        Fintype.card W ≤ σ₃ + 3)
    {v : W} (hv : v ∉ C.verts) (hdegv : H.degree v = μ) (hdegv2 : 2 ≤ H.degree v)
    {u : Fin ℓ}
    (huS : u ∈ Finset.univ.filter (fun i : Fin ℓ => H.Adj v (C.f (prevIdx i)) ∧ H.Adj v (C.f (nextIdx i)))) :
    H.neighborFinset (C.f u) = H.neighborFinset v := by
  have hℓ := C.hm
  let Nv := Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a))
  let T_C := Finset.univ \ (Nv ∪ Nv.image nextIdx ∪ Nv.image prevIdx)
  have hdom : ∀ x ∉ C.verts, ∀ y ∉ C.verts, ¬ H.Adj x y := hdom_all C
  have hsigma3_n : ∀ x y z : W, x ≠ y → x ≠ z → y ≠ z →
      ¬ H.Adj x y → ¬ H.Adj x z → ¬ H.Adj y z →
      Fintype.card W ≤ H.degree x + H.degree y + H.degree z :=
    fun x y z h1 h2 h3 h4 h5 h6 => hσ3_ge.trans (hsigma3 x y z h1 h2 h3 h4 h5 h6)
  have hcl34 := hoa9_claim3_and_claim4 H htough C hmax hdom_all hℓ_lt hσ3_ge hsigma3 hμ_max hμ_ge hcontra hv hdegv hdegv2
  have hℓ_eq : ℓ = Fintype.card W - 1 := hcl34.2.2.1
  obtain ⟨t, ht_mem, hTC_eq, hv5_mem⟩ := hcl34.2.2.2.2.1
  have hTC_eq' : T_C = {nextIdx (nextIdx t), nextIdx (nextIdx (nextIdx t))} := hTC_eq
  have hdegu : H.degree (C.f u) = μ := hcl34.2.2.2.2.2.2.2 u huS
  have hL3 := bmsv_lemma8_indep H C hmax hdom hsigma3_n hv hdegv2
  have hL4_prev := hoa_lemma4_indep_prev H C hmax hdom hsigma3_n hv hdegv2
  have hvp : H.Adj v (C.f (prevIdx u)) := (Finset.mem_filter.mp huS).2.1
  have hvn : H.Adj v (C.f (nextIdx u)) := (Finset.mem_filter.mp huS).2.2
  have hno_p : ¬ H.Adj (C.f u) (C.f (nextIdx (nextIdx t))) :=
    hoa9_claim5_no_u_adj_p H htough C hmax hdom_all hℓ_lt hσ3_ge hsigma3 hμ_max hμ_ge hcontra hv hdegv hdegv2 ht_mem hTC_eq hv5_mem huS
  have hno_q : ¬ H.Adj (C.f u) (C.f (nextIdx (nextIdx (nextIdx t)))) := by
    let vt1 := nextIdx (nextIdx (nextIdx (nextIdx (nextIdx t))))
    have hrv_verts : v ∉ C.reverse.verts := by rwa [C.reverse_verts]
    have hrv_t : revIdx vt1 ∈ Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.reverse.f a)) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [CycleVec.reverse]; rw [revIdx_involutive]; exact (Finset.mem_filter.mp hv5_mem).2
    have hrv_next : ∀ k : Fin ℓ, nextIdx (revIdx k) = revIdx (prevIdx k) := fun k => (revIdx_prevIdx hℓ k).symm
    have hrv_prev : ∀ k : Fin ℓ, prevIdx (revIdx k) = revIdx (nextIdx k) := fun k => (revIdx_nextIdx hℓ k).symm
    have hrv_5 : nextIdx (nextIdx (nextIdx (nextIdx (nextIdx (revIdx vt1))))) ∈
        Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.reverse.f a)) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [CycleVec.reverse, vt1]
      simp only [hrv_next, prevIdx_nextIdx hℓ, revIdx_involutive]
      exact (Finset.mem_filter.mp ht_mem).2
    have hrv_uS : revIdx u ∈ Finset.univ.filter (fun i : Fin ℓ =>
        H.Adj v (C.reverse.f (prevIdx i)) ∧ H.Adj v (C.reverse.f (nextIdx i))) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · dsimp only [CycleVec.reverse]; rw [hrv_prev, revIdx_involutive]; exact hvn
      · dsimp only [CycleVec.reverse]; rw [hrv_next, revIdx_involutive]; exact hvp
    have hrv_TC : Finset.univ \ (Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.reverse.f a)) ∪
        (Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.reverse.f a))).image nextIdx ∪
        (Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.reverse.f a))).image prevIdx) =
        {nextIdx (nextIdx (revIdx vt1)), nextIdx (nextIdx (nextIdx (revIdx vt1)))} := by
      ext k
      have hk_iff : k ∈ Finset.univ \ (Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.reverse.f a)) ∪
          (Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.reverse.f a))).image nextIdx ∪
          (Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.reverse.f a))).image prevIdx) ↔ revIdx k ∈ T_C := by
        simp only [T_C, Nv, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_filter, Finset.mem_image, CycleVec.reverse, not_or]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          refine ⟨⟨h1, ?_⟩, ?_⟩
          · rintro ⟨a, ha, hae⟩
            exact h3 ⟨revIdx a, by rwa [revIdx_involutive], by rw [hrv_prev, hae, revIdx_involutive]⟩
          · rintro ⟨a, ha, hae⟩
            exact h2 ⟨revIdx a, by rwa [revIdx_involutive], by rw [hrv_next, hae, revIdx_involutive]⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩
          refine ⟨⟨h1, ?_⟩, ?_⟩
          · rintro ⟨a, ha, hae⟩
            exact h3 ⟨revIdx a, ha, by rw [hrv_prev, hae]⟩
          · rintro ⟨a, ha, hae⟩
            exact h2 ⟨revIdx a, ha, by rw [hrv_next, hae]⟩
      rw [hk_iff, hTC_eq']
      dsimp only [vt1]
      simp only [hrv_next, prevIdx_nextIdx hℓ, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h1 | h2)
        · exact Or.inr (by rw [← revIdx_involutive k, h1])
        · exact Or.inl (by rw [← revIdx_involutive k, h2])
      · rintro (h1 | h2)
        · exact Or.inr (by rw [h1, revIdx_involutive])
        · exact Or.inl (by rw [h2, revIdx_involutive])
    have hno := hoa9_claim5_no_u_adj_p H htough C.reverse hmax hdom_all hℓ_lt hσ3_ge hsigma3
      hμ_max hμ_ge hcontra hrv_verts hdegv hdegv2 hrv_t hrv_TC hrv_5 hrv_uS
    dsimp only [CycleVec.reverse, vt1] at hno
    simp only [hrv_next, prevIdx_nextIdx hℓ, revIdx_involutive] at hno
    exact hno
  have hall_on_C : ∀ w : W, w ≠ v → w ∈ C.verts := fun w hwv => by
    by_contra hwC
    have hsub : insert v (insert w C.verts) ⊆ Finset.univ := Finset.subset_univ _
    have h1 : v ∉ insert w C.verts := by simp only [Finset.mem_insert, not_or]; exact ⟨hwv.symm, hv⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem hwC, C.card_verts, Finset.card_univ] at hc
    omega
  have hsub : H.neighborFinset (C.f u) ⊆ H.neighborFinset v := by
    intro w hw
    have huw : H.Adj (C.f u) w := (H.mem_neighborFinset _ _).mp hw
    have hwv : w ≠ v := fun h => max_cycle_no_consec_nbr C hmax hv (prevIdx u) hvp
      (by rw [nextIdx_prevIdx hℓ]; exact h ▸ huw.symm)
    obtain ⟨m, rfl⟩ := C.mem_verts.mp (hall_on_C w hwv)
    by_cases hmN : m ∈ Nv
    · exact (H.mem_neighborFinset v _).mpr (Finset.mem_filter.mp hmN).2
    · by_cases hmNp : m ∈ Nv.image nextIdx
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hmNp
        exact False.elim (hL3 _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨prevIdx u,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvp⟩, by rw [nextIdx_prevIdx hℓ]⟩))
          _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)) huw)
      · by_cases hmNm : m ∈ Nv.image prevIdx
        · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hmNm
          exact False.elim (hL4_prev _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨nextIdx u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvn⟩, by rw [prevIdx_nextIdx hℓ]⟩)))
            _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩))) huw)
        · have hmT : m ∈ T_C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ m, fun hm => by
            rcases Finset.mem_union.mp hm with h1 | h2
            · rcases Finset.mem_union.mp h1 with hN | hP
              · exact hmN hN
              · exact hmNp hP
            · exact hmNm h2⟩
          rw [hTC_eq'] at hmT
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmT
          rcases hmT with rfl | rfl
          · exact False.elim (hno_p huw)
          · exact False.elim (hno_q huw)
  apply Finset.eq_of_subset_of_card_le hsub
  rw [H.card_neighborFinset_eq_degree, H.card_neighborFinset_eq_degree, hdegv, hdegu]

end WOWII190
