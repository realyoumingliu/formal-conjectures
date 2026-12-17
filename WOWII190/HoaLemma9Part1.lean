import WOWII190.HoaLemma7

namespace WOWII190

open SimpleGraph Finset Classical

variable {W : Type*} [Fintype W] [DecidableEq W]

/-! ## Hoa (1998) Lemma 9 Part 1: Claims 1–4 (`HoaLemma9Part1.lean`, 0 sorry)
1. `hoa9_claim1`: `3 * μ + |T_C| ≤ σ₃ + 2`, `|T_C| ≤ 2`, strict if `3 * μ ≠ σ₃` or `ℓ ≠ n - 1`.
2. `hoa9_claim2_no_adj_u0_succ`: `u ∈ S_idx`, `u ≠ u₀`, `u₀ ~ w₀` ⟹ `¬ H.Adj (C.f u) (C.f (nextIdx u₀))`.
3. `hoa9_claim2_empty_J`: **Claim 2** (`ℑ = ∅`).
4. `hoa9_claim3_and_claim4`: **Claims 3 & 4** (`|T_C| = 2`, `3 * μ = σ₃`, `ℓ = n - 1`, `|S_idx| ≥ 3`,
   unique 4-segment `T_C = {next² t, next³ t}`, and `deg ≥ μ` on `Nv⁺ ∪ Nv⁻` with equality on `S_idx`).
-/

/-- **Hoa Lemma 9 Claim 1**:
Under `s + n ≤ σ₃ + 3`, `ℓ < n`, `deg v = μ`, `σ₃ ≤ 3 * μ`:
`3 * μ + |T_C| ≤ σ₃ + 2`, `|T_C| ≤ 2`, and `(3 * μ ≠ σ₃ ∨ ℓ ≠ n - 1) → |T_C| ≤ 1`. -/
lemma hoa9_claim1 (H : SimpleGraph W) [DecidableRel H.Adj]
    {ℓ σ₃ μ : ℕ} (C : CycleVec H ℓ) (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    (hdom : ∀ x ∉ C.verts, ∀ y ∉ C.verts, ¬ H.Adj x y)
    (hℓ_lt : ℓ < Fintype.card W) (hμ_ge : σ₃ ≤ 3 * μ)
    {v : W} (hv : v ∉ C.verts) (hdegv : H.degree v = μ)
    (hs_le : (Finset.univ.filter (fun i : Fin ℓ => H.Adj v (C.f (prevIdx i)) ∧ H.Adj v (C.f (nextIdx i)))).card +
      Fintype.card W ≤ σ₃ + 3) :
    let Nv := Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a))
    let T_C := Finset.univ \ (Nv ∪ Nv.image nextIdx ∪ Nv.image prevIdx)
    3 * μ + T_C.card ≤ σ₃ + 2 ∧ T_C.card ≤ 2 ∧
    ((3 * μ ≠ σ₃ ∨ ℓ ≠ Fintype.card W - 1) → T_C.card ≤ 1) := by
  intro Nv T_C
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
  have hid : ℓ + (Finset.univ.filter (fun i : Fin ℓ => H.Adj v (C.f (prevIdx i)) ∧ H.Adj v (C.f (nextIdx i)))).card =
      3 * Nv.card + T_C.card := by
    convert hoa_len_identity C hmax hv
  refine ⟨by omega, by omega, fun h => by rcases h with h1 | h2 <;> omega⟩

omit [Fintype W] in
/-- **Hoa Lemma 9 Claim 2 Splice (L344 & L354)**:
If `u ∈ S_idx` (`v ~ prevIdx u`, `v ~ nextIdx u`), `a₀, b₀ ∈ Nv` with `u₀ = nextIdx a₀ ~ prevIdx b₀ = w₀`,
`u ≠ u₀`, `u ≠ w₀`, then `¬ H.Adj (C.f u) (C.f (nextIdx u₀))`! -/
lemma hoa9_claim2_no_adj_u0_succ {H : SimpleGraph W} {ℓ : ℕ}
    (C : CycleVec H ℓ) (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    {v : W} (hv : v ∉ C.verts) {a₀ b₀ u : Fin ℓ}
    (hva₀ : H.Adj v (C.f a₀)) (hvb₀ : H.Adj v (C.f b₀))
    (hvp : H.Adj v (C.f (prevIdx u))) (hvn : H.Adj v (C.f (nextIdx u)))
    (hcross : H.Adj (C.f (nextIdx a₀)) (C.f (prevIdx b₀)))
    (hu_ne_u0 : u ≠ nextIdx a₀) (hu_ne_w0 : u ≠ prevIdx b₀)
    (hadj : H.Adj (C.f u) (C.f (nextIdx (nextIdx a₀)))) : False := by
  have hℓ := C.hm
  have hu0_not_v : ¬ H.Adj v (C.f (nextIdx a₀)) := fun h => max_cycle_no_consec_nbr C hmax hv a₀ hva₀ h
  have hw0_not_v : ¬ H.Adj v (C.f (prevIdx b₀)) := fun h =>
    max_cycle_no_consec_nbr C hmax hv (prevIdx b₀) h (by rw [nextIdx_prevIdx hℓ]; exact hvb₀)
  have hu_not_v : ¬ H.Adj v (C.f u) := fun h =>
    max_cycle_no_consec_nbr C hmax hv (prevIdx u) hvp (by rw [nextIdx_prevIdx hℓ]; exact h)
  have hu0_ne_w0 : nextIdx a₀ ≠ prevIdx b₀ := fun h => H.loopless.irrefl _ (h ▸ hcross)
  have hpos_u : 0 < cycDist (nextIdx a₀) u := by
    by_contra h0; exact hu_ne_u0 ((cycDist_eq_zero_iff _ _).mp (by omega)).symm
  have hpos_w0 : 0 < cycDist (nextIdx a₀) (prevIdx b₀) := by
    by_contra h0; exact hu0_ne_w0 ((cycDist_eq_zero_iff _ _).mp (by omega))
  have hd_u0_nu0 : cycDist (nextIdx a₀) (nextIdx (nextIdx a₀)) = 1 := by
    have := cycDist_nextIdx_right hℓ (nextIdx a₀) (nextIdx a₀) (nextIdx_ne_self hℓ _); rwa [cycDist_self] at this
  have hdu_ne_w0 : cycDist (nextIdx a₀) u ≠ cycDist (nextIdx a₀) (prevIdx b₀) := fun h =>
    hu_ne_w0 (cycDist_eq_of_eq_mod h)
  have hb0_ne_u0 : b₀ ≠ nextIdx a₀ := fun h => hu0_not_v (h ▸ hvb₀)
  have hd_b0 : cycDist (nextIdx a₀) b₀ = cycDist (nextIdx a₀) (prevIdx b₀) + 1 := by
    have := cycDist_nextIdx_right hℓ (nextIdx a₀) (prevIdx b₀) (by rw [nextIdx_prevIdx hℓ]; exact hb0_ne_u0)
    rwa [nextIdx_prevIdx hℓ] at this
  have hd_a0 : cycDist (nextIdx a₀) a₀ = ℓ - 1 := by
    have h1 : cycDist a₀ (nextIdx a₀) = 1 := by
      have := cycDist_nextIdx_right hℓ a₀ a₀ (nextIdx_ne_self hℓ a₀); rwa [cycDist_self] at this
    have := cycDist_add_symm a₀ (nextIdx a₀) (nextIdx_ne_self hℓ a₀).symm; omega
  have hd_pu : cycDist (nextIdx a₀) (prevIdx u) + 1 = cycDist (nextIdx a₀) u :=
    cycDist_prevIdx_right hℓ (nextIdx a₀) u hu_ne_u0.symm
  have hpu_ne_u0 : prevIdx u ≠ nextIdx a₀ := fun h => hu0_not_v (h ▸ hvp)
  have hpos_pu : 0 < cycDist (nextIdx a₀) (prevIdx u) := by
    by_contra h0; exact hpu_ne_u0 ((cycDist_eq_zero_iff _ _).mp (by omega)).symm
  by_cases hcase : cycDist (nextIdx a₀) u < cycDist (nextIdx a₀) (prevIdx b₀)
  · have hlt_b0 := cycDist_lt (by omega : 0 < ℓ) (nextIdx a₀) b₀
    have hsym_b0 := cycDist_add_symm (nextIdx a₀) b₀ hb0_ne_u0.symm
    have hdb_w0 : cycDist b₀ (prevIdx b₀) = ℓ - 1 := by
      have h1 : cycDist (prevIdx b₀) b₀ = 1 := by
        have := cycDist_nextIdx_right hℓ (prevIdx b₀) (prevIdx b₀) (nextIdx_ne_self hℓ _); rwa [cycDist_self, nextIdx_prevIdx hℓ] at this
      have := cycDist_add_symm (prevIdx b₀) b₀ (prevIdx_ne_self hℓ b₀); omega
    have hnu0_ne_b0 : nextIdx (nextIdx a₀) ≠ b₀ := fun h => by
      have : nextIdx a₀ = prevIdx b₀ := by rw [← prevIdx_nextIdx hℓ (nextIdx a₀), h]
      exact hu0_ne_w0 this
    have hdb_nu0 : cycDist b₀ (nextIdx (nextIdx a₀)) = cycDist b₀ (nextIdx a₀) + 1 :=
      cycDist_nextIdx_right hℓ b₀ (nextIdx a₀) hnu0_ne_b0
    have hadd_pu := cycDist_add_of_le (nextIdx a₀) (prevIdx u) b₀ (by omega)
    have hsym_pu := cycDist_add_symm (prevIdx u) b₀ (fun h => by
      have : cycDist (nextIdx a₀) (prevIdx u) < cycDist (nextIdx a₀) b₀ := by omega
      rw [h] at this; omega)
    have hadd_u := cycDist_add_of_le (nextIdx a₀) u b₀ (by omega)
    have hsym_u := cycDist_add_symm u b₀ (fun h => hu_not_v (h ▸ hvb₀))
    let p1 := arcRev C (prevIdx u) (nextIdx (nextIdx a₀))
    let p2 := arcFwd C u (prevIdx b₀)
    let p3 := arcRev C (nextIdx a₀) b₀
    have hne1 : p1 ≠ [] := by intro h; have := congrArg List.length h; simp [p1, arcRev_length] at this
    have hne2 : p2 ≠ [] := by intro h; have := congrArg List.length h; simp [p2, arcFwd_length] at this
    have hne3 : p3 ≠ [] := by intro h; have := congrArg List.length h; simp [p3, arcRev_length] at this
    have ht1 := cycDist_add_of_le b₀ (nextIdx (nextIdx a₀)) (prevIdx u) (by omega)
    have ht2 := cycDist_add_of_le b₀ u (prevIdx b₀) (by omega)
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
        · exact arcRev_nodup C _ _
      · have hd0 : cycDist b₀ b₀ = 0 := cycDist_self _
        have hi1 := arcRev_in_interval C (base := b₀) (p := nextIdx (nextIdx a₀)) (q := prevIdx u) (by omega)
        have hi2 := arcFwd_in_interval C (base := b₀) (p := u) (q := prevIdx b₀) (by omega)
        have hi3 := arcRev_in_interval C (base := b₀) (p := b₀) (q := nextIdx a₀) (by rw [hd0]; exact Nat.zero_le _)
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
      isChain_append_of_adj hc2 (arcRev_isChain C _ _)
        (by simp) hne3 (by rw [List.getLast_append_of_ne_nil _ hne2]; simp [p2, p3, arcFwd_getLast, arcRev_head]; exact hcross.symm)
    have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
      have hlast : L.getLast hneL = C.f b₀ := by
        dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hne3]; exact arcRev_getLast C _ _
      have hhead : L.head hneL = v := by dsimp only [L]; simp
      rw [hlast, hhead]; exact hvb₀.symm
    have hC' := CycleVec.ofList L (by omega) hnodupL hcL hwrapL
    rw [hlenL] at hC'
    exact (hmax (ℓ + 1) (by omega)).false hC'
  · have hgt_w0 : cycDist (nextIdx a₀) (prevIdx b₀) < cycDist (nextIdx a₀) u := by omega
    have hu_ne_b0 : u ≠ b₀ := fun h => hu_not_v (h ▸ hvb₀)
    have hu_ne_a0 : u ≠ a₀ := fun h => hu_not_v (h ▸ hva₀)
    have hlt_u := cycDist_lt (by omega : 0 < ℓ) (nextIdx a₀) u
    have hb0_lt_u : cycDist (nextIdx a₀) b₀ < cycDist (nextIdx a₀) u := by
      have : cycDist (nextIdx a₀) u ≠ cycDist (nextIdx a₀) b₀ := fun h => hu_ne_b0 (cycDist_eq_of_eq_mod h)
      omega
    have hu_lt_a0 : cycDist (nextIdx a₀) u < cycDist (nextIdx a₀) a₀ := by
      have : cycDist (nextIdx a₀) u ≠ cycDist (nextIdx a₀) a₀ := fun h => hu_ne_a0 (cycDist_eq_of_eq_mod h)
      omega
    have hd_nu : cycDist (nextIdx a₀) (nextIdx u) = cycDist (nextIdx a₀) u + 1 :=
      cycDist_nextIdx_right hℓ (nextIdx a₀) u (fun h => hu0_not_v (h ▸ hvn))
    have hadd_u := cycDist_add_of_le (nextIdx a₀) b₀ u (by omega)
    have hadd_nu := cycDist_add_of_le (nextIdx a₀) b₀ (nextIdx u) (by omega)
    have hadd_a0 := cycDist_add_of_le (nextIdx a₀) b₀ a₀ (by omega)
    have hsym_b0 := cycDist_add_symm (nextIdx a₀) b₀ hb0_ne_u0.symm
    have hdb_w0 : cycDist b₀ (prevIdx b₀) = ℓ - 1 := by
      have h1 : cycDist (prevIdx b₀) b₀ = 1 := by
        have := cycDist_nextIdx_right hℓ (prevIdx b₀) (prevIdx b₀) (nextIdx_ne_self hℓ _); rwa [cycDist_self, nextIdx_prevIdx hℓ] at this
      have := cycDist_add_symm (prevIdx b₀) b₀ (prevIdx_ne_self hℓ b₀); omega
    have hnu0_ne_b0 : nextIdx (nextIdx a₀) ≠ b₀ := fun h =>
      hu0_ne_w0 (by rw [← prevIdx_nextIdx hℓ (nextIdx a₀), h])
    have hdb_nu0 : cycDist b₀ (nextIdx (nextIdx a₀)) = cycDist b₀ (nextIdx a₀) + 1 :=
      cycDist_nextIdx_right hℓ b₀ (nextIdx a₀) hnu0_ne_b0
    have hdb_nu0_le_w0 : cycDist b₀ (nextIdx (nextIdx a₀)) ≤ cycDist b₀ (prevIdx b₀) := by
      have := cycDist_lt (by omega : 0 < ℓ) b₀ (nextIdx (nextIdx a₀)); omega
    let p1 := arcFwd C (nextIdx u) (nextIdx a₀)
    let p2 := arcRev C (prevIdx b₀) (nextIdx (nextIdx a₀))
    let p3 := arcRev C u b₀
    have hne1 : p1 ≠ [] := by intro h; have := congrArg List.length h; simp [p1, arcFwd_length] at this
    have hne2 : p2 ≠ [] := by intro h; have := congrArg List.length h; simp [p2, arcRev_length] at this
    have hne3 : p3 ≠ [] := by intro h; have := congrArg List.length h; simp [p3, arcRev_length] at this
    have ht1 := cycDist_add_of_le b₀ (nextIdx u) (nextIdx a₀) (by omega)
    have ht2 := cycDist_add_of_le b₀ (nextIdx (nextIdx a₀)) (prevIdx b₀) hdb_nu0_le_w0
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
      · have hd0 : cycDist b₀ b₀ = 0 := cycDist_self _
        have hi1 := arcFwd_in_interval C (base := b₀) (p := nextIdx u) (q := nextIdx a₀) (by omega)
        have hi2 := arcRev_in_interval C (base := b₀) hdb_nu0_le_w0
        have hi3 := arcRev_in_interval C (base := b₀) (p := b₀) (q := u) (by rw [hd0]; exact Nat.zero_le _)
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
        (by simp) hne2 (by rw [List.getLast_append_of_ne_nil _ hne1]; simp [p1, p2, arcFwd_getLast, arcRev_head]; exact hcross)
    have hcL : L.IsChain H.Adj :=
      isChain_append_of_adj hc2 (arcRev_isChain C _ _)
        (by simp) hne3 (by rw [List.getLast_append_of_ne_nil _ hne2]; simp [p2, p3, arcRev_getLast, arcRev_head]; exact hadj.symm)
    have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
      have hlast : L.getLast hneL = C.f b₀ := by
        dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hne3]; exact arcRev_getLast C _ _
      have hhead : L.head hneL = v := by dsimp only [L]; simp
      rw [hlast, hhead]; exact hvb₀.symm
    have hC' := CycleVec.ofList L (by omega) hnodupL hcL hwrapL
    rw [hlenL] at hC'
    exact (hmax (ℓ + 1) (by omega)).false hC'

/-- **Hoa Lemma 9 Claim 2 (`ℑ = ∅`, Full 0-Sorry)**:
Under the Lemma 9 contradiction hypothesis (`s ≤ σ₃ - n + 3` for every longest cycle `C'` avoiding a
vertex `w` of max degree `μ`), any longest cycle `C` avoiding `v` with `deg v = μ` has **`ℑ = ∅`**! -/
theorem hoa9_claim2_empty_J (H : SimpleGraph W) [DecidableRel H.Adj]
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
    (hne : (Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a))).Nonempty) :
    let Nv := Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a))
    ∀ a ∈ Nv, ∀ b ∈ Nv,
      segStart Nv hne (nextIdx a) ≠ segStart Nv hne (prevIdx b) →
      ¬ H.Adj (C.f (nextIdx a)) (C.f (prevIdx b)) := by
  intro Nv
  have hℓ := C.hm
  have hdom : ∀ x ∉ C.verts, ∀ y ∉ C.verts, ¬ H.Adj x y := hdom_all C
  have hsigma3_n : ∀ x y z : W, x ≠ y → x ≠ z → y ≠ z →
      ¬ H.Adj x y → ¬ H.Adj x z → ¬ H.Adj y z →
      Fintype.card W ≤ H.degree x + H.degree y + H.degree z :=
    fun x y z h1 h2 h3 h4 h5 h6 => hσ3_ge.trans (hsigma3 x y z h1 h2 h3 h4 h5 h6)
  have hclaim1 := hoa9_claim1 H C hmax hdom hℓ_lt hμ_ge hv hdegv (hcontra C v hv hdegv)
  have hL3 := bmsv_lemma8_indep H C hmax hdom hsigma3_n hv hdegv2
  have hL4_prev := hoa_lemma4_indep_prev H C hmax hdom hsigma3_n hv hdegv2
  have hna_not_Nv : ∀ a ∈ Nv, nextIdx a ∉ Nv := fun a ha h =>
    max_cycle_no_consec_nbr C hmax hv a (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp h).2
  have hpa_not_Nv : ∀ b ∈ Nv, prevIdx b ∉ Nv := fun b hb h =>
    max_cycle_no_consec_nbr C hmax hv (prevIdx b) (Finset.mem_filter.mp h).2 (by rw [nextIdx_prevIdx hℓ]; exact (Finset.mem_filter.mp hb).2)
  obtain ⟨u₁, hu₁S, hdeg_u₁⟩ := hoa_lemma5_max_deg_1seg H htough C hmax hdom hσ3_ge hsigma3 hv
    (fun C' w hw => hdegv ▸ hμ_max C' w hw) hdegv2 (by omega) (by omega)
  let a₁ := prevIdx u₁
  have ha₁_mem : a₁ ∈ Nv := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu₁S).2.1⟩
  by_contra hJ_ne_not
  push Not at hJ_ne_not
  let J_set := Nv.filter (fun a : Fin ℓ => ∃ b ∈ Nv, segStart Nv hne (nextIdx a) ≠ segStart Nv hne (prevIdx b) ∧
    H.Adj (C.f (nextIdx a)) (C.f (prevIdx b)))
  have hJ_ne : J_set.Nonempty := by
    obtain ⟨a, ha, b, hb, hseg, hadj⟩ := hJ_ne_not
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, b, hb, hseg, hadj⟩⟩
  obtain ⟨a₀, ha₀J, ha₀_max⟩ := Finset.exists_max_image J_set (fun a => cycDist a₁ a) hJ_ne
  have ha₀ : a₀ ∈ Nv := (Finset.mem_filter.mp ha₀J).1
  obtain ⟨b₀, hb₀, hseg0, hcross⟩ := (Finset.mem_filter.mp ha₀J).2
  let aj₀ := segStart Nv hne (prevIdx b₀)
  have haj₀_mem : aj₀ ∈ Nv := segStart_mem Nv hne (prevIdx b₀)
  have haj₀_ne : aj₀ ≠ a₀ := by
    have h1 : segStart Nv hne (nextIdx a₀) = a₀ := segStart_nextIdx_of_mem hℓ Nv hne ha₀ (hna_not_Nv a₀ ha₀)
    intro h; exact hseg0 (h1.trans h.symm)
  have hva₀ : H.Adj v (C.f a₀) := (Finset.mem_filter.mp ha₀).2
  have hvb₀ : H.Adj v (C.f b₀) := (Finset.mem_filter.mp hb₀).2
  have hvaj₀ : H.Adj v (C.f aj₀) := (Finset.mem_filter.mp haj₀_mem).2
  have hS_max_adj : ∀ u ∈ Finset.univ.filter (fun i : Fin ℓ => H.Adj v (C.f (prevIdx i)) ∧ H.Adj v (C.f (nextIdx i))),
      H.degree (C.f u) = μ →
      H.Adj (C.f u) (C.f a₀) ∨ (H.Adj (C.f u) (C.f b₀) ∧ H.Adj (C.f u) (C.f aj₀)) := by
    intro u huS hdegu
    by_contra hfail
    push Not at hfail
    have hu_n_a0 : ¬ H.Adj (C.f u) (C.f a₀) := hfail.1
    have hvp : H.Adj v (C.f (prevIdx u)) := (Finset.mem_filter.mp huS).2.1
    have hvn : H.Adj v (C.f (nextIdx u)) := (Finset.mem_filter.mp huS).2.2
    have hu_in_Np : u ∈ Nv.image nextIdx := Finset.mem_image.mpr ⟨prevIdx u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvp⟩, nextIdx_prevIdx hℓ u⟩
    have hu_in_Nm : u ∈ Nv.image prevIdx := Finset.mem_image.mpr ⟨nextIdx u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvn⟩, prevIdx_nextIdx hℓ u⟩
    have hu_ne_u0 : u ≠ nextIdx a₀ := fun h => hu_n_a0 (by rw [h]; exact (C.adj a₀).symm)
    have hu_ne_w0 : u ≠ prevIdx b₀ := fun h =>
      hL3 _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a₀, ha₀, rfl⟩)) _
        (Finset.mem_union_right _ (by obtain ⟨c, hc, hce⟩ := Finset.mem_image.mp hu_in_Np; exact Finset.mem_image.mpr ⟨c, hc, congrArg C.f hce⟩))
        (h ▸ hcross)
    have hu_n_nu0 : ¬ H.Adj (C.f u) (C.f (nextIdx (nextIdx a₀))) :=
      hoa9_claim2_no_adj_u0_succ C hmax hv hva₀ hvb₀ hvp hvn hcross hu_ne_u0 hu_ne_w0
    have hu_n_pw0 : ¬ H.Adj (C.f u) (C.f (prevIdx (prevIdx b₀))) := by
      have h1 : H.Adj v (C.reverse.f (revIdx b₀)) := by dsimp only [CycleVec.reverse]; rw [revIdx_involutive]; exact hvb₀
      have h2 : H.Adj v (C.reverse.f (revIdx a₀)) := by dsimp only [CycleVec.reverse]; rw [revIdx_involutive]; exact hva₀
      have h3 : H.Adj v (C.reverse.f (prevIdx (revIdx u))) := by
        dsimp only [CycleVec.reverse]; rw [← revIdx_nextIdx hℓ, revIdx_involutive]; exact hvn
      have h4 : H.Adj v (C.reverse.f (nextIdx (revIdx u))) := by
        dsimp only [CycleVec.reverse]; rw [← revIdx_prevIdx hℓ, revIdx_involutive]; exact hvp
      have h5 : H.Adj (C.reverse.f (nextIdx (revIdx b₀))) (C.reverse.f (prevIdx (revIdx a₀))) := by
        dsimp only [CycleVec.reverse]; rw [← revIdx_prevIdx hℓ, ← revIdx_nextIdx hℓ, revIdx_involutive, revIdx_involutive]; exact hcross.symm
      have h6 : revIdx u ≠ nextIdx (revIdx b₀) := fun h => by
        rw [← revIdx_prevIdx hℓ] at h; exact hu_ne_w0 (revIdx_injective h)
      have h7 : revIdx u ≠ prevIdx (revIdx a₀) := fun h => by
        rw [← revIdx_nextIdx hℓ] at h; exact hu_ne_u0 (revIdx_injective h)
      intro hadj
      have h9 : H.Adj (C.reverse.f (revIdx u)) (C.reverse.f (nextIdx (nextIdx (revIdx b₀)))) := by
        dsimp only [CycleVec.reverse]; rw [← revIdx_prevIdx hℓ, ← revIdx_prevIdx hℓ, revIdx_involutive, revIdx_involutive]; exact hadj
      exact hoa9_claim2_no_adj_u0_succ C.reverse hmax (by rwa [C.reverse_verts]) h1 h2 h3 h4 h5 h6 h7 h9
    let C' := C.swapAt v hv u hvp.symm hvn
    have hu_not_C' : C.f u ∉ C'.verts := C.not_mem_swapAt_verts v hv u hvp.symm hvn
    have hcl1' := hoa9_claim1 H C' hmax (hdom_all C') hℓ_lt hμ_ge hu_not_C' hdegu (hcontra C' (C.f u) hu_not_C' hdegu)
    let N' := Finset.univ.filter (fun a : Fin ℓ => H.Adj (C.f u) (C'.f a))
    let T' := Finset.univ \ (N' ∪ N'.image nextIdx ∪ N'.image prevIdx)
    have hmem_T' : ∀ k : Fin ℓ, ¬ H.Adj (C.f u) (C'.f (prevIdx k)) →
        ¬ H.Adj (C.f u) (C'.f k) → ¬ H.Adj (C.f u) (C'.f (nextIdx k)) → k ∈ T' := fun k hp hk hn => by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, fun hmem => ?_⟩
      rcases Finset.mem_union.mp hmem with h1 | h2
      · rcases Finset.mem_union.mp h1 with hN | hP
        · exact hk (Finset.mem_filter.mp hN).2
        · obtain ⟨c, hc, hce⟩ := Finset.mem_image.mp hP
          have : c = prevIdx k := by rw [← prevIdx_nextIdx hℓ c, hce]
          exact hp (this ▸ (Finset.mem_filter.mp hc).2)
      · obtain ⟨c, hc, hce⟩ := Finset.mem_image.mp h2
        have : c = nextIdx k := by rw [← nextIdx_prevIdx hℓ c, hce]
        exact hn (this ▸ (Finset.mem_filter.mp hc).2)
    have hcf'_ne : ∀ k : Fin ℓ, ¬ H.Adj (C.f u) (C.f k) → ¬ H.Adj (C.f u) (C'.f k) := fun k hnk => by
      dsimp only [C', CycleVec.swapAt]
      by_cases hku : k = u
      · rw [if_pos hku]
        exact fun h => hL3 v (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩))
          (C.f u) (Finset.mem_union_right _ (by obtain ⟨c, hc, hce⟩ := Finset.mem_image.mp hu_in_Np; exact Finset.mem_image.mpr ⟨c, hc, congrArg C.f hce⟩)) h.symm
      · rw [if_neg hku]; exact hnk
    have hu_n_Np : ∀ c ∈ Nv, ¬ H.Adj (C.f u) (C.f (nextIdx c)) := fun c hc =>
      hL3 _ (Finset.mem_union_right _ (by obtain ⟨d, hd, hde⟩ := Finset.mem_image.mp hu_in_Np; exact Finset.mem_image.mpr ⟨d, hd, congrArg C.f hde⟩))
        _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c, hc, rfl⟩))
    have hu_n_Nm : ∀ c ∈ Nv, ¬ H.Adj (C.f u) (C.f (prevIdx c)) := fun c hc =>
      hL4_prev _ (Finset.mem_union_left _ (Finset.mem_union_right _ (by obtain ⟨d, hd, hde⟩ := Finset.mem_image.mp hu_in_Nm; exact Finset.mem_image.mpr ⟨d, hd, congrArg C.f hde⟩)))
        _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c, hc, rfl⟩)))
    have ha0_in_T' : a₀ ∈ T' := hmem_T' a₀ (hcf'_ne _ (hu_n_Nm a₀ ha₀)) (hcf'_ne _ hu_n_a0) (hcf'_ne _ (hu_n_Np a₀ ha₀))
    have hu0_in_T' : nextIdx a₀ ∈ T' := hmem_T' (nextIdx a₀)
      (by rw [prevIdx_nextIdx hℓ]; exact hcf'_ne _ hu_n_a0) (hcf'_ne _ (hu_n_Np a₀ ha₀)) (hcf'_ne _ hu_n_nu0)
    have hle2 : T'.card ≤ 2 := hcl1'.2.1
    by_cases hub0 : H.Adj (C.f u) (C.f b₀)
    · have hu_n_aj0 : ¬ H.Adj (C.f u) (C.f aj₀) := hfail.2 hub0
      have haj0_in_T' : aj₀ ∈ T' := hmem_T' aj₀ (hcf'_ne _ (hu_n_Nm aj₀ haj₀_mem)) (hcf'_ne _ hu_n_aj0) (hcf'_ne _ (hu_n_Np aj₀ haj₀_mem))
      have h3sub : ({a₀, nextIdx a₀, aj₀} : Finset (Fin ℓ)) ⊆ T' := by
        intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl | rfl
        · exact ha0_in_T'
        · exact hu0_in_T'
        · exact haj0_in_T'
      have hcard3 : ({a₀, nextIdx a₀, aj₀} : Finset (Fin ℓ)).card = 3 := by
        have h1 : a₀ ≠ nextIdx a₀ := (nextIdx_ne_self hℓ a₀).symm
        have h2 : a₀ ≠ aj₀ := haj₀_ne.symm
        have h3 : nextIdx a₀ ≠ aj₀ := fun h => hna_not_Nv a₀ ha₀ (h ▸ haj₀_mem)
        rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; push Not; exact ⟨h1, h2⟩),
            Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact h3), Finset.card_singleton]
      have hle3 : 3 ≤ T'.card := hcard3 ▸ Finset.card_le_card h3sub
      omega
    · have hw0_in_T' : prevIdx b₀ ∈ T' := hmem_T' (prevIdx b₀)
        (hcf'_ne _ hu_n_pw0) (hcf'_ne _ (hu_n_Nm b₀ hb₀)) (by rw [nextIdx_prevIdx hℓ]; exact hcf'_ne _ hub0)
      have h3sub : ({a₀, nextIdx a₀, prevIdx b₀} : Finset (Fin ℓ)) ⊆ T' := by
        intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl | rfl
        · exact ha0_in_T'
        · exact hu0_in_T'
        · exact hw0_in_T'
      have hcard3 : ({a₀, nextIdx a₀, prevIdx b₀} : Finset (Fin ℓ)).card = 3 := by
        have h1 : a₀ ≠ nextIdx a₀ := (nextIdx_ne_self hℓ a₀).symm
        have h2 : a₀ ≠ prevIdx b₀ := fun h => hpa_not_Nv b₀ hb₀ (h ▸ ha₀)
        have h3 : nextIdx a₀ ≠ prevIdx b₀ := fun h => H.loopless.irrefl _ (h ▸ hcross)
        rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; push Not; exact ⟨h1, h2⟩),
            Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact h3), Finset.card_singleton]
      have hle3 : 3 ≤ T'.card := hcard3 ▸ Finset.card_le_card h3sub
      omega
  have hmax_j0 : ∀ b ∈ Nv, segStart Nv hne (prevIdx b) ≠ aj₀ →
      ¬ H.Adj (C.f (nextIdx aj₀)) (C.f (prevIdx b)) := by
    intro b hb hsegb hadj_jb
    have haj0_in_J : aj₀ ∈ J_set := Finset.mem_filter.mpr ⟨haj₀_mem, b, hb, by
      rw [segStart_nextIdx_of_mem hℓ Nv hne haj₀_mem (hna_not_Nv aj₀ haj₀_mem)]; exact hsegb.symm, hadj_jb⟩
    have hle_max : cycDist a₁ aj₀ ≤ cycDist a₁ a₀ := ha₀_max aj₀ haj0_in_J
    have hu1_adj : H.Adj (C.f u₁) (C.f a₀) ∨ H.Adj (C.f u₁) (C.f b₀) := by
      rcases hS_max_adj u₁ hu₁S (hdeg_u₁.trans hdegv) with h1 | ⟨h2, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
    have hna1 : nextIdx a₁ = u₁ := nextIdx_prevIdx hℓ u₁
    have hnot_in : ¬ (0 < cycDist (nextIdx a₀) u₁ ∧ cycDist (nextIdx a₀) u₁ ≤ cycDist (nextIdx a₀) (prevIdx b₀)) :=
      fun ⟨hp, hl⟩ => by
        have hstar := hoa7_obs_star C hmax hv hva₀ hvb₀ (Finset.mem_filter.mp ha₁_mem).2 hcross (hna1.symm ▸ hp) (hna1.symm ▸ hl)
        rw [hna1] at hstar
        rcases hu1_adj with h1 | h2
        · exact hstar.1 h1
        · exact hstar.2 h2
    have hpos_aj0 : 0 < cycDist (nextIdx a₀) (nextIdx aj₀) := by
      by_contra h0; exact haj₀_ne (nextIdx_injective hℓ ((cycDist_eq_zero_iff _ _).mp (by omega)).symm)
    have hda_aj0_le : cycDist (nextIdx a₀) (nextIdx aj₀) ≤ cycDist (nextIdx a₀) (prevIdx b₀) := by
      by_contra hgt
      have hmin := segStart_min Nv hne (prevIdx b₀) a₀ ha₀
      change cycDist aj₀ (prevIdx b₀) ≤ cycDist a₀ (prevIdx b₀) at hmin
      have hda_pb : cycDist a₀ (prevIdx b₀) = cycDist (nextIdx a₀) (prevIdx b₀) + 1 := by
        have h1 : cycDist a₀ (nextIdx a₀) = 1 := by
          have := cycDist_nextIdx_right hℓ a₀ a₀ (nextIdx_ne_self hℓ a₀); rwa [cycDist_self] at this
        have hne_pb_a0 : prevIdx b₀ ≠ a₀ := fun h => hpa_not_Nv b₀ hb₀ (h ▸ ha₀)
        have hpos_pb : 0 < cycDist a₀ (prevIdx b₀) := by
          by_contra h0; exact hne_pb_a0 ((cycDist_eq_zero_iff _ _).mp (by omega)).symm
        have := cycDist_add_of_le a₀ (nextIdx a₀) (prevIdx b₀) (by omega); omega
      have hda_aj : cycDist (nextIdx a₀) (nextIdx aj₀) = cycDist (nextIdx a₀) aj₀ + 1 :=
        cycDist_nextIdx_right hℓ (nextIdx a₀) aj₀ (fun h => haj₀_ne (nextIdx_injective hℓ h))
      have hadd := cycDist_add_of_le (nextIdx a₀) (prevIdx b₀) aj₀ (by omega)
      have hsym := cycDist_add_symm (prevIdx b₀) aj₀ (fun h => hpa_not_Nv b₀ hb₀ (h ▸ haj₀_mem))
      have hlt_aj := cycDist_lt (by omega : 0 < ℓ) (nextIdx a₀) aj₀
      have hd_a0 : cycDist (nextIdx a₀) a₀ = ℓ - 1 := by
        have h1 : cycDist a₀ (nextIdx a₀) = 1 := by
          have := cycDist_nextIdx_right hℓ a₀ a₀ (nextIdx_ne_self hℓ a₀); rwa [cycDist_self] at this
        have := cycDist_add_symm a₀ (nextIdx a₀) (nextIdx_ne_self hℓ a₀).symm; omega
      have hne_aj0_d : cycDist (nextIdx a₀) aj₀ ≠ ℓ - 1 := fun h =>
        haj₀_ne (cycDist_eq_of_eq_mod (h.trans hd_a0.symm))
      omega
    by_cases ha1_eq_a0 : a₁ = a₀
    · rw [ha1_eq_a0, cycDist_self] at hle_max
      exact haj₀_ne ((cycDist_eq_zero_iff _ _).mp (by omega)).symm
    · have hu1_ne_u0 : u₁ ≠ nextIdx a₀ := fun h => ha1_eq_a0 (nextIdx_injective hℓ (hna1.trans h))
      have hpos_u1 : 0 < cycDist (nextIdx a₀) u₁ := by
        by_contra h0; exact hu1_ne_u0 ((cycDist_eq_zero_iff _ _).mp (by omega)).symm
      have hgt_w0 : cycDist (nextIdx a₀) (prevIdx b₀) < cycDist (nextIdx a₀) u₁ := by omega
      have hd_u1_a1 : cycDist (nextIdx a₀) u₁ = cycDist (nextIdx a₀) a₁ + 1 := by
        have := cycDist_nextIdx_right hℓ (nextIdx a₀) a₁ (by rwa [hna1]); rwa [hna1] at this
      have hd_aj_step : cycDist (nextIdx a₀) (nextIdx aj₀) = cycDist (nextIdx a₀) aj₀ + 1 :=
        cycDist_nextIdx_right hℓ (nextIdx a₀) aj₀ (fun h => haj₀_ne (nextIdx_injective hℓ h))
      have hlt_aj_a1 : cycDist (nextIdx a₀) aj₀ < cycDist (nextIdx a₀) a₁ := by omega
      have hd_a0 : cycDist (nextIdx a₀) a₀ = ℓ - 1 := by
        have h1 : cycDist a₀ (nextIdx a₀) = 1 := by
          have := cycDist_nextIdx_right hℓ a₀ a₀ (nextIdx_ne_self hℓ a₀); rwa [cycDist_self] at this
        have := cycDist_add_symm a₀ (nextIdx a₀) (nextIdx_ne_self hℓ a₀).symm; omega
      have hlt_a1 := cycDist_lt (by omega : 0 < ℓ) (nextIdx a₀) a₁
      have ha1_lt_a0 : cycDist (nextIdx a₀) a₁ < cycDist (nextIdx a₀) a₀ := by
        have : cycDist (nextIdx a₀) a₁ ≠ ℓ - 1 := fun h => ha1_eq_a0 (cycDist_eq_of_eq_mod (h.trans hd_a0.symm))
        omega
      have hadd_a0 := cycDist_add_of_le (nextIdx a₀) a₁ a₀ (by omega)
      have hadd_aj := cycDist_add_of_le (nextIdx a₀) aj₀ a₁ (by omega)
      have hsym_aj := cycDist_add_symm aj₀ a₁ (fun h => by rw [h] at hlt_aj_a1; omega)
      omega
  have hL7 := hoa_lemma7_deg_bound H C hmax hdom hsigma3_n hv hdegv2 hne ha₀ hb₀ haj₀_ne hcross hmax_j0
  dsimp only at hL7
  let S_idx := Finset.univ.filter (fun i : Fin ℓ => H.Adj v (C.f (prevIdx i)) ∧ H.Adj v (C.f (nextIdx i)))
  let BadS := S_idx.filter (fun u : Fin ℓ =>
    ¬ H.Adj (C.f u) (C.f a₀) ∧ ¬ (H.Adj (C.f u) (C.f b₀) ∧ H.Adj (C.f u) (C.f aj₀)))
  change H.degree (C.f (nextIdx aj₀)) + 2 * H.degree v ≤ ℓ + BadS.card at hL7
  have hBad_deg : ∀ u ∈ BadS, H.degree (C.f u) + 1 ≤ μ := fun u huB => by
    have huS : u ∈ S_idx := (Finset.mem_filter.mp huB).1
    have hfail := (Finset.mem_filter.mp huB).2
    have hle : H.degree (C.f u) ≤ μ := hμ_max (C.swapAt v hv u (Finset.mem_filter.mp huS).2.1.symm (Finset.mem_filter.mp huS).2.2)
      (C.f u) (C.not_mem_swapAt_verts v hv u _ _)
    have hne_mu : H.degree (C.f u) ≠ μ := fun heq => by
      rcases hS_max_adj u huS heq with h1 | h2
      · exact hfail.1 h1
      · exact hfail.2 h2
    omega
  have huj0_not_S : nextIdx aj₀ ∉ S_idx := fun hS => by
    have hv_next : H.Adj v (C.f (nextIdx (nextIdx aj₀))) := (Finset.mem_filter.mp hS).2.2
    have h2m : nextIdx (nextIdx aj₀) ∈ Nv := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_next⟩
    have hne_w0 : nextIdx aj₀ ≠ prevIdx b₀ := fun h =>
      hL3 _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a₀, ha₀, rfl⟩))
        _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨aj₀, haj₀_mem, rfl⟩)) (h ▸ hcross)
    have hmin := segStart_min Nv hne (prevIdx b₀) (nextIdx (nextIdx aj₀)) h2m
    change cycDist aj₀ (prevIdx b₀) ≤ cycDist (nextIdx (nextIdx aj₀)) (prevIdx b₀) at hmin
    have h1 : cycDist aj₀ (nextIdx aj₀) = 1 := by
      have := cycDist_nextIdx_right hℓ aj₀ aj₀ (nextIdx_ne_self hℓ _); rwa [cycDist_self] at this
    have h2 : cycDist aj₀ (nextIdx (nextIdx aj₀)) = 2 := by
      have hne2 : nextIdx (nextIdx aj₀) ≠ aj₀ := fun h =>
        prevIdx_ne_nextIdx hℓ aj₀ (by rw [← prevIdx_nextIdx hℓ (nextIdx aj₀), h])
      have := cycDist_nextIdx_right hℓ aj₀ (nextIdx aj₀) hne2; omega
    have hne_0 : cycDist aj₀ (prevIdx b₀) ≠ 0 := fun h0 =>
      hpa_not_Nv b₀ hb₀ ((cycDist_eq_zero_iff _ _).mp h0 ▸ haj₀_mem)
    have hne_1 : cycDist aj₀ (prevIdx b₀) ≠ 1 := fun h1' =>
      hne_w0 (cycDist_eq_of_eq_mod (h1.trans h1'.symm))
    have hadd := cycDist_add_of_le aj₀ (nextIdx (nextIdx aj₀)) (prevIdx b₀) (by omega)
    omega
  have hS_in_Np : ∀ u ∈ S_idx, C.f u ∈ Nv.image (fun a => C.f (nextIdx a)) := fun u huS =>
    Finset.mem_image.mpr ⟨prevIdx u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp huS).2.1⟩,
      by rw [nextIdx_prevIdx hℓ]⟩
  have huj0_in_Np : C.f (nextIdx aj₀) ∈ Nv.image (fun a => C.f (nextIdx a)) :=
    Finset.mem_image.mpr ⟨aj₀, haj₀_mem, rfl⟩
  have hv_in_I : v ∈ (Finset.univ \ C.verts) ∪ Nv.image (fun a => C.f (nextIdx a)) :=
    Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)
  by_cases hx0 : BadS.card = 0
  · have hne1 : v ≠ C.f u₁ := fun h => hv (h ▸ C.mem_verts.mpr ⟨u₁, rfl⟩)
    have hne2 : v ≠ C.f (nextIdx aj₀) := fun h => hv (h ▸ C.mem_verts.mpr ⟨nextIdx aj₀, rfl⟩)
    have hne3 : C.f u₁ ≠ C.f (nextIdx aj₀) := fun h => huj0_not_S (C.inj h ▸ hu₁S)
    have hs3 := hsigma3 v (C.f u₁) (C.f (nextIdx aj₀)) hne1 hne2 hne3
      (hL3 _ hv_in_I _ (Finset.mem_union_right _ (hS_in_Np u₁ hu₁S)))
      (hL3 _ hv_in_I _ (Finset.mem_union_right _ huj0_in_Np))
      (hL3 _ (Finset.mem_union_right _ (hS_in_Np u₁ hu₁S)) _ (Finset.mem_union_right _ huj0_in_Np))
    omega
  · by_cases hx1 : BadS.card = 1
    · obtain ⟨y₁, hy₁B⟩ := Finset.card_pos.mp (by omega : 0 < BadS.card)
      have hy₁S : y₁ ∈ S_idx := (Finset.mem_filter.mp hy₁B).1
      have hdy₁ := hBad_deg y₁ hy₁B
      have hne1 : v ≠ C.f y₁ := fun h => hv (h ▸ C.mem_verts.mpr ⟨y₁, rfl⟩)
      have hne2 : v ≠ C.f (nextIdx aj₀) := fun h => hv (h ▸ C.mem_verts.mpr ⟨nextIdx aj₀, rfl⟩)
      have hne3 : C.f y₁ ≠ C.f (nextIdx aj₀) := fun h => huj0_not_S (C.inj h ▸ hy₁S)
      have hs3 := hsigma3 v (C.f y₁) (C.f (nextIdx aj₀)) hne1 hne2 hne3
        (hL3 _ hv_in_I _ (Finset.mem_union_right _ (hS_in_Np y₁ hy₁S)))
        (hL3 _ hv_in_I _ (Finset.mem_union_right _ huj0_in_Np))
        (hL3 _ (Finset.mem_union_right _ (hS_in_Np y₁ hy₁S)) _ (Finset.mem_union_right _ huj0_in_Np))
      omega
    · by_cases hx2 : BadS.card = 2
      · obtain ⟨y₁, hy₁B, y₂, hy₂B, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < BadS.card)
        have hy₁S : y₁ ∈ S_idx := (Finset.mem_filter.mp hy₁B).1
        have hy₂S : y₂ ∈ S_idx := (Finset.mem_filter.mp hy₂B).1
        have hdy₁ := hBad_deg y₁ hy₁B
        have hdy₂ := hBad_deg y₂ hy₂B
        have hne1 : C.f y₁ ≠ C.f y₂ := fun h => h12 (C.inj h)
        have hne2 : C.f y₁ ≠ C.f (nextIdx aj₀) := fun h => huj0_not_S (C.inj h ▸ hy₁S)
        have hne3 : C.f y₂ ≠ C.f (nextIdx aj₀) := fun h => huj0_not_S (C.inj h ▸ hy₂S)
        have hs3 := hsigma3 (C.f y₁) (C.f y₂) (C.f (nextIdx aj₀)) hne1 hne2 hne3
          (hL3 _ (Finset.mem_union_right _ (hS_in_Np y₁ hy₁S)) _ (Finset.mem_union_right _ (hS_in_Np y₂ hy₂S)))
          (hL3 _ (Finset.mem_union_right _ (hS_in_Np y₁ hy₁S)) _ (Finset.mem_union_right _ huj0_in_Np))
          (hL3 _ (Finset.mem_union_right _ (hS_in_Np y₂ hy₂S)) _ (Finset.mem_union_right _ huj0_in_Np))
        omega
      · obtain ⟨y₁, hy₁B, y₂, hy₂B, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < BadS.card)
        have hcard_er : 0 < ((BadS.erase y₁).erase y₂).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, hy₂B⟩),
              Finset.card_erase_of_mem hy₁B]; omega
        obtain ⟨y₃, hy₃E⟩ := Finset.card_pos.mp hcard_er
        have hy₃_ne2 : y₃ ≠ y₂ := (Finset.mem_erase.mp hy₃E).1
        have hy₃_ne1 : y₃ ≠ y₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hy₃E).2).1
        have hy₃B : y₃ ∈ BadS := (Finset.mem_erase.mp (Finset.mem_erase.mp hy₃E).2).2
        have hdy₁ := hBad_deg y₁ hy₁B
        have hdy₂ := hBad_deg y₂ hy₂B
        have hdy₃ := hBad_deg y₃ hy₃B
        have hs3 := hsigma3 (C.f y₁) (C.f y₂) (C.f y₃)
          (fun h => h12 (C.inj h)) (fun h => hy₃_ne1.symm (C.inj h)) (fun h => hy₃_ne2.symm (C.inj h))
          (hL3 _ (Finset.mem_union_right _ (hS_in_Np y₁ (Finset.mem_filter.mp hy₁B).1)) _ (Finset.mem_union_right _ (hS_in_Np y₂ (Finset.mem_filter.mp hy₂B).1)))
          (hL3 _ (Finset.mem_union_right _ (hS_in_Np y₁ (Finset.mem_filter.mp hy₁B).1)) _ (Finset.mem_union_right _ (hS_in_Np y₃ (Finset.mem_filter.mp hy₃B).1)))
          (hL3 _ (Finset.mem_union_right _ (hS_in_Np y₂ (Finset.mem_filter.mp hy₂B).1)) _ (Finset.mem_union_right _ (hS_in_Np y₃ (Finset.mem_filter.mp hy₃B).1)))
        omega

/-- **Hoa Lemma 9 Claim 3 + Claim 4 (Combined, Full 0-Sorry)**:
Under the Lemma 9 contradiction hypothesis:
1. `|T_C| = 2`, `3 * μ = σ₃`, `ℓ = n - 1`, `|S_idx| ≥ 3`.
2. **Unique 4-segment**: `∃ t ∈ Nv, T_C = {nextIdx (nextIdx t), nextIdx (nextIdx (nextIdx t))}`
   with `nextIdx (nextIdx (nextIdx (nextIdx (nextIdx t)))) ∈ Nv`.
3. **Claim 4**: `∀ a ∈ Nv, μ ≤ deg (C.f (nextIdx a))` and `∀ b ∈ Nv, μ ≤ deg (C.f (prevIdx b))`,
   with equality `deg (C.f u) = μ` for every `u ∈ S_idx`! -/
theorem hoa9_claim3_and_claim4 (H : SimpleGraph W) [DecidableRel H.Adj]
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
    {v : W} (hv : v ∉ C.verts) (hdegv : H.degree v = μ) (hdegv2 : 2 ≤ H.degree v) :
    let Nv := Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a))
    let S_idx := Finset.univ.filter (fun i : Fin ℓ => H.Adj v (C.f (prevIdx i)) ∧ H.Adj v (C.f (nextIdx i)))
    let T_C := Finset.univ \ (Nv ∪ Nv.image nextIdx ∪ Nv.image prevIdx)
    T_C.card = 2 ∧ 3 * μ = σ₃ ∧ ℓ = Fintype.card W - 1 ∧ 3 ≤ S_idx.card ∧
    (∃ t ∈ Nv,
      T_C = {nextIdx (nextIdx t), nextIdx (nextIdx (nextIdx t))} ∧
      nextIdx (nextIdx (nextIdx (nextIdx (nextIdx t)))) ∈ Nv) ∧
    (∀ a ∈ Nv, μ ≤ H.degree (C.f (nextIdx a))) ∧
    (∀ b ∈ Nv, μ ≤ H.degree (C.f (prevIdx b))) ∧
    (∀ u ∈ S_idx, H.degree (C.f u) = μ) := by
  intro Nv S_idx T_C
  have hℓ := C.hm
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
  have hcl1 : 3 * μ + T_C.card ≤ σ₃ + 2 ∧ T_C.card ≤ 2 ∧
      ((3 * μ ≠ σ₃ ∨ ℓ ≠ Fintype.card W - 1) → T_C.card ≤ 1) :=
    hoa9_claim1 H C hmax hdom hℓ_lt hμ_ge hv hdegv (hcontra C v hv hdegv)
  have hcl2 := hoa9_claim2_empty_J H htough C hmax hdom_all hℓ_lt hσ3_ge hsigma3 hμ_max hμ_ge hcontra hv hdegv hdegv2 hne
  have hex_ge4 : ∃ p ∈ T_C, ¬ (H.Adj v (C.f (prevIdx (prevIdx p))) ∧ H.Adj v (C.f (nextIdx (nextIdx p)))) := by
    by_contra hall
    push Not at hall
    have hle3 : ∀ p : Fin ℓ,
        p ∉ Nv ∪ Nv.image nextIdx ∪ Nv.image prevIdx →
        H.Adj v (C.f (prevIdx (prevIdx p))) ∧ H.Adj v (C.f (nextIdx (nextIdx p))) := fun p hp =>
      hall p (Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hp⟩)
    obtain ⟨hne', a, ha, b, hb, hseg, hadj⟩ := hoa_lemma6_exists_cross_edge H htough C hmax hdom hsigma3_n hv hdegv2 hle3
    exact hcl2 a ha b hb hseg hadj
  have hT_not : ∀ k ∈ T_C, k ∉ Nv ∧ k ∉ Nv.image nextIdx ∧ k ∉ Nv.image prevIdx := fun k hk => by
    have h := (Finset.mem_sdiff.mp hk).2
    exact ⟨fun h1 => h (Finset.mem_union_left _ (Finset.mem_union_left _ h1)),
           fun h2 => h (Finset.mem_union_left _ (Finset.mem_union_right _ h2)),
           fun h3 => h (Finset.mem_union_right _ h3)⟩
  have hconsec_T : ∃ q ∈ T_C, nextIdx q ∈ T_C := by
    obtain ⟨p, hpT, hnot⟩ := hex_ge4
    have ⟨hpN, hpNp, hpNm⟩ := hT_not p hpT
    by_cases hprev2 : H.Adj v (C.f (prevIdx (prevIdx p)))
    · have hnext2 : ¬ H.Adj v (C.f (nextIdx (nextIdx p))) := fun h => hnot ⟨hprev2, h⟩
      refine ⟨p, hpT, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩⟩
      rcases Finset.mem_union.mp hmem with h1 | h2
      · rcases Finset.mem_union.mp h1 with hN | hP
        · exact hpNm (Finset.mem_image.mpr ⟨nextIdx p, hN, prevIdx_nextIdx hℓ p⟩)
        · obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp hP
          exact hpN (nextIdx_injective hℓ hae ▸ ha)
      · obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp h2
        have : a = nextIdx (nextIdx p) := by rw [← nextIdx_prevIdx hℓ a, hae]
        exact hnext2 (this ▸ (Finset.mem_filter.mp ha).2)
    · refine ⟨prevIdx p, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩, by rwa [nextIdx_prevIdx hℓ]⟩
      rcases Finset.mem_union.mp hmem with h1 | h2
      · rcases Finset.mem_union.mp h1 with hN | hP
        · exact hpNp (Finset.mem_image.mpr ⟨prevIdx p, hN, nextIdx_prevIdx hℓ p⟩)
        · obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp hP
          have : a = prevIdx (prevIdx p) := by rw [← prevIdx_nextIdx hℓ a, hae]
          exact hprev2 (this ▸ (Finset.mem_filter.mp ha).2)
      · obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp h2
        exact hpN (prevIdx_injective hℓ hae ▸ ha)
  obtain ⟨q, hqT, hnqT⟩ := hconsec_T
  have h2_le_T : 2 ≤ T_C.card := by
    have hsub : ({q, nextIdx q} : Finset (Fin ℓ)) ⊆ T_C := by
      intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact hqT
      · exact hnqT
    have hc2 : ({q, nextIdx q} : Finset (Fin ℓ)).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact (nextIdx_ne_self hℓ q).symm),
          Finset.card_singleton]
    exact hc2 ▸ Finset.card_le_card hsub
  have hT_eq_2 : T_C.card = 2 := by omega
  have h3mu : 3 * μ = σ₃ := by by_contra h; have := hcl1.2.2 (Or.inl h); omega
  have hℓ_eq : ℓ = Fintype.card W - 1 := by by_contra h; have := hcl1.2.2 (Or.inr h); omega
  have hid : ℓ + S_idx.card = 3 * Nv.card + T_C.card := by convert hoa_len_identity C hmax hv
  have hS_ge3 : 3 ≤ S_idx.card := by omega
  have hT_eq_pair : T_C = {q, nextIdx q} := by
    apply (Finset.eq_of_subset_of_card_le _ _).symm
    · intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact hqT
      · exact hnqT
    · rw [hT_eq_2, Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact (nextIdx_ne_self hℓ q).symm),
          Finset.card_singleton]
  have h4seg : ∃ t ∈ Nv,
      T_C = {nextIdx (nextIdx t), nextIdx (nextIdx (nextIdx t))} ∧
      nextIdx (nextIdx (nextIdx (nextIdx (nextIdx t)))) ∈ Nv := by
    let t := prevIdx (prevIdx q)
    have hnt : nextIdx (nextIdx t) = q := by dsimp only [t]; rw [nextIdx_prevIdx hℓ, nextIdx_prevIdx hℓ]
    have ht_mem : t ∈ Nv := by
      by_contra ht_not
      have hpqT : prevIdx q ∈ T_C := by
        have ⟨hqN, hqNp, _⟩ := hT_not q hqT
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
        rcases Finset.mem_union.mp hmem with h1 | h2
        · rcases Finset.mem_union.mp h1 with hN | hP
          · exact hqNp (Finset.mem_image.mpr ⟨prevIdx q, hN, nextIdx_prevIdx hℓ q⟩)
          · obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp hP
            have : a = t := by rw [← prevIdx_nextIdx hℓ a, hae]
            exact ht_not (this ▸ ha)
        · obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp h2
          exact hqN (prevIdx_injective hℓ hae ▸ ha)
      rw [hT_eq_pair] at hpqT
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpqT
      rcases hpqT with h1 | h2
      · exact prevIdx_ne_self hℓ q h1
      · exact prevIdx_ne_nextIdx hℓ q h2
    have hv5_mem : nextIdx (nextIdx (nextIdx q)) ∈ Nv := by
      by_contra h5_not
      have hnnqT : nextIdx (nextIdx q) ∈ T_C := by
        have ⟨hnqN, _, hnqNm⟩ := hT_not (nextIdx q) hnqT
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
        rcases Finset.mem_union.mp hmem with h1 | h2
        · rcases Finset.mem_union.mp h1 with hN | hP
          · exact hnqNm (Finset.mem_image.mpr ⟨nextIdx (nextIdx q), hN, prevIdx_nextIdx hℓ _⟩)
          · obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp hP
            exact hnqN (nextIdx_injective hℓ hae ▸ ha)
        · obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp h2
          have : a = nextIdx (nextIdx (nextIdx q)) := by rw [← nextIdx_prevIdx hℓ a, hae]
          exact h5_not (this ▸ ha)
      rw [hT_eq_pair] at hnnqT
      simp only [Finset.mem_insert, Finset.mem_singleton] at hnnqT
      rcases hnnqT with h1 | h2
      · exact prevIdx_ne_nextIdx hℓ q (by rw [← prevIdx_nextIdx hℓ (nextIdx q), h1])
      · exact nextIdx_ne_self hℓ (nextIdx q) h2
    refine ⟨t, ht_mem, ?_, ?_⟩
    · rw [hnt]; exact hT_eq_pair
    · rwa [hnt]
  obtain ⟨u₁, hu₁S, hdeg_u₁⟩ := hoa_lemma5_max_deg_1seg H htough C hmax hdom hσ3_ge hsigma3 hv
    (fun C' w hw => hdegv ▸ hμ_max C' w hw) hdegv2 (by omega) (by omega)
  have hL3 := bmsv_lemma8_indep H C hmax hdom hsigma3_n hv hdegv2
  have hL4_prev := hoa_lemma4_indep_prev H C hmax hdom hsigma3_n hv hdegv2
  have hv_I1 : v ∈ (Finset.univ \ C.verts) ∪ Nv.image (fun a => C.f (nextIdx a)) :=
    Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)
  have hu1_I1 : C.f u₁ ∈ (Finset.univ \ C.verts) ∪ Nv.image (fun a => C.f (nextIdx a)) :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨prevIdx u₁,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu₁S).2.1⟩, by rw [nextIdx_prevIdx hℓ]⟩)
  have hdeg_next : ∀ a ∈ Nv, μ ≤ H.degree (C.f (nextIdx a)) := fun a ha => by
    by_cases h1 : nextIdx a = u₁
    · rw [h1]; omega
    · have ha_I1 : C.f (nextIdx a) ∈ (Finset.univ \ C.verts) ∪ Nv.image (fun a => C.f (nextIdx a)) :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
      have hs3 := hsigma3 v (C.f u₁) (C.f (nextIdx a))
        (fun h => hv (h ▸ C.mem_verts.mpr ⟨u₁, rfl⟩))
        (fun h => hv (h ▸ C.mem_verts.mpr ⟨nextIdx a, rfl⟩))
        (fun h => h1 (C.inj h).symm)
        (hL3 _ hv_I1 _ hu1_I1) (hL3 _ hv_I1 _ ha_I1) (hL3 _ hu1_I1 _ ha_I1)
      omega
  have hdeg_prev : ∀ b ∈ Nv, μ ≤ H.degree (C.f (prevIdx b)) := fun b hb => by
    by_cases h1 : prevIdx b = u₁
    · rw [h1]; omega
    · have hv_I2 : v ∈ (Finset.univ \ C.verts) ∪ Nv.image (fun a => C.f (prevIdx a)) ∪
          (Finset.univ.filter (fun b => ∃ i ∈ S_idx, H.Adj (C.f i) (C.f b))).image (fun b => C.f (prevIdx b)) :=
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩))
      have hu1_I2 : C.f u₁ ∈ (Finset.univ \ C.verts) ∪ Nv.image (fun a => C.f (prevIdx a)) ∪
          (Finset.univ.filter (fun b => ∃ i ∈ S_idx, H.Adj (C.f i) (C.f b))).image (fun b => C.f (prevIdx b)) :=
        Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨nextIdx u₁,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu₁S).2.2⟩, by rw [prevIdx_nextIdx hℓ]⟩))
      have hb_I2 : C.f (prevIdx b) ∈ (Finset.univ \ C.verts) ∪ Nv.image (fun a => C.f (prevIdx a)) ∪
          (Finset.univ.filter (fun b => ∃ i ∈ S_idx, H.Adj (C.f i) (C.f b))).image (fun b => C.f (prevIdx b)) :=
        Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩))
      have hs3 := hsigma3 v (C.f u₁) (C.f (prevIdx b))
        (fun h => hv (h ▸ C.mem_verts.mpr ⟨u₁, rfl⟩))
        (fun h => hv (h ▸ C.mem_verts.mpr ⟨prevIdx b, rfl⟩))
        (fun h => h1 (C.inj h).symm)
        (hL4_prev _ hv_I2 _ hu1_I2) (hL4_prev _ hv_I2 _ hb_I2) (hL4_prev _ hu1_I2 _ hb_I2)
      omega
  have hdeg_S : ∀ u ∈ S_idx, H.degree (C.f u) = μ := fun u huS => by
    have hle : H.degree (C.f u) ≤ μ := hμ_max (C.swapAt v hv u (Finset.mem_filter.mp huS).2.1.symm (Finset.mem_filter.mp huS).2.2)
      (C.f u) (C.not_mem_swapAt_verts v hv u _ _)
    have hge : μ ≤ H.degree (C.f u) := by
      have := hdeg_next (prevIdx u) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp huS).2.1⟩)
      rwa [nextIdx_prevIdx hℓ] at this
    omega
  exact ⟨hT_eq_2, h3mu, hℓ_eq, hS_ge3, h4seg, hdeg_next, hdeg_prev, hdeg_S⟩

end WOWII190
