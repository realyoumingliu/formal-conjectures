import WOWII190.HoaLemma9Case2

namespace WOWII190

open SimpleGraph Finset Classical

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- **Hoa (1998) Lemma 9 (`hoa_lemma9_s_ge`, COMPLETE 0-SORRY)**:
Let `H` be a 1-tough non-Hamiltonian graph (`ℓ < |W|`, max cycle length `ℓ`), with `σ₃ ≥ |W|`,
every longest cycle dominating, and `∃ C₀ v₀, v₀ ∉ C₀.verts ∧ σ₃ ≤ 3 * deg v₀` (BMSV Thm 9).
Then there exist a longest cycle `C : CycleVec H ℓ` and a vertex `v ∉ C.verts` achieving
maximum outside degree `d(v) = μ(H) ≥ σ₃/3` such that
  `|S_idx(C, v)| + |W| ≥ σ₃ + 4`  (i.e. `s ≥ σ₃ − n + 4`)! -/
theorem hoa_lemma9_s_ge (H : SimpleGraph W) [DecidableRel H.Adj]
    (htough : IsOneTough H)
    {ℓ σ₃ : ℕ} (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    (hdom_all : ∀ C₀ : CycleVec H ℓ, ∀ x ∉ C₀.verts, ∀ y ∉ C₀.verts, ¬ H.Adj x y)
    (hℓ_lt : ℓ < Fintype.card W)
    (hσ3_ge : Fintype.card W ≤ σ₃)
    (hsigma3 : ∀ x y z : W, x ≠ y → x ≠ z → y ≠ z →
      ¬ H.Adj x y → ¬ H.Adj x z → ¬ H.Adj y z →
      σ₃ ≤ H.degree x + H.degree y + H.degree z)
    (hseed : ∃ (C₀ : CycleVec H ℓ) (v₀ : W), v₀ ∉ C₀.verts ∧ σ₃ ≤ 3 * H.degree v₀) :
    ∃ (C : CycleVec H ℓ) (v : W),
      v ∉ C.verts ∧
      (∀ (C' : CycleVec H ℓ) (w : W), w ∉ C'.verts → H.degree w ≤ H.degree v) ∧
      σ₃ ≤ 3 * H.degree v ∧
      σ₃ + 4 ≤ (Finset.univ.filter (fun i : Fin ℓ =>
        H.Adj v (C.f (prevIdx i)) ∧ H.Adj v (C.f (nextIdx i)))).card + Fintype.card W := by
  let V_out : Finset W := Finset.univ.filter (fun w => ∃ C' : CycleVec H ℓ, w ∉ C'.verts)
  obtain ⟨C₀, v₀, hv₀, hv₀_ge⟩ := hseed
  have hv₀_mem : v₀ ∈ V_out := Finset.mem_filter.mpr ⟨Finset.mem_univ _, C₀, hv₀⟩
  have hVne : V_out.Nonempty := ⟨v₀, hv₀_mem⟩
  obtain ⟨v, hv_mem, hv_max⟩ := Finset.exists_max_image V_out (fun w => H.degree w) hVne
  obtain ⟨C, hv⟩ := (Finset.mem_filter.mp hv_mem).2
  let μ := H.degree v
  have hμ_max : ∀ (C' : CycleVec H ℓ) (w : W), w ∉ C'.verts → H.degree w ≤ μ := fun C' w hw =>
    hv_max w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, C', hw⟩)
  have hμ_ge : σ₃ ≤ 3 * μ := by
    have := hv_max v₀ hv₀_mem; omega
  have hℓ := C.hm
  have hdegv2 : 2 ≤ H.degree v := by omega
  by_contra hno
  push Not at hno
  have hcontra : ∀ (C' : CycleVec H ℓ) (w : W), w ∉ C'.verts → H.degree w = μ →
      (Finset.univ.filter (fun i : Fin ℓ => H.Adj w (C'.f (prevIdx i)) ∧ H.Adj w (C'.f (nextIdx i)))).card +
        Fintype.card W ≤ σ₃ + 3 := by
    intro C' w hw hdegw
    have hlt := hno C' w hw (fun C'' x hx => by rw [hdegw]; exact hμ_max C'' x hx) (by omega)
    omega
  let Nv := Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a))
  let T_C := Finset.univ \ (Nv ∪ Nv.image nextIdx ∪ Nv.image prevIdx)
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
  have hcl2 := hoa9_claim2_empty_J H htough C hmax hdom_all hℓ_lt hσ3_ge hsigma3 hμ_max hμ_ge hcontra hv rfl hdegv2 hne
  have hcl34 := hoa9_claim3_and_claim4 H htough C hmax hdom_all hℓ_lt hσ3_ge hsigma3 hμ_max hμ_ge hcontra hv rfl hdegv2
  have hℓ_eq : ℓ = Fintype.card W - 1 := hcl34.2.2.1
  obtain ⟨t, ht_mem, hTC_eq_raw, hv5_mem⟩ := hcl34.2.2.2.2.1
  let u_t := nextIdx t; let p := nextIdx u_t; let q := nextIdx p; let w_t := nextIdx q; let vt1 := nextIdx w_t
  have hTC_eq : T_C = {p, q} := hTC_eq_raw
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
  have hall_on_C : ∀ w : W, w ≠ v → w ∈ C.verts := fun w hwv => by
    by_contra hwC
    have hsub : insert v (insert w C.verts) ⊆ Finset.univ := Finset.subset_univ _
    have h1 : v ∉ insert w C.verts := by simp only [Finset.mem_insert, not_or]; exact ⟨hwv.symm, hv⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem hwC, C.card_verts, Finset.card_univ] at hc
    omega
  let S_cut : Finset W := Nv.image C.f
  have hScut_card : S_cut.card = Nv.card := Finset.card_image_of_injective _ C.inj
  let e_Nv : Nv ≃ Fin Nv.card := Finset.equivFin Nv
  have hidx_fn : ∀ w : {w // w ∉ S_cut}, ∃ m : ℕ, m < S_cut.card + 1 ∧
      ((w.1 = v ∧ m = 0) ∨
       (∃ k : Fin ℓ, w.1 = C.f k ∧ k ∉ Nv ∧ m = 1 + (e_Nv ⟨segStart Nv hne k, segStart_mem Nv hne k⟩).1)) := by
    intro ⟨w, hwS⟩
    by_cases hwv : w = v
    · exact ⟨0, by omega, Or.inl ⟨hwv, rfl⟩⟩
    · obtain ⟨k, rfl⟩ := C.mem_verts.mp (hall_on_C w hwv)
      have hkN : k ∉ Nv := fun hN => hwS (Finset.mem_image.mpr ⟨k, hN, rfl⟩)
      let a : Nv := ⟨segStart Nv hne k, segStart_mem Nv hne k⟩
      exact ⟨1 + (e_Nv a).1, by have := (e_Nv a).2; omega, Or.inr ⟨k, rfl, hkN, rfl⟩⟩
  let f : {w // w ∉ S_cut} → Fin (S_cut.card + 1) := fun w => ⟨(hidx_fn w).choose, (hidx_fn w).choose_spec.1⟩
  have hf_spec : ∀ w : {w // w ∉ S_cut},
      ((w.1 = v ∧ (f w).1 = 0) ∨
       (∃ k : Fin ℓ, w.1 = C.f k ∧ k ∉ Nv ∧ (f w).1 = 1 + (e_Nv ⟨segStart Nv hne k, segStart_mem Nv hne k⟩).1)) :=
    fun w => (hidx_fn w).choose_spec.2
  have hsurj : Function.Surjective f := by
    intro ⟨m, hm⟩
    by_cases hm0 : m = 0
    · have hvS : v ∉ S_cut := fun h => by obtain ⟨a, _, hae⟩ := Finset.mem_image.mp h; exact hv (hae ▸ C.mem_verts.mpr ⟨a, rfl⟩)
      refine ⟨⟨v, hvS⟩, Fin.ext ?_⟩; dsimp only
      rcases hf_spec ⟨v, hvS⟩ with ⟨_, h0⟩ | ⟨k, hk, _⟩
      · omega
      · exact False.elim (hv (by dsimp only at hk; rw [hk]; exact C.mem_verts.mpr ⟨k, rfl⟩))
    · let a := e_Nv.symm ⟨m - 1, by omega⟩
      have hna_not_Nv : nextIdx a.1 ∉ Nv := fun h =>
        max_cycle_no_consec_nbr C hmax hv a.1 (Finset.mem_filter.mp a.2).2 (Finset.mem_filter.mp h).2
      have hnaS : C.f (nextIdx a.1) ∉ S_cut := fun h => by
        obtain ⟨c, hc, hce⟩ := Finset.mem_image.mp h; exact hna_not_Nv (C.inj hce ▸ hc)
      have hseg_na : segStart Nv hne (nextIdx a.1) = a.1 :=
        segStart_nextIdx_of_mem hℓ Nv hne a.2 hna_not_Nv
      refine ⟨⟨C.f (nextIdx a.1), hnaS⟩, Fin.ext ?_⟩; dsimp only
      rcases hf_spec ⟨C.f (nextIdx a.1), hnaS⟩ with ⟨h0, _⟩ | ⟨k, hk, _, hm_eq⟩
      · exact False.elim (hv (by dsimp only at h0; rw [← h0]; exact C.mem_verts.mpr ⟨nextIdx a.1, rfl⟩))
      · have hkeq : k = nextIdx a.1 := (C.inj hk).symm
        have hsubeq : (⟨segStart Nv hne k, segStart_mem Nv hne k⟩ : Nv) = a := Subtype.ext (hkeq ▸ hseg_na)
        rw [hm_eq, hsubeq, Equiv.apply_symm_apply]; dsimp; omega
  obtain ⟨x, y, hxy_adj, hxy_ne⟩ := htough S_cut ⟨C.f t, Finset.mem_image.mpr ⟨t, ht_mem, rfl⟩⟩ f hsurj
  have hno_v : ∀ z : {w // w ∉ S_cut}, ∀ z' : {w // w ∉ S_cut}, z.1 = v → ¬ H.Adj z.1 z'.1 := fun z z' hzv hadj => by
    rw [hzv] at hadj
    obtain ⟨k, hk⟩ := C.mem_verts.mp (hall_on_C z'.1 (fun h => H.loopless.irrefl v (h ▸ hadj)))
    exact z'.2 (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk ▸ hadj⟩, hk⟩)
  have hcross : ∃ k₁ k₂ : Fin ℓ, k₁ ∉ Nv ∧ k₂ ∉ Nv ∧ segStart Nv hne k₁ ≠ segStart Nv hne k₂ ∧ H.Adj (C.f k₁) (C.f k₂) := by
    rcases hf_spec x with ⟨hxv, _⟩ | ⟨kx, hxk, hkxN, hx1⟩
    · exact False.elim (hno_v x y hxv hxy_adj)
    · rcases hf_spec y with ⟨hyv, _⟩ | ⟨ky, hyk, hkyN, hy1⟩
      · exact False.elim (hno_v y x hyv hxy_adj.symm)
      · refine ⟨kx, ky, hkxN, hkyN, ?_, hxk ▸ hyk ▸ hxy_adj⟩
        intro hseg
        have hsubeq : (⟨segStart Nv hne kx, segStart_mem Nv hne kx⟩ : Nv) =
                      ⟨segStart Nv hne ky, segStart_mem Nv hne ky⟩ := Subtype.ext hseg
        exact hxy_ne (Fin.ext (by rw [hx1, hy1, hsubeq]))
  obtain ⟨k₁, k₂, hk₁N, hk₂N, hseg_ne, hadj12⟩ := hcross
  have hseg_p : segStart Nv hne p = t :=
    (segStart_nextIdx_of_not_mem hℓ Nv hne (fun h => hnp (Finset.mem_filter.mp h).2)).trans
      (segStart_nextIdx_of_mem hℓ Nv hne ht_mem (fun h => max_cycle_no_consec_nbr C hmax hv t hvt (Finset.mem_filter.mp h).2))
  have hseg_q : segStart Nv hne q = t :=
    (segStart_nextIdx_of_not_mem hℓ Nv hne (fun h => hnq (Finset.mem_filter.mp h).2)).trans hseg_p
  let revI : Fin ℓ → Fin ℓ := fun k => ⟨ℓ - 1 - k.1, by omega⟩
  have hrev_invol : ∀ k : Fin ℓ, revI (revI k) = k := fun k => by
    apply Fin.ext; dsimp [revI]; omega
  have hrev_inj : Function.Injective revI := fun a b hab => by
    have := congrArg revI hab; rwa [hrev_invol, hrev_invol] at this
  have hrev_next : ∀ k : Fin ℓ, nextIdx (revI k) = revI (prevIdx k) := fun k => by
    apply Fin.ext; dsimp only [revI, nextIdx, prevIdx]
    have hk := k.2
    by_cases hk0 : k.1 = 0
    · rw [hk0, Nat.sub_zero, Nat.zero_add, Nat.mod_eq_of_lt (by omega : ℓ - 1 < ℓ),
          show ℓ - 1 + 1 = ℓ by omega, Nat.mod_self, Nat.sub_self]
    · have h1 : k.1 + (ℓ - 1) = (k.1 - 1) + ℓ := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k.1 - 1 < ℓ),
          Nat.mod_eq_of_lt (by omega : ℓ - 1 - k.1 + 1 < ℓ)]; omega
  have hrev_prev : ∀ k : Fin ℓ, prevIdx (revI k) = revI (nextIdx k) := fun k => by
    have := hrev_next (nextIdx k)
    rw [prevIdx_nextIdx hℓ] at this
    have h2 := congrArg prevIdx this
    rw [prevIdx_nextIdx hℓ] at h2; exact h2.symm
  have hkill_pq : ∀ x_pq k : Fin ℓ, x_pq ∈ T_C → k ∉ Nv → segStart Nv hne k ≠ t → ¬ H.Adj (C.f x_pq) (C.f k) := by
    intro x_pq k hxpq hkN hkst hadj
    have hk_in_NpNm : k ∈ Nv.image nextIdx ∨ k ∈ Nv.image prevIdx := by
      by_contra hnot; push Not at hnot
      have hkT : k ∈ T_C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, fun hm => by
        rcases Finset.mem_union.mp hm with h1 | h2
        · rcases Finset.mem_union.mp h1 with hN | hP
          · exact hkN hN
          · exact hnot.1 hP
        · exact hnot.2 h2⟩
      rw [hTC_eq] at hkT; simp only [Finset.mem_insert, Finset.mem_singleton] at hkT
      rcases hkT with rfl | rfl
      · exact hkst hseg_p
      · exact hkst hseg_q
    have hrev_setup :
        v ∉ C.reverse.verts ∧
        revI vt1 ∈ Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.reverse.f a)) ∧
        Finset.univ \ (Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.reverse.f a)) ∪
          (Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.reverse.f a))).image nextIdx ∪
          (Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.reverse.f a))).image prevIdx) =
          {nextIdx (nextIdx (revI vt1)), nextIdx (nextIdx (nextIdx (revI vt1)))} ∧
        nextIdx (nextIdx (nextIdx (nextIdx (nextIdx (revI vt1))))) ∈
          Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.reverse.f a)) := by
      have hCrf : ∀ z : Fin ℓ, C.reverse.f z = C.f (revI z) := fun _ => rfl
      refine ⟨by rwa [C.reverse_verts],
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hCrf, hrev_invol]; exact hv5⟩,
        ?_,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hCrf]; dsimp only [vt1, w_t, q, p, u_t]; simp only [hrev_next, prevIdx_nextIdx hℓ, hrev_invol]; exact hvt⟩⟩
      ext z
      have hz_iff : z ∈ Finset.univ \ (Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.reverse.f a)) ∪
          (Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.reverse.f a))).image nextIdx ∪
          (Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.reverse.f a))).image prevIdx) ↔ revI z ∈ T_C := by
        simp only [T_C, Nv, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_filter, Finset.mem_image, hCrf, not_or]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          refine ⟨⟨h1, ?_⟩, ?_⟩
          · rintro ⟨a, ha, hae⟩; exact h3 ⟨revI a, by rwa [hrev_invol], by rw [hrev_prev, hae, hrev_invol]⟩
          · rintro ⟨a, ha, hae⟩; exact h2 ⟨revI a, by rwa [hrev_invol], by rw [hrev_next, hae, hrev_invol]⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩
          refine ⟨⟨h1, ?_⟩, ?_⟩
          · rintro ⟨a, ha, hae⟩; exact h3 ⟨revI a, ha, by rw [hrev_prev, hae]⟩
          · rintro ⟨a, ha, hae⟩; exact h2 ⟨revI a, ha, by rw [hrev_next, hae]⟩
      rw [hz_iff, hTC_eq]
      dsimp only [vt1, w_t, q, p, u_t]
      simp only [hrev_next, prevIdx_nextIdx hℓ, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h1 | h2)
        · exact Or.inr (by rw [← hrev_invol z, h1])
        · exact Or.inl (by rw [← hrev_invol z, h2])
      · rintro (h1 | h2)
        · exact Or.inr (by rw [h1, hrev_invol])
        · exact Or.inl (by rw [h2, hrev_invol])
    rw [hTC_eq] at hxpq; simp only [Finset.mem_insert, Finset.mem_singleton] at hxpq
    rcases hxpq with rfl | rfl <;> rcases hk_in_NpNm with hkp | hkm
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hkp
      have ha_ne_t : a ≠ t := fun h => hkst (by rw [segStart_nextIdx_of_mem hℓ Nv hne ha hkN, h])
      exact hoa9_case1_false H htough C hmax hdom_all hℓ_lt hσ3_ge hsigma3
        hμ_max hμ_ge hcontra hv rfl hdegv2 ht_mem hTC_eq_raw hv5_mem ha ha_ne_t hadj.symm
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hkm
      have hb_ne_vt1 : b ≠ vt1 := fun h => hkst (by
        have hseg_wt : segStart Nv hne w_t = t :=
          (segStart_nextIdx_of_not_mem hℓ Nv hne (fun hw => max_cycle_no_consec_nbr C hmax hv w_t (Finset.mem_filter.mp hw).2 hv5)).trans hseg_q
        rw [h, prevIdx_nextIdx hℓ]; exact hseg_wt)
      have hCrf : ∀ z : Fin ℓ, C.reverse.f z = C.f (revI z) := fun _ => rfl
      have hrb_mem : revI b ∈ Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.reverse.f a)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hCrf, hrev_invol]; exact (Finset.mem_filter.mp hb).2⟩
      have hrb_ne : revI b ≠ revI vt1 := fun h => hb_ne_vt1 (hrev_inj h)
      have hradj : H.Adj (C.reverse.f (nextIdx (revI b))) (C.reverse.f (nextIdx (nextIdx (nextIdx (revI vt1))))) := by
        rw [hCrf, hCrf]; dsimp only [vt1, w_t, q, p, u_t]
        simp only [hrev_next, prevIdx_nextIdx hℓ, hrev_invol]
        exact hadj.symm
      exact hoa9_case2_false H htough C.reverse hmax hdom_all hℓ_lt hσ3_ge hsigma3
        hμ_max hμ_ge hcontra hrev_setup.1 rfl hdegv2 hrev_setup.2.1 hrev_setup.2.2.1 hrev_setup.2.2.2 hrb_mem hrb_ne hradj
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hkp
      have ha_ne_t : a ≠ t := fun h => hkst (by rw [segStart_nextIdx_of_mem hℓ Nv hne ha hkN, h])
      exact hoa9_case2_false H htough C hmax hdom_all hℓ_lt hσ3_ge hsigma3
        hμ_max hμ_ge hcontra hv rfl hdegv2 ht_mem hTC_eq_raw hv5_mem ha ha_ne_t hadj.symm
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hkm
      have hb_ne_vt1 : b ≠ vt1 := fun h => hkst (by
        have hseg_wt : segStart Nv hne w_t = t :=
          (segStart_nextIdx_of_not_mem hℓ Nv hne (fun hw => max_cycle_no_consec_nbr C hmax hv w_t (Finset.mem_filter.mp hw).2 hv5)).trans hseg_q
        rw [h, prevIdx_nextIdx hℓ]; exact hseg_wt)
      have hCrf : ∀ z : Fin ℓ, C.reverse.f z = C.f (revI z) := fun _ => rfl
      have hrb_mem : revI b ∈ Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.reverse.f a)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hCrf, hrev_invol]; exact (Finset.mem_filter.mp hb).2⟩
      have hrb_ne : revI b ≠ revI vt1 := fun h => hb_ne_vt1 (hrev_inj h)
      have hradj : H.Adj (C.reverse.f (nextIdx (revI b))) (C.reverse.f (nextIdx (nextIdx (revI vt1)))) := by
        rw [hCrf, hCrf]; dsimp only [vt1, w_t, q, p, u_t]
        simp only [hrev_next, prevIdx_nextIdx hℓ, hrev_invol]
        exact hadj.symm
      exact hoa9_case1_false H htough C.reverse hmax hdom_all hℓ_lt hσ3_ge hsigma3
        hμ_max hμ_ge hcontra hrev_setup.1 rfl hdegv2 hrev_setup.2.1 hrev_setup.2.2.1 hrev_setup.2.2.2 hrb_mem hrb_ne hradj
  by_cases h1T : k₁ ∈ T_C
  · have hs1 : segStart Nv hne k₁ = t := by
      rw [hTC_eq] at h1T; simp only [Finset.mem_insert, Finset.mem_singleton] at h1T
      rcases h1T with rfl | rfl; exact hseg_p; exact hseg_q
    exact hkill_pq k₁ k₂ h1T hk₂N (hs1 ▸ hseg_ne.symm) hadj12
  · by_cases h2T : k₂ ∈ T_C
    · have hs2 : segStart Nv hne k₂ = t := by
        rw [hTC_eq] at h2T; simp only [Finset.mem_insert, Finset.mem_singleton] at h2T
        rcases h2T with rfl | rfl; exact hseg_p; exact hseg_q
      exact hkill_pq k₂ k₁ h2T hk₁N (hs2 ▸ hseg_ne) hadj12.symm
    · have h1m : k₁ ∈ Nv.image nextIdx ∨ k₁ ∈ Nv.image prevIdx := by
        by_contra hnot; push Not at hnot
        exact h1T (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => by
          rcases Finset.mem_union.mp hm with h1 | h2
          · rcases Finset.mem_union.mp h1 with hN | hP
            · exact hk₁N hN
            · exact hnot.1 hP
          · exact hnot.2 h2⟩)
      have h2m : k₂ ∈ Nv.image nextIdx ∨ k₂ ∈ Nv.image prevIdx := by
        by_contra hnot; push Not at hnot
        exact h2T (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => by
          rcases Finset.mem_union.mp hm with h1 | h2
          · rcases Finset.mem_union.mp h1 with hN | hP
            · exact hk₂N hN
            · exact hnot.1 hP
          · exact hnot.2 h2⟩)
      rcases h1m with h1p | h1n <;> rcases h2m with h2p | h2n
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1p
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h2p
        exact hL3 _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩))
                  _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩)) hadj12
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1p
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h2n
        exact hcl2 a ha b hb hseg_ne hadj12
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1n
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h2p
        exact hcl2 b hb a ha hseg_ne.symm hadj12.symm
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1n
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h2n
        exact hL4_prev _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)))
                       _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩))) hadj12

end WOWII190
