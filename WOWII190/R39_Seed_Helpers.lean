import WOWII190.Theorem_S10
import WOWII190.Theorem_S789_Mid
import WOWII190.TheoremC_SmallN_OneTough

/-!
# R39_Seed_Helpers.lean — Shared Δ = s - 1 Seed, Surgery, and |L| ≤ 7 Closure (0 sorry)
-/

namespace WOWII190

open SimpleGraph Finset Classical

section R39Sigma3Window

variable {W : Type*} [Fintype W] [DecidableEq W]

omit [Fintype W] in
/-- **(ℓ + 1)-cycle splice for two distinct 2-segments with crossed chords `u_a ~ w_b` and `w_a ~ u_b`.**
    Given `v ∉ C.verts`, `b, b' ∈ Nv`, `u_a = nextIdx a`, `w_a = nextIdx u_a`,
    `w_b = prevIdx b`, `u_b = prevIdx w_b`, `b' = prevIdx u_b` with
    `cycDist b u_a + 1 = cycDist b w_a` and `cycDist b w_a ≤ cycDist b b' < cycDist b u_b < cycDist b w_b = ℓ - 1`,
    produces a cycle of length `ℓ + 1`! -/
private lemma splice_ell_plus_one_of_cross {H : SimpleGraph W} {ℓ : ℕ}
    (C : CycleVec H ℓ) {v : W} (hv : v ∉ C.verts)
    {a b : Fin ℓ} (hvb : H.Adj v (C.f b))
    (hvb' : H.Adj v (C.f (prevIdx (prevIdx (prevIdx b)))))
    (hadj1 : H.Adj (C.f (nextIdx a)) (C.f (prevIdx b)))
    (hadj2 : H.Adj (C.f (nextIdx (nextIdx a))) (C.f (prevIdx (prevIdx b))))
    (hℓ6 : 6 ≤ ℓ)
    (hord : cycDist b (nextIdx a) + 1 = cycDist b (nextIdx (nextIdx a)) ∧
            cycDist b (nextIdx (nextIdx a)) ≤ cycDist b (prevIdx (prevIdx (prevIdx b))) ∧
            cycDist b (prevIdx (prevIdx (prevIdx b))) = ℓ - 3 ∧
            cycDist b (prevIdx (prevIdx b)) = ℓ - 2 ∧
            cycDist b (prevIdx b) = ℓ - 1) :
    Nonempty (CycleVec H (ℓ + 1)) := by
  have hℓ := C.hm
  let u_a := nextIdx a
  let w_a := nextIdx u_a
  let w_b := prevIdx b
  let u_b := prevIdx w_b
  let b' := prevIdx u_b
  obtain ⟨hduw, hdwb', hdb', hdub, hdwb⟩ := hord
  let p1 := arcFwd C b u_a
  let p2 : List W := [C.f w_b, C.f u_b]
  let p3 := arcFwd C w_a b'
  let L : List W := [v] ++ p1 ++ p2 ++ p3
  have hne1 : p1 ≠ [] := by intro h; have := congrArg List.length h; simp [p1, arcFwd_length] at this
  have hne3 : p3 ≠ [] := by intro h; have := congrArg List.length h; simp [p3, arcFwd_length] at this
  have hadd1 := cycDist_add_of_le b w_a b' hdwb'
  have hlenL : L.length = ℓ + 1 := by
    simp only [L, p1, p2, p3, List.length_append, List.length_cons, List.length_nil,
      arcFwd_length]
    dsimp only [u_a, w_a, w_b, u_b, b'] at hadd1 ⊢; omega
  have hneL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL
  have hnodupL : L.Nodup := by
    have heq : L = ([[v], p1, [C.f w_b], [C.f u_b], p3]).flatten := by
      simp [L, p2, List.append_assoc]
    rw [heq]
    apply nodup_concat_of_pairwise_disj
    · intro B hB; simp at hB
      rcases hB with rfl | rfl | rfl | rfl | rfl
      · exact List.nodup_singleton v
      · exact arcFwd_nodup C _ _
      · exact List.nodup_singleton _
      · exact List.nodup_singleton _
      · exact arcFwd_nodup C _ _
    · have hp1 := arcFwd_in_interval C (base := b) (p := b) (q := u_a) (by rw [cycDist_self]; exact Nat.zero_le _)
      have hwb := singleton_in_interval C (base := b) (k := w_b)
      have hub := singleton_in_interval C (base := b) (k := u_b)
      have hp3 := arcFwd_in_interval C (base := b) (p := w_a) (q := b') hdwb'
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true]
      refine ⟨⟨not_mem_of_in_interval C hv hp1, not_mem_of_in_interval C hv hwb,
               not_mem_of_in_interval C hv hub, not_mem_of_in_interval C hv hp3⟩,
              ⟨disj_of_cycDist_intervals C hp1 hwb (by dsimp only [u_a, w_a, w_b, u_b, b']; omega),
               disj_of_cycDist_intervals C hp1 hub (by dsimp only [u_a, w_a, w_b, u_b, b']; omega),
               disj_of_cycDist_intervals C hp1 hp3 (by dsimp only [u_a, w_a, w_b, u_b, b']; omega)⟩,
              ⟨disj_of_cycDist_intervals C hwb hub (by dsimp only [u_a, w_a, w_b, u_b, b']; omega),
               disj_of_cycDist_intervals C hwb hp3 (by dsimp only [u_a, w_a, w_b, u_b, b']; omega)⟩,
              disj_of_cycDist_intervals C hub hp3 (by dsimp only [u_a, w_a, w_b, u_b, b']; omega), fun _ h => False.elim h⟩
  have hc1 : ([v] ++ p1).IsChain H.Adj :=
    isChain_append_of_adj (List.isChain_singleton v) (arcFwd_isChain C _ _)
      (List.cons_ne_nil _ _) hne1 (by simp [p1, arcFwd_head]; exact hvb)
  have hc2 : p2.IsChain H.Adj := by
    dsimp only [p2]
    exact List.isChain_cons_cons.mpr ⟨(C.adj_prev w_b).symm, List.isChain_singleton _⟩
  have hc12 : ([v] ++ p1 ++ p2).IsChain H.Adj :=
    isChain_append_of_adj hc1 hc2 (by simp) (by simp [p2])
      (by rw [List.getLast_append_of_ne_nil _ hne1]; simp [p1, p2, arcFwd_getLast]; exact hadj1)
  have hcL : L.IsChain H.Adj :=
    isChain_append_of_adj hc12 (arcFwd_isChain C _ _) (by simp [p2]) hne3
      (by rw [List.getLast_append_of_ne_nil _ (by simp [p2])]; simp [p2, p3, arcFwd_head]; exact hadj2.symm)
  have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
    have hlast : L.getLast hneL = C.f b' := by
      dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hne3]; exact arcFwd_getLast C _ _
    have hhead : L.head hneL = v := by dsimp only [L]; simp
    rw [hlast, hhead]; exact hvb'.symm
  let C0 := CycleVec.ofList L (by omega) hnodupL hcL hwrapL
  exact ⟨{
    hm := by rw [← hlenL]; exact C0.hm
    f := fun i => C0.f (Fin.cast hlenL.symm i)
    inj := fun i j hij => Fin.ext (by have := congrArg Fin.val (C0.inj hij); simpa using this)
    adj := fun i => by
      have h := C0.adj (Fin.cast hlenL.symm i)
      convert h using 2; apply Fin.ext; simp [hlenL] }⟩

omit [Fintype W] in
/-- **ℓ-cycle splice avoiding `b_t = prevIdx t`**: given `a_t = prevIdx (prevIdx t) ∈ Nv`, `a ∈ Nv`,
    `H.Adj (C.f t) (C.f (nextIdx a))` with `2 ≤ cycDist t a` and `cycDist t (nextIdx a) ≤ ℓ - 3`,
    produces a cycle `C'` of length `ℓ` avoiding `C.f (prevIdx t)`. -/
private lemma splice_ell_avoid_bt {H : SimpleGraph W} {ℓ : ℕ}
    (C : CycleVec H ℓ) {v : W} (hv : v ∉ C.verts)
    {t a : Fin ℓ} (hva : H.Adj v (C.f a)) (hva_t : H.Adj v (C.f (prevIdx (prevIdx t))))
    (hadj : H.Adj (C.f t) (C.f (nextIdx a)))
    (hℓ6 : 6 ≤ ℓ)
    (hord : 2 ≤ cycDist t a ∧ cycDist t (nextIdx a) = cycDist t a + 1 ∧
            cycDist t (nextIdx a) ≤ ℓ - 3 ∧
            cycDist t (prevIdx (prevIdx t)) = ℓ - 2 ∧
            cycDist t (prevIdx t) = ℓ - 1) :
    ∃ C' : CycleVec H ℓ, C.f (prevIdx t) ∉ C'.verts := by
  have hℓ := C.hm
  let a_t := prevIdx (prevIdx t)
  let b_t := prevIdx t
  let u_a := nextIdx a
  obtain ⟨hd2, hdua, hdu_le, hdat, hdbt⟩ := hord
  let p1 := arcRev C a t
  let p2 := arcFwd C u_a a_t
  let L : List W := [v] ++ p1 ++ p2
  have hne1 : p1 ≠ [] := by intro h; have := congrArg List.length h; simp [p1, arcRev_length] at this
  have hne2 : p2 ≠ [] := by intro h; have := congrArg List.length h; simp [p2, arcFwd_length] at this
  have hadd := cycDist_add_of_le t u_a a_t (by dsimp only [a_t, u_a]; omega)
  have hlenL : L.length = ℓ := by
    simp only [L, p1, p2, List.length_append, List.length_singleton, arcRev_length, arcFwd_length]
    dsimp only [a_t, b_t, u_a] at hadd ⊢; omega
  have hneL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL; omega
  have hnodupL : L.Nodup := by
    have heq : L = ([[v], p1, p2]).flatten := by simp [L, List.append_assoc]
    rw [heq]
    apply nodup_concat_of_pairwise_disj
    · intro B hB; simp at hB
      rcases hB with rfl | rfl | rfl
      · exact List.nodup_singleton v
      · exact arcRev_nodup C _ _
      · exact arcFwd_nodup C _ _
    · have hp1 := arcRev_in_interval C (base := t) (p := t) (q := a) (by rw [cycDist_self]; exact Nat.zero_le _)
      have hp2 := arcFwd_in_interval C (base := t) (p := u_a) (q := a_t) (by dsimp only [a_t, u_a]; omega)
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true]
      refine ⟨⟨not_mem_of_in_interval C hv hp1, not_mem_of_in_interval C hv hp2⟩,
              disj_of_cycDist_intervals C hp1 hp2 (by dsimp only [a_t, u_a]; omega), fun _ h => False.elim h⟩
  have hc1 : ([v] ++ p1).IsChain H.Adj :=
    isChain_append_of_adj (List.isChain_singleton v) (arcRev_isChain C _ _)
      (List.cons_ne_nil _ _) hne1 (by simp [p1, arcRev_head]; exact hva)
  have hcL : L.IsChain H.Adj :=
    isChain_append_of_adj hc1 (arcFwd_isChain C _ _) (by simp) hne2
      (by rw [List.getLast_append_of_ne_nil _ hne1]; simp [p1, p2, arcRev_getLast, arcFwd_head]; exact hadj)
  have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
    have hlast : L.getLast hneL = C.f a_t := by
      dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hne2]; exact arcFwd_getLast C _ _
    have hhead : L.head hneL = v := by dsimp only [L]; simp
    rw [hlast, hhead]; exact hva_t.symm
  let C0 := CycleVec.ofList L (by omega) hnodupL hcL hwrapL
  let C' : CycleVec H ℓ :=
    { hm := by rw [← hlenL]; exact C0.hm
      f := fun i => C0.f (Fin.cast hlenL.symm i)
      inj := fun i j hij => Fin.ext (by have := congrArg Fin.val (C0.inj hij); simpa using this)
      adj := fun i => by
        have h := C0.adj (Fin.cast hlenL.symm i)
        convert h using 2; apply Fin.ext; simp [hlenL] }
  refine ⟨C', fun hmem => ?_⟩
  obtain ⟨i, hi⟩ := C'.mem_verts.mp hmem
  have hwinL : C.f b_t ∈ L := by
    change C0.f (Fin.cast hlenL.symm i) = C.f b_t at hi
    rw [← hi]; exact List.get_mem L _
  simp only [L, List.mem_append, List.mem_singleton] at hwinL
  rcases hwinL with (hwv | hwp1) | hwp2
  · exact hv (hwv ▸ C.mem_verts.mpr ⟨b_t, rfl⟩)
  · obtain ⟨k, hk, _, hhi⟩ := arcRev_in_interval C (base := t) (p := t) (q := a)
      (by rw [cycDist_self]; exact Nat.zero_le _) (C.f b_t) hwp1
    have := C.inj hk; subst this; dsimp only [b_t] at hhi; omega
  · obtain ⟨k, hk, _, hhi⟩ := arcFwd_in_interval C (base := t) (p := u_a) (q := a_t)
      (by dsimp only [a_t, u_a]; omega) (C.f b_t) hwp2
    have := C.inj hk; subst this; dsimp only [a_t, b_t] at hhi; omega

/-- Helper: `cycDist x (prevIdx y)` when `y ≠ x`. -/
private lemma cycDist_prevIdx_eq {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (x y : Fin ℓ) (hxy : x ≠ y) :
    cycDist x (prevIdx y) = cycDist x y - 1 := by
  have h1 := cycDist_nextIdx_right hℓ x (prevIdx y) (by rw [nextIdx_prevIdx hℓ]; exact hxy.symm)
  rw [nextIdx_prevIdx hℓ] at h1; omega

/-- Helper: `cycDist x (prevIdx x) = ℓ - 1`. -/
private lemma cycDist_prevIdx_self {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (x : Fin ℓ) :
    cycDist x (prevIdx x) = ℓ - 1 := by
  have h1 : cycDist (prevIdx x) x = 1 := by
    have := cycDist_nextIdx_right hℓ (prevIdx x) (prevIdx x) (nextIdx_ne_self hℓ _)
    rw [cycDist_self, nextIdx_prevIdx hℓ] at this; exact this
  have h2 := cycDist_add_symm (prevIdx x) x (prevIdx_ne_self hℓ x); omega

set_option maxHeartbeats 800000 in
/-- **BMSV-9 Seed Lemma for `σ₃ ≤ 3 * d + 1` (0 sorry)**:
    If `H` is 1-tough with `δ(H) ≥ d ≥ 3`, `|W| ≤ σ₃ ≤ 3 * d + 1`, `σ₃(H) ≥ σ₃`,
    longest cycle length `ℓ < |W|`, and every longest cycle is dominating,
    then there exist a longest cycle `C` and vertex `v ∉ C.verts` with `σ₃ ≤ 3 * H.degree v`. -/
lemma exists_hoa_seed_of_sigma3_le_3d1_pub (H : SimpleGraph W) [DecidableRel H.Adj]
    (htough : IsOneTough H) {ℓ d σ₃ : ℕ} (hd3 : 3 ≤ d)
    (hmin : ∀ w : W, d ≤ H.degree w)
    (C : CycleVec H ℓ) (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    (hdom_all : ∀ C₀ : CycleVec H ℓ, ∀ x ∉ C₀.verts, ∀ y ∉ C₀.verts, ¬ H.Adj x y)
    (hℓ_lt : ℓ < Fintype.card W)
    (hσ3_ge : Fintype.card W ≤ σ₃) (hσ3_ub : σ₃ ≤ 3 * d + 1)
    (hsigma3 : ∀ x y w : W, x ≠ y → x ≠ w → y ≠ w →
      ¬ H.Adj x y → ¬ H.Adj x w → ¬ H.Adj y w →
      σ₃ ≤ H.degree x + H.degree y + H.degree w) :
    ∃ (C₀ : CycleVec H ℓ) (v₀ : W), v₀ ∉ C₀.verts ∧ σ₃ ≤ 3 * H.degree v₀ := by
  have hv_ex : ∃ v : W, v ∉ C.verts := by
    by_contra hall; push Not at hall
    have hc := congrArg Finset.card (Finset.eq_univ_iff_forall.mpr hall)
    rw [C.card_verts, Finset.card_univ] at hc; omega
  obtain ⟨v, hv⟩ := hv_ex
  by_cases hσ3_le3d : σ₃ ≤ 3 * d
  · exact ⟨C, v, hv, by have := hmin v; omega⟩
  have hσ3_eq : σ₃ = 3 * d + 1 := by omega
  by_contra hno
  push Not at hno
  have hall_deg_eq : ∀ (C' : CycleVec H ℓ) (w : W), w ∉ C'.verts → H.degree w = d := fun C' w hw => by
    have h1 := hmin w; have h2 := hno C' w hw; omega
  have hℓ := C.hm
  have hdom : ∀ x ∉ C.verts, ∀ y ∉ C.verts, ¬ H.Adj x y := hdom_all C
  have hsigma3_n : ∀ x y w : W, x ≠ y → x ≠ w → y ≠ w →
      ¬ H.Adj x y → ¬ H.Adj x w → ¬ H.Adj y w →
      Fintype.card W ≤ H.degree x + H.degree y + H.degree w := fun x y w h1 h2 h3 h4 h5 h6 =>
    hσ3_ge.trans (hsigma3 x y w h1 h2 h3 h4 h5 h6)
  have hdegv : H.degree v = d := hall_deg_eq C v hv
  have hdegv2 : 2 ≤ H.degree v := by omega
  let Nv := Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a))
  let S_idx := Finset.univ.filter (fun i : Fin ℓ => H.Adj v (C.f (prevIdx i)) ∧ H.Adj v (C.f (nextIdx i)))
  let T_C := Finset.univ \ (Nv ∪ Nv.image nextIdx ∪ Nv.image prevIdx)
  have hNv_card : Nv.card = d := by
    rw [← hdegv, ← H.card_neighborFinset_eq_degree]
    have hbij : Nv.image C.f = H.neighborFinset v := by
      ext w
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, H.mem_neighborFinset, Nv]
      refine ⟨fun ⟨a, ha, h⟩ => h ▸ ha, fun hvw => ?_⟩
      have hwC : w ∈ C.verts := by by_contra hnot; exact hdom v hv w hnot hvw
      obtain ⟨a, rfl⟩ := C.mem_verts.mp hwC; exact ⟨a, hvw, rfl⟩
    rw [← hbij, Finset.card_image_of_injective _ C.inj]
  have hid : ℓ + S_idx.card = 3 * d + T_C.card := by
    have hraw := hoa_len_identity C hmax hv
    have h0 : ℓ + S_idx.card = 3 * Nv.card + T_C.card := by
      convert hraw using 1
      · congr 1; congr 1; ext i; simp only [S_idx, Finset.mem_filter, Finset.mem_univ, true_and]
      · congr 1
        · congr 2; ext i; simp only [Nv, Finset.mem_filter, Finset.mem_univ, true_and]
        · congr 1; ext i
          simp only [T_C, Nv, Finset.mem_sdiff, Finset.mem_union, Finset.mem_image,
            Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hL4_next := hoa_lemma4_indep H C hmax hdom hsigma3_n hv hdegv2
  have hL4_prev := hoa_lemma4_indep_prev H C hmax hdom hsigma3_n hv hdegv2
  have hS_deg : ∀ u ∈ S_idx, H.degree (C.f u) = d := fun u hu => by
    have ⟨hpi, hni⟩ := (Finset.mem_filter.mp hu).2
    exact hall_deg_eq (C.swapAt v hv u hpi.symm hni) (C.f u) (C.not_mem_swapAt_verts v hv u hpi.symm hni)
  -- `I_out_S = (univ \ C.verts) ∪ S_idx.image C.f` is an independent set of degree-`d` vertices ⇒ card ≤ 2
  let I_out_S : Finset W := (Finset.univ \ C.verts) ∪ S_idx.image C.f
  have hI_indep : ∀ x ∈ I_out_S, ∀ y ∈ I_out_S, ¬ H.Adj x y := fun x hx y hy => by
    have hmemL : ∀ z ∈ I_out_S, z ∈ (Finset.univ \ C.verts) ∪
        (Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a))).image (fun a => C.f (nextIdx a)) ∪
        (Finset.univ.filter (fun b : Fin ℓ => ∃ i ∈ S_idx, H.Adj (C.f i) (C.f b))).image (fun b => C.f (nextIdx b)) := by
      intro z hz
      rcases Finset.mem_union.mp hz with hz1 | hz2
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hz1)
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz2
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨prevIdx u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.1⟩,
            by rw [nextIdx_prevIdx hℓ]⟩))
    exact hL4_next x (hmemL x hx) y (hmemL y hy)
  have hI_deg : ∀ x ∈ I_out_S, H.degree x = d := fun x hx => by
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · exact hall_deg_eq C x (Finset.mem_sdiff.mp hx1).2
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx2; exact hS_deg u hu
  have hI_le2 : I_out_S.card ≤ 2 := by
    by_contra hgt
    obtain ⟨T3, hT3sub, hT3c⟩ := Finset.exists_subset_card_eq (show 3 ≤ I_out_S.card by omega)
    obtain ⟨x₁, x₂, x₃, h12, h13, h23, hT3eq⟩ := Finset.card_eq_three.mp hT3c
    have hx₁ : x₁ ∈ I_out_S := hT3sub (hT3eq ▸ Finset.mem_insert_self _ _)
    have hx₂ : x₂ ∈ I_out_S := hT3sub (hT3eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hx₃ : x₃ ∈ I_out_S := hT3sub (hT3eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    have hsum := hsigma3 x₁ x₂ x₃ h12 h13 h23 (hI_indep x₁ hx₁ x₂ hx₂) (hI_indep x₁ hx₁ x₃ hx₃) (hI_indep x₂ hx₂ x₃ hx₃)
    have hd1 := hI_deg x₁ hx₁; have hd2 := hI_deg x₂ hx₂; have hd3 := hI_deg x₃ hx₃; omega
  have hI_card : I_out_S.card = (Fintype.card W - ℓ) + S_idx.card := by
    have hdisj : Disjoint (Finset.univ \ C.verts) (S_idx.image C.f) :=
      Finset.disjoint_left.mpr fun w h1 h2 => by
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h2
        exact (Finset.mem_sdiff.mp h1).2 (C.mem_verts.mpr ⟨u, rfl⟩)
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ C.inj,
        Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, C.card_verts]
  have hℓ_eq_n1 : ℓ + 1 = Fintype.card W := by omega
  have hall_on_C : ∀ w : W, w ≠ v → w ∈ C.verts := fun w hwv => by
    by_contra hwC
    have h1 : ({v, w} : Finset W) ⊆ Finset.univ \ C.verts :=
      Finset.insert_subset (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩)
        (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwC⟩))
    have h2 := Finset.card_le_card h1
    rw [Finset.card_pair hwv.symm, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
        Finset.card_univ, C.card_verts] at h2; omega
  have hNv_ne : Nv.Nonempty := Finset.card_pos.mp (by omega)
  have hℓ_ge8 : 8 ≤ ℓ := by omega
  -- Helper: given `u_a = nextIdx a`, `w_b = prevIdx b` with `H.Adj (C.f u_a) (C.f w_b)`,
  -- if `a` is a 2-segment (i.e. `nextIdx (nextIdx (nextIdx a)) ∈ Nv` and `b ∉ {u_a, w_a, v2}`),
  -- then `H.degree (C.f (nextIdx (nextIdx a))) = d`.
  have hdeg_wa : ∀ a b : Fin ℓ, a ∈ Nv → b ∈ Nv →
      H.Adj (C.f (nextIdx a)) (C.f (prevIdx b)) →
      nextIdx (nextIdx (nextIdx a)) ∈ Nv →
      nextIdx a ∉ Nv → nextIdx (nextIdx a) ∉ Nv →
      b ≠ nextIdx (nextIdx (nextIdx a)) →
      H.degree (C.f (nextIdx (nextIdx a))) = d := fun a b _ hb hadj hv2 hna hnna hbv2 => by
    have hb_ne_u : b ≠ nextIdx a := fun h => hna (h ▸ hb)
    have hb_ne_w : b ≠ nextIdx (nextIdx a) := fun h => hnna (h ▸ hb)
    obtain ⟨C', hnot⟩ := hoa5_cycle_avoiding_wi C hv (Finset.mem_filter.mp hb).2
      (Finset.mem_filter.mp hv2).2 hadj (by omega) hb_ne_u hb_ne_w hbv2
    exact hall_deg_eq C' _ hnot
  -- Mirror helper via `C.reverse`: if `b` ends a 2-segment (`prevIdx^3 b ∈ Nv`),
  -- then `H.degree (C.f (prevIdx (prevIdx b))) = d`.
  have hdeg_ub : ∀ a b : Fin ℓ, a ∈ Nv → b ∈ Nv →
      H.Adj (C.f (nextIdx a)) (C.f (prevIdx b)) →
      prevIdx (prevIdx (prevIdx b)) ∈ Nv →
      prevIdx b ∉ Nv → prevIdx (prevIdx b) ∉ Nv →
      a ≠ prevIdx (prevIdx (prevIdx b)) →
      H.degree (C.f (prevIdx (prevIdx b))) = d := fun a b ha _ hadj hb' hpb hppb hab' => by
    let Cr := C.reverse
    have hvr : v ∉ Cr.verts := by rwa [CycleVec.reverse_verts]
    have h1 : H.Adj v (Cr.f (revIdx a)) := by
      show H.Adj v (C.f (revIdx (revIdx a))); rw [revIdx_involutive]; exact (Finset.mem_filter.mp ha).2
    have h2 : H.Adj v (Cr.f (nextIdx (nextIdx (nextIdx (revIdx b))))) := by
      rw [← revIdx_prevIdx hℓ, ← revIdx_prevIdx hℓ, ← revIdx_prevIdx hℓ]
      show H.Adj v (C.f (revIdx (revIdx (prevIdx (prevIdx (prevIdx b))))))
      rw [revIdx_involutive]; exact (Finset.mem_filter.mp hb').2
    have h3 : H.Adj (Cr.f (nextIdx (revIdx b))) (Cr.f (prevIdx (revIdx a))) := by
      rw [← revIdx_prevIdx hℓ, ← revIdx_nextIdx hℓ]
      show H.Adj (C.f (revIdx (revIdx (prevIdx b)))) (C.f (revIdx (revIdx (nextIdx a))))
      rw [revIdx_involutive, revIdx_involutive]; exact hadj.symm
    have hne1 : revIdx a ≠ nextIdx (revIdx b) := fun h => by
      rw [← revIdx_prevIdx hℓ] at h; exact hpb (revIdx_injective h ▸ ha)
    have hne2 : revIdx a ≠ nextIdx (nextIdx (revIdx b)) := fun h => by
      rw [← revIdx_prevIdx hℓ, ← revIdx_prevIdx hℓ] at h; exact hppb (revIdx_injective h ▸ ha)
    have hne3 : revIdx a ≠ nextIdx (nextIdx (nextIdx (revIdx b))) := fun h => by
      rw [← revIdx_prevIdx hℓ, ← revIdx_prevIdx hℓ, ← revIdx_prevIdx hℓ] at h; exact hab' (revIdx_injective h)
    obtain ⟨C', hnot⟩ := hoa5_cycle_avoiding_wi Cr hvr h1 h2 h3 (by omega) hne1 hne2 hne3
    have hfeq : Cr.f (nextIdx (nextIdx (revIdx b))) = C.f (prevIdx (prevIdx b)) := by
      rw [← revIdx_prevIdx hℓ, ← revIdx_prevIdx hℓ]; show C.f (revIdx (revIdx _)) = _; rw [revIdx_involutive]
    rw [hfeq] at hnot
    exact hall_deg_eq C' _ hnot
  -- Helper: standard 1-tough cross-edge on `S_cut = Nv.image C.f`
  have htough_Nv : ∃ p q : Fin ℓ, p ∉ Nv ∧ q ∉ Nv ∧
      segStart Nv hNv_ne p ≠ segStart Nv hNv_ne q ∧ H.Adj (C.f p) (C.f q) := by
    let S_cut : Finset W := Nv.image C.f
    have hSc : S_cut.card = Nv.card := Finset.card_image_of_injective _ C.inj
    have eNv : Nv ≃ Fin S_cut.card := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hSc])
    let f : {w : W // w ∉ S_cut} → Fin (S_cut.card + 1) := fun x =>
      if hxC : x.1 ∈ C.verts then
        (eNv ⟨segStart Nv hNv_ne (Classical.choose (C.mem_verts.mp hxC)),
              segStart_mem Nv hNv_ne _⟩).succ
      else 0
    have hsurj : Function.Surjective f := fun c => by
      refine Fin.cases ?_ ?_ c
      · refine ⟨⟨v, fun hvS => by obtain ⟨a, _, hae⟩ := Finset.mem_image.mp hvS; exact hv (hae ▸ C.mem_verts.mpr ⟨a, rfl⟩)⟩, ?_⟩
        dsimp only [f]; rw [dif_neg hv]
      · intro r
        let a := (eNv.symm r).1; have ha := (eNv.symm r).2
        have hna : nextIdx a ∉ Nv := fun h => max_cycle_no_consec_nbr C hmax hv a (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp h).2
        have hnaS : C.f (nextIdx a) ∉ S_cut := fun hS => by obtain ⟨b, hb, heq⟩ := Finset.mem_image.mp hS; exact hna (C.inj heq ▸ hb)
        refine ⟨⟨C.f (nextIdx a), hnaS⟩, ?_⟩
        have hmemC : C.f (nextIdx a) ∈ C.verts := C.mem_verts.mpr ⟨nextIdx a, rfl⟩
        dsimp only [f]; rw [dif_pos hmemC]
        have hk : Classical.choose (C.mem_verts.mp hmemC) = nextIdx a := C.inj (Classical.choose_spec (C.mem_verts.mp hmemC))
        have hseg : segStart Nv hNv_ne (Classical.choose (C.mem_verts.mp hmemC)) = a := by
          rw [hk]; exact segStart_nextIdx_of_mem hℓ Nv hNv_ne ha hna
        exact congrArg Fin.succ (by calc eNv ⟨segStart Nv hNv_ne _, _⟩ = eNv (eNv.symm r) := congrArg eNv (Subtype.ext hseg)
          _ = r := eNv.apply_symm_apply r)
    obtain ⟨x, y, hxy, hfne⟩ := htough S_cut (hNv_ne.image C.f) f hsurj
    have hno_v : ∀ a b : {w : W // w ∉ S_cut}, a.1 = v → ¬ H.Adj a.1 b.1 := fun a b hav hadj => by
      rw [hav] at hadj
      obtain ⟨k, hk⟩ := C.mem_verts.mp (hall_on_C b.1 (fun h => H.loopless.irrefl v (h ▸ hadj)))
      exact b.2 (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk ▸ hadj⟩, hk⟩)
    have hxC : x.1 ∈ C.verts := hall_on_C x.1 (fun h => hno_v x y h hxy)
    have hyC : y.1 ∈ C.verts := hall_on_C y.1 (fun h => hno_v y x h hxy.symm)
    obtain ⟨p, hp⟩ := C.mem_verts.mp hxC; obtain ⟨q, hq⟩ := C.mem_verts.mp hyC
    refine ⟨p, q, fun h => x.2 (Finset.mem_image.mpr ⟨p, h, hp⟩),
      fun h => y.2 (Finset.mem_image.mpr ⟨q, h, hq⟩), ?_, hp ▸ hq ▸ hxy⟩
    intro heq; apply hfne; dsimp only [f]; rw [dif_pos hxC, dif_pos hyC]
    have hkp : Classical.choose (C.mem_verts.mp hxC) = p := C.inj ((Classical.choose_spec (C.mem_verts.mp hxC)).trans hp.symm)
    have hkq : Classical.choose (C.mem_verts.mp hyC) = q := C.inj ((Classical.choose_spec (C.mem_verts.mp hyC)).trans hq.symm)
    simp only [hkp, hkq, heq]
  -- Now split on the only 3 possible values of `(S_idx.card, T_C.card)`: `(0, 0)`, `(1, 0)`, `(1, 1)`!
  by_cases hT0 : T_C.card = 0
  · have hmem_all : ∀ k : Fin ℓ, k ∈ Nv ∪ Nv.image nextIdx ∪ Nv.image prevIdx := fun k => by
      by_contra hnot
      have h1 : k ∈ T_C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hnot⟩
      rw [Finset.card_eq_zero.mp hT0] at h1; exact Finset.notMem_empty k h1
    obtain ⟨p, q, hpN, hqN, hseg_ne, hpq⟩ := htough_Nv
    have hpm : ∀ k : Fin ℓ, k ∉ Nv → k ∈ Nv.image nextIdx ∨ k ∈ Nv.image prevIdx := fun k hk => by
      rcases Finset.mem_union.mp (hmem_all k) with h1 | h2
      · rcases Finset.mem_union.mp h1 with hN | hP
        · exact absurd hN hk
        · exact Or.inl hP
      · exact Or.inr h2
    have hcross : ∃ a b : Fin ℓ, a ∈ Nv ∧ b ∈ Nv ∧
        segStart Nv hNv_ne (nextIdx a) ≠ segStart Nv hNv_ne (prevIdx b) ∧
        H.Adj (C.f (nextIdx a)) (C.f (prevIdx b)) := by
      rcases hpm p hpN with hpp | hpm' <;> rcases hpm q hqN with hqp | hqm'
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hpp; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hqp
        exact absurd hpq (hL4_next _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)))
          _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩))))
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hpp; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hqm'
        exact ⟨a, b, ha, hb, hseg_ne, hpq⟩
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hpm'; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hqp
        exact ⟨a, b, ha, hb, hseg_ne.symm, hpq.symm⟩
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hpm'; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hqm'
        exact absurd hpq (hL4_prev _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)))
          _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩))))
    obtain ⟨a, b, ha, hb, hseg_ab, hadj_ab⟩ := hcross
    have hna_not_Nm : nextIdx a ∉ Nv.image prevIdx := fun h => by
      obtain ⟨c, hc, hce⟩ := Finset.mem_image.mp h
      exact hL4_prev _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c, hc, congrArg C.f hce⟩)))
        _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩))) hadj_ab
    have hna : nextIdx a ∉ Nv := fun h => max_cycle_no_consec_nbr C hmax hv a (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp h).2
    have hnna : nextIdx (nextIdx a) ∉ Nv := fun h =>
      hna_not_Nm (Finset.mem_image.mpr ⟨nextIdx (nextIdx a), h, prevIdx_nextIdx hℓ _⟩)
    have hnna_not_Np : nextIdx (nextIdx a) ∉ Nv.image nextIdx := fun h => by
      obtain ⟨c, hc, heq⟩ := Finset.mem_image.mp h; exact hna (nextIdx_injective hℓ heq ▸ hc)
    have hv2_mem : nextIdx (nextIdx (nextIdx a)) ∈ Nv := by
      rcases hpm (nextIdx (nextIdx a)) hnna with hP | hM
      · exact absurd hP hnna_not_Np
      · obtain ⟨v2, hv2, heq⟩ := Finset.mem_image.mp hM
        rwa [show nextIdx (nextIdx (nextIdx a)) = v2 by rw [← nextIdx_prevIdx hℓ v2, heq]]
    have hbv2 : b ≠ nextIdx (nextIdx (nextIdx a)) := fun h => by
      apply hseg_ab
      rw [segStart_nextIdx_of_mem hℓ Nv hNv_ne ha hna, h, prevIdx_nextIdx hℓ,
          segStart_nextIdx_of_not_mem hℓ Nv hNv_ne hnna, segStart_nextIdx_of_mem hℓ Nv hNv_ne ha hna]
    have hdw_a : H.degree (C.f (nextIdx (nextIdx a))) = d :=
      hdeg_wa a b ha hb hadj_ab hv2_mem hna hnna hbv2
    by_cases hS1 : S_idx.card = 1
    · -- Case C: `S_idx = {u₁}`, `T_C = ∅` ⇒ independent triple `{v, C.f u₁, C.f w_a}`
      obtain ⟨u₁, hu₁eq⟩ := Finset.card_eq_one.mp hS1
      have hu₁ : u₁ ∈ S_idx := hu₁eq ▸ Finset.mem_singleton_self u₁
      have hu₁_ne_v : v ≠ C.f u₁ := fun h => hv (h ▸ C.mem_verts.mpr ⟨u₁, rfl⟩)
      have hwa_ne_v : v ≠ C.f (nextIdx (nextIdx a)) := fun h => hv (h ▸ C.mem_verts.mpr ⟨_, rfl⟩)
      have hu₁_ne_wa : C.f u₁ ≠ C.f (nextIdx (nextIdx a)) := fun h => by
        have heq : u₁ = nextIdx (nextIdx a) := C.inj h
        exact hna (by rw [← prevIdx_nextIdx hℓ (nextIdx a), ← heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu₁).2.1⟩)
      have hvu₁ : ¬ H.Adj v (C.f u₁) := fun h => max_cycle_no_consec_nbr C hmax hv (prevIdx u₁) (Finset.mem_filter.mp hu₁).2.1 (by rwa [nextIdx_prevIdx hℓ])
      have hvwa : ¬ H.Adj v (C.f (nextIdx (nextIdx a))) := fun h => hnna (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hu₁wa : ¬ H.Adj (C.f u₁) (C.f (nextIdx (nextIdx a))) :=
        hL4_prev _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨nextIdx u₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu₁).2.2⟩, by rw [prevIdx_nextIdx hℓ]⟩)))
          _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨nextIdx (nextIdx (nextIdx a)), hv2_mem, by rw [prevIdx_nextIdx hℓ]⟩)))
      have hsum := hsigma3 v (C.f u₁) (C.f (nextIdx (nextIdx a))) hu₁_ne_v hwa_ne_v hu₁_ne_wa hvu₁ hvwa hu₁wa
      have hdu₁ := hS_deg u₁ hu₁; omega
    · -- Case A: `S_idx = ∅`, `T_C = ∅` ⇒ mirror gives `H.degree (C.f u_b) = d`, forcing `w_a ~ u_b`,
      -- and `splice_ell_plus_one_of_cross` gives an `(ℓ + 1)`-cycle!
      have hpb_not_Np : prevIdx b ∉ Nv.image nextIdx := fun h => by
        obtain ⟨c, hc, hce⟩ := Finset.mem_image.mp h
        exact hL4_next _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)))
          _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c, hc, congrArg C.f hce⟩))) hadj_ab
      have hpb : prevIdx b ∉ Nv := fun h => max_cycle_no_consec_nbr C hmax hv (prevIdx b) (Finset.mem_filter.mp h).2 (by rw [nextIdx_prevIdx hℓ]; exact (Finset.mem_filter.mp hb).2)
      have hppb : prevIdx (prevIdx b) ∉ Nv := fun h =>
        hpb_not_Np (Finset.mem_image.mpr ⟨prevIdx (prevIdx b), h, nextIdx_prevIdx hℓ _⟩)
      have hppb_not_Nm : prevIdx (prevIdx b) ∉ Nv.image prevIdx := fun h => by
        obtain ⟨c, hc, heq⟩ := Finset.mem_image.mp h; exact hpb (prevIdx_injective hℓ heq ▸ hc)
      have hb'_mem : prevIdx (prevIdx (prevIdx b)) ∈ Nv := by
        rcases hpm (prevIdx (prevIdx b)) hppb with hP | hM
        · obtain ⟨b', hb', heq⟩ := Finset.mem_image.mp hP
          rwa [show prevIdx (prevIdx (prevIdx b)) = b' by rw [← prevIdx_nextIdx hℓ b', heq]]
        · exact absurd hM hppb_not_Nm
      have hab' : a ≠ prevIdx (prevIdx (prevIdx b)) := fun h => by
        apply hseg_ab
        rw [segStart_nextIdx_of_mem hℓ Nv hNv_ne ha hna,
            show segStart Nv hNv_ne (prevIdx b) = prevIdx (prevIdx (prevIdx b)) from by
              rw [← segStart_prevIdx_of_not_mem hℓ Nv hNv_ne hpb,
                  ← segStart_prevIdx_of_not_mem hℓ Nv hNv_ne hppb,
                  segStart_of_mem Nv hNv_ne hb'_mem], h]
      have hdu_b : H.degree (C.f (prevIdx (prevIdx b))) = d :=
        hdeg_ub a b ha hb hadj_ab hb'_mem hpb hppb hab'
      have hwa_ne_ub : C.f (nextIdx (nextIdx a)) ≠ C.f (prevIdx (prevIdx b)) := fun h => by
        have heq : nextIdx (nextIdx a) = prevIdx (prevIdx b) := C.inj h
        exact hna (by rw [← prevIdx_nextIdx hℓ (nextIdx a), heq]; exact False.elim (hab' (by
          have h1 : nextIdx a = prevIdx (prevIdx (prevIdx b)) := by rw [← prevIdx_nextIdx hℓ (nextIdx a), heq]
          exact absurd (h1 ▸ hb'_mem) hna)))
      have hadj2 : H.Adj (C.f (nextIdx (nextIdx a))) (C.f (prevIdx (prevIdx b))) := by
        by_contra hnot
        have hsum := hsigma3 v (C.f (nextIdx (nextIdx a))) (C.f (prevIdx (prevIdx b)))
          (fun h => hv (h ▸ C.mem_verts.mpr ⟨_, rfl⟩))
          (fun h => hv (h ▸ C.mem_verts.mpr ⟨_, rfl⟩)) hwa_ne_ub
          (fun h => hnna (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
          (fun h => hppb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) hnot
        omega
      -- Cyclic order check for `splice_ell_plus_one_of_cross`
      have hdwb : cycDist b (prevIdx b) = ℓ - 1 := cycDist_prevIdx_self hℓ b
      have hpb_ne_b : prevIdx b ≠ b := prevIdx_ne_self hℓ b
      have hdub : cycDist b (prevIdx (prevIdx b)) = ℓ - 2 := by
        rw [cycDist_prevIdx_eq hℓ b (prevIdx b) hpb_ne_b.symm, hdwb]; omega
      have hppb_ne_b : prevIdx (prevIdx b) ≠ b := fun h => hppb (h.symm ▸ hb)
      have hdb' : cycDist b (prevIdx (prevIdx (prevIdx b))) = ℓ - 3 := by
        rw [cycDist_prevIdx_eq hℓ b (prevIdx (prevIdx b)) hppb_ne_b.symm, hdub]; omega
      have hduw : cycDist b (nextIdx a) + 1 = cycDist b (nextIdx (nextIdx a)) :=
        (cycDist_nextIdx_right hℓ b (nextIdx a) (fun h => hnna (h ▸ hb))).symm
      have hdwa_le : cycDist b (nextIdx (nextIdx a)) ≤ ℓ - 3 := by
        have hlt := cycDist_lt (by omega : 0 < ℓ) b (nextIdx (nextIdx a))
        have hne1 : nextIdx (nextIdx a) ≠ prevIdx b := fun h => by
          have : nextIdx (nextIdx (nextIdx a)) = b := by rw [h, nextIdx_prevIdx hℓ]
          exact hbv2 this.symm
        have hne2 : nextIdx (nextIdx a) ≠ prevIdx (prevIdx b) := fun h => hwa_ne_ub (congrArg C.f h)
        have hd1 : cycDist b (nextIdx (nextIdx a)) ≠ ℓ - 1 := fun h => by
          have : nextIdx (nextIdx a) = prevIdx b := by
            have e1 := add_cycDist_mod b (nextIdx (nextIdx a)); have e2 := add_cycDist_mod b (prevIdx b)
            rw [h, ← hdwb] at e1; exact Fin.ext (e1.symm.trans e2)
          exact hne1 this
        have hd2 : cycDist b (nextIdx (nextIdx a)) ≠ ℓ - 2 := fun h => by
          have : nextIdx (nextIdx a) = prevIdx (prevIdx b) := by
            have e1 := add_cycDist_mod b (nextIdx (nextIdx a)); have e2 := add_cycDist_mod b (prevIdx (prevIdx b))
            rw [h, ← hdub] at e1; exact Fin.ext (e1.symm.trans e2)
          exact hne2 this
        omega
      have ⟨Cbig⟩ := splice_ell_plus_one_of_cross C hv (Finset.mem_filter.mp hb).2
        (Finset.mem_filter.mp hb'_mem).2 hadj_ab hadj2 (by omega) ⟨hduw, by omega, hdb', hdub, hdwb⟩
      exact (hmax (ℓ + 1) (by omega)).false Cbig
  · -- Case B: `S_idx.card = 1`, `T_C.card = 1`!
    have hS1 : S_idx.card = 1 := by omega
    have hT1 : T_C.card = 1 := by omega
    obtain ⟨u₁, hu₁eq⟩ := Finset.card_eq_one.mp hS1
    obtain ⟨t, hteq⟩ := Finset.card_eq_one.mp hT1
    have hu₁ : u₁ ∈ S_idx := hu₁eq ▸ Finset.mem_singleton_self u₁
    have ht : t ∈ T_C := hteq ▸ Finset.mem_singleton_self t
    have hmem_t : ∀ k : Fin ℓ, k ≠ t → k ∈ Nv ∪ Nv.image nextIdx ∪ Nv.image prevIdx := fun k hkt => by
      by_contra hnot
      have h1 : k ∈ T_C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hnot⟩
      rw [hteq] at h1; exact hkt (Finset.mem_singleton.mp h1)
    have ht_not_Nv : t ∉ Nv := fun h => (Finset.mem_sdiff.mp ht).2 (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have ht_not_Np : t ∉ Nv.image nextIdx := fun h => (Finset.mem_sdiff.mp ht).2 (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have ht_not_Nm : t ∉ Nv.image prevIdx := fun h => (Finset.mem_sdiff.mp ht).2 (Finset.mem_union_right _ h)
    have hbt_not_Nv : prevIdx t ∉ Nv := fun h => ht_not_Np (Finset.mem_image.mpr ⟨prevIdx t, h, nextIdx_prevIdx hℓ t⟩)
    have hct_not_Nv : nextIdx t ∉ Nv := fun h => ht_not_Nm (Finset.mem_image.mpr ⟨nextIdx t, h, prevIdx_nextIdx hℓ t⟩)
    have hbt_not_Nm : prevIdx t ∉ Nv.image prevIdx := fun h => by
      obtain ⟨c, hc, heq⟩ := Finset.mem_image.mp h; exact ht_not_Nv (prevIdx_injective hℓ heq ▸ hc)
    have hct_not_Np : nextIdx t ∉ Nv.image nextIdx := fun h => by
      obtain ⟨c, hc, heq⟩ := Finset.mem_image.mp h; exact ht_not_Nv (nextIdx_injective hℓ heq ▸ hc)
    have ha_t_mem : prevIdx (prevIdx t) ∈ Nv := by
      rcases Finset.mem_union.mp (hmem_t (prevIdx t) (prevIdx_ne_self hℓ t)) with h1 | h2
      · rcases Finset.mem_union.mp h1 with hN | hP
        · exact absurd hN hbt_not_Nv
        · obtain ⟨c, hc, heq⟩ := Finset.mem_image.mp hP
          rwa [show prevIdx (prevIdx t) = c by rw [← prevIdx_nextIdx hℓ c, heq]]
      · exact absurd h2 hbt_not_Nm
    have ha_t'_mem : nextIdx (nextIdx t) ∈ Nv := by
      rcases Finset.mem_union.mp (hmem_t (nextIdx t) (nextIdx_ne_self hℓ t)) with h1 | h2
      · rcases Finset.mem_union.mp h1 with hN | hP
        · exact absurd hN hct_not_Nv
        · exact absurd hP hct_not_Np
      · obtain ⟨c, hc, heq⟩ := Finset.mem_image.mp h2
        rwa [show nextIdx (nextIdx t) = c by rw [← nextIdx_prevIdx hℓ c, heq]]
    have hdu₁ : H.degree (C.f u₁) = d := hS_deg u₁ hu₁
    have hvu₁_ne : v ≠ C.f u₁ := fun h => hv (h ▸ C.mem_verts.mpr ⟨u₁, rfl⟩)
    have hvu₁ : ¬ H.Adj v (C.f u₁) := fun h => max_cycle_no_consec_nbr C hmax hv (prevIdx u₁) (Finset.mem_filter.mp hu₁).2.1 (by rwa [nextIdx_prevIdx hℓ])
    -- Helpers: contradicting degree `d` of any `C.f w` in `Nv⁺` or `Nv⁻` distinct from `u₁`!
    have hcontra_Np : ∀ a : Fin ℓ, a ∈ Nv → nextIdx a ≠ u₁ → H.degree (C.f (nextIdx a)) = d → False := fun a ha hne hdeg => by
      have hna : nextIdx a ∉ Nv := fun h => max_cycle_no_consec_nbr C hmax hv a (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp h).2
      have hsum := hsigma3 v (C.f u₁) (C.f (nextIdx a)) hvu₁_ne (fun h => hv (h ▸ C.mem_verts.mpr ⟨_, rfl⟩))
        (fun h => hne (C.inj h).symm) hvu₁ (fun h => hna (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        (hL4_next _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨prevIdx u₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu₁).2.1⟩, by rw [nextIdx_prevIdx hℓ]⟩)))
          _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩))))
      omega
    have hcontra_Nm : ∀ b : Fin ℓ, b ∈ Nv → prevIdx b ≠ u₁ → H.degree (C.f (prevIdx b)) = d → False := fun b hb hne hdeg => by
      have hpb : prevIdx b ∉ Nv := fun h => max_cycle_no_consec_nbr C hmax hv (prevIdx b) (Finset.mem_filter.mp h).2 (by rw [nextIdx_prevIdx hℓ]; exact (Finset.mem_filter.mp hb).2)
      have hsum := hsigma3 v (C.f u₁) (C.f (prevIdx b)) hvu₁_ne (fun h => hv (h ▸ C.mem_verts.mpr ⟨_, rfl⟩))
        (fun h => hne (C.inj h).symm) hvu₁ (fun h => hpb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        (hL4_prev _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨nextIdx u₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu₁).2.2⟩, by rw [prevIdx_nextIdx hℓ]⟩)))
          _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩))))
      omega
    -- Helper: any cross-edge `nextIdx a ~ prevIdx b` with `segStart ≠ segStart` closes Case B!
    have hclose_cross_B : ∀ a b : Fin ℓ, a ∈ Nv → b ∈ Nv →
        segStart Nv hNv_ne (nextIdx a) ≠ segStart Nv hNv_ne (prevIdx b) →
        H.Adj (C.f (nextIdx a)) (C.f (prevIdx b)) → False := fun a b ha hb hseg_ab hadj_ab => by
      have hna : nextIdx a ∉ Nv := fun h => max_cycle_no_consec_nbr C hmax hv a (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp h).2
      have hpb : prevIdx b ∉ Nv := fun h => max_cycle_no_consec_nbr C hmax hv (prevIdx b) (Finset.mem_filter.mp h).2 (by rw [nextIdx_prevIdx hℓ]; exact (Finset.mem_filter.mp hb).2)
      have hna_not_Nm : nextIdx a ∉ Nv.image prevIdx := fun h => by
        obtain ⟨c, hc, hce⟩ := Finset.mem_image.mp h
        exact hL4_prev _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c, hc, congrArg C.f hce⟩)))
          _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩))) hadj_ab
      have hpb_not_Np : prevIdx b ∉ Nv.image nextIdx := fun h => by
        obtain ⟨c, hc, hce⟩ := Finset.mem_image.mp h
        exact hL4_next _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)))
          _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c, hc, congrArg C.f hce⟩))) hadj_ab
      by_cases hat : a = prevIdx (prevIdx t)
      · have hbt_ne : b ≠ nextIdx (nextIdx t) := fun h => by
          apply hseg_ab
          rw [hat, segStart_nextIdx_of_mem hℓ Nv hNv_ne ha_t_mem (by rw [nextIdx_prevIdx hℓ]; exact hbt_not_Nv),
              h, prevIdx_nextIdx hℓ, ← segStart_prevIdx_of_not_mem hℓ Nv hNv_ne hct_not_Nv,
              prevIdx_nextIdx hℓ, ← segStart_prevIdx_of_not_mem hℓ Nv hNv_ne ht_not_Nv,
              ← segStart_prevIdx_of_not_mem hℓ Nv hNv_ne hbt_not_Nv,
              segStart_of_mem Nv hNv_ne ha_t_mem]
        have hppb_ne_t : prevIdx (prevIdx b) ≠ t := fun h => hbt_ne (by
          rw [← nextIdx_prevIdx hℓ b, ← nextIdx_prevIdx hℓ (prevIdx b), h])
        have hppb : prevIdx (prevIdx b) ∉ Nv := fun h =>
          hpb_not_Np (Finset.mem_image.mpr ⟨prevIdx (prevIdx b), h, nextIdx_prevIdx hℓ _⟩)
        have hppb_not_Nm : prevIdx (prevIdx b) ∉ Nv.image prevIdx := fun h => by
          obtain ⟨c, hc, heq⟩ := Finset.mem_image.mp h; exact hpb (prevIdx_injective hℓ heq ▸ hc)
        have hb'_mem : prevIdx (prevIdx (prevIdx b)) ∈ Nv := by
          rcases Finset.mem_union.mp (hmem_t (prevIdx (prevIdx b)) hppb_ne_t) with h1 | h2
          · rcases Finset.mem_union.mp h1 with hN | hP
            · exact absurd hN hppb
            · obtain ⟨c, hc, heq⟩ := Finset.mem_image.mp hP
              rwa [show prevIdx (prevIdx (prevIdx b)) = c by rw [← prevIdx_nextIdx hℓ c, heq]]
          · exact absurd h2 hppb_not_Nm
        have hab' : a ≠ prevIdx (prevIdx (prevIdx b)) := fun h => by
          apply hseg_ab
          rw [segStart_nextIdx_of_mem hℓ Nv hNv_ne ha hna,
              ← segStart_prevIdx_of_not_mem hℓ Nv hNv_ne hpb,
              ← nextIdx_prevIdx hℓ (prevIdx (prevIdx b)),
              segStart_nextIdx_of_mem hℓ Nv hNv_ne hb'_mem (by rwa [nextIdx_prevIdx hℓ]), h]
        have hdu_b : H.degree (C.f (prevIdx (prevIdx b))) = d :=
          hdeg_ub a b ha hb hadj_ab hb'_mem hpb hppb hab'
        have hub_ne_u1 : nextIdx (prevIdx (prevIdx (prevIdx b))) ≠ u₁ := fun h => by
          rw [nextIdx_prevIdx hℓ] at h
          exact hpb (by rw [← nextIdx_prevIdx hℓ (prevIdx b), h]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu₁).2.2⟩)
        exact hcontra_Np (prevIdx (prevIdx (prevIdx b))) hb'_mem hub_ne_u1 (by rwa [nextIdx_prevIdx hℓ])
      · have hnna_ne_t : nextIdx (nextIdx a) ≠ t := fun h => hat (by
          rw [← prevIdx_nextIdx hℓ a, ← prevIdx_nextIdx hℓ (nextIdx a), h])
        have hnna : nextIdx (nextIdx a) ∉ Nv := fun h =>
          hna_not_Nm (Finset.mem_image.mpr ⟨nextIdx (nextIdx a), h, prevIdx_nextIdx hℓ _⟩)
        have hnna_not_Np : nextIdx (nextIdx a) ∉ Nv.image nextIdx := fun h => by
          obtain ⟨c, hc, heq⟩ := Finset.mem_image.mp h; exact hna (nextIdx_injective hℓ heq ▸ hc)
        have hv2_mem : nextIdx (nextIdx (nextIdx a)) ∈ Nv := by
          rcases Finset.mem_union.mp (hmem_t (nextIdx (nextIdx a)) hnna_ne_t) with h1 | h2
          · rcases Finset.mem_union.mp h1 with hN | hP
            · exact absurd hN hnna
            · exact absurd hP hnna_not_Np
          · obtain ⟨c, hc, heq⟩ := Finset.mem_image.mp h2
            rwa [show nextIdx (nextIdx (nextIdx a)) = c by rw [← nextIdx_prevIdx hℓ c, heq]]
        have hbv2 : b ≠ nextIdx (nextIdx (nextIdx a)) := fun h => by
          apply hseg_ab
          rw [segStart_nextIdx_of_mem hℓ Nv hNv_ne ha hna, h, prevIdx_nextIdx hℓ,
              segStart_nextIdx_of_not_mem hℓ Nv hNv_ne hnna, segStart_nextIdx_of_mem hℓ Nv hNv_ne ha hna]
        have hdw_a : H.degree (C.f (nextIdx (nextIdx a))) = d :=
          hdeg_wa a b ha hb hadj_ab hv2_mem hna hnna hbv2
        have hwa_ne_u1 : prevIdx (nextIdx (nextIdx (nextIdx a))) ≠ u₁ := fun h => by
          rw [prevIdx_nextIdx hℓ] at h
          exact hna (by rw [← prevIdx_nextIdx hℓ (nextIdx a), h]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu₁).2.1⟩)
        exact hcontra_Nm (nextIdx (nextIdx (nextIdx a))) hv2_mem hwa_ne_u1 (by rwa [prevIdx_nextIdx hℓ])
    -- Split Case B on `H.Adj (C.f (prevIdx t)) (C.f (nextIdx t))`!
    by_cases hbtct : H.Adj (C.f (prevIdx t)) (C.f (nextIdx t))
    · -- Subcase B2: `b_t ~ c_t` ⇒ `¬ (u₁ ~ t)` by `hoa_lemma4_indep`, so `htough_Nv` gives a cross-edge!
      have hu1t : ¬ H.Adj (C.f u₁) (C.f t) := fun hadj =>
        hL4_next (C.f (prevIdx t))
          (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨prevIdx (prevIdx t), ha_t_mem, by rw [nextIdx_prevIdx hℓ]⟩)))
          (C.f (nextIdx t))
          (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₁, hu₁, hadj⟩, rfl⟩))
          hbtct
      obtain ⟨p, q, hpN, hqN, hseg_ne, hpq⟩ := htough_Nv
      have hclose_t_edge : ∀ k : Fin ℓ, k ∉ Nv → k ≠ t →
          segStart Nv hNv_ne t ≠ segStart Nv hNv_ne k → H.Adj (C.f t) (C.f k) → False := fun k hkN hkt hsegtk htk => by
        have hkpm : k ∈ Nv.image nextIdx ∨ k ∈ Nv.image prevIdx := by
          rcases Finset.mem_union.mp (hmem_t k hkt) with h1 | h2
          · rcases Finset.mem_union.mp h1 with hN | hP
            · exact absurd hN hkN
            · exact Or.inl hP
          · exact Or.inr h2
        have hseg_t : segStart Nv hNv_ne t = prevIdx (prevIdx t) := by
          rw [← segStart_prevIdx_of_not_mem hℓ Nv hNv_ne ht_not_Nv,
              ← segStart_prevIdx_of_not_mem hℓ Nv hNv_ne hbt_not_Nv,
              segStart_of_mem Nv hNv_ne ha_t_mem]
        rcases hkpm with hkP | hkM
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hkP
          have hna : nextIdx a ∉ Nv := hkN
          have ha_ne_at : a ≠ prevIdx (prevIdx t) := fun h =>
            hsegtk (by rw [hseg_t, segStart_nextIdx_of_mem hℓ Nv hNv_ne ha hna, h])
          have hdbt : cycDist t (prevIdx t) = ℓ - 1 := cycDist_prevIdx_self hℓ t
          have hdat : cycDist t (prevIdx (prevIdx t)) = ℓ - 2 := by
            rw [cycDist_prevIdx_eq hℓ t (prevIdx t) (prevIdx_ne_self hℓ t).symm, hdbt]; omega
          have ha_ne_t : a ≠ t := fun h => ht_not_Nv (h ▸ ha)
          have ha_ne_ct : a ≠ nextIdx t := fun h => hct_not_Nv (h ▸ ha)
          have ha_ne_bt : a ≠ prevIdx t := fun h => hbt_not_Nv (h ▸ ha)
          have hda_pos : 2 ≤ cycDist t a := by
            have h1 : cycDist t a ≠ 0 := fun h => ha_ne_t ((cycDist_eq_zero_iff t a).mp h).symm
            have h2 : cycDist t a ≠ 1 := fun h => by
              have hct1 : cycDist t (nextIdx t) = 1 := by
                have := cycDist_nextIdx_right hℓ t t (nextIdx_ne_self hℓ t); rwa [cycDist_self] at this
              have e1 := add_cycDist_mod t a; have e2 := add_cycDist_mod t (nextIdx t)
              rw [h, ← hct1] at e1; exact ha_ne_ct (Fin.ext (e1.symm.trans e2))
            omega
          have hda_le : cycDist t a ≤ ℓ - 4 := by
            have hlt := cycDist_lt (by omega : 0 < ℓ) t a
            have hna_ne_at : nextIdx a ≠ prevIdx (prevIdx t) := fun h =>
              max_cycle_no_consec_nbr C hmax hv a (Finset.mem_filter.mp ha).2 (h ▸ (Finset.mem_filter.mp ha_t_mem).2)
            have h1 : cycDist t a ≠ ℓ - 1 := fun h => by
              have e1 := add_cycDist_mod t a; have e2 := add_cycDist_mod t (prevIdx t)
              rw [h, ← hdbt] at e1; exact ha_ne_bt (Fin.ext (e1.symm.trans e2))
            have h2 : cycDist t a ≠ ℓ - 2 := fun h => by
              have e1 := add_cycDist_mod t a; have e2 := add_cycDist_mod t (prevIdx (prevIdx t))
              rw [h, ← hdat] at e1; exact ha_ne_at (Fin.ext (e1.symm.trans e2))
            have h3 : cycDist t a ≠ ℓ - 3 := fun h => by
              have hd_na := cycDist_nextIdx_right hℓ t a (fun h' => hkt h')
              have e1 := add_cycDist_mod t (nextIdx a); have e2 := add_cycDist_mod t (prevIdx (prevIdx t))
              rw [hd_na, h, show ℓ - 3 + 1 = ℓ - 2 by omega, ← hdat] at e1; exact hna_ne_at (Fin.ext (e1.symm.trans e2))
            omega
          have hdua : cycDist t (nextIdx a) = cycDist t a + 1 := cycDist_nextIdx_right hℓ t a (fun h => hkt h)
          obtain ⟨C', hnot⟩ := splice_ell_avoid_bt C hv (Finset.mem_filter.mp ha).2
            (Finset.mem_filter.mp ha_t_mem).2 htk (by omega) ⟨hda_pos, hdua, by omega, hdat, hdbt⟩
          have hdbt_deg : H.degree (C.f (prevIdx t)) = d := hall_deg_eq C' _ hnot
          have hbt_ne_u1 : nextIdx (prevIdx (prevIdx t)) ≠ u₁ := fun h => by
            rw [nextIdx_prevIdx hℓ] at h
            exact ht_not_Nv (by rw [← nextIdx_prevIdx hℓ t, h]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu₁).2.2⟩)
          exact hcontra_Np (prevIdx (prevIdx t)) ha_t_mem hbt_ne_u1 (by rwa [nextIdx_prevIdx hℓ])
        · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hkM
          -- Mirror on `C.reverse`: `revIdx t` has `prevIdx (prevIdx (revIdx t)) = revIdx (nextIdx (nextIdx t))`
          let Cr := C.reverse
          have hvr : v ∉ Cr.verts := by rwa [CycleVec.reverse_verts]
          have htr_at : H.Adj v (Cr.f (prevIdx (prevIdx (revIdx t)))) := by
            rw [← revIdx_nextIdx hℓ, ← revIdx_nextIdx hℓ]
            show H.Adj v (C.f (revIdx (revIdx _))); rw [revIdx_involutive]
            exact (Finset.mem_filter.mp ha_t'_mem).2
          have hrb : H.Adj v (Cr.f (revIdx b)) := by
            show H.Adj v (C.f (revIdx (revIdx b))); rw [revIdx_involutive]; exact (Finset.mem_filter.mp hb).2
          have htr_adj : H.Adj (Cr.f (revIdx t)) (Cr.f (nextIdx (revIdx b))) := by
            rw [← revIdx_prevIdx hℓ]
            show H.Adj (C.f (revIdx (revIdx t))) (C.f (revIdx (revIdx (prevIdx b))))
            rw [revIdx_involutive, revIdx_involutive]; exact htk
          have hb_ne_at' : b ≠ nextIdx (nextIdx t) := fun h => by
            apply hsegtk
            rw [hseg_t, h, prevIdx_nextIdx hℓ, ← segStart_prevIdx_of_not_mem hℓ Nv hNv_ne hct_not_Nv,
                prevIdx_nextIdx hℓ, ← segStart_prevIdx_of_not_mem hℓ Nv hNv_ne ht_not_Nv,
                ← segStart_prevIdx_of_not_mem hℓ Nv hNv_ne hbt_not_Nv, segStart_of_mem Nv hNv_ne ha_t_mem]
          have h1 : cycDist (revIdx t) (prevIdx (revIdx t)) = ℓ - 1 := cycDist_prevIdx_self hℓ (revIdx t)
          have h2 : cycDist (revIdx t) (prevIdx (prevIdx (revIdx t))) = ℓ - 2 := by
            rw [cycDist_prevIdx_eq hℓ (revIdx t) (prevIdx (revIdx t)) (prevIdx_ne_self hℓ _).symm, h1]; omega
          have hrb_ne_rt : revIdx b ≠ revIdx t := fun h => ht_not_Nv (revIdx_injective h ▸ hb)
          have hrb_ne_nrt : revIdx b ≠ nextIdx (revIdx t) := fun h => by
            rw [← revIdx_prevIdx hℓ] at h; exact hbt_not_Nv (revIdx_injective h ▸ hb)
          have hrb_ne_prt : revIdx b ≠ prevIdx (revIdx t) := fun h => by
            rw [← revIdx_nextIdx hℓ] at h; exact hct_not_Nv (revIdx_injective h ▸ hb)
          have hrb_ne_pprt : revIdx b ≠ prevIdx (prevIdx (revIdx t)) := fun h => by
            rw [← revIdx_nextIdx hℓ, ← revIdx_nextIdx hℓ] at h; exact hb_ne_at' (revIdx_injective h)
          have hnrb_ne_pprt : nextIdx (revIdx b) ≠ prevIdx (prevIdx (revIdx t)) := fun h => by
            rw [← revIdx_prevIdx hℓ, ← revIdx_nextIdx hℓ, ← revIdx_nextIdx hℓ] at h
            have hpb_eq : prevIdx b = nextIdx (nextIdx t) := revIdx_injective h
            exact max_cycle_no_consec_nbr C hmax hv (prevIdx b) (hpb_eq ▸ (Finset.mem_filter.mp ha_t'_mem).2)
              (by rw [nextIdx_prevIdx hℓ]; exact (Finset.mem_filter.mp hb).2)
          have hdnrb : cycDist (revIdx t) (nextIdx (revIdx b)) = cycDist (revIdx t) (revIdx b) + 1 :=
            cycDist_nextIdx_right hℓ (revIdx t) (revIdx b) (fun h => by
              rw [← revIdx_prevIdx hℓ] at h; exact hkt (revIdx_injective h))
          have hdb_pos : 2 ≤ cycDist (revIdx t) (revIdx b) := by
            have hd0 : cycDist (revIdx t) (revIdx b) ≠ 0 := fun h => hrb_ne_rt ((cycDist_eq_zero_iff _ _).mp h).symm
            have hd1 : cycDist (revIdx t) (revIdx b) ≠ 1 := fun h => by
              have hc1 : cycDist (revIdx t) (nextIdx (revIdx t)) = 1 := by
                have := cycDist_nextIdx_right hℓ (revIdx t) (revIdx t) (nextIdx_ne_self hℓ _); rwa [cycDist_self] at this
              have e1 := add_cycDist_mod (revIdx t) (revIdx b); have e2 := add_cycDist_mod (revIdx t) (nextIdx (revIdx t))
              rw [h, ← hc1] at e1; exact hrb_ne_nrt (Fin.ext (e1.symm.trans e2))
            omega
          have hdb_le : cycDist (revIdx t) (revIdx b) ≤ ℓ - 4 := by
            have hlt := cycDist_lt (by omega : 0 < ℓ) (revIdx t) (revIdx b)
            have hd1 : cycDist (revIdx t) (revIdx b) ≠ ℓ - 1 := fun h => by
              have e1 := add_cycDist_mod (revIdx t) (revIdx b); have e2 := add_cycDist_mod (revIdx t) (prevIdx (revIdx t))
              rw [h, ← h1] at e1; exact hrb_ne_prt (Fin.ext (e1.symm.trans e2))
            have hd2 : cycDist (revIdx t) (revIdx b) ≠ ℓ - 2 := fun h => by
              have e1 := add_cycDist_mod (revIdx t) (revIdx b); have e2 := add_cycDist_mod (revIdx t) (prevIdx (prevIdx (revIdx t)))
              rw [h, ← h2] at e1; exact hrb_ne_pprt (Fin.ext (e1.symm.trans e2))
            have hd3 : cycDist (revIdx t) (revIdx b) ≠ ℓ - 3 := fun h => by
              have e1 := add_cycDist_mod (revIdx t) (nextIdx (revIdx b)); have e2 := add_cycDist_mod (revIdx t) (prevIdx (prevIdx (revIdx t)))
              rw [hdnrb, h, show ℓ - 3 + 1 = ℓ - 2 by omega, ← h2] at e1; exact hnrb_ne_pprt (Fin.ext (e1.symm.trans e2))
            omega
          obtain ⟨C', hnot⟩ := splice_ell_avoid_bt Cr hvr hrb htr_at htr_adj (by omega) ⟨hdb_pos, hdnrb, by omega, h2, h1⟩
          have hfeq : Cr.f (prevIdx (revIdx t)) = C.f (nextIdx t) := by
            rw [← revIdx_nextIdx hℓ]; show C.f (revIdx (revIdx _)) = _; rw [revIdx_involutive]
          rw [hfeq] at hnot
          have hdct_deg : H.degree (C.f (nextIdx t)) = d := hall_deg_eq C' _ hnot
          have hct_ne_u1 : prevIdx (nextIdx (nextIdx t)) ≠ u₁ := fun h => by
            rw [prevIdx_nextIdx hℓ] at h
            exact ht_not_Nv (by rw [← prevIdx_nextIdx hℓ t, h]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu₁).2.1⟩)
          exact hcontra_Nm (nextIdx (nextIdx t)) ha_t'_mem hct_ne_u1 (by rwa [prevIdx_nextIdx hℓ])
      by_cases hpt : p = t
      · exact hclose_t_edge q hqN (fun h => hseg_ne (by rw [hpt, h])) (hpt ▸ hseg_ne) (hpt ▸ hpq)
      · by_cases hqt : q = t
        · exact hclose_t_edge p hpN hpt (hqt ▸ hseg_ne.symm) (hqt ▸ hpq.symm)
        · have hpm : ∀ k : Fin ℓ, k ∉ Nv → k ≠ t → k ∈ Nv.image nextIdx ∨ k ∈ Nv.image prevIdx := fun k hk hkt => by
            rcases Finset.mem_union.mp (hmem_t k hkt) with h1 | h2
            · rcases Finset.mem_union.mp h1 with hN | hP
              · exact absurd hN hk
              · exact Or.inl hP
            · exact Or.inr h2
          rcases hpm p hpN hpt with hpp | hpm' <;> rcases hpm q hqN hqt with hqp | hqm'
          · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hpp; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hqp
            exact hL4_next _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)))
              _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩))) hpq
          · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hpp; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hqm'
            exact hclose_cross_B a b ha hb hseg_ne hpq
          · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hpm'; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hqp
            exact hclose_cross_B a b ha hb hseg_ne.symm hpq.symm
          · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hpm'; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hqm'
            exact hL4_prev _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)))
              _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩))) hpq
    · -- Subcase B1: `¬ (b_t ~ c_t)` ⇒ delete `S' = insert (C.f t) (Nv.image C.f)` (size `d + 1`),
      -- partition complement into `d + 2` pieces (`{v}`, `{C.f (nextIdx t)}`, and `d` segments) ⇒ cross-edge!
      let S' : Finset W := insert (C.f t) (Nv.image C.f)
      have ht_not_img : C.f t ∉ Nv.image C.f := fun h => by
        obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp h; exact ht_not_Nv (C.inj heq ▸ ha)
      have hS'_card : S'.card = Nv.card + 1 := by
        dsimp only [S']; rw [Finset.card_insert_of_notMem ht_not_img, Finset.card_image_of_injective _ C.inj]
      have eNv : Nv ≃ Fin Nv.card := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])
      let f' : {w : W // w ∉ S'} → Fin (S'.card + 1) := fun x =>
        Fin.cast (by omega : Nv.card + 2 = S'.card + 1) (
          if hxC : x.1 ∈ C.verts then
            let k := Classical.choose (C.mem_verts.mp hxC)
            if k = nextIdx t then 1
            else (eNv ⟨segStart Nv hNv_ne k, segStart_mem Nv hNv_ne k⟩).succ.succ
          else 0)
      have hsurj' : Function.Surjective f' := fun c => by
        let c0 : Fin (Nv.card + 2) := Fin.cast (by omega) c
        suffices ∃ x : {w : W // w ∉ S'},
            (if hxC : x.1 ∈ C.verts then
              let k := Classical.choose (C.mem_verts.mp hxC)
              if k = nextIdx t then (1 : Fin (Nv.card + 2))
              else (eNv ⟨segStart Nv hNv_ne k, segStart_mem Nv hNv_ne k⟩).succ.succ
            else 0) = c0 by
          obtain ⟨x, hx⟩ := this; exact ⟨x, by dsimp only [f']; rw [hx]; exact Fin.ext (by simp [c0])⟩
        refine Fin.cases ?_ (fun c1 => Fin.cases ?_ ?_ c1) c0
        · have hvS' : v ∉ S' := fun h => by
            rcases Finset.mem_insert.mp h with rfl | h2
            · exact hv (C.mem_verts.mpr ⟨t, rfl⟩)
            · obtain ⟨a, _, hae⟩ := Finset.mem_image.mp h2; exact hv (hae ▸ C.mem_verts.mpr ⟨a, rfl⟩)
          exact ⟨⟨v, hvS'⟩, by rw [dif_neg hv]⟩
        · have hctS' : C.f (nextIdx t) ∉ S' := fun h => by
            rcases Finset.mem_insert.mp h with heq | h2
            · exact nextIdx_ne_self hℓ t (C.inj heq)
            · obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp h2; exact hct_not_Nv (C.inj hae ▸ ha)
          have hmemC : C.f (nextIdx t) ∈ C.verts := C.mem_verts.mpr ⟨nextIdx t, rfl⟩
          refine ⟨⟨C.f (nextIdx t), hctS'⟩, ?_⟩
          rw [dif_pos hmemC]
          have hk : Classical.choose (C.mem_verts.mp hmemC) = nextIdx t := C.inj (Classical.choose_spec (C.mem_verts.mp hmemC))
          simp [hk]
        · intro r
          let a := (eNv.symm r).1; have ha := (eNv.symm r).2
          have hna : nextIdx a ∉ Nv := fun h => max_cycle_no_consec_nbr C hmax hv a (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp h).2
          have hna_ne_t : nextIdx a ≠ t := fun h => ht_not_Np (Finset.mem_image.mpr ⟨a, ha, h⟩)
          have hna_ne_ct : nextIdx a ≠ nextIdx t := fun h => ht_not_Nv (nextIdx_injective hℓ h ▸ ha)
          have hnaS' : C.f (nextIdx a) ∉ S' := fun h => by
            rcases Finset.mem_insert.mp h with heq | h2
            · exact hna_ne_t (C.inj heq)
            · obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp h2; exact hna (C.inj hbe ▸ hb)
          have hmemC : C.f (nextIdx a) ∈ C.verts := C.mem_verts.mpr ⟨nextIdx a, rfl⟩
          refine ⟨⟨C.f (nextIdx a), hnaS'⟩, ?_⟩
          rw [dif_pos hmemC]
          have hk : Classical.choose (C.mem_verts.mp hmemC) = nextIdx a := C.inj (Classical.choose_spec (C.mem_verts.mp hmemC))
          simp only [hk, hna_ne_ct, ↓reduceIte]
          have hseg : segStart Nv hNv_ne (nextIdx a) = a := segStart_nextIdx_of_mem hℓ Nv hNv_ne ha hna
          exact congrArg (fun z : Fin Nv.card => z.succ.succ)
            (by calc eNv ⟨segStart Nv hNv_ne (nextIdx a), _⟩ = eNv (eNv.symm r) := congrArg eNv (Subtype.ext hseg)
              _ = r := eNv.apply_symm_apply r)
      obtain ⟨x, y, hxy, hfne⟩ := htough S' ⟨C.f t, Finset.mem_insert_self _ _⟩ f' hsurj'
      have hno_v : ∀ a b : {w : W // w ∉ S'}, a.1 = v → ¬ H.Adj a.1 b.1 := fun a b hav hadj => by
        rw [hav] at hadj
        obtain ⟨k, hk⟩ := C.mem_verts.mp (hall_on_C b.1 (fun h => H.loopless.irrefl v (h ▸ hadj)))
        exact b.2 (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk ▸ hadj⟩, hk⟩))
      have hxC : x.1 ∈ C.verts := hall_on_C x.1 (fun h => hno_v x y h hxy)
      have hyC : y.1 ∈ C.verts := hall_on_C y.1 (fun h => hno_v y x h hxy.symm)
      obtain ⟨p, hp⟩ := C.mem_verts.mp hxC; obtain ⟨q, hq⟩ := C.mem_verts.mp hyC
      have hpN : p ∉ Nv := fun h => x.2 (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨p, h, hp⟩))
      have hqN : q ∉ Nv := fun h => y.2 (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨q, h, hq⟩))
      have hpt : p ≠ t := fun h => x.2 (by rw [← hp, h]; exact Finset.mem_insert_self _ _)
      have hqt : q ≠ t := fun h => y.2 (by rw [← hq, h]; exact Finset.mem_insert_self _ _)
      have hpq : H.Adj (C.f p) (C.f q) := hp ▸ hq ▸ hxy
      have hkp : Classical.choose (C.mem_verts.mp hxC) = p := C.inj ((Classical.choose_spec (C.mem_verts.mp hxC)).trans hp.symm)
      have hkq : Classical.choose (C.mem_verts.mp hyC) = q := C.inj ((Classical.choose_spec (C.mem_verts.mp hyC)).trans hq.symm)
      have hpm : ∀ k : Fin ℓ, k ∉ Nv → k ≠ t → k ∈ Nv.image nextIdx ∨ k ∈ Nv.image prevIdx := fun k hk hkt => by
        rcases Finset.mem_union.mp (hmem_t k hkt) with h1 | h2
        · rcases Finset.mem_union.mp h1 with hN | hP
          · exact absurd hN hk
          · exact Or.inl hP
        · exact Or.inr h2
      have hseg_of_ne : ∀ a b : Fin ℓ, a ∈ Nv → b ∈ Nv →
          (nextIdx a = p ∧ prevIdx b = q ∨ nextIdx a = q ∧ prevIdx b = p) →
          H.Adj (C.f (nextIdx a)) (C.f (prevIdx b)) → False := fun a b ha hb hpair hadj => by
        have hseg_ne' : segStart Nv hNv_ne (nextIdx a) ≠ segStart Nv hNv_ne (prevIdx b) := by
          intro hseq
          have hnot_btct : ¬ (nextIdx a = prevIdx t ∧ prevIdx b = nextIdx t) := fun ⟨h1, h2⟩ =>
            hbtct (h1 ▸ h2 ▸ hadj)
          have hna_ne_ct : nextIdx a ≠ nextIdx t := fun h => ht_not_Nv (nextIdx_injective hℓ h ▸ ha)
          have hpb_ne_ct : prevIdx b ≠ nextIdx t := fun h => by
            apply hnot_btct; refine ⟨?_, h⟩
            have hna : nextIdx a ∉ Nv := fun hn => max_cycle_no_consec_nbr C hmax hv a (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hn).2
            rw [segStart_nextIdx_of_mem hℓ Nv hNv_ne ha hna, h,
                ← segStart_prevIdx_of_not_mem hℓ Nv hNv_ne hct_not_Nv,
                prevIdx_nextIdx hℓ,
                ← segStart_prevIdx_of_not_mem hℓ Nv hNv_ne ht_not_Nv,
                ← segStart_prevIdx_of_not_mem hℓ Nv hNv_ne hbt_not_Nv,
                segStart_of_mem Nv hNv_ne ha_t_mem] at hseq
            rw [hseq, nextIdx_prevIdx hℓ]
          apply hfne; dsimp only [f']; congr 1; rw [dif_pos hxC, dif_pos hyC]
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp only [hkp, hkq, hna_ne_ct, hpb_ne_ct, ↓reduceIte, hseq]
          · simp only [hkp, hkq, hna_ne_ct, hpb_ne_ct, ↓reduceIte, hseq]
        exact hclose_cross_B a b ha hb hseg_ne' hadj
      rcases hpm p hpN hpt with hpp | hpm' <;> rcases hpm q hqN hqt with hqp | hqm'
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hpp; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hqp
        exact hL4_next _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)))
          _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩))) hpq
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hpp; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hqm'
        exact hseg_of_ne a b ha hb (Or.inl ⟨rfl, rfl⟩) hpq
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hpm'; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hqp
        exact hseg_of_ne a b ha hb (Or.inr ⟨rfl, rfl⟩) hpq.symm
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hpm'; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hqm'
        exact hL4_prev _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)))
          _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩))) hpq

end R39Sigma3Window

section R39Surgery

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma isOneTough_of_subgraph {W : Type*} [Fintype W]
    (G₁ G₂ : SimpleGraph W) (hsub : ∀ u v : W, G₁.Adj u v → G₂.Adj u v)
    (htough : IsOneTough G₁) : IsOneTough G₂ := by
  intro S hSne f hsurj
  obtain ⟨u, v, huv, hne⟩ := htough S hSne f hsurj
  exact ⟨u, v, hsub u.1 v.1 huv, hne⟩

/-- Adding edges above `G' = G - z` (preserving `IsOneTough` and `σ₃ ≥ 3s - 2`) with no Hamiltonian
cycle in `H` produces a valid `(W, S_W)` window in `G` with `5 ≤ W.card` and `2*S_W.card + 4 ≤ 3s - 1`. -/
theorem delZ_s_sub1_window_of_supergraph [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) {s : ℕ} (hs7 : 7 ≤ s)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hn : Fintype.card V = 3 * s - 1)
    (htough : IsOneTough (G.induce {v : V | v ≠ z}))
    (H : SimpleGraph ({v : V | v ≠ z} : Set V)) [DecidableRel H.Adj]
    (hsub : ∀ u v : ({v : V | v ≠ z} : Set V), (G.induce {v : V | v ≠ z}).Adj u v → H.Adj u v)
    (hnoHam : IsEmpty (CycleVec H (Fintype.card ({v : V | v ≠ z} : Set V))))
    (hsigma3 : ∀ x y w : ({v : V | v ≠ z} : Set V), x ≠ y → x ≠ w → y ≠ w →
      ¬ H.Adj x y → ¬ H.Adj x w → ¬ H.Adj y w →
      3 * s - 2 ≤ H.degree x + H.degree y + H.degree w) :
    ∃ W S_W : Finset V,
      W.Nonempty ∧ Disjoint W S_W ∧ z ∉ W ∧ z ∉ S_W ∧
      (∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W) ∧
      5 ≤ W.card ∧
      2 * S_W.card + 4 ≤ 3 * s - 1 := by
  classical
  let G' := G.induce {v : V | v ≠ z}
  have hcardV' : Fintype.card ({v : V | v ≠ z} : Set V) = 3 * s - 2 := by
    rw [Fintype.card_of_subtype (Finset.univ.erase z) (by simp),
        Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]; omega
  haveI : Nonempty ({v : V | v ≠ z} : Set V) := Fintype.card_pos_iff.mp (by omega)
  have htoughH : IsOneTough H := isOneTough_of_subgraph G' H hsub htough
  have hminH : ∀ v : ({v : V | v ≠ z} : Set V), s - 1 ≤ H.degree v := fun v => by
    have hG' : s - 1 ≤ G'.degree v := delZ_degree_ge G z hrest v
    rw [← G'.card_neighborFinset_eq_degree] at hG'
    rw [← H.card_neighborFinset_eq_degree]
    have hns : G'.neighborFinset v ⊆ H.neighborFinset v := fun w hw => by
      rw [H.mem_neighborFinset]; exact hsub v w ((G'.mem_neighborFinset v w).mp hw)
    exact hG'.trans (Finset.card_le_card hns)
  have hcyc3 : ∃ ℓ : ℕ, 3 ≤ ℓ ∧ Nonempty (CycleVec H ℓ) :=
    exists_cycle_of_minDeg_ge2 H (fun v => by have := hminH v; omega)
  obtain ⟨ℓ, C₀, hmax⟩ := exists_max_cycleVec H hcyc3
  have hℓ_le : ℓ ≤ Fintype.card ({v : V | v ≠ z} : Set V) := by
    have hc := Finset.card_le_card (Finset.subset_univ C₀.verts)
    rwa [C₀.card_verts, Finset.card_univ] at hc
  have hℓ_lt : ℓ < Fintype.card ({v : V | v ≠ z} : Set V) := by
    by_contra hge
    have hℓ_eq : ℓ = Fintype.card ({v : V | v ≠ z} : Set V) := by omega
    exact hnoHam.false (hℓ_eq ▸ C₀)
  have hσ3_ge : Fintype.card ({v : V | v ≠ z} : Set V) ≤ 3 * s - 2 := by omega
  have hσ3_ub : 3 * s - 2 ≤ 3 * (s - 1) + 1 := by omega
  have hdom_all : ∀ C : CycleVec H ℓ, ∀ x ∉ C.verts, ∀ y ∉ C.verts, ¬ H.Adj x y := fun C x hx y hy =>
    bmsv_theorem5 H htoughH (fun a b c h1 h2 h3 h4 h5 h6 => hσ3_ge.trans (hsigma3 a b c h1 h2 h3 h4 h5 h6))
      C hmax x y hx hy
  have hseed : ∃ (C : CycleVec H ℓ) (v : ({v : V | v ≠ z} : Set V)),
      v ∉ C.verts ∧ 3 * s - 2 ≤ 3 * H.degree v :=
    exists_hoa_seed_of_sigma3_le_3d1_pub H htoughH (d := s - 1) (by omega) hminH C₀ hmax hdom_all
      hℓ_lt hσ3_ge hσ3_ub hsigma3
  obtain ⟨I, hI_indep, hI_card, hNI_card⟩ :=
    hoa_theorem1 H htoughH hmax hdom_all hℓ_lt hσ3_ge hsigma3 hseed
  let N_I : Finset ({v : V | v ≠ z} : Set V) :=
    Finset.univ.filter (fun w : ({v : V | v ≠ z} : Set V) => ∃ x ∈ I, H.Adj x w)
  let W : Finset V := I.image Subtype.val
  let S_W : Finset V := N_I.image Subtype.val
  have hW_card : W.card = I.card := Finset.card_image_of_injective I Subtype.val_injective
  have hSW_card : S_W.card = N_I.card := Finset.card_image_of_injective N_I Subtype.val_injective
  refine ⟨W, S_W, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.card_pos.mp (by omega)
  · rw [Finset.disjoint_left]; intro x hxW hxSW
    obtain ⟨a, haI, rfl⟩ := Finset.mem_image.mp hxW
    obtain ⟨b, hbN, hba⟩ := Finset.mem_image.mp hxSW
    have hab : b = a := Subtype.ext hba; subst hab
    obtain ⟨y, hyI, hyb⟩ := (Finset.mem_filter.mp hbN).2
    exact hI_indep y hyI b haI hyb
  · intro hz; obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hz; exact a.2 ha
  · intro hz; obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hz; exact a.2 ha
  · intro w hwW u hu
    obtain ⟨a, haI, rfl⟩ := Finset.mem_image.mp hwW
    obtain ⟨huz, huN⟩ := Finset.mem_erase.mp hu
    have hG'adj : G'.Adj a ⟨u, huz⟩ := (G.mem_neighborFinset a.1 u).mp huN
    exact Finset.mem_image.mpr ⟨⟨u, huz⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, haI, hsub a ⟨u, huz⟩ hG'adj⟩, rfl⟩
  · omega
  · have h1 : N_I.card = (Finset.univ.filter (fun w : ({v : V | v ≠ z} : Set V) => ∃ x ∈ I, H.Adj x w)).card := rfl
    omega

/-- Adding up to two non-edges `{a₁, b₁}` and `{a₂, b₂}` inside `N_G(z)` to `G - z`:
a Hamiltonian cycle of `Gstar` implies `IsTraceable G`. -/
theorem isTraceable_of_hamCycle_delZ_addTwoEdges [Nontrivial V] (G : SimpleGraph V) (hConn : G.Connected)
    (z a₁ b₁ a₂ b₂ : V) (hza₁ : G.Adj z a₁) (hzb₁ : G.Adj z b₁)
    (hza₂ : G.Adj z a₂) (hzb₂ : G.Adj z b₂) (ha₁b₁ : a₁ ≠ b₁) (ha₂b₂ : a₂ ≠ b₂)
    (Gstar : SimpleGraph ({v : V | v ≠ z} : Set V))
    (hGstar : ∀ u v : ({v : V | v ≠ z} : Set V), Gstar.Adj u v →
      G.Adj u.1 v.1 ∨ (u.1 = a₁ ∧ v.1 = b₁) ∨ (u.1 = b₁ ∧ v.1 = a₁) ∨
        (u.1 = a₂ ∧ v.1 = b₂) ∨ (u.1 = b₂ ∧ v.1 = a₂))
    (C : CycleVec Gstar (Fintype.card ({v : V | v ≠ z} : Set V))) :
    IsTraceable G := by
  classical
  set m := Fintype.card ({v : V | v ≠ z} : Set V)
  have hm_eq : m = Fintype.card V - 1 := by
    dsimp [m]
    rw [Fintype.card_of_subtype (Finset.univ.erase z) (by simp),
        Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]
  have hm3 : 3 ≤ m := C.hm
  have hmod2 : ∀ i j : Fin m, j = nextIdx i → nextIdx j = i → False := by
    intro i j hj1 hj2
    have h1 := congrArg Fin.val hj1
    have h2 := congrArg Fin.val hj2
    simp only [nextIdx] at h1 h2
    have hi := i.2; have hj := j.2
    by_cases hi1 : i.1 + 1 < m <;> by_cases hj1' : j.1 + 1 < m
    · rw [Nat.mod_eq_of_lt hi1] at h1; rw [Nat.mod_eq_of_lt hj1'] at h2; omega
    · rw [Nat.mod_eq_of_lt hi1] at h1
      have : j.1 + 1 = m := by omega
      rw [this, Nat.mod_self] at h2; omega
    · have : i.1 + 1 = m := by omega
      rw [this, Nat.mod_self] at h1; rw [Nat.mod_eq_of_lt hj1'] at h2; omega
    · have : i.1 + 1 = m := by omega
      have : j.1 + 1 = m := by omega
      rw [show i.1 + 1 = m by omega, Nat.mod_self] at h1
      omega
  have hpair_uniq : ∀ (a b : V) (r i : Fin m), i ≠ r →
      ((C.f r).1 = a ∧ (C.f (nextIdx r)).1 = b ∨ (C.f r).1 = b ∧ (C.f (nextIdx r)).1 = a) →
      ¬ ((C.f i).1 = a ∧ (C.f (nextIdx i)).1 = b ∨ (C.f i).1 = b ∧ (C.f (nextIdx i)).1 = a) := by
    intro a b r i hne hr hi
    rcases hr with ⟨hra, hrb⟩ | ⟨hrb, hra⟩ <;> rcases hi with ⟨hia, hib⟩ | ⟨hib, hia⟩
    · exact hne (C.inj (Subtype.ext (hia.trans hra.symm)))
    · exact hmod2 r i (C.inj (Subtype.ext (hib.trans hrb.symm))) (C.inj (Subtype.ext (hia.trans hra.symm)))
    · exact hmod2 r i (C.inj (Subtype.ext (hia.trans hra.symm))) (C.inj (Subtype.ext (hib.trans hrb.symm)))
    · exact hne (C.inj (Subtype.ext (hib.trans hrb.symm)))
  by_cases honly1 : ∀ i : Fin m,
      G.Adj (C.f i).1 (C.f (nextIdx i)).1 ∨
      ((C.f i).1 = a₁ ∧ (C.f (nextIdx i)).1 = b₁) ∨
      ((C.f i).1 = b₁ ∧ (C.f (nextIdx i)).1 = a₁)
  · let G1 : SimpleGraph ({v : V | v ≠ z} : Set V) :=
    { Adj := fun u v => G.Adj u.1 v.1 ∨ (u.1 = a₁ ∧ v.1 = b₁) ∨ (u.1 = b₁ ∧ v.1 = a₁)
      symm := ⟨by
        rintro u v (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr ⟨h2, h1⟩)
        · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
      loopless := ⟨by
        rintro u (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact G.loopless.irrefl _ h
        · exact ha₁b₁ (h1.symm.trans h2)
        · exact ha₁b₁ (h2.symm.trans h1)⟩ }
    have hC1 : CycleVec G1 m := ⟨C.hm, C.f, C.inj, fun i => by simpa [G1, nextIdx] using honly1 i⟩
    exact isTraceable_of_hamCycle_delZ_addEdge G hConn z a₁ b₁ hza₁ hzb₁ G1
      (fun u v huv => huv) hC1
  · push Not at honly1
    obtain ⟨r₂, hr₂_notG, hr₂_not12, hr₂_not21⟩ := honly1
    have hr₂_pair : ((C.f r₂).1 = a₂ ∧ (C.f (nextIdx r₂)).1 = b₂) ∨
        ((C.f r₂).1 = b₂ ∧ (C.f (nextIdx r₂)).1 = a₂) := by
      have hadj := C.adj r₂
      change Gstar.Adj (C.f r₂) (C.f (nextIdx r₂)) at hadj
      rcases hGstar _ _ hadj with h | h | h | h | h
      · exact absurd h hr₂_notG
      · exact absurd h (fun ⟨h1, h2⟩ => hr₂_not12 h1 h2)
      · exact absurd h (fun ⟨h1, h2⟩ => hr₂_not21 h1 h2)
      · exact Or.inl h
      · exact Or.inr h
    have hi_ne_r₂ : ∀ i : Fin m, i ≠ r₂ →
        G.Adj (C.f i).1 (C.f (nextIdx i)).1 ∨
        ((C.f i).1 = a₁ ∧ (C.f (nextIdx i)).1 = b₁) ∨
        ((C.f i).1 = b₁ ∧ (C.f (nextIdx i)).1 = a₁) := by
      intro i hi
      have hadj := C.adj i
      change Gstar.Adj (C.f i) (C.f (nextIdx i)) at hadj
      rcases hGstar _ _ hadj with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact absurd (Or.inl h) (hpair_uniq a₂ b₂ r₂ i hi hr₂_pair)
      · exact absurd (Or.inr h) (hpair_uniq a₂ b₂ r₂ i hi hr₂_pair)
    by_cases hno1 : ∀ i : Fin m, i ≠ r₂ → G.Adj (C.f i).1 (C.f (nextIdx i)).1
    · let G2 : SimpleGraph ({v : V | v ≠ z} : Set V) :=
        { Adj := fun u v => G.Adj u.1 v.1 ∨ (u.1 = a₂ ∧ v.1 = b₂) ∨ (u.1 = b₂ ∧ v.1 = a₂)
          symm := ⟨by
            rintro u v (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact Or.inl h.symm
            · exact Or.inr (Or.inr ⟨h2, h1⟩)
            · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
          loopless := ⟨by
            rintro u (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact G.loopless.irrefl _ h
            · exact ha₂b₂ (h1.symm.trans h2)
            · exact ha₂b₂ (h2.symm.trans h1)⟩ }
      have hC2 : CycleVec G2 m := ⟨C.hm, C.f, C.inj, fun i => by
        by_cases hir : i = r₂
        · subst hir; exact Or.inr hr₂_pair
        · exact Or.inl (hno1 i hir)⟩
      exact isTraceable_of_hamCycle_delZ_addEdge G hConn z a₂ b₂ hza₂ hzb₂ G2
        (fun u v huv => huv) hC2
    · push Not at hno1
      obtain ⟨r₁, hr₁_ne_r₂, hr₁_notG⟩ := hno1
      have hr₁_pair : ((C.f r₁).1 = a₁ ∧ (C.f (nextIdx r₁)).1 = b₁) ∨
          ((C.f r₁).1 = b₁ ∧ (C.f (nextIdx r₁)).1 = a₁) := by
        rcases hi_ne_r₂ r₁ hr₁_ne_r₂ with h | h | h
        · exact absurd h hr₁_notG
        · exact Or.inl h
        · exact Or.inr h
      have hother_G : ∀ i : Fin m, i ≠ r₁ → i ≠ r₂ → G.Adj (C.f i).1 (C.f (nextIdx i)).1 := by
        intro i hi1 hi2
        rcases hi_ne_r₂ i hi2 with h | h | h
        · exact h
        · exact absurd (Or.inl h) (hpair_uniq a₁ b₁ r₁ i hi1 hr₁_pair)
        · exact absurd (Or.inr h) (hpair_uniq a₁ b₁ r₁ i hi1 hr₁_pair)
      let start := nextIdx r₂
      let k₁ := cycDist start r₁
      have hk₁_lt : k₁ < m - 1 := by
        have hlt := cycDist_lt (by omega : 0 < m) start r₁
        have h1 : cycDist r₂ start = 1 := by
          have := cycDist_nextIdx_right hm3 r₂ r₂ (nextIdx_ne_self hm3 r₂)
          rwa [cycDist_self] at this
        have h2 := cycDist_add_symm r₂ start (nextIdx_ne_self hm3 r₂).symm
        have hne : k₁ ≠ m - 1 := fun h => by
          have h3 : cycDist start r₂ = m - 1 := by omega
          exact hr₁_ne_r₂ (cycDist_eq_of_eq_mod (h.trans h3.symm))
        omega
      have hshift_inj : ∀ j₁ j₂ : ℕ, j₁ < m → j₂ < m →
          shiftFwd (by omega : 0 < m) start j₁ = shiftFwd (by omega : 0 < m) start j₂ → j₁ = j₂ := by
        intro j₁ j₂ hj₁ hj₂ heq
        have h1 := cycDist_shiftFwd (by omega : 0 < m) start hj₁
        have h2 := cycDist_shiftFwd (by omega : 0 < m) start hj₂
        rw [heq] at h1; omega
      let g : ℕ → V := fun j => (C.f (shiftFwd (by omega : 0 < m) start j)).1
      have hg_inj : ∀ j₁ j₂ : ℕ, j₁ < m → j₂ < m → g j₁ = g j₂ → j₁ = j₂ := fun j₁ j₂ hj₁ hj₂ h =>
        hshift_inj j₁ j₂ hj₁ hj₂ (C.inj (Subtype.ext h))
      have hg_ne_z : ∀ j : ℕ, g j ≠ z := fun j => (C.f _).2
      have hstep_next : ∀ j : ℕ, shiftFwd (by omega : 0 < m) start (j + 1) =
          nextIdx (shiftFwd (by omega : 0 < m) start j) := fun j => by
        apply Fin.ext; simp only [shiftFwd, nextIdx]
        rw [← Nat.add_assoc, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < m)]
      have hshift_ne_r₂ : ∀ j : ℕ, j < m - 1 → shiftFwd (by omega : 0 < m) start j ≠ r₂ := by
        intro j hj h
        have h1 : cycDist r₂ start = 1 := by
          have := cycDist_nextIdx_right hm3 r₂ r₂ (nextIdx_ne_self hm3 r₂)
          rwa [cycDist_self] at this
        have h2 := cycDist_add_symm r₂ start (nextIdx_ne_self hm3 r₂).symm
        have h3 := cycDist_shiftFwd (by omega : 0 < m) start (by omega : j < m)
        rw [h] at h3; omega
      have hshift_k₁ : shiftFwd (by omega : 0 < m) start k₁ = r₁ :=
        Fin.ext (by simp only [shiftFwd, k₁]; exact add_cycDist_mod start r₁)
      have hg_adj_of_ne : ∀ j : ℕ, j < m - 1 → j ≠ k₁ → G.Adj (g j) (g (j + 1)) := by
        intro j hj hjk
        dsimp only [g]; rw [hstep_next j]
        refine hother_G _ (fun heq => hjk ?_) (hshift_ne_r₂ j hj)
        exact hshift_inj j k₁ (by omega) (by omega) (heq.trans hshift_k₁.symm)
      have hgk₁_z : G.Adj (g k₁) z := by
        dsimp only [g]; rw [hshift_k₁]
        rcases hr₁_pair with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
        · exact hza₁.symm
        · exact hzb₁.symm
      have hz_gk₁1 : G.Adj z (g (k₁ + 1)) := by
        dsimp only [g]; rw [hstep_next k₁, hshift_k₁]
        rcases hr₁_pair with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h]
        · exact hzb₁
        · exact hza₁
      let Pfull : PathVec G m := {
        f := fun t => if t.1 ≤ k₁ then g t.1 else if t.1 = k₁ + 1 then z else g (t.1 - 1)
        inj := by
          intro x y hxy; dsimp only at hxy
          by_cases hx1 : x.1 ≤ k₁ <;> by_cases hy1 : y.1 ≤ k₁
          · rw [if_pos hx1, if_pos hy1] at hxy
            exact Fin.ext (hg_inj x.1 y.1 (by omega) (by omega) hxy)
          · by_cases hy2 : y.1 = k₁ + 1
            · rw [if_pos hx1, if_neg hy1, if_pos hy2] at hxy; exact absurd hxy (hg_ne_z x.1)
            · rw [if_pos hx1, if_neg hy1, if_neg hy2] at hxy
              have := hg_inj x.1 (y.1 - 1) (by omega) (by omega) hxy; omega
          · by_cases hx2 : x.1 = k₁ + 1
            · rw [if_neg hx1, if_pos hx2, if_pos hy1] at hxy; exact absurd hxy.symm (hg_ne_z y.1)
            · rw [if_neg hx1, if_neg hx2, if_pos hy1] at hxy
              have := hg_inj (x.1 - 1) y.1 (by omega) (by omega) hxy; omega
          · by_cases hx2 : x.1 = k₁ + 1 <;> by_cases hy2 : y.1 = k₁ + 1
            · exact Fin.ext (by omega)
            · rw [if_neg hx1, if_pos hx2, if_neg hy1, if_neg hy2] at hxy; exact absurd hxy.symm (hg_ne_z (y.1 - 1))
            · rw [if_neg hx1, if_neg hx2, if_neg hy1, if_pos hy2] at hxy; exact absurd hxy (hg_ne_z (x.1 - 1))
            · rw [if_neg hx1, if_neg hx2, if_neg hy1, if_neg hy2] at hxy
              have := hg_inj (x.1 - 1) (y.1 - 1) (by omega) (by omega) hxy; exact Fin.ext (by omega)
        adj := fun t => by
          have ht_lt : t.1 < m := t.2
          have hc : (t.castSucc : Fin (m + 1)).1 = t.1 := rfl
          have hs : (t.succ : Fin (m + 1)).1 = t.1 + 1 := rfl
          change G.Adj (if t.castSucc.1 ≤ k₁ then g t.castSucc.1 else if t.castSucc.1 = k₁ + 1 then z else g (t.castSucc.1 - 1))
            (if t.succ.1 ≤ k₁ then g t.succ.1 else if t.succ.1 = k₁ + 1 then z else g (t.succ.1 - 1))
          rw [hc, hs]
          by_cases h1 : t.1 < k₁
          · rw [if_pos (by omega), if_pos (by omega)]
            exact hg_adj_of_ne t.1 (by omega) (by omega)
          · by_cases h2 : t.1 = k₁
            · rw [if_pos (by omega), if_neg (by omega), if_pos (by omega), h2]
              exact hgk₁_z
            · by_cases h3 : t.1 = k₁ + 1
              · rw [if_neg (by omega), if_pos h3, if_neg (by omega), if_neg (by omega), h3]
                exact hz_gk₁1
              · rw [if_neg (by omega), if_neg h3, if_neg (by omega), if_neg (by omega)]
                have heq : (t.1 + 1) - 1 = (t.1 - 1) + 1 := by omega
                rw [heq]
                exact hg_adj_of_ne (t.1 - 1) (by omega) (by omega)
      }
      exact ⟨Pfull.f 0, Pfull.f (Fin.last m), PathVec.toWalkAux m Pfull.f Pfull.adj,
        Pfull.isHamiltonian_of_card_eq (by omega)⟩

/-- Contracting edge `az` (`a ∈ N_G(z)`): adding edges `{a v | v ∈ N_G(z) \ {a}}` to `G - z`:
a Hamiltonian cycle of `Gstar` implies `IsTraceable G`. -/
theorem isTraceable_of_hamCycle_delZ_contractStar [Nontrivial V] (G : SimpleGraph V) (hConn : G.Connected)
    (z a : V) (hza : G.Adj z a)
    (Gstar : SimpleGraph ({v : V | v ≠ z} : Set V))
    (hGstar : ∀ u v : ({v : V | v ≠ z} : Set V), Gstar.Adj u v →
      G.Adj u.1 v.1 ∨ (u.1 = a ∧ G.Adj z v.1) ∨ (v.1 = a ∧ G.Adj z u.1))
    (C : CycleVec Gstar (Fintype.card ({v : V | v ≠ z} : Set V))) :
    IsTraceable G := by
  classical
  set m := Fintype.card ({v : V | v ≠ z} : Set V)
  have hm_eq : m = Fintype.card V - 1 := by
    dsimp [m]
    rw [Fintype.card_of_subtype (Finset.univ.erase z) (by simp),
        Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]
  have hm3 : 3 ≤ m := C.hm
  have hbij : Function.Bijective C.f :=
    (Fintype.bijective_iff_injective_and_card C.f).mpr ⟨C.inj, Fintype.card_fin m⟩
  obtain ⟨i, hi⟩ := hbij.2 ⟨a, hza.ne.symm⟩
  let start := nextIdx i
  let g : ℕ → V := fun j => (C.f (shiftFwd (by omega : 0 < m) start j)).1
  have hshift_inj : ∀ j₁ j₂ : ℕ, j₁ < m → j₂ < m →
      shiftFwd (by omega : 0 < m) start j₁ = shiftFwd (by omega : 0 < m) start j₂ → j₁ = j₂ := by
    intro j₁ j₂ hj₁ hj₂ heq
    have h1 := cycDist_shiftFwd (by omega : 0 < m) start hj₁
    have h2 := cycDist_shiftFwd (by omega : 0 < m) start hj₂
    rw [heq] at h1; omega
  have hshift_ne_i : ∀ j : ℕ, j < m - 1 → shiftFwd (by omega : 0 < m) start j ≠ i := by
    intro j hj h
    have h1 : cycDist i start = 1 := by
      have := cycDist_nextIdx_right hm3 i i (nextIdx_ne_self hm3 i); rwa [cycDist_self] at this
    have h2 := cycDist_add_symm i start (nextIdx_ne_self hm3 i).symm
    have h3 := cycDist_shiftFwd (by omega : 0 < m) start (by omega : j < m)
    rw [h] at h3; omega
  have hg_inj : ∀ j₁ j₂ : ℕ, j₁ < m - 1 → j₂ < m - 1 → g j₁ = g j₂ → j₁ = j₂ := fun j₁ j₂ hj₁ hj₂ h =>
    hshift_inj j₁ j₂ (by omega) (by omega) (C.inj (Subtype.ext h))
  have hg_ne_a : ∀ j : ℕ, j < m - 1 → g j ≠ a := fun j hj heq => by
    apply hshift_ne_i j hj
    exact C.inj (Subtype.ext (heq.trans (congrArg Subtype.val hi).symm))
  have hg_ne_z : ∀ j : ℕ, g j ≠ z := fun j => (C.f _).2
  have hstep_next : ∀ j : ℕ, shiftFwd (by omega : 0 < m) start (j + 1) =
      nextIdx (shiftFwd (by omega : 0 < m) start j) := fun j => by
    apply Fin.ext; simp only [shiftFwd, nextIdx]
    rw [← Nat.add_assoc, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < m)]
  have hg_adj : ∀ j : ℕ, j + 1 < m - 1 → G.Adj (g j) (g (j + 1)) := by
    intro j hj
    have hadj := C.adj (shiftFwd (by omega : 0 < m) start j)
    change Gstar.Adj (C.f (shiftFwd (by omega : 0 < m) start j))
      (C.f (nextIdx (shiftFwd (by omega : 0 < m) start j))) at hadj
    rw [← hstep_next j] at hadj
    rcases hGstar _ _ hadj with h | ⟨h1, _⟩ | ⟨h2, _⟩
    · exact h
    · exact absurd h1 (hg_ne_a j (by omega))
    · exact absurd h2 (hg_ne_a (j + 1) (by omega))
  have hshift_m2 : shiftFwd (by omega : 0 < m) start (m - 2) = prevIdx i := by
    have h1 : cycDist i start = 1 := by
      have := cycDist_nextIdx_right hm3 i i (nextIdx_ne_self hm3 i); rwa [cycDist_self] at this
    have h2 := cycDist_add_symm i start (nextIdx_ne_self hm3 i).symm
    have h3 : cycDist start i = m - 1 := by omega
    have h4 : cycDist start (prevIdx i) = m - 2 := by
      have := cycDist_prevIdx_eq hm3 start i (nextIdx_ne_self hm3 i); omega
    rw [← h4]
    exact Fin.ext (by simp only [shiftFwd]; exact add_cycDist_mod start (prevIdx i))
  let u := g (m - 2)
  have hu_adj : G.Adj u a ∨ G.Adj z u := by
    have hadj := C.adj (prevIdx i)
    have hnx : nextIdx (prevIdx i) = i := nextIdx_prevIdx hm3 i
    change Gstar.Adj (C.f (prevIdx i)) (C.f (nextIdx (prevIdx i))) at hadj
    rw [hnx, hi] at hadj
    have hueq : (C.f (prevIdx i)).1 = u := by dsimp only [u, g]; rw [hshift_m2]
    rcases hGstar _ _ hadj with h | ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Or.inl (hueq ▸ h)
    · exact absurd (hueq.symm.trans h1) (hg_ne_a (m - 2) (by omega))
    · exact Or.inr (hueq ▸ h2)
  rcases hu_adj with hua | hzu
  · let Pfull : PathVec G m := {
      f := fun t => if t.1 ≤ m - 2 then g t.1 else if t.1 = m - 1 then a else z
      inj := by
        intro x y hxy; dsimp only at hxy
        by_cases hx1 : x.1 ≤ m - 2 <;> by_cases hy1 : y.1 ≤ m - 2
        · rw [if_pos hx1, if_pos hy1] at hxy; exact Fin.ext (hg_inj x.1 y.1 (by omega) (by omega) hxy)
        · by_cases hy2 : y.1 = m - 1
          · rw [if_pos hx1, if_neg hy1, if_pos hy2] at hxy; exact absurd hxy (hg_ne_a x.1 (by omega))
          · rw [if_pos hx1, if_neg hy1, if_neg hy2] at hxy; exact absurd hxy (hg_ne_z x.1)
        · by_cases hx2 : x.1 = m - 1
          · rw [if_neg hx1, if_pos hx2, if_pos hy1] at hxy; exact absurd hxy.symm (hg_ne_a y.1 (by omega))
          · rw [if_neg hx1, if_neg hx2, if_pos hy1] at hxy; exact absurd hxy.symm (hg_ne_z y.1)
        · by_cases hx2 : x.1 = m - 1 <;> by_cases hy2 : y.1 = m - 1
          · exact Fin.ext (by omega)
          · rw [if_neg hx1, if_pos hx2, if_neg hy1, if_neg hy2] at hxy; exact absurd hxy hza.ne.symm
          · rw [if_neg hx1, if_neg hx2, if_neg hy1, if_pos hy2] at hxy; exact absurd hxy hza.ne
          · exact Fin.ext (by omega)
      adj := fun t => by
        have ht_lt : t.1 < m := t.2
        have hc : (t.castSucc : Fin (m + 1)).1 = t.1 := rfl
        have hs : (t.succ : Fin (m + 1)).1 = t.1 + 1 := rfl
        change G.Adj (if t.castSucc.1 ≤ m - 2 then g t.castSucc.1 else if t.castSucc.1 = m - 1 then a else z)
          (if t.succ.1 ≤ m - 2 then g t.succ.1 else if t.succ.1 = m - 1 then a else z)
        rw [hc, hs]
        by_cases h1 : t.1 < m - 2
        · rw [if_pos (by omega), if_pos (by omega)]; exact hg_adj t.1 (by omega)
        · by_cases h2 : t.1 = m - 2
          · rw [if_pos (by omega), if_neg (by omega), if_pos (by omega), h2]; exact hua
          · have h3 : t.1 = m - 1 := by omega
            rw [if_neg (by omega), if_pos h3, if_neg (by omega), if_neg (by omega)]; exact hza.symm
    }
    exact ⟨Pfull.f 0, Pfull.f (Fin.last m), PathVec.toWalkAux m Pfull.f Pfull.adj,
      Pfull.isHamiltonian_of_card_eq (by omega)⟩
  · let Pfull : PathVec G m := {
      f := fun t => if t.1 ≤ m - 2 then g t.1 else if t.1 = m - 1 then z else a
      inj := by
        intro x y hxy; dsimp only at hxy
        by_cases hx1 : x.1 ≤ m - 2 <;> by_cases hy1 : y.1 ≤ m - 2
        · rw [if_pos hx1, if_pos hy1] at hxy; exact Fin.ext (hg_inj x.1 y.1 (by omega) (by omega) hxy)
        · by_cases hy2 : y.1 = m - 1
          · rw [if_pos hx1, if_neg hy1, if_pos hy2] at hxy; exact absurd hxy (hg_ne_z x.1)
          · rw [if_pos hx1, if_neg hy1, if_neg hy2] at hxy; exact absurd hxy (hg_ne_a x.1 (by omega))
        · by_cases hx2 : x.1 = m - 1
          · rw [if_neg hx1, if_pos hx2, if_pos hy1] at hxy; exact absurd hxy.symm (hg_ne_z y.1)
          · rw [if_neg hx1, if_neg hx2, if_pos hy1] at hxy; exact absurd hxy.symm (hg_ne_a y.1 (by omega))
        · by_cases hx2 : x.1 = m - 1 <;> by_cases hy2 : y.1 = m - 1
          · exact Fin.ext (by omega)
          · rw [if_neg hx1, if_pos hx2, if_neg hy1, if_neg hy2] at hxy; exact absurd hxy hza.ne
          · rw [if_neg hx1, if_neg hx2, if_neg hy1, if_pos hy2] at hxy; exact absurd hxy hza.ne.symm
          · exact Fin.ext (by omega)
      adj := fun t => by
        have ht_lt : t.1 < m := t.2
        have hc : (t.castSucc : Fin (m + 1)).1 = t.1 := rfl
        have hs : (t.succ : Fin (m + 1)).1 = t.1 + 1 := rfl
        change G.Adj (if t.castSucc.1 ≤ m - 2 then g t.castSucc.1 else if t.castSucc.1 = m - 1 then z else a)
          (if t.succ.1 ≤ m - 2 then g t.succ.1 else if t.succ.1 = m - 1 then z else a)
        rw [hc, hs]
        by_cases h1 : t.1 < m - 2
        · rw [if_pos (by omega), if_pos (by omega)]; exact hg_adj t.1 (by omega)
        · by_cases h2 : t.1 = m - 2
          · rw [if_pos (by omega), if_neg (by omega), if_pos (by omega), h2]; exact hzu.symm
          · have h3 : t.1 = m - 1 := by omega
            rw [if_neg (by omega), if_pos h3, if_neg (by omega), if_neg (by omega)]; exact hza
    }
    exact ⟨Pfull.f 0, Pfull.f (Fin.last m), PathVec.toWalkAux m Pfull.f Pfull.adj,
      Pfull.isHamiltonian_of_card_eq (by omega)⟩

/-- Pure graph-theoretic trichotomy on `≤ 7` vertices:
either `α(F) ≤ 2`, or `Star(F)` (`∃ a` with a non-neighbor and `α(N_F(a)) ≤ 2`),
or `2NonEdge(F)` (`∃` 1 or 2 non-edges covering `R` with `α(F \ R) ≤ 2`). -/
lemma alpha2_or_star_or_twoNonEdge_of_le_7 {U : Type*} [Fintype U] [DecidableEq U]
    (F : SimpleGraph U) [DecidableRel F.Adj] (hcard : Fintype.card U ≤ 7) :
    (∀ x y w : U, x ≠ y → x ≠ w → y ≠ w → F.Adj x y ∨ F.Adj x w ∨ F.Adj y w) ∨
    (∃ a : U, (∃ b : U, b ≠ a ∧ ¬ F.Adj a b) ∧
      ∀ x y w : U, x ≠ y → x ≠ w → y ≠ w → F.Adj a x → F.Adj a y → F.Adj a w →
        F.Adj x y ∨ F.Adj x w ∨ F.Adj y w) ∨
    (∃ x₁ y₁ x₂ y₂ : U, x₁ ≠ y₁ ∧ ¬ F.Adj x₁ y₁ ∧ x₂ ≠ y₂ ∧ ¬ F.Adj x₂ y₂ ∧
      ∀ u v w : U, u ≠ v → u ≠ w → v ≠ w →
        u ∉ ({x₁, y₁, x₂, y₂} : Finset U) → v ∉ ({x₁, y₁, x₂, y₂} : Finset U) →
        w ∉ ({x₁, y₁, x₂, y₂} : Finset U) → F.Adj u v ∨ F.Adj u w ∨ F.Adj v w) := by
  classical
  by_cases hα1 : ∀ x y w : U, x ≠ y → x ≠ w → y ≠ w → F.Adj x y ∨ F.Adj x w ∨ F.Adj y w
  · exact Or.inl hα1
  push Not at hα1
  obtain ⟨a, b, c, hab, hac, hbc, hnab, hnac, hnbc⟩ := hα1
  let T1 : Finset U := {a, b, c}
  have hT1c : T1.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  by_cases hα2 : ∀ u v w : U, u ≠ v → u ≠ w → v ≠ w →
      u ∉ T1 → v ∉ T1 → w ∉ T1 → F.Adj u v ∨ F.Adj u w ∨ F.Adj v w
  · refine Or.inr (Or.inr ⟨a, b, a, c, hab, hnab, hac, hnac, fun u v w huv huw hvw hu hv hw => ?_⟩)
    apply hα2 u v w huv huw hvw <;> intro hmem <;>
      simp only [T1, Finset.mem_insert, Finset.mem_singleton] at hmem
    · exact hu (by rcases hmem with rfl | rfl | rfl <;> simp)
    · exact hv (by rcases hmem with rfl | rfl | rfl <;> simp)
    · exact hw (by rcases hmem with rfl | rfl | rfl <;> simp)
  push Not at hα2
  obtain ⟨d, e, f, hde, hdf, hef, hdT, heT, hfT, hnde, hndf, hnef⟩ := hα2
  let T2 : Finset U := {d, e, f}
  have hT2c : T2.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hde, hdf]), Finset.card_pair hef]
  have hdisj : Disjoint T1 T2 := Finset.disjoint_right.mpr fun x hx => by
    simp only [T2, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hU6 : (T1 ∪ T2).card = 6 := by rw [Finset.card_union_of_disjoint hdisj, hT1c, hT2c]
  have hle_univ6 : (T1 ∪ T2).card ≤ Fintype.card U := Finset.card_le_univ _
  by_cases hcard6 : Fintype.card U ≤ 6
  · have huniv : T1 ∪ T2 = Finset.univ := Finset.eq_univ_of_card _ (by omega)
    refine Or.inr (Or.inr ⟨a, b, d, e, hab, hnab, hde, hnde, fun u v w huv huw hvw hu hv hw => ?_⟩)
    exfalso
    have hsub : ({u, v, w} : Finset U) ⊆ {c, f} := fun x hx => by
      have hxU : x ∈ T1 ∪ T2 := huniv ▸ Finset.mem_univ x
      simp only [T1, T2, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hxU hx
      rcases hx with rfl | rfl | rfl
      · rcases hxU with (rfl | rfl | rfl) | (rfl | rfl | rfl)
        · exact absurd (by simp) hu
        · exact absurd (by simp) hu
        · exact Finset.mem_insert_self _ _
        · exact absurd (by simp) hu
        · exact absurd (by simp) hu
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · rcases hxU with (rfl | rfl | rfl) | (rfl | rfl | rfl)
        · exact absurd (by simp) hv
        · exact absurd (by simp) hv
        · exact Finset.mem_insert_self _ _
        · exact absurd (by simp) hv
        · exact absurd (by simp) hv
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · rcases hxU with (rfl | rfl | rfl) | (rfl | rfl | rfl)
        · exact absurd (by simp) hw
        · exact absurd (by simp) hw
        · exact Finset.mem_insert_self _ _
        · exact absurd (by simp) hw
        · exact absurd (by simp) hw
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hc3 : ({u, v, w} : Finset U).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [huv, huw]), Finset.card_pair hvw]
    have hc2 := (Finset.card_le_card hsub).trans Finset.card_le_two
    omega
  · have hcard7 : Fintype.card U = 7 := by omega
    have hdiff1 : (Finset.univ \ (T1 ∪ T2)).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ]; omega
    obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hdiff1
    have hg_not : g ∉ T1 ∪ T2 := (Finset.mem_sdiff.mp (hg ▸ Finset.mem_singleton_self g)).2
    have huniv7 : insert g (T1 ∪ T2) = Finset.univ := Finset.eq_univ_of_card _ (by
      rw [Finset.card_insert_of_notMem hg_not, hU6, hcard7])
    by_cases hhit : ∃ x ∈ T1, ∃ y ∈ T2, F.Adj x y ∨ F.Adj x g ∨ F.Adj y g
    · obtain ⟨x, hxT1, y, hyT2, hxyg⟩ := hhit
      have hpair1 : ∃ x₁ y₁ : U, x₁ ≠ y₁ ∧ ¬ F.Adj x₁ y₁ ∧ x₁ ∈ T1 ∧ y₁ ∈ T1 ∧ x₁ ≠ x ∧ y₁ ≠ x ∧
          ∀ z ∈ T1, z ≠ x → z = x₁ ∨ z = y₁ := by
        simp only [T1, Finset.mem_insert, Finset.mem_singleton] at hxT1
        rcases hxT1 with rfl | rfl | rfl
        · exact ⟨b, c, hbc, hnbc, by simp [T1], by simp [T1], hab.symm, hac.symm, fun z hz hzx => by
            simp only [T1, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · exact absurd rfl hzx
            · exact Or.inl rfl
            · exact Or.inr rfl⟩
        · exact ⟨a, c, hac, hnac, by simp [T1], by simp [T1], hab, hbc.symm, fun z hz hzx => by
            simp only [T1, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact absurd rfl hzx
            · exact Or.inr rfl⟩
        · exact ⟨a, b, hab, hnab, by simp [T1], by simp [T1], hac, hbc, fun z hz hzx => by
            simp only [T1, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd rfl hzx⟩
      have hpair2 : ∃ x₂ y₂ : U, x₂ ≠ y₂ ∧ ¬ F.Adj x₂ y₂ ∧ x₂ ∈ T2 ∧ y₂ ∈ T2 ∧ x₂ ≠ y ∧ y₂ ≠ y ∧
          ∀ z ∈ T2, z ≠ y → z = x₂ ∨ z = y₂ := by
        simp only [T2, Finset.mem_insert, Finset.mem_singleton] at hyT2
        rcases hyT2 with rfl | rfl | rfl
        · exact ⟨e, f, hef, hnef, by simp [T2], by simp [T2], hde.symm, hdf.symm, fun z hz hzy => by
            simp only [T2, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · exact absurd rfl hzy
            · exact Or.inl rfl
            · exact Or.inr rfl⟩
        · exact ⟨d, f, hdf, hndf, by simp [T2], by simp [T2], hde, hef.symm, fun z hz hzy => by
            simp only [T2, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact absurd rfl hzy
            · exact Or.inr rfl⟩
        · exact ⟨d, e, hde, hnde, by simp [T2], by simp [T2], hdf, hef, fun z hz hzy => by
            simp only [T2, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd rfl hzy⟩
      obtain ⟨x₁, y₁, hx₁y₁, hnx₁y₁, hx₁T, hy₁T, hx₁x, hy₁x, hcov1⟩ := hpair1
      obtain ⟨x₂, y₂, hx₂y₂, hnx₂y₂, hx₂T, hy₂T, hx₂y, hy₂y, hcov2⟩ := hpair2
      refine Or.inr (Or.inr ⟨x₁, y₁, x₂, y₂, hx₁y₁, hnx₁y₁, hx₂y₂, hnx₂y₂, fun u v w huv huw hvw hu hv hw => ?_⟩)
      have hsub3 : ({u, v, w} : Finset U) ⊆ {x, y, g} := fun z hz => by
        have hzU : z ∈ insert g (T1 ∪ T2) := huniv7 ▸ Finset.mem_univ z
        have hnot4 : z ∉ ({x₁, y₁, x₂, y₂} : Finset U) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
        rcases Finset.mem_insert.mp hzU with rfl | hz12
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        · rcases Finset.mem_union.mp hz12 with hz1 | hz2
          · by_cases hzx : z = x
            · rw [hzx]; exact Finset.mem_insert_self _ _
            · exfalso; rcases hcov1 z hz1 hzx with rfl | rfl <;> simp at hnot4
          · by_cases hzy : z = y
            · rw [hzy]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            · exfalso; rcases hcov2 z hz2 hzy with rfl | rfl <;> simp at hnot4
      have hxy : x ≠ y := fun h => (Finset.disjoint_left.mp hdisj) hxT1 (h ▸ hyT2)
      have hxg : x ≠ g := fun h => hg_not (h ▸ Finset.mem_union_left _ hxT1)
      have hyg : y ≠ g := fun h => hg_not (h ▸ Finset.mem_union_right _ hyT2)
      have hc_lhs : ({u, v, w} : Finset U).card = 3 := by
        have h1 : u ∉ ({v, w} : Finset U) := by simp [huv, huw]
        rw [Finset.card_insert_of_notMem h1, Finset.card_pair hvw]
      have hc_rhs : ({x, y, g} : Finset U).card = 3 := by
        have h1 : x ∉ ({y, g} : Finset U) := by simp [hxy, hxg]
        rw [Finset.card_insert_of_notMem h1, Finset.card_pair hyg]
      have heq3 : ({u, v, w} : Finset U) = {x, y, g} :=
        Finset.eq_of_subset_of_card_le hsub3 (by omega)
      have hx_mem : x ∈ ({u, v, w} : Finset U) := heq3 ▸ Finset.mem_insert_self _ _
      have hy_mem : y ∈ ({u, v, w} : Finset U) := heq3 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have hg_mem : g ∈ ({u, v, w} : Finset U) := heq3 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hpair_adj : ∀ p q : U, p ∈ ({u, v, w} : Finset U) → q ∈ ({u, v, w} : Finset U) →
          p ≠ q → F.Adj p q → F.Adj u v ∨ F.Adj u w ∨ F.Adj v w := by
        intro p q hp hq hpq hadj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
        rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
        · exact absurd rfl hpq
        · exact Or.inl hadj
        · exact Or.inr (Or.inl hadj)
        · exact Or.inl hadj.symm
        · exact absurd rfl hpq
        · exact Or.inr (Or.inr hadj)
        · exact Or.inr (Or.inl hadj.symm)
        · exact Or.inr (Or.inr hadj.symm)
        · exact absurd rfl hpq
      rcases hxyg with hadj | hadj | hadj
      · exact hpair_adj x y hx_mem hy_mem hxy hadj
      · exact hpair_adj x g hx_mem hg_mem hxg hadj
      · exact hpair_adj y g hy_mem hg_mem hyg hadj
    · push Not at hhit
      have hga : g ≠ a ∧ ¬ F.Adj g a := by
        have ha1 : a ∈ T1 := Finset.mem_insert_self _ _
        have hd2 : d ∈ T2 := Finset.mem_insert_self _ _
        have hne : g ≠ a := fun h => hg_not (h ▸ Finset.mem_union_left _ ha1)
        exact ⟨hne, fun hga => (hhit a ha1 d hd2).2.1 hga.symm⟩
      refine Or.inr (Or.inl ⟨g, ⟨a, hga.1.symm, hga.2⟩, fun x _ _ _ _ _ hgx _ _ => ?_⟩)
      exfalso
      have hxU : x ∈ insert g (T1 ∪ T2) := huniv7 ▸ Finset.mem_univ x
      rcases Finset.mem_insert.mp hxU with rfl | hx12
      · exact F.loopless.irrefl _ hgx
      · rcases Finset.mem_union.mp hx12 with hx1 | hx2
        · exact (hhit x hx1 d (Finset.mem_insert_self _ _)).2.1 hgx.symm
        · exact (hhit a (Finset.mem_insert_self _ _) x hx2).2.2 hgx.symm

/-- Closes `Δ = s - 1` (`s ∈ {7, 8, 9, 10}`, `|V| = 3s - 1`, `IsOneTough (G - z)`, `Ls G < 2s`)
whenever `|L_s(G, z)| ≤ 7` (in particular ALL `s = 7, 8` and ALL `d_z ≤ 7` for `s = 9, 10`). -/
theorem delZ_s_sub1_close_le7 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s : ℕ} (hs7 : 7 ≤ s) (hs10 : s ≤ 10)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hn : Fintype.card V = 3 * s - 1)
    (htough : IsOneTough (G.induce {v : V | v ≠ z}))
    (hLs : Ls G < 2 * (s : ℝ))
    (hLle7 : (Finset.univ.filter (fun v : V => v ≠ z ∧ G.Adj z v ∧ G.degree v = s)).card ≤ 7) :
    IsTraceable G := by
  classical
  by_contra hnotT
  let G' := G.induce {v : V | v ≠ z}
  let L' : Finset ({v : V | v ≠ z} : Set V) :=
    Finset.univ.filter (fun v : ({v : V | v ≠ z} : Set V) => G'.degree v = s - 1)
  have hL'_iff : ∀ v : ({v : V | v ≠ z} : Set V), v ∈ L' ↔ G.Adj z v.1 ∧ G.degree v.1 = s := by
    intro v
    rw [Finset.mem_filter]
    have hdeg : G'.degree v + (if G.Adj z v.1 then 1 else 0) = G.degree v.1 := by
      have hsub : (G'.neighborFinset v).image Subtype.val ⊆ (G.neighborFinset v.1).erase z := by
        intro w hw
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
        exact Finset.mem_erase.mpr ⟨u.2, (G.mem_neighborFinset v.1 u.1).mpr ((G'.mem_neighborFinset v u).mp hu)⟩
      have hsup : (G.neighborFinset v.1).erase z ⊆ (G'.neighborFinset v).image Subtype.val := by
        intro w hw
        obtain ⟨hwz, hwa⟩ := Finset.mem_erase.mp hw
        exact Finset.mem_image.mpr ⟨⟨w, hwz⟩, (G'.mem_neighborFinset v ⟨w, hwz⟩).mpr ((G.mem_neighborFinset v.1 w).mp hwa), rfl⟩
      have heq := Finset.Subset.antisymm hsub hsup
      have hcard := congrArg Finset.card heq
      rw [Finset.card_image_of_injective _ Subtype.val_injective, G'.card_neighborFinset_eq_degree] at hcard
      by_cases hzv : G.Adj z v.1
      · have hzmem : z ∈ G.neighborFinset v.1 := (G.mem_neighborFinset v.1 z).mpr hzv.symm
        rw [if_pos hzv, hcard, Finset.card_erase_of_mem hzmem, G.card_neighborFinset_eq_degree]
        have := hrest v.1 v.2; omega
      · have hznot : z ∉ G.neighborFinset v.1 := fun h => hzv ((G.mem_neighborFinset v.1 z).mp h).symm
        rw [if_neg hzv, hcard, Finset.erase_eq_of_notMem hznot, G.card_neighborFinset_eq_degree]; omega
    have hge := hrest v.1 v.2
    have hG'ge := delZ_degree_ge G z hrest v
    constructor
    · intro ⟨_, h1⟩
      by_cases hzv : G.Adj z v.1
      · rw [if_pos hzv] at hdeg; exact ⟨hzv, by omega⟩
      · rw [if_neg hzv] at hdeg; omega
    · rintro ⟨hzv, hds⟩
      rw [if_pos hzv, hds] at hdeg
      exact ⟨Finset.mem_univ _, by omega⟩
  have hL'_le7 : Fintype.card L' ≤ 7 := by
    rw [Fintype.card_coe L']
    have hsub : L'.image Subtype.val ⊆ Finset.univ.filter (fun v : V => v ≠ z ∧ G.Adj z v ∧ G.degree v = s) := by
      intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hzv, hds⟩ := (hL'_iff v).mp hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2, hzv, hds⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Subtype.val_injective] at hle
    exact hle.trans hLle7
  have hG'min : ∀ v : ({v : V | v ≠ z} : Set V), s - 1 ≤ G'.degree v := delZ_degree_ge G z hrest
  have hclose_window : ∀ H : SimpleGraph ({v : V | v ≠ z} : Set V), [DecidableRel H.Adj] →
      (∀ u v : ({v : V | v ≠ z} : Set V), G'.Adj u v → H.Adj u v) →
      IsEmpty (CycleVec H (Fintype.card ({v : V | v ≠ z} : Set V))) →
      (∀ x y w : ({v : V | v ≠ z} : Set V), x ≠ y → x ≠ w → y ≠ w →
        ¬ H.Adj x y → ¬ H.Adj x w → ¬ H.Adj y w →
        3 * s - 2 ≤ H.degree x + H.degree y + H.degree w) → False := by
    intro H _ hsub Hno Hσ3
    obtain ⟨W, S_W, hW_ne, hdisj, hzW, hzSW, hW_nbr, hW5, hSW_ub⟩ :=
      delZ_s_sub1_window_of_supergraph G z hs7 hrest hn htough H hsub Hno Hσ3
    by_cases hs10_eq : s = 10
    · subst hs10_eq
      exact delZ_absurd_of_hoa_window_s10 G hConn z (Δ := 9) (by omega) (by omega)
        (by omega) hrest hLs W S_W hW_ne hdisj hzW hzSW hW_nbr (by omega) (by omega) (fun _ _ => hW5)
    · exact delZ_absurd_of_hoa_window_s7to9_s_sub1 G hConn z (by omega) (by omega)
        hn hrest hLs W S_W hW_ne hdisj hzW hzSW hW_nbr (by omega) hSW_ub (fun _ => hW5)
  let F : SimpleGraph (L' : Set ({v : V | v ≠ z} : Set V)) := G'.induce (L' : Set ({v : V | v ≠ z} : Set V))
  rcases alpha2_or_star_or_twoNonEdge_of_le_7 F hL'_le7 with hα2 | ⟨a, ⟨b, hba, hnab⟩, hstar⟩ |
      ⟨x₁, y₁, x₂, y₂, hx₁y₁, hnx₁y₁, hx₂y₂, hnx₂y₂, h2ne⟩
  · refine hclose_window G' (fun _ _ h => h) ⟨fun C => hnotT (isTraceable_of_hamCycle_delZ G hConn z C)⟩ ?_
    intro x y w hxy hxw hyw h1 h2 h3
    have hdeg_ge : ∀ u : ({v : V | v ≠ z} : Set V), u ∉ L' → s ≤ G'.degree u := fun u hu => by
      have := hG'min u; have hu' : G'.degree u ≠ s - 1 := fun h => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩); omega
    by_cases hxL : x ∈ L' <;> by_cases hyL : y ∈ L' <;> by_cases hwL : w ∈ L'
    · have hxne : (⟨x, hxL⟩ : L') ≠ ⟨y, hyL⟩ := fun h => hxy (congrArg Subtype.val h)
      have hxwe : (⟨x, hxL⟩ : L') ≠ ⟨w, hwL⟩ := fun h => hxw (congrArg Subtype.val h)
      have hywe : (⟨y, hyL⟩ : L') ≠ ⟨w, hwL⟩ := fun h => hyw (congrArg Subtype.val h)
      rcases hα2 ⟨x, hxL⟩ ⟨y, hyL⟩ ⟨w, hwL⟩ hxne hxwe hywe with h | h | h
      · exact absurd h h1
      · exact absurd h h2
      · exact absurd h h3
    · have := hG'min x; have := hG'min y; have := hdeg_ge w hwL; omega
    · have := hG'min x; have := hdeg_ge y hyL; have := hG'min w; omega
    · have := hG'min x; have := hdeg_ge y hyL; have := hdeg_ge w hwL; omega
    · have := hdeg_ge x hxL; have := hG'min y; have := hG'min w; omega
    · have := hdeg_ge x hxL; have := hG'min y; have := hdeg_ge w hwL; omega
    · have := hdeg_ge x hxL; have := hdeg_ge y hyL; have := hG'min w; omega
    · have := hdeg_ge x hxL; have := hdeg_ge y hyL; have := hdeg_ge w hwL; omega
  · let Ga : SimpleGraph ({v : V | v ≠ z} : Set V) :=
      { Adj := fun u v => G'.Adj u v ∨ (u = a.1 ∧ v ≠ a.1 ∧ G.Adj z v.1) ∨ (v = a.1 ∧ u ≠ a.1 ∧ G.Adj z u.1)
        symm := ⟨by
          rintro u v (h | ⟨rfl, hne, hadj⟩ | ⟨rfl, hne, hadj⟩)
          · exact Or.inl h.symm
          · exact Or.inr (Or.inr ⟨rfl, hne, hadj⟩)
          · exact Or.inr (Or.inl ⟨rfl, hne, hadj⟩)⟩
        loopless := ⟨by
          rintro u (h | ⟨rfl, hne, _⟩ | ⟨rfl, hne, _⟩)
          · exact G'.loopless.irrefl _ h
          · exact hne rfl
          · exact hne rfl⟩ }
    have hsub : ∀ u v : ({v : V | v ≠ z} : Set V), G'.Adj u v → Ga.Adj u v := fun _ _ h => Or.inl h
    have ha_z : G.Adj z a.1.1 := ((hL'_iff a.1).mp a.2).1
    have hnoHam : IsEmpty (CycleVec Ga (Fintype.card ({v : V | v ≠ z} : Set V))) := ⟨fun C =>
      hnotT (isTraceable_of_hamCycle_delZ_contractStar G hConn z a.1.1 ha_z Ga
        (fun u v huv => by
          rcases huv with h | ⟨rfl, _, hadj⟩ | ⟨rfl, _, hadj⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨rfl, hadj⟩)
          · exact Or.inr (Or.inr ⟨rfl, hadj⟩)) C)⟩
    refine hclose_window Ga hsub hnoHam ?_
    have hGa_deg_ge : ∀ u : ({v : V | v ≠ z} : Set V), s - 1 ≤ Ga.degree u := fun u => by
      have h1 := hG'min u
      rw [← G'.card_neighborFinset_eq_degree] at h1
      rw [← Ga.card_neighborFinset_eq_degree]
      have hns : G'.neighborFinset u ⊆ Ga.neighborFinset u := fun w hw => by
        rw [Ga.mem_neighborFinset]; exact Or.inl ((G'.mem_neighborFinset u w).mp hw)
      exact h1.trans (Finset.card_le_card hns)
    have hGa_a_ge : s ≤ Ga.degree a.1 := by
      have h1 := hG'min a.1
      rw [← G'.card_neighborFinset_eq_degree] at h1
      rw [← Ga.card_neighborFinset_eq_degree]
      have hb_not : b.1 ∉ G'.neighborFinset a.1 := fun h => hnab ((G'.mem_neighborFinset a.1 b.1).mp h)
      have hba' : b.1 ≠ a.1 := fun h => hba (Subtype.ext h)
      have hbz : G.Adj z b.1.1 := ((hL'_iff b.1).mp b.2).1
      have hb_in : b.1 ∈ Ga.neighborFinset a.1 := (Ga.mem_neighborFinset a.1 b.1).mpr (Or.inr (Or.inl ⟨rfl, hba', hbz⟩))
      have hns : insert b.1 (G'.neighborFinset a.1) ⊆ Ga.neighborFinset a.1 :=
        Finset.insert_subset hb_in (fun w hw => (Ga.mem_neighborFinset a.1 w).mpr (Or.inl ((G'.mem_neighborFinset a.1 w).mp hw)))
      have hle := Finset.card_le_card hns
      rw [Finset.card_insert_of_notMem hb_not] at hle; omega
    have hGa_low : ∀ u : ({v : V | v ≠ z} : Set V), Ga.degree u = s - 1 →
        u ∈ L' ∧ u ≠ a.1 ∧ G'.Adj a.1 u := fun u hu => by
      have hsub_nbr : G'.neighborFinset u ⊆ Ga.neighborFinset u := fun w hw =>
        (Ga.mem_neighborFinset u w).mpr (Or.inl ((G'.mem_neighborFinset u w).mp hw))
      have hle := Finset.card_le_card hsub_nbr
      rw [G'.card_neighborFinset_eq_degree, Ga.card_neighborFinset_eq_degree] at hle
      have hG'u : G'.degree u = s - 1 := by have := hG'min u; omega
      have huL' : u ∈ L' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG'u⟩
      have hua : u ≠ a.1 := fun h => by rw [h] at hu; omega
      have hadj : G'.Adj a.1 u := by
        by_contra hno
        have ha_not : a.1 ∉ G'.neighborFinset u := fun h => hno ((G'.mem_neighborFinset u a.1).mp h).symm
        have huz : G.Adj z u.1 := ((hL'_iff u).mp huL').1
        have ha_in : a.1 ∈ Ga.neighborFinset u := (Ga.mem_neighborFinset u a.1).mpr (Or.inr (Or.inr ⟨rfl, hua, huz⟩))
        have hns := Finset.insert_subset ha_in hsub_nbr
        have hc := Finset.card_le_card hns
        rw [Finset.card_insert_of_notMem ha_not, G'.card_neighborFinset_eq_degree, Ga.card_neighborFinset_eq_degree] at hc
        omega
      exact ⟨huL', hua, hadj⟩
    intro x y w hxy hxw hyw h1 h2 h3
    by_cases hx9 : Ga.degree x = s - 1 <;> by_cases hy9 : Ga.degree y = s - 1 <;> by_cases hw9 : Ga.degree w = s - 1
    · obtain ⟨hxL, _, hax⟩ := hGa_low x hx9
      obtain ⟨hyL, _, hay⟩ := hGa_low y hy9
      obtain ⟨hwL, _, haw⟩ := hGa_low w hw9
      have hxne : (⟨x, hxL⟩ : L') ≠ ⟨y, hyL⟩ := fun h => hxy (congrArg Subtype.val h)
      have hxwe : (⟨x, hxL⟩ : L') ≠ ⟨w, hwL⟩ := fun h => hxw (congrArg Subtype.val h)
      have hywe : (⟨y, hyL⟩ : L') ≠ ⟨w, hwL⟩ := fun h => hyw (congrArg Subtype.val h)
      rcases hstar ⟨x, hxL⟩ ⟨y, hyL⟩ ⟨w, hwL⟩ hxne hxwe hywe hax hay haw with h | h | h
      · exact absurd (Or.inl h) h1
      · exact absurd (Or.inl h) h2
      · exact absurd (Or.inl h) h3
    · have := hGa_deg_ge x; have := hGa_deg_ge y; have := hGa_deg_ge w; omega
    · have := hGa_deg_ge x; have := hGa_deg_ge y; have := hGa_deg_ge w; omega
    · have := hGa_deg_ge x; have := hGa_deg_ge y; have := hGa_deg_ge w; omega
    · have := hGa_deg_ge x; have := hGa_deg_ge y; have := hGa_deg_ge w; omega
    · have := hGa_deg_ge x; have := hGa_deg_ge y; have := hGa_deg_ge w; omega
    · have := hGa_deg_ge x; have := hGa_deg_ge y; have := hGa_deg_ge w; omega
    · have := hGa_deg_ge x; have := hGa_deg_ge y; have := hGa_deg_ge w; omega
  · let R4 : Finset ({v : V | v ≠ z} : Set V) := {x₁.1, y₁.1, x₂.1, y₂.1}
    let G2e : SimpleGraph ({v : V | v ≠ z} : Set V) :=
      { Adj := fun u v => G'.Adj u v ∨ (u = x₁.1 ∧ v = y₁.1) ∨ (u = y₁.1 ∧ v = x₁.1) ∨
          (u = x₂.1 ∧ v = y₂.1) ∨ (u = y₂.1 ∧ v = x₂.1)
        symm := ⟨by
          rintro u v (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact Or.inl h.symm
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
        loopless := ⟨by
          rintro u (h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact G'.loopless.irrefl _ h
          · exact hx₁y₁ (Subtype.ext (h1.symm.trans h2))
          · exact hx₁y₁ (Subtype.ext (h2.symm.trans h1))
          · exact hx₂y₂ (Subtype.ext (h1.symm.trans h2))
          · exact hx₂y₂ (Subtype.ext (h2.symm.trans h1))⟩ }
    have hsub : ∀ u v : ({v : V | v ≠ z} : Set V), G'.Adj u v → G2e.Adj u v := fun _ _ h => Or.inl h
    have hx₁z : G.Adj z x₁.1.1 := ((hL'_iff x₁.1).mp x₁.2).1
    have hy₁z : G.Adj z y₁.1.1 := ((hL'_iff y₁.1).mp y₁.2).1
    have hx₂z : G.Adj z x₂.1.1 := ((hL'_iff x₂.1).mp x₂.2).1
    have hy₂z : G.Adj z y₂.1.1 := ((hL'_iff y₂.1).mp y₂.2).1
    have hx₁y₁_V : x₁.1.1 ≠ y₁.1.1 := fun h => hx₁y₁ (Subtype.ext (Subtype.ext h))
    have hx₂y₂_V : x₂.1.1 ≠ y₂.1.1 := fun h => hx₂y₂ (Subtype.ext (Subtype.ext h))
    have hnoHam : IsEmpty (CycleVec G2e (Fintype.card ({v : V | v ≠ z} : Set V))) := ⟨fun C =>
      hnotT (isTraceable_of_hamCycle_delZ_addTwoEdges G hConn z x₁.1.1 y₁.1.1 x₂.1.1 y₂.1.1
        hx₁z hy₁z hx₂z hy₂z hx₁y₁_V hx₂y₂_V G2e
        (fun u v huv => by
          rcases huv with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) C)⟩
    refine hclose_window G2e hsub hnoHam ?_
    have hG2e_deg_ge : ∀ u : ({v : V | v ≠ z} : Set V), s - 1 ≤ G2e.degree u := fun u => by
      have h1 := hG'min u
      rw [← G'.card_neighborFinset_eq_degree] at h1
      rw [← G2e.card_neighborFinset_eq_degree]
      have hns : G'.neighborFinset u ⊆ G2e.neighborFinset u := fun w hw => by
        rw [G2e.mem_neighborFinset]; exact Or.inl ((G'.mem_neighborFinset u w).mp hw)
      exact h1.trans (Finset.card_le_card hns)
    have hG2e_up : ∀ u : ({v : V | v ≠ z} : Set V), u ∈ R4 → s ≤ G2e.degree u := fun u hu => by
      have h1 : ∀ a b : ({v : V | v ≠ z} : Set V), (a = x₁.1 ∧ b = y₁.1) ∨ (a = x₂.1 ∧ b = y₂.1) →
          ¬ G'.Adj a b → s - 1 ≤ G'.degree a → s ≤ G2e.degree a := fun a b hab hnab ha_min => by
        rw [← G'.card_neighborFinset_eq_degree] at ha_min
        rw [← G2e.card_neighborFinset_eq_degree]
        have hb_not : b ∉ G'.neighborFinset a := fun h => hnab ((G'.mem_neighborFinset a b).mp h)
        have hb_in : b ∈ G2e.neighborFinset a := (G2e.mem_neighborFinset a b).mpr (by
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
        have hns := Finset.insert_subset hb_in (fun w hw => (G2e.mem_neighborFinset a w).mpr (Or.inl ((G'.mem_neighborFinset a w).mp hw)))
        have hc := Finset.card_le_card hns
        rw [Finset.card_insert_of_notMem hb_not] at hc; omega
      simp only [R4, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact h1 x₁.1 y₁.1 (Or.inl ⟨rfl, rfl⟩) hnx₁y₁ (hG'min x₁.1)
      · have ha_min := hG'min y₁.1
        rw [← G'.card_neighborFinset_eq_degree] at ha_min
        rw [← G2e.card_neighborFinset_eq_degree]
        have hx_not : x₁.1 ∉ G'.neighborFinset y₁.1 := fun h => hnx₁y₁ ((G'.mem_neighborFinset y₁.1 x₁.1).mp h).symm
        have hx_in : x₁.1 ∈ G2e.neighborFinset y₁.1 := (G2e.mem_neighborFinset y₁.1 x₁.1).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        have hns := Finset.insert_subset hx_in (fun w hw => (G2e.mem_neighborFinset y₁.1 w).mpr (Or.inl ((G'.mem_neighborFinset y₁.1 w).mp hw)))
        have hc := Finset.card_le_card hns
        rw [Finset.card_insert_of_notMem hx_not] at hc; omega
      · exact h1 x₂.1 y₂.1 (Or.inr ⟨rfl, rfl⟩) hnx₂y₂ (hG'min x₂.1)
      · rw [← G2e.card_neighborFinset_eq_degree]
        have ha_min := hG'min y₂.1
        rw [← G'.card_neighborFinset_eq_degree] at ha_min
        have hx_not : x₂.1 ∉ G'.neighborFinset y₂.1 := fun h => hnx₂y₂ ((G'.mem_neighborFinset y₂.1 x₂.1).mp h).symm
        have hx_in : x₂.1 ∈ G2e.neighborFinset y₂.1 := (G2e.mem_neighborFinset y₂.1 x₂.1).mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
        have hns := Finset.insert_subset hx_in (fun w hw => (G2e.mem_neighborFinset y₂.1 w).mpr (Or.inl ((G'.mem_neighborFinset y₂.1 w).mp hw)))
        have hc := Finset.card_le_card hns
        rw [Finset.card_insert_of_notMem hx_not] at hc; omega
    have hG2e_low : ∀ u : ({v : V | v ≠ z} : Set V), G2e.degree u = s - 1 → u ∈ L' ∧ u ∉ R4 := fun u hu => by
      have hu_notR : u ∉ R4 := fun h => by have := hG2e_up u h; omega
      have hsub_nbr : G'.neighborFinset u ⊆ G2e.neighborFinset u := fun w hw =>
        (G2e.mem_neighborFinset u w).mpr (Or.inl ((G'.mem_neighborFinset u w).mp hw))
      have hle := Finset.card_le_card hsub_nbr
      rw [G'.card_neighborFinset_eq_degree, G2e.card_neighborFinset_eq_degree] at hle
      have hG'u : G'.degree u = s - 1 := by have := hG'min u; omega
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG'u⟩, hu_notR⟩
    intro x y w hxy hxw hyw h1 h2 h3
    by_cases hx9 : G2e.degree x = s - 1 <;> by_cases hy9 : G2e.degree y = s - 1 <;> by_cases hw9 : G2e.degree w = s - 1
    · obtain ⟨hxL, hxR⟩ := hG2e_low x hx9
      obtain ⟨hyL, hyR⟩ := hG2e_low y hy9
      obtain ⟨hwL, hwR⟩ := hG2e_low w hw9
      have hxne : (⟨x, hxL⟩ : L') ≠ ⟨y, hyL⟩ := fun h => hxy (congrArg Subtype.val h)
      have hxwe : (⟨x, hxL⟩ : L') ≠ ⟨w, hwL⟩ := fun h => hxw (congrArg Subtype.val h)
      have hywe : (⟨y, hyL⟩ : L') ≠ ⟨w, hwL⟩ := fun h => hyw (congrArg Subtype.val h)
      have hx_not : (⟨x, hxL⟩ : L') ∉ ({x₁, y₁, x₂, y₂} : Finset L') := fun h => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        apply hxR; simp only [R4, Finset.mem_insert, Finset.mem_singleton]
        rcases h with h | h | h | h
        · exact Or.inl (congrArg Subtype.val h)
        · exact Or.inr (Or.inl (congrArg Subtype.val h))
        · exact Or.inr (Or.inr (Or.inl (congrArg Subtype.val h)))
        · exact Or.inr (Or.inr (Or.inr (congrArg Subtype.val h)))
      have hy_not : (⟨y, hyL⟩ : L') ∉ ({x₁, y₁, x₂, y₂} : Finset L') := fun h => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        apply hyR; simp only [R4, Finset.mem_insert, Finset.mem_singleton]
        rcases h with h | h | h | h
        · exact Or.inl (congrArg Subtype.val h)
        · exact Or.inr (Or.inl (congrArg Subtype.val h))
        · exact Or.inr (Or.inr (Or.inl (congrArg Subtype.val h)))
        · exact Or.inr (Or.inr (Or.inr (congrArg Subtype.val h)))
      have hw_not : (⟨w, hwL⟩ : L') ∉ ({x₁, y₁, x₂, y₂} : Finset L') := fun h => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        apply hwR; simp only [R4, Finset.mem_insert, Finset.mem_singleton]
        rcases h with h | h | h | h
        · exact Or.inl (congrArg Subtype.val h)
        · exact Or.inr (Or.inl (congrArg Subtype.val h))
        · exact Or.inr (Or.inr (Or.inl (congrArg Subtype.val h)))
        · exact Or.inr (Or.inr (Or.inr (congrArg Subtype.val h)))
      rcases h2ne ⟨x, hxL⟩ ⟨y, hyL⟩ ⟨w, hwL⟩ hxne hxwe hywe hx_not hy_not hw_not with h | h | h
      · exact absurd (Or.inl h) h1
      · exact absurd (Or.inl h) h2
      · exact absurd (Or.inl h) h3
    · have := hG2e_deg_ge x; have := hG2e_deg_ge y; have := hG2e_deg_ge w; omega
    · have := hG2e_deg_ge x; have := hG2e_deg_ge y; have := hG2e_deg_ge w; omega
    · have := hG2e_deg_ge x; have := hG2e_deg_ge y; have := hG2e_deg_ge w; omega
    · have := hG2e_deg_ge x; have := hG2e_deg_ge y; have := hG2e_deg_ge w; omega
    · have := hG2e_deg_ge x; have := hG2e_deg_ge y; have := hG2e_deg_ge w; omega
    · have := hG2e_deg_ge x; have := hG2e_deg_ge y; have := hG2e_deg_ge w; omega
    · have := hG2e_deg_ge x; have := hG2e_deg_ge y; have := hG2e_deg_ge w; omega

#print axioms WOWII190.exists_hoa_seed_of_sigma3_le_3d1_pub
#print axioms WOWII190.delZ_s_sub1_window_of_supergraph
#print axioms WOWII190.isTraceable_of_hamCycle_delZ_addTwoEdges
#print axioms WOWII190.isTraceable_of_hamCycle_delZ_contractStar
#print axioms WOWII190.alpha2_or_star_or_twoNonEdge_of_le_7
#print axioms WOWII190.delZ_s_sub1_close_le7

end R39Surgery

end WOWII190
