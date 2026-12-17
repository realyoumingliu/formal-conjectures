import WOWII190.HoaLemma4

namespace WOWII190

open SimpleGraph Finset Classical

variable {W : Type*} [Fintype W] [DecidableEq W]

/-! ## Hoa (1998) Lemma 8 (`ℓ(C) ≥ 2|X| + 2`) & Orientation Reversal (`HoaLemma8.lean`, 0 sorry)
Provides:
1. `CycleVec.reverse`: reverses orientation of a cycle `C`, preserving `verts` and swapping `nextIdx ↔ prevIdx`.
2. `hoa_lemma4_indep_prev`: mirror of Hoa Lemma 4 (`(V \ C.verts) ∪ N_C(v)⁻ ∪ N_C(S)⁻` is independent).
3. `not_isOneTough_of_no_edges` / `not_isOneTough_of_edges_le_one`: surjection-based 1-toughness blockers.
4. `hoa_lemma8_len_ge_two_X_add_two`: Hoa (1998) Lemma 8 — for `X = N_C(v) ∪ ⋃_{u ∈ S} N_C(u)`,
   if `H` is 1-tough with `σ₃ ≥ n`, then `2 * |X| + 2 ≤ ℓ`!
-/

/-- Reverse index on `Fin ℓ`: `i ↦ (ℓ - 1) - i`. -/
def revIdx {ℓ : ℕ} (i : Fin ℓ) : Fin ℓ := ⟨ℓ - 1 - i.1, by omega⟩

lemma revIdx_involutive {ℓ : ℕ} (i : Fin ℓ) : revIdx (revIdx i) = i := by
  apply Fin.ext; dsimp only [revIdx]; omega

lemma revIdx_injective {ℓ : ℕ} : Function.Injective (revIdx : Fin ℓ → Fin ℓ) :=
  Function.Involutive.injective revIdx_involutive

lemma revIdx_nextIdx {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (i : Fin ℓ) :
    revIdx (nextIdx i) = prevIdx (revIdx i) := by
  apply Fin.ext; dsimp only [revIdx, nextIdx, prevIdx]
  by_cases hi : i.1 + 1 < ℓ
  · rw [Nat.mod_eq_of_lt hi,
        show ℓ - 1 - i.1 + (ℓ - 1) = (ℓ - 1 - (i.1 + 1)) + ℓ by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [show i.1 + 1 = ℓ by omega, Nat.mod_self, show ℓ - 1 - i.1 = 0 by omega, zero_add,
        Nat.mod_eq_of_lt (by omega : ℓ - 1 < ℓ)]; omega

lemma revIdx_prevIdx {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (i : Fin ℓ) :
    revIdx (prevIdx i) = nextIdx (revIdx i) := by
  have := revIdx_nextIdx hℓ (revIdx i)
  rw [revIdx_involutive] at this
  have h2 := congrArg revIdx this
  rw [revIdx_involutive] at h2
  exact h2.symm

/-- Reversed-orientation cycle `C.reverse` with the same vertex set `C.verts`. -/
def CycleVec.reverse {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ) : CycleVec H ℓ where
  hm := C.hm
  f := fun i => C.f (revIdx i)
  inj := C.inj.comp revIdx_injective
  adj := fun i => by
    have hℓ := C.hm
    have hstep : (⟨(i.1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩ : Fin ℓ) = nextIdx i := rfl
    rw [hstep, revIdx_nextIdx hℓ i]
    exact (C.adj_prev (revIdx i)).symm

omit [Fintype W] in
lemma CycleVec.reverse_verts {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ) :
    C.reverse.verts = C.verts := by
  ext w
  simp only [CycleVec.verts, CycleVec.reverse, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨revIdx i, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨revIdx i, by rw [revIdx_involutive]⟩

/-- **Mirror of Hoa Lemma 4 (`prevIdx` version)**:
`(V \ C.verts) ∪ N_C(v)⁻ ∪ N_C(S)⁻` is an independent set in `H`. -/
theorem hoa_lemma4_indep_prev (H : SimpleGraph W) [DecidableRel H.Adj]
    {ℓ : ℕ} (C : CycleVec H ℓ) (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    (hdom : ∀ x ∉ C.verts, ∀ y ∉ C.verts, ¬ H.Adj x y)
    (hsigma3 : ∀ x y z : W, x ≠ y → x ≠ z → y ≠ z →
      ¬ H.Adj x y → ¬ H.Adj x z → ¬ H.Adj y z →
      Fintype.card W ≤ H.degree x + H.degree y + H.degree z)
    {v : W} (hv : v ∉ C.verts) (hdegv : 2 ≤ H.degree v) :
    let S_idx := Finset.univ.filter (fun i : Fin ℓ => H.Adj v (C.f (prevIdx i)) ∧ H.Adj v (C.f (nextIdx i)))
    let Nv_pred := (Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a))).image (fun a => C.f (prevIdx a))
    let NS_pred := (Finset.univ.filter (fun b : Fin ℓ => ∃ i ∈ S_idx, H.Adj (C.f i) (C.f b))).image (fun b => C.f (prevIdx b))
    let I := (Finset.univ \ C.verts) ∪ Nv_pred ∪ NS_pred
    ∀ x ∈ I, ∀ y ∈ I, ¬ H.Adj x y := by
  intro S_idx Nv_pred NS_pred I
  have hℓ := C.hm
  have hrev := hoa_lemma4_indep H C.reverse hmax
    (fun x hx y hy => hdom x (by rwa [C.reverse_verts] at hx) y (by rwa [C.reverse_verts] at hy))
    hsigma3 (by rwa [C.reverse_verts]) hdegv
  have hsub : ∀ x ∈ I, x ∈ (Finset.univ \ C.reverse.verts) ∪
      (Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.reverse.f a))).image (fun a => C.reverse.f (nextIdx a)) ∪
      (Finset.univ.filter (fun b : Fin ℓ => ∃ i ∈ Finset.univ.filter (fun i : Fin ℓ =>
        H.Adj v (C.reverse.f (prevIdx i)) ∧ H.Adj v (C.reverse.f (nextIdx i))),
        H.Adj (C.reverse.f i) (C.reverse.f b))).image (fun b => C.reverse.f (nextIdx b)) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx1 | hxS
    · refine Finset.mem_union_left _ ?_
      rcases Finset.mem_union.mp hx1 with hxO | hxN
      · exact Finset.mem_union_left _ (by rwa [C.reverse_verts])
      · refine Finset.mem_union_right _ ?_
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hxN
        have hva : H.Adj v (C.f a) := (Finset.mem_filter.mp ha).2
        refine Finset.mem_image.mpr ⟨revIdx a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · dsimp only [CycleVec.reverse]; rw [revIdx_involutive]; exact hva
        · dsimp only [CycleVec.reverse]; rw [revIdx_nextIdx hℓ, revIdx_involutive]
    · refine Finset.mem_union_right _ ?_
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hxS
      obtain ⟨i, hiS, hub⟩ := (Finset.mem_filter.mp hb).2
      have ⟨hpi, hni⟩ := (Finset.mem_filter.mp hiS).2
      refine Finset.mem_image.mpr ⟨revIdx b, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨revIdx i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩⟩, ?_⟩
      · dsimp only [CycleVec.reverse]; rw [revIdx_prevIdx hℓ, revIdx_involutive]; exact hni
      · dsimp only [CycleVec.reverse]; rw [revIdx_nextIdx hℓ, revIdx_involutive]; exact hpi
      · dsimp only [CycleVec.reverse]; rw [revIdx_involutive, revIdx_involutive]; exact hub
      · dsimp only [CycleVec.reverse]; rw [revIdx_nextIdx hℓ, revIdx_involutive]
  exact fun x hx y hy => hrev x (hsub x hx) y (hsub y hy)

/-- **1-Toughness Blocker (0 edges in `H - T`)**:
If `T` is nonempty, `|V \ T| ≥ |T| + 1`, and `H` has NO edges inside `V \ T`, then `¬ IsOneTough H`. -/
lemma not_isOneTough_of_no_edges (H : SimpleGraph W)
    (T : Finset W) (hT_ne : T.Nonempty)
    (hcard : T.card + 1 ≤ Fintype.card {w : W // w ∉ T})
    (hno : ∀ u v : {w : W // w ∉ T}, ¬ H.Adj u.1 v.1) : ¬ IsOneTough H := by
  intro htough
  obtain ⟨R, _, hRcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset {w : W // w ∉ T}))
    (n := T.card + 1) (by rw [Finset.card_univ]; exact hcard)
  have e : R ≃ Fin (T.card + 1) := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hRcard])
  let f : {w : W // w ∉ T} → Fin (T.card + 1) := fun x =>
    if hx : x ∈ R then e ⟨x, hx⟩ else ⟨0, Nat.succ_pos _⟩
  have hsurj : Function.Surjective f := fun k => by
    refine ⟨(e.symm k).1, ?_⟩
    dsimp only [f]; rw [dif_pos (e.symm k).2]; exact e.apply_symm_apply k
  obtain ⟨u, v, huv, _⟩ := htough T hT_ne f hsurj
  exact hno u v huv

/-- **1-Toughness Blocker (≤ 1 edge in `H - T`)**:
If `T` is nonempty, `|V \ T| ≥ |T| + 2`, and every edge of `H` inside `V \ T` connects `p` and `q`,
then `¬ IsOneTough H`. -/
lemma not_isOneTough_of_edges_le_one (H : SimpleGraph W)
    (T : Finset W) (hT_ne : T.Nonempty)
    (hcard : T.card + 2 ≤ Fintype.card {w : W // w ∉ T})
    (p q : {w : W // w ∉ T})
    (hedge : ∀ u v : {w : W // w ∉ T}, H.Adj u.1 v.1 → (u = p ∧ v = q) ∨ (u = q ∧ v = p)) :
    ¬ IsOneTough H := by
  by_cases hpq : p = q
  · subst hpq
    exact not_isOneTough_of_no_edges H T hT_ne (by omega) fun u v huv => by
      rcases hedge u v huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact H.loopless.irrefl _ huv
  · intro htough
    let U0 : Finset {w : W // w ∉ T} := (Finset.univ.erase q).erase p
    have hU0_card : T.card ≤ U0.card := by
      have hp_in : p ∈ (Finset.univ : Finset {w : W // w ∉ T}).erase q :=
        Finset.mem_erase.mpr ⟨hpq, Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem hp_in, Finset.card_erase_of_mem (Finset.mem_univ q), Finset.card_univ]
      omega
    obtain ⟨R0, hR0sub, hR0card⟩ := Finset.exists_subset_card_eq hU0_card
    have hp_not_R0 : p ∉ R0 := fun h => (Finset.mem_erase.mp (hR0sub h)).1 rfl
    have hq_not_R0 : q ∉ R0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hR0sub h)).2).1 rfl
    let R : Finset {w : W // w ∉ T} := insert p R0
    have hpR : p ∈ R := Finset.mem_insert_self _ _
    have hq_not_R : q ∉ R := fun h => by
      rcases Finset.mem_insert.mp h with hqp | hq0
      · exact hpq hqp.symm
      · exact hq_not_R0 hq0
    have hRcard : R.card = T.card + 1 := by rw [Finset.card_insert_of_notMem hp_not_R0, hR0card]
    have e : R ≃ Fin (T.card + 1) := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hRcard])
    let f : {w : W // w ∉ T} → Fin (T.card + 1) := fun x =>
      if hx : x ∈ R then e ⟨x, hx⟩ else e ⟨p, hpR⟩
    have hsurj : Function.Surjective f := fun k => by
      refine ⟨(e.symm k).1, ?_⟩
      dsimp only [f]; rw [dif_pos (e.symm k).2]; exact e.apply_symm_apply k
    obtain ⟨u, v, huv, hne⟩ := htough T hT_ne f hsurj
    have hfp : f p = e ⟨p, hpR⟩ := dif_pos hpR
    have hfq : f q = e ⟨p, hpR⟩ := dif_neg hq_not_R
    rcases hedge u v huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne (hfp.trans hfq.symm)
    · exact hne (hfq.trans hfp.symm)

/-- **Hoa (1998) Lemma 8 (Full 0-Sorry Theorem)**:
Let `H` be a 1-tough graph on `n` vertices with `σ₃ ≥ n`, let `C` be a longest dominating cycle
of length `ℓ`, let `v ∉ C.verts` with `2 ≤ deg_H(v)`, and let `S_idx` be the set of 1-segments of `v`.
Let `X_idx = {i : Fin ℓ | v ~ C.f i ∨ ∃ u ∈ S_idx, C.f u ~ C.f i}`.
Then **`2 * X_idx.card + 2 ≤ ℓ`**. -/
theorem hoa_lemma8_len_ge_two_X_add_two (H : SimpleGraph W) [DecidableRel H.Adj]
    (htough : IsOneTough H)
    {ℓ : ℕ} (C : CycleVec H ℓ) (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    (hdom : ∀ x ∉ C.verts, ∀ y ∉ C.verts, ¬ H.Adj x y)
    (hsigma3 : ∀ x y z : W, x ≠ y → x ≠ z → y ≠ z →
      ¬ H.Adj x y → ¬ H.Adj x z → ¬ H.Adj y z →
      Fintype.card W ≤ H.degree x + H.degree y + H.degree z)
    {v : W} (hv : v ∉ C.verts) (hdegv : 2 ≤ H.degree v) :
    let S_idx := Finset.univ.filter (fun i : Fin ℓ => H.Adj v (C.f (prevIdx i)) ∧ H.Adj v (C.f (nextIdx i)))
    let X_idx := Finset.univ.filter (fun i : Fin ℓ => H.Adj v (C.f i) ∨ ∃ u ∈ S_idx, H.Adj (C.f u) (C.f i))
    2 * X_idx.card + 2 ≤ ℓ := by
  intro S_idx X_idx
  have hℓ := C.hm
  have hL4_next := hoa_lemma4_indep H C hmax hdom hsigma3 hv hdegv
  have hL4_prev := hoa_lemma4_indep_prev H C hmax hdom hsigma3 hv hdegv
  let I_next := (Finset.univ \ C.verts) ∪
    (Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a))).image (fun a => C.f (nextIdx a)) ∪
    (Finset.univ.filter (fun b : Fin ℓ => ∃ i ∈ S_idx, H.Adj (C.f i) (C.f b))).image (fun b => C.f (nextIdx b))
  let I_prev := (Finset.univ \ C.verts) ∪
    (Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a))).image (fun a => C.f (prevIdx a)) ∪
    (Finset.univ.filter (fun b : Fin ℓ => ∃ i ∈ S_idx, H.Adj (C.f i) (C.f b))).image (fun b => C.f (prevIdx b))
  have hv_next : v ∈ I_next := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩))
  have hv_prev : v ∈ I_prev := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩))
  have hS_in_next : ∀ u ∈ S_idx, C.f u ∈ I_next := fun u hu => by
    refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
    refine Finset.mem_image.mpr ⟨prevIdx u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.1⟩, ?_⟩
    rw [nextIdx_prevIdx hℓ]
  have hS_in_prev : ∀ u ∈ S_idx, C.f u ∈ I_prev := fun u hu => by
    refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
    refine Finset.mem_image.mpr ⟨nextIdx u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.2⟩, ?_⟩
    rw [prevIdx_nextIdx hℓ]
  have hXnext_in : ∀ i ∈ X_idx, C.f (nextIdx i) ∈ I_next := fun i hi => by
    rcases (Finset.mem_filter.mp hi).2 with hvi | ⟨u, hu, hui⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi⟩, rfl⟩))
    · exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, hu, hui⟩⟩, rfl⟩)
  have hXprev_in : ∀ i ∈ X_idx, C.f (prevIdx i) ∈ I_prev := fun i hi => by
    rcases (Finset.mem_filter.mp hi).2 with hvi | ⟨u, hu, hui⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi⟩, rfl⟩))
    · exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, hu, hui⟩⟩, rfl⟩)
  let X_plus := X_idx.image nextIdx
  let X_minus := X_idx.image prevIdx
  let U := Finset.univ \ X_idx
  have hX_plus_sub : X_plus ⊆ U := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hni => ?_⟩
    have hmem : C.f (nextIdx i) ∈ I_next := hXnext_in i hi
    rcases (Finset.mem_filter.mp hni).2 with hvni | ⟨u, hu, huni⟩
    · exact hL4_next v hv_next _ hmem hvni
    · exact hL4_next (C.f u) (hS_in_next u hu) _ hmem huni
  have hX_minus_sub : X_minus ⊆ U := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hpi => ?_⟩
    have hmem : C.f (prevIdx i) ∈ I_prev := hXprev_in i hi
    rcases (Finset.mem_filter.mp hpi).2 with hvpi | ⟨u, hu, hupi⟩
    · exact hL4_prev v hv_prev _ hmem hvpi
    · exact hL4_prev (C.f u) (hS_in_prev u hu) _ hmem hupi
  have hXp_card : X_plus.card = X_idx.card := Finset.card_image_of_injective _ (nextIdx_injective hℓ)
  have hXm_card : X_minus.card = X_idx.card := Finset.card_image_of_injective _ (prevIdx_injective hℓ)
  have hU_card : U.card = ℓ - X_idx.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hX_le_ℓ : X_idx.card ≤ ℓ := by
    calc X_idx.card ≤ (Finset.univ : Finset (Fin ℓ)).card := Finset.card_le_univ _
      _ = ℓ := Fintype.card_fin ℓ
  have hXp_le_U : X_idx.card ≤ U.card := by rw [← hXp_card]; exact Finset.card_le_card hX_plus_sub
  by_contra hlt
  have hU_le : U.card ≤ X_idx.card + 1 := by omega
  have hU_eq_union : U = X_plus ∪ X_minus := by
    apply Finset.Subset.antisymm _ (Finset.union_subset hX_plus_sub hX_minus_sub)
    intro b hb
    by_cases hbp : b ∈ X_plus
    · exact Finset.mem_union_left _ hbp
    · refine Finset.mem_union_right _ ?_
      by_contra hbm
      have hnb_not_X : nextIdx b ∉ X_idx := fun h =>
        hbm (Finset.mem_image.mpr ⟨nextIdx b, h, prevIdx_nextIdx hℓ b⟩)
      have hnb_in_U : nextIdx b ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnb_not_X⟩
      have hnb_ne_b : nextIdx b ≠ b := nextIdx_ne_self hℓ b
      have hnb_in_Xp : nextIdx b ∈ X_plus := by
        by_contra hnb_not_Xp
        have hpair : ({b, nextIdx b} : Finset (Fin ℓ)) ⊆ U \ X_plus := by
          intro x hx; simp at hx; rcases hx with rfl | rfl
          · exact Finset.mem_sdiff.mpr ⟨hb, hbp⟩
          · exact Finset.mem_sdiff.mpr ⟨hnb_in_U, hnb_not_Xp⟩
        have h2 := Finset.card_le_card hpair
        rw [Finset.card_pair hnb_ne_b.symm, Finset.card_sdiff_of_subset hX_plus_sub, hXp_card] at h2
        omega
      obtain ⟨j, hjX, hjeq⟩ := Finset.mem_image.mp hnb_in_Xp
      have hjb : j = b := nextIdx_injective hℓ hjeq
      exact (Finset.mem_sdiff.mp hb).2 (hjb ▸ hjX)
  let T : Finset W := X_idx.image C.f
  have hT_card : T.card = X_idx.card := Finset.card_image_of_injective _ C.inj
  have hT_ne : T.Nonempty := by
    have hv_ne : (H.neighborFinset v).Nonempty := Finset.card_pos.mp (by rw [H.card_neighborFinset_eq_degree]; omega)
    obtain ⟨w, hw⟩ := hv_ne
    have hvw : H.Adj v w := (H.mem_neighborFinset v w).mp hw
    have hwC : w ∈ C.verts := by by_contra hnot; exact hdom v hv w hnot hvw
    obtain ⟨i, rfl⟩ := C.mem_verts.mp hwC
    exact ⟨C.f i, Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hvw⟩, rfl⟩⟩
  have hedge_char : ∀ x y : {w : W // w ∉ T}, H.Adj x.1 y.1 →
      ∃ a b : Fin ℓ, (a ∈ U \ X_minus ∧ b ∈ U \ X_plus) ∧
        ((x.1 = C.f a ∧ y.1 = C.f b) ∨ (x.1 = C.f b ∧ y.1 = C.f a)) := by
    intro x y hadj
    by_cases hxC : x.1 ∈ C.verts <;> by_cases hyC : y.1 ∈ C.verts
    · obtain ⟨i, hi_eq⟩ := C.mem_verts.mp hxC
      obtain ⟨j, hj_eq⟩ := C.mem_verts.mp hyC
      have hiU : i ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
        x.2 (Finset.mem_image.mpr ⟨i, h, hi_eq⟩)⟩
      have hjU : j ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
        y.2 (Finset.mem_image.mpr ⟨j, h, hj_eq⟩)⟩
      have hi_mem : i ∈ X_plus ∪ X_minus := hU_eq_union ▸ hiU
      have hj_mem : j ∈ X_plus ∪ X_minus := hU_eq_union ▸ hjU
      have hnot_pp : ¬ (i ∈ X_plus ∧ j ∈ X_plus) := fun ⟨hp1, hp2⟩ => by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp1
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hp2
        exact hL4_next (C.f (nextIdx a)) (hXnext_in a ha) (C.f (nextIdx b)) (hXnext_in b hb) (hi_eq.symm ▸ hj_eq.symm ▸ hadj)
      have hnot_mm : ¬ (i ∈ X_minus ∧ j ∈ X_minus) := fun ⟨hm1, hm2⟩ => by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hm1
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hm2
        exact hL4_prev (C.f (prevIdx a)) (hXprev_in a ha) (C.f (prevIdx b)) (hXprev_in b hb) (hi_eq.symm ▸ hj_eq.symm ▸ hadj)
      rcases Finset.mem_union.mp hi_mem with hip | him <;> rcases Finset.mem_union.mp hj_mem with hjp | hjm
      · exact absurd ⟨hip, hjp⟩ hnot_pp
      · exact ⟨i, j, ⟨Finset.mem_sdiff.mpr ⟨hiU, fun h => hnot_mm ⟨h, hjm⟩⟩,
          Finset.mem_sdiff.mpr ⟨hjU, fun h => hnot_pp ⟨hip, h⟩⟩⟩, Or.inl ⟨hi_eq.symm, hj_eq.symm⟩⟩
      · exact ⟨j, i, ⟨Finset.mem_sdiff.mpr ⟨hjU, fun h => hnot_mm ⟨him, h⟩⟩,
          Finset.mem_sdiff.mpr ⟨hiU, fun h => hnot_pp ⟨h, hjp⟩⟩⟩, Or.inr ⟨hi_eq.symm, hj_eq.symm⟩⟩
      · exact absurd ⟨him, hjm⟩ hnot_mm
    · exfalso
      obtain ⟨i, hi_eq⟩ := C.mem_verts.mp hxC
      have hiU : i ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
        x.2 (Finset.mem_image.mpr ⟨i, h, hi_eq⟩)⟩
      rcases Finset.mem_union.mp (hU_eq_union ▸ hiU) with hip | him
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hip
        exact hL4_next _ (hXnext_in a ha) y.1
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyC⟩)))
          (hi_eq.symm ▸ hadj)
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp him
        exact hL4_prev _ (hXprev_in a ha) y.1
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyC⟩)))
          (hi_eq.symm ▸ hadj)
    · exfalso
      obtain ⟨j, hj_eq⟩ := C.mem_verts.mp hyC
      have hjU : j ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
        y.2 (Finset.mem_image.mpr ⟨j, h, hj_eq⟩)⟩
      rcases Finset.mem_union.mp (hU_eq_union ▸ hjU) with hjp | hjm
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hjp
        exact hL4_next x.1
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxC⟩)))
          _ (hXnext_in b hb) (hj_eq.symm ▸ hadj)
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hjm
        exact hL4_prev x.1
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxC⟩)))
          _ (hXprev_in b hb) (hj_eq.symm ▸ hadj)
    · exact absurd hadj (hdom x.1 hxC y.1 hyC)
  have hℓ_lt_n : ℓ + 1 ≤ Fintype.card W := by
    have hsub : insert v C.verts ⊆ Finset.univ := Finset.subset_univ _
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hv, C.card_verts, Finset.card_univ] at hc
    exact hc
  have hcard_compl : Fintype.card {w : W // w ∉ T} = Fintype.card W - T.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  by_cases hU0 : U.card = X_idx.card
  · exact not_isOneTough_of_no_edges H T hT_ne (by omega) (fun x y hxy => by
      obtain ⟨a, _, ⟨ha, _⟩, _⟩ := hedge_char x y hxy
      have hpos : 0 < (U \ X_minus).card := Finset.card_pos.mpr ⟨a, ha⟩
      rw [Finset.card_sdiff_of_subset hX_minus_sub, hXm_card] at hpos
      omega) htough
  · have hU1 : U.card = X_idx.card + 1 := by omega
    have hcard_p : (U \ X_minus).card = 1 := by
      rw [Finset.card_sdiff_of_subset hX_minus_sub, hXm_card]; omega
    have hcard_q : (U \ X_plus).card = 1 := by
      rw [Finset.card_sdiff_of_subset hX_plus_sub, hXp_card]; omega
    obtain ⟨a₀, ha₀⟩ := Finset.card_eq_one.mp hcard_p
    obtain ⟨b₀, hb₀⟩ := Finset.card_eq_one.mp hcard_q
    have ha₀_not_T : C.f a₀ ∉ T := by
      have haU : a₀ ∈ U := (Finset.mem_sdiff.mp (ha₀ ▸ Finset.mem_singleton_self a₀)).1
      intro hT; obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hT
      exact (Finset.mem_sdiff.mp haU).2 (C.inj heq ▸ hi)
    have hb₀_not_T : C.f b₀ ∉ T := by
      have hbU : b₀ ∈ U := (Finset.mem_sdiff.mp (hb₀ ▸ Finset.mem_singleton_self b₀)).1
      intro hT; obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hT
      exact (Finset.mem_sdiff.mp hbU).2 (C.inj heq ▸ hi)
    let p : {w : W // w ∉ T} := ⟨C.f a₀, ha₀_not_T⟩
    let q : {w : W // w ∉ T} := ⟨C.f b₀, hb₀_not_T⟩
    have hedge1 : ∀ x y : {w : W // w ∉ T}, H.Adj x.1 y.1 → (x = p ∧ y = q) ∨ (x = q ∧ y = p) := by
      intro x y hxy
      obtain ⟨a, b, ⟨ha, hb⟩, hcase⟩ := hedge_char x y hxy
      rw [ha₀, Finset.mem_singleton] at ha
      rw [hb₀, Finset.mem_singleton] at hb
      subst ha; subst hb
      rcases hcase with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact Or.inl ⟨Subtype.ext hx, Subtype.ext hy⟩
      · exact Or.inr ⟨Subtype.ext hx, Subtype.ext hy⟩
    exact not_isOneTough_of_edges_le_one H T hT_ne (by omega) p q hedge1 htough

end WOWII190
