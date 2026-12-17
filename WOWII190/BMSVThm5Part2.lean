import WOWII190.BMSVThm5Part1

namespace WOWII190

open SimpleGraph Finset Classical

variable {W : Type*} [Fintype W] [DecidableEq W]

section BMSV5Part2

/-- The BMSV set `B(x_r, x_s) ⊆ Fin ℓ` (BMSV L573–586):
on `[x_r, x_s⁻]`: `v ∈ B ↔ x_r ~ v⁺ ∨ x_s ~ v`;
on `[x_s, x_r⁻]`: `v ∈ B ↔ x_r ~ v ∨ x_s ~ v⁺`. -/
noncomputable def BSet (H : SimpleGraph W) {ℓ : ℕ} (C : CycleVec H ℓ) (x_r x_s : Fin ℓ) : Finset (Fin ℓ) :=
  Finset.univ.filter (fun v : Fin ℓ =>
    (cycDist x_r v < cycDist x_r x_s ∧ (H.Adj (C.f x_r) (C.f (nextIdx v)) ∨ H.Adj (C.f x_s) (C.f v))) ∨
    (cycDist x_s v < cycDist x_s x_r ∧ (H.Adj (C.f x_r) (C.f v) ∨ H.Adj (C.f x_s) (C.f (nextIdx v)))))

omit [Fintype W] [DecidableEq W] in
/-- For `a ≠ b`, the two half-open arcs `[a, b⁻]` and `[b, a⁻]` partition `Fin ℓ`. -/
lemma cycDist_arc_dichotomy {ℓ : ℕ} (a b v : Fin ℓ) (hab : a ≠ b) :
    (cycDist a v < cycDist a b ∧ ¬ (cycDist b v < cycDist b a)) ∨
    (cycDist b v < cycDist b a ∧ ¬ (cycDist a v < cycDist a b)) := by
  have hsym := cycDist_add_symm a b hab
  by_cases h1 : cycDist a v < cycDist a b
  · refine Or.inl ⟨h1, fun h2 => ?_⟩
    by_cases hva : v = a
    · subst hva; omega
    · have h3 := cycDist_add_of_le a v b (by omega)
      have h4 := cycDist_add_of_le b v a (by omega)
      have h5 := cycDist_add_symm a v (Ne.symm hva)
      have hvb : v ≠ b := fun h => by subst h; omega
      have h6 := cycDist_add_symm b v (Ne.symm hvb)
      have hpos : 0 < ℓ := by omega
      have hlt_a := cycDist_lt hpos a b
      omega
  · refine Or.inr ⟨?_, h1⟩
    have hle : cycDist a b ≤ cycDist a v := by omega
    have hadd := cycDist_add_of_le a b v hle
    have hpos : 0 < ℓ := by omega
    have hlt := cycDist_lt hpos a v
    omega

omit [Fintype W] [DecidableEq W] in
lemma mem_BSet_arc1 {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ) {x_r x_s v : Fin ℓ}
    (hne : x_r ≠ x_s) (hv : cycDist x_r v < cycDist x_r x_s) :
    v ∈ BSet H C x_r x_s ↔ H.Adj (C.f x_r) (C.f (nextIdx v)) ∨ H.Adj (C.f x_s) (C.f v) := by
  rcases cycDist_arc_dichotomy x_r x_s v hne with ⟨_, hnot⟩ | ⟨_, hnot⟩
  · simp [BSet, hv, hnot]
  · exact False.elim (hnot hv)

omit [Fintype W] [DecidableEq W] in
lemma mem_BSet_arc2 {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ) {x_r x_s v : Fin ℓ}
    (hne : x_r ≠ x_s) (hv : cycDist x_s v < cycDist x_s x_r) :
    v ∈ BSet H C x_r x_s ↔ H.Adj (C.f x_r) (C.f v) ∨ H.Adj (C.f x_s) (C.f (nextIdx v)) := by
  rcases cycDist_arc_dichotomy x_r x_s v hne with ⟨_, hnot⟩ | ⟨_, hnot⟩
  · exact False.elim (hnot hv)
  · simp [BSet, hv, hnot]

omit [Fintype W] [DecidableEq W] in
lemma BSet_symm {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ) (x_r x_s : Fin ℓ) :
    BSet H C x_r x_s = BSet H C x_s x_r := by
  ext v; simp only [BSet, Finset.mem_filter, Finset.mem_univ, true_and]; tauto

omit [Fintype W] [DecidableEq W] in
lemma cycDist_arc1_iff_base {ℓ : ℕ} (u x_r x_s v : Fin ℓ)
    (h1 : cycDist u x_r < cycDist u x_s) :
    cycDist x_r v < cycDist x_r x_s ↔ (cycDist u x_r ≤ cycDist u v ∧ cycDist u v < cycDist u x_s) := by
  have hadd_rs := cycDist_add_of_le u x_r x_s (by omega)
  constructor
  · intro hv
    by_cases hle : cycDist u x_r ≤ cycDist u v
    · have hadd_rv := cycDist_add_of_le u x_r v hle
      exact ⟨hle, by omega⟩
    · have hlt : cycDist u v < cycDist u x_r := by omega
      have hadd_vr := cycDist_add_of_le u v x_r (by omega)
      have hv_ne : v ≠ x_r := fun h => by subst h; omega
      have hsym := cycDist_add_symm x_r v (Ne.symm hv_ne)
      have hpos : 0 < ℓ := by have := u.2; omega
      have hlt_s := cycDist_lt hpos u x_s
      omega
  · rintro ⟨hle, hlt⟩
    have hadd_rv := cycDist_add_of_le u x_r v hle
    omega

/-- **BMSV Observations (5)+(6) Master Counting Bound** (L563–603) -/
lemma bmsv5_master_counting (H : SimpleGraph W) [DecidableRel H.Adj]
    {ℓ : ℕ} (C : CycleVec H ℓ)
    (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    (hsigma3 : ∀ x y z : W, x ≠ y → x ≠ z → y ≠ z →
      ¬ H.Adj x y → ¬ H.Adj x z → ¬ H.Adj y z →
      Fintype.card W ≤ H.degree x + H.degree y + H.degree z)
    {K : Finset W} (hK_out : ∀ z ∈ K, z ∉ C.verts)
    (hK_closed : ∀ x ∈ K, ∀ y, H.Adj x y → y ∉ C.verts → y ∈ K)
    {A_idx : Finset (Fin ℓ)} (hne : A_idx.Nonempty)
    (hA_def : ∀ i : Fin ℓ, i ∈ A_idx ↔ ∃ h ∈ K, H.Adj h (C.f i))
    (hA_no_consec : ∀ a ∈ A_idx, nextIdx a ∉ A_idx)
    {r s x_r x_s : Fin ℓ}
    (hr : r ∈ A_idx) (hs : s ∈ A_idx) (hrs : r ≠ s)
    (hP : HasKPath H C K 2 r s)
    (hxr : IsSegVertex H C A_idx hne r x_r) (hxs : IsSegVertex H C A_idx hne s x_s)
    {u₀ : W} (hu₀ : u₀ ∈ K) :
    (ℓ - (BSet H C x_r x_s).card) +
      (A_idx.card - (A_idx.filter (fun a => H.Adj u₀ (C.f a))).card) ≤ A_idx.card - 1 := by
  have hℓ := C.hm
  obtain ⟨hd_nxr, hle_nxr_s, hd_us, hle_us_xs, hd_nxs, hle_nxs_r, hd_ur_r⟩ :=
    bmsv5_seg_coords C hne hr hs hrs hxr hxs
  have hxr_ne_xs : x_r ≠ x_s := fun h => by
    have : cycDist (nextIdx r) x_r = cycDist (nextIdx r) x_s := congrArg _ h; omega
  have hxr_nadj_xs : ¬ H.Adj (C.f x_r) (C.f x_s) :=
    bmsv5_obs1_no_adj C hmax hK_out hne (by omega) hr hs hrs hP hxr hxs
  have hu₀_ne_xr : u₀ ≠ C.f x_r := fun h => hK_out u₀ hu₀ (h ▸ C.mem_verts.mpr ⟨x_r, rfl⟩)
  have hu₀_ne_xs : u₀ ≠ C.f x_s := fun h => hK_out u₀ hu₀ (h ▸ C.mem_verts.mpr ⟨x_s, rfl⟩)
  have hu₀_nadj_xr : ¬ H.Adj u₀ (C.f x_r) := fun h => hxr.1 ((hA_def x_r).mpr ⟨u₀, hu₀, h⟩)
  have hu₀_nadj_xs : ¬ H.Adj u₀ (C.f x_s) := fun h => hxs.1 ((hA_def x_s).mpr ⟨u₀, hu₀, h⟩)
  have hdeg_sum : Fintype.card W ≤ H.degree u₀ + H.degree (C.f x_r) + H.degree (C.f x_s) :=
    hsigma3 u₀ (C.f x_r) (C.f x_s) hu₀_ne_xr hu₀_ne_xs (fun h => hxr_ne_xs (C.inj h))
      hu₀_nadj_xr hu₀_nadj_xs hxr_nadj_xs
  have hdeg_u₀ : H.degree u₀ ≤ (K.card - 1) + (A_idx.filter (fun a => H.Adj u₀ (C.f a))).card := by
    have hsub : H.neighborFinset u₀ ⊆ (K.erase u₀) ∪ (A_idx.filter (fun a => H.Adj u₀ (C.f a))).image C.f := by
      intro y hy
      have hadj : H.Adj u₀ y := (H.mem_neighborFinset u₀ y).mp hy
      rw [Finset.mem_union]
      by_cases hyC : y ∈ C.verts
      · right
        obtain ⟨a, rfl⟩ := C.mem_verts.mp hyC
        refine Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨(hA_def a).mpr ⟨u₀, hu₀, hadj⟩, hadj⟩, rfl⟩
      · left
        exact Finset.mem_erase.mpr ⟨(H.ne_of_adj hadj).symm, hK_closed u₀ hu₀ y hadj hyC⟩
    have hle := Finset.card_le_card hsub
    have hdisj : Disjoint (K.erase u₀) ((A_idx.filter (fun a => H.Adj u₀ (C.f a))).image C.f) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hz2
      exact hK_out _ (Finset.mem_of_mem_erase hz1) (C.mem_verts.mpr ⟨a, rfl⟩)
    rw [H.card_neighborFinset_eq_degree, Finset.card_union_of_disjoint hdisj,
        Finset.card_erase_of_mem hu₀, Finset.card_image_of_injective _ C.inj] at hle
    exact hle
  let R1 := Finset.univ.filter (fun v : Fin ℓ => cycDist x_r v < cycDist x_r x_s ∧ H.Adj (C.f x_r) (C.f (nextIdx v)))
  let S1 := Finset.univ.filter (fun v : Fin ℓ => cycDist x_r v < cycDist x_r x_s ∧ H.Adj (C.f x_s) (C.f v))
  let R2 := Finset.univ.filter (fun v : Fin ℓ => cycDist x_s v < cycDist x_s x_r ∧ H.Adj (C.f x_r) (C.f v))
  let S2 := Finset.univ.filter (fun v : Fin ℓ => cycDist x_s v < cycDist x_s x_r ∧ H.Adj (C.f x_s) (C.f (nextIdx v)))
  have hB_eq : BSet H C x_r x_s = (R1 ∪ S1) ∪ (R2 ∪ S2) := by
    ext v; simp only [BSet, R1, S1, R2, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have hR1S1 : Disjoint R1 S1 := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    obtain ⟨harc, hxr_nv⟩ := (Finset.mem_filter.mp hv1).2
    obtain ⟨_, hxs_v⟩ := (Finset.mem_filter.mp hv2).2
    have hcoords := (cycDist_arc1_iff_base (nextIdx r) x_r x_s v (by omega)).mp harc
    exact bmsv5_obs3 C hmax hK_out hne hA_no_consec hr hs hrs hP hxr hxs hcoords.1 hcoords.2 hxr_nv hxs_v
  have hR2S2 : Disjoint R2 S2 := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    obtain ⟨harc, hxr_v⟩ := (Finset.mem_filter.mp hv1).2
    obtain ⟨_, hxs_nv⟩ := (Finset.mem_filter.mp hv2).2
    obtain ⟨hd_nxs', hle_nxs_r', hd_ur', hle_ur_xr', _, _, _⟩ :=
      bmsv5_seg_coords C hne hs hr hrs.symm hxs hxr
    have hcoords := (cycDist_arc1_iff_base (nextIdx s) x_s x_r v (by omega)).mp harc
    exact bmsv5_obs3 C hmax hK_out hne hA_no_consec hs hr hrs.symm hP.symm hxs hxr hcoords.1 hcoords.2 hxs_nv hxr_v
  have h12 : Disjoint (R1 ∪ S1) (R2 ∪ S2) := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    have hlt1 : cycDist x_r v < cycDist x_r x_s := by
      rcases Finset.mem_union.mp hv1 with h | h <;> exact (Finset.mem_filter.mp h).2.1
    have hlt2 : cycDist x_s v < cycDist x_s x_r := by
      rcases Finset.mem_union.mp hv2 with h | h <;> exact (Finset.mem_filter.mp h).2.1
    rcases cycDist_arc_dichotomy x_r x_s v hxr_ne_xs with ⟨_, hno⟩ | ⟨_, hno⟩
    · exact hno hlt2
    · exact hno hlt1
  have hB_card : (BSet H C x_r x_s).card = R1.card + S1.card + R2.card + S2.card := by
    rw [hB_eq, Finset.card_union_of_disjoint h12, Finset.card_union_of_disjoint hR1S1,
        Finset.card_union_of_disjoint hR2S2]; omega
  have hR_eq : R1.card + R2.card = (H.neighborFinset (C.f x_r) ∩ C.verts).card := by
    have hbi : (R1.image (fun v => C.f (nextIdx v))) ∪ (R2.image C.f) = H.neighborFinset (C.f x_r) ∩ C.verts := by
      ext z
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_inter, H.mem_neighborFinset, R1, R2,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨v, ⟨_, hadj⟩, rfl⟩ | ⟨v, ⟨_, hadj⟩, rfl⟩)
        · exact ⟨hadj, C.mem_verts.mpr ⟨nextIdx v, rfl⟩⟩
        · exact ⟨hadj, C.mem_verts.mpr ⟨v, rfl⟩⟩
      · rintro ⟨hadj, hzC⟩
        obtain ⟨k, rfl⟩ := C.mem_verts.mp hzC
        have hk_ne_xr : k ≠ x_r := fun h => H.loopless.irrefl (C.f x_r) (h ▸ hadj)
        have hk_ne_xs : k ≠ x_s := fun h => hxr_nadj_xs (h ▸ hadj)
        rcases cycDist_arc_dichotomy x_r x_s k hxr_ne_xs with ⟨hlt, _⟩ | ⟨hlt, _⟩
        · left
          refine ⟨prevIdx k, ⟨?_, by rw [nextIdx_prevIdx hℓ k]; exact hadj⟩, by rw [nextIdx_prevIdx hℓ k]⟩
          have hpos : 0 < cycDist x_r k := by
            by_contra h0; exact hk_ne_xr ((cycDist_eq_zero_iff x_r k).mp (by omega)).symm
          have h1 := cycDist_nextIdx_right hℓ x_r (prevIdx k) (by rw [nextIdx_prevIdx hℓ k]; exact hk_ne_xr)
          rw [nextIdx_prevIdx hℓ k] at h1; omega
        · right; exact ⟨k, ⟨hlt, hadj⟩, rfl⟩
    have hdisj_img : Disjoint (R1.image (fun v => C.f (nextIdx v))) (R2.image C.f) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      obtain ⟨v1, hv1, rfl⟩ := Finset.mem_image.mp hz1
      obtain ⟨v2, hv2, heq⟩ := Finset.mem_image.mp hz2
      have hv_eq : v2 = nextIdx v1 := C.inj heq
      obtain ⟨h1, _⟩ := (Finset.mem_filter.mp hv1).2
      obtain ⟨h2, hadj2⟩ := (Finset.mem_filter.mp hv2).2
      have hv2_ne_xs : v2 ≠ x_s := fun h => hxr_nadj_xs (h ▸ hadj2)
      have hv1_ne_pr : nextIdx v1 ≠ x_r := fun h =>
        H.ne_of_adj hadj2 (congrArg C.f (hv_eq.trans h).symm)
      have hnv1 := cycDist_nextIdx_right hℓ x_r v1 hv1_ne_pr
      have hlt_v2 : cycDist x_r v2 < cycDist x_r x_s := by
        rw [hv_eq, hnv1]
        have hne : cycDist x_r v1 + 1 ≠ cycDist x_r x_s := fun h =>
          hv2_ne_xs (hv_eq.trans (cycDist_eq_of_eq_mod (hnv1.trans h)))
        omega
      rcases cycDist_arc_dichotomy x_r x_s v2 hxr_ne_xs with ⟨_, hno⟩ | ⟨_, hno⟩
      · exact hno h2
      · exact hno hlt_v2
    have hinj1 : Function.Injective (fun v : Fin ℓ => C.f (nextIdx v)) :=
      C.inj.comp (nextIdx_injective hℓ)
    rw [← hbi, Finset.card_union_of_disjoint hdisj_img,
        Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ C.inj]
  have hS_eq : S1.card + S2.card = (H.neighborFinset (C.f x_s) ∩ C.verts).card := by
    have hbi : (S1.image C.f) ∪ (S2.image (fun v => C.f (nextIdx v))) = H.neighborFinset (C.f x_s) ∩ C.verts := by
      ext z
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_inter, H.mem_neighborFinset, S1, S2,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨v, ⟨_, hadj⟩, rfl⟩ | ⟨v, ⟨_, hadj⟩, rfl⟩)
        · exact ⟨hadj, C.mem_verts.mpr ⟨v, rfl⟩⟩
        · exact ⟨hadj, C.mem_verts.mpr ⟨nextIdx v, rfl⟩⟩
      · rintro ⟨hadj, hzC⟩
        obtain ⟨k, rfl⟩ := C.mem_verts.mp hzC
        have hk_ne_xs : k ≠ x_s := fun h => H.loopless.irrefl (C.f x_s) (h ▸ hadj)
        have hk_ne_xr : k ≠ x_r := fun h => hxr_nadj_xs (h ▸ hadj).symm
        rcases cycDist_arc_dichotomy x_r x_s k hxr_ne_xs with ⟨hlt, _⟩ | ⟨hlt, _⟩
        · left; exact ⟨k, ⟨hlt, hadj⟩, rfl⟩
        · right
          refine ⟨prevIdx k, ⟨?_, by rw [nextIdx_prevIdx hℓ k]; exact hadj⟩, by rw [nextIdx_prevIdx hℓ k]⟩
          have hpos : 0 < cycDist x_s k := by
            by_contra h0; exact hk_ne_xs ((cycDist_eq_zero_iff x_s k).mp (by omega)).symm
          have h1 := cycDist_nextIdx_right hℓ x_s (prevIdx k) (by rw [nextIdx_prevIdx hℓ k]; exact hk_ne_xs)
          rw [nextIdx_prevIdx hℓ k] at h1; omega
    have hdisj_img : Disjoint (S1.image C.f) (S2.image (fun v => C.f (nextIdx v))) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      obtain ⟨v1, hv1, rfl⟩ := Finset.mem_image.mp hz1
      obtain ⟨v2, hv2, heq⟩ := Finset.mem_image.mp hz2
      have hv_eq : v1 = nextIdx v2 := (C.inj heq).symm
      obtain ⟨h1, hadj1⟩ := (Finset.mem_filter.mp hv1).2
      obtain ⟨h2, _⟩ := (Finset.mem_filter.mp hv2).2
      have hv1_ne_xr : v1 ≠ x_r := fun h => hxr_nadj_xs (h ▸ hadj1).symm
      have hv2_ne_ps : nextIdx v2 ≠ x_s := fun h =>
        H.ne_of_adj hadj1 (congrArg C.f (hv_eq.trans h).symm)
      have hnv2 := cycDist_nextIdx_right hℓ x_s v2 hv2_ne_ps
      have hlt_v1 : cycDist x_s v1 < cycDist x_s x_r := by
        rw [hv_eq, hnv2]
        have hne : cycDist x_s v2 + 1 ≠ cycDist x_s x_r := fun h =>
          hv1_ne_xr (hv_eq.trans (cycDist_eq_of_eq_mod (hnv2.trans h)))
        omega
      rcases cycDist_arc_dichotomy x_r x_s v1 hxr_ne_xs with ⟨_, hno⟩ | ⟨_, hno⟩
      · exact hno hlt_v1
      · exact hno h1
    have hinj2 : Function.Injective (fun v : Fin ℓ => C.f (nextIdx v)) :=
      C.inj.comp (nextIdx_injective hℓ)
    rw [← hbi, Finset.card_union_of_disjoint hdisj_img,
        Finset.card_image_of_injective _ C.inj, Finset.card_image_of_injective _ hinj2]
  let R3 := H.neighborFinset (C.f x_r) \ C.verts
  let S3 := H.neighborFinset (C.f x_s) \ C.verts
  have hdeg_xr : H.degree (C.f x_r) = (H.neighborFinset (C.f x_r) ∩ C.verts).card + R3.card := by
    rw [← H.card_neighborFinset_eq_degree, ← Finset.card_inter_add_card_sdiff (H.neighborFinset (C.f x_r)) C.verts]
  have hdeg_xs : H.degree (C.f x_s) = (H.neighborFinset (C.f x_s) ∩ C.verts).card + S3.card := by
    rw [← H.card_neighborFinset_eq_degree, ← Finset.card_inter_add_card_sdiff (H.neighborFinset (C.f x_s)) C.verts]
  have hKR3 : Disjoint K R3 := by
    rw [Finset.disjoint_left]; intro z hzK hzR
    exact hxr.1 ((hA_def x_r).mpr ⟨z, hzK, ((H.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hzR).1).symm⟩)
  have hKS3 : Disjoint K S3 := by
    rw [Finset.disjoint_left]; intro z hzK hzS
    exact hxs.1 ((hA_def x_s).mpr ⟨z, hzK, ((H.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hzS).1).symm⟩)
  have hR3S3 : Disjoint R3 S3 := by
    rw [Finset.disjoint_left]; intro z hzR hzS
    have hz_out : z ∉ C.verts := (Finset.mem_sdiff.mp hzR).2
    have hz_notK : z ∉ K := fun h => Finset.disjoint_left.mp hKR3 h hzR
    have hxr_z : H.Adj (C.f x_r) z := (H.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hzR).1
    have hz_xs : H.Adj z (C.f x_s) := ((H.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hzS).1).symm
    exact bmsv5_obs1_no_path C hmax hK_out hne (by omega) hr hs hrs hP hxr hxs [z]
      (List.nodup_singleton z) (List.isChain_singleton z)
      (fun w hw => by rw [List.mem_singleton.mp hw]; exact hz_out)
      (fun w hw => by rw [List.mem_singleton.mp hw]; exact hz_notK)
      ⟨hxr_z, by simpa using hz_xs⟩
  have hout_card : K.card + R3.card + S3.card ≤ Fintype.card W - ℓ := by
    have hsub : K ∪ (R3 ∪ S3) ⊆ Finset.univ \ C.verts := by
      intro z hz
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.mp hz with hK | hRS
      · exact hK_out z hK
      · rcases Finset.mem_union.mp hRS with hR | hS
        · exact (Finset.mem_sdiff.mp hR).2
        · exact (Finset.mem_sdiff.mp hS).2
    have hle := Finset.card_le_card hsub
    have hsdiff := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C.verts)
    rw [Finset.card_univ, C.card_verts] at hsdiff
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hKR3, hKS3⟩),
        Finset.card_union_of_disjoint hR3S3] at hle
    omega
  have hB_le_ℓ : (BSet H C x_r x_s).card ≤ ℓ := by
    have := Finset.card_le_univ (BSet H C x_r x_s); rwa [Fintype.card_fin] at this
  have hfilt_le : (A_idx.filter (fun a => H.Adj u₀ (C.f a))).card ≤ A_idx.card :=
    Finset.card_filter_le _ _
  have hA_pos : 1 ≤ A_idx.card := Finset.card_pos.mpr hne
  have hK_pos : 1 ≤ K.card := Finset.card_pos.mpr ⟨u₀, hu₀⟩
  have hℓ_le_W : ℓ ≤ Fintype.card W := by
    have := Finset.card_le_univ C.verts; rwa [C.card_verts] at this
  omega

/-- **BMSV L593–610**: Every `u₀ ∈ K` is adjacent to all but at most 1 vertex of `A_idx`,
hence `HasKPath H C K 2 i j` holds for ALL distinct `i, j ∈ A_idx`, and `nextIdx (nextIdx a) ∉ A_idx`! -/
lemma bmsv5_all_hasKPath2 (H : SimpleGraph W) [DecidableRel H.Adj]
    {ℓ : ℕ} (C : CycleVec H ℓ)
    (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    (hsigma3 : ∀ x y z : W, x ≠ y → x ≠ z → y ≠ z →
      ¬ H.Adj x y → ¬ H.Adj x z → ¬ H.Adj y z →
      Fintype.card W ≤ H.degree x + H.degree y + H.degree z)
    {K : Finset W} (hK_ge2 : 2 ≤ K.card)
    (hK_out : ∀ z ∈ K, z ∉ C.verts)
    (hK_closed : ∀ x ∈ K, ∀ y, H.Adj x y → y ∉ C.verts → y ∈ K)
    (hK_path : ∀ x ∈ K, ∀ y ∈ K, ∃ P : List W, ∃ hne : P ≠ [], P.Nodup ∧ P.IsChain H.Adj ∧
      (∀ z ∈ P, z ∈ K) ∧ P.head hne = x ∧ P.getLast hne = y)
    {A_idx : Finset (Fin ℓ)} (hA_ge2 : 2 ≤ A_idx.card)
    (hA_def : ∀ i : Fin ℓ, i ∈ A_idx ↔ ∃ h ∈ K, H.Adj h (C.f i))
    (hA_no_consec : ∀ a ∈ A_idx, nextIdx a ∉ A_idx)
    {r₀ s₀ : Fin ℓ} (hr₀ : r₀ ∈ A_idx) (hs₀ : s₀ ∈ A_idx) (hr₀s₀ : r₀ ≠ s₀)
    (hP₀ : HasKPath H C K 2 r₀ s₀) :
    (∀ i ∈ A_idx, ∀ j ∈ A_idx, i ≠ j → HasKPath H C K 2 i j) ∧
    (∀ a ∈ A_idx, nextIdx (nextIdx a) ∉ A_idx) := by
  have hℓ := C.hm
  have hne : A_idx.Nonempty := ⟨r₀, hr₀⟩
  have hKPath1 : ∀ i ∈ A_idx, ∀ j ∈ A_idx, HasKPath H C K 1 i j := by
    intro i hi j hj
    obtain ⟨h1, hh1K, hh1i⟩ := (hA_def i).mp hi
    obtain ⟨h2, hh2K, hh2j⟩ := (hA_def j).mp hj
    obtain ⟨P, hneP, hndP, hchP, hPK, hhdP, hltP⟩ := hK_path h1 hh1K h2 hh2K
    exact ⟨P, hneP, List.length_pos_of_ne_nil hneP, hndP, hchP, hPK, hhdP ▸ hh1i.symm, hltP ▸ hh2j⟩
  have hur := isSegVertex_nextIdx C A_idx hne hr₀ (hA_no_consec r₀ hr₀)
  have hus := isSegVertex_nextIdx C A_idx hne hs₀ (hA_no_consec s₀ hs₀)
  have hur_ne_us : nextIdx r₀ ≠ nextIdx s₀ := fun h => hr₀s₀ (nextIdx_injective hℓ h)
  have hmiss : ∀ i ∈ (A_idx.erase r₀).erase s₀,
      i ∉ BSet H C (nextIdx r₀) (nextIdx s₀) ∨ nextIdx i ∉ BSet H C (nextIdx r₀) (nextIdx s₀) := by
    intro i hi
    have hi_ne_s₀ : i ≠ s₀ := (Finset.mem_erase.mp hi).1
    have hi_er : i ∈ A_idx.erase r₀ := (Finset.mem_erase.mp hi).2
    have hi_ne_r₀ : i ≠ r₀ := (Finset.mem_erase.mp hi_er).1
    have hiA : i ∈ A_idx := (Finset.mem_erase.mp hi_er).2
    have hui := isSegVertex_nextIdx C A_idx hne hiA (hA_no_consec i hiA)
    have hno_ur_ui : ¬ H.Adj (C.f (nextIdx r₀)) (C.f (nextIdx i)) :=
      bmsv5_obs1_no_adj C hmax hK_out hne (by omega) hr₀ hiA hi_ne_r₀.symm (hKPath1 r₀ hr₀ i hiA) hur hui
    have hno_us_ui : ¬ H.Adj (C.f (nextIdx s₀)) (C.f (nextIdx i)) :=
      bmsv5_obs1_no_adj C hmax hK_out hne (by omega) hs₀ hiA hi_ne_s₀.symm (hKPath1 s₀ hs₀ i hiA) hus hui
    rcases cycDist_arc_dichotomy (nextIdx r₀) (nextIdx s₀) i hur_ne_us with ⟨harc, _⟩ | ⟨harc, _⟩
    · by_cases hiB : i ∈ BSet H C (nextIdx r₀) (nextIdx s₀)
      · right
        have h1 := (mem_BSet_arc1 C hur_ne_us harc).mp hiB
        have hus_i : H.Adj (C.f (nextIdx s₀)) (C.f i) := h1.resolve_left hno_ur_ui
        have hni_ne_ur : nextIdx i ≠ nextIdx r₀ := fun h => hi_ne_r₀ (nextIdx_injective hℓ h)
        have hni_ne_us : nextIdx i ≠ nextIdx s₀ := fun h => hi_ne_s₀ (nextIdx_injective hℓ h)
        have hd_ni := cycDist_nextIdx_right hℓ (nextIdx r₀) i hni_ne_ur
        have harc_ni : cycDist (nextIdx r₀) (nextIdx i) < cycDist (nextIdx r₀) (nextIdx s₀) := by
          have hne' : cycDist (nextIdx r₀) i + 1 ≠ cycDist (nextIdx r₀) (nextIdx s₀) := fun h =>
            hni_ne_us (cycDist_eq_of_eq_mod (hd_ni.trans h))
          omega
        rw [mem_BSet_arc1 C hur_ne_us harc_ni]
        push Not
        refine ⟨fun hadj => ?_, hno_us_ui⟩
        exact bmsv5_obs4 C hmax hK_out hne hA_no_consec hr₀ hs₀ hr₀s₀ hP₀ hur hus
          (by rw [cycDist_self]; exact Nat.zero_le _) (by omega) hadj hus_i
      · exact Or.inl hiB
    · by_cases hiB : i ∈ BSet H C (nextIdx r₀) (nextIdx s₀)
      · right
        have h1 := (mem_BSet_arc2 C hur_ne_us harc).mp hiB
        have hur_i : H.Adj (C.f (nextIdx r₀)) (C.f i) := h1.resolve_right hno_us_ui
        have hni_ne_us : nextIdx i ≠ nextIdx s₀ := fun h => hi_ne_s₀ (nextIdx_injective hℓ h)
        have hni_ne_ur : nextIdx i ≠ nextIdx r₀ := fun h => hi_ne_r₀ (nextIdx_injective hℓ h)
        have hd_ni := cycDist_nextIdx_right hℓ (nextIdx s₀) i hni_ne_us
        have harc_ni : cycDist (nextIdx s₀) (nextIdx i) < cycDist (nextIdx s₀) (nextIdx r₀) := by
          have hne' : cycDist (nextIdx s₀) i + 1 ≠ cycDist (nextIdx s₀) (nextIdx r₀) := fun h =>
            hni_ne_ur (cycDist_eq_of_eq_mod (hd_ni.trans h))
          omega
        rw [mem_BSet_arc2 C hur_ne_us harc_ni]
        push Not
        refine ⟨hno_ur_ui, fun hadj => ?_⟩
        exact bmsv5_obs4 C hmax hK_out hne hA_no_consec hs₀ hr₀ hr₀s₀.symm hP₀.symm hus hur
          (by rw [cycDist_self]; exact Nat.zero_le _) (by omega) hadj hur_i
      · exact Or.inl hiB
  have hmiss_card : A_idx.card - 2 ≤ ℓ - (BSet H C (nextIdx r₀) (nextIdx s₀)).card := by
    let f : Fin ℓ → Fin ℓ := fun i => if i ∈ BSet H C (nextIdx r₀) (nextIdx s₀) then nextIdx i else i
    have hinj : Set.InjOn f ↑((A_idx.erase r₀).erase s₀) := by
      intro a ha b hb hab
      have haA : a ∈ A_idx := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha)
      have hbA : b ∈ A_idx := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb)
      dsimp only [f] at hab
      split_ifs at hab with haB hbB hbB
      · exact nextIdx_injective hℓ hab
      · exact False.elim (hA_no_consec a haA (hab ▸ hbA))
      · exact False.elim (hA_no_consec b hbA (hab.symm ▸ haA))
      · exact hab
    have hsub : ((A_idx.erase r₀).erase s₀).image f ⊆ Finset.univ \ BSet H C (nextIdx r₀) (nextIdx s₀) := by
      intro z hz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [f]
      split_ifs with hiB
      · exact (hmiss i hi).resolve_left (not_not.mpr hiB)
      · exact hiB
    have hle := Finset.card_le_card hsub
    have hsdiff := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (BSet H C (nextIdx r₀) (nextIdx s₀)))
    rw [Finset.card_univ, Fintype.card_fin] at hsdiff
    rw [Finset.card_image_of_injOn hinj,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hr₀s₀.symm, hs₀⟩),
        Finset.card_erase_of_mem hr₀] at hle
    omega
  have hu₀_miss1 : ∀ u₀ ∈ K, A_idx.card - (A_idx.filter (fun a => H.Adj u₀ (C.f a))).card ≤ 1 := by
    intro u₀ hu₀
    have hm := bmsv5_master_counting H C hmax hsigma3 hK_out hK_closed hne hA_def hA_no_consec
      hr₀ hs₀ hr₀s₀ hP₀ hur hus hu₀
    omega
  have hall2 : ∀ i ∈ A_idx, ∀ j ∈ A_idx, i ≠ j → HasKPath H C K 2 i j := by
    intro i hi j hj hij
    obtain ⟨h1, hh1K, h2, hh2K, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < K.card)
    have hdeg_hit : ∀ h ∈ K, H.Adj h (C.f i) ∨ H.Adj h (C.f j) := by
      intro h hh
      by_contra hboth; push Not at hboth
      have hsub : ({i, j} : Finset (Fin ℓ)) ⊆ A_idx \ A_idx.filter (fun a => H.Adj h (C.f a)) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_sdiff, Finset.mem_filter]
        rcases hx with rfl | rfl
        · exact ⟨hi, fun hc => hboth.1 hc.2⟩
        · exact ⟨hj, fun hc => hboth.2 hc.2⟩
      have hle := Finset.card_le_card hsub
      have hsdiff := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun a => H.Adj h (C.f a)) A_idx)
      rw [Finset.card_pair hij] at hle
      have := hu₀_miss1 h hh; omega
    have hex_pair : ∃ x ∈ K, ∃ y ∈ K, x ≠ y ∧ H.Adj x (C.f i) ∧ H.Adj y (C.f j) := by
      rcases hdeg_hit h1 hh1K with h1i | h1j
      · rcases hdeg_hit h2 hh2K with h2i | h2j
        · obtain ⟨hy, hhyK, hhyj⟩ := (hA_def j).mp hj
          by_cases hy1 : hy = h1
          · exact ⟨h2, hh2K, h1, hh1K, h12.symm, h2i, hy1 ▸ hhyj⟩
          · exact ⟨h1, hh1K, hy, hhyK, Ne.symm hy1, h1i, hhyj⟩
        · exact ⟨h1, hh1K, h2, hh2K, h12, h1i, h2j⟩
      · obtain ⟨hx, hhxK, hhxi⟩ := (hA_def i).mp hi
        by_cases hx1 : hx = h1
        · rcases hdeg_hit h2 hh2K with h2i | h2j
          · exact ⟨h2, hh2K, h1, hh1K, h12.symm, h2i, h1j⟩
          · exact ⟨h1, hh1K, h2, hh2K, h12, hx1 ▸ hhxi, h2j⟩
        · exact ⟨hx, hhxK, h1, hh1K, hx1, hhxi, h1j⟩
    obtain ⟨x, hxK, y, hyK, hxy, hxi, hyj⟩ := hex_pair
    obtain ⟨P, hneP, hndP, hchP, hPK, hhdP, hltP⟩ := hK_path x hxK y hyK
    have hP2 : 2 ≤ P.length := by
      by_contra hlt
      have hlen1 : P.length = 1 := by have := List.length_pos_of_ne_nil hneP; omega
      cases P with
      | nil => exact hneP rfl
      | cons z zs =>
        cases zs with
        | nil => simp only [List.head_cons, List.getLast_singleton] at hhdP hltP; exact hxy (hhdP.symm.trans hltP)
        | cons _ _ => simp at hlen1
    exact ⟨P, hneP, hP2, hndP, hchP, hPK, hhdP ▸ hxi.symm, hltP ▸ hyj⟩
  have hnogap1 : ∀ a ∈ A_idx, nextIdx (nextIdx a) ∉ A_idx := by
    intro a ha hna2
    have hne_a : a ≠ nextIdx (nextIdx a) := fun h => by
      have h1 : cycDist a (nextIdx a) = 1 := by
        have := cycDist_nextIdx_right hℓ a a (nextIdx_ne_self hℓ a); rw [cycDist_self] at this; exact this
      have h2 : cycDist (nextIdx a) a = 1 := by
        have := cycDist_nextIdx_right hℓ (nextIdx a) (nextIdx a) (nextIdx_ne_self hℓ (nextIdx a))
        rw [cycDist_self, ← h] at this; exact this
      have h3 := cycDist_add_symm a (nextIdx a) (nextIdx_ne_self hℓ a).symm; omega
    obtain ⟨P, hneP, hP2, hndP, hchP, hPK, hhdP, hltP⟩ := hall2 a ha (nextIdx (nextIdx a)) hna2 hne_a
    let pC := arcFwd C (nextIdx (nextIdx a)) a
    have hneC : pC ≠ [] := by intro h; have := congrArg List.length h; simp [pC, arcFwd_length] at this
    have hd_a2 : cycDist a (nextIdx (nextIdx a)) = 2 := by
      have h1 : cycDist a (nextIdx a) = 1 := by
        have := cycDist_nextIdx_right hℓ a a (nextIdx_ne_self hℓ a); rw [cycDist_self] at this; exact this
      have h2 := cycDist_nextIdx_right hℓ a (nextIdx a) (Ne.symm hne_a)
      omega
    have hd_sym := cycDist_add_symm a (nextIdx (nextIdx a)) hne_a
    let L := P ++ pC
    have hlenL : L.length = P.length + (ℓ - 1) := by simp only [L, pC, List.length_append, arcFwd_length]; omega
    have hneL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL; omega
    have hndL : L.Nodup := List.nodup_append.mpr ⟨hndP, arcFwd_nodup C _ _,
      fun x hx y hy hxy => hK_out x (hPK x hx) (hxy ▸ mem_arcFwd_verts C _ _ hy)⟩
    have hchL : L.IsChain H.Adj :=
      isChain_append_of_adj hchP (arcFwd_isChain C _ _) hneP hneC
        (by rw [arcFwd_head]; exact hltP)
    have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
      rw [show L.getLast hneL = C.f a by dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hneC]; exact arcFwd_getLast C _ _,
          head_of_eq_append hneL hneP rfl]
      exact hhdP
    exact (hmax L.length (by omega)).false (CycleVec.ofList L (by omega) hndL hchL hwrapL)
  exact ⟨hall2, hnogap1⟩

/-- **BMSV Observation (7)** (L613–618) -/
lemma bmsv5_obs7 (H : SimpleGraph W) [DecidableRel H.Adj]
    {ℓ : ℕ} (C : CycleVec H ℓ)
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
    {r s x_r x_s : Fin ℓ}
    (hr : r ∈ A_idx) (hs : s ∈ A_idx) (hrs : r ≠ s)
    (hxr : IsSegVertex H C A_idx hne r x_r) (hxs : IsSegVertex H C A_idx hne s x_s)
    {v₁ v₂ : Fin ℓ} (hv12 : v₁ ≠ v₂)
    (hv1_notu : ∀ i ∈ A_idx, i ≠ r → i ≠ s → v₁ ≠ nextIdx i)
    (hv2_notu : ∀ i ∈ A_idx, i ≠ r → i ≠ s → v₂ ≠ nextIdx i)
    (hv1_out : v₁ ∉ BSet H C x_r x_s)
    (hv2_out : v₂ ∉ BSet H C x_r x_s) : False := by
  have hℓ := C.hm
  obtain ⟨u₀, hu₀⟩ := hKne
  have hm := bmsv5_master_counting H C hmax hsigma3 hK_out hK_closed hne hA_def hA_no_consec
    hr hs hrs (hall2 r hr s hs hrs) hxr hxs hu₀
  have hxr_ne_xs : x_r ≠ x_s := fun h => by
    have := bmsv5_seg_coords C hne hr hs hrs hxr hxs
    have heq : cycDist (nextIdx r) x_r = cycDist (nextIdx r) x_s := congrArg _ h; omega
  let U : Finset (Fin ℓ) := ((A_idx.erase r).erase s).image nextIdx
  have hU_card : U.card = A_idx.card - 2 := by
    rw [Finset.card_image_of_injective _ (nextIdx_injective hℓ),
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hrs.symm, hs⟩),
        Finset.card_erase_of_mem hr]
    omega
  have hU_out : U ⊆ Finset.univ \ BSet H C x_r x_s := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    have his : i ≠ s := (Finset.mem_erase.mp hi).1
    have hir : i ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have hiA : i ∈ A_idx := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2
    have hui := isSegVertex_nextIdx C A_idx hne hiA (hA_no_consec i hiA)
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases cycDist_arc_dichotomy x_r x_s (nextIdx i) hxr_ne_xs with ⟨harc, _⟩ | ⟨harc, _⟩
    · rw [mem_BSet_arc1 C hxr_ne_xs harc]; push Not
      exact ⟨bmsv5_obs2_no_adj_us_next C hmax hK_out hne hA_no_consec hr hiA hir.symm (hall2 r hr i hiA hir.symm) hxr,
             bmsv5_obs1_no_adj C hmax hK_out hne (by omega) hs hiA his.symm (hall2 s hs i hiA his.symm) hxs hui⟩
    · rw [mem_BSet_arc2 C hxr_ne_xs harc]; push Not
      exact ⟨bmsv5_obs1_no_adj C hmax hK_out hne (by omega) hr hiA hir.symm (hall2 r hr i hiA hir.symm) hxr hui,
             bmsv5_obs2_no_adj_us_next C hmax hK_out hne hA_no_consec hs hiA his.symm (hall2 s hs i hiA his.symm) hxs⟩
  have hv1_notU : v₁ ∉ U := by
    intro hm; obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hm
    exact hv1_notu i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
      (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1 heq.symm
  have hv2_notU : v₂ ∉ U := by
    intro hm; obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hm
    exact hv2_notu i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
      (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1 heq.symm
  have hsub : insert v₁ (insert v₂ U) ⊆ Finset.univ \ BSet H C x_r x_s := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv1_out⟩
    · rcases Finset.mem_insert.mp hz' with rfl | hzU
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv2_out⟩
      · exact hU_out hzU
  have hle := Finset.card_le_card hsub
  have hsdiff := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (BSet H C x_r x_s))
  rw [Finset.card_univ, Fintype.card_fin] at hsdiff
  rw [Finset.card_insert_of_notMem (by simp [hv12, hv1_notU]),
      Finset.card_insert_of_notMem hv2_notU, hU_card] at hle
  have hA_ge2 : 2 ≤ A_idx.card := by
    have hsub2 : ({r, s} : Finset (Fin ℓ)) ⊆ A_idx := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl; exact hr; exact hs
    have hc := Finset.card_le_card hsub2
    rwa [Finset.card_pair hrs] at hc
  omega

omit [Fintype W] in
/-- **BMSV Observations (8) & (9) Unified Splice** (L622–633) -/
lemma bmsv5_obs89_splice {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ)
    (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    {K : Finset W} (hK_out : ∀ z ∈ K, z ∉ C.verts)
    {s s' p v q : Fin ℓ}
    (hP : HasKPath H C K 2 s s')
    (h_pv : cycDist s' p < cycDist s' v)
    (h_vs : cycDist s' v ≤ cycDist s' s)
    (h_su : cycDist s' s < cycDist s' (nextIdx s))
    (h_uq : cycDist s' (nextIdx s) ≤ cycDist s' q)
    (h_len : ℓ - 1 ≤ (cycDist s' p + 1) + (cycDist s' q - cycDist s' (nextIdx s) + 1) + (cycDist s' s - cycDist s' v + 1))
    (hus_v : H.Adj (C.f (nextIdx s)) (C.f v))
    (hq_p : H.Adj (C.f q) (C.f p)) : False := by
  have hℓ := C.hm
  obtain ⟨P, hneP, hPlen, hPnd, hPch, hPK, hPhd, hPlt⟩ := hP
  let a1 := arcFwd C s' p
  let a2 := arcRev C q (nextIdx s)
  let a3 := arcFwd C v s
  have hne1 : a1 ≠ [] := by intro h; have := congrArg List.length h; simp [a1, arcFwd_length] at this
  have hne2 : a2 ≠ [] := by intro h; have := congrArg List.length h; simp [a2, arcRev_length] at this
  have hne3 : a3 ≠ [] := by intro h; have := congrArg List.length h; simp [a3, arcFwd_length] at this
  have ht2 := cycDist_add_of_le s' (nextIdx s) q h_uq
  have ht3 := cycDist_add_of_le s' v s h_vs
  let L : List W := P ++ a1 ++ a2 ++ a3
  have hlenL : L.length = P.length + (cycDist s' p + 1) + (cycDist (nextIdx s) q + 1) + (cycDist v s + 1) := by
    simp only [L, a1, a2, a3, List.length_append, arcFwd_length, arcRev_length]
  have hneL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL
  have hndL : L.Nodup := by
    have heq : L = ([P, a1, a2, a3]).flatten := by simp [L, List.append_assoc]
    rw [heq]
    apply nodup_concat_of_pairwise_disj
    · intro B hB; simp at hB
      rcases hB with rfl | rfl | rfl | rfl
      · exact hPnd
      · exact arcFwd_nodup C _ _
      · exact arcRev_nodup C _ _
      · exact arcFwd_nodup C _ _
    · have hd0 : cycDist s' s' = 0 := cycDist_self _
      have hi1 := arcFwd_in_interval C (base := s') (p := s') (q := p) (by rw [hd0]; exact Nat.zero_le _)
      have hi2 := arcRev_in_interval C (base := s') (p := nextIdx s) (q := q) h_uq
      have hi3 := arcFwd_in_interval C (base := s') (p := v) (q := s) h_vs
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true]
      exact ⟨⟨list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcFwd_verts C _ _ hz),
              list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcRev_verts C _ _ hz),
              list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcFwd_verts C _ _ hz)⟩,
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
      (by rw [List.getLast_append_of_ne_nil _ hne1]; simp only [a1, a2, arcFwd_getLast, arcRev_head]; exact hq_p.symm)
  have hcL : L.IsChain H.Adj :=
    isChain_append_of_adj hc2 (arcFwd_isChain C _ _)
      (List.append_ne_nil_of_right_ne_nil _ hne2) hne3
      (by rw [List.getLast_append_of_ne_nil _ hne2]; simp only [a2, a3, arcRev_getLast, arcFwd_head]; exact hus_v)
  have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
    have hlast : L.getLast hneL = C.f s := by
      dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hne3]; exact arcFwd_getLast C _ _
    have hhead : L.head hneL = P.head hneP :=
      head_of_eq_append hneL hneP (R := a1 ++ (a2 ++ a3)) (by simp only [L, List.append_assoc])
    rw [hlast, hhead]; exact hPhd
  exact (hmax L.length (by omega)).false (CycleVec.ofList L (by omega) hndL hcL hwrapL)

omit [Fintype W] in
/-- **BMSV Observation (10) Unified Splice** (L634–640) -/
lemma bmsv5_obs10_splice {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ)
    (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    {K : Finset W} (hK_out : ∀ z ∈ K, z ∉ C.verts)
    {s s' v q : Fin ℓ}
    (hP : HasKPath H C K 2 s s')
    (h_vnv : cycDist s' v < cycDist s' (nextIdx v))
    (h_nvs : cycDist s' (nextIdx v) ≤ cycDist s' s)
    (h_su : cycDist s' s < cycDist s' (nextIdx s))
    (h_uq : cycDist s' (nextIdx s) ≤ cycDist s' q)
    (h_len : ℓ - 1 ≤ (cycDist s' v + 1) + (cycDist s' q - cycDist s' (nextIdx s) + 1) + (cycDist s' s - cycDist s' (nextIdx v) + 1))
    (hus_v : H.Adj (C.f (nextIdx s)) (C.f v))
    (hq_nv : H.Adj (C.f q) (C.f (nextIdx v))) : False := by
  have hℓ := C.hm
  obtain ⟨P, hneP, hPlen, hPnd, hPch, hPK, hPhd, hPlt⟩ := hP
  let a1 := arcFwd C s' v
  let a2 := arcFwd C (nextIdx s) q
  let a3 := arcFwd C (nextIdx v) s
  have hne1 : a1 ≠ [] := by intro h; have := congrArg List.length h; simp [a1, arcFwd_length] at this
  have hne2 : a2 ≠ [] := by intro h; have := congrArg List.length h; simp [a2, arcFwd_length] at this
  have hne3 : a3 ≠ [] := by intro h; have := congrArg List.length h; simp [a3, arcFwd_length] at this
  have ht2 := cycDist_add_of_le s' (nextIdx s) q h_uq
  have ht3 := cycDist_add_of_le s' (nextIdx v) s h_nvs
  let L : List W := P ++ a1 ++ a2 ++ a3
  have hlenL : L.length = P.length + (cycDist s' v + 1) + (cycDist (nextIdx s) q + 1) + (cycDist (nextIdx v) s + 1) := by
    simp only [L, a1, a2, a3, List.length_append, arcFwd_length]
  have hneL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL
  have hndL : L.Nodup := by
    have heq : L = ([P, a1, a2, a3]).flatten := by simp [L, List.append_assoc]
    rw [heq]
    apply nodup_concat_of_pairwise_disj
    · intro B hB; simp at hB
      rcases hB with rfl | rfl | rfl | rfl
      · exact hPnd
      · exact arcFwd_nodup C _ _
      · exact arcFwd_nodup C _ _
      · exact arcFwd_nodup C _ _
    · have hd0 : cycDist s' s' = 0 := cycDist_self _
      have hi1 := arcFwd_in_interval C (base := s') (p := s') (q := v) (by rw [hd0]; exact Nat.zero_le _)
      have hi2 := arcFwd_in_interval C (base := s') (p := nextIdx s) (q := q) h_uq
      have hi3 := arcFwd_in_interval C (base := s') (p := nextIdx v) (q := s) h_nvs
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true]
      exact ⟨⟨list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcFwd_verts C _ _ hz),
              list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcFwd_verts C _ _ hz),
              list_disjoint_of_K C hK_out hPK (fun z hz => mem_arcFwd_verts C _ _ hz)⟩,
             ⟨disj_of_cycDist_intervals C hi1 hi2 (by omega),
              disj_of_cycDist_intervals C hi1 hi3 (by omega)⟩,
             disj_of_cycDist_intervals C hi2 hi3 (by omega),
             fun _ h => False.elim h⟩
  have hc1 : (P ++ a1).IsChain H.Adj :=
    isChain_append_of_adj hPch (arcFwd_isChain C _ _) hneP hne1
      (by simp only [a1, arcFwd_head]; exact hPlt)
  have hc2 : (P ++ a1 ++ a2).IsChain H.Adj :=
    isChain_append_of_adj hc1 (arcFwd_isChain C _ _)
      (List.append_ne_nil_of_right_ne_nil _ hne1) hne2
      (by rw [List.getLast_append_of_ne_nil _ hne1]; simp only [a1, a2, arcFwd_getLast, arcFwd_head]; exact hus_v.symm)
  have hcL : L.IsChain H.Adj :=
    isChain_append_of_adj hc2 (arcFwd_isChain C _ _)
      (List.append_ne_nil_of_right_ne_nil _ hne2) hne3
      (by rw [List.getLast_append_of_ne_nil _ hne2]; simp only [a2, a3, arcFwd_getLast, arcFwd_head]; exact hq_nv)
  have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
    have hlast : L.getLast hneL = C.f s := by
      dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hne3]; exact arcFwd_getLast C _ _
    have hhead : L.head hneL = P.head hneP :=
      head_of_eq_append hneL hneP (R := a1 ++ (a2 ++ a3)) (by simp only [L, List.append_assoc])
    rw [hlast, hhead]; exact hPhd
  exact (hmax L.length (by omega)).false (CycleVec.ofList L (by omega) hndL hcL hwrapL)

end BMSV5Part2

end WOWII190
