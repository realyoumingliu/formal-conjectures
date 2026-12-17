import WOWII190.HoaLemma9Final
import WOWII190.HoaLemma8

namespace WOWII190

open SimpleGraph Finset Classical

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- **Vu Dinh Hoa (DMGT 18, 1998, Theorem 1 — Full 0-Sorry)**:
Let `H` be a 1-tough non-Hamiltonian graph (`ℓ < |W|`, max cycle length `ℓ`) with `σ₃ ≥ |W|`,
every longest cycle dominating (BMSV Theorem 5), and a seed outside vertex of degree `≥ σ₃ / 3`.
Then there exists an independent set `I : Finset W` such that:
  1. `σ₃ + 5 ≤ I.card + Fintype.card W`  (i.e. `|I| ≥ σ₃ − n + 5`),
  2. `2 * (Finset.univ.filter (fun w => ∃ x ∈ I, H.Adj x w)).card + 2 ≤ ℓ`. -/
theorem hoa_theorem1 (H : SimpleGraph W) [DecidableRel H.Adj]
    (htough : IsOneTough H)
    {ℓ σ₃ : ℕ} (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    (hdom_all : ∀ C₀ : CycleVec H ℓ, ∀ x ∉ C₀.verts, ∀ y ∉ C₀.verts, ¬ H.Adj x y)
    (hℓ_lt : ℓ < Fintype.card W)
    (hσ3_ge : Fintype.card W ≤ σ₃)
    (hsigma3 : ∀ x y z : W, x ≠ y → x ≠ z → y ≠ z →
      ¬ H.Adj x y → ¬ H.Adj x z → ¬ H.Adj y z →
      σ₃ ≤ H.degree x + H.degree y + H.degree z)
    (hseed : ∃ (C₀ : CycleVec H ℓ) (v₀ : W), v₀ ∉ C₀.verts ∧ σ₃ ≤ 3 * H.degree v₀) :
    ∃ I : Finset W,
      (∀ x ∈ I, ∀ y ∈ I, ¬ H.Adj x y) ∧
      σ₃ + 5 ≤ I.card + Fintype.card W ∧
      2 * (Finset.univ.filter (fun w : W => ∃ x ∈ I, H.Adj x w)).card + 2 ≤ ℓ := by
  obtain ⟨C, v, hv, _, hμ_ge, hS_ge⟩ :=
    hoa_lemma9_s_ge H htough hmax hdom_all hℓ_lt hσ3_ge hsigma3 hseed
  have hℓ := C.hm
  have hdegv2 : 2 ≤ H.degree v := by omega
  have hdom : ∀ x ∉ C.verts, ∀ y ∉ C.verts, ¬ H.Adj x y := hdom_all C
  have hsigma3_n : ∀ x y z : W, x ≠ y → x ≠ z → y ≠ z →
      ¬ H.Adj x y → ¬ H.Adj x z → ¬ H.Adj y z →
      Fintype.card W ≤ H.degree x + H.degree y + H.degree z :=
    fun x y z h1 h2 h3 h4 h5 h6 => hσ3_ge.trans (hsigma3 x y z h1 h2 h3 h4 h5 h6)
  let S_idx := Finset.univ.filter (fun i : Fin ℓ => H.Adj v (C.f (prevIdx i)) ∧ H.Adj v (C.f (nextIdx i)))
  let X_idx := Finset.univ.filter (fun i : Fin ℓ => H.Adj v (C.f i) ∨ ∃ u ∈ S_idx, H.Adj (C.f u) (C.f i))
  change σ₃ + 4 ≤ S_idx.card + Fintype.card W at hS_ge
  have hL8 : 2 * X_idx.card + 2 ≤ ℓ :=
    hoa_lemma8_len_ge_two_X_add_two H htough C hmax hdom hsigma3_n hv hdegv2
  have hL3 := bmsv_lemma8_indep H C hmax hdom hsigma3_n hv hdegv2
  let I : Finset W := insert v (S_idx.image C.f)
  have hv_not_img : v ∉ S_idx.image C.f := by
    intro hm; obtain ⟨u, _, hue⟩ := Finset.mem_image.mp hm
    exact hv (hue ▸ C.mem_verts.mpr ⟨u, rfl⟩)
  have hI_card : I.card = S_idx.card + 1 := by
    rw [Finset.card_insert_of_notMem hv_not_img, Finset.card_image_of_injective _ C.inj]
  have hS_in_L3 : ∀ u ∈ S_idx, C.f u ∈ Finset.univ \ C.verts ∪
      (Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a))).image (fun a => C.f (nextIdx a)) := by
    intro u hu
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨prevIdx u, ?_, by rw [nextIdx_prevIdx hℓ]⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.1⟩
  have hv_in_L3 : v ∈ Finset.univ \ C.verts ∪
      (Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a))).image (fun a => C.f (nextIdx a)) :=
    Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩)
  have hI_indep : ∀ x ∈ I, ∀ y ∈ I, ¬ H.Adj x y := by
    intro x hx y hy
    have hmem : ∀ z ∈ I, z ∈ Finset.univ \ C.verts ∪
        (Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a))).image (fun a => C.f (nextIdx a)) := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hv_in_L3
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz'
        exact hS_in_L3 u hu
    exact hL3 x (hmem x hx) y (hmem y hy)
  have hNI_sub : Finset.univ.filter (fun w : W => ∃ x ∈ I, H.Adj x w) ⊆ X_idx.image C.f := by
    intro w hw
    obtain ⟨x, hxI, hxw⟩ := (Finset.mem_filter.mp hw).2
    have hwC : w ∈ C.verts := by
      by_contra hw_out
      have hw_L3 : w ∈ Finset.univ \ C.verts ∪
          (Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a))).image (fun a => C.f (nextIdx a)) :=
        Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw_out⟩)
      rcases Finset.mem_insert.mp hxI with hxv | hx'
      · rw [hxv] at hxw; exact hdom v hv w hw_out hxw
      · obtain ⟨u, hu, hxu⟩ := Finset.mem_image.mp hx'
        rw [← hxu] at hxw; exact hL3 (C.f u) (hS_in_L3 u hu) w hw_L3 hxw
    obtain ⟨j, rfl⟩ := C.mem_verts.mp hwC
    refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rcases Finset.mem_insert.mp hxI with hxv | hx'
    · rw [hxv] at hxw; exact Or.inl hxw
    · obtain ⟨u, hu, hxu⟩ := Finset.mem_image.mp hx'
      rw [← hxu] at hxw; exact Or.inr ⟨u, hu, hxw⟩
  have hNI_le : (Finset.univ.filter (fun w : W => ∃ x ∈ I, H.Adj x w)).card ≤ X_idx.card := by
    have h1 := Finset.card_le_card hNI_sub
    rwa [Finset.card_image_of_injective _ C.inj] at h1
  exact ⟨I, hI_indep, by omega, by omega⟩

end WOWII190
