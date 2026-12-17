import WOWII190.HoaLemma9Claim5

namespace WOWII190

open SimpleGraph Finset Classical

variable {W : Type*} [Fintype W] [DecidableEq W]

section ListCycleHelpers

omit [Fintype W] [DecidableEq W] in
def cycleVecOfListEq {H : SimpleGraph W} {ℓ : ℕ} (L : List W) (hℓ : 3 ≤ ℓ) (hlen : L.length = ℓ)
    (hnodup : L.Nodup) (hchain : L.IsChain H.Adj)
    (hwrap : H.Adj (L.getLast (by intro h; rw [h] at hlen; simp at hlen; omega))
                   (L.head (by intro h; rw [h] at hlen; simp at hlen; omega))) :
    CycleVec H ℓ where
  hm := hℓ
  f := fun k => L[k.1]'(hlen.symm ▸ k.2)
  inj := by
    intro i j hij
    have h := (List.Nodup.getElem_inj_iff hnodup).mp hij
    exact Fin.ext h
  adj := by
    intro k
    have hlt : k.1 < ℓ := k.2
    by_cases hlast : k.1 + 1 < ℓ
    · have hmod : (k.1 + 1) % ℓ = k.1 + 1 := Nat.mod_eq_of_lt hlast
      have heq : L[(k.1 + 1) % ℓ]'(by omega) = L[k.1 + 1]'(by omega) := by congr 1
      change H.Adj (L[k.1]'(by omega)) (L[(k.1 + 1) % ℓ]'(by omega))
      rw [heq]
      exact (List.isChain_iff_getElem.mp hchain) k.1 (by omega)
    · have hk_eq : k.1 = ℓ - 1 := by omega
      have hmod : (k.1 + 1) % ℓ = 0 := by rw [show k.1 + 1 = ℓ by omega, Nat.mod_self]
      have hne : L ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
      have h1 : L[k.1]'(by omega) = L.getLast hne := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      have h2 : L[(k.1 + 1) % ℓ]'(by omega) = L.head hne := by
        rw [List.head_eq_getElem_zero]; congr 1
      change H.Adj (L[k.1]'(by omega)) (L[(k.1 + 1) % ℓ]'(by omega))
      rw [h1, h2]; exact hwrap

omit [Fintype W] in
lemma cycleVecOfListEq_mem_verts {H : SimpleGraph W} {ℓ : ℕ} (L : List W) (hℓ : 3 ≤ ℓ) (hlen : L.length = ℓ)
    (hnodup : L.Nodup) (hchain : L.IsChain H.Adj) (hwrap) (w : W) :
    w ∈ (cycleVecOfListEq L hℓ hlen hnodup hchain hwrap).verts ↔ w ∈ L := by
  rw [CycleVec.mem_verts]
  constructor
  · rintro ⟨k, rfl⟩; exact List.getElem_mem _
  · intro hw
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
    exact ⟨⟨j, hlen ▸ hj⟩, rfl⟩

omit [Fintype W] [DecidableEq W] in
lemma prevIdx_val_of_pos {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (k : Fin ℓ) (hk : 0 < k.1) :
    (prevIdx k).1 = k.1 - 1 := by
  simp only [prevIdx]
  have h1 : k.1 + (ℓ - 1) = (k.1 - 1) + ℓ := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

omit [Fintype W] [DecidableEq W] in
lemma nextIdx_val_of_lt {ℓ : ℕ} (k : Fin ℓ) (hk : k.1 + 1 < ℓ) :
    (nextIdx k).1 = k.1 + 1 := by
  simp only [nextIdx]; exact Nat.mod_eq_of_lt hk

omit [Fintype W] [DecidableEq W] in
lemma nextIdx_val_last {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    (nextIdx (⟨ℓ - 1, by omega⟩ : Fin ℓ)).1 = 0 := by
  simp only [nextIdx]; rw [show ℓ - 1 + 1 = ℓ by omega, Nat.mod_self]

omit [Fintype W] [DecidableEq W] in
lemma nextIdx_nextIdx_ne_self {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (x : Fin ℓ) :
    nextIdx (nextIdx x) ≠ x := by
  intro h
  have hv := congrArg Fin.val h
  simp only [nextIdx] at hv
  have hx := x.2
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at hv
  by_cases h1 : x.1 + 2 < ℓ
  · rw [Nat.mod_eq_of_lt h1] at hv; omega
  · have h2 : x.1 + 2 = (x.1 + 2 - ℓ) + ℓ := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega

omit [Fintype W] [DecidableEq W] in
lemma prevIdx_prevIdx_ne_self {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (x : Fin ℓ) :
    prevIdx (prevIdx x) ≠ x := by
  intro h
  have h1 : nextIdx (nextIdx (prevIdx (prevIdx x))) = nextIdx (nextIdx x) := congrArg (fun y => nextIdx (nextIdx y)) h
  rw [nextIdx_prevIdx hℓ, nextIdx_prevIdx hℓ] at h1
  exact nextIdx_nextIdx_ne_self hℓ x h1.symm

omit [Fintype W] [DecidableEq W] in
lemma cycleVecOfListEq_nbrs_interior {H : SimpleGraph W} {ℓ : ℕ} (L : List W) (hℓ : 3 ≤ ℓ) (hlen : L.length = ℓ)
    (hnodup : L.Nodup) (hchain : L.IsChain H.Adj) (hwrap)
    (j : ℕ) (hj0 : 0 < j) (hj1 : j + 1 < ℓ) :
    let C' := cycleVecOfListEq L hℓ hlen hnodup hchain hwrap
    let k : Fin ℓ := ⟨j, by omega⟩
    C'.f k = L[j]'(by omega) ∧
    C'.f (prevIdx k) = L[j - 1]'(by omega) ∧
    C'.f (nextIdx k) = L[j + 1]'(by omega) := by
  refine ⟨rfl, ?_, ?_⟩
  · dsimp only [cycleVecOfListEq]; congr 1; exact prevIdx_val_of_pos hℓ ⟨j, by omega⟩ hj0
  · dsimp only [cycleVecOfListEq]; congr 1; exact nextIdx_val_of_lt ⟨j, by omega⟩ hj1

omit [Fintype W] [DecidableEq W] in
lemma cycleVecOfListEq_nbrs_last {H : SimpleGraph W} {ℓ : ℕ} (L : List W) (hℓ : 3 ≤ ℓ) (hlen : L.length = ℓ)
    (hnodup : L.Nodup) (hchain : L.IsChain H.Adj) (hwrap) :
    let C' := cycleVecOfListEq L hℓ hlen hnodup hchain hwrap
    let k : Fin ℓ := ⟨ℓ - 1, by omega⟩
    C'.f k = L[ℓ - 1]'(by omega) ∧
    C'.f (prevIdx k) = L[ℓ - 2]'(by omega) ∧
    C'.f (nextIdx k) = L[0]'(by omega) := by
  refine ⟨rfl, ?_, ?_⟩
  · dsimp only [cycleVecOfListEq]; congr 1
    have hp := prevIdx_val_of_pos hℓ ⟨ℓ - 1, by omega⟩ (show 0 < ℓ - 1 by omega)
    dsimp only at hp; omega
  · dsimp only [cycleVecOfListEq]; congr 1; exact nextIdx_val_last hℓ

omit [Fintype W] [DecidableEq W] in
lemma shiftFwd_cycDist {ℓ : ℕ} (hℓ : 0 < ℓ) (a x : Fin ℓ) :
    shiftFwd hℓ a (cycDist a x) = x := by
  apply Fin.ext
  simp only [shiftFwd, cycDist]
  have ha := a.2; have hx := x.2
  have h1 : a.1 + (x.1 + ℓ - a.1) % ℓ ≡ a.1 + (x.1 + ℓ - a.1) [MOD ℓ] :=
    Nat.ModEq.add_left a.1 (Nat.mod_modEq _ _)
  have h2 : a.1 + (x.1 + ℓ - a.1) = x.1 + ℓ := by omega
  change (a.1 + (x.1 + ℓ - a.1) % ℓ) % ℓ = x.1
  rw [Nat.ModEq] at h1
  rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

omit [Fintype W] [DecidableEq W] in
lemma shiftFwd_add_one {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (a : Fin ℓ) (d : ℕ) :
    shiftFwd (by omega : 0 < ℓ) a (d + 1) = nextIdx (shiftFwd (by omega : 0 < ℓ) a d) := by
  apply Fin.ext
  simp only [shiftFwd, nextIdx]
  rw [← Nat.add_assoc, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < ℓ)]

omit [Fintype W] [DecidableEq W] in
lemma shiftFwd_sub_one {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (a : Fin ℓ) (d : ℕ) (hd : 0 < d) :
    shiftFwd (by omega : 0 < ℓ) a (d - 1) = prevIdx (shiftFwd (by omega : 0 < ℓ) a d) := by
  have h := shiftFwd_add_one hℓ a (d - 1)
  rw [Nat.sub_add_cancel hd] at h
  rw [h, prevIdx_nextIdx hℓ]

omit [Fintype W] [DecidableEq W] in
lemma arcFwd_getElem_eq {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ) (a b : Fin ℓ)
    (d : ℕ) (hd : d < (arcFwd C a b).length) :
    (arcFwd C a b)[d] = C.f (shiftFwd (by have := C.hm; omega) a d) := by
  simp only [arcFwd, List.getElem_map, List.getElem_range]

omit [Fintype W] [DecidableEq W] in
lemma arcRev_getElem_eq {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ) (a b : Fin ℓ)
    (d : ℕ) (hd : d < (arcRev C a b).length) :
    (arcRev C a b)[d] = C.f (shiftFwd (by have := C.hm; omega) b (cycDist b a - d)) := by
  have hlen : (arcFwd C b a).length = cycDist b a + 1 := arcFwd_length C b a
  have hd' : d < (arcFwd C b a).length := by simpa [arcRev] using hd
  simp only [arcRev, List.getElem_reverse]
  rw [arcFwd_getElem_eq C b a]
  congr 2; omega

omit [Fintype W] [DecidableEq W] in
lemma arcFwd_interior_triple {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ) {a b x : Fin ℓ}
    (h1 : 0 < cycDist a x) (h2 : cycDist a x < cycDist a b) :
    let d := cycDist a x
    (arcFwd C a b)[d - 1]'(by rw [arcFwd_length]; omega) = C.f (prevIdx x) ∧
    (arcFwd C a b)[d]'(by rw [arcFwd_length]; omega) = C.f x ∧
    (arcFwd C a b)[d + 1]'(by rw [arcFwd_length]; omega) = C.f (nextIdx x) := by
  have hℓ := C.hm
  have hs := shiftFwd_cycDist (by omega : 0 < ℓ) a x
  refine ⟨?_, ?_, ?_⟩
  · rw [arcFwd_getElem_eq, shiftFwd_sub_one hℓ a _ h1, hs]
  · rw [arcFwd_getElem_eq, hs]
  · rw [arcFwd_getElem_eq, shiftFwd_add_one hℓ a _, hs]

omit [Fintype W] [DecidableEq W] in
lemma arcRev_interior_triple {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ) {a b x : Fin ℓ}
    (h1 : 0 < cycDist b x) (h2 : cycDist b x < cycDist b a) :
    let d := cycDist b a - cycDist b x
    (arcRev C a b)[d - 1]'(by rw [arcRev_length]; omega) = C.f (nextIdx x) ∧
    (arcRev C a b)[d]'(by rw [arcRev_length]; omega) = C.f x ∧
    (arcRev C a b)[d + 1]'(by rw [arcRev_length]; omega) = C.f (prevIdx x) := by
  have hℓ := C.hm
  have hs := shiftFwd_cycDist (by omega : 0 < ℓ) b x
  refine ⟨?_, ?_, ?_⟩
  · rw [arcRev_getElem_eq]
    have heq : cycDist b a - (cycDist b a - cycDist b x - 1) = cycDist b x + 1 := by omega
    rw [heq, shiftFwd_add_one hℓ b _, hs]
  · rw [arcRev_getElem_eq]
    have heq : cycDist b a - (cycDist b a - cycDist b x) = cycDist b x := by omega
    rw [heq, hs]
  · rw [arcRev_getElem_eq]
    have heq : cycDist b a - (cycDist b a - cycDist b x + 1) = cycDist b x - 1 := by omega
    rw [heq, shiftFwd_sub_one hℓ b _ h1, hs]

end ListCycleHelpers

section CommonContradiction

lemma hoa9_common_1seg_contradiction (H : SimpleGraph W) [DecidableRel H.Adj]
    (htough : IsOneTough H)
    {ℓ σ₃ μ : ℕ} (C C' : CycleVec H ℓ) (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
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
    {v w : W} (hv : v ∉ C.verts) (hw : w ∉ C'.verts)
    (hdegv : H.degree v = μ) (hdegw : H.degree w = μ) (hdeg2 : 2 ≤ μ)
    (hne_nbr : H.neighborFinset w ≠ H.neighborFinset v)
    (hkeeps : ∀ z ∈ Finset.univ.filter (fun i : Fin ℓ => H.Adj v (C.f (prevIdx i)) ∧ H.Adj v (C.f (nextIdx i))),
      ∃ k : Fin ℓ, C'.f k = C.f z ∧
        ({C'.f (prevIdx k), C'.f (nextIdx k)} : Finset W) = {C.f (prevIdx z), C.f (nextIdx z)})
    (hbad_le2 : ((Finset.univ.filter (fun i : Fin ℓ => H.Adj v (C.f (prevIdx i)) ∧ H.Adj v (C.f (nextIdx i)))).filter
      (fun z => ¬ H.Adj w (C.f (prevIdx z)) ∨ ¬ H.Adj w (C.f (nextIdx z)))).card ≤ 2) : False := by
  let S_idx := Finset.univ.filter (fun i : Fin ℓ => H.Adj v (C.f (prevIdx i)) ∧ H.Adj v (C.f (nextIdx i)))
  let S_bad := S_idx.filter (fun z => ¬ H.Adj w (C.f (prevIdx z)) ∨ ¬ H.Adj w (C.f (nextIdx z)))
  change S_bad.card ≤ 2 at hbad_le2
  have hcl34 := hoa9_claim3_and_claim4 H htough C hmax hdom_all hℓ_lt hσ3_ge hsigma3 hμ_max hμ_ge hcontra
    hv hdegv (by omega)
  have hS3 : 3 ≤ S_idx.card := hcl34.2.2.2.1
  have hsub : S_bad ⊆ S_idx := Finset.filter_subset _ _
  have hne_diff : (S_idx \ S_bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hcard : S_idx.card ≤ S_bad.card := by
      have := Finset.card_sdiff_add_card_eq_card hsub
      rw [hemp, Finset.card_empty, Nat.zero_add] at this; omega
    omega
  obtain ⟨z, hz⟩ := hne_diff
  have hzS : z ∈ S_idx := (Finset.mem_sdiff.mp hz).1
  have hzNB : z ∉ S_bad := (Finset.mem_sdiff.mp hz).2
  have hwadj : H.Adj w (C.f (prevIdx z)) ∧ H.Adj w (C.f (nextIdx z)) := by
    by_contra hnot
    apply hzNB
    refine Finset.mem_filter.mpr ⟨hzS, ?_⟩
    by_cases hp : H.Adj w (C.f (prevIdx z))
    · exact Or.inr (fun hn => hnot ⟨hp, hn⟩)
    · exact Or.inl hp
  obtain ⟨k, hkf, hknbr⟩ := hkeeps z hzS
  have hkS : k ∈ Finset.univ.filter (fun i : Fin ℓ => H.Adj w (C'.f (prevIdx i)) ∧ H.Adj w (C'.f (nextIdx i))) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_, ?_⟩
    · have hm : C'.f (prevIdx k) ∈ ({C.f (prevIdx z), C.f (nextIdx z)} : Finset W) := by
        rw [← hknbr]; exact Finset.mem_insert_self _ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h2
      · rw [h1]; exact hwadj.1
      · rw [h2]; exact hwadj.2
    · have hm : C'.f (nextIdx k) ∈ ({C.f (prevIdx z), C.f (nextIdx z)} : Finset W) := by
        rw [← hknbr]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h2
      · rw [h1]; exact hwadj.1
      · rw [h2]; exact hwadj.2
  have hN1 := hoa9_claim5_nbr_eq H htough C hmax hdom_all hℓ_lt hσ3_ge hsigma3 hμ_max hμ_ge hcontra
    hv hdegv (by omega) hzS
  have hN2 := hoa9_claim5_nbr_eq H htough C' hmax hdom_all hℓ_lt hσ3_ge hsigma3 hμ_max hμ_ge hcontra
    hw hdegw (by omega) hkS
  rw [hkf] at hN2
  exact hne_nbr (hN2.symm.trans hN1)

omit [Fintype W] [DecidableEq W] in
lemma mem_TC_iff_non_adj {H : SimpleGraph W} [DecidableRel H.Adj] {ℓ : ℕ} (C' : CycleVec H ℓ) (w : W) (k : Fin ℓ) :
    k ∈ Finset.univ \ (Finset.univ.filter (fun a : Fin ℓ => H.Adj w (C'.f a)) ∪
      (Finset.univ.filter (fun a : Fin ℓ => H.Adj w (C'.f a))).image nextIdx ∪
      (Finset.univ.filter (fun a : Fin ℓ => H.Adj w (C'.f a))).image prevIdx) ↔
    ¬ H.Adj w (C'.f k) ∧ ¬ H.Adj w (C'.f (prevIdx k)) ∧ ¬ H.Adj w (C'.f (nextIdx k)) := by
  have hℓ := C'.hm
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_filter,
    Finset.mem_image, not_or]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, ?_, ?_⟩
    · intro hp; exact h2 ⟨prevIdx k, hp, nextIdx_prevIdx hℓ k⟩
    · intro hn; exact h3 ⟨nextIdx k, hn, prevIdx_nextIdx hℓ k⟩
  · rintro ⟨h1, hp, hn⟩
    refine ⟨⟨h1, ?_⟩, ?_⟩
    · rintro ⟨a, ha, hae⟩
      have : a = prevIdx k := by rw [← hae, prevIdx_nextIdx hℓ]
      exact hp (this ▸ ha)
    · rintro ⟨a, ha, hae⟩
      have : a = nextIdx k := by rw [← hae, nextIdx_prevIdx hℓ]
      exact hn (this ▸ ha)

end CommonContradiction

theorem hoa9_case1_false (H : SimpleGraph W) [DecidableRel H.Adj]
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
    {t i : Fin ℓ}
    (ht_mem : t ∈ Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a)))
    (hTC_eq : Finset.univ \ (Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a)) ∪
      (Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a))).image nextIdx ∪
      (Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a))).image prevIdx) =
      {nextIdx (nextIdx t), nextIdx (nextIdx (nextIdx t))})
    (hv5_mem : nextIdx (nextIdx (nextIdx (nextIdx (nextIdx t)))) ∈
      Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a)))
    (hi_mem : i ∈ Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a)))
    (hi_ne_t : i ≠ t)
    (hui_p : H.Adj (C.f (nextIdx i)) (C.f (nextIdx (nextIdx t)))) : False := by
  have hℓ := C.hm
  let Nv := Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a))
  let S_idx := Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f (prevIdx a)) ∧ H.Adj v (C.f (nextIdx a)))
  let T_C := Finset.univ \ (Nv ∪ Nv.image nextIdx ∪ Nv.image prevIdx)
  let u_t := nextIdx t; let p := nextIdx u_t; let q := nextIdx p; let w_t := nextIdx q; let vt1 := nextIdx w_t
  change T_C = {p, q} at hTC_eq
  have hdom : ∀ x ∉ C.verts, ∀ y ∉ C.verts, ¬ H.Adj x y := hdom_all C
  have hsigma3_n : ∀ x y z : W, x ≠ y → x ≠ z → y ≠ z →
      ¬ H.Adj x y → ¬ H.Adj x z → ¬ H.Adj y z →
      Fintype.card W ≤ H.degree x + H.degree y + H.degree z :=
    fun x y z h1 h2 h3 h4 h5 h6 => hσ3_ge.trans (hsigma3 x y z h1 h2 h3 h4 h5 h6)
  have hne : Nv.Nonempty := ⟨t, ht_mem⟩
  have hcl2 := hoa9_claim2_empty_J H htough C hmax hdom_all hℓ_lt hσ3_ge hsigma3 hμ_max hμ_ge hcontra hv hdegv hdegv2 hne
  have hcl34 := hoa9_claim3_and_claim4 H htough C hmax hdom_all hℓ_lt hσ3_ge hsigma3 hμ_max hμ_ge hcontra hv hdegv hdegv2
  have hL3 := bmsv_lemma8_indep H C hmax hdom hsigma3_n hv hdegv2
  have hvt : H.Adj v (C.f t) := (Finset.mem_filter.mp ht_mem).2
  have hv5 : H.Adj v (C.f vt1) := (Finset.mem_filter.mp hv5_mem).2
  have hvi : H.Adj v (C.f i) := (Finset.mem_filter.mp hi_mem).2
  have hp_in_T : p ∈ T_C := by rw [hTC_eq]; exact Finset.mem_insert_self _ _
  have hq_in_T : q ∈ T_C := by rw [hTC_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hnp : ¬ H.Adj v (C.f p) := fun h => (Finset.mem_sdiff.mp hp_in_T).2
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
  have hnq : ¬ H.Adj v (C.f q) := fun h => (Finset.mem_sdiff.mp hq_in_T).2
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
  have hnut : ¬ H.Adj v (C.f u_t) := fun h => max_cycle_no_consec_nbr C hmax hv t hvt h
  have hnwt : ¬ H.Adj v (C.f w_t) := fun h => max_cycle_no_consec_nbr C hmax hv w_t h hv5
  have hS3 : 3 ≤ S_idx.card := hcl34.2.2.2.1
  obtain ⟨u₀, hu₀S⟩ := Finset.card_pos.mp (by omega : 0 < S_idx.card)
  have hvp₀ : H.Adj v (C.f (prevIdx u₀)) := (Finset.mem_filter.mp hu₀S).2.1
  have hvn₀ : H.Adj v (C.f (nextIdx u₀)) := (Finset.mem_filter.mp hu₀S).2.2
  have hd_tut : cycDist t u_t = 1 := by
    have := cycDist_nextIdx_right hℓ t t (nextIdx_ne_self hℓ t); rw [cycDist_self] at this; exact this
  have hp_ne_t : p ≠ t := fun h => hnp (h ▸ hvt)
  have hd_tp : cycDist t p = 2 := by
    have := cycDist_nextIdx_right hℓ t u_t hp_ne_t
    change cycDist t p = cycDist t u_t + 1 at this; omega
  have hq_ne_t : q ≠ t := fun h => hnq (h ▸ hvt)
  have hd_tq : cycDist t q = 3 := by
    have := cycDist_nextIdx_right hℓ t p hq_ne_t
    change cycDist t q = cycDist t p + 1 at this; omega
  have hwt_ne_t : w_t ≠ t := fun h => hnwt (h ▸ hvt)
  have hd_twt : cycDist t w_t = 4 := by
    have := cycDist_nextIdx_right hℓ t q hwt_ne_t
    change cycDist t w_t = cycDist t q + 1 at this; omega
  have hvt1_ne_t : vt1 ≠ t := fun h => by
    have h5 : cycDist t w_t + 1 = ℓ := by
      have h1 : cycDist w_t t = 1 := by
        have := cycDist_nextIdx_right hℓ w_t w_t (nextIdx_ne_self hℓ w_t)
        rw [cycDist_self] at this; change cycDist w_t vt1 = 1 at this; rwa [h] at this
      have := cycDist_add_symm t w_t hwt_ne_t.symm; omega
    have hne_pn : prevIdx u₀ ≠ nextIdx u₀ := fun heq =>
      nextIdx_nextIdx_ne_self hℓ (prevIdx u₀) (by rw [nextIdx_prevIdx hℓ]; exact heq.symm)
    have hother : ∃ x : Fin ℓ, H.Adj v (C.f x) ∧ x ≠ t := by
      by_cases h1 : prevIdx u₀ = t
      · exact ⟨nextIdx u₀, hvn₀, fun h2 => hne_pn (h1.trans h2.symm)⟩
      · exact ⟨prevIdx u₀, hvp₀, h1⟩
    obtain ⟨x, hvx, hxt⟩ := hother
    have hlt := cycDist_lt (by omega : 0 < ℓ) t x
    have h0 : cycDist t x ≠ 0 := fun h0 => hxt ((cycDist_eq_zero_iff _ _).mp h0).symm
    have h1 : cycDist t x ≠ 1 := fun h1 => hnut (cycDist_eq_of_eq_mod (hd_tut.trans h1.symm) ▸ hvx)
    have h2 : cycDist t x ≠ 2 := fun h2 => hnp (cycDist_eq_of_eq_mod (hd_tp.trans h2.symm) ▸ hvx)
    have h3 : cycDist t x ≠ 3 := fun h3 => hnq (cycDist_eq_of_eq_mod (hd_tq.trans h3.symm) ▸ hvx)
    have h4' : cycDist t x ≠ 4 := fun h4' => hnwt (cycDist_eq_of_eq_mod (hd_twt.trans h4'.symm) ▸ hvx)
    omega
  have hd_tvt1 : cycDist t vt1 = 5 := by
    have := cycDist_nextIdx_right hℓ t w_t hvt1_ne_t
    change cycDist t vt1 = cycDist t w_t + 1 at this; omega
  have hNv_t_rng : ∀ a : Fin ℓ, H.Adj v (C.f a) → a ≠ t → 5 ≤ cycDist t a ∧ cycDist t a ≤ ℓ - 2 := by
    intro a hva hat
    have hlt := cycDist_lt (by omega : 0 < ℓ) t a
    have h0 : cycDist t a ≠ 0 := fun h => hat ((cycDist_eq_zero_iff _ _).mp h).symm
    have h1 : cycDist t a ≠ 1 := fun h => hnut (cycDist_eq_of_eq_mod (hd_tut.trans h.symm) ▸ hva)
    have h2 : cycDist t a ≠ 2 := fun h => hnp (cycDist_eq_of_eq_mod (hd_tp.trans h.symm) ▸ hva)
    have h3 : cycDist t a ≠ 3 := fun h => hnq (cycDist_eq_of_eq_mod (hd_tq.trans h.symm) ▸ hva)
    have h4 : cycDist t a ≠ 4 := fun h => hnwt (cycDist_eq_of_eq_mod (hd_twt.trans h.symm) ▸ hva)
    have hm1 : cycDist t a ≠ ℓ - 1 := fun h => by
      have h1' : cycDist a t = 1 := by have := cycDist_add_symm t a hat.symm; omega
      have hna : nextIdx a = t := by
        have h2' : cycDist a (nextIdx a) = 1 := by
          have := cycDist_nextIdx_right hℓ a a (nextIdx_ne_self hℓ a); rw [cycDist_self] at this; exact this
        exact cycDist_eq_of_eq_mod (h2'.trans h1'.symm)
      exact max_cycle_no_consec_nbr C hmax hv a hva (hna.symm ▸ hvt)
    omega
  have hi_rng := hNv_t_rng i hvi hi_ne_t
  have hℓ7 : 7 ≤ ℓ := by omega
  have hd_tui : cycDist t (nextIdx i) = cycDist t i + 1 :=
    cycDist_nextIdx_right hℓ t i (fun h => max_cycle_no_consec_nbr C hmax hv i hvi (h ▸ hvt))
  let p1 := arcRev C i p
  let p2 := arcFwd C (nextIdx i) t
  have hne1 : p1 ≠ [] := by intro h; have := congrArg List.length h; simp [p1, arcRev_length] at this
  have hne2 : p2 ≠ [] := by intro h; have := congrArg List.length h; simp [p2, arcFwd_length] at this
  have hd_pi : cycDist p i = cycDist t i - 2 := by
    have := cycDist_add_of_le t p i (by omega); omega
  have hd_uit : cycDist (nextIdx i) t = ℓ - (cycDist t i + 1) := by
    have hne' : t ≠ nextIdx i := fun h => max_cycle_no_consec_nbr C hmax hv i hvi (h.symm ▸ hvt)
    have := cycDist_add_symm t (nextIdx i) hne'; omega
  let L : List W := [v] ++ p1 ++ p2
  have hlenL : L.length = ℓ := by
    simp only [L, p1, p2, List.length_append, List.length_singleton, arcRev_length, arcFwd_length]; omega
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
    · have hd_ut_p : cycDist u_t p = 1 := by
        have := cycDist_nextIdx_right hℓ u_t u_t (nextIdx_ne_self hℓ u_t); rw [cycDist_self] at this; exact this
      have hd_ut_i : cycDist u_t i = cycDist t i - 1 := by
        have := cycDist_add_of_le t u_t i (by omega); omega
      have hd_ut_ui : cycDist u_t (nextIdx i) = cycDist t i := by
        have := cycDist_add_of_le t u_t (nextIdx i) (by omega); omega
      have hd_ut_t : cycDist u_t t = ℓ - 1 := by
        have := cycDist_add_symm t u_t (nextIdx_ne_self hℓ t).symm; omega
      have hi1 := arcRev_in_interval C (base := u_t) (p := p) (q := i) (by omega)
      have hi2 := arcFwd_in_interval C (base := u_t) (p := nextIdx i) (q := t) (by omega)
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true]
      exact ⟨⟨not_mem_of_in_interval C hv hi1, not_mem_of_in_interval C hv hi2⟩,
             disj_of_cycDist_intervals C hi1 hi2 (by omega), fun _ h => False.elim h⟩
  have hc1 : ([v] ++ p1).IsChain H.Adj :=
    isChain_append_of_adj (List.isChain_singleton v) (arcRev_isChain C _ _)
      (List.cons_ne_nil _ _) hne1 (by simp [p1, arcRev_head]; exact hvi)
  have hcL : L.IsChain H.Adj :=
    isChain_append_of_adj hc1 (arcFwd_isChain C _ _)
      (by simp) hne2 (by rw [List.getLast_append_of_ne_nil _ hne1]; simp [p1, p2, arcRev_getLast, arcFwd_head]; exact hui_p.symm)
  have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
    have hlast : L.getLast hneL = C.f t := by
      dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hne2]; exact arcFwd_getLast C _ _
    have hhead : L.head hneL = v := by dsimp only [L]; simp
    rw [hlast, hhead]; exact hvt.symm
  let C' : CycleVec H ℓ := cycleVecOfListEq L hℓ hlenL hnodupL hcL hwrapL
  have hut_not_C' : C.f u_t ∉ C'.verts := by
    rw [cycleVecOfListEq_mem_verts]
    intro hmem
    simp only [L, List.mem_append, List.mem_singleton] at hmem
    rcases hmem with (h1 | h2) | h3
    · exact hv (h1 ▸ C.mem_verts.mpr ⟨u_t, rfl⟩)
    · have hd_ut_p : cycDist u_t p = 1 := by
        have := cycDist_nextIdx_right hℓ u_t u_t (nextIdx_ne_self hℓ u_t); rw [cycDist_self] at this; exact this
      have hd_ut_i : cycDist u_t i = cycDist t i - 1 := by
        have := cycDist_add_of_le t u_t i (by omega); omega
      have hi1 := arcRev_in_interval C (base := u_t) (p := p) (q := i) (by omega)
      obtain ⟨k, hk, hlo, _⟩ := hi1 (C.f u_t) h2
      have hk_eq : k = u_t := C.inj hk
      rw [hk_eq, cycDist_self] at hlo; omega
    · have hd_ut_ui : cycDist u_t (nextIdx i) = cycDist t i := by
        have := cycDist_add_of_le t u_t (nextIdx i) (by omega); omega
      have hd_ut_t : cycDist u_t t = ℓ - 1 := by
        have := cycDist_add_symm t u_t (nextIdx_ne_self hℓ t).symm; omega
      have hi2 := arcFwd_in_interval C (base := u_t) (p := nextIdx i) (q := t) (by omega)
      obtain ⟨k, hk, hlo, _⟩ := hi2 (C.f u_t) h3
      have hk_eq : k = u_t := C.inj hk
      rw [hk_eq, cycDist_self] at hlo; omega
  have hdeg_ut : H.degree (C.f u_t) = μ := by
    have hle := hμ_max C' (C.f u_t) hut_not_C'
    have hge : μ ≤ H.degree (C.f u_t) := hcl34.2.2.2.2.2.1 t ht_mem
    omega
  have hne_nbr : H.neighborFinset (C.f u_t) ≠ H.neighborFinset v := by
    intro heq
    have hp_mem : C.f p ∈ H.neighborFinset (C.f u_t) := (H.mem_neighborFinset _ _).mpr (C.adj u_t)
    rw [heq] at hp_mem
    exact hnp ((H.mem_neighborFinset _ _).mp hp_mem)
  have hinterior_C' : ∀ x : Fin ℓ, (2 < cycDist t x ∧ cycDist t x < cycDist t i) ∨
      (cycDist t i + 1 < cycDist t x ∧ cycDist t x < ℓ) →
      ∃ k : Fin ℓ, C'.f k = C.f x ∧
        ({C'.f (prevIdx k), C'.f (nextIdx k)} : Finset W) = {C.f (prevIdx x), C.f (nextIdx x)} := by
    intro x hcases
    rcases hcases with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
    · have hpx : cycDist p x = cycDist t x - 2 := by
        have := cycDist_add_of_le t p x (by omega); omega
      have htr := arcRev_interior_triple C (a := i) (b := p) (x := x) (by omega) (by omega)
      let d := cycDist p i - cycDist p x
      have hd_rng : 0 < d ∧ d + 1 < p1.length := by
        have : p1.length = cycDist p i + 1 := arcRev_length C i p; omega
      have hnb := cycleVecOfListEq_nbrs_interior L hℓ hlenL hnodupL hcL hwrapL (1 + d) (by omega)
        (by have : p1.length + p2.length = ℓ - 1 := by simp [L] at hlenL; omega
            have : 1 ≤ p2.length := by rw [arcFwd_length]; omega
            omega)
      refine ⟨⟨1 + d, by have : p1.length = cycDist p i + 1 := arcRev_length C i p; omega⟩, ?_, ?_⟩
      · rw [hnb.1]
        have hget : L[1 + d]'(by omega) = p1[d]'(by omega) := by
          simp only [L, List.append_assoc]
          rw [List.getElem_append_right (by simp), List.getElem_append_left (by simp; omega)]; simp
        rw [hget]; exact htr.2.1
      · rw [hnb.2.1, hnb.2.2]
        have hget1 : L[1 + d - 1]'(by omega) = p1[d - 1]'(by omega) := by
          simp only [L, List.append_assoc]
          rw [List.getElem_append_right (by simp; omega), List.getElem_append_left (by simp; omega)]; simp
        have hget2 : L[1 + d + 1]'(by omega) = p1[d + 1]'(by omega) := by
          simp only [L, List.append_assoc]
          rw [List.getElem_append_right (by simp), List.getElem_append_left (by simp; omega)]
          simp only [List.length_singleton, Nat.add_sub_cancel]; congr 1; exact Nat.add_comm 1 d
        rw [hget1, hget2, htr.1, htr.2.2, Finset.pair_comm]
    · have huix : cycDist (nextIdx i) x = cycDist t x - (cycDist t i + 1) := by
        have := cycDist_add_of_le t (nextIdx i) x (by omega); omega
      have htr := arcFwd_interior_triple C (a := nextIdx i) (b := t) (x := x) (by omega) (by omega)
      let d := cycDist (nextIdx i) x
      have hd_rng : 0 < d ∧ d + 1 < p2.length := by
        have : p2.length = cycDist (nextIdx i) t + 1 := arcFwd_length C (nextIdx i) t; omega
      let j := 1 + p1.length + d
      have hp1len : p1.length = cycDist p i + 1 := arcRev_length C i p
      have hp2len : p2.length = cycDist (nextIdx i) t + 1 := arcFwd_length C (nextIdx i) t
      have hnb := cycleVecOfListEq_nbrs_interior L hℓ hlenL hnodupL hcL hwrapL j (by omega) (by omega)
      refine ⟨⟨j, by omega⟩, ?_, ?_⟩
      · rw [hnb.1]
        have hget : L[j]'(by omega) = p2[d]'(by omega) := by
          simp only [L]
          rw [List.getElem_append_right (by simp; omega)]; congr 1; simp [j]; omega
        rw [hget]; exact htr.2.1
      · rw [hnb.2.1, hnb.2.2]
        have hget1 : L[j - 1]'(by omega) = p2[d - 1]'(by omega) := by
          simp only [L]
          rw [List.getElem_append_right (by simp; omega)]; congr 1; simp [j]; omega
        have hget2 : L[j + 1]'(by omega) = p2[d + 1]'(by omega) := by
          simp only [L]
          rw [List.getElem_append_right (by simp; omega)]; congr 1; simp [j]; omega
        rw [hget1, hget2, htr.1, htr.2.2]
  have hi_on_C' : C'.f ⟨1, by omega⟩ = C.f i ∧
      ({C'.f (prevIdx ⟨1, by omega⟩), C'.f (nextIdx ⟨1, by omega⟩)} : Finset W) = {v, C.f (prevIdx i)} := by
    have hnb := cycleVecOfListEq_nbrs_interior L hℓ hlenL hnodupL hcL hwrapL 1 (by omega) (by omega)
    have hp1len : p1.length = cycDist p i + 1 := arcRev_length C i p
    refine ⟨?_, ?_⟩
    · rw [hnb.1]
      have hget : L[1]'(by omega) = p1[0]'(by omega) := by
        simp only [L, List.append_assoc]; rw [List.getElem_append_right (by simp), List.getElem_append_left (by simp; omega)]; simp
      rw [hget, arcRev_getElem_eq]; simp [shiftFwd_cycDist]
    · rw [hnb.2.1, hnb.2.2]
      have h0 : L[1 - 1]'(by omega) = v := by simp [L]
      have h2 : L[1 + 1]'(by omega) = C.f (prevIdx i) := by
        have hget : L[1 + 1]'(by omega) = p1[1]'(by omega) := by
          simp only [L, List.append_assoc]; rw [List.getElem_append_right (by simp), List.getElem_append_left (by simp; omega)]; simp
        rw [hget, arcRev_getElem_eq, shiftFwd_sub_one hℓ p _ (by omega), shiftFwd_cycDist]
      rw [h0, h2]
  have hui_not_S : nextIdx i ∉ S_idx := fun h => by
    have hN := hoa9_claim5_nbr_eq H htough C hmax hdom_all hℓ_lt hσ3_ge hsigma3 hμ_max hμ_ge hcontra hv hdegv hdegv2 h
    have hp_in : C.f p ∈ H.neighborFinset (C.f (nextIdx i)) := (H.mem_neighborFinset _ _).mpr hui_p
    rw [hN] at hp_in
    exact hnp ((H.mem_neighborFinset _ _).mp hp_in)
  have hwt_not_S : prevIdx vt1 ∉ S_idx := fun h => by
    have h1 := (Finset.mem_filter.mp h).2.1
    rw [prevIdx_nextIdx hℓ, prevIdx_nextIdx hℓ] at h1
    exact hnq h1
  have hz_interior : ∀ z ∈ S_idx, (2 < cycDist t z ∧ cycDist t z < cycDist t i) ∨
      (cycDist t i + 1 < cycDist t z ∧ cycDist t z < ℓ) := by
    intro z hzS
    have hvpz : H.Adj v (C.f (prevIdx z)) := (Finset.mem_filter.mp hzS).2.1
    have hvnz : H.Adj v (C.f (nextIdx z)) := (Finset.mem_filter.mp hzS).2.2
    have hlt := cycDist_lt (by omega : 0 < ℓ) t z
    have hnz_Nv : ¬ H.Adj v (C.f z) := fun h => max_cycle_no_consec_nbr C hmax hv z h hvnz
    have hz_ne_t : z ≠ t := fun h => hnz_Nv (h ▸ hvt)
    have hz_ne_i : z ≠ i := fun h => hnz_Nv (h ▸ hvi)
    have hz_ne_ui : z ≠ nextIdx i := fun h => hui_not_S (h ▸ hzS)
    have hz_ne_ut : z ≠ u_t := fun h => hnp (by rw [show p = nextIdx u_t from rfl, ← h]; exact hvnz)
    have hz_ne_p : z ≠ p := fun h => hnut (by rw [show u_t = prevIdx p from (prevIdx_nextIdx hℓ u_t).symm, ← h]; exact hvpz)
    have h0 : cycDist t z ≠ 0 := fun h => hz_ne_t ((cycDist_eq_zero_iff _ _).mp h).symm
    have h1 : cycDist t z ≠ 1 := fun h => hz_ne_ut (cycDist_eq_of_eq_mod (hd_tut.trans h.symm)).symm
    have h2 : cycDist t z ≠ 2 := fun h => hz_ne_p (cycDist_eq_of_eq_mod (hd_tp.trans h.symm)).symm
    have hi1 : cycDist t z ≠ cycDist t i := fun h => hz_ne_i (cycDist_eq_of_eq_mod h)
    have hi2 : cycDist t z ≠ cycDist t i + 1 := fun h => hz_ne_ui (cycDist_eq_of_eq_mod (h.trans hd_tui.symm))
    omega
  apply hoa9_common_1seg_contradiction H htough C C' hmax hdom_all hℓ_lt hσ3_ge hsigma3
    hμ_max hμ_ge hcontra hv hut_not_C' hdegv hdeg_ut (by omega) hne_nbr
    (fun z hzS => hinterior_C' z (hz_interior z hzS))
  let A_miss := Nv.filter (fun a => ¬ H.Adj (C.f u_t) (C.f a))
  let S_bad := S_idx.filter (fun z => ¬ H.Adj (C.f u_t) (C.f (prevIdx z)) ∨ ¬ H.Adj (C.f u_t) (C.f (nextIdx z)))
  have ht_not_Amiss : t ∉ A_miss := fun h => (Finset.mem_filter.mp h).2 (C.adj t).symm
  have hcl34' := hoa9_claim3_and_claim4 H htough C' hmax hdom_all hℓ_lt hσ3_ge hsigma3 hμ_max hμ_ge hcontra
    hut_not_C' hdeg_ut (by omega)
  let N' := Finset.univ.filter (fun a : Fin ℓ => H.Adj (C.f u_t) (C'.f a))
  let T_C' := Finset.univ \ (N' ∪ N'.image nextIdx ∪ N'.image prevIdx)
  obtain ⟨t', _, hTC'_eq, _⟩ := hcl34'.2.2.2.2.1
  change T_C' = {nextIdx (nextIdx t'), nextIdx (nextIdx (nextIdx t'))} at hTC'_eq
  have hTC'_consec : ∀ k₁ ∈ T_C', ∀ k₂ ∈ T_C', k₁ ≠ k₂ → k₂ = prevIdx k₁ ∨ k₂ = nextIdx k₁ := by
    intro k₁ hk₁ k₂ hk₂ hne12
    rw [hTC'_eq] at hk₁ hk₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk₁ hk₂
    rcases hk₁ with rfl | rfl <;> rcases hk₂ with rfl | rfl
    · exact False.elim (hne12 rfl)
    · exact Or.inr rfl
    · exact Or.inl (prevIdx_nextIdx hℓ _).symm
    · exact False.elim (hne12 rfl)
  have hTC'_has_nbr : ∀ k₁ ∈ T_C', prevIdx k₁ ∈ T_C' ∨ nextIdx k₁ ∈ T_C' := by
    intro k₁ hk₁
    rw [hTC'_eq] at hk₁ ⊢
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk₁ ⊢
    rcases hk₁ with rfl | rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl (Or.inl (prevIdx_nextIdx hℓ _))
  have hut_no_next : ∀ a ∈ Nv, ¬ H.Adj (C.f u_t) (C.f (nextIdx a)) := fun a ha =>
    hL3 _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, ht_mem, rfl⟩))
        _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩))
  have hut_no_prev : ∀ a ∈ Nv, a ≠ vt1 → ¬ H.Adj (C.f u_t) (C.f (prevIdx a)) := fun a ha hav => by
    have hseg_ne : segStart Nv hne u_t ≠ segStart Nv hne (prevIdx a) := by
      have h1 : segStart Nv hne u_t = t := segStart_nextIdx_of_mem hℓ Nv hne ht_mem
        (fun h => hnut (Finset.mem_filter.mp h).2)
      rw [h1]
      intro heq
      have hmin := segStart_min Nv hne (prevIdx a) vt1 hv5_mem
      rw [← heq] at hmin
      by_cases hat : a = t
      · have hpa_eq : prevIdx a = prevIdx t := congrArg prevIdx hat
        rw [hpa_eq] at hmin
        have hdt : cycDist t (prevIdx t) = ℓ - 1 := by
          have h1' : cycDist (prevIdx t) t = 1 := by
            have := cycDist_nextIdx_right hℓ (prevIdx t) (prevIdx t) (nextIdx_ne_self hℓ _)
            rw [cycDist_self, nextIdx_prevIdx hℓ] at this; exact this
          have := cycDist_add_symm (prevIdx t) t (by intro h; exact nextIdx_ne_self hℓ (prevIdx t) (by rw [nextIdx_prevIdx hℓ]; exact h.symm))
          omega
        have hadd := cycDist_add_of_le t vt1 (prevIdx t) (by omega)
        omega
      · have ha_rng := hNv_t_rng a (Finset.mem_filter.mp ha).2 hat
        have hd_pa : cycDist t (prevIdx a) + 1 = cycDist t a :=
          cycDist_prevIdx_right hℓ t a (fun h => hat h.symm)
        have hd_a_ge6 : 6 ≤ cycDist t a := by
          have : cycDist t a ≠ 5 := fun h => hav (cycDist_eq_of_eq_mod (h.trans hd_tvt1.symm))
          omega
        have hadd := cycDist_add_of_le t vt1 (prevIdx a) (by omega)
        omega
    exact hcl2 t ht_mem a ha hseg_ne
  have ha_in_TC' : ∀ a ∈ A_miss, a ≠ i → a ≠ vt1 →
      ∃ k : Fin ℓ, k ∈ T_C' ∧ C'.f k = C.f a ∧
        ({C'.f (prevIdx k), C'.f (nextIdx k)} : Finset W) = {C.f (prevIdx a), C.f (nextIdx a)} := by
    intro a ha hai hav
    have haN : a ∈ Nv := (Finset.mem_filter.mp ha).1
    have ha_na : ¬ H.Adj (C.f u_t) (C.f a) := (Finset.mem_filter.mp ha).2
    have ha_ne_t : a ≠ t := fun h => ht_not_Amiss (h ▸ ha)
    have ha_rng := hNv_t_rng a (Finset.mem_filter.mp haN).2 ha_ne_t
    have ha_ne_i_d : cycDist t a ≠ cycDist t i := fun h => hai (cycDist_eq_of_eq_mod h)
    have ha_ne_ui_d : cycDist t a ≠ cycDist t i + 1 := fun h =>
      max_cycle_no_consec_nbr C hmax hv i hvi (cycDist_eq_of_eq_mod (hd_tui.trans h.symm) ▸ (Finset.mem_filter.mp haN).2)
    obtain ⟨k, hkf, hknbr⟩ := hinterior_C' a (by omega)
    refine ⟨k, ?_, hkf, hknbr⟩
    rw [mem_TC_iff_non_adj]
    refine ⟨hkf ▸ ha_na, ?_, ?_⟩
    · have hm : C'.f (prevIdx k) ∈ ({C.f (prevIdx a), C.f (nextIdx a)} : Finset W) := by
        rw [← hknbr]; exact Finset.mem_insert_self _ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h2
      · rw [h1]; exact hut_no_prev a haN hav
      · rw [h2]; exact hut_no_next a haN
    · have hm : C'.f (nextIdx k) ∈ ({C.f (prevIdx a), C.f (nextIdx a)} : Finset W) := by
        rw [← hknbr]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h2
      · rw [h1]; exact hut_no_prev a haN hav
      · rw [h2]; exact hut_no_next a haN
  by_cases hex : ∃ a₀ ∈ A_miss, a₀ ≠ i ∧ a₀ ≠ vt1
  · obtain ⟨a₀, ha₀, ha₀_ne_i, ha₀_ne_vt1⟩ := hex
    obtain ⟨k₀, hk₀_T, hk₀_f, hk₀_nbr⟩ := ha_in_TC' a₀ ha₀ ha₀_ne_i ha₀_ne_vt1
    have ha₀_N : a₀ ∈ Nv := (Finset.mem_filter.mp ha₀).1
    have hAmiss_sub : ∀ b ∈ A_miss, b = a₀ ∨ b = vt1 := by
      intro b hb
      by_cases hbv : b = vt1
      · exact Or.inr hbv
      · by_cases hba : b = a₀
        · exact Or.inl hba
        · exfalso
          by_cases hbi : b = i
          · have hi_T : (⟨1, by omega⟩ : Fin ℓ) ∈ T_C' := by
              rw [mem_TC_iff_non_adj]
              refine ⟨hi_on_C'.1 ▸ hbi ▸ (Finset.mem_filter.mp hb).2, ?_, ?_⟩
              · have hm : C'.f (prevIdx ⟨1, by omega⟩) ∈ ({v, C.f (prevIdx i)} : Finset W) := by
                  rw [← hi_on_C'.2]; exact Finset.mem_insert_self _ _
                simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                rcases hm with h1 | h2
                · rw [h1]; exact fun hadj => hnut hadj.symm
                · rw [h2]; exact hut_no_prev i hi_mem (hbi ▸ hbv)
              · have hm : C'.f (nextIdx ⟨1, by omega⟩) ∈ ({v, C.f (prevIdx i)} : Finset W) := by
                  rw [← hi_on_C'.2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
                simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                rcases hm with h1 | h2
                · rw [h1]; exact fun hadj => hnut hadj.symm
                · rw [h2]; exact hut_no_prev i hi_mem (hbi ▸ hbv)
            have hne_k : (⟨1, by omega⟩ : Fin ℓ) ≠ k₀ := fun heq =>
              ha₀_ne_i (C.inj (hk₀_f.symm.trans (by rw [← heq]; exact hi_on_C'.1)))
            rcases hTC'_consec ⟨1, by omega⟩ hi_T k₀ hk₀_T hne_k with h1 | h2
            · have hm : C'.f k₀ ∈ ({v, C.f (prevIdx i)} : Finset W) := by
                rw [h1, ← hi_on_C'.2]; exact Finset.mem_insert_self _ _
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with hm1 | hm2
              · exact hv (hm1 ▸ hk₀_f ▸ C.mem_verts.mpr ⟨a₀, rfl⟩)
              · exact max_cycle_no_consec_nbr C hmax hv (prevIdx i) (C.inj (hk₀_f.symm.trans hm2) ▸ (Finset.mem_filter.mp ha₀_N).2) (by rw [nextIdx_prevIdx hℓ]; exact hvi)
            · have hm : C'.f k₀ ∈ ({v, C.f (prevIdx i)} : Finset W) := by
                rw [h2, ← hi_on_C'.2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with hm1 | hm2
              · exact hv (hm1 ▸ hk₀_f ▸ C.mem_verts.mpr ⟨a₀, rfl⟩)
              · exact max_cycle_no_consec_nbr C hmax hv (prevIdx i) (C.inj (hk₀_f.symm.trans hm2) ▸ (Finset.mem_filter.mp ha₀_N).2) (by rw [nextIdx_prevIdx hℓ]; exact hvi)
          · obtain ⟨kb, hkb_T, hkb_f, _⟩ := ha_in_TC' b hb hbi hbv
            have hne_k : kb ≠ k₀ := fun heq => hba (C.inj (hkb_f.symm.trans (heq ▸ hk₀_f)))
            rcases hTC'_consec k₀ hk₀_T kb hkb_T hne_k.symm with h1 | h2
            · have hm : C'.f kb ∈ ({C.f (prevIdx a₀), C.f (nextIdx a₀)} : Finset W) := by
                rw [h1, ← hk₀_nbr]; exact Finset.mem_insert_self _ _
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with hm1 | hm2
              · exact max_cycle_no_consec_nbr C hmax hv (prevIdx a₀) (C.inj (hkb_f.symm.trans hm1) ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2) (by rw [nextIdx_prevIdx hℓ]; exact (Finset.mem_filter.mp ha₀_N).2)
              · exact max_cycle_no_consec_nbr C hmax hv a₀ (Finset.mem_filter.mp ha₀_N).2 (C.inj (hkb_f.symm.trans hm2) ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2)
            · have hm : C'.f kb ∈ ({C.f (prevIdx a₀), C.f (nextIdx a₀)} : Finset W) := by
                rw [h2, ← hk₀_nbr]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with hm1 | hm2
              · exact max_cycle_no_consec_nbr C hmax hv (prevIdx a₀) (C.inj (hkb_f.symm.trans hm1) ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2) (by rw [nextIdx_prevIdx hℓ]; exact (Finset.mem_filter.mp ha₀_N).2)
              · exact max_cycle_no_consec_nbr C hmax hv a₀ (Finset.mem_filter.mp ha₀_N).2 (C.inj (hkb_f.symm.trans hm2) ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2)
    have hpa₀_or_na₀ : (∃ k₁ ∈ T_C', C'.f k₁ = C.f (prevIdx a₀)) ∨ (∃ k₁ ∈ T_C', C'.f k₁ = C.f (nextIdx a₀)) := by
      rcases hTC'_has_nbr k₀ hk₀_T with hp_T | hn_T
      · have hm : C'.f (prevIdx k₀) ∈ ({C.f (prevIdx a₀), C.f (nextIdx a₀)} : Finset W) := by
          rw [← hk₀_nbr]; exact Finset.mem_insert_self _ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h1 | h2
        · exact Or.inl ⟨prevIdx k₀, hp_T, h1⟩
        · exact Or.inr ⟨prevIdx k₀, hp_T, h2⟩
      · have hm : C'.f (nextIdx k₀) ∈ ({C.f (prevIdx a₀), C.f (nextIdx a₀)} : Finset W) := by
          rw [← hk₀_nbr]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h1 | h2
        · exact Or.inl ⟨nextIdx k₀, hn_T, h1⟩
        · exact Or.inr ⟨nextIdx k₀, hn_T, h2⟩
    rcases hpa₀_or_na₀ with ⟨k₁, hk₁_T, hk₁_f⟩ | ⟨k₁, hk₁_T, hk₁_f⟩
    · have hpa₀_case : prevIdx a₀ ∈ S_idx → prevIdx a₀ = nextIdx vt1 := fun hS => by
        obtain ⟨k', hk'f, hk'nbr⟩ := hinterior_C' (prevIdx a₀) (hz_interior _ hS)
        have hk'_eq : k' = k₁ := C'.inj (hk'f.trans hk₁_f.symm)
        rw [hk'_eq] at hk'nbr
        have hnon := (mem_TC_iff_non_adj C' (C.f u_t) k₁).mp hk₁_T
        have hppa_na : ¬ H.Adj (C.f u_t) (C.f (prevIdx (prevIdx a₀))) := by
          have hm : C.f (prevIdx (prevIdx a₀)) ∈ ({C'.f (prevIdx k₁), C'.f (nextIdx k₁)} : Finset W) := by
            rw [hk'nbr]; exact Finset.mem_insert_self _ _
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h2
          · rw [h1]; exact hnon.2.1
          · rw [h2]; exact hnon.2.2
        have hppa_mem : prevIdx (prevIdx a₀) ∈ A_miss :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hS).2.1⟩, hppa_na⟩
        rcases hAmiss_sub _ hppa_mem with heq | heq
        · exact False.elim (prevIdx_prevIdx_ne_self hℓ a₀ heq)
        · rw [← nextIdx_prevIdx hℓ (prevIdx a₀), heq]
      have hSbad_sub : S_bad ⊆ {nextIdx vt1, nextIdx a₀} := by
        intro z hz
        have hzS : z ∈ S_idx := (Finset.mem_filter.mp hz).1
        rcases (Finset.mem_filter.mp hz).2 with hp | hn
        · have hmem : prevIdx z ∈ A_miss :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hzS).2.1⟩, hp⟩
          rcases hAmiss_sub _ hmem with heq | heq
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (by rw [← nextIdx_prevIdx hℓ z, heq]))
          · rw [← nextIdx_prevIdx hℓ z, heq]; exact Finset.mem_insert_self _ _
        · have hmem : nextIdx z ∈ A_miss :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hzS).2.2⟩, hn⟩
          rcases hAmiss_sub _ hmem with heq | heq
          · have hz_eq : z = prevIdx a₀ := by rw [← prevIdx_nextIdx hℓ z, heq]
            have hvt_eq := hpa₀_case (hz_eq ▸ hzS)
            rw [hz_eq, hvt_eq]; exact Finset.mem_insert_self _ _
          · exfalso; exact hwt_not_S (by rw [← heq, prevIdx_nextIdx hℓ]; exact hzS)
      exact (Finset.card_le_card hSbad_sub).trans (Finset.card_le_two)
    · have hna₀_not_S : nextIdx a₀ ∉ S_idx := fun hS => by
        obtain ⟨k', hk'f, hk'nbr⟩ := hinterior_C' (nextIdx a₀) (hz_interior _ hS)
        have hk'_eq : k' = k₁ := C'.inj (hk'f.trans hk₁_f.symm)
        rw [hk'_eq] at hk'nbr
        have hnon := (mem_TC_iff_non_adj C' (C.f u_t) k₁).mp hk₁_T
        have hnna_na : ¬ H.Adj (C.f u_t) (C.f (nextIdx (nextIdx a₀))) := by
          have hm : C.f (nextIdx (nextIdx a₀)) ∈ ({C'.f (prevIdx k₁), C'.f (nextIdx k₁)} : Finset W) := by
            rw [hk'nbr]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h2
          · rw [h1]; exact hnon.2.1
          · rw [h2]; exact hnon.2.2
        have hnna_mem : nextIdx (nextIdx a₀) ∈ A_miss :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hS).2.2⟩, hnna_na⟩
        rcases hAmiss_sub _ hnna_mem with heq | heq
        · exact nextIdx_nextIdx_ne_self hℓ a₀ heq
        · exact hwt_not_S (by rw [← heq, prevIdx_nextIdx hℓ]; exact hS)
      have hSbad_sub : S_bad ⊆ {nextIdx vt1, prevIdx a₀} := by
        intro z hz
        have hzS : z ∈ S_idx := (Finset.mem_filter.mp hz).1
        rcases (Finset.mem_filter.mp hz).2 with hp | hn
        · have hmem : prevIdx z ∈ A_miss :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hzS).2.1⟩, hp⟩
          rcases hAmiss_sub _ hmem with heq | heq
          · exfalso; exact hna₀_not_S (by rw [← heq, nextIdx_prevIdx hℓ]; exact hzS)
          · rw [← nextIdx_prevIdx hℓ z, heq]; exact Finset.mem_insert_self _ _
        · have hmem : nextIdx z ∈ A_miss :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hzS).2.2⟩, hn⟩
          rcases hAmiss_sub _ hmem with heq | heq
          · rw [← prevIdx_nextIdx hℓ z, heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          · exfalso; exact hwt_not_S (by rw [← heq, prevIdx_nextIdx hℓ]; exact hzS)
      exact (Finset.card_le_card hSbad_sub).trans (Finset.card_le_two)
  · push Not at hex
    have hSbad_sub : S_bad ⊆ {prevIdx i, nextIdx vt1} := by
      intro z hz
      have hzS : z ∈ S_idx := (Finset.mem_filter.mp hz).1
      rcases (Finset.mem_filter.mp hz).2 with hp | hn
      · have hmem : prevIdx z ∈ A_miss :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hzS).2.1⟩, hp⟩
        by_cases h1 : prevIdx z = i
        · exfalso; exact hui_not_S (by rw [← h1, nextIdx_prevIdx hℓ]; exact hzS)
        · have h2 := hex _ hmem h1
          rw [← nextIdx_prevIdx hℓ z, h2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · have hmem : nextIdx z ∈ A_miss :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hzS).2.2⟩, hn⟩
        by_cases h1 : nextIdx z = i
        · rw [← prevIdx_nextIdx hℓ z, h1]; exact Finset.mem_insert_self _ _
        · have h2 := hex _ hmem h1
          exfalso; exact hwt_not_S (by rw [← h2, prevIdx_nextIdx hℓ]; exact hzS)
    exact (Finset.card_le_card hSbad_sub).trans (Finset.card_le_two)

end WOWII190
