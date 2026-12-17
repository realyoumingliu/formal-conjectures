import WOWII190.HoaLemma9Case2Prep

namespace WOWII190

open SimpleGraph Finset Classical

variable {W : Type*} [Fintype W] [DecidableEq W]

section Case2Body

omit [Fintype W] [DecidableEq W] in
private lemma list_append4_p1 (v : W) (p1 p2 p3 : List W) (d : ℕ) (hd : d < p1.length) :
    ([v] ++ p1 ++ p2 ++ p3)[1 + d]'(by simp; omega) = p1[d] := by
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_append_right (by simp)]
  simp only [List.length_singleton, Nat.add_sub_cancel_left]

omit [Fintype W] [DecidableEq W] in
private lemma list_append4_p2 (v : W) (p1 p2 p3 : List W) (d : ℕ) (hd : d < p2.length) :
    ([v] ++ p1 ++ p2 ++ p3)[1 + p1.length + d]'(by simp; omega) = p2[d] := by
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
  congr 1; simp; omega

omit [Fintype W] [DecidableEq W] in
private lemma list_append4_p3 (v : W) (p1 p2 p3 : List W) (d : ℕ) (hd : d < p3.length) :
    ([v] ++ p1 ++ p2 ++ p3)[1 + p1.length + p2.length + d]'(by simp; omega) = p3[d] := by
  rw [List.getElem_append_right (by simp; omega)]
  congr 1; simp; omega

omit [Fintype W] in
private lemma hoa9_c2_build_C' {H : SimpleGraph W} {ℓ : ℕ}
    (C : CycleVec H ℓ) {v : W} (hv : v ∉ C.verts)
    {t i b : Fin ℓ}
    (hvi1 : H.Adj v (C.f (nextIdx (nextIdx (nextIdx i)))))
    (hvb : H.Adj v (C.f b))
    (hp_pb : H.Adj (C.f (nextIdx (nextIdx t))) (C.f (prevIdx b)))
    (hui_q : H.Adj (C.f (nextIdx i)) (C.f (nextIdx (nextIdx (nextIdx t)))))
    (hℓ8 : 8 ≤ ℓ)
    (hd_qp : cycDist (nextIdx (nextIdx (nextIdx t))) (nextIdx (nextIdx t)) = ℓ - 1)
    (hb_lo : 2 ≤ cycDist (nextIdx (nextIdx (nextIdx t))) b)
    (hd_qpb : cycDist (nextIdx (nextIdx (nextIdx t))) (prevIdx b) + 1 =
              cycDist (nextIdx (nextIdx (nextIdx t))) b)
    (hb_le_i : cycDist (nextIdx (nextIdx (nextIdx t))) b ≤
               cycDist (nextIdx (nextIdx (nextIdx t))) i)
    (hd_qui : cycDist (nextIdx (nextIdx (nextIdx t))) (nextIdx i) =
              cycDist (nextIdx (nextIdx (nextIdx t))) i + 1)
    (hd_qwi : cycDist (nextIdx (nextIdx (nextIdx t))) (nextIdx (nextIdx i)) =
              cycDist (nextIdx (nextIdx (nextIdx t))) (nextIdx i) + 1)
    (hd_qvi1 : cycDist (nextIdx (nextIdx (nextIdx t))) (nextIdx (nextIdx (nextIdx i))) =
               cycDist (nextIdx (nextIdx (nextIdx t))) (nextIdx (nextIdx i)) + 1)
    (hvi1_hi : cycDist (nextIdx (nextIdx (nextIdx t))) (nextIdx (nextIdx (nextIdx i))) ≤ ℓ - 3) :
    ∃ C' : CycleVec H ℓ,
      C.f (nextIdx (nextIdx i)) ∉ C'.verts ∧
      (∀ x : Fin ℓ,
        (cycDist (nextIdx (nextIdx (nextIdx t))) (nextIdx (nextIdx (nextIdx i))) <
           cycDist (nextIdx (nextIdx (nextIdx t))) x ∧
         cycDist (nextIdx (nextIdx (nextIdx t))) x < ℓ - 1) ∨
        (0 < cycDist (nextIdx (nextIdx (nextIdx t))) x ∧
         cycDist (nextIdx (nextIdx (nextIdx t))) x <
           cycDist (nextIdx (nextIdx (nextIdx t))) (prevIdx b)) ∨
        (cycDist (nextIdx (nextIdx (nextIdx t))) b < cycDist (nextIdx (nextIdx (nextIdx t))) x ∧
         cycDist (nextIdx (nextIdx (nextIdx t))) x <
           cycDist (nextIdx (nextIdx (nextIdx t))) (nextIdx i)) →
        ∃ k : Fin ℓ, C'.f k = C.f x ∧
          ({C'.f (prevIdx k), C'.f (nextIdx k)} : Finset W) = {C.f (prevIdx x), C.f (nextIdx x)}) ∧
      C'.f ⟨ℓ - 1, by have := C.hm; omega⟩ = C.f b ∧
      ({C'.f (prevIdx ⟨ℓ - 1, by have := C.hm; omega⟩), C'.f (nextIdx ⟨ℓ - 1, by have := C.hm; omega⟩)} : Finset W) =
        {C.f (nextIdx b), v} := by
  have hℓ := C.hm
  let p := nextIdx (nextIdx t); let q := nextIdx p
  let u_i := nextIdx i; let w_i := nextIdx u_i; let vi1 := nextIdx w_i
  change cycDist q p = ℓ - 1 at hd_qp
  change 2 ≤ cycDist q b at hb_lo
  change cycDist q (prevIdx b) + 1 = cycDist q b at hd_qpb
  change cycDist q b ≤ cycDist q i at hb_le_i
  change cycDist q u_i = cycDist q i + 1 at hd_qui
  change cycDist q w_i = cycDist q u_i + 1 at hd_qwi
  change cycDist q vi1 = cycDist q w_i + 1 at hd_qvi1
  change cycDist q vi1 ≤ ℓ - 3 at hvi1_hi
  let p1 := arcFwd C vi1 p
  let p2 := arcRev C (prevIdx b) q
  let p3 := arcRev C u_i b
  have hp1len : p1.length = cycDist vi1 p + 1 := arcFwd_length C vi1 p
  have hp2len : p2.length = cycDist q (prevIdx b) + 1 := arcRev_length C (prevIdx b) q
  have hp3len : p3.length = cycDist b u_i + 1 := arcRev_length C u_i b
  have hne1 : p1 ≠ [] := by intro h; rw [h] at hp1len; simp at hp1len
  have hne2 : p2 ≠ [] := by intro h; rw [h] at hp2len; simp at hp2len
  have hne3 : p3 ≠ [] := by intro h; rw [h] at hp3len; simp at hp3len
  have ht1 := cycDist_add_of_le q vi1 p (by omega)
  have ht3 := cycDist_add_of_le q b u_i (by omega)
  let L : List W := [v] ++ p1 ++ p2 ++ p3
  have hlenL : L.length = ℓ := by
    simp only [L, List.length_append, List.length_singleton]; omega
  have hneL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL; omega
  have hnodupL : L.Nodup := by
    have heq : L = ([[v], p1, p2, p3]).flatten := by simp only [L, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
    rw [heq]
    apply nodup_concat_of_pairwise_disj
    · intro B hB; simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl | rfl | rfl
      · exact List.nodup_singleton v
      · exact arcFwd_nodup C _ _
      · exact arcRev_nodup C _ _
      · exact arcRev_nodup C _ _
    · have hd0 : cycDist q q = 0 := cycDist_self _
      have hi1 := arcFwd_in_interval C (base := q) (p := vi1) (q := p) (by omega)
      have hi2 := arcRev_in_interval C (base := q) (p := q) (q := prevIdx b) (by rw [hd0]; exact Nat.zero_le _)
      have hi3 := arcRev_in_interval C (base := q) (p := b) (q := u_i) (by omega)
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true]
      exact ⟨⟨not_mem_of_in_interval C hv hi1, not_mem_of_in_interval C hv hi2, not_mem_of_in_interval C hv hi3⟩,
             ⟨disj_of_cycDist_intervals C hi1 hi2 (by omega), disj_of_cycDist_intervals C hi1 hi3 (by omega)⟩,
             disj_of_cycDist_intervals C hi2 hi3 (by omega), fun _ h => False.elim h⟩
  have hc1 : ([v] ++ p1).IsChain H.Adj :=
    isChain_append_of_adj (List.isChain_singleton v) (arcFwd_isChain C _ _)
      (List.cons_ne_nil _ _) hne1 (by simp only [List.getLast_singleton, p1, arcFwd_head]; exact hvi1)
  have hc2 : ([v] ++ p1 ++ p2).IsChain H.Adj :=
    isChain_append_of_adj hc1 (arcRev_isChain C _ _)
      (List.append_ne_nil_of_right_ne_nil _ hne1) hne2
      (by rw [List.getLast_append_of_ne_nil _ hne1]; simp only [p1, p2, arcFwd_getLast, arcRev_head]; exact hp_pb)
  have hcL : L.IsChain H.Adj :=
    isChain_append_of_adj hc2 (arcRev_isChain C _ _)
      (List.append_ne_nil_of_right_ne_nil _ hne2) hne3
      (by rw [List.getLast_append_of_ne_nil _ hne2]; simp only [p2, p3, arcRev_getLast, arcRev_head]; exact hui_q.symm)
  have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
    have hlast : L.getLast hneL = C.f b := by
      dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hne3]; exact arcRev_getLast C _ _
    have hhead : L.head hneL = v := by simp only [L, List.append_assoc, List.cons_append, List.nil_append, List.head_cons]
    rw [hlast, hhead]; exact hvb.symm
  refine ⟨cycleVecOfListEq L hℓ hlenL hnodupL hcL hwrapL, ?_, ?_, ?_, ?_⟩
  · rw [cycleVecOfListEq_mem_verts]
    intro hmem
    simp only [L, List.mem_append, List.mem_singleton] at hmem
    rcases hmem with ((h1 | h2) | h3) | h4
    · exact hv (h1 ▸ C.mem_verts.mpr ⟨w_i, rfl⟩)
    · have hi1 := arcFwd_in_interval C (base := q) (p := vi1) (q := p) (by omega)
      obtain ⟨k, hk, hlo, _⟩ := hi1 (C.f w_i) h2; have := C.inj hk; subst this; omega
    · have hd0 : cycDist q q = 0 := cycDist_self _
      have hi2 := arcRev_in_interval C (base := q) (p := q) (q := prevIdx b) (by rw [hd0]; exact Nat.zero_le _)
      obtain ⟨k, hk, _, hhi⟩ := hi2 (C.f w_i) h3; have := C.inj hk; subst this; omega
    · have hi3 := arcRev_in_interval C (base := q) (p := b) (q := u_i) (by omega)
      obtain ⟨k, hk, _, hhi⟩ := hi3 (C.f w_i) h4; have := C.inj hk; subst this; omega
  · intro x hcases
    change (cycDist q vi1 < cycDist q x ∧ cycDist q x < ℓ - 1) ∨
      (0 < cycDist q x ∧ cycDist q x < cycDist q (prevIdx b)) ∨
      (cycDist q b < cycDist q x ∧ cycDist q x < cycDist q u_i) at hcases
    rcases hcases with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
    · have hvix : cycDist vi1 x = cycDist q x - cycDist q vi1 := by
        have := cycDist_add_of_le q vi1 x (by omega); omega
      have htr := arcFwd_interior_triple C (a := vi1) (b := p) (x := x) (by omega) (by omega)
      let d := cycDist vi1 x
      have hnb := cycleVecOfListEq_nbrs_interior L hℓ hlenL hnodupL hcL hwrapL (1 + d) (by omega) (by omega)
      refine ⟨⟨1 + d, by omega⟩, ?_, ?_⟩
      · rw [hnb.1]; exact (list_append4_p1 v p1 p2 p3 d (by omega)).trans htr.2.1
      · rw [hnb.2.1, hnb.2.2]
        have h1 : L[1 + d - 1]'(by omega) = p1[d - 1]'(by omega) := by
          have heq : 1 + d - 1 = 1 + (d - 1) := by omega
          simp only [heq]; exact list_append4_p1 v p1 p2 p3 (d - 1) (by omega)
        have h2 : L[1 + d + 1]'(by omega) = p1[d + 1]'(by omega) := list_append4_p1 v p1 p2 p3 (d + 1) (by omega)
        rw [h1, h2, htr.1, htr.2.2]
    · have htr := arcRev_interior_triple C (a := prevIdx b) (b := q) (x := x) hx1 hx2
      let d := cycDist q (prevIdx b) - cycDist q x
      let j := 1 + p1.length + d
      have hnb := cycleVecOfListEq_nbrs_interior L hℓ hlenL hnodupL hcL hwrapL j (by omega) (by omega)
      refine ⟨⟨j, by omega⟩, ?_, ?_⟩
      · rw [hnb.1]; exact (list_append4_p2 v p1 p2 p3 d (by omega)).trans htr.2.1
      · rw [hnb.2.1, hnb.2.2]
        have h1 : L[j - 1]'(by omega) = p2[d - 1]'(by omega) := by
          have heq : j - 1 = 1 + p1.length + (d - 1) := by omega
          simp only [heq]; exact list_append4_p2 v p1 p2 p3 (d - 1) (by omega)
        have h2 : L[j + 1]'(by omega) = p2[d + 1]'(by omega) := list_append4_p2 v p1 p2 p3 (d + 1) (by omega)
        rw [h1, h2, htr.1, htr.2.2, Finset.pair_comm]
    · have hbx : cycDist b x = cycDist q x - cycDist q b := by
        have := cycDist_add_of_le q b x (by omega); omega
      have htr := arcRev_interior_triple C (a := u_i) (b := b) (x := x) (by omega) (by omega)
      let d := cycDist b u_i - cycDist b x
      let j := 1 + p1.length + p2.length + d
      have hnb := cycleVecOfListEq_nbrs_interior L hℓ hlenL hnodupL hcL hwrapL j (by omega) (by omega)
      refine ⟨⟨j, by omega⟩, ?_, ?_⟩
      · rw [hnb.1]; exact (list_append4_p3 v p1 p2 p3 d (by omega)).trans htr.2.1
      · rw [hnb.2.1, hnb.2.2]
        have h1 : L[j - 1]'(by omega) = p3[d - 1]'(by omega) := by
          have heq : j - 1 = 1 + p1.length + p2.length + (d - 1) := by omega
          simp only [heq]; exact list_append4_p3 v p1 p2 p3 (d - 1) (by omega)
        have h2 : L[j + 1]'(by omega) = p3[d + 1]'(by omega) := list_append4_p3 v p1 p2 p3 (d + 1) (by omega)
        rw [h1, h2, htr.1, htr.2.2, Finset.pair_comm]
  · have hnb := cycleVecOfListEq_nbrs_last L hℓ hlenL hnodupL hcL hwrapL
    rw [hnb.1]
    have hget : L[ℓ - 1]'(by omega) = p3[cycDist b u_i]'(by omega) := by
      have heq : ℓ - 1 = 1 + p1.length + p2.length + cycDist b u_i := by omega
      simp only [heq]; exact list_append4_p3 v p1 p2 p3 (cycDist b u_i) (by omega)
    rw [hget, arcRev_getElem_eq]
    have h0 : cycDist b u_i - cycDist b u_i = 0 := Nat.sub_self _
    rw [h0]; congr 1; apply Fin.ext; simp only [shiftFwd, Nat.add_zero, Nat.mod_eq_of_lt b.2]
  · have hnb := cycleVecOfListEq_nbrs_last L hℓ hlenL hnodupL hcL hwrapL
    rw [hnb.2.1, hnb.2.2]
    have h0 : L[0]'(by omega) = v := by simp only [L, List.append_assoc, List.cons_append, List.nil_append, List.getElem_cons_zero]
    have hm2 : L[ℓ - 2]'(by omega) = C.f (nextIdx b) := by
      have hget : L[ℓ - 2]'(by omega) = p3[cycDist b u_i - 1]'(by omega) := by
        have heq : ℓ - 2 = 1 + p1.length + p2.length + (cycDist b u_i - 1) := by omega
        simp only [heq]; exact list_append4_p3 v p1 p2 p3 (cycDist b u_i - 1) (by omega)
      rw [hget, arcRev_getElem_eq]
      have heq : cycDist b u_i - (cycDist b u_i - 1) = 1 := by omega
      rw [heq]
      have hs1 := shiftFwd_add_one hℓ b 0
      have hs0 : shiftFwd (by omega : 0 < ℓ) b 0 = b := by apply Fin.ext; simp only [shiftFwd, Nat.add_zero, Nat.mod_eq_of_lt b.2]
      rw [hs1, hs0]
    rw [hm2, h0]

private lemma hoa9_c2_tail (H : SimpleGraph W) [DecidableRel H.Adj]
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
    {v : W} (hv : v ∉ C.verts) (hdegv : H.degree v = μ) (hdegv2 : 2 ≤ H.degree v)
    {t i b : Fin ℓ}
    (ht_mem : t ∈ Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a)))
    (hTC_eq : Finset.univ \ (Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a)) ∪
      (Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a))).image nextIdx ∪
      (Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a))).image prevIdx) =
      {nextIdx (nextIdx t), nextIdx (nextIdx (nextIdx t))})
    (hv5_mem : nextIdx (nextIdx (nextIdx (nextIdx (nextIdx t)))) ∈
      Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a)))
    (hi_mem : i ∈ Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a)))
    (hi_ne_t : i ≠ t)
    (hui_q : H.Adj (C.f (nextIdx i)) (C.f (nextIdx (nextIdx (nextIdx t)))))
    (hb_mem : b ∈ Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a)))
    (hp_pb : H.Adj (C.f (nextIdx (nextIdx t))) (C.f (prevIdx b)))
    (hwi_not_C' : C.f (nextIdx (nextIdx i)) ∉ C'.verts)
    (hinterior_C' : ∀ x : Fin ℓ,
      (cycDist (nextIdx (nextIdx (nextIdx t))) (nextIdx (nextIdx (nextIdx i))) <
         cycDist (nextIdx (nextIdx (nextIdx t))) x ∧
       cycDist (nextIdx (nextIdx (nextIdx t))) x < ℓ - 1) ∨
      (0 < cycDist (nextIdx (nextIdx (nextIdx t))) x ∧
       cycDist (nextIdx (nextIdx (nextIdx t))) x <
         cycDist (nextIdx (nextIdx (nextIdx t))) (prevIdx b)) ∨
      (cycDist (nextIdx (nextIdx (nextIdx t))) b < cycDist (nextIdx (nextIdx (nextIdx t))) x ∧
       cycDist (nextIdx (nextIdx (nextIdx t))) x <
         cycDist (nextIdx (nextIdx (nextIdx t))) (nextIdx i)) →
      ∃ k : Fin ℓ, C'.f k = C.f x ∧
        ({C'.f (prevIdx k), C'.f (nextIdx k)} : Finset W) = {C.f (prevIdx x), C.f (nextIdx x)})
    (hb_on_C'1 : C'.f ⟨ℓ - 1, by have := C.hm; omega⟩ = C.f b)
    (hb_on_C'2 : ({C'.f (prevIdx ⟨ℓ - 1, by have := C.hm; omega⟩), C'.f (nextIdx ⟨ℓ - 1, by have := C.hm; omega⟩)} : Finset W) =
      {C.f (nextIdx b), v})
    (hℓ8 : 8 ≤ ℓ)
    (hb_le_i : cycDist (nextIdx (nextIdx (nextIdx t))) b ≤ cycDist (nextIdx (nextIdx (nextIdx t))) i) : False := by
  have hℓ := C.hm
  let Nv := Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a))
  let S_idx := Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f (prevIdx a)) ∧ H.Adj v (C.f (nextIdx a)))
  let T_C := Finset.univ \ (Nv ∪ Nv.image nextIdx ∪ Nv.image prevIdx)
  let u_t := nextIdx t; let p := nextIdx u_t; let q := nextIdx p; let w_t := nextIdx q; let vt1 := nextIdx w_t
  let u_i := nextIdx i; let w_i := nextIdx u_i; let vi1 := nextIdx w_i
  change T_C = {p, q} at hTC_eq
  change cycDist q b ≤ cycDist q i at hb_le_i
  change C.f w_i ∉ C'.verts at hwi_not_C'
  change ∀ x : Fin ℓ,
      (cycDist q vi1 < cycDist q x ∧ cycDist q x < ℓ - 1) ∨
      (0 < cycDist q x ∧ cycDist q x < cycDist q (prevIdx b)) ∨
      (cycDist q b < cycDist q x ∧ cycDist q x < cycDist q u_i) →
      ∃ k : Fin ℓ, C'.f k = C.f x ∧
        ({C'.f (prevIdx k), C'.f (nextIdx k)} : Finset W) = {C.f (prevIdx x), C.f (nextIdx x)} at hinterior_C'
  have hdom : ∀ x ∉ C.verts, ∀ y ∉ C.verts, ¬ H.Adj x y := hdom_all C
  have hsigma3_n : ∀ x y z : W, x ≠ y → x ≠ z → y ≠ z →
      ¬ H.Adj x y → ¬ H.Adj x z → ¬ H.Adj y z →
      Fintype.card W ≤ H.degree x + H.degree y + H.degree z :=
    fun x y z h1 h2 h3 h4 h5 h6 => hσ3_ge.trans (hsigma3 x y z h1 h2 h3 h4 h5 h6)
  have hne : Nv.Nonempty := ⟨t, ht_mem⟩
  have hcl2 := hoa9_claim2_empty_J H htough C hmax hdom_all hℓ_lt hσ3_ge hsigma3 hμ_max hμ_ge hcontra hv hdegv hdegv2 hne
  have hcl34 := hoa9_claim3_and_claim4 H htough C hmax hdom_all hℓ_lt hσ3_ge hsigma3 hμ_max hμ_ge hcontra hv hdegv hdegv2
  have hL4_prev := hoa_lemma4_indep_prev H C hmax hdom hsigma3_n hv hdegv2
  have hvt : H.Adj v (C.f t) := (Finset.mem_filter.mp ht_mem).2
  have hv5 : H.Adj v (C.f vt1) := (Finset.mem_filter.mp hv5_mem).2
  have hvi : H.Adj v (C.f i) := (Finset.mem_filter.mp hi_mem).2
  have hvb : H.Adj v (C.f b) := (Finset.mem_filter.mp hb_mem).2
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
  have hNv_rng : ∀ x : Fin ℓ, H.Adj v (C.f x) → 2 ≤ cycDist q x ∧ cycDist q x ≤ ℓ - 3 := by
    intro x hvx
    have hlt := cycDist_lt (by omega : 0 < ℓ) q x
    have h0 : cycDist q x ≠ 0 := fun h => hnq ((cycDist_eq_zero_iff _ _).mp h ▸ hvx)
    have h1 : cycDist q x ≠ 1 := fun h => hnwt (cycDist_eq_of_eq_mod (hd_qw.trans h.symm) ▸ hvx)
    have h_m1 : cycDist q x ≠ ℓ - 1 := fun h => hnp (cycDist_eq_of_eq_mod (hd_qp.trans h.symm) ▸ hvx)
    have h_m2 : cycDist q x ≠ ℓ - 2 := fun h => hnut (cycDist_eq_of_eq_mod (hd_qut.trans h.symm) ▸ hvx)
    omega
  have hui_not_S : u_i ∉ S_idx := fun h => by
    have hN := hoa9_claim5_nbr_eq H htough C hmax hdom_all hℓ_lt hσ3_ge hsigma3 hμ_max hμ_ge hcontra hv hdegv hdegv2 h
    have hq_in : C.f q ∈ H.neighborFinset (C.f u_i) := (H.mem_neighborFinset _ _).mpr hui_q
    rw [hN] at hq_in
    exact hnq ((H.mem_neighborFinset _ _).mp hq_in)
  have hwi_not_Nv : w_i ∉ Nv := fun h => hui_not_S (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by rw [prevIdx_nextIdx hℓ]; exact hvi, (Finset.mem_filter.mp h).2⟩)
  have hwi_not_T : w_i ∉ T_C := by
    rw [hTC_eq]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h => hi_ne_t (nextIdx_injective hℓ (nextIdx_injective hℓ h)),
            fun h => hnut (by have : i = u_t := nextIdx_injective hℓ (nextIdx_injective hℓ h); exact this ▸ hvi)⟩
  have hwi_in_Nm : w_i ∈ Nv.image prevIdx := by
    by_contra hnot
    apply hwi_not_T
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => ?_⟩
    rcases Finset.mem_union.mp hm with h1 | h2
    · rcases Finset.mem_union.mp h1 with hN | hP
      · exact hwi_not_Nv hN
      · obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp hP
        have haui : a = u_i := nextIdx_injective hℓ hae
        exact max_cycle_no_consec_nbr C hmax hv i hvi (by rw [show nextIdx i = u_i from rfl, ← haui]; exact (Finset.mem_filter.mp ha).2)
    · exact hnot h2
  have hvi1_mem : vi1 ∈ Nv := by
    obtain ⟨c, hc, hce⟩ := Finset.mem_image.mp hwi_in_Nm
    have : vi1 = c := by rw [show vi1 = nextIdx w_i from rfl, ← hce, nextIdx_prevIdx hℓ]
    rwa [this]
  have hvi1 : H.Adj v (C.f vi1) := (Finset.mem_filter.mp hvi1_mem).2
  have hi_rng := hNv_rng i hvi
  have hb_rng := hNv_rng b hvb
  have hvi1_rng := hNv_rng vi1 hvi1
  have hd_qui : cycDist q u_i = cycDist q i + 1 :=
    cycDist_nextIdx_right hℓ q i (fun h => by
      have : i = p := by rw [← prevIdx_nextIdx hℓ i, h]; exact prevIdx_nextIdx hℓ p
      exact hnp (this ▸ hvi))
  have hd_qwi : cycDist q w_i = cycDist q u_i + 1 :=
    cycDist_nextIdx_right hℓ q u_i (fun h => hwi_not_T (by show nextIdx u_i ∈ T_C; rw [h]; exact hq_in_T))
  have hd_qvi1 : cycDist q vi1 = cycDist q w_i + 1 :=
    cycDist_nextIdx_right hℓ q w_i (fun h => hnq (h ▸ hvi1))
  have hd_qpb : cycDist q (prevIdx b) + 1 = cycDist q b :=
    cycDist_prevIdx_right hℓ q b (fun h => hnq (h.symm ▸ hvb))
  have hdeg_wi : H.degree (C.f w_i) = μ := by
    have hle := hμ_max C' (C.f w_i) hwi_not_C'
    have hge : μ ≤ H.degree (C.f w_i) := by
      have := hcl34.2.2.2.2.2.2.1 vi1 hvi1_mem
      rwa [prevIdx_nextIdx hℓ] at this
    omega
  have hne_nbr : H.neighborFinset (C.f w_i) ≠ H.neighborFinset v := by
    intro heq
    have hui_in : C.f u_i ∈ H.neighborFinset (C.f w_i) := (H.mem_neighborFinset _ _).mpr (C.adj u_i).symm
    rw [heq] at hui_in
    exact max_cycle_no_consec_nbr C hmax hv i hvi ((H.mem_neighborFinset _ _).mp hui_in)
  have hpb_not_S : prevIdx b ∉ S_idx := fun h => by
    have hN := hoa9_claim5_nbr_eq H htough C hmax hdom_all hℓ_lt hσ3_ge hsigma3 hμ_max hμ_ge hcontra hv hdegv hdegv2 h
    have hp_in : C.f p ∈ H.neighborFinset (C.f (prevIdx b)) := (H.mem_neighborFinset _ _).mpr hp_pb.symm
    rw [hN] at hp_in
    exact hnp ((H.mem_neighborFinset _ _).mp hp_in)
  have hwi_not_S : w_i ∉ S_idx := fun h => by
    have h1 := (Finset.mem_filter.mp h).2.1
    rw [prevIdx_nextIdx hℓ] at h1
    exact max_cycle_no_consec_nbr C hmax hv i hvi h1
  have hz_interior : ∀ z ∈ S_idx,
      (cycDist q vi1 < cycDist q z ∧ cycDist q z < ℓ - 1) ∨
      (0 < cycDist q z ∧ cycDist q z < cycDist q (prevIdx b)) ∨
      (cycDist q b < cycDist q z ∧ cycDist q z < cycDist q u_i) := by
    intro z hzS
    have hvpz : H.Adj v (C.f (prevIdx z)) := (Finset.mem_filter.mp hzS).2.1
    have hvnz : H.Adj v (C.f (nextIdx z)) := (Finset.mem_filter.mp hzS).2.2
    have hlt := cycDist_lt (by omega : 0 < ℓ) q z
    have hnz_Nv : ¬ H.Adj v (C.f z) := fun h => max_cycle_no_consec_nbr C hmax hv z h hvnz
    have hz_ne_q : z ≠ q := fun h => hnp (by rw [show p = prevIdx q from (prevIdx_nextIdx hℓ p).symm, ← h]; exact hvpz)
    have hz_ne_p : z ≠ p := fun h => hnq (by rw [show q = nextIdx p from rfl, ← h]; exact hvnz)
    have hz_ne_b : z ≠ b := fun h => hnz_Nv (h ▸ hvb)
    have hz_ne_vi1 : z ≠ vi1 := fun h => hnz_Nv (h ▸ hvi1)
    have hz_ne_pb : z ≠ prevIdx b := fun h => hpb_not_S (h ▸ hzS)
    have hz_ne_ui : z ≠ u_i := fun h => hui_not_S (h ▸ hzS)
    have hz_ne_wi : z ≠ w_i := fun h => hwi_not_S (h ▸ hzS)
    have h0 : cycDist q z ≠ 0 := fun h => hz_ne_q ((cycDist_eq_zero_iff _ _).mp h).symm
    have hm1 : cycDist q z ≠ ℓ - 1 := fun h => hz_ne_p (cycDist_eq_of_eq_mod (h.trans hd_qp.symm))
    have hpb' : cycDist q z ≠ cycDist q (prevIdx b) := fun h => hz_ne_pb (cycDist_eq_of_eq_mod h)
    have hb' : cycDist q z ≠ cycDist q b := fun h => hz_ne_b (cycDist_eq_of_eq_mod h)
    have hui' : cycDist q z ≠ cycDist q u_i := fun h => hz_ne_ui (cycDist_eq_of_eq_mod h)
    have hwi' : cycDist q z ≠ cycDist q w_i := fun h => hz_ne_wi (cycDist_eq_of_eq_mod h)
    have hvi1' : cycDist q z ≠ cycDist q vi1 := fun h => hz_ne_vi1 (cycDist_eq_of_eq_mod h)
    omega
  apply hoa9_common_1seg_contradiction H htough C C' hmax hdom_all hℓ_lt hσ3_ge hsigma3
    hμ_max hμ_ge hcontra hv hwi_not_C' hdegv hdeg_wi (by omega) hne_nbr
    (fun z hzS => hinterior_C' z (hz_interior z hzS))
  let A_miss := Nv.filter (fun a => ¬ H.Adj (C.f w_i) (C.f a))
  let S_bad := S_idx.filter (fun z => ¬ H.Adj (C.f w_i) (C.f (prevIdx z)) ∨ ¬ H.Adj (C.f w_i) (C.f (nextIdx z)))
  have hvi1_not_Amiss : vi1 ∉ A_miss := fun h => (Finset.mem_filter.mp h).2 (C.adj w_i)
  have hcl34' := hoa9_claim3_and_claim4 H htough C' hmax hdom_all hℓ_lt hσ3_ge hsigma3 hμ_max hμ_ge hcontra
    hwi_not_C' hdeg_wi (by omega)
  let N' := Finset.univ.filter (fun a : Fin ℓ => H.Adj (C.f w_i) (C'.f a))
  let T_C' := Finset.univ \ (N' ∪ N'.image nextIdx ∪ N'.image prevIdx)
  obtain ⟨t', _, hTC'_eq, _⟩ := hcl34'.2.2.2.2.1
  change T_C' = {nextIdx (nextIdx t'), nextIdx (nextIdx (nextIdx t'))} at hTC'_eq
  have hTC'_consec : ∀ k₁ ∈ T_C', ∀ k₂ ∈ T_C', k₁ ≠ k₂ → k₂ = prevIdx k₁ ∨ k₂ = nextIdx k₁ := by
    intro k₁ hk₁ k₂ hk₂ hne12
    rw [hTC'_eq] at hk₁ hk₂; simp only [Finset.mem_insert, Finset.mem_singleton] at hk₁ hk₂
    rcases hk₁ with rfl | rfl <;> rcases hk₂ with rfl | rfl
    · exact False.elim (hne12 rfl)
    · exact Or.inr rfl
    · exact Or.inl (prevIdx_nextIdx hℓ _).symm
    · exact False.elim (hne12 rfl)
  have hTC'_has_nbr : ∀ k₁ ∈ T_C', prevIdx k₁ ∈ T_C' ∨ nextIdx k₁ ∈ T_C' := by
    intro k₁ hk₁
    rw [hTC'_eq] at hk₁ ⊢; simp only [Finset.mem_insert, Finset.mem_singleton] at hk₁ ⊢
    rcases hk₁ with rfl | rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl (Or.inl (prevIdx_nextIdx hℓ _))
  have hwi_no_prev : ∀ a ∈ Nv, ¬ H.Adj (C.f w_i) (C.f (prevIdx a)) := fun a ha =>
    hL4_prev _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨vi1, hvi1_mem, congrArg C.f (prevIdx_nextIdx hℓ w_i)⟩)))
             _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)))
  have hwi_no_next : ∀ a ∈ Nv, a ≠ i → ¬ H.Adj (C.f w_i) (C.f (nextIdx a)) := fun a ha hai => by
    have hna_notN : nextIdx a ∉ Nv := fun h => max_cycle_no_consec_nbr C hmax hv a (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp h).2
    have hseg_na : segStart Nv hne (nextIdx a) = a := segStart_nextIdx_of_mem hℓ Nv hne ha hna_notN
    have hui_notN : u_i ∉ Nv := fun h => max_cycle_no_consec_nbr C hmax hv i hvi (Finset.mem_filter.mp h).2
    have hseg_wi : segStart Nv hne (prevIdx vi1) = i := by
      rw [prevIdx_nextIdx hℓ]
      exact (segStart_nextIdx_of_not_mem hℓ Nv hne hwi_not_Nv).trans (segStart_nextIdx_of_mem hℓ Nv hne hi_mem hui_notN)
    exact fun hadj => hcl2 a ha vi1 hvi1_mem (by rw [hseg_na, hseg_wi]; exact hai) (by rw [prevIdx_nextIdx hℓ]; exact hadj.symm)
  have ha_in_TC' : ∀ a ∈ A_miss, a ≠ i → a ≠ b →
      ∃ k : Fin ℓ, k ∈ T_C' ∧ C'.f k = C.f a ∧
        ({C'.f (prevIdx k), C'.f (nextIdx k)} : Finset W) = {C.f (prevIdx a), C.f (nextIdx a)} := by
    intro a ha hai hab
    have haN : a ∈ Nv := (Finset.mem_filter.mp ha).1
    have ha_na : ¬ H.Adj (C.f w_i) (C.f a) := (Finset.mem_filter.mp ha).2
    have ha_ne_vi1 : a ≠ vi1 := fun h => hvi1_not_Amiss (h ▸ ha)
    have ha_rng := hNv_rng a (Finset.mem_filter.mp haN).2
    have ha_ne_pb : cycDist q a ≠ cycDist q (prevIdx b) := fun h =>
      max_cycle_no_consec_nbr C hmax hv (prevIdx b) (cycDist_eq_of_eq_mod h.symm ▸ (Finset.mem_filter.mp haN).2) (by rw [nextIdx_prevIdx hℓ]; exact hvb)
    have ha_ne_b : cycDist q a ≠ cycDist q b := fun h => hab (cycDist_eq_of_eq_mod h)
    have ha_ne_ui : cycDist q a ≠ cycDist q u_i := fun h =>
      max_cycle_no_consec_nbr C hmax hv i hvi (by rw [show nextIdx i = u_i from rfl, cycDist_eq_of_eq_mod h.symm]; exact (Finset.mem_filter.mp haN).2)
    have ha_ne_wi : cycDist q a ≠ cycDist q w_i := fun h => hwi_not_Nv (cycDist_eq_of_eq_mod h ▸ haN)
    have ha_ne_vi1' : cycDist q a ≠ cycDist q vi1 := fun h => ha_ne_vi1 (cycDist_eq_of_eq_mod h)
    obtain ⟨k, hkf, hknbr⟩ := hinterior_C' a (by omega)
    refine ⟨k, ?_, hkf, hknbr⟩
    rw [mem_TC_iff_non_adj]
    refine ⟨hkf ▸ ha_na, ?_, ?_⟩
    · have hm : C'.f (prevIdx k) ∈ ({C.f (prevIdx a), C.f (nextIdx a)} : Finset W) := by
        rw [← hknbr]; exact Finset.mem_insert_self _ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h2
      · rw [h1]; exact hwi_no_prev a haN
      · rw [h2]; exact hwi_no_next a haN hai
    · have hm : C'.f (nextIdx k) ∈ ({C.f (prevIdx a), C.f (nextIdx a)} : Finset W) := by
        rw [← hknbr]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h2
      · rw [h1]; exact hwi_no_prev a haN
      · rw [h2]; exact hwi_no_next a haN hai
  by_cases hex : ∃ a₀ ∈ A_miss, a₀ ≠ i ∧ a₀ ≠ b
  · obtain ⟨a₀, ha₀, ha₀_ne_i, ha₀_ne_b⟩ := hex
    obtain ⟨k₀, hk₀_T, hk₀_f, hk₀_nbr⟩ := ha_in_TC' a₀ ha₀ ha₀_ne_i ha₀_ne_b
    have ha₀_N : a₀ ∈ Nv := (Finset.mem_filter.mp ha₀).1
    have hAmiss_sub : ∀ c ∈ A_miss, c = a₀ ∨ c = i := by
      intro c hc
      by_cases hci : c = i
      · exact Or.inr hci
      · by_cases hca : c = a₀
        · exact Or.inl hca
        · exfalso
          by_cases hcb : c = b
          · have hb_T : (⟨ℓ - 1, by omega⟩ : Fin ℓ) ∈ T_C' := by
              rw [mem_TC_iff_non_adj]
              refine ⟨hb_on_C'1 ▸ hcb ▸ (Finset.mem_filter.mp hc).2, ?_, ?_⟩
              · have hm : C'.f (prevIdx ⟨ℓ - 1, by omega⟩) ∈ ({C.f (nextIdx b), v} : Finset W) := by
                  rw [← hb_on_C'2]; exact Finset.mem_insert_self _ _
                simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                rcases hm with h1 | h2
                · rw [h1]; exact hwi_no_next b hb_mem (hcb ▸ hci)
                · rw [h2]; exact fun hadj => hwi_not_Nv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm⟩)
              · have hm : C'.f (nextIdx ⟨ℓ - 1, by omega⟩) ∈ ({C.f (nextIdx b), v} : Finset W) := by
                  rw [← hb_on_C'2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
                simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                rcases hm with h1 | h2
                · rw [h1]; exact hwi_no_next b hb_mem (hcb ▸ hci)
                · rw [h2]; exact fun hadj => hwi_not_Nv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm⟩)
            have hne_k : (⟨ℓ - 1, by omega⟩ : Fin ℓ) ≠ k₀ := fun heq =>
              ha₀_ne_b (C.inj (hk₀_f.symm.trans (by rw [← heq]; exact hb_on_C'1)))
            rcases hTC'_consec ⟨ℓ - 1, by omega⟩ hb_T k₀ hk₀_T hne_k with h1 | h2
            · have hm : C'.f k₀ ∈ ({C.f (nextIdx b), v} : Finset W) := by
                rw [h1, ← hb_on_C'2]; exact Finset.mem_insert_self _ _
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with hm1 | hm2
              · exact max_cycle_no_consec_nbr C hmax hv b hvb (C.inj (hk₀_f.symm.trans hm1) ▸ (Finset.mem_filter.mp ha₀_N).2)
              · exact hv (hm2 ▸ hk₀_f ▸ C.mem_verts.mpr ⟨a₀, rfl⟩)
            · have hm : C'.f k₀ ∈ ({C.f (nextIdx b), v} : Finset W) := by
                rw [h2, ← hb_on_C'2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with hm1 | hm2
              · exact max_cycle_no_consec_nbr C hmax hv b hvb (C.inj (hk₀_f.symm.trans hm1) ▸ (Finset.mem_filter.mp ha₀_N).2)
              · exact hv (hm2 ▸ hk₀_f ▸ C.mem_verts.mpr ⟨a₀, rfl⟩)
          · obtain ⟨kc, hkc_T, hkc_f, _⟩ := ha_in_TC' c hc hci hcb
            have hne_k : kc ≠ k₀ := fun heq => hca (C.inj (hkc_f.symm.trans (heq ▸ hk₀_f)))
            rcases hTC'_consec k₀ hk₀_T kc hkc_T hne_k.symm with h1 | h2
            · have hm : C'.f kc ∈ ({C.f (prevIdx a₀), C.f (nextIdx a₀)} : Finset W) := by
                rw [h1, ← hk₀_nbr]; exact Finset.mem_insert_self _ _
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with hm1 | hm2
              · exact max_cycle_no_consec_nbr C hmax hv (prevIdx a₀) (C.inj (hkc_f.symm.trans hm1) ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2) (by rw [nextIdx_prevIdx hℓ]; exact (Finset.mem_filter.mp ha₀_N).2)
              · exact max_cycle_no_consec_nbr C hmax hv a₀ (Finset.mem_filter.mp ha₀_N).2 (C.inj (hkc_f.symm.trans hm2) ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2)
            · have hm : C'.f kc ∈ ({C.f (prevIdx a₀), C.f (nextIdx a₀)} : Finset W) := by
                rw [h2, ← hk₀_nbr]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with hm1 | hm2
              · exact max_cycle_no_consec_nbr C hmax hv (prevIdx a₀) (C.inj (hkc_f.symm.trans hm1) ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2) (by rw [nextIdx_prevIdx hℓ]; exact (Finset.mem_filter.mp ha₀_N).2)
              · exact max_cycle_no_consec_nbr C hmax hv a₀ (Finset.mem_filter.mp ha₀_N).2 (C.inj (hkc_f.symm.trans hm2) ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2)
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
    · have hpa₀_not_S : prevIdx a₀ ∉ S_idx := fun hS => by
        obtain ⟨k', hk'f, hk'nbr⟩ := hinterior_C' (prevIdx a₀) (hz_interior _ hS)
        have hk'_eq : k' = k₁ := C'.inj (hk'f.trans hk₁_f.symm)
        rw [hk'_eq] at hk'nbr
        have hnon := (mem_TC_iff_non_adj C' (C.f w_i) k₁).mp hk₁_T
        have hppa_na : ¬ H.Adj (C.f w_i) (C.f (prevIdx (prevIdx a₀))) := by
          have hm : C.f (prevIdx (prevIdx a₀)) ∈ ({C'.f (prevIdx k₁), C'.f (nextIdx k₁)} : Finset W) := by
            rw [hk'nbr]; exact Finset.mem_insert_self _ _
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h2
          · rw [h1]; exact hnon.2.1
          · rw [h2]; exact hnon.2.2
        have hppa_mem : prevIdx (prevIdx a₀) ∈ A_miss :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hS).2.1⟩, hppa_na⟩
        rcases hAmiss_sub _ hppa_mem with heq | heq
        · exact prevIdx_prevIdx_ne_self hℓ a₀ heq
        · exact hui_not_S (by rw [show u_i = nextIdx i from rfl, ← heq, nextIdx_prevIdx hℓ]; exact hS)
      have hSbad_sub : S_bad ⊆ {prevIdx i, nextIdx a₀} := by
        intro z hz
        have hzS : z ∈ S_idx := (Finset.mem_filter.mp hz).1
        rcases (Finset.mem_filter.mp hz).2 with hp | hn
        · have hmem : prevIdx z ∈ A_miss :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hzS).2.1⟩, hp⟩
          rcases hAmiss_sub _ hmem with heq | heq
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (by rw [← nextIdx_prevIdx hℓ z, heq]))
          · exfalso; exact hui_not_S (by rw [show u_i = nextIdx i from rfl, ← heq, nextIdx_prevIdx hℓ]; exact hzS)
        · have hmem : nextIdx z ∈ A_miss :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hzS).2.2⟩, hn⟩
          rcases hAmiss_sub _ hmem with heq | heq
          · exfalso; exact hpa₀_not_S (by rw [← heq, prevIdx_nextIdx hℓ]; exact hzS)
          · rw [← prevIdx_nextIdx hℓ z, heq]; exact Finset.mem_insert_self _ _
      exact (Finset.card_le_card hSbad_sub).trans (Finset.card_le_two)
    · have hna₀_case : nextIdx a₀ ∈ S_idx → nextIdx a₀ = prevIdx i := fun hS => by
        obtain ⟨k', hk'f, hk'nbr⟩ := hinterior_C' (nextIdx a₀) (hz_interior _ hS)
        have hk'_eq : k' = k₁ := C'.inj (hk'f.trans hk₁_f.symm)
        rw [hk'_eq] at hk'nbr
        have hnon := (mem_TC_iff_non_adj C' (C.f w_i) k₁).mp hk₁_T
        have hnna_na : ¬ H.Adj (C.f w_i) (C.f (nextIdx (nextIdx a₀))) := by
          have hm : C.f (nextIdx (nextIdx a₀)) ∈ ({C'.f (prevIdx k₁), C'.f (nextIdx k₁)} : Finset W) := by
            rw [hk'nbr]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h2
          · rw [h1]; exact hnon.2.1
          · rw [h2]; exact hnon.2.2
        have hnna_mem : nextIdx (nextIdx a₀) ∈ A_miss :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hS).2.2⟩, hnna_na⟩
        rcases hAmiss_sub _ hnna_mem with heq | heq
        · exact False.elim (nextIdx_nextIdx_ne_self hℓ a₀ heq)
        · rw [← prevIdx_nextIdx hℓ (nextIdx a₀), heq]
      have hSbad_sub : S_bad ⊆ {prevIdx i, prevIdx a₀} := by
        intro z hz
        have hzS : z ∈ S_idx := (Finset.mem_filter.mp hz).1
        rcases (Finset.mem_filter.mp hz).2 with hp | hn
        · have hmem : prevIdx z ∈ A_miss :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hzS).2.1⟩, hp⟩
          rcases hAmiss_sub _ hmem with heq | heq
          · have hz_eq : z = nextIdx a₀ := by rw [← nextIdx_prevIdx hℓ z, heq]
            have hi_eq := hna₀_case (hz_eq ▸ hzS)
            rw [hz_eq, hi_eq]; exact Finset.mem_insert_self _ _
          · exfalso; exact hui_not_S (by rw [show u_i = nextIdx i from rfl, ← heq, nextIdx_prevIdx hℓ]; exact hzS)
        · have hmem : nextIdx z ∈ A_miss :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hzS).2.2⟩, hn⟩
          rcases hAmiss_sub _ hmem with heq | heq
          · rw [← prevIdx_nextIdx hℓ z, heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          · rw [← prevIdx_nextIdx hℓ z, heq]; exact Finset.mem_insert_self _ _
      exact (Finset.card_le_card hSbad_sub).trans (Finset.card_le_two)
  · push Not at hex
    have hSbad_sub : S_bad ⊆ {prevIdx i, nextIdx b} := by
      intro z hz
      have hzS : z ∈ S_idx := (Finset.mem_filter.mp hz).1
      rcases (Finset.mem_filter.mp hz).2 with hp | hn
      · have hmem : prevIdx z ∈ A_miss :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hzS).2.1⟩, hp⟩
        by_cases h1 : prevIdx z = i
        · exfalso; exact hui_not_S (by rw [show u_i = nextIdx i from rfl, ← h1, nextIdx_prevIdx hℓ]; exact hzS)
        · have h2 := hex _ hmem h1
          rw [← nextIdx_prevIdx hℓ z, h2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · have hmem : nextIdx z ∈ A_miss :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hzS).2.2⟩, hn⟩
        by_cases h1 : nextIdx z = i
        · rw [← prevIdx_nextIdx hℓ z, h1]; exact Finset.mem_insert_self _ _
        · have h2 := hex _ hmem h1
          exfalso; exact hpb_not_S (by rw [← h2, prevIdx_nextIdx hℓ]; exact hzS)
    exact (Finset.card_le_card hSbad_sub).trans (Finset.card_le_two)

end Case2Body

/-- **Hoa Lemma 9 Case 2 (`hoa9_case2_false`, Full 0-Sorry)**:
Under the Lemma 9 contradiction hypothesis, NO `i ∈ Nv` with `i ≠ t` can satisfy `u_i ~ q` (`w_t⁻`). -/
theorem hoa9_case2_false (H : SimpleGraph W) [DecidableRel H.Adj]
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
    (hui_q : H.Adj (C.f (nextIdx i)) (C.f (nextIdx (nextIdx (nextIdx t))))) : False := by
  have hℓ := C.hm
  let Nv := Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a))
  let S_idx := Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f (prevIdx a)) ∧ H.Adj v (C.f (nextIdx a)))
  let T_C := Finset.univ \ (Nv ∪ Nv.image nextIdx ∪ Nv.image prevIdx)
  let u_t := nextIdx t; let p := nextIdx u_t; let q := nextIdx p; let w_t := nextIdx q; let vt1 := nextIdx w_t
  have hTC_eq_raw := hTC_eq
  change T_C = {p, q} at hTC_eq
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
  have hd_qw : cycDist q w_t = 1 := by
    have := cycDist_nextIdx_right hℓ q q (nextIdx_ne_self hℓ q); rw [cycDist_self] at this; exact this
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
  let u_i := nextIdx i; let w_i := nextIdx u_i; let vi1 := nextIdx w_i
  have hui_not_S : u_i ∉ S_idx := fun h => by
    have hN := hoa9_claim5_nbr_eq H htough C hmax hdom_all hℓ_lt hσ3_ge hsigma3 hμ_max hμ_ge hcontra hv hdegv hdegv2 h
    have hq_in : C.f q ∈ H.neighborFinset (C.f u_i) := (H.mem_neighborFinset _ _).mpr hui_q
    rw [hN] at hq_in
    exact hnq ((H.mem_neighborFinset _ _).mp hq_in)
  have hwi_not_Nv : w_i ∉ Nv := fun h => hui_not_S (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by rw [prevIdx_nextIdx hℓ]; exact hvi, (Finset.mem_filter.mp h).2⟩)
  have hwi_not_T : w_i ∉ T_C := by
    rw [hTC_eq]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h => hi_ne_t (nextIdx_injective hℓ (nextIdx_injective hℓ h)),
            fun h => hnut (by have : i = u_t := nextIdx_injective hℓ (nextIdx_injective hℓ h); exact this ▸ hvi)⟩
  have hwi_in_Nm : w_i ∈ Nv.image prevIdx := by
    by_contra hnot
    apply hwi_not_T
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => ?_⟩
    rcases Finset.mem_union.mp hm with h1 | h2
    · rcases Finset.mem_union.mp h1 with hN | hP
      · exact hwi_not_Nv hN
      · obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp hP
        have haui : a = u_i := nextIdx_injective hℓ hae
        exact max_cycle_no_consec_nbr C hmax hv i hvi (by rw [show nextIdx i = u_i from rfl, ← haui]; exact (Finset.mem_filter.mp ha).2)
    · exact hnot h2
  have hvi1_mem : vi1 ∈ Nv := by
    obtain ⟨c, hc, hce⟩ := Finset.mem_image.mp hwi_in_Nm
    have : vi1 = c := by rw [show vi1 = nextIdx w_i from rfl, ← hce, nextIdx_prevIdx hℓ]
    rwa [this]
  have hvi1 : H.Adj v (C.f vi1) := (Finset.mem_filter.mp hvi1_mem).2
  have hi_rng := hNv_rng i hvi
  have hvi1_rng := hNv_rng vi1 hvi1
  have hdi_lt_t : cycDist q i < ℓ - 3 := by
    have : cycDist q i ≠ ℓ - 3 := fun h => hi_ne_t (cycDist_eq_of_eq_mod (h.trans hd_qt.symm))
    omega
  have hd_qui : cycDist q u_i = cycDist q i + 1 :=
    cycDist_nextIdx_right hℓ q i (fun h => by
      have : i = p := by rw [← prevIdx_nextIdx hℓ i, h]; exact prevIdx_nextIdx hℓ p
      exact hnp (this ▸ hvi))
  have hd_qwi : cycDist q w_i = cycDist q u_i + 1 :=
    cycDist_nextIdx_right hℓ q u_i (fun h => hwi_not_T (by show nextIdx u_i ∈ T_C; rw [h]; exact hq_in_T))
  have hd_qvi1 : cycDist q vi1 = cycDist q w_i + 1 :=
    cycDist_nextIdx_right hℓ q w_i (fun h => hnq (h ▸ hvi1))
  have hℓ8 : 8 ≤ ℓ := by omega
  have hnot_ut_wt : ¬ H.Adj (C.f u_t) (C.f w_t) := by
    have hd_ut_p : cycDist u_t p = 1 := by
      have := cycDist_nextIdx_right hℓ u_t u_t (nextIdx_ne_self hℓ _); rw [cycDist_self] at this; exact this
    have hd_ut_q : cycDist u_t q = 2 := by
      have := cycDist_nextIdx_right hℓ u_t p (fun h => hut_ne_q h.symm); change cycDist u_t q = cycDist u_t p + 1 at this; omega
    have hwt_ne_ut : w_t ≠ u_t := fun h => by have := congrArg (cycDist q) h; omega
    have hd_ut_wt : cycDist u_t w_t = 3 := by
      have := cycDist_nextIdx_right hℓ u_t q hwt_ne_ut
      change cycDist u_t w_t = cycDist u_t q + 1 at this; omega
    have hd_ut_i : cycDist u_t i = cycDist q i + 2 := by
      have h2 := cycDist_add_symm q u_t hut_ne_q.symm
      have h3 := cycDist_add_of_le q i u_t (by omega)
      have h4 := cycDist_add_symm i u_t (fun h => hnut (h ▸ hvi))
      omega
    have hd_ut_ui : cycDist u_t u_i = cycDist u_t i + 1 :=
      cycDist_nextIdx_right hℓ u_t i (fun h => by change u_i = u_t at h; have := congrArg (cycDist q) h; omega)
    have hd_ut_t : cycDist u_t t = ℓ - 1 := by
      have h1 : cycDist t u_t = 1 := by
        have := cycDist_nextIdx_right hℓ t t (nextIdx_ne_self hℓ t); rw [cycDist_self] at this; exact this
      have := cycDist_add_symm t u_t (nextIdx_ne_self hℓ t).symm; omega
    have h_lo : 4 ≤ cycDist u_t i := by omega
    have h_hi : cycDist u_t i ≤ ℓ - 3 := by omega
    exact hoa9_c2_no_ut_wt C hmax hv hvt hvi (by omega) hd_ut_p hd_ut_q hd_ut_wt h_lo h_hi hd_ut_ui hd_ut_t hui_q
  obtain ⟨b, hb_mem, hp_pb⟩ := hoa9_c2_exists_b H htough C hmax hdom_all hℓ_lt hσ3_ge hsigma3
    hμ_max hμ_ge hcontra hv hdegv hdegv2 ht_mem hTC_eq_raw hv5_mem hℓ8 hnot_ut_wt
  have hvb : H.Adj v (C.f b) := (Finset.mem_filter.mp hb_mem).2
  have hb_rng := hNv_rng b hvb
  have hb_ne_q : b ≠ q := fun h => hnq (h ▸ hvb)
  have hd_qpb : cycDist q (prevIdx b) + 1 = cycDist q b := cycDist_prevIdx_right hℓ q b hb_ne_q.symm
  have hb_le_i : cycDist q b ≤ cycDist q i := by
    by_contra hgt
    have hb_ne_ui : b ≠ u_i := fun h => max_cycle_no_consec_nbr C hmax hv i hvi (by rw [show nextIdx i = u_i from rfl, ← h]; exact hvb)
    have hne_db_ui : cycDist q b ≠ cycDist q u_i := fun h => hb_ne_ui (cycDist_eq_of_eq_mod h)
    have hlt_ui_b : cycDist q u_i < cycDist q b := by omega
    exact hoa9_c2_b_le_i C hmax hv hvi hvb (by omega) hd_qp hi_rng.1 hd_qui hd_qpb hb_rng.2 hlt_ui_b hui_q hp_pb
  obtain ⟨C', hwi_not_C', hinterior_C', hb_on_C'1, hb_on_C'2⟩ :=
    hoa9_c2_build_C' C hv hvi1 hvb hp_pb hui_q hℓ8 hd_qp hb_rng.1 hd_qpb hb_le_i hd_qui hd_qwi hd_qvi1 hvi1_rng.2
  exact hoa9_c2_tail H htough C C' hmax hdom_all hℓ_lt hσ3_ge hsigma3
    hμ_max hμ_ge hcontra hv hdegv hdegv2 ht_mem hTC_eq_raw hv5_mem hi_mem hi_ne_t hui_q
    hb_mem hp_pb hwi_not_C' hinterior_C' hb_on_C'1 hb_on_C'2 hℓ8 hb_le_i

end WOWII190
