import WOWII190.HoaLemma4Part1

namespace WOWII190

open SimpleGraph Finset Classical

variable {W : Type*} [Fintype W] [DecidableEq W]

/-! ## Hoa (1998) Lemma 4 Full Theorem (`HoaLemma4.lean`, 0 sorry)
Completes Broersma–van den Heuvel–Veldman (1993) Observation 1:
`(V \ C.verts) ∪ N_C(v)⁺ ∪ N_C(S)⁺` is an independent set in `H`.
-/

omit [Fintype W] [DecidableEq W] in
lemma disj_of_cycDist_intervals {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ)
    {base : Fin ℓ} {L₁ L₂ : List W} {lo₁ hi₁ lo₂ hi₂ : ℕ}
    (h1 : ∀ x ∈ L₁, ∃ k : Fin ℓ, C.f k = x ∧ lo₁ ≤ cycDist base k ∧ cycDist base k ≤ hi₁)
    (h2 : ∀ x ∈ L₂, ∃ k : Fin ℓ, C.f k = x ∧ lo₂ ≤ cycDist base k ∧ cycDist base k ≤ hi₂)
    (hsep : hi₁ < lo₂ ∨ hi₂ < lo₁) : List.Disjoint L₁ L₂ := by
  intro x hx1 hx2
  obtain ⟨k₁, rfl, h1a, h1b⟩ := h1 x hx1
  obtain ⟨k₂, hk2, h2a, h2b⟩ := h2 (C.f k₁) hx2
  have heq : k₂ = k₁ := C.inj hk2
  subst heq; omega

omit [Fintype W] [DecidableEq W] in
lemma arcFwd_in_interval {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ)
    {base p q : Fin ℓ} (hpq : cycDist base p ≤ cycDist base q) :
    ∀ x ∈ arcFwd C p q, ∃ k : Fin ℓ, C.f k = x ∧ cycDist base p ≤ cycDist base k ∧ cycDist base k ≤ cycDist base q := by
  intro x hx
  obtain ⟨k, hk, _⟩ := (mem_arcFwd_iff C p q x).mp hx
  subst hk
  have hb := mem_arcFwd_cycDist_bounds C hpq hx
  exact ⟨k, rfl, hb.1, hb.2⟩

omit [Fintype W] [DecidableEq W] in
lemma arcRev_in_interval {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ)
    {base p q : Fin ℓ} (hpq : cycDist base p ≤ cycDist base q) :
    ∀ x ∈ arcRev C q p, ∃ k : Fin ℓ, C.f k = x ∧ cycDist base p ≤ cycDist base k ∧ cycDist base k ≤ cycDist base q := by
  intro x hx
  dsimp only [arcRev] at hx; rw [List.mem_reverse] at hx
  exact arcFwd_in_interval C hpq x hx

omit [Fintype W] [DecidableEq W] in
lemma singleton_in_interval {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ)
    {base k : Fin ℓ} :
    ∀ x ∈ ([C.f k] : List W), ∃ m : Fin ℓ, C.f m = x ∧ cycDist base k ≤ cycDist base m ∧ cycDist base m ≤ cycDist base k := by
  intro x hx; simp at hx; subst hx; exact ⟨k, rfl, le_rfl, le_rfl⟩

omit [Fintype W] in
lemma not_mem_of_in_interval {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ)
    {v : W} (hv : v ∉ C.verts) {base : Fin ℓ} {L : List W} {lo hi : ℕ}
    (h : ∀ x ∈ L, ∃ k : Fin ℓ, C.f k = x ∧ lo ≤ cycDist base k ∧ cycDist base k ≤ hi) :
    List.Disjoint [v] L := by
  intro x hx1 hx2; simp at hx1; subst hx1
  obtain ⟨k, hk, _, _⟩ := h x hx2
  exact hv (C.mem_verts.mpr ⟨k, hk⟩)

omit [Fintype W] in
lemma nodup_7blocks {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ)
    {v : W} (hv : v ∉ C.verts) {base : Fin ℓ}
    {B1 B2 B3 B4 B5 B6 : List W}
    {lo1 hi1 lo2 hi2 lo3 hi3 lo4 hi4 lo5 hi5 lo6 hi6 : ℕ}
    (hn1 : B1.Nodup) (hn2 : B2.Nodup) (hn3 : B3.Nodup)
    (hn4 : B4.Nodup) (hn5 : B5.Nodup) (hn6 : B6.Nodup)
    (hi1' : ∀ x ∈ B1, ∃ k : Fin ℓ, C.f k = x ∧ lo1 ≤ cycDist base k ∧ cycDist base k ≤ hi1)
    (hi2' : ∀ x ∈ B2, ∃ k : Fin ℓ, C.f k = x ∧ lo2 ≤ cycDist base k ∧ cycDist base k ≤ hi2)
    (hi3' : ∀ x ∈ B3, ∃ k : Fin ℓ, C.f k = x ∧ lo3 ≤ cycDist base k ∧ cycDist base k ≤ hi3)
    (hi4' : ∀ x ∈ B4, ∃ k : Fin ℓ, C.f k = x ∧ lo4 ≤ cycDist base k ∧ cycDist base k ≤ hi4)
    (hi5' : ∀ x ∈ B5, ∃ k : Fin ℓ, C.f k = x ∧ lo5 ≤ cycDist base k ∧ cycDist base k ≤ hi5)
    (hi6' : ∀ x ∈ B6, ∃ k : Fin ℓ, C.f k = x ∧ lo6 ≤ cycDist base k ∧ cycDist base k ≤ hi6)
    (h12 : hi1 < lo2 ∨ hi2 < lo1) (h13 : hi1 < lo3 ∨ hi3 < lo1) (h14 : hi1 < lo4 ∨ hi4 < lo1)
    (h15 : hi1 < lo5 ∨ hi5 < lo1) (h16 : hi1 < lo6 ∨ hi6 < lo1)
    (h23 : hi2 < lo3 ∨ hi3 < lo2) (h24 : hi2 < lo4 ∨ hi4 < lo2) (h25 : hi2 < lo5 ∨ hi5 < lo2)
    (h26 : hi2 < lo6 ∨ hi6 < lo2) (h34 : hi3 < lo4 ∨ hi4 < lo3) (h35 : hi3 < lo5 ∨ hi5 < lo3)
    (h36 : hi3 < lo6 ∨ hi6 < lo3) (h45 : hi4 < lo5 ∨ hi5 < lo4) (h46 : hi4 < lo6 ∨ hi6 < lo4)
    (h56 : hi5 < lo6 ∨ hi6 < lo5) :
    ([v] ++ B1 ++ B2 ++ B3 ++ B4 ++ B5 ++ B6).Nodup := by
  have heq : [v] ++ B1 ++ B2 ++ B3 ++ B4 ++ B5 ++ B6 =
      ([[v], B1, B2, B3, B4, B5, B6]).flatten := by simp [List.append_assoc]
  rw [heq]
  apply nodup_concat_of_pairwise_disj
  · intro B hB; simp at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact List.nodup_singleton v
    · exact hn1
    · exact hn2
    · exact hn3
    · exact hn4
    · exact hn5
    · exact hn6
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true]
    exact ⟨⟨not_mem_of_in_interval C hv hi1', not_mem_of_in_interval C hv hi2',
      not_mem_of_in_interval C hv hi3', not_mem_of_in_interval C hv hi4',
      not_mem_of_in_interval C hv hi5', not_mem_of_in_interval C hv hi6'⟩,
      ⟨disj_of_cycDist_intervals C hi1' hi2' h12, disj_of_cycDist_intervals C hi1' hi3' h13,
       disj_of_cycDist_intervals C hi1' hi4' h14, disj_of_cycDist_intervals C hi1' hi5' h15,
       disj_of_cycDist_intervals C hi1' hi6' h16⟩,
      ⟨disj_of_cycDist_intervals C hi2' hi3' h23, disj_of_cycDist_intervals C hi2' hi4' h24,
       disj_of_cycDist_intervals C hi2' hi5' h25, disj_of_cycDist_intervals C hi2' hi6' h26⟩,
      ⟨disj_of_cycDist_intervals C hi3' hi4' h34, disj_of_cycDist_intervals C hi3' hi5' h35,
       disj_of_cycDist_intervals C hi3' hi6' h36⟩,
      ⟨disj_of_cycDist_intervals C hi4' hi5' h45, disj_of_cycDist_intervals C hi4' hi6' h46⟩,
      disj_of_cycDist_intervals C hi5' hi6' h56, fun _ h => False.elim h⟩

omit [Fintype W] in
/-- **Hoa4 Splice (4b) Case A**: `i ∈ (b⁺ → c)`, `j ∈ (c⁺ → b)`. -/
lemma hoa4_splice_4b_caseA {H : SimpleGraph W} {ℓ : ℕ}
    (C : CycleVec H ℓ) (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    {v : W} (hv : v ∉ C.verts) {i j b c : Fin ℓ}
    (hv_ni : H.Adj v (C.f (nextIdx i)))
    (hv_pj : H.Adj v (C.f (prevIdx j)))
    (hb : H.Adj (C.f i) (C.f b)) (hc : H.Adj (C.f j) (C.f c))
    (hnb_nc : H.Adj (C.f (nextIdx b)) (C.f (nextIdx c)))
    (hord : cycDist (nextIdx b) (prevIdx i) < cycDist (nextIdx b) i ∧
            cycDist (nextIdx b) i < cycDist (nextIdx b) (nextIdx i) ∧
            cycDist (nextIdx b) (nextIdx i) ≤ cycDist (nextIdx b) c ∧
            cycDist (nextIdx b) c < cycDist (nextIdx b) (nextIdx c) ∧
            cycDist (nextIdx b) (nextIdx c) ≤ cycDist (nextIdx b) (prevIdx j) ∧
            cycDist (nextIdx b) (prevIdx j) < cycDist (nextIdx b) j ∧
            cycDist (nextIdx b) j < cycDist (nextIdx b) (nextIdx j) ∧
            cycDist (nextIdx b) (nextIdx j) ≤ cycDist (nextIdx b) b) : False := by
  have hℓ := C.hm
  have hd_nb_b : cycDist (nextIdx b) b = ℓ - 1 := by
    have h1 : cycDist b (nextIdx b) = 1 := by
      have := cycDist_nextIdx_right hℓ b b (nextIdx_ne_self hℓ b); rw [cycDist_self] at this; exact this
    have := cycDist_add_symm b (nextIdx b) (nextIdx_ne_self hℓ b).symm; omega
  have hs_i1 : cycDist (nextIdx b) i = cycDist (nextIdx b) (prevIdx i) + 1 := by
    have := cycDist_nextIdx_right hℓ (nextIdx b) (prevIdx i) (fun h => by rw [nextIdx_prevIdx hℓ] at h; rw [h, cycDist_self] at hord; omega)
    rw [nextIdx_prevIdx hℓ] at this; exact this
  have hs_i2 : cycDist (nextIdx b) (nextIdx i) = cycDist (nextIdx b) i + 1 :=
    cycDist_nextIdx_right hℓ (nextIdx b) i (fun h => by rw [h, cycDist_self] at hord; omega)
  have hs_c : cycDist (nextIdx b) (nextIdx c) = cycDist (nextIdx b) c + 1 :=
    cycDist_nextIdx_right hℓ (nextIdx b) c (fun h => by rw [h, cycDist_self] at hord; omega)
  have hs_j1 : cycDist (nextIdx b) j = cycDist (nextIdx b) (prevIdx j) + 1 := by
    have := cycDist_nextIdx_right hℓ (nextIdx b) (prevIdx j) (fun h => by rw [nextIdx_prevIdx hℓ] at h; rw [h, cycDist_self] at hord; omega)
    rw [nextIdx_prevIdx hℓ] at this; exact this
  have hs_j2 : cycDist (nextIdx b) (nextIdx j) = cycDist (nextIdx b) j + 1 :=
    cycDist_nextIdx_right hℓ (nextIdx b) j (fun h => by rw [h, cycDist_self] at hord; omega)
  let p1 := arcFwd C (nextIdx i) c
  let p2 := arcFwd C (nextIdx j) b
  let p3 := arcRev C (prevIdx i) (nextIdx b)
  let p4 := arcFwd C (nextIdx c) (prevIdx j)
  let L : List W := [v] ++ p1 ++ [C.f j] ++ p2 ++ [C.f i] ++ p3 ++ p4
  have hne1 : p1 ≠ [] := by intro h; have := congrArg List.length h; simp [p1, arcFwd_length] at this
  have hne2 : p2 ≠ [] := by intro h; have := congrArg List.length h; simp [p2, arcFwd_length] at this
  have hne3 : p3 ≠ [] := by intro h; have := congrArg List.length h; simp [p3, arcRev_length] at this
  have hne4 : p4 ≠ [] := by intro h; have := congrArg List.length h; simp [p4, arcFwd_length] at this
  have ht1 := cycDist_add_of_le (nextIdx b) (nextIdx i) c hord.2.2.1
  have ht2 := cycDist_add_of_le (nextIdx b) (nextIdx j) b hord.2.2.2.2.2.2.2
  have ht4 := cycDist_add_of_le (nextIdx b) (nextIdx c) (prevIdx j) hord.2.2.2.2.1
  have hlenL : L.length = ℓ + 1 := by
    simp only [L, p1, p2, p3, p4, List.length_append, List.length_singleton, arcFwd_length, arcRev_length]; omega
  have hneL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL
  have hnodupL : L.Nodup :=
    nodup_7blocks C hv (base := nextIdx b)
      (arcFwd_nodup C _ _) (List.nodup_singleton _) (arcFwd_nodup C _ _)
      (List.nodup_singleton _) (arcRev_nodup C _ _) (arcFwd_nodup C _ _)
      (arcFwd_in_interval C hord.2.2.1) (singleton_in_interval C)
      (arcFwd_in_interval C hord.2.2.2.2.2.2.2) (singleton_in_interval C)
      (arcRev_in_interval C (by rw [cycDist_self]; exact Nat.zero_le _))
      (arcFwd_in_interval C hord.2.2.2.2.1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hc1 : ([v] ++ p1).IsChain H.Adj :=
    isChain_append_of_adj (List.isChain_singleton v) (arcFwd_isChain C _ _)
      (List.cons_ne_nil _ _) hne1 (by simp [p1, arcFwd_head]; exact hv_ni)
  have hc2 : ([v] ++ p1 ++ [C.f j]).IsChain H.Adj :=
    isChain_append_of_adj hc1 (List.isChain_singleton _)
      (by simp) (List.cons_ne_nil _ _) (by rw [List.getLast_append_of_ne_nil _ hne1]; simp [p1, arcFwd_getLast]; exact hc.symm)
  have hc3 : ([v] ++ p1 ++ [C.f j] ++ p2).IsChain H.Adj :=
    isChain_append_of_adj hc2 (arcFwd_isChain C _ _)
      (by simp) hne2 (by rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; simp [p2, arcFwd_head]; exact C.adj j)
  have hc4 : ([v] ++ p1 ++ [C.f j] ++ p2 ++ [C.f i]).IsChain H.Adj :=
    isChain_append_of_adj hc3 (List.isChain_singleton _)
      (by simp) (List.cons_ne_nil _ _) (by rw [List.getLast_append_of_ne_nil _ hne2]; simp [p2, arcFwd_getLast]; exact hb.symm)
  have hc5 : ([v] ++ p1 ++ [C.f j] ++ p2 ++ [C.f i] ++ p3).IsChain H.Adj :=
    isChain_append_of_adj hc4 (arcRev_isChain C _ _)
      (by simp) hne3 (by rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; simp [p3, arcRev_head]; exact (C.adj_prev i).symm)
  have hcL : L.IsChain H.Adj :=
    isChain_append_of_adj hc5 (arcFwd_isChain C _ _)
      (by simp) hne4 (by rw [List.getLast_append_of_ne_nil _ hne3]; simp [p3, p4, arcRev_getLast, arcFwd_head]; exact hnb_nc)
  have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
    have hlast : L.getLast hneL = C.f (prevIdx j) := by
      dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hne4]; exact arcFwd_getLast C _ _
    have hhead : L.head hneL = v := by dsimp only [L]; simp
    rw [hlast, hhead]; exact hv_pj.symm
  have hC' := CycleVec.ofList L (by omega) hnodupL hcL hwrapL
  rw [hlenL] at hC'
  exact (hmax (ℓ + 1) (by omega)).false hC'

omit [Fintype W] in
/-- **Hoa4 Splice (4b) Case A-swap**: `j ∈ (b⁺ → c)`, `i ∈ (c⁺ → b)`. -/
lemma hoa4_splice_4b_caseA_swap {H : SimpleGraph W} {ℓ : ℕ}
    (C : CycleVec H ℓ) (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    {v : W} (hv : v ∉ C.verts) {i j b c : Fin ℓ}
    (hv_ni : H.Adj v (C.f (nextIdx i)))
    (hv_nj : H.Adj v (C.f (nextIdx j)))
    (hb : H.Adj (C.f i) (C.f b)) (hc : H.Adj (C.f j) (C.f c))
    (hnb_nc : H.Adj (C.f (nextIdx b)) (C.f (nextIdx c)))
    (hord : cycDist (nextIdx b) (prevIdx j) < cycDist (nextIdx b) j ∧
            cycDist (nextIdx b) j < cycDist (nextIdx b) (nextIdx j) ∧
            cycDist (nextIdx b) (nextIdx j) ≤ cycDist (nextIdx b) c ∧
            cycDist (nextIdx b) c < cycDist (nextIdx b) (nextIdx c) ∧
            cycDist (nextIdx b) (nextIdx c) ≤ cycDist (nextIdx b) (prevIdx i) ∧
            cycDist (nextIdx b) (prevIdx i) < cycDist (nextIdx b) i ∧
            cycDist (nextIdx b) i < cycDist (nextIdx b) (nextIdx i) ∧
            cycDist (nextIdx b) (nextIdx i) ≤ cycDist (nextIdx b) b) : False := by
  have hℓ := C.hm
  have hd_nb_b : cycDist (nextIdx b) b = ℓ - 1 := by
    have h1 : cycDist b (nextIdx b) = 1 := by
      have := cycDist_nextIdx_right hℓ b b (nextIdx_ne_self hℓ b); rw [cycDist_self] at this; exact this
    have := cycDist_add_symm b (nextIdx b) (nextIdx_ne_self hℓ b).symm; omega
  have hs_j1 : cycDist (nextIdx b) j = cycDist (nextIdx b) (prevIdx j) + 1 := by
    have := cycDist_nextIdx_right hℓ (nextIdx b) (prevIdx j) (fun h => by rw [nextIdx_prevIdx hℓ] at h; rw [h, cycDist_self] at hord; omega)
    rw [nextIdx_prevIdx hℓ] at this; exact this
  have hs_j2 : cycDist (nextIdx b) (nextIdx j) = cycDist (nextIdx b) j + 1 :=
    cycDist_nextIdx_right hℓ (nextIdx b) j (fun h => by rw [h, cycDist_self] at hord; omega)
  have hs_c : cycDist (nextIdx b) (nextIdx c) = cycDist (nextIdx b) c + 1 :=
    cycDist_nextIdx_right hℓ (nextIdx b) c (fun h => by rw [h, cycDist_self] at hord; omega)
  have hs_i1 : cycDist (nextIdx b) i = cycDist (nextIdx b) (prevIdx i) + 1 := by
    have := cycDist_nextIdx_right hℓ (nextIdx b) (prevIdx i) (fun h => by rw [nextIdx_prevIdx hℓ] at h; rw [h, cycDist_self] at hord; omega)
    rw [nextIdx_prevIdx hℓ] at this; exact this
  have hs_i2 : cycDist (nextIdx b) (nextIdx i) = cycDist (nextIdx b) i + 1 :=
    cycDist_nextIdx_right hℓ (nextIdx b) i (fun h => by rw [h, cycDist_self] at hord; omega)
  let q1 := arcFwd C (nextIdx j) c
  let q2 := arcRev C (prevIdx j) (nextIdx b)
  let q3 := arcFwd C (nextIdx c) (prevIdx i)
  let q4 := arcRev C b (nextIdx i)
  let L : List W := [v] ++ q1 ++ [C.f j] ++ q2 ++ q3 ++ [C.f i] ++ q4
  have hnq1 : q1 ≠ [] := by intro h; have := congrArg List.length h; simp [q1, arcFwd_length] at this
  have hnq2 : q2 ≠ [] := by intro h; have := congrArg List.length h; simp [q2, arcRev_length] at this
  have hnq3 : q3 ≠ [] := by intro h; have := congrArg List.length h; simp [q3, arcFwd_length] at this
  have hnq4 : q4 ≠ [] := by intro h; have := congrArg List.length h; simp [q4, arcRev_length] at this
  have ht1 := cycDist_add_of_le (nextIdx b) (nextIdx j) c hord.2.2.1
  have ht3 := cycDist_add_of_le (nextIdx b) (nextIdx c) (prevIdx i) hord.2.2.2.2.1
  have ht4 := cycDist_add_of_le (nextIdx b) (nextIdx i) b hord.2.2.2.2.2.2.2
  have hlenL : L.length = ℓ + 1 := by
    simp only [L, q1, q2, q3, q4, List.length_append, List.length_singleton, arcFwd_length, arcRev_length]; omega
  have hneL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL
  have hnodupL : L.Nodup :=
    nodup_7blocks C hv (base := nextIdx b)
      (arcFwd_nodup C _ _) (List.nodup_singleton _) (arcRev_nodup C _ _)
      (arcFwd_nodup C _ _) (List.nodup_singleton _) (arcRev_nodup C _ _)
      (arcFwd_in_interval C hord.2.2.1) (singleton_in_interval C)
      (arcRev_in_interval C (by rw [cycDist_self]; exact Nat.zero_le _))
      (arcFwd_in_interval C hord.2.2.2.2.1) (singleton_in_interval C)
      (arcRev_in_interval C hord.2.2.2.2.2.2.2)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hc1 : ([v] ++ q1).IsChain H.Adj :=
    isChain_append_of_adj (List.isChain_singleton v) (arcFwd_isChain C _ _)
      (List.cons_ne_nil _ _) hnq1 (by simp [q1, arcFwd_head]; exact hv_nj)
  have hc2 : ([v] ++ q1 ++ [C.f j]).IsChain H.Adj :=
    isChain_append_of_adj hc1 (List.isChain_singleton _)
      (by simp) (List.cons_ne_nil _ _) (by rw [List.getLast_append_of_ne_nil _ hnq1]; simp [q1, arcFwd_getLast]; exact hc.symm)
  have hc3 : ([v] ++ q1 ++ [C.f j] ++ q2).IsChain H.Adj :=
    isChain_append_of_adj hc2 (arcRev_isChain C _ _)
      (by simp) hnq2 (by rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; simp [q2, arcRev_head]; exact (C.adj_prev j).symm)
  have hc4 : ([v] ++ q1 ++ [C.f j] ++ q2 ++ q3).IsChain H.Adj :=
    isChain_append_of_adj hc3 (arcFwd_isChain C _ _)
      (by simp) hnq3 (by rw [List.getLast_append_of_ne_nil _ hnq2]; simp [q2, q3, arcRev_getLast, arcFwd_head]; exact hnb_nc)
  have hc5 : ([v] ++ q1 ++ [C.f j] ++ q2 ++ q3 ++ [C.f i]).IsChain H.Adj :=
    isChain_append_of_adj hc4 (List.isChain_singleton _)
      (by simp) (List.cons_ne_nil _ _) (by rw [List.getLast_append_of_ne_nil _ hnq3]; simp [q3, arcFwd_getLast]; exact C.adj_prev i)
  have hcL : L.IsChain H.Adj :=
    isChain_append_of_adj hc5 (arcRev_isChain C _ _)
      (by simp) hnq4 (by rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; simp [q4, arcRev_head]; exact hb)
  have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
    have hlast : L.getLast hneL = C.f (nextIdx i) := by
      dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hnq4]; exact arcRev_getLast C _ _
    have hhead : L.head hneL = v := by dsimp only [L]; simp
    rw [hlast, hhead]; exact hv_ni.symm
  have hC' := CycleVec.ofList L (by omega) hnodupL hcL hwrapL
  rw [hlenL] at hC'
  exact (hmax (ℓ + 1) (by omega)).false hC'

omit [Fintype W] in
/-- **Hoa4 Splice (4b) Case B**: Both `i, j ∈ (b⁺ → c)`, `i` before `j`. -/
lemma hoa4_splice_4b_caseB {H : SimpleGraph W} {ℓ : ℕ}
    (C : CycleVec H ℓ) (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    {v : W} (hv : v ∉ C.verts) {i j b c : Fin ℓ}
    (hv_pi : H.Adj v (C.f (prevIdx i)))
    (hv_nj : H.Adj v (C.f (nextIdx j)))
    (hb : H.Adj (C.f i) (C.f b)) (hc : H.Adj (C.f j) (C.f c))
    (hnb_nc : H.Adj (C.f (nextIdx b)) (C.f (nextIdx c)))
    (hord : cycDist (nextIdx b) (prevIdx i) < cycDist (nextIdx b) i ∧
            cycDist (nextIdx b) i < cycDist (nextIdx b) (nextIdx i) ∧
            cycDist (nextIdx b) (nextIdx i) ≤ cycDist (nextIdx b) (prevIdx j) ∧
            cycDist (nextIdx b) (prevIdx j) < cycDist (nextIdx b) j ∧
            cycDist (nextIdx b) j < cycDist (nextIdx b) (nextIdx j) ∧
            cycDist (nextIdx b) (nextIdx j) ≤ cycDist (nextIdx b) c ∧
            cycDist (nextIdx b) c < cycDist (nextIdx b) (nextIdx c) ∧
            cycDist (nextIdx b) (nextIdx c) ≤ cycDist (nextIdx b) b) : False := by
  have hℓ := C.hm
  have hd_nb_b : cycDist (nextIdx b) b = ℓ - 1 := by
    have h1 : cycDist b (nextIdx b) = 1 := by
      have := cycDist_nextIdx_right hℓ b b (nextIdx_ne_self hℓ b); rw [cycDist_self] at this; exact this
    have := cycDist_add_symm b (nextIdx b) (nextIdx_ne_self hℓ b).symm; omega
  have hs_i1 : cycDist (nextIdx b) i = cycDist (nextIdx b) (prevIdx i) + 1 := by
    have := cycDist_nextIdx_right hℓ (nextIdx b) (prevIdx i) (fun h => by rw [nextIdx_prevIdx hℓ] at h; rw [h, cycDist_self] at hord; omega)
    rw [nextIdx_prevIdx hℓ] at this; exact this
  have hs_i2 : cycDist (nextIdx b) (nextIdx i) = cycDist (nextIdx b) i + 1 :=
    cycDist_nextIdx_right hℓ (nextIdx b) i (fun h => by rw [h, cycDist_self] at hord; omega)
  have hs_j1 : cycDist (nextIdx b) j = cycDist (nextIdx b) (prevIdx j) + 1 := by
    have := cycDist_nextIdx_right hℓ (nextIdx b) (prevIdx j) (fun h => by rw [nextIdx_prevIdx hℓ] at h; rw [h, cycDist_self] at hord; omega)
    rw [nextIdx_prevIdx hℓ] at this; exact this
  have hs_j2 : cycDist (nextIdx b) (nextIdx j) = cycDist (nextIdx b) j + 1 :=
    cycDist_nextIdx_right hℓ (nextIdx b) j (fun h => by rw [h, cycDist_self] at hord; omega)
  have hs_c : cycDist (nextIdx b) (nextIdx c) = cycDist (nextIdx b) c + 1 :=
    cycDist_nextIdx_right hℓ (nextIdx b) c (fun h => by rw [h, cycDist_self] at hord; omega)
  let p1 := arcFwd C (nextIdx j) c
  let p2 := arcRev C (prevIdx j) (nextIdx i)
  let p3 := arcRev C b (nextIdx c)
  let p4 := arcFwd C (nextIdx b) (prevIdx i)
  let L : List W := [v] ++ p1 ++ [C.f j] ++ p2 ++ [C.f i] ++ p3 ++ p4
  have hne1 : p1 ≠ [] := by intro h; have := congrArg List.length h; simp [p1, arcFwd_length] at this
  have hne2 : p2 ≠ [] := by intro h; have := congrArg List.length h; simp [p2, arcRev_length] at this
  have hne3 : p3 ≠ [] := by intro h; have := congrArg List.length h; simp [p3, arcRev_length] at this
  have hne4 : p4 ≠ [] := by intro h; have := congrArg List.length h; simp [p4, arcFwd_length] at this
  have ht1 := cycDist_add_of_le (nextIdx b) (nextIdx j) c hord.2.2.2.2.2.1
  have ht2 := cycDist_add_of_le (nextIdx b) (nextIdx i) (prevIdx j) hord.2.2.1
  have ht3 := cycDist_add_of_le (nextIdx b) (nextIdx c) b hord.2.2.2.2.2.2.2
  have hlenL : L.length = ℓ + 1 := by
    simp only [L, p1, p2, p3, p4, List.length_append, List.length_singleton, arcFwd_length, arcRev_length]; omega
  have hneL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL
  have hnodupL : L.Nodup :=
    nodup_7blocks C hv (base := nextIdx b)
      (arcFwd_nodup C _ _) (List.nodup_singleton _) (arcRev_nodup C _ _)
      (List.nodup_singleton _) (arcRev_nodup C _ _) (arcFwd_nodup C _ _)
      (arcFwd_in_interval C hord.2.2.2.2.2.1) (singleton_in_interval C)
      (arcRev_in_interval C hord.2.2.1) (singleton_in_interval C)
      (arcRev_in_interval C hord.2.2.2.2.2.2.2)
      (arcFwd_in_interval C (by rw [cycDist_self]; exact Nat.zero_le _))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hc1 : ([v] ++ p1).IsChain H.Adj :=
    isChain_append_of_adj (List.isChain_singleton v) (arcFwd_isChain C _ _)
      (List.cons_ne_nil _ _) hne1 (by simp [p1, arcFwd_head]; exact hv_nj)
  have hc2 : ([v] ++ p1 ++ [C.f j]).IsChain H.Adj :=
    isChain_append_of_adj hc1 (List.isChain_singleton _)
      (by simp) (List.cons_ne_nil _ _) (by rw [List.getLast_append_of_ne_nil _ hne1]; simp [p1, arcFwd_getLast]; exact hc.symm)
  have hc3 : ([v] ++ p1 ++ [C.f j] ++ p2).IsChain H.Adj :=
    isChain_append_of_adj hc2 (arcRev_isChain C _ _)
      (by simp) hne2 (by rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; simp [p2, arcRev_head]; exact (C.adj_prev j).symm)
  have hc4 : ([v] ++ p1 ++ [C.f j] ++ p2 ++ [C.f i]).IsChain H.Adj :=
    isChain_append_of_adj hc3 (List.isChain_singleton _)
      (by simp) (List.cons_ne_nil _ _) (by rw [List.getLast_append_of_ne_nil _ hne2]; simp [p2, arcRev_getLast]; exact (C.adj i).symm)
  have hc5 : ([v] ++ p1 ++ [C.f j] ++ p2 ++ [C.f i] ++ p3).IsChain H.Adj :=
    isChain_append_of_adj hc4 (arcRev_isChain C _ _)
      (by simp) hne3 (by rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; simp [p3, arcRev_head]; exact hb)
  have hcL : L.IsChain H.Adj :=
    isChain_append_of_adj hc5 (arcFwd_isChain C _ _)
      (by simp) hne4 (by rw [List.getLast_append_of_ne_nil _ hne3]; simp [p3, p4, arcRev_getLast, arcFwd_head]; exact hnb_nc.symm)
  have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
    have hlast : L.getLast hneL = C.f (prevIdx i) := by
      dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hne4]; exact arcFwd_getLast C _ _
    have hhead : L.head hneL = v := by dsimp only [L]; simp
    rw [hlast, hhead]; exact hv_pi.symm
  have hC' := CycleVec.ofList L (by omega) hnodupL hcL hwrapL
  rw [hlenL] at hC'
  exact (hmax (ℓ + 1) (by omega)).false hC'

omit [Fintype W] in
/-- **Hoa4 Splice (4b) Case B-rev**: Both `i, j ∈ (b⁺ → c)`, `j` before `i`. -/
lemma hoa4_splice_4b_caseB_rev {H : SimpleGraph W} {ℓ : ℕ}
    (C : CycleVec H ℓ) (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    {v : W} (hv : v ∉ C.verts) {i j b c : Fin ℓ}
    (hv_pi : H.Adj v (C.f (prevIdx i)))
    (hv_pj : H.Adj v (C.f (prevIdx j)))
    (hb : H.Adj (C.f i) (C.f b)) (hc : H.Adj (C.f j) (C.f c))
    (hnb_nc : H.Adj (C.f (nextIdx b)) (C.f (nextIdx c)))
    (hord : cycDist (nextIdx b) (prevIdx j) < cycDist (nextIdx b) j ∧
            cycDist (nextIdx b) j < cycDist (nextIdx b) (nextIdx j) ∧
            cycDist (nextIdx b) (nextIdx j) ≤ cycDist (nextIdx b) (prevIdx i) ∧
            cycDist (nextIdx b) (prevIdx i) < cycDist (nextIdx b) i ∧
            cycDist (nextIdx b) i < cycDist (nextIdx b) (nextIdx i) ∧
            cycDist (nextIdx b) (nextIdx i) ≤ cycDist (nextIdx b) c ∧
            cycDist (nextIdx b) c < cycDist (nextIdx b) (nextIdx c) ∧
            cycDist (nextIdx b) (nextIdx c) ≤ cycDist (nextIdx b) b) : False := by
  have hℓ := C.hm
  have hd_nb_b : cycDist (nextIdx b) b = ℓ - 1 := by
    have h1 : cycDist b (nextIdx b) = 1 := by
      have := cycDist_nextIdx_right hℓ b b (nextIdx_ne_self hℓ b); rw [cycDist_self] at this; exact this
    have := cycDist_add_symm b (nextIdx b) (nextIdx_ne_self hℓ b).symm; omega
  have hs_j1 : cycDist (nextIdx b) j = cycDist (nextIdx b) (prevIdx j) + 1 := by
    have := cycDist_nextIdx_right hℓ (nextIdx b) (prevIdx j) (fun h => by rw [nextIdx_prevIdx hℓ] at h; rw [h, cycDist_self] at hord; omega)
    rw [nextIdx_prevIdx hℓ] at this; exact this
  have hs_j2 : cycDist (nextIdx b) (nextIdx j) = cycDist (nextIdx b) j + 1 :=
    cycDist_nextIdx_right hℓ (nextIdx b) j (fun h => by rw [h, cycDist_self] at hord; omega)
  have hs_i1 : cycDist (nextIdx b) i = cycDist (nextIdx b) (prevIdx i) + 1 := by
    have := cycDist_nextIdx_right hℓ (nextIdx b) (prevIdx i) (fun h => by rw [nextIdx_prevIdx hℓ] at h; rw [h, cycDist_self] at hord; omega)
    rw [nextIdx_prevIdx hℓ] at this; exact this
  have hs_i2 : cycDist (nextIdx b) (nextIdx i) = cycDist (nextIdx b) i + 1 :=
    cycDist_nextIdx_right hℓ (nextIdx b) i (fun h => by rw [h, cycDist_self] at hord; omega)
  have hs_c : cycDist (nextIdx b) (nextIdx c) = cycDist (nextIdx b) c + 1 :=
    cycDist_nextIdx_right hℓ (nextIdx b) c (fun h => by rw [h, cycDist_self] at hord; omega)
  let q1 := arcRev C (prevIdx j) (nextIdx b)
  let q2 := arcFwd C (nextIdx c) b
  let q3 := arcFwd C (nextIdx i) c
  let q4 := arcFwd C (nextIdx j) (prevIdx i)
  let L : List W := [v] ++ q1 ++ q2 ++ [C.f i] ++ q3 ++ [C.f j] ++ q4
  have hnq1 : q1 ≠ [] := by intro h; have := congrArg List.length h; simp [q1, arcRev_length] at this
  have hnq2 : q2 ≠ [] := by intro h; have := congrArg List.length h; simp [q2, arcFwd_length] at this
  have hnq3 : q3 ≠ [] := by intro h; have := congrArg List.length h; simp [q3, arcFwd_length] at this
  have hnq4 : q4 ≠ [] := by intro h; have := congrArg List.length h; simp [q4, arcFwd_length] at this
  have ht2 := cycDist_add_of_le (nextIdx b) (nextIdx c) b hord.2.2.2.2.2.2.2
  have ht3 := cycDist_add_of_le (nextIdx b) (nextIdx i) c hord.2.2.2.2.2.1
  have ht4 := cycDist_add_of_le (nextIdx b) (nextIdx j) (prevIdx i) hord.2.2.1
  have hlenL : L.length = ℓ + 1 := by
    simp only [L, q1, q2, q3, q4, List.length_append, List.length_singleton, arcFwd_length, arcRev_length]; omega
  have hneL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL
  have hnodupL : L.Nodup :=
    nodup_7blocks C hv (base := nextIdx b)
      (arcRev_nodup C _ _) (arcFwd_nodup C _ _) (List.nodup_singleton _)
      (arcFwd_nodup C _ _) (List.nodup_singleton _) (arcFwd_nodup C _ _)
      (arcRev_in_interval C (by rw [cycDist_self]; exact Nat.zero_le _))
      (arcFwd_in_interval C hord.2.2.2.2.2.2.2) (singleton_in_interval C)
      (arcFwd_in_interval C hord.2.2.2.2.2.1) (singleton_in_interval C)
      (arcFwd_in_interval C hord.2.2.1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hc1 : ([v] ++ q1).IsChain H.Adj :=
    isChain_append_of_adj (List.isChain_singleton v) (arcRev_isChain C _ _)
      (List.cons_ne_nil _ _) hnq1 (by simp [q1, arcRev_head]; exact hv_pj)
  have hc2 : ([v] ++ q1 ++ q2).IsChain H.Adj :=
    isChain_append_of_adj hc1 (arcFwd_isChain C _ _)
      (by simp) hnq2 (by rw [List.getLast_append_of_ne_nil _ hnq1]; simp [q1, q2, arcRev_getLast, arcFwd_head]; exact hnb_nc)
  have hc3 : ([v] ++ q1 ++ q2 ++ [C.f i]).IsChain H.Adj :=
    isChain_append_of_adj hc2 (List.isChain_singleton _)
      (by simp) (List.cons_ne_nil _ _) (by rw [List.getLast_append_of_ne_nil _ hnq2]; simp [q2, arcFwd_getLast]; exact hb.symm)
  have hc4 : ([v] ++ q1 ++ q2 ++ [C.f i] ++ q3).IsChain H.Adj :=
    isChain_append_of_adj hc3 (arcFwd_isChain C _ _)
      (by simp) hnq3 (by rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; simp [q3, arcFwd_head]; exact C.adj i)
  have hc5 : ([v] ++ q1 ++ q2 ++ [C.f i] ++ q3 ++ [C.f j]).IsChain H.Adj :=
    isChain_append_of_adj hc4 (List.isChain_singleton _)
      (by simp) (List.cons_ne_nil _ _) (by rw [List.getLast_append_of_ne_nil _ hnq3]; simp [q3, arcFwd_getLast]; exact hc.symm)
  have hcL : L.IsChain H.Adj :=
    isChain_append_of_adj hc5 (arcFwd_isChain C _ _)
      (by simp) hnq4 (by rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; simp [q4, arcFwd_head]; exact C.adj j)
  have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
    have hlast : L.getLast hneL = C.f (prevIdx i) := by
      dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hnq4]; exact arcFwd_getLast C _ _
    have hhead : L.head hneL = v := by dsimp only [L]; simp
    rw [hlast, hhead]; exact hv_pi.symm
  have hC' := CycleVec.ofList L (by omega) hnodupL hcL hwrapL
  rw [hlenL] at hC'
  exact (hmax (ℓ + 1) (by omega)).false hC'

omit [Fintype W] in
/-- **Hoa4 Splice (4b) Full**: For ANY `i ≠ j ∈ S_idx`, `C.f i ~ C.f b` (`b ≠ prevIdx i`),
`C.f j ~ C.f c` (`c ≠ prevIdx j`), `b ≠ c`: `¬ H.Adj (C.f (nextIdx b)) (C.f (nextIdx c))`. -/
lemma hoa4_splice_4b {H : SimpleGraph W} {ℓ : ℕ}
    (C : CycleVec H ℓ) (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    {v : W} (hv : v ∉ C.verts) {i j b c : Fin ℓ} (hij : i ≠ j)
    (hv_pi : H.Adj v (C.f (prevIdx i))) (hv_ni : H.Adj v (C.f (nextIdx i)))
    (hv_pj : H.Adj v (C.f (prevIdx j))) (hv_nj : H.Adj v (C.f (nextIdx j)))
    (hb : H.Adj (C.f i) (C.f b)) (hc : H.Adj (C.f j) (C.f c))
    (hb_ne_pi : b ≠ prevIdx i) (hc_ne_pj : c ≠ prevIdx j) (hbc : b ≠ c) :
    ¬ H.Adj (C.f (nextIdx b)) (C.f (nextIdx c)) := by
  intro hnb_nc
  have hℓ := C.hm
  by_cases hvb : H.Adj v (C.f b)
  · exact hoa4_splice_4a C hmax hv hv_pj hv_nj hvb hc (fun h => by
      let Cj := C.swapAt v hv j hv_pj.symm hv_nj
      have huj_not : C.f j ∉ Cj.verts := C.not_mem_swapAt_verts v hv j hv_pj.symm hv_nj
      have hc_ne_j : c ≠ j := fun h' => H.loopless.irrefl (C.f j) (h' ▸ hc)
      have hCj_c : Cj.f c = C.f c := if_neg hc_ne_j
      have hCj_nc : Cj.f (nextIdx c) = C.f (nextIdx c) :=
        if_neg (fun heq => hc_ne_pj (by rw [← heq, prevIdx_nextIdx hℓ]))
      have hj_nc : H.Adj (C.f j) (Cj.f (nextIdx c)) := by
        rw [hCj_nc, ← nextIdx_prevIdx hℓ j, ← h]; exact hnb_nc
      exact max_cycle_no_consec_nbr Cj hmax huj_not c (by rw [hCj_c]; exact hc) hj_nc)
      hc_ne_pj hbc hnb_nc
  by_cases hvc : H.Adj v (C.f c)
  · exact hoa4_splice_4a C hmax hv hv_pi hv_ni hvc hb (fun h => by
      let Ci := C.swapAt v hv i hv_pi.symm hv_ni
      have hui_not : C.f i ∉ Ci.verts := C.not_mem_swapAt_verts v hv i hv_pi.symm hv_ni
      have hb_ne_i : b ≠ i := fun h' => H.loopless.irrefl (C.f i) (h' ▸ hb)
      have hCi_b : Ci.f b = C.f b := if_neg hb_ne_i
      have hCi_nb : Ci.f (nextIdx b) = C.f (nextIdx b) :=
        if_neg (fun heq => hb_ne_pi (by rw [← heq, prevIdx_nextIdx hℓ]))
      have hi_nb : H.Adj (C.f i) (Ci.f (nextIdx b)) := by
        rw [hCi_nb, ← nextIdx_prevIdx hℓ i, ← h]; exact hnb_nc.symm
      exact max_cycle_no_consec_nbr Ci hmax hui_not b (by rw [hCi_b]; exact hb) hi_nb)
      hb_ne_pi hbc.symm hnb_nc.symm
  have hb_ne_i : b ≠ i := fun h => H.loopless.irrefl (C.f i) (h ▸ hb)
  have hc_ne_j : c ≠ j := fun h => H.loopless.irrefl (C.f j) (h ▸ hc)
  have hi_not_adj_j : ¬ H.Adj (C.f i) (C.f j) := by
    have hne_p : prevIdx i ≠ prevIdx j := fun h => hij (prevIdx_injective hℓ h)
    have hstep := max_cycle_succ_not_adj C hmax hv hne_p hv_pi hv_pj
    rwa [nextIdx_prevIdx hℓ, nextIdx_prevIdx hℓ] at hstep
  have hb_ne_j : b ≠ j := fun h => hi_not_adj_j (h ▸ hb)
  have hc_ne_i : c ≠ i := fun h => hi_not_adj_j (h ▸ hc).symm
  have hb_ne_pj : b ≠ prevIdx j := fun h => hvb (h ▸ hv_pj)
  have hb_ne_ni : b ≠ nextIdx i := fun h => hvb (h ▸ hv_ni)
  have hb_ne_nj : b ≠ nextIdx j := fun h => hvb (h ▸ hv_nj)
  have hc_ne_pi : c ≠ prevIdx i := fun h => hvc (h ▸ hv_pi)
  have hc_ne_ni : c ≠ nextIdx i := fun h => hvc (h ▸ hv_ni)
  have hc_ne_nj : c ≠ nextIdx j := fun h => hvc (h ▸ hv_nj)
  have hc_ne_nb : c ≠ nextIdx b := fun h => by
    have hj_nb : H.Adj (C.f (nextIdx (prevIdx j))) (C.f (nextIdx b)) := by
      rw [nextIdx_prevIdx hℓ, ← h]; exact hc
    exact hoa4_splice_4a C hmax hv hv_pi hv_ni hv_pj hb (fun heq => hij (prevIdx_injective hℓ heq).symm) hb_ne_pi hb_ne_pj.symm hj_nb
  have hb_ne_nc : b ≠ nextIdx c := fun h => by
    have hi_nc : H.Adj (C.f (nextIdx (prevIdx i))) (C.f (nextIdx c)) := by
      rw [nextIdx_prevIdx hℓ, ← h]; exact hb
    exact hoa4_splice_4a C hmax hv hv_pj hv_nj hv_pi hc (fun heq => hij (prevIdx_injective hℓ heq)) hc_ne_pj hc_ne_pi.symm hi_nc
  have hd_nb_b : cycDist (nextIdx b) b = ℓ - 1 := by
    have h1 : cycDist b (nextIdx b) = 1 := by
      have := cycDist_nextIdx_right hℓ b b (nextIdx_ne_self hℓ b); rw [cycDist_self] at this; exact this
    have := cycDist_add_symm b (nextIdx b) (nextIdx_ne_self hℓ b).symm; omega
  have hd_nb_c_pos : 1 ≤ cycDist (nextIdx b) c := by
    by_contra h0; exact hc_ne_nb ((cycDist_eq_zero_iff (nextIdx b) c).mp (by omega)).symm
  have hd_nb_c_lt : cycDist (nextIdx b) c < ℓ - 2 := by
    have hlt := cycDist_lt (by omega : 0 < ℓ) (nextIdx b) c
    have h1 : cycDist (nextIdx b) c ≠ ℓ - 1 := fun h => hbc (cycDist_eq_of_eq_mod (h.trans hd_nb_b.symm)).symm
    have h2 : cycDist (nextIdx b) c ≠ ℓ - 2 := fun h => by
      have hne_nc : nextIdx c ≠ nextIdx b := fun h' => hbc (nextIdx_injective hℓ h').symm
      have hstep := cycDist_nextIdx_right hℓ (nextIdx b) c hne_nc
      have : cycDist (nextIdx b) (nextIdx c) = ℓ - 1 := by omega
      exact hb_ne_nc (cycDist_eq_of_eq_mod (hd_nb_b.trans this.symm))
    omega
  have hnc_ne_nb : nextIdx c ≠ nextIdx b := fun h => hbc (nextIdx_injective hℓ h).symm
  have hd_nb_nc : cycDist (nextIdx b) (nextIdx c) = cycDist (nextIdx b) c + 1 := cycDist_nextIdx_right hℓ (nextIdx b) c hnc_ne_nb
  have hblock : ∀ k : Fin ℓ, k ≠ b → prevIdx k ≠ b → nextIdx k ≠ b → k ≠ nextIdx b →
      cycDist (nextIdx b) (prevIdx k) < cycDist (nextIdx b) k ∧
      cycDist (nextIdx b) k < cycDist (nextIdx b) (nextIdx k) ∧
      cycDist (nextIdx b) (nextIdx k) ≤ ℓ - 1 := by
    intro k hkb hpkb hnkb hknb
    have hp := cycDist_prevIdx_right hℓ (nextIdx b) k (Ne.symm hknb)
    have hn := cycDist_nextIdx_right hℓ (nextIdx b) k (fun h => hkb (nextIdx_injective hℓ h))
    have hlt1 := cycDist_lt (by omega : 0 < ℓ) (nextIdx b) (nextIdx k)
    have hpos : 1 ≤ cycDist (nextIdx b) k := by by_contra h0; exact hknb ((cycDist_eq_zero_iff (nextIdx b) k).mp (by omega)).symm
    omega
  have hi_ne_nb : i ≠ nextIdx b := fun h => hb_ne_pi (by rw [← prevIdx_nextIdx hℓ b, ← h])
  have hj_ne_nb : j ≠ nextIdx b := fun h => hb_ne_pj (by rw [← prevIdx_nextIdx hℓ b, ← h])
  have hbi := hblock i hb_ne_i.symm hb_ne_pi.symm hb_ne_ni.symm hi_ne_nb
  have hbj := hblock j hb_ne_j.symm hb_ne_pj.symm hb_ne_nj.symm hj_ne_nb
  have hno_straddle : ∀ k : Fin ℓ, k ≠ c → prevIdx k ≠ c → nextIdx k ≠ c → k ≠ nextIdx c →
      cycDist (nextIdx b) (prevIdx k) < cycDist (nextIdx b) k →
      cycDist (nextIdx b) k < cycDist (nextIdx b) (nextIdx k) →
      (cycDist (nextIdx b) (nextIdx k) ≤ cycDist (nextIdx b) c) ∨
      (cycDist (nextIdx b) (nextIdx c) ≤ cycDist (nextIdx b) (prevIdx k)) := by
    intro k hkc hpkc hnkc hknc h1 h2
    have hne_pk : cycDist (nextIdx b) (prevIdx k) ≠ cycDist (nextIdx b) c := fun h => hpkc (cycDist_eq_of_eq_mod h)
    have hne_k : cycDist (nextIdx b) k ≠ cycDist (nextIdx b) c := fun h => hkc (cycDist_eq_of_eq_mod h)
    have hne_k2 : cycDist (nextIdx b) k ≠ cycDist (nextIdx b) (nextIdx c) := fun h => hknc (cycDist_eq_of_eq_mod h)
    have hstep1 : cycDist (nextIdx b) k = cycDist (nextIdx b) (prevIdx k) + 1 := by
      have hne : nextIdx (prevIdx k) ≠ nextIdx b := fun h' => by rw [nextIdx_prevIdx hℓ] at h'; rw [h', cycDist_self] at h1; omega
      have := cycDist_nextIdx_right hℓ (nextIdx b) (prevIdx k) hne; rw [nextIdx_prevIdx hℓ] at this; exact this
    have hstep2 : cycDist (nextIdx b) (nextIdx k) = cycDist (nextIdx b) k + 1 :=
      cycDist_nextIdx_right hℓ (nextIdx b) k (fun h' => by rw [h', cycDist_self] at h2; omega)
    omega
  have hi_ne_nc : i ≠ nextIdx c := fun h => hc_ne_pi (by rw [← prevIdx_nextIdx hℓ c, ← h])
  have hj_ne_nc : j ≠ nextIdx c := fun h => hc_ne_pj (by rw [← prevIdx_nextIdx hℓ c, ← h])
  have hsi := hno_straddle i hc_ne_i.symm hc_ne_pi.symm hc_ne_ni.symm hi_ne_nc hbi.1 hbi.2.1
  have hsj := hno_straddle j hc_ne_j.symm hc_ne_pj.symm hc_ne_nj.symm hj_ne_nc hbj.1 hbj.2.1
  have hi_ne_pj : i ≠ prevIdx j := fun h =>
    max_cycle_no_consec_nbr C hmax hv (prevIdx i) hv_pi (by rw [nextIdx_prevIdx hℓ, h]; exact hv_pj)
  have hj_ne_pi : j ≠ prevIdx i := fun h =>
    max_cycle_no_consec_nbr C hmax hv (prevIdx j) hv_pj (by rw [nextIdx_prevIdx hℓ, h]; exact hv_pi)
  have hstep_i1 : cycDist (nextIdx b) i = cycDist (nextIdx b) (prevIdx i) + 1 := by
    have := cycDist_prevIdx_right hℓ (nextIdx b) i (Ne.symm hi_ne_nb); omega
  have hstep_i2 : cycDist (nextIdx b) (nextIdx i) = cycDist (nextIdx b) i + 1 :=
    cycDist_nextIdx_right hℓ (nextIdx b) i (fun h => hb_ne_i (nextIdx_injective hℓ h).symm)
  have hstep_j1 : cycDist (nextIdx b) j = cycDist (nextIdx b) (prevIdx j) + 1 := by
    have := cycDist_prevIdx_right hℓ (nextIdx b) j (Ne.symm hj_ne_nb); omega
  have hstep_j2 : cycDist (nextIdx b) (nextIdx j) = cycDist (nextIdx b) j + 1 :=
    cycDist_nextIdx_right hℓ (nextIdx b) j (fun h => hb_ne_j (nextIdx_injective hℓ h).symm)
  have hne_ij : cycDist (nextIdx b) i ≠ cycDist (nextIdx b) j := fun h => hij (cycDist_eq_of_eq_mod h)
  rcases hsi with hiX | hiY <;> rcases hsj with hjX | hjY
  · rcases lt_or_gt_of_ne hne_ij with hij_lt | hji_lt
    · have hne1 : cycDist (nextIdx b) i ≠ cycDist (nextIdx b) (prevIdx j) := fun h => hi_ne_pj (cycDist_eq_of_eq_mod h)
      exact hoa4_splice_4b_caseB C hmax hv hv_pi hv_nj hb hc hnb_nc
        ⟨hbi.1, hbi.2.1, by omega, hbj.1, hbj.2.1, hjX, by omega, by omega⟩
    · have hne1 : cycDist (nextIdx b) j ≠ cycDist (nextIdx b) (prevIdx i) := fun h => hj_ne_pi (cycDist_eq_of_eq_mod h)
      exact hoa4_splice_4b_caseB_rev C hmax hv hv_pi hv_pj hb hc hnb_nc
        ⟨hbj.1, hbj.2.1, by omega, hbi.1, hbi.2.1, hiX, by omega, by omega⟩
  · exact hoa4_splice_4b_caseA C hmax hv hv_ni hv_pj hb hc hnb_nc
      ⟨hbi.1, hbi.2.1, hiX, by omega, hjY, hbj.1, hbj.2.1, by omega⟩
  · exact hoa4_splice_4b_caseA_swap C hmax hv hv_ni hv_nj hb hc hnb_nc
      ⟨hbj.1, hbj.2.1, hjX, by omega, hiY, hbi.1, hbi.2.1, by omega⟩
  · have hconv : ∀ x : Fin ℓ, cycDist (nextIdx b) (nextIdx c) ≤ cycDist (nextIdx b) x →
        cycDist (nextIdx c) x = cycDist (nextIdx b) x - cycDist (nextIdx b) (nextIdx c) := fun x hx => by
      have := cycDist_add_of_le (nextIdx b) (nextIdx c) x hx; omega
    have hnc_b : cycDist (nextIdx c) b = ℓ - 1 - cycDist (nextIdx b) (nextIdx c) := by
      have := hconv b (by omega); omega
    have hnc_nb : cycDist (nextIdx c) (nextIdx b) = cycDist (nextIdx c) b + 1 :=
      cycDist_nextIdx_right hℓ (nextIdx c) b hnc_ne_nb.symm
    have hnc_c : cycDist (nextIdx c) c = ℓ - 1 := by
      have h1 : cycDist c (nextIdx c) = 1 := by
        have := cycDist_nextIdx_right hℓ c c (nextIdx_ne_self hℓ c); rw [cycDist_self] at this; exact this
      have := cycDist_add_symm c (nextIdx c) (nextIdx_ne_self hℓ c).symm; omega
    have hpi_nc := hconv (prevIdx i) hiY
    have hi_nc := hconv i (by omega)
    have hni_nc := hconv (nextIdx i) (by omega)
    have hpj_nc := hconv (prevIdx j) hjY
    have hj_nc := hconv j (by omega)
    have hnj_nc := hconv (nextIdx j) (by omega)
    have hne1a : cycDist (nextIdx b) i ≠ cycDist (nextIdx b) (prevIdx j) := fun h => hi_ne_pj (cycDist_eq_of_eq_mod h)
    have hne1b : cycDist (nextIdx b) j ≠ cycDist (nextIdx b) (prevIdx i) := fun h => hj_ne_pi (cycDist_eq_of_eq_mod h)
    have hbi1 := hbi.1; have hbi2 := hbi.2.1; have hbi3 := hbi.2.2
    have hbj1 := hbj.1; have hbj2 := hbj.2.1; have hbj3 := hbj.2.2
    clear hconv hblock hno_straddle hvb hvc hb_ne_i hc_ne_j hi_not_adj_j hb_ne_j hc_ne_i
      hb_ne_pj hb_ne_ni hb_ne_nj hc_ne_pi hc_ne_ni hc_ne_nj hc_ne_nb hb_ne_nc
      hi_ne_nb hj_ne_nb hi_ne_nc hj_ne_nc hi_ne_pj hj_ne_pi hbi hbj
    rcases lt_or_gt_of_ne hne_ij with hij_lt | hji_lt
    · have hord_rev : cycDist (nextIdx c) (prevIdx i) < cycDist (nextIdx c) i ∧
          cycDist (nextIdx c) i < cycDist (nextIdx c) (nextIdx i) ∧
          cycDist (nextIdx c) (nextIdx i) ≤ cycDist (nextIdx c) (prevIdx j) ∧
          cycDist (nextIdx c) (prevIdx j) < cycDist (nextIdx c) j ∧
          cycDist (nextIdx c) j < cycDist (nextIdx c) (nextIdx j) ∧
          cycDist (nextIdx c) (nextIdx j) ≤ cycDist (nextIdx c) b ∧
          cycDist (nextIdx c) b < cycDist (nextIdx c) (nextIdx b) ∧
          cycDist (nextIdx c) (nextIdx b) ≤ cycDist (nextIdx c) c := by omega
      exact hoa4_splice_4b_caseB_rev C hmax hv hv_pj hv_pi hc hb hnb_nc.symm hord_rev
    · have hord_fwd : cycDist (nextIdx c) (prevIdx j) < cycDist (nextIdx c) j ∧
          cycDist (nextIdx c) j < cycDist (nextIdx c) (nextIdx j) ∧
          cycDist (nextIdx c) (nextIdx j) ≤ cycDist (nextIdx c) (prevIdx i) ∧
          cycDist (nextIdx c) (prevIdx i) < cycDist (nextIdx c) i ∧
          cycDist (nextIdx c) i < cycDist (nextIdx c) (nextIdx i) ∧
          cycDist (nextIdx c) (nextIdx i) ≤ cycDist (nextIdx c) b ∧
          cycDist (nextIdx c) b < cycDist (nextIdx c) (nextIdx b) ∧
          cycDist (nextIdx c) (nextIdx b) ≤ cycDist (nextIdx c) c := by omega
      exact hoa4_splice_4b_caseB C hmax hv hv_pj hv_ni hc hb hnb_nc.symm hord_fwd

/-- **Hoa (1998) Lemma 4 = Broersma–van den Heuvel–Veldman (1993) Obs. 1 (Full 0-Sorry Theorem)**:
Let `H` have `σ₃ ≥ n`, let `C` be a longest dominating cycle, let `v ∉ C.verts` with `2 ≤ deg(v)`,
and let `S_idx = {i : Fin ℓ | v ~ prevIdx i ∧ v ~ nextIdx i}`.
Then `(V \ C.verts) ∪ N_C(v)⁺ ∪ N_C(S)⁺` is an INDEPENDENT SET in `H`. -/
theorem hoa_lemma4_indep (H : SimpleGraph W) [DecidableRel H.Adj]
    {ℓ : ℕ} (C : CycleVec H ℓ) (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    (hdom : ∀ x ∉ C.verts, ∀ y ∉ C.verts, ¬ H.Adj x y)
    (hsigma3 : ∀ x y z : W, x ≠ y → x ≠ z → y ≠ z →
      ¬ H.Adj x y → ¬ H.Adj x z → ¬ H.Adj y z →
      Fintype.card W ≤ H.degree x + H.degree y + H.degree z)
    {v : W} (hv : v ∉ C.verts) (hdegv : 2 ≤ H.degree v) :
    let S_idx := Finset.univ.filter (fun i : Fin ℓ => H.Adj v (C.f (prevIdx i)) ∧ H.Adj v (C.f (nextIdx i)))
    let Nv_succ := (Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a))).image (fun a => C.f (nextIdx a))
    let NS_succ := (Finset.univ.filter (fun b : Fin ℓ => ∃ i ∈ S_idx, H.Adj (C.f i) (C.f b))).image (fun b => C.f (nextIdx b))
    let I := (Finset.univ \ C.verts) ∪ Nv_succ ∪ NS_succ
    ∀ x ∈ I, ∀ y ∈ I, ¬ H.Adj x y := by
  intro S_idx Nv_succ NS_succ I
  have hℓ := C.hm
  have hswap_lemma8 : ∀ i ∈ S_idx, ∀ w ∉ C.verts, w ≠ v →
      ∀ b : Fin ℓ, b ≠ prevIdx i → H.Adj (C.f i) (C.f b) → ¬ H.Adj w (C.f (nextIdx b)) := by
    intro i hi w hw hwv b hb_ne hub
    have ⟨hv_pi, hv_ni⟩ := (Finset.mem_filter.mp hi).2
    let Ci := C.swapAt v hv i hv_pi.symm hv_ni
    have hui_not : C.f i ∉ Ci.verts := C.not_mem_swapAt_verts v hv i hv_pi.symm hv_ni
    have hCi_dom : ∀ x ∉ Ci.verts, ∀ y ∉ Ci.verts, ¬ H.Adj x y := by
      intro x hx y hy
      rw [C.swapAt_verts] at hx hy
      simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and_or, not_not] at hx hy
      have hx_cases : x = C.f i ∨ x ∉ C.verts := hx.2
      have hy_cases : y = C.f i ∨ y ∉ C.verts := hy.2
      rcases hx_cases with rfl | hxout <;> rcases hy_cases with rfl | hyout
      · exact H.loopless.irrefl _
      · have := bmsv_lemma8_no_out_to_succ H C hmax hdom hsigma3 hv hdegv hyout hv_pi
        rw [nextIdx_prevIdx hℓ] at this; exact fun h => this h.symm
      · have := bmsv_lemma8_no_out_to_succ H C hmax hdom hsigma3 hv hdegv hxout hv_pi
        rw [nextIdx_prevIdx hℓ] at this; exact this
      · exact hdom x hxout y hyout
    have hdeg_ui : 2 ≤ H.degree (C.f i) := by
      rw [← H.card_neighborFinset_eq_degree]
      have hpair : ({C.f (prevIdx i), C.f (nextIdx i)} : Finset W) ⊆ H.neighborFinset (C.f i) := by
        intro z hz; simp at hz; rcases hz with rfl | rfl
        · exact (H.mem_neighborFinset _ _).mpr (C.adj_prev i).symm
        · exact (H.mem_neighborFinset _ _).mpr (C.adj i)
      have hne : C.f (prevIdx i) ≠ C.f (nextIdx i) := fun h => prevIdx_ne_nextIdx hℓ i (C.inj h)
      calc 2 = ({C.f (prevIdx i), C.f (nextIdx i)} : Finset W).card := (Finset.card_pair hne).symm
        _ ≤ (H.neighborFinset (C.f i)).card := Finset.card_le_card hpair
    have hw_not_Ci : w ∉ Ci.verts := by
      rw [C.swapAt_verts]; simp only [Finset.mem_insert, Finset.mem_erase, not_or]
      exact ⟨hwv, fun h => hw h.2⟩
    have hb_ne_i : b ≠ i := fun h => H.loopless.irrefl (C.f i) (h ▸ hub)
    have hCi_b : Ci.f b = C.f b := if_neg hb_ne_i
    have hCi_nb : Ci.f (nextIdx b) = C.f (nextIdx b) :=
      if_neg (fun heq => hb_ne (by rw [← heq, prevIdx_nextIdx hℓ]))
    have hres := bmsv_lemma8_no_out_to_succ H Ci hmax hCi_dom hsigma3 hui_not hdeg_ui hw_not_Ci (by rw [hCi_b]; exact hub)
    rwa [hCi_nb] at hres
  have hmem_Nv_of_prev : ∀ i ∈ S_idx, C.f (nextIdx (prevIdx i)) ∈ Nv_succ := fun i hi =>
    Finset.mem_image.mpr ⟨prevIdx i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩, rfl⟩
  have hBase := bmsv_lemma8_indep H C hmax hdom hsigma3 hv hdegv
  have hOut_NS : ∀ w ∈ (Finset.univ \ C.verts), ∀ y ∈ NS_succ, ¬ H.Adj w y := by
    intro w hw y hy
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨i, hiS, hub⟩ := (Finset.mem_filter.mp hb).2
    by_cases hbp : b = prevIdx i
    · rw [hbp]
      exact hBase w (Finset.mem_union_left _ hw) _ (Finset.mem_union_right _ (hmem_Nv_of_prev i hiS))
    · by_cases hwv : w = v
      · subst hwv
        exact hoa4_splice_v_not_adj_succ C hmax hv (Finset.mem_filter.mp hiS).2.1 (Finset.mem_filter.mp hiS).2.2 hbp hub
      · exact hswap_lemma8 i hiS w (Finset.mem_sdiff.mp hw).2 hwv b hbp hub
  have hNv_NS : ∀ x ∈ Nv_succ, ∀ y ∈ NS_succ, ¬ H.Adj x y := by
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    have hva : H.Adj v (C.f a) := (Finset.mem_filter.mp ha).2
    obtain ⟨i, hiS, hub⟩ := (Finset.mem_filter.mp hb).2
    have ⟨hv_pi, hv_ni⟩ := (Finset.mem_filter.mp hiS).2
    by_cases hbp : b = prevIdx i
    · rw [hbp]
      exact hBase _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)) _
        (Finset.mem_union_right _ (hmem_Nv_of_prev i hiS))
    · by_cases hap : a = prevIdx i
      · rw [hap, nextIdx_prevIdx hℓ]
        let Ci := C.swapAt v hv i hv_pi.symm hv_ni
        have hui_not : C.f i ∉ Ci.verts := C.not_mem_swapAt_verts v hv i hv_pi.symm hv_ni
        have hb_ne_i : b ≠ i := fun h => H.loopless.irrefl (C.f i) (h ▸ hub)
        have hCi_b : Ci.f b = C.f b := if_neg hb_ne_i
        have hCi_nb : Ci.f (nextIdx b) = C.f (nextIdx b) :=
          if_neg (fun heq => hbp (by rw [← heq, prevIdx_nextIdx hℓ]))
        have hstep := max_cycle_no_consec_nbr Ci hmax hui_not b (by rw [hCi_b]; exact hub)
        rwa [hCi_nb] at hstep
      · by_cases hab : a = b
        · rw [hab]; exact H.loopless.irrefl _
        · exact hoa4_splice_4a C hmax hv hv_pi hv_ni hva hub hap hbp hab
  have hNS_NS : ∀ x ∈ NS_succ, ∀ y ∈ NS_succ, ¬ H.Adj x y := by
    intro x hx y hy
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨i, hiS, hub⟩ := (Finset.mem_filter.mp hb).2
    obtain ⟨j, hjS, huc⟩ := (Finset.mem_filter.mp hc).2
    have ⟨hv_pi, hv_ni⟩ := (Finset.mem_filter.mp hiS).2
    have ⟨hv_pj, hv_nj⟩ := (Finset.mem_filter.mp hjS).2
    by_cases hbp : b = prevIdx i
    · rw [hbp]; exact hNv_NS _ (hmem_Nv_of_prev i hiS) _ (Finset.mem_image.mpr ⟨c, hc, rfl⟩)
    · by_cases hcp : c = prevIdx j
      · rw [hcp]; exact fun h => hNv_NS _ (hmem_Nv_of_prev j hjS) _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩) h.symm
      · by_cases hbc : b = c
        · rw [hbc]; exact H.loopless.irrefl _
        · by_cases hij : i = j
          · subst hij
            let Ci := C.swapAt v hv i hv_pi.symm hv_ni
            have hui_not : C.f i ∉ Ci.verts := C.not_mem_swapAt_verts v hv i hv_pi.symm hv_ni
            have hb_ne_i : b ≠ i := fun h => H.loopless.irrefl (C.f i) (h ▸ hub)
            have hc_ne_i : c ≠ i := fun h => H.loopless.irrefl (C.f i) (h ▸ huc)
            have hCi_b : Ci.f b = C.f b := if_neg hb_ne_i
            have hCi_c : Ci.f c = C.f c := if_neg hc_ne_i
            have hCi_nb : Ci.f (nextIdx b) = C.f (nextIdx b) :=
              if_neg (fun heq => hbp (by rw [← heq, prevIdx_nextIdx hℓ]))
            have hCi_nc : Ci.f (nextIdx c) = C.f (nextIdx c) :=
              if_neg (fun heq => hcp (by rw [← heq, prevIdx_nextIdx hℓ]))
            have hstep := max_cycle_succ_not_adj Ci hmax hui_not hbc (by rw [hCi_b]; exact hub) (by rw [hCi_c]; exact huc)
            rwa [hCi_nb, hCi_nc] at hstep
          · exact hoa4_splice_4b C hmax hv hij hv_pi hv_ni hv_pj hv_nj hub huc hbp hcp hbc
  intro x hx y hy
  rcases Finset.mem_union.mp hx with hxB | hxS <;> rcases Finset.mem_union.mp hy with hyB | hyS
  · exact hBase x hxB y hyB
  · rcases Finset.mem_union.mp hxB with hxO | hxN
    · exact hOut_NS x hxO y hyS
    · exact hNv_NS x hxN y hyS
  · rcases Finset.mem_union.mp hyB with hyO | hyN
    · exact fun h => hOut_NS y hyO x hxS h.symm
    · exact fun h => hNv_NS y hyN x hxS h.symm
  · exact hNS_NS x hxS y hyS

end WOWII190
