import WOWII190.HoaLemma6

namespace WOWII190

open SimpleGraph Finset Classical

variable {W : Type*} [Fintype W] [DecidableEq W]

/-! ## Hoa (1998) Lemma 7 (`HoaLemma7.lean`, 0 sorry)
Observation `(*)`, the 3 splice lemmas (`deg_i0`, `A`, `B`), and the main degree bound:
If `a₀, b₀ ∈ Nv` with `aj₀ := segStart Nv (prevIdx b₀) ≠ a₀`, `u₀ ~ w₀`, and `aj₀ ∉ ℑ`,
then `d(u_{j₀}) + 2 d(v) ≤ ℓ + x`!
-/

omit [Fintype W] in
/-- **Hoa Lemma 7 Observation `(*)`**:
If `a₀, b₀ ∈ Nv` with `u₀ = nextIdx a₀ ~ prevIdx b₀ = w₀`, and `a ∈ Nv` has `u = nextIdx a`
strictly between `u₀` and `b₀` (i.e. `0 < cycDist u₀ u ≤ cycDist u₀ w₀`), then
`¬ H.Adj (C.f u) (C.f a₀) ∧ ¬ H.Adj (C.f u) (C.f b₀)`!
Works uniformly even when `b₀ = a₀`! -/
lemma hoa7_obs_star {H : SimpleGraph W} {ℓ : ℕ}
    (C : CycleVec H ℓ) (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    {v : W} (hv : v ∉ C.verts) {a₀ b₀ a : Fin ℓ}
    (hva₀ : H.Adj v (C.f a₀)) (hvb₀ : H.Adj v (C.f b₀)) (hva : H.Adj v (C.f a))
    (hcross : H.Adj (C.f (nextIdx a₀)) (C.f (prevIdx b₀)))
    (hpos : 0 < cycDist (nextIdx a₀) (nextIdx a))
    (hle : cycDist (nextIdx a₀) (nextIdx a) ≤ cycDist (nextIdx a₀) (prevIdx b₀)) :
    ¬ H.Adj (C.f (nextIdx a)) (C.f a₀) ∧ ¬ H.Adj (C.f (nextIdx a)) (C.f b₀) := by
  have hℓ := C.hm
  have hu₀_ne_a₀ : nextIdx a₀ ≠ a₀ := nextIdx_ne_self hℓ a₀
  have hd_a₀ : cycDist (nextIdx a₀) a₀ = ℓ - 1 := by
    have h1 : cycDist a₀ (nextIdx a₀) = 1 := by
      have := cycDist_nextIdx_right hℓ a₀ a₀ hu₀_ne_a₀; rwa [cycDist_self] at this
    have := cycDist_add_symm a₀ (nextIdx a₀) hu₀_ne_a₀.symm; omega
  have ha_ne_a₀ : a ≠ a₀ := fun h => by subst h; rw [cycDist_self] at hpos; omega
  have hna_ne_u₀ : nextIdx a ≠ nextIdx a₀ := fun h => ha_ne_a₀ (nextIdx_injective hℓ h)
  have hd_u : cycDist (nextIdx a₀) (nextIdx a) = cycDist (nextIdx a₀) a + 1 :=
    cycDist_nextIdx_right hℓ (nextIdx a₀) a hna_ne_u₀
  have hb₀_ne_u₀ : b₀ ≠ nextIdx a₀ := fun h =>
    max_cycle_no_consec_nbr C hmax hv a₀ hva₀ (h ▸ hvb₀)
  have hd_b₀ : cycDist (nextIdx a₀) b₀ = cycDist (nextIdx a₀) (prevIdx b₀) + 1 := by
    have := cycDist_nextIdx_right hℓ (nextIdx a₀) (prevIdx b₀) (by rw [nextIdx_prevIdx hℓ]; exact hb₀_ne_u₀)
    rwa [nextIdx_prevIdx hℓ] at this
  have hlt_b₀ := cycDist_lt (by omega : 0 < ℓ) (nextIdx a₀) b₀
  have hb₀_le_a₀ : cycDist (nextIdx a₀) b₀ ≤ cycDist (nextIdx a₀) a₀ := by omega
  have ha_le_u : cycDist (nextIdx a₀) a < cycDist (nextIdx a₀) (nextIdx a) := by omega
  let p1 := arcRev C a (nextIdx a₀)
  let p2 := arcRev C (prevIdx b₀) (nextIdx a)
  have hne1 : p1 ≠ [] := by intro h; have := congrArg List.length h; simp [p1, arcRev_length] at this
  have hne2 : p2 ≠ [] := by intro h; have := congrArg List.length h; simp [p2, arcRev_length] at this
  have ht2 := cycDist_add_of_le (nextIdx a₀) (nextIdx a) (prevIdx b₀) hle
  have ht3 := cycDist_add_of_le (nextIdx a₀) b₀ a₀ hb₀_le_a₀
  have hi1 := arcRev_in_interval C (base := nextIdx a₀) (p := nextIdx a₀) (q := a) (by rw [cycDist_self]; exact Nat.zero_le _)
  have hi2 := arcRev_in_interval C (base := nextIdx a₀) hle
  constructor
  · intro hua₀
    let p3 := arcRev C a₀ b₀
    have hne3 : p3 ≠ [] := by intro h; have := congrArg List.length h; simp [p3, arcRev_length] at this
    let L : List W := [v] ++ p1 ++ p2 ++ p3
    have hlenL : L.length = ℓ + 1 := by
      simp only [L, p1, p2, p3, List.length_append, List.length_singleton, arcRev_length]; omega
    have hneL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL
    have hi3 := arcRev_in_interval C (base := nextIdx a₀) hb₀_le_a₀
    have hnodupL : L.Nodup := by
      have heq : L = ([[v], p1, p2, p3]).flatten := by simp [L, List.append_assoc]
      rw [heq]
      apply nodup_concat_of_pairwise_disj
      · intro B hB; simp at hB
        rcases hB with rfl | rfl | rfl | rfl
        · exact List.nodup_singleton v
        · exact arcRev_nodup C _ _
        · exact arcRev_nodup C _ _
        · exact arcRev_nodup C _ _
      · have hd0 : cycDist (nextIdx a₀) (nextIdx a₀) = 0 := cycDist_self _
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, List.Pairwise.nil, and_true]
        exact ⟨⟨not_mem_of_in_interval C hv hi1, not_mem_of_in_interval C hv hi2, not_mem_of_in_interval C hv hi3⟩,
               ⟨disj_of_cycDist_intervals C hi1 hi2 (by omega), disj_of_cycDist_intervals C hi1 hi3 (by omega)⟩,
               disj_of_cycDist_intervals C hi2 hi3 (by omega), fun _ h => False.elim h⟩
    have hc1 : ([v] ++ p1).IsChain H.Adj :=
      isChain_append_of_adj (List.isChain_singleton v) (arcRev_isChain C _ _)
        (List.cons_ne_nil _ _) hne1 (by simp [p1, arcRev_head]; exact hva)
    have hc2 : ([v] ++ p1 ++ p2).IsChain H.Adj :=
      isChain_append_of_adj hc1 (arcRev_isChain C _ _)
        (by simp) hne2 (by rw [List.getLast_append_of_ne_nil _ hne1]; simp [p1, p2, arcRev_getLast, arcRev_head]; exact hcross)
    have hcL : L.IsChain H.Adj :=
      isChain_append_of_adj hc2 (arcRev_isChain C _ _)
        (by simp) hne3 (by rw [List.getLast_append_of_ne_nil _ hne2]; simp [p2, p3, arcRev_getLast, arcRev_head]; exact hua₀)
    have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
      have hlast : L.getLast hneL = C.f b₀ := by
        dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hne3]; exact arcRev_getLast C _ _
      have hhead : L.head hneL = v := by dsimp only [L]; simp
      rw [hlast, hhead]; exact hvb₀.symm
    have hC' := CycleVec.ofList L (by omega) hnodupL hcL hwrapL
    rw [hlenL] at hC'
    exact (hmax (ℓ + 1) (by omega)).false hC'
  · intro hub₀
    let p3 := arcFwd C b₀ a₀
    have hne3 : p3 ≠ [] := by intro h; have := congrArg List.length h; simp [p3, arcFwd_length] at this
    let L : List W := [v] ++ p1 ++ p2 ++ p3
    have hlenL : L.length = ℓ + 1 := by
      simp only [L, p1, p2, p3, List.length_append, List.length_singleton, arcRev_length, arcFwd_length]; omega
    have hneL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL
    have hi3 := arcFwd_in_interval C (base := nextIdx a₀) hb₀_le_a₀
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
      · have hd0 : cycDist (nextIdx a₀) (nextIdx a₀) = 0 := cycDist_self _
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, List.Pairwise.nil, and_true]
        exact ⟨⟨not_mem_of_in_interval C hv hi1, not_mem_of_in_interval C hv hi2, not_mem_of_in_interval C hv hi3⟩,
               ⟨disj_of_cycDist_intervals C hi1 hi2 (by omega), disj_of_cycDist_intervals C hi1 hi3 (by omega)⟩,
               disj_of_cycDist_intervals C hi2 hi3 (by omega), fun _ h => False.elim h⟩
    have hc1 : ([v] ++ p1).IsChain H.Adj :=
      isChain_append_of_adj (List.isChain_singleton v) (arcRev_isChain C _ _)
        (List.cons_ne_nil _ _) hne1 (by simp [p1, arcRev_head]; exact hva)
    have hc2 : ([v] ++ p1 ++ p2).IsChain H.Adj :=
      isChain_append_of_adj hc1 (arcRev_isChain C _ _)
        (by simp) hne2 (by rw [List.getLast_append_of_ne_nil _ hne1]; simp [p1, p2, arcRev_getLast, arcRev_head]; exact hcross)
    have hcL : L.IsChain H.Adj :=
      isChain_append_of_adj hc2 (arcFwd_isChain C _ _)
        (by simp) hne3 (by rw [List.getLast_append_of_ne_nil _ hne2]; simp [p2, p3, arcRev_getLast, arcFwd_head]; exact hub₀)
    have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
      have hlast : L.getLast hneL = C.f a₀ := by
        dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hne3]; exact arcFwd_getLast C _ _
      have hhead : L.head hneL = v := by dsimp only [L]; simp
      rw [hlast, hhead]; exact hva₀.symm
    have hC' := CycleVec.ofList L (by omega) hnodupL hcL hwrapL
    rw [hlenL] at hC'
    exact (hmax (ℓ + 1) (by omega)).false hC'

omit [Fintype W] in
/-- **Hoa Lemma 7 Degenerate Splice (`i = i₀`)**:
If `u₀ = nextIdx a₀` is a 1-segment (`v₂ := nextIdx u₀ ∈ Nv`), `u₀ ~ w₀ = prevIdx b₀`,
and `aj₀ ∈ Nv` with `b₀ ≤ a₀ < u₀ < v₂ ≤ aj₀ < uj₀ ≤ w₀` (cyclic from `b₀`), then
`¬ H.Adj (C.f (nextIdx aj₀)) (C.f (nextIdx (nextIdx a₀)))`! -/
lemma hoa7_splice_deg_i0 {H : SimpleGraph W} {ℓ : ℕ}
    (C : CycleVec H ℓ) (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    {v : W} (hv : v ∉ C.verts) {a₀ b₀ aj₀ : Fin ℓ}
    (hvb₀ : H.Adj v (C.f b₀)) (hvaj₀ : H.Adj v (C.f aj₀))
    (hcross : H.Adj (C.f (nextIdx a₀)) (C.f (prevIdx b₀)))
    (hord : cycDist b₀ a₀ < cycDist b₀ (nextIdx a₀) ∧
            cycDist b₀ (nextIdx a₀) < cycDist b₀ (nextIdx (nextIdx a₀)) ∧
            cycDist b₀ (nextIdx (nextIdx a₀)) ≤ cycDist b₀ aj₀ ∧
            cycDist b₀ aj₀ < cycDist b₀ (nextIdx aj₀) ∧
            cycDist b₀ (nextIdx aj₀) ≤ cycDist b₀ (prevIdx b₀))
    (hadj : H.Adj (C.f (nextIdx aj₀)) (C.f (nextIdx (nextIdx a₀)))) : False := by
  have hℓ := C.hm
  have hd0 : cycDist b₀ b₀ = 0 := cycDist_self b₀
  have hd_w₀ : cycDist b₀ (prevIdx b₀) = ℓ - 1 := by
    have h1 : cycDist (prevIdx b₀) b₀ = 1 := by
      have := cycDist_nextIdx_right hℓ (prevIdx b₀) (prevIdx b₀) (nextIdx_ne_self hℓ _); rwa [cycDist_self, nextIdx_prevIdx hℓ] at this
    have := cycDist_add_symm (prevIdx b₀) b₀ (prevIdx_ne_self hℓ b₀); omega
  have hs1 : cycDist b₀ (nextIdx a₀) = cycDist b₀ a₀ + 1 :=
    cycDist_nextIdx_right hℓ b₀ a₀ (fun h => by rw [h, hd0] at hord; omega)
  have hs2 : cycDist b₀ (nextIdx (nextIdx a₀)) = cycDist b₀ (nextIdx a₀) + 1 :=
    cycDist_nextIdx_right hℓ b₀ (nextIdx a₀) (fun h => by rw [h, hd0] at hord; omega)
  have hs3 : cycDist b₀ (nextIdx aj₀) = cycDist b₀ aj₀ + 1 :=
    cycDist_nextIdx_right hℓ b₀ aj₀ (fun h => by rw [h, hd0] at hord; omega)
  let p1 := arcFwd C b₀ a₀
  let p2 := arcRev C (prevIdx b₀) (nextIdx aj₀)
  let p3 := arcFwd C (nextIdx (nextIdx a₀)) aj₀
  have hne1 : p1 ≠ [] := by intro h; have := congrArg List.length h; simp [p1, arcFwd_length] at this
  have hne2 : p2 ≠ [] := by intro h; have := congrArg List.length h; simp [p2, arcRev_length] at this
  have hne3 : p3 ≠ [] := by intro h; have := congrArg List.length h; simp [p3, arcFwd_length] at this
  have ht2 := cycDist_add_of_le b₀ (nextIdx aj₀) (prevIdx b₀) hord.2.2.2.2
  have ht3 := cycDist_add_of_le b₀ (nextIdx (nextIdx a₀)) aj₀ hord.2.2.1
  let L : List W := [v] ++ p1 ++ [C.f (nextIdx a₀)] ++ p2 ++ p3
  have hlenL : L.length = ℓ + 1 := by
    simp only [L, p1, p2, p3, List.length_append, List.length_singleton, arcFwd_length, arcRev_length]; omega
  have hneL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL
  have hnodupL : L.Nodup := by
    have heq : L = ([[v], p1, [C.f (nextIdx a₀)], p2, p3]).flatten := by simp [L, List.append_assoc]
    rw [heq]
    apply nodup_concat_of_pairwise_disj
    · intro B hB; simp at hB
      rcases hB with rfl | rfl | rfl | rfl | rfl
      · exact List.nodup_singleton v
      · exact arcFwd_nodup C _ _
      · exact List.nodup_singleton _
      · exact arcRev_nodup C _ _
      · exact arcFwd_nodup C _ _
    · have hi1 := arcFwd_in_interval C (base := b₀) (p := b₀) (q := a₀) (by rw [hd0]; exact Nat.zero_le _)
      have hiu := singleton_in_interval C (base := b₀) (k := nextIdx a₀)
      have hi2 := arcRev_in_interval C (base := b₀) hord.2.2.2.2
      have hi3 := arcFwd_in_interval C (base := b₀) hord.2.2.1
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true]
      exact ⟨⟨not_mem_of_in_interval C hv hi1, not_mem_of_in_interval C hv hiu,
              not_mem_of_in_interval C hv hi2, not_mem_of_in_interval C hv hi3⟩,
             ⟨disj_of_cycDist_intervals C hi1 hiu (by omega), disj_of_cycDist_intervals C hi1 hi2 (by omega),
              disj_of_cycDist_intervals C hi1 hi3 (by omega)⟩,
             ⟨disj_of_cycDist_intervals C hiu hi2 (by omega), disj_of_cycDist_intervals C hiu hi3 (by omega)⟩,
             disj_of_cycDist_intervals C hi2 hi3 (by omega), fun _ h => False.elim h⟩
  have hc1 : ([v] ++ p1).IsChain H.Adj :=
    isChain_append_of_adj (List.isChain_singleton v) (arcFwd_isChain C _ _)
      (List.cons_ne_nil _ _) hne1 (by simp [p1, arcFwd_head]; exact hvb₀)
  have hc2 : ([v] ++ p1 ++ [C.f (nextIdx a₀)]).IsChain H.Adj :=
    isChain_append_of_adj hc1 (List.isChain_singleton _)
      (by simp) (List.cons_ne_nil _ _) (by rw [List.getLast_append_of_ne_nil _ hne1]; simp [p1, arcFwd_getLast]; exact C.adj a₀)
  have hc3 : ([v] ++ p1 ++ [C.f (nextIdx a₀)] ++ p2).IsChain H.Adj :=
    isChain_append_of_adj hc2 (arcRev_isChain C _ _)
      (by simp) hne2 (by rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; simp [p2, arcRev_head]; exact hcross)
  have hcL : L.IsChain H.Adj :=
    isChain_append_of_adj hc3 (arcFwd_isChain C _ _)
      (by simp) hne3 (by rw [List.getLast_append_of_ne_nil _ hne2]; simp [p2, p3, arcRev_getLast, arcFwd_head]; exact hadj)
  have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
    have hlast : L.getLast hneL = C.f aj₀ := by
      dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hne3]; exact arcFwd_getLast C _ _
    have hhead : L.head hneL = v := by dsimp only [L]; simp
    rw [hlast, hhead]; exact hvaj₀.symm
  have hC' := CycleVec.ofList L (by omega) hnodupL hcL hwrapL
  rw [hlenL] at hC'
  exact (hmax (ℓ + 1) (by omega)).false hC'

omit [Fintype W] in
/-- **Hoa Lemma 7 Splice A (L265)**:
`u_i ~ a₀` with cyclic order `b₀ ≤ a < u_i < v_{i+1} ≤ a₀ < u₀ ≤ aj₀ < uj₀ ≤ w₀` and `uj₀ ~ v_{i+1}`:
`C' = [v] ++ arcFwd(b₀ → u_i) ++ arcRev(a₀ → v_{i+1}) ++ arcFwd(uj₀ → w₀) ++ arcFwd(u₀ → aj₀)` of length `ℓ + 1`! -/
lemma hoa7_splice_A {H : SimpleGraph W} {ℓ : ℕ}
    (C : CycleVec H ℓ) (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    {v : W} (hv : v ∉ C.verts) {a₀ b₀ aj₀ ui : Fin ℓ}
    (hvb₀ : H.Adj v (C.f b₀)) (hvaj₀ : H.Adj v (C.f aj₀))
    (hcross : H.Adj (C.f (nextIdx a₀)) (C.f (prevIdx b₀)))
    (huia₀ : H.Adj (C.f ui) (C.f a₀))
    (hord : cycDist b₀ ui < cycDist b₀ (nextIdx ui) ∧
            cycDist b₀ (nextIdx ui) ≤ cycDist b₀ a₀ ∧
            cycDist b₀ a₀ < cycDist b₀ (nextIdx a₀) ∧
            cycDist b₀ (nextIdx a₀) ≤ cycDist b₀ aj₀ ∧
            cycDist b₀ aj₀ < cycDist b₀ (nextIdx aj₀) ∧
            cycDist b₀ (nextIdx aj₀) ≤ cycDist b₀ (prevIdx b₀))
    (hadj : H.Adj (C.f (nextIdx aj₀)) (C.f (nextIdx ui))) : False := by
  have hℓ := C.hm
  have hd0 : cycDist b₀ b₀ = 0 := cycDist_self b₀
  have hd_w₀ : cycDist b₀ (prevIdx b₀) = ℓ - 1 := by
    have h1 : cycDist (prevIdx b₀) b₀ = 1 := by
      have := cycDist_nextIdx_right hℓ (prevIdx b₀) (prevIdx b₀) (nextIdx_ne_self hℓ _); rwa [cycDist_self, nextIdx_prevIdx hℓ] at this
    have := cycDist_add_symm (prevIdx b₀) b₀ (prevIdx_ne_self hℓ b₀); omega
  have hs1 : cycDist b₀ (nextIdx ui) = cycDist b₀ ui + 1 :=
    cycDist_nextIdx_right hℓ b₀ ui (fun h => by rw [h, hd0] at hord; omega)
  have hs2 : cycDist b₀ (nextIdx a₀) = cycDist b₀ a₀ + 1 :=
    cycDist_nextIdx_right hℓ b₀ a₀ (fun h => by rw [h, hd0] at hord; omega)
  have hs3 : cycDist b₀ (nextIdx aj₀) = cycDist b₀ aj₀ + 1 :=
    cycDist_nextIdx_right hℓ b₀ aj₀ (fun h => by rw [h, hd0] at hord; omega)
  let p1 := arcFwd C b₀ ui
  let p2 := arcRev C a₀ (nextIdx ui)
  let p3 := arcFwd C (nextIdx aj₀) (prevIdx b₀)
  let p4 := arcFwd C (nextIdx a₀) aj₀
  have hne1 : p1 ≠ [] := by intro h; have := congrArg List.length h; simp [p1, arcFwd_length] at this
  have hne2 : p2 ≠ [] := by intro h; have := congrArg List.length h; simp [p2, arcRev_length] at this
  have hne3 : p3 ≠ [] := by intro h; have := congrArg List.length h; simp [p3, arcFwd_length] at this
  have hne4 : p4 ≠ [] := by intro h; have := congrArg List.length h; simp [p4, arcFwd_length] at this
  have ht2 := cycDist_add_of_le b₀ (nextIdx ui) a₀ hord.2.1
  have ht3 := cycDist_add_of_le b₀ (nextIdx aj₀) (prevIdx b₀) hord.2.2.2.2.2
  have ht4 := cycDist_add_of_le b₀ (nextIdx a₀) aj₀ hord.2.2.2.1
  let L : List W := [v] ++ p1 ++ p2 ++ p3 ++ p4
  have hlenL : L.length = ℓ + 1 := by
    simp only [L, p1, p2, p3, p4, List.length_append, List.length_singleton, arcFwd_length, arcRev_length]; omega
  have hneL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL
  have hnodupL : L.Nodup := by
    have heq : L = ([[v], p1, p2, p3, p4]).flatten := by simp [L, List.append_assoc]
    rw [heq]
    apply nodup_concat_of_pairwise_disj
    · intro B hB; simp at hB
      rcases hB with rfl | rfl | rfl | rfl | rfl
      · exact List.nodup_singleton v
      · exact arcFwd_nodup C _ _
      · exact arcRev_nodup C _ _
      · exact arcFwd_nodup C _ _
      · exact arcFwd_nodup C _ _
    · have hi1 := arcFwd_in_interval C (base := b₀) (p := b₀) (q := ui) (by rw [hd0]; exact Nat.zero_le _)
      have hi2 := arcRev_in_interval C (base := b₀) hord.2.1
      have hi3 := arcFwd_in_interval C (base := b₀) hord.2.2.2.2.2
      have hi4 := arcFwd_in_interval C (base := b₀) hord.2.2.2.1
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
      (List.cons_ne_nil _ _) hne1 (by simp [p1, arcFwd_head]; exact hvb₀)
  have hc2 : ([v] ++ p1 ++ p2).IsChain H.Adj :=
    isChain_append_of_adj hc1 (arcRev_isChain C _ _)
      (by simp) hne2 (by rw [List.getLast_append_of_ne_nil _ hne1]; simp [p1, p2, arcFwd_getLast, arcRev_head]; exact huia₀)
  have hc3 : ([v] ++ p1 ++ p2 ++ p3).IsChain H.Adj :=
    isChain_append_of_adj hc2 (arcFwd_isChain C _ _)
      (by simp) hne3 (by rw [List.getLast_append_of_ne_nil _ hne2]; simp [p2, p3, arcRev_getLast, arcFwd_head]; exact hadj.symm)
  have hcL : L.IsChain H.Adj :=
    isChain_append_of_adj hc3 (arcFwd_isChain C _ _)
      (by simp) hne4 (by rw [List.getLast_append_of_ne_nil _ hne3]; simp [p3, p4, arcFwd_getLast, arcFwd_head]; exact hcross.symm)
  have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
    have hlast : L.getLast hneL = C.f aj₀ := by
      dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hne4]; exact arcFwd_getLast C _ _
    have hhead : L.head hneL = v := by dsimp only [L]; simp
    rw [hlast, hhead]; exact hvaj₀.symm
  have hC' := CycleVec.ofList L (by omega) hnodupL hcL hwrapL
  rw [hlenL] at hC'
  exact (hmax (ℓ + 1) (by omega)).false hC'

omit [Fintype W] in
/-- **Hoa Lemma 7 Splice B (L277)**:
`u_i ~ b₀ ∧ u_i ~ aj₀` with cyclic order `b₀ ≤ a < u_i < v_{i+1} ≤ a₀ < u₀ ≤ aj₀ < uj₀ ≤ w₀` and `uj₀ ~ v_{i+1}`:
`C' = [v] ++ arcRev(a → b₀) ++ [u_i] ++ arcRev(aj₀ → u₀) ++ arcRev(w₀ → uj₀) ++ arcFwd(v_{i+1} → a₀)` of length `ℓ + 1`! -/
lemma hoa7_splice_B {H : SimpleGraph W} {ℓ : ℕ}
    (C : CycleVec H ℓ) (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    {v : W} (hv : v ∉ C.verts) {a₀ b₀ aj₀ a : Fin ℓ}
    (hva₀ : H.Adj v (C.f a₀)) (hva : H.Adj v (C.f a))
    (hcross : H.Adj (C.f (nextIdx a₀)) (C.f (prevIdx b₀)))
    (huib₀ : H.Adj (C.f (nextIdx a)) (C.f b₀))
    (huiaj₀ : H.Adj (C.f (nextIdx a)) (C.f aj₀))
    (hord : cycDist b₀ a < cycDist b₀ (nextIdx a) ∧
            cycDist b₀ (nextIdx a) < cycDist b₀ (nextIdx (nextIdx a)) ∧
            cycDist b₀ (nextIdx (nextIdx a)) ≤ cycDist b₀ a₀ ∧
            cycDist b₀ a₀ < cycDist b₀ (nextIdx a₀) ∧
            cycDist b₀ (nextIdx a₀) ≤ cycDist b₀ aj₀ ∧
            cycDist b₀ aj₀ < cycDist b₀ (nextIdx aj₀) ∧
            cycDist b₀ (nextIdx aj₀) ≤ cycDist b₀ (prevIdx b₀))
    (hadj : H.Adj (C.f (nextIdx aj₀)) (C.f (nextIdx (nextIdx a)))) : False := by
  have hℓ := C.hm
  have hd0 : cycDist b₀ b₀ = 0 := cycDist_self b₀
  have hd_w₀ : cycDist b₀ (prevIdx b₀) = ℓ - 1 := by
    have h1 : cycDist (prevIdx b₀) b₀ = 1 := by
      have := cycDist_nextIdx_right hℓ (prevIdx b₀) (prevIdx b₀) (nextIdx_ne_self hℓ _); rwa [cycDist_self, nextIdx_prevIdx hℓ] at this
    have := cycDist_add_symm (prevIdx b₀) b₀ (prevIdx_ne_self hℓ b₀); omega
  have hs0 : cycDist b₀ (nextIdx a) = cycDist b₀ a + 1 :=
    cycDist_nextIdx_right hℓ b₀ a (fun h => by rw [h, hd0] at hord; omega)
  have hs1 : cycDist b₀ (nextIdx (nextIdx a)) = cycDist b₀ (nextIdx a) + 1 :=
    cycDist_nextIdx_right hℓ b₀ (nextIdx a) (fun h => by rw [h, hd0] at hord; omega)
  have hs2 : cycDist b₀ (nextIdx a₀) = cycDist b₀ a₀ + 1 :=
    cycDist_nextIdx_right hℓ b₀ a₀ (fun h => by rw [h, hd0] at hord; omega)
  have hs3 : cycDist b₀ (nextIdx aj₀) = cycDist b₀ aj₀ + 1 :=
    cycDist_nextIdx_right hℓ b₀ aj₀ (fun h => by rw [h, hd0] at hord; omega)
  let p1 := arcRev C a b₀
  let p2 := arcRev C aj₀ (nextIdx a₀)
  let p3 := arcRev C (prevIdx b₀) (nextIdx aj₀)
  let p4 := arcFwd C (nextIdx (nextIdx a)) a₀
  have hne1 : p1 ≠ [] := by intro h; have := congrArg List.length h; simp [p1, arcRev_length] at this
  have hne2 : p2 ≠ [] := by intro h; have := congrArg List.length h; simp [p2, arcRev_length] at this
  have hne3 : p3 ≠ [] := by intro h; have := congrArg List.length h; simp [p3, arcRev_length] at this
  have hne4 : p4 ≠ [] := by intro h; have := congrArg List.length h; simp [p4, arcFwd_length] at this
  have ht2 := cycDist_add_of_le b₀ (nextIdx a₀) aj₀ hord.2.2.2.2.1
  have ht3 := cycDist_add_of_le b₀ (nextIdx aj₀) (prevIdx b₀) hord.2.2.2.2.2.2
  have ht4 := cycDist_add_of_le b₀ (nextIdx (nextIdx a)) a₀ hord.2.2.1
  let L : List W := [v] ++ p1 ++ [C.f (nextIdx a)] ++ p2 ++ p3 ++ p4
  have hlenL : L.length = ℓ + 1 := by
    simp only [L, p1, p2, p3, p4, List.length_append, List.length_singleton, arcRev_length, arcFwd_length]; omega
  have hneL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL
  have hnodupL : L.Nodup := by
    have heq : L = ([[v], p1, [C.f (nextIdx a)], p2, p3, p4]).flatten := by simp [L, List.append_assoc]
    rw [heq]
    apply nodup_concat_of_pairwise_disj
    · intro B hB; simp at hB
      rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
      · exact List.nodup_singleton v
      · exact arcRev_nodup C _ _
      · exact List.nodup_singleton _
      · exact arcRev_nodup C _ _
      · exact arcRev_nodup C _ _
      · exact arcFwd_nodup C _ _
    · have hi1 := arcRev_in_interval C (base := b₀) (p := b₀) (q := a) (by rw [hd0]; exact Nat.zero_le _)
      have hiu := singleton_in_interval C (base := b₀) (k := nextIdx a)
      have hi2 := arcRev_in_interval C (base := b₀) hord.2.2.2.2.1
      have hi3 := arcRev_in_interval C (base := b₀) hord.2.2.2.2.2.2
      have hi4 := arcFwd_in_interval C (base := b₀) hord.2.2.1
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true]
      exact ⟨⟨not_mem_of_in_interval C hv hi1, not_mem_of_in_interval C hv hiu,
              not_mem_of_in_interval C hv hi2, not_mem_of_in_interval C hv hi3, not_mem_of_in_interval C hv hi4⟩,
             ⟨disj_of_cycDist_intervals C hi1 hiu (by omega), disj_of_cycDist_intervals C hi1 hi2 (by omega),
              disj_of_cycDist_intervals C hi1 hi3 (by omega), disj_of_cycDist_intervals C hi1 hi4 (by omega)⟩,
             ⟨disj_of_cycDist_intervals C hiu hi2 (by omega), disj_of_cycDist_intervals C hiu hi3 (by omega),
              disj_of_cycDist_intervals C hiu hi4 (by omega)⟩,
             ⟨disj_of_cycDist_intervals C hi2 hi3 (by omega), disj_of_cycDist_intervals C hi2 hi4 (by omega)⟩,
             disj_of_cycDist_intervals C hi3 hi4 (by omega), fun _ h => False.elim h⟩
  have hc1 : ([v] ++ p1).IsChain H.Adj :=
    isChain_append_of_adj (List.isChain_singleton v) (arcRev_isChain C _ _)
      (List.cons_ne_nil _ _) hne1 (by simp [p1, arcRev_head]; exact hva)
  have hc2 : ([v] ++ p1 ++ [C.f (nextIdx a)]).IsChain H.Adj :=
    isChain_append_of_adj hc1 (List.isChain_singleton _)
      (by simp) (List.cons_ne_nil _ _) (by rw [List.getLast_append_of_ne_nil _ hne1]; simp [p1, arcRev_getLast]; exact huib₀.symm)
  have hc3 : ([v] ++ p1 ++ [C.f (nextIdx a)] ++ p2).IsChain H.Adj :=
    isChain_append_of_adj hc2 (arcRev_isChain C _ _)
      (by simp) hne2 (by rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; simp [p2, arcRev_head]; exact huiaj₀)
  have hc4 : ([v] ++ p1 ++ [C.f (nextIdx a)] ++ p2 ++ p3).IsChain H.Adj :=
    isChain_append_of_adj hc3 (arcRev_isChain C _ _)
      (by simp) hne3 (by rw [List.getLast_append_of_ne_nil _ hne2]; simp [p2, p3, arcRev_getLast, arcRev_head]; exact hcross)
  have hcL : L.IsChain H.Adj :=
    isChain_append_of_adj hc4 (arcFwd_isChain C _ _)
      (by simp) hne4 (by rw [List.getLast_append_of_ne_nil _ hne3]; simp [p3, p4, arcRev_getLast, arcFwd_head]; exact hadj)
  have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
    have hlast : L.getLast hneL = C.f a₀ := by
      dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hne4]; exact arcFwd_getLast C _ _
    have hhead : L.head hneL = v := by dsimp only [L]; simp
    rw [hlast, hhead]; exact hva₀.symm
  have hC' := CycleVec.ofList L (by omega) hnodupL hcL hwrapL
  rw [hlenL] at hC'
  exact (hmax (ℓ + 1) (by omega)).false hC'

/-- **Hoa (1998) Lemma 7 (Full 0-Sorry Theorem)**:
Given `a₀, b₀ ∈ Nv` with `aj₀ := segStart Nv hne (prevIdx b₀) ≠ a₀`, `u₀ ~ w₀`, and `aj₀ ∉ ℑ`
(i.e. `∀ b ∈ Nv, segStart Nv hne (prevIdx b) ≠ aj₀ → ¬ H.Adj (C.f (nextIdx aj₀)) (C.f (prevIdx b))`),
we have:
`H.degree (C.f (nextIdx aj₀)) + 2 * H.degree v ≤ ℓ + |BadS|`,
where `BadS` is the set of 1-segments `u ∈ S_idx` with `¬ (u ~ a₀)` and `¬ (u ~ b₀ ∧ u ~ aj₀)`! -/
theorem hoa_lemma7_deg_bound (H : SimpleGraph W) [DecidableRel H.Adj]
    {ℓ : ℕ} (C : CycleVec H ℓ) (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    (hdom : ∀ x ∉ C.verts, ∀ y ∉ C.verts, ¬ H.Adj x y)
    (hsigma3 : ∀ x y z : W, x ≠ y → x ≠ z → y ≠ z →
      ¬ H.Adj x y → ¬ H.Adj x z → ¬ H.Adj y z →
      Fintype.card W ≤ H.degree x + H.degree y + H.degree z)
    {v : W} (hv : v ∉ C.verts) (hdegv : 2 ≤ H.degree v)
    (hne : (Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a))).Nonempty)
    {a₀ b₀ : Fin ℓ}
    (ha₀ : a₀ ∈ Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a)))
    (hb₀ : b₀ ∈ Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a)))
    (haj₀_ne : segStart (Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a))) hne (prevIdx b₀) ≠ a₀)
    (hcross : H.Adj (C.f (nextIdx a₀)) (C.f (prevIdx b₀)))
    (hmax_j0 : ∀ b ∈ Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a)),
      segStart (Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a))) hne (prevIdx b) ≠
        segStart (Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a))) hne (prevIdx b₀) →
      ¬ H.Adj (C.f (nextIdx (segStart (Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a))) hne (prevIdx b₀))))
              (C.f (prevIdx b))) :
    let Nv := Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a))
    let aj₀ := segStart Nv hne (prevIdx b₀)
    let S_idx := Finset.univ.filter (fun i : Fin ℓ => H.Adj v (C.f (prevIdx i)) ∧ H.Adj v (C.f (nextIdx i)))
    let BadS := S_idx.filter (fun u : Fin ℓ =>
      ¬ H.Adj (C.f u) (C.f a₀) ∧ ¬ (H.Adj (C.f u) (C.f b₀) ∧ H.Adj (C.f u) (C.f aj₀)))
    H.degree (C.f (nextIdx aj₀)) + 2 * H.degree v ≤ ℓ + BadS.card := by
  intro Nv aj₀ S_idx BadS
  have hℓ := C.hm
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
  have hNv2 : 2 ≤ Nv.card := by omega
  have haj₀_mem : aj₀ ∈ Nv := segStart_mem Nv hne (prevIdx b₀)
  have hva₀ : H.Adj v (C.f a₀) := (Finset.mem_filter.mp ha₀).2
  have hvb₀ : H.Adj v (C.f b₀) := (Finset.mem_filter.mp hb₀).2
  have hvaj₀ : H.Adj v (C.f aj₀) := (Finset.mem_filter.mp haj₀_mem).2
  have hna_not_Nv : ∀ a ∈ Nv, nextIdx a ∉ Nv := fun a ha h =>
    max_cycle_no_consec_nbr C hmax hv a (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp h).2
  have hpa_not_Nv : ∀ b ∈ Nv, prevIdx b ∉ Nv := fun b hb h =>
    max_cycle_no_consec_nbr C hmax hv (prevIdx b) (Finset.mem_filter.mp h).2 (by rw [nextIdx_prevIdx hℓ]; exact (Finset.mem_filter.mp hb).2)
  have hL3 := bmsv_lemma8_indep H C hmax hdom hsigma3 hv hdegv
  have hseg_prev_nextNbr : ∀ a ∈ Nv, segStart Nv hne (prevIdx (nextNbr Nv hNv2 a)) = a := by
    intro a ha
    let b := nextNbr Nv hNv2 a
    have hb_mem : b ∈ Nv := nextNbr_mem Nv hNv2 a
    have hb_ne_a : b ≠ a := nextNbr_ne Nv hNv2 a
    have hpb_not_Nv : prevIdx b ∉ Nv := hpa_not_Nv b hb_mem
    have hda_pb : cycDist a (prevIdx b) < cycDist a b := by
      have := cycDist_prevIdx_right hℓ a b hb_ne_a.symm; omega
    by_contra hne_s
    let s := segStart Nv hne (prevIdx b)
    have hs_mem : s ∈ Nv := segStart_mem Nv hne (prevIdx b)
    have hs_ne_a : s ≠ a := hne_s
    have hle_s : cycDist s (prevIdx b) ≤ cycDist a (prevIdx b) := segStart_min Nv hne (prevIdx b) a ha
    have hmin_b : cycDist a b ≤ cycDist a s := nextNbr_min Nv hNv2 a s hs_mem hs_ne_a
    have hlt_pb_s : cycDist a (prevIdx b) < cycDist a s := by omega
    have hadd := cycDist_add_of_le a (prevIdx b) s (by omega)
    have hsym := cycDist_add_symm (prevIdx b) s (fun h => hpb_not_Nv (h ▸ hs_mem))
    have hlt_a := cycDist_lt (by omega : 0 < ℓ) a s
    omega
  have hnextNbr_aj0 : nextNbr Nv hNv2 aj₀ = b₀ := by
    by_contra hne_b
    have hnb_mem := nextNbr_mem Nv hNv2 aj₀
    have hnb_ne_aj0 : nextNbr Nv hNv2 aj₀ ≠ aj₀ := nextNbr_ne Nv hNv2 aj₀
    have hb0_ne_aj0 : b₀ ≠ aj₀ := fun heq => by
      have hmin' := segStart_min Nv hne (prevIdx b₀) (nextNbr Nv hNv2 aj₀) hnb_mem
      change cycDist aj₀ (prevIdx b₀) ≤ cycDist (nextNbr Nv hNv2 aj₀) (prevIdx b₀) at hmin'
      have h1 : cycDist (prevIdx b₀) b₀ = 1 := by
        have := cycDist_nextIdx_right hℓ (prevIdx b₀) (prevIdx b₀) (nextIdx_ne_self hℓ _); rwa [cycDist_self, nextIdx_prevIdx hℓ] at this
      have h2 := cycDist_add_symm (prevIdx b₀) b₀ (prevIdx_ne_self hℓ b₀)
      have heq_d : cycDist aj₀ (prevIdx b₀) = cycDist b₀ (prevIdx b₀) := congrArg (fun x => cycDist x (prevIdx b₀)) heq.symm
      have h3 := cycDist_add_symm (nextNbr Nv hNv2 aj₀) (prevIdx b₀) (fun h => hpa_not_Nv b₀ hb₀ (h ▸ hnb_mem))
      have hlt_c := cycDist_lt (by omega : 0 < ℓ) (nextNbr Nv hNv2 aj₀) (prevIdx b₀)
      have h4 : cycDist (prevIdx b₀) (nextNbr Nv hNv2 aj₀) = 1 := by omega
      exact hnb_ne_aj0 ((cycDist_eq_of_eq_mod (h4.trans h1.symm)).trans heq)
    have hmin : cycDist aj₀ (nextNbr Nv hNv2 aj₀) ≤ cycDist aj₀ b₀ := nextNbr_min Nv hNv2 aj₀ b₀ hb₀ hb0_ne_aj0
    have hda_pb0 : cycDist aj₀ (prevIdx b₀) + 1 = cycDist aj₀ b₀ :=
      cycDist_prevIdx_right hℓ aj₀ b₀ hb0_ne_aj0.symm
    have hlt_nb_b0 : cycDist aj₀ (nextNbr Nv hNv2 aj₀) < cycDist aj₀ b₀ := by
      have : cycDist aj₀ (nextNbr Nv hNv2 aj₀) ≠ cycDist aj₀ b₀ := fun h => hne_b (cycDist_eq_of_eq_mod h)
      omega
    have hadd := cycDist_add_of_le aj₀ (nextNbr Nv hNv2 aj₀) (prevIdx b₀) (by omega)
    have hpos_nb : 0 < cycDist aj₀ (nextNbr Nv hNv2 aj₀) := by
      by_contra h0; exact hnb_ne_aj0 ((cycDist_eq_zero_iff _ _).mp (by omega)).symm
    have hseg_pb := segStart_min Nv hne (prevIdx b₀) (nextNbr Nv hNv2 aj₀) hnb_mem
    change cycDist aj₀ (prevIdx b₀) ≤ cycDist (nextNbr Nv hNv2 aj₀) (prevIdx b₀) at hseg_pb
    omega
  have hnextNbr_inj : ∀ a1 ∈ Nv, ∀ a2 ∈ Nv, nextNbr Nv hNv2 a1 = nextNbr Nv hNv2 a2 → a1 = a2 := fun a1 ha1 a2 ha2 heq => by
    rw [← hseg_prev_nextNbr a1 ha1, ← hseg_prev_nextNbr a2 ha2, heq]
  have hord_aj0 : 0 < cycDist (nextIdx a₀) (nextIdx aj₀) ∧
      cycDist (nextIdx a₀) (nextIdx aj₀) ≤ cycDist (nextIdx a₀) (prevIdx b₀) := by
    have hne_u : nextIdx aj₀ ≠ nextIdx a₀ := fun h => haj₀_ne (nextIdx_injective hℓ h)
    have hpos : 0 < cycDist (nextIdx a₀) (nextIdx aj₀) := by
      by_contra h0; exact hne_u ((cycDist_eq_zero_iff _ _).mp (by omega)).symm
    have hle : cycDist (nextIdx a₀) (nextIdx aj₀) ≤ cycDist (nextIdx a₀) (prevIdx b₀) := by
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
        cycDist_nextIdx_right hℓ (nextIdx a₀) aj₀ hne_u
      have hle_pb_aj : cycDist (nextIdx a₀) (prevIdx b₀) ≤ cycDist (nextIdx a₀) aj₀ := by omega
      have hadd := cycDist_add_of_le (nextIdx a₀) (prevIdx b₀) aj₀ hle_pb_aj
      have hsym := cycDist_add_symm (prevIdx b₀) aj₀ (fun h => hpa_not_Nv b₀ hb₀ (h ▸ haj₀_mem))
      have hlt_aj := cycDist_lt (by omega : 0 < ℓ) (nextIdx a₀) aj₀
      have hd_a0 : cycDist (nextIdx a₀) a₀ = ℓ - 1 := by
        have h1 : cycDist a₀ (nextIdx a₀) = 1 := by
          have := cycDist_nextIdx_right hℓ a₀ a₀ (nextIdx_ne_self hℓ a₀); rwa [cycDist_self] at this
        have := cycDist_add_symm a₀ (nextIdx a₀) (nextIdx_ne_self hℓ a₀).symm; omega
      have hne_aj0_d : cycDist (nextIdx a₀) aj₀ ≠ ℓ - 1 := fun h =>
        haj₀_ne (cycDist_eq_of_eq_mod (h.trans hd_a0.symm))
      omega
    exact ⟨hpos, hle⟩
  have huj0_not_b0 : ¬ H.Adj (C.f (nextIdx aj₀)) (C.f b₀) :=
    (hoa7_obs_star C hmax hv hva₀ hvb₀ hvaj₀ hcross hord_aj0.1 hord_aj0.2).2
  let Good := Nv.filter (fun a : Fin ℓ =>
    a = aj₀ ∨ ¬ H.Adj v (C.f (nextIdx (nextIdx a))) ∨
    H.Adj (C.f (nextIdx a)) (C.f a₀) ∨ (H.Adj (C.f (nextIdx a)) (C.f b₀) ∧ H.Adj (C.f (nextIdx a)) (C.f aj₀)))
  let miss : Fin ℓ → Fin ℓ := fun a =>
    if a = aj₀ then b₀
    else if H.Adj v (C.f (nextIdx (nextIdx a))) then nextIdx (nextIdx a)
    else prevIdx (nextNbr Nv hNv2 a)
  have hnextNbr_of_1seg : ∀ a ∈ Nv, H.Adj v (C.f (nextIdx (nextIdx a))) →
      nextNbr Nv hNv2 a = nextIdx (nextIdx a) := fun a ha h2 => by
    have h2m : nextIdx (nextIdx a) ∈ Nv := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
    have h2_ne_a : nextIdx (nextIdx a) ≠ a := fun h => by
      have : prevIdx a = nextIdx a := by rw [← prevIdx_nextIdx hℓ (nextIdx a), h]
      exact prevIdx_ne_nextIdx hℓ a this
    have hmin := nextNbr_min Nv hNv2 a (nextIdx (nextIdx a)) h2m h2_ne_a
    have h1 : cycDist a (nextIdx a) = 1 := by
      have := cycDist_nextIdx_right hℓ a a (nextIdx_ne_self hℓ _); rwa [cycDist_self] at this
    have h2d : cycDist a (nextIdx (nextIdx a)) = 2 := by
      have := cycDist_nextIdx_right hℓ a (nextIdx a) h2_ne_a; omega
    have hnb_ne : nextNbr Nv hNv2 a ≠ a := nextNbr_ne Nv hNv2 a
    have hnb_ne1 : nextNbr Nv hNv2 a ≠ nextIdx a := fun h => hna_not_Nv a ha (h ▸ nextNbr_mem Nv hNv2 a)
    have hpos : 0 < cycDist a (nextNbr Nv hNv2 a) := by
      by_contra h0; exact hnb_ne ((cycDist_eq_zero_iff _ _).mp (by omega)).symm
    have hne1 : cycDist a (nextNbr Nv hNv2 a) ≠ 1 := fun h => hnb_ne1 (cycDist_eq_of_eq_mod (h.trans h1.symm))
    exact cycDist_eq_of_eq_mod (by omega : cycDist a (nextNbr Nv hNv2 a) = cycDist a (nextIdx (nextIdx a)))
  have hmiss_nonadj : ∀ a ∈ Good, ¬ H.Adj (C.f (nextIdx aj₀)) (C.f (miss a)) := by
    intro a haG
    have haN : a ∈ Nv := (Finset.mem_filter.mp haG).1
    have hcond := (Finset.mem_filter.mp haG).2
    have hva : H.Adj v (C.f a) := (Finset.mem_filter.mp haN).2
    by_cases heq_aj : a = aj₀
    · dsimp only [miss]; rw [if_pos heq_aj]; exact huj0_not_b0
    · dsimp only [miss]; rw [if_neg heq_aj]
      by_cases h1seg : H.Adj v (C.f (nextIdx (nextIdx a)))
      · rw [if_pos h1seg]
        have hcond' : H.Adj (C.f (nextIdx a)) (C.f a₀) ∨
            (H.Adj (C.f (nextIdx a)) (C.f b₀) ∧ H.Adj (C.f (nextIdx a)) (C.f aj₀)) := by
          rcases hcond with h1 | h2 | h3
          · exact absurd h1 heq_aj
          · exact absurd h1seg h2
          · exact h3
        have hb0_ne_u0 : b₀ ≠ nextIdx a₀ := fun h => hna_not_Nv a₀ ha₀ (h ▸ hb₀)
        have hda0_lt_u0 : cycDist b₀ a₀ < cycDist b₀ (nextIdx a₀) := by
          have := cycDist_nextIdx_right hℓ b₀ a₀ hb0_ne_u0.symm; omega
        have hd_w0 : cycDist b₀ (prevIdx b₀) = ℓ - 1 := by
          have h1 : cycDist (prevIdx b₀) b₀ = 1 := by
            have := cycDist_nextIdx_right hℓ (prevIdx b₀) (prevIdx b₀) (nextIdx_ne_self hℓ _); rwa [cycDist_self, nextIdx_prevIdx hℓ] at this
          have := cycDist_add_symm (prevIdx b₀) b₀ (prevIdx_ne_self hℓ b₀); omega
        have hdb_u0_lt_aj0 : cycDist b₀ (nextIdx a₀) ≤ cycDist b₀ aj₀ ∧
            cycDist b₀ aj₀ < cycDist b₀ (nextIdx aj₀) ∧
            cycDist b₀ (nextIdx aj₀) ≤ cycDist b₀ (prevIdx b₀) := by
          have hne_u : nextIdx aj₀ ≠ nextIdx a₀ := fun h => haj₀_ne (nextIdx_injective hℓ h)
          have h1 : cycDist (nextIdx a₀) (nextIdx aj₀) = cycDist (nextIdx a₀) aj₀ + 1 :=
            cycDist_nextIdx_right hℓ (nextIdx a₀) aj₀ hne_u
          have h2 : cycDist (nextIdx a₀) b₀ = cycDist (nextIdx a₀) (prevIdx b₀) + 1 := by
            have := cycDist_nextIdx_right hℓ (nextIdx a₀) (prevIdx b₀) (by rw [nextIdx_prevIdx hℓ]; exact hb0_ne_u0)
            rwa [nextIdx_prevIdx hℓ] at this
          have hlt_b := cycDist_lt (by omega : 0 < ℓ) (nextIdx a₀) b₀
          have hsym_u0 := cycDist_add_symm (nextIdx a₀) b₀ hb0_ne_u0.symm
          have hadd_aj := cycDist_add_of_le (nextIdx a₀) aj₀ b₀ (by omega)
          have hsym_aj := cycDist_add_symm aj₀ b₀ (fun h => by
            have : cycDist (nextIdx a₀) aj₀ < cycDist (nextIdx a₀) b₀ := by omega
            rw [h] at this; omega)
          have hadd_uj := cycDist_add_of_le (nextIdx a₀) (nextIdx aj₀) b₀ (by omega)
          have hsym_uj := cycDist_add_symm (nextIdx aj₀) b₀ (fun h => hna_not_Nv aj₀ haj₀_mem (h ▸ hb₀))
          omega
        by_cases heq_a0 : a = a₀
        · rw [heq_a0] at h1seg ⊢
          have hv2_ne_b0 : nextIdx (nextIdx a₀) ≠ b₀ := fun h =>
            H.loopless.irrefl _ (by rw [← prevIdx_nextIdx hℓ (nextIdx a₀), h] at hcross; exact hcross)
          have hdu_lt_v2 : cycDist b₀ (nextIdx a₀) < cycDist b₀ (nextIdx (nextIdx a₀)) := by
            have := cycDist_nextIdx_right hℓ b₀ (nextIdx a₀) hv2_ne_b0; omega
          have hv2_le_aj0 : cycDist b₀ (nextIdx (nextIdx a₀)) ≤ cycDist b₀ aj₀ := by
            have hnb_a0 : nextNbr Nv hNv2 a₀ = nextIdx (nextIdx a₀) := hnextNbr_of_1seg a₀ ha₀ h1seg
            have hmin := nextNbr_min Nv hNv2 a₀ aj₀ haj₀_mem haj₀_ne
            rw [hnb_a0] at hmin
            have h1 : cycDist a₀ (nextIdx a₀) = 1 := by
              have := cycDist_nextIdx_right hℓ a₀ a₀ (nextIdx_ne_self hℓ _); rwa [cycDist_self] at this
            have h2 : cycDist a₀ (nextIdx (nextIdx a₀)) = 2 := by
              have hne2 : nextIdx (nextIdx a₀) ≠ a₀ := fun h =>
                prevIdx_ne_nextIdx hℓ a₀ (by rw [← prevIdx_nextIdx hℓ (nextIdx a₀), h])
              have := cycDist_nextIdx_right hℓ a₀ (nextIdx a₀) hne2; omega
            have hadd := cycDist_add_of_le b₀ a₀ aj₀ (by omega)
            have hda0_u0 : cycDist b₀ (nextIdx a₀) = cycDist b₀ a₀ + 1 :=
              cycDist_nextIdx_right hℓ b₀ a₀ hb0_ne_u0.symm
            have hdu2 : cycDist b₀ (nextIdx (nextIdx a₀)) = cycDist b₀ (nextIdx a₀) + 1 :=
              cycDist_nextIdx_right hℓ b₀ (nextIdx a₀) hv2_ne_b0
            omega
          exact hoa7_splice_deg_i0 C hmax hv hvb₀ hvaj₀ hcross
            ⟨hda0_lt_u0, hdu_lt_v2, hv2_le_aj0, hdb_u0_lt_aj0.2.1, hdb_u0_lt_aj0.2.2⟩
        · have hnot_in : ¬ (0 < cycDist (nextIdx a₀) (nextIdx a) ∧
              cycDist (nextIdx a₀) (nextIdx a) ≤ cycDist (nextIdx a₀) (prevIdx b₀)) := fun ⟨hp, hl⟩ => by
            have hstar := hoa7_obs_star C hmax hv hva₀ hvb₀ hva hcross hp hl
            rcases hcond' with h1 | ⟨h2, _⟩
            · exact hstar.1 h1
            · exact hstar.2 h2
          have hne_u : nextIdx a ≠ nextIdx a₀ := fun h => heq_a0 (nextIdx_injective hℓ h)
          have hpos_u : 0 < cycDist (nextIdx a₀) (nextIdx a) := by
            by_contra h0; exact hne_u ((cycDist_eq_zero_iff _ _).mp (by omega)).symm
          have hgt_w0 : cycDist (nextIdx a₀) (prevIdx b₀) < cycDist (nextIdx a₀) (nextIdx a) := by omega
          have hd_a0_u0 : cycDist (nextIdx a₀) a₀ = ℓ - 1 := by
            have h1 : cycDist a₀ (nextIdx a₀) = 1 := by
              have := cycDist_nextIdx_right hℓ a₀ a₀ (nextIdx_ne_self hℓ a₀); rwa [cycDist_self] at this
            have := cycDist_add_symm a₀ (nextIdx a₀) (nextIdx_ne_self hℓ a₀).symm; omega
          have hd_b0_u0 : cycDist (nextIdx a₀) b₀ = cycDist (nextIdx a₀) (prevIdx b₀) + 1 := by
            have := cycDist_nextIdx_right hℓ (nextIdx a₀) (prevIdx b₀) (by rw [nextIdx_prevIdx hℓ]; exact hb0_ne_u0)
            rwa [nextIdx_prevIdx hℓ] at this
          have hna_ne_b0 : nextIdx a ≠ b₀ := fun h => hna_not_Nv a haN (h ▸ hb₀)
          have hna_ne_a0 : nextIdx a ≠ a₀ := fun h => hna_not_Nv a haN (h ▸ ha₀)
          have hlt_ua := cycDist_lt (by omega : 0 < ℓ) (nextIdx a₀) (nextIdx a)
          have hb0_lt_ua : cycDist (nextIdx a₀) b₀ < cycDist (nextIdx a₀) (nextIdx a) := by
            have : cycDist (nextIdx a₀) (nextIdx a) ≠ cycDist (nextIdx a₀) b₀ := fun h => hna_ne_b0 (cycDist_eq_of_eq_mod h)
            omega
          have hua_lt_a0 : cycDist (nextIdx a₀) (nextIdx a) < cycDist (nextIdx a₀) a₀ := by
            have : cycDist (nextIdx a₀) (nextIdx a) ≠ cycDist (nextIdx a₀) a₀ := fun h => hna_ne_a0 (cycDist_eq_of_eq_mod h)
            omega
          have hd_u_a : cycDist (nextIdx a₀) (nextIdx a) = cycDist (nextIdx a₀) a + 1 :=
            cycDist_nextIdx_right hℓ (nextIdx a₀) a hne_u
          have hd_v2_u : cycDist (nextIdx a₀) (nextIdx (nextIdx a)) = cycDist (nextIdx a₀) (nextIdx a) + 1 :=
            cycDist_nextIdx_right hℓ (nextIdx a₀) (nextIdx a) (fun h => hna_not_Nv a₀ ha₀ (h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1seg⟩))
          have hadd_a := cycDist_add_of_le (nextIdx a₀) b₀ a (by omega)
          have hadd_ua := cycDist_add_of_le (nextIdx a₀) b₀ (nextIdx a) (by omega)
          have hadd_v2 := cycDist_add_of_le (nextIdx a₀) b₀ (nextIdx (nextIdx a)) (by omega)
          have hadd_a0 := cycDist_add_of_le (nextIdx a₀) b₀ a₀ (by omega)
          rcases hcond' with huia0 | ⟨huib0, huiaj0⟩
          · exact hoa7_splice_A C hmax hv hvb₀ hvaj₀ hcross huia0
              ⟨by omega, by omega, hda0_lt_u0, hdb_u0_lt_aj0.1, hdb_u0_lt_aj0.2.1, hdb_u0_lt_aj0.2.2⟩
          · exact hoa7_splice_B C hmax hv hva₀ hva hcross huib0 huiaj0
              ⟨by omega, by omega, by omega, hda0_lt_u0, hdb_u0_lt_aj0.1, hdb_u0_lt_aj0.2.1, hdb_u0_lt_aj0.2.2⟩
      · rw [if_neg h1seg]
        exact hmax_j0 (nextNbr Nv hNv2 a) (nextNbr_mem Nv hNv2 a) (by rw [hseg_prev_nextNbr a haN]; exact heq_aj)
  have hmiss_not_Np : ∀ a ∈ Good, miss a ∉ Nv.image nextIdx := by
    intro a haG hmem
    have haN : a ∈ Nv := (Finset.mem_filter.mp haG).1
    obtain ⟨c, hcN, hce⟩ := Finset.mem_image.mp hmem
    by_cases heq_aj : a = aj₀
    · dsimp only [miss] at hce; rw [if_pos heq_aj] at hce; exact hna_not_Nv c hcN (hce ▸ hb₀)
    · dsimp only [miss] at hce; rw [if_neg heq_aj] at hce
      by_cases h1seg : H.Adj v (C.f (nextIdx (nextIdx a)))
      · rw [if_pos h1seg] at hce
        exact hna_not_Nv c hcN (hce ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1seg⟩)
      · rw [if_neg h1seg] at hce
        have hsc : segStart Nv hne (nextIdx c) = c := segStart_nextIdx_of_mem hℓ Nv hne hcN (hna_not_Nv c hcN)
        have hsa : segStart Nv hne (prevIdx (nextNbr Nv hNv2 a)) = a := hseg_prev_nextNbr a haN
        have hca : c = a := by rw [← hsc, hce, hsa]
        subst hca
        have h2 : nextIdx (nextIdx c) = nextNbr Nv hNv2 c := by rw [hce, nextIdx_prevIdx hℓ]
        exact h1seg (h2 ▸ (Finset.mem_filter.mp (nextNbr_mem Nv hNv2 c)).2)
  have hmiss_inj : Set.InjOn miss Good := by
    intro a1 ha1 a2 ha2 heq
    have ha1N : a1 ∈ Nv := (Finset.mem_filter.mp ha1).1
    have ha2N : a2 ∈ Nv := (Finset.mem_filter.mp ha2).1
    have hcases : ∀ a ∈ Nv, miss a = nextNbr Nv hNv2 a ∨ (miss a = prevIdx (nextNbr Nv hNv2 a) ∧ miss a ∉ Nv) := fun a ha => by
      by_cases h1 : a = aj₀
      · left; dsimp only [miss]; rw [if_pos h1, h1, hnextNbr_aj0]
      · by_cases h2 : H.Adj v (C.f (nextIdx (nextIdx a)))
        · left; dsimp only [miss]; rw [if_neg h1, if_pos h2, hnextNbr_of_1seg a ha h2]
        · right; dsimp only [miss]; rw [if_neg h1, if_neg h2]
          exact ⟨rfl, hpa_not_Nv _ (nextNbr_mem Nv hNv2 a)⟩
    rcases hcases a1 ha1N with h1 | ⟨h1, h1n⟩ <;> rcases hcases a2 ha2N with h2 | ⟨h2, h2n⟩
    · exact hnextNbr_inj a1 ha1N a2 ha2N (h1.symm.trans (heq.trans h2))
    · exact absurd (heq ▸ h1 ▸ nextNbr_mem Nv hNv2 a1) h2n
    · exact absurd (heq.symm ▸ h2 ▸ nextNbr_mem Nv hNv2 a2) h1n
    · exact hnextNbr_inj a1 ha1N a2 ha2N (prevIdx_injective hℓ (h1.symm.trans (heq.trans h2)))
  let NonNbr := (Nv.image nextIdx) ∪ (Good.image miss)
  have hdisj_NN : Disjoint (Nv.image nextIdx) (Good.image miss) :=
    Finset.disjoint_right.mpr fun k hk => by
      obtain ⟨a, haG, rfl⟩ := Finset.mem_image.mp hk; exact hmiss_not_Np a haG
  have hNN_card : NonNbr.card = Nv.card + Good.card := by
    rw [Finset.card_union_of_disjoint hdisj_NN,
        Finset.card_image_of_injective _ (nextIdx_injective hℓ),
        Finset.card_image_of_injOn hmiss_inj]
  have hGood_Bad : Nv.card ≤ Good.card + BadS.card := by
    have hsub : Nv \ Good ⊆ BadS.image prevIdx := by
      intro a ha
      have haN : a ∈ Nv := (Finset.mem_sdiff.mp ha).1
      have haNotG : a ∉ Good := (Finset.mem_sdiff.mp ha).2
      have hfail : ¬ (a = aj₀ ∨ ¬ H.Adj v (C.f (nextIdx (nextIdx a))) ∨
          H.Adj (C.f (nextIdx a)) (C.f a₀) ∨ (H.Adj (C.f (nextIdx a)) (C.f b₀) ∧ H.Adj (C.f (nextIdx a)) (C.f aj₀))) :=
        fun h => haNotG (Finset.mem_filter.mpr ⟨haN, h⟩)
      push Not at hfail
      refine Finset.mem_image.mpr ⟨nextIdx a, ?_, prevIdx_nextIdx hℓ a⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hfail.2.2.1, fun ⟨h1, h2⟩ => hfail.2.2.2 h1 h2⟩
      · rw [prevIdx_nextIdx hℓ]; exact (Finset.mem_filter.mp haN).2
      · exact hfail.2.1
    have h1 : (Nv \ Good).card ≤ BadS.card :=
      (Finset.card_le_card hsub).trans Finset.card_image_le
    have h2 : (Nv \ Good).card + Good.card = Nv.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    omega
  let Nuj0_idx := Finset.univ.filter (fun k : Fin ℓ => H.Adj (C.f (nextIdx aj₀)) (C.f k))
  have hdeg_uj0 : H.degree (C.f (nextIdx aj₀)) = Nuj0_idx.card := by
    rw [← H.card_neighborFinset_eq_degree]
    have hbij : Nuj0_idx.image C.f = H.neighborFinset (C.f (nextIdx aj₀)) := by
      ext w
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, H.mem_neighborFinset, Nuj0_idx]
      constructor
      · rintro ⟨k, hk, rfl⟩; exact hk
      · intro hadj
        have hwC : w ∈ C.verts := by
          by_contra hw_not
          exact bmsv_lemma8_no_out_to_succ H C hmax hdom hsigma3 hv hdegv hw_not hvaj₀ hadj.symm
        obtain ⟨k, rfl⟩ := C.mem_verts.mp hwC
        exact ⟨k, hadj, rfl⟩
    rw [← hbij, Finset.card_image_of_injective _ C.inj]
  have hdisj_deg : Disjoint Nuj0_idx NonNbr := by
    refine Finset.disjoint_left.mpr fun k hkN hkNN => ?_
    have hadj : H.Adj (C.f (nextIdx aj₀)) (C.f k) := (Finset.mem_filter.mp hkN).2
    rcases Finset.mem_union.mp hkNN with hNp | hM
    · obtain ⟨a, haN, rfl⟩ := Finset.mem_image.mp hNp
      exact hL3 _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨aj₀, haj₀_mem, rfl⟩)) _
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, haN, rfl⟩)) hadj
    · obtain ⟨a, haG, rfl⟩ := Finset.mem_image.mp hM
      exact hmiss_nonadj a haG hadj
  have hle_ℓ : Nuj0_idx.card + NonNbr.card ≤ ℓ := by
    rw [← Finset.card_union_of_disjoint hdisj_deg]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin ℓ)
  omega

end WOWII190
