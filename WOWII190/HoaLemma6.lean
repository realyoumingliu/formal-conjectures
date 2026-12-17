import WOWII190.HoaLemma5

namespace WOWII190

open SimpleGraph Finset Classical

variable {W : Type*} [Fintype W] [DecidableEq W]

/-! ## Hoa (1998) Lemma 6 (`HoaLemma6.lean`, 0 sorry)
If every segment of `(C, v)` has length `≤ 3` (i.e., `∀ p ∈ T_C, prevIdx p ∈ Nv⁺ ∧ nextIdx p ∈ Nv⁻`),
then `ℑ ≠ ∅`: there exist `a, b ∈ Nv` with `segStart Nv (nextIdx a) ≠ segStart Nv (prevIdx b)` and
`H.Adj (C.f (nextIdx a)) (C.f (prevIdx b))`!
-/

omit [Fintype W] in
/-- **Hoa Lemma 6 Splice Case 1**:
`p` is the middle of an intact 3-segment (`a = prevIdx (prevIdx p)`, `u_i = prevIdx p`, `w_i = nextIdx p`,
`u_i ~ w_i`), `b ∈ Nv` (`b ∉ {a, u_i, p, w_i}`), and `p ~ nextIdx b`: produces a cycle of length `ℓ + 1`! -/
lemma hoa6_splice_case1 {H : SimpleGraph W} {ℓ : ℕ}
    (C : CycleVec H ℓ) (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    {v : W} (hv : v ∉ C.verts) {p b : Fin ℓ}
    (hva : H.Adj v (C.f (prevIdx (prevIdx p)))) (hvb : H.Adj v (C.f b))
    (huw : H.Adj (C.f (prevIdx p)) (C.f (nextIdx p)))
    (hpq : H.Adj (C.f p) (C.f (nextIdx b)))
    (hb_ne_a : b ≠ prevIdx (prevIdx p)) (hb_ne_u : b ≠ prevIdx p)
    (hb_ne_p : b ≠ p) (hb_ne_w : b ≠ nextIdx p) : False := by
  have hℓ := C.hm
  let u := prevIdx p
  let a := prevIdx u
  let w := nextIdx p
  let uj := nextIdx b
  have h5 : 5 ≤ ℓ := by
    by_contra hlt
    have hfin : ({a, u, p, w, b} : Finset (Fin ℓ)).card ≤ ℓ := by
      calc ({a, u, p, w, b} : Finset (Fin ℓ)).card ≤ (Finset.univ : Finset (Fin ℓ)).card := Finset.card_le_univ _
        _ = ℓ := Fintype.card_fin ℓ
    have hpu : u ≠ p := prevIdx_ne_self hℓ p
    have hpw : p ≠ w := (nextIdx_ne_self hℓ p).symm
    have huw_ne : u ≠ w := prevIdx_ne_nextIdx hℓ p
    have hau : a ≠ u := prevIdx_ne_self hℓ u
    have hap : a ≠ p := fun h => huw_ne (by rw [← nextIdx_prevIdx hℓ u]; exact congrArg nextIdx h)
    have haw : a ≠ w := fun h => by
      have h3 : ℓ = 3 := by
        have hda : cycDist u p = 1 := by
          have := cycDist_nextIdx_right hℓ u u (nextIdx_ne_self hℓ u); rwa [cycDist_self, nextIdx_prevIdx hℓ] at this
        have hdw : cycDist u w = 2 := by
          have h1 := cycDist_nextIdx_right hℓ u p huw_ne.symm
          change cycDist u w = cycDist u p + 1 at h1; omega
        have hda2 : cycDist u a = ℓ - 1 := by
          have h1 : cycDist a u = 1 := by
            have := cycDist_nextIdx_right hℓ a a (nextIdx_ne_self hℓ a); rwa [cycDist_self, nextIdx_prevIdx hℓ] at this
          have := cycDist_add_symm a u hau; omega
        have : cycDist u a = cycDist u w := congrArg (cycDist u) h
        omega
      have hsub : ({u, p, w} : Finset (Fin ℓ)) = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_insert_of_notMem (by simp [hpu, huw_ne]),
            Finset.card_insert_of_notMem (by simp [hpw]), Finset.card_singleton, Fintype.card_fin]; omega
      have hb_in : b ∈ ({u, p, w} : Finset (Fin ℓ)) := hsub ▸ Finset.mem_univ b
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb_in
      rcases hb_in with rfl | rfl | rfl
      · exact hb_ne_u rfl
      · exact hb_ne_p rfl
      · exact hb_ne_w rfl
    have hc5 : ({a, u, p, w, b} : Finset (Fin ℓ)).card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; push Not; exact ⟨hau, hap, haw, hb_ne_a.symm⟩),
          Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; push Not; exact ⟨hpu, huw_ne, hb_ne_u.symm⟩),
          Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; push Not; exact ⟨hpw, hb_ne_p.symm⟩),
          Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact hb_ne_w.symm), Finset.card_singleton]
    omega
  have hd_b : cycDist uj b = ℓ - 1 := by
    have h1 : cycDist b uj = 1 := by
      have := cycDist_nextIdx_right hℓ b b (nextIdx_ne_self hℓ b); rwa [cycDist_self] at this
    have := cycDist_add_symm b uj (nextIdx_ne_self hℓ b).symm; omega
  have hu_ne_uj : u ≠ uj := fun h => hb_ne_a (nextIdx_injective hℓ (by rw [nextIdx_prevIdx hℓ]; exact h.symm))
  have hp_ne_uj : p ≠ uj := fun h => hb_ne_u (nextIdx_injective hℓ (by rw [nextIdx_prevIdx hℓ]; exact h.symm))
  have hw_ne_uj : w ≠ uj := fun h => hb_ne_p (nextIdx_injective hℓ h.symm)
  have hd_u : cycDist uj u = cycDist uj a + 1 := by
    have := cycDist_nextIdx_right hℓ uj a (by rw [nextIdx_prevIdx hℓ]; exact hu_ne_uj)
    rwa [nextIdx_prevIdx hℓ] at this
  have hd_p : cycDist uj p = cycDist uj u + 1 := by
    have := cycDist_nextIdx_right hℓ uj u (by rw [nextIdx_prevIdx hℓ]; exact hp_ne_uj)
    rwa [nextIdx_prevIdx hℓ] at this
  have hd_w : cycDist uj w = cycDist uj p + 1 := cycDist_nextIdx_right hℓ uj p hw_ne_uj
  have hlt_w := cycDist_lt (by omega : 0 < ℓ) uj w
  have hw_le_b : cycDist uj w ≤ cycDist uj b := by omega
  let p1 := arcRev C b w
  let p2 := arcFwd C uj a
  let L : List W := [v] ++ p1 ++ [C.f u] ++ [C.f p] ++ p2
  have hne1 : p1 ≠ [] := by intro h; have := congrArg List.length h; simp [p1, arcRev_length] at this
  have hne2 : p2 ≠ [] := by intro h; have := congrArg List.length h; simp [p2, arcFwd_length] at this
  have ht1 := cycDist_add_of_le uj w b hw_le_b
  have hlenL : L.length = ℓ + 1 := by
    simp only [L, p1, p2, List.length_append, List.length_singleton, arcRev_length, arcFwd_length]; omega
  have hneL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL
  have hnodupL : L.Nodup := by
    have heq : L = ([[v], p1, [C.f u], [C.f p], p2]).flatten := by simp [L, List.append_assoc]
    rw [heq]
    apply nodup_concat_of_pairwise_disj
    · intro B hB; simp at hB
      rcases hB with rfl | rfl | rfl | rfl | rfl
      · exact List.nodup_singleton v
      · exact arcRev_nodup C _ _
      · exact List.nodup_singleton _
      · exact List.nodup_singleton _
      · exact arcFwd_nodup C _ _
    · have hi1 := arcRev_in_interval C (base := uj) hw_le_b
      have hiu := singleton_in_interval C (base := uj) (k := u)
      have hip := singleton_in_interval C (base := uj) (k := p)
      have hi2 := arcFwd_in_interval C (base := uj) (p := uj) (q := a) (by rw [cycDist_self]; exact Nat.zero_le _)
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true]
      exact ⟨⟨not_mem_of_in_interval C hv hi1, not_mem_of_in_interval C hv hiu,
              not_mem_of_in_interval C hv hip, not_mem_of_in_interval C hv hi2⟩,
             ⟨disj_of_cycDist_intervals C hi1 hiu (by omega), disj_of_cycDist_intervals C hi1 hip (by omega),
              disj_of_cycDist_intervals C hi1 hi2 (by omega)⟩,
             ⟨disj_of_cycDist_intervals C hiu hip (by omega), disj_of_cycDist_intervals C hiu hi2 (by omega)⟩,
             disj_of_cycDist_intervals C hip hi2 (by omega), fun _ h => False.elim h⟩
  have hc1 : ([v] ++ p1).IsChain H.Adj :=
    isChain_append_of_adj (List.isChain_singleton v) (arcRev_isChain C _ _)
      (List.cons_ne_nil _ _) hne1 (by simp [p1, arcRev_head]; exact hvb)
  have hc2 : ([v] ++ p1 ++ [C.f u]).IsChain H.Adj :=
    isChain_append_of_adj hc1 (List.isChain_singleton _)
      (by simp) (List.cons_ne_nil _ _) (by rw [List.getLast_append_of_ne_nil _ hne1]; simp [p1, arcRev_getLast]; exact huw.symm)
  have hc3 : ([v] ++ p1 ++ [C.f u] ++ [C.f p]).IsChain H.Adj :=
    isChain_append_of_adj hc2 (List.isChain_singleton _)
      (by simp) (List.cons_ne_nil _ _) (by rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; simp; exact C.adj_prev p)
  have hcL : L.IsChain H.Adj :=
    isChain_append_of_adj hc3 (arcFwd_isChain C _ _)
      (by simp) hne2 (by rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; simp [p2, arcFwd_head]; exact hpq)
  have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
    have hlast : L.getLast hneL = C.f a := by
      dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hne2]; exact arcFwd_getLast C _ _
    have hhead : L.head hneL = v := by dsimp only [L]; simp
    rw [hlast, hhead]; exact hva.symm
  have hC' := CycleVec.ofList L (by omega) hnodupL hcL hwrapL
  rw [hlenL] at hC'
  exact (hmax (ℓ + 1) (by omega)).false hC'

omit [Fintype W] in
/-- **Hoa Lemma 6 Splice Case 2 (unified for direct edge `p ~ q` AND 2-path `p ~ w₀ ~ q`)**:
`p` and `q` are middle vertices of two DIFFERENT intact 3-segments (`u_i ~ w_i` and `u_j ~ w_j`),
connected by either a direct edge or a 2-path through `w₀ ∉ C.verts, w₀ ≠ v`. -/
lemma hoa6_splice_case2 {H : SimpleGraph W} {ℓ : ℕ}
    (C : CycleVec H ℓ) (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    {v : W} (hv : v ∉ C.verts) {p q : Fin ℓ}
    (hva : H.Adj v (C.f (prevIdx (prevIdx p)))) (hvb : H.Adj v (C.f (prevIdx (prevIdx q))))
    (huwi : H.Adj (C.f (prevIdx p)) (C.f (nextIdx p)))
    (huwj : H.Adj (C.f (prevIdx q)) (C.f (nextIdx q)))
    (hord : cycDist (nextIdx q) (prevIdx (prevIdx p)) < cycDist (nextIdx q) (prevIdx p) ∧
            cycDist (nextIdx q) (prevIdx p) < cycDist (nextIdx q) p ∧
            cycDist (nextIdx q) p < cycDist (nextIdx q) (nextIdx p) ∧
            cycDist (nextIdx q) (nextIdx p) ≤ cycDist (nextIdx q) (prevIdx (prevIdx q)) ∧
            cycDist (nextIdx q) (prevIdx (prevIdx q)) < cycDist (nextIdx q) (prevIdx q) ∧
            cycDist (nextIdx q) (prevIdx q) < cycDist (nextIdx q) q)
    (hconn : H.Adj (C.f p) (C.f q) ∨ ∃ w₀ : W, w₀ ∉ C.verts ∧ w₀ ≠ v ∧ H.Adj (C.f p) w₀ ∧ H.Adj w₀ (C.f q)) :
    False := by
  have hℓ := C.hm
  have hd_self : cycDist (nextIdx q) (nextIdx q) = 0 := cycDist_self (nextIdx q)
  have hd_q : cycDist (nextIdx q) q = ℓ - 1 := by
    have h1 : cycDist q (nextIdx q) = 1 := by
      have := cycDist_nextIdx_right hℓ q q (nextIdx_ne_self hℓ q); rwa [cycDist_self] at this
    have := cycDist_add_symm q (nextIdx q) (nextIdx_ne_self hℓ q).symm; omega
  have hs_uj : cycDist (nextIdx q) q = cycDist (nextIdx q) (prevIdx q) + 1 := by
    have := cycDist_nextIdx_right hℓ (nextIdx q) (prevIdx q) (by rw [nextIdx_prevIdx hℓ]; exact (nextIdx_ne_self hℓ q).symm)
    rwa [nextIdx_prevIdx hℓ] at this
  have hs_b : cycDist (nextIdx q) (prevIdx q) = cycDist (nextIdx q) (prevIdx (prevIdx q)) + 1 := by
    have := cycDist_nextIdx_right hℓ (nextIdx q) (prevIdx (prevIdx q)) (by rw [nextIdx_prevIdx hℓ]; exact prevIdx_ne_nextIdx hℓ q)
    rwa [nextIdx_prevIdx hℓ] at this
  have hs_ui : cycDist (nextIdx q) (prevIdx p) = cycDist (nextIdx q) (prevIdx (prevIdx p)) + 1 := by
    have := cycDist_nextIdx_right hℓ (nextIdx q) (prevIdx (prevIdx p)) (by
      rw [nextIdx_prevIdx hℓ]; intro h; rw [h, cycDist_self] at hord; omega)
    rwa [nextIdx_prevIdx hℓ] at this
  have hs_p : cycDist (nextIdx q) p = cycDist (nextIdx q) (prevIdx p) + 1 := by
    have := cycDist_nextIdx_right hℓ (nextIdx q) (prevIdx p) (by
      rw [nextIdx_prevIdx hℓ]; intro h; rw [h, cycDist_self] at hord; omega)
    rwa [nextIdx_prevIdx hℓ] at this
  have hs_wi : cycDist (nextIdx q) (nextIdx p) = cycDist (nextIdx q) p + 1 :=
    cycDist_nextIdx_right hℓ (nextIdx q) p (fun h => by rw [h, cycDist_self] at hord; omega)
  let p1 := arcRev C (prevIdx (prevIdx q)) (nextIdx p)
  let p2 := arcFwd C (nextIdx q) (prevIdx (prevIdx p))
  have hne1 : p1 ≠ [] := by intro h; have := congrArg List.length h; simp [p1, arcRev_length] at this
  have hne2 : p2 ≠ [] := by intro h; have := congrArg List.length h; simp [p2, arcFwd_length] at this
  have ht1 := cycDist_add_of_le (nextIdx q) (nextIdx p) (prevIdx (prevIdx q)) hord.2.2.2.1
  have hi1 := arcRev_in_interval C (base := nextIdx q) hord.2.2.2.1
  have hiui := singleton_in_interval C (base := nextIdx q) (k := prevIdx p)
  have hip := singleton_in_interval C (base := nextIdx q) (k := p)
  have hiq := singleton_in_interval C (base := nextIdx q) (k := q)
  have hiuj := singleton_in_interval C (base := nextIdx q) (k := prevIdx q)
  have hi2 := arcFwd_in_interval C (base := nextIdx q) (p := nextIdx q) (q := prevIdx (prevIdx p)) (by rw [cycDist_self]; exact Nat.zero_le _)
  rcases hconn with hpq | ⟨w₀, hw₀_not, hw₀_ne_v, hpw₀, hw₀q⟩
  · let L : List W := [v] ++ p1 ++ [C.f (prevIdx p)] ++ [C.f p] ++ [C.f q] ++ [C.f (prevIdx q)] ++ p2
    have hlenL : L.length = ℓ + 1 := by
      simp only [L, p1, p2, List.length_append, List.length_singleton, arcRev_length, arcFwd_length]; omega
    have hneL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL
    have hnodupL : L.Nodup :=
      nodup_7blocks C hv (base := nextIdx q)
        (arcRev_nodup C _ _) (List.nodup_singleton _) (List.nodup_singleton _)
        (List.nodup_singleton _) (List.nodup_singleton _) (arcFwd_nodup C _ _)
        hi1 hiui hip hiq hiuj hi2
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hc1 : ([v] ++ p1).IsChain H.Adj :=
      isChain_append_of_adj (List.isChain_singleton v) (arcRev_isChain C _ _)
        (List.cons_ne_nil _ _) hne1 (by simp [p1, arcRev_head]; exact hvb)
    have hc2 : ([v] ++ p1 ++ [C.f (prevIdx p)]).IsChain H.Adj :=
      isChain_append_of_adj hc1 (List.isChain_singleton _)
        (by simp) (List.cons_ne_nil _ _) (by rw [List.getLast_append_of_ne_nil _ hne1]; simp [p1, arcRev_getLast]; exact huwi.symm)
    have hc3 : ([v] ++ p1 ++ [C.f (prevIdx p)] ++ [C.f p]).IsChain H.Adj :=
      isChain_append_of_adj hc2 (List.isChain_singleton _)
        (by simp) (List.cons_ne_nil _ _) (by rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; simp; exact C.adj_prev p)
    have hc4 : ([v] ++ p1 ++ [C.f (prevIdx p)] ++ [C.f p] ++ [C.f q]).IsChain H.Adj :=
      isChain_append_of_adj hc3 (List.isChain_singleton _)
        (by simp) (List.cons_ne_nil _ _) (by rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; simp; exact hpq)
    have hc5 : ([v] ++ p1 ++ [C.f (prevIdx p)] ++ [C.f p] ++ [C.f q] ++ [C.f (prevIdx q)]).IsChain H.Adj :=
      isChain_append_of_adj hc4 (List.isChain_singleton _)
        (by simp) (List.cons_ne_nil _ _) (by rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; simp; exact (C.adj_prev q).symm)
    have hcL : L.IsChain H.Adj :=
      isChain_append_of_adj hc5 (arcFwd_isChain C _ _)
        (by simp) hne2 (by rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; simp [p2, arcFwd_head]; exact huwj)
    have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
      have hlast : L.getLast hneL = C.f (prevIdx (prevIdx p)) := by
        dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hne2]; exact arcFwd_getLast C _ _
      have hhead : L.head hneL = v := by dsimp only [L]; simp
      rw [hlast, hhead]; exact hva.symm
    have hC' := CycleVec.ofList L (by omega) hnodupL hcL hwrapL
    rw [hlenL] at hC'
    exact (hmax (ℓ + 1) (by omega)).false hC'
  · let L0 : List W := [v] ++ p1 ++ [C.f (prevIdx p)] ++ [C.f p] ++ [C.f q] ++ [C.f (prevIdx q)] ++ p2
    have hnodup0 : L0.Nodup :=
      nodup_7blocks C hv (base := nextIdx q)
        (arcRev_nodup C _ _) (List.nodup_singleton _) (List.nodup_singleton _)
        (List.nodup_singleton _) (List.nodup_singleton _) (arcFwd_nodup C _ _)
        hi1 hiui hip hiq hiuj hi2
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    let L : List W := [v] ++ p1 ++ [C.f (prevIdx p)] ++ [C.f p] ++ [w₀] ++ [C.f q] ++ [C.f (prevIdx q)] ++ p2
    have hlenL : L.length = ℓ + 2 := by
      simp only [L, p1, p2, List.length_append, List.length_singleton, arcRev_length, arcFwd_length]; omega
    have hneL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL
    have hw₀_not_L0 : w₀ ∉ L0 := by
      intro hm; simp only [L0, List.mem_append, List.mem_singleton] at hm
      rcases hm with (((((rfl | h1) | rfl) | rfl) | rfl) | rfl) | h2
      · exact hw₀_ne_v rfl
      · obtain ⟨k, hk, _, _⟩ := hi1 w₀ h1; exact hw₀_not (C.mem_verts.mpr ⟨k, hk⟩)
      · exact hw₀_not (C.mem_verts.mpr ⟨prevIdx p, rfl⟩)
      · exact hw₀_not (C.mem_verts.mpr ⟨p, rfl⟩)
      · exact hw₀_not (C.mem_verts.mpr ⟨q, rfl⟩)
      · exact hw₀_not (C.mem_verts.mpr ⟨prevIdx q, rfl⟩)
      · obtain ⟨k, hk, _, _⟩ := hi2 w₀ h2; exact hw₀_not (C.mem_verts.mpr ⟨k, hk⟩)
    have hnodupL : L.Nodup := by
      have hperm : L.Perm (w₀ :: L0) := by
        have h1 : ([v] ++ p1 ++ [C.f (prevIdx p)] ++ [C.f p] ++ (w₀ :: ([C.f q] ++ [C.f (prevIdx q)] ++ p2))).Perm
            (w₀ :: (([v] ++ p1 ++ [C.f (prevIdx p)] ++ [C.f p]) ++ ([C.f q] ++ [C.f (prevIdx q)] ++ p2))) :=
          List.perm_middle
        simpa [L, L0, List.append_assoc] using h1
      exact hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hw₀_not_L0, hnodup0⟩)
    have hc1 : ([v] ++ p1).IsChain H.Adj :=
      isChain_append_of_adj (List.isChain_singleton v) (arcRev_isChain C _ _)
        (List.cons_ne_nil _ _) hne1 (by simp [p1, arcRev_head]; exact hvb)
    have hc2 : ([v] ++ p1 ++ [C.f (prevIdx p)]).IsChain H.Adj :=
      isChain_append_of_adj hc1 (List.isChain_singleton _)
        (by simp) (List.cons_ne_nil _ _) (by rw [List.getLast_append_of_ne_nil _ hne1]; simp [p1, arcRev_getLast]; exact huwi.symm)
    have hc3 : ([v] ++ p1 ++ [C.f (prevIdx p)] ++ [C.f p]).IsChain H.Adj :=
      isChain_append_of_adj hc2 (List.isChain_singleton _)
        (by simp) (List.cons_ne_nil _ _) (by rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; simp; exact C.adj_prev p)
    have hc4 : ([v] ++ p1 ++ [C.f (prevIdx p)] ++ [C.f p] ++ [w₀]).IsChain H.Adj :=
      isChain_append_of_adj hc3 (List.isChain_singleton _)
        (by simp) (List.cons_ne_nil _ _) (by rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; simp; exact hpw₀)
    have hc5 : ([v] ++ p1 ++ [C.f (prevIdx p)] ++ [C.f p] ++ [w₀] ++ [C.f q]).IsChain H.Adj :=
      isChain_append_of_adj hc4 (List.isChain_singleton _)
        (by simp) (List.cons_ne_nil _ _) (by rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; simp; exact hw₀q)
    have hc6 : ([v] ++ p1 ++ [C.f (prevIdx p)] ++ [C.f p] ++ [w₀] ++ [C.f q] ++ [C.f (prevIdx q)]).IsChain H.Adj :=
      isChain_append_of_adj hc5 (List.isChain_singleton _)
        (by simp) (List.cons_ne_nil _ _) (by rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; simp; exact (C.adj_prev q).symm)
    have hcL : L.IsChain H.Adj :=
      isChain_append_of_adj hc6 (arcFwd_isChain C _ _)
        (by simp) hne2 (by rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; simp [p2, arcFwd_head]; exact huwj)
    have hwrapL : H.Adj (L.getLast hneL) (L.head hneL) := by
      have hlast : L.getLast hneL = C.f (prevIdx (prevIdx p)) := by
        dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hne2]; exact arcFwd_getLast C _ _
      have hhead : L.head hneL = v := by dsimp only [L]; simp
      rw [hlast, hhead]; exact hva.symm
    have hC' := CycleVec.ofList L (by omega) hnodupL hcL hwrapL
    rw [hlenL] at hC'
    exact (hmax (ℓ + 2) (by omega)).false hC'

/-- **Hoa (1998) Lemma 6 (Full 0-Sorry Theorem)**:
If every segment of `(C, v)` has length `≤ 3`, then **`ℑ ≠ ∅`**: there exist `a, b ∈ Nv` such that
`nextIdx a` and `prevIdx b` lie in different segments and `H.Adj (C.f (nextIdx a)) (C.f (prevIdx b))`! -/
theorem hoa_lemma6_exists_cross_edge (H : SimpleGraph W) [DecidableRel H.Adj]
    (htough : IsOneTough H)
    {ℓ : ℕ} (C : CycleVec H ℓ) (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    (hdom : ∀ x ∉ C.verts, ∀ y ∉ C.verts, ¬ H.Adj x y)
    (hsigma3 : ∀ x y z : W, x ≠ y → x ≠ z → y ≠ z →
      ¬ H.Adj x y → ¬ H.Adj x z → ¬ H.Adj y z →
      Fintype.card W ≤ H.degree x + H.degree y + H.degree z)
    {v : W} (hv : v ∉ C.verts) (hdegv : 2 ≤ H.degree v)
    (hle3 : ∀ p : Fin ℓ,
      p ∉ (Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a))) ∪
          (Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a))).image nextIdx ∪
          (Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a))).image prevIdx →
      H.Adj v (C.f (prevIdx (prevIdx p))) ∧ H.Adj v (C.f (nextIdx (nextIdx p)))) :
    let Nv := Finset.univ.filter (fun a : Fin ℓ => H.Adj v (C.f a))
    ∃ hne : Nv.Nonempty, ∃ a ∈ Nv, ∃ b ∈ Nv,
      segStart Nv hne (nextIdx a) ≠ segStart Nv hne (prevIdx b) ∧
      H.Adj (C.f (nextIdx a)) (C.f (prevIdx b)) := by
  intro Nv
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
  have hNv_ne : Nv.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨hNv_ne, ?_⟩
  by_contra hno_cross
  push Not at hno_cross
  let T_C := Finset.univ \ (Nv ∪ Nv.image nextIdx ∪ Nv.image prevIdx)
  let B3 := T_C.filter (fun p : Fin ℓ => ¬ H.Adj (C.f (prevIdx p)) (C.f (nextIdx p)))
  let Q_idx := Nv ∪ B3
  let Q : Finset W := Q_idx.image C.f
  have hQ_card : Q.card = Q_idx.card := Finset.card_image_of_injective _ C.inj
  have hQ_ne : Q.Nonempty := (hNv_ne.mono Finset.subset_union_left).image C.f
  have hL4_next := hoa_lemma4_indep H C hmax hdom hsigma3 hv hdegv
  have hL4_prev := hoa_lemma4_indep_prev H C hmax hdom hsigma3 hv hdegv
  have eQ : Q_idx ≃ Fin Q.card := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hQ_card])
  let colorIdx : Fin ℓ → Fin (Q.card + 1) := fun k =>
    if hpk : prevIdx k ∈ B3 then
      (eQ ⟨prevIdx k, Finset.mem_union_right _ hpk⟩).succ
    else
      (eQ ⟨segStart Nv hNv_ne k, Finset.mem_union_left _ (segStart_mem Nv hNv_ne k)⟩).succ
  let f : {w : W // w ∉ Q} → Fin (Q.card + 1) := fun x =>
    if hxC : x.1 ∈ C.verts then
      colorIdx (Classical.choose (C.mem_verts.mp hxC))
    else if hex : ∃ k : Fin ℓ, k ∉ Q_idx ∧ H.Adj x.1 (C.f k) then
      colorIdx (Classical.choose hex)
    else 0
  have hna_not_Nv : ∀ a ∈ Nv, nextIdx a ∉ Nv := fun a ha h =>
    max_cycle_no_consec_nbr C hmax hv a (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp h).2
  have hB3_sub_TC : B3 ⊆ T_C := Finset.filter_subset _ _
  have hTC_not_Nv : ∀ p ∈ T_C, p ∉ Nv := fun p hp hN =>
    (Finset.mem_sdiff.mp hp).2 (Finset.mem_union_left _ (Finset.mem_union_left _ hN))
  have hTC_not_Np : ∀ p ∈ T_C, p ∉ Nv.image nextIdx := fun p hp hP =>
    (Finset.mem_sdiff.mp hp).2 (Finset.mem_union_left _ (Finset.mem_union_right _ hP))
  have hTC_not_Nm : ∀ p ∈ T_C, p ∉ Nv.image prevIdx := fun p hp hM =>
    (Finset.mem_sdiff.mp hp).2 (Finset.mem_union_right _ hM)
  have hTC_ends : ∀ p ∈ T_C, prevIdx (prevIdx p) ∈ Nv ∧ nextIdx (nextIdx p) ∈ Nv := fun p hp => by
    have h := hle3 p (Finset.mem_sdiff.mp hp).2
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩⟩
  have hseg_of_TC : ∀ p ∈ T_C, segStart Nv hNv_ne p = prevIdx (prevIdx p) := fun p hpT => by
    have ha_mem : prevIdx (prevIdx p) ∈ Nv := (hTC_ends p hpT).1
    have hpp_not : prevIdx p ∉ Nv := fun hN => hTC_not_Np p hpT (Finset.mem_image.mpr ⟨prevIdx p, hN, nextIdx_prevIdx hℓ p⟩)
    have h1 := segStart_nextIdx_of_mem hℓ Nv hNv_ne ha_mem (by rw [nextIdx_prevIdx hℓ]; exact hpp_not)
    rw [nextIdx_prevIdx hℓ] at h1
    rw [← segStart_prevIdx_of_not_mem hℓ Nv hNv_ne (hTC_not_Nv p hpT), h1]
  have hsurj : Function.Surjective f := fun c => by
    refine Fin.cases ?_ ?_ c
    · have hv_not_Q : v ∉ Q := fun hvQ => by
        obtain ⟨k, _, heq⟩ := Finset.mem_image.mp hvQ
        exact hv (heq ▸ C.mem_verts.mpr ⟨k, rfl⟩)
      refine ⟨⟨v, hv_not_Q⟩, ?_⟩
      dsimp only [f]; rw [dif_neg hv, dif_neg]
      rintro ⟨k, hkQ, hvk⟩
      exact hkQ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvk⟩))
    · intro r
      let q0 := (eQ.symm r).1
      have hq0 : q0 ∈ Q_idx := (eQ.symm r).2
      rcases Finset.mem_union.mp hq0 with ha | hp
      · have hna_not_Qidx : nextIdx q0 ∉ Q_idx := fun h => by
          rcases Finset.mem_union.mp h with hN | hB
          · exact hna_not_Nv q0 ha hN
          · exact hTC_not_Np _ (hB3_sub_TC hB) (Finset.mem_image.mpr ⟨q0, ha, rfl⟩)
        have hna_not_Q : C.f (nextIdx q0) ∉ Q := fun hQ => by
          obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp hQ; exact hna_not_Qidx (C.inj heq ▸ hk)
        refine ⟨⟨C.f (nextIdx q0), hna_not_Q⟩, ?_⟩
        have hmemC : C.f (nextIdx q0) ∈ C.verts := C.mem_verts.mpr ⟨nextIdx q0, rfl⟩
        dsimp only [f]; rw [dif_pos hmemC]
        have hk : Classical.choose (C.mem_verts.mp hmemC) = nextIdx q0 :=
          C.inj (Classical.choose_spec (C.mem_verts.mp hmemC))
        rw [hk]; dsimp only [colorIdx]
        have hp_not_B3 : prevIdx (nextIdx q0) ∉ B3 := fun hB => by
          rw [prevIdx_nextIdx hℓ] at hB; exact hTC_not_Nv q0 (hB3_sub_TC hB) ha
        rw [dif_neg hp_not_B3]
        have hseg : segStart Nv hNv_ne (nextIdx q0) = q0 :=
          segStart_nextIdx_of_mem hℓ Nv hNv_ne ha (hna_not_Nv q0 ha)
        apply congrArg Fin.succ
        calc eQ ⟨segStart Nv hNv_ne (nextIdx q0), _⟩ = eQ (eQ.symm r) := congrArg eQ (Subtype.ext hseg)
          _ = r := eQ.apply_symm_apply r
      · have hnp_in_Nm : nextIdx q0 ∈ Nv.image prevIdx :=
          Finset.mem_image.mpr ⟨nextIdx (nextIdx q0), (hTC_ends q0 (hB3_sub_TC hp)).2, prevIdx_nextIdx hℓ _⟩
        have hnp_not_Nv : nextIdx q0 ∉ Nv := fun hN =>
          max_cycle_no_consec_nbr C hmax hv (nextIdx q0) (Finset.mem_filter.mp hN).2
            (Finset.mem_filter.mp (hTC_ends q0 (hB3_sub_TC hp)).2).2
        have hnp_not_Qidx : nextIdx q0 ∉ Q_idx := fun h => by
          rcases Finset.mem_union.mp h with hN | hB
          · exact hnp_not_Nv hN
          · exact hTC_not_Nm _ (hB3_sub_TC hB) hnp_in_Nm
        have hnp_not_Q : C.f (nextIdx q0) ∉ Q := fun hQ => by
          obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp hQ; exact hnp_not_Qidx (C.inj heq ▸ hk)
        refine ⟨⟨C.f (nextIdx q0), hnp_not_Q⟩, ?_⟩
        have hmemC : C.f (nextIdx q0) ∈ C.verts := C.mem_verts.mpr ⟨nextIdx q0, rfl⟩
        dsimp only [f]; rw [dif_pos hmemC]
        have hk : Classical.choose (C.mem_verts.mp hmemC) = nextIdx q0 :=
          C.inj (Classical.choose_spec (C.mem_verts.mp hmemC))
        rw [hk]; dsimp only [colorIdx]
        have hp_in_B3 : prevIdx (nextIdx q0) ∈ B3 := by rw [prevIdx_nextIdx hℓ]; exact hp
        rw [dif_pos hp_in_B3]
        apply congrArg Fin.succ
        calc eQ ⟨prevIdx (nextIdx q0), _⟩ = eQ (eQ.symm r) := congrArg eQ (Subtype.ext (prevIdx_nextIdx hℓ q0))
          _ = r := eQ.apply_symm_apply r
  obtain ⟨x, y, hxy, hfne⟩ := htough Q hQ_ne f hsurj
  have hno_33 : ∀ p q : Fin ℓ, p ∈ T_C → q ∈ T_C → p ∉ B3 → q ∉ B3 →
      segStart Nv hNv_ne p ≠ segStart Nv hNv_ne q →
      ¬ (H.Adj (C.f p) (C.f q) ∨ ∃ w₀ : W, w₀ ∉ C.verts ∧ w₀ ≠ v ∧ H.Adj (C.f p) w₀ ∧ H.Adj w₀ (C.f q)) := by
    intro p q hpT hqT hpB hqB hseg_pq hconn
    have huwi : H.Adj (C.f (prevIdx p)) (C.f (nextIdx p)) := by
      by_contra hn; exact hpB (Finset.mem_filter.mpr ⟨hpT, hn⟩)
    have huwj : H.Adj (C.f (prevIdx q)) (C.f (nextIdx q)) := by
      by_contra hn; exact hqB (Finset.mem_filter.mpr ⟨hqT, hn⟩)
    have ha_mem : prevIdx (prevIdx p) ∈ Nv := (hTC_ends p hpT).1
    have hb_mem : prevIdx (prevIdx q) ∈ Nv := (hTC_ends q hqT).1
    have hp_not_Nv : p ∉ Nv := hTC_not_Nv p hpT
    have hq_not_Nv : q ∉ Nv := hTC_not_Nv q hqT
    have hwp_not_Nv : nextIdx p ∉ Nv := fun hN => hTC_not_Nm p hpT (Finset.mem_image.mpr ⟨nextIdx p, hN, prevIdx_nextIdx hℓ p⟩)
    have hwq_not_Nv : nextIdx q ∉ Nv := fun hN => hTC_not_Nm q hqT (Finset.mem_image.mpr ⟨nextIdx q, hN, prevIdx_nextIdx hℓ q⟩)
    have hseg_p : segStart Nv hNv_ne p = prevIdx (prevIdx p) := hseg_of_TC p hpT
    have hseg_q : segStart Nv hNv_ne q = prevIdx (prevIdx q) := hseg_of_TC q hqT
    have hab : prevIdx (prevIdx p) ≠ prevIdx (prevIdx q) := by rw [← hseg_p, ← hseg_q]; exact hseg_pq
    have hseg_ui : segStart Nv hNv_ne (prevIdx p) = prevIdx (prevIdx p) := by
      rw [segStart_prevIdx_of_not_mem hℓ Nv hNv_ne hp_not_Nv]; exact hseg_p
    have hseg_wi : segStart Nv hNv_ne (nextIdx p) = prevIdx (prevIdx p) := by
      rw [segStart_nextIdx_of_not_mem hℓ Nv hNv_ne hwp_not_Nv]; exact hseg_p
    have hseg_uj : segStart Nv hNv_ne (prevIdx q) = prevIdx (prevIdx q) := by
      rw [segStart_prevIdx_of_not_mem hℓ Nv hNv_ne hq_not_Nv]; exact hseg_q
    have hseg_wj : segStart Nv hNv_ne (nextIdx q) = prevIdx (prevIdx q) := by
      rw [segStart_nextIdx_of_not_mem hℓ Nv hNv_ne hwq_not_Nv]; exact hseg_q
    have hseg_a : segStart Nv hNv_ne (prevIdx (prevIdx p)) = prevIdx (prevIdx p) := segStart_of_mem Nv hNv_ne ha_mem
    have hseg_b : segStart Nv hNv_ne (prevIdx (prevIdx q)) = prevIdx (prevIdx q) := segStart_of_mem Nv hNv_ne hb_mem
    have hdisj4 : ∀ x ∈ ({prevIdx (prevIdx p), prevIdx p, p, nextIdx p} : Finset (Fin ℓ)),
        ∀ y ∈ ({prevIdx (prevIdx q), prevIdx q, q, nextIdx q} : Finset (Fin ℓ)), x ≠ y := by
      intro x hx y hy heq; subst heq
      have hsx : segStart Nv hNv_ne x = prevIdx (prevIdx p) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact hseg_a
        · exact hseg_ui
        · exact hseg_p
        · exact hseg_wi
      have hsy : segStart Nv hNv_ne x = prevIdx (prevIdx q) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · exact hseg_b
        · exact hseg_uj
        · exact hseg_q
        · exact hseg_wj
      exact hab (hsx.symm.trans hsy)
    have hd_q : cycDist (nextIdx q) q = ℓ - 1 := by
      have h1 : cycDist q (nextIdx q) = 1 := by
        have := cycDist_nextIdx_right hℓ q q (nextIdx_ne_self hℓ q); rwa [cycDist_self] at this
      have := cycDist_add_symm q (nextIdx q) (nextIdx_ne_self hℓ q).symm; omega
    have hd_uj : cycDist (nextIdx q) (prevIdx q) + 1 = ℓ - 1 := by
      have := cycDist_prevIdx_right hℓ (nextIdx q) q (nextIdx_ne_self hℓ q); omega
    have h8 : 8 ≤ ℓ := by
      have hA : ({prevIdx (prevIdx p), prevIdx p, p, nextIdx p} : Finset (Fin ℓ)).card = 4 := by
        have h1 : prevIdx p ≠ p := prevIdx_ne_self hℓ p
        have h2 : p ≠ nextIdx p := (nextIdx_ne_self hℓ p).symm
        have h3 : prevIdx p ≠ nextIdx p := prevIdx_ne_nextIdx hℓ p
        have h4 : prevIdx (prevIdx p) ≠ prevIdx p := prevIdx_ne_self hℓ _
        have h5 : prevIdx (prevIdx p) ≠ p := fun h => h3 (by rw [← nextIdx_prevIdx hℓ (prevIdx p), h])
        have h6 : prevIdx (prevIdx p) ≠ nextIdx p := fun h => hwp_not_Nv (h ▸ ha_mem)
        rw [Finset.card_insert_of_notMem (by simp [h4, h5, h6]),
            Finset.card_insert_of_notMem (by simp [h1, h3]),
            Finset.card_insert_of_notMem (by simp [h2]), Finset.card_singleton]
      have hB : ({prevIdx (prevIdx q), prevIdx q, q, nextIdx q} : Finset (Fin ℓ)).card = 4 := by
        have h1 : prevIdx q ≠ q := prevIdx_ne_self hℓ q
        have h2 : q ≠ nextIdx q := (nextIdx_ne_self hℓ q).symm
        have h3 : prevIdx q ≠ nextIdx q := prevIdx_ne_nextIdx hℓ q
        have h4 : prevIdx (prevIdx q) ≠ prevIdx q := prevIdx_ne_self hℓ _
        have h5 : prevIdx (prevIdx q) ≠ q := fun h => h3 (by rw [← nextIdx_prevIdx hℓ (prevIdx q), h])
        have h6 : prevIdx (prevIdx q) ≠ nextIdx q := fun h => hwq_not_Nv (h ▸ hb_mem)
        rw [Finset.card_insert_of_notMem (by simp [h4, h5, h6]),
            Finset.card_insert_of_notMem (by simp [h1, h3]),
            Finset.card_insert_of_notMem (by simp [h2]), Finset.card_singleton]
      have hdisj_fin : Disjoint ({prevIdx (prevIdx p), prevIdx p, p, nextIdx p} : Finset (Fin ℓ))
          ({prevIdx (prevIdx q), prevIdx q, q, nextIdx q} : Finset (Fin ℓ)) :=
        Finset.disjoint_left.mpr fun x hx hy => hdisj4 x hx x hy rfl
      have hc := Finset.card_le_univ (({prevIdx (prevIdx p), prevIdx p, p, nextIdx p} : Finset (Fin ℓ)) ∪
          {prevIdx (prevIdx q), prevIdx q, q, nextIdx q})
      rw [Finset.card_union_of_disjoint hdisj_fin, hA, hB, Fintype.card_fin] at hc; exact hc
    have hd_b : cycDist (nextIdx q) (prevIdx (prevIdx q)) + 1 = cycDist (nextIdx q) (prevIdx q) := by
      have hne : prevIdx q ≠ nextIdx q := prevIdx_ne_nextIdx hℓ q
      have := cycDist_prevIdx_right hℓ (nextIdx q) (prevIdx q) hne.symm; omega
    have hstep1 : cycDist (nextIdx q) (prevIdx p) = cycDist (nextIdx q) (prevIdx (prevIdx p)) + 1 := by
      have := cycDist_nextIdx_right hℓ (nextIdx q) (prevIdx (prevIdx p)) (by
        rw [nextIdx_prevIdx hℓ]; exact hdisj4 _ (by simp) _ (by simp))
      rwa [nextIdx_prevIdx hℓ] at this
    have hstep2 : cycDist (nextIdx q) p = cycDist (nextIdx q) (prevIdx p) + 1 := by
      have := cycDist_nextIdx_right hℓ (nextIdx q) (prevIdx p) (by
        rw [nextIdx_prevIdx hℓ]; exact hdisj4 _ (by simp) _ (by simp))
      rwa [nextIdx_prevIdx hℓ] at this
    have hstep3 : cycDist (nextIdx q) (nextIdx p) = cycDist (nextIdx q) p + 1 :=
      cycDist_nextIdx_right hℓ (nextIdx q) p (hdisj4 _ (by simp) _ (by simp))
    have hlt_wi := cycDist_lt (by omega : 0 < ℓ) (nextIdx q) (nextIdx p)
    have hwi_ne_q : cycDist (nextIdx q) (nextIdx p) ≠ ℓ - 1 := fun h =>
      hdisj4 _ (by simp) _ (by simp) (cycDist_eq_of_eq_mod (h.trans hd_q.symm))
    have hwi_ne_uj : cycDist (nextIdx q) (nextIdx p) ≠ ℓ - 2 := fun h =>
      hdisj4 _ (by simp) _ (by simp) (cycDist_eq_of_eq_mod (by omega : cycDist (nextIdx q) (nextIdx p) = cycDist (nextIdx q) (prevIdx q)))
    exact hoa6_splice_case2 C hmax hv (Finset.mem_filter.mp ha_mem).2 (Finset.mem_filter.mp hb_mem).2 huwi huwj
      ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ hconn
  have hno_3_end : ∀ p q : Fin ℓ, p ∈ T_C → p ∉ B3 → q ∈ Nv.image nextIdx ∪ Nv.image prevIdx →
      segStart Nv hNv_ne p ≠ segStart Nv hNv_ne q → ¬ H.Adj (C.f p) (C.f q) := by
    intro p q hpT hpB hq_pm hseg_pq hpq
    have huwi : H.Adj (C.f (prevIdx p)) (C.f (nextIdx p)) := by
      by_contra hn; exact hpB (Finset.mem_filter.mpr ⟨hpT, hn⟩)
    have ha_mem : prevIdx (prevIdx p) ∈ Nv := (hTC_ends p hpT).1
    have hpp_not : prevIdx p ∉ Nv := fun hN => hTC_not_Np p hpT (Finset.mem_image.mpr ⟨prevIdx p, hN, nextIdx_prevIdx hℓ p⟩)
    have hwp_not : nextIdx p ∉ Nv := fun hN => hTC_not_Nm p hpT (Finset.mem_image.mpr ⟨nextIdx p, hN, prevIdx_nextIdx hℓ p⟩)
    have hseg_p : segStart Nv hNv_ne p = prevIdx (prevIdx p) := hseg_of_TC p hpT
    rcases Finset.mem_union.mp hq_pm with hqp | hqm
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hqp
      have hseg_q : segStart Nv hNv_ne (nextIdx b) = b := segStart_nextIdx_of_mem hℓ Nv hNv_ne hb (hna_not_Nv b hb)
      have hb_ne_a : b ≠ prevIdx (prevIdx p) := by rw [← hseg_p, ← hseg_q]; exact hseg_pq.symm
      have hb_ne_u : b ≠ prevIdx p := fun h => hpp_not (h ▸ hb)
      have hb_ne_p : b ≠ p := fun h => hTC_not_Nv p hpT (h ▸ hb)
      have hb_ne_w : b ≠ nextIdx p := fun h => hwp_not (h ▸ hb)
      exact hoa6_splice_case1 C hmax hv (Finset.mem_filter.mp ha_mem).2 (Finset.mem_filter.mp hb).2
        huwi hpq hb_ne_a hb_ne_u hb_ne_p hb_ne_w
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hqm
      have hrev_a : prevIdx (prevIdx (revIdx p)) = revIdx (nextIdx (nextIdx p)) := by
        rw [← revIdx_nextIdx hℓ, ← revIdx_nextIdx hℓ]
      have hva_rev : H.Adj v (C.reverse.f (prevIdx (prevIdx (revIdx p)))) := by
        dsimp only [CycleVec.reverse]; rw [hrev_a, revIdx_involutive]
        exact (Finset.mem_filter.mp (hTC_ends p hpT).2).2
      have hvb_rev : H.Adj v (C.reverse.f (revIdx b)) := by
        dsimp only [CycleVec.reverse]; rw [revIdx_involutive]; exact (Finset.mem_filter.mp hb).2
      have huw_rev : H.Adj (C.reverse.f (prevIdx (revIdx p))) (C.reverse.f (nextIdx (revIdx p))) := by
        dsimp only [CycleVec.reverse]; rw [← revIdx_nextIdx hℓ, ← revIdx_prevIdx hℓ, revIdx_involutive, revIdx_involutive]
        exact huwi.symm
      have hpq_rev : H.Adj (C.reverse.f (revIdx p)) (C.reverse.f (nextIdx (revIdx b))) := by
        dsimp only [CycleVec.reverse]; rw [← revIdx_prevIdx hℓ, revIdx_involutive, revIdx_involutive]; exact hpq
      have hb_ne_a2 : revIdx b ≠ prevIdx (prevIdx (revIdx p)) := fun h => by
        rw [hrev_a] at h
        have hbeq : b = nextIdx (nextIdx p) := revIdx_injective h
        apply hseg_pq
        rw [hbeq, prevIdx_nextIdx hℓ, segStart_nextIdx_of_not_mem hℓ Nv hNv_ne hwp_not]
      have hb_ne_u2 : revIdx b ≠ prevIdx (revIdx p) := fun h => by
        rw [← revIdx_nextIdx hℓ] at h; exact hwp_not (revIdx_injective h ▸ hb)
      have hb_ne_p2 : revIdx b ≠ revIdx p := fun h => hTC_not_Nv p hpT (revIdx_injective h ▸ hb)
      have hb_ne_w2 : revIdx b ≠ nextIdx (revIdx p) := fun h => by
        rw [← revIdx_prevIdx hℓ] at h; exact hpp_not (revIdx_injective h ▸ hb)
      exact hoa6_splice_case1 C.reverse hmax (by rwa [C.reverse_verts]) hva_rev hvb_rev huw_rev hpq_rev
        hb_ne_a2 hb_ne_u2 hb_ne_p2 hb_ne_w2
  have hout_no_pm : ∀ w ∉ C.verts, ∀ k ∈ Nv.image nextIdx ∪ Nv.image prevIdx, ¬ H.Adj w (C.f k) := fun w hw k hk => by
    rcases Finset.mem_union.mp hk with hkp | hkm
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hkp
      exact bmsv_lemma8_no_out_to_succ H C hmax hdom hsigma3 hv hdegv hw (Finset.mem_filter.mp ha).2
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hkm
      exact hL4_prev w (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw⟩)))
        _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)))
  have hno_edge_C : ∀ p q : Fin ℓ, p ∉ Q_idx → q ∉ Q_idx → colorIdx p ≠ colorIdx q → ¬ H.Adj (C.f p) (C.f q) := by
    intro p q hpQ hqQ hcol hpq
    have hp_not_Nv : p ∉ Nv := fun h => hpQ (Finset.mem_union_left _ h)
    have hq_not_Nv : q ∉ Nv := fun h => hqQ (Finset.mem_union_left _ h)
    have hp_not_B3 : p ∉ B3 := fun h => hpQ (Finset.mem_union_right _ h)
    have hq_not_B3 : q ∉ B3 := fun h => hqQ (Finset.mem_union_right _ h)
    have hseg_ne : segStart Nv hNv_ne p ≠ segStart Nv hNv_ne q := by
      intro hsame
      have hcase : prevIdx p ∈ B3 ∨ prevIdx q ∈ B3 := by
        by_contra hneither; push Not at hneither
        apply hcol; dsimp only [colorIdx]; rw [dif_neg hneither.1, dif_neg hneither.2]; simp only [hsame]
      have hbad : ∀ r s : Fin ℓ, prevIdx r ∈ B3 → s ∉ Q_idx →
          segStart Nv hNv_ne r = segStart Nv hNv_ne s → r ≠ s → ¬ H.Adj (C.f r) (C.f s) := by
        intro r s hprB hsQ hss hrs hrs_adj
        have hprT : prevIdx r ∈ T_C := hB3_sub_TC hprB
        have hno_uw : ¬ H.Adj (C.f (prevIdx (prevIdx r))) (C.f (nextIdx (prevIdx r))) := (Finset.mem_filter.mp hprB).2
        rw [nextIdx_prevIdx hℓ] at hno_uw
        have ha_mem : prevIdx (prevIdx (prevIdx r)) ∈ Nv := (hTC_ends (prevIdx r) hprT).1
        have hpp_not : prevIdx (prevIdx r) ∉ Nv := fun hN =>
          hTC_not_Np (prevIdx r) hprT (Finset.mem_image.mpr ⟨prevIdx (prevIdx r), hN, nextIdx_prevIdx hℓ _⟩)
        have hpr_not_Nv : prevIdx r ∉ Nv := hTC_not_Nv _ hprT
        have hr_not_Nv : r ∉ Nv := fun hN =>
          hTC_not_Nm (prevIdx r) hprT (Finset.mem_image.mpr ⟨r, hN, rfl⟩)
        have hseg_r : segStart Nv hNv_ne r = prevIdx (prevIdx (prevIdx r)) := by
          rw [← segStart_prevIdx_of_not_mem hℓ Nv hNv_ne hr_not_Nv, hseg_of_TC _ hprT]
        have ha_eq_s : segStart Nv hNv_ne s = prevIdx (prevIdx (prevIdx r)) := hss.symm.trans hseg_r
        have hs_not_Nv : s ∉ Nv := fun h => hsQ (Finset.mem_union_left _ h)
        have hb_mem : nextIdx r ∈ Nv := by
          have := (hTC_ends (prevIdx r) hprT).2; rwa [nextIdx_prevIdx hℓ] at this
        have hd1 : cycDist (prevIdx (prevIdx (prevIdx r))) (prevIdx (prevIdx r)) = 1 := by
          have := cycDist_nextIdx_right hℓ (prevIdx (prevIdx (prevIdx r))) (prevIdx (prevIdx (prevIdx r))) (nextIdx_ne_self hℓ _)
          rwa [cycDist_self, nextIdx_prevIdx hℓ] at this
        have hd2 : cycDist (prevIdx (prevIdx (prevIdx r))) (prevIdx r) = 2 := by
          have := cycDist_nextIdx_right hℓ (prevIdx (prevIdx (prevIdx r))) (prevIdx (prevIdx r)) (by
            rw [nextIdx_prevIdx hℓ]; exact fun heq => hpr_not_Nv (heq ▸ ha_mem))
          rw [nextIdx_prevIdx hℓ] at this; omega
        have hd3 : cycDist (prevIdx (prevIdx (prevIdx r))) r = 3 := by
          have := cycDist_nextIdx_right hℓ (prevIdx (prevIdx (prevIdx r))) (prevIdx r) (by
            rw [nextIdx_prevIdx hℓ]; exact fun heq => hr_not_Nv (heq ▸ ha_mem))
          rw [nextIdx_prevIdx hℓ] at this; omega
        have hne_ba : nextIdx r ≠ prevIdx (prevIdx (prevIdx r)) := fun h => by
          have hℓ4 : ℓ = 4 := by
            have h1 := cycDist_add_symm (prevIdx (prevIdx (prevIdx r))) r (fun heq => hr_not_Nv (heq.symm ▸ ha_mem))
            have h2 : cycDist r (nextIdx r) = 1 := by
              have := cycDist_nextIdx_right hℓ r r (nextIdx_ne_self hℓ r); rwa [cycDist_self] at this
            rw [h] at h2; omega
          obtain ⟨x1, hx1, x2, hx2, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < Nv.card)
          have ⟨c, hcN, hca⟩ : ∃ c ∈ Nv, c ≠ prevIdx (prevIdx (prevIdx r)) :=
            if hx : x1 = prevIdx (prevIdx (prevIdx r)) then ⟨x2, hx2, fun h' => h12 (hx.trans h'.symm)⟩
            else ⟨x1, hx1, hx⟩
          have h4set : ({prevIdx (prevIdx (prevIdx r)), prevIdx (prevIdx r), prevIdx r, r} : Finset (Fin ℓ)) = Finset.univ := by
            apply Finset.eq_univ_of_card
            rw [Finset.card_insert_of_notMem (by simp; refine ⟨fun h => hpp_not (h ▸ ha_mem), fun h => hpr_not_Nv (h ▸ ha_mem), fun h => hr_not_Nv (h ▸ ha_mem)⟩),
                Finset.card_insert_of_notMem (by simp; refine ⟨prevIdx_ne_self hℓ _, fun h => by have := congrArg (cycDist (prevIdx (prevIdx (prevIdx r)))) h; omega⟩),
                Finset.card_insert_of_notMem (by simp; exact prevIdx_ne_self hℓ r), Finset.card_singleton, Fintype.card_fin]; omega
          have hc_in : c ∈ ({prevIdx (prevIdx (prevIdx r)), prevIdx (prevIdx r), prevIdx r, r} : Finset (Fin ℓ)) := h4set ▸ Finset.mem_univ c
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc_in
          rcases hc_in with rfl | rfl | rfl | rfl
          · exact hca rfl
          · exact hpp_not hcN
          · exact hpr_not_Nv hcN
          · exact hr_not_Nv hcN
        have hda_le : cycDist (prevIdx (prevIdx (prevIdx r))) s < cycDist (prevIdx (prevIdx (prevIdx r))) (nextIdx r) := by
          have hle := segStart_min Nv hNv_ne s (nextIdx r) hb_mem
          rw [ha_eq_s] at hle
          by_contra hnot
          have hadd := cycDist_add_of_le (prevIdx (prevIdx (prevIdx r))) (nextIdx r) s (by omega)
          have hpos : 0 < cycDist (prevIdx (prevIdx (prevIdx r))) (nextIdx r) := by
            by_contra h0; exact hne_ba ((cycDist_eq_zero_iff _ _).mp (by omega)).symm
          omega
        have hd4 : cycDist (prevIdx (prevIdx (prevIdx r))) (nextIdx r) = 4 := by
          have := cycDist_nextIdx_right hℓ (prevIdx (prevIdx (prevIdx r))) r hne_ba; omega
        have hs0 : cycDist (prevIdx (prevIdx (prevIdx r))) s ≠ 0 := fun h0 =>
          hs_not_Nv ((cycDist_eq_zero_iff _ _).mp h0 ▸ ha_mem)
        have hs2 : cycDist (prevIdx (prevIdx (prevIdx r))) s ≠ 2 := fun h2 =>
          hsQ (Finset.mem_union_right _ (cycDist_eq_of_eq_mod (h2.trans hd2.symm) ▸ hprB))
        have hs3 : cycDist (prevIdx (prevIdx (prevIdx r))) s ≠ 3 := fun h3 =>
          hrs (cycDist_eq_of_eq_mod (h3.trans hd3.symm)).symm
        have hs1 : cycDist (prevIdx (prevIdx (prevIdx r))) s = 1 := by omega
        have hseq : s = prevIdx (prevIdx r) := cycDist_eq_of_eq_mod (hs1.trans hd1.symm)
        exact hno_uw (hseq ▸ hrs_adj.symm)
      have hpq_ne : p ≠ q := fun h => H.loopless.irrefl _ (h ▸ hpq)
      rcases hcase with hpB3 | hqB3
      · exact hbad p q hpB3 hqQ hsame hpq_ne hpq
      · exact hbad q p hqB3 hpQ hsame.symm hpq_ne.symm hpq.symm
    by_cases hpT : p ∈ T_C <;> by_cases hqT : q ∈ T_C
    · exact hno_33 p q hpT hqT hp_not_B3 hq_not_B3 hseg_ne (Or.inl hpq)
    · have hq_pm : q ∈ Nv.image nextIdx ∪ Nv.image prevIdx := by
        have h := Finset.mem_sdiff.not.mp hqT; push Not at h
        rcases Finset.mem_union.mp (h (Finset.mem_univ q)) with h1 | h2
        · rcases Finset.mem_union.mp h1 with hN | hP
          · exact absurd hN hq_not_Nv
          · exact Finset.mem_union_left _ hP
        · exact Finset.mem_union_right _ h2
      exact hno_3_end p q hpT hp_not_B3 hq_pm hseg_ne hpq
    · have hp_pm : p ∈ Nv.image nextIdx ∪ Nv.image prevIdx := by
        have h := Finset.mem_sdiff.not.mp hpT; push Not at h
        rcases Finset.mem_union.mp (h (Finset.mem_univ p)) with h1 | h2
        · rcases Finset.mem_union.mp h1 with hN | hP
          · exact absurd hN hp_not_Nv
          · exact Finset.mem_union_left _ hP
        · exact Finset.mem_union_right _ h2
      exact hno_3_end q p hqT hq_not_B3 hp_pm hseg_ne.symm hpq.symm
    · have hp_pm : p ∈ Nv.image nextIdx ∪ Nv.image prevIdx := by
        have h := Finset.mem_sdiff.not.mp hpT; push Not at h
        rcases Finset.mem_union.mp (h (Finset.mem_univ p)) with h1 | h2
        · rcases Finset.mem_union.mp h1 with hN | hP
          · exact absurd hN hp_not_Nv
          · exact Finset.mem_union_left _ hP
        · exact Finset.mem_union_right _ h2
      have hq_pm : q ∈ Nv.image nextIdx ∪ Nv.image prevIdx := by
        have h := Finset.mem_sdiff.not.mp hqT; push Not at h
        rcases Finset.mem_union.mp (h (Finset.mem_univ q)) with h1 | h2
        · rcases Finset.mem_union.mp h1 with hN | hP
          · exact absurd hN hq_not_Nv
          · exact Finset.mem_union_left _ hP
        · exact Finset.mem_union_right _ h2
      rcases Finset.mem_union.mp hp_pm with hpp | hpm <;> rcases Finset.mem_union.mp hq_pm with hqp | hqm
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hpp
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hqp
        exact hL4_next _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩))) _
          (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩))) hpq
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hpp
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hqm
        exact hno_cross a ha b hb hseg_ne hpq
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hpm
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hqp
        exact hno_cross a ha b hb hseg_ne.symm hpq.symm
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hpm
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hqm
        exact hL4_prev _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩))) _
          (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩))) hpq
  have hno_out_edge : ∀ (w : W) (hwQ : w ∉ Q), w ∉ C.verts → ∀ q : Fin ℓ, q ∉ Q_idx →
      H.Adj w (C.f q) → f ⟨w, hwQ⟩ ≠ colorIdx q → False := by
    intro w hwQ hwC q hqQ hwq hne
    have hex : ∃ k : Fin ℓ, k ∉ Q_idx ∧ H.Adj w (C.f k) := ⟨q, hqQ, hwq⟩
    let p := Classical.choose hex
    have ⟨hpQ, hwp⟩ := Classical.choose_spec hex
    have hfw : f ⟨w, hwQ⟩ = colorIdx p := by dsimp only [f]; rw [dif_neg hwC, dif_pos hex]
    have hcol_ne : colorIdx p ≠ colorIdx q := hfw ▸ hne
    have hp_not_Nv : p ∉ Nv := fun h => hpQ (Finset.mem_union_left _ h)
    have hq_not_Nv : q ∉ Nv := fun h => hqQ (Finset.mem_union_left _ h)
    have hp_not_B3 : p ∉ B3 := fun h => hpQ (Finset.mem_union_right _ h)
    have hq_not_B3 : q ∉ B3 := fun h => hqQ (Finset.mem_union_right _ h)
    have hpT : p ∈ T_C := by
      by_contra hnot
      have hpm : p ∈ Nv.image nextIdx ∪ Nv.image prevIdx := by
        have h := Finset.mem_sdiff.not.mp hnot; push Not at h
        rcases Finset.mem_union.mp (h (Finset.mem_univ p)) with h1 | h2
        · rcases Finset.mem_union.mp h1 with hN | hP
          · exact absurd hN hp_not_Nv
          · exact Finset.mem_union_left _ hP
        · exact Finset.mem_union_right _ h2
      exact hout_no_pm w hwC p hpm hwp
    have hqT : q ∈ T_C := by
      by_contra hnot
      have hpm : q ∈ Nv.image nextIdx ∪ Nv.image prevIdx := by
        have h := Finset.mem_sdiff.not.mp hnot; push Not at h
        rcases Finset.mem_union.mp (h (Finset.mem_univ q)) with h1 | h2
        · rcases Finset.mem_union.mp h1 with hN | hP
          · exact absurd hN hq_not_Nv
          · exact Finset.mem_union_left _ hP
        · exact Finset.mem_union_right _ h2
      exact hout_no_pm w hwC q hpm hwq
    have hpp_not_B3 : prevIdx p ∉ B3 := fun hB => hTC_not_Np _ (hB3_sub_TC hB)
      (Finset.mem_image.mpr ⟨prevIdx (prevIdx p), (hTC_ends p hpT).1, nextIdx_prevIdx hℓ _⟩)
    have hqp_not_B3 : prevIdx q ∉ B3 := fun hB => hTC_not_Np _ (hB3_sub_TC hB)
      (Finset.mem_image.mpr ⟨prevIdx (prevIdx q), (hTC_ends q hqT).1, nextIdx_prevIdx hℓ _⟩)
    have hseg_ne : segStart Nv hNv_ne p ≠ segStart Nv hNv_ne q := by
      intro hsame; apply hcol_ne; dsimp only [colorIdx]; rw [dif_neg hpp_not_B3, dif_neg hqp_not_B3]
      simp only [hsame]
    have hw_ne_v : w ≠ v := fun h => hq_not_Nv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ hwq⟩)
    exact hno_33 p q hpT hqT hp_not_B3 hq_not_B3 hseg_ne (Or.inr ⟨w, hwC, hw_ne_v, hwp.symm, hwq⟩)
  by_cases hxC : x.1 ∈ C.verts <;> by_cases hyC : y.1 ∈ C.verts
  · obtain ⟨p, hp⟩ := C.mem_verts.mp hxC
    obtain ⟨q, hq⟩ := C.mem_verts.mp hyC
    have hpQ : p ∉ Q_idx := fun h => x.2 (Finset.mem_image.mpr ⟨p, h, hp⟩)
    have hqQ : q ∉ Q_idx := fun h => y.2 (Finset.mem_image.mpr ⟨q, h, hq⟩)
    have hkp : Classical.choose (C.mem_verts.mp hxC) = p := C.inj ((Classical.choose_spec (C.mem_verts.mp hxC)).trans hp.symm)
    have hkq : Classical.choose (C.mem_verts.mp hyC) = q := C.inj ((Classical.choose_spec (C.mem_verts.mp hyC)).trans hq.symm)
    have hcol : colorIdx p ≠ colorIdx q := by
      intro heq; apply hfne; dsimp only [f]; rw [dif_pos hxC, dif_pos hyC, hkp, hkq, heq]
    exact hno_edge_C p q hpQ hqQ hcol (hp.symm ▸ hq.symm ▸ hxy)
  · obtain ⟨p, hp⟩ := C.mem_verts.mp hxC
    have hpQ : p ∉ Q_idx := fun h => x.2 (Finset.mem_image.mpr ⟨p, h, hp⟩)
    have hkp : Classical.choose (C.mem_verts.mp hxC) = p := C.inj ((Classical.choose_spec (C.mem_verts.mp hxC)).trans hp.symm)
    have hfx : f x = colorIdx p := by dsimp only [f]; rw [dif_pos hxC, hkp]
    exact hno_out_edge y.1 y.2 hyC p hpQ (hp.symm ▸ hxy.symm) (fun h => hfne (hfx.trans h.symm))
  · obtain ⟨q, hq⟩ := C.mem_verts.mp hyC
    have hqQ : q ∉ Q_idx := fun h => y.2 (Finset.mem_image.mpr ⟨q, h, hq⟩)
    have hkq : Classical.choose (C.mem_verts.mp hyC) = q := C.inj ((Classical.choose_spec (C.mem_verts.mp hyC)).trans hq.symm)
    have hfy : f y = colorIdx q := by dsimp only [f]; rw [dif_pos hyC, hkq]
    exact hno_out_edge x.1 x.2 hxC q hqQ (hq.symm ▸ hxy) (hfy ▸ hfne)
  · exact hdom x.1 hxC y.1 hyC hxy

end WOWII190
