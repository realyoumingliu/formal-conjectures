import WOWII190.R38_S4_K1_NotUZ11

/-!
# `R38_S4_K1_NotUZ12.lean` — the non-traceable branch of `K9Kernel`; `K9Kernel_proved`

Contents (0 sorry, no custom axioms, no `native_decide`):

* `k9_max_path_len_ge6` : a connected `9`-vertex graph with `δ ≥ 3` has longest path `≥ 6`.
* `K9Star H a` : the star witness property (`deg a = 3`, all vertices of degree `≥ 4`
  are adjacent to `a` or to a neighbour of `a`).
* path building blocks `k9_path_insert2` / `k9_path_insert3` / `k9_path_append2`
* `k9_star_k7` / `k9_star_k6` : a star vertex exists from a longest path of length `7` / `6`.
* `k9_star` : the star vertex exists (non-traceable case).
* `k9_nontraceable_case` : `K9Conc H A` in the non-traceable case.
* `K9Kernel_proved : K9Kernel`.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

/-! ### Longest-path lower bound on `9` vertices -/

lemma k9_max_path_len_ge6 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hconn : H.Connected)
    (hcard : Fintype.card W = 9) (hmin : ∀ x, 3 ≤ H.degree x)
    {k : ℕ} (P : PathVec H k) (hmax : ∀ k', PathVec H k' → k' ≤ k) : 6 ≤ k := by
  by_contra hlt
  push Not at hlt
  have hk_lt : k + 1 ≠ Fintype.card W := by omega
  obtain ⟨mFin, w, hw, hmadj⟩ := exists_edge_from_path_outside H hconn P hk_lt
  have hm1 : 1 ≤ mFin.1 := by
    by_contra h0
    have hm0 : mFin = 0 := Fin.ext (by change mFin.1 = 0; omega)
    rw [hm0] at hmadj
    exact max_path_not_adj_outside_start P hmax hw hmadj
  have hmk : mFin.1 < k := by
    by_contra hge
    have hmk_eq : mFin = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
    rw [hmk_eq] at hmadj
    have hrev_hw : w ∉ Set.range P.reverse.f := fun ⟨t, ht⟩ => hw ⟨t.rev, ht⟩
    have hrev_adj : H.Adj (P.reverse.f 0) w := by rw [P.reverse_zero]; exact hmadj
    exact max_path_not_adj_outside_start P.reverse hmax hrev_hw hrev_adj
  have h0_in : ∀ u, H.Adj (P.f 0) u → u ∈ Set.range P.f := fun u hu => by
    by_contra hnot
    exact max_path_not_adj_outside_start P hmax hnot hu
  have hk_in : ∀ u, H.Adj (P.f (Fin.last k)) u → u ∈ Set.range P.f := fun u hu => by
    by_contra hnot
    have hrev_not : u ∉ Set.range P.reverse.f := fun ⟨t, ht⟩ => hnot ⟨t.rev, ht⟩
    have hrev_adj : H.Adj (P.reverse.f 0) u := by rw [P.reverse_zero]; exact hu
    exact max_path_not_adj_outside_start P.reverse hmax hrev_not hrev_adj
  have hdeg_sum : k + 1 ≤ H.degree (P.f 0) + H.degree (P.f (Fin.last k)) := by
    have h1 := hmin (P.f 0)
    have h2 := hmin (P.f (Fin.last k))
    omega
  obtain ⟨i, h0i, hik⟩ := ore_pigeonhole_on_path H P h0_in hk_in hdeg_sum
  exact max_path_no_ore_swap P hmax hw mFin.2 hmadj i ⟨h0i, hik⟩

/-! ### Combinatorial facts verified by `decide` (with a large recursion budget) -/

set_option maxRecDepth 100000 in
private lemma k9_card_le_three_T :
    ∀ S : Finset (Fin 8),
      (∀ i ∈ S, 1 ≤ i.1 ∧ i.1 ≤ 6) →
      (∀ i ∈ S, ∀ j ∈ S, i.1 + 1 = j.1 → False) →
      S.card ≤ 3 := by
  decide

set_option maxRecDepth 100000 in
private lemma k9_T_dom :
    ∀ S : Finset (Fin 8),
      (∀ i ∈ S, 1 ≤ i.1 ∧ i.1 ≤ 6) →
      (∀ i ∈ S, ∀ j ∈ S, i.1 + 1 = j.1 → False) →
      S.card = 3 →
      ∀ j : Fin 8, 1 ≤ j.1 → j.1 ≤ 6 →
        j ∈ S ∨ (∃ i ∈ S, i.1 + 1 = j.1) ∨ (∃ i ∈ S, j.1 + 1 = i.1) := by
  decide

set_option maxRecDepth 100000 in
private lemma k9_card_le_three_S :
    ∀ S : Finset (Fin 7),
      (∀ i ∈ S, 1 ≤ i.1 ∧ i.1 ≤ 5) →
      (∀ i ∈ S, ∀ j ∈ S, i.1 + 1 = j.1 → False) →
      S.card ≤ 3 := by
  decide

set_option maxRecDepth 100000 in
private lemma k9_S_eq_135 :
    ∀ S : Finset (Fin 7),
      (∀ i ∈ S, 1 ≤ i.1 ∧ i.1 ≤ 5) →
      (∀ i ∈ S, ∀ j ∈ S, i.1 + 1 = j.1 → False) →
      S.card = 3 → S = {1, 3, 5} := by
  decide

set_option maxRecDepth 100000 in
private lemma k9_k6_ind :
    ∀ S : Finset (Fin 7),
      (∀ i ∈ S, 1 ≤ i.1 ∧ i.1 ≤ 4) →
      (∀ i ∈ S, ∀ j ∈ S, i.1 + 1 = j.1 → False) →
      2 ≤ S.card → S = {1, 3} ∨ S = {1, 4} ∨ S = {2, 4} := by
  decide

set_option maxRecDepth 100000 in
private lemma k9_k6_same :
    ∀ Su Sw : Finset (Fin 7),
      (Su = {1, 3} ∨ Su = {1, 4} ∨ Su = {2, 4}) →
      (Sw = {1, 3} ∨ Sw = {1, 4} ∨ Sw = {2, 4}) →
      (∀ i ∈ Su, ∀ j ∈ Sw, i.1 + 1 = j.1 → False) →
      (∀ i ∈ Sw, ∀ j ∈ Su, i.1 + 1 = j.1 → False) →
      Su = Sw := by
  decide

/-! ### Building longer paths by vertex insertion -/

private def k9_path_insert2 {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {k : ℕ} (P : PathVec H k) (w : W) (hw : w ∉ Set.range P.f)
    (i : Fin (k + 1)) (hi1 : 1 ≤ i.1) (hik : i.1 < k)
    (h1 : H.Adj (P.f i) w) (h2 : H.Adj (P.f ⟨i.1 + 1, by omega⟩) w) :
    PathVec H (k + 1) where
  f := fun t =>
    if h : t.1 ≤ i.1 then P.f ⟨t.1, by omega⟩
    else if h2' : t.1 = i.1 + 1 then w else P.f ⟨t.1 - 1, by omega⟩
  inj := by
    intro a b hab
    by_cases ha : a.1 ≤ i.1 <;> by_cases hb : b.1 ≤ i.1
    · simp only [ha, hb, ↓reduceDIte] at hab
      have h := congrArg Fin.val (P.inj hab); dsimp only at h
      exact Fin.ext (by omega)
    · simp only [ha, hb, ↓reduceDIte] at hab
      by_cases hb2 : b.1 = i.1 + 1
      · simp only [hb2, ↓reduceDIte] at hab
        exact absurd hab (fun h => hw ⟨_, h⟩)
      · simp only [hb2, ↓reduceDIte] at hab
        exfalso
        have h := congrArg Fin.val (P.inj hab); dsimp only at h
        omega
    · simp only [ha, hb, ↓reduceDIte] at hab
      by_cases ha2 : a.1 = i.1 + 1
      · simp only [ha2, ↓reduceDIte] at hab
        exact absurd hab.symm (fun h => hw ⟨_, h⟩)
      · simp only [ha2, ↓reduceDIte] at hab
        exfalso
        have h := congrArg Fin.val (P.inj hab); dsimp only at h
        omega
    · simp only [ha, hb, ↓reduceDIte] at hab
      by_cases ha2 : a.1 = i.1 + 1 <;> by_cases hb2 : b.1 = i.1 + 1
      · simp only [ha2, hb2, ↓reduceDIte] at hab
        exact Fin.ext (by omega)
      · simp only [ha2, hb2, ↓reduceDIte] at hab
        exact absurd hab.symm (fun h => hw ⟨_, h⟩)
      · simp only [ha2, hb2, ↓reduceDIte] at hab
        exact absurd hab (fun h => hw ⟨_, h⟩)
      · simp only [ha2, hb2, ↓reduceDIte] at hab
        have h := congrArg Fin.val (P.inj hab); dsimp only at h
        exact Fin.ext (by omega)
  adj := by
    intro t
    have hcs : (t.castSucc : Fin (k + 2)).1 = t.1 := rfl
    have hsc : (t.succ : Fin (k + 2)).1 = t.1 + 1 := rfl
    by_cases ht : t.1 < i.1
    · have hA : (t.castSucc : Fin (k + 2)).1 ≤ i.1 := by omega
      have hB : (t.succ : Fin (k + 2)).1 ≤ i.1 := by omega
      rw [dif_pos hA, dif_pos hB]
      have e1 : (⟨(t.castSucc : Fin (k + 2)).1, by omega⟩ : Fin (k + 1)) = ⟨t.1, by omega⟩ :=
        Fin.ext (by show (t.castSucc : Fin (k + 2)).1 = t.1; omega)
      have e2 : (⟨(t.succ : Fin (k + 2)).1, by omega⟩ : Fin (k + 1)) = ⟨t.1 + 1, by omega⟩ :=
        Fin.ext (by show (t.succ : Fin (k + 2)).1 = t.1 + 1; omega)
      rw [e1, e2]
      exact P.adj ⟨t.1, by omega⟩
    · by_cases ht2 : t.1 = i.1
      · have hA : (t.castSucc : Fin (k + 2)).1 ≤ i.1 := by omega
        have hBa : ¬ ((t.succ : Fin (k + 2)).1 ≤ i.1) := by omega
        have hBb : (t.succ : Fin (k + 2)).1 = i.1 + 1 := by omega
        rw [dif_pos hA, dif_neg hBa, dif_pos hBb]
        have e : (⟨(t.castSucc : Fin (k + 2)).1, by omega⟩ : Fin (k + 1)) = i :=
          Fin.ext (by show (t.castSucc : Fin (k + 2)).1 = i.1; omega)
        rw [e]
        exact h1
      · by_cases ht3 : t.1 = i.1 + 1
        · have hAa : ¬ ((t.castSucc : Fin (k + 2)).1 ≤ i.1) := by omega
          have hAb : (t.castSucc : Fin (k + 2)).1 = i.1 + 1 := by omega
          have hBa : ¬ ((t.succ : Fin (k + 2)).1 ≤ i.1) := by omega
          have hBb : ¬ ((t.succ : Fin (k + 2)).1 = i.1 + 1) := by omega
          rw [dif_neg hAa, dif_pos hAb, dif_neg hBa, dif_neg hBb]
          have e : (⟨(t.succ : Fin (k + 2)).1 - 1, by omega⟩ : Fin (k + 1)) = ⟨i.1 + 1, by omega⟩ :=
            Fin.ext (by show (t.succ : Fin (k + 2)).1 - 1 = i.1 + 1; omega)
          rw [e]
          exact h2.symm
        · have hAa : ¬ ((t.castSucc : Fin (k + 2)).1 ≤ i.1) := by omega
          have hAb : ¬ ((t.castSucc : Fin (k + 2)).1 = i.1 + 1) := by omega
          have hBa : ¬ ((t.succ : Fin (k + 2)).1 ≤ i.1) := by omega
          have hBb : ¬ ((t.succ : Fin (k + 2)).1 = i.1 + 1) := by omega
          rw [dif_neg hAa, dif_neg hAb, dif_neg hBa, dif_neg hBb]
          have e1 : (⟨(t.castSucc : Fin (k + 2)).1 - 1, by omega⟩ : Fin (k + 1)) = ⟨t.1 - 1, by omega⟩ :=
            Fin.ext (by show (t.castSucc : Fin (k + 2)).1 - 1 = t.1 - 1; omega)
          have e2 : (⟨(t.succ : Fin (k + 2)).1 - 1, by omega⟩ : Fin (k + 1)) = ⟨t.1 - 1 + 1, by omega⟩ :=
            Fin.ext (by show (t.succ : Fin (k + 2)).1 - 1 = t.1 - 1 + 1; omega)
          rw [e1, e2]
          exact P.adj ⟨t.1 - 1, by omega⟩

private def k9_path_insert3 {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {k : ℕ} (P : PathVec H k) (a b : W)
    (ha : a ∉ Set.range P.f) (hb : b ∉ Set.range P.f) (hab : a ≠ b)
    (i : Fin (k + 1)) (hi1 : 1 ≤ i.1) (hik : i.1 < k)
    (h1 : H.Adj (P.f i) a) (h2 : H.Adj a b) (h3 : H.Adj b (P.f ⟨i.1 + 1, by omega⟩)) :
    PathVec H (k + 1) where
  f := fun t =>
    if h : t.1 ≤ i.1 then P.f ⟨t.1, by omega⟩
    else if h2' : t.1 = i.1 + 1 then a
    else if h3' : t.1 = i.1 + 2 then b else P.f ⟨t.1 - 2, by omega⟩
  inj := by
    intro x y hxy
    have h21 : ¬ (i.1 + 2 = i.1 + 1) := by omega
    by_cases hx : x.1 ≤ i.1 <;> by_cases hy : y.1 ≤ i.1
    · simp only [hx, hy, ↓reduceDIte] at hxy
      have h := congrArg Fin.val (P.inj hxy); dsimp only at h
      exact Fin.ext (by omega)
    · simp only [hx, hy, ↓reduceDIte] at hxy
      by_cases hy2 : y.1 = i.1 + 1
      · simp only [hy2, ↓reduceDIte] at hxy
        exact absurd hxy (fun h => ha ⟨_, h⟩)
      · by_cases hy3 : y.1 = i.1 + 2
        · simp only [hy2, hy3, h21, ↓reduceDIte] at hxy
          exact absurd hxy (fun h => hb ⟨_, h⟩)
        · simp only [hy2, hy3, ↓reduceDIte] at hxy
          exfalso
          have h := congrArg Fin.val (P.inj hxy); dsimp only at h
          omega
    · simp only [hx, hy, ↓reduceDIte] at hxy
      by_cases hx2 : x.1 = i.1 + 1
      · simp only [hx2, ↓reduceDIte] at hxy
        exact absurd hxy.symm (fun h => ha ⟨_, h⟩)
      · by_cases hx3 : x.1 = i.1 + 2
        · simp only [hx2, hx3, h21, ↓reduceDIte] at hxy
          exact absurd hxy.symm (fun h => hb ⟨_, h⟩)
        · simp only [hx2, hx3, ↓reduceDIte] at hxy
          exfalso
          have h := congrArg Fin.val (P.inj hxy); dsimp only at h
          omega
    · simp only [hx, hy, ↓reduceDIte] at hxy
      by_cases hx2 : x.1 = i.1 + 1 <;> by_cases hy2 : y.1 = i.1 + 1
      · simp only [hx2, hy2, ↓reduceDIte] at hxy
        exact Fin.ext (by omega)
      · simp only [hx2, hy2, ↓reduceDIte] at hxy
        by_cases hy3 : y.1 = i.1 + 2
        · simp only [hx2, hy2, hy3, ↓reduceDIte] at hxy
          exact absurd hxy hab
        · simp only [hx2, hy2, hy3, ↓reduceDIte] at hxy
          exact absurd hxy.symm (fun h => ha ⟨_, h⟩)
      · simp only [hx2, hy2, ↓reduceDIte] at hxy
        by_cases hx3 : x.1 = i.1 + 2
        · simp only [hx2, hx3, hy2, ↓reduceDIte] at hxy
          exact absurd hxy hab.symm
        · simp only [hx2, hx3, hy2, ↓reduceDIte] at hxy
          exact absurd hxy (fun h => ha ⟨_, h⟩)
      · by_cases hx3 : x.1 = i.1 + 2 <;> by_cases hy3 : y.1 = i.1 + 2
        · simp only [hx2, hx3, hy2, hy3, ↓reduceDIte] at hxy
          exact Fin.ext (by omega)
        · simp only [hx2, hx3, hy2, hy3, h21, ↓reduceDIte] at hxy
          exact absurd hxy.symm (fun h => hb ⟨_, h⟩)
        · simp only [hx2, hx3, hy2, hy3, h21, ↓reduceDIte] at hxy
          exact absurd hxy (fun h => hb ⟨_, h⟩)
        · simp only [hx2, hx3, hy2, hy3, ↓reduceDIte] at hxy
          have h := congrArg Fin.val (P.inj hxy); dsimp only at h
          exact Fin.ext (by omega)
  adj := by
    intro t
    have hcs : (t.castSucc : Fin (k + 2)).1 = t.1 := rfl
    have hsc : (t.succ : Fin (k + 2)).1 = t.1 + 1 := rfl
    by_cases ht : t.1 < i.1
    · have hA : (t.castSucc : Fin (k + 2)).1 ≤ i.1 := by omega
      have hB : (t.succ : Fin (k + 2)).1 ≤ i.1 := by omega
      rw [dif_pos hA, dif_pos hB]
      have e1 : (⟨(t.castSucc : Fin (k + 2)).1, by omega⟩ : Fin (k + 1)) = ⟨t.1, by omega⟩ :=
        Fin.ext (by show (t.castSucc : Fin (k + 2)).1 = t.1; omega)
      have e2 : (⟨(t.succ : Fin (k + 2)).1, by omega⟩ : Fin (k + 1)) = ⟨t.1 + 1, by omega⟩ :=
        Fin.ext (by show (t.succ : Fin (k + 2)).1 = t.1 + 1; omega)
      rw [e1, e2]
      exact P.adj ⟨t.1, by omega⟩
    · by_cases ht2 : t.1 = i.1
      · have hA : (t.castSucc : Fin (k + 2)).1 ≤ i.1 := by omega
        have hBa : ¬ ((t.succ : Fin (k + 2)).1 ≤ i.1) := by omega
        have hBb : (t.succ : Fin (k + 2)).1 = i.1 + 1 := by omega
        rw [dif_pos hA, dif_neg hBa, dif_pos hBb]
        have e : (⟨(t.castSucc : Fin (k + 2)).1, by omega⟩ : Fin (k + 1)) = i :=
          Fin.ext (by show (t.castSucc : Fin (k + 2)).1 = i.1; omega)
        rw [e]
        exact h1
      · by_cases ht3 : t.1 = i.1 + 1
        · have hAa : ¬ ((t.castSucc : Fin (k + 2)).1 ≤ i.1) := by omega
          have hAb : (t.castSucc : Fin (k + 2)).1 = i.1 + 1 := by omega
          have hBa : ¬ ((t.succ : Fin (k + 2)).1 ≤ i.1) := by omega
          have hBc : ¬ ((t.succ : Fin (k + 2)).1 = i.1 + 1) := by omega
          have hBb : (t.succ : Fin (k + 2)).1 = i.1 + 2 := by omega
          rw [dif_neg hAa, dif_pos hAb, dif_neg hBa, dif_neg hBc, dif_pos hBb]
          exact h2
        · by_cases ht4 : t.1 = i.1 + 2
          · have hAa : ¬ ((t.castSucc : Fin (k + 2)).1 ≤ i.1) := by omega
            have hAb : ¬ ((t.castSucc : Fin (k + 2)).1 = i.1 + 1) := by omega
            have hAc : (t.castSucc : Fin (k + 2)).1 = i.1 + 2 := by omega
            have hBa : ¬ ((t.succ : Fin (k + 2)).1 ≤ i.1) := by omega
            have hBb : ¬ ((t.succ : Fin (k + 2)).1 = i.1 + 1) := by omega
            have hBc : ¬ ((t.succ : Fin (k + 2)).1 = i.1 + 2) := by omega
            rw [dif_neg hAa, dif_neg hAb, dif_pos hAc, dif_neg hBa, dif_neg hBb, dif_neg hBc]
            have e : (⟨(t.succ : Fin (k + 2)).1 - 2, by omega⟩ : Fin (k + 1)) = ⟨i.1 + 1, by omega⟩ :=
              Fin.ext (by show (t.succ : Fin (k + 2)).1 - 2 = i.1 + 1; omega)
            rw [e]
            exact h3
          · have hAa : ¬ ((t.castSucc : Fin (k + 2)).1 ≤ i.1) := by omega
            have hAb : ¬ ((t.castSucc : Fin (k + 2)).1 = i.1 + 1) := by omega
            have hAc : ¬ ((t.castSucc : Fin (k + 2)).1 = i.1 + 2) := by omega
            have hBa : ¬ ((t.succ : Fin (k + 2)).1 ≤ i.1) := by omega
            have hBb : ¬ ((t.succ : Fin (k + 2)).1 = i.1 + 1) := by omega
            have hBc : ¬ ((t.succ : Fin (k + 2)).1 = i.1 + 2) := by omega
            rw [dif_neg hAa, dif_neg hAb, dif_neg hAc, dif_neg hBa, dif_neg hBb, dif_neg hBc]
            have e1 : (⟨(t.castSucc : Fin (k + 2)).1 - 2, by omega⟩ : Fin (k + 1)) = ⟨t.1 - 2, by omega⟩ :=
              Fin.ext (by show (t.castSucc : Fin (k + 2)).1 - 2 = t.1 - 2; omega)
            have e2 : (⟨(t.succ : Fin (k + 2)).1 - 2, by omega⟩ : Fin (k + 1)) = ⟨t.1 - 2 + 1, by omega⟩ :=
              Fin.ext (by show (t.succ : Fin (k + 2)).1 - 2 = t.1 - 2 + 1; omega)
            rw [e1, e2]
            exact P.adj ⟨t.1 - 2, by omega⟩

private def k9_path_append2 {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {k : ℕ} (P : PathVec H k) (a b : W)
    (ha : a ∉ Set.range P.f) (hb : b ∉ Set.range P.f) (hab : a ≠ b)
    (h1 : H.Adj (P.f (Fin.last k)) a) (h2 : H.Adj a b) : PathVec H (k + 2) where
  f := fun t =>
    if h : t.1 < k + 1 then P.f ⟨t.1, h⟩
    else if h2' : t.1 = k + 1 then a else b
  inj := by
    intro x y hxy
    by_cases hx : x.1 < k + 1 <;> by_cases hy : y.1 < k + 1
    · simp only [hx, hy, ↓reduceDIte] at hxy
      have h := congrArg Fin.val (P.inj hxy); dsimp only at h
      exact Fin.ext (by omega)
    · simp only [hx, hy, ↓reduceDIte] at hxy
      by_cases hy2 : y.1 = k + 1
      · simp only [hy2, ↓reduceDIte] at hxy
        exact absurd hxy (fun h => ha ⟨_, h⟩)
      · simp only [hy2, ↓reduceDIte] at hxy
        exact absurd hxy (fun h => hb ⟨_, h⟩)
    · simp only [hx, hy, ↓reduceDIte] at hxy
      by_cases hx2 : x.1 = k + 1
      · simp only [hx2, ↓reduceDIte] at hxy
        exact absurd hxy.symm (fun h => ha ⟨_, h⟩)
      · simp only [hx2, ↓reduceDIte] at hxy
        exact absurd hxy.symm (fun h => hb ⟨_, h⟩)
    · simp only [hx, hy, ↓reduceDIte] at hxy
      by_cases hx2 : x.1 = k + 1 <;> by_cases hy2 : y.1 = k + 1
      · simp only [hx2, hy2, ↓reduceDIte] at hxy
        exact Fin.ext (by omega)
      · simp only [hx2, hy2, ↓reduceDIte] at hxy
        exact absurd hxy hab
      · simp only [hx2, hy2, ↓reduceDIte] at hxy
        exact absurd hxy hab.symm
      · simp only [hx2, hy2, ↓reduceDIte] at hxy
        exact Fin.ext (by omega)
  adj := by
    intro t
    have hcs : (t.castSucc : Fin (k + 3)).1 = t.1 := rfl
    have hsc : (t.succ : Fin (k + 3)).1 = t.1 + 1 := rfl
    by_cases ht : t.1 < k
    · have hA : (t.castSucc : Fin (k + 3)).1 < k + 1 := by omega
      have hB : (t.succ : Fin (k + 3)).1 < k + 1 := by omega
      rw [dif_pos hA, dif_pos hB]
      have e1 : (⟨(t.castSucc : Fin (k + 3)).1, by omega⟩ : Fin (k + 1)) = ⟨t.1, by omega⟩ :=
        Fin.ext (by show (t.castSucc : Fin (k + 3)).1 = t.1; omega)
      have e2 : (⟨(t.succ : Fin (k + 3)).1, by omega⟩ : Fin (k + 1)) = ⟨t.1 + 1, by omega⟩ :=
        Fin.ext (by show (t.succ : Fin (k + 3)).1 = t.1 + 1; omega)
      rw [e1, e2]
      exact P.adj ⟨t.1, by omega⟩
    · by_cases htk : t.1 = k
      · have hA : (t.castSucc : Fin (k + 3)).1 < k + 1 := by omega
        have hBa : ¬ ((t.succ : Fin (k + 3)).1 < k + 1) := by omega
        have hBb : (t.succ : Fin (k + 3)).1 = k + 1 := by omega
        rw [dif_pos hA, dif_neg hBa, dif_pos hBb]
        have e : (⟨(t.castSucc : Fin (k + 3)).1, by omega⟩ : Fin (k + 1)) = Fin.last k :=
          Fin.ext (by show (t.castSucc : Fin (k + 3)).1 = k; omega)
        rw [e]
        exact h1
      · have hA : ¬ ((t.castSucc : Fin (k + 3)).1 < k + 1) := by omega
        have hAb : (t.castSucc : Fin (k + 3)).1 = k + 1 := by omega
        have hBa : ¬ ((t.succ : Fin (k + 3)).1 < k + 1) := by omega
        have hBb : ¬ ((t.succ : Fin (k + 3)).1 = k + 1) := by omega
        rw [dif_neg hA, dif_pos hAb, dif_neg hBa, dif_neg hBb]
        exact h2

private def k9_take {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {n : ℕ}
    (P : PathVec G n) (k : ℕ) (hk : k ≤ n) : PathVec G k where
  f i := P.f ⟨i.1, by omega⟩
  inj i j h := Fin.ext (by have := congrArg Fin.val (P.inj h); dsimp only at this; exact this)
  adj i := by
    have h := P.adj ⟨i.1, by omega⟩
    convert h using 2 <;> exact Fin.ext (by simp)

private def k9_drop {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {n : ℕ}
    (P : PathVec G n) (k : ℕ) (hk : k ≤ n) : PathVec G (n - k) where
  f i := P.f ⟨k + i.1, by omega⟩
  inj i j h := Fin.ext (by have := congrArg Fin.val (P.inj h); dsimp only at this; omega)
  adj i := by
    have hi0 : i.1 < n - k := by have h := i.2; omega
    have hlt : k + i.1 < n := by
      have h1 := Nat.add_lt_add_left hi0 k
      rwa [Nat.add_sub_of_le hk] at h1
    have h := P.adj ⟨k + i.1, hlt⟩
    convert h using 2 <;> exact Fin.ext (by simp [Nat.add_assoc])

private def k9_glue2 {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {k1 k2 : ℕ} (Q1 : PathVec H k1) (Q2 : PathVec H k2) (a b : W)
    (ha1 : ∀ i, Q1.f i ≠ a) (ha2 : ∀ j, Q2.f j ≠ a)
    (hb1 : ∀ i, Q1.f i ≠ b) (hb2 : ∀ j, Q2.f j ≠ b)
    (hab : a ≠ b)
    (hdisj : ∀ i j, Q1.f i ≠ Q2.f j)
    (h1 : H.Adj (Q1.f (Fin.last k1)) a) (h2 : H.Adj a b) (h3 : H.Adj b (Q2.f 0)) :
    PathVec H (k1 + 2 + 1 + k2) := by
  let A : PathVec H (k1 + 1) := Q1.snocTail a ha1 h1
  have hAb : ∀ i, A.f i ≠ b := by
    intro i
    by_cases hi : i.1 ≤ k1
    · have h : A.f i = Q1.f ⟨i.1, by omega⟩ := by
        simp only [A, PathVec.snocTail, hi, ↓reduceDIte]
      rw [h]; exact hb1 _
    · have h : A.f i = a := by
        simp only [A, PathVec.snocTail, hi, ↓reduceDIte]
      rw [h]; exact hab
  have hAend : H.Adj (A.f (Fin.last (k1 + 1))) b := by
    have hk : ¬ (Fin.last (k1 + 1)).1 ≤ k1 := by simp [Fin.last]
    have h : A.f (Fin.last (k1 + 1)) = a := by
      simp only [A, PathVec.snocTail, hk, ↓reduceDIte]
    rw [h]; exact h2
  let B : PathVec H (k1 + 2) := A.snocTail b hAb hAend
  have hdisjB : ∀ i j, B.f i ≠ Q2.f j := by
    intro i j
    by_cases hi : i.1 ≤ k1 + 1
    · have h : B.f i = A.f ⟨i.1, by omega⟩ := by
        simp only [B, PathVec.snocTail, hi, ↓reduceDIte]
      rw [h]
      by_cases hj : i.1 ≤ k1
      · have h2' : A.f ⟨i.1, by omega⟩ = Q1.f ⟨i.1, by omega⟩ := by
          simp only [A, PathVec.snocTail, hj, ↓reduceDIte]
        rw [h2']; exact hdisj _ _
      · have h2' : A.f ⟨i.1, by omega⟩ = a := by
          simp only [A, PathVec.snocTail, hj, ↓reduceDIte]
        rw [h2']; exact (ha2 j).symm
    · have h : B.f i = b := by
        simp only [B, PathVec.snocTail, hi, ↓reduceDIte]
      rw [h]; exact (hb2 j).symm
  have hBend : H.Adj (B.f (Fin.last (k1 + 2))) (Q2.f 0) := by
    have hk : ¬ (Fin.last (k1 + 2)).1 ≤ k1 + 1 := by simp [Fin.last]
    have h : B.f (Fin.last (k1 + 2)) = b := by
      simp only [B, PathVec.snocTail, hk, ↓reduceDIte]
    rw [h]; exact h3
  exact B.appendEdge Q2 hdisjB hBend

private lemma k9_reachIn_refl {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} {C : Finset W} {u : W} (hu : u ∈ C) : ReachIn H C u u :=
  ⟨.nil, by simp [hu]⟩

private lemma k9_reachIn_of_adj {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} {C : Finset W} {x a : W}
    (hxC : x ∈ C) (haC : a ∈ C) (h : H.Adj x a) : ReachIn H C x a := by
  refine ⟨SimpleGraph.Walk.cons h SimpleGraph.Walk.nil, ?_⟩
  intro y hy
  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons] at hy
  rcases hy with rfl | hy
  · exact hxC
  · simp_all

/-- The star witness property of a vertex. -/
def K9Star {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (a : W) : Prop :=
  H.degree a = 3 ∧ ∀ x : W, 4 ≤ H.degree x → H.Adj x a ∨ ∃ t : W, H.Adj a t ∧ H.Adj x t

private lemma k9_exists_outside {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} (hcard : Fintype.card W = 9)
    {k : ℕ} (P : PathVec H k) (hk : k ≤ 7) :
    ∃ w : W, w ∉ Set.range P.f := by
  by_contra hcon
  push Not at hcon
  have hsub : (Finset.univ : Finset W) ⊆ Finset.univ.image P.f := by
    intro x _
    obtain ⟨i, hi⟩ := hcon x
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_univ, hcard, Finset.card_image_of_injective _ (fun i j h => P.inj h),
    Finset.card_univ, Fintype.card_fin] at h1
  omega

private lemma k9_exists_two_outside {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} (hcard : Fintype.card W = 9)
    {k : ℕ} (P : PathVec H k) (hk : k = 6) :
    ∃ u w : W, u ∉ Set.range P.f ∧ w ∉ Set.range P.f ∧ u ≠ w := by
  obtain ⟨w, hw⟩ := k9_exists_outside hcard P (by omega)
  by_cases hex : ∃ u, u ∉ Set.range P.f ∧ u ≠ w
  · obtain ⟨u, hu, huw⟩ := hex
    exact ⟨u, w, hu, hw, huw⟩
  · exfalso
    push Not at hex
    have hsub : (Finset.univ : Finset W) ⊆ Finset.univ.image P.f ∪ {w} := by
      intro x _
      by_cases hx : x ∈ Set.range P.f
      · obtain ⟨i, hi⟩ := hx
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
      · rw [hex x hx]
        exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
    have h1 := Finset.card_le_card hsub
    have h2 : (Finset.univ.image P.f ∪ {w} : Finset W).card ≤ (Finset.univ.image P.f).card + 1 := by
      refine (Finset.card_union_le _ _).trans ?_
      simp
    rw [Finset.card_univ, hcard] at h1
    rw [Finset.card_image_of_injective _ (fun i j h => P.inj h), Finset.card_univ,
      Fintype.card_fin] at h2
    omega

/-! ### Star vertex from a longest path of length `7` -/

set_option maxHeartbeats 1000000 in
lemma k9_star_k7 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 9) (hmin : ∀ x, 3 ≤ H.degree x)
    (hno : ∀ Q : PathVec H 8, False)
    (P : PathVec H 7) (hmax : ∀ k', PathVec H k' → k' ≤ 7)
    (w : W) (hw : w ∉ Set.range P.f) :
    K9Star H w := by
  classical
  have hrange : Finset.univ.image P.f = Finset.univ.erase w := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_erase.mpr ⟨fun h => hw ⟨i, h⟩, Finset.mem_univ _⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, hcard,
        Finset.card_image_of_injective _ (fun i j h => P.inj h), Finset.card_univ,
        Fintype.card_fin]
  have hmem_of_ne : ∀ x : W, x ≠ w → ∃ i : Fin 8, P.f i = x := by
    intro x hx
    have hx' : x ∈ Finset.univ.image P.f := by
      rw [hrange]; exact Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hx'
    exact ⟨i, hi⟩
  let T : Finset (Fin 8) := Finset.univ.filter (fun i => H.Adj (P.f i) w)
  have hTmem : ∀ i : Fin 8, i ∈ T ↔ H.Adj (P.f i) w := by
    intro i; simp [T]
  have hT0 : (0 : Fin 8) ∉ T := by
    rw [hTmem]
    exact max_path_not_adj_outside_start P hmax hw
  have hT7 : (7 : Fin 8) ∉ T := by
    rw [hTmem]
    have hw' : w ∉ Set.range P.reverse.f := fun ⟨t, ht⟩ => hw ⟨t.rev, ht⟩
    have h := max_path_not_adj_outside_start P.reverse hmax hw'
    rw [PathVec.reverse_zero] at h
    simpa [Fin.last] using h
  have hTsub : ∀ i ∈ T, 1 ≤ i.1 ∧ i.1 ≤ 6 := by
    intro i hi
    rw [hTmem] at hi
    constructor
    · by_contra h; push Not at h
      have hi0 : i = 0 := Fin.ext (by omega)
      rw [hi0] at hi
      exact hT0 ((hTmem 0).mpr hi)
    · by_contra h; push Not at h
      have hi7 : i = (7 : Fin 8) := Fin.ext (by omega)
      rw [hi7] at hi
      exact hT7 ((hTmem (7 : Fin 8)).mpr hi)
  have hTno : ∀ i ∈ T, ∀ j ∈ T, i.1 + 1 = j.1 → False := by
    intro i hi j hj hij
    have hi1 : 1 ≤ i.1 := (hTsub i hi).1
    have hik : i.1 < 7 := by have := (hTsub j hj).2; omega
    rw [hTmem] at hi hj
    have hj' : H.Adj (P.f ⟨i.1 + 1, by omega⟩) w := by
      have e : j = ⟨i.1 + 1, by omega⟩ := Fin.ext hij.symm
      rw [e] at hj
      exact hj
    exact hno (k9_path_insert2 P w hw i hi1 hik hi hj')
  have hTle : T.card ≤ 3 := k9_card_le_three_T T hTsub hTno
  have hNw : H.neighborFinset w ⊆ T.image P.f := by
    intro y hy
    rw [H.mem_neighborFinset] at hy
    have hyw : y ≠ w := by
      intro h; rw [h] at hy; exact H.loopless.irrefl w hy
    obtain ⟨i, hi⟩ := hmem_of_ne y hyw
    exact Finset.mem_image.mpr ⟨i, (hTmem i).mpr (by rw [hi]; exact hy.symm), hi⟩
  have hdwle : H.degree w ≤ T.card := by
    have h1 := Finset.card_le_card hNw
    rw [Finset.card_image_of_injective _ (fun i j h => P.inj h)] at h1
    rwa [SimpleGraph.card_neighborFinset_eq_degree] at h1
  have hTcard : T.card = 3 := by have := hmin w; omega
  have hdegw : H.degree w = 3 := by have := hmin w; omega
  have hTdom : ∀ j : Fin 8, 1 ≤ j.1 → j.1 ≤ 6 →
      j ∈ T ∨ (∃ i ∈ T, i.1 + 1 = j.1) ∨ (∃ i ∈ T, j.1 + 1 = i.1) :=
    fun j hj1 hj6 => k9_T_dom T hTsub hTno hTcard j hj1 hj6
  have h07 : ¬ H.Adj (P.f 0) (P.f (Fin.last 7)) := by
    have hne : T.Nonempty := Finset.card_pos.mp (by rw [hTcard]; norm_num)
    obtain ⟨m, hm⟩ := hne
    have hm1 : 1 ≤ m.1 := (hTsub m hm).1
    have hm7 : m.1 < 7 := by have := (hTsub m hm).2; omega
    exact max_path_not_adj_ends P hmax hw hm1 hm7 ((hTmem m).mp hm)
  let A1 : Finset (Fin 8) := Finset.univ.filter (fun i => H.Adj (P.f 0) (P.f i))
  have hA1mem : ∀ i : Fin 8, i ∈ A1 ↔ H.Adj (P.f 0) (P.f i) := by
    intro i; simp [A1]
  have hA1sub : ∀ i ∈ A1, 1 ≤ i.1 ∧ i.1 ≤ 6 := by
    intro i hi
    rw [hA1mem] at hi
    constructor
    · by_contra h; push Not at h
      have hi0 : i = 0 := Fin.ext (by omega)
      rw [hi0] at hi
      exact H.loopless.irrefl (P.f 0) hi
    · by_contra h; push Not at h
      have hi7 : i = (7 : Fin 8) := Fin.ext (by omega)
      rw [hi7] at hi
      exact h07 (by simpa [Fin.last] using hi)
  have hA1ge : H.degree (P.f 0) ≤ A1.card := by
    have hNsub : H.neighborFinset (P.f 0) ⊆ A1.image P.f := by
      intro y hy
      rw [H.mem_neighborFinset] at hy
      have hyw : y ≠ w := by
        intro h; rw [h] at hy; exact hT0 ((hTmem 0).mpr hy)
      obtain ⟨i, hi⟩ := hmem_of_ne y hyw
      exact Finset.mem_image.mpr ⟨i, (hA1mem i).mpr (by rw [hi]; exact hy), hi⟩
    have h1 := Finset.card_le_card hNsub
    rw [Finset.card_image_of_injective _ (fun i j h => P.inj h)] at h1
    rwa [SimpleGraph.card_neighborFinset_eq_degree] at h1
  let B2 : Finset (Fin 8) := Finset.univ.filter (fun i => H.Adj (P.f i) (P.f (Fin.last 7)))
  have hB2mem : ∀ i : Fin 8, i ∈ B2 ↔ H.Adj (P.f i) (P.f (Fin.last 7)) := by
    intro i; simp [B2]
  have hT7' : ¬ H.Adj (P.f (Fin.last 7)) w := by
    intro hh
    exact hT7 ((hTmem (7 : Fin 8)).mpr (by simpa [Fin.last] using hh))
  have hB2sub : ∀ i ∈ B2, 1 ≤ i.1 ∧ i.1 ≤ 6 := by
    intro i hi
    rw [hB2mem] at hi
    constructor
    · by_contra h; push Not at h
      have hi0 : i = 0 := Fin.ext (by omega)
      rw [hi0] at hi
      exact h07 hi
    · by_contra h; push Not at h
      have hi7 : i = Fin.last 7 := Fin.ext (by simp [Fin.last]; omega)
      rw [hi7] at hi
      exact H.loopless.irrefl (P.f (Fin.last 7)) hi
  have hB2ge : H.degree (P.f (Fin.last 7)) ≤ B2.card := by
    have hNsub : H.neighborFinset (P.f (Fin.last 7)) ⊆ B2.image P.f := by
      intro y hy
      rw [H.mem_neighborFinset] at hy
      have hyw : y ≠ w := by
        intro h; rw [h] at hy; exact hT7' hy
      obtain ⟨i, hi⟩ := hmem_of_ne y hyw
      exact Finset.mem_image.mpr ⟨i, (hB2mem i).mpr (by rw [hi]; exact hy.symm), hi⟩
    have h1 := Finset.card_le_card hNsub
    rw [Finset.card_image_of_injective _ (fun i j h => P.inj h)] at h1
    rwa [SimpleGraph.card_neighborFinset_eq_degree] at h1
  refine ⟨hdegw, ?_⟩
  intro x hx
  by_cases hxw : x = w
  · rw [hxw] at hx; omega
  · obtain ⟨j, hjx⟩ := hmem_of_ne x hxw
    rw [← hjx] at hx ⊢
    by_cases hj0 : j.1 = 0
    · have hj : j = 0 := Fin.ext hj0
      rw [hj] at hx ⊢
      right
      have h4 : 4 ≤ A1.card := le_trans hx hA1ge
      let U : Finset (Fin 8) := Finset.univ.filter (fun i : Fin 8 => 1 ≤ i.1 ∧ i.1 ≤ 6)
      have hTU : T ⊆ U := by
        intro i hi
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hTsub i hi
      have hUc : U.card = 6 := by decide
      have hinter : ∃ i, i ∈ A1 ∧ i ∈ T := by
        by_contra hcon
        push Not at hcon
        have hA1U : A1 ⊆ U \ T := by
          intro i hi
          exact Finset.mem_sdiff.mpr ⟨by
            simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hA1sub i hi, fun h => hcon i hi h⟩
        have h1 := Finset.card_le_card hA1U
        rw [Finset.card_sdiff_of_subset hTU] at h1
        omega
      obtain ⟨i, hiA1, hiT⟩ := hinter
      exact ⟨P.f i, ((hTmem i).mp hiT).symm, (hA1mem i).mp hiA1⟩
    · by_cases hj7 : j.1 = 7
      · have hj : j = Fin.last 7 := Fin.ext (by simp [Fin.last]; omega)
        rw [hj] at hx ⊢
        right
        have h4 : 4 ≤ B2.card := le_trans hx hB2ge
        let U : Finset (Fin 8) := Finset.univ.filter (fun i : Fin 8 => 1 ≤ i.1 ∧ i.1 ≤ 6)
        have hTU : T ⊆ U := by
          intro i hi
          simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hTsub i hi
        have hUc : U.card = 6 := by decide
        have hinter : ∃ i, i ∈ B2 ∧ i ∈ T := by
          by_contra hcon
          push Not at hcon
          have hB2U : B2 ⊆ U \ T := by
            intro i hi
            exact Finset.mem_sdiff.mpr ⟨by
              simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
              exact hB2sub i hi, fun h => hcon i hi h⟩
          have h1 := Finset.card_le_card hB2U
          rw [Finset.card_sdiff_of_subset hTU] at h1
          omega
        obtain ⟨i, hiB2, hiT⟩ := hinter
        exact ⟨P.f i, ((hTmem i).mp hiT).symm, ((hB2mem i).mp hiB2).symm⟩
      · have hj1 : 1 ≤ j.1 := by omega
        have hj6 : j.1 ≤ 6 := by omega
        rcases hTdom j hj1 hj6 with hjT | ⟨i, hiT, hij⟩ | ⟨i, hiT, hji⟩
        · left
          exact (hTmem j).mp hjT
        · right
          refine ⟨P.f i, ((hTmem i).mp hiT).symm, ?_⟩
          have e1 : (⟨i.1, by omega⟩ : Fin 7).castSucc = i := Fin.ext rfl
          have e2 : (⟨i.1, by omega⟩ : Fin 7).succ = j := Fin.ext (by simp; omega)
          have h := P.adj ⟨i.1, by omega⟩
          rw [e1, e2] at h
          exact h.symm
        · right
          refine ⟨P.f i, ((hTmem i).mp hiT).symm, ?_⟩
          have e1 : (⟨j.1, by omega⟩ : Fin 7).castSucc = j := Fin.ext rfl
          have e2 : (⟨j.1, by omega⟩ : Fin 7).succ = i := Fin.ext (by simp; omega)
          have h := P.adj ⟨j.1, by omega⟩
          rw [e1, e2] at h
          exact h

/-! ### Star vertex from a longest path of length `6` -/

set_option maxHeartbeats 2000000 in
lemma k9_star_k6 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 9) (hmin : ∀ x, 3 ≤ H.degree x)
    (hno : ∀ Q : PathVec H 8, False)
    (P : PathVec H 6) (hmax : ∀ k', PathVec H k' → k' ≤ 6)
    (u w : W) (hu : u ∉ Set.range P.f) (hw : w ∉ Set.range P.f) (huw : u ≠ w) :
    ∃ a : W, K9Star H a := by
  classical
  have hrange : Finset.univ.image P.f = (Finset.univ.erase u).erase w := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_erase.mpr ⟨fun h => hw ⟨i, h⟩,
        Finset.mem_erase.mpr ⟨fun h => hu ⟨i, h⟩, Finset.mem_univ _⟩⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huw.symm, Finset.mem_univ w⟩),
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard,
        Finset.card_image_of_injective _ (fun i j h => P.inj h), Finset.card_univ,
        Fintype.card_fin]
  have hmem_of_ne : ∀ x : W, x ≠ u → x ≠ w → ∃ i : Fin 7, P.f i = x := by
    intro x hxu hxw
    have hx' : x ∈ Finset.univ.image P.f := by
      rw [hrange]
      exact Finset.mem_erase.mpr ⟨hxw, Finset.mem_erase.mpr ⟨hxu, Finset.mem_univ _⟩⟩
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hx'
    exact ⟨i, hi⟩
  let Su : Finset (Fin 7) := Finset.univ.filter (fun i => H.Adj (P.f i) u)
  have hSumem : ∀ i : Fin 7, i ∈ Su ↔ H.Adj (P.f i) u := by
    intro i; simp [Su]
  let Sw : Finset (Fin 7) := Finset.univ.filter (fun i => H.Adj (P.f i) w)
  have hSwmem : ∀ i : Fin 7, i ∈ Sw ↔ H.Adj (P.f i) w := by
    intro i; simp [Sw]
  have hSu0 : (0 : Fin 7) ∉ Su := by
    rw [hSumem]
    exact max_path_not_adj_outside_start P hmax hu
  have hSu6 : (6 : Fin 7) ∉ Su := by
    rw [hSumem]
    have hu' : u ∉ Set.range P.reverse.f := fun ⟨t, ht⟩ => hu ⟨t.rev, ht⟩
    have h := max_path_not_adj_outside_start P.reverse hmax hu'
    rw [PathVec.reverse_zero] at h
    simpa [Fin.last] using h
  have hSw0 : (0 : Fin 7) ∉ Sw := by
    rw [hSwmem]
    exact max_path_not_adj_outside_start P hmax hw
  have hSw6 : (6 : Fin 7) ∉ Sw := by
    rw [hSwmem]
    have hw' : w ∉ Set.range P.reverse.f := fun ⟨t, ht⟩ => hw ⟨t.rev, ht⟩
    have h := max_path_not_adj_outside_start P.reverse hmax hw'
    rw [PathVec.reverse_zero] at h
    simpa [Fin.last] using h
  have hSusub : ∀ i ∈ Su, 1 ≤ i.1 ∧ i.1 ≤ 5 := by
    intro i hi
    rw [hSumem] at hi
    constructor
    · by_contra h; push Not at h
      have hi0 : i = 0 := Fin.ext (by omega)
      rw [hi0] at hi
      exact hSu0 ((hSumem 0).mpr hi)
    · by_contra h; push Not at h
      have hi6 : i = (6 : Fin 7) := Fin.ext (by omega)
      rw [hi6] at hi
      exact hSu6 ((hSumem 6).mpr hi)
  have hSwsub : ∀ i ∈ Sw, 1 ≤ i.1 ∧ i.1 ≤ 5 := by
    intro i hi
    rw [hSwmem] at hi
    constructor
    · by_contra h; push Not at h
      have hi0 : i = 0 := Fin.ext (by omega)
      rw [hi0] at hi
      exact hSw0 ((hSwmem 0).mpr hi)
    · by_contra h; push Not at h
      have hi6 : i = (6 : Fin 7) := Fin.ext (by omega)
      rw [hi6] at hi
      exact hSw6 ((hSwmem 6).mpr hi)
  have hSuind : ∀ i ∈ Su, ∀ j ∈ Su, i.1 + 1 = j.1 → False := by
    intro i hi j hj hij
    have hi1 : 1 ≤ i.1 := (hSusub i hi).1
    have hi4 : i.1 ≤ 4 := by have := (hSusub j hj).2; omega
    rw [hSumem] at hi hj
    have hj' : H.Adj (P.f ⟨i.1 + 1, by omega⟩) u := by
      have e : j = ⟨i.1 + 1, by omega⟩ := Fin.ext hij.symm
      rw [e] at hj
      exact hj
    exact absurd (hmax 7 (k9_path_insert2 P u hu i hi1 (by omega) hi hj')) (by norm_num)
  have hSwind : ∀ i ∈ Sw, ∀ j ∈ Sw, i.1 + 1 = j.1 → False := by
    intro i hi j hj hij
    have hi1 : 1 ≤ i.1 := (hSwsub i hi).1
    have hi4 : i.1 ≤ 4 := by have := (hSwsub j hj).2; omega
    rw [hSwmem] at hi hj
    have hj' : H.Adj (P.f ⟨i.1 + 1, by omega⟩) w := by
      have e : j = ⟨i.1 + 1, by omega⟩ := Fin.ext hij.symm
      rw [e] at hj
      exact hj
    exact absurd (hmax 7 (k9_path_insert2 P w hw i hi1 (by omega) hi hj')) (by norm_num)
  have hu' : ∀ i : Fin 7, P.f i ≠ u := fun i h => hu ⟨i, h⟩
  have hw' : ∀ i : Fin 7, P.f i ≠ w := fun i h => hw ⟨i, h⟩
  by_cases huw' : H.Adj u w
  · exfalso
    have hdu_le : H.degree u ≤ Su.card + 1 := by
      have hNsub : H.neighborFinset u ⊆ Su.image P.f ∪ {w} := by
        intro y hy
        rw [H.mem_neighborFinset] at hy
        by_cases hyw : y = w
        · exact Finset.mem_union_right _ (by simp [hyw])
        · have hyu : y ≠ u := by intro h; rw [h] at hy; exact H.loopless.irrefl u hy
          obtain ⟨i, hi⟩ := hmem_of_ne y hyu hyw
          exact Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨i, (hSumem i).mpr (by rw [hi]; exact hy.symm), hi⟩)
      have h1 := Finset.card_le_card hNsub
      have h2 : (Su.image P.f ∪ {w} : Finset W).card ≤ Su.card + 1 := by
        refine (Finset.card_union_le _ _).trans ?_
        rw [Finset.card_image_of_injective _ (fun i j h => P.inj h)]
        simp
      rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
      omega
    have hdw_le : H.degree w ≤ Sw.card + 1 := by
      have hNsub : H.neighborFinset w ⊆ Sw.image P.f ∪ {u} := by
        intro y hy
        rw [H.mem_neighborFinset] at hy
        by_cases hyu : y = u
        · exact Finset.mem_union_right _ (by simp [hyu])
        · have hyw : y ≠ w := by intro h; rw [h] at hy; exact H.loopless.irrefl w hy
          obtain ⟨i, hi⟩ := hmem_of_ne y hyu hyw
          exact Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨i, (hSwmem i).mpr (by rw [hi]; exact hy.symm), hi⟩)
      have h1 := Finset.card_le_card hNsub
      have h2 : (Sw.image P.f ∪ {u} : Finset W).card ≤ Sw.card + 1 := by
        refine (Finset.card_union_le _ _).trans ?_
        rw [Finset.card_image_of_injective _ (fun i j h => P.inj h)]
        simp
      rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
      omega
    have hSu2 : 2 ≤ Su.card := by have := hmin u; omega
    have hSw2 : 2 ≤ Sw.card := by have := hmin w; omega
    have h5u : (5 : Fin 7) ∉ Su := by
      intro h5
      have hdu : H.Adj (P.f 5) u := (hSumem 5).mp h5
      have e : (k9_take P 5 (by norm_num)).f (Fin.last 5) = P.f 5 := by
        simp only [k9_take, Fin.last]
        congr 1
      have h1 : H.Adj ((k9_take P 5 (by norm_num)).f (Fin.last 5)) u := by
        rw [e]; exact hdu
      have ha : u ∉ Set.range (k9_take P 5 (by norm_num)).f := by
        intro hx
        obtain ⟨i, hi⟩ := hx
        exact hu' ⟨i.1, by omega⟩ hi
      have hb : w ∉ Set.range (k9_take P 5 (by norm_num)).f := by
        intro hx
        obtain ⟨i, hi⟩ := hx
        exact hw' ⟨i.1, by omega⟩ hi
      have h := k9_path_append2 (k9_take P 5 (by norm_num)) u w ha hb huw h1 huw'
      exact absurd (hmax 7 h) (by norm_num)
    have h5w : (5 : Fin 7) ∉ Sw := by
      intro h5
      have hdw : H.Adj (P.f 5) w := (hSwmem 5).mp h5
      have e : (k9_take P 5 (by norm_num)).f (Fin.last 5) = P.f 5 := by
        simp only [k9_take, Fin.last]
        congr 1
      have h1 : H.Adj ((k9_take P 5 (by norm_num)).f (Fin.last 5)) w := by
        rw [e]; exact hdw
      have ha : w ∉ Set.range (k9_take P 5 (by norm_num)).f := by
        intro hx
        obtain ⟨i, hi⟩ := hx
        exact hw' ⟨i.1, by omega⟩ hi
      have hb : u ∉ Set.range (k9_take P 5 (by norm_num)).f := by
        intro hx
        obtain ⟨i, hi⟩ := hx
        exact hu' ⟨i.1, by omega⟩ hi
      have h := k9_path_append2 (k9_take P 5 (by norm_num)) w u ha hb huw.symm h1 huw'.symm
      exact absurd (hmax 7 h) (by norm_num)
    have hSu4 : ∀ i ∈ Su, 1 ≤ i.1 ∧ i.1 ≤ 4 := by
      intro i hi
      have h1 := (hSusub i hi).1
      have h2 := (hSusub i hi).2
      have hne : i.1 ≠ 5 := fun h =>
        h5u (by rw [show (5 : Fin 7) = i from Fin.ext h.symm]; exact hi)
      omega
    have hSw4 : ∀ i ∈ Sw, 1 ≤ i.1 ∧ i.1 ≤ 4 := by
      intro i hi
      have h1 := (hSwsub i hi).1
      have h2 := (hSwsub i hi).2
      have hne : i.1 ≠ 5 := fun h =>
        h5w (by rw [show (5 : Fin 7) = i from Fin.ext h.symm]; exact hi)
      omega
    have hstair1 : ∀ i ∈ Su, ∀ j ∈ Sw, i.1 + 1 = j.1 → False := by
      intro i hi j hj hij
      have hi1 : 1 ≤ i.1 := (hSusub i hi).1
      have hik : i.1 < 6 := by have := (hSwsub j hj).2; omega
      rw [hSumem] at hi
      rw [hSwmem] at hj
      have h3 : H.Adj w (P.f ⟨i.1 + 1, by omega⟩) := by
        have e : j = ⟨i.1 + 1, by omega⟩ := Fin.ext hij.symm
        rw [e] at hj
        exact hj.symm
      exact absurd (hmax 7 (k9_path_insert3 P u w hu hw huw i hi1 hik hi huw' h3)) (by norm_num)
    have hstair2 : ∀ i ∈ Sw, ∀ j ∈ Su, i.1 + 1 = j.1 → False := by
      intro i hi j hj hij
      have hi1 : 1 ≤ i.1 := (hSwsub i hi).1
      have hik : i.1 < 6 := by have := (hSusub j hj).2; omega
      rw [hSwmem] at hi
      rw [hSumem] at hj
      have h3 : H.Adj u (P.f ⟨i.1 + 1, by omega⟩) := by
        have e : j = ⟨i.1 + 1, by omega⟩ := Fin.ext hij.symm
        rw [e] at hj
        exact hj.symm
      exact absurd (hmax 7 (k9_path_insert3 P w u hw hu huw.symm i hi1 hik hi huw'.symm h3)) (by norm_num)
    have htri := k9_k6_ind Su hSu4 hSuind hSu2
    have htriw := k9_k6_ind Sw hSw4 hSwind hSw2
    have hsame := k9_k6_same Su Sw htri htriw hstair1 hstair2
    rcases htri with h13 | h14 | h24
    · have hSw13 : Sw = {1, 3} := by rw [← hsame]; exact h13
      have h1u : H.Adj (P.f 1) u := (hSumem 1).mp (by rw [h13]; decide)
      have h3w : H.Adj (P.f 3) w := (hSwmem 3).mp (by rw [hSw13]; decide)
      have hA1 : ∀ i, (k9_take P 1 (by norm_num)).f i ≠ u := by
        intro i h
        simp only [k9_take] at h
        exact hu' ⟨i.1, by omega⟩ h
      have hA1' : ∀ i, (k9_take P 1 (by norm_num)).f i ≠ w := by
        intro i h
        simp only [k9_take] at h
        exact hw' ⟨i.1, by omega⟩ h
      have hA2 : ∀ j, (k9_drop P 3 (by norm_num)).f j ≠ u := by
        intro j h
        simp only [k9_drop] at h
        exact hu' ⟨3 + j.1, by omega⟩ h
      have hA2' : ∀ j, (k9_drop P 3 (by norm_num)).f j ≠ w := by
        intro j h
        simp only [k9_drop] at h
        exact hw' ⟨3 + j.1, by omega⟩ h
      have hdj : ∀ i j, (k9_take P 1 (by norm_num)).f i ≠ (k9_drop P 3 (by norm_num)).f j := by
        intro i j h
        simp only [k9_take, k9_drop] at h
        have hv := congrArg Fin.val (P.inj h)
        dsimp only at hv
        omega
      have h1' : H.Adj ((k9_take P 1 (by norm_num)).f (Fin.last 1)) u := by
        have e : (k9_take P 1 (by norm_num)).f (Fin.last 1) = P.f 1 := by
          simp only [k9_take, Fin.last]
          congr 1
        rw [e]; exact h1u
      have h3' : H.Adj w ((k9_drop P 3 (by norm_num)).f 0) := by
        have e : (k9_drop P 3 (by norm_num)).f 0 = P.f 3 := by
          simp only [k9_drop]
          congr 1
        rw [e]; exact h3w.symm
      exact absurd (hmax 7 (k9_glue2 (k9_take P 1 (by norm_num)) (k9_drop P 3 (by norm_num))
        u w hA1 hA2 hA1' hA2' huw hdj h1' huw' h3')) (by norm_num)
    · have hSw14 : Sw = {1, 4} := by rw [← hsame]; exact h14
      have h1u : H.Adj (P.f 1) u := (hSumem 1).mp (by rw [h14]; decide)
      have h4w : H.Adj (P.f 4) w := (hSwmem 4).mp (by rw [hSw14]; decide)
      let Q1 : PathVec H 2 := (k9_take (k9_drop P 1 (by norm_num)) 2 (by norm_num)).reverse
      let Q2 : PathVec H (6 - 4) := k9_drop P 4 (by norm_num)
      have ha1 : ∀ i, Q1.f i ≠ u := by
        intro i h
        have h' : P.f ⟨1 + (i.rev).1, by omega⟩ = u := by
          simpa [Q1, k9_take, k9_drop, PathVec.reverse] using h
        exact hu' ⟨1 + (i.rev).1, by omega⟩ h'
      have ha2 : ∀ j, Q2.f j ≠ u := by
        intro j h
        simp only [Q2, k9_drop] at h
        exact hu' ⟨4 + j.1, by omega⟩ h
      have hb1 : ∀ i, Q1.f i ≠ w := by
        intro i h
        have h' : P.f ⟨1 + (i.rev).1, by omega⟩ = w := by
          simpa [Q1, k9_take, k9_drop, PathVec.reverse] using h
        exact hw' ⟨1 + (i.rev).1, by omega⟩ h'
      have hb2 : ∀ j, Q2.f j ≠ w := by
        intro j h
        simp only [Q2, k9_drop] at h
        exact hw' ⟨4 + j.1, by omega⟩ h
      have hdj : ∀ i j, Q1.f i ≠ Q2.f j := by
        intro i j h
        have h' : P.f ⟨1 + (i.rev).1, by omega⟩ = P.f ⟨4 + j.1, by omega⟩ := by
          simpa [Q1, Q2, k9_take, k9_drop, PathVec.reverse] using h
        have hv := congrArg Fin.val (P.inj h')
        dsimp only at hv
        omega
      have h1' : H.Adj (Q1.f (Fin.last 2)) u := by
        have e : Q1.f (Fin.last 2) = P.f 1 := by
          simp only [Q1, k9_take, k9_drop, PathVec.reverse, Fin.rev, Fin.last]
          norm_num
        rw [e]; exact h1u
      have h3' : H.Adj w (Q2.f 0) := by
        have e : Q2.f 0 = P.f 4 := by
          simp only [Q2, k9_drop]
          congr 1
        rw [e]; exact h4w.symm
      exact absurd (hmax 7 (k9_glue2 Q1 Q2 u w ha1 ha2 hb1 hb2 huw hdj h1' huw' h3')) (by norm_num)
    · have hSw24 : Sw = {2, 4} := by rw [← hsame]; exact h24
      have h2u : H.Adj (P.f 2) u := (hSumem 2).mp (by rw [h24]; decide)
      have h4w : H.Adj (P.f 4) w := (hSwmem 4).mp (by rw [hSw24]; decide)
      let Q1 : PathVec H 2 := k9_take P 2 (by norm_num)
      let Q2 : PathVec H (6 - 4) := k9_drop P 4 (by norm_num)
      have ha1 : ∀ i, Q1.f i ≠ u := by
        intro i h
        simp only [Q1, k9_take] at h
        exact hu' ⟨i.1, by omega⟩ h
      have ha2 : ∀ j, Q2.f j ≠ u := by
        intro j h
        simp only [Q2, k9_drop] at h
        exact hu' ⟨4 + j.1, by omega⟩ h
      have hb1 : ∀ i, Q1.f i ≠ w := by
        intro i h
        simp only [Q1, k9_take] at h
        exact hw' ⟨i.1, by omega⟩ h
      have hb2 : ∀ j, Q2.f j ≠ w := by
        intro j h
        simp only [Q2, k9_drop] at h
        exact hw' ⟨4 + j.1, by omega⟩ h
      have hdj : ∀ i j, Q1.f i ≠ Q2.f j := by
        intro i j h
        simp only [Q1, Q2, k9_take, k9_drop] at h
        have hv := congrArg Fin.val (P.inj h)
        dsimp only at hv
        omega
      have h1' : H.Adj (Q1.f (Fin.last 2)) u := by
        have e : Q1.f (Fin.last 2) = P.f 2 := by
          simp only [Q1, k9_take, Fin.last]
          congr 1
        rw [e]; exact h2u
      have h3' : H.Adj w (Q2.f 0) := by
        have e : Q2.f 0 = P.f 4 := by
          simp only [Q2, k9_drop]
          congr 1
        rw [e]; exact h4w.symm
      exact absurd (hmax 7 (k9_glue2 Q1 Q2 u w ha1 ha2 hb1 hb2 huw hdj h1' huw' h3')) (by norm_num)
  · -- `u ≁ w`: `u` is the star vertex
    have hdu_le : H.degree u ≤ Su.card := by
      have hNsub : H.neighborFinset u ⊆ Su.image P.f := by
        intro y hy
        rw [H.mem_neighborFinset] at hy
        have hyu : y ≠ u := by intro h; rw [h] at hy; exact H.loopless.irrefl u hy
        have hyw : y ≠ w := by intro h; rw [h] at hy; exact huw' hy
        obtain ⟨i, hi⟩ := hmem_of_ne y hyu hyw
        exact Finset.mem_image.mpr ⟨i, (hSumem i).mpr (by rw [hi]; exact hy.symm), hi⟩
      have h1 := Finset.card_le_card hNsub
      rw [Finset.card_image_of_injective _ (fun i j h => P.inj h)] at h1
      rwa [SimpleGraph.card_neighborFinset_eq_degree] at h1
    have hdw_le : H.degree w ≤ Sw.card := by
      have hNsub : H.neighborFinset w ⊆ Sw.image P.f := by
        intro y hy
        rw [H.mem_neighborFinset] at hy
        have hyw : y ≠ w := by intro h; rw [h] at hy; exact H.loopless.irrefl w hy
        have hyu : y ≠ u := by intro h; rw [h] at hy; exact huw' hy.symm
        obtain ⟨i, hi⟩ := hmem_of_ne y hyu hyw
        exact Finset.mem_image.mpr ⟨i, (hSwmem i).mpr (by rw [hi]; exact hy.symm), hi⟩
      have h1 := Finset.card_le_card hNsub
      rw [Finset.card_image_of_injective _ (fun i j h => P.inj h)] at h1
      rwa [SimpleGraph.card_neighborFinset_eq_degree] at h1
    have hSu3 : Su.card = 3 := by
      have hle : Su.card ≤ 3 := k9_card_le_three_S Su hSusub hSuind
      have := hmin u
      omega
    have hSw3 : Sw.card = 3 := by
      have hle : Sw.card ≤ 3 := k9_card_le_three_S Sw hSwsub hSwind
      have := hmin w
      omega
    have hSu135 : Su = {1, 3, 5} := k9_S_eq_135 Su hSusub hSuind hSu3
    have hSw135 : Sw = {1, 3, 5} := k9_S_eq_135 Sw hSwsub hSwind hSw3
    have hdu : H.degree u = 3 := by have := hmin u; omega
    have h1u : H.Adj (P.f 1) u := (hSumem 1).mp (by rw [hSu135]; decide)
    have h3u : H.Adj (P.f 3) u := (hSumem 3).mp (by rw [hSu135]; decide)
    have h5u : H.Adj (P.f 5) u := (hSumem 5).mp (by rw [hSu135]; decide)
    have h1w : H.Adj (P.f 1) w := (hSwmem 1).mp (by rw [hSw135]; decide)
    refine ⟨u, hdu, ?_⟩
    intro x hx
    by_cases hxu : x = u
    · rw [hxu] at hx; omega
    · by_cases hxw : x = w
      · rw [hxw]
        exact Or.inr ⟨P.f 1, h1u.symm, h1w.symm⟩
      · obtain ⟨j, hjx⟩ := hmem_of_ne x hxu hxw
        rw [← hjx] at hx ⊢
        fin_cases j
        · exact Or.inr ⟨P.f 1, h1u.symm, by simpa using P.adj 0⟩
        · exact Or.inl h1u
        · exact Or.inr ⟨P.f 1, h1u.symm, by simpa using (P.adj 1).symm⟩
        · exact Or.inl h3u
        · exact Or.inr ⟨P.f 3, h3u.symm, by simpa using (P.adj 3).symm⟩
        · exact Or.inl h5u
        · exact Or.inr ⟨P.f 5, h5u.symm, by simpa using (P.adj 5).symm⟩

/-! ### The star vertex in the non-traceable case -/

theorem k9_star {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 9) (hconn : H.Connected) (hmin : ∀ x, 3 ≤ H.degree x)
    (hno : ∀ Q : PathVec H 8, False) :
    ∃ a : W, K9Star H a := by
  classical
  have hne : Nonempty W := by
    rw [← Fintype.card_pos_iff]
    omega
  obtain ⟨k, P, hmax⟩ := exists_max_pathVec (G := H)
  have hk6 : 6 ≤ k := k9_max_path_len_ge6 H hconn hcard hmin P hmax
  have hk8 : k ≤ 8 := by
    have h := Fintype.card_le_of_injective P.f P.inj
    simp only [Fintype.card_fin] at h
    omega
  have hk8' : k ≠ 8 := fun h => hno (h ▸ P)
  have hk : k = 6 ∨ k = 7 := by omega
  rcases hk with hk | hk
  · subst hk
    obtain ⟨u, w, hu, hw, huw⟩ := k9_exists_two_outside hcard P (by rfl)
    exact k9_star_k6 H hcard hmin hno P hmax u w hu hw huw
  · subst hk
    obtain ⟨w, hw⟩ := k9_exists_outside hcard P (by omega)
    exact ⟨w, k9_star_k7 H hcard hmin hno P hmax w hw⟩

/-! ### `K9Conc` from a star vertex, and `K9Kernel_proved` -/

theorem k9_nontraceable_case {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 9) (hconn : H.Connected) (hmin : ∀ x, 3 ≤ H.degree x)
    (hno : ∀ Q : PathVec H 8, False) (A : Finset W)
    (hAne : A.Nonempty) (hA3 : ∀ x, H.degree x = 3 → x ∈ A) : K9Conc H A := by
  classical
  obtain ⟨a, hda, hstar⟩ := k9_star H hcard hconn hmin hno
  have haA : a ∈ A := hA3 a hda
  have hNcard : (Finset.univ.filter (fun t : W => H.Adj a t)).card = 3 := by
    rw [← hda, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext x
    simp [SimpleGraph.mem_neighborFinset]
  have hScard : (insert a (Finset.univ.filter (fun t : W => H.Adj a t))).card ≤ 4 := by
    rw [Finset.card_insert_of_notMem (by simp [H.loopless.irrefl a])]
    omega
  refine ⟨insert a (Finset.univ.filter (fun t : W => H.Adj a t)), hScard, ?_, ?_⟩
  · intro x hx
    have haS : a ∈ insert a (Finset.univ.filter (fun t : W => H.Adj a t)) :=
      Finset.mem_insert_self _ _
    have haSA : a ∈ insert a (Finset.univ.filter (fun t : W => H.Adj a t)) ∩ A :=
      Finset.mem_inter.mpr ⟨haS, haA⟩
    rcases Finset.mem_insert.mp hx with hxa | hxF
    · rw [hxa]
      exact ⟨a, haSA, k9_reachIn_refl haS⟩
    · rw [Finset.mem_filter] at hxF
      have hxS : x ∈ insert a (Finset.univ.filter (fun t : W => H.Adj a t)) :=
        Finset.mem_insert_of_mem (Finset.mem_filter.mpr hxF)
      exact ⟨a, haSA, k9_reachIn_of_adj hxS haS hxF.2.symm⟩
  · intro x
    by_cases hxA : x ∈ A
    · exact Or.inl (Finset.mem_union_left _ hxA)
    · right
      have hx4 : 4 ≤ H.degree x := by
        by_contra hlt
        push Not at hlt
        have h3 : H.degree x = 3 := by have := hmin x; omega
        exact hxA (hA3 x h3)
      rcases hstar x hx4 with hxa | ⟨t, hat, hxt⟩
      · exact ⟨a, Finset.mem_insert_self _ _, hxa⟩
      · exact ⟨t, Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hat⟩), hxt⟩

theorem K9Kernel_proved.{w} : K9Kernel.{w} :=
  K9Kernel_of_nontraceable k9_nontraceable_case

#print axioms WOWII190.k9_max_path_len_ge6
#print axioms WOWII190.k9_star
#print axioms WOWII190.k9_star_k7
#print axioms WOWII190.k9_star_k6
#print axioms WOWII190.k9_nontraceable_case
#print axioms WOWII190.K9Kernel_proved

end WOWII190
