import WOWII190.R38_S4_K1_NotUZ7
import WOWII190.R38_S4_K1_NotUZ8
import WOWII190.R38_S4_K1_NotUZ9
import WOWII190.R38_Posa_Rotation

/-!
# `R38_S4_K1_NotUZ10.lean` — toward `K9Kernel_proved` (session 4)

Reusable bridge lemmas for the **traceable** branch of `K9Kernel`:

* `k9A2_mem_iff_notMem` : `p ∈ k9A2 ↔ p ∉ k9A1` (the partition `{0..6} = A1 ⊔ A2`).
* `k9_adj8_iff` : for `i ∈ 0..6`, `v_i ~ v_8 ↔ ¬ (v_0 ~ v_{i+1})`.
* `k9_adj7_8` : `v_7 ~ v_8` (path edge).
* `k9_rotL_clause` / `k9_rotR_clause` : the **swap-free clause** for a single Pósa
  rotation, in terms of the base path `Q` indices (left rotation at `j`,
  right rotation at `j`), obtained from `k9A_disjoint` applied to the rotated path.

0 sorry, no custom axioms, no `native_decide`.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

/-! ### Partition complement and adjacency characterisation -/

lemma k9A2_mem_iff_notMem {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 9) (hmin : ∀ x, 3 ≤ H.degree x)
    (A : Finset W) (hAne : A.Nonempty) (hA3 : ∀ x, H.degree x = 3 → x ∈ A)
    (hnoend : ∀ Q : PathVec H 8, Q.f 0 ∉ A ∧ Q.f (Fin.last 8) ∉ A)
    (Q : PathVec H 8) (p : Fin 7) :
    p ∈ k9A2 H Q ↔ p ∉ k9A1 H Q := by
  constructor
  · intro h2 h1
    exact Finset.disjoint_left.mp (k9A_disjoint H hcard A hAne hnoend Q) h1 h2
  · intro h1
    have hu : p ∈ k9A1 H Q ∪ k9A2 H Q := by
      rw [k9A_union H hcard hmin A hAne hA3 hnoend Q]
      exact Finset.mem_univ p
    exact (Finset.mem_union.mp hu).resolve_left h1

/-- For `p : Fin 7` (index `i = p` in `0..6`), `v_i ~ v_8` iff `v_0 ≁ v_{i+1}`. -/
lemma k9_adj8_iff {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 9) (hmin : ∀ x, 3 ≤ H.degree x)
    (A : Finset W) (hAne : A.Nonempty) (hA3 : ∀ x, H.degree x = 3 → x ∈ A)
    (hnoend : ∀ Q : PathVec H 8, Q.f 0 ∉ A ∧ Q.f (Fin.last 8) ∉ A)
    (Q : PathVec H 8) (p : Fin 7) :
    H.Adj (Q.f ⟨p.1, by omega⟩) (Q.f (Fin.last 8)) ↔
      ¬ H.Adj (Q.f 0) (Q.f ⟨p.1 + 1, by omega⟩) := by
  rw [← k9A2_mem_iff H Q p,
    k9A2_mem_iff_notMem H hcard hmin A hAne hA3 hnoend Q p, k9A1_mem_iff H Q p]

/-- The path edge `v_7 ~ v_8`. -/
lemma k9_adj7_8 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (Q : PathVec H 8) :
    H.Adj (Q.f ⟨7, by omega⟩) (Q.f (Fin.last 8)) := by
  have h := Q.adj ⟨7, by omega⟩
  convert h using 2 <;> (apply Fin.ext; simp [Fin.last])

/-- The path edge `v_i ~ v_{i+1}` for `i ∈ 0..7`. -/
lemma k9_path_adj {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (Q : PathVec H 8) (i : ℕ) (hi : i < 8) :
    H.Adj (Q.f ⟨i, by omega⟩) (Q.f ⟨i + 1, by omega⟩) := by
  have h := Q.adj ⟨i, hi⟩
  convert h using 2 <;> (apply Fin.ext; simp)

/-! ### The swap-free clause of a left rotation -/

/-- **Left-rotation swap-free clause.**  In terms of the base path `Q`, the rotated
path `rotateLeftPath Q j` (`2 ≤ j < 9`, `v_0 ~ v_j`) has no swap `A1 ∩ A2 = ∅`,
i.e. it is not the case that `v_{j-1} ~ v_{π(p+1)}` and `v_{π(p)} ~ v_8`, where
`π(t) = j-1-t` for `t ≤ j-1` and `π(t) = t` otherwise. -/
lemma k9_rotL_clause {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 9) (hmin : ∀ x, 3 ≤ H.degree x)
    (A : Finset W) (hAne : A.Nonempty) (hA3 : ∀ x, H.degree x = 3 → x ∈ A)
    (hnoend : ∀ Q : PathVec H 8, Q.f 0 ∉ A ∧ Q.f (Fin.last 8) ∉ A)
    (Q : PathVec H 8) (j : ℕ) (hj2 : 2 ≤ j) (hj9 : j < 9)
    (hadj : H.Adj (Q.f 0) (Q.f ⟨j, hj9⟩)) (p : Fin 7) :
    ¬ ( H.Adj (Q.f ⟨j - 1, by omega⟩)
          (Q.f ⟨if p.1 + 1 ≤ j - 1 then j - 1 - (p.1 + 1) else p.1 + 1,
            by split_ifs <;> omega⟩)
        ∧ H.Adj (Q.f ⟨if p.1 ≤ j - 1 then j - 1 - p.1 else p.1,
              by split_ifs <;> omega⟩)
            (Q.f (Fin.last 8)) ) := by
  intro hcon
  obtain ⟨h1, h2⟩ := hcon
  let i9 : Fin 9 := ⟨j, hj9⟩
  have hi9 : 2 ≤ i9.1 := hj2
  let P : PathVec H 8 := rotateLeftPath Q i9 hi9 hadj
  have e0 : P.f 0 = Q.f ⟨j - 1, by omega⟩ := rotateLeftPath_f0 Q i9 hi9 hadj
  have e1 : P.f (⟨p.1 + 1, by omega⟩ : Fin 9) =
      Q.f ⟨if p.1 + 1 ≤ j - 1 then j - 1 - (p.1 + 1) else p.1 + 1,
        by split_ifs <;> omega⟩ := by
    by_cases hle : p.1 + 1 ≤ j - 1
    · rw [rotateLeftPath_f_lt Q i9 hi9 hadj ⟨p.1 + 1, by omega⟩
        (by change p.1 + 1 ≤ j - 1; exact hle)]
      congr 1; apply Fin.ext
      show i9.1 - 1 - (p.1 + 1) =
        (if p.1 + 1 ≤ j - 1 then j - 1 - (p.1 + 1) else p.1 + 1)
      rw [if_pos hle]
    · rw [rotateLeftPath_f_ge Q i9 hi9 hadj ⟨p.1 + 1, by omega⟩
        (by change ¬ (p.1 + 1 ≤ j - 1); exact hle)]
      congr 1; apply Fin.ext
      show (p.1 + 1) =
        (if p.1 + 1 ≤ j - 1 then j - 1 - (p.1 + 1) else p.1 + 1)
      rw [if_neg hle]
  have e2 : P.f (⟨p.1, by omega⟩ : Fin 9) =
      Q.f ⟨if p.1 ≤ j - 1 then j - 1 - p.1 else p.1,
        by split_ifs <;> omega⟩ := by
    by_cases hle : p.1 ≤ j - 1
    · rw [rotateLeftPath_f_lt Q i9 hi9 hadj ⟨p.1, by omega⟩
        (by change p.1 ≤ j - 1; exact hle)]
      congr 1; apply Fin.ext
      show i9.1 - 1 - p.1 = (if p.1 ≤ j - 1 then j - 1 - p.1 else p.1)
      rw [if_pos hle]
    · rw [rotateLeftPath_f_ge Q i9 hi9 hadj ⟨p.1, by omega⟩
        (by change ¬ (p.1 ≤ j - 1); exact hle)]
      congr 1; apply Fin.ext
      show p.1 = (if p.1 ≤ j - 1 then j - 1 - p.1 else p.1)
      rw [if_neg hle]
  have e8 : P.f (Fin.last 8) = Q.f (Fin.last 8) :=
    rotateLeftPath_flast Q i9 hi9 hadj
  have hm1 : p ∈ k9A1 H P := by
    rw [k9A1_mem_iff H P p]
    rw [e0, e1]
    exact h1
  have hm2 : p ∈ k9A2 H P := by
    rw [k9A2_mem_iff H P p]
    rw [e2, e8]
    exact h2
  exact Finset.disjoint_left.mp (k9A_disjoint H hcard A hAne hnoend P) hm1 hm2

/-! ### The right rotation with an explicit `f` formula -/

/-- Explicit right Pósa rotation: `P.f(0), …, P.f(i), P.f(k), P.f(k-1), …, P.f(i+1)`. -/
def rotRightPath {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ} (P : PathVec H k)
    (i : Fin (k + 1)) (hile : i.1 + 1 < k) (hadj : H.Adj (P.f (Fin.last k)) (P.f i)) :
    PathVec H k := by
  classical
  have hbndR : ∀ t : Fin (k + 1), (h : ¬ t.1 ≤ i.1) → i.1 + 1 + k - t.1 < k + 1 := by
    intro t h; omega
  let g : Fin (k + 1) → V := fun t =>
    if h : t.1 ≤ i.1 then P.f t else P.f ⟨i.1 + 1 + k - t.1, hbndR t h⟩
  have g_first : ∀ t : Fin (k + 1), (h : t.1 ≤ i.1) → g t = P.f t := by
    intro t h; dsimp only [g]; rw [dif_pos h]
  have g_second : ∀ t : Fin (k + 1), (h : ¬ t.1 ≤ i.1) →
      g t = P.f ⟨i.1 + 1 + k - t.1, hbndR t h⟩ := by
    intro t h; dsimp only [g]; rw [dif_neg h]
  have hginj : Function.Injective g := by
    intro t1 t2 h12
    dsimp only [g] at h12
    by_cases h1 : t1.1 ≤ i.1 <;> by_cases h2 : t2.1 ≤ i.1
    · rw [dif_pos h1, dif_pos h2] at h12
      have := congrArg Fin.val (P.inj h12); change t1.1 = t2.1 at this
      exact Fin.ext (by omega)
    · rw [dif_pos h1, dif_neg h2] at h12
      have := congrArg Fin.val (P.inj h12); change t1.1 = i.1 + 1 + k - t2.1 at this
      exfalso; omega
    · rw [dif_neg h1, dif_pos h2] at h12
      have := congrArg Fin.val (P.inj h12.symm); change t2.1 = i.1 + 1 + k - t1.1 at this
      exfalso; omega
    · rw [dif_neg h1, dif_neg h2] at h12
      have := congrArg Fin.val (P.inj h12)
      change i.1 + 1 + k - t1.1 = i.1 + 1 + k - t2.1 at this
      exact Fin.ext (by omega)
  have hgadj : ∀ t : Fin k, H.Adj (g t.castSucc) (g t.succ) := by
    intro t
    dsimp only [g]
    by_cases ht : t.1 < i.1
    · rw [dif_pos (by change t.1 ≤ i.1; omega), dif_pos (by change t.1 + 1 ≤ i.1; omega)]
      convert (P.adj t) using 2 <;> (apply Fin.ext; simp) <;> omega
    · by_cases hteq : t.1 = i.1
      · rw [dif_pos (by change t.1 ≤ i.1; omega),
          dif_neg (by change ¬ (t.1 + 1 ≤ i.1); omega)]
        convert hadj.symm using 2 <;> (apply Fin.ext; simp) <;> omega
      · rw [dif_neg (by change ¬ t.1 ≤ i.1; omega),
          dif_neg (by change ¬ (t.1 + 1 ≤ i.1); omega)]
        have h := P.adj ⟨i.1 + k - t.1, by omega⟩
        convert h.symm using 2 <;> (apply Fin.ext; simp) <;> omega
  exact ⟨g, hginj, hgadj⟩

lemma rotRightPath_f_le {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ} (P : PathVec H k)
    (i : Fin (k + 1)) (hile : i.1 + 1 < k) (hadj : H.Adj (P.f (Fin.last k)) (P.f i))
    (t : Fin (k + 1)) (ht : t.1 ≤ i.1) :
    (rotRightPath P i hile hadj).f t = P.f t := by
  classical
  unfold rotRightPath
  dsimp only
  rw [dif_pos ht]

lemma rotRightPath_f_gt {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ} (P : PathVec H k)
    (i : Fin (k + 1)) (hile : i.1 + 1 < k) (hadj : H.Adj (P.f (Fin.last k)) (P.f i))
    (t : Fin (k + 1)) (ht : ¬ t.1 ≤ i.1) :
    (rotRightPath P i hile hadj).f t = P.f ⟨i.1 + 1 + k - t.1, by omega⟩ := by
  classical
  unfold rotRightPath
  dsimp only
  rw [dif_neg ht]

/-- **Right-rotation swap-free clause.**  In terms of the base path `Q`, the rotated
path `rotRightPath Q (j-1)` (`2 ≤ j ≤ 7`, `v_{j-1} ~ v_8`) has no swap:
not both `v_0 ~ v_{π(p+1)}` and `v_{π(p)} ~ v_j`, where `π(t) = t` for `t ≤ j-1`
and `π(t) = j+8-t` otherwise. -/
lemma k9_rotR_clause {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 9) (hmin : ∀ x, 3 ≤ H.degree x)
    (A : Finset W) (hAne : A.Nonempty) (hA3 : ∀ x, H.degree x = 3 → x ∈ A)
    (hnoend : ∀ Q : PathVec H 8, Q.f 0 ∉ A ∧ Q.f (Fin.last 8) ∉ A)
    (Q : PathVec H 8) (j : ℕ) (hj2 : 2 ≤ j) (hj8 : j < 8)
    (hadj : H.Adj (Q.f (Fin.last 8)) (Q.f ⟨j - 1, by omega⟩)) (p : Fin 7) :
    ¬ ( H.Adj (Q.f 0)
          (Q.f ⟨if p.1 + 1 ≤ j - 1 then p.1 + 1 else j + 7 - p.1,
            by split_ifs <;> omega⟩)
        ∧ H.Adj (Q.f ⟨if p.1 ≤ j - 1 then p.1 else j + 8 - p.1,
              by split_ifs <;> omega⟩)
            (Q.f ⟨j, by omega⟩) ) := by
  intro hcon
  obtain ⟨h1, h2⟩ := hcon
  let i9 : Fin 9 := ⟨j - 1, by omega⟩
  have hile : i9.1 + 1 < 8 := by show j - 1 + 1 < 8; omega
  let P : PathVec H 8 := rotRightPath Q i9 hile hadj
  have e0 : P.f 0 = Q.f 0 := by
    rw [rotRightPath_f_le Q i9 hile hadj 0 (by change 0 ≤ i9.1; omega)]
  have e8 : P.f (Fin.last 8) = Q.f ⟨j, by omega⟩ := by
    rw [rotRightPath_f_gt Q i9 hile hadj (Fin.last 8) (by change ¬ 8 ≤ i9.1; omega)]
    congr 1; apply Fin.ext
    show i9.1 + 1 + 8 - 8 = j
    simp only [i9]; omega
  have e1 : P.f (⟨p.1 + 1, by omega⟩ : Fin 9) =
      Q.f ⟨if p.1 + 1 ≤ j - 1 then p.1 + 1 else j + 7 - p.1,
        by split_ifs <;> omega⟩ := by
    by_cases hle : p.1 + 1 ≤ j - 1
    · rw [rotRightPath_f_le Q i9 hile hadj ⟨p.1 + 1, by omega⟩
        (by change p.1 + 1 ≤ i9.1; exact hle)]
      congr 1
      apply Fin.ext
      show (p.1 + 1) =
        (if p.1 + 1 ≤ j - 1 then p.1 + 1 else j + 7 - p.1)
      rw [if_pos hle]
    · rw [rotRightPath_f_gt Q i9 hile hadj ⟨p.1 + 1, by omega⟩
        (by change ¬ (p.1 + 1 ≤ i9.1); exact hle)]
      congr 1
      apply Fin.ext
      show i9.1 + 1 + 8 - (p.1 + 1) =
        (if p.1 + 1 ≤ j - 1 then p.1 + 1 else j + 7 - p.1)
      rw [if_neg hle]
      simp only [i9]; omega
  have e2 : P.f (⟨p.1, by omega⟩ : Fin 9) =
      Q.f ⟨if p.1 ≤ j - 1 then p.1 else j + 8 - p.1,
        by split_ifs <;> omega⟩ := by
    by_cases hle : p.1 ≤ j - 1
    · rw [rotRightPath_f_le Q i9 hile hadj ⟨p.1, by omega⟩
        (by change p.1 ≤ i9.1; exact hle)]
      congr 1
      apply Fin.ext
      show p.1 = (if p.1 ≤ j - 1 then p.1 else j + 8 - p.1)
      rw [if_pos hle]
    · rw [rotRightPath_f_gt Q i9 hile hadj ⟨p.1, by omega⟩
        (by change ¬ (p.1 ≤ i9.1); exact hle)]
      congr 1
      apply Fin.ext
      show i9.1 + 1 + 8 - p.1 =
        (if p.1 ≤ j - 1 then p.1 else j + 8 - p.1)
      rw [if_neg hle]
      simp only [i9]; omega
  have hm1 : p ∈ k9A1 H P := by
    rw [k9A1_mem_iff H P p]
    rw [e0, e1]
    exact h1
  have hm2 : p ∈ k9A2 H P := by
    rw [k9A2_mem_iff H P p]
    rw [e2, e8]
    exact h2
  exact Finset.disjoint_left.mp (k9A_disjoint H hcard A hAne hnoend P) hm1 hm2

#print axioms WOWII190.k9A2_mem_iff_notMem
#print axioms WOWII190.k9_adj8_iff
#print axioms WOWII190.k9_adj7_8
#print axioms WOWII190.k9_path_adj
#print axioms WOWII190.k9_rotL_clause
#print axioms WOWII190.k9_rotR_clause

end WOWII190
