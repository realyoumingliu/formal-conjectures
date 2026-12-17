import WOWII190.CaseS2

/-!
# `R38_Posa_Rotation.lean` — generic Pósa path-rotation core (no S3-specific names)
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The explicit left Pósa rotation: `P.f 0 ~ P.f i` (2 ≤ i) gives the path
    `P.f(i-1), …, P.f 0, P.f i, …, P.f k`. -/
def rotateLeftPath {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ} (P : PathVec H k)
    (i : Fin (k + 1)) (hi : 2 ≤ i.1) (hadj : H.Adj (P.f 0) (P.f i)) : PathVec H k := by
  classical
  have hbndL : ∀ t : Fin (k + 1), (h : t.1 ≤ i.1 - 1) → i.1 - 1 - t.1 < k + 1 := by
    intro t h; omega
  let g : Fin (k + 1) → V := fun t =>
    if h : t.1 ≤ i.1 - 1 then P.f ⟨i.1 - 1 - t.1, hbndL t h⟩ else P.f t
  have hginj : Function.Injective g := by
    intro t1 t2 h12
    dsimp only [g] at h12
    by_cases h1 : t1.1 ≤ i.1 - 1 <;> by_cases h2 : t2.1 ≤ i.1 - 1
    · rw [dif_pos h1, dif_pos h2] at h12
      have := congrArg Fin.val (P.inj h12)
      change i.1 - 1 - t1.1 = i.1 - 1 - t2.1 at this
      exact Fin.ext (by omega)
    · rw [dif_pos h1, dif_neg h2] at h12
      have := congrArg Fin.val (P.inj h12)
      change i.1 - 1 - t1.1 = t2.1 at this
      exfalso; omega
    · rw [dif_neg h1, dif_pos h2] at h12
      have := congrArg Fin.val (P.inj h12.symm)
      change i.1 - 1 - t2.1 = t1.1 at this
      exfalso; omega
    · rw [dif_neg h1, dif_neg h2] at h12
      have := congrArg Fin.val (P.inj h12)
      change t1.1 = t2.1 at this
      exact Fin.ext (by omega)
  have hgadj : ∀ t : Fin k, H.Adj (g t.castSucc) (g t.succ) := by
    intro t
    dsimp only [g]
    by_cases ht : t.1 < i.1 - 1
    · rw [dif_pos (by change t.1 ≤ i.1 - 1; omega), dif_pos (by change t.1 + 1 ≤ i.1 - 1; omega)]
      have h := P.adj ⟨i.1 - 2 - t.1, by omega⟩
      convert h.symm using 2 <;> apply Fin.ext <;> dsimp <;> omega
    · by_cases hteq : t.1 = i.1 - 1
      · rw [dif_pos (by change t.1 ≤ i.1 - 1; omega), dif_neg (by change ¬ (t.1 + 1 ≤ i.1 - 1); omega)]
        convert hadj using 2 <;> apply Fin.ext <;> dsimp <;> omega
      · rw [dif_neg (by change ¬ t.1 ≤ i.1 - 1; omega), dif_neg (by change ¬ (t.1 + 1 ≤ i.1 - 1); omega)]
        convert (P.adj t) using 2 <;> apply Fin.ext <;> dsimp <;> omega
  exact ⟨g, hginj, hgadj⟩

lemma rotateLeftPath_f_lt {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ} (P : PathVec H k)
    (i : Fin (k + 1)) (hi : 2 ≤ i.1) (hadj : H.Adj (P.f 0) (P.f i)) (t : Fin (k + 1))
    (ht : t.1 ≤ i.1 - 1) :
    (rotateLeftPath P i hi hadj).f t = P.f ⟨i.1 - 1 - t.1, by omega⟩ := by
  dsimp [rotateLeftPath]; rw [dif_pos ht]

lemma rotateLeftPath_f_ge {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ} (P : PathVec H k)
    (i : Fin (k + 1)) (hi : 2 ≤ i.1) (hadj : H.Adj (P.f 0) (P.f i)) (t : Fin (k + 1))
    (ht : ¬ t.1 ≤ i.1 - 1) :
    (rotateLeftPath P i hi hadj).f t = P.f t := by
  dsimp [rotateLeftPath]; rw [dif_neg ht]

lemma rotateLeftPath_f0 {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ} (P : PathVec H k)
    (i : Fin (k + 1)) (hi : 2 ≤ i.1) (hadj : H.Adj (P.f 0) (P.f i)) :
    (rotateLeftPath P i hi hadj).f 0 = P.f ⟨i.1 - 1, by omega⟩ := by
  simpa using (rotateLeftPath_f_lt P i hi hadj 0 (by change 0 ≤ i.1 - 1; omega))

lemma rotateLeftPath_flast {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ} (P : PathVec H k)
    (i : Fin (k + 1)) (hi : 2 ≤ i.1) (hadj : H.Adj (P.f 0) (P.f i)) :
    (rotateLeftPath P i hi hadj).f (Fin.last k) = P.f (Fin.last k) := by
  simpa using (rotateLeftPath_f_ge P i hi hadj (Fin.last k) (by change ¬ k ≤ i.1 - 1; omega))

lemma rotateLeftPath_range {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ} (P : PathVec H k)
    (i : Fin (k + 1)) (hi : 2 ≤ i.1) (hadj : H.Adj (P.f 0) (P.f i)) :
    Set.range (rotateLeftPath P i hi hadj).f = Set.range P.f := by
  ext v; constructor
  · rintro ⟨t, rfl⟩
    by_cases h : t.1 ≤ i.1 - 1
    · rw [rotateLeftPath_f_lt P i hi hadj t h]; exact ⟨⟨i.1 - 1 - t.1, by omega⟩, rfl⟩
    · rw [rotateLeftPath_f_ge P i hi hadj t h]; exact ⟨t, rfl⟩
  · rintro ⟨j, rfl⟩
    by_cases hj : j.1 ≤ i.1 - 1
    · refine ⟨⟨i.1 - 1 - j.1, by omega⟩, ?_⟩
      rw [rotateLeftPath_f_lt P i hi hadj ⟨i.1 - 1 - j.1, by omega⟩ (by change i.1 - 1 - j.1 ≤ i.1 - 1; omega)]
      congr 1; apply Fin.ext; dsimp; omega
    · refine ⟨j, ?_⟩
      rw [rotateLeftPath_f_ge P i hi hadj j (by change ¬ j.1 ≤ i.1 - 1; omega)]

lemma rotateLeftPath_edge_below {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ} (P : PathVec H k)
    (i : Fin (k + 1)) (hi : 2 ≤ i.1) (hadj : H.Adj (P.f 0) (P.f i)) (t : Fin k)
    (ht : t.1 < i.1 - 1) :
    (rotateLeftPath P i hi hadj).f t.castSucc = P.f (⟨i.1 - 2 - t.1, by omega⟩ : Fin k).succ ∧
    (rotateLeftPath P i hi hadj).f t.succ = P.f (⟨i.1 - 2 - t.1, by omega⟩ : Fin k).castSucc := by
  constructor
  · have h := rotateLeftPath_f_lt P i hi hadj t.castSucc (by change t.1 ≤ i.1 - 1; omega)
    rw [h]; congr 1; apply Fin.ext; dsimp; omega
  · have h := rotateLeftPath_f_lt P i hi hadj t.succ (by change t.1 + 1 ≤ i.1 - 1; omega)
    rw [h]; congr 1; apply Fin.ext; dsimp; omega

lemma rotateLeftPath_edge_chord {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ} (P : PathVec H k)
    (i : Fin (k + 1)) (hi : 2 ≤ i.1) (hadj : H.Adj (P.f 0) (P.f i)) (t : Fin k)
    (ht : t.1 = i.1 - 1) :
    (rotateLeftPath P i hi hadj).f t.castSucc = P.f 0 ∧
    (rotateLeftPath P i hi hadj).f t.succ = P.f i := by
  constructor
  · have h := rotateLeftPath_f_lt P i hi hadj t.castSucc (by change t.1 ≤ i.1 - 1; omega)
    rw [h]; congr 1; apply Fin.ext; dsimp; omega
  · have h := rotateLeftPath_f_ge P i hi hadj t.succ (by change ¬ (t.1 + 1 ≤ i.1 - 1); omega)
    rw [h]; congr 1; apply Fin.ext; dsimp; omega

lemma rotateLeftPath_edge_above {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ} (P : PathVec H k)
    (i : Fin (k + 1)) (hi : 2 ≤ i.1) (hadj : H.Adj (P.f 0) (P.f i)) (t : Fin k)
    (ht : ¬ t.1 ≤ i.1 - 1) :
    (rotateLeftPath P i hi hadj).f t.castSucc = P.f t.castSucc ∧
    (rotateLeftPath P i hi hadj).f t.succ = P.f t.succ := by
  constructor
  · exact rotateLeftPath_f_ge P i hi hadj t.castSucc (by change ¬ t.1 ≤ i.1 - 1; omega)
  · exact rotateLeftPath_f_ge P i hi hadj t.succ (by change ¬ (t.1 + 1 ≤ i.1 - 1); omega)

/-- **Pósa rotation at the left endpoint** (corollary of `rotateLeftPath`). -/
theorem posa_rotate_left {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ} (P : PathVec H k)
    (i : Fin (k + 1)) (hi2 : 2 ≤ i.1) (hadj : H.Adj (P.f 0) (P.f i)) :
    ∃ Q : PathVec H k,
      Q.f 0 = P.f ⟨i.1 - 1, by omega⟩ ∧
      Q.f (Fin.last k) = P.f (Fin.last k) ∧
      Set.range Q.f = Set.range P.f :=
  ⟨rotateLeftPath P i hi2 hadj, rotateLeftPath_f0 P i hi2 hadj,
   rotateLeftPath_flast P i hi2 hadj, rotateLeftPath_range P i hi2 hadj⟩

/-- **Pósa rotation at the right endpoint.** -/
theorem posa_rotate_right {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ} (P : PathVec H k)
    (i : Fin (k + 1)) (hile : i.1 + 1 < k) (hadj : H.Adj (P.f (Fin.last k)) (P.f i)) :
    ∃ Q : PathVec H k,
      Q.f 0 = P.f 0 ∧
      Q.f (Fin.last k) = P.f ⟨i.1 + 1, Nat.lt_succ_of_lt hile⟩ ∧
      Set.range Q.f = Set.range P.f := by
  classical
  have hbndR : ∀ t : Fin (k + 1), (h : ¬ t.1 ≤ i.1) → i.1 + 1 + k - t.1 < k + 1 := by
    intro t h; omega
  let g : Fin (k + 1) → V := fun t =>
    if h : t.1 ≤ i.1 then P.f t else P.f ⟨i.1 + 1 + k - t.1, hbndR t h⟩
  have g_first : ∀ t : Fin (k + 1), (h : t.1 ≤ i.1) → g t = P.f t := by
    intro t h; dsimp only [g]; rw [dif_pos h]
  have g_second : ∀ t : Fin (k + 1), (h : ¬ t.1 ≤ i.1) → g t = P.f ⟨i.1 + 1 + k - t.1, hbndR t h⟩ := by
    intro t h; dsimp only [g]; rw [dif_neg h]
  have hg0 : g 0 = P.f 0 := by
    rw [g_first 0 (by change 0 ≤ i.1; omega)]
  have hglast : g (Fin.last k) = P.f ⟨i.1 + 1, Nat.lt_succ_of_lt hile⟩ := by
    rw [g_second (Fin.last k) (by change ¬ k ≤ i.1; omega)]
    congr 1; apply Fin.ext; exact Nat.add_sub_cancel_right (i.1 + 1) k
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
      have := congrArg Fin.val (P.inj h12); change i.1 + 1 + k - t1.1 = i.1 + 1 + k - t2.1 at this
      exact Fin.ext (by omega)
  have hgadj : ∀ t : Fin k, H.Adj (g t.castSucc) (g t.succ) := by
    intro t
    dsimp only [g]
    by_cases ht : t.1 < i.1
    · rw [dif_pos (by change t.1 ≤ i.1; omega), dif_pos (by change t.1 + 1 ≤ i.1; omega)]
      convert (P.adj t) using 2 <;> apply Fin.ext <;> dsimp <;> omega
    · by_cases hteq : t.1 = i.1
      · rw [dif_pos (by change t.1 ≤ i.1; omega), dif_neg (by change ¬ (t.1 + 1 ≤ i.1); omega)]
        convert hadj.symm using 2 <;> apply Fin.ext <;> dsimp <;> omega
      · rw [dif_neg (by change ¬ t.1 ≤ i.1; omega), dif_neg (by change ¬ (t.1 + 1 ≤ i.1); omega)]
        have h := P.adj ⟨i.1 + k - t.1, by omega⟩
        convert h.symm using 2 <;> apply Fin.ext <;> dsimp <;> omega
  let Q : PathVec H k := ⟨g, hginj, hgadj⟩
  have hrange : Set.range Q.f = Set.range P.f := by
    dsimp [Q]
    ext v; constructor
    · rintro ⟨t, rfl⟩
      dsimp only [g]
      by_cases h : t.1 ≤ i.1
      · rw [dif_pos h]; exact ⟨t, rfl⟩
      · rw [dif_neg h]; exact ⟨⟨i.1 + 1 + k - t.1, hbndR t h⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      by_cases hj : j.1 ≤ i.1
      · refine ⟨j, ?_⟩
        rw [g_first j (by change j.1 ≤ i.1; omega)]
      · refine ⟨⟨i.1 + 1 + k - j.1, hbndR j hj⟩, ?_⟩
        rw [g_second ⟨i.1 + 1 + k - j.1, hbndR j hj⟩ (by change ¬ (i.1 + 1 + k - j.1 ≤ i.1); omega)]
        congr 1; apply Fin.ext; dsimp; omega
  exact ⟨Q, hg0, hglast, hrange⟩

/-- `x` and `y` are consecutive on `P`. -/
def PConsecutive {H : SimpleGraph V} {k : ℕ} (P : PathVec H k) (x y : V) : Prop :=
  (∃ t : Fin k, P.f t.castSucc = x ∧ P.f t.succ = y) ∨
  (∃ t : Fin k, P.f t.castSucc = y ∧ P.f t.succ = x)

lemma PConsecutive.symm {H : SimpleGraph V} {k : ℕ} (P : PathVec H k) {x y : V} :
    PConsecutive P x y → PConsecutive P y x := by
  rintro (⟨t, h1, h2⟩ | ⟨t, h1, h2⟩)
  · exact Or.inr ⟨t, h1, h2⟩
  · exact Or.inl ⟨t, h1, h2⟩

/-- Paths obtainable from `P` by left Pósa rotations. -/
inductive PosaRotPath {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ} (P : PathVec H k) :
    PathVec H k → Prop
  | base : PosaRotPath P P
  | step {Q : PathVec H k} (hQ : PosaRotPath P Q) (i : Fin (k + 1)) (hi : 2 ≤ i.1)
      (hadj : H.Adj (Q.f 0) (Q.f i)) : PosaRotPath P (rotateLeftPath Q i hi hadj)

lemma posaRotPath_last {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ} (P : PathVec H k)
    {Q : PathVec H k} (hQ : PosaRotPath P Q) : Q.f (Fin.last k) = P.f (Fin.last k) := by
  induction hQ with
  | base => rfl
  | @step Q hQ i hi hadj ih => rw [rotateLeftPath_flast Q i hi hadj, ih]

lemma posaRotPath_range {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ} (P : PathVec H k)
    {Q : PathVec H k} (hQ : PosaRotPath P Q) : Set.range Q.f = Set.range P.f := by
  induction hQ with
  | base => rfl
  | @step Q hQ i hi hadj ih => rw [rotateLeftPath_range Q i hi hadj, ih]

/-- Rotation-reachable endpoints `R_rot`. -/
def RotReachable {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ} (P : PathVec H k) (w : V) : Prop :=
  ∃ Q : PathVec H k, PosaRotPath P Q ∧ Q.f 0 = w

lemma rotReachable_self {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ} (P : PathVec H k) :
    RotReachable P (P.f 0) := ⟨P, PosaRotPath.base, rfl⟩

lemma rotReachable_rotate {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ} (P : PathVec H k)
    {Q : PathVec H k} (hQ : PosaRotPath P Q) (i : Fin (k + 1)) (hi : 2 ≤ i.1)
    (hadj : H.Adj (Q.f 0) (Q.f i)) : RotReachable P (Q.f ⟨i.1 - 1, by omega⟩) := by
  refine ⟨rotateLeftPath Q i hi hadj, PosaRotPath.step hQ i hi hadj, ?_⟩
  rw [rotateLeftPath_f0 Q i hi hadj]

/-- `x` is a `P`-neighbour of some rotation-reachable vertex. -/
def PNeighborOfRot {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ} (P : PathVec H k) (x : V) : Prop :=
  ∃ y : V, RotReachable P y ∧ PConsecutive P x y

/-- The target set of the Pósa closure. -/
def ClosureSet {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ} (P : PathVec H k) (x : V) : Prop :=
  x = P.f (Fin.last k) ∨ RotReachable P x ∨ PNeighborOfRot P x

/-- **Symmetric edge invariant** (lead's invariant): every edge of a rotated path is
    `P`-consecutive or has an endpoint in `R_rot`. No parity/chord-origin tracking. -/
lemma posaRot_edge_invariant {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ} (P : PathVec H k)
    {Q : PathVec H k} (hQ : PosaRotPath P Q) : ∀ t : Fin k,
    PConsecutive P (Q.f t.castSucc) (Q.f t.succ) ∨
    RotReachable P (Q.f t.castSucc) ∨ RotReachable P (Q.f t.succ) := by
  induction hQ with
  | base => intro t; exact Or.inl (Or.inl ⟨t, rfl, rfl⟩)
  | @step Q hQ i hi hadj ih =>
      intro t
      by_cases ht : t.1 < i.1 - 1
      · obtain ⟨hfc, hfs⟩ := rotateLeftPath_edge_below Q i hi hadj t ht
        have hih := ih ⟨i.1 - 2 - t.1, by omega⟩
        rw [hfc, hfs]
        rcases hih with hpc | hs | htrg
        · exact Or.inl hpc.symm
        · exact Or.inr (Or.inr hs)
        · exact Or.inr (Or.inl htrg)
      · by_cases hteq : t.1 = i.1 - 1
        · obtain ⟨hfc, hfs⟩ := rotateLeftPath_edge_chord Q i hi hadj t hteq
          rw [hfc, hfs]
          exact Or.inr (Or.inl ⟨Q, hQ, rfl⟩)
        · obtain ⟨hfc, hfs⟩ := rotateLeftPath_edge_above Q i hi hadj t (by change ¬ t.1 ≤ i.1 - 1; omega)
          have hih := ih t
          rw [hfc, hfs]
          rcases hih with hpc | hs | htrg
          · exact Or.inl hpc
          · exact Or.inr (Or.inl hs)
          · exact Or.inr (Or.inr htrg)

/-- **P1** (forward): source in `R_rot` forces target in `R_rot ∪ {b} ∪ N_P(R_rot)`, and
    its reverse. Proven by mutual induction on `PosaRotPath`; no `ClosureLeft` is needed. -/
theorem posaRot_P1_pair {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ} (P : PathVec H k)
    {Q : PathVec H k} (hQ : PosaRotPath P Q) :
    (∀ t : Fin k, RotReachable P (Q.f t.castSucc) → ClosureSet P (Q.f t.succ)) ∧
    (∀ t : Fin k, RotReachable P (Q.f t.succ) → ClosureSet P (Q.f t.castSucc)) := by
  induction hQ with
  | base =>
      constructor
      · intro t hsrc
        right; right
        exact ⟨P.f t.castSucc, hsrc, Or.inr ⟨t, rfl, rfl⟩⟩
      · intro t hsrc
        right; right
        exact ⟨P.f t.succ, hsrc, Or.inl ⟨t, rfl, rfl⟩⟩
  | @step Q hQ i hi hadj ih =>
      rcases ih with ⟨p1, p1r⟩
      constructor
      · intro t hsrc
        by_cases ht : t.1 < i.1 - 1
        · obtain ⟨hfc, hfs⟩ := rotateLeftPath_edge_below Q i hi hadj t ht
          have hsrc' : RotReachable P (Q.f (⟨i.1 - 2 - t.1, by omega⟩ : Fin k).succ) := by
            simpa [hfc] using hsrc
          have hres := p1r ⟨i.1 - 2 - t.1, by omega⟩ hsrc'
          simpa [hfs] using hres
        · by_cases hteq : t.1 = i.1 - 1
          · obtain ⟨hfc, hfs⟩ := rotateLeftPath_edge_chord Q i hi hadj t hteq
            have hpred : RotReachable P (Q.f ⟨i.1 - 1, by omega⟩) := rotReachable_rotate P hQ i hi hadj
            have hsucc : Q.f (⟨i.1 - 1, by omega⟩ : Fin k).succ = Q.f i := by
              congr 1; apply Fin.ext; dsimp; omega
            have hres := p1 ⟨i.1 - 1, by omega⟩ hpred
            rw [hsucc] at hres
            simpa [hfs] using hres
          · obtain ⟨hfc, hfs⟩ := rotateLeftPath_edge_above Q i hi hadj t (by change ¬ t.1 ≤ i.1 - 1; omega)
            have hsrc' : RotReachable P (Q.f t.castSucc) := by simpa [hfc] using hsrc
            have hres := p1 t hsrc'
            simpa [hfs] using hres
      · intro t hsrc
        by_cases ht : t.1 < i.1 - 1
        · obtain ⟨hfc, hfs⟩ := rotateLeftPath_edge_below Q i hi hadj t ht
          have hsrc' : RotReachable P (Q.f (⟨i.1 - 2 - t.1, by omega⟩ : Fin k).castSucc) := by
            simpa [hfs] using hsrc
          have hres := p1 ⟨i.1 - 2 - t.1, by omega⟩ hsrc'
          simpa [hfc] using hres
        · by_cases hteq : t.1 = i.1 - 1
          · obtain ⟨hfc, hfs⟩ := rotateLeftPath_edge_chord Q i hi hadj t hteq
            have hq0 : RotReachable P (Q.f 0) := ⟨Q, hQ, rfl⟩
            have hres : ClosureSet P (Q.f 0) := Or.inr (Or.inl hq0)
            simpa [hfc] using hres
          · obtain ⟨hfc, hfs⟩ := rotateLeftPath_edge_above Q i hi hadj t (by change ¬ t.1 ≤ i.1 - 1; omega)
            have hsrc' : RotReachable P (Q.f t.succ) := by simpa [hfs] using hsrc
            have hres := p1r t hsrc'
            simpa [hfc] using hres

lemma posaRot_P1 {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ} (P : PathVec H k)
    {Q : PathVec H k} (hQ : PosaRotPath P Q) :
    ∀ t : Fin k, RotReachable P (Q.f t.castSucc) → ClosureSet P (Q.f t.succ) :=
  (posaRot_P1_pair P hQ).1

lemma posaRot_P1r {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ} (P : PathVec H k)
    {Q : PathVec H k} (hQ : PosaRotPath P Q) :
    ∀ t : Fin k, RotReachable P (Q.f t.succ) → ClosureSet P (Q.f t.castSucc) :=
  (posaRot_P1_pair P hQ).2

/-- **Pósa closure** for the rotation-reachable set `R_rot`:
    `N(R_rot) ⊆ R_rot ∪ {b} ∪ N_P(R_rot)`. -/
theorem posa_closure_rot {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ} (P : PathVec H k)
    {w x : V} (hw : RotReachable P w) (hwx : H.Adj w x) (hx : x ∈ Set.range P.f) :
    ClosureSet P x := by
  classical
  obtain ⟨Q, hQ, hQ0⟩ := hw
  have hrQ : Set.range Q.f = Set.range P.f := posaRotPath_range P hQ
  have hxQ : x ∈ Set.range Q.f := by rwa [hrQ]
  obtain ⟨j, hjx⟩ := hxQ
  have hj_ne0 : j.1 ≠ 0 := by
    intro hj0
    have hxw : x = w := by
      rw [← hjx, ← hQ0]
      congr 1; apply Fin.ext; dsimp; exact hj0
    exact H.loopless.irrefl w (by simpa [hxw] using hwx)
  by_cases hjk : j.1 = k
  · left
    have hlast : Q.f (Fin.last k) = P.f (Fin.last k) := posaRotPath_last P hQ
    rw [← hjx]
    have hj_last : j = Fin.last k := by apply Fin.ext; dsimp; omega
    rw [hj_last, hlast]
  · have hj_lt : j.1 < k := by omega
    by_cases hj1 : j.1 = 1
    · have hw' : RotReachable P (Q.f 0) := ⟨Q, hQ, rfl⟩
      have hres := posaRot_P1 P hQ ⟨0, by omega⟩ hw'
      have hx1 : Q.f ⟨1, by omega⟩ = x := by
        rw [← hjx]; congr 1; apply Fin.ext; dsimp; omega
      simpa [hx1] using hres
    · have hj2 : 2 ≤ j.1 := by omega
      have hadj0 : H.Adj (Q.f 0) (Q.f j) := by rw [hQ0, hjx]; exact hwx
      have hsrc : RotReachable P ((rotateLeftPath Q j hj2 hadj0).f (⟨j.1 - 1, by omega⟩ : Fin k).castSucc) := by
        have h := rotateLeftPath_edge_chord Q j hj2 hadj0 ⟨j.1 - 1, by omega⟩ (by omega : (j.1 - 1) = j.1 - 1)
        rw [h.1]
        exact ⟨Q, hQ, rfl⟩
      have hres := posaRot_P1 P (PosaRotPath.step hQ j hj2 hadj0) ⟨j.1 - 1, by omega⟩ hsrc
      have hsucc : (rotateLeftPath Q j hj2 hadj0).f (⟨j.1 - 1, by omega⟩ : Fin k).succ = x := by
        have h := rotateLeftPath_edge_chord Q j hj2 hadj0 ⟨j.1 - 1, by omega⟩ (by omega : (j.1 - 1) = j.1 - 1)
        rw [h.2, hjx]
      rw [hsucc] at hres
      exact hres

end WOWII190
