import WOWII190.R38_S4_K1_NotUZ7
import WOWII190.R38_S4_K1_NotUZ8
import WOWII190.R38_S4_K1_NotUZ9
import WOWII190.R38_S4_K1_NotUZ10

/-!
# `R38_S4_K1_NotUZ11.lean` — toward `K9Kernel_proved` (session 5)

Traceable branch of `K9Kernel`: given a Hamiltonian path `Q : PathVec H 8`,
the swap-free clauses (`k9_rotL_clause`, `k9_rotR_clause`), the degree-`4`
property of rotation endpoints (`k9U_deg4`) and the partition `{1..7} = A1 ⊔ A2`
(`k9A1_card`, `k9A_disjoint`, `k9A_union`) force the kernel conclusion.

Contents:
* `k9_f_surj` : a Hamiltonian path on a `9`-vertex graph is surjective.
* `k9_head_adj` / `k9_tail_adj` : membership in `k9A1` gives the two
  endpoint adjacencies (`v_0 ~ v_{p+1}` resp. `v_p ~ v_8`).
* `k9_rotL_at` / `k9_rotR_at` : the rotation clauses of `NotUZ10` with all
  path indices given as `Fin 9` terms (no `if` left in the conclusion).
* `k9A1_zero_mem`, `k9A1_cases` : `0 ∈ A1` and the `20`-way split of a
  `4`-element `A1 ⊆ Fin 7` containing `0`.
* `k9_chord_card` : the exact chord-degree count at a position of degree `4`.
* `k9_traceable_case` : the kernel conclusion for every traceable `H`.

0 sorry, no custom axioms, no `native_decide`.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

/-! ### Surjectivity and endpoint adjacency -/

lemma k9_f_surj {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 9) (Q : PathVec H 8) :
    ∀ x : W, ∃ i : Fin 9, Q.f i = x := by
  intro x
  by_contra hcon
  push Not at hcon
  have hS : (Finset.univ.image Q.f) ⊆ Finset.univ.erase x := by
    intro y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_erase.mpr ⟨hcon i, Finset.mem_univ _⟩
  have h1 : (Finset.univ.image Q.f).card = 9 := by
    rw [Finset.card_image_of_injective _ (fun i j h => Q.inj h), Finset.card_univ,
      Fintype.card_fin]
  have h2 : (Finset.univ.erase x).card = 8 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hcard]
  have h3 := Finset.card_le_card hS
  omega

lemma k9_head_adj {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (Q : PathVec H 8) (p : Fin 7)
    (hp : p ∈ k9A1 H Q) :
    H.Adj (Q.f 0) (Q.f ⟨p.1 + 1, by omega⟩) :=
  (k9A1_mem_iff H Q p).mp hp

lemma k9_tail_adj {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 9) (hmin : ∀ x, 3 ≤ H.degree x)
    (A : Finset W) (hAne : A.Nonempty) (hA3 : ∀ x, H.degree x = 3 → x ∈ A)
    (hnoend : ∀ Q : PathVec H 8, Q.f 0 ∉ A ∧ Q.f (Fin.last 8) ∉ A)
    (Q : PathVec H 8) (p : Fin 7) (hp : p ∉ k9A1 H Q) :
    H.Adj (Q.f ⟨p.1, by omega⟩) (Q.f (Fin.last 8)) := by
  refine (k9_adj8_iff H hcard hmin A hAne hA3 hnoend Q p).mpr ?_
  rw [← k9A1_mem_iff H Q p]
  exact hp

/-! ### The rotation clauses with explicit `Fin 9` indices -/

lemma k9_rotL_at {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 9) (hmin : ∀ x, 3 ≤ H.degree x)
    (A : Finset W) (hAne : A.Nonempty) (hA3 : ∀ x, H.degree x = 3 → x ∈ A)
    (hnoend : ∀ Q : PathVec H 8, Q.f 0 ∉ A ∧ Q.f (Fin.last 8) ∉ A)
    (Q : PathVec H 8) (j : Fin 9) (hj2 : 2 ≤ j.1) (hadj : H.Adj (Q.f 0) (Q.f j))
    (p : Fin 7) (a b : Fin 9)
    (h1 : a.1 = (if p.1 + 1 ≤ j.1 - 1 then j.1 - 1 - (p.1 + 1) else p.1 + 1))
    (h2 : b.1 = (if p.1 ≤ j.1 - 1 then j.1 - 1 - p.1 else p.1)) :
    ¬ (H.Adj (Q.f ⟨j.1 - 1, by omega⟩) (Q.f a) ∧
        H.Adj (Q.f b) (Q.f (Fin.last 8))) := by
  have ha : a = (⟨if p.1 + 1 ≤ j.1 - 1 then j.1 - 1 - (p.1 + 1) else p.1 + 1,
      by split_ifs <;> omega⟩ : Fin 9) := Fin.ext h1
  have hb : b = (⟨if p.1 ≤ j.1 - 1 then j.1 - 1 - p.1 else p.1,
      by split_ifs <;> omega⟩ : Fin 9) := Fin.ext h2
  intro hcon
  rw [ha, hb] at hcon
  exact k9_rotL_clause H hcard hmin A hAne hA3 hnoend Q j.1 hj2 j.2 hadj p hcon

lemma k9_rotR_at {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 9) (hmin : ∀ x, 3 ≤ H.degree x)
    (A : Finset W) (hAne : A.Nonempty) (hA3 : ∀ x, H.degree x = 3 → x ∈ A)
    (hnoend : ∀ Q : PathVec H 8, Q.f 0 ∉ A ∧ Q.f (Fin.last 8) ∉ A)
    (Q : PathVec H 8) (j : Fin 9) (hj2 : 2 ≤ j.1) (hj8 : j.1 < 8)
    (hadj : H.Adj (Q.f (Fin.last 8)) (Q.f ⟨j.1 - 1, by omega⟩))
    (p : Fin 7) (a b : Fin 9)
    (h1 : a.1 = (if p.1 + 1 ≤ j.1 - 1 then p.1 + 1 else j.1 + 7 - p.1))
    (h2 : b.1 = (if p.1 ≤ j.1 - 1 then p.1 else j.1 + 8 - p.1)) :
    ¬ (H.Adj (Q.f 0) (Q.f a) ∧ H.Adj (Q.f b) (Q.f j)) := by
  have ha : a = (⟨if p.1 + 1 ≤ j.1 - 1 then p.1 + 1 else j.1 + 7 - p.1,
      by split_ifs <;> omega⟩ : Fin 9) := Fin.ext h1
  have hb : b = (⟨if p.1 ≤ j.1 - 1 then p.1 else j.1 + 8 - p.1,
      by split_ifs <;> omega⟩ : Fin 9) := Fin.ext h2
  intro hcon
  rw [ha, hb] at hcon
  exact k9_rotR_clause H hcard hmin A hAne hA3 hnoend Q j.1 hj2 hj8 hadj p hcon

/-! ### `0 ∈ A1` and the `20`-way split -/

lemma k9A1_zero_mem {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (Q : PathVec H 8) :
    (0 : Fin 7) ∈ k9A1 H Q := by
  rw [k9A1_mem_iff]
  have h := Q.adj (0 : Fin 8)
  simpa using h

lemma k9A1_cases {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (Q : PathVec H 8)
    (h4 : (k9A1 H Q).card = 4) :
    k9A1 H Q = {0,1,2,3} ∨ k9A1 H Q = {0,1,2,4} ∨ k9A1 H Q = {0,1,2,5} ∨
    k9A1 H Q = {0,1,2,6} ∨ k9A1 H Q = {0,1,3,4} ∨ k9A1 H Q = {0,1,3,5} ∨
    k9A1 H Q = {0,1,3,6} ∨ k9A1 H Q = {0,1,4,5} ∨ k9A1 H Q = {0,1,4,6} ∨
    k9A1 H Q = {0,1,5,6} ∨ k9A1 H Q = {0,2,3,4} ∨ k9A1 H Q = {0,2,3,5} ∨
    k9A1 H Q = {0,2,3,6} ∨ k9A1 H Q = {0,2,4,5} ∨ k9A1 H Q = {0,2,4,6} ∨
    k9A1 H Q = {0,2,5,6} ∨ k9A1 H Q = {0,3,4,5} ∨ k9A1 H Q = {0,3,4,6} ∨
    k9A1 H Q = {0,3,5,6} ∨ k9A1 H Q = {0,4,5,6} := by
  have h0 : (0 : Fin 7) ∈ k9A1 H Q := k9A1_zero_mem H Q
  have hB : ((k9A1 H Q).erase 0).card = 3 := by
    rw [Finset.card_erase_of_mem h0, h4]
  obtain ⟨a, b, c, hab, hac, hbc, hBeq⟩ := Finset.card_eq_three.mp hB
  have hA1 : k9A1 H Q = insert 0 {a, b, c} := by
    rw [← hBeq]
    exact (Finset.insert_erase h0).symm
  have ha0 : a ≠ 0 := (Finset.mem_erase.mp (by rw [hBeq]; simp : a ∈ (k9A1 H Q).erase 0)).1
  have hb0 : b ≠ 0 := (Finset.mem_erase.mp (by rw [hBeq]; simp : b ∈ (k9A1 H Q).erase 0)).1
  have hc0 : c ≠ 0 := (Finset.mem_erase.mp (by rw [hBeq]; simp : c ∈ (k9A1 H Q).erase 0)).1
  rw [hA1]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first
    | exact absurd rfl ha0
    | exact absurd rfl hb0
    | exact absurd rfl hc0
    | exact absurd rfl hab
    | exact absurd rfl hac
    | exact absurd rfl hbc
    | decide

/-- The conclusion of `K9Kernel`. -/
def K9Conc {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (A : Finset W) : Prop :=
  ∃ S : Finset W, S.card ≤ 4 ∧
    (∀ x ∈ S, ∃ a ∈ S ∩ A, ReachIn H S x a) ∧
    (∀ x : W, x ∈ A ∪ S ∨ ∃ d ∈ S, H.Adj x d)

/-! ### Neighbour counting at a position of degree 4 -/

/-- If every neighbour of _i is at a base index B or at a chord position p + 1 with
p ∈ L, then deg v_i ≤ |B| + |L|. -/
lemma k9_card_le_of {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 9) (Q : PathVec H 8)
    (i : Fin 9) (B : Finset (Fin 9)) (L : Finset (Fin 7))
    (hsub : ∀ j : Fin 9, H.Adj (Q.f i) (Q.f j) → j ∈ B ∨ ∃ p ∈ L, p.1 + 1 = j.1) :
    H.degree (Q.f i) ≤ B.card + L.card := by
  classical
  have hN : H.neighborFinset (Q.f i) ⊆
      (B ∪ L.image (fun p : Fin 7 => (⟨p.1 + 1, by omega⟩ : Fin 9))).image Q.f := by
    intro x hx
    rw [H.mem_neighborFinset] at hx
    obtain ⟨j, rfl⟩ := k9_f_surj H hcard Q x
    refine Finset.mem_image.mpr ⟨j, ?_, rfl⟩
    rcases hsub j hx with h | ⟨p, hp, hj⟩
    · exact Finset.mem_union_left _ h
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, ?_⟩)
      exact Fin.ext hj
  have h1 : (H.neighborFinset (Q.f i)).card ≤
      ((B ∪ L.image (fun p : Fin 7 => (⟨p.1 + 1, by omega⟩ : Fin 9))).image Q.f).card :=
    Finset.card_le_card hN
  have h2 : ((B ∪ L.image (fun p : Fin 7 => (⟨p.1 + 1, by omega⟩ : Fin 9))).image Q.f).card
      ≤ (B ∪ L.image (fun p : Fin 7 => (⟨p.1 + 1, by omega⟩ : Fin 9))).card :=
    Finset.card_image_le
  have h3 : (B ∪ L.image (fun p : Fin 7 => (⟨p.1 + 1, by omega⟩ : Fin 9))).card
      ≤ B.card + (L.image (fun p : Fin 7 => (⟨p.1 + 1, by omega⟩ : Fin 9))).card :=
    Finset.card_union_le B _
  have h4 : (L.image (fun p : Fin 7 => (⟨p.1 + 1, by omega⟩ : Fin 9))).card ≤ L.card :=
    Finset.card_image_le
  rw [H.card_neighborFinset_eq_degree] at h1
  omega

/-- Degree-4 forcing: if |B| + |L| = 4, B and the chord positions L are disjoint,
and every neighbour of _i is at a base index or in L, then **every** chord in L is
an edge at _i. -/
lemma k9_forces_of {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 9) (Q : PathVec H 8)
    (i : Fin 9) (B : Finset (Fin 9)) (L : Finset (Fin 7))
    (hsub : ∀ j : Fin 9, H.Adj (Q.f i) (Q.f j) → j ∈ B ∨ ∃ p ∈ L, p.1 + 1 = j.1)
    (hdisj : ∀ b ∈ B, ∀ p ∈ L, b.1 ≠ p.1 + 1)
    (hdeg : H.degree (Q.f i) = 4) (hcardBL : B.card + L.card = 4) :
    ∀ p ∈ L, H.Adj (Q.f i) (Q.f ⟨p.1 + 1, by omega⟩) := by
  classical
  have hφinj : Function.Injective (fun p : Fin 7 => (⟨p.1 + 1, by omega⟩ : Fin 9)) := by
    intro p q h
    have h' : p.1 + 1 = q.1 + 1 := by simpa using congrArg Fin.val h
    exact Fin.ext (by omega)
  let S : Finset (Fin 9) := B ∪ L.image (fun p : Fin 7 => (⟨p.1 + 1, by omega⟩ : Fin 9))
  have hSsub : H.neighborFinset (Q.f i) ⊆ S.image Q.f := by
    intro x hx
    rw [H.mem_neighborFinset] at hx
    obtain ⟨j, rfl⟩ := k9_f_surj H hcard Q x
    refine Finset.mem_image.mpr ⟨j, ?_, rfl⟩
    rcases hsub j hx with h | ⟨p, hp, hj⟩
    · exact Finset.mem_union_left _ h
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, ?_⟩)
      exact Fin.ext hj
  have hdisj' : Disjoint B (L.image (fun p : Fin 7 => (⟨p.1 + 1, by omega⟩ : Fin 9))) := by
    rw [Finset.disjoint_left]
    intro b hb hbi
    obtain ⟨p, hpL, hbp⟩ := Finset.mem_image.mp hbi
    exact hdisj b hb p hpL (by rw [← hbp])
  have hScard : S.card = 4 := by
    show (B ∪ L.image (fun p : Fin 7 => (⟨p.1 + 1, by omega⟩ : Fin 9))).card = 4
    rw [Finset.card_union_of_disjoint hdisj', Finset.card_image_of_injective _ hφinj]
    omega
  have himgcard : (S.image Q.f).card = 4 := by
    rw [Finset.card_image_of_injective _ (fun a b h => Q.inj h), hScard]
  have hNcard : (H.neighborFinset (Q.f i)).card = 4 := by
    rw [H.card_neighborFinset_eq_degree]; exact hdeg
  have hEq : H.neighborFinset (Q.f i) = S.image Q.f :=
    Finset.eq_of_subset_of_card_le hSsub (by omega)
  intro p hpL
  have hmemS : (⟨p.1 + 1, by omega⟩ : Fin 9) ∈ S := by
    show (⟨p.1 + 1, by omega⟩ : Fin 9) ∈ B ∪ L.image (fun p : Fin 7 => (⟨p.1 + 1, by omega⟩ : Fin 9))
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hpL, rfl⟩)
  have hmemImg : Q.f (⟨p.1 + 1, by omega⟩ : Fin 9) ∈ S.image Q.f :=
    Finset.mem_image.mpr ⟨_, hmemS, rfl⟩
  rw [← hEq, H.mem_neighborFinset] at hmemImg
  exact hmemImg

/-! ### Membership in k9U and non-adjacency helpers -/

lemma k9U_mem_of_A1 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (Q : PathVec H 8)
    (p : Fin 7) (hp : p ∈ k9A1 H Q) :
    (⟨p.1, by omega⟩ : Fin 9) ∈ k9U H Q := by
  simp only [k9U, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
  exact Or.inr (Or.inr (Or.inl ⟨p, hp, rfl⟩))

lemma k9U_mem_of_A2 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (Q : PathVec H 8)
    (p : Fin 7) (hp : p ∈ k9A2 H Q) :
    (⟨p.1 + 1, by omega⟩ : Fin 9) ∈ k9U H Q := by
  simp only [k9U, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
  exact Or.inr (Or.inr (Or.inr ⟨p, hp, rfl⟩))

lemma k9U_mem_of_notA1 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 9) (hmin : ∀ x, 3 ≤ H.degree x)
    (A : Finset W) (hAne : A.Nonempty) (hA3 : ∀ x, H.degree x = 3 → x ∈ A)
    (hnoend : ∀ Q : PathVec H 8, Q.f 0 ∉ A ∧ Q.f (Fin.last 8) ∉ A)
    (Q : PathVec H 8) (p : Fin 7) (hp : p ∉ k9A1 H Q) :
    (⟨p.1 + 1, by omega⟩ : Fin 9) ∈ k9U H Q :=
  k9U_mem_of_A2 H Q p ((k9A2_mem_iff_notMem H hcard hmin A hAne hA3 hnoend Q p).mpr hp)

lemma k9_not_head_adj {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (Q : PathVec H 8)
    (p : Fin 7) (hp : p ∉ k9A1 H Q) :
    ¬ H.Adj (Q.f 0) (Q.f ⟨p.1 + 1, by omega⟩) :=
  fun h => hp ((k9A1_mem_iff H Q p).mpr h)

lemma k9_not_tail_adj {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 9) (hmin : ∀ x, 3 ≤ H.degree x)
    (A : Finset W) (hAne : A.Nonempty) (hA3 : ∀ x, H.degree x = 3 → x ∈ A)
    (hnoend : ∀ Q : PathVec H 8, Q.f 0 ∉ A ∧ Q.f (Fin.last 8) ∉ A)
    (Q : PathVec H 8) (p : Fin 7) (hp : p ∈ k9A1 H Q) :
    ¬ H.Adj (Q.f ⟨p.1, by omega⟩) (Q.f (Fin.last 8)) := by
  intro h
  have h2 := (k9_adj8_iff H hcard hmin A hAne hA3 hnoend Q p).mp h
  exact h2 ((k9A1_mem_iff H Q p).mp hp)

/-! ### The `20` mask cases -/

/-- The index set `{1,3,5,7}` of the `(1,3,5,7)` survivor. -/
def k9Cidx : Finset (Fin 9) := {1, 3, 5, 7}

lemma k9Cidx_compl (n : Fin 9) (h : n ∉ k9Cidx) :
    n = 0 ∨ n = 2 ∨ n = 4 ∨ n = 6 ∨ n = 8 := by
  fin_cases n <;> simp_all [k9Cidx]

private lemma k9_case_15 {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hcard : Fintype.card W = 9) (hmin : ∀ x, 3 ≤ H.degree x)
    (A : Finset W) (hAne : A.Nonempty) (hA3 : ∀ x, H.degree x = 3 → x ∈ A)
    (hnoend : ∀ Q : PathVec H 8, Q.f 0 ∉ A ∧ Q.f (Fin.last 8) ∉ A)
    (Q : PathVec H 8) (hmask : k9A1 H Q = {0,1,2,3}) :
    K9Conc H A := by
  have hu_1_5 : ¬ H.Adj (Q.f ⟨1, by norm_num⟩) (Q.f ⟨5, by norm_num⟩) := by
    intro hch
    refine k9_rotL_at H hcard hmin A hAne hA3 hnoend Q ⟨2, by norm_num⟩ (by norm_num) (k9_head_adj H Q ⟨1, by norm_num⟩ (by rw [hmask]; decide))
      ⟨4, by norm_num⟩ ⟨5, by norm_num⟩ ⟨4, by norm_num⟩ (by decide) (by decide) ⟨hch, k9_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨4, by norm_num⟩ (by rw [hmask]; decide)⟩
  have hu_1_6 : ¬ H.Adj (Q.f ⟨1, by norm_num⟩) (Q.f ⟨6, by norm_num⟩) := by
    intro hch
    refine k9_rotL_at H hcard hmin A hAne hA3 hnoend Q ⟨2, by norm_num⟩ (by norm_num) (k9_head_adj H Q ⟨1, by norm_num⟩ (by rw [hmask]; decide))
      ⟨5, by norm_num⟩ ⟨6, by norm_num⟩ ⟨5, by norm_num⟩ (by decide) (by decide) ⟨hch, k9_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨5, by norm_num⟩ (by rw [hmask]; decide)⟩
  have hu_1_7 : ¬ H.Adj (Q.f ⟨1, by norm_num⟩) (Q.f ⟨7, by norm_num⟩) := by
    intro hch
    refine k9_rotL_at H hcard hmin A hAne hA3 hnoend Q ⟨2, by norm_num⟩ (by norm_num) (k9_head_adj H Q ⟨1, by norm_num⟩ (by rw [hmask]; decide))
      ⟨6, by norm_num⟩ ⟨7, by norm_num⟩ ⟨6, by norm_num⟩ (by decide) (by decide) ⟨hch, k9_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨6, by norm_num⟩ (by rw [hmask]; decide)⟩
  have hu_2_5 : ¬ H.Adj (Q.f ⟨2, by norm_num⟩) (Q.f ⟨5, by norm_num⟩) := by
    intro hch
    refine k9_rotL_at H hcard hmin A hAne hA3 hnoend Q ⟨3, by norm_num⟩ (by norm_num) (k9_head_adj H Q ⟨2, by norm_num⟩ (by rw [hmask]; decide))
      ⟨4, by norm_num⟩ ⟨5, by norm_num⟩ ⟨4, by norm_num⟩ (by decide) (by decide) ⟨hch, k9_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨4, by norm_num⟩ (by rw [hmask]; decide)⟩
  have hu_2_6 : ¬ H.Adj (Q.f ⟨2, by norm_num⟩) (Q.f ⟨6, by norm_num⟩) := by
    intro hch
    refine k9_rotL_at H hcard hmin A hAne hA3 hnoend Q ⟨3, by norm_num⟩ (by norm_num) (k9_head_adj H Q ⟨2, by norm_num⟩ (by rw [hmask]; decide))
      ⟨5, by norm_num⟩ ⟨6, by norm_num⟩ ⟨5, by norm_num⟩ (by decide) (by decide) ⟨hch, k9_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨5, by norm_num⟩ (by rw [hmask]; decide)⟩
  have hu_2_7 : ¬ H.Adj (Q.f ⟨2, by norm_num⟩) (Q.f ⟨7, by norm_num⟩) := by
    intro hch
    refine k9_rotL_at H hcard hmin A hAne hA3 hnoend Q ⟨3, by norm_num⟩ (by norm_num) (k9_head_adj H Q ⟨2, by norm_num⟩ (by rw [hmask]; decide))
      ⟨6, by norm_num⟩ ⟨7, by norm_num⟩ ⟨6, by norm_num⟩ (by decide) (by decide) ⟨hch, k9_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨6, by norm_num⟩ (by rw [hmask]; decide)⟩
  have hu_3_6 : ¬ H.Adj (Q.f ⟨3, by norm_num⟩) (Q.f ⟨6, by norm_num⟩) := by
    intro hch
    refine k9_rotL_at H hcard hmin A hAne hA3 hnoend Q ⟨4, by norm_num⟩ (by norm_num) (k9_head_adj H Q ⟨3, by norm_num⟩ (by rw [hmask]; decide))
      ⟨5, by norm_num⟩ ⟨6, by norm_num⟩ ⟨5, by norm_num⟩ (by decide) (by decide) ⟨hch, k9_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨5, by norm_num⟩ (by rw [hmask]; decide)⟩
  have hu_3_7 : ¬ H.Adj (Q.f ⟨3, by norm_num⟩) (Q.f ⟨7, by norm_num⟩) := by
    intro hch
    refine k9_rotL_at H hcard hmin A hAne hA3 hnoend Q ⟨4, by norm_num⟩ (by norm_num) (k9_head_adj H Q ⟨3, by norm_num⟩ (by rw [hmask]; decide))
      ⟨6, by norm_num⟩ ⟨7, by norm_num⟩ ⟨6, by norm_num⟩ (by decide) (by decide) ⟨hch, k9_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨6, by norm_num⟩ (by rw [hmask]; decide)⟩
  have hsub_1 : ∀ j : Fin 9, H.Adj (Q.f ⟨1, by norm_num⟩) (Q.f j) → j ∈ ({0,2} : Finset (Fin 9)) ∨ ∃ p ∈ ({2,3} : Finset (Fin 7)), p.1 + 1 = j.1 := by
    intro j hj
    fin_cases j
    · exact Or.inl (by decide)
    · exact absurd hj (H.loopless.irrefl _)
    · exact Or.inl (by decide)
    · exact Or.inr ⟨⟨2, by norm_num⟩, by decide, by decide⟩
    · exact Or.inr ⟨⟨3, by norm_num⟩, by decide, by decide⟩
    · exact absurd hj (hu_1_5)
    · exact absurd hj (hu_1_6)
    · exact absurd hj (hu_1_7)
    · exact absurd hj (k9_not_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨1, by norm_num⟩ (by rw [hmask]; decide))
  have hdeg_1 : H.degree (Q.f ⟨1, by norm_num⟩) = 4 :=
    k9U_deg4 H hcard hmin A hAne hA3 hnoend Q ⟨1, by norm_num⟩ (k9U_mem_of_A1 H Q ⟨1, by norm_num⟩ (by rw [hmask]; decide))
  have hcb_1 : ({0,2} : Finset (Fin 9)).card + ({2,3} : Finset (Fin 7)).card = 4 := by decide
  have hforc_1 : ∀ p ∈ ({2,3} : Finset (Fin 7)), H.Adj (Q.f ⟨1, by norm_num⟩) (Q.f ⟨p.1 + 1, by omega⟩) :=
    k9_forces_of H hcard Q ⟨1, by norm_num⟩ ({0,2} : Finset (Fin 9)) ({2,3} : Finset (Fin 7)) hsub_1
      (by decide)
      hdeg_1 hcb_1
  have hsub_2 : ∀ j : Fin 9, H.Adj (Q.f ⟨2, by norm_num⟩) (Q.f j) → j ∈ ({0,1,3} : Finset (Fin 9)) ∨ ∃ p ∈ ({3} : Finset (Fin 7)), p.1 + 1 = j.1 := by
    intro j hj
    fin_cases j
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact absurd hj (H.loopless.irrefl _)
    · exact Or.inl (by decide)
    · exact Or.inr ⟨⟨3, by norm_num⟩, by decide, by decide⟩
    · exact absurd hj (hu_2_5)
    · exact absurd hj (hu_2_6)
    · exact absurd hj (hu_2_7)
    · exact absurd hj (k9_not_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨2, by norm_num⟩ (by rw [hmask]; decide))
  have hdeg_2 : H.degree (Q.f ⟨2, by norm_num⟩) = 4 :=
    k9U_deg4 H hcard hmin A hAne hA3 hnoend Q ⟨2, by norm_num⟩ (k9U_mem_of_A1 H Q ⟨2, by norm_num⟩ (by rw [hmask]; decide))
  have hcb_2 : ({0,1,3} : Finset (Fin 9)).card + ({3} : Finset (Fin 7)).card = 4 := by decide
  have hforc_2 : ∀ p ∈ ({3} : Finset (Fin 7)), H.Adj (Q.f ⟨2, by norm_num⟩) (Q.f ⟨p.1 + 1, by omega⟩) :=
    k9_forces_of H hcard Q ⟨2, by norm_num⟩ ({0,1,3} : Finset (Fin 9)) ({3} : Finset (Fin 7)) hsub_2
      (by decide)
      hdeg_2 hcb_2
  have hsub_6 : ∀ j : Fin 9, H.Adj (Q.f ⟨6, by norm_num⟩) (Q.f j) → j ∈ ({5,7,8} : Finset (Fin 9)) ∨ ∃ p ∈ ({3} : Finset (Fin 7)), p.1 + 1 = j.1 := by
    intro j hj
    fin_cases j
    · exact absurd hj (fun h => k9_not_head_adj H Q ⟨5, by norm_num⟩ (by rw [hmask]; decide) h.symm)
    · exact absurd hj (fun h => hu_1_6 h.symm)
    · exact absurd hj (fun h => hu_2_6 h.symm)
    · exact absurd hj (fun h => hu_3_6 h.symm)
    · exact Or.inr ⟨⟨3, by norm_num⟩, by decide, by decide⟩
    · exact Or.inl (by decide)
    · exact absurd hj (H.loopless.irrefl _)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
  have hdeg_6 : H.degree (Q.f ⟨6, by norm_num⟩) = 4 :=
    k9U_deg4 H hcard hmin A hAne hA3 hnoend Q ⟨6, by norm_num⟩ (k9U_mem_of_notA1 H hcard hmin A hAne hA3 hnoend Q ⟨5, by norm_num⟩ (by rw [hmask]; decide))
  have hcb_6 : ({5,7,8} : Finset (Fin 9)).card + ({3} : Finset (Fin 7)).card = 4 := by decide
  have hforc_6 : ∀ p ∈ ({3} : Finset (Fin 7)), H.Adj (Q.f ⟨6, by norm_num⟩) (Q.f ⟨p.1 + 1, by omega⟩) :=
    k9_forces_of H hcard Q ⟨6, by norm_num⟩ ({5,7,8} : Finset (Fin 9)) ({3} : Finset (Fin 7)) hsub_6
      (by decide)
      hdeg_6 hcb_6
  have hsub_7 : ∀ j : Fin 9, H.Adj (Q.f ⟨7, by norm_num⟩) (Q.f j) → j ∈ ({6,8} : Finset (Fin 9)) ∨ ∃ p ∈ ({3,4} : Finset (Fin 7)), p.1 + 1 = j.1 := by
    intro j hj
    fin_cases j
    · exact absurd hj (fun h => k9_not_head_adj H Q ⟨6, by norm_num⟩ (by rw [hmask]; decide) h.symm)
    · exact absurd hj (fun h => hu_1_7 h.symm)
    · exact absurd hj (fun h => hu_2_7 h.symm)
    · exact absurd hj (fun h => hu_3_7 h.symm)
    · exact Or.inr ⟨⟨3, by norm_num⟩, by decide, by decide⟩
    · exact Or.inr ⟨⟨4, by norm_num⟩, by decide, by decide⟩
    · exact Or.inl (by decide)
    · exact absurd hj (H.loopless.irrefl _)
    · exact Or.inl (by decide)
  have hdeg_7 : H.degree (Q.f ⟨7, by norm_num⟩) = 4 :=
    k9U_deg4 H hcard hmin A hAne hA3 hnoend Q ⟨7, by norm_num⟩ (k9U_mem_of_notA1 H hcard hmin A hAne hA3 hnoend Q ⟨6, by norm_num⟩ (by rw [hmask]; decide))
  have hcb_7 : ({6,8} : Finset (Fin 9)).card + ({3,4} : Finset (Fin 7)).card = 4 := by decide
  have hforc_7 : ∀ p ∈ ({3,4} : Finset (Fin 7)), H.Adj (Q.f ⟨7, by norm_num⟩) (Q.f ⟨p.1 + 1, by omega⟩) :=
    k9_forces_of H hcard Q ⟨7, by norm_num⟩ ({6,8} : Finset (Fin 9)) ({3,4} : Finset (Fin 7)) hsub_7
      (by decide)
      hdeg_7 hcb_7
  have h14 : H.Adj (Q.f ⟨1, by norm_num⟩) (Q.f ⟨4, by norm_num⟩) :=
    hforc_1 ⟨3, by norm_num⟩ (by decide)
  have h24 : H.Adj (Q.f ⟨2, by norm_num⟩) (Q.f ⟨4, by norm_num⟩) :=
    hforc_2 ⟨3, by norm_num⟩ (by decide)
  have h64 : H.Adj (Q.f ⟨6, by norm_num⟩) (Q.f ⟨4, by norm_num⟩) :=
    hforc_6 ⟨3, by norm_num⟩ (by decide)
  have h74 : H.Adj (Q.f ⟨7, by norm_num⟩) (Q.f ⟨4, by norm_num⟩) :=
    hforc_7 ⟨3, by norm_num⟩ (by decide)
  have hU : ∀ n : Fin 9, n ≠ 4 → n ∈ k9U H Q := by
    intro n hn
    fin_cases n
    · exact (by simp [k9U])
    · exact k9U_mem_of_A1 H Q ⟨1, by norm_num⟩ (by rw [hmask]; decide)
    · exact k9U_mem_of_A1 H Q ⟨2, by norm_num⟩ (by rw [hmask]; decide)
    · exact k9U_mem_of_A1 H Q ⟨3, by norm_num⟩ (by rw [hmask]; decide)
    · exact absurd rfl hn
    · exact k9U_mem_of_notA1 H hcard hmin A hAne hA3 hnoend Q ⟨4, by norm_num⟩ (by rw [hmask]; decide)
    · exact k9U_mem_of_notA1 H hcard hmin A hAne hA3 hnoend Q ⟨5, by norm_num⟩ (by rw [hmask]; decide)
    · exact k9U_mem_of_notA1 H hcard hmin A hAne hA3 hnoend Q ⟨6, by norm_num⟩ (by rw [hmask]; decide)
    · exact (by simp [k9U])
  have hAsub : ∀ x ∈ A, x = Q.f ⟨4, by norm_num⟩ := by
    intro x hxA
    obtain ⟨j, rfl⟩ := k9_f_surj H hcard Q x
    by_contra hne
    have hne' : j ≠ (⟨4, by norm_num⟩ : Fin 9) := fun h => hne (by rw [h])
    exact k9U_notMem H A hnoend Q j (hU j hne') hxA
  have h4A : Q.f ⟨4, by norm_num⟩ ∈ A := by
    obtain ⟨a, ha⟩ := hAne
    have h := hAsub a ha
    rw [h] at ha
    exact ha
  have hdom : ∀ x : W, x = Q.f ⟨4, by norm_num⟩ ∨ H.Adj (Q.f ⟨4, by norm_num⟩) x := by
    intro x
    obtain ⟨j, rfl⟩ := k9_f_surj H hcard Q x
    fin_cases j
    · exact Or.inr ((k9_head_adj H Q ⟨3, by norm_num⟩ (by rw [hmask]; decide)).symm)
    · exact Or.inr (h14.symm)
    · exact Or.inr (h24.symm)
    · exact Or.inr ((k9_path_adj H Q 3 (by norm_num)).symm)
    · exact Or.inl rfl
    · exact Or.inr (k9_path_adj H Q 4 (by norm_num))
    · exact Or.inr (h64.symm)
    · exact Or.inr (h74.symm)
    · exact Or.inr (k9_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨4, by norm_num⟩ (by rw [hmask]; decide))
  exact K9Kernel_of_universal H A (Q.f ⟨4, by norm_num⟩) h4A hdom
private lemma k9_case_23 {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hcard : Fintype.card W = 9) (hmin : ∀ x, 3 ≤ H.degree x)
    (A : Finset W) (hAne : A.Nonempty) (hA3 : ∀ x, H.degree x = 3 → x ∈ A)
    (hnoend : ∀ Q : PathVec H 8, Q.f 0 ∉ A ∧ Q.f (Fin.last 8) ∉ A)
    (Q : PathVec H 8) (hmask : k9A1 H Q = {0,1,2,4}) :
    False := by
  have hu_1_4 : ¬ H.Adj (Q.f ⟨1, by norm_num⟩) (Q.f ⟨4, by norm_num⟩) := by
    intro hch
    refine k9_rotL_at H hcard hmin A hAne hA3 hnoend Q ⟨2, by norm_num⟩ (by norm_num) (k9_head_adj H Q ⟨1, by norm_num⟩ (by rw [hmask]; decide))
      ⟨3, by norm_num⟩ ⟨4, by norm_num⟩ ⟨3, by norm_num⟩ (by decide) (by decide) ⟨hch, k9_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨3, by norm_num⟩ (by rw [hmask]; decide)⟩
  have hu_2_4 : ¬ H.Adj (Q.f ⟨2, by norm_num⟩) (Q.f ⟨4, by norm_num⟩) := by
    intro hch
    refine k9_rotL_at H hcard hmin A hAne hA3 hnoend Q ⟨3, by norm_num⟩ (by norm_num) (k9_head_adj H Q ⟨2, by norm_num⟩ (by rw [hmask]; decide))
      ⟨3, by norm_num⟩ ⟨4, by norm_num⟩ ⟨3, by norm_num⟩ (by decide) (by decide) ⟨hch, k9_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨3, by norm_num⟩ (by rw [hmask]; decide)⟩
  have hu_4_6 : ¬ H.Adj (Q.f ⟨4, by norm_num⟩) (Q.f ⟨6, by norm_num⟩) := by
    intro hch
    refine k9_rotL_at H hcard hmin A hAne hA3 hnoend Q ⟨5, by norm_num⟩ (by norm_num) (k9_head_adj H Q ⟨4, by norm_num⟩ (by rw [hmask]; decide))
      ⟨5, by norm_num⟩ ⟨6, by norm_num⟩ ⟨5, by norm_num⟩ (by decide) (by decide) ⟨hch, k9_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨5, by norm_num⟩ (by rw [hmask]; decide)⟩
  have hu_4_7 : ¬ H.Adj (Q.f ⟨4, by norm_num⟩) (Q.f ⟨7, by norm_num⟩) := by
    intro hch
    refine k9_rotL_at H hcard hmin A hAne hA3 hnoend Q ⟨5, by norm_num⟩ (by norm_num) (k9_head_adj H Q ⟨4, by norm_num⟩ (by rw [hmask]; decide))
      ⟨6, by norm_num⟩ ⟨7, by norm_num⟩ ⟨6, by norm_num⟩ (by decide) (by decide) ⟨hch, k9_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨6, by norm_num⟩ (by rw [hmask]; decide)⟩
  have hsub : ∀ j : Fin 9, H.Adj (Q.f ⟨4, by norm_num⟩) (Q.f j) → j ∈ ({3,5} : Finset (Fin 9)) ∨ ∃ p ∈ (∅ : Finset (Fin 7)), p.1 + 1 = j.1 := by
    intro j hj
    fin_cases j
    · exact absurd hj (fun h => k9_not_head_adj H Q ⟨3, by norm_num⟩ (by rw [hmask]; decide) h.symm)
    · exact absurd hj (fun h => hu_1_4 h.symm)
    · exact absurd hj (fun h => hu_2_4 h.symm)
    · exact Or.inl (by decide)
    · exact absurd hj (H.loopless.irrefl _)
    · exact Or.inl (by decide)
    · exact absurd hj (hu_4_6)
    · exact absurd hj (hu_4_7)
    · exact absurd hj (k9_not_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨4, by norm_num⟩ (by rw [hmask]; decide))
  have huU : (⟨4, by norm_num⟩ : Fin 9) ∈ k9U H Q := k9U_mem_of_A1 H Q ⟨4, by norm_num⟩ (by rw [hmask]; decide)
  have hdeg : H.degree (Q.f ⟨4, by norm_num⟩) = 4 :=
    k9U_deg4 H hcard hmin A hAne hA3 hnoend Q ⟨4, by norm_num⟩ huU
  have hle := k9_card_le_of H hcard Q ⟨4, by norm_num⟩ ({3,5} : Finset (Fin 9)) (∅ : Finset (Fin 7)) hsub
  have hBc : ({3,5} : Finset (Fin 9)).card = 2 := by decide
  have hLc : (∅ : Finset (Fin 7)).card = 0 := by decide
  rw [hBc, hLc] at hle
  omega
private lemma k9_case_39 {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hcard : Fintype.card W = 9) (hmin : ∀ x, 3 ≤ H.degree x)
    (A : Finset W) (hAne : A.Nonempty) (hA3 : ∀ x, H.degree x = 3 → x ∈ A)
    (hnoend : ∀ Q : PathVec H 8, Q.f 0 ∉ A ∧ Q.f (Fin.last 8) ∉ A)
    (Q : PathVec H 8) (hmask : k9A1 H Q = {0,1,2,5}) :
    False := by
  have hu_1_5 : ¬ H.Adj (Q.f ⟨1, by norm_num⟩) (Q.f ⟨5, by norm_num⟩) := by
    intro hch
    refine k9_rotL_at H hcard hmin A hAne hA3 hnoend Q ⟨2, by norm_num⟩ (by norm_num) (k9_head_adj H Q ⟨1, by norm_num⟩ (by rw [hmask]; decide))
      ⟨4, by norm_num⟩ ⟨5, by norm_num⟩ ⟨4, by norm_num⟩ (by decide) (by decide) ⟨hch, k9_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨4, by norm_num⟩ (by rw [hmask]; decide)⟩
  have hu_2_5 : ¬ H.Adj (Q.f ⟨2, by norm_num⟩) (Q.f ⟨5, by norm_num⟩) := by
    intro hch
    refine k9_rotL_at H hcard hmin A hAne hA3 hnoend Q ⟨3, by norm_num⟩ (by norm_num) (k9_head_adj H Q ⟨2, by norm_num⟩ (by rw [hmask]; decide))
      ⟨4, by norm_num⟩ ⟨5, by norm_num⟩ ⟨4, by norm_num⟩ (by decide) (by decide) ⟨hch, k9_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨4, by norm_num⟩ (by rw [hmask]; decide)⟩
  have hu_3_5 : ¬ H.Adj (Q.f ⟨3, by norm_num⟩) (Q.f ⟨5, by norm_num⟩) := by
    intro hch
    refine k9_rotL_at H hcard hmin A hAne hA3 hnoend Q ⟨6, by norm_num⟩ (by norm_num) (k9_head_adj H Q ⟨5, by norm_num⟩ (by rw [hmask]; decide))
      ⟨1, by norm_num⟩ ⟨3, by norm_num⟩ ⟨4, by norm_num⟩ (by decide) (by decide) ⟨hch.symm, k9_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨4, by norm_num⟩ (by rw [hmask]; decide)⟩
  have hu_5_7 : ¬ H.Adj (Q.f ⟨5, by norm_num⟩) (Q.f ⟨7, by norm_num⟩) := by
    intro hch
    refine k9_rotL_at H hcard hmin A hAne hA3 hnoend Q ⟨6, by norm_num⟩ (by norm_num) (k9_head_adj H Q ⟨5, by norm_num⟩ (by rw [hmask]; decide))
      ⟨6, by norm_num⟩ ⟨7, by norm_num⟩ ⟨6, by norm_num⟩ (by decide) (by decide) ⟨hch, k9_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨6, by norm_num⟩ (by rw [hmask]; decide)⟩
  have hsub : ∀ j : Fin 9, H.Adj (Q.f ⟨5, by norm_num⟩) (Q.f j) → j ∈ ({4,6} : Finset (Fin 9)) ∨ ∃ p ∈ (∅ : Finset (Fin 7)), p.1 + 1 = j.1 := by
    intro j hj
    fin_cases j
    · exact absurd hj (fun h => k9_not_head_adj H Q ⟨4, by norm_num⟩ (by rw [hmask]; decide) h.symm)
    · exact absurd hj (fun h => hu_1_5 h.symm)
    · exact absurd hj (fun h => hu_2_5 h.symm)
    · exact absurd hj (fun h => hu_3_5 h.symm)
    · exact Or.inl (by decide)
    · exact absurd hj (H.loopless.irrefl _)
    · exact Or.inl (by decide)
    · exact absurd hj (hu_5_7)
    · exact absurd hj (k9_not_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨5, by norm_num⟩ (by rw [hmask]; decide))
  have huU : (⟨5, by norm_num⟩ : Fin 9) ∈ k9U H Q := k9U_mem_of_A1 H Q ⟨5, by norm_num⟩ (by rw [hmask]; decide)
  have hdeg : H.degree (Q.f ⟨5, by norm_num⟩) = 4 :=
    k9U_deg4 H hcard hmin A hAne hA3 hnoend Q ⟨5, by norm_num⟩ huU
  have hle := k9_card_le_of H hcard Q ⟨5, by norm_num⟩ ({4,6} : Finset (Fin 9)) (∅ : Finset (Fin 7)) hsub
  have hBc : ({4,6} : Finset (Fin 9)).card = 2 := by decide
  have hLc : (∅ : Finset (Fin 7)).card = 0 := by decide
  rw [hBc, hLc] at hle
  omega
private lemma k9_case_71 {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hcard : Fintype.card W = 9) (hmin : ∀ x, 3 ≤ H.degree x)
    (A : Finset W) (hAne : A.Nonempty) (hA3 : ∀ x, H.degree x = 3 → x ∈ A)
    (hnoend : ∀ Q : PathVec H 8, Q.f 0 ∉ A ∧ Q.f (Fin.last 8) ∉ A)
    (Q : PathVec H 8) (hmask : k9A1 H Q = {0,1,2,6}) :
    False := by
  exact k9_rotR_at H hcard hmin A hAne hA3 hnoend Q ⟨4, by norm_num⟩ (by norm_num) (by norm_num) (k9_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨3, by norm_num⟩ (by rw [hmask]; decide)).symm
    ⟨4, by norm_num⟩ ⟨7, by norm_num⟩ ⟨8, by norm_num⟩ (by decide) (by decide) ⟨k9_head_adj H Q ⟨6, by norm_num⟩ (by rw [hmask]; decide), (k9_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨4, by norm_num⟩ (by rw [hmask]; decide)).symm⟩
private lemma k9_case_27 {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hcard : Fintype.card W = 9) (hmin : ∀ x, 3 ≤ H.degree x)
    (A : Finset W) (hAne : A.Nonempty) (hA3 : ∀ x, H.degree x = 3 → x ∈ A)
    (hnoend : ∀ Q : PathVec H 8, Q.f 0 ∉ A ∧ Q.f (Fin.last 8) ∉ A)
    (Q : PathVec H 8) (hmask : k9A1 H Q = {0,1,3,4}) :
    False := by
  have hu_1_3 : ¬ H.Adj (Q.f ⟨1, by norm_num⟩) (Q.f ⟨3, by norm_num⟩) := by
    intro hch
    refine k9_rotL_at H hcard hmin A hAne hA3 hnoend Q ⟨2, by norm_num⟩ (by norm_num) (k9_head_adj H Q ⟨1, by norm_num⟩ (by rw [hmask]; decide))
      ⟨2, by norm_num⟩ ⟨3, by norm_num⟩ ⟨2, by norm_num⟩ (by decide) (by decide) ⟨hch, k9_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨2, by norm_num⟩ (by rw [hmask]; decide)⟩
  have hu_1_4 : ¬ H.Adj (Q.f ⟨1, by norm_num⟩) (Q.f ⟨4, by norm_num⟩) := by
    intro hch
    refine k9_rotL_at H hcard hmin A hAne hA3 hnoend Q ⟨5, by norm_num⟩ (by norm_num) (k9_head_adj H Q ⟨4, by norm_num⟩ (by rw [hmask]; decide))
      ⟨2, by norm_num⟩ ⟨1, by norm_num⟩ ⟨2, by norm_num⟩ (by decide) (by decide) ⟨hch.symm, k9_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨2, by norm_num⟩ (by rw [hmask]; decide)⟩
  have hu_1_6 : ¬ H.Adj (Q.f ⟨1, by norm_num⟩) (Q.f ⟨6, by norm_num⟩) := by
    intro hch
    refine k9_rotL_at H hcard hmin A hAne hA3 hnoend Q ⟨2, by norm_num⟩ (by norm_num) (k9_head_adj H Q ⟨1, by norm_num⟩ (by rw [hmask]; decide))
      ⟨5, by norm_num⟩ ⟨6, by norm_num⟩ ⟨5, by norm_num⟩ (by decide) (by decide) ⟨hch, k9_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨5, by norm_num⟩ (by rw [hmask]; decide)⟩
  have hu_1_7 : ¬ H.Adj (Q.f ⟨1, by norm_num⟩) (Q.f ⟨7, by norm_num⟩) := by
    intro hch
    refine k9_rotL_at H hcard hmin A hAne hA3 hnoend Q ⟨2, by norm_num⟩ (by norm_num) (k9_head_adj H Q ⟨1, by norm_num⟩ (by rw [hmask]; decide))
      ⟨6, by norm_num⟩ ⟨7, by norm_num⟩ ⟨6, by norm_num⟩ (by decide) (by decide) ⟨hch, k9_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨6, by norm_num⟩ (by rw [hmask]; decide)⟩
  have hsub : ∀ j : Fin 9, H.Adj (Q.f ⟨1, by norm_num⟩) (Q.f j) → j ∈ ({0,2} : Finset (Fin 9)) ∨ ∃ p ∈ ({4} : Finset (Fin 7)), p.1 + 1 = j.1 := by
    intro j hj
    fin_cases j
    · exact Or.inl (by decide)
    · exact absurd hj (H.loopless.irrefl _)
    · exact Or.inl (by decide)
    · exact absurd hj (hu_1_3)
    · exact absurd hj (hu_1_4)
    · exact Or.inr ⟨⟨4, by norm_num⟩, by decide, by decide⟩
    · exact absurd hj (hu_1_6)
    · exact absurd hj (hu_1_7)
    · exact absurd hj (k9_not_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨1, by norm_num⟩ (by rw [hmask]; decide))
  have huU : (⟨1, by norm_num⟩ : Fin 9) ∈ k9U H Q := k9U_mem_of_A1 H Q ⟨1, by norm_num⟩ (by rw [hmask]; decide)
  have hdeg : H.degree (Q.f ⟨1, by norm_num⟩) = 4 :=
    k9U_deg4 H hcard hmin A hAne hA3 hnoend Q ⟨1, by norm_num⟩ huU
  have hle := k9_card_le_of H hcard Q ⟨1, by norm_num⟩ ({0,2} : Finset (Fin 9)) ({4} : Finset (Fin 7)) hsub
  have hBc : ({0,2} : Finset (Fin 9)).card = 2 := by decide
  have hLc : ({4} : Finset (Fin 7)).card = 1 := by decide
  rw [hBc, hLc] at hle
  omega
private lemma k9_case_43 {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hcard : Fintype.card W = 9) (hmin : ∀ x, 3 ≤ H.degree x)
    (A : Finset W) (hAne : A.Nonempty) (hA3 : ∀ x, H.degree x = 3 → x ∈ A)
    (hnoend : ∀ Q : PathVec H 8, Q.f 0 ∉ A ∧ Q.f (Fin.last 8) ∉ A)
    (Q : PathVec H 8) (hmask : k9A1 H Q = {0,1,3,5}) :
    False := by
  have hu_1_3 : ¬ H.Adj (Q.f ⟨1, by norm_num⟩) (Q.f ⟨3, by norm_num⟩) := by
    intro hch
    refine k9_rotL_at H hcard hmin A hAne hA3 hnoend Q ⟨2, by norm_num⟩ (by norm_num) (k9_head_adj H Q ⟨1, by norm_num⟩ (by rw [hmask]; decide))
      ⟨2, by norm_num⟩ ⟨3, by norm_num⟩ ⟨2, by norm_num⟩ (by decide) (by decide) ⟨hch, k9_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨2, by norm_num⟩ (by rw [hmask]; decide)⟩
  have hu_3_5 : ¬ H.Adj (Q.f ⟨3, by norm_num⟩) (Q.f ⟨5, by norm_num⟩) := by
    intro hch
    refine k9_rotL_at H hcard hmin A hAne hA3 hnoend Q ⟨4, by norm_num⟩ (by norm_num) (k9_head_adj H Q ⟨3, by norm_num⟩ (by rw [hmask]; decide))
      ⟨4, by norm_num⟩ ⟨5, by norm_num⟩ ⟨4, by norm_num⟩ (by decide) (by decide) ⟨hch, k9_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨4, by norm_num⟩ (by rw [hmask]; decide)⟩
  have hu_3_7 : ¬ H.Adj (Q.f ⟨3, by norm_num⟩) (Q.f ⟨7, by norm_num⟩) := by
    intro hch
    refine k9_rotL_at H hcard hmin A hAne hA3 hnoend Q ⟨4, by norm_num⟩ (by norm_num) (k9_head_adj H Q ⟨3, by norm_num⟩ (by rw [hmask]; decide))
      ⟨6, by norm_num⟩ ⟨7, by norm_num⟩ ⟨6, by norm_num⟩ (by decide) (by decide) ⟨hch, k9_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨6, by norm_num⟩ (by rw [hmask]; decide)⟩
  have hsub : ∀ j : Fin 9, H.Adj (Q.f ⟨3, by norm_num⟩) (Q.f j) → j ∈ ({2,4} : Finset (Fin 9)) ∨ ∃ p ∈ ({5} : Finset (Fin 7)), p.1 + 1 = j.1 := by
    intro j hj
    fin_cases j
    · exact absurd hj (fun h => k9_not_head_adj H Q ⟨2, by norm_num⟩ (by rw [hmask]; decide) h.symm)
    · exact absurd hj (fun h => hu_1_3 h.symm)
    · exact Or.inl (by decide)
    · exact absurd hj (H.loopless.irrefl _)
    · exact Or.inl (by decide)
    · exact absurd hj (hu_3_5)
    · exact Or.inr ⟨⟨5, by norm_num⟩, by decide, by decide⟩
    · exact absurd hj (hu_3_7)
    · exact absurd hj (k9_not_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨3, by norm_num⟩ (by rw [hmask]; decide))
  have huU : (⟨3, by norm_num⟩ : Fin 9) ∈ k9U H Q := k9U_mem_of_A1 H Q ⟨3, by norm_num⟩ (by rw [hmask]; decide)
  have hdeg : H.degree (Q.f ⟨3, by norm_num⟩) = 4 :=
    k9U_deg4 H hcard hmin A hAne hA3 hnoend Q ⟨3, by norm_num⟩ huU
  have hle := k9_card_le_of H hcard Q ⟨3, by norm_num⟩ ({2,4} : Finset (Fin 9)) ({5} : Finset (Fin 7)) hsub
  have hBc : ({2,4} : Finset (Fin 9)).card = 2 := by decide
  have hLc : ({5} : Finset (Fin 7)).card = 1 := by decide
  rw [hBc, hLc] at hle
  omega
private lemma k9_case_75 {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hcard : Fintype.card W = 9) (hmin : ∀ x, 3 ≤ H.degree x)
    (A : Finset W) (hAne : A.Nonempty) (hA3 : ∀ x, H.degree x = 3 → x ∈ A)
    (hnoend : ∀ Q : PathVec H 8, Q.f 0 ∉ A ∧ Q.f (Fin.last 8) ∉ A)
    (Q : PathVec H 8) (hmask : k9A1 H Q = {0,1,3,6}) :
    False := by
  exact k9_rotR_at H hcard hmin A hAne hA3 hnoend Q ⟨5, by norm_num⟩ (by norm_num) (by norm_num) (k9_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨4, by norm_num⟩ (by rw [hmask]; decide)).symm
    ⟨5, by norm_num⟩ ⟨7, by norm_num⟩ ⟨8, by norm_num⟩ (by decide) (by decide) ⟨k9_head_adj H Q ⟨6, by norm_num⟩ (by rw [hmask]; decide), (k9_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨5, by norm_num⟩ (by rw [hmask]; decide)).symm⟩
private lemma k9_case_51 {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hcard : Fintype.card W = 9) (hmin : ∀ x, 3 ≤ H.degree x)
    (A : Finset W) (hAne : A.Nonempty) (hA3 : ∀ x, H.degree x = 3 → x ∈ A)
    (hnoend : ∀ Q : PathVec H 8, Q.f 0 ∉ A ∧ Q.f (Fin.last 8) ∉ A)
    (Q : PathVec H 8) (hmask : k9A1 H Q = {0,1,4,5}) :
    False := by
  have hu_1_3 : ¬ H.Adj (Q.f ⟨1, by norm_num⟩) (Q.f ⟨3, by norm_num⟩) := by
    intro hch
    refine k9_rotL_at H hcard hmin A hAne hA3 hnoend Q ⟨2, by norm_num⟩ (by norm_num) (k9_head_adj H Q ⟨1, by norm_num⟩ (by rw [hmask]; decide))
      ⟨2, by norm_num⟩ ⟨3, by norm_num⟩ ⟨2, by norm_num⟩ (by decide) (by decide) ⟨hch, k9_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨2, by norm_num⟩ (by rw [hmask]; decide)⟩
  have hu_1_4 : ¬ H.Adj (Q.f ⟨1, by norm_num⟩) (Q.f ⟨4, by norm_num⟩) := by
    intro hch
    refine k9_rotL_at H hcard hmin A hAne hA3 hnoend Q ⟨2, by norm_num⟩ (by norm_num) (k9_head_adj H Q ⟨1, by norm_num⟩ (by rw [hmask]; decide))
      ⟨3, by norm_num⟩ ⟨4, by norm_num⟩ ⟨3, by norm_num⟩ (by decide) (by decide) ⟨hch, k9_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨3, by norm_num⟩ (by rw [hmask]; decide)⟩
  have hu_1_5 : ¬ H.Adj (Q.f ⟨1, by norm_num⟩) (Q.f ⟨5, by norm_num⟩) := by
    intro hch
    refine k9_rotL_at H hcard hmin A hAne hA3 hnoend Q ⟨6, by norm_num⟩ (by norm_num) (k9_head_adj H Q ⟨5, by norm_num⟩ (by rw [hmask]; decide))
      ⟨3, by norm_num⟩ ⟨1, by norm_num⟩ ⟨2, by norm_num⟩ (by decide) (by decide) ⟨hch.symm, k9_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨2, by norm_num⟩ (by rw [hmask]; decide)⟩
  have hu_1_7 : ¬ H.Adj (Q.f ⟨1, by norm_num⟩) (Q.f ⟨7, by norm_num⟩) := by
    intro hch
    refine k9_rotL_at H hcard hmin A hAne hA3 hnoend Q ⟨2, by norm_num⟩ (by norm_num) (k9_head_adj H Q ⟨1, by norm_num⟩ (by rw [hmask]; decide))
      ⟨6, by norm_num⟩ ⟨7, by norm_num⟩ ⟨6, by norm_num⟩ (by decide) (by decide) ⟨hch, k9_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨6, by norm_num⟩ (by rw [hmask]; decide)⟩
  have hsub : ∀ j : Fin 9, H.Adj (Q.f ⟨1, by norm_num⟩) (Q.f j) → j ∈ ({0,2} : Finset (Fin 9)) ∨ ∃ p ∈ ({5} : Finset (Fin 7)), p.1 + 1 = j.1 := by
    intro j hj
    fin_cases j
    · exact Or.inl (by decide)
    · exact absurd hj (H.loopless.irrefl _)
    · exact Or.inl (by decide)
    · exact absurd hj (hu_1_3)
    · exact absurd hj (hu_1_4)
    · exact absurd hj (hu_1_5)
    · exact Or.inr ⟨⟨5, by norm_num⟩, by decide, by decide⟩
    · exact absurd hj (hu_1_7)
    · exact absurd hj (k9_not_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨1, by norm_num⟩ (by rw [hmask]; decide))
  have huU : (⟨1, by norm_num⟩ : Fin 9) ∈ k9U H Q := k9U_mem_of_A1 H Q ⟨1, by norm_num⟩ (by rw [hmask]; decide)
  have hdeg : H.degree (Q.f ⟨1, by norm_num⟩) = 4 :=
    k9U_deg4 H hcard hmin A hAne hA3 hnoend Q ⟨1, by norm_num⟩ huU
  have hle := k9_card_le_of H hcard Q ⟨1, by norm_num⟩ ({0,2} : Finset (Fin 9)) ({5} : Finset (Fin 7)) hsub
  have hBc : ({0,2} : Finset (Fin 9)).card = 2 := by decide
  have hLc : ({5} : Finset (Fin 7)).card = 1 := by decide
  rw [hBc, hLc] at hle
  omega
private lemma k9_case_83 {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hcard : Fintype.card W = 9) (hmin : ∀ x, 3 ≤ H.degree x)
    (A : Finset W) (hAne : A.Nonempty) (hA3 : ∀ x, H.degree x = 3 → x ∈ A)
    (hnoend : ∀ Q : PathVec H 8, Q.f 0 ∉ A ∧ Q.f (Fin.last 8) ∉ A)
    (Q : PathVec H 8) (hmask : k9A1 H Q = {0,1,4,6}) :
    False := by
  exact k9_rotR_at H hcard hmin A hAne hA3 hnoend Q ⟨3, by norm_num⟩ (by norm_num) (by norm_num) (k9_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨2, by norm_num⟩ (by rw [hmask]; decide)).symm
    ⟨3, by norm_num⟩ ⟨7, by norm_num⟩ ⟨8, by norm_num⟩ (by decide) (by decide) ⟨k9_head_adj H Q ⟨6, by norm_num⟩ (by rw [hmask]; decide), (k9_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨3, by norm_num⟩ (by rw [hmask]; decide)).symm⟩
private lemma k9_case_99 {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hcard : Fintype.card W = 9) (hmin : ∀ x, 3 ≤ H.degree x)
    (A : Finset W) (hAne : A.Nonempty) (hA3 : ∀ x, H.degree x = 3 → x ∈ A)
    (hnoend : ∀ Q : PathVec H 8, Q.f 0 ∉ A ∧ Q.f (Fin.last 8) ∉ A)
    (Q : PathVec H 8) (hmask : k9A1 H Q = {0,1,5,6}) :
    False := by
  exact k9_rotR_at H hcard hmin A hAne hA3 hnoend Q ⟨3, by norm_num⟩ (by norm_num) (by norm_num) (k9_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨2, by norm_num⟩ (by rw [hmask]; decide)).symm
    ⟨3, by norm_num⟩ ⟨7, by norm_num⟩ ⟨8, by norm_num⟩ (by decide) (by decide) ⟨k9_head_adj H Q ⟨6, by norm_num⟩ (by rw [hmask]; decide), (k9_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨3, by norm_num⟩ (by rw [hmask]; decide)).symm⟩
private lemma k9_case_29 {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hcard : Fintype.card W = 9) (hmin : ∀ x, 3 ≤ H.degree x)
    (A : Finset W) (hAne : A.Nonempty) (hA3 : ∀ x, H.degree x = 3 → x ∈ A)
    (hnoend : ∀ Q : PathVec H 8, Q.f 0 ∉ A ∧ Q.f (Fin.last 8) ∉ A)
    (Q : PathVec H 8) (hmask : k9A1 H Q = {0,2,3,4}) :
    False := by
  exact k9_rotL_at H hcard hmin A hAne hA3 hnoend Q ⟨4, by norm_num⟩ (by norm_num) (k9_head_adj H Q ⟨3, by norm_num⟩ (by rw [hmask]; decide))
    ⟨2, by norm_num⟩ ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ (by decide) (by decide) ⟨(k9_head_adj H Q ⟨2, by norm_num⟩ (by rw [hmask]; decide)).symm, k9_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨1, by norm_num⟩ (by rw [hmask]; decide)⟩
private lemma k9_case_45 {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hcard : Fintype.card W = 9) (hmin : ∀ x, 3 ≤ H.degree x)
    (A : Finset W) (hAne : A.Nonempty) (hA3 : ∀ x, H.degree x = 3 → x ∈ A)
    (hnoend : ∀ Q : PathVec H 8, Q.f 0 ∉ A ∧ Q.f (Fin.last 8) ∉ A)
    (Q : PathVec H 8) (hmask : k9A1 H Q = {0,2,3,5}) :
    False := by
  exact k9_rotL_at H hcard hmin A hAne hA3 hnoend Q ⟨4, by norm_num⟩ (by norm_num) (k9_head_adj H Q ⟨3, by norm_num⟩ (by rw [hmask]; decide))
    ⟨2, by norm_num⟩ ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ (by decide) (by decide) ⟨(k9_head_adj H Q ⟨2, by norm_num⟩ (by rw [hmask]; decide)).symm, k9_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨1, by norm_num⟩ (by rw [hmask]; decide)⟩
private lemma k9_case_77 {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hcard : Fintype.card W = 9) (hmin : ∀ x, 3 ≤ H.degree x)
    (A : Finset W) (hAne : A.Nonempty) (hA3 : ∀ x, H.degree x = 3 → x ∈ A)
    (hnoend : ∀ Q : PathVec H 8, Q.f 0 ∉ A ∧ Q.f (Fin.last 8) ∉ A)
    (Q : PathVec H 8) (hmask : k9A1 H Q = {0,2,3,6}) :
    False := by
  exact k9_rotL_at H hcard hmin A hAne hA3 hnoend Q ⟨4, by norm_num⟩ (by norm_num) (k9_head_adj H Q ⟨3, by norm_num⟩ (by rw [hmask]; decide))
    ⟨2, by norm_num⟩ ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ (by decide) (by decide) ⟨(k9_head_adj H Q ⟨2, by norm_num⟩ (by rw [hmask]; decide)).symm, k9_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨1, by norm_num⟩ (by rw [hmask]; decide)⟩
private lemma k9_case_53 {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hcard : Fintype.card W = 9) (hmin : ∀ x, 3 ≤ H.degree x)
    (A : Finset W) (hAne : A.Nonempty) (hA3 : ∀ x, H.degree x = 3 → x ∈ A)
    (hnoend : ∀ Q : PathVec H 8, Q.f 0 ∉ A ∧ Q.f (Fin.last 8) ∉ A)
    (Q : PathVec H 8) (hmask : k9A1 H Q = {0,2,4,5}) :
    False := by
  exact k9_rotL_at H hcard hmin A hAne hA3 hnoend Q ⟨6, by norm_num⟩ (by norm_num) (k9_head_adj H Q ⟨5, by norm_num⟩ (by rw [hmask]; decide))
    ⟨4, by norm_num⟩ ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ (by decide) (by decide) ⟨(k9_head_adj H Q ⟨4, by norm_num⟩ (by rw [hmask]; decide)).symm, k9_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨1, by norm_num⟩ (by rw [hmask]; decide)⟩
private lemma k9_case_85 {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hcard : Fintype.card W = 9) (hmin : ∀ x, 3 ≤ H.degree x)
    (A : Finset W) (hAne : A.Nonempty) (hA3 : ∀ x, H.degree x = 3 → x ∈ A)
    (hnoend : ∀ Q : PathVec H 8, Q.f 0 ∉ A ∧ Q.f (Fin.last 8) ∉ A)
    (Q : PathVec H 8) (hmask : k9A1 H Q = {0,2,4,6}) :
    K9Conc H A := by
  have hu_2_4 : ¬ H.Adj (Q.f ⟨2, by norm_num⟩) (Q.f ⟨4, by norm_num⟩) := by
    intro hch
    refine k9_rotL_at H hcard hmin A hAne hA3 hnoend Q ⟨3, by norm_num⟩ (by norm_num) (k9_head_adj H Q ⟨2, by norm_num⟩ (by rw [hmask]; decide))
      ⟨3, by norm_num⟩ ⟨4, by norm_num⟩ ⟨3, by norm_num⟩ (by decide) (by decide) ⟨hch, k9_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨3, by norm_num⟩ (by rw [hmask]; decide)⟩
  have hu_2_6 : ¬ H.Adj (Q.f ⟨2, by norm_num⟩) (Q.f ⟨6, by norm_num⟩) := by
    intro hch
    refine k9_rotL_at H hcard hmin A hAne hA3 hnoend Q ⟨3, by norm_num⟩ (by norm_num) (k9_head_adj H Q ⟨2, by norm_num⟩ (by rw [hmask]; decide))
      ⟨5, by norm_num⟩ ⟨6, by norm_num⟩ ⟨5, by norm_num⟩ (by decide) (by decide) ⟨hch, k9_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨5, by norm_num⟩ (by rw [hmask]; decide)⟩
  have hu_4_6 : ¬ H.Adj (Q.f ⟨4, by norm_num⟩) (Q.f ⟨6, by norm_num⟩) := by
    intro hch
    refine k9_rotL_at H hcard hmin A hAne hA3 hnoend Q ⟨5, by norm_num⟩ (by norm_num) (k9_head_adj H Q ⟨4, by norm_num⟩ (by rw [hmask]; decide))
      ⟨5, by norm_num⟩ ⟨6, by norm_num⟩ ⟨5, by norm_num⟩ (by decide) (by decide) ⟨hch, k9_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨5, by norm_num⟩ (by rw [hmask]; decide)⟩
  have hsub_2 : ∀ j : Fin 9, H.Adj (Q.f ⟨2, by norm_num⟩) (Q.f j) → j ∈ ({1,3} : Finset (Fin 9)) ∨ ∃ p ∈ ({4,6} : Finset (Fin 7)), p.1 + 1 = j.1 := by
    intro j hj
    fin_cases j
    · exact absurd hj (fun h => k9_not_head_adj H Q ⟨1, by norm_num⟩ (by rw [hmask]; decide) h.symm)
    · exact Or.inl (by decide)
    · exact absurd hj (H.loopless.irrefl _)
    · exact Or.inl (by decide)
    · exact absurd hj (hu_2_4)
    · exact Or.inr ⟨⟨4, by norm_num⟩, by decide, by decide⟩
    · exact absurd hj (hu_2_6)
    · exact Or.inr ⟨⟨6, by norm_num⟩, by decide, by decide⟩
    · exact absurd hj (k9_not_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨2, by norm_num⟩ (by rw [hmask]; decide))
  have hdeg_2 : H.degree (Q.f ⟨2, by norm_num⟩) = 4 :=
    k9U_deg4 H hcard hmin A hAne hA3 hnoend Q ⟨2, by norm_num⟩ (k9U_mem_of_A1 H Q ⟨2, by norm_num⟩ (by rw [hmask]; decide))
  have hcb_2 : ({1,3} : Finset (Fin 9)).card + ({4,6} : Finset (Fin 7)).card = 4 := by decide
  have hforc_2 : ∀ p ∈ ({4,6} : Finset (Fin 7)), H.Adj (Q.f ⟨2, by norm_num⟩) (Q.f ⟨p.1 + 1, by omega⟩) :=
    k9_forces_of H hcard Q ⟨2, by norm_num⟩ ({1,3} : Finset (Fin 9)) ({4,6} : Finset (Fin 7)) hsub_2
      (by decide)
      hdeg_2 hcb_2
  have hsub_4 : ∀ j : Fin 9, H.Adj (Q.f ⟨4, by norm_num⟩) (Q.f j) → j ∈ ({3,5} : Finset (Fin 9)) ∨ ∃ p ∈ ({0,6} : Finset (Fin 7)), p.1 + 1 = j.1 := by
    intro j hj
    fin_cases j
    · exact absurd hj (fun h => k9_not_head_adj H Q ⟨3, by norm_num⟩ (by rw [hmask]; decide) h.symm)
    · exact Or.inr ⟨⟨0, by norm_num⟩, by decide, by decide⟩
    · exact absurd hj (fun h => hu_2_4 h.symm)
    · exact Or.inl (by decide)
    · exact absurd hj (H.loopless.irrefl _)
    · exact Or.inl (by decide)
    · exact absurd hj (hu_4_6)
    · exact Or.inr ⟨⟨6, by norm_num⟩, by decide, by decide⟩
    · exact absurd hj (k9_not_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨4, by norm_num⟩ (by rw [hmask]; decide))
  have hdeg_4 : H.degree (Q.f ⟨4, by norm_num⟩) = 4 :=
    k9U_deg4 H hcard hmin A hAne hA3 hnoend Q ⟨4, by norm_num⟩ (k9U_mem_of_A1 H Q ⟨4, by norm_num⟩ (by rw [hmask]; decide))
  have hcb_4 : ({3,5} : Finset (Fin 9)).card + ({0,6} : Finset (Fin 7)).card = 4 := by decide
  have hforc_4 : ∀ p ∈ ({0,6} : Finset (Fin 7)), H.Adj (Q.f ⟨4, by norm_num⟩) (Q.f ⟨p.1 + 1, by omega⟩) :=
    k9_forces_of H hcard Q ⟨4, by norm_num⟩ ({3,5} : Finset (Fin 9)) ({0,6} : Finset (Fin 7)) hsub_4
      (by decide)
      hdeg_4 hcb_4
  have hsub_6 : ∀ j : Fin 9, H.Adj (Q.f ⟨6, by norm_num⟩) (Q.f j) → j ∈ ({5,7} : Finset (Fin 9)) ∨ ∃ p ∈ ({0,2} : Finset (Fin 7)), p.1 + 1 = j.1 := by
    intro j hj
    fin_cases j
    · exact absurd hj (fun h => k9_not_head_adj H Q ⟨5, by norm_num⟩ (by rw [hmask]; decide) h.symm)
    · exact Or.inr ⟨⟨0, by norm_num⟩, by decide, by decide⟩
    · exact absurd hj (fun h => hu_2_6 h.symm)
    · exact Or.inr ⟨⟨2, by norm_num⟩, by decide, by decide⟩
    · exact absurd hj (fun h => hu_4_6 h.symm)
    · exact Or.inl (by decide)
    · exact absurd hj (H.loopless.irrefl _)
    · exact Or.inl (by decide)
    · exact absurd hj (k9_not_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨6, by norm_num⟩ (by rw [hmask]; decide))
  have hdeg_6 : H.degree (Q.f ⟨6, by norm_num⟩) = 4 :=
    k9U_deg4 H hcard hmin A hAne hA3 hnoend Q ⟨6, by norm_num⟩ (k9U_mem_of_A1 H Q ⟨6, by norm_num⟩ (by rw [hmask]; decide))
  have hcb_6 : ({5,7} : Finset (Fin 9)).card + ({0,2} : Finset (Fin 7)).card = 4 := by decide
  have hforc_6 : ∀ p ∈ ({0,2} : Finset (Fin 7)), H.Adj (Q.f ⟨6, by norm_num⟩) (Q.f ⟨p.1 + 1, by omega⟩) :=
    k9_forces_of H hcard Q ⟨6, by norm_num⟩ ({5,7} : Finset (Fin 9)) ({0,2} : Finset (Fin 7)) hsub_6
      (by decide)
      hdeg_6 hcb_6
  have h14 : H.Adj (Q.f ⟨1, by norm_num⟩) (Q.f ⟨4, by norm_num⟩) :=
    (hforc_4 ⟨0, by norm_num⟩ (by decide)).symm
  have h47 : H.Adj (Q.f ⟨4, by norm_num⟩) (Q.f ⟨7, by norm_num⟩) :=
    hforc_4 ⟨6, by norm_num⟩ (by decide)
  have h25 : H.Adj (Q.f ⟨2, by norm_num⟩) (Q.f ⟨5, by norm_num⟩) :=
    hforc_2 ⟨4, by norm_num⟩ (by decide)
  have h27 : H.Adj (Q.f ⟨2, by norm_num⟩) (Q.f ⟨7, by norm_num⟩) :=
    hforc_2 ⟨6, by norm_num⟩ (by decide)
  have h16 : H.Adj (Q.f ⟨1, by norm_num⟩) (Q.f ⟨6, by norm_num⟩) :=
    (hforc_6 ⟨0, by norm_num⟩ (by decide)).symm
  have h36 : H.Adj (Q.f ⟨3, by norm_num⟩) (Q.f ⟨6, by norm_num⟩) :=
    (hforc_6 ⟨2, by norm_num⟩ (by decide)).symm
  have hU85 : ∀ n : Fin 9, n ∉ k9Cidx → n ∈ k9U H Q := by
    intro n hn
    have hn' : n = 0 ∨ n = 2 ∨ n = 4 ∨ n = 6 ∨ n = 8 := k9Cidx_compl n hn
    rcases hn' with rfl | rfl | rfl | rfl | rfl
    · exact (by simp [k9U])
    · exact k9U_mem_of_A1 H Q ⟨2, by norm_num⟩ (by rw [hmask]; decide)
    · exact k9U_mem_of_A1 H Q ⟨4, by norm_num⟩ (by rw [hmask]; decide)
    · exact k9U_mem_of_A1 H Q ⟨6, by norm_num⟩ (by rw [hmask]; decide)
    · exact (by simp [k9U])
  let C0 : Finset W := k9Cidx.image Q.f
  have hCcard : C0.card = 4 := by
    show (k9Cidx.image Q.f).card = 4
    rw [Finset.card_image_of_injective _ (fun a b h => Q.inj h)]
    decide
  have hAC0 : A ⊆ C0 := by
    intro x hxA
    obtain ⟨j, rfl⟩ := k9_f_surj H hcard Q x
    have hjC : j ∈ k9Cidx := by
      by_contra hnot
      exact k9U_notMem H A hnoend Q j (hU85 j hnot) hxA
    exact Finset.mem_image.mpr ⟨j, hjC, rfl⟩
  have hcross : ∀ c ∈ C0, ∀ x : W, x ∉ C0 → H.Adj c x := by
    intro c hc x hx
    obtain ⟨i, hiC, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨j, rfl⟩ := k9_f_surj H hcard Q x
    have hjC : ¬ j ∈ k9Cidx := by
      intro h; exact hx (Finset.mem_image.mpr ⟨j, h, rfl⟩)
    clear hx hc
    have hi' : i = 1 ∨ i = 3 ∨ i = 5 ∨ i = 7 := by
      simpa [k9Cidx] using hiC
    have hj' : j = 0 ∨ j = 2 ∨ j = 4 ∨ j = 6 ∨ j = 8 := k9Cidx_compl j hjC
    rcases hi' with rfl | rfl | rfl | rfl <;>
      rcases hj' with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact (k9_head_adj H Q ⟨0, by norm_num⟩ (by rw [hmask]; decide)).symm
      | exact k9_path_adj H Q 1 (by norm_num)
      | exact h14
      | exact h16
      | exact k9_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨1, by norm_num⟩ (by rw [hmask]; decide)
      | exact (k9_head_adj H Q ⟨2, by norm_num⟩ (by rw [hmask]; decide)).symm
      | exact (k9_path_adj H Q 2 (by norm_num)).symm
      | exact k9_path_adj H Q 3 (by norm_num)
      | exact h36
      | exact k9_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨3, by norm_num⟩ (by rw [hmask]; decide)
      | exact (k9_head_adj H Q ⟨4, by norm_num⟩ (by rw [hmask]; decide)).symm
      | exact (h25).symm
      | exact (k9_path_adj H Q 4 (by norm_num)).symm
      | exact k9_path_adj H Q 5 (by norm_num)
      | exact k9_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨5, by norm_num⟩ (by rw [hmask]; decide)
      | exact (k9_head_adj H Q ⟨6, by norm_num⟩ (by rw [hmask]; decide)).symm
      | exact (h27).symm
      | exact (h47).symm
      | exact (k9_path_adj H Q 6 (by norm_num)).symm
      | exact k9_adj7_8 H Q
  exact K9Kernel_of_four_set H hcard A C0 hAne hCcard hAC0 hcross
private lemma k9_case_101 {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hcard : Fintype.card W = 9) (hmin : ∀ x, 3 ≤ H.degree x)
    (A : Finset W) (hAne : A.Nonempty) (hA3 : ∀ x, H.degree x = 3 → x ∈ A)
    (hnoend : ∀ Q : PathVec H 8, Q.f 0 ∉ A ∧ Q.f (Fin.last 8) ∉ A)
    (Q : PathVec H 8) (hmask : k9A1 H Q = {0,2,5,6}) :
    False := by
  exact k9_rotL_at H hcard hmin A hAne hA3 hnoend Q ⟨7, by norm_num⟩ (by norm_num) (k9_head_adj H Q ⟨6, by norm_num⟩ (by rw [hmask]; decide))
    ⟨5, by norm_num⟩ ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ (by decide) (by decide) ⟨(k9_head_adj H Q ⟨5, by norm_num⟩ (by rw [hmask]; decide)).symm, k9_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨1, by norm_num⟩ (by rw [hmask]; decide)⟩
private lemma k9_case_57 {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hcard : Fintype.card W = 9) (hmin : ∀ x, 3 ≤ H.degree x)
    (A : Finset W) (hAne : A.Nonempty) (hA3 : ∀ x, H.degree x = 3 → x ∈ A)
    (hnoend : ∀ Q : PathVec H 8, Q.f 0 ∉ A ∧ Q.f (Fin.last 8) ∉ A)
    (Q : PathVec H 8) (hmask : k9A1 H Q = {0,3,4,5}) :
    False := by
  exact k9_rotL_at H hcard hmin A hAne hA3 hnoend Q ⟨5, by norm_num⟩ (by norm_num) (k9_head_adj H Q ⟨4, by norm_num⟩ (by rw [hmask]; decide))
    ⟨3, by norm_num⟩ ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ (by decide) (by decide) ⟨(k9_head_adj H Q ⟨3, by norm_num⟩ (by rw [hmask]; decide)).symm, k9_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨1, by norm_num⟩ (by rw [hmask]; decide)⟩
private lemma k9_case_89 {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hcard : Fintype.card W = 9) (hmin : ∀ x, 3 ≤ H.degree x)
    (A : Finset W) (hAne : A.Nonempty) (hA3 : ∀ x, H.degree x = 3 → x ∈ A)
    (hnoend : ∀ Q : PathVec H 8, Q.f 0 ∉ A ∧ Q.f (Fin.last 8) ∉ A)
    (Q : PathVec H 8) (hmask : k9A1 H Q = {0,3,4,6}) :
    False := by
  exact k9_rotL_at H hcard hmin A hAne hA3 hnoend Q ⟨5, by norm_num⟩ (by norm_num) (k9_head_adj H Q ⟨4, by norm_num⟩ (by rw [hmask]; decide))
    ⟨3, by norm_num⟩ ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ (by decide) (by decide) ⟨(k9_head_adj H Q ⟨3, by norm_num⟩ (by rw [hmask]; decide)).symm, k9_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨1, by norm_num⟩ (by rw [hmask]; decide)⟩
private lemma k9_case_105 {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hcard : Fintype.card W = 9) (hmin : ∀ x, 3 ≤ H.degree x)
    (A : Finset W) (hAne : A.Nonempty) (hA3 : ∀ x, H.degree x = 3 → x ∈ A)
    (hnoend : ∀ Q : PathVec H 8, Q.f 0 ∉ A ∧ Q.f (Fin.last 8) ∉ A)
    (Q : PathVec H 8) (hmask : k9A1 H Q = {0,3,5,6}) :
    False := by
  exact k9_rotL_at H hcard hmin A hAne hA3 hnoend Q ⟨7, by norm_num⟩ (by norm_num) (k9_head_adj H Q ⟨6, by norm_num⟩ (by rw [hmask]; decide))
    ⟨5, by norm_num⟩ ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ (by decide) (by decide) ⟨(k9_head_adj H Q ⟨5, by norm_num⟩ (by rw [hmask]; decide)).symm, k9_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨1, by norm_num⟩ (by rw [hmask]; decide)⟩
private lemma k9_case_113 {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hcard : Fintype.card W = 9) (hmin : ∀ x, 3 ≤ H.degree x)
    (A : Finset W) (hAne : A.Nonempty) (hA3 : ∀ x, H.degree x = 3 → x ∈ A)
    (hnoend : ∀ Q : PathVec H 8, Q.f 0 ∉ A ∧ Q.f (Fin.last 8) ∉ A)
    (Q : PathVec H 8) (hmask : k9A1 H Q = {0,4,5,6}) :
    False := by
  exact k9_rotL_at H hcard hmin A hAne hA3 hnoend Q ⟨6, by norm_num⟩ (by norm_num) (k9_head_adj H Q ⟨5, by norm_num⟩ (by rw [hmask]; decide))
    ⟨4, by norm_num⟩ ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ (by decide) (by decide) ⟨(k9_head_adj H Q ⟨4, by norm_num⟩ (by rw [hmask]; decide)).symm, k9_tail_adj H hcard hmin A hAne hA3 hnoend Q ⟨1, by norm_num⟩ (by rw [hmask]; decide)⟩

/-- **Traceable branch of `K9Kernel`**: for a traceable `H` (a Hamiltonian path `Q`)
the kernel conclusion holds. -/
theorem k9_traceable_case {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 9) (hmin : ∀ x, 3 ≤ H.degree x)
    (A : Finset W) (hAne : A.Nonempty) (hA3 : ∀ x, H.degree x = 3 → x ∈ A)
    (hnoend : ∀ Q : PathVec H 8, Q.f 0 ∉ A ∧ Q.f (Fin.last 8) ∉ A)
    (Q : PathVec H 8) :
    K9Conc H A := by
  have h4 := k9A1_card H hcard hmin A hAne hA3 hnoend Q
  rcases k9A1_cases H Q h4 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact k9_case_15 hcard hmin A hAne hA3 hnoend Q h
  · exfalso; exact k9_case_23 hcard hmin A hAne hA3 hnoend Q h
  · exfalso; exact k9_case_39 hcard hmin A hAne hA3 hnoend Q h
  · exfalso; exact k9_case_71 hcard hmin A hAne hA3 hnoend Q h
  · exfalso; exact k9_case_27 hcard hmin A hAne hA3 hnoend Q h
  · exfalso; exact k9_case_43 hcard hmin A hAne hA3 hnoend Q h
  · exfalso; exact k9_case_75 hcard hmin A hAne hA3 hnoend Q h
  · exfalso; exact k9_case_51 hcard hmin A hAne hA3 hnoend Q h
  · exfalso; exact k9_case_83 hcard hmin A hAne hA3 hnoend Q h
  · exfalso; exact k9_case_99 hcard hmin A hAne hA3 hnoend Q h
  · exfalso; exact k9_case_29 hcard hmin A hAne hA3 hnoend Q h
  · exfalso; exact k9_case_45 hcard hmin A hAne hA3 hnoend Q h
  · exfalso; exact k9_case_77 hcard hmin A hAne hA3 hnoend Q h
  · exfalso; exact k9_case_53 hcard hmin A hAne hA3 hnoend Q h
  · exact k9_case_85 hcard hmin A hAne hA3 hnoend Q h
  · exfalso; exact k9_case_101 hcard hmin A hAne hA3 hnoend Q h
  · exfalso; exact k9_case_57 hcard hmin A hAne hA3 hnoend Q h
  · exfalso; exact k9_case_89 hcard hmin A hAne hA3 hnoend Q h
  · exfalso; exact k9_case_105 hcard hmin A hAne hA3 hnoend Q h
  · exfalso; exact k9_case_113 hcard hmin A hAne hA3 hnoend Q h

/-- **Reduction of K9Kernel to the non-traceable case**: the traceable case is
k9_traceable_case, so it remains to handle a 9-vertex graph with no Hamiltonian path
(hno vacuous-hypothesis form). -/
theorem K9Kernel_of_nontraceable.{w}
    (hnt : ∀ {W : Type w} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
      (hcard : Fintype.card W = 9) (hconn : H.Connected) (hmin : ∀ x, 3 ≤ H.degree x)
      (hno : ∀ Q : PathVec H 8, False) (A : Finset W), A.Nonempty →
      (∀ x, H.degree x = 3 → x ∈ A) → K9Conc H A) :
    K9Kernel.{w} := by
  classical
  intro W _ _ H _ hcard hconn hmin A hAne hA3 hnoend
  by_cases h : Nonempty (PathVec H 8)
  · obtain ⟨Q⟩ := h
    exact k9_traceable_case H hcard hmin A hAne hA3 hnoend Q
  · exact hnt H hcard hconn hmin (fun Q => h ⟨Q⟩) A hAne hA3

#print axioms WOWII190.K9Kernel_of_nontraceable
#print axioms WOWII190.k9_traceable_case
#print axioms WOWII190.k9A1_cases
#print axioms WOWII190.k9_card_le_of
#print axioms WOWII190.k9_forces_of
#print axioms WOWII190.k9_rotL_at

end WOWII190
