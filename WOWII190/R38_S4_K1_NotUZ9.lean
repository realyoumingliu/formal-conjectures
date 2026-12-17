import WOWII190.R38_S4_K1_NotUZ7
import WOWII190.R38_S4_K1_NotUZ8
import WOWII190.R38_Posa_Rotation

/-!
# `R38_S4_K1_NotUZ9.lean` — reusable reductions for `K9Kernel` (session 3)

This file contains 0-sorry, hypothesis-clean structural reductions for the
`(3, 9)` kernel `K9Kernel` of `R38_S4_K1_NotUZ7.lean`.

* `k9_ends_not_adj` : the two endpoints of a Hamiltonian path `Q : PathVec H 8`
  are non-adjacent (otherwise `Q` closes to a `CycleVec H 9`, contradicting
  `k9_no_hamcycle`).
* `k9A1`, `k9A2` : the position sets `A1 = {i in 1..7 : v0 ~ v_i}` and
  `A2 = {i in 1..7 : v_{i-1} ~ v_8}`, encoded as `Finset (Fin 7)` (`p` stands
  for `i = p+1` resp. `i-1 = p`).  We prove `|A1| = 4`, `|A2| = 3`,
  `A1 ∩ A2 = ∅`, `A1 ∪ A2 = univ`.
* `k9U` : the set of positions that are endpoints of the base path or of a
  single Pósa rotation (`rotateLeftPath`, `posa_rotate_right`);
  `k9U_deg4` and `k9U_notMem` show every `u ∈ k9U` has `H.degree (Q.f u) = 4`
  and `Q.f u ∉ A`.
* `K9Kernel_of_four_set` : a *local* structure-to-kernel lemma (given a
  4-set `C0 ⊇ A` complete to its complement, the kernel conclusion holds).
* `K9Kernel_of_universal` : if some `a ∈ A` is adjacent to every other vertex,
  then `S = {a}`.

No `sorry`, no `native_decide`, no new axioms.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

universe u

/-! ### The endpoints of a Hamiltonian path are non-adjacent -/

lemma k9_ends_not_adj {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 9)
    (A : Finset W) (hAne : A.Nonempty)
    (hnoend : ∀ Q : PathVec H 8, Q.f 0 ∉ A ∧ Q.f (Fin.last 8) ∉ A)
    (Q : PathVec H 8) :
    ¬ H.Adj (Q.f 0) (Q.f (Fin.last 8)) := by
  intro h
  have hcyc : CycleVec H 9 := by
    refine ⟨by omega, Q.f, Q.inj, ?_⟩
    intro i
    by_cases hi : i.1 < 8
    · have hq := Q.adj ⟨i.1, hi⟩
      have hcast : (⟨i.1, hi⟩ : Fin 8).castSucc = i := Fin.ext rfl
      have hsucc : (⟨i.1, hi⟩ : Fin 8).succ =
          (⟨(i.1 + 1) % 9, Nat.mod_lt _ (by omega)⟩ : Fin 9) := by
        apply Fin.ext
        show i.1 + 1 = (i.1 + 1) % 9
        rw [Nat.mod_eq_of_lt (by omega : i.1 + 1 < 9)]
      rw [hcast, hsucc] at hq
      exact hq
    · have hi8 : i.1 = 8 := by omega
      have hie : i = Fin.last 8 := Fin.ext hi8
      have hzero : (⟨(i.1 + 1) % 9, Nat.mod_lt _ (by omega)⟩ : Fin 9) = 0 := by
        apply Fin.ext
        show (i.1 + 1) % 9 = 0
        rw [hi8]
      rw [hzero, hie]
      exact h.symm
  exact k9_no_hamcycle H hcard A hAne hnoend hcyc

/-! ### The partition `{1..7} = A1 ⊔ A2` -/

/-- `A1` as a subset of `Fin 7`: `p ∈ A1` means `v0 ~ v_{p+1}`. -/
def k9A1 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (Q : PathVec H 8) : Finset (Fin 7) :=
  Finset.univ.filter (fun p : Fin 7 => H.Adj (Q.f 0) (Q.f ⟨p.1 + 1, by omega⟩))

/-- `A2` as a subset of `Fin 7`: `p ∈ A2` means `v_p ~ v_8`. -/
def k9A2 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (Q : PathVec H 8) : Finset (Fin 7) :=
  Finset.univ.filter (fun p : Fin 7 => H.Adj (Q.f ⟨p.1, by omega⟩) (Q.f (Fin.last 8)))

lemma k9A1_mem_iff {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (Q : PathVec H 8) (p : Fin 7) :
    p ∈ k9A1 H Q ↔ H.Adj (Q.f 0) (Q.f ⟨p.1 + 1, by omega⟩) := by
  simp [k9A1]

lemma k9A2_mem_iff {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (Q : PathVec H 8) (p : Fin 7) :
    p ∈ k9A2 H Q ↔ H.Adj (Q.f ⟨p.1, by omega⟩) (Q.f (Fin.last 8)) := by
  simp [k9A2]

/-- The head endpoints of `Q` see exactly `A1`. -/
lemma k9A1_card {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 9) (hmin : ∀ x, 3 ≤ H.degree x)
    (A : Finset W) (hAne : A.Nonempty) (hA3 : ∀ x, H.degree x = 3 → x ∈ A)
    (hnoend : ∀ Q : PathVec H 8, Q.f 0 ∉ A ∧ Q.f (Fin.last 8) ∉ A)
    (Q : PathVec H 8) :
    (k9A1 H Q).card = 4 := by
  classical
  have hsurj : ∀ x : W, ∃ i : Fin 9, Q.f i = x := by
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
  have hdeg := (k9_endpoint_deg4 H hcard hmin A hAne hA3 hnoend Q).1
  let g : Fin 7 → W := fun p => Q.f ⟨p.1 + 1, by omega⟩
  have hginj : Function.Injective g := by
    intro p q hpq
    have h := Q.inj hpq
    exact Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega)
  have hset : H.neighborFinset (Q.f 0) = (k9A1 H Q).image g := by
    ext x
    rw [H.mem_neighborFinset]
    constructor
    · intro hadj
      obtain ⟨i, hi⟩ := hsurj x
      have hne0 : i.1 ≠ 0 := by
        intro h0
        have hi0 : i = 0 := Fin.ext h0
        rw [hi0] at hi
        rw [← hi] at hadj
        exact H.loopless.irrefl (Q.f 0) hadj
      have hne8 : i.1 ≠ 8 := by
        intro h8
        have he : i = Fin.last 8 := Fin.ext h8
        have hx8 : x = Q.f (Fin.last 8) := by rw [← hi, he]
        exact k9_ends_not_adj H hcard A hAne hnoend Q (hx8 ▸ hadj)
      have hi17 : 1 ≤ i.1 ∧ i.1 ≤ 7 := by omega
      let p : Fin 7 := ⟨i.1 - 1, by omega⟩
      have hpval : p.1 + 1 = i.1 := by show i.1 - 1 + 1 = i.1; omega
      have hgx : g p = x := by
        rw [← hi]
        apply congrArg Q.f
        apply Fin.ext
        show p.1 + 1 = i.1
        exact hpval
      have hpA : p ∈ k9A1 H Q := by
        rw [k9A1_mem_iff]
        have hfin : (⟨p.1 + 1, by omega⟩ : Fin 9) = i := by
          apply Fin.ext; show p.1 + 1 = i.1; exact hpval
        rw [hfin]
        simpa [hi] using hadj
      exact Finset.mem_image.mpr ⟨p, hpA, hgx⟩
    · intro hximg
      obtain ⟨p, hpA, rfl⟩ := Finset.mem_image.mp hximg
      have hp := (k9A1_mem_iff H Q p).mp hpA
      exact hp
  have h1 : (H.neighborFinset (Q.f 0)).card = 4 := by
    rw [H.card_neighborFinset_eq_degree]
    exact hdeg
  rw [hset, Finset.card_image_of_injective _ hginj] at h1
  exact h1

/-- The tail endpoints of `Q` see exactly `A2` plus the path edge `v7 ~ v8`. -/
lemma k9A2_card {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 9) (hmin : ∀ x, 3 ≤ H.degree x)
    (A : Finset W) (hAne : A.Nonempty) (hA3 : ∀ x, H.degree x = 3 → x ∈ A)
    (hnoend : ∀ Q : PathVec H 8, Q.f 0 ∉ A ∧ Q.f (Fin.last 8) ∉ A)
    (Q : PathVec H 8) :
    (k9A2 H Q).card = 3 := by
  classical
  have hsurj : ∀ x : W, ∃ i : Fin 9, Q.f i = x := by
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
  have hdeg := (k9_endpoint_deg4 H hcard hmin A hAne hA3 hnoend Q).2
  let g : Fin 7 → W := fun p => Q.f ⟨p.1, by omega⟩
  have hginj : Function.Injective g := by
    intro p q hpq
    have h := Q.inj hpq
    exact Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; exact hv)
  have hv7not : Q.f (⟨7, by omega⟩ : Fin 9) ∉ (k9A2 H Q).image g := by
    intro hmem
    obtain ⟨p, -, hp⟩ := Finset.mem_image.mp hmem
    have h := Q.inj hp
    have hv := congrArg Fin.val h
    dsimp at hv
    omega
  have hset : H.neighborFinset (Q.f (Fin.last 8)) =
      insert (Q.f ⟨7, by omega⟩) ((k9A2 H Q).image g) := by
    ext x
    rw [H.mem_neighborFinset, Finset.mem_insert]
    constructor
    · intro hadj
      obtain ⟨i, hi⟩ := hsurj x
      have hne8 : i.1 ≠ 8 := by
        intro h8
        have hi8 : i = Fin.last 8 := Fin.ext h8
        rw [hi8] at hi
        rw [← hi] at hadj
        exact H.loopless.irrefl (Q.f (Fin.last 8)) hadj
      have hne0 : i.1 ≠ 0 := by
        intro h0
        have hi0 : i = 0 := Fin.ext h0
        rw [hi0] at hi
        have hx0 : x = Q.f 0 := by rw [← hi]
        exact (k9_ends_not_adj H hcard A hAne hnoend Q) (hx0 ▸ hadj.symm)
      by_cases h7 : i.1 = 7
      · left
        have hie : i = (⟨7, by omega⟩ : Fin 9) := Fin.ext h7
        rw [← hi, hie]
      · right
        have hi16 : 1 ≤ i.1 ∧ i.1 ≤ 6 := by omega
        let p : Fin 7 := ⟨i.1, by omega⟩
        have hpval : p.1 = i.1 := rfl
        have hgx : g p = x := by
          simpa [g, p] using hi
        have hpA : p ∈ k9A2 H Q := by
          rw [k9A2_mem_iff]
          have hfin : (⟨p.1, by omega⟩ : Fin 9) = i := by
            apply Fin.ext; show p.1 = i.1; exact hpval
          rw [hfin]
          simpa [hi] using hadj.symm
        exact Finset.mem_image.mpr ⟨p, hpA, hgx⟩
    · intro hmem
      rcases hmem with hx7 | hximg
      · rw [hx7]
        have hq := Q.adj (⟨7, by omega⟩ : Fin 8)
        have hcast : (⟨7, by omega⟩ : Fin 8).castSucc = (⟨7, by omega⟩ : Fin 9) := Fin.ext rfl
        have hsucc : (⟨7, by omega⟩ : Fin 8).succ = Fin.last 8 := Fin.ext rfl
        rw [← hcast, ← hsucc]
        exact hq.symm
      · obtain ⟨p, hpA, rfl⟩ := Finset.mem_image.mp hximg
        have hp := (k9A2_mem_iff H Q p).mp hpA
        exact hp.symm
  have h1 : (H.neighborFinset (Q.f (Fin.last 8))).card = 4 := by
    rw [H.card_neighborFinset_eq_degree]
    exact hdeg
  rw [hset, Finset.card_insert_of_notMem hv7not,
    Finset.card_image_of_injective _ hginj] at h1
  omega

lemma k9A2_zero_notMem {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 9)
    (A : Finset W) (hAne : A.Nonempty)
    (hnoend : ∀ Q : PathVec H 8, Q.f 0 ∉ A ∧ Q.f (Fin.last 8) ∉ A)
    (Q : PathVec H 8) :
    (0 : Fin 7) ∉ k9A2 H Q := by
  intro h
  have hp := (k9A2_mem_iff H Q 0).mp h
  have hfin : (⟨(0 : Fin 7).1, by omega⟩ : Fin 9) = 0 := Fin.ext rfl
  rw [hfin] at hp
  exact k9_ends_not_adj H hcard A hAne hnoend Q hp

lemma k9A_disjoint {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 9)
    (A : Finset W) (hAne : A.Nonempty)
    (hnoend : ∀ Q : PathVec H 8, Q.f 0 ∉ A ∧ Q.f (Fin.last 8) ∉ A)
    (Q : PathVec H 8) :
    Disjoint (k9A1 H Q) (k9A2 H Q) := by
  classical
  refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
  have h1 : H.Adj (Q.f 0) (Q.f ⟨p.1 + 1, by omega⟩) := (k9A1_mem_iff H Q p).mp hp1
  have h2 : H.Adj (Q.f ⟨p.1, by omega⟩) (Q.f (Fin.last 8)) := (k9A2_mem_iff H Q p).mp hp2
  let i : Fin 8 := ⟨p.1, by omega⟩
  have h0i : H.Adj (Q.f 0) (Q.f i.succ) := by
    convert h1 using 2
    apply Fin.ext
    show i.1 + 1 = p.1 + 1
    rfl
  have hik : H.Adj (Q.f i.castSucc) (Q.f (Fin.last 8)) := by
    convert h2 using 2
    apply Fin.ext
    show i.1 = p.1
    rfl
  obtain ⟨C, -⟩ := cycleVec_of_swap H (by omega : 2 ≤ 8) Q i h0i hik
  exact k9_no_hamcycle H hcard A hAne hnoend C

lemma k9A_union {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 9) (hmin : ∀ x, 3 ≤ H.degree x)
    (A : Finset W) (hAne : A.Nonempty) (hA3 : ∀ x, H.degree x = 3 → x ∈ A)
    (hnoend : ∀ Q : PathVec H 8, Q.f 0 ∉ A ∧ Q.f (Fin.last 8) ∉ A)
    (Q : PathVec H 8) :
    k9A1 H Q ∪ k9A2 H Q = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [Finset.card_union_of_disjoint (k9A_disjoint H hcard A hAne hnoend Q),
    k9A1_card H hcard hmin A hAne hA3 hnoend Q,
    k9A2_card H hcard hmin A hAne hA3 hnoend Q]
  simp

/-! ### The set `U` of rotation endpoints -/

/-- Positions in `Fin 9` that are endpoints of the base path or of a single
Pósa rotation of `Q`. -/
def k9U {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (Q : PathVec H 8) : Finset (Fin 9) :=
  insert (0 : Fin 9) (insert (Fin.last 8 : Fin 9)
    ((k9A1 H Q).image (fun p : Fin 7 => (⟨p.1, by omega⟩ : Fin 9)) ∪
     (k9A2 H Q).image (fun p : Fin 7 => (⟨p.1 + 1, by omega⟩ : Fin 9))))

lemma k9U_endpoint_of_mem {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (Q : PathVec H 8)
    (u : Fin 9) (hu : u ∈ k9U H Q) :
    ∃ P : PathVec H 8, P.f 0 = Q.f u ∨ P.f (Fin.last 8) = Q.f u := by
  classical
  simp only [k9U, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hu
  rcases hu with rfl | rfl | ⟨p, hp1, hup⟩ | ⟨p, hp2, hup⟩
  · exact ⟨Q, Or.inl rfl⟩
  · exact ⟨Q, Or.inr rfl⟩
  · by_cases hp0 : p.1 = 0
    · have hu0 : u = 0 := by
        rw [← hup]
        exact Fin.ext hp0
      rw [hu0]
      exact ⟨Q, Or.inl rfl⟩
    · have hpA1 : H.Adj (Q.f 0) (Q.f ⟨p.1 + 1, by omega⟩) := (k9A1_mem_iff H Q p).mp hp1
      let i : Fin 9 := ⟨p.1 + 1, by omega⟩
      have hi : 2 ≤ i.1 := by show 2 ≤ p.1 + 1; omega
      have hadj : H.Adj (Q.f 0) (Q.f i) := by simpa [i] using hpA1
      let L := rotateLeftPath Q i hi hadj
      refine ⟨L, Or.inl ?_⟩
      have hL0 := rotateLeftPath_f0 Q i hi hadj
      have h1 : (⟨i.1 - 1, by omega⟩ : Fin 9) = u := by
        simpa [i] using hup
      rw [hL0, h1]
  · have hpA2 : H.Adj (Q.f ⟨p.1, by omega⟩) (Q.f (Fin.last 8)) := (k9A2_mem_iff H Q p).mp hp2
    let i : Fin 9 := ⟨p.1, by omega⟩
    have hile : i.1 + 1 < 8 := by show p.1 + 1 < 8; omega
    have hadj : H.Adj (Q.f (Fin.last 8)) (Q.f i) := by simpa [i] using hpA2.symm
    obtain ⟨R, -, hRlast, -⟩ := posa_rotate_right Q i hile hadj
    refine ⟨R, Or.inr ?_⟩
    have h1 : (⟨i.1 + 1, Nat.lt_succ_of_lt hile⟩ : Fin 9) = u := by
      simpa [i] using hup
    rw [hRlast, h1]

lemma k9U_deg4 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 9) (hmin : ∀ x, 3 ≤ H.degree x)
    (A : Finset W) (hAne : A.Nonempty) (hA3 : ∀ x, H.degree x = 3 → x ∈ A)
    (hnoend : ∀ Q : PathVec H 8, Q.f 0 ∉ A ∧ Q.f (Fin.last 8) ∉ A)
    (Q : PathVec H 8) (u : Fin 9) (hu : u ∈ k9U H Q) :
    H.degree (Q.f u) = 4 := by
  obtain ⟨P, hP⟩ := k9U_endpoint_of_mem H Q u hu
  rcases hP with h | h
  · rw [← h]
    exact (k9_endpoint_deg4 H hcard hmin A hAne hA3 hnoend P).1
  · rw [← h]
    exact (k9_endpoint_deg4 H hcard hmin A hAne hA3 hnoend P).2

lemma k9U_notMem {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (A : Finset W)
    (hnoend : ∀ Q : PathVec H 8, Q.f 0 ∉ A ∧ Q.f (Fin.last 8) ∉ A)
    (Q : PathVec H 8) (u : Fin 9) (hu : u ∈ k9U H Q) :
    Q.f u ∉ A := by
  obtain ⟨P, hP⟩ := k9U_endpoint_of_mem H Q u hu
  rcases hP with h | h
  · rw [← h]
    exact (hnoend P).1
  · rw [← h]
    exact (hnoend P).2

/-! ### Local structure-to-kernel helpers -/

/-- **Local structure form**: a `4`-set `C0 ⊇ A` complete to its complement yields the
kernel conclusion. -/
lemma K9Kernel_of_four_set {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 9)
    (A C0 : Finset W) (hAne : A.Nonempty) (hC0card : C0.card = 4) (hAC0 : A ⊆ C0)
    (hcross : ∀ c ∈ C0, ∀ x : W, x ∉ C0 → H.Adj c x) :
    ∃ S : Finset W, S.card ≤ 4 ∧
      (∀ x ∈ S, ∃ a ∈ S ∩ A, ReachIn H S x a) ∧
      (∀ x : W, x ∈ A ∪ S ∨ ∃ d ∈ S, H.Adj x d) := by
  classical
  obtain ⟨a, haA⟩ := hAne
  have haC0 : a ∈ C0 := hAC0 haA
  by_cases hA4 : A.card = 4
  · have hACeq : A = C0 := Finset.eq_of_subset_of_card_le hAC0 (by omega)
    refine ⟨A, by omega, ?_, ?_⟩
    · intro x hx
      exact ⟨x, Finset.mem_inter.mpr ⟨hx, hx⟩, rIn_refl H A hx⟩
    · intro x
      by_cases hx : x ∈ C0
      · exact Or.inl (Finset.mem_union.mpr (Or.inl (hACeq ▸ hx)))
      · exact Or.inr ⟨a, haA, (hcross a haC0 x hx).symm⟩
  · have hx0 : ∃ x0 : W, x0 ∉ C0 := by
      by_contra hall
      push Not at hall
      have hC0univ : C0 = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
      rw [hC0univ, Finset.card_univ, hcard] at hC0card
      omega
    obtain ⟨x0, hx0⟩ := hx0
    have hA3le : A.card ≤ 3 := by
      have h := Finset.card_le_card hAC0
      omega
    refine ⟨insert x0 A, ?_, ?_, ?_⟩
    · have h := Finset.card_insert_le x0 A
      omega
    · intro x hx
      rcases Finset.mem_insert.mp hx with hxx | hxA
      · rw [hxx]
        exact ⟨a, Finset.mem_inter.mpr
            ⟨Finset.mem_insert_of_mem haA, haA⟩,
          rIn_step H _ (Finset.mem_insert_self x0 A) (Finset.mem_insert_of_mem haA)
            (hcross a haC0 x0 hx0).symm⟩
      · exact ⟨x, Finset.mem_inter.mpr ⟨hx, hxA⟩, rIn_refl H _ hx⟩
    · intro x
      by_cases hx : x ∈ C0
      · by_cases hxA : x ∈ A
        · exact Or.inl (Finset.mem_union.mpr (Or.inl hxA))
        · exact Or.inr ⟨x0, Finset.mem_insert_self x0 A, hcross x hx x0 hx0⟩
      · exact Or.inr ⟨a, Finset.mem_insert_of_mem haA, (hcross a haC0 x hx).symm⟩

/-- **Universal-vertex helper**: if some `a ∈ A` is adjacent to every other vertex,
then `S = {a}` satisfies the kernel conclusion. -/
lemma K9Kernel_of_universal {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (A : Finset W) (a : W) (haA : a ∈ A)
    (hdom : ∀ x : W, x = a ∨ H.Adj a x) :
    ∃ S : Finset W, S.card ≤ 4 ∧
      (∀ x ∈ S, ∃ a' ∈ S ∩ A, ReachIn H S x a') ∧
      (∀ x : W, x ∈ A ∪ S ∨ ∃ d ∈ S, H.Adj x d) := by
  classical
  refine ⟨({a} : Finset W), by simp, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_singleton.mp hx]
    exact ⟨a, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self a, haA⟩,
      rIn_refl H _ (Finset.mem_singleton_self a)⟩
  · intro x
    rcases hdom x with rfl | h
    · exact Or.inl (Finset.mem_union.mpr (Or.inl haA))
    · exact Or.inr ⟨a, Finset.mem_singleton_self a, h.symm⟩

#print axioms WOWII190.k9_ends_not_adj
#print axioms WOWII190.k9A1_card
#print axioms WOWII190.k9A2_card
#print axioms WOWII190.k9A_disjoint
#print axioms WOWII190.k9A_union
#print axioms WOWII190.k9U_deg4
#print axioms WOWII190.k9U_notMem
#print axioms WOWII190.K9Kernel_of_four_set
#print axioms WOWII190.K9Kernel_of_universal

end WOWII190
