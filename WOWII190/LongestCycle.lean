import WOWII190.Absorption

namespace WOWII190

open SimpleGraph Finset Classical

variable {W : Type*} [Fintype W] [DecidableEq W]

/-! ## Longest Cycle Surgery Infrastructure (for Jung 1978 & Hoa 1995, 0 sorry) -/

/-- Next index modulo `ℓ`. -/
def nextIdx {ℓ : ℕ} (i : Fin ℓ) : Fin ℓ :=
  ⟨(i.1 + 1) % ℓ, Nat.mod_lt _ (Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 i))⟩

/-- Previous index modulo `ℓ`. -/
def prevIdx {ℓ : ℕ} (i : Fin ℓ) : Fin ℓ :=
  ⟨(i.1 + (ℓ - 1)) % ℓ, Nat.mod_lt _ (Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 i))⟩

/-- Rotate a cycle `C : CycleVec H ℓ` so that vertex `r` becomes index `0`. -/
def CycleVec.rotate {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ) (r : Fin ℓ) : CycleVec H ℓ where
  hm := C.hm
  f i := C.f ⟨(r.1 + i.1) % ℓ, Nat.mod_lt _ (by have := C.hm; omega)⟩
  inj a b hab := by
    have h1 := congrArg Fin.val (C.inj hab)
    dsimp at h1
    have hℓ := C.hm
    by_cases ha : r.1 + a.1 < ℓ
    · by_cases hb : r.1 + b.1 < ℓ
      · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1; exact Fin.ext (by omega)
      · have hmb : (r.1 + b.1) % ℓ = r.1 + b.1 - ℓ := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [Nat.mod_eq_of_lt ha, hmb] at h1; exact Fin.ext (by omega)
    · by_cases hb : r.1 + b.1 < ℓ
      · have hma : (r.1 + a.1) % ℓ = r.1 + a.1 - ℓ := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hma, Nat.mod_eq_of_lt hb] at h1; exact Fin.ext (by omega)
      · have hma : (r.1 + a.1) % ℓ = r.1 + a.1 - ℓ := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have hmb : (r.1 + b.1) % ℓ = r.1 + b.1 - ℓ := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hma, hmb] at h1; exact Fin.ext (by omega)
  adj i := by
    have hℓ := C.hm
    have hadj := C.adj ⟨(r.1 + i.1) % ℓ, Nat.mod_lt _ (by omega)⟩
    have hnext : (⟨((r.1 + i.1) % ℓ + 1) % ℓ, Nat.mod_lt _ (by omega)⟩ : Fin ℓ) =
        ⟨(r.1 + (i.1 + 1) % ℓ) % ℓ, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext; dsimp
      rw [Nat.mod_add_mod, Nat.add_mod r.1 ((i.1 + 1) % ℓ) ℓ, Nat.mod_mod, ← Nat.add_mod]
      have : r.1 + i.1 + 1 = r.1 + (i.1 + 1) := by omega
      rw [this]
    rwa [hnext] at hadj

omit [Fintype W] [DecidableEq W] in
lemma CycleVec.rotate_range {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ) (r : Fin ℓ) :
    Set.range (C.rotate r).f = Set.range C.f := by
  have hℓ := C.hm
  ext v; constructor
  · rintro ⟨i, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨j, rfl⟩
    refine ⟨⟨(j.1 + ℓ - r.1) % ℓ, Nat.mod_lt _ (by omega)⟩, ?_⟩
    dsimp [CycleVec.rotate]; congr 1; apply Fin.ext; dsimp
    rw [Nat.add_mod r.1 ((j.1 + ℓ - r.1) % ℓ) ℓ, Nat.mod_mod, ← Nat.add_mod]
    have : r.1 + (j.1 + ℓ - r.1) = j.1 + ℓ := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]

/-- Vertex finset of a `CycleVec`. -/
def CycleVec.verts {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ) : Finset W :=
  Finset.univ.image C.f

omit [Fintype W] in
lemma CycleVec.card_verts {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ) :
    C.verts.card = ℓ := by
  dsimp [CycleVec.verts]
  rw [Finset.card_image_of_injective _ C.inj, Finset.card_univ, Fintype.card_fin]

omit [Fintype W] in
lemma CycleVec.mem_verts {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ) {v : W} :
    v ∈ C.verts ↔ ∃ i : Fin ℓ, C.f i = v := by
  simp [CycleVec.verts]

/-- Every graph with `δ(H) ≥ 2` and `|W| ≥ 3` contains a cycle of length `≥ 3`. -/
theorem exists_cycle_of_minDeg_ge_two (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard3 : 3 ≤ Fintype.card W) (hmin : ∀ v : W, 2 ≤ H.degree v) :
    ∃ ℓ : ℕ, 3 ≤ ℓ ∧ Nonempty (CycleVec H ℓ) := by
  haveI : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨k, P, hPmax⟩ := exists_max_pathVec H
  have hsub : H.neighborFinset (P.f 0) ⊆ Finset.univ.image P.f := by
    intro w hw
    have hadj : H.Adj (P.f 0) w := (H.mem_neighborFinset (P.f 0) w).mp hw
    by_contra hnot
    have hnot' : w ∉ Set.range P.f := fun ⟨i, hi⟩ =>
      hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
    exact max_path_not_adj_outside_start P hPmax hnot' hadj
  have hdeg2 : 2 ≤ (H.neighborFinset (P.f 0)).card := by
    rw [H.card_neighborFinset_eq_degree]; exact hmin (P.f 0)
  have hex_j : ∃ j : Fin (k + 1), 2 ≤ j.1 ∧ H.Adj (P.f 0) (P.f j) := by
    by_contra hno; push Not at hno
    have hsub1 : H.neighborFinset (P.f 0) ⊆ {P.f ⟨min 1 k, by omega⟩} := by
      intro w hw
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hsub hw)
      have hadj : H.Adj (P.f 0) (P.f j) := (H.mem_neighborFinset _ _).mp hw
      have hjne0 : j.1 ≠ 0 := fun h0 => H.loopless.irrefl (P.f 0) (by
        have hj0 : j = 0 := Fin.ext h0; rwa [hj0] at hadj)
      have hjlt2 : j.1 < 2 := by
        by_contra hge; exact hno j (by omega) hadj
      have hj1 : j.1 = 1 := by omega
      have hk1 : 1 ≤ k := by have := j.2; omega
      have hmin1 : min 1 k = 1 := Nat.min_eq_left hk1
      rw [Finset.mem_singleton]; congr 1; exact Fin.ext (by dsimp; rw [hmin1]; exact hj1)
    have hle := Finset.card_le_card hsub1
    rw [Finset.card_singleton] at hle; omega
  obtain ⟨j, hj2, hadj0j⟩ := hex_j
  have hj_lt : j.1 < k + 1 := j.2
  refine ⟨j.1 + 1, by omega, ⟨{
    hm := by omega
    f := fun i => P.f ⟨i.1, by omega⟩
    inj := fun a b hab => Fin.ext (by have := congrArg Fin.val (P.inj hab); dsimp at this; exact this)
    adj := fun i => by
      by_cases hlast : i.1 = j.1
      · have hmod : (i.1 + 1) % (j.1 + 1) = 0 := by rw [hlast, Nat.mod_self]
        have hi : (⟨i.1, by omega⟩ : Fin (k + 1)) = j := Fin.ext hlast
        have h0 : (⟨(i.1 + 1) % (j.1 + 1), by omega⟩ : Fin (k + 1)) = 0 := Fin.ext hmod
        rw [hi, h0]; exact hadj0j.symm
      · have hlt : i.1 + 1 < j.1 + 1 := by omega
        have hmod : (i.1 + 1) % (j.1 + 1) = i.1 + 1 := Nat.mod_eq_of_lt hlt
        have hadjP := P.adj ⟨i.1, by omega⟩
        have h1 : (⟨(i.1 + 1) % (j.1 + 1), by omega⟩ : Fin (k + 1)) = (⟨i.1, by omega⟩ : Fin k).succ :=
          Fin.ext (by dsimp [Fin.succ]; omega)
        have h2 : (⟨i.1, by omega⟩ : Fin (k + 1)) = (⟨i.1, by omega⟩ : Fin k).castSucc :=
          Fin.ext rfl
        rw [h1, h2]; exact hadjP
  }⟩⟩

omit [DecidableEq W] in
/-- Existence of a maximum-length cycle in any graph having at least one cycle. -/
theorem exists_max_cycleVec (H : SimpleGraph W)
    (hex : ∃ ℓ : ℕ, 3 ≤ ℓ ∧ Nonempty (CycleVec H ℓ)) :
    ∃ (ℓ : ℕ) (_C : CycleVec H ℓ), ∀ ℓ' : ℕ, ℓ < ℓ' → IsEmpty (CycleVec H ℓ') := by
  let S : Finset ℕ := (Finset.range (Fintype.card W + 1)).filter (fun ℓ => Nonempty (CycleVec H ℓ))
  have hSne : S.Nonempty := by
    obtain ⟨ℓ, _, ⟨C⟩⟩ := hex
    have hle : ℓ ≤ Fintype.card W := by
      have := Fintype.card_le_of_injective C.f C.inj; simpa using this
    exact ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨C⟩⟩⟩
  let ℓmax := S.max' hSne
  have hmem : ℓmax ∈ S := Finset.max'_mem S hSne
  obtain ⟨C⟩ := (Finset.mem_filter.mp hmem).2
  refine ⟨ℓmax, C, fun ℓ' hlt => ⟨fun C' => ?_⟩⟩
  have hle' : ℓ' ≤ Fintype.card W := by
    have := Fintype.card_le_of_injective C'.f C'.inj; simpa using this
  have hmem' : ℓ' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨C'⟩⟩
  have := Finset.le_max' S ℓ' hmem'
  omega

omit [Fintype W] in
/-- **Lemma 1 (No consecutive neighbors on a longest cycle)**. -/
theorem max_cycle_no_consec_nbr {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ)
    (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    {x : W} (hx : x ∉ C.verts) (i : Fin ℓ)
    (h1 : H.Adj x (C.f i)) (h2 : H.Adj x (C.f (nextIdx i))) : False := by
  have hℓ := C.hm
  let C' := C.rotate i
  have hx' : x ∉ C'.verts := by
    intro h; rw [CycleVec.mem_verts] at h
    have : x ∈ Set.range C'.f := h
    rw [C.rotate_range i] at this
    exact hx ((CycleVec.mem_verts C).mpr this)
  have h0' : H.Adj x (C'.f ⟨0, by omega⟩) := by
    dsimp [C', CycleVec.rotate]
    have : (⟨i.1 % ℓ, Nat.mod_lt _ (by omega)⟩ : Fin ℓ) = i :=
      Fin.ext (Nat.mod_eq_of_lt i.2)
    rwa [this]
  have h1' : H.Adj x (C'.f ⟨1, by omega⟩) := by
    dsimp [C', CycleVec.rotate]; exact h2
  let g : Fin (ℓ + 1) → W := fun t =>
    if h0 : t.1 = 0 then C'.f ⟨0, by omega⟩
    else if h1 : t.1 = 1 then x
    else C'.f ⟨t.1 - 1, by omega⟩
  have hg0 : ∀ (t : Fin (ℓ + 1)), t.1 = 0 → g t = C'.f ⟨0, by omega⟩ := fun t ht => by
    dsimp only [g]; rw [dif_pos ht]
  have hg1 : ∀ (t : Fin (ℓ + 1)), t.1 = 1 → g t = x := fun t ht => by
    dsimp only [g]; rw [dif_neg (by omega), dif_pos ht]
  have hg2 : ∀ (t : Fin (ℓ + 1)) (ht : 2 ≤ t.1), g t = C'.f ⟨t.1 - 1, by omega⟩ := fun t ht => by
    dsimp only [g]; rw [dif_neg (by omega), dif_neg (by omega)]
  have hginj : Function.Injective g := by
    intro a b hab
    dsimp only [g] at hab
    split_ifs at hab with ha0 ha1 hb0 hb1 hb0' hb1' hb0'' hb1''
    · exact Fin.ext (by omega)
    · exact absurd ((CycleVec.mem_verts C').mpr ⟨_, hab⟩) hx'
    · have := congrArg Fin.val (C'.inj hab); dsimp at this; omega
    · exact absurd ((CycleVec.mem_verts C').mpr ⟨_, hab.symm⟩) hx'
    · exact Fin.ext (by omega)
    · exact absurd ((CycleVec.mem_verts C').mpr ⟨_, hab.symm⟩) hx'
    · have := congrArg Fin.val (C'.inj hab); dsimp at this; omega
    · exact absurd ((CycleVec.mem_verts C').mpr ⟨_, hab⟩) hx'
    · have := congrArg Fin.val (C'.inj hab); dsimp at this; omega
  have hgadj : ∀ t : Fin (ℓ + 1), H.Adj (g t) (g ⟨(t.1 + 1) % (ℓ + 1), Nat.mod_lt _ (by omega)⟩) := by
    intro t
    by_cases ht0 : t.1 = 0
    · rw [hg0 t ht0, hg1 _ (by dsimp; rw [ht0]; exact Nat.mod_eq_of_lt (by omega))]; exact h0'.symm
    · by_cases ht1 : t.1 = 1
      · have hmod : (t.1 + 1) % (ℓ + 1) = 2 := by rw [ht1]; exact Nat.mod_eq_of_lt (by omega)
        rw [hg1 t ht1, hg2 _ (by dsimp; rw [hmod])]
        have hidx : (⟨(t.1 + 1) % (ℓ + 1) - 1, by omega⟩ : Fin ℓ) = ⟨1, by omega⟩ :=
          Fin.ext (by dsimp; rw [hmod])
        rw [hidx]; exact h1'
      · by_cases htlast : t.1 = ℓ
        · rw [hg2 t (by omega), hg0 _ (by dsimp; rw [htlast, Nat.mod_self])]
          have hadj := C'.adj ⟨ℓ - 1, by omega⟩
          have hwrap : (⟨(ℓ - 1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩ : Fin ℓ) = ⟨0, by omega⟩ :=
            Fin.ext (by simp [show ℓ - 1 + 1 = ℓ by omega])
          have hprev : (⟨t.1 - 1, by omega⟩ : Fin ℓ) = ⟨ℓ - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hwrap] at hadj; rw [hprev]; exact hadj
        · have hmod : (t.1 + 1) % (ℓ + 1) = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hg2 t (by omega), hg2 _ (by dsimp; rw [hmod]; omega)]
          have hadj := C'.adj ⟨t.1 - 1, by omega⟩
          have hstep : (⟨(t.1 - 1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩ : Fin ℓ) =
              ⟨(t.1 + 1) % (ℓ + 1) - 1, by omega⟩ :=
            Fin.ext (by dsimp; rw [hmod, show t.1 - 1 + 1 = t.1 by omega, Nat.mod_eq_of_lt (by omega)]; omega)
          rwa [hstep] at hadj
  exact (hmax (ℓ + 1) (by omega)).false ⟨by omega, g, hginj, hgadj⟩

omit [Fintype W] in
/-- **Lemma 2 (Successors of `N_H(x) ∩ V(C)` form an independent set)**. -/
theorem max_cycle_succ_not_adj {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ)
    (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    {x : W} (hx : x ∉ C.verts) {i j : Fin ℓ} (hij : i ≠ j)
    (hi : H.Adj x (C.f i)) (hj : H.Adj x (C.f j)) :
    ¬ H.Adj (C.f (nextIdx i)) (C.f (nextIdx j)) := by
  intro hsucc
  have hℓ := C.hm
  let C' := C.rotate i
  let j0 : Fin ℓ := ⟨(j.1 + ℓ - i.1) % ℓ, Nat.mod_lt _ (by omega)⟩
  have hCi0 : C'.f ⟨0, by omega⟩ = C.f i := by
    dsimp [C', CycleVec.rotate]; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt i.2]
  have hCi1 : C'.f ⟨1, by omega⟩ = C.f (nextIdx i) := rfl
  have hCj0 : C'.f j0 = C.f j := by
    dsimp [C', CycleVec.rotate, j0]; congr 1; apply Fin.ext; dsimp
    rw [Nat.add_mod i.1 ((j.1 + ℓ - i.1) % ℓ) ℓ, Nat.mod_mod, ← Nat.add_mod]
    have : i.1 + (j.1 + ℓ - i.1) = j.1 + ℓ := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
  have hCj1 : C'.f (nextIdx j0) = C.f (nextIdx j) := by
    dsimp [C', CycleVec.rotate, nextIdx, j0]; congr 1; apply Fin.ext; dsimp
    rw [Nat.add_mod_mod,
        show i.1 + ((j.1 + ℓ - i.1) % ℓ + 1) = (i.1 + 1) + (j.1 + ℓ - i.1) % ℓ by omega,
        Nat.add_mod_mod,
        show i.1 + 1 + (j.1 + ℓ - i.1) = (j.1 + 1) + ℓ by omega,
        Nat.add_mod_right]
  have hx' : x ∉ C'.verts := by
    intro h; rw [CycleVec.mem_verts] at h
    have : x ∈ Set.range C'.f := h
    rw [C.rotate_range i] at this
    exact hx ((CycleVec.mem_verts C).mpr this)
  have hj0_ne0 : j0.1 ≠ 0 := by
    intro h0
    have heq : C'.f j0 = C'.f ⟨0, by omega⟩ := by congr 1; exact Fin.ext h0
    rw [hCj0, hCi0] at heq; exact hij (C.inj heq).symm
  have hj0_ge2 : 2 ≤ j0.1 := by
    by_contra hlt
    have hj1 : j0 = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [← hCi0] at hi; rw [← hCj0, hj1] at hj
    have hn0 : nextIdx (⟨0, by omega⟩ : Fin ℓ) = ⟨1, by omega⟩ :=
      Fin.ext (by dsimp [nextIdx]; exact Nat.mod_eq_of_lt (by omega))
    exact max_cycle_no_consec_nbr C' hmax hx' ⟨0, by omega⟩ hi (by rw [hn0]; exact hj)
  have hj0_lt : j0.1 + 1 < ℓ := by
    by_contra hge
    have hj0_ub : j0.1 < ℓ := j0.2
    have hjlast : j0 = ⟨ℓ - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    have hnext_last : nextIdx j0 = ⟨0, by omega⟩ := by
      apply Fin.ext; dsimp [nextIdx]; rw [hjlast]; simp [show ℓ - 1 + 1 = ℓ by omega]
    rw [← hCj0] at hj; rw [← hCi0, ← hnext_last] at hi
    exact max_cycle_no_consec_nbr C' hmax hx' j0 hj hi
  rw [← hCi0] at hi; rw [← hCj0] at hj; rw [← hCi1, ← hCj1] at hsucc
  let idx (t : Fin (ℓ + 1)) : Fin ℓ :=
    if ht : 1 ≤ t.1 ∧ t.1 ≤ j0.1 then ⟨j0.1 + 1 - t.1, by omega⟩
    else if ht2 : t.1 < ℓ then ⟨t.1, by omega⟩
    else ⟨0, by omega⟩
  let g : Fin (ℓ + 1) → W := fun t => if t.1 = 0 then x else C'.f (idx t)
  have hg0 : ∀ (t : Fin (ℓ + 1)), t.1 = 0 → g t = x := fun t ht => by dsimp only [g]; rw [if_pos ht]
  have hg_rev : ∀ (t : Fin (ℓ + 1)) (h1 : 1 ≤ t.1) (h2 : t.1 ≤ j0.1), g t = C'.f ⟨j0.1 + 1 - t.1, by omega⟩ :=
    fun t h1 h2 => by dsimp only [g, idx]; rw [if_neg (by omega), dif_pos ⟨h1, h2⟩]
  have hg_fwd : ∀ (t : Fin (ℓ + 1)) (h1 : j0.1 < t.1) (h2 : t.1 < ℓ), g t = C'.f ⟨t.1, h2⟩ :=
    fun t h1 h2 => by dsimp only [g, idx]; rw [if_neg (by omega), dif_neg (by omega), dif_pos h2]
  have hg_last : ∀ (t : Fin (ℓ + 1)), t.1 = ℓ → g t = C'.f ⟨0, by omega⟩ :=
    fun t h1 => by dsimp only [g, idx]; rw [if_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
  have hginj : Function.Injective g := by
    intro a b hab
    dsimp only [g] at hab
    split_ifs at hab with ha0 hb0 hb0'
    · exact Fin.ext (by omega)
    · exact absurd ((CycleVec.mem_verts C').mpr ⟨_, hab.symm⟩) hx'
    · exact absurd ((CycleVec.mem_verts C').mpr ⟨_, hab⟩) hx'
    · have h1 := congrArg Fin.val (C'.inj hab)
      dsimp only [idx] at h1
      split_ifs at h1 <;> exact Fin.ext (by dsimp at h1; omega)
  have hC_step : ∀ (m : ℕ) (hm : m + 1 < ℓ), H.Adj (C'.f ⟨m, by omega⟩) (C'.f ⟨m + 1, hm⟩) := by
    intro m hm
    have h := C'.adj ⟨m, by omega⟩
    have hmod : (⟨(m + 1) % ℓ, Nat.mod_lt _ (by omega)⟩ : Fin ℓ) = ⟨m + 1, hm⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hm)
    rwa [hmod] at h
  have hgadj : ∀ t : Fin (ℓ + 1), H.Adj (g t) (g ⟨(t.1 + 1) % (ℓ + 1), Nat.mod_lt _ (by omega)⟩) := by
    intro t
    by_cases ht0 : t.1 = 0
    · have hmod : (t.1 + 1) % (ℓ + 1) = 1 := by rw [ht0]; exact Nat.mod_eq_of_lt (by omega)
      rw [hg0 t ht0, hg_rev _ (by dsimp; omega) (by dsimp; omega)]
      have hidx : (⟨j0.1 + 1 - (t.1 + 1) % (ℓ + 1), by omega⟩ : Fin ℓ) = j0 := Fin.ext (by dsimp; omega)
      rw [hidx]; exact hj
    · by_cases ht_rev : t.1 < j0.1
      · have hmod : (t.1 + 1) % (ℓ + 1) = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hg_rev t (by omega) (by omega), hg_rev _ (by dsimp; omega) (by dsimp; omega)]
        have h := (hC_step (j0.1 - t.1) (by omega)).symm
        have h1 : (⟨j0.1 - t.1 + 1, by omega⟩ : Fin ℓ) = ⟨j0.1 + 1 - t.1, by omega⟩ := Fin.ext (by dsimp; omega)
        have h2 : (⟨j0.1 - t.1, by omega⟩ : Fin ℓ) = ⟨j0.1 + 1 - (t.1 + 1) % (ℓ + 1), by omega⟩ := Fin.ext (by dsimp; omega)
        rwa [h1, h2] at h
      · by_cases ht_j : t.1 = j0.1
        · have hmod : (t.1 + 1) % (ℓ + 1) = j0.1 + 1 := by rw [ht_j]; exact Nat.mod_eq_of_lt (by omega)
          rw [hg_rev t (by omega) (by omega), hg_fwd _ (by dsimp; omega) (by dsimp; omega)]
          have h1 : (⟨j0.1 + 1 - t.1, by omega⟩ : Fin ℓ) = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
          have h2 : (⟨(t.1 + 1) % (ℓ + 1), by omega⟩ : Fin ℓ) = nextIdx j0 :=
            Fin.ext (by dsimp [nextIdx]; rw [hmod, Nat.mod_eq_of_lt hj0_lt])
          rw [h1, h2]; exact hsucc
        · by_cases ht_fwd : t.1 + 1 < ℓ
          · have hmod : (t.1 + 1) % (ℓ + 1) = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
            rw [hg_fwd t (by omega) (by omega), hg_fwd _ (by dsimp; omega) (by dsimp; omega)]
            have h := hC_step t.1 ht_fwd
            have h2 : (⟨t.1 + 1, by omega⟩ : Fin ℓ) = ⟨(t.1 + 1) % (ℓ + 1), by omega⟩ := Fin.ext (by dsimp; omega)
            rwa [h2] at h
          · by_cases ht_pen : t.1 + 1 = ℓ
            · have hmod : (t.1 + 1) % (ℓ + 1) = ℓ := by rw [ht_pen]; exact Nat.mod_eq_of_lt (by omega)
              rw [hg_fwd t (by omega) (by omega), hg_last _ (by dsimp; exact hmod)]
              have h := C'.adj ⟨t.1, by omega⟩
              have hw : (⟨(t.1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩ : Fin ℓ) = ⟨0, by omega⟩ :=
                Fin.ext (by simp [ht_pen])
              rwa [hw] at h
            · have htℓ : t.1 = ℓ := by omega
              rw [hg_last t htℓ, hg0 _ (by dsimp; rw [htℓ, Nat.mod_self])]
              exact hi.symm
  exact (hmax (ℓ + 1) (by omega)).false ⟨by omega, g, hginj, hgadj⟩

omit [Fintype W] in
/-- **Lemma 3 (Woodall/Dirac Crossing Exclusion)**. -/
theorem max_cycle_crossing {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ)
    (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    {x : W} (hx : x ∉ C.verts)
    {j : Fin ℓ} (hj2 : 2 ≤ j.1) (hjlt : j.1 + 1 < ℓ)
    (h0 : H.Adj x (C.f ⟨0, by have := C.hm; omega⟩)) (hj : H.Adj x (C.f j))
    {t : ℕ} (ht1 : 1 ≤ t) (htj : t < j.1)
    (ha : H.Adj (C.f ⟨1, by have := C.hm; omega⟩) (C.f ⟨t + 1, by omega⟩))
    (hb : H.Adj (C.f ⟨j.1 + 1, hjlt⟩) (C.f ⟨t, by omega⟩)) : False := by
  have hℓ := C.hm
  let idx (k : Fin (ℓ + 1)) : Fin ℓ :=
    if h1 : k.1 = 1 then ⟨0, by omega⟩
    else if h2 : 2 ≤ k.1 ∧ k.1 ≤ ℓ - j.1 then ⟨ℓ + 1 - k.1, by omega⟩
    else if h3 : ℓ - j.1 + 1 ≤ k.1 ∧ k.1 ≤ ℓ - j.1 + t then ⟨t + (ℓ - j.1 + 1) - k.1, by omega⟩
    else ⟨k.1 - (ℓ - j.1), by omega⟩
  let g : Fin (ℓ + 1) → W := fun k => if k.1 = 0 then x else C.f (idx k)
  have hg0 : ∀ (k : Fin (ℓ + 1)), k.1 = 0 → g k = x := fun k hk => by dsimp only [g]; rw [if_pos hk]
  have hg1 : ∀ (k : Fin (ℓ + 1)), k.1 = 1 → g k = C.f ⟨0, by omega⟩ := fun k hk => by
    dsimp only [g, idx]; rw [if_neg (by omega), dif_pos hk]
  have hgs1 : ∀ (k : Fin (ℓ + 1)) (h1 : 2 ≤ k.1) (h2 : k.1 ≤ ℓ - j.1), g k = C.f ⟨ℓ + 1 - k.1, by omega⟩ :=
    fun k h1 h2 => by dsimp only [g, idx]; rw [if_neg (by omega), dif_neg (by omega), dif_pos ⟨h1, h2⟩]
  have hgs2 : ∀ (k : Fin (ℓ + 1)) (h1 : ℓ - j.1 + 1 ≤ k.1) (h2 : k.1 ≤ ℓ - j.1 + t),
      g k = C.f ⟨t + (ℓ - j.1 + 1) - k.1, by omega⟩ :=
    fun k h1 h2 => by
      dsimp only [g, idx]
      rw [if_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos ⟨h1, h2⟩]
  have hgs3 : ∀ (k : Fin (ℓ + 1)) (h1 : ℓ - j.1 + t + 1 ≤ k.1), g k = C.f ⟨k.1 - (ℓ - j.1), by omega⟩ :=
    fun k h1 => by
      dsimp only [g, idx]
      rw [if_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
  have hginj : Function.Injective g := by
    intro a b hab
    dsimp only [g] at hab
    split_ifs at hab with ha0 hb0 hb0'
    · exact Fin.ext (by omega)
    · exact absurd ((CycleVec.mem_verts C).mpr ⟨_, hab.symm⟩) hx
    · exact absurd ((CycleVec.mem_verts C).mpr ⟨_, hab⟩) hx
    · have h1 := congrArg Fin.val (C.inj hab)
      dsimp only [idx] at h1
      split_ifs at h1 <;> exact Fin.ext (by dsimp at h1; omega)
  have hC_step : ∀ (m : ℕ) (hm : m + 1 < ℓ), H.Adj (C.f ⟨m, by omega⟩) (C.f ⟨m + 1, hm⟩) := by
    intro m hm
    have h := C.adj ⟨m, by omega⟩
    have hmod : (⟨(m + 1) % ℓ, Nat.mod_lt _ (by omega)⟩ : Fin ℓ) = ⟨m + 1, hm⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hm)
    rwa [hmod] at h
  have hC_wrap : H.Adj (C.f ⟨ℓ - 1, by omega⟩) (C.f ⟨0, by omega⟩) := by
    have h := C.adj ⟨ℓ - 1, by omega⟩
    have hmod : (⟨(ℓ - 1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩ : Fin ℓ) = ⟨0, by omega⟩ :=
      Fin.ext (by simp [show ℓ - 1 + 1 = ℓ by omega])
    rwa [hmod] at h
  have hgadj : ∀ k : Fin (ℓ + 1), H.Adj (g k) (g ⟨(k.1 + 1) % (ℓ + 1), Nat.mod_lt _ (by omega)⟩) := by
    intro k
    by_cases hk0 : k.1 = 0
    · rw [hg0 k hk0, hg1 _ (by dsimp; rw [hk0]; exact Nat.mod_eq_of_lt (by omega))]; exact h0
    · by_cases hk1 : k.1 = 1
      · have hmod : (k.1 + 1) % (ℓ + 1) = 2 := by rw [hk1]; exact Nat.mod_eq_of_lt (by omega)
        rw [hg1 k hk1, hgs1 _ (by dsimp; omega) (by dsimp; omega)]
        have hidx : (⟨ℓ + 1 - (k.1 + 1) % (ℓ + 1), by omega⟩ : Fin ℓ) = ⟨ℓ - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx]; exact hC_wrap.symm
      · by_cases hk_seg1 : k.1 < ℓ - j.1
        · have hmod : (k.1 + 1) % (ℓ + 1) = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hgs1 k (by omega) (by omega), hgs1 _ (by dsimp; omega) (by dsimp; omega)]
          have h := (hC_step (ℓ - k.1) (by omega)).symm
          have h1 : (⟨ℓ - k.1 + 1, by omega⟩ : Fin ℓ) = ⟨ℓ + 1 - k.1, by omega⟩ := Fin.ext (by dsimp; omega)
          have h2 : (⟨ℓ - k.1, by omega⟩ : Fin ℓ) = ⟨ℓ + 1 - (k.1 + 1) % (ℓ + 1), by omega⟩ := Fin.ext (by dsimp; omega)
          rwa [h1, h2] at h
        · by_cases hk_j1 : k.1 = ℓ - j.1
          · have hmod : (k.1 + 1) % (ℓ + 1) = ℓ - j.1 + 1 := by rw [hk_j1]; exact Nat.mod_eq_of_lt (by omega)
            rw [hgs1 k (by omega) (by omega), hgs2 _ (by dsimp; omega) (by dsimp; omega)]
            have h1 : (⟨ℓ + 1 - k.1, by omega⟩ : Fin ℓ) = ⟨j.1 + 1, hjlt⟩ := Fin.ext (by dsimp; omega)
            have h2 : (⟨t + (ℓ - j.1 + 1) - (k.1 + 1) % (ℓ + 1), by omega⟩ : Fin ℓ) = ⟨t, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [h1, h2]; exact hb
          · by_cases hk_seg2 : k.1 < ℓ - j.1 + t
            · have hmod : (k.1 + 1) % (ℓ + 1) = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
              rw [hgs2 k (by omega) (by omega), hgs2 _ (by dsimp; omega) (by dsimp; omega)]
              have h := (hC_step (t + (ℓ - j.1) - k.1) (by omega)).symm
              have h1 : (⟨t + (ℓ - j.1) - k.1 + 1, by omega⟩ : Fin ℓ) = ⟨t + (ℓ - j.1 + 1) - k.1, by omega⟩ := Fin.ext (by dsimp; omega)
              have h2 : (⟨t + (ℓ - j.1) - k.1, by omega⟩ : Fin ℓ) = ⟨t + (ℓ - j.1 + 1) - (k.1 + 1) % (ℓ + 1), by omega⟩ := Fin.ext (by dsimp; omega)
              rwa [h1, h2] at h
            · by_cases hk_mid : k.1 = ℓ - j.1 + t
              · have hmod : (k.1 + 1) % (ℓ + 1) = ℓ - j.1 + t + 1 := by rw [hk_mid]; exact Nat.mod_eq_of_lt (by omega)
                rw [hgs2 k (by omega) (by omega), hgs3 _ (by dsimp; omega)]
                have h1 : (⟨t + (ℓ - j.1 + 1) - k.1, by omega⟩ : Fin ℓ) = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
                have h2 : (⟨(k.1 + 1) % (ℓ + 1) - (ℓ - j.1), by omega⟩ : Fin ℓ) = ⟨t + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [h1, h2]; exact ha
              · by_cases hk_seg3 : k.1 < ℓ
                · have hmod : (k.1 + 1) % (ℓ + 1) = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
                  rw [hgs3 k (by omega), hgs3 _ (by dsimp; omega)]
                  have h := hC_step (k.1 - (ℓ - j.1)) (by omega)
                  have h2 : (⟨k.1 - (ℓ - j.1) + 1, by omega⟩ : Fin ℓ) = ⟨(k.1 + 1) % (ℓ + 1) - (ℓ - j.1), by omega⟩ := Fin.ext (by dsimp; omega)
                  rwa [h2] at h
                · have hkℓ : k.1 = ℓ := by omega
                  rw [hgs3 k (by omega), hg0 _ (by dsimp; rw [hkℓ, Nat.mod_self])]
                  have h1 : (⟨k.1 - (ℓ - j.1), by omega⟩ : Fin ℓ) = j := Fin.ext (by dsimp; omega)
                  rw [h1]; exact hj.symm
  exact (hmax (ℓ + 1) (by omega)).false ⟨by omega, g, hginj, hgadj⟩

omit [Fintype W] in
/-- **Lemma 4 (No common outside neighbor of `C.f 1` and `C.f (j+1)`)**. -/
theorem max_cycle_no_common_out_nbr {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ)
    (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    {x y : W} (hx : x ∉ C.verts) (hy : y ∉ C.verts)
    {j : Fin ℓ} (hj2 : 2 ≤ j.1) (hjlt : j.1 + 1 < ℓ)
    (h0 : H.Adj x (C.f ⟨0, by have := C.hm; omega⟩)) (hj : H.Adj x (C.f j))
    (hya : H.Adj y (C.f ⟨1, by have := C.hm; omega⟩))
    (hyb : H.Adj y (C.f ⟨j.1 + 1, hjlt⟩)) : False := by
  have hℓ := C.hm
  have hxy : x ≠ y := fun h => by
    subst h
    have hn0 : nextIdx (⟨0, by omega⟩ : Fin ℓ) = ⟨1, by omega⟩ :=
      Fin.ext (by dsimp [nextIdx]; exact Nat.mod_eq_of_lt (by omega))
    exact max_cycle_no_consec_nbr C hmax hx ⟨0, by omega⟩ h0 (by rw [hn0]; exact hya)
  let idx (k : Fin (ℓ + 2)) : Fin ℓ :=
    if h1 : k.1 = 1 then ⟨0, by omega⟩
    else if h2 : 2 ≤ k.1 ∧ k.1 ≤ ℓ - j.1 then ⟨ℓ + 1 - k.1, by omega⟩
    else ⟨k.1 - (ℓ - j.1 + 1), by omega⟩
  let g : Fin (ℓ + 2) → W := fun k =>
    if k.1 = 0 then x
    else if k.1 = ℓ - j.1 + 1 then y
    else C.f (idx k)
  have hg0 : ∀ (k : Fin (ℓ + 2)), k.1 = 0 → g k = x := fun k hk => by dsimp only [g]; rw [if_pos hk]
  have hgY : ∀ (k : Fin (ℓ + 2)), k.1 = ℓ - j.1 + 1 → g k = y := fun k hk => by
    dsimp only [g]; rw [if_neg (by omega), if_pos hk]
  have hg1 : ∀ (k : Fin (ℓ + 2)), k.1 = 1 → g k = C.f ⟨0, by omega⟩ := fun k hk => by
    dsimp only [g, idx]; rw [if_neg (by omega), if_neg (by omega), dif_pos hk]
  have hgs1 : ∀ (k : Fin (ℓ + 2)) (h1 : 2 ≤ k.1) (h2 : k.1 ≤ ℓ - j.1), g k = C.f ⟨ℓ + 1 - k.1, by omega⟩ :=
    fun k h1 h2 => by dsimp only [g, idx]; rw [if_neg (by omega), if_neg (by omega), dif_neg (by omega), dif_pos ⟨h1, h2⟩]
  have hgs2 : ∀ (k : Fin (ℓ + 2)) (h1 : ℓ - j.1 + 2 ≤ k.1), g k = C.f ⟨k.1 - (ℓ - j.1 + 1), by omega⟩ :=
    fun k h1 => by dsimp only [g, idx]; rw [if_neg (by omega), if_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
  have hginj : Function.Injective g := by
    intro a b hab
    dsimp only [g] at hab
    split_ifs at hab with ha0 haY hb0 hbY hb0' hbY' hb0'' hbY''
    · exact Fin.ext (by omega)
    · exact absurd hab hxy
    · exact absurd ((CycleVec.mem_verts C).mpr ⟨_, hab.symm⟩) hx
    · exact absurd hab.symm hxy
    · exact Fin.ext (by omega)
    · exact absurd ((CycleVec.mem_verts C).mpr ⟨_, hab.symm⟩) hy
    · exact absurd ((CycleVec.mem_verts C).mpr ⟨_, hab⟩) hx
    · exact absurd ((CycleVec.mem_verts C).mpr ⟨_, hab⟩) hy
    · have h1 := congrArg Fin.val (C.inj hab)
      dsimp only [idx] at h1
      split_ifs at h1 <;> exact Fin.ext (by dsimp at h1; omega)
  have hC_step : ∀ (m : ℕ) (hm : m + 1 < ℓ), H.Adj (C.f ⟨m, by omega⟩) (C.f ⟨m + 1, hm⟩) := by
    intro m hm
    have h := C.adj ⟨m, by omega⟩
    have hmod : (⟨(m + 1) % ℓ, Nat.mod_lt _ (by omega)⟩ : Fin ℓ) = ⟨m + 1, hm⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hm)
    rwa [hmod] at h
  have hC_wrap : H.Adj (C.f ⟨ℓ - 1, by omega⟩) (C.f ⟨0, by omega⟩) := by
    have h := C.adj ⟨ℓ - 1, by omega⟩
    have hmod : (⟨(ℓ - 1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩ : Fin ℓ) = ⟨0, by omega⟩ :=
      Fin.ext (by simp [show ℓ - 1 + 1 = ℓ by omega])
    rwa [hmod] at h
  have hgadj : ∀ k : Fin (ℓ + 2), H.Adj (g k) (g ⟨(k.1 + 1) % (ℓ + 2), Nat.mod_lt _ (by omega)⟩) := by
    intro k
    by_cases hk0 : k.1 = 0
    · rw [hg0 k hk0, hg1 _ (by dsimp; rw [hk0]; exact Nat.mod_eq_of_lt (by omega))]; exact h0
    · by_cases hk1 : k.1 = 1
      · have hmod : (k.1 + 1) % (ℓ + 2) = 2 := by rw [hk1]; exact Nat.mod_eq_of_lt (by omega)
        rw [hg1 k hk1, hgs1 _ (by dsimp; omega) (by dsimp; omega)]
        have hidx : (⟨ℓ + 1 - (k.1 + 1) % (ℓ + 2), by omega⟩ : Fin ℓ) = ⟨ℓ - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx]; exact hC_wrap.symm
      · by_cases hk_seg1 : k.1 < ℓ - j.1
        · have hmod : (k.1 + 1) % (ℓ + 2) = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hgs1 k (by omega) (by omega), hgs1 _ (by dsimp; omega) (by dsimp; omega)]
          have h := (hC_step (ℓ - k.1) (by omega)).symm
          have h1 : (⟨ℓ - k.1 + 1, by omega⟩ : Fin ℓ) = ⟨ℓ + 1 - k.1, by omega⟩ := Fin.ext (by dsimp; omega)
          have h2 : (⟨ℓ - k.1, by omega⟩ : Fin ℓ) = ⟨ℓ + 1 - (k.1 + 1) % (ℓ + 2), by omega⟩ := Fin.ext (by dsimp; omega)
          rwa [h1, h2] at h
        · by_cases hk_j1 : k.1 = ℓ - j.1
          · have hmod : (k.1 + 1) % (ℓ + 2) = ℓ - j.1 + 1 := by rw [hk_j1]; exact Nat.mod_eq_of_lt (by omega)
            rw [hgs1 k (by omega) (by omega), hgY _ (by dsimp; exact hmod)]
            have h1 : (⟨ℓ + 1 - k.1, by omega⟩ : Fin ℓ) = ⟨j.1 + 1, hjlt⟩ := Fin.ext (by dsimp; omega)
            rw [h1]; exact hyb.symm
          · by_cases hkY : k.1 = ℓ - j.1 + 1
            · have hmod : (k.1 + 1) % (ℓ + 2) = ℓ - j.1 + 2 := by rw [hkY]; exact Nat.mod_eq_of_lt (by omega)
              rw [hgY k hkY, hgs2 _ (by dsimp; omega)]
              have h2 : (⟨(k.1 + 1) % (ℓ + 2) - (ℓ - j.1 + 1), by omega⟩ : Fin ℓ) = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [h2]; exact hya
            · by_cases hk_seg2 : k.1 < ℓ + 1
              · have hmod : (k.1 + 1) % (ℓ + 2) = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
                rw [hgs2 k (by omega), hgs2 _ (by dsimp; omega)]
                have h := hC_step (k.1 - (ℓ - j.1 + 1)) (by omega)
                have h2 : (⟨k.1 - (ℓ - j.1 + 1) + 1, by omega⟩ : Fin ℓ) = ⟨(k.1 + 1) % (ℓ + 2) - (ℓ - j.1 + 1), by omega⟩ := Fin.ext (by dsimp; omega)
                rwa [h2] at h
              · have hk_last : k.1 = ℓ + 1 := by omega
                rw [hgs2 k (by omega), hg0 _ (by dsimp; rw [hk_last, Nat.mod_self])]
                have h1 : (⟨k.1 - (ℓ - j.1 + 1), by omega⟩ : Fin ℓ) = j := Fin.ext (by dsimp; omega)
                rw [h1]; exact hj.symm
  exact (hmax (ℓ + 2) (by omega)).false ⟨by omega, g, hginj, hgadj⟩

/-- **Lemma 5 (On-cycle degree sum of two successors ≤ ℓ)**. -/
theorem max_cycle_deg_sum_on_cycle {H : SimpleGraph W} [DecidableRel H.Adj]
    {ℓ : ℕ} (C : CycleVec H ℓ)
    (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    {x : W} (hx : x ∉ C.verts)
    {j : Fin ℓ} (hj2 : 2 ≤ j.1) (hjlt : j.1 + 1 < ℓ)
    (h0 : H.Adj x (C.f ⟨0, by have := C.hm; omega⟩)) (hj : H.Adj x (C.f j)) :
    ((H.neighborFinset (C.f ⟨1, by have := C.hm; omega⟩)) ∩ C.verts).card +
      ((H.neighborFinset (C.f ⟨j.1 + 1, hjlt⟩)) ∩ C.verts).card ≤ ℓ := by
  have hℓ := C.hm
  let a := C.f ⟨1, by omega⟩
  let b := C.f ⟨j.1 + 1, hjlt⟩
  let NA : Finset (Fin ℓ) := Finset.univ.filter (fun i => H.Adj a (C.f i))
  let NB : Finset (Fin ℓ) := Finset.univ.filter (fun i => H.Adj b (C.f i))
  have hNA_eq : ((H.neighborFinset a) ∩ C.verts).card = NA.card := by
    have heq : (H.neighborFinset a) ∩ C.verts = NA.image C.f := by
      ext v; simp only [NA, CycleVec.verts, Finset.mem_inter, H.mem_neighborFinset,
        Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨hadj, i, rfl⟩; exact ⟨i, hadj, rfl⟩
      · rintro ⟨i, hadj, rfl⟩; exact ⟨hadj, i, rfl⟩
    rw [heq, Finset.card_image_of_injective _ C.inj]
  have hNB_eq : ((H.neighborFinset b) ∩ C.verts).card = NB.card := by
    have heq : (H.neighborFinset b) ∩ C.verts = NB.image C.f := by
      ext v; simp only [NB, CycleVec.verts, Finset.mem_inter, H.mem_neighborFinset,
        Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨hadj, i, rfl⟩; exact ⟨i, hadj, rfl⟩
      · rintro ⟨i, hadj, rfl⟩; exact ⟨hadj, i, rfl⟩
    rw [heq, Finset.card_image_of_injective _ C.inj]
  rw [hNA_eq, hNB_eq]
  let φ : Fin ℓ → Fin ℓ := fun i =>
    if h0i : i.1 = 0 then j
    else if h1i : i.1 = 1 then ⟨j.1 + 1, hjlt⟩
    else if hle : i.1 ≤ j.1 then ⟨i.1 - 1, by omega⟩
    else ⟨(i.1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩
  have hφ_val : ∀ i : Fin ℓ, (φ i).1 =
      if i.1 = 0 then j.1
      else if i.1 = 1 then j.1 + 1
      else if i.1 ≤ j.1 then i.1 - 1
      else if i.1 + 1 = ℓ then 0 else i.1 + 1 := by
    intro i; dsimp only [φ]
    by_cases h0i : i.1 = 0
    · rw [dif_pos h0i, if_pos h0i]
    · rw [dif_neg h0i, if_neg h0i]
      by_cases h1i : i.1 = 1
      · rw [dif_pos h1i, if_pos h1i]
      · rw [dif_neg h1i, if_neg h1i]
        by_cases hle : i.1 ≤ j.1
        · rw [dif_pos hle, if_pos hle]
        · rw [dif_neg hle, if_neg hle]; dsimp
          by_cases hlast : i.1 + 1 = ℓ
          · rw [if_pos hlast, hlast, Nat.mod_self]
          · rw [if_neg hlast]; exact Nat.mod_eq_of_lt (by have := i.2; omega)
  have hφ_inj : Function.Injective φ := by
    intro u v huv
    have hval := congrArg Fin.val huv
    rw [hφ_val u, hφ_val v] at hval
    have hu := u.2; have hv := v.2
    split_ifs at hval <;> exact Fin.ext (by omega)
  have hNB_bij : NB.card = (Finset.univ.filter (fun i : Fin ℓ => φ i ∈ NB)).card := by
    let NB' := Finset.univ.filter (fun i : Fin ℓ => φ i ∈ NB)
    have himg : NB'.image φ = NB := by
      ext y; simp only [NB', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hy
        have hsurj : Function.Surjective φ := Finite.injective_iff_surjective.mp hφ_inj
        obtain ⟨i, rfl⟩ := hsurj y
        exact ⟨i, hy, rfl⟩
    calc NB.card = (NB'.image φ).card := by rw [himg]
      _ = NB'.card := Finset.card_image_of_injective _ hφ_inj
  rw [hNB_bij]
  have hnot_1 : (⟨1, by omega⟩ : Fin ℓ) ∉ NA ∧ φ ⟨1, by omega⟩ ∉ NB := by
    constructor
    · intro h; exact H.loopless.irrefl a (Finset.mem_filter.mp h).2
    · intro h
      have hφ1 : φ ⟨1, by omega⟩ = ⟨j.1 + 1, hjlt⟩ := by dsimp [φ]
      rw [hφ1] at h; exact H.loopless.irrefl b (Finset.mem_filter.mp h).2
  have hdisj_ge2 : ∀ i : Fin ℓ, 2 ≤ i.1 → ¬ (i ∈ NA ∧ φ i ∈ NB) := by
    intro i hi2 ⟨hiA, hiB⟩
    have ha_i : H.Adj a (C.f i) := (Finset.mem_filter.mp hiA).2
    have hb_i : H.Adj b (C.f (φ i)) := (Finset.mem_filter.mp hiB).2
    by_cases hle : i.1 ≤ j.1
    · have hφi : φ i = ⟨i.1 - 1, by omega⟩ := by
        dsimp only [φ]
        rw [dif_neg (by omega), dif_neg (by omega), dif_pos hle]
      rw [hφi] at hb_i
      have hi_eq : (⟨(i.1 - 1) + 1, by omega⟩ : Fin ℓ) = i := Fin.ext (by dsimp; omega)
      have ha_i' : H.Adj (C.f ⟨1, by omega⟩) (C.f ⟨(i.1 - 1) + 1, by omega⟩) := by
        rw [hi_eq]; exact ha_i
      exact max_cycle_crossing C hmax hx hj2 hjlt h0 hj (t := i.1 - 1) (by omega) (by omega) ha_i' hb_i
    · have hφi : φ i = ⟨(i.1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩ := by
        dsimp only [φ]
        rw [dif_neg (by omega), dif_neg (by omega), dif_neg hle]
      rw [hφi] at hb_i
      by_cases hij1 : i.1 = j.1 + 1
      · have hi_eq : i = ⟨j.1 + 1, hjlt⟩ := Fin.ext hij1
        rw [hi_eq] at ha_i
        have hnj : nextIdx j = ⟨j.1 + 1, hjlt⟩ := Fin.ext (Nat.mod_eq_of_lt hjlt)
        have hn0 : nextIdx (⟨0, by omega⟩ : Fin ℓ) = ⟨1, by omega⟩ :=
          Fin.ext (by dsimp [nextIdx]; exact Nat.mod_eq_of_lt (by omega))
        rw [← hnj] at ha_i
        have h0nej : (⟨0, by omega⟩ : Fin ℓ) ≠ j := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        exact max_cycle_succ_not_adj C hmax hx h0nej h0 hj (by rw [hn0]; exact ha_i)
      · let C' := C.rotate j
        have hx' : x ∉ C'.verts := by
          intro h; rw [CycleVec.mem_verts] at h
          have : x ∈ Set.range C'.f := h
          rw [C.rotate_range j] at this
          exact hx ((CycleVec.mem_verts C).mpr this)
        let j' : Fin ℓ := ⟨ℓ - j.1, by omega⟩
        have hj'_val : j'.1 = ℓ - j.1 := rfl
        have hC'0 : C'.f ⟨0, by omega⟩ = C.f j := by
          dsimp [C', CycleVec.rotate]; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt j.2]
        have hC'1 : C'.f ⟨1, by omega⟩ = b := by
          dsimp [C', CycleVec.rotate, b]; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt hjlt]
        have hC'j' : C'.f j' = C.f ⟨0, by omega⟩ := by
          dsimp [C', CycleVec.rotate, j']; congr 1; apply Fin.ext; dsimp
          rw [show j.1 + (ℓ - j.1) = ℓ by omega, Nat.mod_self]
        have hC'j'1 : C'.f ⟨j'.1 + 1, by omega⟩ = a := by
          dsimp [C', CycleVec.rotate, j', a]; congr 1; apply Fin.ext; dsimp
          rw [show j.1 + (ℓ - j.1 + 1) = ℓ + 1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        let t' := i.1 - j.1
        have ht'_1 : 1 ≤ t' := by dsimp [t']; omega
        have ht'_lt : t' < j'.1 := by dsimp [t', j']; have := i.2; omega
        have hC't' : C'.f ⟨t', by omega⟩ = C.f i := by
          dsimp [C', CycleVec.rotate, t']; congr 1; apply Fin.ext; dsimp
          rw [show j.1 + (i.1 - j.1) = i.1 by omega, Nat.mod_eq_of_lt i.2]
        have hC't'1 : C'.f ⟨t' + 1, by omega⟩ = C.f ⟨(i.1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩ := by
          dsimp [C', CycleVec.rotate, t']; congr 1; apply Fin.ext; dsimp
          rw [show j.1 + (i.1 - j.1 + 1) = i.1 + 1 by omega]
        exact max_cycle_crossing C' hmax hx' (j := j') (by omega) (by omega)
          (hC'0.symm ▸ hj) (hC'j'.symm ▸ h0) (t := t') ht'_1 ht'_lt
          (by rw [hC'1, hC't'1]; exact hb_i) (by rw [hC'j'1, hC't']; exact ha_i)
  let fsum (i : Fin ℓ) : ℕ := (if i ∈ NA then 1 else 0) + (if φ i ∈ NB then 1 else 0)
  have htot : NA.card + (Finset.univ.filter (fun i : Fin ℓ => φ i ∈ NB)).card = ∑ i : Fin ℓ, fsum i := by
    simp only [fsum, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
    congr 1; simp
  rw [htot]
  let i0 : Fin ℓ := ⟨0, by omega⟩
  let i1 : Fin ℓ := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  let rest := (Finset.univ.erase i0).erase i1
  have hsum_split : ∑ i : Fin ℓ, fsum i = fsum i0 + fsum i1 + ∑ i ∈ rest, fsum i := by
    have h1 : ∑ i : Fin ℓ, fsum i = fsum i0 + ∑ i ∈ Finset.univ.erase i0, fsum i :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i0)).symm
    have h2 : ∑ i ∈ Finset.univ.erase i0, fsum i = fsum i1 + ∑ i ∈ rest, fsum i :=
      (Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩)).symm
    omega
  have hf0 : fsum i0 ≤ 2 := by dsimp [fsum]; split_ifs <;> omega
  have hf1 : fsum i1 = 0 := by
    dsimp [fsum]; rw [if_neg hnot_1.1, if_neg hnot_1.2]
  have hfrest : ∑ i ∈ rest, fsum i ≤ rest.card := by
    calc ∑ i ∈ rest, fsum i
        ≤ ∑ _i ∈ rest, 1 := Finset.sum_le_sum fun i hi => by
          have hne1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
          have hne0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          have hi2 : 2 ≤ i.1 := by
            have h0' : i.1 ≠ 0 := fun h => hne0 (Fin.ext h)
            have h1' : i.1 ≠ 1 := fun h => hne1 (Fin.ext h)
            omega
          have hnd := hdisj_ge2 i hi2
          dsimp [fsum]; split_ifs with ha hb
          · exact absurd ⟨ha, hb⟩ hnd
          · omega
          · omega
          · omega
      _ = rest.card := by simp
  have hrest_card : rest.card = ℓ - 2 := by
    dsimp [rest]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
    omega
  omega

end WOWII190
