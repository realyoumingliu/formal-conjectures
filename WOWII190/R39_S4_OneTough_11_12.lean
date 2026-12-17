import WOWII190.R38_S4_OneTough_12to16
import WOWII190.HoaLemma8

/-!
# `R39_S4_OneTough_11_12.lean` — Unconditional closure of `hOneTough` for `n = 11` and `n = 12`

Main results (0 sorry, no `native_decide`, axioms ⊆ `{propext, Classical.choice, Quot.sound}`):

1. `hamiltonian_of_oneTough_D3_clique` — Any 1-tough graph `H` on `10` or `11` vertices with
   `δ(H) ≥ 3` whose degree-3 vertices form a clique is Hamiltonian.
2. `delZ_s4_oneTough_n11_n12` — Unconditional `hOneTough` closure for `s = 4`, `n ∈ {11, 12}`:
   `G` connected, `∀ v ≠ z, 4 ≤ G.degree v`, `G.degree z < 4`, `Fintype.card V ∈ {11, 12}`,
   `IsOneTough (G.induce {v | v ≠ z})` ⇒ `IsTraceable G`.
   (Does not even require `Ls G < 8`.)
3. `delZ_s4_oneTough_11to16_of_13to16` — Wrapper reducing the `hOneTough` socket on `11 ≤ n ≤ 16`
   to `13 ≤ n ≤ 16`.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-! ## Part 1 — Monotonicity of `IsOneTough` and single-chord cycle swap -/

omit [DecidableEq W] in
/-- Adding edges preserves `IsOneTough`. -/
lemma isOneTough_mono {H₁ H₂ : SimpleGraph W} (hsub : ∀ u v, H₁.Adj u v → H₂.Adj u v)
    (ht : IsOneTough H₁) : IsOneTough H₂ := by
  intro S hSne f hf
  obtain ⟨u, v, huv, hfne⟩ := ht S hSne f hf
  exact ⟨u, v, hsub u.1 v.1 huv, hfne⟩

/-- **Chord swap at distance 2**: if `c ∉ C.verts` is adjacent to `C.f 0` and `C.f j`
(`2 ≤ j.1`, `j.1 + 2 < ℓ`), and `C.f 1` is adjacent to `C.f (j + 2)`, then there is a cycle `C'`
of the same length `ℓ` missing `C.f (j + 1)`. -/
private lemma cycle_swap_chord_dist2_zero {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ)
    {c : W} (hc : c ∉ C.verts)
    {j : Fin ℓ} (hj2 : 2 ≤ j.1) (hjlt : j.1 + 2 < ℓ)
    (h0 : H.Adj c (C.f ⟨0, by have := C.hm; omega⟩))
    (hj : H.Adj c (C.f j))
    (hchord : H.Adj (C.f ⟨1, by have := C.hm; omega⟩) (C.f ⟨j.1 + 2, hjlt⟩)) :
    ∃ C' : CycleVec H ℓ, C.f ⟨j.1 + 1, by omega⟩ ∉ C'.verts := by
  have hℓ := C.hm
  let idx (t : Fin ℓ) : Fin ℓ :=
    if h0t : t.1 = 0 then ⟨0, by omega⟩
    else if hle : t.1 ≤ j.1 + 1 then ⟨j.1 + 2 - t.1, by omega⟩
    else t
  let g : Fin ℓ → W := fun t => if t.1 = 1 then c else C.f (idx t)
  have hg0 : ∀ (t : Fin ℓ), t.1 = 0 → g t = C.f ⟨0, by omega⟩ := fun t ht => by
    dsimp only [g, idx]; rw [if_neg (by omega), dif_pos ht]
  have hg1 : ∀ (t : Fin ℓ), t.1 = 1 → g t = c := fun t ht => by
    dsimp only [g]; rw [if_pos ht]
  have hgrev : ∀ (t : Fin ℓ), 2 ≤ t.1 → t.1 ≤ j.1 + 1 → g t = C.f ⟨j.1 + 2 - t.1, by omega⟩ :=
    fun t h1 h2 => by
      dsimp only [g, idx]; rw [if_neg (by omega), dif_neg (by omega), dif_pos h2]
  have hgfwd : ∀ (t : Fin ℓ), j.1 + 2 ≤ t.1 → g t = C.f t := fun t h1 => by
    dsimp only [g, idx]; rw [if_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
  have hginj : Function.Injective g := by
    intro a b hab
    dsimp only [g] at hab
    split_ifs at hab with ha1 hb1 hb1'
    · exact Fin.ext (by omega)
    · exact absurd ((CycleVec.mem_verts C).mpr ⟨_, hab.symm⟩) hc
    · exact absurd ((CycleVec.mem_verts C).mpr ⟨_, hab⟩) hc
    · have h1 := congrArg Fin.val (C.inj hab)
      dsimp only [idx] at h1
      split_ifs at h1 <;> exact Fin.ext (by (try simp at h1); omega)
  have hC_step : ∀ (m : ℕ) (hm : m + 1 < ℓ),
      H.Adj (C.f ⟨m, by omega⟩) (C.f ⟨m + 1, hm⟩) := by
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
  have hgadj : ∀ t : Fin ℓ, H.Adj (g t) (g ⟨(t.1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩) := by
    intro t
    by_cases ht0 : t.1 = 0
    · have hmod : (t.1 + 1) % ℓ = 1 := by rw [ht0]; exact Nat.mod_eq_of_lt (by omega)
      rw [hg0 t ht0, hg1 _ (by dsimp; exact hmod)]
      exact h0.symm
    · by_cases ht1 : t.1 = 1
      · have hmod : (t.1 + 1) % ℓ = 2 := by rw [ht1]; exact Nat.mod_eq_of_lt (by omega)
        rw [hg1 t ht1, hgrev _ (by dsimp; omega) (by dsimp; omega)]
        have hidx : (⟨j.1 + 2 - (t.1 + 1) % ℓ, by omega⟩ : Fin ℓ) = j :=
          Fin.ext (by dsimp; omega)
        rw [hidx]; exact hj
      · by_cases htrev : t.1 < j.1 + 1
        · have hmod : (t.1 + 1) % ℓ = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hgrev t (by omega) (by omega), hgrev _ (by dsimp; omega) (by dsimp; omega)]
          have h := (hC_step (j.1 + 1 - t.1) (by omega)).symm
          have h1 : (⟨j.1 + 1 - t.1 + 1, by omega⟩ : Fin ℓ) = ⟨j.1 + 2 - t.1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have h2 : (⟨j.1 + 1 - t.1, by omega⟩ : Fin ℓ) = ⟨j.1 + 2 - (t.1 + 1) % ℓ, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rwa [h1, h2] at h
        · by_cases htj1 : t.1 = j.1 + 1
          · have hmod : (t.1 + 1) % ℓ = j.1 + 2 := by rw [htj1]; exact Nat.mod_eq_of_lt (by omega)
            rw [hgrev t (by omega) (by omega), hgfwd _ (by dsimp; omega)]
            have h1 : (⟨j.1 + 2 - t.1, by omega⟩ : Fin ℓ) = ⟨1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            have h2 : (⟨(t.1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩ : Fin ℓ) = ⟨j.1 + 2, hjlt⟩ :=
              Fin.ext (by dsimp; exact hmod)
            rw [h1, h2]; exact hchord
          · by_cases htfwd : t.1 + 1 < ℓ
            · have hmod : (t.1 + 1) % ℓ = t.1 + 1 := Nat.mod_eq_of_lt htfwd
              rw [hgfwd t (by omega), hgfwd _ (by dsimp; omega)]
              have h := hC_step t.1 htfwd
              have h1 : (⟨t.1, by omega⟩ : Fin ℓ) = t := Fin.ext rfl
              have h2 : (⟨t.1 + 1, htfwd⟩ : Fin ℓ) = ⟨(t.1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩ :=
                Fin.ext (by dsimp; omega)
              rwa [h1, h2] at h
            · have htlast : t.1 = ℓ - 1 := by have := t.2; omega
              have hmod : (t.1 + 1) % ℓ = 0 := by
                rw [show t.1 + 1 = ℓ by omega, Nat.mod_self]
              rw [hgfwd t (by omega), hg0 _ (by dsimp; exact hmod)]
              have h1 : t = ⟨ℓ - 1, by omega⟩ := Fin.ext htlast
              rw [h1]; exact hC_wrap
  refine ⟨⟨hℓ, g, hginj, hgadj⟩, ?_⟩
  intro hmem
  obtain ⟨t, ht⟩ := (CycleVec.mem_verts _).mp hmem
  dsimp only [g] at ht
  by_cases ht1 : t.1 = 1
  · rw [if_pos ht1] at ht
    exact hc (ht ▸ (CycleVec.mem_verts C).mpr ⟨⟨j.1 + 1, by omega⟩, rfl⟩)
  · rw [if_neg ht1] at ht
    have hval := congrArg Fin.val (C.inj ht)
    dsimp only [idx] at hval
    split_ifs at hval <;> ((try simp at hval); omega)

/-- General rotated form of `cycle_swap_chord_dist2_zero`. -/
private lemma cycle_swap_chord_dist2 {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ)
    {c : W} (hc : c ∉ C.verts)
    {i j : Fin ℓ}
    (hgap1 : 2 ≤ (j.1 + ℓ - i.1) % ℓ)
    (hgap2 : (j.1 + ℓ - i.1) % ℓ + 2 < ℓ)
    (hi : H.Adj c (C.f i)) (hj : H.Adj c (C.f j))
    (hchord : H.Adj (C.f (nextIdx i)) (C.f (nextIdx (nextIdx j)))) :
    ∃ C' : CycleVec H ℓ, C.f (nextIdx j) ∉ C'.verts := by
  have hℓ := C.hm
  let C1 := C.rotate i
  let j0 : Fin ℓ := ⟨(j.1 + ℓ - i.1) % ℓ, Nat.mod_lt _ (by omega)⟩
  have hj0_val : j0.1 = (j.1 + ℓ - i.1) % ℓ := rfl
  have hc1 : c ∉ C1.verts := by
    intro h; rw [CycleVec.mem_verts] at h
    have : c ∈ Set.range C1.f := h
    rw [C.rotate_range i] at this
    exact hc ((CycleVec.mem_verts C).mpr this)
  have hC1_0 : C1.f ⟨0, by omega⟩ = C.f i := by
    dsimp [C1, CycleVec.rotate]; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt i.2]
  have hC1_1 : C1.f ⟨1, by omega⟩ = C.f (nextIdx i) := rfl
  have hmod_ij : (i.1 + (j.1 + ℓ - i.1) % ℓ) % ℓ = j.1 := by
    rw [Nat.add_mod i.1 ((j.1 + ℓ - i.1) % ℓ) ℓ, Nat.mod_mod, ← Nat.add_mod,
        show i.1 + (j.1 + ℓ - i.1) = j.1 + ℓ by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
  have hC1_j : C1.f j0 = C.f j := by
    dsimp [C1, CycleVec.rotate, j0]; congr 1; apply Fin.ext; exact hmod_ij
  have hC1_j1 : C1.f ⟨j0.1 + 1, by omega⟩ = C.f (nextIdx j) := by
    dsimp [C1, CycleVec.rotate, nextIdx, j0]; congr 1; apply Fin.ext; dsimp
    rw [← Nat.add_assoc, Nat.add_mod _ 1 ℓ, hmod_ij, Nat.mod_eq_of_lt (by omega : 1 < ℓ)]
  have hC1_j2 : C1.f ⟨j0.1 + 2, by omega⟩ = C.f (nextIdx (nextIdx j)) := by
    dsimp [C1, CycleVec.rotate, nextIdx, j0]; congr 1; apply Fin.ext; dsimp
    rw [show i.1 + ((j.1 + ℓ - i.1) % ℓ + 2) = (i.1 + (j.1 + ℓ - i.1) % ℓ) + 1 + 1 by omega,
        Nat.add_mod _ 1 ℓ, Nat.add_mod (i.1 + (j.1 + ℓ - i.1) % ℓ) 1 ℓ, hmod_ij,
        Nat.mod_eq_of_lt (by omega : 1 < ℓ)]
  obtain ⟨C', hmiss⟩ := cycle_swap_chord_dist2_zero C1 hc1 (j := j0) hgap1 hgap2
    (hC1_0.symm ▸ hi) (hC1_j.symm ▸ hj) (hC1_1.symm ▸ hC1_j2.symm ▸ hchord)
  exact ⟨C', hC1_j1 ▸ hmiss⟩

/-- Reversed-orientation form of `cycle_swap_chord_dist2`: from a chord `C.f (prevIdx i) ~ C.f (prevIdx (prevIdx j))`,
build a cycle `C'` of length `ℓ` missing `C.f (prevIdx j)`. -/
private lemma cycle_swap_chord_dist2_prev {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ)
    {c : W} (hc : c ∉ C.verts)
    {i j : Fin ℓ}
    (hgap1 : 2 ≤ (i.1 + ℓ - j.1) % ℓ)
    (hgap2 : (i.1 + ℓ - j.1) % ℓ + 2 < ℓ)
    (hi : H.Adj c (C.f i)) (hj : H.Adj c (C.f j))
    (hchord : H.Adj (C.f (prevIdx i)) (C.f (prevIdx (prevIdx j)))) :
    ∃ C' : CycleVec H ℓ, C.f (prevIdx j) ∉ C'.verts := by
  have hℓ := C.hm
  let Cr := C.reverse
  have hcr : c ∉ Cr.verts := by rwa [CycleVec.reverse_verts]
  let ir : Fin ℓ := revIdx i
  let jr : Fin ℓ := revIdx j
  have hdist : (jr.1 + ℓ - ir.1) % ℓ = (i.1 + ℓ - j.1) % ℓ := by
    dsimp [ir, jr, revIdx]
    have hi_lt := i.2; have hj_lt := j.2
    have h1 : ℓ - 1 - j.1 + ℓ - (ℓ - 1 - i.1) = i.1 + ℓ - j.1 := by omega
    rw [h1]
  have hir : Cr.f ir = C.f i := by dsimp [Cr, CycleVec.reverse, ir]; rw [revIdx_involutive]
  have hjr : Cr.f jr = C.f j := by dsimp [Cr, CycleVec.reverse, jr]; rw [revIdx_involutive]
  have hni : Cr.f (nextIdx ir) = C.f (prevIdx i) := by
    dsimp [Cr, CycleVec.reverse, ir]; rw [revIdx_nextIdx hℓ, revIdx_involutive]
  have hnj : Cr.f (nextIdx jr) = C.f (prevIdx j) := by
    dsimp [Cr, CycleVec.reverse, jr]; rw [revIdx_nextIdx hℓ, revIdx_involutive]
  have hnj2 : Cr.f (nextIdx (nextIdx jr)) = C.f (prevIdx (prevIdx j)) := by
    dsimp [Cr, CycleVec.reverse, jr]
    rw [revIdx_nextIdx hℓ, revIdx_nextIdx hℓ, revIdx_involutive]
  obtain ⟨C', hmiss⟩ := cycle_swap_chord_dist2 Cr hcr (i := ir) (j := jr)
    (by omega) (by omega) (hir.symm ▸ hi) (hjr.symm ▸ hj) (hni.symm ▸ hnj2.symm ▸ hchord)
  exact ⟨C', hnj ▸ hmiss⟩

omit [Fintype W] in
/-- Predecessors of two distinct neighbors of `c` on a longest cycle are non-adjacent. -/
private lemma max_cycle_prev_not_adj {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ)
    (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    {x : W} (hx : x ∉ C.verts) {i j : Fin ℓ} (hij : i ≠ j)
    (hi : H.Adj x (C.f i)) (hj : H.Adj x (C.f j)) :
    ¬ H.Adj (C.f (prevIdx i)) (C.f (prevIdx j)) := by
  have hℓ := C.hm
  have hrev := max_cycle_succ_not_adj C.reverse hmax (by rwa [CycleVec.reverse_verts])
    (i := revIdx i) (j := revIdx j) (fun h => hij (revIdx_injective h))
    (by dsimp [CycleVec.reverse]; rwa [revIdx_involutive])
    (by dsimp [CycleVec.reverse]; rwa [revIdx_involutive])
  have hni : C.reverse.f (nextIdx (revIdx i)) = C.f (prevIdx i) := by
    dsimp [CycleVec.reverse]; rw [revIdx_nextIdx hℓ, revIdx_involutive]
  have hnj : C.reverse.f (nextIdx (revIdx j)) = C.f (prevIdx j) := by
    dsimp [CycleVec.reverse]; rw [revIdx_nextIdx hℓ, revIdx_involutive]
  rwa [hni, hnj] at hrev

/-! ## Part 2 — Core theorem: 1-tough on `10` or `11` vertices with `D3` a clique ⇒ Hamiltonian -/

omit [Fintype W] in
/-- Normalize a cycle `C` of length `ℓ ∈ {9, 10}` on which `c` has 3 neighbors at indices `0, p, q`
with all three gaps `≥ 3` so that the 3 neighbors sit at `0, 3, 6`. -/
private lemma normalize_036 {H : SimpleGraph W} {ℓ : ℕ} (C : CycleVec H ℓ)
    (hℓ910 : ℓ = 9 ∨ ℓ = 10)
    {c : W} (hc : c ∉ C.verts)
    {p q : Fin ℓ} (hp3 : 3 ≤ p.1) (hpq : p.1 + 3 ≤ q.1) (hq3 : q.1 + 3 ≤ ℓ)
    (h0 : H.Adj c (C.f ⟨0, by omega⟩)) (hp : H.Adj c (C.f p)) (hq : H.Adj c (C.f q))
    (hall : ∀ w : W, H.Adj c w → w = C.f ⟨0, by omega⟩ ∨ w = C.f p ∨ w = C.f q) :
    ∃ D : CycleVec H ℓ, D.verts = C.verts ∧
      H.Adj c (D.f ⟨0, by omega⟩) ∧
      H.Adj c (D.f ⟨3, by omega⟩) ∧
      H.Adj c (D.f ⟨6, by omega⟩) ∧
      ∀ w : W, H.Adj c w →
        w = D.f ⟨0, by omega⟩ ∨ w = D.f ⟨3, by omega⟩ ∨ w = D.f ⟨6, by omega⟩ := by
  have hDverts : ∀ r : Fin ℓ, (C.rotate r).verts = C.verts := fun r => by
    ext w; rw [CycleVec.mem_verts, CycleVec.mem_verts]
    exact Set.ext_iff.mp (C.rotate_range r) w
  by_cases h36 : p.1 = 3 ∧ q.1 = 6
  · have hp_eq : p = ⟨3, by omega⟩ := Fin.ext h36.1
    have hq_eq : q = ⟨6, by omega⟩ := Fin.ext h36.2
    exact ⟨C, rfl, h0, hp_eq ▸ hp, hq_eq ▸ hq, fun w hw => by
      simpa [hp_eq, hq_eq] using hall w hw⟩
  · -- Only remaining cases have `ℓ = 10`, with `(p,q) = (3,7)` or `(4,7)`.
    have hℓ10 : ℓ = 10 := by omega
    subst hℓ10
    by_cases h37 : p.1 = 3 ∧ q.1 = 7
    · let r : Fin 10 := ⟨7, by omega⟩
      let D := C.rotate r
      have hD0 : D.f ⟨0, by omega⟩ = C.f q := by
        dsimp [D, CycleVec.rotate, r]; congr 1; apply Fin.ext; simp [h37.2]
      have hD3 : D.f ⟨3, by omega⟩ = C.f ⟨0, by omega⟩ := by
        dsimp [D, CycleVec.rotate, r]
      have hD6 : D.f ⟨6, by omega⟩ = C.f p := by
        dsimp [D, CycleVec.rotate, r]; congr 1; apply Fin.ext; simp [h37.1]
      refine ⟨D, hDverts r, hD0.symm ▸ hq, hD3.symm ▸ h0, hD6.symm ▸ hp, fun w hw => ?_⟩
      rw [hD0, hD3, hD6]
      rcases hall w hw with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
    · have h47 : p.1 = 4 ∧ q.1 = 7 := by omega
      let r : Fin 10 := ⟨4, by omega⟩
      let D := C.rotate r
      have hD0 : D.f ⟨0, by omega⟩ = C.f p := by
        dsimp [D, CycleVec.rotate, r]; congr 1; apply Fin.ext; simp [h47.1]
      have hD3 : D.f ⟨3, by omega⟩ = C.f q := by
        dsimp [D, CycleVec.rotate, r]; congr 1; apply Fin.ext; simp [h47.2]
      have hD6 : D.f ⟨6, by omega⟩ = C.f ⟨0, by omega⟩ := by
        dsimp [D, CycleVec.rotate, r]
      refine ⟨D, hDverts r, hD0.symm ▸ hp, hD3.symm ▸ hq, hD6.symm ▸ h0, fun w hw => ?_⟩
      rw [hD0, hD3, hD6]
      rcases hall w hw with h | h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)

/-- From a longest cycle `D` of length `ℓ ∈ {9, 10}` missing only `c`, with `N(c) = {D.f 0, D.f 3, D.f 6}`,
1-toughness produces a cycle `C'` of length `ℓ` missing some `v₀ ∈ D.verts` not adjacent to `c`. -/
private lemma exists_swap_from_036 {H : SimpleGraph W} [DecidableRel H.Adj]
    (htough : IsOneTough H)
    {ℓ : ℕ} (hℓ910 : ℓ = 9 ∨ ℓ = 10)
    (D : CycleVec H ℓ) (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ'))
    {c : W} (hc : c ∉ D.verts) (hD_all : ∀ w : W, w ≠ c → w ∈ D.verts)
    (h0 : H.Adj c (D.f ⟨0, by omega⟩))
    (h3 : H.Adj c (D.f ⟨3, by omega⟩))
    (h6 : H.Adj c (D.f ⟨6, by omega⟩))
    (hNc : ∀ w : W, H.Adj c w →
      w = D.f ⟨0, by omega⟩ ∨ w = D.f ⟨3, by omega⟩ ∨ w = D.f ⟨6, by omega⟩) :
    ∃ (C' : CycleVec H ℓ) (v₀ : W), v₀ ∉ C'.verts ∧ v₀ ≠ c ∧ ¬ H.Adj c v₀ := by
  let i0 : Fin ℓ := ⟨0, by omega⟩
  let i3 : Fin ℓ := ⟨3, by omega⟩
  let i6 : Fin ℓ := ⟨6, by omega⟩
  let T : Finset W := {D.f i0, D.f i3, D.f i6}
  have hTne : T.Nonempty := ⟨D.f i0, by simp [T]⟩
  have hTcard : T.card = 3 := by
    have h03 : D.f i0 ≠ D.f i3 := fun h => by have := congrArg Fin.val (D.inj h); dsimp [i0, i3] at this; omega
    have h06 : D.f i0 ≠ D.f i6 := fun h => by have := congrArg Fin.val (D.inj h); dsimp [i0, i6] at this; omega
    have h36 : D.f i3 ≠ D.f i6 := fun h => by have := congrArg Fin.val (D.inj h); dsimp [i3, i6] at this; omega
    rw [Finset.card_insert_of_notMem (by simp [h03, h06]),
        Finset.card_insert_of_notMem (by simp [h36]), Finset.card_singleton]
  let color : W → Fin (T.card + 1) := fun w =>
    if w = c then ⟨0, by omega⟩
    else if w = D.f ⟨1, by omega⟩ ∨ w = D.f ⟨2, by omega⟩ then ⟨1, by omega⟩
    else if w = D.f ⟨4, by omega⟩ ∨ w = D.f ⟨5, by omega⟩ then ⟨2, by omega⟩
    else ⟨3, by omega⟩
  let f : {w : W // w ∉ T} → Fin (T.card + 1) := fun w => color w.1
  have hnotT_idx : ∀ k : Fin ℓ, k.1 ≠ 0 → k.1 ≠ 3 → k.1 ≠ 6 → D.f k ∉ T := by
    intro k h0k h3k h6k hmem
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · exact h0k (congrArg Fin.val (D.inj h))
    · exact h3k (congrArg Fin.val (D.inj h))
    · exact h6k (congrArg Fin.val (D.inj h))
  have hcT : c ∉ T := by
    intro hmem
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h <;> exact hc (h ▸ (CycleVec.mem_verts D).mpr ⟨_, rfl⟩)
  have hf_surj : Function.Surjective f := by
    intro k
    have hk : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 ∨ k.1 = 3 := by have := k.2; omega
    rcases hk with hk | hk | hk | hk
    · refine ⟨⟨c, hcT⟩, Fin.ext ?_⟩; dsimp [f, color]; rw [if_pos rfl]; simp [hk]
    · refine ⟨⟨D.f ⟨1, by omega⟩, hnotT_idx ⟨1, by omega⟩ (by simp) (by simp) (by simp)⟩, Fin.ext ?_⟩
      dsimp [f, color]
      have hne : D.f ⟨1, by omega⟩ ≠ c := fun h => hc (h ▸ (CycleVec.mem_verts D).mpr ⟨_, rfl⟩)
      rw [if_neg hne, if_pos (Or.inl rfl)]; simp [hk]
    · refine ⟨⟨D.f ⟨4, by omega⟩, hnotT_idx ⟨4, by omega⟩ (by simp) (by simp) (by simp)⟩, Fin.ext ?_⟩
      dsimp [f, color]
      have hne : D.f ⟨4, by omega⟩ ≠ c := fun h => hc (h ▸ (CycleVec.mem_verts D).mpr ⟨_, rfl⟩)
      have h14 : ¬ (D.f ⟨4, by omega⟩ = D.f ⟨1, by omega⟩ ∨ D.f ⟨4, by omega⟩ = D.f ⟨2, by omega⟩) := by
        rintro (h | h) <;> (have := congrArg Fin.val (D.inj h); dsimp at this; omega)
      rw [if_neg hne, if_neg h14, if_pos (Or.inl rfl)]; simp [hk]
    · refine ⟨⟨D.f ⟨7, by omega⟩, hnotT_idx ⟨7, by omega⟩ (by simp) (by simp) (by simp)⟩, Fin.ext ?_⟩
      dsimp [f, color]
      have hne : D.f ⟨7, by omega⟩ ≠ c := fun h => hc (h ▸ (CycleVec.mem_verts D).mpr ⟨_, rfl⟩)
      have h17 : ¬ (D.f ⟨7, by omega⟩ = D.f ⟨1, by omega⟩ ∨ D.f ⟨7, by omega⟩ = D.f ⟨2, by omega⟩) := by
        rintro (h | h) <;> (have := congrArg Fin.val (D.inj h); dsimp at this; omega)
      have h47 : ¬ (D.f ⟨7, by omega⟩ = D.f ⟨4, by omega⟩ ∨ D.f ⟨7, by omega⟩ = D.f ⟨5, by omega⟩) := by
        rintro (h | h) <;> (have := congrArg Fin.val (D.inj h); dsimp at this; omega)
      rw [if_neg hne, if_neg h17, if_neg h47]; simp [hk]
  obtain ⟨u, v, huv, hfne⟩ := htough T hTne f hf_surj
  have huc : u.1 ≠ c := by
    intro h; rw [h] at huv
    rcases hNc v.1 huv with hv | hv | hv <;> exact v.2 (by simp [T, hv, i0, i3, i6])
  have hvc : v.1 ≠ c := by
    intro h; rw [h] at huv
    rcases hNc u.1 huv.symm with hu | hu | hu <;> exact u.2 (by simp [T, hu, i0, i3, i6])
  obtain ⟨a, ha⟩ := (CycleVec.mem_verts D).mp (hD_all u.1 huc)
  obtain ⟨b, hb⟩ := (CycleVec.mem_verts D).mp (hD_all v.1 hvc)
  have hab_adj : H.Adj (D.f a) (D.f b) := by rwa [ha, hb]
  have haT : a.1 ≠ 0 ∧ a.1 ≠ 3 ∧ a.1 ≠ 6 := by
    refine ⟨?_, ?_, ?_⟩
    · intro h; exact u.2 (by rw [← ha, show a = i0 from Fin.ext h]; simp [T])
    · intro h; exact u.2 (by rw [← ha, show a = i3 from Fin.ext h]; simp [T])
    · intro h; exact u.2 (by rw [← ha, show a = i6 from Fin.ext h]; simp [T])
  have hbT : b.1 ≠ 0 ∧ b.1 ≠ 3 ∧ b.1 ≠ 6 := by
    refine ⟨?_, ?_, ?_⟩
    · intro h; exact v.2 (by rw [← hb, show b = i0 from Fin.ext h]; simp [T])
    · intro h; exact v.2 (by rw [← hb, show b = i3 from Fin.ext h]; simp [T])
    · intro h; exact v.2 (by rw [← hb, show b = i6 from Fin.ext h]; simp [T])
  -- Helper to lift `cycle_swap_chord_dist2` and `cycle_swap_chord_dist2_prev`
  have hnotAdj_next : ∀ j : Fin ℓ, H.Adj c (D.f j) → ¬ H.Adj c (D.f (nextIdx j)) := fun j hj hnj =>
    max_cycle_no_consec_nbr D hmax hc j hj hnj
  have hnotAdj_prev : ∀ j : Fin ℓ, H.Adj c (D.f j) → ¬ H.Adj c (D.f (prevIdx j)) := fun j hj hpj => by
    have h := max_cycle_no_consec_nbr D hmax hc (prevIdx j) hpj
    rw [nextIdx_prevIdx D.hm j] at h; exact h hj
  have hcol_ne : color (D.f a) ≠ color (D.f b) := by
    rwa [ha, hb]
  -- Helper: from `D.f a ~ D.f b` with `a.1 = x, b.1 = y`, discharge every cross-segment pair
  have handle_ordered : ∀ (x y : Fin ℓ), H.Adj (D.f x) (D.f y) →
      ((x.1 = 1 ∨ x.1 = 2) ∧ (y.1 = 4 ∨ y.1 = 5 ∨ 7 ≤ y.1)) ∨
      ((x.1 = 4 ∨ x.1 = 5) ∧ 7 ≤ y.1) →
      ∃ (C' : CycleVec H ℓ) (v₀ : W), v₀ ∉ C'.verts ∧ v₀ ≠ c ∧ ¬ H.Adj c v₀ := by
    intro x y hxy hcase
    have hxlt := x.2; have hylt := y.2
    -- Helper for forward dist-2 swap at `(i, j)`
    have fwd : ∀ (i j : Fin ℓ), H.Adj c (D.f i) → H.Adj c (D.f j) →
        2 ≤ (j.1 + ℓ - i.1) % ℓ → (j.1 + ℓ - i.1) % ℓ + 2 < ℓ →
        H.Adj (D.f (nextIdx i)) (D.f (nextIdx (nextIdx j))) →
        ∃ (C' : CycleVec H ℓ) (v₀ : W), v₀ ∉ C'.verts ∧ v₀ ≠ c ∧ ¬ H.Adj c v₀ := by
      intro i j hi hj h1 h2 hch
      obtain ⟨C', hm⟩ := cycle_swap_chord_dist2 D hc h1 h2 hi hj hch
      exact ⟨C', D.f (nextIdx j), hm,
        fun h => hc (h ▸ (CycleVec.mem_verts D).mpr ⟨nextIdx j, rfl⟩), hnotAdj_next j hj⟩
    -- Helper for backward dist-2 swap at `(i, j)`
    have bwd : ∀ (i j : Fin ℓ), H.Adj c (D.f i) → H.Adj c (D.f j) →
        2 ≤ (i.1 + ℓ - j.1) % ℓ → (i.1 + ℓ - j.1) % ℓ + 2 < ℓ →
        H.Adj (D.f (prevIdx i)) (D.f (prevIdx (prevIdx j))) →
        ∃ (C' : CycleVec H ℓ) (v₀ : W), v₀ ∉ C'.verts ∧ v₀ ≠ c ∧ ¬ H.Adj c v₀ := by
      intro i j hi hj h1 h2 hch
      obtain ⟨C', hm⟩ := cycle_swap_chord_dist2_prev D hc h1 h2 hi hj hch
      exact ⟨C', D.f (prevIdx j), hm,
        fun h => hc (h ▸ (CycleVec.mem_verts D).mpr ⟨prevIdx j, rfl⟩), hnotAdj_prev j hj⟩
    have hidx : ∀ (k : Fin ℓ) (m : ℕ) (hm : m < ℓ), k.1 = m → k = ⟨m, hm⟩ := fun k m hm hk => Fin.ext hk
    rcases hℓ910 with rfl | rfl
    · -- `ℓ = 9`: `y.1 ∈ {4, 5, 7, 8}`
      rcases hcase with ⟨hx12, hy⟩ | ⟨hx45, hy7⟩
      · rcases hx12 with hx1 | hx2
        · rcases hy with hy4 | hy5 | hy7
          · exfalso
            have := max_cycle_succ_not_adj D hmax hc (i := i0) (j := i3) (by decide) h0 h3
            exact this (by convert hxy using 2 <;> (apply Fin.ext; simp [nextIdx, i0, i3, hx1, hy4]))
          · exact fwd i0 i3 h0 h3 (by decide) (by decide)
              (by convert hxy using 2 <;> (apply Fin.ext; simp [nextIdx, i0, i3, hx1, hy5]))
          · have hy78 : y.1 = 7 ∨ y.1 = 8 := by omega
            rcases hy78 with hy7' | hy8
            · exfalso
              have := max_cycle_succ_not_adj D hmax hc (i := i0) (j := i6) (by decide) h0 h6
              exact this (by convert hxy using 2 <;> (apply Fin.ext; simp [nextIdx, i0, i6, hx1, hy7']))
            · exact bwd i0 i3 h0 h3 (by decide) (by decide)
                (by convert hxy.symm using 2 <;> (apply Fin.ext; simp [prevIdx, i0, i3, hx1, hy8]))
        · rcases hy with hy4 | hy5 | hy7
          · exact bwd i3 i6 h3 h6 (by decide) (by decide)
              (by convert hxy using 2 <;> (apply Fin.ext; simp [prevIdx, i3, i6, hx2, hy4]))
          · exfalso
            have := max_cycle_prev_not_adj D hmax hc (i := i3) (j := i6) (by decide) h3 h6
            exact this (by convert hxy using 2 <;> (apply Fin.ext; simp [prevIdx, i3, i6, hx2, hy5]))
          · have hy78 : y.1 = 7 ∨ y.1 = 8 := by omega
            rcases hy78 with hy7' | hy8
            · exact fwd i6 i0 h6 h0 (by decide) (by decide)
                (by convert hxy.symm using 2 <;> (apply Fin.ext; simp [nextIdx, i6, i0, hx2, hy7']))
            · exfalso
              have := max_cycle_prev_not_adj D hmax hc (i := i3) (j := i0) (by decide) h3 h0
              exact this (by convert hxy using 2 <;> (apply Fin.ext; simp [prevIdx, i3, i0, hx2, hy8]))
      · have hy78 : y.1 = 7 ∨ y.1 = 8 := by omega
        rcases hx45 with hx4 | hx5 <;> rcases hy78 with hy7' | hy8
        · exfalso
          have := max_cycle_succ_not_adj D hmax hc (i := i3) (j := i6) (by decide) h3 h6
          exact this (by convert hxy using 2 <;> (apply Fin.ext; simp [nextIdx, i3, i6, hx4, hy7']))
        · exact fwd i3 i6 h3 h6 (by decide) (by decide)
            (by convert hxy using 2 <;> (apply Fin.ext; simp [nextIdx, i3, i6, hx4, hy8]))
        · exact fwd i6 i3 h6 h3 (by decide) (by decide)
            (by convert hxy.symm using 2 <;> (apply Fin.ext; simp [nextIdx, i6, i3, hx5, hy7']))
        · exfalso
          have := max_cycle_prev_not_adj D hmax hc (i := i6) (j := i0) (by decide) h6 h0
          exact this (by convert hxy using 2 <;> (apply Fin.ext; simp [prevIdx, i6, i0, hx5, hy8]))
    · -- `ℓ = 10`: `y.1 ∈ {4, 5, 7, 8, 9}`
      rcases hcase with ⟨hx12, hy⟩ | ⟨hx45, hy7⟩
      · rcases hx12 with hx1 | hx2
        · rcases hy with hy4 | hy5 | hy7
          · exfalso
            have := max_cycle_succ_not_adj D hmax hc (i := i0) (j := i3) (by decide) h0 h3
            exact this (by convert hxy using 2 <;> (apply Fin.ext; simp [nextIdx, i0, i3, hx1, hy4]))
          · exact fwd i0 i3 h0 h3 (by decide) (by decide)
              (by convert hxy using 2 <;> (apply Fin.ext; simp [nextIdx, i0, i3, hx1, hy5]))
          · have hy79 : y.1 = 7 ∨ y.1 = 8 ∨ y.1 = 9 := by omega
            rcases hy79 with hy7' | hy8 | hy9
            · exfalso
              have := max_cycle_succ_not_adj D hmax hc (i := i0) (j := i6) (by decide) h0 h6
              exact this (by convert hxy using 2 <;> (apply Fin.ext; simp [nextIdx, i0, i6, hx1, hy7']))
            · exact fwd i0 i6 h0 h6 (by decide) (by decide)
                (by convert hxy using 2 <;> (apply Fin.ext; simp [nextIdx, i0, i6, hx1, hy8]))
            · exact bwd i0 i3 h0 h3 (by decide) (by decide)
                (by convert hxy.symm using 2 <;> (apply Fin.ext; simp [prevIdx, i0, i3, hx1, hy9]))
        · rcases hy with hy4 | hy5 | hy7
          · exact bwd i3 i6 h3 h6 (by decide) (by decide)
              (by convert hxy using 2 <;> (apply Fin.ext; simp [prevIdx, i3, i6, hx2, hy4]))
          · exfalso
            have := max_cycle_prev_not_adj D hmax hc (i := i3) (j := i6) (by decide) h3 h6
            exact this (by convert hxy using 2 <;> (apply Fin.ext; simp [prevIdx, i3, i6, hx2, hy5]))
          · have hy79 : y.1 = 7 ∨ y.1 = 8 ∨ y.1 = 9 := by omega
            rcases hy79 with hy7' | hy8 | hy9
            · exact fwd i6 i0 h6 h0 (by decide) (by decide)
                (by convert hxy.symm using 2 <;> (apply Fin.ext; simp [nextIdx, i6, i0, hx2, hy7']))
            · exact bwd i3 i0 h3 h0 (by decide) (by decide)
                (by convert hxy using 2 <;> (apply Fin.ext; simp [prevIdx, i3, i0, hx2, hy8]))
            · exfalso
              have := max_cycle_prev_not_adj D hmax hc (i := i3) (j := i0) (by decide) h3 h0
              exact this (by convert hxy using 2 <;> (apply Fin.ext; simp [prevIdx, i3, i0, hx2, hy9]))
      · have hy79 : y.1 = 7 ∨ y.1 = 8 ∨ y.1 = 9 := by omega
        rcases hx45 with hx4 | hx5 <;> rcases hy79 with hy7' | hy8 | hy9
        · exfalso
          have := max_cycle_succ_not_adj D hmax hc (i := i3) (j := i6) (by decide) h3 h6
          exact this (by convert hxy using 2 <;> (apply Fin.ext; simp [nextIdx, i3, i6, hx4, hy7']))
        · exact fwd i3 i6 h3 h6 (by decide) (by decide)
            (by convert hxy using 2 <;> (apply Fin.ext; simp [nextIdx, i3, i6, hx4, hy8]))
        · exact bwd i0 i6 h0 h6 (by decide) (by decide)
            (by convert hxy.symm using 2 <;> (apply Fin.ext; simp [prevIdx, i0, i6, hx4, hy9]))
        · exact fwd i6 i3 h6 h3 (by decide) (by decide)
            (by convert hxy.symm using 2 <;> (apply Fin.ext; simp [nextIdx, i6, i3, hx5, hy7']))
        · exact bwd i6 i0 h6 h0 (by decide) (by decide)
            (by convert hxy using 2 <;> (apply Fin.ext; simp [prevIdx, i6, i0, hx5, hy8]))
        · exfalso
          have := max_cycle_prev_not_adj D hmax hc (i := i6) (j := i0) (by decide) h6 h0
          exact this (by convert hxy using 2 <;> (apply Fin.ext; simp [prevIdx, i6, i0, hx5, hy9]))
  -- Partition `a, b` into the three segments `{1,2}`, `{4,5}`, `{≥7}`
  have hseg : ∀ k : Fin ℓ, k.1 ≠ 0 → k.1 ≠ 3 → k.1 ≠ 6 →
      (k.1 = 1 ∨ k.1 = 2) ∨ (k.1 = 4 ∨ k.1 = 5) ∨ 7 ≤ k.1 := fun k h0k h3k h6k => by omega
  have hsame12 : ∀ x y : Fin ℓ, (x.1 = 1 ∨ x.1 = 2) → (y.1 = 1 ∨ y.1 = 2) →
      color (D.f x) = color (D.f y) := by
    intro x y hx hy
    have hxc : D.f x ≠ c := fun h => hc (h ▸ (CycleVec.mem_verts D).mpr ⟨x, rfl⟩)
    have hyc : D.f y ≠ c := fun h => hc (h ▸ (CycleVec.mem_verts D).mpr ⟨y, rfl⟩)
    have hx' : D.f x = D.f ⟨1, by omega⟩ ∨ D.f x = D.f ⟨2, by omega⟩ := by
      rcases hx with h | h <;> [left; right] <;> exact congrArg D.f (Fin.ext h)
    have hy' : D.f y = D.f ⟨1, by omega⟩ ∨ D.f y = D.f ⟨2, by omega⟩ := by
      rcases hy with h | h <;> [left; right] <;> exact congrArg D.f (Fin.ext h)
    dsimp only [color]; rw [if_neg hxc, if_neg hyc, if_pos hx', if_pos hy']
  have hsame45 : ∀ x y : Fin ℓ, (x.1 = 4 ∨ x.1 = 5) → (y.1 = 4 ∨ y.1 = 5) →
      color (D.f x) = color (D.f y) := by
    intro x y hx hy
    have hxc : D.f x ≠ c := fun h => hc (h ▸ (CycleVec.mem_verts D).mpr ⟨x, rfl⟩)
    have hyc : D.f y ≠ c := fun h => hc (h ▸ (CycleVec.mem_verts D).mpr ⟨y, rfl⟩)
    have hx12 : ¬ (D.f x = D.f ⟨1, by omega⟩ ∨ D.f x = D.f ⟨2, by omega⟩) := by
      rintro (h | h) <;> (have := congrArg Fin.val (D.inj h); dsimp at this; omega)
    have hy12 : ¬ (D.f y = D.f ⟨1, by omega⟩ ∨ D.f y = D.f ⟨2, by omega⟩) := by
      rintro (h | h) <;> (have := congrArg Fin.val (D.inj h); dsimp at this; omega)
    have hx' : D.f x = D.f ⟨4, by omega⟩ ∨ D.f x = D.f ⟨5, by omega⟩ := by
      rcases hx with h | h <;> [left; right] <;> exact congrArg D.f (Fin.ext h)
    have hy' : D.f y = D.f ⟨4, by omega⟩ ∨ D.f y = D.f ⟨5, by omega⟩ := by
      rcases hy with h | h <;> [left; right] <;> exact congrArg D.f (Fin.ext h)
    dsimp only [color]; rw [if_neg hxc, if_neg hyc, if_neg hx12, if_neg hy12, if_pos hx', if_pos hy']
  have hsame7 : ∀ x y : Fin ℓ, 7 ≤ x.1 → 7 ≤ y.1 → color (D.f x) = color (D.f y) := by
    intro x y hx hy
    have hxc : D.f x ≠ c := fun h => hc (h ▸ (CycleVec.mem_verts D).mpr ⟨x, rfl⟩)
    have hyc : D.f y ≠ c := fun h => hc (h ▸ (CycleVec.mem_verts D).mpr ⟨y, rfl⟩)
    have hx12 : ¬ (D.f x = D.f ⟨1, by omega⟩ ∨ D.f x = D.f ⟨2, by omega⟩) := by
      rintro (h | h) <;> (have := congrArg Fin.val (D.inj h); dsimp at this; omega)
    have hy12 : ¬ (D.f y = D.f ⟨1, by omega⟩ ∨ D.f y = D.f ⟨2, by omega⟩) := by
      rintro (h | h) <;> (have := congrArg Fin.val (D.inj h); dsimp at this; omega)
    have hx45 : ¬ (D.f x = D.f ⟨4, by omega⟩ ∨ D.f x = D.f ⟨5, by omega⟩) := by
      rintro (h | h) <;> (have := congrArg Fin.val (D.inj h); dsimp at this; omega)
    have hy45 : ¬ (D.f y = D.f ⟨4, by omega⟩ ∨ D.f y = D.f ⟨5, by omega⟩) := by
      rintro (h | h) <;> (have := congrArg Fin.val (D.inj h); dsimp at this; omega)
    dsimp only [color]
    rw [if_neg hxc, if_neg hyc, if_neg hx12, if_neg hy12, if_neg hx45, if_neg hy45]
  rcases hseg a haT.1 haT.2.1 haT.2.2 with ha12 | ha45 | ha7 <;>
    rcases hseg b hbT.1 hbT.2.1 hbT.2.2 with hb12 | hb45 | hb7
  · exact absurd (hsame12 a b ha12 hb12) hcol_ne
  · exact handle_ordered a b hab_adj (Or.inl ⟨ha12, by rcases hb45 with h | h; exact Or.inl h; exact Or.inr (Or.inl h)⟩)
  · exact handle_ordered a b hab_adj (Or.inl ⟨ha12, Or.inr (Or.inr hb7)⟩)
  · exact handle_ordered b a hab_adj.symm (Or.inl ⟨hb12, by rcases ha45 with h | h; exact Or.inl h; exact Or.inr (Or.inl h)⟩)
  · exact absurd (hsame45 a b ha45 hb45) hcol_ne
  · exact handle_ordered a b hab_adj (Or.inr ⟨ha45, hb7⟩)
  · exact handle_ordered b a hab_adj.symm (Or.inl ⟨hb12, Or.inr (Or.inr ha7)⟩)
  · exact handle_ordered b a hab_adj.symm (Or.inr ⟨hb45, ha7⟩)
  · exact absurd (hsame7 a b ha7 hb7) hcol_ne

/-- **Main 10/11-vertex Hamiltonian theorem**: Every 1-tough graph `H` on `10` or `11` vertices
with `δ(H) ≥ 3` whose degree-3 vertices form a clique is Hamiltonian. -/
theorem hamiltonian_of_oneTough_D3_clique
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (htough : IsOneTough H)
    (hmin : ∀ v : W, 3 ≤ H.degree v)
    (hD3 : ∀ x y : W, H.degree x < 4 → H.degree y < 4 → x ≠ y → H.Adj x y)
    (hm : Fintype.card W = 10 ∨ Fintype.card W = 11) :
    Nonempty (CycleVec H (Fintype.card W)) := by
  classical
  haveI : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨ℓ, C₀, hmax⟩ := exists_max_cycleVec H
    (exists_cycle_of_minDeg_ge_two H (by omega) (fun v => by have := hmin v; omega))
  have hℓ_le : ℓ ≤ Fintype.card W := by
    have hc := Finset.card_le_card (Finset.subset_univ C₀.verts)
    rwa [C₀.card_verts, Finset.card_univ] at hc
  by_cases hℓ_eq : ℓ = Fintype.card W
  · exact ⟨hℓ_eq ▸ C₀⟩
  · exfalso
    have hℓ_lt : ℓ < Fintype.card W := by omega
    have hσ3_ge : Fintype.card W ≤ 11 := by omega
    have hsigma3 : ∀ x y w : W, x ≠ y → x ≠ w → y ≠ w →
        ¬ H.Adj x y → ¬ H.Adj x w → ¬ H.Adj y w →
        11 ≤ H.degree x + H.degree y + H.degree w := by
      intro x y w hxy hxw hyw hnxy hnxw hnyw
      have hx := hmin x; have hy := hmin y; have hw := hmin w
      by_cases hx4 : H.degree x < 4
      · have hy4 : 4 ≤ H.degree y := by
          by_contra hlt; push Not at hlt; exact hnxy (hD3 x y hx4 hlt hxy)
        have hw4 : 4 ≤ H.degree w := by
          by_contra hlt; push Not at hlt; exact hnxw (hD3 x w hx4 hlt hxw)
        omega
      · by_cases hy4 : H.degree y < 4
        · have hw4 : 4 ≤ H.degree w := by
            by_contra hlt; push Not at hlt; exact hnyw (hD3 y w hy4 hlt hyw)
          omega
        · omega
    have hdom_all : ∀ C : CycleVec H ℓ, ∀ x ∉ C.verts, ∀ y ∉ C.verts, ¬ H.Adj x y := fun C x hx y hy =>
      bmsv_theorem5 H htough (fun a b c h1 h2 h3 h4 h5 h6 =>
        hσ3_ge.trans (hsigma3 a b c h1 h2 h3 h4 h5 h6)) C hmax x y hx hy
    -- Any longest cycle missing a vertex of degree ≥ 4 contradicts `hoa_theorem1` + 1-toughness.
    have hcontra_of_seed : ∀ (C : CycleVec H ℓ) (v₀ : W), v₀ ∉ C.verts → 4 ≤ H.degree v₀ → False := by
      intro C v₀ hv₀ hd4
      obtain ⟨I, hI_indep, hI_card, hNI_card⟩ :=
        hoa_theorem1 H htough hmax hdom_all hℓ_lt hσ3_ge hsigma3 ⟨C, v₀, hv₀, by omega⟩
      have hIne : I.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x₀, hx₀I⟩ := hIne
      have hN_ne : (Finset.univ.filter (fun w : W => ∃ x ∈ I, H.Adj x w)).Nonempty := by
        have hd : 0 < H.degree x₀ := by have := hmin x₀; omega
        rw [← H.card_neighborFinset_eq_degree] at hd
        obtain ⟨y, hy⟩ := Finset.card_pos.mp hd
        exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, x₀, hx₀I, (H.mem_neighborFinset x₀ y).mp hy⟩⟩
      exact not_exists_oneTough_indep_tight H htough I hI_indep hN_ne (Or.inl (by omega))
    -- Pick a vertex `c ∉ C₀.verts`.
    obtain ⟨c, hc⟩ : ∃ c : W, c ∉ C₀.verts := by
      by_contra hall; push Not at hall
      have h := congrArg Finset.card (Finset.eq_univ_iff_forall.mpr hall)
      rw [C₀.card_verts, Finset.card_univ] at h; omega
    by_cases hc4 : 4 ≤ H.degree c
    · exact hcontra_of_seed C₀ c hc hc4
    · have hdegc : H.degree c = 3 := by have := hmin c; omega
      -- Every other vertex `w ≠ c` must lie on `C₀` (else `w ∉ C₀.verts` and `deg w = 3` gives `c ~ w`, contradicting `hdom_all`).
      have hC0_all : ∀ w : W, w ≠ c → w ∈ C₀.verts := by
        intro w hwc
        by_contra hw_out
        by_cases hw4 : 4 ≤ H.degree w
        · exact hcontra_of_seed C₀ w hw_out hw4
        · exact hdom_all C₀ c hc w hw_out (hD3 c w (by omega) (by omega) hwc.symm)
      have hC0_eq : C₀.verts = Finset.univ.erase c := by
        ext w; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun hw hwc => hc (hwc ▸ hw), hC0_all w⟩
      have hℓ_eq_m1 : ℓ = Fintype.card W - 1 := by
        have h := congrArg Finset.card hC0_eq
        rw [C₀.card_verts, Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ] at h
        exact h
      have hℓ910 : ℓ = 9 ∨ ℓ = 10 := by omega
      -- Any `w ≠ c` not adjacent to `c` has degree ≥ 4.
      have hdeg4_of_notAdj : ∀ w : W, w ≠ c → ¬ H.Adj c w → 4 ≤ H.degree w := by
        intro w hwc hna
        by_contra hlt; push Not at hlt
        exact hna (hD3 c w (by omega) hlt hwc.symm)
      -- `N(c)` consists of exactly 3 vertices on `C₀`.
      let Nidx : Finset (Fin ℓ) := Finset.univ.filter (fun i : Fin ℓ => H.Adj c (C₀.f i))
      have hNidx_card : Nidx.card = 3 := by
        have himg : Nidx.image C₀.f = H.neighborFinset c := by
          ext w
          simp only [Nidx, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            H.mem_neighborFinset]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact hi
          · intro hw
            have hwc : w ≠ c := fun h => H.loopless.irrefl c (h ▸ hw)
            obtain ⟨i, hi⟩ := (CycleVec.mem_verts C₀).mp (hC0_all w hwc)
            exact ⟨i, hi.symm ▸ hw, hi⟩
        rw [← Finset.card_image_of_injective Nidx C₀.inj, himg, H.card_neighborFinset_eq_degree, hdegc]
      obtain ⟨i1, i2, i3, h12, h13, h23, hNeq⟩ := Finset.card_eq_three.mp hNidx_card
      have hi1_mem : i1 ∈ Nidx := hNeq ▸ Finset.mem_insert_self i1 _
      have hi1 : H.Adj c (C₀.f i1) := (Finset.mem_filter.mp hi1_mem).2
      -- Rotate `C₀` so `i1` becomes `0`.
      let C1 := C₀.rotate i1
      have hC1_verts : C1.verts = C₀.verts := by
        ext w; rw [CycleVec.mem_verts, CycleVec.mem_verts]
        exact Set.ext_iff.mp (C₀.rotate_range i1) w
      have hc1 : c ∉ C1.verts := hC1_verts ▸ hc
      let Nidx1 : Finset (Fin ℓ) := Finset.univ.filter (fun i : Fin ℓ => H.Adj c (C1.f i))
      have hNidx1_card : Nidx1.card = 3 := by
        have himg : Nidx1.image C1.f = H.neighborFinset c := by
          ext w
          simp only [Nidx1, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            H.mem_neighborFinset]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact hi
          · intro hw
            have hwc : w ≠ c := fun h => H.loopless.irrefl c (h ▸ hw)
            obtain ⟨i, hi⟩ := (CycleVec.mem_verts C1).mp (hC1_verts.symm ▸ hC0_all w hwc)
            exact ⟨i, hi.symm ▸ hw, hi⟩
        rw [← Finset.card_image_of_injective Nidx1 C1.inj, himg, H.card_neighborFinset_eq_degree, hdegc]
      have h0_mem : (⟨0, by omega⟩ : Fin ℓ) ∈ Nidx1 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp [C1, CycleVec.rotate]
        have : (⟨i1.1 % ℓ, Nat.mod_lt _ (by omega)⟩ : Fin ℓ) = i1 := Fin.ext (Nat.mod_eq_of_lt i1.2)
        rwa [this]
      have hN1_erase : (Nidx1.erase ⟨0, by omega⟩).card = 2 := by
        rw [Finset.card_erase_of_mem h0_mem, hNidx1_card]
      obtain ⟨j1, j2, hj12, hNeq1⟩ := Finset.card_eq_two.mp hN1_erase
      -- Order `j1, j2` as `p < q`.
      let p : Fin ℓ := if j1.1 < j2.1 then j1 else j2
      let q : Fin ℓ := if j1.1 < j2.1 then j2 else j1
      have hp_mem : p ∈ Nidx1.erase ⟨0, by omega⟩ := by
        dsimp [p]; split_ifs <;> rw [hNeq1] <;> simp
      have hq_mem : q ∈ Nidx1.erase ⟨0, by omega⟩ := by
        dsimp [q]; split_ifs <;> rw [hNeq1] <;> simp
      have hp_ne0 : p.1 ≠ 0 := fun h => (Finset.mem_erase.mp hp_mem).1 (Fin.ext h)
      have hq_ne0 : q.1 ≠ 0 := fun h => (Finset.mem_erase.mp hq_mem).1 (Fin.ext h)
      have hpq_lt : p.1 < q.1 := by
        have hne : j1.1 ≠ j2.1 := fun h => hj12 (Fin.ext h)
        dsimp [p, q]; split_ifs <;> omega
      have hC1_0 : H.Adj c (C1.f ⟨0, by omega⟩) := (Finset.mem_filter.mp h0_mem).2
      have hC1_p : H.Adj c (C1.f p) := (Finset.mem_filter.mp (Finset.mem_erase.mp hp_mem).2).2
      have hC1_q : H.Adj c (C1.f q) := (Finset.mem_filter.mp (Finset.mem_erase.mp hq_mem).2).2
      have hall_C1 : ∀ w : W, H.Adj c w → w = C1.f ⟨0, by omega⟩ ∨ w = C1.f p ∨ w = C1.f q := by
        intro w hw
        have hwc : w ≠ c := fun h => H.loopless.irrefl c (h ▸ hw)
        obtain ⟨k, hk⟩ := (CycleVec.mem_verts C1).mp (hC1_verts.symm ▸ hC0_all w hwc)
        have hkN : k ∈ Nidx1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.symm ▸ hw⟩
        by_cases hk0 : k = ⟨0, by omega⟩
        · exact Or.inl (hk.symm.trans (congrArg C1.f hk0))
        · have hkE : k ∈ Nidx1.erase ⟨0, by omega⟩ := Finset.mem_erase.mpr ⟨hk0, hkN⟩
          rw [hNeq1, Finset.mem_insert, Finset.mem_singleton] at hkE
          dsimp [p, q]
          split_ifs
          · rcases hkE with rfl | rfl
            · exact Or.inr (Or.inl hk.symm)
            · exact Or.inr (Or.inr hk.symm)
          · rcases hkE with rfl | rfl
            · exact Or.inr (Or.inr hk.symm)
            · exact Or.inr (Or.inl hk.symm)
      -- No consecutive neighbors: all three gaps ≥ 2.
      have hp2 : 2 ≤ p.1 := by
        by_contra hlt
        have hp1 : p = nextIdx (⟨0, by omega⟩ : Fin ℓ) :=
          Fin.ext (by dsimp [nextIdx]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
        exact max_cycle_no_consec_nbr C1 hmax hc1 ⟨0, by omega⟩ hC1_0 (hp1 ▸ hC1_p)
      have hpq2 : p.1 + 2 ≤ q.1 := by
        by_contra hlt
        have hqp1 : q = nextIdx p :=
          Fin.ext (by dsimp [nextIdx]; rw [Nat.mod_eq_of_lt (by have := q.2; omega)]; omega)
        exact max_cycle_no_consec_nbr C1 hmax hc1 p hC1_p (hqp1 ▸ hC1_q)
      have hq2 : q.1 + 2 ≤ ℓ := by
        by_contra hlt
        have h0nq : (⟨0, by omega⟩ : Fin ℓ) = nextIdx q := by
          apply Fin.ext; dsimp [nextIdx]
          have : q.1 + 1 = ℓ := by have := q.2; omega
          rw [this, Nat.mod_self]
        exact max_cycle_no_consec_nbr C1 hmax hc1 q hC1_q (h0nq ▸ hC1_0)
      -- Subcase 1: any gap equals 2 ⇒ swap `c` into the midpoint vertex.
      by_cases hgap2 : p.1 = 2 ∨ q.1 = p.1 + 2 ∨ q.1 + 2 = ℓ
      · rcases hgap2 with hp_eq2 | hq_eqp2 | hq_eqℓ2
        · let mid : Fin ℓ := ⟨1, by omega⟩
          have hprev : prevIdx mid = ⟨0, by omega⟩ := by
            apply Fin.ext; dsimp [prevIdx, mid]; rw [show 1 + (ℓ - 1) = ℓ by omega, Nat.mod_self]
          have hnext : nextIdx mid = p := by
            apply Fin.ext; dsimp [nextIdx, mid]; rw [Nat.mod_eq_of_lt (by omega)]; omega
          let C2 := C1.swapAt c hc1 mid (by rw [hprev]; exact hC1_0.symm) (by rw [hnext]; exact hC1_p)
          have hmiss : C1.f mid ∉ C2.verts := by
            rw [CycleVec.swapAt_verts]; simp [Finset.mem_insert, Finset.mem_erase]
            exact fun h => hc1 (h.symm ▸ (CycleVec.mem_verts C1).mpr ⟨mid, rfl⟩)
          have hna : ¬ H.Adj c (C1.f mid) := fun hadj =>
            max_cycle_no_consec_nbr C1 hmax hc1 ⟨0, by omega⟩ hC1_0
              (by convert hadj using 2; apply Fin.ext; dsimp [nextIdx, mid]; exact Nat.mod_eq_of_lt (by omega))
          have hne : C1.f mid ≠ c := fun h => hc1 (h ▸ (CycleVec.mem_verts C1).mpr ⟨mid, rfl⟩)
          exact hcontra_of_seed C2 (C1.f mid) hmiss (hdeg4_of_notAdj _ hne hna)
        · let mid : Fin ℓ := ⟨p.1 + 1, by have := q.2; omega⟩
          have hprev : prevIdx mid = p := by
            apply Fin.ext; dsimp [prevIdx, mid]
            rw [show p.1 + 1 + (ℓ - 1) = p.1 + ℓ by omega, Nat.add_mod_right, Nat.mod_eq_of_lt p.2]
          have hnext : nextIdx mid = q := by
            apply Fin.ext; dsimp [nextIdx, mid]
            rw [Nat.mod_eq_of_lt (by have := q.2; omega)]; omega
          let C2 := C1.swapAt c hc1 mid (by rw [hprev]; exact hC1_p.symm) (by rw [hnext]; exact hC1_q)
          have hmiss : C1.f mid ∉ C2.verts := by
            rw [CycleVec.swapAt_verts]; simp [Finset.mem_insert, Finset.mem_erase]
            exact fun h => hc1 (h.symm ▸ (CycleVec.mem_verts C1).mpr ⟨mid, rfl⟩)
          have hna : ¬ H.Adj c (C1.f mid) := fun hadj =>
            max_cycle_no_consec_nbr C1 hmax hc1 p hC1_p
              (by convert hadj using 2; apply Fin.ext; dsimp [nextIdx, mid]; exact Nat.mod_eq_of_lt (by have := q.2; omega))
          have hne : C1.f mid ≠ c := fun h => hc1 (h ▸ (CycleVec.mem_verts C1).mpr ⟨mid, rfl⟩)
          exact hcontra_of_seed C2 (C1.f mid) hmiss (hdeg4_of_notAdj _ hne hna)
        · let mid : Fin ℓ := ⟨q.1 + 1, by omega⟩
          have hprev : prevIdx mid = q := by
            apply Fin.ext; dsimp [prevIdx, mid]
            rw [show q.1 + 1 + (ℓ - 1) = q.1 + ℓ by omega, Nat.add_mod_right, Nat.mod_eq_of_lt q.2]
          have hnext : nextIdx mid = ⟨0, by omega⟩ := by
            apply Fin.ext; dsimp [nextIdx, mid]
            rw [show q.1 + 1 + 1 = ℓ by omega, Nat.mod_self]
          let C2 := C1.swapAt c hc1 mid (by rw [hprev]; exact hC1_q.symm) (by rw [hnext]; exact hC1_0)
          have hmiss : C1.f mid ∉ C2.verts := by
            rw [CycleVec.swapAt_verts]; simp [Finset.mem_insert, Finset.mem_erase]
            exact fun h => hc1 (h.symm ▸ (CycleVec.mem_verts C1).mpr ⟨mid, rfl⟩)
          have hna : ¬ H.Adj c (C1.f mid) := fun hadj =>
            max_cycle_no_consec_nbr C1 hmax hc1 q hC1_q
              (by convert hadj using 2; apply Fin.ext; dsimp [nextIdx, mid]; exact Nat.mod_eq_of_lt (by omega))
          have hne : C1.f mid ≠ c := fun h => hc1 (h ▸ (CycleVec.mem_verts C1).mpr ⟨mid, rfl⟩)
          exact hcontra_of_seed C2 (C1.f mid) hmiss (hdeg4_of_notAdj _ hne hna)
      · -- Subcase 2: all three gaps ≥ 3 ⇒ normalize to `{0, 3, 6}` and use 1-toughness.
        have hp3 : 3 ≤ p.1 := by omega
        have hpq3 : p.1 + 3 ≤ q.1 := by omega
        have hq3 : q.1 + 3 ≤ ℓ := by omega
        obtain ⟨D, hDv, hD0, hD3, hD6, hDNc⟩ :=
          normalize_036 C1 hℓ910 hc1 hp3 hpq3 hq3 hC1_0 hC1_p hC1_q hall_C1
        have hD_all : ∀ w : W, w ≠ c → w ∈ D.verts := fun w hwc => by
          rw [hDv, hC1_verts]; exact hC0_all w hwc
        obtain ⟨C', v₀, hv₀, hv₀_ne, hna⟩ :=
          exists_swap_from_036 htough hℓ910 D hmax (hDv ▸ hc1) hD_all hD0 hD3 hD6 hDNc
        exact hcontra_of_seed C' v₀ hv₀ (hdeg4_of_notAdj v₀ hv₀_ne hna)

/-! ## Part 3 — Unconditional `hOneTough` closure for `n = 11` and `n = 12` -/

/-- Adding a single missing edge `{a, b}` to a simple graph `H`. -/
private def addEdgeGraph (H : SimpleGraph W) (a b : W) (hab : a ≠ b) : SimpleGraph W where
  Adj u v := H.Adj u v ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a)
  symm := ⟨fun u v h => by
    rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  loopless := ⟨fun u h => by
    rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact H.loopless.irrefl u h
    · exact hab h
    · exact hab h.symm⟩

private lemma addEdgeGraph_deg_a (H : SimpleGraph W) [DecidableRel H.Adj]
    (a b : W) (hab : a ≠ b) (hna : ¬ H.Adj a b) :
    (addEdgeGraph H a b hab).degree a = H.degree a + 1 := by
  classical
  let G' := addEdgeGraph H a b hab
  rw [← G'.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
  have heq : G'.neighborFinset a = insert b (H.neighborFinset a) := by
    ext v
    simp only [G', addEdgeGraph, SimpleGraph.mem_neighborFinset, Finset.mem_insert]
    constructor
    · rintro (h | ⟨_, rfl⟩ | ⟨h, _⟩)
      · exact Or.inr h
      · exact Or.inl rfl
      · exact absurd h hab
    · rintro (rfl | h)
      · exact Or.inr (Or.inl ⟨trivial, rfl⟩)
      · exact Or.inl h
  have hb_not : b ∉ H.neighborFinset a := by
    rw [H.mem_neighborFinset]; exact hna
  rw [heq, Finset.card_insert_of_notMem hb_not]

private lemma addEdgeGraph_deg_b (H : SimpleGraph W) [DecidableRel H.Adj]
    (a b : W) (hab : a ≠ b) (hna : ¬ H.Adj a b) :
    (addEdgeGraph H a b hab).degree b = H.degree b + 1 := by
  classical
  let G' := addEdgeGraph H a b hab
  rw [← G'.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
  have heq : G'.neighborFinset b = insert a (H.neighborFinset b) := by
    ext v
    simp only [G', addEdgeGraph, SimpleGraph.mem_neighborFinset, Finset.mem_insert]
    constructor
    · rintro (h | ⟨h, _⟩ | ⟨_, rfl⟩)
      · exact Or.inr h
      · exact absurd h.symm hab
      · exact Or.inl rfl
    · rintro (rfl | h)
      · exact Or.inr (Or.inr ⟨trivial, rfl⟩)
      · exact Or.inl h
  have ha_not : a ∉ H.neighborFinset b := by
    rw [H.mem_neighborFinset]; exact fun h => hna h.symm
  rw [heq, Finset.card_insert_of_notMem ha_not]

omit [DecidableEq W] in
private lemma addEdgeGraph_deg_other (H : SimpleGraph W) [DecidableRel H.Adj]
    (a b : W) (hab : a ≠ b) (v : W) (hva : v ≠ a) (hvb : v ≠ b) :
    (addEdgeGraph H a b hab).degree v = H.degree v := by
  classical
  let G' := addEdgeGraph H a b hab
  rw [← G'.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
  have heq : G'.neighborFinset v = H.neighborFinset v := by
    ext w
    simp only [G', addEdgeGraph, SimpleGraph.mem_neighborFinset]
    exact ⟨fun h => by rcases h with h | ⟨h, _⟩ | ⟨h, _⟩; exact h; exact absurd h hva; exact absurd h hvb,
      Or.inl⟩
  rw [heq]

/-- Degree of `v` in `G - z` equals `G.degree v.1` when `¬ G.Adj z v.1`. -/
private lemma delZ_degree_eq_of_not_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (v : ({v : V | v ≠ z} : Set V)) (hna : ¬ G.Adj z v.1) :
    (G.induce {v : V | v ≠ z}).degree v = G.degree v.1 := by
  classical
  let H := G.induce {v : V | v ≠ z}
  rw [← H.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
  · intro w hw
    exact (G.mem_neighborFinset v.1 w.1).mpr ((H.mem_neighborFinset v w).mp hw)
  · intro w1 _ w2 _ h; exact Subtype.ext h
  · intro y hy
    have hadj : G.Adj v.1 y := (G.mem_neighborFinset v.1 y).mp hy
    have hyz : y ≠ z := fun h => hna (h ▸ hadj.symm)
    exact ⟨⟨y, hyz⟩, (H.mem_neighborFinset v ⟨y, hyz⟩).mpr hadj, rfl⟩

/-- **Unconditional `hOneTough` closure for `n = 11` and `n = 12`** (`s = 4`, no `hLs` needed). -/
theorem delZ_s4_oneTough_n11_n12 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V)
    (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4)
    (hn : Fintype.card V = 11 ∨ Fintype.card V = 12)
    (htough : IsOneTough (G.induce {v : V | v ≠ z})) :
    IsTraceable G := by
  classical
  let W := ({v : V | v ≠ z} : Set V)
  let H : SimpleGraph W := G.induce {v : V | v ≠ z}
  have hm_eq : Fintype.card W = Fintype.card V - 1 := by
    dsimp [W]
    rw [Fintype.card_of_subtype (Finset.univ.erase z) (by simp),
        Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]
  have hm : Fintype.card W = 10 ∨ Fintype.card W = 11 := by omega
  have hminH : ∀ v : W, 3 ≤ H.degree v := fun v => by
    have := delZ_degree_ge G z (s := 4) hrest v; omega
  -- Every vertex with `H.degree v < 4` is adjacent to `z` in `G`.
  have hD3_adj_z : ∀ v : W, H.degree v < 4 → G.Adj z v.1 := by
    intro v hv
    by_contra hna
    have heq : H.degree v = G.degree v.1 := delZ_degree_eq_of_not_adj G z v hna
    have h4 := hrest v.1 v.2
    omega
  let D3 : Finset W := Finset.univ.filter (fun v : W => H.degree v < 4)
  have hD3_card : D3.card ≤ 3 := by
    have hsub : D3.image Subtype.val ⊆ G.neighborFinset z := by
      intro w hw
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
      exact (G.mem_neighborFinset z v.1).mpr (hD3_adj_z v (Finset.mem_filter.mp hv).2)
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Subtype.val_injective, G.card_neighborFinset_eq_degree] at h1
    omega
  by_cases hex : ∃ a ∈ D3, ∃ b ∈ D3, a ≠ b ∧ ¬ H.Adj a b
  · obtain ⟨a, haD3, b, hbD3, hab, hna⟩ := hex
    let Gstar : SimpleGraph W := addEdgeGraph H a b hab
    have htough' : IsOneTough Gstar := isOneTough_mono (fun _ _ h => Or.inl h) htough
    have hmin' : ∀ v : W, 3 ≤ Gstar.degree v := by
      intro v
      by_cases hva : v = a
      · rw [hva, addEdgeGraph_deg_a H a b hab hna]; have := hminH a; omega
      · by_cases hvb : v = b
        · rw [hvb, addEdgeGraph_deg_b H a b hab hna]; have := hminH b; omega
        · rw [addEdgeGraph_deg_other H a b hab v hva hvb]; exact hminH v
    have hD3'_sub : Finset.univ.filter (fun v : W => Gstar.degree v < 4) ⊆ (D3.erase a).erase b := by
      intro v hv
      have hlt : Gstar.degree v < 4 := (Finset.mem_filter.mp hv).2
      have hva : v ≠ a := by
        intro h; rw [h, addEdgeGraph_deg_a H a b hab hna] at hlt
        have := hminH a; omega
      have hvb : v ≠ b := by
        intro h; rw [h, addEdgeGraph_deg_b H a b hab hna] at hlt
        have := hminH b; omega
      rw [addEdgeGraph_deg_other H a b hab v hva hvb] at hlt
      exact Finset.mem_erase.mpr ⟨hvb, Finset.mem_erase.mpr ⟨hva, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hlt⟩⟩⟩
    have hD3'_card : (Finset.univ.filter (fun v : W => Gstar.degree v < 4)).card ≤ 1 := by
      have h1 := Finset.card_le_card hD3'_sub
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hbD3⟩),
          Finset.card_erase_of_mem haD3] at h1
      omega
    have hD3' : ∀ x y : W, Gstar.degree x < 4 → Gstar.degree y < 4 → x ≠ y → Gstar.Adj x y := by
      intro x y hx hy hxy
      exfalso
      have hx' : x ∈ Finset.univ.filter (fun v : W => Gstar.degree v < 4) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
      have hy' : y ∈ Finset.univ.filter (fun v : W => Gstar.degree v < 4) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩
      have hpair : ({x, y} : Finset W) ⊆ Finset.univ.filter (fun v : W => Gstar.degree v < 4) := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
      have h2 := Finset.card_le_card hpair
      rw [Finset.card_pair hxy] at h2
      omega
    obtain ⟨C⟩ := hamiltonian_of_oneTough_D3_clique Gstar htough' hmin' hD3' hm
    have hza : G.Adj z a.1 := hD3_adj_z a (Finset.mem_filter.mp haD3).2
    have hzb : G.Adj z b.1 := hD3_adj_z b (Finset.mem_filter.mp hbD3).2
    exact isTraceable_of_hamCycle_delZ_addEdge G hConn z a.1 b.1 hza hzb Gstar
      (fun u v huv => by
        rcases huv with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)) C
  · -- `D3` is already a clique in `H`.
    have hD3_clique : ∀ x y : W, H.degree x < 4 → H.degree y < 4 → x ≠ y → H.Adj x y := by
      intro x y hx hy hxy
      by_contra hna
      exact hex ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩,
        y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩, hxy, hna⟩
    obtain ⟨C⟩ := hamiltonian_of_oneTough_D3_clique H htough hminH hD3_clique hm
    exact isTraceable_of_hamCycle_delZ G hConn z C

/-- Reduction of the `hOneTough` socket on `11 ≤ n ≤ 16` to `13 ≤ n ≤ 16`. -/
theorem delZ_s4_oneTough_11to16_of_13to16 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V)
    (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4)
    (hn1 : 11 ≤ Fintype.card V) (hn2 : Fintype.card V ≤ 16)
    (htough : IsOneTough (G.induce {v : V | v ≠ z}))
    (h13to16 : 13 ≤ Fintype.card V → IsTraceable G) :
    IsTraceable G := by
  by_cases hle12 : Fintype.card V ≤ 12
  · exact delZ_s4_oneTough_n11_n12 G hConn z hrest hdz (by omega) htough
  · exact h13to16 (by omega)

#print axioms WOWII190.hamiltonian_of_oneTough_D3_clique
#print axioms WOWII190.delZ_s4_oneTough_n11_n12
#print axioms WOWII190.delZ_s4_oneTough_11to16_of_13to16

end WOWII190
