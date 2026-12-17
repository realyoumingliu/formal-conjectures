import WOWII190.R38_S4_OneTough_12to16
import WOWII190.R39_Seed_Helpers
import WOWII190.R40_S5_OneTough_16_17

set_option maxHeartbeats 1200000

/-!
# `R40_S4_OneTough_13to15.lean` — Unconditional `s = 4, IsOneTough (G - z), 13 ≤ n ≤ 15` Closure (0 sorry)

Closes the entire `s = 4, IsOneTough (G - z), 13 ≤ n ≤ 15` block via two clean engines:
1. **`n = 13` (`delZ_s4_n13_oneTough_uncond`, doesn't even need `Ls G < 8`!)**:
   - `hamCycle_of_oneTough_minDeg4_le12`: any 1-tough graph `H` on `m = 12` vertices with `δ(H) ≥ 4`
     is Hamiltonian (`bmsv_theorem5` + `hoa_theorem1`).
   - `isTraceable_of_hamCycle_delZ_addStarAtX`: if `H` is `G - z` plus fake edges all incident to a
     single vertex `x` with their other endpoints in `N_G(z)`, then any Hamiltonian cycle of `H`
     yields a Hamiltonian path of `G` (uses `0, 1,` or `2` fake edges at `x`; if `2`, replace `x`
     with `z` to get a cycle of `G` missing only `x`, then attach `x` via any neighbor of `x`!).
   - Split on `L = {v ∈ G - z : deg_{G-z}(v) = 3}` (`|L| ≤ d_z ≤ 3`):
     * `|L| = 0`: `δ(G - z) ≥ 4` directly.
     * `|L| = 3` and `L` independent: `contractStar(G - z, a)` has `δ ≥ 4` ⇒ Ham cycle ⇒ `IsTraceable G`.
     * Otherwise (`|L| ≤ 2`, or `|L| = 3` with an edge in `L`): `|L ∪ N_{G-z}(L)| ≤ 10 < 12`, so
       there exists `x ∈ (G - z) \ L` non-adjacent to every `v ∈ L`; adding the star at `x` to `L`
       gives `δ ≥ 4` ⇒ Ham cycle ⇒ `IsTraceable G`!
2. **`n = 14, 15` (`delZ_s4_ls_ge_8_of_ge_14`)**:
   - Two-round pure integer potential `Ψ(T) = 3 |L(T)| - 2 |I(T)|` + double-star bootstrap
     (analogous to `delZ_ls_ge_two_s_of_ge_3s_add_1` in `R40_S5_OneTough_16_17`), proving
     `(8 : ℝ) ≤ Ls G` whenever `14 ≤ |V|`, `G.Connected`, `(G - z).Connected`, `∀ v ≠ z, 4 ≤ deg v`.

0 sorry, 0 custom axioms, no `native_decide`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Section 1: `n = 13` (`|G - z| = 12`, 1-tough) Unconditional Closure -/

/-- Any 1-tough graph `H` on `m ≤ 12` (`3 ≤ m`) vertices with `δ(H) ≥ 4` has a Hamiltonian cycle. -/
private lemma hamCycle_of_oneTough_minDeg4_le12 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hmin : ∀ v : W, 4 ≤ H.degree v)
    (hm_lo : 3 ≤ Fintype.card W) (hm_hi : Fintype.card W ≤ 12)
    (htough : IsOneTough H) :
    Nonempty (CycleVec H (Fintype.card W)) := by
  classical
  haveI : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨ℓ, C₀, hmax⟩ := exists_max_cycleVec H (exists_cycle_of_minDeg_ge2 H (fun v => by have := hmin v; omega))
  have hℓ_le : ℓ ≤ Fintype.card W := by
    have hc := Finset.card_le_card (Finset.subset_univ C₀.verts)
    rwa [C₀.card_verts, Finset.card_univ] at hc
  by_cases hℓ_eq : ℓ = Fintype.card W
  · exact ⟨hℓ_eq ▸ C₀⟩
  · exfalso
    have hℓ_lt : ℓ < Fintype.card W := by omega
    obtain ⟨v₀, hv₀⟩ : ∃ v₀ : W, v₀ ∉ C₀.verts := by
      by_contra hall; push Not at hall
      have hc := congrArg Finset.card (Finset.eq_univ_iff_forall.mpr hall)
      rw [C₀.card_verts, Finset.card_univ] at hc; omega
    have hσ3_ge : Fintype.card W ≤ 3 * 4 := by omega
    have hsigma3 : ∀ x y w : W, x ≠ y → x ≠ w → y ≠ w →
        ¬ H.Adj x y → ¬ H.Adj x w → ¬ H.Adj y w →
        3 * 4 ≤ H.degree x + H.degree y + H.degree w := by
      intro x y w _ _ _ _ _ _; have hx := hmin x; have hy := hmin y; have hw := hmin w; omega
    have hdom_all : ∀ C : CycleVec H ℓ, ∀ x ∉ C.verts, ∀ y ∉ C.verts, ¬ H.Adj x y := fun C x hx y hy =>
      bmsv_theorem5 H htough (fun a b c h1 h2 h3 h4 h5 h6 => hσ3_ge.trans (hsigma3 a b c h1 h2 h3 h4 h5 h6)) C hmax x y hx hy
    obtain ⟨I, hI_indep, hI_card, hNI_card⟩ :=
      hoa_theorem1 H htough hmax hdom_all hℓ_lt hσ3_ge hsigma3
        ⟨C₀, v₀, hv₀, by have := hmin v₀; omega⟩
    have hIne : I.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x₀, hx₀I⟩ := hIne
    have hN_ne : (Finset.univ.filter (fun w : W => ∃ x ∈ I, H.Adj x w)).Nonempty := by
      have hd : 0 < H.degree x₀ := by have := hmin x₀; omega
      rw [← H.card_neighborFinset_eq_degree] at hd
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hd
      exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, x₀, hx₀I, (H.mem_neighborFinset x₀ y).mp hy⟩⟩
    exact not_exists_oneTough_indep_tight H htough I hI_indep hN_ne (Or.inl (by omega))

/-- Build `IsTraceable G` from an injective `h : Fin n → V` (`n = |V| ≥ 1`) with consecutive edges. -/
private lemma isTraceable_of_fin_path_s4 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (hn : n = Fintype.card V) (h : Fin n → V) (hinj : Function.Injective h)
    (hadj : ∀ t : Fin (n - 1), G.Adj (h ⟨t.1, by omega⟩) (h ⟨t.1 + 1, by omega⟩)) :
    IsTraceable G := by
  have hn1 : 1 ≤ n := by have := Fintype.one_lt_card (α := V); omega
  let P : PathVec G (n - 1) := {
    f := fun t => h ⟨t.1, by omega⟩
    inj := fun t₁ t₂ heq => Fin.ext (by have := congrArg Fin.val (hinj heq); dsimp at this; omega)
    adj := fun t => hadj t
  }
  exact ⟨P.f 0, P.f (Fin.last (n - 1)), PathVec.toWalkAux (n - 1) P.f P.adj,
    P.isHamiltonian_of_card_eq (by omega)⟩

/-- **Star-at-`x` Hamiltonian Cycle → Traceable** (0 sorry):
    If `H` is a supergraph of `G - z` whose ONLY fake edges connect a single vertex `x` (`x ≠ z`)
    to neighbors of `z`, and `H` has a Hamiltonian cycle `C` (`m = |V| - 1 ≥ 3`), and `G` is connected,
    then `IsTraceable G`! -/
private lemma isTraceable_of_hamCycle_delZ_addStarAtX [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hConn : G.Connected)
    (z x : V) (hxz : x ≠ z) (hxdeg : 1 ≤ G.degree x)
    (H : SimpleGraph ({v : V | v ≠ z} : Set V))
    (hH : ∀ u w : ({v : V | v ≠ z} : Set V), H.Adj u w →
      G.Adj u.1 w.1 ∨ (u.1 = x ∧ G.Adj z w.1) ∨ (w.1 = x ∧ G.Adj z u.1))
    {m : ℕ} (hm : m + 1 = Fintype.card V) (C : CycleVec H m) :
    IsTraceable G := by
  classical
  have hm3 : 3 ≤ m := C.hm
  have hm_eq : m = Fintype.card ({v : V | v ≠ z} : Set V) := by
    have hcard : Fintype.card ({v : V | v ≠ z} : Set V) = Fintype.card V - 1 := by
      rw [Fintype.card_of_subtype (Finset.univ.erase z) (fun a => by simp),
          Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]
    omega
  have hall_C : ∀ w : ({v : V | v ≠ z} : Set V), w ∈ C.verts := by
    have huniv : C.verts = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [C.card_verts]; omega)
    intro w; rw [huniv]; exact Finset.mem_univ w
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, C.f i₀ = ⟨x, hxz⟩ := by
    have hx_mem : (⟨x, hxz⟩ : ({v : V | v ≠ z} : Set V)) ∈ C.verts := hall_C ⟨x, hxz⟩
    rw [CycleVec.mem_verts] at hx_mem; exact hx_mem
  have hne_prev : prevIdx i₀ ≠ i₀ := by
    intro h; have hv := congrArg Fin.val h; dsimp [prevIdx] at hv
    by_cases h0 : i₀.1 = 0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)] at hv; omega
    · have : i₀.1 + (m - 1) = m + (i₀.1 - 1) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hne_next : nextIdx i₀ ≠ i₀ := by
    intro h; have hv := congrArg Fin.val h; dsimp [nextIdx] at hv
    by_cases hlt : i₀.1 + 1 < m
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have : i₀.1 + 1 = m := by omega
      rw [this, Nat.mod_self] at hv; omega
  -- Every cycle edge NOT incident to `i₀` is a real edge of `G`!
  have hreal_other : ∀ i : Fin m, i ≠ i₀ → nextIdx i ≠ i₀ → G.Adj (C.f i).1 (C.f (nextIdx i)).1 := by
    intro i hi1 hi2
    rcases hH _ _ (C.adj i) with hreal | ⟨hx1, _⟩ | ⟨hx2, _⟩
    · exact hreal
    · exact absurd (C.inj (by rw [hi₀]; exact Subtype.ext hx1)) hi1
    · exact absurd (C.inj (by rw [hi₀]; exact Subtype.ext hx2)) hi2
  -- Check the two edges incident to `i₀`: `e_prev = (prevIdx i₀, i₀)` and `e_next = (i₀, nextIdx i₀)`!
  by_cases hp : G.Adj (C.f (prevIdx i₀)).1 (C.f i₀).1
  · by_cases hn : G.Adj (C.f i₀).1 (C.f (nextIdx i₀)).1
    · -- **0 fake edges**: `C` is a Hamiltonian cycle of `G - z`!
      let C_G : CycleVec (G.induce {v : V | v ≠ z}) (Fintype.card ({v : V | v ≠ z} : Set V)) := {
        hm := hm_eq ▸ hm3
        f := fun i => C.f ⟨i.1, by omega⟩
        inj := fun i j hij => Fin.ext (by have := congrArg Fin.val (C.inj hij); dsimp at this; exact this)
        adj := fun i => by
          have hi_lt : (i.1 + 1) % Fintype.card ({v : V | v ≠ z} : Set V) < m := by
            have := Nat.mod_lt (i.1 + 1) (show 0 < Fintype.card ({v : V | v ≠ z} : Set V) by omega); omega
          change G.Adj (C.f ⟨i.1, by omega⟩).1 (C.f ⟨(i.1 + 1) % Fintype.card ({v : V | v ≠ z} : Set V), hi_lt⟩).1
          have hnxt : (⟨(i.1 + 1) % Fintype.card ({v : V | v ≠ z} : Set V), hi_lt⟩ : Fin m) =
              nextIdx ⟨i.1, by omega⟩ := Fin.ext (by dsimp [nextIdx]; rw [hm_eq])
          rw [hnxt]
          set j : Fin m := ⟨i.1, by omega⟩
          by_cases hj1 : j = i₀
          · rw [hj1]; exact hn
          · by_cases hj2 : nextIdx j = i₀
            · have hj_prev : j = prevIdx i₀ := by rw [← hj2, prevIdx_nextIdx (by omega)]
              rw [hj2, hj_prev]; exact hp
            · exact hreal_other j hj1 hj2
      }
      exact isTraceable_of_hamCycle_delZ G hConn z C_G
    · -- **1 fake edge `(i₀, nextIdx i₀)`**: open `C` after `i₀`, prepend `z` before `nextIdx i₀`!
      have hzn : G.Adj z (C.f (nextIdx i₀)).1 := by
        rcases hH _ _ (C.adj i₀) with hreal | ⟨_, hz2⟩ | ⟨hx2, _⟩
        · exact absurd hreal hn
        · exact hz2
        · exact absurd (C.inj (by rw [hi₀]; exact Subtype.ext hx2)) hne_next
      let g : Fin m → V := fun j => (C.f (shiftFwd (by omega : 0 < m) (nextIdx i₀) j.1)).1
      let h : Fin (m + 1) → V := fun t => if ht : t.1 = 0 then z else g ⟨t.1 - 1, by omega⟩
      have hshift_inj : ∀ j₁ j₂ : Fin m, shiftFwd (by omega : 0 < m) (nextIdx i₀) j₁.1 =
          shiftFwd (by omega : 0 < m) (nextIdx i₀) j₂.1 → j₁ = j₂ := by
        intro j₁ j₂ heq
        have hv := congrArg Fin.val heq; dsimp [shiftFwd] at hv
        have h1 : (nextIdx i₀).1 < m := (nextIdx i₀).2
        have h2 : j₁.1 < m := j₁.2; have h3 : j₂.1 < m := j₂.2
        apply Fin.ext
        by_cases c1 : (nextIdx i₀).1 + j₁.1 < m <;> by_cases c2 : (nextIdx i₀).1 + j₂.1 < m
        · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hv; omega
        · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt c2] at hv; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
      have hshift_next : ∀ j : ℕ, j + 1 < m →
          nextIdx (shiftFwd (by omega : 0 < m) (nextIdx i₀) j) =
          shiftFwd (by omega : 0 < m) (nextIdx i₀) (j + 1) := by
        intro j _; apply Fin.ext; dsimp [nextIdx, shiftFwd]
        rw [Nat.mod_add_mod, add_assoc]
      have hshift_ne_i0 : ∀ j : ℕ, j + 1 < m →
          shiftFwd (by omega : 0 < m) (nextIdx i₀) j ≠ i₀ := by
        intro j hj heq
        have h0 : shiftFwd (by omega : 0 < m) (nextIdx i₀) (m - 1) = i₀ := by
          apply Fin.ext; dsimp [shiftFwd, nextIdx]
          rw [Nat.mod_add_mod]
          by_cases hi : i₀.1 + 1 < m
          · have : i₀.1 + 1 + (m - 1) = i₀.1 + m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i₀.2]
          · have hi_eq : i₀.1 = m - 1 := by omega
            rw [hi_eq]; have : m - 1 + 1 + (m - 1) = m + (m - 1) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have := hshift_inj ⟨j, by omega⟩ ⟨m - 1, by omega⟩ (heq.trans h0.symm)
        have := congrArg Fin.val this; dsimp at this; omega
      refine isTraceable_of_fin_path_s4 G hm h (fun t₁ t₂ heq => ?_) (fun t => ?_)
      · dsimp only [h] at heq
        by_cases h1 : t₁.1 = 0 <;> by_cases h2 : t₂.1 = 0
        · exact Fin.ext (by omega)
        · rw [dif_pos h1, dif_neg h2] at heq
          exact absurd heq.symm (C.f _).2
        · rw [dif_neg h1, dif_pos h2] at heq
          exact absurd heq (C.f _).2
        · rw [dif_neg h1, dif_neg h2] at heq
          have hj := hshift_inj ⟨t₁.1 - 1, by omega⟩ ⟨t₂.1 - 1, by omega⟩ (C.inj (Subtype.ext heq))
          have := congrArg Fin.val hj; dsimp at this; exact Fin.ext (by omega)
      · dsimp only [h]
        by_cases ht0 : t.1 = 0
        · rw [dif_pos ht0, dif_neg (by omega)]
          have h0 : shiftFwd (by omega : 0 < m) (nextIdx i₀) (t.1 + 1 - 1) = nextIdx i₀ := by
            apply Fin.ext; dsimp [shiftFwd]; simp only [ht0, Nat.add_zero]
            exact Nat.mod_eq_of_lt (nextIdx i₀).2
          dsimp only [g]; rw [h0]; exact hzn
        · rw [dif_neg ht0, dif_neg (by omega)]
          dsimp only [g]
          set j := t.1 - 1
          have hj : j + 1 < m := by omega
          rw [show t.1 + 1 - 1 = j + 1 by omega, ← hshift_next j hj]
          set k := shiftFwd (by omega : 0 < m) (nextIdx i₀) j
          have hk1 : k ≠ i₀ := hshift_ne_i0 j hj
          by_cases hk2 : nextIdx k = i₀
          · have hk_prev : k = prevIdx i₀ := by rw [← hk2, prevIdx_nextIdx (by omega)]
            rw [hk2, hk_prev]; exact hp
          · exact hreal_other k hk1 hk2
  · -- `e_prev = (prevIdx i₀, i₀)` is FAKE!
    have hzp : G.Adj z (C.f (prevIdx i₀)).1 := by
      rcases hH _ _ (C.adj (prevIdx i₀)) with hreal | ⟨hx1, _⟩ | ⟨_, hz1⟩
      · change G.Adj (C.f (prevIdx i₀)).1 (C.f (nextIdx (prevIdx i₀))).1 at hreal
        rw [nextIdx_prevIdx (by omega)] at hreal; exact absurd hreal hp
      · exact absurd (C.inj (by rw [hi₀]; exact Subtype.ext hx1)) hne_prev
      · exact hz1
    by_cases hn : G.Adj (C.f i₀).1 (C.f (nextIdx i₀)).1
    · -- **1 fake edge `(prevIdx i₀, i₀)`**: walk `i₀ → nextIdx i₀ → ... → prevIdx i₀ → z`!
      let g : Fin m → V := fun j => (C.f (shiftFwd (by omega : 0 < m) i₀ j.1)).1
      let h : Fin (m + 1) → V := fun t => if ht : t.1 < m then g ⟨t.1, ht⟩ else z
      have hshift_inj : ∀ j₁ j₂ : Fin m, shiftFwd (by omega : 0 < m) i₀ j₁.1 =
          shiftFwd (by omega : 0 < m) i₀ j₂.1 → j₁ = j₂ := by
        intro j₁ j₂ heq
        have hv := congrArg Fin.val heq; dsimp [shiftFwd] at hv
        have h1 : i₀.1 < m := i₀.2; have h2 : j₁.1 < m := j₁.2; have h3 : j₂.1 < m := j₂.2
        apply Fin.ext
        by_cases c1 : i₀.1 + j₁.1 < m <;> by_cases c2 : i₀.1 + j₂.1 < m
        · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hv; omega
        · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt c2] at hv; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
      have hshift_next : ∀ j : ℕ, j + 1 < m →
          nextIdx (shiftFwd (by omega : 0 < m) i₀ j) = shiftFwd (by omega : 0 < m) i₀ (j + 1) := by
        intro j _; apply Fin.ext; dsimp [nextIdx, shiftFwd]; rw [Nat.mod_add_mod, add_assoc]
      have hlast : shiftFwd (by omega : 0 < m) i₀ (m - 1) = prevIdx i₀ := by
        apply Fin.ext; dsimp [shiftFwd, prevIdx]
      refine isTraceable_of_fin_path_s4 G hm h (fun t₁ t₂ heq => ?_) (fun t => ?_)
      · dsimp only [h] at heq
        by_cases h1 : t₁.1 < m <;> by_cases h2 : t₂.1 < m
        · rw [dif_pos h1, dif_pos h2] at heq
          have hj := hshift_inj ⟨t₁.1, h1⟩ ⟨t₂.1, h2⟩ (C.inj (Subtype.ext heq))
          have := congrArg Fin.val hj; dsimp at this; exact Fin.ext this
        · rw [dif_pos h1, dif_neg h2] at heq; exact absurd heq (C.f _).2
        · rw [dif_neg h1, dif_pos h2] at heq; exact absurd heq.symm (C.f _).2
        · exact Fin.ext (by omega)
      · dsimp only [h]
        by_cases hlast_t : t.1 + 1 < m
        · rw [dif_pos (by omega : t.1 < m), dif_pos hlast_t]
          dsimp only [g]; rw [← hshift_next t.1 hlast_t]
          set k := shiftFwd (by omega : 0 < m) i₀ t.1
          by_cases hk1 : k = i₀
          · rw [hk1]; exact hn
          · have hk2 : nextIdx k ≠ i₀ := by
              intro hki0
              have hk_prev : k = prevIdx i₀ := by rw [← hki0, prevIdx_nextIdx (by omega)]
              have := hshift_inj ⟨t.1, by omega⟩ ⟨m - 1, by omega⟩ (hk_prev.trans hlast.symm)
              have := congrArg Fin.val this; dsimp at this; omega
            exact hreal_other k hk1 hk2
        · have ht_eq : t.1 = m - 1 := by omega
          rw [dif_pos (by omega : t.1 < m), dif_neg (by omega : ¬ t.1 + 1 < m)]
          dsimp only [g]; rw [ht_eq, hlast]; exact hzp.symm
    · -- **BOTH fake edges `(prevIdx i₀, i₀)` AND `(i₀, nextIdx i₀)`**:
      -- Replace `x` at `i₀` by `z` to get a cycle `C'` of `G` of length `m` missing ONLY `x`,
      -- then pick ANY neighbor `w` of `x` (`w ∈ C'`), open `C'` at `w`, and prepend `x`!
      have hzn : G.Adj z (C.f (nextIdx i₀)).1 := by
        rcases hH _ _ (C.adj i₀) with hreal | ⟨_, hz2⟩ | ⟨hx2, _⟩
        · exact absurd hreal hn
        · exact hz2
        · exact absurd (C.inj (by rw [hi₀]; exact Subtype.ext hx2)) hne_next
      let f' : Fin m → V := fun i => if i = i₀ then z else (C.f i).1
      have hf'_inj : Function.Injective f' := by
        intro i j heq; dsimp only [f'] at heq
        by_cases hi : i = i₀ <;> by_cases hj : j = i₀
        · rw [hi, hj]
        · rw [if_pos hi, if_neg hj] at heq; exact absurd heq.symm (C.f j).2
        · rw [if_neg hi, if_pos hj] at heq; exact absurd heq (C.f i).2
        · rw [if_neg hi, if_neg hj] at heq; exact C.inj (Subtype.ext heq)
      have hf'_adj : ∀ i : Fin m, G.Adj (f' i) (f' (nextIdx i)) := by
        intro i; dsimp only [f']
        by_cases hi1 : i = i₀
        · rw [if_pos hi1, if_neg (by rw [hi1]; exact hne_next), hi1]; exact hzn
        · by_cases hi2 : nextIdx i = i₀
          · have hip : i = prevIdx i₀ := by rw [← hi2, prevIdx_nextIdx (by omega)]
            rw [if_neg hi1, if_pos hi2, hip]; exact hzp.symm
          · rw [if_neg hi1, if_neg hi2]; exact hreal_other i hi1 hi2
      have hf'_nex : ∀ i : Fin m, f' i ≠ x := by
        intro i; dsimp only [f']
        by_cases hi : i = i₀
        · rw [if_pos hi]; exact hxz.symm
        · rw [if_neg hi]; intro h
          exact hi (C.inj (by rw [hi₀]; exact Subtype.ext h))
      have hf'_surj : ∀ w : V, w ≠ x → ∃ j : Fin m, f' j = w := by
        intro w hwx
        by_cases hwz : w = z
        · exact ⟨i₀, by dsimp [f']; rw [if_pos rfl, hwz]⟩
        · have hw_mem : (⟨w, hwz⟩ : ({v : V | v ≠ z} : Set V)) ∈ C.verts := hall_C ⟨w, hwz⟩
          rw [CycleVec.mem_verts] at hw_mem
          obtain ⟨j, hj⟩ := hw_mem
          have hji0 : j ≠ i₀ := fun heq => hwx (by have := congrArg Subtype.val (heq ▸ hj); rw [hi₀] at this; exact this.symm)
          exact ⟨j, by dsimp [f']; rw [if_neg hji0, hj]⟩
      -- Pick ANY neighbor `w` of `x` in `G` (exists since `1 ≤ G.degree x`):
      have hxN_ne : (G.neighborFinset x).Nonempty := Finset.card_pos.mp (by rw [G.card_neighborFinset_eq_degree]; omega)
      obtain ⟨w, hwN⟩ := hxN_ne
      have hxw : G.Adj x w := (G.mem_neighborFinset x w).mp hwN
      obtain ⟨j₀, hj₀⟩ := hf'_surj w (G.ne_of_adj hxw).symm
      -- Build Ham path `x - f'(j₀) - f'(j₀ + 1) - ... - f'(j₀ + m - 1)`!
      let g : Fin m → V := fun j => f' (shiftFwd (by omega : 0 < m) j₀ j.1)
      let h : Fin (m + 1) → V := fun t => if ht : t.1 = 0 then x else g ⟨t.1 - 1, by omega⟩
      have hshift_inj : ∀ j₁ j₂ : Fin m, shiftFwd (by omega : 0 < m) j₀ j₁.1 =
          shiftFwd (by omega : 0 < m) j₀ j₂.1 → j₁ = j₂ := by
        intro j₁ j₂ heq
        have hv := congrArg Fin.val heq; dsimp [shiftFwd] at hv
        have h1 : j₀.1 < m := j₀.2; have h2 : j₁.1 < m := j₁.2; have h3 : j₂.1 < m := j₂.2
        apply Fin.ext
        by_cases c1 : j₀.1 + j₁.1 < m <;> by_cases c2 : j₀.1 + j₂.1 < m
        · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hv; omega
        · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt c2] at hv; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
      have hshift_next : ∀ j : ℕ, j + 1 < m →
          nextIdx (shiftFwd (by omega : 0 < m) j₀ j) = shiftFwd (by omega : 0 < m) j₀ (j + 1) := by
        intro j _; apply Fin.ext; dsimp [nextIdx, shiftFwd]; rw [Nat.mod_add_mod, add_assoc]
      refine isTraceable_of_fin_path_s4 G hm h (fun t₁ t₂ heq => ?_) (fun t => ?_)
      · dsimp only [h] at heq
        by_cases h1 : t₁.1 = 0 <;> by_cases h2 : t₂.1 = 0
        · exact Fin.ext (by omega)
        · rw [dif_pos h1, dif_neg h2] at heq; exact absurd heq.symm (hf'_nex _)
        · rw [dif_neg h1, dif_pos h2] at heq; exact absurd heq (hf'_nex _)
        · rw [dif_neg h1, dif_neg h2] at heq
          have hj := hshift_inj ⟨t₁.1 - 1, by omega⟩ ⟨t₂.1 - 1, by omega⟩ (hf'_inj heq)
          have := congrArg Fin.val hj; dsimp at this; exact Fin.ext (by omega)
      · dsimp only [h]
        by_cases ht0 : t.1 = 0
        · rw [dif_pos ht0, dif_neg (by omega)]
          have h0 : shiftFwd (by omega : 0 < m) j₀ (t.1 + 1 - 1) = j₀ := by
            apply Fin.ext; dsimp [shiftFwd]; simp only [ht0, Nat.add_zero]
            exact Nat.mod_eq_of_lt j₀.2
          dsimp only [g]; rw [h0, hj₀]; exact hxw
        · rw [dif_neg ht0, dif_neg (by omega)]
          dsimp only [g]; set j := t.1 - 1
          rw [show t.1 + 1 - 1 = j + 1 by omega, ← hshift_next j (by omega)]
          exact hf'_adj _

/-- **Unconditional `s = 4, n = 13, IsOneTough (G - z)` Closure** (0 sorry — NO `Ls < 8` needed!!). -/
theorem delZ_s4_n13_oneTough_uncond [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hn13 : Fintype.card V = 13)
    (htough : IsOneTough (G.induce {v : V | v ≠ z})) :
    IsTraceable G := by
  classical
  let G' := G.induce {v : V | v ≠ z}
  have hm12 : Fintype.card ({v : V | v ≠ z} : Set V) = 12 := by
    rw [Fintype.card_of_subtype (Finset.univ.erase z) (fun a => by simp),
        Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]; omega
  -- Degree lower bound in `G'`: every `v` has `deg_{G'} v ≥ 3`, and if `¬ G.Adj z v.1` then `deg_{G'} v ≥ 4`!
  have hdeg_ge3 : ∀ v : ({v : V | v ≠ z} : Set V), 3 ≤ G'.degree v := fun v => by
    have := delZ_degree_ge G z (s := 4) hrest v; omega
  have hdeg_nonZ : ∀ v : ({v : V | v ≠ z} : Set V), ¬ G.Adj z v.1 → 4 ≤ G'.degree v := fun v hnz => by
    have hsub : (G.neighborFinset v.1).card ≤ (G'.neighborFinset v).card := by
      have hinj : ∀ a ∈ G.neighborFinset v.1, a ≠ z := fun a ha heq =>
        hnz (heq ▸ ((G.mem_neighborFinset v.1 a).mp ha).symm)
      let f : V → ({w : V | w ≠ z} : Set V) := fun a => if h : a ≠ z then ⟨a, h⟩ else v
      have hcard := Finset.card_le_card_of_injOn f
        (fun a ha => by
          have ha' : a ≠ z := hinj a ha
          simp only [f, dif_pos ha', Finset.mem_coe]
          exact (G'.mem_neighborFinset v ⟨a, ha'⟩).mpr ((G.mem_neighborFinset v.1 a).mp ha))
        (fun a₁ ha₁ a₂ ha₂ heq => by
          have h1 : a₁ ≠ z := hinj a₁ ha₁; have h2 : a₂ ≠ z := hinj a₂ ha₂
          simp only [f, dif_pos h1, dif_pos h2] at heq
          exact congrArg Subtype.val heq)
      exact hcard
    rw [G.card_neighborFinset_eq_degree, G'.card_neighborFinset_eq_degree] at hsub
    have := hrest v.1 v.2; omega
  let L : Finset ({v : V | v ≠ z} : Set V) := Finset.univ.filter (fun v => G'.degree v = 3)
  have hL_adjZ : ∀ v ∈ L, G.Adj z v.1 := fun v hv => by
    by_contra hnz
    have h4 := hdeg_nonZ v hnz
    have h3 : G'.degree v = 3 := (Finset.mem_filter.mp hv).2
    omega
  have hL_le3 : L.card ≤ 3 := by
    have hsub : L.image Subtype.val ⊆ G.neighborFinset z := fun a ha => by
      obtain ⟨v, hvL, rfl⟩ := Finset.mem_image.mp ha
      exact (G.mem_neighborFinset z v.1).mpr (hL_adjZ v hvL)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Subtype.val_injective, G.card_neighborFinset_eq_degree] at hc
    omega
  -- Split: does `L` have a common non-neighbor `x ∉ L` in `G'`?
  by_cases hexX : ∃ x : ({v : V | v ≠ z} : Set V), x ∉ L ∧ ∀ v ∈ L, ¬ G'.Adj x v
  · obtain ⟨x, hxL, hx_nonadj⟩ := hexX
    -- Form `H = G' + {(x, v) : v ∈ L}` (star at `x` to `L`)!
    let H : SimpleGraph ({v : V | v ≠ z} : Set V) := {
      Adj := fun u w => G'.Adj u w ∨ (u = x ∧ w ∈ L) ∨ (w = x ∧ u ∈ L)
      symm := ⟨fun u w h => by rcases h with h | ⟨rfl, hw⟩ | ⟨rfl, hu⟩; exact Or.inl h.symm; exact Or.inr (Or.inr ⟨rfl, hw⟩); exact Or.inr (Or.inl ⟨rfl, hu⟩)⟩
      loopless := ⟨fun u h => by rcases h with h | ⟨rfl, hu⟩ | ⟨rfl, hu⟩; exact G'.loopless.irrefl u h; exact hxL hu; exact hxL hu⟩
    }
    have hsub : ∀ u w, G'.Adj u w → H.Adj u w := fun _ _ h => Or.inl h
    have htoughH : IsOneTough H := isOneTough_of_subgraph G' H hsub htough
    have hminH : ∀ v : ({v : V | v ≠ z} : Set V), 4 ≤ H.degree v := by
      intro v
      by_cases hvL : v ∈ L
      · have h3 : G'.degree v = 3 := (Finset.mem_filter.mp hvL).2
        have hsubN : insert x (G'.neighborFinset v) ⊆ H.neighborFinset v := fun w hw => by
          rw [SimpleGraph.mem_neighborFinset]
          rcases Finset.mem_insert.mp hw with rfl | hwN
          · exact Or.inr (Or.inr ⟨rfl, hvL⟩)
          · exact Or.inl ((G'.mem_neighborFinset v w).mp hwN)
        have hxnot : x ∉ G'.neighborFinset v := fun h => hx_nonadj v hvL ((G'.mem_neighborFinset v x).mp h).symm
        have hc := Finset.card_le_card hsubN
        rw [Finset.card_insert_of_notMem hxnot, G'.card_neighborFinset_eq_degree, H.card_neighborFinset_eq_degree] at hc
        omega
      · have hge4 : 4 ≤ G'.degree v := by
          have := hdeg_ge3 v
          have hne3 : G'.degree v ≠ 3 := fun h => hvL (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
          omega
        have hsubN : G'.neighborFinset v ⊆ H.neighborFinset v := fun w hw =>
          (H.mem_neighborFinset v w).mpr (Or.inl ((G'.mem_neighborFinset v w).mp hw))
        have hc := Finset.card_le_card hsubN
        rw [G'.card_neighborFinset_eq_degree, H.card_neighborFinset_eq_degree] at hc; omega
    obtain ⟨C⟩ := hamCycle_of_oneTough_minDeg4_le12 H hminH (by omega) (by omega) htoughH
    have hxdeg : 1 ≤ G.degree x.1 := by have := hrest x.1 x.2; omega
    exact isTraceable_of_hamCycle_delZ_addStarAtX G hConn z x.1 x.2 hxdeg H
      (fun u w h => by
        rcases h with h | ⟨rfl, hw⟩ | ⟨rfl, hu⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨rfl, hL_adjZ w hw⟩)
        · exact Or.inr (Or.inr ⟨rfl, hL_adjZ u hu⟩))
      (by omega) C
  · -- NO common non-neighbor `x ∉ L`! Then `|L| = 3` and `L` is an INDEPENDENT SET!
    push Not at hexX
    -- First show: if `|L| ≤ 2`, or if `∃ u ∈ L, v ∈ L, G'.Adj u v`, then `|L ∪ N(L)| ≤ 10 < 12`, contradicting `hexX`!
    have hcov : Finset.univ ⊆ L ∪ L.biUnion (fun v => G'.neighborFinset v) := by
      intro x _
      rw [Finset.mem_union]
      by_cases hxL : x ∈ L
      · exact Or.inl hxL
      · obtain ⟨v, hvL, hxv⟩ := hexX x hxL
        exact Or.inr (Finset.mem_biUnion.mpr ⟨v, hvL, (G'.mem_neighborFinset v x).mpr hxv.symm⟩)
    have hcov_card : 12 ≤ (L ∪ L.biUnion (fun v => G'.neighborFinset v)).card := by
      have := Finset.card_le_card hcov; rw [Finset.card_univ, hm12] at this; exact this
    have hL_eq3 : L.card = 3 := by
      by_contra hne
      have hle2 : L.card ≤ 2 := by omega
      have hb : (L ∪ L.biUnion (fun v => G'.neighborFinset v)).card ≤ L.card + L.card * 3 := by
        calc (L ∪ L.biUnion (fun v => G'.neighborFinset v)).card
            ≤ L.card + (L.biUnion (fun v => G'.neighborFinset v)).card := Finset.card_union_le _ _
          _ ≤ L.card + ∑ v ∈ L, (G'.neighborFinset v).card := Nat.add_le_add_left Finset.card_biUnion_le _
          _ = L.card + ∑ _v ∈ L, 3 := by
              congr 1; apply Finset.sum_congr rfl; intro v hv
              rw [G'.card_neighborFinset_eq_degree]; exact (Finset.mem_filter.mp hv).2
          _ = L.card + L.card * 3 := by simp
      omega
    have hL_indep : ∀ u ∈ L, ∀ v ∈ L, ¬ G'.Adj u v := by
      intro u huL v hvL huv
      have hsub_er : L ∪ L.biUnion (fun w => G'.neighborFinset w) ⊆
          L ∪ (L.biUnion (fun w => (G'.neighborFinset w) \ L)) := by
        intro x hx; rw [Finset.mem_union] at hx ⊢
        rcases hx with hxL | hxB
        · exact Or.inl hxL
        · by_cases hxL : x ∈ L
          · exact Or.inl hxL
          · obtain ⟨w, hwL, hxw⟩ := Finset.mem_biUnion.mp hxB
            exact Or.inr (Finset.mem_biUnion.mpr ⟨w, hwL, Finset.mem_sdiff.mpr ⟨hxw, hxL⟩⟩)
      have hne_uv : u ≠ v := G'.ne_of_adj huv
      have hu_lt : ((G'.neighborFinset u) \ L).card ≤ 2 := by
        have hsub1 : (G'.neighborFinset u) \ L ⊆ (G'.neighborFinset u).erase v := fun x hx => by
          obtain ⟨hxN, hxnotL⟩ := Finset.mem_sdiff.mp hx
          exact Finset.mem_erase.mpr ⟨fun h => hxnotL (h ▸ hvL), hxN⟩
        have hc := Finset.card_le_card hsub1
        rw [Finset.card_erase_of_mem ((G'.mem_neighborFinset u v).mpr huv),
            G'.card_neighborFinset_eq_degree, (Finset.mem_filter.mp huL).2] at hc; omega
      have hsum_le : ∑ w ∈ L, ((G'.neighborFinset w) \ L).card ≤ 8 := by
        rw [← Finset.add_sum_erase _ _ huL]
        have hrest_le : ∑ w ∈ L.erase u, ((G'.neighborFinset w) \ L).card ≤ ∑ _w ∈ L.erase u, 3 :=
          Finset.sum_le_sum fun w hw => by
            have h1 := Finset.card_le_card (Finset.sdiff_subset (s := G'.neighborFinset w) (t := L))
            rw [G'.card_neighborFinset_eq_degree, (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw)).2] at h1; exact h1
        rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem huL, hL_eq3] at hrest_le; omega
      have htot := (Finset.card_le_card hsub_er).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
      omega
    -- `|L| = 3` and `L` independent: pick `a ∈ L`, form `Ga = contractStar(G', a)`!
    obtain ⟨a, haL⟩ := Finset.card_pos.mp (by omega : 0 < L.card)
    have hLer_card : (L.erase a).card = 2 := by rw [Finset.card_erase_of_mem haL, hL_eq3]
    obtain ⟨b, c, hbc, hLer_eq⟩ := Finset.card_eq_two.mp hLer_card
    have hbL : b ∈ L := Finset.mem_of_mem_erase (by rw [hLer_eq]; simp)
    have hcL : c ∈ L := Finset.mem_of_mem_erase (by rw [hLer_eq]; simp)
    have hab : a ≠ b := (Finset.mem_erase.mp (by rw [hLer_eq]; simp : b ∈ L.erase a)).1.symm
    have hac : a ≠ c := (Finset.mem_erase.mp (by rw [hLer_eq]; simp : c ∈ L.erase a)).1.symm
    have hna_b : ¬ G'.Adj a b := hL_indep a haL b hbL
    have hna_c : ¬ G'.Adj a c := hL_indep a haL c hcL
    let Ga : SimpleGraph ({v : V | v ≠ z} : Set V) := {
      Adj := fun u w => G'.Adj u w ∨ (u = a ∧ w ∈ L.erase a) ∨ (w = a ∧ u ∈ L.erase a)
      symm := ⟨fun u w h => by rcases h with h | ⟨rfl, hw⟩ | ⟨rfl, hu⟩; exact Or.inl h.symm; exact Or.inr (Or.inr ⟨rfl, hw⟩); exact Or.inr (Or.inl ⟨rfl, hu⟩)⟩
      loopless := ⟨fun u h => by rcases h with h | ⟨rfl, hu⟩ | ⟨rfl, hu⟩; exact G'.loopless.irrefl u h; exact (Finset.mem_erase.mp hu).1 rfl; exact (Finset.mem_erase.mp hu).1 rfl⟩
    }
    have htoughGa : IsOneTough Ga := isOneTough_of_subgraph G' Ga (fun _ _ h => Or.inl h) htough
    have hminGa : ∀ v : ({v : V | v ≠ z} : Set V), 4 ≤ Ga.degree v := by
      intro v
      by_cases hva : v = a
      · rw [hva]
        have hsubN : insert b (G'.neighborFinset a) ⊆ Ga.neighborFinset a := fun w hw => by
          rw [SimpleGraph.mem_neighborFinset]
          rcases Finset.mem_insert.mp hw with rfl | hwN
          · exact Or.inr (Or.inl ⟨rfl, by rw [hLer_eq]; simp⟩)
          · exact Or.inl ((G'.mem_neighborFinset a w).mp hwN)
        have hbnot : b ∉ G'.neighborFinset a := fun h => hna_b ((G'.mem_neighborFinset a b).mp h)
        have hc := Finset.card_le_card hsubN
        rw [Finset.card_insert_of_notMem hbnot, G'.card_neighborFinset_eq_degree,
            Ga.card_neighborFinset_eq_degree, (Finset.mem_filter.mp haL).2] at hc; omega
      · by_cases hvL : v ∈ L
        · have hvEr : v ∈ L.erase a := Finset.mem_erase.mpr ⟨hva, hvL⟩
          have hsubN : insert a (G'.neighborFinset v) ⊆ Ga.neighborFinset v := fun w hw => by
            rw [SimpleGraph.mem_neighborFinset]
            rcases Finset.mem_insert.mp hw with rfl | hwN
            · exact Or.inr (Or.inr ⟨rfl, hvEr⟩)
            · exact Or.inl ((G'.mem_neighborFinset v w).mp hwN)
          have hanot : a ∉ G'.neighborFinset v := fun h => hL_indep v hvL a haL ((G'.mem_neighborFinset v a).mp h)
          have hc := Finset.card_le_card hsubN
          rw [Finset.card_insert_of_notMem hanot, G'.card_neighborFinset_eq_degree,
              Ga.card_neighborFinset_eq_degree, (Finset.mem_filter.mp hvL).2] at hc; omega
        · have hge4 : 4 ≤ G'.degree v := by
            have := hdeg_ge3 v
            have hne3 : G'.degree v ≠ 3 := fun h => hvL (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
            omega
          have hsubN : G'.neighborFinset v ⊆ Ga.neighborFinset v := fun w hw =>
            (Ga.mem_neighborFinset v w).mpr (Or.inl ((G'.mem_neighborFinset v w).mp hw))
          have hc := Finset.card_le_card hsubN
          rw [G'.card_neighborFinset_eq_degree, Ga.card_neighborFinset_eq_degree] at hc; omega
    obtain ⟨C⟩ := hamCycle_of_oneTough_minDeg4_le12 Ga hminGa (by omega) (by omega) htoughGa
    exact isTraceable_of_hamCycle_delZ_contractStar G hConn z a.1 (hL_adjZ a haL) Ga
      (fun u w h => by
        rcases h with h | ⟨rfl, hw⟩ | ⟨rfl, hu⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨rfl, hL_adjZ w (Finset.mem_of_mem_erase hw)⟩)
        · exact Or.inr (Or.inr ⟨rfl, hL_adjZ u (Finset.mem_of_mem_erase hu)⟩))
      C

/-! ### Section 2: `n = 14, 15` (`s = 4`) via Two-Round `Ψ(T) = 3 |L(T)| - 2 |I(T)|` Engine -/

private noncomputable def psi32 {G : SimpleGraph V} (T : Subgraph G) : ℤ :=
  3 * ((leafFinset T).card : ℤ) - 2 * ((intFinset T).card : ℤ)

private lemma expandLeaf_psi32 {G : SimpleGraph V} [DecidableRel G.Adj]
    {T : Subgraph G} (hT : IsGoodTree G T) {u : V} (huL : u ∈ leafFinset T)
    (hS_ne : (G.neighborFinset u \ T.verts.toFinset).Nonempty) :
    let S := G.neighborFinset u \ T.verts.toFinset
    have hu : u ∈ T.verts := Set.mem_toFinset.mp (leafFinset_subset_verts T huL)
    have hS_adj : ∀ w ∈ S, G.Adj u w := fun w hw => (G.mem_neighborFinset u w).mp (Finset.mem_sdiff.mp hw).1
    let T' := addStarSub T u hu S hS_adj
    psi32 T' = psi32 T + (3 * (S.card : ℤ) - 5) := by
  intro S hu hS_adj T'
  obtain ⟨_, hleaf', hint', hu_not_int, hdisj⟩ := expandLeaf_isGoodTree hT huL hS_ne
  unfold psi32
  rw [hleaf', hint', Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem huL,
      Finset.card_insert_of_notMem hu_not_int]
  have h1 : 1 ≤ (leafFinset T).card := Finset.card_pos.mpr ⟨u, huL⟩
  rw [Nat.cast_add, Nat.cast_sub h1, Nat.cast_add]; push_cast; ring

private lemma exists_outside_tail_avoidZ_s4 {G : SimpleGraph V} {T : Subgraph G} {z : V} :
    ∀ (n : ℕ) {a b : V} (p : G.Walk a b), p.length = n → p.IsPath →
      (∀ v ∈ p.support, v ≠ z) → a ∈ T.verts → b ∉ T.verts →
      ∃ u : V, u ∈ T.verts ∧ ∃ q : G.Walk u b, q.IsPath ∧
        (∀ x ∈ q.support.tail, x ∉ T.verts ∧ x ≠ z) ∧ 1 ≤ q.length := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b p hlen hp hnz ha hb
    cases p with
    | nil => exact False.elim (hb ha)
    | @cons _ d _ hadj rest =>
      by_cases hall : ∀ x ∈ rest.support, x ∉ T.verts
      · refine ⟨a, ha, SimpleGraph.Walk.cons hadj rest, hp, ?_, by simp⟩
        intro x hx
        simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hx
        exact ⟨hall x hx, hnz x (List.mem_cons_of_mem a hx)⟩
      · push Not at hall
        obtain ⟨x, hx_mem, hxT⟩ := hall
        let r := rest.dropUntil x hx_mem
        have hr_path : r.IsPath := hp.of_cons.dropUntil hx_mem
        have hr_nz : ∀ v ∈ r.support, v ≠ z := fun v hv =>
          hnz v (List.mem_cons_of_mem a (SimpleGraph.Walk.support_dropUntil_subset_support rest hx_mem hv))
        have hr_len : r.length < n := by
          have h1 : r.length ≤ rest.length := SimpleGraph.Walk.length_dropUntil_le_length rest hx_mem
          simp only [SimpleGraph.Walk.length_cons] at hlen; omega
        exact ih r.length hr_len r rfl hr_path hr_nz hxT hb

private lemma exists_bridge_to_nonNbr_s4 {G : SimpleGraph V} [DecidableRel G.Adj]
    {T : Subgraph G} (hT : IsGoodTree G T) {z : V} :
    ∀ (n : ℕ) {w b : V} (q : G.Walk w b), q.length = n →
      (∀ x ∈ q.support, x ∉ T.verts ∧ x ≠ z) →
      (∃ u ∈ leafFinset T, G.Adj u w) →
      (∀ v ∈ T.verts, ¬ G.Adj b v) →
      ∃ u' ∈ leafFinset T, ∃ a y : V, a ∉ T.verts ∧ y ∉ T.verts ∧ y ≠ z ∧
        G.Adj u' a ∧ G.Adj a y ∧ (∀ v ∈ T.verts, ¬ G.Adj y v) := by
  intro n
  induction n with
  | zero =>
    intro w b q hlen _ ⟨u, huL, huw⟩ hb_no
    cases q with
    | nil => exact False.elim (hb_no u (Set.mem_toFinset.mp (leafFinset_subset_verts T huL)) huw.symm)
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro w b q hlen hout ⟨u, huL, huw⟩ hb_no
    cases q with
    | nil => simp at hlen
    | @cons _ d _ hwd rest =>
      have hw_out : w ∉ T.verts := (hout w (by simp)).1
      have hd_out : d ∉ T.verts ∧ d ≠ z := hout d (by simp)
      by_cases hd_adj : ∃ v ∈ T.verts, G.Adj d v
      · obtain ⟨v, hvT, hdv⟩ := hd_adj
        have hvL : v ∈ leafFinset T := mem_leaf_of_adj_out hT hvT hd_out.1 hdv.symm
        exact ih rest (by simp at hlen; exact hlen)
          (fun x hx => hout x (List.mem_cons_of_mem w hx)) ⟨v, hvL, hdv.symm⟩ hb_no
      · push Not at hd_adj
        exact ⟨u, huL, w, d, hw_out, hd_out.1, hd_out.2, huw, hwd, hd_adj⟩

/-- Greedy terminal lemma for `Ψ(T) = 3 |L(T)| - 2 |I(T)|` at `s = 4`. -/
private lemma psi32_greedy_terminal (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (z : V)
    (hConnZ : (G.induce {v : V | v ≠ z}).Connected)
    (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hLs_lt : Ls G < 8)
    (T₀ : Subgraph G) (hT₀ : IsGoodTree G T₀)
    (v_base : V) (hv_base_in : v_base ∈ T₀.verts) (hv_base_ne : v_base ≠ z) :
    ∃ T : Subgraph G, IsGoodTree G T ∧ T₀.verts ⊆ T.verts ∧
      psi32 T₀ ≤ psi32 T ∧ (leafFinset T).card ≤ 7 ∧
      (∀ v ∈ leafFinset T, extDeg G T v ≤ 1) ∧
      (∀ x : V, x ∉ T.verts → x ≠ z → extDeg G T x ≤ 2) ∧
      (∀ x : V, x ∉ T.verts → x ≠ z → (leafFinset T).card = 7 → extDeg G T x ≤ 1) := by
  have hleaf_lt : ∀ T : Subgraph G, IsTree T.coe → (leafFinset T).card ≤ 7 := fun T hT => by
    have hle : ((leafFinset T).card : ℝ) ≤ Ls G := ls_ge_leaves_of_subtree G hG T hT
    have hnat : (leafFinset T).card < 8 := by exact_mod_cast (lt_of_le_of_lt hle hLs_lt)
    omega
  have hstep : ∀ T : Subgraph G, IsGoodTree G T → T₀.verts ⊆ T.verts →
      ((∃ u ∈ leafFinset T, 2 ≤ extDeg G T u) ∨
       (∃ u ∈ leafFinset T, ∃ w : V, G.Adj u w ∧ w ∉ T.verts ∧ 3 ≤ extDeg G T w) ∨
       (∃ u ∈ leafFinset T, ∃ w y : V, w ∉ T.verts ∧ y ∉ T.verts ∧ y ≠ z ∧
         G.Adj u w ∧ G.Adj w y ∧ (∀ v ∈ T.verts, ¬ G.Adj y v))) →
      ∃ T' : Subgraph G, IsGoodTree G T' ∧ T.verts ⊆ T'.verts ∧
        T.verts.toFinset.card < T'.verts.toFinset.card ∧ psi32 T ≤ psi32 T' := by
    intro T hT _ hmove
    by_cases h1 : ∃ u ∈ leafFinset T, 2 ≤ extDeg G T u
    · obtain ⟨u, huL, h2⟩ := h1
      set S := G.neighborFinset u \ T.verts.toFinset
      have hS2 : 2 ≤ S.card := h2
      have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
      have hu : u ∈ T.verts := Set.mem_toFinset.mp (leafFinset_subset_verts T huL)
      have hS_adj : ∀ w ∈ S, G.Adj u w := fun w hw => (G.mem_neighborFinset u w).mp (Finset.mem_sdiff.mp hw).1
      have hS_disj : ∀ w ∈ S, w ∉ T.verts := fun w hw hwT => (Finset.mem_sdiff.mp hw).2 (Set.mem_toFinset.mpr hwT)
      set T' := addStarSub T u hu S hS_adj
      have hpsi := expandLeaf_psi32 hT huL hS_ne
      change psi32 T' = psi32 T + (3 * (S.card : ℤ) - 5) at hpsi
      exact ⟨T', (expandLeaf_isGoodTree hT huL hS_ne).1, fun _ h => Or.inl h,
        expandLeaf_card_lt T u hu S hS_ne hS_disj hS_adj, by omega⟩
    · push Not at h1
      have hall_le1 : ∀ v ∈ leafFinset T, extDeg G T v ≤ 1 := fun v hv => Nat.lt_succ_iff.mp (h1 v hv)
      by_cases h2 : ∃ u ∈ leafFinset T, ∃ w : V, G.Adj u w ∧ w ∉ T.verts ∧ 3 ≤ extDeg G T w
      · obtain ⟨u, huL, w, huw, hwT, hw3⟩ := h2
        set S1 := G.neighborFinset u \ T.verts.toFinset
        have hwS1 : w ∈ S1 := Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset u w).mpr huw, fun h => hwT (Set.mem_toFinset.mp h)⟩
        have hS1_card : S1.card = 1 := by
          have h1' := hall_le1 u huL; have hpos := Finset.card_pos.mpr ⟨w, hwS1⟩; change S1.card ≤ 1 at h1'; omega
        have hS1_eq : S1 = {w} := Finset.card_eq_one.mp hS1_card |>.elim fun a ha => by
          rw [ha, Finset.mem_singleton] at hwS1; subst hwS1; exact ha
        have hS1_ne : S1.Nonempty := ⟨w, hwS1⟩
        have hu : u ∈ T.verts := Set.mem_toFinset.mp (leafFinset_subset_verts T huL)
        have hS1_adj : ∀ a ∈ S1, G.Adj u a := fun a ha => (G.mem_neighborFinset u a).mp (Finset.mem_sdiff.mp ha).1
        have hS1_disj : ∀ a ∈ S1, a ∉ T.verts := fun a ha haT => (Finset.mem_sdiff.mp ha).2 (Set.mem_toFinset.mpr haT)
        set T1 := addStarSub T u hu S1 hS1_adj
        obtain ⟨hT1, hleaf1, _, _, _⟩ := expandLeaf_isGoodTree hT huL hS1_ne
        change IsGoodTree G T1 at hT1
        change leafFinset T1 = (leafFinset T).erase u ∪ S1 at hleaf1
        have hwL1 : w ∈ leafFinset T1 := by rw [hleaf1]; exact Finset.mem_union_right _ hwS1
        have hw1 : w ∈ T1.verts := Set.mem_toFinset.mp (leafFinset_subset_verts T1 hwL1)
        set S2 := G.neighborFinset w \ T1.verts.toFinset
        have hS2_eq : S2.card = extDeg G T w := by
          have heq := expandLeaf_extDeg_eq T u hu S1 hS1_disj hS1_adj w
          have h0 : (G.neighborFinset w ∩ S1).card = 0 := by
            rw [hS1_eq, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro a ha; obtain ⟨ha1, ha2⟩ := Finset.mem_inter.mp ha
            rw [Finset.mem_singleton] at ha2; subst ha2
            exact G.loopless.irrefl a ((G.mem_neighborFinset a a).mp ha1)
          change S2.card + (G.neighborFinset w ∩ S1).card = extDeg G T w at heq; omega
        have hS2_ge3 : 3 ≤ S2.card := by omega
        have hS2_ne : S2.Nonempty := Finset.card_pos.mp (by omega)
        have hS2_adj : ∀ a ∈ S2, G.Adj w a := fun a ha => (G.mem_neighborFinset w a).mp (Finset.mem_sdiff.mp ha).1
        have hS2_disj : ∀ a ∈ S2, a ∉ T1.verts := fun a ha haT => (Finset.mem_sdiff.mp ha).2 (Set.mem_toFinset.mpr haT)
        set T2 := addStarSub T1 w hw1 S2 hS2_adj
        have hpsi1 := expandLeaf_psi32 hT huL hS1_ne
        have hpsi2 := expandLeaf_psi32 hT1 hwL1 hS2_ne
        change psi32 T1 = psi32 T + (3 * (S1.card : ℤ) - 5) at hpsi1
        change psi32 T2 = psi32 T1 + (3 * (S2.card : ℤ) - 5) at hpsi2
        exact ⟨T2, (expandLeaf_isGoodTree hT1 hwL1 hS2_ne).1, fun _ h => Or.inl (Or.inl h),
          lt_trans (expandLeaf_card_lt T u hu S1 hS1_ne hS1_disj hS1_adj)
            (expandLeaf_card_lt T1 w hw1 S2 hS2_ne hS2_disj hS2_adj), by omega⟩
      · push Not at h2
        rcases hmove with ⟨u, huL, hu2⟩ | ⟨u, huL, w, huw, hwT, hw3⟩ | ⟨u, huL, w, y, hwT, hyT, hyz, huw, hwy, hy_noT⟩
        · exact absurd hu2 (not_le.mpr (h1 u huL))
        · exact absurd hw3 (not_le.mpr (h2 u huL w huw hwT))
        · have hw_le2 : extDeg G T w ≤ 2 := Nat.lt_succ_iff.mp (h2 u huL w huw hwT)
          set S1 := G.neighborFinset u \ T.verts.toFinset
          have hwS1 : w ∈ S1 := Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset u w).mpr huw, fun h => hwT (Set.mem_toFinset.mp h)⟩
          have hS1_card : S1.card = 1 := by
            have h1' := hall_le1 u huL; have hpos := Finset.card_pos.mpr ⟨w, hwS1⟩; change S1.card ≤ 1 at h1'; omega
          have hS1_eq : S1 = {w} := Finset.card_eq_one.mp hS1_card |>.elim fun a ha => by
            rw [ha, Finset.mem_singleton] at hwS1; subst hwS1; exact ha
          have hS1_ne : S1.Nonempty := ⟨w, hwS1⟩
          have hu : u ∈ T.verts := Set.mem_toFinset.mp (leafFinset_subset_verts T huL)
          have hS1_adj : ∀ a ∈ S1, G.Adj u a := fun a ha => (G.mem_neighborFinset u a).mp (Finset.mem_sdiff.mp ha).1
          have hS1_disj : ∀ a ∈ S1, a ∉ T.verts := fun a ha haT => (Finset.mem_sdiff.mp ha).2 (Set.mem_toFinset.mpr haT)
          set T1 := addStarSub T u hu S1 hS1_adj
          obtain ⟨hT1, hleaf1, _, _, _⟩ := expandLeaf_isGoodTree hT huL hS1_ne
          change IsGoodTree G T1 at hT1
          change leafFinset T1 = (leafFinset T).erase u ∪ S1 at hleaf1
          have hwL1 : w ∈ leafFinset T1 := by rw [hleaf1]; exact Finset.mem_union_right _ hwS1
          have hw1 : w ∈ T1.verts := Set.mem_toFinset.mp (leafFinset_subset_verts T1 hwL1)
          have hwy_ne : w ≠ y := G.ne_of_adj hwy
          have hyT1 : y ∉ T1.verts := fun h => by
            rcases h with h | h; exact hyT h
            rw [Finset.mem_coe, hS1_eq, Finset.mem_singleton] at h; exact hwy_ne h.symm
          set S2 := G.neighborFinset w \ T1.verts.toFinset
          have hyS2 : y ∈ S2 := Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset w y).mpr hwy, fun h => hyT1 (Set.mem_toFinset.mp h)⟩
          have hS2_ne : S2.Nonempty := ⟨y, hyS2⟩
          have hS2_le2 : S2.card ≤ 2 := by
            have heq := expandLeaf_extDeg_eq T u hu S1 hS1_disj hS1_adj w
            change S2.card + (G.neighborFinset w ∩ S1).card = extDeg G T w at heq; omega
          have hS2_adj : ∀ a ∈ S2, G.Adj w a := fun a ha => (G.mem_neighborFinset w a).mp (Finset.mem_sdiff.mp ha).1
          have hS2_disj : ∀ a ∈ S2, a ∉ T1.verts := fun a ha haT => (Finset.mem_sdiff.mp ha).2 (Set.mem_toFinset.mpr haT)
          set T2 := addStarSub T1 w hw1 S2 hS2_adj
          obtain ⟨hT2, hleaf2, _, _, _⟩ := expandLeaf_isGoodTree hT1 hwL1 hS2_ne
          change IsGoodTree G T2 at hT2
          change leafFinset T2 = (leafFinset T1).erase w ∪ S2 at hleaf2
          have hyL2 : y ∈ leafFinset T2 := by rw [hleaf2]; exact Finset.mem_union_right _ hyS2
          have hy2v : y ∈ T2.verts := Set.mem_toFinset.mp (leafFinset_subset_verts T2 hyL2)
          set S3 := G.neighborFinset y \ T2.verts.toFinset
          have hS3_lb : 4 ≤ S2.card + S3.card := by
            have hT2v : T2.verts.toFinset = T.verts.toFinset ∪ S1 ∪ S2 := by
              have h1' := expandLeaf_verts T u hu S1 hS1_adj
              have h2' := expandLeaf_verts T1 w hw1 S2 hS2_adj
              change T1.verts.toFinset = T.verts.toFinset ∪ S1 at h1'
              change T2.verts.toFinset = T1.verts.toFinset ∪ S2 at h2'
              rw [h2', h1']
            have hsub : G.neighborFinset y ⊆ insert w ((S2.erase y) ∪ S3) := fun a ha => by
              have hya : G.Adj y a := (G.mem_neighborFinset y a).mp ha
              by_cases haw : a = w
              · exact haw ▸ Finset.mem_insert_self _ _
              · apply Finset.mem_insert_of_mem; rw [Finset.mem_union]
                by_cases haS2 : a ∈ S2
                · exact Or.inl (Finset.mem_erase.mpr ⟨G.ne_of_adj hya.symm, haS2⟩)
                · refine Or.inr (Finset.mem_sdiff.mpr ⟨ha, fun haT2 => ?_⟩)
                  rw [hT2v] at haT2
                  rcases Finset.mem_union.mp haT2 with h12 | h3
                  · rcases Finset.mem_union.mp h12 with hT' | hS1'
                    · exact hy_noT a (Set.mem_toFinset.mp hT') hya
                    · rw [hS1_eq, Finset.mem_singleton] at hS1'; exact haw hS1'
                  · exact haS2 h3
            have hle := (Finset.card_le_card hsub).trans
              ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) 1))
            rw [G.card_neighborFinset_eq_degree, Finset.card_erase_of_mem hyS2] at hle
            have hdeg := hrest y hyz
            have hS2_pos : 1 ≤ S2.card := Finset.card_pos.mpr hS2_ne
            omega
          have hS3_pos : 1 ≤ S3.card := by omega
          have hS3_ne : S3.Nonempty := Finset.card_pos.mp hS3_pos
          have hS3_adj : ∀ a ∈ S3, G.Adj y a := fun a ha => (G.mem_neighborFinset y a).mp (Finset.mem_sdiff.mp ha).1
          have hS3_disj : ∀ a ∈ S3, a ∉ T2.verts := fun a ha haT => (Finset.mem_sdiff.mp ha).2 (Set.mem_toFinset.mpr haT)
          set T3 := addStarSub T2 y hy2v S3 hS3_adj
          have hpsi1 := expandLeaf_psi32 hT huL hS1_ne
          have hpsi2 := expandLeaf_psi32 hT1 hwL1 hS2_ne
          have hpsi3 := expandLeaf_psi32 hT2 hyL2 hS3_ne
          change psi32 T1 = psi32 T + (3 * (S1.card : ℤ) - 5) at hpsi1
          change psi32 T2 = psi32 T1 + (3 * (S2.card : ℤ) - 5) at hpsi2
          change psi32 T3 = psi32 T2 + (3 * (S3.card : ℤ) - 5) at hpsi3
          exact ⟨T3, (expandLeaf_isGoodTree hT2 hyL2 hS3_ne).1, fun _ h => Or.inl (Or.inl (Or.inl h)),
            lt_trans (lt_trans (expandLeaf_card_lt T u hu S1 hS1_ne hS1_disj hS1_adj)
              (expandLeaf_card_lt T1 w hw1 S2 hS2_ne hS2_disj hS2_adj))
              (expandLeaf_card_lt T2 y hy2v S3 hS3_ne hS3_disj hS3_adj), by omega⟩
  have hrun : ∀ k : ℕ, ∀ T : Subgraph G, IsGoodTree G T → T₀.verts ⊆ T.verts →
      psi32 T₀ ≤ psi32 T → Fintype.card V - T.verts.toFinset.card ≤ k →
      ∃ T' : Subgraph G, IsGoodTree G T' ∧ T₀.verts ⊆ T'.verts ∧
        psi32 T₀ ≤ psi32 T' ∧ (leafFinset T').card ≤ 7 ∧
        (∀ v ∈ leafFinset T', extDeg G T' v ≤ 1) ∧
        (∀ x : V, x ∉ T'.verts → x ≠ z → extDeg G T' x ≤ 2) ∧
        (∀ x : V, x ∉ T'.verts → x ≠ z → (leafFinset T').card = 7 → extDeg G T' x ≤ 1) := by
    intro k
    induction k with
    | zero =>
      intro T hT hsub hpsi hk
      have huniv : T.verts.toFinset = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [Finset.card_univ]; omega)
      refine ⟨T, hT, hsub, hpsi, hleaf_lt T hT.isTree, ?_, ?_, ?_⟩
      · intro v _; rw [extDeg, huniv, Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ _), Finset.card_empty]; omega
      · intro x hx _; exact False.elim (hx (Set.mem_toFinset.mp (huniv ▸ Finset.mem_univ x)))
      · intro x hx _ _; exact False.elim (hx (Set.mem_toFinset.mp (huniv ▸ Finset.mem_univ x)))
    | succ k ih =>
      intro T hT hsub hpsi hk
      by_cases hmove : (∃ u ∈ leafFinset T, 2 ≤ extDeg G T u) ∨
        (∃ u ∈ leafFinset T, ∃ w : V, G.Adj u w ∧ w ∉ T.verts ∧ 3 ≤ extDeg G T w) ∨
        (∃ u ∈ leafFinset T, ∃ w y : V, w ∉ T.verts ∧ y ∉ T.verts ∧ y ≠ z ∧
          G.Adj u w ∧ G.Adj w y ∧ (∀ v ∈ T.verts, ¬ G.Adj y v))
      · obtain ⟨T', hT', hsub', hlt, hpsi'⟩ := hstep T hT hsub hmove
        exact ih T' hT' (hsub.trans hsub') (hpsi.trans hpsi') (by omega)
      · push Not at hmove
        obtain ⟨hno1, hno2, hno3⟩ := hmove
        have hall_le1 : ∀ v ∈ leafFinset T, extDeg G T v ≤ 1 := fun v hv => Nat.lt_succ_iff.mp (hno1 v hv)
        have hex_leaf_adj : ∀ x : V, x ∉ T.verts → x ≠ z → ∃ u ∈ leafFinset T, G.Adj u x := by
          intro x hxT hxz
          by_contra hno_adj; push Not at hno_adj
          have hx_noT : ∀ v ∈ T.verts, ¬ G.Adj x v := fun v hvT hxv =>
            hno_adj v (mem_leaf_of_adj_out hT hvT hxT hxv.symm) hxv.symm
          obtain ⟨walk⟩ := hConnZ ⟨v_base, hv_base_ne⟩ ⟨x, hxz⟩
          let pZ := walk.toPath
          let p := pZ.val.map (SimpleGraph.Embedding.induce {v : V | v ≠ z}).toHom
          have hp_path : p.IsPath := pZ.property.map Subtype.val_injective
          have hp_nz : ∀ v ∈ p.support, v ≠ z := by
            intro v hv
            rw [SimpleGraph.Walk.support_map, List.mem_map] at hv
            obtain ⟨⟨w, hw⟩, _, rfl⟩ := hv; exact hw
          obtain ⟨u, huT, q, _, hq_out, hq_len⟩ :=
            exists_outside_tail_avoidZ_s4 p.length p rfl hp_path hp_nz (hsub hv_base_in) hxT
          cases q with
          | nil => simp at hq_len
          | @cons _ w _ huw rest =>
            have hw_out : w ∉ T.verts := (hq_out w (by simp)).1
            have huL : u ∈ leafFinset T := mem_leaf_of_adj_out hT huT hw_out huw
            obtain ⟨u', hu'L, a, y, haT, hyT, hyz, hu'a, hay, hy_noT⟩ :=
              exists_bridge_to_nonNbr_s4 hT rest.length rest rfl
                (fun v hv => hq_out v (by simpa using hv)) ⟨u, huL, huw⟩ hx_noT
            obtain ⟨v, hvT, hyv⟩ := hno3 u' hu'L a y haT hyT hyz hu'a hay
            exact hy_noT v hvT hyv
        refine ⟨T, hT, hsub, hpsi, hleaf_lt T hT.isTree, hall_le1, ?_, ?_⟩
        · intro x hxT hxz
          obtain ⟨u, huL, hux⟩ := hex_leaf_adj x hxT hxz
          exact Nat.lt_succ_iff.mp (hno2 u huL x hux hxT)
        · intro x hxT hxz hLmax
          by_contra hgt; push Not at hgt
          obtain ⟨u, huL, hux⟩ := hex_leaf_adj x hxT hxz
          set S1 := G.neighborFinset u \ T.verts.toFinset
          have hxS1 : x ∈ S1 := Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset u x).mpr hux, fun h => hxT (Set.mem_toFinset.mp h)⟩
          have hS1_card : S1.card = 1 := by
            have h1' := hall_le1 u huL; have hpos := Finset.card_pos.mpr ⟨x, hxS1⟩; change S1.card ≤ 1 at h1'; omega
          have hS1_eq : S1 = {x} := Finset.card_eq_one.mp hS1_card |>.elim fun a ha => by
            rw [ha, Finset.mem_singleton] at hxS1; subst hxS1; exact ha
          have hS1_ne : S1.Nonempty := ⟨x, hxS1⟩
          have hu : u ∈ T.verts := Set.mem_toFinset.mp (leafFinset_subset_verts T huL)
          have hS1_adj : ∀ a ∈ S1, G.Adj u a := fun a ha => (G.mem_neighborFinset u a).mp (Finset.mem_sdiff.mp ha).1
          have hS1_disj : ∀ a ∈ S1, a ∉ T.verts := fun a ha haT => (Finset.mem_sdiff.mp ha).2 (Set.mem_toFinset.mpr haT)
          set T1 := addStarSub T u hu S1 hS1_adj
          obtain ⟨hT1, hleaf1, _, _, hdisj1⟩ := expandLeaf_isGoodTree hT huL hS1_ne
          change IsGoodTree G T1 at hT1
          change leafFinset T1 = (leafFinset T).erase u ∪ S1 at hleaf1
          have hxL1 : x ∈ leafFinset T1 := by rw [hleaf1]; exact Finset.mem_union_right _ hxS1
          have hx1 : x ∈ T1.verts := Set.mem_toFinset.mp (leafFinset_subset_verts T1 hxL1)
          set S2 := G.neighborFinset x \ T1.verts.toFinset
          have hS2_eq : S2.card = extDeg G T x := by
            have heq := expandLeaf_extDeg_eq T u hu S1 hS1_disj hS1_adj x
            have h0 : (G.neighborFinset x ∩ S1).card = 0 := by
              rw [hS1_eq, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
              intro a ha; obtain ⟨ha1, ha2⟩ := Finset.mem_inter.mp ha
              rw [Finset.mem_singleton] at ha2; subst ha2
              exact G.loopless.irrefl a ((G.mem_neighborFinset a a).mp ha1)
            change S2.card + (G.neighborFinset x ∩ S1).card = extDeg G T x at heq; omega
          have hS2_ge2 : 2 ≤ S2.card := by omega
          have hS2_ne : S2.Nonempty := Finset.card_pos.mp (by omega)
          have hS2_adj : ∀ a ∈ S2, G.Adj x a := fun a ha => (G.mem_neighborFinset x a).mp (Finset.mem_sdiff.mp ha).1
          set T2 := addStarSub T1 x hx1 S2 hS2_adj
          obtain ⟨hT2, hleaf2, _, _, hdisj2⟩ := expandLeaf_isGoodTree hT1 hxL1 hS2_ne
          change IsGoodTree G T2 at hT2
          change leafFinset T2 = (leafFinset T1).erase x ∪ S2 at hleaf2
          have hL1_card : (leafFinset T1).card = 7 := by
            rw [hleaf1, Finset.card_union_of_disjoint hdisj1, Finset.card_erase_of_mem huL, hS1_card]; omega
          have hL2_card : (leafFinset T2).card = (leafFinset T1).card - 1 + S2.card := by
            rw [hleaf2, Finset.card_union_of_disjoint hdisj2, Finset.card_erase_of_mem hxL1]
          have hL2_le := hleaf_lt T2 hT2.isTree
          omega
  exact hrun (Fintype.card V) T₀ hT₀ (Set.Subset.refl _) (le_refl _) (Nat.sub_le _ _)

private lemma sum_nbr_in_leaves_le_card_s4 {G : SimpleGraph V} [DecidableRel G.Adj]
    {T : Subgraph G} (hall_le1 : ∀ v ∈ leafFinset T, extDeg G T v ≤ 1)
    (U' : Finset V) (hU'_out : ∀ x ∈ U', x ∉ T.verts) :
    ∑ x ∈ U', (G.neighborFinset x ∩ leafFinset T).card ≤ (leafFinset T).card := by
  have h1 : ∀ x, (G.neighborFinset x ∩ leafFinset T).card = ∑ v ∈ leafFinset T, if G.Adj v x then 1 else 0 := by
    intro x; rw [Finset.sum_boole, Nat.cast_id]
    congr 1; ext v; simp [SimpleGraph.mem_neighborFinset, adj_comm, and_comm]
  simp_rw [h1]; rw [Finset.sum_comm]
  calc ∑ v ∈ leafFinset T, ∑ x ∈ U', (if G.Adj v x then 1 else 0)
      ≤ ∑ v ∈ leafFinset T, extDeg G T v := Finset.sum_le_sum fun v _ => by
        rw [Finset.sum_boole, Nat.cast_id]
        apply Finset.card_le_card; intro x hx
        obtain ⟨hxU, hvx⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset v x).mpr hvx, fun h => hU'_out x hxU (Set.mem_toFinset.mp h)⟩
    _ ≤ ∑ _v ∈ leafFinset T, 1 := Finset.sum_le_sum fun v hv => hall_le1 v hv
    _ = (leafFinset T).card := by simp

private lemma deg_le_nbr_leaves_add_extDeg_s4 {G : SimpleGraph V} [DecidableRel G.Adj]
    {T : Subgraph G} (hT : IsGoodTree G T) {x : V} (hxT : x ∉ T.verts) :
    G.degree x ≤ (G.neighborFinset x ∩ leafFinset T).card + extDeg G T x := by
  have hsub : G.neighborFinset x ⊆ (G.neighborFinset x ∩ leafFinset T) ∪ (G.neighborFinset x \ T.verts.toFinset) := by
    intro v hv; rw [Finset.mem_union]
    by_cases hvT : v ∈ T.verts
    · exact Or.inl (Finset.mem_inter.mpr ⟨hv, mem_leaf_of_adj_out hT hvT hxT ((G.mem_neighborFinset x v).mp hv).symm⟩)
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨hv, fun h => hvT (Set.mem_toFinset.mp h)⟩)
  have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rwa [G.card_neighborFinset_eq_degree] at hle

/-- **Unconditional `s = 4, n ≥ 14` (`(G - z).Connected`)**: `8 ≤ Ls G` (0 sorry, NO `1`-tough needed!!). -/
theorem delZ_s4_ls_ge_8_of_ge_14 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (z : V)
    (hConnZ : (G.induce {v : V | v ≠ z}).Connected)
    (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hcard : 14 ≤ Fintype.card V) :
    (8 : ℝ) ≤ Ls G := by
  by_contra hlt; push Not at hlt
  -- === ROUND 1: Star `T₀` at `v₀ ~ z` (`z ∈ T₀.verts`, `psi32 T₀ ≥ 10`) ===
  obtain ⟨y0, hy0z⟩ := exists_ne z
  obtain ⟨p0⟩ := hG z y0
  have hex_v0 : ∃ v₀ : V, G.Adj v₀ z := by
    cases p0 with
    | nil => exact absurd rfl hy0z
    | @cons _ w _ hadj _ => exact ⟨w, hadj.symm⟩
  obtain ⟨v₀, hv₀z⟩ := hex_v0
  have hv₀_ne : v₀ ≠ z := fun h => G.loopless.irrefl z (h ▸ hv₀z)
  obtain ⟨T₀, hT₀, ⟨hv₀_in, hN₀_in⟩, hI₀, hL₀, _⟩ :=
    initStar_isGoodTree (G := G) (v₀ := v₀) (by have := hrest v₀ hv₀_ne; omega)
      (al := 0) (b1 := 0) (b2 := 0) (b3 := 0) (le_refl _) (le_refl _) (le_refl _)
  have hpsi₀ : (10 : ℤ) ≤ psi32 T₀ := by
    unfold psi32; have := hrest v₀ hv₀_ne; omega
  obtain ⟨T, hT, hsub, hpsiT, hL_le, hall_le1, hext_le2, hext_le1_max⟩ :=
    psi32_greedy_terminal G hG z hConnZ hrest hlt T₀ hT₀ v₀ hv₀_in hv₀_ne
  have hzT : z ∈ T.verts := hsub (hN₀_in z hv₀z)
  set U := Finset.univ \ T.verts.toFinset
  have hU_out : ∀ x ∈ U, x ∉ T.verts := fun x hx hxT => (Finset.mem_sdiff.mp hx).2 (Set.mem_toFinset.mpr hxT)
  have hU_nez : ∀ x ∈ U, x ≠ z := fun x hx hxz => hU_out x hx (hxz ▸ hzT)
  have hU_add : U.card + T.verts.toFinset.card = Fintype.card V := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T.verts.toFinset)
    simpa [U] using this
  have hIL : (intFinset T).card + (leafFinset T).card = T.verts.toFinset.card := card_int_add_leaf T
  have hV_le : 2 * T.verts.toFinset.card + 10 ≤ 5 * (leafFinset T).card := by
    have hge : (10 : ℤ) ≤ psi32 T := hpsi₀.trans hpsiT
    unfold psi32 at hge; omega
  have hsum_U := sum_nbr_in_leaves_le_card_s4 hall_le1 U hU_out
  -- Case 1a: `|L(T)| ≤ 6` ⇒ `|V(T)| ≤ 10` ⇒ `|U| ≥ 4` ⇒ `4 * 2 = 8 ≤ 6`, impossible!
  have hL_eq7 : (leafFinset T).card = 7 := by
    by_contra hne
    have hL_le6 : (leafFinset T).card ≤ 6 := by omega
    have hU_ge4 : 4 ≤ U.card := by omega
    have hlb : U.card * 2 ≤ ∑ x ∈ U, (G.neighborFinset x ∩ leafFinset T).card := by
      calc U.card * 2 = ∑ _x ∈ U, 2 := by simp
        _ ≤ ∑ x ∈ U, (G.neighborFinset x ∩ leafFinset T).card := Finset.sum_le_sum fun x hx => by
          have h1 := deg_le_nbr_leaves_add_extDeg_s4 hT (hU_out x hx)
          have h2 := hrest x (hU_nez x hx)
          have h3 := hext_le2 x (hU_out x hx) (hU_nez x hx)
          omega
    omega
  -- Case 1b: `|L(T)| = 7` ⇒ `|V(T)| ≤ 12` ⇒ `|U| ≥ 2`, each has `≥ 3` neighbors ⇒ `|U| = 2`, `w1 ~ w2`, `N(w1) ∩ N(w2) = ∅`!
  have hU_ge2 : 2 ≤ U.card := by omega
  have hlb_max : U.card * 3 ≤ ∑ x ∈ U, (G.neighborFinset x ∩ leafFinset T).card := by
    calc U.card * 3 = ∑ _x ∈ U, 3 := by simp
      _ ≤ ∑ x ∈ U, (G.neighborFinset x ∩ leafFinset T).card := Finset.sum_le_sum fun x hx => by
        have h1 := deg_le_nbr_leaves_add_extDeg_s4 hT (hU_out x hx)
        have h2 := hrest x (hU_nez x hx)
        have h3 := hext_le1_max x (hU_out x hx) (hU_nez x hx) hL_eq7
        omega
  have hU_eq2 : U.card = 2 := by omega
  obtain ⟨w1, w2, hw12, hUeq⟩ := Finset.card_eq_two.mp hU_eq2
  have hw1U : w1 ∈ U := by rw [hUeq]; simp
  have hw2U : w2 ∈ U := by rw [hUeq]; simp
  have hw1T : w1 ∉ T.verts := hU_out w1 hw1U
  have hw2T : w2 ∉ T.verts := hU_out w2 hw2U
  have hw1z : w1 ≠ z := hU_nez w1 hw1U
  have hw2z : w2 ≠ z := hU_nez w2 hw2U
  have hw1w2 : G.Adj w1 w2 := by
    by_contra hnot
    have hext0 : ∀ x ∈ U, extDeg G T x = 0 := fun x hx => by
      unfold extDeg; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro a ha
      have haU : a ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, (Finset.mem_sdiff.mp ha).2⟩
      have hxa : G.Adj x a := (G.mem_neighborFinset x a).mp (Finset.mem_sdiff.mp ha).1
      rw [hUeq, Finset.mem_insert, Finset.mem_singleton] at hx haU
      rcases hx with rfl | rfl <;> rcases haU with rfl | rfl
      · exact G.loopless.irrefl _ hxa
      · exact hnot hxa
      · exact hnot hxa.symm
      · exact G.loopless.irrefl _ hxa
    have h1 := deg_le_nbr_leaves_add_extDeg_s4 hT hw1T
    have h2 := deg_le_nbr_leaves_add_extDeg_s4 hT hw2T
    have hd1 := hrest w1 hw1z; have hd2 := hrest w2 hw2z
    have h01 := hext0 w1 hw1U; have h02 := hext0 w2 hw2U
    rw [hUeq, Finset.sum_pair hw12] at hsum_U
    omega
  have hdisj_N : Disjoint (G.neighborFinset w1) (G.neighborFinset w2) := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    have h1 : G.Adj w1 v := (G.mem_neighborFinset w1 v).mp hv1
    have h2 : G.Adj w2 v := (G.mem_neighborFinset w2 v).mp hv2
    by_cases hvT : v ∈ T.verts
    · have hvL : v ∈ leafFinset T := mem_leaf_of_adj_out hT hvT hw1T h1.symm
      have hw1_in : w1 ∈ G.neighborFinset v \ T.verts.toFinset :=
        Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset v w1).mpr h1.symm, fun h => hw1T (Set.mem_toFinset.mp h)⟩
      have hw2_in : w2 ∈ G.neighborFinset v \ T.verts.toFinset :=
        Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset v w2).mpr h2.symm, fun h => hw2T (Set.mem_toFinset.mp h)⟩
      have hge2 : 1 < extDeg G T v := Finset.one_lt_card.mpr ⟨w1, hw1_in, w2, hw2_in, hw12⟩
      have hle1 := hall_le1 v hvL; omega
    · have hvU : v ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun h => hvT (Set.mem_toFinset.mp h)⟩
      rw [hUeq, Finset.mem_insert, Finset.mem_singleton] at hvU
      rcases hvU with rfl | rfl
      · exact G.loopless.irrefl _ h1
      · exact G.loopless.irrefl _ h2
  -- === ROUND 2: Double star `T0'` on `w1 ~ w2` (`psi32 T0' ≥ 14`) ===
  obtain ⟨T1', hT1', ⟨hw1_in1, hN1_in⟩, hI1', hL1', _⟩ :=
    initStar_isGoodTree (G := G) (v₀ := w1) (by have := hrest w1 hw1z; omega)
      (al := 0) (b1 := 0) (b2 := 0) (b3 := 0) (le_refl _) (le_refl _) (le_refl _)
  have hV1 : T1'.verts.toFinset = insert w1 (G.neighborFinset w1) := by
    have hsub1 : insert w1 (G.neighborFinset w1) ⊆ T1'.verts.toFinset := by
      intro x hx; rw [Set.mem_toFinset]
      rcases Finset.mem_insert.mp hx with rfl | hxN
      · exact hw1_in1
      · exact hN1_in x ((G.mem_neighborFinset w1 x).mp hxN)
    have hc : (insert w1 (G.neighborFinset w1)).card = T1'.verts.toFinset.card := by
      have hIL1 := card_int_add_leaf T1'
      rw [Finset.card_insert_of_notMem (fun h => G.loopless.irrefl w1 ((G.mem_neighborFinset w1 w1).mp h)),
          G.card_neighborFinset_eq_degree]; omega
    exact (Finset.eq_of_subset_of_card_le hsub1 (by omega)).symm
  have hw2_in1 : w2 ∈ T1'.verts := hN1_in w2 hw1w2
  set S2' := G.neighborFinset w2 \ T1'.verts.toFinset
  have hS2'_eq : S2' = (G.neighborFinset w2).erase w1 := by
    ext x; simp only [S2', Finset.mem_sdiff, Finset.mem_erase, hV1, Finset.mem_insert, not_or]
    constructor
    · rintro ⟨hx2, hxw1, _⟩; exact ⟨hxw1, hx2⟩
    · rintro ⟨hxw1, hx2⟩; exact ⟨hx2, hxw1, Finset.disjoint_right.mp hdisj_N hx2⟩
  have hS2'_card : S2'.card = G.degree w2 - 1 := by
    rw [hS2'_eq, Finset.card_erase_of_mem ((G.mem_neighborFinset w2 w1).mpr hw1w2.symm),
        G.card_neighborFinset_eq_degree]
  have hS2'_ge : 3 ≤ S2'.card := by have := hrest w2 hw2z; omega
  have hS2'_ne : S2'.Nonempty := Finset.card_pos.mp (by omega)
  have ⟨y2, hy2S⟩ := hS2'_ne
  have hy2T1' : y2 ∉ T1'.verts := fun h => (Finset.mem_sdiff.mp hy2S).2 (Set.mem_toFinset.mpr h)
  have hw2y2 : G.Adj w2 y2 := (G.mem_neighborFinset w2 y2).mp (Finset.mem_sdiff.mp hy2S).1
  have hw2L1' : w2 ∈ leafFinset T1' := mem_leaf_of_adj_out hT1' hw2_in1 hy2T1' hw2y2
  have hS2'_adj : ∀ a ∈ S2', G.Adj w2 a := fun a ha => (G.mem_neighborFinset w2 a).mp (Finset.mem_sdiff.mp ha).1
  set T0' := addStarSub T1' w2 hw2_in1 S2' hS2'_adj
  have hT0' : IsGoodTree G T0' := (expandLeaf_isGoodTree hT1' hw2L1' hS2'_ne).1
  have hw1_in0' : w1 ∈ T0'.verts := Or.inl hw1_in1
  have hpsi0' : (14 : ℤ) ≤ psi32 T0' := by
    have hstep := expandLeaf_psi32 hT1' hw2L1' hS2'_ne
    change psi32 T0' = psi32 T1' + (3 * (S2'.card : ℤ) - 5) at hstep
    have hpsi1' : (10 : ℤ) ≤ psi32 T1' := by
      unfold psi32; have := hrest w1 hw1z; omega
    omega
  obtain ⟨T', hT', _, hpsiT', hL'_le, hall'_le1, hext'_le2, hext'_le1_max⟩ :=
    psi32_greedy_terminal G hG z hConnZ hrest hlt T0' hT0' w1 hw1_in0' hw1z
  set U' := (Finset.univ \ T'.verts.toFinset).erase z
  have hU'_out : ∀ x ∈ U', x ∉ T'.verts := fun x hx hxT =>
    (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hx)).2 (Set.mem_toFinset.mpr hxT)
  have hU'_nez : ∀ x ∈ U', x ≠ z := fun x hx => (Finset.mem_erase.mp hx).1
  have hU'_card : Fintype.card V - T'.verts.toFinset.card - 1 ≤ U'.card := by
    have hadd : (Finset.univ \ T'.verts.toFinset).card + T'.verts.toFinset.card = Fintype.card V := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T'.verts.toFinset)
      simpa using this
    have her : (Finset.univ \ T'.verts.toFinset).card - 1 ≤ U'.card := Finset.pred_card_le_card_erase
    omega
  have hIL' : (intFinset T').card + (leafFinset T').card = T'.verts.toFinset.card := card_int_add_leaf T'
  have hV'_le : 2 * T'.verts.toFinset.card + 14 ≤ 5 * (leafFinset T').card := by
    have hge : (14 : ℤ) ≤ psi32 T' := hpsi0'.trans hpsiT'
    unfold psi32 at hge; omega
  have hsum_U' := sum_nbr_in_leaves_le_card_s4 hall'_le1 U' hU'_out
  by_cases hL'max : (leafFinset T').card = 7
  · -- `|L(T')| = 7` ⇒ `|V(T')| ≤ 10` ⇒ `|U'| ≥ 3`, each has `≥ 3` neighbors ⇒ `3 * 3 = 9 ≤ 7`, impossible!
    have hU'_ge3 : 3 ≤ U'.card := by omega
    have hlb : U'.card * 3 ≤ ∑ x ∈ U', (G.neighborFinset x ∩ leafFinset T').card := by
      calc U'.card * 3 = ∑ _x ∈ U', 3 := by simp
        _ ≤ ∑ x ∈ U', (G.neighborFinset x ∩ leafFinset T').card := Finset.sum_le_sum fun x hx => by
          have h1 := deg_le_nbr_leaves_add_extDeg_s4 hT' (hU'_out x hx)
          have h2 := hrest x (hU'_nez x hx)
          have h3 := hext'_le1_max x (hU'_out x hx) (hU'_nez x hx) hL'max
          omega
    omega
  · -- `|L(T')| ≤ 6` ⇒ `|V(T')| ≤ 8` ⇒ `|U'| ≥ 5`, each has `≥ 2` neighbors ⇒ `5 * 2 = 10 ≤ 6`, impossible!
    have hL'_le6 : (leafFinset T').card ≤ 6 := by omega
    have hU'_ge5 : 5 ≤ U'.card := by omega
    have hlb : U'.card * 2 ≤ ∑ x ∈ U', (G.neighborFinset x ∩ leafFinset T').card := by
      calc U'.card * 2 = ∑ _x ∈ U', 2 := by simp
        _ ≤ ∑ x ∈ U', (G.neighborFinset x ∩ leafFinset T').card := Finset.sum_le_sum fun x hx => by
          have h1 := deg_le_nbr_leaves_add_extDeg_s4 hT' (hU'_out x hx)
          have h2 := hrest x (hU'_nez x hx)
          have h3 := hext'_le2 x (hU'_out x hx) (hU'_nez x hx)
          omega
    omega

/-! ### Section 3: Master Target Theorem `delZ_s4_oneTough_13to15` -/

/-- **Unconditional `s = 4, IsOneTough (G - z), 13 ≤ n ≤ 15` Closure** (0 sorry, 0 custom axioms). -/
theorem delZ_s4_oneTough_13to15 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8)
    (hn13 : 13 ≤ Fintype.card V) (hn15 : Fintype.card V ≤ 15)
    (htough : IsOneTough (G.induce {v : V | v ≠ z})) :
    IsTraceable G := by
  by_cases hn13eq : Fintype.card V = 13
  · exact delZ_s4_n13_oneTough_uncond G hConn z hrest hdz hn13eq htough
  · have hcard14 : 14 ≤ Fintype.card V := by omega
    have hcard' : 3 ≤ Fintype.card ({v : V | v ≠ z} : Set V) := by
      have hcard_eq : Fintype.card ({v : V | v ≠ z} : Set V) = Fintype.card V - 1 := by
        rw [Fintype.card_of_subtype (Finset.univ.erase z) (fun a => by simp),
            Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]
      omega
    have hConnZ : (G.induce {v : V | v ≠ z}).Connected :=
      connected_of_isOneTough (G.induce {v : V | v ≠ z}) htough hcard'
    have h8 : (8 : ℝ) ≤ Ls G := delZ_s4_ls_ge_8_of_ge_14 G hConn z hConnZ hrest hcard14
    linarith

#print axioms WOWII190.delZ_s4_n13_oneTough_uncond
#print axioms WOWII190.delZ_s4_ls_ge_8_of_ge_14
#print axioms WOWII190.delZ_s4_oneTough_13to15

end WOWII190
