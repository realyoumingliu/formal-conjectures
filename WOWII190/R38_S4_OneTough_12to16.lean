import WOWII190.DelZ_Window
import WOWII190.TheoremC_SmallN_OneTough
import WOWII190.HoaTheorem1

/-!
# `R38_S4_OneTough_12to16.lean` — S4 1-tough gap: partial closure (0 sorry)

Target cell (s = 4): `G` connected, `δ(G) < 4` via a single low vertex `z`, `∀ v ≠ z, 4 ≤ deg v`,
`12 ≤ n ≤ 16`, `IsOneTough (G − z)`, `Ls G < 8` ⟹ `IsTraceable G`.

The clean reduction (lead's point 2) is already present as
`DelZ_Window.isTraceable_of_hamCycle_delZ`: if `G − z` has a Hamiltonian *cycle*, `G` is traceable.
So the residual is `H = G − z` **non-Hamiltonian**, 1-tough, `|H| ∈ [11,15]`, `δ(H) ≥ 3`.

This module delivers:

1. `delZ_traceable_of_oneTough_minDeg_d` — a **generalization** of
   `TheoremC_SmallN_OneTough.delZ_traceable_of_oneTough_le_2s3` from the fixed `σ₃ = 3(s−1)` to the
   BMSV regime `σ₃ = 3d` with `4 ≤ d` and `|G − z| ≤ 2d + 4`.  It closes the `δ(H) ≥ 4` part of the
   S4 gap (`n ≤ 13`, i.e. `|H| ≤ 12`), and any higher-degree regime.
2. `delZ_s4_oneTough_minDeg4_le13` — the S4 corollary: `∀ v ≠ z, 5 ≤ deg v` (so `δ(G−z) ≥ 4`) and
   `12 ≤ n ≤ 13` and 1-tough `G − z` ⟹ `IsTraceable G`.

Not yet closed: `H` non-Hamiltonian 1-tough with `δ(H) = 3` and the `σ₃ < |H|` boundary (the
hypohamiltonian / Petersen-like cases at `|H| = 10..15` with three independent degree-3 neighbours
of `z`).  See the verdict at the bottom.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Clean reduction (S4 form)**: if `G − z` has a Hamiltonian cycle, `G` is traceable (0 sorry). -/
theorem delZ_s4_oneTough_traceable_of_hamCycle [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V)
    (C : CycleVec (G.induce {v : V | v ≠ z}) (Fintype.card ({v : V | v ≠ z} : Set V))) :
    IsTraceable G :=
  isTraceable_of_hamCycle_delZ G hConn z C

/-- **Generalized 1-tough `G − z` closure (BMSV `σ₃ = 3d` regime, 0 sorry)**:
If `G` is connected, `d ≥ 4`, every vertex of `G − z` has degree `≥ d`, `|G − z| ≤ 2d + 4`, and
`G − z` is 1-tough, then `G` is traceable. -/
theorem delZ_traceable_of_oneTough_minDeg_d [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {d : ℕ} (hd4 : 4 ≤ d)
    (hmin : ∀ v : ({v : V | v ≠ z} : Set V), d ≤ (G.induce {v : V | v ≠ z}).degree v)
    (hn' : Fintype.card ({v : V | v ≠ z} : Set V) ≤ 2 * d + 4)
    (hn_lo : 3 ≤ Fintype.card ({v : V | v ≠ z} : Set V))
    (htough : IsOneTough (G.induce {v : V | v ≠ z})) :
    IsTraceable G := by
  classical
  by_contra hnotT
  let G' := G.induce {v : V | v ≠ z}
  have hminG' : ∀ v : ({v : V | v ≠ z} : Set V), d ≤ G'.degree v := fun v => by
    simpa [G'] using hmin v
  haveI : Nonempty ({v : V | v ≠ z} : Set V) := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨ℓ, C₀, hmax⟩ := exists_max_cycleVec G' (exists_cycle_of_minDeg_ge2 G' (fun v => by have := hminG' v; omega))
  have hℓ_le : ℓ ≤ Fintype.card ({v : V | v ≠ z} : Set V) := by
    have hc := Finset.card_le_card (Finset.subset_univ C₀.verts)
    rwa [C₀.card_verts, Finset.card_univ] at hc
  have hℓ_lt : ℓ < Fintype.card ({v : V | v ≠ z} : Set V) := by
    by_contra hge
    have hℓ_eq : ℓ = Fintype.card ({v : V | v ≠ z} : Set V) := by omega
    exact hnotT (isTraceable_of_hamCycle_delZ G hConn z (hℓ_eq ▸ C₀))
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : ({v : V | v ≠ z} : Set V), v₀ ∉ C₀.verts := by
    by_contra hall; push Not at hall
    have hc := congrArg Finset.card (Finset.eq_univ_iff_forall.mpr hall)
    rw [C₀.card_verts, Finset.card_univ] at hc; omega
  have hσ3_ge : Fintype.card ({v : V | v ≠ z} : Set V) ≤ 3 * d := by omega
  have hsigma3 : ∀ x y w : ({v : V | v ≠ z} : Set V), x ≠ y → x ≠ w → y ≠ w →
      ¬ G'.Adj x y → ¬ G'.Adj x w → ¬ G'.Adj y w →
      3 * d ≤ G'.degree x + G'.degree y + G'.degree w := by
    intro x y w _ _ _ _ _ _; have hx := hminG' x; have hy := hminG' y; have hw := hminG' w; omega
  have hdom_all : ∀ C : CycleVec G' ℓ, ∀ x ∉ C.verts, ∀ y ∉ C.verts, ¬ G'.Adj x y := fun C x hx y hy =>
    bmsv_theorem5 G' htough (fun a b c h1 h2 h3 h4 h5 h6 => hσ3_ge.trans (hsigma3 a b c h1 h2 h3 h4 h5 h6)) C hmax x y hx hy
  obtain ⟨I, hI_indep, hI_card, hNI_card⟩ :=
    hoa_theorem1 G' htough hmax hdom_all hℓ_lt hσ3_ge hsigma3
      ⟨C₀, v₀, hv₀, by have := hminG' v₀; omega⟩
  have hIne : I.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x₀, hx₀I⟩ := hIne
  have hN_ne : (Finset.univ.filter (fun w : ({v : V | v ≠ z} : Set V) => ∃ x ∈ I, G'.Adj x w)).Nonempty := by
    have hd : 0 < G'.degree x₀ := by have := hminG' x₀; omega
    rw [← G'.card_neighborFinset_eq_degree] at hd
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hd
    exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, x₀, hx₀I, (G'.mem_neighborFinset x₀ y).mp hy⟩⟩
  exact not_exists_oneTough_indep_tight G' htough I hI_indep hN_ne (Or.inl (by omega))

/-- **S4 corollary (`δ(G−z) ≥ 4`, `n ≤ 13`, 0 sorry)**: if every vertex `≠ z` has degree `≥ 5`
(so `G − z` has minimum degree `≥ 4`), `n ≤ 13`, and `G − z` is 1-tough, then `G` is traceable. -/
theorem delZ_s4_oneTough_minDeg4_le13 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V)
    (hrest5 : ∀ v : V, v ≠ z → 5 ≤ G.degree v)
    (hn : 12 ≤ Fintype.card V ∧ Fintype.card V ≤ 13)
    (htough : IsOneTough (G.induce {v : V | v ≠ z})) :
    IsTraceable G := by
  have hmin : ∀ v : ({v : V | v ≠ z} : Set V), 4 ≤ (G.induce {v : V | v ≠ z}).degree v := by
    intro v
    have hle := (delZ_degree_ge G z (s := 5) hrest5 v)
    omega
  have hn' : Fintype.card ({v : V | v ≠ z} : Set V) ≤ 2 * 4 + 4 := by
    rw [Fintype.card_of_subtype (Finset.univ.erase z) (by simp),
        Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]
    omega
  have hn_lo : 3 ≤ Fintype.card ({v : V | v ≠ z} : Set V) := by
    rw [Fintype.card_of_subtype (Finset.univ.erase z) (by simp),
        Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]
    omega
  exact delZ_traceable_of_oneTough_minDeg_d G hConn z (d := 4) (by omega) hmin hn' hn_lo htough

#print axioms WOWII190.delZ_s4_oneTough_traceable_of_hamCycle
#print axioms WOWII190.delZ_traceable_of_oneTough_minDeg_d
#print axioms WOWII190.delZ_s4_oneTough_minDeg4_le13

end WOWII190
