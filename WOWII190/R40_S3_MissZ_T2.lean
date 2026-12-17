import WOWII190.R40_S3_MissZ_K1
import WOWII190.DelZ_OneTough_K1

/-!
# `R40_S3_MissZ_T2.lean` — the `K₄`-pattern traceability witness for the miss-Z socket

In the `t = 2` pattern `(2,4)` of the `n = 9` miss-Z socket, if two `F`-vertices (no `a`/`b`
neighbour) lay in the 4-vertex component `K₂`, then both have degree `≥ 3` inside `K₂`, hence
are universal in `K₂`, and 2-connectivity supplies `p ∈ K₂` with `p ~ b`.  The resulting
9-vertex chain `z - a - x - y - b - p - u₁ - u₂ - q` (with `{x,y} = K₁` complete to `{a,b}`,
`u₁, u₂` universal in `K₂`) is a spanning path, contradicting `¬ IsTraceable G`.

This file provides the two reusable traceability witnesses:

* `isTraceable_of_chain9` — a chain `g : Fin 9 → V` that is surjective and `G`-adjacent along
  all `8` steps is a spanning path (`IsTraceable G`) whenever `|V| = 9`;
* `isTraceable_of_pattern` — the explicit `K₄`-pattern instance
  `z - a - x - y - b - p - u₁ - u₂ - q` covering all of `V`.

0 `sorry`, 0 custom axioms, no `native_decide`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A surjective `8`-step chain on `9` vertices is a spanning path of `G`. -/
theorem isTraceable_of_chain9 {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V = 9) (g : Fin 9 → V)
    (hsurj : Function.Surjective g)
    (hadj : ∀ i : Fin 8, G.Adj (g i.castSucc) (g i.succ)) :
    IsTraceable G := by
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_surjective_and_card g).mpr
      ⟨hsurj, by rw [Fintype.card_fin]; exact hcard.symm⟩
  exact isTraceable_of_pathVec_card G ⟨g, hbij.1, hadj⟩ (by rw [hcard])

/-- **The `K₄`-pattern chain**: nine vertices covering `V` with the adjacencies
`z-a-x-y-b-p-u₁-u₂-q` give `IsTraceable G`. -/
theorem isTraceable_of_pattern {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V = 9)
    {z a b x y p u1 u2 q : V}
    (huniv : ∀ v : V, v = z ∨ v = a ∨ v = b ∨ v = x ∨ v = y ∨ v = p ∨ v = u1 ∨
      v = u2 ∨ v = q)
    (hza : G.Adj z a) (hax : G.Adj a x) (hxy : G.Adj x y) (hyb : G.Adj y b)
    (hbp : G.Adj b p) (hpu1 : G.Adj p u1) (hu1u2 : G.Adj u1 u2) (hu2q : G.Adj u2 q) :
    IsTraceable G := by
  let g : Fin 9 → V := fun i =>
    match i.1 with
    | 0 => z
    | 1 => a
    | 2 => x
    | 3 => y
    | 4 => b
    | 5 => p
    | 6 => u1
    | 7 => u2
    | _ => q
  have hsurj : Function.Surjective g := by
    intro v
    rcases huniv v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨0, by decide⟩, rfl⟩
    · exact ⟨⟨1, by decide⟩, rfl⟩
    · exact ⟨⟨4, by decide⟩, rfl⟩
    · exact ⟨⟨2, by decide⟩, rfl⟩
    · exact ⟨⟨3, by decide⟩, rfl⟩
    · exact ⟨⟨5, by decide⟩, rfl⟩
    · exact ⟨⟨6, by decide⟩, rfl⟩
    · exact ⟨⟨7, by decide⟩, rfl⟩
    · exact ⟨⟨8, by decide⟩, rfl⟩
  have hadj : ∀ i : Fin 8, G.Adj (g i.castSucc) (g i.succ) := by
    intro i
    fin_cases i
    · exact hza
    · exact hax
    · exact hxy
    · exact hyb
    · exact hbp
    · exact hpu1
    · exact hu1u2
    · exact hu2q
  exact isTraceable_of_chain9 hcard g hsurj hadj

end WOWII190
