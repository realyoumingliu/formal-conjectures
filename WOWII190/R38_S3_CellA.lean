import WOWII190.Defs
import WOWII190.DelZ_OneTough_Part1
import WOWII190.ChvatalErdos

/-!
# `R38_S3_CellA.lean` — cell (A) m0=1 traceability (task-28, with s3two)

Cell (A): `z` is a leaf (`N(z) = {u}`), `C1 = V \ {z, u}` is connected. The correct
target is `IsTraceable G ∨ 6 ≤ Ls G` (no degree caps needed): `C1` may fail to have a
Hamilton path at all (e.g. `C1 = K_{3,5}`), in which case a 6-leaf spanning tree gives
`6 ≤ Ls G`.

Pieces that do **not** depend on the generic Pósa rotation module
(`R38_Posa_Rotation.lean`, built by `s3two`):

1. `cellA_traceable_of_hamPathC1` — the splice: a Hamilton path of `C1` starting at a
   neighbour of `u` gives `z - u - P`, hence `IsTraceable G`.
2. `cellA_traceable` — the exported closure, taking the Pósa/leaf core as an explicit
   hypothesis (to be instantiated later by `R38_Posa_Rotation`):

   `hPosa : ¬ HasHamPathFromNuCellA G C1 u → 6 ≤ Ls G`.

The `H = G - z`-Hamiltonian subcase is already `isTraceable_of_hamCycle_delZ`
(`DelZ_Window.lean:84`); no re-implementation needed.

0 `sorry`, 0 custom axioms, NO `native_decide`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A Hamilton path of `C` starting at a neighbour of `u` (definitionally the same shape
as the cut file's private `HasHamPathFromNu`). -/
def HasHamPathFromNuCellA (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (u : V) : Prop :=
  ∃ P : PathVec G (C.card - 1), (∀ i : Fin ((C.card - 1) + 1), P.f i ∈ C) ∧
    (∀ v ∈ C, ∃ i : Fin ((C.card - 1) + 1), P.f i = v) ∧ G.Adj u (P.f 0)

/-- **Cell (A) piece (b)**: the splice `z - u - P` from a Hamilton path `P` of `C1`
starting at a neighbour of `u`. -/
theorem cellA_traceable_of_hamPathC1 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (z u : V) (huz : G.Adj u z) (C1 : Finset V)
    (huzC1 : u ∉ C1) (hzC1 : z ∉ C1) (huz_ne : z ≠ u)
    (hcover : Finset.univ = insert z (insert u C1))
    (P : PathVec G (C1.card - 1))
    (hPcov : ∀ i : Fin ((C1.card - 1) + 1), P.f i ∈ C1)
    (hPsurj : ∀ v ∈ C1, ∃ i : Fin ((C1.card - 1) + 1), P.f i = v)
    (hP0u : G.Adj u (P.f 0)) :
    IsTraceable G := by
  classical
  let m := C1.card
  let g : Fin (m + 2) → V := fun t =>
    if t.1 = 0 then z else if t.1 = 1 then u else P.f ⟨t.1 - 2, by omega⟩
  have hginj : Function.Injective g := by
    intro a b hab
    dsimp only [g] at hab
    split_ifs at hab with ha0 ha1 hb0 hb1 hb0 hb1 hb0 hb1
    · exact Fin.ext (by omega)
    · exact absurd hab huz_ne
    · exact absurd (hab ▸ hPcov _) hzC1
    · exact absurd hab.symm huz_ne
    · exact Fin.ext (by omega)
    · exact absurd (hab ▸ hPcov _) huzC1
    · exact absurd (hab.symm ▸ hPcov _) hzC1
    · exact absurd (hab.symm ▸ hPcov _) huzC1
    · have h := congrArg Fin.val (P.inj hab); dsimp only at h; exact Fin.ext (by omega)
  have hgadj : ∀ t : Fin (m + 1), G.Adj (g t.castSucc) (g t.succ) := by
    intro t
    dsimp only [g]
    by_cases ht0 : t.1 = 0
    · simp only [Fin.val_castSucc, Fin.val_succ, ht0, if_pos, if_neg, and_true]
      simpa using huz.symm
    · by_cases ht1 : t.1 = 1
      · simp only [Fin.val_castSucc, Fin.val_succ, ht1, if_neg, if_pos, and_true]
        simpa using hP0u
      · have h := P.adj ⟨t.1 - 2, by omega⟩
        simp only [Fin.val_castSucc, Fin.val_succ,
          if_neg (show t.1 ≠ 0 by omega), if_neg (show t.1 ≠ 1 by omega),
          if_neg (show t.1 + 1 ≠ 0 by omega), if_neg (show t.1 + 1 ≠ 1 by omega)]
        have heq : (⟨t.1 + 1 - 2, by omega⟩ : Fin ((m - 1) + 1)) =
            (⟨t.1 - 2, by omega⟩ : Fin (m - 1)).succ := by
          apply Fin.ext
          simp only [Fin.val_succ]
          omega
        rw [heq]
        exact P.adj ⟨t.1 - 2, by omega⟩
  let Q : PathVec G (m + 1) := ⟨g, hginj, hgadj⟩
  have hcard : (m + 1) + 1 = Fintype.card V := by
    have h1 : (insert z (insert u C1)).card = Fintype.card V := by
      rw [← hcover]; exact Finset.card_univ
    have hz_not : z ∉ insert u C1 := by
      intro h
      rcases Finset.mem_insert.mp h with hzu | hzC
      · exact huz_ne hzu
      · exact hzC1 hzC
    have hcard_z : (insert z (insert u C1)).card = (insert u C1).card + 1 :=
      Finset.card_insert_of_notMem hz_not
    have hcard_u : (insert u C1).card = C1.card + 1 :=
      Finset.card_insert_of_notMem huzC1
    rw [hcard_z, hcard_u] at h1
    dsimp [m]
    omega
  exact ⟨Q.f 0, Q.f (Fin.last (m + 1)), PathVec.toWalkAux _ Q.f Q.adj,
    Q.isHamiltonian_of_card_eq hcard⟩

/-- **Cell (A) exported closure** (Pósa core as a plug-in hypothesis).

Given the leaf `z` (`deg z = 1`, neighbour `u`) and connected `C1 = V \ {z,u}`, either
`C1` has a Hamilton path from a neighbour of `u` (then the splice gives `IsTraceable G`)
or — via the plug-in `hPosa` (a 6-leaf spanning tree when `C1` has no such path) —
`6 ≤ Ls G`. No degree caps are needed. -/
theorem cellA_traceable [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z u : V) (huz : G.Adj u z) (hdegz : G.degree z = 1)
    (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hn1 : 9 ≤ Fintype.card V) (hn2 : Fintype.card V ≤ 11)
    (C1 : Finset V) (hC1eq : C1 = (Finset.univ.erase z).erase u)
    (hC1conn : IsConnectedSet G C1)
    (hPosa : ¬ HasHamPathFromNuCellA G C1 u → (6 : ℝ) ≤ Ls G) :
    IsTraceable G ∨ (6 : ℝ) ≤ Ls G := by
  classical
  by_cases hHP : HasHamPathFromNuCellA G C1 u
  · left
    obtain ⟨P, hPcov, hPsurj, hP0u⟩ := hHP
    have huzC1 : u ∉ C1 := by
      rw [hC1eq]
      intro h; exact (Finset.mem_erase.mp h).1 rfl
    have hzC1 : z ∉ C1 := by
      rw [hC1eq]
      intro h; exact (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
    have huz_ne : z ≠ u := huz.ne.symm
    have hcover : Finset.univ = insert z (insert u C1) := by
      ext x
      simp only [hC1eq, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      constructor
      · intro _
        by_cases hxz : x = z
        · exact Or.inl hxz
        · by_cases hxu : x = u
          · exact Or.inr (Or.inl hxu)
          · exact Or.inr (Or.inr ⟨hxu, hxz⟩)
      · rintro (rfl | rfl | ⟨_, _⟩) <;> simp
    exact cellA_traceable_of_hamPathC1 G z u huz C1 huzC1 hzC1 huz_ne hcover P hPcov hPsurj hP0u
  · right
    exact hPosa hHP

end WOWII190
