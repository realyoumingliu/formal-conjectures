import WOWII190.R38_S3_PosaPlug
import WOWII190.R38_Posa_Rotation

/-!
# `R38_CellA_Core.lean` — cell-(A) Pósa core: foundational pieces (0 sorry)

The **hard** step is the disjunction

    ¬ HasHamPathFromNuCellA G C1 u ⟹ CellAPosaCore G C1 u

(geng-verified for n = 9,10: `(∃v, 6 ≤ deg_G v) ∨ (γ_c(C1) ≤ m − 5)`, 0 violations;
see `bf_cellA_disj.py`).  That single step is the Pósa longest-path / rotation
argument and is **not yet proved** — it is the remaining cell-(A) gap.

This module provides the foundational facts that that step consumes:

1. the attachment set `cellA_A G C1 u = N(u) ∩ C1` and `|A| ≥ 5 ⟹ 6 ≤ deg_G u`
   (so branch 1 of `CellAPosaCore` is `u` itself);
2. a Hamilton path of `C1` whose first vertex is adjacent to `u` witnesses
   `HasHamPathFromNuCellA`, hence under `¬ …` no such path exists — the
   hypothesis the rotation set `R_rot ∩ A = ∅` argument starts from;
3. the trivial injections of the degree / leaf-witness facts into
   `CellAPosaCore`.

0 `sorry`, 0 custom axioms, NO `native_decide`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The attachment set `A = N_G(u) ∩ C1` (neighbours of `u` inside `C1`). -/
def cellA_A (G : SimpleGraph V) [DecidableRel G.Adj] (C1 : Finset V) (u : V) : Finset V :=
  G.neighborFinset u ∩ C1

/-- `u ~ z` with `z ∉ C1`, so `z` is a neighbour of `u` outside `C1`; hence
`|A| + 1 ≤ deg_G u`. -/
lemma degG_ge_of_A_ge (G : SimpleGraph V) [DecidableRel G.Adj]
    (C1 : Finset V) (z u : V) (huz : G.Adj u z) (hzC1 : z ∉ C1) :
    (cellA_A G C1 u).card + 1 ≤ G.degree u := by
  have hzN : z ∈ G.neighborFinset u := (G.mem_neighborFinset u z).mpr huz
  have hz_not_A : z ∉ cellA_A G C1 u := by
    rw [cellA_A, Finset.mem_inter]
    intro h
    exact hzC1 h.2
  have hsub : insert z (cellA_A G C1 u) ⊆ G.neighborFinset u := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxA
    · exact hzN
    · exact (Finset.mem_inter.mp hxA).1
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hz_not_A] at hcard
  rwa [G.card_neighborFinset_eq_degree] at hcard

/-- **Branch 1 trigger**: `|A| ≥ 5` forces `6 ≤ deg_G u`. -/
lemma degG_ge_six_of_A_ge_five (G : SimpleGraph V) [DecidableRel G.Adj]
    (C1 : Finset V) (z u : V) (huz : G.Adj u z) (hzC1 : z ∉ C1) :
    5 ≤ (cellA_A G C1 u).card → 6 ≤ G.degree u := by
  intro hA
  have h := degG_ge_of_A_ge G C1 z u huz hzC1
  omega

/-- **Rotation-start fact**: under `¬ HasHamPathFromNuCellA G C1 u`, no Hamilton path of
`C1` may start at a neighbour of `u` (in particular its first vertex is not in `A`). -/
lemma not_hasHamPathFromNuCellA_hamPath_endpoint_not_A (G : SimpleGraph V) [DecidableRel G.Adj]
    (C1 : Finset V) (u : V) (hHP : ¬ HasHamPathFromNuCellA G C1 u)
    (P : PathVec G (C1.card - 1)) (hPcov : ∀ i : Fin ((C1.card - 1) + 1), P.f i ∈ C1)
    (hPsurj : ∀ v ∈ C1, ∃ i : Fin ((C1.card - 1) + 1), P.f i = v) :
    ¬ G.Adj u (P.f 0) := by
  intro huP0
  exact hHP ⟨P, hPcov, hPsurj, huP0⟩

/-- Branch-1 injection: a vertex of degree ≥ 6 witnesses `CellAPosaCore`. -/
lemma cellA_posaCore_of_deg_ge_six (G : SimpleGraph V) [DecidableRel G.Adj]
    (C1 : Finset V) (u : V) (v : V) (hv : 6 ≤ G.degree v) : CellAPosaCore G C1 u :=
  Or.inl ⟨v, hv⟩

/-- Branch-2 injection: a `C1`-spanning subtree with ≥ 5 leaves and a non-leaf `a ~ u`
witnesses `CellAPosaCore`. -/
lemma cellA_posaCore_of_leaf_witness (G : SimpleGraph V) [DecidableRel G.Adj]
    (C1 : Finset V) (u : V)
    (T : Subgraph G) (hT : IsTree T.coe) (hTverts : T.verts = (C1 : Set V))
    (hL : 5 ≤ (leafFinset T).card) (a : V) (hau : G.Adj a u) (haT : a ∈ T.verts)
    (ha_int : 2 ≤ T.degree a) : CellAPosaCore G C1 u :=
  Or.inr (Or.inl ⟨T, hT, hTverts, hL, a, hau, haT, ha_int⟩)

/-- Branch-1 trigger folded into `CellAPosaCore`: `|A| ≥ 5` (with `u ~ z`, `z ∉ C1`). -/
lemma cellA_posaCore_of_A_ge_five (G : SimpleGraph V) [DecidableRel G.Adj]
    (C1 : Finset V) (z u : V) (huz : G.Adj u z) (hzC1 : z ∉ C1)
    (hA : 5 ≤ (cellA_A G C1 u).card) : CellAPosaCore G C1 u :=
  cellA_posaCore_of_deg_ge_six G C1 u u (degG_ge_six_of_A_ge_five G C1 z u huz hzC1 hA)

/-! ## Longest-path lemmas inside `C1` (for the Pósa rotation step) -/

/-- A path covering `C` surjectively (and staying inside `C`) has range exactly `C`. -/
lemma range_eq_of_hamPath (G : SimpleGraph V) {k : ℕ} (P : PathVec G k) (C : Finset V)
    (hPcov : ∀ i : Fin (k + 1), P.f i ∈ C) (hPsurj : ∀ v ∈ C, ∃ i : Fin (k + 1), P.f i = v) :
    Set.range P.f = (C : Set V) := by
  ext v; constructor
  · rintro ⟨i, rfl⟩; exact hPcov i
  · intro hv; obtain ⟨i, hi⟩ := hPsurj v hv; exact ⟨i, hi⟩

/-- **Rotation reachable endpoints avoid `A`** (Hamilton-path sub-case): if `P` is a
Hamilton path of `C1` and `¬ HasHamPathFromNuCellA G C1 u`, then no rotation-reachable
endpoint `w ∈ R_rot` is adjacent to `u`.  (Otherwise the rotated path is a Hamilton path
of `C1` starting at `w ∈ A`, contradicting the hypothesis.) -/
lemma rotReachable_not_A_of_not_hasHamPathFromNu (G : SimpleGraph V) [DecidableRel G.Adj]
    (C1 : Finset V) (u : V) (hHP : ¬ HasHamPathFromNuCellA G C1 u)
    {P : PathVec G (C1.card - 1)} (hPcov : ∀ i : Fin ((C1.card - 1) + 1), P.f i ∈ C1)
    (hPsurj : ∀ v ∈ C1, ∃ i : Fin ((C1.card - 1) + 1), P.f i = v)
    {w : V} (hw : RotReachable P w) : ¬ G.Adj u w := by
  intro huw
  obtain ⟨Q, hQ, hQ0⟩ := hw
  have hrQ : Set.range Q.f = Set.range P.f := posaRotPath_range P hQ
  have hrangeP : Set.range P.f = (C1 : Set V) := range_eq_of_hamPath G P C1 hPcov hPsurj
  have hQcov : ∀ i : Fin ((C1.card - 1) + 1), Q.f i ∈ C1 := by
    intro i
    have hi : Q.f i ∈ Set.range Q.f := ⟨i, rfl⟩
    rw [hrQ, hrangeP] at hi
    exact hi
  have hQsurj : ∀ v ∈ C1, ∃ i : Fin ((C1.card - 1) + 1), Q.f i = v := by
    intro v hv
    have hv' : v ∈ (C1 : Set V) := hv
    rw [← hrangeP, ← hrQ] at hv'
    obtain ⟨i, hi⟩ := hv'
    exact ⟨i, hi⟩
  have huw' : G.Adj u (Q.f 0) := by
    rw [hQ0]
    exact huw
  exact hHP ⟨Q, hQcov, hQsurj, huw'⟩

/-- **End endpoint avoids `A`** (Hamilton-path sub-case): the end `P.f (Fin.last …)` of a
Hamilton path of `C1` is not adjacent to `u` (otherwise `P.reverse` is a Hamilton path from
a neighbour of `u`). -/
lemma last_not_A_of_not_hasHamPathFromNu (G : SimpleGraph V) [DecidableRel G.Adj]
    (C1 : Finset V) (u : V) (hHP : ¬ HasHamPathFromNuCellA G C1 u)
    (P : PathVec G (C1.card - 1)) (hPcov : ∀ i : Fin ((C1.card - 1) + 1), P.f i ∈ C1)
    (hPsurj : ∀ v ∈ C1, ∃ i : Fin ((C1.card - 1) + 1), P.f i = v) :
    ¬ G.Adj u (P.f (Fin.last (C1.card - 1))) := by
  intro hub
  refine hHP ⟨P.reverse, ?_, ?_, ?_⟩
  · intro i; exact hPcov i.rev
  · intro v hv
    obtain ⟨i, hi⟩ := hPsurj v hv
    refine ⟨i.rev, ?_⟩
    dsimp only [PathVec.reverse]
    rw [Fin.rev_rev]
    exact hi
  · rw [PathVec.reverse_zero]
    exact hub

/-- **Rotation reachable endpoints lie in `C1`** (Hamilton-path sub-case). -/
lemma rotReachable_mem_C1_of_hamPath (G : SimpleGraph V) [DecidableRel G.Adj]
    (C1 : Finset V) {P : PathVec G (C1.card - 1)}
    (hPcov : ∀ i : Fin ((C1.card - 1) + 1), P.f i ∈ C1)
    (hPsurj : ∀ v ∈ C1, ∃ i : Fin ((C1.card - 1) + 1), P.f i = v)
    {w : V} (hw : RotReachable P w) : w ∈ C1 := by
  obtain ⟨Q, hQ, hQ0⟩ := hw
  have hrQ : Set.range Q.f = Set.range P.f := posaRotPath_range P hQ
  have hrangeP : Set.range P.f = (C1 : Set V) := range_eq_of_hamPath G P C1 hPcov hPsurj
  rw [← hQ0]
  have h0 : Q.f 0 ∈ Set.range Q.f := ⟨0, rfl⟩
  rwa [hrQ, hrangeP] at h0

/-- **Pósa closure in `C1` form** (Hamilton-path sub-case): a `G`-neighbour `x ∈ C1` of a
rotation-reachable `w` lies in `ClosureSet P x` (i.e. `x = b ∨ x ∈ R_rot ∨ x ∈ N_P(R_rot)`). -/
lemma closureSet_of_neighbor_in_C1 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C1 : Finset V) {P : PathVec G (C1.card - 1)}
    (hPcov : ∀ i : Fin ((C1.card - 1) + 1), P.f i ∈ C1)
    (hPsurj : ∀ v ∈ C1, ∃ i : Fin ((C1.card - 1) + 1), P.f i = v)
    {w x : V} (hw : RotReachable P w) (hwx : G.Adj w x) (hx : x ∈ C1) :
    ClosureSet P x := by
  have hrangeP : Set.range P.f = (C1 : Set V) := range_eq_of_hamPath G P C1 hPcov hPsurj
  have hx' : x ∈ Set.range P.f := by
    rw [hrangeP]
    exact hx
  exact posa_closure_rot P hw hwx hx'

/-- **Longest path in `C1`**: a vertex `w ∈ C1` outside a `C1`-longest path `P` is not
adjacent to the start `P.f 0`.  (Adapted from `CaseS2.max_path_not_adj_outside_start`.) -/
lemma max_path_in_C_not_adj_outside_start (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) {k : ℕ} (P : PathVec G k)
    (hPcov : ∀ i : Fin (k + 1), P.f i ∈ C)
    (hmax : ∀ k' : ℕ, (∃ P' : PathVec G k', ∀ i : Fin (k' + 1), P'.f i ∈ C) → k' ≤ k)
    {w : V} (hw : w ∈ C) (hw_out : w ∉ Set.range P.f) :
    ¬ G.Adj (P.f 0) w := by
  intro hadj
  let g : Fin (k + 2) → V := fun i =>
    if h : i.1 = 0 then w else P.f ⟨i.1 - 1, by omega⟩
  have hginj : Function.Injective g := by
    intro i j hij
    dsimp only [g] at hij
    split_ifs at hij with hi hj hj
    · exact Fin.ext (hi.trans hj.symm)
    · exact absurd ⟨_, hij.symm⟩ hw_out
    · exact absurd ⟨_, hij⟩ hw_out
    · have := congrArg Fin.val (P.inj hij); dsimp at this; exact Fin.ext (by omega)
  have hgadj : ∀ i : Fin (k + 1), G.Adj (g i.castSucc) (g i.succ) := by
    intro i
    dsimp only [g]
    simp only [Fin.val_castSucc, Fin.val_succ]
    by_cases hi : i.1 = 0
    · have h1 : ¬ (i.1 + 1 = 0) := by omega
      rw [dif_pos hi, dif_neg h1]
      convert hadj.symm using 2; apply Fin.ext; dsimp; change i.1 + 1 - 1 = 0; omega
    · have h1 : ¬ (i.1 + 1 = 0) := by omega
      rw [dif_neg hi, dif_neg h1]
      have := P.adj ⟨i.1 - 1, by omega⟩
      convert this using 2 <;> (apply Fin.ext; simp; try omega)
  have hgcov : ∀ i : Fin (k + 2), g i ∈ C := by
    intro i
    dsimp only [g]
    split_ifs with h
    · exact hw
    · exact hPcov ⟨i.1 - 1, by omega⟩
  have := hmax (k + 1) ⟨⟨g, hginj, hgadj⟩, hgcov⟩
  omega

/-- **Longest path in `C1`**: a vertex `w ∈ C1` outside `P` is not adjacent to the end
`P.f (Fin.last k)` (symmetric to the start, via `PathVec.reverse`). -/
lemma max_path_in_C_not_adj_outside_end (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) {k : ℕ} (P : PathVec G k)
    (hPcov : ∀ i : Fin (k + 1), P.f i ∈ C)
    (hmax : ∀ k' : ℕ, (∃ P' : PathVec G k', ∀ i : Fin (k' + 1), P'.f i ∈ C) → k' ≤ k)
    {w : V} (hw : w ∈ C) (hw_out : w ∉ Set.range P.f) :
    ¬ G.Adj (P.f (Fin.last k)) w := by
  have hPcov_rev : ∀ i : Fin (k + 1), P.reverse.f i ∈ C := fun i => hPcov i.rev
  have hw_out_rev : w ∉ Set.range P.reverse.f := by
    intro h
    obtain ⟨i, hi⟩ := h
    have : P.f i.rev = w := by simpa [PathVec.reverse] using hi
    exact hw_out ⟨i.rev, this⟩
  have hrev := max_path_in_C_not_adj_outside_start G C P.reverse hPcov_rev hmax hw hw_out_rev
  rwa [PathVec.reverse_zero] at hrev

end WOWII190
