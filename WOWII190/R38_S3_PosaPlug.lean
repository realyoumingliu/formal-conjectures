import WOWII190.R38_S3_CellA
import WOWII190.R38_Posa_Leaves

/-!
# `R38_S3_PosaPlug.lean` — cell (A) hPosa plug-in: assembly layer (0 sorry)

This module builds the **assembly** that turns the cell-(A) Pósa core
(`CellAPosaCore`, the refined disjunction below) into the leaf-number target
`(6 : ℝ) ≤ Ls G`.  It does **not** yet prove the core disjunction from
`¬ HasHamPathFromNuCellA G C1 u`; that is the (hard) Pósa-rotation step in
`R38_CellA_Core.lean`.  Once `cellA_posaCore_of_not_hamPath` lands, the
composition `cellA_ls_ge_six_of_not_hamPath` below is the exact cut-file
plug-in `hPosa` (up to the cut file making `HasHamPathFromNu` public, which is
definitionally `HasHamPathFromNuCellA`).

The four branches of `CellAPosaCore` mirror the geng-verified witness shapes
(`bf_cellA_disj.py` / `bf_cellA_DcapA.py` / `bf_cellA_fail.py`, n = 9,10):

1. `∃ v, 6 ≤ G.degree v` — `ls_ge_six_of_degree_ge_six`.
2. a subtree `T` of `G` spanning `C1` with `≥ 5` leaves and a non-leaf `a ~ u` —
   `ls_ge_six_of_subtree_C1_plus_leaf_z` (attach `u` to `a`, `z` as leaf).
3. a 5-star `s₀`-`S₀` plus 2-star `w₀`-`S₁` — `ls_ge_six_of_star_plus_leaf_star`.
4. a double star (u-star ≥4 + h-star ≥2 + w-star ≥2) — `ls_ge_six_of_double_star`.

0 `sorry`, 0 custom axioms, NO `native_decide`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Branch (ii): a subtree of `G` spanning `C1` with at least 5 leaves and a non-leaf `a`
adjacent to `u` (so `u` can be attached to `a`, then `z` as a leaf). -/
def CellALeafWitness (G : SimpleGraph V) [DecidableRel G.Adj] (C1 : Finset V) (u : V) : Prop :=
  ∃ T : Subgraph G, IsTree T.coe ∧ T.verts = (C1 : Set V) ∧ 5 ≤ (leafFinset T).card ∧
    ∃ a : V, G.Adj a u ∧ a ∈ T.verts ∧ 2 ≤ T.degree a

/-- Branch (iii): a 5-star `s₀`-`S₀` plus a 2-star `w₀`-`S₁` (disjoint from `S₀ ∪ {s₀}`). -/
def CellAStarWitness (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ s₀ : V, ∃ S₀ : Finset V, (∀ w ∈ S₀, G.Adj s₀ w) ∧ 5 ≤ S₀.card ∧
    ∃ w₀ ∈ S₀, ∃ S₁ : Finset V, (∀ x ∈ S₁, G.Adj w₀ x) ∧
      (∀ x ∈ S₁, x ≠ s₀ ∧ x ∉ S₀) ∧ 2 ≤ S₁.card

/-- Branch (iv): a double star — `u`-star on `S₀` (≥4), bridge leaf `a`-`h`,
`h`-star on `S₂` (≥2), bridge leaf `w`, `w`-star on `S₃` (≥2). -/
def CellADoubleStarWitness (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ (u : V) (S₀ : Finset V), (∀ v ∈ S₀, G.Adj u v) ∧
    ∃ (a : V), a ∈ S₀ ∧ ∃ (h : V), G.Adj a h ∧ (h ≠ u ∧ h ∉ S₀) ∧
      ∃ (S₂ : Finset V), (∀ v ∈ S₂, G.Adj h v) ∧
        ∃ (w : V), w ∈ S₂ ∧ (∀ v ∈ S₂, v ≠ u ∧ v ∉ S₀ ∧ v ≠ h) ∧
          ∃ (S₃ : Finset V), (∀ v ∈ S₃, G.Adj w v) ∧
            (∀ v ∈ S₃, v ≠ u ∧ v ∉ S₀ ∧ v ≠ h ∧ v ∉ S₂ ∧ v ≠ w) ∧
            4 ≤ S₀.card ∧ 2 ≤ S₂.card ∧ 2 ≤ S₃.card

/-- **Cell-(A) Pósa core disjunction** (refined): the output the Pósa-rotation step
`cellA_posaCore_of_not_hamPath` must produce from `¬ HasHamPathFromNuCellA G C1 u`. -/
def CellAPosaCore (G : SimpleGraph V) [DecidableRel G.Adj] (C1 : Finset V) (u : V) : Prop :=
  (∃ v : V, 6 ≤ G.degree v) ∨ CellALeafWitness G C1 u ∨
  CellAStarWitness G ∨ CellADoubleStarWitness G

/-- **Assembly**: each branch of `CellAPosaCore` gives `(6 : ℝ) ≤ Ls G`. -/
theorem cellA_ls_ge_six_of_posaCore (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z u : V) (huz : G.Adj u z)
    (C1 : Finset V) (huzC1 : u ∉ C1) (hzC1 : z ∉ C1)
    (hcover : Finset.univ = insert z (insert u C1))
    (h : CellAPosaCore G C1 u) : (6 : ℝ) ≤ Ls G := by
  rcases h with hdeg | hleaf | hstar | hdstar
  · obtain ⟨v, hv⟩ := hdeg
    exact ls_ge_six_of_degree_ge_six G hConn v hv
  · obtain ⟨T, hT, hTverts, hL, a, hau, haT, haint⟩ := hleaf
    exact ls_ge_six_of_subtree_C1_plus_leaf_z G hConn z u huz C1 huzC1 hzC1 hcover
      T hTverts hT a hau haT haint hL
  · obtain ⟨s₀, S₀, hS₀_adj, hS₀_card, w₀, hw₀, S₁, hS₁_adj, hS₁_disj, hS₁_card⟩ := hstar
    exact ls_ge_six_of_star_plus_leaf_star G hConn s₀ S₀ hS₀_adj hS₀_card hw₀ S₁
      hS₁_adj hS₁_disj hS₁_card
  · obtain ⟨u₀, S₀, hS₀_adj, a, haS₀, h, hah, hh_not, S₂, hS₂_adj, w, hwS₂, hS₂_disj,
      S₃, hS₃_adj, hS₃_disj, hS₀_card, hS₂_card, hS₃_card⟩ := hdstar
    exact ls_ge_six_of_double_star G hConn u₀ S₀ hS₀_adj haS₀ hah hh_not S₂ hS₂_adj
      hwS₂ hS₂_disj S₃ hS₃_adj hS₃_disj hS₀_card hS₂_card hS₃_card

/-- **Cell-(A) plug-in assembly** (`hPosa` shape): from `C1 = (univ.erase u).erase z`
and the Pósa core, `¬ HasHamPathFromNuCellA G C1 u` forces `(6 : ℝ) ≤ Ls G`. -/
theorem cellA_ls_ge_six_of_not_hamPath (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z u : V) (huz : G.Adj u z)
    (C1 : Finset V) (hC1eq : C1 = (Finset.univ.erase u).erase z)
    (hCore : ¬ HasHamPathFromNuCellA G C1 u → CellAPosaCore G C1 u) :
    ¬ HasHamPathFromNuCellA G C1 u → (6 : ℝ) ≤ Ls G := by
  intro hHP
  have huzC1 : u ∉ C1 := by
    rw [hC1eq]
    intro h
    exact (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  have hzC1 : z ∉ C1 := by
    rw [hC1eq]
    intro h
    exact (Finset.mem_erase.mp h).1 rfl
  have hcover : Finset.univ = insert z (insert u C1) := by
    ext x
    constructor
    · intro _
      simp only [Finset.mem_insert]
      by_cases hxz : x = z
      · exact Or.inl hxz
      · by_cases hxu : x = u
        · exact Or.inr (Or.inl hxu)
        · exact Or.inr (Or.inr (by
            rw [hC1eq]
            exact Finset.mem_erase.mpr ⟨hxz, Finset.mem_erase.mpr ⟨hxu, Finset.mem_univ x⟩⟩))
    · intro _
      exact Finset.mem_univ x
  exact cellA_ls_ge_six_of_posaCore G hConn z u huz C1 huzC1 hzC1 hcover (hCore hHP)

end WOWII190
