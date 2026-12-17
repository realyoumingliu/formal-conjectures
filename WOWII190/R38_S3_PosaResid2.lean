import WOWII190.R38_S3_PosaResid
import WOWII190.R38_S3_PosaCore
import WOWII190.R38_S3_CellA
import WOWII190.Defs

/-!
# `R38_S3_PosaResid2.lean` — s3 wrap-up (session 2): corrected residual `PosaResidualMin`

## Why a second residual file

The literal `PosaResidual` of `R38_S3_PosaResid.lean` is **false**: it omits the
ambient hypothesis

    hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v

of the calling context of the `hPosa` slot.  Concrete counterexample (verified by
`s3/cex_posaresidual.py`):

* `V = {0,…,8, u=9, z=10}`, `n = 11`;
* `C1 = {0,…,8}` induces the path `0-1-2-3-4-5-6-7-8` (`P9`);
* `A = {4,5}`, `u` adjacent to `4, 5, z`; `z` adjacent only to `u`.

All hypotheses of `PosaResidual` hold (`C1` connected, `deg z = 1`, `u ~ z`,
`9 ≤ n ≤ 11`, `Δ ≤ 5`, `|A| = 2`, `|C1| + 2|A| = 13 ≤ 14`,
`¬ HasHamPathFromNuCellA` because a Hamilton path of `P9` must start at `0` or `8`),
yet **every** connected `D₀` with `|D₀| ≤ 3` has `|extN G D₀| ≤ 3 < 6`.
The graph fails `hrest` (`deg 0 = 1`, `deg 1 = 2`, …).  The residual catalogue
(`s3/RESIDUAL_CATALOGUE.md`, 135 instances / 55 graphs) is enumerated **with**
`hrest`, so the correct statement must include it.

This file therefore provides the corrected residual `PosaResidualMin` (same as
`PosaResidual` plus `hrest`), and re-derives the `hPosa` slot and the Final
assembly from it:

* `PosaResidualMin G z` — corrected residual (135 instances / 55 graphs, 135/135
  verified computationally);
* `cellA_ls_ge_six_of_posaResidualMin` — reduction to `6 ≤ Ls G`;
* `hPosa_of_posaResidualMin` — the `hPosa` slot with `PosaResidualMin` discharged;
* `delZ_s3_9to13_of_posaResidualMin` — `Theorem_S3_N9to13_Final.delZ_s3_9to13`
  with the `hPosa` slot filled from `PosaResidualMin`;
* `WitnessSmall G C1 u` — explicit witness-shape disjunction (`{x,y}`, `{u,a,b}`,
  `{x,y,z}` with `≥ 6` external neighbours) and
  `posaResidualMin_of_witnessSmall` — `PosaResidualMin` follows from the
  existence of such a small witness; this matches the computational rules
  (`{x,y}` 132/135, `{u,a,b}` 133/135, connected triple 135/135).

`PosaResidualMin` is **not proved** here; it is verified exhaustively on the 135
residual instances. 0 `sorry`, 0 new axioms, NO `native_decide`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## 1. The corrected residual statement -/

/-- **Corrected residual** (`PosaResidual` **plus** `hrest : ∀ v ≠ z, 3 ≤ deg v`,
which is an ambient hypothesis of the `hPosa` call site and is required: without
it `PosaResidual` has the counterexample `s3/cex_posaresidual.py`).

Hypotheses `C1 = (univ.erase u).erase z`, `u ~ z`, `C1` connected, `deg z = 1`,
`hrest`, `9 ≤ n ≤ 11`, `¬ HasHamPathFromNuCellA`, `Δ ≤ 5`, `|A| ∈ {2,3}`,
`|C1| + 2|A| ≤ 14`; conclusion `∃ D₀, |D₀| ≤ 3`, connected, `≥ 6` external
neighbours.  Matches `s3/RESIDUAL_CATALOGUE.md` (135 `(graph, A)` instances over
55 pairwise non-isomorphic graphs, verified 135/135). -/
def PosaResidualMin (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) : Prop :=
  ∀ (u : V) (C1 : Finset V), C1 = (Finset.univ.erase u).erase z →
    G.Adj u z → IsConnectedSet G C1 → G.degree z = 1 →
    (∀ v : V, v ≠ z → 3 ≤ G.degree v) →
    9 ≤ Fintype.card V → Fintype.card V ≤ 11 →
    ¬ HasHamPathFromNuCellA G C1 u →
    (∀ v : V, G.degree v ≤ 5) →
    ((G.neighborFinset u ∩ C1).card = 2 ∨ (G.neighborFinset u ∩ C1).card = 3) →
    C1.card + 2 * (G.neighborFinset u ∩ C1).card ≤ 14 →
    ∃ D₀ : Finset V, D₀.card ≤ 3 ∧ D₀.Nonempty ∧
      (G.induce (D₀ : Set V)).Connected ∧ 6 ≤ (extN G D₀).card

/-! ## 1b. Bridge: `extN` is the union of neighbour finsets, minus `D₀` -/

/-- `extN G D₀` is the union of the `G`-neighbour finsets of `D₀`, with `D₀` removed. -/
lemma extN_eq_biUnion (G : SimpleGraph V) [DecidableRel G.Adj] (D₀ : Finset V) :
    extN G D₀ = (D₀.biUnion (fun x => G.neighborFinset x)) \ D₀ := by
  ext v
  simp only [mem_extN, Finset.mem_sdiff, Finset.mem_biUnion, G.mem_neighborFinset]
  constructor
  · rintro ⟨hv, x, hx, hadj⟩
    exact ⟨⟨x, hx, hadj⟩, hv⟩
  · rintro ⟨⟨x, hx, hadj⟩, hv⟩
    exact ⟨hv, x, hx, hadj⟩

/-- Pair form: matches the count set of `cellA_ls_ge_six_of_pair_ext` /
`ls_ge_six_of_two_nbr_union`. -/
lemma extN_pair_eq (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    extN G {x, y} = ((G.neighborFinset x ∪ G.neighborFinset y) \ {x, y}) := by
  rw [extN_eq_biUnion]
  simp

/-- Triple form: matches the count set of `cellA_ls_ge_six_of_uab_ext`. -/
lemma extN_triple_eq (G : SimpleGraph V) [DecidableRel G.Adj] (x y z : V) :
    extN G {x, y, z} =
      ((G.neighborFinset x ∪ G.neighborFinset y ∪ G.neighborFinset z) \ {x, y, z}) := by
  rw [extN_eq_biUnion]
  simp

/-! ## 2. Reduction: `PosaResidualMin` fills the `hPosa` slot -/

/-- **Reduction of the `hPosa` socket to `PosaResidualMin`**: identical bucket proof
to `R38_S3_PosaResid.cellA_ls_ge_six_of_posaResidual`, but passing `hrest` into the
residual (which is what makes the residual true). -/
theorem cellA_ls_ge_six_of_posaResidualMin (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hn9 : 9 ≤ Fintype.card V) (hR : PosaResidualMin G z) :
    ∀ (u : V) (C1 : Finset V), C1 = (Finset.univ.erase u).erase z →
      G.Adj u z → IsConnectedSet G C1 → G.degree z = 1 → Fintype.card V ≤ 11 →
      ¬ HasHamPathFromNuCellA G C1 u → (6 : ℝ) ≤ Ls G := by
  intro u C1 hC1eq huz hC1conn hdz1 hn11 hHP
  have hne : u ≠ z := huz.ne
  obtain ⟨hcardV, hdu⟩ := cellA_card_rel G z u huz C1 hC1eq
  have hm7 : 7 ≤ C1.card := by omega
  have hdu3 : 3 ≤ G.degree u := hrest u hne
  by_cases hA5 : 5 ≤ (G.neighborFinset u ∩ C1).card
  · exact cellA_ls_ge_six_of_A_ge_five G hConn z u huz C1 hC1eq hA5
  by_cases hhigh : 15 ≤ C1.card + 2 * (G.neighborFinset u ∩ C1).card
  · exact cellA_ls_ge_six_of_highA G hConn z u huz hrest C1 hC1eq
      (Or.inr ⟨hdz1, hhigh⟩)
  · have hA23 : (G.neighborFinset u ∩ C1).card = 2 ∨
        (G.neighborFinset u ∩ C1).card = 3 := by omega
    have h14 : C1.card + 2 * (G.neighborFinset u ∩ C1).card ≤ 14 := by omega
    by_cases hdeg6 : ∃ v : V, 6 ≤ G.degree v
    · obtain ⟨v, hv⟩ := hdeg6
      exact ls_ge_six_of_degree_ge_six G hConn v hv
    · have hle5 : ∀ v : V, G.degree v ≤ 5 := fun v => by
        by_contra h
        exact hdeg6 ⟨v, by omega⟩
      obtain ⟨D₀, -, hneD, hconnD, h6⟩ :=
        hR u C1 hC1eq huz hC1conn hdz1 hrest hn9 hn11 hHP hle5 hA23 h14
      exact ls_ge_six_of_extN G hConn D₀ hneD hconnD h6

/-- **The socket `hPosa`** (exact shape expected by `Theorem_S3_N9to13_Final.delZ_s3_9to13`),
closed from the corrected residual `PosaResidualMin`. -/
theorem hPosa_of_posaResidualMin (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hdz : G.degree z < 3) (hn9 : 9 ≤ Fintype.card V) (hn13 : Fintype.card V ≤ 13)
    (hnot2 : ¬ IsTwoConnected G)
    (hR : PosaResidualMin G z) :
    ∀ (u : V) (C1 : Finset V), C1 = (Finset.univ.erase u).erase z →
      G.Adj u z → IsConnectedSet G C1 → G.degree z = 1 → Fintype.card V ≤ 11 →
      ¬ HasHamPathFromNuCellA G C1 u → (6 : ℝ) ≤ Ls G :=
  cellA_ls_ge_six_of_posaResidualMin G hConn z hrest hn9 hR

/-- **`delZ_s3_9to13` with the `hPosa` slot discharged from `PosaResidualMin`**
(the other two slots are wired in the Final file).  Since the counterexample to
the literal `PosaResidual` fails `hrest`, this statement is the correct s3
closure interface. -/
theorem delZ_s3_9to13_of_posaResidualMin [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hdz : G.degree z < 3) (hn9 : 9 ≤ Fintype.card V) (hn13 : Fintype.card V ≤ 13)
    (hnot2 : ¬ IsTwoConnected G)
    (hR : PosaResidualMin G z) :
    IsTraceable G ∨ (6 : ℝ) ≤ Ls G :=
  delZ_s3_9to13 G hConn z hrest hdz hn9 hn13 hnot2
    (hPosa_of_posaResidualMin G hConn z hrest hdz hn9 hn13 hnot2 hR)

/-! ## 3. Witness-shape reduction -/

/-- Connected induced subgraph on `{x, y, z}` when `x ~ y ~ z` and `x ≠ z`
(re-export of `connected_induce_triple` with the `u, a, b` naming). -/
lemma connected_induce_triple_path (G : SimpleGraph V) {x y z : V}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : x ≠ z) :
    (G.induce (({x, y, z} : Finset V) : Set V)).Connected :=
  connected_induce_triple G hxy hyz hxz

/-- **Small witness shapes**: an adjacent pair in `C1`, a `{u, a, b}` triple with
`a ∈ A`, or a connected triple in `C1`, each with `≥ 6` external neighbours.
(These are the shapes of the computationally verified rules: `{x,y}` 132/135,
`{u,a,b}` 133/135, connected triple 135/135.) -/
def WitnessSmall (G : SimpleGraph V) [DecidableRel G.Adj] (C1 : Finset V) (u : V) : Prop :=
  (∃ x ∈ C1, ∃ y ∈ C1, G.Adj x y ∧ 6 ≤ (extN G {x, y}).card) ∨
  (∃ a ∈ C1, ∃ b ∈ C1, G.Adj u a ∧ G.Adj a b ∧ 6 ≤ (extN G {u, a, b}).card) ∨
  (∃ x ∈ C1, ∃ y ∈ C1, ∃ z ∈ C1, G.Adj x y ∧ G.Adj y z ∧ x ≠ z ∧
    6 ≤ (extN G {x, y, z}).card)

/-- **`PosaResidualMin` follows from the small-witness condition**: if every residual
context admits a pair / `{u,a,b}` / connected-triple witness, then `PosaResidualMin`
holds (the `{|D₀| ≤ 3}` conclusion is immediate from `connected_induce_pair`,
`connected_induce_triple`, `connected_induce_triple_path`). -/
theorem posaResidualMin_of_witnessSmall (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    (h : ∀ (u : V) (C1 : Finset V), C1 = (Finset.univ.erase u).erase z →
      G.Adj u z → IsConnectedSet G C1 → G.degree z = 1 →
      (∀ v : V, v ≠ z → 3 ≤ G.degree v) →
      9 ≤ Fintype.card V → Fintype.card V ≤ 11 →
      ¬ HasHamPathFromNuCellA G C1 u →
      (∀ v : V, G.degree v ≤ 5) →
      ((G.neighborFinset u ∩ C1).card = 2 ∨ (G.neighborFinset u ∩ C1).card = 3) →
      C1.card + 2 * (G.neighborFinset u ∩ C1).card ≤ 14 →
      WitnessSmall G C1 u) :
    PosaResidualMin G z := by
  intro u C1 hC1eq huz hC1conn hdz1 hrest hn9 hn11 hHP hle5 hA23 h14
  have huC1 : u ∉ C1 := by
    rw [hC1eq]; intro hh
    exact (Finset.mem_erase.mp (Finset.mem_erase.mp hh).2).1 rfl
  rcases h u C1 hC1eq huz hC1conn hdz1 hrest hn9 hn11 hHP hle5 hA23 h14 with
    hpair | huab | htri
  · obtain ⟨x, hxC1, y, hyC1, hxy, h6⟩ := hpair
    have hxne : x ≠ y := hxy.ne
    refine ⟨{x, y}, ?_, ⟨x, Finset.mem_insert_self x _⟩,
      connected_induce_pair G hxy, ?_⟩
    · rw [Finset.card_pair hxne]; omega
    · simpa using h6
  · obtain ⟨a, haC1, b, hbC1, hua, hab, h6⟩ := huab
    have hub : u ≠ b := fun h => huC1 (h ▸ hbC1)
    have huane : u ≠ a := hua.ne
    have hane : a ≠ b := hab.ne
    refine ⟨{u, a, b}, ?_, ⟨u, Finset.mem_insert_self u _⟩,
      connected_induce_triple G hua hab hub, ?_⟩
    · have hcard : ({u, a, b} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [huane, hub]), Finset.card_pair hane]
      omega
    · simpa using h6
  · obtain ⟨x, hxC1, y, hyC1, z', hzC1, hxy, hyz, hxz, h6⟩ := htri
    have hxne : x ≠ y := hxy.ne
    have hyne : y ≠ z' := hyz.ne
    refine ⟨{x, y, z'}, ?_, ⟨x, Finset.mem_insert_self x _⟩,
      connected_induce_triple_path G hxy hyz hxz, ?_⟩
    · have hcard : ({x, y, z'} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hxne, hxz]), Finset.card_pair hyne]
      omega
    · simpa using h6

/-! ## 4. Bridges from the computational rules to `PosaResidualMin` -/

/-- The standard `{u,a,b}` count set (as in `cellA_ls_ge_six_of_uab_ext`) is contained
in `extN G {u, a, b}`. -/
lemma uab_standard_subset_extN (G : SimpleGraph V) [DecidableRel G.Adj]
    (z u a b : V) (huz : G.Adj u z) (C1 : Finset V)
    (hC1eq : C1 = (Finset.univ.erase u).erase z)
    (haC1 : a ∈ C1) (hbC1 : b ∈ C1) :
    ({z} ∪ (((G.neighborFinset u ∩ C1) \ {a, b}) ∪
      ((G.neighborFinset a ∩ C1) \ {a, b}) ∪
      ((G.neighborFinset b ∩ C1) \ {a, b}))) ⊆ extN G {u, a, b} := by
  classical
  have hzC1 : z ∉ C1 := by
    rw [hC1eq]; intro h; exact (Finset.mem_erase.mp h).1 rfl
  have huC1 : u ∉ C1 := by
    rw [hC1eq]; intro h
    exact (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  have huzne : u ≠ z := huz.ne
  have haz : a ≠ z := fun h => hzC1 (h ▸ haC1)
  have hbz : b ≠ z := fun h => hzC1 (h ▸ hbC1)
  have hpiece : ∀ (x : V) (hx : x ∈ ({u, a, b} : Finset V)),
      ∀ v ∈ (G.neighborFinset x ∩ C1) \ {a, b},
        v ∉ ({u, a, b} : Finset V) ∧ ∃ y ∈ ({u, a, b} : Finset V), G.Adj y v := by
    intro x hx v hv
    obtain ⟨hvN, hvnot⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨hNx, hC1⟩ := Finset.mem_inter.mp hvN
    refine ⟨?_, x, hx, (G.mem_neighborFinset x v).mp hNx⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => huC1 (h ▸ hC1),
      fun h => hvnot (Finset.mem_insert.mpr (Or.inl h)),
      fun h => hvnot (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))⟩
  intro v hv
  rw [Finset.mem_union] at hv
  rw [mem_extN]
  rcases hv with hvz | hvrest
  · rw [Finset.mem_singleton.mp hvz]
    refine ⟨?_, u, by simp, huz⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨huzne.symm, haz.symm, hbz.symm⟩
  · rw [Finset.mem_union, Finset.mem_union] at hvrest
    rcases hvrest with (h | h) | h
    · exact hpiece u (by simp) v h
    · exact hpiece a (by simp) v h
    · exact hpiece b (by simp) v h

/-- **Reduction to the computational rules**: `PosaResidualMin` follows if every
residual context admits one of

* `{x, y} ⊆ C1` with `x ~ y` and `|extN {x,y}| ≥ 6`  (132/135 instances),
* `a ∈ C1`, `b ∈ C1`, `u ~ a ~ b` with the standard `{z} ∪ (...)` count `≥ 6`
  (the `{u,a,b}` rule, 133/135),
* `{x, y, z'} ⊆ C1` connected (`x ~ y ~ z'`, `x ≠ z'`) with `|extN {x,y,z'}| ≥ 6`
  (covers the remaining instances, e.g. `HCQQThi`, `D₀ = {2,7,8}`). -/
theorem posaResidualMin_of_rules (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    (h : ∀ (u : V) (C1 : Finset V), C1 = (Finset.univ.erase u).erase z →
      G.Adj u z → IsConnectedSet G C1 → G.degree z = 1 →
      (∀ v : V, v ≠ z → 3 ≤ G.degree v) →
      9 ≤ Fintype.card V → Fintype.card V ≤ 11 →
      ¬ HasHamPathFromNuCellA G C1 u →
      (∀ v : V, G.degree v ≤ 5) →
      ((G.neighborFinset u ∩ C1).card = 2 ∨ (G.neighborFinset u ∩ C1).card = 3) →
      C1.card + 2 * (G.neighborFinset u ∩ C1).card ≤ 14 →
      (∃ x ∈ C1, ∃ y ∈ C1, G.Adj x y ∧ 6 ≤ (extN G {x, y}).card) ∨
      (∃ a ∈ C1, ∃ b ∈ C1, G.Adj u a ∧ G.Adj a b ∧
        6 ≤ ({z} ∪ (((G.neighborFinset u ∩ C1) \ {a, b}) ∪
          ((G.neighborFinset a ∩ C1) \ {a, b}) ∪
          ((G.neighborFinset b ∩ C1) \ {a, b}))).card) ∨
      (∃ x ∈ C1, ∃ y ∈ C1, ∃ w ∈ C1, G.Adj x y ∧ G.Adj y w ∧ x ≠ w ∧
        6 ≤ (extN G {x, y, w}).card)) :
    PosaResidualMin G z := by
  refine posaResidualMin_of_witnessSmall G z (fun u C1 hC1eq huz hC1conn hdz1 hrest
    hn9 hn11 hHP hle5 hA23 h14 => ?_)
  rcases h u C1 hC1eq huz hC1conn hdz1 hrest hn9 hn11 hHP hle5 hA23 h14 with
    hpair | huab | htri
  · exact Or.inl hpair
  · obtain ⟨a, haC1, b, hbC1, hua, hab, h6⟩ := huab
    refine Or.inr (Or.inl ⟨a, haC1, b, hbC1, hua, hab, ?_⟩)
    exact le_trans h6 (Finset.card_le_card
      (uab_standard_subset_extN G z u a b huz C1 hC1eq haC1 hbC1))
  · exact Or.inr (Or.inr htri)

end WOWII190
