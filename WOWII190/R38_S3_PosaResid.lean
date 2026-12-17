import WOWII190.Theorem_S3_N9to13_Final
import WOWII190.R38_S3_PosaCore
import WOWII190.R38_S3_PosaPlug
import WOWII190.R38_S3_CellA
import WOWII190.Defs

/-!
# `R38_S3_PosaResid.lean` — socket `hPosa`: formal reduction to the explicit residual

`Theorem_S3_N9to13_Final.lean` has **one** remaining socket, the weakened `hPosa`:

```lean
∀ (u : V) (C1 : Finset V), C1 = (Finset.univ.erase u).erase z →
  G.Adj u z → IsConnectedSet G C1 → G.degree z = 1 → Fintype.card V ≤ 11 →
  ¬ HasHamPathFromNuCellA G C1 u → (6 : ℝ) ≤ Ls G
```

(ambient hyps of `delZ_s3_9to13`: `hConn`, `hrest : ∀ v ≠ z, 3 ≤ deg v`, `hdz : deg z < 3`,
`hn9 : 9 ≤ n`, `hn13 : n ≤ 13`, `hnot2`).

## What this file provides

1. `extN G D₀` — the external neighbourhood `N_G(D₀) \ D₀`, and `ls_ge_six_of_extN`:
   a connected nonempty `D₀` with `|extN G D₀| ≥ 6` forces `6 ≤ Ls G` (wrapper of
   `ls_ge_six_of_ext_nbrs`).

2. Two reusable *witness* lemmas turning concrete external-neighbour counts into
   `6 ≤ Ls G`:
   * `cellA_ls_ge_six_of_pair_ext` — `D₀ = {x, y} ⊆ C1` (covers 132/135 residual instances);
   * `cellA_ls_ge_six_of_uab_ext` — `D₀ = {u, a, b}`, `a ∈ A`, `a ~ b` (covers 133/135).

3. `PosaResidual G z` — **the residual statement**, an explicit `Prop` whose hypotheses are
   exactly the residual catalogue's filter (`s3/RESIDUAL_CATALOGUE.md`: 135 `(graph, A)`
   instances over 55 pairwise non-isomorphic graphs, verified computationally 135/135):

   hypotheses `C1 = (univ.erase u).erase z`, `u ~ z`, `C1` connected, `deg z = 1`,
   `9 ≤ n ≤ 11`, `¬ HasHamPathFromNuCellA`, `Δ ≤ 5`, `|A| ∈ {2,3}`, `|C1| + 2|A| ≤ 14`;
   conclusion `∃ D₀, |D₀| ≤ 3, D₀` nonempty, connected, `|extN G D₀| ≥ 6`.

4. `cellA_ls_ge_six_of_posaResidual` — **the reduction**: under the ambient hypotheses
   (`hConn`, `hrest`, `hn9`), `PosaResidual G z` implies the `hPosa` statement.  Proof:
   case split on `|A| ≥ 5` (`cellA_ls_ge_six_of_A_ge_five`), `|C1| + 2|A| ≥ 15`
   (`cellA_ls_ge_six_of_highA`, dead-leaf Kleitman–West), `∃ v, 6 ≤ deg v`
   (`ls_ge_six_of_degree_ge_six`), else `PosaResidual` + `ls_ge_six_of_extN`.

5. `hPosa_of_posaResidual` — the socket statement itself, and
   `delZ_s3_9to13_of_posaResidual` — `Theorem_S3_N9to13_Final.delZ_s3_9to13` with the
   `hPosa` slot discharged from `PosaResidual`.

## Status of the residual

`PosaResidual` is **not proved in Lean here**; it is verified exhaustively on the 135
residual instances (`s3/RESIDUAL_CATALOGUE.md`, `s3/r38b_*.py`).  Closing it is the only
remaining mathematical obligation for the `hPosa` socket.

0 `sorry`, 0 new axioms, NO `native_decide`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## 1. External neighbourhood and the `extN` bridge -/

/-- External neighbourhood `N_G(D₀) \ D₀` of a finset `D₀`. -/
def extN (G : SimpleGraph V) [DecidableRel G.Adj] (D₀ : Finset V) : Finset V :=
  Finset.univ.filter (fun v : V => v ∉ D₀ ∧ ∃ x ∈ D₀, G.Adj x v)

@[simp] lemma mem_extN (G : SimpleGraph V) [DecidableRel G.Adj] (D₀ : Finset V) (v : V) :
    v ∈ extN G D₀ ↔ v ∉ D₀ ∧ ∃ x ∈ D₀, G.Adj x v := by
  simp [extN]

/-- **Bridge**: a connected nonempty `D₀` with `≥ 6` external neighbours forces `6 ≤ Ls G`. -/
theorem ls_ge_six_of_extN (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (D₀ : Finset V) (hne : D₀.Nonempty)
    (hconn : (G.induce (D₀ : Set V)).Connected)
    (h6 : 6 ≤ (extN G D₀).card) : (6 : ℝ) ≤ Ls G :=
  ls_ge_six_of_ext_nbrs G hConn D₀ hne hconn h6

/-- Induced subgraph on a two-element finset with an edge is connected. -/
lemma connected_induce_pair (G : SimpleGraph V) {x y : V} (hxy : G.Adj x y) :
    (G.induce (({x, y} : Finset V) : Set V)).Connected := by
  haveI : Nonempty (({x, y} : Finset V) : Set V) := ⟨⟨x, by simp⟩⟩
  refine SimpleGraph.Connected.mk fun a b => ?_
  by_cases hab : a = b
  · subst hab; exact ⟨Walk.nil⟩
  · have ha : a.1 = x ∨ a.1 = y := by simpa using a.2
    have hb : b.1 = x ∨ b.1 = y := by simpa using b.2
    have hadj : (G.induce (({x, y} : Finset V) : Set V)).Adj a b := by
      change G.Adj a.1 b.1
      rcases ha with ha' | ha' <;> rcases hb with hb' | hb'
      · exact absurd (Subtype.ext (by rw [ha', hb'])) hab
      · rw [ha', hb']; exact hxy
      · rw [ha', hb']; exact hxy.symm
      · exact absurd (Subtype.ext (by rw [ha', hb'])) hab
    exact ⟨Walk.cons hadj Walk.nil⟩

/-- Induced subgraph on `{u, a, b}` with edges `u ~ a`, `a ~ b` (`b ≠ u`) is connected. -/
lemma connected_induce_triple (G : SimpleGraph V) {u a b : V}
    (hau : G.Adj u a) (hab : G.Adj a b) (hub : u ≠ b) :
    (G.induce (({u, a, b} : Finset V) : Set V)).Connected := by
  haveI : Nonempty (({u, a, b} : Finset V) : Set V) := ⟨⟨u, by simp⟩⟩
  have hwalk : ∀ x : ({u, a, b} : Finset V),
      Nonempty ((G.induce (({u, a, b} : Finset V) : Set V)).Walk ⟨u, by simp⟩ x) := by
    intro x
    have hx : x.1 = u ∨ x.1 = a ∨ x.1 = b := by
      have h2 := x.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      exact h2
    rcases hx with h | h | h
    · exact ⟨Walk.nil.copy rfl (Subtype.ext h).symm⟩
    · have hpa : (G.induce (({u, a, b} : Finset V) : Set V)).Adj ⟨u, by simp⟩ x := by
        change G.Adj u x.1
        rw [h]; exact hau
      exact ⟨Walk.cons hpa Walk.nil⟩
    · have hpb : (G.induce (({u, a, b} : Finset V) : Set V)).Adj ⟨a, by simp⟩ x := by
        change G.Adj a x.1
        rw [h]; exact hab
      have hpa : (G.induce (({u, a, b} : Finset V) : Set V)).Adj ⟨u, by simp⟩ ⟨a, by simp⟩ := by
        change G.Adj u a
        exact hau
      exact ⟨Walk.cons hpa (Walk.cons hpb Walk.nil)⟩
  refine SimpleGraph.Connected.mk fun p q => ?_
  obtain ⟨wp⟩ := hwalk p
  obtain ⟨wq⟩ := hwalk q
  exact ⟨wp.reverse.append wq⟩

/-! ## 2. Reusable witness lemmas -/

/-- **Pair witness inside `C1`**: if `x, y ∈ C1`, `x ~ y`, at least `5` vertices of `C1`
other than `x, y` are adjacent to `x` or to `y`, and one of `x, y` is adjacent to `u`,
then `6 ≤ Ls G` (so `D₀ = {x, y}` has `≥ 6` external neighbours). -/
theorem cellA_ls_ge_six_of_pair_ext (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z u x y : V) (huz : G.Adj u z)
    (C1 : Finset V) (hC1eq : C1 = (Finset.univ.erase u).erase z)
    (hxC1 : x ∈ C1) (hyC1 : y ∈ C1) (hxy : G.Adj x y)
    (h5 : 5 ≤ (((G.neighborFinset x ∩ C1) ∪ (G.neighborFinset y ∩ C1)) \ {x, y}).card)
    (hAu : G.Adj u x ∨ G.Adj u y) : (6 : ℝ) ≤ Ls G := by
  classical
  have huC1 : u ∉ C1 := by
    rw [hC1eq]; intro h
    exact (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  have hux : u ≠ x := fun h => huC1 (h.symm ▸ hxC1)
  have huy : u ≠ y := fun h => huC1 (h.symm ▸ hyC1)
  set S : Finset V := ((G.neighborFinset x ∩ C1) ∪ (G.neighborFinset y ∩ C1)) \ {x, y}
    with hSdef
  have hSC1 : S ⊆ C1 := by
    intro v hv
    rw [hSdef, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter,
      Finset.mem_inter] at hv
    rcases hv.1 with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
  have hSsub : S ⊆ extN G {x, y} := by
    intro v hv
    rw [hSdef, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter,
      Finset.mem_inter] at hv
    obtain ⟨hvunion, hvnot⟩ := hv
    rw [mem_extN]
    refine ⟨?_, ?_⟩
    · intro hmem
      rcases Finset.mem_insert.mp hmem with h | h
      · exact hvnot (by rw [h]; simp)
      · rw [Finset.mem_singleton.mp h] at hvnot
        exact hvnot (by simp)
    · rcases hvunion with ⟨hvx, -⟩ | ⟨hvy, -⟩
      · exact ⟨x, Finset.mem_insert_self x _, (G.mem_neighborFinset x v).mp hvx⟩
      · exact ⟨y, by simp, (G.mem_neighborFinset y v).mp hvy⟩
  have hu_ext : u ∈ extN G {x, y} := by
    rw [mem_extN]
    refine ⟨?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hux, huy⟩
    · rcases hAu with h | h
      · exact ⟨x, Finset.mem_insert_self x _, h.symm⟩
      · exact ⟨y, by simp, h.symm⟩
  have hu_notS : u ∉ S := fun h => huC1 (hSC1 h)
  have h6 : 6 ≤ (extN G {x, y}).card := by
    have hsub := Finset.card_le_card (Finset.insert_subset hu_ext hSsub)
    rw [Finset.card_insert_of_notMem hu_notS] at hsub
    omega
  exact ls_ge_six_of_extN G hConn {x, y} ⟨x, Finset.mem_insert_self x _⟩
    (connected_induce_pair G hxy) h6

/-- **Triple witness `{u, a, b}`** (`a ∈ C1`, `a ~ u`, `b ∈ C1`, `a ~ b`): the canonical
external set `{z} ∪ (A \ {a,b}) ∪ (N(a) ∩ C1 \ {a,b}) ∪ (N(b) ∩ C1 \ {a,b})` sits inside
`extN G {u, a, b}`; `≥ 6` elements force `6 ≤ Ls G`. -/
theorem cellA_ls_ge_six_of_uab_ext (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z u a b : V) (huz : G.Adj u z)
    (C1 : Finset V) (hC1eq : C1 = (Finset.univ.erase u).erase z)
    (haC1 : a ∈ C1) (hau : G.Adj a u) (hbC1 : b ∈ C1) (hab : G.Adj a b)
    (h6 : 6 ≤ ({z} ∪ (((G.neighborFinset u ∩ C1) \ {a, b}) ∪
      ((G.neighborFinset a ∩ C1) \ {a, b}) ∪
      ((G.neighborFinset b ∩ C1) \ {a, b}))).card) :
    (6 : ℝ) ≤ Ls G := by
  classical
  have hzC1 : z ∉ C1 := by
    rw [hC1eq]; intro h; exact (Finset.mem_erase.mp h).1 rfl
  have huC1 : u ∉ C1 := by
    rw [hC1eq]; intro h
    exact (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  have huzne : u ≠ z := huz.ne
  have haz : a ≠ z := fun h => hzC1 (h ▸ haC1)
  have hbz : b ≠ z := fun h => hzC1 (h ▸ hbC1)
  have hub : u ≠ b := fun h => huC1 (h ▸ hbC1)
  set S : Finset V := {z} ∪ (((G.neighborFinset u ∩ C1) \ {a, b}) ∪
      ((G.neighborFinset a ∩ C1) \ {a, b}) ∪
      ((G.neighborFinset b ∩ C1) \ {a, b})) with hSdef
  have hScard : 6 ≤ S.card := h6
  -- membership of the three `C1`-pieces in `extN G {u, a, b}`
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
  have hSsub : S ⊆ extN G {u, a, b} := by
    intro v hv
    rw [hSdef, Finset.mem_union] at hv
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
  have h6' : 6 ≤ (extN G {u, a, b}).card :=
    le_trans hScard (Finset.card_le_card hSsub)
  exact ls_ge_six_of_extN G hConn {u, a, b} ⟨u, Finset.mem_insert_self u _⟩
    (connected_induce_triple G hau.symm hab hub) h6'

/-! ## 3. The residual statement -/

/-- **The residual statement** for the `hPosa` socket: the explicit finite proposition
covering the 135 `(graph, A)` instances / 55 graphs of `s3/RESIDUAL_CATALOGUE.md`
(verified computationally 135/135, not yet proved in Lean). -/
def PosaResidual (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) : Prop :=
  ∀ (u : V) (C1 : Finset V), C1 = (Finset.univ.erase u).erase z →
    G.Adj u z → IsConnectedSet G C1 → G.degree z = 1 →
    9 ≤ Fintype.card V → Fintype.card V ≤ 11 →
    ¬ HasHamPathFromNuCellA G C1 u →
    (∀ v : V, G.degree v ≤ 5) →
    ((G.neighborFinset u ∩ C1).card = 2 ∨ (G.neighborFinset u ∩ C1).card = 3) →
    C1.card + 2 * (G.neighborFinset u ∩ C1).card ≤ 14 →
    ∃ D₀ : Finset V, D₀.card ≤ 3 ∧ D₀.Nonempty ∧
      (G.induce (D₀ : Set V)).Connected ∧ 6 ≤ (extN G D₀).card

/-! ## 4. The reduction: `PosaResidual` implies the `hPosa` statement -/

/-- **Reduction of the `hPosa` socket to `PosaResidual`**: in the ambient context
(`hConn`, `hrest`, `hn9`) the weakened `hPosa` statement follows from `PosaResidual`.

Case split: `|A| ≥ 5` (`cellA_ls_ge_six_of_A_ge_five`); `|C1| + 2|A| ≥ 15`
(`cellA_ls_ge_six_of_highA`, dead-leaf Kleitman–West — covers `|A| = 4` since `|C1| ≥ 7`);
`∃ v, 6 ≤ deg v` (`ls_ge_six_of_degree_ge_six`); otherwise `PosaResidual` + `ls_ge_six_of_extN`. -/
theorem cellA_ls_ge_six_of_posaResidual (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hn9 : 9 ≤ Fintype.card V) (hR : PosaResidual G z) :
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
  · -- residual: `|A| ≤ 4` (from `¬ hA5`); `|A| = 4` would force `hhigh` since `|C1| ≥ 7`
    have hA23 : (G.neighborFinset u ∩ C1).card = 2 ∨
        (G.neighborFinset u ∩ C1).card = 3 := by omega
    have h14 : C1.card + 2 * (G.neighborFinset u ∩ C1).card ≤ 14 := by omega
    by_cases hdeg6 : ∃ v : V, 6 ≤ G.degree v
    · obtain ⟨v, hv⟩ := hdeg6
      exact ls_ge_six_of_degree_ge_six G hConn v hv
    · have hle5 : ∀ v : V, G.degree v ≤ 5 := fun v => by
        by_contra h
        exact hdeg6 ⟨v, by omega⟩
      obtain ⟨D₀, -, hneD, hconnD, h6⟩ :=
        hR u C1 hC1eq huz hC1conn hdz1 hn9 hn11 hHP hle5 hA23 h14
      exact ls_ge_six_of_extN G hConn D₀ hneD hconnD h6

/-- **The socket `hPosa`** (exact shape of `Theorem_S3_N9to13_Final.delZ_s3_9to13`),
closed from `PosaResidual`. -/
theorem hPosa_of_posaResidual (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hdz : G.degree z < 3) (hn9 : 9 ≤ Fintype.card V) (hn13 : Fintype.card V ≤ 13)
    (hnot2 : ¬ IsTwoConnected G)
    (hR : PosaResidual G z) :
    ∀ (u : V) (C1 : Finset V), C1 = (Finset.univ.erase u).erase z →
      G.Adj u z → IsConnectedSet G C1 → G.degree z = 1 → Fintype.card V ≤ 11 →
      ¬ HasHamPathFromNuCellA G C1 u → (6 : ℝ) ≤ Ls G :=
  cellA_ls_ge_six_of_posaResidual G hConn z hrest hn9 hR

/-- **Theorem_S3_N9to13_Final.delZ_s3_9to13 with the hPosa socket discharged from
PosaResidual** (the other two slots are already wired in the Final file). -/
theorem delZ_s3_9to13_of_posaResidual [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hdz : G.degree z < 3) (hn9 : 9 ≤ Fintype.card V) (hn13 : Fintype.card V ≤ 13)
    (hnot2 : ¬ IsTwoConnected G)
    (hR : PosaResidual G z) :
    IsTraceable G ∨ (6 : ℝ) ≤ Ls G :=
  delZ_s3_9to13 G hConn z hrest hdz hn9 hn13 hnot2
    (hPosa_of_posaResidual G hConn z hrest hdz hn9 hn13 hnot2 hR)

end WOWII190
