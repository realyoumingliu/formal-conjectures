import WOWII190.R38_S4_KCells
import WOWII190.AlonAndDM
import WOWII190.DelZ_S4_11to16_NonTough

/-!
# `R38_S4_KCells10.lean` — `s = 4`, `k ≥ 3`: the `hTdisc` socket (`T = S ∪ {z}` disconnected)

Reduction of the `hTdisc` socket of `delZ_s4_kge3_contra` to a **concrete star-witness
lemma**.

## Mathematical summary (see `_w/out/R38_190/s4/STATUS_S4_KCells.md`, section `hTdisc`)

In the `T`-disconnected setting (`T = S ∪ {z}`, `|T| = S.card + 1`, fibres
`F_i = delZ_s4_cutFiber z S f i` nonempty and closed, `∀ v ≠ z, 4 ≤ deg v`, `deg z ≤ 3`,
`11 ≤ n ≤ 16`) sampling over ~10⁴ configurations (`explore_tdisc*.py`) shows that there is
always a **star** `D₀ = {u} ∪ A` with `A ⊆ N(u)`, `|A| ≤ 2` whose closed neighbourhood
satisfies `|N[D₀]| ≥ |A| + 9` (i.e. `|N[D₀]| - |D₀| ≥ 8`).  Then

* `D₀` is connected (`IsConnectedSet`),
* `universal_absorption` extends `D₀` to a connected dominating set `D` with
  `|D| ≤ |D₀| + |undom D₀| = (1 + |A|) + (n - |N[D₀]|) ≤ n - 8`,
* `delZ_s4_cds_contra` gives `False`, hence `IsTraceable G` (`False.elim`).

## What is proved here (0 sorry, axiom-clean)

1. `s4_star_contra` — the **reduction**: any star `{u} ∪ A` (`A ⊆ N(u)`, `|A| ≤ 2`) with
   `|N[{u} ∪ A]| ≥ |A| + 9` contradicts `Ls G < 8` (via `universal_absorption` +
   `delZ_s4_cds_contra`).
2. `s4_star_witness_deg8` — the witness exists whenever some vertex has `deg ≥ 8`
   (`u` that vertex, `A = ∅`).
3. `s4_star_witness_edge` — the witness exists whenever some edge `u ~ v` has
   `|closedN u ∪ closedN v| ≥ 10` (`A = {v}`).
4. `delZ_s4_kge3_Tdisc_of_starWitness` — the **`hTdisc` socket** follows from
   `S4StarWitness G z` (the combinatorial star-witness lemma, the only remaining
   combinatorial input).
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Symmetry of `closedN` membership -/

private lemma s4_mem_closedN_comm (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    x ∈ closedN G y ↔ y ∈ closedN G x := by
  simp only [closedN, Finset.mem_insert, G.mem_neighborFinset]
  constructor
  · rintro (rfl | h)
    · exact Or.inl rfl
    · exact Or.inr h.symm
  · rintro (rfl | h)
    · exact Or.inl rfl
    · exact Or.inr h.symm

/-! ### The star-witness predicate -/

/-- **Star witness for the `hTdisc` socket data.**  For every `T`-disconnected socket
instance `(S, f)` (with `3 ≤ S.card`, `z ∉ S`, `f` surjective and edge-constant) there is a
"star" `D₀ = {u} ∪ A` — centre `u`, leaves `A ⊆ N(u)`, `|A| ≤ 2` — whose closed
neighbourhood has size `≥ |A| + 9`. -/
def S4StarWitness (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) : Prop :=
  ∀ (S : Finset V), z ∉ S → 3 ≤ S.card →
    ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
    (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
    ¬ IsConnectedSet G (S ∪ {z}) →
    ∃ (u : V) (A : Finset V), A ⊆ G.neighborFinset u ∧ A.card ≤ 2 ∧
      A.card + 9 ≤ ((insert u A).biUnion (fun v => closedN G v)).card

/-! ### 1. The reduction: a star witness contradicts `Ls G < 8` -/

/-- **Star absorption contradiction.**  Let `D₀ = {u} ∪ A` with `A ⊆ N(u)` (so `D₀` is a
star, hence connected), `|A| ≤ 2`, and suppose its closed neighbourhood has at least
`|A| + 9` vertices.  Then `universal_absorption` turns `D₀` into a connected dominating
set of size `≤ n - 8`, contradicting `Ls G < 8` (`delZ_s4_cds_contra`). -/
theorem s4_star_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hLs : Ls G < 8) (hn11 : 11 ≤ Fintype.card V)
    (u : V) (A : Finset V) (hA : A ⊆ G.neighborFinset u) (hA2 : A.card ≤ 2)
    (hN : A.card + 9 ≤ ((insert u A).biUnion (fun v => closedN G v)).card) : False := by
  classical
  let D0 : Finset V := insert u A
  have hu_notA : u ∉ A := fun h => G.loopless.irrefl u ((G.mem_neighborFinset u u).mp (hA h))
  have hD0card : D0.card = A.card + 1 := by
    dsimp only [D0]
    rw [Finset.card_insert_of_notMem hu_notA]
  -- `D₀` is a star, hence connected
  have hD0conn : IsConnectedSet G D0 := by
    refine ⟨⟨u, Finset.mem_insert_self u A⟩, ?_⟩
    have hreach_u : ∀ z ∈ D0, ReachIn G D0 z u := by
      intro z hz
      rcases Finset.mem_insert.mp hz with h | hzA
      · rw [h]
        exact ⟨SimpleGraph.Walk.nil, fun w hw => by
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
          rw [hw]
          exact Finset.mem_insert_self u A⟩
      · have hzu : G.Adj z u := ((G.mem_neighborFinset u z).mp (hA hzA)).symm
        refine ⟨SimpleGraph.Walk.cons hzu SimpleGraph.Walk.nil, ?_⟩
        intro w hw
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hw
        rcases hw with hwz | hwu
        · rw [hwz]; exact hz
        · rw [hwu]; exact Finset.mem_insert_self u A
    intro x hx y hy
    exact reachIn_trans (hreach_u x hx) (reachIn_symm (hreach_u y hy))
  obtain ⟨D, hD0sub, hDconn, hDdom, hDcard⟩ := universal_absorption G hConn D0 hD0conn
  -- `undom G D₀ = univ \ ⋃_{v ∈ D₀} closedN v`
  have hundom : (undom G D0).card
      = Fintype.card V - (D0.biUnion (fun v => closedN G v)).card := by
    have heq : undom G D0 = Finset.univ \ (D0.biUnion (fun v => closedN G v)) := by
      ext x
      constructor
      · intro hx
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [Finset.mem_biUnion]
        rintro ⟨y, hy, hxy⟩
        exact (Finset.mem_filter.mp hx).2 y hy ((s4_mem_closedN_comm G x y).mp hxy)
      · intro hx
        rw [undom, Finset.mem_filter]
        refine ⟨Finset.mem_univ x, fun y hy hyx => ?_⟩
        have hmem := (Finset.mem_sdiff.mp hx).2
        rw [Finset.mem_biUnion] at hmem
        exact hmem ⟨y, hy, (s4_mem_closedN_comm G x y).mpr hyx⟩
    rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  have hNcard : 9 + A.card ≤ (D0.biUnion (fun v => closedN G v)).card := by
    have h := hN
    change 9 + A.card ≤ ((insert u A).biUnion (fun v => closedN G v)).card
    omega
  have hDcard' : D.card ≤ Fintype.card V - 8 := by
    have hle := hDcard
    omega
  exact delZ_s4_cds_contra G hLs hn11 D hDcard' hDconn hDdom

/-! ### 2. Two easy star witnesses -/

/-- **Star witness from a vertex of degree `≥ 8`**: take `A = ∅`; then
`|closedN u| = deg u + 1 ≥ 9`. -/
theorem s4_star_witness_deg8 (G : SimpleGraph V) [DecidableRel G.Adj] (u : V)
    (hu : 8 ≤ G.degree u) :
    ∃ (u : V) (A : Finset V), A ⊆ G.neighborFinset u ∧ A.card ≤ 2 ∧
      A.card + 9 ≤ ((insert u A).biUnion (fun v => closedN G v)).card := by
  refine ⟨u, ∅, Finset.empty_subset _, by simp, ?_⟩
  have hbi : (insert u (∅ : Finset V)).biUnion (fun v => closedN G v) = closedN G u := by
    ext x
    constructor
    · intro hx
      rw [Finset.mem_biUnion] at hx
      obtain ⟨y, hy, hxy⟩ := hx
      rcases Finset.mem_insert.mp hy with h' | hy'
      · rw [h'] at hxy; exact hxy
      · exact absurd hy' (Finset.notMem_empty y)
    · intro hx
      rw [Finset.mem_biUnion]
      exact ⟨u, Finset.mem_insert_self u _, hx⟩
  rw [hbi, card_closedN, Finset.card_empty]
  omega

/-- **Star witness from a good edge**: if `u ~ v` and `|closedN u ∪ closedN v| ≥ 10`, take
`A = {v}`; then `D₀ = {u, v}` is a star with `|N[D₀]| ≥ 1 + 9 = |A| + 9`. -/
theorem s4_star_witness_edge (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (huv : G.Adj u v) (h : 10 ≤ (closedN G u ∪ closedN G v).card) :
    ∃ (u : V) (A : Finset V), A ⊆ G.neighborFinset u ∧ A.card ≤ 2 ∧
      A.card + 9 ≤ ((insert u A).biUnion (fun v => closedN G v)).card := by
  refine ⟨u, {v}, ?_, by simp, ?_⟩
  · intro x hx
    rw [Finset.mem_singleton.mp hx]
    exact (G.mem_neighborFinset u v).mpr huv
  · have hbi : (insert u ({v} : Finset V)).biUnion (fun x => closedN G x)
        = closedN G u ∪ closedN G v := by
      ext x
      constructor
      · intro hx
        rw [Finset.mem_biUnion] at hx
        obtain ⟨y, hy, hxy⟩ := hx
        rcases Finset.mem_insert.mp hy with h' | hy'
        · rw [Finset.mem_union]; exact Or.inl (h' ▸ hxy)
        · rw [Finset.mem_union]
          exact Or.inr ((Finset.mem_singleton.mp hy') ▸ hxy)
      · intro hx
        rw [Finset.mem_union] at hx
        rw [Finset.mem_biUnion]
        rcases hx with hx | hx
        · exact ⟨u, Finset.mem_insert_self u _, hx⟩
        · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_singleton_self v), hx⟩
    rw [Finset.card_singleton, hbi]
    omega

/-! ### 3. The `hTdisc` socket from the star witness -/

/-- **`hTdisc` socket (reduced)**: the `T`-disconnected socket of `delZ_s4_kge3_contra`
follows from the star-witness lemma `S4StarWitness G z`. -/
theorem delZ_s4_kge3_Tdisc_of_starWitness (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V)
    (hLs : Ls G < 8) (hn1 : 11 ≤ Fintype.card V)
    (hstar : S4StarWitness G z)
    (S : Finset V) (hzS : z ∉ S) (hS3 : 3 ≤ S.card)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hTdisc : ¬ IsConnectedSet G (S ∪ {z})) : IsTraceable G := by
  obtain ⟨u, A, hA, hA2, hN⟩ := hstar S hzS hS3 f hf hno hTdisc
  exact (s4_star_contra G hConn hLs hn1 u A hA hA2 hN).elim

#check @WOWII190.s4_star_contra
#check @WOWII190.s4_star_witness_deg8
#check @WOWII190.s4_star_witness_edge
#check @WOWII190.delZ_s4_kge3_Tdisc_of_starWitness
#print axioms WOWII190.s4_star_contra
#print axioms WOWII190.s4_star_witness_deg8
#print axioms WOWII190.s4_star_witness_edge
#print axioms WOWII190.delZ_s4_kge3_Tdisc_of_starWitness

end WOWII190
