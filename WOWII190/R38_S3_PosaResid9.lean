import WOWII190.R38_S3_PosaResid8

/-!
# `R38_S3_PosaResid9.lean` — s3 wrap-up (session 9)

`PosaResidualMin` is still open.  This file attacks the remaining 7-vertex closure
obligation `ClosureMin3` of `R38_S3_PosaResid8` via a *dominating-edge reduction*.

For a 7-vertex connected graph `H` with `δ(H) ≥ 3`, the computational fact
(`s3/s9_probe*.py`) is: if `H` is **not Hamiltonian**, then every vertex `x` of `H`
is incident to a **dominating edge** `xy`, i.e. `N[x] ∪ N[y] = V(H)`.
(Verified on the 150 connected `δ ≥ 3` 7-vertex graphs: 145 Hamiltonian, 5 not; all 5
satisfy the property.)

Hence `ClosureMin3` follows from the single statement `NoHamDom7` ("no Hamilton cycle
in `C1` ⇒ every vertex has a dominating incident edge"), because the hypothesis of
`ClosureMin3` (`∀ x ∈ A, y ∈ C1, x ~ y → ∃ v ∈ C1, v ∉ {x, y}, v ≁ x, v ≁ y`) says
exactly that no vertex of `A ≠ ∅` has a dominating incident edge.

We prove:
* `HasHamCycleC` (covering path with adjacent ends) and `cycle7_mk` (explicit 7-cycles);
* `exists_domEdge_of_degC_ge_five` — `degC x ≥ 5` ⇒ `x` has a dominating edge;
* `cyclicMin3_of_noHamDom7`, `sevenMin3_of_noHamDom7`.

0 `sorry`, 0 new axioms, no `native_decide`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## 1. Hamilton cycles in the `C1` interface -/

/-- `C1` carries a Hamilton cycle: a covering path whose two ends are adjacent. -/
def HasHamCycleC (G : SimpleGraph V) [DecidableRel G.Adj] (C1 : Finset V) : Prop :=
  ∃ P : PathVec G (C1.card - 1), (∀ i : Fin ((C1.card - 1) + 1), P.f i ∈ C1) ∧
    G.Adj (P.f 0) (P.f (Fin.last (C1.card - 1)))

/-- `HasHamCycleC` from a `PathVec G 6` on a 7-element set. -/
lemma hasHamCycleC_of_path6 (G : SimpleGraph V) [DecidableRel G.Adj] (C1 : Finset V)
    (hcard7 : C1.card = 7) (P : PathVec G 6)
    (hsub : ∀ i : Fin 7, P.f i ∈ C1)
    (hclose : G.Adj (P.f 0) (P.f (Fin.last 6))) :
    HasHamCycleC G C1 := by
  let Q : PathVec G (C1.card - 1) :=
    pathVecCongr (by omega : (6 : ℕ) = C1.card - 1) P
  refine ⟨Q, ?_, ?_⟩
  · intro i
    have hi : i.1 < 7 := by have := i.isLt; omega
    exact hsub ⟨i.1, hi⟩
  · dsimp only [Q, pathVecCongr]
    have e0 : (⟨(0 : Fin ((C1.card - 1) + 1)).1, by omega⟩ : Fin 7) = 0 := by
      apply Fin.ext; simp
    have e1 : (⟨(Fin.last (C1.card - 1)).1, by omega⟩ : Fin 7) = Fin.last 6 := by
      apply Fin.ext; simp [Fin.last]; omega
    rw [e0, e1]
    exact hclose

/-- A `PathVec G 6` from a 7-element `Nodup` list whose consecutive pairs are adjacent. -/
private lemma pathVec7_of_list (G : SimpleGraph V) {a b c d e f g : V}
    (hnodup : ([a, b, c, d, e, f, g] : List V).Nodup)
    (hchain : ([a, b, c, d, e, f, g] : List V).IsChain G.Adj) :
    ∃ P : PathVec G 6, P.f 0 = a ∧ P.f (Fin.last 6) = g ∧
      ∀ i : Fin 7, P.f i ∈ ([a, b, c, d, e, f, g] : List V) := by
  refine ⟨⟨fun i : Fin 7 =>
      ([a, b, c, d, e, f, g] : List V)[i.1]'(by
        have h := i.isLt
        simp only [List.length_cons, List.length_nil] at *
        omega), ?_, ?_⟩,
    ?_, ?_, ?_⟩
  · intro i j hij
    have h := (List.Nodup.getElem_inj_iff hnodup).mp hij
    exact Fin.ext h
  · intro t
    exact List.isChain_iff_getElem.mp hchain t.1 (by
      have h := t.isLt
      simp only [List.length_cons, List.length_nil] at *
      omega)
  · simp
  · simp [Fin.last]
  · intro i
    exact List.getElem_mem (by
      have h := i.isLt
      simp only [List.length_cons, List.length_nil] at *
      omega)

/-- A list whose `toFinset` has full cardinality is `Nodup`. -/
private lemma nodup_of_toFinset_card {α : Type*} [DecidableEq α] : ∀ (L : List α),
    L.toFinset.card = L.length → L.Nodup
  | [], _ => by simp
  | a :: t, h => by
    have hnot : a ∉ t := by
      intro hat
      have heq : (a :: t).toFinset = t.toFinset := by
        ext x
        simp only [List.mem_toFinset, List.mem_cons]
        constructor
        · rintro (rfl | hx)
          · exact hat
          · exact hx
        · exact Or.inr
      rw [heq, List.length_cons] at h
      have := List.toFinset_card_le (l := t)
      omega
    have hmem : a ∉ t.toFinset := by simpa using hnot
    have ht : t.toFinset.card = t.length := by
      have h1 : (a :: t).toFinset = insert a t.toFinset := by
        ext x; simp
      rw [h1, List.length_cons] at h
      rw [Finset.card_insert_of_notMem hmem] at h
      omega
    exact List.nodup_cons.mpr ⟨hnot, nodup_of_toFinset_card t ht⟩

private lemma chain7 {G : SimpleGraph V} {a b c d e f g : V}
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d e)
    (h5 : G.Adj e f) (h6 : G.Adj f g) :
    ([a, b, c, d, e, f, g] : List V).IsChain G.Adj := by
  rw [List.isChain_iff_getElem]
  intro i h
  have hi : i < 6 := by simp at h; omega
  interval_cases i <;> simp [h1, h2, h3, h4, h5, h6]

/-- Explicit 7-cycle on `S`: adjacency chain `a-b-c-d-e-f-g` plus closing edge `a ~ g`.
The vertex set is exactly `S` (hence the seven vertices are distinct). -/
private lemma cycle7_mk (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    {a b c d e f g : V}
    (hset : ({a, b, c, d, e, f, g} : Finset V) = S)
    (hcard7 : S.card = 7)
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d e)
    (h5 : G.Adj e f) (h6 : G.Adj f g) (hclose : G.Adj a g) :
    HasHamCycleC G S := by
  have hnod : ([a, b, c, d, e, f, g] : List V).Nodup := by
    apply nodup_of_toFinset_card
    have h1' : ([a, b, c, d, e, f, g] : List V).toFinset = S := by
      rw [← hset]; simp
    rw [h1']
    simp only [List.length_cons, List.length_nil]
    exact hcard7
  have hchain := chain7 h1 h2 h3 h4 h5 h6
  obtain ⟨P, hP0, hPl, hPm⟩ := pathVec7_of_list G hnod hchain
  have hmem : ∀ x ∈ ([a, b, c, d, e, f, g] : List V), x ∈ S := by
    intro x hx
    have hx' : x ∈ ({a, b, c, d, e, f, g} : Finset V) := by simpa using hx
    rwa [hset] at hx'
  refine hasHamCycleC_of_path6 G S hcard7 P (fun i => hmem _ (hPm i)) ?_
  rw [hP0, hPl]
  exact hclose

private lemma finset_perm1 {α : Type*} [DecidableEq α] (x a1 a2 z1 z2 b1 b2 : α) :
    ({x, a2, z1, a1, b1, z2, b2} : Finset α) = {x, a1, a2, z1, z2, b1, b2} := by
  ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma finset_perm2 {α : Type*} [DecidableEq α] (x a1 a2 z1 z2 b1 b2 : α) :
    ({x, a2, z1, a1, b2, z2, b1} : Finset α) = {x, a1, a2, z1, z2, b1, b2} := by
  ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma finset_perm3 {α : Type*} [DecidableEq α] (x a1 a2 z1 z2 b1 b2 : α) :
    ({x, a1, z1, a2, b1, z2, b2} : Finset α) = {x, a1, a2, z1, z2, b1, b2} := by
  ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma finset_perm4 {α : Type*} [DecidableEq α] (x a1 a2 z1 z2 b1 b2 : α) :
    ({x, a1, z1, a2, b2, z2, b1} : Finset α) = {x, a1, a2, z1, z2, b1, b2} := by
  ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-! ## 2. `degC` bounds and the dominating edge at degree `≥ 5` -/

lemma degC_le_six (G : SimpleGraph V) [DecidableRel G.Adj] (C1 : Finset V)
    (hcard7 : C1.card = 7) (x : V) (hxC1 : x ∈ C1) : degC G C1 x ≤ 6 := by
  classical
  have hsub : G.neighborFinset x ∩ C1 ⊆ C1.erase x := by
    intro v hv
    obtain ⟨hvN, hvC⟩ := Finset.mem_inter.mp hv
    rw [Finset.mem_erase]
    refine ⟨?_, hvC⟩
    intro hvx
    rw [hvx] at hvN
    rw [G.mem_neighborFinset] at hvN
    exact G.loopless.irrefl x hvN
  have hcard : (C1.erase x).card = 6 := by
    rw [Finset.card_erase_of_mem hxC1, hcard7]
  calc degC G C1 x = (G.neighborFinset x ∩ C1).card := rfl
    _ ≤ (C1.erase x).card := Finset.card_le_card hsub
    _ = 6 := hcard

/-- first step of a walk inside `C` gives a neighbour in `C` of the start. -/
private lemma exists_adj_of_walk {G : SimpleGraph V} {C : Finset V} {a b : V}
    (p : G.Walk a b) (hp : ∀ w ∈ p.support, w ∈ C) (hab : a ≠ b) :
    ∃ w ∈ C, G.Adj a w := by
  cases p with
  | nil => exact absurd rfl hab
  | cons hadj rest =>
    refine ⟨_, ?_, hadj⟩
    exact hp _ (by
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
      exact Or.inr (SimpleGraph.Walk.start_mem_support rest))

/-- A vertex of `C1`-degree `5` or `6` is incident to a dominating edge inside `C1`. -/
theorem exists_domEdge_of_degC_ge_five (G : SimpleGraph V) [DecidableRel G.Adj]
    (C1 : Finset V) (hcard7 : C1.card = 7) (hconn : IsConnectedSet G C1)
    (x : V) (hxC1 : x ∈ C1) (hdeg : 5 ≤ degC G C1 x) :
    ∃ y ∈ C1, G.Adj x y ∧ ∀ v ∈ C1, v = x ∨ v = y ∨ G.Adj x v ∨ G.Adj y v := by
  classical
  set Ax : Finset V := G.neighborFinset x ∩ C1 with hAxdef
  have hxAx : x ∉ Ax := by
    rw [hAxdef, Finset.mem_inter, G.mem_neighborFinset]
    rintro ⟨h, -⟩
    exact G.loopless.irrefl x h
  have hAxcard : Ax.card = degC G C1 x := rfl
  have hinscard : (insert x Ax).card = degC G C1 x + 1 := by
    rw [Finset.card_insert_of_notMem hxAx, hAxcard]
  have hAxsub : Ax ⊆ C1 := Finset.inter_subset_right
  have hinsub : insert x Ax ⊆ C1 := Finset.insert_subset hxC1 hAxsub
  set Z : Finset V := C1 \ insert x Ax with hZdef
  have hZcard : Z.card = 6 - degC G C1 x := by
    rw [hZdef, Finset.card_sdiff, Finset.inter_eq_left.mpr hinsub, hcard7, hinscard]
    omega
  have hcover : insert x Ax ∪ Z = C1 := by
    rw [hZdef]; exact Finset.union_sdiff_of_subset hinsub
  have hle6 : degC G C1 x ≤ 6 := degC_le_six G C1 hcard7 x hxC1
  rcases (by omega : degC G C1 x = 5 ∨ degC G C1 x = 6) with hd | hd
  · have hZ1 : Z.card = 1 := by rw [hZcard, hd]
    obtain ⟨z, hZeq⟩ := Finset.card_eq_one.mp hZ1
    have hzZ : z ∈ Z := by rw [hZeq]; exact Finset.mem_singleton_self z
    have hzC1 : z ∈ C1 := (Finset.mem_sdiff.mp hzZ).1
    have hzx : ¬ G.Adj x z := by
      intro h
      have hznot : z ∉ insert x Ax := (Finset.mem_sdiff.mp hzZ).2
      apply hznot
      rw [Finset.mem_insert]
      exact Or.inr (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x z).mpr h, hzC1⟩)
    have hzx' : z ≠ x := by
      intro h
      exact (Finset.mem_sdiff.mp hzZ).2 (by rw [h]; exact Finset.mem_insert_self x Ax)
    obtain ⟨p, hp⟩ := hconn.2 z hzC1 x hxC1
    obtain ⟨w, hwC1, hzw⟩ := exists_adj_of_walk p hp hzx'
    have hwz : w ≠ z := hzw.symm.ne
    have hwx : w ≠ x := by
      intro h
      apply hzx
      rw [← h]
      exact hzw.symm
    have hwAx : w ∈ Ax := by
      have hmem : w ∈ insert x Ax ∪ Z := by rw [hcover]; exact hwC1
      rcases Finset.mem_union.mp hmem with h | h
      · rcases Finset.mem_insert.mp h with rfl | hA
        · exact absurd rfl hwx
        · exact hA
      · rw [hZeq, Finset.mem_singleton] at h
        exact absurd h hwz
    have hxw : G.Adj x w :=
      (G.mem_neighborFinset x w).mp (Finset.mem_inter.mp hwAx).1
    refine ⟨w, hAxsub hwAx, hxw, ?_⟩
    intro v hv
    have hmem : v ∈ insert x Ax ∪ Z := by rw [hcover]; exact hv
    rcases Finset.mem_union.mp hmem with h | h
    · rcases Finset.mem_insert.mp h with rfl | hA
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl ((G.mem_neighborFinset x v).mp
          (Finset.mem_inter.mp hA).1)))
    · rw [hZeq, Finset.mem_singleton] at h
      subst h
      exact Or.inr (Or.inr (Or.inr hzw.symm))
  · have hZ0 : Z.card = 0 := by rw [hZcard, hd]
    have hZemp : Z = ∅ := Finset.card_eq_zero.mp hZ0
    have hcoveq : insert x Ax = C1 := by
      have h := hcover
      rw [hZemp] at h
      simpa using h
    have hAxpos : 0 < Ax.card := by rw [hAxcard]; omega
    obtain ⟨y, hyAx⟩ := Finset.card_pos.mp hAxpos
    have hyC1 : y ∈ C1 := hAxsub hyAx
    have hxy : G.Adj x y :=
      (G.mem_neighborFinset x y).mp (Finset.mem_inter.mp hyAx).1
    refine ⟨y, hyC1, hxy, ?_⟩
    intro v hv
    rw [← hcoveq] at hv
    rcases Finset.mem_insert.mp hv with rfl | hA
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl ((G.mem_neighborFinset x v).mp
        (Finset.mem_inter.mp hA).1)))

/-! ## 3. The dominating-edge obligation and the `ClosureMin3` reduction -/

/-- **The reduced obligation `NoHamDom7`**: a non-Hamiltonian 7-vertex `C1` with
`δ_C ≥ 3` has a dominating incident edge at every vertex. -/
def NoHamDom7 (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ C1 : Finset V, C1.card = 7 → IsConnectedSet G C1 →
    (∀ x ∈ C1, 3 ≤ degC G C1 x) → ¬ HasHamCycleC G C1 →
    ∀ x ∈ C1, ∃ y ∈ C1, G.Adj x y ∧
      ∀ v ∈ C1, v = x ∨ v = y ∨ G.Adj x v ∨ G.Adj y v

/-- `NoHamDom7` implies `ClosureMin3` (of `R38_S3_PosaResid8`). -/
theorem cyclicMin3_of_noHamDom7 (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : NoHamDom7 G) : CyclicMin3 G := by
  intro C1 hcard7 hconn hmin A hAsub hA23 hnd
  by_contra hNH
  have hAne : A.Nonempty := by
    rcases hA23 with h | h <;> (rw [← Finset.card_pos]; omega)
  obtain ⟨x, hxA⟩ := hAne
  have hxC1 : x ∈ C1 := hAsub hxA
  obtain ⟨y, hyC1, hxy, hdom⟩ := h C1 hcard7 hconn hmin hNH x hxC1
  obtain ⟨v, hvC1, hvx, hvy, hnxv, hnyv⟩ := hnd x hxA y hyC1 hxy
  rcases hdom v hvC1 with h' | h' | h' | h'
  · exact hvx h'
  · exact hvy h'
  · exact hnxv h'
  · exact hnyv h'

/-- `NoHamDom7` gives `SevenMin3` (hence closes the `h9` `SevenMin3` socket). -/
theorem sevenMin3_of_noHamDom7 (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : NoHamDom7 G) : ∀ C1 : Finset V, SevenMin3 G C1 :=
  sevenMin3_of_cyclicMin3 G (cyclicMin3_of_noHamDom7 G h)

/-! ## 4. The `degC = 4` no-domination case gives a Hamilton cycle -/

/-- Counting helper: a vertex of `C1`-degree `≥ 3` whose `C1`-neighbourhood inside `C1` is
contained in `{x, z, o1, o2, o3}` must be adjacent to one of `o1, o2, o3`. -/
private lemma extra_neighbor_of_degC_three (G : SimpleGraph V) [DecidableRel G.Adj]
    {C1 : Finset V} {x z w y o1 o2 o3 : V}
    (hNsub : G.neighborFinset y ∩ C1 ⊆ ({x, z, o1, o2, o3} : Finset V))
    (hdeg : 3 ≤ degC G C1 y) :
    G.Adj y o1 ∨ G.Adj y o2 ∨ G.Adj y o3 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  have hsub : G.neighborFinset y ∩ C1 ⊆ ({x, z} : Finset V) := by
    intro v hv
    have hmem := hNsub hv
    have hvN : G.Adj y v := (G.mem_neighborFinset y v).mp (Finset.mem_inter.mp hv).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
    rcases hmem with heq | heq | heq | heq | heq
    · rw [heq]; simp
    · rw [heq]; simp
    · exfalso
      exact h1 (by rw [← heq]; exact hvN)
    · exfalso
      exact h2 (by rw [← heq]; exact hvN)
    · exfalso
      exact h3 (by rw [← heq]; exact hvN)
  have hle := Finset.card_le_card hsub
  have hc2 : ({x, z} : Finset V).card ≤ 2 := by
    have := List.toFinset_card_le (l := [x, z])
    simpa using this
  have hdeg' : 3 ≤ (G.neighborFinset y ∩ C1).card := hdeg
  omega

/-- **`degC x = 4` spread case**: if `x ∈ C1` has `C1`-degree `4` and no dominating incident
edge, then `C1` has a Hamilton cycle (explicit `A₁ ⊔ A₂ ⊔ {z₁, z₂}` construction). -/
theorem hamCycleC_of_degC_eq_four_noDom (G : SimpleGraph V) [DecidableRel G.Adj]
    (C1 : Finset V) (hcard7 : C1.card = 7) (hmin : ∀ x ∈ C1, 3 ≤ degC G C1 x)
    (x : V) (hxC1 : x ∈ C1) (hdeg4 : degC G C1 x = 4)
    (hnd : ∀ y ∈ C1, G.Adj x y → ∃ v ∈ C1, v ≠ x ∧ v ≠ y ∧ ¬ G.Adj x v ∧ ¬ G.Adj y v) :
    HasHamCycleC G C1 := by
  classical
  set Ax : Finset V := G.neighborFinset x ∩ C1 with hAxdef
  have hAxcard : Ax.card = 4 := hdeg4
  have hxAx : x ∉ Ax := by
    rw [hAxdef, Finset.mem_inter, G.mem_neighborFinset]
    rintro ⟨h, -⟩
    exact G.loopless.irrefl x h
  have hAxsub : Ax ⊆ C1 := Finset.inter_subset_right
  have hinsub : insert x Ax ⊆ C1 := Finset.insert_subset hxC1 hAxsub
  have hinscard : (insert x Ax).card = 5 := by
    rw [Finset.card_insert_of_notMem hxAx, hAxcard]
  set Z : Finset V := C1 \ insert x Ax with hZdef
  have hZcard : Z.card = 2 := by
    rw [hZdef, Finset.card_sdiff, Finset.inter_eq_left.mpr hinsub, hcard7, hinscard]
  have hcover : insert x Ax ∪ Z = C1 := by
    rw [hZdef]; exact Finset.union_sdiff_of_subset hinsub
  obtain ⟨z1, z2, hz12, hZeq⟩ := Finset.card_eq_two.mp hZcard
  have hz1Z : z1 ∈ Z := by rw [hZeq]; simp
  have hz2Z : z2 ∈ Z := by rw [hZeq]; simp
  have hz1C1 : z1 ∈ C1 := (Finset.mem_sdiff.mp hz1Z).1
  have hz2C1 : z2 ∈ C1 := (Finset.mem_sdiff.mp hz2Z).1
  have hz1not : z1 ∉ insert x Ax := (Finset.mem_sdiff.mp hz1Z).2
  have hz2not : z2 ∉ insert x Ax := (Finset.mem_sdiff.mp hz2Z).2
  have hZmem : ∀ z ∈ Z, z = z1 ∨ z = z2 := by
    intro z hz
    rw [hZeq, Finset.mem_insert, Finset.mem_singleton] at hz
    exact hz
  have hmiss : ∀ y ∈ Ax, ∃ z ∈ Z, ¬ G.Adj y z := by
    intro y hy
    have hyC1 : y ∈ C1 := hAxsub hy
    have hxy : G.Adj x y := (G.mem_neighborFinset x y).mp (Finset.mem_inter.mp hy).1
    obtain ⟨v, hvC1, hvx, hvy, hnxv, hnyv⟩ := hnd y hyC1 hxy
    have hvZ : v ∈ Z := by
      rw [hZdef, Finset.mem_sdiff, Finset.mem_insert]
      refine ⟨hvC1, ?_⟩
      rintro (heq | hvAx)
      · exact hvx heq
      · exact hnxv ((G.mem_neighborFinset x v).mp (Finset.mem_inter.mp hvAx).1)
    exact ⟨v, hvZ, hnyv⟩
  have hZdeg : ∀ z ∈ Z, 2 ≤ (G.neighborFinset z ∩ Ax).card := by
    intro z hz
    have hzC1 : z ∈ C1 := (Finset.mem_sdiff.mp hz).1
    have hznot : z ∉ insert x Ax := (Finset.mem_sdiff.mp hz).2
    have hdeg := hmin z hzC1
    have hsub : G.neighborFinset z ∩ C1 ⊆ (G.neighborFinset z ∩ Ax) ∪ (Z.erase z) := by
      intro w hw
      obtain ⟨hwN, hwC1⟩ := Finset.mem_inter.mp hw
      have hwmem : w ∈ insert x Ax ∪ Z := by rw [hcover]; exact hwC1
      rw [Finset.mem_union] at hwmem
      rcases hwmem with h | h
      · rw [Finset.mem_insert] at h
        rcases h with heq | hA
        · exfalso
          have hadj : G.Adj z x := by
            have h1 := (G.mem_neighborFinset z w).mp hwN
            rw [heq] at h1
            exact h1
          exact hznot (Finset.mem_insert.mpr (Or.inr (Finset.mem_inter.mpr
            ⟨(G.mem_neighborFinset x z).mpr hadj.symm, hzC1⟩)))
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hwN, hA⟩)
      · refine Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨?_, h⟩)
        intro hwz
        have h1 := (G.mem_neighborFinset z w).mp hwN
        rw [hwz] at h1
        exact G.loopless.irrefl z h1
    have hle : (G.neighborFinset z ∩ C1).card ≤
        (G.neighborFinset z ∩ Ax).card + (Z.erase z).card := by
      calc (G.neighborFinset z ∩ C1).card
          ≤ ((G.neighborFinset z ∩ Ax) ∪ (Z.erase z)).card := Finset.card_le_card hsub
        _ ≤ (G.neighborFinset z ∩ Ax).card + (Z.erase z).card := Finset.card_union_le _ _
    have herase : (Z.erase z).card = 1 := by
      rw [Finset.card_erase_of_mem hz, hZcard]
    have hdeg' : 3 ≤ (G.neighborFinset z ∩ C1).card := hdeg
    omega
  set A1 : Finset V := G.neighborFinset z1 ∩ Ax with hA1def
  set A2 : Finset V := G.neighborFinset z2 ∩ Ax with hA2def
  have hA1sub : A1 ⊆ Ax := Finset.inter_subset_right
  have hA2sub : A2 ⊆ Ax := Finset.inter_subset_right
  have hA1card2 : 2 ≤ A1.card := hZdeg z1 hz1Z
  have hA2card2 : 2 ≤ A2.card := hZdeg z2 hz2Z
  have hdisj : Disjoint A1 A2 := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    have hyAx : y ∈ Ax := hA1sub hy1
    obtain ⟨z, hzZ, hnyz⟩ := hmiss y hyAx
    have hy1N : G.Adj z1 y := (G.mem_neighborFinset z1 y).mp (Finset.mem_inter.mp hy1).1
    have hy2N : G.Adj z2 y := (G.mem_neighborFinset z2 y).mp (Finset.mem_inter.mp hy2).1
    rcases hZmem z hzZ with heq | heq
    · rw [heq] at hnyz
      exact hnyz hy1N.symm
    · rw [heq] at hnyz
      exact hnyz hy2N.symm
  have hsum4 : A1.card + A2.card = 4 := by
    have hunion := Finset.card_union_of_disjoint hdisj
    have hsubAx : A1 ∪ A2 ⊆ Ax := Finset.union_subset hA1sub hA2sub
    have hle := Finset.card_le_card hsubAx
    rw [hunion, hAxcard] at hle
    omega
  have hA1card : A1.card = 2 := by omega
  have hA2card : A2.card = 2 := by omega
  have hunionAx : A1 ∪ A2 = Ax := by
    refine Finset.eq_of_subset_of_card_le (Finset.union_subset hA1sub hA2sub) ?_
    rw [Finset.card_union_of_disjoint hdisj, hA1card, hA2card, hAxcard]
  have hz1z2 : G.Adj z1 z2 := by
    by_contra hcon
    have hsub' : G.neighborFinset z1 ∩ C1 ⊆ A1 := by
      intro w hw
      obtain ⟨hwN, hwC1⟩ := Finset.mem_inter.mp hw
      have hwmem : w ∈ insert x Ax ∪ Z := by rw [hcover]; exact hwC1
      rw [Finset.mem_union] at hwmem
      rcases hwmem with h | h
      · rw [Finset.mem_insert] at h
        rcases h with heq | hA
        · exfalso
          have hadj : G.Adj z1 x := by
            have h1 := (G.mem_neighborFinset z1 w).mp hwN
            rw [heq] at h1
            exact h1
          exact hz1not (Finset.mem_insert.mpr (Or.inr (Finset.mem_inter.mpr
            ⟨(G.mem_neighborFinset x z1).mpr hadj.symm, hz1C1⟩)))
        · exact Finset.mem_inter.mpr ⟨hwN, hA⟩
      · rcases hZmem w h with heq | heq
        · exfalso
          have h1 := (G.mem_neighborFinset z1 w).mp hwN
          rw [heq] at h1
          exact G.loopless.irrefl z1 h1
        · exfalso
          have h1 := (G.mem_neighborFinset z1 w).mp hwN
          rw [heq] at h1
          exact hcon h1
    have hle := Finset.card_le_card hsub'
    have h3 : 3 ≤ (G.neighborFinset z1 ∩ C1).card := hmin z1 hz1C1
    omega
  obtain ⟨a1, a2, ha12, hA1eq⟩ := Finset.card_eq_two.mp hA1card
  obtain ⟨b1, b2, hb12, hA2eq⟩ := Finset.card_eq_two.mp hA2card
  have ha1A1 : a1 ∈ A1 := by rw [hA1eq]; simp
  have ha2A1 : a2 ∈ A1 := by rw [hA1eq]; simp
  have hb1A2 : b1 ∈ A2 := by rw [hA2eq]; simp
  have hb2A2 : b2 ∈ A2 := by rw [hA2eq]; simp
  have mem_le : ∀ y ∈ A1, y ∈ C1 ∧ G.Adj x y ∧ G.Adj z1 y ∧ ¬ G.Adj z2 y := by
    intro y hy
    have hyAx := hA1sub hy
    refine ⟨hAxsub hyAx, ?_, ?_, ?_⟩
    · exact (G.mem_neighborFinset x y).mp (Finset.mem_inter.mp hyAx).1
    · exact (G.mem_neighborFinset z1 y).mp (Finset.mem_inter.mp hy).1
    · obtain ⟨z, hzZ, hnyz⟩ := hmiss y hyAx
      rcases hZmem z hzZ with heq | heq
      · exfalso
        rw [heq] at hnyz
        exact hnyz ((G.mem_neighborFinset z1 y).mp (Finset.mem_inter.mp hy).1).symm
      · rw [heq] at hnyz
        exact fun h => hnyz h.symm
  have mem_le2 : ∀ y ∈ A2, y ∈ C1 ∧ G.Adj x y ∧ G.Adj z2 y ∧ ¬ G.Adj z1 y := by
    intro y hy
    have hyAx := hA2sub hy
    refine ⟨hAxsub hyAx, ?_, ?_, ?_⟩
    · exact (G.mem_neighborFinset x y).mp (Finset.mem_inter.mp hyAx).1
    · exact (G.mem_neighborFinset z2 y).mp (Finset.mem_inter.mp hy).1
    · obtain ⟨z, hzZ, hnyz⟩ := hmiss y hyAx
      rcases hZmem z hzZ with heq | heq
      · rw [heq] at hnyz
        exact fun h => hnyz h.symm
      · exfalso
        rw [heq] at hnyz
        exact hnyz ((G.mem_neighborFinset z2 y).mp (Finset.mem_inter.mp hy).1).symm
  have ha1C1 : a1 ∈ C1 := (mem_le a1 ha1A1).1
  have ha2C1 : a2 ∈ C1 := (mem_le a2 ha2A1).1
  have hb1C1 : b1 ∈ C1 := (mem_le2 b1 hb1A2).1
  have hb2C1 : b2 ∈ C1 := (mem_le2 b2 hb2A2).1
  have hxa1 : G.Adj x a1 := (mem_le a1 ha1A1).2.1
  have hxa2 : G.Adj x a2 := (mem_le a2 ha2A1).2.1
  have hxb1 : G.Adj x b1 := (mem_le2 b1 hb1A2).2.1
  have hxb2 : G.Adj x b2 := (mem_le2 b2 hb2A2).2.1
  have hz1a1 : G.Adj z1 a1 := (mem_le a1 ha1A1).2.2.1
  have hz1a2 : G.Adj z1 a2 := (mem_le a2 ha2A1).2.2.1
  have hz2b1 : G.Adj z2 b1 := (mem_le2 b1 hb1A2).2.2.1
  have hz2b2 : G.Adj z2 b2 := (mem_le2 b2 hb2A2).2.2.1
  have hnz2a1 : ¬ G.Adj z2 a1 := (mem_le a1 ha1A1).2.2.2
  have hnz2a2 : ¬ G.Adj z2 a2 := (mem_le a2 ha2A1).2.2.2
  have hnz1b1 : ¬ G.Adj z1 b1 := (mem_le2 b1 hb1A2).2.2.2
  have hnz1b2 : ¬ G.Adj z1 b2 := (mem_le2 b2 hb2A2).2.2.2
  have hsetCanon : ({x, a1, a2, z1, z2, b1, b2} : Finset V) = C1 := by
    rw [← hcover]
    ext v
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
    constructor
    · rintro (heq | heq | heq | heq | heq | heq | heq)
      · left; left; exact heq
      · left; right; rw [heq]; exact hA1sub ha1A1
      · left; right; rw [heq]; exact hA1sub ha2A1
      · right; rw [heq]; exact hz1Z
      · right; rw [heq]; exact hz2Z
      · left; right; rw [heq]; exact hA2sub hb1A2
      · left; right; rw [heq]; exact hA2sub hb2A2
    · rintro ((heq | hvAx) | hvZ)
      · rw [heq]; simp
      · have h' : v ∈ A1 ∪ A2 := by rwa [hunionAx]
        rw [Finset.mem_union] at h'
        rcases h' with h1 | h2
        · rw [hA1eq, Finset.mem_insert, Finset.mem_singleton] at h1
          rcases h1 with heq | heq <;> (rw [heq]; simp)
        · rw [hA2eq, Finset.mem_insert, Finset.mem_singleton] at h2
          rcases h2 with heq | heq <;> (rw [heq]; simp)
      · rcases hZmem v hvZ with heq | heq <;> (rw [heq]; simp)
  have hNa1 : G.neighborFinset a1 ∩ C1 ⊆ ({x, z1, a2, b1, b2} : Finset V) := by
    intro w hw
    obtain ⟨hwN, hwC1⟩ := Finset.mem_inter.mp hw
    have hwmem : w ∈ insert x Ax ∪ Z := by rw [hcover]; exact hwC1
    rw [Finset.mem_union] at hwmem
    rcases hwmem with h | h
    · rw [Finset.mem_insert] at h
      rcases h with heq | hA
      · rw [heq]; simp
      · have h' : w ∈ A1 ∪ A2 := by rwa [hunionAx]
        rw [Finset.mem_union] at h'
        rcases h' with h1 | h2
        · rw [hA1eq, Finset.mem_insert, Finset.mem_singleton] at h1
          rcases h1 with heq | heq
          · exfalso
            rw [heq] at hwN
            exact G.loopless.irrefl a1 ((G.mem_neighborFinset a1 a1).mp hwN)
          · rw [heq]; simp
        · rw [hA2eq, Finset.mem_insert, Finset.mem_singleton] at h2
          rcases h2 with heq | heq <;> (rw [heq]; simp)
    · rcases hZmem w h with heq | heq
      · rw [heq]; simp
      · exfalso
        rw [heq] at hwN
        exact hnz2a1 ((G.mem_neighborFinset a1 z2).mp hwN).symm
  have hNa2 : G.neighborFinset a2 ∩ C1 ⊆ ({x, z1, a1, b1, b2} : Finset V) := by
    intro w hw
    obtain ⟨hwN, hwC1⟩ := Finset.mem_inter.mp hw
    have hwmem : w ∈ insert x Ax ∪ Z := by rw [hcover]; exact hwC1
    rw [Finset.mem_union] at hwmem
    rcases hwmem with h | h
    · rw [Finset.mem_insert] at h
      rcases h with heq | hA
      · rw [heq]; simp
      · have h' : w ∈ A1 ∪ A2 := by rwa [hunionAx]
        rw [Finset.mem_union] at h'
        rcases h' with h1 | h2
        · rw [hA1eq, Finset.mem_insert, Finset.mem_singleton] at h1
          rcases h1 with heq | heq
          · rw [heq]; simp
          · exfalso
            rw [heq] at hwN
            exact G.loopless.irrefl a2 ((G.mem_neighborFinset a2 a2).mp hwN)
        · rw [hA2eq, Finset.mem_insert, Finset.mem_singleton] at h2
          rcases h2 with heq | heq <;> (rw [heq]; simp)
    · rcases hZmem w h with heq | heq
      · rw [heq]; simp
      · exfalso
        rw [heq] at hwN
        exact hnz2a2 ((G.mem_neighborFinset a2 z2).mp hwN).symm
  have hNb1 : G.neighborFinset b1 ∩ C1 ⊆ ({x, z2, b2, a1, a2} : Finset V) := by
    intro w hw
    obtain ⟨hwN, hwC1⟩ := Finset.mem_inter.mp hw
    have hwmem : w ∈ insert x Ax ∪ Z := by rw [hcover]; exact hwC1
    rw [Finset.mem_union] at hwmem
    rcases hwmem with h | h
    · rw [Finset.mem_insert] at h
      rcases h with heq | hA
      · rw [heq]; simp
      · have h' : w ∈ A1 ∪ A2 := by rwa [hunionAx]
        rw [Finset.mem_union] at h'
        rcases h' with h1 | h2
        · rw [hA1eq, Finset.mem_insert, Finset.mem_singleton] at h1
          rcases h1 with heq | heq <;> (rw [heq]; simp)
        · rw [hA2eq, Finset.mem_insert, Finset.mem_singleton] at h2
          rcases h2 with heq | heq
          · exfalso
            rw [heq] at hwN
            exact G.loopless.irrefl b1 ((G.mem_neighborFinset b1 b1).mp hwN)
          · rw [heq]; simp
    · rcases hZmem w h with heq | heq
      · exfalso
        rw [heq] at hwN
        exact hnz1b1 ((G.mem_neighborFinset b1 z1).mp hwN).symm
      · rw [heq]; simp
  have hNb2 : G.neighborFinset b2 ∩ C1 ⊆ ({x, z2, b1, a1, a2} : Finset V) := by
    intro w hw
    obtain ⟨hwN, hwC1⟩ := Finset.mem_inter.mp hw
    have hwmem : w ∈ insert x Ax ∪ Z := by rw [hcover]; exact hwC1
    rw [Finset.mem_union] at hwmem
    rcases hwmem with h | h
    · rw [Finset.mem_insert] at h
      rcases h with heq | hA
      · rw [heq]; simp
      · have h' : w ∈ A1 ∪ A2 := by rwa [hunionAx]
        rw [Finset.mem_union] at h'
        rcases h' with h1 | h2
        · rw [hA1eq, Finset.mem_insert, Finset.mem_singleton] at h1
          rcases h1 with heq | heq <;> (rw [heq]; simp)
        · rw [hA2eq, Finset.mem_insert, Finset.mem_singleton] at h2
          rcases h2 with heq | heq
          · rw [heq]; simp
          · exfalso
            rw [heq] at hwN
            exact G.loopless.irrefl b2 ((G.mem_neighborFinset b2 b2).mp hwN)
    · rcases hZmem w h with heq | heq
      · exfalso
        rw [heq] at hwN
        exact hnz1b2 ((G.mem_neighborFinset b2 z1).mp hwN).symm
      · rw [heq]; simp
  have hextra_a1 : G.Adj a1 a2 ∨ G.Adj a1 b1 ∨ G.Adj a1 b2 :=
    extra_neighbor_of_degC_three G (C1 := C1) (x := x) (z := z1) (w := a1)
      (o1 := a2) (o2 := b1) (o3 := b2) hNa1 (hmin a1 ha1C1)
  have hextra_a2 : G.Adj a2 a1 ∨ G.Adj a2 b1 ∨ G.Adj a2 b2 :=
    extra_neighbor_of_degC_three G (C1 := C1) (x := x) (z := z1) (w := a2)
      (o1 := a1) (o2 := b1) (o3 := b2) hNa2 (hmin a2 ha2C1)
  have hextra_b1 : G.Adj b1 b2 ∨ G.Adj b1 a1 ∨ G.Adj b1 a2 :=
    extra_neighbor_of_degC_three G (C1 := C1) (x := x) (z := z2) (w := b1)
      (o1 := b2) (o2 := a1) (o3 := a2) hNb1 (hmin b1 hb1C1)
  have hextra_b2 : G.Adj b2 b1 ∨ G.Adj b2 a1 ∨ G.Adj b2 a2 :=
    extra_neighbor_of_degC_three G (C1 := C1) (x := x) (z := z2) (w := b2)
      (o1 := b1) (o2 := a1) (o3 := a2) hNb2 (hmin b2 hb2C1)
  by_cases hcross : G.Adj a1 b1 ∨ G.Adj a1 b2 ∨ G.Adj a2 b1 ∨ G.Adj a2 b2
  · rcases hcross with hab | hab | hab | hab
    · have hs : ({x, a2, z1, a1, b1, z2, b2} : Finset V) = C1 := by
        rw [← hsetCanon]; exact finset_perm1 x a1 a2 z1 z2 b1 b2
      exact cycle7_mk G C1 hs hcard7 hxa2 hz1a2.symm hz1a1 hab hz2b1.symm hz2b2 hxb2
    · have hs : ({x, a2, z1, a1, b2, z2, b1} : Finset V) = C1 := by
        rw [← hsetCanon]; exact finset_perm2 x a1 a2 z1 z2 b1 b2
      exact cycle7_mk G C1 hs hcard7 hxa2 hz1a2.symm hz1a1 hab hz2b2.symm hz2b1 hxb1
    · have hs : ({x, a1, z1, a2, b1, z2, b2} : Finset V) = C1 := by
        rw [← hsetCanon]; exact finset_perm3 x a1 a2 z1 z2 b1 b2
      exact cycle7_mk G C1 hs hcard7 hxa1 hz1a1.symm hz1a2 hab hz2b1.symm hz2b2 hxb2
    · have hs : ({x, a1, z1, a2, b2, z2, b1} : Finset V) = C1 := by
        rw [← hsetCanon]; exact finset_perm4 x a1 a2 z1 z2 b1 b2
      exact cycle7_mk G C1 hs hcard7 hxa1 hz1a1.symm hz1a2 hab hz2b2.symm hz2b1 hxb1
  · push Not at hcross
    obtain ⟨hn11, hn12, hn21, hn22⟩ := hcross
    have ha1a2 : G.Adj a1 a2 := by
      rcases hextra_a1 with h | h | h
      · exact h
      · exact absurd h hn11
      · exact absurd h hn12
    have hb1b2 : G.Adj b1 b2 := by
      rcases hextra_b1 with h | h | h
      · exact h
      · exact absurd h.symm hn11
      · exact absurd h.symm hn21
    exact cycle7_mk G C1 hsetCanon hcard7 hxa1 ha1a2 hz1a2.symm hz1z2 hz2b1
      hb1b2 hxb2

/-! ## 5. `Deg3Dom7` (the remaining `degC = 3` case) and assembly -/

/-- The remaining `degC = 3` piece of `NoHamDom7`. -/
def Deg3Dom7 (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ C1 : Finset V, C1.card = 7 → IsConnectedSet G C1 →
    (∀ x ∈ C1, 3 ≤ degC G C1 x) → ¬ HasHamCycleC G C1 →
    ∀ x ∈ C1, degC G C1 x = 3 →
      ∃ y ∈ C1, G.Adj x y ∧
        ∀ v ∈ C1, v = x ∨ v = y ∨ G.Adj x v ∨ G.Adj y v

/-- `Deg3Dom7` implies `NoHamDom7`: degrees `4, 5, 6` are discharged by
`hamCycleC_of_degC_eq_four_noDom` and `exists_domEdge_of_degC_ge_five`. -/
theorem noHamDom7_of_deg3 (G : SimpleGraph V) [DecidableRel G.Adj] (h3 : Deg3Dom7 G) :
    NoHamDom7 G := by
  intro C1 hcard7 hconn hmin hNH x hxC1
  have hle6 : degC G C1 x ≤ 6 := degC_le_six G C1 hcard7 x hxC1
  by_cases hdom : ∃ y ∈ C1, G.Adj x y ∧
      ∀ v ∈ C1, v = x ∨ v = y ∨ G.Adj x v ∨ G.Adj y v
  · exact hdom
  · exfalso
    have hnd : ∀ y ∈ C1, G.Adj x y →
        ∃ v ∈ C1, v ≠ x ∧ v ≠ y ∧ ¬ G.Adj x v ∧ ¬ G.Adj y v := by
      intro y hy hxy
      by_contra hcon
      apply hdom
      refine ⟨y, hy, hxy, ?_⟩
      intro v hv
      by_contra hcon2
      push Not at hcon2
      exact hcon ⟨v, hv, hcon2.1, hcon2.2.1, hcon2.2.2.1, hcon2.2.2.2⟩
    have hle4 : degC G C1 x ≤ 4 := by
      by_contra hcon
      have h5 : 5 ≤ degC G C1 x := by omega
      obtain ⟨y, hy, hxy, hdomy⟩ :=
        exists_domEdge_of_degC_ge_five G C1 hcard7 hconn x hxC1 h5
      exact hdom ⟨y, hy, hxy, hdomy⟩
    have hge3 := hmin x hxC1
    rcases (by omega : degC G C1 x = 3 ∨ degC G C1 x = 4) with h3' | h4'
    · exact hdom (h3 C1 hcard7 hconn hmin hNH x hxC1 h3')
    · exact hNH (hamCycleC_of_degC_eq_four_noDom G C1 hcard7 hmin x hxC1 h4' hnd)

/-- `Deg3Dom7` gives `ClosureMin3` (hence `SevenMin3`). -/
theorem cyclicMin3_of_deg3Dom7 (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : Deg3Dom7 G) : CyclicMin3 G :=
  cyclicMin3_of_noHamDom7 G (noHamDom7_of_deg3 G h3)

theorem sevenMin3_of_deg3Dom7 (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : Deg3Dom7 G) : ∀ C1 : Finset V, SevenMin3 G C1 :=
  sevenMin3_of_cyclicMin3 G (cyclicMin3_of_deg3Dom7 G h3)

/-- **`h9` from `ClosureP3` + `ClosureB` + `CoversSevenB` + `Deg3Dom7`.** -/
theorem h9_of_deg3Dom7 (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    (hP3 : ClosureP3 G) (hB : ClosureB G) (hBcov : CoversSevenB G) (h3 : Deg3Dom7 G) :
    ∀ (u : V) (C1 : Finset V), ResidHyps G z u C1 → Fintype.card V ≤ 9 →
      ¬ RuleC G C1 u → HasHamPathFromNuCellA G C1 u :=
  h9_of_seven G z (sevenP3_of_closureP3 G hP3) (sevenB_of_closureB G hB hBcov)
    (sevenMin3_of_deg3Dom7 G h3)

/-- **`PosaResidualMin` from `ClosureP3`, `ClosureB`, `CoversSevenB`, `Deg3Dom7`, `hbig`,
`StepLowPath`.** -/
theorem posaResidualMin_of_deg3Dom7 (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    (hP3 : ClosureP3 G) (hB : ClosureB G) (hBcov : CoversSevenB G) (h3 : Deg3Dom7 G)
    (hbig : ∀ (u : V) (C1 : Finset V), ResidHyps G z u C1 → 10 ≤ Fintype.card V →
      ¬ HasHamPathFromNuCellA G C1 u →
      (∃ w ∈ C1, PathCoversMissing G C1 u w) → RuleC G C1 u)
    (hLow : StepLowPath G z) : PosaResidualMin G z :=
  posaResidualMin_of_splitSeven G z (sevenP3_of_closureP3 G hP3)
    (sevenB_of_closureB G hB hBcov) (sevenMin3_of_deg3Dom7 G h3) hbig hLow

/-- **s3 window closure from `ClosureP3`, `ClosureB`, `CoversSevenB`, `Deg3Dom7`, `hbig`,
`StepLowPath`.** -/
theorem delZ_s3_9to13_of_deg3Dom7 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hdz : G.degree z < 3) (hn9 : 9 ≤ Fintype.card V) (hn13 : Fintype.card V ≤ 13)
    (hnot2 : ¬ IsTwoConnected G)
    (hP3 : ClosureP3 G) (hB : ClosureB G) (hBcov : CoversSevenB G) (h3 : Deg3Dom7 G)
    (hbig : ∀ (u : V) (C1 : Finset V), ResidHyps G z u C1 → 10 ≤ Fintype.card V →
      ¬ HasHamPathFromNuCellA G C1 u →
      (∃ w ∈ C1, PathCoversMissing G C1 u w) → RuleC G C1 u)
    (hLow : StepLowPath G z) :
    IsTraceable G ∨ (6 : ℝ) ≤ Ls G :=
  delZ_s3_9to13_of_splitSeven G hConn z hrest hdz hn9 hn13 hnot2
    (sevenP3_of_closureP3 G hP3) (sevenB_of_closureB G hB hBcov)
    (sevenMin3_of_deg3Dom7 G h3) hbig hLow

end WOWII190
