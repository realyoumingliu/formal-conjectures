import WOWII190.R38_S3_PosaResid9

/-!
# `R38_S3_PosaResid10.lean` — s3 wrap-up (session 10)

Attacks the remaining `degC = 3` obligation `Deg3Dom7` of `R38_S3_PosaResid9`.

Main result:

```lean
theorem hamCycleC_of_degC_eq_three_noDom (G : SimpleGraph V) [DecidableRel G.Adj]
    (C1 : Finset V) (hcard7 : C1.card = 7) (hmin : ∀ x ∈ C1, 3 ≤ degC G C1 x)
    (x : V) (hxC1 : x ∈ C1) (hdeg3 : degC G C1 x = 3)
    (hnd : ∀ y ∈ C1, G.Adj x y → ∃ v ∈ C1, v ≠ x ∧ v ≠ y ∧ ¬ G.Adj x v ∧ ¬ G.Adj y v) :
    HasHamCycleC G C1
```

and hence `Deg3Dom7` (`deg3Dom7`), plus the updated assembly
`noHamDom7_of_deg3Dom7`, `cyclicMin3_of_deg3Dom7'`, `sevenMin3_of_deg3Dom7'`,
`h9_of_deg3Dom7'`, `posaResidualMin_of_deg3Dom7'`, `delZ_s3_9to13_of_deg3Dom7'`
(now with `Deg3Dom7` discharged), and the same for `NoHamDom7`.

0 `sorry`, 0 new axioms, no `native_decide`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 4000000

/-! ## 1. Explicit 7-cycle helper (same construction as in `R38_S3_PosaResid9`) -/

/-- A `PathVec G 6` from a 7-element `Nodup` list whose consecutive pairs are adjacent. -/
private lemma pathVec7_of_list' (G : SimpleGraph V) {a b c d e f g : V}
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
private lemma nodup_of_toFinset_card' {α : Type*} [DecidableEq α] : ∀ (L : List α),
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
    exact List.nodup_cons.mpr ⟨hnot, nodup_of_toFinset_card' t ht⟩

private lemma chain7' {G : SimpleGraph V} {a b c d e f g : V}
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d e)
    (h5 : G.Adj e f) (h6 : G.Adj f g) :
    ([a, b, c, d, e, f, g] : List V).IsChain G.Adj := by
  rw [List.isChain_iff_getElem]
  intro i h
  have hi : i < 6 := by simp at h; omega
  interval_cases i <;> simp [h1, h2, h3, h4, h5, h6]

/-- Explicit 7-cycle on `S`: adjacency chain `a-b-c-d-e-f-g` plus closing edge `a ~ g`. -/
private lemma cycle7_mk' (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    {a b c d e f g : V}
    (hset : ({a, b, c, d, e, f, g} : Finset V) = S)
    (hcard7 : S.card = 7)
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d e)
    (h5 : G.Adj e f) (h6 : G.Adj f g) (hclose : G.Adj a g) :
    HasHamCycleC G S := by
  have hnod : ([a, b, c, d, e, f, g] : List V).Nodup := by
    apply nodup_of_toFinset_card'
    have h1' : ([a, b, c, d, e, f, g] : List V).toFinset = S := by
      rw [← hset]; simp
    rw [h1']
    simp only [List.length_cons, List.length_nil]
    exact hcard7
  have hchain := chain7' h1 h2 h3 h4 h5 h6
  obtain ⟨P, hP0, hPl, hPm⟩ := pathVec7_of_list' G hnod hchain
  have hmem : ∀ x ∈ ([a, b, c, d, e, f, g] : List V), x ∈ S := by
    intro x hx
    have hx' : x ∈ ({a, b, c, d, e, f, g} : Finset V) := by simpa using hx
    rwa [hset] at hx'
  refine hasHamCycleC_of_path6 G S hcard7 P (fun i => hmem _ (hPm i)) ?_
  rw [hP0, hPl]
  exact hclose

/-! ## 2. Small cardinality helpers -/

/-- A finite set contained in a pair has cardinality at most `2`. -/
private lemma card_le_two_of_subset_pair {S : Finset V} {p q : V} (h : S ⊆ {p, q}) :
    S.card ≤ 2 := by
  calc S.card ≤ ({p, q} : Finset V).card := Finset.card_le_card h
    _ ≤ 2 := by
      have := List.toFinset_card_le (l := [p, q])
      simpa using this

/-- A finite set contained in a triple has cardinality at most `3`. -/
private lemma card_le_three_of_subset_triple {S : Finset V} {p q r : V}
    (h : S ⊆ {p, q, r}) : S.card ≤ 3 := by
  calc S.card ≤ ({p, q, r} : Finset V).card := Finset.card_le_card h
    _ ≤ 3 := by
      have := List.toFinset_card_le (l := [p, q, r])
      simpa using this

/-- Degree bound: `C1`-neighbourhood inside a pair gives `degC ≤ 2`. -/
private lemma degC_le_two_of_subset_pair (G : SimpleGraph V) [DecidableRel G.Adj]
    (C1 : Finset V) {v p q : V} (hsub : G.neighborFinset v ∩ C1 ⊆ {p, q}) :
    degC G C1 v ≤ 2 := by
  have h := card_le_two_of_subset_pair hsub
  simpa [degC] using h

/-- Degree bound: `C1`-neighbourhood inside a singleton gives `degC ≤ 1`. -/
private lemma degC_le_one_of_subset_singleton (G : SimpleGraph V) [DecidableRel G.Adj]
    (C1 : Finset V) {v p : V} (hsub : G.neighborFinset v ∩ C1 ⊆ {p}) :
    degC G C1 v ≤ 1 := by
  have h : (G.neighborFinset v ∩ C1).card ≤ ({p} : Finset V).card :=
    Finset.card_le_card hsub
  rw [Finset.card_singleton] at h
  simpa [degC] using h

/-- If `z ∈ Z` has no `Z`-neighbour, then `z` is adjacent to every vertex of `A`. -/
private lemma z_isolated_nbrs_all_A (G : SimpleGraph V) [DecidableRel G.Adj]
    (C1 : Finset V) (x : V) (A Z : Finset V)
    (hcover : insert x A ∪ Z = C1)
    (hmemZ : ∀ v, v ∈ Z ↔ v ∈ C1 ∧ v ≠ x ∧ ¬ G.Adj x v)
    (hAcard : A.card = 3)
    (hmin : ∀ v ∈ C1, 3 ≤ degC G C1 v)
    {z : V} (hzZ : z ∈ Z)
    (hiso : ∀ w ∈ Z, w ≠ z → ¬ G.Adj z w) :
    ∀ a ∈ A, G.Adj z a := by
  classical
  have hzC1 : z ∈ C1 := ((hmemZ z).mp hzZ).1
  have hnxz : ¬ G.Adj x z := ((hmemZ z).mp hzZ).2.2
  have hsub : G.neighborFinset z ∩ C1 ⊆ A := by
    intro v hv
    obtain ⟨hvN, hvC1⟩ := Finset.mem_inter.mp hv
    have hvadj : G.Adj z v := (G.mem_neighborFinset z v).mp hvN
    have hvne : v ≠ z := (SimpleGraph.Adj.ne hvadj).symm
    have hmem : v ∈ insert x A ∪ Z := by rw [hcover]; exact hvC1
    rcases Finset.mem_union.mp hmem with h | h
    · rcases Finset.mem_insert.mp h with rfl | hvA
      · exact absurd hvadj.symm hnxz
      · exact hvA
    · exact absurd hvadj (hiso v h hvne)
  have hcard3 : (G.neighborFinset z ∩ C1).card = 3 := by
    have hle := Finset.card_le_card hsub
    rw [hAcard] at hle
    have hge : 3 ≤ (G.neighborFinset z ∩ C1).card := hmin z hzC1
    omega
  have heq : G.neighborFinset z ∩ C1 = A := by
    exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard3, hAcard])
  intro a ha
  have ha' : a ∈ G.neighborFinset z ∩ C1 := by rw [heq]; exact ha
  exact (G.mem_neighborFinset z a).mp (Finset.mem_inter.mp ha').1

/-- Exactly one `Z`-edge (`za ~ zb`, `zc` isolated in `Z`) is impossible. -/
private lemma z_one_edge_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (C1 : Finset V) (x : V) (A Z : Finset V)
    (hcover : insert x A ∪ Z = C1)
    (hmemZ : ∀ v, v ∈ Z ↔ v ∈ C1 ∧ v ≠ x ∧ ¬ G.Adj x v)
    (hAcard : A.card = 3) (hZcard : Z.card = 3)
    (hmin : ∀ v ∈ C1, 3 ≤ degC G C1 v)
    (hc_le : ∀ a ∈ A, (G.neighborFinset a ∩ Z).card ≤ 2)
    {za zb zc : V} (hzaZ : za ∈ Z) (hzbZ : zb ∈ Z) (hzcZ : zc ∈ Z)
    (hZeq : Z = {za, zb, zc})
    (hadj : G.Adj za zb) (hnac : ¬ G.Adj za zc) (hnbc : ¬ G.Adj zb zc) :
    False := by
  classical
  have hzaC1 : za ∈ C1 := ((hmemZ za).mp hzaZ).1
  have hzbC1 : zb ∈ C1 := ((hmemZ zb).mp hzbZ).1
  have hnxza : ¬ G.Adj x za := ((hmemZ za).mp hzaZ).2.2
  have hnxzb : ¬ G.Adj x zb := ((hmemZ zb).mp hzbZ).2.2
  have hzcmem : ∀ w ∈ Z, w = za ∨ w = zb ∨ w = zc := by
    intro w hw
    have h : w ∈ ({za, zb, zc} : Finset V) := by rwa [hZeq] at hw
    simpa using h
  -- zc is adjacent to all of A
  have hzc_allA : ∀ a ∈ A, G.Adj zc a := by
    apply z_isolated_nbrs_all_A G C1 x A Z hcover hmemZ hAcard hmin hzcZ
    intro w hw hwne hadjzw
    rcases hzcmem w hw with h | h | h
    · subst h; exact hnac hadjzw.symm
    · subst h; exact hnbc hadjzw.symm
    · exact hwne h
  -- za has at least 2 neighbours in A
  have hza2 : 2 ≤ (G.neighborFinset za ∩ A).card := by
    have hsub : G.neighborFinset za ∩ C1 ⊆ (G.neighborFinset za ∩ A) ∪ {zb} := by
      intro v hv
      obtain ⟨hvN, hvC1⟩ := Finset.mem_inter.mp hv
      have hvadj : G.Adj za v := (G.mem_neighborFinset za v).mp hvN
      have hmem : v ∈ insert x A ∪ Z := by rw [hcover]; exact hvC1
      rcases Finset.mem_union.mp hmem with h | h
      · rcases Finset.mem_insert.mp h with rfl | hvA
        · exact absurd hvadj.symm hnxza
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvN, hvA⟩)
      · rcases hzcmem v h with hv | hv | hv
        · rw [hv] at hvadj; exfalso; exact G.loopless.irrefl za hvadj
        · rw [hv]; exact Finset.mem_union_right _ (Finset.mem_singleton.mpr rfl)
        · rw [hv] at hvadj; exact absurd hvadj hnac
    have hle := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (G.neighborFinset za ∩ A) ({zb} : Finset V)
    have hcard1 : ({zb} : Finset V).card = 1 := Finset.card_singleton zb
    have hge : 3 ≤ (G.neighborFinset za ∩ C1).card := hmin za hzaC1
    omega
  -- zb has at least 2 neighbours in A
  have hzb2 : 2 ≤ (G.neighborFinset zb ∩ A).card := by
    have hsub : G.neighborFinset zb ∩ C1 ⊆ (G.neighborFinset zb ∩ A) ∪ {za} := by
      intro v hv
      obtain ⟨hvN, hvC1⟩ := Finset.mem_inter.mp hv
      have hvadj : G.Adj zb v := (G.mem_neighborFinset zb v).mp hvN
      have hmem : v ∈ insert x A ∪ Z := by rw [hcover]; exact hvC1
      rcases Finset.mem_union.mp hmem with h | h
      · rcases Finset.mem_insert.mp h with rfl | hvA
        · exact absurd hvadj.symm hnxzb
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvN, hvA⟩)
      · rcases hzcmem v h with hv | hv | hv
        · rw [hv]; exact Finset.mem_union_right _ (Finset.mem_singleton.mpr rfl)
        · rw [hv] at hvadj; exfalso; exact G.loopless.irrefl zb hvadj
        · rw [hv] at hvadj; exact absurd hvadj hnbc
    have hle := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (G.neighborFinset zb ∩ A) ({za} : Finset V)
    have hcard1 : ({za} : Finset V).card = 1 := Finset.card_singleton za
    have hge : 3 ≤ (G.neighborFinset zb ∩ C1).card := hmin zb hzbC1
    omega
  -- a vertex of `N(zb) ∩ A` cannot lie in `N(za) ∩ A`
  have hdisj : ∀ b ∈ G.neighborFinset zb ∩ A, b ∉ G.neighborFinset za ∩ A := by
    intro b hb hb'
    obtain ⟨hbN, hbA⟩ := Finset.mem_inter.mp hb
    obtain ⟨hbN', -⟩ := Finset.mem_inter.mp hb'
    have hadjzb : G.Adj zb b := (G.mem_neighborFinset zb b).mp hbN
    have hadjza : G.Adj za b := (G.mem_neighborFinset za b).mp hbN'
    have hadjzc : G.Adj zc b := hzc_allA b hbA
    have hZsub : Z ⊆ G.neighborFinset b ∩ Z := by
      intro z hz
      rcases hzcmem z hz with hv | hv | hv
      · rw [hv] at hz ⊢
        exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b za).mpr hadjza.symm, hz⟩
      · rw [hv] at hz ⊢
        exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b zb).mpr hadjzb.symm, hz⟩
      · rw [hv] at hz ⊢
        exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b zc).mpr hadjzc.symm, hz⟩
    have hle := Finset.card_le_card hZsub
    rw [hZcard] at hle
    have := hc_le b hbA
    omega
  have hsubdiff : G.neighborFinset zb ∩ A ⊆ A \ (G.neighborFinset za ∩ A) := by
    intro b hb
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hb).2, hdisj b hb⟩
  have hle := Finset.card_le_card hsubdiff
  have hcalc : (A \ (G.neighborFinset za ∩ A)).card = 3 - (G.neighborFinset za ∩ A).card := by
    rw [Finset.card_sdiff, hAcard]
    have hsubS : G.neighborFinset za ∩ A ⊆ A := Finset.inter_subset_right
    rw [Finset.inter_eq_left.mpr hsubS]
  omega

/-- No `Z`-edge at all is impossible. -/
private lemma z_zero_edge_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (C1 : Finset V) (x : V) (A Z : Finset V)
    (hcover : insert x A ∪ Z = C1)
    (hmemZ : ∀ v, v ∈ Z ↔ v ∈ C1 ∧ v ≠ x ∧ ¬ G.Adj x v)
    (hAcard : A.card = 3) (hZcard : Z.card = 3)
    (hmin : ∀ v ∈ C1, 3 ≤ degC G C1 v)
    (hc_le : ∀ a ∈ A, (G.neighborFinset a ∩ Z).card ≤ 2)
    {za zb zc : V} (hzaZ : za ∈ Z) (hzbZ : zb ∈ Z) (hzcZ : zc ∈ Z)
    (hZeq : Z = {za, zb, zc})
    (hnab : ¬ G.Adj za zb) (hnac : ¬ G.Adj za zc) (hnbc : ¬ G.Adj zb zc) :
    False := by
  classical
  have hzcmem : ∀ w ∈ Z, w = za ∨ w = zb ∨ w = zc := by
    intro w hw
    have h : w ∈ ({za, zb, zc} : Finset V) := by rwa [hZeq] at hw
    simpa using h
  have hza_all : ∀ a ∈ A, G.Adj za a := by
    apply z_isolated_nbrs_all_A G C1 x A Z hcover hmemZ hAcard hmin hzaZ
    intro w hw hwne hadj
    rcases hzcmem w hw with h | h | h
    · exact hwne h
    · subst h; exact hnab hadj
    · subst h; exact hnac hadj
  have hzb_all : ∀ a ∈ A, G.Adj zb a := by
    apply z_isolated_nbrs_all_A G C1 x A Z hcover hmemZ hAcard hmin hzbZ
    intro w hw hwne hadj
    rcases hzcmem w hw with h | h | h
    · subst h; exact hnab hadj.symm
    · exact hwne h
    · subst h; exact hnbc hadj
  have hzc_all : ∀ a ∈ A, G.Adj zc a := by
    apply z_isolated_nbrs_all_A G C1 x A Z hcover hmemZ hAcard hmin hzcZ
    intro w hw hwne hadj
    rcases hzcmem w hw with h | h | h
    · subst h; exact hnac hadj.symm
    · subst h; exact hnbc hadj.symm
    · exact hwne h
  have hApos : 0 < A.card := by rw [hAcard]; norm_num
  obtain ⟨a, haA⟩ := Finset.card_pos.mp hApos
  have hZsub : Z ⊆ G.neighborFinset a ∩ Z := by
    intro z hz
    rcases hzcmem z hz with hv | hv | hv
    · rw [hv] at hz ⊢
      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a za).mpr (hza_all a haA).symm, hz⟩
    · rw [hv] at hz ⊢
      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a zb).mpr (hzb_all a haA).symm, hz⟩
    · rw [hv] at hz ⊢
      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a zc).mpr (hzc_all a haA).symm, hz⟩
  have hle := Finset.card_le_card hZsub
  rw [hZcard] at hle
  have := hc_le a haA
  omega

/-- In a `3`-element set, given two distinct elements `p, r`, the third element `q`
can be named so that the set is `{p, q, r}`. -/
private lemma third_of_three {α : Type*} [DecidableEq α] {S : Finset α} {p r : α}
    (hcard : S.card = 3) (hp : p ∈ S) (hr : r ∈ S) (hpr : p ≠ r) :
    ∃ q ∈ S, S = {p, q, r} ∧ p ≠ q ∧ q ≠ r := by
  classical
  have h1 : (S.erase r).card = 2 := by rw [Finset.card_erase_of_mem hr, hcard]
  have hp' : p ∈ S.erase r := Finset.mem_erase.mpr ⟨hpr, hp⟩
  have h2 : ((S.erase r).erase p).card = 1 := by rw [Finset.card_erase_of_mem hp', h1]
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp h2
  have hqmem : q ∈ (S.erase r).erase p := by rw [hq]; exact Finset.mem_singleton_self q
  have hqS : q ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hqmem).2).2
  have hqp : q ≠ p := (Finset.mem_erase.mp hqmem).1
  have hqr : q ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hqmem).2).1
  refine ⟨q, hqS, ?_, Ne.symm hqp, hqr⟩
  ext v
  constructor
  · intro hv
    by_cases hvr : v = r
    · rw [hvr]; simp
    · have hv' : v ∈ S.erase r := Finset.mem_erase.mpr ⟨hvr, hv⟩
      by_cases hvp : v = p
      · rw [hvp]; simp
      · have hv'' : v ∈ (S.erase r).erase p := Finset.mem_erase.mpr ⟨hvp, hv'⟩
        rw [hq] at hv''
        have hvq : v = q := Finset.mem_singleton.mp hv''
        rw [hvq]; simp
  · intro hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact hp
    · exact hqS
    · exact hr

/-! ### Permutation helper lemmas (kept out of the large proof context) -/

private lemma perm3_swap12 (z1 z2 z3 : V) :
    ({z1, z2, z3} : Finset V) = {z2, z1, z3} := by
  ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma perm3_swap23 (z1 z2 z3 : V) :
    ({z1, z2, z3} : Finset V) = {z1, z3, z2} := by
  ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma perm3_rot (z1 z2 z3 : V) :
    ({z1, z2, z3} : Finset V) = {z2, z3, z1} := by
  ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma perm3_A (a w a' : V) :
    ({a, w, a'} : Finset V) = {a, a', w} := by
  ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma C1_set_form {C1 A Z : Finset V} {x a P Q R a' w : V}
    (hcover : insert x A ∪ Z = C1) (hA : A = {a, a', w}) (hZ : Z = {P, Q, R}) :
    C1 = {x, a, P, Q, R, a', w} := by
  rw [← hcover, hA, hZ]
  ext v
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

private lemma set7_p1 (x a P Q R a' w : V) :
    ({x, w, a, P, Q, R, a'} : Finset V) = {x, a, P, Q, R, a', w} := by
  ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma set7_p2 (x a P Q R a' w : V) :
    ({x, w, a', R, Q, P, a} : Finset V) = {x, a, P, Q, R, a', w} := by
  ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma set7_p3 (x a P Q R a' w : V) :
    ({x, a, P, w, Q, R, a'} : Finset V) = {x, a, P, Q, R, a', w} := by
  ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma set7_p4 (x a P Q R a' w : V) :
    ({x, a, P, Q, w, R, a'} : Finset V) = {x, a, P, Q, R, a', w} := by
  ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma set7_p5 (x a P Q R a' w : V) :
    ({x, a, Q, P, w, R, a'} : Finset V) = {x, a, P, Q, R, a', w} := by
  ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma set7_p6 (x a P Q R a' w : V) :
    ({x, a, R, w, P, Q, a'} : Finset V) = {x, a, P, Q, R, a', w} := by
  ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma set7_p7 (x a P Q R a' w : V) :
    ({x, a, P, Q, a', R, w} : Finset V) = {x, a, P, Q, R, a', w} := by
  ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-! ## 3. The `degC = 3` no-domination case gives a Hamilton cycle -/

/-- **Main step**: a `C1`-degree-`3` vertex `x` without dominating incident edge forces
a Hamilton cycle of `C1` (when `C1` is `7`-element with min `C1`-degree `≥ 3`). -/
theorem hamCycleC_of_degC_eq_three_noDom (G : SimpleGraph V) [DecidableRel G.Adj]
    (C1 : Finset V) (hcard7 : C1.card = 7) (hmin : ∀ x ∈ C1, 3 ≤ degC G C1 x)
    (x : V) (hxC1 : x ∈ C1) (hdeg3 : degC G C1 x = 3)
    (hnd : ∀ y ∈ C1, G.Adj x y → ∃ v ∈ C1, v ≠ x ∧ v ≠ y ∧ ¬ G.Adj x v ∧ ¬ G.Adj y v) :
    HasHamCycleC G C1 := by
  classical
  set A : Finset V := G.neighborFinset x ∩ C1 with hAdef
  have hAcard : A.card = 3 := by rw [hAdef]; exact hdeg3
  set Z : Finset V := C1 \ insert x A with hZdef
  have hxnotA : x ∉ A := by
    rw [hAdef, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
    rintro ⟨h, -⟩
    exact G.loopless.irrefl x h
  have hAsub : A ⊆ C1 := by rw [hAdef]; exact Finset.inter_subset_right
  have hxAsub : insert x A ⊆ C1 := Finset.insert_subset hxC1 hAsub
  have hinscard : (insert x A).card = 4 := by
    rw [Finset.card_insert_of_notMem hxnotA, hAcard]
  have hZcard : Z.card = 3 := by
    rw [hZdef, Finset.card_sdiff, Finset.inter_eq_left.mpr hxAsub, hcard7, hinscard]
  have hcover : insert x A ∪ Z = C1 := by
    rw [hZdef]; exact Finset.union_sdiff_of_subset hxAsub
  have hmemA : ∀ v, v ∈ A ↔ G.Adj x v ∧ v ∈ C1 := by
    intro v
    rw [hAdef, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
  have hmemZ : ∀ v, v ∈ Z ↔ v ∈ C1 ∧ v ≠ x ∧ ¬ G.Adj x v := by
    intro v
    rw [hZdef, Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ⟨hvC, hvnot⟩
      refine ⟨hvC, ?_, ?_⟩
      · intro h
        exact hvnot (Or.inl h)
      · intro hadj
        exact hvnot (Or.inr ((hmemA v).mpr ⟨hadj, hvC⟩))
    · rintro ⟨hvC, hvx, hna⟩
      refine ⟨hvC, ?_⟩
      rintro (h | h)
      · exact hvx h
      · exact hna ((hmemA v).mp h).1
  -- names of A and Z
  obtain ⟨a1, a2, a3, ha12, ha13, ha23, hAeq⟩ := Finset.card_eq_three.mp hAcard
  obtain ⟨z1, z2, z3, hz12, hz13, hz23, hZeq⟩ := Finset.card_eq_three.mp hZcard
  have ha1A : a1 ∈ A := by rw [hAeq]; simp
  have ha2A : a2 ∈ A := by rw [hAeq]; simp
  have ha3A : a3 ∈ A := by rw [hAeq]; simp
  have hz1Z : z1 ∈ Z := by rw [hZeq]; simp
  have hz2Z : z2 ∈ Z := by rw [hZeq]; simp
  have hz3Z : z3 ∈ Z := by rw [hZeq]; simp
  -- non-domination bound `c(a) ≤ 2` on each `a ∈ A`
  have hnd_a : ∀ a ∈ A, ∃ z ∈ Z, ¬ G.Adj a z := by
    intro a ha
    have haC1 : a ∈ C1 := hAsub ha
    have hxa : G.Adj x a := ((hmemA a).mp ha).1
    obtain ⟨v, hvC1, hvxa, hvx, hnxv, hnay⟩ := hnd a haC1 hxa
    have hvZ : v ∈ Z := (hmemZ v).mpr ⟨hvC1, hvxa, hnxv⟩
    exact ⟨v, hvZ, hnay⟩
  have hc_le : ∀ a ∈ A, (G.neighborFinset a ∩ Z).card ≤ 2 := by
    intro a ha
    obtain ⟨z, hzZ, hnaz⟩ := hnd_a a ha
    have hsub : G.neighborFinset a ∩ Z ⊆ Z.erase z := by
      intro v hv
      obtain ⟨hvN, hvZ⟩ := Finset.mem_inter.mp hv
      rw [Finset.mem_erase]
      refine ⟨?_, hvZ⟩
      intro hveq
      rw [hveq] at hvN
      exact hnaz ((G.mem_neighborFinset a z).mp hvN)
    have h := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hzZ, hZcard] at h
    omega
  -- degree bound on `z ∈ Z`: `degC z ≤ |N(z) ∩ A| + 2`
  have hzdeg : ∀ z ∈ Z, degC G C1 z ≤ (G.neighborFinset z ∩ A).card + 2 := by
    intro z hzZ
    have hzC1 : z ∈ C1 := ((hmemZ z).mp hzZ).1
    have hzx : ¬ G.Adj x z := ((hmemZ z).mp hzZ).2.2
    have hsub : G.neighborFinset z ∩ C1 ⊆ (G.neighborFinset z ∩ A) ∪ (Z.erase z) := by
      intro v hv
      obtain ⟨hvN, hvC1⟩ := Finset.mem_inter.mp hv
      have hvadj : G.Adj z v := (G.mem_neighborFinset z v).mp hvN
      have hmem : v ∈ insert x A ∪ Z := by rw [hcover]; exact hvC1
      rcases Finset.mem_union.mp hmem with h | h
      · rcases Finset.mem_insert.mp h with rfl | hvA
        · exact absurd hvadj.symm hzx
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvN, hvA⟩)
      · refine Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨?_, h⟩)
        intro hvz
        rw [hvz] at hvadj
        exact G.loopless.irrefl z hvadj
    have hcard := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (G.neighborFinset z ∩ A) (Z.erase z)
    have h3 : (Z.erase z).card = 2 := by rw [Finset.card_erase_of_mem hzZ, hZcard]
    have hdeg : degC G C1 z = (G.neighborFinset z ∩ C1).card := rfl
    omega
  have hz_cZ : ∀ z ∈ Z, 1 ≤ (G.neighborFinset z ∩ A).card := by
    intro z hz
    have h := hmin z ((hmemZ z).mp hz).1
    have h2 := hzdeg z hz
    omega
  -- (A) at least two `Z`-edges forming a path in `Z`
  have hZtwo : (G.Adj z1 z2 ∧ G.Adj z2 z3) ∨ (G.Adj z2 z1 ∧ G.Adj z1 z3) ∨
      (G.Adj z1 z3 ∧ G.Adj z3 z2) := by
    by_cases h12 : G.Adj z1 z2
    · by_cases h23 : G.Adj z2 z3
      · exact Or.inl ⟨h12, h23⟩
      · by_cases h13 : G.Adj z1 z3
        · exact Or.inr (Or.inl ⟨h12.symm, h13⟩)
        · exfalso
          exact z_one_edge_contra G C1 x A Z hcover hmemZ hAcard hZcard hmin hc_le
            hz1Z hz2Z hz3Z hZeq h12 h13 h23
    · by_cases h13 : G.Adj z1 z3
      · by_cases h23 : G.Adj z2 z3
        · exact Or.inr (Or.inr ⟨h13, h23.symm⟩)
        · exfalso
          have hZeq' : Z = {z1, z3, z2} := by
            rw [hZeq]; exact perm3_swap23 z1 z2 z3
          exact z_one_edge_contra G C1 x A Z hcover hmemZ hAcard hZcard hmin hc_le
            hz1Z hz3Z hz2Z hZeq' h13 h12 (fun h => h23 h.symm)
      · by_cases h23 : G.Adj z2 z3
        · exfalso
          have hZeq'' : Z = {z2, z3, z1} := by
            rw [hZeq]; exact perm3_rot z1 z2 z3
          exact z_one_edge_contra G C1 x A Z hcover hmemZ hAcard hZcard hmin hc_le
            hz2Z hz3Z hz1Z hZeq'' h23 (fun h => h12 h.symm) (fun h => h13 h.symm)
        · exfalso
          exact z_zero_edge_contra G C1 x A Z hcover hmemZ hAcard hZcard hmin hc_le
            hz1Z hz2Z hz3Z hZeq h12 h13 h23
  -- (B) name the `Z`-path `p - q - r`
  have hZpath : ∃ p q r : V, p ∈ Z ∧ q ∈ Z ∧ r ∈ Z ∧ Z = {p, q, r} ∧
      p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ G.Adj p q ∧ G.Adj q r := by
    rcases hZtwo with ⟨h12, h23⟩ | ⟨h21, h13⟩ | ⟨h13, h32⟩
    · exact ⟨z1, z2, z3, hz1Z, hz2Z, hz3Z, hZeq, hz12, hz13, hz23, h12, h23⟩
    · refine ⟨z2, z1, z3, hz2Z, hz1Z, hz3Z, ?_, hz12.symm, hz23, hz13, h21, h13⟩
      rw [hZeq]; exact perm3_swap12 z1 z2 z3
    · refine ⟨z1, z3, z2, hz1Z, hz3Z, hz2Z, ?_, hz13, hz12, hz23.symm, h13, h32⟩
      rw [hZeq]; exact perm3_swap23 z1 z2 z3
  obtain ⟨p, q, r, hpZ, hqZ, hrZ, hZeq', hpqD, hprD, hqrD, hpq_adj, hqr_adj⟩ := hZpath
  have hmemtri : ∀ u ∈ Z, u = p ∨ u = q ∨ u = r := by
    intro u hu
    have h : u ∈ ({p, q, r} : Finset V) := by rwa [hZeq'] at hu
    simpa using h
  -- (C) attachment: find the `A`-endpoints of a `5`-vertex path `a - P - Q - R - a'`
  have hfive : ∃ a a' P Q R : V,
      a ∈ A ∧ a' ∈ A ∧ a ≠ a' ∧ P ∈ Z ∧ Q ∈ Z ∧ R ∈ Z ∧ Z = {P, Q, R} ∧
      P ≠ Q ∧ P ≠ R ∧ Q ≠ R ∧ G.Adj a P ∧ G.Adj P Q ∧ G.Adj Q R ∧ G.Adj R a' := by
    by_cases htr : G.Adj p r
    · -- triangle case: `Z` is a clique, choose endpoints freely
      have htri : ∀ u ∈ Z, ∀ v ∈ Z, u ≠ v → G.Adj u v := by
        intro u hu v hv huv
        rcases hmemtri u hu with hu' | hu' | hu'
        · rcases hmemtri v hv with hv' | hv' | hv'
          · rw [hu', hv'] at huv; exact absurd rfl huv
          · rw [hu', hv']; exact hpq_adj
          · rw [hu', hv']; exact htr
        · rcases hmemtri v hv with hv' | hv' | hv'
          · rw [hu', hv']; exact hpq_adj.symm
          · rw [hu', hv'] at huv; exact absurd rfl huv
          · rw [hu', hv']; exact hqr_adj
        · rcases hmemtri v hv with hv' | hv' | hv'
          · rw [hu', hv']; exact htr.symm
          · rw [hu', hv']; exact hqr_adj.symm
          · rw [hu', hv'] at huv; exact absurd rfl huv
      have tri_exists : ∃ P R a a' : V, P ∈ Z ∧ R ∈ Z ∧ P ≠ R ∧ a ∈ A ∧ a' ∈ A ∧
          a ≠ a' ∧ G.Adj a P ∧ G.Adj a' R := by
        by_cases hbig : ∃ z ∈ Z, 2 ≤ (G.neighborFinset z ∩ A).card
        · obtain ⟨z0, hz0Z, hz0card⟩ := hbig
          obtain ⟨z', hz'Z, hz'ne⟩ : ∃ z' ∈ Z, z' ≠ z0 := by
            by_cases hzp : z0 = p
            · exact ⟨q, hqZ, by rw [hzp]; exact Ne.symm hpqD⟩
            · by_cases hzq : z0 = q
              · exact ⟨p, hpZ, by rw [hzq]; exact hpqD⟩
              · have hzr : z0 = r := by
                  rcases hmemtri z0 hz0Z with h | h | h
                  · exact absurd h hzp
                  · exact absurd h hzq
                  · exact h
                exact ⟨p, hpZ, by rw [hzr]; exact hprD⟩
          have hz'pos : 0 < (G.neighborFinset z' ∩ A).card := by
            have := hz_cZ z' hz'Z; omega
          obtain ⟨a', ha'S⟩ := Finset.card_pos.mp hz'pos
          have hErasePos : 0 < ((G.neighborFinset z0 ∩ A).erase a').card := by
            by_cases hmem : a' ∈ G.neighborFinset z0 ∩ A
            · rw [Finset.card_erase_of_mem hmem]; omega
            · rw [Finset.erase_eq_of_notMem hmem]; omega
          obtain ⟨a, haE⟩ := Finset.card_pos.mp hErasePos
          have haS : a ∈ G.neighborFinset z0 ∩ A := (Finset.mem_erase.mp haE).2
          have hane : a ≠ a' := (Finset.mem_erase.mp haE).1
          have haA : a ∈ A := (Finset.mem_inter.mp haS).2
          have ha'A : a' ∈ A := (Finset.mem_inter.mp ha'S).2
          have haP : G.Adj a z0 :=
            ((G.mem_neighborFinset z0 a).mp (Finset.mem_inter.mp haS).1).symm
          have ha'R : G.Adj a' z' :=
            ((G.mem_neighborFinset z' a').mp (Finset.mem_inter.mp ha'S).1).symm
          exact ⟨z0, z', a, a', hz0Z, hz'Z, Ne.symm hz'ne, haA, ha'A, hane, haP, ha'R⟩
        · -- every `z ∈ Z` has a unique `A`-neighbour
          have hbig' : ∀ z ∈ Z, ¬ 2 ≤ (G.neighborFinset z ∩ A).card := by
            intro z hz h; exact hbig ⟨z, hz, h⟩
          have hp_pos : 0 < (G.neighborFinset p ∩ A).card := by
            have := hz_cZ p hpZ; omega
          obtain ⟨a0, ha0⟩ := Finset.card_pos.mp hp_pos
          have ha0A : a0 ∈ A := (Finset.mem_inter.mp ha0).2
          have ha0P : G.Adj a0 p :=
            ((G.mem_neighborFinset p a0).mp (Finset.mem_inter.mp ha0).1).symm
          by_cases hex : ∃ z ∈ Z, z ≠ p ∧ ∃ a' ∈ G.neighborFinset z ∩ A, a' ≠ a0
          · obtain ⟨z, hzZ, hzp, a', ha'S, hne⟩ := hex
            have ha'R : G.Adj a' z :=
              ((G.mem_neighborFinset z a').mp (Finset.mem_inter.mp ha'S).1).symm
            exact ⟨p, z, a0, a', hpZ, hzZ, Ne.symm hzp, ha0A, (Finset.mem_inter.mp ha'S).2,
              Ne.symm hne, ha0P, ha'R⟩
          · have hall : ∀ z ∈ Z, z ≠ p → ∀ a' ∈ G.neighborFinset z ∩ A, a' = a0 := by
              intro z hzZ hzp a' ha'
              by_contra hne
              exact hex ⟨z, hzZ, hzp, a', ha', hne⟩
            have halla : ∀ z ∈ Z, a0 ∈ G.neighborFinset z ∩ A := by
              intro z hzZ
              by_cases hzp : z = p
              · rw [hzp]; exact ha0
              · obtain ⟨a', ha'⟩ := Finset.card_pos.mp
                  (by have := hz_cZ z hzZ; omega : 0 < (G.neighborFinset z ∩ A).card)
                have heq : a' = a0 := hall z hzZ hzp a' ha'
                rw [heq] at ha'; exact ha'
            have hZsub : Z ⊆ G.neighborFinset a0 ∩ Z := by
              intro z hzZ
              have h := halla z hzZ
              obtain ⟨hzN, hzA⟩ := Finset.mem_inter.mp h
              exact Finset.mem_inter.mpr
                ⟨(G.mem_neighborFinset a0 z).mpr ((G.mem_neighborFinset z a0).mp hzN).symm, hzZ⟩
            have hle := Finset.card_le_card hZsub
            rw [hZcard] at hle
            have hc := hc_le a0 ha0A
            omega
      obtain ⟨P, R, a, a', hPZ, hRZ, hPR, haA, ha'A, haa', haP, ha'R⟩ := tri_exists
      obtain ⟨Q, hQZ, hZPQR, hPQ, hQR⟩ := third_of_three (S := Z) hZcard hPZ hRZ hPR
      have hPQadj : G.Adj P Q := htri P hPZ Q hQZ hPQ
      have hQRadj : G.Adj Q R := htri Q hQZ R hRZ hQR
      exact ⟨a, a', P, Q, R, haA, ha'A, haa', hPZ, hQZ, hRZ, hZPQR, hPQ, hPR, hQR,
        haP, hPQadj, hQRadj, ha'R.symm⟩
    · -- path case: `p - q - r` with `p ≁ r`
      have h2p : 2 ≤ (G.neighborFinset p ∩ A).card := by
        have hpC1 : p ∈ C1 := ((hmemZ p).mp hpZ).1
        have hnxp : ¬ G.Adj x p := ((hmemZ p).mp hpZ).2.2
        have hsub : G.neighborFinset p ∩ C1 ⊆ (G.neighborFinset p ∩ A) ∪ {q} := by
          intro v hv
          obtain ⟨hvN, hvC1⟩ := Finset.mem_inter.mp hv
          have hvadj : G.Adj p v := (G.mem_neighborFinset p v).mp hvN
          have hmem : v ∈ insert x A ∪ Z := by rw [hcover]; exact hvC1
          rcases Finset.mem_union.mp hmem with h | h
          · rcases Finset.mem_insert.mp h with rfl | hvA
            · exact absurd hvadj.symm hnxp
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvN, hvA⟩)
          · rcases hmemtri v h with hv' | hv' | hv'
            · rw [hv'] at hvadj; exfalso; exact G.loopless.irrefl p hvadj
            · rw [hv']; exact Finset.mem_union_right _ (Finset.mem_singleton.mpr rfl)
            · rw [hv'] at hvadj; exact absurd hvadj htr
        have hle := Finset.card_le_card hsub
        have h2 := Finset.card_union_le (G.neighborFinset p ∩ A) ({q} : Finset V)
        have hcard1 : ({q} : Finset V).card = 1 := Finset.card_singleton q
        have hge : 3 ≤ (G.neighborFinset p ∩ C1).card := hmin p hpC1
        omega
      have h2r : 2 ≤ (G.neighborFinset r ∩ A).card := by
        have hrC1 : r ∈ C1 := ((hmemZ r).mp hrZ).1
        have hnxr : ¬ G.Adj x r := ((hmemZ r).mp hrZ).2.2
        have hsub : G.neighborFinset r ∩ C1 ⊆ (G.neighborFinset r ∩ A) ∪ {q} := by
          intro v hv
          obtain ⟨hvN, hvC1⟩ := Finset.mem_inter.mp hv
          have hvadj : G.Adj r v := (G.mem_neighborFinset r v).mp hvN
          have hmem : v ∈ insert x A ∪ Z := by rw [hcover]; exact hvC1
          rcases Finset.mem_union.mp hmem with h | h
          · rcases Finset.mem_insert.mp h with rfl | hvA
            · exact absurd hvadj.symm hnxr
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvN, hvA⟩)
          · rcases hmemtri v h with hv' | hv' | hv'
            · rw [hv'] at hvadj; exact absurd hvadj (fun hh => htr hh.symm)
            · rw [hv']; exact Finset.mem_union_right _ (Finset.mem_singleton.mpr rfl)
            · rw [hv'] at hvadj; exfalso; exact G.loopless.irrefl r hvadj
        have hle := Finset.card_le_card hsub
        have h2 := Finset.card_union_le (G.neighborFinset r ∩ A) ({q} : Finset V)
        have hcard1 : ({q} : Finset V).card = 1 := Finset.card_singleton q
        have hge : 3 ≤ (G.neighborFinset r ∩ C1).card := hmin r hrC1
        omega
      have hex : ∃ a ∈ G.neighborFinset p ∩ A, ∃ a' ∈ G.neighborFinset r ∩ A, a ≠ a' := by
        by_contra hcon
        have hcon' : ∀ a ∈ G.neighborFinset p ∩ A, ∀ a' ∈ G.neighborFinset r ∩ A,
            a = a' := by
          intro a ha a' ha'
          by_contra hne
          exact hcon ⟨a, ha, a', ha', hne⟩
        have hpos : 0 < (G.neighborFinset r ∩ A).card := by omega
        obtain ⟨a', ha'r⟩ := Finset.card_pos.mp hpos
        have hsub : G.neighborFinset p ∩ A ⊆ {a'} := by
          intro a ha
          rw [Finset.mem_singleton]
          exact hcon' a ha a' ha'r
        have hle := Finset.card_le_card hsub
        rw [Finset.card_singleton] at hle
        omega
      obtain ⟨a, haS, a', ha'S, hane⟩ := hex
      have haA : a ∈ A := (Finset.mem_inter.mp haS).2
      have ha'A : a' ∈ A := (Finset.mem_inter.mp ha'S).2
      have haP : G.Adj a p :=
        ((G.mem_neighborFinset p a).mp (Finset.mem_inter.mp haS).1).symm
      have ha'R : G.Adj a' r :=
        ((G.mem_neighborFinset r a').mp (Finset.mem_inter.mp ha'S).1).symm
      exact ⟨a, a', p, q, r, haA, ha'A, hane, hpZ, hqZ, hrZ, hZeq', hpqD, hprD, hqrD,
        haP, hpq_adj, hqr_adj, ha'R.symm⟩
  obtain ⟨a, a', P, Q, R, haA, ha'A, haa', hPZ, hQZ, hRZ, hZeqPQR, hPQD, hPRD, hQRD,
    haP, hPQadj, hQRadj, ha'R⟩ := hfive
  obtain ⟨w, hwA, hAeq', h_aw, h_wa'⟩ := third_of_three (S := A) hAcard haA ha'A haa'
  have hAeq'' : A = {a, a', w} := by
    rw [hAeq']; exact perm3_A a w a'
  have hC1set : C1 = {x, a, P, Q, R, a', w} :=
    C1_set_form hcover hAeq'' hZeqPQR
  have memC1 : ∀ v, v ∈ C1 → v = x ∨ v = a ∨ v = P ∨ v = Q ∨ v = R ∨ v = a' ∨ v = w := by
    intro v hv
    have h : v ∈ ({x, a, P, Q, R, a', w} : Finset V) := by rwa [hC1set] at hv
    simpa using h
  have hxa : G.Adj x a := ((hmemA a).mp haA).1
  have hxa' : G.Adj x a' := ((hmemA a').mp ha'A).1
  have hxw : G.Adj x w := ((hmemA w).mp hwA).1
  have hnxQ : ¬ G.Adj x Q := ((hmemZ Q).mp hQZ).2.2
  have hwC1 : w ∈ C1 := ((hmemA w).mp hwA).2
  have haC1 : a ∈ C1 := ((hmemA a).mp haA).2
  have hQC1 : Q ∈ C1 := ((hmemZ Q).mp hQZ).1
  -- case analysis on the neighbours of `w` inside `{a, P, Q, R, a'}`
  by_cases hwa : G.Adj w a
  · refine cycle7_mk' G C1 ?_ hcard7 hxw hwa haP hPQadj hQRadj ha'R hxa'
    rw [hC1set]; exact set7_p1 x a P Q R a' w
  · by_cases hwa' : G.Adj w a'
    · refine cycle7_mk' G C1 ?_ hcard7 hxw hwa' ha'R.symm hQRadj.symm hPQadj.symm haP.symm hxa
      rw [hC1set]; exact set7_p2 x a P Q R a' w
    · by_cases hwq : G.Adj w Q
      · by_cases hwp : G.Adj w P
        · refine cycle7_mk' G C1 ?_ hcard7 hxa haP hwp.symm hwq hQRadj ha'R hxa'
          rw [hC1set]; exact set7_p3 x a P Q R a' w
        · by_cases hwr : G.Adj w R
          · refine cycle7_mk' G C1 ?_ hcard7 hxa haP hPQadj hwq.symm hwr ha'R hxa'
            rw [hC1set]; exact set7_p4 x a P Q R a' w
          · -- `w` would have `C1`-neighbours only in `{x, Q}`: impossible
            exfalso
            have hsub : G.neighborFinset w ∩ C1 ⊆ {x, Q} := by
              intro v hv
              obtain ⟨hvN, hvC1⟩ := Finset.mem_inter.mp hv
              have hvadj : G.Adj w v := (G.mem_neighborFinset w v).mp hvN
              rcases memC1 v hvC1 with h | h | h | h | h | h | h
              · rw [h]; simp
              · rw [h] at hvadj; exact absurd hvadj hwa
              · rw [h] at hvadj; exact absurd hvadj hwp
              · rw [h]; simp
              · rw [h] at hvadj; exact absurd hvadj hwr
              · rw [h] at hvadj; exact absurd hvadj hwa'
              · rw [h] at hvadj; exact absurd hvadj (G.loopless.irrefl w)
            have hle := degC_le_two_of_subset_pair G C1 hsub
            have h := hmin w hwC1
            omega
      · -- `¬ w ~ Q`: force `w ~ P` and `w ~ R` from `degC w ≥ 3`
        have hwp : G.Adj w P := by
          by_contra hcon
          have hsub : G.neighborFinset w ∩ C1 ⊆ {x, R} := by
            intro v hv
            obtain ⟨hvN, hvC1⟩ := Finset.mem_inter.mp hv
            have hvadj : G.Adj w v := (G.mem_neighborFinset w v).mp hvN
            rcases memC1 v hvC1 with h | h | h | h | h | h | h
            · rw [h]; simp
            · rw [h] at hvadj; exact absurd hvadj hwa
            · rw [h] at hvadj; exact absurd hvadj hcon
            · rw [h] at hvadj; exact absurd hvadj hwq
            · rw [h]; simp
            · rw [h] at hvadj; exact absurd hvadj hwa'
            · rw [h] at hvadj; exact absurd hvadj (G.loopless.irrefl w)
          have hle := degC_le_two_of_subset_pair G C1 hsub
          have h := hmin w hwC1
          omega
        have hwr : G.Adj w R := by
          by_contra hcon
          have hsub : G.neighborFinset w ∩ C1 ⊆ {x, P} := by
            intro v hv
            obtain ⟨hvN, hvC1⟩ := Finset.mem_inter.mp hv
            have hvadj : G.Adj w v := (G.mem_neighborFinset w v).mp hvN
            rcases memC1 v hvC1 with h | h | h | h | h | h | h
            · rw [h]; simp
            · rw [h] at hvadj; exact absurd hvadj hwa
            · rw [h]; simp
            · rw [h] at hvadj; exact absurd hvadj hwq
            · rw [h] at hvadj; exact absurd hvadj hcon
            · rw [h] at hvadj; exact absurd hvadj hwa'
            · rw [h] at hvadj; exact absurd hvadj (G.loopless.irrefl w)
          have hle := degC_le_two_of_subset_pair G C1 hsub
          have h := hmin w hwC1
          omega
        by_cases hc1 : G.Adj a Q
        · refine cycle7_mk' G C1 ?_ hcard7 hxa hc1 hPQadj.symm hwp.symm hwr ha'R hxa'
          rw [hC1set]; exact set7_p5 x a P Q R a' w
        · -- `degC Q ≥ 3` forces `Q ~ a'`
          have hc4 : G.Adj Q a' := by
            by_contra hcon
            have hsub : G.neighborFinset Q ∩ C1 ⊆ {P, R} := by
              intro v hv
              obtain ⟨hvN, hvC1⟩ := Finset.mem_inter.mp hv
              have hvadj : G.Adj Q v := (G.mem_neighborFinset Q v).mp hvN
              rcases memC1 v hvC1 with h | h | h | h | h | h | h
              · rw [h] at hvadj; exact absurd hvadj.symm hnxQ
              · rw [h] at hvadj; exact absurd hvadj.symm hc1
              · rw [h]; simp
              · rw [h] at hvadj; exact absurd hvadj (G.loopless.irrefl Q)
              · rw [h]; simp
              · rw [h] at hvadj; exact absurd hvadj hcon
              · rw [h] at hvadj; exact absurd hvadj.symm hwq
            have hle := degC_le_two_of_subset_pair G C1 hsub
            have h := hmin Q hQC1
            omega
          by_cases hc2 : G.Adj a R
          · refine cycle7_mk' G C1 ?_ hcard7 hxa hc2 hwr.symm hwp hPQadj hc4 hxa'
            rw [hC1set]; exact set7_p6 x a P Q R a' w
          · -- `degC a ≥ 3` forces `a ~ a'`
            have hc3 : G.Adj a a' := by
              by_contra hcon
              have hsub : G.neighborFinset a ∩ C1 ⊆ {x, P} := by
                intro v hv
                obtain ⟨hvN, hvC1⟩ := Finset.mem_inter.mp hv
                have hvadj : G.Adj a v := (G.mem_neighborFinset a v).mp hvN
                rcases memC1 v hvC1 with h | h | h | h | h | h | h
                · rw [h]; simp
                · rw [h] at hvadj; exact absurd hvadj (G.loopless.irrefl a)
                · rw [h]; simp
                · rw [h] at hvadj; exact absurd hvadj hc1
                · rw [h] at hvadj; exact absurd hvadj hc2
                · rw [h] at hvadj; exact absurd hvadj hcon
                · rw [h] at hvadj; exact absurd hvadj.symm hwa
              have hle := degC_le_two_of_subset_pair G C1 hsub
              have h := hmin a haC1
              omega
            refine cycle7_mk' G C1 ?_ hcard7 hxa haP hPQadj hc4 ha'R.symm hwr.symm hxw
            rw [hC1set]; exact set7_p7 x a P Q R a' w

/-! ## 4. `Deg3Dom7` discharged and the assembly -/

/-- **`Deg3Dom7` is now unconditional** (`degC = 3` no-domination gives a Hamilton cycle). -/
theorem deg3Dom7 (G : SimpleGraph V) [DecidableRel G.Adj] : Deg3Dom7 G := by
  intro C1 hcard7 hconn hmin hNH x hxC1 hdeg3
  by_cases hdom : ∃ y ∈ C1, G.Adj x y ∧ ∀ v ∈ C1, v = x ∨ v = y ∨ G.Adj x v ∨ G.Adj y v
  · exact hdom
  · exfalso
    apply hNH
    refine hamCycleC_of_degC_eq_three_noDom G C1 hcard7 hmin x hxC1 hdeg3 ?_
    intro y hy hyx
    by_contra hcon
    apply hdom
    refine ⟨y, hy, hyx, ?_⟩
    intro v hv
    by_contra hbad
    have hvx : v ≠ x := fun h => hbad (Or.inl h)
    have hvy : v ≠ y := fun h => hbad (Or.inr (Or.inl h))
    have hnx : ¬ G.Adj x v := fun h => hbad (Or.inr (Or.inr (Or.inl h)))
    have hny : ¬ G.Adj y v := fun h => hbad (Or.inr (Or.inr (Or.inr h)))
    exact hcon ⟨v, hv, hvx, hvy, hnx, hny⟩

/-- `NoHamDom7` is now unconditional. -/
theorem noHamDom7_uncond (G : SimpleGraph V) [DecidableRel G.Adj] : NoHamDom7 G :=
  noHamDom7_of_deg3 G (deg3Dom7 G)

/-- `CyclicMin3` is now unconditional. -/
theorem cyclicMin3_uncond (G : SimpleGraph V) [DecidableRel G.Adj] : CyclicMin3 G :=
  cyclicMin3_of_noHamDom7 G (noHamDom7_uncond G)

/-- `SevenMin3` is now unconditional (closes the `SevenMin3` socket of `h9`). -/
theorem sevenMin3_uncond (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ C1 : Finset V, SevenMin3 G C1 :=
  sevenMin3_of_noHamDom7 G (noHamDom7_uncond G)

/-- **`h9` from `ClosureP3` + `ClosureB` + `CoversSevenB`** (with `Deg3Dom7` discharged). -/
theorem h9_uncond (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    (hP3 : ClosureP3 G) (hB : ClosureB G) (hBcov : CoversSevenB G) :
    ∀ (u : V) (C1 : Finset V), ResidHyps G z u C1 → Fintype.card V ≤ 9 →
      ¬ RuleC G C1 u → HasHamPathFromNuCellA G C1 u :=
  h9_of_deg3Dom7 G z hP3 hB hBcov (deg3Dom7 G)

/-- **`PosaResidualMin` from `ClosureP3`, `ClosureB`, `CoversSevenB`, `hbig`, `StepLowPath`**
(with `Deg3Dom7` discharged). -/
theorem posaResidualMin_uncond (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    (hP3 : ClosureP3 G) (hB : ClosureB G) (hBcov : CoversSevenB G)
    (hbig : ∀ (u : V) (C1 : Finset V), ResidHyps G z u C1 → 10 ≤ Fintype.card V →
      ¬ HasHamPathFromNuCellA G C1 u →
      (∃ w ∈ C1, PathCoversMissing G C1 u w) → RuleC G C1 u)
    (hLow : StepLowPath G z) : PosaResidualMin G z :=
  posaResidualMin_of_deg3Dom7 G z hP3 hB hBcov (deg3Dom7 G) hbig hLow

/-- **s3 window closure from `ClosureP3`, `ClosureB`, `CoversSevenB`, `hbig`, `StepLowPath`**
(with `Deg3Dom7` discharged). -/
theorem delZ_s3_9to13_uncond [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hdz : G.degree z < 3) (hn9 : 9 ≤ Fintype.card V) (hn13 : Fintype.card V ≤ 13)
    (hnot2 : ¬ IsTwoConnected G)
    (hP3 : ClosureP3 G) (hB : ClosureB G) (hBcov : CoversSevenB G)
    (hbig : ∀ (u : V) (C1 : Finset V), ResidHyps G z u C1 → 10 ≤ Fintype.card V →
      ¬ HasHamPathFromNuCellA G C1 u →
      (∃ w ∈ C1, PathCoversMissing G C1 u w) → RuleC G C1 u)
    (hLow : StepLowPath G z) :
    IsTraceable G ∨ (6 : ℝ) ≤ Ls G :=
  delZ_s3_9to13_of_deg3Dom7 G hConn z hrest hdz hn9 hn13 hnot2 hP3 hB hBcov
    (deg3Dom7 G) hbig hLow

end WOWII190
