import WOWII190.R38_S3_PosaResid4

/-!
# R38_S3_PosaResid5.lean — s3 wrap-up (session 5)

PosaResidualMin / BadResidual are still the single open obligation.  This file

1. derives the *no-witness degree bounds at u* in the residual context
   (degree_u_eq_of_cellA, 
oWitness_A_deg_bound, 
oWitness_uab_union_le);
2. packages the two ¬ HasHamPathFromNuCellA structural exclusions
   (missing_not_adj_last, posa_closure_of_rot_missing);
3. turns the P-independence of N(w) (missing_not_adj_consecutive) into a
   *cardinality bound* (	wo_mul_card_le_of_no_consecutive,
   missing_neighbor_card_le): `2 * |N(w) ∩ C| ≤ |C|`, hence a missing vertex
   outside A has degree ≤ 4 (missing_deg_le_four_of_not_adj);
4. isolates the remaining mathematical content as **two local steps**:

   * StepMissing (verified on 128/128 residual instances with k = m-1):
     a covering path P of C1 \ {w} from A forces the {u, a, b} rule RuleC;
   * StepLowPath (verified on 7/7 residual instances with k ≤ m-2):
     if no such covering path exists then RuleB;

   and proves StepMissing ∧ StepLowPath → PosaResidualMin (posaResidualMin_of_steps)
   and the s3 closure delZ_s3_9to13_of_steps.

All declarations are proved (0 sorry, no new axioms, no 
ative_decide).
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## 1. u's degree in the residual context, and no-witness bounds at u -/

/-- In the residual context the neighbourhood of u is exactly {z} ∪ (N u ∩ C1). -/
lemma neighborFinset_u_eq_of_cellA (G : SimpleGraph V) [DecidableRel G.Adj] (u z : V)
    (C1 : Finset V) (hC1eq : C1 = (Finset.univ.erase u).erase z) (huz : G.Adj u z) :
    G.neighborFinset u = insert z (G.neighborFinset u ∩ C1) := by
  classical
  ext v
  constructor
  · intro hv
    have hvN : G.Adj u v := (G.mem_neighborFinset u v).mp hv
    have hvu : v ≠ u := hvN.ne.symm
    by_cases hvz : v = z
    · rw [hvz]; exact Finset.mem_insert_self z _
    · rw [Finset.mem_insert]
      right
      refine Finset.mem_inter.mpr ⟨hv, ?_⟩
      rw [hC1eq, Finset.mem_erase, Finset.mem_erase]
      exact ⟨hvz, hvu, Finset.mem_univ v⟩
  · intro hv
    rw [Finset.mem_insert] at hv
    rcases hv with hvz | hv
    · rw [hvz]
      exact (G.mem_neighborFinset u z).mpr huz
    · exact (Finset.mem_inter.mp hv).1

/-- In the residual context, deg u = |A| + 1. -/
lemma degree_u_eq_of_cellA (G : SimpleGraph V) [DecidableRel G.Adj] (u z : V)
    (C1 : Finset V) (hC1eq : C1 = (Finset.univ.erase u).erase z) (huz : G.Adj u z) :
    G.degree u = (G.neighborFinset u ∩ C1).card + 1 := by
  classical
  have hznot : z ∉ G.neighborFinset u ∩ C1 := by
    rw [Finset.mem_inter]
    rintro ⟨-, hzC1⟩
    rw [hC1eq, Finset.mem_erase] at hzC1
    exact hzC1.1 rfl
  have hcardu : (G.neighborFinset u).card = (G.neighborFinset u ∩ C1).card + 1 := by
    conv_lhs => rw [neighborFinset_u_eq_of_cellA G u z C1 hC1eq huz]
    rw [Finset.card_insert_of_notMem hznot]
  rw [← G.card_neighborFinset_eq_degree, hcardu]

/-- **No-witness degree bound at A**: for  ∈ A (i.e. u ~ a), the no-witness hypothesis
gives deg a + |A| ≤ 6 + |N a ∩ N u|. -/
lemma noWitness_A_deg_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (hno : forall D0 : Finset V, D0.card ≤ 3 → D0.Nonempty →
      (G.induce (D0 : Set V)).Connected → (extN G D0).card ≤ 5)
    {u z : V} {C1 : Finset V} (hC1eq : C1 = (Finset.univ.erase u).erase z) (huz : G.Adj u z)
    {a : V} (hua : G.Adj u a) :
    G.degree a + (G.neighborFinset u ∩ C1).card ≤
      6 + (G.neighborFinset u ∩ G.neighborFinset a).card := by
  have h := noWitness_pair_bound G hno hua
  have hdu := degree_u_eq_of_cellA G u z C1 hC1eq huz
  omega

/-- **No-witness triple bound at {u, a, b}**: u ~ a ~ b with  ∈ C1 gives
|N u ∪ N a ∪ N b| ≤ 8. -/
lemma noWitness_uab_union_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (hno : forall D0 : Finset V, D0.card ≤ 3 → D0.Nonempty →
      (G.induce (D0 : Set V)).Connected → (extN G D0).card ≤ 5)
    {u z : V} {C1 : Finset V} (hC1eq : C1 = (Finset.univ.erase u).erase z)
    {a b : V} (hbC1 : b ∈ C1) (hua : G.Adj u a) (hab : G.Adj a b) :
    (G.neighborFinset u ∪ G.neighborFinset a ∪ G.neighborFinset b).card ≤ 8 := by
  have hub : u ≠ b := by
    rw [hC1eq, Finset.mem_erase, Finset.mem_erase] at hbC1
    exact fun h => hbC1.2.1 h.symm
  exact noWitness_triple_union_le G hno hua hab hub

/-! ## 2. ¬ HasHamPathFromNuCellA exclusions, packaged -/

/-- The last vertex of P is a right-rotation endpoint (RotReachable P.reverse). -/
lemma rotReachable_rev_last_f {G : SimpleGraph V} [DecidableRel G.Adj] {k : Nat}
    (P : PathVec G k) :
    RotReachable P.reverse (P.f (Fin.last k)) :=
  ⟨P.reverse, PosaRotPath.base, P.reverse_zero⟩

/-- **w is not adjacent to the last vertex of P** (specialisation of

otReachable_rev_not_adj_missing to the base rotation endpoint P.f (last)). -/
lemma missing_not_adj_last (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (u w : V) (P : PathVec G (C.card - 2))
    (hPcov : forall i : Fin ((C.card - 2) + 1), P.f i ∈ C)
    (hsurj : ∀ v ∈ C, v = w ∨ ∃ i : Fin ((C.card - 2) + 1), P.f i = v)
    (hwC : w ∈ C) (hwout : w ∉ Set.range P.f) (hcard3 : 3 ≤ C.card)
    (hu : G.Adj u (P.f 0)) (hHP : ¬ HasHamPathFromNuCellA G C u) :
    ¬ G.Adj (P.f (Fin.last (C.card - 2))) w :=
  rotReachable_rev_not_adj_missing G C u w P hPcov hsurj hwC hwout hcard3 hu hHP
    (rotReachable_rev_last_f P)

/-- **Pósa closure in the missing-vertex setting**: if 
 is a right-rotation endpoint of P
(RotReachable P.reverse r) and 
 ~ x with x ∈ range P, then x is the start of P,
another right-rotation endpoint, or P-consecutive to one. -/
lemma posa_closure_of_rot_missing (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (u w : V) (P : PathVec G (C.card - 2))
    (hPcov : forall i : Fin ((C.card - 2) + 1), P.f i ∈ C)
    (hsurj : ∀ v ∈ C, v = w ∨ ∃ i : Fin ((C.card - 2) + 1), P.f i = v)
    (hwC : w ∈ C) (hwout : w ∉ Set.range P.f) (hcard3 : 3 ≤ C.card)
    (hu : G.Adj u (P.f 0)) (hHP : ¬ HasHamPathFromNuCellA G C u)
    {r x : V} (hr : RotReachable P.reverse r) (hrx : G.Adj r x)
    (hx : x ∈ Set.range P.f) :
    x = P.f 0 ∨ RotReachable P.reverse x ∨
      ∃ y : V, RotReachable P.reverse y ∧ PConsecutive P.reverse x y := by
  have hx' : x ∈ Set.range P.reverse.f := by rw [range_reverse_f]; exact hx
  have hres := posa_closure_rot P.reverse hr hrx hx'
  rcases hres with h | h | h
  · rw [PathVec.reverse_last] at h
    exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-! ## 3. ¬ Ham bounds N(w) ∩ C: independence in the path order -/

/-- Combinatorial core: a subset I ⊆ Fin (n+1) with no two consecutive indices satisfies
2 * |I| ≤ n + 2. -/
lemma two_mul_card_le_of_no_consecutive {n : Nat} (I : Finset (Fin (n + 1)))
    (h : forall i : Fin n, ¬ (i.castSucc ∈ I ∧ i.succ ∈ I)) :
    2 * I.card ≤ n + 2 := by
  classical
  have hmap : forall i : Fin (n + 1), i.1 / 2 < (n + 2) / 2 := by
    intro i; have := i.2; omega
  let f : Fin (n + 1) → Fin ((n + 2) / 2) := fun i => ⟨i.1 / 2, hmap i⟩
  have himg : (I.image f).card = I.card := by
    refine Finset.card_image_of_injOn ?_
    intro a ha b hb hab
    have hval : a.1 / 2 = b.1 / 2 := congrArg Fin.val hab
    have ha2 := a.2; have hb2 := b.2
    by_contra hne
    have hne' : a.1 ≠ b.1 := fun h' => hne (Fin.ext h')
    have hstep : a.1 = b.1 + 1 ∨ b.1 = a.1 + 1 := by omega
    rcases hstep with hs | hs
    · have hbn : b.1 < n := by omega
      let b' : Fin n := ⟨b.1, hbn⟩
      have e1 : b'.castSucc = b := Fin.ext (by simp [b'])
      have e2 : b'.succ = a := Fin.ext (by simp [b', hs])
      exact h b' ⟨by rw [e1]; exact hb, by rw [e2]; exact ha⟩
    · have han : a.1 < n := by omega
      let a' : Fin n := ⟨a.1, han⟩
      have e1 : a'.castSucc = a := Fin.ext (by simp [a'])
      have e2 : a'.succ = b := Fin.ext (by simp [a', hs])
      exact h a' ⟨by rw [e1]; exact ha, by rw [e2]; exact hb⟩
  have hle : (I.image f).card ≤ (Finset.univ : Finset (Fin ((n + 2) / 2))).card :=
    Finset.card_le_univ _
  rw [Finset.card_univ, Fintype.card_fin] at hle
  rw [himg] at hle
  omega

/-- **¬ Ham bounds the neighbourhood of the missing vertex**: if P covers C \ {w}
(w ∈ C) starting at a neighbour of u, and C has no Hamilton path from a neighbour of
u, then 2 * |N(w) ∩ C| ≤ |C| (the neighbours of w are independent in the P order). -/
lemma missing_neighbor_card_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (u w : V) (P : PathVec G (C.card - 2))
    (hPcov : forall i : Fin ((C.card - 2) + 1), P.f i ∈ C)
    (hsurj : ∀ v ∈ C, v = w ∨ ∃ i : Fin ((C.card - 2) + 1), P.f i = v)
    (hwC : w ∈ C) (hwout : w ∉ Set.range P.f) (hcard3 : 3 ≤ C.card)
    (hu : G.Adj u (P.f 0)) (hHP : ¬ HasHamPathFromNuCellA G C u) :
    2 * (G.neighborFinset w ∩ C).card ≤ C.card := by
  classical
  let I : Finset (Fin ((C.card - 2) + 1)) :=
    Finset.univ.filter (fun i => G.Adj w (P.f i))
  have hIcard : I.card = (G.neighborFinset w ∩ C).card := by
    refine Finset.card_bij (fun i _ => P.f i) ?_ ?_ ?_
    · intro i hi
      refine Finset.mem_inter.mpr ⟨?_, hPcov i⟩
      exact (G.mem_neighborFinset w (P.f i)).mpr (Finset.mem_filter.mp hi).2
    · intro a _ b _ hab
      exact P.inj hab
    · intro v hv
      rw [Finset.mem_inter] at hv
      obtain ⟨hvN, hvC⟩ := hv
      have hvne : v ≠ w := by
        intro h
        rw [h] at hvN
        exact G.loopless.irrefl w ((G.mem_neighborFinset w w).mp hvN)
      rcases hsurj v hvC with h | ⟨i, hi⟩
      · exact absurd h hvne
      · refine ⟨i, ?_, hi⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ i, by rw [hi]; exact (G.mem_neighborFinset w v).mp hvN⟩
  have hind : forall i : Fin (C.card - 2), ¬ (i.castSucc ∈ I ∧ i.succ ∈ I) := by
    intro i hcon
    obtain ⟨h1, h2⟩ := hcon
    have h1' : G.Adj (P.f i.castSucc) w := (Finset.mem_filter.mp h1).2.symm
    have h2' : G.Adj w (P.f i.succ) := (Finset.mem_filter.mp h2).2
    exact missing_not_adj_consecutive G C u w P hPcov hsurj hwC hwout hu hHP i ⟨h1', h2'⟩
  have h2 := two_mul_card_le_of_no_consecutive (n := C.card - 2) I hind
  rw [hIcard] at h2
  omega

/-- In the residual context, |V| = |C1| + 2. -/
lemma card_V_eq_of_cellA (G : SimpleGraph V) [DecidableRel G.Adj] (u z : V)
    (C1 : Finset V) (hC1eq : C1 = (Finset.univ.erase u).erase z) (huz : G.Adj u z) :
    Fintype.card V = C1.card + 2 := by
  classical
  have huC1 : u ∉ C1 := by
    rw [hC1eq]; intro h
    exact (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  have hzC1 : z ∉ C1 := by
    rw [hC1eq]; intro h
    exact (Finset.mem_erase.mp h).1 rfl
  have huniv : Finset.univ = insert u (insert z C1) := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_insert, true_iff]
    by_cases hvu : v = u
    · exact Or.inl hvu
    · by_cases hvz : v = z
      · exact Or.inr (Or.inl hvz)
      · refine Or.inr (Or.inr ?_)
        rw [hC1eq, Finset.mem_erase, Finset.mem_erase]
        exact ⟨hvz, hvu, Finset.mem_univ v⟩
  have hcard : (Finset.univ : Finset V).card = (insert u (insert z C1)).card := by rw [huniv]
  rw [Finset.card_univ] at hcard
  rw [hcard, Finset.card_insert_of_notMem (by simp [huz.ne, huC1]),
    Finset.card_insert_of_notMem hzC1]

/-- **Corollary**: in the residual context (with |V| ≤ 11), a missing vertex w ∉ A
(u ≁ w) has degree ≤ 4. -/
lemma missing_deg_le_four_of_not_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    (u z : V) (C : Finset V) (hC1eq : C = (Finset.univ.erase u).erase z)
    (huz : G.Adj u z) (hdz1 : G.degree z = 1) (hn11 : Fintype.card V ≤ 11)
    (w : V) (hwC : w ∈ C) (P : PathVec G (C.card - 2))
    (hPcov : forall i : Fin ((C.card - 2) + 1), P.f i ∈ C)
    (hsurj : ∀ v ∈ C, v = w ∨ ∃ i : Fin ((C.card - 2) + 1), P.f i = v)
    (hwout : w ∉ Set.range P.f) (hcard3 : 3 ≤ C.card)
    (hu : G.Adj u (P.f 0)) (hHP : ¬ HasHamPathFromNuCellA G C u)
    (hwA : ¬ G.Adj u w) :
    G.degree w ≤ 4 := by
  classical
  have huC : u ∉ C := by
    rw [hC1eq]; intro h
    exact (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  have hzC : z ∉ C := by
    rw [hC1eq]; intro h
    exact (Finset.mem_erase.mp h).1 rfl
  -- N z = {u} from deg z = 1 and u ~ z
  have hNz : G.neighborFinset z = {u} := by
    have huN : u ∈ G.neighborFinset z := (G.mem_neighborFinset z u).mpr huz.symm
    have hsub : G.neighborFinset z ⊆ {u} := by
      intro v hv
      by_contra hvne
      have hvne' : v ≠ u := fun h => hvne (Finset.mem_singleton.mpr h)
      have h2 : 2 ≤ G.degree z := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.one_lt_card.mpr ⟨v, hv, u, huN, fun h => hvne' h⟩
      omega
    have hcardle : ({u} : Finset V).card ≤ (G.neighborFinset z).card := by
      rw [Finset.card_singleton, G.card_neighborFinset_eq_degree, hdz1]
    exact Finset.eq_of_subset_of_card_le hsub hcardle
  -- N(w) ⊆ C
  have hNw : G.neighborFinset w ⊆ C := by
    intro v hv
    by_cases hvu : v = u
    · exfalso
      have hwu : G.Adj w u := by rw [← hvu]; exact (G.mem_neighborFinset w v).mp hv
      exact hwA hwu.symm
    · by_cases hvz : v = z
      · exfalso
        rw [hvz] at hv
        have hzw : G.Adj z w := ((G.mem_neighborFinset w z).mp hv : G.Adj w z).symm
        have hwz : w ∈ G.neighborFinset z := (G.mem_neighborFinset z w).mpr hzw
        rw [hNz, Finset.mem_singleton] at hwz
        exact huC (hwz ▸ hwC)
      · rw [hC1eq, Finset.mem_erase, Finset.mem_erase]
        exact ⟨hvz, hvu, Finset.mem_univ v⟩
  have hdeg : G.degree w = (G.neighborFinset w ∩ C).card := by
    rw [← G.card_neighborFinset_eq_degree, Finset.inter_eq_left.mpr hNw]
  have hle := missing_neighbor_card_le G C u w P hPcov hsurj hwC hwout hcard3 hu hHP
  have hcardV := card_V_eq_of_cellA G u z C hC1eq huz
  omega

/-! ## 4. The two local steps, and the reduction of the residual -/

/-- Rule B (computed: covers 129/135 residual instances): a connected triple in C1 whose
neighbourhood union has ≥ 9 vertices. -/
def RuleB (G : SimpleGraph V) [DecidableRel G.Adj] (C1 : Finset V) : Prop :=
  ∃ x ∈ C1, ∃ y ∈ C1, ∃ w ∈ C1, G.Adj x y ∧ G.Adj y w ∧ x ≠ w ∧
    9 ≤ (G.neighborFinset x ∪ G.neighborFinset y ∪ G.neighborFinset w).card

/-- Rule C (computed: covers 133/135 residual instances): a {u, x, y} triple with
u ~ x ~ y whose neighbourhood union has ≥ 9 vertices. -/
def RuleC (G : SimpleGraph V) [DecidableRel G.Adj] (C1 : Finset V) (u : V) : Prop :=
  ∃ x ∈ C1, ∃ y ∈ C1, G.Adj u x ∧ G.Adj x y ∧
    9 ≤ (G.neighborFinset u ∪ G.neighborFinset x ∪ G.neighborFinset y).card

/-- **A covering path missing one vertex**: a path of C1 covering C1 \ {w}, starting at a
neighbour of u (i.e. the k = m - 1 case of the longest A-path classification). -/
def PathCoversMissing (G : SimpleGraph V) [DecidableRel G.Adj] (C1 : Finset V) (u w : V) :
    Prop :=
  ∃ P : PathVec G (C1.card - 2),
    (forall i : Fin ((C1.card - 2) + 1), P.f i ∈ C1) ∧
    (∀ v ∈ C1, v = w ∨ ∃ i : Fin ((C1.card - 2) + 1), P.f i = v) ∧
    G.Adj u (P.f 0)

/-- The residual hypotheses of PosaResidualMin (everything except the conclusion and
¬ HasHamPathFromNuCellA; witness-freeness is *not* included). -/
def ResidHyps (G : SimpleGraph V) [DecidableRel G.Adj] (z u : V) (C1 : Finset V) : Prop :=
  C1 = (Finset.univ.erase u).erase z ∧ G.Adj u z ∧ IsConnectedSet G C1 ∧
    G.degree z = 1 ∧ (forall v : V, v ≠ z → 3 ≤ G.degree v) ∧
    9 ≤ Fintype.card V ∧ Fintype.card V ≤ 11 ∧
    (forall v : V, G.degree v ≤ 5) ∧
    ((G.neighborFinset u ∩ C1).card = 2 ∨ (G.neighborFinset u ∩ C1).card = 3) ∧
    C1.card + 2 * (G.neighborFinset u ∩ C1).card ≤ 14

/-- **PosaResidualMin from the two rules B ∨ C** (both are conjuncts of the disjunction
of posaResidualMin_of_rules3). -/
theorem posaResidualMin_of_ruleBC (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    (h : forall (u : V) (C1 : Finset V), ResidHyps G z u C1 →
      ¬ HasHamPathFromNuCellA G C1 u → RuleB G C1 ∨ RuleC G C1 u) :
    PosaResidualMin G z := by
  refine posaResidualMin_of_rules3 G z ?_
  intro u C1 hC1eq huz hconn hdz1 hrest hn9 hn11 hHP hle5 hA23 h14
  rcases h u C1 ⟨hC1eq, huz, hconn, hdz1, hrest, hn9, hn11, hle5, hA23, h14⟩ hHP with hB | hC
  · exact Or.inr (Or.inl hB)
  · exact Or.inr (Or.inr hC)

/-- **Step 1 (the k = m - 1 case; verified on 128/128 residual instances)**: in a residual
context with ¬ HasHamPathFromNuCellA, a covering path missing one vertex forces RuleC. -/
def StepMissing (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) : Prop :=
  forall (u : V) (C1 : Finset V), ResidHyps G z u C1 →
    ¬ HasHamPathFromNuCellA G C1 u →
    (∃ w ∈ C1, PathCoversMissing G C1 u w) → RuleC G C1 u

/-- **Step 2 (the k ≤ m - 2 case; verified on 7/7 residual instances)**: in a residual
context with ¬ HasHamPathFromNuCellA, if no covering path misses a single vertex then
Rule B holds. -/
def StepLowPath (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) : Prop :=
  forall (u : V) (C1 : Finset V), ResidHyps G z u C1 →
    ¬ HasHamPathFromNuCellA G C1 u →
    (¬ ∃ w ∈ C1, PathCoversMissing G C1 u w) → RuleB G C1

/-- StepMissing ∧ StepLowPath gives the RuleB ∨ RuleC disjunction in every residual
context. -/
theorem ruleBC_of_steps (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    (h1 : StepMissing G z) (h2 : StepLowPath G z) :
    forall (u : V) (C1 : Finset V), ResidHyps G z u C1 →
      ¬ HasHamPathFromNuCellA G C1 u → RuleB G C1 ∨ RuleC G C1 u := by
  intro u C1 hres hHP
  by_cases hcov : ∃ w ∈ C1, PathCoversMissing G C1 u w
  · exact Or.inr (h1 u C1 hres hHP hcov)
  · exact Or.inl (h2 u C1 hres hHP hcov)

/-- **Reduction of the residual to the two local steps**:
StepMissing ∧ StepLowPath → PosaResidualMin. -/
theorem posaResidualMin_of_steps (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    (h1 : StepMissing G z) (h2 : StepLowPath G z) : PosaResidualMin G z :=
  posaResidualMin_of_ruleBC G z (ruleBC_of_steps G z h1 h2)

/-- BadResidual G z from the two local steps. -/
theorem badResidual_of_steps (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    (h1 : StepMissing G z) (h2 : StepLowPath G z) : BadResidual G z :=
  badResidual_of_posaResidualMin G z (posaResidualMin_of_steps G z h1 h2)

/-- **The hPosa slot of Theorem_S3_N9to13_Final.delZ_s3_9to13 from the two local steps.** -/
theorem hPosa_of_steps (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : forall v : V, v ≠ z → 3 ≤ G.degree v)
    (hdz : G.degree z < 3) (hn9 : 9 ≤ Fintype.card V) (hn13 : Fintype.card V ≤ 13)
    (hnot2 : ¬ IsTwoConnected G)
    (h1 : StepMissing G z) (h2 : StepLowPath G z) :
    forall (u : V) (C1 : Finset V), C1 = (Finset.univ.erase u).erase z →
      G.Adj u z → IsConnectedSet G C1 → G.degree z = 1 → Fintype.card V ≤ 11 →
      ¬ HasHamPathFromNuCellA G C1 u → (6 : ℝ) ≤ Ls G :=
  hPosa_of_posaResidualMin G hConn z hrest hdz hn9 hn13 hnot2
    (posaResidualMin_of_steps G z h1 h2)

/-- **s3 closure from the two local steps** (delZ_s3_9to13 with the hPosa slot
discharged from StepMissing ∧ StepLowPath). -/
theorem delZ_s3_9to13_of_steps [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : forall v : V, v ≠ z → 3 ≤ G.degree v)
    (hdz : G.degree z < 3) (hn9 : 9 ≤ Fintype.card V) (hn13 : Fintype.card V ≤ 13)
    (hnot2 : ¬ IsTwoConnected G)
    (h1 : StepMissing G z) (h2 : StepLowPath G z) :
    IsTraceable G ∨ (6 : ℝ) ≤ Ls G :=
  delZ_s3_9to13_of_posaResidualMin G hConn z hrest hdz hn9 hn13 hnot2
    (posaResidualMin_of_steps G z h1 h2)

end WOWII190
