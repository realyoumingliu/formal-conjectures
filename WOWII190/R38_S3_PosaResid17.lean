import WOWII190.R38_S3_PosaResid16

/-!
# R38_S3_PosaResid17.lean — s3 wrap-up (session 16)

Proves `SevenB_S` (the structural statement (S) of ROUND 18/19) **unconditionally**.

Main theorem: `sevenB_S (G : SimpleGraph V) [DecidableRel G.Adj] : SevenB_S G`.

0 sorry, 0 native_decide, no new axioms.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## 1. Degree-sum helpers -/

/-- `degC` splits when a vertex is inserted. -/
lemma degC_insert {G : SimpleGraph V} [DecidableRel G.Adj] {x₀ : V} {S : Finset V}
    (hx₀ : x₀ ∉ S) (x : V) :
    degC G (insert x₀ S) x = degC G S x + (if G.Adj x x₀ then 1 else 0) := by
  classical
  unfold degC
  by_cases h : G.Adj x x₀
  · rw [if_pos h]
    have hset : G.neighborFinset x ∩ insert x₀ S = insert x₀ (G.neighborFinset x ∩ S) := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨hzN, hz | hzS⟩
        · exact Or.inl hz
        · exact Or.inr ⟨hzN, hzS⟩
      · rintro (hz | ⟨hzN, hzS⟩)
        · refine ⟨?_, Or.inl hz⟩
          rw [hz]; exact (G.mem_neighborFinset x x₀).mpr h
        · exact ⟨hzN, Or.inr hzS⟩
    rw [hset, Finset.card_insert_of_notMem (by
      intro hmem; exact hx₀ (Finset.mem_inter.mp hmem).2)]
  · rw [if_neg h]
    have hset : G.neighborFinset x ∩ insert x₀ S = G.neighborFinset x ∩ S := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨hzN, hz | hzS⟩
        · rw [hz] at hzN
          exact absurd ((G.mem_neighborFinset x x₀).mp hzN) h
        · exact ⟨hzN, hzS⟩
      · rintro ⟨hzN, hzS⟩
        exact ⟨hzN, Or.inr hzS⟩
    rw [hset, add_zero]

/-- The degree sum of a graph on a finite set is even. -/
lemma even_sum_degC (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ S : Finset V, ∃ m : ℕ, ∑ x ∈ S, degC G S x = 2 * m := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert x₀ S' hx₀ ih =>
    obtain ⟨m, hm⟩ := ih
    have h1 : degC G (insert x₀ S') x₀ = ∑ x ∈ S', (if G.Adj x x₀ then 1 else 0) := by
      rw [degC_insert (G := G) (x₀ := x₀) (S := S') hx₀ x₀,
        if_neg (G.loopless.irrefl x₀), add_zero, degC_eq_sum]
      exact Finset.sum_congr rfl (fun x _ => by simp only [SimpleGraph.adj_comm])
    refine ⟨m + ∑ x ∈ S', (if G.Adj x x₀ then 1 else 0), ?_⟩
    rw [Finset.sum_insert hx₀, h1,
      Finset.sum_congr rfl (fun x _ => degC_insert (G := G) hx₀ x),
      Finset.sum_add_distrib, hm]
    ring

/-- A vertex has at most `|B| - 1` neighbours inside `B`. -/
lemma degC_le_pred {G : SimpleGraph V} [DecidableRel G.Adj] {B : Finset V} {b : V}
    (hb : b ∈ B) : degC G B b ≤ B.card - 1 := by
  classical
  unfold degC
  have hsub : G.neighborFinset b ∩ B ⊆ B.erase b := by
    intro z hz
    obtain ⟨hzN, hzB⟩ := Finset.mem_inter.mp hz
    rw [Finset.mem_erase]
    refine ⟨fun hzb => ?_, hzB⟩
    rw [hzb] at hzN
    exact G.loopless.irrefl b ((G.mem_neighborFinset b b).mp hzN)
  calc (G.neighborFinset b ∩ B).card ≤ (B.erase b).card := Finset.card_le_card hsub
    _ = B.card - 1 := Finset.card_erase_of_mem hb

/-- A vertex of `B`-degree `|B| - 1` is adjacent to every other vertex of `B`. -/
lemma adj_all_of_degC_pred {G : SimpleGraph V} [DecidableRel G.Adj] {B : Finset V} {y : V}
    (hy : y ∈ B) (h : degC G B y = B.card - 1) :
    ∀ b ∈ B, b ≠ y → G.Adj y b := by
  classical
  have hsub : G.neighborFinset y ∩ B ⊆ B.erase y := by
    intro z hz
    obtain ⟨hzN, hzB⟩ := Finset.mem_inter.mp hz
    rw [Finset.mem_erase]
    refine ⟨fun hzy => ?_, hzB⟩
    rw [hzy] at hzN
    exact G.loopless.irrefl y ((G.mem_neighborFinset y y).mp hzN)
  have hcard : (B.erase y).card = B.card - 1 := Finset.card_erase_of_mem hy
  have h' : (G.neighborFinset y ∩ B).card = B.card - 1 := h
  have heq : G.neighborFinset y ∩ B = B.erase y :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq (by rw [h', hcard]))
  intro b hb hby
  have hmem : b ∈ G.neighborFinset y ∩ B := by
    rw [heq]; exact Finset.mem_erase.mpr ⟨hby, hb⟩
  exact (G.mem_neighborFinset y b).mp (Finset.mem_inter.mp hmem).1

/-- Positive `degC` gives an adjacent vertex in the set. -/
lemma exists_adj_of_degC_pos {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {x : V}
    (h : 0 < degC G S x) : ∃ y ∈ S, G.Adj x y := by
  classical
  unfold degC at h
  obtain ⟨y, hy⟩ := Finset.card_pos.mp h
  obtain ⟨hyN, hyS⟩ := Finset.mem_inter.mp hy
  exact ⟨y, hyS, (G.mem_neighborFinset x y).mp hyN⟩

/-- `degC = 0` iff there is no adjacency into the set. -/
lemma degC_eq_zero_iff {G : SimpleGraph V} [DecidableRel G.Adj] (S : Finset V) (x : V) :
    degC G S x = 0 ↔ ∀ y ∈ S, ¬ G.Adj x y := by
  classical
  unfold degC
  constructor
  · intro h y hy hadj
    have hmem : y ∈ G.neighborFinset x ∩ S :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x y).mpr hadj, hy⟩
    rw [Finset.card_eq_zero] at h
    rw [h] at hmem
    exact Finset.notMem_empty y hmem
  · intro h
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro y hy
    obtain ⟨hyN, hyS⟩ := Finset.mem_inter.mp hy
    exact h y hyS ((G.mem_neighborFinset x y).mp hyN)

/-! ## 2. Connectivity of a 6-set of min degree 2 and degree sum ≥ 14 -/

/-- A 6-element vertex set with `min degC ≥ 2` and `∑ degC ≥ 14` is connected. -/
lemma isConnectedSet_of_min2_sum {G : SimpleGraph V} [DecidableRel G.Adj] {K : Finset V}
    (hcard : K.card = 6) (hmin : ∀ z ∈ K, 2 ≤ degC G K z)
    (hsum : 14 ≤ ∑ z ∈ K, degC G K z) : IsConnectedSet G K := by
  classical
  refine ⟨Finset.card_pos.mp (by omega), ?_⟩
  intro u hu v hv
  by_contra hnot
  let U : Finset V := K.filter (fun w => ReachIn G K u w)
  let W : Finset V := K.filter (fun w => ¬ ReachIn G K u w)
  have huU : u ∈ U := Finset.mem_filter.mpr ⟨hu, reachIn_refl hu⟩
  have hvW : v ∈ W := Finset.mem_filter.mpr ⟨hv, hnot⟩
  have hUW : U ∪ W = K := by
    ext z
    simp only [U, W, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hz
      by_cases h : ReachIn G K u z
      · exact Or.inl ⟨hz, h⟩
      · exact Or.inr ⟨hz, h⟩
  have hdisj : Disjoint U W := by
    rw [Finset.disjoint_left]
    intro z hzU hzW
    exact (Finset.mem_filter.mp hzW).2 (Finset.mem_filter.mp hzU).2
  have hcardUW : U.card + W.card = 6 := by
    rw [← Finset.card_union_of_disjoint hdisj, hUW, hcard]
  -- closure of U
  have hUcl : ∀ x ∈ U, ∀ z ∈ K, G.Adj x z → z ∈ U := by
    intro x hxU z hzK hxz
    have hxK : x ∈ K := (Finset.mem_filter.mp hxU).1
    have hxR : ReachIn G K u x := (Finset.mem_filter.mp hxU).2
    have hxz' : ReachIn G K x z := by
      refine ⟨SimpleGraph.Walk.cons hxz SimpleGraph.Walk.nil, ?_⟩
      intro w hw
      rw [SimpleGraph.Walk.support_cons] at hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact hxK
      · rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw'
        rw [hw']; exact hzK
    exact Finset.mem_filter.mpr ⟨hzK, reachIn_trans hxR hxz'⟩
  -- closure of W
  have hWcl : ∀ x ∈ W, ∀ z ∈ K, G.Adj x z → z ∈ W := by
    intro x hxW z hzK hxz
    have hxnR : ¬ ReachIn G K u x := (Finset.mem_filter.mp hxW).2
    have hxK : x ∈ K := (Finset.mem_filter.mp hxW).1
    refine Finset.mem_filter.mpr ⟨hzK, ?_⟩
    intro hzR
    apply hxnR
    have hzx : ReachIn G K z x := by
      refine ⟨SimpleGraph.Walk.cons hxz.symm SimpleGraph.Walk.nil, ?_⟩
      intro w hw
      rw [SimpleGraph.Walk.support_cons] at hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact hzK
      · rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw'
        rw [hw']; exact hxK
    exact reachIn_trans hzR hzx
  -- degree bound for points of U
  have hUle : ∀ x ∈ U, degC G K x ≤ U.card - 1 := by
    intro x hxU
    have hsub : G.neighborFinset x ∩ K ⊆ U.erase x := by
      intro z hz
      obtain ⟨hzN, hzK⟩ := Finset.mem_inter.mp hz
      have hadj : G.Adj x z := (G.mem_neighborFinset x z).mp hzN
      have hzU : z ∈ U := hUcl x hxU z hzK hadj
      exact Finset.mem_erase.mpr ⟨fun hzx => G.loopless.irrefl x (hzx ▸ hadj), hzU⟩
    calc degC G K x = (G.neighborFinset x ∩ K).card := rfl
      _ ≤ (U.erase x).card := Finset.card_le_card hsub
      _ = U.card - 1 := Finset.card_erase_of_mem hxU
  have hWle : ∀ x ∈ W, degC G K x ≤ W.card - 1 := by
    intro x hxW
    have hsub : G.neighborFinset x ∩ K ⊆ W.erase x := by
      intro z hz
      obtain ⟨hzN, hzK⟩ := Finset.mem_inter.mp hz
      have hadj : G.Adj x z := (G.mem_neighborFinset x z).mp hzN
      have hzW : z ∈ W := hWcl x hxW z hzK hadj
      exact Finset.mem_erase.mpr ⟨fun hzx => G.loopless.irrefl x (hzx ▸ hadj), hzW⟩
    calc degC G K x = (G.neighborFinset x ∩ K).card := rfl
      _ ≤ (W.erase x).card := Finset.card_le_card hsub
      _ = W.card - 1 := Finset.card_erase_of_mem hxW
  have hUge : 3 ≤ U.card := by
    have := hmin u hu
    have := hUle u huU
    omega
  have hWge : 3 ≤ W.card := by
    have := hmin v hv
    have := hWle v hvW
    omega
  have hUc : U.card = 3 := by omega
  have hWc : W.card = 3 := by omega
  have hdegU : ∀ x ∈ U, degC G K x = 2 := by
    intro x hxU
    have h1 : 2 ≤ degC G K x := hmin x (Finset.mem_filter.mp hxU).1
    have h2 := hUle x hxU
    omega
  have hdegW : ∀ x ∈ W, degC G K x = 2 := by
    intro x hxW
    have h1 : 2 ≤ degC G K x := hmin x (Finset.mem_filter.mp hxW).1
    have h2 := hWle x hxW
    omega
  have hsumUW : ∑ z ∈ K, degC G K z = ∑ z ∈ U, degC G K z + ∑ z ∈ W, degC G K z := by
    rw [← Finset.sum_union hdisj, hUW]
  have hsumU : ∑ z ∈ U, degC G K z = U.card * 2 :=
    Finset.sum_const_nat (fun z hz => hdegU z hz)
  have hsumW : ∑ z ∈ W, degC G K z = W.card * 2 :=
    Finset.sum_const_nat (fun z hz => hdegW z hz)
  omega

/-! ## 3. The two exclusion lemmas for the `B`-degree sum -/

/-- `B` cannot be a `K₄`: a vertex of `B`-degree 3 admits no `A`-neighbour under ND. -/
private lemma eB2_ne_twelve {G : SimpleGraph V} [DecidableRel G.Adj]
    (C1 A : Finset V) (hAsub : A ⊆ C1) (hB4 : (C1 \ A).card = 4)
    (hnd : ∀ x ∈ A, ∀ y ∈ C1, G.Adj x y →
      ∃ b ∈ C1, b ∉ A ∧ ¬ G.Adj x b ∧ ¬ G.Adj y b)
    (hex : ∃ x ∈ A, ∃ y ∈ C1 \ A, G.Adj x y) :
    ∑ b ∈ C1 \ A, degC G (C1 \ A) b ≠ 12 := by
  classical
  intro h12
  set B : Finset V := C1 \ A with hBdef
  have hBsub : B ⊆ C1 := by
    intro x hx; rw [hBdef] at hx; exact (Finset.mem_sdiff.mp hx).1
  have hle3 : ∀ b ∈ B, degC G B b ≤ 3 := by
    intro b hb
    have h := degC_le_pred (G := G) (B := B) hb
    rw [hB4] at h; exact h
  have hall : ∀ b ∈ B, degC G B b = 3 := by
    intro b hb
    have hsplit : degC G B b + ∑ y ∈ B.erase b, degC G B y = 12 := by
      have h := Finset.add_sum_erase B (fun y => degC G B y) hb
      rw [h]; exact h12
    have hrest : ∑ y ∈ B.erase b, degC G B y ≤ 9 := by
      have h1 : ∑ y ∈ B.erase b, degC G B y ≤ ∑ y ∈ B.erase b, (3 : ℕ) :=
        Finset.sum_le_sum (fun y hy => hle3 y (Finset.mem_of_mem_erase hy))
      have h2 : ∑ y ∈ B.erase b, (3 : ℕ) = 9 := by
        rw [Finset.sum_const_nat (fun y _ => rfl), Finset.card_erase_of_mem hb, hB4]
      omega
    have h3 := hle3 b hb
    omega
  obtain ⟨x, hxA, y, hyB, hxy⟩ := hex
  obtain ⟨b', hb'C, hb'A, hxb', hyb'⟩ := hnd x hxA y (hBsub hyB) hxy
  have hb'B : b' ∈ B := by rw [hBdef]; exact Finset.mem_sdiff.mpr ⟨hb'C, hb'A⟩
  have hadj := adj_all_of_degC_pred (G := G) (B := B) hyB (by rw [hall y hyB, hB4])
  have hb'y : b' = y := by
    by_contra hne
    exact hyb' (hadj b' hb'B hne)
  rw [hb'y] at hxb'
  exact hxb' hxy

/-- Filter description of `degC`. -/
private lemma degC_eq_filter_card {G : SimpleGraph V} [DecidableRel G.Adj]
    (A : Finset V) (b : V) :
    degC G A b = (A.filter (fun x => G.Adj b x)).card := by
  rw [degC]
  congr 1
  ext x
  simp only [Finset.mem_inter, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨h2, h1⟩

/-- `∑_{b ∈ B} degC G B b = 10` is impossible (given `E(A,B) ≥ 4`). -/
private lemma eB2_ne_ten {G : SimpleGraph V} [DecidableRel G.Adj]
    (C1 A : Finset V) (hAsub : A ⊆ C1) (hA3 : A.card = 3)
    (hB4 : (C1 \ A).card = 4)
    (hd3B : ∀ b ∈ C1, b ∉ A → 3 ≤ degC G C1 b)
    (hnd : ∀ x ∈ A, ∀ y ∈ C1, G.Adj x y →
      ∃ b ∈ C1, b ∉ A ∧ ¬ G.Adj x b ∧ ¬ G.Adj y b)
    (hEAB : 4 ≤ ∑ b ∈ C1 \ A, degC G A b) :
    ∑ b ∈ C1 \ A, degC G (C1 \ A) b ≠ 10 := by
  classical
  intro h10
  set B : Finset V := C1 \ A with hBdef
  have hBsub : B ⊆ C1 := by
    intro x hx; rw [hBdef] at hx; exact (Finset.mem_sdiff.mp hx).1
  have hle3 : ∀ b ∈ B, degC G B b ≤ 3 := by
    intro b hb
    have h := degC_le_pred (G := G) (B := B) hb
    rw [hB4] at h; exact h
  -- Step 1: a vertex of `B`-degree 3 exists
  have hex3 : ∃ y ∈ B, degC G B y = 3 := by
    by_contra hcon
    push_neg at hcon
    have hle2 : ∀ y ∈ B, degC G B y ≤ 2 := by
      intro y hy
      have h1 := hle3 y hy
      have h2 := hcon y hy
      omega
    have hsumle : ∑ y ∈ B, degC G B y ≤ ∑ y ∈ B, (2 : ℕ) := Finset.sum_le_sum hle2
    have h2 : ∑ y ∈ B, (2 : ℕ) = 8 := by
      rw [Finset.sum_const_nat (fun y _ => rfl), hB4]
    omega
  -- Step 2: no `A`-neighbour at a `B`-vertex of `B`-degree 3
  have hnoA : ∀ y ∈ B, degC G B y = 3 → ∀ x ∈ A, ¬ G.Adj x y := by
    intro y hyB hy3 x hxA hxy
    obtain ⟨b', hb'C, hb'A, hxb', hyb'⟩ := hnd x hxA y (hBsub hyB) hxy
    have hb'B : b' ∈ B := by rw [hBdef]; exact Finset.mem_sdiff.mpr ⟨hb'C, hb'A⟩
    have hadj := adj_all_of_degC_pred (G := G) (B := B) hyB (by rw [hy3, hB4])
    have hb'y : b' = y := by
      by_contra hne
      exact hyb' (hadj b' hb'B hne)
    rw [hb'y] at hxb'
    exact hxb' hxy
  -- Step 3: split `B` into `S` (`B`-degree 3) and `T` (`B`-degree ≤ 2)
  set S : Finset V := B.filter (fun y => degC G B y = 3) with hSdef
  set T : Finset V := B.filter (fun y => ¬ (degC G B y = 3)) with hTdef
  have hSsub : S ⊆ B := Finset.filter_subset _ _
  have hTsub : T ⊆ B := Finset.filter_subset _ _
  have hcardST : S.card + T.card = 4 := by
    have h := Finset.card_filter_add_card_filter_not (s := B)
      (p := fun y => degC G B y = 3)
    rw [← hSdef, ← hTdef, hB4] at h
    omega
  have hsumST : ∑ y ∈ S, degC G B y + ∑ y ∈ T, degC G B y = 10 := by
    have h := Finset.sum_filter_add_sum_filter_not (s := B)
      (p := fun y => degC G B y = 3) (f := fun y => degC G B y)
    rw [← hSdef, ← hTdef] at h
    rw [h]; exact h10
  have hSsum : ∑ y ∈ S, degC G B y = S.card * 3 :=
    Finset.sum_const_nat (fun y hy => (Finset.mem_filter.mp hy).2)
  have hTle2 : ∀ y ∈ T, degC G B y ≤ 2 := by
    intro y hy
    have hyB : y ∈ B := hTsub hy
    have h1 := hle3 y hyB
    have hne : ¬ (degC G B y = 3) := (Finset.mem_filter.mp hy).2
    omega
  have hTsum : ∑ y ∈ T, degC G B y ≤ T.card * 2 := by
    have h1 : ∑ y ∈ T, degC G B y ≤ ∑ y ∈ T, (2 : ℕ) := Finset.sum_le_sum hTle2
    have h2 : ∑ y ∈ T, (2 : ℕ) = T.card * 2 := Finset.sum_const_nat (fun y _ => rfl)
    omega
  have hSle4 : S.card ≤ 4 := by rw [← hB4]; exact Finset.card_le_card hSsub
  have hSge2 : 2 ≤ S.card := by omega
  -- Step 4: `p ∈ T` has `degC G B p ≥ S.card`
  have hTge : ∀ p ∈ T, S.card ≤ degC G B p := by
    intro p hp
    have hpB : p ∈ B := hTsub hp
    have hpS : p ∉ S := by
      intro hmem
      exact (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hmem).2
    have hsub : S ⊆ G.neighborFinset p ∩ B := by
      intro y hy
      have hyB : y ∈ B := hSsub hy
      have hy3 : degC G B y = 3 := (Finset.mem_filter.mp hy).2
      have hyp : p ≠ y := fun h => hpS (h ▸ hy)
      have hadj := adj_all_of_degC_pred (G := G) (B := B) hyB (by rw [hy3, hB4]) p hpB hyp
      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset p y).mpr hadj.symm, hyB⟩
    calc S.card ≤ (G.neighborFinset p ∩ B).card := Finset.card_le_card hsub
      _ = degC G B p := rfl
  -- Step 5: `S.card = 2`
  have hSc2 : S.card = 2 := by
    rcases (show S.card = 2 ∨ S.card = 3 ∨ S.card = 4 by omega) with h2 | h3 | h4
    · exact h2
    · exfalso
      have hTc : T.card = 1 := by omega
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hTc
      have hpT : p ∈ T := by rw [hp]; simp
      have h1 := hTge p hpT
      have h2' := hTle2 p hpT
      omega
    · exfalso
      have hTc : T.card = 0 := by omega
      have hEmpty : T = ∅ := Finset.card_eq_zero.mp hTc
      rw [hEmpty] at hsumST
      rw [hSsum, h4] at hsumST
      simp at hsumST
  -- Step 6: `T = {p, q}`; `p, q` non-adjacent with disjoint `A`-neighbourhoods
  have hTc2 : T.card = 2 := by omega
  obtain ⟨p, q, hpq, hTeq⟩ := Finset.card_eq_two.mp hTc2
  have hpT : p ∈ T := by rw [hTeq]; simp
  have hqT : q ∈ T := by rw [hTeq]; simp
  have hpB : p ∈ B := hTsub hpT
  have hqB : q ∈ B := hTsub hqT
  have hpS : p ∉ S := fun h => (Finset.mem_filter.mp hpT).2 (Finset.mem_filter.mp h).2
  have hqS : q ∉ S := fun h => (Finset.mem_filter.mp hqT).2 (Finset.mem_filter.mp h).2
  have hdegp : degC G B p = 2 := by
    have h1 := hTge p hpT
    have h2 := hTle2 p hpT
    omega
  have hNp : G.neighborFinset p ∩ B = S := by
    have hsub : S ⊆ G.neighborFinset p ∩ B := by
      intro y hy
      have hyB : y ∈ B := hSsub hy
      have hy3 : degC G B y = 3 := (Finset.mem_filter.mp hy).2
      have hyp : p ≠ y := fun h => hpS (h ▸ hy)
      have hadj := adj_all_of_degC_pred (G := G) (B := B) hyB (by rw [hy3, hB4]) p hpB hyp
      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset p y).mpr hadj.symm, hyB⟩
    have hcardt : (G.neighborFinset p ∩ B).card = 2 := hdegp
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcardt, hSc2])).symm
  have hnotpq : ¬ G.Adj p q := by
    intro h
    have hqmem : q ∈ G.neighborFinset p ∩ B :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset p q).mpr h, hqB⟩
    rw [hNp] at hqmem
    exact hqS hqmem
  have hnoNq : ∀ x ∈ A, G.Adj x p → ¬ G.Adj x q := by
    intro x hxA hxp hxq
    obtain ⟨b', hb'C, hb'A, hxb', hpb'⟩ := hnd x hxA p (hBsub hpB) hxp
    have hb'B : b' ∈ B := by rw [hBdef]; exact Finset.mem_sdiff.mpr ⟨hb'C, hb'A⟩
    have hb'notS : b' ∉ S := by
      intro hb'S
      have hb'3 : degC G B b' = 3 := (Finset.mem_filter.mp hb'S).2
      have hb'p : p ≠ b' := fun h => hpS (h ▸ hb'S)
      have hadj := adj_all_of_degC_pred (G := G) (B := B) hb'B (by rw [hb'3, hB4]) p hpB hb'p
      exact hpb' hadj.symm
    have hb'T : b' ∈ T := by
      refine Finset.mem_filter.mpr ⟨hb'B, ?_⟩
      intro h3
      exact hb'notS (Finset.mem_filter.mpr ⟨hb'B, h3⟩)
    rw [hTeq] at hb'T
    rcases Finset.mem_insert.mp hb'T with h | h
    · rw [h] at hxb'; exact hxb' hxp
    · rw [Finset.mem_singleton.mp h] at hxb'; exact hxb' hxq
  -- Step 7: contradiction with `E(A,B) ≥ 4`
  have hfiltdisj : Disjoint (A.filter (fun x => G.Adj p x)) (A.filter (fun x => G.Adj q x)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact hnoNq x (Finset.mem_filter.mp hx1).1 (Finset.mem_filter.mp hx1).2.symm
      (Finset.mem_filter.mp hx2).2.symm
  have hsubA : (A.filter (fun x => G.Adj p x)) ∪ (A.filter (fun x => G.Adj q x)) ⊆ A :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hcardle := Finset.card_le_card hsubA
  rw [Finset.card_union_of_disjoint hfiltdisj, hA3] at hcardle
  have hp' : degC G A p = (A.filter (fun x => G.Adj p x)).card := degC_eq_filter_card A p
  have hq' : degC G A q = (A.filter (fun x => G.Adj q x)).card := degC_eq_filter_card A q
  have hdecomp : ∑ b ∈ B, degC G A b = degC G A p + degC G A q := by
    have h1 := Finset.sum_filter_add_sum_filter_not (s := B)
      (p := fun y => degC G B y = 3) (f := fun y => degC G A y)
    rw [← hSdef, ← hTdef] at h1
    rw [← h1]
    have hS0 : ∑ y ∈ S, degC G A y = 0 :=
      Finset.sum_eq_zero (fun y hy =>
        (degC_eq_zero_iff A y).mpr
          (fun x hx h => hnoA y (hSsub hy) (Finset.mem_filter.mp hy).2 x hx h.symm))
    rw [hS0, zero_add, hTeq, Finset.sum_insert (by simp [hpq]), Finset.sum_singleton]
  omega

/-! ## 4. The candidate packaging -/

/-- Degree sum of `C1` after erasing `a`. -/
private lemma sum_erase_degC (G : SimpleGraph V) [DecidableRel G.Adj]
    (C1 : Finset V) {a : V} (ha : a ∈ C1) :
    ∑ z ∈ C1, degC G C1 z =
      degC G C1 a + ∑ z ∈ C1.erase a, degC G (C1.erase a) z + degC G C1 a := by
  classical
  have hC1 : C1 = insert a (C1.erase a) := (Finset.insert_erase ha).symm
  have h1 : ∑ z ∈ C1, degC G C1 z = degC G C1 a + ∑ z ∈ C1.erase a, degC G C1 z := by
    have h := Finset.sum_insert (s := C1.erase a) (f := fun z => degC G C1 z)
      (Finset.notMem_erase a C1)
    rw [← hC1] at h
    exact h
  have h2 : ∑ z ∈ C1.erase a, degC G C1 z =
      ∑ z ∈ C1.erase a, degC G (C1.erase a) z + degC G C1 a := by
    have hstep : ∀ z ∈ C1.erase a, degC G C1 z =
        degC G (C1.erase a) z + (if G.Adj z a then 1 else 0) := by
      intro z hz
      by_cases h : G.Adj z a
      · rw [if_pos h]
        have hsub := degC_erase_eq_sub (C1 := C1) (a := a) (z := z) (G := G) ha h
        have hmem : a ∈ G.neighborFinset z ∩ C1 :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z a).mpr h, ha⟩
        have hpos : 0 < degC G C1 z := Finset.card_pos.mpr ⟨a, hmem⟩
        omega
      · rw [if_neg h]
        rw [degC_erase_eq (C1 := C1) (a := a) (z := z) (G := G) h]
        omega
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    congr 1
    have hdeg : degC G (C1.erase a) a = degC G C1 a :=
      degC_erase_eq (C1 := C1) (a := a) (z := a) (G := G) (fun h => G.loopless.irrefl a h)
    rw [← hdeg, degC_eq_sum]
    exact Finset.sum_congr rfl (fun z _ => by simp only [SimpleGraph.adj_comm])
  rw [h1, h2]
  ring

/-- `∑_{C1} degC ≥ 18` in the `(S)` setting. -/
private lemma sum_C1_ge {G : SimpleGraph V} [DecidableRel G.Adj]
    (C1 A : Finset V) (hAsub : A ⊆ C1) (hA3 : A.card = 3)
    (hd2A : ∀ a ∈ A, degC G C1 a = 2)
    (hd3B : ∀ b ∈ C1, b ∉ A → 3 ≤ degC G C1 b) (hB4 : (C1 \ A).card = 4) :
    18 ≤ ∑ z ∈ C1, degC G C1 z := by
  classical
  have hunion : A ∪ (C1 \ A) = C1 := Finset.union_sdiff_of_subset hAsub
  have hdisj : Disjoint A (C1 \ A) := Finset.disjoint_sdiff
  have h1 : ∑ a ∈ A, degC G C1 a = 6 := by
    rw [Finset.sum_const_nat (fun a ha => hd2A a ha), hA3]
  have h2 : 12 ≤ ∑ b ∈ C1 \ A, degC G C1 b := by
    have h := Finset.sum_le_sum (s := C1 \ A) (f := fun _ => (3 : ℕ))
      (g := fun b => degC G C1 b)
      (fun b hb => hd3B b (Finset.mem_sdiff.mp hb).1 (Finset.mem_sdiff.mp hb).2)
    have h3 : ∑ b ∈ C1 \ A, (3 : ℕ) = (C1 \ A).card * 3 :=
      Finset.sum_const_nat (fun y _ => rfl)
    rw [h3, hB4] at h
    omega
  have hsplit : ∑ z ∈ C1, degC G C1 z =
      ∑ a ∈ A, degC G C1 a + ∑ b ∈ C1 \ A, degC G C1 b := by
    have h := Finset.sum_union hdisj (f := fun z => degC G C1 z)
    rw [hunion] at h
    exact h
  omega

/-- The degree-2 points of `C1.erase a` (for `a ∈ A` isolated in `A`) lie in
`(A \ {a}) ∪ (N(a) ∩ C1)`. -/
private lemma deg2_erase_subset {G : SimpleGraph V} [DecidableRel G.Adj]
    (C1 A : Finset V) (hAsub : A ⊆ C1)
    (hd2A : ∀ a ∈ A, degC G C1 a = 2)
    (hd3B : ∀ b ∈ C1, b ∉ A → 3 ≤ degC G C1 b)
    (a : V) (haA : a ∈ A)
    (hisoa : ∀ w ∈ A, w ≠ a → ¬ G.Adj a w) :
    (Finset.univ.filter (fun z : V => z ∈ C1.erase a ∧ degC G (C1.erase a) z = 2)) ⊆
      (A.erase a) ∪ (G.neighborFinset a ∩ C1) := by
  classical
  have haC : a ∈ C1 := hAsub haA
  intro z hz
  obtain ⟨-, hzK, hz2⟩ := Finset.mem_filter.mp hz
  obtain ⟨hza, hzC⟩ := Finset.mem_erase.mp hzK
  by_cases hzA : z ∈ A
  · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hza, hzA⟩)
  · apply Finset.mem_union_right
    have h3 : 3 ≤ degC G C1 z := hd3B z hzC hzA
    have hstr : degC G C1 z = degC G (C1.erase a) z + (if G.Adj z a then 1 else 0) := by
      by_cases h : G.Adj z a
      · rw [if_pos h]
        have hsub := degC_erase_eq_sub (C1 := C1) (a := a) (z := z) (G := G) haC h
        have hmem : a ∈ G.neighborFinset z ∩ C1 :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z a).mpr h, haC⟩
        have hpos : 0 < degC G C1 z := Finset.card_pos.mpr ⟨a, hmem⟩
        omega
      · rw [if_neg h]
        rw [degC_erase_eq (C1 := C1) (a := a) (z := z) (G := G) h]
        omega
    have hadj : G.Adj z a := by
      by_contra hna
      rw [if_neg hna] at hstr
      omega
    exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a z).mpr hadj.symm, hzC⟩

/-- The candidate package: an isolated `a ∈ A` with a degree-3 `C1`-neighbour gives the full
conclusion of `(S)` once the `card = 4` edge condition is supplied. -/
private lemma goodA_of_data {G : SimpleGraph V} [DecidableRel G.Adj]
    (C1 A : Finset V) (hcard7 : C1.card = 7) (hconn : IsConnectedSet G C1)
    (hAsub : A ⊆ C1) (hA3 : A.card = 3)
    (hd2A : ∀ a ∈ A, degC G C1 a = 2)
    (hd3B : ∀ b ∈ C1, b ∉ A → 3 ≤ degC G C1 b)
    (hB4 : (C1 \ A).card = 4)
    (a : V) (haA : a ∈ A)
    (hisoa : ∀ w ∈ A, w ≠ a → ¬ G.Adj a w)
    (ht : ∃ x ∈ C1.erase a, G.Adj a x ∧ degC G C1 x = 3)
    (hedge : (Finset.univ.filter (fun z : V => z ∈ C1.erase a ∧
          degC G (C1.erase a) z = 2)).card = 4 →
        ∃ z1 z2, z1 ∈ C1.erase a ∧ z2 ∈ C1.erase a ∧
          degC G (C1.erase a) z1 = 2 ∧ degC G (C1.erase a) z2 = 2 ∧ G.Adj z1 z2) :
    (∀ w ∈ C1, w ≠ a → G.Adj a w → w ∈ C1 \ A) ∧
      IsConnectedSet G (C1.erase a) ∧
      (∃ x ∈ C1.erase a, G.Adj a x ∧ degC G C1 x = 3) ∧
      (Finset.univ.filter (fun z : V => z ∈ C1.erase a ∧
          degC G (C1.erase a) z = 2)).card ≤ 4 ∧
      ((Finset.univ.filter (fun z : V => z ∈ C1.erase a ∧
          degC G (C1.erase a) z = 2)).card = 4 →
        ∃ z1 z2, z1 ∈ C1.erase a ∧ z2 ∈ C1.erase a ∧
          degC G (C1.erase a) z1 = 2 ∧ degC G (C1.erase a) z2 = 2 ∧ G.Adj z1 z2) := by
  classical
  have haC : a ∈ C1 := hAsub haA
  -- (i)
  have h_i : ∀ w ∈ C1, w ≠ a → G.Adj a w → w ∈ C1 \ A := by
    intro w hwC hwa hadj
    exact Finset.mem_sdiff.mpr ⟨hwC, fun hwA => hisoa w hwA hwa hadj⟩
  -- (ii): `C1.erase a` is connected
  have hKcard : (C1.erase a).card = 6 := by
    rw [Finset.card_erase_of_mem haC, hcard7]
  have hmin : ∀ z ∈ C1.erase a, 2 ≤ degC G (C1.erase a) z := by
    intro z hz
    obtain ⟨hza, hzC⟩ := Finset.mem_erase.mp hz
    by_cases hzA : z ∈ A
    · have hna : ¬ G.Adj z a := fun h => hisoa z hzA hza h.symm
      rw [degC_erase_eq (C1 := C1) (a := a) (z := z) (G := G) hna]
      rw [hd2A z hzA]
    · by_cases h : G.Adj z a
      · rw [degC_erase_eq_sub (C1 := C1) (a := a) (z := z) (G := G) haC h]
        have := hd3B z hzC hzA
        omega
      · rw [degC_erase_eq (C1 := C1) (a := a) (z := z) (G := G) h]
        have := hd3B z hzC hzA
        omega
  have hsumK : 14 ≤ ∑ z ∈ C1.erase a, degC G (C1.erase a) z := by
    have hge := sum_C1_ge (G := G) C1 A hAsub hA3 hd2A hd3B hB4
    have hse := sum_erase_degC G C1 haC
    have ha2 : degC G C1 a = 2 := hd2A a haA
    omega
  have h_ii : IsConnectedSet G (C1.erase a) :=
    isConnectedSet_of_min2_sum hKcard hmin hsumK
  -- (iv)
  have hsub := deg2_erase_subset (G := G) C1 A hAsub hd2A hd3B a haA hisoa
  have hcardAe : (A.erase a).card = 2 := by
    rw [Finset.card_erase_of_mem haA, hA3]
  have hcardN : (G.neighborFinset a ∩ C1).card = 2 := hd2A a haA
  have hcardU : ((A.erase a) ∪ (G.neighborFinset a ∩ C1)).card ≤ 4 := by
    have h := Finset.card_union_le (A.erase a) (G.neighborFinset a ∩ C1)
    omega
  have hDle : (Finset.univ.filter (fun z : V => z ∈ C1.erase a ∧
      degC G (C1.erase a) z = 2)).card ≤ 4 :=
    le_trans (Finset.card_le_card hsub) hcardU
  exact ⟨h_i, h_ii, ht, hDle, hedge⟩

/-- If `C1.erase a` has four degree-2 points and there is an edge inside
`(A \ {a}) ∪ (N(a) ∩ C1)`, the `card = 4` edge condition holds. -/
private lemma hedge_of_union_edge {G : SimpleGraph V} [DecidableRel G.Adj]
    (C1 A : Finset V) (hcard7 : C1.card = 7)
    (hAsub : A ⊆ C1) (hA3 : A.card = 3)
    (hd2A : ∀ a ∈ A, degC G C1 a = 2)
    (hd3B : ∀ b ∈ C1, b ∉ A → 3 ≤ degC G C1 b)
    (a : V) (haA : a ∈ A)
    (hisoa : ∀ w ∈ A, w ≠ a → ¬ G.Adj a w)
    (hedge : ∃ u v, u ∈ (A.erase a) ∪ (G.neighborFinset a ∩ C1) ∧
        v ∈ (A.erase a) ∪ (G.neighborFinset a ∩ C1) ∧ G.Adj u v)
    (hcardD : (Finset.univ.filter (fun z : V => z ∈ C1.erase a ∧
          degC G (C1.erase a) z = 2)).card = 4) :
    ∃ z1 z2, z1 ∈ C1.erase a ∧ z2 ∈ C1.erase a ∧
      degC G (C1.erase a) z1 = 2 ∧ degC G (C1.erase a) z2 = 2 ∧ G.Adj z1 z2 := by
  classical
  have haC : a ∈ C1 := hAsub haA
  have hsub := deg2_erase_subset (G := G) C1 A hAsub hd2A hd3B a haA hisoa
  have hcardAe : (A.erase a).card = 2 := by
    rw [Finset.card_erase_of_mem haA, hA3]
  have hcardN : (G.neighborFinset a ∩ C1).card = 2 := hd2A a haA
  have hcardU : ((A.erase a) ∪ (G.neighborFinset a ∩ C1)).card ≤ 4 := by
    have h := Finset.card_union_le (A.erase a) (G.neighborFinset a ∩ C1)
    omega
  have hUeq : (A.erase a) ∪ (G.neighborFinset a ∩ C1) =
      Finset.univ.filter (fun z : V => z ∈ C1.erase a ∧ degC G (C1.erase a) z = 2) :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [hcardD]; exact hcardU)).symm
  obtain ⟨u, v, hu, hv, huv⟩ := hedge
  rw [hUeq] at hu hv
  obtain ⟨-, huK, hu2⟩ := Finset.mem_filter.mp hu
  obtain ⟨-, hvK, hv2⟩ := Finset.mem_filter.mp hv
  exact ⟨u, v, huK, hvK, hu2, hv2, huv⟩

/-- Degree step when erasing a vertex. -/
private lemma degC_erase_step {G : SimpleGraph V} [DecidableRel G.Adj]
    (C1 : Finset V) {a x : V} (ha : a ∈ C1) (hx : x ∈ C1.erase a) :
    degC G C1 x = degC G (C1.erase a) x + (if G.Adj x a then 1 else 0) := by
  by_cases h : G.Adj x a
  · rw [if_pos h]
    have hsub := degC_erase_eq_sub (C1 := C1) (a := a) (z := x) (G := G) ha h
    have hmem : a ∈ G.neighborFinset x ∩ C1 :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x a).mpr h, ha⟩
    have hpos : 0 < degC G C1 x := Finset.card_pos.mpr ⟨a, hmem⟩
    omega
  · rw [if_neg h]
    rw [degC_erase_eq (C1 := C1) (a := a) (z := x) (G := G) h]
    omega

/-- Wrapper: `eB2_ne_twelve` in terms of `B` and `B`-membership of the ND witness. -/
private lemma eB2_ne_twelve_B {G : SimpleGraph V} [DecidableRel G.Adj]
    (C1 A B : Finset V) (hAsub : A ⊆ C1) (hB : B = C1 \ A) (hB4 : B.card = 4)
    (hnd : ∀ x ∈ A, ∀ y ∈ C1, G.Adj x y →
      ∃ b ∈ C1, b ∉ A ∧ ¬ G.Adj x b ∧ ¬ G.Adj y b)
    (hex : ∃ x ∈ A, ∃ y ∈ B, G.Adj x y) :
    ∑ b ∈ B, degC G B b ≠ 12 := by
  subst hB
  exact eB2_ne_twelve (G := G) C1 A hAsub hB4 hnd hex

/-- Wrapper: `eB2_ne_ten` in terms of `B`. -/
private lemma eB2_ne_ten_B {G : SimpleGraph V} [DecidableRel G.Adj]
    (C1 A B : Finset V) (hAsub : A ⊆ C1) (hA3 : A.card = 3)
    (hB : B = C1 \ A) (hB4 : B.card = 4)
    (hd3B : ∀ b ∈ C1, b ∉ A → 3 ≤ degC G C1 b)
    (hnd : ∀ x ∈ A, ∀ y ∈ C1, G.Adj x y →
      ∃ b ∈ C1, b ∉ A ∧ ¬ G.Adj x b ∧ ¬ G.Adj y b)
    (hEAB : 4 ≤ ∑ b ∈ B, degC G A b) :
    ∑ b ∈ B, degC G B b ≠ 10 := by
  subst hB
  exact eB2_ne_ten (G := G) C1 A hAsub hA3 hB4 hd3B hnd hEAB

/-- In the `eB2 = 6` case there is an edge inside `(A \ {a}) ∪ (N(a) ∩ C1)` for some `a ∈ A`. -/
private lemma ex_edge_deg2_six {G : SimpleGraph V} [DecidableRel G.Adj]
    (C1 A : Finset V) (hcard7 : C1.card = 7) (hAsub : A ⊆ C1) (hA3 : A.card = 3)
    (hnoAedges : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (hsum6 : 6 ≤ ∑ b ∈ C1 \ A, degC G A b) :
    ∃ a ∈ A, ∃ u v, u ∈ (A.erase a) ∪ (G.neighborFinset a ∩ C1) ∧
      v ∈ (A.erase a) ∪ (G.neighborFinset a ∩ C1) ∧ G.Adj u v := by
  classical
  by_contra hcon
  have hcon' : ∀ a ∈ A, ∀ u v, u ∈ (A.erase a) ∪ (G.neighborFinset a ∩ C1) →
      v ∈ (A.erase a) ∪ (G.neighborFinset a ∩ C1) → ¬ G.Adj u v := by
    intro a ha u v hu hv hadj
    exact hcon ⟨a, ha, u, v, hu, hv, hadj⟩
  have hle1 : ∀ b ∈ C1 \ A, degC G A b ≤ 1 := by
    intro b hb
    by_contra hge
    have hge2 : 2 ≤ degC G A b := by omega
    have hdef : degC G A b = (G.neighborFinset b ∩ A).card := rfl
    have hlt : 1 < (G.neighborFinset b ∩ A).card := by omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hlt
    obtain ⟨hxN, hxA⟩ := Finset.mem_inter.mp hx
    obtain ⟨hyN, hyA⟩ := Finset.mem_inter.mp hy
    have hbx : G.Adj b x := (G.mem_neighborFinset b x).mp hxN
    have hby : G.Adj b y := (G.mem_neighborFinset b y).mp hyN
    have hbC : b ∈ C1 := (Finset.mem_sdiff.mp hb).1
    have hxmem : x ∈ (A.erase y) ∪ (G.neighborFinset y ∩ C1) :=
      Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hxy, hxA⟩)
    have hbmem : b ∈ (A.erase y) ∪ (G.neighborFinset y ∩ C1) :=
      Finset.mem_union_right _
        (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y b).mpr hby.symm, hbC⟩)
    exact hcon' y hyA x b hxmem hbmem hbx.symm
  have hcardB : (C1 \ A).card = 4 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAsub, hcard7, hA3]
  have hsumle : ∑ b ∈ C1 \ A, degC G A b ≤ (C1 \ A).card * 1 := by
    have h := Finset.sum_le_sum (s := C1 \ A) (f := fun b => degC G A b)
      (g := fun _ => (1 : ℕ)) hle1
    have h2 : ∑ b ∈ C1 \ A, (1 : ℕ) = (C1 \ A).card * 1 :=
      Finset.sum_const_nat (fun y _ => rfl)
    omega
  omega

/-- If `C1.erase a` has four degree-2 points, every `C1`-neighbour of `a` has `C1`-degree 3. -/
private lemma deg3_of_cardD4 {G : SimpleGraph V} [DecidableRel G.Adj]
    (C1 A : Finset V) (hcard7 : C1.card = 7)
    (hAsub : A ⊆ C1) (hA3 : A.card = 3)
    (hd2A : ∀ a ∈ A, degC G C1 a = 2)
    (hd3B : ∀ b ∈ C1, b ∉ A → 3 ≤ degC G C1 b)
    (a : V) (haA : a ∈ A)
    (hisoa : ∀ w ∈ A, w ≠ a → ¬ G.Adj a w)
    (hcardD : (Finset.univ.filter (fun z : V => z ∈ C1.erase a ∧
          degC G (C1.erase a) z = 2)).card = 4) :
    ∀ x ∈ G.neighborFinset a ∩ C1, degC G C1 x = 3 := by
  classical
  have haC : a ∈ C1 := hAsub haA
  have hsub := deg2_erase_subset (G := G) C1 A hAsub hd2A hd3B a haA hisoa
  have hcardAe : (A.erase a).card = 2 := by
    rw [Finset.card_erase_of_mem haA, hA3]
  have hcardN : (G.neighborFinset a ∩ C1).card = 2 := hd2A a haA
  have hcardU : ((A.erase a) ∪ (G.neighborFinset a ∩ C1)).card ≤ 4 := by
    have h := Finset.card_union_le (A.erase a) (G.neighborFinset a ∩ C1)
    rw [hcardAe, hcardN] at h
    omega
  have hUeq : (A.erase a) ∪ (G.neighborFinset a ∩ C1) =
      Finset.univ.filter (fun z : V => z ∈ C1.erase a ∧ degC G (C1.erase a) z = 2) :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [hcardD]; exact hcardU)).symm
  intro x hx
  have hxU : x ∈ (A.erase a) ∪ (G.neighborFinset a ∩ C1) := Finset.mem_union_right _ hx
  rw [hUeq] at hxU
  obtain ⟨-, hxK, hx2⟩ := Finset.mem_filter.mp hxU
  have hstep := degC_erase_step (G := G) C1 haC hxK
  have hmem := (Finset.mem_inter.mp hx).1
  have hadj : G.Adj x a := ((G.mem_neighborFinset a x).mp hmem).symm
  rw [if_pos hadj] at hstep
  omega

/-- In the `eB2 = 8` case some `a ∈ A` has a degree-3 `C1`-neighbour and (if all its
neighbours have `C1`-degree 3) an edge inside `(A \ {a}) ∪ (N(a) ∩ C1)`. -/
private lemma good_of_eB8 {G : SimpleGraph V} [DecidableRel G.Adj]
    (C1 A : Finset V) (hcard7 : C1.card = 7) (hAsub : A ⊆ C1) (hA3 : A.card = 3)
    (hd2A : ∀ a ∈ A, degC G C1 a = 2)
    (hd3B : ∀ b ∈ C1, b ∉ A → 3 ≤ degC G C1 b)
    (hnd : ∀ x ∈ A, ∀ y ∈ C1, G.Adj x y →
      ∃ b ∈ C1, b ∉ A ∧ ¬ G.Adj x b ∧ ¬ G.Adj y b)
    (hnoAedges : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (hB4 : (C1 \ A).card = 4)
    (hsum14 : ∑ b ∈ C1 \ A, degC G C1 b = 14)
    (hEAB6 : ∑ b ∈ C1 \ A, degC G A b = 6) :
    ∃ a ∈ A,
      (∃ x ∈ G.neighborFinset a ∩ C1, degC G C1 x = 3) ∧
      ((∀ x ∈ G.neighborFinset a ∩ C1, degC G C1 x = 3) →
        ∃ u v, u ∈ (A.erase a) ∪ (G.neighborFinset a ∩ C1) ∧
          v ∈ (A.erase a) ∪ (G.neighborFinset a ∩ C1) ∧ G.Adj u v) := by
  classical
  set B : Finset V := C1 \ A with hBdef
  have hBsub : B ⊆ C1 := by
    intro x hx; rw [hBdef] at hx; exact (Finset.mem_sdiff.mp hx).1
  have hnotA : ∀ x ∈ B, x ∉ A := by
    intro x hx; rw [hBdef] at hx; exact (Finset.mem_sdiff.mp hx).2
  have hsplit : ∀ b ∈ B, degC G C1 b = degC G B b + degC G A b := by
    intro b hb
    rw [degC_split hAsub b, ← hBdef]
    ring
  set S : Finset V := B.filter (fun y => degC G C1 y = 3) with hSdef
  set Y : Finset V := B.filter (fun y => ¬ (degC G C1 y = 3)) with hYdef
  have hSsub : S ⊆ B := Finset.filter_subset _ _
  have hYsub : Y ⊆ B := Finset.filter_subset _ _
  have hSY : S ∪ Y = B := by
    have h := Finset.filter_union_filter_not_eq (s := B) (p := fun y => degC G C1 y = 3)
    rw [← hSdef, ← hYdef] at h
    exact h
  have hcardSY : S.card + Y.card = 4 := by
    have h := Finset.card_filter_add_card_filter_not (s := B)
      (p := fun y => degC G C1 y = 3)
    rw [← hSdef, ← hYdef, hB4] at h
    omega
  have hsumSY : ∑ y ∈ S, degC G C1 y + ∑ y ∈ Y, degC G C1 y = 14 := by
    have h := Finset.sum_filter_add_sum_filter_not (s := B)
      (p := fun y => degC G C1 y = 3) (f := fun y => degC G C1 y)
    rw [← hSdef, ← hYdef] at h
    rw [h]; exact hsum14
  have hSsum : ∑ y ∈ S, degC G C1 y = S.card * 3 :=
    Finset.sum_const_nat (fun y hy => (Finset.mem_filter.mp hy).2)
  have hYge4 : ∀ y ∈ Y, 4 ≤ degC G C1 y := by
    intro y hy
    have h1 := hd3B y (hBsub (hYsub hy)) (hnotA y (hYsub hy))
    have h2 : ¬ (degC G C1 y = 3) := (Finset.mem_filter.mp hy).2
    omega
  have hYsum4 : Y.card * 4 ≤ ∑ y ∈ Y, degC G C1 y := by
    have h := Finset.sum_le_sum (s := Y) (f := fun _ => (4 : ℕ))
      (g := fun y => degC G C1 y) hYge4
    have h2 : ∑ y ∈ Y, (4 : ℕ) = Y.card * 4 := Finset.sum_const_nat (fun y _ => rfl)
    omega
  have hYle2 : Y.card ≤ 2 := by omega
  have hYge1 : 1 ≤ Y.card := by
    by_contra h0
    have hY0 : Y.card = 0 := by omega
    have hYempty : Y = ∅ := Finset.card_eq_zero.mp hY0
    rw [hYempty] at hsumSY
    simp only [Finset.sum_empty, add_zero] at hsumSY
    have h4 : S.card = 4 := by omega
    rw [hSsum, h4] at hsumSY
    omega
  have hSle3 : S.card ≤ 3 := by omega
  have hNB : ∀ a ∈ A, ∀ x ∈ G.neighborFinset a ∩ C1, x ∈ B := by
    intro a ha x hx
    obtain ⟨hxN, hxC⟩ := Finset.mem_inter.mp hx
    have hadj : G.Adj a x := (G.mem_neighborFinset a x).mp hxN
    rw [hBdef]
    exact Finset.mem_sdiff.mpr ⟨hxC, fun hxA => hnoAedges a ha x hxA hadj⟩
  have hits : ∃ a ∈ A, ∃ x ∈ G.neighborFinset a ∩ C1, degC G C1 x = 3 := by
    by_contra hcon
    have hcon' : ∀ a ∈ A, ∀ x ∈ G.neighborFinset a ∩ C1, degC G C1 x ≠ 3 := by
      intro a ha x hx h3
      exact hcon ⟨a, ha, x, hx, h3⟩
    have hS0 : ∀ x ∈ S, degC G A x = 0 := by
      intro x hxS
      rw [degC_eq_zero_iff]
      intro a ha hadj
      have hx3 : degC G C1 x = 3 := (Finset.mem_filter.mp hxS).2
      have hxB : x ∈ B := hSsub hxS
      have hxN : x ∈ G.neighborFinset a ∩ C1 :=
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a x).mpr hadj.symm, hBsub hxB⟩
      exact hcon' a ha x hxN hx3
    have hsumA0 : ∑ x ∈ S, degC G A x = 0 := Finset.sum_eq_zero hS0
    have hEAB : (∑ x ∈ S, degC G A x) + ∑ y ∈ Y, degC G A y = 6 := by
      have h := Finset.sum_filter_add_sum_filter_not (s := B)
        (p := fun y => degC G C1 y = 3) (f := fun y => degC G A y)
      rw [← hSdef, ← hYdef] at h
      rw [h]; exact hEAB6
    have hYdegA : ∑ y ∈ Y, degC G A y = 6 := by omega
    have hdegAle : ∀ y ∈ Y, degC G A y ≤ 3 := by
      intro y hy
      unfold degC
      calc (G.neighborFinset y ∩ A).card ≤ A.card :=
            Finset.card_le_card Finset.inter_subset_right
        _ = 3 := hA3
    have hYsumle : ∑ y ∈ Y, degC G A y ≤ Y.card * 3 := by
      have h := Finset.sum_le_sum (s := Y) (f := fun y => degC G A y)
        (g := fun _ => (3 : ℕ)) hdegAle
      have h2 : ∑ y ∈ Y, (3 : ℕ) = Y.card * 3 := Finset.sum_const_nat (fun y _ => rfl)
      omega
    have hY2 : Y.card = 2 := by omega
    have hS2 : S.card = 2 := by omega
    have hYall3 : ∀ y ∈ Y, degC G A y = 3 := by
      intro y hy
      have hsp : degC G A y + ∑ z ∈ Y.erase y, degC G A z = 6 := by
        have h := Finset.add_sum_erase Y (fun z => degC G A z) hy
        rw [hYdegA] at h; exact h
      have hrest : ∑ z ∈ Y.erase y, degC G A z ≤ 3 := by
        have h1 : ∑ z ∈ Y.erase y, degC G A z ≤ ∑ z ∈ Y.erase y, (3 : ℕ) :=
          Finset.sum_le_sum (fun z hz => hdegAle z (Finset.mem_of_mem_erase hz))
        have h2 : ∑ z ∈ Y.erase y, (3 : ℕ) = (Y.erase y).card * 3 :=
          Finset.sum_const_nat (fun z _ => rfl)
        rw [h2, Finset.card_erase_of_mem hy, hY2] at h1
        omega
      have := hdegAle y hy
      omega
    have hYsum8 : ∑ y ∈ Y, degC G C1 y = 8 := by
      rw [hSsum, hS2] at hsumSY
      omega
    have hYall4 : ∀ y ∈ Y, degC G C1 y = 4 := by
      intro y hy
      have hsp : degC G C1 y + ∑ z ∈ Y.erase y, degC G C1 z = 8 := by
        have h := Finset.add_sum_erase Y (fun z => degC G C1 z) hy
        rw [hYsum8] at h; exact h
      have hrest : 4 ≤ ∑ z ∈ Y.erase y, degC G C1 z := by
        have h1 : ∑ z ∈ Y.erase y, (4 : ℕ) ≤ ∑ z ∈ Y.erase y, degC G C1 z :=
          Finset.sum_le_sum (fun z hz => hYge4 z (Finset.mem_of_mem_erase hz))
        have h2 : ∑ z ∈ Y.erase y, (4 : ℕ) = (Y.erase y).card * 4 :=
          Finset.sum_const_nat (fun z _ => rfl)
        rw [h2, Finset.card_erase_of_mem hy, hY2] at h1
        omega
      have := hYge4 y hy
      omega
    have hYdegB1 : ∀ y ∈ Y, degC G B y = 1 := by
      intro y hy
      have h1 := hsplit y (hYsub hy)
      have h2 := hYall3 y hy
      have h3 := hYall4 y hy
      omega
    have hSdegB3 : ∀ x ∈ S, degC G B x = 3 := by
      intro x hx
      have h1 := hsplit x (hSsub hx)
      have h2 := hS0 x hx
      have h3 : degC G C1 x = 3 := (Finset.mem_filter.mp hx).2
      omega
    have hYne : Y.Nonempty := Finset.card_pos.mp (by omega)
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨y, hyY⟩ := hYne
    obtain ⟨x, hxS⟩ := hSne
    have hyB : y ∈ B := hYsub hyY
    have hsubS : S ⊆ G.neighborFinset y ∩ B := by
      intro z hzS
      have hzB : z ∈ B := hSsub hzS
      have hz3 : degC G B z = 3 := hSdegB3 z hzS
      have hzy : z ≠ y := fun h => (Finset.mem_filter.mp hyY).2 (h ▸ (Finset.mem_filter.mp hzS).2)
      have hadj := adj_all_of_degC_pred (G := G) (B := B) hzB (by rw [hz3, hB4]) y hyB hzy.symm
      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y z).mpr hadj.symm, hzB⟩
    have hle := Finset.card_le_card hsubS
    have hdef : degC G B y = (G.neighborFinset y ∩ B).card := rfl
    have hb1 := hYdegB1 y hyY
    omega
  -- case analysis
  by_cases hA : ∃ a ∈ A, (∃ x ∈ G.neighborFinset a ∩ C1, degC G C1 x = 3) ∧
      (∃ x ∈ G.neighborFinset a ∩ C1, degC G C1 x ≠ 3)
  · obtain ⟨a, haA, h1, h2⟩ := hA
    refine ⟨a, haA, h1, fun hall => ?_⟩
    obtain ⟨x, hx, hxne⟩ := h2
    exact absurd (hall x hx) hxne
  · push_neg at hA
    by_contra hcon
    have hcon' : ∀ a ∈ A, (∃ x ∈ G.neighborFinset a ∩ C1, degC G C1 x = 3) →
        (∀ x ∈ G.neighborFinset a ∩ C1, degC G C1 x = 3) →
        ¬ ∃ u v, u ∈ (A.erase a) ∪ (G.neighborFinset a ∩ C1) ∧
          v ∈ (A.erase a) ∪ (G.neighborFinset a ∩ C1) ∧ G.Adj u v := by
      intro a ha hh hall hedge
      exact hcon ⟨a, ha, hh, fun _ => hedge⟩
    obtain ⟨a₁, ha₁A, x₁, hx₁, hx₁3⟩ := hits
    have hall3_a1 : ∀ y ∈ G.neighborFinset a₁ ∩ C1, degC G C1 y = 3 :=
      fun y hy => hA a₁ ha₁A ⟨x₁, hx₁, hx₁3⟩ y hy
    set K2 : Finset V := A.filter (fun a => ∀ x ∈ G.neighborFinset a ∩ C1, degC G C1 x = 3)
      with hK2def
    have hK2sub : K2 ⊆ A := Finset.filter_subset _ _
    have ha1K2 : a₁ ∈ K2 := Finset.mem_filter.mpr ⟨ha₁A, hall3_a1⟩
    have hK2le1 : K2.card ≤ 1 := by
      by_contra hgt
      have h2 : 1 < K2.card := by omega
      obtain ⟨a, haK2, a', ha'K2, hne⟩ := Finset.one_lt_card.mp h2
      have haA : a ∈ A := hK2sub haK2
      have ha'A : a' ∈ A := hK2sub ha'K2
      have hall_a : ∀ x ∈ G.neighborFinset a ∩ C1, degC G C1 x = 3 :=
        (Finset.mem_filter.mp haK2).2
      have hall_a' : ∀ x ∈ G.neighborFinset a' ∩ C1, degC G C1 x = 3 :=
        (Finset.mem_filter.mp ha'K2).2
      have hNaS : G.neighborFinset a ∩ C1 ⊆ S := by
        intro x hx
        exact Finset.mem_filter.mpr ⟨hNB a haA x hx, hall_a x hx⟩
      have hNa'S : G.neighborFinset a' ∩ C1 ⊆ S := by
        intro x hx
        exact Finset.mem_filter.mpr ⟨hNB a' ha'A x hx, hall_a' x hx⟩
      have hc1 : (G.neighborFinset a ∩ C1).card = 2 := hd2A a haA
      have hc2 : (G.neighborFinset a' ∩ C1).card = 2 := hd2A a' ha'A
      have hunionS : (G.neighborFinset a ∩ C1) ∪ (G.neighborFinset a' ∩ C1) ⊆ S :=
        Finset.union_subset hNaS hNa'S
      have hcu := Finset.card_le_card hunionS
      have hinter := Finset.card_union_add_card_inter (G.neighborFinset a ∩ C1)
        (G.neighborFinset a' ∩ C1)
      have hpos : 0 < ((G.neighborFinset a ∩ C1) ∩ (G.neighborFinset a' ∩ C1)).card := by
        omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
      obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
      have hxa' : G.Adj a' x :=
        (G.mem_neighborFinset a' x).mp (Finset.mem_inter.mp hx2).1
      have hxU : x ∈ (A.erase a) ∪ (G.neighborFinset a ∩ C1) :=
        Finset.mem_union_right _ hx1
      have ha'U : a' ∈ (A.erase a) ∪ (G.neighborFinset a ∩ C1) :=
        Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne.symm, ha'A⟩)
      have hhit : ∃ x ∈ G.neighborFinset a ∩ C1, degC G C1 x = 3 :=
        ⟨x, hx1, hall_a x hx1⟩
      have hedge := hcon' a haA hhit hall_a
      exact hedge ⟨x, a', hxU, ha'U, hxa'.symm⟩
    have hK2pos : 0 < K2.card := Finset.card_pos.mpr ⟨a₁, ha1K2⟩
    have hK2c1 : K2.card = 1 := by omega
    obtain ⟨a₂, hK2eq2⟩ := Finset.card_eq_one.mp hK2c1
    have ha₂K2 : a₂ ∈ K2 := by rw [hK2eq2]; simp
    have ha₂A : a₂ ∈ A := hK2sub ha₂K2
    have hall3_a2 : ∀ x ∈ G.neighborFinset a₂ ∩ C1, degC G C1 x = 3 :=
      (Finset.mem_filter.mp ha₂K2).2
    have hYcases : Y.card = 1 ∨ Y.card = 2 := by omega
    rcases hYcases with hYc | hYc
    · -- |Y| = 1, |S| = 3: every `a ∈ A` is in `K2`, contradicting `K2.card = 1`
      have hS3 : S.card = 3 := by omega
      have hAin : ∀ a ∈ A, a ∈ K2 := by
        intro a haA
        have hca : (G.neighborFinset a ∩ C1).card = 2 := hd2A a haA
        have hsubB : G.neighborFinset a ∩ C1 ⊆ S ∪ Y := by
          intro x hx
          have hxB : x ∈ B := hNB a haA x hx
          rw [hSY]; exact hxB
        -- `N_a \ Y ⊆ S` and `card (N_a \ Y) ≥ 2 - 1 = 1`
        have hsub2 : (G.neighborFinset a ∩ C1) \ Y ⊆ S := by
          intro x hx
          have hx' : x ∈ G.neighborFinset a ∩ C1 := (Finset.mem_sdiff.mp hx).1
          rcases Finset.mem_union.mp (hsubB hx') with h | h
          · exact h
          · exact absurd h (Finset.mem_sdiff.mp hx).2
        have hXle := Finset.card_le_card hsub2
        have hpos : 0 < ((G.neighborFinset a ∩ C1) \ Y).card := by
          have hsub3 : G.neighborFinset a ∩ C1 ⊆
              ((G.neighborFinset a ∩ C1) \ Y) ∪ Y := by
            intro x hx
            by_cases hxY : x ∈ Y
            · exact Finset.mem_union_right _ hxY
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxY⟩)
          have hc := Finset.card_le_card hsub3
          have hu := Finset.card_union_le ((G.neighborFinset a ∩ C1) \ Y) Y
          omega
        obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
        have hz' : z ∈ G.neighborFinset a ∩ C1 := (Finset.mem_sdiff.mp hz).1
        have hzS : z ∈ S := hsub2 hz
        have hz3 : degC G C1 z = 3 := (Finset.mem_filter.mp hzS).2
        exact Finset.mem_filter.mpr ⟨haA, fun y hy => hA a haA ⟨z, hz', hz3⟩ y hy⟩
      have hAle := Finset.card_le_card (show A ⊆ K2 from hAin)
      omega
    · -- |Y| = 2, |S| = 2
      have hS2 : S.card = 2 := by omega
      -- `N_{a₂} ∩ C1 = S`
      have hNa2 : G.neighborFinset a₂ ∩ C1 = S := by
        have hsub : G.neighborFinset a₂ ∩ C1 ⊆ S := by
          intro x hx
          exact Finset.mem_filter.mpr ⟨hNB a₂ ha₂A x hx, hall3_a2 x hx⟩
        have hc : (G.neighborFinset a₂ ∩ C1).card = 2 := hd2A a₂ ha₂A
        exact Finset.eq_of_subset_of_card_le hsub (by rw [hc, hS2])
      -- every other `a` has `N_a ∩ C1 = Y`
      have hother : ∀ a ∈ A, a ∉ K2 → G.neighborFinset a ∩ C1 = Y := by
        intro a haA haK2
        have hnotall : ¬ (∀ x ∈ G.neighborFinset a ∩ C1, degC G C1 x = 3) := by
          intro hall
          exact haK2 (Finset.mem_filter.mpr ⟨haA, hall⟩)
        have hsubY : G.neighborFinset a ∩ C1 ⊆ Y := by
          intro x hx
          have hxB : x ∈ B := hNB a haA x hx
          rw [← hSY] at hxB
          rcases Finset.mem_union.mp hxB with h | h
          · exfalso
            exact hnotall (fun y hy => hA a haA ⟨x, hx, (Finset.mem_filter.mp h).2⟩ y hy)
          · exact h
        have hc : (G.neighborFinset a ∩ C1).card = 2 := hd2A a haA
        exact Finset.eq_of_subset_of_card_le hsubY (by rw [hc, hYc])
      -- `A \ K2` has 2 elements
      have hAK2 : (A \ K2).card = 2 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hK2sub, hA3, hK2c1]
      have hsplitAK : ∀ a ∈ A, a = a₂ ∨ a ∈ A \ K2 := by
        intro a haA
        by_cases h : a = a₂
        · exact Or.inl h
        · refine Or.inr (Finset.mem_sdiff.mpr ⟨haA, fun haK2 => h ?_⟩)
          rw [hK2eq2] at haK2
          exact Finset.mem_singleton.mp haK2
      -- `degC G A y = 2` for `y ∈ Y`
      have hdegA_Y : ∀ y ∈ Y, degC G A y = 2 := by
        intro y hy
        have hsub1 : A \ K2 ⊆ G.neighborFinset y ∩ A := by
          intro a ha
          have haA : a ∈ A := (Finset.mem_sdiff.mp ha).1
          have haK2 : a ∉ K2 := (Finset.mem_sdiff.mp ha).2
          have hNa := hother a haA haK2
          have hyNa : y ∈ G.neighborFinset a ∩ C1 := by rw [hNa]; exact hy
          have hadj : G.Adj a y := (G.mem_neighborFinset a y).mp (Finset.mem_inter.mp hyNa).1
          exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y a).mpr hadj.symm, haA⟩
        have hsub2 : G.neighborFinset y ∩ A ⊆ A \ K2 := by
          intro a ha
          obtain ⟨haN, haA⟩ := Finset.mem_inter.mp ha
          have hadj : G.Adj y a := (G.mem_neighborFinset y a).mp haN
          refine Finset.mem_sdiff.mpr ⟨haA, fun haK2 => ?_⟩
          have hall_a := (Finset.mem_filter.mp haK2).2
          have hyNa : y ∈ G.neighborFinset a ∩ C1 :=
            Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a y).mpr hadj.symm, hBsub (hYsub hy)⟩
          exact (Finset.mem_filter.mp hy).2 (hall_a y hyNa)
        have c1 := Finset.card_le_card hsub1
        have c2 := Finset.card_le_card hsub2
        have hdef : degC G A y = (G.neighborFinset y ∩ A).card := rfl
        omega
      -- `degC G A x = 1` for `x ∈ S`
      have hdegA_S : ∀ x ∈ S, degC G A x = 1 := by
        intro x hxS
        have hxN2 : x ∈ G.neighborFinset a₂ ∩ C1 := by rw [hNa2]; exact hxS
        have hadj2 : G.Adj a₂ x := (G.mem_neighborFinset a₂ x).mp (Finset.mem_inter.mp hxN2).1
        have hno : ∀ a ∈ A, a ≠ a₂ → ¬ G.Adj x a := by
          intro a haA hne hadj
          have hxU : x ∈ (A.erase a₂) ∪ (G.neighborFinset a₂ ∩ C1) :=
            Finset.mem_union_right _ hxN2
          have haU : a ∈ (A.erase a₂) ∪ (G.neighborFinset a₂ ∩ C1) :=
            Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, haA⟩)
          have hhit2 : ∃ x ∈ G.neighborFinset a₂ ∩ C1, degC G C1 x = 3 :=
            ⟨x, hxN2, (Finset.mem_filter.mp hxS).2⟩
          have hedge := hcon' a₂ ha₂A hhit2 hall3_a2
          exact hedge ⟨x, a, hxU, haU, hadj⟩
        have hsub : G.neighborFinset x ∩ A ⊆ {a₂} := by
          intro a ha
          obtain ⟨haN, haA⟩ := Finset.mem_inter.mp ha
          have hadj : G.Adj x a := (G.mem_neighborFinset x a).mp haN
          by_contra hne
          exact hno a haA (fun h => hne (Finset.mem_singleton.mpr h)) hadj
        have hmem2 : a₂ ∈ G.neighborFinset x ∩ A :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x a₂).mpr hadj2.symm, ha₂A⟩
        have hcard1 : (G.neighborFinset x ∩ A).card = 1 := by
          apply le_antisymm
          · have hle := Finset.card_le_card hsub
            rwa [Finset.card_singleton] at hle
          · exact Nat.succ_le_iff.mpr (Finset.card_pos.mpr ⟨a₂, hmem2⟩)
        exact hcard1
      -- `degC G B x = 2` for `x ∈ S`, `degC G B y = 2` for `y ∈ Y`
      have hdegB_S : ∀ x ∈ S, degC G B x = 2 := by
        intro x hxS
        have h1 := hsplit x (hSsub hxS)
        have h2 := hdegA_S x hxS
        have h3 : degC G C1 x = 3 := (Finset.mem_filter.mp hxS).2
        omega
      have hdegB_Y : ∀ y ∈ Y, degC G B y = 2 := by
        intro y hy
        have h1 := hsplit y (hYsub hy)
        have h2 := hdegA_Y y hy
        have hsumY4 : ∑ y' ∈ Y, degC G C1 y' = 8 := by
          rw [hSsum, hS2] at hsumSY; omega
        have hy4 : degC G C1 y = 4 := by
          have hsp : degC G C1 y + ∑ z ∈ Y.erase y, degC G C1 z = 8 := by
            have h := Finset.add_sum_erase Y (fun z => degC G C1 z) hy
            rw [hsumY4] at h; exact h
          have hrest : 4 ≤ ∑ z ∈ Y.erase y, degC G C1 z := by
            have h1 : ∑ z ∈ Y.erase y, (4 : ℕ) ≤ ∑ z ∈ Y.erase y, degC G C1 z :=
              Finset.sum_le_sum (fun z hz => hYge4 z (Finset.mem_of_mem_erase hz))
            have h2 : ∑ z ∈ Y.erase y, (4 : ℕ) = (Y.erase y).card * 4 :=
              Finset.sum_const_nat (fun z _ => rfl)
            rw [h2, Finset.card_erase_of_mem hy, hYc] at h1
            omega
          have := hYge4 y hy
          omega
        omega
      -- final contradiction via ND at `(a₂, x)` for `x ∈ S`
      obtain ⟨x, hxS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      have hxN2 : x ∈ G.neighborFinset a₂ ∩ C1 := by rw [hNa2]; exact hxS
      have hadj2 : G.Adj a₂ x := (G.mem_neighborFinset a₂ x).mp (Finset.mem_inter.mp hxN2).1
      obtain ⟨b, hbC, hbA, hxa2b, hxb⟩ := hnd a₂ ha₂A x (hBsub (hSsub hxS)) hadj2
      have hbB : b ∈ B := by rw [hBdef]; exact Finset.mem_sdiff.mpr ⟨hbC, hbA⟩
      have hbY : b ∈ Y := by
        rw [← hSY] at hbB
        rcases Finset.mem_union.mp hbB with h | h
        · exfalso
          rw [← hNa2] at h
          have h' : G.Adj a₂ b := (G.mem_neighborFinset a₂ b).mp (Finset.mem_inter.mp h).1
          exact hxa2b h'
        · exact h
      -- `x` is adjacent to all of `Y`
      have hxallY : ∀ y ∈ Y, G.Adj x y := by
        intro y hy
        have hdegb : (G.neighborFinset x ∩ B).card = 2 := hdegB_S x hxS
        have hsubY : G.neighborFinset x ∩ B ⊆ Y := by
          intro z hz
          obtain ⟨hzN, hzB⟩ := Finset.mem_inter.mp hz
          have hadj : G.Adj x z := (G.mem_neighborFinset x z).mp hzN
          rw [← hSY] at hzB
          rcases Finset.mem_union.mp hzB with hz2 | hz2
          · exfalso
            have hzN2 : z ∈ G.neighborFinset a₂ ∩ C1 := by rw [hNa2]; exact hz2
            have hxU : x ∈ (A.erase a₂) ∪ (G.neighborFinset a₂ ∩ C1) :=
              Finset.mem_union_right _ hxN2
            have hzU : z ∈ (A.erase a₂) ∪ (G.neighborFinset a₂ ∩ C1) :=
              Finset.mem_union_right _ hzN2
            have hhit2 : ∃ x ∈ G.neighborFinset a₂ ∩ C1, degC G C1 x = 3 :=
              ⟨x, hxN2, (Finset.mem_filter.mp hxS).2⟩
            have hedge := hcon' a₂ ha₂A hhit2 hall3_a2
            exact hedge ⟨x, z, hxU, hzU, hadj⟩
          · exact hz2
        have heq : G.neighborFinset x ∩ B = Y :=
          Finset.eq_of_subset_of_card_le hsubY (by rw [hYc, hdegb])
        rw [← heq] at hy
        exact (G.mem_neighborFinset x y).mp (Finset.mem_inter.mp hy).1
      exact hxb (hxallY b hbY)

/-! ## 5. Assembly: `SevenB_S` unconditionally -/

private lemma all3_of_sum12 {G : SimpleGraph V} [DecidableRel G.Adj]
    (C1 A B : Finset V) (hB : B = C1 \ A) (hB4 : B.card = 4)
    (hd3B : ∀ b ∈ C1, b ∉ A → 3 ≤ degC G C1 b)
    (hsum12 : ∑ y ∈ B, degC G C1 y = 12) :
    ∀ y ∈ B, degC G C1 y = 3 := by
  classical
  have hBsub : B ⊆ C1 := by
    intro x hx; rw [hB] at hx; exact (Finset.mem_sdiff.mp hx).1
  have hnotA : ∀ x ∈ B, x ∉ A := by
    intro x hx; rw [hB] at hx; exact (Finset.mem_sdiff.mp hx).2
  intro y hy
  have hsp : degC G C1 y + ∑ z ∈ B.erase y, degC G C1 z = 12 := by
    have h := Finset.add_sum_erase B (fun z => degC G C1 z) hy
    rw [hsum12] at h; exact h
  have hrest : 9 ≤ ∑ z ∈ B.erase y, degC G C1 z := by
    have h := Finset.sum_le_sum (s := B.erase y) (f := fun _ => (3 : ℕ))
      (g := fun z => degC G C1 z)
      (fun z hz => hd3B z (hBsub (Finset.mem_of_mem_erase hz))
        (hnotA z (Finset.mem_of_mem_erase hz)))
    have h3 : ∑ z ∈ B.erase y, (3 : ℕ) = (B.erase y).card * 3 :=
      Finset.sum_const_nat (fun z _ => rfl)
    rw [h3, Finset.card_erase_of_mem hy, hB4] at h
    omega
  have h4 := hd3B y (hBsub hy) (hnotA y hy)
  omega

private lemma hit_of_all3 {G : SimpleGraph V} [DecidableRel G.Adj]
    (C1 A B : Finset V) (hB : B = C1 \ A)
    (hd2A : ∀ a ∈ A, degC G C1 a = 2)
    (a : V) (haA : a ∈ A)
    (hisoa : ∀ w ∈ A, w ≠ a → ¬ G.Adj a w)
    (hall3 : ∀ y ∈ B, degC G C1 y = 3) :
    ∃ x ∈ C1.erase a, G.Adj a x ∧ degC G C1 x = 3 := by
  classical
  have hdeg : degC G C1 a = 2 := hd2A a haA
  obtain ⟨x, y, hxy, hNeq⟩ := Finset.card_eq_two.mp (hdeg : (G.neighborFinset a ∩ C1).card = 2)
  have hxmem : x ∈ G.neighborFinset a ∩ C1 := by rw [hNeq]; simp
  obtain ⟨hxN, hxC⟩ := Finset.mem_inter.mp hxmem
  have hadj : G.Adj a x := (G.mem_neighborFinset a x).mp hxN
  have hxa : x ≠ a := fun h => G.loopless.irrefl a (h ▸ hadj)
  refine ⟨x, Finset.mem_erase.mpr ⟨hxa, hxC⟩, hadj, ?_⟩
  have hxB : x ∈ B := by
    rw [hB]
    exact Finset.mem_sdiff.mpr ⟨hxC, fun hxA => hisoa x hxA hxa hadj⟩
  exact hall3 x hxB

private theorem sevenB_S_core (G : SimpleGraph V) [DecidableRel G.Adj]
    (C1 A : Finset V) (hcard7 : C1.card = 7) (hconn : IsConnectedSet G C1)
    (hAsub : A ⊆ C1) (hA3 : A.card = 3)
    (hd2A : ∀ a ∈ A, degC G C1 a = 2)
    (hd3B : ∀ b ∈ C1, b ∉ A → 3 ≤ degC G C1 b)
    (hnd : ∀ x ∈ A, ∀ y ∈ C1, G.Adj x y →
      ∃ b ∈ C1, b ∉ A ∧ ¬ G.Adj x b ∧ ¬ G.Adj y b)
    (hiso : ∃ a ∈ A, ∀ b ∈ A, b ≠ a → ¬ G.Adj a b) :
    ∃ a ∈ A,
      (∀ w ∈ C1, w ≠ a → G.Adj a w → w ∈ C1 \ A) ∧
      IsConnectedSet G (C1.erase a) ∧
      (∃ x ∈ C1.erase a, G.Adj a x ∧ degC G C1 x = 3) ∧
      (Finset.univ.filter (fun z : V => z ∈ C1.erase a ∧
          degC G (C1.erase a) z = 2)).card ≤ 4 ∧
      ((Finset.univ.filter (fun z : V => z ∈ C1.erase a ∧
          degC G (C1.erase a) z = 2)).card = 4 →
        ∃ z1 z2, z1 ∈ C1.erase a ∧ z2 ∈ C1.erase a ∧
          degC G (C1.erase a) z1 = 2 ∧ degC G (C1.erase a) z2 = 2 ∧ G.Adj z1 z2) := by
  classical
  obtain ⟨a0, ha0A, hiso0⟩ := hiso
  have hcardErase : (A.erase a0).card = 2 := by
    rw [Finset.card_erase_of_mem ha0A, hA3]
  obtain ⟨b, c, hbc, hEeq⟩ := Finset.card_eq_two.mp hcardErase
  have hAeq : A = {a0, b, c} := by
    rw [← Finset.insert_erase ha0A, hEeq]
  have ha0b : a0 ≠ b := by
    intro h
    have hb : b ∈ ({b, c} : Finset V) := by simp
    rw [← hEeq, ← h] at hb
    exact Finset.notMem_erase a0 A hb
  have ha0c : a0 ≠ c := by
    intro h
    have hc : c ∈ ({b, c} : Finset V) := by simp
    rw [← hEeq] at hc
    rw [h] at hc
    exact Finset.notMem_erase c A hc
  have hna0b : ¬ G.Adj a0 b := hiso0 b (by rw [hAeq]; simp) ha0b.symm
  have hna0c : ¬ G.Adj a0 c := hiso0 c (by rw [hAeq]; simp) ha0c.symm
  set B : Finset V := C1 \ A with hBdef
  have hBsub : B ⊆ C1 := by
    intro x hx; rw [hBdef] at hx; exact (Finset.mem_sdiff.mp hx).1
  have hnotA : ∀ x ∈ B, x ∉ A := by
    intro x hx; rw [hBdef] at hx; exact (Finset.mem_sdiff.mp hx).2
  have hB4 : B.card = 4 := by
    rw [hBdef, Finset.card_sdiff, Finset.inter_eq_left.mpr hAsub, hcard7, hA3]
  -- ## degree bookkeeping
  have hexpA : ∀ x : V, degC G A x =
      (if G.Adj x a0 then 1 else 0) + (if G.Adj x b then 1 else 0) +
        (if G.Adj x c then 1 else 0) := by
    intro x
    rw [degC_eq_sum, hAeq, Finset.sum_insert (by simp [ha0b, ha0c]),
      Finset.sum_insert (by simp [hbc]), Finset.sum_singleton]
    ring
  have hdAa0 : degC G A a0 = 0 := by
    rw [hexpA]
    simp [G.loopless.irrefl a0, hna0b, hna0c]
  have hdAb : degC G A b = (if G.Adj b c then 1 else 0) := by
    rw [hexpA]
    have h1 : ¬ G.Adj b a0 := fun h => hna0b h.symm
    simp only [h1, G.loopless.irrefl b, if_false, zero_add]
  have hdAc : degC G A c = (if G.Adj b c then 1 else 0) := by
    rw [hexpA]
    have h1 : ¬ G.Adj c a0 := fun h => hna0c h.symm
    have h2 : (if G.Adj c b then (1 : ℕ) else 0) = (if G.Adj b c then 1 else 0) := by
      by_cases h : G.Adj b c
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (fun hh => h hh.symm)]
    simp only [h1, G.loopless.irrefl c, if_false, zero_add, h2, add_zero]
  set eA2 : ℕ := ∑ a ∈ A, degC G A a with heA2def
  set EAB : ℕ := ∑ b ∈ B, degC G A b with hEABdef
  have hsumA : ∑ a ∈ A, degC G C1 a = 6 := by
    rw [Finset.sum_const_nat (fun a ha => hd2A a ha), hA3]
  have hident : eA2 + EAB = 6 := by
    have h1 : ∀ a ∈ A, degC G C1 a = degC G A a + degC G B a := by
      intro a ha
      rw [degC_split hAsub a, ← hBdef]
    have h2 : ∑ a ∈ A, degC G C1 a = eA2 + EAB := by
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← heA2def,
        degC_swap G A B, ← hEABdef]
    rw [← h2]; exact hsumA
  have heA2val : eA2 = 2 * (if G.Adj b c then 1 else 0) := by
    have h1 : eA2 = degC G A a0 + degC G A b + degC G A c := by
      rw [heA2def, hAeq, Finset.sum_insert (by simp [ha0b, ha0c]),
        Finset.sum_insert (by simp [hbc]), Finset.sum_singleton]
      ring
    rw [h1, hdAa0, hdAb, hdAc]
    ring
  set eB2 : ℕ := ∑ b ∈ B, degC G B b with heB2def
  have hSumB : ∑ b ∈ B, degC G C1 b = eB2 + EAB := by
    have h1 : ∀ b ∈ B, degC G C1 b = degC G B b + degC G A b := by
      intro b hb
      rw [degC_split hAsub b, ← hBdef]
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← heB2def, ← hEABdef]
  have hSumB12 : 12 ≤ ∑ b ∈ B, degC G C1 b := by
    have h := Finset.sum_le_sum (s := B) (f := fun _ => (3 : ℕ))
      (g := fun b => degC G C1 b) (fun b hb => hd3B b (hBsub hb) (hnotA b hb))
    have h3 : ∑ b ∈ B, (3 : ℕ) = B.card * 3 := Finset.sum_const_nat (fun y _ => rfl)
    rw [h3, hB4] at h
    omega
  have heB2le : eB2 ≤ 12 := by
    have h1 : ∀ b ∈ B, degC G B b ≤ 3 := by
      intro b hb
      have h := degC_le_pred (G := G) (B := B) hb
      rw [hB4] at h; exact h
    have h := Finset.sum_le_sum (s := B) (f := fun b => degC G B b)
      (g := fun _ => (3 : ℕ)) h1
    have h3 : ∑ b ∈ B, (3 : ℕ) = B.card * 3 := Finset.sum_const_nat (fun y _ => rfl)
    rw [h3, hB4] at h
    rw [heB2def]; omega
  have hEvenB : ∃ m : ℕ, eB2 = 2 * m := by
    obtain ⟨m, hm⟩ := even_sum_degC G B
    exact ⟨m, by rw [heB2def]; exact hm⟩
  have heA2le2 : eA2 ≤ 2 := by
    rw [heA2val]
    split_ifs <;> omega
  have hexB : ∃ x ∈ A, ∃ y ∈ B, G.Adj x y := by
    have hpos : 0 < EAB := by omega
    have hne : ∃ b ∈ B, 0 < degC G A b := by
      by_contra hcon
      have h0 : ∀ b ∈ B, degC G A b = 0 := by
        intro b hb
        by_contra h
        exact hcon ⟨b, hb, Nat.pos_of_ne_zero h⟩
      have hsum := Finset.sum_eq_zero h0
      rw [← hEABdef] at hsum
      omega
    obtain ⟨b, hbB, hbpos⟩ := hne
    obtain ⟨x, hxA, hxb⟩ := exists_adj_of_degC_pos hbpos
    exact ⟨x, hxA, b, hbB, hxb.symm⟩
  have hne10 : eB2 ≠ 10 :=
    eB2_ne_ten_B (G := G) C1 A B hAsub hA3 hBdef hB4 hd3B hnd (by
      rw [← hEABdef]; omega)
  have hne12 : eB2 ≠ 12 :=
    eB2_ne_twelve_B (G := G) C1 A B hAsub hBdef hB4 hnd hexB
  by_cases hbcA : G.Adj b c
  · -- ## case `e(A) = 1`: the isolated vertex `a0` is the witness
    have heA2v : eA2 = 2 := by rw [heA2val, if_pos hbcA]
    have hEABv : EAB = 4 := by omega
    have heB2ge8 : 8 ≤ eB2 := by
      have h := hSumB12
      rw [hSumB] at h
      omega
    have heB2eq8 : eB2 = 8 := by
      obtain ⟨m, hm⟩ := hEvenB
      omega
    have hsumB12 : ∑ y ∈ B, degC G C1 y = 12 := by
      rw [hSumB, heB2eq8, hEABv]
    have hall3 : ∀ y ∈ B, degC G C1 y = 3 :=
      all3_of_sum12 (G := G) C1 A B hBdef hB4 hd3B hsumB12
    have hisoa0 : ∀ w ∈ A, w ≠ a0 → ¬ G.Adj a0 w := by
      intro w hw hne
      rw [hAeq] at hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact absurd rfl hne
      · exact hna0b
      · exact hna0c
    have ht0 : ∃ x ∈ C1.erase a0, G.Adj a0 x ∧ degC G C1 x = 3 :=
      hit_of_all3 (G := G) C1 A B hBdef hd2A a0 ha0A hisoa0 hall3
    have hbA : b ∈ A := by rw [hAeq]; simp
    have hcA : c ∈ A := by rw [hAeq]; simp
    have hedge0 : ∃ u v, u ∈ (A.erase a0) ∪ (G.neighborFinset a0 ∩ C1) ∧
        v ∈ (A.erase a0) ∪ (G.neighborFinset a0 ∩ C1) ∧ G.Adj u v := by
      refine ⟨b, c, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨ha0b.symm, hbA⟩),
        Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨ha0c.symm, hcA⟩), hbcA⟩
    have hD := goodA_of_data (G := G) C1 A hcard7 hconn hAsub hA3 hd2A hd3B hB4
      a0 ha0A hisoa0 ht0 (fun hcardD =>
        hedge_of_union_edge (G := G) C1 A hcard7 hAsub hA3 hd2A hd3B a0 ha0A hisoa0 hedge0 hcardD)
    exact ⟨a0, ha0A, hD⟩
  · -- ## case `e(A) = 0`
    have heA2v : eA2 = 0 := by rw [heA2val, if_neg hbcA]
    have hEABv : EAB = 6 := by omega
    have hnoAedges : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := by
      intro x hx y hy hx0
      rw [hAeq] at hx hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy
      · rw [hx, hy] at hx0; exact G.loopless.irrefl _ hx0
      · rw [hx, hy] at hx0; exact hna0b hx0
      · rw [hx, hy] at hx0; exact hna0c hx0
      · rw [hx, hy] at hx0; exact hna0b hx0.symm
      · rw [hx, hy] at hx0; exact G.loopless.irrefl _ hx0
      · rw [hx, hy] at hx0; exact hbcA hx0
      · rw [hx, hy] at hx0; exact hna0c hx0.symm
      · rw [hx, hy] at hx0; exact hbcA hx0.symm
      · rw [hx, hy] at hx0; exact G.loopless.irrefl _ hx0
    have hEAB6 : ∑ b ∈ B, degC G A b = 6 := by rw [← hEABdef]; exact hEABv
    have heB2ge6 : 6 ≤ eB2 := by
      have h := hSumB12
      rw [hSumB, hEABv] at h
      omega
    have hcases : eB2 = 6 ∨ eB2 = 8 := by
      obtain ⟨m, hm⟩ := hEvenB
      omega
    rcases hcases with h6 | h8
    · -- ## case `e(B) = 3`: `eB2 = 6`
      have hsum12 : ∑ y ∈ B, degC G C1 y = 12 := by rw [hSumB, h6, hEABv]
      have hall3 : ∀ y ∈ B, degC G C1 y = 3 :=
        all3_of_sum12 (G := G) C1 A B hBdef hB4 hd3B hsum12
      obtain ⟨a, haA, u, v, hu, hv, huv⟩ :=
        ex_edge_deg2_six (G := G) C1 A hcard7 hAsub hA3 hnoAedges (by
          rw [← hBdef, ← hEABdef]; omega)
      have hisoa : ∀ w ∈ A, w ≠ a → ¬ G.Adj a w :=
        fun w hw _ hadj => hnoAedges a haA w hw hadj
      have ht_a : ∃ x ∈ C1.erase a, G.Adj a x ∧ degC G C1 x = 3 :=
        hit_of_all3 (G := G) C1 A B hBdef hd2A a haA hisoa hall3
      have hD := goodA_of_data (G := G) C1 A hcard7 hconn hAsub hA3 hd2A hd3B hB4
        a haA hisoa ht_a (fun hcardD =>
          hedge_of_union_edge (G := G) C1 A hcard7 hAsub hA3 hd2A hd3B a haA hisoa
            ⟨u, v, hu, hv, huv⟩ hcardD)
      exact ⟨a, haA, hD⟩
    · -- ## case `e(B) = 4`: `eB2 = 8`
      have hsum14 : ∑ y ∈ B, degC G C1 y = 14 := by rw [hSumB, h8, hEABv]
      obtain ⟨a, haA, hx3, hedge⟩ :=
        good_of_eB8 (G := G) C1 A hcard7 hAsub hA3 hd2A hd3B hnd hnoAedges hB4 hsum14 hEAB6
      have hisoa : ∀ w ∈ A, w ≠ a → ¬ G.Adj a w :=
        fun w hw _ hadj => hnoAedges a haA w hw hadj
      have ht_a : ∃ x ∈ C1.erase a, G.Adj a x ∧ degC G C1 x = 3 := by
        obtain ⟨x, hx, hx3'⟩ := hx3
        obtain ⟨hxN, hxC⟩ := Finset.mem_inter.mp hx
        have hadj : G.Adj a x := (G.mem_neighborFinset a x).mp hxN
        have hxa : x ≠ a := fun h => G.loopless.irrefl a (h ▸ hadj)
        exact ⟨x, Finset.mem_erase.mpr ⟨hxa, hxC⟩, hadj, hx3'⟩
      have hedge' : (Finset.univ.filter (fun z : V => z ∈ C1.erase a ∧
            degC G (C1.erase a) z = 2)).card = 4 →
          ∃ z1 z2, z1 ∈ C1.erase a ∧ z2 ∈ C1.erase a ∧
            degC G (C1.erase a) z1 = 2 ∧ degC G (C1.erase a) z2 = 2 ∧ G.Adj z1 z2 := by
        intro hcardD
        have hall3x := deg3_of_cardD4 (G := G) C1 A hcard7 hAsub hA3 hd2A hd3B a haA hisoa hcardD
        exact hedge_of_union_edge (G := G) C1 A hcard7 hAsub hA3 hd2A hd3B a haA hisoa
          (hedge hall3x) hcardD
      have hD := goodA_of_data (G := G) C1 A hcard7 hconn hAsub hA3 hd2A hd3B hB4
        a haA hisoa ht_a hedge'
      exact ⟨a, haA, hD⟩

/-- **(S)**, unconditionally. -/
theorem sevenB_S (G : SimpleGraph V) [DecidableRel G.Adj] : SevenB_S G :=
  fun C1 hcard7 hconn A hAsub hA3 hd2A hd3B hnd hiso =>
    sevenB_S_core G C1 A hcard7 hconn hAsub hA3 hd2A hd3B hnd hiso

/-! ## 6. Interfaces (no `(S)` hypothesis any more) -/

/-- `SevenB_e01`, unconditionally. -/
theorem sevenB_e01_uncond (G : SimpleGraph V) [DecidableRel G.Adj] : SevenB_e01 G :=
  sevenB_e01_of_S G (sevenB_S G)

/-- `h9` for all graphs on at most 9 vertices, unconditionally. -/
theorem h9_S_closed (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) :
    ∀ (u : V) (C1 : Finset V), ResidHyps G z u C1 → Fintype.card V ≤ 9 →
      ¬ RuleC G C1 u → HasHamPathFromNuCellA G C1 u :=
  h9_of_S G z (sevenB_S G)

/-- `PosaResidualMin` from `hbig` and `StepLowPath` only (no `(S)` hypothesis). -/
theorem posaResidualMin_S_closed (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    (hbig : ∀ (u : V) (C1 : Finset V), ResidHyps G z u C1 → 10 ≤ Fintype.card V →
      ¬ HasHamPathFromNuCellA G C1 u →
      (∃ w ∈ C1, PathCoversMissing G C1 u w) → RuleC G C1 u)
    (hLow : StepLowPath G z) : PosaResidualMin G z :=
  posaResidualMin_of_S G z (sevenB_S G) hbig hLow

/-- s3 window closure (`n = 9..13`) from `hbig` and `StepLowPath` only. -/
theorem delZ_s3_9to13_S_closed [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hdz : G.degree z < 3) (hn9 : 9 ≤ Fintype.card V) (hn13 : Fintype.card V ≤ 13)
    (hnot2 : ¬ IsTwoConnected G)
    (hbig : ∀ (u : V) (C1 : Finset V), ResidHyps G z u C1 → 10 ≤ Fintype.card V →
      ¬ HasHamPathFromNuCellA G C1 u →
      (∃ w ∈ C1, PathCoversMissing G C1 u w) → RuleC G C1 u)
    (hLow : StepLowPath G z) :
    IsTraceable G ∨ (6 : ℝ) ≤ Ls G :=
  delZ_s3_9to13_of_S G hConn z hrest hdz hn9 hn13 hnot2 (sevenB_S G) hbig hLow


end WOWII190
