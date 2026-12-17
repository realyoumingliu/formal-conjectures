import WOWII190.R38_S5_sockfib

set_option maxHeartbeats 4000000

/-!
# `R38_S5_red2_d6.lean` — the `Δ = 6` case of the `red2` socket is **closed**

The socket `S5_k5_sock_nobig_allbad6_red2` (`R38_S5_allbad6red.lean`) is discharged
**whenever `Δ = 6`**: `S5_k5_sock_nobig_allbad6_red2_of_delta6`.

`Δ = 6` forces `n = 16`, `∑ |fib| = 10`, `6` nonempty fibres of size `≤ 4`
(`hbig`) and (by `hnot1`) some fibre of size `≥ 4`.  Hence the fibre sizes are
exactly `(4, 2, 1, 1, 1, 1)`.

Write `M` for the union of the fibres (`|M| = 10`), `S` for the `5`-set, and for
`v ∈ M` let `a v := |N(v) ∩ S|`.  Then

* `a v ≥ 5 - |fib v|`, and `a v ≥ 6 - |fib v|` when `¬ G.Adj z v` (`hdegS_lb`);
* `∑_{v ∈ M} (5 - |fib v|) = 4·1 + 2·3 + 4·(1·4) = 26`,
  and `|{v ∈ M : ¬ z ~ v}| ≥ 10 - deg z ≥ 6` since `deg z ≤ 4`.

So `∑_{v ∈ M} a v ≥ 26 + 6 = 32`.  Double counting edges between `S` and `M` gives
`∑_{s ∈ S} |N(s) ∩ M| = ∑_{v ∈ M} a v ≥ 32 > 30 = 5·6`, hence there is `s0 ∈ S`
with `|N(s0) ∩ M| ≥ 7`.  Since `M = F₄ ⊔ F₂ ⊔ U` with `|F₄| + |F₂| = 6`, we get
`|N(s0) ∩ U| ≥ 1`: a **singleton-fibre** vertex `u` with `G.Adj s0 u`.

Now `D := {u, s0}` is connected (`u ~ s0`), and its closed neighbourhood contains

* `N(u) ∩ S` (size `a u ≥ 4`, and `= 5` when `¬ G.Adj z u`),
* `N(s0) ∩ M` (size `≥ 7`),
* `z` when `G.Adj z u`.

These three sets are pairwise disjoint (`S`, `M`, `{z}`), so
`|N(u) ∪ N(s0)| ≥ 4 + 7 + 1 = 12` when `z ~ u`, resp. `≥ 5 + 7 = 12` when
`¬ z ~ u`.  In both cases `|R(D)| ≤ 16 - 12 = 4`, so
`|D| + |R(D)| ≤ 2 + 4 = 6 = Δ` and `cds_absurd_of_uncov` closes the goal.

No `sorry` / `native_decide` / new axioms.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem S5_k5_sock_nobig_allbad6_red2_of_delta6 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (Δ : ℕ) (hΔ4 : 4 ≤ Δ) (hΔ7 : Δ ≤ 7)
    (hn : Fintype.card V = 10 + Δ)
    (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v)
    (hdz : G.degree z < 5) (hLs : Ls G < 10)
    (S : Finset V) (hzS : z ∉ S) (hScard : S.card = 5)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 6)
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hΔeq : Δ = 6) :
    S5_k5_sock_nobig_allbad6_red2 G hConn z Δ hΔ4 hΔ7 hn hrest hdz hLs S hzS hScard f hf hno := by
  classical
  intro hΔ7' fib hfib_disj hunion_eq hdisj_zS hsum_fib hpart hfib_pos hdegS_lb hfull_of_S5
    hS_sub_cov hbig hzw_pos hnohub hΔ6 hnot1 hnot2b hnot3
  -- ## 0.  basic cardinality facts
  have hcardV : Fintype.card V = 16 := by rw [hn, hΔeq]
  have hsum10 : ∑ i : Fin 6, (fib i).card = 10 := by
    have h := hsum_fib
    rw [hΔeq] at h
    simpa using h
  let M : Finset V := Finset.univ.biUnion fib
  have hM_notZS : ∀ v ∈ M, v ≠ z ∧ v ∉ S := by
    intro v hv
    obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hv
    have hnot := Finset.disjoint_left.mp hdisj_zS
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hvi⟩)
    simp only [Finset.mem_insert] at hnot
    exact ⟨fun h => hnot (Or.inl h), fun h => hnot (Or.inr h)⟩
  have hcardM : M.card = 10 := by
    have h := Finset.card_biUnion hfib_disj
    dsimp only [M]
    rw [h]
    simpa using hsum10
  -- ## 1.  classification of the fibre sizes: (4, 2, 1, 1, 1, 1)
  let BIdx : Finset (Fin 6) := Finset.univ.filter (fun i => 2 ≤ (fib i).card)
  let SIdx : Finset (Fin 6) := Finset.univ.filter (fun i => (fib i).card = 1)
  have hBunion : BIdx ∪ SIdx = Finset.univ := by
    ext i
    simp only [BIdx, SIdx, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    have := hfib_pos i
    omega
  have hBdisj : Disjoint BIdx SIdx := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [BIdx, SIdx, Finset.mem_filter] at h1 h2
    omega
  have hBS6 : BIdx.card + SIdx.card = 6 := by
    have h := congrArg Finset.card hBunion
    rw [Finset.card_union_of_disjoint hBdisj, Finset.card_univ, Fintype.card_fin] at h
    omega
  have hSsum : ∑ i ∈ SIdx, (fib i).card = SIdx.card := by
    calc ∑ i ∈ SIdx, (fib i).card = ∑ _i ∈ SIdx, (1 : ℕ) :=
          Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2)
      _ = SIdx.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
  have hBsum : ∑ i ∈ BIdx, (fib i).card = BIdx.card + 4 := by
    have hsplit : ∑ i ∈ BIdx, (fib i).card + ∑ i ∈ SIdx, (fib i).card = 10 := by
      rw [← Finset.sum_union hBdisj, hBunion]
      exact hsum10
    omega
  have hnotall3 : ¬ ∀ i : Fin 6, (fib i).card ≤ 3 := fun hall => hnot1 ⟨hΔeq, hall⟩
  push_neg at hnotall3
  obtain ⟨i1, hi1gt⟩ := hnotall3
  have hi1card : (fib i1).card = 4 := by have := hbig i1; omega
  have hi1B : i1 ∈ BIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ i1, by omega⟩
  have hBge1 : 1 ≤ BIdx.card := Finset.card_pos.mpr ⟨i1, hi1B⟩
  have hBle2 : BIdx.card ≤ 2 := by
    have hsp := Finset.add_sum_erase BIdx (fun i => (fib i).card) hi1B
    have hge : 2 * (BIdx.card - 1) ≤ ∑ i ∈ BIdx.erase i1, (fib i).card := by
      calc 2 * (BIdx.card - 1) = ∑ _i ∈ BIdx.erase i1, (2 : ℕ) := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hi1B, Nat.mul_comm]
        _ ≤ ∑ i ∈ BIdx.erase i1, (fib i).card := by
            refine Finset.sum_le_sum (fun i hi => ?_)
            exact (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
    omega
  have hBge2 : 2 ≤ BIdx.card := by
    rcases (by omega : BIdx.card = 1 ∨ BIdx.card = 2) with h1 | h2
    · exfalso
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h1
      have hij : i1 = j := Finset.mem_singleton.mp (by rw [← hj]; exact hi1B)
      have hsum5 : ∑ i ∈ BIdx, (fib i).card = 4 := by
        rw [hj, Finset.sum_singleton, ← hij]
        exact hi1card
      omega
    · omega
  have hBcard2 : BIdx.card = 2 := by omega
  have hBei1 : (BIdx.erase i1).card = 1 := by
    rw [Finset.card_erase_of_mem hi1B]; omega
  obtain ⟨i2, hi2eq⟩ := Finset.card_eq_one.mp hBei1
  have hi2mem : i2 ∈ BIdx.erase i1 := by rw [hi2eq]; exact Finset.mem_singleton_self i2
  have hi2ne : i2 ≠ i1 := (Finset.mem_erase.mp hi2mem).1
  have hi2B : i2 ∈ BIdx := (Finset.mem_erase.mp hi2mem).2
  have hsum_erase : ∑ i ∈ BIdx.erase i1, (fib i).card = (fib i2).card := by
    rw [hi2eq, Finset.sum_singleton]
  have hsum_pair : (fib i1).card + (fib i2).card = ∑ i ∈ BIdx, (fib i).card := by
    rw [← hsum_erase]
    exact Finset.add_sum_erase BIdx (fun i => (fib i).card) hi1B
  have hi2card : (fib i2).card = 2 := by omega
  have hother : ∀ j : Fin 6, j ≠ i1 → j ≠ i2 → (fib j).card = 1 := by
    intro j hj1 hj2
    have hmem : j ∈ BIdx ∪ SIdx := by rw [hBunion]; exact Finset.mem_univ j
    rcases Finset.mem_union.mp hmem with h | h
    · have hje : j ∈ BIdx.erase i1 := Finset.mem_erase.mpr ⟨hj1, h⟩
      rw [hi2eq, Finset.mem_singleton] at hje
      exact absurd hje hj2
    · exact (Finset.mem_filter.mp h).2
  -- ## 2.  per-fibre lower bound on `∑ |N(v) ∩ S|`
  have hA : ∀ i : Fin 6,
      (fib i).card * (5 - (fib i).card) + (fib i \ G.neighborFinset z).card
        ≤ ∑ v ∈ fib i, (G.neighborFinset v ∩ S).card := by
    intro i
    have hsum1 : ∑ v ∈ fib i, ((5 - (fib i).card) + (if v ∈ G.neighborFinset z then 0 else 1))
        = (fib i).card * (5 - (fib i).card) + (fib i \ G.neighborFinset z).card := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      congr 1
      have hsdiff : fib i \ G.neighborFinset z
          = (fib i).filter (fun v => v ∉ G.neighborFinset z) := by
        ext v; simp [Finset.mem_sdiff, Finset.mem_filter]
      rw [hsdiff, Finset.card_filter]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      by_cases h : v ∈ G.neighborFinset z <;> simp [h]
    rw [← hsum1]
    refine Finset.sum_le_sum (fun v hv => ?_)
    have hlb := hdegS_lb i v hv
    have hbi := hbig i
    by_cases hzv : v ∈ G.neighborFinset z
    · rw [if_pos hzv]; simpa using hlb.1
    · rw [if_neg hzv]
      have hnadj : ¬ G.Adj z v := fun h => hzv ((G.mem_neighborFinset z v).mpr h)
      have h2 := hlb.2 hnadj
      omega
  have hsumA26 : ∑ i : Fin 6, ((fib i).card * (5 - (fib i).card)) = 26 := by
    have hval : ∀ j : Fin 6, (fib j).card * (5 - (fib j).card)
        = if j = i1 then 4 else if j = i2 then 6 else 4 := by
      intro j
      by_cases h1 : j = i1
      · subst h1; simp [hi1card]
      · by_cases h2 : j = i2
        · subst h2; simp [hi2card, hi2ne]
        · simp [hother j h1 h2, h1, h2]
    have hval2 : ∀ j : Fin 6, (if j = i1 then (4:ℕ) else if j = i2 then 6 else 4)
        = (4:ℕ) + (if j = i2 then 2 else 0) := by
      intro j
      by_cases h2 : j = i2
      · subst h2; simp [hi2ne]
      · by_cases h1 : j = i1
        · subst h1; simp [h2]
        · simp [h1, h2]
    rw [Finset.sum_congr rfl (fun i _ => hval i),
        Finset.sum_congr rfl (fun i _ => hval2 i)]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
    rw [Finset.sum_ite_eq']
    simp
  have hsum_diff : ∑ i : Fin 6, (fib i \ G.neighborFinset z).card
      = (M \ G.neighborFinset z).card := by
    have hdisj' : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 6))
        (fun i => fib i \ G.neighborFinset z) := by
      intro i _ j _ hij
      change Disjoint (fib i \ G.neighborFinset z) (fib j \ G.neighborFinset z)
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact Finset.disjoint_left.mp (hfib_disj (Finset.mem_univ i) (Finset.mem_univ j) hij)
        (Finset.mem_sdiff.mp hv1).1 (Finset.mem_sdiff.mp hv2).1
    rw [← Finset.card_biUnion hdisj']
    congr 1
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff, M]
    constructor
    · rintro ⟨i, hv, hnz⟩
      exact ⟨⟨i, hv⟩, hnz⟩
    · rintro ⟨⟨i, hv⟩, hnz⟩
      exact ⟨i, hv, hnz⟩
  have hNZcard : 6 ≤ (M \ G.neighborFinset z).card := by
    have hs : (M \ G.neighborFinset z).card = M.card - (G.neighborFinset z ∩ M).card :=
      Finset.card_sdiff
    have hle : (G.neighborFinset z ∩ M).card ≤ 4 := by
      have h := Finset.card_le_card
        (Finset.inter_subset_left : G.neighborFinset z ∩ M ⊆ G.neighborFinset z)
      rw [G.card_neighborFinset_eq_degree] at h
      omega
    omega
  have hsum32 : 32 ≤ ∑ v ∈ M, (G.neighborFinset v ∩ S).card := by
    have hA_sum : ∑ i : Fin 6, ((fib i).card * (5 - (fib i).card))
        + ∑ i : Fin 6, (fib i \ G.neighborFinset z).card
        ≤ ∑ v ∈ M, (G.neighborFinset v ∩ S).card := by
      rw [← Finset.sum_add_distrib]
      dsimp only [M]
      rw [Finset.sum_biUnion hfib_disj]
      exact Finset.sum_le_sum (fun i _ => hA i)
    omega
  -- ## 3.  double counting the edges between `S` and `M`
  have hdc : ∑ v ∈ M, (G.neighborFinset v ∩ S).card
      = ∑ s ∈ S, (G.neighborFinset s ∩ M).card := by
    have h1 : ∀ v : V, (G.neighborFinset v ∩ S).card
        = ∑ s ∈ S, (if G.Adj v s then 1 else 0) := by
      intro v
      have hEq : G.neighborFinset v ∩ S = S.filter (fun s => G.Adj v s) := by
        ext s
        simp only [Finset.mem_inter, Finset.mem_filter, G.mem_neighborFinset]
        exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
      rw [hEq, Finset.card_filter]
    have h2 : ∀ s : V, (G.neighborFinset s ∩ M).card
        = ∑ v ∈ M, (if G.Adj s v then 1 else 0) := by
      intro s
      have hEq : G.neighborFinset s ∩ M = M.filter (fun v => G.Adj s v) := by
        ext v
        simp only [Finset.mem_inter, Finset.mem_filter, G.mem_neighborFinset]
        exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
      rw [hEq, Finset.card_filter]
    rw [Finset.sum_congr rfl (fun v _ => h1 v), Finset.sum_congr rfl (fun s _ => h2 s)]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun v _ => by
      by_cases h : G.Adj s v
      · rw [if_pos h.symm, if_pos h]
      · rw [if_neg (fun h' => h h'.symm), if_neg h]))
  have hex_s0 : ∃ s0 ∈ S, 7 ≤ (G.neighborFinset s0 ∩ M).card := by
    by_contra hcon
    push_neg at hcon
    have hle : ∑ s ∈ S, (G.neighborFinset s ∩ M).card ≤ ∑ s ∈ S, (6 : ℕ) :=
      Finset.sum_le_sum (fun s hs => by have := hcon s hs; omega)
    rw [Finset.sum_const, hScard, smul_eq_mul] at hle
    omega
  obtain ⟨s0, hs0S, hs0d⟩ := hex_s0
  -- ## 4.  a singleton-fibre vertex `u` adjacent to `s0`
  have hdisj12 : Disjoint (fib i1) (fib i2) :=
    hfib_disj (Finset.mem_univ i1) (Finset.mem_univ i2) hi2ne.symm
  have hunion12 : (fib i1 ∪ fib i2).card = 6 := by
    rw [Finset.card_union_of_disjoint hdisj12, hi1card, hi2card]
  let Z : Finset V := (G.neighborFinset s0 ∩ M) \ (fib i1 ∪ fib i2)
  have hZdisj : Disjoint (fib i1 ∪ fib i2) Z := by
    rw [Finset.disjoint_left]
    intro v hv hvZ
    exact (Finset.mem_sdiff.mp hvZ).2 hv
  have hZcard : 1 ≤ Z.card := by
    have hsub : G.neighborFinset s0 ∩ M ⊆ (fib i1 ∪ fib i2) ∪ Z := by
      intro v hv
      by_cases h : v ∈ fib i1 ∪ fib i2
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hv, h⟩)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hZdisj, hunion12] at hc
    omega
  obtain ⟨u, huZ⟩ := Finset.card_pos.mp (by omega : 0 < Z.card)
  have huZ' := Finset.mem_sdiff.mp huZ
  have huN : u ∈ G.neighborFinset s0 := (Finset.mem_inter.mp huZ'.1).1
  have huM : u ∈ M := (Finset.mem_inter.mp huZ'.1).2
  have hu_not12 : u ∉ fib i1 ∪ fib i2 := huZ'.2
  have hu_adj : G.Adj s0 u := (G.mem_neighborFinset s0 u).mp huN
  obtain ⟨j, _, hjf⟩ := Finset.mem_biUnion.mp huM
  have hj1 : j ≠ i1 := by
    intro h; exact hu_not12 (Finset.mem_union_left _ (h ▸ hjf))
  have hj2 : j ≠ i2 := by
    intro h; exact hu_not12 (Finset.mem_union_right _ (h ▸ hjf))
  have hjcard : (fib j).card = 1 := hother j hj1 hj2
  have hu_a4 : 4 ≤ (G.neighborFinset u ∩ S).card := by
    have h := (hdegS_lb j u hjf).1
    rw [hjcard] at h
    omega
  have hu_a5 : ¬ G.Adj z u → 5 ≤ (G.neighborFinset u ∩ S).card := by
    intro hnz
    have h := (hdegS_lb j u hjf).2 hnz
    rw [hjcard] at h
    omega
  have hu_notS : u ∉ S := (hM_notZS u huM).2
  have hu_ne_s0 : u ≠ s0 := fun h => hu_notS (h ▸ hs0S)
  -- ## 5.  `D = {u, s0}` covers all but at most `4` vertices
  let D : Finset V := insert u {s0}
  let R : Finset V := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
  let A : Finset V := G.neighborFinset u ∩ S
  let B : Finset V := G.neighborFinset s0 ∩ M
  have hBcard : 7 ≤ B.card := hs0d
  have hA4 : 4 ≤ A.card := hu_a4
  have hA5 : ¬ G.Adj z u → 5 ≤ A.card := hu_a5
  have hAdisjB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    have hvS : v ∈ S := (Finset.mem_inter.mp hvA).2
    have hvM : v ∈ M := (Finset.mem_inter.mp hvB).2
    exact (hM_notZS v hvM).2 hvS
  have hABcard : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hAdisjB
  have hDcard : D.card = 2 := by
    dsimp only [D]
    rw [Finset.card_insert_of_notMem (by simp [hu_ne_s0]), Finset.card_singleton]
  have hzA : z ∉ A := fun h => hzS (Finset.mem_inter.mp h).2
  have hzB : z ∉ B := fun h => (hM_notZS z (Finset.mem_inter.mp h).2).1 rfl
  have hRle : R.card ≤ 4 := by
    by_cases hzu : G.Adj z u
    · -- `z` is covered by `u`
      have hRsub : R ⊆ Finset.univ \ (A ∪ B ∪ {z}) := by
        intro v hv
        dsimp only [R] at hv
        obtain ⟨_, hvmiss⟩ := Finset.mem_filter.mp hv
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, ?_⟩
        intro hmem
        rcases Finset.mem_union.mp hmem with hAB | hz
        · rcases Finset.mem_union.mp hAB with h | h
          · exact hvmiss u (Finset.mem_insert_self u {s0})
              ((G.mem_neighborFinset u v).mp (Finset.mem_inter.mp h).1)
          · exact hvmiss s0 (Finset.mem_insert_of_mem (Finset.mem_singleton_self s0))
              ((G.mem_neighborFinset s0 v).mp (Finset.mem_inter.mp h).1)
        · rw [Finset.mem_singleton] at hz
          subst hz
          exact hvmiss u (Finset.mem_insert_self u {s0}) hzu.symm
      have hcard3 : (A ∪ B ∪ {z}).card = A.card + B.card + 1 := by
        have hdisjz : Disjoint (A ∪ B) {z} := by
          rw [Finset.disjoint_singleton_right]
          simp only [Finset.mem_union, not_or]
          exact ⟨hzA, hzB⟩
        rw [Finset.card_union_of_disjoint hdisjz, Finset.card_singleton, hABcard]
      have h1 := Finset.card_le_card hRsub
      have h2 : (Finset.univ \ (A ∪ B ∪ {z})).card
          = Fintype.card V - (A ∪ B ∪ {z}).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      omega
    · -- `¬ z ~ u`: then `a u = 5`
      have hA5' : A.card = 5 := by
        have h := hA5 hzu
        have hle : A.card ≤ 5 := by
          have h' := Finset.card_le_card (Finset.inter_subset_right : A ⊆ S)
          rw [hScard] at h'
          exact h'
        omega
      have hRsub : R ⊆ Finset.univ \ (A ∪ B) := by
        intro v hv
        dsimp only [R] at hv
        obtain ⟨_, hvmiss⟩ := Finset.mem_filter.mp hv
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, ?_⟩
        intro hmem
        rcases Finset.mem_union.mp hmem with h | h
        · exact hvmiss u (Finset.mem_insert_self u {s0})
            ((G.mem_neighborFinset u v).mp (Finset.mem_inter.mp h).1)
        · exact hvmiss s0 (Finset.mem_insert_of_mem (Finset.mem_singleton_self s0))
            ((G.mem_neighborFinset s0 v).mp (Finset.mem_inter.mp h).1)
      have h1 := Finset.card_le_card hRsub
      have h2 : (Finset.univ \ (A ∪ B)).card = Fintype.card V - (A ∪ B).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      omega
  -- ## 6.  close with `cds_absurd_of_uncov`
  have hDne : D.Nonempty := ⟨u, Finset.mem_insert_self u {s0}⟩
  have hDconn : (G.induce (D : Set V)).Connected := by
    dsimp only [D]
    refine connected_insert_star G u {s0} ?_
    intro s hs
    rw [Finset.mem_singleton] at hs
    rw [hs]
    exact hu_adj.symm
  have hDc : D.card + R.card ≤ Δ := by
    rw [hΔeq]; omega
  exact cds_absurd_of_uncov G hConn Δ hn hLs D hDne hDconn hDc

end WOWII190
