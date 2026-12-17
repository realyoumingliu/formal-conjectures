import WOWII190.R38_S5_sockfib

set_option maxHeartbeats 4000000

/-!
# `R38_S5_red2_d4.lean` — the `Δ = 4` case of the `red2` socket is **closed**

The socket `S5_k5_sock_nobig_allbad6_red2` (`R38_S5_allbad6red.lean`) quantifies over an
abstract fibre bundle.  This file discharges it **whenever `Δ = 4`**:
`S5_k5_sock_nobig_allbad6_red2_of_delta4`.

Only a small part of the bundle is used: `Δ = 4` forces `n = 14` and `∑ |fib| = 8` with
`6` nonempty fibres of size `≤ 4`, so the fibre sizes are `(3,1,1,1,1,1)` or
`(2,2,1,1,1,1)`.

* `hdegS_lb` gives `|N(v) ∩ S| ≥ 5 - |fib i|` for `v ∈ fib i`, and `≥ 6 - |fib i|`
  when `¬ G.Adj z v`.  In particular a singleton-fibre vertex `x` with `¬ G.Adj z x`
  is adjacent to **all** of `S` (via `hfull_of_S5`);
* **Case A** (`∃ x` singleton-fibre with `¬ Adj z x`): the missed-pair count
  `∑_{v ∈ F} C(|S \ N v|, 2) ≤ 9 < 10 = C(|S|,2)` (double counting over the `10`
  pairs of `S`: see `s5_exists_pair_hits_all`) yields a pair `B ⊆ S`, `|B| = 2`, that
  every fibre vertex hits.  Then `D = {x} ∪ B` is connected (`x ~ B`, both elements),
  `R(D) ⊆ {z}`, so `|D| + |R(D)| ≤ 4`;
* **Case B** (every singleton-fibre vertex is adjacent to `z`): then `N(z)` is exactly
  the singleton-fibre vertices (card `4`), so every vertex of a non-singleton fibre is
  non-adjacent to `z` and hence has `|N(v) ∩ S| ≥ 4`.  Any singleton `u` has
  `|N(u) ∩ S| ≥ 4`; take two distinct `a, b ∈ N(u) ∩ S`.  Then `D = {u, a, b}` is
  connected and `R(D) ⊆ S \ N(u)`, so `|R(D)| ≤ 1`.

In both cases `|D| = 3` and `|D| + |R(D)| ≤ 4 = Δ`, so `cds_absurd_of_uncov`
(`R38_S5_sockfib.lean`) closes the goal.

No `sorry` / `native_decide` / new axioms.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### A double-counting pigeonhole over pairs of `S` -/

/-- If the total number of pairs of `S` missed by the vertices of `T` is `< C(|S|,2) = 10`
(with `|S| = 5`), then some pair `B ⊆ S` is hit by every vertex of `T`. -/
lemma s5_exists_pair_hits_all (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) (hS : S.card = 5)
    (hsum : ∑ v ∈ T, ((S \ G.neighborFinset v).card).choose 2 < 10) :
    ∃ B ⊆ S, B.card = 2 ∧ ∀ v ∈ T, ∃ s ∈ B, G.Adj v s := by
  classical
  let P : Finset (Finset V) := S.powersetCard 2
  have hPcard : P.card = 10 := by
    rw [Finset.card_powersetCard, hS]
    decide
  have hmiss : ∀ v : V, (P.filter (fun B => ∀ s ∈ B, ¬ G.Adj v s)).card
      = ((S \ G.neighborFinset v).card).choose 2 := by
    intro v
    have heq : P.filter (fun B => ∀ s ∈ B, ¬ G.Adj v s)
        = (S \ G.neighborFinset v).powersetCard 2 := by
      ext B
      simp only [P, Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨hBS, hB2⟩, hms⟩
        exact ⟨fun s hs => Finset.mem_sdiff.mpr
          ⟨hBS hs, fun h => hms s hs ((G.mem_neighborFinset v s).mp h)⟩, hB2⟩
      · rintro ⟨hBsub, hB2⟩
        exact ⟨⟨fun s hs => (Finset.mem_sdiff.mp (hBsub hs)).1, hB2⟩,
          fun s hs h => (Finset.mem_sdiff.mp (hBsub hs)).2 ((G.mem_neighborFinset v s).mpr h)⟩
    rw [heq, Finset.card_powersetCard]
  -- double counting: `∑_{v ∈ T} #(pairs missed by v) = ∑_{B ∈ P} #(vertices of T missing B)`
  have hdc : ∑ v ∈ T, (P.filter (fun B => ∀ s ∈ B, ¬ G.Adj v s)).card
      = ∑ B ∈ P, (T.filter (fun v => ∀ s ∈ B, ¬ G.Adj v s)).card := by
    have hstep : ∑ v ∈ T, (P.filter (fun B => ∀ s ∈ B, ¬ G.Adj v s)).card
        = ∑ v ∈ T, ∑ B ∈ P, (if (∀ s ∈ B, ¬ G.Adj v s) then (1 : ℕ) else 0) := by
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [Finset.card_filter]
    rw [hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun B _ => ?_)
    rw [Finset.card_filter]
  have hsum2 : ∑ v ∈ T, (P.filter (fun B => ∀ s ∈ B, ¬ G.Adj v s)).card < 10 := by
    have hstep : ∑ v ∈ T, (P.filter (fun B => ∀ s ∈ B, ¬ G.Adj v s)).card
        = ∑ v ∈ T, ((S \ G.neighborFinset v).card).choose 2 :=
      Finset.sum_congr rfl (fun v _ => hmiss v)
    rw [hstep]
    exact hsum
  obtain ⟨B, hBP, hB0⟩ : ∃ B ∈ P, (T.filter (fun v => ∀ s ∈ B, ¬ G.Adj v s)).card = 0 := by
    by_contra hcon
    push Not at hcon
    have hge : ∑ B ∈ P, (1 : ℕ)
        ≤ ∑ B ∈ P, (T.filter (fun v => ∀ s ∈ B, ¬ G.Adj v s)).card :=
      Finset.sum_le_sum (fun B hB => Nat.one_le_iff_ne_zero.mpr (hcon B hB))
    rw [Finset.sum_const, smul_eq_mul, mul_one, hPcard] at hge
    omega
  obtain ⟨hBS, hB2⟩ := Finset.mem_powersetCard.mp hBP
  refine ⟨B, hBS, hB2, fun v hv => ?_⟩
  have hne : ¬ (∀ s ∈ B, ¬ G.Adj v s) := by
    intro h
    have hmem : v ∈ T.filter (fun v => ∀ s ∈ B, ¬ G.Adj v s) :=
      Finset.mem_filter.mpr ⟨hv, h⟩
    have h0 : T.filter (fun v => ∀ s ∈ B, ¬ G.Adj v s) = ∅ :=
      Finset.card_eq_zero.mp hB0
    rw [h0] at hmem
    exact Finset.notMem_empty v hmem
  push Not at hne
  exact hne

/-! ### The `Δ = 4` case of the `red2` socket -/

theorem S5_k5_sock_nobig_allbad6_red2_of_delta4 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (Δ : ℕ) (hΔ4 : 4 ≤ Δ) (hΔ7 : Δ ≤ 7)
    (hn : Fintype.card V = 10 + Δ)
    (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v)
    (hdz : G.degree z < 5) (hLs : Ls G < 10)
    (S : Finset V) (hzS : z ∉ S) (hScard : S.card = 5)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 6)
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hΔeq : Δ = 4) :
    S5_k5_sock_nobig_allbad6_red2 G hConn z Δ hΔ4 hΔ7 hn hrest hdz hLs S hzS hScard f hf hno := by
  classical
  intro hΔ7' fib hfib_disj hunion_eq hdisj_zS hsum_fib hpart hfib_pos hdegS_lb hfull_of_S5
    hS_sub_cov hbig hzw_pos hnohub hΔ6 hnot1 hnot2b hnot3
  -- ## 0.  cardinality facts
  have hsum8 : ∑ i : Fin 6, (fib i).card = 8 := by
    have h := hsum_fib
    rw [hΔeq] at h
    simpa using h
  have hfib_notZS : ∀ (i : Fin 6), ∀ v ∈ fib i, v ≠ z ∧ v ∉ S := by
    intro i v hv
    have hmem : v ∈ Finset.univ.biUnion fib :=
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩
    have hnot := Finset.disjoint_left.mp hdisj_zS hmem
    simp only [Finset.mem_insert] at hnot
    exact ⟨fun h => hnot (Or.inl h), fun h => hnot (Or.inr h)⟩
  -- ## 1.  classification of the fibre sizes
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
  have hBsum : ∑ i ∈ BIdx, (fib i).card = BIdx.card + 2 := by
    have hsplit : ∑ i ∈ BIdx, (fib i).card + ∑ i ∈ SIdx, (fib i).card = 8 := by
      rw [← Finset.sum_union hBdisj, hBunion]
      exact hsum8
    have hSsum : ∑ i ∈ SIdx, (fib i).card = SIdx.card := by
      calc ∑ i ∈ SIdx, (fib i).card = ∑ _i ∈ SIdx, (1 : ℕ) :=
            Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2)
        _ = SIdx.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    omega
  have hBle2 : BIdx.card ≤ 2 := by
    have hge : 2 * BIdx.card ≤ ∑ i ∈ BIdx, (fib i).card := by
      calc 2 * BIdx.card = ∑ _i ∈ BIdx, (2 : ℕ) := by
            rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ i ∈ BIdx, (fib i).card :=
            Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp hi).2)
    omega
  have hBge1 : 1 ≤ BIdx.card := by
    by_contra h0
    have hB0 : BIdx = ∅ := Finset.card_eq_zero.mp (by omega)
    have hall1 : ∀ i : Fin 6, (fib i).card = 1 := by
      intro i
      have hmem : i ∈ BIdx ∪ SIdx := by rw [hBunion]; exact Finset.mem_univ i
      rcases Finset.mem_union.mp hmem with h | h
      · rw [hB0] at h
        exact absurd h (Finset.notMem_empty i)
      · exact (Finset.mem_filter.mp h).2
    have hs6 : ∑ i : Fin 6, (fib i).card = 6 := by
      calc ∑ i : Fin 6, (fib i).card = ∑ _i : Fin 6, (1 : ℕ) :=
            Finset.sum_congr rfl (fun i _ => hall1 i)
        _ = 6 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num
    omega
  have htype : (∃ i1 : Fin 6, (fib i1).card = 3 ∧ ∀ j : Fin 6, j ≠ i1 → (fib j).card = 1) ∨
      (∃ i1 i2 : Fin 6, i1 ≠ i2 ∧ (fib i1).card = 2 ∧ (fib i2).card = 2 ∧
        ∀ j : Fin 6, j ≠ i1 → j ≠ i2 → (fib j).card = 1) := by
    have hcases : BIdx.card = 1 ∨ BIdx.card = 2 := by omega
    rcases hcases with h1 | h2
    · left
      obtain ⟨i1, hi1⟩ := Finset.card_eq_one.mp h1
      refine ⟨i1, ?_, ?_⟩
      · rw [hi1] at hBsum
        simp at hBsum
        omega
      · intro j hj
        have hmem : j ∈ BIdx ∪ SIdx := by rw [hBunion]; exact Finset.mem_univ j
        rcases Finset.mem_union.mp hmem with h | h
        · rw [hi1, Finset.mem_singleton] at h
          exact absurd h hj
        · exact (Finset.mem_filter.mp h).2
    · right
      obtain ⟨i1, i2, hi12, hi⟩ := Finset.card_eq_two.mp h2
      have hm1 : i1 ∈ BIdx := by rw [hi]; exact Finset.mem_insert_self _ _
      have hm2 : i2 ∈ BIdx := by
        rw [hi]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hc1 : 2 ≤ (fib i1).card := (Finset.mem_filter.mp hm1).2
      have hc2 : 2 ≤ (fib i2).card := (Finset.mem_filter.mp hm2).2
      have hsum4 : (fib i1).card + (fib i2).card = 4 := by
        rw [hi] at hBsum
        rw [Finset.sum_pair hi12, Finset.card_pair hi12] at hBsum
        omega
      have he1 : (fib i1).card = 2 := by omega
      have he2 : (fib i2).card = 2 := by omega
      refine ⟨i1, i2, hi12, he1, he2, ?_⟩
      intro j hj1 hj2
      have hmem : j ∈ BIdx ∪ SIdx := by rw [hBunion]; exact Finset.mem_univ j
      rcases Finset.mem_union.mp hmem with h | h
      · rw [hi, Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h
        · exact absurd h hj1
        · exact absurd h hj2
      · exact (Finset.mem_filter.mp h).2
  -- ## 2.  per-fibre bound on the number of missed pairs
  have hm_le : ∀ (i : Fin 6), ∀ v ∈ fib i,
      (S \ G.neighborFinset v).card ≤ (fib i).card := by
    intro i v hv
    have hc : (S \ G.neighborFinset v).card
        = S.card - (G.neighborFinset v ∩ S).card := Finset.card_sdiff
    have hd : 5 - (fib i).card ≤ (G.neighborFinset v ∩ S).card := (hdegS_lb i v hv).1
    have hk : (fib i).card ≤ 4 := hbig i
    omega
  have hpt : ∀ i : Fin 6, ∑ v ∈ fib i, ((S \ G.neighborFinset v).card).choose 2
      ≤ (fib i).card * ((fib i).card).choose 2 := by
    intro i
    calc ∑ v ∈ fib i, ((S \ G.neighborFinset v).card).choose 2
        ≤ ∑ _v ∈ fib i, (((fib i).card).choose 2) :=
          Finset.sum_le_sum (fun v hv => Nat.choose_le_choose 2 (hm_le i v hv))
      _ = (fib i).card * ((fib i).card).choose 2 := by
          rw [Finset.sum_const, smul_eq_mul]
  have hnum : ∑ i : Fin 6, (fib i).card * ((fib i).card).choose 2 ≤ 9 := by
    rcases htype with ⟨i1, h3, h1s⟩ | ⟨i1, i2, hi12, h2a, h2b, h1s⟩
    · have hval : ∀ j : Fin 6, (fib j).card * ((fib j).card).choose 2
          = if j = i1 then 9 else 0 := by
        intro j
        by_cases hj : j = i1
        · subst hj; rw [h3]; norm_num
        · rw [if_neg hj, h1s j hj]; norm_num
      have heq : ∑ i : Fin 6, (fib i).card * ((fib i).card).choose 2 = 9 := by
        rw [Finset.sum_congr rfl (fun i _ => hval i), Finset.sum_ite_eq']
        simp
      rw [heq]
    · have hval : ∀ j : Fin 6, (fib j).card * ((fib j).card).choose 2
          = if j = i1 then 2 else if j = i2 then 2 else 0 := by
        intro j
        by_cases h1 : j = i1
        · subst h1; rw [h2a]; norm_num
        · by_cases h2 : j = i2
          · subst h2; rw [h2b]; norm_num
          · rw [if_neg h1, if_neg h2, h1s j h1 h2]; norm_num
      have hsplit : ∀ i : Fin 6,
          (if i = i1 then (2 : ℕ) else if i = i2 then 2 else 0)
            = (if i = i1 then (2 : ℕ) else 0) + (if i = i2 then 2 else 0) := by
        intro i
        by_cases h1 : i = i1
        · subst h1
          simp [hi12]
        · by_cases h2 : i = i2
          · subst h2
            simp [h1]
          · simp [h1, h2]
      have heq : ∑ i : Fin 6, (fib i).card * ((fib i).card).choose 2 = 4 := by
        rw [Finset.sum_congr rfl (fun i _ => hval i)]
        rw [Finset.sum_congr rfl (fun i _ => hsplit i)]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
        simp
      rw [heq]
      norm_num
  have hFlt : ∑ v ∈ Finset.univ.biUnion fib, ((S \ G.neighborFinset v).card).choose 2 < 10 := by
    rw [Finset.sum_biUnion hfib_disj]
    calc ∑ i : Fin 6, ∑ v ∈ fib i, ((S \ G.neighborFinset v).card).choose 2
        ≤ ∑ i : Fin 6, (fib i).card * ((fib i).card).choose 2 :=
          Finset.sum_le_sum (fun i _ => hpt i)
      _ ≤ 9 := hnum
      _ < 10 := by omega
  -- ## 3.  case split
  by_cases hCaseA : ∃ (i : Fin 6), i ∈ SIdx ∧ ∃ x ∈ fib i, ¬ G.Adj z x
  · -- ### Case A: a singleton-fibre vertex `x` with `¬ Adj z x`
    obtain ⟨i0, hi0S, x, hx, hxnz⟩ := hCaseA
    have hi0card : (fib i0).card = 1 := (Finset.mem_filter.mp hi0S).2
    have hx_nS : x ∉ S := (hfib_notZS i0 x hx).2
    have hnx5 : (G.neighborFinset x ∩ S).card = 5 := by
      have h2 : 6 - (fib i0).card ≤ (G.neighborFinset x ∩ S).card :=
        (hdegS_lb i0 x hx).2 hxnz
      rw [hi0card] at h2
      have hle : (G.neighborFinset x ∩ S).card ≤ 5 := by
        calc (G.neighborFinset x ∩ S).card ≤ S.card :=
              Finset.card_le_card Finset.inter_subset_right
          _ = 5 := hScard
      omega
    have hx_all : ∀ s ∈ S, G.Adj x s := hfull_of_S5 x hnx5
    obtain ⟨B, hBS, hB2, hBhit⟩ :=
      s5_exists_pair_hits_all G S (Finset.univ.biUnion fib) hScard hFlt
    let D : Finset V := insert x B
    have hxD : x ∉ B := fun h => hx_nS (hBS h)
    have hDcard : D.card = 3 := by
      dsimp only [D]
      rw [Finset.card_insert_of_notMem hxD, hB2]
    have hDconn : (G.induce (D : Set V)).Connected :=
      connected_insert_star G x B (fun s hs => hx_all s (hBS hs))
    have hRsub : (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v) ⊆ {z} := by
      intro v hv
      have hvD : v ∉ D := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
      have hvmiss : ∀ u ∈ D, ¬ G.Adj u v := (Finset.mem_filter.mp hv).2
      rw [Finset.mem_singleton]
      rcases hpart v with hvz | hvS | ⟨i, hvi⟩
      · exact hvz
      · exfalso
        exact hvmiss x (Finset.mem_insert_self _ _) (hx_all v hvS)
      · exfalso
        obtain ⟨s, hsB, hsv⟩ :=
          hBhit v (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hvi⟩)
        exact hvmiss s (Finset.mem_insert_of_mem hsB) hsv.symm
    have hDc : D.card
        + ((Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)).card ≤ Δ := by
      have hcard1 : ((Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)).card ≤ 1 := by
        calc ((Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)).card
            ≤ ({z} : Finset V).card := Finset.card_le_card hRsub
          _ = 1 := Finset.card_singleton z
      omega
    exact cds_absurd_of_uncov G hConn Δ hn hLs D ⟨x, Finset.mem_insert_self _ _⟩ hDconn hDc
  · -- ### Case B: every singleton-fibre vertex is adjacent to `z`
    have hBsing : ∀ (i : Fin 6), i ∈ SIdx → ∀ x ∈ fib i, G.Adj z x := by
      intro i hi x hx
      by_contra hcon
      exact hCaseA ⟨i, hi, x, hx, hcon⟩
    have hSingVcard : (SIdx.biUnion fib).card = SIdx.card := by
      rw [Finset.card_biUnion (hfib_disj.subset (Finset.subset_univ SIdx))]
      calc ∑ i ∈ SIdx, (fib i).card = ∑ _i ∈ SIdx, (1 : ℕ) :=
            Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2)
        _ = SIdx.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    have hSingVsub : SIdx.biUnion fib ⊆ G.neighborFinset z := by
      intro v hv
      obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp hv
      exact (G.mem_neighborFinset z v).mpr (hBsing i hi v hvi)
    have hSle4 : SIdx.card ≤ 4 := by
      have h := Finset.card_le_card hSingVsub
      rw [hSingVcard, G.card_neighborFinset_eq_degree] at h
      omega
    have hS4 : SIdx.card = 4 := by omega
    have hNz_eq : G.neighborFinset z = SIdx.biUnion fib := by
      refine (Finset.eq_of_subset_of_card_le hSingVsub ?_).symm
      rw [hSingVcard, hS4, G.card_neighborFinset_eq_degree]
      omega
    have htype2 : ∃ i1 i2 : Fin 6, i1 ≠ i2 ∧ (fib i1).card = 2 ∧ (fib i2).card = 2 ∧
        ∀ j : Fin 6, j ≠ i1 → j ≠ i2 → (fib j).card = 1 := by
      rcases htype with ⟨i1, h3, h1s⟩ | h
      · exfalso
        have hi1B : i1 ∈ BIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ i1, by omega⟩
        have hBeq : BIdx = {i1} := by
          ext j
          simp only [BIdx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hj
            by_contra hne
            rw [h1s j hne] at hj
            omega
          · rintro rfl
            omega
        have : BIdx.card = 1 := by rw [hBeq]; simp
        omega
      · exact h
    -- pick a singleton-fibre vertex `u`
    have hSIdxne : SIdx.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i0, hi0⟩ := hSIdxne
    have hi0card : (fib i0).card = 1 := (Finset.mem_filter.mp hi0).2
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [hi0card]; norm_num)
    have hu_notZS : u ≠ z ∧ u ∉ S := hfib_notZS i0 u hu
    have hu_z : G.Adj z u := hBsing i0 hi0 u hu
    have hnu4 : 4 ≤ (G.neighborFinset u ∩ S).card := by
      have h := (hdegS_lb i0 u hu).1
      rw [hi0card] at h
      omega
    have hgt1 : 1 < (G.neighborFinset u ∩ S).card := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt1
    have haN : G.Adj u a := (G.mem_neighborFinset u a).mp (Finset.mem_inter.mp ha).1
    have hbN : G.Adj u b := (G.mem_neighborFinset u b).mp (Finset.mem_inter.mp hb).1
    have haS : a ∈ S := (Finset.mem_inter.mp ha).2
    have hbS : b ∈ S := (Finset.mem_inter.mp hb).2
    let D : Finset V := insert u {a, b}
    have hu_nab : u ∉ ({a, b} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hu_notZS.2 (h ▸ haS), fun h => hu_notZS.2 (h ▸ hbS)⟩
    have hab2 : ({a, b} : Finset V).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]
    have hDcard : D.card = 3 := by
      dsimp only [D]
      rw [Finset.card_insert_of_notMem hu_nab, hab2]
    have hDconn : (G.induce (D : Set V)).Connected := by
      refine connected_insert_star G u ({a, b} : Finset V) ?_
      intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · exact haN
      · exact hbN
    have haD : a ∈ D := by
      dsimp only [D]
      exact Finset.mem_insert_of_mem (by simp)
    have hbD : b ∈ D := by
      dsimp only [D]
      exact Finset.mem_insert_of_mem (by simp)
    have hRsub : (Finset.univ \ D).filter (fun v => ∀ u' ∈ D, ¬ G.Adj u' v)
        ⊆ S \ G.neighborFinset u := by
      intro v hv
      have hvD : v ∉ D := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
      have hvmiss : ∀ u' ∈ D, ¬ G.Adj u' v := (Finset.mem_filter.mp hv).2
      rcases hpart v with hvz | hvS | ⟨j, hvj⟩
      · exfalso
        exact hvmiss u (Finset.mem_insert_self _ _) (by rw [hvz]; exact hu_z.symm)
      · refine Finset.mem_sdiff.mpr ⟨hvS, ?_⟩
        intro hvNu
        exact hvmiss u (Finset.mem_insert_self _ _) ((G.mem_neighborFinset u v).mp hvNu)
      · exfalso
        by_cases hjS : j ∈ SIdx
        · -- singleton fibre `j`: `v` hits one of `a, b`
          have hjcard : (fib j).card = 1 := (Finset.mem_filter.mp hjS).2
          have hdeg := (hdegS_lb j v hvj).1
          rw [hjcard] at hdeg
          have hcardm : (S \ G.neighborFinset v).card ≤ 1 := by
            have hc : (S \ G.neighborFinset v).card
                = S.card - (G.neighborFinset v ∩ S).card := Finset.card_sdiff
            omega
          by_cases h1 : a ∈ G.neighborFinset v
          · exact hvmiss a haD ((G.mem_neighborFinset v a).mp h1).symm
          · have hmem2 : b ∈ G.neighborFinset v := by
              by_contra h2
              have ha' : a ∈ S \ G.neighborFinset v := Finset.mem_sdiff.mpr ⟨haS, h1⟩
              have hb' : b ∈ S \ G.neighborFinset v := Finset.mem_sdiff.mpr ⟨hbS, h2⟩
              have hpair : ({a, b} : Finset V) ⊆ S \ G.neighborFinset v := by
                intro y hy
                simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                rcases hy with rfl | rfl
                · exact ha'
                · exact hb'
              have hc := Finset.card_le_card hpair
              rw [hab2] at hc
              omega
            exact hvmiss b hbD ((G.mem_neighborFinset v b).mp hmem2).symm
        · -- non-singleton fibre: card `2`, non-adjacent to `z`, so `|N(v) ∩ S| ≥ 4`
          obtain ⟨i1, i2, hi12, h2a, h2b, h1s⟩ := htype2
          have hj2 : (fib j).card = 2 := by
            have hmem : j ∈ BIdx := by
              have hmem : j ∈ BIdx ∪ SIdx := by rw [hBunion]; exact Finset.mem_univ j
              rcases Finset.mem_union.mp hmem with h | h
              · exact h
              · exact absurd h hjS
            have hji : j = i1 ∨ j = i2 := by
              by_contra hcon
              push Not at hcon
              have h1 := h1s j hcon.1 hcon.2
              have := (Finset.mem_filter.mp hmem).2
              omega
            rcases hji with rfl | rfl
            · exact h2a
            · exact h2b
          have hvnz : ¬ G.Adj z v := by
            intro hadj
            have hmem : v ∈ G.neighborFinset z := (G.mem_neighborFinset z v).mpr hadj
            rw [hNz_eq] at hmem
            obtain ⟨i', hi', hvi'⟩ := Finset.mem_biUnion.mp hmem
            have hcard1 : (fib i').card = 1 := (Finset.mem_filter.mp hi').2
            have hji : i' = j := by
              by_contra hne
              exact (Finset.disjoint_left.mp
                (hfib_disj (Finset.mem_univ i') (Finset.mem_univ j) hne)) hvi' hvj
            rw [hji] at hcard1
            omega
          have hdeg := (hdegS_lb j v hvj).2 hvnz
          rw [hj2] at hdeg
          have hcardm : (S \ G.neighborFinset v).card ≤ 1 := by
            have hc : (S \ G.neighborFinset v).card
                = S.card - (G.neighborFinset v ∩ S).card := Finset.card_sdiff
            omega
          by_cases h1 : a ∈ G.neighborFinset v
          · exact hvmiss a haD ((G.mem_neighborFinset v a).mp h1).symm
          · have hmem2 : b ∈ G.neighborFinset v := by
              by_contra h2
              have ha' : a ∈ S \ G.neighborFinset v := Finset.mem_sdiff.mpr ⟨haS, h1⟩
              have hb' : b ∈ S \ G.neighborFinset v := Finset.mem_sdiff.mpr ⟨hbS, h2⟩
              have hpair : ({a, b} : Finset V) ⊆ S \ G.neighborFinset v := by
                intro y hy
                simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                rcases hy with rfl | rfl
                · exact ha'
                · exact hb'
              have hc := Finset.card_le_card hpair
              rw [hab2] at hc
              omega
            exact hvmiss b hbD ((G.mem_neighborFinset v b).mp hmem2).symm
    have hDc : D.card
        + ((Finset.univ \ D).filter (fun v => ∀ u' ∈ D, ¬ G.Adj u' v)).card ≤ Δ := by
      have hcard1 : ((Finset.univ \ D).filter (fun v => ∀ u' ∈ D, ¬ G.Adj u' v)).card ≤ 1 := by
        have hcardm : (S \ G.neighborFinset u).card ≤ 1 := by
          have hc : (S \ G.neighborFinset u).card
              = S.card - (G.neighborFinset u ∩ S).card := Finset.card_sdiff
          omega
        calc ((Finset.univ \ D).filter (fun v => ∀ u' ∈ D, ¬ G.Adj u' v)).card
            ≤ (S \ G.neighborFinset u).card := Finset.card_le_card hRsub
          _ ≤ 1 := hcardm
      omega
    exact cds_absurd_of_uncov G hConn Δ hn hLs D ⟨u, Finset.mem_insert_self _ _⟩ hDconn hDc

end WOWII190
