import WOWII190.R38_S5_sockfib

set_option maxHeartbeats 4000000

/-!
# `R38_S5_red2_d5.lean` — the `Δ = 5` case of the `red2` socket, reduced to
# "all `|N(s) ∩ M| ≤ 6`"

The socket `S5_k5_sock_nobig_allbad6_red2` (`R38_S5_allbad6red.lean`) at `Δ = 5`:

* `Δ = 5` forces `n = 15`, `∑ |fib| = 9`, `6` nonempty fibres of size `≤ 4` (`hbig`) and
  (by `hnot2b`) some fibre of size `≥ 4`, hence the fibre sizes are exactly
  `(4, 1, 1, 1, 1, 1)`: one `4`-fibre and **five singletons**;
* `deg z ≤ 4 < 5 = |U|` (with `U` the set of singleton-fibre vertices), so some
  `u ∈ U` satisfies `¬ G.Adj z u`; `hdegS_lb` then gives `|N(u) ∩ S| ≥ 5`, i.e.
  `N(u) ⊇ S`: **`u` is adjacent to all of `S`**;
* if `d_M(s) := |N(s) ∩ M| ≥ 7` for some `s ∈ S` (where `M := ⋃ fib` is the set of
  fibre vertices, `|M| = 9`), then `D := {u, s}` is connected (`u ~ s`) and its closed
  neighbourhood contains `N(u) ∩ S = S` (size `5`) and `N(s) ∩ M` (size `≥ 7`); these
  are disjoint (`S ∩ M = ∅`), so `|R(D)| ≤ 15 - 12 = 3`, `|D| + |R(D)| ≤ 2 + 3 = 5 = Δ`,
  and `cds_absurd_of_uncov` closes the goal.

Hence the **reduced `Δ = 5` socket** `S5_k5_sock_nobig_allbad6_red2_d5`:
the same bundle plus `∃ s ∈ S, 7 ≤ |N(s) ∩ (⋃ fib)|`, is **proved** here
(`S5_k5_sock_nobig_allbad6_red2_d5_proved`).

The complementary case — `Δ = 5` and `∀ s ∈ S, |N(s) ∩ (⋃ fib)| ≤ 6` — stays open
(z3: in that regime no pair `{u, s}` need work; connected **triples** `D` with
`|closedN(D)| ≥ 13` exist in every model, e.g. `{s, w, u}` with `w ∈ F₄`, `u ∈ U`).

No `sorry` / `native_decide` / new axioms.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `S5_k5_sock_nobig_allbad6_red2` at `Δ = 5`, with the extra hypothesis
`∃ s ∈ S, 7 ≤ |N(s) ∩ M|` (`M = ⋃ fib`). -/
def S5_k5_sock_nobig_allbad6_red2_d5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (Δ : ℕ) (hΔ4 : 4 ≤ Δ) (hΔ7 : Δ ≤ 7)
    (hn : Fintype.card V = 10 + Δ)
    (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v)
    (hdz : G.degree z < 5) (hLs : Ls G < 10)
    (S : Finset V) (hzS : z ∉ S) (hScard : S.card = 5)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 6)
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    Prop :=
  ∀
    (hΔ7' : Δ ≤ 7)
    (fib : Fin 6 → Finset V)
    (hfib_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 6)) fib)
    (hunion_eq : Finset.univ.biUnion fib ∪ insert z S = Finset.univ)
    (hdisj_zS : Disjoint (Finset.univ.biUnion fib) (insert z S))
    (hsum_fib : ∑ i, (fib i).card = 4 + Δ)
    (hpart : ∀ (v : V), v = z ∨ v ∈ S ∨ ∃ i, v ∈ fib i)
    (hfib_pos : ∀ (i : Fin 6), 1 ≤ (fib i).card)
    (hdegS_lb : ∀ (i : Fin 6), ∀ v ∈ fib i, 5 - (fib i).card ≤ (G.neighborFinset v ∩ S).card ∧ (¬G.Adj z v → 6 - (fib i).card ≤ (G.neighborFinset v ∩ S).card))
    (hfull_of_S5 : ∀ (v : V), (G.neighborFinset v ∩ S).card = 5 → ∀ s ∈ S, G.Adj v s)
    (hS_sub_cov : ∀ S' ⊆ S, ∀ (v : V), 6 ≤ S'.card + (G.neighborFinset v ∩ S).card → ∃ s ∈ S', G.Adj s v)
    (hbig : ∀ (i : Fin 6), (fib i).card ≤ 4)
    (hzw_pos : ∃ j : Fin 6, (fib j).card = 1 ∧ ∃ w ∈ fib j, G.Adj z w)
    (hnohub : ¬ ∃ j₁ : Fin 6, (fib j₁).card = 1 ∧ ∃ w₁ ∈ fib j₁,
        (∀ s ∈ S, G.Adj w₁ s) ∧ G.Adj z w₁)
    (hΔ6 : Δ ≤ 6)
    (hnot1 : ¬ (Δ = 6 ∧ ∀ i : Fin 6, (fib i).card ≤ 3))
    (hnot2b : ¬ (Δ = 5 ∧ ∀ i : Fin 6, (fib i).card ≤ 3))
    (hnot3 : ¬ (Δ = 6 ∧ S5_k5_sxCovered G z S fib))
    (hDM : ∃ s ∈ S, 7 ≤ (G.neighborFinset s ∩ (Finset.univ.biUnion fib)).card)
    (hΔeq5 : Δ = 5)
  , False

theorem S5_k5_sock_nobig_allbad6_red2_d5_proved (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (Δ : ℕ) (hΔ4 : 4 ≤ Δ) (hΔ7 : Δ ≤ 7)
    (hn : Fintype.card V = 10 + Δ)
    (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v)
    (hdz : G.degree z < 5) (hLs : Ls G < 10)
    (S : Finset V) (hzS : z ∉ S) (hScard : S.card = 5)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 6)
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    S5_k5_sock_nobig_allbad6_red2_d5 G hConn z Δ hΔ4 hΔ7 hn hrest hdz hLs S hzS hScard f hf hno := by
  classical
  intro hΔ7' fib hfib_disj hunion_eq hdisj_zS hsum_fib hpart hfib_pos hdegS_lb hfull_of_S5
    hS_sub_cov hbig hzw_pos hnohub hΔ6 hnot1 hnot2b hnot3 hDM hΔeq5
  -- ## 0.  cardinality facts
  have hcardV : Fintype.card V = 15 := by rw [hn, hΔeq5]
  have hsum9 : ∑ i : Fin 6, (fib i).card = 9 := by
    have h := hsum_fib
    rw [hΔeq5] at h
    simpa using h
  let M : Finset V := Finset.univ.biUnion fib
  have hM_notZS : ∀ v ∈ M, v ≠ z ∧ v ∉ S := by
    intro v hv
    obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hv
    have hnot := Finset.disjoint_left.mp hdisj_zS
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hvi⟩)
    simp only [Finset.mem_insert] at hnot
    exact ⟨fun h => hnot (Or.inl h), fun h => hnot (Or.inr h)⟩
  -- ## 1.  classification: `(4, 1, 1, 1, 1, 1)`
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
  have hBsum : ∑ i ∈ BIdx, (fib i).card = BIdx.card + 3 := by
    have hsplit : ∑ i ∈ BIdx, (fib i).card + ∑ i ∈ SIdx, (fib i).card = 9 := by
      rw [← Finset.sum_union hBdisj, hBunion]
      exact hsum9
    omega
  have hnotall3 : ¬ ∀ i : Fin 6, (fib i).card ≤ 3 := fun hall => hnot2b ⟨hΔeq5, hall⟩
  push_neg at hnotall3
  obtain ⟨i1, hi1gt⟩ := hnotall3
  have hi1card : (fib i1).card = 4 := by have := hbig i1; omega
  have hi1B : i1 ∈ BIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ i1, by omega⟩
  have hBeq : BIdx = {i1} := by
    have hsp := Finset.add_sum_erase BIdx (fun i => (fib i).card) hi1B
    have hge : 2 * (BIdx.card - 1) ≤ ∑ i ∈ BIdx.erase i1, (fib i).card := by
      calc 2 * (BIdx.card - 1) = ∑ _i ∈ BIdx.erase i1, (2 : ℕ) := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hi1B, Nat.mul_comm]
        _ ≤ ∑ i ∈ BIdx.erase i1, (fib i).card := by
            refine Finset.sum_le_sum (fun i hi => ?_)
            exact (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
    have h1 : 1 ≤ BIdx.card := Finset.card_pos.mpr ⟨i1, hi1B⟩
    have hcard1 : BIdx.card = 1 := by omega
    have hcard_erase : (BIdx.erase i1).card = 0 := by
      rw [Finset.card_erase_of_mem hi1B]; omega
    have herase : BIdx.erase i1 = ∅ := Finset.card_eq_zero.mp hcard_erase
    ext j
    simp only [Finset.mem_singleton]
    constructor
    · intro hj
      by_contra hne
      have : j ∈ BIdx.erase i1 := Finset.mem_erase.mpr ⟨hne, hj⟩
      rw [herase] at this
      exact Finset.notMem_empty j this
    · rintro rfl
      exact hi1B
  have hother : ∀ j : Fin 6, j ≠ i1 → (fib j).card = 1 := by
    intro j hj
    have hmem : j ∈ BIdx ∪ SIdx := by rw [hBunion]; exact Finset.mem_univ j
    rcases Finset.mem_union.mp hmem with h | h
    · rw [hBeq, Finset.mem_singleton] at h
      exact absurd h hj
    · exact (Finset.mem_filter.mp h).2
  -- ## 2.  the `5` singleton-fibre vertices
  let J : Finset (Fin 6) := Finset.univ.erase i1
  have hJcard : J.card = 5 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i1), Finset.card_univ, Fintype.card_fin]
  have hTcard : (J.biUnion fib).card = 5 := by
    rw [Finset.card_biUnion (hfib_disj.subset (Finset.subset_univ J))]
    calc ∑ j ∈ J, (fib j).card = ∑ _j ∈ J, (1 : ℕ) :=
          Finset.sum_congr rfl (fun j hj => hother j (Finset.mem_erase.mp hj).1)
      _ = J.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ = 5 := hJcard
  -- ## 3.  some singleton `u` is NOT adjacent to `z` (since `deg z ≤ 4 < 5`)
  have hTne : ∃ u ∈ J.biUnion fib, ¬ G.Adj z u := by
    by_contra hcon
    push_neg at hcon
    have hsub : J.biUnion fib ⊆ G.neighborFinset z := fun u hu =>
      (G.mem_neighborFinset z u).mpr (hcon u hu)
    have hc := Finset.card_le_card hsub
    rw [hTcard, G.card_neighborFinset_eq_degree] at hc
    omega
  obtain ⟨u, huT, huz⟩ := hTne
  obtain ⟨j, hjJ, hjf⟩ := Finset.mem_biUnion.mp huT
  have hjne : j ≠ i1 := (Finset.mem_erase.mp hjJ).1
  have hjcard : (fib j).card = 1 := hother j hjne
  have huM : u ∈ M := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hjf⟩
  have hu_notS : u ∉ S := (hM_notZS u huM).2
  have hu_a5 : (G.neighborFinset u ∩ S).card = 5 := by
    have h2 : 6 - (fib j).card ≤ (G.neighborFinset u ∩ S).card := (hdegS_lb j u hjf).2 huz
    rw [hjcard] at h2
    have hle : (G.neighborFinset u ∩ S).card ≤ 5 := by
      calc (G.neighborFinset u ∩ S).card ≤ S.card :=
            Finset.card_le_card Finset.inter_subset_right
        _ = 5 := hScard
    omega
  have hu_all : ∀ s ∈ S, G.Adj u s := hfull_of_S5 u hu_a5
  -- ## 4.  `s0 ∈ S` with `|N(s0) ∩ M| ≥ 7`
  obtain ⟨s0, hs0S, hs0d⟩ := hDM
  have hu_adj : G.Adj u s0 := hu_all s0 hs0S
  have hu_ne_s0 : u ≠ s0 := fun h => hu_notS (h ▸ hs0S)
  -- ## 5.  `D = {u, s0}` covers all but at most `3` vertices
  let D : Finset V := insert u {s0}
  let R : Finset V := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
  let A : Finset V := G.neighborFinset u ∩ S
  let B : Finset V := G.neighborFinset s0 ∩ M
  have hA5 : A.card = 5 := hu_a5
  have hB7 : 7 ≤ B.card := hs0d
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
  have hRle : R.card ≤ 3 := by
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
    exact hu_adj
  have hDc : D.card + R.card ≤ Δ := by
    rw [hΔeq5]; omega
  exact cds_absurd_of_uncov G hConn Δ hn hLs D hDne hDconn hDc

end WOWII190
