import WOWII190.DelZ_SmallDelta_S6_NonTough

set_option maxHeartbeats 1000000

/-!
# `DelZ_S5_14to17_NonTough.lean` — Non-1-tough `G - z` closure for `s = 5, 14 ≤ n ≤ 17` (`Δ ∈ {4, 5, 6, 7}`)

Proves `delZ_nonOneTough_s5_14to17`: for connected `G` on `14 ≤ |V| ≤ 17` (`|V| = 10 + Δ`, `4 ≤ Δ ≤ 7`)
with `∀ v ≠ z, 5 ≤ deg(v)`, `deg(z) < 5`, `¬ IsOneTough (G.induce {v : V | v ≠ z})`, and `Ls G < 10`,
`G` is traceable (`IsTraceable G`).

Structure (extracting `S ⊆ V \ {z}` with `1 ≤ S.card ≤ 7` and `f : {w // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)`):
1. `S.card = 1` (`delZ_s5_k1`): `|C0| + |C1| = 8 + Δ ∈ {12..15}`, `4 ≤ |C_i|`, `3 ≤ deg_{C_i}`.
2. `2 ≤ S.card ≤ 3` (`delZ_s5_k_mid_absurd`): impossible for all `4 ≤ Δ ≤ 7` via `cds_absorption`.
3. `S.card = 4` (`delZ_s5_k4`): `a = 0`, 5 fibers summing to `5 + Δ ∈ {9..12}`.
4. `5 ≤ S.card` (`delZ_s5_k_ge5`): `a = S.card - 4 ∈ {1, 2, 3}`, closing tight `(5,4,2), (5,5,2), (5,6,3), (5,7,3)`
   and wide `(5,4..7,1), (5,6..7,2)`.

0 sorry, 0 custom axioms, no `native_decide`.
-/
/-!
# `R38_S5_fix1.lean` — `delZ_k5_s5_14to17` reduced to 3 explicit sockets

Derived from `R38_S5_work.lean` (sha256 `2a086e96d189f8b335e492f446540087f879ff2b0ee6caa4e27778929f6ab016`).
Sections 0–3 (`delZ_k_mid_s5_14to17`, `delZ_k4_s5_14to17`, `hex_D5_s5_witness`, …) are copied
verbatim and are unchanged.

The single theorem `delZ_k5_s5_14to17_of_sockets` is `R38_S5_work.lean`'s
`delZ_k5_s5_14to17` with the three remaining open regions replaced by *explicit socket
hypotheses* (opaque `def`s `S5_k5_sock_d7`, `S5_k5_sock_d6b`, `S5_k5_sock_nosz` whose body is
the exact local goal state recorded by `trace_state` in the original proof):

* `sock_d7`   ← original line 4230 (bullet `· sorry`, `Δ = 7` branch of `hsing_S'`);
* `sock_d6b`  ← original line 5225 (`sorry`, `Δ = 6` transversal-misses-`v` case (b));
* `sock_nosz` ← original lines 5333–5968 (the whole `¬hzw_ex` branch, whose text contained the
                7 deterministic heartbeat timeouts and masked type errors).

0 sorry, 0 custom axioms, no `native_decide`.
-/



namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Section 0: Combinatorial & Graph Helpers -/

omit [Fintype V] [DecidableEq V] in
private lemma pathVec_of_list_s5 (G : SimpleGraph V) (L : List V) (hpos : 0 < L.length)
    (hnodup : L.Nodup) (hchain : L.IsChain G.Adj) :
    ∃ P : PathVec G (L.length - 1),
      P.f 0 = L[0] ∧
      P.f (Fin.last (L.length - 1)) = L[L.length - 1] ∧
      ∀ i, P.f i ∈ L := by
  refine ⟨⟨fun i => L[i.1]'(by omega), ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i j hij
    have h := (List.Nodup.getElem_inj_iff hnodup).mp hij
    exact Fin.ext h
  · intro t
    exact List.isChain_iff_getElem.mp hchain t.1 (by omega)
  · rfl
  · simp [Fin.last]
  · intro i; exact List.getElem_mem (by omega)

private lemma isTraceable_of_list_s5 (G : SimpleGraph V) (L : List V)
    (hlen : L.length = Fintype.card V) (hpos : 0 < L.length)
    (hnodup : L.Nodup) (hchain : L.IsChain G.Adj) : IsTraceable G := by
  obtain ⟨P, _, _, _⟩ := pathVec_of_list_s5 G L hpos hnodup hchain
  exact isTraceable_of_pathVec_card G P (by omega)

private lemma powerset_miss_sum_eq_s5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (A Q : Finset V) (u : ℕ) :
    ∑ U ∈ A.powersetCard u, (Q.filter (fun v => ∀ w ∈ U, ¬ G.Adj w v)).card =
    ∑ v ∈ Q, ((A \ G.neighborFinset v).powersetCard u).card := by
  have h1 : ∀ U ∈ A.powersetCard u, (Q.filter (fun v => ∀ w ∈ U, ¬ G.Adj w v)).card =
      ∑ v ∈ Q, if ∀ w ∈ U, ¬ G.Adj w v then 1 else 0 := fun U _ => by rw [card_filter]
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← card_filter]; congr 1; ext U; simp only [mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨⟨hUA, hUu⟩, hno⟩
    exact ⟨fun w hw => mem_sdiff.mpr ⟨hUA hw, fun h => hno w hw ((G.mem_neighborFinset v w).mp h).symm⟩, hUu⟩
  · rintro ⟨hUsub, hUu⟩
    exact ⟨⟨hUsub.trans sdiff_subset, hUu⟩, fun w hw hwv =>
      (mem_sdiff.mp (hUsub hw)).2 ((G.mem_neighborFinset v w).mpr hwv.symm)⟩

private lemma exists_zero_miss_powersetCard_s5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (A Q : Finset V) (u : ℕ)
    (hlt : ∑ v ∈ Q, ((A \ G.neighborFinset v).powersetCard u).card < (A.powersetCard u).card) :
    ∃ U ∈ A.powersetCard u, ∀ v ∈ Q, ∃ w ∈ U, G.Adj w v := by
  rw [← powerset_miss_sum_eq_s5] at hlt
  by_contra hall; push Not at hall
  have hge : (A.powersetCard u).card ≤
      ∑ U ∈ A.powersetCard u, (Q.filter (fun v => ∀ w ∈ U, ¬ G.Adj w v)).card := by
    calc (A.powersetCard u).card = ∑ _U ∈ A.powersetCard u, 1 := by simp
      _ ≤ ∑ U ∈ A.powersetCard u, (Q.filter (fun v => ∀ w ∈ U, ¬ G.Adj w v)).card :=
        sum_le_sum fun U hU => by
          obtain ⟨v, hvQ, hvno⟩ := hall U hU
          exact card_pos.mpr ⟨v, mem_filter.mpr ⟨hvQ, hvno⟩⟩
  omega

private lemma exists_lt_miss_powersetCard_s5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (A Q : Finset V) (u m : ℕ)
    (hlt : ∑ v ∈ Q, ((A \ G.neighborFinset v).powersetCard u).card < m * (A.powersetCard u).card) :
    ∃ U ∈ A.powersetCard u, (Q.filter (fun v => ∀ w ∈ U, ¬ G.Adj w v)).card < m := by
  rw [← powerset_miss_sum_eq_s5] at hlt
  by_contra hall; push Not at hall
  have hge : m * (A.powersetCard u).card ≤
      ∑ U ∈ A.powersetCard u, (Q.filter (fun v => ∀ w ∈ U, ¬ G.Adj w v)).card := by
    calc m * (A.powersetCard u).card = ∑ _U ∈ A.powersetCard u, m := by simp [mul_comm]
      _ ≤ ∑ U ∈ A.powersetCard u, (Q.filter (fun v => ∀ w ∈ U, ¬ G.Adj w v)).card := sum_le_sum hall
  omega

private lemma isConnectedSet_pair_s5 (G : SimpleGraph V) {a b : V} (hab : G.Adj a b) :
    IsConnectedSet G ({a, b} : Finset V) :=
  isConnectedSet_insert_of_adj G (isConnectedSet_singleton G b) (mem_singleton_self b) hab

private lemma isConnectedSet_union_adj_s5 (G : SimpleGraph V) {A B : Finset V}
    (hA : IsConnectedSet G A) (hB : IsConnectedSet G B) {ha hb : V}
    (haA : ha ∈ A) (hbB : hb ∈ B) (hab : G.Adj ha hb) :
    IsConnectedSet G (A ∪ B) := by
  refine ⟨⟨ha, mem_union_left B haA⟩, fun x hx y hy => ?_⟩
  have hAB : ReachIn G (A ∪ B) ha hb :=
    ⟨SimpleGraph.Walk.cons hab SimpleGraph.Walk.nil, fun w hw => by
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl; exact mem_union_left B haA; exact mem_union_right A hbB⟩
  have hA_in : ∀ p ∈ A, ReachIn G (A ∪ B) p ha := fun p hp =>
    reachIn_mono subset_union_left (hA.2 p hp ha haA)
  have hB_in : ∀ q ∈ B, ReachIn G (A ∪ B) hb q := fun q hq =>
    reachIn_mono subset_union_right (hB.2 hb hbB q hq)
  rcases mem_union.mp hx with hxA | hxB <;> rcases mem_union.mp hy with hyA | hyB
  · exact reachIn_mono subset_union_left (hA.2 x hxA y hyA)
  · exact reachIn_trans (reachIn_trans (hA_in x hxA) hAB) (hB_in y hyB)
  · exact reachIn_trans (reachIn_trans (reachIn_symm (hB_in x hxB)) (reachIn_symm hAB)) (reachIn_symm (hA_in y hyA))
  · exact reachIn_mono subset_union_right (hB.2 x hxB y hyB)

private lemma isConnectedSet_to_induce_s5 (G : SimpleGraph V) {D : Finset V}
    (hD : IsConnectedSet G D) : (G.induce (D : Set V)).Connected := by
  obtain ⟨⟨r, hr⟩, hreach⟩ := hD
  haveI : Nonempty (D : Set V) := ⟨⟨r, hr⟩⟩
  refine SimpleGraph.Connected.mk fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_
  obtain ⟨w, hw⟩ := hreach x hx y hy
  clear hreach hr r
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hadj p ih =>
    have hb : b ∈ D := hw b (by simp)
    have hrest : ∀ u ∈ p.support, u ∈ D := fun u hu => hw u (by simp [hu])
    exact (SimpleGraph.Adj.reachable (show (G.induce (D : Set V)).Adj ⟨a, hx⟩ ⟨b, hb⟩ from hadj)).trans
      (ih hb hy hrest)

/-- Lift a `ReachIn` witness from the induced subgraph back to `ReachIn G D`. -/
private lemma reachIn_of_induce {G : SimpleGraph V} {D : Finset V}
    (hD : (G.induce (D : Set V)).Connected) {x y : V} (hx : x ∈ D) (hy : y ∈ D) :
    ReachIn G D x y := by
  obtain ⟨w⟩ := hD ⟨x, hx⟩ ⟨y, hy⟩
  let f : G.induce (D : Set V) →g G := ⟨fun v => v.1, fun h => h⟩
  refine ⟨w.map f, ?_⟩
  intro u hu
  rw [SimpleGraph.Walk.support_map] at hu
  simp only [List.mem_map] at hu
  rcases hu with ⟨v, hv, rfl⟩
  exact v.2

private lemma exists_edge_leaving_sub_s5 (G : SimpleGraph V) (C A : Finset V)
    (hCconn : (G.induce (C : Set V)).Connected) (hAC : A ⊆ C)
    {x y : V} (hxA : x ∈ A) (hyC : y ∈ C) (hyA : y ∉ A) :
    ∃ a ∈ A, ∃ b ∈ C, b ∉ A ∧ G.Adj a b := by
  obtain ⟨p⟩ := hCconn ⟨x, hAC hxA⟩ ⟨y, hyC⟩
  have hwalk : ∀ {u v : (C : Set V)} (q : (G.induce (C : Set V)).Walk u v),
      u.1 ∈ A → v.1 ∉ A → ∃ a ∈ A, ∃ b ∈ C, b ∉ A ∧ G.Adj a b := by
    intro u v q
    induction q with
    | nil => intro hu hnu; exact absurd hu hnu
    | @cons u w v hadj _ ih =>
      intro hu hnv
      by_cases hwA : w.1 ∈ A
      · exact ih hwA hnv
      · exact ⟨u.1, hu, w.1, w.2, hwA, hadj⟩
  exact hwalk p hxA hyA

/-- Edge leaving a nonempty subset of a connected graph (toward its complement). -/
private lemma exists_edge_leaving_k1 (G : SimpleGraph V) [DecidableRel G.Adj] (hConn : G.Connected)
    (A : Finset V) (hAne : A.Nonempty) (hBne : (Finset.univ \ A).Nonempty) :
    ∃ a ∈ A, ∃ b ∉ A, G.Adj a b := by
  obtain ⟨a₀, ha₀⟩ := hAne; obtain ⟨b₀, hb₀⟩ := hBne
  obtain ⟨p⟩ := hConn a₀ b₀
  have hwalk : ∀ {x y : V} (q : G.Walk x y), x ∈ A → y ∉ A → ∃ a ∈ A, ∃ b ∉ A, G.Adj a b := by
    intro x y q
    induction q with
    | nil => intro hx hnx; exact absurd hx hnx
    | @cons x w y hadj rest ih =>
      intro hx hny
      by_cases hw : w ∈ A
      · exact ih hw hny
      · exact ⟨x, hx, w, hw, hadj⟩
  exact hwalk p ha₀ (mem_sdiff.mp hb₀).2

private lemma extend_cds_s5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hCconn : (G.induce (C : Set V)).Connected) (w0 : V) (hw0C : w0 ∈ C) :
    ∀ (k : ℕ) (D : Finset V), D ⊆ C → w0 ∈ D → IsConnectedSet G D →
      (C.filter (fun v => v ∉ D ∧ ∀ d ∈ D, ¬ G.Adj d v)).card ≤ k →
      ∃ D' ⊆ C, w0 ∈ D' ∧ D'.card ≤ D.card + k ∧ IsConnectedSet G D' ∧
        ∀ v ∈ C, v ∈ D' ∨ ∃ d ∈ D', G.Adj d v := by
  intro k
  induction k with
  | zero =>
    intro D hDC hw0D hDconn hU0
    refine ⟨D, hDC, hw0D, by omega, hDconn, fun v hv => ?_⟩
    by_cases hvD : v ∈ D; exact Or.inl hvD
    by_cases hvA : ∃ d ∈ D, G.Adj d v; exact Or.inr hvA
    exfalso; push Not at hvA
    have hmem : v ∈ C.filter (fun x => x ∉ D ∧ ∀ d ∈ D, ¬ G.Adj d x) :=
      mem_filter.mpr ⟨hv, hvD, hvA⟩
    rw [card_eq_zero.mp (by omega : (C.filter _).card = 0)] at hmem
    exact notMem_empty v hmem
  | succ k ih =>
    intro D hDC hw0D hDconn hUk
    let U := C.filter (fun v => v ∉ D ∧ ∀ d ∈ D, ¬ G.Adj d v)
    by_cases hU0 : U.card = 0
    · exact ⟨D, hDC, hw0D, by omega, hDconn, fun v hv => by
        by_cases hvD : v ∈ D; exact Or.inl hvD
        by_cases hvA : ∃ d ∈ D, G.Adj d v; exact Or.inr hvA
        exfalso; push Not at hvA
        have hmem : v ∈ U := mem_filter.mpr ⟨hv, hvD, hvA⟩
        rw [card_eq_zero.mp hU0] at hmem; exact notMem_empty v hmem⟩
    · obtain ⟨u, huU⟩ := card_pos.mp (by omega : 0 < U.card)
      have huC : u ∈ C := (mem_filter.mp huU).1
      have huND : u ∉ D := (mem_filter.mp huU).2.1
      let Cov := C \ U
      have hCov_sub : Cov ⊆ C := sdiff_subset
      have hw0Cov : w0 ∈ Cov := mem_sdiff.mpr ⟨hw0C, fun h => (mem_filter.mp h).2.1 hw0D⟩
      have huNCov : u ∉ Cov := fun h => (mem_sdiff.mp h).2 huU
      obtain ⟨c, hcCov, b, hbC, hbNCov, hcb⟩ :=
        exists_edge_leaving_sub_s5 G C Cov hCconn hCov_sub hw0Cov huC huNCov
      have hcC : c ∈ C := hCov_sub hcCov
      have hcNU : c ∉ U := (mem_sdiff.mp hcCov).2
      have hc_dom : c ∈ D ∨ ∃ d ∈ D, G.Adj d c := by
        by_contra hno; push Not at hno
        exact hcNU (mem_filter.mpr ⟨hcC, hno⟩)
      have hbU : b ∈ U := by
        by_contra hnb; exact hbNCov (mem_sdiff.mpr ⟨hbC, hnb⟩)
      have hcDconn : IsConnectedSet G (insert c D) := by
        rcases hc_dom with hcD | ⟨d, hdD, hdc⟩
        · rwa [insert_eq_of_mem hcD]
        · exact isConnectedSet_insert_of_adj G hDconn hdD hdc.symm
      have hU'_sub : C.filter (fun v => v ∉ insert c D ∧ ∀ d ∈ insert c D, ¬ G.Adj d v) ⊆ U.erase b := by
        intro v hv
        have hvC := (mem_filter.mp hv).1
        have hvNID := (mem_filter.mp hv).2.1
        have hvNo := (mem_filter.mp hv).2.2
        refine mem_erase.mpr ⟨fun hvb => ?_, mem_filter.mpr ⟨hvC, fun hvD => hvNID (mem_insert_of_mem hvD),
          fun d hd => hvNo d (mem_insert_of_mem hd)⟩⟩
        rw [hvb] at hvNo
        exact hvNo c (mem_insert_self c D) hcb
      have hU'_le : (C.filter (fun v => v ∉ insert c D ∧ ∀ d ∈ insert c D, ¬ G.Adj d v)).card ≤ k := by
        have h1 := card_le_card hU'_sub
        rw [card_erase_of_mem hbU] at h1
        change U.card ≤ k + 1 at hUk
        omega
      obtain ⟨D', hD'C, hw0D', hD'c, hD'conn, hD'dom⟩ :=
        ih (insert c D) (insert_subset hcC hDC) (mem_insert_of_mem hw0D) hcDconn hU'_le
      refine ⟨D', hD'C, hw0D', ?_, hD'conn, hD'dom⟩
      have := card_insert_le c D
      omega

/-! ## Section 2: `k_mid` (`2 ≤ S.card ≤ 3`, `4 ≤ Δ ≤ 7`) -/

theorem delZ_k_mid_s5_14to17 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {Δ k : ℕ} (hΔ4 : 4 ≤ Δ) (hΔ7 : Δ ≤ 7)
    (hk2 : 2 ≤ k) (hk3 : k ≤ 3) (hn : Fintype.card V = 10 + Δ)
    (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v)
    (hdz : G.degree z < 5) (hLs : Ls G < 10)
    (S : Finset V) (hzS : z ∉ S) (hScard : S.card = k)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (k + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    False := by
  classical
  let fib : Fin (k + 1) → Finset V := fun i =>
    Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = i)
  have hfib_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (k + 1))) fib := fun i _ j _ hij =>
    Finset.disjoint_left.mpr fun w h1 h2 => by
      obtain ⟨_, e1⟩ := (mem_filter.mp h1).2; obtain ⟨_, e2⟩ := (mem_filter.mp h2).2
      exact hij (e1.symm.trans e2)
  have hunion_eq : (Finset.univ.biUnion fib) ∪ insert z S = Finset.univ := by
    ext w; simp only [mem_union, mem_biUnion, mem_univ, true_and, mem_insert, iff_true]
    by_cases hwz : w = z; exact Or.inr (Or.inl hwz)
    by_cases hwS : w ∈ S; exact Or.inr (Or.inr hwS)
    exact Or.inl ⟨f ⟨w, hwz, hwS⟩, mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩, rfl⟩⟩
  have hdisj_zS : Disjoint (Finset.univ.biUnion fib) (insert z S) := Finset.disjoint_left.mpr fun w hw1 hw2 => by
    obtain ⟨_, _, hw1⟩ := mem_biUnion.mp hw1
    obtain ⟨⟨hwz, hwS⟩, _⟩ := (mem_filter.mp hw1).2
    rcases mem_insert.mp hw2 with rfl | hwS'; exact hwz rfl; exact hwS hwS'
  have hsum_fib : ∑ i : Fin (k + 1), (fib i).card = 9 + Δ - k := by
    have h := congrArg Finset.card hunion_eq
    rw [card_union_of_disjoint hdisj_zS, card_biUnion hfib_disj, card_insert_of_notMem hzS, card_univ] at h; omega
  have hpart : ∀ v : V, v = z ∨ v ∈ S ∨ ∃ i : Fin (k + 1), v ∈ fib i := fun v => by
    by_cases hvz : v = z; exact Or.inl hvz
    by_cases hvS : v ∈ S; exact Or.inr (Or.inl hvS)
    exact Or.inr (Or.inr ⟨f ⟨v, hvz, hvS⟩, mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvS⟩, rfl⟩⟩)
  have hfib_lb : ∀ i : Fin (k + 1), 5 - k ≤ (fib i).card := fun i => by
    obtain ⟨⟨w, hwz, hwS⟩, hfw⟩ := hf i
    have hwi : w ∈ fib i := mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩, hfw⟩
    have hsub : G.neighborFinset w ⊆ (fib i).erase w ∪ insert z S := fun x hx => by
      have hadj := (G.mem_neighborFinset w x).mp hx
      by_cases hxz : x = z; exact mem_union_right _ (hxz ▸ mem_insert_self _ _)
      by_cases hxS : x ∈ S; exact mem_union_right _ (mem_insert_of_mem hxS)
      exact mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
        (hno ⟨w, hwz, hwS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfw⟩⟩)
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_erase_of_mem hwi, card_insert_of_notMem hzS] at h1
    have hdeg := hrest w hwz; rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  have hfib_full_S : ∀ i : Fin (k + 1), (fib i).card ≤ 5 - k →
      ∀ w ∈ fib i, (∀ s ∈ S, G.Adj w s) ∧ G.Adj z w := fun i hle w hw => by
    obtain ⟨⟨hwz, hwS⟩, hfw⟩ := (mem_filter.mp hw).2
    have hsub : G.neighborFinset w ⊆ (fib i).erase w ∪ insert z S := fun x hx => by
      have hadj := (G.mem_neighborFinset w x).mp hx
      by_cases hxz : x = z; exact mem_union_right _ (hxz ▸ mem_insert_self _ _)
      by_cases hxS : x ∈ S; exact mem_union_right _ (mem_insert_of_mem hxS)
      exact mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
        (hno ⟨w, hwz, hwS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfw⟩⟩)
    have hdeg := hrest w hwz; rw [← G.card_neighborFinset_eq_degree] at hdeg
    have hdisj : Disjoint ((fib i).erase w) (insert z S) := Finset.disjoint_left.mpr fun x h1 h2 => by
      obtain ⟨⟨hxz, hxS⟩, _⟩ := (mem_filter.mp (mem_of_mem_erase h1)).2
      rcases mem_insert.mp h2 with rfl | hS; exact hxz rfl; exact hxS hS
    have hcard_u : ((fib i).erase w ∪ insert z S).card ≤ 5 := by
      rw [card_union_of_disjoint hdisj, card_erase_of_mem hw, card_insert_of_notMem hzS]; omega
    have heq := eq_of_subset_of_card_le hsub (by omega)
    constructor
    · intro s hs; exact (G.mem_neighborFinset w s).mp (heq ▸ mem_union_right _ (mem_insert_of_mem hs))
    · exact ((G.mem_neighborFinset w z).mp (heq ▸ mem_union_right _ (mem_insert_self _ _))).symm
  have hfib_full_S_nz : ∀ i : Fin (k + 1), (fib i).card ≤ 6 - k →
      ∀ w ∈ fib i, ¬ G.Adj z w → ∀ s ∈ S, G.Adj w s := fun i hle w hw hnz => by
    obtain ⟨⟨hwz, hwS⟩, hfw⟩ := (mem_filter.mp hw).2
    have hsub : G.neighborFinset w ⊆ (fib i).erase w ∪ S := fun x hx => by
      have hadj := (G.mem_neighborFinset w x).mp hx
      by_cases hxz : x = z; exact absurd (hxz ▸ hadj.symm) hnz
      by_cases hxS : x ∈ S; exact mem_union_right _ hxS
      exact mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
        (hno ⟨w, hwz, hwS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfw⟩⟩)
    have hdeg := hrest w hwz; rw [← G.card_neighborFinset_eq_degree] at hdeg
    have hdisj : Disjoint ((fib i).erase w) S := Finset.disjoint_left.mpr fun x h1 h2 =>
      (mem_filter.mp (mem_of_mem_erase h1)).2.1.2 h2
    have hcard_u : ((fib i).erase w ∪ S).card ≤ 5 := by
      rw [card_union_of_disjoint hdisj, card_erase_of_mem hw]; omega
    have heq := eq_of_subset_of_card_le hsub (by omega)
    intro s hs; exact (G.mem_neighborFinset w s).mp (heq ▸ mem_union_right _ hs)
  have hfib_hit_S : ∀ i : Fin (k + 1), (fib i).card ≤ 4 →
      ∀ v ∈ fib i, ∃ s ∈ S, G.Adj v s := fun i hle v hv => by
    obtain ⟨⟨hvz, hvS⟩, hfv⟩ := (mem_filter.mp hv).2
    by_contra hnoS; push Not at hnoS
    have hsub : G.neighborFinset v ⊆ insert z ((fib i).erase v) := fun x hx => by
      have hadj := (G.mem_neighborFinset v x).mp hx
      by_cases hxz : x = z; exact hxz ▸ mem_insert_self _ _
      by_cases hxS : x ∈ S; exact absurd hadj (hnoS x hxS)
      exact mem_insert_of_mem (mem_erase.mpr ⟨hadj.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
        (hno ⟨v, hvz, hvS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfv⟩⟩)
    have h1 := (card_le_card hsub).trans (card_insert_le _ _); rw [card_erase_of_mem hv] at h1
    have hdeg := hrest v hvz; rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  have hfib_hit_S_nz : ∀ i : Fin (k + 1), (fib i).card = 5 →
      ∀ v ∈ fib i, ¬ G.Adj z v → ∃ s ∈ S, G.Adj v s := fun i h5 v hv hnz => by
    obtain ⟨⟨hvz, hvS⟩, hfv⟩ := (mem_filter.mp hv).2
    by_contra hnoS; push Not at hnoS
    have hsub : G.neighborFinset v ⊆ (fib i).erase v := fun x hx => by
      have hadj := (G.mem_neighborFinset v x).mp hx
      by_cases hxz : x = z; exact absurd (hxz ▸ hadj.symm) hnz
      by_cases hxS : x ∈ S; exact absurd hadj (hnoS x hxS)
      exact mem_erase.mpr ⟨hadj.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
        (hno ⟨v, hvz, hvS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfv⟩⟩
    have h1 := card_le_card hsub; rw [card_erase_of_mem hv] at h1
    have hdeg := hrest v hvz; rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  let small : Finset (Fin (k + 1)) := Finset.univ.filter (fun i => (fib i).card = 5 - k)
  have hsmall_sub_Nz : small.biUnion fib ⊆ G.neighborFinset z := fun w hw => by
    obtain ⟨i, hi, hwi⟩ := mem_biUnion.mp hw
    exact (G.mem_neighborFinset z w).mpr (hfib_full_S i (by have := (mem_filter.mp hi).2; omega) w hwi).2
  have hsmall_le : small.card * (5 - k) ≤ 4 := by
    have h1 := card_le_card hsmall_sub_Nz; rw [G.card_neighborFinset_eq_degree] at h1
    have h2 : (small.biUnion fib).card = small.card * (5 - k) := by
      rw [card_biUnion (hfib_disj.subset (subset_univ _))]
      calc ∑ i ∈ small, (fib i).card = ∑ _i ∈ small, (5 - k) := sum_congr rfl fun i hi => (mem_filter.mp hi).2
        _ = small.card * (5 - k) := by rw [sum_const, smul_eq_mul]
    omega
  by_cases hex_w1 : ∃ w₁ : V, w₁ ∉ insert z S ∧ (∀ s ∈ S, G.Adj w₁ s) ∧ (small.Nonempty → G.Adj z w₁)
  · obtain ⟨w₁, hw₁_n, hw₁_S, hw₁_z_if_sm⟩ := hex_w1
    let D₀ := insert w₁ S
    have hD₀_card : D₀.card = k + 1 := by
      rw [card_insert_of_notMem (fun h => hw₁_n (mem_insert_of_mem h)), hScard]
    have hD₀_conn : (G.induce (D₀ : Set V)).Connected := connected_insert_star G w₁ S hw₁_S
    let U₀ := (Finset.univ \ D₀).filter (fun v => ∀ d ∈ D₀, ¬ G.Adj d v)
    by_cases hU₀_ok : U₀.card ≤ Δ - (k + 1)
    · have habs := cds_absorption G hConn D₀ ⟨w₁, mem_insert_self _ _⟩ hD₀_conn
      have h10 : 10 ≤ Fintype.card V - D₀.card - U₀.card := by omega
      have h10r : (10 : ℝ) ≤ ((Fintype.card V - D₀.card - U₀.card : ℕ) : ℝ) := by exact_mod_cast h10
      push_cast at h10r
      have habs' : ((Fintype.card V - D₀.card - U₀.card : ℕ) : ℝ) ≤ Ls G := by simpa [U₀] using habs
      linarith
    · have hU₀_ge : Δ - k ≤ U₀.card := by omega
      let U_R := U₀.erase z
      have hUR_ge : Δ - (k + 1) ≤ U_R.card := by
        dsimp only [U_R]
        by_cases hzm : z ∈ U₀; rw [card_erase_of_mem hzm]; omega; rw [erase_eq_of_notMem hzm]; omega
      have hUR_sub : ∀ v ∈ U_R, ∃ i : Fin (k + 1), v ∈ fib i ∧ 5 ≤ (fib i).card ∧ (G.neighborFinset v ∩ S).card = 0 := by
        intro v hv
        have hvU := (mem_erase.mp hv).2; have hvne := (mem_erase.mp hv).1
        have hvnotD := (mem_sdiff.mp (mem_filter.mp hvU).1).2; have hvno := (mem_filter.mp hvU).2
        rcases hpart v with rfl | hvS | ⟨i, hvi⟩
        · exact absurd rfl hvne
        · exact absurd (mem_insert_of_mem hvS) hvnotD
        · refine ⟨i, hvi, ?_, card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun s hs =>
            hvno s (mem_insert_of_mem (mem_inter.mp hs).2) ((G.mem_neighborFinset v s).mp (mem_inter.mp hs).1).symm)⟩
          by_contra hlt; obtain ⟨s, hsS, hsv⟩ := hfib_hit_S i (by omega) v hvi
          exact hvno s (mem_insert_of_mem hsS) hsv.symm
      have hUR_z_if5 : ∀ i : Fin (k + 1), (fib i).card = 5 → ∀ v ∈ U_R ∩ fib i, G.Adj z v := by
        intro i hfi5 v hv
        by_contra hnz
        obtain ⟨j, hvj, _, hS0⟩ := hUR_sub v (mem_inter.mp hv).1
        have hij : j = i := by
          by_contra hne; exact (Finset.disjoint_left.mp (hfib_disj (mem_univ j) (mem_univ i) hne)) hvj (mem_inter.mp hv).2
        obtain ⟨s, hsS, hsv⟩ := hfib_hit_S_nz i hfi5 v (mem_inter.mp hv).2 hnz
        have hmem : s ∈ G.neighborFinset v ∩ S := mem_inter.mpr ⟨(G.mem_neighborFinset v s).mpr hsv, hsS⟩
        rw [card_eq_zero.mp hS0] at hmem; exact notMem_empty s hmem
      by_cases hex_6 : ∃ i_big : Fin (k + 1), 6 ≤ (fib i_big).card ∧ (U_R ∩ fib i_big).Nonempty
      · obtain ⟨i_big, hfib_6, r₀, hr₀_int⟩ := hex_6
        have hr₀_UR : r₀ ∈ U_R := (mem_inter.mp hr₀_int).1
        have hr₀_fib : r₀ ∈ fib i_big := (mem_inter.mp hr₀_int).2
        obtain ⟨_, _, _, hr₀_S0⟩ := hUR_sub r₀ hr₀_UR
        obtain ⟨⟨hr₀z, hr₀nS⟩, hfr₀⟩ := (mem_filter.mp hr₀_fib).2
        have hS0_r0 : G.neighborFinset r₀ ∩ S = ∅ := card_eq_zero.mp hr₀_S0
        have hr₀_sub : G.neighborFinset r₀ ⊆ (fib i_big).erase r₀ ∪ {z} := fun t ht => by
          have hrt := (G.mem_neighborFinset r₀ t).mp ht
          by_cases htz : t = z; exact mem_union_right _ (htz ▸ mem_singleton_self _)
          by_cases htS : t ∈ S
          · exfalso; have : t ∈ G.neighborFinset r₀ ∩ S := mem_inter.mpr ⟨ht, htS⟩
            rw [hS0_r0] at this; exact notMem_empty t this
          exact mem_union_left _ (mem_erase.mpr ⟨hrt.ne.symm,
            mem_filter.mpr ⟨mem_univ t, ⟨htz, htS⟩, (hno ⟨r₀, hr₀z, hr₀nS⟩ ⟨t, htz, htS⟩ hrt).symm.trans hfr₀⟩⟩)
        have hdeg_r₀ := hrest r₀ hr₀z; rw [← G.card_neighborFinset_eq_degree] at hdeg_r₀
        have hsum_others_ge7 : 7 ≤ ∑ j ∈ Finset.univ.erase i_big, (fib j).card := by
          have hk_cases : k = 2 ∨ k = 3 := by omega
          rcases hk_cases with hk2 | hk3
          · subst hk2
            by_contra hnot
            have hle : ∑ j ∈ Finset.univ.erase i_big, (fib j).card ≤ 6 := by omega
            have hsmall_supset : Finset.univ.erase i_big ⊆ small := by
              intro j hj
              have hc_rest : ((Finset.univ.erase i_big).erase j).card = 1 := by
                rw [card_erase_of_mem hj, card_erase_of_mem (mem_univ i_big), card_univ, Fintype.card_fin]
              have hge_rest : 3 ≤ ∑ t ∈ (Finset.univ.erase i_big).erase j, (fib t).card := by
                calc 3 = ∑ _t ∈ (Finset.univ.erase i_big).erase j, 3 := by rw [sum_const, hc_rest, smul_eq_mul]
                  _ ≤ _ := sum_le_sum fun t _ => hfib_lb t
              have hspj := add_sum_erase (Finset.univ.erase i_big) (fun t => (fib t).card) hj
              have hlb := hfib_lb j
              refine mem_filter.mpr ⟨mem_univ j, ?_⟩
              omega
            have hsmall_ge2 : 2 ≤ small.card := by
              have hc := card_le_card hsmall_supset
              rw [card_erase_of_mem (mem_univ i_big), card_univ, Fintype.card_fin] at hc
              norm_num at hc; omega
            omega
          · subst hk3
            by_contra hnot
            have hle : ∑ j ∈ Finset.univ.erase i_big, (fib j).card ≤ 6 := by omega
            have hsmall_supset : Finset.univ.erase i_big ⊆ small := by
              intro j hj
              have hc_rest : ((Finset.univ.erase i_big).erase j).card = 2 := by
                rw [card_erase_of_mem hj, card_erase_of_mem (mem_univ i_big), card_univ, Fintype.card_fin]
              have hge_rest : 4 ≤ ∑ t ∈ (Finset.univ.erase i_big).erase j, (fib t).card := by
                calc 4 = ∑ _t ∈ (Finset.univ.erase i_big).erase j, 2 := by rw [sum_const, hc_rest, smul_eq_mul]
                  _ ≤ _ := sum_le_sum fun t _ => hfib_lb t
              have hspj := add_sum_erase (Finset.univ.erase i_big) (fun t => (fib t).card) hj
              have hlb := hfib_lb j
              refine mem_filter.mpr ⟨mem_univ j, ?_⟩
              omega
            have hsmall_ge3 : 3 ≤ small.card := by
              have hc := card_le_card hsmall_supset
              rw [card_erase_of_mem (mem_univ i_big), card_univ, Fintype.card_fin] at hc
              norm_num at hc; omega
            omega
        have hfib_big_ub : (fib i_big).card + (if k = 2 ∧ Δ = 7 then 0 else 1) ≤ 7 := by
          have hsp := add_sum_erase Finset.univ (fun j => (fib j).card) (mem_univ i_big)
          by_cases hk27 : k = 2 ∧ Δ = 7
          · rw [if_pos hk27]; omega
          · rw [if_neg hk27]; omega
        have hΔ67 : 6 ≤ Δ := by
          have hsp := add_sum_erase Finset.univ (fun j => (fib j).card) (mem_univ i_big)
          omega
        let B_oth := Finset.univ.filter (fun v => v ∉ insert z S ∧ ∃ j, j ≠ i_big ∧ v ∈ fib j ∧ (G.neighborFinset v ∩ S).card = 0)
        have hBoth_le : B_oth.card ≤ (if k = 2 ∧ Δ = 7 ∧ (fib i_big).card = 6 then 1 else 0) := by
          have hB_sub : B_oth ⊆ G.neighborFinset z := fun v hv => by
            obtain ⟨_, j, hj_ne, hvj, hS0⟩ := (mem_filter.mp hv).2
            have hfj_le5 : (fib j).card ≤ 5 := by
              have hsp := add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i_big)
              have hsp2 := add_sum_erase (Finset.univ.erase i_big) (fun t => (fib t).card) (mem_erase.mpr ⟨hj_ne, mem_univ j⟩)
              by_cases hk2_eq : k = 2
              · obtain ⟨j2, hj2⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hj_ne, mem_univ j⟩), card_erase_of_mem (mem_univ i_big), card_univ, Fintype.card_fin, hk2_eq]; omega :
                  0 < ((Finset.univ.erase i_big).erase j).card)
                have := hfib_lb j2; have := single_le_sum (fun t _ => Nat.zero_le (fib t).card) hj2; omega
              · have hk3_eq : k = 3 := by omega
                have hc2 : ((Finset.univ.erase i_big).erase j).card = 2 := by
                  rw [card_erase_of_mem (mem_erase.mpr ⟨hj_ne, mem_univ j⟩), card_erase_of_mem (mem_univ i_big), card_univ, Fintype.card_fin, hk3_eq]
                have hge4 : 4 ≤ ∑ t ∈ (Finset.univ.erase i_big).erase j, (fib t).card := by
                  calc 4 = ∑ _t ∈ (Finset.univ.erase i_big).erase j, (5 - k) := by
                        rw [sum_const, hc2, smul_eq_mul, hk3_eq]
                    _ ≤ _ := sum_le_sum fun t _ => hfib_lb t
                omega
            by_contra hnz
            by_cases hfj4 : (fib j).card ≤ 4
            · obtain ⟨s, hsS, hsv⟩ := hfib_hit_S j hfj4 v hvj
              have : s ∈ G.neighborFinset v ∩ S := mem_inter.mpr ⟨(G.mem_neighborFinset v s).mpr hsv, hsS⟩
              rw [card_eq_zero.mp hS0] at this; exact notMem_empty s this
            · obtain ⟨s, hsS, hsv⟩ := hfib_hit_S_nz j (by omega) v hvj (fun h => hnz ((G.mem_neighborFinset z v).mpr h))
              have : s ∈ G.neighborFinset v ∩ S := mem_inter.mpr ⟨(G.mem_neighborFinset v s).mpr hsv, hsS⟩
              rw [card_eq_zero.mp hS0] at this; exact notMem_empty s this
          by_cases hB_e : B_oth = ∅; rw [hB_e, card_empty]; omega
          obtain ⟨v₀, hv₀⟩ := nonempty_iff_ne_empty.mpr hB_e
          obtain ⟨_, j₀, hj₀_ne, hv₀j, hS0_v0⟩ := (mem_filter.mp hv₀).2
          have hfj0_5 : (fib j₀).card = 5 := by
            by_contra hne5
            have hfj0_4 : (fib j₀).card ≤ 4 := by
              have hsp := add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i_big)
              have hsp2 := add_sum_erase (Finset.univ.erase i_big) (fun t => (fib t).card) (mem_erase.mpr ⟨hj₀_ne, mem_univ j₀⟩)
              by_cases hk2_eq : k = 2
              · obtain ⟨j2, hj2⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hj₀_ne, mem_univ j₀⟩), card_erase_of_mem (mem_univ i_big), card_univ, Fintype.card_fin, hk2_eq]; omega :
                  0 < ((Finset.univ.erase i_big).erase j₀).card)
                have := hfib_lb j2; have := single_le_sum (fun t _ => Nat.zero_le (fib t).card) hj2; omega
              · have hk3_eq : k = 3 := by omega
                have hc2 : ((Finset.univ.erase i_big).erase j₀).card = 2 := by
                  rw [card_erase_of_mem (mem_erase.mpr ⟨hj₀_ne, mem_univ j₀⟩), card_erase_of_mem (mem_univ i_big), card_univ, Fintype.card_fin, hk3_eq]
                have hge4 : 4 ≤ ∑ t ∈ (Finset.univ.erase i_big).erase j₀, (fib t).card := by
                  calc 4 = ∑ _t ∈ (Finset.univ.erase i_big).erase j₀, (5 - k) := by
                        rw [sum_const, hc2, smul_eq_mul, hk3_eq]
                    _ ≤ _ := sum_le_sum fun t _ => hfib_lb t
                omega
            obtain ⟨s, hsS, hsv⟩ := hfib_hit_S j₀ hfj0_4 v₀ hv₀j
            have : s ∈ G.neighborFinset v₀ ∩ S := mem_inter.mpr ⟨(G.mem_neighborFinset v₀ s).mpr hsv, hsS⟩
            rw [card_eq_zero.mp hS0_v0] at this; exact notMem_empty s this
          have hk276 : k = 2 ∧ Δ = 7 ∧ (fib i_big).card = 6 := by
            have hsp := add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i_big)
            have hsp2 := add_sum_erase (Finset.univ.erase i_big) (fun t => (fib t).card) (mem_erase.mpr ⟨hj₀_ne, mem_univ j₀⟩)
            by_cases hk2_eq : k = 2
            · obtain ⟨j2, hj2⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hj₀_ne, mem_univ j₀⟩), card_erase_of_mem (mem_univ i_big), card_univ, Fintype.card_fin, hk2_eq]; omega :
                0 < ((Finset.univ.erase i_big).erase j₀).card)
              have := hfib_lb j2; have := single_le_sum (fun t _ => Nat.zero_le (fib t).card) hj2; omega
            · exfalso
              have hk3_eq : k = 3 := by omega
              have hc2 : ((Finset.univ.erase i_big).erase j₀).card = 2 := by
                rw [card_erase_of_mem (mem_erase.mpr ⟨hj₀_ne, mem_univ j₀⟩), card_erase_of_mem (mem_univ i_big), card_univ, Fintype.card_fin, hk3_eq]
              have hge4 : 4 ≤ ∑ t ∈ (Finset.univ.erase i_big).erase j₀, (fib t).card := by
                calc 4 = ∑ _t ∈ (Finset.univ.erase i_big).erase j₀, (5 - k) := by
                      rw [sum_const, hc2, smul_eq_mul, hk3_eq]
                  _ ≤ _ := sum_le_sum fun t _ => hfib_lb t
              omega
          rw [if_pos hk276]
          have hj2_small : ∃ j2 : Fin (k + 1), (fib j2).card = 3 := by
            have hsp := add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i_big)
            have hsp2 := add_sum_erase (Finset.univ.erase i_big) (fun t => (fib t).card) (mem_erase.mpr ⟨hj₀_ne, mem_univ j₀⟩)
            obtain ⟨j2, hj2⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hj₀_ne, mem_univ j₀⟩), card_erase_of_mem (mem_univ i_big), card_univ, Fintype.card_fin, hk276.1]; omega :
              0 < ((Finset.univ.erase i_big).erase j₀).card)
            have hj2_3 := hfib_lb j2
            have hc1 : ((Finset.univ.erase i_big).erase j₀).card = 1 := by
              rw [card_erase_of_mem (mem_erase.mpr ⟨hj₀_ne, mem_univ j₀⟩), card_erase_of_mem (mem_univ i_big), card_univ, Fintype.card_fin, hk276.1]
            have hsg := eq_of_subset_of_card_le (singleton_subset_iff.mpr hj2) (by rw [card_singleton]; omega)
            rw [← hsg, sum_singleton] at hsp2
            exact ⟨j2, by omega⟩
          obtain ⟨j2, hj2_3⟩ := hj2_small
          have hdj : Disjoint (fib j2) B_oth := Finset.disjoint_left.mpr fun v hv1 hv2 => by
            obtain ⟨_, j, _, hvj, hS0⟩ := (mem_filter.mp hv2).2
            have hij : j = j2 := by by_contra hne; exact (Finset.disjoint_left.mp (hfib_disj (mem_univ j) (mem_univ j2) hne)) hvj hv1
            obtain ⟨s, hsS, hsv⟩ := hfib_hit_S j2 (by omega) v hv1
            have : s ∈ G.neighborFinset v ∩ S := mem_inter.mpr ⟨(G.mem_neighborFinset v s).mpr hsv, hsS⟩
            rw [card_eq_zero.mp hS0] at this; exact notMem_empty s this
          have hsub_z : fib j2 ∪ B_oth ⊆ G.neighborFinset z := union_subset
            (fun v hv => hsmall_sub_Nz (mem_biUnion.mpr ⟨j2, mem_filter.mpr ⟨mem_univ j2, by omega⟩, hv⟩)) hB_sub
          have h1 := card_le_card hsub_z; rw [card_union_of_disjoint hdj, G.card_neighborFinset_eq_degree] at h1; omega
        -- Every `v ∈ fib j` (`j ≠ i_big`, `v ∉ B_oth`) hits `≥ 1` vertex of `S`; in fact if `k = 3`, `(fib j).card ≤ 3` so hits `≥ 2` of `S`!
        -- Wait: so ANY pair `{s0, s1} ⊆ S` covers EVERY `v ∈ fib j \ B_oth`!
        have hpair_cov_oth : ∀ s0 s1 : V, s0 ∈ S → s1 ∈ S → s0 ≠ s1 →
            ∀ j ≠ i_big, ∀ v ∈ fib j, v ∉ B_oth → G.Adj s0 v ∨ G.Adj s1 v := fun s0 s1 hs0 hs1 h01 j hj v hvj hvB => by
          have hv_pos : 0 < (G.neighborFinset v ∩ S).card := by
            by_contra h0
            exact hvB (mem_filter.mpr ⟨mem_univ v, (by simpa [Finset.mem_insert, not_or] using (mem_filter.mp hvj).2.1),
              j, hj, hvj, by omega⟩)
          by_cases hk2_eq : k = 2
          · have hSeq : S = {s0, s1} := (eq_of_subset_of_card_le (insert_subset hs0 (singleton_subset_iff.mpr hs1))
              (by rw [card_pair h01, hScard, hk2_eq])).symm
            obtain ⟨s, hs⟩ := card_pos.mp hv_pos
            have hsS := (mem_inter.mp hs).2; rw [hSeq] at hsS
            have hvs := (G.mem_neighborFinset v s).mp (mem_inter.mp hs).1
            rcases mem_insert.mp hsS with rfl | h1
            · exact Or.inl hvs.symm
            · exact Or.inr ((mem_singleton.mp h1) ▸ hvs.symm)
          · have hk3_eq : k = 3 := by omega
            have hfj3 : (fib j).card ≤ 3 := by
              have hsp := add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i_big)
              have hsp2 := add_sum_erase (Finset.univ.erase i_big) (fun t => (fib t).card) (mem_erase.mpr ⟨hj, mem_univ j⟩)
              have hc2 : ((Finset.univ.erase i_big).erase j).card = 2 := by
                rw [card_erase_of_mem (mem_erase.mpr ⟨hj, mem_univ j⟩), card_erase_of_mem (mem_univ i_big), card_univ, Fintype.card_fin, hk3_eq]
              have hge4 : 4 ≤ ∑ t ∈ (Finset.univ.erase i_big).erase j, (fib t).card := by
                calc 4 = ∑ _t ∈ (Finset.univ.erase i_big).erase j, (5 - k) := by
                      rw [sum_const, hc2, smul_eq_mul, hk3_eq]
                  _ ≤ _ := sum_le_sum fun t _ => hfib_lb t
              omega
            obtain ⟨⟨hvz, hvS⟩, hfv⟩ := (mem_filter.mp hvj).2
            have hsub : G.neighborFinset v ⊆ insert z ((fib j).erase v) ∪ (G.neighborFinset v ∩ S) := fun x hx => by
              have hadj := (G.mem_neighborFinset v x).mp hx
              by_cases hxz : x = z; exact mem_union_left _ (hxz ▸ mem_insert_self _ _)
              by_cases hxS : x ∈ S; exact mem_union_right _ (mem_inter.mpr ⟨hx, hxS⟩)
              exact mem_union_left _ (mem_insert_of_mem (mem_erase.mpr ⟨hadj.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
                (hno ⟨v, hvz, hvS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfv⟩⟩))
            have h1 := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) _))
            rw [card_erase_of_mem hvj] at h1
            have hdeg := hrest v hvz; rw [← G.card_neighborFinset_eq_degree] at hdeg
            have hge2 : 2 ≤ (G.neighborFinset v ∩ S).card := by omega
            by_contra hno12; push Not at hno12
            have hsubS : G.neighborFinset v ∩ S ⊆ (S.erase s0).erase s1 := fun s hs =>
              mem_erase.mpr ⟨fun h => hno12.2 (h ▸ ((G.mem_neighborFinset v s).mp (mem_inter.mp hs).1).symm),
                mem_erase.mpr ⟨fun h => hno12.1 (h ▸ ((G.mem_neighborFinset v s).mp (mem_inter.mp hs).1).symm), (mem_inter.mp hs).2⟩⟩
            have h2 := card_le_card hsubS
            rw [card_erase_of_mem (mem_erase.mpr ⟨h01.symm, hs1⟩), card_erase_of_mem hs0, hScard, hk3_eq] at h2
            omega
        -- Also, if `small.Nonempty` (`w_sm ∈ small.biUnion fib`) and `G.Adj z r₀`:
        -- `D = insert r₀ (insert z (insert w_sm S))` has size `k + 3`, leaving `Uncov ⊆ ((fib i_big \ insert r₀ (N(r₀))) \ {z}) ∪ B_oth`!
        by_cases hsm_zr : small.Nonempty ∧ G.Adj z r₀
        · obtain ⟨⟨j_sm, hj_sm⟩, hzr₀⟩ := hsm_zr
          obtain ⟨w_sm, hw_sm⟩ := card_pos.mp (by have := hfib_lb j_sm; omega : 0 < (fib j_sm).card)
          have hw_sm_z : G.Adj z w_sm := (hfib_full_S j_sm (by have := (mem_filter.mp hj_sm).2; omega) w_sm hw_sm).2
          have hw_sm_S : ∀ s ∈ S, G.Adj w_sm s := (hfib_full_S j_sm (by have := (mem_filter.mp hj_sm).2; omega) w_sm hw_sm).1
          let D := insert r₀ (insert z (insert w_sm S))
          have hD_card : D.card ≤ k + 3 :=
            (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by omega)))))
          have hD_conn : (G.induce (D : Set V)).Connected :=
            connected_insert_of_adj G (insert z (insert w_sm S))
              (connected_insert_of_adj G (insert w_sm S) (connected_insert_star G w_sm S hw_sm_S) z w_sm (mem_insert_self _ _) hw_sm_z.symm)
              r₀ z (mem_insert_self _ _) hzr₀
          let missR := (fib i_big).erase r₀ \ G.neighborFinset r₀
          have hmissR_le : missR.card ≤ (fib i_big).card - 5 := by
            have hsub : G.neighborFinset r₀ ∩ (fib i_big).erase r₀ ⊆ G.neighborFinset r₀ := inter_subset_left
            have hsub2 : G.neighborFinset r₀ ⊆ insert z (G.neighborFinset r₀ ∩ (fib i_big).erase r₀) := fun t ht => by
              rcases mem_union.mp (hr₀_sub ht) with hF | hz'
              · exact mem_insert_of_mem (mem_inter.mpr ⟨ht, hF⟩)
              · rw [mem_singleton.mp hz']; exact mem_insert_self _ _
            have h1 := (card_le_card hsub2).trans (card_insert_le _ _)
            dsimp only [missR]; rw [card_sdiff, card_erase_of_mem hr₀_fib]; omega
          let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
          -- Wait: rewrite `hUncov_sub` cleanly!
          have hUncov_sub' : Uncov ⊆ missR ∪ B_oth := fun v hv => by
            have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
            rcases hpart v with rfl | hvS | ⟨j, hvj⟩
            · exact absurd (mem_insert_of_mem (mem_insert_self _ _)) hvnotD
            · exact absurd (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hvS))) hvnotD
            · by_cases hj : j = i_big
              · rw [hj] at hvj
                exact mem_union_left _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hvnotD (h ▸ mem_insert_self _ _), hvj⟩,
                  fun h => hvno r₀ (mem_insert_self _ _) ((G.mem_neighborFinset r₀ v).mp h)⟩)
              · by_cases hvB : v ∈ B_oth
                · exact mem_union_right _ hvB
                · exfalso
                  obtain ⟨s₀, hs₀S⟩ := card_pos.mp (by omega : 0 < S.card)
                  obtain ⟨s₁, hs₁⟩ := card_pos.mp (by rw [card_erase_of_mem hs₀S]; omega : 0 < (S.erase s₀).card)
                  rcases hpair_cov_oth s₀ s₁ hs₀S (mem_erase.mp hs₁).2 (mem_erase.mp hs₁).1.symm j hj v hvj hvB with h0 | h1
                  · exact hvno s₀ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hs₀S))) h0
                  · exact hvno s₁ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mp hs₁).2))) h1
          have hUncov_le : Uncov.card ≤ missR.card + B_oth.card := (card_le_card hUncov_sub').trans (card_union_le _ _)
          have habs := cds_absorption G hConn D ⟨r₀, mem_insert_self _ _⟩ hD_conn
          have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by
            have hfib_le : (fib i_big).card ≤ 2 + Δ - k := by
              have hsp := add_sum_erase Finset.univ (fun j => (fib j).card) (mem_univ i_big)
              omega
            by_cases hk276 : k = 2 ∧ Δ = 7 ∧ (fib i_big).card = 6
            · rw [if_pos hk276] at hBoth_le; omega
            · rw [if_neg hk276] at hBoth_le; omega
          have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
          push_cast at h10r
          have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
          linarith
        · -- Now EITHER `¬ G.Adj z r₀` OR `small = ∅`!
          -- Note if `small = ∅`, then `k = 2 ∧ Δ = 7 ∧ (fib i_big).card = 6` (`(6, 4, 4)`), so `B_oth = ∅` (since `4 ≤ 4`)!
          have hBoth0_if_nosm : ¬ small.Nonempty → B_oth = ∅ := fun hnsm => eq_empty_iff_forall_notMem.mpr fun v hv => by
            obtain ⟨_, j, hj_ne, hvj, hS0⟩ := (mem_filter.mp hv).2
            have hfj_le4 : (fib j).card ≤ 4 := by
              have hsp := add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i_big)
              have hsp2 := add_sum_erase (Finset.univ.erase i_big) (fun t => (fib t).card) (mem_erase.mpr ⟨hj_ne, mem_univ j⟩)
              by_contra hge5
              by_cases hk2_eq : k = 2
              · obtain ⟨j2, hj2⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hj_ne, mem_univ j⟩), card_erase_of_mem (mem_univ i_big), card_univ, Fintype.card_fin, hk2_eq]; omega :
                  0 < ((Finset.univ.erase i_big).erase j).card)
                have hne3 : (fib j2).card ≠ 3 := fun h => hnsm ⟨j2, mem_filter.mpr ⟨mem_univ j2, by omega⟩⟩
                have := hfib_lb j2; have := single_le_sum (fun t _ => Nat.zero_le (fib t).card) hj2; omega
              · have hk3_eq : k = 3 := by omega
                have hc2 : ((Finset.univ.erase i_big).erase j).card = 2 := by
                  rw [card_erase_of_mem (mem_erase.mpr ⟨hj_ne, mem_univ j⟩), card_erase_of_mem (mem_univ i_big), card_univ, Fintype.card_fin, hk3_eq]
                have hge4 : 4 ≤ ∑ t ∈ (Finset.univ.erase i_big).erase j, (fib t).card := by
                  calc 4 = ∑ _t ∈ (Finset.univ.erase i_big).erase j, (5 - k) := by
                        rw [sum_const, hc2, smul_eq_mul, hk3_eq]
                    _ ≤ _ := sum_le_sum fun t _ => hfib_lb t
                omega
            obtain ⟨s, hsS, hsv⟩ := hfib_hit_S j hfj_le4 v hvj
            have : s ∈ G.neighborFinset v ∩ S := mem_inter.mpr ⟨(G.mem_neighborFinset v s).mpr hsv, hsS⟩
            rw [card_eq_zero.mp hS0] at this; exact notMem_empty s this
          -- Let `K` be `fib i_big ∩ insert r₀ (N(r₀))` when `small.Nonempty` (so `w_sm` covers `z`),
          -- OR `(insert z (fib i_big)) ∩ insert r₀ (N(r₀))` when `small = ∅`!
          -- Actually even simpler: let `K₀ := if small.Nonempty then fib i_big else insert z (fib i_big)`!
          -- Wait: if `small.Nonempty` (`¬ G.Adj z r₀`), then `|(fib i_big) \ (fib i_big ∩ N[r₀])| ≤ (fib i_big).card - 6`!
          -- And if `small = ∅` (`(fib i_big).card = 6, k = 2, Δ = 7, B_oth = ∅`), `|(insert z (fib i_big)) \ K| ≤ 1`!
          -- Let's just split on `small.Nonempty`:
          have hclose_K_gen : ∀ (K0 miss0 : Finset V),
              (∀ t ∈ fib i_big, t ∈ K0 ∨ t ∈ miss0) →
              (z ∈ K0 ∨ z ∈ miss0 ∨ small.Nonempty) →
              (∀ t ∈ K0, t = r₀ ∨ G.Adj r₀ t) →
              r₀ ∈ K0 →
              (G.induce (K0 : Set V)).Connected →
              miss0.card + B_oth.card ≤ Δ - 6 →
              (∀ t ∈ K0, t ∉ S ∧ ∀ j, j ≠ i_big → t ∉ fib j) →
              False := by
            intro K0 miss0 hK0_fib hK0_z hK0_dom hr₀K0 hK0_conn hmb_bud hK0_disj
            have hclose_mid : ∀ (Dbase miss_rem : Finset V) (a' b' : V),
                (∀ t ∈ fib i_big, t ∈ Dbase ∨ (∃ d ∈ Dbase, G.Adj d t) ∨ t ∈ miss_rem) →
                (z ∈ Dbase ∨ (∃ d ∈ Dbase, G.Adj d z) ∨ z ∈ miss_rem ∨ small.Nonempty) →
                a' ∈ Dbase → (G.induce (Dbase : Set V)).Connected →
                G.Adj a' b' → (b' ∈ S ∨ ∃ j, j ≠ i_big ∧ b' ∈ fib j) →
                (Dbase.card + 4 + miss_rem.card + B_oth.card ≤ Δ) ∨
                (b' ∈ S ∧ Dbase.card + 3 + miss_rem.card + B_oth.card ≤ Δ) → False := by
              intro Dbase miss_rem a' b' hDb_fib hDb_z ha'D hDb_conn ha'b' hb'_out hbud
              rcases hb'_out with hb'S | ⟨j', hj'_ne, hb'j'⟩
              · obtain ⟨s₁, hs₁⟩ := card_pos.mp (by rw [card_erase_of_mem hb'S]; omega : 0 < (S.erase b').card)
                have hs₁S : s₁ ∈ S := (mem_erase.mp hs₁).2
                let D := insert s₁ (insert w₁ (insert b' Dbase))
                have hD_card : D.card ≤ Dbase.card + 3 :=
                  (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ (card_insert_le _ _))))
                have hD_conn : (G.induce (D : Set V)).Connected :=
                  connected_insert_of_adj G (insert w₁ (insert b' Dbase))
                    (connected_insert_of_adj G (insert b' Dbase)
                      (connected_insert_of_adj G Dbase hDb_conn b' a' ha'D ha'b')
                      w₁ b' (mem_insert_self _ _) (hw₁_S b' hb'S).symm)
                    s₁ w₁ (mem_insert_self _ _) (hw₁_S s₁ hs₁S)
                let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
                have hUncov_sub : Uncov ⊆ miss_rem ∪ B_oth := fun v hv => by
                  have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
                  rcases hpart v with rfl | hvS | ⟨j, hvj⟩
                  · rcases hDb_z with hzD | ⟨d, hd, hdz'⟩ | hzm | hsm
                    · exact absurd (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hzD))) hvnotD
                    · exact absurd hdz' (hvno d (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hd))))
                    · exact mem_union_left _ hzm
                    · exact absurd (hw₁_z_if_sm hsm).symm (hvno w₁ (mem_insert_of_mem (mem_insert_self _ _)))
                  · exact absurd (hw₁_S v hvS) (hvno w₁ (mem_insert_of_mem (mem_insert_self _ _)))
                  · by_cases hj : j = i_big
                    · rw [hj] at hvj; by_contra hno_m
                      rcases hDb_fib v hvj with hvD | ⟨d, hd, hdv⟩ | hm
                      · exact hvnotD (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hvD)))
                      · exact hvno d (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hd))) hdv
                      · exact hno_m (mem_union_left _ hm)
                    · by_cases hvB : v ∈ B_oth
                      · exact mem_union_right _ hvB
                      · exfalso
                        rcases hpair_cov_oth b' s₁ hb'S hs₁S (mem_erase.mp hs₁).1.symm j hj v hvj hvB with h0 | h1
                        · exact hvno b' (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) h0
                        · exact hvno s₁ (mem_insert_self _ _) h1
                have hUncov_le : Uncov.card ≤ miss_rem.card + B_oth.card := (card_le_card hUncov_sub).trans (card_union_le _ _)
                have habs := cds_absorption G hConn D ⟨w₁, mem_insert_of_mem (mem_insert_self _ _)⟩ hD_conn
                have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by
                  rcases hbud with h1 | h2 <;> omega
                have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
                push_cast at h10r
                have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
                linarith
              · have hb'nS0_or : (G.neighborFinset b' ∩ S).Nonempty ∨ b' ∈ B_oth := by
                  by_cases hpos : 0 < (G.neighborFinset b' ∩ S).card; exact Or.inl (card_pos.mp hpos)
                  right; exact mem_filter.mpr ⟨mem_univ b', (by simpa [Finset.mem_insert, not_or] using (mem_filter.mp hb'j').2.1),
                    j', hj'_ne, hb'j', by omega⟩
                rcases hb'nS0_or with ⟨s₀', hs₀'⟩ | hb'B
                · have hs₀'S : s₀' ∈ S := (mem_inter.mp hs₀').2
                  have hb's₀' : G.Adj b' s₀' := (G.mem_neighborFinset b' s₀').mp (mem_inter.mp hs₀').1
                  obtain ⟨s₁, hs₁⟩ := card_pos.mp (by rw [card_erase_of_mem hs₀'S]; omega : 0 < (S.erase s₀').card)
                  have hs₁S : s₁ ∈ S := (mem_erase.mp hs₁).2
                  let D := insert s₁ (insert w₁ (insert s₀' (insert b' Dbase)))
                  have hD_card : D.card ≤ Dbase.card + 4 :=
                    (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ
                      ((card_insert_le _ _).trans (Nat.succ_le_succ (card_insert_le _ _))))))
                  have hD_conn : (G.induce (D : Set V)).Connected :=
                    connected_insert_of_adj G (insert w₁ (insert s₀' (insert b' Dbase)))
                      (connected_insert_of_adj G (insert s₀' (insert b' Dbase))
                        (connected_insert_of_adj G (insert b' Dbase)
                          (connected_insert_of_adj G Dbase hDb_conn b' a' ha'D ha'b')
                          s₀' b' (mem_insert_self _ _) hb's₀')
                        w₁ s₀' (mem_insert_self _ _) (hw₁_S s₀' hs₀'S).symm)
                      s₁ w₁ (mem_insert_self _ _) (hw₁_S s₁ hs₁S)
                  let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
                  have hUncov_sub : Uncov ⊆ miss_rem ∪ B_oth := fun v hv => by
                    have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
                    rcases hpart v with rfl | hvS | ⟨j, hvj⟩
                    · rcases hDb_z with hzD | ⟨d, hd, hdz'⟩ | hzm | hsm
                      · exact absurd (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hzD)))) hvnotD
                      · exact absurd hdz' (hvno d (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hd)))))
                      · exact mem_union_left _ hzm
                      · exact absurd (hw₁_z_if_sm hsm).symm (hvno w₁ (mem_insert_of_mem (mem_insert_self _ _)))
                    · exact absurd (hw₁_S v hvS) (hvno w₁ (mem_insert_of_mem (mem_insert_self _ _)))
                    · by_cases hj : j = i_big
                      · rw [hj] at hvj; by_contra hno_m
                        rcases hDb_fib v hvj with hvD | ⟨d, hd, hdv⟩ | hm
                        · exact hvnotD (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hvD))))
                        · exact hvno d (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hd)))) hdv
                        · exact hno_m (mem_union_left _ hm)
                      · by_cases hvB : v ∈ B_oth
                        · exact mem_union_right _ hvB
                        · exfalso
                          rcases hpair_cov_oth s₀' s₁ hs₀'S hs₁S (mem_erase.mp hs₁).1.symm j hj v hvj hvB with h0 | h1
                          · exact hvno s₀' (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) h0
                          · exact hvno s₁ (mem_insert_self _ _) h1
                  have hUncov_le : Uncov.card ≤ miss_rem.card + B_oth.card := (card_le_card hUncov_sub).trans (card_union_le _ _)
                  have habs := cds_absorption G hConn D ⟨w₁, mem_insert_of_mem (mem_insert_self _ _)⟩ hD_conn
                  have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by
                    rcases hbud with h1 | h2
                    · omega
                    · exfalso; exact (mem_filter.mp hb'j').2.1.2 h2.1
                  have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
                  push_cast at h10r
                  have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
                  linarith
                · have hk276 : k = 2 ∧ Δ = 7 ∧ (fib i_big).card = 6 := by
                    by_contra hnot; rw [if_neg hnot] at hBoth_le
                    have := card_pos.mpr ⟨b', hb'B⟩; omega
                  have hB1 : B_oth = {b'} := by
                    rw [if_pos hk276] at hBoth_le
                    exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hb'B) hBoth_le).symm
                  have hb'z : G.Adj z b' := by
                    have hfj'_5 : (fib j').card = 5 := by
                      have hsp := add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i_big)
                      have hsp2 := add_sum_erase (Finset.univ.erase i_big) (fun t => (fib t).card) (mem_erase.mpr ⟨hj'_ne, mem_univ j'⟩)
                      obtain ⟨j2, hj2⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hj'_ne, mem_univ j'⟩), card_erase_of_mem (mem_univ i_big), card_univ, Fintype.card_fin, hk276.1]; omega :
                        0 < ((Finset.univ.erase i_big).erase j').card)
                      have := hfib_lb j2; have := single_le_sum (fun t _ => Nat.zero_le (fib t).card) hj2
                      by_contra hne5
                      obtain ⟨s, hsS, hsv⟩ := hfib_hit_S j' (by omega) b' hb'j'
                      have : s ∈ G.neighborFinset b' ∩ S := mem_inter.mpr ⟨(G.mem_neighborFinset b' s).mpr hsv, hsS⟩
                      rw [card_eq_zero.mp ((mem_filter.mp hb'B).2.2.choose_spec.2.2)] at this; exact notMem_empty s this
                    by_contra hnz
                    obtain ⟨s, hsS, hsv⟩ := hfib_hit_S_nz j' hfj'_5 b' hb'j' hnz
                    have : s ∈ G.neighborFinset b' ∩ S := mem_inter.mpr ⟨(G.mem_neighborFinset b' s).mpr hsv, hsS⟩
                    rw [card_eq_zero.mp ((mem_filter.mp hb'B).2.2.choose_spec.2.2)] at this; exact notMem_empty s this
                  have hsm_ne : small.Nonempty := by
                    have hsp := add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i_big)
                    have hsp2 := add_sum_erase (Finset.univ.erase i_big) (fun t => (fib t).card) (mem_erase.mpr ⟨hj'_ne, mem_univ j'⟩)
                    obtain ⟨j2, hj2⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hj'_ne, mem_univ j'⟩), card_erase_of_mem (mem_univ i_big), card_univ, Fintype.card_fin, hk276.1]; omega :
                      0 < ((Finset.univ.erase i_big).erase j').card)
                    have hc1 : ((Finset.univ.erase i_big).erase j').card = 1 := by
                      rw [card_erase_of_mem (mem_erase.mpr ⟨hj'_ne, mem_univ j'⟩), card_erase_of_mem (mem_univ i_big), card_univ, Fintype.card_fin, hk276.1]
                    have hsg := eq_of_subset_of_card_le (singleton_subset_iff.mpr hj2) (by rw [card_singleton]; omega)
                    rw [← hsg, sum_singleton] at hsp2
                    have hfj'_5 : (fib j').card = 5 := by
                      by_contra hne5
                      have hfj'_le4 : (fib j').card ≤ 4 := by
                        have hsp3 := add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i_big)
                        have hsp4 := add_sum_erase (Finset.univ.erase i_big) (fun t => (fib t).card) (mem_erase.mpr ⟨hj'_ne, mem_univ j'⟩)
                        obtain ⟨j3, hj3⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hj'_ne, mem_univ j'⟩), card_erase_of_mem (mem_univ i_big), card_univ, Fintype.card_fin, hk276.1]; omega :
                          0 < ((Finset.univ.erase i_big).erase j').card)
                        have := hfib_lb j3
                        have := single_le_sum (fun t _ => Nat.zero_le (fib t).card) hj3
                        omega
                      obtain ⟨s, hsS, hsv⟩ := hfib_hit_S j' hfj'_le4 b' hb'j'
                      have : s ∈ G.neighborFinset b' ∩ S := mem_inter.mpr ⟨(G.mem_neighborFinset b' s).mpr hsv, hsS⟩
                      rw [card_eq_zero.mp ((mem_filter.mp hb'B).2.2.choose_spec.2.2)] at this; exact notMem_empty s this
                    have hfib_j2 : (fib j2).card = 3 := by omega
                    exact ⟨j2, mem_filter.mpr ⟨mem_univ j2, by rw [show 5 - k = 3 by omega]; exact hfib_j2⟩⟩
                  obtain ⟨s₀, hs₀S⟩ := card_pos.mp (by omega : 0 < S.card)
                  obtain ⟨s₁, hs₁⟩ := card_pos.mp (by
                    have hScard2 : S.card = 2 := by rw [hScard, hk276.1]
                    rw [card_erase_of_mem hs₀S, hScard2]
                    norm_num : 0 < (S.erase s₀).card)
                  have hs₁S : s₁ ∈ S := (mem_erase.mp hs₁).2
                  let D := insert s₁ (insert s₀ (insert w₁ (insert z (insert b' Dbase))))
                  have hD_card : D.card ≤ Dbase.card + 5 :=
                    (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ
                      ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ (card_insert_le _ _))))))))
                  have hD_conn : (G.induce (D : Set V)).Connected :=
                    connected_insert_of_adj G (insert s₀ (insert w₁ (insert z (insert b' Dbase))))
                      (connected_insert_of_adj G (insert w₁ (insert z (insert b' Dbase)))
                        (connected_insert_of_adj G (insert z (insert b' Dbase))
                          (connected_insert_of_adj G (insert b' Dbase)
                            (connected_insert_of_adj G Dbase hDb_conn b' a' ha'D ha'b')
                            z b' (mem_insert_self _ _) hb'z.symm)
                          w₁ z (mem_insert_self _ _) (hw₁_z_if_sm hsm_ne))
                        s₀ w₁ (mem_insert_self _ _) (hw₁_S s₀ hs₀S))
                      s₁ w₁ (mem_insert_of_mem (mem_insert_self _ _)) (hw₁_S s₁ hs₁S)
                  let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
                  have hUncov_sub : Uncov ⊆ miss_rem := fun v hv => by
                    have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
                    rcases hpart v with rfl | hvS | ⟨j, hvj⟩
                    · exact absurd (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) hvnotD
                    · exact absurd (hw₁_S v hvS) (hvno w₁ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))
                    · by_cases hj : j = i_big
                      · rw [hj] at hvj; by_contra hno_m
                        rcases hDb_fib v hvj with hvD | ⟨d, hd, hdv⟩ | hm
                        · exact hvnotD (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hvD)))))
                        · exact hvno d (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hd))))) hdv
                        · exact hno_m hm
                      · exfalso
                        by_cases hvB : v ∈ B_oth
                        · rw [hB1, mem_singleton] at hvB
                          exact hvnotD (hvB ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))))
                        · rcases hpair_cov_oth s₀ s₁ hs₀S hs₁S (mem_erase.mp hs₁).1.symm j hj v hvj hvB with h0 | h1
                          · exact hvno s₀ (mem_insert_of_mem (mem_insert_self _ _)) h0
                          · exact hvno s₁ (mem_insert_self _ _) h1
                  have hUncov_le : Uncov.card ≤ miss_rem.card := card_le_card hUncov_sub
                  have habs := cds_absorption G hConn D ⟨z, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))⟩ hD_conn
                  have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by
                    rcases hbud with h1 | h2
                    · rw [hB1, card_singleton] at h1; omega
                    · exfalso; exact (mem_filter.mp hb'j').2.1.2 h2.1
                  have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
                  push_cast at h10r
                  have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
                  linarith
            -- Helper to close when `Dbase` reaches `z` directly while `small.Nonempty`:
            have hclose_z : ∀ (Dbase miss_rem : Finset V) (a' : V),
                (∀ t ∈ fib i_big, t ∈ Dbase ∨ (∃ d ∈ Dbase, G.Adj d t) ∨ t ∈ miss_rem) →
                a' ∈ Dbase → (G.induce (Dbase : Set V)).Connected → G.Adj a' z →
                small.Nonempty → Dbase.card + 4 + miss_rem.card + B_oth.card ≤ Δ → False := by
              intro Dbase miss_rem a' hDb_fib ha'D hDb_conn ha'z hsm hbud
              obtain ⟨s₀, hs₀S⟩ := card_pos.mp (by omega : 0 < S.card)
              obtain ⟨s₁, hs₁⟩ := card_pos.mp (by rw [card_erase_of_mem hs₀S]; omega : 0 < (S.erase s₀).card)
              have hs₁S : s₁ ∈ S := (mem_erase.mp hs₁).2
              let D := insert s₁ (insert s₀ (insert w₁ (insert z Dbase)))
              have hD_card : D.card ≤ Dbase.card + 4 :=
                (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ
                  ((card_insert_le _ _).trans (Nat.succ_le_succ (card_insert_le _ _))))))
              have hD_conn : (G.induce (D : Set V)).Connected :=
                connected_insert_of_adj G (insert s₀ (insert w₁ (insert z Dbase)))
                  (connected_insert_of_adj G (insert w₁ (insert z Dbase))
                    (connected_insert_of_adj G (insert z Dbase)
                      (connected_insert_of_adj G Dbase hDb_conn z a' ha'D ha'z)
                      w₁ z (mem_insert_self _ _) (hw₁_z_if_sm hsm))
                    s₀ w₁ (mem_insert_self _ _) (hw₁_S s₀ hs₀S))
                  s₁ w₁ (mem_insert_of_mem (mem_insert_self _ _)) (hw₁_S s₁ hs₁S)
              let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
              have hUncov_sub : Uncov ⊆ miss_rem ∪ B_oth := fun v hv => by
                have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
                rcases hpart v with rfl | hvS | ⟨j, hvj⟩
                · exact absurd (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) hvnotD
                · exact absurd (hw₁_S v hvS) (hvno w₁ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))
                · by_cases hj : j = i_big
                  · rw [hj] at hvj; by_contra hno_m
                    rcases hDb_fib v hvj with hvD | ⟨d, hd, hdv⟩ | hm
                    · exact hvnotD (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hvD))))
                    · exact hvno d (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hd)))) hdv
                    · exact hno_m (mem_union_left _ hm)
                  · by_cases hvB : v ∈ B_oth
                    · exact mem_union_right _ hvB
                    · exfalso
                      rcases hpair_cov_oth s₀ s₁ hs₀S hs₁S (mem_erase.mp hs₁).1.symm j hj v hvj hvB with h0 | h1
                      · exact hvno s₀ (mem_insert_of_mem (mem_insert_self _ _)) h0
                      · exact hvno s₁ (mem_insert_self _ _) h1
              have hUncov_le : Uncov.card ≤ miss_rem.card + B_oth.card := (card_le_card hUncov_sub).trans (card_union_le _ _)
              have habs := cds_absorption G hConn D ⟨z, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))⟩ hD_conn
              have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by omega
              have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
              push_cast at h10r
              have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
              linarith
            obtain ⟨s₀, hs₀S⟩ := card_pos.mp (by omega : 0 < S.card)
            have hs₀_nK0 : s₀ ∉ K0 := fun h => (hK0_disj s₀ h).1 hs₀S
            obtain ⟨a₀, ha₀K0, b₀, hb₀K0, ha₀b₀⟩ :=
              exists_edge_leaving_k1 G hConn K0 ⟨r₀, hr₀K0⟩ ⟨s₀, mem_sdiff.mpr ⟨mem_univ s₀, hs₀_nK0⟩⟩
            have hD0_conn : (G.induce ((insert a₀ ({r₀} : Finset V) : Finset V) : Set V)).Connected := by
              by_cases har : a₀ = r₀
              · rw [har]
                rw [show ({r₀, r₀} : Finset V) = ({r₀} : Finset V) from by simp]
                exact connected_insert_star G r₀ ∅ (fun _ h => absurd h (notMem_empty _))
              · have h_edge : G.Adj a₀ r₀ := ((hK0_dom a₀ ha₀K0).resolve_left har).symm
                exact isConnectedSet_to_induce_s5 G (isConnectedSet_pair_s5 G h_edge)
            have hD0_card : (insert a₀ ({r₀} : Finset V)).card ≤ 2 := by
              have := card_insert_le a₀ ({r₀} : Finset V); rw [card_singleton] at this; omega
            have hDb_fib0 : ∀ t ∈ fib i_big, t ∈ insert a₀ ({r₀} : Finset V) ∨
                (∃ d ∈ insert a₀ ({r₀} : Finset V), G.Adj d t) ∨ t ∈ miss0 := fun t ht => by
              rcases hK0_fib t ht with hK | hm
              · rcases hK0_dom t hK with rfl | hrt
                · exact Or.inl (mem_insert_of_mem (mem_singleton_self _))
                · exact Or.inr (Or.inl ⟨r₀, mem_insert_of_mem (mem_singleton_self _), hrt⟩)
              · exact Or.inr (Or.inr hm)
            have hDb_z0 : z ∈ insert a₀ ({r₀} : Finset V) ∨
                (∃ d ∈ insert a₀ ({r₀} : Finset V), G.Adj d z) ∨ z ∈ miss0 ∨ small.Nonempty := by
              rcases hK0_z with hzK | hzm | hsm
              · rcases hK0_dom z hzK with rfl | hrz
                · exact Or.inl (mem_insert_of_mem (mem_singleton_self _))
                · exact Or.inr (Or.inl ⟨r₀, mem_insert_of_mem (mem_singleton_self _), hrz⟩)
              · exact Or.inr (Or.inr (Or.inl hzm))
              · exact Or.inr (Or.inr (Or.inr hsm))
            by_cases hb₀_out : b₀ ∈ S ∨ ∃ j, j ≠ i_big ∧ b₀ ∈ fib j
            · exact hclose_mid (insert a₀ ({r₀} : Finset V)) miss0 a₀ b₀ hDb_fib0 hDb_z0
                (mem_insert_self _ _) hD0_conn ha₀b₀ hb₀_out (Or.inl (by omega))
            · rcases hpart b₀ with hb₀z | hb₀S | ⟨j, hb₀j⟩
              · rcases hK0_z with hzK | hzm | hsm
                · exact absurd (hb₀z.symm ▸ hzK) hb₀K0
                · -- `b₀ = z ∈ miss0`: expand `K1 := insert z K0`, `miss1 := miss0.erase z`, `miss1.card = 0`!
                  have hzb₀ : z = b₀ := hb₀z.symm
                  subst hzb₀
                  let K1 := insert z K0
                  let miss1 := miss0.erase z
                  have hmiss1_c : miss1.card ≤ miss0.card - 1 := by dsimp only [miss1]; rw [card_erase_of_mem hzm]
                  have hmiss0_card1 : miss0.card = 1 := by
                    have hpos : 0 < miss0.card := card_pos.mpr ⟨z, hzm⟩
                    have hle : miss0.card ≤ Δ - 6 := by omega
                    omega
                  have hmiss1_0 : miss1.card = 0 := by
                    dsimp only [miss1]
                    rw [card_erase_of_mem hzm, hmiss0_card1]
                  have hK1_conn : (G.induce (K1 : Set V)).Connected := connected_insert_of_adj G K0 hK0_conn z a₀ ha₀K0 ha₀b₀
                  have hs₀_nK1 : s₀ ∉ K1 := fun h => by
                    rcases mem_insert.mp h with h1 | h2; exact hzS (h1 ▸ hs₀S); exact hs₀_nK0 h2
                  obtain ⟨a₁, ha₁K1, b₁, hb₁K1, ha₁b₁⟩ :=
                    exists_edge_leaving_k1 G hConn K1 ⟨r₀, mem_insert_of_mem hr₀K0⟩ ⟨s₀, mem_sdiff.mpr ⟨mem_univ s₀, hs₀_nK1⟩⟩
                  have hb₁_out : b₁ ∈ S ∨ ∃ j, j ≠ i_big ∧ b₁ ∈ fib j := by
                    rcases hpart b₁ with hb₁z | hb₁S | ⟨j', hb₁j'⟩
                    · exact absurd (mem_insert_self _ _) (hb₁z ▸ hb₁K1)
                    · exact Or.inl hb₁S
                    · by_cases hji : j' = i_big
                      · exfalso
                        rcases hK0_fib b₁ (hji ▸ hb₁j') with hK | hm
                        · exact hb₁K1 (mem_insert_of_mem hK)
                        · have hm1 : b₁ = z := by
                            by_contra hne
                            have hbm : b₁ ∈ miss1 := mem_erase.mpr ⟨hne, hm⟩
                            rw [card_eq_zero.mp hmiss1_0] at hbm; exact notMem_empty b₁ hbm
                          exact hb₁K1 (hm1 ▸ mem_insert_self _ _)
                      · exact Or.inr ⟨j', hji, hb₁j'⟩
                  by_cases ha₁z : a₁ = z
                  · let Dbase := insert z (insert a₀ ({r₀} : Finset V))
                    have hDc : Dbase.card ≤ 3 := (card_insert_le _ _).trans (Nat.succ_le_succ hD0_card)
                    have hDconn : (G.induce (Dbase : Set V)).Connected :=
                      connected_insert_of_adj G (insert a₀ ({r₀} : Finset V)) hD0_conn z a₀ (mem_insert_self _ _) ha₀b₀
                    exact hclose_mid Dbase miss1 a₁ b₁
                      (fun t ht => by
                        rcases hDb_fib0 t ht with h1 | h2 | hm
                        · exact Or.inl (mem_insert_of_mem h1)
                        · exact Or.inr (Or.inl (by obtain ⟨d, hd, hdt⟩ := h2; exact ⟨d, mem_insert_of_mem hd, hdt⟩))
                        · by_cases htz : t = z
                          · exact Or.inl (htz ▸ mem_insert_self _ _)
                          · exact Or.inr (Or.inr (mem_erase.mpr ⟨htz, hm⟩)))
                      (Or.inl (mem_insert_self _ _))
                      (ha₁z ▸ mem_insert_self _ _) hDconn ha₁b₁ hb₁_out (Or.inl (by omega))
                  · have ha₁K0 : a₁ ∈ K0 := (mem_insert.mp ha₁K1).resolve_left ha₁z
                    let Dbase := insert a₁ ({r₀} : Finset V)
                    have hDc : Dbase.card ≤ 2 := by have := card_insert_le a₁ ({r₀} : Finset V); rw [card_singleton] at this; omega
                    have hDconn : (G.induce (Dbase : Set V)).Connected := by
                      dsimp only [Dbase]
                      by_cases har : a₁ = r₀
                      · rw [har]
                        rw [show ({r₀, r₀} : Finset V) = ({r₀} : Finset V) from by simp]
                        exact connected_insert_star G r₀ ∅ (fun _ h => absurd h (notMem_empty _))
                      · have h_edge : G.Adj a₁ r₀ := ((hK0_dom a₁ ha₁K0).resolve_left har).symm
                        exact isConnectedSet_to_induce_s5 G (isConnectedSet_pair_s5 G h_edge)
                    exact hclose_mid Dbase miss0 a₁ b₁
                      (fun t ht => by
                        rcases hK0_fib t ht with hK | hm
                        · rcases hK0_dom t hK with rfl | hrt
                          · exact Or.inl (mem_insert_of_mem (mem_singleton_self _))
                          · exact Or.inr (Or.inl ⟨r₀, mem_insert_of_mem (mem_singleton_self _), hrt⟩)
                        · exact Or.inr (Or.inr hm))
                      (Or.inr (Or.inr (Or.inl hzm)))
                      (mem_insert_self _ _) hDconn ha₁b₁ hb₁_out (Or.inl (by omega))
                · exact hclose_z (insert a₀ ({r₀} : Finset V)) miss0 a₀ hDb_fib0 (mem_insert_self _ _) hD0_conn (hb₀z ▸ ha₀b₀) hsm (by omega)
              · exact absurd (Or.inl hb₀S) hb₀_out
              · by_cases hj : j = i_big
                · have hb₀_miss : b₀ ∈ miss0 := (hK0_fib b₀ (hj ▸ hb₀j)).resolve_left hb₀K0
                  let K1 := insert b₀ K0
                  let miss1 := miss0.erase b₀
                  have hmiss1_c : miss1.card ≤ miss0.card - 1 := by dsimp only [miss1]; rw [card_erase_of_mem hb₀_miss]
                  have hmiss0_card1 : miss0.card = 1 := by
                    have hpos : 0 < miss0.card := card_pos.mpr ⟨b₀, hb₀_miss⟩
                    have hle : miss0.card ≤ Δ - 6 := by omega
                    omega
                  have hmiss1_0 : miss1.card = 0 := by
                    dsimp only [miss1]
                    rw [card_erase_of_mem hb₀_miss, hmiss0_card1]
                  have hK1_conn : (G.induce (K1 : Set V)).Connected := connected_insert_of_adj G K0 hK0_conn b₀ a₀ ha₀K0 ha₀b₀
                  have hs₀_nK1 : s₀ ∉ K1 := fun h => by
                    rcases mem_insert.mp h with h1 | h2
                    · exact (mem_filter.mp hb₀j).2.1.2 (h1 ▸ hs₀S)
                    · exact hs₀_nK0 h2
                  obtain ⟨a₁, ha₁K1, b₁, hb₁K1, ha₁b₁⟩ :=
                    exists_edge_leaving_k1 G hConn K1 ⟨r₀, mem_insert_of_mem hr₀K0⟩ ⟨s₀, mem_sdiff.mpr ⟨mem_univ s₀, hs₀_nK1⟩⟩
                  by_cases ha₁b₀ : a₁ = b₀
                  · let Dbase := insert b₀ (insert a₀ ({r₀} : Finset V))
                    have hDc : Dbase.card ≤ 3 := (card_insert_le _ _).trans (Nat.succ_le_succ hD0_card)
                    have hDconn : (G.induce (Dbase : Set V)).Connected :=
                      connected_insert_of_adj G (insert a₀ ({r₀} : Finset V)) hD0_conn b₀ a₀ (mem_insert_self _ _) ha₀b₀
                    have hDb1_fib : ∀ t ∈ fib i_big, t ∈ Dbase ∨ (∃ d ∈ Dbase, G.Adj d t) ∨ t ∈ miss1 := fun t ht => by
                      rcases hDb_fib0 t ht with h1 | h2 | hm
                      · exact Or.inl (mem_insert_of_mem h1)
                      · exact Or.inr (Or.inl (by obtain ⟨d, hd, hdt⟩ := h2; exact ⟨d, mem_insert_of_mem hd, hdt⟩))
                      · by_cases htb : t = b₀
                        · exact Or.inl (htb ▸ mem_insert_self _ _)
                        · exact Or.inr (Or.inr (mem_erase.mpr ⟨htb, hm⟩))
                    have hDb1_z : z ∈ Dbase ∨ (∃ d ∈ Dbase, G.Adj d z) ∨ z ∈ miss1 ∨ small.Nonempty := by
                      rcases hDb_z0 with hzD | ⟨d, hd, hdz'⟩ | hzm | hsm
                      · exact Or.inl (mem_insert_of_mem hzD)
                      · exact Or.inr (Or.inl ⟨d, mem_insert_of_mem hd, hdz'⟩)
                      · have hzb₀ : z ≠ b₀ := fun h => (mem_filter.mp hb₀j).2.1.1 h.symm
                        exact Or.inr (Or.inr (Or.inl (mem_erase.mpr ⟨hzb₀, hzm⟩)))
                      · exact Or.inr (Or.inr (Or.inr hsm))
                    rcases hpart b₁ with hb₁z | hb₁S | ⟨j', hb₁j'⟩
                    · have hzb₁ : z = b₁ := hb₁z.symm
                      subst hzb₁
                      rcases hK0_z with hzK | hzm | hsm
                      · exact absurd (mem_insert_of_mem hzK) hb₁K1
                      · have hzb₀ : z ≠ b₀ := fun h => (mem_filter.mp hb₀j).2.1.1 h.symm
                        have hzm1 : z ∈ miss1 := mem_erase.mpr ⟨hzb₀, hzm⟩
                        rw [card_eq_zero.mp hmiss1_0] at hzm1; exact notMem_empty z hzm1
                      · exact hclose_z Dbase miss1 a₁ hDb1_fib (ha₁b₀ ▸ mem_insert_self _ _) hDconn ha₁b₁ hsm (by omega)
                    · exact hclose_mid Dbase miss1 a₁ b₁ hDb1_fib hDb1_z (ha₁b₀ ▸ mem_insert_self _ _) hDconn ha₁b₁ (Or.inl hb₁S) (Or.inl (by omega))
                    · by_cases hji' : j' = i_big
                      · exfalso
                        rcases hK0_fib b₁ (hji' ▸ hb₁j') with hK | hm
                        · exact hb₁K1 (mem_insert_of_mem hK)
                        · have hbb : b₁ = b₀ := by
                            by_contra hne
                            have hbm : b₁ ∈ miss1 := mem_erase.mpr ⟨hne, hm⟩
                            rw [card_eq_zero.mp hmiss1_0] at hbm; exact notMem_empty b₁ hbm
                          exact hb₁K1 (hbb ▸ mem_insert_self _ _)
                      · exact hclose_mid Dbase miss1 a₁ b₁ hDb1_fib hDb1_z (ha₁b₀ ▸ mem_insert_self _ _) hDconn ha₁b₁ (Or.inr ⟨j', hji', hb₁j'⟩) (Or.inl (by omega))
                  · have ha₁K0 : a₁ ∈ K0 := (mem_insert.mp ha₁K1).resolve_left ha₁b₀
                    let Dbase := insert a₁ ({r₀} : Finset V)
                    have hDc : Dbase.card ≤ 2 := by have := card_insert_le a₁ ({r₀} : Finset V); rw [card_singleton] at this; omega
                    have hDconn : (G.induce (Dbase : Set V)).Connected := by
                      dsimp only [Dbase]
                      by_cases har : a₁ = r₀
                      · rw [har]
                        rw [show ({r₀, r₀} : Finset V) = ({r₀} : Finset V) from by simp]
                        exact connected_insert_star G r₀ ∅ (fun _ h => absurd h (notMem_empty _))
                      · have h_edge : G.Adj a₁ r₀ := ((hK0_dom a₁ ha₁K0).resolve_left har).symm
                        exact isConnectedSet_to_induce_s5 G (isConnectedSet_pair_s5 G h_edge)
                    have hDb1_fib : ∀ t ∈ fib i_big, t ∈ Dbase ∨ (∃ d ∈ Dbase, G.Adj d t) ∨ t ∈ miss0 := fun t ht => by
                      rcases hK0_fib t ht with hK | hm
                      · rcases hK0_dom t hK with rfl | hrt
                        · exact Or.inl (mem_insert_of_mem (mem_singleton_self _))
                        · exact Or.inr (Or.inl ⟨r₀, mem_insert_of_mem (mem_singleton_self _), hrt⟩)
                      · exact Or.inr (Or.inr hm)
                    have hDb1_z : z ∈ Dbase ∨ (∃ d ∈ Dbase, G.Adj d z) ∨ z ∈ miss0 ∨ small.Nonempty := by
                      rcases hK0_z with hzK | hzm | hsm
                      · rcases hK0_dom z hzK with rfl | hrz
                        · exact Or.inl (mem_insert_of_mem (mem_singleton_self _))
                        · exact Or.inr (Or.inl ⟨r₀, mem_insert_of_mem (mem_singleton_self _), hrz⟩)
                      · exact Or.inr (Or.inr (Or.inl hzm))
                      · exact Or.inr (Or.inr (Or.inr hsm))
                    rcases hpart b₁ with hb₁z | hb₁S | ⟨j', hb₁j'⟩
                    · have hzb₁ : z = b₁ := hb₁z.symm
                      subst hzb₁
                      rcases hK0_z with hzK | hzm | hsm
                      · exact absurd (mem_insert_of_mem hzK) hb₁K1
                      · have hzb₀ : z ≠ b₀ := fun h => (mem_filter.mp hb₀j).2.1.1 h.symm
                        have hzm1 : z ∈ miss1 := mem_erase.mpr ⟨hzb₀, hzm⟩
                        rw [card_eq_zero.mp hmiss1_0] at hzm1; exact notMem_empty z hzm1
                      · exact hclose_z Dbase miss0 a₁ hDb1_fib (mem_insert_self _ _) hDconn ha₁b₁ hsm (by omega)
                    · exact hclose_mid Dbase miss0 a₁ b₁ hDb1_fib hDb1_z (mem_insert_self _ _) hDconn ha₁b₁ (Or.inl hb₁S) (Or.inl (by omega))
                    · by_cases hji' : j' = i_big
                      · exfalso
                        rcases hK0_fib b₁ (hji' ▸ hb₁j') with hK | hm
                        · exact hb₁K1 (mem_insert_of_mem hK)
                        · have hbb : b₁ = b₀ := by
                            by_contra hne
                            have hbm : b₁ ∈ miss1 := mem_erase.mpr ⟨hne, hm⟩
                            rw [card_eq_zero.mp hmiss1_0] at hbm; exact notMem_empty b₁ hbm
                          exact hb₁K1 (hbb ▸ mem_insert_self _ _)
                      · exact hclose_mid Dbase miss0 a₁ b₁ hDb1_fib hDb1_z (mem_insert_self _ _) hDconn ha₁b₁ (Or.inr ⟨j', hji', hb₁j'⟩) (Or.inl (by omega))
                · exact absurd (Or.inr ⟨j, hj, hb₀j⟩) hb₀_out
          by_cases hsm_ne : small.Nonempty
          · have hnzr₀ : ¬ G.Adj z r₀ := fun h => hsm_zr ⟨hsm_ne, h⟩
            let K0 := (fib i_big) ∩ insert r₀ (G.neighborFinset r₀)
            let miss0 := (fib i_big) \ K0
            have hmiss0_le : miss0.card ≤ (fib i_big).card - 6 := by
              have heq : miss0 = ((fib i_big).erase r₀) \ G.neighborFinset r₀ := by
                ext t; simp only [miss0, K0, mem_sdiff, mem_inter, mem_insert, mem_erase, G.mem_neighborFinset]
                constructor
                · rintro ⟨htf, hno'⟩; exact ⟨⟨fun h => hno' ⟨htf, Or.inl h⟩, htf⟩, fun h => hno' ⟨htf, Or.inr h⟩⟩
                · rintro ⟨⟨hne, htf⟩, hno'⟩; exact ⟨htf, fun ⟨_, h⟩ => h.elim hne hno'⟩
              rw [heq, card_sdiff]
              have hsub2 : G.neighborFinset r₀ ⊆ G.neighborFinset r₀ ∩ (fib i_big).erase r₀ := fun t ht => by
                rcases mem_union.mp (hr₀_sub ht) with hF | hz'
                · exact mem_inter.mpr ⟨ht, hF⟩
                · exact absurd (mem_singleton.mp hz' ▸ (G.mem_neighborFinset r₀ t).mp ht).symm hnzr₀
              have h1 : (G.neighborFinset r₀).card ≤ (G.neighborFinset r₀ ∩ (fib i_big).erase r₀).card := card_le_card hsub2
              have h2 : (G.neighborFinset r₀ ∩ (fib i_big).erase r₀).card ≤ (G.neighborFinset r₀).card := card_le_card inter_subset_left
              rw [card_erase_of_mem hr₀_fib]
              have hdeg := hrest r₀ hr₀z; rw [← G.card_neighborFinset_eq_degree] at hdeg
              omega
            have hmb : miss0.card + B_oth.card ≤ Δ - 6 := by
              by_cases hk276 : k = 2 ∧ Δ = 7 ∧ (fib i_big).card = 6
              · rw [if_pos hk276] at hBoth_le; omega
              · rw [if_neg hk276] at hBoth_le
                by_cases hk27 : k = 2 ∧ Δ = 7
                · rw [if_pos hk27] at hfib_big_ub; omega
                · rw [if_neg hk27] at hfib_big_ub; omega
            exact hclose_K_gen K0 miss0
              (fun t ht => by by_cases htK : t ∈ K0; exact Or.inl htK; exact Or.inr (mem_sdiff.mpr ⟨ht, htK⟩))
              (Or.inr (Or.inr hsm_ne))
              (fun t ht => by rcases mem_insert.mp (mem_inter.mp ht).2 with rfl | h2; exact Or.inl rfl; exact Or.inr ((G.mem_neighborFinset r₀ t).mp h2))
              (mem_inter.mpr ⟨hr₀_fib, mem_insert_self _ _⟩)
              (by
                change (G.induce ((fib i_big ∩ insert r₀ (G.neighborFinset r₀) : Finset V) : Set V)).Connected
                rw [← Finset.insert_erase (mem_inter.mpr ⟨hr₀_fib, mem_insert_self _ _⟩)]
                exact
                  (connected_insert_star G r₀ ((fib i_big ∩ insert r₀ (G.neighborFinset r₀)).erase r₀) fun t ht => by
                    rcases mem_insert.mp (mem_inter.mp (mem_erase.mp ht).2).2 with h1 | h2
                    · exact absurd h1 (mem_erase.mp ht).1
                    · exact (G.mem_neighborFinset r₀ t).mp h2))
              hmb
              (fun t ht => by
                have htf := (mem_inter.mp ht).1
                exact ⟨(mem_filter.mp htf).2.1.2, fun j hj htj =>
                  (Finset.disjoint_left.mp (hfib_disj (mem_univ i_big) (mem_univ j) hj.symm)) htf htj⟩)
          · -- `small = ∅`: only `k = 2, Δ = 7, (fib i_big).card = 6`, `B_oth = ∅`!
            have hBoth0 := hBoth0_if_nosm hsm_ne
            have hk276 : k = 2 ∧ Δ = 7 ∧ (fib i_big).card = 6 := by
              by_contra hnot
              have hsp := add_sum_erase Finset.univ (fun j => (fib j).card) (mem_univ i_big)
              by_cases hk2_eq : k = 2
              · have hge8 : 8 ≤ ∑ j ∈ Finset.univ.erase i_big, (fib j).card := by
                  calc 8 = ∑ _j ∈ Finset.univ.erase i_big, 4 := by
                        rw [sum_const, card_erase_of_mem (mem_univ i_big), card_univ, Fintype.card_fin, hk2_eq]; norm_num
                    _ ≤ _ := sum_le_sum fun j _ => by
                        have hne : (fib j).card ≠ 3 := fun h => hsm_ne ⟨j, mem_filter.mpr ⟨mem_univ j, by omega⟩⟩
                        have := hfib_lb j; omega
                omega
              · have hk3_eq : k = 3 := by omega
                have hge9 : 9 ≤ ∑ j ∈ Finset.univ.erase i_big, (fib j).card := by
                  calc 9 = ∑ _j ∈ Finset.univ.erase i_big, 3 := by
                        rw [sum_const, card_erase_of_mem (mem_univ i_big), card_univ, Fintype.card_fin, hk3_eq]; norm_num
                    _ ≤ _ := sum_le_sum fun j _ => by
                        have hne : (fib j).card ≠ 2 := fun h => hsm_ne ⟨j, mem_filter.mpr ⟨mem_univ j, by omega⟩⟩
                        have := hfib_lb j; omega
                omega
            let K0 := (insert z (fib i_big)) ∩ insert r₀ (G.neighborFinset r₀)
            let miss0 := (insert z (fib i_big)) \ K0
            have hmiss0_le : miss0.card ≤ 1 := by
              have heq : miss0 = (insert z ((fib i_big).erase r₀)) \ G.neighborFinset r₀ := by
                ext t; simp only [miss0, K0, mem_sdiff, mem_inter, mem_insert, mem_erase, G.mem_neighborFinset]
                constructor
                · rintro ⟨rfl | htf, hno'⟩; exact ⟨Or.inl rfl, fun h => hno' ⟨Or.inl rfl, Or.inr h⟩⟩
                  exact ⟨Or.inr ⟨fun h => hno' ⟨Or.inr htf, Or.inl h⟩, htf⟩, fun h => hno' ⟨Or.inr htf, Or.inr h⟩⟩
                · rintro ⟨rfl | ⟨hne, htf⟩, hno'⟩; exact ⟨Or.inl rfl, fun ⟨_, h⟩ => h.elim (fun h1 => hr₀z h1.symm) hno'⟩
                  exact ⟨Or.inr htf, fun ⟨_, h⟩ => h.elim hne hno'⟩
              rw [heq, card_sdiff]
              have hsub2 : G.neighborFinset r₀ ⊆ G.neighborFinset r₀ ∩ insert z ((fib i_big).erase r₀) := fun t ht => by
                rcases mem_union.mp (hr₀_sub ht) with hF | hz'
                · exact mem_inter.mpr ⟨ht, mem_insert_of_mem hF⟩
                · rw [mem_singleton.mp hz'] at ht ⊢; exact mem_inter.mpr ⟨ht, mem_insert_self _ _⟩
              have h1 := card_le_card hsub2
              have hzf : z ∉ (fib i_big).erase r₀ := fun h => (mem_filter.mp (mem_of_mem_erase h)).2.1.1 rfl
              have hcz : (insert z ((fib i_big).erase r₀)).card = (fib i_big).card := by
                rw [card_insert_of_notMem hzf, card_erase_of_mem hr₀_fib]; omega
              omega
            have hBoth_c0 : B_oth.card = 0 := by rw [hBoth0, card_empty]
            exact hclose_K_gen K0 miss0
              (fun t ht => by by_cases htK : t ∈ K0; exact Or.inl htK; exact Or.inr (mem_sdiff.mpr ⟨mem_insert_of_mem ht, htK⟩))
              (by by_cases hzK : z ∈ K0; exact Or.inl hzK; exact Or.inr (Or.inl (mem_sdiff.mpr ⟨mem_insert_self _ _, hzK⟩)))
              (fun t ht => by rcases mem_insert.mp (mem_inter.mp ht).2 with rfl | h2; exact Or.inl rfl; exact Or.inr ((G.mem_neighborFinset r₀ t).mp h2))
              (mem_inter.mpr ⟨mem_insert_of_mem hr₀_fib, mem_insert_self _ _⟩)
              (by
                change (G.induce (((insert z (fib i_big)) ∩ insert r₀ (G.neighborFinset r₀) : Finset V) : Set V)).Connected
                rw [← Finset.insert_erase (mem_inter.mpr ⟨mem_insert_of_mem hr₀_fib, mem_insert_self _ _⟩)]
                exact
                  (connected_insert_star G r₀ (((insert z (fib i_big)) ∩ insert r₀ (G.neighborFinset r₀)).erase r₀) fun t ht => by
                    rcases mem_insert.mp (mem_inter.mp (mem_erase.mp ht).2).2 with h1 | h2
                    · exact absurd h1 (mem_erase.mp ht).1
                    · exact (G.mem_neighborFinset r₀ t).mp h2))
              (by omega)
              (fun t ht => by
                rcases mem_insert.mp (mem_inter.mp ht).1 with rfl | htf
                · exact ⟨hzS, fun j _ htj => (mem_filter.mp htj).2.1.1 rfl⟩
                · exact ⟨(mem_filter.mp htf).2.1.2, fun j hj htj =>
                    (Finset.disjoint_left.mp (hfib_disj (mem_univ i_big) (mem_univ j) hj.symm)) htf htj⟩)
      · push Not at hex_6
        have hUR_sub_Nz : U_R ⊆ G.neighborFinset z := fun v hv => by
          obtain ⟨i, hvi, hfi5, _⟩ := hUR_sub v hv
          have hfi_le5 : (fib i).card ≤ 5 := by
            by_contra h6
            have hnone : U_R ∩ fib i = ∅ := hex_6 i (by omega)
            have hmem : v ∈ U_R ∩ fib i := mem_inter.mpr ⟨hv, hvi⟩
            rw [hnone] at hmem; exact notMem_empty v hmem
          exact (G.mem_neighborFinset z v).mpr (hUR_z_if5 i (by omega) v (mem_inter.mpr ⟨hv, hvi⟩))
        have hdj_sm_UR : Disjoint (small.biUnion fib) U_R := Finset.disjoint_left.mpr fun v hv1 hv2 => by
          obtain ⟨j, hj, hvj⟩ := mem_biUnion.mp hv1; obtain ⟨i, hvi, hfi5, _⟩ := hUR_sub v hv2
          have hij : j = i := by by_contra hne; exact (Finset.disjoint_left.mp (hfib_disj (mem_univ j) (mem_univ i) hne)) hvj hvi
          have := (mem_filter.mp hj).2; rw [hij] at this; omega
        have hNz_sum : (small.biUnion fib).card + U_R.card ≤ 4 := by
          have h1 := card_le_card (union_subset hsmall_sub_Nz hUR_sub_Nz)
          rw [card_union_of_disjoint hdj_sm_UR, G.card_neighborFinset_eq_degree] at h1; omega
        have hsm_card : (small.biUnion fib).card = small.card * (5 - k) := by
          rw [card_biUnion (hfib_disj.subset (subset_univ _))]
          calc ∑ i ∈ small, (fib i).card = ∑ _i ∈ small, (5 - k) := sum_congr rfl fun i hi => (mem_filter.mp hi).2
            _ = small.card * (5 - k) := by rw [sum_const, smul_eq_mul]
        by_cases hk3_eq : k = 3
        · have hsm_pos : small.Nonempty := by
            by_contra hsm_e; rw [not_nonempty_iff_eq_empty] at hsm_e
            have hge12 : 12 ≤ ∑ i : Fin (k + 1), (fib i).card := by
              calc 12 = ∑ _i : Fin (k + 1), 3 := by rw [sum_const, card_univ, Fintype.card_fin, hk3_eq]; norm_num
                _ ≤ _ := sum_le_sum fun i _ => by
                    have hne : (fib i).card ≠ 2 := fun h => by
                      have : i ∈ small := mem_filter.mpr ⟨mem_univ i, by omega⟩; rw [hsm_e] at this; exact notMem_empty i this
                    have := hfib_lb i; omega
            by_cases hΔ5 : Δ ≤ 5; omega
            -- At `Δ = 6, 7` (`sum = 12` or `13`), no fiber has size 5 (`3 + 3 + 3 + 5 = 14 > 13`)!
            have hz_ge1 : 1 ≤ U_R.card := by
              by_cases hΔ4' : Δ = 4; omega
              omega
            obtain ⟨v₀, hv₀⟩ := card_pos.mp hz_ge1
            obtain ⟨i₀, _, hfi₀5, _⟩ := hUR_sub v₀ hv₀
            have hsp := add_sum_erase Finset.univ (fun j => (fib j).card) (mem_univ i₀)
            have hge9 : 9 ≤ ∑ j ∈ Finset.univ.erase i₀, (fib j).card := by
              calc 9 = ∑ _j ∈ Finset.univ.erase i₀, 3 := by
                    rw [sum_const, card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin, hk3_eq]; norm_num
                _ ≤ _ := sum_le_sum fun j _ => by
                    have hne : (fib j).card ≠ 2 := fun h => by
                      have : j ∈ small := mem_filter.mpr ⟨mem_univ j, by omega⟩; rw [hsm_e] at this; exact notMem_empty j this
                    have := hfib_lb j; omega
            omega
          have hUR_pos : 1 ≤ U_R.card := by
            have hz_nU : z ∉ U₀ := fun h => (mem_filter.mp h).2 w₁ (mem_insert_self _ _) (hw₁_z_if_sm hsm_pos).symm
            dsimp only [U_R]; rw [erase_eq_of_notMem hz_nU]; omega
          obtain ⟨v₀, hv₀⟩ := card_pos.mp hUR_pos
          obtain ⟨i₀, hvi₀, hfi₀, _⟩ := hUR_sub v₀ hv₀
          have hfi₀_5 : (fib i₀).card = 5 := by
            by_contra h6
            have hnone : U_R ∩ fib i₀ = ∅ := hex_6 i₀ (by omega)
            have hmem : v₀ ∈ U_R ∩ fib i₀ := mem_inter.mpr ⟨hv₀, hvi₀⟩
            rw [hnone] at hmem; exact notMem_empty v₀ hmem
          have hsp := add_sum_erase Finset.univ (fun j => (fib j).card) (mem_univ i₀)
          have hsm_ge : 2 ≤ small.card := by
            by_contra hsm_le1
            have hge8 : 8 ≤ ∑ j ∈ Finset.univ.erase i₀, (fib j).card := by
              by_cases hsm0 : small.card = 0
              · calc 8 ≤ 3 * 3 := by omega
                  _ = ∑ _j ∈ Finset.univ.erase i₀, 3 := by rw [sum_const, card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin, hk3_eq]; norm_num
                  _ ≤ _ := sum_le_sum fun j _ => by
                      have hne : (fib j).card ≠ 2 := fun h => by
                        have : j ∈ small := mem_filter.mpr ⟨mem_univ j, by omega⟩; rw [card_eq_zero.mp hsm0] at this; exact notMem_empty j this
                      have := hfib_lb j; omega
              · have hsm1 : small.card = 1 := by omega
                obtain ⟨j_sm, hj_sm⟩ := card_eq_one.mp hsm1
                have hi₀_ne : i₀ ≠ j_sm := fun h => by
                  have hj_sm_small : j_sm ∈ small := by rw [hj_sm]; exact mem_singleton_self j_sm
                  have hj_sm_card : (fib j_sm).card = 5 - k := (mem_filter.mp hj_sm_small).2
                  rw [← h] at hj_sm_card
                  omega
                have hj_er : j_sm ∈ Finset.univ.erase i₀ := mem_erase.mpr ⟨hi₀_ne.symm, mem_univ _⟩
                have hsp2 := add_sum_erase (Finset.univ.erase i₀) (fun j => (fib j).card) hj_er
                have hc2 : ((Finset.univ.erase i₀).erase j_sm).card = 2 := by
                  rw [card_erase_of_mem hj_er, card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin, hk3_eq]
                have hge6 : 6 ≤ ∑ j ∈ (Finset.univ.erase i₀).erase j_sm, (fib j).card := by
                  calc 6 = ∑ _j ∈ (Finset.univ.erase i₀).erase j_sm, 3 := by rw [sum_const, hc2, smul_eq_mul]
                    _ ≤ _ := sum_le_sum fun j hj => by
                        have hne : (fib j).card ≠ 2 := fun h => by
                          have : j ∈ small := mem_filter.mpr ⟨mem_univ j, by omega⟩
                          rw [hj_sm, mem_singleton] at this; exact (mem_erase.mp hj).1 this
                        have := hfib_lb j; omega
                have := hfib_lb j_sm; omega
            have hΔ7 : Δ = 7 := by omega
            have hsmall_1 : small.card = 1 := by
              by_contra h0
              have hge9 : 9 ≤ ∑ j ∈ Finset.univ.erase i₀, (fib j).card := by
                calc 9 = ∑ _j ∈ Finset.univ.erase i₀, 3 := by rw [sum_const, card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin, hk3_eq]; norm_num
                  _ ≤ _ := sum_le_sum fun j _ => by
                      have hne : (fib j).card ≠ 2 := fun h => by
                        have hj_small : j ∈ small := mem_filter.mpr ⟨mem_univ j, by omega⟩
                        have hsm0 : small.card = 0 := by omega
                        rw [card_eq_zero.mp hsm0] at hj_small; exact notMem_empty j hj_small
                      have := hfib_lb j; omega
              omega
            rw [hsmall_1] at hsm_card; omega
          have hbiUnion_ge4 : 4 ≤ (small.biUnion fib).card := by
            rw [hsm_card]
            have h5k : 5 - k = 2 := by omega
            rw [h5k]
            nlinarith [hsm_ge]
          omega
        · have hk2_eq : k = 2 := by omega
          by_cases hsm_e : small = ∅
          · have hUR_pos : 1 ≤ U_R.card := by
              by_cases hΔ4_eq : Δ = 4
              · exfalso
                have hge12 : 12 ≤ ∑ i : Fin (k + 1), (fib i).card := by
                  calc 12 = ∑ _i : Fin (k + 1), 4 := by rw [sum_const, card_univ, Fintype.card_fin, hk2_eq]; norm_num
                    _ ≤ _ := sum_le_sum fun i _ => by
                        have hne : (fib i).card ≠ 3 := fun h => by
                          have : i ∈ small := mem_filter.mpr ⟨mem_univ i, by omega⟩; rw [hsm_e] at this; exact notMem_empty i this
                        have := hfib_lb i; omega
                omega
              · omega
            obtain ⟨v₀, hv₀⟩ := card_pos.mp hUR_pos
            obtain ⟨i₀, hvi₀, hfi₀, hv₀_S0⟩ := hUR_sub v₀ hv₀
            have hfi₀5 : (fib i₀).card = 5 := by
              by_contra h6
              have hnone : U_R ∩ fib i₀ = ∅ := hex_6 i₀ (by omega)
              have hmem : v₀ ∈ U_R ∩ fib i₀ := mem_inter.mpr ⟨hv₀, hvi₀⟩
              rw [hnone] at hmem; exact notMem_empty v₀ hmem
            have hv₀z : G.Adj z v₀ := hUR_z_if5 i₀ hfi₀5 v₀ (mem_inter.mpr ⟨hv₀, hvi₀⟩)
            obtain ⟨⟨hv₀z', hv₀nS⟩, hfv₀⟩ := (mem_filter.mp hvi₀).2
            have hv₀_all : ∀ t ∈ insert z (fib i₀), t = v₀ ∨ G.Adj v₀ t := by
              have hsub : G.neighborFinset v₀ ⊆ insert z ((fib i₀).erase v₀) := fun t ht => by
                have hvt := (G.mem_neighborFinset v₀ t).mp ht
                by_cases htz : t = z; exact htz ▸ mem_insert_self _ _
                by_cases htS : t ∈ S
                · exfalso; have : t ∈ G.neighborFinset v₀ ∩ S := mem_inter.mpr ⟨ht, htS⟩
                  rw [card_eq_zero.mp hv₀_S0] at this; exact notMem_empty t this
                exact mem_insert_of_mem (mem_erase.mpr ⟨hvt.ne.symm, mem_filter.mpr ⟨mem_univ t, ⟨htz, htS⟩,
                  (hno ⟨v₀, hv₀z', hv₀nS⟩ ⟨t, htz, htS⟩ hvt).symm.trans hfv₀⟩⟩)
              have hzf : z ∉ (fib i₀).erase v₀ := fun h => (mem_filter.mp (mem_of_mem_erase h)).2.1.1 rfl
              have hc5 : (insert z ((fib i₀).erase v₀)).card = 5 := by
                rw [card_insert_of_notMem hzf, card_erase_of_mem hvi₀, hfi₀5]
              have hdeg := hrest v₀ hv₀z'; rw [← G.card_neighborFinset_eq_degree] at hdeg
              have heq := eq_of_subset_of_card_le hsub (by omega)
              intro t ht; rcases mem_insert.mp ht with htz | htf
              · rw [htz]
                exact Or.inr ((G.mem_neighborFinset v₀ z).mp (heq ▸ mem_insert_self _ _))
              · by_cases htv : t = v₀; exact Or.inl htv
                exact Or.inr ((G.mem_neighborFinset v₀ t).mp (heq ▸ mem_insert_of_mem (mem_erase.mpr ⟨htv, htf⟩)))
            have hΔ67 : 6 ≤ Δ := by
              have hsp := add_sum_erase Finset.univ (fun j => (fib j).card) (mem_univ i₀)
              have hge8 : 8 ≤ ∑ j ∈ Finset.univ.erase i₀, (fib j).card := by
                calc 8 = ∑ _j ∈ Finset.univ.erase i₀, 4 := by
                      rw [sum_const, card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin, hk2_eq]; norm_num
                  _ ≤ _ := sum_le_sum fun j _ => by
                      have hne : (fib j).card ≠ 3 := fun h => by
                        have : j ∈ small := mem_filter.mpr ⟨mem_univ j, by omega⟩; rw [hsm_e] at this; exact notMem_empty j this
                      have := hfib_lb j; omega
              omega
            let B5 := Finset.univ.filter (fun v => v ∉ insert z S ∧ ∃ j, j ≠ i₀ ∧ v ∈ fib j ∧ (G.neighborFinset v ∩ S).card = 0)
            have hB5_sub_Nz : B5 ⊆ G.neighborFinset z := fun v hv => by
              obtain ⟨_, j, hj_ne, hvj, hS0⟩ := (mem_filter.mp hv).2
              have hfj_le5 : (fib j).card ≤ 5 := by
                have hsp := add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i₀)
                have hsp2 := add_sum_erase (Finset.univ.erase i₀) (fun t => (fib t).card) (mem_erase.mpr ⟨hj_ne, mem_univ j⟩)
                obtain ⟨j2, hj2⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hj_ne, mem_univ j⟩), card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin, hk2_eq]; omega :
                  0 < ((Finset.univ.erase i₀).erase j).card)
                have hne3 : (fib j2).card ≠ 3 := fun h => by
                  have : j2 ∈ small := mem_filter.mpr ⟨mem_univ j2, by omega⟩; rw [hsm_e] at this; exact notMem_empty j2 this
                have := hfib_lb j2; have := single_le_sum (fun t _ => Nat.zero_le (fib t).card) hj2; omega
              by_contra hnz
              by_cases hfj4 : (fib j).card ≤ 4
              · obtain ⟨s, hsS, hsv⟩ := hfib_hit_S j hfj4 v hvj
                have : s ∈ G.neighborFinset v ∩ S := mem_inter.mpr ⟨(G.mem_neighborFinset v s).mpr hsv, hsS⟩
                rw [card_eq_zero.mp hS0] at this; exact notMem_empty s this
              · obtain ⟨s, hsS, hsv⟩ := hfib_hit_S_nz j (by omega) v hvj (fun h => hnz ((G.mem_neighborFinset z v).mpr h))
                have : s ∈ G.neighborFinset v ∩ S := mem_inter.mpr ⟨(G.mem_neighborFinset v s).mpr hsv, hsS⟩
                rw [card_eq_zero.mp hS0] at this; exact notMem_empty s this
            have hB5_0_if6 : Δ = 6 → B5 = ∅ := fun hΔ6 => eq_empty_iff_forall_notMem.mpr fun v hv => by
              obtain ⟨_, j, hj_ne, hvj, hS0⟩ := (mem_filter.mp hv).2
              have hfj_4 : (fib j).card ≤ 4 := by
                have hsp := add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i₀)
                have hsp2 := add_sum_erase (Finset.univ.erase i₀) (fun t => (fib t).card) (mem_erase.mpr ⟨hj_ne, mem_univ j⟩)
                obtain ⟨j2, hj2⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hj_ne, mem_univ j⟩), card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin, hk2_eq]; omega :
                  0 < ((Finset.univ.erase i₀).erase j).card)
                have hne3 : (fib j2).card ≠ 3 := fun h => by
                  have : j2 ∈ small := mem_filter.mpr ⟨mem_univ j2, by omega⟩; rw [hsm_e] at this; exact notMem_empty j2 this
                have := hfib_lb j2; have := single_le_sum (fun t _ => Nat.zero_le (fib t).card) hj2; omega
              obtain ⟨s, hsS, hsv⟩ := hfib_hit_S j hfj_4 v hvj
              have : s ∈ G.neighborFinset v ∩ S := mem_inter.mpr ⟨(G.mem_neighborFinset v s).mpr hsv, hsS⟩
              rw [card_eq_zero.mp hS0] at this; exact notMem_empty s this
            let K := insert z (fib i₀) ∪ B5
            have hv₀K : v₀ ∈ K := mem_union_left _ (mem_insert_of_mem hvi₀)
            have hK_conn : (G.induce (K : Set V)).Connected := by
              have h1 : (G.induce ((insert z (fib i₀) : Finset V) : Set V)).Connected := by
                rw [← show ((insert v₀ ((insert z (fib i₀)).erase v₀)) : Finset V) = (insert z (fib i₀) : Finset V) from
                  Finset.insert_erase (mem_insert_of_mem hvi₀)]
                exact connected_insert_star G v₀ ((insert z (fib i₀)).erase v₀) fun t ht =>
                  (hv₀_all t (mem_erase.mp ht).2).resolve_left (mem_erase.mp ht).1
              have h_to_v0 : ∀ t ∈ K, ReachIn G K t v₀ := fun t ht => by
                rcases mem_union.mp ht with ht1 | htB
                · exact reachIn_mono subset_union_left (reachIn_of_induce h1 ht1 (mem_insert_of_mem hvi₀))
                · have hzt : G.Adj z t := (G.mem_neighborFinset z t).mp (hB5_sub_Nz htB)
                  exact reachIn_trans ⟨SimpleGraph.Walk.cons hzt.symm SimpleGraph.Walk.nil, fun x hx => by
                    simp at hx; rcases hx with rfl | rfl; exact mem_union_right _ htB; exact mem_union_left _ (mem_insert_self _ _)⟩
                    (reachIn_mono subset_union_left (reachIn_of_induce h1 (mem_insert_self _ _) (mem_insert_of_mem hvi₀)))
              exact isConnectedSet_to_induce_s5 G ⟨⟨v₀, hv₀K⟩, fun x hx y hy => reachIn_trans (h_to_v0 x hx) (reachIn_symm (h_to_v0 y hy))⟩
            obtain ⟨s₀, hs₀S⟩ := card_pos.mp (by omega : 0 < S.card)
            have hs₀_nK : s₀ ∉ K := fun h => by
              rcases mem_union.mp h with h1 | h2
              · rcases mem_insert.mp h1 with h1' | h2'; exact hzS (h1' ▸ hs₀S); exact (mem_filter.mp h2').2.1.2 hs₀S
              · exact (mem_filter.mp h2).2.1 (mem_insert_of_mem hs₀S)
            obtain ⟨a₀, ha₀K, b₀, hb₀K, ha₀b₀⟩ :=
              exists_edge_leaving_k1 G hConn K ⟨v₀, hv₀K⟩ ⟨s₀, mem_sdiff.mpr ⟨mem_univ s₀, hs₀_nK⟩⟩
            have hb₀_out : b₀ ∈ S ∨ ∃ j, j ≠ i₀ ∧ b₀ ∈ fib j ∧ b₀ ∉ B5 := by
              rcases hpart b₀ with hb₀z | hb₀S | ⟨j, hb₀j⟩
              · exact absurd (mem_union_left _ (mem_insert_self _ _)) (hb₀z ▸ hb₀K)
              · exact Or.inl hb₀S
              · by_cases hji : j = i₀
                · exact absurd (mem_union_left _ (mem_insert_of_mem (hji ▸ hb₀j))) hb₀K
                · exact Or.inr ⟨j, hji, hb₀j, fun h => hb₀K (mem_union_right _ h)⟩
            have hDbase : ∃ Dbase : Finset V, Dbase.card ≤ (if Δ = 6 then 2 else 3) ∧
                a₀ ∈ Dbase ∧ (G.induce (Dbase : Set V)).Connected ∧
                (∀ t ∈ insert z (fib i₀) ∪ B5, t ∈ Dbase ∨ ∃ d ∈ Dbase, G.Adj d t) := by
              by_cases ha₀1 : a₀ ∈ insert z (fib i₀)
              · by_cases hΔ6 : Δ = 6
                · refine ⟨insert a₀ ({v₀} : Finset V), ?_, mem_insert_self _ _, ?_, fun t ht => ?_⟩
                  · rw [if_pos hΔ6]; have := card_insert_le a₀ ({v₀} : Finset V); rw [card_singleton] at this; omega
                  · by_cases hav : a₀ = v₀
                    · rw [hav]
                      rw [show ({v₀, v₀} : Finset V) = ({v₀} : Finset V) from by simp]
                      exact connected_insert_star G v₀ ∅ (fun _ h => absurd h (notMem_empty _))
                    · have h_edge : G.Adj a₀ v₀ := ((hv₀_all a₀ ha₀1).resolve_left hav).symm
                      exact isConnectedSet_to_induce_s5 G (isConnectedSet_pair_s5 G h_edge)
                  · rcases mem_union.mp ht with ht1 | htB
                    · rcases hv₀_all t ht1 with rfl | hvt
                      · exact Or.inl (mem_insert_of_mem (mem_singleton_self _))
                      · exact Or.inr ⟨v₀, mem_insert_of_mem (mem_singleton_self _), hvt⟩
                    · rw [hB5_0_if6 hΔ6] at htB; exact absurd htB (notMem_empty _)
                · refine ⟨insert z (insert a₀ ({v₀} : Finset V)), ?_, mem_insert_of_mem (mem_insert_self _ _), ?_, fun t ht => ?_⟩
                  · rw [if_neg hΔ6]; have := card_insert_le z (insert a₀ ({v₀} : Finset V))
                    have := card_insert_le a₀ ({v₀} : Finset V); rw [card_singleton] at *; omega
                  · have h1 : (G.induce ((insert a₀ ({v₀} : Finset V) : Finset V) : Set V)).Connected := by
                      by_cases hav : a₀ = v₀
                      · rw [hav]
                        rw [show ({v₀, v₀} : Finset V) = ({v₀} : Finset V) from by simp]
                        exact connected_insert_star G v₀ ∅ (fun _ h => absurd h (notMem_empty _))
                      · have h_edge : G.Adj a₀ v₀ := ((hv₀_all a₀ ha₀1).resolve_left hav).symm
                        exact isConnectedSet_to_induce_s5 G (isConnectedSet_pair_s5 G h_edge)
                    exact connected_insert_of_adj G (insert a₀ ({v₀} : Finset V)) h1 z v₀ (mem_insert_of_mem (mem_singleton_self _)) hv₀z.symm
                  · rcases mem_union.mp ht with ht1 | htB
                    · rcases hv₀_all t ht1 with rfl | hvt
                      · exact Or.inl (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
                      · exact Or.inr ⟨v₀, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)), hvt⟩
                    · exact Or.inr ⟨z, mem_insert_self _ _, (G.mem_neighborFinset z t).mp (hB5_sub_Nz htB)⟩
              · have ha₀B : a₀ ∈ B5 := (mem_union.mp ha₀K).resolve_left ha₀1
                have hΔ6_ne : Δ ≠ 6 := fun h => by rw [hB5_0_if6 h] at ha₀B; exact notMem_empty _ ha₀B
                have hza₀ : G.Adj z a₀ := (G.mem_neighborFinset z a₀).mp (hB5_sub_Nz ha₀B)
                refine ⟨insert a₀ (insert z ({v₀} : Finset V)), ?_, mem_insert_self _ _, ?_, fun t ht => ?_⟩
                · rw [if_neg hΔ6_ne]; have := card_insert_le a₀ (insert z ({v₀} : Finset V))
                  have := card_insert_le z ({v₀} : Finset V); rw [card_singleton] at *; omega
                · exact connected_insert_of_adj G (insert z ({v₀} : Finset V))
                    (connected_insert_star G z {v₀} fun t ht => by rw [mem_singleton.mp ht]; exact hv₀z)
                    a₀ z (mem_insert_self _ _) hza₀
                · rcases mem_union.mp ht with ht1 | htB
                  · rcases hv₀_all t ht1 with rfl | hvt
                    · exact Or.inl (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
                    · exact Or.inr ⟨v₀, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)), hvt⟩
                  · exact Or.inr ⟨z, mem_insert_of_mem (mem_insert_self _ _), (G.mem_neighborFinset z t).mp (hB5_sub_Nz htB)⟩
            obtain ⟨Dbase, hDb_c, ha₀Db, hDb_conn, hDb_cov⟩ := hDbase
            rcases hb₀_out with hb₀S | ⟨j', _, hb₀j', hb₀nB⟩
            · obtain ⟨s₁, hs₁⟩ := card_pos.mp (by rw [card_erase_of_mem hb₀S]; omega : 0 < (S.erase b₀).card)
              have hs₁S : s₁ ∈ S := (mem_erase.mp hs₁).2
              let D := insert s₁ (insert w₁ (insert b₀ Dbase))
              have hD_card : D.card ≤ Dbase.card + 3 :=
                (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ (card_insert_le _ _))))
              have hD_conn : (G.induce (D : Set V)).Connected :=
                connected_insert_of_adj G (insert w₁ (insert b₀ Dbase))
                  (connected_insert_of_adj G (insert b₀ Dbase)
                    (connected_insert_of_adj G Dbase hDb_conn b₀ a₀ ha₀Db ha₀b₀)
                    w₁ b₀ (mem_insert_self _ _) (hw₁_S b₀ hb₀S).symm)
                  s₁ w₁ (mem_insert_self _ _) (hw₁_S s₁ hs₁S)
              let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
              have hUncov_0 : Uncov = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
                have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
                rcases hpart v with hvz | hvS | ⟨j, hvj⟩
                · rw [hvz] at hvnotD hvno
                  rcases hDb_cov z (mem_union_left _ (mem_insert_self _ _)) with hzD | ⟨d, hd, hdz'⟩
                  · exact hvnotD (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hzD)))
                  · exact hvno d (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hd))) hdz'
                · exact hvno w₁ (mem_insert_of_mem (mem_insert_self _ _)) (hw₁_S v hvS)
                · by_cases hj : j = i₀
                  · rcases hDb_cov v (mem_union_left _ (mem_insert_of_mem (hj ▸ hvj))) with hvD | ⟨d, hd, hdv⟩
                    · exact hvnotD (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hvD)))
                    · exact hvno d (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hd))) hdv
                  · by_cases hvB : v ∈ B5
                    · rcases hDb_cov v (mem_union_right _ hvB) with hvD | ⟨d, hd, hdv⟩
                      · exact hvnotD (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hvD)))
                      · exact hvno d (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hd))) hdv
                    · have hpos : 0 < (G.neighborFinset v ∩ S).card := by
                        by_contra h0; exact hvB (mem_filter.mpr ⟨mem_univ v, (by simpa [Finset.mem_insert, not_or] using (mem_filter.mp hvj).2.1), j, hj, hvj, by omega⟩)
                      obtain ⟨s, hs⟩ := card_pos.mp hpos
                      have heq : S = {b₀, s₁} := (eq_of_subset_of_card_le (insert_subset hb₀S (singleton_subset_iff.mpr hs₁S))
                        (by rw [card_pair (mem_erase.mp hs₁).1.symm, hScard, hk2_eq])).symm
                      have hsS := (mem_inter.mp hs).2; rw [heq] at hsS
                      have hsv := ((G.mem_neighborFinset v s).mp (mem_inter.mp hs).1).symm
                      rcases mem_insert.mp hsS with hsb₀ | hs'
                      · rw [hsb₀] at hsv
                        exact hvno b₀ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) hsv
                      · rw [mem_singleton.mp hs'] at hsv; exact hvno s₁ (mem_insert_self _ _) hsv
              have habs := cds_absorption G hConn D ⟨w₁, mem_insert_of_mem (mem_insert_self _ _)⟩ hD_conn
              have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by
                rw [hUncov_0, card_empty]; by_cases hΔ6 : Δ = 6; rw [if_pos hΔ6] at hDb_c; omega; rw [if_neg hΔ6] at hDb_c; omega
              have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
              push_cast at h10r
              have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
              linarith
            · have hpos : 0 < (G.neighborFinset b₀ ∩ S).card := by
                by_contra h0; exact hb₀nB (mem_filter.mpr ⟨mem_univ b₀, (by simpa [Finset.mem_insert, not_or] using (mem_filter.mp hb₀j').2.1), j', ‹_›, hb₀j', by omega⟩)
              obtain ⟨s₀', hs₀'⟩ := card_pos.mp hpos
              have hs₀'S : s₀' ∈ S := (mem_inter.mp hs₀').2
              have hb₀s₀' : G.Adj b₀ s₀' := (G.mem_neighborFinset b₀ s₀').mp (mem_inter.mp hs₀').1
              obtain ⟨s₁, hs₁⟩ := card_pos.mp (by rw [card_erase_of_mem hs₀'S]; omega : 0 < (S.erase s₀').card)
              have hs₁S : s₁ ∈ S := (mem_erase.mp hs₁).2
              let D := insert s₁ (insert w₁ (insert s₀' (insert b₀ Dbase)))
              have hD_card : D.card ≤ Dbase.card + 4 :=
                (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ
                  ((card_insert_le _ _).trans (Nat.succ_le_succ (card_insert_le _ _))))))
              have hD_conn : (G.induce (D : Set V)).Connected :=
                connected_insert_of_adj G (insert w₁ (insert s₀' (insert b₀ Dbase)))
                  (connected_insert_of_adj G (insert s₀' (insert b₀ Dbase))
                    (connected_insert_of_adj G (insert b₀ Dbase)
                      (connected_insert_of_adj G Dbase hDb_conn b₀ a₀ ha₀Db ha₀b₀)
                      s₀' b₀ (mem_insert_self _ _) hb₀s₀')
                    w₁ s₀' (mem_insert_self _ _) (hw₁_S s₀' hs₀'S).symm)
                  s₁ w₁ (mem_insert_self _ _) (hw₁_S s₁ hs₁S)
              let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
              have hUncov_0 : Uncov = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
                have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
                rcases hpart v with hvz | hvS | ⟨j, hvj⟩
                · rw [hvz] at hvnotD hvno
                  rcases hDb_cov z (mem_union_left _ (mem_insert_self _ _)) with hzD | ⟨d, hd, hdz'⟩
                  · exact hvnotD (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hzD))))
                  · exact hvno d (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hd)))) hdz'
                · exact hvno w₁ (mem_insert_of_mem (mem_insert_self _ _)) (hw₁_S v hvS)
                · by_cases hj : j = i₀
                  · rcases hDb_cov v (mem_union_left _ (mem_insert_of_mem (hj ▸ hvj))) with hvD | ⟨d, hd, hdv⟩
                    · exact hvnotD (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hvD))))
                    · exact hvno d (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hd)))) hdv
                  · by_cases hvB : v ∈ B5
                    · rcases hDb_cov v (mem_union_right _ hvB) with hvD | ⟨d, hd, hdv⟩
                      · exact hvnotD (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hvD))))
                      · exact hvno d (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hd)))) hdv
                    · have hposv : 0 < (G.neighborFinset v ∩ S).card := by
                        by_contra h0; exact hvB (mem_filter.mpr ⟨mem_univ v, (by simpa [Finset.mem_insert, not_or] using (mem_filter.mp hvj).2.1), j, hj, hvj, by omega⟩)
                      obtain ⟨s, hs⟩ := card_pos.mp hposv
                      have heq : S = {s₀', s₁} := (eq_of_subset_of_card_le (insert_subset hs₀'S (singleton_subset_iff.mpr hs₁S))
                        (by rw [card_pair (mem_erase.mp hs₁).1.symm, hScard, hk2_eq])).symm
                      have hsS := (mem_inter.mp hs).2; rw [heq] at hsS
                      have hsv := ((G.mem_neighborFinset v s).mp (mem_inter.mp hs).1).symm
                      rcases mem_insert.mp hsS with hss₀' | hs'
                      · rw [hss₀'] at hsv
                        exact hvno s₀' (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) hsv
                      · rw [mem_singleton.mp hs'] at hsv; exact hvno s₁ (mem_insert_self _ _) hsv
              have habs := cds_absorption G hConn D ⟨w₁, mem_insert_of_mem (mem_insert_self _ _)⟩ hD_conn
              have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by
                rw [hUncov_0, card_empty]; by_cases hΔ6 : Δ = 6; rw [if_pos hΔ6] at hDb_c; omega; rw [if_neg hΔ6] at hDb_c; omega
              have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
              push_cast at h10r
              have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
              linarith
          · obtain ⟨j_sm, hj_sm⟩ := nonempty_iff_ne_empty.mpr hsm_e
            have hz_nU : z ∉ U₀ := fun h => (mem_filter.mp h).2 w₁ (mem_insert_self _ _) (hw₁_z_if_sm ⟨j_sm, hj_sm⟩).symm
            have hUR_ge' : Δ - 2 ≤ U_R.card := by dsimp only [U_R]; rw [erase_eq_of_notMem hz_nU]; omega
            have hsm_ge1 : 1 ≤ small.card := card_pos.mpr ⟨j_sm, hj_sm⟩
            have hsm_le1 : small.card ≤ 1 := by
              have h5k : 5 - k = 3 := by omega
              rw [h5k] at hsmall_le
              nlinarith [hsmall_le]
            have hsm_eq1 : small.card = 1 := by omega
            have hbiUnion : (small.biUnion fib).card = 3 := by
              rw [hsm_card, hsm_eq1, hk2_eq]
            have hU_le1 : U_R.card ≤ 1 := by omega
            have hU_ge2 : 2 ≤ U_R.card := by omega
            omega
  · push Not at hex_w1
    have hsm_e : small = ∅ := eq_empty_iff_forall_notMem.mpr fun j hj => by
      obtain ⟨w, hw⟩ := card_pos.mp (by have := hfib_lb j; omega : 0 < (fib j).card)
      obtain ⟨⟨hwz, hwS⟩, _⟩ := (mem_filter.mp hw).2
      have hfull := hfib_full_S j (by have := (mem_filter.mp hj).2; omega) w hw
      exact (hex_w1 w (fun h => by rcases mem_insert.mp h with rfl | h'; exact hwz rfl; exact hwS h') hfull.1).2 hfull.2
    have hge_6mk : ∀ i : Fin (k + 1), 6 - k ≤ (fib i).card := fun i => by
      have h1 := hfib_lb i
      have hne : (fib i).card ≠ 5 - k := fun h => by
        have : i ∈ small := mem_filter.mpr ⟨mem_univ i, h⟩; rw [hsm_e] at this; exact notMem_empty i this
      omega
    have hno_w_nz : ∀ i : Fin (k + 1), (fib i).card ≤ 6 - k → ∀ w ∈ fib i, G.Adj z w := fun i hle w hw => by
      by_contra hnz
      obtain ⟨⟨hwz, hwS⟩, _⟩ := (mem_filter.mp hw).2
      have hS := hfib_full_S_nz i hle w hw hnz
      exact (Finset.not_nonempty_iff_eq_empty.mpr hsm_e)
        (hex_w1 w (fun h => by rcases mem_insert.mp h with rfl | h'; exact hwz rfl; exact hwS h') hS).1
    by_cases hk3_eq : k = 3
    · let I3 := Finset.univ.filter (fun i : Fin (k + 1) => (fib i).card = 3)
      have hI3_ge3 : 3 ≤ I3.card := by
        by_contra hle2
        have hI3_compl : (Finset.univ \ I3).card ≥ 2 := by
          rw [card_sdiff, inter_eq_left.mpr (subset_univ _), card_univ, Fintype.card_fin]; omega
        have hI3_total : I3.card + (Finset.univ \ I3).card = 4 := by
          rw [card_sdiff, inter_eq_left.mpr (subset_univ _), card_univ, Fintype.card_fin]
          omega
        have hge14 : 14 ≤ ∑ i : Fin (k + 1), (fib i).card := by
          have hsp := sum_sdiff (subset_univ I3) (f := fun i => (fib i).card)
          have h1 : 3 * I3.card ≤ ∑ i ∈ I3, (fib i).card := by
            calc 3 * I3.card = ∑ _i ∈ I3, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
              _ ≤ _ := sum_le_sum fun i hi => by have := (mem_filter.mp hi).2; omega
          have h2 : 4 * (Finset.univ \ I3).card ≤ ∑ i ∈ Finset.univ \ I3, (fib i).card := by
            calc 4 * (Finset.univ \ I3).card = ∑ _i ∈ Finset.univ \ I3, 4 := by rw [sum_const, smul_eq_mul, mul_comm]
              _ ≤ _ := sum_le_sum fun i hi => by
                  have hne3 : (fib i).card ≠ 3 := fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ i, h⟩)
                  have := hge_6mk i; omega
          omega
        omega
      have hsub_z : I3.biUnion fib ⊆ G.neighborFinset z := fun w hw => by
        obtain ⟨i, hi, hwi⟩ := mem_biUnion.mp hw
        exact (G.mem_neighborFinset z w).mpr (hno_w_nz i (by have := (mem_filter.mp hi).2; omega) w hwi)
      have h1 := card_le_card hsub_z; rw [G.card_neighborFinset_eq_degree, card_biUnion (hfib_disj.subset (subset_univ _))] at h1
      have hge9 : 9 ≤ ∑ i ∈ I3, (fib i).card := by
        calc 9 ≤ 3 * I3.card := by omega
          _ = ∑ _i ∈ I3, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ _ := sum_le_sum fun i hi => by have := (mem_filter.mp hi).2; omega
      omega
    · have hk2_eq : k = 2 := by omega
      let I4 := Finset.univ.filter (fun i : Fin (k + 1) => (fib i).card = 4)
      have hI4_sub_z : I4.biUnion fib ⊆ G.neighborFinset z := fun w hw => by
        obtain ⟨i, hi, hwi⟩ := mem_biUnion.mp hw
        exact (G.mem_neighborFinset z w).mpr (hno_w_nz i (by have := (mem_filter.mp hi).2; omega) w hwi)
      have hI4_le1 : I4.card ≤ 1 := by
        have h1 := card_le_card hI4_sub_z; rw [G.card_neighborFinset_eq_degree, card_biUnion (hfib_disj.subset (subset_univ _))] at h1
        have hge : 4 * I4.card ≤ ∑ i ∈ I4, (fib i).card := by
          calc 4 * I4.card = ∑ _i ∈ I4, 4 := by rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ _ := sum_le_sum fun i hi => by have := (mem_filter.mp hi).2; omega
        omega
      -- Since `I4.card ≤ 1` and `∀ i, 4 ≤ (fib i).card`, at least 2 fibers have size ≥ 5!
      -- Thus `∑ fib ≥ 4 + 5 + 5 = 14`, forcing `Δ = 7`, `I4 = {i₀}` (`(fib i₀).card = 4`), `N(z) = fib i₀`,
      -- and the other 2 fibers have size 5!
      have hge14 : 14 ≤ ∑ i : Fin (k + 1), (fib i).card := by
        have hsp := sum_sdiff (subset_univ I4) (f := fun i => (fib i).card)
        have hc : (Finset.univ \ I4).card ≥ 2 := by
          rw [card_sdiff, inter_eq_left.mpr (subset_univ _), card_univ, Fintype.card_fin]; omega
        have hI4_total : I4.card + (Finset.univ \ I4).card = 3 := by
          rw [card_sdiff, inter_eq_left.mpr (subset_univ _), card_univ, Fintype.card_fin]
          omega
        have h1 : 4 * I4.card ≤ ∑ i ∈ I4, (fib i).card := by
          calc 4 * I4.card = ∑ _i ∈ I4, 4 := by rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ _ := sum_le_sum fun i hi => by have := (mem_filter.mp hi).2; omega
        have h2 : 5 * (Finset.univ \ I4).card ≤ ∑ i ∈ Finset.univ \ I4, (fib i).card := by
          calc 5 * (Finset.univ \ I4).card = ∑ _i ∈ Finset.univ \ I4, 5 := by rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ _ := sum_le_sum fun i hi => by
                have hne4 : (fib i).card ≠ 4 := fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ i, h⟩)
                have := hge_6mk i; omega
        omega
      have hΔ7 : Δ = 7 := by omega
      have hI4_1 : I4.card = 1 := by
        by_contra h0
        have hge15 : 15 ≤ ∑ i : Fin (k + 1), (fib i).card := by
          calc 15 = ∑ _i : Fin (k + 1), 5 := by rw [sum_const, card_univ, Fintype.card_fin, hk2_eq]; norm_num
            _ ≤ _ := sum_le_sum fun i _ => by
                have hne4 : (fib i).card ≠ 4 := fun h => by
                  have hi : i ∈ I4 := mem_filter.mpr ⟨mem_univ i, h⟩
                  have hI4_0 : I4.card = 0 := by omega
                  rw [card_eq_zero.mp hI4_0] at hi; exact notMem_empty i hi
                have := hge_6mk i; omega
        omega
      obtain ⟨i₀, hi₀_eq⟩ := card_eq_one.mp hI4_1
      have hi₀_mem : i₀ ∈ I4 := by rw [hi₀_eq]; exact mem_singleton_self i₀
      have hi₀4 : (fib i₀).card = 4 := (mem_filter.mp hi₀_mem).2
      have hNz_eq : G.neighborFinset z = fib i₀ := by
        refine (eq_of_subset_of_card_le (fun v hv => hI4_sub_z (mem_biUnion.mpr ⟨i₀, hi₀_mem, hv⟩))
          (by rw [G.card_neighborFinset_eq_degree]; omega)).symm
      have hoth5 : ∀ j ≠ i₀, (fib j).card = 5 := fun j hj => by
        have hsp := add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i₀)
        obtain ⟨j2, hj2⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin, hk2_eq]; omega :
          0 < (Finset.univ.erase i₀).card)
        have hj_er : j ∈ Finset.univ.erase i₀ := mem_erase.mpr ⟨hj, mem_univ _⟩
        have hsp2 := add_sum_erase (Finset.univ.erase i₀) (fun t => (fib t).card) hj_er
        have hc1 : ((Finset.univ.erase i₀).erase j).card = 1 := by
          rw [card_erase_of_mem hj_er, card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin, hk2_eq]
        obtain ⟨j', hj'⟩ := card_eq_one.mp hc1
        rw [hj', sum_singleton] at hsp2
        have hne1 : (fib j).card ≠ 4 := fun h => hj (by
          have : j ∈ I4 := mem_filter.mpr ⟨mem_univ j, h⟩; rw [hi₀_eq, mem_singleton] at this; exact this)
        have hne2 : (fib j').card ≠ 4 := fun h => by
          have hj'_mem : j' ∈ (Finset.univ.erase i₀).erase j := hj' ▸ mem_singleton_self j'
          have : j' ∈ I4 := mem_filter.mpr ⟨mem_univ j', h⟩; rw [hi₀_eq, mem_singleton] at this
          exact (mem_erase.mp (erase_subset _ _ hj'_mem)).1 this
        have := hge_6mk j; have := hge_6mk j'; omega
      -- Every fiber `fib i` (`i : Fin 3`) is a clique, and every `v ∈ fib i` has `(G.neighborFinset v ∩ S).card = 1`!
      have hfib_clique_and_S1 : ∀ i : Fin (k + 1), ∀ v ∈ fib i,
          (G.neighborFinset v ∩ S).card = 1 ∧ ∀ u ∈ fib i, u ≠ v → G.Adj v u := fun i v hv => by
        obtain ⟨⟨hvz, hvS⟩, hfv⟩ := (mem_filter.mp hv).2
        have hS_le1 : (G.neighborFinset v ∩ S).card ≤ 1 := by
          by_contra h2
          have heqS : G.neighborFinset v ∩ S = S := eq_of_subset_of_card_le inter_subset_right (by omega)
          exact (Finset.not_nonempty_iff_eq_empty.mpr hsm_e)
            (hex_w1 v (fun h => by rcases mem_insert.mp h with rfl | h'; exact hvz rfl; exact hvS h')
              (fun s hs => (G.mem_neighborFinset v s).mp (mem_inter.mp (heqS ▸ hs)).1)).1
        have hdeg := hrest v hvz; rw [← G.card_neighborFinset_eq_degree] at hdeg
        by_cases hi0 : i = i₀
        · subst hi0
          have hv_z : G.Adj z v := (G.mem_neighborFinset z v).mp (hNz_eq ▸ hv)
          have hsub : G.neighborFinset v ⊆ insert z (((fib i).erase v) ∪ (G.neighborFinset v ∩ S)) := fun x hx => by
            have hvx := (G.mem_neighborFinset v x).mp hx
            by_cases hxz : x = z; exact hxz ▸ mem_insert_self _ _
            by_cases hxS : x ∈ S; exact mem_insert_of_mem (mem_union_right _ (mem_inter.mpr ⟨hx, hxS⟩))
            exact mem_insert_of_mem (mem_union_left _ (mem_erase.mpr ⟨hvx.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
              (hno ⟨v, hvz, hvS⟩ ⟨x, hxz, hxS⟩ hvx).symm.trans hfv⟩⟩))
          have hdisj : Disjoint ((fib i).erase v) (G.neighborFinset v ∩ S) := Finset.disjoint_left.mpr fun x h1 h2 =>
            (mem_filter.mp (mem_of_mem_erase h1)).2.1.2 (mem_inter.mp h2).2
          have hzc : z ∉ ((fib i).erase v) ∪ (G.neighborFinset v ∩ S) := fun h => by
            rcases mem_union.mp h with h1 | h2
            · exact (mem_filter.mp (mem_of_mem_erase h1)).2.1.1 rfl
            · exact hzS (mem_inter.mp h2).2
          have hc_u : (insert z (((fib i).erase v) ∪ (G.neighborFinset v ∩ S))).card ≤ 5 := by
            rw [card_insert_of_notMem hzc, card_union_of_disjoint hdisj, card_erase_of_mem hv]; omega
          have heq := eq_of_subset_of_card_le hsub (by omega)
          have hS1 : (G.neighborFinset v ∩ S).card = 1 := by
            have := card_le_card hsub; rw [card_insert_of_notMem hzc, card_union_of_disjoint hdisj, card_erase_of_mem hv] at this; omega
          refine ⟨hS1, fun u hu huv => ?_⟩
          have hu_in : u ∈ insert z (((fib i).erase v) ∪ (G.neighborFinset v ∩ S)) :=
            mem_insert_of_mem (mem_union_left _ (mem_erase.mpr ⟨huv, hu⟩))
          exact (G.mem_neighborFinset v u).mp (heq ▸ hu_in)
        · have hi5 := hoth5 i hi0
          have hv_nz : ¬ G.Adj z v := fun h =>
            (Finset.disjoint_left.mp (hfib_disj (mem_univ i₀) (mem_univ i) (Ne.symm hi0)))
              (hNz_eq ▸ (G.mem_neighborFinset z v).mpr h) hv
          have hsub : G.neighborFinset v ⊆ ((fib i).erase v) ∪ (G.neighborFinset v ∩ S) := fun x hx => by
            have hvx := (G.mem_neighborFinset v x).mp hx
            by_cases hxz : x = z; exact absurd (hxz ▸ hvx.symm) hv_nz
            by_cases hxS : x ∈ S; exact mem_union_right _ (mem_inter.mpr ⟨hx, hxS⟩)
            exact mem_union_left _ (mem_erase.mpr ⟨hvx.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
              (hno ⟨v, hvz, hvS⟩ ⟨x, hxz, hxS⟩ hvx).symm.trans hfv⟩⟩)
          have hdisj : Disjoint ((fib i).erase v) (G.neighborFinset v ∩ S) := Finset.disjoint_left.mpr fun x h1 h2 =>
            (mem_filter.mp (mem_of_mem_erase h1)).2.1.2 (mem_inter.mp h2).2
          have hc_u : (((fib i).erase v) ∪ (G.neighborFinset v ∩ S)).card ≤ 5 := by
            rw [card_union_of_disjoint hdisj, card_erase_of_mem hv]; omega
          have heq := eq_of_subset_of_card_le hsub (by omega)
          have hS1 : (G.neighborFinset v ∩ S).card = 1 := by
            have := card_le_card hsub; rw [card_union_of_disjoint hdisj, card_erase_of_mem hv] at this; omega
          refine ⟨hS1, fun u hu huv => ?_⟩
          have hu_in : u ∈ ((fib i).erase v) ∪ (G.neighborFinset v ∩ S) := mem_union_left _ (mem_erase.mpr ⟨huv, hu⟩)
          exact (G.mem_neighborFinset v u).mp (heq ▸ hu_in)
      obtain ⟨s₀, hs₀S⟩ := card_pos.mp (by omega : 0 < S.card)
      obtain ⟨s₁, hs₁⟩ := card_pos.mp (by rw [card_erase_of_mem hs₀S]; omega : 0 < (S.erase s₀).card)
      have hs₁S : s₁ ∈ S := (mem_erase.mp hs₁).2
      have hs01 : s₀ ≠ s₁ := (mem_erase.mp hs₁).1.symm
      have hSeq : S = {s₀, s₁} := (eq_of_subset_of_card_le (insert_subset hs₀S (singleton_subset_iff.mpr hs₁S))
        (by rw [card_pair hs01, hScard, hk2_eq])).symm
      -- Pick a witness `v_i ∈ fib i` adjacent to `s₀` if any, else to `s₁`:
      by_cases hall_s0 : ∀ i : Fin (k + 1), ∃ v ∈ fib i, G.Adj s₀ v
      · choose v hv_fib hvs0 using hall_s0
        let D := insert s₀ (Finset.univ.image v)
        have hD_card : D.card ≤ 4 := (card_insert_le _ _).trans (by
          have := card_image_le (s := (Finset.univ : Finset (Fin (k + 1)))) (f := v)
          rw [card_univ, Fintype.card_fin] at this; omega)
        have hD_conn : (G.induce (D : Set V)).Connected :=
          connected_insert_star G s₀ (Finset.univ.image v) fun x hx => by
            obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hvs0 i
        let Uncov := (Finset.univ \ D).filter (fun w => ∀ d ∈ D, ¬ G.Adj d w)
        have hUncov_le1 : Uncov.card ≤ 1 := by
          have hsub : Uncov ⊆ {s₁} := fun w hw => by
            have hwnD := (mem_sdiff.mp (mem_filter.mp hw).1).2; have hwno := (mem_filter.mp hw).2
            rcases hpart w with hwz | hwS | ⟨i, hwi⟩
            · rw [hwz] at hwnD hwno
              exfalso
              exact absurd (G.mem_neighborFinset z (v i₀) |>.mp (hNz_eq ▸ hv_fib i₀)).symm
                (hwno (v i₀) (mem_insert_of_mem (mem_image.mpr ⟨i₀, mem_univ _, rfl⟩)))
            · rw [hSeq] at hwS; rcases mem_insert.mp hwS with rfl | h1
              · exact absurd (mem_insert_self _ _) hwnD
              · exact h1
            · exfalso
              have hne : w ≠ v i := fun h => hwnD (mem_insert_of_mem (mem_image.mpr ⟨i, mem_univ _, h.symm⟩))
              exact hwno (v i) (mem_insert_of_mem (mem_image.mpr ⟨i, mem_univ _, rfl⟩)) ((hfib_clique_and_S1 i (v i) (hv_fib i)).2 w hwi hne)
          exact (card_le_card hsub).trans (by rw [card_singleton])
        have habs := cds_absorption G hConn D ⟨s₀, mem_insert_self _ _⟩ hD_conn
        have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by omega
        have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
        push_cast at h10r
        have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
        linarith
      · -- At least one fiber misses `s₀` completely, and similarly if `s₁` hits all 3 we close!
        by_cases hall_s1 : ∀ i : Fin (k + 1), ∃ v ∈ fib i, G.Adj s₁ v
        · choose v hv_fib hvs1 using hall_s1
          let D := insert s₁ (Finset.univ.image v)
          have hD_card : D.card ≤ 4 := (card_insert_le _ _).trans (by
            have := card_image_le (s := (Finset.univ : Finset (Fin (k + 1)))) (f := v)
            rw [card_univ, Fintype.card_fin] at this; omega)
          have hD_conn : (G.induce (D : Set V)).Connected :=
            connected_insert_star G s₁ (Finset.univ.image v) fun x hx => by
              obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hvs1 i
          let Uncov := (Finset.univ \ D).filter (fun w => ∀ d ∈ D, ¬ G.Adj d w)
          have hUncov_le1 : Uncov.card ≤ 1 := by
            have hsub : Uncov ⊆ {s₀} := fun w hw => by
              have hwnD := (mem_sdiff.mp (mem_filter.mp hw).1).2; have hwno := (mem_filter.mp hw).2
              rcases hpart w with hwz | hwS | ⟨i, hwi⟩
              · rw [hwz] at hwnD hwno
                exfalso
                exact absurd (G.mem_neighborFinset z (v i₀) |>.mp (hNz_eq ▸ hv_fib i₀)).symm
                  (hwno (v i₀) (mem_insert_of_mem (mem_image.mpr ⟨i₀, mem_univ _, rfl⟩)))
              · rw [hSeq] at hwS; rcases mem_insert.mp hwS with rfl | h1
                · exact mem_singleton_self _
                · exact absurd (mem_singleton.mp h1 ▸ mem_insert_self _ _) hwnD
              · exfalso
                have hne : w ≠ v i := fun h => hwnD (mem_insert_of_mem (mem_image.mpr ⟨i, mem_univ _, h.symm⟩))
                exact hwno (v i) (mem_insert_of_mem (mem_image.mpr ⟨i, mem_univ _, rfl⟩)) ((hfib_clique_and_S1 i (v i) (hv_fib i)).2 w hwi hne)
            exact (card_le_card hsub).trans (by rw [card_singleton])
          have habs := cds_absorption G hConn D ⟨s₁, mem_insert_self _ _⟩ hD_conn
          have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by omega
          have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
          push_cast at h10r
          have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
          linarith
        · -- Every fiber `fib i` has some vertex hitting `s₀` or `s₁` (since `deg_S = 1`).
          -- Walk from `s₀` to `s₁` in `G` (`hConn`): either `s₀ ~ s₁`, or some fiber `t₀` has `u0 ~ s₀` and `u1 ~ s₁`!
          have hfib_cov_any : ∀ i : Fin (k + 1), ∃ v ∈ fib i, G.Adj s₀ v ∨ G.Adj s₁ v := fun i => by
            obtain ⟨v, hv⟩ := card_pos.mp (by have := hfib_lb i; omega : 0 < (fib i).card)
            obtain ⟨s, hs⟩ := card_pos.mp (by have := (hfib_clique_and_S1 i v hv).1; omega : 0 < (G.neighborFinset v ∩ S).card)
            have hsS := (mem_inter.mp hs).2; rw [hSeq] at hsS
            have hsv := ((G.mem_neighborFinset v s).mp (mem_inter.mp hs).1).symm
            rcases mem_insert.mp hsS with rfl | h1
            · exact ⟨v, hv, Or.inl hsv⟩
            · exact ⟨v, hv, Or.inr (mem_singleton.mp h1 ▸ hsv)⟩
          choose v_any hv_any_f hv_any_adj using hfib_cov_any
          have hconn_s0s1 : (G.Adj s₀ s₁) ∨ (∃ t₀ : Fin (k + 1), ∃ u0 ∈ fib t₀, ∃ u1 ∈ fib t₀, G.Adj s₀ u0 ∧ G.Adj s₁ u1) := by
            by_cases h01 : G.Adj s₀ s₁; exact Or.inl h01
            right
            let T0 : Finset V := insert s₀ (Finset.univ.filter (fun w => ∃ i, w ∈ fib i ∧ G.Adj s₀ w) ∪
              (if ∃ i ∈ ({i₀} : Finset (Fin (k + 1))), ∃ u ∈ fib i, G.Adj s₀ u then {z} else ∅))
            have hs0_T0 : s₀ ∈ T0 := mem_insert_self _ _
            have hs1_nT0 : s₁ ∉ T0 := fun h => by
              simp only [T0, mem_insert, mem_union, mem_filter, mem_univ, true_and] at h
              rcases h with h1 | h2 | h3
              · exact hs01 h1.symm
              · obtain ⟨_, hw, _⟩ := h2; exact (mem_filter.mp hw).2.1.2 hs₁S
              · split_ifs at h3; exact hzS (mem_singleton.mp h3 ▸ hs₁S); exact notMem_empty _ h3
            obtain ⟨a', ha'T0, b', hb'T0, ha'b'⟩ := exists_edge_leaving_k1 G hConn T0 ⟨s₀, hs0_T0⟩ ⟨s₁, mem_sdiff.mpr ⟨mem_univ s₁, hs1_nT0⟩⟩
            have hno_z_s : ∀ s ∈ S, ¬ G.Adj z s := fun s hs hzs => by
              have : s ∈ G.neighborFinset z := (G.mem_neighborFinset z s).mpr hzs
              rw [hNz_eq] at this; exact (mem_filter.mp this).2.1.2 hs
            rcases mem_insert.mp ha'T0 with ha's₀ | ha'1
            · -- `a' = s₀`: `b' ∉ T0`! Since `s₀` doesn't hit `z` (`hno_z_s`) or `s₁` (`h01`), `b'` must be in some `fib i` (`b' ∈ T0`), contradiction!
              exfalso
              rw [ha's₀] at ha'b'
              rcases hpart b' with hb'z | hb'S | ⟨i, hb'i⟩
              · rw [hb'z] at ha'b'
                exact hno_z_s s₀ hs₀S ha'b'.symm
              · rw [hSeq] at hb'S; rcases mem_insert.mp hb'S with rfl | h1
                · exact G.irrefl ha'b'
                · exact h01 (mem_singleton.mp h1 ▸ ha'b')
              · exact hb'T0 (mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, i, hb'i, ha'b'⟩)))
            · rcases mem_union.mp ha'1 with ha'f | ha'z
              · obtain ⟨t₀, ht₀f, hs0a'⟩ := (mem_filter.mp ha'f).2
                rcases hpart b' with hb'z | hb'S | ⟨j, hb'j⟩
                · rw [hb'z] at ha'b'
                  exfalso
                  have ha'i0 : a' ∈ fib i₀ := hNz_eq ▸ (G.mem_neighborFinset z a').mpr ha'b'.symm
                  have ht0_eq : t₀ = i₀ := by
                    by_contra hne; exact (Finset.disjoint_left.mp (hfib_disj (mem_univ t₀) (mem_univ i₀) hne)) ht₀f ha'i0
                  exact hb'T0 (hb'z.symm ▸ (mem_insert_of_mem (mem_union_right _ (by
                    rw [if_pos ⟨i₀, mem_singleton_self _, a', ha'i0, hs0a'⟩]; exact mem_singleton_self _))))
                · rw [hSeq] at hb'S; rcases mem_insert.mp hb'S with rfl | h1
                  · exact absurd (mem_insert_self _ _) hb'T0
                  · exact ⟨t₀, a', ht₀f, a', ht₀f, hs0a', (mem_singleton.mp h1 ▸ ha'b').symm⟩
                · have hjt0 : j = t₀ := by
                    by_contra hne
                    have := hno ⟨a', (mem_filter.mp ht₀f).2.1⟩ ⟨b', (mem_filter.mp hb'j).2.1⟩ ha'b'
                    obtain ⟨_, e1⟩ := (mem_filter.mp ht₀f).2; obtain ⟨_, e2⟩ := (mem_filter.mp hb'j).2
                    exact hne (e2.symm.trans (this.symm.trans e1))
                  -- Wait: `b' ∈ fib t₀` (`b' ∉ T0`, so `¬ G.Adj s₀ b'`), so `b'` hits `s₁`!
                  have hs1b' : G.Adj s₁ b' := by
                    obtain ⟨s, hs⟩ := card_pos.mp (by have := (hfib_clique_and_S1 j b' hb'j).1; omega : 0 < (G.neighborFinset b' ∩ S).card)
                    have hsS := (mem_inter.mp hs).2; rw [hSeq] at hsS
                    have hbs := ((G.mem_neighborFinset b' s).mp (mem_inter.mp hs).1).symm
                    rcases mem_insert.mp hsS with rfl | h1
                    · exact absurd (mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, j, hb'j, hbs⟩))) hb'T0
                    · exact mem_singleton.mp h1 ▸ hbs
                  exact ⟨t₀, a', ht₀f, b', hjt0 ▸ hb'j, hs0a', hs1b'⟩
              · split_ifs at ha'z with hcond
                · obtain ⟨i, hi_s, u, hui, hs0u⟩ := hcond
                  have hz_eq : a' = z := mem_singleton.mp ha'z
                  rw [hz_eq] at ha'b'
                  have hb'_i0 : b' ∈ fib i₀ := hNz_eq ▸ (G.mem_neighborFinset z b').mpr ha'b'
                  have hs1b' : G.Adj s₁ b' := by
                    obtain ⟨s, hs⟩ := card_pos.mp (by have := (hfib_clique_and_S1 i₀ b' hb'_i0).1; omega : 0 < (G.neighborFinset b' ∩ S).card)
                    have hsS := (mem_inter.mp hs).2; rw [hSeq] at hsS
                    have hbs := ((G.mem_neighborFinset b' s).mp (mem_inter.mp hs).1).symm
                    rcases mem_insert.mp hsS with rfl | h1
                    · exact absurd (mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, i₀, hb'_i0, hbs⟩))) hb'T0
                    · exact mem_singleton.mp h1 ▸ hbs
                  exact ⟨i₀, u, mem_singleton.mp hi_s ▸ hui, b', hb'_i0, hs0u, hs1b'⟩
                · exact absurd ha'z (notMem_empty _)
          rcases hconn_s0s1 with h01 | ⟨t₀, u0, hu0, u1, hu1, hs0u0, hs1u1⟩
          · let D := insert s₀ (insert s₁ (Finset.univ.image v_any))
            have hD_card : D.card ≤ 5 := (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by
              have := card_image_le (s := (Finset.univ : Finset (Fin (k + 1)))) (f := v_any)
              rw [card_univ, Fintype.card_fin] at this; omega)))
            have hD_conn : (G.induce (D : Set V)).Connected := by
              have hbase : (G.induce (({s₀, s₁} : Finset V) : Set V)).Connected :=
                isConnectedSet_to_induce_s5 G (isConnectedSet_pair_s5 G h01)
              have h_to_s0 : ∀ x ∈ D, ReachIn G D x s₀ := fun x hx => by
                rcases mem_insert.mp hx with rfl | hx1; exact reachIn_refl (mem_insert_self _ _)
                rcases mem_insert.mp hx1 with rfl | hx2
                · exact ⟨SimpleGraph.Walk.cons h01.symm SimpleGraph.Walk.nil, fun y hy => by simp at hy; rcases hy with rfl | rfl; exact mem_insert_of_mem (mem_insert_self _ _); exact mem_insert_self _ _⟩
                · obtain ⟨i, _, rfl⟩ := mem_image.mp hx2
                  rcases hv_any_adj i with h0 | h1
                  · exact ⟨SimpleGraph.Walk.cons h0.symm SimpleGraph.Walk.nil, fun y hy => by simp at hy; rcases hy with rfl | rfl; exact hx; exact mem_insert_self _ _⟩
                  · exact reachIn_trans ⟨SimpleGraph.Walk.cons h1.symm SimpleGraph.Walk.nil, fun y hy => by simp at hy; rcases hy with rfl | rfl; exact hx; exact mem_insert_of_mem (mem_insert_self _ _)⟩
                      ⟨SimpleGraph.Walk.cons h01.symm SimpleGraph.Walk.nil, fun y hy => by simp at hy; rcases hy with rfl | rfl; exact mem_insert_of_mem (mem_insert_self _ _); exact mem_insert_self _ _⟩
              exact isConnectedSet_to_induce_s5 G ⟨⟨s₀, mem_insert_self _ _⟩, fun x hx y hy => reachIn_trans (h_to_s0 x hx) (reachIn_symm (h_to_s0 y hy))⟩
            let Uncov := (Finset.univ \ D).filter (fun w => ∀ d ∈ D, ¬ G.Adj d w)
            have hUncov_0 : Uncov = ∅ := eq_empty_iff_forall_notMem.mpr fun w hw => by
              have hwnD := (mem_sdiff.mp (mem_filter.mp hw).1).2; have hwno := (mem_filter.mp hw).2
              rcases hpart w with hwz | hwS | ⟨i, hwi⟩
              · rw [hwz] at hwnD hwno
                exact hwno (v_any i₀) (mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨i₀, mem_univ _, rfl⟩)))
                  (G.mem_neighborFinset z (v_any i₀) |>.mp (hNz_eq ▸ hv_any_f i₀)).symm
              · rw [hSeq] at hwS; rcases mem_insert.mp hwS with rfl | h1
                · exact hwnD (mem_insert_self _ _)
                · exact hwnD (mem_singleton.mp h1 ▸ mem_insert_of_mem (mem_insert_self _ _))
              · have hne : w ≠ v_any i := fun h => hwnD (mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨i, mem_univ _, h.symm⟩)))
                exact hwno (v_any i) (mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨i, mem_univ _, rfl⟩)))
                  ((hfib_clique_and_S1 i (v_any i) (hv_any_f i)).2 w hwi hne)
            have habs := cds_absorption G hConn D ⟨s₀, mem_insert_self _ _⟩ hD_conn
            have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by rw [hUncov_0, card_empty]; omega
            have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
            push_cast at h10r
            have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
            linarith
          · have hu01 : u0 ≠ u1 := fun h => by
              have : (G.neighborFinset u0 ∩ S).card = 2 := by
                have hsub : S ⊆ G.neighborFinset u0 ∩ S := fun s hs => by
                  rw [hSeq] at hs; rcases mem_insert.mp hs with hss₀ | h1
                  · rw [hss₀]
                    exact mem_inter.mpr ⟨(G.mem_neighborFinset u0 s₀).mpr hs0u0.symm, hs₀S⟩
                  · exact mem_inter.mpr ⟨(G.mem_neighborFinset u0 s).mpr (h ▸ (mem_singleton.mp h1 ▸ hs1u1)).symm, mem_singleton.mp h1 ▸ hs₁S⟩
                have h1 := card_le_card hsub
                have h2 := card_le_card (inter_subset_right : G.neighborFinset u0 ∩ S ⊆ S)
                rw [hScard, hk2_eq] at h1 h2; omega
              have := (hfib_clique_and_S1 t₀ u0 hu0).1; omega
            have hu0u1 : G.Adj u0 u1 := (hfib_clique_and_S1 t₀ u0 hu0).2 u1 hu1 hu01.symm
            let D := insert u0 (insert u1 (insert s₀ (insert s₁ ((Finset.univ.erase t₀).image v_any))))
            have hD_card : D.card ≤ 6 := by
              dsimp only [D]
              have h1 := card_insert_le u0 (insert u1 (insert s₀ (insert s₁ ((Finset.univ.erase t₀).image v_any))))
              have h2 := card_insert_le u1 (insert s₀ (insert s₁ ((Finset.univ.erase t₀).image v_any)))
              have h3 := card_insert_le s₀ (insert s₁ ((Finset.univ.erase t₀).image v_any))
              have h4 := card_insert_le s₁ ((Finset.univ.erase t₀).image v_any)
              have h5 := card_image_le (s := (Finset.univ.erase t₀)) (f := v_any)
              rw [card_erase_of_mem (mem_univ t₀), card_univ, Fintype.card_fin] at h5
              omega
            have hD_conn : (G.induce (D : Set V)).Connected := by
              have h_to_u0 : ∀ x ∈ D, ReachIn G D x u0 := fun x hx => by
                have hu0D : u0 ∈ D := mem_insert_self _ _
                have hu1D : u1 ∈ D := mem_insert_of_mem (mem_insert_self _ _)
                have hs0D : s₀ ∈ D := mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
                have hs1D : s₁ ∈ D := mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
                have hu01_r : ReachIn G D u1 u0 := ⟨SimpleGraph.Walk.cons hu0u1.symm SimpleGraph.Walk.nil,
                  fun y hy => by simp at hy; rcases hy with rfl | rfl; exact hu1D; exact hu0D⟩
                have hs0_r : ReachIn G D s₀ u0 := ⟨SimpleGraph.Walk.cons hs0u0 SimpleGraph.Walk.nil,
                  fun y hy => by simp at hy; rcases hy with rfl | rfl; exact hs0D; exact hu0D⟩
                have hs1_r : ReachIn G D s₁ u0 := reachIn_trans ⟨SimpleGraph.Walk.cons hs1u1 SimpleGraph.Walk.nil,
                  fun y hy => by simp at hy; rcases hy with rfl | rfl; exact hs1D; exact hu1D⟩ hu01_r
                rcases mem_insert.mp hx with rfl | hx1; exact reachIn_refl hu0D
                rcases mem_insert.mp hx1 with rfl | hx2; exact hu01_r
                rcases mem_insert.mp hx2 with rfl | hx3; exact hs0_r
                rcases mem_insert.mp hx3 with rfl | hx4; exact hs1_r
                obtain ⟨i, hi, rfl⟩ := mem_image.mp hx4
                rcases hv_any_adj i with h0 | h1
                · exact reachIn_trans ⟨SimpleGraph.Walk.cons h0.symm SimpleGraph.Walk.nil,
                    fun y hy => by simp at hy; rcases hy with rfl | rfl; exact hx; exact hs0D⟩ hs0_r
                · exact reachIn_trans ⟨SimpleGraph.Walk.cons h1.symm SimpleGraph.Walk.nil,
                    fun y hy => by simp at hy; rcases hy with rfl | rfl; exact hx; exact hs1D⟩ hs1_r
              exact isConnectedSet_to_induce_s5 G ⟨⟨u0, mem_insert_self _ _⟩, fun x hx y hy => reachIn_trans (h_to_u0 x hx) (reachIn_symm (h_to_u0 y hy))⟩
            let Uncov := (Finset.univ \ D).filter (fun w => ∀ d ∈ D, ¬ G.Adj d w)
            have hUncov_0 : Uncov = ∅ := eq_empty_iff_forall_notMem.mpr fun w hw => by
              have hwnD := (mem_sdiff.mp (mem_filter.mp hw).1).2; have hwno := (mem_filter.mp hw).2
              rcases hpart w with hwz | hwS | ⟨i, hwi⟩
              · rw [hwz] at hwnD hwno
                by_cases hi0 : i₀ = t₀
                · exact hwno u0 (mem_insert_self _ _) (G.mem_neighborFinset z u0 |>.mp (hNz_eq ▸ (hi0 ▸ hu0))).symm
                · exact hwno (v_any i₀) (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
                    (mem_image.mpr ⟨i₀, mem_erase.mpr ⟨hi0, mem_univ _⟩, rfl⟩)))))
                    (G.mem_neighborFinset z (v_any i₀) |>.mp (hNz_eq ▸ hv_any_f i₀)).symm
              · rw [hSeq] at hwS; rcases mem_insert.mp hwS with rfl | h1
                · exact hwnD (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
                · exact hwnD (mem_singleton.mp h1 ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))
              · by_cases hit : i = t₀
                · have hne : w ≠ u0 := fun h => hwnD (h ▸ mem_insert_self _ _)
                  exact hwno u0 (mem_insert_self _ _) ((hfib_clique_and_S1 t₀ u0 hu0).2 w (hit ▸ hwi) hne)
                · have hne : w ≠ v_any i := fun h => hwnD (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
                    (mem_image.mpr ⟨i, mem_erase.mpr ⟨hit, mem_univ _⟩, h.symm⟩)))))
                  exact hwno (v_any i) (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
                    (mem_image.mpr ⟨i, mem_erase.mpr ⟨hit, mem_univ _⟩, rfl⟩)))))
                    ((hfib_clique_and_S1 i (v_any i) (hv_any_f i)).2 w hwi hne)
            have habs := cds_absorption G hConn D ⟨u0, mem_insert_self _ _⟩ hD_conn
            have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by rw [hUncov_0, card_empty]; omega
            have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
            push_cast at h10r
            have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
            linarith
/-! ## Section 3: `k = 4` (`S.card = 4`, `4 ≤ Δ ≤ 7`) -/

theorem delZ_k4_s5_14to17 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {Δ : ℕ} (hΔ4 : 4 ≤ Δ) (hΔ7 : Δ ≤ 7)
    (hn : Fintype.card V = 10 + Δ)
    (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v)
    (hdz : G.degree z < 5) (hLs : Ls G < 10)
    (S : Finset V) (hzS : z ∉ S) (hScard : S.card = 4)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 5)
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    False := by
  classical
  let fib : Fin 5 → Finset V := fun i =>
    Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = i)
  have hfib_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 5)) fib := fun i _ j _ hij =>
    Finset.disjoint_left.mpr fun w h1 h2 => by
      obtain ⟨_, e1⟩ := (mem_filter.mp h1).2; obtain ⟨_, e2⟩ := (mem_filter.mp h2).2
      exact hij (e1.symm.trans e2)
  have hunion_eq : (Finset.univ.biUnion fib) ∪ insert z S = Finset.univ := by
    ext w; simp only [mem_union, mem_biUnion, mem_univ, true_and, mem_insert, iff_true]
    by_cases hwz : w = z; exact Or.inr (Or.inl hwz)
    by_cases hwS : w ∈ S; exact Or.inr (Or.inr hwS)
    exact Or.inl ⟨f ⟨w, hwz, hwS⟩, mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩, rfl⟩⟩
  have hdisj_zS : Disjoint (Finset.univ.biUnion fib) (insert z S) := Finset.disjoint_left.mpr fun w hw1 hw2 => by
    obtain ⟨_, _, hw1⟩ := mem_biUnion.mp hw1
    obtain ⟨⟨hwz, hwS⟩, _⟩ := (mem_filter.mp hw1).2
    rcases mem_insert.mp hw2 with rfl | hwS'; exact hwz rfl; exact hwS hwS'
  have hsum_fib : ∑ i : Fin 5, (fib i).card = 5 + Δ := by
    have h := congrArg Finset.card hunion_eq
    rw [card_union_of_disjoint hdisj_zS, card_biUnion hfib_disj, card_insert_of_notMem hzS, card_univ] at h; omega
  have hpart : ∀ v : V, v = z ∨ v ∈ S ∨ ∃ i : Fin 5, v ∈ fib i := fun v => by
    by_cases hvz : v = z; exact Or.inl hvz
    by_cases hvS : v ∈ S; exact Or.inr (Or.inl hvS)
    exact Or.inr (Or.inr ⟨f ⟨v, hvz, hvS⟩, mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvS⟩, rfl⟩⟩)
  have hfib_pos : ∀ i : Fin 5, 1 ≤ (fib i).card := fun i => by
    obtain ⟨⟨w, hwz, hwS⟩, hfw⟩ := hf i
    exact card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩, hfw⟩⟩
  -- For any `v ∈ fib i`, `|N(v) ∩ S| ≥ 5 - (fib i).card` (and `+ 1` if `¬ G.Adj z v`)!
  have hdegS_lb : ∀ i : Fin 5, ∀ v ∈ fib i,
      5 - (fib i).card ≤ (G.neighborFinset v ∩ S).card ∧
      (¬ G.Adj z v → 6 - (fib i).card ≤ (G.neighborFinset v ∩ S).card) := fun i v hv => by
    obtain ⟨⟨hvz, hvS⟩, hfv⟩ := (mem_filter.mp hv).2
    have hfi : 1 ≤ (fib i).card := hfib_pos i
    have hdeg := hrest v hvz; rw [← G.card_neighborFinset_eq_degree] at hdeg
    have hdeg_card : (G.neighborFinset v).card = G.degree v := G.card_neighborFinset_eq_degree v
    have hsub1 : G.neighborFinset v ⊆ insert z ((fib i).erase v) ∪ (G.neighborFinset v ∩ S) := fun x hx => by
      have hadj := (G.mem_neighborFinset v x).mp hx
      by_cases hxz : x = z; exact mem_union_left _ (hxz ▸ mem_insert_self _ _)
      by_cases hxS : x ∈ S; exact mem_union_right _ (mem_inter.mpr ⟨hx, hxS⟩)
      exact mem_union_left _ (mem_insert_of_mem (mem_erase.mpr ⟨hadj.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
        (hno ⟨v, hvz, hvS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfv⟩⟩))
    have h1 : G.degree v ≤ (fib i).card + (G.neighborFinset v ∩ S).card := by
      rw [← G.card_neighborFinset_eq_degree]
      have hc := card_le_card hsub1
      have hcu := card_union_le (insert z ((fib i).erase v)) (G.neighborFinset v ∩ S)
      have hci := card_insert_le z ((fib i).erase v)
      rw [card_erase_of_mem hv] at hci
      omega
    refine ⟨by omega, fun hnz => ?_⟩
    have hsub2 : G.neighborFinset v ⊆ (fib i).erase v ∪ (G.neighborFinset v ∩ S) := fun x hx => by
      have hadj := (G.mem_neighborFinset v x).mp hx
      by_cases hxz : x = z; exact absurd (hxz ▸ hadj.symm) hnz
      by_cases hxS : x ∈ S; exact mem_union_right _ (mem_inter.mpr ⟨hx, hxS⟩)
      exact mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
        (hno ⟨v, hvz, hvS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfv⟩⟩)
    have h2 : G.degree v ≤ (fib i).card - 1 + (G.neighborFinset v ∩ S).card := by
      rw [← G.card_neighborFinset_eq_degree]
      have hc := card_le_card hsub2
      have hcu := card_union_le ((fib i).erase v) (G.neighborFinset v ∩ S)
      rw [card_erase_of_mem hv] at hcu
      omega
    omega
  have hfull_of_S4 : ∀ v : V, (G.neighborFinset v ∩ S).card = 4 → ∀ s ∈ S, G.Adj v s := fun v h4 s hs => by
    have heq : G.neighborFinset v ∩ S = S := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact (G.mem_neighborFinset v s).mp (mem_inter.mp (heq ▸ hs)).1
  have hS_sub_cov : ∀ (S' : Finset V), S' ⊆ S → ∀ v : V, 5 ≤ S'.card + (G.neighborFinset v ∩ S).card →
      ∃ s ∈ S', G.Adj s v := fun S' hS' v hge => by
    by_contra hno'
    have hsub : G.neighborFinset v ∩ S ⊆ S \ S' := fun s hs =>
      mem_sdiff.mpr ⟨(mem_inter.mp hs).2, fun h => hno' ⟨s, h, ((G.mem_neighborFinset v s).mp (mem_inter.mp hs).1).symm⟩⟩
    have hS'le : S'.card ≤ S.card := card_le_card hS'
    have h1 := card_le_card hsub; rw [card_sdiff_of_subset hS'] at h1; omega
  by_cases hbig : ∃ i_big : Fin 5, 5 ≤ (fib i_big).card
  · obtain ⟨i_big, hfib_big⟩ := hbig
    -- Sum of the other 4 fibers is `5 + Δ - (fib i_big).card ≤ Δ ≤ 7`, so `∃ i₁ ≠ i_big, (fib i₁).card = 1`!
    have hsp := add_sum_erase Finset.univ (fun j => (fib j).card) (mem_univ i_big)
    have hex_i1 : ∃ i₁ : Fin 5, i₁ ≠ i_big ∧ (fib i₁).card = 1 := by
      by_contra hno1; push Not at hno1
      have hge8 : 8 ≤ ∑ j ∈ Finset.univ.erase i_big, (fib j).card := by
        calc 8 = ∑ _j ∈ Finset.univ.erase i_big, 2 := by
              rw [sum_const, card_erase_of_mem (mem_univ i_big), card_univ, Fintype.card_fin]; norm_num
          _ ≤ _ := sum_le_sum fun j hj => by
              have := hfib_pos j; have := hno1 j (mem_erase.mp hj).1; omega
      omega
    obtain ⟨i₁, hi₁_ne, hi₁_1⟩ := hex_i1
    obtain ⟨w₁, hw₁⟩ := card_pos.mp (by omega : 0 < (fib i₁).card)
    have hw₁_z : G.Adj z w₁ := by
      obtain ⟨⟨hwz, hwS⟩, hfw⟩ := (mem_filter.mp hw₁).2
      have hsub : G.neighborFinset w₁ ⊆ insert z S := fun x hx => by
        have hadj := (G.mem_neighborFinset w₁ x).mp hx
        by_cases hxz : x = z; exact hxz ▸ mem_insert_self _ _
        by_cases hxS : x ∈ S; exact mem_insert_of_mem hxS
        exfalso
        have hxi : x ∈ fib i₁ := mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
          (hno ⟨w₁, hwz, hwS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfw⟩
        have heq := eq_of_subset_of_card_le (singleton_subset_iff.mpr hw₁) (by rw [card_singleton]; omega)
        rw [← heq, mem_singleton] at hxi; exact hadj.ne (hxi.symm)
      have hdeg := hrest w₁ hwz; rw [← G.card_neighborFinset_eq_degree] at hdeg
      have heq := eq_of_subset_of_card_le hsub (by rw [card_insert_of_notMem hzS]; omega)
      exact ((G.mem_neighborFinset w₁ z).mp (heq ▸ mem_insert_self _ _)).symm
    have hw₁_S : ∀ s ∈ S, G.Adj w₁ s := hfull_of_S4 w₁ (by have := (hdegS_lb i₁ w₁ hw₁).1; have hu := card_le_card (inter_subset_right : G.neighborFinset w₁ ∩ S ⊆ S); omega)
    -- Every `j ≠ i_big` has `(fib j).card ≤ 2 + Δ - (fib i_big).card ≤ 4`!
    let max_o := (Finset.univ.erase i_big).sup (fun j => (fib j).card)
    have hmax_ub : max_o ≤ 2 + Δ - (fib i_big).card := by
      apply Finset.sup_le; intro j hj
      have hsp2 := add_sum_erase (Finset.univ.erase i_big) (fun t => (fib t).card) hj
      have hc3 : ((Finset.univ.erase i_big).erase j).card = 3 := by
        rw [card_erase_of_mem hj, card_erase_of_mem (mem_univ i_big), card_univ, Fintype.card_fin]
      have hge3 : 3 ≤ ∑ t ∈ (Finset.univ.erase i_big).erase j, (fib t).card := by
        calc 3 = ∑ _t ∈ (Finset.univ.erase i_big).erase j, 1 := by rw [sum_const, hc3, smul_eq_mul]
          _ ≤ _ := sum_le_sum fun t _ => hfib_pos t
      omega
    have hmax_lb : 1 ≤ max_o := le_trans (by omega : 1 ≤ (fib i₁).card)
      (le_sup (f := fun j => (fib j).card) (mem_erase.mpr ⟨hi₁_ne, mem_univ i₁⟩))
    have hoth_le_max : ∀ j ≠ i_big, (fib j).card ≤ max_o := fun j hj =>
      le_sup (f := fun j => (fib j).card) (mem_erase.mpr ⟨hj, mem_univ j⟩)
    -- Check `U_R = {v ∈ fib i_big | (G.neighborFinset v ∩ S).card = 0}`:
    let U_R := (fib i_big).filter (fun v => (G.neighborFinset v ∩ S).card = 0)
    by_cases hUR_e : U_R = ∅
    · -- No vertex in `fib i_big` misses `S`: if `5 ≤ Δ`, `D₀ = insert w₁ S` closes (`Uncov = ∅`)!
      -- If `Δ = 4`: `(fib i_big).card = 5`, other 4 fibers are singletons (`c₁ = 4`, `N(z)` = 4 singletons)!
      by_cases hΔ5 : 5 ≤ Δ
      · let D₀ := insert w₁ S
        have hD₀_card : D₀.card = 5 := by rw [card_insert_of_notMem (mem_filter.mp hw₁).2.1.2, hScard]
        have hD₀_conn : (G.induce (D₀ : Set V)).Connected := connected_insert_star G w₁ S hw₁_S
        let Uncov := (Finset.univ \ D₀).filter (fun v => ∀ d ∈ D₀, ¬ G.Adj d v)
        have hUncov_0 : Uncov = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
          have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
          rcases hpart v with rfl | hvS | ⟨j, hvj⟩
          · exact hvno w₁ (mem_insert_self _ _) hw₁_z.symm
          · exact hvnotD (mem_insert_of_mem hvS)
          · by_cases hj : j = i_big
            · have hpos : 0 < (G.neighborFinset v ∩ S).card := by
                by_contra h0; have : v ∈ U_R := mem_filter.mpr ⟨hj ▸ hvj, by omega⟩
                rw [hUR_e] at this; exact notMem_empty v this
              obtain ⟨s, hs⟩ := card_pos.mp hpos
              exact hvno s (mem_insert_of_mem (mem_inter.mp hs).2) ((G.mem_neighborFinset v s).mp (mem_inter.mp hs).1).symm
            · have hj4 : (fib j).card ≤ 4 := by have := hoth_le_max j hj; omega
              have hpos : 0 < (G.neighborFinset v ∩ S).card := by have := (hdegS_lb j v hvj).1; have hu := card_le_card (inter_subset_right : G.neighborFinset v ∩ S ⊆ S); omega
              obtain ⟨s, hs⟩ := card_pos.mp hpos
              exact hvno s (mem_insert_of_mem (mem_inter.mp hs).2) ((G.mem_neighborFinset v s).mp (mem_inter.mp hs).1).symm
        have habs := cds_absorption G hConn D₀ ⟨w₁, mem_insert_self _ _⟩ hD₀_conn
        have h10 : 10 ≤ Fintype.card V - D₀.card - Uncov.card := by rw [hUncov_0, card_empty]; omega
        have h10r : (10 : ℝ) ≤ ((Fintype.card V - D₀.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
        push_cast at h10r
        have habs' : ((Fintype.card V - D₀.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
        linarith
      · have hΔ4_eq : Δ = 4 := by omega
        have hfib5 : (fib i_big).card = 5 := by omega
        have hoth1 : ∀ j ≠ i_big, (fib j).card = 1 := fun j hj => by
          have hj_er : j ∈ Finset.univ.erase i_big := mem_erase.mpr ⟨hj, mem_univ j⟩
          have hsp2 := add_sum_erase (Finset.univ.erase i_big) (fun t => (fib t).card) hj_er
          have hc3 : ((Finset.univ.erase i_big).erase j).card = 3 := by
            rw [card_erase_of_mem hj_er, card_erase_of_mem (mem_univ i_big), card_univ, Fintype.card_fin]
          have hge3 : 3 ≤ ∑ t ∈ (Finset.univ.erase i_big).erase j, (fib t).card := by
            calc 3 = ∑ _t ∈ (Finset.univ.erase i_big).erase j, 1 := by rw [sum_const, hc3, smul_eq_mul]
              _ ≤ _ := sum_le_sum fun t _ => hfib_pos t
          have := hfib_pos j; omega
        -- If `∃ s₀ ∈ S, 3 ≤ (G.neighborFinset s₀ ∩ fib i_big).card`: `D = {w₁, s₀}` (`2 + 2 = 4`)!
        -- Else `∀ s ∈ S, (G.neighborFinset s ∩ fib i_big).card ≤ 2` ⇒ `∃ v₀ ∈ fib i_big, 4 ≤ (G.neighborFinset v₀ ∩ fib i_big).card`, `D = {w₁, s₀, v₀}` (`3 + 0 = 3`)!
        by_cases hex_s3 : ∃ s₀ ∈ S, 3 ≤ (G.neighborFinset s₀ ∩ fib i_big).card
        · obtain ⟨s₀, hs₀S, h3⟩ := hex_s3
          let D := ({w₁, s₀} : Finset V)
          have hD_card : D.card ≤ 2 := card_le_two
          have hD_conn : (G.induce (D : Set V)).Connected :=
            isConnectedSet_to_induce_s5 G (isConnectedSet_pair_s5 G (hw₁_S s₀ hs₀S))
          let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
          have hUncov_sub : Uncov ⊆ fib i_big \ G.neighborFinset s₀ := fun v hv => by
            have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
            rcases hpart v with rfl | hvS | ⟨j, hvj⟩
            · exact absurd hw₁_z.symm (hvno w₁ (mem_insert_self _ _))
            · exact absurd (hw₁_S v hvS) (hvno w₁ (mem_insert_self _ _))
            · by_cases hj : j = i_big
              · exact mem_sdiff.mpr ⟨hj ▸ hvj, fun h => hvno s₀ (mem_insert_of_mem (mem_singleton_self _)) ((G.mem_neighborFinset s₀ v).mp h)⟩
              · exfalso
                have hj1 : (fib j).card = 1 := hoth1 j hj
                have hvS4 : (G.neighborFinset v ∩ S).card = 4 := by have := (hdegS_lb j v hvj).1; have hu := card_le_card (inter_subset_right : G.neighborFinset v ∩ S ⊆ S); omega
                exact hvno s₀ (mem_insert_of_mem (mem_singleton_self _)) (hfull_of_S4 v hvS4 s₀ hs₀S).symm
          have hUncov_le : Uncov.card ≤ 2 := by
            have h1 := card_le_card hUncov_sub; rw [card_sdiff, hfib5] at h1
            have h2 : (G.neighborFinset s₀ ∩ fib i_big).card ≤ (fib i_big ∩ G.neighborFinset s₀).card := by
              rw [inter_comm]
            omega
          have habs := cds_absorption G hConn D ⟨w₁, mem_insert_self _ _⟩ hD_conn
          have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by omega
          have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
          push_cast at h10r
          have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
          linarith
        · push Not at hex_s3
          have hsum_S_le8 : ∑ v ∈ fib i_big, (G.neighborFinset v ∩ S).card ≤ 8 := by
            have hswap : ∑ v ∈ fib i_big, (G.neighborFinset v ∩ S).card =
                ∑ s ∈ S, (G.neighborFinset s ∩ fib i_big).card := by
              calc
                ∑ v ∈ fib i_big, (G.neighborFinset v ∩ S).card
                    = ∑ v ∈ fib i_big, ∑ s ∈ S, (if G.Adj v s then 1 else 0) := by
                        refine Finset.sum_congr rfl fun v hv => ?_
                        have heq : G.neighborFinset v ∩ S = S.filter (fun s => G.Adj v s) := by
                          ext s
                          simp only [Finset.mem_inter, Finset.mem_filter, G.mem_neighborFinset]
                          exact and_comm
                        rw [heq, Finset.card_eq_sum_ones, ← Finset.sum_filter]
                _   = ∑ s ∈ S, ∑ v ∈ fib i_big, (if G.Adj v s then 1 else 0) := by
                        rw [Finset.sum_comm]
                _   = ∑ s ∈ S, (G.neighborFinset s ∩ fib i_big).card := by
                        refine Finset.sum_congr rfl fun s hs => ?_
                        have heq : (fib i_big).filter (fun v => G.Adj v s) = G.neighborFinset s ∩ fib i_big := by
                          ext v
                          simp only [Finset.mem_inter, Finset.mem_filter, G.mem_neighborFinset, adj_comm]
                          exact and_comm
                        rw [← Finset.sum_filter, Finset.card_eq_sum_ones, heq]
            rw [hswap]
            calc ∑ s ∈ S, (G.neighborFinset s ∩ fib i_big).card ≤ ∑ _s ∈ S, 2 := sum_le_sum fun s hs => by have := hex_s3 s hs; omega
              _ = 8 := by rw [sum_const, hScard, smul_eq_mul]
          -- Each `v ∈ fib i_big` has `v ≁ z` (wait: `4` singleton fibers hit `z` OR some `v` hits `z`? Wait: if `v ~ z`, `deg_F + deg_S ≥ 4`; if `4` singletons hit `z`, `v ≁ z`, `deg_F + deg_S ≥ 5`!).
          -- Actually sum of `deg_F(v) + deg_S(v) + (if z ~ v then 1 else 0) ≥ 5`:
          -- Wait: `∑_{v ∈ fib i_big} (if G.Adj z v then 1 else 0) ≤ 4 - (4 - ...)`: EVEN BETTER!
          -- Every `j ≠ i_big` has `(fib j).card = 1`, and we ALREADY proved EVERY singleton hits `z` (`hw₁_z` for ANY singleton!), so `∑_{j ≠ i_big} 1 = 4` singletons are ALL in `N(z)`!
          have hall_sing_z : ∀ j ≠ i_big, ∀ w ∈ fib j, G.Adj z w := fun j hj w hw => by
            obtain ⟨⟨hwz, hwS⟩, hfw⟩ := (mem_filter.mp hw).2
            have hj1 := hoth1 j hj
            have hsub : G.neighborFinset w ⊆ insert z S := fun x hx => by
              have hadj := (G.mem_neighborFinset w x).mp hx
              by_cases hxz : x = z; exact hxz ▸ mem_insert_self _ _
              by_cases hxS : x ∈ S; exact mem_insert_of_mem hxS
              exfalso
              have hxi : x ∈ fib j := mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
                (hno ⟨w, hwz, hwS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfw⟩
              have heq := eq_of_subset_of_card_le (singleton_subset_iff.mpr hw) (by rw [card_singleton]; omega)
              rw [← heq, mem_singleton] at hxi; exact hadj.ne hxi.symm
            have hdeg := hrest w hwz; rw [← G.card_neighborFinset_eq_degree] at hdeg
            have heq := eq_of_subset_of_card_le hsub (by rw [card_insert_of_notMem hzS]; omega)
            exact ((G.mem_neighborFinset w z).mp (heq ▸ mem_insert_self _ _)).symm
          have hNz_eq_oth : (Finset.univ.erase i_big).biUnion fib = G.neighborFinset z := by
            refine eq_of_subset_of_card_le (fun w hw => by
              obtain ⟨j, hj, hwj⟩ := mem_biUnion.mp hw
              exact (G.mem_neighborFinset z w).mpr (hall_sing_z j (mem_erase.mp hj).1 w hwj)) ?_
            rw [card_biUnion (hfib_disj.subset (erase_subset _ _)), G.card_neighborFinset_eq_degree]
            have hc4 : ∑ j ∈ Finset.univ.erase i_big, (fib j).card = 4 := by
              calc ∑ j ∈ Finset.univ.erase i_big, (fib j).card = ∑ _j ∈ Finset.univ.erase i_big, 1 := sum_congr rfl fun j hj => hoth1 j (mem_erase.mp hj).1
                _ = 4 := by rw [sum_const, card_erase_of_mem (mem_univ i_big), card_univ, Fintype.card_fin]; norm_num
            omega
          have hno_z_big : ∀ v ∈ fib i_big, ¬ G.Adj z v := fun v hv hzv => by
            have hv_in : v ∈ (Finset.univ.erase i_big).biUnion fib := hNz_eq_oth ▸ (G.mem_neighborFinset z v).mpr hzv
            obtain ⟨j, hj, hvj⟩ := mem_biUnion.mp hv_in
            exact (Finset.disjoint_left.mp (hfib_disj (mem_univ j) (mem_univ i_big) (mem_erase.mp hj).1)) hvj hv
          have hex_v4 : ∃ v₀ ∈ fib i_big, 4 ≤ (G.neighborFinset v₀ ∩ fib i_big).card := by
            by_contra hno4; push Not at hno4
            have hsum_F_le15 : ∑ v ∈ fib i_big, (G.neighborFinset v ∩ fib i_big).card ≤ 15 := by
              calc ∑ v ∈ fib i_big, (G.neighborFinset v ∩ fib i_big).card ≤ ∑ _v ∈ fib i_big, 3 := sum_le_sum fun v hv => by have := hno4 v hv; omega
                _ = 15 := by rw [sum_const, hfib5, smul_eq_mul]
            have hsum_ge25 : 25 ≤ ∑ v ∈ fib i_big, ((G.neighborFinset v ∩ fib i_big).card + (G.neighborFinset v ∩ S).card) := by
              calc 25 = ∑ _v ∈ fib i_big, 5 := by rw [sum_const, hfib5, smul_eq_mul]
                _ ≤ _ := sum_le_sum fun v hv => by
                    have hsub : G.neighborFinset v ⊆ (G.neighborFinset v ∩ fib i_big) ∪ (G.neighborFinset v ∩ S) := fun x hx => by
                      obtain ⟨⟨hvz, hvS⟩, hfv⟩ := (mem_filter.mp hv).2
                      have hvx := (G.mem_neighborFinset v x).mp hx
                      by_cases hxz : x = z; exact absurd (hxz ▸ hvx.symm) (hno_z_big v hv)
                      by_cases hxS : x ∈ S; exact mem_union_right _ (mem_inter.mpr ⟨hx, hxS⟩)
                      exact mem_union_left _ (mem_inter.mpr ⟨hx, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
                        (hno ⟨v, hvz, hvS⟩ ⟨x, hxz, hxS⟩ hvx).symm.trans hfv⟩⟩)
                    have hdeg := hrest v (mem_filter.mp hv).2.1.1; rw [← G.card_neighborFinset_eq_degree] at hdeg
                    exact hdeg.trans ((card_le_card hsub).trans (card_union_le _ _))
            rw [sum_add_distrib] at hsum_ge25; omega
          obtain ⟨v₀, hv₀, hdeg4⟩ := hex_v4
          have hpos_S : 0 < (G.neighborFinset v₀ ∩ S).card := by
            by_contra h0; have : v₀ ∈ U_R := mem_filter.mpr ⟨hv₀, by omega⟩
            rw [hUR_e] at this; exact notMem_empty v₀ this
          obtain ⟨s₀, hs₀⟩ := card_pos.mp hpos_S
          have hs₀S := (mem_inter.mp hs₀).2
          have hv₀s₀ : G.Adj v₀ s₀ := (G.mem_neighborFinset v₀ s₀).mp (mem_inter.mp hs₀).1
          let D := ({w₁, s₀, v₀} : Finset V)
          have hD_card : D.card ≤ 3 := by
            dsimp only [D]
            have h1 := card_insert_le w₁ ({s₀, v₀} : Finset V)
            have h2 := card_insert_le s₀ ({v₀} : Finset V)
            have h2' : ({s₀, v₀} : Finset V).card ≤ 2 := by simpa using h2
            omega
          have hD_conn : (G.induce (D : Set V)).Connected :=
            connected_insert_of_adj G ({s₀, v₀} : Finset V) (isConnectedSet_to_induce_s5 G (isConnectedSet_pair_s5 G hv₀s₀.symm))
              w₁ s₀ (mem_insert_self _ _) (hw₁_S s₀ hs₀S).symm
          have hv₀_dom : ∀ v ∈ fib i_big, v = v₀ ∨ G.Adj v₀ v := fun v hv => by
            have hsub : G.neighborFinset v₀ ∩ fib i_big ⊆ (fib i_big).erase v₀ := fun x hx =>
              mem_erase.mpr ⟨((G.mem_neighborFinset v₀ x).mp (mem_inter.mp hx).1).ne.symm, (mem_inter.mp hx).2⟩
            have heq := eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hv₀, hfib5]; omega)
            by_cases hvv : v = v₀; exact Or.inl hvv
            exact Or.inr ((G.mem_neighborFinset v₀ v).mp (mem_inter.mp (heq ▸ mem_erase.mpr ⟨hvv, hv⟩)).1)
          let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
          have hUncov_0 : Uncov = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
            have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
            rcases hpart v with rfl | hvS | ⟨j, hvj⟩
            · exact hvno w₁ (mem_insert_self _ _) hw₁_z.symm
            · exact hvno w₁ (mem_insert_self _ _) (hw₁_S v hvS)
            · by_cases hj : j = i_big
              · rcases hv₀_dom v (hj ▸ hvj) with rfl | hvv
                · exact hvnotD (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
                · exact hvno v₀ (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))) hvv
              · have hj1 := hoth1 j hj
                have hvS4 : (G.neighborFinset v ∩ S).card = 4 := by have := (hdegS_lb j v hvj).1; have hu := card_le_card (inter_subset_right : G.neighborFinset v ∩ S ⊆ S); omega
                exact hvno s₀ (mem_insert_of_mem (mem_insert_self _ _)) (hfull_of_S4 v hvS4 s₀ hs₀S).symm
          have habs := cds_absorption G hConn D ⟨w₁, mem_insert_self _ _⟩ hD_conn
          have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by rw [hUncov_0, card_empty]; omega
          have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
          push_cast at h10r
          have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
          linarith
    · -- `U_R ≠ ∅`: pick `r₀ ∈ U_R` (`(G.neighborFinset r₀ ∩ S).card = 0`)!
      obtain ⟨r₀, hr₀U⟩ := nonempty_iff_ne_empty.mpr hUR_e
      have hr₀F : r₀ ∈ fib i_big := (mem_filter.mp hr₀U).1
      have hr₀S0 : G.neighborFinset r₀ ∩ S = ∅ := card_eq_zero.mp (mem_filter.mp hr₀U).2
      obtain ⟨⟨hr₀z, hr₀nS⟩, hfr₀⟩ := (mem_filter.mp hr₀F).2
      -- Helper to pick `S' ⊆ S` of size `max_o` containing a required `s_req ∈ S`:
      have hpick_S' : ∀ s_req ∈ S, ∃ S' : Finset V, S' ⊆ S ∧ S'.card = max_o ∧ s_req ∈ S' ∧
          ∀ j ≠ i_big, ∀ v ∈ fib j, ∃ s ∈ S', G.Adj s v := fun s_req hs_req => by
        obtain ⟨S_rem, hS_rem_sub, hS_rem_c⟩ := Finset.exists_subset_card_eq (by rw [card_erase_of_mem hs_req, hScard]; omega : max_o - 1 ≤ (S.erase s_req).card)
        refine ⟨insert s_req S_rem, insert_subset hs_req (hS_rem_sub.trans (erase_subset _ _)), ?_, mem_insert_self _ _, fun j hj v hv => ?_⟩
        · rw [card_insert_of_notMem (fun h => (mem_erase.mp (hS_rem_sub h)).1 rfl), hS_rem_c]; omega
        · apply hS_sub_cov (insert s_req S_rem) (insert_subset hs_req (hS_rem_sub.trans (erase_subset _ _))) v
          have h1 : 5 - (fib j).card ≤ (G.neighborFinset v ∩ S).card := (hdegS_lb j v hv).1
          have h2 : (fib j).card ≤ max_o := hoth_le_max j hj
          have h3 : (insert s_req S_rem).card = max_o := by
            rw [card_insert_of_notMem (fun h => (mem_erase.mp (hS_rem_sub h)).1 rfl), hS_rem_c]; omega
          omega
      have hr₀_sub : G.neighborFinset r₀ ⊆ (fib i_big).erase r₀ ∪ {z} := fun t ht => by
        have hrt := (G.mem_neighborFinset r₀ t).mp ht
        by_cases htz : t = z; exact mem_union_right _ (htz ▸ mem_singleton_self _)
        by_cases htS : t ∈ S
        · exfalso; have : t ∈ G.neighborFinset r₀ ∩ S := mem_inter.mpr ⟨ht, htS⟩
          rw [hr₀S0] at this; exact notMem_empty t this
        exact mem_union_left _ (mem_erase.mpr ⟨hrt.ne.symm, mem_filter.mpr ⟨mem_univ t, ⟨htz, htS⟩,
          (hno ⟨r₀, hr₀z, hr₀nS⟩ ⟨t, htz, htS⟩ hrt).symm.trans hfr₀⟩⟩)
      have hdeg_r0 := hrest r₀ hr₀z; rw [← G.card_neighborFinset_eq_degree] at hdeg_r0
      by_cases hzr0 : G.Adj z r₀
      · obtain ⟨s_any, hs_any⟩ := card_pos.mp (by omega : 0 < S.card)
        obtain ⟨S', hS'sub, hS'c, _, hS'cov⟩ := hpick_S' s_any hs_any
        let D := insert r₀ (insert z (insert w₁ S'))
        have hD_card : D.card ≤ 3 + max_o := by
          dsimp only [D]
          have h1 := card_insert_le r₀ (insert z (insert w₁ S'))
          have h2 := card_insert_le z (insert w₁ S')
          have h3 := card_insert_le w₁ S'
          omega
        have hD_conn : (G.induce (D : Set V)).Connected := by
          have hwS' : ∀ s ∈ S', G.Adj w₁ s := fun s hs => hw₁_S s (hS'sub hs)
          exact connected_insert_of_adj G (insert z (insert w₁ S'))
            (connected_insert_of_adj G (insert w₁ S') (connected_insert_star G w₁ S' hwS') z w₁ (mem_insert_self _ _) hw₁_z.symm)
            r₀ z (mem_insert_self _ _) hzr0
        let missR := (fib i_big).erase r₀ \ G.neighborFinset r₀
        have hmissR_le : missR.card ≤ (fib i_big).card - 5 := by
          have hsub : G.neighborFinset r₀ ⊆ insert z (G.neighborFinset r₀ ∩ (fib i_big).erase r₀) := fun t ht => by
            rcases mem_union.mp (hr₀_sub ht) with hF | hz'
            · exact mem_insert_of_mem (mem_inter.mpr ⟨ht, hF⟩)
            · rw [mem_singleton.mp hz']; exact mem_insert_self _ _
          have h1 := (card_le_card hsub).trans (card_insert_le _ _)
          dsimp only [missR]; rw [card_sdiff, card_erase_of_mem hr₀F]; omega
        let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
        have hUncov_sub : Uncov ⊆ missR := fun v hv => by
          have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
          rcases hpart v with rfl | hvS | ⟨j, hvj⟩
          · exact absurd (mem_insert_of_mem (mem_insert_self _ _)) hvnotD
          · exact absurd (hw₁_S v hvS) (hvno w₁ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))
          · by_cases hj : j = i_big
            · exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hvnotD (h ▸ mem_insert_self _ _), hj ▸ hvj⟩,
                fun h => hvno r₀ (mem_insert_self _ _) ((G.mem_neighborFinset r₀ v).mp h)⟩
            · exfalso; obtain ⟨s, hs, hsv⟩ := hS'cov j hj v hvj
              exact hvno s (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hs))) hsv
        have hUncov_le : Uncov.card ≤ missR.card := card_le_card hUncov_sub
        have habs := cds_absorption G hConn D ⟨r₀, mem_insert_self _ _⟩ hD_conn
        have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by omega
        have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
        push_cast at h10r
        have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
        linarith
      · -- `¬ G.Adj z r₀`, so `(fib i_big).card ≥ 6`, `K0 = fib i_big ∩ N[r₀]`, `miss0 = fib i_big \ K0` has `miss0.card ≤ (fib i_big).card - 6`!
        let K0 := fib i_big ∩ insert r₀ (G.neighborFinset r₀)
        let miss0 := fib i_big \ K0
        have hmiss0_le : miss0.card ≤ (fib i_big).card - 6 := by
          have heq : miss0 = (fib i_big).erase r₀ \ G.neighborFinset r₀ := by
            ext t; simp only [miss0, K0, mem_sdiff, mem_inter, mem_insert, mem_erase, G.mem_neighborFinset]
            constructor
            · rintro ⟨htf, hno'⟩; exact ⟨⟨fun h => hno' ⟨htf, Or.inl h⟩, htf⟩, fun h => hno' ⟨htf, Or.inr h⟩⟩
            · rintro ⟨⟨hne, htf⟩, hno'⟩; exact ⟨htf, fun ⟨_, h⟩ => h.elim hne hno'⟩
          rw [heq, card_sdiff]
          have hsub : G.neighborFinset r₀ ⊆ G.neighborFinset r₀ ∩ (fib i_big).erase r₀ := fun t ht => by
            rcases mem_union.mp (hr₀_sub ht) with hF | hz'
            · exact mem_inter.mpr ⟨ht, hF⟩
            · exact absurd (mem_singleton.mp hz' ▸ (G.mem_neighborFinset r₀ t).mp ht).symm hzr0
          have h1 := card_le_card hsub
          rw [card_erase_of_mem hr₀F]
          omega
        have hfib_big_ge6 : 6 ≤ (fib i_big).card := by
          have h6 := (hdegS_lb i_big r₀ hr₀F).2 hzr0
          rw [hr₀S0, card_empty] at h6
          omega
        have hfib_big_le : (fib i_big).card ≤ 2 + Δ := by omega
        have hK0_dom : ∀ t ∈ K0, t = r₀ ∨ G.Adj r₀ t := fun t ht => by
          rcases mem_insert.mp (mem_inter.mp ht).2 with rfl | h2; exact Or.inl rfl; exact Or.inr ((G.mem_neighborFinset r₀ t).mp h2)
        have hr₀K0 : r₀ ∈ K0 := mem_inter.mpr ⟨hr₀F, mem_insert_self _ _⟩
        have hK0_conn : (G.induce (K0 : Set V)).Connected := by
          rw [← Finset.insert_erase hr₀K0]
          exact connected_insert_star G r₀ (K0.erase r₀) fun t ht => (hK0_dom t (mem_erase.mp ht).2).resolve_left (mem_erase.mp ht).1
        have hclose_k4 : ∀ (Dbase miss_rem : Finset V) (a' b' : V),
            (∀ t ∈ fib i_big, t ∈ Dbase ∨ (∃ d ∈ Dbase, G.Adj d t) ∨ t ∈ miss_rem) →
            a' ∈ Dbase → (G.induce (Dbase : Set V)).Connected →
            G.Adj a' b' → (b' = z ∨ b' ∈ S ∨ ∃ j, j ≠ i_big ∧ b' ∈ fib j) →
            Dbase.card + 2 + max_o + miss_rem.card ≤ Δ → False := fun Dbase miss_rem a' b' hDb_fib ha'D hDb_conn ha'b' hb'_out hbud => by
          rcases hb'_out with rfl | hb'S | ⟨j', hj'_ne, hb'j'⟩
          · obtain ⟨s_any, hs_any⟩ := card_pos.mp (by omega : 0 < S.card)
            obtain ⟨S', hS'sub, hS'c, _, hS'cov⟩ := hpick_S' s_any hs_any
            let D := insert w₁ (insert b' Dbase) ∪ S'
            have hD_eq : D = S' ∪ insert w₁ (insert b' Dbase) := union_comm _ _
            have hD_card : D.card ≤ Dbase.card + 2 + max_o := by
              have h1 := card_union_le (insert w₁ (insert b' Dbase)) S'
              have h2 := card_insert_le w₁ (insert b' Dbase); have h3 := card_insert_le b' Dbase; dsimp only [D]; omega
            have hD_conn : (G.induce (D : Set V)).Connected := by
              have h_to_w1 : ∀ x ∈ D, ReachIn G D x w₁ := fun x hx => by
                have hw1D : w₁ ∈ D := mem_union_left _ (mem_insert_self _ _)
                have hbD : b' ∈ D := mem_union_left _ (mem_insert_of_mem (mem_insert_self _ _))
                have hDb_sub : insert b' Dbase ⊆ D := subset_union_left.trans' (subset_insert _ _)
                rcases mem_union.mp hx with hx1 | hxS
                · rcases mem_insert.mp hx1 with rfl | hx2; exact reachIn_refl hw1D
                  exact reachIn_trans (reachIn_mono hDb_sub (reachIn_of_induce
                    (connected_insert_of_adj G Dbase hDb_conn b' a' ha'D ha'b') hx2 (mem_insert_self _ _)))
                    ⟨SimpleGraph.Walk.cons hw₁_z SimpleGraph.Walk.nil, fun y hy => by simp at hy; rcases hy with rfl | rfl; exact hbD; exact hw1D⟩
                · exact ⟨SimpleGraph.Walk.cons (hw₁_S x (hS'sub hxS)).symm SimpleGraph.Walk.nil,
                    fun y hy => by simp at hy; rcases hy with rfl | rfl; exact hx; exact hw1D⟩
              exact isConnectedSet_to_induce_s5 G ⟨⟨w₁, mem_union_left _ (mem_insert_self _ _)⟩,
                fun x hx y hy => reachIn_trans (h_to_w1 x hx) (reachIn_symm (h_to_w1 y hy))⟩
            let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
            have hUncov_sub : Uncov ⊆ miss_rem := fun v hv => by
              have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
              rcases hpart v with rfl | hvS | ⟨j, hvj⟩
              · exact absurd (mem_union_left _ (mem_insert_of_mem (mem_insert_self _ _))) hvnotD
              · exact absurd (hw₁_S v hvS) (hvno w₁ (mem_union_left _ (mem_insert_self _ _)))
              · by_cases hj : j = i_big
                · rcases hDb_fib v (hj ▸ hvj) with hvD | ⟨d, hd, hdv⟩ | hm
                  · exact absurd (mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem hvD))) hvnotD
                  · exact absurd hdv (hvno d (mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem hd))))
                  · exact hm
                · exfalso; obtain ⟨s, hs, hsv⟩ := hS'cov j hj v hvj
                  exact hvno s (mem_union_right _ hs) hsv
            have hUncov_le : Uncov.card ≤ miss_rem.card := card_le_card hUncov_sub
            have habs := cds_absorption G hConn D ⟨w₁, mem_union_left _ (mem_insert_self _ _)⟩ hD_conn
            have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by omega
            have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
            push_cast at h10r
            have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
            linarith
          · obtain ⟨S', hS'sub, hS'c, hb'S', hS'cov⟩ := hpick_S' b' hb'S
            let D := insert w₁ Dbase ∪ S'
            have hD_card : D.card ≤ Dbase.card + 1 + max_o := by
              have h1 := card_union_le (insert w₁ Dbase) S'; have h2 := card_insert_le w₁ Dbase; dsimp only [D]; omega
            have hD_conn : (G.induce (D : Set V)).Connected := by
              have h_to_w1 : ∀ x ∈ D, ReachIn G D x w₁ := fun x hx => by
                have hw1D : w₁ ∈ D := mem_union_left _ (mem_insert_self _ _)
                have hbD : b' ∈ D := mem_union_right _ hb'S'
                have hDb_sub : Dbase ⊆ D := subset_union_left.trans' (subset_insert _ _)
                rcases mem_union.mp hx with hx1 | hxS
                · rcases mem_insert.mp hx1 with rfl | hx2; exact reachIn_refl hw1D
                  exact reachIn_trans (reachIn_mono hDb_sub (reachIn_of_induce hDb_conn hx2 ha'D))
                    (reachIn_trans ⟨SimpleGraph.Walk.cons ha'b' SimpleGraph.Walk.nil,
                      fun y hy => by simp at hy; rcases hy with rfl | rfl; exact hDb_sub ha'D; exact hbD⟩
                      ⟨SimpleGraph.Walk.cons (hw₁_S b' hb'S).symm SimpleGraph.Walk.nil,
                        fun y hy => by simp at hy; rcases hy with rfl | rfl; exact hbD; exact hw1D⟩)
                · exact ⟨SimpleGraph.Walk.cons (hw₁_S x (hS'sub hxS)).symm SimpleGraph.Walk.nil,
                    fun y hy => by simp at hy; rcases hy with rfl | rfl; exact hx; exact hw1D⟩
              exact isConnectedSet_to_induce_s5 G ⟨⟨w₁, mem_union_left _ (mem_insert_self _ _)⟩,
                fun x hx y hy => reachIn_trans (h_to_w1 x hx) (reachIn_symm (h_to_w1 y hy))⟩
            let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
            have hUncov_sub : Uncov ⊆ miss_rem := fun v hv => by
              have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
              rcases hpart v with rfl | hvS | ⟨j, hvj⟩
              · exact absurd hw₁_z.symm (hvno w₁ (mem_union_left _ (mem_insert_self _ _)))
              · exact absurd (hw₁_S v hvS) (hvno w₁ (mem_union_left _ (mem_insert_self _ _)))
              · by_cases hj : j = i_big
                · rcases hDb_fib v (hj ▸ hvj) with hvD | ⟨d, hd, hdv⟩ | hm
                  · exact absurd (mem_union_left _ (mem_insert_of_mem hvD)) hvnotD
                  · exact absurd hdv (hvno d (mem_union_left _ (mem_insert_of_mem hd)))
                  · exact hm
                · exfalso; obtain ⟨s, hs, hsv⟩ := hS'cov j hj v hvj
                  exact hvno s (mem_union_right _ hs) hsv
            have hUncov_le : Uncov.card ≤ miss_rem.card := card_le_card hUncov_sub
            have habs := cds_absorption G hConn D ⟨w₁, mem_union_left _ (mem_insert_self _ _)⟩ hD_conn
            have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by omega
            have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
            push_cast at h10r
            have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
            linarith
          · have hj4 : (fib j').card ≤ 4 := by have := hoth_le_max j' hj'_ne; omega
            have hpos : 0 < (G.neighborFinset b' ∩ S).card := by have := (hdegS_lb j' b' hb'j').1; have hu := card_le_card (inter_subset_right : G.neighborFinset b' ∩ S ⊆ S); omega
            obtain ⟨s₀', hs₀'⟩ := card_pos.mp hpos
            have hs₀'S : s₀' ∈ S := (mem_inter.mp hs₀').2
            have hb's₀' : G.Adj b' s₀' := (G.mem_neighborFinset b' s₀').mp (mem_inter.mp hs₀').1
            obtain ⟨S', hS'sub, hS'c, hs₀'S', hS'cov⟩ := hpick_S' s₀' hs₀'S
            let D := insert w₁ (insert b' Dbase) ∪ S'
            have hD_card : D.card ≤ Dbase.card + 2 + max_o := by
              have h1 := card_union_le (insert w₁ (insert b' Dbase)) S'
              have h2 := card_insert_le w₁ (insert b' Dbase); have h3 := card_insert_le b' Dbase; dsimp only [D]; omega
            have hD_conn : (G.induce (D : Set V)).Connected := by
              have h_to_w1 : ∀ x ∈ D, ReachIn G D x w₁ := fun x hx => by
                have hw1D : w₁ ∈ D := mem_union_left _ (mem_insert_self _ _)
                have hbD : b' ∈ D := mem_union_left _ (mem_insert_of_mem (mem_insert_self _ _))
                have hsD : s₀' ∈ D := mem_union_right _ hs₀'S'
                have hDb_sub : insert b' Dbase ⊆ D := subset_union_left.trans' (subset_insert _ _)
                rcases mem_union.mp hx with hx1 | hxS
                · rcases mem_insert.mp hx1 with rfl | hx2; exact reachIn_refl hw1D
                  exact reachIn_trans (reachIn_mono hDb_sub (reachIn_of_induce
                    (connected_insert_of_adj G Dbase hDb_conn b' a' ha'D ha'b') hx2 (mem_insert_self _ _)))
                    (reachIn_trans ⟨SimpleGraph.Walk.cons hb's₀' SimpleGraph.Walk.nil,
                      fun y hy => by simp at hy; rcases hy with rfl | rfl; exact hbD; exact hsD⟩
                      ⟨SimpleGraph.Walk.cons (hw₁_S s₀' hs₀'S).symm SimpleGraph.Walk.nil,
                        fun y hy => by simp at hy; rcases hy with rfl | rfl; exact hsD; exact hw1D⟩)
                · exact ⟨SimpleGraph.Walk.cons (hw₁_S x (hS'sub hxS)).symm SimpleGraph.Walk.nil,
                    fun y hy => by simp at hy; rcases hy with rfl | rfl; exact hx; exact hw1D⟩
              exact isConnectedSet_to_induce_s5 G ⟨⟨w₁, mem_union_left _ (mem_insert_self _ _)⟩,
                fun x hx y hy => reachIn_trans (h_to_w1 x hx) (reachIn_symm (h_to_w1 y hy))⟩
            let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
            have hUncov_sub : Uncov ⊆ miss_rem := fun v hv => by
              have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
              rcases hpart v with rfl | hvS | ⟨j, hvj⟩
              · exact absurd hw₁_z.symm (hvno w₁ (mem_union_left _ (mem_insert_self _ _)))
              · exact absurd (hw₁_S v hvS) (hvno w₁ (mem_union_left _ (mem_insert_self _ _)))
              · by_cases hj : j = i_big
                · rcases hDb_fib v (hj ▸ hvj) with hvD | ⟨d, hd, hdv⟩ | hm
                  · exact absurd (mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem hvD))) hvnotD
                  · exact absurd hdv (hvno d (mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem hd))))
                  · exact hm
                · exfalso; obtain ⟨s, hs, hsv⟩ := hS'cov j hj v hvj
                  exact hvno s (mem_union_right _ hs) hsv
            have hUncov_le : Uncov.card ≤ miss_rem.card := card_le_card hUncov_sub
            have habs := cds_absorption G hConn D ⟨w₁, mem_union_left _ (mem_insert_self _ _)⟩ hD_conn
            have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by omega
            have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
            push_cast at h10r
            have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
            linarith
        -- Run `exists_edge_leaving_k1` from `K0`:
        obtain ⟨s₀, hs₀S⟩ := card_pos.mp (by omega : 0 < S.card)
        have hs₀_nK0 : s₀ ∉ K0 := fun h => (mem_filter.mp (mem_inter.mp h).1).2.1.2 hs₀S
        obtain ⟨a₀, ha₀K0, b₀, hb₀K0, ha₀b₀⟩ :=
          exists_edge_leaving_k1 G hConn K0 ⟨r₀, hr₀K0⟩ ⟨s₀, mem_sdiff.mpr ⟨mem_univ s₀, hs₀_nK0⟩⟩
        have hD0_conn : (G.induce ((insert a₀ ({r₀} : Finset V) : Finset V) : Set V)).Connected := by
          by_cases har : a₀ = r₀
          · rw [har]
            rw [show ({r₀, r₀} : Finset V) = ({r₀} : Finset V) from by simp]
            exact connected_insert_star G r₀ ∅ (fun _ h => absurd h (notMem_empty _))
          · have h_edge : G.Adj a₀ r₀ := ((hK0_dom a₀ ha₀K0).resolve_left har).symm
            exact isConnectedSet_to_induce_s5 G (isConnectedSet_pair_s5 G h_edge)
        have hD0_card : (insert a₀ ({r₀} : Finset V)).card ≤ 2 := by
          have := card_insert_le a₀ ({r₀} : Finset V); rw [card_singleton] at this; omega
        have hDb_fib0 : ∀ (a : V), ∀ t ∈ fib i_big, t ∈ insert a ({r₀} : Finset V) ∨
            (∃ d ∈ insert a ({r₀} : Finset V), G.Adj d t) ∨ t ∈ miss0 := fun a t ht => by
          by_cases htK : t ∈ K0
          · rcases hK0_dom t htK with rfl | hrt
            · exact Or.inl (mem_insert_of_mem (mem_singleton_self _))
            · exact Or.inr (Or.inl ⟨r₀, mem_insert_of_mem (mem_singleton_self _), hrt⟩)
          · exact Or.inr (Or.inr (mem_sdiff.mpr ⟨ht, htK⟩))
        by_cases hb₀_out : b₀ = z ∨ b₀ ∈ S ∨ ∃ j, j ≠ i_big ∧ b₀ ∈ fib j
        · exact hclose_k4 (insert a₀ ({r₀} : Finset V)) miss0 a₀ b₀ (hDb_fib0 a₀) (mem_insert_self _ _) hD0_conn ha₀b₀ hb₀_out (by omega)
        · have hb₀_miss : b₀ ∈ miss0 := by
            rcases hpart b₀ with rfl | hb₀S | ⟨j, hb₀j⟩
            · exact absurd (Or.inl rfl) hb₀_out
            · exact absurd (Or.inr (Or.inl hb₀S)) hb₀_out
            · by_cases hj : j = i_big
              · exact mem_sdiff.mpr ⟨hj ▸ hb₀j, hb₀K0⟩
              · exact absurd (Or.inr (Or.inr ⟨j, hj, hb₀j⟩)) hb₀_out
          let K1 := insert b₀ K0
          let miss1 := miss0.erase b₀
          have hmiss1_c : miss1.card ≤ miss0.card - 1 := by dsimp only [miss1]; rw [card_erase_of_mem hb₀_miss]
          have hmiss1_bound : miss1.card ≤ (fib i_big).card - 7 := by omega
          have hfib_ge7 : 7 ≤ (fib i_big).card := by
            have hpos : 0 < miss0.card := Finset.card_pos.mpr ⟨b₀, hb₀_miss⟩
            omega
          have hK1_conn : (G.induce (K1 : Set V)).Connected := connected_insert_of_adj G K0 hK0_conn b₀ a₀ ha₀K0 ha₀b₀
          have hs₀_nK1 : s₀ ∉ K1 := fun h => by
            rcases mem_insert.mp h with h1 | h2
            · exact (mem_filter.mp (mem_sdiff.mp hb₀_miss).1).2.1.2 (h1 ▸ hs₀S)
            · exact hs₀_nK0 h2
          obtain ⟨a₁, ha₁K1, b₁, hb₁K1, ha₁b₁⟩ :=
            exists_edge_leaving_k1 G hConn K1 ⟨r₀, mem_insert_of_mem hr₀K0⟩ ⟨s₀, mem_sdiff.mpr ⟨mem_univ s₀, hs₀_nK1⟩⟩
          have hD1_of_K1 : ∃ D1 : Finset V, D1.card ≤ (if a₁ ∈ K0 then 2 else 3) ∧
              a₁ ∈ D1 ∧ (G.induce (D1 : Set V)).Connected ∧
              (∀ t ∈ fib i_big, t ∈ D1 ∨ (∃ d ∈ D1, G.Adj d t) ∨ t ∈ (if a₁ ∈ K0 then miss0 else miss1)) := by
            by_cases ha₁K0 : a₁ ∈ K0
            · refine ⟨insert a₁ ({r₀} : Finset V), ?_, mem_insert_self _ _, ?_, fun t ht => ?_⟩
              · rw [if_pos ha₁K0]; have := card_insert_le a₁ ({r₀} : Finset V); rw [card_singleton] at this; omega
              · by_cases har : a₁ = r₀
                · rw [har]
                  rw [show ({r₀, r₀} : Finset V) = ({r₀} : Finset V) from by simp]
                  exact connected_insert_star G r₀ ∅ (fun _ h => absurd h (notMem_empty _))
                · have h_edge : G.Adj a₁ r₀ := ((hK0_dom a₁ ha₁K0).resolve_left har).symm
                  exact isConnectedSet_to_induce_s5 G (isConnectedSet_pair_s5 G h_edge)
              · rw [if_pos ha₁K0]; exact hDb_fib0 a₁ t ht
            · have ha₁b₀ : a₁ = b₀ := (mem_insert.mp ha₁K1).resolve_right ha₁K0
              refine ⟨insert b₀ (insert a₀ ({r₀} : Finset V)), ?_, ha₁b₀ ▸ mem_insert_self _ _, ?_, fun t ht => ?_⟩
              · rw [if_neg ha₁K0]; have := card_insert_le b₀ (insert a₀ ({r₀} : Finset V)); omega
              · exact connected_insert_of_adj G (insert a₀ ({r₀} : Finset V)) hD0_conn b₀ a₀ (mem_insert_self _ _) ha₀b₀
              · rw [if_neg ha₁K0]
                rcases hDb_fib0 a₀ t ht with h1 | h2 | hm
                · exact Or.inl (mem_insert_of_mem h1)
                · exact Or.inr (Or.inl (by obtain ⟨d, hd, hdt⟩ := h2; exact ⟨d, mem_insert_of_mem hd, hdt⟩))
                · by_cases htb : t = b₀
                  · exact Or.inl (htb ▸ mem_insert_self _ _)
                  · exact Or.inr (Or.inr (mem_erase.mpr ⟨htb, hm⟩))
          obtain ⟨D1, hD1_c, ha₁D1, hD1_conn, hD1_fib⟩ := hD1_of_K1
          by_cases hb₁_out : b₁ = z ∨ b₁ ∈ S ∨ ∃ j, j ≠ i_big ∧ b₁ ∈ fib j
          · refine hclose_k4 D1 (if a₁ ∈ K0 then miss0 else miss1) a₁ b₁ hD1_fib ha₁D1 hD1_conn ha₁b₁ hb₁_out ?_
            by_cases ha₁K0 : a₁ ∈ K0
            · rw [if_pos ha₁K0] at hD1_c ⊢; omega
            · rw [if_neg ha₁K0] at hD1_c ⊢; omega
          · have hb₁_miss1 : b₁ ∈ miss1 := by
              rcases hpart b₁ with rfl | hb₁S | ⟨j, hb₁j⟩
              · exact absurd (Or.inl rfl) hb₁_out
              · exact absurd (Or.inr (Or.inl hb₁S)) hb₁_out
              · by_cases hj : j = i_big
                · have hbm : b₁ ∈ miss0 := by
                    by_contra hnm; exact hb₁K1 (mem_insert_of_mem (by
                      by_contra hnK; exact hnm (mem_sdiff.mpr ⟨hj ▸ hb₁j, hnK⟩)))
                  have hne : b₁ ≠ b₀ := fun h => hb₁K1 (h ▸ mem_insert_self _ _)
                  exact mem_erase.mpr ⟨hne, hbm⟩
                · exact absurd (Or.inr (Or.inr ⟨j, hj, hb₁j⟩)) hb₁_out
            -- Now `miss1.Nonempty` forces `miss0.card = 2`, `(fib i_big).card = 8`, `Δ = 7`, `max_o = 1`, `miss2 := miss1.erase b₁ = ∅`!
            have hmiss1_pos : 1 ≤ miss1.card := card_pos.mpr ⟨b₁, hb₁_miss1⟩
            let K2 := insert b₁ K1
            let miss2 := miss1.erase b₁
            have hmiss2_c : miss2.card ≤ (fib i_big).card - 8 := by
              dsimp only [miss2]; rw [card_erase_of_mem hb₁_miss1]; omega
            have hK2_conn : (G.induce (K2 : Set V)).Connected := connected_insert_of_adj G K1 hK1_conn b₁ a₁ ha₁K1 ha₁b₁
            have hs₀_nK2 : s₀ ∉ K2 := fun h => by
              rcases mem_insert.mp h with h1 | h2
              · exact (mem_filter.mp (mem_sdiff.mp (mem_erase.mp hb₁_miss1).2).1).2.1.2 (h1 ▸ hs₀S)
              · exact hs₀_nK1 h2
            obtain ⟨a₂, ha₂K2, b₂, hb₂K2, ha₂b₂⟩ :=
              exists_edge_leaving_k1 G hConn K2 ⟨r₀, mem_insert_of_mem (mem_insert_of_mem hr₀K0)⟩ ⟨s₀, mem_sdiff.mpr ⟨mem_univ s₀, hs₀_nK2⟩⟩
            have hb₂_out : b₂ = z ∨ b₂ ∈ S ∨ ∃ j, j ≠ i_big ∧ b₂ ∈ fib j := by
              rcases hpart b₂ with rfl | hb₂S | ⟨j, hb₂j⟩
              · exact Or.inl rfl
              · exact Or.inr (Or.inl hb₂S)
              · by_cases hj : j = i_big
                · exfalso
                  have hbm0 : b₂ ∈ miss0 := by
                    by_contra hnm; exact hb₂K2 (mem_insert_of_mem (mem_insert_of_mem (by
                      by_contra hnK; exact hnm (mem_sdiff.mpr ⟨hj ▸ hb₂j, hnK⟩))))
                  have hne0 : b₂ ≠ b₀ := fun h => hb₂K2 (mem_insert_of_mem (h ▸ mem_insert_self _ _))
                  have hne1 : b₂ ≠ b₁ := fun h => hb₂K2 (h ▸ mem_insert_self _ _)
                  have : b₂ ∈ miss2 := mem_erase.mpr ⟨hne1, mem_erase.mpr ⟨hne0, hbm0⟩⟩
                  have hpos : 0 < miss2.card := Finset.card_pos.mpr ⟨b₂, this⟩
                  have hfib_le8 : (fib i_big).card ≤ 8 := by omega
                  omega
                · exact Or.inr (Or.inr ⟨j, hj, hb₂j⟩)
            by_cases ha₂b₁ : a₂ = b₁
            · let D2 := insert b₁ D1
              have hD2_c : D2.card ≤ D1.card + 1 := card_insert_le _ _
              have hD2_conn : (G.induce (D2 : Set V)).Connected :=
                connected_insert_of_adj G D1 hD1_conn b₁ a₁ ha₁D1 ha₁b₁
              by_cases ha₁K0 : a₁ ∈ K0
              · have hD2_fib : ∀ t ∈ fib i_big, t ∈ D2 ∨ (∃ d ∈ D2, G.Adj d t) ∨ t ∈ miss0.erase b₁ := fun t ht => by
                  rcases hD1_fib t ht with h1 | h2 | hm
                  · exact Or.inl (mem_insert_of_mem h1)
                  · exact Or.inr (Or.inl (by obtain ⟨d, hd, hdt⟩ := h2; exact ⟨d, mem_insert_of_mem hd, hdt⟩))
                  · rw [if_pos ha₁K0] at hm
                    by_cases htb₁ : t = b₁
                    · exact Or.inl (htb₁ ▸ mem_insert_self _ _)
                    · exact Or.inr (Or.inr (mem_erase.mpr ⟨htb₁, hm⟩))
                have hmb : (miss0.erase b₁).card ≤ miss0.card - 1 := by rw [card_erase_of_mem (mem_erase.mp hb₁_miss1).2]
                rw [if_pos ha₁K0] at hD1_c
                exact hclose_k4 D2 (miss0.erase b₁) a₂ b₂ hD2_fib (ha₂b₁ ▸ mem_insert_self _ _) hD2_conn ha₂b₂ hb₂_out (by omega)
              · have hD2_fib : ∀ t ∈ fib i_big, t ∈ D2 ∨ (∃ d ∈ D2, G.Adj d t) ∨ t ∈ miss2 := fun t ht => by
                  rcases hD1_fib t ht with h1 | h2 | hm
                  · exact Or.inl (mem_insert_of_mem h1)
                  · exact Or.inr (Or.inl (by obtain ⟨d, hd, hdt⟩ := h2; exact ⟨d, mem_insert_of_mem hd, hdt⟩))
                  · rw [if_neg ha₁K0] at hm
                    by_cases htb₁ : t = b₁
                    · exact Or.inl (htb₁ ▸ mem_insert_self _ _)
                    · exact Or.inr (Or.inr (mem_erase.mpr ⟨htb₁, hm⟩))
                rw [if_neg ha₁K0] at hD1_c
                exact hclose_k4 D2 miss2 a₂ b₂ hD2_fib (ha₂b₁ ▸ mem_insert_self _ _) hD2_conn ha₂b₂ hb₂_out (by omega)
            · have ha₂K1 : a₂ ∈ K1 := (mem_insert.mp ha₂K2).resolve_left ha₂b₁
              by_cases ha₂K0 : a₂ ∈ K0
              · let D2 := insert a₂ ({r₀} : Finset V)
                have hD2_c : D2.card ≤ 2 := by have := card_insert_le a₂ ({r₀} : Finset V); rw [card_singleton] at this; omega
                have hD2_conn : (G.induce (D2 : Set V)).Connected := by
                  dsimp only [D2]
                  by_cases har : a₂ = r₀
                  · rw [har]
                    rw [show ({r₀, r₀} : Finset V) = ({r₀} : Finset V) from by simp]
                    exact connected_insert_star G r₀ ∅ (fun _ h => absurd h (notMem_empty _))
                  · have h_edge : G.Adj a₂ r₀ := ((hK0_dom a₂ ha₂K0).resolve_left har).symm
                    exact isConnectedSet_to_induce_s5 G (isConnectedSet_pair_s5 G h_edge)
                exact hclose_k4 D2 miss0 a₂ b₂ (hDb_fib0 a₂) (mem_insert_self _ _) hD2_conn ha₂b₂ hb₂_out (by omega)
              · have ha₂b₀ : a₂ = b₀ := (mem_insert.mp ha₂K1).resolve_right ha₂K0
                let D2 := insert b₀ (insert a₀ ({r₀} : Finset V))
                have hD2_c : D2.card ≤ 3 := (card_insert_le _ _).trans (Nat.succ_le_succ hD0_card)
                have hD2_conn : (G.induce (D2 : Set V)).Connected :=
                  connected_insert_of_adj G (insert a₀ ({r₀} : Finset V)) hD0_conn b₀ a₀ (mem_insert_self _ _) ha₀b₀
                have hD2_fib : ∀ t ∈ fib i_big, t ∈ D2 ∨ (∃ d ∈ D2, G.Adj d t) ∨ t ∈ miss1 := fun t ht => by
                  rcases hDb_fib0 a₀ t ht with h1 | h2 | hm
                  · exact Or.inl (mem_insert_of_mem h1)
                  · exact Or.inr (Or.inl (by obtain ⟨d, hd, hdt⟩ := h2; exact ⟨d, mem_insert_of_mem hd, hdt⟩))
                  · by_cases htb : t = b₀; exact Or.inl (htb ▸ mem_insert_self _ _)
                    exact Or.inr (Or.inr (mem_erase.mpr ⟨htb, hm⟩))
                exact hclose_k4 D2 miss1 a₂ b₂ hD2_fib (ha₂b₀ ▸ mem_insert_self _ _) hD2_conn ha₂b₂ hb₂_out (by omega)
  · -- `∀ i : Fin 5, (fib i).card ≤ 4`:
    push Not at hbig
    by_cases hex_1 : ∃ i₁ : Fin 5, (fib i₁).card = 1
    · obtain ⟨i₁, hi₁_1⟩ := hex_1
      obtain ⟨w₁, hw₁⟩ := card_pos.mp (by omega : 0 < (fib i₁).card)
      have hw₁_z : G.Adj z w₁ := by
        obtain ⟨⟨hwz, hwS⟩, hfw⟩ := (mem_filter.mp hw₁).2
        have hsub : G.neighborFinset w₁ ⊆ insert z S := fun x hx => by
          have hadj := (G.mem_neighborFinset w₁ x).mp hx
          by_cases hxz : x = z; exact hxz ▸ mem_insert_self _ _
          by_cases hxS : x ∈ S; exact mem_insert_of_mem hxS
          exfalso
          have hxi : x ∈ fib i₁ := mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
            (hno ⟨w₁, hwz, hwS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfw⟩
          have heq := eq_of_subset_of_card_le (singleton_subset_iff.mpr hw₁) (by rw [card_singleton]; omega)
          rw [← heq, mem_singleton] at hxi; exact hadj.ne hxi.symm
        have hdeg := hrest w₁ hwz; rw [← G.card_neighborFinset_eq_degree] at hdeg
        have heq := eq_of_subset_of_card_le hsub (by rw [card_insert_of_notMem hzS]; omega)
        exact ((G.mem_neighborFinset w₁ z).mp (heq ▸ mem_insert_self _ _)).symm
      have hw₁_S : ∀ s ∈ S, G.Adj w₁ s := hfull_of_S4 w₁ (by have := (hdegS_lb i₁ w₁ hw₁).1; have hu := card_le_card (inter_subset_right : G.neighborFinset w₁ ∩ S ⊆ S); omega)
      by_cases hΔ5 : 5 ≤ Δ
      · let D₀ := insert w₁ S
        have hD₀_card : D₀.card = 5 := by rw [card_insert_of_notMem (mem_filter.mp hw₁).2.1.2, hScard]
        have hD₀_conn : (G.induce (D₀ : Set V)).Connected := connected_insert_star G w₁ S hw₁_S
        let Uncov := (Finset.univ \ D₀).filter (fun v => ∀ d ∈ D₀, ¬ G.Adj d v)
        have hUncov_0 : Uncov = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
          have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
          rcases hpart v with rfl | hvS | ⟨j, hvj⟩
          · exact hvno w₁ (mem_insert_self _ _) hw₁_z.symm
          · exact hvnotD (mem_insert_of_mem hvS)
          · have hj4 : (fib j).card ≤ 4 := by have := hbig j; omega
            have hpos : 0 < (G.neighborFinset v ∩ S).card := by have := (hdegS_lb j v hvj).1; have hu := card_le_card (inter_subset_right : G.neighborFinset v ∩ S ⊆ S); omega
            obtain ⟨s, hs⟩ := card_pos.mp hpos
            exact hvno s (mem_insert_of_mem (mem_inter.mp hs).2) ((G.mem_neighborFinset v s).mp (mem_inter.mp hs).1).symm
        have habs := cds_absorption G hConn D₀ ⟨w₁, mem_insert_self _ _⟩ hD₀_conn
        have h10 : 10 ≤ Fintype.card V - D₀.card - Uncov.card := by rw [hUncov_0, card_empty]; omega
        have h10r : (10 : ℝ) ≤ ((Fintype.card V - D₀.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
        push_cast at h10r
        have habs' : ((Fintype.card V - D₀.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
        linarith
      · have hΔ4_eq : Δ = 4 := by omega
        -- `∑ fib = 9`, `∀ i, (fib i).card ≤ 4`: at most one vertex `v_z` in a size-4 fiber can have `|N(v) ∩ S| = 1`!
        -- Actually let's check: can `∃ v, (G.neighborFinset v ∩ S).card = 1` happen? ONLY in a size-4 fiber (`(1,1,1,2,4)`),
        -- where `c₁ = 3` singletons are ALL in `N(z)`, so AT MOST 1 vertex `v_z` in `fib_4` hits `z` (`|N(z) ∩ fib_4| ≤ 1`)!
        have hsing_z : ∀ i : Fin 5, (fib i).card = 1 → ∀ w ∈ fib i, G.Adj z w := fun i hi1 w hw => by
          obtain ⟨⟨hwz, hwS⟩, hfw⟩ := (mem_filter.mp hw).2
          have hsub : G.neighborFinset w ⊆ insert z S := fun x hx => by
            have hadj := (G.mem_neighborFinset w x).mp hx
            by_cases hxz : x = z; exact hxz ▸ mem_insert_self _ _
            by_cases hxS : x ∈ S; exact mem_insert_of_mem hxS
            exfalso
            have hxi : x ∈ fib i := mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
              (hno ⟨w, hwz, hwS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfw⟩
            have heq := eq_of_subset_of_card_le (singleton_subset_iff.mpr hw) (by rw [card_singleton]; omega)
            rw [← heq, mem_singleton] at hxi; exact hadj.ne hxi.symm
          have hdeg := hrest w hwz; rw [← G.card_neighborFinset_eq_degree] at hdeg
          have heq := eq_of_subset_of_card_le hsub (by rw [card_insert_of_notMem hzS]; omega)
          exact ((G.mem_neighborFinset w z).mp (heq ▸ mem_insert_self _ _)).symm
        let bad1 := Finset.univ.filter (fun v => ∃ i : Fin 5, v ∈ fib i ∧ (G.neighborFinset v ∩ S).card ≤ 1)
        have hbad1_le1 : bad1.card ≤ 1 := by
          have hbad_sub : bad1 ⊆ G.neighborFinset z := fun v hv => by
            obtain ⟨i, hvi, hle1⟩ := (mem_filter.mp hv).2
            by_contra hnz
            have h1 := (hdegS_lb i v hvi).2 (fun h => hnz ((G.mem_neighborFinset z v).mpr h))
            have := hbig i; omega
          by_cases hbe : bad1 = ∅; rw [hbe, card_empty]; omega
          obtain ⟨v_b, hv_b⟩ := nonempty_iff_ne_empty.mpr hbe
          obtain ⟨i_4, hvb4, hle1_b⟩ := (mem_filter.mp hv_b).2
          have hi4_4 : (fib i_4).card = 4 := by have := (hdegS_lb i_4 v_b hvb4).1; have := hbig i_4; omega
          -- Since `(fib i_4).card = 4` and `∑ fib = 9`, the other 4 fibers have sum 5 ⇒ `≥ 3` singletons!
          have hsp := add_sum_erase Finset.univ (fun j => (fib j).card) (mem_univ i_4)
          let S1 := (Finset.univ.erase i_4).filter (fun j => (fib j).card = 1)
          have hS1_ge3 : 3 ≤ S1.card := by
            by_contra hle2
            have hge6 : 6 ≤ ∑ j ∈ Finset.univ.erase i_4, (fib j).card := by
              have hsp' : (∑ j ∈ Finset.univ.erase i_4, (fib j).card) =
                  (∑ j ∈ (Finset.univ.erase i_4) \ S1, (fib j).card) + (∑ j ∈ S1, (fib j).card) := by
                simpa [S1] using (sum_sdiff (filter_subset (fun j => (fib j).card = 1) (Finset.univ.erase i_4)) (f := fun j => (fib j).card)).symm
              rw [hsp']
              have hc : ((Finset.univ.erase i_4) \ S1).card ≥ 2 := by
                rw [card_sdiff, inter_eq_left.mpr (by simpa [S1] using filter_subset (fun j => (fib j).card = 1) (Finset.univ.erase i_4)), card_erase_of_mem (mem_univ i_4), card_univ, Fintype.card_fin]
                omega
              have h1 : S1.card ≤ ∑ j ∈ S1, (fib j).card := by
                calc S1.card = ∑ _j ∈ S1, 1 := by rw [sum_const, smul_eq_mul, mul_one]
                  _ ≤ _ := sum_le_sum fun j hj => hfib_pos j
              have h2 : 2 * ((Finset.univ.erase i_4) \ S1).card ≤ ∑ j ∈ (Finset.univ.erase i_4) \ S1, (fib j).card := by
                calc 2 * ((Finset.univ.erase i_4) \ S1).card = ∑ _j ∈ (Finset.univ.erase i_4) \ S1, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
                  _ ≤ _ := sum_le_sum fun j hj => by
                      have hne1 : (fib j).card ≠ 1 := fun h => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨(mem_sdiff.mp hj).1, h⟩)
                      have := hfib_pos j; omega
              have hpartition : S1.card + ((Finset.univ.erase i_4) \ S1).card = 4 := by
                rw [card_sdiff, inter_eq_left.mpr (by simpa [S1] using filter_subset (fun j => (fib j).card = 1) (Finset.univ.erase i_4)), card_erase_of_mem (mem_univ i_4), card_univ, Fintype.card_fin]
                omega
              omega
            omega
          have hdj : Disjoint (S1.biUnion fib) bad1 := Finset.disjoint_left.mpr fun w hw1 hw2 => by
            obtain ⟨j, hj, hwj⟩ := mem_biUnion.mp hw1; obtain ⟨i, hwi, hle1⟩ := (mem_filter.mp hw2).2
            have hij : j = i := by by_contra hne; exact (Finset.disjoint_left.mp (hfib_disj (mem_univ j) (mem_univ i) hne)) hwj hwi
            have hj1 := (mem_filter.mp hj).2; rw [hij] at hj1
            have := (hdegS_lb i w hwi).1; have hu := card_le_card (inter_subset_right : G.neighborFinset w ∩ S ⊆ S); omega
          have hS1_sub : S1.biUnion fib ⊆ G.neighborFinset z := fun w hw => by
            obtain ⟨j, hj, hwj⟩ := mem_biUnion.mp hw
            exact (G.mem_neighborFinset z w).mpr (hsing_z j (mem_filter.mp hj).2 w hwj)
          have h1 := card_le_card (union_subset hS1_sub hbad_sub)
          rw [card_union_of_disjoint hdj, card_biUnion (hfib_disj.subset (subset_univ _)), G.card_neighborFinset_eq_degree] at h1
          have hge3 : 3 ≤ ∑ j ∈ S1, (fib j).card := by
            calc 3 ≤ S1.card := hS1_ge3
              _ = ∑ _j ∈ S1, 1 := by rw [sum_const, smul_eq_mul, mul_one]
              _ ≤ _ := sum_le_sum fun j hj => hfib_pos j
          omega
        -- Pick `s_drop ∈ S`: if `bad1.Nonempty` (`bad1 = {v_b}`), pick `s_drop ∉ G.neighborFinset v_b ∩ S` (`|N(v_b) ∩ S| ≤ 1 < 4 = |S|`)!
        have hex_drop : ∃ s_drop ∈ S, ∀ v ∈ bad1, ¬ G.Adj s_drop v := by
          by_cases hbe : bad1 = ∅
          · obtain ⟨s, hs⟩ := card_pos.mp (by omega : 0 < S.card)
            exact ⟨s, hs, fun v hv => absurd hv (hbe ▸ notMem_empty v)⟩
          · obtain ⟨v_b, hv_b⟩ := nonempty_iff_ne_empty.mpr hbe
            have hbg : bad1 = {v_b} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hv_b) hbad1_le1).symm
            have hle1 : (G.neighborFinset v_b ∩ S).card ≤ 1 := (mem_filter.mp hv_b).2.choose_spec.2
            obtain ⟨s, hs⟩ := card_pos.mp (by
              rw [Finset.card_sdiff_of_subset (inter_subset_right : G.neighborFinset v_b ∩ S ⊆ S)]
              rw [hScard]
              omega)
            refine ⟨s, (mem_sdiff.mp hs).1, fun v hv => ?_⟩
            rw [hbg, mem_singleton] at hv
            intro hsv; exact (mem_sdiff.mp hs).2 (mem_inter.mpr ⟨(G.mem_neighborFinset v_b s).mpr (hv ▸ hsv.symm), (mem_sdiff.mp hs).1⟩)
        obtain ⟨s_drop, hs_drop, hno_bad⟩ := hex_drop
        let S' := S.erase s_drop
        have hS'c : S'.card = 3 := by rw [card_erase_of_mem hs_drop, hScard]
        let D := insert w₁ S'
        have hD_card : D.card ≤ 4 := (card_insert_le _ _).trans (by omega)
        have hD_conn : (G.induce (D : Set V)).Connected :=
          connected_insert_star G w₁ S' fun s hs => hw₁_S s (erase_subset _ _ hs)
        let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
        have hUncov_0 : Uncov = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
          have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
          rcases hpart v with rfl | hvS | ⟨j, hvj⟩
          · exact hvno w₁ (mem_insert_self _ _) hw₁_z.symm
          · by_cases hvs : v = s_drop
            · exact hvno w₁ (mem_insert_self _ _) (hw₁_S v hvS)
            · exact hvnotD (mem_insert_of_mem (mem_erase.mpr ⟨hvs, hvS⟩))
          · by_cases hv_bad : v ∈ bad1
            · have hpos : 0 < (G.neighborFinset v ∩ S).card := by have := (hdegS_lb j v hvj).1; have := hbig j; omega
              obtain ⟨s, hs⟩ := card_pos.mp hpos
              have hsS := (mem_inter.mp hs).2
              have hsv := ((G.mem_neighborFinset v s).mp (mem_inter.mp hs).1).symm
              have hne : s ≠ s_drop := fun h => hno_bad v hv_bad (h ▸ hsv)
              exact hvno s (mem_insert_of_mem (mem_erase.mpr ⟨hne, hsS⟩)) hsv
            · have hge2 : 2 ≤ (G.neighborFinset v ∩ S).card := by
                by_contra hlt; exact hv_bad (mem_filter.mpr ⟨mem_univ v, j, hvj, by omega⟩)
              obtain ⟨s, hsS', hsv⟩ := hS_sub_cov S' (erase_subset _ _) v (by omega)
              exact hvno s (mem_insert_of_mem hsS') hsv
        have habs := cds_absorption G hConn D ⟨w₁, mem_insert_self _ _⟩ hD_conn
        have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by rw [hUncov_0, card_empty]; omega
        have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
        push_cast at h10r
        have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
        linarith
    · -- `c₁ = 0`: every fiber has size ≥ 2 (`5 ≤ Δ`), and at most 4 vertices in `fib` hit `z`!
      push Not at hex_1
      have hge2 : ∀ i : Fin 5, 2 ≤ (fib i).card := fun i => by have := hfib_pos i; have := hex_1 i; omega
      have hΔ5 : 5 ≤ Δ := by
        have hge10 : 10 ≤ ∑ i : Fin 5, (fib i).card := by
          calc 10 = ∑ _i : Fin 5, 2 := by rw [sum_const, card_univ, Fintype.card_fin]; norm_num
            _ ≤ _ := sum_le_sum fun i _ => hge2 i
        omega
      -- Look at fibers of size 2 (`I2`): since `5 + Δ ≤ 12`, `I2.card ≥ 3`, so `(I2.biUnion fib).card ≥ 6 > 4 ≥ deg(z)`!
      let I2 := Finset.univ.filter (fun i : Fin 5 => (fib i).card = 2)
      have hI2_ge3 : 3 ≤ I2.card := by
        by_contra hle2
        have hc : (Finset.univ \ I2).card ≥ 3 := by
          rw [card_sdiff, inter_eq_left.mpr (subset_univ _), card_univ, Fintype.card_fin]; omega
        have hge13 : 13 ≤ ∑ i : Fin 5, (fib i).card := by
          have hsp := sum_sdiff (subset_univ I2) (f := fun i => (fib i).card)
          have h1 : 2 * I2.card ≤ ∑ i ∈ I2, (fib i).card := by
            calc 2 * I2.card = ∑ _i ∈ I2, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
              _ ≤ _ := sum_le_sum fun i _ => hge2 i
          have h2 : 3 * (Finset.univ \ I2).card ≤ ∑ i ∈ Finset.univ \ I2, (fib i).card := by
            calc 3 * (Finset.univ \ I2).card = ∑ _i ∈ Finset.univ \ I2, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
              _ ≤ _ := sum_le_sum fun i hi => by
                  have hne2 : (fib i).card ≠ 2 := fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ i, h⟩)
                  have := hge2 i; omega
          have hpartition : I2.card + (Finset.univ \ I2).card = 5 := by
            rw [card_sdiff, inter_eq_left.mpr (subset_univ _), card_univ, Fintype.card_fin]
            omega
          rw [← hsp]
          omega
        omega
      have hex_w_nz : ∃ i₀ ∈ I2, ∃ w₁ ∈ fib i₀, ¬ G.Adj z w₁ := by
        by_contra hno_nz; push Not at hno_nz
        have hsub : I2.biUnion fib ⊆ G.neighborFinset z := fun w hw => by
          obtain ⟨i, hi, hwi⟩ := mem_biUnion.mp hw; exact (G.mem_neighborFinset z w).mpr (hno_nz i hi w hwi)
        have h1 := card_le_card hsub; rw [G.card_neighborFinset_eq_degree, card_biUnion (hfib_disj.subset (subset_univ _))] at h1
        have hge6 : 6 ≤ ∑ i ∈ I2, (fib i).card := by
          calc 6 ≤ 2 * I2.card := by omega
            _ = ∑ _i ∈ I2, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ _ := sum_le_sum fun i hi => by have := (mem_filter.mp hi).2; omega
        have h6le : 6 ≤ G.degree z := le_trans hge6 h1
        omega
      obtain ⟨i₀, hi₀I2, w₁, hw₁, hnz_w1⟩ := hex_w_nz
      have hw₁_S : ∀ s ∈ S, G.Adj w₁ s := hfull_of_S4 w₁ (by
        have hle := (hdegS_lb i₀ w₁ hw₁).2 hnz_w1
        have hcard := (mem_filter.mp hi₀I2).2
        have hu := card_le_card (inter_subset_right : G.neighborFinset w₁ ∩ S ⊆ S)
        rw [hScard] at hu
        omega)
      -- Since `G.Connected`, `z` has at least 1 neighbor `u`:
      obtain ⟨u, hu_z⟩ := card_pos.mp (by
        by_contra h0
        have hdeg0 : G.degree z = 0 := by
          rw [← G.card_neighborFinset_eq_degree]
          exact Nat.eq_zero_of_not_pos h0
        obtain ⟨s₀, hs₀S⟩ := card_pos.mp (by omega : 0 < S.card)
        have hwalk : G.Walk z s₀ := Classical.choice (hConn z s₀)
        cases hwalk with
        | nil => exact hzS hs₀S
        | @cons _ y _ hadj _ =>
          have : y ∈ G.neighborFinset z := (G.mem_neighborFinset z y).mpr hadj
          exact h0 (card_pos.mpr ⟨y, this⟩))
      have hzu : G.Adj z u := (G.mem_neighborFinset z u).mp hu_z
      rcases hpart u with rfl | huS | ⟨j₀, huj₀⟩
      · exact absurd hzu (G.irrefl)
      · -- `u ∈ S`: `D = insert w₁ S` (`|D| = 5 ≤ Δ`, `Uncov = ∅`)!
        let D := insert w₁ S
        have hD_card : D.card = 5 := by rw [card_insert_of_notMem (mem_filter.mp hw₁).2.1.2, hScard]
        have hD_conn : (G.induce (D : Set V)).Connected := connected_insert_star G w₁ S hw₁_S
        let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
        have hUncov_0 : Uncov = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
          have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
          rcases hpart v with rfl | hvS | ⟨j, hvj⟩
          · exact hvno u (mem_insert_of_mem huS) hzu.symm
          · exact hvnotD (mem_insert_of_mem hvS)
          · have hj4 : (fib j).card ≤ 4 := by have := hbig j; omega
            have hpos : 0 < (G.neighborFinset v ∩ S).card := by have := (hdegS_lb j v hvj).1; have hu := card_le_card (inter_subset_right : G.neighborFinset v ∩ S ⊆ S); omega
            obtain ⟨s, hs⟩ := card_pos.mp hpos
            exact hvno s (mem_insert_of_mem (mem_inter.mp hs).2) ((G.mem_neighborFinset v s).mp (mem_inter.mp hs).1).symm
        have habs := cds_absorption G hConn D ⟨w₁, mem_insert_self _ _⟩ hD_conn
        have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by rw [hUncov_0, card_empty]; omega
        have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
        push_cast at h10r
        have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
        linarith
      · -- `u ∈ fib j₀`:
        by_cases hΔ6 : 6 ≤ Δ
        · have hj0_4 : (fib j₀).card ≤ 4 := by have := hbig j₀; omega
          have hpos : 0 < (G.neighborFinset u ∩ S).card := by have := (hdegS_lb j₀ u huj₀).1; have hu := card_le_card (inter_subset_right : G.neighborFinset u ∩ S ⊆ S); omega
          obtain ⟨s₀, hs₀⟩ := card_pos.mp hpos
          have hs₀S := (mem_inter.mp hs₀).2
          have hus₀ : G.Adj u s₀ := (G.mem_neighborFinset u s₀).mp (mem_inter.mp hs₀).1
          let D := insert u (insert w₁ S)
          have hD_card : D.card ≤ 6 := (card_insert_le _ _).trans (Nat.succ_le_succ (by rw [card_insert_of_notMem (mem_filter.mp hw₁).2.1.2, hScard]))
          have hD_conn : (G.induce (D : Set V)).Connected :=
            connected_insert_of_adj G (insert w₁ S) (connected_insert_star G w₁ S hw₁_S) u s₀ (mem_insert_of_mem hs₀S) hus₀.symm
          let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
          have hUncov_0 : Uncov = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
            have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
            rcases hpart v with rfl | hvS | ⟨j, hvj⟩
            · exact hvno u (mem_insert_self _ _) hzu.symm
            · exact hvnotD (mem_insert_of_mem (mem_insert_of_mem hvS))
            · have hj4 : (fib j).card ≤ 4 := by have := hbig j; omega
              have hposv : 0 < (G.neighborFinset v ∩ S).card := by have := (hdegS_lb j v hvj).1; have hu := card_le_card (inter_subset_right : G.neighborFinset v ∩ S ⊆ S); omega
              obtain ⟨s, hs⟩ := card_pos.mp hposv
              exact hvno s (mem_insert_of_mem (mem_insert_of_mem (mem_inter.mp hs).2)) ((G.mem_neighborFinset v s).mp (mem_inter.mp hs).1).symm
          have habs := cds_absorption G hConn D ⟨w₁, mem_insert_of_mem (mem_insert_self _ _)⟩ hD_conn
          have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by rw [hUncov_0, card_empty]; omega
          have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
          push_cast at h10r
          have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
          linarith
        · -- `Δ = 5`: `(2, 2, 2, 2, 2)`, so every `(fib j).card = 2`, `(fib j₀).card = 2` ⇒ `|N(u) ∩ S| ≥ 3`!
          have hΔ5_eq : Δ = 5 := by omega
          have hall2 : ∀ j : Fin 5, (fib j).card = 2 := fun j => by
            have hsp := add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ j)
            have hc4 : (Finset.univ.erase j).card = 4 := by rw [card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]
            have hge8 : 8 ≤ ∑ t ∈ Finset.univ.erase j, (fib t).card := by
              calc 8 = ∑ _t ∈ Finset.univ.erase j, 2 := by rw [sum_const, hc4, smul_eq_mul]
                _ ≤ _ := sum_le_sum fun t _ => hge2 t
            have := hge2 j; omega
          have huS3 : 3 ≤ (G.neighborFinset u ∩ S).card := by have := (hdegS_lb j₀ u huj₀).1; rw [hall2 j₀] at this; omega
          obtain ⟨S', hS'sub, hS'c⟩ := Finset.exists_subset_card_eq huS3
          let D := insert u (insert w₁ S')
          have hD_card : D.card ≤ 5 := (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by omega)))
          have hD_conn : (G.induce (D : Set V)).Connected := by
            obtain ⟨s₀, hs₀⟩ := card_pos.mp (by omega : 0 < S'.card)
            have hs₀S := (mem_inter.mp (hS'sub hs₀)).2
            have hus₀ := (G.mem_neighborFinset u s₀).mp (mem_inter.mp (hS'sub hs₀)).1
            exact connected_insert_of_adj G (insert w₁ S')
              (connected_insert_star G w₁ S' fun s hs => hw₁_S s (mem_inter.mp (hS'sub hs)).2)
              u s₀ (mem_insert_of_mem hs₀) hus₀.symm
          let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
          have hUncov_0 : Uncov = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
            have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
            rcases hpart v with rfl | hvS | ⟨j, hvj⟩
            · exact hvno u (mem_insert_self _ _) hzu.symm
            · by_cases hvS' : v ∈ S'
              · exact hvnotD (mem_insert_of_mem (mem_insert_of_mem hvS'))
              · exact hvno w₁ (mem_insert_of_mem (mem_insert_self _ _)) (hw₁_S v hvS)
            · have hvS3 : 3 ≤ (G.neighborFinset v ∩ S).card := by have := (hdegS_lb j v hvj).1; rw [hall2 j] at this; omega
              obtain ⟨s, hsS', hsv⟩ := hS_sub_cov S' (hS'sub.trans inter_subset_right) v (by omega)
              exact hvno s (mem_insert_of_mem (mem_insert_of_mem hsS')) hsv
          have habs := cds_absorption G hConn D ⟨w₁, mem_insert_of_mem (mem_insert_self _ _)⟩ hD_conn
          have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by rw [hUncov_0, card_empty]; omega
          have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
          push_cast at h10r
          have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
          linarith
/-! `hex_D5` witness extracted from `delZ_k5_s5_14to17` (¬hex_2 / ¬hzw_ex / hex_vz / hvz_S / hdeg_F branch) to keep the elaborator under the heartbeat budget. -/
private def k5_fib (z : V) (S : Finset V) (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 6) (i : Fin 6) : Finset V :=
  Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = i)

private lemma hex_D5_s5_witness (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (S : Finset V) (w₁ s₀ v_z v' : V)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 6)
    (i_big : Fin 6)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v)
    (hw₁_S : ∀ s ∈ S, G.Adj w₁ s)
    (hs₀S : s₀ ∈ S)
    (hvzs₀ : G.Adj v_z s₀)
    (hzv_z : G.Adj z v_z)
    (hv_zF : v_z ∈ k5_fib z S f i_big)
    (hv'F : v' ∈ k5_fib z S f i_big)
    (hv'er : v' ∈ (k5_fib z S f i_big).erase v_z)
    (hnv'_vz : ¬ G.Adj v_z v')
    (hfib_le : (k5_fib z S f i_big).card ≤ 6) :
    ∃ D : Finset V, D.card ≤ 5 ∧ (G.induce (D : Set V)).Connected ∧ w₁ ∈ D ∧
      (z ∈ D ∨ G.Adj v_z z) ∧ (∃ s ∈ S, s ∈ D) ∧ v_z ∈ D ∧ v' ∈ D := by
  let fib : Fin 6 → Finset V := k5_fib z S f
  have hv_zF' : v_z ∈ fib i_big := by simpa [fib] using hv_zF
  have hv'F' : v' ∈ fib i_big := by simpa [fib] using hv'F
  have hv'er' : v' ∈ (fib i_big).erase v_z := by simpa [fib] using hv'er
  have hfib_le' : (fib i_big).card ≤ 6 := by simpa [fib] using hfib_le
  by_cases hv'S : (G.neighborFinset v' ∩ S).Nonempty
  · obtain ⟨s₁, hs₁⟩ := hv'S
    have hs₁S := (mem_inter.mp hs₁).2
    have hv's₁ := (G.mem_neighborFinset v' s₁).mp (mem_inter.mp hs₁).1
    refine ⟨{w₁, s₀, s₁, v', v_z}, ?_, ?_, mem_insert_self _ _, Or.inr hzv_z.symm,
      ⟨s₀, hs₀S, mem_insert_of_mem (mem_insert_self _ _)⟩,
      mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))),
      mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))⟩
    · have := card_insert_le w₁ {s₀, s₁, v', v_z}; have := card_insert_le s₀ {s₁, v', v_z}
      have := card_insert_le s₁ {v', v_z}; have := card_insert_le v' ({v_z} : Finset V); rw [card_singleton] at *; omega
    · have h1 : (G.induce (({s₁, w₁, s₀} : Finset V) : Set V)).Connected :=
        connected_insert_of_adj G ({w₁, s₀} : Finset V)
          (isConnectedSet_to_induce_s5 G (isConnectedSet_pair_s5 G (hw₁_S s₀ hs₀S)))
          s₁ w₁ (mem_insert_self w₁ ({s₀} : Finset V)) (hw₁_S s₁ hs₁S)
      have h2 : (G.induce (({s₁, w₁, s₀, v'} : Finset V) : Set V)).Connected := by
        have h2' := connected_insert_of_adj G ({s₁, w₁, s₀} : Finset V) h1 v' s₁
          (mem_insert_self s₁ ({w₁, s₀} : Finset V)) hv's₁.symm
        have heq2 : ({v', s₁, w₁, s₀} : Finset V) = ({s₁, w₁, s₀, v'} : Finset V) := by
          ext x; simp; tauto
        rw [← heq2]; exact h2'
      have heq : ({w₁, s₀, s₁, v', v_z} : Finset V) = insert v_z ({s₁, w₁, s₀, v'} : Finset V) := by
        ext x; simp; tauto
      rw [heq]
      exact connected_insert_of_adj G ({s₁, w₁, s₀, v'} : Finset V) h2 v_z s₀
        (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) hvzs₀.symm
  · have hv'z : G.Adj z v' := by
      by_contra hnz
      obtain ⟨⟨hv'z', hv'nS⟩, hfv'⟩ := (mem_filter.mp hv'F').2
      have hsub : G.neighborFinset v' ⊆ ((fib i_big).erase v_z).erase v' := fun x hx => by
        have hvx := (G.mem_neighborFinset v' x).mp hx
        by_cases hxz : x = z; exact absurd (hxz ▸ hvx.symm) hnz
        by_cases hxS : x ∈ S; exact absurd (mem_inter.mpr ⟨hx, hxS⟩) (fun h => hv'S ⟨x, h⟩)
        have hxvz : x ≠ v_z := fun h => hnv'_vz (h ▸ hvx).symm
        exact mem_erase.mpr ⟨hvx.ne.symm, mem_erase.mpr ⟨hxvz,
          mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨v', hv'z', hv'nS⟩ ⟨x, hxz, hxS⟩ hvx).symm.trans hfv'⟩⟩⟩
      have h1 := card_le_card hsub; rw [card_erase_of_mem (mem_erase.mpr ⟨(mem_erase.mp hv'er').1, hv'F'⟩), card_erase_of_mem hv_zF'] at h1
      have hdeg := hrest v' hv'z'; rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
    refine ⟨{w₁, s₀, v_z, z, v'}, ?_, ?_, mem_insert_self _ _, Or.inl (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))),
      ⟨s₀, hs₀S, mem_insert_of_mem (mem_insert_self _ _)⟩,
      mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)),
      mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))⟩
    · have := card_insert_le w₁ {s₀, v_z, z, v'}; have := card_insert_le s₀ {v_z, z, v'}
      have := card_insert_le v_z {z, v'}; have := card_insert_le z ({v'} : Finset V); rw [card_singleton] at *; omega
    · have h1 : (G.induce (({v_z, w₁, s₀} : Finset V) : Set V)).Connected :=
        connected_insert_of_adj G ({w₁, s₀} : Finset V)
          (isConnectedSet_to_induce_s5 G (isConnectedSet_pair_s5 G (hw₁_S s₀ hs₀S)))
          v_z s₀ (mem_insert_of_mem (mem_singleton_self _)) hvzs₀.symm
      have h2 : (G.induce (({v_z, w₁, s₀, z} : Finset V) : Set V)).Connected := by
        have h2' := connected_insert_of_adj G ({v_z, w₁, s₀} : Finset V) h1 z v_z
          (mem_insert_self v_z ({w₁, s₀} : Finset V)) hzv_z.symm
        have heq2 : ({z, v_z, w₁, s₀} : Finset V) = ({v_z, w₁, s₀, z} : Finset V) := by
          ext x; simp; tauto
        rw [← heq2]; exact h2'
      have heq : ({w₁, s₀, v_z, z, v'} : Finset V) = insert v' ({v_z, w₁, s₀, z} : Finset V) := by
        ext x; simp; tauto
      rw [heq]
      exact connected_insert_of_adj G ({v_z, w₁, s₀, z} : Finset V) h2 v' z
        (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))) hv'z

/-! ## Section 4: `k = 5` (`S.card = 5`, `4 ≤ Δ ≤ 7`) -/

/-- Socket A: remaining goal at `R38_S5_work.lean:4230` — the `Δ = 7` branch of `hsing_S'` in the `w ~ z` singleton case (context of the local proof state made explicit). -/
def S5_k5_sock_d7 (G : SimpleGraph V) [DecidableRel G.Adj] (hConn : G.Connected) (z : V) (Δ : ℕ) (hΔ4 : 4 ≤ Δ) (hΔ7 : Δ ≤ 7) (hn : Fintype.card V = 10 + Δ) (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v) (hdz : G.degree z < 5) (hLs : Ls G < 10) (S : Finset V) (hzS : z ∉ S) (hScard : S.card = 5) (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 6) (hf : Function.Surjective f) (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    Prop :=
  ∀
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
    (hex_i1 : ∃ i₁, (fib i₁).card = 1)
    (i_big : Fin 6)
    (hfib_big : 5 ≤ (fib i_big).card)
    (hΔ67 : 6 ≤ Δ)
    (S1 : Finset (Fin 6))
    (hS1_ge4 : 4 ≤ S1.card)
    (hoth_le2 : ∀ (j : Fin 6), j ≠ i_big → (fib j).card ≤ 2)
    (hex_2 : ∀ (j₂ : Fin 6), j₂ ≠ i_big → (fib j₂).card ≠ 2)
    (hall1 : ∀ (j : Fin 6), j ≠ i_big → (fib j).card = 1)
    (hfib_eq : (fib i_big).card = Δ - 1)
    (j : Fin 6)
    (hj : j ≠ i_big)
    (w : V)
    (hw : w ∈ fib j)
    (s : V)
    (hs : s ∈ S)
    (hwz : w ≠ z)
    (hwS : w ∉ S)
    (hfw : ∃ hw0 : w ≠ z ∧ w ∉ S, f ⟨w, hw0⟩ = j)
    (hj1 : (fib j).card = 1)
    (hwz_adj : G.Adj z w)
    (hfib_j_eq : fib j = {w})
    (hNw_sub : G.neighborFinset w ⊆ insert z S)
    (hNw_eq : G.neighborFinset w = insert z (G.neighborFinset w ∩ S))
    (hz_nint : z ∉ G.neighborFinset w ∩ S)
    (hcard_int : (G.neighborFinset w ∩ S).card = G.degree w - 1)
    (hdegw : 5 ≤ G.degree w)
    (hS_int_bounds : 4 ≤ (G.neighborFinset w ∩ S).card ∧ (G.neighborFinset w ∩ S).card ≤ 5)
    (hne5 : ¬(G.neighborFinset w ∩ S).card = 5)
    (hS_int4 : (G.neighborFinset w ∩ S).card = 4)
    (hsdiff : 0 < (S \ (G.neighborFinset w ∩ S)).card)
    (s_star : V)
    (hs_star : s_star ∈ S \ (G.neighborFinset w ∩ S))
    (hs_starS : s_star ∈ S)
    (hs_star_nw : s_star ∉ G.neighborFinset w)
    (U : Finset V)
    (hU_card : U.card = 4)
    (hNw_int_eq : G.neighborFinset w ∩ S = U)
    (hNw_eq2 : G.neighborFinset w = insert z U)
    (hwU : ∀ u ∈ U, G.Adj w u)
    (hwz_adj' : G.Adj w z)
    (hS_fib_disj : Disjoint S (fib i_big))
    (close_cds : ∀ (D : Finset V), D.Nonempty → D.card ≤ Δ → (induce (↑D) G).Connected → (∀ (v : V), v ∈ D ∨ ∃ d ∈ D, G.Adj d v) → False)
    (A : Finset V)
    (hzA : z ∈ A)
    (hwA : w ∈ A)
    (hU_sub_A : U ⊆ A)
    (hA_conn : (induce (↑A) G).Connected)
    (hΔ7eq : Δ = 7)
  , False

/-- Socket B: remaining goal at `R38_S5_work.lean:5225` — `Δ = 6`, transversal `{r₁, r₂}` misses `v` (case (b)); intended `D = {w, z, v} ∪ (U.erase a)`. -/
def S5_k5_sock_d6b (G : SimpleGraph V) [DecidableRel G.Adj] (hConn : G.Connected) (z : V) (Δ : ℕ) (hΔ4 : 4 ≤ Δ) (hΔ7 : Δ ≤ 7) (hn : Fintype.card V = 10 + Δ) (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v) (hdz : G.degree z < 5) (hLs : Ls G < 10) (S : Finset V) (hzS : z ∉ S) (hScard : S.card = 5) (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 6) (hf : Function.Surjective f) (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    Prop :=
  ∀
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
    (hex_i1 : ∃ i₁, (fib i₁).card = 1)
    (i_big : Fin 6)
    (hfib_big : 5 ≤ (fib i_big).card)
    (hΔ67 : 6 ≤ Δ)
    (S1 : Finset (Fin 6))
    (hS1_ge4 : 4 ≤ S1.card)
    (hoth_le2 : ∀ (j : Fin 6), j ≠ i_big → (fib j).card ≤ 2)
    (hex_2 : ∀ (j₂ : Fin 6), j₂ ≠ i_big → (fib j₂).card ≠ 2)
    (hall1 : ∀ (j : Fin 6), j ≠ i_big → (fib j).card = 1)
    (hfib_eq : (fib i_big).card = Δ - 1)
    (j : Fin 6)
    (hj : j ≠ i_big)
    (w : V)
    (hw : w ∈ fib j)
    (s : V)
    (hs : s ∈ S)
    (hwz : w ≠ z)
    (hwS : w ∉ S)
    (hfw : ∃ hw0 : w ≠ z ∧ w ∉ S, f ⟨w, hw0⟩ = j)
    (hj1 : (fib j).card = 1)
    (hwz_adj : G.Adj z w)
    (hfib_j_eq : fib j = {w})
    (hNw_sub : G.neighborFinset w ⊆ insert z S)
    (hNw_eq : G.neighborFinset w = insert z (G.neighborFinset w ∩ S))
    (hz_nint : z ∉ G.neighborFinset w ∩ S)
    (hcard_int : (G.neighborFinset w ∩ S).card = G.degree w - 1)
    (hdegw : 5 ≤ G.degree w)
    (hS_int_bounds : 4 ≤ (G.neighborFinset w ∩ S).card ∧ (G.neighborFinset w ∩ S).card ≤ 5)
    (hne5 : ¬(G.neighborFinset w ∩ S).card = 5)
    (hS_int4 : (G.neighborFinset w ∩ S).card = 4)
    (hsdiff : 0 < (S \ (G.neighborFinset w ∩ S)).card)
    (s_star : V)
    (hs_star : s_star ∈ S \ (G.neighborFinset w ∩ S))
    (hs_starS : s_star ∈ S)
    (U : Finset V)
    (hU_card : U.card = 4)
    (hNw_int_eq : G.neighborFinset w ∩ S = U)
    (hNw_eq2 : G.neighborFinset w = insert z U)
    (hwU : ∀ u ∈ U, G.Adj w u)
    (hwz_adj' : G.Adj w z)
    (hS_fib_disj : Disjoint S (fib i_big))
    (close_cds : ∀ (D : Finset V), D.Nonempty → D.card ≤ Δ → (induce (↑D) G).Connected → (∀ (v : V), v ∈ D ∨ ∃ d ∈ D, G.Adj d v) → False)
    (A : Finset V)
    (hzA : z ∈ A)
    (hwA : w ∈ A)
    (hU_sub_A : U ⊆ A)
    (hA_conn : (induce (↑A) G).Connected)
    (hΔ7ne : ¬Δ = 7)
    (hfib6 : Δ = 6)
    (hfib5 : (fib i_big).card = 5)
    (hS_eq : S = insert s_star U)
    (hU_sub_S : U ⊆ S)
    (hfib_hit : ∀ u ∈ fib i_big, (∃ t ∈ S, G.Adj u t) ∨ G.Adj z u ∧ ∀ u' ∈ fib i_big, u' ≠ u → G.Adj u u')
    (hsing_U3 : ∀ {i : Fin 6}, i ≠ i_big → ∀ v ∈ fib i, 3 ≤ (G.neighborFinset v ∩ U).card)
    (hsing_U_drop1 : ∀ {i : Fin 6}, i ≠ i_big → ∀ v ∈ fib i, ∀ s' ∈ U, 0 < (G.neighborFinset v ∩ U.erase s').card)
    (hsing_U_drop2 : ∀ {i : Fin 6}, i ≠ i_big → ∀ v ∈ fib i, ∀ s' ∈ U, ∀ s'' ∈ U, s' ≠ s'' → 0 < (G.neighborFinset v ∩ (U.erase s').erase s'').card)
    (hstar_A : ¬∃ a ∈ A, G.Adj s_star a)
    (hs_star_nz : ¬G.Adj s_star z)
    (hs_star_nw : ¬G.Adj s_star w)
    (hs_star_nU : ∀ u ∈ U, ¬G.Adj s_star u)
    (v : V)
    (hsv : G.Adj s_star v)
    (hv_nbig : v ∉ fib i_big)
    (jv : Fin 6)
    (hvjv : v ∈ fib jv)
    (hjv_ne : jv ≠ i_big)
    (hvs : G.Adj v s_star)
    (hv_U_ge2 : 2 ≤ (G.neighborFinset v ∩ U).card)
    (hNvU_pos : 0 < (G.neighborFinset v ∩ U).card)
    (s₁ : V)
    (hs₁ : s₁ ∈ G.neighborFinset v ∩ U)
    (hs₁U : s₁ ∈ U)
    (hvs₁ : G.Adj v s₁)
    (hNvU_er : 0 < ((G.neighborFinset v ∩ U).erase s₁).card)
    (s₂ : V)
    (hs₂ : s₂ ∈ (G.neighborFinset v ∩ U).erase s₁)
    (hs₂U : s₂ ∈ U)
    (hvs₂ : G.Adj v s₂)
    (hs₁s₂ : s₁ ≠ s₂)
    (hsing_U2 : ∀ {i : Fin 6}, i ≠ i_big → ∀ u ∈ fib i, 0 < (G.neighborFinset u ∩ {s₁, s₂}).card)
    (hw12 : ∀ t ∈ ({s₁, s₂} : Finset V), G.Adj w t)
    (hB : ∀ b ∈ fib i_big, ¬G.Adj z b → ∃ s' ∈ U, G.Adj b s')
    (hZ : ∀ zz ∈ fib i_big, ∃ t ∈ S, G.Adj zz t)
    (hsing_Uset2 : ∀ (a b : V), a ∈ U → b ∈ U → a ≠ b → ∀ {i : Fin 6}, i ≠ i_big → ∀ u ∈ fib i, 0 < (G.neighborFinset u ∩ {a, b}).card)
    (huniv : ∀ u₀ ∈ fib i_big, (∀ u ∈ fib i_big, u ≠ u₀ → G.Adj u₀ u) → ∀ s ∈ S, ¬G.Adj u₀ s)
    (hF_ge2 : ∀ u ∈ fib i_big, ¬G.Adj z u → ¬G.Adj u s_star → 0 < (G.neighborFinset u ∩ U).card → 2 ≤ (G.neighborFinset u ∩ U).card)
    (r₁ : V)
    (hr₁U : r₁ ∈ U)
    (r₂ : V)
    (hr₂U : r₂ ∈ U)
    (hr₁r₂ : r₁ ≠ r₂)
    (htr : ∀ u ∈ fib i_big, ¬G.Adj z u ∧ ¬G.Adj u s_star ∧ 0 < (G.neighborFinset u ∩ U).card → G.Adj u r₁ ∨ G.Adj u r₂)
    (hvr : ¬(G.Adj v r₁ ∨ G.Adj v r₂))
  , False

/-- Socket C: remaining goal at `R38_S5_work.lean:5333` — the `¬hzw_ex` branch (`∀ j ≠ i_big, ∀ w ∈ fib j, ¬ G.Adj z w`) of the `hex_w1` step. -/
def S5_k5_sock_nosz (G : SimpleGraph V) [DecidableRel G.Adj] (hConn : G.Connected) (z : V) (Δ : ℕ) (hΔ4 : 4 ≤ Δ) (hΔ7 : Δ ≤ 7) (hn : Fintype.card V = 10 + Δ) (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v) (hdz : G.degree z < 5) (hLs : Ls G < 10) (S : Finset V) (hzS : z ∉ S) (hScard : S.card = 5) (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 6) (hf : Function.Surjective f) (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    Prop :=
  ∀
    (hΔ7 : Δ ≤ 7)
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
    (hex_i1 : ∃ i₁, (fib i₁).card = 1)
    (i_big : Fin 6)
    (hfib_big : 5 ≤ (fib i_big).card)
    (hΔ67 : 6 ≤ Δ)
    (S1 : Finset (Fin 6))
    (hS1_ge4 : 4 ≤ S1.card)
    (hoth_le2 : ∀ (j : Fin 6), j ≠ i_big → (fib j).card ≤ 2)
    (hex_2 : ∀ (j₂ : Fin 6), j₂ ≠ i_big → (fib j₂).card ≠ 2)
    (hall1 : ∀ (j : Fin 6), j ≠ i_big → (fib j).card = 1)
    (hfib_eq : (fib i_big).card = Δ - 1)
    (hsing_S' : ∀ (j : Fin 6), j ≠ i_big → ∀ w ∈ fib j, ∀ s ∈ S, G.Adj w s)
    (j₁ : Fin 6)
    (hj₁_ne : j₁ ≠ i_big)
    (w₁ : V)
    (hw₁ : w₁ ∈ fib j₁)
    (hw₁_S : ∀ s ∈ S, G.Adj w₁ s)
    (hw₁_z_if : (∃ j, j ≠ i_big ∧ ∃ w ∈ fib j, G.Adj z w) → G.Adj z w₁)
    (hzw_ex : ¬∃ j, j ≠ i_big ∧ ∃ w ∈ fib j, G.Adj z w)
  , False

/-- Socket D: remaining goal at `R38_S5_work.lean:5969` — the `¬hex_big` branch (every fiber has card ≤ 4). -/
def S5_k5_sock_nobig (G : SimpleGraph V) [DecidableRel G.Adj] (hConn : G.Connected) (z : V) (Δ : ℕ) (hΔ4 : 4 ≤ Δ) (hΔ7 : Δ ≤ 7) (hn : Fintype.card V = 10 + Δ) (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v) (hdz : G.degree z < 5) (hLs : Ls G < 10) (S : Finset V) (hzS : z ∉ S) (hScard : S.card = 5) (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 6) (hf : Function.Surjective f) (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    Prop :=
  ∀
    (hΔ7 : Δ ≤ 7)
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
  , False

theorem delZ_k5_s5_14to17_of_sockets (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {Δ : ℕ} (hΔ4 : 4 ≤ Δ) (hΔ7 : Δ ≤ 7)
    (hn : Fintype.card V = 10 + Δ)
    (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v)
    (hdz : G.degree z < 5) (hLs : Ls G < 10)
    (S : Finset V) (hzS : z ∉ S) (hScard : S.card = 5)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 6)
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (sock_d7 : S5_k5_sock_d7 G hConn z Δ hΔ4 hΔ7 hn hrest hdz hLs S hzS hScard f hf hno)
    (sock_d6b : S5_k5_sock_d6b G hConn z Δ hΔ4 hΔ7 hn hrest hdz hLs S hzS hScard f hf hno)
    (sock_nosz : S5_k5_sock_nosz G hConn z Δ hΔ4 hΔ7 hn hrest hdz hLs S hzS hScard f hf hno)
    (sock_nobig : S5_k5_sock_nobig G hConn z Δ hΔ4 hΔ7 hn hrest hdz hLs S hzS hScard f hf hno) :
    False := by
  classical
  let fib : Fin 6 → Finset V := fun i =>
    Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = i)
  have hfib_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 6)) fib := fun i _ j _ hij =>
    Finset.disjoint_left.mpr fun w h1 h2 => by
      obtain ⟨_, e1⟩ := (mem_filter.mp h1).2; obtain ⟨_, e2⟩ := (mem_filter.mp h2).2
      exact hij (e1.symm.trans e2)
  have hunion_eq : (Finset.univ.biUnion fib) ∪ insert z S = Finset.univ := by
    ext w; simp only [mem_union, mem_biUnion, mem_univ, true_and, mem_insert, iff_true]
    by_cases hwz : w = z; exact Or.inr (Or.inl hwz)
    by_cases hwS : w ∈ S; exact Or.inr (Or.inr hwS)
    exact Or.inl ⟨f ⟨w, hwz, hwS⟩, mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩, rfl⟩⟩
  have hdisj_zS : Disjoint (Finset.univ.biUnion fib) (insert z S) := Finset.disjoint_left.mpr fun w hw1 hw2 => by
    obtain ⟨_, _, hw1⟩ := mem_biUnion.mp hw1
    obtain ⟨⟨hwz, hwS⟩, _⟩ := (mem_filter.mp hw1).2
    rcases mem_insert.mp hw2 with rfl | hwS'; exact hwz rfl; exact hwS hwS'
  have hsum_fib : ∑ i : Fin 6, (fib i).card = 4 + Δ := by
    have h := congrArg Finset.card hunion_eq
    rw [card_union_of_disjoint hdisj_zS, card_biUnion hfib_disj, card_insert_of_notMem hzS, card_univ] at h; omega
  have hpart : ∀ v : V, v = z ∨ v ∈ S ∨ ∃ i : Fin 6, v ∈ fib i := fun v => by
    by_cases hvz : v = z; exact Or.inl hvz
    by_cases hvS : v ∈ S; exact Or.inr (Or.inl hvS)
    exact Or.inr (Or.inr ⟨f ⟨v, hvz, hvS⟩, mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvS⟩, rfl⟩⟩)
  have hfib_pos : ∀ i : Fin 6, 1 ≤ (fib i).card := fun i => by
    obtain ⟨⟨w, hwz, hwS⟩, hfw⟩ := hf i
    exact card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩, hfw⟩⟩
  have hdegS_lb : ∀ i : Fin 6, ∀ v ∈ fib i,
      5 - (fib i).card ≤ (G.neighborFinset v ∩ S).card ∧
      (¬ G.Adj z v → 6 - (fib i).card ≤ (G.neighborFinset v ∩ S).card) := fun i v hv => by
    obtain ⟨⟨hvz, hvS⟩, hfv⟩ := (mem_filter.mp hv).2
    have hfi : 1 ≤ (fib i).card := hfib_pos i
    have hdeg := hrest v hvz; rw [← G.card_neighborFinset_eq_degree] at hdeg
    have hdeg_card : (G.neighborFinset v).card = G.degree v := G.card_neighborFinset_eq_degree v
    have hsub1 : G.neighborFinset v ⊆ insert z ((fib i).erase v) ∪ (G.neighborFinset v ∩ S) := fun x hx => by
      have hadj := (G.mem_neighborFinset v x).mp hx
      by_cases hxz : x = z; exact mem_union_left _ (hxz ▸ mem_insert_self _ _)
      by_cases hxS : x ∈ S; exact mem_union_right _ (mem_inter.mpr ⟨hx, hxS⟩)
      exact mem_union_left _ (mem_insert_of_mem (mem_erase.mpr ⟨hadj.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
        (hno ⟨v, hvz, hvS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfv⟩⟩))
    have h1 : G.degree v ≤ (fib i).card + (G.neighborFinset v ∩ S).card := by
      rw [← G.card_neighborFinset_eq_degree]
      have hc := card_le_card hsub1
      have hcu := card_union_le (insert z ((fib i).erase v)) (G.neighborFinset v ∩ S)
      have hci := card_insert_le z ((fib i).erase v)
      rw [card_erase_of_mem hv] at hci
      omega
    refine ⟨by omega, fun hnz => ?_⟩
    have hsub2 : G.neighborFinset v ⊆ (fib i).erase v ∪ (G.neighborFinset v ∩ S) := fun x hx => by
      have hadj := (G.mem_neighborFinset v x).mp hx
      by_cases hxz : x = z; exact absurd (hxz ▸ hadj.symm) hnz
      by_cases hxS : x ∈ S; exact mem_union_right _ (mem_inter.mpr ⟨hx, hxS⟩)
      exact mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
        (hno ⟨v, hvz, hvS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfv⟩⟩)
    have h2 : G.degree v ≤ (fib i).card - 1 + (G.neighborFinset v ∩ S).card := by
      rw [← G.card_neighborFinset_eq_degree]
      have hc := card_le_card hsub2
      have hcu := card_union_le ((fib i).erase v) (G.neighborFinset v ∩ S)
      rw [card_erase_of_mem hv] at hcu
      omega
    omega
  have hfull_of_S5 : ∀ v : V, (G.neighborFinset v ∩ S).card = 5 → ∀ s ∈ S, G.Adj v s := fun v h5 s hs => by
    have heq : G.neighborFinset v ∩ S = S := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact (G.mem_neighborFinset v s).mp (mem_inter.mp (heq ▸ hs)).1
  have hS_sub_cov : ∀ (S' : Finset V), S' ⊆ S → ∀ v : V, 6 ≤ S'.card + (G.neighborFinset v ∩ S).card →
      ∃ s ∈ S', G.Adj s v := fun S' hS' v hge => by
    by_contra hno'
    have hsub : G.neighborFinset v ∩ S ⊆ S \ S' := fun s hs =>
      mem_sdiff.mpr ⟨(mem_inter.mp hs).2, fun h => hno' ⟨s, h, ((G.mem_neighborFinset v s).mp (mem_inter.mp hs).1).symm⟩⟩
    have hS'le : S'.card ≤ S.card := card_le_card hS'
    have h1 := card_le_card hsub; rw [card_sdiff_of_subset hS'] at h1; omega
  have hex_i1 : ∃ i₁ : Fin 6, (fib i₁).card = 1 := by
    by_contra hno1; push Not at hno1
    have hge12 : 12 ≤ ∑ i : Fin 6, (fib i).card := by
      calc 12 = ∑ _i : Fin 6, 2 := by rw [sum_const, card_univ, Fintype.card_fin]; norm_num
        _ ≤ _ := sum_le_sum fun i _ => by have := hfib_pos i; have := hno1 i; omega
    omega
  by_cases hex_big : ∃ i_big : Fin 6, 5 ≤ (fib i_big).card
  · obtain ⟨i_big, hfib_big⟩ := hex_big
    have hΔ67 : 6 ≤ Δ := by
      have hsp := add_sum_erase Finset.univ (fun j => (fib j).card) (mem_univ i_big)
      have hge5 : 5 ≤ ∑ j ∈ Finset.univ.erase i_big, (fib j).card := by
        calc 5 = ∑ _j ∈ Finset.univ.erase i_big, 1 := by
              rw [sum_const, card_erase_of_mem (mem_univ i_big), card_univ, Fintype.card_fin]; norm_num
          _ ≤ _ := sum_le_sum fun j _ => hfib_pos j
      omega
    let S1 := (Finset.univ.erase i_big).filter (fun j => (fib j).card = 1)
    have hS1_ge4 : 4 ≤ S1.card := by
      by_contra hle3
      have hc : ((Finset.univ.erase i_big) \ S1).card ≥ 2 := by
        rw [card_sdiff, inter_eq_left.mpr (by simpa [S1] using filter_subset (fun j => (fib j).card = 1) (Finset.univ.erase i_big)), card_erase_of_mem (mem_univ i_big), card_univ, Fintype.card_fin]
        omega
      have hsp := add_sum_erase Finset.univ (fun j => (fib j).card) (mem_univ i_big)
      have hsp' : (∑ j ∈ Finset.univ.erase i_big, (fib j).card) =
          (∑ j ∈ (Finset.univ.erase i_big) \ S1, (fib j).card) + (∑ j ∈ S1, (fib j).card) := by
        simpa [S1] using (sum_sdiff (filter_subset (fun j => (fib j).card = 1) (Finset.univ.erase i_big)) (f := fun j => (fib j).card)).symm
      have h1 : S1.card ≤ ∑ j ∈ S1, (fib j).card := by
        calc S1.card = ∑ _j ∈ S1, 1 := by rw [sum_const, smul_eq_mul, mul_one]
          _ ≤ _ := sum_le_sum fun j _ => hfib_pos j
      have h2 : 2 * ((Finset.univ.erase i_big) \ S1).card ≤ ∑ j ∈ (Finset.univ.erase i_big) \ S1, (fib j).card := by
        calc 2 * ((Finset.univ.erase i_big) \ S1).card = ∑ _j ∈ (Finset.univ.erase i_big) \ S1, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ _ := sum_le_sum fun j hj => by
              have hne : (fib j).card ≠ 1 := fun h => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨(mem_sdiff.mp hj).1, h⟩)
              have := hfib_pos j; omega
      have hpartition : S1.card + ((Finset.univ.erase i_big) \ S1).card = 5 := by
        rw [card_sdiff, inter_eq_left.mpr (by simpa [S1] using filter_subset (fun j => (fib j).card = 1) (Finset.univ.erase i_big)), card_erase_of_mem (mem_univ i_big), card_univ, Fintype.card_fin]
        omega
      omega
    have hoth_le2 : ∀ j ≠ i_big, (fib j).card ≤ 2 := fun j hj => by
      have hj_er : j ∈ Finset.univ.erase i_big := mem_erase.mpr ⟨hj, mem_univ j⟩
      have hsp := add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i_big)
      have hsp2 := add_sum_erase (Finset.univ.erase i_big) (fun t => (fib t).card) hj_er
      have hge4 : 4 ≤ ∑ t ∈ (Finset.univ.erase i_big).erase j, (fib t).card := by
        calc 4 = ∑ _t ∈ (Finset.univ.erase i_big).erase j, 1 := by
              rw [sum_const, card_erase_of_mem hj_er, card_erase_of_mem (mem_univ i_big), card_univ, Fintype.card_fin]; norm_num
          _ ≤ _ := sum_le_sum fun t _ => hfib_pos t
      omega
    by_cases hex_2 : ∃ j₂ : Fin 6, j₂ ≠ i_big ∧ (fib j₂).card = 2
    · obtain ⟨j₂, hj₂_ne, hj₂_2⟩ := hex_2
      have hΔ7_eq : Δ = 7 := by
        have hsp := add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i_big)
        have hj₂_er : j₂ ∈ Finset.univ.erase i_big := mem_erase.mpr ⟨hj₂_ne, mem_univ _⟩
        have hsp2 := add_sum_erase (Finset.univ.erase i_big) (fun t => (fib t).card) hj₂_er
        have hge4 : 4 ≤ ∑ t ∈ (Finset.univ.erase i_big).erase j₂, (fib t).card := by
          calc 4 = ∑ _t ∈ (Finset.univ.erase i_big).erase j₂, 1 := by
                rw [sum_const, card_erase_of_mem hj₂_er, card_erase_of_mem (mem_univ i_big), card_univ, Fintype.card_fin]; norm_num
            _ ≤ _ := sum_le_sum fun t _ => hfib_pos t
        omega
      have hfib5 : (fib i_big).card = 5 := by
        have hsp := add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i_big)
        have hj₂_er : j₂ ∈ Finset.univ.erase i_big := mem_erase.mpr ⟨hj₂_ne, mem_univ _⟩
        have hsp2 := add_sum_erase (Finset.univ.erase i_big) (fun t => (fib t).card) hj₂_er
        have hge4 : 4 ≤ ∑ t ∈ (Finset.univ.erase i_big).erase j₂, (fib t).card := by
          calc 4 = ∑ _t ∈ (Finset.univ.erase i_big).erase j₂, 1 := by
                rw [sum_const, card_erase_of_mem hj₂_er, card_erase_of_mem (mem_univ i_big), card_univ, Fintype.card_fin]; norm_num
            _ ≤ _ := sum_le_sum fun t _ => hfib_pos t
        omega
      have hsing_S : ∀ j ∈ S1, ∀ w ∈ fib j, ∀ s ∈ S, G.Adj w s := fun j hj w hw s hs => by
        obtain ⟨⟨hwz, hwS⟩, hfw⟩ := (mem_filter.mp hw).2
        have hj1 : (fib j).card = 1 := (mem_filter.mp hj).2
        have hfib_j_eq : fib j = {w} :=
          (eq_of_subset_of_card_le (singleton_subset_iff.mpr hw) (by rw [hj1, card_singleton])).symm
        have hNw_sub : G.neighborFinset w ⊆ insert z S := fun x hx => by
          have hadj := (G.mem_neighborFinset w x).mp hx
          by_cases hxz : x = z; exact hxz ▸ mem_insert_self _ _
          by_cases hxS : x ∈ S; exact mem_insert_of_mem hxS
          exfalso
          have hxi : x ∈ fib j := mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
            (hno ⟨w, hwz, hwS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfw⟩
          rw [hfib_j_eq, mem_singleton] at hxi
          exact hadj.ne hxi.symm
        by_cases hwz_adj : G.Adj z w
        · have hNw_eq : G.neighborFinset w = insert z (G.neighborFinset w ∩ S) := by
            apply Finset.Subset.antisymm
            · intro x hx
              rcases mem_insert.mp (hNw_sub hx) with rfl | hxS
              · exact mem_insert_self _ _
              · exact mem_insert_of_mem (mem_inter.mpr ⟨hx, hxS⟩)
            · intro x hx
              rcases mem_insert.mp hx with hxz | hxint
              · rw [hxz]
                exact (G.mem_neighborFinset w z).mpr hwz_adj.symm
              · exact (mem_inter.mp hxint).1
          have hz_nint : z ∉ G.neighborFinset w ∩ S := fun h => hzS (mem_inter.mp h).2
          have hcard_int : (G.neighborFinset w ∩ S).card = G.degree w - 1 := by
            have hc := congrArg Finset.card hNw_eq
            rw [card_insert_of_notMem hz_nint, G.card_neighborFinset_eq_degree] at hc
            omega
          have hdegw : 5 ≤ G.degree w := hrest w hwz
          have hS_int_bounds : 4 ≤ (G.neighborFinset w ∩ S).card ∧ (G.neighborFinset w ∩ S).card ≤ 5 := by
            constructor
            · rw [hcard_int]; omega
            · exact (card_le_card (inter_subset_right : G.neighborFinset w ∩ S ⊆ S)).trans (by omega)
          have hwS_full : (G.neighborFinset w ∩ S).card = 5 := by
            by_contra hne5
            have hS_int4 : (G.neighborFinset w ∩ S).card = 4 := by omega
            have hsdiff : 0 < (S \ (G.neighborFinset w ∩ S)).card := by
              rw [card_sdiff_of_subset (inter_subset_right : G.neighborFinset w ∩ S ⊆ S), hS_int4, hScard]; omega
            obtain ⟨s_star, hs_star⟩ := card_pos.mp hsdiff
            have hs_starS : s_star ∈ S := (mem_sdiff.mp hs_star).1
            have hs_star_nw : s_star ∉ G.neighborFinset w := fun h =>
              (mem_sdiff.mp hs_star).2 (mem_inter.mpr ⟨h, hs_starS⟩)
            let U : Finset V := S.erase s_star
            have hU_card : U.card = 4 := by rw [card_erase_of_mem hs_starS, hScard]
            have hNw_int_eq : G.neighborFinset w ∩ S = U := by
              have hsub : G.neighborFinset w ∩ S ⊆ U := fun x hx =>
                mem_erase.mpr ⟨fun h => hs_star_nw (h ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩
              exact eq_of_subset_of_card_le hsub (by rw [hS_int4, hU_card])
            have hNw_eq2 : G.neighborFinset w = insert z U := by rw [hNw_eq, hNw_int_eq]
            have hwU : ∀ u ∈ U, G.Adj w u := fun u hu =>
              (G.mem_neighborFinset w u).mp (hNw_eq2.symm ▸ mem_insert_of_mem hu)
            have hwz_adj' : G.Adj w z := hwz_adj.symm
            have hS_fib_disj : Disjoint S (fib i_big) := Finset.disjoint_left.mpr fun x hxS hxF =>
              (Finset.disjoint_left.mp hdisj_zS) (mem_biUnion.mpr ⟨i_big, mem_univ i_big, hxF⟩) (mem_insert_of_mem hxS)
            have hfib_hit_zs : ∀ {u : V}, (∃ i : Fin 6, u ∈ fib i) → G.Adj z u ∨ ∃ s ∈ S, G.Adj u s := by
              intro u ⟨i, hui⟩
              by_cases huz : G.Adj z u
              · exact Or.inl huz
              · have hb := (hdegS_lb i u hui).2 huz
                have hle5 : (fib i).card ≤ 5 := by
                  by_cases hii : i = i_big; rw [hii, hfib5]
                  exact le_trans (hoth_le2 i hii) (by omega)
                have hpos : 0 < (G.neighborFinset u ∩ S).card := by omega
                obtain ⟨s, hs⟩ := card_pos.mp hpos
                exact Or.inr ⟨s, (mem_inter.mp hs).2, (G.mem_neighborFinset u s).mp (mem_inter.mp hs).1⟩
            have close_cds : ∀ D : Finset V, D.Nonempty → D.card ≤ 7 → (G.induce (D : Set V)).Connected →
                (∀ v, v ∈ D ∨ ∃ d ∈ D, G.Adj d v) → False := fun D hDne hDc hDconn hDdom => by
              let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
              have hUncov_0 : Uncov = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
                have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2
                have hvno := (mem_filter.mp hv).2
                rcases hDdom v with hvD | ⟨d, hdD, hdv⟩
                · exact hvnotD hvD
                · exact hvno d hdD hdv
              have habs := cds_absorption G hConn D hDne hDconn
              have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by rw [hUncov_0, card_empty]; omega
              have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
              push_cast at h10r
              have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
              linarith
            let A : Finset V := insert z (insert w U)
            have hzA : z ∈ A := by dsimp only [A]; exact mem_insert_self _ _
            have hwA : w ∈ A := by dsimp only [A]; exact mem_insert_of_mem (mem_insert_self _ _)
            have hU_sub_A : U ⊆ A := by dsimp only [A]; intro u hu; exact mem_insert_of_mem (mem_insert_of_mem hu)
            have hA_card_le6 : A.card ≤ 6 := by
              dsimp only [A]
              have h1 := card_insert_le z (insert w U)
              have h2 := card_insert_le w U
              have hU_le4 : U.card ≤ 4 := by rw [hU_card]
              omega
            have hA_conn : (G.induce (A : Set V)).Connected := by
              dsimp only [A]
              exact connected_insert_of_adj G (insert w U) (connected_insert_star G w U hwU) z w
                (mem_insert_self w U) hwz_adj'
            by_cases hstar_A : ∃ a ∈ A, G.Adj s_star a
            · obtain ⟨a, haA, hsa⟩ := hstar_A
              let D : Finset V := insert s_star A
              have hD_card7 : D.card ≤ 7 := by
                dsimp only [D]
                have h1 := card_insert_le s_star A
                omega
              have hD_conn : (G.induce (D : Set V)).Connected := by
                dsimp only [D]
                exact connected_insert_of_adj G A hA_conn s_star a haA hsa.symm
              have hs_starD : s_star ∈ D := by dsimp only [D]; exact mem_insert_self _ _
              have hS_sub_D : S ⊆ D := fun v hv => by
                by_cases hvs : v = s_star
                · exact hvs ▸ hs_starD
                · dsimp only [D]
                  exact mem_insert_of_mem (hU_sub_A (mem_erase.mpr ⟨hvs, hv⟩))
              have hzD : z ∈ D := by dsimp only [D]; exact mem_insert_of_mem hzA
              have hDdom : ∀ v, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := fun v => by
                rcases hpart v with rfl | hvS | ⟨i, hvi⟩
                · exact Or.inl hzD
                · exact Or.inl (hS_sub_D hvS)
                · rcases hfib_hit_zs ⟨i, hvi⟩ with hzv | ⟨s, hsS, hvs⟩
                  · exact Or.inr ⟨z, hzD, hzv⟩
                  · exact Or.inr ⟨s, hS_sub_D hsS, hvs.symm⟩
              exact close_cds D ⟨s_star, hs_starD⟩ hD_card7 hD_conn hDdom
            · push_neg at hstar_A
              have hs_star_nz : ¬ G.Adj s_star z := hstar_A z hzA
              have hs_star_nw : ¬ G.Adj s_star w := hstar_A w hwA
              have hs_star_nU : ∀ u ∈ U, ¬ G.Adj s_star u := fun u hu => hstar_A u (hU_sub_A hu)
              by_cases hstar_all_fib : ∀ x, G.Adj s_star x → x ∈ fib i_big
              · have hs_star_ne_z : s_star ≠ z := fun h => hzS (h ▸ hs_starS)
                have hdeg_sstar := hrest s_star hs_star_ne_z
                rw [← G.card_neighborFinset_eq_degree] at hdeg_sstar
                have hN_sstar_sub : G.neighborFinset s_star ⊆ fib i_big := fun x hx =>
                  hstar_all_fib x ((G.mem_neighborFinset s_star x).mp hx)
                have hN_sstar_eq : G.neighborFinset s_star = fib i_big :=
                  eq_of_subset_of_card_le hN_sstar_sub (by rw [hfib5]; omega)
                have hstar_all_big : ∀ u ∈ fib i_big, G.Adj s_star u := fun u hu =>
                  (G.mem_neighborFinset s_star u).mp (hN_sstar_eq ▸ hu)
                by_cases hex_uA : ∃ u ∈ fib i_big, G.Adj z u ∨ ∃ s' ∈ U, G.Adj u s'
                · obtain ⟨u, huF, hz_or_U⟩ := hex_uA
                  let D : Finset V := insert u A
                  have hD_card7 : D.card ≤ 7 := by dsimp only [D]; have h1 := card_insert_le u A; omega
                  have hD_conn : (G.induce (D : Set V)).Connected := by
                    dsimp only [D]
                    rcases hz_or_U with hzu | ⟨s', hs'U, hus'⟩
                    · exact connected_insert_of_adj G A hA_conn u z hzA hzu
                    · exact connected_insert_of_adj G A hA_conn u s' (hU_sub_A hs'U) hus'.symm
                  have huD : u ∈ D := by dsimp only [D]; exact mem_insert_self _ _
                  have hzD : z ∈ D := by dsimp only [D]; exact mem_insert_of_mem hzA
                  have hDdom : ∀ v, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := fun v => by
                    rcases hpart v with rfl | hvS | ⟨i, hvi⟩
                    · exact Or.inl hzD
                    · by_cases hvs : v = s_star
                      · exact Or.inr ⟨u, huD, ((hvs ▸ hstar_all_big u huF)).symm⟩
                      · exact Or.inl (by dsimp only [D]; exact mem_insert_of_mem (hU_sub_A (mem_erase.mpr ⟨hvs, hvS⟩)))
                    · obtain ⟨⟨hvz_ne, hvS_ne⟩, hfv_ne⟩ := (mem_filter.mp hvi).2
                      by_cases hii : i = i_big
                      · have hvi_big : v ∈ fib i_big := hii ▸ hvi
                        by_cases hvu : v = u
                        · exact Or.inl (hvu ▸ huD)
                        · by_cases hvz : G.Adj z v
                          · exact Or.inr ⟨z, hzD, hvz⟩
                          · have hb := (hdegS_lb i_big v hvi_big).2 hvz
                            by_cases hvU : ∃ s' ∈ U, G.Adj v s'
                            · obtain ⟨s', hs'U, hvs'⟩ := hvU
                              exact Or.inr ⟨s', by dsimp only [D]; exact mem_insert_of_mem (hU_sub_A hs'U), hvs'.symm⟩
                            · have hv_sstar_only : G.neighborFinset v ∩ S = {s_star} := by
                                have hsub : G.neighborFinset v ∩ S ⊆ {s_star} := fun s hs => by
                                  have hsS := (mem_inter.mp hs).2
                                  by_cases hss : s = s_star; exact hss ▸ mem_singleton_self _
                                  exact False.elim (hvU ⟨s, mem_erase.mpr ⟨hss, hsS⟩, (G.mem_neighborFinset v s).mp (mem_inter.mp hs).1⟩)
                                have hpos : 0 < (G.neighborFinset v ∩ S).card := by omega
                                exact eq_of_subset_of_card_le hsub (by
                                  have hc := card_le_card hsub; rw [card_singleton] at hc
                                  rw [card_singleton]; omega)
                              have hsub : G.neighborFinset v ⊆ (fib i_big).erase v ∪ {s_star} := fun x hx => by
                                have hvx := (G.mem_neighborFinset v x).mp hx
                                rcases hpart x with rfl | hxS | ⟨jx, hxjx⟩
                                · exact False.elim (hvz hvx.symm)
                                · have hxN : x ∈ G.neighborFinset v ∩ S := mem_inter.mpr ⟨hx, hxS⟩
                                  rw [hv_sstar_only] at hxN
                                  exact mem_union_right _ hxN
                                · by_cases hjx : jx = i_big
                                  · exact mem_union_left _ (mem_erase.mpr ⟨hvx.ne.symm, hjx ▸ hxjx⟩)
                                  · exfalso
                                    obtain ⟨⟨hvz2, hvS2⟩, hfv2⟩ := (mem_filter.mp hvi_big).2
                                    obtain ⟨⟨hxz, hxS2⟩, hfx⟩ := (mem_filter.mp hxjx).2
                                    exact hjx (hfx.symm.trans ((hno ⟨v, hvz2, hvS2⟩ ⟨x, hxz, hxS2⟩ hvx).symm.trans hfv2))
                              have hle : ((fib i_big).erase v ∪ {s_star}).card ≤ (G.neighborFinset v).card := by
                                have h1 := card_union_le ((fib i_big).erase v) ({s_star} : Finset V)
                                rw [card_erase_of_mem hvi_big, hfib5, card_singleton] at h1
                                have hdeg := hrest v hvz_ne
                                rw [← G.card_neighborFinset_eq_degree] at hdeg
                                omega
                              have heq := eq_of_subset_of_card_le hsub hle
                              have hu_er : u ∈ (fib i_big).erase v := mem_erase.mpr ⟨fun h => hvu h.symm, huF⟩
                              have huN : u ∈ G.neighborFinset v := heq ▸ mem_union_left _ hu_er
                              exact Or.inr ⟨u, huD, ((G.mem_neighborFinset v u).mp huN).symm⟩
                      · have hb := (hdegS_lb i v hvi).1
                        have hle2 : (fib i).card ≤ 2 := hoth_le2 i hii
                        have hvU : 0 < (G.neighborFinset v ∩ U).card := by
                          have hsub : G.neighborFinset v ∩ U = (G.neighborFinset v ∩ S).erase s_star := by
                            ext x; simp only [mem_inter, mem_erase, U]; tauto
                          rw [hsub]
                          by_cases hs : s_star ∈ G.neighborFinset v ∩ S
                          · rw [card_erase_of_mem hs]; omega
                          · rw [erase_eq_of_notMem hs]; omega
                        obtain ⟨s', hs'⟩ := card_pos.mp hvU
                        exact Or.inr ⟨s', by dsimp only [D]; exact mem_insert_of_mem (hU_sub_A (mem_inter.mp hs').2), ((G.mem_neighborFinset v s').mp (mem_inter.mp hs').1).symm⟩
                  exact close_cds D ⟨u, huD⟩ hD_card7 hD_conn hDdom
                · push_neg at hex_uA
                  let K : Finset V := insert s_star (fib i_big)
                  have hw_nK : w ∉ K := by
                    dsimp only [K]
                    intro h
                    rcases mem_insert.mp h with rfl | hwF
                    · exact hwS hs_starS
                    · exact (Finset.disjoint_left.mp (hfib_disj (mem_univ j) (mem_univ i_big) (by
                          exact (mem_erase.mp (mem_filter.mp hj).1).1))) hw hwF
                  obtain ⟨a, haK, b, hbnK, hab⟩ :=
                    exists_edge_leaving_k1 G hConn K ⟨s_star, by dsimp only [K]; exact mem_insert_self _ _⟩
                      ⟨w, mem_sdiff.mpr ⟨mem_univ w, hw_nK⟩⟩
                  rcases mem_insert.mp haK with rfl | haF
                  · exact hbnK (by dsimp only [K]; exact mem_insert_of_mem (hstar_all_fib b hab))
                  · rcases hpart b with rfl | hbS | ⟨jb, hbjb⟩
                    · exact (hex_uA a haF).1 hab.symm
                    · by_cases hbs : b = s_star
                      · exact hbnK (by dsimp only [K]; exact hbs ▸ mem_insert_self _ _)
                      · have hbU : b ∈ U := mem_erase.mpr ⟨hbs, hbS⟩
                        exact (hex_uA a haF).2 b hbU hab
                    · by_cases hjb : jb = i_big
                      · exact hbnK (by dsimp only [K]; exact mem_insert_of_mem (hjb ▸ hbjb))
                      · exfalso
                        obtain ⟨⟨haz, haS⟩, hfa⟩ := (mem_filter.mp haF).2
                        obtain ⟨⟨hbz, hbS⟩, hfb⟩ := (mem_filter.mp hbjb).2
                        exact hjb (hfb.symm.trans ((hno ⟨a, haz, haS⟩ ⟨b, hbz, hbS⟩ hab).symm.trans hfa))
              · push_neg at hstar_all_fib
                obtain ⟨v, hsv, hv_nbig⟩ := hstar_all_fib
                rcases hpart v with rfl | hvS | ⟨jv, hvjv⟩
                · exact absurd hsv hs_star_nz
                · by_cases hvs : v = s_star
                  · exact absurd (hvs ▸ hsv) (G.irrefl)
                  · have hvU : v ∈ U := mem_erase.mpr ⟨hvs, hvS⟩
                    exact absurd hsv (hs_star_nU v hvU)
                · have hjv_ne : jv ≠ i_big := fun h => hv_nbig (h ▸ hvjv)
                  have hvs : G.Adj v s_star := hsv.symm
                  have hv_U_ge2 : 2 ≤ (G.neighborFinset v ∩ U).card := by
                    have hb := (hdegS_lb jv v hvjv).1
                    have hjv_le2 : (fib jv).card ≤ 2 := hoth_le2 jv hjv_ne
                    have hNS_ge3 : 3 ≤ (G.neighborFinset v ∩ S).card := by omega
                    have hsstar_in : s_star ∈ G.neighborFinset v ∩ S := mem_inter.mpr ⟨(G.mem_neighborFinset v s_star).mpr hvs, hs_starS⟩
                    have hsub : G.neighborFinset v ∩ U = (G.neighborFinset v ∩ S).erase s_star := by
                      ext x; simp only [mem_inter, mem_erase, U]; tauto
                    rw [hsub, card_erase_of_mem hsstar_in]; omega
                  let B : Finset V := (fib i_big).filter (fun u => G.neighborFinset u = (fib i_big).erase u ∪ {s_star})
                  let Z : Finset V := (fib i_big).filter (fun u => G.neighborFinset u = (fib i_big).erase u ∪ {z})
                  by_cases hZ0 : Z = ∅
                  · let D : Finset V := insert s_star (insert v (insert w U))
                    have hD_card7 : D.card ≤ 7 := by
                      dsimp only [D]
                      have h1 := card_insert_le s_star (insert v (insert w U))
                      have h2 := card_insert_le v (insert w U)
                      have h3 := card_insert_le w U
                      have hU_le4 : U.card ≤ 4 := by rw [hU_card]
                      omega
                    have hD_conn : (G.induce (D : Set V)).Connected := by
                      dsimp only [D]
                      have h1 := connected_insert_star G w U hwU
                      obtain ⟨u', hu'U⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset v ∩ U).card)
                      have hu'U' : u' ∈ U := (mem_inter.mp hu'U).2
                      have hvu' : G.Adj v u' := (G.mem_neighborFinset v u').mp (mem_inter.mp hu'U).1
                      have h2 := connected_insert_of_adj G (insert w U) h1 v u' (mem_insert_of_mem hu'U') hvu'.symm
                      exact connected_insert_of_adj G (insert v (insert w U)) h2 s_star v (mem_insert_self _ _) hsv.symm
                    have hwD : w ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
                    have hU_sub_D : U ⊆ D := by dsimp only [D]; intro u hu; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hu))
                    have hs_starD : s_star ∈ D := by dsimp only [D]; exact mem_insert_self _ _
                    have hDdom : ∀ x, x ∈ D ∨ ∃ d ∈ D, G.Adj d x := fun x => by
                      rcases hpart x with rfl | hxS | ⟨i, hxi⟩
                      · exact Or.inr ⟨w, hwD, hwz_adj'⟩
                      · by_cases hxs : x = s_star; exact Or.inl (hxs ▸ hs_starD)
                        exact Or.inl (hU_sub_D (mem_erase.mpr ⟨hxs, hxS⟩))
                      · obtain ⟨⟨hxz_ne, hxS_ne⟩, hfx_ne⟩ := (mem_filter.mp hxi).2
                        by_cases hii : i = i_big
                        · have hxi_big : x ∈ fib i_big := hii ▸ hxi
                          by_cases hx_sstar : G.Adj x s_star
                          · exact Or.inr ⟨s_star, hs_starD, hx_sstar.symm⟩
                          · by_cases hxU : ∃ s' ∈ U, G.Adj x s'
                            · obtain ⟨s', hs'U, hxs'⟩ := hxU
                              exact Or.inr ⟨s', hU_sub_D hs'U, hxs'.symm⟩
                            · exfalso
                              have hsub : G.neighborFinset x ⊆ (fib i_big).erase x ∪ {z} := fun y hy => by
                                have hxy := (G.mem_neighborFinset x y).mp hy
                                rcases hpart y with rfl | hyS | ⟨jy, hyjy⟩
                                · exact mem_union_right _ (mem_singleton_self _)
                                · by_cases hys : y = s_star
                                  · exact False.elim (hx_sstar (hys ▸ hxy))
                                  · have hyU : y ∈ U := mem_erase.mpr ⟨hys, hyS⟩
                                    exact False.elim (hxU ⟨y, hyU, hxy⟩)
                                · by_cases hjy : jy = i_big
                                  · exact mem_union_left _ (mem_erase.mpr ⟨hxy.ne.symm, hjy ▸ hyjy⟩)
                                  · exfalso
                                    obtain ⟨⟨hxz2, hxS2⟩, hfx2⟩ := (mem_filter.mp hxi_big).2
                                    obtain ⟨⟨hyz, hyS⟩, hfy⟩ := (mem_filter.mp hyjy).2
                                    exact hjy (hfy.symm.trans ((hno ⟨x, hxz2, hxS2⟩ ⟨y, hyz, hyS⟩ hxy).symm.trans hfx2))
                              have hle : ((fib i_big).erase x ∪ {z}).card ≤ (G.neighborFinset x).card := by
                                have h1 := card_union_le ((fib i_big).erase x) ({z} : Finset V)
                                rw [card_erase_of_mem hxi_big, hfib5, card_singleton] at h1
                                have hdeg := hrest x hxz_ne
                                rw [← G.card_neighborFinset_eq_degree] at hdeg
                                omega
                              have hx_in_Z : x ∈ Z := mem_filter.mpr ⟨hxi_big, eq_of_subset_of_card_le hsub hle⟩
                              rw [hZ0] at hx_in_Z; exact notMem_empty x hx_in_Z
                        · have hb := (hdegS_lb i x hxi).1
                          have hle2 : (fib i).card ≤ 2 := hoth_le2 i hii
                          have hxU : 0 < (G.neighborFinset x ∩ U).card := by
                            have hsub : G.neighborFinset x ∩ U = (G.neighborFinset x ∩ S).erase s_star := by
                              ext y; simp only [mem_inter, mem_erase, U]; tauto
                            rw [hsub]
                            by_cases hs : s_star ∈ G.neighborFinset x ∩ S
                            · rw [card_erase_of_mem hs]; omega
                            · rw [erase_eq_of_notMem hs]; omega
                          obtain ⟨s', hs'⟩ := card_pos.mp hxU
                          exact Or.inr ⟨s', hU_sub_D (mem_inter.mp hs').2, ((G.mem_neighborFinset x s').mp (mem_inter.mp hs').1).symm⟩
                    exact close_cds D ⟨w, hwD⟩ hD_card7 hD_conn hDdom
                  · by_cases hB0 : B = ∅
                    · let D : Finset V := insert v A
                      have hD_card7 : D.card ≤ 7 := by dsimp only [D]; have h1 := card_insert_le v A; omega
                      have hD_conn : (G.induce (D : Set V)).Connected := by
                        dsimp only [D]
                        obtain ⟨u', hu'U⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset v ∩ U).card)
                        have hu'U' : u' ∈ U := (mem_inter.mp hu'U).2
                        have hvu' : G.Adj v u' := (G.mem_neighborFinset v u').mp (mem_inter.mp hu'U).1
                        exact connected_insert_of_adj G A hA_conn v u' (hU_sub_A hu'U') hvu'.symm
                      have hzD : z ∈ D := by dsimp only [D]; exact mem_insert_of_mem hzA
                      have hU_sub_D : U ⊆ D := by dsimp only [D]; intro u hu; exact mem_insert_of_mem (hU_sub_A hu)
                      have hvD : v ∈ D := by dsimp only [D]; exact mem_insert_self _ _
                      have hDdom : ∀ x, x ∈ D ∨ ∃ d ∈ D, G.Adj d x := fun x => by
                        rcases hpart x with rfl | hxS | ⟨i, hxi⟩
                        · exact Or.inl hzD
                        · by_cases hxs : x = s_star
                          · exact Or.inr ⟨v, hvD, hxs ▸ hvs⟩
                          · exact Or.inl (hU_sub_D (mem_erase.mpr ⟨hxs, hxS⟩))
                        · obtain ⟨⟨hxz_ne, hxS_ne⟩, hfx_ne⟩ := (mem_filter.mp hxi).2
                          by_cases hii : i = i_big
                          · have hxi_big : x ∈ fib i_big := hii ▸ hxi
                            by_cases hxz : G.Adj z x
                            · exact Or.inr ⟨z, hzD, hxz⟩
                            · by_cases hxU : ∃ s' ∈ U, G.Adj x s'
                              · obtain ⟨s', hs'U, hxs'⟩ := hxU
                                exact Or.inr ⟨s', hU_sub_D hs'U, hxs'.symm⟩
                              · exfalso
                                have hx_sstar : G.Adj x s_star := by
                                  have hb := (hdegS_lb i_big x hxi_big).2 hxz
                                  obtain ⟨s, hs⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset x ∩ S).card)
                                  have hsS := (mem_inter.mp hs).2
                                  by_cases hss : s = s_star; exact hss ▸ (G.mem_neighborFinset x s).mp (mem_inter.mp hs).1
                                  exact False.elim (hxU ⟨s, mem_erase.mpr ⟨hss, hsS⟩, (G.mem_neighborFinset x s).mp (mem_inter.mp hs).1⟩)
                                have hsub : G.neighborFinset x ⊆ (fib i_big).erase x ∪ {s_star} := fun y hy => by
                                  have hxy := (G.mem_neighborFinset x y).mp hy
                                  rcases hpart y with rfl | hyS | ⟨jy, hyjy⟩
                                  · exact False.elim (hxz hxy.symm)
                                  · by_cases hys : y = s_star; exact mem_union_right _ (hys ▸ mem_singleton_self _)
                                    have hyU : y ∈ U := mem_erase.mpr ⟨hys, hyS⟩
                                    exact False.elim (hxU ⟨y, hyU, hxy⟩)
                                  · by_cases hjy : jy = i_big
                                    · exact mem_union_left _ (mem_erase.mpr ⟨hxy.ne.symm, hjy ▸ hyjy⟩)
                                    · exfalso
                                      obtain ⟨⟨hxz2, hxS2⟩, hfx2⟩ := (mem_filter.mp hxi_big).2
                                      obtain ⟨⟨hyz, hyS⟩, hfy⟩ := (mem_filter.mp hyjy).2
                                      exact hjy (hfy.symm.trans ((hno ⟨x, hxz2, hxS2⟩ ⟨y, hyz, hyS⟩ hxy).symm.trans hfx2))
                                have hle : ((fib i_big).erase x ∪ {s_star}).card ≤ (G.neighborFinset x).card := by
                                  have h1 := card_union_le ((fib i_big).erase x) ({s_star} : Finset V)
                                  rw [card_erase_of_mem hxi_big, hfib5, card_singleton] at h1
                                  have hdeg := hrest x hxz_ne
                                  rw [← G.card_neighborFinset_eq_degree] at hdeg
                                  omega
                                have hx_in_B : x ∈ B := mem_filter.mpr ⟨hxi_big, eq_of_subset_of_card_le hsub hle⟩
                                rw [hB0] at hx_in_B; exact notMem_empty x hx_in_B
                          · have hb := (hdegS_lb i x hxi).1
                            have hle2 : (fib i).card ≤ 2 := hoth_le2 i hii
                            have hxU : 0 < (G.neighborFinset x ∩ U).card := by
                              have hsub : G.neighborFinset x ∩ U = (G.neighborFinset x ∩ S).erase s_star := by
                                ext y; simp only [mem_inter, mem_erase, U]; tauto
                              rw [hsub]
                              by_cases hs : s_star ∈ G.neighborFinset x ∩ S
                              · rw [card_erase_of_mem hs]; omega
                              · rw [erase_eq_of_notMem hs]; omega
                            obtain ⟨s', hs'⟩ := card_pos.mp hxU
                            exact Or.inr ⟨s', hU_sub_D (mem_inter.mp hs').2, ((G.mem_neighborFinset x s').mp (mem_inter.mp hs').1).symm⟩
                      exact close_cds D ⟨v, hvD⟩ hD_card7 hD_conn hDdom
                    · have hB_ne : B.Nonempty := nonempty_iff_ne_empty.mpr hB0
                      have hZ_ne : Z.Nonempty := nonempty_iff_ne_empty.mpr hZ0
                      obtain ⟨b, hbB⟩ := hB_ne
                      obtain ⟨zz, hzZ⟩ := hZ_ne
                      have hex_s' : ∃ s' ∈ U, ∀ x ∈ fib i_big, G.neighborFinset x ≠ (fib i_big).erase x ∪ {s'} := by
                        by_contra hno
                        have hall : ∀ s' ∈ U, ∃ x ∈ fib i_big, G.neighborFinset x = (fib i_big).erase x ∪ {s'} := by
                          intro s' hs'
                          by_contra hnx
                          exact hno ⟨s', hs', fun x hx hN => hnx ⟨x, hx, hN⟩⟩
                        let Exts : V → Finset V := fun x => U.filter (fun s' => G.neighborFinset x = (fib i_big).erase x ∪ {s'})
                        have hExts_le1 : ∀ x, (Exts x).card ≤ 1 := fun x => by
                          dsimp only [Exts]
                          by_cases h : (U.filter (fun s' => G.neighborFinset x = (fib i_big).erase x ∪ {s'})).Nonempty
                          · obtain ⟨s1, hs1⟩ := h
                            have hsub : U.filter (fun s' => G.neighborFinset x = (fib i_big).erase x ∪ {s'}) ⊆ {s1} := fun s2 hs2 => by
                              have hN1 : G.neighborFinset x = (fib i_big).erase x ∪ {s1} := (mem_filter.mp hs1).2
                              have hN2 : G.neighborFinset x = (fib i_big).erase x ∪ {s2} := (mem_filter.mp hs2).2
                              have hs2U : s2 ∈ U := (mem_filter.mp hs2).1
                              have hs2S : s2 ∈ S := (mem_erase.mp hs2U).2
                              have hs2N : s2 ∈ G.neighborFinset x := by rw [hN2]; exact mem_union_right _ (mem_singleton_self s2)
                              have hs2in : s2 ∈ (fib i_big).erase x ∪ {s1} := by rw [hN1] at hs2N; exact hs2N
                              rcases mem_union.mp hs2in with he | hs
                              · exfalso; exact (Finset.disjoint_left.mp hS_fib_disj) hs2S (mem_of_mem_erase he)
                              · exact hs
                            have hc := card_le_card hsub; rw [card_singleton] at hc; omega
                          · rw [Finset.not_nonempty_iff_eq_empty.mp h]; simp
                        have hExts_b0 : (Exts b).card = 0 := by
                          dsimp only [Exts]
                          by_contra h
                          have hpos : 0 < (U.filter (fun s' => G.neighborFinset b = (fib i_big).erase b ∪ {s'})).card := Nat.pos_of_ne_zero h
                          obtain ⟨s2, hs2⟩ := card_pos.mp hpos
                          have hN : G.neighborFinset b = (fib i_big).erase b ∪ {s2} := (mem_filter.mp hs2).2
                          have hbN : G.neighborFinset b = (fib i_big).erase b ∪ {s_star} := (mem_filter.mp hbB).2
                          have hs_starN : s_star ∈ G.neighborFinset b := by rw [hbN]; exact mem_union_right _ (mem_singleton_self _)
                          have hs_star_in : s_star ∈ (fib i_big).erase b ∪ {s2} := by rw [hN] at hs_starN; exact hs_starN
                          rcases mem_union.mp hs_star_in with he | hs
                          · exact (Finset.disjoint_left.mp hS_fib_disj) hs_starS (mem_of_mem_erase he)
                          · have hs2U : s2 ∈ U := (mem_filter.mp hs2).1
                            exact (mem_erase.mp hs2U).1 (mem_singleton.mp hs).symm
                        have hExts_z0 : (Exts zz).card = 0 := by
                          dsimp only [Exts]
                          by_contra h
                          have hpos : 0 < (U.filter (fun s' => G.neighborFinset zz = (fib i_big).erase zz ∪ {s'})).card := Nat.pos_of_ne_zero h
                          obtain ⟨s2, hs2⟩ := card_pos.mp hpos
                          have hN : G.neighborFinset zz = (fib i_big).erase zz ∪ {s2} := (mem_filter.mp hs2).2
                          have hzN : G.neighborFinset zz = (fib i_big).erase zz ∪ {z} := (mem_filter.mp hzZ).2
                          have hzN2 : z ∈ G.neighborFinset zz := by rw [hzN]; exact mem_union_right _ (mem_singleton_self _)
                          have hz_in : z ∈ (fib i_big).erase zz ∪ {s2} := by rw [hN] at hzN2; exact hzN2
                          rcases mem_union.mp hz_in with he | hs
                          · have hzF : z ∈ fib i_big := mem_of_mem_erase he
                            have hz_bi : z ∈ Finset.univ.biUnion fib := mem_biUnion.mpr ⟨i_big, mem_univ i_big, hzF⟩
                            exact (Finset.disjoint_left.mp hdisj_zS) hz_bi (mem_insert_self _ _)
                          · have hs2U : s2 ∈ U := (mem_filter.mp hs2).1
                            have hs2S : s2 ∈ S := (mem_erase.mp hs2U).2
                            exact hzS ((mem_singleton.mp hs).symm ▸ hs2S)
                        have hbF : b ∈ fib i_big := (mem_filter.mp hbB).1
                        have hzF : zz ∈ fib i_big := (mem_filter.mp hzZ).1
                        have hb_ne_zz : b ≠ zz := by
                          intro h
                          have hbN : G.neighborFinset b = (fib i_big).erase b ∪ {s_star} := (mem_filter.mp hbB).2
                          have hzN : G.neighborFinset zz = (fib i_big).erase zz ∪ {z} := (mem_filter.mp hzZ).2
                          rw [h] at hbN
                          have hs_starN : s_star ∈ G.neighborFinset zz := by rw [hbN]; exact mem_union_right _ (mem_singleton_self _)
                          have hs_star_in : s_star ∈ (fib i_big).erase zz ∪ {z} := by rw [hzN] at hs_starN; exact hs_starN
                          rcases mem_union.mp hs_star_in with he | hs
                          · exact (Finset.disjoint_left.mp hS_fib_disj) hs_starS (mem_of_mem_erase he)
                          · exact hzS ((mem_singleton.mp hs) ▸ hs_starS)
                        have hz_er : zz ∈ (fib i_big).erase b := mem_erase.mpr ⟨hb_ne_zz.symm, hzF⟩
                        have hsplit1 := add_sum_erase (fib i_big) (fun x => (Exts x).card) hbF
                        have hsplit2 := add_sum_erase ((fib i_big).erase b) (fun x => (Exts x).card) hz_er
                        have hsum_rem : ∑ x ∈ ((fib i_big).erase b).erase zz, (Exts x).card ≤ 3 := by
                          calc ∑ x ∈ ((fib i_big).erase b).erase zz, (Exts x).card
                              ≤ ∑ x ∈ ((fib i_big).erase b).erase zz, 1 := sum_le_sum fun x hx => hExts_le1 x
                            _ = (((fib i_big).erase b).erase zz).card := by rw [sum_const, smul_eq_mul, mul_one]
                            _ = 3 := by
                              have h1 := card_erase_of_mem hz_er
                              have h2 := card_erase_of_mem hbF
                              omega
                        have hsum_le3 : ∑ x ∈ fib i_big, (Exts x).card ≤ 3 := by
                          rw [← hsplit1, ← hsplit2, hExts_b0, hExts_z0, zero_add, zero_add]
                          omega
                        have hE_eq_U : (U.filter (fun s' => ∃ x ∈ fib i_big, G.neighborFinset x = (fib i_big).erase x ∪ {s'})) = U := by
                          ext s'; simp only [mem_filter]; constructor
                          · intro h; exact h.1
                          · intro hs'; exact ⟨hs', hall s' hs'⟩
                        have hE_card : (U.filter (fun s' => ∃ x ∈ fib i_big, G.neighborFinset x = (fib i_big).erase x ∪ {s'})).card ≤ 3 := by
                          have hE_sub : (U.filter (fun s' => ∃ x ∈ fib i_big, G.neighborFinset x = (fib i_big).erase x ∪ {s'}))
                              ⊆ (fib i_big).biUnion Exts := fun s' hs' => by
                            obtain ⟨x, hxF, hxN⟩ := (mem_filter.mp hs').2
                            exact mem_biUnion.mpr ⟨x, hxF, mem_filter.mpr ⟨(mem_filter.mp hs').1, hxN⟩⟩
                          have h1 := card_le_card hE_sub
                          have hbi := Finset.card_biUnion_le (s := fib i_big) (t := Exts)
                          exact h1.trans (hbi.trans hsum_le3)
                        rw [hE_eq_U, hU_card] at hE_card
                        omega
                      obtain ⟨s', hs'U, hunreal⟩ := hex_s'
                      let D : Finset V := insert z (insert s_star (insert v (insert w (U.erase s'))))
                      have hD_card7 : D.card ≤ 7 := by
                        dsimp only [D]
                        have h1 := card_insert_le z (insert s_star (insert v (insert w (U.erase s'))))
                        have h2 := card_insert_le s_star (insert v (insert w (U.erase s')))
                        have h3 := card_insert_le v (insert w (U.erase s'))
                        have h4 := card_insert_le w (U.erase s')
                        have hU'le : (U.erase s').card ≤ 3 := by rw [card_erase_of_mem hs'U, hU_card]
                        omega
                      have hD_conn : (G.induce (D : Set V)).Connected := by
                        dsimp only [D]
                        have h1 := connected_insert_star G w (U.erase s') (fun u hu => hwU u (erase_subset _ _ hu))
                        have hvU' : 0 < (G.neighborFinset v ∩ (U.erase s')).card := by
                          have hsub : G.neighborFinset v ∩ (U.erase s') = (G.neighborFinset v ∩ U).erase s' := by
                            ext x; simp only [mem_inter, mem_erase]; tauto
                          rw [hsub]
                          by_cases hs : s' ∈ G.neighborFinset v ∩ U
                          · rw [card_erase_of_mem hs]; omega
                          · rw [erase_eq_of_notMem hs]; omega
                        obtain ⟨u', hu'⟩ := card_pos.mp hvU'
                        have hu'U' : u' ∈ U.erase s' := (mem_inter.mp hu').2
                        have hvu' : G.Adj v u' := (G.mem_neighborFinset v u').mp (mem_inter.mp hu').1
                        have h2 := connected_insert_of_adj G (insert w (U.erase s')) h1 v u' (mem_insert_of_mem hu'U') hvu'.symm
                        have h3 := connected_insert_of_adj G (insert v (insert w (U.erase s'))) h2 s_star v (mem_insert_self v (insert w (U.erase s'))) hsv.symm
                        exact connected_insert_of_adj G (insert s_star (insert v (insert w (U.erase s')))) h3 z w
                          (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self w (U.erase s')))) hwz_adj'
                      have hwD : w ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
                      have hU'D : U.erase s' ⊆ D := by dsimp only [D]; intro u hu; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hu)))
                      have hs_starD : s_star ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_self s_star (insert v (insert w (U.erase s'))))
                      have hzD : z ∈ D := by dsimp only [D]; exact mem_insert_self _ _
                      have hDdom : ∀ x, x ∈ D ∨ ∃ d ∈ D, G.Adj d x := fun x => by
                        rcases hpart x with rfl | hxS | ⟨i, hxi⟩
                        · exact Or.inl hzD
                        · by_cases hxs : x = s_star; exact Or.inl (hxs ▸ hs_starD)
                          by_cases hxs' : x = s'; exact Or.inr ⟨w, hwD, hxs' ▸ hwU s' hs'U⟩
                          exact Or.inl (hU'D (mem_erase.mpr ⟨hxs', mem_erase.mpr ⟨hxs, hxS⟩⟩))
                        · obtain ⟨⟨hxz_ne, hxS_ne⟩, hfx_ne⟩ := (mem_filter.mp hxi).2
                          by_cases hii : i = i_big
                          · have hxi_big : x ∈ fib i_big := hii ▸ hxi
                            by_cases hxz : G.Adj z x
                            · exact Or.inr ⟨z, hzD, hxz⟩
                            · by_cases hx_sstar : G.Adj x s_star
                              · exact Or.inr ⟨s_star, hs_starD, hx_sstar.symm⟩
                              · by_cases hxU' : ∃ u ∈ U.erase s', G.Adj x u
                                · obtain ⟨u, huU', hxu⟩ := hxU'
                                  exact Or.inr ⟨u, hU'D huU', hxu.symm⟩
                                · exfalso
                                  have hx_s' : G.Adj x s' := by
                                    have hb := (hdegS_lb i_big x hxi_big).2 hxz
                                    obtain ⟨s, hs⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset x ∩ S).card)
                                    have hsS := (mem_inter.mp hs).2
                                    by_cases hss : s = s_star; exact False.elim (hx_sstar (hss ▸ (G.mem_neighborFinset x s).mp (mem_inter.mp hs).1))
                                    by_cases hss' : s = s'; exact hss' ▸ (G.mem_neighborFinset x s).mp (mem_inter.mp hs).1
                                    exact False.elim (hxU' ⟨s, mem_erase.mpr ⟨hss', mem_erase.mpr ⟨hss, hsS⟩⟩, (G.mem_neighborFinset x s).mp (mem_inter.mp hs).1⟩)
                                  have hsub : G.neighborFinset x ⊆ (fib i_big).erase x ∪ {s'} := fun y hy => by
                                    have hxy := (G.mem_neighborFinset x y).mp hy
                                    rcases hpart y with rfl | hyS | ⟨jy, hyjy⟩
                                    · exact False.elim (hxz hxy.symm)
                                    · by_cases hys : y = s_star; exact False.elim (hx_sstar (hys ▸ hxy))
                                      by_cases hys' : y = s'; exact mem_union_right _ (hys' ▸ mem_singleton_self _)
                                      have hyU' : y ∈ U.erase s' := mem_erase.mpr ⟨hys', mem_erase.mpr ⟨hys, hyS⟩⟩
                                      exact False.elim (hxU' ⟨y, hyU', hxy⟩)
                                    · by_cases hjy : jy = i_big
                                      · exact mem_union_left _ (mem_erase.mpr ⟨hxy.ne.symm, hjy ▸ hyjy⟩)
                                      · exfalso
                                        obtain ⟨⟨hxz2, hxS2⟩, hfx2⟩ := (mem_filter.mp hxi_big).2
                                        obtain ⟨⟨hyz, hyS⟩, hfy⟩ := (mem_filter.mp hyjy).2
                                        exact hjy (hfy.symm.trans ((hno ⟨x, hxz2, hxS2⟩ ⟨y, hyz, hyS⟩ hxy).symm.trans hfx2))
                                  have hle : ((fib i_big).erase x ∪ {s'}).card ≤ (G.neighborFinset x).card := by
                                    have h1 := card_union_le ((fib i_big).erase x) ({s'} : Finset V)
                                    rw [card_erase_of_mem hxi_big, hfib5, card_singleton] at h1
                                    have hdeg := hrest x hxz_ne
                                    rw [← G.card_neighborFinset_eq_degree] at hdeg
                                    omega
                                  exact hunreal x hxi_big (eq_of_subset_of_card_le hsub hle)
                          · have hb := (hdegS_lb i x hxi).1
                            have hle2 : (fib i).card ≤ 2 := hoth_le2 i hii
                            have hxU' : 0 < (G.neighborFinset x ∩ (U.erase s')).card := by
                              have hsub : G.neighborFinset x ∩ (U.erase s') = ((G.neighborFinset x ∩ S).erase s_star).erase s' := by
                                ext y; simp only [mem_inter, mem_erase, U]; tauto
                              rw [hsub]
                              have hNS3 : 3 ≤ (G.neighborFinset x ∩ S).card := by omega
                              have hle1 : 2 ≤ ((G.neighborFinset x ∩ S).erase s_star).card := by
                                by_cases h1 : s_star ∈ G.neighborFinset x ∩ S
                                · rw [card_erase_of_mem h1]; omega
                                · rw [erase_eq_of_notMem h1]; omega
                              have hle2 : 1 ≤ (((G.neighborFinset x ∩ S).erase s_star).erase s').card := by
                                by_cases h2 : s' ∈ (G.neighborFinset x ∩ S).erase s_star
                                · rw [card_erase_of_mem h2]; omega
                                · rw [erase_eq_of_notMem h2]; omega
                              omega
                            obtain ⟨u, hu⟩ := card_pos.mp hxU'
                            exact Or.inr ⟨u, hU'D (mem_inter.mp hu).2, ((G.mem_neighborFinset x u).mp (mem_inter.mp hu).1).symm⟩
                      exact close_cds D ⟨w, hwD⟩ hD_card7 hD_conn hDdom
          exact hfull_of_S5 w hwS_full s hs
        · exact hfull_of_S5 w (by
            have hb := (hdegS_lb j w hw).2 hwz_adj
            have hu := card_le_card (inter_subset_right : G.neighborFinset w ∩ S ⊆ S)
            omega) s hs
      obtain ⟨j₁, hj₁_S1⟩ := card_pos.mp (by omega : 0 < S1.card)
      obtain ⟨w₁, hw₁⟩ := card_pos.mp (by have := (mem_filter.mp hj₁_S1).2; omega : 0 < (fib j₁).card)
      have hw₁_S := hsing_S j₁ hj₁_S1 w₁ hw₁
      by_cases hex_r0 : ∃ r₀ ∈ fib i_big, (G.neighborFinset r₀ ∩ S).card = 0
      · obtain ⟨r₀, hr₀, hr₀S0⟩ := hex_r0
        have hr₀_z : G.Adj z r₀ := by
          by_contra hnz
          obtain ⟨⟨hr₀z, hr₀nS⟩, hfr₀⟩ := (mem_filter.mp hr₀).2
          have hsub : G.neighborFinset r₀ ⊆ (fib i_big).erase r₀ := fun x hx => by
            have hadj := (G.mem_neighborFinset r₀ x).mp hx
            by_cases hxz : x = z; exact absurd (hxz ▸ hadj.symm) hnz
            by_cases hxS : x ∈ S
            · exfalso; have : x ∈ G.neighborFinset r₀ ∩ S := mem_inter.mpr ⟨hx, hxS⟩
              rw [card_eq_zero.mp hr₀S0] at this; exact notMem_empty x this
            exact mem_erase.mpr ⟨hadj.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
              (hno ⟨r₀, hr₀z, hr₀nS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfr₀⟩⟩
          have h1 := card_le_card hsub; rw [card_erase_of_mem hr₀, hfib5] at h1
          have hdeg := hrest r₀ hr₀z; rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
        have hr₀_dom : ∀ v ∈ fib i_big, v = r₀ ∨ G.Adj r₀ v := fun v hv => by
          obtain ⟨⟨hr₀z, hr₀nS⟩, hfr₀⟩ := (mem_filter.mp hr₀).2
          have hsub : G.neighborFinset r₀ ⊆ insert z ((fib i_big).erase r₀) := fun x hx => by
            have hadj := (G.mem_neighborFinset r₀ x).mp hx
            by_cases hxz : x = z; exact hxz ▸ mem_insert_self _ _
            by_cases hxS : x ∈ S
            · exfalso; have : x ∈ G.neighborFinset r₀ ∩ S := mem_inter.mpr ⟨hx, hxS⟩
              rw [card_eq_zero.mp hr₀S0] at this; exact notMem_empty x this
            exact mem_insert_of_mem (mem_erase.mpr ⟨hadj.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
              (hno ⟨r₀, hr₀z, hr₀nS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfr₀⟩⟩)
          have hzf : z ∉ (fib i_big).erase r₀ := fun h => (mem_filter.mp (mem_of_mem_erase h)).2.1.1 rfl
          have hc5 : (insert z ((fib i_big).erase r₀)).card = 5 := by rw [card_insert_of_notMem hzf, card_erase_of_mem hr₀, hfib5]
          have hdeg := hrest r₀ hr₀z; rw [← G.card_neighborFinset_eq_degree] at hdeg
          have heq := eq_of_subset_of_card_le hsub (by omega)
          by_cases hvr : v = r₀; exact Or.inl hvr
          exact Or.inr ((G.mem_neighborFinset r₀ v).mp (heq ▸ mem_insert_of_mem (mem_erase.mpr ⟨hvr, hv⟩)))
        obtain ⟨s_any, hs_any⟩ := card_pos.mp (by omega : 0 < S.card)
        let K := insert z (fib i_big)
        have hs_nK : s_any ∉ K := fun h => by
          rcases mem_insert.mp h with h1 | h2; exact hzS (h1 ▸ hs_any); exact (mem_filter.mp h2).2.1.2 hs_any
        have hr₀K : r₀ ∈ K := mem_insert_of_mem hr₀
        have hK_conn : (G.induce (K : Set V)).Connected := by
          rw [← Finset.insert_erase hr₀K]
          exact connected_insert_star G r₀ (K.erase r₀) fun t ht => by
            rcases mem_insert.mp (mem_erase.mp ht).2 with rfl | htf
            · exact hr₀_z.symm
            · exact (hr₀_dom t htf).resolve_left (mem_erase.mp ht).1
        obtain ⟨a₀, ha₀K, b₀, hb₀K, ha₀b₀⟩ :=
          exists_edge_leaving_k1 G hConn K ⟨r₀, mem_insert_of_mem hr₀⟩ ⟨s_any, mem_sdiff.mpr ⟨mem_univ s_any, hs_nK⟩⟩
        have hb₀_S_reach : ∃ s₀ ∈ S, (b₀ ∈ S → s₀ = b₀) ∧ (b₀ ∉ S → G.Adj b₀ s₀) := by
          rcases hpart b₀ with rfl | hb₀S | ⟨j, hb₀j⟩
          · exact absurd (mem_insert_self _ _) hb₀K
          · exact ⟨b₀, hb₀S, fun _ => rfl, fun h => absurd hb₀S h⟩
          · have hji : j ≠ i_big := fun h => hb₀K (mem_insert_of_mem (h ▸ hb₀j))
            have hj2 : (fib j).card ≤ 2 := hoth_le2 j hji
            have hpos : 0 < (G.neighborFinset b₀ ∩ S).card := by have := (hdegS_lb j b₀ hb₀j).1; have hu := card_le_card (inter_subset_right : G.neighborFinset b₀ ∩ S ⊆ S); omega
            obtain ⟨s, hs⟩ := card_pos.mp hpos
            exact ⟨s, (mem_inter.mp hs).2, fun h => absurd h (mem_filter.mp hb₀j).2.1.2,
              fun _ => (G.mem_neighborFinset b₀ s).mp (mem_inter.mp hs).1⟩
        obtain ⟨s₀, hs₀S, hb₀_eq, hb₀_adj⟩ := hb₀_S_reach
        obtain ⟨S_rem, hS_rem_sub, hS_rem_c⟩ := Finset.exists_subset_card_eq (by rw [card_erase_of_mem hs₀S, hScard]; omega : 2 ≤ (S.erase s₀).card)
        let S' := insert s₀ S_rem
        have hS'sub : S' ⊆ S := insert_subset hs₀S (hS_rem_sub.trans (erase_subset _ _))
        have hS'c : S'.card = 3 := by rw [card_insert_of_notMem (fun h => (mem_erase.mp (hS_rem_sub h)).1 rfl), hS_rem_c]
        let Dbase := insert a₀ ({r₀} : Finset V)
        have hDb_c : Dbase.card ≤ 2 := by have := card_insert_le a₀ ({r₀} : Finset V); rw [card_singleton] at this; omega
        have hDb_conn : (G.induce (Dbase : Set V)).Connected := by
          dsimp only [Dbase]
          by_cases har : a₀ = r₀
          · rw [har]
            rw [show ({r₀, r₀} : Finset V) = ({r₀} : Finset V) from by simp]
            exact connected_insert_star G r₀ ∅ (fun _ h => absurd h (notMem_empty _))
          · have h_edge : G.Adj a₀ r₀ := by
              rcases mem_insert.mp ha₀K with rfl | haf
              · exact hr₀_z
              · exact ((hr₀_dom a₀ haf).resolve_left har).symm
            exact isConnectedSet_to_induce_s5 G (isConnectedSet_pair_s5 G h_edge)
        by_cases hbS : b₀ ∈ S
        · let D := insert w₁ Dbase ∪ S'
          have hD_c : D.card ≤ 6 := by
            dsimp only [D]
            have h1 := card_union_le (insert w₁ Dbase) S'
            have h2 := card_insert_le w₁ Dbase
            omega
          have hs₀_eq : s₀ = b₀ := hb₀_eq hbS
          have hD_conn : (G.induce (D : Set V)).Connected := by
            have h_to_w1 : ∀ x ∈ D, ReachIn G D x w₁ := fun x hx => by
              have hw1D : w₁ ∈ D := mem_union_left _ (mem_insert_self _ _)
              have hsD : s₀ ∈ D := mem_union_right _ (mem_insert_self _ _)
              have haD : a₀ ∈ D := mem_union_left _ (mem_insert_of_mem (mem_insert_self _ _))
              have hDb_sub : Dbase ⊆ D := subset_union_left.trans' (subset_insert _ _)
              rcases mem_union.mp hx with hx1 | hxS
              · rcases mem_insert.mp hx1 with rfl | hx2; exact reachIn_refl hw1D
                exact reachIn_trans (reachIn_mono hDb_sub (reachIn_of_induce hDb_conn hx2 (mem_insert_self _ _)))
                  (reachIn_trans ⟨SimpleGraph.Walk.cons (hs₀_eq ▸ ha₀b₀) SimpleGraph.Walk.nil,
                    fun y hy => by simp at hy; rcases hy with rfl | rfl; exact haD; exact hsD⟩
                    ⟨SimpleGraph.Walk.cons (hw₁_S s₀ hs₀S).symm SimpleGraph.Walk.nil,
                      fun y hy => by simp at hy; rcases hy with rfl | rfl; exact hsD; exact hw1D⟩)
              · exact ⟨SimpleGraph.Walk.cons (hw₁_S x (hS'sub hxS)).symm SimpleGraph.Walk.nil,
                  fun y hy => by simp at hy; rcases hy with rfl | rfl; exact mem_union_right _ hxS; exact hw1D⟩
            exact isConnectedSet_to_induce_s5 G ⟨⟨w₁, mem_union_left _ (mem_insert_self _ _)⟩,
              fun x hx y hy => reachIn_trans (h_to_w1 x hx) (reachIn_symm (h_to_w1 y hy))⟩
          let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
          have hUncov_0 : Uncov = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
            have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
            have hr₀D : r₀ ∈ D := mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
            have hw₁D : w₁ ∈ D := mem_union_left _ (mem_insert_self _ _)
            rcases hpart v with rfl | hvS | ⟨j, hvj⟩
            · exact hvno r₀ hr₀D hr₀_z.symm
            · exact hvno w₁ hw₁D (hw₁_S v hvS)
            · by_cases hj : j = i_big
              · rcases hr₀_dom v (hj ▸ hvj) with rfl | hrv; exact hvnotD hr₀D; exact hvno r₀ hr₀D hrv
              · have hj2 : (fib j).card ≤ 2 := hoth_le2 j hj
                have := (hdegS_lb j v hvj).1
                obtain ⟨s, hsS', hsv⟩ := hS_sub_cov S' hS'sub v (by omega)
                exact hvno s (mem_union_right _ hsS') hsv
          have habs := cds_absorption G hConn D ⟨w₁, mem_union_left _ (mem_insert_self _ _)⟩ hD_conn
          have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by rw [hUncov_0, card_empty]; omega
          have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
          push_cast at h10r
          have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
          linarith
        · let D := insert w₁ (insert b₀ Dbase) ∪ S'
          have hD_c : D.card ≤ 7 := by
            dsimp only [D]
            have h1 := card_union_le (insert w₁ (insert b₀ Dbase)) S'
            have h2 := card_insert_le w₁ (insert b₀ Dbase)
            have h3 := card_insert_le b₀ Dbase
            omega
          have hD_conn : (G.induce (D : Set V)).Connected := by
            have h_to_w1 : ∀ x ∈ D, ReachIn G D x w₁ := fun x hx => by
              have hw1D : w₁ ∈ D := mem_union_left _ (mem_insert_self _ _)
              have hbD : b₀ ∈ D := mem_union_left _ (mem_insert_of_mem (mem_insert_self _ _))
              have hsD : s₀ ∈ D := mem_union_right _ (mem_insert_self _ _)
              have hDb_sub : insert b₀ Dbase ⊆ D := subset_union_left.trans' (subset_insert _ _)
              rcases mem_union.mp hx with hx1 | hxS
              · rcases mem_insert.mp hx1 with rfl | hx2; exact reachIn_refl hw1D
                exact reachIn_trans (reachIn_mono hDb_sub (reachIn_of_induce
                  (connected_insert_of_adj G Dbase hDb_conn b₀ a₀ (mem_insert_self _ _) ha₀b₀) hx2 (mem_insert_self _ _)))
                  (reachIn_trans ⟨SimpleGraph.Walk.cons (hb₀_adj hbS) SimpleGraph.Walk.nil,
                    fun y hy => by simp at hy; rcases hy with rfl | rfl; exact hbD; exact hsD⟩
                    ⟨SimpleGraph.Walk.cons (hw₁_S s₀ hs₀S).symm SimpleGraph.Walk.nil,
                      fun y hy => by simp at hy; rcases hy with rfl | rfl; exact hsD; exact hw1D⟩)
              · exact ⟨SimpleGraph.Walk.cons (hw₁_S x (hS'sub hxS)).symm SimpleGraph.Walk.nil,
                  fun y hy => by simp at hy; rcases hy with rfl | rfl; exact mem_union_right _ hxS; exact hw1D⟩
            exact isConnectedSet_to_induce_s5 G ⟨⟨w₁, mem_union_left _ (mem_insert_self _ _)⟩,
              fun x hx y hy => reachIn_trans (h_to_w1 x hx) (reachIn_symm (h_to_w1 y hy))⟩
          let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
          have hUncov_0 : Uncov = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
            have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
            have hr₀D : r₀ ∈ D := mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
            have hw₁D : w₁ ∈ D := mem_union_left _ (mem_insert_self _ _)
            rcases hpart v with rfl | hvS | ⟨j, hvj⟩
            · exact hvno r₀ hr₀D hr₀_z.symm
            · exact hvno w₁ hw₁D (hw₁_S v hvS)
            · by_cases hj : j = i_big
              · rcases hr₀_dom v (hj ▸ hvj) with rfl | hrv; exact hvnotD hr₀D; exact hvno r₀ hr₀D hrv
              · have hj2 : (fib j).card ≤ 2 := hoth_le2 j hj
                have := (hdegS_lb j v hvj).1
                obtain ⟨s, hsS', hsv⟩ := hS_sub_cov S' hS'sub v (by omega)
                exact hvno s (mem_union_right _ hsS') hsv
          have habs := cds_absorption G hConn D ⟨w₁, mem_union_left _ (mem_insert_self _ _)⟩ hD_conn
          have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by rw [hUncov_0, card_empty]; omega
          have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
          push_cast at h10r
          have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
          linarith
      · push Not at hex_r0
        by_cases hex_wz : ∃ j ∈ S1, ∃ w ∈ fib j, G.Adj z w
        · obtain ⟨j, hjS1, w, hw, hzw⟩ := hex_wz
          let D := insert w S
          have hD_c : D.card = 6 := by rw [card_insert_of_notMem (mem_filter.mp hw).2.1.2, hScard]
          have hD_conn : (G.induce (D : Set V)).Connected := connected_insert_star G w S (hsing_S j hjS1 w hw)
          let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
          have hUncov_0 : Uncov = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
            have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
            rcases hpart v with rfl | hvS | ⟨j', hvj'⟩
            · exact hvno w (mem_insert_self _ _) hzw.symm
            · exact hvnotD (mem_insert_of_mem hvS)
            · have hpos : 0 < (G.neighborFinset v ∩ S).card := by
                by_cases hji : j' = i_big; exact Nat.pos_of_ne_zero (hex_r0 v (hji ▸ hvj'))
                have := (hdegS_lb j' v hvj').1; have := hoth_le2 j' hji; omega
              obtain ⟨s, hs⟩ := card_pos.mp hpos
              exact hvno s (mem_insert_of_mem (mem_inter.mp hs).2) ((G.mem_neighborFinset v s).mp (mem_inter.mp hs).1).symm
          have habs := cds_absorption G hConn D ⟨w, mem_insert_self _ _⟩ hD_conn
          have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by rw [hUncov_0, card_empty]; omega
          have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
          push_cast at h10r
          have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
          linarith
        · obtain ⟨u, hu_z⟩ := card_pos.mp (by
            by_contra h0
            obtain ⟨s₀, hs₀S⟩ := card_pos.mp (by omega : 0 < S.card)
            obtain ⟨wk⟩ := hConn z s₀
            cases wk with
            | nil => exact hzS hs₀S
            | @cons _ y _ hadj _ => exact h0 (card_pos.mpr ⟨y, (G.mem_neighborFinset z y).mpr hadj⟩) :
            0 < (G.neighborFinset z).card)
          have hzu : G.Adj z u := (G.mem_neighborFinset z u).mp hu_z
          rcases hpart u with rfl | huS | ⟨j₀, huj₀⟩
          · exact absurd hzu (G.irrefl)
          · let D := insert w₁ S
            have hD_c : D.card = 6 := by rw [card_insert_of_notMem (mem_filter.mp hw₁).2.1.2, hScard]
            have hD_conn : (G.induce (D : Set V)).Connected := connected_insert_star G w₁ S hw₁_S
            let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
            have hUncov_0 : Uncov = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
              have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
              rcases hpart v with rfl | hvS | ⟨j', hvj'⟩
              · exact hvno u (mem_insert_of_mem huS) hzu.symm
              · exact hvnotD (mem_insert_of_mem hvS)
              · have hpos : 0 < (G.neighborFinset v ∩ S).card := by
                  by_cases hji : j' = i_big; exact Nat.pos_of_ne_zero (hex_r0 v (hji ▸ hvj'))
                  have := (hdegS_lb j' v hvj').1; have := hoth_le2 j' hji; omega
                obtain ⟨s, hs⟩ := card_pos.mp hpos
                exact hvno s (mem_insert_of_mem (mem_inter.mp hs).2) ((G.mem_neighborFinset v s).mp (mem_inter.mp hs).1).symm
            have habs := cds_absorption G hConn D ⟨w₁, mem_insert_self _ _⟩ hD_conn
            have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by rw [hUncov_0, card_empty]; omega
            have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
            push_cast at h10r
            have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
            linarith
          · have hpos_u : 0 < (G.neighborFinset u ∩ S).card := by
              by_cases hji : j₀ = i_big; exact Nat.pos_of_ne_zero (hex_r0 u (hji ▸ huj₀))
              have := (hdegS_lb j₀ u huj₀).1; have := hoth_le2 j₀ hji; omega
            obtain ⟨s₀, hs₀⟩ := card_pos.mp hpos_u
            have hs₀S := (mem_inter.mp hs₀).2
            have hus₀ := (G.mem_neighborFinset u s₀).mp (mem_inter.mp hs₀).1
            let D := insert u (insert w₁ S)
            have hD_c : D.card ≤ 7 := (card_insert_le _ _).trans (Nat.succ_le_succ (by rw [card_insert_of_notMem (mem_filter.mp hw₁).2.1.2, hScard]))
            have hD_conn : (G.induce (D : Set V)).Connected :=
              connected_insert_of_adj G (insert w₁ S) (connected_insert_star G w₁ S hw₁_S) u s₀ (mem_insert_of_mem hs₀S) hus₀.symm
            let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
            have hUncov_0 : Uncov = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
              have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
              rcases hpart v with rfl | hvS | ⟨j', hvj'⟩
              · exact hvno u (mem_insert_self _ _) hzu.symm
              · exact hvnotD (mem_insert_of_mem (mem_insert_of_mem hvS))
              · have hpos : 0 < (G.neighborFinset v ∩ S).card := by
                  by_cases hji : j' = i_big; exact Nat.pos_of_ne_zero (hex_r0 v (hji ▸ hvj'))
                  have := (hdegS_lb j' v hvj').1; have := hoth_le2 j' hji; omega
                obtain ⟨s, hs⟩ := card_pos.mp hpos
                exact hvno s (mem_insert_of_mem (mem_insert_of_mem (mem_inter.mp hs).2)) ((G.mem_neighborFinset v s).mp (mem_inter.mp hs).1).symm
            have habs := cds_absorption G hConn D ⟨w₁, mem_insert_of_mem (mem_insert_self _ _)⟩ hD_conn
            have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by rw [hUncov_0, card_empty]; omega
            have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
            push_cast at h10r
            have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
            linarith
    · push Not at hex_2
      have hall1 : ∀ j ≠ i_big, (fib j).card = 1 := fun j hj => by have := hfib_pos j; have := hoth_le2 j hj; have := hex_2 j hj; omega
      have hfib_eq : (fib i_big).card = Δ - 1 := by
        have hsp := add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i_big)
        have hc5 : ∑ t ∈ Finset.univ.erase i_big, (fib t).card = 5 := by
          calc ∑ t ∈ Finset.univ.erase i_big, (fib t).card = ∑ _t ∈ Finset.univ.erase i_big, 1 := sum_congr rfl fun t ht => hall1 t (mem_erase.mp ht).1
            _ = 5 := by rw [sum_const, card_erase_of_mem (mem_univ i_big), card_univ, Fintype.card_fin]; norm_num
        omega
      have hsing_S' : ∀ j ≠ i_big, ∀ w ∈ fib j, ∀ s ∈ S, G.Adj w s := fun j hj w hw s hs => by
        obtain ⟨⟨hwz, hwS⟩, hfw⟩ := (mem_filter.mp hw).2
        have hj1 : (fib j).card = 1 := hall1 j hj
        by_cases hwz_adj : G.Adj z w
        · -- w ~ z : the singleton misses (at most) one vertex of S; build a size-Δ CDS
          have hfib_j_eq : fib j = {w} :=
            (eq_of_subset_of_card_le (singleton_subset_iff.mpr hw) (by rw [hj1, card_singleton])).symm
          have hNw_sub : G.neighborFinset w ⊆ insert z S := fun x hx => by
            have hadj := (G.mem_neighborFinset w x).mp hx
            by_cases hxz : x = z; exact hxz ▸ mem_insert_self _ _
            by_cases hxS : x ∈ S; exact mem_insert_of_mem hxS
            exfalso
            have hxi : x ∈ fib j := mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
              (hno ⟨w, hwz, hwS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfw⟩
            rw [hfib_j_eq, mem_singleton] at hxi
            exact hadj.ne hxi.symm
          have hNw_eq : G.neighborFinset w = insert z (G.neighborFinset w ∩ S) := by
            apply Finset.Subset.antisymm
            · intro x hx
              rcases mem_insert.mp (hNw_sub hx) with hxz | hxS
              · rw [hxz]; exact mem_insert_self _ _
              · exact mem_insert_of_mem (mem_inter.mpr ⟨hx, hxS⟩)
            · intro x hx
              rcases mem_insert.mp hx with hxz | hxint
              · rw [hxz]; exact (G.mem_neighborFinset w z).mpr hwz_adj.symm
              · exact (mem_inter.mp hxint).1
          have hz_nint : z ∉ G.neighborFinset w ∩ S := fun h => hzS (mem_inter.mp h).2
          have hcard_int : (G.neighborFinset w ∩ S).card = G.degree w - 1 := by
            have hc := congrArg Finset.card hNw_eq
            rw [card_insert_of_notMem hz_nint, G.card_neighborFinset_eq_degree] at hc
            omega
          have hdegw : 5 ≤ G.degree w := hrest w hwz
          have hS_int_bounds : 4 ≤ (G.neighborFinset w ∩ S).card ∧ (G.neighborFinset w ∩ S).card ≤ 5 := by
            constructor
            · have hb := (hdegS_lb j w hw).1; rw [hj1] at hb; omega
            · exact (card_le_card (inter_subset_right : G.neighborFinset w ∩ S ⊆ S)).trans (by omega)
          have hwS_full : (G.neighborFinset w ∩ S).card = 5 := by
            by_contra hne5
            have hS_int4 : (G.neighborFinset w ∩ S).card = 4 := by omega
            have hsdiff : 0 < (S \ (G.neighborFinset w ∩ S)).card := by
              rw [card_sdiff_of_subset (inter_subset_right : G.neighborFinset w ∩ S ⊆ S), hS_int4, hScard]; omega
            obtain ⟨s_star, hs_star⟩ := card_pos.mp hsdiff
            have hs_starS : s_star ∈ S := (mem_sdiff.mp hs_star).1
            have hs_star_nw : s_star ∉ G.neighborFinset w := fun h =>
              (mem_sdiff.mp hs_star).2 (mem_inter.mpr ⟨h, hs_starS⟩)
            let U : Finset V := S.erase s_star
            have hU_card : U.card = 4 := by rw [card_erase_of_mem hs_starS, hScard]
            have hNw_int_eq : G.neighborFinset w ∩ S = U := by
              have hsub : G.neighborFinset w ∩ S ⊆ U := fun x hx =>
                mem_erase.mpr ⟨fun h => hs_star_nw (h ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩
              exact eq_of_subset_of_card_le hsub (by rw [hS_int4, hU_card])
            have hNw_eq2 : G.neighborFinset w = insert z U := by rw [hNw_eq, hNw_int_eq]
            have hwU : ∀ u ∈ U, G.Adj w u := fun u hu =>
              (G.mem_neighborFinset w u).mp (hNw_eq2.symm ▸ mem_insert_of_mem hu)
            have hwz_adj' : G.Adj w z := hwz_adj.symm
            have hS_fib_disj : Disjoint S (fib i_big) := Finset.disjoint_left.mpr fun x hxS hxF =>
              (Finset.disjoint_left.mp hdisj_zS) (mem_biUnion.mpr ⟨i_big, mem_univ i_big, hxF⟩) (mem_insert_of_mem hxS)
            have close_cds : ∀ D : Finset V, D.Nonempty → D.card ≤ Δ → (G.induce (D : Set V)).Connected →
                (∀ v, v ∈ D ∨ ∃ d ∈ D, G.Adj d v) → False := fun D hDne hDc hDconn hDdom => by
              let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
              have hUncov_0 : Uncov = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
                have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2
                have hvno := (mem_filter.mp hv).2
                rcases hDdom v with hvD | ⟨d, hdD, hdv⟩
                · exact hvnotD hvD
                · exact hvno d hdD hdv
              have habs := cds_absorption G hConn D hDne hDconn
              have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by rw [hUncov_0, card_empty]; omega
              have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
              push_cast at h10r
              have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
              linarith
            let A : Finset V := insert z (insert w U)
            have hzA : z ∈ A := by dsimp only [A]; exact mem_insert_self _ _
            have hwA : w ∈ A := by dsimp only [A]; exact mem_insert_of_mem (mem_insert_self _ _)
            have hU_sub_A : U ⊆ A := by dsimp only [A]; intro u hu; exact mem_insert_of_mem (mem_insert_of_mem hu)
            have hA_conn : (G.induce (A : Set V)).Connected := by
              dsimp only [A]
              exact connected_insert_of_adj G (insert w U) (connected_insert_star G w U hwU) z w
                (mem_insert_self w U) hwz_adj'
            by_cases hΔ7 : Δ = 7
            · exact sock_d7 fib hfib_disj hunion_eq hdisj_zS hsum_fib hpart hfib_pos hdegS_lb hfull_of_S5 hS_sub_cov hex_i1 i_big hfib_big hΔ67 S1 hS1_ge4 hoth_le2 hex_2 hall1 hfib_eq j hj w hw s hs hwz hwS ⟨_, hfw⟩ hj1 hwz_adj hfib_j_eq hNw_sub hNw_eq hz_nint hcard_int hdegw hS_int_bounds hne5 hS_int4 hsdiff s_star hs_star hs_starS hs_star_nw U hU_card hNw_int_eq hNw_eq2 hwU hwz_adj' hS_fib_disj close_cds A hzA hwA hU_sub_A hA_conn hΔ7
            · -- Δ = 6 (fib i_big = 5)
              have hfib6 : Δ = 6 := by omega
              have hfib5 : (fib i_big).card = 5 := by rw [hfib_eq, hfib6]
              have hS_eq : S = insert s_star U := (Finset.insert_erase hs_starS).symm
              have hU_sub_S : U ⊆ S := fun t ht => (mem_erase.mp ht).2
              -- every big-fibre vertex hits S, or is z-universal in the big fibre
              have hfib_hit : ∀ u ∈ fib i_big, (∃ t ∈ S, G.Adj u t) ∨
                  (G.Adj z u ∧ ∀ u' ∈ fib i_big, u' ≠ u → G.Adj u u') := by
                intro u huF
                by_cases huS : ∃ t ∈ S, G.Adj u t
                · exact Or.inl huS
                · right
                  obtain ⟨⟨huz_ne, huS_ne⟩, hfu⟩ := (mem_filter.mp huF).2
                  have huz : G.Adj z u := by
                    by_contra hnz
                    have hb := (hdegS_lb i_big u huF).2 hnz
                    rw [hfib5] at hb
                    have h0 : (G.neighborFinset u ∩ S).card = 0 := by
                      rw [Finset.card_eq_zero]
                      apply eq_empty_iff_forall_notMem.mpr
                      intro t ht; exact huS ⟨t, (mem_inter.mp ht).2, (G.mem_neighborFinset u t).mp (mem_inter.mp ht).1⟩
                    omega
                  refine ⟨huz, fun u' hu'F hu'ne => ?_⟩
                  have hsub : G.neighborFinset u ⊆ (fib i_big).erase u ∪ {z} := fun x hx => by
                    have hux := (G.mem_neighborFinset u x).mp hx
                    by_cases hxz : x = z; exact mem_union_right _ (mem_singleton.mpr hxz)
                    by_cases hxS : x ∈ S
                    · exfalso; exact huS ⟨x, hxS, hux⟩
                    · exact mem_union_left _ (mem_erase.mpr ⟨hux.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
                        (hno ⟨u, huz_ne, huS_ne⟩ ⟨x, hxz, hxS⟩ hux).symm.trans hfu⟩⟩)
                  have hle : ((fib i_big).erase u ∪ {z}).card ≤ (G.neighborFinset u).card := by
                    have h1 := card_union_le ((fib i_big).erase u) ({z} : Finset V)
                    rw [card_erase_of_mem huF, hfib5, card_singleton] at h1
                    have hdeg := hrest u huz_ne
                    rw [← G.card_neighborFinset_eq_degree] at hdeg
                    omega
                  have heq := eq_of_subset_of_card_le hsub hle
                  have hu'er : u' ∈ (fib i_big).erase u := mem_erase.mpr ⟨hu'ne, hu'F⟩
                  have hu'N : u' ∈ G.neighborFinset u := heq ▸ mem_union_left _ hu'er
                  exact (G.mem_neighborFinset u u').mp hu'N
              -- singletons hit ≥3 vertices of U, and still hit after dropping 1 or 2
              have hsing_U3 : ∀ {i}, i ≠ i_big → ∀ v ∈ fib i, 3 ≤ (G.neighborFinset v ∩ U).card :=
                fun {i} hii v hvi => by
                  have hb := (hdegS_lb i v hvi).1
                  have hi1 : (fib i).card = 1 := hall1 i hii
                  have hsub : G.neighborFinset v ∩ U = (G.neighborFinset v ∩ S).erase s_star := by
                    ext x; simp only [mem_inter, mem_erase, U]; tauto
                  rw [hsub]
                  by_cases hs0 : s_star ∈ G.neighborFinset v ∩ S
                  · rw [card_erase_of_mem hs0]; omega
                  · rw [erase_eq_of_notMem hs0]; omega
              have hsing_U_drop1 : ∀ {i}, i ≠ i_big → ∀ v ∈ fib i, ∀ s' ∈ U,
                  0 < (G.neighborFinset v ∩ (U.erase s')).card :=
                fun {i} hii v hvi s' hs'U => by
                  have h3 := hsing_U3 hii v hvi
                  have hsub : G.neighborFinset v ∩ (U.erase s') = (G.neighborFinset v ∩ U).erase s' := by
                    ext x; simp only [mem_inter, mem_erase]; tauto
                  rw [hsub]
                  by_cases hs0 : s' ∈ G.neighborFinset v ∩ U
                  · rw [card_erase_of_mem hs0]; omega
                  · rw [erase_eq_of_notMem hs0]; omega
              have hsing_U_drop2 : ∀ {i}, i ≠ i_big → ∀ v ∈ fib i, ∀ s' ∈ U, ∀ s'' ∈ U, s' ≠ s'' →
                  0 < (G.neighborFinset v ∩ ((U.erase s').erase s'')).card :=
                fun {i} hii v hvi s' hs'U s'' hs''U hne => by
                  have h3 := hsing_U3 hii v hvi
                  have hsub : G.neighborFinset v ∩ ((U.erase s').erase s'') = ((G.neighborFinset v ∩ U).erase s').erase s'' := by
                    ext x; simp only [mem_inter, mem_erase]; tauto
                  rw [hsub]
                  have h1 : (G.neighborFinset v ∩ U).card - 1 ≤ ((G.neighborFinset v ∩ U).erase s').card := by
                    by_cases hs1 : s' ∈ G.neighborFinset v ∩ U
                    · rw [card_erase_of_mem hs1]
                    · rw [erase_eq_of_notMem hs1]; omega
                  have h2 : ((G.neighborFinset v ∩ U).erase s').card - 1 ≤ (((G.neighborFinset v ∩ U).erase s').erase s'').card := by
                    by_cases hs2 : s'' ∈ (G.neighborFinset v ∩ U).erase s'
                    · rw [card_erase_of_mem hs2]
                    · rw [erase_eq_of_notMem hs2]; omega
                  omega
              by_cases hstar_A : ∃ a ∈ A, G.Adj s_star a
              · -- Case 1: s_star ~ A
                by_cases hs_star_U : ∃ u' ∈ U, G.Adj s_star u'
                · -- 1a: s_star ~ U
                  by_cases hall_S : ∀ u ∈ fib i_big, ∃ t ∈ S, G.Adj u t
                  · -- no Z vertex: D = {w} ∪ S
                    let D : Finset V := insert w S
                    have hD_c : D.card ≤ Δ := by
                      dsimp only [D]
                      have h1 := card_insert_le w S
                      omega
                    have hD_conn : (G.induce (D : Set V)).Connected := by
                      dsimp only [D]
                      rw [hS_eq, Finset.insert_comm]
                      obtain ⟨u', hu'U, hsu'⟩ := hs_star_U
                      exact connected_insert_of_adj G (insert w U) (connected_insert_star G w U hwU)
                        s_star u' (mem_insert_of_mem hu'U) hsu'.symm
                    have hwD : w ∈ D := by dsimp only [D]; exact mem_insert_self _ _
                    have hS_sub_D : S ⊆ D := by dsimp only [D]; intro t ht; exact mem_insert_of_mem ht
                    have hDdom : ∀ v, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := fun v => by
                      rcases hpart v with rfl | hvS | ⟨i, hvi⟩
                      · exact Or.inr ⟨w, hwD, hwz_adj'⟩
                      · exact Or.inl (hS_sub_D hvS)
                      · by_cases hii : i = i_big
                        · have hvi_big : v ∈ fib i_big := hii ▸ hvi
                          obtain ⟨t, htS, hvt⟩ := hall_S v hvi_big
                          exact Or.inr ⟨t, hS_sub_D htS, hvt.symm⟩
                        · have h3 := hsing_U3 hii v hvi
                          obtain ⟨t, ht⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset v ∩ U).card)
                          exact Or.inr ⟨t, hS_sub_D (hU_sub_S (mem_inter.mp ht).2), ((G.mem_neighborFinset v t).mp (mem_inter.mp ht).1).symm⟩
                    exact close_cds D ⟨w, hwD⟩ hD_c hD_conn hDdom
                  · -- ∃ Z vertex zz
                    push_neg at hall_S
                    obtain ⟨zz, hzzF, hzz_nS⟩ := hall_S
                    have hzz_nS' : ¬ ∃ t ∈ S, G.Adj zz t := fun h => by
                      rcases h with ⟨t, htS, hzt⟩; exact hzz_nS t htS hzt
                    have hzz := (hfib_hit zz hzzF).resolve_left hzz_nS'
                    obtain ⟨u₀, hu₀U, hsu₀⟩ := hs_star_U
                    have hU_erase_ne : 0 < (U.erase u₀).card := by rw [card_erase_of_mem hu₀U, hU_card]; omega
                    obtain ⟨s', hs'U⟩ := card_pos.mp hU_erase_ne
                    let D : Finset V := insert zz (insert z (insert w (U.erase s')))
                    have hD_c : D.card ≤ Δ := by
                      dsimp only [D]
                      have h1 := card_insert_le zz (insert z (insert w (U.erase s')))
                      have h2 := card_insert_le z (insert w (U.erase s'))
                      have h3 := card_insert_le w (U.erase s')
                      have h4 : (U.erase s').card ≤ 3 := by rw [card_erase_of_mem (mem_erase.mp hs'U).2, hU_card]
                      omega
                    have hD_conn : (G.induce (D : Set V)).Connected := by
                      dsimp only [D]
                      have hwU' : ∀ t ∈ U.erase s', G.Adj w t := fun t ht => hwU t (mem_erase.mp ht).2
                      have h0 := connected_insert_star G w (U.erase s') hwU'
                      have h1 := connected_insert_of_adj G (insert w (U.erase s')) h0 z w
                        (mem_insert_self w (U.erase s')) hwz_adj'
                      exact connected_insert_of_adj G (insert z (insert w (U.erase s'))) h1 zz z
                        (mem_insert_self z (insert w (U.erase s'))) hzz.1
                    have hzzD : zz ∈ D := by dsimp only [D]; exact mem_insert_self zz (insert z (insert w (U.erase s')))
                    have hzD : z ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_self z (insert w (U.erase s')))
                    have hwD : w ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self w (U.erase s')))
                    have hUer_sub_D : U.erase s' ⊆ D := by
                      dsimp only [D]; intro t ht; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem ht))
                    have hDdom : ∀ v, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := fun v => by
                      rcases hpart v with rfl | hvS | ⟨i, hvi⟩
                      · exact Or.inl hzD
                      · by_cases hvs : v = s_star
                        · have hu₀D : u₀ ∈ D := hUer_sub_D (mem_erase.mpr ⟨(mem_erase.mp hs'U).1.symm, hu₀U⟩)
                          exact Or.inr ⟨u₀, hu₀D, hvs ▸ hsu₀.symm⟩
                        · by_cases hvs' : v = s'
                          · exact Or.inr ⟨w, hwD, hvs' ▸ (hwU s' (mem_erase.mp hs'U).2)⟩
                          · exact Or.inl (hUer_sub_D (mem_erase.mpr ⟨hvs', mem_erase.mpr ⟨hvs, hvS⟩⟩))
                      · by_cases hii : i = i_big
                        · have hvi_big : v ∈ fib i_big := hii ▸ hvi
                          by_cases hvzz : v = zz
                          · exact Or.inl (hvzz ▸ hzzD)
                          · exact Or.inr ⟨zz, hzzD, hzz.2 v hvi_big hvzz⟩
                        · have h1 := hsing_U_drop1 hii v hvi s' (mem_erase.mp hs'U).2
                          obtain ⟨t, ht⟩ := card_pos.mp h1
                          exact Or.inr ⟨t, hUer_sub_D (mem_inter.mp ht).2, ((G.mem_neighborFinset v t).mp (mem_inter.mp ht).1).symm⟩
                    exact close_cds D ⟨zz, hzzD⟩ hD_c hD_conn hDdom
                · -- 1b: s_star ≁ U; from hstar_A get s_star ~ z
                  have hs_star_z : G.Adj s_star z := by
                    obtain ⟨a, haA, hsa⟩ := hstar_A
                    rcases mem_insert.mp haA with haz | hawU
                    · exact haz ▸ hsa
                    · rcases mem_insert.mp hawU with haw | haU
                      · exact False.elim (hs_star_nw ((G.mem_neighborFinset w s_star).mpr (haw ▸ hsa).symm))
                      · exact False.elim (hs_star_U ⟨a, haU, hsa⟩)
                  by_cases hB0 : ∀ u ∈ fib i_big, G.Adj z u ∨ ∃ s' ∈ U, G.Adj u s'
                  · -- no B vertex: D = A
                    let D : Finset V := A
                    have hD_c : D.card ≤ Δ := by
                      dsimp only [D, A]
                      have h1 := card_insert_le z (insert w U)
                      have h2 := card_insert_le w U
                      have h3 : U.card ≤ 4 := by rw [hU_card]
                      omega
                    have hD_conn : (G.induce (D : Set V)).Connected := by simpa [D] using hA_conn
                    have hzD : z ∈ D := by dsimp only [D]; exact hzA
                    have hwD : w ∈ D := by dsimp only [D]; exact hwA
                    have hU_sub_D : U ⊆ D := by dsimp only [D]; intro t ht; exact hU_sub_A ht
                    have hDdom : ∀ v, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := fun v => by
                      rcases hpart v with rfl | hvS | ⟨i, hvi⟩
                      · exact Or.inl hzD
                      · by_cases hvs : v = s_star
                        · exact Or.inr ⟨z, hzD, hvs ▸ hs_star_z.symm⟩
                        · exact Or.inl (hU_sub_D (mem_erase.mpr ⟨hvs, hvS⟩))
                      · by_cases hii : i = i_big
                        · have hvi_big : v ∈ fib i_big := hii ▸ hvi
                          rcases hB0 v hvi_big with hvz | ⟨s', hs'U, hvs'⟩
                          · exact Or.inr ⟨z, hzD, hvz⟩
                          · exact Or.inr ⟨s', hU_sub_D hs'U, hvs'.symm⟩
                        · have h3 := hsing_U3 hii v hvi
                          obtain ⟨t, ht⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset v ∩ U).card)
                          exact Or.inr ⟨t, hU_sub_D (mem_inter.mp ht).2, ((G.mem_neighborFinset v t).mp (mem_inter.mp ht).1).symm⟩
                    exact close_cds D ⟨z, hzD⟩ hD_c hD_conn hDdom
                  · -- ∃ B vertex b
                    push_neg at hB0
                    obtain ⟨b, hbF, hb_nz, hb_nU⟩ := hB0
                    have hb_sstar : G.Adj b s_star := by
                      rcases hfib_hit b hbF with ⟨t, htS, hbt⟩ | hbz
                      · have hts : t = s_star := by
                          by_cases hts0 : t = s_star; exact hts0
                          exfalso; exact hb_nU t (mem_erase.mpr ⟨hts0, htS⟩) hbt
                        exact hts ▸ hbt
                      · exact False.elim (hb_nz hbz.1)
                    have hb_univ : ∀ u ∈ fib i_big, u ≠ b → G.Adj b u := by
                      intro u huF hu_b
                      have hsub : G.neighborFinset b ⊆ (fib i_big).erase b ∪ {s_star} := fun x hx => by
                        have hbx := (G.mem_neighborFinset b x).mp hx
                        by_cases hxs : x = s_star; exact mem_union_right _ (mem_singleton.mpr hxs)
                        by_cases hxz : x = z; exact False.elim (hb_nz (hxz ▸ hbx.symm))
                        by_cases hxS : x ∈ S
                        · have hxU : x ∈ U := mem_erase.mpr ⟨hxs, hxS⟩
                          exact False.elim (hb_nU x hxU hbx)
                        · obtain ⟨⟨hbz, hbS⟩, hfb⟩ := (mem_filter.mp hbF).2
                          exact mem_union_left _ (mem_erase.mpr ⟨hbx.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
                            (hno ⟨b, hbz, hbS⟩ ⟨x, hxz, hxS⟩ hbx).symm.trans hfb⟩⟩)
                      have hle : ((fib i_big).erase b ∪ {s_star}).card ≤ (G.neighborFinset b).card := by
                        have h1 := card_union_le ((fib i_big).erase b) ({s_star} : Finset V)
                        rw [card_erase_of_mem hbF, hfib5, card_singleton] at h1
                        obtain ⟨⟨hbz, hbS⟩, hfb⟩ := (mem_filter.mp hbF).2
                        have hdeg := hrest b hbz
                        rw [← G.card_neighborFinset_eq_degree] at hdeg
                        omega
                      have heq := eq_of_subset_of_card_le hsub hle
                      have hu_er : u ∈ (fib i_big).erase b := mem_erase.mpr ⟨hu_b, huF⟩
                      have huN : u ∈ G.neighborFinset b := heq ▸ mem_union_left _ hu_er
                      exact (G.mem_neighborFinset b u).mp huN
                    have hU_pos : 0 < U.card := by rw [hU_card]; omega
                    obtain ⟨s', hs'U⟩ := card_pos.mp hU_pos
                    have hU_er_pos : 0 < (U.erase s').card := by rw [card_erase_of_mem hs'U, hU_card]; omega
                    obtain ⟨s'', hs''U⟩ := card_pos.mp hU_er_pos
                    have hs's'' : s' ≠ s'' := (mem_erase.mp hs''U).1.symm
                    let D : Finset V := insert b (insert s_star (insert z (insert w ((U.erase s').erase s''))))
                    have hD_c : D.card ≤ Δ := by
                      dsimp only [D]
                      have h1 := card_insert_le b (insert s_star (insert z (insert w ((U.erase s').erase s''))))
                      have h2 := card_insert_le s_star (insert z (insert w ((U.erase s').erase s'')))
                      have h3 := card_insert_le z (insert w ((U.erase s').erase s''))
                      have h4 := card_insert_le w ((U.erase s').erase s'')
                      have h5 : ((U.erase s').erase s'').card ≤ 2 := by
                        rw [card_erase_of_mem hs''U, card_erase_of_mem hs'U, hU_card]
                      omega
                    have hD_conn : (G.induce (D : Set V)).Connected := by
                      dsimp only [D]
                      have hwU' : ∀ t ∈ (U.erase s').erase s'', G.Adj w t := fun t ht =>
                        hwU t ((mem_erase.mp (mem_erase.mp ht).2).2)
                      have h0 := connected_insert_star G w ((U.erase s').erase s'') hwU'
                      have h1 := connected_insert_of_adj G (insert w ((U.erase s').erase s'')) h0 z w
                        (mem_insert_self w ((U.erase s').erase s'')) hwz_adj'
                      have h2 := connected_insert_of_adj G (insert z (insert w ((U.erase s').erase s''))) h1 s_star z
                        (mem_insert_self z (insert w ((U.erase s').erase s''))) hs_star_z.symm
                      exact connected_insert_of_adj G (insert s_star (insert z (insert w ((U.erase s').erase s'')))) h2 b s_star
                        (mem_insert_self s_star (insert z (insert w ((U.erase s').erase s'')))) hb_sstar.symm
                    have hbD : b ∈ D := by dsimp only [D]; exact mem_insert_self b (insert s_star (insert z (insert w ((U.erase s').erase s''))))
                    have hs_starD : s_star ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_self s_star (insert z (insert w ((U.erase s').erase s''))))
                    have hzD : z ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self z (insert w ((U.erase s').erase s''))))
                    have hwD : w ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self w ((U.erase s').erase s''))))
                    have hUer_sub_D : (U.erase s').erase s'' ⊆ D := by
                      dsimp only [D]; intro t ht; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem ht)))
                    have hDdom : ∀ v, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := fun v => by
                      rcases hpart v with rfl | hvS | ⟨i, hvi⟩
                      · exact Or.inl hzD
                      · by_cases hvs : v = s_star
                        · exact Or.inl (hvs ▸ hs_starD)
                        · by_cases hvs' : v = s'
                          · exact Or.inr ⟨w, hwD, hvs' ▸ (hwU s' hs'U)⟩
                          · by_cases hvs'' : v = s''
                            · exact Or.inr ⟨w, hwD, hvs'' ▸ (hwU s'' (mem_erase.mp hs''U).2)⟩
                            · exact Or.inl (hUer_sub_D (mem_erase.mpr ⟨hvs'', mem_erase.mpr ⟨hvs', mem_erase.mpr ⟨hvs, hvS⟩⟩⟩))
                      · by_cases hii : i = i_big
                        · have hvi_big : v ∈ fib i_big := hii ▸ hvi
                          by_cases hvb : v = b
                          · exact Or.inl (hvb ▸ hbD)
                          · exact Or.inr ⟨b, hbD, hb_univ v hvi_big hvb⟩
                        · have h1 := hsing_U_drop2 hii v hvi s' hs'U s'' (mem_erase.mp hs''U).2 hs's''
                          obtain ⟨t, ht⟩ := card_pos.mp h1
                          exact Or.inr ⟨t, hUer_sub_D (mem_inter.mp ht).2, ((G.mem_neighborFinset v t).mp (mem_inter.mp ht).1).symm⟩
                    exact close_cds D ⟨b, hbD⟩ hD_c hD_conn hDdom
              · -- Case 2: s_star ≁ A
                have hs_star_nz : ¬ G.Adj s_star z := by intro h; exact hstar_A ⟨z, hzA, h⟩
                have hs_star_nw : ¬ G.Adj s_star w := by intro h; exact hstar_A ⟨w, hwA, h⟩
                have hs_star_nU : ∀ u ∈ U, ¬ G.Adj s_star u := fun u hu => by intro h; exact hstar_A ⟨u, hU_sub_A hu, h⟩
                by_cases hstar_all_fib : ∀ x, G.Adj s_star x → x ∈ fib i_big
                · -- 2a: all s_star-neighbours lie in the big fibre
                  have hs_star_ne_z : s_star ≠ z := fun h => hzS (h ▸ hs_starS)
                  have hdeg_sstar := hrest s_star hs_star_ne_z
                  rw [← G.card_neighborFinset_eq_degree] at hdeg_sstar
                  have hN_sstar_sub : G.neighborFinset s_star ⊆ fib i_big := fun x hx =>
                    hstar_all_fib x ((G.mem_neighborFinset s_star x).mp hx)
                  have hN_sstar_eq : G.neighborFinset s_star = fib i_big :=
                    eq_of_subset_of_card_le hN_sstar_sub (by rw [hfib5]; omega)
                  have hstar_all_big : ∀ u ∈ fib i_big, G.Adj s_star u := fun u hu =>
                    (G.mem_neighborFinset s_star u).mp (hN_sstar_eq ▸ hu)
                  by_cases hex_uA : ∃ u ∈ fib i_big, G.Adj z u ∨ ∃ s' ∈ U, G.Adj u s'
                  · -- 2a(i): pick u₀ hitting {z}∪U; s_star dominates all of the big fibre
                    obtain ⟨u₀, hu₀F, hz_or_U⟩ := hex_uA
                    have hu₀_sstar : G.Adj s_star u₀ := hstar_all_big u₀ hu₀F
                    rcases hz_or_U with hu₀z | ⟨u₁, hu₁U, hu₀u₁⟩
                    · -- u₀ ~ z
                      have hU_pos : 0 < U.card := by rw [hU_card]; omega
                      obtain ⟨s', hs'U⟩ := card_pos.mp hU_pos
                      have hU_er_pos : 0 < (U.erase s').card := by rw [card_erase_of_mem hs'U, hU_card]; omega
                      obtain ⟨s'', hs''U⟩ := card_pos.mp hU_er_pos
                      let D : Finset V := insert s_star (insert u₀ (insert z (insert w ((U.erase s').erase s''))))
                      have hD_c : D.card ≤ Δ := by
                        dsimp only [D]
                        have h1 := card_insert_le s_star (insert u₀ (insert z (insert w ((U.erase s').erase s''))))
                        have h2 := card_insert_le u₀ (insert z (insert w ((U.erase s').erase s'')))
                        have h3 := card_insert_le z (insert w ((U.erase s').erase s''))
                        have h4 := card_insert_le w ((U.erase s').erase s'')
                        have h5 : ((U.erase s').erase s'').card ≤ 2 := by rw [card_erase_of_mem hs''U, card_erase_of_mem hs'U, hU_card]
                        omega
                      have hD_conn : (G.induce (D : Set V)).Connected := by
                        dsimp only [D]
                        have hwU' : ∀ t ∈ (U.erase s').erase s'', G.Adj w t := fun t ht => hwU t ((mem_erase.mp (mem_erase.mp ht).2).2)
                        have h0 := connected_insert_star G w ((U.erase s').erase s'') hwU'
                        have h1 := connected_insert_of_adj G (insert w ((U.erase s').erase s'')) h0 z w
                          (mem_insert_self w ((U.erase s').erase s'')) hwz_adj'
                        have h2 := connected_insert_of_adj G (insert z (insert w ((U.erase s').erase s''))) h1 u₀ z
                          (mem_insert_self z (insert w ((U.erase s').erase s''))) hu₀z
                        exact connected_insert_of_adj G (insert u₀ (insert z (insert w ((U.erase s').erase s'')))) h2 s_star u₀
                          (mem_insert_self u₀ (insert z (insert w ((U.erase s').erase s'')))) hu₀_sstar.symm
                      have hs_starD : s_star ∈ D := by dsimp only [D]; exact mem_insert_self _ _
                      have hu₀D : u₀ ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_self _ _)
                      have hzD : z ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
                      have hwD : w ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
                      have hUer_sub_D : (U.erase s').erase s'' ⊆ D := by
                        dsimp only [D]; intro t ht; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem ht)))
                      have hDdom : ∀ v, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := fun v => by
                        rcases hpart v with rfl | hvS | ⟨i, hvi⟩
                        · exact Or.inl hzD
                        · by_cases hvs : v = s_star
                          · exact Or.inl (hvs ▸ hs_starD)
                          · by_cases hvs' : v = s'
                            · exact Or.inr ⟨w, hwD, hvs' ▸ (hwU s' hs'U)⟩
                            · by_cases hvs'' : v = s''
                              · exact Or.inr ⟨w, hwD, hvs'' ▸ (hwU s'' (mem_erase.mp hs''U).2)⟩
                              · exact Or.inl (hUer_sub_D (mem_erase.mpr ⟨hvs'', mem_erase.mpr ⟨hvs', mem_erase.mpr ⟨hvs, hvS⟩⟩⟩))
                        · by_cases hii : i = i_big
                          · have hvi_big : v ∈ fib i_big := hii ▸ hvi
                            exact Or.inr ⟨s_star, hs_starD, hstar_all_big v hvi_big⟩
                          · have h1 := hsing_U_drop2 hii v hvi s' hs'U s'' (mem_erase.mp hs''U).2 ((mem_erase.mp hs''U).1.symm)
                            obtain ⟨t, ht⟩ := card_pos.mp h1
                            exact Or.inr ⟨t, hUer_sub_D (mem_inter.mp ht).2, ((G.mem_neighborFinset v t).mp (mem_inter.mp ht).1).symm⟩
                      exact close_cds D ⟨s_star, hs_starD⟩ hD_c hD_conn hDdom
                    · -- u₀ ~ u₁ ∈ U
                      have hU_er_pos : 0 < (U.erase u₁).card := by rw [card_erase_of_mem hu₁U, hU_card]; omega
                      obtain ⟨s', hs'U⟩ := card_pos.mp hU_er_pos
                      have hs'U' : s' ∈ U := (mem_erase.mp hs'U).2
                      have hs'ne_u₁ : s' ≠ u₁ := (mem_erase.mp hs'U).1
                      have hU_er2_pos : 0 < ((U.erase u₁).erase s').card := by rw [card_erase_of_mem hs'U, card_erase_of_mem hu₁U, hU_card]; omega
                      obtain ⟨s'', hs''U⟩ := card_pos.mp hU_er2_pos
                      have hs''U' : s'' ∈ U := (mem_erase.mp (mem_erase.mp hs''U).2).2
                      have hs''ne_s' : s'' ≠ s' := (mem_erase.mp hs''U).1
                      have hs''ne_u₁ : s'' ≠ u₁ := (mem_erase.mp (mem_erase.mp hs''U).2).1
                      have hs''_in_er_s' : s'' ∈ U.erase s' := mem_erase.mpr ⟨hs''ne_s', hs''U'⟩
                      have hu₁_er : u₁ ∈ (U.erase s').erase s'' := mem_erase.mpr ⟨hs''ne_u₁.symm, mem_erase.mpr ⟨hs'ne_u₁.symm, hu₁U⟩⟩
                      let D : Finset V := insert s_star (insert u₀ (insert z (insert w ((U.erase s').erase s''))))
                      have hD_c : D.card ≤ Δ := by
                        dsimp only [D]
                        have h1 := card_insert_le s_star (insert u₀ (insert z (insert w ((U.erase s').erase s''))))
                        have h2 := card_insert_le u₀ (insert z (insert w ((U.erase s').erase s'')))
                        have h3 := card_insert_le z (insert w ((U.erase s').erase s''))
                        have h4 := card_insert_le w ((U.erase s').erase s'')
                        have h5 : ((U.erase s').erase s'').card ≤ 2 := by rw [card_erase_of_mem hs''_in_er_s', card_erase_of_mem hs'U', hU_card]
                        omega
                      have hD_conn : (G.induce (D : Set V)).Connected := by
                        dsimp only [D]
                        have hwU' : ∀ t ∈ (U.erase s').erase s'', G.Adj w t := fun t ht => hwU t ((mem_erase.mp (mem_erase.mp ht).2).2)
                        have h0 := connected_insert_star G w ((U.erase s').erase s'') hwU'
                        have h1 := connected_insert_of_adj G (insert w ((U.erase s').erase s'')) h0 z w
                          (mem_insert_self w ((U.erase s').erase s'')) hwz_adj'
                        have hu₁D0 : u₁ ∈ insert z (insert w ((U.erase s').erase s'')) :=
                          mem_insert_of_mem (mem_insert_of_mem hu₁_er)
                        have h2 := connected_insert_of_adj G (insert z (insert w ((U.erase s').erase s''))) h1 u₀ u₁ hu₁D0 (hu₀u₁.symm)
                        exact connected_insert_of_adj G (insert u₀ (insert z (insert w ((U.erase s').erase s'')))) h2 s_star u₀
                          (mem_insert_self u₀ (insert z (insert w ((U.erase s').erase s'')))) hu₀_sstar.symm
                      have hs_starD : s_star ∈ D := by dsimp only [D]; exact mem_insert_self _ _
                      have hu₀D : u₀ ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_self _ _)
                      have hzD : z ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
                      have hwD : w ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
                      have hUer_sub_D : (U.erase s').erase s'' ⊆ D := by
                        dsimp only [D]; intro t ht; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem ht)))
                      have hDdom : ∀ v, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := fun v => by
                        rcases hpart v with rfl | hvS | ⟨i, hvi⟩
                        · exact Or.inl hzD
                        · by_cases hvs : v = s_star
                          · exact Or.inl (hvs ▸ hs_starD)
                          · by_cases hvs' : v = s'
                            · exact Or.inr ⟨w, hwD, hvs' ▸ (hwU s' hs'U')⟩
                            · by_cases hvs'' : v = s''
                              · exact Or.inr ⟨w, hwD, hvs'' ▸ (hwU s'' hs''U')⟩
                              · exact Or.inl (hUer_sub_D (mem_erase.mpr ⟨hvs'', mem_erase.mpr ⟨hvs', mem_erase.mpr ⟨hvs, hvS⟩⟩⟩))
                        · by_cases hii : i = i_big
                          · have hvi_big : v ∈ fib i_big := hii ▸ hvi
                            exact Or.inr ⟨s_star, hs_starD, hstar_all_big v hvi_big⟩
                          · have h1 := hsing_U_drop2 hii v hvi s' hs'U' s'' hs''U' hs''ne_s'.symm
                            obtain ⟨t, ht⟩ := card_pos.mp h1
                            exact Or.inr ⟨t, hUer_sub_D (mem_inter.mp ht).2, ((G.mem_neighborFinset v t).mp (mem_inter.mp ht).1).symm⟩
                      exact close_cds D ⟨s_star, hs_starD⟩ hD_c hD_conn hDdom
                  · -- 2a(ii): component
                    push_neg at hex_uA
                    let K : Finset V := insert s_star (fib i_big)
                    have hw_nK : w ∉ K := by
                      dsimp only [K]
                      intro h
                      rcases mem_insert.mp h with rfl | hwF
                      · exact hwS hs_starS
                      · exact (Finset.disjoint_left.mp (hfib_disj (mem_univ j) (mem_univ i_big) hj)) hw hwF
                    obtain ⟨a, haK, b, hbnK, hab⟩ :=
                      exists_edge_leaving_k1 G hConn K ⟨s_star, by dsimp only [K]; exact mem_insert_self _ _⟩
                        ⟨w, mem_sdiff.mpr ⟨mem_univ w, hw_nK⟩⟩
                    rcases mem_insert.mp haK with rfl | haF
                    · exact hbnK (by dsimp only [K]; exact mem_insert_of_mem (hstar_all_fib b hab))
                    · rcases hpart b with rfl | hbS | ⟨jb, hbjb⟩
                      · exact (hex_uA a haF).1 hab.symm
                      · by_cases hbs : b = s_star
                        · exact hbnK (by dsimp only [K]; exact hbs ▸ mem_insert_self _ _)
                        · have hbU : b ∈ U := mem_erase.mpr ⟨hbs, hbS⟩
                          exact (hex_uA a haF).2 b hbU hab
                      · by_cases hjb : jb = i_big
                        · exact hbnK (by dsimp only [K]; exact mem_insert_of_mem (hjb ▸ hbjb))
                        · exfalso
                          obtain ⟨⟨haz, haS⟩, hfa⟩ := (mem_filter.mp haF).2
                          obtain ⟨⟨hbz, hbS⟩, hfb⟩ := (mem_filter.mp hbjb).2
                          exact hjb (hfb.symm.trans ((hno ⟨a, haz, haS⟩ ⟨b, hbz, hbS⟩ hab).symm.trans hfa))
                · -- 2b: some s_star-neighbour lies outside the big fibre
                  push_neg at hstar_all_fib
                  obtain ⟨v, hsv, hv_nbig⟩ := hstar_all_fib
                  rcases hpart v with rfl | hvS | ⟨jv, hvjv⟩
                  · exact absurd hsv hs_star_nz
                  · by_cases hvs : v = s_star
                    · exact absurd (hvs ▸ hsv) (G.irrefl)
                    · have hvU : v ∈ U := mem_erase.mpr ⟨hvs, hvS⟩
                      exact absurd hsv (hs_star_nU v hvU)
                  · have hjv_ne : jv ≠ i_big := fun h => hv_nbig (h ▸ hvjv)
                    have hvs : G.Adj v s_star := hsv.symm
                    have hv_U_ge2 : 2 ≤ (G.neighborFinset v ∩ U).card := by
                      have hb := (hdegS_lb jv v hvjv).1
                      have hjv1 : (fib jv).card = 1 := hall1 jv hjv_ne
                      have hsstar_in : s_star ∈ G.neighborFinset v ∩ S := mem_inter.mpr ⟨(G.mem_neighborFinset v s_star).mpr hvs, hs_starS⟩
                      have hsub : G.neighborFinset v ∩ U = (G.neighborFinset v ∩ S).erase s_star := by
                        ext x; simp only [mem_inter, mem_erase, U]; tauto
                      rw [hsub, card_erase_of_mem hsstar_in]; omega
                    have hNvU_pos : 0 < (G.neighborFinset v ∩ U).card := by omega
                    obtain ⟨s₁, hs₁⟩ := card_pos.mp hNvU_pos
                    have hs₁U : s₁ ∈ U := (mem_inter.mp hs₁).2
                    have hvs₁ : G.Adj v s₁ := (G.mem_neighborFinset v s₁).mp (mem_inter.mp hs₁).1
                    have hNvU_er : 0 < ((G.neighborFinset v ∩ U).erase s₁).card := by rw [card_erase_of_mem hs₁]; omega
                    obtain ⟨s₂, hs₂⟩ := card_pos.mp hNvU_er
                    have hs₂U : s₂ ∈ U := (mem_inter.mp (mem_erase.mp hs₂).2).2
                    have hvs₂ : G.Adj v s₂ := (G.mem_neighborFinset v s₂).mp (mem_inter.mp (mem_erase.mp hs₂).2).1
                    have hs₁s₂ : s₁ ≠ s₂ := (mem_erase.mp hs₂).1.symm
                    have hsing_U2 : ∀ {i}, i ≠ i_big → ∀ u ∈ fib i, 0 < (G.neighborFinset u ∩ ({s₁, s₂} : Finset V)).card :=
                      fun {i} hii u hui => by
                        have h3 := hsing_U3 hii u hui
                        by_contra h0
                        have hsub : G.neighborFinset u ∩ U ⊆ U \ ({s₁, s₂} : Finset V) := fun s hs =>
                          mem_sdiff.mpr ⟨(mem_inter.mp hs).2, fun h => h0 (card_pos.mpr ⟨s, mem_inter.mpr ⟨(mem_inter.mp hs).1, h⟩⟩)⟩
                        have hsub12 : ({s₁, s₂} : Finset V) ⊆ U := by
                          intro t ht; rw [mem_insert] at ht; rcases ht with h | h
                          · exact h ▸ hs₁U
                          · rw [mem_singleton] at h; exact h ▸ hs₂U
                        have hle := card_le_card hsub
                        have hU_rem : (U \ ({s₁, s₂} : Finset V)).card = 2 := by
                          rw [card_sdiff_of_subset hsub12, hU_card, Finset.card_pair hs₁s₂]
                        omega
                    have hw12 : ∀ t ∈ ({s₁, s₂} : Finset V), G.Adj w t := fun t ht => by
                      rw [mem_insert] at ht; rcases ht with h | h
                      · exact h ▸ hwU s₁ hs₁U
                      · rw [mem_singleton] at h; exact h ▸ hwU s₂ hs₂U
                    by_cases hB : ∃ b ∈ fib i_big, ¬ G.Adj z b ∧ ∀ s' ∈ U, ¬ G.Adj b s'
                    · -- B ≠ ∅
                      obtain ⟨b, hbF, hb_nz, hb_nU⟩ := hB
                      have hb_sstar : G.Adj b s_star := by
                        rcases hfib_hit b hbF with ⟨t, htS, hbt⟩ | hbz
                        · have hts : t = s_star := by
                            by_cases hts0 : t = s_star; exact hts0
                            exfalso; exact hb_nU t (mem_erase.mpr ⟨hts0, htS⟩) hbt
                          exact hts ▸ hbt
                        · exact False.elim (hb_nz hbz.1)
                      have hb_univ : ∀ u ∈ fib i_big, u ≠ b → G.Adj b u := by
                        intro u huF hu_b
                        have hsub : G.neighborFinset b ⊆ (fib i_big).erase b ∪ {s_star} := fun x hx => by
                          have hbx := (G.mem_neighborFinset b x).mp hx
                          by_cases hxs : x = s_star; exact mem_union_right _ (mem_singleton.mpr hxs)
                          by_cases hxz : x = z; exact False.elim (hb_nz (hxz ▸ hbx.symm))
                          by_cases hxS : x ∈ S
                          · have hxU : x ∈ U := mem_erase.mpr ⟨hxs, hxS⟩
                            exact False.elim (hb_nU x hxU hbx)
                          · obtain ⟨⟨hbz, hbS⟩, hfb⟩ := (mem_filter.mp hbF).2
                            exact mem_union_left _ (mem_erase.mpr ⟨hbx.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
                              (hno ⟨b, hbz, hbS⟩ ⟨x, hxz, hxS⟩ hbx).symm.trans hfb⟩⟩)
                        have hle : ((fib i_big).erase b ∪ {s_star}).card ≤ (G.neighborFinset b).card := by
                          have h1 := card_union_le ((fib i_big).erase b) ({s_star} : Finset V)
                          rw [card_erase_of_mem hbF, hfib5, card_singleton] at h1
                          obtain ⟨⟨hbz, hbS⟩, hfb⟩ := (mem_filter.mp hbF).2
                          have hdeg := hrest b hbz
                          rw [← G.card_neighborFinset_eq_degree] at hdeg
                          omega
                        have heq := eq_of_subset_of_card_le hsub hle
                        have hu_er : u ∈ (fib i_big).erase b := mem_erase.mpr ⟨hu_b, huF⟩
                        have huN : u ∈ G.neighborFinset b := heq ▸ mem_union_left _ hu_er
                        exact (G.mem_neighborFinset b u).mp huN
                      let D : Finset V := insert b (insert s_star (insert v (insert w ({s₁, s₂} : Finset V))))
                      have hD_c : D.card ≤ Δ := by
                        dsimp only [D]
                        have h1 := card_insert_le b (insert s_star (insert v (insert w ({s₁, s₂} : Finset V))))
                        have h2 := card_insert_le s_star (insert v (insert w ({s₁, s₂} : Finset V)))
                        have h3 := card_insert_le v (insert w ({s₁, s₂} : Finset V))
                        have h4 := card_insert_le w ({s₁, s₂} : Finset V)
                        have h5 : ({s₁, s₂} : Finset V).card ≤ 2 := by rw [Finset.card_pair hs₁s₂]
                        omega
                      have hD_conn : (G.induce (D : Set V)).Connected := by
                        dsimp only [D]
                        have h0 := connected_insert_star G w ({s₁, s₂} : Finset V) hw12
                        have h1 := connected_insert_of_adj G (insert w ({s₁, s₂} : Finset V)) h0 v s₁
                          (mem_insert_of_mem (mem_insert_self s₁ ({s₂} : Finset V))) hvs₁.symm
                        have h2 := connected_insert_of_adj G (insert v (insert w ({s₁, s₂} : Finset V))) h1 s_star v
                          (mem_insert_self v (insert w ({s₁, s₂} : Finset V))) hvs
                        exact connected_insert_of_adj G (insert s_star (insert v (insert w ({s₁, s₂} : Finset V)))) h2 b s_star
                          (mem_insert_self s_star (insert v (insert w ({s₁, s₂} : Finset V)))) hb_sstar.symm
                      have hbD : b ∈ D := by dsimp only [D]; exact mem_insert_self _ _
                      have hs_starD : s_star ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_self _ _)
                      have hvD : v ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
                      have hwD : w ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
                      have h12_sub_D : ({s₁, s₂} : Finset V) ⊆ D := by
                        dsimp only [D]; intro t ht; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem ht)))
                      have hDdom : ∀ x, x ∈ D ∨ ∃ d ∈ D, G.Adj d x := fun x => by
                        rcases hpart x with rfl | hxS | ⟨i, hxi⟩
                        · exact Or.inr ⟨w, hwD, hwz_adj'⟩
                        · by_cases hxs : x = s_star
                          · exact Or.inl (hxs ▸ hs_starD)
                          · by_cases hxs12 : x ∈ ({s₁, s₂} : Finset V)
                            · exact Or.inl (h12_sub_D hxs12)
                            · exact Or.inr ⟨w, hwD, hwU x (mem_erase.mpr ⟨hxs, hxS⟩)⟩
                        · by_cases hii : i = i_big
                          · have hxi_big : x ∈ fib i_big := hii ▸ hxi
                            by_cases hxb : x = b
                            · exact Or.inl (hxb ▸ hbD)
                            · exact Or.inr ⟨b, hbD, hb_univ x hxi_big hxb⟩
                          · have h1 := hsing_U2 hii x hxi
                            obtain ⟨t, ht⟩ := card_pos.mp h1
                            exact Or.inr ⟨t, h12_sub_D (mem_inter.mp ht).2, ((G.mem_neighborFinset x t).mp (mem_inter.mp ht).1).symm⟩
                      exact close_cds D ⟨b, hbD⟩ hD_c hD_conn hDdom
                    · -- B = ∅
                      push_neg at hB
                      by_cases hZ : ∃ zz ∈ fib i_big, ¬ ∃ t ∈ S, G.Adj zz t
                      · -- Z ≠ ∅
                        obtain ⟨zz, hzzF, hzz_nS⟩ := hZ
                        have hzz_z : G.Adj z zz := by
                          rcases hfib_hit zz hzzF with hS | hz
                          · exact False.elim (hzz_nS hS)
                          · exact hz.1
                        have hzz_univ : ∀ u ∈ fib i_big, u ≠ zz → G.Adj zz u := by
                          rcases hfib_hit zz hzzF with hS | hz
                          · exact False.elim (hzz_nS hS)
                          · exact hz.2
                        let D : Finset V := insert v (insert zz (insert z (insert w ({s₁, s₂} : Finset V))))
                        have hD_c : D.card ≤ Δ := by
                          dsimp only [D]
                          have h1 := card_insert_le v (insert zz (insert z (insert w ({s₁, s₂} : Finset V))))
                          have h2 := card_insert_le zz (insert z (insert w ({s₁, s₂} : Finset V)))
                          have h3 := card_insert_le z (insert w ({s₁, s₂} : Finset V))
                          have h4 := card_insert_le w ({s₁, s₂} : Finset V)
                          have h5 : ({s₁, s₂} : Finset V).card ≤ 2 := by rw [Finset.card_pair hs₁s₂]
                          omega
                        have hD_conn : (G.induce (D : Set V)).Connected := by
                          dsimp only [D]
                          have h0 := connected_insert_star G w ({s₁, s₂} : Finset V) hw12
                          have h1 := connected_insert_of_adj G (insert w ({s₁, s₂} : Finset V)) h0 z w
                            (mem_insert_self w ({s₁, s₂} : Finset V)) hwz_adj'
                          have h2 := connected_insert_of_adj G (insert z (insert w ({s₁, s₂} : Finset V))) h1 zz z
                            (mem_insert_self z (insert w ({s₁, s₂} : Finset V))) hzz_z
                          exact connected_insert_of_adj G (insert zz (insert z (insert w ({s₁, s₂} : Finset V)))) h2 v s₁
                            (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self s₁ ({s₂} : Finset V))))) hvs₁.symm
                        have hvD : v ∈ D := by dsimp only [D]; exact mem_insert_self _ _
                        have hzzD : zz ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_self _ _)
                        have hzD : z ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
                        have hwD : w ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
                        have h12_sub_D : ({s₁, s₂} : Finset V) ⊆ D := by
                          dsimp only [D]; intro t ht; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem ht)))
                        have hDdom : ∀ x, x ∈ D ∨ ∃ d ∈ D, G.Adj d x := fun x => by
                          rcases hpart x with rfl | hxS | ⟨i, hxi⟩
                          · exact Or.inl hzD
                          · by_cases hxs : x = s_star
                            · exact Or.inr ⟨v, hvD, hxs ▸ hvs⟩
                            · by_cases hxs12 : x ∈ ({s₁, s₂} : Finset V)
                              · exact Or.inl (h12_sub_D hxs12)
                              · exact Or.inr ⟨w, hwD, hwU x (mem_erase.mpr ⟨hxs, hxS⟩)⟩
                          · by_cases hii : i = i_big
                            · have hxi_big : x ∈ fib i_big := hii ▸ hxi
                              by_cases hxz : x = zz
                              · exact Or.inl (hxz ▸ hzzD)
                              · exact Or.inr ⟨zz, hzzD, hzz_univ x hxi_big hxz⟩
                            · have h1 := hsing_U2 hii x hxi
                              obtain ⟨t, ht⟩ := card_pos.mp h1
                              exact Or.inr ⟨t, h12_sub_D (mem_inter.mp ht).2, ((G.mem_neighborFinset x t).mp (mem_inter.mp ht).1).symm⟩
                        exact close_cds D ⟨v, hvD⟩ hD_c hD_conn hDdom
                      · -- Z = ∅ (and B = ∅)
                        push_neg at hZ
                        have hsing_Uset2 : ∀ (a b : V), a ∈ U → b ∈ U → a ≠ b → ∀ {i}, i ≠ i_big → ∀ u ∈ fib i,
                            0 < (G.neighborFinset u ∩ ({a, b} : Finset V)).card :=
                          fun a b haU hbU hab {i} hii u hui => by
                            have h3 := hsing_U3 hii u hui
                            by_contra h0
                            have hsub : G.neighborFinset u ∩ U ⊆ U \ ({a, b} : Finset V) := fun s hs =>
                              mem_sdiff.mpr ⟨(mem_inter.mp hs).2, fun h => h0 (card_pos.mpr ⟨s, mem_inter.mpr ⟨(mem_inter.mp hs).1, h⟩⟩)⟩
                            have hsub12 : ({a, b} : Finset V) ⊆ U := by
                              intro t ht; rw [mem_insert] at ht; rcases ht with h | h
                              · exact h ▸ haU
                              · rw [mem_singleton] at h; exact h ▸ hbU
                            have hle := card_le_card hsub
                            have hU_rem : (U \ ({a, b} : Finset V)).card = 2 := by
                              rw [card_sdiff_of_subset hsub12, hU_card, Finset.card_pair hab]
                            omega
                        by_cases huniv : ∃ u₀ ∈ fib i_big, (∀ u ∈ fib i_big, u ≠ u₀ → G.Adj u₀ u) ∧ ∃ s ∈ S, G.Adj u₀ s
                        · -- universal u₀ in the big fibre
                          obtain ⟨u₀, hu₀F, hu₀_univ, s₀, hs₀S, hu₀_s0⟩ := huniv
                          by_cases hs₀U : s₀ ∈ U
                          · -- s₀ ∈ U: D = {u₀,v,s₀,w,s₁',s₂'}
                            have hvUer : 0 < (G.neighborFinset v ∩ (U.erase s₀)).card := by
                              have hsub : G.neighborFinset v ∩ (U.erase s₀) = (G.neighborFinset v ∩ U).erase s₀ := by
                                ext x; simp only [mem_inter, mem_erase]; tauto
                              rw [hsub]
                              by_cases h0 : s₀ ∈ G.neighborFinset v ∩ U
                              · rw [card_erase_of_mem h0]; omega
                              · rw [erase_eq_of_notMem h0]; omega
                            obtain ⟨s₁', hs₁'⟩ := card_pos.mp hvUer
                            have hs₁'U' : s₁' ∈ U.erase s₀ := (mem_inter.mp hs₁').2
                            have hvs₁' : G.Adj v s₁' := (G.mem_neighborFinset v s₁').mp (mem_inter.mp hs₁').1
                            have hs₁'U : s₁' ∈ U := (mem_erase.mp hs₁'U').2
                            have hU_er_er_pos : 0 < ((U.erase s₀).erase s₁').card := by rw [card_erase_of_mem hs₁'U', card_erase_of_mem hs₀U, hU_card]; omega
                            obtain ⟨s₂', hs₂'U'⟩ := card_pos.mp hU_er_er_pos
                            have hs₂'U : s₂' ∈ U := (mem_erase.mp (mem_erase.mp hs₂'U').2).2
                            have hs₂'s₁' : s₂' ≠ s₁' := (mem_erase.mp hs₂'U').1
                            let D : Finset V := insert u₀ (insert v (insert s₀ (insert w ({s₁', s₂'} : Finset V))))
                            have hD_c : D.card ≤ Δ := by
                              dsimp only [D]
                              have h1 := card_insert_le u₀ (insert v (insert s₀ (insert w ({s₁', s₂'} : Finset V))))
                              have h2 := card_insert_le v (insert s₀ (insert w ({s₁', s₂'} : Finset V)))
                              have h3 := card_insert_le s₀ (insert w ({s₁', s₂'} : Finset V))
                              have h4 := card_insert_le w ({s₁', s₂'} : Finset V)
                              have h5 : ({s₁', s₂'} : Finset V).card ≤ 2 := by rw [Finset.card_pair hs₂'s₁'.symm]
                              omega
                            have hD_conn : (G.induce (D : Set V)).Connected := by
                              dsimp only [D]
                              have hw12' : ∀ t ∈ ({s₁', s₂'} : Finset V), G.Adj w t := fun t ht => by
                                rw [mem_insert] at ht; rcases ht with h | h
                                · exact h ▸ hwU s₁' hs₁'U
                                · rw [mem_singleton] at h; exact h ▸ hwU s₂' hs₂'U
                              have h0 := connected_insert_star G w ({s₁', s₂'} : Finset V) hw12'
                              have h1 := connected_insert_of_adj G (insert w ({s₁', s₂'} : Finset V)) h0 s₀ w
                                (mem_insert_self w ({s₁', s₂'} : Finset V)) (hwU s₀ hs₀U)
                              have h2 := connected_insert_of_adj G (insert s₀ (insert w ({s₁', s₂'} : Finset V))) h1 v s₁'
                                (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self s₁' ({s₂'} : Finset V)))) hvs₁'.symm
                              exact connected_insert_of_adj G (insert v (insert s₀ (insert w ({s₁', s₂'} : Finset V)))) h2 u₀ s₀
                                (mem_insert_of_mem (mem_insert_self s₀ (insert w ({s₁', s₂'} : Finset V)))) hu₀_s0.symm
                            have hu₀D : u₀ ∈ D := by dsimp only [D]; exact mem_insert_self _ _
                            have hvD : v ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_self _ _)
                            have hs₀D : s₀ ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
                            have hwD : w ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
                            have h12_sub_D : ({s₁', s₂'} : Finset V) ⊆ D := by
                              dsimp only [D]; intro t ht; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem ht)))
                            have hDdom : ∀ x, x ∈ D ∨ ∃ d ∈ D, G.Adj d x := fun x => by
                              rcases hpart x with rfl | hxS | ⟨i, hxi⟩
                              · exact Or.inr ⟨w, hwD, hwz_adj'⟩
                              · by_cases hxs : x = s_star
                                · exact Or.inr ⟨v, hvD, hxs ▸ hvs⟩
                                · by_cases hxs0 : x = s₀
                                  · exact Or.inl (hxs0 ▸ hs₀D)
                                  · by_cases hxs12 : x ∈ ({s₁', s₂'} : Finset V)
                                    · exact Or.inl (h12_sub_D hxs12)
                                    · exact Or.inr ⟨w, hwD, hwU x (mem_erase.mpr ⟨hxs, hxS⟩)⟩
                              · by_cases hii : i = i_big
                                · have hxi_big : x ∈ fib i_big := hii ▸ hxi
                                  by_cases hxu : x = u₀
                                  · exact Or.inl (hxu ▸ hu₀D)
                                  · exact Or.inr ⟨u₀, hu₀D, hu₀_univ x hxi_big hxu⟩
                                · have h1 := hsing_Uset2 s₁' s₂' hs₁'U hs₂'U hs₂'s₁'.symm hii x hxi
                                  obtain ⟨t, ht⟩ := card_pos.mp h1
                                  exact Or.inr ⟨t, h12_sub_D (mem_inter.mp ht).2, ((G.mem_neighborFinset x t).mp (mem_inter.mp ht).1).symm⟩
                            exact close_cds D ⟨u₀, hu₀D⟩ hD_c hD_conn hDdom
                          · -- s₀ = s_star: D = {u₀,s_star,v,w,s₁',s₂'}
                            have hs₀_star : s₀ = s_star := by
                              by_contra h; exact hs₀U (mem_erase.mpr ⟨h, hs₀S⟩)
                            have hvU_pos : 0 < (G.neighborFinset v ∩ U).card := by omega
                            obtain ⟨s₁', hs₁'⟩ := card_pos.mp hvU_pos
                            have hs₁'U : s₁' ∈ U := (mem_inter.mp hs₁').2
                            have hvs₁' : G.Adj v s₁' := (G.mem_neighborFinset v s₁').mp (mem_inter.mp hs₁').1
                            have hU_er_pos : 0 < ((G.neighborFinset v ∩ U).erase s₁').card := by rw [card_erase_of_mem hs₁']; omega
                            obtain ⟨s₂', hs₂'⟩ := card_pos.mp hU_er_pos
                            have hs₂'U : s₂' ∈ U := (mem_inter.mp (mem_erase.mp hs₂').2).2
                            have hs₂'s₁' : s₂' ≠ s₁' := (mem_erase.mp hs₂').1
                            let D : Finset V := insert u₀ (insert s_star (insert v (insert w ({s₁', s₂'} : Finset V))))
                            have hD_c : D.card ≤ Δ := by
                              dsimp only [D]
                              have h1 := card_insert_le u₀ (insert s_star (insert v (insert w ({s₁', s₂'} : Finset V))))
                              have h2 := card_insert_le s_star (insert v (insert w ({s₁', s₂'} : Finset V)))
                              have h3 := card_insert_le v (insert w ({s₁', s₂'} : Finset V))
                              have h4 := card_insert_le w ({s₁', s₂'} : Finset V)
                              have h5 : ({s₁', s₂'} : Finset V).card ≤ 2 := by rw [Finset.card_pair hs₂'s₁'.symm]
                              omega
                            have hD_conn : (G.induce (D : Set V)).Connected := by
                              dsimp only [D]
                              have hw12' : ∀ t ∈ ({s₁', s₂'} : Finset V), G.Adj w t := fun t ht => by
                                rw [mem_insert] at ht; rcases ht with h | h
                                · exact h ▸ hwU s₁' hs₁'U
                                · rw [mem_singleton] at h; exact h ▸ hwU s₂' hs₂'U
                              have h0 := connected_insert_star G w ({s₁', s₂'} : Finset V) hw12'
                              have h1 := connected_insert_of_adj G (insert w ({s₁', s₂'} : Finset V)) h0 v s₁'
                                (mem_insert_of_mem (mem_insert_self s₁' ({s₂'} : Finset V))) hvs₁'.symm
                              have h2 := connected_insert_of_adj G (insert v (insert w ({s₁', s₂'} : Finset V))) h1 s_star v
                                (mem_insert_self v (insert w ({s₁', s₂'} : Finset V))) hvs
                              exact connected_insert_of_adj G (insert s_star (insert v (insert w ({s₁', s₂'} : Finset V)))) h2 u₀ s_star
                                (mem_insert_self s_star (insert v (insert w ({s₁', s₂'} : Finset V)))) (hs₀_star ▸ hu₀_s0).symm
                            have hu₀D : u₀ ∈ D := by dsimp only [D]; exact mem_insert_self _ _
                            have hs_starD : s_star ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_self _ _)
                            have hvD : v ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
                            have hwD : w ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
                            have h12_sub_D : ({s₁', s₂'} : Finset V) ⊆ D := by
                              dsimp only [D]; intro t ht; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem ht)))
                            have hDdom : ∀ x, x ∈ D ∨ ∃ d ∈ D, G.Adj d x := fun x => by
                              rcases hpart x with rfl | hxS | ⟨i, hxi⟩
                              · exact Or.inr ⟨w, hwD, hwz_adj'⟩
                              · by_cases hxs : x = s_star
                                · exact Or.inl (hxs ▸ hs_starD)
                                · by_cases hxs12 : x ∈ ({s₁', s₂'} : Finset V)
                                  · exact Or.inl (h12_sub_D hxs12)
                                  · exact Or.inr ⟨w, hwD, hwU x (mem_erase.mpr ⟨hxs, hxS⟩)⟩
                              · by_cases hii : i = i_big
                                · have hxi_big : x ∈ fib i_big := hii ▸ hxi
                                  by_cases hxu : x = u₀
                                  · exact Or.inl (hxu ▸ hu₀D)
                                  · exact Or.inr ⟨u₀, hu₀D, hu₀_univ x hxi_big hxu⟩
                                · have h1 := hsing_Uset2 s₁' s₂' hs₁'U hs₂'U hs₂'s₁'.symm hii x hxi
                                  obtain ⟨t, ht⟩ := card_pos.mp h1
                                  exact Or.inr ⟨t, h12_sub_D (mem_inter.mp ht).2, ((G.mem_neighborFinset x t).mp (mem_inter.mp ht).1).symm⟩
                            exact close_cds D ⟨u₀, hu₀D⟩ hD_c hD_conn hDdom
                        · -- no universal u₀: 2-transversal
                          push_neg at huniv
                          have hF_ge2 : ∀ u ∈ fib i_big, ¬ G.Adj z u → ¬ G.Adj u s_star → 0 < (G.neighborFinset u ∩ U).card →
                              2 ≤ (G.neighborFinset u ∩ U).card := fun u huF hunz hunstar hpos => by
                            by_contra h1
                            have hNU_card1 : (G.neighborFinset u ∩ U).card = 1 := by omega
                            obtain ⟨s, hs⟩ := card_pos.mp hpos
                            have hsU : s ∈ U := (mem_inter.mp hs).2
                            have hus : G.Adj u s := (G.mem_neighborFinset u s).mp (mem_inter.mp hs).1
                            have hNU_eq : G.neighborFinset u ∩ U = {s} := by
                              apply eq_of_subset_of_card_le
                              · intro t ht
                                by_cases hts : t = s
                                · exact mem_singleton.mpr hts
                                · have h2 : ({s, t} : Finset V) ⊆ G.neighborFinset u ∩ U := by
                                    intro x hx; rw [mem_insert] at hx; rcases hx with h | h
                                    · exact h ▸ mem_inter.mpr ⟨(G.mem_neighborFinset u s).mpr hus, hsU⟩
                                    · rw [mem_singleton] at h; exact h ▸ ht
                                  have hcard2 : 2 ≤ (G.neighborFinset u ∩ U).card := by
                                    have hp : ({s, t} : Finset V).card = 2 := Finset.card_pair (by intro h; exact hts h.symm)
                                    rw [← hp]; exact card_le_card h2
                                  omega
                              · rw [hNU_card1]; simp
                            have hu_univ : ∀ u' ∈ fib i_big, u' ≠ u → G.Adj u u' := by
                              intro u' hu'F hu'_u
                              obtain ⟨⟨huz, huS⟩, hfu⟩ := (mem_filter.mp huF).2
                              have hsub : G.neighborFinset u ⊆ (fib i_big).erase u ∪ {s} := fun x hx => by
                                have hux := (G.mem_neighborFinset u x).mp hx
                                by_cases hxs : x = s; exact mem_union_right _ (mem_singleton.mpr hxs)
                                by_cases hxz : x = z; exact False.elim (hunz (hxz ▸ hux.symm))
                                by_cases hxS : x ∈ S
                                · by_cases hxs_star : x = s_star; exact False.elim (hunstar (hxs_star ▸ hux))
                                  have hxU : x ∈ U := mem_erase.mpr ⟨hxs_star, hxS⟩
                                  have hx_in : x ∈ G.neighborFinset u ∩ U := mem_inter.mpr ⟨hx, hxU⟩
                                  exact False.elim (hxs (mem_singleton.mp (hNU_eq ▸ hx_in)))
                                · exact mem_union_left _ (mem_erase.mpr ⟨hux.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
                                    (hno ⟨u, huz, huS⟩ ⟨x, hxz, hxS⟩ hux).symm.trans hfu⟩⟩)
                              have hle : ((fib i_big).erase u ∪ {s}).card ≤ (G.neighborFinset u).card := by
                                have h1 := card_union_le ((fib i_big).erase u) ({s} : Finset V)
                                rw [card_erase_of_mem huF, hfib5, card_singleton] at h1
                                have hdeg := hrest u huz
                                rw [← G.card_neighborFinset_eq_degree] at hdeg
                                omega
                              have heq := eq_of_subset_of_card_le hsub hle
                              have hu'_er : u' ∈ (fib i_big).erase u := mem_erase.mpr ⟨hu'_u, hu'F⟩
                              have hu'N : u' ∈ G.neighborFinset u := heq ▸ mem_union_left _ hu'_er
                              exact (G.mem_neighborFinset u u').mp hu'N
                            have hnot_s : ∀ s ∈ S, ¬ G.Adj u s := huniv u huF hu_univ
                            exact (hnot_s s (mem_erase.mp hsU).2) hus
                          have htrans : ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ (∀ u ∈ fib i_big,
                              (¬ G.Adj z u ∧ ¬ G.Adj u s_star ∧ 0 < (G.neighborFinset u ∩ U).card) → G.Adj u a ∨ G.Adj u b) := by
                            by_contra hnotr
                            have hnotr' : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → ∃ u ∈ fib i_big, ¬ G.Adj z u ∧ ¬ G.Adj u s_star ∧
                                0 < (G.neighborFinset u ∩ U).card ∧ ¬ G.Adj u a ∧ ¬ G.Adj u b := fun a haU b hbU hab => by
                              by_contra hnone
                              have htr_ab : ∀ u ∈ fib i_big, (¬ G.Adj z u ∧ ¬ G.Adj u s_star ∧ 0 < (G.neighborFinset u ∩ U).card) →
                                  G.Adj u a ∨ G.Adj u b := fun u huF hpred => by
                                by_contra hbad; push_neg at hbad
                                exact hnone ⟨u, huF, hpred.1, hpred.2.1, hpred.2.2, hbad.1, hbad.2⟩
                              have htrans_ab : ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ (∀ u ∈ fib i_big,
                                  (¬ G.Adj z u ∧ ¬ G.Adj u s_star ∧ 0 < (G.neighborFinset u ∩ U).card) → G.Adj u a ∨ G.Adj u b) :=
                                ⟨a, haU, ⟨b, hbU, ⟨hab, htr_ab⟩⟩⟩
                              exact hnotr htrans_ab
                            have hU_pos : 0 < U.card := by rw [hU_card]; omega
                            obtain ⟨a, haU⟩ := card_pos.mp hU_pos
                            have h1' : 0 < (U.erase a).card := by rw [card_erase_of_mem haU, hU_card]; omega
                            obtain ⟨b, hbU'⟩ := card_pos.mp h1'
                            have hbU : b ∈ U := (mem_erase.mp hbU').2
                            have hab : a ≠ b := (mem_erase.mp hbU').1.symm
                            have h2' : 0 < ((U.erase a).erase b).card := by rw [card_erase_of_mem hbU', card_erase_of_mem haU, hU_card]; omega
                            obtain ⟨c, hcU'⟩ := card_pos.mp h2'
                            have hcU : c ∈ U := (mem_erase.mp (mem_erase.mp hcU').2).2
                            have hac : a ≠ c := (mem_erase.mp (mem_erase.mp hcU').2).1.symm
                            have hbc : b ≠ c := (mem_erase.mp hcU').1.symm
                            have h3' : 0 < (((U.erase a).erase b).erase c).card := by rw [card_erase_of_mem hcU', card_erase_of_mem hbU', card_erase_of_mem haU, hU_card]; omega
                            obtain ⟨d, hdU'⟩ := card_pos.mp h3'
                            have hdU : d ∈ U := (mem_erase.mp (mem_erase.mp (mem_erase.mp hdU').2).2).2
                            have had : a ≠ d := (mem_erase.mp (mem_erase.mp (mem_erase.mp hdU').2).2).1.symm
                            have hbd : b ≠ d := (mem_erase.mp (mem_erase.mp hdU').2).1.symm
                            have hcd : c ≠ d := (mem_erase.mp hdU').1.symm
                            have hU_eq_gen : ∀ (x y p q : V), x ∈ U → y ∈ U → p ∈ U → q ∈ U → x ≠ y → x ≠ p → x ≠ q → y ≠ p → y ≠ q → p ≠ q →
                                U = insert x (insert y ({p, q} : Finset V)) := fun x y p q hx hy hp hq hxy hxp hxq hyp hyq hpq => by
                              have hsub : ({x, y, p, q} : Finset V) ⊆ U := by
                                intro t ht; rw [mem_insert] at ht; rcases ht with h | h; exact h ▸ hx
                                rw [mem_insert] at h; rcases h with h | h; exact h ▸ hy
                                rw [mem_insert] at h; rcases h with h | h; exact h ▸ hp
                                rw [mem_singleton] at h; exact h ▸ hq
                              have hcard : ({x, y, p, q} : Finset V).card = 4 := by
                                have hx : x ∉ ({y, p, q} : Finset V) := by
                                  intro h; rw [mem_insert] at h; rcases h with h | h
                                  · exact hxy h
                                  · rw [mem_insert] at h; rcases h with h | h
                                    · exact hxp h
                                    · rw [mem_singleton] at h; exact hxq h
                                have hy : y ∉ ({p, q} : Finset V) := by
                                  intro h; rw [mem_insert] at h; rcases h with h | h
                                  · exact hyp h
                                  · rw [mem_singleton] at h; exact hyq h
                                have hp : p ∉ ({q} : Finset V) := by
                                  intro h; rw [mem_singleton] at h; exact hpq h
                                rw [Finset.card_insert_of_notMem hx, Finset.card_insert_of_notMem hy, Finset.card_insert_of_notMem hp, card_singleton]
                              have hEq : ({x, y, p, q} : Finset V) = U := eq_of_subset_of_card_le hsub (by rw [hU_card, hcard])
                              rw [hEq]
                            have hbadN : ∀ (x y p q : V) (u : V), u ∈ fib i_big → ¬ G.Adj z u → ¬ G.Adj u s_star →
                                0 < (G.neighborFinset u ∩ U).card → ¬ G.Adj u x → ¬ G.Adj u y →
                                U = insert x (insert y ({p, q} : Finset V)) → p ≠ q →
                                G.neighborFinset u ∩ U = ({p, q} : Finset V) := fun x y p q u huF hunz hunstar hpos hunx huny hUxy hpq => by
                              have hge2 := hF_ge2 u huF hunz hunstar hpos
                              apply eq_of_subset_of_card_le
                              · intro t ht
                                have hut : G.Adj u t := (G.mem_neighborFinset u t).mp (mem_inter.mp ht).1
                                have htU : t ∈ U := (mem_inter.mp ht).2
                                have ht_xy : t ∈ insert x (insert y ({p, q} : Finset V)) := hUxy ▸ htU
                                rw [mem_insert] at ht_xy; rcases ht_xy with h | h
                                · exact False.elim (hunx (h ▸ hut))
                                · rw [mem_insert] at h; rcases h with h | h
                                  · exact False.elim (huny (h ▸ hut))
                                  · exact h
                              · rw [Finset.card_pair hpq]; exact hge2
                            have hpair_fst : ∀ (x y w z : V), ({x, y} : Finset V) = ({w, z} : Finset V) → (x = w ∨ x = z) :=
                              fun x y w z h => by
                                have hx_in : x ∈ ({w, z} : Finset V) := h ▸ mem_insert_self x ({y} : Finset V)
                                rw [mem_insert] at hx_in; rcases hx_in with h | h
                                · exact Or.inl h
                                · rw [mem_singleton] at h; exact Or.inr h
                            have hpair_snd : ∀ (x y w z : V), ({x, y} : Finset V) = ({w, z} : Finset V) → (y = w ∨ y = z) :=
                              fun x y w z h => by
                                have hy_in : y ∈ ({w, z} : Finset V) := h ▸ mem_insert_of_mem (mem_singleton_self y)
                                rw [mem_insert] at hy_in; rcases hy_in with h | h
                                · exact Or.inl h
                                · rw [mem_singleton] at h; exact Or.inr h
                            obtain ⟨uab, huabF, huab_nz, huab_ns, huab_pos, huab_na, huab_nb⟩ := hnotr' a haU b hbU hab
                            obtain ⟨uac, huacF, huac_nz, huac_ns, huac_pos, huac_na, huac_nc⟩ := hnotr' a haU c hcU hac
                            obtain ⟨uad, huadF, huad_nz, huad_ns, huad_pos, huad_na, huad_nd⟩ := hnotr' a haU d hdU had
                            obtain ⟨ubc, hubcF, hubc_nz, hubc_ns, hubc_pos, hubc_nb, hubc_nc⟩ := hnotr' b hbU c hcU hbc
                            obtain ⟨ubd, hubdF, hubd_nz, hubd_ns, hubd_pos, hubd_nb, hubd_nd⟩ := hnotr' b hbU d hdU hbd
                            obtain ⟨ucd, hucdF, hucd_nz, hucd_ns, hucd_pos, hucd_nc, hucd_nd⟩ := hnotr' c hcU d hdU hcd
                            have hN_ab : G.neighborFinset uab ∩ U = ({c, d} : Finset V) := hbadN a b c d uab huabF huab_nz huab_ns huab_pos huab_na huab_nb (hU_eq_gen a b c d haU hbU hcU hdU hab hac had hbc hbd hcd) hcd
                            have hN_ac : G.neighborFinset uac ∩ U = ({b, d} : Finset V) := hbadN a c b d uac huacF huac_nz huac_ns huac_pos huac_na huac_nc (hU_eq_gen a c b d haU hcU hbU hdU hac hab had hbc.symm hcd hbd) hbd
                            have hN_ad : G.neighborFinset uad ∩ U = ({b, c} : Finset V) := hbadN a d b c uad huadF huad_nz huad_ns huad_pos huad_na huad_nd (hU_eq_gen a d b c haU hdU hbU hcU had hab hac hbd.symm hcd.symm hbc) hbc
                            have hN_bc : G.neighborFinset ubc ∩ U = ({a, d} : Finset V) := hbadN b c a d ubc hubcF hubc_nz hubc_ns hubc_pos hubc_nb hubc_nc (hU_eq_gen b c a d hbU hcU haU hdU hbc hab.symm hbd hac.symm hcd had) had
                            have hN_bd : G.neighborFinset ubd ∩ U = ({a, c} : Finset V) := hbadN b d a c ubd hubdF hubd_nz hubd_ns hubd_pos hubd_nb hubd_nd (hU_eq_gen b d a c hbU hdU haU hcU hbd hab.symm hbc had.symm hcd.symm hac) hac
                            have hN_cd : G.neighborFinset ucd ∩ U = ({a, b} : Finset V) := hbadN c d a b ucd hucdF hucd_nz hucd_ns hucd_pos hucd_nc hucd_nd (hU_eq_gen c d a b hcU hdU haU hbU hcd hac.symm hbc.symm had.symm hbd.symm hab) hab
                            have hdist : ∀ (u u' : V) (N N' : Finset V), G.neighborFinset u ∩ U = N → G.neighborFinset u' ∩ U = N' → N ≠ N' → u ≠ u' :=
                              fun u u' N N' hN hN' hNN' hu => hNN' (hN.symm.trans (by rw [hu]; exact hN'))
                            have huab_ne_uac : uab ≠ uac := hdist uab uac ({c,d} : Finset V) ({b,d} : Finset V) hN_ab hN_ac (fun h => by rcases hpair_fst c d b d h with h1 | h2; exact hbc h1.symm; exact hcd h2)
                            have huab_ne_uad : uab ≠ uad := hdist uab uad ({c,d} : Finset V) ({b,c} : Finset V) hN_ab hN_ad (fun h => by rcases hpair_snd c d b c h with h1 | h2; exact hbd h1.symm; exact hcd h2.symm)
                            have huab_ne_ubc : uab ≠ ubc := hdist uab ubc ({c,d} : Finset V) ({a,d} : Finset V) hN_ab hN_bc (fun h => by rcases hpair_fst c d a d h with h1 | h2; exact hac h1.symm; exact hcd h2)
                            have huab_ne_ubd : uab ≠ ubd := hdist uab ubd ({c,d} : Finset V) ({a,c} : Finset V) hN_ab hN_bd (fun h => by rcases hpair_snd c d a c h with h1 | h2; exact had h1.symm; exact hcd h2.symm)
                            have huab_ne_ucd : uab ≠ ucd := hdist uab ucd ({c,d} : Finset V) ({a,b} : Finset V) hN_ab hN_cd (fun h => by rcases hpair_fst c d a b h with h1 | h2; exact hac h1.symm; exact hbc h2.symm)
                            have huac_ne_uad : uac ≠ uad := hdist uac uad ({b,d} : Finset V) ({b,c} : Finset V) hN_ac hN_ad (fun h => by rcases hpair_snd b d b c h with h1 | h2; exact hbd h1.symm; exact hcd h2.symm)
                            have huac_ne_ubc : uac ≠ ubc := hdist uac ubc ({b,d} : Finset V) ({a,d} : Finset V) hN_ac hN_bc (fun h => by rcases hpair_fst b d a d h with h1 | h2; exact hab h1.symm; exact hbd h2)
                            have huac_ne_ubd : uac ≠ ubd := hdist uac ubd ({b,d} : Finset V) ({a,c} : Finset V) hN_ac hN_bd (fun h => by rcases hpair_snd b d a c h with h1 | h2; exact had h1.symm; exact hcd h2.symm)
                            have huac_ne_ucd : uac ≠ ucd := hdist uac ucd ({b,d} : Finset V) ({a,b} : Finset V) hN_ac hN_cd (fun h => by rcases hpair_snd b d a b h with h1 | h2; exact had h1.symm; exact hbd h2.symm)
                            have huad_ne_ubc : uad ≠ ubc := hdist uad ubc ({b,c} : Finset V) ({a,d} : Finset V) hN_ad hN_bc (fun h => by rcases hpair_snd b c a d h with h1 | h2; exact hac h1.symm; exact hcd h2)
                            have huad_ne_ubd : uad ≠ ubd := hdist uad ubd ({b,c} : Finset V) ({a,c} : Finset V) hN_ad hN_bd (fun h => by rcases hpair_fst b c a c h with h1 | h2; exact hab h1.symm; exact hbc h2)
                            have huad_ne_ucd : uad ≠ ucd := hdist uad ucd ({b,c} : Finset V) ({a,b} : Finset V) hN_ad hN_cd (fun h => by rcases hpair_snd b c a b h with h1 | h2; exact hac h1.symm; exact hbc h2.symm)
                            have hubc_ne_ubd : ubc ≠ ubd := hdist ubc ubd ({a,d} : Finset V) ({a,c} : Finset V) hN_bc hN_bd (fun h => by rcases hpair_snd a d a c h with h1 | h2; exact had h1.symm; exact hcd h2.symm)
                            have hubc_ne_ucd : ubc ≠ ucd := hdist ubc ucd ({a,d} : Finset V) ({a,b} : Finset V) hN_bc hN_cd (fun h => by rcases hpair_snd a d a b h with h1 | h2; exact had h1.symm; exact hbd h2.symm)
                            have hubd_ne_ucd : ubd ≠ ucd := hdist ubd ucd ({a,c} : Finset V) ({a,b} : Finset V) hN_bd hN_cd (fun h => by rcases hpair_snd a c a b h with h1 | h2; exact hac h1.symm; exact hbc h2.symm)
                            let Six : Finset V := insert uab (insert uac (insert uad (insert ubc (insert ubd ({ucd} : Finset V)))))
                            have hSix_sub : Six ⊆ fib i_big := by
                              intro t ht; dsimp only [Six] at ht
                              rw [mem_insert] at ht; rcases ht with h | h; exact h ▸ huabF
                              rw [mem_insert] at h; rcases h with h | h; exact h ▸ huacF
                              rw [mem_insert] at h; rcases h with h | h; exact h ▸ huadF
                              rw [mem_insert] at h; rcases h with h | h; exact h ▸ hubcF
                              rw [mem_insert] at h; rcases h with h | h; exact h ▸ hubdF
                              rw [mem_singleton] at h; exact h ▸ hucdF
                            have hSix_card : Six.card = 6 := by
                              dsimp only [Six]
                              have hn1 : uab ∉ insert uac (insert uad (insert ubc (insert ubd ({ucd} : Finset V)))) := by
                                intro h; rw [mem_insert] at h; rcases h with h | h; exact huab_ne_uac h
                                rw [mem_insert] at h; rcases h with h | h; exact huab_ne_uad h
                                rw [mem_insert] at h; rcases h with h | h; exact huab_ne_ubc h
                                rw [mem_insert] at h; rcases h with h | h; exact huab_ne_ubd h
                                rw [mem_singleton] at h; exact huab_ne_ucd h
                              have hn2 : uac ∉ insert uad (insert ubc (insert ubd ({ucd} : Finset V))) := by
                                intro h; rw [mem_insert] at h; rcases h with h | h; exact huac_ne_uad h
                                rw [mem_insert] at h; rcases h with h | h; exact huac_ne_ubc h
                                rw [mem_insert] at h; rcases h with h | h; exact huac_ne_ubd h
                                rw [mem_singleton] at h; exact huac_ne_ucd h
                              have hn3 : uad ∉ insert ubc (insert ubd ({ucd} : Finset V)) := by
                                intro h; rw [mem_insert] at h; rcases h with h | h; exact huad_ne_ubc h
                                rw [mem_insert] at h; rcases h with h | h; exact huad_ne_ubd h
                                rw [mem_singleton] at h; exact huad_ne_ucd h
                              have hn4 : ubc ∉ insert ubd ({ucd} : Finset V) := by
                                intro h; rw [mem_insert] at h; rcases h with h | h; exact hubc_ne_ubd h
                                rw [mem_singleton] at h; exact hubc_ne_ucd h
                              have hn5 : ubd ∉ ({ucd} : Finset V) := by
                                intro h; rw [mem_singleton] at h; exact hubd_ne_ucd h
                              rw [Finset.card_insert_of_notMem hn1, Finset.card_insert_of_notMem hn2, Finset.card_insert_of_notMem hn3, Finset.card_insert_of_notMem hn4, Finset.card_insert_of_notMem hn5, card_singleton]
                            have hle6 : 6 ≤ (fib i_big).card := by
                              rw [← hSix_card]; exact card_le_card hSix_sub
                            rw [hfib5] at hle6; omega
                          obtain ⟨r₁, hr₁U, r₂, hr₂U, hr₁r₂, htr⟩ := htrans
                          by_cases hvr : G.Adj v r₁ ∨ G.Adj v r₂
                          · -- case (a): the transversal hits v
                            let D : Finset V := insert z (insert s_star (insert v (insert w ({r₁, r₂} : Finset V))))
                            have hD_c : D.card ≤ Δ := by
                              dsimp only [D]
                              have h1 := card_insert_le z (insert s_star (insert v (insert w ({r₁, r₂} : Finset V))))
                              have h2 := card_insert_le s_star (insert v (insert w ({r₁, r₂} : Finset V)))
                              have h3 := card_insert_le v (insert w ({r₁, r₂} : Finset V))
                              have h4 := card_insert_le w ({r₁, r₂} : Finset V)
                              have h5 : ({r₁, r₂} : Finset V).card ≤ 2 := by rw [Finset.card_pair hr₁r₂]
                              omega
                            have hv_hit : 0 < (G.neighborFinset v ∩ ({r₁, r₂} : Finset V)).card := by
                              rcases hvr with h | h
                              · exact card_pos.mpr ⟨r₁, mem_inter.mpr ⟨(G.mem_neighborFinset v r₁).mpr h, mem_insert_self r₁ ({r₂} : Finset V)⟩⟩
                              · exact card_pos.mpr ⟨r₂, mem_inter.mpr ⟨(G.mem_neighborFinset v r₂).mpr h, mem_insert_of_mem (mem_singleton_self r₂)⟩⟩
                            obtain ⟨t, ht⟩ := card_pos.mp hv_hit
                            have ht12 : t ∈ ({r₁, r₂} : Finset V) := (mem_inter.mp ht).2
                            have hvt : G.Adj v t := (G.mem_neighborFinset v t).mp (mem_inter.mp ht).1
                            have hD_conn : (G.induce (D : Set V)).Connected := by
                              dsimp only [D]
                              have hw12 : ∀ t ∈ ({r₁, r₂} : Finset V), G.Adj w t := fun t ht => by
                                rw [mem_insert] at ht; rcases ht with h | h
                                · exact h ▸ hwU r₁ hr₁U
                                · rw [mem_singleton] at h; exact h ▸ hwU r₂ hr₂U
                              have h0 := connected_insert_star G w ({r₁, r₂} : Finset V) hw12
                              have h1 := connected_insert_of_adj G (insert w ({r₁, r₂} : Finset V)) h0 v t (mem_insert_of_mem ht12) hvt.symm
                              have h2 := connected_insert_of_adj G (insert v (insert w ({r₁, r₂} : Finset V))) h1 s_star v
                                (mem_insert_self v (insert w ({r₁, r₂} : Finset V))) hvs
                              exact connected_insert_of_adj G (insert s_star (insert v (insert w ({r₁, r₂} : Finset V)))) h2 z w
                                (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self w ({r₁, r₂} : Finset V)))) hwz_adj'
                            have hzD : z ∈ D := by dsimp only [D]; exact mem_insert_self _ _
                            have hs_starD : s_star ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_self _ _)
                            have hvD : v ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
                            have hwD : w ∈ D := by dsimp only [D]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
                            have h12_sub_D : ({r₁, r₂} : Finset V) ⊆ D := by
                              dsimp only [D]; intro t ht; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem ht)))
                            have hDdom : ∀ x, x ∈ D ∨ ∃ d ∈ D, G.Adj d x := fun x => by
                              rcases hpart x with rfl | hxS | ⟨i, hxi⟩
                              · exact Or.inl hzD
                              · by_cases hxs : x = s_star
                                · exact Or.inl (hxs ▸ hs_starD)
                                · by_cases hxs12 : x ∈ ({r₁, r₂} : Finset V)
                                  · exact Or.inl (h12_sub_D hxs12)
                                  · exact Or.inr ⟨w, hwD, hwU x (mem_erase.mpr ⟨hxs, hxS⟩)⟩
                              · by_cases hii : i = i_big
                                · have hxi_big : x ∈ fib i_big := hii ▸ hxi
                                  by_cases hxz : G.Adj z x
                                  · exact Or.inr ⟨z, hzD, hxz⟩
                                  · by_cases hxs_star : G.Adj x s_star
                                    · exact Or.inr ⟨s_star, hs_starD, hxs_star.symm⟩
                                    · have hpos : 0 < (G.neighborFinset x ∩ U).card := by
                                        rcases hB x hxi_big hxz with ⟨s', hs'U, hxs'⟩
                                        exact card_pos.mpr ⟨s', mem_inter.mpr ⟨(G.mem_neighborFinset x s').mpr hxs', hs'U⟩⟩
                                      rcases htr x hxi_big ⟨hxz, hxs_star, hpos⟩ with h | h
                                      · exact Or.inr ⟨r₁, h12_sub_D (mem_insert_self _ _), h.symm⟩
                                      · exact Or.inr ⟨r₂, h12_sub_D (mem_insert_of_mem (mem_singleton_self _)), h.symm⟩
                                · have h1 := hsing_Uset2 r₁ r₂ hr₁U hr₂U hr₁r₂ hii x hxi
                                  obtain ⟨t, ht⟩ := card_pos.mp h1
                                  exact Or.inr ⟨t, h12_sub_D (mem_inter.mp ht).2, ((G.mem_neighborFinset x t).mp (mem_inter.mp ht).1).symm⟩
                            exact close_cds D ⟨z, hzD⟩ hD_c hD_conn hDdom
                          · -- case (b): transversal misses v ⇒ |N(v)∩U| = 2; D = {w,z,v}∪(U.erase a)
                            exact sock_d6b fib hfib_disj hunion_eq hdisj_zS hsum_fib hpart hfib_pos hdegS_lb hfull_of_S5 hS_sub_cov hex_i1 i_big hfib_big hΔ67 S1 hS1_ge4 hoth_le2 hex_2 hall1 hfib_eq j hj w hw s hs hwz hwS ⟨_, hfw⟩ hj1 hwz_adj hfib_j_eq hNw_sub hNw_eq hz_nint hcard_int hdegw hS_int_bounds hne5 hS_int4 hsdiff s_star hs_star hs_starS U hU_card hNw_int_eq hNw_eq2 hwU hwz_adj' hS_fib_disj close_cds A hzA hwA hU_sub_A hA_conn hΔ7 hfib6 hfib5 hS_eq hU_sub_S hfib_hit hsing_U3 hsing_U_drop1 hsing_U_drop2 hstar_A hs_star_nz hs_star_nw hs_star_nU v hsv hv_nbig jv hvjv hjv_ne hvs hv_U_ge2 hNvU_pos s₁ hs₁ hs₁U hvs₁ hNvU_er s₂ hs₂ hs₂U hvs₂ hs₁s₂ hsing_U2 hw12 hB hZ hsing_Uset2 huniv hF_ge2 r₁ hr₁U r₂ hr₂U hr₁r₂ htr hvr
          exact hfull_of_S5 w hwS_full s hs
        · -- ¬ w ~ z : the singleton sees all of S
          have hb := (hdegS_lb j w hw).2 hwz_adj
          have h5 : (G.neighborFinset w ∩ S).card = 5 := by
            have hle : (G.neighborFinset w ∩ S).card ≤ 5 :=
              (card_le_card (inter_subset_right : G.neighborFinset w ∩ S ⊆ S)).trans (by omega)
            omega
          exact hfull_of_S5 w h5 s hs
      have hex_w1 : ∃ j₁ : Fin 6, j₁ ≠ i_big ∧ ∃ w₁ ∈ fib j₁,
          (∀ s ∈ S, G.Adj w₁ s) ∧ ((∃ j ≠ i_big, ∃ w ∈ fib j, G.Adj z w) → G.Adj z w₁) := by
        by_cases hzw : ∃ j ≠ i_big, ∃ w ∈ fib j, G.Adj z w
        · obtain ⟨j, hj, w, hw, hzw'⟩ := hzw; exact ⟨j, hj, w, hw, hsing_S' j hj w hw, fun _ => hzw'⟩
        · obtain ⟨j₁, hj₁⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_univ i_big), card_univ, Fintype.card_fin]; omega :
            0 < (Finset.univ.erase i_big).card)
          obtain ⟨w₁, hw₁⟩ := card_pos.mp (by have := hall1 j₁ (mem_erase.mp hj₁).1; omega : 0 < (fib j₁).card)
          exact ⟨j₁, (mem_erase.mp hj₁).1, w₁, hw₁, hsing_S' j₁ (mem_erase.mp hj₁).1 w₁ hw₁, fun h => absurd h hzw⟩
      obtain ⟨j₁, hj₁_ne, w₁, hw₁, hw₁_S, hw₁_z_if⟩ := hex_w1
      by_cases hzw_ex : ∃ j ≠ i_big, ∃ w ∈ fib j, G.Adj z w
      · have hw₁_z := hw₁_z_if hzw_ex
        by_cases hex_edge_SF : ∃ s₀ ∈ S, ∃ v₀ ∈ fib i_big, G.Adj s₀ v₀
        · obtain ⟨s₀, hs₀S, v₀, hv₀F, hs₀v₀⟩ := hex_edge_SF
          let D := ({w₁, s₀} : Finset V)
          have hD_c : D.card ≤ 2 := card_le_two
          have hD_conn : (G.induce (D : Set V)).Connected :=
            isConnectedSet_to_induce_s5 G (isConnectedSet_pair_s5 G (hw₁_S s₀ hs₀S))
          let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
          have hUncov_sub : Uncov ⊆ (fib i_big).erase v₀ := fun v hv => by
            have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
            rcases hpart v with rfl | hvS | ⟨j, hvj⟩
            · exact absurd hw₁_z.symm (hvno w₁ (mem_insert_self _ _))
            · exact absurd (hw₁_S v hvS) (hvno w₁ (mem_insert_self _ _))
            · by_cases hji : j = i_big
              · exact mem_erase.mpr ⟨fun h => hvno s₀ (mem_insert_of_mem (mem_singleton_self _)) (h ▸ hs₀v₀), hji ▸ hvj⟩
              · exact absurd (hsing_S' j hji v hvj s₀ hs₀S).symm (hvno s₀ (mem_insert_of_mem (mem_singleton_self _)))
          have hUncov_le : Uncov.card ≤ Δ - 2 := by
            have h1 := card_le_card hUncov_sub; rw [card_erase_of_mem hv₀F] at h1; omega
          have habs := cds_absorption G hConn D ⟨w₁, mem_insert_self _ _⟩ hD_conn
          have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by omega
          have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
          push_cast at h10r
          have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
          linarith
        · push Not at hex_edge_SF
          obtain ⟨v_init, hv_init⟩ := card_pos.mp (by omega : 0 < (fib i_big).card)
          obtain ⟨a₀, ha₀F, b₀, hb₀F, ha₀b₀⟩ :=
            exists_edge_leaving_k1 G hConn (fib i_big) ⟨v_init, hv_init⟩ ⟨w₁, mem_sdiff.mpr ⟨mem_univ w₁, fun h =>
              (Finset.disjoint_left.mp (hfib_disj (mem_univ i_big) (mem_univ j₁) hj₁_ne.symm)) h hw₁⟩⟩
          have hb₀_z : b₀ = z := by
            rcases hpart b₀ with rfl | hb₀S | ⟨j, hb₀j⟩
            · rfl
            · exact absurd ha₀b₀.symm (hex_edge_SF b₀ hb₀S a₀ ha₀F)
            · exfalso
              by_cases hji : j = i_big
              · exact hb₀F (hji ▸ hb₀j)
              · obtain ⟨⟨haz, haS⟩, hfa⟩ := (mem_filter.mp ha₀F).2
                obtain ⟨⟨hbz, hbS⟩, hfb⟩ := (mem_filter.mp hb₀j).2
                exact hji (hfb.symm.trans ((hno ⟨a₀, haz, haS⟩ ⟨b₀, hbz, hbS⟩ ha₀b₀).symm.trans hfa))
          have ha₀z : G.Adj z a₀ := hb₀_z ▸ ha₀b₀.symm
          have ha₀_S0 : G.neighborFinset a₀ ∩ S = ∅ := eq_empty_iff_forall_notMem.mpr fun s hs =>
            hex_edge_SF s (mem_inter.mp hs).2 a₀ ha₀F ((G.mem_neighborFinset a₀ s).mp (mem_inter.mp hs).1).symm
          obtain ⟨⟨haz, haS⟩, hfa⟩ := (mem_filter.mp ha₀F).2
          have hsub_a0 : G.neighborFinset a₀ ⊆ insert z ((fib i_big).erase a₀) := fun x hx => by
            have hax := (G.mem_neighborFinset a₀ x).mp hx
            by_cases hxz : x = z; exact hxz ▸ mem_insert_self _ _
            by_cases hxS : x ∈ S; exact absurd hax.symm (hex_edge_SF x hxS a₀ ha₀F)
            exact mem_insert_of_mem (mem_erase.mpr ⟨hax.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
              (hno ⟨a₀, haz, haS⟩ ⟨x, hxz, hxS⟩ hax).symm.trans hfa⟩⟩)
          have hdeg_a0 := hrest a₀ haz; rw [← G.card_neighborFinset_eq_degree] at hdeg_a0
          have hmiss_a0 : ((fib i_big).erase a₀ \ G.neighborFinset a₀).card ≤ (fib i_big).card - 5 := by
            have hsub2 : G.neighborFinset a₀ ⊆ insert z (G.neighborFinset a₀ ∩ (fib i_big).erase a₀) := fun x hx => by
              rcases mem_insert.mp (hsub_a0 hx) with rfl | hF
              · exact mem_insert_self _ _
              · exact mem_insert_of_mem (mem_inter.mpr ⟨hx, hF⟩)
            have h1 := (card_le_card hsub2).trans (card_insert_le _ _)
            rw [card_sdiff, card_erase_of_mem ha₀F]; omega
          obtain ⟨s₀, hs₀S⟩ := card_pos.mp (by omega : 0 < S.card)
          let D := ({a₀, z, w₁, s₀} : Finset V)
          have hD_c : D.card ≤ 4 := by
            dsimp only [D]
            have h1 := card_insert_le a₀ ({z, w₁, s₀} : Finset V)
            have h2 := card_insert_le z ({w₁, s₀} : Finset V)
            have h3 := card_insert_le w₁ ({s₀} : Finset V)
            have h3' : ({w₁, s₀} : Finset V).card ≤ 2 := by simpa using h3
            omega
          have hD_conn : (G.induce (D : Set V)).Connected :=
            connected_insert_of_adj G ({z, w₁, s₀} : Finset V)
              (connected_insert_of_adj G ({w₁, s₀} : Finset V)
                (isConnectedSet_to_induce_s5 G (isConnectedSet_pair_s5 G (hw₁_S s₀ hs₀S)))
                z w₁ (mem_insert_self _ _) hw₁_z.symm)
              a₀ z (mem_insert_self _ _) ha₀z
          let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
          have hUncov_sub : Uncov ⊆ (fib i_big).erase a₀ \ G.neighborFinset a₀ := fun v hv => by
            have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
            rcases hpart v with rfl | hvS | ⟨j, hvj⟩
            · exact absurd (mem_insert_of_mem (mem_insert_self _ _)) hvnotD
            · exact absurd (hw₁_S v hvS) (hvno w₁ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))
            · by_cases hji : j = i_big
              · exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hvnotD (h ▸ mem_insert_self _ _), hji ▸ hvj⟩,
                  fun h => hvno a₀ (mem_insert_self _ _) ((G.mem_neighborFinset a₀ v).mp h)⟩
              · exact absurd (hsing_S' j hji v hvj s₀ hs₀S).symm (hvno s₀ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))
          have hUncov_le : Uncov.card ≤ Δ - 6 := (card_le_card hUncov_sub).trans (by omega)
          have habs := cds_absorption G hConn D ⟨a₀, mem_insert_self _ _⟩ hD_conn
          have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by omega
          have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
          push_cast at h10r
          have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
          linarith
      · exact sock_nosz hΔ7 fib hfib_disj hunion_eq hdisj_zS hsum_fib hpart hfib_pos hdegS_lb hfull_of_S5 hS_sub_cov hex_i1 i_big hfib_big hΔ67 S1 hS1_ge4 hoth_le2 hex_2 hall1 hfib_eq hsing_S' j₁ hj₁_ne w₁ hw₁ hw₁_S hw₁_z_if hzw_ex
  · -- `∀ i : Fin 6, (fib i).card ≤ 4` (socket `S5_k5_sock_nobig`)
    exact sock_nobig hΔ7 fib hfib_disj hunion_eq hdisj_zS hsum_fib hpart hfib_pos hdegS_lb hfull_of_S5 hS_sub_cov (fun i => by by_contra h; exact hex_big ⟨i, by omega⟩)
end WOWII190
