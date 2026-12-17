import WOWII190.DelZ_SmallDelta_S6_NonTough

/-!
# R38_S5_k6k7.lean — extracted k = 6 / k = 7 engines

Section 0 helpers (from DelZ_S5_14to17_NonTough_helpers.lean L26-246) plus the
k = 6 / k = 7 engines (delZ_k6_s5_14to17, delZ_k7_s5_14to17, helpers L8471/L9311).
-/

set_option maxHeartbeats 1000000

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Section 0 helpers -/


/-! ### Section 0: Combinatorial & Graph Helpers -/

omit [Fintype V] [DecidableEq V] in
lemma pathVec_of_list_s5 (G : SimpleGraph V) (L : List V) (hpos : 0 < L.length)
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

lemma isTraceable_of_list_s5 (G : SimpleGraph V) (L : List V)
    (hlen : L.length = Fintype.card V) (hpos : 0 < L.length)
    (hnodup : L.Nodup) (hchain : L.IsChain G.Adj) : IsTraceable G := by
  obtain ⟨P, _, _, _⟩ := pathVec_of_list_s5 G L hpos hnodup hchain
  exact isTraceable_of_pathVec_card G P (by omega)

lemma powerset_miss_sum_eq_s5 (G : SimpleGraph V) [DecidableRel G.Adj]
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

lemma exists_zero_miss_powersetCard_s5 (G : SimpleGraph V) [DecidableRel G.Adj]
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

lemma exists_lt_miss_powersetCard_s5 (G : SimpleGraph V) [DecidableRel G.Adj]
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

lemma isConnectedSet_pair_s5 (G : SimpleGraph V) {a b : V} (hab : G.Adj a b) :
    IsConnectedSet G ({a, b} : Finset V) :=
  isConnectedSet_insert_of_adj G (isConnectedSet_singleton G b) (mem_singleton_self b) hab

lemma isConnectedSet_union_adj_s5 (G : SimpleGraph V) {A B : Finset V}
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

lemma isConnectedSet_to_induce_s5 (G : SimpleGraph V) {D : Finset V}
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
lemma reachIn_of_induce {G : SimpleGraph V} {D : Finset V}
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

lemma exists_edge_leaving_sub_s5 (G : SimpleGraph V) (C A : Finset V)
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
lemma exists_edge_leaving_k1 (G : SimpleGraph V) [DecidableRel G.Adj] (hConn : G.Connected)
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

lemma extend_cds_s5 (G : SimpleGraph V) [DecidableRel G.Adj]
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




lemma inter_union_sdiff_s5 {α : Type*} [DecidableEq α] (s t : Finset α) :
    (s ∩ t) ∪ (s \ t) = s := by
  rw [Finset.union_comm]; exact Finset.sdiff_union_inter s t

lemma disjoint_inter_sdiff_s5 {α : Type*} [DecidableEq α] (s t : Finset α) :
    Disjoint (s ∩ t) (s \ t) := by
  rw [Finset.disjoint_left]; intro x h1 h2
  exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2

/-- **Socket (k = 6, `5 ≤ Δ ≤ 7` branch of `delZ_k6_s5_14to17`).**

With `5 ≤ Δ ≤ 7`, a `z`-non-adjacent singleton `w1` of the fibre partition gives a
contradiction.  The draft proved this by the miss-count bound
`∑ v ∈ Q, #(powersetCard 2 (A \ N v)) < (Δ - 2) * #(powersetCard 2 A)`
(`A = N(w1) ∩ S`, `Q = univ \ ({w1} ∪ A)`), which is **false**: see
`STATUS_S5_FIX6.md` §3 (explicit graph: Δ = 7, `|A| = 5`, one 4-fibre, `deg z = 4`,
sum = 53 > 50 = (Δ - 2)·C(5,2)).  That graph violates `Ls G < 10`, so the branch is
presumably still true; it needs a sharper argument using `Ls G < 10`. -/
def S5_k6_sock_5to7 (G : SimpleGraph V) [DecidableRel G.Adj] (hConn : G.Connected) (z : V)
    (Δ : ℕ) (hΔ4 : 4 ≤ Δ) (hΔ7 : Δ ≤ 7) (hn : Fintype.card V = 10 + Δ)
    (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v) (hdz : G.degree z < 5) (hLs : Ls G < 10)
    (S : Finset V) (hzS : z ∉ S) (hScard : S.card = 6)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 7) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) : Prop :=
  ∀ (_h5 : 5 ≤ Δ),
    let fib : Fin 7 → Finset V := fun i =>
      Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = i)
    ∀ (w1 : V), (∃ j : Fin 7, (fib j).card = 1 ∧ w1 ∈ fib j) → ¬ G.Adj z w1 → False

/-! ### Section 5: `k = 6` and `k = 7` (`delZ_k6_s5_14to17`, `delZ_k7_s5_14to17`) -/

lemma delZ_k6_s5_14to17 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {Δ : ℕ}
    (hΔ4 : 4 ≤ Δ) (hΔ7 : Δ ≤ 7) (hn : Fintype.card V = 10 + Δ)
    (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v)
    (hdz : G.degree z < 5) (hLs : Ls G < 10)
    (S : Finset V) (hzS : z ∉ S) (hScard : S.card = 6)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 7)
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hsock : S5_k6_sock_5to7 G hConn z Δ hΔ4 hΔ7 hn hrest hdz hLs S hzS hScard f hf hno) :
    IsTraceable G := by
  classical
  let fib : Fin 7 → Finset V := fun i =>
    Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = i)
  have hfib_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 7)) fib := by
    intro i _ j _ hij; change Disjoint (fib i) (fib j); rw [Finset.disjoint_left]
    intro w hw1 hw2; simp only [fib, mem_filter, mem_univ, true_and] at hw1 hw2
    exact hij (hw1.choose_spec.symm.trans hw2.choose_spec)
  have hfib_ne : ∀ i : Fin 7, 1 ≤ (fib i).card := fun i => by
    obtain ⟨u, hu⟩ := hf i; exact card_pos.mpr ⟨u.1, mem_filter.mpr ⟨mem_univ u.1, u.2, hu⟩⟩
  have hunion_eq : (Finset.univ.biUnion fib) ∪ insert z S = Finset.univ := by
    ext w; simp only [mem_union, mem_biUnion, mem_univ, true_and, mem_insert, iff_true]
    by_cases hwz : w = z; exact Or.inr (Or.inl hwz)
    by_cases hwS : w ∈ S; exact Or.inr (Or.inr hwS)
    exact Or.inl ⟨f ⟨w, hwz, hwS⟩, mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩, rfl⟩⟩
  have hdisj_zS : Disjoint (Finset.univ.biUnion fib) (insert z S) := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    simp only [mem_biUnion, mem_univ, true_and, fib, mem_filter] at hw1
    obtain ⟨_, ⟨hwz, hwS⟩, _⟩ := hw1
    rcases mem_insert.mp hw2 with hweq | hwS'; exact hwz hweq; exact hwS hwS'
  have hsum_fib : ∑ i : Fin 7, (fib i).card = 3 + Δ := by
    have h := congrArg Finset.card hunion_eq
    rw [card_union_of_disjoint hdisj_zS, card_biUnion hfib_disj, card_insert_of_notMem hzS, card_univ] at h
    omega
  let I1 : Finset (Fin 7) := Finset.univ.filter (fun i => (fib i).card = 1)
  let I2 : Finset (Fin 7) := Finset.univ.filter (fun i => 2 ≤ (fib i).card)
  have hI_disj : Disjoint I1 I2 := by
    rw [Finset.disjoint_left]; intro i h1 h2; simp only [I1, I2, mem_filter] at h1 h2; omega
  have hI_un : I1 ∪ I2 = Finset.univ := by
    ext i; simp only [mem_union, I1, I2, mem_filter, mem_univ, true_and, iff_true]
    have := hfib_ne i; omega
  have hI_part : I1.card + I2.card = 7 := by
    have := congrArg Finset.card hI_un
    rw [card_union_of_disjoint hI_disj, card_univ, Fintype.card_fin] at this; exact this
  let W1 : Finset V := I1.biUnion fib
  let R : Finset V := I2.biUnion fib
  have hW1_card : W1.card = I1.card := by
    rw [card_biUnion (hfib_disj.subset (subset_univ _))]
    calc ∑ i ∈ I1, (fib i).card = ∑ _i ∈ I1, 1 := Finset.sum_congr rfl fun i hi => (mem_filter.mp hi).2
      _ = I1.card := by rw [sum_const, smul_eq_mul, mul_one]
  have hR_ge : 2 * I2.card ≤ R.card := by
    rw [card_biUnion (hfib_disj.subset (subset_univ _))]
    calc 2 * I2.card = ∑ _i ∈ I2, 2 := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ i ∈ I2, (fib i).card := Finset.sum_le_sum fun i hi => (mem_filter.mp hi).2
  have hW1_R_sum : W1.card + R.card = 3 + Δ := by
    rw [card_biUnion (hfib_disj.subset (subset_univ _)), card_biUnion (hfib_disj.subset (subset_univ _)),
        ← Finset.sum_union hI_disj, hI_un]; exact hsum_fib
  have hI2_le : I2.card ≤ Δ - 4 := by omega
  have hzW1 : z ∉ W1 := fun h => by
    simp only [W1, mem_biUnion, fib, mem_filter] at h; obtain ⟨_, _, _, ⟨hz, _⟩, _⟩ := h; exact hz rfl
  have hzR : z ∉ R := fun h => by
    simp only [R, mem_biUnion, fib, mem_filter] at h; obtain ⟨_, _, _, ⟨hz, _⟩, _⟩ := h; exact hz rfl
  have hdisjSW1 : Disjoint S W1 := by
    rw [Finset.disjoint_left]; intro x hxS hxW
    simp only [W1, mem_biUnion, fib, mem_filter] at hxW; obtain ⟨_, _, _, ⟨_, hnS⟩, _⟩ := hxW; exact hnS hxS
  have hdisjSR : Disjoint S R := by
    rw [Finset.disjoint_left]; intro x hxS hxR
    simp only [R, mem_biUnion, fib, mem_filter] at hxR; obtain ⟨_, _, _, ⟨_, hnS⟩, _⟩ := hxR; exact hnS hxS
  have hdisjW1R : Disjoint W1 R := by
    rw [Finset.disjoint_left]; intro x hxW hxR
    simp only [W1, R, mem_biUnion] at hxW hxR
    obtain ⟨i1, hi1, h1⟩ := hxW; obtain ⟨i2, hi2, h2⟩ := hxR
    exact (Finset.disjoint_left.mp (hfib_disj (mem_univ i1) (mem_univ i2)
      (fun h => (Finset.disjoint_left.mp hI_disj) hi1 (h ▸ hi2)))) h1 h2
  have hpart_all : ∀ v : V, v = z ∨ v ∈ S ∨ v ∈ W1 ∨ v ∈ R := fun v => by
    by_cases hvz : v = z; exact Or.inl hvz
    by_cases hvS : v ∈ S; exact Or.inr (Or.inl hvS)
    have hfib : v ∈ Finset.univ.biUnion fib := by
      have := hunion_eq ▸ mem_univ v
      rcases mem_union.mp this with h1 | h2; exact h1
      exfalso; rcases mem_insert.mp h2 with hveq | hS; exact hvz hveq; exact hvS hS
    obtain ⟨i, _, hvi⟩ := mem_biUnion.mp hfib
    by_cases h1 : (fib i).card = 1
    · exact Or.inr (Or.inr (Or.inl (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, h1⟩, hvi⟩)))
    · have := hfib_ne i
      exact Or.inr (Or.inr (Or.inr (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, by omega⟩, hvi⟩)))
  have hW1_nbr : ∀ w ∈ W1, G.neighborFinset w ⊆ insert z S := fun w hw => by
    simp only [W1, mem_biUnion, I1, mem_filter, mem_univ, true_and] at hw
    obtain ⟨i, _, hwi⟩ := hw; obtain ⟨⟨hwz, hwS⟩, hfw⟩ := (mem_filter.mp hwi).2
    intro x hx; have hadj : G.Adj w x := (G.mem_neighborFinset w x).mp hx
    by_cases hxz : x = z; rw [hxz]; exact mem_insert_self z S
    by_cases hxS : x ∈ S; exact mem_insert_of_mem hxS
    exfalso
    have hxi : x ∈ fib i := mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨w, hwz, hwS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfw⟩
    have hpair : ({w, x} : Finset V) ⊆ fib i := fun y hy => by
      rcases mem_insert.mp hy with hyeq | hy'; rw [hyeq]; exact hwi; rw [mem_singleton.mp hy']; exact hxi
    have := card_le_card hpair; rw [card_pair hadj.ne] at this; omega
  have hW1_degS : ∀ w ∈ W1, 4 ≤ (G.neighborFinset w ∩ S).card := fun w hw => by
    have hsub : G.neighborFinset w ⊆ insert z (G.neighborFinset w ∩ S) := fun x hx => by
      rcases mem_insert.mp (hW1_nbr w hw hx) with hxz | hxS
      · rw [hxz]; exact mem_insert_self z _
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hx, hxS⟩)
    have h1 := card_le_card hsub; have h2 := card_insert_le (a := z) (s := G.neighborFinset w ∩ S)
    have hdeg := hrest w (fun h => hzW1 (h ▸ hw)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  have hW1_degS_nz : ∀ w ∈ W1, ¬ G.Adj z w → 5 ≤ (G.neighborFinset w ∩ S).card := fun w hw hnz => by
    have hsub : G.neighborFinset w ⊆ G.neighborFinset w ∩ S := fun x hx => by
      rcases mem_insert.mp (hW1_nbr w hw hx) with hxz | hxS
      · exact absurd (hxz ▸ (G.mem_neighborFinset w x).mp hx).symm hnz
      · exact mem_inter.mpr ⟨hx, hxS⟩
    have h1 := card_le_card hsub
    have hdeg := hrest w (fun h => hzW1 (h ▸ hw)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  have hfib_le : ∀ i : Fin 7, (fib i).card ≤ Δ - 3 := fun i => by
    have hother : 6 ≤ ∑ j ∈ Finset.univ.erase i, (fib j).card := by
      calc 6 = ∑ _j ∈ Finset.univ.erase i, 1 := by
            rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        _ ≤ _ := Finset.sum_le_sum fun j _ => hfib_ne j
    have hsplit := Finset.add_sum_erase Finset.univ (fun j => (fib j).card) (mem_univ i)
    have htot : (fib i).card + ∑ j ∈ Finset.univ.erase i, (fib j).card = 3 + Δ := by rw [hsplit]; exact hsum_fib
    omega
  by_cases hΔ4_eq : Δ = 4
  · -- `Δ = 4`: `W1.card = 7, R = ∅, n = 14`.
    have hR0 : R = ∅ := card_eq_zero.mp (by omega)
    have hW1c : W1.card = 7 := by omega
    by_cases hNzW : ∃ z1 ∈ W1, G.Adj z z1
    · obtain ⟨z1, hz1W, hzz1⟩ := hNzW
      let W' := W1.erase z1
      have hW'c : W'.card = 6 := by rw [card_erase_of_mem hz1W]; omega
      have hdisjSW' : Disjoint S W' := Disjoint.mono_right (erase_subset z1 W1) hdisjSW1
      by_cases hS3 : ∀ x ∈ S, 3 ≤ (G.neighborFinset x ∩ W').card
      · have hore : ∀ x ∈ S, ∀ y ∈ W', ¬ G.Adj x y → 6 + 1 ≤ (G.neighborFinset x ∩ W').card + (G.neighborFinset y ∩ S).card :=
          fun x hx y hy _ => by have h1 := hS3 x hx; have h2 := hW1_degS y (mem_erase.mp hy).2; omega
        obtain ⟨fx, fy, hfx_inj, hfy_inj, hfx_S, hfy_W', hs1, hs2⟩ :=
          bipartite_hamCycle_of_ore G S W' hdisjSW' (k := 6) (by omega) hScard hW'c hore
        have hfx_surj : ∀ y ∈ S, ∃ i : Fin 6, fx i = y := fun y hy => by
          have hsub : Finset.univ.image fx ⊆ S := fun x hx => by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hfx_S i
          have heq : Finset.univ.image fx = S :=
            Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ hfx_inj, Finset.card_univ, Fintype.card_fin]; omega)
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (heq ▸ hy)
          exact ⟨i, hi⟩
        obtain ⟨x0, hx0⟩ := card_pos.mp (by have := hW1_degS z1 hz1W; omega : 0 < (G.neighborFinset z1 ∩ S).card)
        obtain ⟨r, hfxr⟩ := hfx_surj x0 (mem_inter.mp hx0).2
        have hadj_z1r : G.Adj z1 (fx r) := hfxr ▸ (G.mem_neighborFinset z1 x0).mp (mem_inter.mp hx0).1
        obtain ⟨P, hP0, _, hPSW'⟩ := bipartiteCycle_path_xy G S W' hdisjSW' (by omega) fx fy hfx_inj hfy_inj hfx_S hfy_W' hs1 hs2 r
        have hz1_not : ∀ i, P.f i ≠ z1 := fun i h => by
          rcases mem_union.mp (h ▸ hPSW' i) with hS | hW'
          · exact (Finset.disjoint_left.mp hdisjSW1) hS hz1W
          · exact (mem_erase.mp hW').1 rfl
        let Q1 := P.consHead z1 hz1_not (hP0 ▸ hadj_z1r)
        have hz_not : ∀ i, Q1.f i ≠ z := fun i h => by
          dsimp only [Q1, PathVec.consHead] at h; split_ifs at h
          · exact hzW1 (h ▸ hz1W)
          · rcases mem_union.mp (h ▸ hPSW' _) with hS | hW'
            · exact hzS hS
            · exact hzW1 (mem_erase.mp hW').2
        let Q2 := Q1.consHead z hz_not (by simp [Q1, PathVec.consHead]; exact hzz1)
        exact isTraceable_of_pathVec_card G Q2 (by omega)
      · exfalso; push Not at hS3
        obtain ⟨x0, hx0S, hx0_le2⟩ := hS3
        have hW'nz_ge3 : 3 ≤ (W' \ G.neighborFinset z).card := by
          have hs' : G.neighborFinset z ∩ W' ⊆ (G.neighborFinset z).erase z1 := fun w hw =>
            mem_erase.mpr ⟨(mem_erase.mp (mem_inter.mp hw).2).1, (mem_inter.mp hw).1⟩
          have hc := card_le_card hs'
          rw [card_erase_of_mem ((G.mem_neighborFinset z z1).mpr hzz1), G.card_neighborFinset_eq_degree] at hc
          rw [card_sdiff]; omega
        have hb1_ex : 0 < ((W' \ G.neighborFinset z) \ (G.neighborFinset x0 ∩ W')).card := by
          have hc := card_le_card (inter_subset_right : (W' \ G.neighborFinset z) ∩ (G.neighborFinset x0 ∩ W') ⊆ G.neighborFinset x0 ∩ W')
          rw [card_sdiff]; rw [inter_comm] at hc; omega
        obtain ⟨b1, hb1⟩ := card_pos.mp hb1_ex
        have hb1W' : b1 ∈ W' := (mem_sdiff.mp (mem_sdiff.mp hb1).1).1
        have hb1W : b1 ∈ W1 := erase_subset _ _ hb1W'
        have hb1nz : ¬ G.Adj z b1 := fun h => (mem_sdiff.mp (mem_sdiff.mp hb1).1).2 ((G.mem_neighborFinset z b1).mpr h)
        have hb1nx0 : ¬ G.Adj x0 b1 := fun h => (mem_sdiff.mp hb1).2 (mem_inter.mpr ⟨(G.mem_neighborFinset x0 b1).mpr h, hb1W'⟩)
        let A := S.erase x0
        have hAS : A ⊆ S := erase_subset _ _
        have hAc : A.card = 5 := by rw [card_erase_of_mem hx0S, hScard]
        have hA_b1 : A ⊆ G.neighborFinset b1 := by
          have hsub : G.neighborFinset b1 ∩ S ⊆ A := fun s hs =>
            mem_erase.mpr ⟨fun h => hb1nx0 (h ▸ ((G.mem_neighborFinset b1 s).mp (mem_inter.mp hs).1).symm), (mem_inter.mp hs).2⟩
          have h5 := hW1_degS_nz b1 hb1W hb1nz
          exact (eq_of_subset_of_card_le hsub (by omega)).symm ▸ inter_subset_left
        have hx0_hit : x0 ∈ G.neighborFinset z1 ∨ (G.neighborFinset x0 ∩ A).Nonempty := by
          by_contra hno_hit; push Not at hno_hit
          have hsub : G.neighborFinset x0 ⊆ insert z (G.neighborFinset x0 ∩ W') := fun t ht => by
            have hxt := (G.mem_neighborFinset x0 t).mp ht
            rcases hpart_all t with rfl | htS | htW | htR
            · exact mem_insert_self _ _
            · exfalso; by_cases htx : t = x0; exact G.irrefl (htx ▸ hxt)
              exact (notMem_empty t) (hno_hit.2 ▸ mem_inter.mpr ⟨ht, mem_erase.mpr ⟨htx, htS⟩⟩)
            · by_cases htz1 : t = z1
              · exact absurd ((G.mem_neighborFinset z1 x0).mpr ((G.mem_neighborFinset x0 z1).mp (htz1 ▸ ht)).symm) hno_hit.1
              · exact mem_insert_of_mem (mem_inter.mpr ⟨ht, mem_erase.mpr ⟨htz1, htW⟩⟩)
            · rw [hR0] at htR; exact absurd htR (notMem_empty t)
          have h1 := (card_le_card hsub).trans (card_insert_le _ _)
          have hdeg := hrest x0 (fun h => hzS (h ▸ hx0S)); rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
        let Q := (if G.Adj x0 z1 then insert z1 (W'.erase b1) else insert z1 (insert x0 (W'.erase b1)))
        have hApow : (A.powersetCard 2).card = 10 := by rw [card_powersetCard, hAc]; decide
        have hsum_Q : ∑ v ∈ Q, ((A \ G.neighborFinset v).powersetCard 2).card < (A.powersetCard 2).card := by
          have hW_miss : ∑ w ∈ W'.erase b1, ((A \ G.neighborFinset w).powersetCard 2).card ≤ 3 := by
            have hsplit : W'.erase b1 = ((W'.erase b1) ∩ G.neighborFinset z) ∪ ((W'.erase b1) \ G.neighborFinset z) :=
              (inter_union_sdiff_s5 (W'.erase b1) (G.neighborFinset z)).symm
            rw [hsplit, sum_union (disjoint_inter_sdiff_s5 (W'.erase b1) (G.neighborFinset z))]
            have h1 : ∑ w ∈ (W'.erase b1) ∩ G.neighborFinset z, ((A \ G.neighborFinset w).powersetCard 2).card ≤ ((W'.erase b1) ∩ G.neighborFinset z).card := by
              have hle : ∑ w ∈ (W'.erase b1) ∩ G.neighborFinset z, ((A \ G.neighborFinset w).powersetCard 2).card ≤ ∑ _w ∈ (W'.erase b1) ∩ G.neighborFinset z, (1 : ℕ) := Finset.sum_le_sum fun w hw => by
                have hwW := erase_subset _ _ (erase_subset _ _ (mem_inter.mp hw).1)
                have hsub : A \ G.neighborFinset w ⊆ S \ G.neighborFinset w := sdiff_subset_sdiff hAS Subset.rfl
                have hc : (A \ G.neighborFinset w).card ≤ 2 := by
                  have h1 : (A \ G.neighborFinset w).card = A.card - (G.neighborFinset w ∩ A).card := card_sdiff
                  have h2 : (S \ G.neighborFinset w).card = S.card - (G.neighborFinset w ∩ S).card := card_sdiff
                  have h3 : (A \ G.neighborFinset w).card ≤ (S \ G.neighborFinset w).card := card_le_card hsub
                  have h4 := hW1_degS w hwW
                  omega
                rw [card_powersetCard]; have hch := Nat.choose_le_choose 2 hc; simp at hch; exact hch
              rwa [Finset.sum_const, smul_eq_mul, mul_one] at hle
            have h2 : ∑ w ∈ (W'.erase b1) \ G.neighborFinset z, ((A \ G.neighborFinset w).powersetCard 2).card = 0 :=
              sum_eq_zero fun w hw => by
                have hwW := erase_subset _ _ (erase_subset _ _ (mem_sdiff.mp hw).1)
                have hnz : ¬ G.Adj z w := fun h => (mem_sdiff.mp hw).2 ((G.mem_neighborFinset z w).mpr h)
                have hsub : A \ G.neighborFinset w ⊆ S \ G.neighborFinset w := sdiff_subset_sdiff hAS Subset.rfl
                have hc : (A \ G.neighborFinset w).card ≤ 1 := by
                  have h1 : (A \ G.neighborFinset w).card = A.card - (G.neighborFinset w ∩ A).card := card_sdiff
                  have h2 : (S \ G.neighborFinset w).card = S.card - (G.neighborFinset w ∩ S).card := card_sdiff
                  have h3 : (A \ G.neighborFinset w).card ≤ (S \ G.neighborFinset w).card := card_le_card hsub
                  have h4 := hW1_degS_nz w hwW hnz
                  omega
                rw [card_powersetCard]; have hch := Nat.choose_le_choose 2 hc; simp at hch; exact hch
            have hz_le3 : ((W'.erase b1) ∩ G.neighborFinset z).card ≤ 3 := by
              have hsub : (W'.erase b1) ∩ G.neighborFinset z ⊆ (G.neighborFinset z).erase z1 := fun w hw =>
                mem_erase.mpr ⟨(mem_erase.mp (erase_subset _ _ (mem_inter.mp hw).1)).1, (mem_inter.mp hw).2⟩
              have hc := card_le_card hsub; rw [card_erase_of_mem ((G.mem_neighborFinset z z1).mpr hzz1), G.card_neighborFinset_eq_degree] at hc; omega
            omega
          have hz1_nW : z1 ∉ W'.erase b1 := fun h => (mem_erase.mp (erase_subset _ _ h)).1 rfl
          have hx0_nW : x0 ∉ W'.erase b1 := fun h => (Finset.disjoint_left.mp hdisjSW1) hx0S (erase_subset _ _ (erase_subset _ _ h))
          have hz1_nx0 : z1 ≠ x0 := fun h => (Finset.disjoint_left.mp hdisjSW1) hx0S (h ▸ hz1W)
          by_cases hxz1 : G.Adj x0 z1
          · have hQ_eq : Q = insert z1 (W'.erase b1) := if_pos hxz1
            rw [hQ_eq, sum_insert hz1_nW]
            have hz1_m : ((A \ G.neighborFinset z1).powersetCard 2).card ≤ 1 := by
              have hsub : A \ G.neighborFinset z1 ⊆ S \ G.neighborFinset z1 := sdiff_subset_sdiff hAS Subset.rfl
              have hc : (A \ G.neighborFinset z1).card ≤ 2 := by
                have hA1 : (G.neighborFinset z1 ∩ A).card = (G.neighborFinset z1 ∩ S).card - 1 := by
                  have hxA : x0 ∈ G.neighborFinset z1 ∩ S :=
                    mem_inter.mpr ⟨(G.mem_neighborFinset z1 x0).mpr hxz1.symm, hx0S⟩
                  have hAeq : G.neighborFinset z1 ∩ A = (G.neighborFinset z1 ∩ S).erase x0 := by
                    ext s; constructor
                    · intro hs
                      obtain ⟨h1s, h2s⟩ := mem_inter.mp hs
                      exact mem_erase.mpr ⟨(mem_erase.mp h2s).1, mem_inter.mpr ⟨h1s, erase_subset _ _ h2s⟩⟩
                    · intro hs
                      obtain ⟨hne, h2s⟩ := mem_erase.mp hs
                      exact mem_inter.mpr ⟨(mem_inter.mp h2s).1, mem_erase.mpr ⟨hne, (mem_inter.mp h2s).2⟩⟩
                  rw [hAeq, card_erase_of_mem hxA]
                have hA2 : (A \ G.neighborFinset z1).card = A.card - (G.neighborFinset z1 ∩ A).card := card_sdiff
                have hA3 := hW1_degS z1 hz1W
                omega
              rw [card_powersetCard]; have hch := Nat.choose_le_choose 2 hc; simp at hch; exact hch
            omega
          · have hQ_eq : Q = insert z1 (insert x0 (W'.erase b1)) := if_neg hxz1
            have hx0_inA : (G.neighborFinset x0 ∩ A).Nonempty :=
              hx0_hit.resolve_left fun h => hxz1 ((G.mem_neighborFinset z1 x0).mp h).symm
            have hx0_m : ((A \ G.neighborFinset x0).powersetCard 2).card ≤ 6 := by
              have hc : (A \ G.neighborFinset x0).card ≤ 4 := by
                rw [card_sdiff]; have := card_pos.mpr hx0_inA; omega
              rw [card_powersetCard]; have hch := Nat.choose_le_choose 2 hc; exact hch.trans (by decide)
            have hz1_m : ((A \ G.neighborFinset z1).powersetCard 2).card = 0 := by
              have hsub : A \ G.neighborFinset z1 ⊆ (S \ G.neighborFinset z1).erase x0 := fun s hs =>
                mem_erase.mpr ⟨(mem_erase.mp (mem_sdiff.mp hs).1).1, mem_sdiff.mpr ⟨hAS (mem_sdiff.mp hs).1, (mem_sdiff.mp hs).2⟩⟩
              have hx0_nNz1 : x0 ∈ S \ G.neighborFinset z1 := mem_sdiff.mpr ⟨hx0S, fun h => hxz1 ((G.mem_neighborFinset z1 x0).mp h).symm⟩
              have hc : (A \ G.neighborFinset z1).card ≤ 1 := by
                have := card_le_card hsub; rw [card_erase_of_mem hx0_nNz1] at this
                have hS2 : (S \ G.neighborFinset z1).card = S.card - (G.neighborFinset z1 ∩ S).card := card_sdiff
                rw [hS2, hScard] at this
                have := hW1_degS z1 hz1W
                omega
              rw [card_powersetCard]; have hch := Nat.choose_le_choose 2 hc; simp at hch; exact hch
            rw [hQ_eq, sum_insert (fun h => by rcases mem_insert.mp h with h1 | h2; exact hz1_nx0 h1; exact hz1_nW h2),
                sum_insert hx0_nW]; omega
        obtain ⟨S', hS'mem, hS'0⟩ := exists_zero_miss_powersetCard_s5 G A Q 2 hsum_Q
        obtain ⟨hS'sub, hS'c⟩ := mem_powersetCard.mp hS'mem
        have hz1_S' : ∃ s ∈ S', G.Adj s z1 := hS'0 z1 (by dsimp only [Q]; split_ifs <;> exact mem_insert_self _ _)
        obtain ⟨sz1, hsz1S', hz1_sz1⟩ := hz1_S'
        let D := insert z1 (insert b1 S')
        have hD_c : D.card ≤ 4 := (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by omega)))
        have hD_conn : (G.induce (D : Set V)).Connected :=
          connected_insert_of_adj G (insert b1 S')
            (connected_insert_star G b1 S' fun s hs => (G.mem_neighborFinset b1 s).mp (hA_b1 (hS'sub hs)))
            z1 sz1 (mem_insert_of_mem hsz1S') hz1_sz1
        let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
        have hUncov_0 : Uncov = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
          have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
          rcases hpart_all v with rfl | hvS | hvW | hvR
          · exact hvno z1 (mem_insert_self _ _) hzz1.symm
          · by_cases hvx0 : v = x0
            · by_cases hxz1 : G.Adj x0 z1
              · exact hvno z1 (mem_insert_self _ _) (hvx0 ▸ hxz1.symm)
              · obtain ⟨s, hs, hsv⟩ := hS'0 v (by dsimp only [Q]; rw [if_neg hxz1, hvx0]; exact mem_insert_of_mem (mem_insert_self _ _))
                exact hvno s (mem_insert_of_mem (mem_insert_of_mem hs)) hsv
            · exact hvno b1 (mem_insert_of_mem (mem_insert_self _ _)) ((G.mem_neighborFinset b1 v).mp (hA_b1 (mem_erase.mpr ⟨hvx0, hvS⟩)))
          · by_cases hvz1 : v = z1; exact hvnotD (hvz1 ▸ mem_insert_self _ _)
            by_cases hvb1 : v = b1; exact hvnotD (hvb1 ▸ mem_insert_of_mem (mem_insert_self _ _))
            have hvWb : v ∈ W'.erase b1 := mem_erase.mpr ⟨hvb1, mem_erase.mpr ⟨hvz1, hvW⟩⟩
            obtain ⟨s, hs, hsv⟩ := hS'0 v (by dsimp only [Q]; split_ifs <;> exact mem_insert_of_mem (by
              first | exact hvWb | exact mem_insert_of_mem hvWb))
            exact hvno s (mem_insert_of_mem (mem_insert_of_mem hs)) hsv
          · rw [hR0] at hvR; exact absurd hvR (notMem_empty v)
        have habs := cds_absorption G hConn D ⟨z1, mem_insert_self _ _⟩ hD_conn
        have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by rw [hUncov_0, card_empty]; omega
        have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
        push_cast at h10r
        have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
        linarith
    · -- `¬ hNzW`: `∀ w ∈ W1, ¬ G.Adj z w`, so `∀ w ∈ W1, 5 ≤ (G.neighborFinset w ∩ S).card`!
      exfalso; push Not at hNzW
      obtain ⟨w1, hw1W⟩ := card_pos.mp (by omega : 0 < W1.card)
      obtain ⟨vz, hvzN⟩ := (show (G.neighborFinset z).Nonempty from by
        by_contra h0
        obtain ⟨wk⟩ := hConn z w1
        cases wk with
        | nil => exact hzW1 hw1W
        | @cons _ y _ hadj _ =>
          exact h0 ⟨y, (G.mem_neighborFinset z y).mpr hadj⟩)
      have hzvz : G.Adj z vz := (G.mem_neighborFinset z vz).mp hvzN
      have hvzS : vz ∈ S := by
        rcases hpart_all vz with rfl | hS | hW | hR
        · exact absurd hzvz G.irrefl
        · exact hS
        · exact absurd hzvz (hNzW vz hW)
        · rw [hR0] at hR; exact absurd hR (notMem_empty vz)
      have hW1_cov2 : ∀ s1 ∈ S, ∀ s2 ∈ S, s1 ≠ s2 → ∀ w ∈ W1, G.Adj s1 w ∨ G.Adj s2 w := fun s1 hs1 s2 hs2 hne w hw => by
        by_contra h; push Not at h
        have hsub : ({s1, s2} : Finset V) ⊆ S \ G.neighborFinset w := fun s hs => by
          rcases mem_insert.mp hs with h1 | hs'
          · rw [h1]; exact mem_sdiff.mpr ⟨hs1, fun ha => h.1 ((G.mem_neighborFinset w s1).mp ha).symm⟩
          · rw [mem_singleton.mp hs']; exact mem_sdiff.mpr ⟨hs2, fun ha => h.2 ((G.mem_neighborFinset w s2).mp ha).symm⟩
        have h1 := card_le_card hsub; rw [card_pair hne, card_sdiff] at h1
        have := hW1_degS_nz w hw (hNzW w hw); omega
      by_cases hw1_vz : G.Adj w1 vz
      · obtain ⟨s2, hs2⟩ := card_pos.mp (by
          rw [card_erase_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset w1 vz).mpr hw1_vz, hvzS⟩)]
          have := hW1_degS_nz w1 hw1W (hNzW w1 hw1W); omega : 0 < ((G.neighborFinset w1 ∩ S).erase vz).card)
        have hs2ne : s2 ≠ vz := (mem_erase.mp hs2).1
        have hs2S : s2 ∈ S := (mem_inter.mp (mem_erase.mp hs2).2).2
        have hw1s2 : G.Adj w1 s2 := (G.mem_neighborFinset w1 s2).mp (mem_inter.mp (mem_erase.mp hs2).2).1
        let D := ({w1, vz, s2} : Finset V)
        have hD_c : D.card ≤ 3 := (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton])))
        have hD_conn : (G.induce (D : Set V)).Connected := by
          have h := connected_insert_of_adj G ({w1, vz} : Finset V)
            (isConnectedSet_to_induce_s5 G (isConnectedSet_pair_s5 G hw1_vz))
            s2 w1 (mem_insert_self _ _) hw1s2
          have heq : (({s2, w1, vz} : Finset V) : Set V) = (D : Set V) := by
            dsimp only [D]; congr 1; ext x
            simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          rw [heq] at h; exact h
        let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
        have hUncov_sub : Uncov ⊆ S \ G.neighborFinset w1 := fun v hv => by
          have hvno := (mem_filter.mp hv).2
          rcases hpart_all v with rfl | hvS | hvW | hvR
          · exact absurd hzvz.symm (hvno vz (mem_insert_of_mem (mem_insert_self _ _)))
          · exact mem_sdiff.mpr ⟨hvS, fun h => hvno w1 (mem_insert_self _ _) ((G.mem_neighborFinset w1 v).mp h)⟩
          · rcases hW1_cov2 vz hvzS s2 hs2S hs2ne.symm v hvW with h1 | h2
            · exact absurd h1 (hvno vz (mem_insert_of_mem (mem_insert_self _ _)))
            · exact absurd h2 (hvno s2 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
          · rw [hR0] at hvR; exact absurd hvR (notMem_empty v)
        have hUncov_le : Uncov.card ≤ 1 := by
          have h1 := card_le_card hUncov_sub; rw [card_sdiff] at h1
          have := hW1_degS_nz w1 hw1W (hNzW w1 hw1W); omega
        have habs := cds_absorption G hConn D ⟨w1, mem_insert_self _ _⟩ hD_conn
        have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by omega
        have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
        push_cast at h10r
        have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
        linarith
      · have hNw1_eq : G.neighborFinset w1 ∩ S = S.erase vz := by
          have hsub : G.neighborFinset w1 ∩ S ⊆ S.erase vz := fun s hs =>
            mem_erase.mpr ⟨fun h => hw1_vz (h ▸ (G.mem_neighborFinset w1 s).mp (mem_inter.mp hs).1), (mem_inter.mp hs).2⟩
          have := hW1_degS_nz w1 hw1W (hNzW w1 hw1W)
          exact eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hvzS, hScard]; omega)
        by_cases hvz_S : (G.neighborFinset vz ∩ (S.erase vz)).Nonempty
        · obtain ⟨s1, hs1⟩ := hvz_S
          have hs1_er := (mem_inter.mp hs1).2
          have hs1ne : s1 ≠ vz := (mem_erase.mp hs1_er).1
          have hs1S : s1 ∈ S := erase_subset _ _ hs1_er
          have hvzs1 : G.Adj vz s1 := (G.mem_neighborFinset vz s1).mp (mem_inter.mp hs1).1
          have hw1s1 : G.Adj w1 s1 := (G.mem_neighborFinset w1 s1).mp (mem_inter.mp (hNw1_eq ▸ hs1_er)).1
          let D := ({w1, s1, vz} : Finset V)
          have hD_c : D.card ≤ 3 := (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton])))
          have hD_conn : (G.induce (D : Set V)).Connected := by
            have h := connected_insert_of_adj G ({w1, s1} : Finset V)
              (isConnectedSet_to_induce_s5 G (isConnectedSet_pair_s5 G hw1s1))
              vz s1 (mem_insert_of_mem (mem_singleton_self _)) hvzs1.symm
            have heq : (({vz, w1, s1} : Finset V) : Set V) = (D : Set V) := by
              dsimp only [D]; congr 1; ext x
              simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
            rw [heq] at h; exact h
          let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
          have hUncov_0 : Uncov = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
            have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
            rcases hpart_all v with rfl | hvS | hvW | hvR
            · exact hvno vz (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))) hzvz.symm
            · by_cases hvv : v = vz; exact hvnotD (hvv ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
              exact hvno w1 (mem_insert_self _ _) ((G.mem_neighborFinset w1 v).mp (mem_inter.mp (hNw1_eq ▸ mem_erase.mpr ⟨hvv, hvS⟩)).1)
            · rcases hW1_cov2 s1 hs1S vz hvzS hs1ne v hvW with h1 | h2
              · exact hvno s1 (mem_insert_of_mem (mem_insert_self _ _)) h1
              · exact hvno vz (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))) h2
            · rw [hR0] at hvR; exact absurd hvR (notMem_empty v)
          have habs := cds_absorption G hConn D ⟨w1, mem_insert_self _ _⟩ hD_conn
          have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by rw [hUncov_0, card_empty]; omega
          have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
          push_cast at h10r
          have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
          linarith
        · have hvz_W : (G.neighborFinset vz ∩ W1.erase w1).Nonempty := by
            by_contra h0; rw [not_nonempty_iff_eq_empty] at h0
            have hsub : G.neighborFinset vz ⊆ ({z} : Finset V) := fun t ht => by
              have hvt := (G.mem_neighborFinset vz t).mp ht
              rcases hpart_all t with rfl | htS | htW | htR
              · exact mem_singleton_self _
              · exfalso; by_cases htv : t = vz; exact G.irrefl (htv ▸ hvt)
                exact hvz_S ⟨t, mem_inter.mpr ⟨ht, mem_erase.mpr ⟨htv, htS⟩⟩⟩
              · exfalso; by_cases htw : t = w1; exact hw1_vz (htw ▸ hvt.symm)
                have : t ∈ G.neighborFinset vz ∩ W1.erase w1 := mem_inter.mpr ⟨ht, mem_erase.mpr ⟨htw, htW⟩⟩
                rw [h0] at this; exact notMem_empty t this
              · rw [hR0] at htR; exact absurd htR (notMem_empty t)
            have h1 := card_le_card hsub; rw [card_singleton, G.card_neighborFinset_eq_degree] at h1
            have hdeg := hrest vz (fun h => hzS (h ▸ hvzS)); omega
          obtain ⟨w2, hw2⟩ := hvz_W
          have hw2W := erase_subset _ _ (mem_inter.mp hw2).2
          have hvzw2 : G.Adj vz w2 := (G.mem_neighborFinset vz w2).mp (mem_inter.mp hw2).1
          have hw2_S : (G.neighborFinset w2 ∩ S.erase vz).Nonempty := by
            have h1 := hW1_degS_nz w2 hw2W (hNzW w2 hw2W)
            have hsub : G.neighborFinset w2 ∩ S ⊆ insert vz (G.neighborFinset w2 ∩ S.erase vz) := fun s hs => by
              by_cases hsv : s = vz; exact hsv ▸ mem_insert_self _ _
              exact mem_insert_of_mem (mem_inter.mpr ⟨(mem_inter.mp hs).1, mem_erase.mpr ⟨hsv, (mem_inter.mp hs).2⟩⟩)
            have h2 := (card_le_card hsub).trans (card_insert_le _ _)
            exact card_pos.mp (by omega)
          obtain ⟨s1, hs1⟩ := hw2_S
          have hs1_er := (mem_inter.mp hs1).2
          have hs1ne : s1 ≠ vz := (mem_erase.mp hs1_er).1
          have hs1S : s1 ∈ S := erase_subset _ _ hs1_er
          have hw2s1 : G.Adj w2 s1 := (G.mem_neighborFinset w2 s1).mp (mem_inter.mp hs1).1
          have hw1s1 : G.Adj w1 s1 := (G.mem_neighborFinset w1 s1).mp (mem_inter.mp (hNw1_eq ▸ hs1_er)).1
          let D := ({w1, s1, w2, vz} : Finset V)
          have hD_c : D.card ≤ 4 := (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
            (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton])))))
          have hD_conn : (G.induce (D : Set V)).Connected :=
            connected_insert_of_adj G ({s1, w2, vz} : Finset V)
              (connected_insert_of_adj G ({w2, vz} : Finset V)
                (isConnectedSet_to_induce_s5 G (isConnectedSet_pair_s5 G hvzw2.symm))
                s1 w2 (mem_insert_self _ _) hw2s1)
              w1 s1 (mem_insert_self _ _) hw1s1.symm
          let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
          have hUncov_0 : Uncov = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
            have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
            rcases hpart_all v with rfl | hvS | hvW | hvR
            · exact hvno vz (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))) hzvz.symm
            · by_cases hvv : v = vz; exact hvnotD (hvv ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
              exact hvno w1 (mem_insert_self _ _) ((G.mem_neighborFinset w1 v).mp (mem_inter.mp (hNw1_eq ▸ mem_erase.mpr ⟨hvv, hvS⟩)).1)
            · rcases hW1_cov2 s1 hs1S vz hvzS hs1ne v hvW with h1 | h2
              · exact hvno s1 (mem_insert_of_mem (mem_insert_self _ _)) h1
              · exact hvno vz (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))) h2
            · rw [hR0] at hvR; exact absurd hvR (notMem_empty v)
          have habs := cds_absorption G hConn D ⟨w1, mem_insert_self _ _⟩ hD_conn
          have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by rw [hUncov_0, card_empty]; omega
          have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
          push_cast at h10r
          have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
          linarith
  · -- `5 ≤ Δ ≤ 7`: `exists_lt_miss_powersetCard_s5` directly!
    exfalso
    have hmiss_bound : ∀ A : Finset V, A ⊆ S → ∀ v : V,
        ((A \ G.neighborFinset v).powersetCard 2).card ≤ Nat.choose (6 - (G.neighborFinset v ∩ S).card) 2 := fun A hAS v => by
      have hsub : A \ G.neighborFinset v ⊆ S \ G.neighborFinset v := sdiff_subset_sdiff hAS Subset.rfl
      have hc : (A \ G.neighborFinset v).card ≤ 6 - (G.neighborFinset v ∩ S).card := by
        have h1 : (A \ G.neighborFinset v).card ≤ (S \ G.neighborFinset v).card := card_le_card hsub
        have h2 : (S \ G.neighborFinset v).card = S.card - (G.neighborFinset v ∩ S).card := card_sdiff
        rw [h2, hScard] at h1
        exact h1
      rw [card_powersetCard]; exact Nat.choose_le_choose 2 hc
    have hW1_miss_sum : ∀ A : Finset V, A ⊆ S →
        ∑ w ∈ W1, ((A \ G.neighborFinset w).powersetCard 2).card ≤ 4 := fun A hAS => by
      have hsplit : W1 = (W1 ∩ G.neighborFinset z) ∪ (W1 \ G.neighborFinset z) := (inter_union_sdiff_s5 W1 (G.neighborFinset z)).symm
      rw [hsplit, sum_union (disjoint_inter_sdiff_s5 W1 (G.neighborFinset z))]
      have h1 : ∑ w ∈ W1 ∩ G.neighborFinset z, ((A \ G.neighborFinset w).powersetCard 2).card ≤ (W1 ∩ G.neighborFinset z).card := by
        have hle : ∑ w ∈ W1 ∩ G.neighborFinset z, ((A \ G.neighborFinset w).powersetCard 2).card ≤ ∑ _w ∈ W1 ∩ G.neighborFinset z, (1 : ℕ) := Finset.sum_le_sum fun w hw => by
          have := hmiss_bound A hAS w; have := hW1_degS w (mem_inter.mp hw).1
          have hc : 6 - (G.neighborFinset w ∩ S).card ≤ 2 := by omega
          have hch := Nat.choose_le_choose 2 hc; simp at hch; omega
        rwa [Finset.sum_const, smul_eq_mul, mul_one] at hle
      have h2 : ∑ w ∈ W1 \ G.neighborFinset z, ((A \ G.neighborFinset w).powersetCard 2).card = 0 :=
        sum_eq_zero fun w hw => by
          have := hmiss_bound A hAS w
          have := hW1_degS_nz w (mem_sdiff.mp hw).1 (fun h => (mem_sdiff.mp hw).2 ((G.mem_neighborFinset z w).mpr h))
          have hc : 6 - (G.neighborFinset w ∩ S).card ≤ 1 := by omega
          have hch := Nat.choose_le_choose 2 hc; simp at hch; omega
      have hz_le4 : (W1 ∩ G.neighborFinset z).card ≤ 4 := by
        have hsub : W1 ∩ G.neighborFinset z ⊆ G.neighborFinset z := inter_subset_right
        have hc := card_le_card hsub; rw [G.card_neighborFinset_eq_degree] at hc; omega
      omega
    have hR_degS : ∀ i ∈ I2, ∀ v ∈ fib i, 5 - (fib i).card ≤ (G.neighborFinset v ∩ S).card := fun i hi v hv => by
      obtain ⟨⟨hvz, hvS⟩, hfv⟩ := (mem_filter.mp hv).2
      have hsub : G.neighborFinset v ⊆ (fib i).erase v ∪ insert z (G.neighborFinset v ∩ S) := fun x hx => by
        have hvx := (G.mem_neighborFinset v x).mp hx
        by_cases hxz : x = z; exact mem_union_right _ (hxz ▸ mem_insert_self _ _)
        by_cases hxS : x ∈ S; exact mem_union_right _ (mem_insert_of_mem (mem_inter.mpr ⟨hx, hxS⟩))
        exact mem_union_left _ (mem_erase.mpr ⟨hvx.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
          (hno ⟨v, hvz, hvS⟩ ⟨x, hxz, hxS⟩ hvx).symm.trans hfv⟩⟩)
      have h1 := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_insert_le _ _) _))
      rw [card_erase_of_mem hv] at h1
      have hdeg := hrest v hvz; rw [← G.card_neighborFinset_eq_degree] at hdeg
      have hpos : 0 < (fib i).card := card_pos.mpr ⟨v, hv⟩
      omega
    have hR_degS_nz : ∀ i ∈ I2, ∀ v ∈ fib i, ¬ G.Adj z v → 6 - (fib i).card ≤ (G.neighborFinset v ∩ S).card := fun i hi v hv hnz => by
      obtain ⟨⟨hvz, hvS⟩, hfv⟩ := (mem_filter.mp hv).2
      have hsub : G.neighborFinset v ⊆ (fib i).erase v ∪ (G.neighborFinset v ∩ S) := fun x hx => by
        have hvx := (G.mem_neighborFinset v x).mp hx
        by_cases hxz : x = z; exact absurd (hxz ▸ hvx.symm) hnz
        by_cases hxS : x ∈ S; exact mem_union_right _ (mem_inter.mpr ⟨hx, hxS⟩)
        exact mem_union_left _ (mem_erase.mpr ⟨hvx.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
          (hno ⟨v, hvz, hvS⟩ ⟨x, hxz, hxS⟩ hvx).symm.trans hfv⟩⟩)
      have h1 := (card_le_card hsub).trans (card_union_le _ _)
      rw [card_erase_of_mem hv] at h1
      have hdeg := hrest v hvz; rw [← G.card_neighborFinset_eq_degree] at hdeg
      have hpos : 0 < (fib i).card := card_pos.mpr ⟨v, hv⟩
      omega
    by_cases hex_w1_nz : ∃ w1 ∈ W1, ¬ G.Adj z w1
    · obtain ⟨w1, hw1W, hw1nz⟩ := hex_w1_nz
      exfalso
      have hw1_fib : ∃ j : Fin 7, (fib j).card = 1 ∧ w1 ∈ fib j := by
        obtain ⟨j, hj, hwj⟩ := mem_biUnion.mp hw1W
        exact ⟨j, (mem_filter.mp hj).2, hwj⟩
      exact hsock (by omega) w1 hw1_fib hw1nz
    · -- `W1 ⊆ N(z)` (`Δ = 7`, `W1.card = 4`, `(2, 2, 2)`, `R ∩ N(z) = ∅`, `S ∩ N(z) = ∅`!):
      push Not at hex_w1_nz
      have hW1_sub_Nz : W1 ⊆ G.neighborFinset z := fun w hw => (G.mem_neighborFinset z w).mpr (hex_w1_nz w hw)
      have hW1_ge4 : 4 ≤ W1.card := by rw [hW1_card]; omega
      have hNz_eq : G.neighborFinset z = W1 :=
        (eq_of_subset_of_card_le hW1_sub_Nz (by rw [G.card_neighborFinset_eq_degree]; omega)).symm
      have hW1_eq4 : W1.card = 4 := by
        have h30 : 4 ≤ G.degree z := by
          rw [← G.card_neighborFinset_eq_degree, hNz_eq]; exact hW1_ge4
        rw [← hNz_eq, G.card_neighborFinset_eq_degree]; omega
      have hΔ7_eq : Δ = 7 := by omega
      have hI2_eq3 : I2.card = 3 := by rw [← hW1_card, hW1_eq4] at hI_part; omega
      have hR_eq6 : R.card = 6 := by omega
      have hfib_all2 : ∀ i ∈ I2, (fib i).card = 2 := fun i hi => by
        have hsumR : ∑ j ∈ I2, (fib j).card = R.card := (card_biUnion (hfib_disj.subset (subset_univ _))).symm
        have hsp := add_sum_erase I2 (fun j => (fib j).card) hi
        have hoth : 4 ≤ ∑ j ∈ I2.erase i, (fib j).card := by
          calc 4 = ∑ _j ∈ I2.erase i, 2 := by rw [sum_const, card_erase_of_mem hi, hI2_eq3, smul_eq_mul]
            _ ≤ _ := sum_le_sum fun j hj => (mem_filter.mp (erase_subset _ _ hj)).2
        have hi2 : 2 ≤ (fib i).card := (mem_filter.mp hi).2
        omega
      obtain ⟨w1, hw1W⟩ := card_pos.mp (by omega : 0 < W1.card)
      have hzw1 : G.Adj z w1 := hex_w1_nz w1 hw1W
      let A := G.neighborFinset w1 ∩ S
      have hAS : A ⊆ S := inter_subset_right
      have hA4 : 4 ≤ A.card := hW1_degS w1 hw1W
      have hA_c : A.card ≤ 6 := (card_le_card hAS).trans (by omega)
      have hApow : 6 ≤ (A.powersetCard 2).card := by
        rw [card_powersetCard]; exact Nat.choose_le_choose 2 hA4
      let Q := Finset.univ \ insert z (insert w1 A)
      have hsum_Q : ∑ v ∈ Q, ((A \ G.neighborFinset v).powersetCard 2).card < 5 * (A.powersetCard 2).card := by
        have hQ_sub : Q ⊆ (S \ A) ∪ (W1.erase w1 ∪ R) := fun v hv => by
          have hvn := (mem_sdiff.mp hv).2
          rcases hpart_all v with rfl | hvS | hvW | hvR
          · exact absurd (mem_insert_self _ _) hvn
          · exact mem_union_left _ (mem_sdiff.mpr ⟨hvS, fun h => hvn (mem_insert_of_mem (mem_insert_of_mem h))⟩)
          · exact mem_union_right _ (mem_union_left _ (mem_erase.mpr ⟨fun h => hvn (h ▸ mem_insert_of_mem (mem_insert_self _ _)), hvW⟩))
          · exact mem_union_right _ (mem_union_right _ hvR)
        have hle_sum : ∑ v ∈ Q, ((A \ G.neighborFinset v).powersetCard 2).card ≤
            ∑ v ∈ (S \ A) ∪ (W1.erase w1 ∪ R), ((A \ G.neighborFinset v).powersetCard 2).card :=
          sum_le_sum_of_subset_of_nonneg hQ_sub (fun _ _ _ => Nat.zero_le _)
        have hdisj_SA : Disjoint (S \ A) (W1.erase w1 ∪ R) := Finset.disjoint_left.mpr fun x hx1 hx2 => by
          rcases mem_union.mp hx2 with hW | hR
          · exact (Finset.disjoint_left.mp hdisjSW1) (mem_sdiff.mp hx1).1 (erase_subset _ _ hW)
          · exact (Finset.disjoint_left.mp hdisjSR) (mem_sdiff.mp hx1).1 hR
        have hdisj_WR' : Disjoint (W1.erase w1) R := Disjoint.mono_left (erase_subset _ _) hdisjW1R
        have hSA : ∑ v ∈ S \ A, ((A \ G.neighborFinset v).powersetCard 2).card ≤ (6 - A.card) * (A.powersetCard 2).card := by
          have hSA_c : (S \ A).card = 6 - A.card := by rw [card_sdiff, inter_eq_left.mpr hAS, hScard]
          calc _ ≤ ∑ _v ∈ S \ A, (A.powersetCard 2).card := sum_le_sum fun v _ => card_le_card (powersetCard_mono sdiff_subset)
            _ = _ := by rw [sum_const, hSA_c, smul_eq_mul]
        have hW' : ∑ v ∈ W1.erase w1, ((A \ G.neighborFinset v).powersetCard 2).card ≤ 3 := by
          calc _ ≤ ∑ _v ∈ W1.erase w1, 1 := sum_le_sum fun v hv => by
                have := hmiss_bound A hAS v; have := hW1_degS v (erase_subset _ _ hv)
                have hch := Nat.choose_le_choose 2 (show 6 - (G.neighborFinset v ∩ S).card ≤ 2 by omega); simp at hch; omega
            _ = 3 := by rw [sum_const, card_erase_of_mem hw1W, hW1_eq4, smul_eq_mul, mul_one]
        have hR' : ∑ v ∈ R, ((A \ G.neighborFinset v).powersetCard 2).card ≤ 6 := by
          rw [sum_biUnion (hfib_disj.subset (subset_univ _))]
          calc ∑ i ∈ I2, ∑ v ∈ fib i, ((A \ G.neighborFinset v).powersetCard 2).card ≤ ∑ i ∈ I2, ∑ _v ∈ fib i, 1 :=
                sum_le_sum fun i hi => sum_le_sum fun v hv => by
                  have hvR : v ∈ R := mem_biUnion.mpr ⟨i, hi, hv⟩
                  have hvnz : ¬ G.Adj z v := fun h =>
                    (Finset.disjoint_left.mp hdisjW1R) (hNz_eq ▸ (G.mem_neighborFinset z v).mpr h) hvR
                  have := hmiss_bound A hAS v; have := hR_degS_nz i hi v hv hvnz; have := hfib_all2 i hi
                  have hch := Nat.choose_le_choose 2 (show 6 - (G.neighborFinset v ∩ S).card ≤ 2 by omega); simp at hch; omega
            _ = R.card := by simp only [sum_const, smul_eq_mul, mul_one]; exact (card_biUnion (hfib_disj.subset (subset_univ _))).symm
            _ = 6 := hR_eq6
        have hsum_le : ∑ v ∈ Q, ((A \ G.neighborFinset v).powersetCard 2).card ≤ (6 - A.card) * (A.powersetCard 2).card + 9 := by
          calc _ ≤ ∑ v ∈ (S \ A) ∪ (W1.erase w1 ∪ R), _ := hle_sum
            _ = ∑ v ∈ S \ A, _ + (∑ v ∈ W1.erase w1, _ + ∑ v ∈ R, _) := by rw [sum_union hdisj_SA, sum_union hdisj_WR']
            _ ≤ _ := Nat.add_le_add hSA (Nat.add_le_add hW' hR')
        rcases (show A.card = 4 ∨ A.card = 5 ∨ A.card = 6 by omega) with h4 | h5 | h6
        · have hAp : (A.powersetCard 2).card = 6 := by rw [card_powersetCard, h4]; decide
          rw [h4, hAp] at hsum_le; rw [hAp]; omega
        · have hAp : (A.powersetCard 2).card = 10 := by rw [card_powersetCard, h5]; decide
          rw [h5, hAp] at hsum_le; rw [hAp]; omega
        · have hAp : (A.powersetCard 2).card = 15 := by rw [card_powersetCard, h6]; decide
          rw [h6, hAp] at hsum_le; rw [hAp]; omega
      obtain ⟨S', hS'mem, hS'lt⟩ := exists_lt_miss_powersetCard_s5 G A Q 2 5 hsum_Q
      obtain ⟨hS'sub, hS'c⟩ := mem_powersetCard.mp hS'mem
      let D := insert w1 S'
      have hD_c : D.card ≤ 3 := (card_insert_le _ _).trans (by omega)
      have hD_conn : (G.induce (D : Set V)).Connected :=
        connected_insert_star G w1 S' fun s hs => ((G.mem_neighborFinset w1 s).mp (mem_inter.mp (hS'sub hs)).1)
      let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
      have hUncov_sub : Uncov ⊆ Q.filter (fun v => ∀ w ∈ S', ¬ G.Adj w v) := fun v hv => by
        have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
        refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ v, fun h => ?_⟩, fun s hs => hvno s (mem_insert_of_mem hs)⟩
        rcases mem_insert.mp h with rfl | h1
        · exact hvno w1 (mem_insert_self _ _) hzw1.symm
        · rcases mem_insert.mp h1 with rfl | hvA
          · exact hvnotD (mem_insert_self _ _)
          · exact hvno w1 (mem_insert_self _ _) ((G.mem_neighborFinset w1 v).mp (mem_inter.mp hvA).1)
      have hUncov_le : Uncov.card ≤ 4 := by have := card_le_card hUncov_sub; omega
      have habs := cds_absorption G hConn D ⟨w1, mem_insert_self _ _⟩ hD_conn
      have h10 : 10 ≤ Fintype.card V - D.card - Uncov.card := by omega
      have h10r : (10 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h10
      push_cast at h10r
      have habs' : ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) ≤ Ls G := by simpa [Uncov] using habs
      linarith


end WOWII190
