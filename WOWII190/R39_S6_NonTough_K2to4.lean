import WOWII190.DelZ_SmallDelta_S6_NonTough
import WOWII190.DelZ_OneTough_K1_S7
import WOWII190.DelZ_OneTough_S8to9

/-!
# `DelZ_S6_17to20_NonTough.lean` — Non-1-tough `G - z` closure for `s = 6, 17 ≤ n ≤ 20` (`Δ ∈ {5, 6, 7, 8}`)

Proves `delZ_nonOneTough_s6_17to20`: for connected `G` on `17 ≤ |V| ≤ 20` (`|V| = 12 + Δ`, `5 ≤ Δ ≤ 8`)
with `∀ v ≠ z, 6 ≤ deg(v)`, `deg(z) < 6`, `¬ IsOneTough (G.induce {v : V | v ≠ z})`, and `Ls G < 12`,
`G` is traceable (`IsTraceable G`).

0 sorry, 0 custom axioms, no `native_decide`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

set_option maxHeartbeats 800000

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Section 0: Combinatorial & Graph Helpers -/

private lemma powerset_miss_sum_eq_s6 (G : SimpleGraph V) [DecidableRel G.Adj]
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

private lemma exists_zero_miss_powersetCard_s6 (G : SimpleGraph V) [DecidableRel G.Adj]
    (A Q : Finset V) (u : ℕ)
    (hlt : ∑ v ∈ Q, ((A \ G.neighborFinset v).powersetCard u).card < (A.powersetCard u).card) :
    ∃ U ∈ A.powersetCard u, ∀ v ∈ Q, ∃ w ∈ U, G.Adj w v := by
  rw [← powerset_miss_sum_eq_s6] at hlt
  by_contra hall; push Not at hall
  have hge : (A.powersetCard u).card ≤
      ∑ U ∈ A.powersetCard u, (Q.filter (fun v => ∀ w ∈ U, ¬ G.Adj w v)).card := by
    calc (A.powersetCard u).card = ∑ _U ∈ A.powersetCard u, 1 := by simp
      _ ≤ ∑ U ∈ A.powersetCard u, (Q.filter (fun v => ∀ w ∈ U, ¬ G.Adj w v)).card :=
        sum_le_sum fun U hU => by
          obtain ⟨v, hvQ, hvno⟩ := hall U hU
          exact card_pos.mpr ⟨v, mem_filter.mpr ⟨hvQ, hvno⟩⟩
  omega

private lemma exists_lt_miss_powersetCard_s6 (G : SimpleGraph V) [DecidableRel G.Adj]
    (A Q : Finset V) (u m : ℕ)
    (hlt : ∑ v ∈ Q, ((A \ G.neighborFinset v).powersetCard u).card < m * (A.powersetCard u).card) :
    ∃ U ∈ A.powersetCard u, (Q.filter (fun v => ∀ w ∈ U, ¬ G.Adj w v)).card < m := by
  rw [← powerset_miss_sum_eq_s6] at hlt
  by_contra hall; push Not at hall
  have hge : m * (A.powersetCard u).card ≤
      ∑ U ∈ A.powersetCard u, (Q.filter (fun v => ∀ w ∈ U, ¬ G.Adj w v)).card := by
    calc m * (A.powersetCard u).card = ∑ _U ∈ A.powersetCard u, m := by simp [mul_comm]
      _ ≤ ∑ U ∈ A.powersetCard u, (Q.filter (fun v => ∀ w ∈ U, ¬ G.Adj w v)).card := sum_le_sum hall
  omega

private lemma card_bipartite_eq_s6 {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (A B : Finset W) :
    ∑ a ∈ A, (G.neighborFinset a ∩ B).card = ∑ b ∈ B, (G.neighborFinset b ∩ A).card := by
  have h1 : ∑ a ∈ A, (G.neighborFinset a ∩ B).card = ∑ a ∈ A, ∑ b ∈ B, if G.Adj a b then 1 else 0 := by
    apply sum_congr rfl; intro a ha
    rw [← Finset.card_filter]
    congr 1
    ext b
    simp only [mem_inter, G.mem_neighborFinset, mem_filter]
    constructor
    · rintro ⟨hab, hbB⟩; exact ⟨hbB, hab⟩
    · rintro ⟨hbB, hab⟩; exact ⟨hab, hbB⟩
  have h2 : ∑ b ∈ B, (G.neighborFinset b ∩ A).card = ∑ b ∈ B, ∑ a ∈ A, if G.Adj a b then 1 else 0 := by
    apply sum_congr rfl; intro b hb
    rw [← Finset.card_filter]
    congr 1
    ext a
    simp only [mem_inter, G.mem_neighborFinset, mem_filter]
    constructor
    · rintro ⟨hba, haA⟩; exact ⟨haA, hba.symm⟩
    · rintro ⟨haA, hab⟩; exact ⟨hab.symm, haA⟩
  rw [h1, h2, Finset.sum_comm]

private lemma isConnectedSet_pair_s6 (G : SimpleGraph V) {a b : V} (hab : G.Adj a b) :
    IsConnectedSet G ({a, b} : Finset V) :=
  isConnectedSet_insert_of_adj G (isConnectedSet_singleton G b) (mem_singleton_self b) hab

private lemma isConnectedSet_union_adj_s6 (G : SimpleGraph V) {A B : Finset V}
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

private def induce_walk_of_support_s6 {G : SimpleGraph V} {C : Finset V} :
    ∀ {a b : V} (p : G.Walk a b), (ha : a ∈ C) → (hb : b ∈ C) → (∀ z ∈ p.support, z ∈ C) →
    (G.induce (C : Set V)).Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, .nil, _, _, _ => .nil
  | _, _, .cons hadj rest, ha, hb, hp =>
    have hy : _ ∈ C := hp _ (List.mem_cons_of_mem _ (Walk.start_mem_support rest))
    have hrest : ∀ w ∈ rest.support, w ∈ C := fun w hw => hp w (List.mem_cons_of_mem _ hw)
    .cons (show (G.induce (C : Set V)).Adj ⟨_, ha⟩ ⟨_, hy⟩ from hadj)
      (induce_walk_of_support_s6 rest hy hb hrest)

private lemma isConnectedSet_to_induce_s6 (G : SimpleGraph V) {D : Finset V}
    (hD : IsConnectedSet G D) : (G.induce (D : Set V)).Connected := by
  obtain ⟨⟨r, hr⟩, hreach⟩ := hD
  haveI : Nonempty (D : Set V) := ⟨⟨r, hr⟩⟩
  refine SimpleGraph.Connected.mk fun a b => ?_
  obtain ⟨p, hp⟩ := hreach a.1 a.2 b.1 b.2
  exact ⟨induce_walk_of_support_s6 p a.2 b.2 hp⟩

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

private lemma connected_union_clique_s6 (G : SimpleGraph V) (z w₀ : V) (B D : Finset V)
    (hB : (G.induce (B : Set V)).Connected) (hzB : z ∈ B) (hwB : w₀ ∈ B)
    (hDadj : ∃ d ∈ D, G.Adj z d ∨ G.Adj w₀ d)
    (hDcl : ∀ d ∈ D, ∀ d' ∈ D, d = d' ∨ G.Adj d d') :
    (G.induce ((B ∪ D : Finset V) : Set V)).Connected := by
  obtain ⟨d₀, hd₀D, hd₀adj⟩ := hDadj
  have hBD1 : (G.induce ((insert d₀ B : Finset V) : Set V)).Connected := by
    rcases hd₀adj with hzd | hwd
    · exact connected_insert_of_adj G B hB d₀ z hzB hzd
    · exact connected_insert_of_adj G B hB d₀ w₀ hwB hwd
  have hstep_all : ∀ E : Finset V, E ⊆ D → (G.induce ((insert d₀ B ∪ E : Finset V) : Set V)).Connected := by
    intro E; induction E using Finset.induction_on with
    | empty => intro _; rw [union_empty]; exact hBD1
    | @insert a E ha ih =>
      intro hsub
      have hprev := ih (fun x hx => hsub (mem_insert_of_mem hx))
      have haD : a ∈ D := hsub (mem_insert_self _ _)
      rw [Finset.union_insert]
      rcases hDcl d₀ hd₀D a haD with hda0 | hda
      · rw [← hda0, insert_eq_of_mem (mem_union_left _ (mem_insert_self _ _))]; exact hprev
      · exact connected_insert_of_adj G (insert d₀ B ∪ E) hprev a d₀ (mem_union_left _ (mem_insert_self _ _)) hda
  have heq2 : insert d₀ B ∪ D = B ∪ D := by
    rw [Finset.insert_union, insert_eq_of_mem (mem_union_right _ hd₀D)]
  rw [← heq2]; exact hstep_all D (Subset.refl _)

private lemma exists_edge_leaving_sub_s6 (G : SimpleGraph V) (C A : Finset V)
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

private lemma extend_cds_s6 (G : SimpleGraph V) [DecidableRel G.Adj]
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
      have huNo : ∀ d ∈ D, ¬ G.Adj d u := (mem_filter.mp huU).2.2
      let Cov := C \ U
      have hCov_sub : Cov ⊆ C := sdiff_subset
      have hw0Cov : w0 ∈ Cov := mem_sdiff.mpr ⟨hw0C, fun h => (mem_filter.mp h).2.1 hw0D⟩
      have huNCov : u ∉ Cov := fun h => (mem_sdiff.mp h).2 huU
      obtain ⟨c, hcCov, b, hbC, hbNCov, hcb⟩ :=
        exists_edge_leaving_sub_s6 G C Cov hCconn hCov_sub hw0Cov huC huNCov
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

private lemma conn_dom_deg4_le8 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (w0 : V) (hw0 : w0 ∈ C)
    (hC8 : C.card ≤ 8) (hdegC : ∀ v ∈ C, 4 ≤ (G.neighborFinset v ∩ C).card) :
    ∃ D ⊆ C, w0 ∈ D ∧
      D.card ≤ (if C.card ≤ 7 ∨ 5 ≤ (G.neighborFinset w0 ∩ C).card then 2 else 3) ∧
      IsConnectedSet G D ∧ ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
  let N0 := G.neighborFinset w0 ∩ C
  let M0 := (C.erase w0) \ N0
  have hN0_sub : N0 ⊆ C.erase w0 := fun x hx =>
    mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset w0 x).mp (mem_inter.mp hx).1)).symm, (mem_inter.mp hx).2⟩
  have hN0_ge4 : 4 ≤ N0.card := hdegC w0 hw0
  have hM0_card : M0.card + N0.card = C.card - 1 := by
    have h1 : M0.card = (C.erase w0).card - N0.card := by dsimp only [M0]; rw [card_sdiff, inter_eq_left.mpr hN0_sub]
    have h2 : (C.erase w0).card = C.card - 1 := card_erase_of_mem hw0
    have h3 : N0.card ≤ (C.erase w0).card := card_le_card hN0_sub
    omega
  have hM0_le3 : M0.card ≤ 3 := by omega
  have hM0_deg : ∀ m ∈ M0, 4 - (M0.card - 1) ≤ (G.neighborFinset m ∩ N0).card := by
    intro m hm
    have hmC : m ∈ C := (mem_erase.mp (mem_sdiff.mp hm).1).2
    have hsub : G.neighborFinset m ∩ C ⊆ (G.neighborFinset m ∩ N0) ∪ M0.erase m := fun x hx => by
      have hxC := (mem_inter.mp hx).2
      by_cases hxw : x = w0
      · exfalso; rw [hxw] at hx
        exact (mem_sdiff.mp hm).2 (mem_inter.mpr ⟨(G.mem_neighborFinset w0 m).mpr ((G.mem_neighborFinset m w0).mp (mem_inter.mp hx).1).symm, hmC⟩)
      · by_cases hxN : x ∈ N0
        · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hx).1, hxN⟩)
        · exact mem_union_right _ (mem_erase.mpr ⟨((G.mem_neighborFinset m x).mp (mem_inter.mp hx).1).ne.symm,
            mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxw, hxC⟩, hxN⟩⟩)
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_erase_of_mem hm] at h1
    have h2 := hdegC m hmC
    omega
  have hwrap : ∀ K : Finset V, K ⊆ N0 → (∀ m ∈ M0, ∃ a ∈ K, G.Adj a m) →
      K.card ≤ (if C.card ≤ 7 ∨ 5 ≤ N0.card then 1 else 2) →
      ∃ D ⊆ C, w0 ∈ D ∧ D.card ≤ (if C.card ≤ 7 ∨ 5 ≤ N0.card then 2 else 3) ∧
        IsConnectedSet G D ∧ ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
    intro K hKN hKdom hKc
    refine ⟨insert w0 K, insert_subset hw0 (hKN.trans inter_subset_right), mem_insert_self _ _,
      (card_insert_le _ _).trans (by split_ifs at hKc ⊢ <;> omega),
      connected_star_k1 G w0 K (fun a ha => (G.mem_neighborFinset w0 a).mp (mem_inter.mp (hKN ha)).1),
      fun v hv => ?_⟩
    by_cases hvw : v = w0; exact Or.inl (hvw ▸ mem_insert_self _ _)
    by_cases hvN : v ∈ N0
    · exact Or.inr ⟨w0, mem_insert_self _ _, (G.mem_neighborFinset w0 v).mp (mem_inter.mp hvN).1⟩
    · have hvM : v ∈ M0 := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvw, hv⟩, hvN⟩
      obtain ⟨a, haK, ham⟩ := hKdom v hvM
      exact Or.inr ⟨a, mem_insert_of_mem haK, ham⟩
  by_cases hM0 : M0.card = 0
  · exact hwrap ∅ (empty_subset _) (fun m hm => by rw [card_eq_zero.mp hM0] at hm; exact absurd hm (notMem_empty m)) (by simp)
  · by_cases hM1 : M0.card = 1
    · obtain ⟨m, hm⟩ := card_eq_one.mp hM1
      have hdm : 1 ≤ (G.neighborFinset m ∩ N0).card := by have := hM0_deg m (hm ▸ mem_singleton_self m); omega
      obtain ⟨a, ha⟩ := card_pos.mp hdm
      exact hwrap {a} (singleton_subset_iff.mpr (mem_inter.mp ha).2) (fun x hx => by
        rw [hm, mem_singleton] at hx; rw [hx]
        exact ⟨a, mem_singleton_self _, ((G.mem_neighborFinset m a).mp (mem_inter.mp ha).1).symm⟩) (by split_ifs <;> simp)
    · by_cases hM2 : M0.card = 2
      · have hd3 : ∀ m ∈ M0, 3 ≤ (G.neighborFinset m ∩ N0).card := fun m hm => by have := hM0_deg m hm; omega
        have hineq : 1 * N0.card < 3 * M0.card := by omega
        obtain ⟨a, haN, ha_hit⟩ := exists_hit_ge G N0 M0 hd3 hineq
        have heq : G.neighborFinset a ∩ M0 = M0 := eq_of_subset_of_card_le inter_subset_right (by omega)
        exact hwrap {a} (singleton_subset_iff.mpr haN) (fun m hm => ⟨a, mem_singleton_self _,
          (G.mem_neighborFinset a m).mp (mem_inter.mp (heq ▸ hm)).1⟩) (by split_ifs <;> simp)
      · have hM3 : M0.card = 3 := by omega
        have hN4 : N0.card = 4 := by omega
        have hnot_cond : ¬ (C.card ≤ 7 ∨ 5 ≤ N0.card) := by omega
        have hd2 : ∀ m ∈ M0, 2 ≤ (G.neighborFinset m ∩ N0).card := fun m hm => by have := hM0_deg m hm; omega
        obtain ⟨a, haN, ha_hit⟩ := exists_hit_ge G N0 M0 hd2 (by omega : 1 * N0.card < 2 * M0.card)
        let Mrem := M0 \ (G.neighborFinset a ∩ M0)
        have hMrem_le : Mrem.card ≤ 1 := by
          have h1 : Mrem.card = M0.card - (G.neighborFinset a ∩ M0).card := by
            dsimp only [Mrem]; rw [card_sdiff, inter_eq_left.mpr inter_subset_right]
          omega
        by_cases hrem0 : Mrem.card = 0
        · exact hwrap {a} (singleton_subset_iff.mpr haN) (fun m hm => by
            by_contra hno
            have hmem : m ∈ Mrem := mem_sdiff.mpr ⟨hm, fun h => hno ⟨a, mem_singleton_self _,
              (G.mem_neighborFinset a m).mp (mem_inter.mp h).1⟩⟩
            rw [card_eq_zero.mp hrem0] at hmem; exact notMem_empty m hmem) (by rw [if_neg hnot_cond]; simp)
        · obtain ⟨m', hm'⟩ := card_eq_one.mp (by omega : Mrem.card = 1)
          have hm'M : m' ∈ M0 := (mem_sdiff.mp (hm' ▸ mem_singleton_self m')).1
          have hdm' : 1 ≤ (G.neighborFinset m' ∩ N0).card := by have := hd2 m' hm'M; omega
          obtain ⟨a', ha'⟩ := card_pos.mp hdm'
          refine hwrap {a, a'} (insert_subset haN (singleton_subset_iff.mpr (mem_inter.mp ha').2)) (fun m hm => ?_)
            (by rw [if_neg hnot_cond]; exact (card_insert_le _ _).trans (by simp))
          by_cases hma : m ∈ G.neighborFinset a ∩ M0
          · exact ⟨a, mem_insert_self _ _, (G.mem_neighborFinset a m).mp (mem_inter.mp hma).1⟩
          · have hm_rem : m ∈ Mrem := mem_sdiff.mpr ⟨hm, hma⟩
            rw [hm', mem_singleton] at hm_rem; subst hm_rem
            exact ⟨a', mem_insert_of_mem (mem_singleton_self _), ((G.mem_neighborFinset m a').mp (mem_inter.mp ha').1).symm⟩

private lemma conn_dom_deg4_sub2 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hCconn : (G.induce (C : Set V)).Connected) (w0 : V) (hw0 : w0 ∈ C)
    (hC9 : C.card ≤ 9) (hdegC : ∀ v ∈ C, 4 ≤ (G.neighborFinset v ∩ C).card) :
    ∃ D ⊆ C, w0 ∈ D ∧ D.card ≤ 3 ∧ IsConnectedSet G D ∧
      ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
  classical
  by_cases hC8 : C.card ≤ 8
  · obtain ⟨D, hDC, hw0D, hDc, hDconn, hDdom⟩ := conn_dom_deg4_le8 G C w0 hw0 hC8 hdegC
    exact ⟨D, hDC, hw0D, by split_ifs at hDc <;> omega, hDconn, hDdom⟩
  · have hC9e : C.card = 9 := by omega
    let N0 := G.neighborFinset w0 ∩ C
    let M0 := (C.erase w0) \ N0
    have hN0_sub : N0 ⊆ C.erase w0 := fun x hx =>
      mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset w0 x).mp (mem_inter.mp hx).1)).symm, (mem_inter.mp hx).2⟩
    have hN0_ge4 : 4 ≤ N0.card := hdegC w0 hw0
    have hM0_card : M0.card + N0.card = C.card - 1 := by
      have h1 : M0.card = (C.erase w0).card - N0.card := by dsimp only [M0]; rw [card_sdiff, inter_eq_left.mpr hN0_sub]
      have h2 : (C.erase w0).card = C.card - 1 := card_erase_of_mem hw0
      have h3 : N0.card ≤ (C.erase w0).card := card_le_card hN0_sub
      omega
    have hM0_le4 : M0.card ≤ 4 := by omega
    have hpart_C : ∀ v ∈ C, v = w0 ∨ v ∈ N0 ∨ v ∈ M0 := fun v hv => by
      by_cases hvw : v = w0; exact Or.inl hvw
      by_cases hvN : v ∈ N0; exact Or.inr (Or.inl hvN)
      exact Or.inr (Or.inr (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvw, hv⟩, hvN⟩))
    have hfinish_D : ∀ D : Finset V, D ⊆ C → w0 ∈ D → IsConnectedSet G D →
        (∀ v ∈ N0, v ∈ D ∨ ∃ d ∈ D, G.Adj d v) →
        (∃ covM : Finset V, covM ⊆ M0 ∧ D.card + (M0.card - covM.card) ≤ 3 ∧
          (∀ m ∈ covM, m ∈ D ∨ ∃ d ∈ D, G.Adj d m)) →
        ∃ D' ⊆ C, w0 ∈ D' ∧ D'.card ≤ 3 ∧ IsConnectedSet G D' ∧
          ∀ v ∈ C, v ∈ D' ∨ ∃ d ∈ D', G.Adj d v := by
      intro D hDC hw0D hDconn hN0cov ⟨covM, hcovM_sub, hbud, hcovM⟩
      have hU_sub : C.filter (fun v => v ∉ D ∧ ∀ d ∈ D, ¬ G.Adj d v) ⊆ M0 \ covM := fun v hv => by
        have hvC := (mem_filter.mp hv).1
        have hvND := (mem_filter.mp hv).2.1
        have hvNo := (mem_filter.mp hv).2.2
        rcases hpart_C v hvC with rfl | hvN | hvM
        · exact absurd hw0D hvND
        · exfalso; rcases hN0cov v hvN with h | ⟨d, hdD, hdv⟩
          · exact hvND h
          · exact hvNo d hdD hdv
        · refine mem_sdiff.mpr ⟨hvM, fun hmc => ?_⟩
          rcases hcovM v hmc with h | ⟨d, hdD, hdv⟩
          · exact hvND h
          · exact hvNo d hdD hdv
      have hU_le : (C.filter (fun v => v ∉ D ∧ ∀ d ∈ D, ¬ G.Adj d v)).card ≤ M0.card - covM.card := by
        have h1 := card_le_card hU_sub
        have h2 : (M0 \ covM).card = M0.card - covM.card := by rw [card_sdiff, inter_eq_left.mpr hcovM_sub]
        omega
      obtain ⟨D', hD'C, hw0D', hD'c, hD'conn, hD'dom⟩ :=
        extend_cds_s6 G C hCconn w0 hw0 _ D hDC hw0D hDconn hU_le
      exact ⟨D', hD'C, hw0D', by omega, hD'conn, hD'dom⟩
    let Sreach := M0.filter (fun m => ∃ a ∈ N0, G.Adj a m)
    by_cases hc1 : ∃ a ∈ N0, 3 ≤ (G.neighborFinset a ∩ M0).card
    · obtain ⟨a, haN, ha3⟩ := hc1
      have hDconn : IsConnectedSet G ({w0, a} : Finset V) :=
        isConnectedSet_pair_s6 G ((G.mem_neighborFinset w0 a).mp (mem_inter.mp haN).1)
      refine hfinish_D {w0, a} (insert_subset hw0 (singleton_subset_iff.mpr (inter_subset_right haN)))
        (mem_insert_self _ _) hDconn
        (fun v hv => Or.inr ⟨w0, mem_insert_self _ _, (G.mem_neighborFinset w0 v).mp (mem_inter.mp hv).1⟩)
        ⟨G.neighborFinset a ∩ M0, inter_subset_right, by
           have hDc : ({w0, a} : Finset V).card ≤ 2 := by
             have := card_insert_le w0 ({a} : Finset V); rw [card_singleton] at this; omega
           have hcov_le : (G.neighborFinset a ∩ M0).card ≤ M0.card := card_le_card inter_subset_right
           omega,
         fun m hm => Or.inr ⟨a, mem_insert_of_mem (mem_singleton_self _), (G.mem_neighborFinset a m).mp (mem_inter.mp hm).1⟩⟩
    · push Not at hc1
      have hwrap : ∀ K : Finset V, K ⊆ N0 → (∀ m ∈ M0, ∃ a ∈ K, G.Adj a m) →
          K.card ≤ 2 → ∃ D ⊆ C, w0 ∈ D ∧ D.card ≤ 3 ∧ IsConnectedSet G D ∧
            ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
        intro K hKN hKdom hKc
        refine ⟨insert w0 K, insert_subset hw0 (hKN.trans inter_subset_right), mem_insert_self _ _,
          (card_insert_le _ _).trans (by omega),
          connected_star_k1 G w0 K (fun a ha => (G.mem_neighborFinset w0 a).mp (mem_inter.mp (hKN ha)).1),
          fun v hv => ?_⟩
        by_cases hvw : v = w0; exact Or.inl (hvw ▸ mem_insert_self _ _)
        by_cases hvN : v ∈ N0
        · exact Or.inr ⟨w0, mem_insert_self _ _, (G.mem_neighborFinset w0 v).mp (mem_inter.mp hvN).1⟩
        · have hvM : v ∈ M0 := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvw, hv⟩, hvN⟩
          obtain ⟨a, haK, ham⟩ := hKdom v hvM
          exact Or.inr ⟨a, mem_insert_of_mem haK, ham⟩
      have hM0_deg : ∀ m ∈ M0, 4 - (M0.card - 1) ≤ (G.neighborFinset m ∩ N0).card := fun m hm => by
        have hmC : m ∈ C := (mem_erase.mp (mem_sdiff.mp hm).1).2
        have hsub : G.neighborFinset m ∩ C ⊆ (G.neighborFinset m ∩ N0) ∪ M0.erase m := fun x hx => by
          have hxC := (mem_inter.mp hx).2
          by_cases hxw : x = w0
          · exfalso; rw [hxw] at hx
            exact (mem_sdiff.mp hm).2 (mem_inter.mpr ⟨(G.mem_neighborFinset w0 m).mpr ((G.mem_neighborFinset m w0).mp (mem_inter.mp hx).1).symm, hmC⟩)
          · by_cases hxN : x ∈ N0
            · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hx).1, hxN⟩)
            · exact mem_union_right _ (mem_erase.mpr ⟨((G.mem_neighborFinset m x).mp (mem_inter.mp hx).1).ne.symm,
                mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxw, hxC⟩, hxN⟩⟩)
        have h1 := (card_le_card hsub).trans (card_union_le _ _)
        rw [card_erase_of_mem hm] at h1
        have h2 := hdegC m hmC
        omega
      by_cases hM0_le3 : M0.card ≤ 3
      · by_cases hM0c0 : M0.card = 0
        · exact hwrap ∅ (empty_subset _) (fun m hm => by rw [card_eq_zero.mp hM0c0] at hm; exact absurd hm (notMem_empty m)) (by simp)
        by_cases hM0c1 : M0.card = 1
        · obtain ⟨m, hm⟩ := card_eq_one.mp hM0c1
          have hdm : 1 ≤ (G.neighborFinset m ∩ N0).card := by have := hM0_deg m (hm ▸ mem_singleton_self m); omega
          obtain ⟨a, ha⟩ := card_pos.mp hdm
          exact hwrap {a} (singleton_subset_iff.mpr (mem_inter.mp ha).2) (fun x hx => by
            rw [hm, mem_singleton] at hx; rw [hx]
            exact ⟨a, mem_singleton_self _, ((G.mem_neighborFinset m a).mp (mem_inter.mp ha).1).symm⟩) (by simp)
        by_cases hM0c2 : M0.card = 2
        · obtain ⟨m1, m2, hm12, hM0eq⟩ := card_eq_two.mp hM0c2
          have hd3 : ∀ m ∈ M0, 3 ≤ (G.neighborFinset m ∩ N0).card := fun m hm => by
            have := hM0_deg m hm; have : M0.card = 2 := hM0c2; omega
          have hm1d : 1 ≤ (G.neighborFinset m1 ∩ N0).card := by have := hd3 m1 (hM0eq ▸ mem_insert_self _ _); omega
          have hm2d : 1 ≤ (G.neighborFinset m2 ∩ N0).card := by have := hd3 m2 (hM0eq ▸ mem_insert_of_mem (mem_singleton_self _)); omega
          obtain ⟨a1, ha1⟩ := card_pos.mp hm1d
          obtain ⟨a2, ha2⟩ := card_pos.mp hm2d
          have ha1N : a1 ∈ N0 := (mem_inter.mp ha1).2
          have ha2N : a2 ∈ N0 := (mem_inter.mp ha2).2
          have ha1m1 : G.Adj a1 m1 := ((G.mem_neighborFinset m1 a1).mp (mem_inter.mp ha1).1).symm
          have ha2m2 : G.Adj a2 m2 := ((G.mem_neighborFinset m2 a2).mp (mem_inter.mp ha2).1).symm
          by_cases heq : a1 = a2
          · exact hwrap {a1} (singleton_subset_iff.mpr ha1N) (fun m hm => by
              rw [hM0eq] at hm; rcases mem_insert.mp hm with rfl | hm'
              · exact ⟨a1, mem_singleton_self _, ha1m1⟩
              · rw [mem_singleton.mp hm']; exact ⟨a1, mem_singleton_self _, heq ▸ ha2m2⟩) (by simp)
          · exact hwrap {a1, a2} (insert_subset ha1N (singleton_subset_iff.mpr ha2N)) (fun m hm => by
              rw [hM0eq] at hm; rcases mem_insert.mp hm with rfl | hm'
              · exact ⟨a1, mem_insert_self _ _, ha1m1⟩
              · rw [mem_singleton.mp hm']; exact ⟨a2, mem_insert_of_mem (mem_singleton_self _), ha2m2⟩)
              (by have := card_insert_le a1 ({a2} : Finset V); rw [card_singleton] at this; omega)
        · have hM3 : M0.card = 3 := by omega
          have hd2 : ∀ m ∈ M0, 2 ≤ (G.neighborFinset m ∩ N0).card := fun m hm => by have := hM0_deg m hm; omega
          have hineq : 1 * N0.card < 2 * M0.card := by omega
          obtain ⟨a, haN, ha_hit⟩ := exists_hit_ge G N0 M0 hd2 hineq
          let Mrem := M0 \ (G.neighborFinset a ∩ M0)
          have hMrem_le : Mrem.card ≤ 1 := by
            have h1 : Mrem.card = M0.card - (G.neighborFinset a ∩ M0).card := by
              dsimp only [Mrem]; rw [card_sdiff, inter_eq_left.mpr inter_subset_right]
            omega
          by_cases hrem0 : Mrem.card = 0
          · exact hwrap {a} (singleton_subset_iff.mpr haN) (fun m hm => by
              by_contra hno
              have hmem : m ∈ Mrem := mem_sdiff.mpr ⟨hm, fun h => hno ⟨a, mem_singleton_self _,
                (G.mem_neighborFinset a m).mp (mem_inter.mp h).1⟩⟩
              rw [card_eq_zero.mp hrem0] at hmem; exact notMem_empty m hmem) (by simp)
          · obtain ⟨m', hm'⟩ := card_eq_one.mp (by omega : Mrem.card = 1)
            have hm'M : m' ∈ M0 := (mem_sdiff.mp (hm' ▸ mem_singleton_self m')).1
            have hdm' : 1 ≤ (G.neighborFinset m' ∩ N0).card := by have := hd2 m' hm'M; omega
            obtain ⟨a', ha'⟩ := card_pos.mp hdm'
            refine hwrap {a, a'} (insert_subset haN (singleton_subset_iff.mpr (mem_inter.mp ha').2)) (fun m hm => ?_)
              (by have := card_insert_le a ({a'} : Finset V); rw [card_singleton] at this; omega)
            by_cases hma : m ∈ G.neighborFinset a ∩ M0
            · exact ⟨a, mem_insert_self _ _, (G.mem_neighborFinset a m).mp (mem_inter.mp hma).1⟩
            · have hm_rem : m ∈ Mrem := mem_sdiff.mpr ⟨hm, hma⟩
              rw [hm', mem_singleton] at hm_rem; subst hm_rem
              exact ⟨a', mem_insert_of_mem (mem_singleton_self _), ((G.mem_neighborFinset m a').mp (mem_inter.mp ha').1).symm⟩
      · have hM0_4 : M0.card = 4 := by omega
        have hN0_4 : N0.card = 4 := by omega
        by_cases hc2 : ∃ a1 ∈ N0, ∃ a2 ∈ N0, 4 ≤ ((G.neighborFinset a1 ∪ G.neighborFinset a2) ∩ M0).card
        · obtain ⟨a1, ha1N, a2, ha2N, ha4⟩ := hc2
          have hDconn : IsConnectedSet G ({w0, a1, a2} : Finset V) := by
            have h1 := isConnectedSet_pair_s6 G ((G.mem_neighborFinset w0 a2).mp (mem_inter.mp ha2N).1)
            have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self w0 _)
              ((G.mem_neighborFinset w0 a1).mp (mem_inter.mp ha1N).1).symm
            convert h2 using 1; ext t; simp only [mem_insert, mem_singleton]; tauto
          refine hfinish_D {w0, a1, a2}
            (insert_subset hw0 (insert_subset (inter_subset_right ha1N) (singleton_subset_iff.mpr (inter_subset_right ha2N))))
            (mem_insert_self _ _) hDconn
            (fun v hv => Or.inr ⟨w0, mem_insert_self _ _, (G.mem_neighborFinset w0 v).mp (mem_inter.mp hv).1⟩)
            ⟨(G.neighborFinset a1 ∪ G.neighborFinset a2) ∩ M0, inter_subset_right, by
               have hDc : ({w0, a1, a2} : Finset V).card ≤ 3 := by
                 have h1 := card_insert_le w0 ({a1, a2} : Finset V); have h2 := card_insert_le a1 ({a2} : Finset V)
                 simp at h2; omega
               have hcov_le : ((G.neighborFinset a1 ∪ G.neighborFinset a2) ∩ M0).card ≤ M0.card := card_le_card inter_subset_right
               rw [hM0_4] at hcov_le; omega,
             fun m hm => by
               rcases mem_union.mp (mem_inter.mp hm).1 with h1 | h2
               · exact Or.inr ⟨a1, mem_insert_of_mem (mem_insert_self _ _), (G.mem_neighborFinset a1 m).mp h1⟩
               · exact Or.inr ⟨a2, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)), (G.mem_neighborFinset a2 m).mp h2⟩⟩
        · push Not at hc2
          by_cases hc3 : ∃ x ∈ Sreach, 4 ≤ (insert x (G.neighborFinset x ∩ M0)).card
          · obtain ⟨x, hxS, hx4⟩ := hc3
            have hxM : x ∈ M0 := (mem_filter.mp hxS).1
            obtain ⟨a, haN, hax⟩ := (mem_filter.mp hxS).2
            have hDconn : IsConnectedSet G ({w0, a, x} : Finset V) := by
              have h1 := isConnectedSet_pair_s6 G ((G.mem_neighborFinset w0 a).mp (mem_inter.mp haN).1)
              have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self a)) hax.symm
              convert h2 using 1; ext t; simp only [mem_insert, mem_singleton]; tauto
            refine hfinish_D {w0, a, x}
              (insert_subset hw0 (insert_subset (inter_subset_right haN) (singleton_subset_iff.mpr ((mem_erase.mp (mem_sdiff.mp hxM).1).2))))
              (mem_insert_self _ _) hDconn
              (fun v hv => Or.inr ⟨w0, mem_insert_self _ _, (G.mem_neighborFinset w0 v).mp (mem_inter.mp hv).1⟩)
              ⟨insert x (G.neighborFinset x ∩ M0), insert_subset hxM inter_subset_right, by
                 have hDc : ({w0, a, x} : Finset V).card ≤ 3 := by
                   have h1 := card_insert_le w0 ({a, x} : Finset V); have h2 := card_insert_le a ({x} : Finset V)
                   simp at h2; omega
                 have hcov_le : (insert x (G.neighborFinset x ∩ M0)).card ≤ M0.card := card_le_card (insert_subset hxM inter_subset_right)
                 rw [hM0_4] at hcov_le; omega,
               fun m hm => by
                 rcases mem_insert.mp hm with rfl | hm'
                 · exact Or.inl (by simp)
                 · exact Or.inr ⟨x, by simp, (G.mem_neighborFinset x m).mp (mem_inter.mp hm').1⟩⟩
          · push Not at hc3
            exfalso
            by_cases hfar : (M0 \ Sreach).Nonempty
            · obtain ⟨x₀, hx₀far⟩ := hfar
              have hx₀M : x₀ ∈ M0 := (mem_sdiff.mp hx₀far).1
              have hx₀C : x₀ ∈ C := (mem_erase.mp (mem_sdiff.mp hx₀M).1).2
              let Cov0 := insert w0 (N0 ∪ Sreach)
              have hCov0_sub : Cov0 ⊆ C := insert_subset hw0 (union_subset inter_subset_right
                (fun m hm => (mem_erase.mp (mem_sdiff.mp (mem_filter.mp hm).1).1).2))
              have hx₀NCov : x₀ ∉ Cov0 := fun h => by
                rcases mem_insert.mp h with h1 | h2
                · exact (mem_erase.mp (mem_sdiff.mp hx₀M).1).1 h1
                · rcases mem_union.mp h2 with hN | hS
                  · exact (mem_sdiff.mp hx₀M).2 hN
                  · exact (mem_sdiff.mp hx₀far).2 hS
              obtain ⟨y, hyCov, x, hxC, hxNCov, hyx⟩ :=
                exists_edge_leaving_sub_s6 G C Cov0 hCconn hCov0_sub (mem_insert_self _ _) hx₀C hx₀NCov
              have hx_ne_w : x ≠ w0 := fun h => hxNCov (h ▸ mem_insert_self _ _)
              have hx_nN : x ∉ N0 := fun h => hxNCov (mem_insert_of_mem (mem_union_left _ h))
              have hxM : x ∈ M0 := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hx_ne_w, hxC⟩, hx_nN⟩
              have hx_nS : x ∉ Sreach := fun h => hxNCov (mem_insert_of_mem (mem_union_right _ h))
              have hyS : y ∈ Sreach := by
                rcases mem_insert.mp hyCov with hyw | hy2
                · rw [hyw] at hyx
                  exact absurd ((G.mem_neighborFinset w0 x).mpr hyx) fun h => hx_nN (mem_inter.mpr ⟨h, hxC⟩)
                · rcases mem_union.mp hy2 with hyN | hyS
                  · exact absurd (mem_filter.mpr ⟨hxM, y, hyN, hyx⟩) hx_nS
                  · exact hyS
              obtain ⟨a, haN, hay⟩ := (mem_filter.mp hyS).2
              have hx_sub : G.neighborFinset x ∩ C ⊆ G.neighborFinset x ∩ M0 := fun t ht => by
                have htC := (mem_inter.mp ht).2
                have hxt := (G.mem_neighborFinset x t).mp (mem_inter.mp ht).1
                rcases hpart_C t htC with htw | htN | htM
                · rw [htw] at hxt
                  exact absurd ((G.mem_neighborFinset w0 x).mpr hxt.symm) fun h => hx_nN (mem_inter.mpr ⟨h, hxC⟩)
                · exact absurd (mem_filter.mpr ⟨hxM, t, htN, hxt.symm⟩) hx_nS
                · exact mem_inter.mpr ⟨(mem_inter.mp ht).1, htM⟩
              have hx_M0_ge4 : 4 ≤ (G.neighborFinset x ∩ M0).card := (hdegC x hxC).trans (card_le_card hx_sub)
              have hx_n_self : x ∉ G.neighborFinset x ∩ M0 := fun h => G.irrefl ((G.mem_neighborFinset x x).mp (mem_inter.mp h).1)
              have hx5 : 5 ≤ (insert x (G.neighborFinset x ∩ M0)).card := by
                rw [card_insert_of_notMem hx_n_self]; omega
              have hcov_le : (insert x (G.neighborFinset x ∩ M0)).card ≤ M0.card := card_le_card (insert_subset hxM inter_subset_right)
              rw [hM0_4] at hcov_le
              omega
            · rw [not_nonempty_iff_eq_empty] at hfar
              have hM0_sub_S : M0 ⊆ Sreach := fun m hm => by
                by_contra hmS; have : m ∈ M0 \ Sreach := mem_sdiff.mpr ⟨hm, hmS⟩
                rw [hfar] at this; exact notMem_empty m this
              have hm_N0_ge2 : ∀ m ∈ M0, 2 ≤ (G.neighborFinset m ∩ N0).card := fun m hm => by
                have hmS := hM0_sub_S hm
                have hmC : m ∈ C := (mem_erase.mp (mem_sdiff.mp hm).1).2
                have hm_M0_le2 : (G.neighborFinset m ∩ M0).card ≤ 2 := by
                  have h4 := hc3 m hmS
                  have hnm : m ∉ G.neighborFinset m ∩ M0 := fun h => G.irrefl ((G.mem_neighborFinset m m).mp (mem_inter.mp h).1)
                  rw [card_insert_of_notMem hnm] at h4; omega
                have hsub : G.neighborFinset m ∩ C ⊆ (G.neighborFinset m ∩ N0) ∪ (G.neighborFinset m ∩ M0) := fun t ht => by
                  rcases hpart_C t (mem_inter.mp ht).2 with htw | htN | htM
                  · have hm1 := (G.mem_neighborFinset m t).mp (mem_inter.mp ht).1
                    rw [htw] at hm1
                    exact absurd ((G.mem_neighborFinset w0 m).mpr hm1.symm) fun h => (mem_sdiff.mp hm).2 (mem_inter.mpr ⟨h, hmC⟩)
                  · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htN⟩)
                  · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htM⟩)
                have h1 := (card_le_card hsub).trans (card_union_le _ _)
                have h2 := hdegC m hmC
                omega
              have hex_a1 : ∃ a1 ∈ N0, (G.neighborFinset a1 ∩ M0).card = 2 := by
                by_contra hno1; push Not at hno1
                have hle1 : ∀ a ∈ N0, (G.neighborFinset a ∩ M0).card ≤ 1 := fun a ha => by
                  have h2 := hc1 a ha; have hne := hno1 a ha; omega
                have hsw : ∑ m ∈ M0, (G.neighborFinset m ∩ N0).card = ∑ a ∈ N0, (G.neighborFinset a ∩ M0).card := by
                  have hL : ∑ m ∈ M0, (G.neighborFinset m ∩ N0).card = ∑ m ∈ M0, ∑ a ∈ N0, if G.Adj m a then 1 else 0 :=
                    sum_congr rfl fun m _ => by rw [← card_filter]; congr 1; ext a; simp [mem_inter, G.mem_neighborFinset, and_comm]
                  have hR : ∑ a ∈ N0, (G.neighborFinset a ∩ M0).card = ∑ a ∈ N0, ∑ m ∈ M0, if G.Adj m a then 1 else 0 :=
                    sum_congr rfl fun a _ => by rw [← card_filter]; congr 1; ext m; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
                  rw [hL, hR, sum_comm]
                have hlb : 2 * M0.card ≤ ∑ m ∈ M0, (G.neighborFinset m ∩ N0).card := by
                  calc 2 * M0.card = ∑ _m ∈ M0, 2 := by simp [mul_comm]
                    _ ≤ _ := sum_le_sum hm_N0_ge2
                have hub : ∑ a ∈ N0, (G.neighborFinset a ∩ M0).card ≤ N0.card := by
                  calc ∑ a ∈ N0, (G.neighborFinset a ∩ M0).card ≤ ∑ _a ∈ N0, 1 := sum_le_sum hle1
                    _ = N0.card := by simp
                omega
              obtain ⟨a1, ha1N, ha1_2⟩ := hex_a1
              let Mrem := M0 \ (G.neighborFinset a1 ∩ M0)
              have hMrem_card : Mrem.card = M0.card - 2 := by
                dsimp only [Mrem]; rw [card_sdiff, inter_eq_left.mpr inter_subset_right, ha1_2]
              have h_one_rem : ∀ a ∈ N0.erase a1, (G.neighborFinset a ∩ Mrem).card ≤ 1 := fun a ha => by
                have haN := (mem_erase.mp ha).2
                have h3 := hc2 a1 ha1N a haN
                have hun : (G.neighborFinset a1 ∩ M0) ∪ (G.neighborFinset a ∩ Mrem) = (G.neighborFinset a1 ∪ G.neighborFinset a) ∩ M0 := by
                  ext m; simp only [Mrem, mem_union, mem_inter, mem_sdiff]
                  constructor
                  · rintro (⟨h1, hM⟩ | ⟨h2, hM, _⟩); exact ⟨Or.inl h1, hM⟩; exact ⟨Or.inr h2, hM⟩
                  · rintro ⟨h1 | h2, hM⟩; exact Or.inl ⟨h1, hM⟩
                    by_cases h1' : m ∈ G.neighborFinset a1; exact Or.inl ⟨h1', hM⟩
                    exact Or.inr ⟨h2, hM, fun h => h1' h.1⟩
                have hdj : Disjoint (G.neighborFinset a1 ∩ M0) (G.neighborFinset a ∩ Mrem) :=
                  Finset.disjoint_left.mpr fun m h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 h1
                have hc := congrArg Finset.card hun
                rw [card_union_of_disjoint hdj, ha1_2] at hc; omega
              have hm_rem_N0 : ∀ m ∈ Mrem, 2 ≤ (G.neighborFinset m ∩ N0.erase a1).card := fun m hm => by
                have hmM : m ∈ M0 := (mem_sdiff.mp hm).1
                have hma1 : ¬ G.Adj a1 m := fun h => (mem_sdiff.mp hm).2 (mem_inter.mpr ⟨(G.mem_neighborFinset a1 m).mpr h, hmM⟩)
                have heq : G.neighborFinset m ∩ N0.erase a1 = G.neighborFinset m ∩ N0 := by
                  ext a; simp only [mem_inter, mem_erase, G.mem_neighborFinset]
                  exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, fun heq => hma1 (heq ▸ h1.symm), h3⟩⟩
                rw [heq]; exact hm_N0_ge2 m hmM
              have hsw_rem : ∑ m ∈ Mrem, (G.neighborFinset m ∩ N0.erase a1).card =
                  ∑ a ∈ N0.erase a1, (G.neighborFinset a ∩ Mrem).card := by
                have hL : ∑ m ∈ Mrem, (G.neighborFinset m ∩ N0.erase a1).card =
                    ∑ m ∈ Mrem, ∑ a ∈ N0.erase a1, if G.Adj m a then 1 else 0 :=
                  sum_congr rfl fun m _ => by rw [← card_filter]; congr 1; ext a; simp [mem_inter, G.mem_neighborFinset, and_comm]
                have hR : ∑ a ∈ N0.erase a1, (G.neighborFinset a ∩ Mrem).card =
                    ∑ a ∈ N0.erase a1, ∑ m ∈ Mrem, if G.Adj m a then 1 else 0 :=
                  sum_congr rfl fun a _ => by rw [← card_filter]; congr 1; ext m; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
                rw [hL, hR, sum_comm]
              have hlb_rem : 2 * Mrem.card ≤ ∑ m ∈ Mrem, (G.neighborFinset m ∩ N0.erase a1).card := by
                calc 2 * Mrem.card = ∑ _m ∈ Mrem, 2 := by simp [mul_comm]
                  _ ≤ _ := sum_le_sum hm_rem_N0
              have hub_rem : ∑ a ∈ N0.erase a1, (G.neighborFinset a ∩ Mrem).card ≤ (N0.erase a1).card := by
                calc ∑ a ∈ N0.erase a1, (G.neighborFinset a ∩ Mrem).card ≤ ∑ _a ∈ N0.erase a1, 1 := sum_le_sum h_one_rem
                  _ = (N0.erase a1).card := by simp
              rw [card_erase_of_mem ha1N, hN0_4] at hub_rem
              rw [hMrem_card, hM0_4] at hlb_rem
              rw [hsw_rem] at hlb_rem
              omega

private lemma conn_dom_deg5_13 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hCconn : (G.induce (C : Set V)).Connected) (w0 : V) (hw0 : w0 ∈ C)
    (hC13 : C.card = 13) (hdegC : ∀ v ∈ C, 5 ≤ (G.neighborFinset v ∩ C).card) :
    ∃ D ⊆ C, w0 ∈ D ∧ D.card ≤ 6 ∧ IsConnectedSet G D ∧
      ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
  let N0 := G.neighborFinset w0 ∩ C
  let M0 := (C.erase w0) \ N0
  have hN0_sub : N0 ⊆ C.erase w0 := fun x hx =>
    mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset w0 x).mp (mem_inter.mp hx).1)).symm, (mem_inter.mp hx).2⟩
  have hN0_ge5 : 5 ≤ N0.card := hdegC w0 hw0
  have hM0_card : M0.card + N0.card = 12 := by
    have h1 : M0.card = (C.erase w0).card - N0.card := by dsimp only [M0]; rw [card_sdiff, inter_eq_left.mpr hN0_sub]
    have h2 : (C.erase w0).card = 12 := by rw [card_erase_of_mem hw0, hC13]
    have h3 : N0.card ≤ (C.erase w0).card := card_le_card hN0_sub
    omega
  by_cases hM4 : M0.card ≤ 4
  · obtain ⟨D, hDC, hw0D, hDc, hDconn, hDdom⟩ := extend_cds_s6 G C hCconn w0 hw0 M0.card {w0}
      (singleton_subset_iff.mpr hw0) (mem_singleton_self _) (isConnectedSet_singleton G w0) (by
        have hsub : C.filter (fun v => v ∉ ({w0} : Finset V) ∧ ∀ d ∈ ({w0} : Finset V), ¬ G.Adj d v) ⊆ M0 := by
          intro v hv
          have hvC := (mem_filter.mp hv).1; have hvne := (mem_filter.mp hv).2.1; have hvno := (mem_filter.mp hv).2.2
          exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hvne (h ▸ mem_singleton_self _), hvC⟩,
            fun hvN => hvno w0 (mem_singleton_self _) ((G.mem_neighborFinset w0 v).mp (mem_inter.mp hvN).1)⟩
        exact card_le_card hsub)
    exact ⟨D, hDC, hw0D, by rw [card_singleton] at hDc; omega, hDconn, hDdom⟩
  · have hM_ge5 : 5 ≤ M0.card := by omega
    have hM_le7 : M0.card ≤ 7 := by omega
    have hpart_C : ∀ v ∈ C, v = w0 ∨ v ∈ N0 ∨ v ∈ M0 := fun v hv => by
      by_cases hvw : v = w0; exact Or.inl hvw
      by_cases hvN : v ∈ N0; exact Or.inr (Or.inl hvN)
      exact Or.inr (Or.inr (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvw, hv⟩, hvN⟩))
    have hfinish_D : ∀ D : Finset V, D ⊆ C → w0 ∈ D → IsConnectedSet G D →
        (∀ v ∈ N0, v ∈ D ∨ ∃ d ∈ D, G.Adj d v) →
        (∃ covM : Finset V, covM ⊆ M0 ∧ D.card + (M0.card - covM.card) ≤ 6 ∧
          (∀ m ∈ covM, m ∈ D ∨ ∃ d ∈ D, G.Adj d m)) →
        ∃ D' ⊆ C, w0 ∈ D' ∧ D'.card ≤ 6 ∧
          IsConnectedSet G D' ∧ ∀ v ∈ C, v ∈ D' ∨ ∃ d ∈ D', G.Adj d v := by
      intro D hDC hw0D hDconn hN0cov ⟨covM, hcovM_sub, hbud, hcovM⟩
      have hU_sub : C.filter (fun v => v ∉ D ∧ ∀ d ∈ D, ¬ G.Adj d v) ⊆ M0 \ covM := fun v hv => by
        have hvC := (mem_filter.mp hv).1; have hvND := (mem_filter.mp hv).2.1; have hvNo := (mem_filter.mp hv).2.2
        rcases hpart_C v hvC with rfl | hvN | hvM
        · exact absurd hw0D hvND
        · exfalso; rcases hN0cov v hvN with h | ⟨d, hdD, hdv⟩; exact hvND h; exact hvNo d hdD hdv
        · refine mem_sdiff.mpr ⟨hvM, fun hmc => ?_⟩
          rcases hcovM v hmc with h | ⟨d, hdD, hdv⟩; exact hvND h; exact hvNo d hdD hdv
      have hU_le : (C.filter (fun v => v ∉ D ∧ ∀ d ∈ D, ¬ G.Adj d v)).card ≤ M0.card - covM.card := by
        have h1 := card_le_card hU_sub
        have h2 : (M0 \ covM).card = M0.card - covM.card := by rw [card_sdiff, inter_eq_left.mpr hcovM_sub]
        omega
      obtain ⟨D', hD'C, hw0D', hD'c, hD'conn, hD'dom⟩ := extend_cds_s6 G C hCconn w0 hw0 _ D hDC hw0D hDconn hU_le
      exact ⟨D', hD'C, hw0D', by omega, hD'conn, hD'dom⟩
    by_cases hc1 : ∃ a ∈ N0, 3 ≤ (G.neighborFinset a ∩ M0).card
    · obtain ⟨a, haN, ha3⟩ := hc1
      refine hfinish_D {w0, a} (insert_subset hw0 (singleton_subset_iff.mpr (inter_subset_right haN)))
        (mem_insert_self _ _) (isConnectedSet_pair_s6 G ((G.mem_neighborFinset w0 a).mp (mem_inter.mp haN).1))
        (fun v hv => Or.inr ⟨w0, mem_insert_self _ _, (G.mem_neighborFinset w0 v).mp (mem_inter.mp hv).1⟩)
        ⟨G.neighborFinset a ∩ M0, inter_subset_right, ?_, fun m hm =>
          Or.inr ⟨a, mem_insert_of_mem (mem_singleton_self _), (G.mem_neighborFinset a m).mp (mem_inter.mp hm).1⟩⟩
      have := card_insert_le w0 ({a} : Finset V); simp at this; omega
    · let Sreach := M0.filter (fun m => ∃ a ∈ N0, G.Adj a m)
      by_cases hc3 : ∃ x ∈ Sreach, 4 ≤ (insert x (G.neighborFinset x ∩ M0)).card
      · obtain ⟨x, hxS, hx4⟩ := hc3
        have hxM : x ∈ M0 := (mem_filter.mp hxS).1
        obtain ⟨a, haN, hax⟩ := (mem_filter.mp hxS).2
        have hDconn : IsConnectedSet G ({w0, a, x} : Finset V) := by
          have h1 := isConnectedSet_pair_s6 G ((G.mem_neighborFinset w0 a).mp (mem_inter.mp haN).1)
          have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self a)) hax.symm
          convert h2 using 1; ext t; simp only [mem_insert, mem_singleton]; tauto
        have hDc : ({w0, a, x} : Finset V).card ≤ 3 := by
          have h1 := card_insert_le w0 ({a, x} : Finset V); have h2 := card_insert_le a ({x} : Finset V); simp at h2; omega
        refine hfinish_D {w0, a, x}
          (insert_subset hw0 (insert_subset (inter_subset_right haN) (singleton_subset_iff.mpr ((mem_erase.mp (mem_sdiff.mp hxM).1).2))))
          (mem_insert_self _ _) hDconn
          (fun v hv => Or.inr ⟨w0, mem_insert_self _ _, (G.mem_neighborFinset w0 v).mp (mem_inter.mp hv).1⟩)
          ⟨insert x (G.neighborFinset x ∩ M0), insert_subset hxM inter_subset_right, by omega, fun m hm => by
            rcases mem_insert.mp hm with rfl | hm'
            · exact Or.inl (by simp)
            · exact Or.inr ⟨x, by simp, (G.mem_neighborFinset x m).mp (mem_inter.mp hm').1⟩⟩
      · by_cases hfar : (M0 \ Sreach).Nonempty
        · let Cov0 := insert w0 (N0 ∪ Sreach)
          have hCov0_sub : Cov0 ⊆ C := insert_subset hw0 (union_subset inter_subset_right
            (fun m hm => (mem_erase.mp (mem_sdiff.mp (mem_filter.mp hm).1).1).2))
          obtain ⟨x₀, hx₀far⟩ := hfar
          have hx₀M : x₀ ∈ M0 := (mem_sdiff.mp hx₀far).1
          have hx₀C : x₀ ∈ C := (mem_erase.mp (mem_sdiff.mp hx₀M).1).2
          have hx₀NCov : x₀ ∉ Cov0 := fun h => by
            rcases mem_insert.mp h with h1 | h2
            · exact (mem_erase.mp (mem_sdiff.mp hx₀M).1).1 h1
            · rcases mem_union.mp h2 with hN | hS
              · exact (mem_sdiff.mp hx₀M).2 hN
              · exact (mem_sdiff.mp hx₀far).2 hS
          obtain ⟨y, hyCov, x, hxC, hxNCov, hyx⟩ :=
            exists_edge_leaving_sub_s6 G C Cov0 hCconn hCov0_sub (mem_insert_self _ _) hx₀C hx₀NCov
          have hx_ne_w : x ≠ w0 := fun h => hxNCov (h ▸ mem_insert_self _ _)
          have hx_nN : x ∉ N0 := fun h => hxNCov (mem_insert_of_mem (mem_union_left _ h))
          have hxM : x ∈ M0 := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hx_ne_w, hxC⟩, hx_nN⟩
          have hx_nS : x ∉ Sreach := fun h => hxNCov (mem_insert_of_mem (mem_union_right _ h))
          have hyS : y ∈ Sreach := by
            rcases mem_insert.mp hyCov with hyw | hy2
            · rw [hyw] at hyx
              exact absurd ((G.mem_neighborFinset w0 x).mpr hyx) fun h => hx_nN (mem_inter.mpr ⟨h, hxC⟩)
            · rcases mem_union.mp hy2 with hyN | hyS
              · exact absurd (mem_filter.mpr ⟨hxM, y, hyN, hyx⟩) hx_nS
              · exact hyS
          obtain ⟨a, haN, hay⟩ := (mem_filter.mp hyS).2
          have hx_sub : G.neighborFinset x ∩ C ⊆ G.neighborFinset x ∩ M0 := fun t ht => by
            have htC := (mem_inter.mp ht).2; have hxt := (G.mem_neighborFinset x t).mp (mem_inter.mp ht).1
            rcases hpart_C t htC with htw | htN | htM
            · rw [htw] at hxt
              exact absurd ((G.mem_neighborFinset w0 x).mpr hxt.symm) fun h => hx_nN (mem_inter.mpr ⟨h, hxC⟩)
            · exact absurd (mem_filter.mpr ⟨hxM, t, htN, hxt.symm⟩) hx_nS
            · exact mem_inter.mpr ⟨(mem_inter.mp ht).1, htM⟩
          have hx_M0_ge5 : 5 ≤ (G.neighborFinset x ∩ M0).card := (hdegC x hxC).trans (card_le_card hx_sub)
          have hx_n_self : x ∉ G.neighborFinset x ∩ M0 := fun h => G.irrefl ((G.mem_neighborFinset x x).mp (mem_inter.mp h).1)
          have hx6 : 6 ≤ (insert x (G.neighborFinset x ∩ M0)).card := by
            rw [card_insert_of_notMem hx_n_self]; omega
          have hDconn : IsConnectedSet G ({w0, a, y, x} : Finset V) := by
            have h1 := isConnectedSet_singleton G x
            have h2 := isConnectedSet_insert_of_adj G h1 (mem_singleton_self x) hyx
            have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self y _) hay
            have h4 := isConnectedSet_insert_of_adj G h3 (mem_insert_self a _) ((G.mem_neighborFinset w0 a).mp (mem_inter.mp haN).1)
            exact h4
          have hDc : ({w0, a, y, x} : Finset V).card ≤ 4 := by
            have h1 := card_insert_le w0 ({a, y, x} : Finset V)
            have h2 := card_insert_le a ({y, x} : Finset V)
            have h3 := card_insert_le y ({x} : Finset V); simp at h3; omega
          have hyC : y ∈ C := (mem_erase.mp (mem_sdiff.mp (mem_filter.mp hyS).1).1).2
          refine hfinish_D {w0, a, y, x}
            (insert_subset hw0 (insert_subset (inter_subset_right haN) (insert_subset hyC (singleton_subset_iff.mpr hxC))))
            (mem_insert_self _ _) hDconn
            (fun v hv => Or.inr ⟨w0, mem_insert_self _ _, (G.mem_neighborFinset w0 v).mp (mem_inter.mp hv).1⟩)
            ⟨insert x (G.neighborFinset x ∩ M0), insert_subset hxM inter_subset_right, by omega, fun m hm => by
              rcases mem_insert.mp hm with rfl | hm'
              · exact Or.inl (by simp)
              · exact Or.inr ⟨x, by simp, (G.mem_neighborFinset x m).mp (mem_inter.mp hm').1⟩⟩
        · exfalso
          rw [not_nonempty_iff_eq_empty] at hfar; push Not at hc1 hc3
          have hM0_sub_S : M0 ⊆ Sreach := fun m hm => by
            by_contra hmS; have : m ∈ M0 \ Sreach := mem_sdiff.mpr ⟨hm, hmS⟩
            rw [hfar] at this; exact notMem_empty m this
          have hm_N0_ge3 : ∀ m ∈ M0, 3 ≤ (G.neighborFinset m ∩ N0).card := fun m hm => by
            have hmS := hM0_sub_S hm; have hmC : m ∈ C := (mem_erase.mp (mem_sdiff.mp hm).1).2
            have hm_M0_le2 : (G.neighborFinset m ∩ M0).card ≤ 2 := by
              have h4 := hc3 m hmS
              have hnm : m ∉ G.neighborFinset m ∩ M0 := fun h => G.irrefl ((G.mem_neighborFinset m m).mp (mem_inter.mp h).1)
              rw [card_insert_of_notMem hnm] at h4; omega
            have hsub : G.neighborFinset m ∩ C ⊆ (G.neighborFinset m ∩ N0) ∪ (G.neighborFinset m ∩ M0) := fun t ht => by
              rcases hpart_C t (mem_inter.mp ht).2 with htw | htN | htM
              · have hm1 := (G.mem_neighborFinset m t).mp (mem_inter.mp ht).1
                rw [htw] at hm1
                exact absurd ((G.mem_neighborFinset w0 m).mpr hm1.symm) fun h => (mem_sdiff.mp hm).2 (mem_inter.mpr ⟨h, hmC⟩)
              · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htN⟩)
              · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htM⟩)
            have h1 := (card_le_card hsub).trans (card_union_le _ _)
            have h2 := hdegC m hmC; omega
          have hineq : 2 * N0.card < 3 * M0.card := by omega
          obtain ⟨a, haN, ha3⟩ := exists_hit_ge G N0 M0 hm_N0_ge3 hineq
          exact absurd ha3 (by have := hc1 a haN; omega)


/-! ### Section 2: `k ∈ {2, 3, 4}` (`2 ≤ S.card ≤ 4`) Closure -/

theorem delZ_k_mid_s6_17to20 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {Δ : ℕ} (hΔ5 : 5 ≤ Δ) (hΔ8 : Δ ≤ 8)
    (hn : Fintype.card V = 12 + Δ)
    (hrest : ∀ v : V, v ≠ z → 6 ≤ G.degree v) (hdz : G.degree z < 6) (hLs : Ls G < 12)
    (S : Finset V) (hzS : z ∉ S) (hlo : 2 ≤ S.card) (hhi : S.card ≤ 4)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    False := by
  classical
  let k := S.card
  let m := 6 - k
  let fib : Fin (k + 1) → Finset V := fun i =>
    Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = i)
  have hfib_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (k + 1))) fib := fun i _ j _ hij =>
    Finset.disjoint_left.mpr fun w hw1 hw2 => by
      simp only [fib, mem_filter, mem_univ, true_and] at hw1 hw2
      exact hij (hw1.choose_spec.symm.trans hw2.choose_spec)
  have hfib_lb : ∀ i : Fin (k + 1), m ≤ (fib i).card := fun i => by
    obtain ⟨u, hu⟩ := hf i
    have hui : u.1 ∈ fib i := mem_filter.mpr ⟨mem_univ u.1, u.2, hu⟩
    have hsub : G.neighborFinset u.1 ⊆ (fib i).erase u.1 ∪ insert z S := fun x hx => by
      have hadj := (G.mem_neighborFinset u.1 x).mp hx
      by_cases hxz : x = z; exact mem_union_right _ (hxz ▸ mem_insert_self _ _)
      by_cases hxS : x ∈ S; exact mem_union_right _ (mem_insert_of_mem hxS)
      exact mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm,
        mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno u ⟨x, hxz, hxS⟩ hadj).symm.trans hu⟩⟩)
    have h1 := (card_le_card hsub).trans (card_union_le ((fib i).erase u.1) (insert z S))
    rw [card_erase_of_mem hui, card_insert_of_notMem hzS] at h1
    have hdeg := hrest u.1 u.2.1; rw [← G.card_neighborFinset_eq_degree] at hdeg
    have hkc : k = S.card := rfl; have hmc : m = 6 - k := rfl; omega
  have hdisj_zS : Disjoint (Finset.univ.biUnion fib) (insert z S) := Finset.disjoint_left.mpr fun w hw1 hw2 => by
    simp only [mem_biUnion, mem_univ, true_and, fib, mem_filter] at hw1
    obtain ⟨_, ⟨hwz, hwS⟩, _⟩ := hw1
    rcases mem_insert.mp hw2 with rfl | hwS'; exact hwz rfl; exact hwS hwS'
  have hunion_eq : (Finset.univ.biUnion fib) ∪ insert z S = Finset.univ := by
    ext w; simp only [mem_union, mem_biUnion, mem_univ, true_and, mem_insert, iff_true]
    by_cases hwz : w = z; exact Or.inr (Or.inl hwz)
    by_cases hwS : w ∈ S; exact Or.inr (Or.inr hwS)
    exact Or.inl ⟨f ⟨w, hwz, hwS⟩, mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩, rfl⟩⟩
  have hsum : ∑ i : Fin (k + 1), (fib i).card = 11 + Δ - k := by
    have h := congrArg Finset.card hunion_eq
    rw [card_union_of_disjoint hdisj_zS, card_biUnion hfib_disj, card_insert_of_notMem hzS, card_univ] at h
    have hkc : k = S.card := rfl; omega
  let small : Finset (Fin (k + 1)) := Finset.univ.filter (fun i => (fib i).card = m)
  have hsmall_sub_Nz : small.biUnion fib ⊆ G.neighborFinset z := fun w hw => by
    obtain ⟨i, hi, hwi⟩ := mem_biUnion.mp hw
    have hci : (fib i).card = m := (mem_filter.mp hi).2
    obtain ⟨⟨hwz, hwS⟩, hfw⟩ := (mem_filter.mp hwi).2
    by_contra hnz
    have hsub : G.neighborFinset w ⊆ (fib i).erase w ∪ S := fun x hx => by
      have hadj := (G.mem_neighborFinset w x).mp hx
      by_cases hxz : x = z; exact absurd ((G.mem_neighborFinset z w).mpr (hxz ▸ hadj).symm) hnz
      by_cases hxS : x ∈ S; exact mem_union_right _ hxS
      exact mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm,
        mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨w, hwz, hwS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfw⟩⟩)
    have h1 := (card_le_card hsub).trans (card_union_le ((fib i).erase w) S)
    rw [card_erase_of_mem hwi] at h1
    have hdeg := hrest w hwz; rw [← G.card_neighborFinset_eq_degree] at hdeg
    have hkc : k = S.card := rfl; have hmc : m = 6 - k := rfl; omega
  have hsmall_mul : small.card * m ≤ 5 := by
    have h1 := card_le_card hsmall_sub_Nz
    rw [card_biUnion (hfib_disj.subset (subset_univ _)), G.card_neighborFinset_eq_degree] at h1
    have h2 : ∑ i ∈ small, (fib i).card = small.card * m := by
      calc ∑ i ∈ small, (fib i).card = ∑ _i ∈ small, m := sum_congr rfl fun i hi => (mem_filter.mp hi).2
        _ = small.card * m := by rw [sum_const, smul_eq_mul]
    omega
  have hpart : ∀ v : V, v = z ∨ v ∈ S ∨ ∃ i : Fin (k + 1), v ∈ fib i := fun v => by
    by_cases hvz : v = z; exact Or.inl hvz
    by_cases hvS : v ∈ S; exact Or.inr (Or.inl hvS)
    have hmem : v ∈ Finset.univ.biUnion fib := by
      rcases mem_union.mp (hunion_eq ▸ mem_univ v) with h1 | h2; exact h1
      exfalso; rcases mem_insert.mp h2 with rfl | hS; exact hvz rfl; exact hvS hS
    obtain ⟨i, _, hvi⟩ := mem_biUnion.mp hmem
    exact Or.inr (Or.inr ⟨i, hvi⟩)
  have hfib_full_S : ∀ i : Fin (k + 1), ∀ w ∈ fib i,
      ((fib i).card = m ∨ ((fib i).card = m + 1 ∧ ¬ G.Adj z w)) →
      ∀ s ∈ S, G.Adj w s := fun i w hw hcond s hsS => by
    obtain ⟨⟨hwz, hwS⟩, hfw⟩ := (mem_filter.mp hw).2
    have hsub : G.neighborFinset w ⊆ (fib i).erase w ∪ insert z (G.neighborFinset w ∩ S) := fun x hx => by
      have hadj := (G.mem_neighborFinset w x).mp hx
      by_cases hxz : x = z; exact mem_union_right _ (hxz ▸ mem_insert_self _ _)
      by_cases hxS : x ∈ S; exact mem_union_right _ (mem_insert_of_mem (mem_inter.mpr ⟨hx, hxS⟩))
      exact mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm,
        mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨w, hwz, hwS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfw⟩⟩)
    have hdeg := hrest w hwz; rw [← G.card_neighborFinset_eq_degree] at hdeg
    have hle_S : (G.neighborFinset w ∩ S).card = k := by
      have hle := card_le_card (inter_subset_right : G.neighborFinset w ∩ S ⊆ S)
      rcases hcond with hm_eq | ⟨hm1, hnz⟩
      · have h1 := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_insert_le _ _) _))
        rw [card_erase_of_mem hw, hm_eq] at h1; omega
      · have hsub_nz : G.neighborFinset w ⊆ (fib i).erase w ∪ (G.neighborFinset w ∩ S) := fun x hx => by
          rcases mem_union.mp (hsub hx) with hF | hzS'; exact mem_union_left _ hF
          rcases mem_insert.mp hzS' with htz | hxS'
          · exact absurd (htz ▸ (G.mem_neighborFinset w x).mp hx).symm hnz
          · exact mem_union_right _ hxS'
        have h1 := (card_le_card hsub_nz).trans (card_union_le _ _)
        rw [card_erase_of_mem hw, hm1] at h1; omega
    have heq : G.neighborFinset w ∩ S = S := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact (G.mem_neighborFinset w s).mp (mem_inter.mp (heq ▸ hsS)).1
  have hfib_hit_S : ∀ i : Fin (k + 1), (fib i).card ≤ 5 → ∀ v ∈ fib i, ∃ s ∈ S, G.Adj s v := by
    intro i hfi5 v hv
    obtain ⟨⟨hvz, hvS⟩, hfv⟩ := (mem_filter.mp hv).2
    have hsub : G.neighborFinset v ⊆ (fib i).erase v ∪ insert z (G.neighborFinset v ∩ S) := fun x hx => by
      have hadj := (G.mem_neighborFinset v x).mp hx
      by_cases hxz : x = z; exact mem_union_right _ (hxz ▸ mem_insert_self _ _)
      by_cases hxS : x ∈ S; exact mem_union_right _ (mem_insert_of_mem (mem_inter.mpr ⟨hx, hxS⟩))
      exact mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm,
        mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨v, hvz, hvS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfv⟩⟩)
    have hdeg := hrest v hvz; rw [← G.card_neighborFinset_eq_degree] at hdeg
    have h1 := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_insert_le _ _) _))
    rw [card_erase_of_mem hv] at h1
    obtain ⟨s, hs⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset v ∩ S).card)
    exact ⟨s, (mem_inter.mp hs).2, ((G.mem_neighborFinset v s).mp (mem_inter.mp hs).1).symm⟩
  have hfib_hit_S_nz : ∀ i : Fin (k + 1), (fib i).card = 6 → ∀ v ∈ fib i, ¬ G.Adj z v → ∃ s ∈ S, G.Adj s v := by
    intro i hfi6 v hv hnz
    obtain ⟨⟨hvz, hvS⟩, hfv⟩ := (mem_filter.mp hv).2
    have hsub : G.neighborFinset v ⊆ (fib i).erase v ∪ (G.neighborFinset v ∩ S) := fun x hx => by
      have hadj := (G.mem_neighborFinset v x).mp hx
      by_cases hxz : x = z; exact absurd (hxz ▸ hadj.symm) hnz
      by_cases hxS : x ∈ S; exact mem_union_right _ (mem_inter.mpr ⟨hx, hxS⟩)
      exact mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm,
        mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨v, hvz, hvS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfv⟩⟩)
    have hdeg := hrest v hvz; rw [← G.card_neighborFinset_eq_degree] at hdeg
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_erase_of_mem hv] at h1
    obtain ⟨s, hs⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset v ∩ S).card)
    exact ⟨s, (mem_inter.mp hs).2, ((G.mem_neighborFinset v s).mp (mem_inter.mp hs).1).symm⟩
  have hsplit : ∑ i : Fin (k + 1), (fib i).card =
      (∑ i ∈ small, (fib i).card) + (∑ i ∈ Finset.univ \ small, (fib i).card) := by
    rw [← sum_union Finset.disjoint_sdiff, union_sdiff_of_subset (subset_univ _)]
  have hsm_sum : ∑ i ∈ small, (fib i).card = small.card * m := by
    calc _ = ∑ _i ∈ small, m := sum_congr rfl fun i hi => (mem_filter.mp hi).2
      _ = small.card * m := by rw [sum_const, smul_eq_mul]
  have hnsm_ge : (Finset.univ \ small).card * (m + 1) ≤ ∑ i ∈ Finset.univ \ small, (fib i).card := by
    calc _ = ∑ _i ∈ Finset.univ \ small, (m + 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := sum_le_sum fun i hi => by
          have hne : (fib i).card ≠ m := fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ i, h⟩)
          have := hfib_lb i; omega
  have hdiff : (Finset.univ \ small).card = k + 1 - small.card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  have hle_sm : small.card ≤ k + 1 := by simpa using card_le_univ small
  have hkc : k = S.card := rfl
  have hmc : m = 6 - k := rfl
  have hclose_all_S : ∀ w₁ : V, (∀ s ∈ S, G.Adj w₁ s) →
      (∀ i : Fin (k + 1), (fib i).card ≤ 5) → False := by
    intro w₁ hw₁_S hle5
    let D := insert w₁ S
    have hD_card : D.card ≤ k + 1 := (card_insert_le w₁ S).trans (by omega)
    have hD_conn : (G.induce (D : Set V)).Connected := connected_insert_star G w₁ S hw₁_S
    let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
    have hUncov_sub : Uncov ⊆ {z} := fun v hv => by
      have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
      rcases hpart v with rfl | hvS | ⟨i, hvi⟩
      · exact mem_singleton_self _
      · exact absurd (mem_insert_of_mem hvS) hvnotD
      · exfalso; obtain ⟨s, hsS, hsv⟩ := hfib_hit_S i (hle5 i) v hvi
        exact hvno s (mem_insert_of_mem hsS) hsv
    have hUncov_le : Uncov.card ≤ 1 := (card_le_card hUncov_sub).trans (by rw [card_singleton])
    have habs := cds_absorption G hConn D ⟨w₁, mem_insert_self _ _⟩ hD_conn
    have h10 : k = 4 → 6 ≤ Δ := fun hk4 => by
      have hsm_le2 : small.card ≤ 2 := by
        have hm2 : m = 2 := by omega
        rw [hm2] at hsmall_mul; omega
      have hge13 : 13 ≤ ∑ i : Fin (k + 1), (fib i).card := by
        rw [hsplit, hsm_sum]
        have hm2 : m = 2 := by omega
        have hns := hnsm_ge
        have hsm := hsm_sum
        have hkc4 : k = 4 := hk4
        rw [hdiff, hm2] at hns
        rw [hm2] at hsm
        omega
      omega
    have h12 : 12 ≤ Fintype.card V - D.card - Uncov.card := by
      dsimp only [D] at *
      by_cases hk4 : k = 4; have := h10 hk4; omega; omega
    have h12r : (12 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h12
    push_cast at h12r; linarith
  rcases (show k = 2 ∨ k = 3 ∨ k = 4 by omega) with hk2 | hk3 | hk4
  · -- k = 2, m = 4
    have hm4 : m = 4 := by omega
    have hsum' : ∑ i : Fin (k + 1), (fib i).card = 9 + Δ := by omega
    have hsm1 : small.card ≤ 1 := by rw [hm4] at hsmall_mul; omega
    have hfib_le8 : ∀ i : Fin (k + 1), (fib i).card ≤ 8 := fun i => by
      have hsp := add_sum_erase Finset.univ (fun j => (fib j).card) (mem_univ i)
      have hge : 9 ≤ ∑ j ∈ Finset.univ.erase i, (fib j).card := by
        by_cases hsm_e : small = ∅
        · calc 9 ≤ 2 * 5 := by omega
            _ = ∑ _j ∈ Finset.univ.erase i, 5 := by rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, hk2]
            _ ≤ _ := sum_le_sum fun j _ => by
                have hne : (fib j).card ≠ m := fun h => by
                  have : j ∈ small := mem_filter.mpr ⟨mem_univ j, h⟩; rw [hsm_e] at this; exact notMem_empty j this
                have := hfib_lb j; omega
        · obtain ⟨i₀, hi₀⟩ := nonempty_iff_ne_empty.mpr hsm_e
          by_cases hii0 : i = i₀
          · calc 9 ≤ 2 * 5 := by omega
              _ = ∑ _j ∈ Finset.univ.erase i, 5 := by rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, hk2]
              _ ≤ _ := sum_le_sum fun j hj => by
                  have hne : (fib j).card ≠ m := fun h => by
                    have hj_sm : j ∈ small := mem_filter.mpr ⟨mem_univ j, h⟩
                    have : j = i₀ := by by_contra hne'; have h2 := card_le_card (insert_subset hi₀ (singleton_subset_iff.mpr hj_sm)); rw [card_pair (Ne.symm hne')] at h2; omega
                    exact (mem_erase.mp hj).1 (this.trans hii0.symm)
                  have := hfib_lb j; omega
          · have hj_ge : ∑ j ∈ Finset.univ.erase i, (fib j).card ≥ 4 + 5 := by
              have hi0_er : i₀ ∈ Finset.univ.erase i := mem_erase.mpr ⟨Ne.symm hii0, mem_univ i₀⟩
              have hsp2 := add_sum_erase (Finset.univ.erase i) (fun j => (fib j).card) hi0_er
              obtain ⟨j₁, hj₁⟩ := card_pos.mp (by rw [card_erase_of_mem hi0_er, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, hk2]; omega :
                0 < ((Finset.univ.erase i).erase i₀).card)
              have hj₁_ne : (fib j₁).card ≠ m := fun h => by
                have hj₁_sm : j₁ ∈ small := mem_filter.mpr ⟨mem_univ j₁, h⟩
                have : j₁ = i₀ := by by_contra hne'; have h2 := card_le_card (insert_subset hi₀ (singleton_subset_iff.mpr hj₁_sm)); rw [card_pair (Ne.symm hne')] at h2; omega
                exact (mem_erase.mp hj₁).1 this
              have h1 := hfib_lb j₁; have h2 := (mem_filter.mp hi₀).2
              have h3 := single_le_sum (fun t _ => Nat.zero_le (fib t).card) hj₁
              omega
            exact hj_ge
      omega
    have hex_le5 : ∃ i₀ : Fin (k + 1), (fib i₀).card ≤ 5 := by
      by_contra hall; push Not at hall
      have hge18 : 18 ≤ ∑ i : Fin (k + 1), (fib i).card := by
        calc 18 = ∑ _i : Fin (k + 1), 6 := by rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin, hk2]
          _ ≤ _ := sum_le_sum fun i _ => hall i
      omega
    obtain ⟨i₀, hi₀_le5⟩ := hex_le5
    by_cases hex_w1 : ∃ w₁ : V, w₁ ∉ insert z S ∧ ∀ s ∈ S, G.Adj w₁ s
    · obtain ⟨w₁, hw₁_n, hw₁_S⟩ := hex_w1
      let D₀ := insert w₁ S
      have hD₀_card : D₀.card = 3 := by rw [card_insert_of_notMem (fun h => hw₁_n (mem_insert_of_mem h)), show S.card = 2 from hk2]
      have hD₀_conn : (G.induce (D₀ : Set V)).Connected := connected_insert_star G w₁ S hw₁_S
      let U₀ := (Finset.univ \ D₀).filter (fun v => ∀ d ∈ D₀, ¬ G.Adj d v)
      by_cases hU₀_ok : U₀.card ≤ Δ - 3
      · have habs := cds_absorption G hConn D₀ ⟨w₁, mem_insert_self _ _⟩ hD₀_conn
        have h12 : 12 ≤ Fintype.card V - D₀.card - U₀.card := by omega
        have h12r : (12 : ℝ) ≤ ((Fintype.card V - D₀.card - U₀.card : ℕ) : ℝ) := by exact_mod_cast h12
        push_cast at h12r; linarith
      · have hU₀_ge : Δ - 2 ≤ U₀.card := by omega
        let U_R := U₀.erase z
        have hUR_ge : Δ - 3 ≤ U_R.card := by
          dsimp only [U_R]
          by_cases hzm : z ∈ U₀; rw [card_erase_of_mem hzm]; omega; rw [erase_eq_of_notMem hzm]; omega
        have hUR_sub : ∀ v ∈ U_R, ∃ i : Fin (k + 1), v ∈ fib i ∧ 6 ≤ (fib i).card ∧ (G.neighborFinset v ∩ S).card = 0 := by
          intro v hv
          have hvU := (mem_erase.mp hv).2; have hvne := (mem_erase.mp hv).1
          have hvnotD := (mem_sdiff.mp (mem_filter.mp hvU).1).2; have hvno := (mem_filter.mp hvU).2
          rcases hpart v with hvz | hvS | ⟨i, hvi⟩
          · exact absurd hvz hvne
          · exact absurd (mem_insert_of_mem hvS) hvnotD
          · refine ⟨i, hvi, ?_, card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun s hs =>
              hvno s (mem_insert_of_mem (mem_inter.mp hs).2) ((G.mem_neighborFinset v s).mp (mem_inter.mp hs).1).symm)⟩
            by_contra hlt; obtain ⟨s, hsS, hsv⟩ := hfib_hit_S i (by omega) v hvi
            exact hvno s (mem_insert_of_mem hsS) hsv
        have hUR_z_if6 : ∀ i : Fin (k + 1), (fib i).card = 6 → ∀ v ∈ U_R ∩ fib i, G.Adj z v := by
          intro i hfi6 v hv
          by_contra hnz
          obtain ⟨j, hvj, _, hS0⟩ := hUR_sub v (mem_inter.mp hv).1
          have hij : j = i := by
            by_contra hne; exact (Finset.disjoint_left.mp (hfib_disj (mem_univ j) (mem_univ i) hne)) hvj (mem_inter.mp hv).2
          obtain ⟨s, hsS, hsv⟩ := hfib_hit_S_nz i hfi6 v (mem_inter.mp hv).2 hnz
          have hmem : s ∈ G.neighborFinset v ∩ S := mem_inter.mpr ⟨(G.mem_neighborFinset v s).mpr hsv.symm, hsS⟩
          rw [card_eq_zero.mp hS0] at hmem; exact notMem_empty s hmem
        have hΔ78 : 7 ≤ Δ := by
          by_cases hΔ5_eq : Δ = 5
          · exfalso
            have hle5_all : ∀ i : Fin (k + 1), (fib i).card ≤ 5 := fun i => by
              have hsp := add_sum_erase Finset.univ (fun j => (fib j).card) (mem_univ i)
              by_cases hsm_e : small = ∅
              · have hge : 9 ≤ ∑ j ∈ Finset.univ.erase i, (fib j).card := by
                  calc 9 ≤ 2 * 5 := by omega
                    _ = ∑ _j ∈ Finset.univ.erase i, 5 := by rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, hk2]
                    _ ≤ _ := sum_le_sum fun j _ => by
                        have hne : (fib j).card ≠ m := fun h => by
                          have : j ∈ small := mem_filter.mpr ⟨mem_univ j, h⟩; rw [hsm_e] at this; exact notMem_empty j this
                        have := hfib_lb j; omega
                omega
              · obtain ⟨j₀, hj₀⟩ := nonempty_iff_ne_empty.mpr hsm_e
                by_cases hii : i = j₀
                · have hfm : (fib j₀).card = 4 := by rw [(mem_filter.mp hj₀).2, hm4]
                  rw [hii]; omega
                · have hj0_er : j₀ ∈ Finset.univ.erase i := mem_erase.mpr ⟨Ne.symm hii, mem_univ j₀⟩
                  have hsp2 := add_sum_erase (Finset.univ.erase i) (fun j => (fib j).card) hj0_er
                  obtain ⟨j₁, hj₁⟩ := card_pos.mp (by rw [card_erase_of_mem hj0_er, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, hk2]; omega :
                    0 < ((Finset.univ.erase i).erase j₀).card)
                  have hj₁_ne : (fib j₁).card ≠ m := fun h => by
                    have hj₁_sm : j₁ ∈ small := mem_filter.mpr ⟨mem_univ j₁, h⟩
                    have : j₁ = j₀ := by by_contra hne'; have h2 := card_le_card (insert_subset hj₀ (singleton_subset_iff.mpr hj₁_sm)); rw [card_pair (Ne.symm hne')] at h2; omega
                    exact (mem_erase.mp hj₁).1 this
                  have h1 := hfib_lb j₁; have h2 := (mem_filter.mp hj₀).2
                  have h3 := single_le_sum (fun t _ => Nat.zero_le (fib t).card) hj₁
                  omega
            obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < U_R.card)
            obtain ⟨i, _, hfi6, _⟩ := hUR_sub v hv; have := hle5_all i; omega
          · by_cases hΔ6_eq : Δ = 6
            · exfalso
              have hUR3 : 3 ≤ U_R.card := by omega
              have h6_z : ∀ v ∈ U_R, G.Adj z v := fun v hv => by
                obtain ⟨i, hvi, hfi6, _⟩ := hUR_sub v hv
                have hfi_le6 : (fib i).card ≤ 6 := by
                  have hsp := add_sum_erase Finset.univ (fun j => (fib j).card) (mem_univ i)
                  have hge : 9 ≤ ∑ j ∈ Finset.univ.erase i, (fib j).card := by
                    by_cases hsm_e : small = ∅
                    · calc 9 ≤ 2 * 5 := by omega
                        _ = ∑ _j ∈ Finset.univ.erase i, 5 := by rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, hk2]
                        _ ≤ _ := sum_le_sum fun j _ => by
                            have hne : (fib j).card ≠ m := fun h => by
                              have : j ∈ small := mem_filter.mpr ⟨mem_univ j, h⟩; rw [hsm_e] at this; exact notMem_empty j this
                            have := hfib_lb j; omega
                    · obtain ⟨j₀, hj₀⟩ := nonempty_iff_ne_empty.mpr hsm_e
                      by_cases hii0 : i = j₀
                      · calc 9 ≤ 2 * 5 := by omega
                          _ = ∑ _j ∈ Finset.univ.erase i, 5 := by rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, hk2]
                          _ ≤ _ := sum_le_sum fun j hj => by
                              have hne : (fib j).card ≠ m := fun h => by
                                have hj_sm : j ∈ small := mem_filter.mpr ⟨mem_univ j, h⟩
                                have : j = j₀ := by by_contra hne'; have h2 := card_le_card (insert_subset hj₀ (singleton_subset_iff.mpr hj_sm)); rw [card_pair (Ne.symm hne')] at h2; omega
                                exact (mem_erase.mp hj).1 (this.trans hii0.symm)
                              have := hfib_lb j; omega
                      · have hj0_er : j₀ ∈ Finset.univ.erase i := mem_erase.mpr ⟨Ne.symm hii0, mem_univ j₀⟩
                        have hsp2 := add_sum_erase (Finset.univ.erase i) (fun j => (fib j).card) hj0_er
                        obtain ⟨j₁, hj₁⟩ := card_pos.mp (by rw [card_erase_of_mem hj0_er, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, hk2]; omega :
                          0 < ((Finset.univ.erase i).erase j₀).card)
                        have hj₁_ne : (fib j₁).card ≠ m := fun h => by
                          have hj₁_sm : j₁ ∈ small := mem_filter.mpr ⟨mem_univ j₁, h⟩
                          have : j₁ = j₀ := by by_contra hne'; have h2 := card_le_card (insert_subset hj₀ (singleton_subset_iff.mpr hj₁_sm)); rw [card_pair (Ne.symm hne')] at h2; omega
                          exact (mem_erase.mp hj₁).1 this
                        have h1 := hfib_lb j₁; have h2 := (mem_filter.mp hj₀).2
                        have h3 := single_le_sum (fun t _ => Nat.zero_le (fib t).card) hj₁
                        omega
                  omega
                have hfi_eq6 : (fib i).card = 6 := by omega
                exact hUR_z_if6 i hfi_eq6 v (mem_inter.mpr ⟨hv, hvi⟩)
              have hsub : small.biUnion fib ∪ U_R ⊆ G.neighborFinset z := union_subset hsmall_sub_Nz fun v hv => (G.mem_neighborFinset z v).mpr (h6_z v hv)
              have hdj : Disjoint (small.biUnion fib) U_R := Finset.disjoint_left.mpr fun v hv1 hv2 => by
                obtain ⟨j, hj, hvj⟩ := mem_biUnion.mp hv1; obtain ⟨i, hvi, hfi6, _⟩ := hUR_sub v hv2
                have hij : j = i := by
                  by_contra hne; exact (Finset.disjoint_left.mp (hfib_disj (mem_univ j) (mem_univ i) hne)) hvj hvi
                have := (mem_filter.mp hj).2; rw [hij] at this; omega
              have h1 := card_le_card hsub; rw [card_union_of_disjoint hdj, G.card_neighborFinset_eq_degree] at h1
              have hsm_ne : small.Nonempty := by
                by_contra hsm_e; rw [not_nonempty_iff_eq_empty] at hsm_e
                obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < U_R.card)
                obtain ⟨i, _, hfi6, _⟩ := hUR_sub v hv
                have hsp := add_sum_erase Finset.univ (fun j => (fib j).card) (mem_univ i)
                have hge10 : 10 ≤ ∑ j ∈ Finset.univ.erase i, (fib j).card := by
                  calc 10 = ∑ _j ∈ Finset.univ.erase i, 5 := by rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, hk2]
                    _ ≤ _ := sum_le_sum fun j _ => by
                        have hne : (fib j).card ≠ m := fun h => by
                          have : j ∈ small := mem_filter.mpr ⟨mem_univ j, h⟩; rw [hsm_e] at this; exact notMem_empty j this
                        have := hfib_lb j; omega
                omega
              have hsm_c : (small.biUnion fib).card = 4 := by
                rw [card_biUnion (hfib_disj.subset (subset_univ _))]
                have hsm_1 : small.card = 1 := by have := hsm_ne.card_pos; omega
                obtain ⟨j₀, hj₀⟩ := card_eq_one.mp hsm_1
                have hj0_mem : j₀ ∈ small := by rw [hj₀]; exact mem_singleton_self j₀
                rw [hj₀, sum_singleton]; exact hm4 ▸ (mem_filter.mp hj0_mem).2
              omega
            · omega
        -- Now 7 <= Delta <= 8, 4 <= U_R.card:
        by_cases hex_7 : ∃ i_big : Fin (k + 1), 7 ≤ (fib i_big).card ∧ (U_R ∩ fib i_big).Nonempty
        · obtain ⟨i_big, hfib_7, r₀, hr₀_int⟩ := hex_7
          have hr₀_UR : r₀ ∈ U_R := (mem_inter.mp hr₀_int).1
          have hr₀_fib : r₀ ∈ fib i_big := (mem_inter.mp hr₀_int).2
          obtain ⟨i_r0, hr₀_j, _, hr₀_S0⟩ := hUR_sub r₀ hr₀_UR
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
          let K := (insert z (fib i_big)) ∩ insert r₀ (G.neighborFinset r₀)
          have hr₀_K : r₀ ∈ K := mem_inter.mpr ⟨mem_insert_of_mem hr₀_fib, mem_insert_self _ _⟩
          have hK_dom : ∀ t ∈ K, t = r₀ ∨ G.Adj r₀ t := fun t ht => by
            rcases mem_insert.mp (mem_inter.mp ht).2 with rfl | h2; exact Or.inl rfl
            exact Or.inr ((G.mem_neighborFinset r₀ t).mp h2)
          have hK_conn : (G.induce (K : Set V)).Connected := by
            have hcon := connected_insert_star G r₀ (K.erase r₀) fun t ht =>
              (hK_dom t (mem_erase.mp ht).2).resolve_left (mem_erase.mp ht).1
            rwa [insert_erase hr₀_K] at hcon
          have hfib_le7_of_7 : Δ = 7 → (fib i_big).card = 7 := fun hΔ7 => by
            have hsum16 : ∑ i : Fin (k + 1), (fib i).card = 16 := by omega
            have hsp := add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i_big)
            have h9 : 9 ≤ ∑ j ∈ Finset.univ.erase i_big, (fib j).card := by
              by_cases hsm_e : small = ∅
              · calc 9 ≤ 2 * 5 := by omega
                  _ = ∑ _j ∈ Finset.univ.erase i_big, 5 := by rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ i_big), card_univ, Fintype.card_fin, hk2]
                  _ ≤ _ := sum_le_sum fun j _ => by
                      have hne : (fib j).card ≠ m := fun h => by
                        have : j ∈ small := mem_filter.mpr ⟨mem_univ j, h⟩; rw [hsm_e] at this; exact notMem_empty j this
                      have := hfib_lb j; omega
              · obtain ⟨j₀, hj₀⟩ := nonempty_iff_ne_empty.mpr hsm_e
                have hj0_ne : j₀ ≠ i_big := fun h => by
                  have hfm := (mem_filter.mp hj₀).2; rw [h] at hfm; omega
                have hj0_er : j₀ ∈ Finset.univ.erase i_big := mem_erase.mpr ⟨hj0_ne, mem_univ j₀⟩
                have hsp2 := add_sum_erase (Finset.univ.erase i_big) (fun t => (fib t).card) hj0_er
                obtain ⟨j₁, hj₁⟩ := card_pos.mp (by rw [card_erase_of_mem hj0_er, card_erase_of_mem (mem_univ i_big), card_univ, Fintype.card_fin, hk2]; omega :
                  0 < ((Finset.univ.erase i_big).erase j₀).card)
                have hj1_ne : (fib j₁).card ≠ m := fun h => by
                  have hj1_sm : j₁ ∈ small := mem_filter.mpr ⟨mem_univ j₁, h⟩
                  have : j₁ = j₀ := by by_contra hne'; have h2 := card_le_card (insert_subset hj₀ (singleton_subset_iff.mpr hj1_sm)); rw [card_pair (Ne.symm hne')] at h2; omega
                  exact (mem_erase.mp hj₁).1 this
                have h1 := hfib_lb j₁; have h2 := (mem_filter.mp hj₀).2
                have h3 := single_le_sum (fun t _ => Nat.zero_le (fib t).card) hj₁; omega
            omega
          have hmiss_K : ((insert z (fib i_big)) \ K).card ≤ (fib i_big).card - 6 := by
            have heq : (insert z (fib i_big)) \ K = (insert z ((fib i_big).erase r₀)) \ G.neighborFinset r₀ := by
              ext t
              have hzr₀ : z ≠ r₀ := hr₀z.symm
              simp only [K, mem_sdiff, mem_inter, mem_insert, mem_erase, G.mem_neighborFinset]
              constructor
              · rintro ⟨hz | hF, hno'⟩
                · exact ⟨Or.inl hz, fun h => hno' ⟨Or.inl hz, Or.inr h⟩⟩
                · exact ⟨Or.inr ⟨fun h => hno' ⟨Or.inr hF, Or.inl h⟩, hF⟩, fun h => hno' ⟨Or.inr hF, Or.inr h⟩⟩
              · rintro ⟨hz | ⟨hne, hF⟩, hno'⟩
                · exact ⟨Or.inl hz, fun ⟨_, h⟩ => by rcases h with h | h; exact hzr₀ (hz.symm.trans h); exact hno' h⟩
                · exact ⟨Or.inr hF, fun ⟨_, h⟩ => by rcases h with h | h; exact hne h; exact hno' h⟩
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
          let B_oth := Finset.univ.filter (fun v => v ∉ insert z S ∧ ∃ j, j ≠ i_big ∧ v ∈ fib j ∧ (G.neighborFinset v ∩ S).card = 0)
          have hBoth_le : B_oth.card ≤ (if Δ = 8 ∧ (fib i_big).card = 7 then 1 else 0) := by
            have hB_sub : B_oth ⊆ G.neighborFinset z := fun v hv => by
              obtain ⟨_, j, hj_ne, hvj, hS0⟩ := (mem_filter.mp hv).2
              have hfj_le6 : (fib j).card ≤ 6 := by
                have hsp := add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i_big)
                have hsp2 := add_sum_erase (Finset.univ.erase i_big) (fun t => (fib t).card) (mem_erase.mpr ⟨hj_ne, mem_univ j⟩)
                obtain ⟨j2, hj2⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hj_ne, mem_univ j⟩), card_erase_of_mem (mem_univ i_big), card_univ, Fintype.card_fin, hk2]; omega :
                  0 < ((Finset.univ.erase i_big).erase j).card)
                have hj2_4 := hfib_lb j2; have := single_le_sum (fun t _ => Nat.zero_le (fib t).card) hj2; omega
              by_contra hnz
              by_cases hfj5 : (fib j).card ≤ 5
              · obtain ⟨s, hsS, hsv⟩ := hfib_hit_S j hfj5 v hvj
                have : s ∈ G.neighborFinset v ∩ S := mem_inter.mpr ⟨(G.mem_neighborFinset v s).mpr hsv.symm, hsS⟩
                rw [card_eq_zero.mp hS0] at this; exact notMem_empty s this
              · obtain ⟨s, hsS, hsv⟩ := hfib_hit_S_nz j (by omega) v hvj (fun h => hnz ((G.mem_neighborFinset z v).mpr h))
                have : s ∈ G.neighborFinset v ∩ S := mem_inter.mpr ⟨(G.mem_neighborFinset v s).mpr hsv.symm, hsS⟩
                rw [card_eq_zero.mp hS0] at this; exact notMem_empty s this
            by_cases hB_e : B_oth = ∅; rw [hB_e, card_empty]; omega
            obtain ⟨v₀, hv₀⟩ := nonempty_iff_ne_empty.mpr hB_e
            obtain ⟨_, j₀, hj₀_ne, hv₀j, hS0_v0⟩ := (mem_filter.mp hv₀).2
            have hfj0_6 : (fib j₀).card = 6 := by
              by_contra hne6
              have hfj0_5 : (fib j₀).card ≤ 5 := by
                have hsp := add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i_big)
                have hsp2 := add_sum_erase (Finset.univ.erase i_big) (fun t => (fib t).card) (mem_erase.mpr ⟨hj₀_ne, mem_univ j₀⟩)
                obtain ⟨j2, hj2⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hj₀_ne, mem_univ j₀⟩), card_erase_of_mem (mem_univ i_big), card_univ, Fintype.card_fin, hk2]; omega :
                  0 < ((Finset.univ.erase i_big).erase j₀).card)
                have hj2_4 := hfib_lb j2; have := single_le_sum (fun t _ => Nat.zero_le (fib t).card) hj2; omega
              obtain ⟨s, hsS, hsv⟩ := hfib_hit_S j₀ hfj0_5 v₀ hv₀j
              have : s ∈ G.neighborFinset v₀ ∩ S := mem_inter.mpr ⟨(G.mem_neighborFinset v₀ s).mpr hsv.symm, hsS⟩
              rw [card_eq_zero.mp hS0_v0] at this; exact notMem_empty s this
            have hΔ8_7 : Δ = 8 ∧ (fib i_big).card = 7 := by
              have hsp := add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i_big)
              have hsp2 := add_sum_erase (Finset.univ.erase i_big) (fun t => (fib t).card) (mem_erase.mpr ⟨hj₀_ne, mem_univ j₀⟩)
              obtain ⟨j2, hj2⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hj₀_ne, mem_univ j₀⟩), card_erase_of_mem (mem_univ i_big), card_univ, Fintype.card_fin, hk2]; omega :
                0 < ((Finset.univ.erase i_big).erase j₀).card)
              have hj2_4 := hfib_lb j2; have := single_le_sum (fun t _ => Nat.zero_le (fib t).card) hj2; omega
            rw [if_pos hΔ8_7]
            have hj2_small : ∃ j2 : Fin (k + 1), (fib j2).card = m := by
              have hsp := add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i_big)
              have hsp2 := add_sum_erase (Finset.univ.erase i_big) (fun t => (fib t).card) (mem_erase.mpr ⟨hj₀_ne, mem_univ j₀⟩)
              obtain ⟨j2, hj2⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hj₀_ne, mem_univ j₀⟩), card_erase_of_mem (mem_univ i_big), card_univ, Fintype.card_fin, hk2]; omega :
                0 < ((Finset.univ.erase i_big).erase j₀).card)
              have hj2_4 := hfib_lb j2
              have hsum_eq17 : (fib i_big).card + (fib j₀).card + (fib j2).card = 17 := by
                have hc1 : ((Finset.univ.erase i_big).erase j₀).card = 1 := by
                  rw [card_erase_of_mem (mem_erase.mpr ⟨hj₀_ne, mem_univ j₀⟩), card_erase_of_mem (mem_univ i_big), card_univ, Fintype.card_fin, hk2]
                have hsg := eq_of_subset_of_card_le (singleton_subset_iff.mpr hj2) (by rw [card_singleton]; omega)
                rw [← hsg, sum_singleton] at hsp2; omega
              exact ⟨j2, by omega⟩
            obtain ⟨j2, hj2_4⟩ := hj2_small
            have hdj : Disjoint (fib j2) B_oth := Finset.disjoint_left.mpr fun v hv1 hv2 => by
              obtain ⟨_, j, hj_ne, hvj, hS0⟩ := (mem_filter.mp hv2).2
              have hij : j = j2 := by by_contra hne; exact (Finset.disjoint_left.mp (hfib_disj (mem_univ j) (mem_univ j2) hne)) hvj hv1
              obtain ⟨s, hsS, hsv⟩ := hfib_hit_S j2 (by omega) v hv1
              have : s ∈ G.neighborFinset v ∩ S := mem_inter.mpr ⟨(G.mem_neighborFinset v s).mpr hsv.symm, hsS⟩
              rw [card_eq_zero.mp hS0] at this; exact notMem_empty s this
            have hsub_z : fib j2 ∪ B_oth ⊆ G.neighborFinset z := union_subset
              (fun v hv => hsmall_sub_Nz (mem_biUnion.mpr ⟨j2, mem_filter.mpr ⟨mem_univ j2, hj2_4⟩, hv⟩)) hB_sub
            have h1 := card_le_card hsub_z; rw [card_union_of_disjoint hdj, G.card_neighborFinset_eq_degree] at h1; omega
          obtain ⟨s₀, hs₀S⟩ := card_pos.mp (by omega : 0 < S.card)
          have hs₀_nK : s₀ ∉ K := fun h => by
            rcases mem_insert.mp (mem_inter.mp h).1 with h1 | h2
            · exact hzS (h1 ▸ hs₀S)
            · exact (mem_filter.mp h2).2.1.2 hs₀S
          obtain ⟨a₀, ha₀K, b₀, hb₀K, ha₀b₀⟩ :=
            exists_edge_leaving_k1 G hConn K ⟨r₀, hr₀_K⟩ ⟨s₀, mem_sdiff.mpr ⟨mem_univ s₀, hs₀_nK⟩⟩
          have hclose_mid : ∀ (K0 miss0 Dbase : Finset V) (a' b' : V),
              (∀ t ∈ insert z (fib i_big), t ∈ K0 ∨ t ∈ miss0) →
              (∀ t ∈ K0, t ∈ Dbase ∨ ∃ d ∈ Dbase, G.Adj d t) →
              r₀ ∈ Dbase → a' ∈ Dbase → (G.induce (Dbase : Set V)).Connected →
              G.Adj a' b' → (b' ∈ S ∨ ∃ j, j ≠ i_big ∧ b' ∈ fib j) →
              Dbase.card + 4 + miss0.card + B_oth.card ≤ Δ → False := by
            intro K0 miss0 Dbase a' b' hK0_cov hK0_dom hr₀D ha'D hDbase_conn ha'b' hb'_out hbud
            rcases hb'_out with hb'S | ⟨j', hj'_ne, hb'j'⟩
            · obtain ⟨s₁, hs₁⟩ := card_pos.mp (by rw [card_erase_of_mem hb'S]; omega : 0 < (S.erase b').card)
              have hs₁S : s₁ ∈ S := (mem_erase.mp hs₁).2
              let D := insert s₁ (insert w₁ (insert b' Dbase))
              have hD_card : D.card ≤ Dbase.card + 3 := by
                dsimp only [D]
                have h1 := card_insert_le s₁ (insert w₁ (insert b' Dbase))
                have h2 := card_insert_le w₁ (insert b' Dbase); have h3 := card_insert_le b' Dbase; omega
              have hD_conn : (G.induce (D : Set V)).Connected :=
                connected_insert_of_adj G (insert w₁ (insert b' Dbase))
                  (connected_insert_of_adj G (insert b' Dbase)
                    (connected_insert_of_adj G Dbase hDbase_conn b' a' ha'D ha'b')
                    w₁ b' (mem_insert_self _ _) (hw₁_S b' hb'S).symm)
                  s₁ w₁ (mem_insert_self _ _) (hw₁_S s₁ hs₁S)
              let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
              have hUncov_sub : Uncov ⊆ miss0 ∪ B_oth := fun v hv => by
                have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
                rcases hpart v with hvz | hvS | ⟨j, hvj⟩
                · rcases hK0_cov z (mem_insert_self _ _) with hK | hms
                  · exfalso; rcases hK0_dom z hK with hvD | ⟨d, hd, hdv⟩
                    · exact hvnotD (hvz ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hvD)))
                    · exact hvno d (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hd))) (hvz ▸ hdv)
                  · exact mem_union_left _ (hvz ▸ hms)
                · exfalso
                  by_cases hvb : v = b'; exact hvnotD (mem_insert_of_mem (mem_insert_of_mem (hvb ▸ mem_insert_self _ _)))
                  exact absurd (hw₁_S v hvS) (hvno w₁ (mem_insert_of_mem (mem_insert_self _ _)))
                · by_cases hj : j = i_big
                  · rw [hj] at hvj; by_contra hno_m
                    rcases hK0_cov v (mem_insert_of_mem hvj) with hK | hms
                    · rcases hK0_dom v hK with hvD | ⟨d, hd, hdv⟩
                      · exact hvnotD (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hvD)))
                      · exact hvno d (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hd))) hdv
                    · exact hno_m (mem_union_left _ hms)
                  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ v, fun h => by
                        rcases mem_insert.mp h with rfl | hvS
                        · exact (mem_filter.mp hvj).2.1.1 rfl
                        · exact (mem_filter.mp hvj).2.1.2 hvS,
                      j, hj, hvj, card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun s hs => by
                        have hsS := (mem_inter.mp hs).2
                        have hvs : G.Adj s v := ((G.mem_neighborFinset v s).mp (mem_inter.mp hs).1).symm
                        have heq : S = {b', s₁} := (eq_of_subset_of_card_le (insert_subset hb'S (singleton_subset_iff.mpr hs₁S))
                          (by rw [card_pair (mem_erase.mp hs₁).1.symm, show S.card = 2 from hk2])).symm
                        rw [heq] at hsS
                        rcases mem_insert.mp hsS with hsb | hs'
                        · rw [hsb] at hvs; exact hvno b' (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) hvs
                        · rw [mem_singleton.mp hs'] at hvs; exact hvno s₁ (mem_insert_self _ _) hvs)⟩)
              have hUncov_le : Uncov.card ≤ miss0.card + B_oth.card := (card_le_card hUncov_sub).trans (card_union_le _ _)
              have habs := cds_absorption G hConn D ⟨w₁, mem_insert_of_mem (mem_insert_self _ _)⟩ hD_conn
              have h12 : 12 ≤ Fintype.card V - D.card - Uncov.card := by dsimp only [D] at *; omega
              have h12r : (12 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h12
              push_cast at h12r; linarith
            · have hb'nS0_or : (G.neighborFinset b' ∩ S).Nonempty ∨ b' ∈ B_oth := by
                by_cases hpos : 0 < (G.neighborFinset b' ∩ S).card; exact Or.inl (card_pos.mp hpos)
                right; exact mem_filter.mpr ⟨mem_univ b', ⟨fun h => by
                    rcases mem_insert.mp h with rfl | hbS
                    · exact (mem_filter.mp hb'j').2.1.1 rfl
                    · exact (mem_filter.mp hb'j').2.1.2 hbS,
                  ⟨j', hj'_ne, hb'j', by omega⟩⟩⟩
              rcases hb'nS0_or with ⟨s₀', hs₀'⟩ | hb'B
              · have hs₀'S : s₀' ∈ S := (mem_inter.mp hs₀').2
                have hb's₀' : G.Adj b' s₀' := (G.mem_neighborFinset b' s₀').mp (mem_inter.mp hs₀').1
                obtain ⟨s₁, hs₁⟩ := card_pos.mp (by rw [card_erase_of_mem hs₀'S]; omega : 0 < (S.erase s₀').card)
                have hs₁S : s₁ ∈ S := (mem_erase.mp hs₁).2
                let D := insert s₁ (insert w₁ (insert s₀' (insert b' Dbase)))
                have hD_card : D.card ≤ Dbase.card + 4 := by
                  dsimp only [D]
                  have h1 := card_insert_le s₁ (insert w₁ (insert s₀' (insert b' Dbase)))
                  have h2 := card_insert_le w₁ (insert s₀' (insert b' Dbase))
                  have h3 := card_insert_le s₀' (insert b' Dbase); have h4 := card_insert_le b' Dbase; omega
                -- wait: at Delta=7 (fib_big=7), Dbase.card=2 -> 2+4=6, miss0.card=1, B_oth.card=0 -> 6+1=7!
                -- at Delta=8 (fib_big=7, B_oth=1), Dbase.card=2 -> 2+4=6, miss0=1, B_oth=1 -> 6+1+1=8!
                -- at Delta=8 (fib_big=8, B_oth=0), Dbase.card=2 -> 2+4=6, miss0=2, B_oth=0 -> 6+2=8!
                -- What if Dbase.card=3? That ONLY happens when fib_big=7/8 AND miss0=0!
                -- Wait: if fib_big=7 (Delta=8), miss0=0, B_oth=1 -> 3+4+0+1=8! If fib_big=8, miss0=1 -> 3+4+1+0=8!
                have hD_conn : (G.induce (D : Set V)).Connected :=
                  connected_insert_of_adj G (insert w₁ (insert s₀' (insert b' Dbase)))
                    (connected_insert_of_adj G (insert s₀' (insert b' Dbase))
                      (connected_insert_of_adj G (insert b' Dbase)
                        (connected_insert_of_adj G Dbase hDbase_conn b' a' ha'D ha'b')
                        s₀' b' (mem_insert_self _ _) hb's₀')
                      w₁ s₀' (mem_insert_self _ _) (hw₁_S s₀' hs₀'S).symm)
                    s₁ w₁ (mem_insert_self _ _) (hw₁_S s₁ hs₁S)
                let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
                have hUncov_sub : Uncov ⊆ miss0 ∪ B_oth := fun v hv => by
                  have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
                  rcases hpart v with hvz | hvS | ⟨j, hvj⟩
                  · rcases hK0_cov z (mem_insert_self _ _) with hK | hms
                    · exfalso; rcases hK0_dom z hK with hvD | ⟨d, hd, hdv⟩
                      · exact hvnotD (hvz ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hvD))))
                      · exact hvno d (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hd)))) (hvz ▸ hdv)
                    · exact mem_union_left _ (hvz ▸ hms)
                  · exact absurd (hw₁_S v hvS) (hvno w₁ (mem_insert_of_mem (mem_insert_self _ _)))
                  · by_cases hj : j = i_big
                    · rw [hj] at hvj; by_contra hno_m
                      rcases hK0_cov v (mem_insert_of_mem hvj) with hK | hms
                      · rcases hK0_dom v hK with hvD | ⟨d, hd, hdv⟩
                        · exact hvnotD (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hvD))))
                        · exact hvno d (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hd)))) hdv
                      · exact hno_m (mem_union_left _ hms)
                    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ v, fun h => by
                          rcases mem_insert.mp h with rfl | hvS
                          · exact (mem_filter.mp hvj).2.1.1 rfl
                          · exact (mem_filter.mp hvj).2.1.2 hvS,
                        j, hj, hvj, card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun s hs => by
                          have hsS := (mem_inter.mp hs).2
                          have hvs : G.Adj s v := ((G.mem_neighborFinset v s).mp (mem_inter.mp hs).1).symm
                          have heq : S = {s₀', s₁} := (eq_of_subset_of_card_le (insert_subset hs₀'S (singleton_subset_iff.mpr hs₁S))
                            (by rw [card_pair (mem_erase.mp hs₁).1.symm, show S.card = 2 from hk2])).symm
                          rw [heq] at hsS
                          rcases mem_insert.mp hsS with hs0 | hs'
                          · rw [hs0] at hvs; exact hvno s₀' (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) hvs
                          · rw [mem_singleton.mp hs'] at hvs; exact hvno s₁ (mem_insert_self _ _) hvs)⟩)
                have hUncov_le : Uncov.card ≤ miss0.card + B_oth.card := (card_le_card hUncov_sub).trans (card_union_le _ _)
                have habs := cds_absorption G hConn D ⟨w₁, mem_insert_of_mem (mem_insert_self _ _)⟩ hD_conn
                have h12 : 12 ≤ Fintype.card V - D.card - Uncov.card := by dsimp only [D] at *; omega
                have h12r : (12 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h12
                push_cast at h12r; linarith
              · have hB1 : B_oth = {b'} := by
                  have hΔ8_7 : Δ = 8 ∧ (fib i_big).card = 7 := by
                    by_contra hnot; rw [if_neg hnot] at hBoth_le
                    have := card_pos.mpr ⟨b', hb'B⟩; omega
                  rw [if_pos hΔ8_7] at hBoth_le
                  exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hb'B) hBoth_le).symm
                have hΔ8_7 : Δ = 8 ∧ (fib i_big).card = 7 := by
                  by_contra hnot; rw [if_neg hnot] at hBoth_le
                  have := card_pos.mpr ⟨b', hb'B⟩; omega
                have hfj'_6 : (fib j').card = 6 := by
                  have hsp := add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i_big)
                  have hsp2 := add_sum_erase (Finset.univ.erase i_big) (fun t => (fib t).card) (mem_erase.mpr ⟨hj'_ne, mem_univ j'⟩)
                  obtain ⟨j2, hj2⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hj'_ne, mem_univ j'⟩), card_erase_of_mem (mem_univ i_big), card_univ, Fintype.card_fin, hk2]; omega :
                    0 < ((Finset.univ.erase i_big).erase j').card)
                  have hj2_4 := hfib_lb j2; have := single_le_sum (fun t _ => Nat.zero_le (fib t).card) hj2
                  by_contra hne6
                  have hfj5 : (fib j').card ≤ 5 := by omega
                  obtain ⟨s, hsS, hsv⟩ := hfib_hit_S j' hfj5 b' hb'j'
                  have : s ∈ G.neighborFinset b' ∩ S := mem_inter.mpr ⟨(G.mem_neighborFinset b' s).mpr hsv.symm, hsS⟩
                  rw [card_eq_zero.mp (mem_filter.mp hb'B).2.2.choose_spec.2.2] at this; exact notMem_empty s this
                have hb'z : G.Adj z b' := by
                  by_contra hnz
                  obtain ⟨s, hsS, hsv⟩ := hfib_hit_S_nz j' hfj'_6 b' hb'j' hnz
                  have : s ∈ G.neighborFinset b' ∩ S := mem_inter.mpr ⟨(G.mem_neighborFinset b' s).mpr hsv.symm, hsS⟩
                  rw [card_eq_zero.mp (mem_filter.mp hb'B).2.2.choose_spec.2.2] at this; exact notMem_empty s this
                have hj2_ex : ∃ j2 : Fin (k + 1), (fib j2).card = m := by
                  have hsp := add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i_big)
                  have hsp2 := add_sum_erase (Finset.univ.erase i_big) (fun t => (fib t).card) (mem_erase.mpr ⟨hj'_ne, mem_univ j'⟩)
                  obtain ⟨j2, hj2⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hj'_ne, mem_univ j'⟩), card_erase_of_mem (mem_univ i_big), card_univ, Fintype.card_fin, hk2]; omega :
                    0 < ((Finset.univ.erase i_big).erase j').card)
                  have hc1 : ((Finset.univ.erase i_big).erase j').card = 1 := by
                    rw [card_erase_of_mem (mem_erase.mpr ⟨hj'_ne, mem_univ j'⟩), card_erase_of_mem (mem_univ i_big), card_univ, Fintype.card_fin, hk2]
                  have hsg := eq_of_subset_of_card_le (singleton_subset_iff.mpr hj2) (by rw [card_singleton]; omega)
                  rw [← hsg, sum_singleton] at hsp2
                  exact ⟨j2, by omega⟩
                obtain ⟨j2, hj2_4⟩ := hj2_ex
                obtain ⟨w_sm, hw_sm⟩ := card_pos.mp (by omega : 0 < (fib j2).card)
                have hw_sm_z : G.Adj z w_sm := (G.mem_neighborFinset z w_sm).mp
                  (hsmall_sub_Nz (mem_biUnion.mpr ⟨j2, mem_filter.mpr ⟨mem_univ j2, hj2_4⟩, hw_sm⟩))
                have hw_sm_S : ∀ s ∈ S, G.Adj w_sm s := hfib_full_S j2 w_sm hw_sm (Or.inl hj2_4)
                obtain ⟨s₁, hs₁S⟩ := card_pos.mp (by omega : 0 < S.card)
                obtain ⟨s₂, hs₂⟩ := card_pos.mp (by rw [card_erase_of_mem hs₁S]; omega : 0 < (S.erase s₁).card)
                have hs₂S : s₂ ∈ S := (mem_erase.mp hs₂).2
                let D := insert s₂ (insert s₁ (insert w_sm (insert z (insert b' Dbase))))
                have hD_card : D.card ≤ Dbase.card + 5 := by
                  dsimp only [D]
                  have h1 := card_insert_le s₂ (insert s₁ (insert w_sm (insert z (insert b' Dbase))))
                  have h2 := card_insert_le s₁ (insert w_sm (insert z (insert b' Dbase)))
                  have h3 := card_insert_le w_sm (insert z (insert b' Dbase))
                  have h4 := card_insert_le z (insert b' Dbase); have h5 := card_insert_le b' Dbase; omega
                have hD_conn : (G.induce (D : Set V)).Connected :=
                  connected_insert_of_adj G (insert s₁ (insert w_sm (insert z (insert b' Dbase))))
                    (connected_insert_of_adj G (insert w_sm (insert z (insert b' Dbase)))
                      (connected_insert_of_adj G (insert z (insert b' Dbase))
                        (connected_insert_of_adj G (insert b' Dbase)
                          (connected_insert_of_adj G Dbase hDbase_conn b' a' ha'D ha'b')
                          z b' (mem_insert_self _ _) hb'z.symm)
                        w_sm z (mem_insert_self _ _) hw_sm_z)
                      s₁ w_sm (mem_insert_self _ _) (hw_sm_S s₁ hs₁S))
                    s₂ w_sm (mem_insert_of_mem (mem_insert_self _ _)) (hw_sm_S s₂ hs₂S)
                let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
                have hUncov_sub : Uncov ⊆ miss0 := fun v hv => by
                  have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
                  rcases hpart v with rfl | hvS | ⟨j, hvj⟩
                  · exact absurd (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) hvnotD
                  · exact absurd (hw_sm_S v hvS) (hvno w_sm (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))
                  · by_cases hj : j = i_big
                    · rw [hj] at hvj; by_contra hno_m
                      rcases hK0_cov v (mem_insert_of_mem hvj) with hK | hms
                      · rcases hK0_dom v hK with hvD | ⟨d, hd, hdv⟩
                        · exact hvnotD (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hvD)))))
                        · exact hvno d (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hd))))) hdv
                      · exact hno_m hms
                    · exfalso
                      by_cases hvB : v ∈ B_oth
                      · rw [hB1, mem_singleton] at hvB
                        exact hvnotD (hvB ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))))
                      · have hposS : 0 < (G.neighborFinset v ∩ S).card := by
                          by_contra h0; exact hvB (mem_filter.mpr ⟨mem_univ v, ⟨fun h => (mem_insert.mp h).elim (mem_filter.mp hvj).2.1.1 (mem_filter.mp hvj).2.1.2,
                            ⟨j, hj, hvj, by omega⟩⟩⟩)
                        obtain ⟨s, hs⟩ := card_pos.mp hposS
                        have hsS := (mem_inter.mp hs).2
                        have hsv : G.Adj s v := ((G.mem_neighborFinset v s).mp (mem_inter.mp hs).1).symm
                        have heq : S = {s₁, s₂} := (eq_of_subset_of_card_le (insert_subset hs₁S (singleton_subset_iff.mpr hs₂S))
                          (by rw [card_pair (mem_erase.mp hs₂).1.symm, show S.card = 2 from hk2])).symm
                        rw [heq] at hsS; rcases mem_insert.mp hsS with hs1 | hs'
                        · rw [hs1] at hsv; exact hvno s₁ (mem_insert_of_mem (mem_insert_self _ _)) hsv
                        · rw [mem_singleton.mp hs'] at hsv; exact hvno s₂ (mem_insert_self _ _) hsv
                have hUncov_le : Uncov.card ≤ miss0.card := card_le_card hUncov_sub
                have habs := cds_absorption G hConn D ⟨z, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))⟩ hD_conn
                have h12 : 12 ≤ Fintype.card V - D.card - Uncov.card := by
                  dsimp only [D] at *
                  rw [hB1, card_singleton] at hbud; omega
                have h12r : (12 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h12
                push_cast at h12r; linarith
          have hD0_conn : (G.induce ((insert a₀ ({r₀} : Finset V) : Finset V) : Set V)).Connected := by
            by_cases har : a₀ = r₀
            · rw [show insert a₀ ({r₀} : Finset V) = insert r₀ ∅ by simp [har]]
              exact connected_insert_star G r₀ ∅ (fun _ h => absurd h (notMem_empty _))
            · have heq : insert r₀ ({a₀} : Finset V) = insert a₀ ({r₀} : Finset V) := by
                ext t; simp only [mem_insert, mem_singleton, or_comm]
              have hcon := connected_insert_star G r₀ {a₀} fun t ht => by rw [mem_singleton.mp ht]; exact (hK_dom a₀ ha₀K).resolve_left har
              exact (congrArg (fun X : Finset V => (G.induce (X : Set V)).Connected) heq).mp hcon
          have hD0_card : (insert a₀ ({r₀} : Finset V)).card ≤ 2 := by
            have := card_insert_le a₀ ({r₀} : Finset V); rw [card_singleton] at this; omega
          by_cases hb₀_out : b₀ ∈ S ∨ ∃ j, j ≠ i_big ∧ b₀ ∈ fib j
          · exact hclose_mid K ((insert z (fib i_big)) \ K) (insert a₀ ({r₀} : Finset V)) a₀ b₀
              (fun t ht => by by_cases htK : t ∈ K; exact Or.inl htK; exact Or.inr (mem_sdiff.mpr ⟨ht, htK⟩))
              (fun t ht => Or.elim (hK_dom t ht)
                (fun htr => Or.inl (htr ▸ mem_insert_of_mem (mem_singleton_self _)))
                (fun hrt => Or.inr ⟨r₀, mem_insert_of_mem (mem_singleton_self _), hrt⟩))
              (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_self _ _) hD0_conn
              ha₀b₀ hb₀_out (by
                have := hD0_card; have := hfib_le8 i_big
                by_cases hΔ8 : Δ = 8 ∧ (fib i_big).card = 7
                · rw [if_pos hΔ8] at hBoth_le; omega
                · rw [if_neg hΔ8] at hBoth_le
                  by_cases hΔ7 : Δ = 7
                  · have := hfib_le7_of_7 hΔ7; omega
                  · omega)
          · have hb₀_miss : b₀ ∈ (insert z (fib i_big)) \ K := by
              rcases hpart b₀ with rfl | hb₀S | ⟨j, hb₀j⟩
              · exact mem_sdiff.mpr ⟨mem_insert_self _ _, hb₀K⟩
              · exact absurd (Or.inl hb₀S) hb₀_out
              · by_cases hj : j = i_big; exact mem_sdiff.mpr ⟨mem_insert_of_mem (hj ▸ hb₀j), hb₀K⟩
                exact absurd (Or.inr ⟨j, hj, hb₀j⟩) hb₀_out
            have hmiss_ge1 : 1 ≤ ((insert z (fib i_big)) \ K).card := card_pos.mpr ⟨b₀, hb₀_miss⟩
            let K1 := insert b₀ K
            have hK1_conn : (G.induce (K1 : Set V)).Connected := connected_insert_of_adj G K hK_conn b₀ a₀ ha₀K ha₀b₀
            have hs₀_nK1 : s₀ ∉ K1 := fun h => by
              rcases mem_insert.mp h with h1 | h2
              · have h1m := (mem_sdiff.mp hb₀_miss).1; rw [← h1] at h1m
                rcases mem_insert.mp h1m with h2 | h3; exact hzS (h2 ▸ hs₀S); exact (mem_filter.mp h3).2.1.2 hs₀S
              · exact hs₀_nK h2
            obtain ⟨a₁, ha₁K1, b₁, hb₁K1, ha₁b₁⟩ :=
              exists_edge_leaving_k1 G hConn K1 ⟨r₀, mem_insert_of_mem hr₀_K⟩ ⟨s₀, mem_sdiff.mpr ⟨mem_univ s₀, hs₀_nK1⟩⟩
            let miss1 := ((insert z (fib i_big)) \ K).erase b₀
            have hmiss1_card : miss1.card ≤ (fib i_big).card - 7 := by
              dsimp only [miss1]; rw [card_erase_of_mem hb₀_miss]; omega
            by_cases hb₁_out : b₁ ∈ S ∨ ∃ j, j ≠ i_big ∧ b₁ ∈ fib j
            · by_cases ha₁b₀ : a₁ = b₀
              · let D1 : Finset V := {r₀, a₀, b₀}
                have hD1_card : D1.card ≤ 3 := by
                  dsimp only [D1]
                  have h1 := card_insert_le r₀ ({a₀, b₀} : Finset V); have h2 := card_insert_le a₀ ({b₀} : Finset V)
                  rw [card_singleton] at h2; omega
                have hD1_conn : (G.induce (D1 : Set V)).Connected := by
                  have h1 := connected_insert_of_adj G (insert a₀ ({r₀} : Finset V)) hD0_conn b₀ a₀ (mem_insert_self _ _) ha₀b₀
                  have heq : insert b₀ (insert a₀ ({r₀} : Finset V)) = D1 := by
                    ext t; simp only [D1, mem_insert, mem_singleton, or_comm, or_left_comm]
                  exact (congrArg (fun X : Finset V => (G.induce (X : Set V)).Connected) heq).mp h1
                exact hclose_mid K1 miss1 D1 b₀ b₁
                  (fun t ht => by
                    by_cases htK : t ∈ K; exact Or.inl (mem_insert_of_mem htK)
                    by_cases htb : t = b₀; exact Or.inl (htb ▸ mem_insert_self _ _)
                    exact Or.inr (mem_erase.mpr ⟨htb, mem_sdiff.mpr ⟨ht, htK⟩⟩))
                  (fun t ht => by
                    rcases mem_insert.mp ht with rfl | htK; exact Or.inl (by simp [D1])
                    rcases hK_dom t htK with rfl | hrt; exact Or.inl (by simp [D1])
                    exact Or.inr ⟨r₀, by simp [D1], hrt⟩)
                  (by simp [D1]) (by simp [D1]) hD1_conn (ha₁b₀ ▸ ha₁b₁) hb₁_out
                  (by
                    have := hD1_card; have := hfib_le8 i_big; have := hmiss1_card
                    by_cases hΔ8 : Δ = 8 ∧ (fib i_big).card = 7
                    · rw [if_pos hΔ8] at hBoth_le; omega
                    · rw [if_neg hΔ8] at hBoth_le
                      by_cases hΔ7 : Δ = 7
                      · have := hfib_le7_of_7 hΔ7; omega
                      · omega)
              · have ha₁K : a₁ ∈ K := (mem_insert.mp ha₁K1).resolve_left ha₁b₀
                let D1 : Finset V := insert a₁ {r₀}
                have hD1_card : D1.card ≤ 2 := by dsimp only [D1]; have := card_insert_le a₁ ({r₀} : Finset V); rw [card_singleton] at this; omega
                have hD1_conn : (G.induce (D1 : Set V)).Connected := by
                  by_cases har : a₁ = r₀
                  · rw [show D1 = insert r₀ ∅ by simp [D1, har]]; exact connected_insert_star G r₀ ∅ (fun _ h => absurd h (notMem_empty _))
                  · have heq : insert r₀ ({a₁} : Finset V) = D1 := by ext t; simp only [D1, mem_insert, mem_singleton, or_comm]
                    have hcon := connected_insert_star G r₀ {a₁} fun t ht => by rw [mem_singleton.mp ht]; exact (hK_dom a₁ ha₁K).resolve_left har
                    exact (congrArg (fun X : Finset V => (G.induce (X : Set V)).Connected) heq).mp hcon
                exact hclose_mid K ((insert z (fib i_big)) \ K) D1 a₁ b₁
                  (fun t ht => by by_cases htK : t ∈ K; exact Or.inl htK; exact Or.inr (mem_sdiff.mpr ⟨ht, htK⟩))
                  (fun t ht => Or.elim (hK_dom t ht)
                    (fun htr => Or.inl (htr ▸ mem_insert_of_mem (mem_singleton_self _)))
                    (fun hrt => Or.inr ⟨r₀, mem_insert_of_mem (mem_singleton_self _), hrt⟩))
                  (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_self _ _) hD1_conn ha₁b₁ hb₁_out
                  (by
                    have := hD1_card; have := hfib_le8 i_big
                    by_cases hΔ8 : Δ = 8 ∧ (fib i_big).card = 7
                    · rw [if_pos hΔ8] at hBoth_le; omega
                    · rw [if_neg hΔ8] at hBoth_le
                      by_cases hΔ7 : Δ = 7
                      · have := hfib_le7_of_7 hΔ7; omega
                      · omega)
            · have hb₁_miss : b₁ ∈ miss1 := by
                rcases hpart b₁ with rfl | hb₁S | ⟨j, hb₁j⟩
                · exact mem_erase.mpr ⟨fun h => hb₁K1 (h ▸ mem_insert_self _ _), mem_sdiff.mpr ⟨mem_insert_self _ _, fun h => hb₁K1 (mem_insert_of_mem h)⟩⟩
                · exact absurd (Or.inl hb₁S) hb₁_out
                · by_cases hj : j = i_big
                  · exact mem_erase.mpr ⟨fun h => hb₁K1 (h ▸ mem_insert_self _ _), mem_sdiff.mpr ⟨mem_insert_of_mem (hj ▸ hb₁j), fun h => hb₁K1 (mem_insert_of_mem h)⟩⟩
                  · exact absurd (Or.inr ⟨j, hj, hb₁j⟩) hb₁_out
              have hmiss1_ge1 : 1 ≤ miss1.card := card_pos.mpr ⟨b₁, hb₁_miss⟩
              have hfib8 : (fib i_big).card = 8 := by dsimp only [miss1] at *; rw [card_erase_of_mem hb₀_miss] at hmiss1_ge1; have := hfib_le8 i_big; omega
              have hΔ8 : Δ = 8 := by
                by_contra hne
                have hΔ7 : Δ = 7 := by omega
                have := hfib_le7_of_7 hΔ7
                omega
              have hB0 : B_oth.card = 0 := by rw [if_neg (by omega)] at hBoth_le; omega
              let K2 := insert z (fib i_big)
              have hmiss_eq2 : (insert z (fib i_big)) \ K = {b₀, b₁} := by
                refine (eq_of_subset_of_card_le (insert_subset hb₀_miss (singleton_subset_iff.mpr (mem_erase.mp hb₁_miss).2)) ?_).symm
                rw [card_pair (mem_erase.mp hb₁_miss).1.symm]; omega
              have hK2_eq : K2 = insert b₁ K1 := by
                ext t; constructor
                · intro ht; by_cases htK : t ∈ K; exact mem_insert_of_mem (mem_insert_of_mem htK)
                  have htm : t ∈ ({b₀, b₁} : Finset V) := hmiss_eq2 ▸ mem_sdiff.mpr ⟨ht, htK⟩
                  rcases mem_insert.mp htm with rfl | htb1; exact mem_insert_of_mem (mem_insert_self _ _)
                  rw [mem_singleton.mp htb1]; exact mem_insert_self _ _
                · intro ht; rcases mem_insert.mp ht with rfl | ht1; exact (mem_sdiff.mp (mem_erase.mp hb₁_miss).2).1
                  rcases mem_insert.mp ht1 with rfl | htK; exact (mem_sdiff.mp hb₀_miss).1; exact (mem_inter.mp htK).1
              have hK2_conn : (G.induce (K2 : Set V)).Connected := by
                rw [hK2_eq]; exact connected_insert_of_adj G K1 hK1_conn b₁ a₁ ha₁K1 ha₁b₁
              have hs₀_nK2 : s₀ ∉ K2 := fun h => by
                rcases mem_insert.mp h with h1 | h2; exact hzS (h1 ▸ hs₀S); exact (mem_filter.mp h2).2.1.2 hs₀S
              obtain ⟨a₂, ha₂K2, b₂, hb₂K2, ha₂b₂⟩ :=
                exists_edge_leaving_k1 G hConn K2 ⟨r₀, mem_insert_of_mem hr₀_fib⟩ ⟨s₀, mem_sdiff.mpr ⟨mem_univ s₀, hs₀_nK2⟩⟩
              have hb₂_out : b₂ ∈ S ∨ ∃ j, j ≠ i_big ∧ b₂ ∈ fib j := by
                rcases hpart b₂ with rfl | hb₂S | ⟨j, hb₂j⟩
                · exact absurd (mem_insert_self _ _) hb₂K2
                · exact Or.inl hb₂S
                · by_cases hj : j = i_big; exact absurd (mem_insert_of_mem (hj ▸ hb₂j)) hb₂K2
                  exact Or.inr ⟨j, hj, hb₂j⟩
              by_cases ha₂K : a₂ ∈ K
              · let D2 : Finset V := insert a₂ {r₀}
                have hD2_card : D2.card ≤ 2 := by dsimp only [D2]; have := card_insert_le a₂ ({r₀} : Finset V); rw [card_singleton] at this; omega
                have hD2_conn : (G.induce (D2 : Set V)).Connected := by
                  by_cases har : a₂ = r₀
                  · rw [show D2 = insert r₀ ∅ by simp [D2, har]]; exact connected_insert_star G r₀ ∅ (fun _ h => absurd h (notMem_empty _))
                  · have heq : insert r₀ ({a₂} : Finset V) = D2 := by ext t; simp only [D2, mem_insert, mem_singleton, or_comm]
                    have hcon := connected_insert_star G r₀ {a₂} fun t ht => by rw [mem_singleton.mp ht]; exact (hK_dom a₂ ha₂K).resolve_left har
                    exact (congrArg (fun X : Finset V => (G.induce (X : Set V)).Connected) heq).mp hcon
                exact hclose_mid K ((insert z (fib i_big)) \ K) D2 a₂ b₂
                  (fun t ht => by by_cases htK : t ∈ K; exact Or.inl htK; exact Or.inr (mem_sdiff.mpr ⟨ht, htK⟩))
                  (fun t ht => Or.elim (hK_dom t ht)
                    (fun htr => Or.inl (htr ▸ mem_insert_of_mem (mem_singleton_self _)))
                    (fun hrt => Or.inr ⟨r₀, mem_insert_of_mem (mem_singleton_self _), hrt⟩))
                  (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_self _ _) hD2_conn ha₂b₂ hb₂_out (by have := hD2_card; omega)
              · by_cases ha₂b₀ : a₂ = b₀
                · let D2 : Finset V := {r₀, a₀, b₀}
                  have hD2_card : D2.card ≤ 3 := by
                    dsimp only [D2]
                    have h1 := card_insert_le r₀ ({a₀, b₀} : Finset V); have h2 := card_insert_le a₀ ({b₀} : Finset V)
                    rw [card_singleton] at h2; omega
                  have hD2_conn : (G.induce (D2 : Set V)).Connected := by
                    have h1 := connected_insert_of_adj G (insert a₀ ({r₀} : Finset V)) hD0_conn b₀ a₀ (mem_insert_self _ _) ha₀b₀
                    have heq : insert b₀ (insert a₀ ({r₀} : Finset V)) = D2 := by
                      ext t; simp only [D2, mem_insert, mem_singleton, or_comm, or_left_comm]
                    exact (congrArg (fun X : Finset V => (G.induce (X : Set V)).Connected) heq).mp h1
                  exact hclose_mid K1 miss1 D2 b₀ b₂
                    (fun t ht => by
                      by_cases htK : t ∈ K; exact Or.inl (mem_insert_of_mem htK)
                      by_cases htb : t = b₀; exact Or.inl (htb ▸ mem_insert_self _ _)
                      exact Or.inr (mem_erase.mpr ⟨htb, mem_sdiff.mpr ⟨ht, htK⟩⟩))
                    (fun t ht => by
                      rcases mem_insert.mp ht with rfl | htK; exact Or.inl (by simp [D2])
                      rcases hK_dom t htK with rfl | hrt; exact Or.inl (by simp [D2])
                      exact Or.inr ⟨r₀, by simp [D2], hrt⟩)
                    (by simp [D2]) (by simp [D2]) hD2_conn (ha₂b₀ ▸ ha₂b₂) hb₂_out (by have := hD2_card; dsimp only [miss1] at *; rw [card_erase_of_mem hb₀_miss] at *; omega)
                · have ha₂b₁ : a₂ = b₁ := by
                    have htm : a₂ ∈ ({b₀, b₁} : Finset V) := hmiss_eq2 ▸ mem_sdiff.mpr ⟨ha₂K2, ha₂K⟩
                    rcases mem_insert.mp htm with h1 | h2; exact absurd h1 ha₂b₀; exact mem_singleton.mp h2
                  have hD1_conn : (G.induce (({r₀, a₀, b₀} : Finset V) : Set V)).Connected := by
                    have h1 := connected_insert_of_adj G (insert a₀ ({r₀} : Finset V)) hD0_conn b₀ a₀ (mem_insert_self _ _) ha₀b₀
                    have heq : insert b₀ (insert a₀ ({r₀} : Finset V)) = ({r₀, a₀, b₀} : Finset V) := by
                      ext t; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]
                    exact (congrArg (fun X : Finset V => (G.induce (X : Set V)).Connected) heq).mp h1
                  by_cases ha₁b₀' : a₁ = b₀
                  · let D2' : Finset V := {r₀, a₀, b₀, b₁}
                    have hD2'_card : D2'.card ≤ 4 := by
                      dsimp only [D2']
                      have h1 := card_insert_le r₀ ({a₀, b₀, b₁} : Finset V); have h2 := card_insert_le a₀ ({b₀, b₁} : Finset V)
                      have h3 := card_insert_le b₀ ({b₁} : Finset V); rw [card_singleton] at h3; omega
                    have hD2'_conn : (G.induce (D2' : Set V)).Connected := by
                      have h1 := connected_insert_of_adj G ({r₀, a₀, b₀} : Finset V) hD1_conn b₁ b₀ (by simp) (ha₁b₀' ▸ ha₁b₁)
                      have heq : insert b₁ ({r₀, a₀, b₀} : Finset V) = D2' := by
                        ext t; simp only [D2', mem_insert, mem_singleton, or_comm, or_left_comm]
                      exact (congrArg (fun X : Finset V => (G.induce (X : Set V)).Connected) heq).mp h1
                    exact hclose_mid K2 ∅ D2' b₁ b₂ (fun t ht => Or.inl ht)
                      (fun t ht => by
                        by_cases htK : t ∈ K
                        · rcases hK_dom t htK with rfl | hrt; exact Or.inl (by simp [D2'])
                          exact Or.inr ⟨r₀, by simp [D2'], hrt⟩
                        · have htm : t ∈ ({b₀, b₁} : Finset V) := hmiss_eq2 ▸ mem_sdiff.mpr ⟨ht, htK⟩
                          rcases mem_insert.mp htm with htb0 | h2
                          · rw [htb0]; exact Or.inl (by simp [D2'])
                          · rw [mem_singleton.mp h2]; exact Or.inl (by simp [D2']))
                      (by simp [D2']) (by simp [D2']) hD2'_conn (ha₂b₁ ▸ ha₂b₂) hb₂_out
                      (by have := hD2'_card; rw [card_empty]; omega)
                  · have ha₁K : a₁ ∈ K := (mem_insert.mp ha₁K1).resolve_left ha₁b₀'
                    let D2' : Finset V := {r₀, a₁, b₁}
                    have hD2'_card : D2'.card ≤ 3 := by
                      dsimp only [D2']
                      have h1 := card_insert_le r₀ ({a₁, b₁} : Finset V); have h2 := card_insert_le a₁ ({b₁} : Finset V)
                      rw [card_singleton] at h2; omega
                    have hD2'_conn : (G.induce (D2' : Set V)).Connected := by
                      have h0 : (G.induce ((insert a₁ ({r₀} : Finset V) : Finset V) : Set V)).Connected := by
                        by_cases har : a₁ = r₀
                        · rw [show insert a₁ ({r₀} : Finset V) = insert r₀ ∅ by simp [har]]; exact connected_insert_star G r₀ ∅ (fun _ h => absurd h (notMem_empty _))
                        · have heq0 : insert r₀ ({a₁} : Finset V) = insert a₁ ({r₀} : Finset V) := by
                            ext t; simp only [mem_insert, mem_singleton, or_comm]
                          have hcon := connected_insert_star G r₀ {a₁} fun t ht => by rw [mem_singleton.mp ht]; exact (hK_dom a₁ ha₁K).resolve_left har
                          exact (congrArg (fun X : Finset V => (G.induce (X : Set V)).Connected) heq0).mp hcon
                      have h1 := connected_insert_of_adj G (insert a₁ ({r₀} : Finset V)) h0 b₁ a₁ (mem_insert_self _ _) ha₁b₁
                      have heq : insert b₁ (insert a₁ ({r₀} : Finset V)) = D2' := by
                        ext t; simp only [D2', mem_insert, mem_singleton, or_comm, or_left_comm]
                      exact (congrArg (fun X : Finset V => (G.induce (X : Set V)).Connected) heq).mp h1
                    exact hclose_mid (insert b₁ K) {b₀} D2' b₁ b₂
                      (fun t ht => by
                        by_cases htK : t ∈ K; exact Or.inl (mem_insert_of_mem htK)
                        have htm : t ∈ ({b₀, b₁} : Finset V) := hmiss_eq2 ▸ mem_sdiff.mpr ⟨ht, htK⟩
                        rcases mem_insert.mp htm with rfl | h2; exact Or.inr (mem_singleton_self _)
                        rw [mem_singleton.mp h2]; exact Or.inl (mem_insert_self _ _))
                      (fun t ht => by
                        rcases mem_insert.mp ht with rfl | htK; exact Or.inl (by simp [D2'])
                        rcases hK_dom t htK with rfl | hrt; exact Or.inl (by simp [D2'])
                        exact Or.inr ⟨r₀, by simp [D2'], hrt⟩)
                      (by simp [D2']) (by simp [D2']) hD2'_conn (ha₂b₁ ▸ ha₂b₂) hb₂_out
                      (by have := hD2'_card; rw [card_singleton]; omega)
        · push Not at hex_7
          have hle6 : ∀ i : Fin (k + 1), (fib i).card ≤ 6 ∨ (U_R ∩ fib i).card = 0 := fun i => by
            by_contra hno'; push Not at hno'
            have hE : U_R ∩ fib i = ∅ := hex_7 i (by omega)
            have hne := card_pos.mp (by omega : 0 < (U_R ∩ fib i).card)
            rw [hE] at hne; exact not_nonempty_empty hne
          obtain ⟨v₀, hv₀⟩ := card_pos.mp (by omega : 0 < U_R.card)
          obtain ⟨i₁, hv₁i, hfi1_6, _⟩ := hUR_sub v₀ hv₀
          have hfi1_eq6 : (fib i₁).card = 6 := by
            rcases hle6 i₁ with h | h; omega
            exfalso; have := card_pos.mpr ⟨v₀, mem_inter.mpr ⟨hv₀, hv₁i⟩⟩; omega
          have hnot4_i1 : ∀ i : Fin (k + 1), (U_R ∩ fib i).Nonempty → (fib i).card = 6 := fun i ⟨v, hv⟩ => by
            obtain ⟨j, hvj, hfj6, _⟩ := hUR_sub v (mem_inter.mp hv).1
            have hij : j = i := by by_contra hne; exact (Finset.disjoint_left.mp (hfib_disj (mem_univ j) (mem_univ i) hne)) hvj (mem_inter.mp hv).2
            rw [hij] at hfj6; rcases hle6 i with h | h; omega; exfalso; have := card_pos.mpr ⟨v, hv⟩; omega
          by_cases hex_i2 : ∃ i₂ : Fin (k + 1), i₂ ≠ i₁ ∧ (U_R ∩ fib i₂).Nonempty
          · obtain ⟨i₂, hi₂_ne, r₂, hr₂_int⟩ := hex_i2
            have hr₂_UR := (mem_inter.mp hr₂_int).1; have hr₂_fib := (mem_inter.mp hr₂_int).2
            have hfi2_6 := hnot4_i1 i₂ ⟨r₂, hr₂_int⟩
            have hΔ8 : Δ = 8 := by
              have hsp := add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i₁)
              have hsp2 := add_sum_erase (Finset.univ.erase i₁) (fun t => (fib t).card) (mem_erase.mpr ⟨hi₂_ne, mem_univ i₂⟩)
              obtain ⟨j0, hj0⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hi₂_ne, mem_univ i₂⟩), card_erase_of_mem (mem_univ i₁), card_univ, Fintype.card_fin, hk2]; omega :
                0 < ((Finset.univ.erase i₁).erase i₂).card)
              have hc1 : ((Finset.univ.erase i₁).erase i₂).card = 1 := by
                rw [card_erase_of_mem (mem_erase.mpr ⟨hi₂_ne, mem_univ i₂⟩), card_erase_of_mem (mem_univ i₁), card_univ, Fintype.card_fin, hk2]
              have hsg := eq_of_subset_of_card_le (singleton_subset_iff.mpr hj0) (by rw [card_singleton]; omega)
              rw [← hsg, sum_singleton] at hsp2
              have hj0_ne1 : j0 ≠ i₁ := (mem_erase.mp (mem_erase.mp hj0).2).1
              have hj0_ne2 : j0 ≠ i₂ := (mem_erase.mp hj0).1
              have h5 : 5 ≤ (fib j0).card := by
                have := hfib_lb j0
                by_contra hlt4
                have hj0_4 : (fib j0).card = 4 := by omega
                have hj0_sm : j0 ∈ small := mem_filter.mpr ⟨mem_univ j0, by rw [hm4]; exact hj0_4⟩
                have hsub_z : insert v₀ (insert r₂ (fib j0)) ⊆ G.neighborFinset z := fun x hx => by
                  rcases mem_insert.mp hx with hxv0 | hx1
                  · rw [hxv0]; exact (G.mem_neighborFinset z v₀).mpr (hUR_z_if6 i₁ hfi1_eq6 v₀ (mem_inter.mpr ⟨hv₀, hv₁i⟩))
                  rcases mem_insert.mp hx1 with hxr2 | hx2
                  · rw [hxr2]; exact (G.mem_neighborFinset z r₂).mpr (hUR_z_if6 i₂ hfi2_6 r₂ hr₂_int)
                  exact hsmall_sub_Nz (mem_biUnion.mpr ⟨j0, hj0_sm, hx2⟩)
                have hv0_n2 : v₀ ∉ insert r₂ (fib j0) := fun h => by
                  rcases mem_insert.mp h with h1 | h2
                  · exact hi₂_ne ((Finset.disjoint_left.mp (hfib_disj (mem_univ i₁) (mem_univ i₂) hi₂_ne.symm)) hv₁i (h1 ▸ hr₂_fib)).elim
                  · exact hj0_ne1 ((Finset.disjoint_left.mp (hfib_disj (mem_univ i₁) (mem_univ j0) hj0_ne1.symm)) hv₁i h2).elim
                have hr2_nj0 : r₂ ∉ fib j0 := fun h =>
                  (Finset.disjoint_left.mp (hfib_disj (mem_univ i₂) (mem_univ j0) hj0_ne2.symm)) hr₂_fib h
                have hcard : (insert v₀ (insert r₂ (fib j0))).card = 6 := by
                  rw [card_insert_of_notMem hv0_n2, card_insert_of_notMem hr2_nj0, hj0_4]
                have hle := card_le_card hsub_z
                rw [hcard, G.card_neighborFinset_eq_degree] at hle; omega
              omega
            have hj0_5 : ∀ j : Fin (k + 1), j ≠ i₁ → j ≠ i₂ → (fib j).card = 5 := fun j hj1 hj2 => by
              have hsp := add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i₁)
              have hsp2 := add_sum_erase (Finset.univ.erase i₁) (fun t => (fib t).card) (mem_erase.mpr ⟨hi₂_ne, mem_univ i₂⟩)
              have hj_mem : j ∈ (Finset.univ.erase i₁).erase i₂ := mem_erase.mpr ⟨hj2, mem_erase.mpr ⟨hj1, mem_univ j⟩⟩
              have hc1 : ((Finset.univ.erase i₁).erase i₂).card = 1 := by
                rw [card_erase_of_mem (mem_erase.mpr ⟨hi₂_ne, mem_univ i₂⟩), card_erase_of_mem (mem_univ i₁), card_univ, Fintype.card_fin, hk2]
              have hsg := eq_of_subset_of_card_le (singleton_subset_iff.mpr hj_mem) (by rw [card_singleton]; omega)
              rw [← hsg, sum_singleton] at hsp2; omega
            have hr₁_z := hUR_z_if6 i₁ hfi1_eq6 v₀ (mem_inter.mpr ⟨hv₀, hv₁i⟩)
            have hr₂_z := hUR_z_if6 i₂ hfi2_6 r₂ hr₂_int
            have hr₁_dom : ∀ t ∈ fib i₁, t = v₀ ∨ G.Adj v₀ t := fun t ht => by
              by_cases htv : t = v₀; exact Or.inl htv
              obtain ⟨⟨hv₀z, hv₀nS⟩, hfv₀⟩ := (mem_filter.mp hv₁i).2
              obtain ⟨_, _, _, hv₀_S0⟩ := hUR_sub v₀ hv₀
              have hS0 := card_eq_zero.mp hv₀_S0
              have hsub : G.neighborFinset v₀ ⊆ insert z ((fib i₁).erase v₀) := fun x hx => by
                have hvx := (G.mem_neighborFinset v₀ x).mp hx
                by_cases hxz : x = z; exact hxz ▸ mem_insert_self _ _
                by_cases hxS : x ∈ S
                · exfalso; have : x ∈ G.neighborFinset v₀ ∩ S := mem_inter.mpr ⟨hx, hxS⟩; rw [hS0] at this; exact notMem_empty x this
                exact mem_insert_of_mem (mem_erase.mpr ⟨hvx.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
                  (hno ⟨v₀, hv₀z, hv₀nS⟩ ⟨x, hxz, hxS⟩ hvx).symm.trans hfv₀⟩⟩)
              have hdeg := hrest v₀ hv₀z; rw [← G.card_neighborFinset_eq_degree] at hdeg
              have heq : G.neighborFinset v₀ = insert z ((fib i₁).erase v₀) := eq_of_subset_of_card_le hsub
                (by rw [card_insert_of_notMem (fun h => (mem_filter.mp (mem_of_mem_erase h)).2.1.1 rfl), card_erase_of_mem hv₁i]; omega)
              exact Or.inr ((G.mem_neighborFinset v₀ t).mp (heq ▸ mem_insert_of_mem (mem_erase.mpr ⟨htv, ht⟩)))
            have hr₂_dom : ∀ t ∈ fib i₂, t = r₂ ∨ G.Adj r₂ t := fun t ht => by
              by_cases htr : t = r₂; exact Or.inl htr
              obtain ⟨⟨hr₂z, hr₂nS⟩, hfr₂⟩ := (mem_filter.mp hr₂_fib).2
              obtain ⟨_, _, _, hr₂_S0⟩ := hUR_sub r₂ hr₂_UR
              have hS0 := card_eq_zero.mp hr₂_S0
              have hsub : G.neighborFinset r₂ ⊆ insert z ((fib i₂).erase r₂) := fun x hx => by
                have hrx := (G.mem_neighborFinset r₂ x).mp hx
                by_cases hxz : x = z; exact hxz ▸ mem_insert_self _ _
                by_cases hxS : x ∈ S
                · exfalso; have : x ∈ G.neighborFinset r₂ ∩ S := mem_inter.mpr ⟨hx, hxS⟩; rw [hS0] at this; exact notMem_empty x this
                exact mem_insert_of_mem (mem_erase.mpr ⟨hrx.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
                  (hno ⟨r₂, hr₂z, hr₂nS⟩ ⟨x, hxz, hxS⟩ hrx).symm.trans hfr₂⟩⟩)
              have hdeg := hrest r₂ hr₂z; rw [← G.card_neighborFinset_eq_degree] at hdeg
              have heq : G.neighborFinset r₂ = insert z ((fib i₂).erase r₂) := eq_of_subset_of_card_le hsub
                (by rw [card_insert_of_notMem (fun h => (mem_filter.mp (mem_of_mem_erase h)).2.1.1 rfl), card_erase_of_mem hr₂_fib]; omega)
              exact Or.inr ((G.mem_neighborFinset r₂ t).mp (heq ▸ mem_insert_of_mem (mem_erase.mpr ⟨htr, ht⟩)))
            let K := insert z (fib i₁ ∪ fib i₂)
            have hK_conn : (G.induce (K : Set V)).Connected := by
              have h1 : IsConnectedSet G (insert z (fib i₁)) := by
                have h := connected_insert_star G v₀ (insert z ((fib i₁).erase v₀)) fun t ht => by
                  rcases mem_insert.mp ht with rfl | hF; exact hr₁_z.symm
                  exact (hr₁_dom t (mem_erase.mp hF).2).resolve_left (mem_erase.mp hF).1
                have heq : insert v₀ (insert z ((fib i₁).erase v₀)) = insert z (fib i₁) := by
                  ext t; simp only [mem_insert, mem_erase]; constructor
                  · rintro (rfl | rfl | ⟨_, h⟩); exact Or.inr hv₁i; exact Or.inl rfl; exact Or.inr h
                  · rintro (rfl | ht); exact Or.inr (Or.inl rfl)
                    by_cases htv : t = v₀; exact Or.inl htv; exact Or.inr (Or.inr ⟨htv, ht⟩)
                rw [heq] at h; exact ⟨⟨v₀, mem_insert_of_mem hv₁i⟩, fun x hx y hy => reachIn_of_induce h hx hy⟩
              have h2 : IsConnectedSet G (insert z (fib i₂)) := by
                have h := connected_insert_star G r₂ (insert z ((fib i₂).erase r₂)) fun t ht => by
                  rcases mem_insert.mp ht with rfl | hF; exact hr₂_z.symm
                  exact (hr₂_dom t (mem_erase.mp hF).2).resolve_left (mem_erase.mp hF).1
                have heq : insert r₂ (insert z ((fib i₂).erase r₂)) = insert z (fib i₂) := by
                  ext t; simp only [mem_insert, mem_erase]; constructor
                  · rintro (rfl | rfl | ⟨_, h⟩); exact Or.inr hr₂_fib; exact Or.inl rfl; exact Or.inr h
                  · rintro (rfl | ht); exact Or.inr (Or.inl rfl)
                    by_cases htr : t = r₂; exact Or.inl htr; exact Or.inr (Or.inr ⟨htr, ht⟩)
                rw [heq] at h; exact ⟨⟨r₂, mem_insert_of_mem hr₂_fib⟩, fun x hx y hy => reachIn_of_induce h hx hy⟩
              have hU := isConnectedSet_union_adj_s6 G h1 h2 (mem_insert_of_mem hv₁i) (mem_insert_self z _) hr₁_z.symm
              exact isConnectedSet_to_induce_s6 G (by convert hU using 1; ext t; simp only [K, mem_union, mem_insert]; tauto)
            obtain ⟨s₀, hs₀S⟩ := card_pos.mp (by omega : 0 < S.card)
            have hs₀_nK : s₀ ∉ K := fun h => by
              rcases mem_insert.mp h with h1 | h2; exact hzS (h1 ▸ hs₀S)
              rcases mem_union.mp h2 with h1 | h2'; exact (mem_filter.mp h1).2.1.2 hs₀S; exact (mem_filter.mp h2').2.1.2 hs₀S
            obtain ⟨a₀, ha₀K, b₀, hb₀K, ha₀b₀⟩ :=
              exists_edge_leaving_k1 G hConn K ⟨z, mem_insert_self _ _⟩ ⟨s₀, mem_sdiff.mpr ⟨mem_univ s₀, hs₀_nK⟩⟩
            have hb₀_S_or_j0 : b₀ ∈ S ∨ ∃ j, j ≠ i₁ ∧ j ≠ i₂ ∧ b₀ ∈ fib j := by
              rcases hpart b₀ with rfl | hb₀S | ⟨j, hb₀j⟩
              · exact absurd (mem_insert_self _ _) hb₀K
              · exact Or.inl hb₀S
              · by_cases hj1 : j = i₁; exact absurd (mem_insert_of_mem (mem_union_left _ (hj1 ▸ hb₀j))) hb₀K
                by_cases hj2 : j = i₂; exact absurd (mem_insert_of_mem (mem_union_right _ (hj2 ▸ hb₀j))) hb₀K
                exact Or.inr ⟨j, hj1, hj2, hb₀j⟩
            have hDbase_ex : ∃ Dbase : Finset V, Dbase ⊆ K ∧ Dbase.card ≤ 4 ∧ z ∈ Dbase ∧ a₀ ∈ Dbase ∧
                (G.induce (Dbase : Set V)).Connected ∧ (∀ t ∈ fib i₁, t ∈ Dbase ∨ ∃ d ∈ Dbase, G.Adj d t) ∧
                (∀ t ∈ fib i₂, t ∈ Dbase ∨ ∃ d ∈ Dbase, G.Adj d t) := by
              by_cases ha₀z : a₀ = z
              · refine ⟨{v₀, z, r₂}, ?_, ?_, by simp, by simp [ha₀z], ?_,
                  fun t ht => by rcases hr₁_dom t ht with rfl | h; exact Or.inl (by simp); exact Or.inr ⟨v₀, by simp, h⟩,
                  fun t ht => by rcases hr₂_dom t ht with rfl | h; exact Or.inl (by simp); exact Or.inr ⟨r₂, by simp, h⟩⟩
                · intro t ht; simp at ht; rcases ht with rfl | rfl | rfl
                  · exact mem_insert_of_mem (mem_union_left _ hv₁i)
                  · exact mem_insert_self _ _
                  · exact mem_insert_of_mem (mem_union_right _ hr₂_fib)
                · have h1 := card_insert_le v₀ ({z, r₂} : Finset V); have h2 := card_insert_le z ({r₂} : Finset V); rw [card_singleton] at h2; omega
                · have heq : insert z ({v₀, r₂} : Finset V) = ({v₀, z, r₂} : Finset V) := by
                    ext t; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]
                  have h := connected_insert_star G z {v₀, r₂} fun t ht => by
                    rcases mem_insert.mp ht with rfl | ht'; exact hr₁_z; rw [mem_singleton.mp ht']; exact hr₂_z
                  exact (congrArg (fun X : Finset V => (G.induce (X : Set V)).Connected) heq).mp h
              · refine ⟨{v₀, z, r₂, a₀}, ?_, ?_, by simp, by simp, ?_,
                  fun t ht => by rcases hr₁_dom t ht with rfl | h; exact Or.inl (by simp); exact Or.inr ⟨v₀, by simp, h⟩,
                  fun t ht => by rcases hr₂_dom t ht with rfl | h; exact Or.inl (by simp); exact Or.inr ⟨r₂, by simp, h⟩⟩
                · intro t ht; simp at ht; rcases ht with rfl | rfl | rfl | rfl
                  · exact mem_insert_of_mem (mem_union_left _ hv₁i)
                  · exact mem_insert_self _ _
                  · exact mem_insert_of_mem (mem_union_right _ hr₂_fib)
                  · exact ha₀K
                · have h1 := card_insert_le v₀ ({z, r₂, a₀} : Finset V); have h2 := card_insert_le z ({r₂, a₀} : Finset V)
                  have h3 := card_insert_le r₂ ({a₀} : Finset V); rw [card_singleton] at h3; omega
                · have h0 : (G.induce (({v₀, z, r₂} : Finset V) : Set V)).Connected := by
                    have heq : insert z ({v₀, r₂} : Finset V) = ({v₀, z, r₂} : Finset V) := by
                      ext t; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]
                    have h := connected_insert_star G z {v₀, r₂} fun t ht => by
                      rcases mem_insert.mp ht with rfl | ht'; exact hr₁_z; rw [mem_singleton.mp ht']; exact hr₂_z
                    exact (congrArg (fun X : Finset V => (G.induce (X : Set V)).Connected) heq).mp h
                  rcases mem_insert.mp ha₀K with rfl | ha₀U; exact absurd rfl ha₀z
                  rcases mem_union.mp ha₀U with ha₀1 | ha₀2
                  · by_cases hv : a₀ = v₀
                    · rw [show ({v₀, z, r₂, a₀} : Finset V) = {v₀, z, r₂} by ext t; simp [hv, or_comm, or_left_comm]]; exact h0
                    · have h1 := connected_insert_of_adj G ({v₀, z, r₂} : Finset V) h0 a₀ v₀ (by simp) ((hr₁_dom a₀ ha₀1).resolve_left hv)
                      have heq : insert a₀ ({v₀, z, r₂} : Finset V) = ({v₀, z, r₂, a₀} : Finset V) := by
                        ext t; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]
                      exact (congrArg (fun X : Finset V => (G.induce (X : Set V)).Connected) heq).mp h1
                  · by_cases hr : a₀ = r₂
                    · rw [show ({v₀, z, r₂, a₀} : Finset V) = {v₀, z, r₂} by ext t; simp [hr, or_comm, or_left_comm]]; exact h0
                    · have h1 := connected_insert_of_adj G ({v₀, z, r₂} : Finset V) h0 a₀ r₂ (by simp) ((hr₂_dom a₀ ha₀2).resolve_left hr)
                      have heq : insert a₀ ({v₀, z, r₂} : Finset V) = ({v₀, z, r₂, a₀} : Finset V) := by
                        ext t; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]
                      exact (congrArg (fun X : Finset V => (G.induce (X : Set V)).Connected) heq).mp h1
            obtain ⟨Dbase, _, hDb_c, hzDb, ha₀Db, hDb_conn, hDb_1, hDb_2⟩ := hDbase_ex
            rcases hb₀_S_or_j0 with hb₀S | ⟨j₀, hj₀1, hj₀2, hb₀j⟩
            · obtain ⟨s₁, hs₁⟩ := card_pos.mp (by rw [card_erase_of_mem hb₀S]; omega : 0 < (S.erase b₀).card)
              have hs₁S : s₁ ∈ S := (mem_erase.mp hs₁).2
              let D := insert s₁ (insert w₁ (insert b₀ Dbase))
              have hD_card : D.card ≤ 7 := by
                dsimp only [D]
                have h1 := card_insert_le s₁ (insert w₁ (insert b₀ Dbase))
                have h2 := card_insert_le w₁ (insert b₀ Dbase); have h3 := card_insert_le b₀ Dbase; omega
              have hD_conn : (G.induce (D : Set V)).Connected :=
                connected_insert_of_adj G (insert w₁ (insert b₀ Dbase))
                  (connected_insert_of_adj G (insert b₀ Dbase)
                    (connected_insert_of_adj G Dbase hDb_conn b₀ a₀ ha₀Db ha₀b₀)
                    w₁ b₀ (mem_insert_self _ _) (hw₁_S b₀ hb₀S).symm)
                  s₁ w₁ (mem_insert_self _ _) (hw₁_S s₁ hs₁S)
              let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
              have hUncov_e : Uncov = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
                have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
                rcases hpart v with rfl | hvS | ⟨j, hvj⟩
                · exact hvnotD (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hzDb)))
                · exact hvno w₁ (mem_insert_of_mem (mem_insert_self _ _)) (hw₁_S v hvS)
                · by_cases hj1 : j = i₁
                  · rcases hDb_1 v (hj1 ▸ hvj) with hvD | ⟨d, hd, hdv⟩
                    · exact hvnotD (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hvD)))
                    · exact hvno d (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hd))) hdv
                  · by_cases hj2 : j = i₂
                    · rcases hDb_2 v (hj2 ▸ hvj) with hvD | ⟨d, hd, hdv⟩
                      · exact hvnotD (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hvD)))
                      · exact hvno d (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hd))) hdv
                    · obtain ⟨s, hsS, hsv⟩ := hfib_hit_S j (hj0_5 j hj1 hj2).le v hvj
                      have heq : S = {b₀, s₁} := (eq_of_subset_of_card_le (insert_subset hb₀S (singleton_subset_iff.mpr hs₁S))
                        (by rw [card_pair (mem_erase.mp hs₁).1.symm, show S.card = 2 from hk2])).symm
                      rw [heq] at hsS; rcases mem_insert.mp hsS with hsb | hs'
                      · rw [hsb] at hsv; exact hvno b₀ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) hsv
                      · rw [mem_singleton.mp hs'] at hsv; exact hvno s₁ (mem_insert_self _ _) hsv
              have habs := cds_absorption G hConn D ⟨z, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hzDb))⟩ hD_conn
              have hUncov_0 : Uncov.card = 0 := by rw [hUncov_e, card_empty]
              have h12 : 12 ≤ Fintype.card V - D.card - Uncov.card := by dsimp only [D] at *; omega
              have h12r : (12 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h12
              push_cast at h12r; linarith
            · obtain ⟨s₀', hs₀'S, hb₀s₀'⟩ := hfib_hit_S j₀ (hj0_5 j₀ hj₀1 hj₀2).le b₀ hb₀j
              obtain ⟨s₁, hs₁⟩ := card_pos.mp (by rw [card_erase_of_mem hs₀'S]; omega : 0 < (S.erase s₀').card)
              have hs₁S : s₁ ∈ S := (mem_erase.mp hs₁).2
              let D := insert s₁ (insert w₁ (insert s₀' (insert b₀ Dbase)))
              have hD_card : D.card ≤ 8 := by
                dsimp only [D]
                have h1 := card_insert_le s₁ (insert w₁ (insert s₀' (insert b₀ Dbase)))
                have h2 := card_insert_le w₁ (insert s₀' (insert b₀ Dbase))
                have h3 := card_insert_le s₀' (insert b₀ Dbase); have h4 := card_insert_le b₀ Dbase; omega
              have hD_conn : (G.induce (D : Set V)).Connected :=
                connected_insert_of_adj G (insert w₁ (insert s₀' (insert b₀ Dbase)))
                  (connected_insert_of_adj G (insert s₀' (insert b₀ Dbase))
                    (connected_insert_of_adj G (insert b₀ Dbase)
                      (connected_insert_of_adj G Dbase hDb_conn b₀ a₀ ha₀Db ha₀b₀)
                      s₀' b₀ (mem_insert_self _ _) hb₀s₀'.symm)
                    w₁ s₀' (mem_insert_self _ _) (hw₁_S s₀' hs₀'S).symm)
                  s₁ w₁ (mem_insert_self _ _) (hw₁_S s₁ hs₁S)
              let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
              have hUncov_e : Uncov = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
                have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
                rcases hpart v with rfl | hvS | ⟨j, hvj⟩
                · exact hvnotD (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hzDb))))
                · exact hvno w₁ (mem_insert_of_mem (mem_insert_self _ _)) (hw₁_S v hvS)
                · by_cases hj1 : j = i₁
                  · rcases hDb_1 v (hj1 ▸ hvj) with hvD | ⟨d, hd, hdv⟩
                    · exact hvnotD (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hvD))))
                    · exact hvno d (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hd)))) hdv
                  · by_cases hj2 : j = i₂
                    · rcases hDb_2 v (hj2 ▸ hvj) with hvD | ⟨d, hd, hdv⟩
                      · exact hvnotD (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hvD))))
                      · exact hvno d (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hd)))) hdv
                    · obtain ⟨s, hsS, hsv⟩ := hfib_hit_S j (hj0_5 j hj1 hj2).le v hvj
                      have heq : S = {s₀', s₁} := (eq_of_subset_of_card_le (insert_subset hs₀'S (singleton_subset_iff.mpr hs₁S))
                        (by rw [card_pair (mem_erase.mp hs₁).1.symm, show S.card = 2 from hk2])).symm
                      rw [heq] at hsS; rcases mem_insert.mp hsS with hs0 | hs'
                      · rw [hs0] at hsv; exact hvno s₀' (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) hsv
                      · rw [mem_singleton.mp hs'] at hsv; exact hvno s₁ (mem_insert_self _ _) hsv
              have habs := cds_absorption G hConn D ⟨z, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hzDb)))⟩ hD_conn
              have hUncov_0 : Uncov.card = 0 := by rw [hUncov_e, card_empty]
              have h12 : 12 ≤ Fintype.card V - D.card - Uncov.card := by dsimp only [D] at *; omega
              have h12r : (12 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h12
              push_cast at h12r; linarith
          · push Not at hex_i2
            have hUR_sub_i1 : ∀ v ∈ U_R, v ∈ fib i₁ := fun v hv => by
              obtain ⟨j, hvj, _, _⟩ := hUR_sub v hv
              by_cases hj1 : j = i₁; exact hj1 ▸ hvj
              have hE := hex_i2 j hj1; have hpos := card_pos.mpr ⟨v, mem_inter.mpr ⟨hv, hvj⟩⟩; rw [hE, card_empty] at hpos; omega
            have hr₁_z := hUR_z_if6 i₁ hfi1_eq6 v₀ (mem_inter.mpr ⟨hv₀, hv₁i⟩)
            have hr₁_dom : ∀ t ∈ fib i₁, t = v₀ ∨ G.Adj v₀ t := fun t ht => by
              by_cases htv : t = v₀; exact Or.inl htv
              obtain ⟨⟨hv₀z, hv₀nS⟩, hfv₀⟩ := (mem_filter.mp hv₁i).2
              obtain ⟨_, _, _, hv₀_S0⟩ := hUR_sub v₀ hv₀
              have hS0 := card_eq_zero.mp hv₀_S0
              have hsub : G.neighborFinset v₀ ⊆ insert z ((fib i₁).erase v₀) := fun x hx => by
                have hvx := (G.mem_neighborFinset v₀ x).mp hx
                by_cases hxz : x = z; exact hxz ▸ mem_insert_self _ _
                by_cases hxS : x ∈ S
                · exfalso; have : x ∈ G.neighborFinset v₀ ∩ S := mem_inter.mpr ⟨hx, hxS⟩; rw [hS0] at this; exact notMem_empty x this
                exact mem_insert_of_mem (mem_erase.mpr ⟨hvx.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
                  (hno ⟨v₀, hv₀z, hv₀nS⟩ ⟨x, hxz, hxS⟩ hvx).symm.trans hfv₀⟩⟩)
              have hdeg := hrest v₀ hv₀z; rw [← G.card_neighborFinset_eq_degree] at hdeg
              have heq : G.neighborFinset v₀ = insert z ((fib i₁).erase v₀) := eq_of_subset_of_card_le hsub
                (by rw [card_insert_of_notMem (fun h => (mem_filter.mp (mem_of_mem_erase h)).2.1.1 rfl), card_erase_of_mem hv₁i]; omega)
              exact Or.inr ((G.mem_neighborFinset v₀ t).mp (heq ▸ mem_insert_of_mem (mem_erase.mpr ⟨htv, ht⟩)))
            let K := insert z (fib i₁)
            have hK_conn : (G.induce (K : Set V)).Connected := by
              have h := connected_insert_star G v₀ (insert z ((fib i₁).erase v₀)) fun t ht => by
                rcases mem_insert.mp ht with rfl | hF; exact hr₁_z.symm
                exact (hr₁_dom t (mem_erase.mp hF).2).resolve_left (mem_erase.mp hF).1
              have heq : insert v₀ (insert z ((fib i₁).erase v₀)) = K := by
                ext t; simp only [K, mem_insert, mem_erase]; constructor
                · rintro (rfl | rfl | ⟨_, h⟩); exact Or.inr hv₁i; exact Or.inl rfl; exact Or.inr h
                · rintro (rfl | ht); exact Or.inr (Or.inl rfl)
                  by_cases htv : t = v₀; exact Or.inl htv; exact Or.inr (Or.inr ⟨htv, ht⟩)
              rw [heq] at h; exact h
            obtain ⟨s₀, hs₀S⟩ := card_pos.mp (by omega : 0 < S.card)
            have hs₀_nK : s₀ ∉ K := fun h => by
              rcases mem_insert.mp h with h1 | h2; exact hzS (h1 ▸ hs₀S); exact (mem_filter.mp h2).2.1.2 hs₀S
            obtain ⟨a₀, ha₀K, b₀, hb₀K, ha₀b₀⟩ :=
              exists_edge_leaving_k1 G hConn K ⟨v₀, mem_insert_of_mem hv₁i⟩ ⟨s₀, mem_sdiff.mpr ⟨mem_univ s₀, hs₀_nK⟩⟩
            have hDbase_ex : ∃ Dbase : Finset V, Dbase ⊆ K ∧ Dbase.card ≤ 2 ∧ v₀ ∈ Dbase ∧ a₀ ∈ Dbase ∧
                (G.induce (Dbase : Set V)).Connected ∧ (∀ t ∈ K, t ∈ Dbase ∨ ∃ d ∈ Dbase, G.Adj d t) := by
              refine ⟨insert a₀ {v₀}, ?_, ?_, mem_insert_of_mem (mem_singleton_self _), mem_insert_self _ _, ?_, ?_⟩
              · exact insert_subset ha₀K (singleton_subset_iff.mpr (mem_insert_of_mem hv₁i))
              · have := card_insert_le a₀ ({v₀} : Finset V); rw [card_singleton] at this; omega
              · by_cases har : a₀ = v₀
                · rw [show insert a₀ ({v₀} : Finset V) = insert v₀ ∅ by simp [har]]; exact connected_insert_star G v₀ ∅ (fun _ h => absurd h (notMem_empty _))
                · have heq : insert v₀ ({a₀} : Finset V) = insert a₀ ({v₀} : Finset V) := by
                    ext t; simp only [mem_insert, mem_singleton, or_comm]
                  have hcon := connected_insert_star G v₀ {a₀} fun t ht => by
                    rw [mem_singleton.mp ht]; rcases mem_insert.mp ha₀K with haz | hF
                    · exact haz ▸ hr₁_z.symm
                    · exact (hr₁_dom a₀ hF).resolve_left har
                  exact (congrArg (fun X : Finset V => (G.induce (X : Set V)).Connected) heq).mp hcon
              · intro t ht; rcases mem_insert.mp ht with htz | hF
                · exact Or.inr ⟨v₀, mem_insert_of_mem (mem_singleton_self _), htz ▸ hr₁_z.symm⟩
                · rcases hr₁_dom t hF with htv | hvt; exact Or.inl (htv ▸ mem_insert_of_mem (mem_singleton_self _))
                  exact Or.inr ⟨v₀, mem_insert_of_mem (mem_singleton_self _), hvt⟩
            obtain ⟨Dbase, _, hDb_c, hv₀Db, ha₀Db, hDb_conn, hDb_dom⟩ := hDbase_ex
            have hb₀_S_or_j0 : b₀ ∈ S ∨ ∃ j, j ≠ i₁ ∧ b₀ ∈ fib j := by
              rcases hpart b₀ with rfl | hb₀S | ⟨j, hb₀j⟩
              · exact absurd (mem_insert_self _ _) hb₀K
              · exact Or.inl hb₀S
              · by_cases hj1 : j = i₁; exact absurd (mem_insert_of_mem (hj1 ▸ hb₀j)) hb₀K
                exact Or.inr ⟨j, hj1, hb₀j⟩
            have hdom_other : ∀ v, v ∉ insert z S → v ∉ fib i₁ → v = w₁ ∨ G.Adj w₁ v ∨ ∃ s ∈ S, G.Adj s v := by
              intro v hvn hvni1
              by_cases hvD0 : v ∈ D₀
              · rcases mem_insert.mp hvD0 with rfl | hvS; exact Or.inl rfl
                exact absurd (mem_insert_of_mem hvS) hvn
              · by_contra hno_all; push Not at hno_all
                have hvU : v ∈ U_R := by
                  refine mem_erase.mpr ⟨fun h => hvn (h ▸ mem_insert_self _ _), mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ v, hvD0⟩, fun d hd => ?_⟩⟩
                  rcases mem_insert.mp hd with rfl | hdS
                  · exact hno_all.2.1
                  · exact hno_all.2.2 d hdS
                exact hvni1 (hUR_sub_i1 v hvU)
            obtain ⟨s₁, hs₁S⟩ := card_pos.mp (by omega : 0 < S.card)
            obtain ⟨s₂, hs₂⟩ := card_pos.mp (by rw [card_erase_of_mem hs₁S]; omega : 0 < (S.erase s₁).card)
            have hs₂S : s₂ ∈ S := (mem_erase.mp hs₂).2
            have hS_eq : S = {s₁, s₂} := (eq_of_subset_of_card_le (insert_subset hs₁S (singleton_subset_iff.mpr hs₂S))
              (by rw [card_pair (mem_erase.mp hs₂).1.symm, show S.card = 2 from hk2])).symm
            rcases hb₀_S_or_j0 with hb₀S | ⟨j, hj1, hb₀j⟩
            · obtain ⟨s', hs'⟩ := card_pos.mp (by rw [card_erase_of_mem hb₀S]; omega : 0 < (S.erase b₀).card)
              have hs'S : s' ∈ S := (mem_erase.mp hs').2
              let D := insert s' (insert w₁ (insert b₀ Dbase))
              have hD_card : D.card ≤ 5 := by
                dsimp only [D]
                have h1 := card_insert_le s' (insert w₁ (insert b₀ Dbase))
                have h2 := card_insert_le w₁ (insert b₀ Dbase); have h3 := card_insert_le b₀ Dbase; omega
              have hD_conn : (G.induce (D : Set V)).Connected :=
                connected_insert_of_adj G (insert w₁ (insert b₀ Dbase))
                  (connected_insert_of_adj G (insert b₀ Dbase)
                    (connected_insert_of_adj G Dbase hDb_conn b₀ a₀ ha₀Db ha₀b₀)
                    w₁ b₀ (mem_insert_self _ _) (hw₁_S b₀ hb₀S).symm)
                  s' w₁ (mem_insert_self _ _) (hw₁_S s' hs'S)
              let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
              have hUncov_e : Uncov = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
                have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
                rcases hpart v with hvz | hvS | ⟨j', hvj'⟩
                · rw [hvz] at hvnotD hvno
                  rcases hDb_dom z (mem_insert_self _ _) with hvD | ⟨d, hd, hdv⟩
                  · exact hvnotD (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hvD)))
                  · exact hvno d (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hd))) hdv
                · exact hvno w₁ (mem_insert_of_mem (mem_insert_self _ _)) (hw₁_S v hvS)
                · by_cases hj'1 : j' = i₁
                  · rcases hDb_dom v (mem_insert_of_mem (hj'1 ▸ hvj')) with hvD | ⟨d, hd, hdv⟩
                    · exact hvnotD (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hvD)))
                    · exact hvno d (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hd))) hdv
                  · have hvni1 : v ∉ fib i₁ := fun h =>
                      (Finset.disjoint_left.mp (hfib_disj (mem_univ j') (mem_univ i₁) hj'1)) hvj' h
                    rcases hdom_other v (fun h => by
                        obtain ⟨⟨hvz, hvS⟩, _⟩ := (mem_filter.mp hvj').2
                        rcases mem_insert.mp h with rfl | hS'; exact hvz rfl; exact hvS hS') hvni1 with hvw | hwv | ⟨s, hsS, hsv⟩
                    · exact hvnotD (hvw ▸ mem_insert_of_mem (mem_insert_self _ _))
                    · exact hvno w₁ (mem_insert_of_mem (mem_insert_self _ _)) hwv
                    · have heq : S = {b₀, s'} := (eq_of_subset_of_card_le (insert_subset hb₀S (singleton_subset_iff.mpr hs'S))
                        (by rw [card_pair (mem_erase.mp hs').1.symm, show S.card = 2 from hk2])).symm
                      rw [heq] at hsS; rcases mem_insert.mp hsS with hsb | hs''
                      · rw [hsb] at hsv; exact hvno b₀ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) hsv
                      · rw [mem_singleton.mp hs''] at hsv; exact hvno s' (mem_insert_self _ _) hsv
              have habs := cds_absorption G hConn D ⟨v₀, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hv₀Db))⟩ hD_conn
              have hUncov_0 : Uncov.card = 0 := by rw [hUncov_e, card_empty]
              have h12 : 12 ≤ Fintype.card V - D.card - Uncov.card := by dsimp only [D] at *; omega
              have h12r : (12 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h12
              push_cast at h12r; linarith
            · have hb₀_n : b₀ ∉ insert z S := fun h => by
                obtain ⟨⟨hbz, hbS⟩, _⟩ := (mem_filter.mp hb₀j).2
                rcases mem_insert.mp h with rfl | hS'; exact hbz rfl; exact hbS hS'
              have hb₀_ni1 : b₀ ∉ fib i₁ := fun h =>
                (Finset.disjoint_left.mp (hfib_disj (mem_univ j) (mem_univ i₁) hj1)) hb₀j h
              rcases hdom_other b₀ hb₀_n hb₀_ni1 with hbw | hwb0 | ⟨s₀', hs₀'S, hb₀s₀'⟩
              · let D := insert s₂ (insert s₁ (insert w₁ Dbase))
                have hD_card : D.card ≤ 5 := by
                  dsimp only [D]
                  have h1 := card_insert_le s₂ (insert s₁ (insert w₁ Dbase))
                  have h2 := card_insert_le s₁ (insert w₁ Dbase); have h3 := card_insert_le w₁ Dbase; omega
                have hD_conn : (G.induce (D : Set V)).Connected :=
                  connected_insert_of_adj G (insert s₁ (insert w₁ Dbase))
                    (connected_insert_of_adj G (insert w₁ Dbase)
                      (connected_insert_of_adj G Dbase hDb_conn w₁ a₀ ha₀Db (hbw ▸ ha₀b₀))
                      s₁ w₁ (mem_insert_self _ _) (hw₁_S s₁ hs₁S))
                    s₂ w₁ (mem_insert_of_mem (mem_insert_self _ _)) (hw₁_S s₂ hs₂S)
                let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
                have hUncov_e : Uncov = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
                  have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
                  rcases hpart v with hvz | hvS | ⟨j', hvj'⟩
                  · rcases hDb_dom z (mem_insert_self _ _) with hvD | ⟨d, hd, hdv⟩
                    · exact hvnotD (hvz ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hvD)))
                    · exact hvno d (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hd))) (hvz ▸ hdv)
                  · exact hvno w₁ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) (hw₁_S v hvS)
                  · by_cases hj'1 : j' = i₁
                    · rcases hDb_dom v (mem_insert_of_mem (hj'1 ▸ hvj')) with hvD | ⟨d, hd, hdv⟩
                      · exact hvnotD (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hvD)))
                      · exact hvno d (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hd))) hdv
                    · have hvni1 : v ∉ fib i₁ := fun h =>
                        (Finset.disjoint_left.mp (hfib_disj (mem_univ j') (mem_univ i₁) hj'1)) hvj' h
                      rcases hdom_other v (fun h => by
                          obtain ⟨⟨hvz, hvS⟩, _⟩ := (mem_filter.mp hvj').2
                          rcases mem_insert.mp h with rfl | hS'; exact hvz rfl; exact hvS hS') hvni1 with hvw | hwv | ⟨s, hsS, hsv⟩
                      · exact hvnotD (hvw ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
                      · exact hvno w₁ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) hwv
                      · rw [hS_eq] at hsS; rcases mem_insert.mp hsS with hs1 | hs''
                        · rw [hs1] at hsv; exact hvno s₁ (mem_insert_of_mem (mem_insert_self _ _)) hsv
                        · rw [mem_singleton.mp hs''] at hsv; exact hvno s₂ (mem_insert_self _ _) hsv
                have habs := cds_absorption G hConn D ⟨v₀, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hv₀Db))⟩ hD_conn
                have hUncov_0 : Uncov.card = 0 := by rw [hUncov_e, card_empty]
                have h12 : 12 ≤ Fintype.card V - D.card - Uncov.card := by dsimp only [D] at *; omega
                have h12r : (12 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h12
                push_cast at h12r; linarith
              · let D := insert s₂ (insert s₁ (insert w₁ (insert b₀ Dbase)))
                have hD_card : D.card ≤ 6 := by
                  dsimp only [D]
                  have h1 := card_insert_le s₂ (insert s₁ (insert w₁ (insert b₀ Dbase)))
                  have h2 := card_insert_le s₁ (insert w₁ (insert b₀ Dbase))
                  have h3 := card_insert_le w₁ (insert b₀ Dbase); have h4 := card_insert_le b₀ Dbase; omega
                have hD_conn : (G.induce (D : Set V)).Connected :=
                  connected_insert_of_adj G (insert s₁ (insert w₁ (insert b₀ Dbase)))
                    (connected_insert_of_adj G (insert w₁ (insert b₀ Dbase))
                      (connected_insert_of_adj G (insert b₀ Dbase)
                        (connected_insert_of_adj G Dbase hDb_conn b₀ a₀ ha₀Db ha₀b₀)
                        w₁ b₀ (mem_insert_self _ _) hwb0.symm)
                      s₁ w₁ (mem_insert_self _ _) (hw₁_S s₁ hs₁S))
                    s₂ w₁ (mem_insert_of_mem (mem_insert_self _ _)) (hw₁_S s₂ hs₂S)
                let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
                have hUncov_e : Uncov = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
                  have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
                  rcases hpart v with hvz | hvS | ⟨j', hvj'⟩
                  · rw [hvz] at hvnotD hvno
                    rcases hDb_dom z (mem_insert_self _ _) with hvD | ⟨d, hd, hdv⟩
                    · exact hvnotD (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hvD))))
                    · exact hvno d (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hd)))) hdv
                  · exact hvno w₁ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) (hw₁_S v hvS)
                  · by_cases hj'1 : j' = i₁
                    · rcases hDb_dom v (mem_insert_of_mem (hj'1 ▸ hvj')) with hvD | ⟨d, hd, hdv⟩
                      · exact hvnotD (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hvD))))
                      · exact hvno d (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hd)))) hdv
                    · have hvni1 : v ∉ fib i₁ := fun h =>
                        (Finset.disjoint_left.mp (hfib_disj (mem_univ j') (mem_univ i₁) hj'1)) hvj' h
                      rcases hdom_other v (fun h => by
                          obtain ⟨⟨hvz, hvS⟩, _⟩ := (mem_filter.mp hvj').2
                          rcases mem_insert.mp h with rfl | hS'; exact hvz rfl; exact hvS hS') hvni1 with hvw | hwv | ⟨s, hsS, hsv⟩
                      · exact hvnotD (hvw ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
                      · exact hvno w₁ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) hwv
                      · rw [hS_eq] at hsS; rcases mem_insert.mp hsS with hs1 | hs''
                        · rw [hs1] at hsv; exact hvno s₁ (mem_insert_of_mem (mem_insert_self _ _)) hsv
                        · rw [mem_singleton.mp hs''] at hsv; exact hvno s₂ (mem_insert_self _ _) hsv
                have habs := cds_absorption G hConn D ⟨v₀, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hv₀Db)))⟩ hD_conn
                have hUncov_0 : Uncov.card = 0 := by rw [hUncov_e, card_empty]
                have h12 : 12 ≤ Fintype.card V - D.card - Uncov.card := by dsimp only [D] at *; omega
                have h12r : (12 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h12
                push_cast at h12r; linarith
              · obtain ⟨s', hs'⟩ := card_pos.mp (by rw [card_erase_of_mem hs₀'S]; omega : 0 < (S.erase s₀').card)
                have hs'S : s' ∈ S := (mem_erase.mp hs').2
                let D := insert s' (insert w₁ (insert s₀' (insert b₀ Dbase)))
                have hD_card : D.card ≤ 6 := by
                  dsimp only [D]
                  have h1 := card_insert_le s' (insert w₁ (insert s₀' (insert b₀ Dbase)))
                  have h2 := card_insert_le w₁ (insert s₀' (insert b₀ Dbase))
                  have h3 := card_insert_le s₀' (insert b₀ Dbase); have h4 := card_insert_le b₀ Dbase; omega
                have hD_conn : (G.induce (D : Set V)).Connected :=
                  connected_insert_of_adj G (insert w₁ (insert s₀' (insert b₀ Dbase)))
                    (connected_insert_of_adj G (insert s₀' (insert b₀ Dbase))
                      (connected_insert_of_adj G (insert b₀ Dbase)
                        (connected_insert_of_adj G Dbase hDb_conn b₀ a₀ ha₀Db ha₀b₀)
                        s₀' b₀ (mem_insert_self _ _) hb₀s₀'.symm)
                      w₁ s₀' (mem_insert_self _ _) (hw₁_S s₀' hs₀'S).symm)
                    s' w₁ (mem_insert_self _ _) (hw₁_S s' hs'S)
                let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
                have hUncov_e : Uncov = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
                  have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
                  rcases hpart v with hvz | hvS | ⟨j', hvj'⟩
                  · rw [hvz] at hvnotD hvno
                    rcases hDb_dom z (mem_insert_self _ _) with hvD | ⟨d, hd, hdv⟩
                    · exact hvnotD (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hvD))))
                    · exact hvno d (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hd)))) hdv
                  · exact hvno w₁ (mem_insert_of_mem (mem_insert_self _ _)) (hw₁_S v hvS)
                  · by_cases hj'1 : j' = i₁
                    · rcases hDb_dom v (mem_insert_of_mem (hj'1 ▸ hvj')) with hvD | ⟨d, hd, hdv⟩
                      · exact hvnotD (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hvD))))
                      · exact hvno d (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hd)))) hdv
                    · have hvni1 : v ∉ fib i₁ := fun h =>
                        (Finset.disjoint_left.mp (hfib_disj (mem_univ j') (mem_univ i₁) hj'1)) hvj' h
                      rcases hdom_other v (fun h => by
                          obtain ⟨⟨hvz, hvS⟩, _⟩ := (mem_filter.mp hvj').2
                          rcases mem_insert.mp h with rfl | hS'; exact hvz rfl; exact hvS hS') hvni1 with hvw | hwv | ⟨s, hsS, hsv⟩
                      · exact hvnotD (hvw ▸ mem_insert_of_mem (mem_insert_self _ _))
                      · exact hvno w₁ (mem_insert_of_mem (mem_insert_self _ _)) hwv
                      · have heq : S = {s₀', s'} := (eq_of_subset_of_card_le (insert_subset hs₀'S (singleton_subset_iff.mpr hs'S))
                          (by rw [card_pair (mem_erase.mp hs').1.symm, show S.card = 2 from hk2])).symm
                        rw [heq] at hsS; rcases mem_insert.mp hsS with hs0 | hs''
                        · rw [hs0] at hsv; exact hvno s₀' (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) hsv
                        · rw [mem_singleton.mp hs''] at hsv; exact hvno s' (mem_insert_self _ _) hsv
                have habs := cds_absorption G hConn D ⟨v₀, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hv₀Db)))⟩ hD_conn
                have hUncov_0 : Uncov.card = 0 := by rw [hUncov_e, card_empty]
                have h12 : 12 ≤ Fintype.card V - D.card - Uncov.card := by dsimp only [D] at *; omega
                have h12r : (12 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h12
                push_cast at h12r; linarith
    · push Not at hex_w1
      have hsm_e : small = ∅ := by
        by_contra hsm_ne; obtain ⟨i_sm, hi_sm⟩ := nonempty_iff_ne_empty.mpr hsm_ne
        obtain ⟨w₁, hw₁⟩ := card_pos.mp (by rw [(mem_filter.mp hi_sm).2]; omega : 0 < (fib i_sm).card)
        obtain ⟨s, hsS, hns⟩ := hex_w1 w₁ (fun h => by
          obtain ⟨⟨hwz, hwS⟩, _⟩ := (mem_filter.mp hw₁).2
          rcases mem_insert.mp h with rfl | hS; exact hwz rfl; exact hwS hS)
        exact hns (hfib_full_S i_sm w₁ hw₁ (Or.inl (mem_filter.mp hi_sm).2) s hsS)
      have hge15 : 15 ≤ ∑ i : Fin (k + 1), (fib i).card := by
        calc 15 = ∑ _i : Fin (k + 1), 5 := by rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin, hk2]
          _ ≤ _ := sum_le_sum fun i _ => by
              have hne : (fib i).card ≠ m := fun h => by
                have : i ∈ small := mem_filter.mpr ⟨mem_univ i, h⟩; rw [hsm_e] at this; exact notMem_empty i this
              have := hfib_lb i; omega
      have hge_5 : ∀ i : Fin (k + 1), 5 ≤ (fib i).card := fun i => by
        have hne : (fib i).card ≠ m := fun h => by
          have : i ∈ small := mem_filter.mpr ⟨mem_univ i, h⟩; rw [hsm_e] at this; exact notMem_empty i this
        have := hfib_lb i; omega
      have hex_5_nz : ¬ (∃ i : Fin (k + 1), (fib i).card = 5 ∧ ((fib i) \ G.neighborFinset z).Nonempty) := by
        rintro ⟨i, hfi5, w₁, hw₁⟩
        have hw₁i := (mem_sdiff.mp hw₁).1
        have hnz : ¬ G.Adj z w₁ := fun h => (mem_sdiff.mp hw₁).2 ((G.mem_neighborFinset z w₁).mpr h)
        obtain ⟨s, hsS, hns⟩ := hex_w1 w₁ (fun h => by
          obtain ⟨⟨hwz, hwS⟩, _⟩ := (mem_filter.mp hw₁i).2
          rcases mem_insert.mp h with rfl | hS; exact hwz rfl; exact hwS hS)
        exact hns (hfib_full_S i w₁ hw₁i (Or.inr ⟨by rw [hm4]; exact hfi5, hnz⟩) s hsS)
      have hfi0_5 : (fib i₀).card = 5 := by have := hge_5 i₀; omega
      have hfi0_sub_z : fib i₀ ⊆ G.neighborFinset z := fun w hw => by
        by_contra hnz
        exact hex_5_nz ⟨i₀, hfi0_5, w, mem_sdiff.mpr ⟨hw, hnz⟩⟩
      have hNz_eq : G.neighborFinset z = fib i₀ := eq_of_subset_of_card_le hfi0_sub_z
        (by rw [G.card_neighborFinset_eq_degree]; omega) |>.symm
      have hoth_nz : ∀ i : Fin (k + 1), i ≠ i₀ → ∀ w ∈ fib i, ¬ G.Adj z w := fun i hi0 w hw hadj => by
        have : w ∈ fib i₀ := hNz_eq ▸ (G.mem_neighborFinset z w).mpr hadj
        exact (Finset.disjoint_left.mp (hfib_disj (mem_univ i) (mem_univ i₀) hi0)) hw this
      have hoth_ge6 : ∀ j : Fin (k + 1), j ≠ i₀ → 6 ≤ (fib j).card := fun j hj0 => by
        obtain ⟨u, hu⟩ := card_pos.mp (by have := hge_5 j; omega : 0 < (fib j).card)
        obtain ⟨⟨huz, huS⟩, hfu⟩ := (mem_filter.mp hu).2
        have hS_le1 : (G.neighborFinset u ∩ S).card ≤ 1 := by
          by_contra hge2
          have hS2 : S.card = 2 := hk2
          have hsubS : G.neighborFinset u ∩ S = S := eq_of_subset_of_card_le inter_subset_right (by omega)
          obtain ⟨s, hs, hns⟩ := hex_w1 u (fun h => by rcases mem_insert.mp h with rfl | hS'; exact huz rfl; exact huS hS')
          exact hns ((G.mem_neighborFinset u s).mp (mem_inter.mp (hsubS ▸ hs)).1)
        have hsub : G.neighborFinset u ⊆ ((fib j).erase u) ∪ (G.neighborFinset u ∩ S) := fun x hx => by
          have hux := (G.mem_neighborFinset u x).mp hx
          by_cases hxz : x = z; exact absurd (hxz ▸ hux).symm (hoth_nz j hj0 u hu)
          by_cases hxS : x ∈ S; exact mem_union_right _ (mem_inter.mpr ⟨hx, hxS⟩)
          exact mem_union_left _ (mem_erase.mpr ⟨hux.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
            (hno ⟨u, huz, huS⟩ ⟨x, hxz, hxS⟩ hux).symm.trans hfu⟩⟩)
        have hdeg := hrest u huz; rw [← G.card_neighborFinset_eq_degree] at hdeg
        have hc := (card_le_card hsub).trans (card_union_le _ _)
        rw [card_erase_of_mem hu] at hc; omega
      have hoth_6 : ∀ i : Fin (k + 1), i ≠ i₀ → (fib i).card = 6 := fun i hi0 => by
        have hsp := add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i₀)
        have hsp2 := add_sum_erase (Finset.univ.erase i₀) (fun t => (fib t).card) (mem_erase.mpr ⟨hi0, mem_univ i⟩)
        obtain ⟨j2, hj2⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hi0, mem_univ i⟩), card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin, hk2]; omega :
          0 < ((Finset.univ.erase i₀).erase i).card)
        have hc1 : ((Finset.univ.erase i₀).erase i).card = 1 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hi0, mem_univ i⟩), card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin, hk2]
        have hsg := eq_of_subset_of_card_le (singleton_subset_iff.mpr hj2) (by rw [card_singleton]; omega)
        rw [← hsg, sum_singleton] at hsp2
        have hj2_ne : j2 ≠ i₀ := (mem_erase.mp (mem_erase.mp hj2).2).1
        have h1 := hoth_ge6 j2 hj2_ne; have h2 := hoth_ge6 i hi0; omega
      have hΔ8 : Δ = 8 := by
        have hsp := add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i₀)
        have hsum_er : ∑ j ∈ Finset.univ.erase i₀, (fib j).card = 12 := by
          calc _ = ∑ _j ∈ Finset.univ.erase i₀, 6 := sum_congr rfl fun j hj => hoth_6 j (mem_erase.mp hj).1
            _ = 12 := by rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin, hk2]
        omega
      have hz_nS : ∀ s ∈ S, ¬ G.Adj z s := fun s hs hadj => by
        have : s ∈ fib i₀ := hNz_eq ▸ (G.mem_neighborFinset z s).mpr hadj
        exact (mem_filter.mp this).2.1.2 hs
      obtain ⟨s₁, hs₁S⟩ := card_pos.mp (by omega : 0 < S.card)
      obtain ⟨s₂, hs₂⟩ := card_pos.mp (by rw [card_erase_of_mem hs₁S]; omega : 0 < (S.erase s₁).card)
      have hs₂S : s₂ ∈ S := (mem_erase.mp hs₂).2
      have hS_eq : S = {s₁, s₂} := (eq_of_subset_of_card_le (insert_subset hs₁S (singleton_subset_iff.mpr hs₂S))
        (by rw [card_pair (mem_erase.mp hs₂).1.symm, show S.card = 2 from hk2])).symm
      by_cases hex_v : ∃ v : V, v ∉ insert z S ∧ G.Adj v s₁ ∧ G.Adj v s₂
      · obtain ⟨v, hv_n, hvs1, hvs2⟩ := hex_v
        let D : Finset V := {s₁, v, s₂}
        have hD_card : D.card ≤ 3 := by
          dsimp only [D]; have h1 := card_insert_le s₁ ({v, s₂} : Finset V); have h2 := card_insert_le v ({s₂} : Finset V); rw [card_singleton] at h2; omega
        have hD_conn : (G.induce (D : Set V)).Connected :=
          isConnectedSet_to_induce_s6 G (by
            have heq : insert s₂ ({s₁, v} : Finset V) = D := by ext t; simp only [D, mem_insert, mem_singleton, or_comm, or_left_comm]
            exact (congrArg (IsConnectedSet G) heq).mp (isConnectedSet_insert_of_adj G (isConnectedSet_pair_s6 G hvs1.symm)
              (mem_insert_of_mem (mem_singleton_self v)) hvs2.symm))
        let Uncov := (Finset.univ \ D).filter (fun x => ∀ d ∈ D, ¬ G.Adj d x)
        have hUncov_sub : Uncov ⊆ insert z (fib i₀) := fun x hx => by
          have hxnotD := (mem_sdiff.mp (mem_filter.mp hx).1).2; have hxno := (mem_filter.mp hx).2
          rcases hpart x with rfl | hxS | ⟨j, hxj⟩
          · exact mem_insert_self _ _
          · exfalso; rw [hS_eq] at hxS; rcases mem_insert.mp hxS with rfl | hx'
            · exact hxnotD (by simp [D])
            · rw [mem_singleton.mp hx'] at hxnotD; exact hxnotD (by simp [D])
          · by_cases hj0 : j = i₀; exact mem_insert_of_mem (hj0 ▸ hxj)
            exfalso
            obtain ⟨s, hsS, hsv⟩ := hfib_hit_S_nz j (hoth_6 j hj0) x hxj (hoth_nz j hj0 x hxj)
            rw [hS_eq] at hsS; rcases mem_insert.mp hsS with hs1 | hs'
            · rw [hs1] at hsv; exact hxno s₁ (by simp [D]) hsv
            · rw [mem_singleton.mp hs'] at hsv; exact hxno s₂ (by simp [D]) hsv
        have hUncov_le : Uncov.card ≤ 5 := by
          -- wait: z AND fib_i0 is 6 vertices! If x in fib_i0, x hits >= 1 of S unless deg(x)>=6 inside fib_i0 \ {x} + {z} = 5 < 6!
          -- So EVERY x in fib_i0 ALSO hits >= 1 of S!! Thus Uncov subset {z} (<= 1)!!
          have hsub1 : Uncov ⊆ {z} := fun x hx => by
            rcases mem_insert.mp (hUncov_sub hx) with rfl | hfi
            · exact mem_singleton_self _
            · exfalso
              obtain ⟨s, hsS, hsv⟩ := hfib_hit_S i₀ (by omega) x hfi
              have hxno := (mem_filter.mp hx).2
              rw [hS_eq] at hsS; rcases mem_insert.mp hsS with hs1 | hs'
              · rw [hs1] at hsv; exact hxno s₁ (by simp [D]) hsv
              · rw [mem_singleton.mp hs'] at hsv; exact hxno s₂ (by simp [D]) hsv
          exact (card_le_card hsub1).trans (by rw [card_singleton]; decide)
        have habs := cds_absorption G hConn D ⟨v, by simp [D]⟩ hD_conn
        have h12 : 12 ≤ Fintype.card V - D.card - Uncov.card := by omega
        have h12r : (12 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h12
        push_cast at h12r; linarith
      · push Not at hex_v
        have hno_both : ∀ j : Fin (k + 1), ∀ v ∈ fib j, ¬ (G.Adj v s₁ ∧ G.Adj v s₂) := fun j v hv hadj =>
          hex_v v (fun h => by
            obtain ⟨⟨hvz, hvS⟩, _⟩ := (mem_filter.mp hv).2
            rcases mem_insert.mp h with rfl | hS; exact hvz rfl; exact hvS hS) hadj.1 hadj.2
        have hfi0_hit : ∀ v ∈ fib i₀, G.Adj v s₁ ∨ G.Adj v s₂ := fun v hv => by
          obtain ⟨s, hsS, hsv⟩ := hfib_hit_S i₀ (by omega) v hv
          rw [hS_eq] at hsS; rcases mem_insert.mp hsS with hs1 | hs'
          · rw [hs1] at hsv; exact Or.inl hsv.symm
          · rw [mem_singleton.mp hs'] at hsv; exact Or.inr hsv.symm
        have hoth_hit : ∀ j : Fin (k + 1), j ≠ i₀ → ∀ v ∈ fib j, G.Adj v s₁ ∨ G.Adj v s₂ := fun j hj0 v hv => by
          obtain ⟨s, hsS, hsv⟩ := hfib_hit_S_nz j (hoth_6 j hj0) v hv (hoth_nz j hj0 v hv)
          rw [hS_eq] at hsS; rcases mem_insert.mp hsS with hs1 | hs'
          · rw [hs1] at hsv; exact Or.inl hsv.symm
          · rw [mem_singleton.mp hs'] at hsv; exact Or.inr hsv.symm
        by_cases hfi0_both : (∃ w₁ ∈ fib i₀, G.Adj w₁ s₁) ∧ (∃ w₂ ∈ fib i₀, G.Adj w₂ s₂)
        · obtain ⟨⟨w₁, hw₁, hw₁s1⟩, ⟨w₂, hw₂, hw₂s2⟩⟩ := hfi0_both
          let D : Finset V := {s₁, w₁, z, w₂, s₂}
          have hD_card : D.card ≤ 5 := by
            dsimp only [D]
            have h1 := card_insert_le s₁ ({w₁, z, w₂, s₂} : Finset V); have h2 := card_insert_le w₁ ({z, w₂, s₂} : Finset V)
            have h3 := card_insert_le z ({w₂, s₂} : Finset V); have h4 := card_insert_le w₂ ({s₂} : Finset V); rw [card_singleton] at h4; omega
          have hw₁z : G.Adj z w₁ := (G.mem_neighborFinset z w₁).mp (hNz_eq ▸ hw₁)
          have hw₂z : G.Adj z w₂ := (G.mem_neighborFinset z w₂).mp (hNz_eq ▸ hw₂)
          have hD_conn : (G.induce (D : Set V)).Connected := by
            have h1 : (G.induce (({z, w₁, w₂} : Finset V) : Set V)).Connected :=
              connected_insert_star G z {w₁, w₂} fun t ht => by
                rcases mem_insert.mp ht with rfl | ht'; exact hw₁z; rw [mem_singleton.mp ht']; exact hw₂z
            have h2 := connected_insert_of_adj G ({z, w₁, w₂} : Finset V) h1 s₁ w₁ (by simp) hw₁s1
            have h3 := connected_insert_of_adj G (insert s₁ ({z, w₁, w₂} : Finset V)) h2 s₂ w₂ (by simp) hw₂s2
            have heq : insert s₂ (insert s₁ ({z, w₁, w₂} : Finset V)) = D := by
              ext t; simp only [D, mem_insert, mem_singleton, or_comm, or_left_comm]
            exact (congrArg (fun X : Finset V => (G.induce (X : Set V)).Connected) heq).mp h3
          let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
          have hUncov_e : Uncov = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
            have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
            rcases hpart v with rfl | hvS | ⟨j, hvj⟩
            · exact hvnotD (by simp [D])
            · rw [hS_eq] at hvS; rcases mem_insert.mp hvS with rfl | hv'
              · exact hvnotD (by simp [D])
              · rw [mem_singleton.mp hv'] at hvnotD; exact hvnotD (by simp [D])
            · by_cases hj0 : j = i₀
              · rcases hfi0_hit v (hj0 ▸ hvj) with h1 | h2
                · exact hvno s₁ (by simp [D]) h1.symm
                · exact hvno s₂ (by simp [D]) h2.symm
              · rcases hoth_hit j hj0 v hvj with h1 | h2
                · exact hvno s₁ (by simp [D]) h1.symm
                · exact hvno s₂ (by simp [D]) h2.symm
          have habs := cds_absorption G hConn D ⟨z, by simp [D]⟩ hD_conn
          have hUncov_0 : Uncov.card = 0 := by rw [hUncov_e, card_empty]
          have h12 : 12 ≤ Fintype.card V - D.card - Uncov.card := by omega
          have h12r : (12 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h12
          push_cast at h12r; linarith
        · by_cases hs12 : G.Adj s₁ s₂
          · obtain ⟨w₀, hw₀⟩ := card_pos.mp (by omega : 0 < (fib i₀).card)
            have hw₀z : G.Adj z w₀ := (G.mem_neighborFinset z w₀).mp (hNz_eq ▸ hw₀)
            rcases hfi0_hit w₀ hw₀ with hw₀s1 | hw₀s2
            · let D : Finset V := {z, w₀, s₁, s₂}
              have hD_card : D.card ≤ 4 := by
                dsimp only [D]
                have h1 := card_insert_le z ({w₀, s₁, s₂} : Finset V); have h2 := card_insert_le w₀ ({s₁, s₂} : Finset V)
                have h3 := card_insert_le s₁ ({s₂} : Finset V); rw [card_singleton] at h3; omega
              have hD_conn : (G.induce (D : Set V)).Connected := by
                have h1 := isConnectedSet_pair_s6 G hw₀z
                have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self _)) hw₀s1.symm
                have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self _ _) hs12.symm
                have heq : insert s₂ (insert s₁ ({z, w₀} : Finset V)) = D := by
                  ext t; simp only [D, mem_insert, mem_singleton, or_comm, or_left_comm]
                exact isConnectedSet_to_induce_s6 G ((congrArg (IsConnectedSet G) heq).mp h3)
              let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
              have hUncov_e : Uncov = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
                have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
                rcases hpart v with rfl | hvS | ⟨j, hvj⟩
                · exact hvnotD (by simp [D])
                · rw [hS_eq] at hvS; rcases mem_insert.mp hvS with rfl | hv'
                  · exact hvnotD (by simp [D])
                  · rw [mem_singleton.mp hv'] at hvnotD; exact hvnotD (by simp [D])
                · by_cases hj0 : j = i₀
                  · rcases hfi0_hit v (hj0 ▸ hvj) with h1 | h2
                    · exact hvno s₁ (by simp [D]) h1.symm
                    · exact hvno s₂ (by simp [D]) h2.symm
                  · rcases hoth_hit j hj0 v hvj with h1 | h2
                    · exact hvno s₁ (by simp [D]) h1.symm
                    · exact hvno s₂ (by simp [D]) h2.symm
              have habs := cds_absorption G hConn D ⟨z, by simp [D]⟩ hD_conn
              have hUncov_0 : Uncov.card = 0 := by rw [hUncov_e, card_empty]
              have h12 : 12 ≤ Fintype.card V - D.card - Uncov.card := by dsimp only [D] at *; omega
              have h12r : (12 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h12
              push_cast at h12r; linarith
            · let D : Finset V := {z, w₀, s₂, s₁}
              have hD_card : D.card ≤ 4 := by
                dsimp only [D]
                have h1 := card_insert_le z ({w₀, s₂, s₁} : Finset V); have h2 := card_insert_le w₀ ({s₂, s₁} : Finset V)
                have h3 := card_insert_le s₂ ({s₁} : Finset V); rw [card_singleton] at h3; omega
              have hD_conn : (G.induce (D : Set V)).Connected := by
                have h1 := isConnectedSet_pair_s6 G hw₀z
                have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self _)) hw₀s2.symm
                have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self _ _) hs12
                have heq : insert s₁ (insert s₂ ({z, w₀} : Finset V)) = D := by
                  ext t; simp only [D, mem_insert, mem_singleton, or_comm, or_left_comm]
                exact isConnectedSet_to_induce_s6 G ((congrArg (IsConnectedSet G) heq).mp h3)
              let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
              have hUncov_e : Uncov = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
                have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
                rcases hpart v with rfl | hvS | ⟨j, hvj⟩
                · exact hvnotD (by simp [D])
                · rw [hS_eq] at hvS; rcases mem_insert.mp hvS with rfl | hv'
                  · exact hvnotD (by simp [D])
                  · rw [mem_singleton.mp hv'] at hvnotD; exact hvnotD (by simp [D])
                · by_cases hj0 : j = i₀
                  · rcases hfi0_hit v (hj0 ▸ hvj) with h1 | h2
                    · exact hvno s₁ (by simp [D]) h1.symm
                    · exact hvno s₂ (by simp [D]) h2.symm
                  · rcases hoth_hit j hj0 v hvj with h1 | h2
                    · exact hvno s₁ (by simp [D]) h1.symm
                    · exact hvno s₂ (by simp [D]) h2.symm
              have habs := cds_absorption G hConn D ⟨z, by simp [D]⟩ hD_conn
              have hUncov_0 : Uncov.card = 0 := by rw [hUncov_e, card_empty]
              have h12 : 12 ≤ Fintype.card V - D.card - Uncov.card := by dsimp only [D] at *; omega
              have h12r : (12 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h12
              push_cast at h12r; linarith
          · have hS_other : ∀ {u x y : V}, u ∈ S → x ∈ S → y ∈ S → x ≠ y → u = x ∨ u = y := by
              intro u x y huS hxS hyS hxy
              have heq : S = {x, y} := (eq_of_subset_of_card_le (insert_subset hxS (singleton_subset_iff.mpr hyS))
                (by rw [card_pair hxy, show S.card = 2 from hk2])).symm
              rw [heq] at huS; rcases mem_insert.mp huS with rfl | hu2
              · exact Or.inl rfl
              · exact Or.inr (mem_singleton.mp hu2)
            have hbridge : ∀ (sx sy : V), sx ∈ S → sy ∈ S → sx ≠ sy →
                (∀ w ∈ fib i₀, G.Adj w sx) →
                (∀ v : V, v ≠ z → v ∉ S → v ∉ fib i₀ → G.Adj v sx ∨ G.Adj v sy) →
                (∀ v : V, v ∉ insert z S → ¬ (G.Adj v sx ∧ G.Adj v sy)) →
                ¬ G.Adj sx sy → False := by
              intro sx sy hsxS hsyS hsxy hfi0_sx hoth_s hnob hnsxy
              have hfib_both_hit : ∀ j : Fin (k + 1), j ≠ i₀ →
                  (∃ vx ∈ fib j, G.Adj vx sx) → (∃ vy ∈ fib j, G.Adj vy sy) → False := by
                intro j hj0 ⟨vx, hvxj, hvxsx⟩ ⟨vy, hvyj, hvysy⟩
                have hvy_all : ∀ t ∈ fib j, t = vy ∨ G.Adj vy t := fun t ht => by
                  by_cases htv : t = vy; exact Or.inl htv
                  obtain ⟨⟨hvz, hvS⟩, hfv⟩ := (mem_filter.mp hvyj).2
                  have hsub : G.neighborFinset vy ⊆ insert sy ((fib j).erase vy) := fun u hu => by
                    have hvu := (G.mem_neighborFinset vy u).mp hu
                    by_cases huz : u = z; exact absurd (huz ▸ hvu).symm (hoth_nz j hj0 vy hvyj)
                    by_cases huS : u ∈ S
                    · have : u = sy := by
                        by_contra husy
                        have husx : u = sx := (hS_other huS hsxS hsyS hsxy).resolve_right husy
                        exact hnob vy (fun h => by rcases mem_insert.mp h with rfl | hS'; exact hvz rfl; exact hvS hS')
                          ⟨husx ▸ hvu, hvysy⟩
                      exact this ▸ mem_insert_self _ _
                    exact mem_insert_of_mem (mem_erase.mpr ⟨hvu.ne.symm, mem_filter.mpr ⟨mem_univ u, ⟨huz, huS⟩,
                      (hno ⟨vy, hvz, hvS⟩ ⟨u, huz, huS⟩ hvu).symm.trans hfv⟩⟩)
                  have hdeg := hrest vy hvz; rw [← G.card_neighborFinset_eq_degree] at hdeg
                  have heq : G.neighborFinset vy = insert sy ((fib j).erase vy) := eq_of_subset_of_card_le hsub
                    (by rw [card_insert_of_notMem (fun h => (mem_filter.mp (mem_of_mem_erase h)).2.1.2 hsyS),
                      card_erase_of_mem hvyj, hoth_6 j hj0]; omega)
                  exact Or.inr ((G.mem_neighborFinset vy t).mp (heq ▸ mem_insert_of_mem (mem_erase.mpr ⟨htv, ht⟩)))
                rcases hvy_all vx hvxj with rfl | hvyvx
                · exact hnob vx (fun h => by
                    obtain ⟨⟨hvz, hvS⟩, _⟩ := (mem_filter.mp hvyj).2
                    rcases mem_insert.mp h with rfl | hS'; exact hvz rfl; exact hvS hS') ⟨hvxsx, hvysy⟩
                · let D : Finset V := {sx, vx, vy, sy}
                  have hD_card : D.card ≤ 4 := by
                    dsimp only [D]
                    have h1 := card_insert_le sx ({vx, vy, sy} : Finset V); have h2 := card_insert_le vx ({vy, sy} : Finset V)
                    have h3 := card_insert_le vy ({sy} : Finset V); rw [card_singleton] at h3; omega
                  have hD_conn : (G.induce (D : Set V)).Connected := by
                    have h1 := isConnectedSet_pair_s6 G hvyvx
                    have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self _)) hvxsx.symm
                    have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_of_mem (mem_insert_self _ _)) hvysy.symm
                    have heq : insert sy (insert sx ({vy, vx} : Finset V)) = D := by
                      ext t; simp only [D, mem_insert, mem_singleton, or_comm, or_left_comm]
                    exact isConnectedSet_to_induce_s6 G ((congrArg (IsConnectedSet G) heq).mp h3)
                  let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
                  have hUncov_sub : Uncov ⊆ {z} := fun v hv => by
                    have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
                    rcases hpart v with rfl | hvS | ⟨j', hvj'⟩
                    · exact mem_singleton_self _
                    · exfalso; rw [hS_eq] at hvS
                      have : v = sx ∨ v = sy := hS_other (hS_eq ▸ hvS) hsxS hsyS hsxy
                      rcases this with rfl | rfl <;> exact hvnotD (by simp [D])
                    · exfalso
                      by_cases hj'0 : j' = i₀
                      · exact hvno sx (by simp [D]) (hfi0_sx v (hj'0 ▸ hvj')).symm
                      · rcases hoth_s v (fun h => (mem_filter.mp hvj').2.1.1 h) (fun h => (mem_filter.mp hvj').2.1.2 h)
                          (fun h => hj'0 (by
                            by_contra hne; exact (Finset.disjoint_left.mp (hfib_disj (mem_univ j') (mem_univ i₀) hne)) hvj' h)) with h1 | h2
                        · exact hvno sx (by simp [D]) h1.symm
                        · exact hvno sy (by simp [D]) h2.symm
                  have hUncov_le : Uncov.card ≤ 1 := (card_le_card hUncov_sub).trans (by rw [card_singleton])
                  have habs := cds_absorption G hConn D ⟨sx, by simp [D]⟩ hD_conn
                  have h12 : 12 ≤ Fintype.card V - D.card - Uncov.card := by dsimp only [D] at *; omega
                  have h12r : (12 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h12
                  push_cast at h12r; linarith
              obtain ⟨vy, hvy⟩ := card_pos.mp (by have := hrest sy (fun h => hzS (h ▸ hsyS)); rw [← G.card_neighborFinset_eq_degree] at this; omega : 0 < (G.neighborFinset sy).card)
              have hsyvy : G.Adj sy vy := (G.mem_neighborFinset sy vy).mp hvy
              rcases hpart vy with rfl | hvyS | ⟨j₁, hvyj⟩
              · exact hz_nS sy hsyS hsyvy.symm
              · rw [hS_eq] at hvyS
                have hsx_or : sx = s₁ ∨ sx = s₂ := by rw [hS_eq] at hsxS; simp at hsxS; exact hsxS
                have hsy_or : sy = s₁ ∨ sy = s₂ := by rw [hS_eq] at hsyS; simp at hsyS; exact hsyS
                have hvy_or : vy = s₁ ∨ vy = s₂ := by simp at hvyS; exact hvyS
                rcases hvy_or with rfl | rfl <;> rcases hsy_or with rfl | rfl <;> rcases hsx_or with rfl | rfl
                all_goals first | exact absurd rfl hsxy | exact G.irrefl hsyvy | exact hnsxy hsyvy.symm | exact hnsxy hsyvy
              · by_cases hj10 : j₁ = i₀
                · exact (hnob vy (fun h => by
                    obtain ⟨⟨hvz, hvS⟩, _⟩ := (mem_filter.mp hvyj).2
                    rcases mem_insert.mp h with rfl | hS'; exact hvz rfl; exact hvS hS'))
                    ⟨hfi0_sx vy (hj10 ▸ hvyj), hsyvy.symm⟩
                · by_cases hex_x1 : ∃ vx ∈ fib j₁, G.Adj vx sx
                  · exact hfib_both_hit j₁ hj10 hex_x1 ⟨vy, hvyj, hsyvy.symm⟩
                  · push Not at hex_x1
                    have hK_conn : (G.induce ((insert sy (fib j₁) : Finset V) : Set V)).Connected := by
                      have hvy_all : ∀ t ∈ fib j₁, t = vy ∨ G.Adj vy t := fun t ht => by
                        by_cases htv : t = vy; exact Or.inl htv
                        obtain ⟨⟨hvz, hvS⟩, hfv⟩ := (mem_filter.mp hvyj).2
                        have hsub : G.neighborFinset vy ⊆ insert sy ((fib j₁).erase vy) := fun u hu => by
                          have hvu := (G.mem_neighborFinset vy u).mp hu
                          by_cases huz : u = z; exact absurd (huz ▸ hvu).symm (hoth_nz j₁ hj10 vy hvyj)
                          by_cases huS : u ∈ S
                          · have : u = sy := by
                              by_contra husy
                              have husx : u = sx := (hS_other huS hsxS hsyS hsxy).resolve_right husy
                              exact hex_x1 vy hvyj (husx ▸ hvu)
                            exact this ▸ mem_insert_self _ _
                          exact mem_insert_of_mem (mem_erase.mpr ⟨hvu.ne.symm, mem_filter.mpr ⟨mem_univ u, ⟨huz, huS⟩,
                            (hno ⟨vy, hvz, hvS⟩ ⟨u, huz, huS⟩ hvu).symm.trans hfv⟩⟩)
                        have hdeg := hrest vy hvz; rw [← G.card_neighborFinset_eq_degree] at hdeg
                        have heq : G.neighborFinset vy = insert sy ((fib j₁).erase vy) := eq_of_subset_of_card_le hsub
                          (by rw [card_insert_of_notMem (fun h => (mem_filter.mp (mem_of_mem_erase h)).2.1.2 hsyS),
                            card_erase_of_mem hvyj, hoth_6 j₁ hj10]; omega)
                        exact Or.inr ((G.mem_neighborFinset vy t).mp (heq ▸ mem_insert_of_mem (mem_erase.mpr ⟨htv, ht⟩)))
                      have hf1 : (G.induce (fib j₁ : Set V)).Connected := by
                        have h := connected_insert_star G vy ((fib j₁).erase vy) fun t ht =>
                          (hvy_all t (mem_erase.mp ht).2).resolve_left (mem_erase.mp ht).1
                        rwa [insert_erase hvyj] at h
                      exact connected_insert_of_adj G (fib j₁) hf1 sy vy hvyj hsyvy.symm
                    have hz_nK : z ∉ insert sy (fib j₁) := fun h => by
                      rcases mem_insert.mp h with h1 | h2; exact hzS (h1 ▸ hsyS); exact (mem_filter.mp h2).2.1.1 rfl
                    obtain ⟨a, haK, b, hbK, hab⟩ :=
                      exists_edge_leaving_k1 G hConn (insert sy (fib j₁)) ⟨sy, mem_insert_self _ _⟩ ⟨z, mem_sdiff.mpr ⟨mem_univ z, hz_nK⟩⟩
                    rcases mem_insert.mp haK with hasy | haj
                    · rcases hpart b with rfl | hbS | ⟨j₂, hbj⟩
                      · exact hz_nS sy hsyS (hasy ▸ hab).symm
                      · have : b = sx ∨ b = sy := hS_other hbS hsxS hsyS hsxy
                        rcases this with rfl | rfl; exact hnsxy (hasy ▸ hab).symm; exact G.irrefl (hasy ▸ hab)
                      · by_cases hj21 : j₂ = j₁; exact hbK (mem_insert_of_mem (hj21 ▸ hbj))
                        by_cases hj20 : j₂ = i₀
                        · exact hnob b (fun h => by
                            obtain ⟨⟨hbz, hbS⟩, _⟩ := (mem_filter.mp hbj).2
                            rcases mem_insert.mp h with rfl | hS'; exact hbz rfl; exact hbS hS') ⟨hfi0_sx b (hj20 ▸ hbj), (hasy ▸ hab).symm⟩
                        · by_cases hex_x2 : ∃ vx ∈ fib j₂, G.Adj vx sx
                          · exact hfib_both_hit j₂ hj20 hex_x2 ⟨b, hbj, (hasy ▸ hab).symm⟩
                          · push Not at hex_x2
                            have hN_sx : G.neighborFinset sx ⊆ fib i₀ := fun u hu => by
                              have hsu := (G.mem_neighborFinset sx u).mp hu
                              rcases hpart u with rfl | huS | ⟨j', huj'⟩
                              · exact absurd hsu.symm (hz_nS sx hsxS)
                              · have : u = sx ∨ u = sy := hS_other huS hsxS hsyS hsxy
                                rcases this with husx | husy
                                · rw [husx] at hsu; exact False.elim (G.irrefl hsu)
                                · rw [husy] at hsu; exact False.elim (hnsxy hsu)
                              · by_cases hj'0 : j' = i₀; exact hj'0 ▸ huj'
                                by_cases hj'1 : j' = j₁; exact absurd hsu.symm (hex_x1 u (hj'1 ▸ huj'))
                                by_cases hj'2 : j' = j₂; exact absurd hsu.symm (hex_x2 u (hj'2 ▸ huj'))
                                exfalso
                                have h3 : ({i₀, j₁, j₂} : Finset (Fin (k + 1))) = Finset.univ := eq_univ_of_card _ (by
                                  rw [card_insert_of_notMem, card_pair (fun h => hj21 h.symm)]
                                  · rw [Fintype.card_fin, hk2]
                                  · simp only [mem_insert, mem_singleton]; push Not; exact ⟨Ne.symm hj10, Ne.symm hj20⟩)
                                have hj'm : j' ∈ ({i₀, j₁, j₂} : Finset (Fin (k + 1))) := h3 ▸ mem_univ j'
                                rcases mem_insert.mp hj'm with h0 | h12
                                · exact hj'0 h0
                                · rcases mem_insert.mp h12 with h1 | h2
                                  · exact hj'1 h1
                                  · exact hj'2 (mem_singleton.mp h2)
                            have h1 := card_le_card hN_sx; rw [G.card_neighborFinset_eq_degree, hfi0_5] at h1
                            have := hrest sx (fun h => hzS (h ▸ hsxS)); omega
                    · rcases hpart b with rfl | hbS | ⟨j', hbj'⟩
                      · exact hoth_nz j₁ hj10 a haj hab.symm
                      · have : b = sx ∨ b = sy := hS_other hbS hsxS hsyS hsxy
                        rcases this with rfl | rfl; exact hex_x1 a haj hab; exact hbK (mem_insert_self _ _)
                      · by_cases hj'1 : j' = j₁; exact hbK (mem_insert_of_mem (hj'1 ▸ hbj'))
                        obtain ⟨⟨haz, haS⟩, hfa⟩ := (mem_filter.mp haj).2
                        obtain ⟨⟨hbz, hbS⟩, hfb⟩ := (mem_filter.mp hbj').2
                        exact hj'1 (by
                          by_contra hne; exact (Finset.disjoint_left.mp (hfib_disj (mem_univ j') (mem_univ j₁) hne)) hbj'
                            (mem_filter.mpr ⟨mem_univ b, ⟨hbz, hbS⟩, (hno ⟨a, haz, haS⟩ ⟨b, hbz, hbS⟩ hab).symm.trans hfa⟩))
            by_cases h1_all : ∀ w ∈ fib i₀, G.Adj w s₁
            · exact hbridge s₁ s₂ hs₁S hs₂S (mem_erase.mp hs₂).1.symm h1_all
                (fun v hvz hvS hvi0 => by
                  rcases hpart v with rfl | hvS' | ⟨j, hvj⟩
                  · exact absurd rfl hvz
                  · exact absurd hvS' hvS
                  · by_cases hj0 : j = i₀; exact absurd (hj0 ▸ hvj) hvi0
                    exact hoth_hit j hj0 v hvj)
                (fun v hv => by
                  rcases hpart v with rfl | hvS' | ⟨j, hvj⟩
                  · exact absurd (mem_insert_self _ _) hv
                  · exact absurd (mem_insert_of_mem hvS') hv
                  · exact hno_both j v hvj) hs12
            · push Not at h1_all
              obtain ⟨w₂, hw₂, hw₂ns1⟩ := h1_all
              have hw₂s2 : G.Adj w₂ s₂ := (hfi0_hit w₂ hw₂).resolve_left hw₂ns1
              have h2_all : ∀ w ∈ fib i₀, G.Adj w s₂ := fun w hw => by
                by_contra hns2
                have hws1 : G.Adj w s₁ := (hfi0_hit w hw).resolve_right hns2
                exact hfi0_both ⟨⟨w, hw, hws1⟩, ⟨w₂, hw₂, hw₂s2⟩⟩
              exact hbridge s₂ s₁ hs₂S hs₁S (mem_erase.mp hs₂).1 h2_all
                (fun v hvz hvS hvi0 => by
                  rcases hpart v with rfl | hvS' | ⟨j, hvj⟩
                  · exact absurd rfl hvz
                  · exact absurd hvS' hvS
                  · by_cases hj0 : j = i₀; exact absurd (hj0 ▸ hvj) hvi0
                    exact (hoth_hit j hj0 v hvj).symm)
                (fun v hv => by
                  rcases hpart v with rfl | hvS' | ⟨j, hvj⟩
                  · exact absurd (mem_insert_self _ _) hv
                  · exact absurd (mem_insert_of_mem hvS') hv
                  · intro h; exact hno_both j v hvj ⟨h.2, h.1⟩) (fun h => hs12 h.symm)
  · -- k = 3, m = 3
    have hm3 : m = 3 := by omega
    have hsum' : ∑ i : Fin (k + 1), (fib i).card = 8 + Δ := by omega
    have hsm1 : small.card ≤ 1 := by rw [hm3] at hsmall_mul; omega
    have hΔ78 : 7 ≤ Δ := by
      have hns := hnsm_ge; have hsm := hsm_sum; have hkc3 : k = 3 := hk3
      rw [hdiff, hm3] at hns; rw [hm3] at hsm; omega
    have hle5 : ∀ i : Fin (k + 1), (fib i).card ≤ 5 := fun i => by
      have hsp := add_sum_erase Finset.univ (fun j => (fib j).card) (mem_univ i)
      have hge11 : 11 ≤ ∑ j ∈ Finset.univ.erase i, (fib j).card := by
        by_cases hsm_e : small = ∅
        · calc 11 ≤ 3 * 4 := by omega
            _ = ∑ _j ∈ Finset.univ.erase i, 4 := by rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, hk3]
            _ ≤ _ := sum_le_sum fun j _ => by
                have hne : (fib j).card ≠ 3 := fun h => by
                  have : j ∈ small := mem_filter.mpr ⟨mem_univ j, by rw [hm3]; exact h⟩; rw [hsm_e] at this; exact notMem_empty j this
                have := hfib_lb j; omega
        · obtain ⟨j₀, hj₀⟩ := nonempty_iff_ne_empty.mpr hsm_e
          by_cases hii0 : i = j₀
          · calc 11 ≤ 3 * 4 := by omega
              _ = ∑ _j ∈ Finset.univ.erase i, 4 := by rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, hk3]
              _ ≤ _ := sum_le_sum fun j hj => by
                  have hne : (fib j).card ≠ 3 := fun h => by
                    have hj_sm : j ∈ small := mem_filter.mpr ⟨mem_univ j, by rw [hm3]; exact h⟩
                    have : j = j₀ := by by_contra hne'; have h2 := card_le_card (insert_subset hj₀ (singleton_subset_iff.mpr hj_sm)); rw [card_pair (Ne.symm hne')] at h2; omega
                    exact (mem_erase.mp hj).1 (this.trans hii0.symm)
                  have := hfib_lb j; omega
          · have hj0_er : j₀ ∈ Finset.univ.erase i := mem_erase.mpr ⟨Ne.symm hii0, mem_univ j₀⟩
            have hsp2 := add_sum_erase (Finset.univ.erase i) (fun j => (fib j).card) hj0_er
            have h8 : 8 ≤ ∑ j ∈ (Finset.univ.erase i).erase j₀, (fib j).card := by
              calc 8 = ∑ _j ∈ (Finset.univ.erase i).erase j₀, 4 := by
                    rw [sum_const, smul_eq_mul, card_erase_of_mem hj0_er, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, hk3]
                _ ≤ _ := sum_le_sum fun j hj => by
                    have hne : (fib j).card ≠ 3 := fun h => by
                      have hj_sm : j ∈ small := mem_filter.mpr ⟨mem_univ j, by rw [hm3]; exact h⟩
                      have : j = j₀ := by by_contra hne'; have h2 := card_le_card (insert_subset hj₀ (singleton_subset_iff.mpr hj_sm)); rw [card_pair (Ne.symm hne')] at h2; omega
                      exact (mem_erase.mp hj).1 this
                    have := hfib_lb j; omega
            have := (mem_filter.mp hj₀).2; omega
      omega
    by_cases hsm_ne : small.Nonempty
    · obtain ⟨i₀, hi₀⟩ := hsm_ne
      obtain ⟨w₁, hw₁⟩ := card_pos.mp (by have := (mem_filter.mp hi₀).2; omega : 0 < (fib i₀).card)
      exact hclose_all_S w₁ (hfib_full_S i₀ w₁ hw₁ (Or.inl (mem_filter.mp hi₀).2)) hle5
    · have hsm_e : small = ∅ := not_nonempty_iff_eq_empty.mp hsm_ne
      have hge16 : 16 ≤ ∑ i : Fin (k + 1), (fib i).card := by
        calc 16 = ∑ _i : Fin (k + 1), 4 := by rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin, hk3]
          _ ≤ _ := sum_le_sum fun i _ => by
              have hne : (fib i).card ≠ 3 := fun h => by
                have : i ∈ small := mem_filter.mpr ⟨mem_univ i, by rw [hm3]; exact h⟩; rw [hsm_e] at this; exact notMem_empty i this
              have := hfib_lb i; omega
      have hΔ8 : Δ = 8 := by omega
      have hsum16 : ∑ i : Fin (k + 1), (fib i).card = 16 := by omega
      have hfib_4 : ∀ i : Fin (k + 1), (fib i).card = 4 := fun i => by
        have hsp := add_sum_erase Finset.univ (fun j => (fib j).card) (mem_univ i)
        have hge12 : 12 ≤ ∑ j ∈ Finset.univ.erase i, (fib j).card := by
          calc 12 = ∑ _j ∈ Finset.univ.erase i, 4 := by rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, hk3]
            _ ≤ _ := sum_le_sum fun j _ => by
                have hne : (fib j).card ≠ 3 := fun h => by
                  have : j ∈ small := mem_filter.mpr ⟨mem_univ j, by rw [hm3]; exact h⟩; rw [hsm_e] at this; exact notMem_empty j this
                have := hfib_lb j; omega
        have hne3 : (fib i).card ≠ 3 := fun h => by
          have : i ∈ small := mem_filter.mpr ⟨mem_univ i, by rw [hm3]; exact h⟩; rw [hsm_e] at this; exact notMem_empty i this
        have := hfib_lb i; omega
      let Rall := Finset.univ.biUnion fib
      have hRall_card : Rall.card = 16 := by rw [card_biUnion (hfib_disj.subset (subset_univ _)), hsum16]
      obtain ⟨w₁, hw₁⟩ := card_pos.mp (by
        have h1 := card_le_card (inter_subset_right : Rall ∩ G.neighborFinset z ⊆ G.neighborFinset z)
        have h2 := card_sdiff_add_card_inter Rall (G.neighborFinset z)
        rw [G.card_neighborFinset_eq_degree] at h1; omega : 0 < (Rall \ G.neighborFinset z).card)
      obtain ⟨i₀, _, hw₁i⟩ := mem_biUnion.mp (mem_sdiff.mp hw₁).1
      have hnz : ¬ G.Adj z w₁ := fun h => (mem_sdiff.mp hw₁).2 ((G.mem_neighborFinset z w₁).mpr h)
      exact hclose_all_S w₁ (hfib_full_S i₀ w₁ hw₁i (Or.inr ⟨by rw [hm3]; exact hfib_4 i₀, hnz⟩)) hle5
  · -- k = 4, m = 2
    have hm2 : m = 2 := by omega
    have hsum' : ∑ i : Fin (k + 1), (fib i).card = 7 + Δ := by omega
    have hsm2 : small.card ≤ 2 := by rw [hm2] at hsmall_mul; omega
    have hΔ68 : 6 ≤ Δ := by
      have hns := hnsm_ge; have hsm := hsm_sum; have hkc4 : k = 4 := hk4
      rw [hdiff, hm2] at hns; rw [hm2] at hsm; omega
    have hle5_4 : ∀ i : Fin (k + 1), (fib i).card ≤ 5 := by
      intro i
      have hsp := add_sum_erase Finset.univ (fun j => (fib j).card) (mem_univ i)
      have hge10 : 10 ≤ ∑ j ∈ Finset.univ.erase i, (fib j).card := by
        have hsm_sub : small ∩ Finset.univ.erase i ⊆ small := inter_subset_left
        have hsm_er : (small ∩ Finset.univ.erase i).card ≤ 2 := (card_le_card hsm_sub).trans hsm2
        have hsp2 := sum_sdiff (inter_subset_right : small ∩ Finset.univ.erase i ⊆ Finset.univ.erase i) (f := fun j => (fib j).card)
        have h1 : ∑ j ∈ small ∩ Finset.univ.erase i, (fib j).card = (small ∩ Finset.univ.erase i).card * 2 := by
          calc _ = ∑ _j ∈ small ∩ Finset.univ.erase i, 2 := sum_congr rfl fun j hj => by rw [(mem_filter.mp (mem_inter.mp hj).1).2, hm2]
            _ = _ := by rw [sum_const, smul_eq_mul]
        have h2 : ((Finset.univ.erase i) \ (small ∩ Finset.univ.erase i)).card * 3 ≤
            ∑ j ∈ (Finset.univ.erase i) \ (small ∩ Finset.univ.erase i), (fib j).card := by
          calc _ = ∑ _j ∈ (Finset.univ.erase i) \ (small ∩ Finset.univ.erase i), 3 := by rw [sum_const, smul_eq_mul]
            _ ≤ _ := sum_le_sum fun j hj => by
                have hj_er := (mem_sdiff.mp hj).1
                have hne : (fib j).card ≠ 2 := fun h => (mem_sdiff.mp hj).2 (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ j, by rw [hm2]; exact h⟩, hj_er⟩)
                have := hfib_lb j; omega
        have h3 : ((Finset.univ.erase i) \ (small ∩ Finset.univ.erase i)).card = 4 - (small ∩ Finset.univ.erase i).card := by
          rw [card_sdiff_of_subset inter_subset_right, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
          have hkc4 : k = 4 := hk4; omega
        omega
      omega
    by_cases hsm_ne : small.Nonempty
    · obtain ⟨i₀, hi₀⟩ := hsm_ne
      obtain ⟨w₁, hw₁⟩ := card_pos.mp (by have := (mem_filter.mp hi₀).2; omega : 0 < (fib i₀).card)
      exact hclose_all_S w₁ (hfib_full_S i₀ w₁ hw₁ (Or.inl (mem_filter.mp hi₀).2)) hle5_4
    · have hsm_e : small = ∅ := not_nonempty_iff_eq_empty.mp hsm_ne
      have hge15 : 15 ≤ ∑ i : Fin (k + 1), (fib i).card := by
        calc 15 = ∑ _i : Fin (k + 1), 3 := by rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin, hk4]
          _ ≤ _ := sum_le_sum fun i _ => by
              have hne : (fib i).card ≠ 2 := fun h => by
                have : i ∈ small := mem_filter.mpr ⟨mem_univ i, by rw [hm2]; exact h⟩; rw [hsm_e] at this; exact notMem_empty i this
              have := hfib_lb i; omega
      have hΔ8 : Δ = 8 := by omega
      have hsum15 : ∑ i : Fin (k + 1), (fib i).card = 15 := by omega
      have hfib_3 : ∀ i : Fin (k + 1), (fib i).card = 3 := fun i => by
        have hsp := add_sum_erase Finset.univ (fun j => (fib j).card) (mem_univ i)
        have hge12 : 12 ≤ ∑ j ∈ Finset.univ.erase i, (fib j).card := by
          calc 12 = ∑ _j ∈ Finset.univ.erase i, 3 := by rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, hk4]
            _ ≤ _ := sum_le_sum fun j _ => by
                have hne : (fib j).card ≠ 2 := fun h => by
                  have : j ∈ small := mem_filter.mpr ⟨mem_univ j, by rw [hm2]; exact h⟩; rw [hsm_e] at this; exact notMem_empty j this
                have := hfib_lb j; omega
        have hne2 : (fib i).card ≠ 2 := fun h => by
          have : i ∈ small := mem_filter.mpr ⟨mem_univ i, by rw [hm2]; exact h⟩; rw [hsm_e] at this; exact notMem_empty i this
        have := hfib_lb i; omega
      let Rall := Finset.univ.biUnion fib
      have hRall_card : Rall.card = 15 := by rw [card_biUnion (hfib_disj.subset (subset_univ _)), hsum15]
      obtain ⟨w₁, hw₁⟩ := card_pos.mp (by
        have h1 := card_le_card (inter_subset_right : Rall ∩ G.neighborFinset z ⊆ G.neighborFinset z)
        have h2 := card_sdiff_add_card_inter Rall (G.neighborFinset z)
        rw [G.card_neighborFinset_eq_degree] at h1; omega : 0 < (Rall \ G.neighborFinset z).card)
      obtain ⟨i₀, _, hw₁i⟩ := mem_biUnion.mp (mem_sdiff.mp hw₁).1
      have hnz : ¬ G.Adj z w₁ := fun h => (mem_sdiff.mp hw₁).2 ((G.mem_neighborFinset z w₁).mpr h)
      exact hclose_all_S w₁ (hfib_full_S i₀ w₁ hw₁i (Or.inr ⟨by rw [hm2]; exact hfib_3 i₀, hnz⟩)) hle5_4


#print axioms WOWII190.delZ_k_mid_s6_17to20

end WOWII190
