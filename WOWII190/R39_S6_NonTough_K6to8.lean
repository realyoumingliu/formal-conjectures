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

/-! ### Section 4: `k ≥ 6` (`S.card = 5 + a`, `1 ≤ a`) Closure -/

private lemma delZ_k_ge_s_a2_noU1 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {Δ : ℕ} (hΔ8_le : Δ ≤ 8)
    (hn : Fintype.card V = 12 + Δ) (hrest : ∀ v : V, v ≠ z → 6 ≤ G.degree v)
    (hdz : G.degree z < 6) (hLs : Ls G < 12)
    (S W1 R : Finset V) (hzW1 : z ∉ W1) (hzR : z ∉ R) (hdisj_W1R : Disjoint W1 R)
    (hpart : ∀ v : V, v = z ∨ v ∈ S ∨ v ∈ W1 ∨ v ∈ R)
    (hScard : S.card = 5 + 2) (hW1_miss_S : ∀ w ∈ W1, (S \ G.neighborFinset w).card ≤ 2)
    (x₀ : V) (hx₀W1 : x₀ ∈ W1) (hx₀S : x₀ ∉ S)
    (hA_card : 6 ≤ (G.neighborFinset x₀ ∩ S).card)
    (r₀ : V) (hr₀R : r₀ ∈ R) (hr₀z : r₀ ≠ z) (hR_card : R.card = Δ - 3)
    (hr₀_sub : G.neighborFinset r₀ ⊆ (R.erase r₀) ∪ insert z (G.neighborFinset r₀ ∩ S))
    (hex_u1 : ∀ u₁ ∈ G.neighborFinset x₀ ∩ S, ¬ G.Adj r₀ u₁) : False := by
  classical
  let A := G.neighborFinset x₀ ∩ S
  change 6 ≤ A.card at hA_card
  let M := S \ A
  have hM_card : M.card ≤ 2 - 1 := by
    have h1 : M.card = S.card - A.card := by dsimp only [M]; rw [card_sdiff, inter_eq_left.mpr inter_subset_right]
    have h2 : A.card ≤ S.card := card_le_card inter_subset_right
    omega
  have hdeg_r₀ : 6 ≤ (G.neighborFinset r₀).card := by rw [G.card_neighborFinset_eq_degree]; exact hrest r₀ hr₀z
  have hmiss_Rz : ((insert z R) \ insert r₀ (G.neighborFinset r₀)).card ≤ Δ - 7 := by
    have h2 : G.neighborFinset r₀ ⊆ (G.neighborFinset r₀ ∩ insert z (R.erase r₀)) ∪ (G.neighborFinset r₀ ∩ S) := fun t ht => by
      rcases mem_union.mp (hr₀_sub ht) with hR' | hzS'
      · exact mem_union_left _ (mem_inter.mpr ⟨ht, mem_insert_of_mem hR'⟩)
      · rcases mem_insert.mp hzS' with rfl | htS'
        · exact mem_union_left _ (mem_inter.mpr ⟨ht, mem_insert_self _ _⟩)
        · exact mem_union_right _ htS'
    have hc2 := (card_le_card h2).trans (card_union_le _ _)
    have heq_s : (insert z R) \ insert r₀ (G.neighborFinset r₀) = (insert z (R.erase r₀)) \ G.neighborFinset r₀ := by
      ext t; simp only [mem_sdiff, mem_insert, mem_erase, G.mem_neighborFinset]
      constructor
      · rintro ⟨rfl | htR, hno'⟩; exact ⟨Or.inl rfl, fun h => hno' (Or.inr h)⟩
        exact ⟨Or.inr ⟨fun h => hno' (Or.inl h), htR⟩, fun h => hno' (Or.inr h)⟩
      · rintro ⟨rfl | ⟨hne, htR⟩, hno'⟩; exact ⟨Or.inl rfl, by rintro (h | h); exact hzR (h ▸ hr₀R); exact hno' h⟩
        exact ⟨Or.inr htR, by rintro (h | h); exact hne h; exact hno' h⟩
    rw [heq_s, card_sdiff]
    have hR_pos : 0 < R.card := card_pos.mpr ⟨r₀, hr₀R⟩
    have hcz : (insert z (R.erase r₀)).card = Δ - 3 := by
      rw [card_insert_of_notMem (fun h => hzR (mem_of_mem_erase h)), card_erase_of_mem hr₀R]; omega
    have hr₀S1 : (G.neighborFinset r₀ ∩ S).card ≤ 1 := by
      have hN : G.neighborFinset r₀ ∩ S ⊆ M := fun t ht =>
        mem_sdiff.mpr ⟨(mem_inter.mp ht).2, fun htA => hex_u1 t htA ((G.mem_neighborFinset r₀ t).mp (mem_inter.mp ht).1)⟩
      exact (card_le_card hN).trans hM_card
    have hle_ins : (G.neighborFinset r₀ ∩ insert z (R.erase r₀)).card ≤ (insert z (R.erase r₀)).card :=
      card_le_card inter_subset_right
    omega
  have hN_sub_M : G.neighborFinset r₀ ∩ S ⊆ M := fun t ht =>
    mem_sdiff.mpr ⟨(mem_inter.mp ht).2, fun htA => hex_u1 t htA ((G.mem_neighborFinset r₀ t).mp (mem_inter.mp ht).1)⟩
  have hr₀_S1 : (G.neighborFinset r₀ ∩ S).card ≤ 1 := (card_le_card hN_sub_M).trans hM_card
  have hΔ8 : Δ = 8 := by
    have h1 := (card_le_card hr₀_sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_insert_le _ _) _))
    rw [card_erase_of_mem hr₀R] at h1; omega
  have hmiss_zR0 : ((insert z R) \ insert r₀ (G.neighborFinset r₀)).card = 0 := by
    have h2 : G.neighborFinset r₀ ⊆ (G.neighborFinset r₀ ∩ insert z (R.erase r₀)) ∪ (G.neighborFinset r₀ ∩ S) := fun t ht => by
      rcases mem_union.mp (hr₀_sub ht) with hR' | hzS'
      · exact mem_union_left _ (mem_inter.mpr ⟨ht, mem_insert_of_mem hR'⟩)
      · rcases mem_insert.mp hzS' with rfl | htS'
        · exact mem_union_left _ (mem_inter.mpr ⟨ht, mem_insert_self _ _⟩)
        · exact mem_union_right _ htS'
    have hc2 := (card_le_card h2).trans (card_union_le _ _)
    have heq_s : (insert z R) \ insert r₀ (G.neighborFinset r₀) = (insert z (R.erase r₀)) \ G.neighborFinset r₀ := by
      ext t; simp only [mem_sdiff, mem_insert, mem_erase, G.mem_neighborFinset]
      constructor
      · rintro ⟨rfl | htR, hno'⟩; exact ⟨Or.inl rfl, fun h => hno' (Or.inr h)⟩
        exact ⟨Or.inr ⟨fun h => hno' (Or.inl h), htR⟩, fun h => hno' (Or.inr h)⟩
      · rintro ⟨rfl | ⟨hne, htR⟩, hno'⟩; exact ⟨Or.inl rfl, by rintro (h | h); exact hzR (h ▸ hr₀R); exact hno' h⟩
        exact ⟨Or.inr htR, by rintro (h | h); exact hne h; exact hno' h⟩
    rw [heq_s, card_sdiff]
    have hcz : (insert z (R.erase r₀)).card = 5 := by
      rw [card_insert_of_notMem (fun h => hzR (mem_of_mem_erase h)), card_erase_of_mem hr₀R]; omega
    omega
  have hr₀_dom_zR : ∀ t ∈ insert z R, t = r₀ ∨ G.Adj r₀ t := fun t ht => by
    by_contra hno_t; push Not at hno_t
    have hmem : t ∈ (insert z R) \ insert r₀ (G.neighborFinset r₀) :=
      mem_sdiff.mpr ⟨ht, fun h => by
        rcases mem_insert.mp h with rfl | h2; exact hno_t.1 rfl
        exact hno_t.2 ((G.mem_neighborFinset r₀ t).mp h2)⟩
    have hc1 := card_le_card (singleton_subset_iff.mpr hmem)
    rw [card_singleton, hmiss_zR0] at hc1; omega
  have hK_conn : (G.induce ((insert z R : Finset V) : Set V)).Connected := by
    rw [← insert_erase (mem_insert_of_mem hr₀R)]
    exact connected_insert_star G r₀ ((insert z R).erase r₀) fun t ht =>
      (hr₀_dom_zR t (mem_erase.mp ht).2).resolve_left (mem_erase.mp ht).1
  have hx₀_nK : x₀ ∉ insert z R := fun h => by
    rcases mem_insert.mp h with h1 | h2; exact hzW1 (h1 ▸ hx₀W1)
    exact (Finset.disjoint_left.mp hdisj_W1R) hx₀W1 h2
  obtain ⟨a₀, ha₀K, b₀, hb₀K, ha₀b₀⟩ :=
    exists_edge_leaving_k1 G hConn (insert z R) ⟨r₀, mem_insert_of_mem hr₀R⟩
      ⟨x₀, mem_sdiff.mpr ⟨mem_univ x₀, hx₀_nK⟩⟩
  have ha₀_conn : (G.induce ((insert b₀ (insert z R) : Finset V) : Set V)).Connected :=
    connected_insert_of_adj G (insert z R) hK_conn b₀ a₀ ha₀K ha₀b₀
  rcases hpart b₀ with hb₀z | hb₀S | hb₀W1 | hb₀R
  · exact absurd (hb₀z ▸ mem_insert_self z R) hb₀K
  · by_cases hb₀A : b₀ ∈ A
    · have hA_er : 2 ≤ (A.erase b₀).card := by rw [card_erase_of_mem hb₀A]; omega
      obtain ⟨U2, hU2_sub, hU2_c⟩ := exists_subset_card_eq hA_er
      let U := insert b₀ U2
      have hU_subA : U ⊆ A := insert_subset hb₀A (hU2_sub.trans (erase_subset _ _))
      have hU3 : U.card = 3 := by
        rw [card_insert_of_notMem (fun h => (mem_erase.mp (hU2_sub h)).1 rfl)]; omega
      let D0 : Finset V := insert r₀ ({a₀} : Finset V)
      have hD0_conn : (G.induce (D0 : Set V)).Connected := by
        by_cases har : a₀ = r₀
        · rw [show D0 = ({r₀} : Finset V) by simp [D0, har]]
          exact connected_insert_star G r₀ ∅ (fun _ h => absurd h (notMem_empty _))
        · exact connected_insert_star G r₀ {a₀} fun t ht => by
            rw [mem_singleton.mp ht]; exact (hr₀_dom_zR a₀ ha₀K).resolve_left har
      let D1 : Finset V := insert x₀ U
      have hD1_conn : (G.induce (D1 : Set V)).Connected :=
        connected_insert_star G x₀ U fun w hw => (G.mem_neighborFinset x₀ w).mp (mem_inter.mp (hU_subA hw)).1
      let D := D0 ∪ D1
      have hD_card : D.card ≤ 6 := by
        dsimp only [D, D0, D1]
        have h1 := card_union_le (insert r₀ ({a₀} : Finset V)) (insert x₀ U)
        have h2 := card_insert_le r₀ ({a₀} : Finset V); have h3 := card_insert_le x₀ U
        rw [card_singleton] at h2; rw [hU3] at h3; omega
      have hD_conn : (G.induce (D : Set V)).Connected := by
        have hS : IsConnectedSet G D := isConnectedSet_union_adj_s6 G
          (⟨⟨r₀, mem_insert_self _ _⟩, fun x hx y hy => by
            rcases mem_insert.mp hx with hx0 | hx' <;> rcases mem_insert.mp hy with hy0 | hy'
            · rw [hx0, hy0]; exact rIn_refl G _ (mem_insert_self _ _)
            · rw [hx0, mem_singleton.mp hy']; by_cases har : a₀ = r₀
              · rw [har]; exact rIn_refl G _ (mem_insert_self _ _)
              · exact ⟨SimpleGraph.Walk.cons ((hr₀_dom_zR a₀ ha₀K).resolve_left har) SimpleGraph.Walk.nil,
                  fun w hw => by simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl; exact mem_insert_self _ _; exact mem_insert_of_mem (mem_singleton_self _)⟩
            · rw [hy0, mem_singleton.mp hx']; by_cases har : a₀ = r₀
              · rw [har]; exact rIn_refl G _ (mem_insert_self _ _)
              · exact ⟨SimpleGraph.Walk.cons ((hr₀_dom_zR a₀ ha₀K).resolve_left har).symm SimpleGraph.Walk.nil,
                  fun w hw => by simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl; exact mem_insert_of_mem (mem_singleton_self _); exact mem_insert_self _ _⟩
            · rw [mem_singleton.mp hx', mem_singleton.mp hy']; exact rIn_refl G _ (mem_insert_of_mem (mem_singleton_self _))⟩ : IsConnectedSet G D0)
          (⟨⟨x₀, mem_insert_self _ _⟩, fun x hx y hy => by
            have hadj : ∀ w ∈ U, G.Adj x₀ w := fun w hw => (G.mem_neighborFinset x₀ w).mp (mem_inter.mp (hU_subA hw)).1
            rcases mem_insert.mp hx with rfl | hxU <;> rcases mem_insert.mp hy with rfl | hyU
            · exact rIn_refl G _ (mem_insert_self _ _)
            · exact ⟨SimpleGraph.Walk.cons (hadj y hyU) SimpleGraph.Walk.nil, fun w hw => by
                simp at hw; rcases hw with rfl | rfl; exact mem_insert_self _ _; exact mem_insert_of_mem hyU⟩
            · exact ⟨SimpleGraph.Walk.cons (hadj x hxU).symm SimpleGraph.Walk.nil, fun w hw => by
                simp at hw; rcases hw with rfl | rfl; exact mem_insert_of_mem hxU; exact mem_insert_self _ _⟩
            · exact ⟨SimpleGraph.Walk.cons (hadj x hxU).symm (SimpleGraph.Walk.cons (hadj y hyU) SimpleGraph.Walk.nil),
                fun w hw => by simp at hw; rcases hw with rfl | rfl | rfl; exact mem_insert_of_mem hxU; exact mem_insert_self _ _; exact mem_insert_of_mem hyU⟩⟩ : IsConnectedSet G D1)
          (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_insert_self _ _)) ha₀b₀
        exact isConnectedSet_to_induce_s6 G hS
      let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
      have hUncov_sub : Uncov ⊆ M := fun v hv => by
        have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
        rcases hpart v with hvz | hvS | hvW1 | hvR
        · exfalso; rcases hr₀_dom_zR z (mem_insert_self _ _) with h | h
          · exact hvnotD (by rw [hvz, h]; exact mem_union_left _ (mem_insert_self _ _))
          · exact hvno r₀ (mem_union_left _ (mem_insert_self _ _)) (hvz ▸ h)
        · exact mem_sdiff.mpr ⟨hvS, fun h => hvno x₀ (mem_union_right _ (mem_insert_self _ _))
            ((G.mem_neighborFinset x₀ v).mp (mem_inter.mp h).1)⟩
        · exfalso
          have hnw := hW1_miss_S v hvW1
          have hsub : U ⊆ S \ G.neighborFinset v := fun w hw =>
            mem_sdiff.mpr ⟨inter_subset_right (hU_subA hw), fun h =>
              hvno w (mem_union_right _ (mem_insert_of_mem hw)) ((G.mem_neighborFinset v w).mp h).symm⟩
          have hle := card_le_card hsub; omega
        · exfalso; rcases hr₀_dom_zR v (mem_insert_of_mem hvR) with h | h
          · exact hvnotD (mem_union_left _ (h ▸ mem_insert_self _ _))
          · exact hvno r₀ (mem_union_left _ (mem_insert_self _ _)) h
      have habs := cds_absorption G hConn D ⟨r₀, mem_union_left _ (mem_insert_self _ _)⟩ hD_conn
      have hUncov_le : Uncov.card ≤ 1 := (card_le_card hUncov_sub).trans hM_card
      have h12 : 12 ≤ Fintype.card V - D.card - Uncov.card := by dsimp only [D] at *; omega
      have h12r : (12 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h12
      push_cast at h12r; linarith
    · have hb₀M : b₀ ∈ M := mem_sdiff.mpr ⟨hb₀S, hb₀A⟩
      let K' := insert b₀ (insert z R)
      have hx₀_nK' : x₀ ∉ K' := fun h => by
        rcases mem_insert.mp h with h1 | h2
        · exact absurd (h1 ▸ hb₀S) hx₀S
        · exact hx₀_nK h2
      obtain ⟨a', ha'K', b', hb'K', ha'b'⟩ :=
        exists_edge_leaving_k1 G hConn K' ⟨r₀, mem_insert_of_mem (mem_insert_of_mem hr₀R)⟩
          ⟨x₀, mem_sdiff.mpr ⟨mem_univ x₀, hx₀_nK'⟩⟩
      have hb'_AW1 : b' ∈ A ∨ b' ∈ W1 := by
        rcases hpart b' with hb'z | hb'S | hb'W1 | hb'R
        · exact absurd (hb'z ▸ mem_insert_of_mem (mem_insert_self _ _)) hb'K'
        · left; by_contra hb'nA
          have hb'M : b' ∈ M := mem_sdiff.mpr ⟨hb'S, hb'nA⟩
          have hbm : b' = b₀ := by
            by_contra hne
            have hsub : {b₀, b'} ⊆ M := insert_subset hb₀M (singleton_subset_iff.mpr hb'M)
            have hle := card_le_card hsub; rw [card_pair (Ne.symm hne)] at hle; omega
          exact hb'K' (hbm ▸ mem_insert_self _ _)
        · exact Or.inr hb'W1
        · exact absurd (mem_insert_of_mem (mem_insert_of_mem hb'R)) hb'K'
      have hM_eq : M = {b₀} := by
        refine (eq_of_subset_of_card_le (singleton_subset_iff.mpr hb₀M) ?_).symm
        rw [card_singleton]; omega
      have hr₀_K_conn : ∀ t ∈ insert z R, ReachIn G (insert r₀ (insert a₀ ({t} : Finset V))) r₀ t := fun t ht => by
        by_cases htr : t = r₀
        · rw [htr]; exact rIn_refl G _ (mem_insert_self _ _)
        · exact ⟨SimpleGraph.Walk.cons ((hr₀_dom_zR t ht).resolve_left htr) SimpleGraph.Walk.nil,
            fun w hw => by simp at hw; rcases hw with rfl | rfl; simp; simp⟩
      rcases mem_insert.mp ha'K' with ha'b₀ | ha'K
      · -- a' = b₀
        rcases hb'_AW1 with hb'A | hb'W1
        · have hA_er : 2 ≤ (A.erase b').card := by rw [card_erase_of_mem hb'A]; omega
          obtain ⟨U2, hU2_sub, hU2_c⟩ := exists_subset_card_eq hA_er
          let U := insert b' U2
          have hU_subA : U ⊆ A := insert_subset hb'A (hU2_sub.trans (erase_subset _ _))
          have hU3 : U.card = 3 := by
            rw [card_insert_of_notMem (fun h => (mem_erase.mp (hU2_sub h)).1 rfl)]; omega
          let D0 : Finset V := {r₀, a₀, b₀}
          let D1 : Finset V := insert x₀ U
          let D := D0 ∪ D1
          have hD_card : D.card ≤ 7 := by
            dsimp only [D, D0, D1]
            have h1 := card_union_le ({r₀, a₀, b₀} : Finset V) (insert x₀ U)
            have h2 := card_insert_le r₀ ({a₀, b₀} : Finset V); have h3 := card_insert_le a₀ ({b₀} : Finset V)
            have h4 := card_insert_le x₀ U; rw [card_singleton] at h3; rw [hU3] at h4; omega
          have hD_conn : (G.induce (D : Set V)).Connected := by
            have h0 : IsConnectedSet G D0 := by
              by_cases har : a₀ = r₀
              · rw [show D0 = {a₀, b₀} by ext t; simp [D0, har]]
                exact isConnectedSet_pair_s6 G ha₀b₀
              · exact isConnectedSet_insert_of_adj G (isConnectedSet_pair_s6 G ha₀b₀) (mem_insert_self _ _)
                  ((hr₀_dom_zR a₀ ha₀K).resolve_left har)
            have h1 : IsConnectedSet G D1 := by
              refine ⟨⟨x₀, mem_insert_self _ _⟩, fun x hx y hy => ?_⟩
              have hadj : ∀ w ∈ U, G.Adj x₀ w := fun w hw => (G.mem_neighborFinset x₀ w).mp (mem_inter.mp (hU_subA hw)).1
              rcases mem_insert.mp hx with hx0 | hxU <;> rcases mem_insert.mp hy with hy0 | hyU
              · rw [hx0, hy0]; exact rIn_refl G _ (mem_insert_self _ _)
              · rw [hx0]; exact ⟨SimpleGraph.Walk.cons (hadj y hyU) SimpleGraph.Walk.nil, fun w hw => by
                  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
                  rcases hw with rfl | rfl; exact mem_insert_self _ _; exact mem_insert_of_mem hyU⟩
              · rw [hy0]; exact ⟨SimpleGraph.Walk.cons (hadj x hxU).symm SimpleGraph.Walk.nil, fun w hw => by
                  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
                  rcases hw with rfl | rfl; exact mem_insert_of_mem hxU; exact mem_insert_self _ _⟩
              · exact ⟨SimpleGraph.Walk.cons (hadj x hxU).symm (SimpleGraph.Walk.cons (hadj y hyU) SimpleGraph.Walk.nil),
                  fun w hw => by
                    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
                    rcases hw with rfl | rfl | rfl; exact mem_insert_of_mem hxU; exact mem_insert_self _ _; exact mem_insert_of_mem hyU⟩
            exact isConnectedSet_to_induce_s6 G (isConnectedSet_union_adj_s6 G h0 h1
              (by simp [D0]) (mem_insert_of_mem (mem_insert_self _ _)) (ha'b₀ ▸ ha'b'))
          let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
          have hUncov_e : Uncov = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
            have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
            rcases hpart v with hvz | hvS | hvW1 | hvR
            · rcases hr₀_dom_zR z (mem_insert_self _ _) with h | h
              · exact hvnotD (mem_union_left _ (by simp [D0, hvz, h]))
              · exact hvno r₀ (mem_union_left _ (by simp [D0])) (hvz ▸ h)
            · by_cases hvA : v ∈ A
              · exact hvno x₀ (mem_union_right _ (mem_insert_self _ _)) ((G.mem_neighborFinset x₀ v).mp (mem_inter.mp hvA).1)
              · have hvb : v = b₀ := by
                  have h1 : v ∈ M := mem_sdiff.mpr ⟨hvS, hvA⟩
                  rw [hM_eq, mem_singleton] at h1; exact h1
                exact hvnotD (mem_union_left _ (hvb ▸ by simp [D0]))
            · have hnw := hW1_miss_S v hvW1
              have hsub : U ⊆ S \ G.neighborFinset v := fun w hw =>
                mem_sdiff.mpr ⟨inter_subset_right (hU_subA hw), fun h =>
                  hvno w (mem_union_right _ (mem_insert_of_mem hw)) ((G.mem_neighborFinset v w).mp h).symm⟩
              have hle := card_le_card hsub; omega
            · rcases hr₀_dom_zR v (mem_insert_of_mem hvR) with h | h
              · exact hvnotD (mem_union_left _ (by simp [D0, h]))
              · exact hvno r₀ (mem_union_left _ (by simp [D0])) h
          have habs := cds_absorption G hConn D ⟨r₀, mem_union_left _ (by simp [D0])⟩ hD_conn
          have hUncov_0 : Uncov.card = 0 := by rw [hUncov_e, card_empty]
          have h12 : 12 ≤ Fintype.card V - D.card - Uncov.card := by dsimp only [D] at *; omega
          have h12r : (12 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h12
          push_cast at h12r; linarith
        · have hb'_degA : 4 ≤ (G.neighborFinset b' ∩ A).card := by
            have hsub : G.neighborFinset b' ∩ S ⊆ insert b₀ (G.neighborFinset b' ∩ A) := fun t ht => by
              by_cases htb : t = b₀; exact htb ▸ mem_insert_self _ _
              refine mem_insert_of_mem (mem_inter.mpr ⟨(mem_inter.mp ht).1, ?_⟩)
              by_contra htA
              have htM : t ∈ M := mem_sdiff.mpr ⟨(mem_inter.mp ht).2, htA⟩
              rw [hM_eq, mem_singleton] at htM; exact htb htM
            have h1 : 5 ≤ (G.neighborFinset b' ∩ S).card := by
              have := hW1_miss_S b' hb'W1; have := card_le_card (inter_subset_right : G.neighborFinset b' ∩ S ⊆ S)
              rw [card_sdiff] at *; omega
            have := (card_le_card hsub).trans (card_insert_le _ _); omega
          obtain ⟨U2, hU2_sub, hU2_c⟩ := exists_subset_card_eq (by omega : 2 ≤ (G.neighborFinset b' ∩ A).card)
          let D0 : Finset V := {r₀, a₀, b₀, b'}
          let D1 : Finset V := insert x₀ U2
          let D := D0 ∪ D1
          have hD_card : D.card ≤ 7 := by
            dsimp only [D, D0, D1]
            have h1 := card_union_le ({r₀, a₀, b₀, b'} : Finset V) (insert x₀ U2)
            have h2 := card_insert_le r₀ ({a₀, b₀, b'} : Finset V); have h3 := card_insert_le a₀ ({b₀, b'} : Finset V)
            have h4 := card_insert_le b₀ ({b'} : Finset V); have h5 := card_insert_le x₀ U2
            rw [card_singleton] at h4; rw [hU2_c] at h5; omega
          have hD_conn : (G.induce (D : Set V)).Connected := by
            have hB0 : IsConnectedSet G D0 := by
              have h1 : IsConnectedSet G ({r₀, a₀, b₀} : Finset V) := by
                by_cases har : a₀ = r₀
                · rw [show ({r₀, a₀, b₀} : Finset V) = {a₀, b₀} by simp [har]]
                  exact isConnectedSet_pair_s6 G ha₀b₀
                · exact isConnectedSet_insert_of_adj G (isConnectedSet_pair_s6 G ha₀b₀) (mem_insert_self _ _)
                    ((hr₀_dom_zR a₀ ha₀K).resolve_left har)
              have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))) (ha'b₀ ▸ ha'b').symm
              have heqD0 : insert b' ({r₀, a₀, b₀} : Finset V) = D0 := by
                ext t; simp only [D0, mem_insert, mem_singleton, or_comm, or_left_comm]
              exact (congrArg (IsConnectedSet G) heqD0).mp h2
            have h1 : IsConnectedSet G D1 := by
              refine ⟨⟨x₀, mem_insert_self _ _⟩, fun x hx y hy => ?_⟩
              have hadj : ∀ w ∈ U2, G.Adj x₀ w := fun w hw =>
                (G.mem_neighborFinset x₀ w).mp (mem_inter.mp (inter_subset_right (hU2_sub hw))).1
              rcases mem_insert.mp hx with hx0 | hxU <;> rcases mem_insert.mp hy with hy0 | hyU
              · rw [hx0, hy0]; exact rIn_refl G _ (mem_insert_self _ _)
              · rw [hx0]; exact ⟨SimpleGraph.Walk.cons (hadj y hyU) SimpleGraph.Walk.nil, fun w hw => by
                  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
                  rcases hw with rfl | rfl; exact mem_insert_self _ _; exact mem_insert_of_mem hyU⟩
              · rw [hy0]; exact ⟨SimpleGraph.Walk.cons (hadj x hxU).symm SimpleGraph.Walk.nil, fun w hw => by
                  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
                  rcases hw with rfl | rfl; exact mem_insert_of_mem hxU; exact mem_insert_self _ _⟩
              · exact ⟨SimpleGraph.Walk.cons (hadj x hxU).symm (SimpleGraph.Walk.cons (hadj y hyU) SimpleGraph.Walk.nil),
                  fun w hw => by
                    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
                    rcases hw with rfl | rfl | rfl; exact mem_insert_of_mem hxU; exact mem_insert_self _ _; exact mem_insert_of_mem hyU⟩
            obtain ⟨u₀, hu₀⟩ := card_pos.mp (by omega : 0 < U2.card)
            exact isConnectedSet_to_induce_s6 G (isConnectedSet_union_adj_s6 G hB0 h1
              (by simp [D0]) (mem_insert_of_mem hu₀)
              ((G.mem_neighborFinset b' u₀).mp (mem_inter.mp (hU2_sub hu₀)).1))
          let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
          have hUncov_e : Uncov = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
            have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
            rcases hpart v with hvz | hvS | hvW1 | hvR
            · rcases hr₀_dom_zR z (mem_insert_self _ _) with h | h
              · exact hvnotD (mem_union_left _ (by simp [D0, hvz, h]))
              · exact hvno r₀ (mem_union_left _ (by simp [D0])) (hvz ▸ h)
            · by_cases hvA : v ∈ A
              · exact hvno x₀ (mem_union_right _ (mem_insert_self _ _)) ((G.mem_neighborFinset x₀ v).mp (mem_inter.mp hvA).1)
              · have hvb : v = b₀ := by
                  have h1 : v ∈ M := mem_sdiff.mpr ⟨hvS, hvA⟩
                  rw [hM_eq, mem_singleton] at h1; exact h1
                exact hvnotD (mem_union_left _ (hvb ▸ by simp [D0]))
            · have hnw := hW1_miss_S v hvW1
              have hsub : insert b₀ U2 ⊆ S \ G.neighborFinset v := fun w hw => by
                rcases mem_insert.mp hw with hwb | hwU
                · rw [hwb]; exact mem_sdiff.mpr ⟨hb₀S, fun h => hvno b₀ (mem_union_left _ (by simp [D0])) ((G.mem_neighborFinset v b₀).mp h).symm⟩
                · exact mem_sdiff.mpr ⟨inter_subset_right (inter_subset_right (hU2_sub hwU)), fun h =>
                    hvno w (mem_union_right _ (mem_insert_of_mem hwU)) ((G.mem_neighborFinset v w).mp h).symm⟩
              have hb₀_nU2 : b₀ ∉ U2 := fun h => hb₀A (inter_subset_right (hU2_sub h))
              have hle := card_le_card hsub
              rw [card_insert_of_notMem hb₀_nU2, hU2_c] at hle; omega
            · rcases hr₀_dom_zR v (mem_insert_of_mem hvR) with h | h
              · exact hvnotD (mem_union_left _ (by simp [D0, h]))
              · exact hvno r₀ (mem_union_left _ (by simp [D0])) h
          have hUncov_le : Uncov.card = 0 := by rw [hUncov_e, card_empty]
          have habs := cds_absorption G hConn D ⟨b', mem_union_left _ (by simp [D0])⟩ hD_conn
          have h12 : 12 ≤ Fintype.card V - D.card - Uncov.card := by dsimp only [D] at *; omega
          have h12r : (12 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h12
          push_cast at h12r; linarith
      · -- a' in insert z R
        rcases hb'_AW1 with hb'A | hb'W1
        · have hA_er : 2 ≤ (A.erase b').card := by rw [card_erase_of_mem hb'A]; omega
          obtain ⟨U2, hU2_sub, hU2_c⟩ := exists_subset_card_eq hA_er
          let U := insert b' U2
          have hU_subA : U ⊆ A := insert_subset hb'A (hU2_sub.trans (erase_subset _ _))
          have hU3 : U.card = 3 := by
            rw [card_insert_of_notMem (fun h => (mem_erase.mp (hU2_sub h)).1 rfl)]; omega
          let D0 : Finset V := insert r₀ ({a'} : Finset V)
          let D1 : Finset V := insert x₀ U
          let D := D0 ∪ D1
          have hD_card : D.card ≤ 6 := by
            dsimp only [D, D0, D1]
            have h1 := card_union_le (insert r₀ ({a'} : Finset V)) (insert x₀ U)
            have h2 := card_insert_le r₀ ({a'} : Finset V); have h3 := card_insert_le x₀ U
            rw [card_singleton] at h2; rw [hU3] at h3; omega
          have hD_conn : (G.induce (D : Set V)).Connected := by
            have h0 : IsConnectedSet G D0 := by
              by_cases har : a' = r₀
              · rw [show D0 = {r₀} by simp [D0, har]]; exact isConnectedSet_singleton G r₀
              · rw [show D0 = {r₀, a'} by rfl]; exact isConnectedSet_pair_s6 G ((hr₀_dom_zR a' ha'K).resolve_left har)
            have h1 : IsConnectedSet G D1 := by
              refine ⟨⟨x₀, mem_insert_self _ _⟩, fun x hx y hy => ?_⟩
              have hadj : ∀ w ∈ U, G.Adj x₀ w := fun w hw => (G.mem_neighborFinset x₀ w).mp (mem_inter.mp (hU_subA hw)).1
              rcases mem_insert.mp hx with hx0 | hxU <;> rcases mem_insert.mp hy with hy0 | hyU
              · rw [hx0, hy0]; exact rIn_refl G _ (mem_insert_self _ _)
              · rw [hx0]; exact ⟨SimpleGraph.Walk.cons (hadj y hyU) SimpleGraph.Walk.nil, fun w hw => by
                  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
                  rcases hw with rfl | rfl; exact mem_insert_self _ _; exact mem_insert_of_mem hyU⟩
              · rw [hy0]; exact ⟨SimpleGraph.Walk.cons (hadj x hxU).symm SimpleGraph.Walk.nil, fun w hw => by
                  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
                  rcases hw with rfl | rfl; exact mem_insert_of_mem hxU; exact mem_insert_self _ _⟩
              · exact ⟨SimpleGraph.Walk.cons (hadj x hxU).symm (SimpleGraph.Walk.cons (hadj y hyU) SimpleGraph.Walk.nil),
                  fun w hw => by
                    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
                    rcases hw with rfl | rfl | rfl; exact mem_insert_of_mem hxU; exact mem_insert_self _ _; exact mem_insert_of_mem hyU⟩
            exact isConnectedSet_to_induce_s6 G (isConnectedSet_union_adj_s6 G h0 h1
              (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_insert_self _ _)) ha'b')
          let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
          have hUncov_sub : Uncov ⊆ M := fun v hv => by
            have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
            rcases hpart v with hvz | hvS | hvW1 | hvR
            · exfalso; rcases hr₀_dom_zR z (mem_insert_self _ _) with h | h
              · exact hvnotD (by rw [hvz, h]; exact mem_union_left _ (mem_insert_self _ _))
              · exact hvno r₀ (mem_union_left _ (mem_insert_self _ _)) (hvz ▸ h)
            · exact mem_sdiff.mpr ⟨hvS, fun h => hvno x₀ (mem_union_right _ (mem_insert_self _ _))
                ((G.mem_neighborFinset x₀ v).mp (mem_inter.mp h).1)⟩
            · exfalso
              have hnw := hW1_miss_S v hvW1
              have hsub : U ⊆ S \ G.neighborFinset v := fun w hw =>
                mem_sdiff.mpr ⟨inter_subset_right (hU_subA hw), fun h =>
                  hvno w (mem_union_right _ (mem_insert_of_mem hw)) ((G.mem_neighborFinset v w).mp h).symm⟩
              have hle := card_le_card hsub; omega
            · exfalso; rcases hr₀_dom_zR v (mem_insert_of_mem hvR) with h | h
              · exact hvnotD (mem_union_left _ (h ▸ mem_insert_self _ _))
              · exact hvno r₀ (mem_union_left _ (mem_insert_self _ _)) h
          have habs := cds_absorption G hConn D ⟨r₀, mem_union_left _ (mem_insert_self _ _)⟩ hD_conn
          have hUncov_le : Uncov.card ≤ 1 := (card_le_card hUncov_sub).trans hM_card
          have h12 : 12 ≤ Fintype.card V - D.card - Uncov.card := by dsimp only [D] at *; omega
          have h12r : (12 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h12
          push_cast at h12r; linarith
        · have hb'_degS : 5 ≤ (G.neighborFinset b' ∩ S).card := by
            have h1 : (S \ G.neighborFinset b').card ≤ 2 := hW1_miss_S b' hb'W1
            have h2 := card_le_card (inter_subset_right : G.neighborFinset b' ∩ S ⊆ S)
            rw [card_sdiff] at h1; omega
          obtain ⟨U3, hU3_sub, hU3_c⟩ := exists_subset_card_eq (by omega : 3 ≤ (G.neighborFinset b' ∩ S).card)
          let D : Finset V := ({r₀, a', b'} : Finset V) ∪ U3
          have hD_card : D.card ≤ 6 := by
            dsimp only [D]
            have h1 := card_union_le ({r₀, a', b'} : Finset V) U3
            have h2 := card_insert_le r₀ ({a', b'} : Finset V); have h3 := card_insert_le a' ({b'} : Finset V)
            rw [card_singleton] at h3; rw [hU3_c] at h1; omega
          have hD_conn : (G.induce (D : Set V)).Connected := by
            have hB0 : IsConnectedSet G ({r₀, a', b'} : Finset V) := by
              by_cases har : a' = r₀
              · rw [show ({r₀, a', b'} : Finset V) = {a', b'} by simp [har]]
                exact isConnectedSet_pair_s6 G ha'b'
              · exact isConnectedSet_insert_of_adj G (isConnectedSet_pair_s6 G ha'b') (mem_insert_self _ _)
                  ((hr₀_dom_zR a' ha'K).resolve_left har)
            have hD_is : IsConnectedSet G D := by
              refine ⟨⟨b', mem_union_left _ (by simp)⟩, fun x hx y hy => ?_⟩
              have h_to_b' : ∀ t ∈ D, ReachIn G D t b' := fun t ht => by
                rcases mem_union.mp ht with ht0 | htU
                · exact reachIn_mono subset_union_left (hB0.2 t ht0 b' (by simp))
                · exact ⟨SimpleGraph.Walk.cons ((G.mem_neighborFinset b' t).mp (mem_inter.mp (hU3_sub htU)).1).symm SimpleGraph.Walk.nil,
                    fun w hw => by
                      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
                      rcases hw with rfl | rfl; exact mem_union_right _ htU; exact mem_union_left _ (by simp)⟩
              exact reachIn_trans (h_to_b' x hx) (reachIn_symm (h_to_b' y hy))
            exact isConnectedSet_to_induce_s6 G hD_is
          let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
          have hUncov_sub : Uncov ⊆ S \ G.neighborFinset b' := fun v hv => by
            have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
            rcases hpart v with hvz | hvS | hvW1 | hvR
            · exfalso; rcases hr₀_dom_zR z (mem_insert_self _ _) with h | h
              · exact hvnotD (mem_union_left _ (by simp [hvz, h]))
              · exact hvno r₀ (mem_union_left _ (by simp)) (hvz ▸ h)
            · exact mem_sdiff.mpr ⟨hvS, fun h => hvno b' (mem_union_left _ (by simp)) ((G.mem_neighborFinset b' v).mp h)⟩
            · exfalso
              have hnw := hW1_miss_S v hvW1
              have hsub : U3 ⊆ S \ G.neighborFinset v := fun w hw =>
                mem_sdiff.mpr ⟨inter_subset_right (hU3_sub hw), fun h =>
                  hvno w (mem_union_right _ hw) ((G.mem_neighborFinset v w).mp h).symm⟩
              have hle := card_le_card hsub; omega
            · exfalso; rcases hr₀_dom_zR v (mem_insert_of_mem hvR) with h | h
              · exact hvnotD (mem_union_left _ (by simp [h]))
              · exact hvno r₀ (mem_union_left _ (by simp)) h
          have hUncov_le : Uncov.card ≤ 2 := by
            have h1 := card_le_card hUncov_sub; have h2 := hW1_miss_S b' hb'W1; omega
          have habs := cds_absorption G hConn D ⟨b', mem_union_left _ (by simp)⟩ hD_conn
          have h12 : 12 ≤ Fintype.card V - D.card - Uncov.card := by dsimp only [D] at *; omega
          have h12r : (12 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h12
          push_cast at h12r; linarith
  · have hb₀_degS : 5 ≤ (G.neighborFinset b₀ ∩ S).card := by
      have h1 : (S \ G.neighborFinset b₀).card ≤ 2 := hW1_miss_S b₀ hb₀W1
      have h2 := card_le_card (inter_subset_right : G.neighborFinset b₀ ∩ S ⊆ S)
      rw [card_sdiff] at h1; omega
    obtain ⟨U3, hU3_sub, hU3_c⟩ := exists_subset_card_eq (by omega : 3 ≤ (G.neighborFinset b₀ ∩ S).card)
    let D : Finset V := ({r₀, a₀, b₀} : Finset V) ∪ U3
    have hD_card : D.card ≤ 6 := by
      dsimp only [D]
      have h1 := card_union_le ({r₀, a₀, b₀} : Finset V) U3
      have h2 := card_insert_le r₀ ({a₀, b₀} : Finset V); have h3 := card_insert_le a₀ ({b₀} : Finset V)
      rw [card_singleton] at h3; rw [hU3_c] at h1; omega
    have hD_conn : (G.induce (D : Set V)).Connected := by
      have hB0 : IsConnectedSet G ({r₀, a₀, b₀} : Finset V) := by
        by_cases har : a₀ = r₀
        · rw [show ({r₀, a₀, b₀} : Finset V) = {a₀, b₀} by simp [har]]
          exact isConnectedSet_pair_s6 G ha₀b₀
        · exact isConnectedSet_insert_of_adj G (isConnectedSet_pair_s6 G ha₀b₀) (mem_insert_self _ _)
            ((hr₀_dom_zR a₀ ha₀K).resolve_left har)
      have hD_is : IsConnectedSet G D := by
        refine ⟨⟨b₀, mem_union_left _ (by simp)⟩, fun x hx y hy => ?_⟩
        have h_to_b0 : ∀ t ∈ D, ReachIn G D t b₀ := fun t ht => by
          rcases mem_union.mp ht with ht0 | htU
          · exact reachIn_mono subset_union_left (hB0.2 t ht0 b₀ (by simp))
          · exact ⟨SimpleGraph.Walk.cons ((G.mem_neighborFinset b₀ t).mp (mem_inter.mp (hU3_sub htU)).1).symm SimpleGraph.Walk.nil,
              fun w hw => by simp at hw; rcases hw with rfl | rfl; exact mem_union_right _ htU; exact mem_union_left _ (by simp)⟩
        exact reachIn_trans (h_to_b0 x hx) (reachIn_symm (h_to_b0 y hy))
      exact isConnectedSet_to_induce_s6 G hD_is
    let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
    have hUncov_sub : Uncov ⊆ S \ G.neighborFinset b₀ := fun v hv => by
      have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
      rcases hpart v with hvz | hvS | hvW1 | hvR
      · exfalso; rcases hr₀_dom_zR z (mem_insert_self _ _) with h | h
        · exact hvnotD (mem_union_left _ (by simp [hvz, h]))
        · exact hvno r₀ (mem_union_left _ (by simp)) (hvz ▸ h)
      · exact mem_sdiff.mpr ⟨hvS, fun h => hvno b₀ (mem_union_left _ (by simp)) ((G.mem_neighborFinset b₀ v).mp h)⟩
      · exfalso
        have hnw := hW1_miss_S v hvW1
        have hsub : U3 ⊆ S \ G.neighborFinset v := fun w hw =>
          mem_sdiff.mpr ⟨inter_subset_right (hU3_sub hw), fun h =>
            hvno w (mem_union_right _ hw) ((G.mem_neighborFinset v w).mp h).symm⟩
        have hle := card_le_card hsub; omega
      · exfalso; rcases hr₀_dom_zR v (mem_insert_of_mem hvR) with h | h
        · exact hvnotD (mem_union_left _ (by simp [h]))
        · exact hvno r₀ (mem_union_left _ (by simp)) h
    have hUncov_le : Uncov.card ≤ 2 := by
      have h1 := card_le_card hUncov_sub
      have h2 := hW1_miss_S b₀ hb₀W1; omega
    have habs := cds_absorption G hConn D ⟨b₀, mem_union_left _ (by simp)⟩ hD_conn
    have h12 : 12 ≤ Fintype.card V - D.card - Uncov.card := by dsimp only [D] at *; omega
    have h12r : (12 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h12
    push_cast at h12r; linarith
  · exact absurd (mem_insert_of_mem hb₀R) hb₀K

theorem delZ_k_ge_s_s6_17to20 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {Δ a : ℕ}
    (hΔ5 : 5 ≤ Δ) (hΔ8 : Δ ≤ 8) (ha1 : 1 ≤ a)
    (hn : Fintype.card V = 12 + Δ)
    (hrest : ∀ v : V, v ≠ z → 6 ≤ G.degree v)
    (hdz : G.degree z < 6)
    (hLs : Ls G < 12)
    (S : Finset V) (hzS : z ∉ S) (hScard : S.card = 5 + a)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    False := by
  classical
  let fib : Fin (S.card + 1) → Finset V := fun i =>
    Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = i)
  have hfib_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (S.card + 1))) fib := fun i _ j _ hij =>
    Finset.disjoint_left.mpr fun w h1 h2 => by
      obtain ⟨_, e1⟩ := (mem_filter.mp h1).2; obtain ⟨_, e2⟩ := (mem_filter.mp h2).2
      exact hij (e1.symm.trans e2)
  have hfib_ne : ∀ i : Fin (S.card + 1), 1 ≤ (fib i).card := fun i => by
    obtain ⟨⟨w, hwz, hwS⟩, hfw⟩ := hf i
    exact card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩, hfw⟩⟩
  have hunion_eq : (Finset.univ.biUnion fib) ∪ insert z S = Finset.univ := by
    ext w; simp only [mem_union, mem_biUnion, mem_univ, true_and, mem_insert, iff_true]
    by_cases hwz : w = z; exact Or.inr (Or.inl hwz)
    by_cases hwS : w ∈ S; exact Or.inr (Or.inr hwS)
    exact Or.inl ⟨f ⟨w, hwz, hwS⟩, mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩, rfl⟩⟩
  have hdisj_zS : Disjoint (Finset.univ.biUnion fib) (insert z S) := Finset.disjoint_left.mpr fun w hw1 hw2 => by
    obtain ⟨_, _, hw1⟩ := mem_biUnion.mp hw1
    obtain ⟨⟨hwz, hwS⟩, _⟩ := (mem_filter.mp hw1).2
    rcases mem_insert.mp hw2 with rfl | hwS'; exact hwz rfl; exact hwS hwS'
  have hsum_fib : ∑ i : Fin (S.card + 1), (fib i).card = 6 + Δ - a := by
    have h := congrArg Finset.card hunion_eq
    rw [card_union_of_disjoint hdisj_zS, card_biUnion hfib_disj, card_insert_of_notMem hzS, card_univ] at h; omega
  let I1 : Finset (Fin (S.card + 1)) := Finset.univ.filter (fun i => (fib i).card = 1)
  let I2 : Finset (Fin (S.card + 1)) := Finset.univ.filter (fun i => 2 ≤ (fib i).card)
  have hI_disj : Disjoint I1 I2 := Finset.disjoint_left.mpr fun i h1 h2 => by
    simp only [I1, I2, mem_filter] at h1 h2; omega
  have hI_un : I1 ∪ I2 = Finset.univ := by
    ext i; simp only [mem_union, I1, I2, mem_filter, mem_univ, true_and, iff_true]; have := hfib_ne i; omega
  have hI_part : I1.card + I2.card = 6 + a := by
    have h1 := congrArg Finset.card hI_un
    rw [card_union_of_disjoint hI_disj, card_univ, Fintype.card_fin] at h1; omega
  let W1 : Finset V := I1.biUnion fib
  let R : Finset V := I2.biUnion fib
  have hW1_card : W1.card = I1.card := by
    rw [card_biUnion (hfib_disj.subset (subset_univ _))]
    calc ∑ i ∈ I1, (fib i).card = ∑ _i ∈ I1, 1 := sum_congr rfl fun i hi => (mem_filter.mp hi).2
      _ = I1.card := by rw [sum_const, smul_eq_mul, mul_one]
  have hR_ge : 2 * I2.card ≤ R.card := by
    rw [card_biUnion (hfib_disj.subset (subset_univ _))]
    calc 2 * I2.card = ∑ _i ∈ I2, 2 := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ i ∈ I2, (fib i).card := sum_le_sum fun i hi => (mem_filter.mp hi).2
  have hW1_R_sum : W1.card + R.card = 6 + Δ - a := by
    rw [card_biUnion (hfib_disj.subset (subset_univ _)), card_biUnion (hfib_disj.subset (subset_univ _)),
        ← sum_union hI_disj, hI_un]
    exact hsum_fib
  have h2a_le : 2 * a ≤ Δ := by omega
  have hI2_sum : ∑ i ∈ I2, ((fib i).card - 1) = Δ - 2 * a := by
    have h1 : ∑ i ∈ I2, ((fib i).card - 1) + I2.card = R.card := by
      have hadd : ∑ i ∈ I2, ((fib i).card - 1 + 1) = ∑ i ∈ I2, (fib i).card :=
        sum_congr rfl fun i hi => Nat.sub_add_cancel (by have := (mem_filter.mp hi).2; omega)
      rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at hadd
      rw [card_biUnion (hfib_disj.subset (subset_univ _))]
      exact hadd
    omega
  have hzW1 : z ∉ W1 := fun h => by
    simp only [W1, mem_biUnion, fib, mem_filter] at h
    obtain ⟨_, _, _, ⟨hz, _⟩, _⟩ := h; exact hz rfl
  have hzR : z ∉ R := fun h => by
    simp only [R, mem_biUnion, fib, mem_filter] at h
    obtain ⟨_, _, _, ⟨hz, _⟩, _⟩ := h; exact hz rfl
  have hdisj_W1R : Disjoint W1 R := Finset.disjoint_left.mpr fun w hw1 hw2 => by
    obtain ⟨i, hi1, hwi⟩ := mem_biUnion.mp hw1; obtain ⟨j, hj2, hwj⟩ := mem_biUnion.mp hw2
    have hij : i ≠ j := fun h => (Finset.disjoint_left.mp hI_disj) hi1 (h ▸ hj2)
    exact (Finset.disjoint_left.mp (hfib_disj (mem_univ i) (mem_univ j) hij)) hwi hwj
  have hW1_N : ∀ w ∈ W1, (G.neighborFinset w).erase z ⊆ S := fun w hw u hu => by
    have huz : u ≠ z := (mem_erase.mp hu).1
    have hwu : G.Adj w u := (G.mem_neighborFinset w u).mp (mem_erase.mp hu).2
    simp only [W1, mem_biUnion, I1, mem_filter, mem_univ, true_and] at hw
    obtain ⟨i, hi1, hwi⟩ := hw; obtain ⟨⟨hwz, hwS⟩, hfw⟩ := (mem_filter.mp hwi).2
    by_contra huS
    have hui : u ∈ fib i :=
      mem_filter.mpr ⟨mem_univ u, ⟨huz, huS⟩, (hno ⟨w, hwz, hwS⟩ ⟨u, huz, huS⟩ hwu).symm.trans hfw⟩
    have hle := card_le_card (insert_subset hwi (singleton_subset_iff.mpr hui))
    rw [card_pair hwu.ne] at hle; omega
  have hW1_miss_S : ∀ w ∈ W1, (S \ G.neighborFinset w).card ≤ a := fun w hw => by
    have hwz : w ≠ z := fun h => hzW1 (h ▸ hw)
    have h1 : (G.neighborFinset w).erase z ⊆ G.neighborFinset w ∩ S := fun u hu =>
      mem_inter.mpr ⟨(mem_erase.mp hu).2, hW1_N w hw hu⟩
    have h2 := card_le_card h1
    have h3 := hrest w hwz; rw [← G.card_neighborFinset_eq_degree] at h3
    have h4 : (G.neighborFinset w).card - 1 ≤ ((G.neighborFinset w).erase z).card := by
      by_cases hm : z ∈ G.neighborFinset w; rw [card_erase_of_mem hm]; rw [erase_eq_of_notMem hm]; omega
    rw [card_sdiff]; have hleS := card_le_card (inter_subset_right : G.neighborFinset w ∩ S ⊆ S); omega
  have hW1_miss_S_nz : ∀ w ∈ W1, ¬ G.Adj z w → (S \ G.neighborFinset w).card ≤ a - 1 := fun w hw hnz => by
    have hwz : w ≠ z := fun h => hzW1 (h ▸ hw)
    have h1 : G.neighborFinset w ⊆ G.neighborFinset w ∩ S := fun u hu =>
      mem_inter.mpr ⟨hu, hW1_N w hw (mem_erase.mpr ⟨fun huz => hnz (huz ▸ (G.mem_neighborFinset w u).mp hu).symm, hu⟩)⟩
    have h2 := card_le_card h1
    have h3 := hrest w hwz; rw [← G.card_neighborFinset_eq_degree] at h3
    rw [card_sdiff]; have hleS := card_le_card (inter_subset_right : G.neighborFinset w ∩ S ⊆ S); omega
  have hpart : ∀ v : V, v = z ∨ v ∈ S ∨ v ∈ W1 ∨ v ∈ R := fun v => by
    by_cases hvz : v = z; exact Or.inl hvz
    by_cases hvS : v ∈ S; exact Or.inr (Or.inl hvS)
    have hv_fib : v ∈ Finset.univ.biUnion fib := by
      rcases mem_union.mp (hunion_eq ▸ mem_univ v) with h1 | h2; exact h1
      exfalso; rcases mem_insert.mp h2 with rfl | hS; exact hvz rfl; exact hvS hS
    obtain ⟨i, _, hvi⟩ := mem_biUnion.mp hv_fib
    by_cases h1 : (fib i).card = 1
    · exact Or.inr (Or.inr (Or.inl (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, h1⟩, hvi⟩)))
    · have := hfib_ne i
      exact Or.inr (Or.inr (Or.inr (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, by omega⟩, hvi⟩)))
  have hR_miss_fib : ∀ i ∈ I2, ∀ r ∈ fib i, (S \ G.neighborFinset r).card ≤ a + ((fib i).card - 1) := fun i _ r hr => by
    obtain ⟨⟨hrz, hrS⟩, hfr⟩ := (mem_filter.mp hr).2
    have hsub : G.neighborFinset r ⊆ ((fib i).erase r) ∪ insert z (G.neighborFinset r ∩ S) := fun u hu => by
      have hru : G.Adj r u := (G.mem_neighborFinset r u).mp hu
      by_cases huz : u = z; exact mem_union_right _ (huz.symm ▸ mem_insert_self z _)
      by_cases huS : u ∈ S; exact mem_union_right _ (mem_insert_of_mem (mem_inter.mpr ⟨hu, huS⟩))
      exact mem_union_left _ (mem_erase.mpr ⟨hru.ne.symm, mem_filter.mpr ⟨mem_univ u, ⟨huz, huS⟩,
        (hno ⟨r, hrz, hrS⟩ ⟨u, huz, huS⟩ hru).symm.trans hfr⟩⟩)
    have hdeg := hrest r hrz; rw [← G.card_neighborFinset_eq_degree] at hdeg
    have h1 := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_insert_le _ _) _))
    rw [card_erase_of_mem hr] at h1
    have hSdiff : (S \ G.neighborFinset r).card = S.card - (G.neighborFinset r ∩ S).card := card_sdiff
    have hleS : (G.neighborFinset r ∩ S).card ≤ S.card := card_le_card inter_subset_right
    omega
  have hR_miss_fib_nz : ∀ i ∈ I2, ∀ r ∈ fib i, ¬ G.Adj z r → (S \ G.neighborFinset r).card ≤ a + ((fib i).card - 1) - 1 :=
    fun i _ r hr hnz => by
    obtain ⟨⟨hrz, hrS⟩, hfr⟩ := (mem_filter.mp hr).2
    have hsub : G.neighborFinset r ⊆ ((fib i).erase r) ∪ (G.neighborFinset r ∩ S) := fun u hu => by
      have hru : G.Adj r u := (G.mem_neighborFinset r u).mp hu
      by_cases huz : u = z; exact absurd (huz ▸ hru.symm) hnz
      by_cases huS : u ∈ S; exact mem_union_right _ (mem_inter.mpr ⟨hu, huS⟩)
      exact mem_union_left _ (mem_erase.mpr ⟨hru.ne.symm, mem_filter.mpr ⟨mem_univ u, ⟨huz, huS⟩,
        (hno ⟨r, hrz, hrS⟩ ⟨u, huz, huS⟩ hru).symm.trans hfr⟩⟩)
    have hdeg := hrest r hrz; rw [← G.card_neighborFinset_eq_degree] at hdeg
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_erase_of_mem hr] at h1
    have hSdiff : (S \ G.neighborFinset r).card = S.card - (G.neighborFinset r ∩ S).card := card_sdiff
    have hleS : (G.neighborFinset r ∩ S).card ≤ S.card := card_le_card inter_subset_right
    omega
  by_cases heven : Δ = 2 * a
  · have ha34 : a = 3 ∨ a = 4 := by omega
    have hR_empty : R = ∅ := card_eq_zero.mp (by omega)
    have hW1_eq : W1.card = 6 + a := by omega
    let Wz := W1.filter (fun w => G.Adj z w)
    let Wnz := W1.filter (fun w => ¬ G.Adj z w)
    have hW_disj : Disjoint Wz Wnz :=
      Finset.disjoint_left.mpr fun w h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
    have hW_un : Wz ∪ Wnz = W1 := by
      ext w; simp only [Wz, Wnz, mem_union, mem_filter]
      exact ⟨fun h => h.elim And.left And.left, fun hw => by by_cases h : G.Adj z w; exact Or.inl ⟨hw, h⟩; exact Or.inr ⟨hw, h⟩⟩
    have hWz_le5 : Wz.card ≤ 5 := by
      have hsub : Wz ⊆ G.neighborFinset z := fun w hw => (G.mem_neighborFinset z w).mpr (mem_filter.mp hw).2
      have hle := card_le_card hsub; rw [G.card_neighborFinset_eq_degree] at hle; omega
    have hW_split : Wz.card + Wnz.card = 6 + a := by
      rw [← card_union_of_disjoint hW_disj, hW_un, hW1_eq]
    have hWnz_ge : a + 1 ≤ Wnz.card := by omega
    have hA_eq_N : ∀ x ∈ Wnz, G.neighborFinset x ∩ S = G.neighborFinset x := fun x hx => by
      ext v; simp only [mem_inter, and_iff_left_iff_imp]; intro hv
      have hxz : ¬ G.Adj z x := (mem_filter.mp hx).2
      have hvz : v ≠ z := fun h => hxz (h ▸ (G.mem_neighborFinset x v).mp hv).symm
      exact hW1_N x (mem_filter.mp hx).1 (mem_erase.mpr ⟨hvz, hv⟩)
    have hpart_empty : ∀ v : V, v = z ∨ v ∈ S ∨ v ∈ W1 ∨ v ∈ (∅ : Finset V) := fun v => by
      rcases hpart v with h | h | h | h; exact Or.inl h; exact Or.inr (Or.inl h)
      exact Or.inr (Or.inr (Or.inl h)); rw [hR_empty] at h; exact absurd h (notMem_empty v)
    by_cases hbigA : ∃ x₀ ∈ Wnz, 7 ≤ (G.neighborFinset x₀ ∩ S).card
    · obtain ⟨x₀, hx₀Wnz, hx₀_7⟩ := hbigA
      let A := G.neighborFinset x₀ ∩ S
      have hx₀W1 : x₀ ∈ W1 := (mem_filter.mp hx₀Wnz).1
      have hx₀z : ¬ G.Adj z x₀ := (mem_filter.mp hx₀Wnz).2
      let Q := W1.erase x₀
      have hQz_sub : Q.filter (fun w => G.Adj z w) ⊆ Wz := fun w hw =>
        mem_filter.mpr ⟨(mem_erase.mp (mem_filter.mp hw).1).2, (mem_filter.mp hw).2⟩
      have hsum_lt : ∑ v ∈ Q, ((A \ G.neighborFinset v).powersetCard (a - 1)).card < (A.powersetCard (a - 1)).card := by
        let Qz := Q.filter (fun w => G.Adj z w)
        let Qnz := Q.filter (fun w => ¬ G.Adj z w)
        have hQ_disj : Disjoint Qz Qnz :=
          Finset.disjoint_left.mpr fun w h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
        have hQ_un : Qz ∪ Qnz = Q := by
          ext w; simp only [Qz, Qnz, mem_union, mem_filter]
          exact ⟨fun h => h.elim And.left And.left, fun hw => by by_cases h : G.Adj z w; exact Or.inl ⟨hw, h⟩; exact Or.inr ⟨hw, h⟩⟩
        have hQ_split : Qz.card + Qnz.card = 5 + a := by
          rw [← card_union_of_disjoint hQ_disj, hQ_un]; dsimp only [Q]; rw [card_erase_of_mem hx₀W1]; omega
        have hQz_le : Qz.card ≤ 5 := (card_le_card hQz_sub).trans hWz_le5
        have hch_a1 : Nat.choose a (a - 1) = a := by
          rw [← Nat.choose_symm (by omega : a - 1 ≤ a), show a - (a - 1) = 1 by omega, Nat.choose_one_right]
        rw [← hQ_un, sum_union hQ_disj, card_powersetCard]
        have h1 : ∑ v ∈ Qz, ((A \ G.neighborFinset v).powersetCard (a - 1)).card ≤ Qz.card * a := by
          calc ∑ v ∈ Qz, ((A \ G.neighborFinset v).powersetCard (a - 1)).card
              = ∑ v ∈ Qz, Nat.choose (A \ G.neighborFinset v).card (a - 1) := sum_congr rfl fun _ _ => card_powersetCard _ _
            _ ≤ ∑ _v ∈ Qz, Nat.choose a (a - 1) := sum_le_sum fun v hv => Nat.choose_le_choose _
                ((card_le_card (sdiff_subset_sdiff inter_subset_right Subset.rfl)).trans (hW1_miss_S v (mem_erase.mp (mem_filter.mp hv).1).2))
            _ = Qz.card * a := by rw [sum_const, smul_eq_mul, hch_a1]
        have h2 : ∑ v ∈ Qnz, ((A \ G.neighborFinset v).powersetCard (a - 1)).card ≤ Qnz.card := by
          calc ∑ v ∈ Qnz, ((A \ G.neighborFinset v).powersetCard (a - 1)).card
              = ∑ v ∈ Qnz, Nat.choose (A \ G.neighborFinset v).card (a - 1) := sum_congr rfl fun _ _ => card_powersetCard _ _
            _ ≤ ∑ _v ∈ Qnz, Nat.choose (a - 1) (a - 1) := sum_le_sum fun v hv => Nat.choose_le_choose _
                ((card_le_card (sdiff_subset_sdiff inter_subset_right Subset.rfl)).trans
                  (hW1_miss_S_nz v (mem_erase.mp (mem_filter.mp hv).1).2 (mem_filter.mp hv).2))
            _ = Qnz.card := by rw [sum_const, smul_eq_mul, Nat.choose_self, mul_one]
        have hch7 : Nat.choose 7 (a - 1) ≤ Nat.choose A.card (a - 1) := Nat.choose_le_choose _ hx₀_7
        have hineq : 6 * a < Nat.choose 7 (a - 1) := by rcases ha34 with rfl | rfl <;> decide
        have hmul : Qz.card * a + Qnz.card ≤ 6 * a := by
          have : Qz.card * a + Qnz.card = Qz.card * (a - 1) + (Qz.card + Qnz.card) := by
            cases a with | zero => omega | succ k => simp [Nat.mul_add]; omega
          rw [this, hQ_split]
          have : Qz.card * (a - 1) ≤ 5 * (a - 1) := Nat.mul_le_mul_right _ hQz_le
          omega
        omega
      obtain ⟨U, hUmem, hUdom⟩ := exists_zero_miss_powersetCard_s6 G A Q (a - 1) hsum_lt
      have hls := delZ_star_cds_of_dom G hConn z (by omega) ha1 (by omega : (a - 1) + 1 + a ≤ Δ) hn hrest
        S W1 ∅ hzW1 hpart_empty hScard hW1_N x₀ hx₀W1 hx₀z U hUmem fun v hv => by
          rcases mem_union.mp hv with hvQ | hvE; exact hUdom v hvQ; exact absurd hvE (notMem_empty v)
      norm_num at hls; linarith
    · push Not at hbigA
      have hdegA_6 : ∀ x ∈ Wnz, (G.neighborFinset x ∩ S).card = 6 := fun x hx => by
        have h1 := hbigA x hx
        have h2 : 6 ≤ (G.neighborFinset x ∩ S).card := by
          rw [hA_eq_N x hx, G.card_neighborFinset_eq_degree]
          exact hrest x (fun h => hzW1 (h ▸ (mem_filter.mp hx).1))
        omega
      by_cases hdiffA : ∃ x₀ ∈ Wnz, ∃ x₁ ∈ Wnz, G.neighborFinset x₀ ∩ S ≠ G.neighborFinset x₁ ∩ S
      · obtain ⟨x₀, hx₀Wnz, x₁, hx₁Wnz, hneA⟩ := hdiffA
        let A₀ := G.neighborFinset x₀ ∩ S
        let A₁ := G.neighborFinset x₁ ∩ S
        have hA₀6 : A₀.card = 6 := hdegA_6 x₀ hx₀Wnz
        have hA₁6 : A₁.card = 6 := hdegA_6 x₁ hx₁Wnz
        let P := A₀.powersetCard (a - 1) ∪ A₁.powersetCard (a - 1)
        have hP_card : (if a = 3 then 20 else 30) ≤ P.card := by
          have hinter_le : (A₀ ∩ A₁).card ≤ 5 := by
            by_contra h6
            have hsub0 : A₀.card ≤ (A₀ ∩ A₁).card := by omega
            have hsub1 : A₁.card ≤ (A₀ ∩ A₁).card := by omega
            have heq0 : A₀ ∩ A₁ = A₀ := eq_of_subset_of_card_le inter_subset_left hsub0
            have heq1 : A₀ ∩ A₁ = A₁ := eq_of_subset_of_card_le inter_subset_right hsub1
            exact hneA (heq0.symm.trans heq1)
          have hdj_eq : A₀.powersetCard (a - 1) ∩ A₁.powersetCard (a - 1) = (A₀ ∩ A₁).powersetCard (a - 1) := by
            ext U; simp only [mem_inter, mem_powersetCard, subset_inter_iff]; tauto
          have hadd := card_union_add_card_inter (A₀.powersetCard (a - 1)) (A₁.powersetCard (a - 1))
          rw [hdj_eq, card_powersetCard, card_powersetCard, card_powersetCard, hA₀6, hA₁6] at hadd
          rcases ha34 with rfl | rfl
          · have hch5 : Nat.choose (A₀ ∩ A₁).card 2 ≤ Nat.choose 5 2 := Nat.choose_le_choose 2 hinter_le
            dsimp only [P] at hadd ⊢
            norm_num at hadd ⊢
            have h1 : Nat.choose 6 2 = 15 := by decide
            have h2 : Nat.choose 5 2 = 10 := by decide
            rw [h1] at hadd; rw [h2] at hch5
            omega
          · have hch5 : Nat.choose (A₀ ∩ A₁).card 3 ≤ Nat.choose 5 3 := Nat.choose_le_choose 3 hinter_le
            dsimp only [P] at hadd ⊢
            norm_num at hadd ⊢
            have h1 : Nat.choose 6 3 = 20 := by decide
            have h2 : Nat.choose 5 3 = 10 := by decide
            rw [h1] at hadd; rw [h2] at hch5
            omega
        have hsum_bad : ∑ U ∈ P, (W1.filter (fun v => ∀ w ∈ U, ¬ G.Adj w v)).card ≤ 6 * a + 1 := by
          have h1 : ∀ U ∈ P, (W1.filter (fun v => ∀ w ∈ U, ¬ G.Adj w v)).card =
              ∑ v ∈ W1, if ∀ w ∈ U, ¬ G.Adj w v then 1 else 0 := fun U _ => by rw [card_filter]
          rw [sum_congr rfl h1, sum_comm]
          have hstep1 : ∑ v ∈ W1, ∑ U ∈ P, (if ∀ w ∈ U, ¬ G.Adj w v then 1 else 0) ≤
              ∑ v ∈ W1, ((S \ G.neighborFinset v).powersetCard (a - 1)).card := by
            refine sum_le_sum fun v _ => ?_
            rw [← card_filter]
            refine card_le_card fun U hU => ?_
            have hUP := (mem_filter.mp hU).1
            have hnoU := (mem_filter.mp hU).2
            have hUS : U ⊆ S := by
              rcases mem_union.mp hUP with h0 | h1'
              · exact (mem_powersetCard.mp h0).1.trans inter_subset_right
              · exact (mem_powersetCard.mp h1').1.trans inter_subset_right
            have hUc : U.card = a - 1 := by
              rcases mem_union.mp hUP with h0 | h1'
              · exact (mem_powersetCard.mp h0).2
              · exact (mem_powersetCard.mp h1').2
            exact mem_powersetCard.mpr ⟨fun w hw => mem_sdiff.mpr ⟨hUS hw, fun h => hnoU w hw ((G.mem_neighborFinset v w).mp h).symm⟩, hUc⟩
          have hstep2 : ∑ v ∈ W1, ((S \ G.neighborFinset v).powersetCard (a - 1)).card =
              ∑ v ∈ W1, Nat.choose (S \ G.neighborFinset v).card (a - 1) := sum_congr rfl fun _ _ => card_powersetCard _ _
          have hch_a1 : Nat.choose a (a - 1) = a := by
            rw [← Nat.choose_symm (by omega : a - 1 ≤ a), show a - (a - 1) = 1 by omega, Nat.choose_one_right]
          have hz_part : ∑ v ∈ Wz, Nat.choose (S \ G.neighborFinset v).card (a - 1) ≤ Wz.card * a := by
            calc _ ≤ ∑ _v ∈ Wz, Nat.choose a (a - 1) :=
                  sum_le_sum fun v hv => Nat.choose_le_choose _ (hW1_miss_S v (mem_filter.mp hv).1)
              _ = Wz.card * a := by rw [sum_const, smul_eq_mul, hch_a1]
          have hnz_part : ∑ v ∈ Wnz, Nat.choose (S \ G.neighborFinset v).card (a - 1) ≤ Wnz.card := by
            calc _ ≤ ∑ _v ∈ Wnz, Nat.choose (a - 1) (a - 1) :=
                  sum_le_sum fun v hv => Nat.choose_le_choose _ (hW1_miss_S_nz v (mem_filter.mp hv).1 (mem_filter.mp hv).2)
              _ = Wnz.card := by rw [sum_const, smul_eq_mul, Nat.choose_self, mul_one]
          have hbound : Wz.card * a + Wnz.card ≤ 6 * a + 1 := by
            have hmul_eq : Wz.card * a + Wnz.card = Wz.card * (a - 1) + (Wz.card + Wnz.card) := by
              cases a with | zero => omega | succ k => simp [Nat.mul_add]; omega
            have hmul_le : Wz.card * (a - 1) ≤ 5 * (a - 1) := Nat.mul_le_mul_right _ hWz_le5
            omega
          rw [hstep2, ← hW_un, sum_union hW_disj] at hstep1
          calc ∑ v ∈ W1, ∑ U ∈ P, (if ∀ w ∈ U, ¬ G.Adj w v then 1 else 0)
              = (∑ v ∈ Wz, ∑ U ∈ P, (if ∀ w ∈ U, ¬ G.Adj w v then 1 else 0)) +
                  (∑ v ∈ Wnz, ∑ U ∈ P, (if ∀ w ∈ U, ¬ G.Adj w v then 1 else 0)) := by
                  rw [← hW_un, sum_union hW_disj]
            _ ≤ ∑ v ∈ Wz ∪ Wnz, Nat.choose (S \ G.neighborFinset v).card (a - 1) := hstep1
            _ = (∑ v ∈ Wz, Nat.choose (S \ G.neighborFinset v).card (a - 1)) +
                  (∑ v ∈ Wnz, Nat.choose (S \ G.neighborFinset v).card (a - 1)) := by
                  rw [sum_union hW_disj]
            _ ≤ Wz.card * a + Wnz.card := add_le_add hz_part hnz_part
            _ ≤ 6 * a + 1 := hbound
        have hlt_P : ∑ U ∈ P, (W1.filter (fun v => ∀ w ∈ U, ¬ G.Adj w v)).card < P.card := by
          rcases ha34 with rfl | rfl
          · rw [if_pos rfl] at hP_card; omega
          · rw [if_neg (by omega)] at hP_card; omega
        obtain ⟨U, hUP, hUdom⟩ : ∃ U ∈ P, ∀ v ∈ W1, ∃ w ∈ U, G.Adj w v := by
          by_contra hall; push Not at hall
          have hge : P.card ≤ ∑ U ∈ P, (W1.filter (fun v => ∀ w ∈ U, ¬ G.Adj w v)).card := by
            calc P.card = ∑ _U ∈ P, 1 := by simp
              _ ≤ _ := sum_le_sum fun U hU => by obtain ⟨v, hv, hvno⟩ := hall U hU; exact card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, hvno⟩⟩
          omega
        rcases mem_union.mp hUP with hU0 | hU1
        · have hls := delZ_star_cds_of_dom G hConn z (by omega) ha1 (by omega : (a - 1) + 1 + a ≤ Δ) hn hrest
            S W1 ∅ hzW1 hpart_empty hScard hW1_N x₀ (mem_filter.mp hx₀Wnz).1 (mem_filter.mp hx₀Wnz).2 U hU0
            fun v hv => by rcases mem_union.mp hv with hvW | hvE; exact hUdom v (mem_erase.mp hvW).2; exact absurd hvE (notMem_empty v)
          norm_num at hls; linarith
        · have hls := delZ_star_cds_of_dom G hConn z (by omega) ha1 (by omega : (a - 1) + 1 + a ≤ Δ) hn hrest
            S W1 ∅ hzW1 hpart_empty hScard hW1_N x₁ (mem_filter.mp hx₁Wnz).1 (mem_filter.mp hx₁Wnz).2 U hU1
            fun v hv => by rcases mem_union.mp hv with hvW | hvE; exact hUdom v (mem_erase.mp hvW).2; exact absurd hvE (notMem_empty v)
          norm_num at hls; linarith
      · push Not at hdiffA
        obtain ⟨x₀, hx₀Wnz⟩ := card_pos.mp (by omega : 0 < Wnz.card)
        let A := G.neighborFinset x₀ ∩ S
        have hA_card : A.card = 6 := hdegA_6 x₀ hx₀Wnz
        have hU_Wnz_dom : ∀ U ∈ A.powersetCard (a - 1), ∀ v ∈ Wnz, ∃ w ∈ U, G.Adj w v := by
          intro U hU v hv
          obtain ⟨hUA, hUcard⟩ := mem_powersetCard.mp hU
          obtain ⟨w, hwU⟩ := card_pos.mp (by omega : 0 < U.card)
          have hwA : w ∈ A := hUA hwU
          have hwAv : w ∈ G.neighborFinset v ∩ S := by rw [hdiffA v hv x₀ hx₀Wnz]; exact hwA
          exact ⟨w, hwU, ((G.mem_neighborFinset v w).mp (mem_inter.mp hwAv).1).symm⟩
        have hex_U_Wz : ∃ U ∈ A.powersetCard (a - 1), ∀ v ∈ Wz, ∃ w ∈ U, G.Adj w v := by
          by_contra hall; push Not at hall
          have hcov_all : Wz.biUnion (fun w => (A \ G.neighborFinset w).powersetCard (a - 1)) = A.powersetCard (a - 1) := by
            refine eq_of_subset_of_card_le (biUnion_subset.mpr fun w _ => powersetCard_mono sdiff_subset) ?_
            refine card_le_card fun U hU => ?_
            obtain ⟨w, hwWz, hwno⟩ := hall U hU
            obtain ⟨hUA, hUc⟩ := mem_powersetCard.mp hU
            exact mem_biUnion.mpr ⟨w, hwWz, mem_powersetCard.mpr ⟨fun t ht => mem_sdiff.mpr ⟨hUA ht,
              fun hm => hwno t ht ((G.mem_neighborFinset w t).mp hm).symm⟩, hUc⟩⟩
          have hWz_missA : ∀ w ∈ Wz, (A \ G.neighborFinset w).card ≤ a := fun w hw =>
            (card_le_card (sdiff_subset_sdiff inter_subset_right Subset.rfl)).trans (hW1_miss_S w (mem_filter.mp hw).1)
          have hch_a1 : Nat.choose a (a - 1) = a := by
            rw [← Nat.choose_symm (by omega : a - 1 ≤ a), show a - (a - 1) = 1 by omega, Nat.choose_one_right]
          have hW_card_le : ∀ w ∈ Wz, ((A \ G.neighborFinset w).powersetCard (a - 1)).card ≤ a := fun w hw => by
            rw [card_powersetCard]; exact (Nat.choose_le_choose _ (hWz_missA w hw)).trans (le_of_eq hch_a1)
          have hA_ps_card : (A.powersetCard (a - 1)).card = 5 * a := by
            rw [card_powersetCard, hA_card]; rcases ha34 with rfl | rfl <;> decide
          have hcard_eq_sum : (A.powersetCard (a - 1)).card ≤ ∑ w ∈ Wz, ((A \ G.neighborFinset w).powersetCard (a - 1)).card := by
            rw [← hcov_all]; exact card_biUnion_le
          have hWz_eq5 : Wz.card = 5 := by
            have h1 : ∑ w ∈ Wz, ((A \ G.neighborFinset w).powersetCard (a - 1)).card ≤ Wz.card * a := by
              calc _ ≤ ∑ _w ∈ Wz, a := sum_le_sum hW_card_le
                _ = Wz.card * a := by simp
            have h2 : 5 * a ≤ Wz.card * a := by linarith
            have h3 : 5 ≤ Wz.card := Nat.le_of_mul_le_mul_right h2 (by omega)
            omega
          have hW_card_eq : ∀ w ∈ Wz, ((A \ G.neighborFinset w).powersetCard (a - 1)).card = a := fun w hw => by
            by_contra hne
            have hlt : ((A \ G.neighborFinset w).powersetCard (a - 1)).card ≤ a - 1 := by have := hW_card_le w hw; omega
            have hsplit := add_sum_erase Wz (fun t => ((A \ G.neighborFinset t).powersetCard (a - 1)).card) hw
            have hrest : ∑ t ∈ Wz.erase w, ((A \ G.neighborFinset t).powersetCard (a - 1)).card ≤ 4 * a := by
              calc _ ≤ ∑ _t ∈ Wz.erase w, a := sum_le_sum fun t ht => hW_card_le t (mem_of_mem_erase ht)
                _ = (Wz.erase w).card * a := by simp
                _ = 4 * a := by rw [card_erase_of_mem hw, hWz_eq5]
            have hsum_le : (A.powersetCard (a - 1)).card ≤
                ((A \ G.neighborFinset w).powersetCard (a - 1)).card + 4 * a := by
              calc (A.powersetCard (a - 1)).card ≤ ∑ x ∈ Wz, ((A \ G.neighborFinset x).powersetCard (a - 1)).card := hcard_eq_sum
                _ = ((A \ G.neighborFinset w).powersetCard (a - 1)).card +
                    ∑ x ∈ Wz.erase w, ((A \ G.neighborFinset x).powersetCard (a - 1)).card := hsplit.symm
                _ ≤ ((A \ G.neighborFinset w).powersetCard (a - 1)).card + 4 * a := Nat.add_le_add_left hrest _
            rw [hA_ps_card] at hsum_le
            omega
          have hW_miss_eq : ∀ w ∈ Wz, (A \ G.neighborFinset w).card = a := fun w hw => by
            have h1 := hWz_missA w hw; have h2 := hW_card_eq w hw; rw [card_powersetCard] at h2
            by_contra hne
            have hle : (A \ G.neighborFinset w).card ≤ a - 1 := by omega
            have hch := Nat.choose_le_choose (a - 1) hle
            rw [Nat.choose_self] at hch; omega
          have hdisj_Wz : ∀ w1 ∈ Wz, ∀ w2 ∈ Wz, w1 ≠ w2 →
              Disjoint ((A \ G.neighborFinset w1).powersetCard (a - 1)) ((A \ G.neighborFinset w2).powersetCard (a - 1)) := by
            intro w1 hw1 w2 hw2 hne
            rw [Finset.disjoint_left]; intro U hU1 hU2
            let fW := fun w => (A \ G.neighborFinset w).powersetCard (a - 1)
            have hun : fW w1 ∪ fW w2 = (Wz.filter (fun w => w = w1 ∨ w = w2)).biUnion fW := by
              ext x; simp [fW, mem_union, mem_biUnion, mem_filter]
              exact ⟨fun h => h.elim (fun h1 => ⟨w1, ⟨hw1, Or.inl rfl⟩, h1⟩) (fun h2 => ⟨w2, ⟨hw2, Or.inr rfl⟩, h2⟩),
                fun ⟨w, ⟨_, hww⟩, hx⟩ => hww.elim (fun e => Or.inl (e ▸ hx)) (fun e => Or.inr (e ▸ hx))⟩
            have hcov2 : Wz.biUnion fW = (fW w1 ∪ fW w2) ∪ ((Wz.erase w1).erase w2).biUnion fW := by
              ext x; simp only [mem_union, mem_biUnion, mem_erase]
              constructor
              · rintro ⟨w, hw, hx⟩
                by_cases h1 : w = w1; exact Or.inl (Or.inl (h1 ▸ hx))
                by_cases h2 : w = w2; exact Or.inl (Or.inr (h2 ▸ hx))
                exact Or.inr ⟨w, ⟨h2, h1, hw⟩, hx⟩
              · rintro ((hx | hx) | ⟨w, ⟨_, _, hw⟩, hx⟩)
                · exact ⟨w1, hw1, hx⟩
                · exact ⟨w2, hw2, hx⟩
                · exact ⟨w, hw, hx⟩
            have hle_tot : (Wz.biUnion fW).card ≤ (fW w1 ∪ fW w2).card + (((Wz.erase w1).erase w2).biUnion fW).card := by
              rw [hcov2]; exact card_union_le _ _
            have hle12 : (fW w1 ∪ fW w2).card ≤ (fW w1).card + (fW w2).card - 1 := by
              have hadd := card_union_add_card_inter (fW w1) (fW w2)
              have hinter : 1 ≤ (fW w1 ∩ fW w2).card := card_pos.mpr ⟨U, mem_inter.mpr ⟨hU1, hU2⟩⟩
              omega
            have hle_rest : (((Wz.erase w1).erase w2).biUnion fW).card ≤ (((Wz.erase w1).erase w2).card) * a := by
              calc _ ≤ ∑ w ∈ (Wz.erase w1).erase w2, (fW w).card := card_biUnion_le
                _ ≤ ∑ _w ∈ (Wz.erase w1).erase w2, a := sum_le_sum fun w hw => hW_card_le w (mem_of_mem_erase (mem_of_mem_erase hw))
                _ = ((Wz.erase w1).erase w2).card * a := by simp
            rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm, hw2⟩), card_erase_of_mem hw1, hWz_eq5] at hle_rest
            have hc1 : (fW w1).card = a := hW_card_eq w1 hw1
            have hc2 : (fW w2).card = a := hW_card_eq w2 hw2
            rw [show Wz.biUnion fW = A.powersetCard (a - 1) from hcov_all, hA_ps_card] at hle_tot
            omega
          rcases ha34 with rfl | rfl
          · obtain ⟨u₀, hu₀A⟩ := card_pos.mp (by omega : 0 < A.card)
            let Wmiss := Wz.filter (fun w => u₀ ∈ A \ G.neighborFinset w)
            let Sw : V → Finset V := fun w => (A \ G.neighborFinset w).erase u₀
            have hSw_card : ∀ w ∈ Wmiss, (Sw w).card = 2 := fun w hw => by
              have hwWz := (mem_filter.mp hw).1; have hu := (mem_filter.mp hw).2
              dsimp only [Sw]; rw [card_erase_of_mem hu, hW_miss_eq w hwWz]
            have hSw_disj : Set.PairwiseDisjoint (Wmiss : Set V) Sw := fun w1 hw1 w2 hw2 hne => by
              change Disjoint (Sw w1) (Sw w2); rw [Finset.disjoint_left]; intro v hv1 hv2
              have hvne : v ≠ u₀ := (mem_erase.mp hv1).1
              have hsub1 : ({u₀, v} : Finset V) ∈ (A \ G.neighborFinset w1).powersetCard 2 :=
                mem_powersetCard.mpr ⟨insert_subset (mem_filter.mp hw1).2 (singleton_subset_iff.mpr (mem_erase.mp hv1).2),
                  card_pair hvne.symm⟩
              have hsub2 : ({u₀, v} : Finset V) ∈ (A \ G.neighborFinset w2).powersetCard 2 :=
                mem_powersetCard.mpr ⟨insert_subset (mem_filter.mp hw2).2 (singleton_subset_iff.mpr (mem_erase.mp hv2).2),
                  card_pair hvne.symm⟩
              exact (Finset.disjoint_left.mp (hdisj_Wz w1 (mem_filter.mp hw1).1 w2 (mem_filter.mp hw2).1 hne)) hsub1 hsub2
            have hSw_un : Wmiss.biUnion Sw = A.erase u₀ := by
              refine eq_of_subset_of_card_le (biUnion_subset.mpr fun w _ => fun x hx =>
                mem_erase.mpr ⟨(mem_erase.mp hx).1, sdiff_subset ((erase_subset u₀ _) hx)⟩) ?_
              refine card_le_card fun v hv => ?_
              have hvne : v ≠ u₀ := (mem_erase.mp hv).1; have hvA : v ∈ A := (mem_erase.mp hv).2
              have hpair : ({u₀, v} : Finset V) ∈ A.powersetCard 2 :=
                mem_powersetCard.mpr ⟨insert_subset hu₀A (singleton_subset_iff.mpr hvA), card_pair hvne.symm⟩
              rw [← hcov_all] at hpair
              obtain ⟨w, hwWz, hw_pair⟩ := mem_biUnion.mp hpair
              have hw_sub := (mem_powersetCard.mp hw_pair).1
              exact mem_biUnion.mpr ⟨w, mem_filter.mpr ⟨hwWz, hw_sub (mem_insert_self _ _)⟩,
                mem_erase.mpr ⟨hvne, hw_sub (mem_insert_of_mem (mem_singleton_self _))⟩⟩
            have h5 : (A.erase u₀).card = 5 := by rw [card_erase_of_mem hu₀A, hA_card]
            have h2m : (Wmiss.biUnion Sw).card = 2 * Wmiss.card := by
              rw [card_biUnion hSw_disj]
              calc ∑ w ∈ Wmiss, (Sw w).card = ∑ _w ∈ Wmiss, 2 := sum_congr rfl hSw_card
                _ = 2 * Wmiss.card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
            rw [hSw_un] at h2m; omega
          · let Ew : V → Finset V := fun w => A \ (A \ G.neighborFinset w)
            have hEw_card : ∀ w ∈ Wz, (Ew w).card = 2 := fun w hw => by
              have hsub : A \ G.neighborFinset w ⊆ A := sdiff_subset
              have h1 : (Ew w).card = A.card - (A \ G.neighborFinset w).card := by
                dsimp only [Ew]; rw [card_sdiff, inter_eq_left.mpr hsub]
              rw [h1, hA_card, hW_miss_eq w hw]
            have hEw_disj : Set.PairwiseDisjoint (Wz : Set V) Ew := fun w1 hw1 w2 hw2 hne => by
              change Disjoint (Ew w1) (Ew w2); rw [Finset.disjoint_left]; intro x hx1 hx2
              let B1 := A \ G.neighborFinset w1
              let B2 := A \ G.neighborFinset w2
              have hxA : x ∈ A := (mem_sdiff.mp hx1).1
              have hxNB1 : x ∉ B1 := (mem_sdiff.mp hx1).2
              have hxNB2 : x ∉ B2 := (mem_sdiff.mp hx2).2
              have hsub : B1 ∪ B2 ⊆ A.erase x := union_subset
                (fun y hy => mem_erase.mpr ⟨fun h => hxNB1 (h ▸ hy), sdiff_subset hy⟩)
                (fun y hy => mem_erase.mpr ⟨fun h => hxNB2 (h ▸ hy), sdiff_subset hy⟩)
              have hle := card_le_card hsub; rw [card_erase_of_mem hxA, hA_card] at hle
              have hadd := card_union_add_card_inter B1 B2
              have hB1 : B1.card = 4 := hW_miss_eq w1 hw1
              have hB2 : B2.card = 4 := hW_miss_eq w2 hw2
              have hinter3 : 3 ≤ (B1 ∩ B2).card := by omega
              obtain ⟨U, hUsub, hU3⟩ := exists_subset_card_eq hinter3
              have hU1 : U ∈ B1.powersetCard 3 := mem_powersetCard.mpr ⟨hUsub.trans inter_subset_left, hU3⟩
              have hU2 : U ∈ B2.powersetCard 3 := mem_powersetCard.mpr ⟨hUsub.trans inter_subset_right, hU3⟩
              exact (Finset.disjoint_left.mp (hdisj_Wz w1 hw1 w2 hw2 hne)) hU1 hU2
            have hsubA : Wz.biUnion Ew ⊆ A := biUnion_subset.mpr fun w _ => sdiff_subset
            have hleA := card_le_card hsubA
            rw [card_biUnion hEw_disj] at hleA
            have h10 : ∑ w ∈ Wz, (Ew w).card = 10 := by
              calc ∑ w ∈ Wz, (Ew w).card = ∑ _w ∈ Wz, 2 := sum_congr rfl hEw_card
                _ = 2 * Wz.card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
                _ = 10 := by rw [hWz_eq5]
            linarith
        obtain ⟨U, hUmem, hU_Wz⟩ := hex_U_Wz
        have hls := delZ_star_cds_of_dom G hConn z (by omega) ha1 (by omega : (a - 1) + 1 + a ≤ Δ) hn hrest
          S W1 ∅ hzW1 hpart_empty hScard hW1_N x₀ (mem_filter.mp hx₀Wnz).1 (mem_filter.mp hx₀Wnz).2 U hUmem
          fun v hv => by
            rcases mem_union.mp hv with hvW | hvE
            · have hvW1 := (mem_erase.mp hvW).2
              by_cases hvz : G.Adj z v
              · exact hU_Wz v (mem_filter.mpr ⟨hvW1, hvz⟩)
              · exact hU_Wnz_dom U hUmem v (mem_filter.mpr ⟨hvW1, hvz⟩)
            · exact absurd hvE (notMem_empty v)
        norm_num at hls; linarith
  · by_cases hodd : Δ = 2 * a + 1
    · have ha2 : 2 ≤ a := by omega
      have hI2_card : I2.card = 1 := by
        have hR_eq : R.card = I2.card + 1 := by omega
        rcases Nat.eq_zero_or_pos I2.card with h0 | hpos
        · have hempty : I2 = ∅ := card_eq_zero.mp h0
          have hz : R = ∅ := by dsimp only [R]; rw [hempty, biUnion_empty]
          rw [hz] at hR_eq; simp only [card_empty] at hR_eq; omega
        · omega
      have hR_card : R.card = 2 := by omega
      have hW1_eq : W1.card = 6 + a - 1 := by omega
      obtain ⟨i0, hi0⟩ := card_eq_one.mp hI2_card
      have hR_eq_fib : R = fib i0 := by dsimp only [R]; rw [hi0, singleton_biUnion]
      have hR_miss : ∀ r ∈ R, (S \ G.neighborFinset r).card ≤ a + 1 := fun r hr => by
        have h1 := hR_miss_fib i0 (hi0 ▸ mem_singleton_self i0) r (hR_eq_fib ▸ hr)
        have hfib2 : (fib i0).card = 2 := by rw [← hR_eq_fib]; exact hR_card
        omega
      have hineq : 6 + 3 * a < Nat.choose 6 a := by
        have ha23 : a = 2 ∨ a = 3 := by omega
        rcases ha23 with rfl | rfl <;> decide
      have hn' : Fintype.card V = 2 * 6 + (2 * a + 1) := by rw [← hodd]; exact hn
      have hls := delZ_tight_odd_star_close G hConn z (by omega) ha2 hineq hn' hrest hdz
        S W1 R hzW1 hdisj_W1R hpart hScard hW1_eq hR_card hW1_N hR_miss
      norm_num at hls
      have hLs' : (Ls G : ℝ) < 12 := by exact_mod_cast hLs
      linarith
    · have hwide : 2 * a + 2 ≤ Δ := by omega
      have ha_le3 : a ≤ 3 := by omega
      have hI2_ne : I2.Nonempty := card_pos.mp (by
        by_contra h0; have he : I2 = ∅ := card_eq_zero.mp (by omega)
        have : ∑ i ∈ I2, ((fib i).card - 1) = 0 := by rw [he, sum_empty]
        omega)
      have hclose_wide_star : ∀ (x₀ : V), x₀ ∈ W1 → ¬ G.Adj z x₀ →
          ∀ (u m : ℕ), u + 1 + a + m ≤ Δ →
          ∑ v ∈ (W1.erase x₀) ∪ R, (((G.neighborFinset x₀ ∩ S) \ G.neighborFinset v).powersetCard u).card <
            (m + 1) * ((G.neighborFinset x₀ ∩ S).powersetCard u).card → False := by
        intro x₀ hx₀W1 hx₀z u m hbud hsum_lt
        let A := G.neighborFinset x₀ ∩ S
        have hA_eq : A = G.neighborFinset x₀ := by
          ext v; simp only [A, mem_inter, and_iff_left_iff_imp]; intro hv
          have hvz : v ≠ z := fun h => hx₀z (h ▸ (G.mem_neighborFinset x₀ v).mp hv).symm
          exact hW1_N x₀ hx₀W1 (mem_erase.mpr ⟨hvz, hv⟩)
        have hA_card : 6 ≤ A.card := by
          rw [hA_eq, G.card_neighborFinset_eq_degree]; exact hrest x₀ (fun h => hzW1 (h ▸ hx₀W1))
        let M := S \ A
        have hM_card : M.card ≤ a - 1 := by
          have h1 : M.card = S.card - A.card := by dsimp only [M]; rw [card_sdiff, inter_eq_left.mpr inter_subset_right]
          have h2 : A.card ≤ S.card := card_le_card inter_subset_right
          omega
        obtain ⟨U, hUmem, hUm⟩ := exists_lt_miss_powersetCard_s6 G A ((W1.erase x₀) ∪ R) u (m + 1) hsum_lt
        obtain ⟨hUA, _⟩ := mem_powersetCard.mp hUmem
        let D := insert x₀ U
        have hD_card : D.card ≤ u + 1 := (card_insert_le x₀ U).trans (by omega)
        have hD_conn : (G.induce (D : Set V)).Connected :=
          connected_insert_star G x₀ U fun w hw => (G.mem_neighborFinset x₀ w).mp (mem_inter.mp (hUA hw)).1
        let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
        let Qmiss := ((W1.erase x₀) ∪ R).filter (fun v => ∀ w ∈ U, ¬ G.Adj w v)
        have hUncov_sub : Uncov ⊆ insert z M ∪ Qmiss := fun v hv => by
          have hvnotD : v ∉ D := (mem_sdiff.mp (mem_filter.mp hv).1).2
          have hvno := (mem_filter.mp hv).2
          rcases hpart v with rfl | hvS | hvW1 | hvR
          · exact mem_union_left _ (mem_insert_self _ _)
          · exact mem_union_left _ (mem_insert_of_mem (mem_sdiff.mpr ⟨hvS, fun h =>
              hvno x₀ (mem_insert_self _ _) ((G.mem_neighborFinset x₀ v).mp (mem_inter.mp h).1)⟩))
          · exact mem_union_right _ (mem_filter.mpr ⟨mem_union_left _ (mem_erase.mpr ⟨fun h => hvnotD (h ▸ mem_insert_self _ _), hvW1⟩),
              fun w hw => hvno w (mem_insert_of_mem hw)⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨mem_union_right _ hvR, fun w hw => hvno w (mem_insert_of_mem hw)⟩)
        have hUncov_le : Uncov.card ≤ a + m := by
          have hQmiss_le : Qmiss.card ≤ m := by
            have hQmiss_lt : Qmiss.card < m + 1 := hUm
            omega
          have hM_le : (insert z M).card ≤ a := by
            have h1 := card_insert_le z M
            have hM := hM_card
            omega
          calc Uncov.card ≤ (insert z M ∪ Qmiss).card := card_le_card hUncov_sub
            _ ≤ (insert z M).card + Qmiss.card := card_union_le _ _
            _ ≤ a + m := Nat.add_le_add hM_le hQmiss_le
        have habs := cds_absorption G hConn D ⟨x₀, mem_insert_self _ _⟩ hD_conn
        have h12 : 12 ≤ Fintype.card V - D.card - Uncov.card := by dsimp only [D] at *; omega
        have h12r : (12 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h12
        push_cast at h12r; linarith
      by_cases hnonadj : ∃ x₀ ∈ W1, ¬ G.Adj z x₀
      · obtain ⟨x₀, hx₀W1, hx₀z⟩ := hnonadj
        let A := G.neighborFinset x₀ ∩ S
        have hA_eq : A = G.neighborFinset x₀ := by
          ext v; simp only [A, mem_inter, and_iff_left_iff_imp]; intro hv
          have hvz : v ≠ z := fun h => hx₀z (h ▸ (G.mem_neighborFinset x₀ v).mp hv).symm
          exact hW1_N x₀ hx₀W1 (mem_erase.mpr ⟨hvz, hv⟩)
        have hA_card : 6 ≤ A.card := by
          rw [hA_eq, G.card_neighborFinset_eq_degree]; exact hrest x₀ (fun h => hzW1 (h ▸ hx₀W1))
        let M := S \ A
        have hM_card : M.card ≤ a - 1 := by
          have h1 : M.card = S.card - A.card := by dsimp only [M]; rw [card_sdiff, inter_eq_left.mpr inter_subset_right]
          have h2 : A.card ≤ S.card := card_le_card inter_subset_right
          omega
        have hQ_dj : Disjoint (W1.erase x₀) R := hdisj_W1R.mono_left (erase_subset _ _)
        by_cases ha3 : a = 3
        · have hΔ8 : Δ = 8 := by omega
          have hI2_12 : I2.card = 1 ∨ I2.card = 2 := by
            have hsum2 : ∑ i ∈ I2, ((fib i).card - 1) = 2 := by omega
            have hterms : ∀ i ∈ I2, 1 ≤ (fib i).card - 1 := fun i hi => by
              have := (mem_filter.mp hi).2; omega
            have hleI : ∑ i ∈ I2, 1 ≤ ∑ i ∈ I2, ((fib i).card - 1) := sum_le_sum hterms
            rw [sum_const, smul_eq_mul, mul_one] at hleI
            have hI2le2 : I2.card ≤ 2 := by omega
            have hI2pos : 1 ≤ I2.card := card_pos.mpr hI2_ne
            omega
          have hsum_lt : ∑ v ∈ (W1.erase x₀) ∪ R, ((A \ G.neighborFinset v).powersetCard 3).card <
              2 * (A.powersetCard 3).card := by
            rw [sum_union hQ_dj, card_powersetCard]
            have hW_ub : ∑ v ∈ W1.erase x₀, ((A \ G.neighborFinset v).powersetCard 3).card ≤ 5 := by
              let Q := W1.erase x₀
              let Qz := Q.filter (fun w => G.Adj z w)
              let Qnz := Q.filter (fun w => ¬ G.Adj z w)
              have hQd : Disjoint Qz Qnz := Finset.disjoint_left.mpr fun w h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
              have hQu : Qz ∪ Qnz = Q := by
                ext w; simp only [Qz, Qnz, mem_union, mem_filter]
                exact ⟨fun h => h.elim And.left And.left, fun hw => by by_cases h : G.Adj z w; exact Or.inl ⟨hw, h⟩; exact Or.inr ⟨hw, h⟩⟩
              have hQz_le : Qz.card ≤ 5 := by
                have hsub : Qz ⊆ G.neighborFinset z := fun w hw => (G.mem_neighborFinset z w).mpr (mem_filter.mp hw).2
                have := card_le_card hsub; rw [G.card_neighborFinset_eq_degree] at this; omega
              change ∑ v ∈ Q, ((A \ G.neighborFinset v).powersetCard 3).card ≤ 5
              rw [← hQu, sum_union hQd]
              have h1 : ∑ v ∈ Qz, ((A \ G.neighborFinset v).powersetCard 3).card ≤ Qz.card := by
                calc _ = ∑ v ∈ Qz, Nat.choose (A \ G.neighborFinset v).card 3 := sum_congr rfl fun _ _ => card_powersetCard _ _
                  _ ≤ ∑ _v ∈ Qz, Nat.choose 3 3 := sum_le_sum fun v hv => Nat.choose_le_choose _
                      ((card_le_card (sdiff_subset_sdiff inter_subset_right Subset.rfl)).trans (by have := hW1_miss_S v (mem_erase.mp (mem_filter.mp hv).1).2; omega))
                  _ = Qz.card := by simp
              have h2 : ∑ v ∈ Qnz, ((A \ G.neighborFinset v).powersetCard 3).card = 0 := sum_eq_zero fun v hv => by
                rw [card_powersetCard]
                apply Nat.choose_eq_zero_of_lt
                have hvW1 : v ∈ W1 := (mem_erase.mp (mem_filter.mp hv).1).2
                have hvnz : ¬ G.Adj z v := (mem_filter.mp hv).2
                have hleS : (A \ G.neighborFinset v).card ≤ (S \ G.neighborFinset v).card :=
                  card_le_card (sdiff_subset_sdiff inter_subset_right Subset.rfl)
                have hleS2 : (S \ G.neighborFinset v).card ≤ a - 1 := hW1_miss_S_nz v hvW1 hvnz
                omega
              omega
            have hR_ub : ∑ v ∈ R, ((A \ G.neighborFinset v).powersetCard 3).card ≤ 30 := by
              rw [show R = I2.biUnion fib from rfl, sum_biUnion (fun i _ j _ hij => hfib_disj (mem_univ i) (mem_univ j) hij)]
              rcases hI2_12 with h1 | h2
              · obtain ⟨i₀, hi₀⟩ := card_eq_one.mp h1
                rw [hi₀, sum_singleton]
                have hfi3 : (fib i₀).card = 3 := by
                  have h := hI2_sum; rw [hi₀, sum_singleton] at h
                  have := (mem_filter.mp (hi₀ ▸ mem_singleton_self i₀ : i₀ ∈ I2)).2; omega
                calc ∑ v ∈ fib i₀, ((A \ G.neighborFinset v).powersetCard 3).card
                    = ∑ v ∈ fib i₀, Nat.choose (A \ G.neighborFinset v).card 3 := sum_congr rfl fun _ _ => card_powersetCard _ _
                  _ ≤ ∑ _v ∈ fib i₀, Nat.choose 5 3 := sum_le_sum fun v hv => Nat.choose_le_choose _
                      ((card_le_card (sdiff_subset_sdiff inter_subset_right Subset.rfl)).trans
                        (by have := hR_miss_fib i₀ (hi₀ ▸ mem_singleton_self i₀) v hv; omega))
                  _ = 30 := by rw [sum_const, smul_eq_mul, hfi3]; decide
              · have hfi2 : ∀ i ∈ I2, (fib i).card = 2 := fun i hi => by
                  have hsplit := add_sum_erase I2 (fun j => (fib j).card - 1) hi
                  have hrest_ge : I2.card - 1 ≤ ∑ j ∈ I2.erase i, ((fib j).card - 1) := by
                    calc I2.card - 1 = ∑ _j ∈ I2.erase i, 1 := by rw [sum_const, card_erase_of_mem hi, smul_eq_mul, mul_one]
                      _ ≤ _ := sum_le_sum fun j hj => by have := (mem_filter.mp (mem_of_mem_erase hj)).2; omega
                  have := (mem_filter.mp hi).2; omega
                calc ∑ i ∈ I2, ∑ v ∈ fib i, ((A \ G.neighborFinset v).powersetCard 3).card
                    = ∑ i ∈ I2, ∑ v ∈ fib i, Nat.choose (A \ G.neighborFinset v).card 3 :=
                      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => card_powersetCard _ _
                  _ ≤ ∑ i ∈ I2, ∑ _v ∈ fib i, Nat.choose 4 3 :=
                      sum_le_sum fun i hi => sum_le_sum fun v hv => Nat.choose_le_choose _
                        ((card_le_card (sdiff_subset_sdiff inter_subset_right Subset.rfl)).trans
                          (by have := hR_miss_fib i hi v hv; have := hfi2 i hi; omega))
                  _ = ∑ i ∈ I2, 2 * 4 := sum_congr rfl fun i hi => by rw [sum_const, smul_eq_mul, hfi2 i hi]; decide
                  _ = 16 := by rw [sum_const, smul_eq_mul, h2]
                  _ ≤ 30 := by omega
            have hch6 : 20 ≤ Nat.choose A.card 3 := by
              have hle := Nat.choose_le_choose 3 hA_card
              norm_num at hle
              exact hle
            omega
          exact hclose_wide_star x₀ hx₀W1 hx₀z 3 1 (by omega) hsum_lt
        · by_cases ha2 : a = 2
          · subst a
            have hΔ68 : 6 ≤ Δ := by omega
            have hW_zero : ∑ v ∈ W1.erase x₀, ((A \ G.neighborFinset v).powersetCard 3).card = 0 :=
              sum_eq_zero fun v hv => by
                rw [card_powersetCard]
                apply Nat.choose_eq_zero_of_lt
                have hvW1 : v ∈ W1 := (mem_erase.mp hv).2
                have hleS : (A \ G.neighborFinset v).card ≤ (S \ G.neighborFinset v).card :=
                  card_le_card (sdiff_subset_sdiff inter_subset_right Subset.rfl)
                have hleS2 : (S \ G.neighborFinset v).card ≤ 2 := hW1_miss_S v hvW1
                omega
            by_cases hlow : 2 ≤ I2.card ∨ ∀ r ∈ R, 3 ≤ (G.neighborFinset r ∩ S).card
            · have hR_lt : ∑ v ∈ R, ((A \ G.neighborFinset v).powersetCard 3).card < (Δ - 5) * (A.powersetCard 3).card := by
                rw [card_powersetCard]
                have hch6 : 20 ≤ Nat.choose A.card 3 := by
                  have hle := Nat.choose_le_choose 3 hA_card
                  norm_num at hle
                  exact hle
                rcases hlow with hI2_2 | hR_deg3
                · rw [show R = I2.biUnion fib from rfl, sum_biUnion (fun i _ j _ hij => hfib_disj (mem_univ i) (mem_univ j) hij)]
                  have hmaxp : ∀ i ∈ I2, (fib i).card - 1 ≤ Δ - 4 - (I2.card - 1) := fun i hi => by
                    have hsplit := add_sum_erase I2 (fun j => (fib j).card - 1) hi
                    have hrest_ge : I2.card - 1 ≤ ∑ j ∈ I2.erase i, ((fib j).card - 1) := by
                      calc I2.card - 1 = ∑ _j ∈ I2.erase i, 1 := by rw [sum_const, card_erase_of_mem hi, smul_eq_mul, mul_one]
                        _ ≤ _ := sum_le_sum fun j hj => by have := (mem_filter.mp (mem_of_mem_erase hj)).2; omega
                    omega
                  by_cases hΔ8 : Δ = 8
                  · subst hΔ8
                    have hconv : ∀ p, 1 ≤ p → p ≤ 3 → (p + 1) * Nat.choose (p + 2) 3 ≤ 14 * p := by
                      intro p hp1 hp3
                      have hp : p = 1 ∨ p = 2 ∨ p = 3 := by omega
                      rcases hp with rfl | rfl | rfl <;> decide
                    have hle : ∑ i ∈ I2, ∑ v ∈ fib i, ((A \ G.neighborFinset v).powersetCard 3).card ≤ 14 * 4 := by
                      calc _ = ∑ i ∈ I2, ∑ v ∈ fib i, Nat.choose (A \ G.neighborFinset v).card 3 :=
                            sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => card_powersetCard _ _
                        _ ≤ ∑ i ∈ I2, ∑ _v ∈ fib i, Nat.choose ((fib i).card + 1) 3 :=
                            sum_le_sum fun i hi => sum_le_sum fun v hv => Nat.choose_le_choose _ (by
                              have hleS : (A \ G.neighborFinset v).card ≤ (S \ G.neighborFinset v).card :=
                                card_le_card (sdiff_subset_sdiff inter_subset_right Subset.rfl)
                              have hleS2 : (S \ G.neighborFinset v).card ≤ 2 + ((fib i).card - 1) :=
                                hR_miss_fib i hi v hv
                              have hfib2 : 2 ≤ (fib i).card := (mem_filter.mp hi).2
                              omega)
                        _ = ∑ i ∈ I2, (fib i).card * Nat.choose ((fib i).card + 1) 3 :=
                            sum_congr rfl fun i _ => by rw [sum_const, smul_eq_mul]
                        _ ≤ ∑ i ∈ I2, 14 * ((fib i).card - 1) := sum_le_sum fun i hi => by
                            have hfi2 : 2 ≤ (fib i).card := (mem_filter.mp hi).2
                            have h1 : (fib i).card = ((fib i).card - 1) + 1 := by omega
                            have h2 : (fib i).card + 1 = ((fib i).card - 1) + 2 := by omega
                            have hp3 : (fib i).card - 1 ≤ 3 := by have := hmaxp i hi; omega
                            rw [h2, h1]; exact hconv ((fib i).card - 1) (by omega) hp3
                        _ = 14 * ∑ i ∈ I2, ((fib i).card - 1) := by rw [← mul_sum]
                        _ = 14 * 4 := by rw [hI2_sum]
                    have : 3 * 20 ≤ 3 * Nat.choose A.card 3 := Nat.mul_le_mul_left _ hch6
                    omega
                  · have hconv : ∀ p, 1 ≤ p → p ≤ 2 → (p + 1) * Nat.choose (p + 2) 3 ≤ 6 * p := by
                      intro p hp1 hp2
                      have hp : p = 1 ∨ p = 2 := by omega
                      rcases hp with rfl | rfl <;> decide
                    have hle : ∑ i ∈ I2, ∑ v ∈ fib i, ((A \ G.neighborFinset v).powersetCard 3).card ≤ 6 * (Δ - 4) := by
                      calc _ = ∑ i ∈ I2, ∑ v ∈ fib i, Nat.choose (A \ G.neighborFinset v).card 3 :=
                            sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => card_powersetCard _ _
                        _ ≤ ∑ i ∈ I2, ∑ _v ∈ fib i, Nat.choose ((fib i).card + 1) 3 :=
                            sum_le_sum fun i hi => sum_le_sum fun v hv => Nat.choose_le_choose _ (by
                              have hleS : (A \ G.neighborFinset v).card ≤ (S \ G.neighborFinset v).card :=
                                card_le_card (sdiff_subset_sdiff inter_subset_right Subset.rfl)
                              have hleS2 : (S \ G.neighborFinset v).card ≤ 2 + ((fib i).card - 1) :=
                                hR_miss_fib i hi v hv
                              have hfib2 : 2 ≤ (fib i).card := (mem_filter.mp hi).2
                              omega)
                        _ = ∑ i ∈ I2, (fib i).card * Nat.choose ((fib i).card + 1) 3 :=
                            sum_congr rfl fun i _ => by rw [sum_const, smul_eq_mul]
                        _ ≤ ∑ i ∈ I2, 6 * ((fib i).card - 1) := sum_le_sum fun i hi => by
                            have hfi2 : 2 ≤ (fib i).card := (mem_filter.mp hi).2
                            have h1 : (fib i).card = ((fib i).card - 1) + 1 := by omega
                            have h2 : (fib i).card + 1 = ((fib i).card - 1) + 2 := by omega
                            have hp2 : (fib i).card - 1 ≤ 2 := by have := hmaxp i hi; omega
                            rw [h2, h1]; exact hconv ((fib i).card - 1) (by omega) hp2
                        _ = 6 * ∑ i ∈ I2, ((fib i).card - 1) := by rw [← mul_sum]
                        _ = 6 * (Δ - 4) := by rw [hI2_sum]
                    have hineq : 6 * (Δ - 4) < (Δ - 5) * 20 := by interval_cases Δ <;> omega
                    have : (Δ - 5) * 20 ≤ (Δ - 5) * Nat.choose A.card 3 := Nat.mul_le_mul_left _ hch6
                    omega
                · have hR_le : R.card ≤ 2 * (Δ - 4) := by
                    calc R.card = (I2.biUnion fib).card := rfl
                      _ ≤ ∑ i ∈ I2, (fib i).card := card_biUnion_le
                      _ ≤ ∑ i ∈ I2, 2 * ((fib i).card - 1) := sum_le_sum fun i hi => by
                          have := (mem_filter.mp hi).2; omega
                      _ = 2 * ∑ i ∈ I2, ((fib i).card - 1) := by rw [← mul_sum]
                      _ = 2 * (Δ - 4) := by rw [hI2_sum]
                  calc ∑ v ∈ R, ((A \ G.neighborFinset v).powersetCard 3).card
                      = ∑ v ∈ R, Nat.choose (A \ G.neighborFinset v).card 3 := sum_congr rfl fun _ _ => card_powersetCard _ _
                    _ ≤ ∑ _v ∈ R, Nat.choose 4 3 := sum_le_sum fun v hv => Nat.choose_le_choose _
                        ((card_le_card (sdiff_subset_sdiff inter_subset_right Subset.rfl)).trans (by
                          have h1 : (S \ G.neighborFinset v).card = S.card - (G.neighborFinset v ∩ S).card := card_sdiff
                          have h2 := card_le_card (inter_subset_right : G.neighborFinset v ∩ S ⊆ S)
                          have h3 := hR_deg3 v hv; omega))
                    _ = R.card * 4 := by rw [sum_const, smul_eq_mul, show Nat.choose 4 3 = 4 by decide]
                    _ < (Δ - 5) * 20 := by interval_cases Δ <;> omega
                    _ ≤ (Δ - 5) * Nat.choose A.card 3 := Nat.mul_le_mul_left _ hch6
              have hsum_lt : ∑ v ∈ (W1.erase x₀) ∪ R, ((A \ G.neighborFinset v).powersetCard 3).card <
                  (Δ - 5) * (A.powersetCard 3).card := by
                rw [sum_union hQ_dj, hW_zero, zero_add]; exact hR_lt
              exact hclose_wide_star x₀ hx₀W1 hx₀z 3 (Δ - 6) (by omega) (by simpa [show Δ - 6 + 1 = Δ - 5 by omega] using hsum_lt)
            · push Not at hlow
              obtain ⟨hI2_le1, r₀, hr₀R, hr₀S⟩ := hlow
              have hI2_1 : I2.card = 1 := by have := hI2_ne.card_pos; omega
              obtain ⟨i₀, hi₀⟩ := card_eq_one.mp hI2_1
              have hR_eq : R = fib i₀ := by dsimp only [R]; rw [hi₀, singleton_biUnion]
              have hR_card : R.card = Δ - 3 := by
                have h := hI2_sum; rw [hi₀, sum_singleton] at h; rw [hR_eq]; omega
              have hr₀_fib : r₀ ∈ fib i₀ := hR_eq ▸ hr₀R
              obtain ⟨⟨hr₀z, hr₀nS⟩, hfr₀⟩ := (mem_filter.mp hr₀_fib).2
              have hr₀_sub : G.neighborFinset r₀ ⊆ (R.erase r₀) ∪ insert z (G.neighborFinset r₀ ∩ S) := fun t ht => by
                have hrt := (G.mem_neighborFinset r₀ t).mp ht
                by_cases htz : t = z; exact mem_union_right _ (htz ▸ mem_insert_self _ _)
                by_cases htS : t ∈ S; exact mem_union_right _ (mem_insert_of_mem (mem_inter.mpr ⟨ht, htS⟩))
                exact mem_union_left _ (mem_erase.mpr ⟨hrt.ne.symm, by
                  rw [hR_eq]; exact mem_filter.mpr ⟨mem_univ t, ⟨htz, htS⟩, (hno ⟨r₀, hr₀z, hr₀nS⟩ ⟨t, htz, htS⟩ hrt).symm.trans hfr₀⟩⟩)
              have hdeg_r₀ := hrest r₀ hr₀z; rw [← G.card_neighborFinset_eq_degree] at hdeg_r₀
              have hmiss_Rz : ((insert z R) \ insert r₀ (G.neighborFinset r₀)).card ≤ Δ - 7 := by
                have h1 : (G.neighborFinset r₀ ∩ insert z (R.erase r₀)) ⊆ G.neighborFinset r₀ := inter_subset_left
                have h2 : G.neighborFinset r₀ ⊆ (G.neighborFinset r₀ ∩ insert z (R.erase r₀)) ∪ (G.neighborFinset r₀ ∩ S) := fun t ht => by
                  rcases mem_union.mp (hr₀_sub ht) with hR' | hzS'
                  · exact mem_union_left _ (mem_inter.mpr ⟨ht, mem_insert_of_mem hR'⟩)
                  · rcases mem_insert.mp hzS' with rfl | htS'
                    · exact mem_union_left _ (mem_inter.mpr ⟨ht, mem_insert_self _ _⟩)
                    · exact mem_union_right _ htS'
                have hc2 := (card_le_card h2).trans (card_union_le _ _)
                have heq_s : (insert z R) \ insert r₀ (G.neighborFinset r₀) = (insert z (R.erase r₀)) \ G.neighborFinset r₀ := by
                  ext t; simp only [mem_sdiff, mem_insert, mem_erase, G.mem_neighborFinset]
                  constructor
                  · rintro ⟨rfl | htR, hno'⟩; exact ⟨Or.inl rfl, fun h => hno' (Or.inr h)⟩
                    exact ⟨Or.inr ⟨fun h => hno' (Or.inl h), htR⟩, fun h => hno' (Or.inr h)⟩
                  · rintro ⟨rfl | ⟨hne, htR⟩, hno'⟩; exact ⟨Or.inl rfl, by rintro (h | h); exact hzR (h ▸ hr₀R); exact hno' h⟩
                    exact ⟨Or.inr htR, by rintro (h | h); exact hne h; exact hno' h⟩
                rw [heq_s, card_sdiff]
                have hcz : (insert z (R.erase r₀)).card = Δ - 3 := by
                  rw [card_insert_of_notMem (fun h => hzR (mem_of_mem_erase h)), card_erase_of_mem hr₀R]; omega
                omega
              have hΔ78 : 7 ≤ Δ := by
                have h1 := (card_le_card hr₀_sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_insert_le _ _) _))
                rw [card_erase_of_mem hr₀R] at h1; omega
              by_cases hex_u1 : ∃ u₁ ∈ A, G.Adj r₀ u₁
              · obtain ⟨u₁, hu₁A, hr₀u₁⟩ := hex_u1
                have hu₁S : u₁ ∈ S := inter_subset_right hu₁A
                have hA_er : 2 ≤ (A.erase u₁).card := by rw [card_erase_of_mem hu₁A]; omega
                obtain ⟨U2, hU2_sub, hU2_c⟩ := exists_subset_card_eq hA_er
                let U := insert u₁ U2
                have hU_subA : U ⊆ A := insert_subset hu₁A (hU2_sub.trans (erase_subset _ _))
                have hU3 : U.card = 3 := by
                  rw [card_insert_of_notMem (fun h => (mem_erase.mp (hU2_sub h)).1 rfl)]; omega
                let D := insert r₀ (insert x₀ U)
                have hD_card : D.card ≤ 5 := by
                  dsimp only [D]
                  have h1 := card_insert_le r₀ (insert x₀ U); have h2 := card_insert_le x₀ U; rw [hU3] at h2; omega
                have hD_conn : (G.induce (D : Set V)).Connected :=
                  connected_insert_of_adj G (insert x₀ U)
                    (connected_insert_star G x₀ U fun w hw => (G.mem_neighborFinset x₀ w).mp (mem_inter.mp (hU_subA hw)).1)
                    r₀ u₁ (mem_insert_of_mem (mem_insert_self _ _)) hr₀u₁.symm
                let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
                have hUncov_sub : Uncov ⊆ M ∪ ((insert z R) \ insert r₀ (G.neighborFinset r₀)) := fun v hv => by
                  have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
                  rcases hpart v with hrf | hvS | hvW1 | hvR
                  · rcases hrf.symm with rfl; exact mem_union_right _ (mem_sdiff.mpr ⟨mem_insert_self _ _, fun h => by
                      rcases mem_insert.mp h with h1 | h2
                      · exact hr₀z h1.symm
                      · exact hvno r₀ (mem_insert_self _ _) ((G.mem_neighborFinset r₀ z).mp h2)⟩)
                  · exact mem_union_left _ (mem_sdiff.mpr ⟨hvS, fun h =>
                      hvno x₀ (mem_insert_of_mem (mem_insert_self _ _)) ((G.mem_neighborFinset x₀ v).mp (mem_inter.mp h).1)⟩)
                  · exfalso
                    have hnw : (S \ G.neighborFinset v).card ≤ 2 := hW1_miss_S v hvW1
                    have hsub : U ⊆ S \ G.neighborFinset v := fun w hw =>
                      mem_sdiff.mpr ⟨inter_subset_right (hU_subA hw), fun h =>
                        hvno w (mem_insert_of_mem (mem_insert_of_mem hw)) ((G.mem_neighborFinset v w).mp h).symm⟩
                    have hle := card_le_card hsub; omega
                  · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_insert_of_mem hvR, fun h => by
                      rcases mem_insert.mp h with rfl | h2; exact hvnotD (mem_insert_self _ _)
                      exact hvno r₀ (mem_insert_self _ _) ((G.mem_neighborFinset r₀ v).mp h2)⟩)
                have hUncov_le : Uncov.card ≤ 1 + (Δ - 7) :=
                  (card_le_card hUncov_sub).trans ((card_union_le _ _).trans (Nat.add_le_add hM_card hmiss_Rz))
                have habs := cds_absorption G hConn D ⟨r₀, mem_insert_self _ _⟩ hD_conn
                have h12 : 12 ≤ Fintype.card V - D.card - Uncov.card := by dsimp only [D] at *; omega
                have h12r : (12 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h12
                push_cast at h12r; linarith
              · exact delZ_k_ge_s_a2_noU1 G hConn z hΔ8 hn hrest hdz hLs S W1 R hzW1 hzR hdisj_W1R
                  hpart hScard hW1_miss_S x₀ hx₀W1 (fun hxS => by
                    simp only [W1, mem_biUnion, fib, mem_filter] at hx₀W1
                    obtain ⟨_, _, _, ⟨_, hnoS⟩, _⟩ := hx₀W1; exact hnoS hxS)
                  hA_card r₀ hr₀R hr₀z hR_card hr₀_sub (fun u₁ hu₁ h => hex_u1 ⟨u₁, hu₁, h⟩)
          · have ha1_eq : a = 1 := by omega
            subst ha1_eq
            have hA_eqS : A = S := eq_of_subset_of_card_le inter_subset_right (by omega)
            have hW_zero : ∑ v ∈ W1.erase x₀, ((A \ G.neighborFinset v).powersetCard 2).card = 0 :=
              sum_eq_zero fun v hv => by
                rw [card_powersetCard]; exact Nat.choose_eq_zero_of_lt (by
                  have h1 := hW1_miss_S v (mem_erase.mp hv).2
                  rw [← hA_eqS] at h1; omega)
            by_cases hlow : ∀ i ∈ I2, (fib i).card ≤ 4 ∨ ∀ r ∈ fib i, 2 ≤ (G.neighborFinset r ∩ S).card
            · have hR_lt : ∑ v ∈ R, ((A \ G.neighborFinset v).powersetCard 2).card < (Δ - 3) * (A.powersetCard 2).card := by
                rw [card_powersetCard]
                rw [show R = I2.biUnion fib from rfl, sum_biUnion (fun i _ j _ hij => hfib_disj (mem_univ i) (mem_univ j) hij)]
                have hconv : ∀ p, 1 ≤ p → p ≤ 3 → (p + 1) * Nat.choose (p + 1) 2 ≤ 8 * p := fun p hp1 hp3 => by
                  interval_cases p <;> decide
                have hle : ∑ i ∈ I2, ∑ v ∈ fib i, ((A \ G.neighborFinset v).powersetCard 2).card ≤ 8 * (Δ - 2) := by
                  calc _ = ∑ i ∈ I2, ∑ v ∈ fib i, Nat.choose (A \ G.neighborFinset v).card 2 :=
                        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => card_powersetCard _ _
                    _ ≤ ∑ i ∈ I2, 8 * ((fib i).card - 1) := sum_le_sum fun i hi => by
                        have hfi2 : 2 ≤ (fib i).card := (mem_filter.mp hi).2
                        by_cases hle4 : (fib i).card ≤ 4
                        · calc ∑ v ∈ fib i, Nat.choose (A \ G.neighborFinset v).card 2
                              ≤ ∑ _v ∈ fib i, Nat.choose ((fib i).card) 2 := sum_le_sum fun v hv => Nat.choose_le_choose _
                                  ((card_le_card (sdiff_subset_sdiff inter_subset_right Subset.rfl)).trans (by have := hR_miss_fib i hi v hv; omega))
                            _ = (fib i).card * Nat.choose (fib i).card 2 := by simp
                            _ ≤ 8 * ((fib i).card - 1) := by
                                have h1 : (fib i).card = ((fib i).card - 1) + 1 := by omega
                                rw [h1]; exact hconv ((fib i).card - 1) (by omega) (by omega)
                        · have hdeg2 : ∀ r ∈ fib i, 2 ≤ (G.neighborFinset r ∩ S).card := (hlow i hi).resolve_left hle4
                          calc ∑ v ∈ fib i, Nat.choose (A \ G.neighborFinset v).card 2
                              ≤ ∑ _v ∈ fib i, Nat.choose 4 2 := sum_le_sum fun v hv => Nat.choose_le_choose _
                                  ((card_le_card (sdiff_subset_sdiff inter_subset_right Subset.rfl)).trans (by
                                    have h1 : (S \ G.neighborFinset v).card = S.card - (G.neighborFinset v ∩ S).card := card_sdiff
                                    have h2 := card_le_card (inter_subset_right : G.neighborFinset v ∩ S ⊆ S)
                                    have h3 := hdeg2 v hv; omega))
                            _ = (fib i).card * 6 := by rw [sum_const, smul_eq_mul, show Nat.choose 4 2 = 6 by decide]
                            _ ≤ 8 * ((fib i).card - 1) := by omega
                    _ = 8 * ∑ i ∈ I2, ((fib i).card - 1) := by rw [← mul_sum]
                    _ = 8 * (Δ - 2) := by rw [hI2_sum]
                have hch6 : 15 ≤ Nat.choose A.card 2 := by
                  have hle := Nat.choose_le_choose 2 hA_card
                  norm_num at hle
                  exact hle
                have hineq : 8 * (Δ - 2) < (Δ - 3) * 15 := by interval_cases Δ <;> decide
                have : (Δ - 3) * 15 ≤ (Δ - 3) * Nat.choose A.card 2 := Nat.mul_le_mul_left _ hch6
                omega
              have hsum_lt : ∑ v ∈ (W1.erase x₀) ∪ R, ((A \ G.neighborFinset v).powersetCard 2).card <
                  (Δ - 3) * (A.powersetCard 2).card := by
                rw [sum_union hQ_dj, hW_zero, zero_add]; exact hR_lt
              exact hclose_wide_star x₀ hx₀W1 hx₀z 2 (Δ - 4) (by omega) (by simpa [show Δ - 4 + 1 = Δ - 3 by omega] using hsum_lt)
            · push Not at hlow
              obtain ⟨i₀, hi₀I2, hfi₀_5, r₀, hr₀_fib, hr₀_S1⟩ := hlow
              have hr₀R : r₀ ∈ R := mem_biUnion.mpr ⟨i₀, hi₀I2, hr₀_fib⟩
              obtain ⟨⟨hr₀z, hr₀nS⟩, hfr₀⟩ := (mem_filter.mp hr₀_fib).2
              let E_oth := ∑ j ∈ I2.erase i₀, ((fib j).card - 1)
              have hE_sum : ((fib i₀).card - 1) + E_oth = Δ - 2 := by
                rw [add_sum_erase I2 (fun j => (fib j).card - 1) hi₀I2, hI2_sum]
              have hE_le2 : E_oth ≤ 2 := by omega
              have hR_oth_ub : (R \ fib i₀).card ≤ 2 * E_oth := by
                have hsub : R \ fib i₀ ⊆ (I2.erase i₀).biUnion fib := fun v hv => by
                  obtain ⟨j, hjI2, hvj⟩ := mem_biUnion.mp (mem_sdiff.mp hv).1
                  exact mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨fun h => (mem_sdiff.mp hv).2 (h ▸ hvj), hjI2⟩, hvj⟩
                have h1 := (card_le_card hsub).trans card_biUnion_le
                have h2 : ∑ j ∈ I2.erase i₀, (fib j).card ≤ 2 * E_oth := by
                  dsimp only [E_oth]; rw [mul_sum]
                  exact sum_le_sum fun j hj => by have := (mem_filter.mp (mem_of_mem_erase hj)).2; omega
                exact h1.trans h2
              have hr₀_sub : G.neighborFinset r₀ ⊆ ((fib i₀).erase r₀) ∪ insert z (G.neighborFinset r₀ ∩ S) := fun t ht => by
                have hrt := (G.mem_neighborFinset r₀ t).mp ht
                by_cases htz : t = z; exact mem_union_right _ (htz ▸ mem_insert_self _ _)
                by_cases htS : t ∈ S; exact mem_union_right _ (mem_insert_of_mem (mem_inter.mpr ⟨ht, htS⟩))
                exact mem_union_left _ (mem_erase.mpr ⟨hrt.ne.symm, mem_filter.mpr ⟨mem_univ t, ⟨htz, htS⟩,
                  (hno ⟨r₀, hr₀z, hr₀nS⟩ ⟨t, htz, htS⟩ hrt).symm.trans hfr₀⟩⟩)
              have hdeg_r₀ := hrest r₀ hr₀z; rw [← G.card_neighborFinset_eq_degree] at hdeg_r₀
              have hmiss_fibz : ((insert z (fib i₀)) \ insert r₀ (G.neighborFinset r₀)).card ≤
                  (fib i₀).card + (G.neighborFinset r₀ ∩ S).card - 6 := by
                have hsub2 : G.neighborFinset r₀ ⊆ (G.neighborFinset r₀ ∩ insert z ((fib i₀).erase r₀)) ∪ (G.neighborFinset r₀ ∩ S) := fun t ht => by
                  rcases mem_union.mp (hr₀_sub ht) with hF | hzS
                  · exact mem_union_left _ (mem_inter.mpr ⟨ht, mem_insert_of_mem hF⟩)
                  · rcases mem_insert.mp hzS with rfl | htS
                    · exact mem_union_left _ (mem_inter.mpr ⟨ht, mem_insert_self _ _⟩)
                    · exact mem_union_right _ htS
                have hc2 := (card_le_card hsub2).trans (card_union_le _ _)
                have heq_s : (insert z (fib i₀)) \ insert r₀ (G.neighborFinset r₀) =
                    (insert z ((fib i₀).erase r₀)) \ G.neighborFinset r₀ := by
                  ext t; simp only [mem_sdiff, mem_insert, mem_erase, G.mem_neighborFinset]
                  constructor
                  · rintro ⟨rfl | htF, hno'⟩; exact ⟨Or.inl rfl, fun h => hno' (Or.inr h)⟩
                    exact ⟨Or.inr ⟨fun h => hno' (Or.inl h), htF⟩, fun h => hno' (Or.inr h)⟩
                  · rintro ⟨rfl | ⟨hne, htF⟩, hno'⟩; exact ⟨Or.inl rfl, by rintro (h | h); exact hr₀z h.symm; exact hno' h⟩
                    exact ⟨Or.inr htF, by rintro (h | h); exact hne h; exact hno' h⟩
                rw [heq_s, card_sdiff]
                have hcz : (insert z ((fib i₀).erase r₀)).card = (fib i₀).card := by
                  have hzf : z ∉ (fib i₀).erase r₀ := fun h => (mem_filter.mp (mem_of_mem_erase h)).2.1.1 rfl
                  rw [card_insert_of_notMem hzf, card_erase_of_mem hr₀_fib]; omega
                omega
              by_cases hex_u1 : 0 < (G.neighborFinset r₀ ∩ S).card
              · obtain ⟨u₁, hu₁⟩ := card_pos.mp hex_u1
                have hu₁S : u₁ ∈ S := (mem_inter.mp hu₁).2
                have hr₀u₁ : G.Adj r₀ u₁ := (G.mem_neighborFinset r₀ u₁).mp (mem_inter.mp hu₁).1
                obtain ⟨u₂, hu₂⟩ := card_pos.mp (by rw [card_erase_of_mem hu₁S]; omega : 0 < (S.erase u₁).card)
                have hu₂S : u₂ ∈ S := (mem_erase.mp hu₂).2
                let D : Finset V := {r₀, x₀, u₁, u₂}
                have hD_card : D.card ≤ 4 := by
                  dsimp only [D]
                  have h1 := card_insert_le r₀ ({x₀, u₁, u₂} : Finset V); have h2 := card_insert_le x₀ ({u₁, u₂} : Finset V)
                  have h3 := card_insert_le u₁ ({u₂} : Finset V); rw [card_singleton] at h3; omega
                have hD_conn : (G.induce (D : Set V)).Connected := by
                  have hx₀u₁ : G.Adj x₀ u₁ := (G.mem_neighborFinset x₀ u₁).mp (mem_inter.mp (hA_eqS.symm ▸ hu₁S)).1
                  have hx₀u₂ : G.Adj x₀ u₂ := (G.mem_neighborFinset x₀ u₂).mp (mem_inter.mp (hA_eqS.symm ▸ hu₂S)).1
                  have hD1 : (G.induce (({x₀, u₁, u₂} : Finset V) : Set V)).Connected := by
                    have h := connected_insert_star G x₀ {u₁, u₂} fun w hw => by
                      rcases mem_insert.mp hw with rfl | hw'; exact hx₀u₁; rw [mem_singleton.mp hw']; exact hx₀u₂
                    convert h using 1
                  exact connected_insert_of_adj G {x₀, u₁, u₂} hD1 r₀ u₁ (mem_insert_of_mem (mem_insert_self _ _)) hr₀u₁.symm
                let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
                have hUncov_sub : Uncov ⊆ ((insert z (fib i₀)) \ insert r₀ (G.neighborFinset r₀)) ∪ (R \ fib i₀) := fun v hv => by
                  have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
                  rcases hpart v with hrf | hvS | hvW1 | hvR
                  · rcases hrf.symm with rfl; exact mem_union_left _ (mem_sdiff.mpr ⟨mem_insert_self _ _, fun h => by
                      rcases mem_insert.mp h with h1 | h2
                      · exact hr₀z h1.symm
                      · exact hvno r₀ (mem_insert_self _ _) ((G.mem_neighborFinset r₀ z).mp h2)⟩)
                  · exfalso
                    by_cases hvx : v = x₀; exact hvnotD (by simp [D, hvx])
                    exact hvno x₀ (mem_insert_of_mem (mem_insert_self _ _)) ((G.mem_neighborFinset x₀ v).mp (mem_inter.mp (hA_eqS.symm ▸ hvS)).1)
                  · exfalso
                    have hnw := hW1_miss_S v hvW1
                    have hsub : {u₁, u₂} ⊆ S \ G.neighborFinset v := fun w hw => by
                      rcases mem_insert.mp hw with hrf | hw'
                      · rcases hrf.symm with rfl; exact mem_sdiff.mpr ⟨hu₁S, fun h => hvno u₁ (by simp [D]) ((G.mem_neighborFinset v u₁).mp h).symm⟩
                      · rw [mem_singleton.mp hw']; exact mem_sdiff.mpr ⟨hu₂S, fun h => hvno u₂ (by simp [D]) ((G.mem_neighborFinset v u₂).mp h).symm⟩
                    have hle := card_le_card hsub; rw [card_pair (mem_erase.mp hu₂).1.symm] at hle; omega
                  · by_cases hvf : v ∈ fib i₀
                    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_insert_of_mem hvf, fun h => by
                        rcases mem_insert.mp h with rfl | h2; exact hvnotD (mem_insert_self _ _)
                        exact hvno r₀ (mem_insert_self _ _) ((G.mem_neighborFinset r₀ v).mp h2)⟩)
                    · exact mem_union_right _ (mem_sdiff.mpr ⟨hvR, hvf⟩)
                have hUncov_le : Uncov.card ≤ ((fib i₀).card - 5) + 2 * E_oth := by
                  have h1 := (card_le_card hUncov_sub).trans (card_union_le _ _)
                  have h2 := hmiss_fibz; have h3 := hR_oth_ub; omega
                have habs := cds_absorption G hConn D ⟨r₀, mem_insert_self _ _⟩ hD_conn
                have h12 : 12 ≤ Fintype.card V - D.card - Uncov.card := by dsimp only [D] at *; omega
                have h12r : (12 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h12
                push_cast at h12r; linarith
              · have hr₀_S0 : (G.neighborFinset r₀ ∩ S).card = 0 := by omega
                have hfi₀_6 : 6 ≤ (fib i₀).card := by
                  have h1 := (card_le_card hr₀_sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_insert_le _ _) _))
                  rw [card_erase_of_mem hr₀_fib] at h1; omega
                have hE_le1 : E_oth ≤ 1 := by omega
                let K := (insert z (fib i₀)) ∩ insert r₀ (G.neighborFinset r₀)
                have hr₀_K : r₀ ∈ K := mem_inter.mpr ⟨mem_insert_of_mem hr₀_fib, mem_insert_self _ _⟩
                have hK_dom : ∀ t ∈ K, t = r₀ ∨ G.Adj r₀ t := fun t ht => by
                  rcases mem_insert.mp (mem_inter.mp ht).2 with rfl | h2; exact Or.inl rfl
                  exact Or.inr ((G.mem_neighborFinset r₀ t).mp h2)
                have hK_conn : (G.induce (K : Set V)).Connected := by
                  rw [← insert_erase hr₀_K]
                  exact connected_insert_star G r₀ (K.erase r₀) fun t ht => (hK_dom t (mem_erase.mp ht).2).resolve_left (mem_erase.mp ht).1
                have hx₀_nK : x₀ ∉ K := fun h => by
                  rcases mem_insert.mp (mem_inter.mp h).1 with h1 | h2
                  · exact hzW1 (h1 ▸ hx₀W1)
                  · exact (Finset.disjoint_left.mp hdisj_W1R) hx₀W1 (mem_biUnion.mpr ⟨i₀, hi₀I2, h2⟩)
                have hmiss_K : ((insert z (fib i₀)) \ K).card ≤ (fib i₀).card - 6 := by
                  have heq : (insert z (fib i₀)) \ K = (insert z (fib i₀)) \ insert r₀ (G.neighborFinset r₀) := by
                    ext t; simp only [K, mem_sdiff, mem_inter]; tauto
                  rw [heq]; omega
                obtain ⟨a₀, ha₀K, b₀, hb₀K, ha₀b₀⟩ :=
                  exists_edge_leaving_k1 G hConn K ⟨r₀, hr₀_K⟩ ⟨x₀, mem_sdiff.mpr ⟨mem_univ x₀, hx₀_nK⟩⟩
                have hclose_outside : ∀ (K0 missK Dbase : Finset V) (a' b' : V),
                    (∀ t ∈ insert z (fib i₀), t ∈ K0 ∨ t ∈ missK) →
                    (∀ t ∈ K0, t ∈ Dbase ∨ ∃ d ∈ Dbase, G.Adj d t) →
                    r₀ ∈ Dbase → a' ∈ Dbase → (G.induce (Dbase : Set V)).Connected →
                    G.Adj a' b' → (b' ∈ S ∨ b' ∈ W1 ∨ b' ∈ R \ fib i₀) →
                    (b' ∈ S → Dbase.card + 3 + missK.card + 2 * E_oth ≤ Δ) →
                    (b' ∈ W1 → Dbase.card + 4 + missK.card + 2 * E_oth ≤ Δ) →
                    (b' ∈ R \ fib i₀ → E_oth = 1 ∧ (fib i₀).card = 6 ∧ Dbase.card + 5 + missK.card ≤ Δ) →
                    False := by
                  intro K0 missK Dbase a' b' hK_cov hK0_dom hr₀D ha'D hDbase_conn ha'b' hb'_out hbS hbW hbR
                  rcases hb'_out with hb'S | hb'W1 | hb'Roth
                  · obtain ⟨u₂, hu₂⟩ := card_pos.mp (by rw [card_erase_of_mem hb'S]; omega : 0 < (S.erase b').card)
                    have hu₂S : u₂ ∈ S := (mem_erase.mp hu₂).2
                    have hu₂ne : u₂ ≠ b' := (mem_erase.mp hu₂).1
                    let D := insert u₂ (insert x₀ (insert b' Dbase))
                    have hD_card : D.card ≤ Dbase.card + 3 := by
                      dsimp only [D]
                      have h1 := card_insert_le u₂ (insert x₀ (insert b' Dbase))
                      have h2 := card_insert_le x₀ (insert b' Dbase); have h3 := card_insert_le b' Dbase; omega
                    have hx₀b' : G.Adj x₀ b' := (G.mem_neighborFinset x₀ b').mp (mem_inter.mp (hA_eqS.symm ▸ hb'S)).1
                    have hx₀u₂ : G.Adj x₀ u₂ := (G.mem_neighborFinset x₀ u₂).mp (mem_inter.mp (hA_eqS.symm ▸ hu₂S)).1
                    have hD_conn : (G.induce (D : Set V)).Connected :=
                      connected_insert_of_adj G (insert x₀ (insert b' Dbase))
                        (connected_insert_of_adj G (insert b' Dbase)
                          (connected_insert_of_adj G Dbase hDbase_conn b' a' ha'D ha'b')
                          x₀ b' (mem_insert_self _ _) hx₀b'.symm)
                        u₂ x₀ (mem_insert_self _ _) hx₀u₂
                    let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
                    have hUncov_sub : Uncov ⊆ missK ∪ (R \ fib i₀) := fun v hv => by
                      have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
                      rcases hpart v with hrf | hvS | hvW1 | hvR
                      · rcases hrf.symm with rfl; rcases hK_cov z (mem_insert_self _ _) with hK | hmiss
                        · exfalso; rcases hK0_dom z hK with h | ⟨d, hd, hdz'⟩
                          · exact hvnotD (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem h)))
                          · exact hvno d (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hd))) hdz'
                        · exact mem_union_left _ hmiss
                      · exfalso
                        by_cases hvx : v = x₀; exact hvnotD (hvx ▸ mem_insert_of_mem (mem_insert_self _ _))
                        exact hvno x₀ (mem_insert_of_mem (mem_insert_self _ _)) ((G.mem_neighborFinset x₀ v).mp (mem_inter.mp (hA_eqS.symm ▸ hvS)).1)
                      · exfalso
                        have hnw := hW1_miss_S v hvW1
                        have hsub : {b', u₂} ⊆ S \ G.neighborFinset v := fun w hw => by
                          rcases mem_insert.mp hw with hrf | hw'
                          · rcases hrf.symm with rfl; exact mem_sdiff.mpr ⟨hb'S, fun h => hvno b' (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
                              ((G.mem_neighborFinset v b').mp h).symm⟩
                          · rw [mem_singleton.mp hw']; exact mem_sdiff.mpr ⟨hu₂S, fun h => hvno u₂ (mem_insert_self _ _)
                              ((G.mem_neighborFinset v u₂).mp h).symm⟩
                        have hle := card_le_card hsub; rw [card_pair hu₂ne.symm] at hle; omega
                      · by_cases hvf : v ∈ fib i₀
                        · rcases hK_cov v (mem_insert_of_mem hvf) with hK | hmiss
                          · exfalso; rcases hK0_dom v hK with h | ⟨d, hd, hdv⟩
                            · exact hvnotD (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem h)))
                            · exact hvno d (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hd))) hdv
                          · exact mem_union_left _ hmiss
                        · exact mem_union_right _ (mem_sdiff.mpr ⟨hvR, hvf⟩)
                    have hUncov_le : Uncov.card ≤ missK.card + 2 * E_oth :=
                      (card_le_card hUncov_sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hR_oth_ub _))
                    have habs := cds_absorption G hConn D ⟨r₀, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hr₀D))⟩ hD_conn
                    have h12 : 12 ≤ Fintype.card V - D.card - Uncov.card := by have := hbS hb'S; omega
                    have h12r : (12 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h12
                    push_cast at h12r; linarith
                  · have hb'_degS : 5 ≤ (G.neighborFinset b' ∩ S).card := by
                      have h1 := hW1_miss_S b' hb'W1; have h2 := card_le_card (inter_subset_right : G.neighborFinset b' ∩ S ⊆ S)
                      rw [card_sdiff] at h1; omega
                    obtain ⟨U2, hU2_sub, hU2_c⟩ := exists_subset_card_eq (by omega : 2 ≤ (G.neighborFinset b' ∩ S).card)
                    let D := insert b' Dbase ∪ U2
                    have hD_card : D.card ≤ Dbase.card + 3 := by
                      dsimp only [D]
                      have h1 := card_union_le (insert b' Dbase) U2; have h2 := card_insert_le b' Dbase; rw [hU2_c] at h1; omega
                    have hD_conn : (G.induce (D : Set V)).Connected := by
                      have hB1 : (G.induce ((insert b' Dbase : Finset V) : Set V)).Connected :=
                        connected_insert_of_adj G Dbase hDbase_conn b' a' ha'D ha'b'
                      have hB2 : IsConnectedSet G D := by
                        refine ⟨⟨b', mem_union_left _ (mem_insert_self _ _)⟩, fun x hx y hy => ?_⟩
                        have h_to_b' : ∀ t ∈ D, ReachIn G D t b' := fun t ht => by
                          rcases mem_union.mp ht with ht0 | htU
                          · exact reachIn_mono subset_union_left (reachIn_of_induce hB1 ht0 (mem_insert_self _ _))
                          · exact ⟨SimpleGraph.Walk.cons ((G.mem_neighborFinset b' t).mp (mem_inter.mp (hU2_sub htU)).1).symm SimpleGraph.Walk.nil,
                              fun w hw => by simp at hw; rcases hw with rfl | rfl; exact mem_union_right _ htU; exact mem_union_left _ (mem_insert_self _ _)⟩
                        exact reachIn_trans (h_to_b' x hx) (reachIn_symm (h_to_b' y hy))
                      exact isConnectedSet_to_induce_s6 G hB2
                    let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
                    have hUncov_sub : Uncov ⊆ (S \ G.neighborFinset b') ∪ missK ∪ (R \ fib i₀) := fun v hv => by
                      have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
                      rcases hpart v with hrf | hvS | hvW1 | hvR
                      · rcases hrf.symm with rfl; rcases hK_cov z (mem_insert_self _ _) with hK | hmiss
                        · exfalso; rcases hK0_dom z hK with h | ⟨d, hd, hdz'⟩
                          · exact hvnotD (mem_union_left _ (mem_insert_of_mem h))
                          · exact hvno d (mem_union_left _ (mem_insert_of_mem hd)) hdz'
                        · exact mem_union_left _ (mem_union_right _ hmiss)
                      · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hvS, fun h =>
                          hvno b' (mem_union_left _ (mem_insert_self _ _)) ((G.mem_neighborFinset b' v).mp h)⟩))
                      · exfalso
                        have hnw := hW1_miss_S v hvW1
                        have hsub : U2 ⊆ S \ G.neighborFinset v := fun w hw =>
                          mem_sdiff.mpr ⟨inter_subset_right (hU2_sub hw), fun h =>
                            hvno w (mem_union_right _ hw) ((G.mem_neighborFinset v w).mp h).symm⟩
                        have hle := card_le_card hsub; omega
                      · by_cases hvf : v ∈ fib i₀
                        · rcases hK_cov v (mem_insert_of_mem hvf) with hK | hmiss
                          · exfalso; rcases hK0_dom v hK with h | ⟨d, hd, hdv⟩
                            · exact hvnotD (mem_union_left _ (mem_insert_of_mem h))
                            · exact hvno d (mem_union_left _ (mem_insert_of_mem hd)) hdv
                          · exact mem_union_left _ (mem_union_right _ hmiss)
                        · exact mem_union_right _ (mem_sdiff.mpr ⟨hvR, hvf⟩)
                    have hUncov_le : Uncov.card ≤ 1 + missK.card + 2 * E_oth := by
                      have h1 := (card_le_card hUncov_sub).trans ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) hR_oth_ub))
                      have h2 := hW1_miss_S b' hb'W1; omega
                    have habs := cds_absorption G hConn D ⟨r₀, mem_union_left _ (mem_insert_of_mem hr₀D)⟩ hD_conn
                    have h12 : 12 ≤ Fintype.card V - D.card - Uncov.card := by have := hbW hb'W1; omega
                    have h12r : (12 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h12
                    push_cast at h12r; linarith
                  · obtain ⟨hE1, hfi6, hbudR⟩ := hbR hb'Roth
                    obtain ⟨j₁, hj₁I2, hb'fj⟩ := mem_biUnion.mp (mem_sdiff.mp hb'Roth).1
                    have hj₁_ne : j₁ ≠ i₀ := fun h => (mem_sdiff.mp hb'Roth).2 (h ▸ hb'fj)
                    have hI2_er : I2.erase i₀ = {j₁} := by
                      refine (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_erase.mpr ⟨hj₁_ne, hj₁I2⟩)) ?_).symm
                      rw [card_singleton]
                      by_contra hlt
                      have hge2 : 2 ≤ (I2.erase i₀).card := by omega
                      have hsum_er : (I2.erase i₀).card ≤ E_oth := by
                        calc (I2.erase i₀).card = ∑ _k ∈ I2.erase i₀, 1 := by rw [sum_const, smul_eq_mul, mul_one]
                          _ ≤ E_oth := sum_le_sum fun k hk => by have := (mem_filter.mp (mem_of_mem_erase hk)).2; omega
                      omega
                    have hfj₁_le2 : (fib j₁).card ≤ 2 := by
                      have hsplit := add_sum_erase I2 (fun k => (fib k).card - 1) hi₀I2
                      have h1 := single_le_sum (fun k _ => Nat.zero_le ((fib k).card - 1)) (mem_erase.mpr ⟨hj₁_ne, hj₁I2⟩)
                      omega
                    have hR_sub_fj1 : R \ fib i₀ ⊆ fib j₁ := fun v hv => by
                      obtain ⟨k, hkI2, hvk⟩ := mem_biUnion.mp (mem_sdiff.mp hv).1
                      have hk_ne : k ≠ i₀ := fun h => (mem_sdiff.mp hv).2 (h ▸ hvk)
                      have hkm : k ∈ ({j₁} : Finset _) := hI2_er ▸ mem_erase.mpr ⟨hk_ne, hkI2⟩
                      rw [mem_singleton.mp hkm] at hvk; exact hvk
                    have hb'_degS : 4 ≤ (G.neighborFinset b' ∩ S).card := by
                      have h1 := hR_miss_fib j₁ hj₁I2 b' hb'fj
                      have h2 := card_le_card (inter_subset_right : G.neighborFinset b' ∩ S ⊆ S)
                      rw [card_sdiff] at h1; omega
                    have hex_U2 : ∃ U2 : Finset V, U2 ⊆ G.neighborFinset b' ∩ S ∧ U2.card = 2 ∧
                        ∀ w ∈ (R \ fib i₀).erase b', ∃ u ∈ U2, G.Adj w u := by
                      by_cases hRemp : ((R \ fib i₀).erase b') = ∅
                      · obtain ⟨U2, hU2_sub, hU2_c⟩ := exists_subset_card_eq (by omega : 2 ≤ (G.neighborFinset b' ∩ S).card)
                        exact ⟨U2, hU2_sub, hU2_c, fun w hw => by rw [hRemp] at hw; exact absurd hw (notMem_empty w)⟩
                      · obtain ⟨w', hw'⟩ := nonempty_iff_ne_empty.mpr hRemp
                        have hw'fj : w' ∈ fib j₁ := hR_sub_fj1 (mem_erase.mp hw').2
                        have hR_eq_w' : (R \ fib i₀).erase b' = {w'} := by
                          refine (eq_of_subset_of_card_le (singleton_subset_iff.mpr hw') ?_).symm
                          rw [card_singleton]
                          have hsub : (R \ fib i₀).erase b' ⊆ (fib j₁).erase b' :=
                            erase_subset_erase b' hR_sub_fj1
                          have hle := card_le_card hsub
                          rw [card_erase_of_mem hb'fj] at hle; omega
                        have hw'_miss : (S \ G.neighborFinset w').card ≤ 2 := (hR_miss_fib j₁ hj₁I2 w' hw'fj).trans (by omega)
                        have hgood_ge2 : 2 ≤ ((G.neighborFinset b' ∩ S) ∩ G.neighborFinset w').card := by
                          have hsub_u : G.neighborFinset b' ∩ S ⊆
                              ((G.neighborFinset b' ∩ S) ∩ G.neighborFinset w') ∪ (S \ G.neighborFinset w') := fun s hs => by
                            by_cases hws : s ∈ G.neighborFinset w'
                            · exact mem_union_left _ (mem_inter.mpr ⟨hs, hws⟩)
                            · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_inter.mp hs).2, hws⟩)
                          have hc := (card_le_card hsub_u).trans (card_union_le _ _); omega
                        obtain ⟨U2, hU2_sub, hU2_c⟩ := exists_subset_card_eq hgood_ge2
                        refine ⟨U2, hU2_sub.trans inter_subset_left, hU2_c, fun w hw => ?_⟩
                        rw [hR_eq_w', mem_singleton] at hw
                        obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < U2.card)
                        exact ⟨u, hu, hw ▸ (G.mem_neighborFinset w' u).mp (mem_inter.mp (hU2_sub hu)).2⟩
                    obtain ⟨U2, hU2_sub, hU2_c, hU2_R⟩ := hex_U2
                    let D := insert b' Dbase ∪ U2
                    have hD_card : D.card ≤ Dbase.card + 3 := by
                      dsimp only [D]
                      have h1 := card_union_le (insert b' Dbase) U2; have h2 := card_insert_le b' Dbase; rw [hU2_c] at h1; omega
                    have hD_conn : (G.induce (D : Set V)).Connected := by
                      have hB1 : (G.induce ((insert b' Dbase : Finset V) : Set V)).Connected :=
                        connected_insert_of_adj G Dbase hDbase_conn b' a' ha'D ha'b'
                      have hB2 : IsConnectedSet G D := by
                        refine ⟨⟨b', mem_union_left _ (mem_insert_self _ _)⟩, fun x hx y hy => ?_⟩
                        have h_to_b' : ∀ t ∈ D, ReachIn G D t b' := fun t ht => by
                          rcases mem_union.mp ht with ht0 | htU
                          · exact reachIn_mono subset_union_left (reachIn_of_induce hB1 ht0 (mem_insert_self _ _))
                          · exact ⟨SimpleGraph.Walk.cons ((G.mem_neighborFinset b' t).mp (mem_inter.mp (hU2_sub htU)).1).symm SimpleGraph.Walk.nil,
                              fun w hw => by simp at hw; rcases hw with rfl | rfl; exact mem_union_right _ htU; exact mem_union_left _ (mem_insert_self _ _)⟩
                        exact reachIn_trans (h_to_b' x hx) (reachIn_symm (h_to_b' y hy))
                      exact isConnectedSet_to_induce_s6 G hB2
                    let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
                    have hUncov_sub : Uncov ⊆ (S \ G.neighborFinset b') ∪ missK := fun v hv => by
                      have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
                      rcases hpart v with hrf | hvS | hvW1 | hvR
                      · rcases hrf.symm with rfl; rcases hK_cov z (mem_insert_self _ _) with hK | hmiss
                        · exfalso; rcases hK0_dom z hK with h | ⟨d, hd, hdz'⟩
                          · exact hvnotD (mem_union_left _ (mem_insert_of_mem h))
                          · exact hvno d (mem_union_left _ (mem_insert_of_mem hd)) hdz'
                        · exact mem_union_right _ hmiss
                      · exact mem_union_left _ (mem_sdiff.mpr ⟨hvS, fun h =>
                          hvno b' (mem_union_left _ (mem_insert_self _ _)) ((G.mem_neighborFinset b' v).mp h)⟩)
                      · exfalso
                        have hnw := hW1_miss_S v hvW1
                        have hsub : U2 ⊆ S \ G.neighborFinset v := fun w hw =>
                          mem_sdiff.mpr ⟨inter_subset_right (hU2_sub hw), fun h =>
                            hvno w (mem_union_right _ hw) ((G.mem_neighborFinset v w).mp h).symm⟩
                        have hle := card_le_card hsub; omega
                      · by_cases hvf : v ∈ fib i₀
                        · rcases hK_cov v (mem_insert_of_mem hvf) with hK | hmiss
                          · exfalso; rcases hK0_dom v hK with h | ⟨d, hd, hdv⟩
                            · exact hvnotD (mem_union_left _ (mem_insert_of_mem h))
                            · exact hvno d (mem_union_left _ (mem_insert_of_mem hd)) hdv
                          · exact mem_union_right _ hmiss
                        · exfalso
                          have hvb : v ≠ b' := fun h => hvnotD (mem_union_left _ (h ▸ mem_insert_self _ _))
                          obtain ⟨u, huU, hvu⟩ := hU2_R v (mem_erase.mpr ⟨hvb, mem_sdiff.mpr ⟨hvR, hvf⟩⟩)
                          exact hvno u (mem_union_right _ huU) hvu.symm
                    have hUncov_le : Uncov.card ≤ 2 + missK.card := by
                      have h1 := (card_le_card hUncov_sub).trans (card_union_le _ _)
                      have h2 : (S \ G.neighborFinset b').card ≤ 2 := by
                        have h3 : (S \ G.neighborFinset b').card = S.card - (G.neighborFinset b' ∩ S).card := card_sdiff
                        have h4 := card_le_card (inter_subset_right : G.neighborFinset b' ∩ S ⊆ S)
                        omega
                      omega
                    have habs := cds_absorption G hConn D ⟨r₀, mem_union_left _ (mem_insert_of_mem hr₀D)⟩ hD_conn
                    have h12 : 12 ≤ Fintype.card V - D.card - Uncov.card := by have := hbudR; dsimp only [D] at *; omega
                    have h12r : (12 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h12
                    push_cast at h12r; linarith
                have hD0_conn : (G.induce ((insert a₀ ({r₀} : Finset V) : Finset V) : Set V)).Connected := by
                  by_cases har : a₀ = r₀
                  · rw [show insert a₀ ({r₀} : Finset V) = ({r₀} : Finset V) by simp [har]]
                    exact connected_insert_star G r₀ ∅ (fun _ h => absurd h (notMem_empty _))
                  · rw [show insert a₀ ({r₀} : Finset V) = insert r₀ ({a₀} : Finset V) by ext t; simp [or_comm]]
                    exact connected_insert_star G r₀ {a₀} fun t ht => by
                      rw [mem_singleton.mp ht]; exact (hK_dom a₀ ha₀K).resolve_left har
                have hD0_card : (insert a₀ ({r₀} : Finset V)).card ≤ 2 := by
                  have := card_insert_le a₀ ({r₀} : Finset V); rw [card_singleton] at this; omega
                by_cases hb₀_out : b₀ ∈ S ∨ b₀ ∈ W1 ∨ b₀ ∈ R \ fib i₀
                · exact hclose_outside K ((insert z (fib i₀)) \ K) (insert a₀ ({r₀} : Finset V)) a₀ b₀
                    (fun t ht => by by_cases htK : t ∈ K; exact Or.inl htK; exact Or.inr (mem_sdiff.mpr ⟨ht, htK⟩))
                    (fun t ht => by
                      rcases hK_dom t ht with rfl | hrt; exact Or.inl (mem_insert_of_mem (mem_singleton_self _))
                      exact Or.inr ⟨r₀, mem_insert_of_mem (mem_singleton_self _), hrt⟩)
                    (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_self _ _) hD0_conn ha₀b₀ hb₀_out
                    (fun _ => by have := hD0_card; omega) (fun _ => by have := hD0_card; omega) (fun hbRoth => by
                      have hE1 : E_oth = 1 := by
                        by_contra h0; have : E_oth = 0 := by omega
                        have hsub : R \ fib i₀ ⊆ (I2.erase i₀).biUnion fib := fun v hv => by
                          obtain ⟨j, hjI2, hvj⟩ := mem_biUnion.mp (mem_sdiff.mp hv).1
                          exact mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨fun h => (mem_sdiff.mp hv).2 (h ▸ hvj), hjI2⟩, hvj⟩
                        have hc : (R \ fib i₀).card = 0 := by
                          have h1 := (card_le_card hsub).trans card_biUnion_le
                          have h2 : ∑ j ∈ I2.erase i₀, (fib j).card ≤ 2 * E_oth := by
                            dsimp only [E_oth]; rw [mul_sum]
                            exact sum_le_sum fun j hj => by have := (mem_filter.mp (mem_of_mem_erase hj)).2; omega
                          omega
                        rw [card_eq_zero.mp hc] at hbRoth; exact notMem_empty b₀ hbRoth
                      have := hD0_card; exact ⟨hE1, by omega, by omega⟩)
                · have hb₀_miss : b₀ ∈ (insert z (fib i₀)) \ K := by
                    rcases hpart b₀ with rfl | hb₀S | hb₀W1 | hb₀R
                    · exact mem_sdiff.mpr ⟨mem_insert_self _ _, hb₀K⟩
                    · exact absurd (Or.inl hb₀S) hb₀_out
                    · exact absurd (Or.inr (Or.inl hb₀W1)) hb₀_out
                    · by_cases hbf : b₀ ∈ fib i₀
                      · exact mem_sdiff.mpr ⟨mem_insert_of_mem hbf, hb₀K⟩
                      · exact absurd (Or.inr (Or.inr (mem_sdiff.mpr ⟨hb₀R, hbf⟩))) hb₀_out
                  have hmiss_ge1 : 1 ≤ ((insert z (fib i₀)) \ K).card := card_pos.mpr ⟨b₀, hb₀_miss⟩
                  have hfi₀_7 : (fib i₀).card = 7 := by omega
                  have hΔ8 : Δ = 8 := by omega
                  have hE0 : E_oth = 0 := by omega
                  have hR_eq_f : R = fib i₀ := by
                    refine eq_of_subset_of_card_le (fun v hv => by
                      by_contra hnv; have := hR_oth_ub; have := card_pos.mpr ⟨v, mem_sdiff.mpr ⟨hv, hnv⟩⟩; omega)
                      (by exact card_le_card (subset_biUnion_of_mem fib hi₀I2))
                  have hmiss_eq1 : (insert z (fib i₀)) \ K = {b₀} := by
                    refine (eq_of_subset_of_card_le (singleton_subset_iff.mpr hb₀_miss) ?_).symm
                    rw [card_singleton]; omega
                  let K' := insert z (fib i₀)
                  have hK'_eq : K' = insert b₀ K := by
                    ext t; simp only [K', mem_insert]; constructor
                    · intro ht; by_cases htb : t = b₀; exact Or.inl htb
                      by_contra hntK; have : t ∈ ({b₀} : Finset V) := hmiss_eq1 ▸ mem_sdiff.mpr ⟨Or.elim ht (fun h => h ▸ mem_insert_self _ _) (fun h => mem_insert_of_mem h), fun h => hntK (Or.inr h)⟩
                      exact htb (mem_singleton.mp this)
                    · rintro (rfl | htK)
                      · exact mem_insert.mp (mem_sdiff.mp hb₀_miss).1
                      · exact mem_insert.mp (mem_inter.mp htK).1
                  have hK'_conn : (G.induce (K' : Set V)).Connected := by
                    rw [hK'_eq]; exact connected_insert_of_adj G K hK_conn b₀ a₀ ha₀K ha₀b₀
                  have hx₀_nK' : x₀ ∉ K' := fun h => by
                    rcases mem_insert.mp h with h1 | h2; exact hzW1 (h1 ▸ hx₀W1)
                    exact (Finset.disjoint_left.mp hdisj_W1R) hx₀W1 (mem_biUnion.mpr ⟨i₀, hi₀I2, h2⟩)
                  obtain ⟨a', ha'K', b', hb'K', ha'b'⟩ :=
                    exists_edge_leaving_k1 G hConn K' ⟨r₀, mem_insert_of_mem hr₀_fib⟩
                      ⟨x₀, mem_sdiff.mpr ⟨mem_univ x₀, hx₀_nK'⟩⟩
                  have hb'_out : b' ∈ S ∨ b' ∈ W1 ∨ b' ∈ R \ fib i₀ := by
                    rcases hpart b' with hrf | hb'S | hb'W1 | hb'R
                    · rcases hrf.symm with rfl; exact absurd (mem_insert_self z (fib i₀)) hb'K'
                    · exact Or.inl hb'S
                    · exact Or.inr (Or.inl hb'W1)
                    · exact absurd (mem_insert_of_mem (hR_eq_f ▸ hb'R)) hb'K'
                  by_cases ha'b₀ : a' = b₀
                  · let Dbase' : Finset V := {r₀, a₀, b₀}
                    have hD'_card : Dbase'.card ≤ 3 := by
                      dsimp only [Dbase']
                      have h1 := card_insert_le r₀ ({a₀, b₀} : Finset V); have h2 := card_insert_le a₀ ({b₀} : Finset V)
                      rw [card_singleton] at h2; omega
                    have hD'_conn : (G.induce (Dbase' : Set V)).Connected := by
                      have h1 := connected_insert_of_adj G (insert a₀ ({r₀} : Finset V)) hD0_conn b₀ a₀ (mem_insert_self _ _) ha₀b₀
                      have heqD : insert b₀ (insert a₀ ({r₀} : Finset V)) = Dbase' := by
                        ext t; simp only [Dbase', mem_insert, mem_singleton, or_comm, or_left_comm]
                      exact (congrArg (fun X : Finset V => (G.induce (X : Set V)).Connected) heqD).mp h1
                    exact hclose_outside K' ∅ Dbase' b₀ b' (fun t ht => Or.inl ht)
                      (fun t ht => by
                        by_cases htb : t = b₀; exact Or.inl (by simp [Dbase', htb])
                        have htK : t ∈ K := by
                          by_contra hntK; have : t ∈ ({b₀} : Finset V) := hmiss_eq1 ▸ mem_sdiff.mpr ⟨ht, hntK⟩
                          exact htb (mem_singleton.mp this)
                        rcases hK_dom t htK with rfl | hrt; exact Or.inl (by simp [Dbase'])
                        exact Or.inr ⟨r₀, by simp [Dbase'], hrt⟩)
                      (by simp [Dbase']) (by simp [Dbase']) hD'_conn (ha'b₀ ▸ ha'b') hb'_out
                      (fun _ => by have := hD'_card; rw [card_empty]; omega)
                      (fun _ => by have := hD'_card; rw [card_empty]; omega)
                      (fun h => False.elim ((mem_sdiff.mp h).2 (hR_eq_f ▸ (mem_sdiff.mp h).1)))
                  · have ha'K : a' ∈ K := by
                      by_contra hnaK; have : a' ∈ ({b₀} : Finset V) := hmiss_eq1 ▸ mem_sdiff.mpr ⟨ha'K', hnaK⟩
                      exact ha'b₀ (mem_singleton.mp this)
                    let Dbase' : Finset V := insert a' {r₀}
                    have hD'_card : Dbase'.card ≤ 2 := by
                      have := card_insert_le a' ({r₀} : Finset V); rw [card_singleton] at this; omega
                    have hD'_conn : (G.induce (Dbase' : Set V)).Connected := by
                      by_cases har : a' = r₀
                      · rw [show Dbase' = {r₀} by simp [Dbase', har]]; exact connected_insert_star G r₀ ∅ (fun _ h => absurd h (notMem_empty _))
                      · rw [show Dbase' = insert r₀ ({a'} : Finset V) by ext t; simp [Dbase', or_comm]]
                        exact connected_insert_star G r₀ {a'} fun t ht => by
                          rw [mem_singleton.mp ht]; exact (hK_dom a' ha'K).resolve_left har
                    exact hclose_outside K {b₀} Dbase' a' b'
                      (fun t ht => by by_cases htK : t ∈ K; exact Or.inl htK; exact Or.inr (hmiss_eq1 ▸ mem_sdiff.mpr ⟨ht, htK⟩))
                      (fun t ht => by
                        rcases hK_dom t ht with rfl | hrt; exact Or.inl (mem_insert_of_mem (mem_singleton_self _))
                        exact Or.inr ⟨r₀, mem_insert_of_mem (mem_singleton_self _), hrt⟩)
                      (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_self _ _) hD'_conn ha'b' hb'_out
                      (fun _ => by have := hD'_card; rw [card_singleton]; omega)
                      (fun _ => by have := hD'_card; rw [card_singleton]; omega)
                      (fun h => False.elim ((mem_sdiff.mp h).2 (hR_eq_f ▸ (mem_sdiff.mp h).1)))
      · push Not at hnonadj
        have hW1_sub_z : W1 ⊆ G.neighborFinset z := fun w hw => (G.mem_neighborFinset z w).mpr (hnonadj w hw)
        have hW1_le5 : W1.card ≤ 5 := by
          have := card_le_card hW1_sub_z; rw [G.card_neighborFinset_eq_degree] at this; omega
        have hI2_ge : a + 1 ≤ I2.card := by omega
        have ha12 : a = 1 ∨ a = 2 := by omega
        obtain ⟨w₁, hw₁W1⟩ := card_pos.mp (by omega : 0 < W1.card)
        have hzw₁ : G.Adj z w₁ := hnonadj w₁ hw₁W1
        let A₁ := G.neighborFinset w₁ ∩ S
        have hA₁_card : 5 ≤ A₁.card := by
          have := hW1_miss_S w₁ hw₁W1
          have h1 := card_le_card (inter_subset_right : A₁ ⊆ S)
          rw [card_sdiff] at this
          dsimp only [A₁] at *; omega
        have hW1_dom_auto : ∀ U ∈ A₁.powersetCard (a + 1), ∀ v ∈ W1.erase w₁, ∃ w ∈ U, G.Adj w v := by
          intro U hU v hv
          obtain ⟨hUA, hUa⟩ := mem_powersetCard.mp hU
          have hSmiss : (S \ G.neighborFinset v).card ≤ a := hW1_miss_S v (mem_erase.mp hv).2
          by_contra hnoU; push Not at hnoU
          have hsub : U ⊆ S \ G.neighborFinset v := fun w hw =>
            mem_sdiff.mpr ⟨inter_subset_right (hUA hw), fun h => hnoU w hw ((G.mem_neighborFinset v w).mp h).symm⟩
          have hle := card_le_card hsub; omega
        have hclose_II : ∀ m : ℕ, (a + 2) + a + m ≤ Δ →
            ∑ v ∈ R, ((A₁ \ G.neighborFinset v).powersetCard (a + 1)).card < (m + 1) * (A₁.powersetCard (a + 1)).card → False := by
          intro m hbud hsum_lt
          obtain ⟨U, hUmem, hUm⟩ := exists_lt_miss_powersetCard_s6 G A₁ R (a + 1) (m + 1) hsum_lt
          obtain ⟨hUA, _⟩ := mem_powersetCard.mp hUmem
          let D := insert w₁ U
          have hD_card : D.card ≤ a + 2 := (card_insert_le w₁ U).trans (by omega)
          have hD_conn : (G.induce (D : Set V)).Connected :=
            connected_insert_star G w₁ U fun w hw => (G.mem_neighborFinset w₁ w).mp (mem_inter.mp (hUA hw)).1
          let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
          let Rmiss := R.filter (fun v => ∀ w ∈ U, ¬ G.Adj w v)
          have hUncov_sub : Uncov ⊆ (S \ A₁) ∪ Rmiss := fun v hv => by
            have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
            rcases hpart v with rfl | hvS | hvW1 | hvR
            · exact absurd hzw₁.symm (hvno w₁ (mem_insert_self _ _))
            · exact mem_union_left _ (mem_sdiff.mpr ⟨hvS, fun h =>
                hvno w₁ (mem_insert_self _ _) ((G.mem_neighborFinset w₁ v).mp (mem_inter.mp h).1)⟩)
            · exfalso
              by_cases hvw : v = w₁; exact hvnotD (hvw ▸ mem_insert_self _ _)
              obtain ⟨w, hwU, hwv⟩ := hW1_dom_auto U hUmem v (mem_erase.mpr ⟨hvw, hvW1⟩)
              exact hvno w (mem_insert_of_mem hwU) hwv
            · exact mem_union_right _ (mem_filter.mpr ⟨hvR, fun w hw => hvno w (mem_insert_of_mem hw)⟩)
          have hSA_le : (S \ A₁).card ≤ a := by
            have h1 : (S \ A₁).card = S.card - A₁.card := by rw [card_sdiff, inter_eq_left.mpr inter_subset_right]
            have h2 := card_le_card (inter_subset_right : A₁ ⊆ S); omega
          have hRmiss_le : Rmiss.card ≤ m := by dsimp only [Rmiss]; omega
          have hUncov_le : Uncov.card ≤ a + m := (card_le_card hUncov_sub).trans ((card_union_le _ _).trans (by omega))
          have habs := cds_absorption G hConn D ⟨w₁, mem_insert_self _ _⟩ hD_conn
          have h12 : 12 ≤ Fintype.card V - D.card - Uncov.card := by dsimp only [D] at *; omega
          have h12r : (12 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h12
          push_cast at h12r; linarith
        rcases ha12 with rfl | rfl
        · -- a = 1 (5 <= Delta <= 8, 2 <= I2.card <= Delta - 2)
          have hRz_le : (R ∩ G.neighborFinset z).card ≤ I2.card - 2 := by
            have hdj : Disjoint W1 (R ∩ G.neighborFinset z) := hdisj_W1R.mono_right inter_subset_left
            have hsub : W1 ∪ (R ∩ G.neighborFinset z) ⊆ G.neighborFinset z := union_subset hW1_sub_z inter_subset_right
            have h1 := card_le_card hsub; rw [card_union_of_disjoint hdj, G.card_neighborFinset_eq_degree] at h1; omega
          by_cases hlow : ∀ i ∈ I2, (fib i).card ≤ 5 ∨ ∀ r ∈ fib i, 2 ≤ (G.neighborFinset r ∩ S).card
          · have hsum_lt : ∑ v ∈ R, ((A₁ \ G.neighborFinset v).powersetCard 2).card < (Δ - 3) * (A₁.powersetCard 2).card := by
              rw [card_powersetCard]
              have hch5 : 10 ≤ Nat.choose A₁.card 2 := by
                have hch_le := Nat.choose_le_choose 2 hA₁_card; have h52 : Nat.choose 5 2 = 10 := by decide
                omega
              have hconv : ∀ p, 1 ≤ p → p ≤ 4 → (p + 1) * Nat.choose p 2 ≤ 10 * (p - 1) := fun p hp1 hp4 => by
                interval_cases p <;> decide
              have h1 : ∀ v ∈ R, ((A₁ \ G.neighborFinset v).powersetCard 2).card ≤
                  (if v ∈ R ∩ G.neighborFinset z then 4 else 0) +
                  ∑ i ∈ I2, if v ∈ fib i then (if (fib i).card ≤ 5 then Nat.choose ((fib i).card - 1) 2 else 6) else 0 := fun v hv => by
                obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
                have hfi2 : 2 ≤ (fib i).card := (mem_filter.mp hi).2
                have hsingle : (∑ j ∈ I2, if v ∈ fib j then (if (fib j).card ≤ 5 then Nat.choose ((fib j).card - 1) 2 else 6) else 0) =
                    (if (fib i).card ≤ 5 then Nat.choose ((fib i).card - 1) 2 else 6) := by
                  rw [sum_eq_single i]
                  · rw [if_pos hvi]
                  · intro j _ hji; rw [if_neg fun hvj => (Finset.disjoint_left.mp (hfib_disj (mem_univ i) (mem_univ j) hji.symm)) hvi hvj]
                  · intro hni; exact absurd hi hni
                rw [hsingle, card_powersetCard]
                have hsub : A₁ \ G.neighborFinset v ⊆ S \ G.neighborFinset v := sdiff_subset_sdiff inter_subset_right Subset.rfl
                by_cases hle5 : (fib i).card ≤ 5
                · rw [if_pos hle5]
                  by_cases hvz : G.Adj z v
                  · rw [if_pos (mem_inter.mpr ⟨hv, (G.mem_neighborFinset z v).mpr hvz⟩)]
                    have hm := (card_le_card hsub).trans (hR_miss_fib i hi v hvi)
                    have hch := Nat.choose_le_choose 2 (show (A₁ \ G.neighborFinset v).card ≤ ((fib i).card - 1) + 1 by omega)
                    have hstep : Nat.choose (((fib i).card - 1) + 1) 2 ≤ Nat.choose ((fib i).card - 1) 2 + 4 := by
                      have hfi5 : (fib i).card ≤ 5 := hle5
                      interval_cases (fib i).card <;> decide
                    omega
                  · rw [if_neg fun h => hvz ((G.mem_neighborFinset z v).mp (mem_inter.mp h).2)]
                    have hm := (card_le_card hsub).trans (hR_miss_fib_nz i hi v hvi hvz)
                    have := Nat.choose_le_choose 2 (show (A₁ \ G.neighborFinset v).card ≤ (fib i).card - 1 by omega)
                    omega
                · rw [if_neg hle5]
                  have hdeg2 : 2 ≤ (G.neighborFinset v ∩ S).card := (hlow i hi).resolve_left hle5 v hvi
                  have hm : (A₁ \ G.neighborFinset v).card ≤ 4 := (card_le_card hsub).trans (by
                    have h1 : (S \ G.neighborFinset v).card = S.card - (G.neighborFinset v ∩ S).card := card_sdiff
                    have h2 := card_le_card (inter_subset_right : G.neighborFinset v ∩ S ⊆ S)
                    omega)
                  have := Nat.choose_le_choose 2 hm; have : Nat.choose 4 2 = 6 := by decide
                  omega
              have hle_sum : ∑ v ∈ R, ((A₁ \ G.neighborFinset v).powersetCard 2).card ≤
                  4 * (I2.card - 2) + 10 * (Δ - 2 - I2.card) := by
                calc _ ≤ ∑ v ∈ R, ((if v ∈ R ∩ G.neighborFinset z then 4 else 0) +
                        ∑ i ∈ I2, if v ∈ fib i then (if (fib i).card ≤ 5 then Nat.choose ((fib i).card - 1) 2 else 6) else 0) := sum_le_sum h1
                  _ = (∑ v ∈ R, if v ∈ R ∩ G.neighborFinset z then 4 else 0) +
                        ∑ i ∈ I2, ∑ v ∈ R, if v ∈ fib i then (if (fib i).card ≤ 5 then Nat.choose ((fib i).card - 1) 2 else 6) else 0 := by
                      rw [sum_add_distrib, sum_comm]
                  _ ≤ 4 * (I2.card - 2) + 10 * (Δ - 2 - I2.card) := by
                      have hz_part : (∑ v ∈ R, if v ∈ R ∩ G.neighborFinset z then 4 else 0) ≤ 4 * (I2.card - 2) := by
                        rw [← sum_filter, show R.filter (fun v => v ∈ R ∩ G.neighborFinset z) = R ∩ G.neighborFinset z from by
                          ext v; simp [mem_filter, mem_inter], sum_const, smul_eq_mul, mul_comm]
                        exact Nat.mul_le_mul_left _ hRz_le
                      have hfib_part : ∑ i ∈ I2, ∑ v ∈ R, (if v ∈ fib i then (if (fib i).card ≤ 5 then Nat.choose ((fib i).card - 1) 2 else 6) else 0) ≤
                          10 * (Δ - 2 - I2.card) := by
                        have hsum_m2 : ∑ i ∈ I2, ((fib i).card - 2) = Δ - 2 - I2.card := by
                          have hadd : ∑ i ∈ I2, ((fib i).card - 2 + 1) = ∑ i ∈ I2, ((fib i).card - 1) :=
                            sum_congr rfl fun i hi => by have := (mem_filter.mp hi).2; omega
                          rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at hadd; omega
                        calc _ = ∑ i ∈ I2, (fib i).card * (if (fib i).card ≤ 5 then Nat.choose ((fib i).card - 1) 2 else 6) :=
                              sum_congr rfl fun i hi => by
                                rw [← sum_filter, show R.filter (fun v => v ∈ fib i) = fib i from by
                                  ext v; simp only [mem_filter, and_iff_right_iff_imp]; intro hv; exact mem_biUnion.mpr ⟨i, hi, hv⟩,
                                  sum_const, smul_eq_mul]
                          _ ≤ ∑ i ∈ I2, 10 * ((fib i).card - 2) := sum_le_sum fun i hi => by
                              have hfi2 : 2 ≤ (fib i).card := (mem_filter.mp hi).2
                              by_cases hle5 : (fib i).card ≤ 5
                              · rw [if_pos hle5]
                                have heq1 : (fib i).card = ((fib i).card - 1) + 1 := by omega
                                have heq2 : (fib i).card - 2 = ((fib i).card - 1) - 1 := by omega
                                rw [heq2, heq1]; exact hconv ((fib i).card - 1) (by omega) (by omega)
                              · rw [if_neg hle5]; omega
                          _ = 10 * ∑ i ∈ I2, ((fib i).card - 2) := by rw [← mul_sum]
                          _ = 10 * (Δ - 2 - I2.card) := by rw [hsum_m2]
                      omega
              have hlt_10 : 4 * (I2.card - 2) + 10 * (Δ - 2 - I2.card) < (Δ - 3) * 10 := by omega
              have hmul : (Δ - 3) * 10 ≤ (Δ - 3) * Nat.choose A₁.card 2 := Nat.mul_le_mul_left _ hch5
              omega
            exact hclose_II (Δ - 4) (by omega) (by simpa [show Δ - 4 + 1 = Δ - 3 by omega] using hsum_lt)
          · push Not at hlow
            obtain ⟨i₀, hi₀I2, hfi₀_6, r₀, hr₀_fib, hr₀_S1⟩ := hlow
            have hΔ8 : Δ = 8 := by
              have hsplit := add_sum_erase I2 (fun j => (fib j).card - 1) hi₀I2
              have hpos : 1 ≤ ∑ j ∈ I2.erase i₀, ((fib j).card - 1) := by
                obtain ⟨j, hj⟩ := card_pos.mp (by rw [card_erase_of_mem hi₀I2]; omega : 0 < (I2.erase i₀).card)
                have h1 := single_le_sum (fun k _ => Nat.zero_le ((fib k).card - 1)) hj
                have := (mem_filter.mp (mem_of_mem_erase hj)).2; omega
              omega
            have hI2_2 : I2.card = 2 := by
              have hsplit := add_sum_erase I2 (fun j => (fib j).card - 1) hi₀I2
              have hge : I2.card - 1 ≤ ∑ j ∈ I2.erase i₀, ((fib j).card - 1) := by
                calc I2.card - 1 = ∑ _j ∈ I2.erase i₀, 1 := by rw [sum_const, card_erase_of_mem hi₀I2, smul_eq_mul, mul_one]
                  _ ≤ _ := sum_le_sum fun j hj => by have := (mem_filter.mp (mem_of_mem_erase hj)).2; omega
              omega
            have hW1_5 : W1.card = 5 := by omega
            have hNz_eq : G.neighborFinset z = W1 := eq_of_subset_of_card_le hW1_sub_z
              (by rw [G.card_neighborFinset_eq_degree]; omega) |>.symm
            have hRz_not : ∀ r ∈ R, ¬ G.Adj z r := fun r hr hadj => by
              have : r ∈ W1 := hNz_eq ▸ (G.mem_neighborFinset z r).mpr hadj
              exact (Finset.disjoint_left.mp hdisj_W1R) this hr
            have hfi₀_6eq : (fib i₀).card = 6 := by
              have hsplit := add_sum_erase I2 (fun j => (fib j).card - 1) hi₀I2
              have hge : 1 ≤ ∑ j ∈ I2.erase i₀, ((fib j).card - 1) := by
                obtain ⟨j, hj⟩ := card_pos.mp (by rw [card_erase_of_mem hi₀I2]; omega : 0 < (I2.erase i₀).card)
                have h1 := single_le_sum (fun k _ => Nat.zero_le ((fib k).card - 1)) hj
                have := (mem_filter.mp (mem_of_mem_erase hj)).2; omega
              omega
            obtain ⟨j₁, hj₁⟩ := card_eq_one.mp (by rw [card_erase_of_mem hi₀I2, hI2_2] : (I2.erase i₀).card = 1)
            have hj₁I2 : j₁ ∈ I2 := mem_of_mem_erase (hj₁ ▸ mem_singleton_self j₁)
            have hj₁_ne : j₁ ≠ i₀ := (mem_erase.mp (hj₁ ▸ mem_singleton_self j₁)).1
            have hfj₁_2 : (fib j₁).card = 2 := by
              have hsplit := add_sum_erase I2 (fun j => (fib j).card - 1) hi₀I2
              rw [hj₁, sum_singleton] at hsplit; omega
            have hr₀R : r₀ ∈ R := mem_biUnion.mpr ⟨i₀, hi₀I2, hr₀_fib⟩
            obtain ⟨⟨hr₀z, hr₀nS⟩, hfr₀⟩ := (mem_filter.mp hr₀_fib).2
            have hr₀_sub : G.neighborFinset r₀ ⊆ ((fib i₀).erase r₀) ∪ (G.neighborFinset r₀ ∩ S) := fun t ht => by
              have hrt := (G.mem_neighborFinset r₀ t).mp ht
              by_cases htz : t = z; exact absurd (htz ▸ hrt.symm) (hRz_not r₀ hr₀R)
              by_cases htS : t ∈ S; exact mem_union_right _ (mem_inter.mpr ⟨ht, htS⟩)
              exact mem_union_left _ (mem_erase.mpr ⟨hrt.ne.symm, mem_filter.mpr ⟨mem_univ t, ⟨htz, htS⟩,
                (hno ⟨r₀, hr₀z, hr₀nS⟩ ⟨t, htz, htS⟩ hrt).symm.trans hfr₀⟩⟩)
            have hdeg_r₀ := hrest r₀ hr₀z; rw [← G.card_neighborFinset_eq_degree] at hdeg_r₀
            have h1 : (G.neighborFinset r₀).card ≤ ((fib i₀).erase r₀).card + (G.neighborFinset r₀ ∩ S).card :=
              (card_le_card hr₀_sub).trans (card_union_le _ _)
            rw [card_erase_of_mem hr₀_fib, hfi₀_6eq] at h1
            have hr₀_S_eq1 : (G.neighborFinset r₀ ∩ S).card = 1 := by omega
            have hr₀_dom_fi0 : ∀ t ∈ fib i₀, t = r₀ ∨ G.Adj r₀ t := fun t ht => by
              by_cases htr : t = r₀; exact Or.inl htr
              have heq : G.neighborFinset r₀ ∩ (fib i₀).erase r₀ = (fib i₀).erase r₀ := by
                refine eq_of_subset_of_card_le inter_subset_right ?_
                have hsub2 : G.neighborFinset r₀ ⊆ (G.neighborFinset r₀ ∩ (fib i₀).erase r₀) ∪ (G.neighborFinset r₀ ∩ S) := fun y hy => by
                  rcases mem_union.mp (hr₀_sub hy) with hF | hS'
                  · exact mem_union_left _ (mem_inter.mpr ⟨hy, hF⟩)
                  · exact mem_union_right _ hS'
                have hc2 := (card_le_card hsub2).trans (card_union_le _ _)
                rw [card_erase_of_mem hr₀_fib, hfi₀_6eq]; omega
              exact Or.inr ((G.mem_neighborFinset r₀ t).mp (mem_inter.mp (heq ▸ mem_erase.mpr ⟨htr, ht⟩)).1)
            obtain ⟨u₁, hu₁⟩ := card_eq_one.mp hr₀_S_eq1
            have hu₁S : u₁ ∈ S := (mem_inter.mp (hu₁ ▸ mem_singleton_self u₁)).2
            have hr₀u₁ : G.Adj r₀ u₁ := (G.mem_neighborFinset r₀ u₁).mp (mem_inter.mp (hu₁ ▸ mem_singleton_self u₁)).1
            have hR_part : ∀ r ∈ R, r ∈ fib i₀ ∨ r ∈ fib j₁ := fun r hr => by
              obtain ⟨k, hkI2, hrk⟩ := mem_biUnion.mp hr
              have hI2_eq : I2 = {i₀, j₁} := (eq_of_subset_of_card_le (insert_subset hi₀I2 (singleton_subset_iff.mpr hj₁I2))
                (by rw [card_pair hj₁_ne.symm]; omega)).symm
              rw [hI2_eq] at hkI2
              rcases mem_insert.mp hkI2 with rfl | hk'; exact Or.inl hrk; rw [mem_singleton.mp hk'] at hrk; exact Or.inr hrk
            by_cases hex_wu1 : ∃ w ∈ W1, G.Adj w u₁
            · obtain ⟨w, hwW1, hwu₁⟩ := hex_wu1
              obtain ⟨u₂, hu₂⟩ := card_pos.mp (by
                have hsub : (G.neighborFinset w ∩ S).erase u₁ ⊆ S := (erase_subset _ _).trans inter_subset_right
                have h1 : 5 ≤ (G.neighborFinset w ∩ S).card := by
                  have := hW1_miss_S w hwW1; have := card_le_card (inter_subset_right : G.neighborFinset w ∩ S ⊆ S)
                  rw [card_sdiff] at *; omega
                rw [card_erase_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset w u₁).mpr hwu₁, hu₁S⟩)]; omega :
                0 < ((G.neighborFinset w ∩ S).erase u₁).card)
              have hu₂ne : u₂ ≠ u₁ := (mem_erase.mp hu₂).1
              have hu₂S : u₂ ∈ S := (mem_inter.mp (mem_erase.mp hu₂).2).2
              have hwu₂ : G.Adj w u₂ := (G.mem_neighborFinset w u₂).mp (mem_inter.mp (mem_erase.mp hu₂).2).1
              let D : Finset V := {r₀, u₁, w, u₂}
              have hD_card : D.card ≤ 4 := by
                dsimp only [D]
                have h1 := card_insert_le r₀ ({u₁, w, u₂} : Finset V); have h2 := card_insert_le u₁ ({w, u₂} : Finset V)
                have h3 := card_insert_le w ({u₂} : Finset V); rw [card_singleton] at h3; omega
              have hD_conn : (G.induce (D : Set V)).Connected := by
                have h1 := isConnectedSet_pair_s6 G hwu₁.symm
                have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self u₁ _) hr₀u₁
                have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))) hwu₂.symm
                have hD_is : IsConnectedSet G D := by
                  have heqD : insert u₂ (insert r₀ ({u₁, w} : Finset V)) = D := by
                    ext t; simp only [D, mem_insert, mem_singleton, or_comm, or_left_comm]
                  exact (congrArg (IsConnectedSet G) heqD).mp h3
                exact isConnectedSet_to_induce_s6 G hD_is
              let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
              have hUncov_sub : Uncov ⊆ (S \ G.neighborFinset w) ∪ fib j₁ := fun v hv => by
                have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
                rcases hpart v with rfl | hvS | hvW1 | hvR
                · exact absurd (hnonadj w hwW1).symm (hvno w (by simp [D]))
                · exact mem_union_left _ (mem_sdiff.mpr ⟨hvS, fun h => hvno w (by simp [D]) ((G.mem_neighborFinset w v).mp h)⟩)
                · exfalso
                  have hnw := hW1_miss_S v hvW1
                  have hsub : {u₁, u₂} ⊆ S \ G.neighborFinset v := fun t ht => by
                    rcases mem_insert.mp ht with hrf | ht'
                    · rcases hrf.symm with rfl; exact mem_sdiff.mpr ⟨hu₁S, fun h => hvno u₁ (by simp [D]) ((G.mem_neighborFinset v u₁).mp h).symm⟩
                    · rw [mem_singleton.mp ht']; exact mem_sdiff.mpr ⟨hu₂S, fun h => hvno u₂ (by simp [D]) ((G.mem_neighborFinset v u₂).mp h).symm⟩
                  have hle := card_le_card hsub; rw [card_pair hu₂ne.symm] at hle; omega
                · rcases hR_part v hvR with hfi | hfj
                  · exfalso; rcases hr₀_dom_fi0 v hfi with h | h
                    · exact hvnotD (h ▸ by simp [D])
                    · exact hvno r₀ (by simp [D]) h
                  · exact mem_union_right _ hfj
              have hUncov_le : Uncov.card ≤ 3 := by
                have h1 := (card_le_card hUncov_sub).trans (card_union_le _ _)
                have h2 := hW1_miss_S w hwW1; omega
              have habs := cds_absorption G hConn D ⟨r₀, by simp [D]⟩ hD_conn
              have h12 : 12 ≤ Fintype.card V - D.card - Uncov.card := by dsimp only [D] at *; omega
              have h12r : (12 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h12
              push_cast at h12r; linarith
            · push Not at hex_wu1
              have hW1_eq_Su1 : ∀ w ∈ W1, G.neighborFinset w ∩ S = S.erase u₁ := fun w hw => by
                refine eq_of_subset_of_card_le (fun t ht => mem_erase.mpr ⟨fun h => hex_wu1 w hw (h ▸ (G.mem_neighborFinset w t).mp (mem_inter.mp ht).1), (mem_inter.mp ht).2⟩) ?_
                have h1 := hW1_miss_S w hw; have h2 := card_le_card (inter_subset_right : G.neighborFinset w ∩ S ⊆ S)
                rw [card_sdiff] at h1; rw [card_erase_of_mem hu₁S]; omega
              have hu₁_nW1 : ∀ w ∈ W1, ¬ G.Adj u₁ w := fun w hw h => hex_wu1 w hw h.symm
              have hK_nW1 : fib i₀ ∪ {u₁} ⊆ Finset.univ := subset_univ _
              have hw₁_nK : w₁ ∉ insert u₁ (fib i₀) := fun h => by
                rcases mem_insert.mp h with h1 | h2
                · simp only [W1, mem_biUnion, fib, mem_filter] at hw₁W1
                  obtain ⟨_, _, _, ⟨_, hnoS⟩, _⟩ := hw₁W1; exact hnoS (h1 ▸ hu₁S)
                · exact (Finset.disjoint_left.mp hdisj_W1R) hw₁W1 (mem_biUnion.mpr ⟨i₀, hi₀I2, h2⟩)
              obtain ⟨a', ha'K, b', hb'K, ha'b'⟩ :=
                exists_edge_leaving_k1 G hConn (insert u₁ (fib i₀)) ⟨r₀, mem_insert_of_mem hr₀_fib⟩
                  ⟨w₁, mem_sdiff.mpr ⟨mem_univ w₁, hw₁_nK⟩⟩
              have hb'_nW1_if : a' = u₁ → b' ∉ W1 := fun ha' hbw => hb'K |> fun _ => hu₁_nW1 b' hbw (ha' ▸ ha'b')
              have ha'_conn : (G.induce ((insert b' (insert r₀ ({a', u₁} : Finset V)) : Finset V) : Set V)).Connected := by
                have hB0 : IsConnectedSet G ({r₀, u₁} : Finset V) := isConnectedSet_pair_s6 G hr₀u₁
                have hB1 : IsConnectedSet G (insert a' ({r₀, u₁} : Finset V)) := by
                  rcases mem_insert.mp ha'K with rfl | ha'f
                  · rwa [insert_eq_of_mem (mem_insert_of_mem (mem_singleton_self _))]
                  · rcases hr₀_dom_fi0 a' ha'f with rfl | hra
                    · rwa [insert_eq_of_mem (mem_insert_self _ _)]
                    · exact isConnectedSet_insert_of_adj G hB0 (mem_insert_self _ _) hra.symm
                have hB2 : IsConnectedSet G (insert b' (insert a' ({r₀, u₁} : Finset V))) :=
                  isConnectedSet_insert_of_adj G hB1 (mem_insert_self _ _) ha'b'.symm
                have heq : insert b' (insert a' ({r₀, u₁} : Finset V)) = insert b' (insert r₀ ({a', u₁} : Finset V)) := by
                  ext t; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]
                exact isConnectedSet_to_induce_s6 G ((congrArg (IsConnectedSet G) heq).mp hB2)
              have hb'_cases : b' = z ∨ b' ∈ S.erase u₁ ∨ b' ∈ fib j₁ := by
                rcases hpart b' with rfl | hb'S | hb'W1 | hb'R
                · exact Or.inl rfl
                · exact Or.inr (Or.inl (mem_erase.mpr ⟨fun h => hb'K (h ▸ mem_insert_self _ _), hb'S⟩))
                · exfalso
                  rcases mem_insert.mp ha'K with rfl | ha'f
                  · exact hu₁_nW1 b' hb'W1 ha'b'
                  · have ha'z : a' ≠ z := (mem_filter.mp ha'f).2.1.1
                    have ha'nS : a' ∉ S := (mem_filter.mp ha'f).2.1.2
                    have ha'S : a' ∈ S := hW1_N b' hb'W1 (mem_erase.mpr ⟨ha'z, (G.mem_neighborFinset b' a').mpr ha'b'.symm⟩)
                    exact False.elim (ha'nS ha'S)
                · exact Or.inr (Or.inr ((hR_part b' hb'R).resolve_left fun h => hb'K (mem_insert_of_mem h)))
              rcases hb'_cases with hb'z | hb'S | hb'fj
              · obtain ⟨u₂, hu₂⟩ := card_pos.mp (by rw [card_erase_of_mem hu₁S]; omega : 0 < (S.erase u₁).card)
                have hu₂S : u₂ ∈ S := (mem_erase.mp hu₂).2
                have hw₁u₂ : G.Adj w₁ u₂ := (G.mem_neighborFinset w₁ u₂).mp (mem_inter.mp (hW1_eq_Su1 w₁ hw₁W1 ▸ hu₂)).1
                have ha'u₁ : a' = u₁ := by
                  rcases mem_insert.mp ha'K with ha'u | ha'f; exact ha'u
                  exact absurd (hb'z ▸ ha'b'.symm) (hRz_not a' (mem_biUnion.mpr ⟨i₀, hi₀I2, ha'f⟩))
                let D : Finset V := {r₀, u₁, z, w₁, u₂}
                have hD_card : D.card ≤ 5 := by
                  dsimp only [D]
                  have h1 := card_insert_le r₀ ({u₁, z, w₁, u₂} : Finset V); have h2 := card_insert_le u₁ ({z, w₁, u₂} : Finset V)
                  have h3 := card_insert_le z ({w₁, u₂} : Finset V); have h4 := card_insert_le w₁ ({u₂} : Finset V)
                  rw [card_singleton] at h4; omega
                have hD_conn : (G.induce (D : Set V)).Connected := by
                  have h1 := isConnectedSet_pair_s6 G hr₀u₁
                  have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self _)) (ha'u₁ ▸ hb'z ▸ ha'b').symm
                  have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self _ _) hzw₁.symm
                  have h4 := isConnectedSet_insert_of_adj G h3 (mem_insert_self _ _) hw₁u₂.symm
                  have heq : insert u₂ (insert w₁ (insert z ({r₀, u₁} : Finset V))) = D := by
                    ext t; simp only [D, mem_insert, mem_singleton, or_comm, or_left_comm]
                  exact isConnectedSet_to_induce_s6 G ((congrArg (IsConnectedSet G) heq).mp h4)
                let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
                have hUncov_sub : Uncov ⊆ fib j₁ := fun v hv => by
                  have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
                  rcases hpart v with hvz | hvS | hvW1 | hvR
                  · exact absurd hvz (fun h => hvnotD (h ▸ by simp [D]))
                  · exfalso; by_cases hvu : v = u₁; exact hvnotD (hvu ▸ by simp [D])
                    exact hvno w₁ (by simp [D]) ((G.mem_neighborFinset w₁ v).mp (mem_inter.mp (hW1_eq_Su1 w₁ hw₁W1 ▸ mem_erase.mpr ⟨hvu, hvS⟩)).1)
                  · exfalso; exact hvno z (by simp [D]) (hnonadj v hvW1)
                  · rcases hR_part v hvR with hfi | hfj
                    · exfalso; rcases hr₀_dom_fi0 v hfi with hvr | h; exact hvnotD (hvr ▸ by simp [D]); exact hvno r₀ (by simp [D]) h
                    · exact hfj
                have hUncov_le : Uncov.card ≤ 2 := (card_le_card hUncov_sub).trans (by omega)
                have habs := cds_absorption G hConn D ⟨r₀, by simp [D]⟩ hD_conn
                have h12 : 12 ≤ Fintype.card V - D.card - Uncov.card := by dsimp only [D] at *; omega
                have h12r : (12 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h12
                push_cast at h12r; linarith
              · have hb'S' : b' ∈ S := (mem_erase.mp hb'S).2
                have hw₁b' : G.Adj w₁ b' := (G.mem_neighborFinset w₁ b').mp (mem_inter.mp (hW1_eq_Su1 w₁ hw₁W1 ▸ hb'S)).1
                have hSer : 1 ≤ ((S.erase u₁).erase b').card := by
                  rw [card_erase_of_mem hb'S, card_erase_of_mem hu₁S]; omega
                obtain ⟨u₃, hu₃⟩ := card_pos.mp hSer
                have hu₃_er : u₃ ∈ S.erase u₁ := (mem_erase.mp hu₃).2
                have hu₃S : u₃ ∈ S := (mem_erase.mp hu₃_er).2
                have hw₁u₃ : G.Adj w₁ u₃ := (G.mem_neighborFinset w₁ u₃).mp (mem_inter.mp (hW1_eq_Su1 w₁ hw₁W1 ▸ hu₃_er)).1
                let D : Finset V := {r₀, u₁, a', b', w₁, u₃}
                have hD_card : D.card ≤ 6 := by
                  dsimp only [D]
                  have h1 := card_insert_le r₀ ({u₁, a', b', w₁, u₃} : Finset V)
                  have h2 := card_insert_le u₁ ({a', b', w₁, u₃} : Finset V)
                  have h3 := card_insert_le a' ({b', w₁, u₃} : Finset V)
                  have h4 := card_insert_le b' ({w₁, u₃} : Finset V)
                  have h5 := card_insert_le w₁ ({u₃} : Finset V); rw [card_singleton] at h5; omega
                have hD_conn : (G.induce (D : Set V)).Connected := by
                  have h0 : IsConnectedSet G ({r₀, u₁} : Finset V) := isConnectedSet_pair_s6 G hr₀u₁
                  have h1 : IsConnectedSet G (insert a' ({r₀, u₁} : Finset V)) := by
                    rcases mem_insert.mp ha'K with ha'u | ha'f
                    · rw [ha'u, insert_eq_of_mem (mem_insert_of_mem (mem_singleton_self _))]; exact h0
                    · rcases hr₀_dom_fi0 a' ha'f with ha'r | hra
                      · rw [ha'r, insert_eq_of_mem (mem_insert_self _ _)]; exact h0
                      · exact isConnectedSet_insert_of_adj G h0 (mem_insert_self _ _) hra.symm
                  have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self _ _) ha'b'.symm
                  have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self _ _) hw₁b'
                  have h4 := isConnectedSet_insert_of_adj G h3 (mem_insert_self _ _) hw₁u₃.symm
                  have heq : insert u₃ (insert w₁ (insert b' (insert a' ({r₀, u₁} : Finset V)))) = D := by
                    ext t; simp only [D, mem_insert, mem_singleton, or_comm, or_left_comm]
                  exact isConnectedSet_to_induce_s6 G ((congrArg (IsConnectedSet G) heq).mp h4)
                let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
                have hUncov_sub : Uncov ⊆ fib j₁ := fun v hv => by
                  have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
                  rcases hpart v with hvz | hvS | hvW1 | hvR
                  · exfalso; exact hvno w₁ (by simp [D]) (hvz ▸ hzw₁.symm)
                  · exfalso; by_cases hvu : v = u₁; exact hvnotD (hvu ▸ by simp [D])
                    exact hvno w₁ (by simp [D]) ((G.mem_neighborFinset w₁ v).mp (mem_inter.mp (hW1_eq_Su1 w₁ hw₁W1 ▸ mem_erase.mpr ⟨hvu, hvS⟩)).1)
                  · exfalso
                    have hnw := hW1_miss_S v hvW1
                    have hsub : {b', u₃} ⊆ S \ G.neighborFinset v := fun t ht => by
                      rcases mem_insert.mp ht with htb | ht'
                      · rw [htb]; exact mem_sdiff.mpr ⟨hb'S', fun h => hvno b' (by simp [D]) ((G.mem_neighborFinset v b').mp h).symm⟩
                      · rw [mem_singleton.mp ht']; exact mem_sdiff.mpr ⟨hu₃S, fun h => hvno u₃ (by simp [D]) ((G.mem_neighborFinset v u₃).mp h).symm⟩
                    have hle := card_le_card hsub; rw [card_pair (Ne.symm (mem_erase.mp hu₃).1)] at hle; omega
                  · rcases hR_part v hvR with hfi | hfj
                    · exfalso; rcases hr₀_dom_fi0 v hfi with hvr | h; exact hvnotD (hvr ▸ by simp [D]); exact hvno r₀ (by simp [D]) h
                    · exact hfj
                have hUncov_le : Uncov.card ≤ 2 := (card_le_card hUncov_sub).trans (by omega)
                have habs := cds_absorption G hConn D ⟨r₀, by simp [D]⟩ hD_conn
                have h12 : 12 ≤ Fintype.card V - D.card - Uncov.card := by dsimp only [D] at *; omega
                have h12r : (12 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h12
                push_cast at h12r; linarith
              · have ha'u₁ : a' = u₁ := by
                  rcases mem_insert.mp ha'K with ha'u | ha'f; exact ha'u
                  exfalso
                  obtain ⟨⟨ha'z, ha'S⟩, hfa'⟩ := (mem_filter.mp ha'f).2
                  obtain ⟨⟨hb'z, hb'S⟩, hfb'⟩ := (mem_filter.mp hb'fj).2
                  have heq := (hno ⟨a', ha'z, ha'S⟩ ⟨b', hb'z, hb'S⟩ ha'b').symm.trans hfa'
                  have hb'i : b' ∈ fib i₀ := mem_filter.mpr ⟨mem_univ b', ⟨hb'z, hb'S⟩, heq⟩
                  exact (Finset.disjoint_left.mp (hfib_disj (mem_univ i₀) (mem_univ j₁) hj₁_ne.symm)) hb'i hb'fj
                have hb'_degS : 4 ≤ (G.neighborFinset b' ∩ S).card := by
                  have h1 := hR_miss_fib_nz j₁ hj₁I2 b' hb'fj (hRz_not b' (mem_biUnion.mpr ⟨j₁, hj₁I2, hb'fj⟩))
                  have h2 := card_le_card (inter_subset_right : G.neighborFinset b' ∩ S ⊆ S)
                  rw [card_sdiff] at h1; omega
                have hber : 2 ≤ ((G.neighborFinset b' ∩ S).erase u₁).card := by
                  by_cases hm : u₁ ∈ G.neighborFinset b' ∩ S
                  · rw [card_erase_of_mem hm]; omega
                  · rw [erase_eq_of_notMem hm]; omega
                obtain ⟨U2, hU2_sub, hU2_c⟩ := exists_subset_card_eq hber
                let D : Finset V := ({r₀, u₁, b', w₁} : Finset V) ∪ U2
                have hD_card : D.card ≤ 6 := by
                  dsimp only [D]
                  have h1 := card_union_le ({r₀, u₁, b', w₁} : Finset V) U2
                  have h2 := card_insert_le r₀ ({u₁, b', w₁} : Finset V); have h3 := card_insert_le u₁ ({b', w₁} : Finset V)
                  have h4 := card_insert_le b' ({w₁} : Finset V); rw [card_singleton] at h4; rw [hU2_c] at h1; omega
                have hD_conn : (G.induce (D : Set V)).Connected := by
                  have h0 : IsConnectedSet G (insert b' ({r₀, u₁} : Finset V)) :=
                    isConnectedSet_insert_of_adj G (isConnectedSet_pair_s6 G hr₀u₁) (mem_insert_of_mem (mem_singleton_self _)) (ha'u₁ ▸ ha'b').symm
                  have h0_sub : insert b' ({r₀, u₁} : Finset V) ⊆ D := fun t ht => mem_union_left _ (by
                    rcases mem_insert.mp ht with htb | hru
                    · simp [htb]
                    · rcases mem_insert.mp hru with htr | htu
                      · simp [htr]
                      · simp [mem_singleton.mp htu])
                  have hD_is : IsConnectedSet G D := by
                    refine ⟨⟨b', mem_union_left _ (by simp)⟩, fun x hx y hy => ?_⟩
                    have h_to_b' : ∀ t ∈ D, ReachIn G D t b' := fun t ht => by
                      rcases mem_union.mp ht with ht0 | htU
                      · rcases mem_insert.mp ht0 with htr | ht1
                        · rw [htr]; exact reachIn_mono h0_sub (h0.2 r₀ (by simp) b' (by simp))
                        · rcases mem_insert.mp ht1 with htu | ht2
                          · rw [htu]; exact reachIn_mono h0_sub (h0.2 u₁ (by simp) b' (by simp))
                          · rcases mem_insert.mp ht2 with htb | ht3
                            · rw [htb]; exact rIn_refl G _ (mem_union_left _ (by simp))
                            · rw [mem_singleton.mp ht3]
                              obtain ⟨u₂, hu₂⟩ := card_pos.mp (by omega : 0 < U2.card)
                              have hu₂er : u₂ ∈ (G.neighborFinset b' ∩ S).erase u₁ := hU2_sub hu₂
                              have hw₁u₂ : G.Adj w₁ u₂ := (G.mem_neighborFinset w₁ u₂).mp
                                (mem_inter.mp (hW1_eq_Su1 w₁ hw₁W1 ▸ mem_erase.mpr ⟨(mem_erase.mp hu₂er).1, (mem_inter.mp (mem_erase.mp hu₂er).2).2⟩)).1
                              have hb'u₂ : G.Adj b' u₂ := (G.mem_neighborFinset b' u₂).mp (mem_inter.mp (mem_erase.mp hu₂er).2).1
                              exact ⟨SimpleGraph.Walk.cons hw₁u₂ (SimpleGraph.Walk.cons hb'u₂.symm SimpleGraph.Walk.nil),
                                fun w hw => by
                                  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
                                  rcases hw with rfl | rfl | rfl; exact mem_union_left _ (by simp); exact mem_union_right _ hu₂; exact mem_union_left _ (by simp)⟩
                      · exact ⟨SimpleGraph.Walk.cons ((G.mem_neighborFinset b' t).mp (mem_inter.mp (erase_subset _ _ (hU2_sub htU))).1).symm SimpleGraph.Walk.nil,
                          fun w hw => by
                            simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
                            rcases hw with rfl | rfl; exact mem_union_right _ htU; exact mem_union_left _ (by simp)⟩
                    exact reachIn_trans (h_to_b' x hx) (reachIn_symm (h_to_b' y hy))
                  exact isConnectedSet_to_induce_s6 G hD_is
                let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
                have hUncov_sub : Uncov ⊆ (fib j₁).erase b' := fun v hv => by
                  have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
                  rcases hpart v with hvz | hvS | hvW1 | hvR
                  · exfalso; exact hvno w₁ (mem_union_left _ (by simp)) (hvz ▸ hzw₁.symm)
                  · exfalso; by_cases hvu : v = u₁; exact hvnotD (hvu ▸ mem_union_left _ (by simp))
                    exact hvno w₁ (mem_union_left _ (by simp))
                      ((G.mem_neighborFinset w₁ v).mp (mem_inter.mp (hW1_eq_Su1 w₁ hw₁W1 ▸ mem_erase.mpr ⟨hvu, hvS⟩)).1)
                  · exfalso
                    have hnw := hW1_miss_S v hvW1
                    have hsub : U2 ⊆ S \ G.neighborFinset v := fun w hw =>
                      mem_sdiff.mpr ⟨inter_subset_right (erase_subset _ _ (hU2_sub hw)), fun h =>
                        hvno w (mem_union_right _ hw) ((G.mem_neighborFinset v w).mp h).symm⟩
                    have hle := card_le_card hsub; omega
                  · rcases hR_part v hvR with hfi | hfj
                    · exfalso; rcases hr₀_dom_fi0 v hfi with hvr | h
                      · exact hvnotD (hvr ▸ mem_union_left _ (by simp))
                      · exact hvno r₀ (mem_union_left _ (by simp)) h
                    · exact mem_erase.mpr ⟨fun h => hvnotD (mem_union_left _ (h ▸ by simp)), hfj⟩
                have hUncov_le : Uncov.card ≤ 1 := by
                  have h1 := card_le_card hUncov_sub; rw [card_erase_of_mem hb'fj] at h1; omega
                have habs := cds_absorption G hConn D ⟨b', mem_union_left _ (by simp)⟩ hD_conn
                have h12 : 12 ≤ Fintype.card V - D.card - Uncov.card := by dsimp only [D] at *; omega
                have h12r : (12 : ℝ) ≤ ((Fintype.card V - D.card - Uncov.card : ℕ) : ℝ) := by exact_mod_cast h12
                push_cast at h12r; linarith
        · -- a = 2 (Delta in {7, 8}, I2.card in {3, 4})
          have hΔ78 : 7 ≤ Δ := by omega
          have hI2_34 : I2.card = 3 ∨ I2.card = 4 := by omega
          have hsum_lt : ∑ v ∈ R, ((A₁ \ G.neighborFinset v).powersetCard 3).card < (Δ - 5) * (A₁.powersetCard 3).card := by
            rw [card_powersetCard]
            have hch5 : 10 ≤ Nat.choose A₁.card 3 := by
              have := Nat.choose_le_choose 3 hA₁_card; have : Nat.choose 5 3 = 10 := by decide
              omega
            have hfi_le3 : ∀ i ∈ I2, (fib i).card ≤ 3 := fun i hi => by
              have hsplit := add_sum_erase I2 (fun j => (fib j).card - 1) hi
              have hge : I2.card - 1 ≤ ∑ j ∈ I2.erase i, ((fib j).card - 1) := by
                calc I2.card - 1 = ∑ _j ∈ I2.erase i, 1 := by rw [sum_const, card_erase_of_mem hi, smul_eq_mul, mul_one]
                  _ ≤ _ := sum_le_sum fun j hj => by have := (mem_filter.mp (mem_of_mem_erase hj)).2; omega
              omega
            have hRz_le1 : (R ∩ G.neighborFinset z).card ≤ (if I2.card = 4 then 1 else 0) := by
              have hdj : Disjoint W1 (R ∩ G.neighborFinset z) := hdisj_W1R.mono_right inter_subset_left
              have hsub : W1 ∪ (R ∩ G.neighborFinset z) ⊆ G.neighborFinset z := union_subset hW1_sub_z inter_subset_right
              have h1 := card_le_card hsub; rw [card_union_of_disjoint hdj, G.card_neighborFinset_eq_degree] at h1
              split_ifs <;> omega
            rcases hI2_34 with h3 | h4
            · have hRz0 : R ∩ G.neighborFinset z = ∅ := card_eq_zero.mp (by rw [if_neg (by omega)] at hRz_le1; omega)
              have hle : ∑ v ∈ R, ((A₁ \ G.neighborFinset v).powersetCard 3).card ≤ 3 := by
                rw [show R = I2.biUnion fib from rfl, sum_biUnion (fun i _ j _ hij => hfib_disj (mem_univ i) (mem_univ j) hij)]
                have hconv : ∀ p, 1 ≤ p → p ≤ 2 → (p + 1) * Nat.choose (p + 1) 3 ≤ 3 * (p - 1) := fun p hp1 hp2 => by
                  interval_cases p <;> decide
                calc _ = ∑ i ∈ I2, ∑ v ∈ fib i, Nat.choose (A₁ \ G.neighborFinset v).card 3 :=
                      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => card_powersetCard _ _
                  _ ≤ ∑ i ∈ I2, ∑ _v ∈ fib i, Nat.choose (fib i).card 3 :=
                      sum_le_sum fun i hi => sum_le_sum fun v hv => Nat.choose_le_choose _
                        ((card_le_card (sdiff_subset_sdiff inter_subset_right Subset.rfl)).trans (by
                          have hnz : ¬ G.Adj z v := fun h => by
                            have : v ∈ R ∩ G.neighborFinset z := mem_inter.mpr ⟨mem_biUnion.mpr ⟨i, hi, hv⟩, (G.mem_neighborFinset z v).mpr h⟩
                            rw [hRz0] at this; exact notMem_empty v this
                          have hfi2 : 2 ≤ (fib i).card := (mem_filter.mp hi).2
                          have := hR_miss_fib_nz i hi v hv hnz; omega))
                  _ = ∑ i ∈ I2, (fib i).card * Nat.choose (fib i).card 3 := sum_congr rfl fun _ _ => by simp
                  _ ≤ ∑ i ∈ I2, 3 * ((fib i).card - 2) := sum_le_sum fun i hi => by
                      have hfi2 : 2 ≤ (fib i).card := (mem_filter.mp hi).2
                      have heq1 : (fib i).card = ((fib i).card - 1) + 1 := by omega
                      have heq2 : (fib i).card - 2 = ((fib i).card - 1) - 1 := by omega
                      rw [heq2, heq1]; exact hconv ((fib i).card - 1) (by omega) (by have := hfi_le3 i hi; omega)
                  _ = 3 * ∑ i ∈ I2, ((fib i).card - 2) := by rw [← mul_sum]
                  _ ≤ 3 := by
                      have hadd : ∑ i ∈ I2, ((fib i).card - 2 + 1) = ∑ i ∈ I2, ((fib i).card - 1) :=
                        sum_congr rfl fun i hi => by have := (mem_filter.mp hi).2; omega
                      rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at hadd; omega
              have : (Δ - 5) * 10 ≤ (Δ - 5) * Nat.choose A₁.card 3 := Nat.mul_le_mul_left _ hch5
              omega
            · have hΔ8 : Δ = 8 := by omega
              have hfi2 : ∀ i ∈ I2, (fib i).card = 2 := fun i hi => by
                have hsplit := add_sum_erase I2 (fun j => (fib j).card - 1) hi
                have hge : I2.card - 1 ≤ ∑ j ∈ I2.erase i, ((fib j).card - 1) := by
                  calc I2.card - 1 = ∑ _j ∈ I2.erase i, 1 := by rw [sum_const, card_erase_of_mem hi, smul_eq_mul, mul_one]
                    _ ≤ _ := sum_le_sum fun j hj => by have := (mem_filter.mp (mem_of_mem_erase hj)).2; omega
                have := (mem_filter.mp hi).2; omega
              have hle : ∑ v ∈ R, ((A₁ \ G.neighborFinset v).powersetCard 3).card ≤ R.card := by
                calc _ = ∑ v ∈ R, Nat.choose (A₁ \ G.neighborFinset v).card 3 := sum_congr rfl fun _ _ => card_powersetCard _ _
                  _ ≤ ∑ _v ∈ R, Nat.choose 3 3 := sum_le_sum fun v hv => by
                      obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
                      exact Nat.choose_le_choose _ ((card_le_card (sdiff_subset_sdiff inter_subset_right Subset.rfl)).trans
                        (by have := hR_miss_fib i hi v hvi; rw [hfi2 i hi] at this; omega))
                  _ = R.card := by simp
              have hR8 : R.card = 8 := by omega
              have : (Δ - 5) * 10 ≤ (Δ - 5) * Nat.choose A₁.card 3 := Nat.mul_le_mul_left _ hch5
              omega
          exact hclose_II (Δ - 6) (by omega) (by simpa [show Δ - 6 + 1 = Δ - 5 by omega] using hsum_lt)


#print axioms WOWII190.delZ_k_ge_s_s6_17to20

end WOWII190
