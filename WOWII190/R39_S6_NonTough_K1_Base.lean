import WOWII190.DelZ_SmallDelta_S6_NonTough
import WOWII190.DelZ_OneTough_K1_S7
import WOWII190.DelZ_OneTough_S8to9
import WOWII190.R38_S6_a0_full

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

lemma powerset_miss_sum_eq_s6 (G : SimpleGraph V) [DecidableRel G.Adj]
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

lemma exists_zero_miss_powersetCard_s6 (G : SimpleGraph V) [DecidableRel G.Adj]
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

lemma exists_lt_miss_powersetCard_s6 (G : SimpleGraph V) [DecidableRel G.Adj]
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

lemma card_bipartite_eq_s6 {W : Type*} [Fintype W] [DecidableEq W]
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

lemma isConnectedSet_pair_s6 (G : SimpleGraph V) {a b : V} (hab : G.Adj a b) :
    IsConnectedSet G ({a, b} : Finset V) :=
  isConnectedSet_insert_of_adj G (isConnectedSet_singleton G b) (mem_singleton_self b) hab

lemma isConnectedSet_union_adj_s6 (G : SimpleGraph V) {A B : Finset V}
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

def induce_walk_of_support_s6 {G : SimpleGraph V} {C : Finset V} :
    ∀ {a b : V} (p : G.Walk a b), (ha : a ∈ C) → (hb : b ∈ C) → (∀ z ∈ p.support, z ∈ C) →
    (G.induce (C : Set V)).Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, .nil, _, _, _ => .nil
  | _, _, .cons hadj rest, ha, hb, hp =>
    have hy : _ ∈ C := hp _ (List.mem_cons_of_mem _ (Walk.start_mem_support rest))
    have hrest : ∀ w ∈ rest.support, w ∈ C := fun w hw => hp w (List.mem_cons_of_mem _ hw)
    .cons (show (G.induce (C : Set V)).Adj ⟨_, ha⟩ ⟨_, hy⟩ from hadj)
      (induce_walk_of_support_s6 rest hy hb hrest)

lemma isConnectedSet_to_induce_s6 (G : SimpleGraph V) {D : Finset V}
    (hD : IsConnectedSet G D) : (G.induce (D : Set V)).Connected := by
  obtain ⟨⟨r, hr⟩, hreach⟩ := hD
  haveI : Nonempty (D : Set V) := ⟨⟨r, hr⟩⟩
  refine SimpleGraph.Connected.mk fun a b => ?_
  obtain ⟨p, hp⟩ := hreach a.1 a.2 b.1 b.2
  exact ⟨induce_walk_of_support_s6 p a.2 b.2 hp⟩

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

lemma connected_union_clique_s6 (G : SimpleGraph V) (z w₀ : V) (B D : Finset V)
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

lemma exists_edge_leaving_sub_s6 (G : SimpleGraph V) (C A : Finset V)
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

lemma extend_cds_s6 (G : SimpleGraph V) [DecidableRel G.Adj]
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

lemma conn_dom_deg4_le8 (G : SimpleGraph V) [DecidableRel G.Adj]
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

lemma conn_dom_deg4_sub2 (G : SimpleGraph V) [DecidableRel G.Adj]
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

lemma conn_dom_deg5_13 (G : SimpleGraph V) [DecidableRel G.Adj]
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


end WOWII190
