import WOWII190.DelZ_S5_14to17_NonTough

set_option maxHeartbeats 1000000

/-!
# S5 `k = 1` tail — degree-3 connected-domination lemmas (public API)

Standalone `conn_dom_deg3_le10_s5` closure plus the degree-3 dichotomies and the
path/partition helpers used to prove them, extracted so they can be reused
(e.g. by `R38_S5_work.lean` / `delZ_nonOneTough_s5_14to17`).

Public declarations (namespace `WOWII190`):
- `conn_dom_deg3_le10_s5` : connected `C` with `|C| = 10`, `δ_C ≥ 3`, at most 4
  degree-3 vertices, and a given degree-3 `w0 ∈ C` admits `D ⊆ C` with `w0 ∈ D`,
  `|D| ≤ 4`, `IsConnectedSet G D`, and
  `|D| + |{v ∈ C \ D | deg_C(v) ≠ 3 ∧ N_C(v) ∩ D = ∅}| ≤ 5`.
- `seven_vert_deg3_dichotomy_s5` / `eight_vert_deg3_dichotomy_s5` : for `|C| = 7/8`
  with `δ_C ≥ 3` and at most 4 degree-3 vertices, either a 7/8-cycle in the induced
  subgraph, or a short dominating configuration (7: a dominating edge whose one end
  is degree 3; 8: a 7-vertex path whose start has degree 3 and end degree ≤ 4).
- `induce_connected_of_le8_deg3_s5` : such `C` with `7 ≤ |C| ≤ 8` is induced-connected.
- `max_path_len_ge6_of_deg3_s5`, `seven_path_forced_n0_s5` : longest-path length
  bounds and degree/adjacency forcing for the 6-vertex path case.
- `fin6_partition_forced_s5`, `bool4_forced_s5` : finite boolean/trie lemmas (`decide`).
- `pathVec_flip_left_s5`, `pathVec_flip_right_s5` : path reversal/flip reconstructions.

Internal only (private): `induce_deg_eq_inter_s5`, `cycleVec_of_path_close_s5`,
`cycleVec_of_path_ends_s5`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
lemma fin6_partition_forced_s5 :
    ∀ m : Fin 64,
      Nat.testBit m.1 0 = true →
      Nat.testBit m.1 5 = false →
      ((List.finRange 6).countP (fun i => Nat.testBit m.1 i.1)) = 3 →
      ((List.finRange 7).countP (fun t =>
        t.1 == 0 || t.1 == 6 ||
        (if t.1 < 6 then Nat.testBit m.1 t.1 else false) ||
        (if 0 < t.1 then !Nat.testBit m.1 (t.1 - 1) else false))) ≤ 4 →
      ∀ i : Fin 6, Nat.testBit m.1 i.1 = (i.1 == 0 || i.1 == 2 || i.1 == 4) := by
  decide

private lemma induce_deg_eq_inter_s5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (u : (C : Set V)) :
    (G.induce (C : Set V)).degree u = (G.neighborFinset u.1 ∩ C).card := by
  let H := G.induce (C : Set V)
  rw [← H.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
  · intro w hw
    exact mem_inter.mpr ⟨(G.mem_neighborFinset u.1 w.1).mpr ((H.mem_neighborFinset u w).mp hw), w.2⟩
  · intro w1 _ w2 _ h; exact Subtype.ext h
  · intro y hy
    exact ⟨⟨y, (mem_inter.mp hy).2⟩, (H.mem_neighborFinset u ⟨y, (mem_inter.mp hy).2⟩).mpr
      ((G.mem_neighborFinset u.1 y).mp (mem_inter.mp hy).1), rfl⟩

lemma max_path_len_ge6_of_deg3_s5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hC7 : 7 ≤ C.card) (hCconn : (G.induce (C : Set V)).Connected)
    (hdegC : ∀ v ∈ C, 3 ≤ (G.neighborFinset v ∩ C).card)
    {k : ℕ} (P : PathVec (G.induce (C : Set V)) k)
    (hmax : ∀ k', PathVec (G.induce (C : Set V)) k' → k' ≤ k) : 6 ≤ k := by
  let H := G.induce (C : Set V)
  have hcardC : Fintype.card (C : Set V) = C.card := Fintype.card_coe C
  have hH_min : ∀ u : (C : Set V), 3 ≤ H.degree u := fun u => by
    rw [induce_deg_eq_inter_s5]; exact hdegC u.1 u.2
  by_contra hlt; push Not at hlt
  have hk_lt : k + 1 < Fintype.card (C : Set V) := by omega
  obtain ⟨mFin, w, hw, hmadj⟩ := exists_edge_from_path_outside H hCconn P (by omega)
  have hm1 : 1 ≤ mFin.1 := by
    by_contra h0
    have hm0 : mFin = 0 := Fin.ext (by change mFin.1 = 0; omega)
    rw [hm0] at hmadj
    exact max_path_not_adj_outside_start P hmax hw hmadj
  have hmk : mFin.1 < k := by
    by_contra hge
    have hmk_eq : mFin = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
    rw [hmk_eq] at hmadj
    have hrev_hw : w ∉ Set.range P.reverse.f := fun ⟨t, ht⟩ => hw ⟨t.rev, ht⟩
    have hrev_adj : H.Adj (P.reverse.f 0) w := by rw [P.reverse_zero]; exact hmadj
    exact max_path_not_adj_outside_start P.reverse hmax hrev_hw hrev_adj
  have h0_in : ∀ u, H.Adj (P.f 0) u → u ∈ Set.range P.f := fun u hu => by
    by_contra hnot; exact max_path_not_adj_outside_start P hmax hnot hu
  have hk_in : ∀ u, H.Adj (P.f (Fin.last k)) u → u ∈ Set.range P.f := fun u hu => by
    by_contra hnot
    have hrev_not : u ∉ Set.range P.reverse.f := fun ⟨t, ht⟩ => hnot ⟨t.rev, ht⟩
    have hrev_adj : H.Adj (P.reverse.f 0) u := by rw [P.reverse_zero]; exact hu
    exact max_path_not_adj_outside_start P.reverse hmax hrev_not hrev_adj
  have hdeg_sum : k + 1 ≤ H.degree (P.f 0) + H.degree (P.f (Fin.last k)) := by
    have := hH_min (P.f 0); have := hH_min (P.f (Fin.last k)); omega
  obtain ⟨i, h0i, hik⟩ := ore_pigeonhole_on_path H P h0_in hk_in hdeg_sum
  exact max_path_no_ore_swap P hmax hw mFin.2 hmadj i ⟨h0i, hik⟩

lemma induce_connected_of_le8_deg3_s5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hC7 : 7 ≤ C.card) (hC8 : C.card ≤ 8)
    (hdegC : ∀ v ∈ C, 3 ≤ (G.neighborFinset v ∩ C).card)
    (hdeg3_le4 : (C.filter (fun v => (G.neighborFinset v ∩ C).card = 3)).card ≤ 4) :
    (G.induce (C : Set V)).Connected := by
  let H := G.induce (C : Set V)
  haveI : Nonempty (C : Set V) := ⟨⟨(card_pos.mp (by omega : 0 < C.card)).choose,
    (card_pos.mp (by omega : 0 < C.card)).choose_spec⟩⟩
  by_contra hnc
  obtain ⟨u, v, huv⟩ : ∃ u v : (C : Set V), ¬ H.Reachable u v := by
    by_contra hall; push Not at hall; exact hnc (SimpleGraph.Connected.mk hall)
  let Cu : Finset V := C.filter (fun w => ∃ hw : w ∈ C, H.Reachable u ⟨w, hw⟩)
  let Cv : Finset V := C \ Cu
  have huCu : u.1 ∈ Cu := mem_filter.mpr ⟨u.2, u.2, SimpleGraph.Reachable.refl u⟩
  have hvCv : v.1 ∈ Cv := mem_sdiff.mpr ⟨v.2, fun h => huv (mem_filter.mp h).2.choose_spec⟩
  have hcomp_ge4 : ∀ x ∈ C, ∀ Comp : Finset V, Comp ⊆ C → x ∈ Comp →
      (∀ y ∈ G.neighborFinset x ∩ C, y ∈ Comp) → 4 ≤ Comp.card := fun x hxC Comp _ hxComp hclosed => by
    have hsub : insert x (G.neighborFinset x ∩ C) ⊆ Comp := fun t ht => by
      rcases mem_insert.mp ht with rfl | ht'; exact hxComp; exact hclosed t ht'
    have hnx : x ∉ G.neighborFinset x ∩ C := fun h => G.irrefl ((G.mem_neighborFinset x x).mp (mem_inter.mp h).1)
    have := card_le_card hsub; rw [card_insert_of_notMem hnx] at this
    have := hdegC x hxC; omega
  have hCu_ge4 : 4 ≤ Cu.card := hcomp_ge4 u.1 u.2 Cu (filter_subset _ _) huCu fun t ht => by
    have htC := (mem_inter.mp ht).2
    have hut : H.Adj u ⟨t, htC⟩ := (G.mem_neighborFinset u.1 t).mp (mem_inter.mp ht).1
    exact mem_filter.mpr ⟨htC, htC, hut.reachable⟩
  have hCv_ge4 : 4 ≤ Cv.card := hcomp_ge4 v.1 v.2 Cv sdiff_subset hvCv fun t ht => by
    have htC := (mem_inter.mp ht).2
    have hvt : H.Adj v ⟨t, htC⟩ := (G.mem_neighborFinset v.1 t).mp (mem_inter.mp ht).1
    exact mem_sdiff.mpr ⟨htC, fun h => huv ((mem_filter.mp h).2.choose_spec.trans hvt.symm.reachable)⟩
  have hdj : Disjoint Cu Cv := Finset.disjoint_left.mpr fun w h1 h2 => (mem_sdiff.mp h2).2 h1
  have hCu_4 : Cu.card = 4 := by
    have := card_le_card (union_subset (filter_subset _ _) sdiff_subset : Cu ∪ Cv ⊆ C)
    rw [card_union_of_disjoint hdj] at this; omega
  have hCv_4 : Cv.card = 4 := by
    have := card_le_card (union_subset (filter_subset _ _) sdiff_subset : Cu ∪ Cv ⊆ C)
    rw [card_union_of_disjoint hdj] at this; omega
  have hCu_deg3 : ∀ x ∈ Cu, (G.neighborFinset x ∩ C).card = 3 := fun x hx => by
    have hxC : x ∈ C := (mem_filter.mp hx).1
    have hsub : G.neighborFinset x ∩ C ⊆ Cu.erase x := fun t ht => by
      have htC := (mem_inter.mp ht).2
      have hxt : H.Adj ⟨x, hxC⟩ ⟨t, htC⟩ := (G.mem_neighborFinset x t).mp (mem_inter.mp ht).1
      exact mem_erase.mpr ⟨(G.ne_of_adj (show G.Adj x t from hxt)).symm, mem_filter.mpr ⟨htC, htC, (mem_filter.mp hx).2.choose_spec.trans hxt.reachable⟩⟩
    have := card_le_card hsub; rw [card_erase_of_mem hx, hCu_4] at this
    have := hdegC x hxC; omega
  have hCv_deg3 : ∀ x ∈ Cv, (G.neighborFinset x ∩ C).card = 3 := fun x hx => by
    have hxC : x ∈ C := (mem_sdiff.mp hx).1
    have hsub : G.neighborFinset x ∩ C ⊆ Cv.erase x := fun t ht => by
      have htC := (mem_inter.mp ht).2
      have hxt : H.Adj ⟨x, hxC⟩ ⟨t, htC⟩ := (G.mem_neighborFinset x t).mp (mem_inter.mp ht).1
      exact mem_erase.mpr ⟨(G.ne_of_adj (show G.Adj x t from hxt)).symm, mem_sdiff.mpr ⟨htC, fun h => (mem_sdiff.mp hx).2
        (mem_filter.mpr ⟨hxC, hxC, (mem_filter.mp h).2.choose_spec.trans hxt.symm.reachable⟩)⟩⟩
    have := card_le_card hsub; rw [card_erase_of_mem hx, hCv_4] at this
    have := hdegC x hxC; omega
  have hsub8 : Cu ∪ Cv ⊆ C.filter (fun w => (G.neighborFinset w ∩ C).card = 3) := fun w hw => by
    rcases mem_union.mp hw with h1 | h2
    · exact mem_filter.mpr ⟨(mem_filter.mp h1).1, hCu_deg3 w h1⟩
    · exact mem_filter.mpr ⟨(mem_sdiff.mp h2).1, hCv_deg3 w h2⟩
  have := card_le_card hsub8; rw [card_union_of_disjoint hdj] at this; omega

lemma pathVec_flip_left_s5 {W : Type*} {k : ℕ} {H : SimpleGraph W} (P : PathVec H k) (a : Fin k)
    (hadj : H.Adj (P.f 0) (P.f a.succ)) :
    ∃ Q : PathVec H k, Q.f 0 = P.f a.castSucc ∧ Q.f (Fin.last k) = P.f (Fin.last k) ∧ ∀ i, Q.f i ∈ Set.range P.f := by
  let g : Fin (k + 1) → W := fun t =>
    if h : t.1 ≤ a.1 then P.f ⟨a.1 - t.1, by omega⟩ else P.f t
  have ginj : Function.Injective g := by
    intro x y hxy; dsimp only [g] at hxy; split_ifs at hxy with hx hy hy
    · have := congrArg Fin.val (P.inj hxy); dsimp at this; exact Fin.ext (by omega)
    · have := congrArg Fin.val (P.inj hxy); dsimp at this; omega
    · have := congrArg Fin.val (P.inj hxy); dsimp at this; omega
    · exact P.inj hxy
  have gadj : ∀ t : Fin k, H.Adj (g t.castSucc) (g t.succ) := fun t => by
    dsimp only [g]; simp only [Fin.val_castSucc, Fin.val_succ]
    by_cases ht : t.1 < a.1
    · rw [dif_pos (by omega), dif_pos (by omega)]
      have h1 := P.adj ⟨a.1 - (t.1 + 1), by omega⟩
      convert h1.symm using 2 <;> (apply Fin.ext; simp <;> omega)
    · by_cases hta : t.1 = a.1
      · rw [dif_pos (by omega), dif_neg (by omega)]
        convert hadj using 2 <;> (apply Fin.ext; simp [hta] <;> omega)
      · rw [dif_neg (by omega), dif_neg (by omega)]; exact P.adj t
  refine ⟨⟨g, ginj, gadj⟩, ?_, ?_, fun i => by dsimp only [g]; split_ifs; exact ⟨_, rfl⟩; exact ⟨_, rfl⟩⟩
  · dsimp only [g]; simp [Fin.castSucc]
    exact congrArg P.f (Fin.ext (by simp))
  · dsimp only [g]; rw [dif_neg (by simp [Fin.last] <;> omega)]

lemma pathVec_flip_right_s5 {W : Type*} {k : ℕ} {H : SimpleGraph W} (P : PathVec H k) (b : Fin k)
    (hadj : H.Adj (P.f b.castSucc) (P.f (Fin.last k))) :
    ∃ Q : PathVec H k, Q.f 0 = P.f 0 ∧ Q.f (Fin.last k) = P.f b.succ ∧ ∀ i, Q.f i ∈ Set.range P.f := by
  let g : Fin (k + 1) → W := fun t =>
    if h : t.1 ≤ b.1 then P.f t else P.f ⟨k + b.1 + 1 - t.1, by omega⟩
  have ginj : Function.Injective g := by
    intro x y hxy; dsimp only [g] at hxy; split_ifs at hxy with hx hy hy
    · exact P.inj hxy
    · have := congrArg Fin.val (P.inj hxy); dsimp at this; omega
    · have := congrArg Fin.val (P.inj hxy); dsimp at this; omega
    · have := congrArg Fin.val (P.inj hxy); dsimp at this; exact Fin.ext (by omega)
  have gadj : ∀ t : Fin k, H.Adj (g t.castSucc) (g t.succ) := fun t => by
    dsimp only [g]; simp only [Fin.val_castSucc, Fin.val_succ]
    by_cases ht : t.1 < b.1
    · rw [dif_pos (by omega), dif_pos (by omega)]; exact P.adj t
    · by_cases htb : t.1 = b.1
      · rw [dif_pos (by omega), dif_neg (by omega)]
        convert hadj using 2 <;> (apply Fin.ext; simp [Fin.last, htb] <;> omega)
      · rw [dif_neg (by omega), dif_neg (by omega)]
        have h1 := P.adj ⟨k + b.1 + 1 - (t.1 + 1), by omega⟩
        convert h1.symm using 2 <;> (apply Fin.ext; simp <;> omega)
  refine ⟨⟨g, ginj, gadj⟩, ?_, ?_, fun i => by dsimp only [g]; split_ifs; exact ⟨_, rfl⟩; exact ⟨_, rfl⟩⟩
  · dsimp only [g]; simp
  · dsimp only [g]; rw [dif_neg (by simp [Fin.last] <;> omega)]
    exact congrArg P.f (Fin.ext (by simp [Fin.last] <;> omega))

private def cycleVec_of_path_close_s5 {W : Type*} {H : SimpleGraph W} {k : ℕ} (hk : 2 ≤ k) (P : PathVec H k)
    (i : Fin k) (h0i : H.Adj (P.f 0) (P.f i.succ)) (hik : H.Adj (P.f i.castSucc) (P.f (Fin.last k))) :
    CycleVec H (k + 1) := by
  let c : Fin (k + 1) → W := fun t =>
    if h : t.1 ≤ i.1 then P.f ⟨i.1 - t.1, by omega⟩ else P.f t
  have hcinj : Function.Injective c := by
    intro a b hab; dsimp only [c] at hab; split_ifs at hab with ha hb hb
    · have := congrArg Fin.val (P.inj hab); dsimp at this; exact Fin.ext (by omega)
    · have := congrArg Fin.val (P.inj hab); dsimp at this; omega
    · have := congrArg Fin.val (P.inj hab); dsimp at this; omega
    · exact P.inj hab
  have hcadj : ∀ t : Fin (k + 1), H.Adj (c t) (c ⟨(t.1 + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩) := fun t => by
    by_cases ht : t.1 < i.1
    · have hmod : (t.1 + 1) % (k + 1) = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
      dsimp only [c]; rw [dif_pos (by omega), dif_pos (by rw [hmod]; omega)]
      have := P.adj ⟨i.1 - (t.1 + 1), by omega⟩
      convert this.symm using 2 <;> (apply Fin.ext; simp [hmod] <;> omega)
    · by_cases hti : t.1 = i.1
      · have hmod : (t.1 + 1) % (k + 1) = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
        dsimp only [c]; rw [dif_pos (by omega), dif_neg (by rw [hmod]; omega)]
        have hz : (⟨i.1 - t.1, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext (by simp <;> omega)
        have hs : (⟨(t.1 + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = i.succ := Fin.ext (by simp [hmod, hti])
        rw [hz, hs]; exact h0i
      · by_cases htk : t.1 < k
        · have hmod : (t.1 + 1) % (k + 1) = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
          dsimp only [c]; rw [dif_neg (by omega), dif_neg (by rw [hmod]; omega)]
          have := P.adj ⟨t.1, htk⟩
          convert this using 2 <;> exact Fin.ext (by simp [hmod])
        · have htk_eq : t.1 = k := by omega
          have hmod : (t.1 + 1) % (k + 1) = 0 := by rw [htk_eq, Nat.mod_self]
          dsimp only [c]; rw [dif_neg (by omega), dif_pos (by rw [hmod]; omega)]
          convert hik.symm using 2 <;> (apply Fin.ext; simp [Fin.last, htk_eq, hmod] <;> omega)
  exact ⟨by omega, c, hcinj, hcadj⟩

private def cycleVec_of_path_ends_s5 {W : Type*} {H : SimpleGraph W} {k : ℕ} (hk : 2 ≤ k) (P : PathVec H k)
    (h0k : H.Adj (P.f 0) (P.f (Fin.last k))) : CycleVec H (k + 1) :=
  ⟨by omega, P.f, P.inj, fun t => by
    by_cases htk : t.1 < k
    · have hmod : (t.1 + 1) % (k + 1) = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
      convert P.adj ⟨t.1, htk⟩ using 2 <;> (apply Fin.ext; simp [hmod, Fin.succ])
    · have htk_eq : t.1 = k := by omega
      have hmod : (t.1 + 1) % (k + 1) = 0 := by rw [htk_eq, Nat.mod_self]
      convert h0k.symm using 2 <;> (apply Fin.ext; simp [Fin.last, htk_eq, hmod] <;> omega)⟩

lemma bool4_forced_s5 :
    ∀ b1 b2 b3 b4 : Bool,
      ((if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0) + (if b4 then 1 else 0) + 1 = 3) →
      (1 + (if b1 then 1 else 0) + (if b2 || !b1 then 1 else 0) + (if b3 || !b2 then 1 else 0) +
        (if b4 || !b3 then 1 else 0) + (if !b4 then 1 else 0) + 1 ≤ 4) →
      b1 = false ∧ b2 = true ∧ b3 = false ∧ b4 = true := by
  decide

lemma seven_path_forced_n0_s5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hC7 : 7 ≤ C.card)
    (hdegC : ∀ v ∈ C, 3 ≤ (G.neighborFinset v ∩ C).card)
    (hdeg3_le4 : (C.filter (fun v => (G.neighborFinset v ∩ C).card = 3)).card ≤ 4)
    (hno_cyc7 : ¬ Nonempty (CycleVec (G.induce (C : Set V)) 7))
    (P : PathVec (G.induce (C : Set V)) 6)
    (hmax : ∀ k', PathVec (G.induce (C : Set V)) k' → k' ≤ 6) :
    (G.induce (C : Set V)).degree (P.f 0) = 3 ∧
    (G.induce (C : Set V)).degree (P.f (Fin.last 6)) = 3 ∧
    (∀ i : Fin 6, (G.induce (C : Set V)).Adj (P.f 0) (P.f i.succ) ↔ (i.1 = 0 ∨ i.1 = 2 ∨ i.1 = 4)) ∧
    (∀ i : Fin 6, (G.induce (C : Set V)).Adj (P.f i.castSucc) (P.f (Fin.last 6)) ↔ (i.1 = 1 ∨ i.1 = 3 ∨ i.1 = 5)) := by
  let H := G.induce (C : Set V)
  have hH_min : ∀ u : (C : Set V), 3 ≤ H.degree u := fun u => by
    rw [induce_deg_eq_inter_s5]; exact hdegC u.1 u.2
  have hdeg3_H : ∀ (Q : PathVec H 6), H.degree (Q.f 0) = 3 ∧ H.degree (Q.f (Fin.last 6)) = 3 := fun Q => by
    have h0_in : ∀ u, H.Adj (Q.f 0) u → u ∈ Set.range Q.f := fun u hu => by
      by_contra hnot; exact max_path_not_adj_outside_start Q hmax hnot hu
    have h6_in : ∀ u, H.Adj (Q.f (Fin.last 6)) u → u ∈ Set.range Q.f := fun u hu => by
      by_contra hnot
      have hrev_not : u ∉ Set.range Q.reverse.f := fun ⟨t, ht⟩ => hnot ⟨t.rev, ht⟩
      have hrev_adj : H.Adj (Q.reverse.f 0) u := by rw [Q.reverse_zero]; exact hu
      exact max_path_not_adj_outside_start Q.reverse hmax hrev_not hrev_adj
    have hsum_le6 : H.degree (Q.f 0) + H.degree (Q.f (Fin.last 6)) ≤ 6 := by
      by_contra hgt
      obtain ⟨i, h0i, hik⟩ := ore_pigeonhole_on_path H Q h0_in h6_in (by omega)
      exact hno_cyc7 ⟨cycleVec_of_path_close_s5 (by omega) Q i h0i hik⟩
    have h0 := hH_min (Q.f 0); have h6 := hH_min (Q.f (Fin.last 6)); omega
  let N0 : Finset (Fin 6) := Finset.univ.filter (fun i => H.Adj (P.f 0) (P.f i.succ))
  let M6 : Finset (Fin 6) := Finset.univ.filter (fun i => H.Adj (P.f i.castSucc) (P.f (Fin.last 6)))
  have hP_deg3 := hdeg3_H P
  have h0_in_P : ∀ u, H.Adj (P.f 0) u → u ∈ Set.range P.f := fun u hu => by
    by_contra hnot; exact max_path_not_adj_outside_start P hmax hnot hu
  have h6_in_P : ∀ u, H.Adj (P.f (Fin.last 6)) u → u ∈ Set.range P.f := fun u hu => by
    by_contra hnot
    have hrev_not : u ∉ Set.range P.reverse.f := fun ⟨t, ht⟩ => hnot ⟨t.rev, ht⟩
    have hrev_adj : H.Adj (P.reverse.f 0) u := by rw [P.reverse_zero]; exact hu
    exact max_path_not_adj_outside_start P.reverse hmax hrev_not hrev_adj
  have hN0_card : N0.card = 3 := by
    have hsub : N0.image (fun i : Fin 6 => P.f i.succ) ⊆ H.neighborFinset (P.f 0) := fun u hu => by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hu; exact (H.mem_neighborFinset _ _).mpr (mem_filter.mp hi).2
    have h1 := card_le_card hsub
    rw [card_image_of_injective _ (fun a b h => Fin.succ_injective _ (P.inj h)), H.card_neighborFinset_eq_degree, hP_deg3.1] at h1
    have hsub2 : H.neighborFinset (P.f 0) ⊆ N0.image (fun i : Fin 6 => P.f i.succ) := fun u hu => by
      have huadj := (H.mem_neighborFinset _ _).mp hu
      obtain ⟨j, rfl⟩ := h0_in_P u huadj
      have hj0 : j.1 ≠ 0 := fun h => huadj.ne (congrArg P.f (Fin.ext (by simp [h])))
      refine mem_image.mpr ⟨⟨j.1 - 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · have : (⟨j.1 - 1, by omega⟩ : Fin 6).succ = j := Fin.ext (by simp; omega)
        rwa [this]
      · exact congrArg P.f (Fin.ext (by simp; omega))
    have h2 := card_le_card hsub2
    rw [card_image_of_injective _ (fun a b h => Fin.succ_injective _ (P.inj h)), H.card_neighborFinset_eq_degree, hP_deg3.1] at h2
    omega
  have hM6_card : M6.card = 3 := by
    have hsub : M6.image (fun i : Fin 6 => P.f i.castSucc) ⊆ H.neighborFinset (P.f (Fin.last 6)) := fun u hu => by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hu; exact (H.mem_neighborFinset _ _).mpr (mem_filter.mp hi).2.symm
    have h1 := card_le_card hsub
    rw [card_image_of_injective _ (fun a b h => Fin.castSucc_injective _ (P.inj h)), H.card_neighborFinset_eq_degree, hP_deg3.2] at h1
    have hsub2 : H.neighborFinset (P.f (Fin.last 6)) ⊆ M6.image (fun i : Fin 6 => P.f i.castSucc) := fun u hu => by
      have huadj := (H.mem_neighborFinset _ _).mp hu
      obtain ⟨j, rfl⟩ := h6_in_P u huadj
      have hj6 : j.1 ≠ 6 := fun h => huadj.ne (congrArg P.f (Fin.ext (by simp [Fin.last, h])))
      refine mem_image.mpr ⟨⟨j.1, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      exact huadj.symm
    have h2 := card_le_card hsub2
    rw [card_image_of_injective _ (fun a b h => Fin.castSucc_injective _ (P.inj h)), H.card_neighborFinset_eq_degree, hP_deg3.2] at h2
    omega
  have hdisj_NM : Disjoint N0 M6 := Finset.disjoint_left.mpr fun i h1 h2 =>
    hno_cyc7 ⟨cycleVec_of_path_close_s5 (by omega) P i (mem_filter.mp h1).2 (mem_filter.mp h2).2⟩
  have hM6_compl : M6 = Finset.univ \ N0 := by
    refine eq_of_subset_of_card_le (fun i hi => mem_sdiff.mpr ⟨mem_univ i, fun h => (Finset.disjoint_left.mp hdisj_NM) h hi⟩) ?_
    rw [card_sdiff, inter_eq_left.mpr (subset_univ _), card_univ, Fintype.card_fin]; omega
  have h0_in_N0 : (0 : Fin 6) ∈ N0 := mem_filter.mpr ⟨mem_univ _, P.adj 0⟩
  have h5_in_M6 : (5 : Fin 6) ∈ M6 := mem_filter.mpr ⟨mem_univ _, by
    have := P.adj 5; convert this using 2; exact Fin.ext (by simp [Fin.last])⟩
  have h5_not_N0 : (5 : Fin 6) ∉ N0 := fun h => (Finset.disjoint_left.mp hdisj_NM) h h5_in_M6
  have ha_deg3 : ∀ a ∈ N0, H.degree (P.f a.castSucc) = 3 := fun a ha => by
    obtain ⟨Q, hQ0, _, _⟩ := pathVec_flip_left_s5 P a (mem_filter.mp ha).2
    have h := hdeg3_H Q
    rw [hQ0] at h; exact h.1
  have hb_deg3 : ∀ b ∈ M6, H.degree (P.f b.succ) = 3 := fun b hb => by
    obtain ⟨Q, _, hQ6, _⟩ := pathVec_flip_right_s5 P b (mem_filter.mp hb).2
    have h := hdeg3_H Q
    rw [hQ6] at h; exact h.2
  let b1 : Bool := decide ((1 : Fin 6) ∈ N0)
  let b2 : Bool := decide ((2 : Fin 6) ∈ N0)
  let b3 : Bool := decide ((3 : Fin 6) ∈ N0)
  let b4 : Bool := decide ((4 : Fin 6) ∈ N0)
  have hN0_sum : (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0) + (if b4 then 1 else 0) + 1 = 3 := by
    have hsplit : N0.card = ∑ i : Fin 6, if i ∈ N0 then 1 else 0 := by rw [← card_filter]; simp [filter_mem_eq_inter]
    rw [Fin.sum_univ_six] at hsplit
    have h0' : (0 : Fin 6) ∈ N0 := h0_in_N0
    have h5' : (5 : Fin 6) ∉ N0 := h5_not_N0
    simp only [h0', h5', ↓reduceIte] at hsplit
    dsimp only [b1, b2, b3, b4]
    simp only [decide_eq_true_eq]
    omega
  have hdeg3_count : 1 + (if b1 then 1 else 0) + (if b2 || !b1 then 1 else 0) + (if b3 || !b2 then 1 else 0) +
      (if b4 || !b3 then 1 else 0) + (if !b4 then 1 else 0) + 1 ≤ 4 := by
    let D3 : Finset (Fin 7) := Finset.univ.filter (fun t => H.degree (P.f t) = 3)
    have hD3_le4 : D3.card ≤ 4 := by
      have hsub : D3.image (fun t => (P.f t).1) ⊆ C.filter (fun v => (G.neighborFinset v ∩ C).card = 3) := fun v hv => by
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hv
        refine mem_filter.mpr ⟨(P.f t).2, ?_⟩
        rw [← induce_deg_eq_inter_s5]; exact (mem_filter.mp ht).2
      have h1 := card_le_card hsub
      rw [card_image_of_injective _ (fun a b h => P.inj (Subtype.ext h))] at h1
      omega
    have hD3_mem : ∀ t : Fin 7, (if t ∈ D3 then 1 else 0) = 1 → t ∈ D3 := fun t h => by split_ifs at h with ht; exact ht
    have h0D : (0 : Fin 7) ∈ D3 := mem_filter.mpr ⟨mem_univ _, hP_deg3.1⟩
    have h6D : (6 : Fin 7) ∈ D3 := mem_filter.mpr ⟨mem_univ _, hP_deg3.2⟩
    have h1D : (b1 = true) → (1 : Fin 7) ∈ D3 := fun h => mem_filter.mpr ⟨mem_univ _, ha_deg3 1 (of_decide_eq_true h)⟩
    have h2D : (b2 || !b1) = true → (2 : Fin 7) ∈ D3 := fun h => by
      rcases Bool.or_eq_true _ _ |>.mp h with h2 | hb1
      · exact mem_filter.mpr ⟨mem_univ _, ha_deg3 2 (of_decide_eq_true h2)⟩
      · have h1m : (1 : Fin 6) ∈ M6 := hM6_compl ▸ mem_sdiff.mpr ⟨mem_univ _, fun h' => by simp [b1, h'] at hb1⟩
        exact mem_filter.mpr ⟨mem_univ _, hb_deg3 1 h1m⟩
    have h3D : (b3 || !b2) = true → (3 : Fin 7) ∈ D3 := fun h => by
      rcases Bool.or_eq_true _ _ |>.mp h with h3 | hb2
      · exact mem_filter.mpr ⟨mem_univ _, ha_deg3 3 (of_decide_eq_true h3)⟩
      · have h2m : (2 : Fin 6) ∈ M6 := hM6_compl ▸ mem_sdiff.mpr ⟨mem_univ _, fun h' => by simp [b2, h'] at hb2⟩
        exact mem_filter.mpr ⟨mem_univ _, hb_deg3 2 h2m⟩
    have h4D : (b4 || !b3) = true → (4 : Fin 7) ∈ D3 := fun h => by
      rcases Bool.or_eq_true _ _ |>.mp h with h4 | hb3
      · exact mem_filter.mpr ⟨mem_univ _, ha_deg3 4 (of_decide_eq_true h4)⟩
      · have h3m : (3 : Fin 6) ∈ M6 := hM6_compl ▸ mem_sdiff.mpr ⟨mem_univ _, fun h' => by simp [b3, h'] at hb3⟩
        exact mem_filter.mpr ⟨mem_univ _, hb_deg3 3 h3m⟩
    have h5D : (!b4) = true → (5 : Fin 7) ∈ D3 := fun h => by
      have h4m : (4 : Fin 6) ∈ M6 := hM6_compl ▸ mem_sdiff.mpr ⟨mem_univ _, fun h' => by simp [b4, h'] at h⟩
      exact mem_filter.mpr ⟨mem_univ _, hb_deg3 4 h4m⟩
    have hsum7 : D3.card = ∑ t : Fin 7, if t ∈ D3 then 1 else 0 := by rw [← card_filter]; simp [filter_mem_eq_inter]
    rw [Fin.sum_univ_seven] at hsum7
    have c0 : 1 ≤ if (0 : Fin 7) ∈ D3 then 1 else 0 := by simp [h0D]
    have c6 : 1 ≤ if (6 : Fin 7) ∈ D3 then 1 else 0 := by simp [h6D]
    have c1 : (if b1 then 1 else 0) ≤ if (1 : Fin 7) ∈ D3 then 1 else 0 := by cases hb : b1; simp; simp [h1D hb]
    have c2 : (if b2 || !b1 then 1 else 0) ≤ if (2 : Fin 7) ∈ D3 then 1 else 0 := by cases hb : b2 || !b1; simp; simp [h2D hb]
    have c3 : (if b3 || !b2 then 1 else 0) ≤ if (3 : Fin 7) ∈ D3 then 1 else 0 := by cases hb : b3 || !b2; simp; simp [h3D hb]
    have c4 : (if b4 || !b3 then 1 else 0) ≤ if (4 : Fin 7) ∈ D3 then 1 else 0 := by cases hb : b4 || !b3; simp; simp [h4D hb]
    have c5 : (if !b4 then 1 else 0) ≤ if (5 : Fin 7) ∈ D3 then 1 else 0 := by cases hb : !b4; simp; simp [h5D hb]
    omega
  obtain ⟨hb1, hb2, hb3, hb4⟩ := bool4_forced_s5 b1 b2 b3 b4 hN0_sum hdeg3_count
  have hN0_iff : ∀ i : Fin 6, H.Adj (P.f 0) (P.f i.succ) ↔ (i.1 = 0 ∨ i.1 = 2 ∨ i.1 = 4) := fun i => by
    fin_cases i
    · exact iff_of_true (mem_filter.mp h0_in_N0).2 (Or.inl rfl)
    · exact iff_of_false (fun h => by have : b1 = true := decide_eq_true (mem_filter.mpr ⟨mem_univ _, h⟩); rw [hb1] at this; contradiction) (by decide)
    · exact iff_of_true (mem_filter.mp (of_decide_eq_true hb2)).2 (Or.inr (Or.inl rfl))
    · exact iff_of_false (fun h => by have : b3 = true := decide_eq_true (mem_filter.mpr ⟨mem_univ _, h⟩); rw [hb3] at this; contradiction) (by decide)
    · exact iff_of_true (mem_filter.mp (of_decide_eq_true hb4)).2 (Or.inr (Or.inr rfl))
    · exact iff_of_false (fun h => h5_not_N0 (mem_filter.mpr ⟨mem_univ _, h⟩)) (by decide)
  refine ⟨hP_deg3.1, hP_deg3.2, hN0_iff, fun i => ?_⟩
  have hM6_iff : i ∈ M6 ↔ i ∉ N0 := by rw [hM6_compl, mem_sdiff]; simp
  rw [show H.Adj (P.f i.castSucc) (P.f (Fin.last 6)) ↔ i ∈ M6 from by simp [M6], hM6_iff]
  have hmem : i ∈ N0 ↔ H.Adj (P.f 0) (P.f i.succ) := by simp [N0]
  rw [hmem, hN0_iff i]
  omega

/-! ## Section 2: `k_mid` (`2 ≤ S.card ≤ 3`, `4 ≤ Δ ≤ 7`) -/

lemma seven_vert_deg3_dichotomy_s5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hC7 : C.card = 7)
    (hdegC : ∀ v ∈ C, 3 ≤ (G.neighborFinset v ∩ C).card)
    (hdeg3_le4 : (C.filter (fun v => (G.neighborFinset v ∩ C).card = 3)).card ≤ 4) :
    Nonempty (CycleVec (G.induce (C : Set V)) 7) ∨
    ∃ x0 y0 : V, x0 ∈ C ∧ y0 ∈ C ∧ x0 ≠ y0 ∧
      (G.neighborFinset x0 ∩ C).card = 3 ∧
      IsConnectedSet G ({x0, y0} : Finset V) ∧
      ∀ v ∈ C, v ∈ ({x0, y0} : Finset V) ∨ G.Adj x0 v ∨ G.Adj y0 v := by
  classical
  let H := G.induce (C : Set V)
  have hcardC : Fintype.card (C : Set V) = 7 := (Fintype.card_coe C).trans hC7
  have hCconn : H.Connected := induce_connected_of_le8_deg3_s5 G C (by omega) (by omega) hdegC hdeg3_le4
  by_cases hcyc : Nonempty (CycleVec H 7)
  · exact Or.inl hcyc
  · right
    haveI : Nonempty (C : Set V) := Fintype.card_pos_iff.mp (by rw [hcardC]; omega)
    obtain ⟨k, P, hmax⟩ := exists_max_pathVec H
    have hk_ge6 : 6 ≤ k := max_path_len_ge6_of_deg3_s5 G C (by omega) hCconn hdegC P hmax
    have hk_le6 : k ≤ 6 := by
      have h1 := Fintype.card_le_of_injective P.f P.inj
      rw [Fintype.card_fin, hcardC] at h1; omega
    have hk_eq6 : k = 6 := by omega
    subst hk_eq6
    have hforced := seven_path_forced_n0_s5 G C (by omega) hdegC hdeg3_le4 hcyc P hmax
    have h0_deg3 : (G.neighborFinset (P.f 0).1 ∩ C).card = 3 := by
      rw [← induce_deg_eq_inter_s5]; exact hforced.1
    have h01 : H.Adj (P.f 0) (P.f 1) := (hforced.2.2.1 0).mpr (Or.inl rfl)
    have h03 : H.Adj (P.f 0) (P.f 3) := (hforced.2.2.1 2).mpr (Or.inr (Or.inl rfl))
    have h05 : H.Adj (P.f 0) (P.f 5) := (hforced.2.2.1 4).mpr (Or.inr (Or.inr rfl))
    have h16 : H.Adj (P.f 1) (P.f 6) := (hforced.2.2.2 1).mpr (Or.inl rfl)
    have h36 : H.Adj (P.f 3) (P.f 6) := (hforced.2.2.2 3).mpr (Or.inr (Or.inl rfl))
    have h56 : H.Adj (P.f 5) (P.f 6) := (hforced.2.2.2 5).mpr (Or.inr (Or.inr rfl))
    have h12 : H.Adj (P.f 1) (P.f 2) := P.adj 1
    have h23 : H.Adj (P.f 2) (P.f 3) := P.adj 2
    have h34 : H.Adj (P.f 3) (P.f 4) := P.adj 3
    have h45 : H.Adj (P.f 4) (P.f 5) := P.adj 4
    -- `P.f 2` cannot hit `P.f 4` (else `[0, 1, 2, 4, 5, 6, 3]` is a 7-cycle), nor `0` or `6`.
    have h24 : ¬ H.Adj (P.f 2) (P.f 4) := fun h => by
      let c : Fin 7 → (C : Set V) := ![P.f 0, P.f 1, P.f 2, P.f 4, P.f 5, P.f 6, P.f 3]
      have hc_inj : Function.Injective c := fun a b hab => by
        fin_cases a <;> fin_cases b <;> dsimp [c] at hab <;> try rfl
        all_goals (exfalso; have := congrArg Fin.val (P.inj hab); simp at this)
      have hc_adj : ∀ t : Fin 7, H.Adj (c t) (c ⟨(t.1 + 1) % 7, Nat.mod_lt _ (by omega)⟩) := fun t => by
        fin_cases t <;> simp [c]
        · exact h01
        · exact h12
        · exact h
        · exact h45
        · exact h56
        · exact h36.symm
        · exact h03.symm
      exact hcyc ⟨⟨by omega, c, hc_inj, hc_adj⟩⟩
    have h02 : ¬ H.Adj (P.f 0) (P.f 2) := fun h => (hforced.2.2.1 1).mp h |>.elim (by simp) (by simp)
    have h04 : ¬ H.Adj (P.f 0) (P.f 4) := fun h => (hforced.2.2.1 3).mp h |>.elim (by simp) (by simp)
    have h26 : ¬ H.Adj (P.f 2) (P.f 6) := fun h => (hforced.2.2.2 2).mp h |>.elim (by simp) (by simp)
    have h46 : ¬ H.Adj (P.f 4) (P.f 6) := fun h => (hforced.2.2.2 4).mp h |>.elim (by simp) (by simp)
    have h2_sub : H.neighborFinset (P.f 2) ⊆ {P.f 1, P.f 3, P.f 5} := fun u hu => by
      have hadj := (H.mem_neighborFinset _ _).mp hu
      have hsurj : Function.Surjective P.f := (Fintype.bijective_iff_injective_and_card P.f).mpr
        ⟨P.inj, by rw [Fintype.card_fin, hcardC]⟩ |>.2
      obtain ⟨j, rfl⟩ := hsurj u
      fin_cases j
      · exact absurd hadj.symm h02
      · simp
      · exact absurd hadj H.irrefl
      · simp
      · exact absurd hadj h24
      · simp
      · exact absurd hadj h26
    have h25 : H.Adj (P.f 2) (P.f 5) := by
      by_contra hno
      have hsub : H.neighborFinset (P.f 2) ⊆ {P.f 1, P.f 3} := fun u hu => by
        rcases mem_insert.mp (h2_sub hu) with rfl | hu'
        · exact mem_insert_self _ _
        · rcases mem_insert.mp hu' with rfl | hu''
          · exact mem_insert_of_mem (mem_singleton_self _)
          · exact absurd (mem_singleton.mp hu'' ▸ (H.mem_neighborFinset _ _).mp hu) hno
      have h1 := card_le_card hsub
      have h2 := card_le_two (a := P.f 1) (b := P.f 3)
      have h3 := hdegC (P.f 2).1 (P.f 2).2; rw [← induce_deg_eq_inter_s5, ← H.card_neighborFinset_eq_degree] at h3
      omega
    have h4_sub : H.neighborFinset (P.f 4) ⊆ {P.f 1, P.f 3, P.f 5} := fun u hu => by
      have hadj := (H.mem_neighborFinset _ _).mp hu
      have hsurj : Function.Surjective P.f := (Fintype.bijective_iff_injective_and_card P.f).mpr
        ⟨P.inj, by rw [Fintype.card_fin, hcardC]⟩ |>.2
      obtain ⟨j, rfl⟩ := hsurj u
      fin_cases j
      · exact absurd hadj.symm h04
      · simp
      · exact absurd hadj.symm h24
      · simp
      · exact absurd hadj H.irrefl
      · simp
      · exact absurd hadj h46
    have h14 : H.Adj (P.f 4) (P.f 1) := by
      by_contra hno
      have hsub : H.neighborFinset (P.f 4) ⊆ {P.f 3, P.f 5} := fun u hu => by
        rcases mem_insert.mp (h4_sub hu) with rfl | hu'
        · exact absurd ((H.mem_neighborFinset _ _).mp hu) hno
        · exact hu'
      have h1 := card_le_card hsub
      have h2 := card_le_two (a := P.f 3) (b := P.f 5)
      have h3 := hdegC (P.f 4).1 (P.f 4).2; rw [← induce_deg_eq_inter_s5, ← H.card_neighborFinset_eq_degree] at h3
      omega
    refine ⟨(P.f 0).1, (P.f 1).1, (P.f 0).2, (P.f 1).2, fun h => by
      have := congrArg Fin.val (P.inj (Subtype.ext h)); simp at this, h0_deg3,
      isConnectedSet_pair_s5 G (a := (P.f 0).1) (b := (P.f 1).1) h01, fun v hv => ?_⟩
    have hsurj : Function.Surjective P.f := (Fintype.bijective_iff_injective_and_card P.f).mpr
      ⟨P.inj, by rw [Fintype.card_fin, hcardC]⟩ |>.2
    obtain ⟨j, hj⟩ := hsurj ⟨v, hv⟩
    have hv_eq : v = (P.f j).1 := congrArg Subtype.val hj.symm
    rw [hv_eq]
    fin_cases j
    · exact Or.inl (mem_insert_self _ _)
    · exact Or.inl (mem_insert_of_mem (mem_singleton_self _))
    · exact Or.inr (Or.inr h12)
    · exact Or.inr (Or.inl h03)
    · exact Or.inr (Or.inr h14.symm)
    · exact Or.inr (Or.inl h05)
    · exact Or.inr (Or.inr h16)

lemma eight_vert_deg3_dichotomy_s5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hC8 : C.card = 8)
    (hdegC : ∀ v ∈ C, 3 ≤ (G.neighborFinset v ∩ C).card)
    (hdeg3_le4 : (C.filter (fun v => (G.neighborFinset v ∩ C).card = 3)).card ≤ 4) :
    Nonempty (CycleVec (G.induce (C : Set V)) 8) ∨
    ∃ P : PathVec (G.induce (C : Set V)) 7,
      ((G.induce (C : Set V)).degree (P.f 0) = 3 ∧
       (G.induce (C : Set V)).degree (P.f (Fin.last 7)) ≤ 4) := by
  classical
  let H := G.induce (C : Set V)
  have hcardC : Fintype.card (C : Set V) = 8 := (Fintype.card_coe C).trans hC8
  have hCconn : H.Connected := induce_connected_of_le8_deg3_s5 G C (by omega) (by omega) hdegC hdeg3_le4
  have hH_min : ∀ u : (C : Set V), 3 ≤ H.degree u := fun u => by
    rw [induce_deg_eq_inter_s5]; exact hdegC u.1 u.2
  by_cases hcyc : Nonempty (CycleVec H 8)
  · exact Or.inl hcyc
  · right
    haveI : Nonempty (C : Set V) := Fintype.card_pos_iff.mp (by rw [hcardC]; omega)
    obtain ⟨k, P, hmax⟩ := exists_max_pathVec H
    have hk_ge6 : 6 ≤ k := max_path_len_ge6_of_deg3_s5 G C (by omega) hCconn hdegC P hmax
    have hk_le7 : k ≤ 7 := by
      have h1 := Fintype.card_le_of_injective P.f P.inj
      rw [Fintype.card_fin, hcardC] at h1; omega
    by_cases hk6 : k = 6
    · exfalso
      subst hk6
      have hex_out : ∃ x : (C : Set V), x ∉ Set.range P.f := by
        by_contra hall; push Not at hall
        have := Fintype.card_of_bijective ⟨P.inj, hall⟩; rw [Fintype.card_fin, hcardC] at this; omega
      obtain ⟨x, hx⟩ := hex_out
      have hno_cyc7 : ¬ Nonempty (CycleVec H 7) := fun ⟨C7⟩ => by
        let ranC : Finset (C : Set V) := Finset.univ.image C7.f
        have hran_card : ranC.card = 7 := by rw [card_image_of_injective _ C7.inj, card_univ, Fintype.card_fin]
        have hex_y : ∃ y : (C : Set V), y ∉ Set.range C7.f := by
          by_contra hall; push Not at hall
          have := Fintype.card_of_bijective ⟨C7.inj, hall⟩; rw [Fintype.card_fin, hcardC] at this; omega
        obtain ⟨y, hy_not⟩ := hex_y
        let P6 : PathVec H 6 :=
          ⟨C7.f, C7.inj, fun t => by
            have := C7.adj t.castSucc
            have hnext : (⟨((t.castSucc : Fin 7).1 + 1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = t.succ :=
              Fin.ext (by simp only [Fin.val_castSucc, Fin.val_succ]; exact Nat.mod_eq_of_lt (by omega))
            rw [hnext] at this; exact this⟩
        obtain ⟨m, w, hw_not, hmw⟩ := exists_edge_from_path_outside H hCconn P6 (by rw [hcardC]; omega)
        let R7 := C7.rotate m
        let Q : PathVec H 7 :=
          ⟨fun i => if h : i.1 = 0 then w else R7.f ⟨i.1 - 1, by omega⟩,
           fun a b hab => by
             dsimp only at hab; split_ifs at hab with ha hb hb
             · exact Fin.ext (ha.trans hb.symm)
             · exact absurd ⟨_, hab.symm⟩ hw_not
             · exact absurd ⟨_, hab⟩ hw_not
             · have := congrArg Fin.val (R7.inj hab); dsimp at this; exact Fin.ext (by omega),
           fun t => by
             change H.Adj
               (if h : (t.castSucc : Fin 8).1 = 0 then w else R7.f ⟨(t.castSucc : Fin 8).1 - 1, by omega⟩)
               (if h : (t.succ : Fin 8).1 = 0 then w else R7.f ⟨(t.succ : Fin 8).1 - 1, by omega⟩)
             by_cases h0 : (t.castSucc : Fin 8).1 = 0
             · by_cases h1 : (t.succ : Fin 8).1 = 0
               · exfalso; have := t.2; simp [Fin.val_castSucc, Fin.val_succ] at h0 h1
               · rw [dif_pos h0, dif_neg h1]
                 have hR0 : (⟨(t.succ : Fin 8).1 - 1, by omega⟩ : Fin 7) = 0 := Fin.ext (by simp [Fin.val_castSucc] at h0; simp [h0])
                 rw [hR0]; change H.Adj w (C7.f ⟨(m.1 + 0) % 7, Nat.mod_lt _ (by omega)⟩)
                 have hm0 : (⟨(m.1 + 0) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = m := Fin.ext (by simp [Nat.mod_eq_of_lt m.2])
                 rw [hm0]; exact hmw.symm
             · by_cases h1 : (t.succ : Fin 8).1 = 0
               · exfalso; simp [Fin.val_castSucc, Fin.val_succ] at h1
               · rw [dif_neg h0, dif_neg h1]
                 have hR := R7.adj ⟨(t.castSucc : Fin 8).1 - 1, by omega⟩
                 have hstep : (⟨(((t.castSucc : Fin 8).1 - 1) + 1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) =
                     ⟨(t.succ : Fin 8).1 - 1, by omega⟩ := by
                   apply Fin.ext; dsimp
                   have ht1 : (t.castSucc : Fin 8).1 ≠ 0 := h0
                   have ht7 : (t.castSucc : Fin 8).1 < 7 := t.2
                   simp only [Fin.val_castSucc, Fin.val_succ] at ht1 ht7 ⊢
                   rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt (by omega)]
                 rw [hstep] at hR; exact hR⟩
        have := hmax 7 Q; omega
      have hforced := seven_path_forced_n0_s5 G C (by omega) hdegC hdeg3_le4 hno_cyc7 P hmax
      have h03 : H.Adj (P.f 0) (P.f 3) := (hforced.2.2.1 2).mpr (Or.inr (Or.inl rfl))
      have h05 : H.Adj (P.f 0) (P.f 5) := (hforced.2.2.1 4).mpr (Or.inr (Or.inr rfl))
      have h01 : H.Adj (P.f 0) (P.f 1) := (hforced.2.2.1 0).mpr (Or.inl rfl)
      have h36 : H.Adj (P.f 3) (P.f 6) := (hforced.2.2.2 3).mpr (Or.inr (Or.inl rfl))
      have h56 : H.Adj (P.f 5) (P.f 6) := (hforced.2.2.2 5).mpr (Or.inr (Or.inr rfl))
      -- Flipping at `a = 2` (`0 ~ 3`) gives `Q2` with `Q2.f 0 = P.f 2` ⇒ `H.degree (P.f 2) = 3`.
      -- Flipping at `a = 4` (`0 ~ 5`) gives `Q4` with `Q4.f 0 = P.f 4` ⇒ `H.degree (P.f 4) = 3`.
      --Wait: `seven_path_forced_n0_s5` ALREADY gives `H.degree (Q.f 0) = 3` when applied to `Q2`, `Q4`!
      obtain ⟨Q2, hQ2_0, _, _⟩ := pathVec_flip_left_s5 P 2 h03
      obtain ⟨Q4, hQ4_0, _, _⟩ := pathVec_flip_left_s5 P 4 h05
      have h2_deg3 : H.degree (P.f 2) = 3 := by
        have h2cast : (Fin.castSucc (2 : Fin 6) : Fin 7) = 2 := by apply Fin.ext; simp
        have hstep : H.degree (P.f (Fin.castSucc (2 : Fin 6))) = 3 := by
          rw [← hQ2_0]
          exact (seven_path_forced_n0_s5 G C (by omega) hdegC hdeg3_le4 hno_cyc7 Q2 hmax).1
        rw [← h2cast]; exact hstep
      have h4_deg3 : H.degree (P.f 4) = 3 := by
        have h4cast : (Fin.castSucc (4 : Fin 6) : Fin 7) = 4 := by apply Fin.ext; simp
        have hstep : H.degree (P.f (Fin.castSucc (4 : Fin 6))) = 3 := by
          rw [← hQ4_0]
          exact (seven_path_forced_n0_s5 G C (by omega) hdegC hdeg3_le4 hno_cyc7 Q4 hmax).1
        rw [← h4cast]; exact hstep
      -- Now `P.f 0, P.f 2, P.f 4, P.f 6` are 4 distinct vertices of `H.degree = 3`, so `4 ≤ H.degree x`!
      have hx_deg4 : 4 ≤ H.degree x := by
        by_contra hlt
        have hx_deg3 : H.degree x = 3 := by have := hH_min x; omega
        let D3 : Finset (C : Set V) := {x, P.f 0, P.f 2, P.f 4, P.f 6}
        have hD3_5 : D3.card = 5 := by
          have hx0 : x ≠ P.f 0 := fun h => hx ⟨0, h.symm⟩
          have hx2 : x ≠ P.f 2 := fun h => hx ⟨2, h.symm⟩
          have hx4 : x ≠ P.f 4 := fun h => hx ⟨4, h.symm⟩
          have hx6 : x ≠ P.f 6 := fun h => hx ⟨6, h.symm⟩
          have h02 : P.f 0 ≠ P.f 2 := fun h => by have := congrArg Fin.val (P.inj h); simp at this
          have h04 : P.f 0 ≠ P.f 4 := fun h => by have := congrArg Fin.val (P.inj h); simp at this
          have h06 : P.f 0 ≠ P.f 6 := fun h => by have := congrArg Fin.val (P.inj h); simp at this
          have h24 : P.f 2 ≠ P.f 4 := fun h => by have := congrArg Fin.val (P.inj h); simp at this
          have h26 : P.f 2 ≠ P.f 6 := fun h => by have := congrArg Fin.val (P.inj h); simp at this
          have h46 : P.f 4 ≠ P.f 6 := fun h => by have := congrArg Fin.val (P.inj h); simp at this
          simp only [D3]
          rw [card_insert_of_notMem (by simp [hx0, hx2, hx4, hx6]),
              card_insert_of_notMem (by simp [h02, h04, h06]),
              card_insert_of_notMem (by simp [h24, h26]),
              card_pair h46]
        have hsub : D3.image Subtype.val ⊆ C.filter (fun v => (G.neighborFinset v ∩ C).card = 3) := fun v hv => by
          obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
          refine mem_filter.mpr ⟨u.2, ?_⟩
          rw [← induce_deg_eq_inter_s5]
          rcases mem_insert.mp hu with rfl | hu1; exact hx_deg3
          rcases mem_insert.mp hu1 with rfl | hu2; exact hforced.1
          rcases mem_insert.mp hu2 with rfl | hu3; exact h2_deg3
          rcases mem_insert.mp hu3 with rfl | hu4; exact h4_deg3
          rw [mem_singleton.mp hu4]; exact hforced.2.1
        have h1 := card_le_card hsub
        rw [card_image_of_injective _ Subtype.val_injective, hD3_5] at h1; omega
      -- Since `H.degree x ≥ 4`, `H.neighborFinset x ⊆ Set.range P.f` (`7` verts), and `x` cannot hit `P.f 0, P.f 6` (`hmax`),
      -- `x` hits `P.f 2` or `P.f 4` (since `|{1, 3, 5}| = 3 < 4`)!
      have hx_in24 : H.Adj x (P.f 2) ∨ H.Adj x (P.f 4) := by
        by_contra hno
        push Not at hno
        have hsub : H.neighborFinset x ⊆ {P.f 1, P.f 3, P.f 5} := fun u hu => by
          have hadj := (H.mem_neighborFinset _ _).mp hu
          have hux : u ≠ x := hadj.ne.symm
          have huP : u ∈ Set.range P.f := by
            by_contra hnot
            -- `u` and `x` are both outside `Set.range P.f`, impossible since `|Set.range P.f| = 7` and `|C| = 8`!
            have hle : (insert u (insert x (Finset.univ.image P.f))).card ≤ Fintype.card (C : Set V) := card_le_univ _
            rw [card_insert_of_notMem (fun h => by
              rcases mem_insert.mp h with h1 | h2; exact hux h1; exact hnot (by obtain ⟨j, _, rfl⟩ := mem_image.mp h2; exact ⟨j, rfl⟩)),
              card_insert_of_notMem (fun h => hx (by obtain ⟨j, _, rfl⟩ := mem_image.mp h; exact ⟨j, rfl⟩)),
              card_image_of_injective _ P.inj, card_univ, Fintype.card_fin, hcardC] at hle
            omega
          obtain ⟨j, rfl⟩ := huP
          fin_cases j
          · exact absurd hadj.symm (fun h => max_path_not_adj_outside_start P hmax hx h)
          · simp
          · exact absurd hadj hno.1
          · simp
          · exact absurd hadj hno.2
          · simp
          · exact absurd hadj.symm (fun h => by
              have hxrev : x ∉ Set.range P.reverse.f := fun ⟨t, ht⟩ => hx ⟨t.rev, ht⟩
              exact max_path_not_adj_outside_start P.reverse hmax hxrev (by rw [P.reverse_zero]; exact h))
        have h1 := card_le_card hsub
        have h2 : ({P.f 1, P.f 3, P.f 5} : Finset (C : Set V)).card ≤ 3 :=
          (card_insert_le _ _).trans (Nat.succ_le_succ (card_le_two))
        rw [H.card_neighborFinset_eq_degree] at h1; omega
      rcases hx_in24 with hx2 | hx4
      · -- `x - 2 - 1 - 0 - 3 - 4 - 5 - 6` is a `PathVec H 7`, contradicting `hmax`!
        let Q : PathVec H 7 :=
          ⟨![x, P.f 2, P.f 1, P.f 0, P.f 3, P.f 4, P.f 5, P.f 6],
           fun a b hab => by
             fin_cases a <;> fin_cases b <;> try rfl
             all_goals (exfalso; first
               | exact hx ⟨_, hab⟩
               | exact hx ⟨_, hab.symm⟩
               | have h := congrArg Fin.val (P.inj hab); simp at h),
           fun t => by
             fin_cases t
             · exact hx2
             · exact (P.adj 1).symm
             · exact (P.adj 0).symm
             · exact h03
             · exact P.adj 3
             · exact P.adj 4
             · exact P.adj 5⟩
        have := hmax 7 Q; omega
      · -- `0 - 1 - 2 - 3 - 6 - 5 - 4 - x` is a `PathVec H 7`, contradicting `hmax`!
        let Q : PathVec H 7 :=
          ⟨![P.f 0, P.f 1, P.f 2, P.f 3, P.f 6, P.f 5, P.f 4, x],
           fun a b hab => by
             fin_cases a <;> fin_cases b <;> try rfl
             all_goals (exfalso; first
               | exact hx ⟨_, hab⟩
               | exact hx ⟨_, hab.symm⟩
               | have h := congrArg Fin.val (P.inj hab); simp at h),
           fun t => by
             fin_cases t
             · exact P.adj 0
             · exact P.adj 1
             · exact P.adj 2
             · exact h36
             · exact (P.adj 5).symm
             · exact (P.adj 4).symm
             · exact hx4.symm⟩
        have := hmax 7 Q; omega
    · have hk7 : k = 7 := by omega
      subst hk7
      have hsurj : Function.Surjective P.f := (Fintype.bijective_iff_injective_and_card P.f).mpr
        ⟨P.inj, by rw [Fintype.card_fin, hcardC]⟩ |>.2
      have hsum_le7 : H.degree (P.f 0) + H.degree (P.f (Fin.last 7)) ≤ 7 := by
        by_contra hgt
        obtain ⟨i, h0i, hik⟩ := ore_pigeonhole_on_path H P (fun u _ => hsurj u) (fun u _ => hsurj u) (by omega)
        exact hcyc ⟨cycleVec_of_path_close_s5 (by omega) P i h0i hik⟩
      have h0 := hH_min (P.f 0); have h7 := hH_min (P.f (Fin.last 7))
      by_cases h0_3 : H.degree (P.f 0) = 3
      · exact ⟨P, h0_3, by change H.degree (P.f (Fin.last 7)) ≤ 4; omega⟩
      · exact ⟨P.reverse, by rw [P.reverse_zero]; change H.degree (P.f (Fin.last 7)) = 3; omega,
          by rw [P.reverse_last]; change H.degree (P.f 0) ≤ 4; omega⟩

lemma conn_dom_deg3_le10_s5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hC10 : C.card = 10)
    (hCconn : (G.induce (C : Set V)).Connected)
    (hdegC : ∀ v ∈ C, 3 ≤ (G.neighborFinset v ∩ C).card)
    (hdeg3_le4 : (C.filter (fun v => (G.neighborFinset v ∩ C).card = 3)).card ≤ 4)
    (w0 : V) (hw0 : w0 ∈ C) (hw0_deg : (G.neighborFinset w0 ∩ C).card = 3) :
    ∃ D : Finset V, D ⊆ C ∧ w0 ∈ D ∧ D.card ≤ 4 ∧ IsConnectedSet G D ∧
      D.card + ((C \ D).filter (fun v => (G.neighborFinset v ∩ C).card ≠ 3 ∧ ∀ d ∈ D, ¬ G.Adj d v)).card ≤ 5 := by
  classical
  let D3 := C.filter (fun v => (G.neighborFinset v ∩ C).card = 3)
  let N0 := G.neighborFinset w0 ∩ C
  have hN0_sub : N0 ⊆ C := inter_subset_right
  have hN0_card : N0.card = 3 := hw0_deg
  have hw0_nN0 : w0 ∉ N0 := fun h => G.irrefl ((G.mem_neighborFinset w0 w0).mp (mem_inter.mp h).1)
  let M0 := C \ insert w0 N0
  have hM0_sub : M0 ⊆ C := sdiff_subset
  have hM0_card : M0.card = 6 := by
    dsimp only [M0]; rw [card_sdiff, inter_eq_left.mpr (insert_subset hw0 hN0_sub),
      card_insert_of_notMem hw0_nN0, hN0_card, hC10]
  have hpart_C : ∀ v ∈ C, v = w0 ∨ v ∈ N0 ∨ v ∈ M0 := fun v hv => by
    by_cases h1 : v = w0; exact Or.inl h1
    by_cases h2 : v ∈ N0; exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr (mem_sdiff.mpr ⟨hv, by simp [h1, h2]⟩))
  -- Helper: given `D` with `w0 ∈ D ⊆ C`, `D.card ≤ 4`, `IsConnectedSet G D`, and bound on `M0 \ D3` missed by `D`:
  have hclose_D : ∀ D : Finset V, D ⊆ C → w0 ∈ D → D.card ≤ 4 → IsConnectedSet G D →
      (∀ v ∈ N0, v ∈ D ∨ ∃ d ∈ D, G.Adj d v) →
      D.card + ((M0 \ D).filter (fun v => (G.neighborFinset v ∩ C).card ≠ 3 ∧ ∀ d ∈ D, ¬ G.Adj d v)).card ≤ 5 →
      ∃ D' : Finset V, D' ⊆ C ∧ w0 ∈ D' ∧ D'.card ≤ 4 ∧ IsConnectedSet G D' ∧
        D'.card + ((C \ D').filter (fun v => (G.neighborFinset v ∩ C).card ≠ 3 ∧ ∀ d ∈ D', ¬ G.Adj d v)).card ≤ 5 := by
    intro D hDC hw0D hDc hDconn hN0cov hbud
    refine ⟨D, hDC, hw0D, hDc, hDconn, ?_⟩
    have hsub : (C \ D).filter (fun v => (G.neighborFinset v ∩ C).card ≠ 3 ∧ ∀ d ∈ D, ¬ G.Adj d v) ⊆
        (M0 \ D).filter (fun v => (G.neighborFinset v ∩ C).card ≠ 3 ∧ ∀ d ∈ D, ¬ G.Adj d v) := fun v hv => by
      have hvC := (mem_sdiff.mp (mem_filter.mp hv).1).1
      have hvnD := (mem_sdiff.mp (mem_filter.mp hv).1).2
      have hprop := (mem_filter.mp hv).2
      rcases hpart_C v hvC with rfl | hvN | hvM
      · exact absurd hw0D hvnD
      · exfalso
        rcases hN0cov v hvN with hvD | ⟨d, hd, hdv⟩
        · exact hvnD hvD
        · exact hprop.2 d hd hdv
      · exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvM, hvnD⟩, hprop⟩
    have := card_le_card hsub; omega
  have hN0_cov_w0 : ∀ v ∈ N0, G.Adj w0 v := fun v hv => (G.mem_neighborFinset w0 v).mp (mem_inter.mp hv).1
  -- Case 1: some `a ∈ N0` has `3 ≤ (G.neighborFinset a ∩ M0).card`
  by_cases hc_a3 : ∃ a ∈ N0, 3 ≤ (G.neighborFinset a ∩ M0).card
  · obtain ⟨a, haN0, haM3⟩ := hc_a3
    let U := M0 \ G.neighborFinset a
    have hU_le3 : U.card ≤ 3 := by
      have h1 : (G.neighborFinset a ∩ M0).card ≤ M0.card := card_le_card inter_subset_right
      dsimp only [U]; rw [card_sdiff]; omega
    by_cases hUD2 : (U.filter (fun v => (G.neighborFinset v ∩ C).card ≠ 3)).card ≤ 2
    · exact hclose_D {w0, a} (insert_subset hw0 (singleton_subset_iff.mpr (hN0_sub haN0)))
        (mem_insert_self _ _) (by have := card_le_two (a := w0) (b := a); omega)
        (isConnectedSet_pair_s5 G (a := w0) (b := a) (hN0_cov_w0 a haN0))
        (fun v hv => Or.inr ⟨w0, mem_insert_self _ _, hN0_cov_w0 v hv⟩)
        (by
          have hsub : (M0 \ {w0, a}).filter (fun v => (G.neighborFinset v ∩ C).card ≠ 3 ∧ ∀ d ∈ ({w0, a} : Finset V), ¬ G.Adj d v) ⊆
              U.filter (fun v => (G.neighborFinset v ∩ C).card ≠ 3) := fun v hv => by
            have hvM := (mem_sdiff.mp (mem_filter.mp hv).1).1
            have hp := (mem_filter.mp hv).2
            exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvM, fun h => hp.2 a (mem_insert_of_mem (mem_singleton_self a)) ((G.mem_neighborFinset a v).mp h)⟩, hp.1⟩
          have := card_le_card hsub; have := card_le_two (a := w0) (b := a); omega)
    · have hU3 : U.card = 3 := by
        have := card_le_card (filter_subset (fun v => (G.neighborFinset v ∩ C).card ≠ 3) U); omega
      have hU_all4 : ∀ u ∈ U, 4 ≤ (G.neighborFinset u ∩ C).card := fun u hu => by
        have huM : u ∈ M0 := (mem_sdiff.mp hu).1
        have hu_nD3 : (G.neighborFinset u ∩ C).card ≠ 3 := by
          intro h3
          have hsub : U.filter (fun v => (G.neighborFinset v ∩ C).card ≠ 3) ⊆ U.erase u := fun v hv =>
            mem_erase.mpr ⟨fun h => (mem_filter.mp hv).2 (h ▸ h3), (mem_filter.mp hv).1⟩
          have := card_le_card hsub; rw [card_erase_of_mem hu, hU3] at this; omega
        have := hdegC u (hM0_sub huM); omega
      let Cand := (G.neighborFinset a ∩ M0) ∪ (N0.erase a)
      have hCand_le5 : Cand.card ≤ 5 := by
        have h1 : (G.neighborFinset a ∩ M0).card = 3 := by dsimp only [U] at hU3; rw [card_sdiff] at hU3; omega
        have h2 := card_union_le (G.neighborFinset a ∩ M0) (N0.erase a)
        rw [card_erase_of_mem haN0] at h2; dsimp only [Cand]; omega
      have hhit2 : ∃ b ∈ Cand, 2 ≤ (U.filter (fun v => G.Adj b v)).card := by
        by_contra hno; push Not at hno
        have hsum_le5 : ∑ u ∈ U, (G.neighborFinset u ∩ Cand).card ≤ 5 := by
          have hsw : ∑ u ∈ U, (G.neighborFinset u ∩ Cand).card = ∑ b ∈ Cand, (U.filter (fun v => G.Adj b v)).card := by
            have hL : ∑ u ∈ U, (G.neighborFinset u ∩ Cand).card = ∑ u ∈ U, ∑ b ∈ Cand, if G.Adj b u then 1 else 0 :=
              sum_congr rfl fun u _ => by rw [← card_filter]; congr 1; ext b; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
            have hR : ∑ b ∈ Cand, (U.filter (fun v => G.Adj b v)).card = ∑ b ∈ Cand, ∑ u ∈ U, if G.Adj b u then 1 else 0 :=
              sum_congr rfl fun b _ => by rw [← card_filter]
            rw [hL, hR, sum_comm]
          rw [hsw]
          calc ∑ b ∈ Cand, (U.filter (fun v => G.Adj b v)).card
              ≤ ∑ _b ∈ Cand, 1 := sum_le_sum fun b hb => by have := hno b hb; omega
            _ = Cand.card := by rw [sum_const, smul_eq_mul, mul_one]
            _ ≤ 5 := hCand_le5
        have hsum_ge6 : 6 ≤ ∑ u ∈ U, (G.neighborFinset u ∩ Cand).card := by
          calc 6 = ∑ _u ∈ U, 2 := by rw [sum_const, hU3, smul_eq_mul]
            _ ≤ ∑ u ∈ U, (G.neighborFinset u ∩ Cand).card := sum_le_sum fun u hu => by
                have huM : u ∈ M0 := (mem_sdiff.mp hu).1
                have hna_u : ¬ G.Adj a u := fun h => (mem_sdiff.mp hu).2 ((G.mem_neighborFinset a u).mpr h)
                have hnw0_u : ¬ G.Adj w0 u := fun h =>
                  (mem_sdiff.mp huM).2 (mem_insert_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset w0 u).mpr h, hM0_sub huM⟩))
                have hsub : G.neighborFinset u ∩ C ⊆ (U.erase u) ∪ (G.neighborFinset u ∩ Cand) := fun y hy => by
                  have hyC := (mem_inter.mp hy).2
                  have huy : G.Adj u y := (G.mem_neighborFinset u y).mp (mem_inter.mp hy).1
                  rcases hpart_C y hyC with rfl | hyN | hyM
                  · exact absurd huy.symm hnw0_u
                  · by_cases hya : y = a
                    · exact absurd (hya ▸ huy).symm hna_u
                    · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp hy).1, mem_union_right _ (mem_erase.mpr ⟨hya, hyN⟩)⟩)
                  · by_cases hya : G.Adj a y
                    · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp hy).1, mem_union_left _ (mem_inter.mpr ⟨(G.mem_neighborFinset a y).mpr hya, hyM⟩)⟩)
                    · exact mem_union_left _ (mem_erase.mpr ⟨huy.ne.symm, mem_sdiff.mpr ⟨hyM, fun h => hya ((G.mem_neighborFinset a y).mp h)⟩⟩)
                have h1 := (card_le_card hsub).trans (card_union_le _ _)
                rw [card_erase_of_mem hu, hU3] at h1
                have h2 := hU_all4 u hu; omega
        omega
      obtain ⟨b, hbC, hbhit⟩ := hhit2
      have hb_adj : G.Adj a b ∨ G.Adj w0 b := by
        rcases mem_union.mp hbC with hbM | hbN
        · exact Or.inl ((G.mem_neighborFinset a b).mp (mem_inter.mp hbM).1)
        · exact Or.inr (hN0_cov_w0 b (mem_erase.mp hbN).2)
      have hD3_conn : IsConnectedSet G ({w0, a, b} : Finset V) := by
        have h1 := isConnectedSet_pair_s5 G (a := w0) (b := a) (hN0_cov_w0 a haN0)
        rcases hb_adj with hab | hwb
        · convert isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self a)) hab.symm using 1
          ext x; simp [or_comm, or_left_comm, or_assoc]
        · convert isConnectedSet_insert_of_adj G h1 (mem_insert_self w0 {a}) hwb.symm using 1
          ext x; simp [or_comm, or_left_comm, or_assoc]
      have hb_memC : b ∈ C := by
        rcases mem_union.mp hbC with hbM | hbN
        · exact hM0_sub (mem_inter.mp hbM).2
        · exact hN0_sub (mem_erase.mp hbN).2
      have hD_card : ({w0, a, b} : Finset V).card ≤ 3 :=
        (card_insert_le _ _).trans (Nat.succ_le_succ (card_le_two))
      exact hclose_D {w0, a, b}
        (insert_subset hw0 (insert_subset (hN0_sub haN0) (singleton_subset_iff.mpr hb_memC)))
        (mem_insert_self _ _) (by omega) hD3_conn
        (fun v hv => Or.inr ⟨w0, mem_insert_self _ _, hN0_cov_w0 v hv⟩)
        (by
          have hsub : (M0 \ {w0, a, b}).filter (fun v => (G.neighborFinset v ∩ C).card ≠ 3 ∧
              ∀ d ∈ ({w0, a, b} : Finset V), ¬ G.Adj d v) ⊆ U.filter (fun v => ¬ G.Adj b v) := fun v hv => by
            have hvM := (mem_sdiff.mp (mem_filter.mp hv).1).1
            have hp := (mem_filter.mp hv).2
            exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvM, fun h => hp.2 a (mem_insert_of_mem (mem_insert_self _ _)) ((G.mem_neighborFinset a v).mp h)⟩,
              hp.2 b (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))⟩
          have hsp := Finset.card_filter_add_card_filter_not (s := U) (p := fun v => G.Adj b v)
          have := card_le_card hsub; omega)
  · push Not at hc_a3
    -- Now `∀ a ∈ N0, (G.neighborFinset a ∩ M0).card ≤ 2`.
    by_cases hc_a2 : ∃ a ∈ N0, (G.neighborFinset a ∩ M0).card = 2
    · obtain ⟨a, haN0, haM2⟩ := hc_a2
      let NaM := G.neighborFinset a ∩ M0
      let U := M0 \ NaM
      have hU4 : U.card = 4 := by
        dsimp only [U, NaM]; rw [card_sdiff_of_subset inter_subset_right, haM2, hM0_card]
      let U4 := U.filter (fun v => (G.neighborFinset v ∩ C).card ≠ 3)
      by_cases hU4_2 : U4.card ≤ 2
      · exact hclose_D {w0, a} (insert_subset hw0 (singleton_subset_iff.mpr (hN0_sub haN0)))
          (mem_insert_self _ _) (by have := card_le_two (a := w0) (b := a); omega)
          (isConnectedSet_pair_s5 G (a := w0) (b := a) (hN0_cov_w0 a haN0))
          (fun v hv => Or.inr ⟨w0, mem_insert_self _ _, hN0_cov_w0 v hv⟩)
          (by
            have hsub : (M0 \ {w0, a}).filter (fun v => (G.neighborFinset v ∩ C).card ≠ 3 ∧ ∀ d ∈ ({w0, a} : Finset V), ¬ G.Adj d v) ⊆ U4 :=
              fun v hv => mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_filter.mp hv).1).1,
                fun h => (mem_filter.mp hv).2.2 a (mem_insert_of_mem (mem_singleton_self _)) ((G.mem_neighborFinset a v).mp (mem_inter.mp h).1)⟩,
                (mem_filter.mp hv).2.1⟩
            have := card_le_card hsub; have := card_le_two (a := w0) (b := a); omega)
      · by_cases hc_b : ∃ b ∈ N0.erase a, (U4.filter (fun v => ¬ G.Adj b v)).card ≤ 2
        · obtain ⟨b, hbN, hbm⟩ := hc_b
          have hD_conn : IsConnectedSet G ({w0, a, b} : Finset V) := by
            have htmp : IsConnectedSet G ({b, w0, a} : Finset V) := isConnectedSet_insert_of_adj G
              (isConnectedSet_pair_s5 G (a := w0) (b := a) (hN0_cov_w0 a haN0))
              (mem_insert_self _ _) (hN0_cov_w0 b (mem_erase.mp hbN).2).symm
            have hset : ({b, w0, a} : Finset V) = {w0, a, b} := by ext x; simp [or_left_comm, or_comm]
            rwa [← hset]
          have hDc : ({w0, a, b} : Finset V).card ≤ 4 := by
            have hle3 : ({w0, a, b} : Finset V).card ≤ 3 := (card_insert_le _ _).trans (Nat.succ_le_succ (card_le_two))
            omega
          exact hclose_D {w0, a, b}
            (insert_subset hw0 (insert_subset (hN0_sub haN0) (singleton_subset_iff.mpr (hN0_sub (mem_erase.mp hbN).2))))
            (mem_insert_self _ _) hDc hD_conn (fun v hv => Or.inr ⟨w0, mem_insert_self _ _, hN0_cov_w0 v hv⟩)
            (by
              have hsub : (M0 \ {w0, a, b}).filter (fun v => (G.neighborFinset v ∩ C).card ≠ 3 ∧
                  ∀ d ∈ ({w0, a, b} : Finset V), ¬ G.Adj d v) ⊆ U4.filter (fun v => ¬ G.Adj b v) := fun v hv =>
                mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_filter.mp hv).1).1,
                  fun h => (mem_filter.mp hv).2.2 a (mem_insert_of_mem (mem_insert_self _ _)) ((G.mem_neighborFinset a v).mp (mem_inter.mp h).1)⟩,
                  (mem_filter.mp hv).2.1⟩, (mem_filter.mp hv).2.2 b (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))⟩
              have hc3 : ({w0, a, b} : Finset V).card ≤ 3 := (card_insert_le _ _).trans (Nat.succ_le_succ (card_le_two))
              have := card_le_card hsub; omega)
        · push Not at hc_b
          by_cases hc_c1 : ∃ c ∈ NaM, (U4.filter (fun v => ¬ G.Adj c v)).card ≤ 1
          · obtain ⟨c, hcN, hcm⟩ := hc_c1
            have hD_conn : IsConnectedSet G ({w0, a, c} : Finset V) := by
              have htmp : IsConnectedSet G ({c, w0, a} : Finset V) := isConnectedSet_insert_of_adj G
                (isConnectedSet_pair_s5 G (a := w0) (b := a) (hN0_cov_w0 a haN0))
                (mem_insert_of_mem (mem_singleton_self a)) ((G.mem_neighborFinset a c).mp (mem_inter.mp hcN).1).symm
              have hset : ({c, w0, a} : Finset V) = {w0, a, c} := by ext x; simp [or_left_comm, or_comm]
              rwa [← hset]
            have hDc : ({w0, a, c} : Finset V).card ≤ 4 := by
              have hle3 : ({w0, a, c} : Finset V).card ≤ 3 := (card_insert_le _ _).trans (Nat.succ_le_succ (card_le_two))
              omega
            exact hclose_D {w0, a, c}
              (insert_subset hw0 (insert_subset (hN0_sub haN0) (singleton_subset_iff.mpr (hM0_sub (mem_inter.mp hcN).2))))
              (mem_insert_self _ _) hDc hD_conn (fun v hv => Or.inr ⟨w0, mem_insert_self _ _, hN0_cov_w0 v hv⟩)
              (by
                have hsub : (M0 \ {w0, a, c}).filter (fun v => (G.neighborFinset v ∩ C).card ≠ 3 ∧
                    ∀ d ∈ ({w0, a, c} : Finset V), ¬ G.Adj d v) ⊆ U4.filter (fun v => ¬ G.Adj c v) := fun v hv =>
                  mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_filter.mp hv).1).1,
                    fun h => (mem_filter.mp hv).2.2 a (mem_insert_of_mem (mem_insert_self _ _)) ((G.mem_neighborFinset a v).mp (mem_inter.mp h).1)⟩,
                    (mem_filter.mp hv).2.1⟩, (mem_filter.mp hv).2.2 c (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))⟩
                have := card_le_card hsub; omega)
          · push Not at hc_c1
            -- Subcase: some `c ∈ NaM` misses exactly 2 of `U4`!
            by_cases hc_c2 : ∃ c ∈ NaM, (U4.filter (fun v => ¬ G.Adj c v)).card = 2
            · obtain ⟨c, hcN, hc2⟩ := hc_c2
              let Y := U4.filter (fun v => ¬ G.Adj c v)
              let W := U4.filter (fun v => G.Adj c v)
              have hY2 : Y.card = 2 := hc2
              have hW_ge1 : 1 ≤ W.card := by
                have hcf := Finset.card_filter_add_card_filter_not (s := U4) (p := fun v => G.Adj c v)
                have hWY : W.card + Y.card = U4.card := by simpa [W, Y] using hcf
                have hU4ge3 : 3 ≤ U4.card := by omega
                omega
              -- If some `y_w ∈ W ∪ NaM.erase c` hits both of `Y` (or hits ≥ 1 of `Y` when `W` has `y_w`):
              -- Actually let's check if ANY `c' ∈ NaM.erase c` hits both of `Y`, OR some `w ∈ W` hits ≥ 1 of `Y`!
              --Wait: if `w ∈ W` hits BOTH of `Y`, `{w0, a, c, w}` leaves 0! What if `w ∈ W` hits 1 of `Y` AND `U4.card = 3` (`W = {w}`)? Then `{w0, a, c, w}` leaves 1 (`4 + 1 = 5`)!!
              --And if `U4.card = 4` (`W = {w1, w2}`): if `w1` hits BOTH of `Y`, `{w0, a, c, w1}` leaves `w2`? No, `c` ALREADY covers `w2`!! So `{w0, a, c, w1}` leaves `0`!!
              --AND if `w1` hits `≥ 1` of `Y` (`{w0, a, c, w1}` leaves `≤ 1` of `Y` (`4 + 1 = 5`)!!)!!
              --WAIT A SECOND!! ANY `w ∈ W` HITTING `≥ 1` OF `Y` GIVES `{w0, a, c, w}` (`4` verts, `|Uncov| ≤ 1`, `4 + 1 = 5`)!!
              --AND ANY `c' ∈ NaM.erase c` HITTING `≥ 1` OF `Y` GIVES `{w0, a, c, c'}` (`4` verts, `|Uncov| ≤ 1`, `4 + 1 = 5`)!!
              by_cases hex_step : ∃ d ∈ W ∪ NaM.erase c, ∃ y ∈ Y, G.Adj d y
              · obtain ⟨d, hd, y, hyY, hdy⟩ := hex_step
                have hdC : d ∈ C := by
                  rcases mem_union.mp hd with hdW | hdc'
                  · exact hM0_sub (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hdW).1).1).1
                  · exact hM0_sub (mem_inter.mp (mem_erase.mp hdc').2).2
                have hc_d : G.Adj c d ∨ G.Adj a d := by
                  rcases mem_union.mp hd with hdW | hdc'
                  · exact Or.inl (mem_filter.mp hdW).2
                  · exact Or.inr ((G.mem_neighborFinset a d).mp (mem_inter.mp (mem_erase.mp hdc').2).1)
                have hD3_conn : IsConnectedSet G ({w0, a, c} : Finset V) := by
                  have htmp : IsConnectedSet G ({c, w0, a} : Finset V) := isConnectedSet_insert_of_adj G
                    (isConnectedSet_pair_s5 G (a := w0) (b := a) (hN0_cov_w0 a haN0))
                    (mem_insert_of_mem (mem_singleton_self a)) ((G.mem_neighborFinset a c).mp (mem_inter.mp hcN).1).symm
                  have hset : ({c, w0, a} : Finset V) = {w0, a, c} := by ext x; simp [or_left_comm, or_comm]
                  rwa [← hset]
                have hD4_conn : IsConnectedSet G ({w0, a, c, d} : Finset V) := by
                  have h1 : IsConnectedSet G ({d, w0, a, c} : Finset V) := by
                    rcases hc_d with hcd | had
                    · exact isConnectedSet_insert_of_adj G hD3_conn (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self c))) hcd.symm
                    · exact isConnectedSet_insert_of_adj G hD3_conn (mem_insert_of_mem (mem_insert_self a {c})) had.symm
                  have hset : ({d, w0, a, c} : Finset V) = {w0, a, c, d} := by ext x; simp [or_left_comm, or_comm]
                  rwa [← hset]
                have hDc : ({w0, a, c, d} : Finset V).card ≤ 4 :=
                  (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ (card_le_two))))
                exact hclose_D {w0, a, c, d}
                  (insert_subset hw0 (insert_subset (hN0_sub haN0) (insert_subset (hM0_sub (mem_inter.mp hcN).2) (singleton_subset_iff.mpr hdC))))
                  (mem_insert_self _ _) hDc hD4_conn (fun v hv => Or.inr ⟨w0, mem_insert_self _ _, hN0_cov_w0 v hv⟩)
                  (by
                    have hsub : (M0 \ {w0, a, c, d}).filter (fun v => (G.neighborFinset v ∩ C).card ≠ 3 ∧
                        ∀ t ∈ ({w0, a, c, d} : Finset V), ¬ G.Adj t v) ⊆ Y.erase y := fun v hv => by
                      have hp := (mem_filter.mp hv).2
                      have hvY : v ∈ Y := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_filter.mp hv).1).1,
                        fun h => hp.2 a (mem_insert_of_mem (mem_insert_self _ _)) ((G.mem_neighborFinset a v).mp (mem_inter.mp h).1)⟩, hp.1⟩,
                        hp.2 c (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))⟩
                      exact mem_erase.mpr ⟨fun h => hp.2 d (by simp) (h ▸ hdy), hvY⟩
                    have := card_le_card hsub; rw [card_erase_of_mem hyY, hY2] at this; omega)
              · push Not at hex_step
                -- Every `y ∈ Y` (`2` vertices, both `4 ≤ deg_C`) has NO edges to `a`, `c`, `W`, or `NaM.erase c`!
                -- So `N(y) ∩ C ⊆ (Y.erase y) ∪ (U \ U4) ∪ (N0.erase a)`!
                -- Note `(Y.erase y).card = 1`, `(U \ U4).card ≤ 1` (since `3 ≤ U4.card ≤ 4`).
                -- Thus `(N(y) ∩ N0.erase a).card ≥ 2` for BOTH `y ∈ Y` (each `y` hits BOTH vertices of `N0.erase a`),
                -- forcing `∃ b ∈ N0.erase a` hitting BOTH of `Y` (so `U4 \ N(b)` has `≤ 2`, contradicting `hc_b`)!
                exfalso
                obtain ⟨y1, hy1, y2, hy2, hy12⟩ := one_lt_card.mp (by omega : 1 < Y.card)
                have hy_to_N0 : ∀ y ∈ Y, 2 ≤ (G.neighborFinset y ∩ (N0.erase a)).card := fun y hy => by
                  have hyU4 : y ∈ U4 := (mem_filter.mp hy).1
                  have hyU : y ∈ U := (mem_filter.mp hyU4).1
                  have hyM : y ∈ M0 := (mem_sdiff.mp hyU).1
                  have hy_deg4 : 4 ≤ (G.neighborFinset y ∩ C).card := by
                    have := hdegC y (hM0_sub hyM); have := (mem_filter.mp hyU4).2; omega
                  have hsub : G.neighborFinset y ∩ C ⊆ (Y.erase y) ∪ (U \ U4) ∪ (G.neighborFinset y ∩ (N0.erase a)) := fun t ht => by
                    have htC := (mem_inter.mp ht).2
                    have hyt := (G.mem_neighborFinset y t).mp (mem_inter.mp ht).1
                    rcases hpart_C t htC with rfl | htN | htM
                    · exact absurd hyt.symm (fun h => (mem_sdiff.mp hyM).2 (mem_insert_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset t y).mpr h, hM0_sub hyM⟩)))
                    · by_cases hta : t = a
                      · exact absurd (hta ▸ hyt).symm (fun h => (mem_sdiff.mp hyU).2 (mem_inter.mpr ⟨(G.mem_neighborFinset a y).mpr h, hyM⟩))
                      · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, mem_erase.mpr ⟨hta, htN⟩⟩)
                    · by_cases htNa : t ∈ NaM
                      · by_cases htc : t = c
                        · exact absurd (htc ▸ hyt).symm (mem_filter.mp hy).2
                        · exact absurd hyt.symm (hex_step t (mem_union_right _ (mem_erase.mpr ⟨htc, htNa⟩)) y hy)
                      · have htU : t ∈ U := mem_sdiff.mpr ⟨htM, htNa⟩
                        by_cases htU4 : t ∈ U4
                        · by_cases htc : G.Adj c t
                          · exact absurd hyt.symm (hex_step t (mem_union_left _ (mem_filter.mpr ⟨htU4, htc⟩)) y hy)
                          · exact mem_union_left _ (mem_union_left _ (mem_erase.mpr ⟨hyt.ne.symm, mem_filter.mpr ⟨htU4, htc⟩⟩))
                        · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨htU, htU4⟩))
                  have h1 := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
                  have hUdiff : (U \ U4).card ≤ 1 := by
                    have hsd := card_sdiff_of_subset (show U4 ⊆ U from filter_subset (fun v => (G.neighborFinset v ∩ C).card ≠ 3) U)
                    rw [hU4] at hsd
                    have hU4ge3 : 3 ≤ U4.card := by omega
                    omega
                  rw [card_erase_of_mem hy, hY2] at h1; omega
                have hb_sub : N0.erase a ⊆ G.neighborFinset y1 ∩ (N0.erase a) := fun b hb => by
                  by_contra hnb
                  have h1 := card_le_card (show G.neighborFinset y1 ∩ (N0.erase a) ⊆ (N0.erase a).erase b from
                    fun t ht => mem_erase.mpr ⟨fun h => hnb (h ▸ ht), (mem_inter.mp ht).2⟩)
                  rw [card_erase_of_mem hb, card_erase_of_mem haN0, hN0_card] at h1
                  have := hy_to_N0 y1 hy1; omega
                have hb2_sub : N0.erase a ⊆ G.neighborFinset y2 ∩ (N0.erase a) := fun b hb => by
                  by_contra hnb
                  have h1 := card_le_card (show G.neighborFinset y2 ∩ (N0.erase a) ⊆ (N0.erase a).erase b from
                    fun t ht => mem_erase.mpr ⟨fun h => hnb (h ▸ ht), (mem_inter.mp ht).2⟩)
                  rw [card_erase_of_mem hb, card_erase_of_mem haN0, hN0_card] at h1
                  have := hy_to_N0 y2 hy2; omega
                obtain ⟨b0, hb0⟩ := card_pos.mp (by rw [card_erase_of_mem haN0, hN0_card]; omega : 0 < (N0.erase a).card)
                have hb0_1 : G.Adj b0 y1 := ((G.mem_neighborFinset y1 b0).mp (mem_inter.mp (hb_sub hb0)).1).symm
                have hb0_2 : G.Adj b0 y2 := ((G.mem_neighborFinset y2 b0).mp (mem_inter.mp (hb2_sub hb0)).1).symm
                have hmiss_b0 : (U4.filter (fun v => ¬ G.Adj b0 v)).card ≤ 2 := by
                  have hsub : U4.filter (fun v => ¬ G.Adj b0 v) ⊆ (U4.erase y1).erase y2 := fun v hv =>
                    mem_erase.mpr ⟨fun h => (mem_filter.mp hv).2 (h ▸ hb0_2),
                      mem_erase.mpr ⟨fun h => (mem_filter.mp hv).2 (h ▸ hb0_1), (mem_filter.mp hv).1⟩⟩
                  have hy1U4 : y1 ∈ U4 := (mem_filter.mp hy1).1
                  have hy2U4 : y2 ∈ U4 := (mem_filter.mp hy2).1
                  have h1 := card_le_card hsub
                  rw [card_erase_of_mem (mem_erase.mpr ⟨hy12.symm, hy2U4⟩), card_erase_of_mem hy1U4] at h1
                  have : U4.card ≤ 4 := by
                    have hle : U4.card ≤ U.card := by simpa [U4] using (card_le_card (filter_subset (fun v => (G.neighborFinset v ∩ C).card ≠ 3) U))
                    rw [hU4] at hle; omega
                  omega
                have hcb : 2 < (U4.filter (fun v => ¬ G.Adj b0 v)).card := hc_b b0 hb0
                omega
            · push Not at hc_c2
              -- Every `c ∈ NaM` misses `≥ 3` of `U4` (so hits `≤ 1` of `U4`, and every `b ∈ N0.erase a` hits `≤ 1` of `U4`!).
              --Wait: `hc_b` says `3 ≤ (U4.filter (¬ Adj b)).card`, so `b` hits `≤ U4.card - 3 ≤ 1` of `U4`!
              --`hc_c1, hc_c2` say `3 ≤ (U4.filter (¬ Adj c)).card`, so `c` hits `≤ U4.card - 3 ≤ 1` of `U4`!
              --Let `Cand2 := (N0.erase a) ∪ NaM` (`Cand2.card ≤ 4`). Total edges from `U4` (`3 ≤ U4.card ≤ 4`) to `Cand2` is `≤ 4`!
              let Cand2 := (N0.erase a) ∪ NaM
              have hCand2_hit : ∀ d ∈ Cand2, (U4.filter (fun v => G.Adj d v)).card ≤ U4.card - 3 := fun d hd => by
                have hsp := Finset.card_filter_add_card_filter_not (s := U4) (p := fun v => G.Adj d v)
                rcases mem_union.mp hd with hb | hc
                · have := hc_b d hb; omega
                · have h1 := hc_c1 d hc; have h2 := hc_c2 d hc; omega
              have hsum_le : ∑ u ∈ U4, (G.neighborFinset u ∩ Cand2).card ≤ Cand2.card * (U4.card - 3) := by
                have hsw : ∑ u ∈ U4, (G.neighborFinset u ∩ Cand2).card = ∑ d ∈ Cand2, (U4.filter (fun v => G.Adj d v)).card := by
                  have hL : ∑ u ∈ U4, (G.neighborFinset u ∩ Cand2).card = ∑ u ∈ U4, ∑ d ∈ Cand2, if G.Adj d u then 1 else 0 :=
                    sum_congr rfl fun u _ => by rw [← card_filter]; congr 1; ext d; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
                  have hR : ∑ d ∈ Cand2, (U4.filter (fun v => G.Adj d v)).card = ∑ d ∈ Cand2, ∑ u ∈ U4, if G.Adj d u then 1 else 0 :=
                    sum_congr rfl fun d _ => by rw [← card_filter]
                  rw [hL, hR, sum_comm]
                rw [hsw]
                calc _ ≤ ∑ _d ∈ Cand2, (U4.card - 3) := sum_le_sum hCand2_hit
                  _ = Cand2.card * (U4.card - 3) := by rw [sum_const, smul_eq_mul]
              have hCand2_le4 : Cand2.card ≤ 4 := (card_union_le _ _).trans (by
                rw [card_erase_of_mem haN0]; dsimp only [NaM]; omega)
              by_cases hU4_3 : U4.card = 3
              · exfalso
                obtain ⟨u0, hu0⟩ := card_pos.mp (by omega : 0 < U4.card)
                have h0_deg : (G.neighborFinset u0 ∩ Cand2).card = 0 := by
                  have := single_le_sum (fun x _ => Nat.zero_le (G.neighborFinset x ∩ Cand2).card) hu0
                  rw [hU4_3, Nat.sub_self, mul_zero] at hsum_le; omega
                have hu0U := (mem_filter.mp hu0).1
                have hu0M := (mem_sdiff.mp hu0U).1
                have hu0_4 : 4 ≤ (G.neighborFinset u0 ∩ C).card := by
                  have := hdegC u0 (hM0_sub hu0M); have := (mem_filter.mp hu0).2; omega
                have hsub : G.neighborFinset u0 ∩ C ⊆ (U4.erase u0) ∪ (U \ U4) ∪ (G.neighborFinset u0 ∩ Cand2) := fun t ht => by
                  have htC := (mem_inter.mp ht).2; have hut := (G.mem_neighborFinset u0 t).mp (mem_inter.mp ht).1
                  rcases hpart_C t htC with rfl | htN | htM
                  · exact absurd hut.symm (fun h => (mem_sdiff.mp hu0M).2 (mem_insert_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset t u0).mpr h, hM0_sub hu0M⟩)))
                  · by_cases hta : t = a
                    · exact absurd (hta ▸ hut).symm (fun h => (mem_sdiff.mp hu0U).2 (mem_inter.mpr ⟨(G.mem_neighborFinset a u0).mpr h, hu0M⟩))
                    · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, mem_union_left _ (mem_erase.mpr ⟨hta, htN⟩)⟩)
                  · by_cases htNa : t ∈ NaM
                    · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, mem_union_right _ htNa⟩)
                    · by_cases htU4 : t ∈ U4
                      · exact mem_union_left _ (mem_union_left _ (mem_erase.mpr ⟨hut.ne.symm, htU4⟩))
                      · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨htM, htNa⟩, htU4⟩))
                have h1 := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
                have hUd : (U \ U4).card = 1 := by
                  have hsd := card_sdiff_of_subset (show U4 ⊆ U from filter_subset (fun v => (G.neighborFinset v ∩ C).card ≠ 3) U)
                  rw [hU4, hU4_3] at hsd; omega
                rw [card_erase_of_mem hu0, hU4_3, hUd, h0_deg] at h1; omega
              · have hU4_4 : U4.card = 4 := by
                  have hle : U4.card ≤ U.card := by simpa [U4] using (card_le_card (filter_subset (fun v => (G.neighborFinset v ∩ C).card ≠ 3) U))
                  omega
                have hU4_eq : U4 = U := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
                -- Now `U4 = U` (`4` verts, all `4 ≤ deg_C`), and `∑ u ∈ U, deg_{Cand2}(u) ≤ 4`!
                -- Since each `u ∈ U` has `≤ 3` neighbors in `U`, `1 ≤ deg_{Cand2}(u)` for all `u ∈ U`,
                -- forcing `deg_{Cand2}(u) = 1` AND `deg_U(u) = 3` (all `U` adjacent!) AND `|N(d) ∩ U| = 1` for all `d ∈ Cand2`!
                -- Pick `c ∈ NaM`, let `u0` be `c`'s neighbor in `U`; then `{w0, a, c, u0}` dominates ALL of `C` (`4 + 0 = 4 ≤ 5`)!
                have hU_ge1 : ∀ u ∈ U, 1 ≤ (G.neighborFinset u ∩ Cand2).card := fun u hu => by
                  have huM := (mem_sdiff.mp hu).1
                  have hu4 : 4 ≤ (G.neighborFinset u ∩ C).card := by
                    have := hdegC u (hM0_sub huM); have := (mem_filter.mp (hU4_eq ▸ hu)).2; omega
                  have hsub : G.neighborFinset u ∩ C ⊆ (U.erase u) ∪ (G.neighborFinset u ∩ Cand2) := fun t ht => by
                    have htC := (mem_inter.mp ht).2; have hut := (G.mem_neighborFinset u t).mp (mem_inter.mp ht).1
                    rcases hpart_C t htC with rfl | htN | htM
                    · exact absurd hut.symm (fun h => (mem_sdiff.mp huM).2 (mem_insert_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset t u).mpr h, hM0_sub huM⟩)))
                    · by_cases hta : t = a
                      · exact absurd (hta ▸ hut).symm (fun h => (mem_sdiff.mp hu).2 (mem_inter.mpr ⟨(G.mem_neighborFinset a u).mpr h, huM⟩))
                      · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, mem_union_left _ (mem_erase.mpr ⟨hta, htN⟩)⟩)
                    · by_cases htNa : t ∈ NaM
                      · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, mem_union_right _ htNa⟩)
                      · exact mem_union_left _ (mem_erase.mpr ⟨hut.ne.symm, mem_sdiff.mpr ⟨htM, htNa⟩⟩)
                  have h1 := (card_le_card hsub).trans (card_union_le _ _)
                  rw [card_erase_of_mem hu, hU4] at h1; omega
                -- If ANY `u0 ∈ U` hits `d0 ∈ Cand2` AND `u0` hits ALL 3 others of `U` (Wait: `∑ u ∈ U, deg_{Cand2}(u) ≤ 4` and `∀ u, 1 ≤ deg_{Cand2}(u)` ⇒ `∀ u, deg_{Cand2}(u) = 1` AND `deg_U(u) = 3`!):
                have hsum_eq4 : ∑ u ∈ U, (G.neighborFinset u ∩ Cand2).card = 4 := by
                  have hlo : 4 ≤ ∑ u ∈ U, (G.neighborFinset u ∩ Cand2).card := by
                    calc 4 = ∑ _u ∈ U, 1 := by rw [sum_const, hU4, smul_eq_mul, mul_one]
                      _ ≤ _ := sum_le_sum hU_ge1
                  have hhi : ∑ u ∈ U, (G.neighborFinset u ∩ Cand2).card ≤ 4 := by
                    rw [hU4_4] at hsum_le; rw [hU4_eq] at hsum_le; omega
                  omega
                --Wait: then `Cand2.card = 4` (`hsum_le` gives `4 ≤ Cand2.card * 1`) and `∀ d ∈ Cand2, (U.filter (G.Adj d)).card = 1`!
                --Wait: wait, we didn't even need `exfalso`! When `u0 ∈ U` hits `c ∈ NaM`, `{w0, a, c, u0}` dominates `C`, contradicting `hc_c1`?
                -- No, we just need `∃ c ∈ NaM, ∃ u0 ∈ U, G.Adj c u0` AND `∀ u ∈ U.erase u0, G.Adj u0 u`!
                have hCand2_4 : Cand2.card = 4 := by rw [hU4_4, hU4_eq] at hsum_le; omega
                have hU_eq1 : ∀ u ∈ U, (G.neighborFinset u ∩ Cand2).card = 1 := fun u hu => by
                  by_contra hne1
                  have hge2 : 2 ≤ (G.neighborFinset u ∩ Cand2).card := by have := hU_ge1 u hu; omega
                  have hsp := add_sum_erase U (fun x => (G.neighborFinset x ∩ Cand2).card) hu
                  have hrest_ge3 : 3 ≤ ∑ x ∈ U.erase u, (G.neighborFinset x ∩ Cand2).card := by
                    calc 3 = ∑ _x ∈ U.erase u, 1 := by rw [sum_const, card_erase_of_mem hu, hU4, smul_eq_mul, mul_one]
                      _ ≤ _ := sum_le_sum fun x hx => hU_ge1 x (mem_of_mem_erase hx)
                  omega
                have hU_clique : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → G.Adj u v := fun u hu v hv huv => by
                  by_contra hna
                  have huM := (mem_sdiff.mp hu).1
                  have hu4 : 4 ≤ (G.neighborFinset u ∩ C).card := by
                    have := hdegC u (hM0_sub huM); have := (mem_filter.mp (hU4_eq ▸ hu)).2; omega
                  have hsub : G.neighborFinset u ∩ C ⊆ ((U.erase u).erase v) ∪ (G.neighborFinset u ∩ Cand2) := fun t ht => by
                    have htC := (mem_inter.mp ht).2; have hut := (G.mem_neighborFinset u t).mp (mem_inter.mp ht).1
                    rcases hpart_C t htC with rfl | htN | htM
                    · exact absurd hut.symm (fun h => (mem_sdiff.mp huM).2 (mem_insert_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset t u).mpr h, hM0_sub huM⟩)))
                    · by_cases hta : t = a
                      · exact absurd (hta ▸ hut).symm (fun h => (mem_sdiff.mp hu).2 (mem_inter.mpr ⟨(G.mem_neighborFinset a u).mpr h, huM⟩))
                      · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, mem_union_left _ (mem_erase.mpr ⟨hta, htN⟩)⟩)
                    · by_cases htNa : t ∈ NaM
                      · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, mem_union_right _ htNa⟩)
                      · exact mem_union_left _ (mem_erase.mpr ⟨fun h => hna (h ▸ hut), mem_erase.mpr ⟨hut.ne.symm, mem_sdiff.mpr ⟨htM, htNa⟩⟩⟩)
                  have h1 := (card_le_card hsub).trans (card_union_le _ _)
                  rw [card_erase_of_mem (mem_erase.mpr ⟨huv.symm, hv⟩), card_erase_of_mem hu, hU4, hU_eq1 u hu] at h1; omega
                have hc_hit1 : ∀ d ∈ Cand2, (U.filter (fun v => G.Adj d v)).card = 1 := fun d hd => by
                  by_contra hne1
                  have hle0 : (U.filter (fun v => G.Adj d v)).card = 0 := by
                    have := hCand2_hit d hd; rw [hU4_4, hU4_eq] at this; omega
                  have hsw : ∑ u ∈ U, (G.neighborFinset u ∩ Cand2).card = ∑ e ∈ Cand2, (U.filter (fun v => G.Adj e v)).card := by
                    have hL : ∑ u ∈ U, (G.neighborFinset u ∩ Cand2).card = ∑ u ∈ U, ∑ e ∈ Cand2, if G.Adj e u then 1 else 0 :=
                      sum_congr rfl fun u _ => by rw [← card_filter]; congr 1; ext e; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
                    have hR : ∑ e ∈ Cand2, (U.filter (fun v => G.Adj e v)).card = ∑ e ∈ Cand2, ∑ u ∈ U, if G.Adj e u then 1 else 0 :=
                      sum_congr rfl fun e _ => by rw [← card_filter]
                    rw [hL, hR, sum_comm]
                  have hsp := add_sum_erase Cand2 (fun e => (U.filter (fun v => G.Adj e v)).card) hd
                  have hrest_le3 : ∑ e ∈ Cand2.erase d, (U.filter (fun v => G.Adj e v)).card ≤ 3 := by
                    calc _ ≤ ∑ _e ∈ Cand2.erase d, 1 := sum_le_sum fun e he => by
                          have := hCand2_hit e (mem_of_mem_erase he); rw [hU4_4, hU4_eq] at this; omega
                      _ = (Cand2.erase d).card := by rw [sum_const, smul_eq_mul, mul_one]
                      _ = 3 := by rw [card_erase_of_mem hd, hCand2_4]
                  omega
                obtain ⟨c, hcN⟩ := card_pos.mp (by dsimp only [NaM]; omega : 0 < NaM.card)
                obtain ⟨u0, hu0⟩ := card_pos.mp (by rw [hc_hit1 c (mem_union_right _ hcN)]; omega : 0 < (U.filter (fun v => G.Adj c v)).card)
                have hu0U := (mem_filter.mp hu0).1
                have hcu0 := (mem_filter.mp hu0).2
                have hD3_conn : IsConnectedSet G ({w0, a, c} : Finset V) := by
                  have htmp : IsConnectedSet G ({c, w0, a} : Finset V) := isConnectedSet_insert_of_adj G
                    (isConnectedSet_pair_s5 G (a := w0) (b := a) (hN0_cov_w0 a haN0))
                    (mem_insert_of_mem (mem_singleton_self a)) ((G.mem_neighborFinset a c).mp (mem_inter.mp hcN).1).symm
                  have hset : ({c, w0, a} : Finset V) = {w0, a, c} := by ext x; simp [or_left_comm, or_comm]
                  rwa [← hset]
                have hD4_conn : IsConnectedSet G ({w0, a, c, u0} : Finset V) := by
                  have h1 : IsConnectedSet G ({u0, w0, a, c} : Finset V) := isConnectedSet_insert_of_adj G hD3_conn
                    (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self c))) hcu0.symm
                  have hset : ({u0, w0, a, c} : Finset V) = {w0, a, c, u0} := by ext x; simp [or_left_comm, or_comm]
                  rwa [← hset]
                have hDc : ({w0, a, c, u0} : Finset V).card ≤ 4 :=
                  (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ (card_le_two))))
                exact hclose_D {w0, a, c, u0}
                  (insert_subset hw0 (insert_subset (hN0_sub haN0) (insert_subset (hM0_sub (mem_inter.mp hcN).2)
                    (singleton_subset_iff.mpr (hM0_sub (mem_sdiff.mp hu0U).1)))))
                  (mem_insert_self _ _) hDc hD4_conn (fun v hv => Or.inr ⟨w0, mem_insert_self _ _, hN0_cov_w0 v hv⟩)
                  (by
                    have heq0 : (M0 \ {w0, a, c, u0}).filter (fun v => (G.neighborFinset v ∩ C).card ≠ 3 ∧
                        ∀ t ∈ ({w0, a, c, u0} : Finset V), ¬ G.Adj t v) = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
                      have hvM := (mem_sdiff.mp (mem_filter.mp hv).1).1
                      have hvnD := (mem_sdiff.mp (mem_filter.mp hv).1).2
                      have hno := (mem_filter.mp hv).2.2
                      by_cases hvNa : v ∈ NaM
                      · exact hno a (mem_insert_of_mem (mem_insert_self _ _)) ((G.mem_neighborFinset a v).mp (mem_inter.mp hvNa).1)
                      · have hvU : v ∈ U := mem_sdiff.mpr ⟨hvM, hvNa⟩
                        have hvne : u0 ≠ v := fun h => hvnD (by simp [h])
                        exact hno u0 (by simp) (hU_clique u0 hu0U v hvU hvne)
                    rw [heq0, card_empty]; omega)
    · push Not at hc_a2
      have haM_le1 : ∀ a ∈ N0, (G.neighborFinset a ∩ M0).card ≤ 1 := fun a ha => by
        have h1 := hc_a3 a ha; have h2 := hc_a2 a ha; omega
      have hex_walk : ∀ (T : Finset V) (u v : (C : Set V)), (G.induce (C : Set V)).Walk u v →
          u.1 ∉ T → v.1 ∈ T → ∃ x y : (C : Set V), x.1 ∉ T ∧ y.1 ∈ T ∧ G.Adj x.1 y.1 := by
        intro T u v p hu hv
        induction p with
        | nil => exact absurd hv hu
        | @cons a b c hab rest ih =>
          by_cases hbT : b.1 ∈ T
          · exact ⟨a, b, hu, hbT, hab⟩
          · exact ih hbT hv
      have hex_edge : ∃ a ∈ N0, ∃ m1 ∈ M0, G.Adj a m1 := by
        obtain ⟨m_any, hm_any⟩ := card_pos.mp (by omega : 0 < M0.card)
        obtain ⟨p⟩ := hCconn ⟨w0, hw0⟩ ⟨m_any, hM0_sub hm_any⟩
        have hw0_nM : w0 ∉ M0 := (mem_sdiff.mp hm_any).2 |> fun _ => by simp [M0]
        obtain ⟨x, y, hxM, hyM, hxy⟩ := hex_walk M0 ⟨w0, hw0⟩ ⟨m_any, hM0_sub hm_any⟩ p hw0_nM hm_any
        rcases hpart_C x.1 x.2 with hxw | hxN | hxM'
        · exfalso; rw [hxw] at hxy
          exact (mem_sdiff.mp hyM).2 (mem_insert_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset w0 y.1).mpr hxy, hM0_sub hyM⟩))
        · exact ⟨x.1, hxN, y.1, hyM, hxy⟩
        · exact absurd hxM' hxM
      obtain ⟨a, haN0, m1, hm1M, ham1⟩ := hex_edge
      have haM_eq1 : G.neighborFinset a ∩ M0 = {m1} := by
        refine (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨(G.mem_neighborFinset a m1).mpr ham1, hm1M⟩))
          (by rw [card_singleton]; exact haM_le1 a haN0)).symm
      let M1 := M0.erase m1
      have hM1_5 : M1.card = 5 := by dsimp only [M1]; rw [card_erase_of_mem hm1M, hM0_card]
      let Y := G.neighborFinset m1 ∩ M1
      let Z := M1 \ Y
      by_cases hY0 : Y.card = 0
      · exfalso
        have hm1_deg : (G.neighborFinset m1 ∩ N0).card = 3 := by
          have hsub : G.neighborFinset m1 ∩ C ⊆ G.neighborFinset m1 ∩ N0 := fun t ht => by
            have htC := (mem_inter.mp ht).2; have hmt := (G.mem_neighborFinset m1 t).mp (mem_inter.mp ht).1
            rcases hpart_C t htC with rfl | htN | htM
            · exact absurd hmt.symm (fun h => (mem_sdiff.mp hm1M).2 (mem_insert_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset t m1).mpr h, hM0_sub hm1M⟩)))
            · exact mem_inter.mpr ⟨(mem_inter.mp ht).1, htN⟩
            · have htm1 : t ≠ m1 := hmt.ne.symm
              have : t ∈ Y := mem_inter.mpr ⟨(mem_inter.mp ht).1, mem_erase.mpr ⟨htm1, htM⟩⟩
              rw [card_eq_zero.mp hY0] at this; exact absurd this (notMem_empty _)
          have h1 := card_le_card hsub; have := hdegC m1 (hM0_sub hm1M)
          have h2 := card_le_card (inter_subset_right : G.neighborFinset m1 ∩ N0 ⊆ N0)
          omega
        have hN0_to_m1 : ∀ x ∈ N0, G.Adj x m1 := fun x hx => by
          have heq : G.neighborFinset m1 ∩ N0 = N0 := eq_of_subset_of_card_le inter_subset_right (by omega)
          have := heq ▸ hx; exact ((G.mem_neighborFinset m1 x).mp (mem_inter.mp this).1).symm
        obtain ⟨m2, hm2⟩ := card_pos.mp (by omega : 0 < M1.card)
        obtain ⟨p⟩ := hCconn ⟨w0, hw0⟩ ⟨m2, hM0_sub (erase_subset _ _ hm2)⟩
        have hw0_nM1 : w0 ∉ M1 := fun h => (mem_sdiff.mp (erase_subset _ _ h)).2 (mem_insert_self _ _)
        obtain ⟨x, y, hxM1, hyM1, hxy⟩ := hex_walk M1 ⟨w0, hw0⟩ ⟨m2, hM0_sub (erase_subset _ _ hm2)⟩ p hw0_nM1 hm2
        rcases hpart_C x.1 x.2 with hxw | hxN | hxM
        · exfalso; rw [hxw] at hxy
          exact (mem_sdiff.mp (erase_subset _ _ hyM1)).2 (mem_insert_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset w0 y.1).mpr hxy, hM0_sub (erase_subset _ _ hyM1)⟩))
        · exfalso
          have hxm1 : G.Adj x.1 m1 := hN0_to_m1 x.1 hxN
          have heq1 : G.neighborFinset x.1 ∩ M0 = {m1} :=
            (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨(G.mem_neighborFinset x.1 m1).mpr hxm1, hm1M⟩))
              (by rw [card_singleton]; exact haM_le1 x.1 hxN)).symm
          have hyM0 : y.1 ∈ G.neighborFinset x.1 ∩ M0 := mem_inter.mpr ⟨(G.mem_neighborFinset x.1 y.1).mpr hxy, erase_subset _ _ hyM1⟩
          rw [heq1, mem_singleton] at hyM0
          exact (mem_erase.mp hyM1).1 hyM0
        · have hxm1 : x.1 = m1 := by by_contra hne; exact hxM1 (mem_erase.mpr ⟨hne, hxM⟩)
          rw [hxm1] at hxy
          have : y.1 ∈ Y := mem_inter.mpr ⟨(G.mem_neighborFinset m1 y.1).mpr hxy, hyM1⟩
          rw [card_eq_zero.mp hY0] at this; exact notMem_empty _ this
      · by_cases hY3 : 3 ≤ Y.card
        · have hD3_conn : IsConnectedSet G ({w0, a, m1} : Finset V) := by
                have htmp : IsConnectedSet G ({m1, w0, a} : Finset V) := isConnectedSet_insert_of_adj G
                  (isConnectedSet_pair_s5 G (a := w0) (b := a) (hN0_cov_w0 a haN0))
                  (mem_insert_of_mem (mem_singleton_self a)) ham1.symm
                have hset : ({m1, w0, a} : Finset V) = {w0, a, m1} := by ext x; simp [or_left_comm, or_comm]
                rwa [← hset]
          have hDc : ({w0, a, m1} : Finset V).card ≤ 4 := by
              have hle3 : ({w0, a, m1} : Finset V).card ≤ 3 := (card_insert_le _ _).trans (Nat.succ_le_succ (card_le_two))
              omega
          exact hclose_D {w0, a, m1}
            (insert_subset hw0 (insert_subset (hN0_sub haN0) (singleton_subset_iff.mpr (hM0_sub hm1M))))
            (mem_insert_self _ _) hDc hD3_conn (fun v hv => Or.inr ⟨w0, mem_insert_self _ _, hN0_cov_w0 v hv⟩)
            (by
              have hsub : (M0 \ {w0, a, m1}).filter (fun v => (G.neighborFinset v ∩ C).card ≠ 3 ∧
                  ∀ d ∈ ({w0, a, m1} : Finset V), ¬ G.Adj d v) ⊆ Z := fun v hv => by
                have hvM := (mem_sdiff.mp (mem_filter.mp hv).1).1
                have hvnD := (mem_sdiff.mp (mem_filter.mp hv).1).2
                have hne : v ≠ m1 := fun h => hvnD (by simp [h])
                exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne, hvM⟩, fun h =>
                  (mem_filter.mp hv).2.2 m1 (by simp) ((G.mem_neighborFinset m1 v).mp (mem_inter.mp h).1)⟩
              have hc3 : ({w0, a, m1} : Finset V).card ≤ 3 := (card_insert_le _ _).trans (Nat.succ_le_succ (card_le_two))
              have hY3' : 3 ≤ (G.neighborFinset m1 ∩ M1).card := by simpa [Y] using hY3
              have := card_le_card hsub; dsimp only [Z] at this; rw [card_sdiff_of_subset inter_subset_right] at this; omega)
        · by_cases hY2 : Y.card = 2
          · have hZ3 : Z.card = 3 := by
              dsimp only [Z]; rw [card_sdiff_of_subset inter_subset_right]
              have hY2' : (G.neighborFinset m1 ∩ M1).card = 2 := by simpa [Y] using hY2
              rw [hM1_5, hY2']
            by_cases hZD : (Z.filter (fun v => (G.neighborFinset v ∩ C).card ≠ 3)).card ≤ 2
            · have hD3_conn : IsConnectedSet G ({w0, a, m1} : Finset V) := by
                have htmp : IsConnectedSet G ({m1, w0, a} : Finset V) := isConnectedSet_insert_of_adj G
                  (isConnectedSet_pair_s5 G (a := w0) (b := a) (hN0_cov_w0 a haN0))
                  (mem_insert_of_mem (mem_singleton_self a)) ham1.symm
                have hset : ({m1, w0, a} : Finset V) = {w0, a, m1} := by ext x; simp [or_left_comm, or_comm]
                rwa [← hset]
              have hDc : ({w0, a, m1} : Finset V).card ≤ 4 := by
                have hle3 : ({w0, a, m1} : Finset V).card ≤ 3 := (card_insert_le _ _).trans (Nat.succ_le_succ (card_le_two))
                omega
              exact hclose_D {w0, a, m1}
                (insert_subset hw0 (insert_subset (hN0_sub haN0) (singleton_subset_iff.mpr (hM0_sub hm1M))))
                (mem_insert_self _ _) hDc hD3_conn (fun v hv => Or.inr ⟨w0, mem_insert_self _ _, hN0_cov_w0 v hv⟩)
                (by
                  have hsub : (M0 \ {w0, a, m1}).filter (fun v => (G.neighborFinset v ∩ C).card ≠ 3 ∧
                      ∀ d ∈ ({w0, a, m1} : Finset V), ¬ G.Adj d v) ⊆ Z.filter (fun v => (G.neighborFinset v ∩ C).card ≠ 3) := fun v hv => by
                    have hvM := (mem_sdiff.mp (mem_filter.mp hv).1).1; have hvnD := (mem_sdiff.mp (mem_filter.mp hv).1).2
                    have hne : v ≠ m1 := fun h => hvnD (by simp [h])
                    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne, hvM⟩, fun h =>
                      (mem_filter.mp hv).2.2 m1 (by simp) ((G.mem_neighborFinset m1 v).mp (mem_inter.mp h).1)⟩, (mem_filter.mp hv).2.1⟩
                  have hc3 : ({w0, a, m1} : Finset V).card ≤ 3 := (card_insert_le _ _).trans (Nat.succ_le_succ (card_le_two))
                  have := card_le_card hsub; omega)
            · have hZ_all4 : ∀ z ∈ Z, 4 ≤ (G.neighborFinset z ∩ C).card := fun z hz => by
                have hzM := hM0_sub (erase_subset _ _ (mem_sdiff.mp hz).1)
                have hne3 : (G.neighborFinset z ∩ C).card ≠ 3 := by
                  intro h3
                  have hsub : Z.filter (fun v => (G.neighborFinset v ∩ C).card ≠ 3) ⊆ Z.erase z := fun v hv =>
                    mem_erase.mpr ⟨fun h => (mem_filter.mp hv).2 (h ▸ h3), (mem_filter.mp hv).1⟩
                  have := card_le_card hsub; rw [card_erase_of_mem hz, hZ3] at this; omega
                have := hdegC z hzM; omega
              let CandY := Y ∪ (N0.erase a)
              have hCandY_4 : CandY.card ≤ 4 := (card_union_le _ _).trans (by rw [card_erase_of_mem haN0]; omega)
              have hsum_ge6 : 6 ≤ ∑ z ∈ Z, (G.neighborFinset z ∩ CandY).card := by
                calc 6 = ∑ _z ∈ Z, 2 := by rw [sum_const, hZ3, smul_eq_mul]
                  _ ≤ _ := sum_le_sum fun z hz => by
                      have hzM1 := (mem_sdiff.mp hz).1; have hzM := erase_subset _ _ hzM1
                      have hsub : G.neighborFinset z ∩ C ⊆ (Z.erase z) ∪ (G.neighborFinset z ∩ CandY) := fun t ht => by
                        have htC := (mem_inter.mp ht).2; have hzt := (G.mem_neighborFinset z t).mp (mem_inter.mp ht).1
                        rcases hpart_C t htC with rfl | htN | htM
                        · exact absurd hzt.symm (fun h => (mem_sdiff.mp hzM).2 (mem_insert_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset t z).mpr h, hM0_sub hzM⟩)))
                        · by_cases hta : t = a
                          · exact absurd (hta ▸ hzt).symm (fun h => by
                              have hz_in : z ∈ G.neighborFinset a ∩ M0 := mem_inter.mpr ⟨(G.mem_neighborFinset a z).mpr h, hzM⟩
                              rw [haM_eq1, mem_singleton] at hz_in; exact (mem_erase.mp hzM1).1 hz_in)
                          · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, mem_union_right _ (mem_erase.mpr ⟨hta, htN⟩)⟩)
                        · by_cases htm1 : t = m1
                          · exact absurd (htm1 ▸ hzt).symm (fun h => (mem_sdiff.mp hz).2 (mem_inter.mpr ⟨(G.mem_neighborFinset m1 z).mpr h, hzM1⟩))
                          · by_cases htY : t ∈ Y
                            · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, mem_union_left _ htY⟩)
                            · exact mem_union_left _ (mem_erase.mpr ⟨hzt.ne.symm, mem_sdiff.mpr ⟨mem_erase.mpr ⟨htm1, htM⟩, htY⟩⟩)
                      have h1 := (card_le_card hsub).trans (card_union_le _ _)
                      rw [card_erase_of_mem hz, hZ3] at h1; have := hZ_all4 z hz; omega
              have hN0_sum_le2 : ∑ b ∈ N0.erase a, (Z.filter (fun z => G.Adj b z)).card ≤ 2 := by
                calc _ ≤ ∑ b ∈ N0.erase a, (G.neighborFinset b ∩ M0).card := sum_le_sum fun b _ => card_le_card fun z hz =>
                        mem_inter.mpr ⟨(G.mem_neighborFinset b z).mpr (mem_filter.mp hz).2, erase_subset _ _ (mem_sdiff.mp (mem_filter.mp hz).1).1⟩
                  _ ≤ ∑ _b ∈ N0.erase a, 1 := sum_le_sum fun b hb => haM_le1 b (mem_erase.mp hb).2
                  _ = (N0.erase a).card := by rw [sum_const, smul_eq_mul, mul_one]
                  _ = 2 := by rw [card_erase_of_mem haN0, hN0_card]
              have hY_sum_ge4 : 4 ≤ ∑ y ∈ Y, (Z.filter (fun z => G.Adj y z)).card := by
                have hsw : ∑ z ∈ Z, (G.neighborFinset z ∩ CandY).card = ∑ d ∈ CandY, (Z.filter (fun z => G.Adj d z)).card := by
                  have hL : ∑ z ∈ Z, (G.neighborFinset z ∩ CandY).card = ∑ z ∈ Z, ∑ d ∈ CandY, if G.Adj d z then 1 else 0 :=
                    sum_congr rfl fun z _ => by rw [← card_filter]; congr 1; ext d; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
                  have hR : ∑ d ∈ CandY, (Z.filter (fun z => G.Adj d z)).card = ∑ d ∈ CandY, ∑ z ∈ Z, if G.Adj d z then 1 else 0 :=
                    sum_congr rfl fun d _ => by rw [← card_filter]
                  rw [hL, hR, sum_comm]
                have hdj : Disjoint Y (N0.erase a) := Finset.disjoint_left.mpr fun t h1 h2 =>
                  (mem_sdiff.mp (erase_subset _ _ (mem_inter.mp h1).2)).2 (mem_insert_of_mem (mem_erase.mp h2).2)
                rw [hsw, sum_union hdj] at hsum_ge6; omega
              have hex_y : ∃ y ∈ Y, 2 ≤ (Z.filter (fun z => G.Adj y z)).card := by
                by_contra hno; push Not at hno
                have hle2 : ∑ y ∈ Y, (Z.filter (fun z => G.Adj y z)).card ≤ 2 := by
                  calc _ ≤ ∑ _y ∈ Y, 1 := sum_le_sum fun y hy => by have := hno y hy; omega
                    _ = Y.card := by rw [sum_const, smul_eq_mul, mul_one]
                    _ = 2 := hY2
                omega
              obtain ⟨y, hyY, hyhit⟩ := hex_y
              have hyM := erase_subset _ _ (mem_inter.mp hyY).2
              have hm1y : G.Adj m1 y := (G.mem_neighborFinset m1 y).mp (mem_inter.mp hyY).1
              have hD3_conn : IsConnectedSet G ({w0, a, m1} : Finset V) := by
                have htmp : IsConnectedSet G ({m1, w0, a} : Finset V) := isConnectedSet_insert_of_adj G
                  (isConnectedSet_pair_s5 G (a := w0) (b := a) (hN0_cov_w0 a haN0))
                  (mem_insert_of_mem (mem_singleton_self a)) ham1.symm
                have hset : ({m1, w0, a} : Finset V) = {w0, a, m1} := by ext x; simp [or_left_comm, or_comm]
                rwa [← hset]
              have hD4_conn : IsConnectedSet G ({w0, a, m1, y} : Finset V) := by
                have h1 : IsConnectedSet G ({y, w0, a, m1} : Finset V) := isConnectedSet_insert_of_adj G hD3_conn
                  (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self m1))) hm1y.symm
                have hset : ({y, w0, a, m1} : Finset V) = {w0, a, m1, y} := by ext x; simp [or_left_comm, or_comm]
                rwa [← hset]
              have hDc : ({w0, a, m1, y} : Finset V).card ≤ 4 :=
                (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ (card_le_two))))
              exact hclose_D {w0, a, m1, y}
                (insert_subset hw0 (insert_subset (hN0_sub haN0) (insert_subset (hM0_sub hm1M) (singleton_subset_iff.mpr (hM0_sub hyM)))))
                (mem_insert_self _ _) hDc hD4_conn (fun v hv => Or.inr ⟨w0, mem_insert_self _ _, hN0_cov_w0 v hv⟩)
                (by
                  have hsub : (M0 \ {w0, a, m1, y}).filter (fun v => (G.neighborFinset v ∩ C).card ≠ 3 ∧
                      ∀ d ∈ ({w0, a, m1, y} : Finset V), ¬ G.Adj d v) ⊆ Z.filter (fun z => ¬ G.Adj y z) := fun v hv => by
                    have hvM := (mem_sdiff.mp (mem_filter.mp hv).1).1; have hvnD := (mem_sdiff.mp (mem_filter.mp hv).1).2
                    have hne : v ≠ m1 := fun h => hvnD (by simp [h])
                    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne, hvM⟩, fun h =>
                      (mem_filter.mp hv).2.2 m1 (by simp) ((G.mem_neighborFinset m1 v).mp (mem_inter.mp h).1)⟩,
                      (mem_filter.mp hv).2.2 y (by simp)⟩
                  have hsp := Finset.card_filter_add_card_filter_not (s := Z) (p := fun z => G.Adj y z)
                  have := card_le_card hsub; omega)
          · have hY1 : Y.card = 1 := by omega
            obtain ⟨y1, hy1_eq⟩ := card_eq_one.mp hY1
            have hy1Y : y1 ∈ Y := hy1_eq ▸ mem_singleton_self y1
            have hy1M := erase_subset _ _ (mem_inter.mp hy1Y).2
            have hm1y1 : G.Adj m1 y1 := (G.mem_neighborFinset m1 y1).mp (mem_inter.mp hy1Y).1
            have hZ4 : Z.card = 4 := by
              dsimp only [Z]; rw [card_sdiff_of_subset inter_subset_right]
              have hY1' : (G.neighborFinset m1 ∩ M1).card = 1 := by simpa [Y] using hY1
              rw [hM1_5, hY1']
            by_cases hZD2 : (Z.filter (fun v => (G.neighborFinset v ∩ C).card ≠ 3)).card ≤ 2
            · have hD3_conn : IsConnectedSet G ({w0, a, m1} : Finset V) := by
                have htmp : IsConnectedSet G ({m1, w0, a} : Finset V) := isConnectedSet_insert_of_adj G
                  (isConnectedSet_pair_s5 G (a := w0) (b := a) (hN0_cov_w0 a haN0))
                  (mem_insert_of_mem (mem_singleton_self a)) ham1.symm
                have hset : ({m1, w0, a} : Finset V) = {w0, a, m1} := by ext x; simp [or_left_comm, or_comm]
                rwa [← hset]
              have hDc : ({w0, a, m1} : Finset V).card ≤ 4 := by
                have hle3 : ({w0, a, m1} : Finset V).card ≤ 3 := (card_insert_le _ _).trans (Nat.succ_le_succ (card_le_two))
                omega
              exact hclose_D {w0, a, m1}
                (insert_subset hw0 (insert_subset (hN0_sub haN0) (singleton_subset_iff.mpr (hM0_sub hm1M))))
                (mem_insert_self _ _) hDc hD3_conn (fun v hv => Or.inr ⟨w0, mem_insert_self _ _, hN0_cov_w0 v hv⟩)
                (by
                  have hsub : (M0 \ {w0, a, m1}).filter (fun v => (G.neighborFinset v ∩ C).card ≠ 3 ∧
                      ∀ d ∈ ({w0, a, m1} : Finset V), ¬ G.Adj d v) ⊆ Z.filter (fun v => (G.neighborFinset v ∩ C).card ≠ 3) := fun v hv => by
                    have hvM := (mem_sdiff.mp (mem_filter.mp hv).1).1; have hvnD := (mem_sdiff.mp (mem_filter.mp hv).1).2
                    have hne : v ≠ m1 := fun h => hvnD (by simp [h])
                    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne, hvM⟩, fun h =>
                      (mem_filter.mp hv).2.2 m1 (by simp) ((G.mem_neighborFinset m1 v).mp (mem_inter.mp h).1)⟩, (mem_filter.mp hv).2.1⟩
                  have hc3 : ({w0, a, m1} : Finset V).card ≤ 3 := (card_insert_le _ _).trans (Nat.succ_le_succ (card_le_two))
                  have := card_le_card hsub; omega)
            · have hm1_N0_ge2 : 2 ≤ (G.neighborFinset m1 ∩ N0).card := by
                have hsub : G.neighborFinset m1 ∩ C ⊆ insert y1 (G.neighborFinset m1 ∩ N0) := fun t ht => by
                  have htC := (mem_inter.mp ht).2; have hmt := (G.mem_neighborFinset m1 t).mp (mem_inter.mp ht).1
                  rcases hpart_C t htC with rfl | htN | htM
                  · exact absurd hmt.symm (fun h => (mem_sdiff.mp hm1M).2 (mem_insert_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset t m1).mpr h, hM0_sub hm1M⟩)))
                  · exact mem_insert_of_mem (mem_inter.mpr ⟨(mem_inter.mp ht).1, htN⟩)
                  · have : t ∈ Y := mem_inter.mpr ⟨(mem_inter.mp ht).1, mem_erase.mpr ⟨hmt.ne.symm, htM⟩⟩
                    rw [hy1_eq, mem_singleton] at this; rw [this]; exact mem_insert_self _ _
                have h1 := (card_le_card hsub).trans (card_insert_le _ _); have := hdegC m1 (hM0_sub hm1M); omega
              obtain ⟨b, hb⟩ := card_pos.mp (by
                have hsub : G.neighborFinset m1 ∩ (N0.erase a) ⊆ (N0.erase a) := inter_subset_right
                have hge1 : 1 ≤ (G.neighborFinset m1 ∩ (N0.erase a)).card := by
                  have hsub2 : G.neighborFinset m1 ∩ N0 ⊆ insert a (G.neighborFinset m1 ∩ (N0.erase a)) := fun t ht => by
                    by_cases hta : t = a; rw [hta]; exact mem_insert_self _ _
                    exact mem_insert_of_mem (mem_inter.mpr ⟨(mem_inter.mp ht).1, mem_erase.mpr ⟨hta, (mem_inter.mp ht).2⟩⟩)
                  have := (card_le_card hsub2).trans (card_insert_le _ _); omega
                omega : 0 < (G.neighborFinset m1 ∩ (N0.erase a)).card)
              have hbN := (mem_inter.mp hb).2
              have hbm1 : G.Adj b m1 := ((G.mem_neighborFinset m1 b).mp (mem_inter.mp hb).1).symm
              have hbM_eq1 : G.neighborFinset b ∩ M0 = {m1} :=
                (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨(G.mem_neighborFinset b m1).mpr hbm1, hm1M⟩))
                  (by rw [card_singleton]; exact haM_le1 b (mem_erase.mp hbN).2)).symm
              let Z4 := Z.filter (fun v => (G.neighborFinset v ∩ C).card ≠ 3)
              have hZ_no_y1_le1 : (Z4.filter (fun v => ¬ G.Adj y1 v)).card ≤ 1 := by
                by_contra hge2
                let Zmiss := Z4.filter (fun v => ¬ G.Adj y1 v)
                have hZm2 : 2 ≤ Zmiss.card := by dsimp only [Zmiss]; omega
                have hsub_to_c : ∀ z ∈ Zmiss, ∃ c ∈ (N0.erase a).erase b, G.Adj c z := fun z hz => by
                  have hzZ4 := (mem_filter.mp hz).1
                  have hzZ := (mem_filter.mp hzZ4).1
                  have hzM1 := (mem_sdiff.mp hzZ).1; have hzM := erase_subset _ _ hzM1
                  have hz4 : 4 ≤ (G.neighborFinset z ∩ C).card := by
                    have := hdegC z (hM0_sub hzM); have := (mem_filter.mp hzZ4).2; omega
                  by_contra hnoc; push Not at hnoc
                  have hsub : G.neighborFinset z ∩ C ⊆ Z.erase z := fun t ht => by
                    have htC := (mem_inter.mp ht).2; have hzt := (G.mem_neighborFinset z t).mp (mem_inter.mp ht).1
                    rcases hpart_C t htC with rfl | htN | htM
                    · exact absurd hzt.symm (fun h => (mem_sdiff.mp hzM).2 (mem_insert_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset t z).mpr h, hM0_sub hzM⟩)))
                    · by_cases hta : t = a
                      · exact absurd (hta ▸ hzt).symm (fun h => by
                          have hz_in : z ∈ G.neighborFinset a ∩ M0 := mem_inter.mpr ⟨(G.mem_neighborFinset a z).mpr h, hzM⟩
                          rw [haM_eq1, mem_singleton] at hz_in; exact (mem_erase.mp hzM1).1 hz_in)
                      · by_cases htb : t = b
                        · exact absurd (htb ▸ hzt).symm (fun h => by
                            have hz_in : z ∈ G.neighborFinset b ∩ M0 := mem_inter.mpr ⟨(G.mem_neighborFinset b z).mpr h, hzM⟩
                            rw [hbM_eq1, mem_singleton] at hz_in; exact (mem_erase.mp hzM1).1 hz_in)
                        · exact absurd hzt.symm (hnoc t (mem_erase.mpr ⟨htb, mem_erase.mpr ⟨hta, htN⟩⟩))
                    · by_cases htm1 : t = m1
                      · exact absurd (htm1 ▸ hzt).symm (fun h => (mem_sdiff.mp hzZ).2 (mem_inter.mpr ⟨(G.mem_neighborFinset m1 z).mpr h, hzM1⟩))
                      · by_cases hty1 : t = y1
                        · exact absurd (hty1 ▸ hzt).symm (mem_filter.mp hz).2
                        · exact mem_erase.mpr ⟨hzt.ne.symm, mem_sdiff.mpr ⟨mem_erase.mpr ⟨htm1, htM⟩, fun h => hty1 (by rw [hy1_eq, mem_singleton] at h; exact h)⟩⟩
                  have h1 := card_le_card hsub; rw [card_erase_of_mem hzZ, hZ4] at h1; omega
                obtain ⟨z1, hz1, z2, hz2, hz12⟩ := one_lt_card.mp (by omega : 1 < Zmiss.card)
                obtain ⟨c1, hc1, hc1z1⟩ := hsub_to_c z1 hz1
                obtain ⟨c2, hc2, hc2z2⟩ := hsub_to_c z2 hz2
                have hce1 : ((N0.erase a).erase b).card = 1 := by
                  rw [card_erase_of_mem hbN, card_erase_of_mem haN0, hN0_card]
                obtain ⟨c0, hc0_eq⟩ := card_eq_one.mp hce1
                have hc1_eq : c1 = c0 := by rw [hc0_eq, mem_singleton] at hc1; exact hc1
                have hc2_eq : c2 = c0 := by rw [hc0_eq, mem_singleton] at hc2; exact hc2
                have hsub2 : ({z1, z2} : Finset V) ⊆ G.neighborFinset c0 ∩ M0 := fun z hz => by
                  rcases mem_insert.mp hz with rfl | hz'
                  · exact mem_inter.mpr ⟨(G.mem_neighborFinset c0 z).mpr (hc1_eq ▸ hc1z1), erase_subset _ _ (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hz1).1).1).1⟩
                  · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨(G.mem_neighborFinset c0 z2).mpr (hc2_eq ▸ hc2z2), erase_subset _ _ (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hz2).1).1).1⟩
                have h1 := card_le_card hsub2; rw [card_pair hz12] at h1
                have h2 := haM_le1 c0 (mem_erase.mp (mem_erase.mp (hc0_eq ▸ mem_singleton_self c0)).2).2
                omega
              have hD3_conn : IsConnectedSet G ({w0, a, m1} : Finset V) := by
                have htmp : IsConnectedSet G ({m1, w0, a} : Finset V) := isConnectedSet_insert_of_adj G
                  (isConnectedSet_pair_s5 G (a := w0) (b := a) (hN0_cov_w0 a haN0))
                  (mem_insert_of_mem (mem_singleton_self a)) ham1.symm
                have hset : ({m1, w0, a} : Finset V) = {w0, a, m1} := by ext x; simp [or_left_comm, or_comm]
                rwa [← hset]
              have hD4_conn : IsConnectedSet G ({w0, a, m1, y1} : Finset V) := by
                have h1 : IsConnectedSet G ({y1, w0, a, m1} : Finset V) := isConnectedSet_insert_of_adj G hD3_conn
                  (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self m1))) hm1y1.symm
                have hset : ({y1, w0, a, m1} : Finset V) = {w0, a, m1, y1} := by ext x; simp [or_left_comm, or_comm]
                rwa [← hset]
              have hDc : ({w0, a, m1, y1} : Finset V).card ≤ 4 :=
                (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ (card_le_two))))
              exact hclose_D {w0, a, m1, y1}
                (insert_subset hw0 (insert_subset (hN0_sub haN0) (insert_subset (hM0_sub hm1M) (singleton_subset_iff.mpr (hM0_sub hy1M)))))
                (mem_insert_self _ _) hDc hD4_conn (fun v hv => Or.inr ⟨w0, mem_insert_self _ _, hN0_cov_w0 v hv⟩)
                (by
                  have hsub : (M0 \ {w0, a, m1, y1}).filter (fun v => (G.neighborFinset v ∩ C).card ≠ 3 ∧
                      ∀ d ∈ ({w0, a, m1, y1} : Finset V), ¬ G.Adj d v) ⊆ Z4.filter (fun v => ¬ G.Adj y1 v) := fun v hv => by
                    have hvM := (mem_sdiff.mp (mem_filter.mp hv).1).1; have hvnD := (mem_sdiff.mp (mem_filter.mp hv).1).2
                    have hne : v ≠ m1 := fun h => hvnD (by simp [h])
                    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne, hvM⟩, fun h =>
                      (mem_filter.mp hv).2.2 m1 (by simp) ((G.mem_neighborFinset m1 v).mp (mem_inter.mp h).1)⟩, (mem_filter.mp hv).2.1⟩,
                      (mem_filter.mp hv).2.2 y1 (by simp)⟩
                  have := card_le_card hsub; omega)

/-! ## Section 2: `k_mid` (`2 ≤ S.card ≤ 3`, `4 ≤ Δ ≤ 7`) -/


end WOWII190

