import WOWII190.R39_S5_K1_Helpers6

set_option maxHeartbeats 4000000

/-!
# `R39_S5_K1_Close.lean` — Unconditional Closure of `s = 5, k = 1, 14 ≤ n ≤ 17` (`4 ≤ Δ ≤ 7`)

Proves `S5_k1_sock_proved`: any connected graph `G` with `14 ≤ |V| ≤ 17`, `Ls G < 10`,
`∀ v ≠ z, 5 ≤ G.degree v`, `G.degree z < 5`, and a 1-vertex cut `S = {u}` (`z ∉ S`)
of `G - z` is traceable (`IsTraceable G`).

0 `sorry`, 0 custom axioms, no `native_decide`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## 1. Basic Fibre & Path Glue Helpers -/

private lemma induce_deg_eq_inter_c1 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (v : (C : Set V)) :
    (G.induce (C : Set V)).degree v = (G.neighborFinset v.1 ∩ C).card := by
  let H := G.induce (C : Set V)
  rw [← H.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
  · intro w hw; exact mem_inter.mpr ⟨(G.mem_neighborFinset v.1 w.1).mpr ((H.mem_neighborFinset v w).mp hw), w.2⟩
  · intro w1 _ w2 _ h; exact Subtype.ext h
  · intro w hw
    exact ⟨⟨w, (mem_inter.mp hw).2⟩, (H.mem_neighborFinset v ⟨w, (mem_inter.mp hw).2⟩).mpr
      ((G.mem_neighborFinset v.1 w).mp (mem_inter.mp hw).1), rfl⟩

private lemma fibre_deg_bounds_c1 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z u : V) (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v)
    (Ca Cb : Finset V) (hza : z ∉ Ca) (hua : u ∉ Ca)
    (hp : ∀ v : V, v ≠ z → v ≠ u → v ∈ Ca ∨ v ∈ Cb)
    (hnab : ∀ a ∈ Ca, ∀ b ∈ Cb, ¬ G.Adj a b) :
    (∀ v ∈ Ca, G.neighborFinset v ⊆ insert z (insert u (G.neighborFinset v ∩ Ca))) ∧
    (∀ v ∈ Ca, 5 ≤ (G.neighborFinset v ∩ Ca).card +
      (if v ∈ G.neighborFinset z ∩ Ca then 1 else 0) +
      (if v ∈ G.neighborFinset u ∩ Ca then 1 else 0)) ∧
    (∀ v ∈ Ca, 3 ≤ (G.neighborFinset v ∩ Ca).card) ∧
    (∀ v ∈ Ca \ G.neighborFinset z, 4 ≤ (G.neighborFinset v ∩ Ca).card) ∧
    (∀ v ∈ Ca \ G.neighborFinset u, 4 ≤ (G.neighborFinset v ∩ Ca).card) ∧
    (∀ v ∈ Ca \ (G.neighborFinset z ∪ G.neighborFinset u), 5 ≤ (G.neighborFinset v ∩ Ca).card) := by
  have hneigh : ∀ v ∈ Ca, G.neighborFinset v ⊆ insert z (insert u (G.neighborFinset v ∩ Ca)) := fun v hv t ht => by
    have hadj := (G.mem_neighborFinset v t).mp ht
    by_cases htz : t = z; rw [htz]; exact mem_insert_self _ _
    by_cases htu : t = u; rw [htu]; exact mem_insert_of_mem (mem_insert_self _ _)
    rcases hp t htz htu with hta | htb
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr ⟨ht, hta⟩))
    · exact absurd hadj (hnab v hv t htb)
  have hdeg_sum : ∀ v ∈ Ca, 5 ≤ (G.neighborFinset v ∩ Ca).card +
      (if v ∈ G.neighborFinset z ∩ Ca then 1 else 0) +
      (if v ∈ G.neighborFinset u ∩ Ca then 1 else 0) := fun v hv => by
    have hdeg := hrest v (fun h => hza (h ▸ hv))
    rw [← G.card_neighborFinset_eq_degree] at hdeg
    let S := (if v ∈ G.neighborFinset z ∩ Ca then ({z} : Finset V) else ∅) ∪
             (if v ∈ G.neighborFinset u ∩ Ca then ({u} : Finset V) else ∅) ∪
             (G.neighborFinset v ∩ Ca)
    have hsub : G.neighborFinset v ⊆ S := fun t ht => by
      have hadj := (G.mem_neighborFinset v t).mp ht
      by_cases htz : t = z
      · have hzv : v ∈ G.neighborFinset z ∩ Ca := mem_inter.mpr ⟨(G.mem_neighborFinset z v).mpr (htz ▸ hadj).symm, hv⟩
        exact mem_union_left _ (mem_union_left _ (by simp [hzv, htz]))
      · by_cases htu : t = u
        · have huv : v ∈ G.neighborFinset u ∩ Ca := mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr (htu ▸ hadj).symm, hv⟩
          exact mem_union_left _ (mem_union_right _ (by simp [huv, htu]))
        · rcases hp t htz htu with hta | htb
          · exact mem_union_right _ (mem_inter.mpr ⟨ht, hta⟩)
          · exact absurd hadj (hnab v hv t htb)
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h3 : (if v ∈ G.neighborFinset z ∩ Ca then ({z} : Finset V) else ∅).card =
        if v ∈ G.neighborFinset z ∩ Ca then 1 else 0 := by split_ifs <;> simp
    have h4 : (if v ∈ G.neighborFinset u ∩ Ca then ({u} : Finset V) else ∅).card =
        if v ∈ G.neighborFinset u ∩ Ca then 1 else 0 := by split_ifs <;> simp
    have h2' := card_union_le
      (if v ∈ G.neighborFinset z ∩ Ca then ({z} : Finset V) else ∅)
      (if v ∈ G.neighborFinset u ∩ Ca then ({u} : Finset V) else ∅)
    omega
  refine ⟨hneigh, hdeg_sum, fun v hv => by have := hdeg_sum v hv; split_ifs at this <;> omega,
    fun v hv => by
      have hvC := (mem_sdiff.mp hv).1; have hvn := (mem_sdiff.mp hv).2
      have hvnI : v ∉ G.neighborFinset z ∩ Ca := fun h => hvn (mem_inter.mp h).1
      have := hdeg_sum v hvC; rw [if_neg hvnI] at this; split_ifs at this <;> omega,
    fun v hv => by
      have hvC := (mem_sdiff.mp hv).1; have hvn := (mem_sdiff.mp hv).2
      have hvnI : v ∉ G.neighborFinset u ∩ Ca := fun h => hvn (mem_inter.mp h).1
      have := hdeg_sum v hvC; rw [if_neg hvnI] at this; split_ifs at this <;> omega,
    fun v hv => by
      have hvC := (mem_sdiff.mp hv).1; have hvn := (mem_sdiff.mp hv).2
      have hvnZ : v ∉ G.neighborFinset z ∩ Ca := fun h => hvn (mem_union_left _ (mem_inter.mp h).1)
      have hvnU : v ∉ G.neighborFinset u ∩ Ca := fun h => hvn (mem_union_right _ (mem_inter.mp h).1)
      have := hdeg_sum v hvC; rw [if_neg hvnZ, if_neg hvnU] at this; omega⟩

private lemma ore_hampath_c1 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hC3 : 3 ≤ C.card)
    (hOre : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ¬ G.Adj x y →
      C.card + 1 ≤ (G.neighborFinset x ∩ C).card + (G.neighborFinset y ∩ C).card)
    (a b : V) (ha : a ∈ C) (hb : b ∈ C) (hab : a ≠ b) :
    ∃ P : PathVec G (C.card - 1), P.f 0 = a ∧ P.f (Fin.last (C.card - 1)) = b ∧ ∀ i, P.f i ∈ C := by
  classical
  let H := G.induce (C : Set V)
  have hcardC : Fintype.card (C : Set V) = C.card := Fintype.card_coe C
  have hOreH : ∀ x y : (C : Set V), x ≠ y → ¬ H.Adj x y →
      Fintype.card (C : Set V) + 1 ≤ H.degree x + H.degree y := fun x y hxy hnxy => by
    rw [hcardC, induce_deg_eq_inter_c1, induce_deg_eq_inter_c1]
    exact hOre x.1 x.2 y.1 y.2 (fun h => hxy (Subtype.ext h)) hnxy
  obtain ⟨P, hP0, hPl⟩ := isHamiltonianConnected_of_ore H (by omega) hOreH
    ⟨a, ha⟩ ⟨b, hb⟩ (fun h => hab (congrArg Subtype.val h))
  let Q : PathVec G (C.card - 1) :=
    ⟨fun i => (P.f ⟨i.1, by omega⟩).1,
     fun i j hij => Fin.ext (by
       have := congrArg Fin.val (P.inj (Subtype.ext hij))
       simpa using this),
     fun i => by
       have h := P.adj ⟨i.1, by omega⟩
       have e1 : (⟨(i.castSucc : Fin (C.card - 1 + 1)).1, by omega⟩ : Fin (Fintype.card (C : Set V) - 1 + 1)) =
           (⟨i.1, by omega⟩ : Fin (Fintype.card (C : Set V) - 1)).castSucc := Fin.ext rfl
       have e2 : (⟨(i.succ : Fin (C.card - 1 + 1)).1, by omega⟩ : Fin (Fintype.card (C : Set V) - 1 + 1)) =
           (⟨i.1, by omega⟩ : Fin (Fintype.card (C : Set V) - 1)).succ := Fin.ext rfl
       change H.Adj (P.f _) (P.f _)
       rw [e1, e2]; exact h⟩
  refine ⟨Q, by simpa [Q] using congrArg Subtype.val hP0, ?_, fun i => (P.f _).2⟩
  have eL : (⟨(Fin.last (C.card - 1)).1, by omega⟩ : Fin (Fintype.card (C : Set V) - 1 + 1)) =
      Fin.last (Fintype.card (C : Set V) - 1) := Fin.ext (by simp [hcardC])
  change (P.f _).1 = b
  rw [eL]; exact congrArg Subtype.val hPl

private lemma cyc8_hampath_start_c1 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hC8 : C.card = 8)
    (Cyc : CycleVec (G.induce (C : Set V)) 8) (w : V) (hwC : w ∈ C) :
    ∃ P : PathVec G 7, P.f 0 = w ∧ ∀ i, P.f i ∈ C := by
  classical
  let H := G.induce (C : Set V)
  have hcardC : Fintype.card (C : Set V) = 8 := (Fintype.card_coe C).trans hC8
  have hrange : (⟨w, hwC⟩ : (C : Set V)) ∈ Set.range Cyc.f := by
    have himg : (Finset.univ.image Cyc.f).card = 8 := by rw [card_image_of_injective _ Cyc.inj, card_univ, Fintype.card_fin]
    have heq : Finset.univ.image Cyc.f = Finset.univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, hcardC, himg])
    obtain ⟨i, _, hi⟩ := mem_image.mp (heq ▸ mem_univ (⟨w, hwC⟩ : (C : Set V)))
    exact ⟨i, hi⟩
  obtain ⟨i0, hi0⟩ := hrange
  let P : PathVec G 7 :=
    ⟨fun t => (Cyc.f ⟨(i0.1 + t.1) % 8, Nat.mod_lt _ (by omega)⟩).1,
     fun a b hab => by
       have := Cyc.inj (Subtype.ext hab)
       have hmod : (i0.1 + a.1) % 8 = (i0.1 + b.1) % 8 := congrArg Fin.val this
       exact Fin.ext (by omega),
     fun t => by
       have hadj := Cyc.adj ⟨(i0.1 + t.1) % 8, Nat.mod_lt _ (by omega)⟩
       have e1 : (⟨(i0.1 + (t.castSucc : Fin 8).1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) =
           ⟨(i0.1 + t.1) % 8, Nat.mod_lt _ (by omega)⟩ := Fin.ext rfl
       have e2 : (⟨(i0.1 + (t.succ : Fin 8).1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) =
           ⟨((i0.1 + t.1) % 8 + 1) % 8, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by simp [Fin.val_succ]; omega)
       change H.Adj (Cyc.f _) (Cyc.f _)
       rw [e1, e2]; exact hadj⟩
  have e0 : (⟨(i0.1 + (0 : Fin 8).1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = i0 :=
    Fin.ext (by simp [Nat.mod_eq_of_lt i0.2])
  exact ⟨P, by change (Cyc.f _).1 = w; rw [e0, hi0], fun i => (Cyc.f _).2⟩

private lemma hglue_diff_c1 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z u : V) (huz : u ≠ z) (Ca Cb : Finset V)
    (hCa1 : 1 ≤ Ca.card) (hCb1 : 1 ≤ Cb.card) (hdj : Disjoint Ca Cb)
    (hza : z ∉ Ca) (hzb : z ∉ Cb) (hua : u ∉ Ca) (hub : u ∉ Cb)
    (hcs : Ca.card + Cb.card + 2 = Fintype.card V)
    (za ua : V) (hzaC : za ∈ Ca) (huaC : ua ∈ Ca) (hzza : G.Adj z za) (huua : G.Adj u ua)
    (Pa : PathVec G (Ca.card - 1)) (hPa0 : Pa.f 0 = za) (hPal : Pa.f (Fin.last _) = ua) (hPaC : ∀ i, Pa.f i ∈ Ca)
    (zb ub : V) (hzbC : zb ∈ Cb) (hubC : ub ∈ Cb) (hzzb : G.Adj z zb) (huub : G.Adj u ub)
    (Pb : PathVec G (Cb.card - 1)) (hPb0 : Pb.f 0 = ub) (hPbl : Pb.f (Fin.last _) = zb) (hPbC : ∀ i, Pb.f i ∈ Cb) :
    IsTraceable G := by
  let Qa := Pa.consHead z (fun i h => hza (h ▸ hPaC i)) (hPa0 ▸ hzza)
  let Qb := Pb.consHead u (fun i h => hub (h ▸ hPbC i)) (hPb0 ▸ huub)
  have hQal : Qa.f (Fin.last _) = ua := by
    dsimp only [Qa, PathVec.consHead]
    have hnz : ¬ ((Fin.last (Ca.card - 1 + 1)).1 = 0) := by simp
    simp only [hnz, ↓reduceDIte]; convert hPal using 2; exact Fin.ext (by simp)
  have hQb0 : Qb.f 0 = u := by simp [Qb, PathVec.consHead]
  have hQdisj : ∀ i j, Qa.f i ≠ Qb.f j := fun i j => by
    dsimp only [Qa, Qb, PathVec.consHead]
    split_ifs with h1 h2 h2
    · exact huz.symm
    · exact fun h => hzb (h ▸ hPbC _)
    · exact fun h => hua (h ▸ hPaC _)
    · exact fun h => (Finset.disjoint_left.mp hdj) (hPaC _) (h ▸ hPbC _)
  exact isTraceable_of_pathVec_card G (Qa.appendEdge Qb hQdisj (by rw [hQal, hQb0]; exact huua.symm)) (by omega)

private lemma hglue_zu_c1 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z u : V) (huz : u ≠ z) (Ca Cb : Finset V) {ka kb : ℕ}
    (hka : Ca.card = ka + 1) (hkb : Cb.card = kb + 1) (hdj : Disjoint Ca Cb)
    (hza : z ∉ Ca) (hzb : z ∉ Cb) (hua : u ∉ Ca) (hub : u ∉ Cb)
    (hcs : Ca.card + Cb.card + 2 = Fintype.card V)
    (za : V) (hzza : G.Adj z za)
    (Pa : PathVec G ka) (hPal : Pa.f (Fin.last ka) = za) (hPaC : ∀ i, Pa.f i ∈ Ca)
    (ub : V) (huub : G.Adj u ub)
    (Pb : PathVec G kb) (hPb0 : Pb.f 0 = ub) (hPbC : ∀ i, Pb.f i ∈ Cb)
    (hzu : G.Adj z u) :
    IsTraceable G := by
  let Qa := Pa.snocTail z (fun i h => hza (h ▸ hPaC i)) (hPal ▸ hzza.symm)
  let Qb := Pb.consHead u (fun i h => hub (h ▸ hPbC i)) (hPb0 ▸ huub)
  have hQal : Qa.f (Fin.last _) = z := by simp [Qa, PathVec.snocTail]
  have hQb0 : Qb.f 0 = u := by simp [Qb, PathVec.consHead]
  have hQdisj : ∀ i j, Qa.f i ≠ Qb.f j := fun i j => by
    dsimp only [Qa, Qb, PathVec.snocTail, PathVec.consHead]
    split_ifs with h1 h2 h2
    · exact fun h => hua (h ▸ hPaC _)
    · exact fun h => (Finset.disjoint_left.mp hdj) (hPaC _) (h ▸ hPbC _)
    · exact huz.symm
    · exact fun h => hzb (h ▸ hPbC _)
  exact isTraceable_of_pathVec_card G (Qa.appendEdge Qb hQdisj (by rw [hQal, hQb0]; exact hzu)) (by omega)

private lemma hglue_uz_one_c1 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z u : V) (huz : u ≠ z) (Ca Cb : Finset V) {ka kb : ℕ}
    (hka : Ca.card = ka + 1) (hkb : Cb.card = kb + 1) (hdj : Disjoint Ca Cb)
    (hza : z ∉ Ca) (hzb : z ∉ Cb) (hua : u ∉ Ca) (hub : u ∉ Cb)
    (hcs : Ca.card + Cb.card + 2 = Fintype.card V)
    (za ua : V) (hzza : G.Adj z za) (huua : G.Adj u ua)
    (Pa : PathVec G ka) (hPa0 : Pa.f 0 = za) (hPal : Pa.f (Fin.last ka) = ua) (hPaC : ∀ i, Pa.f i ∈ Ca)
    (ub : V) (huub : G.Adj u ub)
    (Pb : PathVec G kb) (hPb0 : Pb.f 0 = ub) (hPbC : ∀ i, Pb.f i ∈ Cb) :
    IsTraceable G := by
  let Qa := Pa.consHead z (fun i h => hza (h ▸ hPaC i)) (hPa0 ▸ hzza)
  let Qb := Pb.consHead u (fun i h => hub (h ▸ hPbC i)) (hPb0 ▸ huub)
  have hQal : Qa.f (Fin.last _) = ua := by
    dsimp only [Qa, PathVec.consHead]
    have hnz : ¬ ((Fin.last (ka + 1)).1 = 0) := by simp
    simp only [hnz, ↓reduceDIte]; convert hPal using 2; exact Fin.ext (by simp)
  have hQb0 : Qb.f 0 = u := by simp [Qb, PathVec.consHead]
  have hQdisj : ∀ i j, Qa.f i ≠ Qb.f j := fun i j => by
    dsimp only [Qa, Qb, PathVec.consHead]
    split_ifs with h1 h2 h2
    · exact huz.symm
    · exact fun h => hzb (h ▸ hPbC _)
    · exact fun h => hua (h ▸ hPaC _)
    · exact fun h => (Finset.disjoint_left.mp hdj) (hPaC _) (h ▸ hPbC _)
  exact isTraceable_of_pathVec_card G (Qa.appendEdge Qb hQdisj (by rw [hQal, hQb0]; exact huua.symm)) (by omega)

private lemma hglue_one_zu_c1 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z u : V) (huz : u ≠ z) (Ca Cb : Finset V) {ka kb : ℕ}
    (hka : Ca.card = ka + 1) (hkb : Cb.card = kb + 1) (hdj : Disjoint Ca Cb)
    (hza : z ∉ Ca) (hzb : z ∉ Cb) (hua : u ∉ Ca) (hub : u ∉ Cb)
    (hcs : Ca.card + Cb.card + 2 = Fintype.card V)
    (za : V) (hzza : G.Adj z za)
    (Pa : PathVec G ka) (hPal : Pa.f (Fin.last ka) = za) (hPaC : ∀ i, Pa.f i ∈ Ca)
    (zb ub : V) (hzzb : G.Adj z zb) (huub : G.Adj u ub)
    (Pb : PathVec G kb) (hPb0 : Pb.f 0 = zb) (hPbl : Pb.f (Fin.last kb) = ub) (hPbC : ∀ i, Pb.f i ∈ Cb) :
    IsTraceable G := by
  let Qa := Pa.snocTail z (fun i h => hza (h ▸ hPaC i)) (hPal ▸ hzza.symm)
  let Qb := Pb.snocTail u (fun i h => hub (h ▸ hPbC i)) (hPbl ▸ huub.symm)
  have hQal : Qa.f (Fin.last _) = z := by simp [Qa, PathVec.snocTail]
  have hQb0 : Qb.f 0 = zb := by
    dsimp only [Qb, PathVec.snocTail]
    have hle : (0 : ℕ) ≤ kb := Nat.zero_le _
    simp only [Fin.val_zero, hle, ↓reduceDIte]; exact hPb0
  have hQdisj : ∀ i j, Qa.f i ≠ Qb.f j := fun i j => by
    dsimp only [Qa, Qb, PathVec.snocTail]
    split_ifs with h1 h2 h2
    · exact fun h => (Finset.disjoint_left.mp hdj) (hPaC _) (h ▸ hPbC _)
    · exact fun h => hua (h ▸ hPaC _)
    · exact fun h => hzb (h ▸ hPbC _)
    · exact huz.symm
  exact isTraceable_of_pathVec_card G (Qa.appendEdge Qb hQdisj (by rw [hQal, hQb0]; exact hzzb)) (by omega)

private lemma nine_cds_zu_le5_c1 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z u : V) (huz : u ≠ z)
    (Ca Cb : Finset V) (hzb : z ∉ Cb) (hub : u ∉ Cb)
    (hdj : Disjoint Ca Cb) (hp : ∀ v : V, v ≠ z → v ≠ u → v ∈ Ca ∨ v ∈ Cb)
    (hnab : ∀ a ∈ Ca, ∀ b ∈ Cb, ¬ G.Adj a b)
    (hCb9 : Cb.card = 9)
    (hCb_min : ∀ v ∈ Cb, 3 ≤ (G.neighborFinset v ∩ Cb).card)
    (hCb_deg4_nZ : ∀ v ∈ Cb \ G.neighborFinset z, 4 ≤ (G.neighborFinset v ∩ Cb).card)
    (hCb_deg4_nU : ∀ v ∈ Cb \ G.neighborFinset u, 4 ≤ (G.neighborFinset v ∩ Cb).card)
    (hCb_deg5 : ∀ v ∈ Cb \ (G.neighborFinset z ∪ G.neighborFinset u), 5 ≤ (G.neighborFinset v ∩ Cb).card)
    (hZb_ne : (G.neighborFinset z ∩ Cb).Nonempty)
    (hZb_le4 : (G.neighborFinset z ∩ Cb).card ≤ 4)
    (hUb_ne : (G.neighborFinset u ∩ Cb).Nonempty) :
    ∃ Db ⊆ insert u Cb, u ∈ Db ∧ (Db ∩ G.neighborFinset z).Nonempty ∧ Db.card ≤ 5 ∧
      IsConnectedSet G Db ∧ ∀ v ∈ Cb, v ∈ Db ∨ ∃ d ∈ Db, G.Adj d v := by
  classical
  let Zb := G.neighborFinset z ∩ Cb
  let Ub := G.neighborFinset u ∩ Cb
  by_cases hdeg3_ex : ∃ w0 ∈ Cb, (G.neighborFinset w0 ∩ Cb).card = 3
  · obtain ⟨w0, hw0C, hw0_3⟩ := hdeg3_ex
    have hdeg3_inZU : ∀ v ∈ Cb, (G.neighborFinset v ∩ Cb).card = 3 → v ∈ Zb ∧ G.Adj u v := fun v hv h3 => by
      have hvZ : v ∈ Zb := by
        by_contra hnv
        have := hCb_deg4_nZ v (mem_sdiff.mpr ⟨hv, fun h => hnv (mem_inter.mpr ⟨h, hv⟩)⟩); omega
      have hvU : G.Adj u v := by
        by_contra hnu
        have := hCb_deg4_nU v (mem_sdiff.mpr ⟨hv, fun h => hnu ((G.mem_neighborFinset u v).mp h)⟩); omega
      exact ⟨hvZ, hvU⟩
    by_cases hCb_conn : (G.induce (Cb : Set V)).Connected
    · obtain ⟨Db, h1, h2, h3, h4, h5, h6⟩ :=
        conn_dom_deg3_le9_ub_s5 G u Cb Zb hub hCb9 hCb_conn hCb_min hdeg3_inZU w0 hw0C hw0_3
      exact ⟨Db, h1, h2, ⟨w0, mem_inter.mpr ⟨h3, (mem_inter.mp (hdeg3_inZU w0 hw0C hw0_3).1).1⟩⟩, h4, h5, h6⟩
    · -- `Cb` disconnected with `δ ≥ 3`, `|Cb| = 9` ⇒ component `K` of size 4 (`K ⊆ Zb ∩ Ub`, `K_4`) + `B` of size 5 (`K_5`)!
      let H := G.induce (Cb : Set V)
      have hcardC : Fintype.card (Cb : Set V) = 9 := (Fintype.card_coe Cb).trans hCb9
      haveI : Nonempty (Cb : Set V) := Fintype.card_pos_iff.mp (by rw [hcardC]; omega)
      let C1 := Finset.univ.filter (fun v : (Cb : Set V) => H.Reachable ⟨w0, hw0C⟩ v)
      have hC1_ne : C1.Nonempty := ⟨⟨w0, hw0C⟩, mem_filter.mpr ⟨mem_univ _, Reachable.refl _⟩⟩
      have hC1_ne_univ : (Finset.univ \ C1).Nonempty := by
        by_contra he; rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at he
        exact hCb_conn (SimpleGraph.Connected.mk fun a b =>
          (mem_filter.mp (he (mem_univ a))).2.symm.trans (mem_filter.mp (he (mem_univ b))).2)
      have hC1_cl : ∀ x ∈ C1, ∀ y : (Cb : Set V), H.Adj x y → y ∈ C1 := fun x hx y hxy =>
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.trans hxy.reachable⟩
      have hC2_cl : ∀ x ∈ Finset.univ \ C1, ∀ y : (Cb : Set V), H.Adj x y → y ∈ Finset.univ \ C1 := fun x hx y hxy =>
        mem_sdiff.mpr ⟨mem_univ _, fun hy => (mem_sdiff.mp hx).2
          (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2.trans hxy.symm.reachable⟩)⟩
      have hcomp_ge4 : ∀ A : Finset (Cb : Set V), A.Nonempty →
          (∀ x ∈ A, ∀ y : (Cb : Set V), H.Adj x y → y ∈ A) → 4 ≤ A.card := fun A ⟨a0, ha0⟩ hcl => by
        have hsub : insert a0 (H.neighborFinset a0) ⊆ A := fun t ht => by
          rcases mem_insert.mp ht with rfl | ht'; exact ha0
          exact hcl a0 ha0 t ((H.mem_neighborFinset a0 t).mp ht')
        have han : a0 ∉ H.neighborFinset a0 := fun h => H.irrefl ((H.mem_neighborFinset a0 a0).mp h)
        have h1 := card_le_card hsub; rw [card_insert_of_notMem han, H.card_neighborFinset_eq_degree, induce_deg_eq_inter_c1] at h1
        have := hCb_min a0.1 a0.2; omega
      have hC1_4 := hcomp_ge4 C1 hC1_ne hC1_cl
      have hC2_4 := hcomp_ge4 (Finset.univ \ C1) hC1_ne_univ hC2_cl
      have hsum9 : C1.card + (Finset.univ \ C1).card = 9 := by
        have := card_sdiff_add_card_inter Finset.univ C1
        rw [univ_inter, card_univ, hcardC] at this; omega
      have h_from_K4 : ∀ K B : Finset (Cb : Set V), K.card = 4 → B.card = 5 → Disjoint K B →
          (∀ x ∈ K, ∀ y : (Cb : Set V), H.Adj x y → y ∈ K) →
          (∀ x ∈ B, ∀ y : (Cb : Set V), H.Adj x y → y ∈ B) →
          ∃ Db ⊆ insert u Cb, u ∈ Db ∧ (Db ∩ G.neighborFinset z).Nonempty ∧ Db.card ≤ 5 ∧
            IsConnectedSet G Db ∧ ∀ v ∈ Cb, v ∈ Db ∨ ∃ d ∈ Db, G.Adj d v := by
        intro K B hK4 hB5 hdjKB hKcl hBcl
        have hK_deg3 : ∀ x ∈ K, (G.neighborFinset x.1 ∩ Cb).card = 3 := fun x hx => by
          have hsub : H.neighborFinset x ⊆ K.erase x := fun y hy =>
            mem_erase.mpr ⟨(H.ne_of_adj ((H.mem_neighborFinset x y).mp hy)).symm, hKcl x hx y ((H.mem_neighborFinset x y).mp hy)⟩
          have h1 := (card_le_card hsub).trans (by rw [card_erase_of_mem hx, hK4])
          rw [H.card_neighborFinset_eq_degree, induce_deg_eq_inter_c1] at h1
          have := hCb_min x.1 x.2; omega
        have hK_sub_Zb : K.image Subtype.val ⊆ Zb := fun v hv => by
          obtain ⟨x, hxK, rfl⟩ := mem_image.mp hv; exact (hdeg3_inZU x.1 x.2 (hK_deg3 x hxK)).1
        have hZb_eq : Zb = K.image Subtype.val := (eq_of_subset_of_card_le hK_sub_Zb (by
          rw [card_image_of_injective _ Subtype.val_injective, hK4]; exact hZb_le4)).symm
        have hB_nZ : ∀ b ∈ B, ¬ G.Adj z b.1 := fun b hb hzb' => by
          have hbZ : b.1 ∈ Zb := mem_inter.mpr ⟨(G.mem_neighborFinset z b.1).mpr hzb', b.2⟩
          rw [hZb_eq] at hbZ; obtain ⟨x, hxK, hxb⟩ := mem_image.mp hbZ
          exact (Finset.disjoint_left.mp hdjKB) hxK (Subtype.ext hxb ▸ hb)
        have hB_u : ∃ b0 ∈ B, G.Adj u b0.1 := by
          by_contra hno; push Not at hno
          obtain ⟨b1, hb1⟩ := card_pos.mp (by omega : 0 < B.card)
          obtain ⟨W⟩ := hConn u b1.1
          have hmemB : ∀ {a b : V} (W' : G.Walk a b), a ∉ B.image Subtype.val → b ∈ B.image Subtype.val → False := by
            intro a b W'
            induction W' with
            | nil => intro ha hb; exact ha hb
            | @cons x y c hxy _ ih =>
              intro hx hy
              by_cases hyB : y ∈ B.image Subtype.val
              · obtain ⟨by_, hbyB, hy_eq⟩ := mem_image.mp hyB
                have hxy' : G.Adj x by_.1 := hy_eq ▸ hxy
                by_cases hxz : x = z; exact hB_nZ by_ hbyB (hxz ▸ hxy')
                by_cases hxu : x = u; exact hno by_ hbyB (hxu ▸ hxy')
                rcases hp x hxz hxu with hxCa | hxCb
                · exact hnab x hxCa by_.1 by_.2 hxy'
                · have hx_in_B : (⟨x, hxCb⟩ : (Cb : Set V)) ∈ B := hBcl by_ hbyB ⟨x, hxCb⟩ hxy'.symm
                  exact hx (mem_image.mpr ⟨⟨x, hxCb⟩, hx_in_B, rfl⟩)
              · exact ih hyB hy
          exact hmemB W (fun h => by obtain ⟨x, _, hxu⟩ := mem_image.mp h; exact hub (hxu ▸ x.2)) (mem_image.mpr ⟨b1, hb1, rfl⟩)
        obtain ⟨b0, hb0B, hub0⟩ := hB_u
        obtain ⟨k0, hk0K⟩ := card_pos.mp (by omega : 0 < K.card)
        have huk0 : G.Adj u k0.1 := (hdeg3_inZU k0.1 k0.2 (hK_deg3 k0 hk0K)).2
        have hk0Z : k0.1 ∈ G.neighborFinset z := (mem_inter.mp (hdeg3_inZU k0.1 k0.2 (hK_deg3 k0 hk0K)).1).1
        have hK_full : ∀ x ∈ K, x ≠ k0 → G.Adj k0.1 x.1 := fun x hx hxk => by
          have hsub : H.neighborFinset k0 ⊆ K.erase k0 := fun y hy =>
            mem_erase.mpr ⟨(H.ne_of_adj ((H.mem_neighborFinset k0 y).mp hy)).symm, hKcl k0 hk0K y ((H.mem_neighborFinset k0 y).mp hy)⟩
          have h1 : (K.erase k0).card ≤ (H.neighborFinset k0).card := by
            rw [card_erase_of_mem hk0K, hK4, H.card_neighborFinset_eq_degree, induce_deg_eq_inter_c1, hK_deg3 k0 hk0K]
          have heq := eq_of_subset_of_card_le hsub h1
          exact (H.mem_neighborFinset k0 x).mp (heq ▸ mem_erase.mpr ⟨hxk, hx⟩)
        have hB_full : ∀ x ∈ B, x ≠ b0 → G.Adj b0.1 x.1 := fun x hx hxb => by
          have hsub : H.neighborFinset b0 ⊆ B.erase b0 := fun y hy =>
            mem_erase.mpr ⟨(H.ne_of_adj ((H.mem_neighborFinset b0 y).mp hy)).symm, hBcl b0 hb0B y ((H.mem_neighborFinset b0 y).mp hy)⟩
          have h1 : (B.erase b0).card ≤ (H.neighborFinset b0).card := by
            rw [card_erase_of_mem hb0B, hB5, H.card_neighborFinset_eq_degree, induce_deg_eq_inter_c1]
            exact hCb_deg4_nZ b0.1 (mem_sdiff.mpr ⟨b0.2, fun h => hB_nZ b0 hb0B ((G.mem_neighborFinset z b0.1).mp h)⟩)
          have heq := eq_of_subset_of_card_le hsub h1
          exact (H.mem_neighborFinset b0 x).mp (heq ▸ mem_erase.mpr ⟨hxb, hx⟩)
        let Db : Finset V := {u, k0.1, b0.1}
        have hDb_sub : Db ⊆ insert u Cb :=
          insert_subset (mem_insert_self _ _) (insert_subset (mem_insert_of_mem k0.2) (singleton_subset_iff.mpr (mem_insert_of_mem b0.2)))
        have hDb_conn : IsConnectedSet G Db := by
          have hpair : IsConnectedSet G ({u, b0.1} : Finset V) := isConnectedSet_pair_s5 G hub0
          have heq : Db = insert k0.1 ({u, b0.1} : Finset V) := by
            ext x; simp only [Db, mem_insert, mem_singleton]; tauto
          rw [heq]; exact isConnectedSet_insert_of_adj G hpair (mem_insert_self u _) huk0.symm
        have hDb_card : Db.card ≤ 5 :=
          (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ (by rw [card_singleton]; omega))))
        have hDb_dom : ∀ v ∈ Cb, v ∈ Db ∨ ∃ d ∈ Db, G.Adj d v := fun v hv => by
          have hKB_univ : K ∪ B = Finset.univ := eq_of_subset_of_card_le (subset_univ _) (by
            rw [card_union_of_disjoint hdjKB, hK4, hB5, card_univ, hcardC])
          have hvKB : (⟨v, hv⟩ : (Cb : Set V)) ∈ K ∪ B := hKB_univ ▸ mem_univ _
          rcases mem_union.mp hvKB with hvK | hvB
          · by_cases hvk : (⟨v, hv⟩ : (Cb : Set V)) = k0
            · have hvk' : v = k0.1 := congrArg Subtype.val hvk; exact Or.inl (by rw [hvk']; exact mem_insert_of_mem (mem_insert_self _ _))
            · exact Or.inr ⟨k0.1, mem_insert_of_mem (mem_insert_self _ _), hK_full ⟨v, hv⟩ hvK hvk⟩
          · by_cases hvb : (⟨v, hv⟩ : (Cb : Set V)) = b0
            · have hvb' : v = b0.1 := congrArg Subtype.val hvb; exact Or.inl (by rw [hvb']; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
            · exact Or.inr ⟨b0.1, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)), hB_full ⟨v, hv⟩ hvB hvb⟩
        exact ⟨Db, hDb_sub, mem_insert_self _ _, ⟨k0.1, mem_inter.mpr ⟨mem_insert_of_mem (mem_insert_self _ _), hk0Z⟩⟩,
          hDb_card, hDb_conn, hDb_dom⟩
      by_cases hC1_4eq : C1.card = 4
      · exact h_from_K4 C1 (Finset.univ \ C1) hC1_4eq (by omega) disjoint_sdiff_self_right hC1_cl hC2_cl
      · have hC2_4eq : (Finset.univ \ C1).card = 4 := by omega
        exact h_from_K4 (Finset.univ \ C1) C1 hC2_4eq (by omega) disjoint_sdiff_self_left hC2_cl hC1_cl
  · -- `∀ v ∈ Cb, 4 ≤ deg_Cb(v)`!
    push Not at hdeg3_ex
    have hdeg4 : ∀ v ∈ Cb, 4 ≤ (G.neighborFinset v ∩ Cb).card := fun v hv => by
      have := hCb_min v hv; have := hdeg3_ex v hv; omega
    have hCb_conn : (G.induce (Cb : Set V)).Connected := by
      let H := G.induce (Cb : Set V)
      have hcardC : Fintype.card (Cb : Set V) = 9 := (Fintype.card_coe Cb).trans hCb9
      haveI : Nonempty (Cb : Set V) := Fintype.card_pos_iff.mp (by rw [hcardC]; omega)
      obtain ⟨v0⟩ := ‹Nonempty (Cb : Set V)›
      let K := Finset.univ.filter (fun w : (Cb : Set V) => H.Reachable v0 w)
      have hcomp5 : ∀ A : Finset (Cb : Set V), A.Nonempty →
          (∀ x ∈ A, ∀ y : (Cb : Set V), H.Adj x y → y ∈ A) → 5 ≤ A.card := fun A ⟨a0, ha0⟩ hcl => by
        have hsub : insert a0 (H.neighborFinset a0) ⊆ A := fun t ht => by
          rcases mem_insert.mp ht with rfl | ht'; exact ha0
          exact hcl a0 ha0 t ((H.mem_neighborFinset a0 t).mp ht')
        have han : a0 ∉ H.neighborFinset a0 := fun h => H.irrefl ((H.mem_neighborFinset a0 a0).mp h)
        have h1 := card_le_card hsub; rw [card_insert_of_notMem han, H.card_neighborFinset_eq_degree, induce_deg_eq_inter_c1] at h1
        have := hdeg4 a0.1 a0.2; omega
      by_contra hnc
      have hK_ne : K.Nonempty := ⟨v0, mem_filter.mpr ⟨mem_univ _, Reachable.refl _⟩⟩
      have hKc_ne : (Finset.univ \ K).Nonempty := by
        by_contra he; rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at he
        exact hnc (SimpleGraph.Connected.mk fun a b =>
          (mem_filter.mp (he (mem_univ a))).2.symm.trans (mem_filter.mp (he (mem_univ b))).2)
      have h1 := hcomp5 K hK_ne fun x hx y hxy => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.trans hxy.reachable⟩
      have h2 := hcomp5 (Finset.univ \ K) hKc_ne fun x hx y hxy =>
        mem_sdiff.mpr ⟨mem_univ _, fun hy => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2.trans hxy.symm.reachable⟩)⟩
      have hsum : K.card + (Finset.univ \ K).card = 9 := by
        have := card_sdiff_add_card_inter Finset.univ K
        rw [univ_inter, card_univ, hcardC] at this; omega
      omega
    have hdeg5' : ∀ v ∈ Cb \ (Ub ∪ Zb), 5 ≤ (G.neighborFinset v ∩ Cb).card := fun v hv => by
      have hvC := (mem_sdiff.mp hv).1; have hvn := (mem_sdiff.mp hv).2
      exact hCb_deg5 v (mem_sdiff.mpr ⟨hvC, fun h => by
        rcases mem_union.mp h with hz | hu
        · exact hvn (mem_union_right _ (mem_inter.mpr ⟨hz, hvC⟩))
        · exact hvn (mem_union_left _ (mem_inter.mpr ⟨hu, hvC⟩))⟩)
    obtain ⟨⟨Db, h1, h2, h3, h4, h5, h6⟩, _⟩ :=
      nine_cds_from_hub_s5 G Cb Ub Zb u hub hCb9 hCb_conn inter_subset_right
        (fun w hw => (G.mem_neighborFinset u w).mp (mem_inter.mp hw).1)
        inter_subset_right hZb_le4 hdeg4 hdeg5' hUb_ne
    by_cases hDZ : (Db ∩ G.neighborFinset z).Nonempty
    · exact ⟨Db, h1, h2, hDZ, h3, h4, h5⟩
    · have hDb4 : Db.card ≤ 4 := by
        by_contra hge5
        have h5' : Db.card = 5 := by omega
        obtain ⟨w, hw⟩ := h6 ⟨hZb_ne, h5'⟩
        exact hDZ ⟨w, mem_inter.mpr ⟨(mem_inter.mp hw).1, (mem_inter.mp (mem_inter.mp hw).2).1⟩⟩
      obtain ⟨zb, hzbZ⟩ := hZb_ne
      have hzbC := (mem_inter.mp hzbZ).2
      have hzb_adj : zb ∈ Db ∨ ∃ d ∈ Db, G.Adj d zb := h5 zb hzbC
      have hDb'_conn : IsConnectedSet G (insert zb Db) := by
        rcases hzb_adj with h | ⟨d, hd, hdz⟩
        · rwa [insert_eq_of_mem h]
        · exact isConnectedSet_insert_of_adj G h4 hd hdz.symm
      exact ⟨insert zb Db, insert_subset (mem_insert_of_mem hzbC) h1, mem_insert_of_mem h2,
        ⟨zb, mem_inter.mpr ⟨mem_insert_self _ _, (mem_inter.mp hzbZ).1⟩⟩,
        (card_insert_le _ _).trans (by omega), hDb'_conn,
        fun v hv => by rcases h5 v hv with h | ⟨d, hd, hdv⟩; exact Or.inl (mem_insert_of_mem h); exact Or.inr ⟨d, mem_insert_of_mem hd, hdv⟩⟩

/-! ## 2. Connectivity & `Ca = 5, 6, 7` Closures -/

private lemma conn_exists_edge_c1 (G : SimpleGraph V) (hConn : G.Connected)
    (A : Finset V) (hAne : A.Nonempty) (hAsub : (Finset.univ \ A).Nonempty) :
    ∃ a ∈ A, ∃ b ∈ Finset.univ \ A, G.Adj a b := by
  by_contra hno; push Not at hno
  obtain ⟨a0, ha0⟩ := hAne; obtain ⟨b0, hb0⟩ := hAsub
  obtain ⟨W⟩ := hConn a0 b0
  suffices ∀ {x y : V} (W' : G.Walk x y), x ∈ A → y ∉ A → False from
    this W ha0 (mem_sdiff.mp hb0).2
  intro x y W'
  induction W' with
  | nil => intro hx hy; exact hy hx
  | @cons x y c hxy _ ih =>
    intro hx hc
    by_cases hyA : y ∈ A
    · exact ih hyA hc
    · exact hno x hx y (mem_sdiff.mpr ⟨mem_univ _, hyA⟩) hxy

private lemma fibre_conn_facts_c1 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z u : V) (huz : u ≠ z)
    (Ca Cb : Finset V) (hza : z ∉ Ca) (hzb : z ∉ Cb) (hua : u ∉ Ca) (hub : u ∉ Cb)
    (hdj : Disjoint Ca Cb) (hp : ∀ v : V, v ≠ z → v ≠ u → v ∈ Ca ∨ v ∈ Cb)
    (hnab : ∀ a ∈ Ca, ∀ b ∈ Cb, ¬ G.Adj a b)
    (hCa_ne : Ca.Nonempty) (hCb_ne : Cb.Nonempty) :
    ((G.neighborFinset z ∩ Ca).Nonempty ∨ (G.neighborFinset u ∩ Ca).Nonempty) ∧
    ((G.neighborFinset z ∩ Cb).Nonempty ∨ (G.neighborFinset u ∩ Cb).Nonempty) ∧
    (¬ (G.neighborFinset z ∩ Ca).Nonempty → ¬ (G.neighborFinset z ∩ Cb).Nonempty → G.Adj z u) ∧
    (¬ (G.neighborFinset z ∩ Ca).Nonempty → ¬ (G.neighborFinset u ∩ Cb).Nonempty →
      G.Adj z u ∧ (G.neighborFinset z ∩ Cb).Nonempty) := by
  have h1 : (G.neighborFinset z ∩ Ca).Nonempty ∨ (G.neighborFinset u ∩ Ca).Nonempty := by
    obtain ⟨a, haC, b, hbS, hab⟩ := conn_exists_edge_c1 G hConn Ca hCa_ne ⟨z, mem_sdiff.mpr ⟨mem_univ _, hza⟩⟩
    have hbn := (mem_sdiff.mp hbS).2
    by_cases hbz : b = z
    · exact Or.inl ⟨a, mem_inter.mpr ⟨(G.mem_neighborFinset z a).mpr (hbz ▸ hab).symm, haC⟩⟩
    · by_cases hbu : b = u
      · exact Or.inr ⟨a, mem_inter.mpr ⟨(G.mem_neighborFinset u a).mpr (hbu ▸ hab).symm, haC⟩⟩
      · rcases hp b hbz hbu with hbA | hbB
        · exact absurd hbA hbn
        · exact absurd hab (hnab a haC b hbB)
  have h2 : (G.neighborFinset z ∩ Cb).Nonempty ∨ (G.neighborFinset u ∩ Cb).Nonempty := by
    obtain ⟨b, hbC, a, haS, hba⟩ := conn_exists_edge_c1 G hConn Cb hCb_ne ⟨z, mem_sdiff.mpr ⟨mem_univ _, hzb⟩⟩
    have han := (mem_sdiff.mp haS).2
    by_cases haz : a = z
    · exact Or.inl ⟨b, mem_inter.mpr ⟨(G.mem_neighborFinset z b).mpr (haz ▸ hba).symm, hbC⟩⟩
    · by_cases hau : a = u
      · exact Or.inr ⟨b, mem_inter.mpr ⟨(G.mem_neighborFinset u b).mpr (hau ▸ hba).symm, hbC⟩⟩
      · rcases hp a haz hau with haA | haB
        · exact absurd hba.symm (hnab a haA b hbC)
        · exact absurd haB han
  have h3 : ¬ (G.neighborFinset z ∩ Ca).Nonempty → ¬ (G.neighborFinset z ∩ Cb).Nonempty → G.Adj z u := by
    intro hna hnb
    obtain ⟨x, hxS, y, hyS, hxy⟩ := conn_exists_edge_c1 G hConn {z} ⟨z, mem_singleton_self z⟩
      ⟨u, mem_sdiff.mpr ⟨mem_univ _, fun h => huz (mem_singleton.mp h)⟩⟩
    rw [mem_singleton.mp hxS] at hxy
    have hyn : y ≠ z := fun h => (mem_sdiff.mp hyS).2 (mem_singleton.mpr h)
    by_cases hyu : y = u; exact hyu ▸ hxy
    rcases hp y hyn hyu with hyA | hyB
    · exact absurd ⟨y, mem_inter.mpr ⟨(G.mem_neighborFinset z y).mpr hxy, hyA⟩⟩ hna
    · exact absurd ⟨y, mem_inter.mpr ⟨(G.mem_neighborFinset z y).mpr hxy, hyB⟩⟩ hnb
  have h4 : ¬ (G.neighborFinset z ∩ Ca).Nonempty → ¬ (G.neighborFinset u ∩ Cb).Nonempty →
      G.Adj z u ∧ (G.neighborFinset z ∩ Cb).Nonempty := by
    intro hna hnb
    have hzb' : (G.neighborFinset z ∩ Cb).Nonempty := h2.resolve_right hnb
    refine ⟨?_, hzb'⟩
    obtain ⟨x, hxA, y, hyS, hxy⟩ := conn_exists_edge_c1 G hConn (insert u Ca)
      ⟨u, mem_insert_self _ _⟩ ⟨z, mem_sdiff.mpr ⟨mem_univ _, fun h => by
        rcases mem_insert.mp h with h1 | h2'; exact huz.symm h1; exact hza h2'⟩⟩
    have hyn := (mem_sdiff.mp hyS).2
    have hyz_or : y = z := by
      by_contra hynz
      have hynu : y ≠ u := fun h => hyn (h ▸ mem_insert_self _ _)
      rcases hp y hynz hynu with hyC | hyB
      · exact hyn (mem_insert_of_mem hyC)
      · rcases mem_insert.mp hxA with hxu | hxC
        · exact hnb ⟨y, mem_inter.mpr ⟨(G.mem_neighborFinset u y).mpr (hxu ▸ hxy), hyB⟩⟩
        · exact hnab x hxC y hyB hxy
    rw [hyz_or] at hxy
    rcases mem_insert.mp hxA with hxu | hxC
    · exact (hxu ▸ hxy).symm
    · exact absurd ⟨x, mem_inter.mpr ⟨(G.mem_neighborFinset z x).mpr hxy.symm, hxC⟩⟩ hna
  exact ⟨h1, h2, h3, h4⟩

private lemma six_zb_eq_ub_singleton_cds_c1 (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) (C : Finset V) (huC : u ∉ C) (hC6 : C.card = 6)
    (w : V) (hwC : w ∈ C) (huw : G.Adj u w)
    (hdeg5 : ∀ v ∈ C, v ≠ w → 5 ≤ (G.neighborFinset v ∩ C).card) :
    ∃ D ⊆ insert u C, u ∈ D ∧ w ∈ D ∧ D.card ≤ 2 ∧ IsConnectedSet G D ∧
      ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
  refine ⟨{u, w}, insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr (mem_insert_of_mem hwC)),
    mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self _),
    (card_insert_le _ _).trans (by rw [card_singleton]), isConnectedSet_pair_s5 G huw, fun v hv => ?_⟩
  by_cases hvw : v = w; exact Or.inl (by rw [hvw]; exact mem_insert_of_mem (mem_singleton_self _))
  have hsub : G.neighborFinset v ∩ C ⊆ C.erase v := fun t ht =>
    mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset v t).mp (mem_inter.mp ht).1)).symm, (mem_inter.mp ht).2⟩
  have h1 := eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hv, hC6]; exact hdeg5 v hv hvw)
  have hwin : w ∈ G.neighborFinset v ∩ C := h1.symm ▸ mem_erase.mpr ⟨Ne.symm hvw, hwC⟩
  exact Or.inr ⟨w, mem_insert_of_mem (mem_singleton_self _), ((G.mem_neighborFinset v w).mp (mem_inter.mp hwin).1).symm⟩

private lemma seven_zb_eq_ub_singleton_cds_c1 (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) (C : Finset V) (huC : u ∉ C) (hC7 : C.card = 7)
    (w : V) (hwC : w ∈ C) (huw : G.Adj u w) (hmin3 : 3 ≤ (G.neighborFinset w ∩ C).card)
    (hdeg5 : ∀ v ∈ C, v ≠ w → 5 ≤ (G.neighborFinset v ∩ C).card) :
    ∃ D ⊆ insert u C, u ∈ D ∧ w ∈ D ∧ D.card ≤ 3 ∧ IsConnectedSet G D ∧
      ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
  obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset w ∩ C).card)
  have hxC := (mem_inter.mp hx).2; have hwx := (G.mem_neighborFinset w x).mp (mem_inter.mp hx).1
  have hxw : x ≠ w := (G.ne_of_adj hwx).symm
  let D : Finset V := {u, w, x}
  refine ⟨D, insert_subset (mem_insert_self _ _) (insert_subset (mem_insert_of_mem hwC) (singleton_subset_iff.mpr (mem_insert_of_mem hxC))),
    mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _),
    (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton]))),
    isConnectedSet_insert_of_adj G (isConnectedSet_pair_s5 G hwx) (mem_insert_self w _) huw, fun v hv => ?_⟩
  by_cases hvw : v = w; exact Or.inl (by rw [hvw]; exact mem_insert_of_mem (mem_insert_self _ _))
  by_cases hvx : v = x; exact Or.inl (by rw [hvx]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
  by_cases hadj_x : G.Adj x v
  · exact Or.inr ⟨x, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)), hadj_x⟩
  · have hsub : G.neighborFinset v ∩ C ⊆ (C.erase v).erase x := fun t ht =>
      mem_erase.mpr ⟨fun htx => hadj_x (htx ▸ ((G.mem_neighborFinset v t).mp (mem_inter.mp ht).1).symm),
        mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset v t).mp (mem_inter.mp ht).1)).symm, (mem_inter.mp ht).2⟩⟩
    have hx_in : x ∈ C.erase v := mem_erase.mpr ⟨Ne.symm hvx, hxC⟩
    have h1 := eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hx_in, card_erase_of_mem hv, hC7]; exact hdeg5 v hv hvw)
    have hwin : w ∈ G.neighborFinset v ∩ C := h1.symm ▸ mem_erase.mpr ⟨hxw.symm, mem_erase.mpr ⟨Ne.symm hvw, hwC⟩⟩
    exact Or.inr ⟨w, mem_insert_of_mem (mem_insert_self _ _), ((G.mem_neighborFinset v w).mp (mem_inter.mp hwin).1).symm⟩

private lemma six_ub_ge3_cds_c1 (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) (C : Finset V) (huC : u ∉ C) (hC6 : C.card = 6)
    (hUb3 : 3 ≤ (G.neighborFinset u ∩ C).card)
    (hdeg4_nU : ∀ v ∈ C \ G.neighborFinset u, 4 ≤ (G.neighborFinset v ∩ C).card) :
    ∃ D ⊆ insert u C, u ∈ D ∧ D.card ≤ 3 ∧ IsConnectedSet G D ∧
      ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
  classical
  let Ub := G.neighborFinset u ∩ C; let M := C \ Ub
  have hUb_sub : Ub ⊆ C := inter_subset_right
  have hM_le3 : M.card ≤ 3 := by
    have := card_sdiff_of_subset hUb_sub; change M.card = C.card - Ub.card at this
    have : Ub.card = (G.neighborFinset u ∩ C).card := rfl; omega
  have hconn : ∀ S ⊆ Ub, S.card ≤ 2 → (∀ m ∈ M, ∃ s ∈ S, G.Adj s m) →
      ∃ D ⊆ insert u C, u ∈ D ∧ D.card ≤ 3 ∧ IsConnectedSet G D ∧
        ∀ v ∈ C, v ∈ D ∨ ∃ d ∈ D, G.Adj d v := fun S hSU hS2 hSdom => by
    refine ⟨insert u S, insert_subset (mem_insert_self _ _) (fun x hx => mem_insert_of_mem (hUb_sub (hSU hx))),
      mem_insert_self _ _, (card_insert_le _ _).trans (by omega), ⟨⟨u, mem_insert_self _ _⟩, fun x hx y hy => ?_⟩, fun v hv => ?_⟩
    · have hru : ∀ w ∈ insert u S, ReachIn G (insert u S) w u := fun w hw => by
        rcases mem_insert.mp hw with rfl | hwS; exact reachIn_refl (mem_insert_self _ _)
        exact ⟨Walk.cons ((G.mem_neighborFinset u w).mp (mem_inter.mp (hSU hwS)).1).symm Walk.nil, fun t ht => by
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false] at ht
          rcases ht with rfl | rfl; exact mem_insert_of_mem hwS; exact mem_insert_self _ _⟩
      exact reachIn_trans (hru x hx) (reachIn_symm (hru y hy))
    · by_cases hvU : v ∈ Ub
      · exact Or.inr ⟨u, mem_insert_self _ _, (G.mem_neighborFinset u v).mp (mem_inter.mp hvU).1⟩
      · obtain ⟨s, hs, hsv⟩ := hSdom v (mem_sdiff.mpr ⟨hv, hvU⟩)
        exact Or.inr ⟨s, mem_insert_of_mem hs, hsv⟩
  have hm_to_U' : ∀ m ∈ M, 2 ≤ (G.neighborFinset m ∩ Ub).card := fun m hm => by
    have hmC := (mem_sdiff.mp hm).1
    have hsub : G.neighborFinset m ∩ C ⊆ M.erase m ∪ (G.neighborFinset m ∩ Ub) := fun t ht => by
      by_cases htU : t ∈ Ub; exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htU⟩)
      exact mem_union_left _ (mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset m t).mp (mem_inter.mp ht).1)).symm, mem_sdiff.mpr ⟨(mem_inter.mp ht).2, htU⟩⟩)
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_erase_of_mem hm] at h1
    have h4 := hdeg4_nU m (mem_sdiff.mpr ⟨hmC, fun h => (mem_sdiff.mp hm).2 (mem_inter.mpr ⟨h, hmC⟩)⟩)
    have hMe : M.card - 1 ≤ 2 := by omega
    have := card_le_card (erase_subset m M); omega
  by_cases hM2 : M.card ≤ 2
  · have hm_one : ∀ m ∈ M, ∃ x ∈ Ub, G.Adj x m := fun m hm => by
      obtain ⟨x, hx⟩ := card_pos.mp (by have := hm_to_U' m hm; omega : 0 < (G.neighborFinset m ∩ Ub).card)
      exact ⟨x, (mem_inter.mp hx).2, ((G.mem_neighborFinset m x).mp (mem_inter.mp hx).1).symm⟩
    let S := M.attach.image (fun m => (hm_one m.1 m.2).choose)
    exact hconn S (fun x hx => by obtain ⟨m, _, rfl⟩ := mem_image.mp hx; exact (hm_one m.1 m.2).choose_spec.1)
      ((card_image_le).trans (by rw [card_attach]; exact hM2)) fun m hm =>
      ⟨(hm_one m hm).choose, mem_image.mpr ⟨⟨m, hm⟩, mem_attach _ _, rfl⟩, (hm_one m hm).choose_spec.2⟩
  · have hM3 : M.card = 3 := by omega
    have hU3 : Ub.card = 3 := by
      have := card_sdiff_of_subset hUb_sub; change M.card = C.card - Ub.card at this; omega
    obtain ⟨m1, m2, m3, hm12, hm13, hm23, hm_eq⟩ := card_eq_three.mp hM3
    have hm1M := hm_eq ▸ mem_insert_self _ _
    have hm2M := hm_eq ▸ mem_insert_of_mem (mem_insert_self _ _)
    have hm3M := hm_eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
    have hinter : (G.neighborFinset m1 ∩ Ub ∩ (G.neighborFinset m2 ∩ Ub)).Nonempty := by
      have h1 := card_union_add_card_inter (G.neighborFinset m1 ∩ Ub) (G.neighborFinset m2 ∩ Ub)
      have h2 := card_le_card (union_subset inter_subset_right inter_subset_right :
        G.neighborFinset m1 ∩ Ub ∪ G.neighborFinset m2 ∩ Ub ⊆ Ub)
      have h3 := hm_to_U' m1 hm1M; have h4 := hm_to_U' m2 hm2M; exact card_pos.mp (by omega)
    obtain ⟨u1, hu1⟩ := hinter
    have hu1U := (mem_inter.mp (mem_inter.mp hu1).1).2
    have hu1_1 : G.Adj u1 m1 := ((G.mem_neighborFinset m1 u1).mp (mem_inter.mp (mem_inter.mp hu1).1).1).symm
    have hu1_2 : G.Adj u1 m2 := ((G.mem_neighborFinset m2 u1).mp (mem_inter.mp (mem_inter.mp hu1).2).1).symm
    obtain ⟨u2, hu2⟩ := card_pos.mp (by have := hm_to_U' m3 hm3M; omega : 0 < (G.neighborFinset m3 ∩ Ub).card)
    have hu2U := (mem_inter.mp hu2).2
    have hu2_3 : G.Adj u2 m3 := ((G.mem_neighborFinset m3 u2).mp (mem_inter.mp hu2).1).symm
    exact hconn {u1, u2} (insert_subset hu1U (singleton_subset_iff.mpr hu2U))
      ((card_insert_le _ _).trans (Nat.succ_le_succ (card_singleton _).le)) fun m' hm' => by
        rw [hm_eq] at hm'; rcases mem_insert.mp hm' with hm'1 | hm'23
        · rw [hm'1]; exact ⟨u1, mem_insert_self _ _, hu1_1⟩
        · rcases mem_insert.mp hm'23 with hm'2 | hm'3
          · rw [hm'2]; exact ⟨u1, mem_insert_self _ _, hu1_2⟩
          · rw [mem_singleton.mp hm'3]; exact ⟨u2, mem_insert_of_mem (mem_singleton_self _), hu2_3⟩

private lemma isDomSet_of_mem_or_adj_c1 (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V)
    (h : ∀ v : V, v ∈ D ∨ ∃ d ∈ D, G.Adj d v) : IsDomSet G D := fun v => by
  rcases h v with hv | ⟨d, hd, hdv⟩
  · exact ⟨v, hv, mem_insert_self _ _⟩
  · exact ⟨d, hd, mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hdv.symm)⟩

private lemma isConnectedSet_union_shared_c1' (G : SimpleGraph V) {D1 D2 : Finset V} {u : V}
    (hD1 : IsConnectedSet G D1) (hD2 : IsConnectedSet G D2) (hu1 : u ∈ D1) (hu2 : u ∈ D2) :
    IsConnectedSet G (D1 ∪ D2) := by
  refine ⟨⟨u, mem_union_left _ hu1⟩, fun x hx y hy => ?_⟩
  have hru : ∀ w ∈ D1 ∪ D2, ReachIn G (D1 ∪ D2) w u := fun w hw => by
    rcases mem_union.mp hw with h1 | h2
    · exact reachIn_mono subset_union_left (hD1.2 w h1 u hu1)
    · exact reachIn_mono subset_union_right (hD2.2 w h2 u hu2)
  exact reachIn_trans (hru x hx) (reachIn_symm (hru y hy))

private lemma nine_cds_ub_ge5_z_le3_c1 (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) (C Zb : Finset V) (huC : u ∉ C) (hC9 : C.card = 9)
    (hZb_sub : Zb ⊆ C) (hZb_ne : Zb.Nonempty) (hZb_le3 : Zb.card ≤ 3)
    (hUb_ge5 : 5 ≤ (G.neighborFinset u ∩ C).card)
    (hdeg3 : ∀ v ∈ C, 3 ≤ (G.neighborFinset v ∩ C).card)
    (hdeg4_nZ : ∀ v ∈ C \ Zb, 4 ≤ (G.neighborFinset v ∩ C).card)
    (hdeg4_nU : ∀ v ∈ C \ (G.neighborFinset u ∩ C), 4 ≤ (G.neighborFinset v ∩ C).card)
    (hdeg5 : ∀ v ∈ C \ (Zb ∪ (G.neighborFinset u ∩ C)), 5 ≤ (G.neighborFinset v ∩ C).card) :
    ∃ Db ⊆ insert u C, u ∈ Db ∧ (Db ∩ Zb).Nonempty ∧ Db.card ≤ 4 ∧ IsConnectedSet G Db ∧
      ∀ v ∈ C, v ∈ Db ∨ ∃ d ∈ Db, G.Adj d v := by
  classical
  let Ub := G.neighborFinset u ∩ C
  have hUb_sub : Ub ⊆ C := inter_subset_right
  let M := C \ Ub
  have hM_le4 : M.card ≤ 4 := by
    have := card_sdiff_of_subset hUb_sub; change M.card = C.card - Ub.card at this
    have : Ub.card = (G.neighborFinset u ∩ C).card := rfl; omega
  by_cases hZU : ∃ w0 ∈ Zb, w0 ∈ G.neighborFinset u ∩ C
  · obtain ⟨w0, hw0Z, hw0U⟩ := hZU
    have hw0C := hZb_sub hw0Z
    have huw0 : G.Adj u w0 := (G.mem_neighborFinset u w0).mp (mem_inter.mp hw0U).1
    let M' := M \ (insert w0 (G.neighborFinset w0 ∩ C))
    have h_two_U : ∀ S ⊆ Ub, S.card ≤ 2 → (∀ m ∈ M', ∃ s ∈ S, G.Adj s m) →
        ∃ Db ⊆ insert u C, u ∈ Db ∧ (Db ∩ Zb).Nonempty ∧ Db.card ≤ 4 ∧ IsConnectedSet G Db ∧
          ∀ v ∈ C, v ∈ Db ∨ ∃ d ∈ Db, G.Adj d v := fun S hSU hS2 hSdom => by
      let Db := insert w0 (insert u S)
      have hDb_sub : Db ⊆ insert u C := insert_subset (mem_insert_of_mem hw0C)
        (insert_subset (mem_insert_self _ _) (fun x hx => mem_insert_of_mem (hUb_sub (hSU hx))))
      have hDb_card : Db.card ≤ 4 := by
        have h1 := card_insert_le w0 (insert u S); have h2 := card_insert_le u S
        dsimp only [Db]; omega
      have h_uS_conn : IsConnectedSet G (insert u S) := by
        refine ⟨⟨u, mem_insert_self _ _⟩, fun x hx y hy => ?_⟩
        have hru : ∀ w ∈ insert u S, ReachIn G (insert u S) w u := fun w hw => by
          rcases mem_insert.mp hw with rfl | hwS; exact reachIn_refl (mem_insert_self _ _)
          exact ⟨Walk.cons ((G.mem_neighborFinset u w).mp (mem_inter.mp (hSU hwS)).1).symm Walk.nil, fun t ht => by
            simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false] at ht
            rcases ht with rfl | rfl; exact mem_insert_of_mem hwS; exact mem_insert_self _ _⟩
        exact reachIn_trans (hru x hx) (reachIn_symm (hru y hy))
      have hDb_conn : IsConnectedSet G Db :=
        isConnectedSet_insert_of_adj G h_uS_conn (mem_insert_self _ _) huw0.symm
      have hDb_dom : ∀ v ∈ C, v ∈ Db ∨ ∃ d ∈ Db, G.Adj d v := fun v hv => by
        by_cases hvU : v ∈ Ub
        · exact Or.inr ⟨u, mem_insert_of_mem (mem_insert_self _ _), (G.mem_neighborFinset u v).mp (mem_inter.mp hvU).1⟩
        · by_cases hvw : v = w0
          · exact Or.inl (hvw ▸ mem_insert_self _ _)
          · by_cases hvw_adj : G.Adj w0 v
            · exact Or.inr ⟨w0, mem_insert_self _ _, hvw_adj⟩
            · obtain ⟨s, hs, hsv⟩ := hSdom v (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hv, hvU⟩, fun h => by
                rcases mem_insert.mp h with h1 | h2; exact hvw h1
                exact hvw_adj ((G.mem_neighborFinset w0 v).mp (mem_inter.mp h2).1)⟩)
              exact Or.inr ⟨s, mem_insert_of_mem (mem_insert_of_mem hs), hsv⟩
      exact ⟨Db, hDb_sub, mem_insert_of_mem (mem_insert_self _ _),
        ⟨w0, mem_inter.mpr ⟨mem_insert_self _ _, hw0Z⟩⟩, hDb_card, hDb_conn, hDb_dom⟩
    have hm_to_U : ∀ m ∈ M, 1 ≤ (G.neighborFinset m ∩ Ub).card := fun m hm => by
      have hmC := (mem_sdiff.mp hm).1
      have hsub : G.neighborFinset m ∩ C ⊆ M.erase m ∪ (G.neighborFinset m ∩ Ub) := fun t ht => by
        by_cases htU : t ∈ Ub; exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htU⟩)
        exact mem_union_left _ (mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset m t).mp (mem_inter.mp ht).1)).symm, mem_sdiff.mpr ⟨(mem_inter.mp ht).2, htU⟩⟩)
      have h1 := (card_le_card hsub).trans (card_union_le _ _)
      rw [card_erase_of_mem hm] at h1
      have h4 := hdeg4_nU m hm
      have := card_le_card (erase_subset m M); omega
    by_cases hM'2 : M'.card ≤ 2
    · have hm_one : ∀ m ∈ M', ∃ x ∈ Ub, G.Adj x m := fun m hm => by
        obtain ⟨x, hx⟩ := card_pos.mp (hm_to_U m (mem_sdiff.mp hm).1)
        exact ⟨x, (mem_inter.mp hx).2, ((G.mem_neighborFinset m x).mp (mem_inter.mp hx).1).symm⟩
      let S := M'.attach.image (fun m => (hm_one m.1 m.2).choose)
      exact h_two_U S (fun x hx => by obtain ⟨m, _, rfl⟩ := mem_image.mp hx; exact (hm_one m.1 m.2).choose_spec.1)
        ((card_image_le).trans (by rw [card_attach]; exact hM'2)) fun m hm =>
        ⟨(hm_one m hm).choose, mem_image.mpr ⟨⟨m, hm⟩, mem_attach _ _, rfl⟩, (hm_one m hm).choose_spec.2⟩
    · have hM'4 : M'.card ≤ 4 := (card_le_card sdiff_subset).trans hM_le4
      by_cases hex_dom : ∃ m0 ∈ M', ∀ m ∈ M', m ≠ m0 → G.Adj m0 m
      · obtain ⟨m0, hm0M', hm0_dom⟩ := hex_dom
        have hm0M := (mem_sdiff.mp hm0M').1; have hm0C := (mem_sdiff.mp hm0M).1
        obtain ⟨u1, hu1⟩ := card_pos.mp (hm_to_U m0 hm0M)
        have hu1U := (mem_inter.mp hu1).2
        have hm0u1 : G.Adj u1 m0 := ((G.mem_neighborFinset m0 u1).mp (mem_inter.mp hu1).1).symm
        let Db : Finset V := {w0, u, u1, m0}
        have hDb_sub : Db ⊆ insert u C := insert_subset (mem_insert_of_mem hw0C)
          (insert_subset (mem_insert_self _ _) (insert_subset (mem_insert_of_mem (hUb_sub hu1U)) (singleton_subset_iff.mpr (mem_insert_of_mem hm0C))))
        have hDb_card : Db.card ≤ 4 := by
          have h1 := card_insert_le w0 {u, u1, m0}; have h2 := card_insert_le u {u1, m0}; have h3 := card_insert_le u1 {m0}
          rw [card_singleton] at h3; dsimp only [Db]; omega
        have hDb_conn : IsConnectedSet G Db := by
          have h0' : IsConnectedSet G (insert u ({u1, m0} : Finset V)) :=
            isConnectedSet_insert_of_adj G (isConnectedSet_pair_s5 G hm0u1) (mem_insert_self u1 _) ((G.mem_neighborFinset u u1).mp (mem_inter.mp hu1U).1)
          exact isConnectedSet_insert_of_adj G h0' (mem_insert_self u _) huw0.symm
        have hDb_dom : ∀ v ∈ C, v ∈ Db ∨ ∃ d ∈ Db, G.Adj d v := fun v hv => by
          by_cases hvU : v ∈ Ub
          · exact Or.inr ⟨u, mem_insert_of_mem (mem_insert_self _ _), (G.mem_neighborFinset u v).mp (mem_inter.mp hvU).1⟩
          · by_cases hvw : v = w0; exact Or.inl (hvw ▸ mem_insert_self _ _)
            by_cases hvw_adj : G.Adj w0 v; exact Or.inr ⟨w0, mem_insert_self _ _, hvw_adj⟩
            have hvM' : v ∈ M' := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hv, hvU⟩, fun h => by
              rcases mem_insert.mp h with h1 | h2; exact hvw h1
              exact hvw_adj ((G.mem_neighborFinset w0 v).mp (mem_inter.mp h2).1)⟩
            by_cases hvm0 : v = m0; exact Or.inl (hvm0 ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
            exact Or.inr ⟨m0, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))), hm0_dom v hvM' hvm0⟩
        exact ⟨Db, hDb_sub, mem_insert_of_mem (mem_insert_self _ _), ⟨w0, mem_inter.mpr ⟨mem_insert_self _ _, hw0Z⟩⟩,
          hDb_card, hDb_conn, hDb_dom⟩
      · push Not at hex_dom
        have hm_nfull : ∀ m ∈ M', (G.neighborFinset m ∩ M').card ≤ M'.card - 2 := fun m hm => by
          obtain ⟨t, htM', htm, hnt⟩ := hex_dom m hm
          have hsub : G.neighborFinset m ∩ M' ⊆ (M'.erase m).erase t := fun x hx =>
            mem_erase.mpr ⟨fun hxt => hnt (hxt ▸ (G.mem_neighborFinset m x).mp (mem_inter.mp hx).1),
              mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset m x).mp (mem_inter.mp hx).1)).symm, (mem_inter.mp hx).2⟩⟩
          have ht_in : t ∈ M'.erase m := mem_erase.mpr ⟨htm, htM'⟩
          have h1 := card_le_card hsub; rw [card_erase_of_mem ht_in, card_erase_of_mem hm] at h1; omega
        by_cases hM'3 : M'.card = 3
        · have hm_U2 : ∀ m ∈ M', (2 ≤ (G.neighborFinset m ∩ Ub).card) ∧ (m ∉ Zb → 3 ≤ (G.neighborFinset m ∩ Ub).card) := fun m hm => by
            have hmM := (mem_sdiff.mp hm).1; have hmC := (mem_sdiff.mp hmM).1
            have hsub : G.neighborFinset m ∩ C ⊆ (G.neighborFinset m ∩ M') ∪ (M \ M') ∪ (G.neighborFinset m ∩ Ub) := fun t ht => by
              by_cases htU : t ∈ Ub; exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htU⟩)
              have htM : t ∈ M := mem_sdiff.mpr ⟨(mem_inter.mp ht).2, htU⟩
              by_cases htM' : t ∈ M'; exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htM'⟩))
              exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨htM, htM'⟩))
            have h1 := (card_le_card hsub).trans (card_union_le _ _)
            have h2 := card_union_le (G.neighborFinset m ∩ M') (M \ M')
            have h3 := card_sdiff_of_subset (sdiff_subset : M' ⊆ M)
            have hM'le : M'.card ≤ M.card := card_le_card sdiff_subset
            change (M \ M').card = M.card - M'.card at h3
            have h4 := hm_nfull m hm; have h5 := hdeg4_nU m hmM
            constructor; omega
            intro hmZ; have h6 := hdeg5 m (mem_sdiff.mpr ⟨hmC, fun h => by
              rcases mem_union.mp h with hz | hu; exact hmZ hz; exact (mem_sdiff.mp hmM).2 hu⟩); omega
          have hex_nZ : ∃ m1 ∈ M', m1 ∉ Zb ∨ Ub.card = 6 := by
            by_cases hU6 : Ub.card = 6
            · obtain ⟨m, hm⟩ := card_pos.mp (by omega : 0 < M'.card); exact ⟨m, hm, Or.inr hU6⟩
            · have hM4 : M.card = 4 := by
                have := card_sdiff_of_subset hUb_sub; change M.card = C.card - Ub.card at this
                have hM'le : M'.card ≤ M.card := card_le_card sdiff_subset
                have : Ub.card = (G.neighborFinset u ∩ C).card := rfl; omega
              have hnot : ¬ M' ⊆ Zb := fun hsub => by
                have hw_nM' : w0 ∉ M' := fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)
                have := card_le_card (insert_subset hw0Z hsub); rw [card_insert_of_notMem hw_nM', hM'3] at this; omega
              rw [subset_iff] at hnot; push Not at hnot; obtain ⟨m1, hm1, hm1Z⟩ := hnot; exact ⟨m1, hm1, Or.inl hm1Z⟩
          obtain ⟨m1, m2, m3, hm12, hm13, hm23, hm_eq⟩ := card_eq_three.mp hM'3
          have hm1M' := hm_eq ▸ mem_insert_self _ _
          have hm2M' := hm_eq ▸ mem_insert_of_mem (mem_insert_self _ _)
          have hm3M' := hm_eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
          have hsum_gt : Ub.card < (G.neighborFinset m1 ∩ Ub).card + (G.neighborFinset m2 ∩ Ub).card + (G.neighborFinset m3 ∩ Ub).card := by
            have hU_le : Ub.card ≤ 6 := by
              have h1 := card_sdiff_of_subset hUb_sub; change M.card = C.card - Ub.card at h1
              have h2 : M'.card ≤ M.card := card_le_card sdiff_subset
              have : Ub.card = (G.neighborFinset u ∩ C).card := rfl; omega
            rcases hex_nZ with ⟨mx, hmxM', hmx⟩
            have h_all : ∀ m ∈ M', 2 ≤ (G.neighborFinset m ∩ Ub).card := fun m hm => (hm_U2 m hm).1
            rcases hmx with hmxZ | hU6
            · have hmx3 := (hm_U2 mx hmxM').2 hmxZ
              rw [hm_eq] at hmxM'; rcases mem_insert.mp hmxM' with rfl | h23
              · have := h_all m2 hm2M'; have := h_all m3 hm3M'; omega
              · rcases mem_insert.mp h23 with rfl | h3
                · have := h_all m1 hm1M'; have := h_all m3 hm3M'; omega
                · rw [mem_singleton.mp h3] at hmx3; have := h_all m1 hm1M'; have := h_all m2 hm2M'; omega
            · have hM3 : M.card = 3 := by
                have := card_sdiff_of_subset hUb_sub; change M.card = C.card - Ub.card at this
                have : Ub.card = (G.neighborFinset u ∩ C).card := rfl; omega
              have hMM' : M = M' := (eq_of_subset_of_card_le sdiff_subset (by rw [hM3, hM'3])).symm
              have h_all3 : ∀ m ∈ M', 3 ≤ (G.neighborFinset m ∩ Ub).card := fun m hm => by
                have hsub : G.neighborFinset m ∩ C ⊆ (G.neighborFinset m ∩ M') ∪ (G.neighborFinset m ∩ Ub) := fun t ht => by
                  by_cases htU : t ∈ Ub; exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htU⟩)
                  exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, hMM' ▸ mem_sdiff.mpr ⟨(mem_inter.mp ht).2, htU⟩⟩)
                have h1 := (card_le_card hsub).trans (card_union_le _ _)
                have h4 := hm_nfull m hm; have h5 := hdeg4_nU m (mem_sdiff.mp hm).1; omega
              have := h_all3 m1 hm1M'; have := h_all3 m2 hm2M'; have := h_all3 m3 hm3M'; omega
          have hpair : ∃ a ∈ M', ∃ b ∈ M', a ≠ b ∧ (G.neighborFinset a ∩ Ub ∩ (G.neighborFinset b ∩ Ub)).Nonempty := by
            by_contra hno; push Not at hno
            have hdj12 := disjoint_iff_inter_eq_empty.mpr (hno m1 hm1M' m2 hm2M' hm12)
            have hdj13 := disjoint_iff_inter_eq_empty.mpr (hno m1 hm1M' m3 hm3M' hm13)
            have hdj23 := disjoint_iff_inter_eq_empty.mpr (hno m2 hm2M' m3 hm3M' hm23)
            have hun : (G.neighborFinset m1 ∩ Ub) ∪ (G.neighborFinset m2 ∩ Ub) ∪ (G.neighborFinset m3 ∩ Ub) ⊆ Ub :=
              union_subset (union_subset inter_subset_right inter_subset_right) inter_subset_right
            have h1 := card_le_card hun
            rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdj13, hdj23⟩), card_union_of_disjoint hdj12] at h1; omega
          obtain ⟨a, haM', b, hbM', hab, u1, hu1⟩ := hpair
          obtain ⟨c, hcM', hca, hcb⟩ : ∃ c ∈ M', c ≠ a ∧ c ≠ b := by
            rw [hm_eq] at haM' hbM'
            rcases mem_insert.mp haM' with rfl | ha' <;> rcases mem_insert.mp hbM' with rfl | hb'
            · exact absurd rfl hab
            · rcases mem_insert.mp hb' with rfl | hb''; exact ⟨m3, hm3M', hm13.symm, hm23.symm⟩; rw [mem_singleton.mp hb'']; exact ⟨m2, hm2M', hm12.symm, hm23⟩
            · rcases mem_insert.mp ha' with rfl | ha''; exact ⟨m3, hm3M', hm23.symm, hm13.symm⟩; rw [mem_singleton.mp ha'']; exact ⟨m2, hm2M', hm23, hm12.symm⟩
            · rcases mem_insert.mp ha' with rfl | ha'' <;> rcases mem_insert.mp hb' with rfl | hb''
              · exact absurd rfl hab
              · rw [mem_singleton.mp hb'']; exact ⟨m1, hm1M', hm12, hm13⟩
              · rw [mem_singleton.mp ha'']; exact ⟨m1, hm1M', hm13, hm12⟩
              · exact absurd ((mem_singleton.mp ha'').trans (mem_singleton.mp hb'').symm) hab
          have hM'_abc : M' = {a, b, c} := (eq_of_subset_of_card_le
            (insert_subset haM' (insert_subset hbM' (singleton_subset_iff.mpr hcM'))) (by
              rw [card_insert_of_notMem (by simp [hab, hca.symm]), card_insert_of_notMem (by simp [hcb.symm]), card_singleton, hM'3])).symm
          obtain ⟨u2, hu2⟩ := card_pos.mp (hm_to_U c (mem_sdiff.mp hcM').1)
          have hu1U := (mem_inter.mp (mem_inter.mp hu1).1).2
          have hu2U := (mem_inter.mp hu2).2
          exact h_two_U {u1, u2} (insert_subset hu1U (singleton_subset_iff.mpr hu2U))
            ((card_insert_le _ _).trans (Nat.succ_le_succ (card_singleton _).le)) fun m hm => by
              rw [hM'_abc] at hm
              rcases mem_insert.mp hm with rfl | hm'
              · exact ⟨u1, mem_insert_self _ _, ((G.mem_neighborFinset m u1).mp (mem_inter.mp (mem_inter.mp hu1).1).1).symm⟩
              · rcases mem_insert.mp hm' with rfl | hm''
                · exact ⟨u1, mem_insert_self _ _, ((G.mem_neighborFinset m u1).mp (mem_inter.mp (mem_inter.mp hu1).2).1).symm⟩
                · rw [mem_singleton.mp hm'']
                  exact ⟨u2, mem_insert_of_mem (mem_singleton_self _), ((G.mem_neighborFinset c u2).mp (mem_inter.mp hu2).1).symm⟩
        · have hM'4_eq : M'.card = 4 := by omega
          have hM'le : M'.card ≤ M.card := card_le_card sdiff_subset
          have hM4_eq : M.card = 4 := by omega
          have hM'eq : M' = M := eq_of_subset_of_card_le sdiff_subset (by omega)
          have hU5_eq : Ub.card = 5 := by
            have := card_sdiff_of_subset hUb_sub; change M.card = C.card - Ub.card at this
            have : Ub.card = (G.neighborFinset u ∩ C).card := rfl; omega
          let U' := Ub.erase w0
          have hU'4 : U'.card = 4 := by rw [card_erase_of_mem hw0U, hU5_eq]
          have hm_U' : ∀ m ∈ M', (2 ≤ (G.neighborFinset m ∩ U').card) ∧ (m ∉ Zb → 3 ≤ (G.neighborFinset m ∩ U').card) := fun m hm => by
            have hmM := (mem_sdiff.mp hm).1; have hmC := (mem_sdiff.mp hmM).1
            have hmw0 : ¬ G.Adj w0 m := fun hadj => (mem_sdiff.mp hm).2 (mem_insert_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset w0 m).mpr hadj, hmC⟩))
            have hsub : G.neighborFinset m ∩ C ⊆ (G.neighborFinset m ∩ M') ∪ (G.neighborFinset m ∩ U') := fun t ht => by
              by_cases htU : t ∈ Ub
              · refine mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, mem_erase.mpr ⟨fun htw => hmw0 ?_, htU⟩⟩)
                exact htw ▸ ((G.mem_neighborFinset m t).mp (mem_inter.mp ht).1).symm
              · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, hM'eq ▸ mem_sdiff.mpr ⟨(mem_inter.mp ht).2, htU⟩⟩)
            have h1 := (card_le_card hsub).trans (card_union_le _ _)
            have h4 := hm_nfull m hm; have h5 := hdeg4_nU m hmM
            constructor; omega
            intro hmZ; have h6 := hdeg5 m (mem_sdiff.mpr ⟨hmC, fun h => by
              rcases mem_union.mp h with hz | hu; exact hmZ hz; exact (mem_sdiff.mp hmM).2 hu⟩); omega
          have hMnZ_ge2 : 2 ≤ (M' \ Zb).card := by
            have h1 : (M' ∩ Zb).card ≤ 2 := by
              have hsub : insert w0 (M' ∩ Zb) ⊆ Zb := insert_subset hw0Z inter_subset_right
              have hw_n : w0 ∉ M' ∩ Zb := fun h => (mem_sdiff.mp (mem_inter.mp h).1).2 (mem_insert_self _ _)
              have h2 := card_le_card hsub; rw [card_insert_of_notMem hw_n] at h2; omega
            have h2 := card_sdiff_add_card_inter M' Zb; omega
          obtain ⟨m1, m2, hm12, S2, hS2_sub, hS2_eq⟩ : ∃ m1 m2, m1 ≠ m2 ∧ ∃ S2 ⊆ M' \ Zb, S2 = {m1, m2} := by
            obtain ⟨m1, hm1⟩ := card_pos.mp (by omega : 0 < (M' \ Zb).card)
            obtain ⟨m2, hm2⟩ := card_pos.mp (by rw [card_erase_of_mem hm1]; omega : 0 < ((M' \ Zb).erase m1).card)
            exact ⟨m1, m2, (mem_erase.mp hm2).1.symm, {m1, m2}, insert_subset hm1 (singleton_subset_iff.mpr (mem_erase.mp hm2).2), rfl⟩
          have hm1M' : m1 ∈ M' := (mem_sdiff.mp (hS2_sub (hS2_eq ▸ mem_insert_self _ _))).1
          have hm2M' : m2 ∈ M' := (mem_sdiff.mp (hS2_sub (hS2_eq ▸ mem_insert_of_mem (mem_singleton_self _)))).1
          have hm1nZ : m1 ∉ Zb := (mem_sdiff.mp (hS2_sub (hS2_eq ▸ mem_insert_self _ _))).2
          have hm2nZ : m2 ∉ Zb := (mem_sdiff.mp (hS2_sub (hS2_eq ▸ mem_insert_of_mem (mem_singleton_self _)))).2
          have hinter12 : (G.neighborFinset m1 ∩ U' ∩ (G.neighborFinset m2 ∩ U')).Nonempty := by
            have h1 := card_union_add_card_inter (G.neighborFinset m1 ∩ U') (G.neighborFinset m2 ∩ U')
            have h2 := card_le_card (union_subset inter_subset_right inter_subset_right :
              G.neighborFinset m1 ∩ U' ∪ G.neighborFinset m2 ∩ U' ⊆ U')
            have h3 := (hm_U' m1 hm1M').2 hm1nZ; have h4 := (hm_U' m2 hm2M').2 hm2nZ; exact card_pos.mp (by omega)
          obtain ⟨u1, hu1⟩ := hinter12
          have hu1U' := (mem_inter.mp (mem_inter.mp hu1).1).2
          have hu1_1 : G.Adj u1 m1 := ((G.mem_neighborFinset m1 u1).mp (mem_inter.mp (mem_inter.mp hu1).1).1).symm
          have hu1_2 : G.Adj u1 m2 := ((G.mem_neighborFinset m2 u1).mp (mem_inter.mp (mem_inter.mp hu1).2).1).symm
          let R2 := (M'.erase m1).erase m2
          have hR2_2 : R2.card = 2 := by
            rw [card_erase_of_mem (mem_erase.mpr ⟨hm12.symm, hm2M'⟩), card_erase_of_mem hm1M', hM'4_eq]
          obtain ⟨m3, m4, hm34, hR2_eq⟩ := card_eq_two.mp hR2_2
          have hm3R2 : m3 ∈ R2 := hR2_eq ▸ mem_insert_self _ _
          have hm4R2 : m4 ∈ R2 := hR2_eq ▸ mem_insert_of_mem (mem_singleton_self _)
          have hm3M' : m3 ∈ M' := (mem_erase.mp (mem_erase.mp hm3R2).2).2
          have hm4M' : m4 ∈ M' := (mem_erase.mp (mem_erase.mp hm4R2).2).2
          by_cases hinter34 : (G.neighborFinset m3 ∩ U' ∩ (G.neighborFinset m4 ∩ U')).Nonempty
          · obtain ⟨u2, hu2⟩ := hinter34
            have hu2U' := (mem_inter.mp (mem_inter.mp hu2).1).2
            exact h_two_U {u1, u2} (insert_subset (erase_subset _ _ hu1U') (singleton_subset_iff.mpr (erase_subset _ _ hu2U')))
              ((card_insert_le _ _).trans (Nat.succ_le_succ (card_singleton _).le)) fun m hm => by
                by_cases hm1 : m = m1; exact ⟨u1, mem_insert_self _ _, hm1 ▸ hu1_1⟩
                by_cases hm2 : m = m2; exact ⟨u1, mem_insert_self _ _, hm2 ▸ hu1_2⟩
                have hmR2 : m ∈ R2 := mem_erase.mpr ⟨hm2, mem_erase.mpr ⟨hm1, hm⟩⟩
                rw [hR2_eq] at hmR2; rcases mem_insert.mp hmR2 with hm3 | hm4
                · exact ⟨u2, mem_insert_of_mem (mem_singleton_self _), hm3 ▸ ((G.mem_neighborFinset m3 u2).mp (mem_inter.mp (mem_inter.mp hu2).1).1).symm⟩
                · rw [mem_singleton.mp hm4]; exact ⟨u2, mem_insert_of_mem (mem_singleton_self _), ((G.mem_neighborFinset m4 u2).mp (mem_inter.mp (mem_inter.mp hu2).2).1).symm⟩
          · have hdj34 := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hinter34)
            have hun34 : (G.neighborFinset m3 ∩ U') ∪ (G.neighborFinset m4 ∩ U') = U' := eq_of_subset_of_card_le
              (union_subset inter_subset_right inter_subset_right) (by
                rw [card_union_of_disjoint hdj34, hU'4]
                have h3 := (hm_U' m3 hm3M').1; have h4 := (hm_U' m4 hm4M').1; omega)
            have hu1_in : u1 ∈ (G.neighborFinset m3 ∩ U') ∪ (G.neighborFinset m4 ∩ U') := hun34.symm ▸ hu1U'
            rcases mem_union.mp hu1_in with hu1_3 | hu1_4
            · obtain ⟨u2, hu2⟩ := card_pos.mp (by have := (hm_U' m4 hm4M').1; omega : 0 < (G.neighborFinset m4 ∩ U').card)
              exact h_two_U {u1, u2} (insert_subset (erase_subset _ _ hu1U') (singleton_subset_iff.mpr (erase_subset _ _ (mem_inter.mp hu2).2)))
                ((card_insert_le _ _).trans (Nat.succ_le_succ (card_singleton _).le)) fun m hm => by
                  by_cases hm1 : m = m1; exact ⟨u1, mem_insert_self _ _, hm1 ▸ hu1_1⟩
                  by_cases hm2 : m = m2; exact ⟨u1, mem_insert_self _ _, hm2 ▸ hu1_2⟩
                  have hmR2 : m ∈ R2 := mem_erase.mpr ⟨hm2, mem_erase.mpr ⟨hm1, hm⟩⟩
                  rw [hR2_eq] at hmR2; rcases mem_insert.mp hmR2 with hm3 | hm4
                  · exact ⟨u1, mem_insert_self _ _, hm3 ▸ ((G.mem_neighborFinset m3 u1).mp (mem_inter.mp hu1_3).1).symm⟩
                  · rw [mem_singleton.mp hm4]; exact ⟨u2, mem_insert_of_mem (mem_singleton_self _), ((G.mem_neighborFinset m4 u2).mp (mem_inter.mp hu2).1).symm⟩
            · obtain ⟨u2, hu2⟩ := card_pos.mp (by have := (hm_U' m3 hm3M').1; omega : 0 < (G.neighborFinset m3 ∩ U').card)
              exact h_two_U {u1, u2} (insert_subset (erase_subset _ _ hu1U') (singleton_subset_iff.mpr (erase_subset _ _ (mem_inter.mp hu2).2)))
                ((card_insert_le _ _).trans (Nat.succ_le_succ (card_singleton _).le)) fun m hm => by
                  by_cases hm1 : m = m1; exact ⟨u1, mem_insert_self _ _, hm1 ▸ hu1_1⟩
                  by_cases hm2 : m = m2; exact ⟨u1, mem_insert_self _ _, hm2 ▸ hu1_2⟩
                  have hmR2 : m ∈ R2 := mem_erase.mpr ⟨hm2, mem_erase.mpr ⟨hm1, hm⟩⟩
                  rw [hR2_eq] at hmR2; rcases mem_insert.mp hmR2 with hm3 | hm4
                  · exact ⟨u2, mem_insert_of_mem (mem_singleton_self _), hm3 ▸ ((G.mem_neighborFinset m3 u2).mp (mem_inter.mp hu2).1).symm⟩
                  · rw [mem_singleton.mp hm4]; exact ⟨u1, mem_insert_self _ _, ((G.mem_neighborFinset m4 u1).mp (mem_inter.mp hu1_4).1).symm⟩
  · -- `Zb ∩ Ub = ∅`, so `4 ≤ deg_C(v)` for all `v ∈ C`!
    have hdisj : Disjoint Zb Ub := Finset.disjoint_left.mpr fun w hwZ hwU => hZU ⟨w, hwZ, hwU⟩
    have hdeg4 : ∀ v ∈ C, 4 ≤ (G.neighborFinset v ∩ C).card := fun v hv => by
      by_contra hlt; push Not at hlt
      have hvZ : v ∈ Zb := by by_contra hnz; have := hdeg4_nZ v (mem_sdiff.mpr ⟨hv, hnz⟩); omega
      have hvU : v ∈ G.neighborFinset u ∩ C := by by_contra hnu; have := hdeg4_nU v (mem_sdiff.mpr ⟨hv, hnu⟩); omega
      exact Finset.disjoint_left.mp hdisj hvZ hvU
    by_cases hZb2 : Zb.card ≤ 2
    · exact nine_cds_ub_ge5_z_le4_s5 G u C Zb huC hC9 hZb_sub hZb_ne hZb2 hUb_ge5 hdeg4 hdeg5
    · -- `Zb.card = 3`, `Zb ∩ Ub = ∅`, `5 ≤ Ub.card`, `4 ≤ deg`:
      have hZb3 : Zb.card = 3 := by omega
      have hZb_sub_M : Zb ⊆ M := fun w hw => mem_sdiff.mpr ⟨hZb_sub hw, Finset.disjoint_left.mp hdisj hw⟩
      have hM_ge3 : 3 ≤ M.card := hZb3 ▸ card_le_card hZb_sub_M
      have hM_le4 : M.card ≤ 4 := by
        have := card_sdiff_of_subset hUb_sub; change M.card = C.card - Ub.card at this
        have : Ub.card = (G.neighborFinset u ∩ C).card := rfl; omega
      have hm_to_U : ∀ m ∈ M, 1 ≤ (G.neighborFinset m ∩ Ub).card := fun m hm => by
        have hsub : G.neighborFinset m ∩ C ⊆ M.erase m ∪ (G.neighborFinset m ∩ Ub) := fun t ht => by
          by_cases htU : t ∈ Ub; exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htU⟩)
          exact mem_union_left _ (mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset m t).mp (mem_inter.mp ht).1)).symm, mem_sdiff.mpr ⟨(mem_inter.mp ht).2, htU⟩⟩)
        have h1 := (card_le_card hsub).trans (card_union_le _ _)
        have h2 := card_erase_of_mem hm; have h3 := hdeg4 m (mem_sdiff.mp hm).1; omega
      by_cases hex_dom : ∃ m0 ∈ M, ∀ m ∈ M, m ≠ m0 → G.Adj m0 m
      · obtain ⟨m0, hm0M, hm0_dom⟩ := hex_dom
        have hm0C := (mem_sdiff.mp hm0M).1
        obtain ⟨u1, hu1⟩ := card_pos.mp (hm_to_U m0 hm0M)
        have hu1U := (mem_inter.mp hu1).2
        have hm0u1 : G.Adj u1 m0 := ((G.mem_neighborFinset m0 u1).mp (mem_inter.mp hu1).1).symm
        by_cases hm0Z : m0 ∈ Zb
        · let Db : Finset V := {u, u1, m0}
          have hDb_sub : Db ⊆ insert u C := insert_subset (mem_insert_self _ _)
            (insert_subset (mem_insert_of_mem (hUb_sub hu1U)) (singleton_subset_iff.mpr (mem_insert_of_mem hm0C)))
          have hDb_card : Db.card ≤ 4 := by
            have h1 := card_insert_le u {u1, m0}; have h2 := card_insert_le u1 {m0}; rw [card_singleton] at h2; dsimp only [Db]; omega
          have hDb_conn : IsConnectedSet G Db :=
            isConnectedSet_insert_of_adj G (isConnectedSet_pair_s5 G hm0u1) (mem_insert_self u1 _) ((G.mem_neighborFinset u u1).mp (mem_inter.mp hu1U).1)
          have hDb_dom : ∀ v ∈ C, v ∈ Db ∨ ∃ d ∈ Db, G.Adj d v := fun v hv => by
            by_cases hvU : v ∈ Ub; exact Or.inr ⟨u, mem_insert_self _ _, (G.mem_neighborFinset u v).mp (mem_inter.mp hvU).1⟩
            by_cases hvm : v = m0; exact Or.inl (hvm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
            exact Or.inr ⟨m0, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)), hm0_dom v (mem_sdiff.mpr ⟨hv, hvU⟩) hvm⟩
          exact ⟨Db, hDb_sub, mem_insert_self _ _, ⟨m0, mem_inter.mpr ⟨mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)), hm0Z⟩⟩,
            hDb_card, hDb_conn, hDb_dom⟩
        · obtain ⟨z0, hz0Z⟩ := hZb_ne
          have hz0M := hZb_sub_M hz0Z; have hz0C := hZb_sub hz0Z
          have hzm : z0 ≠ m0 := fun h => hm0Z (h ▸ hz0Z)
          have hm0z0 : G.Adj m0 z0 := hm0_dom z0 hz0M hzm
          let Db : Finset V := {z0, u, u1, m0}
          have hDb_sub : Db ⊆ insert u C := insert_subset (mem_insert_of_mem hz0C)
            (insert_subset (mem_insert_self _ _) (insert_subset (mem_insert_of_mem (hUb_sub hu1U)) (singleton_subset_iff.mpr (mem_insert_of_mem hm0C))))
          have hDb_card : Db.card ≤ 4 := by
            have h1 := card_insert_le z0 {u, u1, m0}; have h2 := card_insert_le u {u1, m0}; have h3 := card_insert_le u1 {m0}; rw [card_singleton] at h3; dsimp only [Db]; omega
          have hDb_conn : IsConnectedSet G Db :=
            isConnectedSet_insert_of_adj G
              (isConnectedSet_insert_of_adj G (isConnectedSet_pair_s5 G hm0u1) (mem_insert_self u1 _) ((G.mem_neighborFinset u u1).mp (mem_inter.mp hu1U).1))
              (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))) hm0z0.symm
          have hDb_dom : ∀ v ∈ C, v ∈ Db ∨ ∃ d ∈ Db, G.Adj d v := fun v hv => by
            by_cases hvU : v ∈ Ub; exact Or.inr ⟨u, mem_insert_of_mem (mem_insert_self _ _), (G.mem_neighborFinset u v).mp (mem_inter.mp hvU).1⟩
            by_cases hvm : v = m0; exact Or.inl (hvm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
            exact Or.inr ⟨m0, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))), hm0_dom v (mem_sdiff.mpr ⟨hv, hvU⟩) hvm⟩
          exact ⟨Db, hDb_sub, mem_insert_of_mem (mem_insert_self _ _), ⟨z0, mem_inter.mpr ⟨mem_insert_self _ _, hz0Z⟩⟩,
            hDb_card, hDb_conn, hDb_dom⟩
      · push Not at hex_dom
        have hm_nfull : ∀ m ∈ M, (G.neighborFinset m ∩ M).card ≤ M.card - 2 := fun m hm => by
          obtain ⟨t, htM, htm, hnt⟩ := hex_dom m hm
          have hsub : G.neighborFinset m ∩ M ⊆ (M.erase m).erase t := fun x hx =>
            mem_erase.mpr ⟨fun hxt => hnt (hxt ▸ (G.mem_neighborFinset m x).mp (mem_inter.mp hx).1),
              mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset m x).mp (mem_inter.mp hx).1)).symm, (mem_inter.mp hx).2⟩⟩
          have ht_in : t ∈ M.erase m := mem_erase.mpr ⟨htm, htM⟩
          have h1 := card_le_card hsub; rw [card_erase_of_mem ht_in, card_erase_of_mem hm] at h1; omega
        have hm_U : ∀ m ∈ M, (2 ≤ (G.neighborFinset m ∩ Ub).card) ∧ (m ∉ Zb → 3 ≤ (G.neighborFinset m ∩ Ub).card) := fun m hm => by
          have hmC := (mem_sdiff.mp hm).1
          have hsub : G.neighborFinset m ∩ C ⊆ (G.neighborFinset m ∩ M) ∪ (G.neighborFinset m ∩ Ub) := fun t ht => by
            by_cases htU : t ∈ Ub; exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htU⟩)
            exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, mem_sdiff.mpr ⟨(mem_inter.mp ht).2, htU⟩⟩)
          have h1 := (card_le_card hsub).trans (card_union_le _ _)
          have h4 := hm_nfull m hm; have h5 := hdeg4 m hmC
          constructor; omega
          intro hmZ; have h6 := hdeg5 m (mem_sdiff.mpr ⟨hmC, fun h => by
            rcases mem_union.mp h with hz | hu; exact hmZ hz; exact (mem_sdiff.mp hm).2 hu⟩); omega
        by_cases hM3 : M.card = 3
        · have hZb_eq : Zb = M := eq_of_subset_of_card_le hZb_sub_M (by omega)
          have hU6 : Ub.card = 6 := by
            have := card_sdiff_of_subset hUb_sub; change M.card = C.card - Ub.card at this
            have : Ub.card = (G.neighborFinset u ∩ C).card := rfl; omega
          have hm_U3 : ∀ m ∈ M, 3 ≤ (G.neighborFinset m ∩ Ub).card := fun m hm => by
            have hsub : G.neighborFinset m ∩ C ⊆ (G.neighborFinset m ∩ M) ∪ (G.neighborFinset m ∩ Ub) := fun t ht => by
              by_cases htU : t ∈ Ub; exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, htU⟩)
              exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp ht).1, mem_sdiff.mpr ⟨(mem_inter.mp ht).2, htU⟩⟩)
            have h1 := (card_le_card hsub).trans (card_union_le _ _)
            have := hm_nfull m hm; have := hdeg4 m (mem_sdiff.mp hm).1; omega
          obtain ⟨m1, m2, m3, hm12, hm13, hm23, hm_eq⟩ := card_eq_three.mp hM3
          have hm1M := hm_eq ▸ mem_insert_self _ _
          have hm2M := hm_eq ▸ mem_insert_of_mem (mem_insert_self _ _)
          have hm3M := hm_eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
          have hpair : ∃ a ∈ M, ∃ b ∈ M, a ≠ b ∧ (G.neighborFinset a ∩ Ub ∩ (G.neighborFinset b ∩ Ub)).Nonempty := by
            by_contra hno; push Not at hno
            have hdj12 := disjoint_iff_inter_eq_empty.mpr (hno m1 hm1M m2 hm2M hm12)
            have hdj13 := disjoint_iff_inter_eq_empty.mpr (hno m1 hm1M m3 hm3M hm13)
            have hdj23 := disjoint_iff_inter_eq_empty.mpr (hno m2 hm2M m3 hm3M hm23)
            have hun : (G.neighborFinset m1 ∩ Ub) ∪ (G.neighborFinset m2 ∩ Ub) ∪ (G.neighborFinset m3 ∩ Ub) ⊆ Ub :=
              union_subset (union_subset inter_subset_right inter_subset_right) inter_subset_right
            have h1 := card_le_card hun
            rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdj13, hdj23⟩), card_union_of_disjoint hdj12] at h1
            have := hm_U3 m1 hm1M; have := hm_U3 m2 hm2M; have := hm_U3 m3 hm3M; omega
          obtain ⟨a, haM, b, hbM, hab, u1, hu1⟩ := hpair
          obtain ⟨c, hcM, hca, hcb⟩ : ∃ c ∈ M, c ≠ a ∧ c ≠ b := by
            rw [hm_eq] at haM hbM
            rcases mem_insert.mp haM with rfl | ha' <;> rcases mem_insert.mp hbM with rfl | hb'
            · exact absurd rfl hab
            · rcases mem_insert.mp hb' with rfl | hb''; exact ⟨m3, hm3M, hm13.symm, hm23.symm⟩; rw [mem_singleton.mp hb'']; exact ⟨m2, hm2M, hm12.symm, hm23⟩
            · rcases mem_insert.mp ha' with rfl | ha''; exact ⟨m3, hm3M, hm23.symm, hm13.symm⟩; rw [mem_singleton.mp ha'']; exact ⟨m2, hm2M, hm23, hm12.symm⟩
            · rcases mem_insert.mp ha' with rfl | ha'' <;> rcases mem_insert.mp hb' with rfl | hb''
              · exact absurd rfl hab
              · rw [mem_singleton.mp hb'']; exact ⟨m1, hm1M, hm12, hm13⟩
              · rw [mem_singleton.mp ha'']; exact ⟨m1, hm1M, hm13, hm12⟩
              · exact absurd ((mem_singleton.mp ha'').trans (mem_singleton.mp hb'').symm) hab
          have hM_abc : M = {a, b, c} := (eq_of_subset_of_card_le
            (insert_subset haM (insert_subset hbM (singleton_subset_iff.mpr hcM))) (by
              rw [card_insert_of_notMem (by simp [hab, hca.symm]), card_insert_of_notMem (by simp [hcb.symm]), card_singleton, hM3])).symm
          obtain ⟨u2, hu2⟩ := card_pos.mp (hm_to_U c hcM)
          have hu1U := (mem_inter.mp (mem_inter.mp hu1).1).2
          have hu2U := (mem_inter.mp hu2).2
          let Db : Finset V := {a, u, u1, u2}
          have hDb_sub : Db ⊆ insert u C := insert_subset (mem_insert_of_mem (mem_sdiff.mp haM).1)
            (insert_subset (mem_insert_self _ _) (insert_subset (mem_insert_of_mem (hUb_sub hu1U))
              (singleton_subset_iff.mpr (mem_insert_of_mem (hUb_sub hu2U)))))
          have hDb_card : Db.card ≤ 4 := by
            have h1 := card_insert_le a {u, u1, u2}; have h2 := card_insert_le u {u1, u2}; have h3 := card_insert_le u1 {u2}; rw [card_singleton] at h3; dsimp only [Db]; omega
          have hDb_conn : IsConnectedSet G Db := by
            have hru : ∀ w ∈ ({u, u1, u2} : Finset V), ReachIn G ({u, u1, u2} : Finset V) w u := fun w hw => by
              rcases mem_insert.mp hw with rfl | hw1; exact reachIn_refl (mem_insert_self _ _)
              rcases mem_insert.mp hw1 with hu1' | hw2
              · rw [hu1']
                exact ⟨Walk.cons ((G.mem_neighborFinset u u1).mp (mem_inter.mp hu1U).1).symm Walk.nil, fun t ht => by
                  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false] at ht
                  rcases ht with rfl | rfl; exact mem_insert_of_mem (mem_insert_self _ _); exact mem_insert_self _ _⟩
              · rw [mem_singleton.mp hw2]
                exact ⟨Walk.cons ((G.mem_neighborFinset u u2).mp (mem_inter.mp hu2U).1).symm Walk.nil, fun t ht => by
                  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false] at ht
                  rcases ht with rfl | rfl; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)); exact mem_insert_self _ _⟩
            have h0 : IsConnectedSet G ({u, u1, u2} : Finset V) :=
              ⟨⟨u, mem_insert_self _ _⟩, fun x hx y hy => reachIn_trans (hru x hx) (reachIn_symm (hru y hy))⟩
            exact isConnectedSet_insert_of_adj G h0 (mem_insert_of_mem (mem_insert_self _ _))
              ((G.mem_neighborFinset a u1).mp (mem_inter.mp (mem_inter.mp hu1).1).1)
          have hDb_dom : ∀ v ∈ C, v ∈ Db ∨ ∃ d ∈ Db, G.Adj d v := fun v hv => by
            by_cases hvU : v ∈ Ub; exact Or.inr ⟨u, mem_insert_of_mem (mem_insert_self _ _), (G.mem_neighborFinset u v).mp (mem_inter.mp hvU).1⟩
            have hvM : v ∈ M := mem_sdiff.mpr ⟨hv, hvU⟩
            rw [hM_abc] at hvM
            rcases mem_insert.mp hvM with rfl | hv1; exact Or.inl (mem_insert_self _ _)
            rcases mem_insert.mp hv1 with rfl | hv2
            · exact Or.inr ⟨u1, mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)), ((G.mem_neighborFinset v u1).mp (mem_inter.mp (mem_inter.mp hu1).2).1).symm⟩
            · rw [mem_singleton.mp hv2]
              exact Or.inr ⟨u2, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))), ((G.mem_neighborFinset c u2).mp (mem_inter.mp hu2).1).symm⟩
          exact ⟨Db, hDb_sub, mem_insert_of_mem (mem_insert_self _ _),
            ⟨a, mem_inter.mpr ⟨mem_insert_self _ _, hZb_eq ▸ haM⟩⟩, hDb_card, hDb_conn, hDb_dom⟩
        · have hM4 : M.card = 4 := by omega
          have hU5 : Ub.card = 5 := by
            have := card_sdiff_of_subset hUb_sub; change M.card = C.card - Ub.card at this
            have : Ub.card = (G.neighborFinset u ∩ C).card := rfl; omega
          obtain ⟨z1, z2, z3, hz12, hz13, hz23, hz_eq⟩ := card_eq_three.mp hZb3
          have hz1Z := hz_eq ▸ mem_insert_self _ _
          have hz2Z := hz_eq ▸ mem_insert_of_mem (mem_insert_self _ _)
          have hz3Z := hz_eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
          have hpairZ : ∃ a ∈ Zb, ∃ b ∈ Zb, a ≠ b ∧ (G.neighborFinset a ∩ Ub ∩ (G.neighborFinset b ∩ Ub)).Nonempty := by
            by_contra hno; push Not at hno
            have hdj12 := disjoint_iff_inter_eq_empty.mpr (hno z1 hz1Z z2 hz2Z hz12)
            have hdj13 := disjoint_iff_inter_eq_empty.mpr (hno z1 hz1Z z3 hz3Z hz13)
            have hdj23 := disjoint_iff_inter_eq_empty.mpr (hno z2 hz2Z z3 hz3Z hz23)
            have hun : (G.neighborFinset z1 ∩ Ub) ∪ (G.neighborFinset z2 ∩ Ub) ∪ (G.neighborFinset z3 ∩ Ub) ⊆ Ub :=
              union_subset (union_subset inter_subset_right inter_subset_right) inter_subset_right
            have h1 := card_le_card hun
            rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdj13, hdj23⟩), card_union_of_disjoint hdj12] at h1
            have := (hm_U z1 (hZb_sub_M hz1Z)).1; have := (hm_U z2 (hZb_sub_M hz2Z)).1; have := (hm_U z3 (hZb_sub_M hz3Z)).1; omega
          obtain ⟨a, haZ, b, hbZ, hab, u1, hu1⟩ := hpairZ
          have haM := hZb_sub_M haZ; have hbM := hZb_sub_M hbZ
          have hu1U := (mem_inter.mp (mem_inter.mp hu1).1).2
          have hu1a : G.Adj u1 a := ((G.mem_neighborFinset a u1).mp (mem_inter.mp (mem_inter.mp hu1).1).1).symm
          have hu1b : G.Adj u1 b := ((G.mem_neighborFinset b u1).mp (mem_inter.mp (mem_inter.mp hu1).2).1).symm
          let R2 := (M.erase a).erase b
          have hR2_2 : R2.card = 2 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hbM⟩), card_erase_of_mem haM, hM4]
          obtain ⟨c, d, hcd, hR2_eq⟩ := card_eq_two.mp hR2_2
          have hcR2 : c ∈ R2 := hR2_eq ▸ mem_insert_self _ _
          have hdR2 : d ∈ R2 := hR2_eq ▸ mem_insert_of_mem (mem_singleton_self _)
          have hcM : c ∈ M := (mem_erase.mp (mem_erase.mp hcR2).2).2
          have hdM : d ∈ M := (mem_erase.mp (mem_erase.mp hdR2).2).2
          have hbuild4 : ∀ u2 ∈ Ub, (∀ m ∈ R2, G.Adj u1 m ∨ G.Adj u2 m) →
              ∃ Db ⊆ insert u C, u ∈ Db ∧ (Db ∩ Zb).Nonempty ∧ Db.card ≤ 4 ∧ IsConnectedSet G Db ∧
                ∀ v ∈ C, v ∈ Db ∨ ∃ d ∈ Db, G.Adj d v := fun u2 hu2U hR2_dom => by
            let Db : Finset V := {a, u, u1, u2}
            have hDb_sub : Db ⊆ insert u C := insert_subset (mem_insert_of_mem (hZb_sub haZ))
              (insert_subset (mem_insert_self _ _) (insert_subset (mem_insert_of_mem (hUb_sub hu1U))
                (singleton_subset_iff.mpr (mem_insert_of_mem (hUb_sub hu2U)))))
            have hDb_card : Db.card ≤ 4 := by
              have h1 := card_insert_le a {u, u1, u2}; have h2 := card_insert_le u {u1, u2}; have h3 := card_insert_le u1 {u2}; rw [card_singleton] at h3; dsimp only [Db]; omega
            have hDb_conn : IsConnectedSet G Db := by
              have hru : ∀ w ∈ ({u, u1, u2} : Finset V), ReachIn G ({u, u1, u2} : Finset V) w u := fun w hw => by
                rcases mem_insert.mp hw with rfl | hw1; exact reachIn_refl (mem_insert_self _ _)
                rcases mem_insert.mp hw1 with hu1' | hw2
                · rw [hu1']
                  exact ⟨Walk.cons ((G.mem_neighborFinset u u1).mp (mem_inter.mp hu1U).1).symm Walk.nil, fun t ht => by
                    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false] at ht
                    rcases ht with rfl | rfl; exact mem_insert_of_mem (mem_insert_self _ _); exact mem_insert_self _ _⟩
                · rw [mem_singleton.mp hw2]
                  exact ⟨Walk.cons ((G.mem_neighborFinset u u2).mp (mem_inter.mp hu2U).1).symm Walk.nil, fun t ht => by
                    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false] at ht
                    rcases ht with rfl | rfl; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)); exact mem_insert_self _ _⟩
              have h0 : IsConnectedSet G ({u, u1, u2} : Finset V) :=
                ⟨⟨u, mem_insert_self _ _⟩, fun x hx y hy => reachIn_trans (hru x hx) (reachIn_symm (hru y hy))⟩
              exact isConnectedSet_insert_of_adj G h0 (mem_insert_of_mem (mem_insert_self _ _)) hu1a.symm
            have hDb_dom : ∀ v ∈ C, v ∈ Db ∨ ∃ d ∈ Db, G.Adj d v := fun v hv => by
              by_cases hvU : v ∈ Ub; exact Or.inr ⟨u, mem_insert_of_mem (mem_insert_self _ _), (G.mem_neighborFinset u v).mp (mem_inter.mp hvU).1⟩
              by_cases hva : v = a; exact Or.inl (hva ▸ mem_insert_self _ _)
              by_cases hvb : v = b; exact Or.inr ⟨u1, mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)), hvb ▸ hu1b⟩
              rcases hR2_dom v (mem_erase.mpr ⟨hvb, mem_erase.mpr ⟨hva, mem_sdiff.mpr ⟨hv, hvU⟩⟩⟩) with h1 | h2
              · exact Or.inr ⟨u1, mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)), h1⟩
              · exact Or.inr ⟨u2, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))), h2⟩
            exact ⟨Db, hDb_sub, mem_insert_of_mem (mem_insert_self _ _), ⟨a, mem_inter.mpr ⟨mem_insert_self _ _, haZ⟩⟩,
              hDb_card, hDb_conn, hDb_dom⟩
          by_cases hintercd : (G.neighborFinset c ∩ Ub ∩ (G.neighborFinset d ∩ Ub)).Nonempty
          · obtain ⟨u2, hu2⟩ := hintercd
            exact hbuild4 u2 (mem_inter.mp (mem_inter.mp hu2).1).2 fun m hm => by
              rw [hR2_eq] at hm; rcases mem_insert.mp hm with hmc | hm'
              · exact Or.inr (hmc ▸ ((G.mem_neighborFinset c u2).mp (mem_inter.mp (mem_inter.mp hu2).1).1).symm)
              · rw [mem_singleton.mp hm']; exact Or.inr ((G.mem_neighborFinset d u2).mp (mem_inter.mp (mem_inter.mp hu2).2).1).symm
          · have hcnZ_or_dnZ : c ∉ Zb ∨ d ∉ Zb := by
              by_contra hboth; push Not at hboth
              have hsub : insert a (insert b {c, d}) ⊆ Zb := insert_subset haZ (insert_subset hbZ (insert_subset hboth.1 (singleton_subset_iff.mpr hboth.2)))
              have hca' : c ≠ a := (mem_erase.mp (mem_erase.mp hcR2).2).1
              have hcb' : c ≠ b := (mem_erase.mp hcR2).1
              have hda' : d ≠ a := (mem_erase.mp (mem_erase.mp hdR2).2).1
              have hdb' : d ≠ b := (mem_erase.mp hdR2).1
              have h1 := card_le_card hsub
              rw [card_insert_of_notMem (by simp [hab, hca'.symm, hda'.symm]),
                card_insert_of_notMem (by simp [hcb'.symm, hdb'.symm]), card_insert_of_notMem (by simp [hcd]), card_singleton] at h1
              omega
            have hdjcd := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hintercd)
            have huncd : (G.neighborFinset c ∩ Ub) ∪ (G.neighborFinset d ∩ Ub) = Ub := eq_of_subset_of_card_le
              (union_subset inter_subset_right inter_subset_right) (by
                rw [card_union_of_disjoint hdjcd, hU5]
                rcases hcnZ_or_dnZ with hcn | hdn
                · have := (hm_U c hcM).2 hcn; have := (hm_U d hdM).1; omega
                · have := (hm_U c hcM).1; have := (hm_U d hdM).2 hdn; omega)
            have hu1_in : u1 ∈ (G.neighborFinset c ∩ Ub) ∪ (G.neighborFinset d ∩ Ub) := huncd.symm ▸ hu1U
            rcases mem_union.mp hu1_in with hu1c | hu1d
            · obtain ⟨u2, hu2⟩ := card_pos.mp (hm_to_U d hdM)
              exact hbuild4 u2 (mem_inter.mp hu2).2 fun m hm => by
                rw [hR2_eq] at hm; rcases mem_insert.mp hm with hmc | hm'
                · exact Or.inl (hmc ▸ ((G.mem_neighborFinset c u1).mp (mem_inter.mp hu1c).1).symm)
                · rw [mem_singleton.mp hm']; exact Or.inr ((G.mem_neighborFinset d u2).mp (mem_inter.mp hu2).1).symm
            · obtain ⟨u2, hu2⟩ := card_pos.mp (hm_to_U c hcM)
              exact hbuild4 u2 (mem_inter.mp hu2).2 fun m hm => by
                rw [hR2_eq] at hm; rcases mem_insert.mp hm with hmc | hm'
                · exact Or.inr (hmc ▸ ((G.mem_neighborFinset c u2).mp (mem_inter.mp hu2).1).symm)
                · rw [mem_singleton.mp hm']; exact Or.inl ((G.mem_neighborFinset d u1).mp (mem_inter.mp hu1d).1).symm

private lemma s5_k1_noZa_close (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z u : V) (huz : u ≠ z)
    (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v)
    (hdz : G.degree z < 5) (hLs : Ls G < 10)
    {Δ : ℕ} (hΔ4 : 4 ≤ Δ) (hΔ7 : Δ ≤ 7) (hn : Fintype.card V = 10 + Δ)
    (Ca Cb : Finset V) (hza : z ∉ Ca) (hzb : z ∉ Cb) (hua : u ∉ Ca) (hub : u ∉ Cb)
    (hdj : Disjoint Ca Cb) (hp : ∀ v : V, v ≠ z → v ≠ u → v ∈ Ca ∨ v ∈ Cb)
    (hcs : Ca.card + Cb.card = 8 + Δ)
    (hnab : ∀ a ∈ Ca, ∀ b ∈ Cb, ¬ G.Adj a b)
    (hCa5 : 5 ≤ Ca.card) (hCa_le_Cb : Ca.card ≤ Cb.card)
    (hnoZa : ¬ (G.neighborFinset z ∩ Ca).Nonempty) : IsTraceable G := by
  classical
  have hLs_cds : ∀ D : Finset V, D.card ≤ Δ → IsConnectedSet G D → IsDomSet G D → False := fun D hDc hDconn hDdom => by
    have hls := ls_ge_of_cds G D hDconn hDdom
    have h10 : (10 : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by exact_mod_cast (show 10 ≤ Fintype.card V - D.card by omega)
    linarith [h10.trans hls]
  have hCa_no_z : ∀ v ∈ Ca, ¬ G.Adj z v := fun v hv hzv =>
    hnoZa ⟨v, mem_inter.mpr ⟨(G.mem_neighborFinset z v).mpr hzv, hv⟩⟩
  have hCa7 : Ca.card ≤ 7 := by omega
  obtain ⟨hCa_neigh, hCa_sum, hCa_min, hCa_d4Z, hCa_d4U, hCa_d5⟩ :=
    fibre_deg_bounds_c1 G z u hrest Ca Cb hza hua hp hnab
  obtain ⟨hCb_neigh, hCb_sum, hCb_min, hCb_d4Z, hCb_d4U, hCb_d5⟩ :=
    fibre_deg_bounds_c1 G z u hrest Cb Ca hzb hub (fun v h1 h2 => (hp v h1 h2).symm) (fun b hb a ha hab => hnab a ha b hb hab.symm)
  obtain ⟨hAC_ne, hBC_ne, hZZ_u, hZU_u⟩ :=
    fibre_conn_facts_c1 G hConn z u huz Ca Cb hza hzb hua hub hdj hp hnab (card_pos.mp (by omega)) (card_pos.mp (by omega))
  have hUa_ne : (G.neighborFinset u ∩ Ca).Nonempty := hAC_ne.resolve_left hnoZa
  obtain ⟨Da, hDa_sub, hDa_c, hDa_conn, hDa_dom⟩ :=
    cds_of_no_z_nbr_s5 G z u hrest Ca Cb hza hua hp hnab hCa5 (by omega) hCa_no_z hUa_ne
  let Zb := G.neighborFinset z ∩ Cb
  let Ub := G.neighborFinset u ∩ Cb
  have hZb_le4 : Zb.card ≤ 4 := by
    dsimp only [Zb]; have h1 := card_le_card (inter_subset_left : G.neighborFinset z ∩ Cb ⊆ G.neighborFinset z)
    rw [G.card_neighborFinset_eq_degree] at h1; omega
  have h_glue_D : ∀ Db : Finset V, Db ⊆ insert u Cb → u ∈ Db →
      (Db ∩ G.neighborFinset z).Nonempty → Db.card + Da.card ≤ Δ →
      IsConnectedSet G Db → (∀ v ∈ Cb, v ∈ Db ∨ ∃ d ∈ Db, G.Adj d v) → False := by
    intro Db hDb_sub huDb hDbZ hcard hDb_conn hDb_dom
    let D := Db ∪ (insert u Da)
    have hD_eq : D = Db ∪ Da := by
      ext x; simp only [D, mem_union, mem_insert]
      exact ⟨fun h => by rcases h with h | rfl | h; exact Or.inl h; exact Or.inl huDb; exact Or.inr h,
             fun h => by rcases h with h | h; exact Or.inl h; exact Or.inr (Or.inr h)⟩
    have hD_card : D.card ≤ Δ := by rw [hD_eq]; exact (card_union_le _ _).trans hcard
    have hD_conn : IsConnectedSet G D :=
      isConnectedSet_union_shared_c1' G hDb_conn hDa_conn huDb (mem_insert_self u Da)
    have hD_dom : IsDomSet G D := isDomSet_of_mem_or_adj_c1 G D fun v => by
      by_cases hvz : v = z
      · obtain ⟨w, hw⟩ := hDbZ
        exact Or.inr ⟨w, mem_union_left _ (mem_inter.mp hw).1, hvz ▸ ((G.mem_neighborFinset z w).mp (mem_inter.mp hw).2).symm⟩
      · by_cases hvu : v = u
        · exact Or.inl (mem_union_left _ (hvu ▸ huDb))
        · rcases hp v hvz hvu with hvA | hvB
          · rcases hDa_dom v hvA with h | ⟨d, hd, hdv⟩
            · exact Or.inl (mem_union_right _ h)
            · exact Or.inr ⟨d, mem_union_right _ hd, hdv⟩
          · rcases hDb_dom v hvB with h | ⟨d, hd, hdv⟩
            · exact Or.inl (mem_union_left _ h)
            · exact Or.inr ⟨d, mem_union_left _ hd, hdv⟩
    exact hLs_cds D hD_card hD_conn hD_dom
  have h_glue_Dz : ∀ Dz : Finset V, Dz ⊆ insert z Cb → z ∈ Dz → G.Adj z u →
      Dz.card + 1 + Da.card ≤ Δ → IsConnectedSet G Dz → (∀ v ∈ Cb, v ∈ Dz ∨ ∃ d ∈ Dz, G.Adj d v) → False := by
    intro Dz hDz_sub hzDz hzu hcard hDz_conn hDz_dom
    let D := Dz ∪ insert u Da
    have hD_card : D.card ≤ Δ := (card_union_le _ _).trans ((by have := card_insert_le u Da; omega))
    have hD_conn : IsConnectedSet G D :=
      isConnectedSet_union_adj_s5 G hDz_conn hDa_conn hzDz (mem_insert_self u Da) hzu
    have hD_dom : IsDomSet G D := isDomSet_of_mem_or_adj_c1 G D fun v => by
      by_cases hvz : v = z; exact Or.inl (mem_union_left _ (hvz ▸ hzDz))
      by_cases hvu : v = u; exact Or.inl (mem_union_right _ (hvu ▸ mem_insert_self _ _))
      rcases hp v hvz hvu with hvA | hvB
      · rcases hDa_dom v hvA with h | ⟨d, hd, hdv⟩
        · exact Or.inl (mem_union_right _ h)
        · exact Or.inr ⟨d, mem_union_right _ hd, hdv⟩
      · rcases hDz_dom v hvB with h | ⟨d, hd, hdv⟩
        · exact Or.inl (mem_union_left _ h)
        · exact Or.inr ⟨d, mem_union_left _ hd, hdv⟩
    exact hLs_cds D hD_card hD_conn hD_dom
  by_cases hZb_ne : Zb.Nonempty
  · by_cases hUb_ne : Ub.Nonempty
    · -- Both `Zb` and `Ub` nonempty!
      by_cases hCb6 : Cb.card = 6
      · have hCa6 : Ca.card = 6 := by omega
        have hΔ4' : Δ = 4 := by omega
        have hCa_d4 : ∀ v ∈ Ca, 4 ≤ (G.neighborFinset v ∩ Ca).card := fun v hv => hCa_d4Z v (mem_sdiff.mpr ⟨hv, fun h => hCa_no_z v hv ((G.mem_neighborFinset z v).mp h)⟩)
        have hOreA : ∀ x ∈ Ca, ∀ y ∈ Ca, x ≠ y → ¬ G.Adj x y →
            Ca.card + 1 ≤ (G.neighborFinset x ∩ Ca).card + (G.neighborFinset y ∩ Ca).card := fun x hx y hy _ _ => by
          have := hCa_d4 x hx; have := hCa_d4 y hy; omega
        by_cases hOreB : ∀ x ∈ Cb, ∀ y ∈ Cb, x ≠ y → ¬ G.Adj x y →
            Cb.card + 1 ≤ (G.neighborFinset x ∩ Cb).card + (G.neighborFinset y ∩ Cb).card
        · by_cases hex_zu : ∃ zb ∈ Zb, ∃ ub ∈ Ub, zb ≠ ub
          · obtain ⟨zb, hzbZ, ub, hubU, hne⟩ := hex_zu
            obtain ⟨Pb, hPb0, hPbl, hPbC⟩ := ore_hampath_c1 G Cb (by omega) hOreB zb ub (inter_subset_right hzbZ) (inter_subset_right hubU) hne
            obtain ⟨ua, huaU⟩ := hUa_ne; have huaC := inter_subset_right huaU
            obtain ⟨a2, ha2⟩ := card_pos.mp (by rw [card_erase_of_mem huaC, hCa6]; omega : 0 < (Ca.erase ua).card)
            obtain ⟨Pa, hPa0, _, hPaC⟩ := ore_hampath_c1 G Ca (by omega) hOreA ua a2 huaC (mem_erase.mp ha2).2 (mem_erase.mp ha2).1.symm
            exact hglue_uz_one_c1 G z u huz Cb Ca (by omega) (by omega) hdj.symm hzb hza hub hua (by omega)
              zb ub ((G.mem_neighborFinset z zb).mp (mem_inter.mp hzbZ).1) ((G.mem_neighborFinset u ub).mp (mem_inter.mp hubU).1)
              Pb hPb0 hPbl hPbC ua ((G.mem_neighborFinset u ua).mp (mem_inter.mp huaU).1) Pa hPa0 hPaC
          · push Not at hex_zu
            obtain ⟨w, hwZ⟩ := hZb_ne; obtain ⟨w', hw'U⟩ := hUb_ne
            have hww' : w = w' := by by_contra hne; exact hne (hex_zu w hwZ w' hw'U)
            have hwC := inter_subset_right hwZ; have huw : G.Adj u w := hww' ▸ (G.mem_neighborFinset u w').mp (mem_inter.mp hw'U).1
            have hdeg5_B : ∀ v ∈ Cb, v ≠ w → 5 ≤ (G.neighborFinset v ∩ Cb).card := fun v hv hvw => by
              have hvZ : v ∉ G.neighborFinset z := fun h => hvw ((hex_zu v (mem_inter.mpr ⟨h, hv⟩) w' hw'U).trans hww'.symm)
              have hvU : v ∉ G.neighborFinset u := fun h => hvw (hex_zu w hwZ v (mem_inter.mpr ⟨h, hv⟩)).symm
              exact hCb_d5 v (mem_sdiff.mpr ⟨hv, fun h => by rcases mem_union.mp h with h1 | h2; exact hvZ h1; exact hvU h2⟩)
            obtain ⟨Db, h1, h2, hwDb, h4, h5, h6⟩ := six_zb_eq_ub_singleton_cds_c1 G u Cb hub hCb6 w hwC huw hdeg5_B
            exact False.elim (h_glue_D Db h1 h2 ⟨w, mem_inter.mpr ⟨hwDb, (mem_inter.mp hwZ).1⟩⟩ (by omega) h5 h6)
        · push Not at hOreB
          obtain ⟨x, hxC, y, hyC, hxy, _, hsum_lt⟩ := hOreB
          have hboth : ∀ v ∈ Cb, (G.neighborFinset v ∩ Cb).card = 3 → G.Adj z v ∧ G.Adj u v := fun v hv h3 => by
            constructor
            · by_contra hnz; have := hCb_d4Z v (mem_sdiff.mpr ⟨hv, fun h => hnz ((G.mem_neighborFinset z v).mp h)⟩); omega
            · by_contra hnu; have := hCb_d4U v (mem_sdiff.mpr ⟨hv, fun h => hnu ((G.mem_neighborFinset u v).mp h)⟩); omega
          have hx3 := hCb_min x hxC; have hy3 := hCb_min y hyC
          obtain ⟨hzx, hux⟩ := hboth x hxC (by omega); obtain ⟨hzy, huy⟩ := hboth y hyC (by omega)
          obtain ⟨zb, ub, Pb, _, _, _, hzzb, huub, hPb0, hPbl, hPbC⟩ :=
            k1_nonOre6_path_s5 G z u hrest Cb Ca hzb hub (fun v h1 h2 => (hp v h1 h2).symm)
              (fun b hb a ha hab => hnab a ha b hb hab.symm) hCb6 hCb_min x y hxC hyC hxy hzx hux hzy huy
          obtain ⟨ua, huaU⟩ := hUa_ne; have huaC := inter_subset_right huaU
          obtain ⟨a2, ha2⟩ := card_pos.mp (by rw [card_erase_of_mem huaC, hCa6]; omega : 0 < (Ca.erase ua).card)
          obtain ⟨Pa, hPa0, _, hPaC⟩ := ore_hampath_c1 G Ca (by omega) hOreA ua a2 huaC (mem_erase.mp ha2).2 (mem_erase.mp ha2).1.symm
          exact hglue_uz_one_c1 G z u huz Cb Ca (by omega) (by omega) hdj.symm hzb hza hub hua (by omega)
            zb ub hzzb huub Pb hPb0 hPbl hPbC ua ((G.mem_neighborFinset u ua).mp (mem_inter.mp huaU).1) Pa hPa0 hPaC
      · by_cases hCb7 : Cb.card = 7
        · obtain ⟨Db, h1, h2, h3, h4, h5, h6⟩ :=
            seven_cds_zu_le4_s5 G u Cb Zb hub hCb7 inter_subset_right hZb_ne hZb_le4 hUb_ne hCb_sum
          exact False.elim (h_glue_D Db h1 h2 (by
            obtain ⟨w, hw⟩ := h3; exact ⟨w, mem_inter.mpr ⟨(mem_inter.mp hw).1, (mem_inter.mp (mem_inter.mp hw).2).1⟩⟩) (by omega) h5 h6)
        · by_cases hCb8 : Cb.card = 8
          · obtain ⟨Db, h1, h2, h3, h4, h5, h6⟩ :=
              eight_cds_zu_le5_s5 G u Cb Zb hub hCb8 inter_subset_right hZb_ne hZb_le4 hUb_ne hCb_sum
            exact False.elim (h_glue_D Db h1 h2 (by
              obtain ⟨w, hw⟩ := h3; exact ⟨w, mem_inter.mpr ⟨(mem_inter.mp hw).1, (mem_inter.mp (mem_inter.mp hw).2).1⟩⟩) (by omega) h5 h6)
          · by_cases hCb9 : Cb.card = 9
            · obtain ⟨Db, h1, h2, h3, h4, h5, h6⟩ :=
                nine_cds_zu_le5_c1 G hConn z u huz Ca Cb hzb hub hdj hp hnab hCb9 hCb_min hCb_d4Z hCb_d4U hCb_d5 hZb_ne hZb_le4 hUb_ne
              exact False.elim (h_glue_D Db h1 h2 h3 (by omega) h5 h6)
            · have hCa5_eq : Ca.card = 5 := by omega
              have hCb10 : Cb.card = 10 := by omega
              exact False.elim (k1_ten_cds_s5 G hConn z u huz hrest hdz hLs (by omega) hn Ca Cb hza hzb hua hub hdj hp hnab hCa5_eq hCb10 hCa_min hCb_min)
    · -- `Ub = ∅`, `Zb.Nonempty`, `G.Adj z u`!
      have hzu := (hZU_u hnoZa hUb_ne).1
      have hCb_d4 : ∀ v ∈ Cb, 4 ≤ (G.neighborFinset v ∩ Cb).card := fun v hv =>
        hCb_d4U v (mem_sdiff.mpr ⟨hv, fun h => hUb_ne ⟨v, mem_inter.mpr ⟨h, hv⟩⟩⟩)
      have hCb_d5' : ∀ v ∈ Cb \ Zb, 5 ≤ (G.neighborFinset v ∩ Cb).card := fun v hv =>
        hCb_d5 v (mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1, fun h => by
          rcases mem_union.mp h with hz | hu
          · exact (mem_sdiff.mp hv).2 (mem_inter.mpr ⟨hz, (mem_sdiff.mp hv).1⟩)
          · exact hUb_ne ⟨v, mem_inter.mpr ⟨hu, (mem_sdiff.mp hv).1⟩⟩⟩)
      by_cases hCb6 : Cb.card = 6
      · have hCa6 : Ca.card = 6 := by omega
        have hCa_d4 : ∀ v ∈ Ca, 4 ≤ (G.neighborFinset v ∩ Ca).card := fun v hv => hCa_d4Z v (mem_sdiff.mpr ⟨hv, fun h => hCa_no_z v hv ((G.mem_neighborFinset z v).mp h)⟩)
        have hOreA : ∀ x ∈ Ca, ∀ y ∈ Ca, x ≠ y → ¬ G.Adj x y →
            Ca.card + 1 ≤ (G.neighborFinset x ∩ Ca).card + (G.neighborFinset y ∩ Ca).card := fun x hx y hy _ _ => by
          have := hCa_d4 x hx; have := hCa_d4 y hy; omega
        have hOreB : ∀ x ∈ Cb, ∀ y ∈ Cb, x ≠ y → ¬ G.Adj x y →
            Cb.card + 1 ≤ (G.neighborFinset x ∩ Cb).card + (G.neighborFinset y ∩ Cb).card := fun x hx y hy _ _ => by
          have := hCb_d4 x hx; have := hCb_d4 y hy; omega
        obtain ⟨ua, huaU⟩ := hUa_ne; have huaC := inter_subset_right huaU
        obtain ⟨a2, ha2⟩ := card_pos.mp (by rw [card_erase_of_mem huaC, hCa6]; omega : 0 < (Ca.erase ua).card)
        obtain ⟨Pa, hPa0, hPal, hPaC⟩ := ore_hampath_c1 G Ca (by omega) hOreA a2 ua (mem_erase.mp ha2).2 huaC (mem_erase.mp ha2).1
        obtain ⟨zb, hzbZ⟩ := hZb_ne; have hzbC := inter_subset_right hzbZ
        obtain ⟨b2, hb2⟩ := card_pos.mp (by rw [card_erase_of_mem hzbC, hCb6]; omega : 0 < (Cb.erase zb).card)
        obtain ⟨Pb, hPb0, _, hPbC⟩ := ore_hampath_c1 G Cb (by omega) hOreB zb b2 hzbC (mem_erase.mp hb2).2 (mem_erase.mp hb2).1.symm
        -- `Pa(a2..ua) — u — z — Pb(zb..b2)`!
        let Qa := Pa.snocTail u (fun i h => hua (h ▸ hPaC i)) (hPal ▸ ((G.mem_neighborFinset u ua).mp (mem_inter.mp huaU).1).symm)
        let Qb := Pb.consHead z (fun i h => hzb (h ▸ hPbC i)) (hPb0 ▸ (G.mem_neighborFinset z zb).mp (mem_inter.mp hzbZ).1)
        have hQal : Qa.f (Fin.last _) = u := by simp [Qa, PathVec.snocTail]
        have hQb0 : Qb.f 0 = z := by simp [Qb, PathVec.consHead]
        have hQdisj : ∀ i j, Qa.f i ≠ Qb.f j := fun i j => by
          dsimp only [Qa, Qb, PathVec.snocTail, PathVec.consHead]
          split_ifs with h1 h2 h2
          · exact fun h => hza (h ▸ hPaC _)
          · exact fun h => (Finset.disjoint_left.mp hdj) (hPaC _) (h ▸ hPbC _)
          · exact huz
          · exact fun h => hub (h ▸ hPbC _)
        exact isTraceable_of_pathVec_card G (Qa.appendEdge Qb hQdisj (by rw [hQal, hQb0]; exact hzu.symm)) (by omega)
      · by_cases hCb78 : Cb.card = 7 ∨ Cb.card = 8
        · obtain ⟨Dz, h1, h2, h3, h4, h5⟩ := no_ub_cds_s5 G z Cb hzb hCb78 hZb_ne hCb_d4 hCb_d5'
          exact False.elim (h_glue_Dz Dz h1 h2 hzu (by rcases hCb78 with h | h <;> omega) h4 h5)
        · by_cases hCb9 : Cb.card = 9
          · have hCb_conn : (G.induce (Cb : Set V)).Connected := by
              let H := G.induce (Cb : Set V)
              have hcardC : Fintype.card (Cb : Set V) = 9 := (Fintype.card_coe Cb).trans hCb9
              haveI : Nonempty (Cb : Set V) := Fintype.card_pos_iff.mp (by rw [hcardC]; omega)
              obtain ⟨v0⟩ := ‹Nonempty (Cb : Set V)›
              let K := Finset.univ.filter (fun w : (Cb : Set V) => H.Reachable v0 w)
              have hcomp5 : ∀ A : Finset (Cb : Set V), A.Nonempty →
                  (∀ x ∈ A, ∀ y : (Cb : Set V), H.Adj x y → y ∈ A) → 5 ≤ A.card := fun A ⟨a0, ha0⟩ hcl => by
                have hsub : insert a0 (H.neighborFinset a0) ⊆ A := fun t ht => by
                  rcases mem_insert.mp ht with rfl | ht'; exact ha0
                  exact hcl a0 ha0 t ((H.mem_neighborFinset a0 t).mp ht')
                have han : a0 ∉ H.neighborFinset a0 := fun h => H.irrefl ((H.mem_neighborFinset a0 a0).mp h)
                have h1 := card_le_card hsub; rw [card_insert_of_notMem han, H.card_neighborFinset_eq_degree, induce_deg_eq_inter_c1] at h1
                have := hCb_d4 a0.1 a0.2; omega
              by_contra hnc
              have hK_ne : K.Nonempty := ⟨v0, mem_filter.mpr ⟨mem_univ _, Reachable.refl _⟩⟩
              have hKc_ne : (Finset.univ \ K).Nonempty := by
                by_contra he; rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at he
                exact hnc (SimpleGraph.Connected.mk fun a b =>
                  (mem_filter.mp (he (mem_univ a))).2.symm.trans (mem_filter.mp (he (mem_univ b))).2)
              have h1 := hcomp5 K hK_ne fun x hx y hxy => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.trans hxy.reachable⟩
              have h2 := hcomp5 (Finset.univ \ K) hKc_ne fun x hx y hxy =>
                mem_sdiff.mpr ⟨mem_univ _, fun hy => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2.trans hxy.symm.reachable⟩)⟩
              have hsum : K.card + (Finset.univ \ K).card = 9 := by
                have := card_sdiff_add_card_inter Finset.univ K; rw [univ_inter, card_univ, hcardC] at this; omega
              omega
            obtain ⟨_, h2⟩ := nine_cds_from_hub_s5 G Cb Zb ∅ z hzb hCb9 hCb_conn inter_subset_right
              (fun w hw => (G.mem_neighborFinset z w).mp (mem_inter.mp hw).1) (empty_subset _) (by simp) hCb_d4
              (fun v hv => by
                have hvC := (mem_sdiff.mp hv).1; have hvn := (mem_sdiff.mp hv).2
                exact hCb_d5' v (mem_sdiff.mpr ⟨hvC, fun h => hvn (mem_union_left _ h)⟩)) hZb_ne
            obtain ⟨Dz, h1', h2', h3', h4', h5'⟩ := h2 rfl
            exact False.elim (h_glue_Dz Dz h1' h2' hzu (by omega) h4' h5')
          · have hCa5_eq : Ca.card = 5 := by omega
            have hCb10 : Cb.card = 10 := by omega
            exact False.elim (k1_ten_cds_s5 G hConn z u huz hrest hdz hLs (by omega) hn Ca Cb hza hzb hua hub hdj hp hnab hCa5_eq hCb10 hCa_min hCb_min)
  · -- `Zb = ∅` AND `Za = ∅` ⇒ `G.Adj z u` and `Ub.Nonempty`!
    have hzu := hZZ_u hnoZa hZb_ne
    have hUb_ne : Ub.Nonempty := hBC_ne.resolve_left hZb_ne
    have hCb_no_z : ∀ v ∈ Cb, ¬ G.Adj z v := fun v hv hzv =>
      hZb_ne ⟨v, mem_inter.mpr ⟨(G.mem_neighborFinset z v).mpr hzv, hv⟩⟩
    by_cases hCb10 : Cb.card = 10
    · have hCa5_eq : Ca.card = 5 := by omega
      exact False.elim (k1_ten_cds_s5 G hConn z u huz hrest hdz hLs (by omega) hn Ca Cb hza hzb hua hub hdj hp hnab hCa5_eq hCb10 hCa_min hCb_min)
    · obtain ⟨Db, hDb_sub, hDb_c, hDb_conn, hDb_dom⟩ :=
        cds_of_no_z_nbr_s5 G z u hrest Cb Ca hzb hub (fun v h1 h2 => (hp v h1 h2).symm)
          (fun b hb a ha hab => hnab a ha b hb hab.symm) (by omega) (by omega) hCb_no_z hUb_ne
      let D := insert z (insert u Db ∪ insert u Da)
      have hD_card : D.card ≤ Δ := by
        have h1 : D.card ≤ (insert u Db ∪ insert u Da).card + 1 := card_insert_le z (insert u Db ∪ insert u Da)
        have h2 : insert u Db ∪ insert u Da = insert u (Db ∪ Da) := by
          ext x; simp only [mem_union, mem_insert]; tauto
        rw [h2] at h1
        have h3 := card_insert_le u (Db ∪ Da)
        have h4 := card_union_le Db Da
        have hCb5 : 5 ≤ Cb.card := hCa5.trans hCa_le_Cb
        omega
      have hD_conn : IsConnectedSet G D :=
        isConnectedSet_insert_of_adj G
          (isConnectedSet_union_shared_c1' G hDb_conn hDa_conn (mem_insert_self u Db) (mem_insert_self u Da))
          (mem_union_left _ (mem_insert_self u Db)) hzu
      have hD_dom : IsDomSet G D := isDomSet_of_mem_or_adj_c1 G D fun v => by
        by_cases hvz : v = z; exact Or.inl (hvz ▸ mem_insert_self _ _)
        by_cases hvu : v = u; exact Or.inl (mem_insert_of_mem (mem_union_left _ (hvu ▸ mem_insert_self _ _)))
        rcases hp v hvz hvu with hvA | hvB
        · rcases hDa_dom v hvA with h | ⟨d, hd, hdv⟩
          · exact Or.inl (mem_insert_of_mem (mem_union_right _ h))
          · exact Or.inr ⟨d, mem_insert_of_mem (mem_union_right _ hd), hdv⟩
        · rcases hDb_dom v hvB with h | ⟨d, hd, hdv⟩
          · exact Or.inl (mem_insert_of_mem (mem_union_left _ h))
          · exact Or.inr ⟨d, mem_insert_of_mem (mem_union_left _ hd), hdv⟩
      exact False.elim (hLs_cds D hD_card hD_conn hD_dom)

private lemma s5_k1_ca5_close (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z u : V) (huz : u ≠ z)
    (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v)
    (hdz : G.degree z < 5) (hLs : Ls G < 10)
    {Δ : ℕ} (hΔ4 : 4 ≤ Δ) (hΔ7 : Δ ≤ 7) (hn : Fintype.card V = 10 + Δ)
    (Ca Cb : Finset V) (hza : z ∉ Ca) (hzb : z ∉ Cb) (hua : u ∉ Ca) (hub : u ∉ Cb)
    (hdj : Disjoint Ca Cb) (hp : ∀ v : V, v ≠ z → v ≠ u → v ∈ Ca ∨ v ∈ Cb)
    (hcs : Ca.card + Cb.card = 8 + Δ)
    (hnab : ∀ a ∈ Ca, ∀ b ∈ Cb, ¬ G.Adj a b)
    (hCa5 : Ca.card = 5) (hZa_ne : (G.neighborFinset z ∩ Ca).Nonempty) : IsTraceable G := by
  classical
  have hLs_cds : ∀ D : Finset V, D.card ≤ Δ → IsConnectedSet G D → IsDomSet G D → False := fun D hDc hDconn hDdom => by
    have hls := ls_ge_of_cds G D hDconn hDdom
    have h10 : (10 : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by exact_mod_cast (show 10 ≤ Fintype.card V - D.card by omega)
    linarith [h10.trans hls]
  obtain ⟨hCa_neigh, hCa_sum, hCa_min, hCa_d4Z, hCa_d4U, hCa_d5⟩ :=
    fibre_deg_bounds_c1 G z u hrest Ca Cb hza hua hp hnab
  obtain ⟨hCb_neigh, hCb_sum, hCb_min, hCb_d4Z, hCb_d4U, hCb_d5⟩ :=
    fibre_deg_bounds_c1 G z u hrest Cb Ca hzb hub (fun v h1 h2 => (hp v h1 h2).symm) (fun b hb a ha hab => hnab a ha b hb hab.symm)
  obtain ⟨_, hBC_ne, _, _⟩ :=
    fibre_conn_facts_c1 G hConn z u huz Ca Cb hza hzb hua hub hdj hp hnab (card_pos.mp (by omega)) (card_pos.mp (by omega))
  let Za := G.neighborFinset z ∩ Ca
  let Ua := G.neighborFinset u ∩ Ca
  let Zb := G.neighborFinset z ∩ Cb
  let Ub := G.neighborFinset u ∩ Cb
  have hZa_card_le4 : Za.card ≤ 4 := by
    dsimp only [Za]; have := card_le_card (inter_subset_left : G.neighborFinset z ∩ Ca ⊆ G.neighborFinset z); rw [G.card_neighborFinset_eq_degree] at this; omega
  have hCa_sub_ZU : Ca ⊆ Za ∪ Ua := fun v hv => by
    rcases fibre_dominated_small_s5 G z u Ca hCa_neigh hCa5.le (fun w hw => hrest w (fun h => hza (h ▸ hw))) v hv with h | h
    · exact mem_union_right _ (mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr h.symm, hv⟩)
    · exact mem_union_left _ (mem_inter.mpr ⟨(G.mem_neighborFinset z v).mpr h.symm, hv⟩)
  have hUa_ne : Ua.Nonempty := by
    by_contra h0; rw [not_nonempty_iff_eq_empty] at h0
    have hsub : Ca ⊆ Za := fun v hv => by
      have := hCa_sub_ZU hv; rw [h0, union_empty] at this; exact this
    have := card_le_card hsub; omega
  have hex_zu_a : ∃ za ∈ Za, ∃ ua ∈ Ua, za ≠ ua := by
    by_contra hno; push Not at hno
    obtain ⟨za, hzaZ⟩ := hZa_ne; obtain ⟨ua, huaU⟩ := hUa_ne
    have h1 : Ca ⊆ {za} := fun v hv => by
      rcases mem_union.mp (hCa_sub_ZU hv) with hZ | hU
      · exact mem_singleton.mpr ((hno v hZ ua huaU).trans (hno za hzaZ ua huaU).symm)
      · exact mem_singleton.mpr (hno za hzaZ v hU).symm
    have := card_le_card h1; rw [card_singleton, hCa5] at this; omega
  obtain ⟨za, hzaZ, ua, huaU, hza_ne_ua⟩ := hex_zu_a
  have hzaC := inter_subset_right hzaZ; have huaC := inter_subset_right huaU
  have hzza : G.Adj z za := (G.mem_neighborFinset z za).mp (mem_inter.mp hzaZ).1
  have huua : G.Adj u ua := (G.mem_neighborFinset u ua).mp (mem_inter.mp huaU).1
  have hOreA : ∀ x ∈ Ca, ∀ y ∈ Ca, x ≠ y → ¬ G.Adj x y →
      Ca.card + 1 ≤ (G.neighborFinset x ∩ Ca).card + (G.neighborFinset y ∩ Ca).card := fun x hx y hy _ _ => by
    have := hCa_min x hx; have := hCa_min y hy; omega
  obtain ⟨Pa, hPa0, hPal, hPaC⟩ := ore_hampath_c1 G Ca (by omega) hOreA za ua hzaC huaC hza_ne_ua
  have hZb_le3 : Zb.card ≤ 3 := by
    dsimp only [Za, Zb]
    have hdjZ : Disjoint (G.neighborFinset z ∩ Ca) (G.neighborFinset z ∩ Cb) := Disjoint.mono inter_subset_right inter_subset_right hdj
    have hsub : (G.neighborFinset z ∩ Ca) ∪ (G.neighborFinset z ∩ Cb) ⊆ G.neighborFinset z := union_subset inter_subset_left inter_subset_left
    have := card_le_card hsub; rw [card_union_of_disjoint hdjZ, G.card_neighborFinset_eq_degree] at this
    have := card_pos.mpr hZa_ne; omega
  by_cases hCb10 : Cb.card = 10
  · exact False.elim (k1_ten_cds_s5 G hConn z u huz hrest hdz hLs (by omega) hn Ca Cb hza hzb hua hub hdj hp hnab hCa5 hCb10 hCa_min hCb_min)
  · by_cases hCb7 : Cb.card = 7
    · by_cases hUb_ne : Ub.Nonempty
      · by_cases hOreB : ∀ x ∈ Cb, ∀ y ∈ Cb, x ≠ y → ¬ G.Adj x y →
            Cb.card + 1 ≤ (G.neighborFinset x ∩ Cb).card + (G.neighborFinset y ∩ Cb).card
        · obtain ⟨ub, hubU⟩ := hUb_ne; have hubC := inter_subset_right hubU
          obtain ⟨b2, hb2⟩ := card_pos.mp (by rw [card_erase_of_mem hubC, hCb7]; omega : 0 < (Cb.erase ub).card)
          obtain ⟨Pb, hPb0, _, hPbC⟩ := ore_hampath_c1 G Cb (by omega) hOreB ub b2 hubC (mem_erase.mp hb2).2 (mem_erase.mp hb2).1.symm
          exact hglue_uz_one_c1 G z u huz Ca Cb (by omega) (by omega) hdj hza hzb hua hub (by omega)
            za ua hzza huua Pa hPa0 hPal hPaC ub ((G.mem_neighborFinset u ub).mp (mem_inter.mp hubU).1) Pb hPb0 hPbC
        · push Not at hOreB
          obtain ⟨x, hxC, y, hyC, hxy, hnxy, hsum_lt⟩ := hOreB
          obtain ⟨zb, ub, Pb, _, hubC, _, _, huub, _, hPbl, hPbC⟩ :=
            k1_nonOre7_path_s5 G z u hrest hdz Cb Ca hzb hub (fun v h1 h2 => (hp v h1 h2).symm)
              (fun b hb a ha hab => hnab a ha b hb hab.symm) hCb7 hCb_min x y hxC hyC hxy hnxy hsum_lt
          exact hglue_uz_one_c1 G z u huz Ca Cb (by omega) (by omega) hdj hza hzb hua hub (by omega)
            za ua hzza huua Pa hPa0 hPal hPaC ub huub Pb.reverse
            (by change Pb.f (Fin.rev 0) = ub; rw [Fin.rev_zero]; exact hPbl) (fun i => hPbC _)
      · -- `Ub = ∅`, so `Zb.Nonempty` and `∀ v ∈ Cb, 4 ≤ deg_Cb(v)` (`Ore Cb`)!
        have hZb_ne : Zb.Nonempty := hBC_ne.resolve_right hUb_ne
        have hCb_d4 : ∀ v ∈ Cb, 4 ≤ (G.neighborFinset v ∩ Cb).card := fun v hv =>
          hCb_d4U v (mem_sdiff.mpr ⟨hv, fun h => hUb_ne ⟨v, mem_inter.mpr ⟨h, hv⟩⟩⟩)
        have hOreB : ∀ x ∈ Cb, ∀ y ∈ Cb, x ≠ y → ¬ G.Adj x y →
            Cb.card + 1 ≤ (G.neighborFinset x ∩ Cb).card + (G.neighborFinset y ∩ Cb).card := fun x hx y hy _ _ => by
          have := hCb_d4 x hx; have := hCb_d4 y hy; omega
        obtain ⟨zb, hzbZ⟩ := hZb_ne; have hzbC := inter_subset_right hzbZ
        obtain ⟨b2, hb2⟩ := card_pos.mp (by rw [card_erase_of_mem hzbC, hCb7]; omega : 0 < (Cb.erase zb).card)
        obtain ⟨Pb, hPb0, _, hPbC⟩ := ore_hampath_c1 G Cb (by omega) hOreB zb b2 hzbC (mem_erase.mp hb2).2 (mem_erase.mp hb2).1.symm
        -- `Pa.reverse(ua..za) — z — Pb(zb..b2)` using `u` at head!
        exact hglue_uz_one_c1 G u z huz.symm Ca Cb (by omega) (by omega) hdj hua hub hza hzb (by omega)
          ua za huua hzza Pa.reverse (by simp [PathVec.reverse]; exact hPal)
          (by simp [PathVec.reverse]; exact hPa0) (fun i => hPaC _)
          zb ((G.mem_neighborFinset z zb).mp (mem_inter.mp hzbZ).1) Pb hPb0 hPbC
    · by_cases hCb8 : Cb.card = 8
      · by_cases hUb_ne : Ub.Nonempty
        · by_cases hZb_ne : Zb.Nonempty
          · by_cases hUb4 : 4 ≤ Ub.card
            · have hdec : Nonempty (CycleVec (G.induce (Cb : Set V)) 8) ∨ ∃ (zb ub : V) (Pb : PathVec G 7),
                  zb ∈ Cb ∧ ub ∈ Cb ∧ zb ≠ ub ∧ G.Adj z zb ∧ G.Adj u ub ∧
                  Pb.f 0 = zb ∧ Pb.f (Fin.last 7) = ub ∧ ∀ i, Pb.f i ∈ Cb :=
                k1_eight_path_or_cycle_s5 G z u hrest hdz Ca Cb hzb hub hp hnab hCb8 hCb_min
              rcases hdec with hCyc | ⟨zb, ub, Pb, _, _, _, _, huub, _, hPbl, hPbC⟩
              · obtain ⟨Cyc⟩ := hCyc
                obtain ⟨zb, ub, Pb, _, hubU, _, _, hPbl, hPbC⟩ :=
                  eight_cycs_zu_of_ub_ge4_s5 G Cb Zb Ub hCb8 inter_subset_right inter_subset_right hZb_ne hUb4 hCb_sum Cyc
                exact hglue_uz_one_c1 G z u huz Ca Cb (by omega) (by omega) hdj hza hzb hua hub (by omega)
                  za ua hzza huua Pa hPa0 hPal hPaC ub ((G.mem_neighborFinset u ub).mp (mem_inter.mp hubU).1)
                  Pb.reverse (by simpa [PathVec.reverse] using hPbl) (fun i => hPbC _)
              · exact hglue_uz_one_c1 G z u huz Ca Cb (by omega) (by omega) hdj hza hzb hua hub (by omega)
                  za ua hzza huua Pa hPa0 hPal hPaC ub huub Pb.reverse (by simpa [PathVec.reverse] using hPbl) (fun i => hPbC _)
            · have hUb3 : Ub.card ≤ 3 := by omega
              obtain ⟨Db, hDb_sub, huDb, hDbZ, hDb4, hDb_conn, hDb_dom⟩ :=
                eight_cds_zu_le4_s5 G u Cb Zb hub hCb8 inter_subset_right hZb_ne hZb_le3 hUb_ne hCb_sum
              let D := insert ua Db
              have hD_card : D.card ≤ Δ := (card_insert_le _ _).trans (by omega)
              have hD_conn : IsConnectedSet G D := isConnectedSet_insert_of_adj G hDb_conn huDb huua.symm
              have hD_dom : IsDomSet G D := isDomSet_of_mem_or_adj_c1 G D fun v => by
                by_cases hvz : v = z
                · obtain ⟨w, hw⟩ := hDbZ
                  exact Or.inr ⟨w, mem_insert_of_mem (mem_inter.mp hw).1, hvz ▸ ((G.mem_neighborFinset z w).mp (mem_inter.mp (mem_inter.mp hw).2).1).symm⟩
                · by_cases hvu : v = u; exact Or.inl (mem_insert_of_mem (hvu ▸ huDb))
                  rcases hp v hvz hvu with hvA | hvB
                  · by_cases hvu_a : G.Adj u v
                    · exact Or.inr ⟨u, mem_insert_of_mem huDb, hvu_a⟩
                    · by_cases hv_eq : v = ua; exact Or.inl (hv_eq ▸ mem_insert_self _ _)
                      have hv_d4 : 4 ≤ (G.neighborFinset v ∩ Ca).card :=
                        hCa_d4U v (mem_sdiff.mpr ⟨hvA, fun h => hvu_a ((G.mem_neighborFinset u v).mp h)⟩)
                      have hsub : G.neighborFinset v ∩ Ca ⊆ Ca.erase v := fun t ht =>
                        mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset v t).mp (mem_inter.mp ht).1)).symm, (mem_inter.mp ht).2⟩
                      have heq := eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hvA, hCa5]; exact hv_d4)
                      have hua_in : ua ∈ G.neighborFinset v ∩ Ca := heq.symm ▸ mem_erase.mpr ⟨Ne.symm hv_eq, huaC⟩
                      exact Or.inr ⟨ua, mem_insert_self _ _, ((G.mem_neighborFinset v ua).mp (mem_inter.mp hua_in).1).symm⟩
                  · rcases hDb_dom v hvB with h | ⟨d, hd, hdv⟩
                    · exact Or.inl (mem_insert_of_mem h)
                    · exact Or.inr ⟨d, mem_insert_of_mem hd, hdv⟩
              exact False.elim (hLs_cds D hD_card hD_conn hD_dom)
          · -- `Zb = ∅`, `Ub.Nonempty`, `Cb = 8`: `∀ v ∈ Cb, 4 ≤ deg_Cb(v)` → 8-cycle → `Pb` starting in `Ub`!
            have hCb_d4 : ∀ v ∈ Cb, 4 ≤ (G.neighborFinset v ∩ Cb).card := fun v hv =>
              hCb_d4Z v (mem_sdiff.mpr ⟨hv, fun h => hZb_ne ⟨v, mem_inter.mpr ⟨h, hv⟩⟩⟩)
            have hdeg3_le4 : (Cb.filter (fun v => (G.neighborFinset v ∩ Cb).card = 3)).card ≤ 4 := by
              have h0 : Cb.filter (fun v => (G.neighborFinset v ∩ Cb).card = 3) = ∅ :=
                filter_eq_empty_iff.mpr fun v hv h3 => by have := hCb_d4 v hv; omega
              rw [h0, card_empty]; omega
            rcases eight_vert_deg3_dichotomy_s5 G Cb hCb8 hCb_min hdeg3_le4 with hCyc | ⟨P, hP0, _⟩
            · obtain ⟨Cyc⟩ := hCyc; obtain ⟨ub, hubU⟩ := hUb_ne
              obtain ⟨Pb, hPb0, hPbC⟩ := cyc8_hampath_start_c1 G Cb hCb8 Cyc ub (inter_subset_right hubU)
              exact hglue_uz_one_c1 G z u huz Ca Cb (by omega) (by omega) hdj hza hzb hua hub (by omega)
                za ua hzza huua Pa hPa0 hPal hPaC ub ((G.mem_neighborFinset u ub).mp (mem_inter.mp hubU).1) Pb hPb0 hPbC
            · exfalso; rw [induce_deg_eq_inter_c1] at hP0; have := hCb_d4 (P.f 0).1 (P.f 0).2; omega
        · -- `Ub = ∅`, `Cb = 8` → `Zb.Nonempty` and 8-cycle → `Pb` starting in `Zb`!
          have hZb_ne : Zb.Nonempty := hBC_ne.resolve_right hUb_ne
          have hCb_d4 : ∀ v ∈ Cb, 4 ≤ (G.neighborFinset v ∩ Cb).card := fun v hv =>
            hCb_d4U v (mem_sdiff.mpr ⟨hv, fun h => hUb_ne ⟨v, mem_inter.mpr ⟨h, hv⟩⟩⟩)
          have hdeg3_le4 : (Cb.filter (fun v => (G.neighborFinset v ∩ Cb).card = 3)).card ≤ 4 := by
            have h0 : Cb.filter (fun v => (G.neighborFinset v ∩ Cb).card = 3) = ∅ :=
              filter_eq_empty_iff.mpr fun v hv h3 => by have := hCb_d4 v hv; omega
            rw [h0, card_empty]; omega
          rcases eight_vert_deg3_dichotomy_s5 G Cb hCb8 hCb_min hdeg3_le4 with hCyc | ⟨P, hP0, _⟩
          · obtain ⟨Cyc⟩ := hCyc; obtain ⟨zb, hzbZ⟩ := hZb_ne
            obtain ⟨Pb, hPb0, hPbC⟩ := cyc8_hampath_start_c1 G Cb hCb8 Cyc zb (inter_subset_right hzbZ)
            exact hglue_uz_one_c1 G u z huz.symm Ca Cb (by omega) (by omega) hdj hua hub hza hzb (by omega)
              ua za huua hzza Pa.reverse (by simp [PathVec.reverse]; exact hPal)
              (by simp [PathVec.reverse]; exact hPa0) (fun i => hPaC _)
              zb ((G.mem_neighborFinset z zb).mp (mem_inter.mp hzbZ).1) Pb hPb0 hPbC
          · exfalso; rw [induce_deg_eq_inter_c1] at hP0; have := hCb_d4 (P.f 0).1 (P.f 0).2; omega
      · -- `Cb.card = 9`, `Δ = 6`!
        have hCb9 : Cb.card = 9 := by omega
        by_cases hUb_ne : Ub.Nonempty
        · by_cases hZb_ne : Zb.Nonempty
          · obtain ⟨Db, hDb_sub, huDb, hDbZ, hDb5, hDb_conn, hDb_dom⟩ :=
              nine_cds_zu_le5_c1 G hConn z u huz Ca Cb hzb hub hdj hp hnab hCb9 hCb_min hCb_d4Z hCb_d4U hCb_d5 hZb_ne
                (show (G.neighborFinset z ∩ Cb).card ≤ 4 from Nat.le_succ_of_le hZb_le3) hUb_ne
            let D := insert ua Db
            have hΔ6 : Δ = 6 := by omega
            have hD_card : D.card ≤ Δ := by
              have := card_insert_le ua Db; change (insert ua Db).card ≤ Δ; omega
            have hD_conn : IsConnectedSet G D := isConnectedSet_insert_of_adj G hDb_conn huDb huua.symm
            have hD_dom : IsDomSet G D := isDomSet_of_mem_or_adj_c1 G D fun v => by
              by_cases hvz : v = z
              · obtain ⟨w, hw⟩ := hDbZ
                exact Or.inr ⟨w, mem_insert_of_mem (mem_inter.mp hw).1, hvz ▸ ((G.mem_neighborFinset z w).mp (mem_inter.mp hw).2).symm⟩
              · by_cases hvu : v = u; exact Or.inl (mem_insert_of_mem (hvu ▸ huDb))
                rcases hp v hvz hvu with hvA | hvB
                · by_cases hvu_a : G.Adj u v; exact Or.inr ⟨u, mem_insert_of_mem huDb, hvu_a⟩
                  by_cases hv_eq : v = ua; exact Or.inl (hv_eq ▸ mem_insert_self _ _)
                  have hv_d4 : 4 ≤ (G.neighborFinset v ∩ Ca).card :=
                    hCa_d4U v (mem_sdiff.mpr ⟨hvA, fun h => hvu_a ((G.mem_neighborFinset u v).mp h)⟩)
                  have hsub : G.neighborFinset v ∩ Ca ⊆ Ca.erase v := fun t ht =>
                    mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset v t).mp (mem_inter.mp ht).1)).symm, (mem_inter.mp ht).2⟩
                  have heq := eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hvA, hCa5]; exact hv_d4)
                  have hua_in : ua ∈ G.neighborFinset v ∩ Ca := heq.symm ▸ mem_erase.mpr ⟨Ne.symm hv_eq, huaC⟩
                  exact Or.inr ⟨ua, mem_insert_self _ _, ((G.mem_neighborFinset v ua).mp (mem_inter.mp hua_in).1).symm⟩
                · rcases hDb_dom v hvB with h | ⟨d, hd, hdv⟩
                  · exact Or.inl (mem_insert_of_mem h)
                  · exact Or.inr ⟨d, mem_insert_of_mem hd, hdv⟩
            exact False.elim (hLs_cds D hD_card hD_conn hD_dom)
          · -- `Zb = ∅`, `Ub.Nonempty`, `Cb = 9`: `nine_dirac_hampath_u_s5`!
            have hCb_d4 : ∀ v ∈ Cb, 4 ≤ (G.neighborFinset v ∩ Cb).card := fun v hv =>
              hCb_d4Z v (mem_sdiff.mpr ⟨hv, fun h => hZb_ne ⟨v, mem_inter.mpr ⟨h, hv⟩⟩⟩)
            have hCb_d5_nU : ∀ v ∈ Cb \ Ub, 5 ≤ (G.neighborFinset v ∩ Cb).card := fun v hv =>
              hCb_d5 v (mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1, fun h => by
                rcases mem_union.mp h with hz | hu
                · exact hZb_ne ⟨v, mem_inter.mpr ⟨hz, (mem_sdiff.mp hv).1⟩⟩
                · exact (mem_sdiff.mp hv).2 (mem_inter.mpr ⟨hu, (mem_sdiff.mp hv).1⟩)⟩)
            obtain ⟨u1, hu1U, Pb, hPb0, hPbC⟩ := nine_dirac_hampath_u_s5 G u Cb hCb9 hCb_d4 hCb_d5_nU hUb_ne
            exact hglue_uz_one_c1 G z u huz Ca Cb (by omega) (by omega) hdj hza hzb hua hub (by omega)
              za ua hzza huua Pa hPa0 hPal hPaC u1 ((G.mem_neighborFinset u u1).mp (mem_inter.mp hu1U).1) Pb hPb0 hPbC
        · -- `Ub = ∅`, `Cb = 9`!
          have hZb_ne : Zb.Nonempty := hBC_ne.resolve_right hUb_ne
          have hCb_d4 : ∀ v ∈ Cb, 4 ≤ (G.neighborFinset v ∩ Cb).card := fun v hv =>
            hCb_d4U v (mem_sdiff.mpr ⟨hv, fun h => hUb_ne ⟨v, mem_inter.mpr ⟨h, hv⟩⟩⟩)
          have hCb_conn : (G.induce (Cb : Set V)).Connected := by
            let H := G.induce (Cb : Set V)
            have hcardC : Fintype.card (Cb : Set V) = 9 := (Fintype.card_coe Cb).trans hCb9
            haveI : Nonempty (Cb : Set V) := Fintype.card_pos_iff.mp (by rw [hcardC]; omega)
            obtain ⟨v0⟩ := ‹Nonempty (Cb : Set V)›
            let K := Finset.univ.filter (fun w : (Cb : Set V) => H.Reachable v0 w)
            have hcomp5 : ∀ A : Finset (Cb : Set V), A.Nonempty →
                (∀ x ∈ A, ∀ y : (Cb : Set V), H.Adj x y → y ∈ A) → 5 ≤ A.card := fun A ⟨a0, ha0⟩ hcl => by
              have hsub : insert a0 (H.neighborFinset a0) ⊆ A := fun t ht => by
                rcases mem_insert.mp ht with rfl | ht'; exact ha0
                exact hcl a0 ha0 t ((H.mem_neighborFinset a0 t).mp ht')
              have han : a0 ∉ H.neighborFinset a0 := fun h => H.irrefl ((H.mem_neighborFinset a0 a0).mp h)
              have h1 := card_le_card hsub; rw [card_insert_of_notMem han, H.card_neighborFinset_eq_degree, induce_deg_eq_inter_c1] at h1
              have := hCb_d4 a0.1 a0.2; omega
            by_contra hnc
            have hK_ne : K.Nonempty := ⟨v0, mem_filter.mpr ⟨mem_univ _, Reachable.refl _⟩⟩
            have hKc_ne : (Finset.univ \ K).Nonempty := by
              by_contra he; rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at he
              exact hnc (SimpleGraph.Connected.mk fun a b =>
                (mem_filter.mp (he (mem_univ a))).2.symm.trans (mem_filter.mp (he (mem_univ b))).2)
            have h1 := hcomp5 K hK_ne fun x hx y hxy => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.trans hxy.reachable⟩
            have h2 := hcomp5 (Finset.univ \ K) hKc_ne fun x hx y hxy =>
              mem_sdiff.mpr ⟨mem_univ _, fun hy => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2.trans hxy.symm.reachable⟩)⟩
            have hsum : K.card + (Finset.univ \ K).card = 9 := by
              have := card_sdiff_add_card_inter Finset.univ K; rw [univ_inter, card_univ, hcardC] at this; omega
            omega
          obtain ⟨_, h2⟩ := nine_cds_from_hub_s5 G Cb Zb ∅ z hzb hCb9 hCb_conn inter_subset_right
            (fun w hw => (G.mem_neighborFinset z w).mp (mem_inter.mp hw).1) (empty_subset _) (by simp) hCb_d4
            (fun v hv => hCb_d5 v (mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1, fun h => by
              rcases mem_union.mp h with hz | hu
              · exact (mem_sdiff.mp hv).2 (mem_union_left _ (mem_inter.mpr ⟨hz, (mem_sdiff.mp hv).1⟩))
              · exact hUb_ne ⟨v, mem_inter.mpr ⟨hu, (mem_sdiff.mp hv).1⟩⟩⟩)) hZb_ne
          obtain ⟨Dz, hDz_sub, hzDz, hDz4, hDz_conn, hDz_dom⟩ := h2 rfl
          by_cases hzu : G.Adj z u
          · let D := insert ua (insert u Dz)
            have hΔ6 : Δ = 6 := by omega
            have hD_card : D.card ≤ Δ := by
              have h1 := card_insert_le ua (insert u Dz); have h2 := card_insert_le u Dz
              change (insert ua (insert u Dz)).card ≤ Δ; omega
            have hD_conn : IsConnectedSet G D :=
              isConnectedSet_insert_of_adj G (isConnectedSet_insert_of_adj G hDz_conn hzDz hzu.symm) (mem_insert_self _ _) huua.symm
            have hD_dom : IsDomSet G D := isDomSet_of_mem_or_adj_c1 G D fun v => by
              by_cases hvz : v = z; exact Or.inl (mem_insert_of_mem (mem_insert_of_mem (hvz ▸ hzDz)))
              by_cases hvu : v = u; exact Or.inl (mem_insert_of_mem (hvu ▸ mem_insert_self _ _))
              rcases hp v hvz hvu with hvA | hvB
              · by_cases hvu_a : G.Adj u v; exact Or.inr ⟨u, mem_insert_of_mem (mem_insert_self _ _), hvu_a⟩
                by_cases hv_eq : v = ua; exact Or.inl (hv_eq ▸ mem_insert_self _ _)
                have hv_d4 := hCa_d4U v (mem_sdiff.mpr ⟨hvA, fun h => hvu_a ((G.mem_neighborFinset u v).mp h)⟩)
                have hsub : G.neighborFinset v ∩ Ca ⊆ Ca.erase v := fun t ht =>
                  mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset v t).mp (mem_inter.mp ht).1)).symm, (mem_inter.mp ht).2⟩
                have heq := eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hvA, hCa5]; exact hv_d4)
                exact Or.inr ⟨ua, mem_insert_self _ _, ((G.mem_neighborFinset v ua).mp (mem_inter.mp (heq.symm ▸ mem_erase.mpr ⟨Ne.symm hv_eq, huaC⟩)).1).symm⟩
              · rcases hDz_dom v hvB with h | ⟨d, hd, hdv⟩
                · exact Or.inl (mem_insert_of_mem (mem_insert_of_mem h))
                · exact Or.inr ⟨d, mem_insert_of_mem (mem_insert_of_mem hd), hdv⟩
            exact False.elim (hLs_cds D hD_card hD_conn hD_dom)
          · have hsubU : G.neighborFinset u ⊆ Ua := fun t ht => by
              have hadj := (G.mem_neighborFinset u t).mp ht
              by_cases htz : t = z; exact absurd (htz ▸ hadj).symm hzu
              by_cases htu : t = u; exact absurd (htu ▸ hadj) (G.loopless.irrefl u)
              rcases hp t htz htu with htA | htB
              · exact mem_inter.mpr ⟨ht, htA⟩
              · exact absurd (mem_inter.mpr ⟨ht, htB⟩) (fun h => hUb_ne ⟨t, h⟩)
            have h1 := card_le_card hsubU; rw [G.card_neighborFinset_eq_degree] at h1
            have h2 := hrest u huz
            have heqU : Ua = Ca := eq_of_subset_of_card_le inter_subset_right (by omega)
            have hzaU : G.Adj u za := (G.mem_neighborFinset u za).mp (mem_inter.mp (heqU.symm ▸ hzaC)).1
            let D := insert u (insert za Dz)
            have hΔ6 : Δ = 6 := by omega
            have hD_card : D.card ≤ Δ := by
              have h1 := card_insert_le u (insert za Dz); have h2 := card_insert_le za Dz
              change (insert u (insert za Dz)).card ≤ Δ; omega
            have hD_conn : IsConnectedSet G D :=
              isConnectedSet_insert_of_adj G (isConnectedSet_insert_of_adj G hDz_conn hzDz hzza.symm) (mem_insert_self _ _) hzaU
            have hD_dom : IsDomSet G D := isDomSet_of_mem_or_adj_c1 G D fun v => by
              by_cases hvz : v = z; exact Or.inl (mem_insert_of_mem (mem_insert_of_mem (hvz ▸ hzDz)))
              by_cases hvu : v = u; exact Or.inl (hvu ▸ mem_insert_self _ _)
              rcases hp v hvz hvu with hvA | hvB
              · exact Or.inr ⟨u, mem_insert_self _ _, (G.mem_neighborFinset u v).mp (mem_inter.mp (heqU.symm ▸ hvA)).1⟩
              · rcases hDz_dom v hvB with h | ⟨d, hd, hdv⟩
                · exact Or.inl (mem_insert_of_mem (mem_insert_of_mem h))
                · exact Or.inr ⟨d, mem_insert_of_mem (mem_insert_of_mem hd), hdv⟩
            exact False.elim (hLs_cds D hD_card hD_conn hD_dom)

private lemma s5_k1_ca6_close (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z u : V) (huz : u ≠ z)
    (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v)
    (hdz : G.degree z < 5) (hLs : Ls G < 10)
    {Δ : ℕ} (hΔ4 : 4 ≤ Δ) (hΔ7 : Δ ≤ 7) (hn : Fintype.card V = 10 + Δ)
    (Ca Cb : Finset V) (hza : z ∉ Ca) (hzb : z ∉ Cb) (hua : u ∉ Ca) (hub : u ∉ Cb)
    (hdj : Disjoint Ca Cb) (hp : ∀ v : V, v ≠ z → v ≠ u → v ∈ Ca ∨ v ∈ Cb)
    (hcs : Ca.card + Cb.card = 8 + Δ)
    (hnab : ∀ a ∈ Ca, ∀ b ∈ Cb, ¬ G.Adj a b)
    (hCa6 : Ca.card = 6) (hCa_le_Cb : Ca.card ≤ Cb.card)
    (hZa_ne : (G.neighborFinset z ∩ Ca).Nonempty)
    (hOreA : ∀ x ∈ Ca, ∀ y ∈ Ca, x ≠ y → ¬ G.Adj x y →
      Ca.card + 1 ≤ (G.neighborFinset x ∩ Ca).card + (G.neighborFinset y ∩ Ca).card) : IsTraceable G := by
  classical
  have hLs_cds : ∀ D : Finset V, D.card ≤ Δ → IsConnectedSet G D → IsDomSet G D → False := fun D hDc hDconn hDdom => by
    have hls := ls_ge_of_cds G D hDconn hDdom
    have h10 : (10 : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by exact_mod_cast (show 10 ≤ Fintype.card V - D.card by omega)
    linarith [h10.trans hls]
  obtain ⟨hCa_neigh, hCa_sum, hCa_min, hCa_d4Z, hCa_d4U, hCa_d5⟩ :=
    fibre_deg_bounds_c1 G z u hrest Ca Cb hza hua hp hnab
  obtain ⟨hCb_neigh, hCb_sum, hCb_min, hCb_d4Z, hCb_d4U, hCb_d5⟩ :=
    fibre_deg_bounds_c1 G z u hrest Cb Ca hzb hub (fun v h1 h2 => (hp v h1 h2).symm) (fun b hb a ha hab => hnab a ha b hb hab.symm)
  obtain ⟨hAC_ne, hBC_ne, _, _⟩ :=
    fibre_conn_facts_c1 G hConn z u huz Ca Cb hza hzb hua hub hdj hp hnab (card_pos.mp (by omega)) (card_pos.mp (by omega))
  let Za := G.neighborFinset z ∩ Ca
  let Ua := G.neighborFinset u ∩ Ca
  let Zb := G.neighborFinset z ∩ Cb
  let Ub := G.neighborFinset u ∩ Cb
  have hZb_le3 : Zb.card ≤ 3 := by
    dsimp only [Za, Zb]
    have hdjZ : Disjoint (G.neighborFinset z ∩ Ca) (G.neighborFinset z ∩ Cb) := Disjoint.mono inter_subset_right inter_subset_right hdj
    have hsub : (G.neighborFinset z ∩ Ca) ∪ (G.neighborFinset z ∩ Cb) ⊆ G.neighborFinset z := union_subset inter_subset_left inter_subset_left
    have := card_le_card hsub; rw [card_union_of_disjoint hdjZ, G.card_neighborFinset_eq_degree] at this
    have := card_pos.mpr hZa_ne; omega
  have hCb_ge6 : 6 ≤ Cb.card := hCa6 ▸ hCa_le_Cb
  have hCb_le9 : Cb.card ≤ 9 := by omega
  by_cases hUa_ne : Ua.Nonempty
  · by_cases hex_zu_a : ∃ za ∈ Za, ∃ ua ∈ Ua, za ≠ ua
    · obtain ⟨za, hzaZ, ua, huaU, hza_ne_ua⟩ := hex_zu_a
      have hzaC := inter_subset_right hzaZ; have huaC := inter_subset_right huaU
      have hzza : G.Adj z za := (G.mem_neighborFinset z za).mp (mem_inter.mp hzaZ).1
      have huua : G.Adj u ua := (G.mem_neighborFinset u ua).mp (mem_inter.mp huaU).1
      obtain ⟨Pa, hPa0, hPal, hPaC⟩ := ore_hampath_c1 G Ca (by omega) hOreA za ua hzaC huaC hza_ne_ua
      have hDa_ex : ∃ Da ⊆ Ca, ua ∈ Da ∧ Da.card ≤ 2 ∧ IsConnectedSet G Da ∧
          ∀ v ∈ Ca, v ∈ Da ∨ ∃ d ∈ Da, G.Adj d v :=
        six_ore_cds2_s5 G Ca hCa6 hCa_min hOreA ua huaC
      obtain ⟨Da, hDa_sub, huaDa, hDa2, hDa_conn, hDa_dom⟩ := hDa_ex
      by_cases hCb6 : Cb.card = 6
      · by_cases hUb_ne : Ub.Nonempty
        · by_cases hZb_ne : Zb.Nonempty
          · by_cases hOreB : ∀ x ∈ Cb, ∀ y ∈ Cb, x ≠ y → ¬ G.Adj x y →
                Cb.card + 1 ≤ (G.neighborFinset x ∩ Cb).card + (G.neighborFinset y ∩ Cb).card
            · by_cases hex_b : ∃ zb ∈ Zb, ∃ ub ∈ Ub, zb ≠ ub
              · obtain ⟨zb, hzbZ, ub, hubU, hne⟩ := hex_b
                obtain ⟨Pb, hPb0, _, hPbC⟩ := ore_hampath_c1 G Cb (by omega) hOreB ub zb (inter_subset_right hubU) (inter_subset_right hzbZ) hne.symm
                exact hglue_uz_one_c1 G z u huz Ca Cb (by omega) (by omega) hdj hza hzb hua hub (by omega)
                  za ua hzza huua Pa hPa0 hPal hPaC ub ((G.mem_neighborFinset u ub).mp (mem_inter.mp hubU).1) Pb hPb0 hPbC
              · push Not at hex_b
                obtain ⟨w, hwZ⟩ := hZb_ne; obtain ⟨w', hw'U⟩ := hUb_ne
                have hww' : w = w' := by by_contra hne; exact hne (hex_b w hwZ w' hw'U)
                have hwC := inter_subset_right hwZ; have huw : G.Adj u w := hww' ▸ (G.mem_neighborFinset u w').mp (mem_inter.mp hw'U).1
                have hzw : G.Adj z w := (G.mem_neighborFinset z w).mp (mem_inter.mp hwZ).1
                have hdeg5_B : ∀ v ∈ Cb, v ≠ w → 5 ≤ (G.neighborFinset v ∩ Cb).card := fun v hv hvw => by
                  have hvZ : v ∉ G.neighborFinset z := fun h => hvw ((hex_b v (mem_inter.mpr ⟨h, hv⟩) w' hw'U).trans hww'.symm)
                  have hvU : v ∉ G.neighborFinset u := fun h => hvw (hex_b w hwZ v (mem_inter.mpr ⟨h, hv⟩)).symm
                  exact hCb_d5 v (mem_sdiff.mpr ⟨hv, fun h => by rcases mem_union.mp h with h1 | h2; exact hvZ h1; exact hvU h2⟩)
                obtain ⟨Db, _, huDb, hwDb, hDb2, hDb_conn, hDb_dom⟩ := six_zb_eq_ub_singleton_cds_c1 G u Cb hub hCb6 w hwC huw hdeg5_B
                let D := Db ∪ Da
                have hD_card : D.card ≤ Δ := (card_union_le _ _).trans (by omega)
                have hD_conn : IsConnectedSet G D := isConnectedSet_union_adj_s5 G hDb_conn hDa_conn huDb huaDa huua
                have hD_dom : IsDomSet G D := isDomSet_of_mem_or_adj_c1 G D fun v => by
                  by_cases hvz : v = z; exact Or.inr ⟨w, mem_union_left _ hwDb, hvz ▸ hzw.symm⟩
                  by_cases hvu : v = u; exact Or.inl (mem_union_left _ (hvu ▸ huDb))
                  rcases hp v hvz hvu with hvA | hvB
                  · rcases hDa_dom v hvA with h | ⟨d, hd, hdv⟩; exact Or.inl (mem_union_right _ h); exact Or.inr ⟨d, mem_union_right _ hd, hdv⟩
                  · rcases hDb_dom v hvB with h | ⟨d, hd, hdv⟩; exact Or.inl (mem_union_left _ h); exact Or.inr ⟨d, mem_union_left _ hd, hdv⟩
                exact False.elim (hLs_cds D hD_card hD_conn hD_dom)
            · push Not at hOreB
              obtain ⟨x, hxC, y, hyC, hxy, _, _⟩ := hOreB
              have hboth : ∀ v ∈ Cb, (G.neighborFinset v ∩ Cb).card = 3 → G.Adj z v ∧ G.Adj u v := fun v hv h3 => by
                constructor
                · by_contra hnz; have := hCb_d4Z v (mem_sdiff.mpr ⟨hv, fun h => hnz ((G.mem_neighborFinset z v).mp h)⟩); omega
                · by_contra hnu; have := hCb_d4U v (mem_sdiff.mpr ⟨hv, fun h => hnu ((G.mem_neighborFinset u v).mp h)⟩); omega
              have hx3 := hCb_min x hxC; have hy3 := hCb_min y hyC
              obtain ⟨hzx, hux⟩ := hboth x hxC (by omega); obtain ⟨hzy, huy⟩ := hboth y hyC (by omega)
              obtain ⟨zb, ub, Pb, _, _, _, _, huub, _, hPbl, hPbC⟩ :=
                k1_nonOre6_path_s5 G z u hrest Cb Ca hzb hub (fun v h1 h2 => (hp v h1 h2).symm)
                  (fun b hb a ha hab => hnab a ha b hb hab.symm) hCb6 hCb_min x y hxC hyC hxy hzx hux hzy huy
              exact hglue_uz_one_c1 G z u huz Ca Cb (by omega) (by omega) hdj hza hzb hua hub (by omega)
                za ua hzza huua Pa hPa0 hPal hPaC ub huub Pb.reverse (by simpa [PathVec.reverse] using hPbl) (fun i => hPbC _)
          · -- `Zb = ∅`, `Ub.Nonempty`, `Cb = 6`: `Ore Cb`!
            have hCb_d4 : ∀ v ∈ Cb, 4 ≤ (G.neighborFinset v ∩ Cb).card := fun v hv =>
              hCb_d4Z v (mem_sdiff.mpr ⟨hv, fun h => hZb_ne ⟨v, mem_inter.mpr ⟨h, hv⟩⟩⟩)
            have hOreB : ∀ x ∈ Cb, ∀ y ∈ Cb, x ≠ y → ¬ G.Adj x y →
                Cb.card + 1 ≤ (G.neighborFinset x ∩ Cb).card + (G.neighborFinset y ∩ Cb).card := fun x hx y hy _ _ => by
              have := hCb_d4 x hx; have := hCb_d4 y hy; omega
            obtain ⟨ub, hubU⟩ := hUb_ne; have hubC := inter_subset_right hubU
            obtain ⟨b2, hb2⟩ := card_pos.mp (by rw [card_erase_of_mem hubC, hCb6]; omega : 0 < (Cb.erase ub).card)
            obtain ⟨Pb, hPb0, _, hPbC⟩ := ore_hampath_c1 G Cb (by omega) hOreB ub b2 hubC (mem_erase.mp hb2).2 (mem_erase.mp hb2).1.symm
            exact hglue_uz_one_c1 G z u huz Ca Cb (by omega) (by omega) hdj hza hzb hua hub (by omega)
              za ua hzza huua Pa hPa0 hPal hPaC ub ((G.mem_neighborFinset u ub).mp (mem_inter.mp hubU).1) Pb hPb0 hPbC
        · -- `Ub = ∅`, `Cb = 6`: `Zb.Nonempty` and `Ore Cb`!
          have hZb_ne : Zb.Nonempty := hBC_ne.resolve_right hUb_ne
          have hCb_d4 : ∀ v ∈ Cb, 4 ≤ (G.neighborFinset v ∩ Cb).card := fun v hv =>
            hCb_d4U v (mem_sdiff.mpr ⟨hv, fun h => hUb_ne ⟨v, mem_inter.mpr ⟨h, hv⟩⟩⟩)
          have hOreB : ∀ x ∈ Cb, ∀ y ∈ Cb, x ≠ y → ¬ G.Adj x y →
              Cb.card + 1 ≤ (G.neighborFinset x ∩ Cb).card + (G.neighborFinset y ∩ Cb).card := fun x hx y hy _ _ => by
            have := hCb_d4 x hx; have := hCb_d4 y hy; omega
          obtain ⟨zb, hzbZ⟩ := hZb_ne; have hzbC := inter_subset_right hzbZ
          obtain ⟨b2, hb2⟩ := card_pos.mp (by rw [card_erase_of_mem hzbC, hCb6]; omega : 0 < (Cb.erase zb).card)
          obtain ⟨Pb, hPb0, _, hPbC⟩ := ore_hampath_c1 G Cb (by omega) hOreB zb b2 hzbC (mem_erase.mp hb2).2 (mem_erase.mp hb2).1.symm
          exact hglue_uz_one_c1 G u z huz.symm Ca Cb (by omega) (by omega) hdj hua hub hza hzb (by omega)
            ua za huua hzza Pa.reverse (by simp [PathVec.reverse]; exact hPal)
            (by simp [PathVec.reverse]; exact hPa0) (fun i => hPaC _)
            zb ((G.mem_neighborFinset z zb).mp (mem_inter.mp hzbZ).1) Pb hPb0 hPbC
      · by_cases hCb7 : Cb.card = 7
        · by_cases hUb_ne : Ub.Nonempty
          · by_cases hZb_ne : Zb.Nonempty
            · by_cases hOreB : ∀ x ∈ Cb, ∀ y ∈ Cb, x ≠ y → ¬ G.Adj x y →
                  Cb.card + 1 ≤ (G.neighborFinset x ∩ Cb).card + (G.neighborFinset y ∩ Cb).card
              · by_cases hex_b : ∃ zb ∈ Zb, ∃ ub ∈ Ub, zb ≠ ub
                · obtain ⟨zb, hzbZ, ub, hubU, hne⟩ := hex_b
                  obtain ⟨Pb, hPb0, _, hPbC⟩ := ore_hampath_c1 G Cb (by omega) hOreB ub zb (inter_subset_right hubU) (inter_subset_right hzbZ) hne.symm
                  exact hglue_uz_one_c1 G z u huz Ca Cb (by omega) (by omega) hdj hza hzb hua hub (by omega)
                    za ua hzza huua Pa hPa0 hPal hPaC ub ((G.mem_neighborFinset u ub).mp (mem_inter.mp hubU).1) Pb hPb0 hPbC
                · push Not at hex_b
                  obtain ⟨w, hwZ⟩ := hZb_ne; obtain ⟨w', hw'U⟩ := hUb_ne
                  have hww' : w = w' := by by_contra hne; exact hne (hex_b w hwZ w' hw'U)
                  have hwC := inter_subset_right hwZ; have huw : G.Adj u w := hww' ▸ (G.mem_neighborFinset u w').mp (mem_inter.mp hw'U).1
                  have hzw : G.Adj z w := (G.mem_neighborFinset z w).mp (mem_inter.mp hwZ).1
                  have hdeg5_B : ∀ v ∈ Cb, v ≠ w → 5 ≤ (G.neighborFinset v ∩ Cb).card := fun v hv hvw => by
                    have hvZ : v ∉ G.neighborFinset z := fun h => hvw ((hex_b v (mem_inter.mpr ⟨h, hv⟩) w' hw'U).trans hww'.symm)
                    have hvU : v ∉ G.neighborFinset u := fun h => hvw (hex_b w hwZ v (mem_inter.mpr ⟨h, hv⟩)).symm
                    exact hCb_d5 v (mem_sdiff.mpr ⟨hv, fun h => by rcases mem_union.mp h with h1 | h2; exact hvZ h1; exact hvU h2⟩)
                  obtain ⟨Db, _, huDb, hwDb, hDb3, hDb_conn, hDb_dom⟩ := seven_zb_eq_ub_singleton_cds_c1 G u Cb hub hCb7 w hwC huw (hCb_min w hwC) hdeg5_B
                  let D := Db ∪ Da
                  have hD_card : D.card ≤ Δ := (card_union_le _ _).trans (by omega)
                  have hD_conn : IsConnectedSet G D := isConnectedSet_union_adj_s5 G hDb_conn hDa_conn huDb huaDa huua
                  have hD_dom : IsDomSet G D := isDomSet_of_mem_or_adj_c1 G D fun v => by
                    by_cases hvz : v = z; exact Or.inr ⟨w, mem_union_left _ hwDb, hvz ▸ hzw.symm⟩
                    by_cases hvu : v = u; exact Or.inl (mem_union_left _ (hvu ▸ huDb))
                    rcases hp v hvz hvu with hvA | hvB
                    · rcases hDa_dom v hvA with h | ⟨d, hd, hdv⟩; exact Or.inl (mem_union_right _ h); exact Or.inr ⟨d, mem_union_right _ hd, hdv⟩
                    · rcases hDb_dom v hvB with h | ⟨d, hd, hdv⟩; exact Or.inl (mem_union_left _ h); exact Or.inr ⟨d, mem_union_left _ hd, hdv⟩
                  exact False.elim (hLs_cds D hD_card hD_conn hD_dom)
              · push Not at hOreB
                obtain ⟨x, hxC, y, hyC, hxy, hnxy, hsum_lt⟩ := hOreB
                obtain ⟨zb, ub, Pb, _, _, _, _, huub, _, hPbl, hPbC⟩ :=
                  k1_nonOre7_path_s5 G z u hrest hdz Cb Ca hzb hub (fun v h1 h2 => (hp v h1 h2).symm)
                    (fun b hb a ha hab => hnab a ha b hb hab.symm) hCb7 hCb_min x y hxC hyC hxy hnxy hsum_lt
                exact hglue_uz_one_c1 G z u huz Ca Cb (by omega) (by omega) hdj hza hzb hua hub (by omega)
                  za ua hzza huua Pa hPa0 hPal hPaC ub huub Pb.reverse (by simpa [PathVec.reverse] using hPbl) (fun i => hPbC _)
            · have hCb_d4 : ∀ v ∈ Cb, 4 ≤ (G.neighborFinset v ∩ Cb).card := fun v hv =>
                hCb_d4Z v (mem_sdiff.mpr ⟨hv, fun h => hZb_ne ⟨v, mem_inter.mpr ⟨h, hv⟩⟩⟩)
              have hOreB : ∀ x ∈ Cb, ∀ y ∈ Cb, x ≠ y → ¬ G.Adj x y →
                  Cb.card + 1 ≤ (G.neighborFinset x ∩ Cb).card + (G.neighborFinset y ∩ Cb).card := fun x hx y hy _ _ => by
                have := hCb_d4 x hx; have := hCb_d4 y hy; omega
              obtain ⟨ub, hubU⟩ := hUb_ne; have hubC := inter_subset_right hubU
              obtain ⟨b2, hb2⟩ := card_pos.mp (by rw [card_erase_of_mem hubC, hCb7]; omega : 0 < (Cb.erase ub).card)
              obtain ⟨Pb, hPb0, _, hPbC⟩ := ore_hampath_c1 G Cb (by omega) hOreB ub b2 hubC (mem_erase.mp hb2).2 (mem_erase.mp hb2).1.symm
              exact hglue_uz_one_c1 G z u huz Ca Cb (by omega) (by omega) hdj hza hzb hua hub (by omega)
                za ua hzza huua Pa hPa0 hPal hPaC ub ((G.mem_neighborFinset u ub).mp (mem_inter.mp hubU).1) Pb hPb0 hPbC
          · have hZb_ne : Zb.Nonempty := hBC_ne.resolve_right hUb_ne
            have hCb_d4 : ∀ v ∈ Cb, 4 ≤ (G.neighborFinset v ∩ Cb).card := fun v hv =>
              hCb_d4U v (mem_sdiff.mpr ⟨hv, fun h => hUb_ne ⟨v, mem_inter.mpr ⟨h, hv⟩⟩⟩)
            have hOreB : ∀ x ∈ Cb, ∀ y ∈ Cb, x ≠ y → ¬ G.Adj x y →
                Cb.card + 1 ≤ (G.neighborFinset x ∩ Cb).card + (G.neighborFinset y ∩ Cb).card := fun x hx y hy _ _ => by
              have := hCb_d4 x hx; have := hCb_d4 y hy; omega
            obtain ⟨zb, hzbZ⟩ := hZb_ne; have hzbC := inter_subset_right hzbZ
            obtain ⟨b2, hb2⟩ := card_pos.mp (by rw [card_erase_of_mem hzbC, hCb7]; omega : 0 < (Cb.erase zb).card)
            obtain ⟨Pb, hPb0, _, hPbC⟩ := ore_hampath_c1 G Cb (by omega) hOreB zb b2 hzbC (mem_erase.mp hb2).2 (mem_erase.mp hb2).1.symm
            exact hglue_uz_one_c1 G u z huz.symm Ca Cb (by omega) (by omega) hdj hua hub hza hzb (by omega)
              ua za huua hzza Pa.reverse (by simp [PathVec.reverse]; exact hPal)
              (by simp [PathVec.reverse]; exact hPa0) (fun i => hPaC _)
              zb ((G.mem_neighborFinset z zb).mp (mem_inter.mp hzbZ).1) Pb hPb0 hPbC
        · by_cases hCb8 : Cb.card = 8
          · by_cases hUb_ne : Ub.Nonempty
            · by_cases hZb_ne : Zb.Nonempty
              · by_cases hUb4 : 4 ≤ Ub.card
                · have hdec := k1_eight_path_or_cycle_s5 G z u hrest hdz Ca Cb hzb hub hp hnab hCb8 hCb_min
                  rcases hdec with hCyc | ⟨zb, ub, Pb, _, _, _, _, huub, _, hPbl, hPbC⟩
                  · obtain ⟨Cyc⟩ := hCyc
                    obtain ⟨zb, ub, Pb, _, hubU, _, _, hPbl, hPbC⟩ :=
                      eight_cycs_zu_of_ub_ge4_s5 G Cb Zb Ub hCb8 inter_subset_right inter_subset_right hZb_ne hUb4 hCb_sum Cyc
                    exact hglue_uz_one_c1 G z u huz Ca Cb (by omega) (by omega) hdj hza hzb hua hub (by omega)
                      za ua hzza huua Pa hPa0 hPal hPaC ub ((G.mem_neighborFinset u ub).mp (mem_inter.mp hubU).1)
                      Pb.reverse (by simpa [PathVec.reverse] using hPbl) (fun i => hPbC _)
                  · exact hglue_uz_one_c1 G z u huz Ca Cb (by omega) (by omega) hdj hza hzb hua hub (by omega)
                      za ua hzza huua Pa hPa0 hPal hPaC ub huub Pb.reverse (by simpa [PathVec.reverse] using hPbl) (fun i => hPbC _)
                · have hUb3 : Ub.card ≤ 3 := by omega
                  obtain ⟨Db, _, huDb, hDbZ, hDb4, hDb_conn, hDb_dom⟩ :=
                    eight_cds_zu_le4_s5 G u Cb Zb hub hCb8 inter_subset_right hZb_ne hZb_le3 hUb_ne hCb_sum
                  let D := Db ∪ Da
                  have hD_card : D.card ≤ Δ := (card_union_le _ _).trans (by omega)
                  have hD_conn : IsConnectedSet G D := isConnectedSet_union_adj_s5 G hDb_conn hDa_conn huDb huaDa huua
                  have hD_dom : IsDomSet G D := isDomSet_of_mem_or_adj_c1 G D fun v => by
                    by_cases hvz : v = z
                    · obtain ⟨w, hw⟩ := hDbZ
                      exact Or.inr ⟨w, mem_union_left _ (mem_inter.mp hw).1, hvz ▸ ((G.mem_neighborFinset z w).mp (mem_inter.mp (mem_inter.mp hw).2).1).symm⟩
                    · by_cases hvu : v = u; exact Or.inl (mem_union_left _ (hvu ▸ huDb))
                      rcases hp v hvz hvu with hvA | hvB
                      · rcases hDa_dom v hvA with h | ⟨d, hd, hdv⟩; exact Or.inl (mem_union_right _ h); exact Or.inr ⟨d, mem_union_right _ hd, hdv⟩
                      · rcases hDb_dom v hvB with h | ⟨d, hd, hdv⟩; exact Or.inl (mem_union_left _ h); exact Or.inr ⟨d, mem_union_left _ hd, hdv⟩
                  exact False.elim (hLs_cds D hD_card hD_conn hD_dom)
              · have hCb_d4 : ∀ v ∈ Cb, 4 ≤ (G.neighborFinset v ∩ Cb).card := fun v hv =>
                  hCb_d4Z v (mem_sdiff.mpr ⟨hv, fun h => hZb_ne ⟨v, mem_inter.mpr ⟨h, hv⟩⟩⟩)
                have hdeg3_le4 : (Cb.filter (fun v => (G.neighborFinset v ∩ Cb).card = 3)).card ≤ 4 := by
                  have h0 : Cb.filter (fun v => (G.neighborFinset v ∩ Cb).card = 3) = ∅ :=
                    filter_eq_empty_iff.mpr fun v hv h3 => by have := hCb_d4 v hv; omega
                  rw [h0, card_empty]; omega
                rcases eight_vert_deg3_dichotomy_s5 G Cb hCb8 hCb_min hdeg3_le4 with hCyc | ⟨P, hP0, _⟩
                · obtain ⟨Cyc⟩ := hCyc; obtain ⟨ub, hubU⟩ := hUb_ne
                  obtain ⟨Pb, hPb0, hPbC⟩ := cyc8_hampath_start_c1 G Cb hCb8 Cyc ub (inter_subset_right hubU)
                  exact hglue_uz_one_c1 G z u huz Ca Cb (by omega) (by omega) hdj hza hzb hua hub (by omega)
                    za ua hzza huua Pa hPa0 hPal hPaC ub ((G.mem_neighborFinset u ub).mp (mem_inter.mp hubU).1) Pb hPb0 hPbC
                · exfalso; rw [induce_deg_eq_inter_c1] at hP0; have := hCb_d4 (P.f 0).1 (P.f 0).2; omega
            · have hZb_ne : Zb.Nonempty := hBC_ne.resolve_right hUb_ne
              have hCb_d4 : ∀ v ∈ Cb, 4 ≤ (G.neighborFinset v ∩ Cb).card := fun v hv =>
                hCb_d4U v (mem_sdiff.mpr ⟨hv, fun h => hUb_ne ⟨v, mem_inter.mpr ⟨h, hv⟩⟩⟩)
              have hdeg3_le4 : (Cb.filter (fun v => (G.neighborFinset v ∩ Cb).card = 3)).card ≤ 4 := by
                have h0 : Cb.filter (fun v => (G.neighborFinset v ∩ Cb).card = 3) = ∅ :=
                  filter_eq_empty_iff.mpr fun v hv h3 => by have := hCb_d4 v hv; omega
                rw [h0, card_empty]; omega
              rcases eight_vert_deg3_dichotomy_s5 G Cb hCb8 hCb_min hdeg3_le4 with hCyc | ⟨P, hP0, _⟩
              · obtain ⟨Cyc⟩ := hCyc; obtain ⟨zb, hzbZ⟩ := hZb_ne
                obtain ⟨Pb, hPb0, hPbC⟩ := cyc8_hampath_start_c1 G Cb hCb8 Cyc zb (inter_subset_right hzbZ)
                exact hglue_uz_one_c1 G u z huz.symm Ca Cb (by omega) (by omega) hdj hua hub hza hzb (by omega)
                  ua za huua hzza Pa.reverse (by simp [PathVec.reverse]; exact hPal)
                  (by simp [PathVec.reverse]; exact hPa0) (fun i => hPaC _)
                  zb ((G.mem_neighborFinset z zb).mp (mem_inter.mp hzbZ).1) Pb hPb0 hPbC
              · exfalso; rw [induce_deg_eq_inter_c1] at hP0; have := hCb_d4 (P.f 0).1 (P.f 0).2; omega
          · -- `Cb = 9, Δ = 7`!
            have hCb9 : Cb.card = 9 := by omega
            by_cases hUb_ne : Ub.Nonempty
            · by_cases hZb_ne : Zb.Nonempty
              · obtain ⟨Db, _, huDb, hDbZ, hDb5, hDb_conn, hDb_dom⟩ :=
                  nine_cds_zu_le5_c1 G hConn z u huz Ca Cb hzb hub hdj hp hnab hCb9 hCb_min hCb_d4Z hCb_d4U hCb_d5 hZb_ne
                    (show (G.neighborFinset z ∩ Cb).card ≤ 4 from Nat.le_succ_of_le hZb_le3) hUb_ne
                let D := Db ∪ Da
                have hD_card : D.card ≤ Δ := (card_union_le _ _).trans (by omega)
                have hD_conn : IsConnectedSet G D := isConnectedSet_union_adj_s5 G hDb_conn hDa_conn huDb huaDa huua
                have hD_dom : IsDomSet G D := isDomSet_of_mem_or_adj_c1 G D fun v => by
                  by_cases hvz : v = z
                  · obtain ⟨w, hw⟩ := hDbZ
                    exact Or.inr ⟨w, mem_union_left _ (mem_inter.mp hw).1, hvz ▸ ((G.mem_neighborFinset z w).mp (mem_inter.mp hw).2).symm⟩
                  · by_cases hvu : v = u; exact Or.inl (mem_union_left _ (hvu ▸ huDb))
                    rcases hp v hvz hvu with hvA | hvB
                    · rcases hDa_dom v hvA with h | ⟨d, hd, hdv⟩; exact Or.inl (mem_union_right _ h); exact Or.inr ⟨d, mem_union_right _ hd, hdv⟩
                    · rcases hDb_dom v hvB with h | ⟨d, hd, hdv⟩; exact Or.inl (mem_union_left _ h); exact Or.inr ⟨d, mem_union_left _ hd, hdv⟩
                exact False.elim (hLs_cds D hD_card hD_conn hD_dom)
              · have hCb_d4 : ∀ v ∈ Cb, 4 ≤ (G.neighborFinset v ∩ Cb).card := fun v hv =>
                  hCb_d4Z v (mem_sdiff.mpr ⟨hv, fun h => hZb_ne ⟨v, mem_inter.mpr ⟨h, hv⟩⟩⟩)
                have hCb_d5_nU : ∀ v ∈ Cb \ Ub, 5 ≤ (G.neighborFinset v ∩ Cb).card := fun v hv =>
                  hCb_d5 v (mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1, fun h => by
                    rcases mem_union.mp h with hz | hu
                    · exact hZb_ne ⟨v, mem_inter.mpr ⟨hz, (mem_sdiff.mp hv).1⟩⟩
                    · exact (mem_sdiff.mp hv).2 (mem_inter.mpr ⟨hu, (mem_sdiff.mp hv).1⟩)⟩)
                obtain ⟨u1, hu1U, Pb, hPb0, hPbC⟩ := nine_dirac_hampath_u_s5 G u Cb hCb9 hCb_d4 hCb_d5_nU hUb_ne
                exact hglue_uz_one_c1 G z u huz Ca Cb (by omega) (by omega) hdj hza hzb hua hub (by omega)
                  za ua hzza huua Pa hPa0 hPal hPaC u1 ((G.mem_neighborFinset u u1).mp (mem_inter.mp hu1U).1) Pb hPb0 hPbC
            · have hZb_ne : Zb.Nonempty := hBC_ne.resolve_right hUb_ne
              have hCb_d4 : ∀ v ∈ Cb, 4 ≤ (G.neighborFinset v ∩ Cb).card := fun v hv =>
                hCb_d4U v (mem_sdiff.mpr ⟨hv, fun h => hUb_ne ⟨v, mem_inter.mpr ⟨h, hv⟩⟩⟩)
              have hCb_conn : (G.induce (Cb : Set V)).Connected := by
                let H := G.induce (Cb : Set V)
                have hcardC : Fintype.card (Cb : Set V) = 9 := (Fintype.card_coe Cb).trans hCb9
                haveI : Nonempty (Cb : Set V) := Fintype.card_pos_iff.mp (by rw [hcardC]; omega)
                obtain ⟨v0⟩ := ‹Nonempty (Cb : Set V)›
                let K := Finset.univ.filter (fun w : (Cb : Set V) => H.Reachable v0 w)
                have hcomp5 : ∀ A : Finset (Cb : Set V), A.Nonempty →
                    (∀ x ∈ A, ∀ y : (Cb : Set V), H.Adj x y → y ∈ A) → 5 ≤ A.card := fun A ⟨a0, ha0⟩ hcl => by
                  have hsub : insert a0 (H.neighborFinset a0) ⊆ A := fun t ht => by
                    rcases mem_insert.mp ht with rfl | ht'; exact ha0
                    exact hcl a0 ha0 t ((H.mem_neighborFinset a0 t).mp ht')
                  have han : a0 ∉ H.neighborFinset a0 := fun h => H.irrefl ((H.mem_neighborFinset a0 a0).mp h)
                  have h1 := card_le_card hsub; rw [card_insert_of_notMem han, H.card_neighborFinset_eq_degree, induce_deg_eq_inter_c1] at h1
                  have := hCb_d4 a0.1 a0.2; omega
                by_contra hnc
                have hK_ne : K.Nonempty := ⟨v0, mem_filter.mpr ⟨mem_univ _, Reachable.refl _⟩⟩
                have hKc_ne : (Finset.univ \ K).Nonempty := by
                  by_contra he; rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at he
                  exact hnc (SimpleGraph.Connected.mk fun a b =>
                    (mem_filter.mp (he (mem_univ a))).2.symm.trans (mem_filter.mp (he (mem_univ b))).2)
                have h1 := hcomp5 K hK_ne fun x hx y hxy => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.trans hxy.reachable⟩
                have h2 := hcomp5 (Finset.univ \ K) hKc_ne fun x hx y hxy =>
                  mem_sdiff.mpr ⟨mem_univ _, fun hy => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2.trans hxy.symm.reachable⟩)⟩
                have hsum : K.card + (Finset.univ \ K).card = 9 := by
                  have := card_sdiff_add_card_inter Finset.univ K; rw [univ_inter, card_univ, hcardC] at this; omega
                omega
              obtain ⟨_, h2⟩ := nine_cds_from_hub_s5 G Cb Zb ∅ z hzb hCb9 hCb_conn inter_subset_right
                (fun w hw => (G.mem_neighborFinset z w).mp (mem_inter.mp hw).1) (empty_subset _) (by simp) hCb_d4
                (fun v hv => hCb_d5 v (mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1, fun h => by
                  rcases mem_union.mp h with hz | hu
                  · exact (mem_sdiff.mp hv).2 (mem_union_left _ (mem_inter.mpr ⟨hz, (mem_sdiff.mp hv).1⟩))
                  · exact hUb_ne ⟨v, mem_inter.mpr ⟨hu, (mem_sdiff.mp hv).1⟩⟩⟩)) hZb_ne
              obtain ⟨Dz, hDz_sub, hzDz, hDz4, hDz_conn, hDz_dom⟩ := h2 rfl
              let D := Dz ∪ insert za Da
              have hD_card : D.card ≤ Δ := (card_union_le _ _).trans (by have := card_insert_le za Da; omega)
              have hza_conn : IsConnectedSet G (insert za Da) := by
                rcases hDa_dom za hzaC with h | ⟨d, hd, hdz⟩
                · rwa [insert_eq_of_mem h]
                · exact isConnectedSet_insert_of_adj G hDa_conn hd hdz.symm
              have hD_conn : IsConnectedSet G D :=
                isConnectedSet_union_adj_s5 G hDz_conn hza_conn hzDz (mem_insert_self _ _) hzza
              have hD_dom : IsDomSet G D := isDomSet_of_mem_or_adj_c1 G D fun v => by
                by_cases hvz : v = z; exact Or.inl (mem_union_left _ (hvz ▸ hzDz))
                by_cases hvu : v = u; exact Or.inr ⟨ua, mem_union_right _ (mem_insert_of_mem huaDa), hvu ▸ huua.symm⟩
                rcases hp v hvz hvu with hvA | hvB
                · rcases hDa_dom v hvA with h | ⟨d, hd, hdv⟩
                  · exact Or.inl (mem_union_right _ (mem_insert_of_mem h))
                  · exact Or.inr ⟨d, mem_union_right _ (mem_insert_of_mem hd), hdv⟩
                · rcases hDz_dom v hvB with h | ⟨d, hd, hdv⟩
                  · exact Or.inl (mem_union_left _ h)
                  · exact Or.inr ⟨d, mem_union_left _ hd, hdv⟩
              exact False.elim (hLs_cds D hD_card hD_conn hD_dom)
    · -- `Za = Ua = {w}` (`∀ v ∈ Ca \ {w}, 5 ≤ deg_Ca(v)` → `{u, w}` size 2 dominates `Ca` and `z`, and `3 ≤ Ub.card`!)
      push Not at hex_zu_a
      obtain ⟨w, hwZ⟩ := hZa_ne; obtain ⟨w', hw'U⟩ := hUa_ne
      have hww' : w = w' := by by_contra hne; exact hne (hex_zu_a w hwZ w' hw'U)
      have hwC := inter_subset_right hwZ; have huw : G.Adj u w := hww' ▸ (G.mem_neighborFinset u w').mp (mem_inter.mp hw'U).1
      have hzw : G.Adj z w := (G.mem_neighborFinset z w).mp (mem_inter.mp hwZ).1
      have hdeg5_A : ∀ v ∈ Ca, v ≠ w → 5 ≤ (G.neighborFinset v ∩ Ca).card := fun v hv hvw => by
        have hvZ : v ∉ G.neighborFinset z := fun h => hvw ((hex_zu_a v (mem_inter.mpr ⟨h, hv⟩) w' hw'U).trans hww'.symm)
        have hvU : v ∉ G.neighborFinset u := fun h => hvw (hex_zu_a w hwZ v (mem_inter.mpr ⟨h, hv⟩)).symm
        exact hCa_d5 v (mem_sdiff.mpr ⟨hv, fun h => by rcases mem_union.mp h with h1 | h2; exact hvZ h1; exact hvU h2⟩)
      obtain ⟨Da, _, huDa, hwDa, hDa2, hDa_conn, hDa_dom⟩ := six_zb_eq_ub_singleton_cds_c1 G u Ca hua hCa6 w hwC huw hdeg5_A
      have hUa_sub_w : Ua ⊆ {w} := fun v hv => mem_singleton.mpr (hex_zu_a w hwZ v hv).symm
      have hUa_le1 : Ua.card ≤ 1 := (card_le_card hUa_sub_w).trans (card_singleton _).le
      have hUb3 : 3 ≤ Ub.card := by
        have hsub : G.neighborFinset u ⊆ insert z (Ua ∪ Ub) := fun t ht => by
          have hadj := (G.mem_neighborFinset u t).mp ht
          by_cases htz : t = z; exact htz ▸ mem_insert_self _ _
          by_cases htu : t = u; exact absurd (htu ▸ hadj) (G.loopless.irrefl u)
          rcases hp t htz htu with htA | htB
          · exact mem_insert_of_mem (mem_union_left _ (mem_inter.mpr ⟨ht, htA⟩))
          · exact mem_insert_of_mem (mem_union_right _ (mem_inter.mpr ⟨ht, htB⟩))
        have h1 := (card_le_card hsub).trans (card_insert_le _ _); rw [G.card_neighborFinset_eq_degree] at h1
        have h2 := card_union_le Ua Ub; have h3 := hrest u huz; omega
      have hUb_ne : Ub.Nonempty := card_pos.mp (by omega)
      have h_glue_w : ∀ Db : Finset V, Db ⊆ insert u Cb → u ∈ Db → Db.card + 1 ≤ Δ →
          IsConnectedSet G Db → (∀ v ∈ Cb, v ∈ Db ∨ ∃ d ∈ Db, G.Adj d v) → False := fun Db hDb_sub huDb hcard hDb_conn hDb_dom => by
        let D := Db ∪ Da
        have hD_card : D.card ≤ Δ := by
          have h1 := card_union_le Db (Da.erase u)
          have hDeq : Db ∪ Da = Db ∪ Da.erase u := by
            ext x; simp only [mem_union, mem_erase]
            exact ⟨fun h => by rcases h with h | h; exact Or.inl h; by_cases hxu : x = u; exact Or.inl (hxu ▸ huDb); exact Or.inr ⟨hxu, h⟩,
                   fun h => by rcases h with h | h; exact Or.inl h; exact Or.inr h.2⟩
          have h2 := card_erase_of_mem huDa
          change (Db ∪ Da).card ≤ Δ; rw [hDeq]; omega
        have hD_conn : IsConnectedSet G D := isConnectedSet_union_shared_c1' G hDb_conn hDa_conn huDb huDa
        have hD_dom : IsDomSet G D := isDomSet_of_mem_or_adj_c1 G D fun v => by
          by_cases hvz : v = z; exact Or.inr ⟨w, mem_union_right _ hwDa, hvz ▸ hzw.symm⟩
          by_cases hvu : v = u; exact Or.inl (mem_union_left _ (hvu ▸ huDb))
          rcases hp v hvz hvu with hvA | hvB
          · rcases hDa_dom v hvA with h | ⟨d, hd, hdv⟩; exact Or.inl (mem_union_right _ h); exact Or.inr ⟨d, mem_union_right _ hd, hdv⟩
          · rcases hDb_dom v hvB with h | ⟨d, hd, hdv⟩; exact Or.inl (mem_union_left _ h); exact Or.inr ⟨d, mem_union_left _ hd, hdv⟩
        exact hLs_cds D hD_card hD_conn hD_dom
      by_cases hCb6 : Cb.card = 6
      · obtain ⟨Db, h1, h2, h3, h4, h5⟩ := six_ub_ge3_cds_c1 G u Cb hub hCb6 hUb3 hCb_d4U
        exact False.elim (h_glue_w Db h1 h2 (by omega) h4 h5)
      · by_cases hZb_ne : Zb.Nonempty
        · by_cases hCb7 : Cb.card = 7
          · obtain ⟨Db, h1, h2, _, h4, h5, h6⟩ := seven_cds_zu_le4_s5 G u Cb Zb hub hCb7 inter_subset_right hZb_ne (by omega) hUb_ne hCb_sum
            exact False.elim (h_glue_w Db h1 h2 (by omega) h5 h6)
          · by_cases hCb8 : Cb.card = 8
            · obtain ⟨Db, h1, h2, _, h4, h5, h6⟩ := eight_cds_zu_le5_s5 G u Cb Zb hub hCb8 inter_subset_right hZb_ne (by omega) hUb_ne hCb_sum
              exact False.elim (h_glue_w Db h1 h2 (by omega) h5 h6)
            · have hCb9 : Cb.card = 9 := by omega
              obtain ⟨Db, h1, h2, _, h4, h5, h6⟩ := nine_cds_zu_le5_c1 G hConn z u huz Ca Cb hzb hub hdj hp hnab hCb9 hCb_min hCb_d4Z hCb_d4U hCb_d5 hZb_ne
                (show (G.neighborFinset z ∩ Cb).card ≤ 4 from Nat.le_succ_of_le hZb_le3) hUb_ne
              exact False.elim (h_glue_w Db h1 h2 (by omega) h5 h6)
        · have hCb_no_z : ∀ v ∈ Cb, ¬ G.Adj z v := fun v hv hzv => hZb_ne ⟨v, mem_inter.mpr ⟨(G.mem_neighborFinset z v).mpr hzv, hv⟩⟩
          obtain ⟨Db, hDb_sub, hDb_c, hDb_conn, hDb_dom⟩ :=
            cds_of_no_z_nbr_s5 G z u hrest Cb Ca hzb hub (fun v h1 h2 => (hp v h1 h2).symm)
              (fun b hb a ha hab => hnab a ha b hb hab.symm) (by omega) (by omega) hCb_no_z hUb_ne
          exact False.elim (h_glue_w (insert u Db) (insert_subset (mem_insert_self _ _) (fun x hx => mem_insert_of_mem (hDb_sub hx)))
            (mem_insert_self _ _) (by have := card_insert_le u Db; omega) hDb_conn hDb_dom)
  · -- `Ua = ∅`, so `4 ≤ Ub.card`!
    have hUb4 : 4 ≤ Ub.card := by
      have hsub : G.neighborFinset u ⊆ insert z Ub := fun t ht => by
        have hadj := (G.mem_neighborFinset u t).mp ht
        by_cases htz : t = z; exact htz ▸ mem_insert_self _ _
        by_cases htu : t = u; exact absurd (htu ▸ hadj) (G.loopless.irrefl u)
        rcases hp t htz htu with htA | htB
        · exact absurd ⟨t, mem_inter.mpr ⟨ht, htA⟩⟩ hUa_ne
        · exact mem_insert_of_mem (mem_inter.mpr ⟨ht, htB⟩)
      have h1 := (card_le_card hsub).trans (card_insert_le _ _); rw [G.card_neighborFinset_eq_degree] at h1
      have h2 := hrest u huz; omega
    have hUb_ne : Ub.Nonempty := card_pos.mp (by omega)
    have hCa_d4 : ∀ v ∈ Ca, 4 ≤ (G.neighborFinset v ∩ Ca).card := fun v hv =>
      hCa_d4U v (mem_sdiff.mpr ⟨hv, fun h => hUa_ne ⟨v, mem_inter.mpr ⟨h, hv⟩⟩⟩)
    obtain ⟨za, hzaZ⟩ := hZa_ne; have hzaC := inter_subset_right hzaZ
    have hzza : G.Adj z za := (G.mem_neighborFinset z za).mp (mem_inter.mp hzaZ).1
    obtain ⟨a2, ha2⟩ := card_pos.mp (by rw [card_erase_of_mem hzaC, hCa6]; omega : 0 < (Ca.erase za).card)
    obtain ⟨Pa, hPa0, hPal, hPaC⟩ := ore_hampath_c1 G Ca (by omega) hOreA a2 za (mem_erase.mp ha2).2 hzaC (mem_erase.mp ha2).1
    by_cases hZb_ne : Zb.Nonempty
    · by_cases hCb6 : Cb.card = 6
      · by_cases hOreB : ∀ x ∈ Cb, ∀ y ∈ Cb, x ≠ y → ¬ G.Adj x y →
            Cb.card + 1 ≤ (G.neighborFinset x ∩ Cb).card + (G.neighborFinset y ∩ Cb).card
        · obtain ⟨zb, hzbZ⟩ := hZb_ne
          have hne_ub : ∃ ub ∈ Ub, zb ≠ ub := by
            by_cases hzbU : zb ∈ Ub
            · obtain ⟨ub, hub⟩ := card_pos.mp (by rw [card_erase_of_mem hzbU]; omega : 0 < (Ub.erase zb).card)
              exact ⟨ub, (mem_erase.mp hub).2, (mem_erase.mp hub).1.symm⟩
            · obtain ⟨ub, hub⟩ := hUb_ne; exact ⟨ub, hub, fun h => hzbU (h ▸ hub)⟩
          obtain ⟨ub, hubU, hne⟩ := hne_ub
          obtain ⟨Pb, hPb0, hPbl, hPbC⟩ := ore_hampath_c1 G Cb (by omega) hOreB zb ub (inter_subset_right hzbZ) (inter_subset_right hubU) hne
          exact hglue_one_zu_c1 G z u huz Ca Cb (by omega) (by omega) hdj hza hzb hua hub (by omega)
            za hzza Pa hPal hPaC zb ub ((G.mem_neighborFinset z zb).mp (mem_inter.mp hzbZ).1)
            ((G.mem_neighborFinset u ub).mp (mem_inter.mp hubU).1) Pb hPb0 hPbl hPbC
        · push Not at hOreB
          obtain ⟨x, hxC, y, hyC, hxy, _, _⟩ := hOreB
          have hboth : ∀ v ∈ Cb, (G.neighborFinset v ∩ Cb).card = 3 → G.Adj z v ∧ G.Adj u v := fun v hv h3 => by
            constructor
            · by_contra hnz; have := hCb_d4Z v (mem_sdiff.mpr ⟨hv, fun h => hnz ((G.mem_neighborFinset z v).mp h)⟩); omega
            · by_contra hnu; have := hCb_d4U v (mem_sdiff.mpr ⟨hv, fun h => hnu ((G.mem_neighborFinset u v).mp h)⟩); omega
          have hx3 := hCb_min x hxC; have hy3 := hCb_min y hyC
          obtain ⟨hzx, hux⟩ := hboth x hxC (by omega); obtain ⟨hzy, huy⟩ := hboth y hyC (by omega)
          obtain ⟨zb, ub, Pb, _, _, _, hzzb, huub, hPb0, hPbl, hPbC⟩ :=
            k1_nonOre6_path_s5 G z u hrest Cb Ca hzb hub (fun v h1 h2 => (hp v h1 h2).symm)
              (fun b hb a ha hab => hnab a ha b hb hab.symm) hCb6 hCb_min x y hxC hyC hxy hzx hux hzy huy
          exact hglue_one_zu_c1 G z u huz Ca Cb (by omega) (by omega) hdj hza hzb hua hub (by omega)
            za hzza Pa hPal hPaC zb ub hzzb huub Pb hPb0 hPbl hPbC
      · by_cases hCb7 : Cb.card = 7
        · by_cases hOreB : ∀ x ∈ Cb, ∀ y ∈ Cb, x ≠ y → ¬ G.Adj x y →
              Cb.card + 1 ≤ (G.neighborFinset x ∩ Cb).card + (G.neighborFinset y ∩ Cb).card
          · obtain ⟨zb, hzbZ⟩ := hZb_ne
            have hne_ub : ∃ ub ∈ Ub, zb ≠ ub := by
              by_cases hzbU : zb ∈ Ub
              · obtain ⟨ub, hub⟩ := card_pos.mp (by rw [card_erase_of_mem hzbU]; omega : 0 < (Ub.erase zb).card)
                exact ⟨ub, (mem_erase.mp hub).2, (mem_erase.mp hub).1.symm⟩
              · obtain ⟨ub, hub⟩ := hUb_ne; exact ⟨ub, hub, fun h => hzbU (h ▸ hub)⟩
            obtain ⟨ub, hubU, hne⟩ := hne_ub
            obtain ⟨Pb, hPb0, hPbl, hPbC⟩ := ore_hampath_c1 G Cb (by omega) hOreB zb ub (inter_subset_right hzbZ) (inter_subset_right hubU) hne
            exact hglue_one_zu_c1 G z u huz Ca Cb (by omega) (by omega) hdj hza hzb hua hub (by omega)
              za hzza Pa hPal hPaC zb ub ((G.mem_neighborFinset z zb).mp (mem_inter.mp hzbZ).1)
              ((G.mem_neighborFinset u ub).mp (mem_inter.mp hubU).1) Pb hPb0 hPbl hPbC
          · push Not at hOreB
            obtain ⟨x, hxC, y, hyC, hxy, hnxy, hsum_lt⟩ := hOreB
            obtain ⟨zb, ub, Pb, _, _, _, hzzb, huub, hPb0, hPbl, hPbC⟩ :=
              k1_nonOre7_path_s5 G z u hrest hdz Cb Ca hzb hub (fun v h1 h2 => (hp v h1 h2).symm)
                (fun b hb a ha hab => hnab a ha b hb hab.symm) hCb7 hCb_min x y hxC hyC hxy hnxy hsum_lt
            exact hglue_one_zu_c1 G z u huz Ca Cb (by omega) (by omega) hdj hza hzb hua hub (by omega)
              za hzza Pa hPal hPaC zb ub hzzb huub Pb hPb0 hPbl hPbC
        · by_cases hCb8 : Cb.card = 8
          · have hdec := k1_eight_path_or_cycle_s5 G z u hrest hdz Ca Cb hzb hub hp hnab hCb8 hCb_min
            rcases hdec with hCyc | ⟨zb, ub, Pb, _, _, _, hzzb, huub, hPb0, hPbl, hPbC⟩
            · obtain ⟨Cyc⟩ := hCyc
              obtain ⟨zb, ub, Pb, hzbZ', hubU', _, hPb0, hPbl, hPbC⟩ :=
                eight_cycs_zu_of_ub_ge4_s5 G Cb Zb Ub hCb8 inter_subset_right inter_subset_right hZb_ne hUb4 hCb_sum Cyc
              exact hglue_one_zu_c1 G z u huz Ca Cb (by omega) (by omega) hdj hza hzb hua hub (by omega)
                za hzza Pa hPal hPaC zb ub ((G.mem_neighborFinset z zb).mp (mem_inter.mp hzbZ').1)
                ((G.mem_neighborFinset u ub).mp (mem_inter.mp hubU').1) Pb hPb0 hPbl hPbC
            · exact hglue_one_zu_c1 G z u huz Ca Cb (by omega) (by omega) hdj hza hzb hua hub (by omega)
                za hzza Pa hPal hPaC zb ub hzzb huub Pb hPb0 hPbl hPbC
          · -- `Cb = 9, Δ = 7, Ua = ∅`
            have hCb9 : Cb.card = 9 := by omega
            have hCb_d4_nU : ∀ v ∈ Cb \ Ub, 4 ≤ (G.neighborFinset v ∩ Cb).card := fun v hv =>
              hCb_d4U v (mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1, fun h => (mem_sdiff.mp hv).2 (mem_inter.mpr ⟨h, (mem_sdiff.mp hv).1⟩)⟩)
            have hUb_le : Ub.card ≤ 9 := card_le_card inter_subset_right |>.trans (by omega)
            have hCb_conn : (G.induce (Cb : Set V)).Connected := by
              -- Either `4 ≤ Ub.card` (`Zb.card ≤ 3`!), so `K_4` is impossible (`deg=3` vertices ⊆ `Zb`, at most 3)!
              let H := G.induce (Cb : Set V)
              have hcardC : Fintype.card (Cb : Set V) = 9 := (Fintype.card_coe Cb).trans hCb9
              haveI : Nonempty (Cb : Set V) := Fintype.card_pos_iff.mp (by rw [hcardC]; omega)
              obtain ⟨v0⟩ := ‹Nonempty (Cb : Set V)›
              let K := Finset.univ.filter (fun w : (Cb : Set V) => H.Reachable v0 w)
              have hcomp4 : ∀ A : Finset (Cb : Set V), A.Nonempty →
                  (∀ x ∈ A, ∀ y : (Cb : Set V), H.Adj x y → y ∈ A) → 4 ≤ A.card := fun A ⟨a0, ha0⟩ hcl => by
                have hsub : insert a0 (H.neighborFinset a0) ⊆ A := fun t ht => by
                  rcases mem_insert.mp ht with rfl | ht'; exact ha0
                  exact hcl a0 ha0 t ((H.mem_neighborFinset a0 t).mp ht')
                have han : a0 ∉ H.neighborFinset a0 := fun h => H.irrefl ((H.mem_neighborFinset a0 a0).mp h)
                have h1 := card_le_card hsub; rw [card_insert_of_notMem han, H.card_neighborFinset_eq_degree, induce_deg_eq_inter_c1] at h1
                have := hCb_min a0.1 a0.2; omega
              have hcomp5_if : ∀ A : Finset (Cb : Set V), A.Nonempty →
                  (∀ x ∈ A, ∀ y : (Cb : Set V), H.Adj x y → y ∈ A) → A.card = 4 → False := fun A hAne hcl hA4 => by
                have hsub : A.image Subtype.val ⊆ Zb := fun v hv => by
                  obtain ⟨x, hxA, rfl⟩ := mem_image.mp hv
                  have hsub' : H.neighborFinset x ⊆ A.erase x := fun y hy =>
                    mem_erase.mpr ⟨(H.ne_of_adj ((H.mem_neighborFinset x y).mp hy)).symm, hcl x hxA y ((H.mem_neighborFinset x y).mp hy)⟩
                  have h1 := (card_le_card hsub').trans (by rw [card_erase_of_mem hxA, hA4])
                  rw [H.card_neighborFinset_eq_degree, induce_deg_eq_inter_c1] at h1
                  by_contra hnZ
                  have := hCb_d4Z x.1 (mem_sdiff.mpr ⟨x.2, fun h => hnZ (mem_inter.mpr ⟨h, x.2⟩)⟩); omega
                have h1 := card_le_card hsub; rw [card_image_of_injective _ Subtype.val_injective, hA4] at h1; omega
              by_contra hnc
              have hK_ne : K.Nonempty := ⟨v0, mem_filter.mpr ⟨mem_univ _, Reachable.refl _⟩⟩
              have hKc_ne : (Finset.univ \ K).Nonempty := by
                by_contra he; rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at he
                exact hnc (SimpleGraph.Connected.mk fun a b =>
                  (mem_filter.mp (he (mem_univ a))).2.symm.trans (mem_filter.mp (he (mem_univ b))).2)
              have hKcl : ∀ x ∈ K, ∀ y : (Cb : Set V), H.Adj x y → y ∈ K := fun x hx y hxy =>
                mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.trans hxy.reachable⟩
              have hKccl : ∀ x ∈ Finset.univ \ K, ∀ y : (Cb : Set V), H.Adj x y → y ∈ Finset.univ \ K := fun x hx y hxy =>
                mem_sdiff.mpr ⟨mem_univ _, fun hy => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2.trans hxy.symm.reachable⟩)⟩
              have h1 := hcomp4 K hK_ne hKcl; have h2 := hcomp4 (Finset.univ \ K) hKc_ne hKccl
              have hsum : K.card + (Finset.univ \ K).card = 9 := by
                have := card_sdiff_add_card_inter Finset.univ K; rw [univ_inter, card_univ, hcardC] at this; omega
              by_cases hK4 : K.card = 4
              · exact hcomp5_if K hK_ne hKcl hK4
              · exact hcomp5_if (Finset.univ \ K) hKc_ne hKccl (by omega)
            by_cases hUb5 : 5 ≤ Ub.card
            · obtain ⟨Db, _, huDb, hDbZ, hDb4, hDb_conn, hDb_dom⟩ :=
                nine_cds_ub_ge5_z_le3_c1 G u Cb Zb hub hCb9 inter_subset_right hZb_ne (by omega) hUb5 hCb_min
                  (fun v hv => hCb_d4Z v (mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1, fun h => (mem_sdiff.mp hv).2 (mem_inter.mpr ⟨h, (mem_sdiff.mp hv).1⟩)⟩))
                  hCb_d4_nU
                  (fun v hv => hCb_d5 v (mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1, fun h => by
                    rcases mem_union.mp h with hz | hu
                    · exact (mem_sdiff.mp hv).2 (mem_union_left _ (mem_inter.mpr ⟨hz, (mem_sdiff.mp hv).1⟩))
                    · exact (mem_sdiff.mp hv).2 (mem_union_right _ (mem_inter.mpr ⟨hu, (mem_sdiff.mp hv).1⟩))⟩))
              obtain ⟨Da, _, hzaDa, hDa2, hDa_conn, hDa_dom⟩ :=
                six_ore_cds2_s5 G Ca hCa6 (fun v hv => by have := hCa_d4 v hv; omega) hOreA za hzaC
              let D := Db ∪ insert z Da
              have hD_card : D.card ≤ Δ := (card_union_le _ _).trans (by have := card_insert_le z Da; omega)
              have hD_conn : IsConnectedSet G D :=
                isConnectedSet_union_adj_s5 G hDb_conn (isConnectedSet_insert_of_adj G hDa_conn hzaDa hzza)
                  (mem_inter.mp hDbZ.choose_spec).1 (mem_insert_self z Da)
                  ((G.mem_neighborFinset z hDbZ.choose).mp (mem_inter.mp (mem_inter.mp hDbZ.choose_spec).2).1).symm
              have hD_dom : IsDomSet G D := isDomSet_of_mem_or_adj_c1 G D fun v => by
                by_cases hvz : v = z; exact Or.inl (mem_union_right _ (hvz ▸ mem_insert_self _ _))
                by_cases hvu : v = u; exact Or.inl (mem_union_left _ (hvu ▸ huDb))
                rcases hp v hvz hvu with hvA | hvB
                · rcases hDa_dom v hvA with h | ⟨d, hd, hdv⟩
                  · exact Or.inl (mem_union_right _ (mem_insert_of_mem h))
                  · exact Or.inr ⟨d, mem_union_right _ (mem_insert_of_mem hd), hdv⟩
                · rcases hDb_dom v hvB with h | ⟨d, hd, hdv⟩
                  · exact Or.inl (mem_union_left _ h)
                  · exact Or.inr ⟨d, mem_union_left _ hd, hdv⟩
              exact False.elim (hLs_cds D hD_card hD_conn hD_dom)
            · have hUb4_eq : Ub.card = 4 := by omega
              have hzu : G.Adj z u := by
                by_contra hnzu
                have hsub : G.neighborFinset u ⊆ Ub := fun t ht => by
                  have hadj := (G.mem_neighborFinset u t).mp ht
                  by_cases htz : t = z; exact absurd (htz ▸ hadj).symm hnzu
                  by_cases htu : t = u; exact absurd (htu ▸ hadj) (G.loopless.irrefl u)
                  rcases hp t htz htu with htA | htB
                  · exact absurd ⟨t, mem_inter.mpr ⟨ht, htA⟩⟩ hUa_ne
                  · exact mem_inter.mpr ⟨ht, htB⟩
                have := card_le_card hsub; rw [G.card_neighborFinset_eq_degree] at this; have := hrest u huz; omega
              obtain ⟨Db, _, huDb, hDb4, hDb_conn, hDb_dom⟩ :=
                nine_cds_ub_ge4_le4_s5 G u Cb Zb hub hCb9 hCb_conn inter_subset_right (by omega) (by omega) hCb_d4_nU
                  (fun v hv => hCb_d5 v (mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1, fun h => by
                    rcases mem_union.mp h with hz | hu
                    · exact (mem_sdiff.mp hv).2 (mem_union_left _ (mem_inter.mpr ⟨hz, (mem_sdiff.mp hv).1⟩))
                    · exact (mem_sdiff.mp hv).2 (mem_union_right _ (mem_inter.mpr ⟨hu, (mem_sdiff.mp hv).1⟩))⟩))
              obtain ⟨Da, _, hzaDa, hDa2, hDa_conn, hDa_dom⟩ :=
                six_ore_cds2_s5 G Ca hCa6 (fun v hv => by have := hCa_d4 v hv; omega) hOreA za hzaC
              let D := Db ∪ insert z Da
              have hD_card : D.card ≤ Δ := (card_union_le _ _).trans (by have := card_insert_le z Da; omega)
              have hD_conn : IsConnectedSet G D :=
                isConnectedSet_union_adj_s5 G hDb_conn (isConnectedSet_insert_of_adj G hDa_conn hzaDa hzza)
                  huDb (mem_insert_self z Da) hzu.symm
              have hD_dom : IsDomSet G D := isDomSet_of_mem_or_adj_c1 G D fun v => by
                by_cases hvz : v = z; exact Or.inl (mem_union_right _ (hvz ▸ mem_insert_self _ _))
                by_cases hvu : v = u; exact Or.inl (mem_union_left _ (hvu ▸ huDb))
                rcases hp v hvz hvu with hvA | hvB
                · rcases hDa_dom v hvA with h | ⟨d, hd, hdv⟩
                  · exact Or.inl (mem_union_right _ (mem_insert_of_mem h))
                  · exact Or.inr ⟨d, mem_union_right _ (mem_insert_of_mem hd), hdv⟩
                · rcases hDb_dom v hvB with h | ⟨d, hd, hdv⟩
                  · exact Or.inl (mem_union_left _ h)
                  · exact Or.inr ⟨d, mem_union_left _ hd, hdv⟩
              exact False.elim (hLs_cds D hD_card hD_conn hD_dom)
    · -- `Zb = ∅`, `Ua = ∅` ⇒ `G.Adj z u` and `4 ≤ Ub.card`!
      have hzu : G.Adj z u := by
        by_contra hnzu
        obtain ⟨x, hxC, y, hyS, hxy⟩ := conn_exists_edge_c1 G hConn (insert u Cb)
          ⟨u, mem_insert_self _ _⟩ ⟨z, mem_sdiff.mpr ⟨mem_univ _, fun h => by
            rcases mem_insert.mp h with h1 | h2; exact huz h1.symm; exact hzb h2⟩⟩
        have hyn := (mem_sdiff.mp hyS).2
        have hyz_or : y = z := by
          by_contra hynz
          have hynu : y ≠ u := fun h => hyn (h ▸ mem_insert_self _ _)
          rcases hp y hynz hynu with hyA | hyB
          · rcases mem_insert.mp hxC with hxu | hxB
            · exact hUa_ne ⟨y, mem_inter.mpr ⟨(G.mem_neighborFinset u y).mpr (hxu ▸ hxy), hyA⟩⟩
            · exact hnab y hyA x hxB hxy.symm
          · exact hyn (mem_insert_of_mem hyB)
        rw [hyz_or] at hxy
        rcases mem_insert.mp hxC with hxu | hxB
        · exact hnzu (hxu ▸ hxy).symm
        · exact hZb_ne ⟨x, mem_inter.mpr ⟨(G.mem_neighborFinset z x).mpr hxy.symm, hxB⟩⟩
      have hCb_d4 : ∀ v ∈ Cb, 4 ≤ (G.neighborFinset v ∩ Cb).card := fun v hv =>
        hCb_d4Z v (mem_sdiff.mpr ⟨hv, fun h => hZb_ne ⟨v, mem_inter.mpr ⟨h, hv⟩⟩⟩)
      by_cases hCb67 : Cb.card = 6 ∨ Cb.card = 7
      · have hOreB : ∀ x ∈ Cb, ∀ y ∈ Cb, x ≠ y → ¬ G.Adj x y →
            Cb.card + 1 ≤ (G.neighborFinset x ∩ Cb).card + (G.neighborFinset y ∩ Cb).card := fun x hx y hy _ _ => by
          have := hCb_d4 x hx; have := hCb_d4 y hy; rcases hCb67 with h | h <;> omega
        obtain ⟨ub, hubU⟩ := hUb_ne; have hubC := inter_subset_right hubU
        obtain ⟨b2, hb2⟩ := card_pos.mp (by rw [card_erase_of_mem hubC]; rcases hCb67 with h | h <;> omega : 0 < (Cb.erase ub).card)
        obtain ⟨Pb, hPb0, _, hPbC⟩ := ore_hampath_c1 G Cb (by rcases hCb67 with h | h <;> omega) hOreB ub b2 hubC (mem_erase.mp hb2).2 (mem_erase.mp hb2).1.symm
        exact hglue_zu_c1 G z u huz Ca Cb (by omega) (by rcases hCb67 with h | h <;> omega) hdj hza hzb hua hub (by omega)
          za hzza Pa hPal hPaC ub ((G.mem_neighborFinset u ub).mp (mem_inter.mp hubU).1) Pb hPb0 hPbC hzu
      · by_cases hCb8 : Cb.card = 8
        · have hdeg3_le4 : (Cb.filter (fun v => (G.neighborFinset v ∩ Cb).card = 3)).card ≤ 4 := by
            have h0 : Cb.filter (fun v => (G.neighborFinset v ∩ Cb).card = 3) = ∅ :=
              filter_eq_empty_iff.mpr fun v hv h3 => by have := hCb_d4 v hv; omega
            rw [h0, card_empty]; omega
          rcases eight_vert_deg3_dichotomy_s5 G Cb hCb8 hCb_min hdeg3_le4 with hCyc | ⟨P, hP0, _⟩
          · obtain ⟨Cyc⟩ := hCyc; obtain ⟨ub, hubU⟩ := hUb_ne
            obtain ⟨Pb, hPb0, hPbC⟩ := cyc8_hampath_start_c1 G Cb hCb8 Cyc ub (inter_subset_right hubU)
            exact hglue_zu_c1 G z u huz Ca Cb (by omega) (by omega) hdj hza hzb hua hub (by omega)
              za hzza Pa hPal hPaC ub ((G.mem_neighborFinset u ub).mp (mem_inter.mp hubU).1) Pb hPb0 hPbC hzu
          · exfalso; rw [induce_deg_eq_inter_c1] at hP0; have := hCb_d4 (P.f 0).1 (P.f 0).2; omega
        · have hCb9 : Cb.card = 9 := by omega
          have hCb_d5_nU : ∀ v ∈ Cb \ Ub, 5 ≤ (G.neighborFinset v ∩ Cb).card := fun v hv =>
            hCb_d5 v (mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1, fun h => by
              rcases mem_union.mp h with hz | hu
              · exact hZb_ne ⟨v, mem_inter.mpr ⟨hz, (mem_sdiff.mp hv).1⟩⟩
              · exact (mem_sdiff.mp hv).2 (mem_inter.mpr ⟨hu, (mem_sdiff.mp hv).1⟩)⟩)
          obtain ⟨u1, hu1U, Pb, hPb0, hPbC⟩ := nine_dirac_hampath_u_s5 G u Cb hCb9 hCb_d4 hCb_d5_nU hUb_ne
          exact hglue_zu_c1 G z u huz Ca Cb (by omega) (by omega) hdj hza hzb hua hub (by omega)
            za hzza Pa hPal hPaC u1 ((G.mem_neighborFinset u u1).mp (mem_inter.mp hu1U).1) Pb hPb0 hPbC hzu

private lemma s5_k1_ca7_close (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z u : V) (huz : u ≠ z)
    (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v)
    (hdz : G.degree z < 5) (hLs : Ls G < 10)
    {Δ : ℕ} (hΔ4 : 4 ≤ Δ) (hΔ7 : Δ ≤ 7) (hn : Fintype.card V = 10 + Δ)
    (Ca Cb : Finset V) (hza : z ∉ Ca) (hzb : z ∉ Cb) (hua : u ∉ Ca) (hub : u ∉ Cb)
    (hdj : Disjoint Ca Cb) (hp : ∀ v : V, v ≠ z → v ≠ u → v ∈ Ca ∨ v ∈ Cb)
    (hcs : Ca.card + Cb.card = 8 + Δ)
    (hnab : ∀ a ∈ Ca, ∀ b ∈ Cb, ¬ G.Adj a b)
    (hCa7 : Ca.card = 7) (hCa_le_Cb : Ca.card ≤ Cb.card)
    (hZa_ne : (G.neighborFinset z ∩ Ca).Nonempty) : IsTraceable G := by
  classical
  have hLs_cds : ∀ D : Finset V, D.card ≤ Δ → IsConnectedSet G D → IsDomSet G D → False := fun D hDc hDconn hDdom => by
    have hls := ls_ge_of_cds G D hDconn hDdom
    have h10 : (10 : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by exact_mod_cast (show 10 ≤ Fintype.card V - D.card by omega)
    linarith [h10.trans hls]
  obtain ⟨hCa_neigh, hCa_sum, hCa_min, hCa_d4Z, hCa_d4U, hCa_d5⟩ :=
    fibre_deg_bounds_c1 G z u hrest Ca Cb hza hua hp hnab
  obtain ⟨hCb_neigh, hCb_sum, hCb_min, hCb_d4Z, hCb_d4U, hCb_d5⟩ :=
    fibre_deg_bounds_c1 G z u hrest Cb Ca hzb hub (fun v h1 h2 => (hp v h1 h2).symm) (fun b hb a ha hab => hnab a ha b hb hab.symm)
  obtain ⟨hAC_ne, hBC_ne, _, _⟩ :=
    fibre_conn_facts_c1 G hConn z u huz Ca Cb hza hzb hua hub hdj hp hnab (card_pos.mp (by omega)) (card_pos.mp (by omega))
  let Za := G.neighborFinset z ∩ Ca
  let Ua := G.neighborFinset u ∩ Ca
  let Zb := G.neighborFinset z ∩ Cb
  let Ub := G.neighborFinset u ∩ Cb
  have hZa_le4 : Za.card ≤ 4 := by
    dsimp only [Za]
    have := card_le_card (inter_subset_left : G.neighborFinset z ∩ Ca ⊆ G.neighborFinset z); rw [G.card_neighborFinset_eq_degree] at this; omega
  have hZb_le3 : Zb.card ≤ 3 := by
    dsimp only [Za, Zb]
    have hdjZ : Disjoint (G.neighborFinset z ∩ Ca) (G.neighborFinset z ∩ Cb) := Disjoint.mono inter_subset_right inter_subset_right hdj
    have hsub : (G.neighborFinset z ∩ Ca) ∪ (G.neighborFinset z ∩ Cb) ⊆ G.neighborFinset z := union_subset inter_subset_left inter_subset_left
    have := card_le_card hsub; rw [card_union_of_disjoint hdjZ, G.card_neighborFinset_eq_degree] at this
    have := card_pos.mpr hZa_ne; omega
  have hCb78 : Cb.card = 7 ∨ Cb.card = 8 := by omega
  by_cases hUa_ne : Ua.Nonempty
  · have h_have_pa : (∃ za ∈ Za, ∃ ua ∈ Ua, za ≠ ua ∧ G.Adj z za ∧ G.Adj u ua ∧
        ∃ Pa : PathVec G 6, Pa.f 0 = za ∧ Pa.f (Fin.last 6) = ua ∧ ∀ i, Pa.f i ∈ Ca) ∨
        (∃ w ∈ Za ∩ Ua, Ua.card ≤ 1 ∧ ∀ v ∈ Ca, v ≠ w → 5 ≤ (G.neighborFinset v ∩ Ca).card) := by
      by_cases hOreA : ∀ x ∈ Ca, ∀ y ∈ Ca, x ≠ y → ¬ G.Adj x y →
          Ca.card + 1 ≤ (G.neighborFinset x ∩ Ca).card + (G.neighborFinset y ∩ Ca).card
      · by_cases hex : ∃ za ∈ Za, ∃ ua ∈ Ua, za ≠ ua
        · obtain ⟨za, hzaZ, ua, huaU, hne⟩ := hex
          obtain ⟨Pa, hPa0, hPal, hPaC⟩ := ore_hampath_c1 G Ca (by omega) hOreA za ua (inter_subset_right hzaZ) (inter_subset_right huaU) hne
          let Pa6 : PathVec G 6 :=
            ⟨fun i => Pa.f ⟨i.1, by omega⟩,
             fun a b hab => Fin.ext (by have := congrArg Fin.val (Pa.inj hab); simpa using this),
             fun i => Pa.adj ⟨i.1, by omega⟩⟩
          exact Or.inl ⟨za, hzaZ, ua, huaU, hne, (G.mem_neighborFinset z za).mp (mem_inter.mp hzaZ).1,
            (G.mem_neighborFinset u ua).mp (mem_inter.mp huaU).1, Pa6,
            by simpa [Pa6] using hPa0, by dsimp only [Pa6]; convert hPal using 2; exact Fin.ext (by simp [hCa7]),
            fun i => hPaC _⟩
        · push Not at hex
          obtain ⟨w, hwZ⟩ := hZa_ne; obtain ⟨w', hw'U⟩ := hUa_ne
          have hww' : w = w' := by by_contra hne; exact hne (hex w hwZ w' hw'U)
          have hUa_sub_w : Ua ⊆ {w} := fun v hv => mem_singleton.mpr (hex w hwZ v hv).symm
          refine Or.inr ⟨w, mem_inter.mpr ⟨hwZ, hww' ▸ hw'U⟩, (card_le_card hUa_sub_w).trans (card_singleton _).le, fun v hv hvw => ?_⟩
          have hvZ : v ∉ G.neighborFinset z := fun h => hvw ((hex v (mem_inter.mpr ⟨h, hv⟩) w' hw'U).trans hww'.symm)
          have hvU : v ∉ G.neighborFinset u := fun h => hvw (hex w hwZ v (mem_inter.mpr ⟨h, hv⟩)).symm
          exact hCa_d5 v (mem_sdiff.mpr ⟨hv, fun h => by rcases mem_union.mp h with h1 | h2; exact hvZ h1; exact hvU h2⟩)
      · push Not at hOreA
        obtain ⟨x, hxC, y, hyC, hxy, hnxy, hsum_lt⟩ := hOreA
        obtain ⟨za, ua, Pa, hzaC, huaC, hne, hzza, huua, hPa0, hPal, hPaC⟩ :=
          k1_nonOre7_path_s5 G z u hrest hdz Ca Cb hza hua hp hnab hCa7 hCa_min x y hxC hyC hxy hnxy hsum_lt
        exact Or.inl ⟨za, mem_inter.mpr ⟨(G.mem_neighborFinset z za).mpr hzza, hzaC⟩,
          ua, mem_inter.mpr ⟨(G.mem_neighborFinset u ua).mpr huua, huaC⟩, hne, hzza, huua, Pa, hPa0, hPal, hPaC⟩
    rcases h_have_pa with ⟨za, hzaZ, ua, huaU, hne, hzza, huua, Pa, hPa0, hPal, hPaC⟩ | ⟨w, hwZU, hUa_le1, hdeg5_A⟩
    · obtain ⟨Da, _, huDa, _, hDa4, hDa_conn, hDa_dom⟩ :=
        seven_cds_zu_le4_s5 G u Ca Za hua hCa7 inter_subset_right hZa_ne hZa_le4 hUa_ne hCa_sum
      rcases hCb78 with hCb7 | hCb8
      · by_cases hUb_ne : Ub.Nonempty
        · by_cases hZb_ne : Zb.Nonempty
          · by_cases hOreB : ∀ x ∈ Cb, ∀ y ∈ Cb, x ≠ y → ¬ G.Adj x y →
                Cb.card + 1 ≤ (G.neighborFinset x ∩ Cb).card + (G.neighborFinset y ∩ Cb).card
            · by_cases hex_b : ∃ zb ∈ Zb, ∃ ub ∈ Ub, zb ≠ ub
              · obtain ⟨zb, hzbZ, ub, hubU, hneb⟩ := hex_b
                obtain ⟨Pb, hPb0, _, hPbC⟩ := ore_hampath_c1 G Cb (by omega) hOreB ub zb (inter_subset_right hubU) (inter_subset_right hzbZ) hneb.symm
                exact hglue_uz_one_c1 G z u huz Ca Cb (by omega) (by omega) hdj hza hzb hua hub (by omega)
                  za ua hzza huua Pa hPa0 hPal hPaC
                  ub ((G.mem_neighborFinset u ub).mp (mem_inter.mp hubU).1) Pb hPb0 hPbC
              · push Not at hex_b
                obtain ⟨wb, hwbZ⟩ := hZb_ne; obtain ⟨wb', hwb'U⟩ := hUb_ne
                have hww' : wb = wb' := by by_contra hneb; exact hneb (hex_b wb hwbZ wb' hwb'U)
                have hwbC := inter_subset_right hwbZ
                have huwb : G.Adj u wb := hww' ▸ (G.mem_neighborFinset u wb').mp (mem_inter.mp hwb'U).1
                have hzwb : G.Adj z wb := (G.mem_neighborFinset z wb).mp (mem_inter.mp hwbZ).1
                have hdeg5_B : ∀ v ∈ Cb, v ≠ wb → 5 ≤ (G.neighborFinset v ∩ Cb).card := fun v hv hvw => by
                  have hvZ : v ∉ G.neighborFinset z := fun h => hvw ((hex_b v (mem_inter.mpr ⟨h, hv⟩) wb' hwb'U).trans hww'.symm)
                  have hvU : v ∉ G.neighborFinset u := fun h => hvw (hex_b wb hwbZ v (mem_inter.mpr ⟨h, hv⟩)).symm
                  exact hCb_d5 v (mem_sdiff.mpr ⟨hv, fun h => by rcases mem_union.mp h with h1 | h2; exact hvZ h1; exact hvU h2⟩)
                obtain ⟨Db, _, huDb, hwbDb, hDb3, hDb_conn, hDb_dom⟩ :=
                  seven_zb_eq_ub_singleton_cds_c1 G u Cb hub hCb7 wb hwbC huwb (hCb_min wb hwbC) hdeg5_B
                let D := Da ∪ Db
                have hD_card : D.card ≤ Δ := by
                  have h1 := card_union_le Da (Db.erase u)
                  have hDeq : Da ∪ Db = Da ∪ Db.erase u := by
                    ext x; simp only [mem_union, mem_erase]
                    exact ⟨fun h => by rcases h with h | h; exact Or.inl h; by_cases hxu : x = u; exact Or.inl (hxu ▸ huDa); exact Or.inr ⟨hxu, h⟩,
                           fun h => by rcases h with h | h; exact Or.inl h; exact Or.inr h.2⟩
                  have h2 := card_erase_of_mem huDb
                  change (Da ∪ Db).card ≤ Δ; rw [hDeq]; omega
                have hD_conn : IsConnectedSet G D := isConnectedSet_union_shared_c1' G hDa_conn hDb_conn huDa huDb
                have hD_dom : IsDomSet G D := isDomSet_of_mem_or_adj_c1 G D fun v => by
                  by_cases hvz : v = z; exact Or.inr ⟨wb, mem_union_right _ hwbDb, hvz ▸ hzwb.symm⟩
                  by_cases hvu : v = u; exact Or.inl (mem_union_left _ (hvu ▸ huDa))
                  rcases hp v hvz hvu with hvA | hvB
                  · rcases hDa_dom v hvA with h | ⟨d, hd, hdv⟩; exact Or.inl (mem_union_left _ h); exact Or.inr ⟨d, mem_union_left _ hd, hdv⟩
                  · rcases hDb_dom v hvB with h | ⟨d, hd, hdv⟩; exact Or.inl (mem_union_right _ h); exact Or.inr ⟨d, mem_union_right _ hd, hdv⟩
                exact False.elim (hLs_cds D hD_card hD_conn hD_dom)
            · push Not at hOreB
              obtain ⟨x, hxC, y, hyC, hxy, hnxy, hsum_lt⟩ := hOreB
              obtain ⟨zb, ub, Pb, _, _, _, _, huub, _, hPbl, hPbC⟩ :=
                k1_nonOre7_path_s5 G z u hrest hdz Cb Ca hzb hub (fun v h1 h2 => (hp v h1 h2).symm)
                  (fun b hb a ha hab => hnab a ha b hb hab.symm) hCb7 hCb_min x y hxC hyC hxy hnxy hsum_lt
              exact hglue_uz_one_c1 G z u huz Ca Cb (by omega) (by omega) hdj hza hzb hua hub (by omega)
                za ua hzza huua Pa hPa0 hPal hPaC
                ub huub Pb.reverse (by simpa [PathVec.reverse] using hPbl) (fun i => hPbC _)
          · have hCb_d4 : ∀ v ∈ Cb, 4 ≤ (G.neighborFinset v ∩ Cb).card := fun v hv =>
              hCb_d4Z v (mem_sdiff.mpr ⟨hv, fun h => hZb_ne ⟨v, mem_inter.mpr ⟨h, hv⟩⟩⟩)
            have hOreB : ∀ x ∈ Cb, ∀ y ∈ Cb, x ≠ y → ¬ G.Adj x y →
                Cb.card + 1 ≤ (G.neighborFinset x ∩ Cb).card + (G.neighborFinset y ∩ Cb).card := fun x hx y hy _ _ => by
              have := hCb_d4 x hx; have := hCb_d4 y hy; omega
            obtain ⟨ub, hubU⟩ := hUb_ne; have hubC := inter_subset_right hubU
            obtain ⟨b2, hb2⟩ := card_pos.mp (by rw [card_erase_of_mem hubC, hCb7]; omega : 0 < (Cb.erase ub).card)
            obtain ⟨Pb, hPb0, _, hPbC⟩ := ore_hampath_c1 G Cb (by omega) hOreB ub b2 hubC (mem_erase.mp hb2).2 (mem_erase.mp hb2).1.symm
            exact hglue_uz_one_c1 G z u huz Ca Cb (by omega) (by omega) hdj hza hzb hua hub (by omega)
              za ua hzza huua Pa hPa0 hPal hPaC
              ub ((G.mem_neighborFinset u ub).mp (mem_inter.mp hubU).1) Pb hPb0 hPbC
        · have hZb_ne : Zb.Nonempty := hBC_ne.resolve_right hUb_ne
          have hCb_d4 : ∀ v ∈ Cb, 4 ≤ (G.neighborFinset v ∩ Cb).card := fun v hv =>
            hCb_d4U v (mem_sdiff.mpr ⟨hv, fun h => hUb_ne ⟨v, mem_inter.mpr ⟨h, hv⟩⟩⟩)
          have hOreB : ∀ x ∈ Cb, ∀ y ∈ Cb, x ≠ y → ¬ G.Adj x y →
              Cb.card + 1 ≤ (G.neighborFinset x ∩ Cb).card + (G.neighborFinset y ∩ Cb).card := fun x hx y hy _ _ => by
            have := hCb_d4 x hx; have := hCb_d4 y hy; omega
          obtain ⟨zb, hzbZ⟩ := hZb_ne; have hzbC := inter_subset_right hzbZ
          obtain ⟨b2, hb2⟩ := card_pos.mp (by rw [card_erase_of_mem hzbC, hCb7]; omega : 0 < (Cb.erase zb).card)
          obtain ⟨Pb, hPb0, _, hPbC⟩ := ore_hampath_c1 G Cb (by omega) hOreB zb b2 hzbC (mem_erase.mp hb2).2 (mem_erase.mp hb2).1.symm
          exact hglue_uz_one_c1 G u z huz.symm Ca Cb (by omega) (by omega) hdj hua hub hza hzb (by omega)
            ua za huua hzza Pa.reverse (by simp [PathVec.reverse]; exact hPal) (by simp [PathVec.reverse]; exact hPa0) (fun i => hPaC _)
            zb ((G.mem_neighborFinset z zb).mp (mem_inter.mp hzbZ).1) Pb hPb0 hPbC
      · -- `Cb = 8, Δ = 7`
        by_cases hUb_ne : Ub.Nonempty
        · by_cases hZb_ne : Zb.Nonempty
          · by_cases hUb4 : 4 ≤ Ub.card
            · have hdec := k1_eight_path_or_cycle_s5 G z u hrest hdz Ca Cb hzb hub hp hnab hCb8 hCb_min
              rcases hdec with hCyc | ⟨zb, ub, Pb, _, _, _, _, huub, _, hPbl, hPbC⟩
              · obtain ⟨Cyc⟩ := hCyc
                obtain ⟨zb, ub, Pb, _, hubU, _, _, hPbl, hPbC⟩ :=
                  eight_cycs_zu_of_ub_ge4_s5 G Cb Zb Ub hCb8 inter_subset_right inter_subset_right hZb_ne hUb4 hCb_sum Cyc
                exact hglue_uz_one_c1 G z u huz Ca Cb (by omega) (by omega) hdj hza hzb hua hub (by omega)
                  za ua hzza huua Pa hPa0 hPal hPaC
                  ub ((G.mem_neighborFinset u ub).mp (mem_inter.mp hubU).1) Pb.reverse (by simpa [PathVec.reverse] using hPbl) (fun i => hPbC _)
              · exact hglue_uz_one_c1 G z u huz Ca Cb (by omega) (by omega) hdj hza hzb hua hub (by omega)
                  za ua hzza huua Pa hPa0 hPal hPaC
                  ub huub Pb.reverse (by simpa [PathVec.reverse] using hPbl) (fun i => hPbC _)
            · obtain ⟨Db, _, huDb, hDbZ, hDb4, hDb_conn, hDb_dom⟩ :=
                eight_cds_zu_le4_s5 G u Cb Zb hub hCb8 inter_subset_right hZb_ne hZb_le3 hUb_ne hCb_sum
              let D := Da ∪ Db
              have hD_card : D.card ≤ Δ := by
                have h1 := card_union_le Da (Db.erase u)
                have hDeq : Da ∪ Db = Da ∪ Db.erase u := by
                  ext x; simp only [mem_union, mem_erase]
                  exact ⟨fun h => by rcases h with h | h; exact Or.inl h; by_cases hxu : x = u; exact Or.inl (hxu ▸ huDa); exact Or.inr ⟨hxu, h⟩,
                         fun h => by rcases h with h | h; exact Or.inl h; exact Or.inr h.2⟩
                have h2 := card_erase_of_mem huDb
                change (Da ∪ Db).card ≤ Δ; rw [hDeq]; omega
              have hD_conn : IsConnectedSet G D := isConnectedSet_union_shared_c1' G hDa_conn hDb_conn huDa huDb
              have hD_dom : IsDomSet G D := isDomSet_of_mem_or_adj_c1 G D fun v => by
                by_cases hvz : v = z
                · obtain ⟨w, hw⟩ := hDbZ
                  exact Or.inr ⟨w, mem_union_right _ (mem_inter.mp hw).1, hvz ▸ ((G.mem_neighborFinset z w).mp (mem_inter.mp (mem_inter.mp hw).2).1).symm⟩
                · by_cases hvu : v = u; exact Or.inl (mem_union_left _ (hvu ▸ huDa))
                  rcases hp v hvz hvu with hvA | hvB
                  · rcases hDa_dom v hvA with h | ⟨d, hd, hdv⟩; exact Or.inl (mem_union_left _ h); exact Or.inr ⟨d, mem_union_left _ hd, hdv⟩
                  · rcases hDb_dom v hvB with h | ⟨d, hd, hdv⟩; exact Or.inl (mem_union_right _ h); exact Or.inr ⟨d, mem_union_right _ hd, hdv⟩
              exact False.elim (hLs_cds D hD_card hD_conn hD_dom)
          · have hCb_d4 : ∀ v ∈ Cb, 4 ≤ (G.neighborFinset v ∩ Cb).card := fun v hv =>
              hCb_d4Z v (mem_sdiff.mpr ⟨hv, fun h => hZb_ne ⟨v, mem_inter.mpr ⟨h, hv⟩⟩⟩)
            have hdeg3_le4 : (Cb.filter (fun v => (G.neighborFinset v ∩ Cb).card = 3)).card ≤ 4 := by
              have h0 : Cb.filter (fun v => (G.neighborFinset v ∩ Cb).card = 3) = ∅ :=
                filter_eq_empty_iff.mpr fun v hv h3 => by have := hCb_d4 v hv; omega
              rw [h0, card_empty]; omega
            rcases eight_vert_deg3_dichotomy_s5 G Cb hCb8 hCb_min hdeg3_le4 with hCyc | ⟨P, hP0, _⟩
            · obtain ⟨Cyc⟩ := hCyc; obtain ⟨ub, hubU⟩ := hUb_ne
              obtain ⟨Pb, hPb0, hPbC⟩ := cyc8_hampath_start_c1 G Cb hCb8 Cyc ub (inter_subset_right hubU)
              exact hglue_uz_one_c1 G z u huz Ca Cb (by omega) (by omega) hdj hza hzb hua hub (by omega)
                za ua hzza huua Pa hPa0 hPal hPaC
                ub ((G.mem_neighborFinset u ub).mp (mem_inter.mp hubU).1) Pb hPb0 hPbC
            · exfalso; rw [induce_deg_eq_inter_c1] at hP0; have := hCb_d4 (P.f 0).1 (P.f 0).2; omega
        · have hZb_ne : Zb.Nonempty := hBC_ne.resolve_right hUb_ne
          have hCb_d4 : ∀ v ∈ Cb, 4 ≤ (G.neighborFinset v ∩ Cb).card := fun v hv =>
            hCb_d4U v (mem_sdiff.mpr ⟨hv, fun h => hUb_ne ⟨v, mem_inter.mpr ⟨h, hv⟩⟩⟩)
          have hdeg3_le4 : (Cb.filter (fun v => (G.neighborFinset v ∩ Cb).card = 3)).card ≤ 4 := by
            have h0 : Cb.filter (fun v => (G.neighborFinset v ∩ Cb).card = 3) = ∅ :=
              filter_eq_empty_iff.mpr fun v hv h3 => by have := hCb_d4 v hv; omega
            rw [h0, card_empty]; omega
          rcases eight_vert_deg3_dichotomy_s5 G Cb hCb8 hCb_min hdeg3_le4 with hCyc | ⟨P, hP0, _⟩
          · obtain ⟨Cyc⟩ := hCyc; obtain ⟨zb, hzbZ⟩ := hZb_ne
            obtain ⟨Pb, hPb0, hPbC⟩ := cyc8_hampath_start_c1 G Cb hCb8 Cyc zb (inter_subset_right hzbZ)
            exact hglue_uz_one_c1 G u z huz.symm Ca Cb (by omega) (by omega) hdj hua hub hza hzb (by omega)
              ua za huua hzza (by simpa [hCa7] using Pa.reverse) (by simp [PathVec.reverse, hCa7]; exact hPal)
              (by simp [PathVec.reverse, hCa7]; exact hPa0) (fun i => hPaC _)
              zb ((G.mem_neighborFinset z zb).mp (mem_inter.mp hzbZ).1) Pb hPb0 hPbC
          · exfalso; rw [induce_deg_eq_inter_c1] at hP0; have := hCb_d4 (P.f 0).1 (P.f 0).2; omega
    · -- `Za = Ua = {w}` (`Ca = 7`), so `Da.card ≤ 3` and `3 ≤ Ub.card`!
      have hwZ := (mem_inter.mp hwZU).1; have hwU := (mem_inter.mp hwZU).2
      have hwC := inter_subset_right hwZ
      have hzw : G.Adj z w := (G.mem_neighborFinset z w).mp (mem_inter.mp hwZ).1
      have huw : G.Adj u w := (G.mem_neighborFinset u w).mp (mem_inter.mp hwU).1
      obtain ⟨Da, _, huDa, hwDa, hDa3, hDa_conn, hDa_dom⟩ :=
        seven_zb_eq_ub_singleton_cds_c1 G u Ca hua hCa7 w hwC huw (hCa_min w hwC) hdeg5_A
      have hUb3 : 3 ≤ Ub.card := by
        have hsub : G.neighborFinset u ⊆ insert z (Ua ∪ Ub) := fun t ht => by
          have hadj := (G.mem_neighborFinset u t).mp ht
          by_cases htz : t = z; exact htz ▸ mem_insert_self _ _
          by_cases htu : t = u; exact absurd (htu ▸ hadj) (G.loopless.irrefl u)
          rcases hp t htz htu with htA | htB
          · exact mem_insert_of_mem (mem_union_left _ (mem_inter.mpr ⟨ht, htA⟩))
          · exact mem_insert_of_mem (mem_union_right _ (mem_inter.mpr ⟨ht, htB⟩))
        have h1 := (card_le_card hsub).trans (card_insert_le _ _); rw [G.card_neighborFinset_eq_degree] at h1
        have h2 := card_union_le Ua Ub; have h3 := hrest u huz; omega
      have hUb_ne : Ub.Nonempty := card_pos.mp (by omega)
      have h_glue_w7 : ∀ Db : Finset V, Db ⊆ insert u Cb → u ∈ Db → Db.card + 2 ≤ Δ →
          IsConnectedSet G Db → (∀ v ∈ Cb, v ∈ Db ∨ ∃ d ∈ Db, G.Adj d v) → False := fun Db _ huDb hcard hDb_conn hDb_dom => by
        let D := Db ∪ Da
        have hD_card : D.card ≤ Δ := by
          have h1 := card_union_le Db (Da.erase u)
          have hDeq : Db ∪ Da = Db ∪ Da.erase u := by
            ext x; simp only [mem_union, mem_erase]
            exact ⟨fun h => by rcases h with h | h; exact Or.inl h; by_cases hxu : x = u; exact Or.inl (hxu ▸ huDb); exact Or.inr ⟨hxu, h⟩,
                   fun h => by rcases h with h | h; exact Or.inl h; exact Or.inr h.2⟩
          have h2 := card_erase_of_mem huDa
          change (Db ∪ Da).card ≤ Δ; rw [hDeq]; omega
        have hD_conn : IsConnectedSet G D := isConnectedSet_union_shared_c1' G hDb_conn hDa_conn huDb huDa
        have hD_dom : IsDomSet G D := isDomSet_of_mem_or_adj_c1 G D fun v => by
          by_cases hvz : v = z; exact Or.inr ⟨w, mem_union_right _ hwDa, hvz ▸ hzw.symm⟩
          by_cases hvu : v = u; exact Or.inl (mem_union_left _ (hvu ▸ huDb))
          rcases hp v hvz hvu with hvA | hvB
          · rcases hDa_dom v hvA with h | ⟨d, hd, hdv⟩; exact Or.inl (mem_union_right _ h); exact Or.inr ⟨d, mem_union_right _ hd, hdv⟩
          · rcases hDb_dom v hvB with h | ⟨d, hd, hdv⟩; exact Or.inl (mem_union_left _ h); exact Or.inr ⟨d, mem_union_left _ hd, hdv⟩
        exact hLs_cds D hD_card hD_conn hD_dom
      by_cases hZb_ne : Zb.Nonempty
      · rcases hCb78 with hCb7 | hCb8
        · obtain ⟨Db, h1, h2, _, h4, h5, h6⟩ := seven_cds_zu_le4_s5 G u Cb Zb hub hCb7 inter_subset_right hZb_ne (by omega) hUb_ne hCb_sum
          exact False.elim (h_glue_w7 Db h1 h2 (by omega) h5 h6)
        · obtain ⟨Db, h1, h2, _, h4, h5, h6⟩ := eight_cds_zu_le5_s5 G u Cb Zb hub hCb8 inter_subset_right hZb_ne (by omega) hUb_ne hCb_sum
          exact False.elim (h_glue_w7 Db h1 h2 (by omega) h5 h6)
      · have hCb_no_z : ∀ v ∈ Cb, ¬ G.Adj z v := fun v hv hzv => hZb_ne ⟨v, mem_inter.mpr ⟨(G.mem_neighborFinset z v).mpr hzv, hv⟩⟩
        obtain ⟨Db, hDb_sub, hDb_c, hDb_conn, hDb_dom⟩ :=
          cds_of_no_z_nbr_s5 G z u hrest Cb Ca hzb hub (fun v h1 h2 => (hp v h1 h2).symm)
            (fun b hb a ha hab => hnab a ha b hb hab.symm) (by rcases hCb78 with h | h <;> omega) (by rcases hCb78 with h | h <;> omega) hCb_no_z hUb_ne
        exact False.elim (h_glue_w7 (insert u Db) (insert_subset (mem_insert_self _ _) (fun x hx => mem_insert_of_mem (hDb_sub hx)))
          (mem_insert_self _ _) (by have := card_insert_le u Db; rcases hCb78 with h | h <;> omega) hDb_conn hDb_dom)
  · -- `Ua = ∅`, `4 ≤ Ub.card`, `∀ v ∈ Ca, 4 ≤ deg_Ca(v)`!
    have hUb4 : 4 ≤ Ub.card := by
      have hsub : G.neighborFinset u ⊆ insert z Ub := fun t ht => by
        have hadj := (G.mem_neighborFinset u t).mp ht
        by_cases htz : t = z; exact htz ▸ mem_insert_self _ _
        by_cases htu : t = u; exact absurd (htu ▸ hadj) (G.loopless.irrefl u)
        rcases hp t htz htu with htA | htB
        · exact absurd ⟨t, mem_inter.mpr ⟨ht, htA⟩⟩ hUa_ne
        · exact mem_insert_of_mem (mem_inter.mpr ⟨ht, htB⟩)
      have h1 := (card_le_card hsub).trans (card_insert_le _ _); rw [G.card_neighborFinset_eq_degree] at h1
      have h2 := hrest u huz; omega
    have hUb_ne : Ub.Nonempty := card_pos.mp (by omega)
    have hCa_d4 : ∀ v ∈ Ca, 4 ≤ (G.neighborFinset v ∩ Ca).card := fun v hv =>
      hCa_d4U v (mem_sdiff.mpr ⟨hv, fun h => hUa_ne ⟨v, mem_inter.mpr ⟨h, hv⟩⟩⟩)
    have hOreA : ∀ x ∈ Ca, ∀ y ∈ Ca, x ≠ y → ¬ G.Adj x y →
        Ca.card + 1 ≤ (G.neighborFinset x ∩ Ca).card + (G.neighborFinset y ∩ Ca).card := fun x hx y hy _ _ => by
      have := hCa_d4 x hx; have := hCa_d4 y hy; omega
    obtain ⟨za, hzaZ⟩ := hZa_ne; have hzaC := inter_subset_right hzaZ
    have hzza : G.Adj z za := (G.mem_neighborFinset z za).mp (mem_inter.mp hzaZ).1
    obtain ⟨a2, ha2⟩ := card_pos.mp (by rw [card_erase_of_mem hzaC, hCa7]; omega : 0 < (Ca.erase za).card)
    obtain ⟨Pa, hPa0, hPal, hPaC⟩ := ore_hampath_c1 G Ca (by omega) hOreA a2 za (mem_erase.mp ha2).2 hzaC (mem_erase.mp ha2).1
    rcases hCb78 with hCb7 | hCb8
    · by_cases hZb_ne : Zb.Nonempty
      · by_cases hOreB : ∀ x ∈ Cb, ∀ y ∈ Cb, x ≠ y → ¬ G.Adj x y →
            Cb.card + 1 ≤ (G.neighborFinset x ∩ Cb).card + (G.neighborFinset y ∩ Cb).card
        · obtain ⟨zb, hzbZ⟩ := hZb_ne
          have hne_ub : ∃ ub ∈ Ub, zb ≠ ub := by
            by_cases hzbU : zb ∈ Ub
            · obtain ⟨ub, hub⟩ := card_pos.mp (by rw [card_erase_of_mem hzbU]; omega : 0 < (Ub.erase zb).card)
              exact ⟨ub, (mem_erase.mp hub).2, (mem_erase.mp hub).1.symm⟩
            · obtain ⟨ub, hub⟩ := hUb_ne; exact ⟨ub, hub, fun h => hzbU (h ▸ hub)⟩
          obtain ⟨ub, hubU, hne⟩ := hne_ub
          obtain ⟨Pb, hPb0, hPbl, hPbC⟩ := ore_hampath_c1 G Cb (by omega) hOreB zb ub (inter_subset_right hzbZ) (inter_subset_right hubU) hne
          exact hglue_one_zu_c1 G z u huz Ca Cb (by omega) (by omega) hdj hza hzb hua hub (by omega)
            za hzza Pa hPal hPaC zb ub ((G.mem_neighborFinset z zb).mp (mem_inter.mp hzbZ).1)
            ((G.mem_neighborFinset u ub).mp (mem_inter.mp hubU).1) Pb hPb0 hPbl hPbC
        · push Not at hOreB
          obtain ⟨x, hxC, y, hyC, hxy, hnxy, hsum_lt⟩ := hOreB
          obtain ⟨zb, ub, Pb, _, _, _, hzzb, huub, hPb0, hPbl, hPbC⟩ :=
            k1_nonOre7_path_s5 G z u hrest hdz Cb Ca hzb hub (fun v h1 h2 => (hp v h1 h2).symm)
              (fun b hb a ha hab => hnab a ha b hb hab.symm) hCb7 hCb_min x y hxC hyC hxy hnxy hsum_lt
          exact hglue_one_zu_c1 G z u huz Ca Cb (by omega) (by omega) hdj hza hzb hua hub (by omega)
            za hzza Pa hPal hPaC zb ub hzzb huub Pb hPb0 hPbl hPbC
      · have hzu : G.Adj z u := by
          by_contra hnzu
          obtain ⟨x, hxC, y, hyS, hxy⟩ := conn_exists_edge_c1 G hConn (insert u Cb)
            ⟨u, mem_insert_self _ _⟩ ⟨z, mem_sdiff.mpr ⟨mem_univ _, fun h => by
              rcases mem_insert.mp h with h1 | h2; exact huz h1.symm; exact hzb h2⟩⟩
          have hyn := (mem_sdiff.mp hyS).2
          have hyz_or : y = z := by
            by_contra hynz
            have hynu : y ≠ u := fun h => hyn (h ▸ mem_insert_self _ _)
            rcases hp y hynz hynu with hyA | hyB
            · rcases mem_insert.mp hxC with hxu | hxB
              · exact hUa_ne ⟨y, mem_inter.mpr ⟨(G.mem_neighborFinset u y).mpr (hxu ▸ hxy), hyA⟩⟩
              · exact hnab y hyA x hxB hxy.symm
            · exact hyn (mem_insert_of_mem hyB)
          rw [hyz_or] at hxy
          rcases mem_insert.mp hxC with hxu | hxB
          · exact hnzu (hxu ▸ hxy).symm
          · exact hZb_ne ⟨x, mem_inter.mpr ⟨(G.mem_neighborFinset z x).mpr hxy.symm, hxB⟩⟩
        have hCb_d4 : ∀ v ∈ Cb, 4 ≤ (G.neighborFinset v ∩ Cb).card := fun v hv =>
          hCb_d4Z v (mem_sdiff.mpr ⟨hv, fun h => hZb_ne ⟨v, mem_inter.mpr ⟨h, hv⟩⟩⟩)
        have hOreB : ∀ x ∈ Cb, ∀ y ∈ Cb, x ≠ y → ¬ G.Adj x y →
            Cb.card + 1 ≤ (G.neighborFinset x ∩ Cb).card + (G.neighborFinset y ∩ Cb).card := fun x hx y hy _ _ => by
          have := hCb_d4 x hx; have := hCb_d4 y hy; omega
        obtain ⟨ub, hubU⟩ := hUb_ne; have hubC := inter_subset_right hubU
        obtain ⟨b2, hb2⟩ := card_pos.mp (by rw [card_erase_of_mem hubC, hCb7]; omega : 0 < (Cb.erase ub).card)
        obtain ⟨Pb, hPb0, _, hPbC⟩ := ore_hampath_c1 G Cb (by omega) hOreB ub b2 hubC (mem_erase.mp hb2).2 (mem_erase.mp hb2).1.symm
        exact hglue_zu_c1 G z u huz Ca Cb (by omega) (by omega) hdj hza hzb hua hub (by omega)
          za hzza Pa hPal hPaC ub ((G.mem_neighborFinset u ub).mp (mem_inter.mp hubU).1) Pb hPb0 hPbC hzu
    · -- `Cb = 8, Ua = ∅`
      by_cases hZb_ne : Zb.Nonempty
      · have hdec := k1_eight_path_or_cycle_s5 G z u hrest hdz Ca Cb hzb hub hp hnab hCb8 hCb_min
        rcases hdec with hCyc | ⟨zb, ub, Pb, _, _, _, hzzb, huub, hPb0, hPbl, hPbC⟩
        · obtain ⟨Cyc⟩ := hCyc
          obtain ⟨zb, ub, Pb, hzbZ', hubU', _, hPb0, hPbl, hPbC⟩ :=
            eight_cycs_zu_of_ub_ge4_s5 G Cb Zb Ub hCb8 inter_subset_right inter_subset_right hZb_ne hUb4 hCb_sum Cyc
          exact hglue_one_zu_c1 G z u huz Ca Cb (by omega) (by omega) hdj hza hzb hua hub (by omega)
            za hzza Pa hPal hPaC zb ub ((G.mem_neighborFinset z zb).mp (mem_inter.mp hzbZ').1)
            ((G.mem_neighborFinset u ub).mp (mem_inter.mp hubU').1) Pb hPb0 hPbl hPbC
        · exact hglue_one_zu_c1 G z u huz Ca Cb (by omega) (by omega) hdj hza hzb hua hub (by omega)
            za hzza Pa hPal hPaC zb ub hzzb huub Pb hPb0 hPbl hPbC
      · have hzu : G.Adj z u := by
          by_contra hnzu
          obtain ⟨x, hxC, y, hyS, hxy⟩ := conn_exists_edge_c1 G hConn (insert u Cb)
            ⟨u, mem_insert_self _ _⟩ ⟨z, mem_sdiff.mpr ⟨mem_univ _, fun h => by
              rcases mem_insert.mp h with h1 | h2; exact huz h1.symm; exact hzb h2⟩⟩
          have hyn := (mem_sdiff.mp hyS).2
          have hyz_or : y = z := by
            by_contra hynz
            have hynu : y ≠ u := fun h => hyn (h ▸ mem_insert_self _ _)
            rcases hp y hynz hynu with hyA | hyB
            · rcases mem_insert.mp hxC with hxu | hxB
              · exact hUa_ne ⟨y, mem_inter.mpr ⟨(G.mem_neighborFinset u y).mpr (hxu ▸ hxy), hyA⟩⟩
              · exact hnab y hyA x hxB hxy.symm
            · exact hyn (mem_insert_of_mem hyB)
          rw [hyz_or] at hxy
          rcases mem_insert.mp hxC with hxu | hxB
          · exact hnzu (hxu ▸ hxy).symm
          · exact hZb_ne ⟨x, mem_inter.mpr ⟨(G.mem_neighborFinset z x).mpr hxy.symm, hxB⟩⟩
        have hCb_d4 : ∀ v ∈ Cb, 4 ≤ (G.neighborFinset v ∩ Cb).card := fun v hv =>
          hCb_d4Z v (mem_sdiff.mpr ⟨hv, fun h => hZb_ne ⟨v, mem_inter.mpr ⟨h, hv⟩⟩⟩)
        have hdeg3_le4 : (Cb.filter (fun v => (G.neighborFinset v ∩ Cb).card = 3)).card ≤ 4 := by
          have h0 : Cb.filter (fun v => (G.neighborFinset v ∩ Cb).card = 3) = ∅ :=
            filter_eq_empty_iff.mpr fun v hv h3 => by have := hCb_d4 v hv; omega
          rw [h0, card_empty]; omega
        rcases eight_vert_deg3_dichotomy_s5 G Cb hCb8 hCb_min hdeg3_le4 with hCyc | ⟨P, hP0, _⟩
        · obtain ⟨Cyc⟩ := hCyc; obtain ⟨ub, hubU⟩ := hUb_ne
          obtain ⟨Pb, hPb0, hPbC⟩ := cyc8_hampath_start_c1 G Cb hCb8 Cyc ub (inter_subset_right hubU)
          exact hglue_zu_c1 G z u huz Ca Cb (by omega) (by omega) hdj hza hzb hua hub (by omega)
            za hzza Pa hPal hPaC ub ((G.mem_neighborFinset u ub).mp (mem_inter.mp hubU).1) Pb hPb0 hPbC hzu
        · exfalso; rw [induce_deg_eq_inter_c1] at hP0; have := hCb_d4 (P.f 0).1 (P.f 0).2; omega

/-! ## 4. Main Theorem `S5_k1_sock_proved` -/

theorem S5_k1_sock_proved (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V)
    (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v)
    (hdz : G.degree z < 5) (hLs : Ls G < 10)
    (hn14 : 14 ≤ Fintype.card V) (hn17 : Fintype.card V ≤ 17)
    (S : Finset V) (hzS : z ∉ S) (hS1 : S.card = 1)
    (f : {w // w ≠ z ∧ w ∉ S} → Fin 2)
    (hf : Function.Surjective f)
    (hf_adj : ∀ u v : {w // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    IsTraceable G := by
  classical
  obtain ⟨u, huS⟩ := card_eq_one.mp hS1
  have huz : u ≠ z := fun h => hzS (huS ▸ h ▸ mem_singleton_self z)
  let Δ := Fintype.card V - 10
  have hΔ4 : 4 ≤ Δ := by omega
  have hΔ7 : Δ ≤ 7 := by omega
  have hn : Fintype.card V = 10 + Δ := by omega
  let A0 : Finset V := Finset.univ.filter fun v => ∃ h : v ≠ z ∧ v ∉ S, f ⟨v, h⟩ = 0
  let A1 : Finset V := Finset.univ.filter fun v => ∃ h : v ≠ z ∧ v ∉ S, f ⟨v, h⟩ = 1
  have hpart0 : ∀ v : V, v ≠ z → v ≠ u → v ∈ A0 ∨ v ∈ A1 := fun v hvz hvu => by
    have hvS : v ∉ S := fun h => hvu (mem_singleton.mp (huS ▸ h))
    by_cases hfv : f ⟨v, hvz, hvS⟩ = 0
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _, ⟨hvz, hvS⟩, hfv⟩)
    · have hfv1 : f ⟨v, hvz, hvS⟩ = 1 := Fin.ext (by
        have hlt := (f ⟨v, hvz, hvS⟩).2
        have hne : (f ⟨v, hvz, hvS⟩).1 ≠ 0 := fun h0 => hfv (Fin.ext h0)
        omega)
      exact Or.inr (mem_filter.mpr ⟨mem_univ _, ⟨hvz, hvS⟩, hfv1⟩)
  have hdj0 : Disjoint A0 A1 := Finset.disjoint_left.mpr fun v h0 h1 => by
    obtain ⟨_, h0'⟩ := (mem_filter.mp h0).2; obtain ⟨_, h1'⟩ := (mem_filter.mp h1).2
    rw [h0'] at h1'; contradiction
  have hnab0 : ∀ a ∈ A0, ∀ b ∈ A1, ¬ G.Adj a b := fun a ha b hb hab => by
    obtain ⟨ha_p, ha0⟩ := (mem_filter.mp ha).2; obtain ⟨hb_p, hb1⟩ := (mem_filter.mp hb).2
    have heq := hf_adj ⟨a, ha_p⟩ ⟨b, hb_p⟩ hab; rw [ha0, hb1] at heq; contradiction
  have hzA0 : z ∉ A0 := fun h => (mem_filter.mp h).2.1.1 rfl
  have hzA1 : z ∉ A1 := fun h => (mem_filter.mp h).2.1.1 rfl
  have huA0 : u ∉ A0 := fun h => (mem_filter.mp h).2.1.2 (huS ▸ mem_singleton_self u)
  have huA1 : u ∉ A1 := fun h => (mem_filter.mp h).2.1.2 (huS ▸ mem_singleton_self u)
  have hA0_ne : A0.Nonempty := by
    obtain ⟨⟨x, hx⟩, hfx⟩ := hf 0
    exact ⟨x, mem_filter.mpr ⟨mem_univ _, hx, hfx⟩⟩
  have hA1_ne : A1.Nonempty := by
    obtain ⟨⟨x, hx⟩, hfx⟩ := hf 1
    exact ⟨x, mem_filter.mpr ⟨mem_univ _, hx, hfx⟩⟩
  have hcs0 : A0.card + A1.card = 8 + Δ := by
    have hunion : A0 ∪ A1 = (Finset.univ.erase z).erase u := by
      ext v; simp only [mem_union, mem_erase, mem_univ, and_true]
      constructor
      · rintro (h | h)
        · exact ⟨fun h1 => huA0 (h1 ▸ h), fun h2 => hzA0 (h2 ▸ h)⟩
        · exact ⟨fun h1 => huA1 (h1 ▸ h), fun h2 => hzA1 (h2 ▸ h)⟩
      · rintro ⟨hvu, hvz⟩; exact hpart0 v hvz hvu
    have h1 := card_union_of_disjoint hdj0
    rw [hunion, card_erase_of_mem (mem_erase.mpr ⟨huz, mem_univ _⟩), card_erase_of_mem (mem_univ _), card_univ] at h1
    omega
  have hmain : ∀ (Ca Cb : Finset V), z ∉ Ca → z ∉ Cb → u ∉ Ca → u ∉ Cb →
      Disjoint Ca Cb → (∀ v : V, v ≠ z → v ≠ u → v ∈ Ca ∨ v ∈ Cb) →
      Ca.card + Cb.card = 8 + Δ → (∀ a ∈ Ca, ∀ b ∈ Cb, ¬ G.Adj a b) →
      Ca.Nonempty → Cb.Nonempty → Ca.card ≤ Cb.card → IsTraceable G := by
    intro Ca Cb hza hzb hua hub hdj hp hcs hnab hCa_ne hCb_ne hle
    by_cases hCa_le3 : Ca.card ≤ 3
    · exfalso
      obtain ⟨a0, ha0⟩ := hCa_ne
      have hsub : G.neighborFinset a0 ⊆ insert z (insert u (Ca.erase a0)) := fun t ht => by
        have hadj := (G.mem_neighborFinset a0 t).mp ht
        by_cases htz : t = z; exact htz ▸ mem_insert_self _ _
        by_cases htu : t = u; exact mem_insert_of_mem (htu ▸ mem_insert_self _ _)
        rcases hp t htz htu with htA | htB
        · exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hadj.ne.symm, htA⟩))
        · exact absurd hadj (hnab a0 ha0 t htB)
      have h1 := (card_le_card hsub).trans (card_insert_le _ _)
      have h2 := card_insert_le u (Ca.erase a0)
      have h3 := card_erase_of_mem ha0
      rw [G.card_neighborFinset_eq_degree] at h1
      have h4 := hrest a0 (fun h => hza (h ▸ ha0))
      omega
    · obtain ⟨_, _, hCa_min, _, _, _⟩ := fibre_deg_bounds_c1 G z u hrest Ca Cb hza hua hp hnab
      obtain ⟨_, _, hCb_min, _, _, _⟩ := fibre_deg_bounds_c1 G z u hrest Cb Ca hzb hub
        (fun v h1 h2 => (hp v h1 h2).symm) (fun b hb a ha hab => hnab a ha b hb hab.symm)
      by_cases hCa4 : Ca.card = 4
      · exact k1_s5_cb4_close G hConn z u huz hrest hdz hLs hΔ4 hΔ7 hn Cb Ca hzb hza hub hua hdj.symm
          (fun v h1 h2 => (hp v h1 h2).symm) (by omega) (fun b hb a ha hab => hnab a ha b hb hab.symm)
          hCb_min hCa_min hCa4
      · have hCa5_ge : 5 ≤ Ca.card := by omega
        by_cases hZa_ne : (G.neighborFinset z ∩ Ca).Nonempty
        · by_cases hCa5 : Ca.card = 5
          · exact s5_k1_ca5_close G hConn z u huz hrest hdz hLs hΔ4 hΔ7 hn Ca Cb hza hzb hua hub hdj hp hcs hnab hCa5 hZa_ne
          · by_cases hCa6 : Ca.card = 6
            · by_cases hOreA : ∀ x ∈ Ca, ∀ y ∈ Ca, x ≠ y → ¬ G.Adj x y →
                  Ca.card + 1 ≤ (G.neighborFinset x ∩ Ca).card + (G.neighborFinset y ∩ Ca).card
              · exact s5_k1_ca6_close G hConn z u huz hrest hdz hLs hΔ4 hΔ7 hn Ca Cb hza hzb hua hub hdj hp hcs hnab hCa6 hle hZa_ne hOreA
              · exact k1_s5_ca6_close G hConn z u huz hrest hdz hLs hΔ4 hΔ7 hn Ca Cb hza hzb hua hub hdj hp hcs hnab
                  hCa_min hCb_min hCa6 hOreA
            · have hCa7 : Ca.card = 7 := by omega
              exact s5_k1_ca7_close G hConn z u huz hrest hdz hLs hΔ4 hΔ7 hn Ca Cb hza hzb hua hub hdj hp hcs hnab hCa7 hle hZa_ne
        · exact s5_k1_noZa_close G hConn z u huz hrest hdz hLs hΔ4 hΔ7 hn Ca Cb hza hzb hua hub hdj hp hcs hnab hCa5_ge hle hZa_ne
  by_cases hle : A0.card ≤ A1.card
  · exact hmain A0 A1 hzA0 hzA1 huA0 huA1 hdj0 hpart0 hcs0 hnab0 hA0_ne hA1_ne hle
  · exact hmain A1 A0 hzA1 hzA0 huA1 huA0 hdj0.symm (fun v h1 h2 => (hpart0 v h1 h2).symm)
      (by omega) (fun b hb a ha hab => hnab0 a ha b hb hab.symm) hA1_ne hA0_ne (by omega)

end WOWII190
