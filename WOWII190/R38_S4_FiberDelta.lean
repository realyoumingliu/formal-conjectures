import WOWII190.DelZ_SmallDelta_S7

/-!
# `R38_S4_FiberDelta.lean` — δ = 2 small-fiber machinery (unblocks `k = 1`, `s = 4`)

Standalone GREEN module of lemmas for the `s = 4` small-fiber regime (internal
minimum degree `δ ≥ 2`), needed by the `k = 1` engine of `DelZ_S4_11to16_NonTough`.

**Correction to the naive HC classification.** At `s = 4` a fiber has internal `δ ≥ 2`,
and a `δ = 2` graph is **not** in general Hamiltonian-connected. The obstructions are
richer than `C₄`/bowtie:
- `C₄` (4-cycle): no Ham path between opposite (non-adjacent) vertices.
- `K₄ − e`: no Ham path between the ends of the missing edge **nor** between its two
  complementary (adjacent!) vertices.
- `C₅`, `C₅ + chord`, the house graph, `K₂,₃`, and the bowtie (n = 5) are 2-connected
  `δ ≥ 2` graphs that are not Hamiltonian-connected.
So the `k = 1` splice cannot assume Hamiltonian-connectedness; it must route the two
fibers with cycle covers / `Ore` and dispatch the exceptional structures separately.

This module ships the clean building blocks that *are* unconditionally true:

1. `delZ_s4_fiber_le4_hamCycle` — a `δ ≥ 2` fiber of size `3` or `4` has a Hamiltonian
   cycle (Ore: internal degree sum `≥ 4 ≥ |C|`).
2. `delZ_s4_fiber3_hamPath` — a `δ ≥ 2` fiber of size `3` is `K₃`, hence
   Hamiltonian-connected (Ore-HC: `3 + 1 = 4 ≤ deg u + deg v`).

These feed the cycle-splice `k1_splice_cycles_s4` and the small-fiber cases of the
`k = 1` closure. -/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Ore's theorem on an induced subgraph: a `δ ≥ 2` fiber `C` with `3 ≤ |C| ≤ 4` has a
Hamiltonian cycle. For every non-adjacent pair `u, v ∈ C`,
`|C| ≤ 4 ≤ 2 + 2 ≤ deg(u ∩ C) + deg(v ∩ C)`. -/
lemma delZ_s4_fiber_le4_hamCycle (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hC3 : 3 ≤ C.card) (hC4 : C.card ≤ 4)
    (hδ : ∀ v ∈ C, 2 ≤ (G.neighborFinset v ∩ C).card) :
    Nonempty (CycleVec (G.induce (C : Set V)) C.card) := by
  classical
  let H := G.induce (C : Set V)
  have hcard : Fintype.card (C : Set V) = C.card := Fintype.card_coe C
  have hdeg : ∀ u : (C : Set V), H.degree u = (G.neighborFinset u.1 ∩ C).card := fun u => by
    rw [← H.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
    · intro w hw
      exact mem_inter.mpr ⟨(G.mem_neighborFinset u.1 w.1).mpr ((H.mem_neighborFinset u w).mp hw), w.2⟩
    · intro w1 _ w2 _ h; exact Subtype.ext h
    · intro y hy
      exact ⟨⟨y, (mem_inter.mp hy).2⟩,
        (H.mem_neighborFinset u ⟨y, (mem_inter.mp hy).2⟩).mpr ((G.mem_neighborFinset u.1 y).mp (mem_inter.mp hy).1), rfl⟩
  obtain ⟨Q⟩ := exists_hamCycle_of_ore H (by rw [hcard]; exact hC3) (fun u v huv hna => by
    rw [hcard, hdeg u, hdeg v]
    have h1 := hδ u.1 u.2
    have h2 := hδ v.1 v.2
    omega)
  exact ⟨hcard ▸ Q⟩

/-- A `δ ≥ 2` fiber of size `3` is a triangle: Hamiltonian path between any two distinct
vertices (Ore-HC: `3 + 1 = 4 ≤ deg u + deg v`). -/
lemma delZ_s4_fiber3_hamPath (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hC3 : C.card = 3)
    (hδ : ∀ v ∈ C, 2 ≤ (G.neighborFinset v ∩ C).card)
    {a b : V} (ha : a ∈ C) (hb : b ∈ C) (hab : a ≠ b) :
    ∃ P : PathVec G (C.card - 1), P.f 0 = a ∧ P.f (Fin.last (C.card - 1)) = b ∧
      ∀ i, P.f i ∈ C := by
  classical
  refine hamPath_in_finset_of_ore G C (by omega) ?_ ha hb hab
  intro u hu v hv _ _hna
  have h1 := hδ u hu
  have h2 := hδ v hv
  rw [hC3]
  omega

/-- A `δ ≥ 2` fiber `C` of size `3` is `K₃`; combined with the cycle lemma this documents the
small-fiber Hamiltonicity facts used by `k1_splice_cycles_s4`. -/
lemma delZ_s4_fiber3_isK3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hC3 : C.card = 3)
    (hδ : ∀ v ∈ C, 2 ≤ (G.neighborFinset v ∩ C).card) :
    ∀ a ∈ C, ∀ b ∈ C, a ≠ b → G.Adj a b := by
  classical
  intro a ha b hb hab
  have hsub : G.neighborFinset a ∩ C ⊆ C.erase a := fun y hy =>
    mem_erase.mpr ⟨((G.mem_neighborFinset a y).mp (mem_inter.mp hy).1).ne.symm, (mem_inter.mp hy).2⟩
  have heq : G.neighborFinset a ∩ C = C.erase a := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_erase_of_mem ha, hC3]; exact hδ a ha
  have hb_in : b ∈ G.neighborFinset a ∩ C := by
    rw [heq]; exact mem_erase.mpr ⟨hab.symm, hb⟩
  exact (G.mem_neighborFinset a b).mp (mem_inter.mp hb_in).1

/-- Build a `PathVec G 3` through the chain `a - x - y - b` (four distinct vertices). -/
lemma delZ_s4_path4 (G : SimpleGraph V) (a x y b : V)
    (hax : G.Adj a x) (hxy : G.Adj x y) (hyb : G.Adj y b)
    (hd1 : a ≠ x) (hd2 : a ≠ y) (hd3 : a ≠ b) (hd4 : x ≠ y) (hd5 : x ≠ b) (hd6 : y ≠ b) :
    ∃ P : PathVec G 3, P.f 0 = a ∧ P.f (Fin.last 3) = b ∧
      ∀ i, P.f i ∈ ({a, x, y, b} : Finset V) := by
  classical
  let L : List V := [a, x, y, b]
  have hnodup : L.Nodup := by simp [L, hd1, hd2, hd3, hd4, hd5, hd6]
  have hchain : L.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    dsimp [L] at hi
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · simpa [L] using hax
    · simpa [L] using hxy
    · simpa [L] using hyb
  let P : PathVec G 3 := {
    f := fun i => L[i.1]'(by dsimp [L]; omega)
    inj := fun i j hij => Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hij)
    adj := fun t => List.isChain_iff_getElem.mp hchain t.1 (by dsimp [L]; omega)
  }
  refine ⟨P, ?_, ?_, ?_⟩
  · simp [P, L]
  · simp [P, L]
  · intro i; fin_cases i <;> simp [P, L]

/-- **Size-4 fiber Hamiltonian-path classification.** For a `4`-vertex fiber and distinct
`a, b ∈ C`, a Hamiltonian path from `a` to `b` inside `C` exists **iff** the two remaining
vertices can be ordered as `a - x - y - b` (or `a - y - x - b`). Equivalently this is the
`C₄` / `K₄ − e` / `K₄` trichotomy: the path fails exactly for the opposite pairs of `C₄`
and for the missing edge / its complement in `K₄ − e`. -/
lemma delZ_s4_fiber4_hamPath_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V)
    {a b : V} (ha : a ∈ C) (hb : b ∈ C) (hab : a ≠ b) :
    (∃ P : PathVec G 3, P.f 0 = a ∧ P.f (Fin.last 3) = b ∧ ∀ i, P.f i ∈ C) ↔
      ∃ x y : V, x ∈ C ∧ y ∈ C ∧ x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b ∧ x ≠ y ∧
        ((G.Adj a x ∧ G.Adj x y ∧ G.Adj y b) ∨ (G.Adj a y ∧ G.Adj y x ∧ G.Adj x b)) := by
  classical
  constructor
  · rintro ⟨P, hP0, hPl, hPC⟩
    let x := P.f (1 : Fin 4)
    let y := P.f (2 : Fin 4)
    have hx_ne_a : x ≠ a := by
      intro h
      have hij : P.f (1 : Fin 4) = P.f (0 : Fin 4) := by
        dsimp [x] at h; exact h.trans hP0.symm
      have hval := congrArg Fin.val (P.inj hij); norm_num at hval
    have hx_ne_b : x ≠ b := by
      intro h
      have hij : P.f (1 : Fin 4) = P.f (Fin.last 3) := by
        dsimp [x] at h; exact h.trans hPl.symm
      have hval := congrArg Fin.val (P.inj hij); norm_num at hval
    have hy_ne_a : y ≠ a := by
      intro h
      have hij : P.f (2 : Fin 4) = P.f (0 : Fin 4) := by
        dsimp [y] at h; exact h.trans hP0.symm
      have hval := congrArg Fin.val (P.inj hij); norm_num at hval
    have hy_ne_b : y ≠ b := by
      intro h
      have hij : P.f (2 : Fin 4) = P.f (Fin.last 3) := by
        dsimp [y] at h; exact h.trans hPl.symm
      have hval := congrArg Fin.val (P.inj hij); norm_num at hval
    have hxy_ne : x ≠ y := by
      intro h
      have hij : P.f (1 : Fin 4) = P.f (2 : Fin 4) := by
        dsimp [x, y] at h; exact h
      have hval := congrArg Fin.val (P.inj hij); norm_num at hval
    refine ⟨x, y, hPC (1 : Fin 4), hPC (2 : Fin 4),
      hx_ne_a, hx_ne_b, hy_ne_a, hy_ne_b, hxy_ne, ?_⟩
    have h0 : G.Adj a x := by
      dsimp [x]; exact hP0 ▸ P.adj (0 : Fin 3)
    have h1 : G.Adj x y := by
      dsimp [x, y]; exact P.adj (1 : Fin 3)
    have h2 : G.Adj y b := by
      dsimp [y]; exact hPl ▸ P.adj (2 : Fin 3)
    exact Or.inl ⟨h0, h1, h2⟩
  · rintro ⟨x, y, hxC, hyC, hxne_a, hxne_b, hyne_a, hyne_b, hxy, hchain⟩
    rcases hchain with h1 | h2
    · obtain ⟨P, hP0, hPl, hPC⟩ := delZ_s4_path4 G a x y b h1.1 h1.2.1 h1.2.2
        hxne_a.symm hyne_a.symm hab hxy hxne_b hyne_b
      refine ⟨P, hP0, hPl, ?_⟩
      intro i
      have hi := hPC i
      rw [mem_insert, mem_insert, mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact ha
      · exact hxC
      · exact hyC
      · exact hb
    · obtain ⟨P, hP0, hPl, hPC⟩ := delZ_s4_path4 G a y x b h2.1 h2.2.1 h2.2.2
        hyne_a.symm hxne_a.symm hab hxy.symm hyne_b hxne_b
      refine ⟨P, hP0, hPl, ?_⟩
      intro i
      have hi := hPC i
      rw [mem_insert, mem_insert, mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact ha
      · exact hyC
      · exact hxC
      · exact hb

/-- **The k=1 splice (glue).** Glue the two fiber paths with `z` and `u`:
`z - (za →ᵖ ua in Ca) - u - (ub →ᵖ bb in Cb)`, a Hamiltonian path of `G` whenever
`{z, u} ⊔ Ca ⊔ Cb` partitions `V`. The two fiber paths are supplied as hypotheses; they are
obtained from `delZ_s4_fiber4_hamPath_iff` (size-4 fiber) and `delZ_s4_fiber3_hamPath`
(size-3 partner). -/
lemma delZ_s4_k1_splice_diff (G : SimpleGraph V) [DecidableRel G.Adj]
    (z u : V) (huz : z ≠ u)
    (Ca Cb : Finset V) (hdisj : Disjoint Ca Cb)
    (hzCa : z ∉ Ca) (hzCb : z ∉ Cb) (huCa : u ∉ Ca) (huCb : u ∉ Cb)
    (hCa3 : 3 ≤ Ca.card) (hCb3 : 3 ≤ Cb.card)
    (hcard : Ca.card + Cb.card + 2 = Fintype.card V)
    (za ua ub bb : V)
    (hPab : ∃ P : PathVec G (Ca.card - 1), P.f 0 = za ∧ P.f (Fin.last (Ca.card - 1)) = ua ∧
      ∀ i, P.f i ∈ Ca)
    (hPcb : ∃ P : PathVec G (Cb.card - 1), P.f 0 = ub ∧ P.f (Fin.last (Cb.card - 1)) = bb ∧
      ∀ i, P.f i ∈ Cb)
    (hz_za : G.Adj z za) (hu_ua : G.Adj u ua) (hu_ub : G.Adj u ub) :
    IsTraceable G := by
  classical
  obtain ⟨Pa, hPa0, hPal, hPaC⟩ := hPab
  obtain ⟨Pb, hPb0, _, hPbC⟩ := hPcb
  let Qa := Pa.consHead z (fun i h => hzCa (h ▸ hPaC i)) (hPa0 ▸ hz_za)
  let Qb := Pb.consHead u (fun i h => huCb (h ▸ hPbC i)) (hPb0 ▸ hu_ub)
  have hQal : Qa.f (Fin.last _) = ua := by
    dsimp only [Qa, PathVec.consHead]
    have hnz : ¬ ((Fin.last (Ca.card - 1 + 1)).1 = 0) := by simp
    simp only [hnz, ↓reduceDIte]
    convert hPal using 2; exact Fin.ext (by simp)
  have hQb0 : Qb.f 0 = u := by simp [Qb, PathVec.consHead]
  have hQdisj : ∀ i j, Qa.f i ≠ Qb.f j := by
    intro i j; dsimp only [Qa, Qb, PathVec.consHead]
    split_ifs with h1 h2 h2
    · exact huz
    · exact fun h => hzCb (h ▸ hPbC _)
    · exact fun h => huCa (h ▸ hPaC _)
    · exact fun h => (Finset.disjoint_left.mp hdisj) (hPaC _) (h ▸ hPbC _)
  exact isTraceable_of_pathVec_card G (Qa.appendEdge Qb hQdisj (by rw [hQal, hQb0]; exact hu_ua.symm)) (by omega)

/-- **k=1 splice covering a size-4 fiber `Ca` and its size-3 partner `Cb`.** Given
`z ~ za`, `u ~ ua` (`za, ua ∈ Ca` distinct), `u ~ ub` (`ub ∈ Cb`), and a routing of the two
remaining `Ca`-vertices as `za - x - y - ua` or `za - y - x - ua` (exactly the
`delZ_s4_fiber4_hamPath_iff` disjunct; the `C4`/`K4−e` exceptional pairs are dispatched by
the caller via `delZ_s4_fiber_le4_hamCycle`), this yields `IsTraceable G`. The size-3
partner `Cb` is handled by `delZ_s4_fiber3_hamPath`. -/
lemma delZ_s4_k1_splice_size4_s3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z u : V) (huz : z ≠ u)
    (Ca Cb : Finset V) (hdisj : Disjoint Ca Cb)
    (hzCa : z ∉ Ca) (hzCb : z ∉ Cb) (huCa : u ∉ Ca) (huCb : u ∉ Cb)
    (hcard : Ca.card + Cb.card + 2 = Fintype.card V)
    (hCa4 : Ca.card = 4) (hCb3 : Cb.card = 3)
    (hδCb : ∀ v ∈ Cb, 2 ≤ (G.neighborFinset v ∩ Cb).card)
    (za ua ub : V) (hzaC : za ∈ Ca) (huaC : ua ∈ Ca) (hubC : ub ∈ Cb)
    (hza_ne : za ≠ ua) (hz_za : G.Adj z za) (hu_ua : G.Adj u ua) (hu_ub : G.Adj u ub)
    (hroute : ∃ x y : V, x ∈ Ca ∧ y ∈ Ca ∧ x ≠ za ∧ x ≠ ua ∧ y ≠ za ∧ y ≠ ua ∧ x ≠ y ∧
      ((G.Adj za x ∧ G.Adj x y ∧ G.Adj y ua) ∨ (G.Adj za y ∧ G.Adj y x ∧ G.Adj x ua))) :
    IsTraceable G := by
  classical
  have hPab : ∃ P : PathVec G 3, P.f 0 = za ∧ P.f (Fin.last 3) = ua ∧ ∀ i, P.f i ∈ Ca :=
    (delZ_s4_fiber4_hamPath_iff G Ca hzaC huaC hza_ne).mpr hroute
  have hCb_pos : 0 < (Cb.erase ub).card := by rw [Finset.card_erase_of_mem hubC, hCb3]; norm_num
  obtain ⟨bb, hbb⟩ := Finset.card_pos.mp hCb_pos
  have hbbC : bb ∈ Cb := (Finset.mem_erase.mp hbb).2
  have hub_ne : ub ≠ bb := (Finset.mem_erase.mp hbb).1.symm
  have hPcb : ∃ P : PathVec G (Cb.card - 1), P.f 0 = ub ∧ P.f (Fin.last (Cb.card - 1)) = bb ∧
      ∀ i, P.f i ∈ Cb :=
    delZ_s4_fiber3_hamPath G Cb hCb3 hδCb hubC hbbC hub_ne
  have hPab' : ∃ P : PathVec G (Ca.card - 1), P.f 0 = za ∧ P.f (Fin.last (Ca.card - 1)) = ua ∧
      ∀ i, P.f i ∈ Ca := by
    rw [hCa4]
    simpa using hPab
  exact delZ_s4_k1_splice_diff G z u huz Ca Cb hdisj hzCa hzCb huCa huCb (by omega) (by omega)
    hcard za ua ub bb hPab' hPcb hz_za hu_ua hu_ub

/-- A **bad** fiber vertex (adjacent to none of `s₁`, `s₂`, `z`) has at least 4 neighbors
inside its own fiber: all its neighbors are internal, and `deg ≥ 4`. This is the core
`δ ≥ 4` upgrade used by the size-5+ domination machinery. -/
lemma delZ_s4_bad_internal4 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (s1 s2 : V) (S : Finset V) (hS_eq : S = ({s1, s2} : Finset V))
    (F : Finset V) (hzF : z ∉ F)
    (hclosed : ∀ v ∈ F, ∀ w : V, G.Adj v w → w ∈ F ∨ w ∈ S ∨ w = z)
    (v : V) (hv : v ∈ F)
    (hn1 : ¬ G.Adj v s1) (hn2 : ¬ G.Adj v s2) (hnz : ¬ G.Adj v z) :
    4 ≤ (G.neighborFinset v ∩ F).card := by
  classical
  have hvz : v ≠ z := fun h => hzF (h ▸ hv)
  have hsub : G.neighborFinset v ⊆ G.neighborFinset v ∩ F := fun w hw => by
    have hadj := (G.mem_neighborFinset v w).mp hw
    have hc := hclosed v hv w hadj
    rcases hc with hwF | hwS | hwz
    · exact mem_inter.mpr ⟨hw, hwF⟩
    · rw [hS_eq] at hwS
      rcases Finset.mem_insert.mp hwS with h1 | h2
      · exact False.elim (hn1 (h1 ▸ hadj))
      · have h2' : w = s2 := Finset.mem_singleton.mp h2
        exact False.elim (hn2 (h2' ▸ hadj))
    · exact False.elim (hnz (hwz ▸ hadj))
  have hle := Finset.card_le_card hsub
  have hdeg := hrest v hvz
  rw [G.card_neighborFinset_eq_degree] at hle
  omega

/-- A bad vertex of a size-`m` fiber misses at most `m - 5` other fiber vertices.
This **generalizes `delZ_s4_bad_univ5`** (`m = 5` ⇒ misses 0, i.e. universal) to size
`6, 7, 8` fibers (`m - 5 = 1, 2, 3`), the exact ingredient missing for `k = 2, n = 14..16`. -/
lemma delZ_s4_bad_miss_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (s1 s2 : V) (S : Finset V) (hS_eq : S = ({s1, s2} : Finset V))
    (F : Finset V) (hzF : z ∉ F)
    (hclosed : ∀ v ∈ F, ∀ w : V, G.Adj v w → w ∈ F ∨ w ∈ S ∨ w = z)
    (v : V) (hv : v ∈ F)
    (hn1 : ¬ G.Adj v s1) (hn2 : ¬ G.Adj v s2) (hnz : ¬ G.Adj v z) :
    ((F.erase v).filter (fun w => ¬ G.Adj v w)).card ≤ F.card - 5 := by
  classical
  have h4 : 4 ≤ (G.neighborFinset v ∩ F).card :=
    delZ_s4_bad_internal4 G z hrest s1 s2 S hS_eq F hzF hclosed v hv hn1 hn2 hnz
  have hsub : G.neighborFinset v ∩ F ⊆ F.erase v := fun w hw =>
    Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v w).mp (mem_inter.mp hw).1).ne.symm, (mem_inter.mp hw).2⟩
  have hmiss : (F.erase v).filter (fun w => ¬ G.Adj v w) = (F.erase v) \ (G.neighborFinset v ∩ F) := by
    apply Finset.ext
    intro w
    by_cases hw : w ∈ F.erase v
    · simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter, hw, true_and]
      rw [G.mem_neighborFinset]
      constructor
      · intro hnad
        exact fun hm => hnad hm.1
      · intro hnot
        by_cases hadj : G.Adj v w
        · exact False.elim (hnot ⟨hadj, (Finset.mem_erase.mp hw).2⟩)
        · exact hadj
    · simp [hw]
  rw [hmiss, Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem hv]
  omega

/-- **Size-6 fiber domination by one bad vertex.** A bad vertex `v` of a size-6 fiber misses
at most **one** other fiber vertex, and `{v}` plus that missed set dominates the whole fiber.
This is the domination half of the `k = 2, n = 14..16` CDS; the connectivity half (routing
`v` to `{s₁, s₂, z}` through a neighbor) is the remaining assembly step. -/
lemma delZ_s4_size6_bad_dom (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (s1 s2 : V) (S : Finset V) (hS_eq : S = ({s1, s2} : Finset V))
    (F : Finset V) (hzF : z ∉ F) (hF6 : F.card = 6)
    (hclosed : ∀ v ∈ F, ∀ w : V, G.Adj v w → w ∈ F ∨ w ∈ S ∨ w = z)
    (v : V) (hv : v ∈ F)
    (hn1 : ¬ G.Adj v s1) (hn2 : ¬ G.Adj v s2) (hnz : ¬ G.Adj v z) :
    ((F.erase v).filter (fun w => ¬ G.Adj v w)).card ≤ 1 ∧
      ∀ x ∈ F, x = v ∨ G.Adj v x ∨ x ∈ (F.erase v).filter (fun w => ¬ G.Adj v w) := by
  classical
  have h1 : ((F.erase v).filter (fun w => ¬ G.Adj v w)).card ≤ F.card - 5 :=
    delZ_s4_bad_miss_le G z hrest s1 s2 S hS_eq F hzF hclosed v hv hn1 hn2 hnz
  rw [hF6] at h1
  constructor
  · omega
  · intro x hx
    by_cases hxv : x = v
    · exact Or.inl hxv
    · by_cases hadj : G.Adj v x
      · exact Or.inr (Or.inl hadj)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxv, hx⟩, hadj⟩))

/-! ### k=2 infrastructure (non-private re-derivation of the main module's private helpers) -/

omit [Fintype V] [DecidableEq V] in
lemma delZ_s4_walk_end_mem_of_closed (G : SimpleGraph V) (A : Finset V) :
    ∀ {x y : V} (_ : G.Walk x y), x ∈ A → (∀ a ∈ A, ∀ b, G.Adj a b → b ∈ A) → y ∈ A := by
  intro x y p
  induction p with
  | nil => intro hx _; exact hx
  | cons hxy _ ih => intro hx hclosed; exact ih (hclosed _ hx _ hxy) hclosed

omit [Fintype V] [DecidableEq V] in
lemma delZ_s4_exists_edge_leaving (G : SimpleGraph V) (hConn : G.Connected) (A : Finset V)
    {x y : V} (hx : x ∈ A) (hy : y ∉ A) :
    ∃ a ∈ A, ∃ b, b ∉ A ∧ G.Adj a b := by
  by_contra h; push Not at h
  obtain ⟨p⟩ := hConn x y
  exact hy (delZ_s4_walk_end_mem_of_closed G A p hx fun a ha b hab => by
    by_contra hb; exact h a ha b hb hab)

def delZ_s4_cutFiber (z : V) (S : Finset V) {k : ℕ}
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k) (i : Fin k) : Finset V :=
  Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = i)

lemma delZ_s4_cutFiber_disjoint (z : V) (S : Finset V) {k : ℕ}
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k) :
    Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) (delZ_s4_cutFiber z S f) := by
  intro i _ j _ hij
  change Disjoint (delZ_s4_cutFiber z S f i) (delZ_s4_cutFiber z S f j)
  rw [Finset.disjoint_left]
  intro w hwi hwj
  simp only [delZ_s4_cutFiber, mem_filter] at hwi hwj
  obtain ⟨_, hfi⟩ := hwi.2; obtain ⟨_, hfj⟩ := hwj.2
  exact hij (hfi.symm.trans hfj)

lemma delZ_s4_cutFiber_nonempty (z : V) (S : Finset V) {k : ℕ}
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k) (hf : Function.Surjective f) (i : Fin k) :
    (delZ_s4_cutFiber z S f i).Nonempty := by
  obtain ⟨w, hw⟩ := hf i
  exact ⟨w.1, mem_filter.mpr ⟨mem_univ w.1, w.2, hw⟩⟩

lemma delZ_s4_cutFiber_not_mem_z (z : V) (S : Finset V) {k : ℕ}
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k) (i : Fin k) : z ∉ delZ_s4_cutFiber z S f i := by
  intro h
  simp only [delZ_s4_cutFiber, mem_filter] at h
  exact h.2.choose.1 rfl

lemma delZ_s4_cutFiber_disjoint_S (z : V) (S : Finset V) {k : ℕ}
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k) (i : Fin k) :
    Disjoint (delZ_s4_cutFiber z S f i) S := by
  rw [Finset.disjoint_left]
  intro w hwi hwS
  simp only [delZ_s4_cutFiber, mem_filter] at hwi
  exact hwi.2.choose.2 hwS

lemma delZ_s4_cutFiber_closed (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) (S : Finset V) {k : ℕ}
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (i : Fin k) : ∀ v ∈ delZ_s4_cutFiber z S f i, ∀ w, G.Adj v w →
      w ∈ delZ_s4_cutFiber z S f i ∨ w ∈ S ∨ w = z := by
  intro v hv w hadj
  simp only [delZ_s4_cutFiber, mem_filter] at hv
  obtain ⟨hv', hfv⟩ := hv.2
  by_cases hwz : w = z
  · exact Or.inr (Or.inr hwz)
  · by_cases hwS : w ∈ S
    · exact Or.inr (Or.inl hwS)
    · exact Or.inl (mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩,
        (hno ⟨v, hv'⟩ ⟨w, hwz, hwS⟩ hadj).symm.trans hfv⟩)

lemma delZ_s4_cutFiber_union (z : V) (S : Finset V) {k : ℕ}
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k) (hzS : z ∉ S) :
    (Finset.univ.biUnion (delZ_s4_cutFiber z S f)) ∪ insert z S = Finset.univ := by
  ext w; simp only [mem_union, mem_biUnion, mem_univ, true_and, mem_insert, iff_true]
  by_cases hwz : w = z
  · exact Or.inr (Or.inl hwz)
  · by_cases hwS : w ∈ S
    · exact Or.inr (Or.inr hwS)
    · exact Or.inl ⟨f ⟨w, hwz, hwS⟩, mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩, rfl⟩⟩

lemma delZ_s4_cutFiber_disjoint_zS (z : V) (S : Finset V) {k : ℕ}
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k) (hzS : z ∉ S) :
    Disjoint (Finset.univ.biUnion (delZ_s4_cutFiber z S f)) (insert z S) := by
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  simp only [mem_biUnion, mem_univ, true_and, delZ_s4_cutFiber, mem_filter] at hw1
  obtain ⟨_, ⟨hwz, hwS⟩, _⟩ := hw1
  rcases mem_insert.mp hw2 with hweq | hwS'
  · exact hwz hweq
  · exact hwS hwS'

lemma delZ_s4_cutFiber_sum_card (z : V) (S : Finset V) {k : ℕ}
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k) (hzS : z ∉ S) :
    ∑ i : Fin k, (delZ_s4_cutFiber z S f i).card = Fintype.card V - 1 - S.card := by
  have hunion : (Finset.univ.biUnion (delZ_s4_cutFiber z S f)) ∪ insert z S = Finset.univ :=
    delZ_s4_cutFiber_union z S f hzS
  have hdisj := delZ_s4_cutFiber_disjoint z S f
  have hdisj_zS := delZ_s4_cutFiber_disjoint_zS z S f hzS
  have h := congrArg Finset.card hunion
  rw [card_union_of_disjoint hdisj_zS, card_biUnion hdisj, card_insert_of_notMem hzS, card_univ] at h
  omega

lemma delZ_s4_cutFiber_lb_s4 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (S : Finset V) {k : ℕ}
    (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hzS : z ∉ S)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (k + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hSk : S.card = k) (i : Fin (k + 1)) :
    4 - k ≤ (delZ_s4_cutFiber z S f i).card := by
  obtain ⟨w, hw⟩ := hf i
  have hwi : w.1 ∈ delZ_s4_cutFiber z S f i := mem_filter.mpr ⟨mem_univ w.1, w.2, hw⟩
  have hwz := w.2.1
  have hsub : G.neighborFinset w.1 ⊆ (delZ_s4_cutFiber z S f i).erase w.1 ∪ insert z S := fun x hx => by
    have hadj := (G.mem_neighborFinset w.1 x).mp hx
    by_cases hxz : x = z
    · exact mem_union_right _ (hxz ▸ mem_insert_self _ _)
    · by_cases hxS : x ∈ S
      · exact mem_union_right _ (mem_insert_of_mem hxS)
      · exact mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm,
          mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨w.1, hwz, w.2.2⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hw⟩⟩)
  have hfib_pos : 1 ≤ (delZ_s4_cutFiber z S f i).card := Finset.card_pos.mpr ⟨w.1, hwi⟩
  have h1 := (card_le_card hsub).trans (card_union_le ((delZ_s4_cutFiber z S f i).erase w.1) (insert z S))
  rw [card_erase_of_mem hwi, card_insert_of_notMem hzS, hSk] at h1
  have hdeg := hrest w.1 hwz
  rw [← G.card_neighborFinset_eq_degree] at hdeg
  omega

lemma delZ_s4_dom3_le4 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (s1 s2 : V) (S : Finset V) (hS_eq : S = ({s1, s2} : Finset V))
    (F : Finset V) (hF4 : F.card ≤ 4) (hzF : z ∉ F)
    (hclosed : ∀ v ∈ F, ∀ w, G.Adj v w → w ∈ F ∨ w ∈ S ∨ w = z)
    (v : V) (hv : v ∈ F) :
    G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v z := by
  classical
  by_contra hmiss; push Not at hmiss
  have hvz : v ≠ z := fun h => hzF (h ▸ hv)
  have hsub : G.neighborFinset v ⊆ F.erase v := fun x hx => by
    have hadj := (G.mem_neighborFinset v x).mp hx
    have hc := hclosed v hv x hadj
    rcases hc with hxF | hxS | hxz
    · exact mem_erase.mpr ⟨hadj.ne.symm, hxF⟩
    · rw [hS_eq] at hxS
      rcases Finset.mem_insert.mp hxS with h1 | h2
      · exact False.elim (hmiss.1 (h1 ▸ hadj))
      · have h2' : x = s2 := Finset.mem_singleton.mp h2
        exact False.elim (hmiss.2.1 (h2' ▸ hadj))
    · exact False.elim (hmiss.2.2 (hxz ▸ hadj))
  have h1 := card_le_card hsub
  rw [Finset.card_erase_of_mem hv] at h1
  have hdeg : 4 ≤ (G.neighborFinset v).card := by
    rw [G.card_neighborFinset_eq_degree]; exact hrest v hvz
  omega

lemma delZ_s4_dom2_3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (s1 s2 : V) (S : Finset V) (hS_eq : S = ({s1, s2} : Finset V))
    (F : Finset V) (hF3 : F.card = 3) (hzF : z ∉ F)
    (hclosed : ∀ v ∈ F, ∀ w, G.Adj v w → w ∈ F ∨ w ∈ S ∨ w = z)
    (v : V) (hv : v ∈ F) :
    G.Adj v s1 ∨ G.Adj v s2 := by
  classical
  by_contra hmiss; push Not at hmiss
  have hvz : v ≠ z := fun h => hzF (h ▸ hv)
  have hsub : G.neighborFinset v ⊆ insert z (F.erase v) := fun x hx => by
    have hadj := (G.mem_neighborFinset v x).mp hx
    have hc := hclosed v hv x hadj
    rcases hc with hxF | hxS | hxz
    · exact mem_insert_of_mem (mem_erase.mpr ⟨hadj.ne.symm, hxF⟩)
    · rw [hS_eq] at hxS
      rcases Finset.mem_insert.mp hxS with h1 | h2
      · exact False.elim (hmiss.1 (h1 ▸ hadj))
      · have h2' : x = s2 := Finset.mem_singleton.mp h2
        exact False.elim (hmiss.2 (h2' ▸ hadj))
    · exact hxz ▸ mem_insert_self z (F.erase v)
  have h1 := card_le_card hsub
  have h2 := Finset.card_insert_le z (F.erase v)
  rw [Finset.card_erase_of_mem hv, hF3] at h2
  have hdeg : 4 ≤ (G.neighborFinset v).card := by
    rw [G.card_neighborFinset_eq_degree]; exact hrest v hvz
  omega

lemma delZ_s4_bad_univ5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (s1 s2 : V) (S : Finset V) (hS_eq : S = ({s1, s2} : Finset V))
    (F : Finset V) (hF5 : F.card ≤ 5) (hzF : z ∉ F)
    (hclosed : ∀ v ∈ F, ∀ w, G.Adj v w → w ∈ F ∨ w ∈ S ∨ w = z)
    (v w : V) (hv : v ∈ F) (hw : w ∈ F) (hvw : v ≠ w)
    (hn1 : ¬ G.Adj v s1) (hn2 : ¬ G.Adj v s2) (hnz : ¬ G.Adj v z) :
    G.Adj v w := by
  classical
  have hvz : v ≠ z := fun h => hzF (h ▸ hv)
  have hsub : G.neighborFinset v ⊆ F.erase v := fun x hx => by
    have hadj := (G.mem_neighborFinset v x).mp hx
    have hc := hclosed v hv x hadj
    rcases hc with hxF | hxS | hxz
    · exact mem_erase.mpr ⟨hadj.ne.symm, hxF⟩
    · rw [hS_eq] at hxS
      rcases Finset.mem_insert.mp hxS with h1 | h2
      · exact False.elim (hn1 (h1 ▸ hadj))
      · have h2' : x = s2 := Finset.mem_singleton.mp h2
        exact False.elim (hn2 (h2' ▸ hadj))
    · exact False.elim (hnz (hxz ▸ hadj))
  have heq : G.neighborFinset v = F.erase v := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_erase_of_mem hv]
    have hdeg : 4 ≤ (G.neighborFinset v).card := by
      rw [G.card_neighborFinset_eq_degree]; exact hrest v hvz
    omega
  have hw_er : w ∈ F.erase v := mem_erase.mpr ⟨hvw.symm, hw⟩
  exact (G.mem_neighborFinset v w).mp (heq.symm ▸ hw_er)

lemma delZ_s4_single_z3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (s1 s2 : V) (S : Finset V) (hS_eq : S = ({s1, s2} : Finset V))
    (F : Finset V) (hF3 : F.card = 3) (hzF : z ∉ F)
    (hclosed : ∀ v ∈ F, ∀ w, G.Adj v w → w ∈ F ∨ w ∈ S ∨ w = z)
    (v : V) (hv : v ∈ F) (hvs1 : G.Adj v s1) (hn2 : ¬ G.Adj v s2) :
    G.Adj v z := by
  classical
  by_contra hnz
  have hvz : v ≠ z := fun h => hzF (h ▸ hv)
  have hsub : G.neighborFinset v ⊆ insert s1 (F.erase v) := fun x hx => by
    have hadj := (G.mem_neighborFinset v x).mp hx
    have hc := hclosed v hv x hadj
    rcases hc with hxF | hxS | hxz
    · exact mem_insert_of_mem (mem_erase.mpr ⟨hadj.ne.symm, hxF⟩)
    · rw [hS_eq] at hxS
      rcases Finset.mem_insert.mp hxS with h1 | h2
      · exact h1 ▸ mem_insert_self s1 (F.erase v)
      · have h2' : x = s2 := Finset.mem_singleton.mp h2
        exact False.elim (hn2 (h2' ▸ hadj))
    · exact False.elim (hnz (hxz ▸ hadj))
  have h1 := card_le_card hsub
  have h2 := Finset.card_insert_le s1 (F.erase v)
  rw [Finset.card_erase_of_mem hv, hF3] at h2
  have hdeg : 4 ≤ (G.neighborFinset v).card := by
    rw [G.card_neighborFinset_eq_degree]; exact hrest v hvz
  omega

lemma delZ_s4_single_z3' (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (s1 s2 : V) (S : Finset V) (hS_eq : S = ({s1, s2} : Finset V))
    (F : Finset V) (hF3 : F.card = 3) (hzF : z ∉ F)
    (hclosed : ∀ v ∈ F, ∀ w, G.Adj v w → w ∈ F ∨ w ∈ S ∨ w = z)
    (v : V) (hv : v ∈ F) (hvs2 : G.Adj v s2) (hn1 : ¬ G.Adj v s1) :
    G.Adj v z := by
  classical
  by_contra hnz
  have hvz : v ≠ z := fun h => hzF (h ▸ hv)
  have hsub : G.neighborFinset v ⊆ insert s2 (F.erase v) := fun x hx => by
    have hadj := (G.mem_neighborFinset v x).mp hx
    have hc := hclosed v hv x hadj
    rcases hc with hxF | hxS | hxz
    · exact mem_insert_of_mem (mem_erase.mpr ⟨hadj.ne.symm, hxF⟩)
    · rw [hS_eq] at hxS
      rcases Finset.mem_insert.mp hxS with h1 | h2
      · exact False.elim (hn1 (h1 ▸ hadj))
      · have h2' : x = s2 := Finset.mem_singleton.mp h2
        exact h2' ▸ mem_insert_self s2 (F.erase v)
    · exact False.elim (hnz (hxz ▸ hadj))
  have h1 := card_le_card hsub
  have h2 := Finset.card_insert_le s2 (F.erase v)
  rw [Finset.card_erase_of_mem hv, hF3] at h2
  have hdeg : 4 ≤ (G.neighborFinset v).card := by
    rw [G.card_neighborFinset_eq_degree]; exact hrest v hvz
  omega

lemma delZ_s4_single_univ4 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (s1 s2 : V) (S : Finset V) (hS_eq : S = ({s1, s2} : Finset V))
    (F : Finset V) (hF4 : F.card ≤ 4) (hzF : z ∉ F) (hs1F : s1 ∉ F)
    (hclosed : ∀ v ∈ F, ∀ w, G.Adj v w → w ∈ F ∨ w ∈ S ∨ w = z)
    (v w : V) (hv : v ∈ F) (hw : w ∈ F) (hvw : v ≠ w)
    (hvs1 : G.Adj v s1) (hn2 : ¬ G.Adj v s2) (hnz : ¬ G.Adj v z) :
    G.Adj v w := by
  classical
  have hvz : v ≠ z := fun h => hzF (h ▸ hv)
  have hsub : G.neighborFinset v ⊆ insert s1 (F.erase v) := fun x hx => by
    have hadj := (G.mem_neighborFinset v x).mp hx
    have hc := hclosed v hv x hadj
    rcases hc with hxF | hxS | hxz
    · exact mem_insert_of_mem (mem_erase.mpr ⟨hadj.ne.symm, hxF⟩)
    · rw [hS_eq] at hxS
      rcases Finset.mem_insert.mp hxS with h1 | h2
      · exact h1 ▸ mem_insert_self s1 (F.erase v)
      · have h2' : x = s2 := Finset.mem_singleton.mp h2
        exact False.elim (hn2 (h2' ▸ hadj))
    · exact False.elim (hnz (hxz ▸ hadj))
  have heq : G.neighborFinset v = insert s1 (F.erase v) := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_insert_of_notMem]
    · rw [Finset.card_erase_of_mem hv]
      have hdeg : 4 ≤ (G.neighborFinset v).card := by
        rw [G.card_neighborFinset_eq_degree]; exact hrest v hvz
      omega
    · intro h; exact hs1F (Finset.mem_of_mem_erase h)
  have hw_er : w ∈ F.erase v := mem_erase.mpr ⟨hvw.symm, hw⟩
  have hw_in : w ∈ insert s1 (F.erase v) := mem_insert_of_mem hw_er
  exact (G.mem_neighborFinset v w).mp (heq.symm ▸ hw_in)

lemma delZ_s4_single_univ4' (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (s1 s2 : V) (S : Finset V) (hS_eq : S = ({s1, s2} : Finset V))
    (F : Finset V) (hF4 : F.card ≤ 4) (hzF : z ∉ F) (hs2F : s2 ∉ F)
    (hclosed : ∀ v ∈ F, ∀ w, G.Adj v w → w ∈ F ∨ w ∈ S ∨ w = z)
    (v w : V) (hv : v ∈ F) (hw : w ∈ F) (hvw : v ≠ w)
    (hvs2 : G.Adj v s2) (hn1 : ¬ G.Adj v s1) (hnz : ¬ G.Adj v z) :
    G.Adj v w := by
  classical
  have hvz : v ≠ z := fun h => hzF (h ▸ hv)
  have hsub : G.neighborFinset v ⊆ insert s2 (F.erase v) := fun x hx => by
    have hadj := (G.mem_neighborFinset v x).mp hx
    have hc := hclosed v hv x hadj
    rcases hc with hxF | hxS | hxz
    · exact mem_insert_of_mem (mem_erase.mpr ⟨hadj.ne.symm, hxF⟩)
    · rw [hS_eq] at hxS
      rcases Finset.mem_insert.mp hxS with h1 | h2
      · exact False.elim (hn1 (h1 ▸ hadj))
      · have h2' : x = s2 := Finset.mem_singleton.mp h2
        exact h2' ▸ mem_insert_self s2 (F.erase v)
    · exact False.elim (hnz (hxz ▸ hadj))
  have heq : G.neighborFinset v = insert s2 (F.erase v) := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_insert_of_notMem]
    · rw [Finset.card_erase_of_mem hv]
      have hdeg : 4 ≤ (G.neighborFinset v).card := by
        rw [G.card_neighborFinset_eq_degree]; exact hrest v hvz
      omega
    · intro h; exact hs2F (Finset.mem_of_mem_erase h)
  have hw_er : w ∈ F.erase v := mem_erase.mpr ⟨hvw.symm, hw⟩
  have hw_in : w ∈ insert s2 (F.erase v) := mem_insert_of_mem hw_er
  exact (G.mem_neighborFinset v w).mp (heq.symm ▸ hw_in)

lemma delZ_s4_univ4_z (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (s1 s2 : V) (S : Finset V) (hS_eq : S = ({s1, s2} : Finset V))
    (F : Finset V) (hF4 : F.card ≤ 4) (hzF : z ∉ F)
    (hclosed : ∀ v ∈ F, ∀ w, G.Adj v w → w ∈ F ∨ w ∈ S ∨ w = z)
    (v w : V) (hv : v ∈ F) (hw : w ∈ F) (hvw : v ≠ w)
    (hn1 : ¬ G.Adj v s1) (hn2 : ¬ G.Adj v s2) :
    G.Adj v w := by
  classical
  have hvz : v ≠ z := fun h => hzF (h ▸ hv)
  have hsub : G.neighborFinset v ⊆ insert z (F.erase v) := fun x hx => by
    have hadj := (G.mem_neighborFinset v x).mp hx
    have hc := hclosed v hv x hadj
    rcases hc with hxF | hxS | hxz
    · exact mem_insert_of_mem (mem_erase.mpr ⟨hadj.ne.symm, hxF⟩)
    · rw [hS_eq] at hxS
      rcases Finset.mem_insert.mp hxS with h1 | h2
      · exact False.elim (hn1 (h1 ▸ hadj))
      · have h2' : x = s2 := Finset.mem_singleton.mp h2
        exact False.elim (hn2 (h2' ▸ hadj))
    · exact hxz ▸ mem_insert_self z (F.erase v)
  have heq : G.neighborFinset v = insert z (F.erase v) := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_insert_of_notMem]
    · rw [Finset.card_erase_of_mem hv]
      have hdeg : 4 ≤ (G.neighborFinset v).card := by
        rw [G.card_neighborFinset_eq_degree]; exact hrest v hvz
      omega
    · intro h; exact hzF (Finset.mem_of_mem_erase h)
  have hw_er : w ∈ F.erase v := mem_erase.mpr ⟨hvw.symm, hw⟩
  have hw_in : w ∈ insert z (F.erase v) := mem_insert_of_mem hw_er
  exact (G.mem_neighborFinset v w).mp (heq.symm ▸ hw_in)

/-- Size-≤5 fiber: `v ~ s₂` with `¬ v ~ s₁`, `¬ v ~ z`, `¬ v ~ g` forces `v ~ u`
(where `v, u, g` are distinct fiber vertices). By `deg v ≥ 4`, `v`'s `≥ 3` internal neighbors
must be exactly `F \ {v, g}`, so in particular `v ~ u`. This is the size-5 replacement for
`delZ_s4_univ4_z` (which only holds up to size 4). -/
lemma delZ_s4_size5_vs2_conn (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (s1 s2 : V) (S : Finset V) (hS_eq : S = ({s1, s2} : Finset V))
    (F : Finset V) (hF5 : F.card ≤ 5) (hzF : z ∉ F)
    (hclosed : ∀ v ∈ F, ∀ w, G.Adj v w → w ∈ F ∨ w ∈ S ∨ w = z)
    (v u g : V) (hv : v ∈ F) (hu : u ∈ F) (hg : g ∈ F) (hvu : v ≠ u) (hvg : v ≠ g) (hug : u ≠ g)
    (hvs2 : G.Adj v s2) (hn1 : ¬ G.Adj v s1) (hnz : ¬ G.Adj v z) (hng : ¬ G.Adj v g) :
    G.Adj v u := by
  classical
  have hvz : v ≠ z := fun h => hzF (h ▸ hv)
  have hdeg : 4 ≤ (G.neighborFinset v).card := by
    rw [G.card_neighborFinset_eq_degree]; exact hrest v hvz
  have hsub : G.neighborFinset v ⊆ ((F.erase v).erase g) ∪ ({s2} : Finset V) := fun w hw => by
    have hadj := (G.mem_neighborFinset v w).mp hw
    have hc := hclosed v hv w hadj
    rcases hc with hF' | hS | hz
    · have hwg : w ≠ g := fun h => hng (h ▸ hadj)
      exact mem_union_left _ (mem_erase.mpr ⟨hwg, mem_erase.mpr ⟨hadj.ne.symm, hF'⟩⟩)
    · rw [hS_eq] at hS
      rcases Finset.mem_insert.mp hS with h1 | h2
      · exact False.elim (hn1 (h1 ▸ hadj))
      · have h2' : w = s2 := Finset.mem_singleton.mp h2
        exact mem_union_right _ (by simp [h2'])
    · exact False.elim (hnz (hz ▸ hadj))
  have hg_er : g ∈ F.erase v := mem_erase.mpr ⟨hvg.symm, hg⟩
  have hrhs : ((F.erase v).erase g ∪ ({s2} : Finset V)).card ≤ 4 := by
    have c1 := card_union_le ((F.erase v).erase g) ({s2} : Finset V)
    rw [card_singleton, card_erase_of_mem hg_er, card_erase_of_mem hv] at c1
    omega
  have hle := card_le_card hsub
  have heq : G.neighborFinset v = ((F.erase v).erase g) ∪ ({s2} : Finset V) := by
    apply Finset.eq_of_subset_of_card_le hsub
    omega
  have hu_in : u ∈ (F.erase v).erase g := mem_erase.mpr ⟨hug, mem_erase.mpr ⟨hvu.symm, hu⟩⟩
  exact (G.mem_neighborFinset v u).mp (heq.symm ▸ (mem_union_left _ hu_in))

/-- Symmetric of `delZ_s4_size5_vs2_conn`: `v ~ s₁` with `¬ v ~ s₂`, `¬ v ~ z`, `¬ v ~ g`
forces `v ~ u`. -/
lemma delZ_s4_size5_vs1_conn (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (s1 s2 : V) (S : Finset V) (hS_eq : S = ({s1, s2} : Finset V))
    (F : Finset V) (hF5 : F.card ≤ 5) (hzF : z ∉ F)
    (hclosed : ∀ v ∈ F, ∀ w, G.Adj v w → w ∈ F ∨ w ∈ S ∨ w = z)
    (v u g : V) (hv : v ∈ F) (hu : u ∈ F) (hg : g ∈ F) (hvu : v ≠ u) (hvg : v ≠ g) (hug : u ≠ g)
    (hvs1 : G.Adj v s1) (hn2 : ¬ G.Adj v s2) (hnz : ¬ G.Adj v z) (hng : ¬ G.Adj v g) :
    G.Adj v u := by
  classical
  have hvz : v ≠ z := fun h => hzF (h ▸ hv)
  have hdeg : 4 ≤ (G.neighborFinset v).card := by
    rw [G.card_neighborFinset_eq_degree]; exact hrest v hvz
  have hsub : G.neighborFinset v ⊆ ((F.erase v).erase g) ∪ ({s1} : Finset V) := fun w hw => by
    have hadj := (G.mem_neighborFinset v w).mp hw
    have hc := hclosed v hv w hadj
    rcases hc with hF' | hS | hz
    · have hwg : w ≠ g := fun h => hng (h ▸ hadj)
      exact mem_union_left _ (mem_erase.mpr ⟨hwg, mem_erase.mpr ⟨hadj.ne.symm, hF'⟩⟩)
    · rw [hS_eq] at hS
      rcases Finset.mem_insert.mp hS with h1 | h2
      · have h1' : w = s1 := h1
        exact mem_union_right _ (by simp [h1'])
      · have h2' : w = s2 := Finset.mem_singleton.mp h2
        exact False.elim (hn2 (h2' ▸ hadj))
    · exact False.elim (hnz (hz ▸ hadj))
  have hg_er : g ∈ F.erase v := mem_erase.mpr ⟨hvg.symm, hg⟩
  have hrhs : ((F.erase v).erase g ∪ ({s1} : Finset V)).card ≤ 4 := by
    have c1 := card_union_le ((F.erase v).erase g) ({s1} : Finset V)
    rw [card_singleton, card_erase_of_mem hg_er, card_erase_of_mem hv] at c1
    omega
  have hle := card_le_card hsub
  have heq : G.neighborFinset v = ((F.erase v).erase g) ∪ ({s1} : Finset V) := by
    apply Finset.eq_of_subset_of_card_le hsub
    omega
  have hu_in : u ∈ (F.erase v).erase g := mem_erase.mpr ⟨hug, mem_erase.mpr ⟨hvu.symm, hu⟩⟩
  exact (G.mem_neighborFinset v u).mp (heq.symm ▸ (mem_union_left _ hu_in))

/-- Size-5 connector (s₁-anchored): `u ~ z`, `u ~̸ s₁,s₂`, `u ~̸ g`, `g ~ s₁`, `g ~̸ z` ⇒ there
is a neighbor `x` of `u` in the fiber with `x ~ s₁ ∨ x ~ g`. If no such `x` existed, all of
`F \ {u,g}` (which `u` completely dominates) would miss `g`, so `g` would have no internal
neighbor and `deg g ≤ 2 < 4`. -/
lemma delZ_s4_size5_connector_s1 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (s1 s2 : V) (S : Finset V) (hS_eq : S = ({s1, s2} : Finset V))
    (F : Finset V) (hF5 : F.card = 5) (hzF : z ∉ F)
    (hclosed : ∀ v ∈ F, ∀ w, G.Adj v w → w ∈ F ∨ w ∈ S ∨ w = z)
    (u g : V) (hu : u ∈ F) (hg : g ∈ F) (hug : ¬ G.Adj u g)
    (huz : G.Adj u z) (hu1 : ¬ G.Adj u s1) (hu2 : ¬ G.Adj u s2)
    (hg1 : G.Adj g s1) (hgz : ¬ G.Adj g z) :
    ∃ x, x ∈ F ∧ G.Adj u x ∧ (G.Adj x s1 ∨ G.Adj x g) := by
  classical
  have huz_ne : u ≠ z := huz.ne
  have hg_ne : g ≠ z := fun h => hzF (h ▸ hg)
  have hu_ne_g : u ≠ g := fun h => hu1 (h ▸ hg1)
  by_contra hno; push_neg at hno
  have hu_internal : 3 ≤ (G.neighborFinset u ∩ F).card := by
    have hsub : G.neighborFinset u ⊆ (G.neighborFinset u ∩ F) ∪ ({z} : Finset V) := fun w hw => by
      have hadj := (G.mem_neighborFinset u w).mp hw
      have hc := hclosed u hu w hadj
      rcases hc with hF' | hS | hz
      · exact mem_union_left _ (mem_inter.mpr ⟨hw, hF'⟩)
      · rw [hS_eq] at hS
        rcases Finset.mem_insert.mp hS with h1 | h2
        · exact False.elim (hu1 (h1 ▸ hadj))
        · have h2' : w = s2 := Finset.mem_singleton.mp h2
          exact False.elim (hu2 (h2' ▸ hadj))
      · exact hz ▸ mem_union_right _ (by simp [hz])
    have hdeg : 4 ≤ (G.neighborFinset u).card := by
      rw [G.card_neighborFinset_eq_degree]; exact hrest u huz_ne
    have := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_singleton] at this
    omega
  have hg_notin : g ∉ G.neighborFinset u ∩ F := fun h => hug ((G.mem_neighborFinset u g).mp (mem_inter.mp h).1)
  have hsub3 : G.neighborFinset u ∩ F ⊆ (F.erase u).erase g := fun w hw =>
    mem_erase.mpr ⟨(fun h => hg_notin (h ▸ hw)), mem_erase.mpr ⟨((G.mem_neighborFinset u w).mp (mem_inter.mp hw).1).ne.symm, (mem_inter.mp hw).2⟩⟩
  have hg_er : g ∈ F.erase u := mem_erase.mpr ⟨hu_ne_g.symm, hg⟩
  have hcard3 : ((F.erase u).erase g).card = 3 := by
    rw [card_erase_of_mem hg_er, card_erase_of_mem hu, hF5]
  have hNcard : (G.neighborFinset u ∩ F).card = 3 := by
    have hle := card_le_card hsub3
    rw [hcard3] at hle
    omega
  have heq : G.neighborFinset u ∩ F = (F.erase u).erase g := by
    apply Finset.eq_of_subset_of_card_le hsub3
    omega
  have hall_miss_g : ∀ x ∈ F, x ≠ u → x ≠ g → ¬ G.Adj x g := fun x hx hxu hxg => by
    have hux : G.Adj u x := by
      have hx_in : x ∈ (F.erase u).erase g := mem_erase.mpr ⟨hxg, mem_erase.mpr ⟨hxu, hx⟩⟩
      have hxmem : x ∈ G.neighborFinset u ∩ F := heq.symm ▸ hx_in
      exact (G.mem_neighborFinset u x).mp (mem_inter.mp hxmem).1
    exact (hno x hx hux).2
  have hg_no_internal : ∀ y ∈ F, y ≠ g → ¬ G.Adj g y := fun y hy hyg_ne => by
    by_cases hyu : y = u
    · subst y; exact fun h => hug h.symm
    · exact fun h => hall_miss_g y hy hyu hyg_ne h.symm
  have hsub_g : G.neighborFinset g ⊆ ({s1, s2} : Finset V) := fun w hw => by
    have hadj := (G.mem_neighborFinset g w).mp hw
    have hc := hclosed g hg w hadj
    rcases hc with hF' | hS | hz
    · have hwg : w ≠ g := hadj.ne.symm
      exact False.elim ((hg_no_internal w hF' hwg) hadj)
    · rw [hS_eq] at hS; exact hS
    · exact False.elim (hgz (hz ▸ hadj))
  have hdeg_g : 4 ≤ (G.neighborFinset g).card := by
    rw [G.card_neighborFinset_eq_degree]; exact hrest g hg_ne
  have hle := card_le_card hsub_g
  have h2 : ({s1, s2} : Finset V).card ≤ 2 := by
    have c1 := card_insert_le s1 ({s2} : Finset V)
    rw [card_singleton] at c1; omega
  omega

/-- Size-5 connector (s₂-anchored): symmetric of `delZ_s4_size5_connector_s1`. -/
lemma delZ_s4_size5_connector_s2 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (s1 s2 : V) (S : Finset V) (hS_eq : S = ({s1, s2} : Finset V))
    (F : Finset V) (hF5 : F.card = 5) (hzF : z ∉ F)
    (hclosed : ∀ v ∈ F, ∀ w, G.Adj v w → w ∈ F ∨ w ∈ S ∨ w = z)
    (u g : V) (hu : u ∈ F) (hg : g ∈ F) (hug : ¬ G.Adj u g)
    (huz : G.Adj u z) (hu1 : ¬ G.Adj u s1) (hu2 : ¬ G.Adj u s2)
    (hg2 : G.Adj g s2) (hgz : ¬ G.Adj g z) :
    ∃ x, x ∈ F ∧ G.Adj u x ∧ (G.Adj x s2 ∨ G.Adj x g) := by
  classical
  have huz_ne : u ≠ z := huz.ne
  have hg_ne : g ≠ z := fun h => hzF (h ▸ hg)
  have hu_ne_g : u ≠ g := fun h => hu2 (h ▸ hg2)
  by_contra hno; push_neg at hno
  have hu_internal : 3 ≤ (G.neighborFinset u ∩ F).card := by
    have hsub : G.neighborFinset u ⊆ (G.neighborFinset u ∩ F) ∪ ({z} : Finset V) := fun w hw => by
      have hadj := (G.mem_neighborFinset u w).mp hw
      have hc := hclosed u hu w hadj
      rcases hc with hF' | hS | hz
      · exact mem_union_left _ (mem_inter.mpr ⟨hw, hF'⟩)
      · rw [hS_eq] at hS
        rcases Finset.mem_insert.mp hS with h1 | h2
        · exact False.elim (hu1 (h1 ▸ hadj))
        · have h2' : w = s2 := Finset.mem_singleton.mp h2
          exact False.elim (hu2 (h2' ▸ hadj))
      · exact hz ▸ mem_union_right _ (by simp [hz])
    have hdeg : 4 ≤ (G.neighborFinset u).card := by
      rw [G.card_neighborFinset_eq_degree]; exact hrest u huz_ne
    have := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_singleton] at this
    omega
  have hg_notin : g ∉ G.neighborFinset u ∩ F := fun h => hug ((G.mem_neighborFinset u g).mp (mem_inter.mp h).1)
  have hsub3 : G.neighborFinset u ∩ F ⊆ (F.erase u).erase g := fun w hw =>
    mem_erase.mpr ⟨(fun h => hg_notin (h ▸ hw)), mem_erase.mpr ⟨((G.mem_neighborFinset u w).mp (mem_inter.mp hw).1).ne.symm, (mem_inter.mp hw).2⟩⟩
  have hg_er : g ∈ F.erase u := mem_erase.mpr ⟨hu_ne_g.symm, hg⟩
  have hcard3 : ((F.erase u).erase g).card = 3 := by
    rw [card_erase_of_mem hg_er, card_erase_of_mem hu, hF5]
  have hNcard : (G.neighborFinset u ∩ F).card = 3 := by
    have hle := card_le_card hsub3
    rw [hcard3] at hle
    omega
  have heq : G.neighborFinset u ∩ F = (F.erase u).erase g := by
    apply Finset.eq_of_subset_of_card_le hsub3
    omega
  have hall_miss_g : ∀ x ∈ F, x ≠ u → x ≠ g → ¬ G.Adj x g := fun x hx hxu hxg => by
    have hux : G.Adj u x := by
      have hx_in : x ∈ (F.erase u).erase g := mem_erase.mpr ⟨hxg, mem_erase.mpr ⟨hxu, hx⟩⟩
      have hxmem : x ∈ G.neighborFinset u ∩ F := heq.symm ▸ hx_in
      exact (G.mem_neighborFinset u x).mp (mem_inter.mp hxmem).1
    exact (hno x hx hux).2
  have hg_no_internal : ∀ y ∈ F, y ≠ g → ¬ G.Adj g y := fun y hy hyg_ne => by
    by_cases hyu : y = u
    · subst y; exact fun h => hug h.symm
    · exact fun h => hall_miss_g y hy hyu hyg_ne h.symm
  have hsub_g : G.neighborFinset g ⊆ ({s1, s2} : Finset V) := fun w hw => by
    have hadj := (G.mem_neighborFinset g w).mp hw
    have hc := hclosed g hg w hadj
    rcases hc with hF' | hS | hz
    · have hwg : w ≠ g := hadj.ne.symm
      exact False.elim ((hg_no_internal w hF' hwg) hadj)
    · rw [hS_eq] at hS; exact hS
    · exact False.elim (hgz (hz ▸ hadj))
  have hdeg_g : 4 ≤ (G.neighborFinset g).card := by
    rw [G.card_neighborFinset_eq_degree]; exact hrest g hg_ne
  have hle := card_le_card hsub_g
  have h2 : ({s1, s2} : Finset V).card ≤ 2 := by
    have c1 := card_insert_le s1 ({s2} : Finset V)
    rw [card_singleton] at c1; omega
  omega

end WOWII190
