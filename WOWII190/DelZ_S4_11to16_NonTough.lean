import WOWII190.DelZ_SmallDelta_S7

/-!
# `DelZ_S4_11to16_NonTough.lean` — Non-1-tough `G - z` closure for `s = 4`, `11 ≤ n ≤ 16`

**Status: PARTIAL (compiling, 0 `sorry`, 0 custom axioms).** This module contains the
complete *reduction infrastructure* for the non-1-tough `δ(G) < 4` regime of WOWII #190:

1. Green small graph helpers (path/cycle splicing, list-Hamiltonian-paths, pair-CDS).
2. `cutFiberDelZ` family — the universal fiber decomposition of `G - z` from a surjective
   cut function `f : {w // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)` constant on `G`-edges:
   pairwise-disjoint nonempty fibers, the `4 - |S|` lower bound on fiber sizes, and the
   closed-neighborhood property of every fiber.
3. `delZ_nonOneTough_s4_11to16_extract` — extracts `(S, f)` from
   `¬ IsOneTough (G.induce {v : V | v ≠ z})` and proves the key dispatch bounds
   `S.card + 1 ≤ Fintype.card V - 1 - S.card` and `S.card ≤ 7`.
4. `delZ_s4_k1_setup` — `k = 1` setup: two fibers `C0, C1` with `|C_i| ≥ 3`,
   `|C0| + |C1| = 6 + Δ`, no cross edges, and internal minimum degree `≥ 2`.
5. `delZ_s4_cds_contra` — a CDS `D` with `D.card ≤ Fintype.card V - 8` contradicts `Ls G < 8`.
6. `delZ_s4_k2_n11_contra` — `k = 2`, `n = 11` engine: the unique feasible fiber multiset
   `(2,3,3)` yields the 3-vertex CDS `{a, s₁, s₂}` (a size-2 fiber is *full*; two size-2
   fibers would force `deg z ≥ 4`), contradicting `Ls G < 8`.
7. `delZ_s4_k2_n12_contra` — `k = 2`, `n = 12` engine: `(2,3,4)` via the 4-vertex CDS
   `{a, z, s₁, s₂}`; `(3,3,3)` via the `s₁ ~ s₂` / double-vertex / `deg z ≥ 9` contradiction.

**What remains** (the traceability / CDS *engines* for the other `S.card ∈ {1..7}` cells)
is documented at the bottom. The engines require the same kind of small-graph
connected-domination machinery used in `DelZ_SmallDelta_S6_NonTough.lean` /
`DelZ_S6_17to20_NonTough.lean`, specialised to `δ ≥ 3` fibers.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Green small helpers (copied from `TheoremC_S4_SmallDelta`, 0 sorry) -/

private lemma isTraceable_of_list_s4 (G : SimpleGraph V) (L : List V)
    (hlen : L.length = Fintype.card V) (hpos : 0 < L.length)
    (hnodup : L.Nodup) (hchain : L.IsChain G.Adj) : IsTraceable G := by
  let P : PathVec G (L.length - 1) := {
    f := fun i => L[i.1]'(by omega)
    inj := fun i j hij => Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hij)
    adj := fun t => List.isChain_iff_getElem.mp hchain t.1 (by omega)
  }
  exact ⟨P.f 0, P.f (Fin.last (L.length - 1)),
    PathVec.toWalkAux (L.length - 1) P.f P.adj,
    P.isHamiltonian_of_card_eq (by omega)⟩

private lemma ls_ge_card_sub_two_of_pair_cds_s4 (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b : V) (hab : G.Adj a b)
    (hdom : ∀ v : V, v = a ∨ v = b ∨ G.Adj a v ∨ G.Adj b v) :
    ((Fintype.card V - 2 : ℕ) : ℝ) ≤ Ls G := by
  let D : Finset V := {a, b}
  have hD_card : D.card ≤ 2 := by
    have := card_insert_le a ({b} : Finset V); rw [card_singleton] at this; exact this
  have hD_conn : IsConnectedSet G D := by
    refine ⟨⟨a, by simp [D]⟩, fun u hu v hv => ?_⟩
    simp only [D, mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact ⟨SimpleGraph.Walk.nil, by simp [D]⟩
    · exact ⟨SimpleGraph.Walk.cons hab .nil, by simp [D]⟩
    · exact ⟨SimpleGraph.Walk.cons hab.symm .nil, by simp [D]⟩
    · exact ⟨SimpleGraph.Walk.nil, by simp [D]⟩
  have hD_dom : IsDomSet G D := fun v => by
    rcases hdom v with rfl | rfl | hav | hbv
    · exact ⟨v, by simp [D], mem_insert_self v _⟩
    · exact ⟨v, by simp [D], mem_insert_self v _⟩
    · exact ⟨a, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v a).mpr hav.symm)⟩
    · exact ⟨b, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v b).mpr hbv.symm)⟩
  have hls := ls_ge_of_cds G D hD_conn hD_dom
  have hle : ((Fintype.card V - 2 : ℕ) : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
    exact_mod_cast (show Fintype.card V - 2 ≤ Fintype.card V - D.card by omega)
  exact hle.trans hls

omit [Fintype V] [DecidableEq V] in
private lemma walk_end_mem_of_closed_s4 (G : SimpleGraph V) (A : Finset V) :
    ∀ {x y : V} (_ : G.Walk x y), x ∈ A → (∀ a ∈ A, ∀ b, G.Adj a b → b ∈ A) → y ∈ A := by
  intro x y p
  induction p with
  | nil => intro hx _; exact hx
  | cons hxy _ ih => intro hx hclosed; exact ih (hclosed _ hx _ hxy) hclosed

omit [Fintype V] [DecidableEq V] in
private lemma exists_edge_leaving_finset_s4 (G : SimpleGraph V) (hConn : G.Connected) (A : Finset V)
    {x y : V} (hx : x ∈ A) (hy : y ∉ A) :
    ∃ a ∈ A, ∃ b, b ∉ A ∧ G.Adj a b := by
  by_contra h; push Not at h
  obtain ⟨p⟩ := hConn x y
  exact hy (walk_end_mem_of_closed_s4 G A p hx fun a ha b hab => by
    by_contra hb; exact h a ha b hb hab)

private lemma exists_step_change_fin_s4 {m : ℕ} (hm : 1 ≤ m) (p : Fin m → Prop)
    (hpos : ∃ j : Fin m, p j) (hneg : ∃ k : Fin m, ¬ p k) :
    ∃ i : Fin m, ¬ p i ∧ p ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
  by_contra hno; push Not at hno
  obtain ⟨j, hpj⟩ := hpos
  obtain ⟨k, hnk⟩ := hneg
  have hall : ∀ t : ℕ, ¬ p ⟨(k.1 + t) % m, Nat.mod_lt _ (by omega)⟩ := by
    intro t
    induction t with
    | zero =>
      have heq : (⟨(k.1 + 0) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = k :=
        Fin.ext (by simp [Nat.mod_eq_of_lt k.2])
      rw [heq]; exact hnk
    | succ t ih =>
      have hstep := hno ⟨(k.1 + t) % m, Nat.mod_lt _ (by omega)⟩ ih
      have heq : (⟨((k.1 + t) % m + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
          ⟨(k.1 + (t + 1)) % m, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp
        rw [Nat.mod_add_mod, Nat.add_assoc]
      rwa [heq] at hstep
  have h1 := hall (j.1 + m - k.1)
  have heq : (⟨(k.1 + (j.1 + m - k.1)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = j := by
    apply Fin.ext; dsimp
    have hlt := k.2; have hltj := j.2
    have : k.1 + (j.1 + m - k.1) = j.1 + m := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hltj]
  rw [heq] at h1
  exact h1 hpj

private lemma exists_hamCycle_in_finset_s4 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hC3 : 3 ≤ C.card)
    (hore : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → ¬ G.Adj u v →
      C.card ≤ (G.neighborFinset u ∩ C).card + (G.neighborFinset v ∩ C).card) :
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
    exact hore u.1 u.2 v.1 v.2 (fun h => huv (Subtype.ext h)) hna)
  exact ⟨hcard ▸ Q⟩

/-!
`k1_splice_cycles`: given Hamiltonian cycles on the two fibers `C0`, `C1`, an edge
`u - H0[r0]`, an edge `u - H1[r1]` and an edge `z - H1[r1+1]`, splice a Hamiltonian path
`z`-free path through `C0`, `u`, `C1` and close at `z`. (Copied verbatim, 0 sorry.)
-/
private lemma k1_splice_cycles_s4 (G : SimpleGraph V) (z u : V) (hzu : z ≠ u)
    (C0 C1 : Finset V) (hdisj : Disjoint C0 C1)
    (hz0 : z ∉ C0) (hz1 : z ∉ C1) (hu0 : u ∉ C0) (hu1 : u ∉ C1)
    (hcard : C0.card + C1.card + 2 = Fintype.card V)
    (H0 : CycleVec (G.induce (C0 : Set V)) C0.card)
    (H1 : CycleVec (G.induce (C1 : Set V)) C1.card)
    (r0 : Fin C0.card) (hu_r0 : G.Adj u (H0.f r0).1)
    (r1 : Fin C1.card) (hu_r1 : G.Adj u (H1.f r1).1)
    (hz_r1 : G.Adj z (H1.f ⟨(r1.1 + 1) % C1.card, Nat.mod_lt _ (by have := H1.hm; omega)⟩).1) :
    IsTraceable G := by
  let m0 := C0.card
  let m1 := C1.card
  have hm0 : 3 ≤ m0 := H0.hm
  have hm1 : 3 ≤ m1 := H1.hm
  let k := m0 + m1 + 1
  let g : Fin (k + 1) → V := fun t =>
    if h1 : t.1 < m0 then
      (H0.f ⟨(r0.1 + 1 + t.1) % m0, Nat.mod_lt _ (by omega)⟩).1
    else if h2 : t.1 = m0 then u
    else if h3 : t.1 ≤ m0 + m1 then
      (H1.f ⟨(r1.1 + m1 - (t.1 - (m0 + 1))) % m1, Nat.mod_lt _ (by omega)⟩).1
    else z
  have hmod_fwd : ∀ a b : ℕ, a < m0 → b < m0 →
      (r0.1 + 1 + a) % m0 = (r0.1 + 1 + b) % m0 → a = b := by
    intro a b ha hb hmod
    have hr := r0.2
    by_cases h1 : r0.1 + 1 + a < m0 <;> by_cases h2 : r0.1 + 1 + b < m0
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod; omega
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
  have hmod_bwd : ∀ a b : ℕ, a < m1 → b < m1 →
      (r1.1 + m1 - a) % m1 = (r1.1 + m1 - b) % m1 → a = b := by
    intro a b ha hb hmod
    have hr := r1.2
    by_cases h1 : r1.1 + m1 - a < m1 <;> by_cases h2 : r1.1 + m1 - b < m1
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod; omega
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
  have hginj : Function.Injective g := by
    intro a b hab
    dsimp only [g] at hab
    split_ifs at hab with ha1 hb1 hb2 hb3 ha2 hb1 hb2 hb3 ha3 hb1 hb2 hb3 hb1 hb2 hb3
    · have := congrArg Fin.val (H0.inj (Subtype.ext hab)); dsimp at this
      exact Fin.ext (hmod_fwd a.1 b.1 ha1 hb1 this)
    · exact absurd (hab ▸ (H0.f _).2) hu0
    · exact absurd (hab ▸ (H0.f _).2) (Finset.disjoint_right.mp hdisj (H1.f _).2)
    · exact absurd (hab ▸ (H0.f _).2) hz0
    · exact absurd (hab.symm ▸ (H0.f _).2) hu0
    · exact Fin.ext (by omega)
    · exact absurd (hab.symm ▸ (H1.f _).2) hu1
    · exact absurd hab.symm hzu
    · exact absurd (hab.symm ▸ (H0.f _).2) (Finset.disjoint_right.mp hdisj (H1.f _).2)
    · exact absurd (hab ▸ (H1.f _).2) hu1
    · have := congrArg Fin.val (H1.inj (Subtype.ext hab)); dsimp at this
      have hsub := hmod_bwd (a.1 - (m0 + 1)) (b.1 - (m0 + 1)) (by omega) (by omega) this
      exact Fin.ext (by omega)
    · exact absurd (hab ▸ (H1.f _).2) hz1
    · exact absurd (hab.symm ▸ (H0.f _).2) hz0
    · exact absurd hab hzu
    · exact absurd (hab.symm ▸ (H1.f _).2) hz1
    · exact Fin.ext (by omega)
  have hgadj : ∀ t : Fin k, G.Adj (g t.castSucc) (g t.succ) := by
    intro t
    dsimp only [g]
    simp only [Fin.val_castSucc, Fin.val_succ]
    by_cases ht1 : t.1 + 1 < m0
    · rw [dif_pos (by omega : t.1 < m0), dif_pos ht1]
      have hstep : G.Adj (H0.f ⟨(r0.1 + 1 + t.1) % m0, Nat.mod_lt _ (by omega)⟩).1
          (H0.f ⟨(((r0.1 + 1 + t.1) % m0) + 1) % m0, Nat.mod_lt _ (by omega)⟩).1 :=
        H0.adj ⟨(r0.1 + 1 + t.1) % m0, Nat.mod_lt _ (by omega)⟩
      convert hstep using 2
      congr 1; apply Fin.ext; dsimp
      rw [Nat.mod_add_mod]; exact congrArg (· % m0) (by omega)
    · by_cases ht2 : t.1 + 1 = m0
      · rw [dif_pos (by omega : t.1 < m0), dif_neg (by omega : ¬ t.1 + 1 < m0), dif_pos ht2]
        have hr0eq : (⟨(r0.1 + 1 + t.1) % m0, Nat.mod_lt _ (by omega)⟩ : Fin m0) = r0 := by
          apply Fin.ext; dsimp
          have : r0.1 + 1 + t.1 = r0.1 + m0 := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt r0.2]
        rw [hr0eq]; exact hu_r0.symm
      · by_cases ht3 : t.1 = m0
        · rw [dif_neg (by omega : ¬ t.1 < m0), dif_pos ht3,
              dif_neg (by omega : ¬ t.1 + 1 < m0), dif_neg (by omega : ¬ t.1 + 1 = m0),
              dif_pos (by omega : t.1 + 1 ≤ m0 + m1)]
          have hr1eq : (⟨(r1.1 + m1 - (t.1 + 1 - (m0 + 1))) % m1, Nat.mod_lt _ (by omega)⟩ : Fin m1) = r1 := by
            apply Fin.ext; dsimp
            have : r1.1 + m1 - (t.1 + 1 - (m0 + 1)) = r1.1 + m1 := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt r1.2]
          rw [hr1eq]; exact hu_r1
        · by_cases ht4 : t.1 < m0 + m1
          · rw [dif_neg (by omega : ¬ t.1 < m0), dif_neg ht3, dif_pos (by omega : t.1 ≤ m0 + m1),
                dif_neg (by omega : ¬ t.1 + 1 < m0), dif_neg (by omega : ¬ t.1 + 1 = m0),
                dif_pos (by omega : t.1 + 1 ≤ m0 + m1)]
            let idx : Fin m1 := ⟨(r1.1 + m1 - (t.1 + 1 - (m0 + 1))) % m1, Nat.mod_lt _ (by omega)⟩
            have hstep : G.Adj (H1.f ⟨(idx.1 + 1) % m1, Nat.mod_lt _ (by omega)⟩).1 (H1.f idx).1 :=
              (H1.adj idx).symm
            convert hstep using 2
            congr 1; apply Fin.ext; dsimp [idx]
            rw [Nat.mod_add_mod]; congr 1; omega
          · have hteq : t.1 = m0 + m1 := by omega
            rw [dif_neg (by omega : ¬ t.1 < m0), dif_neg (by omega : ¬ t.1 = m0),
                dif_pos (by omega : t.1 ≤ m0 + m1),
                dif_neg (by omega : ¬ t.1 + 1 < m0), dif_neg (by omega : ¬ t.1 + 1 = m0),
                dif_neg (by omega : ¬ t.1 + 1 ≤ m0 + m1)]
            have hr1eq : (⟨(r1.1 + m1 - (t.1 - (m0 + 1))) % m1, Nat.mod_lt _ (by omega)⟩ : Fin m1) =
                ⟨(r1.1 + 1) % m1, Nat.mod_lt _ (by omega)⟩ := by
              apply Fin.ext; dsimp; congr 1; omega
            rw [hr1eq]; exact hz_r1.symm
  let P : PathVec G k := ⟨g, hginj, hgadj⟩
  exact ⟨P.f 0, P.f (Fin.last k), PathVec.toWalkAux k P.f P.adj,
    P.isHamiltonian_of_card_eq (by omega)⟩

/-! ### Universal fiber decomposition of `G - z` -/

/-- The fiber of a cut function `f`, i.e. the vertices `w ≠ z, w ∉ S` with `f ⟨w, h⟩ = i`. -/
private def cutFiberDelZ (z : V) (S : Finset V) {k : ℕ}
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k) (i : Fin k) : Finset V :=
  Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = i)

/-- Fibers are pairwise disjoint. -/
private lemma cutFiberDelZ_disjoint (z : V) (S : Finset V) {k : ℕ}
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k) :
    Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) (cutFiberDelZ z S f) := by
  intro i _ j _ hij
  change Disjoint (cutFiberDelZ z S f i) (cutFiberDelZ z S f j)
  rw [Finset.disjoint_left]
  intro w hwi hwj
  simp only [cutFiberDelZ, mem_filter] at hwi hwj
  obtain ⟨_, hfi⟩ := hwi.2; obtain ⟨_, hfj⟩ := hwj.2
  exact hij (hfi.symm.trans hfj)

/-- Every fiber is nonempty (surjectivity). -/
private lemma cutFiberDelZ_nonempty (z : V) (S : Finset V) {k : ℕ}
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k) (hf : Function.Surjective f) (i : Fin k) :
    (cutFiberDelZ z S f i).Nonempty := by
  obtain ⟨w, hw⟩ := hf i
  exact ⟨w.1, mem_filter.mpr ⟨mem_univ w.1, w.2, hw⟩⟩

/-- `z` is not in any fiber. -/
private lemma cutFiberDelZ_not_mem_z (z : V) (S : Finset V) {k : ℕ}
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k) (i : Fin k) : z ∉ cutFiberDelZ z S f i := by
  intro h
  simp only [cutFiberDelZ, mem_filter] at h
  exact h.2.choose.1 rfl

/-- Every fiber is disjoint from `S`. -/
private lemma cutFiberDelZ_disjoint_S (z : V) (S : Finset V) {k : ℕ}
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k) (i : Fin k) :
    Disjoint (cutFiberDelZ z S f i) S := by
  rw [Finset.disjoint_left]
  intro w hwi hwS
  simp only [cutFiberDelZ, mem_filter] at hwi
  exact hwi.2.choose.2 hwS

/-- Fibers are closed: a neighbor of a fiber vertex lies in the same fiber, in `S`, or is `z`. -/
private lemma cutFiberDelZ_closed (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) (S : Finset V) {k : ℕ}
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (i : Fin k) : ∀ v ∈ cutFiberDelZ z S f i, ∀ w, G.Adj v w → w ∈ cutFiberDelZ z S f i ∨ w ∈ S ∨ w = z := by
  intro v hv w hadj
  simp only [cutFiberDelZ, mem_filter] at hv
  obtain ⟨hv', hfv⟩ := hv.2
  by_cases hwz : w = z
  · exact Or.inr (Or.inr hwz)
  · by_cases hwS : w ∈ S
    · exact Or.inr (Or.inl hwS)
    · exact Or.inl (mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩,
        (hno ⟨v, hv'⟩ ⟨w, hwz, hwS⟩ hadj).symm.trans hfv⟩)

/-- The fibers together with `insert z S` cover all of `V`. -/
private lemma cutFiberDelZ_union (z : V) (S : Finset V) {k : ℕ}
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k) (hzS : z ∉ S) :
    (Finset.univ.biUnion (cutFiberDelZ z S f)) ∪ insert z S = Finset.univ := by
  ext w; simp only [mem_union, mem_biUnion, mem_univ, true_and, mem_insert, iff_true]
  by_cases hwz : w = z
  · exact Or.inr (Or.inl hwz)
  · by_cases hwS : w ∈ S
    · exact Or.inr (Or.inr hwS)
    · exact Or.inl ⟨f ⟨w, hwz, hwS⟩, mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩, rfl⟩⟩

/-- `(⋃ fibers)` is disjoint from `insert z S`. -/
private lemma cutFiberDelZ_disjoint_zS (z : V) (S : Finset V) {k : ℕ}
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k) (hzS : z ∉ S) :
    Disjoint (Finset.univ.biUnion (cutFiberDelZ z S f)) (insert z S) := by
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  simp only [mem_biUnion, mem_univ, true_and, cutFiberDelZ, mem_filter] at hw1
  obtain ⟨_, ⟨hwz, hwS⟩, _⟩ := hw1
  rcases mem_insert.mp hw2 with hweq | hwS'
  · exact hwz hweq
  · exact hwS hwS'

/-- The total number of fiber vertices is `Fintype.card V - 1 - S.card`. -/
private lemma cutFiberDelZ_sum_card (z : V) (S : Finset V) {k : ℕ}
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k) (hzS : z ∉ S) :
    ∑ i : Fin k, (cutFiberDelZ z S f i).card = Fintype.card V - 1 - S.card := by
  have hunion : (Finset.univ.biUnion (cutFiberDelZ z S f)) ∪ insert z S = Finset.univ :=
    cutFiberDelZ_union z S f hzS
  have hdisj := cutFiberDelZ_disjoint z S f
  have hdisj_zS := cutFiberDelZ_disjoint_zS z S f hzS
  have h := congrArg Finset.card hunion
  rw [card_union_of_disjoint hdisj_zS, card_biUnion hdisj, card_insert_of_notMem hzS, card_univ] at h
  omega

/-! ### Fiber lower bound for `s = 4` -/

/-- Each fiber has at least `4 - S.card` vertices. (For `S.card ≥ 4` this is just nonempty.) -/
private lemma cutFiberDelZ_lb_s4 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (S : Finset V) {k : ℕ}
    (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hzS : z ∉ S)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (k + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hSk : S.card = k) (i : Fin (k + 1)) :
    4 - k ≤ (cutFiberDelZ z S f i).card := by
  obtain ⟨w, hw⟩ := hf i
  have hwi : w.1 ∈ cutFiberDelZ z S f i := mem_filter.mpr ⟨mem_univ w.1, w.2, hw⟩
  have hwz := w.2.1
  have hsub : G.neighborFinset w.1 ⊆ (cutFiberDelZ z S f i).erase w.1 ∪ insert z S := fun x hx => by
    have hadj := (G.mem_neighborFinset w.1 x).mp hx
    by_cases hxz : x = z
    · exact mem_union_right _ (hxz ▸ mem_insert_self _ _)
    · by_cases hxS : x ∈ S
      · exact mem_union_right _ (mem_insert_of_mem hxS)
      · exact mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm,
          mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨w.1, hwz, w.2.2⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hw⟩⟩)
  have hfib_pos : 1 ≤ (cutFiberDelZ z S f i).card := Finset.card_pos.mpr ⟨w.1, hwi⟩
  have h1 := (card_le_card hsub).trans (card_union_le ((cutFiberDelZ z S f i).erase w.1) (insert z S))
  rw [card_erase_of_mem hwi, card_insert_of_notMem hzS, hSk] at h1
  have hdeg := hrest w.1 hwz
  rw [← G.card_neighborFinset_eq_degree] at hdeg
  omega

/-! ### Extraction from `¬ IsOneTough (G - z)` -/

/-- Extract `(S, f)` from `¬ IsOneTough (G.induce {v : V | v ≠ z})` and prove the dispatch bounds. -/
theorem delZ_nonOneTough_s4_11to16_extract [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hn11 : 11 ≤ Fintype.card V) (hn16 : Fintype.card V ≤ 16)
    (hnotTough : ¬ IsOneTough (G.induce {v : V | v ≠ z})) :
    ∃ (S : Finset V) (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)),
      z ∉ S ∧ S.Nonempty ∧ Function.Surjective f ∧
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) ∧
      S.card + 1 ≤ Fintype.card V - 1 - S.card ∧ S.card ≤ 7 := by
  classical
  unfold IsOneTough at hnotTough; push Not at hnotTough
  obtain ⟨S', hS'_ne, f', hf', hno'⟩ := hnotTough
  let S : Finset V := S'.map ⟨Subtype.val, Subtype.val_injective⟩
  have hzS : z ∉ S := fun h => by
    obtain ⟨⟨x, hx⟩, _, hxeq⟩ := mem_map.mp h; exact hx hxeq
  have hScard_eq : S.card = S'.card := card_map _
  have hS_ne : S.Nonempty := ⟨hS'_ne.choose.1, mem_map.mpr ⟨hS'_ne.choose, hS'_ne.choose_spec, rfl⟩⟩
  have hmem_S : ∀ w : V, (hw : w ≠ z) → (w ∈ S ↔ (⟨w, hw⟩ : {v : V | v ≠ z}) ∈ S') := fun w hw => by
    simp only [S, mem_map, Function.Embedding.coeFn_mk, Subtype.exists]
    exact ⟨fun ⟨a, ha, hmem, heq⟩ => by subst heq; exact hmem, fun h => ⟨w, hw, h, rfl⟩⟩
  let f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1) := fun w =>
    Fin.cast (by omega : S'.card + 1 = S.card + 1)
      (f' ⟨⟨w.1, w.2.1⟩, fun hm => w.2.2 ((hmem_S w.1 w.2.1).mpr hm)⟩)
  have hf : Function.Surjective f := fun i => by
    obtain ⟨⟨⟨v, hv⟩, hvS'⟩, hfv⟩ := hf' (Fin.cast (by omega : S.card + 1 = S'.card + 1) i)
    refine ⟨⟨v, hv, fun hm => hvS' ((hmem_S v hv).mp hm)⟩, ?_⟩
    dsimp only [f]; rw [hfv]; exact Fin.ext (by simp)
  have hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v := fun u v huv => by
    have heq := hno' ⟨⟨u.1, u.2.1⟩, fun hm => u.2.2 ((hmem_S u.1 u.2.1).mpr hm)⟩
      ⟨⟨v.1, v.2.1⟩, fun hm => v.2.2 ((hmem_S v.1 v.2.1).mpr hm)⟩ huv
    dsimp only [f]; rw [heq]
  have hsurj_le : S.card + 1 ≤ Fintype.card V - 1 - S.card := by
    have hcard_dom : Fintype.card {w : V // w ≠ z ∧ w ∉ S} = Fintype.card V - 1 - S.card := by
      rw [Fintype.card_subtype]
      have heq : (Finset.univ.filter (fun w : V => w ≠ z ∧ w ∉ S)) = Finset.univ \ insert z S := by
        ext w; simp [mem_sdiff, mem_insert, not_or]
      rw [heq, Finset.card_sdiff_of_subset (subset_univ _), card_univ, card_insert_of_notMem hzS]; omega
    have hle := Fintype.card_le_of_surjective f hf
    rw [Fintype.card_fin, hcard_dom] at hle; exact hle
  have hS_ub : S.card ≤ 7 := by omega
  exact ⟨S, f, hzS, hS_ne, hf, hno, hsurj_le, hS_ub⟩

/-! ### `k = 1` setup: two fibers `C0, C1` -/

/-- `S.card = 1`: the two fibers `C0, C1` satisfy `|C_i| ≥ 3`, internal min degree `≥ 2`,
`|C0| + |C1| + 2 = Fintype.card V`, and have no cross edges. -/
theorem delZ_s4_k1_setup (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S) (hS1 : S.card = 1)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 2) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    ∃ u : V, u ≠ z ∧ S = {u} ∧
      let C0 := Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = 0)
      let C1 := Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = 1)
      z ∉ C0 ∧ z ∉ C1 ∧ u ∉ C0 ∧ u ∉ C1 ∧ Disjoint C0 C1 ∧
      (∀ v : V, v ≠ z → v ≠ u → v ∈ C0 ∨ v ∈ C1) ∧
      C0.card + C1.card + 2 = Fintype.card V ∧
      (∀ a ∈ C0, ∀ b ∈ C1, ¬ G.Adj a b) ∧
      3 ≤ C0.card ∧ 3 ≤ C1.card ∧
      (∀ v ∈ C0, 2 ≤ (G.neighborFinset v ∩ C0).card) ∧
      (∀ v ∈ C1, 2 ≤ (G.neighborFinset v ∩ C1).card) := by
  classical
  obtain ⟨u, hSu⟩ := Finset.card_eq_one.mp hS1
  have huz : u ≠ z := fun h => hzS (h ▸ (by rw [hSu]; exact mem_singleton_self u))
  let C0 : Finset V := Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = 0)
  let C1 : Finset V := Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = 1)
  have hz0 : z ∉ C0 := fun h => by obtain ⟨⟨hz, _⟩, _⟩ := (mem_filter.mp h).2; exact hz rfl
  have hz1 : z ∉ C1 := fun h => by obtain ⟨⟨hz, _⟩, _⟩ := (mem_filter.mp h).2; exact hz rfl
  have hu0 : u ∉ C0 := fun h => by
    obtain ⟨⟨_, hu⟩, _⟩ := (mem_filter.mp h).2; exact hu (by rw [hSu]; exact mem_singleton_self u)
  have hu1 : u ∉ C1 := fun h => by
    obtain ⟨⟨_, hu⟩, _⟩ := (mem_filter.mp h).2; exact hu (by rw [hSu]; exact mem_singleton_self u)
  have hdisj : Disjoint C0 C1 := Finset.disjoint_left.mpr fun w hw0 hw1 => by
    obtain ⟨h0, hf0⟩ := (mem_filter.mp hw0).2
    obtain ⟨h1, hf1⟩ := (mem_filter.mp hw1).2
    have := hf0.symm.trans hf1; simp at this
  have hpart : ∀ v : V, v ≠ z → v ≠ u → v ∈ C0 ∨ v ∈ C1 := fun v hvz hvu => by
    have hvn : v ∉ S := fun h => hvu (by rw [hSu] at h; exact mem_singleton.mp h)
    by_cases h0 : (f ⟨v, hvz, hvn⟩).1 = 0
    · exact Or.inl (mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvn⟩, Fin.ext h0⟩)
    · have h1 : (f ⟨v, hvz, hvn⟩).1 = 1 := by have := (f ⟨v, hvz, hvn⟩).2; omega
      exact Or.inr (mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvn⟩, Fin.ext h1⟩)
  have hcard : C0.card + C1.card + 2 = Fintype.card V := by
    have hdisj_zC : Disjoint ({z, u} : Finset V) (C0 ∪ C1) := Finset.disjoint_left.mpr fun v hv hvC => by
      rcases mem_insert.mp hv with hvz | hvu
      · rcases mem_union.mp hvC with hv0 | hv1
        · exact hz0 (hvz ▸ hv0)
        · exact hz1 (hvz ▸ hv1)
      · have hvu' : v = u := mem_singleton.mp hvu
        subst hvu'
        exact ((mem_union.mp hvC).elim (fun h => hu0 h) (fun h => hu1 h))
    have hunion : ({z, u} : Finset V) ∪ (C0 ∪ C1) = Finset.univ := by
      ext v; simp only [mem_union, mem_insert, mem_singleton, mem_univ, iff_true]
      by_cases hvz : v = z; exact Or.inl (Or.inl hvz)
      by_cases hvu : v = u; exact Or.inl (Or.inr hvu)
      exact Or.inr (hpart v hvz hvu)
    have h := congrArg Finset.card hunion
    rw [card_union_of_disjoint hdisj_zC, card_union_of_disjoint hdisj, card_pair huz.symm, card_univ] at h
    omega
  have hno01 : ∀ a ∈ C0, ∀ b ∈ C1, ¬ G.Adj a b := fun a ha b hb hab => by
    obtain ⟨ha', hfa⟩ := (mem_filter.mp ha).2
    obtain ⟨hb', hfb⟩ := (mem_filter.mp hb).2
    have := hfa.symm.trans ((hno ⟨a, ha'⟩ ⟨b, hb'⟩ hab).trans hfb); simp at this
  have hC0_min : ∀ v ∈ C0, 2 ≤ (G.neighborFinset v ∩ C0).card := fun v hv => by
    have hvz : v ≠ z := fun h => hz0 (h ▸ hv)
    have hdeg := hrest v hvz; rw [← G.card_neighborFinset_eq_degree] at hdeg
    have hsub : G.neighborFinset v ⊆ (G.neighborFinset v ∩ C0) ∪ {z, u} := fun w hw => by
      have hadj := (G.mem_neighborFinset v w).mp hw
      by_cases hwz : w = z
      · exact mem_union_right _ (by simp [hwz])
      · by_cases hwu : w = u
        · exact mem_union_right _ (by simp [hwu])
        · rcases hpart w hwz hwu with hw0 | hw1
          · exact mem_union_left _ (mem_inter.mpr ⟨hw, hw0⟩)
          · exact absurd hadj (hno01 v hv w hw1)
    have := (card_le_card hsub).trans (card_union_le _ _); rw [card_pair huz.symm] at this; omega
  have hC1_min : ∀ v ∈ C1, 2 ≤ (G.neighborFinset v ∩ C1).card := fun v hv => by
    have hvz : v ≠ z := fun h => hz1 (h ▸ hv)
    have hdeg := hrest v hvz; rw [← G.card_neighborFinset_eq_degree] at hdeg
    have hsub : G.neighborFinset v ⊆ (G.neighborFinset v ∩ C1) ∪ {z, u} := fun w hw => by
      have hadj := (G.mem_neighborFinset v w).mp hw
      by_cases hwz : w = z
      · exact mem_union_right _ (by simp [hwz])
      · by_cases hwu : w = u
        · exact mem_union_right _ (by simp [hwu])
        · rcases hpart w hwz hwu with hw0 | hw1
          · exact absurd hadj.symm (hno01 w hw0 v hv)
          · exact mem_union_left _ (mem_inter.mpr ⟨hw, hw1⟩)
    have := (card_le_card hsub).trans (card_union_le _ _); rw [card_pair huz.symm] at this; omega
  have hC0_ge3 : 3 ≤ C0.card := by
    obtain ⟨⟨w, hw⟩, hfw⟩ := hf 0
    have hw0 : w ∈ C0 := mem_filter.mpr ⟨mem_univ w, hw, hfw⟩
    have hsub : G.neighborFinset w ∩ C0 ⊆ C0.erase w := fun x hx =>
      mem_erase.mpr ⟨((G.mem_neighborFinset w x).mp (mem_inter.mp hx).1).ne.symm, (mem_inter.mp hx).2⟩
    have := card_le_card hsub; rw [card_erase_of_mem hw0] at this; have := hC0_min w hw0; omega
  have hC1_ge3 : 3 ≤ C1.card := by
    obtain ⟨⟨w, hw⟩, hfw⟩ := hf 1
    have hw1 : w ∈ C1 := mem_filter.mpr ⟨mem_univ w, hw, hfw⟩
    have hsub : G.neighborFinset w ∩ C1 ⊆ C1.erase w := fun x hx =>
      mem_erase.mpr ⟨((G.mem_neighborFinset w x).mp (mem_inter.mp hx).1).ne.symm, (mem_inter.mp hx).2⟩
    have := card_le_card hsub; rw [card_erase_of_mem hw1] at this; have := hC1_min w hw1; omega
  exact ⟨u, huz, hSu, hz0, hz1, hu0, hu1, hdisj, hpart, hcard, hno01, hC0_ge3, hC1_ge3, hC0_min, hC1_min⟩

/-! ### CDS contradiction -/

/-- A connected dominating set of size `≤ Fintype.card V - 8` contradicts `Ls G < 8`. -/
theorem delZ_s4_cds_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hLs : Ls G < 8) (hn11 : 11 ≤ Fintype.card V)
    (D : Finset V) (hDc : D.card ≤ Fintype.card V - 8)
    (hDconn : IsConnectedSet G D) (hDdom : IsDomSet G D) : False := by
  have hls := ls_ge_of_cds G D hDconn hDdom
  have hle : (8 : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
    exact_mod_cast (show 8 ≤ Fintype.card V - D.card by omega)
  linarith

/-! ### `k = 2` closure for `n = 11` -/

/-- For `s = 4`, `k = |S| = 2`, `n = 11`: the only feasible fiber multiset is `(2,3,3)`
(a size-2 fiber is *full*, so two size-2 fibers would force `deg z ≥ 4`, and a size-2 fiber
must exist since `3 * 2 > 8`). The full size-2 fiber `{a, b}` yields the 3-vertex CDS
`{a, s₁, s₂}`, contradicting `Ls G < 8`. -/
lemma delZ_s4_k2_n11_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8)
    (hn11 : 11 ≤ Fintype.card V) (hn11' : Fintype.card V ≤ 11)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) : False := by
  classical
  obtain ⟨s1, s2, hs12, hS_eq⟩ := Finset.card_eq_two.mp hS2
  let fib : Fin 3 → Finset V := cutFiberDelZ z S f
  have hfib_disj : ∀ i j : Fin 3, i ≠ j → Disjoint (fib i) (fib j) := fun i j hij =>
    Finset.disjoint_left.mpr fun w hwi hwj => by
      obtain ⟨h1, hf1⟩ := (mem_filter.mp hwi).2
      obtain ⟨h2, hf2⟩ := (mem_filter.mp hwj).2
      exact hij (hf1.symm.trans hf2)
  have hsum : ∑ i : Fin 3, (fib i).card = 8 := by
    have h := cutFiberDelZ_sum_card z S f hzS
    have hn : Fintype.card V = 11 := by omega
    have h8 : Fintype.card V - 1 - S.card = 8 := by omega
    simpa [fib] using h.trans h8
  have hfib_ge2 : ∀ i : Fin 3, 2 ≤ (fib i).card := fun i => by
    have hlb := cutFiberDelZ_lb_s4 G z S hrest hzS f hf hno hS2 i
    omega
  have hfib_eq2_z : ∀ i : Fin 3, (fib i).card = 2 → fib i ⊆ G.neighborFinset z := fun i h2 w hwi => by
    obtain ⟨hw, hfw⟩ := (mem_filter.mp hwi).2
    rw [G.mem_neighborFinset]
    by_contra hnz
    have hdeg := hrest w hw.1; rw [← G.card_neighborFinset_eq_degree] at hdeg
    have hsub : G.neighborFinset w ⊆ (fib i).erase w ∪ S := fun x hx => by
      have hadj := (G.mem_neighborFinset w x).mp hx
      by_cases hxz : x = z
      · exact absurd (hxz ▸ hadj).symm hnz
      · by_cases hxS : x ∈ S
        · exact mem_union_right _ hxS
        · exact mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm,
            mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨w, hw⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfw⟩⟩)
    have := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_erase_of_mem hwi] at this
    omega
  let small : Finset (Fin 3) := Finset.univ.filter fun i => (fib i).card = 2
  have hsmall_le1 : small.card ≤ 1 := by
    by_contra h
    have hsmall_ge2 : 2 ≤ small.card := by omega
    have hU_sub : small.biUnion fib ⊆ G.neighborFinset z := fun w hw => by
      obtain ⟨i, hi, hwi⟩ := mem_biUnion.mp hw
      exact hfib_eq2_z i (mem_filter.mp hi).2 hwi
    have hU_card : (small.biUnion fib).card = 2 * small.card := by
      rw [card_biUnion (fun i _ j _ hij => hfib_disj i j hij)]
      calc ∑ i ∈ small, (fib i).card = ∑ _i ∈ small, (2 : ℕ) :=
            sum_congr rfl fun i hi => (mem_filter.mp hi).2
        _ = 2 * small.card := by simp [mul_comm]
    have := card_le_card hU_sub
    rw [hU_card, G.card_neighborFinset_eq_degree] at this
    omega
  have hsmall_nonempty : small.Nonempty := by
    by_contra h
    have hempty : small = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have hall_ge3 : ∀ i : Fin 3, 3 ≤ (fib i).card := fun i => by
      have hi : i ∉ small := by rw [hempty]; exact notMem_empty i
      have hne2 : (fib i).card ≠ 2 := fun hh => hi (mem_filter.mpr ⟨mem_univ i, hh⟩)
      have := hfib_ge2 i; omega
    have hle : 9 ≤ ∑ i : Fin 3, (fib i).card := by
      have hc : (∑ _i : Fin 3, (3 : ℕ)) ≤ ∑ i : Fin 3, (fib i).card :=
        sum_le_sum (fun i _ => hall_ge3 i)
      have h9 : (∑ _i : Fin 3, (3 : ℕ)) = 9 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num
      rw [h9] at hc; exact hc
    rw [hsum] at hle
    omega
  have hsmall_card1 : small.card = 1 := by
    have hpos := Finset.card_pos.mpr hsmall_nonempty
    omega
  obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hsmall_card1
  have hi0_mem : i0 ∈ small := by rw [hi0]; exact mem_singleton_self i0
  have hfib_i0_2 : (fib i0).card = 2 := (mem_filter.mp hi0_mem).2
  obtain ⟨a, b, hab, hfib_i0_eq⟩ := Finset.card_eq_two.mp hfib_i0_2
  have ha_mem : a ∈ fib i0 := by rw [hfib_i0_eq]; exact mem_insert_self a {b}
  have ha_nz : a ≠ z := by
    obtain ⟨⟨hz', _⟩, _⟩ := (mem_filter.mp ha_mem).2
    exact hz'
  have ha_closed : ∀ w, G.Adj a w → w = b ∨ w = s1 ∨ w = s2 ∨ w = z := fun w hadj => by
    have hc := cutFiberDelZ_closed G z S f hno i0 a ha_mem w hadj
    rcases hc with hfib | hS | hz
    · have hw : w ∈ ({a, b} : Finset V) := by rw [← hfib_i0_eq]; exact hfib
      rw [mem_insert, mem_singleton] at hw
      rcases hw with hwa | hwb
      · exact False.elim (G.irrefl (hwa ▸ hadj))
      · exact Or.inl hwb
    · have hwS : w ∈ ({s1, s2} : Finset V) := by rw [hS_eq] at hS; exact hS
      rw [mem_insert, mem_singleton] at hwS
      rcases hwS with hw1 | hw2
      · exact Or.inr (Or.inl hw1)
      · exact Or.inr (Or.inr (Or.inl hw2))
    · exact Or.inr (Or.inr (Or.inr hz))
  have ha_s1 : G.Adj a s1 := by
    by_contra hna
    have hsub : G.neighborFinset a ⊆ ({b, s2, z} : Finset V) := fun w hw => by
      have hadj := (G.mem_neighborFinset a w).mp hw
      rcases ha_closed w hadj with hb | h1 | h2 | hz
      · rw [hb]; exact mem_insert_self b _
      · exact False.elim (hna (h1 ▸ hadj))
      · rw [h2]; exact mem_insert_of_mem (mem_insert_self s2 _)
      · rw [hz]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z))
    have hle := card_le_card hsub
    have h3 : ({b, s2, z} : Finset V).card ≤ 3 := by
      have c1 := card_insert_le b (insert s2 ({z} : Finset V))
      have c2 := card_insert_le s2 ({z} : Finset V)
      rw [card_singleton] at c2; omega
    have hdeg : 4 ≤ (G.neighborFinset a).card := by
      rw [G.card_neighborFinset_eq_degree]; exact hrest a ha_nz
    omega
  have ha_s2 : G.Adj a s2 := by
    by_contra hna
    have hsub : G.neighborFinset a ⊆ ({b, s1, z} : Finset V) := fun w hw => by
      have hadj := (G.mem_neighborFinset a w).mp hw
      rcases ha_closed w hadj with hb | h1 | h2 | hz
      · rw [hb]; exact mem_insert_self b _
      · rw [h1]; exact mem_insert_of_mem (mem_insert_self s1 _)
      · exact False.elim (hna (h2 ▸ hadj))
      · rw [hz]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z))
    have hle := card_le_card hsub
    have h3 : ({b, s1, z} : Finset V).card ≤ 3 := by
      have c1 := card_insert_le b (insert s1 ({z} : Finset V))
      have c2 := card_insert_le s1 ({z} : Finset V)
      rw [card_singleton] at c2; omega
    have hdeg : 4 ≤ (G.neighborFinset a).card := by
      rw [G.card_neighborFinset_eq_degree]; exact hrest a ha_nz
    omega
  have ha_z : G.Adj a z := by
    by_contra hna
    have hsub : G.neighborFinset a ⊆ ({b, s1, s2} : Finset V) := fun w hw => by
      have hadj := (G.mem_neighborFinset a w).mp hw
      rcases ha_closed w hadj with hb | h1 | h2 | hz
      · rw [hb]; exact mem_insert_self b _
      · rw [h1]; exact mem_insert_of_mem (mem_insert_self s1 _)
      · rw [h2]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self s2))
      · exact False.elim (hna (hz ▸ hadj))
    have hle := card_le_card hsub
    have h3 : ({b, s1, s2} : Finset V).card ≤ 3 := by
      have c1 := card_insert_le b (insert s1 ({s2} : Finset V))
      have c2 := card_insert_le s1 ({s2} : Finset V)
      rw [card_singleton] at c2; omega
    have hdeg : 4 ≤ (G.neighborFinset a).card := by
      rw [G.card_neighborFinset_eq_degree]; exact hrest a ha_nz
    omega
  have hb_mem : b ∈ fib i0 := by rw [hfib_i0_eq]; exact mem_insert_of_mem (mem_singleton_self b)
  have hb_nz : b ≠ z := by
    obtain ⟨⟨hz', _⟩, _⟩ := (mem_filter.mp hb_mem).2
    exact hz'
  have hb_closed : ∀ w, G.Adj b w → w = a ∨ w = s1 ∨ w = s2 ∨ w = z := fun w hadj => by
    have hc := cutFiberDelZ_closed G z S f hno i0 b hb_mem w hadj
    rcases hc with hfib | hS | hz
    · have hw : w ∈ ({a, b} : Finset V) := by rw [← hfib_i0_eq]; exact hfib
      rw [mem_insert, mem_singleton] at hw
      rcases hw with hwa | hwb
      · exact Or.inl hwa
      · exact False.elim (G.irrefl (hwb ▸ hadj))
    · have hwS : w ∈ ({s1, s2} : Finset V) := by rw [hS_eq] at hS; exact hS
      rw [mem_insert, mem_singleton] at hwS
      rcases hwS with hw1 | hw2
      · exact Or.inr (Or.inl hw1)
      · exact Or.inr (Or.inr (Or.inl hw2))
    · exact Or.inr (Or.inr (Or.inr hz))
  have hb_s1 : G.Adj b s1 := by
    by_contra hna
    have hsub : G.neighborFinset b ⊆ ({a, s2, z} : Finset V) := fun w hw => by
      have hadj := (G.mem_neighborFinset b w).mp hw
      rcases hb_closed w hadj with ha | h1 | h2 | hz
      · rw [ha]; exact mem_insert_self a _
      · exact False.elim (hna (h1 ▸ hadj))
      · rw [h2]; exact mem_insert_of_mem (mem_insert_self s2 _)
      · rw [hz]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z))
    have hle := card_le_card hsub
    have h3 : ({a, s2, z} : Finset V).card ≤ 3 := by
      have c1 := card_insert_le a (insert s2 ({z} : Finset V))
      have c2 := card_insert_le s2 ({z} : Finset V)
      rw [card_singleton] at c2; omega
    have hdeg : 4 ≤ (G.neighborFinset b).card := by
      rw [G.card_neighborFinset_eq_degree]; exact hrest b hb_nz
    omega
  have hbig_sum : ∑ i ∈ Finset.univ \ small, (fib i).card = 6 := by
    have hsplit : ∑ i : Fin 3, (fib i).card =
        (∑ i ∈ small, (fib i).card) + (∑ i ∈ Finset.univ \ small, (fib i).card) := by
      rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ _)]
    have h1 : ∑ i ∈ small, (fib i).card = 2 := by
      calc ∑ i ∈ small, (fib i).card = ∑ _i ∈ small, (2 : ℕ) :=
            sum_congr rfl fun i hi => (mem_filter.mp hi).2
        _ = 2 * small.card := by simp [mul_comm]
        _ = 2 := by simp [hsmall_card1]
    rw [hsplit, h1] at hsum
    omega
  have hbig_ge3 : ∀ i ∈ Finset.univ \ small, 3 ≤ (fib i).card := fun i hi => by
    have hne2 : (fib i).card ≠ 2 := fun hh => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ i, hh⟩)
    have := hfib_ge2 i; omega
  have hbig_eq3 : ∀ i ∈ Finset.univ \ small, (fib i).card = 3 := fun i hi => by
    have hge := hbig_ge3 i hi
    have hsplit : (fib i).card + (∑ t ∈ (Finset.univ \ small).erase i, (fib t).card) =
        ∑ t ∈ Finset.univ \ small, (fib t).card := by
      exact Finset.add_sum_erase (Finset.univ \ small) (fun t => (fib t).card) hi
    have hrest_ge3 : 3 ≤ ∑ t ∈ (Finset.univ \ small).erase i, (fib t).card := by
      have hc : ((Finset.univ \ small).erase i).card = 1 := by
        have h1 := Finset.card_erase_of_mem hi
        have h2 : (Finset.univ \ small).card = 2 := by
          rw [Finset.card_sdiff_of_subset (subset_univ _), Finset.card_univ, Fintype.card_fin]
          omega
        omega
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hc
      have hjm : j ∈ (Finset.univ \ small).erase i := by rw [hj]; exact mem_singleton_self j
      have hjin : j ∈ Finset.univ \ small := (mem_erase.mp hjm).2
      have hjge3 : 3 ≤ (fib j).card := hbig_ge3 j hjin
      simpa [hj] using hjge3
    rw [← hsplit] at hbig_sum
    omega
  have hother_dom : ∀ j : Fin 3, j ≠ i0 → ∀ v ∈ fib j, G.Adj v s1 ∨ G.Adj v s2 := fun j hj v hvj => by
    by_contra hno12
    push Not at hno12
    have hsub : G.neighborFinset v ⊆ (fib j).erase v ∪ ({z} : Finset V) := fun w hw => by
      have hadj := (G.mem_neighborFinset v w).mp hw
      have hc := cutFiberDelZ_closed G z S f hno j v hvj w hadj
      rcases hc with hfib | hS | hz
      · exact mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm, hfib⟩)
      · have hwS : w ∈ ({s1, s2} : Finset V) := by rw [hS_eq] at hS; exact hS
        rw [mem_insert, mem_singleton] at hwS
        rcases hwS with hw1 | hw2
        · exact False.elim (hno12.1 (hw1 ▸ hadj))
        · exact False.elim (hno12.2 (hw2 ▸ hadj))
      · have hzm : w ∈ ({z} : Finset V) := by rw [hz]; exact mem_singleton_self z
        exact mem_union_right _ hzm
    have hv_nz : v ≠ z := by
      obtain ⟨⟨hvz', _⟩, _⟩ := (mem_filter.mp hvj).2
      exact hvz'
    have hle := (card_le_card hsub).trans (card_union_le ((fib j).erase v) ({z} : Finset V))
    rw [Finset.card_erase_of_mem hvj, Finset.card_singleton] at hle
    have hdeg : 4 ≤ (G.neighborFinset v).card := by
      rw [G.card_neighborFinset_eq_degree]; exact hrest v hv_nz
    have hfibj_ge4 : 4 ≤ (fib j).card := by omega
    have hjin : j ∈ Finset.univ \ small := by
      refine mem_sdiff.mpr ⟨mem_univ j, ?_⟩
      intro hjs
      exact hj (by
        have hmem : j ∈ ({i0} : Finset (Fin 3)) := hi0 ▸ hjs
        rw [mem_singleton] at hmem; exact hmem)
    have hfibj_eq3 := hbig_eq3 j hjin
    omega
  let D : Finset V := insert s2 (insert s1 ({a} : Finset V))
  have hD_card : D.card ≤ Fintype.card V - 8 := by
    dsimp only [D]
    have c1 := card_insert_le s2 (insert s1 ({a} : Finset V))
    have c2 := card_insert_le s1 ({a} : Finset V)
    rw [card_singleton] at c2
    have hn : Fintype.card V = 11 := by omega
    omega
  have hD_conn : IsConnectedSet G D := by
    have h0 : IsConnectedSet G ({a} : Finset V) := isConnectedSet_singleton G a
    have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self a) ha_s1.symm
    exact isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self a)) ha_s2.symm
  have hD_dom : IsDomSet G D := by
    intro v
    by_cases hva : v = a
    · exact ⟨a, by simp [D], by rw [hva]; exact mem_insert_self a (G.neighborFinset a)⟩
    · by_cases hvb : v = b
      · exact ⟨s1, by simp [D], by rw [hvb]; exact mem_insert_of_mem ((G.mem_neighborFinset b s1).mpr hb_s1)⟩
      · by_cases hv1 : v = s1
        · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
        · by_cases hv2 : v = s2
          · exact ⟨s2, by simp [D], by rw [hv2]; exact mem_insert_self s2 (G.neighborFinset s2)⟩
          · by_cases hvz : v = z
            · exact ⟨a, by simp [D], by rw [hvz]; exact mem_insert_of_mem ((G.mem_neighborFinset z a).mpr ha_z.symm)⟩
            · have hvnS : v ∉ S := by
                intro hvS
                have hvS' : v ∈ ({s1, s2} : Finset V) := by rw [hS_eq] at hvS; exact hvS
                rw [mem_insert, mem_singleton] at hvS'
                rcases hvS' with hv1' | hv2'
                · exact hv1 hv1'
                · exact hv2 hv2'
              have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvnS⟩
              let j : Fin 3 := f ⟨v, hvn⟩
              have hvj : v ∈ fib j := by
                dsimp only [fib, cutFiberDelZ]
                refine mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
              by_cases hj0 : j = i0
              · have hvab : v ∈ ({a, b} : Finset V) := by rw [← hfib_i0_eq]; exact (hj0 ▸ hvj)
                rw [mem_insert, mem_singleton] at hvab
                rcases hvab with hva' | hvb'
                · exact False.elim (hva hva')
                · exact False.elim (hvb hvb')
              · rcases hother_dom j hj0 v hvj with hvs1 | hvs2
                · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
  exact delZ_s4_cds_contra G hLs hn11 D hD_card hD_conn hD_dom

/-! ### `k = 2` closure for `n = 12` -/

/-- For `s = 4`, `k = |S| = 2`, `n = 12`: the feasible fiber multisets are `(2,3,4)` (a size-2
fiber is *full*, giving the 4-vertex CDS `{a, z, s₁, s₂}`) and `(3,3,3)` (either `s₁ ~ s₂`, or a
*full* double vertex `d ~ s₁, s₂` gives a CDS; the no-double case forces every fiber vertex into
`N(z)`, contradicting `deg z < 4`). -/
lemma delZ_s4_k2_n12_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8)
    (hn12 : Fintype.card V = 12)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) : False := by
  classical
  obtain ⟨s1, s2, hs12, hS_eq⟩ := Finset.card_eq_two.mp hS2
  have hs1S : s1 ∈ S := by rw [hS_eq]; exact mem_insert_self _ _
  have hs2S : s2 ∈ S := by rw [hS_eq]; exact mem_insert_of_mem (mem_singleton_self _)
  have hs1z : s1 ≠ z := fun h => hzS (h ▸ hs1S)
  have hs2z : s2 ≠ z := fun h => hzS (h ▸ hs2S)
  let fib : Fin 3 → Finset V := cutFiberDelZ z S f
  have hfib_disj : ∀ i j : Fin 3, i ≠ j → Disjoint (fib i) (fib j) := fun i j hij =>
    Finset.disjoint_left.mpr fun w hwi hwj => by
      obtain ⟨h1, hf1⟩ := (mem_filter.mp hwi).2
      obtain ⟨h2, hf2⟩ := (mem_filter.mp hwj).2
      exact hij (hf1.symm.trans hf2)
  have hsum : ∑ i : Fin 3, (fib i).card = 9 := by
    have h := cutFiberDelZ_sum_card z S f hzS
    have h8 : Fintype.card V - 1 - S.card = 9 := by omega
    simpa [fib] using h.trans h8
  have hfib_ge2 : ∀ i : Fin 3, 2 ≤ (fib i).card := fun i => by
    have hlb := cutFiberDelZ_lb_s4 G z S hrest hzS f hf hno hS2 i
    omega
  have hfib_eq2_z : ∀ i : Fin 3, (fib i).card = 2 → fib i ⊆ G.neighborFinset z := fun i h2 w hwi => by
    obtain ⟨hw, hfw⟩ := (mem_filter.mp hwi).2
    rw [G.mem_neighborFinset]
    by_contra hnz
    have hdeg := hrest w hw.1; rw [← G.card_neighborFinset_eq_degree] at hdeg
    have hsub : G.neighborFinset w ⊆ (fib i).erase w ∪ S := fun x hx => by
      have hadj := (G.mem_neighborFinset w x).mp hx
      by_cases hxz : x = z
      · exact absurd (hxz ▸ hadj).symm hnz
      · by_cases hxS : x ∈ S
        · exact mem_union_right _ hxS
        · exact mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm,
            mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨w, hw⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfw⟩⟩)
    have := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_erase_of_mem hwi] at this
    omega
  let small : Finset (Fin 3) := Finset.univ.filter fun i => (fib i).card = 2
  have hsmall_le1 : small.card ≤ 1 := by
    by_contra h
    have hsmall_ge2 : 2 ≤ small.card := by omega
    have hU_sub : small.biUnion fib ⊆ G.neighborFinset z := fun w hw => by
      obtain ⟨i, hi, hwi⟩ := mem_biUnion.mp hw
      exact hfib_eq2_z i (mem_filter.mp hi).2 hwi
    have hU_card : (small.biUnion fib).card = 2 * small.card := by
      rw [card_biUnion (fun i _ j _ hij => hfib_disj i j hij)]
      calc ∑ i ∈ small, (fib i).card = ∑ _i ∈ small, (2 : ℕ) :=
            sum_congr rfl fun i hi => (mem_filter.mp hi).2
        _ = 2 * small.card := by simp [mul_comm]
    have := card_le_card hU_sub
    rw [hU_card, G.card_neighborFinset_eq_degree] at this
    omega
  have hcds : ∀ (D : Finset V), D.card ≤ 4 → IsConnectedSet G D → IsDomSet G D → False :=
    fun D hc hco hdo => delZ_s4_cds_contra G hLs (by omega : 11 ≤ Fintype.card V) D (by omega) hco hdo
  have hdom3_le4 : ∀ i : Fin 3, (fib i).card ≤ 4 → ∀ v ∈ fib i,
      G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v z := fun i hle4 v hvi => by
    by_contra hmiss; push Not at hmiss
    obtain ⟨⟨hvz, hvS⟩, hfv⟩ := (mem_filter.mp hvi).2
    have hsub : G.neighborFinset v ⊆ (fib i).erase v := fun x hx => by
      have hadj := (G.mem_neighborFinset v x).mp hx
      by_cases hxz : x = z
      · exact False.elim (hmiss.2.2 (hxz ▸ hadj))
      · by_cases hxS : x ∈ S
        · rw [hS_eq] at hxS
          rcases Finset.mem_insert.mp hxS with rfl | hx2
          · exact False.elim (hmiss.1 hadj)
          · have hx2' : x = s2 := Finset.mem_singleton.mp hx2
            subst hx2'
            exact False.elim (hmiss.2.1 hadj)
        · exact mem_erase.mpr ⟨hadj.ne.symm,
            mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨v, hvz, hvS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfv⟩⟩
    have h1 := card_le_card hsub
    rw [card_erase_of_mem hvi] at h1
    have hdeg : 4 ≤ (G.neighborFinset v).card := by
      rw [G.card_neighborFinset_eq_degree]; exact hrest v hvz
    omega
  have hz_has_nbr : ∃ w : V, G.Adj z w := by
    obtain ⟨p⟩ := hConn z s1
    cases p with
    | nil => exact absurd rfl hs1z.symm
    | cons hzw _ => exact ⟨_, hzw⟩
  by_cases hsmall_ne : small.Nonempty
  · -- `(2,3,4)`: size-2 fiber is full, `D = {a, z, s1, s2}`.
    have hsmall_card1 : small.card = 1 := by
      have hpos := Finset.card_pos.mpr hsmall_ne
      omega
    obtain ⟨i0, hsmall_eq⟩ := Finset.card_eq_one.mp hsmall_card1
    have hi0_mem : i0 ∈ small := by rw [hsmall_eq]; exact mem_singleton_self i0
    have hfib_i0_2 : (fib i0).card = 2 := (mem_filter.mp hi0_mem).2
    obtain ⟨a, b, hab, hfib_i0_eq⟩ := Finset.card_eq_two.mp hfib_i0_2
    have ha_mem : a ∈ fib i0 := by rw [hfib_i0_eq]; exact mem_insert_self _ _
    have hb_mem : b ∈ fib i0 := by rw [hfib_i0_eq]; exact mem_insert_of_mem (mem_singleton_self _)
    have ha_z : G.Adj a z := ((G.mem_neighborFinset z a).mp (hfib_eq2_z i0 hfib_i0_2 ha_mem)).symm
    have hb_z : G.Adj b z := ((G.mem_neighborFinset z b).mp (hfib_eq2_z i0 hfib_i0_2 hb_mem)).symm
    have ha_nz : a ≠ z := fun h => by
      obtain ⟨⟨hz', _⟩, _⟩ := (mem_filter.mp ha_mem).2; exact hz' h
    have ha_closed : ∀ w, G.Adj a w → w = b ∨ w = s1 ∨ w = s2 ∨ w = z := fun w hadj => by
      have hc := cutFiberDelZ_closed G z S f hno i0 a ha_mem w hadj
      rcases hc with hfib' | hS | hz
      · have hw : w ∈ ({a, b} : Finset V) := by rw [← hfib_i0_eq]; exact hfib'
        rw [mem_insert, mem_singleton] at hw
        rcases hw with hwa | hwb
        · exact False.elim (G.irrefl (hwa ▸ hadj))
        · exact Or.inl hwb
      · have hwS : w ∈ ({s1, s2} : Finset V) := by rw [hS_eq] at hS; exact hS
        rw [mem_insert, mem_singleton] at hwS
        rcases hwS with hw1 | hw2
        · exact Or.inr (Or.inl hw1)
        · exact Or.inr (Or.inr (Or.inl hw2))
      · exact Or.inr (Or.inr (Or.inr hz))
    have ha_s1 : G.Adj a s1 := by
      by_contra hna
      have hsub : G.neighborFinset a ⊆ ({b, s2, z} : Finset V) := fun w hw => by
        have hadj := (G.mem_neighborFinset a w).mp hw
        rcases ha_closed w hadj with hb | h1 | h2 | hz
        · rw [hb]; exact mem_insert_self b _
        · exact False.elim (hna (h1 ▸ hadj))
        · rw [h2]; exact mem_insert_of_mem (mem_insert_self s2 _)
        · rw [hz]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z))
      have hle := card_le_card hsub
      have h3 : ({b, s2, z} : Finset V).card ≤ 3 := by
        have c1 := card_insert_le b (insert s2 ({z} : Finset V))
        have c2 := card_insert_le s2 ({z} : Finset V)
        rw [card_singleton] at c2; omega
      have hdeg : 4 ≤ (G.neighborFinset a).card := by
        rw [G.card_neighborFinset_eq_degree]; exact hrest a ha_nz
      omega
    have ha_s2 : G.Adj a s2 := by
      by_contra hna
      have hsub : G.neighborFinset a ⊆ ({b, s1, z} : Finset V) := fun w hw => by
        have hadj := (G.mem_neighborFinset a w).mp hw
        rcases ha_closed w hadj with hb | h1 | h2 | hz
        · rw [hb]; exact mem_insert_self b _
        · rw [h1]; exact mem_insert_of_mem (mem_insert_self s1 _)
        · exact False.elim (hna (h2 ▸ hadj))
        · rw [hz]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z))
      have hle := card_le_card hsub
      have h3 : ({b, s1, z} : Finset V).card ≤ 3 := by
        have c1 := card_insert_le b (insert s1 ({z} : Finset V))
        have c2 := card_insert_le s1 ({z} : Finset V)
        rw [card_singleton] at c2; omega
      have hdeg : 4 ≤ (G.neighborFinset a).card := by
        rw [G.card_neighborFinset_eq_degree]; exact hrest a ha_nz
      omega
    have herase_card : (Finset.univ.erase i0).card = 2 := by
      rw [Finset.card_erase_of_mem (mem_univ i0), card_univ, Fintype.card_fin]
    obtain ⟨j, k, hjk, herase_eq⟩ := Finset.card_eq_two.mp herase_card
    have hj_er : j ∈ Finset.univ.erase i0 := by rw [herase_eq]; exact mem_insert_self _ _
    have hk_er : k ∈ Finset.univ.erase i0 := by rw [herase_eq]; exact mem_insert_of_mem (mem_singleton_self _)
    have hj_ne : j ≠ i0 := (Finset.mem_erase.mp hj_er).1
    have hk_ne : k ≠ i0 := (Finset.mem_erase.mp hk_er).1
    have hj_nsm : j ∉ small := fun h => by
      rw [hsmall_eq] at h; exact hj_ne (Finset.mem_singleton.mp h)
    have hk_nsm : k ∉ small := fun h => by
      rw [hsmall_eq] at h; exact hk_ne (Finset.mem_singleton.mp h)
    have hfj_ge3 : 3 ≤ (fib j).card := by
      have hne2 : (fib j).card ≠ 2 := fun h => hj_nsm (mem_filter.mpr ⟨mem_univ j, h⟩)
      have := hfib_ge2 j; omega
    have hfk_ge3 : 3 ≤ (fib k).card := by
      have hne2 : (fib k).card ≠ 2 := fun h => hk_nsm (mem_filter.mpr ⟨mem_univ k, h⟩)
      have := hfib_ge2 k; omega
    have hsum' : (fib i0).card + (fib j).card + (fib k).card = 9 := by
      have h1 := Finset.add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i0)
      rw [herase_eq] at h1
      have h2 : ∑ t ∈ ({j, k} : Finset (Fin 3)), (fib t).card = (fib j).card + (fib k).card := by
        rw [Finset.sum_insert (by rw [Finset.mem_singleton]; exact hjk)]
        simp
      rw [h2, hsum] at h1
      omega
    have hfj_le4 : (fib j).card ≤ 4 := by omega
    have hfk_le4 : (fib k).card ≤ 4 := by omega
    have huniv : Finset.univ = insert i0 ({j, k} : Finset (Fin 3)) := by
      ext t
      constructor
      · intro _
        by_cases hti : t = i0
        · exact Finset.mem_insert.mpr (Or.inl hti)
        · have hter : t ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hti, mem_univ t⟩
          rw [herase_eq] at hter
          exact Finset.mem_insert.mpr (Or.inr hter)
      · intro _; exact mem_univ t
    let D : Finset V := insert s2 (insert s1 (insert z ({a} : Finset V)))
    have hD_card : D.card ≤ 4 := by
      dsimp only [D]
      have c1 := card_insert_le s2 (insert s1 (insert z ({a} : Finset V)))
      have c2 := card_insert_le s1 (insert z ({a} : Finset V))
      have c3 := card_insert_le z ({a} : Finset V)
      rw [card_singleton] at c3; omega
    have hD_conn : IsConnectedSet G D := by
      have h0 : IsConnectedSet G ({a} : Finset V) := isConnectedSet_singleton G a
      have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self a) ha_z.symm
      have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self a)) ha_s1.symm
      exact isConnectedSet_insert_of_adj G h2 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self a))) ha_s2.symm
    have hD_dom : IsDomSet G D := by
      intro v
      by_cases hva : v = a
      · exact ⟨a, by simp [D], by rw [hva]; exact mem_insert_self a (G.neighborFinset a)⟩
      · by_cases hvb : v = b
        · exact ⟨z, by simp [D], by rw [hvb]; exact mem_insert_of_mem ((G.mem_neighborFinset b z).mpr hb_z)⟩
        · by_cases hv1 : v = s1
          · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
          · by_cases hv2 : v = s2
            · exact ⟨s2, by simp [D], by rw [hv2]; exact mem_insert_self s2 (G.neighborFinset s2)⟩
            · by_cases hvz : v = z
              · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
              · have hvnS : v ∉ S := by
                  intro hvS
                  rw [hS_eq] at hvS
                  rcases Finset.mem_insert.mp hvS with rfl | hx2
                  · exact hv1 rfl
                  · exact hv2 (Finset.mem_singleton.mp hx2)
                have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvnS⟩
                let t : Fin 3 := f ⟨v, hvn⟩
                have hvt : v ∈ fib t := by
                  dsimp only [fib, cutFiberDelZ]
                  refine mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
                by_cases ht0 : t = i0
                · have hvab : v ∈ ({a, b} : Finset V) := by rw [← hfib_i0_eq]; exact (ht0 ▸ hvt)
                  rw [mem_insert, mem_singleton] at hvab
                  rcases hvab with hva' | hvb'
                  · exact False.elim (hva hva')
                  · exact False.elim (hvb hvb')
                · have ht_mem : t ∈ insert i0 ({j, k} : Finset (Fin 3)) := by
                    rw [← huniv]; exact mem_univ t
                  rcases Finset.mem_insert.mp ht_mem with hti | htj_or_k
                  · exact False.elim (ht0 hti)
                  · rcases Finset.mem_insert.mp htj_or_k with htj | htk
                    · rcases hdom3_le4 j hfj_le4 v (htj ▸ hvt) with hvs1 | hvs2 | hvz'
                      · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                      · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                      · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                    · have htk' : t = k := Finset.mem_singleton.mp htk
                      rcases hdom3_le4 k hfk_le4 v (htk' ▸ hvt) with hvs1 | hvs2 | hvz'
                      · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                      · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                      · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
    exact hcds D hD_card hD_conn hD_dom
  · -- `(3,3,3)`: all three fibers have size 3.
    have hsmall_empty : small = ∅ := Finset.not_nonempty_iff_eq_empty.mp hsmall_ne
    have hfib_eq3 : ∀ i : Fin 3, (fib i).card = 3 := fun i => by
      have hi : i ∉ small := by rw [hsmall_empty]; exact notMem_empty i
      have hne2 : (fib i).card ≠ 2 := fun h => hi (mem_filter.mpr ⟨mem_univ i, h⟩)
      have hge3 : 3 ≤ (fib i).card := by have := hfib_ge2 i; omega
      have hothers : 6 ≤ ∑ t ∈ Finset.univ.erase i, (fib t).card := by
        calc 6 = ∑ _t ∈ Finset.univ.erase i, (3 : ℕ) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (mem_univ i), Finset.card_univ, Fintype.card_fin]; norm_num
          _ ≤ ∑ t ∈ Finset.univ.erase i, (fib t).card := Finset.sum_le_sum fun t ht => by
              have hts : t ∉ small := by intro h; rw [hsmall_empty] at h; exact notMem_empty t h
              have htne2 : (fib t).card ≠ 2 := fun h => hts (mem_filter.mpr ⟨mem_univ t, h⟩)
              have := hfib_ge2 t; omega
      have hsum_i := Finset.add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i)
      rw [hsum] at hsum_i
      omega
    have hdom2 : ∀ i : Fin 3, ∀ v ∈ fib i, G.Adj v s1 ∨ G.Adj v s2 := fun i v hvi => by
      by_contra hmiss; push Not at hmiss
      obtain ⟨⟨hvz, hvS⟩, hfv⟩ := (mem_filter.mp hvi).2
      have hsub : G.neighborFinset v ⊆ insert z ((fib i).erase v) := fun x hx => by
        have hadj := (G.mem_neighborFinset v x).mp hx
        by_cases hxz : x = z
        · exact hxz ▸ mem_insert_self _ _
        · by_cases hxS : x ∈ S
          · rw [hS_eq] at hxS
            rcases Finset.mem_insert.mp hxS with rfl | hx2
            · exact False.elim (hmiss.1 hadj)
            · have hx2' : x = s2 := Finset.mem_singleton.mp hx2
              subst hx2'
              exact False.elim (hmiss.2 hadj)
          · exact mem_insert_of_mem (mem_erase.mpr ⟨hadj.ne.symm,
              mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨v, hvz, hvS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfv⟩⟩)
      have h1 := card_le_card hsub
      have h2 := card_insert_le z ((fib i).erase v)
      rw [card_erase_of_mem hvi, hfib_eq3 i] at h2
      have hdeg : 4 ≤ (G.neighborFinset v).card := by
        rw [G.card_neighborFinset_eq_degree]; exact hrest v hvz
      omega
    have hsingle_z1 : ∀ i : Fin 3, ∀ v ∈ fib i, G.Adj v s1 → ¬ G.Adj v s2 → G.Adj v z :=
        fun i v hvi hv1 hnv2 => by
      by_contra hnvz
      obtain ⟨⟨hvz, hvS⟩, hfv⟩ := (mem_filter.mp hvi).2
      have hsub : G.neighborFinset v ⊆ insert s1 ((fib i).erase v) := fun x hx => by
        have hadj := (G.mem_neighborFinset v x).mp hx
        by_cases hxz : x = z
        · exact False.elim (hnvz (hxz ▸ hadj))
        · by_cases hxS : x ∈ S
          · rw [hS_eq] at hxS
            rw [Finset.mem_insert, Finset.mem_singleton] at hxS
            rcases hxS with hx1 | hx2
            · rw [hx1]
              exact Finset.mem_insert_self s1 ((fib i).erase v)
            · subst hx2
              exact False.elim (hnv2 hadj)
          · exact mem_insert_of_mem (mem_erase.mpr ⟨hadj.ne.symm,
              mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨v, hvz, hvS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfv⟩⟩)
      have h1 := card_le_card hsub
      have h2 := card_insert_le s1 ((fib i).erase v)
      rw [card_erase_of_mem hvi, hfib_eq3 i] at h2
      have hdeg : 4 ≤ (G.neighborFinset v).card := by
        rw [G.card_neighborFinset_eq_degree]; exact hrest v hvz
      omega
    have hsingle_z2 : ∀ i : Fin 3, ∀ v ∈ fib i, G.Adj v s2 → ¬ G.Adj v s1 → G.Adj v z :=
        fun i v hvi hv2 hnv1 => by
      by_contra hnvz
      obtain ⟨⟨hvz, hvS⟩, hfv⟩ := (mem_filter.mp hvi).2
      have hsub : G.neighborFinset v ⊆ insert s2 ((fib i).erase v) := fun x hx => by
        have hadj := (G.mem_neighborFinset v x).mp hx
        by_cases hxz : x = z
        · exact False.elim (hnvz (hxz ▸ hadj))
        · by_cases hxS : x ∈ S
          · rw [hS_eq] at hxS
            rw [Finset.mem_insert, Finset.mem_singleton] at hxS
            rcases hxS with hx1 | hx2
            · subst hx1
              exact False.elim (hnv1 hadj)
            · rw [hx2]
              exact Finset.mem_insert_self s2 ((fib i).erase v)
          · exact mem_insert_of_mem (mem_erase.mpr ⟨hadj.ne.symm,
              mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨v, hvz, hvS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfv⟩⟩)
      have h1 := card_le_card hsub
      have h2 := card_insert_le s2 ((fib i).erase v)
      rw [card_erase_of_mem hvi, hfib_eq3 i] at h2
      have hdeg : 4 ≤ (G.neighborFinset v).card := by
        rw [G.card_neighborFinset_eq_degree]; exact hrest v hvz
      omega
    have hz_fiber : ∀ w : V, G.Adj z w → w = s1 ∨ w = s2 ∨ (∃ i : Fin 3, w ∈ fib i ∧ (G.Adj w s1 ∨ G.Adj w s2)) :=
        fun w hzw => by
      have hwz : w ≠ z := hzw.ne.symm
      by_cases hwS : w ∈ S
      · rw [hS_eq] at hwS
        rcases Finset.mem_insert.mp hwS with rfl | hx2
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Finset.mem_singleton.mp hx2))
      · have hwn : w ≠ z ∧ w ∉ S := ⟨hwz, hwS⟩
        let i : Fin 3 := f ⟨w, hwn⟩
        have hwi : w ∈ fib i := by dsimp only [fib, cutFiberDelZ]; refine mem_filter.mpr ⟨mem_univ w, ⟨hwn, rfl⟩⟩
        exact Or.inr (Or.inr ⟨i, hwi, hdom2 i w hwi⟩)
    by_cases hs12adj : G.Adj s1 s2
    · -- `s1 ~ s2`: `D = {z, s1, s2}` or `{u, s1, s2}`.
      by_cases hz12 : G.Adj z s1 ∨ G.Adj z s2
      · let D : Finset V := insert s2 (insert s1 ({z} : Finset V))
        have hD_card : D.card ≤ 4 := by
          dsimp only [D]
          have c1 := card_insert_le s2 (insert s1 ({z} : Finset V))
          have c2 := card_insert_le s1 ({z} : Finset V)
          rw [card_singleton] at c2; omega
        have hD_conn : IsConnectedSet G D := by
          rcases hz12 with hz1 | hz2
          · have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
            have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z) hz1.symm
            exact isConnectedSet_insert_of_adj G h1 (mem_insert_self s1 ({z} : Finset V)) hs12adj.symm
          · have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
            have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z) hz2.symm
            have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self s2 ({z} : Finset V)) hs12adj
            rw [Finset.insert_comm s1 s2 ({z} : Finset V)] at h2
            exact h2
        have hD_dom : IsDomSet G D := by
          intro v
          by_cases hvz : v = z
          · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
          · by_cases hv1 : v = s1
            · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
            · by_cases hv2 : v = s2
              · exact ⟨s2, by simp [D], by rw [hv2]; exact mem_insert_self s2 (G.neighborFinset s2)⟩
              · have hvS : v ∉ S := by
                  intro h
                  rw [hS_eq] at h
                  rcases Finset.mem_insert.mp h with rfl | hx2
                  · exact hv1 rfl
                  · exact hv2 (Finset.mem_singleton.mp hx2)
                have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvS⟩
                let i : Fin 3 := f ⟨v, hvn⟩
                have hvi : v ∈ fib i := by dsimp only [fib, cutFiberDelZ]; refine mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
                rcases hdom2 i v hvi with hvs1 | hvs2
                · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
        exact hcds D hD_card hD_conn hD_dom
      · push Not at hz12
        obtain ⟨u, hzu⟩ := hz_has_nbr
        have huS : u ∉ S := fun h => by
          rw [hS_eq] at h
          rcases Finset.mem_insert.mp h with rfl | hx2
          · exact hz12.1 hzu
          · have hx2' : u = s2 := Finset.mem_singleton.mp hx2
            subst hx2'
            exact hz12.2 hzu
        have hun : u ≠ z ∧ u ∉ S := ⟨hzu.ne.symm, huS⟩
        let iu : Fin 3 := f ⟨u, hun⟩
        have hui : u ∈ fib iu := by dsimp only [fib, cutFiberDelZ]; refine mem_filter.mpr ⟨mem_univ u, ⟨hun, rfl⟩⟩
        rcases hdom2 iu u hui with hu1 | hu2
        · let D : Finset V := insert s2 (insert s1 ({u} : Finset V))
          have hD_card : D.card ≤ 4 := by
            dsimp only [D]
            have c1 := card_insert_le s2 (insert s1 ({u} : Finset V))
            have c2 := card_insert_le s1 ({u} : Finset V)
            rw [card_singleton] at c2; omega
          have hD_conn : IsConnectedSet G D := by
            have h0 : IsConnectedSet G ({u} : Finset V) := isConnectedSet_singleton G u
            have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self u) hu1.symm
            exact isConnectedSet_insert_of_adj G h1 (mem_insert_self s1 ({u} : Finset V)) hs12adj.symm
          have hD_dom : IsDomSet G D := by
            intro v
            by_cases hvz : v = z
            · exact ⟨u, by simp [D], by rw [hvz]; exact mem_insert_of_mem ((G.mem_neighborFinset z u).mpr hzu)⟩
            · by_cases hvu : v = u
              · exact ⟨u, by simp [D], by rw [hvu]; exact mem_insert_self u (G.neighborFinset u)⟩
              · by_cases hv1 : v = s1
                · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
                · by_cases hv2 : v = s2
                  · exact ⟨s2, by simp [D], by rw [hv2]; exact mem_insert_self s2 (G.neighborFinset s2)⟩
                  · have hvS : v ∉ S := by
                      intro h
                      rw [hS_eq] at h
                      rcases Finset.mem_insert.mp h with rfl | hx2
                      · exact hv1 rfl
                      · exact hv2 (Finset.mem_singleton.mp hx2)
                    have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvS⟩
                    let i : Fin 3 := f ⟨v, hvn⟩
                    have hvi : v ∈ fib i := by dsimp only [fib, cutFiberDelZ]; refine mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
                    rcases hdom2 i v hvi with hvs1 | hvs2
                    · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                    · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
          exact hcds D hD_card hD_conn hD_dom
        · -- `u ~ s2`
          let D : Finset V := insert s1 (insert s2 ({u} : Finset V))
          have hD_card : D.card ≤ 4 := by
            dsimp only [D]
            have c1 := card_insert_le s1 (insert s2 ({u} : Finset V))
            have c2 := card_insert_le s2 ({u} : Finset V)
            rw [card_singleton] at c2; omega
          have hD_conn : IsConnectedSet G D := by
            have h0 : IsConnectedSet G ({u} : Finset V) := isConnectedSet_singleton G u
            have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self u) hu2.symm
            exact isConnectedSet_insert_of_adj G h1 (mem_insert_self s2 ({u} : Finset V)) hs12adj
          have hD_dom : IsDomSet G D := by
            intro v
            by_cases hvz : v = z
            · exact ⟨u, by simp [D], by rw [hvz]; exact mem_insert_of_mem ((G.mem_neighborFinset z u).mpr hzu)⟩
            · by_cases hvu : v = u
              · exact ⟨u, by simp [D], by rw [hvu]; exact mem_insert_self u (G.neighborFinset u)⟩
              · by_cases hv1 : v = s1
                · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
                · by_cases hv2 : v = s2
                  · exact ⟨s2, by simp [D], by rw [hv2]; exact mem_insert_self s2 (G.neighborFinset s2)⟩
                  · have hvS : v ∉ S := by
                      intro h
                      rw [hS_eq] at h
                      rcases Finset.mem_insert.mp h with rfl | hx2
                      · exact hv1 rfl
                      · exact hv2 (Finset.mem_singleton.mp hx2)
                    have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvS⟩
                    let i : Fin 3 := f ⟨v, hvn⟩
                    have hvi : v ∈ fib i := by dsimp only [fib, cutFiberDelZ]; refine mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
                    rcases hdom2 i v hvi with hvs1 | hvs2
                    · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                    · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
          exact hcds D hD_card hD_conn hD_dom
    · -- `¬ s1 ~ s2`: a double vertex exists, else `deg z ≥ 9`.
      by_cases hDbl : ∃ d : V, (∃ i : Fin 3, d ∈ fib i) ∧ G.Adj d s1 ∧ G.Adj d s2
      · obtain ⟨d, ⟨iD, hdi⟩, hd1, hd2⟩ := hDbl
        by_cases hzdom : G.Adj z s1 ∨ G.Adj z s2 ∨ G.Adj z d
        · let D : Finset V := insert s2 (insert s1 ({d} : Finset V))
          have hD_card : D.card ≤ 4 := by
            dsimp only [D]
            have c1 := card_insert_le s2 (insert s1 ({d} : Finset V))
            have c2 := card_insert_le s1 ({d} : Finset V)
            rw [card_singleton] at c2; omega
          have hD_conn : IsConnectedSet G D := by
            have h0 : IsConnectedSet G ({d} : Finset V) := isConnectedSet_singleton G d
            have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self d) hd1.symm
            exact isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self d)) hd2.symm
          have hD_dom : IsDomSet G D := by
            intro v
            by_cases hvz : v = z
            · rcases hzdom with hz1 | hz2 | hzd
              · exact ⟨s1, by simp [D], by rw [hvz]; exact mem_insert_of_mem ((G.mem_neighborFinset z s1).mpr hz1)⟩
              · exact ⟨s2, by simp [D], by rw [hvz]; exact mem_insert_of_mem ((G.mem_neighborFinset z s2).mpr hz2)⟩
              · exact ⟨d, by simp [D], by rw [hvz]; exact mem_insert_of_mem ((G.mem_neighborFinset z d).mpr hzd)⟩
            · by_cases hvd : v = d
              · exact ⟨d, by simp [D], by rw [hvd]; exact mem_insert_self d (G.neighborFinset d)⟩
              · by_cases hv1 : v = s1
                · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
                · by_cases hv2 : v = s2
                  · exact ⟨s2, by simp [D], by rw [hv2]; exact mem_insert_self s2 (G.neighborFinset s2)⟩
                  · have hvS : v ∉ S := by
                      intro h
                      rw [hS_eq] at h
                      rcases Finset.mem_insert.mp h with rfl | hx2
                      · exact hv1 rfl
                      · exact hv2 (Finset.mem_singleton.mp hx2)
                    have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvS⟩
                    let i : Fin 3 := f ⟨v, hvn⟩
                    have hvi : v ∈ fib i := by dsimp only [fib, cutFiberDelZ]; refine mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
                    rcases hdom2 i v hvi with hvs1 | hvs2
                    · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                    · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
          exact hcds D hD_card hD_conn hD_dom
        · push Not at hzdom
          obtain ⟨u, hzu⟩ := hz_has_nbr
          have huS : u ∉ S := fun h => by
            rw [hS_eq] at h
            rcases Finset.mem_insert.mp h with rfl | hx2
            · exact hzdom.1 hzu
            · have hx2' : u = s2 := Finset.mem_singleton.mp hx2
              subst hx2'
              exact hzdom.2.1 hzu
          have hun : u ≠ z ∧ u ∉ S := ⟨hzu.ne.symm, huS⟩
          let iu : Fin 3 := f ⟨u, hun⟩
          have hui : u ∈ fib iu := by dsimp only [fib, cutFiberDelZ]; refine mem_filter.mpr ⟨mem_univ u, ⟨hun, rfl⟩⟩
          rcases hdom2 iu u hui with hu1 | hu2
          · let D : Finset V := insert s2 (insert s1 (insert d ({u} : Finset V)))
            have hD_card : D.card ≤ 4 := by
              dsimp only [D]
              have c1 := card_insert_le s2 (insert s1 (insert d ({u} : Finset V)))
              have c2 := card_insert_le s1 (insert d ({u} : Finset V))
              have c3 := card_insert_le d ({u} : Finset V)
              rw [card_singleton] at c3; omega
            have hD_conn : IsConnectedSet G D := by
              have h0 : IsConnectedSet G ({u} : Finset V) := isConnectedSet_singleton G u
              have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self u) hu1.symm
              have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self s1 ({u} : Finset V)) hd1
              rw [← Finset.insert_comm s1 d ({u} : Finset V)] at h2
              exact isConnectedSet_insert_of_adj G h2 (mem_insert_of_mem (mem_insert_self d ({u} : Finset V))) hd2.symm
            have hD_dom : IsDomSet G D := by
              intro v
              by_cases hvz : v = z
              · exact ⟨u, by simp [D], by rw [hvz]; exact mem_insert_of_mem ((G.mem_neighborFinset z u).mpr hzu)⟩
              · by_cases hvu : v = u
                · exact ⟨u, by simp [D], by rw [hvu]; exact mem_insert_self u (G.neighborFinset u)⟩
                · by_cases hvd : v = d
                  · exact ⟨d, by simp [D], by rw [hvd]; exact mem_insert_self d (G.neighborFinset d)⟩
                  · by_cases hv1 : v = s1
                    · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
                    · by_cases hv2 : v = s2
                      · exact ⟨s2, by simp [D], by rw [hv2]; exact mem_insert_self s2 (G.neighborFinset s2)⟩
                      · have hvS : v ∉ S := by
                          intro h
                          rw [hS_eq] at h
                          rcases Finset.mem_insert.mp h with rfl | hx2
                          · exact hv1 rfl
                          · exact hv2 (Finset.mem_singleton.mp hx2)
                        have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvS⟩
                        let i : Fin 3 := f ⟨v, hvn⟩
                        have hvi : v ∈ fib i := by dsimp only [fib, cutFiberDelZ]; refine mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
                        rcases hdom2 i v hvi with hvs1 | hvs2
                        · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                        · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
            exact hcds D hD_card hD_conn hD_dom
          · let D : Finset V := insert s1 (insert s2 (insert d ({u} : Finset V)))
            have hD_card : D.card ≤ 4 := by
              dsimp only [D]
              have c1 := card_insert_le s1 (insert s2 (insert d ({u} : Finset V)))
              have c2 := card_insert_le s2 (insert d ({u} : Finset V))
              have c3 := card_insert_le d ({u} : Finset V)
              rw [card_singleton] at c3; omega
            have hD_conn : IsConnectedSet G D := by
              have h0 : IsConnectedSet G ({u} : Finset V) := isConnectedSet_singleton G u
              have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self u) hu2.symm
              have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self s2 ({u} : Finset V)) hd2
              rw [← Finset.insert_comm s2 d ({u} : Finset V)] at h2
              exact isConnectedSet_insert_of_adj G h2 (mem_insert_of_mem (mem_insert_self d ({u} : Finset V))) hd1.symm
            have hD_dom : IsDomSet G D := by
              intro v
              by_cases hvz : v = z
              · exact ⟨u, by simp [D], by rw [hvz]; exact mem_insert_of_mem ((G.mem_neighborFinset z u).mpr hzu)⟩
              · by_cases hvu : v = u
                · exact ⟨u, by simp [D], by rw [hvu]; exact mem_insert_self u (G.neighborFinset u)⟩
                · by_cases hvd : v = d
                  · exact ⟨d, by simp [D], by rw [hvd]; exact mem_insert_self d (G.neighborFinset d)⟩
                  · by_cases hv1 : v = s1
                    · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
                    · by_cases hv2 : v = s2
                      · exact ⟨s2, by simp [D], by rw [hv2]; exact mem_insert_self s2 (G.neighborFinset s2)⟩
                      · have hvS : v ∉ S := by
                          intro h
                          rw [hS_eq] at h
                          rcases Finset.mem_insert.mp h with rfl | hx2
                          · exact hv1 rfl
                          · exact hv2 (Finset.mem_singleton.mp hx2)
                        have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvS⟩
                        let i : Fin 3 := f ⟨v, hvn⟩
                        have hvi : v ∈ fib i := by dsimp only [fib, cutFiberDelZ]; refine mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
                        rcases hdom2 i v hvi with hvs1 | hvs2
                        · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                        · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
            exact hcds D hD_card hD_conn hD_dom
      · -- no double vertex: every fiber vertex is adjacent to `z`, forcing `deg z ≥ 9`.
        push Not at hDbl
        have hall_z : ∀ i : Fin 3, ∀ v ∈ fib i, v ∈ G.neighborFinset z := fun i v hvi => by
          rcases hdom2 i v hvi with hv1 | hv2
          · have hnv2 : ¬ G.Adj v s2 := fun h => hDbl v ⟨i, hvi⟩ hv1 h
            exact (G.mem_neighborFinset z v).mpr (hsingle_z1 i v hvi hv1 hnv2).symm
          · have hnv1 : ¬ G.Adj v s1 := fun h => hDbl v ⟨i, hvi⟩ h hv2
            exact (G.mem_neighborFinset z v).mpr (hsingle_z2 i v hvi hv2 hnv1).symm
        have hU_sub : Finset.univ.biUnion fib ⊆ G.neighborFinset z := fun w hw => by
          obtain ⟨i, hi, hwi⟩ := mem_biUnion.mp hw
          exact hall_z i w hwi
        have hU_card : (Finset.univ.biUnion fib).card = 9 := by
          rw [card_biUnion (fun i _ j _ hij => hfib_disj i j hij)]
          exact hsum
        have hle : 9 ≤ (G.neighborFinset z).card := by
          have := card_le_card hU_sub
          rw [hU_card] at this
          exact this
        rw [G.card_neighborFinset_eq_degree] at hle
        omega

/-! ### Small fiber-domination helpers for the `k = 2`, `n = 13` engine -/

/-- A fiber of size `≤ 4`: every vertex is adjacent to `s1`, `s2`, or `z`. -/
private lemma delZ_s4_dom3_le4 (G : SimpleGraph V) [DecidableRel G.Adj]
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

/-- A fiber of size exactly `3`: every vertex is adjacent to `s1` or `s2`. -/
private lemma delZ_s4_dom2_3 (G : SimpleGraph V) [DecidableRel G.Adj]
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

/-- A fiber of size `3`: `v ~ s1` and `¬ v ~ s2` forces `v ~ z`. -/
private lemma delZ_s4_single_z3 (G : SimpleGraph V) [DecidableRel G.Adj]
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

/-- A fiber of size `3`: `v ~ s2` and `¬ v ~ s1` forces `v ~ z`. -/
private lemma delZ_s4_single_z3' (G : SimpleGraph V) [DecidableRel G.Adj]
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

/-- A fiber of size `≤ 5`: a vertex avoiding `s1`, `s2`, `z` is adjacent to every other
fiber vertex. -/
private lemma delZ_s4_bad_univ5 (G : SimpleGraph V) [DecidableRel G.Adj]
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

/-- A fiber of size `≤ 4`: `v ~ s1` with `¬ v ~ s2` and `¬ v ~ z` makes `v` adjacent to
every other fiber vertex. -/
private lemma delZ_s4_single_univ4 (G : SimpleGraph V) [DecidableRel G.Adj]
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

/-- A fiber of size `≤ 4`: `v ~ s2` with `¬ v ~ s1` and `¬ v ~ z` makes `v` adjacent to
every other fiber vertex. -/
private lemma delZ_s4_single_univ4' (G : SimpleGraph V) [DecidableRel G.Adj]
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

/-- A fiber of size `≤ 4`: a vertex avoiding `s1` and `s2` is adjacent to every other
fiber vertex. -/
private lemma delZ_s4_univ4_z (G : SimpleGraph V) [DecidableRel G.Adj]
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

/-! ### `k = 2` closure for `n = 13` -/

/-- For `s = 4`, `k = |S| = 2`, `n = 13`: the feasible fiber multisets are `(2,3,5)`,
`(2,4,4)` and `(3,3,4)`.
* `(2,4,4)`: the full size-2 fiber gives the CDS `{a, z, s₁, s₂}` (domination of the two
  size-4 fibers by `dom3_le4`).
* `(2,3,5)`: one size-5 fiber needs a *good* vertex `g` (adjacent to `z/s₁/s₂`, which must
  exist by connectivity) giving the CDS `{a, z, s₁, s₂, g}`; a bad vertex of that fiber
  (avoiding `z, s₁, s₂`) is universal, hence dominated by `g`.
* `(3,3,4)`: the two size-3 fibers are `{s₁,s₂}`-dominated; the size-4 fiber is
  `{z,s₁,s₂}`-dominated. Connectivity of `{z,s₁,s₂}` is repaired either via `s₁~s₂` with a
  bridge, or (when `¬s₁~s₂`) via a double vertex `d ~ s₁, s₂` (which must exist, else the
  six size-3 vertices all hit `z`, forcing `deg z ≥ 6`). -/
lemma delZ_s4_k2_n13_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hLs : Ls G < 8)
    (hn13 : Fintype.card V = 13)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) : False := by
  classical
  obtain ⟨s1, s2, hs12, hS_eq⟩ := Finset.card_eq_two.mp hS2
  have hs1S : s1 ∈ S := by rw [hS_eq]; exact mem_insert_self _ _
  have hs2S : s2 ∈ S := by rw [hS_eq]; exact mem_insert_of_mem (mem_singleton_self _)
  have hs1z : s1 ≠ z := fun h => hzS (h ▸ hs1S)
  have hs2z : s2 ≠ z := fun h => hzS (h ▸ hs2S)
  let fib : Fin 3 → Finset V := cutFiberDelZ z S f
  have hfib_disj : ∀ i j : Fin 3, i ≠ j → Disjoint (fib i) (fib j) := fun i j hij =>
    Finset.disjoint_left.mpr fun w hwi hwj => by
      obtain ⟨h1, hf1⟩ := (mem_filter.mp hwi).2
      obtain ⟨h2, hf2⟩ := (mem_filter.mp hwj).2
      exact hij (hf1.symm.trans hf2)
  have hsum : ∑ i : Fin 3, (fib i).card = 10 := by
    have h := cutFiberDelZ_sum_card z S f hzS
    have h10 : Fintype.card V - 1 - S.card = 10 := by omega
    simpa [fib] using h.trans h10
  have hfib_ge2 : ∀ i : Fin 3, 2 ≤ (fib i).card := fun i => by
    have hlb := cutFiberDelZ_lb_s4 G z S hrest hzS f hf hno hS2 i
    omega
  have hfib_eq2_z : ∀ i : Fin 3, (fib i).card = 2 → fib i ⊆ G.neighborFinset z := fun i h2 w hwi => by
    obtain ⟨hw, hfw⟩ := (mem_filter.mp hwi).2
    rw [G.mem_neighborFinset]
    by_contra hnz
    have hdeg := hrest w hw.1; rw [← G.card_neighborFinset_eq_degree] at hdeg
    have hsub : G.neighborFinset w ⊆ (fib i).erase w ∪ S := fun x hx => by
      have hadj := (G.mem_neighborFinset w x).mp hx
      by_cases hxz : x = z
      · exact absurd (hxz ▸ hadj).symm hnz
      · by_cases hxS : x ∈ S
        · exact mem_union_right _ hxS
        · exact mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm,
            mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨w, hw⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfw⟩⟩)
    have := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_erase_of_mem hwi] at this
    omega
  let small : Finset (Fin 3) := Finset.univ.filter fun i => (fib i).card = 2
  have hsmall_le1 : small.card ≤ 1 := by
    by_contra h
    have hsmall_ge2 : 2 ≤ small.card := by omega
    have hU_sub : small.biUnion fib ⊆ G.neighborFinset z := fun w hw => by
      obtain ⟨i, hi, hwi⟩ := mem_biUnion.mp hw
      exact hfib_eq2_z i (mem_filter.mp hi).2 hwi
    have hU_card : (small.biUnion fib).card = 2 * small.card := by
      rw [card_biUnion (fun i _ j _ hij => hfib_disj i j hij)]
      calc ∑ i ∈ small, (fib i).card = ∑ _i ∈ small, (2 : ℕ) :=
            sum_congr rfl fun i hi => (mem_filter.mp hi).2
        _ = 2 * small.card := by simp [mul_comm]
    have := card_le_card hU_sub
    rw [hU_card, G.card_neighborFinset_eq_degree] at this
    omega
  have hcds : ∀ (D : Finset V), D.card ≤ 5 → IsConnectedSet G D → IsDomSet G D → False :=
    fun D hc hco hdo => delZ_s4_cds_contra G hLs (by omega : 11 ≤ Fintype.card V) D (by omega) hco hdo
  have hclosed : ∀ i : Fin 3, ∀ v ∈ fib i, ∀ w, G.Adj v w → w ∈ fib i ∨ w ∈ S ∨ w = z :=
    fun i => cutFiberDelZ_closed G z S f hno i
  have hzF : ∀ i : Fin 3, z ∉ fib i := fun i => cutFiberDelZ_not_mem_z z S f i
  have hs1F : ∀ i : Fin 3, s1 ∉ fib i := fun i => Finset.disjoint_right.mp (cutFiberDelZ_disjoint_S z S f i) hs1S
  have hs2F : ∀ i : Fin 3, s2 ∉ fib i := fun i => Finset.disjoint_right.mp (cutFiberDelZ_disjoint_S z S f i) hs2S
  have hz_has_nbr : ∃ w : V, G.Adj z w := by
    obtain ⟨p⟩ := hConn z s1
    cases p with
    | nil => exact absurd rfl hs1z.symm
    | cons hzw _ => exact ⟨_, hzw⟩
  by_cases hsmall_ne : small.Nonempty
  · -- `(2,3,5)` or `(2,4,4)`: a size-2 fiber is full.
    have hsmall_card1 : small.card = 1 := by
      have hpos := Finset.card_pos.mpr hsmall_ne
      omega
    obtain ⟨i0, hsmall_eq⟩ := Finset.card_eq_one.mp hsmall_card1
    have hi0_mem : i0 ∈ small := by rw [hsmall_eq]; exact mem_singleton_self i0
    have hfib_i0_2 : (fib i0).card = 2 := (mem_filter.mp hi0_mem).2
    obtain ⟨a, b, hab, hfib_i0_eq⟩ := Finset.card_eq_two.mp hfib_i0_2
    have ha_mem : a ∈ fib i0 := by rw [hfib_i0_eq]; exact mem_insert_self _ _
    have hb_mem : b ∈ fib i0 := by rw [hfib_i0_eq]; exact mem_insert_of_mem (mem_singleton_self _)
    have ha_z : G.Adj a z := ((G.mem_neighborFinset z a).mp (hfib_eq2_z i0 hfib_i0_2 ha_mem)).symm
    have hb_z : G.Adj b z := ((G.mem_neighborFinset z b).mp (hfib_eq2_z i0 hfib_i0_2 hb_mem)).symm
    have ha_nz : a ≠ z := by
      obtain ⟨⟨hz', _⟩, _⟩ := (mem_filter.mp ha_mem).2; exact hz'
    have ha_closed : ∀ w, G.Adj a w → w = b ∨ w = s1 ∨ w = s2 ∨ w = z := fun w hadj => by
      have hc := cutFiberDelZ_closed G z S f hno i0 a ha_mem w hadj
      rcases hc with hfib' | hS | hz
      · have hw : w ∈ ({a, b} : Finset V) := by rw [← hfib_i0_eq]; exact hfib'
        rw [mem_insert, mem_singleton] at hw
        rcases hw with hwa | hwb
        · exact False.elim (G.irrefl (hwa ▸ hadj))
        · exact Or.inl hwb
      · have hwS : w ∈ ({s1, s2} : Finset V) := by rw [hS_eq] at hS; exact hS
        rw [mem_insert, mem_singleton] at hwS
        rcases hwS with hw1 | hw2
        · exact Or.inr (Or.inl hw1)
        · exact Or.inr (Or.inr (Or.inl hw2))
      · exact Or.inr (Or.inr (Or.inr hz))
    have ha_s1 : G.Adj a s1 := by
      by_contra hna
      have hsub : G.neighborFinset a ⊆ ({b, s2, z} : Finset V) := fun w hw => by
        have hadj := (G.mem_neighborFinset a w).mp hw
        rcases ha_closed w hadj with hb | h1 | h2 | hz
        · rw [hb]; exact mem_insert_self b _
        · exact False.elim (hna (h1 ▸ hadj))
        · rw [h2]; exact mem_insert_of_mem (mem_insert_self s2 _)
        · rw [hz]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z))
      have hle := card_le_card hsub
      have h3 : ({b, s2, z} : Finset V).card ≤ 3 := by
        have c1 := card_insert_le b (insert s2 ({z} : Finset V))
        have c2 := card_insert_le s2 ({z} : Finset V)
        rw [card_singleton] at c2; omega
      have hdeg : 4 ≤ (G.neighborFinset a).card := by
        rw [G.card_neighborFinset_eq_degree]; exact hrest a ha_nz
      omega
    have ha_s2 : G.Adj a s2 := by
      by_contra hna
      have hsub : G.neighborFinset a ⊆ ({b, s1, z} : Finset V) := fun w hw => by
        have hadj := (G.mem_neighborFinset a w).mp hw
        rcases ha_closed w hadj with hb | h1 | h2 | hz
        · rw [hb]; exact mem_insert_self b _
        · rw [h1]; exact mem_insert_of_mem (mem_insert_self s1 _)
        · exact False.elim (hna (h2 ▸ hadj))
        · rw [hz]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z))
      have hle := card_le_card hsub
      have h3 : ({b, s1, z} : Finset V).card ≤ 3 := by
        have c1 := card_insert_le b (insert s1 ({z} : Finset V))
        have c2 := card_insert_le s1 ({z} : Finset V)
        rw [card_singleton] at c2; omega
      have hdeg : 4 ≤ (G.neighborFinset a).card := by
        rw [G.card_neighborFinset_eq_degree]; exact hrest a ha_nz
      omega
    have herase_card : (Finset.univ.erase i0).card = 2 := by
      rw [Finset.card_erase_of_mem (mem_univ i0), card_univ, Fintype.card_fin]
    obtain ⟨j, k, hjk, herase_eq⟩ := Finset.card_eq_two.mp herase_card
    have hj_er : j ∈ Finset.univ.erase i0 := by rw [herase_eq]; exact mem_insert_self _ _
    have hk_er : k ∈ Finset.univ.erase i0 := by rw [herase_eq]; exact mem_insert_of_mem (mem_singleton_self _)
    have hj_ne : j ≠ i0 := (Finset.mem_erase.mp hj_er).1
    have hk_ne : k ≠ i0 := (Finset.mem_erase.mp hk_er).1
    have hj_nsm : j ∉ small := fun h => by rw [hsmall_eq] at h; exact hj_ne (Finset.mem_singleton.mp h)
    have hk_nsm : k ∉ small := fun h => by rw [hsmall_eq] at h; exact hk_ne (Finset.mem_singleton.mp h)
    have hfj_ge3 : 3 ≤ (fib j).card := by
      have hne2 : (fib j).card ≠ 2 := fun h => hj_nsm (mem_filter.mpr ⟨mem_univ j, h⟩)
      have := hfib_ge2 j; omega
    have hfk_ge3 : 3 ≤ (fib k).card := by
      have hne2 : (fib k).card ≠ 2 := fun h => hk_nsm (mem_filter.mpr ⟨mem_univ k, h⟩)
      have := hfib_ge2 k; omega
    have hsum' : (fib i0).card + (fib j).card + (fib k).card = 10 := by
      have h1 := Finset.add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i0)
      rw [herase_eq] at h1
      have h2 : ∑ t ∈ ({j, k} : Finset (Fin 3)), (fib t).card = (fib j).card + (fib k).card := by
        rw [Finset.sum_insert (by rw [Finset.mem_singleton]; exact hjk)]
        simp
      rw [h2, hsum] at h1
      omega
    have hjk_sum : (fib j).card + (fib k).card = 8 := by omega
    by_cases hjk4 : (fib j).card ≤ 4 ∧ (fib k).card ≤ 4
    · -- `(4,4)`: `D = {a, z, s1, s2}`.
      let D : Finset V := insert s2 (insert s1 (insert z ({a} : Finset V)))
      have hD_card : D.card ≤ 5 := by
        dsimp only [D]
        have c1 := card_insert_le s2 (insert s1 (insert z ({a} : Finset V)))
        have c2 := card_insert_le s1 (insert z ({a} : Finset V))
        have c3 := card_insert_le z ({a} : Finset V)
        rw [card_singleton] at c3; omega
      have hD_conn : IsConnectedSet G D := by
        have h0 : IsConnectedSet G ({a} : Finset V) := isConnectedSet_singleton G a
        have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self a) ha_z.symm
        have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self a)) ha_s1.symm
        exact isConnectedSet_insert_of_adj G h2 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self a))) ha_s2.symm
      have hD_dom : IsDomSet G D := by
        intro v
        by_cases hva : v = a
        · exact ⟨a, by simp [D], by rw [hva]; exact mem_insert_self a (G.neighborFinset a)⟩
        · by_cases hvb : v = b
          · exact ⟨z, by simp [D], by rw [hvb]; exact mem_insert_of_mem ((G.mem_neighborFinset b z).mpr hb_z)⟩
          · by_cases hv1 : v = s1
            · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
            · by_cases hv2 : v = s2
              · exact ⟨s2, by simp [D], by rw [hv2]; exact mem_insert_self s2 (G.neighborFinset s2)⟩
              · by_cases hvz : v = z
                · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
                · have hvnS : v ∉ S := by
                    intro hvS
                    rw [hS_eq] at hvS
                    rcases Finset.mem_insert.mp hvS with rfl | hx2
                    · exact hv1 rfl
                    · exact hv2 (Finset.mem_singleton.mp hx2)
                  have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvnS⟩
                  let t : Fin 3 := f ⟨v, hvn⟩
                  have hvt : v ∈ fib t := by
                    dsimp only [fib, cutFiberDelZ]
                    refine mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
                  by_cases ht0 : t = i0
                  · have hvab : v ∈ ({a, b} : Finset V) := by rw [← hfib_i0_eq]; exact (ht0 ▸ hvt)
                    rw [mem_insert, mem_singleton] at hvab
                    rcases hvab with hva' | hvb'
                    · exact False.elim (hva hva')
                    · exact False.elim (hvb hvb')
                  · have htjk : t = j ∨ t = k := by
                      have hter : t ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨ht0, mem_univ t⟩
                      rw [herase_eq] at hter
                      rw [mem_insert, mem_singleton] at hter
                      exact hter
                    rcases htjk with htj | htk
                    · have hdom := delZ_s4_dom3_le4 G z hrest s1 s2 S hS_eq (fib j) hjk4.1 (hzF j) (hclosed j) v (htj ▸ hvt)
                      rcases hdom with hvs1 | hvs2 | hvz'
                      · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                      · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                      · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                    · have hdom := delZ_s4_dom3_le4 G z hrest s1 s2 S hS_eq (fib k) hjk4.2 (hzF k) (hclosed k) v (htk ▸ hvt)
                      rcases hdom with hvs1 | hvs2 | hvz'
                      · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                      · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                      · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
      exact hcds D hD_card hD_conn hD_dom
    · -- `(3,5)` or `(5,3)`: one of `j, k` has size 5.
      have hjk5 : (fib j).card = 5 ∨ (fib k).card = 5 := by
        have hjle5 : (fib j).card ≤ 5 := by omega
        have hkle5 : (fib k).card ≤ 5 := by omega
        omega
      rcases hjk5 with hj5 | hk5
      · -- `fib j` size 5, `fib k` size 3.
        have hk_le4 : (fib k).card ≤ 4 := by omega
        have hj_le5 : (fib j).card ≤ 5 := by omega
        have hjn : (fib j).Nonempty := Finset.card_pos.mp (by omega : 0 < (fib j).card)
        obtain ⟨x, hx⟩ := hjn
        obtain ⟨g, hg, b', hb', hgb'⟩ := exists_edge_leaving_finset_s4 G hConn (fib j) hx (hzF j)
        have hgood_g : G.Adj g s1 ∨ G.Adj g s2 ∨ G.Adj g z := by
          have hc := hclosed j g hg b' hgb'
          rcases hc with hF | hS | hz
          · exact False.elim (hb' hF)
          · rw [hS_eq] at hS
            rcases Finset.mem_insert.mp hS with h1 | h2
            · exact Or.inl (h1 ▸ hgb')
            · have h2' : b' = s2 := Finset.mem_singleton.mp h2
              exact Or.inr (Or.inl (h2' ▸ hgb'))
          · exact Or.inr (Or.inr (hz ▸ hgb'))
        let D : Finset V := insert g (insert s2 (insert s1 (insert z ({a} : Finset V))))
        have hD_card : D.card ≤ 5 := by
          dsimp only [D]
          have c1 := card_insert_le g (insert s2 (insert s1 (insert z ({a} : Finset V))))
          have c2 := card_insert_le s2 (insert s1 (insert z ({a} : Finset V)))
          have c3 := card_insert_le s1 (insert z ({a} : Finset V))
          have c4 := card_insert_le z ({a} : Finset V)
          rw [card_singleton] at c4; omega
        have hD_conn : IsConnectedSet G D := by
          have h0 : IsConnectedSet G ({a} : Finset V) := isConnectedSet_singleton G a
          have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self a) ha_z.symm
          have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self a)) ha_s1.symm
          have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self a))) ha_s2.symm
          rcases hgood_g with hgs1 | hgs2 | hgz
          · exact isConnectedSet_insert_of_adj G h3 (mem_insert_of_mem (mem_insert_self s1 (insert z ({a} : Finset V)))) hgs1
          · exact isConnectedSet_insert_of_adj G h3 (mem_insert_self s2 (insert s1 (insert z ({a} : Finset V)))) hgs2
          · exact isConnectedSet_insert_of_adj G h3 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self z ({a} : Finset V)))) hgz
        have hD_dom : IsDomSet G D := by
          intro v
          by_cases hva : v = a
          · exact ⟨a, by simp [D], by rw [hva]; exact mem_insert_self a (G.neighborFinset a)⟩
          · by_cases hvb : v = b
            · exact ⟨z, by simp [D], by rw [hvb]; exact mem_insert_of_mem ((G.mem_neighborFinset b z).mpr hb_z)⟩
            · by_cases hv1 : v = s1
              · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
              · by_cases hv2 : v = s2
                · exact ⟨s2, by simp [D], by rw [hv2]; exact mem_insert_self s2 (G.neighborFinset s2)⟩
                · by_cases hvz : v = z
                  · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
                  · have hvnS : v ∉ S := by
                      intro hvS
                      rw [hS_eq] at hvS
                      rcases Finset.mem_insert.mp hvS with rfl | hx2
                      · exact hv1 rfl
                      · exact hv2 (Finset.mem_singleton.mp hx2)
                    have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvnS⟩
                    let t : Fin 3 := f ⟨v, hvn⟩
                    have hvt : v ∈ fib t := by
                      dsimp only [fib, cutFiberDelZ]
                      refine mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
                    by_cases ht0 : t = i0
                    · have hvab : v ∈ ({a, b} : Finset V) := by rw [← hfib_i0_eq]; exact (ht0 ▸ hvt)
                      rw [mem_insert, mem_singleton] at hvab
                      rcases hvab with hva' | hvb'
                      · exact False.elim (hva hva')
                      · exact False.elim (hvb hvb')
                    · have htjk : t = j ∨ t = k := by
                        have hter : t ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨ht0, mem_univ t⟩
                        rw [herase_eq] at hter
                        rw [mem_insert, mem_singleton] at hter
                        exact hter
                      rcases htjk with htj | htk
                      · have hvj : v ∈ fib j := htj ▸ hvt
                        by_cases hvg : v = g
                        · exact ⟨g, by simp [D], by rw [hvg]; exact mem_insert_self g (G.neighborFinset g)⟩
                        · have hdom : G.Adj v z ∨ G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v g := by
                            by_contra hmiss; push Not at hmiss
                            have hvg' := delZ_s4_bad_univ5 G z hrest s1 s2 S hS_eq (fib j) hj_le5 (hzF j) (hclosed j) v g hvj hg hvg hmiss.2.1 hmiss.2.2.1 hmiss.1
                            exact hmiss.2.2.2 hvg'
                          rcases hdom with hvz' | hvs1 | hvs2 | hvg'
                          · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                          · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                          · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                          · exact ⟨g, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v g).mpr hvg')⟩
                      · have hdom := delZ_s4_dom3_le4 G z hrest s1 s2 S hS_eq (fib k) hk_le4 (hzF k) (hclosed k) v (htk ▸ hvt)
                        rcases hdom with hvs1 | hvs2 | hvz'
                        · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                        · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                        · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
        exact hcds D hD_card hD_conn hD_dom
      · -- `fib k` size 5, `fib j` size 3. (symmetric)
        have hj_le4 : (fib j).card ≤ 4 := by omega
        have hk_le5 : (fib k).card ≤ 5 := by omega
        have hkn : (fib k).Nonempty := Finset.card_pos.mp (by omega : 0 < (fib k).card)
        obtain ⟨x, hx⟩ := hkn
        obtain ⟨g, hg, b', hb', hgb'⟩ := exists_edge_leaving_finset_s4 G hConn (fib k) hx (hzF k)
        have hgood_g : G.Adj g s1 ∨ G.Adj g s2 ∨ G.Adj g z := by
          have hc := hclosed k g hg b' hgb'
          rcases hc with hF | hS | hz
          · exact False.elim (hb' hF)
          · rw [hS_eq] at hS
            rcases Finset.mem_insert.mp hS with h1 | h2
            · exact Or.inl (h1 ▸ hgb')
            · have h2' : b' = s2 := Finset.mem_singleton.mp h2
              exact Or.inr (Or.inl (h2' ▸ hgb'))
          · exact Or.inr (Or.inr (hz ▸ hgb'))
        let D : Finset V := insert g (insert s2 (insert s1 (insert z ({a} : Finset V))))
        have hD_card : D.card ≤ 5 := by
          dsimp only [D]
          have c1 := card_insert_le g (insert s2 (insert s1 (insert z ({a} : Finset V))))
          have c2 := card_insert_le s2 (insert s1 (insert z ({a} : Finset V)))
          have c3 := card_insert_le s1 (insert z ({a} : Finset V))
          have c4 := card_insert_le z ({a} : Finset V)
          rw [card_singleton] at c4; omega
        have hD_conn : IsConnectedSet G D := by
          have h0 : IsConnectedSet G ({a} : Finset V) := isConnectedSet_singleton G a
          have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self a) ha_z.symm
          have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self a)) ha_s1.symm
          have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self a))) ha_s2.symm
          rcases hgood_g with hgs1 | hgs2 | hgz
          · exact isConnectedSet_insert_of_adj G h3 (mem_insert_of_mem (mem_insert_self s1 (insert z ({a} : Finset V)))) hgs1
          · exact isConnectedSet_insert_of_adj G h3 (mem_insert_self s2 (insert s1 (insert z ({a} : Finset V)))) hgs2
          · exact isConnectedSet_insert_of_adj G h3 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self z ({a} : Finset V)))) hgz
        have hD_dom : IsDomSet G D := by
          intro v
          by_cases hva : v = a
          · exact ⟨a, by simp [D], by rw [hva]; exact mem_insert_self a (G.neighborFinset a)⟩
          · by_cases hvb : v = b
            · exact ⟨z, by simp [D], by rw [hvb]; exact mem_insert_of_mem ((G.mem_neighborFinset b z).mpr hb_z)⟩
            · by_cases hv1 : v = s1
              · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
              · by_cases hv2 : v = s2
                · exact ⟨s2, by simp [D], by rw [hv2]; exact mem_insert_self s2 (G.neighborFinset s2)⟩
                · by_cases hvz : v = z
                  · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
                  · have hvnS : v ∉ S := by
                      intro hvS
                      rw [hS_eq] at hvS
                      rcases Finset.mem_insert.mp hvS with rfl | hx2
                      · exact hv1 rfl
                      · exact hv2 (Finset.mem_singleton.mp hx2)
                    have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvnS⟩
                    let t : Fin 3 := f ⟨v, hvn⟩
                    have hvt : v ∈ fib t := by
                      dsimp only [fib, cutFiberDelZ]
                      refine mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
                    by_cases ht0 : t = i0
                    · have hvab : v ∈ ({a, b} : Finset V) := by rw [← hfib_i0_eq]; exact (ht0 ▸ hvt)
                      rw [mem_insert, mem_singleton] at hvab
                      rcases hvab with hva' | hvb'
                      · exact False.elim (hva hva')
                      · exact False.elim (hvb hvb')
                    · have htjk : t = j ∨ t = k := by
                        have hter : t ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨ht0, mem_univ t⟩
                        rw [herase_eq] at hter
                        rw [mem_insert, mem_singleton] at hter
                        exact hter
                      rcases htjk with htj | htk
                      · have hdom := delZ_s4_dom3_le4 G z hrest s1 s2 S hS_eq (fib j) hj_le4 (hzF j) (hclosed j) v (htj ▸ hvt)
                        rcases hdom with hvs1 | hvs2 | hvz'
                        · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                        · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                        · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                      · have hvk : v ∈ fib k := htk ▸ hvt
                        by_cases hvg : v = g
                        · exact ⟨g, by simp [D], by rw [hvg]; exact mem_insert_self g (G.neighborFinset g)⟩
                        · have hdom : G.Adj v z ∨ G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v g := by
                            by_contra hmiss; push Not at hmiss
                            have hvg' := delZ_s4_bad_univ5 G z hrest s1 s2 S hS_eq (fib k) hk_le5 (hzF k) (hclosed k) v g hvk hg hvg hmiss.2.1 hmiss.2.2.1 hmiss.1
                            exact hmiss.2.2.2 hvg'
                          rcases hdom with hvz' | hvs1 | hvs2 | hvg'
                          · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                          · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                          · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                          · exact ⟨g, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v g).mpr hvg')⟩
        exact hcds D hD_card hD_conn hD_dom
  · -- `(3,3,4)`: no size-2 fiber.
    have hsmall_empty : small = ∅ := Finset.not_nonempty_iff_eq_empty.mp hsmall_ne
    have hfib_ge3 : ∀ i : Fin 3, 3 ≤ (fib i).card := fun i => by
      have hi : i ∉ small := by rw [hsmall_empty]; exact notMem_empty i
      have hne2 : (fib i).card ≠ 2 := fun h => hi (mem_filter.mpr ⟨mem_univ i, h⟩)
      have := hfib_ge2 i; omega
    have hle4_all : ∀ i : Fin 3, (fib i).card ≤ 4 := fun i => by
      by_contra hgt
      have hge5 : 5 ≤ (fib i).card := by omega
      have hsplit := Finset.add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i)
      have herase_ge : 6 ≤ ∑ t ∈ Finset.univ.erase i, (fib t).card := by
        have hc : (∑ _t ∈ Finset.univ.erase i, (3 : ℕ)) = 6 := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (mem_univ i), Finset.card_univ, Fintype.card_fin]; norm_num
        rw [← hc]
        exact Finset.sum_le_sum (fun t ht => hfib_ge3 t)
      have hsum_ge : 11 ≤ ∑ t : Fin 3, (fib t).card := by
        rw [← hsplit]
        omega
      rw [hsum] at hsum_ge
      omega
    have hsome4 : ∃ i : Fin 3, (fib i).card = 4 := by
      by_contra hno; push_neg at hno
      have hle3 : ∀ i : Fin 3, (fib i).card ≤ 3 := fun i => by
        have := hle4_all i
        have hi : (fib i).card ≠ 4 := hno i
        omega
      have hsumle : ∑ i : Fin 3, (fib i).card ≤ 9 := by
        have hc : (∑ _i : Fin 3, (3 : ℕ)) = 9 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num
        calc ∑ i : Fin 3, (fib i).card ≤ ∑ _i : Fin 3, (3 : ℕ) := Finset.sum_le_sum (fun i _ => hle3 i)
          _ = 9 := hc
      rw [hsum] at hsumle
      omega
    obtain ⟨i4, hi4_4⟩ := hsome4
    have herase4_card : (Finset.univ.erase i4).card = 2 := by
      rw [Finset.card_erase_of_mem (mem_univ i4), card_univ, Fintype.card_fin]
    obtain ⟨p, q, hpq, herase4_eq⟩ := Finset.card_eq_two.mp herase4_card
    have hp_er : p ∈ Finset.univ.erase i4 := by rw [herase4_eq]; exact mem_insert_self _ _
    have hq_er : q ∈ Finset.univ.erase i4 := by rw [herase4_eq]; exact mem_insert_of_mem (mem_singleton_self _)
    have hp_ne : p ≠ i4 := (Finset.mem_erase.mp hp_er).1
    have hq_ne : q ≠ i4 := (Finset.mem_erase.mp hq_er).1
    have hsum44 : (fib i4).card + (fib p).card + (fib q).card = 10 := by
      have h1 := Finset.add_sum_erase Finset.univ (fun t => (fib t).card) (mem_univ i4)
      rw [herase4_eq] at h1
      have h2 : ∑ t ∈ ({p, q} : Finset (Fin 3)), (fib t).card = (fib p).card + (fib q).card := by
        rw [Finset.sum_insert (by rw [Finset.mem_singleton]; exact hpq)]
        simp
      rw [h2, hsum] at h1
      omega
    have hp3 : (fib p).card = 3 := by
      have hpge : 3 ≤ (fib p).card := hfib_ge3 p
      have hqge : 3 ≤ (fib q).card := hfib_ge3 q
      have hple : (fib p).card ≤ 4 := hle4_all p
      have hqle : (fib q).card ≤ 4 := hle4_all q
      omega
    have hq3 : (fib q).card = 3 := by
      have hpge : 3 ≤ (fib p).card := hfib_ge3 p
      have hqge : 3 ≤ (fib q).card := hfib_ge3 q
      have hple : (fib p).card ≤ 4 := hle4_all p
      have hqle : (fib q).card ≤ 4 := hle4_all q
      omega
    have hi4_le4 : (fib i4).card ≤ 4 := hle4_all i4
    have hdom2_p : ∀ v ∈ fib p, G.Adj v s1 ∨ G.Adj v s2 := fun v hv =>
      delZ_s4_dom2_3 G z hrest s1 s2 S hS_eq (fib p) hp3 (hzF p) (hclosed p) v hv
    have hdom2_q : ∀ v ∈ fib q, G.Adj v s1 ∨ G.Adj v s2 := fun v hv =>
      delZ_s4_dom2_3 G z hrest s1 s2 S hS_eq (fib q) hq3 (hzF q) (hclosed q) v hv
    have hdom3_i4 : ∀ v ∈ fib i4, G.Adj v s1 ∨ G.Adj v s2 ∨ G.Adj v z := fun v hv =>
      delZ_s4_dom3_le4 G z hrest s1 s2 S hS_eq (fib i4) hi4_le4 (hzF i4) (hclosed i4) v hv
    have hsingle_z_p1 : ∀ v ∈ fib p, G.Adj v s1 → ¬ G.Adj v s2 → G.Adj v z := fun v hv h1 h2 =>
      delZ_s4_single_z3 G z hrest s1 s2 S hS_eq (fib p) hp3 (hzF p) (hclosed p) v hv h1 h2
    have hsingle_z_p2 : ∀ v ∈ fib p, G.Adj v s2 → ¬ G.Adj v s1 → G.Adj v z := fun v hv h1 h2 =>
      delZ_s4_single_z3' G z hrest s1 s2 S hS_eq (fib p) hp3 (hzF p) (hclosed p) v hv h1 h2
    have hsingle_z_q1 : ∀ v ∈ fib q, G.Adj v s1 → ¬ G.Adj v s2 → G.Adj v z := fun v hv h1 h2 =>
      delZ_s4_single_z3 G z hrest s1 s2 S hS_eq (fib q) hq3 (hzF q) (hclosed q) v hv h1 h2
    have hsingle_z_q2 : ∀ v ∈ fib q, G.Adj v s2 → ¬ G.Adj v s1 → G.Adj v z := fun v hv h1 h2 =>
      delZ_s4_single_z3' G z hrest s1 s2 S hS_eq (fib q) hq3 (hzF q) (hclosed q) v hv h1 h2
    have hdom3_p_s1z : ∀ v ∈ fib p, G.Adj v s1 ∨ G.Adj v z := fun v hv => by
      have h12 := hdom2_p v hv
      rcases h12 with h1 | h2
      · exact Or.inl h1
      · by_cases h1' : G.Adj v s1
        · exact Or.inl h1'
        · exact Or.inr (hsingle_z_p2 v hv h2 h1')
    have hdom3_p_s2z : ∀ v ∈ fib p, G.Adj v s2 ∨ G.Adj v z := fun v hv => by
      have h12 := hdom2_p v hv
      rcases h12 with h1 | h2
      · by_cases h2' : G.Adj v s2
        · exact Or.inl h2'
        · exact Or.inr (hsingle_z_p1 v hv h1 h2')
      · exact Or.inl h2
    have hdom3_q_s1z : ∀ v ∈ fib q, G.Adj v s1 ∨ G.Adj v z := fun v hv => by
      have h12 := hdom2_q v hv
      rcases h12 with h1 | h2
      · exact Or.inl h1
      · by_cases h1' : G.Adj v s1
        · exact Or.inl h1'
        · exact Or.inr (hsingle_z_q2 v hv h2 h1')
    have hdom3_q_s2z : ∀ v ∈ fib q, G.Adj v s2 ∨ G.Adj v z := fun v hv => by
      have h12 := hdom2_q v hv
      rcases h12 with h1 | h2
      · by_cases h2' : G.Adj v s2
        · exact Or.inl h2'
        · exact Or.inr (hsingle_z_q1 v hv h1 h2')
      · exact Or.inl h2
    by_cases hs12 : G.Adj s1 s2
    · -- `s1 ~ s2`.
      by_cases hz12 : G.Adj z s1 ∨ G.Adj z s2
      · -- `D = {z, s1, s2}`.
        let D : Finset V := insert s2 (insert s1 ({z} : Finset V))
        have hD_card : D.card ≤ 5 := by
          dsimp only [D]
          have c1 := card_insert_le s2 (insert s1 ({z} : Finset V))
          have c2 := card_insert_le s1 ({z} : Finset V)
          rw [card_singleton] at c2; omega
        have hD_conn : IsConnectedSet G D := by
          rcases hz12 with hz1 | hz2
          · have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
            have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z) hz1.symm
            exact isConnectedSet_insert_of_adj G h1 (mem_insert_self s1 ({z} : Finset V)) hs12.symm
          · have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
            have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z) hz2.symm
            have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self s2 ({z} : Finset V)) hs12
            rw [Finset.insert_comm s1 s2 ({z} : Finset V)] at h2
            exact h2
        have hD_dom : IsDomSet G D := by
          intro v
          by_cases hvz : v = z
          · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
          · by_cases hv1 : v = s1
            · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
            · by_cases hv2 : v = s2
              · exact ⟨s2, by simp [D], by rw [hv2]; exact mem_insert_self s2 (G.neighborFinset s2)⟩
              · have hvS : v ∉ S := by
                  intro h
                  rw [hS_eq] at h
                  rcases Finset.mem_insert.mp h with rfl | hx2
                  · exact hv1 rfl
                  · exact hv2 (Finset.mem_singleton.mp hx2)
                have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvS⟩
                let i : Fin 3 := f ⟨v, hvn⟩
                have hvi : v ∈ fib i := by dsimp only [fib, cutFiberDelZ]; refine mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
                by_cases hi4 : i = i4
                · rcases hdom3_i4 v (hi4 ▸ hvi) with hvs1 | hvs2 | hvz'
                  · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                  · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                  · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                · have hipq : i = p ∨ i = q := by
                    have her : i ∈ Finset.univ.erase i4 := Finset.mem_erase.mpr ⟨hi4, mem_univ i⟩
                    rw [herase4_eq] at her
                    rw [mem_insert, mem_singleton] at her
                    exact her
                  rcases hipq with hp' | hq'
                  · rcases hdom2_p v (hp' ▸ hvi) with hvs1 | hvs2
                    · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                    · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                  · rcases hdom2_q v (hq' ▸ hvi) with hvs1 | hvs2
                    · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                    · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
        exact hcds D hD_card hD_conn hD_dom
      · -- `¬(z~s1 ∨ z~s2)`.
        push_neg at hz12
        by_cases hz_good : ∃ w : V, G.Adj z w ∧ (G.Adj w s1 ∨ G.Adj w s2)
        · -- `D = {z, w, s1, s2}`.
          obtain ⟨w, hzw, hw⟩ := hz_good
          let D : Finset V := insert s2 (insert s1 (insert w ({z} : Finset V)))
          have hD_card : D.card ≤ 5 := by
            dsimp only [D]
            have c1 := card_insert_le s2 (insert s1 (insert w ({z} : Finset V)))
            have c2 := card_insert_le s1 (insert w ({z} : Finset V))
            have c3 := card_insert_le w ({z} : Finset V)
            rw [card_singleton] at c3; omega
          have hD_conn : IsConnectedSet G D := by
            have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
            have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z) hzw.symm
            rcases hw with hw1 | hw2
            · have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self w ({z} : Finset V)) hw1.symm
              exact isConnectedSet_insert_of_adj G h2 (mem_insert_self s1 (insert w ({z} : Finset V))) hs12.symm
            · have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self w ({z} : Finset V)) hw2.symm
              have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self s2 (insert w ({z} : Finset V))) hs12
              rw [Finset.insert_comm s1 s2 (insert w ({z} : Finset V))] at h3
              exact h3
          have hD_dom : IsDomSet G D := by
            intro v
            by_cases hvz : v = z
            · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
            · by_cases hvw : v = w
              · exact ⟨w, by simp [D], by rw [hvw]; exact mem_insert_self w (G.neighborFinset w)⟩
              · by_cases hv1 : v = s1
                · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
                · by_cases hv2 : v = s2
                  · exact ⟨s2, by simp [D], by rw [hv2]; exact mem_insert_self s2 (G.neighborFinset s2)⟩
                  · have hvS : v ∉ S := by
                      intro h
                      rw [hS_eq] at h
                      rcases Finset.mem_insert.mp h with rfl | hx2
                      · exact hv1 rfl
                      · exact hv2 (Finset.mem_singleton.mp hx2)
                    have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvS⟩
                    let i : Fin 3 := f ⟨v, hvn⟩
                    have hvi : v ∈ fib i := by dsimp only [fib, cutFiberDelZ]; refine mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
                    by_cases hi4 : i = i4
                    · rcases hdom3_i4 v (hi4 ▸ hvi) with hvs1 | hvs2 | hvz'
                      · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                      · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                      · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                    · have hipq : i = p ∨ i = q := by
                        have her : i ∈ Finset.univ.erase i4 := Finset.mem_erase.mpr ⟨hi4, mem_univ i⟩
                        rw [herase4_eq] at her
                        rw [mem_insert, mem_singleton] at her
                        exact her
                      rcases hipq with hp' | hq'
                      · rcases hdom2_p v (hp' ▸ hvi) with hvs1 | hvs2
                        · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                        · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                      · rcases hdom2_q v (hq' ▸ hvi) with hvs1 | hvs2
                        · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                        · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
          exact hcds D hD_card hD_conn hD_dom
        · -- `z` has no good neighbor.
          push_neg at hz_good
          obtain ⟨u, hzu⟩ := hz_has_nbr
          have hun_bad : ¬ G.Adj u s1 ∧ ¬ G.Adj u s2 := hz_good u hzu
          have huz : u ≠ z := hzu.ne.symm
          have huS : u ∉ S := by
            intro h
            rw [hS_eq] at h
            rcases Finset.mem_insert.mp h with rfl | hx2
            · exact hz12.1 hzu
            · have hx2' : u = s2 := Finset.mem_singleton.mp hx2
              subst hx2'
              exact hz12.2 hzu
          have hun : u ≠ z ∧ u ∉ S := ⟨huz, huS⟩
          let iu : Fin 3 := f ⟨u, hun⟩
          have hui : u ∈ fib iu := by dsimp only [fib, cutFiberDelZ]; refine mem_filter.mpr ⟨mem_univ u, ⟨hun, rfl⟩⟩
          have hiu4 : iu = i4 := by
            by_cases h : iu = i4
            · exact h
            · have hipq : iu = p ∨ iu = q := by
                have her : iu ∈ Finset.univ.erase i4 := Finset.mem_erase.mpr ⟨h, mem_univ iu⟩
                rw [herase4_eq] at her
                rw [mem_insert, mem_singleton] at her
                exact her
              rcases hipq with hp' | hq'
              · have h12 := hdom2_p u (hp' ▸ hui)
                rcases h12 with h1 | h2
                · exact False.elim (hun_bad.1 h1)
                · exact False.elim (hun_bad.2 h2)
              · have h12 := hdom2_q u (hq' ▸ hui)
                rcases h12 with h1 | h2
                · exact False.elim (hun_bad.1 h1)
                · exact False.elim (hun_bad.2 h2)
          have hui4 : u ∈ fib i4 := hiu4 ▸ hui
          have hz_nbr_i4 : ∀ w, G.Adj z w → w ∈ fib i4 := fun w hzw => by
            have hw_bad : ¬ G.Adj w s1 ∧ ¬ G.Adj w s2 := hz_good w hzw
            have hwz : w ≠ z := hzw.ne.symm
            have hwS : w ∉ S := by
              intro hS'
              rw [hS_eq] at hS'
              rcases Finset.mem_insert.mp hS' with h1 | h2
              · exact hz12.1 (h1 ▸ hzw)
              · have h2' : w = s2 := Finset.mem_singleton.mp h2
                exact hz12.2 (h2' ▸ hzw)
            have hwn : w ≠ z ∧ w ∉ S := ⟨hwz, hwS⟩
            let iw : Fin 3 := f ⟨w, hwn⟩
            have hwi : w ∈ fib iw := by dsimp only [fib, cutFiberDelZ]; refine mem_filter.mpr ⟨mem_univ w, ⟨hwn, rfl⟩⟩
            by_cases hiw4 : iw = i4
            · exact hiw4 ▸ hwi
            · have hipq : iw = p ∨ iw = q := by
                have her : iw ∈ Finset.univ.erase i4 := Finset.mem_erase.mpr ⟨hiw4, mem_univ iw⟩
                rw [herase4_eq] at her
                rw [mem_insert, mem_singleton] at her
                exact her
              rcases hipq with hp' | hq'
              · have h12 := hdom2_p w (hp' ▸ hwi)
                rcases h12 with h1 | h2
                · exact False.elim (hw_bad.1 h1)
                · exact False.elim (hw_bad.2 h2)
              · have h12 := hdom2_q w (hq' ▸ hwi)
                rcases h12 with h1 | h2
                · exact False.elim (hw_bad.1 h1)
                · exact False.elim (hw_bad.2 h2)
          have hgood_i4 : ∃ g ∈ fib i4, G.Adj g s1 ∨ G.Adj g s2 := by
            by_contra hno; push_neg at hno
            have hclosed_zF4 : ∀ v ∈ insert z (fib i4), ∀ w, G.Adj v w → w ∈ insert z (fib i4) := by
              intro v hv w hadj
              rw [mem_insert] at hv
              rcases hv with hvz | hvF
              · exact mem_insert_of_mem (hz_nbr_i4 w (hvz ▸ hadj))
              · have hvb : ¬ G.Adj v s1 ∧ ¬ G.Adj v s2 := hno v hvF
                have hc := hclosed i4 v hvF w hadj
                rcases hc with hF | hS | hz
                · exact mem_insert_of_mem hF
                · rw [hS_eq] at hS
                  rcases Finset.mem_insert.mp hS with h1 | h2
                  · exact False.elim (hvb.1 (h1 ▸ hadj))
                  · have h2' : w = s2 := Finset.mem_singleton.mp h2
                    exact False.elim (hvb.2 (h2' ▸ hadj))
                · exact hz ▸ mem_insert_self z (fib i4)
            have hx := exists_edge_leaving_finset_s4 G hConn (insert z (fib i4) : Finset V)
              (by simp : z ∈ insert z (fib i4))
              (by simp [hs1z, hs1F i4] : s1 ∉ insert z (fib i4))
            obtain ⟨a, ha, b', hb', hab'⟩ := hx
            exact hb' (hclosed_zF4 a ha b' hab')
          obtain ⟨g, hgi4, hggood⟩ := hgood_i4
          let D : Finset V := insert s2 (insert s1 (insert g (insert u ({z} : Finset V))))
          have hD_card : D.card ≤ 5 := by
            dsimp only [D]
            have c1 := card_insert_le s2 (insert s1 (insert g (insert u ({z} : Finset V))))
            have c2 := card_insert_le s1 (insert g (insert u ({z} : Finset V)))
            have c3 := card_insert_le g (insert u ({z} : Finset V))
            have c4 := card_insert_le u ({z} : Finset V)
            rw [card_singleton] at c4; omega
          have hD_conn : IsConnectedSet G D := by
            have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
            have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z) hzu.symm
            have hug_ne : u ≠ g := by
              intro h
              rcases hggood with hgs1 | hgs2
              · exact hun_bad.1 (h.symm ▸ hgs1)
              · exact hun_bad.2 (h.symm ▸ hgs2)
            have hug : G.Adj u g := delZ_s4_univ4_z G z hrest s1 s2 S hS_eq (fib i4) hi4_le4 (hzF i4) (hclosed i4) u g hui4 hgi4 hug_ne hun_bad.1 hun_bad.2
            have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self u ({z} : Finset V)) hug.symm
            rcases hggood with hgs1 | hgs2
            · have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self g (insert u ({z} : Finset V))) hgs1.symm
              exact isConnectedSet_insert_of_adj G h3 (mem_insert_self s1 (insert g (insert u ({z} : Finset V)))) hs12.symm
            · have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self g (insert u ({z} : Finset V))) hgs2.symm
              have h4 := isConnectedSet_insert_of_adj G h3 (mem_insert_self s2 (insert g (insert u ({z} : Finset V)))) hs12
              rw [Finset.insert_comm s1 s2 (insert g (insert u ({z} : Finset V)))] at h4
              exact h4
          have hD_dom : IsDomSet G D := by
            intro v
            by_cases hvz : v = z
            · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
            · by_cases hvu : v = u
              · exact ⟨u, by simp [D], by rw [hvu]; exact mem_insert_self u (G.neighborFinset u)⟩
              · by_cases hvg : v = g
                · exact ⟨g, by simp [D], by rw [hvg]; exact mem_insert_self g (G.neighborFinset g)⟩
                · by_cases hv1 : v = s1
                  · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
                  · by_cases hv2 : v = s2
                    · exact ⟨s2, by simp [D], by rw [hv2]; exact mem_insert_self s2 (G.neighborFinset s2)⟩
                    · have hvS : v ∉ S := by
                        intro h
                        rw [hS_eq] at h
                        rcases Finset.mem_insert.mp h with rfl | hx2
                        · exact hv1 rfl
                        · exact hv2 (Finset.mem_singleton.mp hx2)
                      have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvS⟩
                      let i : Fin 3 := f ⟨v, hvn⟩
                      have hvi : v ∈ fib i := by dsimp only [fib, cutFiberDelZ]; refine mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
                      by_cases hi4 : i = i4
                      · rcases hdom3_i4 v (hi4 ▸ hvi) with hvs1 | hvs2 | hvz'
                        · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                        · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                        · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                      · have hipq : i = p ∨ i = q := by
                          have her : i ∈ Finset.univ.erase i4 := Finset.mem_erase.mpr ⟨hi4, mem_univ i⟩
                          rw [herase4_eq] at her
                          rw [mem_insert, mem_singleton] at her
                          exact her
                        rcases hipq with hp' | hq'
                        · rcases hdom2_p v (hp' ▸ hvi) with hvs1 | hvs2
                          · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                          · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                        · rcases hdom2_q v (hq' ▸ hvi) with hvs1 | hvs2
                          · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                          · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
          exact hcds D hD_card hD_conn hD_dom
    · -- `¬ s1 ~ s2`: a double vertex exists (else `deg z ≥ 6`).
      have hdbl : ∃ d : V, (∃ i : Fin 3, d ∈ fib i) ∧ G.Adj d s1 ∧ G.Adj d s2 := by
        by_contra hno; push_neg at hno
        have hp_z : ∀ v ∈ fib p, G.Adj z v := fun v hv => by
          have h12 := hdom2_p v hv
          rcases h12 with h1 | h2
          · have hn2 : ¬ G.Adj v s2 := hno v ⟨p, hv⟩ h1
            exact (hsingle_z_p1 v hv h1 hn2).symm
          · have hn1 : ¬ G.Adj v s1 := fun h1 => (hno v ⟨p, hv⟩ h1) h2
            exact (hsingle_z_p2 v hv h2 hn1).symm
        have hq_z : ∀ v ∈ fib q, G.Adj z v := fun v hv => by
          have h12 := hdom2_q v hv
          rcases h12 with h1 | h2
          · have hn2 : ¬ G.Adj v s2 := hno v ⟨q, hv⟩ h1
            exact (hsingle_z_q1 v hv h1 hn2).symm
          · have hn1 : ¬ G.Adj v s1 := fun h1 => (hno v ⟨q, hv⟩ h1) h2
            exact (hsingle_z_q2 v hv h2 hn1).symm
        have hsub : (fib p ∪ fib q) ⊆ G.neighborFinset z := fun w hw => by
          rcases mem_union.mp hw with hp' | hq'
          · exact (G.mem_neighborFinset z w).mpr (hp_z w hp')
          · exact (G.mem_neighborFinset z w).mpr (hq_z w hq')
        have hcard : (fib p ∪ fib q).card = 6 := by
          rw [Finset.card_union_of_disjoint (hfib_disj p q hpq)]
          rw [hp3, hq3]
        have hle := card_le_card hsub
        rw [hcard, G.card_neighborFinset_eq_degree] at hle
        omega
      obtain ⟨d, ⟨id, hdid⟩, hd1, hd2⟩ := hdbl
      by_cases hzd : G.Adj z d ∨ G.Adj z s1 ∨ G.Adj z s2
      · -- `D = {d, s1, s2, z}`.
        let D : Finset V := insert z (insert s2 (insert s1 ({d} : Finset V)))
        have hD_card : D.card ≤ 5 := by
          dsimp only [D]
          have c1 := card_insert_le z (insert s2 (insert s1 ({d} : Finset V)))
          have c2 := card_insert_le s2 (insert s1 ({d} : Finset V))
          have c3 := card_insert_le s1 ({d} : Finset V)
          rw [card_singleton] at c3; omega
        have hD_conn : IsConnectedSet G D := by
          have h0 : IsConnectedSet G ({d} : Finset V) := isConnectedSet_singleton G d
          have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self d) hd1.symm
          have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self d)) hd2.symm
          rcases hzd with hzd' | hzs1 | hzs2
          · exact isConnectedSet_insert_of_adj G h2 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self d))) hzd'
          · exact isConnectedSet_insert_of_adj G h2 (mem_insert_of_mem (mem_insert_self s1 ({d} : Finset V))) hzs1
          · exact isConnectedSet_insert_of_adj G h2 (mem_insert_self s2 (insert s1 ({d} : Finset V))) hzs2
        have hD_dom : IsDomSet G D := by
          intro v
          by_cases hvd : v = d
          · exact ⟨d, by simp [D], by rw [hvd]; exact mem_insert_self d (G.neighborFinset d)⟩
          · by_cases hv1 : v = s1
            · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
            · by_cases hv2 : v = s2
              · exact ⟨s2, by simp [D], by rw [hv2]; exact mem_insert_self s2 (G.neighborFinset s2)⟩
              · by_cases hvz : v = z
                · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
                · have hvS : v ∉ S := by
                    intro h
                    rw [hS_eq] at h
                    rcases Finset.mem_insert.mp h with rfl | hx2
                    · exact hv1 rfl
                    · exact hv2 (Finset.mem_singleton.mp hx2)
                  have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvS⟩
                  let i : Fin 3 := f ⟨v, hvn⟩
                  have hvi : v ∈ fib i := by dsimp only [fib, cutFiberDelZ]; refine mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
                  by_cases hi4 : i = i4
                  · rcases hdom3_i4 v (hi4 ▸ hvi) with hvs1 | hvs2 | hvz'
                    · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                    · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                    · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                  · have hipq : i = p ∨ i = q := by
                      have her : i ∈ Finset.univ.erase i4 := Finset.mem_erase.mpr ⟨hi4, mem_univ i⟩
                      rw [herase4_eq] at her
                      rw [mem_insert, mem_singleton] at her
                      exact her
                    rcases hipq with hp' | hq'
                    · rcases hdom2_p v (hp' ▸ hvi) with hvs1 | hvs2
                      · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                      · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                    · rcases hdom2_q v (hq' ▸ hvi) with hvs1 | hvs2
                      · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                      · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
        exact hcds D hD_card hD_conn hD_dom
      · -- `z` is far from `{d, s1, s2}`.
        push_neg at hzd
        by_cases hz_good : ∃ w : V, G.Adj z w ∧ (G.Adj w s1 ∨ G.Adj w s2)
        · -- `D = {z, w, d, s1, s2}`.
          obtain ⟨w, hzw, hw⟩ := hz_good
          let D : Finset V := insert s2 (insert s1 (insert d (insert w ({z} : Finset V))))
          have hD_card : D.card ≤ 5 := by
            dsimp only [D]
            have c1 := card_insert_le s2 (insert s1 (insert d (insert w ({z} : Finset V))))
            have c2 := card_insert_le s1 (insert d (insert w ({z} : Finset V)))
            have c3 := card_insert_le d (insert w ({z} : Finset V))
            have c4 := card_insert_le w ({z} : Finset V)
            rw [card_singleton] at c4; omega
          have hD_conn : IsConnectedSet G D := by
            have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
            have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z) hzw.symm
            rcases hw with hw1 | hw2
            · have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self w ({z} : Finset V)) hw1.symm
              have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self s1 (insert w ({z} : Finset V))) hd1
              rw [← Finset.insert_comm s1 d (insert w ({z} : Finset V))] at h3
              exact isConnectedSet_insert_of_adj G h3 (mem_insert_of_mem (mem_insert_self d (insert w ({z} : Finset V)))) hd2.symm
            · have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self w ({z} : Finset V)) hw2.symm
              have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self s2 (insert w ({z} : Finset V))) hd2
              rw [← Finset.insert_comm s2 d (insert w ({z} : Finset V))] at h3
              have h4 := isConnectedSet_insert_of_adj G h3 (mem_insert_of_mem (mem_insert_self d (insert w ({z} : Finset V)))) hd1.symm
              rw [Finset.insert_comm s1 s2 (insert d (insert w ({z} : Finset V)))] at h4
              exact h4
          have hD_dom : IsDomSet G D := by
            intro v
            by_cases hvz : v = z
            · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
            · by_cases hvw : v = w
              · exact ⟨w, by simp [D], by rw [hvw]; exact mem_insert_self w (G.neighborFinset w)⟩
              · by_cases hvd : v = d
                · exact ⟨d, by simp [D], by rw [hvd]; exact mem_insert_self d (G.neighborFinset d)⟩
                · by_cases hv1 : v = s1
                  · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
                  · by_cases hv2 : v = s2
                    · exact ⟨s2, by simp [D], by rw [hv2]; exact mem_insert_self s2 (G.neighborFinset s2)⟩
                    · have hvS : v ∉ S := by
                        intro h
                        rw [hS_eq] at h
                        rcases Finset.mem_insert.mp h with rfl | hx2
                        · exact hv1 rfl
                        · exact hv2 (Finset.mem_singleton.mp hx2)
                      have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvS⟩
                      let i : Fin 3 := f ⟨v, hvn⟩
                      have hvi : v ∈ fib i := by dsimp only [fib, cutFiberDelZ]; refine mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
                      by_cases hi4 : i = i4
                      · rcases hdom3_i4 v (hi4 ▸ hvi) with hvs1 | hvs2 | hvz'
                        · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                        · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                        · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                      · have hipq : i = p ∨ i = q := by
                          have her : i ∈ Finset.univ.erase i4 := Finset.mem_erase.mpr ⟨hi4, mem_univ i⟩
                          rw [herase4_eq] at her
                          rw [mem_insert, mem_singleton] at her
                          exact her
                        rcases hipq with hp' | hq'
                        · rcases hdom2_p v (hp' ▸ hvi) with hvs1 | hvs2
                          · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                          · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                        · rcases hdom2_q v (hq' ▸ hvi) with hvs1 | hvs2
                          · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                          · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
          exact hcds D hD_card hD_conn hD_dom
        · -- `z` has no good neighbor.
          push_neg at hz_good
          obtain ⟨u, hzu⟩ := hz_has_nbr
          have hun_bad : ¬ G.Adj u s1 ∧ ¬ G.Adj u s2 := hz_good u hzu
          have huz : u ≠ z := hzu.ne.symm
          have huS : u ∉ S := by
            intro h
            rw [hS_eq] at h
            rcases Finset.mem_insert.mp h with rfl | hx2
            · exact hzd.2.1 hzu
            · have hx2' : u = s2 := Finset.mem_singleton.mp hx2
              subst hx2'
              exact hzd.2.2 hzu
          have hun : u ≠ z ∧ u ∉ S := ⟨huz, huS⟩
          let iu : Fin 3 := f ⟨u, hun⟩
          have hui : u ∈ fib iu := by dsimp only [fib, cutFiberDelZ]; refine mem_filter.mpr ⟨mem_univ u, ⟨hun, rfl⟩⟩
          have hiu4 : iu = i4 := by
            by_cases h : iu = i4
            · exact h
            · have hipq : iu = p ∨ iu = q := by
                have her : iu ∈ Finset.univ.erase i4 := Finset.mem_erase.mpr ⟨h, mem_univ iu⟩
                rw [herase4_eq] at her
                rw [mem_insert, mem_singleton] at her
                exact her
              rcases hipq with hp' | hq'
              · have h12 := hdom2_p u (hp' ▸ hui)
                rcases h12 with h1 | h2
                · exact False.elim (hun_bad.1 h1)
                · exact False.elim (hun_bad.2 h2)
              · have h12 := hdom2_q u (hq' ▸ hui)
                rcases h12 with h1 | h2
                · exact False.elim (hun_bad.1 h1)
                · exact False.elim (hun_bad.2 h2)
          have hui4 : u ∈ fib i4 := hiu4 ▸ hui
          have hz_nbr_i4 : ∀ w, G.Adj z w → w ∈ fib i4 := fun w hzw => by
            have hw_bad : ¬ G.Adj w s1 ∧ ¬ G.Adj w s2 := hz_good w hzw
            have hwz : w ≠ z := hzw.ne.symm
            have hwS : w ∉ S := by
              intro hS'
              rw [hS_eq] at hS'
              rcases Finset.mem_insert.mp hS' with h1 | h2
              · exact hzd.2.1 (h1 ▸ hzw)
              · have h2' : w = s2 := Finset.mem_singleton.mp h2
                exact hzd.2.2 (h2' ▸ hzw)
            have hwn : w ≠ z ∧ w ∉ S := ⟨hwz, hwS⟩
            let iw : Fin 3 := f ⟨w, hwn⟩
            have hwi : w ∈ fib iw := by dsimp only [fib, cutFiberDelZ]; refine mem_filter.mpr ⟨mem_univ w, ⟨hwn, rfl⟩⟩
            by_cases hiw4 : iw = i4
            · exact hiw4 ▸ hwi
            · have hipq : iw = p ∨ iw = q := by
                have her : iw ∈ Finset.univ.erase i4 := Finset.mem_erase.mpr ⟨hiw4, mem_univ iw⟩
                rw [herase4_eq] at her
                rw [mem_insert, mem_singleton] at her
                exact her
              rcases hipq with hp' | hq'
              · have h12 := hdom2_p w (hp' ▸ hwi)
                rcases h12 with h1 | h2
                · exact False.elim (hw_bad.1 h1)
                · exact False.elim (hw_bad.2 h2)
              · have h12 := hdom2_q w (hq' ▸ hwi)
                rcases h12 with h1 | h2
                · exact False.elim (hw_bad.1 h1)
                · exact False.elim (hw_bad.2 h2)
          have hgood_i4 : ∃ g ∈ fib i4, G.Adj g s1 ∨ G.Adj g s2 := by
            by_contra hno; push_neg at hno
            have hclosed_zF4 : ∀ v ∈ insert z (fib i4), ∀ w, G.Adj v w → w ∈ insert z (fib i4) := by
              intro v hv w hadj
              rw [mem_insert] at hv
              rcases hv with hvz | hvF
              · exact mem_insert_of_mem (hz_nbr_i4 w (hvz ▸ hadj))
              · have hvb : ¬ G.Adj v s1 ∧ ¬ G.Adj v s2 := hno v hvF
                have hc := hclosed i4 v hvF w hadj
                rcases hc with hF | hS | hz
                · exact mem_insert_of_mem hF
                · rw [hS_eq] at hS
                  rcases Finset.mem_insert.mp hS with h1 | h2
                  · exact False.elim (hvb.1 (h1 ▸ hadj))
                  · have h2' : w = s2 := Finset.mem_singleton.mp h2
                    exact False.elim (hvb.2 (h2' ▸ hadj))
                · exact hz ▸ mem_insert_self z (fib i4)
            have hx := exists_edge_leaving_finset_s4 G hConn (insert z (fib i4) : Finset V)
              (by simp : z ∈ insert z (fib i4))
              (by simp [hs1z, hs1F i4] : s1 ∉ insert z (fib i4))
            obtain ⟨a, ha, b', hb', hab'⟩ := hx
            exact hb' (hclosed_zF4 a ha b' hab')
          obtain ⟨g, hgi4, hggood⟩ := hgood_i4
          rcases hggood with hgs1 | hgs2
          · -- `D = {z, u, g, d, s1}`.
            let D : Finset V := insert d (insert s1 (insert g (insert u ({z} : Finset V))))
            have hD_card : D.card ≤ 5 := by
              dsimp only [D]
              have c1 := card_insert_le d (insert s1 (insert g (insert u ({z} : Finset V))))
              have c2 := card_insert_le s1 (insert g (insert u ({z} : Finset V)))
              have c3 := card_insert_le g (insert u ({z} : Finset V))
              have c4 := card_insert_le u ({z} : Finset V)
              rw [card_singleton] at c4; omega
            have hD_conn : IsConnectedSet G D := by
              have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
              have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z) hzu.symm
              have hug_ne : u ≠ g := by
                intro h; exact hun_bad.1 (h.symm ▸ hgs1)
              have hug : G.Adj u g := delZ_s4_univ4_z G z hrest s1 s2 S hS_eq (fib i4) hi4_le4 (hzF i4) (hclosed i4) u g hui4 hgi4 hug_ne hun_bad.1 hun_bad.2
              have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self u ({z} : Finset V)) hug.symm
              have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self g (insert u ({z} : Finset V))) hgs1.symm
              exact isConnectedSet_insert_of_adj G h3 (mem_insert_self s1 (insert g (insert u ({z} : Finset V)))) hd1
            have hD_dom : IsDomSet G D := by
              intro v
              by_cases hvz : v = z
              · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
              · by_cases hvu : v = u
                · exact ⟨u, by simp [D], by rw [hvu]; exact mem_insert_self u (G.neighborFinset u)⟩
                · by_cases hvg : v = g
                  · exact ⟨g, by simp [D], by rw [hvg]; exact mem_insert_self g (G.neighborFinset g)⟩
                  · by_cases hvd : v = d
                    · exact ⟨d, by simp [D], by rw [hvd]; exact mem_insert_self d (G.neighborFinset d)⟩
                    · by_cases hv1 : v = s1
                      · exact ⟨s1, by simp [D], by rw [hv1]; exact mem_insert_self s1 (G.neighborFinset s1)⟩
                      · by_cases hv2 : v = s2
                        · exact ⟨d, by simp [D], by rw [hv2]; exact mem_insert_of_mem ((G.mem_neighborFinset s2 d).mpr hd2.symm)⟩
                        · have hvS : v ∉ S := by
                            intro h
                            rw [hS_eq] at h
                            rcases Finset.mem_insert.mp h with rfl | hx2
                            · exact hv1 rfl
                            · exact hv2 (Finset.mem_singleton.mp hx2)
                          have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvS⟩
                          let i : Fin 3 := f ⟨v, hvn⟩
                          have hvi : v ∈ fib i := by dsimp only [fib, cutFiberDelZ]; refine mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
                          by_cases hi4 : i = i4
                          · rcases hdom3_i4 v (hi4 ▸ hvi) with hvs1 | hvs2 | hvz'
                            · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                            · by_cases hvz'' : G.Adj v z
                              · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz'')⟩
                              · by_cases hvs1'' : G.Adj v s1
                                · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1'')⟩
                                · have hvu' : G.Adj v u := delZ_s4_single_univ4' G z hrest s1 s2 S hS_eq (fib i4) hi4_le4 (hzF i4) (hs2F i4) (hclosed i4) v u (hi4 ▸ hvi) hui4 hvu hvs2 hvs1'' hvz''
                                  exact ⟨u, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v u).mpr hvu')⟩
                            · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                          · have hipq : i = p ∨ i = q := by
                              have her : i ∈ Finset.univ.erase i4 := Finset.mem_erase.mpr ⟨hi4, mem_univ i⟩
                              rw [herase4_eq] at her
                              rw [mem_insert, mem_singleton] at her
                              exact her
                            rcases hipq with hp' | hq'
                            · rcases hdom3_p_s1z v (hp' ▸ hvi) with hvs1 | hvz'
                              · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                              · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                            · rcases hdom3_q_s1z v (hq' ▸ hvi) with hvs1 | hvz'
                              · exact ⟨s1, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s1).mpr hvs1)⟩
                              · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
            exact hcds D hD_card hD_conn hD_dom
          · -- `D = {z, u, g, d, s2}`.
            let D : Finset V := insert d (insert s2 (insert g (insert u ({z} : Finset V))))
            have hD_card : D.card ≤ 5 := by
              dsimp only [D]
              have c1 := card_insert_le d (insert s2 (insert g (insert u ({z} : Finset V))))
              have c2 := card_insert_le s2 (insert g (insert u ({z} : Finset V)))
              have c3 := card_insert_le g (insert u ({z} : Finset V))
              have c4 := card_insert_le u ({z} : Finset V)
              rw [card_singleton] at c4; omega
            have hD_conn : IsConnectedSet G D := by
              have h0 : IsConnectedSet G ({z} : Finset V) := isConnectedSet_singleton G z
              have h1 := isConnectedSet_insert_of_adj G h0 (mem_singleton_self z) hzu.symm
              have hug_ne : u ≠ g := by
                intro h; exact hun_bad.2 (h.symm ▸ hgs2)
              have hug : G.Adj u g := delZ_s4_univ4_z G z hrest s1 s2 S hS_eq (fib i4) hi4_le4 (hzF i4) (hclosed i4) u g hui4 hgi4 hug_ne hun_bad.1 hun_bad.2
              have h2 := isConnectedSet_insert_of_adj G h1 (mem_insert_self u ({z} : Finset V)) hug.symm
              have h3 := isConnectedSet_insert_of_adj G h2 (mem_insert_self g (insert u ({z} : Finset V))) hgs2.symm
              exact isConnectedSet_insert_of_adj G h3 (mem_insert_self s2 (insert g (insert u ({z} : Finset V)))) hd2
            have hD_dom : IsDomSet G D := by
              intro v
              by_cases hvz : v = z
              · exact ⟨z, by simp [D], by rw [hvz]; exact mem_insert_self z (G.neighborFinset z)⟩
              · by_cases hvu : v = u
                · exact ⟨u, by simp [D], by rw [hvu]; exact mem_insert_self u (G.neighborFinset u)⟩
                · by_cases hvg : v = g
                  · exact ⟨g, by simp [D], by rw [hvg]; exact mem_insert_self g (G.neighborFinset g)⟩
                  · by_cases hvd : v = d
                    · exact ⟨d, by simp [D], by rw [hvd]; exact mem_insert_self d (G.neighborFinset d)⟩
                    · by_cases hv2 : v = s2
                      · exact ⟨s2, by simp [D], by rw [hv2]; exact mem_insert_self s2 (G.neighborFinset s2)⟩
                      · by_cases hv1 : v = s1
                        · exact ⟨d, by simp [D], by rw [hv1]; exact mem_insert_of_mem ((G.mem_neighborFinset s1 d).mpr hd1.symm)⟩
                        · have hvS : v ∉ S := by
                            intro h
                            rw [hS_eq] at h
                            rcases Finset.mem_insert.mp h with rfl | hx2
                            · exact hv1 rfl
                            · exact hv2 (Finset.mem_singleton.mp hx2)
                          have hvn : v ≠ z ∧ v ∉ S := ⟨hvz, hvS⟩
                          let i : Fin 3 := f ⟨v, hvn⟩
                          have hvi : v ∈ fib i := by dsimp only [fib, cutFiberDelZ]; refine mem_filter.mpr ⟨mem_univ v, ⟨hvn, rfl⟩⟩
                          by_cases hi4 : i = i4
                          · rcases hdom3_i4 v (hi4 ▸ hvi) with hvs1 | hvs2 | hvz'
                            · by_cases hvz'' : G.Adj v z
                              · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz'')⟩
                              · by_cases hvs2'' : G.Adj v s2
                                · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2'')⟩
                                · have hvu' : G.Adj v u := delZ_s4_single_univ4 G z hrest s1 s2 S hS_eq (fib i4) hi4_le4 (hzF i4) (hs1F i4) (hclosed i4) v u (hi4 ▸ hvi) hui4 hvu hvs1 hvs2'' hvz''
                                  exact ⟨u, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v u).mpr hvu')⟩
                            · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                            · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                          · have hipq : i = p ∨ i = q := by
                              have her : i ∈ Finset.univ.erase i4 := Finset.mem_erase.mpr ⟨hi4, mem_univ i⟩
                              rw [herase4_eq] at her
                              rw [mem_insert, mem_singleton] at her
                              exact her
                            rcases hipq with hp' | hq'
                            · rcases hdom3_p_s2z v (hp' ▸ hvi) with hvs2 | hvz'
                              · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                              · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
                            · rcases hdom3_q_s2z v (hq' ▸ hvi) with hvs2 | hvz'
                              · exact ⟨s2, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v s2).mpr hvs2)⟩
                              · exact ⟨z, by simp [D], mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz')⟩
            exact hcds D hD_card hD_conn hD_dom

/-! ### What remains

The engines for the remaining cells are not yet written. They must prove `IsTraceable G`
(or build a CDS `D` with `D.card ≤ Fintype.card V - 8` and invoke `delZ_s4_cds_contra`) for
each possible `S.card = k`, using the fiber decomposition and the `S.card ≤ 7` bound:

* **DONE** `k = 2`, `n = 11` (`delZ_s4_k2_n11_contra`): 3-vertex CDS, see above.
* **DONE** `k = 2`, `n = 12` (`delZ_s4_k2_n12_contra`): `(2,3,4)` → 4-vertex CDS
  `{a, z, s₁, s₂}`; `(3,3,3)` → `s₁ ~ s₂` / double-vertex / `deg z ≥ 9` contradiction.
* **DONE** `k = 2`, `n = 13` (`delZ_s4_k2_n13_contra`): `(2,4,4)` → `{a,z,s₁,s₂}`;
  `(2,3,5)` → `{a,z,s₁,s₂,g}` (good vertex of the size-5 fiber, via `bad_univ5`);
  `(3,3,4)` → `s₁~s₂`-bridge or double-vertex `d` CDS (via `dom2_3`, `single_z3`,
  `univ4_z`).
* `k = 1` (`delZ_s4_k1_11to16`): fibers `C0, C1` (`|C_i| ≥ 3`, internal `δ ≥ 2`,
  `|C0| + |C1| = 6 + Δ`). Needs a Hamiltonian-path splice (via cycle covers / Ore when a
  fiber is small, and connected-domination `conn_dom_deg2/3` machinery for large fibers).
* `k = 2`, `14 ≤ n ≤ 16`: three fibers, each `≥ 2`; a size-2 fiber is *full* (adjacent to
  all of `S ∪ {z}`), giving a CDS seed when the other fibers are small; large fibers need
  the `conn_dom_deg*` machinery.
* `k = 3` (`delZ_s4_k3_11to16`): four fibers, each `≥ 1`; a size-1 fiber is *full*.
* `k ∈ {4,5,6,7}` (`delZ_s4_k_ge4_11to16`): `insert z S`-type CDS plus a bounded number of
  fiber connectors; all arithmetic is `omega`.

The final assembly `delZ_nonOneTough_s4_11to16` then dispatches on `S.card` exactly as in
`DelZ_SmallDelta_S6_NonTough.delZ_nonOneTough_s6_13to16` (but with `s = 4`, `Δ = n - 8`).
-/

end WOWII190
