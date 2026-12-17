import WOWII190.TheoremC_SmallN_OneTough

/-!
# `TheoremC_S4_SmallDelta.lean` — Unconditional `9 ≤ n ≤ 10` (`s = 4, Δ ∈ {1, 2}`) closure

Proves `delZ_close_s4_9to10`: for connected `G` on `9 ≤ |V| ≤ 10` with `∀ v ≠ z, 4 ≤ deg(v)`,
`deg(z) < 4`, and `Ls G < 8`, `G` is traceable (`IsTraceable G`).

Structure:
1. If `IsOneTough (G.induce {v : V | v ≠ z})`: immediate from
   `TheoremC_SmallN_OneTough.delZ_traceable_of_oneTough_le_2s3` (`s = 4, Δ ∈ {1, 2}`).
2. Otherwise extract nonempty `S ⊆ V \ {z}` with `f : {w // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)`
   surjective and `hno`, forcing `1 ≤ S.card ≤ 4`:
   - `S.card = 1` (`delZ_s4_k1`): `(4, 3)`, `(5, 3)` via Ore cycles + `k1_splice_cycles`;
     `(4, 4)` via `{u, z}` CDS (`G.Adj u z`) or Ore cycles + consecutive `(N(u), N(z))` pair
     + `k1_splice_cycles` (`¬ G.Adj u z`).
   - `S.card = 2` (`delZ_s4_k2_absurd`): impossible since at least two fibers have size 2,
     forcing `G.degree z ≥ 4`.
   - `S.card = 3` (`delZ_s4_k3`): explicit 9/10-vertex Hamiltonian paths for `(1,1,1,2)`,
     `(1,1,1,3)`, and `(1,1,2,2)`.
   - `S.card = 4` (`delZ_s4_k4`, `Δ = 2`): greedy 10-vertex Hamiltonian path when `N(z) ∩ W ≠ ∅`,
     or 2-vertex CDS `{w0, s1}` contradicting `Ls G < 8` when `N(z) ∩ W = ∅`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Small Helpers -/

private lemma isTraceable_of_list (G : SimpleGraph V) (L : List V)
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

private lemma ls_ge_card_sub_two_of_pair_cds (G : SimpleGraph V) [DecidableRel G.Adj]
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

private lemma exists_step_change_fin {m : ℕ} (hm : 1 ≤ m) (p : Fin m → Prop)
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

private lemma exists_hamCycle_in_finset (G : SimpleGraph V) [DecidableRel G.Adj]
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

private lemma k1_splice_cycles (G : SimpleGraph V) (z u : V) (hzu : z ≠ u)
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

/-! ### Case 1: `S.card = 1` -/

private lemma k1_size3_traceable (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z u : V) (hzu : z ≠ u)
    (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v) (hdz : G.degree z < 4)
    (Cbig Csmall : Finset V) (hdisj : Disjoint Cbig Csmall)
    (hzb : z ∉ Cbig) (hzs : z ∉ Csmall) (hub : u ∉ Cbig) (hus : u ∉ Csmall)
    (hpart : ∀ v : V, v ≠ z → v ≠ u → v ∈ Cbig ∨ v ∈ Csmall)
    (hcard : Cbig.card + Csmall.card + 2 = Fintype.card V)
    (hno : ∀ a ∈ Cbig, ∀ b ∈ Csmall, ¬ G.Adj a b)
    (hsmall3 : Csmall.card = 3) (hbig_lo : 4 ≤ Cbig.card) (hbig_hi : Cbig.card ≤ 5) :
    IsTraceable G := by
  have hsmall_all : ∀ v ∈ Csmall,
      G.Adj z v ∧ G.Adj u v ∧ 2 ≤ (G.neighborFinset v ∩ Csmall).card := by
    intro v hv
    have hvz : v ≠ z := fun h => hzs (h ▸ hv)
    have hdeg := hrest v hvz; rw [← G.card_neighborFinset_eq_degree] at hdeg
    have hsub : G.neighborFinset v ⊆ (G.neighborFinset v ∩ Csmall) ∪ {z, u} := fun w hw => by
      have hadj := (G.mem_neighborFinset v w).mp hw
      by_cases hwz : w = z
      · exact mem_union_right _ (by simp [hwz])
      · by_cases hwu : w = u
        · exact mem_union_right _ (by simp [hwu])
        · rcases hpart w hwz hwu with hwb | hws
          · exact absurd hadj.symm (hno w hwb v hv)
          · exact mem_union_left _ (mem_inter.mpr ⟨hw, hws⟩)
    have hle_in : (G.neighborFinset v ∩ Csmall).card ≤ 2 := by
      have hs : G.neighborFinset v ∩ Csmall ⊆ Csmall.erase v := fun w hw =>
        mem_erase.mpr ⟨((G.mem_neighborFinset v w).mp (mem_inter.mp hw).1).ne.symm, (mem_inter.mp hw).2⟩
      have := card_le_card hs; rw [card_erase_of_mem hv] at this; omega
    have hzw : G.Adj z v := by
      by_contra hnz
      have hs : G.neighborFinset v ⊆ (G.neighborFinset v ∩ Csmall) ∪ {u} := fun w hw => by
        rcases mem_union.mp (hsub hw) with h1 | h2
        · exact mem_union_left _ h1
        · simp only [mem_insert, mem_singleton] at h2
          rcases h2 with rfl | rfl
          · exact absurd ((G.mem_neighborFinset v w).mp hw).symm hnz
          · exact mem_union_right _ (mem_singleton_self _)
      have := (card_le_card hs).trans (card_union_le _ _); rw [card_singleton] at this; omega
    have huw : G.Adj u v := by
      by_contra hnu
      have hs : G.neighborFinset v ⊆ (G.neighborFinset v ∩ Csmall) ∪ {z} := fun w hw => by
        rcases mem_union.mp (hsub hw) with h1 | h2
        · exact mem_union_left _ h1
        · simp only [mem_insert, mem_singleton] at h2
          rcases h2 with rfl | rfl
          · exact mem_union_right _ (mem_singleton_self _)
          · exact absurd ((G.mem_neighborFinset v w).mp hw).symm hnu
      have := (card_le_card hs).trans (card_union_le _ _); rw [card_singleton] at this; omega
    have hin : 2 ≤ (G.neighborFinset v ∩ Csmall).card := by
      have := (card_le_card hsub).trans (card_union_le _ _)
      rw [card_pair hzu] at this; omega
    exact ⟨hzw, huw, hin⟩
  have hNz_eq : G.neighborFinset z = Csmall := by
    have hsub : Csmall ⊆ G.neighborFinset z := fun v hv =>
      (G.mem_neighborFinset z v).mpr (hsmall_all v hv).1
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [G.card_neighborFinset_eq_degree]; omega)).symm
  have hbig_deg : ∀ v ∈ Cbig, 3 ≤ (G.neighborFinset v ∩ Cbig).card := by
    intro v hv
    have hvz : v ≠ z := fun h => hzb (h ▸ hv)
    have hdeg := hrest v hvz; rw [← G.card_neighborFinset_eq_degree] at hdeg
    have hnz : ¬ G.Adj z v := fun h => by
      have hm : v ∈ Csmall := hNz_eq ▸ (G.mem_neighborFinset z v).mpr h
      exact Finset.disjoint_left.mp hdisj hv hm
    have hsub : G.neighborFinset v ⊆ (G.neighborFinset v ∩ Cbig) ∪ {u} := fun w hw => by
      have hadj := (G.mem_neighborFinset v w).mp hw
      by_cases hwz : w = z
      · exact absurd (hwz ▸ hadj).symm hnz
      · by_cases hwu : w = u
        · exact mem_union_right _ (by simp [hwu])
        · rcases hpart w hwz hwu with hwb | hws
          · exact mem_union_left _ (mem_inter.mpr ⟨hw, hwb⟩)
          · exact absurd hadj (hno v hv w hws)
    have := (card_le_card hsub).trans (card_union_le _ _); rw [card_singleton] at this; omega
  obtain ⟨H0⟩ := exists_hamCycle_in_finset G Cbig (by omega) fun a ha b hb _ _ => by
    have := hbig_deg a ha; have := hbig_deg b hb; omega
  obtain ⟨H1⟩ := exists_hamCycle_in_finset G Csmall (by omega) fun a ha b hb _ _ => by
    have := (hsmall_all a ha).2.2; have := (hsmall_all b hb).2.2; omega
  -- `u` has a neighbor in `Cbig` by connectivity (since `z` has no neighbors in `Cbig`).
  obtain ⟨v0, hv0⟩ := card_pos.mp (by omega : 0 < Cbig.card)
  obtain ⟨a, haC, b, hbNot, hab⟩ := exists_edge_leaving_finset_s4 G hConn Cbig hv0 hzb
  have hbu : b = u := by
    by_contra hne
    have hbz : b ≠ z := fun h => by
      have hm : a ∈ Csmall := hNz_eq ▸ (G.mem_neighborFinset z a).mpr (h ▸ hab.symm)
      exact Finset.disjoint_left.mp hdisj haC hm
    rcases hpart b hbz hne with hbb | hbs
    · exact hbNot hbb
    · exact hno a haC b hbs hab
  rw [hbu] at hab
  have hH0_bij : Function.Bijective H0.f :=
    (Fintype.bijective_iff_injective_and_card H0.f).mpr ⟨H0.inj, by simp⟩
  obtain ⟨r0, hr0⟩ := hH0_bij.2 ⟨a, haC⟩
  have hu_r0 : G.Adj u (H0.f r0).1 := by rw [hr0]; exact hab.symm
  let r1 : Fin Csmall.card := ⟨0, by omega⟩
  exact k1_splice_cycles G z u hzu Cbig Csmall hdisj hzb hzs hub hus hcard H0 H1
    r0 hu_r0 r1 (hsmall_all _ (H1.f r1).2).2.1 (hsmall_all _ (H1.f _).2).1

private lemma k1_44_splice (G : SimpleGraph V) [DecidableRel G.Adj]
    (z u : V) (hzu : z ≠ u)
    (hdz : G.degree z < 4)
    (C0 C1 : Finset V) (hdisj : Disjoint C0 C1)
    (hz0 : z ∉ C0) (hz1 : z ∉ C1) (hu0 : u ∉ C0) (hu1 : u ∉ C1)
    (hcard : C0.card + C1.card + 2 = Fintype.card V)
    (hC0_4 : C0.card = 4) (hC1_4 : C1.card = 4)
    (hC0_min : ∀ v ∈ C0, 2 ≤ (G.neighborFinset v ∩ C0).card)
    (hC1_min : ∀ v ∈ C1, 2 ≤ (G.neighborFinset v ∩ C1).card)
    (hcov0 : ∀ v ∈ C0, G.Adj u v ∨ G.Adj z v)
    (hcov1 : ∀ v ∈ C1, G.Adj u v ∨ G.Adj z v)
    (w : V) (hw1 : w ∈ C1) (hzw : G.Adj z w) :
    IsTraceable G := by
  obtain ⟨H0⟩ := exists_hamCycle_in_finset G C0 (by omega) fun a ha b hb _ _ => by
    have := hC0_min a ha; have := hC0_min b hb; omega
  obtain ⟨H1⟩ := exists_hamCycle_in_finset G C1 (by omega) fun a ha b hb _ _ => by
    have := hC1_min a ha; have := hC1_min b hb; omega
  -- `∃ x' ∈ C0, ¬ G.Adj z x'` (since `w ∈ N(z) ∩ C1` leaves ≤ 2 neighbors of `z` in `C0`)
  have hex0 : ∃ x' ∈ C0, ¬ G.Adj z x' := by
    by_contra hall; push Not at hall
    have hsub : insert w C0 ⊆ G.neighborFinset z := fun v hv => by
      rcases mem_insert.mp hv with hveq | hv0
      · rw [hveq]; exact (G.mem_neighborFinset z w).mpr hzw
      · exact (G.mem_neighborFinset z v).mpr (hall v hv0)
    have hwn0 : w ∉ C0 := Finset.disjoint_right.mp hdisj hw1
    have := card_le_card hsub; rw [card_insert_of_notMem hwn0, G.card_neighborFinset_eq_degree] at this; omega
  obtain ⟨x', hx'0, hzx'⟩ := hex0
  have hux' : G.Adj u x' := (hcov0 x' hx'0).resolve_right hzx'
  -- `∃ y' ∈ C1, ¬ G.Adj z y'` (since `G.degree z ≤ 3 < 4 = C1.card`)
  have hex1 : ∃ y' ∈ C1, ¬ G.Adj z y' := by
    by_contra hall; push Not at hall
    have hsub : C1 ⊆ G.neighborFinset z := fun v hv => (G.mem_neighborFinset z v).mpr (hall v hv)
    have := card_le_card hsub; rw [G.card_neighborFinset_eq_degree] at this; omega
  obtain ⟨y', hy'1, hzy'⟩ := hex1
  have hH0_bij : Function.Bijective H0.f :=
    (Fintype.bijective_iff_injective_and_card H0.f).mpr ⟨H0.inj, by simp⟩
  have hH1_bij : Function.Bijective H1.f :=
    (Fintype.bijective_iff_injective_and_card H1.f).mpr ⟨H1.inj, by simp⟩
  obtain ⟨r0, hr0⟩ := hH0_bij.2 ⟨x', hx'0⟩
  obtain ⟨jw, hjw⟩ := hH1_bij.2 ⟨w, hw1⟩
  obtain ⟨ky, hky⟩ := hH1_bij.2 ⟨y', hy'1⟩
  obtain ⟨r1, hnr1, hpr1⟩ := exists_step_change_fin (by omega : 1 ≤ C1.card)
    (fun i => G.Adj z (H1.f i).1)
    ⟨jw, by rw [hjw]; exact hzw⟩ ⟨ky, by rw [hky]; exact hzy'⟩
  have hu_r0 : G.Adj u (H0.f r0).1 := by rw [hr0]; exact hux'
  have hu_r1 : G.Adj u (H1.f r1).1 := (hcov1 _ (H1.f r1).2).resolve_right hnr1
  exact k1_splice_cycles G z u hzu C0 C1 hdisj hz0 hz1 hu0 hu1 hcard H0 H1 r0 hu_r0 r1 hu_r1 hpr1

private lemma delZ_s4_k1 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hn1 : 9 ≤ Fintype.card V) (hn2 : Fintype.card V ≤ 10)
    (hLs : Ls G < 8)
    (S : Finset V) (hzS : z ∉ S) (hS1 : S.card = 1)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 2) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    IsTraceable G := by
  obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hS1
  have hzu : z ≠ u := fun h => hzS (h ▸ mem_singleton_self u)
  let C0 : Finset V := Finset.univ.filter fun w => ∃ h : w ≠ z ∧ w ∉ ({u} : Finset V), f ⟨w, h⟩ = 0
  let C1 : Finset V := Finset.univ.filter fun w => ∃ h : w ≠ z ∧ w ∉ ({u} : Finset V), f ⟨w, h⟩ = 1
  have hz0 : z ∉ C0 := fun h => by obtain ⟨⟨hz, _⟩, _⟩ := (mem_filter.mp h).2; exact hz rfl
  have hz1 : z ∉ C1 := fun h => by obtain ⟨⟨hz, _⟩, _⟩ := (mem_filter.mp h).2; exact hz rfl
  have hu0 : u ∉ C0 := fun h => by
    obtain ⟨⟨_, hu⟩, _⟩ := (mem_filter.mp h).2; exact hu (mem_singleton_self u)
  have hu1 : u ∉ C1 := fun h => by
    obtain ⟨⟨_, hu⟩, _⟩ := (mem_filter.mp h).2; exact hu (mem_singleton_self u)
  have hdisj : Disjoint C0 C1 := Finset.disjoint_left.mpr fun w hw0 hw1 => by
    obtain ⟨h0, hf0⟩ := (mem_filter.mp hw0).2
    obtain ⟨h1, hf1⟩ := (mem_filter.mp hw1).2
    have := hf0.symm.trans hf1; simp at this
  have hpart : ∀ v : V, v ≠ z → v ≠ u → v ∈ C0 ∨ v ∈ C1 := fun v hvz hvu => by
    have hvu' : v ∉ ({u} : Finset V) := fun h => hvu (mem_singleton.mp h)
    by_cases h0 : (f ⟨v, hvz, hvu'⟩).1 = 0
    · exact Or.inl (mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvu'⟩, Fin.ext h0⟩)
    · have h1 : (f ⟨v, hvz, hvu'⟩).1 = 1 := by have := (f ⟨v, hvz, hvu'⟩).2; omega
      exact Or.inr (mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvu'⟩, Fin.ext h1⟩)
  have hcard : C0.card + C1.card + 2 = Fintype.card V := by
    have hun : C0 ∪ C1 = Finset.univ \ {z, u} := by
      ext v; simp only [mem_union, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or]
      constructor
      · rintro (h | h)
        · exact ⟨fun heq => hz0 (heq ▸ h), fun heq => hu0 (heq ▸ h)⟩
        · exact ⟨fun heq => hz1 (heq ▸ h), fun heq => hu1 (heq ▸ h)⟩
      · rintro ⟨hvz, hvu⟩; exact hpart v hvz hvu
    have h := congrArg Finset.card hun
    rw [card_union_of_disjoint hdisj, card_sdiff_of_subset (subset_univ _), card_univ, card_pair hzu] at h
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
    have := (card_le_card hsub).trans (card_union_le _ _); rw [card_pair hzu] at this; omega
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
    have := (card_le_card hsub).trans (card_union_le _ _); rw [card_pair hzu] at this; omega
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
  by_cases h13 : C1.card = 3
  · exact k1_size3_traceable G hConn z u hzu hrest hdz C0 C1 hdisj hz0 hz1 hu0 hu1
      hpart hcard hno01 h13 (by omega) (by omega)
  · by_cases h03 : C0.card = 3
    · exact k1_size3_traceable G hConn z u hzu hrest hdz C1 C0 hdisj.symm hz1 hz0 hu1 hu0
        (fun v hvz hvu => (hpart v hvz hvu).symm) (by omega)
        (fun a ha b hb hab => hno01 b hb a ha hab.symm) h03 (by omega) (by omega)
    · have hC0_4 : C0.card = 4 := by omega
      have hC1_4 : C1.card = 4 := by omega
      have hn10 : Fintype.card V = 10 := by omega
      have hcov0 : ∀ v ∈ C0, G.Adj u v ∨ G.Adj z v := fun v hv => by
        by_contra hnot; push Not at hnot
        have hvz : v ≠ z := fun h => hz0 (h ▸ hv)
        have hdeg := hrest v hvz; rw [← G.card_neighborFinset_eq_degree] at hdeg
        have hsub : G.neighborFinset v ⊆ C0.erase v := fun w hw => by
          have hadj := (G.mem_neighborFinset v w).mp hw
          have hne : w ≠ v := hadj.ne.symm
          by_cases hwz : w = z
          · exact absurd (hwz ▸ hadj).symm hnot.2
          · by_cases hwu : w = u
            · exact absurd (hwu ▸ hadj).symm hnot.1
            · rcases hpart w hwz hwu with hw0 | hw1
              · exact mem_erase.mpr ⟨hne, hw0⟩
              · exact absurd hadj (hno01 v hv w hw1)
        have := card_le_card hsub; rw [card_erase_of_mem hv] at this; omega
      have hcov1 : ∀ v ∈ C1, G.Adj u v ∨ G.Adj z v := fun v hv => by
        by_contra hnot; push Not at hnot
        have hvz : v ≠ z := fun h => hz1 (h ▸ hv)
        have hdeg := hrest v hvz; rw [← G.card_neighborFinset_eq_degree] at hdeg
        have hsub : G.neighborFinset v ⊆ C1.erase v := fun w hw => by
          have hadj := (G.mem_neighborFinset v w).mp hw
          have hne : w ≠ v := hadj.ne.symm
          by_cases hwz : w = z
          · exact absurd (hwz ▸ hadj).symm hnot.2
          · by_cases hwu : w = u
            · exact absurd (hwu ▸ hadj).symm hnot.1
            · rcases hpart w hwz hwu with hw0 | hw1
              · exact absurd hadj.symm (hno01 w hw0 v hv)
              · exact mem_erase.mpr ⟨hne, hw1⟩
        have := card_le_card hsub; rw [card_erase_of_mem hv] at this; omega
      by_cases huz : G.Adj u z
      · exfalso
        have hls := ls_ge_card_sub_two_of_pair_cds G u z huz fun v => by
          by_cases hvu : v = u
          · exact Or.inl hvu
          · by_cases hvz : v = z
            · exact Or.inr (Or.inl hvz)
            · rcases hpart v hvz hvu with hv0 | hv1
              · exact Or.inr (Or.inr (hcov0 v hv0))
              · exact Or.inr (Or.inr (hcov1 v hv1))
        have h8 : (8 : ℝ) ≤ ((Fintype.card V - 2 : ℕ) : ℝ) := by exact_mod_cast (show 8 ≤ Fintype.card V - 2 by omega)
        linarith
      · obtain ⟨p⟩ := hConn z u
        cases p with
        | nil => exact absurd rfl hzu
        | cons hzw _ =>
          rename_i w _
          have hwz : w ≠ z := hzw.ne.symm
          have hwu : w ≠ u := fun h => huz (h ▸ hzw.symm)
          rcases hpart w hwz hwu with hw0 | hw1
          · exact k1_44_splice G z u hzu hdz C1 C0 hdisj.symm hz1 hz0 hu1 hu0
              (by omega) hC1_4 hC0_4 hC1_min hC0_min
              hcov1 hcov0 w hw0 hzw
          · exact k1_44_splice G z u hzu hdz C0 C1 hdisj hz0 hz1 hu0 hu1
              hcard hC0_4 hC1_4 hC0_min hC1_min hcov0 hcov1 w hw1 hzw

/-! ### Case 2: `S.card = 2` (Impossible) -/

private lemma delZ_s4_k2_absurd (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hn2 : Fintype.card V ≤ 10)
    (S : Finset V) (hzS : z ∉ S) (hS2 : S.card = 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 3) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) : False := by
  let fib : Fin 3 → Finset V := fun i =>
    Finset.univ.filter fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = i
  have hfib_disj : ∀ i j : Fin 3, i ≠ j → Disjoint (fib i) (fib j) := fun i j hij =>
    Finset.disjoint_left.mpr fun w hwi hwj => by
      obtain ⟨h1, hf1⟩ := (mem_filter.mp hwi).2
      obtain ⟨h2, hf2⟩ := (mem_filter.mp hwj).2
      exact hij (hf1.symm.trans hf2)
  have hsum : ∑ i : Fin 3, (fib i).card = Fintype.card V - 3 := by
    have hun : Finset.univ.biUnion fib = Finset.univ \ insert z S := by
      ext w; simp only [mem_biUnion, mem_univ, true_and, mem_sdiff, mem_insert, not_or]
      constructor
      · rintro ⟨i, hw⟩; obtain ⟨⟨hwz, hwS⟩, _⟩ := (mem_filter.mp hw).2; exact ⟨hwz, hwS⟩
      · rintro ⟨hwz, hwS⟩; exact ⟨f ⟨w, hwz, hwS⟩, mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩, rfl⟩⟩
    have h := congrArg Finset.card hun
    rw [card_biUnion (fun i _ j _ hij => hfib_disj i j hij),
        card_sdiff_of_subset (subset_univ _), card_univ, card_insert_of_notMem hzS] at h
    omega
  have hfib_ge2 : ∀ i : Fin 3, 2 ≤ (fib i).card := fun i => by
    obtain ⟨⟨w, hw⟩, hfw⟩ := hf i
    have hwi : w ∈ fib i := mem_filter.mpr ⟨mem_univ w, hw, hfw⟩
    have hdeg := hrest w hw.1; rw [← G.card_neighborFinset_eq_degree] at hdeg
    have hsub : G.neighborFinset w ⊆ (fib i).erase w ∪ insert z S := fun x hx => by
      have hadj := (G.mem_neighborFinset w x).mp hx
      by_cases hxz : x = z
      · exact mem_union_right _ (hxz ▸ mem_insert_self z S)
      · by_cases hxS : x ∈ S
        · exact mem_union_right _ (mem_insert_of_mem hxS)
        · exact mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm,
            mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨w, hw⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfw⟩⟩)
    have := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_erase_of_mem hwi, card_insert_of_notMem hzS] at this; omega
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
    rw [card_erase_of_mem hwi] at this; omega
  let small : Finset (Fin 3) := Finset.univ.filter fun i => (fib i).card = 2
  have hsmall_ge2 : 2 ≤ small.card := by
    by_contra hlt
    have hbig : ∀ i ∈ Finset.univ \ small, 3 ≤ (fib i).card := fun i hi => by
      have hne2 : (fib i).card ≠ 2 := fun h =>
        (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ i, h⟩)
      have := hfib_ge2 i; omega
    have hsplit : ∑ i : Fin 3, (fib i).card =
        (∑ i ∈ small, (fib i).card) + (∑ i ∈ Finset.univ \ small, (fib i).card) := by
      rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ _)]
    have h1 : ∑ i ∈ small, (fib i).card = 2 * small.card := by
      calc ∑ i ∈ small, (fib i).card = ∑ _i ∈ small, (2 : ℕ) :=
            sum_congr rfl fun i hi => (mem_filter.mp hi).2
        _ = 2 * small.card := by simp [mul_comm]
    have h2 : 3 * (Finset.univ \ small).card ≤ ∑ i ∈ Finset.univ \ small, (fib i).card :=
      (by simp [mul_comm] : 3 * (Finset.univ \ small).card = ∑ _i ∈ Finset.univ \ small, 3).trans_le
        (sum_le_sum hbig)
    have hdiff : (Finset.univ \ small).card = 3 - small.card := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    have hle3 : small.card ≤ 3 := by simpa using card_le_univ small
    omega
  have hU_sub : small.biUnion fib ⊆ G.neighborFinset z := by
    intro w hw; obtain ⟨i, hi, hwi⟩ := mem_biUnion.mp hw
    exact hfib_eq2_z i (mem_filter.mp hi).2 hwi
  have hU_card : (small.biUnion fib).card = 2 * small.card := by
    rw [card_biUnion (fun i _ j _ hij => hfib_disj i j hij)]
    calc ∑ i ∈ small, (fib i).card = ∑ _i ∈ small, (2 : ℕ) :=
          sum_congr rfl fun i hi => (mem_filter.mp hi).2
      _ = 2 * small.card := by simp [mul_comm]
  have := card_le_card hU_sub; rw [hU_card, G.card_neighborFinset_eq_degree] at this; omega

/-! ### Case 3: `S.card = 3` -/

private lemma k3_size2_nonZ_full (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hS3 : S.card = 3)
    (F : Finset V) (hzF : z ∉ F) (hdisjFS : Disjoint F S)
    (hclosed : ∀ v ∈ F, ∀ w, G.Adj v w → w ∈ F ∨ w ∈ S ∨ w = z)
    (a b : V) (hFeq : F = {a, b}) (hnza : ¬ G.Adj z a) :
    G.Adj a b ∧ ∀ s ∈ S, G.Adj s a := by
  have haF : a ∈ F := by simp [hFeq]
  have haz : a ≠ z := fun h => hzF (h ▸ haF)
  have hdeg := hrest a haz; rw [← G.card_neighborFinset_eq_degree] at hdeg
  have hbNotS : b ∉ S := Finset.disjoint_left.mp hdisjFS (by simp [hFeq])
  have hsub : G.neighborFinset a ⊆ insert b S := fun w hw => by
    have hadj := (G.mem_neighborFinset a w).mp hw
    rcases hclosed a haF w hadj with hwF | hwS | hwz
    · rw [hFeq] at hwF; simp only [mem_insert, mem_singleton] at hwF
      rcases hwF with hwa | hwb
      · rw [hwa] at hadj; exact absurd hadj G.irrefl
      · rw [hwb]; exact mem_insert_self b S
    · exact mem_insert_of_mem hwS
    · exact absurd (hwz ▸ hadj).symm hnza
  have heq : G.neighborFinset a = insert b S :=
    Finset.eq_of_subset_of_card_le hsub (by rw [card_insert_of_notMem hbNotS]; omega)
  refine ⟨(G.mem_neighborFinset a b).mp (heq ▸ mem_insert_self b S), fun s hs => ?_⟩
  exact ((G.mem_neighborFinset a s).mp (heq ▸ mem_insert_of_mem hs)).symm

private lemma k3_1122_traceable (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hn10 : Fintype.card V = 10)
    (S : Finset V) (hzS : z ∉ S) (hS3 : S.card = 3)
    (w0 w1 : V) (hw01 : w0 ≠ w1) (hw0z : w0 ≠ z) (hw1z : w1 ≠ z)
    (hw0S : w0 ∉ S) (hw1S : w1 ∉ S)
    (hw0_z : G.Adj z w0) (hw0_S : ∀ s ∈ S, G.Adj s w0) (hw1_S : ∀ s ∈ S, G.Adj s w1)
    (F2 F3 : Finset V) (hF2c : F2.card = 2) (hF3c : F3.card = 2)
    (hdisj23 : Disjoint F2 F3) (hdisj2S : Disjoint F2 S) (hdisj3S : Disjoint F3 S)
    (hz2 : z ∉ F2) (hz3 : z ∉ F3)
    (hw02 : w0 ∉ F2) (hw12 : w1 ∉ F2) (hw03 : w0 ∉ F3) (hw13 : w1 ∉ F3)
    (hclosed2 : ∀ v ∈ F2, ∀ w, G.Adj v w → w ∈ F2 ∨ w ∈ S ∨ w = z)
    (hclosed3 : ∀ v ∈ F3, ∀ w, G.Adj v w → w ∈ F3 ∨ w ∈ S ∨ w = z)
    (hF2_nz : ∀ v ∈ F2, ¬ G.Adj z v)
    (b1 : V) (hb1F3 : b1 ∈ F3) (hnzb1 : ¬ G.Adj z b1) :
    IsTraceable G := by
  obtain ⟨s1, s2, s3, hs12, hs13, hs23, hSeq⟩ := Finset.card_eq_three.mp hS3
  have hs1S : s1 ∈ S := by simp [hSeq]
  have hs2S : s2 ∈ S := by simp [hSeq]
  have hs3S : s3 ∈ S := by simp [hSeq]
  obtain ⟨a1, a2, ha12, hF2eq⟩ := Finset.card_eq_two.mp hF2c
  have h1c : (F3.erase b1).card = 1 := by rw [card_erase_of_mem hb1F3, hF3c]
  obtain ⟨b2, hb2eq⟩ := Finset.card_eq_one.mp h1c
  have hb2m : b2 ∈ F3.erase b1 := by rw [hb2eq]; exact mem_singleton_self b2
  have hb12 : b1 ≠ b2 := (mem_erase.mp hb2m).1.symm
  have hF3eq : F3 = {b1, b2} := by rw [← insert_erase hb1F3, hb2eq]
  have ha1F2 : a1 ∈ F2 := by simp [hF2eq]
  have ha2F2 : a2 ∈ F2 := by simp [hF2eq]
  have hb2F3 : b2 ∈ F3 := (mem_erase.mp hb2m).2
  have ha1_full := k3_size2_nonZ_full G z hrest S hS3 F2 hz2 hdisj2S hclosed2 a1 a2 hF2eq (hF2_nz a1 ha1F2)
  have ha2_full := k3_size2_nonZ_full G z hrest S hS3 F2 hz2 hdisj2S hclosed2 a2 a1
    (by rw [hF2eq, pair_comm]) (hF2_nz a2 ha2F2)
  have hb1_full := k3_size2_nonZ_full G z hrest S hS3 F3 hz3 hdisj3S hclosed3 b1 b2 hF3eq hnzb1
  have hne_zS : ∀ s ∈ S, z ≠ s := fun s hs h => hzS (h ▸ hs)
  have hne_z2 : ∀ v ∈ F2, z ≠ v := fun v hv h => hz2 (h ▸ hv)
  have hne_z3 : ∀ v ∈ F3, z ≠ v := fun v hv h => hz3 (h ▸ hv)
  have hne_w0S : ∀ s ∈ S, w0 ≠ s := fun s hs h => hw0S (h ▸ hs)
  have hne_w1S : ∀ s ∈ S, w1 ≠ s := fun s hs h => hw1S (h ▸ hs)
  have hne_w02 : ∀ v ∈ F2, w0 ≠ v := fun v hv h => hw02 (h ▸ hv)
  have hne_w12 : ∀ v ∈ F2, w1 ≠ v := fun v hv h => hw12 (h ▸ hv)
  have hne_w03 : ∀ v ∈ F3, w0 ≠ v := fun v hv h => hw03 (h ▸ hv)
  have hne_w13 : ∀ v ∈ F3, w1 ≠ v := fun v hv h => hw13 (h ▸ hv)
  have hne_S2 : ∀ s ∈ S, ∀ v ∈ F2, s ≠ v := fun s hs v hv h => Finset.disjoint_left.mp hdisj2S hv (h ▸ hs)
  have hne_S3 : ∀ s ∈ S, ∀ v ∈ F3, s ≠ v := fun s hs v hv h => Finset.disjoint_left.mp hdisj3S hv (h ▸ hs)
  have hne_23 : ∀ u ∈ F2, ∀ v ∈ F3, u ≠ v := fun u hu v hv h => Finset.disjoint_left.mp hdisj23 hu (h ▸ hv)
  let L : List V := [z, w0, s1, w1, s2, a1, a2, s3, b1, b2]
  have hLnodup : L.Nodup := by
    simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨hw0z.symm, hne_zS s1 hs1S, hw1z.symm, hne_zS s2 hs2S, hne_z2 a1 ha1F2, hne_z2 a2 ha2F2,
            hne_zS s3 hs3S, hne_z3 b1 hb1F3, hne_z3 b2 hb2F3⟩,
           ⟨hne_w0S s1 hs1S, hw01, hne_w0S s2 hs2S, hne_w02 a1 ha1F2, hne_w02 a2 ha2F2,
            hne_w0S s3 hs3S, hne_w03 b1 hb1F3, hne_w03 b2 hb2F3⟩,
           ⟨(hne_w1S s1 hs1S).symm, hs12, hne_S2 s1 hs1S a1 ha1F2, hne_S2 s1 hs1S a2 ha2F2,
            hs13, hne_S3 s1 hs1S b1 hb1F3, hne_S3 s1 hs1S b2 hb2F3⟩,
           ⟨hne_w1S s2 hs2S, hne_w12 a1 ha1F2, hne_w12 a2 ha2F2, hne_w1S s3 hs3S,
            hne_w13 b1 hb1F3, hne_w13 b2 hb2F3⟩,
           ⟨hne_S2 s2 hs2S a1 ha1F2, hne_S2 s2 hs2S a2 ha2F2, hs23,
            hne_S3 s2 hs2S b1 hb1F3, hne_S3 s2 hs2S b2 hb2F3⟩,
           ⟨ha12, (hne_S2 s3 hs3S a1 ha1F2).symm, hne_23 a1 ha1F2 b1 hb1F3, hne_23 a1 ha1F2 b2 hb2F3⟩,
           ⟨(hne_S2 s3 hs3S a2 ha2F2).symm, hne_23 a2 ha2F2 b1 hb1F3, hne_23 a2 ha2F2 b2 hb2F3⟩,
           ⟨hne_S3 s3 hs3S b1 hb1F3, hne_S3 s3 hs3S b2 hb2F3⟩,
           hb12⟩
  have hLchain : L.IsChain G.Adj := by
    simp only [L, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨hw0_z, (hw0_S s1 hs1S).symm, hw1_S s1 hs1S, (hw1_S s2 hs2S).symm,
           ha1_full.2 s2 hs2S, ha1_full.1, (ha2_full.2 s3 hs3S).symm,
           hb1_full.2 s3 hs3S, hb1_full.1⟩
  exact isTraceable_of_list G L (by simp [L]; omega) (by simp [L]) hLnodup hLchain

private lemma delZ_s4_k3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hn1 : 9 ≤ Fintype.card V) (hn2 : Fintype.card V ≤ 10)
    (S : Finset V) (hzS : z ∉ S) (hS3 : S.card = 3)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 4) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    IsTraceable G := by
  let fib : Fin 4 → Finset V := fun i =>
    Finset.univ.filter fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = i
  have hfib_disj : ∀ i j : Fin 4, i ≠ j → Disjoint (fib i) (fib j) := fun i j hij =>
    Finset.disjoint_left.mpr fun w hwi hwj => by
      obtain ⟨_, hf1⟩ := (mem_filter.mp hwi).2
      obtain ⟨_, hf2⟩ := (mem_filter.mp hwj).2
      exact hij (hf1.symm.trans hf2)
  have hfib_pos : ∀ i : Fin 4, 1 ≤ (fib i).card := fun i => by
    obtain ⟨⟨w, hw⟩, hfw⟩ := hf i
    exact card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_univ w, hw, hfw⟩⟩
  have hfib_hz : ∀ i : Fin 4, z ∉ fib i := fun i h => by
    obtain ⟨⟨hz, _⟩, _⟩ := (mem_filter.mp h).2; exact hz rfl
  have hfib_disjS : ∀ i : Fin 4, Disjoint (fib i) S := fun i =>
    Finset.disjoint_left.mpr fun w hwi hwS => by
      obtain ⟨⟨_, hw⟩, _⟩ := (mem_filter.mp hwi).2; exact hw hwS
  have hfib_closed : ∀ i : Fin 4, ∀ v ∈ fib i, ∀ w, G.Adj v w → w ∈ fib i ∨ w ∈ S ∨ w = z := by
    intro i v hv w hadj
    obtain ⟨hv', hfv⟩ := (mem_filter.mp hv).2
    by_cases hwz : w = z
    · exact Or.inr (Or.inr hwz)
    · by_cases hwS : w ∈ S
      · exact Or.inr (Or.inl hwS)
      · exact Or.inl (mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩,
          (hno ⟨v, hv'⟩ ⟨w, hwz, hwS⟩ hadj).symm.trans hfv⟩)
  have hsum : ∑ i : Fin 4, (fib i).card = Fintype.card V - 4 := by
    have hun : Finset.univ.biUnion fib = Finset.univ \ insert z S := by
      ext w; simp only [mem_biUnion, mem_univ, true_and, mem_sdiff, mem_insert, not_or]
      constructor
      · rintro ⟨i, hw⟩; obtain ⟨⟨hwz, hwS⟩, _⟩ := (mem_filter.mp hw).2; exact ⟨hwz, hwS⟩
      · rintro ⟨hwz, hwS⟩; exact ⟨f ⟨w, hwz, hwS⟩, mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩, rfl⟩⟩
    have h := congrArg Finset.card hun
    rw [card_biUnion (fun i _ j _ hij => hfib_disj i j hij),
        card_sdiff_of_subset (subset_univ _), card_univ, card_insert_of_notMem hzS] at h
    omega
  have hsing_full : ∀ i : Fin 4, (fib i).card = 1 → ∀ w ∈ fib i,
      G.Adj z w ∧ ∀ s ∈ S, G.Adj s w := by
    intro i h1 w hwi
    obtain ⟨⟨hwz, hwS⟩, _⟩ := (mem_filter.mp hwi).2
    have hdeg := hrest w hwz; rw [← G.card_neighborFinset_eq_degree] at hdeg
    have hsub : G.neighborFinset w ⊆ insert z S := fun x hx => by
      have hadj := (G.mem_neighborFinset w x).mp hx
      rcases hfib_closed i w hwi x hadj with hxi | hxS | hxz
      · exfalso
        have hp : ({w, x} : Finset V) ⊆ fib i := fun y hy => by
          rcases mem_insert.mp hy with rfl | hy'
          · exact hwi
          · rw [mem_singleton.mp hy']; exact hxi
        have := card_le_card hp; rw [card_pair hadj.ne] at this; omega
      · exact mem_insert_of_mem hxS
      · exact hxz ▸ mem_insert_self z S
    have heq : G.neighborFinset w = insert z S :=
      Finset.eq_of_subset_of_card_le hsub (by rw [card_insert_of_notMem hzS]; omega)
    refine ⟨((G.mem_neighborFinset w z).mp (heq ▸ mem_insert_self z S)).symm, fun s hs => ?_⟩
    exact ((G.mem_neighborFinset w s).mp (heq ▸ mem_insert_of_mem hs)).symm
  let sing : Finset (Fin 4) := Finset.univ.filter fun i => (fib i).card = 1
  have hsing_split : ∑ i : Fin 4, (fib i).card =
      sing.card + ∑ i ∈ Finset.univ \ sing, (fib i).card := by
    have h1 : ∑ i ∈ sing, (fib i).card = sing.card := by
      calc ∑ i ∈ sing, (fib i).card = ∑ _i ∈ sing, (1 : ℕ) :=
            sum_congr rfl fun i hi => (mem_filter.mp hi).2
        _ = sing.card := by simp
    rw [← h1, ← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ _)]
  have hbig_ge2 : ∀ i ∈ Finset.univ \ sing, 2 ≤ (fib i).card := fun i hi => by
    have hne1 : (fib i).card ≠ 1 := fun h =>
      (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ i, h⟩)
    have := hfib_pos i; omega
  have hbig_lb : 2 * (4 - sing.card) ≤ ∑ i ∈ Finset.univ \ sing, (fib i).card := by
    have hdiff : (Finset.univ \ sing).card = 4 - sing.card := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    calc 2 * (4 - sing.card) = ∑ _i ∈ Finset.univ \ sing, (2 : ℕ) := by simp [hdiff, mul_comm]
      _ ≤ ∑ i ∈ Finset.univ \ sing, (fib i).card := sum_le_sum hbig_ge2
  have hsing_le4 : sing.card ≤ 4 := by simpa using card_le_univ sing
  have hsing_ne4 : sing.card ≠ 4 := fun h4 => by
    have h0 : Finset.univ \ sing = ∅ := by
      rw [← card_eq_zero, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
    rw [h0, sum_empty] at hsing_split; omega
  have hsing_cases : sing.card = 3 ∨ sing.card = 2 := by omega
  rcases hsing_cases with hsing3 | hsing2
  · -- `sing.card = 3`: `(1, 1, 1, 2)` at `n = 9` or `(1, 1, 1, 3)` at `n = 10`
    obtain ⟨i0, i1, i2, hi01, hi02, hi12, hsing_eq⟩ := Finset.card_eq_three.mp hsing3
    have hrest1 : (Finset.univ \ sing).card = 1 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
    obtain ⟨i3, hi3_eq⟩ := Finset.card_eq_one.mp hrest1
    have hi0_s : i0 ∈ sing := by simp [hsing_eq]
    have hi1_s : i1 ∈ sing := by simp [hsing_eq]
    have hi2_s : i2 ∈ sing := by simp [hsing_eq]
    have hi3_ns : i3 ∉ sing := (mem_sdiff.mp (hi3_eq ▸ mem_singleton_self i3)).2
    have hi03 : i0 ≠ i3 := fun h => hi3_ns (h ▸ hi0_s)
    have hi13 : i1 ≠ i3 := fun h => hi3_ns (h ▸ hi1_s)
    have hi23 : i2 ≠ i3 := fun h => hi3_ns (h ▸ hi2_s)
    obtain ⟨w0, hw0_eq⟩ := Finset.card_eq_one.mp (mem_filter.mp hi0_s).2
    obtain ⟨w1, hw1_eq⟩ := Finset.card_eq_one.mp (mem_filter.mp hi1_s).2
    obtain ⟨w2, hw2_eq⟩ := Finset.card_eq_one.mp (mem_filter.mp hi2_s).2
    have hw0m : w0 ∈ fib i0 := by simp [hw0_eq]
    have hw1m : w1 ∈ fib i1 := by simp [hw1_eq]
    have hw2m : w2 ∈ fib i2 := by simp [hw2_eq]
    have hw0_full := hsing_full i0 (mem_filter.mp hi0_s).2 w0 hw0m
    have hw1_full := hsing_full i1 (mem_filter.mp hi1_s).2 w1 hw1m
    have hw2_full := hsing_full i2 (mem_filter.mp hi2_s).2 w2 hw2m
    have hw01 : w0 ≠ w1 := fun h => Finset.disjoint_left.mp (hfib_disj i0 i1 hi01) hw0m (h ▸ hw1m)
    have hw02 : w0 ≠ w2 := fun h => Finset.disjoint_left.mp (hfib_disj i0 i2 hi02) hw0m (h ▸ hw2m)
    have hw12 : w1 ≠ w2 := fun h => Finset.disjoint_left.mp (hfib_disj i1 i2 hi12) hw1m (h ▸ hw2m)
    have hF3_card : (fib i3).card = Fintype.card V - 7 := by
      rw [hi3_eq, sum_singleton] at hsing_split; omega
    -- `N(z) = {w0, w1, w2}` so `∀ v ∈ fib i3, ¬ G.Adj z v`
    have hNz_eq : G.neighborFinset z = {w0, w1, w2} := by
      have hsub : ({w0, w1, w2} : Finset V) ⊆ G.neighborFinset z := fun x hx => by
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with hxeq | hxeq | hxeq
        · rw [hxeq]; exact (G.mem_neighborFinset z w0).mpr hw0_full.1
        · rw [hxeq]; exact (G.mem_neighborFinset z w1).mpr hw1_full.1
        · rw [hxeq]; exact (G.mem_neighborFinset z w2).mpr hw2_full.1
      have hc3 : ({w0, w1, w2} : Finset V).card = 3 := by
        rw [card_insert_of_notMem (by simp [hw01, hw02]), card_pair hw12]
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [G.card_neighborFinset_eq_degree]; omega)).symm
    have hF3_nz : ∀ v ∈ fib i3, ¬ G.Adj z v := fun v hv hzv => by
      have hm : v ∈ ({w0, w1, w2} : Finset V) := hNz_eq ▸ (G.mem_neighborFinset z v).mpr hzv
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact Finset.disjoint_left.mp (hfib_disj i0 i3 hi03) hw0m hv
      · exact Finset.disjoint_left.mp (hfib_disj i1 i3 hi13) hw1m hv
      · exact Finset.disjoint_left.mp (hfib_disj i2 i3 hi23) hw2m hv
    have hne_zS : ∀ s ∈ S, z ≠ s := fun s hs h => hzS (h ▸ hs)
    have hne_z3 : ∀ v ∈ fib i3, z ≠ v := fun v hv h => hfib_hz i3 (h ▸ hv)
    have hne_w0z : w0 ≠ z := fun h => hfib_hz i0 (h ▸ hw0m)
    have hne_w1z : w1 ≠ z := fun h => hfib_hz i1 (h ▸ hw1m)
    have hne_w2z : w2 ≠ z := fun h => hfib_hz i2 (h ▸ hw2m)
    have hne_w0S : ∀ s ∈ S, w0 ≠ s := fun s hs h => Finset.disjoint_left.mp (hfib_disjS i0) hw0m (h ▸ hs)
    have hne_w1S : ∀ s ∈ S, w1 ≠ s := fun s hs h => Finset.disjoint_left.mp (hfib_disjS i1) hw1m (h ▸ hs)
    have hne_w2S : ∀ s ∈ S, w2 ≠ s := fun s hs h => Finset.disjoint_left.mp (hfib_disjS i2) hw2m (h ▸ hs)
    have hne_w03 : ∀ v ∈ fib i3, w0 ≠ v := fun v hv h => Finset.disjoint_left.mp (hfib_disj i0 i3 hi03) hw0m (h ▸ hv)
    have hne_w13 : ∀ v ∈ fib i3, w1 ≠ v := fun v hv h => Finset.disjoint_left.mp (hfib_disj i1 i3 hi13) hw1m (h ▸ hv)
    have hne_w23 : ∀ v ∈ fib i3, w2 ≠ v := fun v hv h => Finset.disjoint_left.mp (hfib_disj i2 i3 hi23) hw2m (h ▸ hv)
    have hne_S3 : ∀ s ∈ S, ∀ v ∈ fib i3, s ≠ v := fun s hs v hv h => Finset.disjoint_left.mp (hfib_disjS i3) hv (h ▸ hs)
    by_cases hn9 : Fintype.card V = 9
    · -- `(1, 1, 1, 2)`
      obtain ⟨s1, s2, s3, hs12, hs13, hs23, hSeq⟩ := Finset.card_eq_three.mp hS3
      have hs1S : s1 ∈ S := by simp [hSeq]
      have hs2S : s2 ∈ S := by simp [hSeq]
      have hs3S : s3 ∈ S := by simp [hSeq]
      obtain ⟨a, b, hab, hF3eq⟩ := Finset.card_eq_two.mp (by omega : (fib i3).card = 2)
      have ha3 : a ∈ fib i3 := by simp [hF3eq]
      have hb3 : b ∈ fib i3 := by simp [hF3eq]
      have ha_full := k3_size2_nonZ_full G z hrest S hS3 (fib i3) (hfib_hz i3) (hfib_disjS i3)
        (hfib_closed i3) a b hF3eq (hF3_nz a ha3)
      let L : List V := [z, w0, s1, w1, s2, w2, s3, a, b]
      have hLnodup : L.Nodup := by
        simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨hne_w0z.symm, hne_zS s1 hs1S, hne_w1z.symm, hne_zS s2 hs2S, hne_w2z.symm,
                hne_zS s3 hs3S, hne_z3 a ha3, hne_z3 b hb3⟩,
               ⟨hne_w0S s1 hs1S, hw01, hne_w0S s2 hs2S, hw02, hne_w0S s3 hs3S, hne_w03 a ha3, hne_w03 b hb3⟩,
               ⟨(hne_w1S s1 hs1S).symm, hs12, (hne_w2S s1 hs1S).symm, hs13, hne_S3 s1 hs1S a ha3, hne_S3 s1 hs1S b hb3⟩,
               ⟨hne_w1S s2 hs2S, hw12, hne_w1S s3 hs3S, hne_w13 a ha3, hne_w13 b hb3⟩,
               ⟨(hne_w2S s2 hs2S).symm, hs23, hne_S3 s2 hs2S a ha3, hne_S3 s2 hs2S b hb3⟩,
               ⟨hne_w2S s3 hs3S, hne_w23 a ha3, hne_w23 b hb3⟩,
               ⟨hne_S3 s3 hs3S a ha3, hne_S3 s3 hs3S b hb3⟩,
               hab⟩
      have hLchain : L.IsChain G.Adj := by
        simp only [L, List.isChain_cons_cons, List.isChain_singleton, and_true]
        exact ⟨hw0_full.1, (hw0_full.2 s1 hs1S).symm, hw1_full.2 s1 hs1S, (hw1_full.2 s2 hs2S).symm,
               hw2_full.2 s2 hs2S, (hw2_full.2 s3 hs3S).symm, ha_full.2 s3 hs3S, ha_full.1⟩
      exact isTraceable_of_list G L (by simp [L]; omega) (by simp [L]) hLnodup hLchain
    · -- `(1, 1, 1, 3)` at `n = 10`
      have hn10 : Fintype.card V = 10 := by omega
      obtain ⟨a, b, c, hab, hac, hbc, hF3eq⟩ := Finset.card_eq_three.mp (by omega : (fib i3).card = 3)
      have ha3 : a ∈ fib i3 := by simp [hF3eq]
      have hb3 : b ∈ fib i3 := by simp [hF3eq]
      have hc3 : c ∈ fib i3 := by simp [hF3eq]
      have hF3_deg : ∀ v ∈ fib i3, 1 ≤ (G.neighborFinset v ∩ fib i3).card ∧
          2 ≤ (G.neighborFinset v ∩ S).card := by
        intro v hv
        have hvz : v ≠ z := fun h => hfib_hz i3 (h ▸ hv)
        have hdeg := hrest v hvz; rw [← G.card_neighborFinset_eq_degree] at hdeg
        have hsub : G.neighborFinset v ⊆ (G.neighborFinset v ∩ fib i3) ∪ (G.neighborFinset v ∩ S) := fun w hw => by
          have hadj := (G.mem_neighborFinset v w).mp hw
          rcases hfib_closed i3 v hv w hadj with hw3 | hwS | hwz
          · exact mem_union_left _ (mem_inter.mpr ⟨hw, hw3⟩)
          · exact mem_union_right _ (mem_inter.mpr ⟨hw, hwS⟩)
          · exact absurd (hwz ▸ hadj).symm (hF3_nz v hv)
        have h1 : (G.neighborFinset v ∩ fib i3).card ≤ 2 := by
          have hs : G.neighborFinset v ∩ fib i3 ⊆ (fib i3).erase v := fun w hw =>
            mem_erase.mpr ⟨((G.mem_neighborFinset v w).mp (mem_inter.mp hw).1).ne.symm, (mem_inter.mp hw).2⟩
          have := card_le_card hs; rw [card_erase_of_mem hv] at this; omega
        have h2 : (G.neighborFinset v ∩ S).card ≤ 3 := (card_le_card inter_subset_right).trans (by omega)
        have hle := (card_le_card hsub).trans (card_union_le _ _)
        omega
      -- Every vertex in `{a, b, c}` has a neighbor in `{a, b, c}`, giving a 3-vertex path `x - y - t`.
      have hex_path3 : ∃ x y t : V, x ∈ fib i3 ∧ y ∈ fib i3 ∧ t ∈ fib i3 ∧
          x ≠ y ∧ x ≠ t ∧ y ≠ t ∧ G.Adj x y ∧ G.Adj y t := by
        have hadj_in : ∀ v ∈ fib i3, ∃ w ∈ fib i3, G.Adj v w := fun v hv => by
          obtain ⟨w, hw⟩ := card_pos.mp (by have := (hF3_deg v hv).1; omega : 0 < (G.neighborFinset v ∩ fib i3).card)
          exact ⟨w, (mem_inter.mp hw).2, (G.mem_neighborFinset v w).mp (mem_inter.mp hw).1⟩
        obtain ⟨wa, hwa3, hawa⟩ := hadj_in a ha3
        rw [hF3eq] at hwa3; simp only [mem_insert, mem_singleton] at hwa3
        rcases hwa3 with hwaeq | hwaeq | hwaeq
        · rw [hwaeq] at hawa; exact absurd hawa G.irrefl
        · rw [hwaeq] at hawa
          obtain ⟨wc, hwc3, hcwc⟩ := hadj_in c hc3
          rw [hF3eq] at hwc3; simp only [mem_insert, mem_singleton] at hwc3
          rcases hwc3 with hwceq | hwceq | hwceq
          · rw [hwceq] at hcwc; exact ⟨c, a, b, hc3, ha3, hb3, hac.symm, hbc.symm, hab, hcwc, hawa⟩
          · rw [hwceq] at hcwc; exact ⟨a, b, c, ha3, hb3, hc3, hab, hac, hbc, hawa, hcwc.symm⟩
          · rw [hwceq] at hcwc; exact absurd hcwc G.irrefl
        · rw [hwaeq] at hawa
          obtain ⟨wb, hwb3, hbwb⟩ := hadj_in b hb3
          rw [hF3eq] at hwb3; simp only [mem_insert, mem_singleton] at hwb3
          rcases hwb3 with hwbeq | hwbeq | hwbeq
          · rw [hwbeq] at hbwb; exact ⟨b, a, c, hb3, ha3, hc3, hab.symm, hbc, hac, hbwb, hawa⟩
          · rw [hwbeq] at hbwb; exact absurd hbwb G.irrefl
          · rw [hwbeq] at hbwb; exact ⟨a, c, b, ha3, hc3, hb3, hac, hab, hbc.symm, hawa, hbwb.symm⟩
      obtain ⟨x, y, t, hx3, hy3, ht3, hxy, hxt, hyt, hxy_adj, hyt_adj⟩ := hex_path3
      obtain ⟨s3, hs3m⟩ := card_pos.mp (by have := (hF3_deg x hx3).2; omega : 0 < (G.neighborFinset x ∩ S).card)
      have hs3S : s3 ∈ S := (mem_inter.mp hs3m).2
      have hs3x : G.Adj s3 x := ((G.mem_neighborFinset x s3).mp (mem_inter.mp hs3m).1).symm
      have hSe2 : (S.erase s3).card = 2 := by rw [card_erase_of_mem hs3S, hS3]
      obtain ⟨s1, s2, hs12, hSe_eq⟩ := Finset.card_eq_two.mp hSe2
      have hs1e : s1 ∈ S.erase s3 := by simp [hSe_eq]
      have hs2e : s2 ∈ S.erase s3 := by simp [hSe_eq]
      have hs1S : s1 ∈ S := (mem_erase.mp hs1e).2
      have hs2S : s2 ∈ S := (mem_erase.mp hs2e).2
      have hs13 : s1 ≠ s3 := (mem_erase.mp hs1e).1
      have hs23 : s2 ≠ s3 := (mem_erase.mp hs2e).1
      let L : List V := [z, w0, s1, w1, s2, w2, s3, x, y, t]
      have hLnodup : L.Nodup := by
        simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨hne_w0z.symm, hne_zS s1 hs1S, hne_w1z.symm, hne_zS s2 hs2S, hne_w2z.symm,
                hne_zS s3 hs3S, hne_z3 x hx3, hne_z3 y hy3, hne_z3 t ht3⟩,
               ⟨hne_w0S s1 hs1S, hw01, hne_w0S s2 hs2S, hw02, hne_w0S s3 hs3S,
                hne_w03 x hx3, hne_w03 y hy3, hne_w03 t ht3⟩,
               ⟨(hne_w1S s1 hs1S).symm, hs12, (hne_w2S s1 hs1S).symm, hs13,
                hne_S3 s1 hs1S x hx3, hne_S3 s1 hs1S y hy3, hne_S3 s1 hs1S t ht3⟩,
               ⟨hne_w1S s2 hs2S, hw12, hne_w1S s3 hs3S, hne_w13 x hx3, hne_w13 y hy3, hne_w13 t ht3⟩,
               ⟨(hne_w2S s2 hs2S).symm, hs23, hne_S3 s2 hs2S x hx3, hne_S3 s2 hs2S y hy3, hne_S3 s2 hs2S t ht3⟩,
               ⟨hne_w2S s3 hs3S, hne_w23 x hx3, hne_w23 y hy3, hne_w23 t ht3⟩,
               ⟨hne_S3 s3 hs3S x hx3, hne_S3 s3 hs3S y hy3, hne_S3 s3 hs3S t ht3⟩,
               ⟨hxy, hxt⟩,
               hyt⟩
      have hLchain : L.IsChain G.Adj := by
        simp only [L, List.isChain_cons_cons, List.isChain_singleton, and_true]
        exact ⟨hw0_full.1, (hw0_full.2 s1 hs1S).symm, hw1_full.2 s1 hs1S, (hw1_full.2 s2 hs2S).symm,
               hw2_full.2 s2 hs2S, (hw2_full.2 s3 hs3S).symm, hs3x, hxy_adj, hyt_adj⟩
      exact isTraceable_of_list G L (by simp [L]; omega) (by simp [L]) hLnodup hLchain
  · -- `sing.card = 2`: `(1, 1, 2, 2)` at `n = 10`
    have hn10 : Fintype.card V = 10 := by omega
    obtain ⟨i0, i1, hi01, hsing_eq⟩ := Finset.card_eq_two.mp hsing2
    have hrest2 : (Finset.univ \ sing).card = 2 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
    obtain ⟨i2, i3, hi23, hrest_eq⟩ := Finset.card_eq_two.mp hrest2
    have hi0_s : i0 ∈ sing := by simp [hsing_eq]
    have hi1_s : i1 ∈ sing := by simp [hsing_eq]
    have hi2_r : i2 ∈ Finset.univ \ sing := by simp [hrest_eq]
    have hi3_r : i3 ∈ Finset.univ \ sing := by simp [hrest_eq]
    have hi02 : i0 ≠ i2 := fun h => (mem_sdiff.mp hi2_r).2 (h ▸ hi0_s)
    have hi03 : i0 ≠ i3 := fun h => (mem_sdiff.mp hi3_r).2 (h ▸ hi0_s)
    have hi12 : i1 ≠ i2 := fun h => (mem_sdiff.mp hi2_r).2 (h ▸ hi1_s)
    have hi13 : i1 ≠ i3 := fun h => (mem_sdiff.mp hi3_r).2 (h ▸ hi1_s)
    have hF23_sum : (fib i2).card + (fib i3).card = 4 := by
      rw [hrest_eq, sum_pair hi23] at hsing_split; omega
    have hF2c : (fib i2).card = 2 := by have := hbig_ge2 i2 hi2_r; have := hbig_ge2 i3 hi3_r; omega
    have hF3c : (fib i3).card = 2 := by omega
    obtain ⟨w0, hw0_eq⟩ := Finset.card_eq_one.mp (mem_filter.mp hi0_s).2
    obtain ⟨w1, hw1_eq⟩ := Finset.card_eq_one.mp (mem_filter.mp hi1_s).2
    have hw0m : w0 ∈ fib i0 := by simp [hw0_eq]
    have hw1m : w1 ∈ fib i1 := by simp [hw1_eq]
    have hw0_full := hsing_full i0 (mem_filter.mp hi0_s).2 w0 hw0m
    have hw1_full := hsing_full i1 (mem_filter.mp hi1_s).2 w1 hw1m
    have hw01 : w0 ≠ w1 := fun h => Finset.disjoint_left.mp (hfib_disj i0 i1 hi01) hw0m (h ▸ hw1m)
    have hw0z : w0 ≠ z := fun h => hfib_hz i0 (h ▸ hw0m)
    have hw1z : w1 ≠ z := fun h => hfib_hz i1 (h ▸ hw1m)
    have hw0S : w0 ∉ S := Finset.disjoint_left.mp (hfib_disjS i0) hw0m
    have hw1S : w1 ∉ S := Finset.disjoint_left.mp (hfib_disjS i1) hw1m
    have hw02 : w0 ∉ fib i2 := Finset.disjoint_left.mp (hfib_disj i0 i2 hi02) hw0m
    have hw12 : w1 ∉ fib i2 := Finset.disjoint_left.mp (hfib_disj i1 i2 hi12) hw1m
    have hw03 : w0 ∉ fib i3 := Finset.disjoint_left.mp (hfib_disj i0 i3 hi03) hw0m
    have hw13 : w1 ∉ fib i3 := Finset.disjoint_left.mp (hfib_disj i1 i3 hi13) hw1m
    -- `w0, w1 ∈ N(z)` and `deg(z) ≤ 3` ⇒ at most 1 vertex in `fib i2 ∪ fib i3` is in `N(z)`.
    have hNz_le1 : (G.neighborFinset z ∩ (fib i2 ∪ fib i3)).card ≤ 1 := by
      have hdisj_w : Disjoint ({w0, w1} : Finset V) (G.neighborFinset z ∩ (fib i2 ∪ fib i3)) := by
        rw [Finset.disjoint_left]; intro x hx hx2
        simp only [mem_insert, mem_singleton] at hx
        rcases mem_union.mp (mem_inter.mp hx2).2 with h2 | h3
        · rcases hx with rfl | rfl; exact hw02 h2; exact hw12 h2
        · rcases hx with rfl | rfl; exact hw03 h3; exact hw13 h3
      have hsub : ({w0, w1} : Finset V) ∪ (G.neighborFinset z ∩ (fib i2 ∪ fib i3)) ⊆ G.neighborFinset z := by
        intro x hx
        rcases mem_union.mp hx with h1 | h2
        · simp only [mem_insert, mem_singleton] at h1
          rcases h1 with hxeq | hxeq
          · rw [hxeq]; exact (G.mem_neighborFinset z w0).mpr hw0_full.1
          · rw [hxeq]; exact (G.mem_neighborFinset z w1).mpr hw1_full.1
        · exact (mem_inter.mp h2).1
      have := card_le_card hsub
      rw [card_union_of_disjoint hdisj_w, card_pair hw01, G.card_neighborFinset_eq_degree] at this; omega
    by_cases h2_nz : ∀ v ∈ fib i2, ¬ G.Adj z v
    · have hex3 : ∃ b1 ∈ fib i3, ¬ G.Adj z b1 := by
        by_contra hall; push Not at hall
        have hsub : fib i3 ⊆ G.neighborFinset z ∩ (fib i2 ∪ fib i3) := fun v hv =>
          mem_inter.mpr ⟨(G.mem_neighborFinset z v).mpr (hall v hv), mem_union_right _ hv⟩
        have := card_le_card hsub; omega
      obtain ⟨b1, hb1, hnzb1⟩ := hex3
      exact k3_1122_traceable G z hrest hn10 S hzS hS3 w0 w1 hw01 hw0z hw1z hw0S hw1S
        hw0_full.1 hw0_full.2 hw1_full.2 (fib i2) (fib i3) hF2c hF3c (hfib_disj i2 i3 hi23)
        (hfib_disjS i2) (hfib_disjS i3) (hfib_hz i2) (hfib_hz i3) hw02 hw12 hw03 hw13
        (hfib_closed i2) (hfib_closed i3) h2_nz b1 hb1 hnzb1
    · push Not at h2_nz
      obtain ⟨u2, hu2, hzu2⟩ := h2_nz
      have h3_nz : ∀ v ∈ fib i3, ¬ G.Adj z v := fun v hv hzv => by
        have hne : u2 ≠ v := fun h => Finset.disjoint_left.mp (hfib_disj i2 i3 hi23) hu2 (h ▸ hv)
        have hsub : ({u2, v} : Finset V) ⊆ G.neighborFinset z ∩ (fib i2 ∪ fib i3) := fun x hx => by
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with hxeq | hxeq
          · rw [hxeq]; exact mem_inter.mpr ⟨(G.mem_neighborFinset z u2).mpr hzu2, mem_union_left _ hu2⟩
          · rw [hxeq]; exact mem_inter.mpr ⟨(G.mem_neighborFinset z v).mpr hzv, mem_union_right _ hv⟩
        have := card_le_card hsub; rw [card_pair hne] at this; omega
      have hex2 : ∃ b1 ∈ fib i2, ¬ G.Adj z b1 := by
        by_contra hall; push Not at hall
        have hsub : fib i2 ⊆ G.neighborFinset z ∩ (fib i2 ∪ fib i3) := fun v hv =>
          mem_inter.mpr ⟨(G.mem_neighborFinset z v).mpr (hall v hv), mem_union_left _ hv⟩
        have := card_le_card hsub; omega
      obtain ⟨b1, hb1, hnzb1⟩ := hex2
      exact k3_1122_traceable G z hrest hn10 S hzS hS3 w0 w1 hw01 hw0z hw1z hw0S hw1S
        hw0_full.1 hw0_full.2 hw1_full.2 (fib i3) (fib i2) hF3c hF2c (hfib_disj i3 i2 hi23.symm)
        (hfib_disjS i3) (hfib_disjS i2) (hfib_hz i3) (hfib_hz i2) hw03 hw13 hw02 hw12
        (hfib_closed i3) (hfib_closed i2) h3_nz b1 hb1 hnzb1

/-! ### Case 4: `S.card = 4` (`Δ = 2, n = 10`) -/

private lemma delZ_s4_k4 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hn2 : Fintype.card V ≤ 10) (hLs : Ls G < 8)
    (S : Finset V) (hzS : z ∉ S) (hS4 : S.card = 4)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 5) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    IsTraceable G := by
  let W : Finset V := Finset.univ \ insert z S
  have hW_card : W.card = Fintype.card V - 5 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, card_insert_of_notMem hzS, hS4]
  have hcard_dom : Fintype.card {w : V // w ≠ z ∧ w ∉ S} = W.card := by
    rw [Fintype.card_subtype]
    congr 1; ext w; simp [W, mem_sdiff, mem_insert, not_or]
  have hge5 : 5 ≤ W.card := by
    have := Fintype.card_le_of_surjective f hf; rw [Fintype.card_fin, hcard_dom] at this; omega
  have hn10 : Fintype.card V = 10 := by omega
  have hW5 : W.card = 5 := by omega
  have hfinj : Function.Injective f :=
    ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf, by rw [hcard_dom, Fintype.card_fin]; omega⟩).1
  have hzW : z ∉ W := fun h => (mem_sdiff.mp h).2 (mem_insert_self z S)
  have hdisjWS : Disjoint W S := Finset.disjoint_left.mpr fun w hw hwS =>
    (mem_sdiff.mp hw).2 (mem_insert_of_mem hwS)
  have hW_indep : ∀ u ∈ W, ∀ v ∈ W, ¬ G.Adj u v := fun u hu v hv huv => by
    have hu' : u ≠ z ∧ u ∉ S := by
      have := (mem_sdiff.mp hu).2; simp only [mem_insert, not_or] at this; exact this
    have hv' : v ≠ z ∧ v ∉ S := by
      have := (mem_sdiff.mp hv).2; simp only [mem_insert, not_or] at this; exact this
    exact huv.ne (congrArg Subtype.val (hfinj (hno ⟨u, hu'⟩ ⟨v, hv'⟩ huv)))
  have hW_sub_S : ∀ w ∈ W, G.neighborFinset w ⊆ insert z S := fun w hw x hx => by
    have hadj := (G.mem_neighborFinset w x).mp hx
    by_contra hxnot
    have hxW : x ∈ W := mem_sdiff.mpr ⟨mem_univ x, hxnot⟩
    exact hW_indep w hw x hxW hadj
  have hW_degS : ∀ w ∈ W, 3 ≤ (G.neighborFinset w ∩ S).card := fun w hw => by
    have hwz : w ≠ z := fun h => hzW (h ▸ hw)
    have hdeg := hrest w hwz; rw [← G.card_neighborFinset_eq_degree] at hdeg
    have hsub : G.neighborFinset w ⊆ (G.neighborFinset w ∩ S) ∪ {z} := fun x hx => by
      rcases mem_insert.mp (hW_sub_S w hw hx) with rfl | hxS
      · exact mem_union_right _ (mem_singleton_self _)
      · exact mem_union_left _ (mem_inter.mpr ⟨hx, hxS⟩)
    have := (card_le_card hsub).trans (card_union_le _ _); rw [card_singleton] at this; omega
  have hW_full : ∀ w ∈ W, ¬ G.Adj z w → ∀ s ∈ S, G.Adj s w := fun w hw hnz => by
    have hwz : w ≠ z := fun h => hzW (h ▸ hw)
    have hdeg := hrest w hwz; rw [← G.card_neighborFinset_eq_degree] at hdeg
    have hsub : G.neighborFinset w ⊆ S := fun x hx => by
      rcases mem_insert.mp (hW_sub_S w hw hx) with rfl | hxS
      · exact absurd ((G.mem_neighborFinset w x).mp hx).symm hnz
      · exact hxS
    have heq : G.neighborFinset w = S := Finset.eq_of_subset_of_card_le hsub (by omega)
    intro s hs; exact ((G.mem_neighborFinset w s).mp (heq ▸ hs)).symm
  by_cases hex_wz : ∃ wz ∈ W, G.Adj z wz
  · obtain ⟨wz, hwzW, hzwz⟩ := hex_wz
    let W' := W.erase wz
    have hW'4 : W'.card = 4 := by rw [card_erase_of_mem hwzW, hW5]
    let Unz := W'.filter (fun w => ¬ G.Adj z w)
    have hUnz_ge2 : 2 ≤ Unz.card := by
      have hsplit := Finset.card_filter_add_card_filter_not (s := W') (p := fun w => G.Adj z w)
      have hsub : insert wz (W'.filter (fun w => G.Adj z w)) ⊆ G.neighborFinset z := fun x hx => by
        rcases mem_insert.mp hx with hxeq | hx'
        · rw [hxeq]; exact (G.mem_neighborFinset z wz).mpr hzwz
        · exact (G.mem_neighborFinset z x).mpr (mem_filter.mp hx').2
      have hnotm : wz ∉ W'.filter (fun w => G.Adj z w) := fun h =>
        (mem_erase.mp (mem_filter.mp h).1).1 rfl
      have hle := card_le_card hsub
      rw [card_insert_of_notMem hnotm, G.card_neighborFinset_eq_degree] at hle
      dsimp only [Unz]; omega
    obtain ⟨u1, hu1_f⟩ := card_pos.mp (by omega : 0 < Unz.card)
    obtain ⟨u2, hu2_f⟩ := card_pos.mp (by rw [card_erase_of_mem hu1_f]; omega : 0 < (Unz.erase u1).card)
    have hu12 : u1 ≠ u2 := (mem_erase.mp hu2_f).1.symm
    have hu1W' : u1 ∈ W' := (mem_filter.mp hu1_f).1
    have hu2W' : u2 ∈ W' := (mem_filter.mp (mem_erase.mp hu2_f).2).1
    have hu1_nz : ¬ G.Adj z u1 := (mem_filter.mp hu1_f).2
    have hu2_nz : ¬ G.Adj z u2 := (mem_filter.mp (mem_erase.mp hu2_f).2).2
    have hu1W : u1 ∈ W := (mem_erase.mp hu1W').2
    have hu2W : u2 ∈ W := (mem_erase.mp hu2W').2
    have hu1_wz : u1 ≠ wz := (mem_erase.mp hu1W').1
    have hu2_wz : u2 ≠ wz := (mem_erase.mp hu2W').1
    have hrem2 : ((W'.erase u1).erase u2).card = 2 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hu12.symm, hu2W'⟩), card_erase_of_mem hu1W', hW'4]
    obtain ⟨v1, v2, hv12, hrem_eq⟩ := Finset.card_eq_two.mp hrem2
    have hv1_rem : v1 ∈ (W'.erase u1).erase u2 := by simp [hrem_eq]
    have hv2_rem : v2 ∈ (W'.erase u1).erase u2 := by simp [hrem_eq]
    have hv1_u2 : v1 ≠ u2 := (mem_erase.mp hv1_rem).1
    have hv1_u1 : v1 ≠ u1 := (mem_erase.mp (mem_erase.mp hv1_rem).2).1
    have hv1W' : v1 ∈ W' := (mem_erase.mp (mem_erase.mp hv1_rem).2).2
    have hv1_wz : v1 ≠ wz := (mem_erase.mp hv1W').1
    have hv1W : v1 ∈ W := (mem_erase.mp hv1W').2
    have hv2_u2 : v2 ≠ u2 := (mem_erase.mp hv2_rem).1
    have hv2_u1 : v2 ≠ u1 := (mem_erase.mp (mem_erase.mp hv2_rem).2).1
    have hv2W' : v2 ∈ W' := (mem_erase.mp (mem_erase.mp hv2_rem).2).2
    have hv2_wz : v2 ≠ wz := (mem_erase.mp hv2W').1
    have hv2W : v2 ∈ W := (mem_erase.mp hv2W').2
    -- Greedy choice of distinct `s1, s2, s3, s4 ∈ S`
    have h1_pos : 0 < ((G.neighborFinset wz ∩ S) ∩ (G.neighborFinset v1 ∩ S)).card := by
      have hun := card_union_add_card_inter (G.neighborFinset wz ∩ S) (G.neighborFinset v1 ∩ S)
      have hsub : (G.neighborFinset wz ∩ S) ∪ (G.neighborFinset v1 ∩ S) ⊆ S :=
        union_subset inter_subset_right inter_subset_right
      have hle := card_le_card hsub
      have := hW_degS wz hwzW; have := hW_degS v1 hv1W; omega
    obtain ⟨s1, hs1m⟩ := card_pos.mp h1_pos
    have hs1S : s1 ∈ S := (mem_inter.mp (mem_inter.mp hs1m).1).2
    have hs1_wz : G.Adj wz s1 := (G.mem_neighborFinset wz s1).mp (mem_inter.mp (mem_inter.mp hs1m).1).1
    have hs1_v1 : G.Adj s1 v1 := ((G.mem_neighborFinset v1 s1).mp (mem_inter.mp (mem_inter.mp hs1m).2).1).symm
    let S1 := S.erase s1
    have hS1_3 : S1.card = 3 := by rw [card_erase_of_mem hs1S, hS4]
    have hdeg_S1 : ∀ w ∈ W, 2 ≤ (G.neighborFinset w ∩ S1).card := fun w hw => by
      have hsub : (G.neighborFinset w ∩ S).erase s1 ⊆ G.neighborFinset w ∩ S1 := fun x hx =>
        mem_inter.mpr ⟨(mem_inter.mp (mem_erase.mp hx).2).1,
          mem_erase.mpr ⟨(mem_erase.mp hx).1, (mem_inter.mp (mem_erase.mp hx).2).2⟩⟩
      have h1 := card_le_card hsub
      have h2 : (G.neighborFinset w ∩ S).card - 1 ≤ ((G.neighborFinset w ∩ S).erase s1).card := by
        by_cases hm : s1 ∈ G.neighborFinset w ∩ S
        · rw [card_erase_of_mem hm]
        · rw [erase_eq_of_notMem hm]; omega
      have := hW_degS w hw; omega
    have h2_pos : 0 < ((G.neighborFinset v1 ∩ S1) ∩ (G.neighborFinset v2 ∩ S1)).card := by
      have hun := card_union_add_card_inter (G.neighborFinset v1 ∩ S1) (G.neighborFinset v2 ∩ S1)
      have hsub : (G.neighborFinset v1 ∩ S1) ∪ (G.neighborFinset v2 ∩ S1) ⊆ S1 :=
        union_subset inter_subset_right inter_subset_right
      have hle := card_le_card hsub
      have := hdeg_S1 v1 hv1W; have := hdeg_S1 v2 hv2W; omega
    obtain ⟨s2, hs2m⟩ := card_pos.mp h2_pos
    have hs2S1 : s2 ∈ S1 := (mem_inter.mp (mem_inter.mp hs2m).1).2
    have hs2S : s2 ∈ S := (mem_erase.mp hs2S1).2
    have hs12 : s1 ≠ s2 := (mem_erase.mp hs2S1).1.symm
    have hs2_v1 : G.Adj v1 s2 := (G.mem_neighborFinset v1 s2).mp (mem_inter.mp (mem_inter.mp hs2m).1).1
    have hs2_v2 : G.Adj s2 v2 := ((G.mem_neighborFinset v2 s2).mp (mem_inter.mp (mem_inter.mp hs2m).2).1).symm
    let S2 := S1.erase s2
    have hS2_2 : S2.card = 2 := by rw [card_erase_of_mem hs2S1, hS1_3]
    have h3_pos : 0 < (G.neighborFinset v2 ∩ S2).card := by
      have hsub : (G.neighborFinset v2 ∩ S1).erase s2 ⊆ G.neighborFinset v2 ∩ S2 := fun x hx =>
        mem_inter.mpr ⟨(mem_inter.mp (mem_erase.mp hx).2).1,
          mem_erase.mpr ⟨(mem_erase.mp hx).1, (mem_inter.mp (mem_erase.mp hx).2).2⟩⟩
      have h1 := card_le_card hsub
      have h2 : (G.neighborFinset v2 ∩ S1).card - 1 ≤ ((G.neighborFinset v2 ∩ S1).erase s2).card := by
        by_cases hm : s2 ∈ G.neighborFinset v2 ∩ S1
        · rw [card_erase_of_mem hm]
        · rw [erase_eq_of_notMem hm]; omega
      have := hdeg_S1 v2 hv2W; omega
    obtain ⟨s3, hs3m⟩ := card_pos.mp h3_pos
    have hs3S2 : s3 ∈ S2 := (mem_inter.mp hs3m).2
    have hs3S1 : s3 ∈ S1 := (mem_erase.mp hs3S2).2
    have hs3S : s3 ∈ S := (mem_erase.mp hs3S1).2
    have hs23 : s2 ≠ s3 := (mem_erase.mp hs3S2).1.symm
    have hs13 : s1 ≠ s3 := (mem_erase.mp hs3S1).1.symm
    have hs3_v2 : G.Adj v2 s3 := (G.mem_neighborFinset v2 s3).mp (mem_inter.mp hs3m).1
    have hS3_1 : (S2.erase s3).card = 1 := by rw [card_erase_of_mem hs3S2, hS2_2]
    obtain ⟨s4, hs4_eq⟩ := Finset.card_eq_one.mp hS3_1
    have hs4m : s4 ∈ S2.erase s3 := by rw [hs4_eq]; exact mem_singleton_self s4
    have hs34 : s3 ≠ s4 := (mem_erase.mp hs4m).1.symm
    have hs4S2 : s4 ∈ S2 := (mem_erase.mp hs4m).2
    have hs24 : s2 ≠ s4 := (mem_erase.mp hs4S2).1.symm
    have hs4S1 : s4 ∈ S1 := (mem_erase.mp hs4S2).2
    have hs14 : s1 ≠ s4 := (mem_erase.mp hs4S1).1.symm
    have hs4S : s4 ∈ S := (mem_erase.mp hs4S1).2
    have hne_zW : ∀ w ∈ W, z ≠ w := fun w hw h => hzW (h ▸ hw)
    have hne_zS : ∀ s ∈ S, z ≠ s := fun s hs h => hzS (h ▸ hs)
    have hne_WS : ∀ w ∈ W, ∀ s ∈ S, w ≠ s := fun w hw s hs h => Finset.disjoint_left.mp hdisjWS hw (h ▸ hs)
    let L : List V := [z, wz, s1, v1, s2, v2, s3, u1, s4, u2]
    have hLnodup : L.Nodup := by
      simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨hne_zW wz hwzW, hne_zS s1 hs1S, hne_zW v1 hv1W, hne_zS s2 hs2S, hne_zW v2 hv2W,
              hne_zS s3 hs3S, hne_zW u1 hu1W, hne_zS s4 hs4S, hne_zW u2 hu2W⟩,
             ⟨hne_WS wz hwzW s1 hs1S, hv1_wz.symm, hne_WS wz hwzW s2 hs2S, hv2_wz.symm,
              hne_WS wz hwzW s3 hs3S, hu1_wz.symm, hne_WS wz hwzW s4 hs4S, hu2_wz.symm⟩,
             ⟨(hne_WS v1 hv1W s1 hs1S).symm, hs12, (hne_WS v2 hv2W s1 hs1S).symm, hs13,
              (hne_WS u1 hu1W s1 hs1S).symm, hs14, (hne_WS u2 hu2W s1 hs1S).symm⟩,
             ⟨hne_WS v1 hv1W s2 hs2S, hv12, hne_WS v1 hv1W s3 hs3S, hv1_u1, hne_WS v1 hv1W s4 hs4S, hv1_u2⟩,
             ⟨(hne_WS v2 hv2W s2 hs2S).symm, hs23, (hne_WS u1 hu1W s2 hs2S).symm, hs24,
              (hne_WS u2 hu2W s2 hs2S).symm⟩,
             ⟨hne_WS v2 hv2W s3 hs3S, hv2_u1, hne_WS v2 hv2W s4 hs4S, hv2_u2⟩,
             ⟨(hne_WS u1 hu1W s3 hs3S).symm, hs34, (hne_WS u2 hu2W s3 hs3S).symm⟩,
             ⟨hne_WS u1 hu1W s4 hs4S, hu12⟩,
             (hne_WS u2 hu2W s4 hs4S).symm⟩
    have hLchain : L.IsChain G.Adj := by
      simp only [L, List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨hzwz, hs1_wz, hs1_v1, hs2_v1, hs2_v2, hs3_v2,
             hW_full u1 hu1W hu1_nz s3 hs3S, (hW_full u1 hu1W hu1_nz s4 hs4S).symm,
             hW_full u2 hu2W hu2_nz s4 hs4S⟩
    exact isTraceable_of_list G L (by simp [L]; omega) (by simp [L]) hLnodup hLchain
  · -- `N(z) ∩ W = ∅`: every `w ∈ W` hits all of `S`, `z` hits some `s1 ∈ S`, so `{w0, s1}` is a CDS of size 2.
    exfalso
    push Not at hex_wz
    obtain ⟨w0, hw0W⟩ := card_pos.mp (by omega : 0 < W.card)
    obtain ⟨p⟩ := hConn z w0
    cases p with
    | nil => exact absurd hw0W hzW
    | cons hzs1 _ =>
      rename_i s1 _
      have hs1S : s1 ∈ S := by
        by_contra hnot
        have hs1z : s1 ≠ z := hzs1.ne.symm
        have hs1W : s1 ∈ W := mem_sdiff.mpr ⟨mem_univ s1, by simp [hs1z, hnot]⟩
        exact hex_wz s1 hs1W hzs1
      have hw0s1 : G.Adj w0 s1 := (hW_full w0 hw0W (hex_wz w0 hw0W) s1 hs1S).symm
      have hls := ls_ge_card_sub_two_of_pair_cds G w0 s1 hw0s1 fun v => by
        by_cases hvz : v = z
        · exact Or.inr (Or.inr (Or.inr (hvz ▸ hzs1.symm)))
        · by_cases hvS : v ∈ S
          · exact Or.inr (Or.inr (Or.inl (hW_full w0 hw0W (hex_wz w0 hw0W) v hvS).symm))
          · have hvW : v ∈ W := mem_sdiff.mpr ⟨mem_univ v, by simp [hvz, hvS]⟩
            exact Or.inr (Or.inr (Or.inr (hW_full v hvW (hex_wz v hvW) s1 hs1S)))
      have h8 : (8 : ℝ) ≤ ((Fintype.card V - 2 : ℕ) : ℝ) := by exact_mod_cast (show 8 ≤ Fintype.card V - 2 by omega)
      linarith

/-! ### Main Theorem -/

/-- **Unconditional `s = 4, 9 ≤ n ≤ 10` (`Δ ∈ {1, 2}`) closure (0 sorry, 0 custom axioms)** -/
theorem delZ_close_s4_9to10 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hn1 : 9 ≤ Fintype.card V) (hn2 : Fintype.card V ≤ 10)
    (hLs : Ls G < 8) : IsTraceable G := by
  set Δ := Fintype.card V - 8 with hΔ_def
  have hΔ1 : 1 ≤ Δ := by omega
  have hΔ2 : Δ ≤ 2 := by omega
  have hn_eq : Fintype.card V = 2 * 4 + Δ := by omega
  by_cases htough : IsOneTough (G.induce {v : V | v ≠ z})
  · exact delZ_traceable_of_oneTough_le_2s3 G hConn z (s := 4) (Δ := Δ)
      (by omega) hΔ1 (by omega) (by omega) hrest hn_eq htough
  · unfold IsOneTough at htough; push Not at htough
    obtain ⟨S', hS'_ne, f', hf', hno'⟩ := htough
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
    have hS_ub : S.card ≤ 4 := by
      have hcard_dom : Fintype.card {w : V // w ≠ z ∧ w ∉ S} = Fintype.card V - 1 - S.card := by
        rw [Fintype.card_subtype]
        have heq : (Finset.univ.filter (fun w : V => w ≠ z ∧ w ∉ S)) = Finset.univ \ insert z S := by
          ext w; simp [mem_sdiff, mem_insert, not_or]
        rw [heq, Finset.card_sdiff_of_subset (subset_univ _), card_univ, card_insert_of_notMem hzS]; omega
      have hle := Fintype.card_le_of_surjective f hf
      rw [Fintype.card_fin, hcard_dom] at hle; omega
    have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr hS_ne
    by_cases hk1 : S.card = 1
    · let f2 : {w : V // w ≠ z ∧ w ∉ S} → Fin 2 := fun w => Fin.cast (by omega : S.card + 1 = 2) (f w)
      have hf2 : Function.Surjective f2 := fun i => by
        obtain ⟨w, hw⟩ := hf (Fin.cast (by omega : 2 = S.card + 1) i)
        exact ⟨w, by dsimp only [f2]; rw [hw]; exact Fin.ext (by simp)⟩
      have hno2 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f2 u = f2 v := fun u v huv => by
        dsimp only [f2]; rw [hno u v huv]
      exact delZ_s4_k1 G hConn z hrest hdz hn1 hn2 hLs S hzS hk1 f2 hf2 hno2
    · by_cases hk2 : S.card = 2
      · let f3 : {w : V // w ≠ z ∧ w ∉ S} → Fin 3 := fun w => Fin.cast (by omega : S.card + 1 = 3) (f w)
        have hf3 : Function.Surjective f3 := fun i => by
          obtain ⟨w, hw⟩ := hf (Fin.cast (by omega : 3 = S.card + 1) i)
          exact ⟨w, by dsimp only [f3]; rw [hw]; exact Fin.ext (by simp)⟩
        have hno3 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f3 u = f3 v := fun u v huv => by
          dsimp only [f3]; rw [hno u v huv]
        exact False.elim (delZ_s4_k2_absurd G z hrest hdz hn2 S hzS hk2 f3 hf3 hno3)
      · by_cases hk3 : S.card = 3
        · let f4 : {w : V // w ≠ z ∧ w ∉ S} → Fin 4 := fun w => Fin.cast (by omega : S.card + 1 = 4) (f w)
          have hf4 : Function.Surjective f4 := fun i => by
            obtain ⟨w, hw⟩ := hf (Fin.cast (by omega : 4 = S.card + 1) i)
            exact ⟨w, by dsimp only [f4]; rw [hw]; exact Fin.ext (by simp)⟩
          have hno4 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f4 u = f4 v := fun u v huv => by
            dsimp only [f4]; rw [hno u v huv]
          exact delZ_s4_k3 G z hrest hdz hn1 hn2 S hzS hk3 f4 hf4 hno4
        · have hk4 : S.card = 4 := by omega
          let f5 : {w : V // w ≠ z ∧ w ∉ S} → Fin 5 := fun w => Fin.cast (by omega : S.card + 1 = 5) (f w)
          have hf5 : Function.Surjective f5 := fun i => by
            obtain ⟨w, hw⟩ := hf (Fin.cast (by omega : 5 = S.card + 1) i)
            exact ⟨w, by dsimp only [f5]; rw [hw]; exact Fin.ext (by simp)⟩
          have hno5 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f5 u = f5 v := fun u v huv => by
            dsimp only [f5]; rw [hno u v huv]
          exact delZ_s4_k4 G hConn z hrest hdz hn2 hLs S hzS hk4 f5 hf5 hno5

end WOWII190
