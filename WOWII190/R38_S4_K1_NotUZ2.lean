import WOWII190.R38_S4_K1_Core
import WOWII190.R38_S4_FiberDelta
import WOWII190.DelZ_S4_11to16_NonTough
import WOWII190.OreTraceable
import WOWII190.DelZ_OneTough_K1

/-!
# `R38_S4_K1_NotUZ2.lean` — the `(3, 6)` cell of the `k = 1`, `u ≁ z` branch is traceable

In the `(3, 6)` cell (`n = 11`) the `3`-fibre `X` is a `K₃` every vertex of which is
adjacent to both `u` and `z`, the `6`-fibre `Y` has **no** `z`-neighbour, every vertex of `Y`
has `≥ 3` internal neighbours and every non-`N(u)` vertex of `Y` has `≥ 4`.  Hence `Y` is
Ore-Hamiltonian (`δ ≥ 3 = |Y| / 2`), so it has a Hamiltonian cycle, and the Hamiltonian
cycle of `G.induce Y`, rotated at an `N(u)`-vertex, gives a Hamiltonian path of `Y`
starting at a vertex adjacent to `u`.  Prepending `u`, the three `K₃`-vertices and `z`
yields a Hamiltonian path of `G`:

```
z - x1 - x2 - x3 - u - [Hamiltonian path of Y from a ∈ N(u) ∩ Y]
```

Main results:

* `delZ_s4_k1_traceable_36` — the socket `hE1_notuz_rest` restricted to the cell
  `(|C₀|, |C₁|) = (3, 6)` (`n = 11`);
* `delZ_s4_k1_traceable_63` — the same with the two fibres swapped.

0 sorry, no custom axioms, no `native_decide`.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### A Hamiltonian cycle on a fibre gives a Hamiltonian path starting at a chosen index -/

/-- **Ore on a finset.**  A `≥ 3`-vertex finset `Y` with the Ore condition carries a
Hamiltonian cycle in its induced graph. -/
private lemma exists_hamCycle_bij {G : SimpleGraph V} [DecidableRel G.Adj]
    (Y : Finset V) (h3 : 3 ≤ Y.card)
    (hore : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → ¬ G.Adj x y →
      Y.card ≤ (G.neighborFinset x ∩ Y).card + (G.neighborFinset y ∩ Y).card) :
    Nonempty (CycleVec (G.induce (Y : Set V)) Y.card) := by
  classical
  let H := G.induce (Y : Set V)
  have hcard : Fintype.card (Y : Set V) = Y.card := Fintype.card_coe Y
  have hdeg : ∀ x : (Y : Set V), H.degree x = (G.neighborFinset x.1 ∩ Y).card := by
    intro x
    rw [← H.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
    · intro w hw
      exact Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset x.1 w.1).mpr ((H.mem_neighborFinset x w).mp hw), w.2⟩
    · intro w1 _ w2 _ h; exact Subtype.ext h
    · intro y hy
      exact ⟨⟨y, (Finset.mem_inter.mp hy).2⟩,
        (H.mem_neighborFinset x ⟨y, (Finset.mem_inter.mp hy).2⟩).mpr
          ((G.mem_neighborFinset x.1 y).mp (Finset.mem_inter.mp hy).1), rfl⟩
  obtain ⟨Q⟩ := exists_hamCycle_of_ore H (by rw [hcard]; exact h3) (fun x y hxy hna => by
    rw [hcard, hdeg x, hdeg y]
    exact hore x.1 x.2 y.1 y.2 (fun h => hxy (Subtype.ext h)) hna)
  exact ⟨hcard ▸ Q⟩

private lemma pathVec_of_cycleVec {G : SimpleGraph V} [DecidableRel G.Adj]
    (Y : Finset V) (hY3 : 3 ≤ Y.card)
    (Q : CycleVec (G.induce (Y : Set V)) Y.card) (r : Fin Y.card) :
    ∃ P : PathVec G (Y.card - 1),
      P.f 0 = (Q.f r).1 ∧ (∀ i, P.f i ∈ Y) := by
  classical
  let m : ℕ := Y.card
  have hm3 : 3 ≤ m := hY3
  let g : Fin (m - 1 + 1) → V :=
    fun i => (Q.f ⟨(r.1 + i.1) % m, Nat.mod_lt _ (by omega)⟩).1
  have hmod : ∀ a b : ℕ, a < m → b < m → (r.1 + a) % m = (r.1 + b) % m → a = b := by
    intro a b ha hb h
    have hr := r.2
    by_cases h1 : r.1 + a < m <;> by_cases h2 : r.1 + b < m
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
      omega
    · rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
      omega
  have hginj : Function.Injective g := by
    intro i j hij
    have hi : i.1 < m := by omega
    have hj : j.1 < m := by omega
    dsimp only [g] at hij
    have hfin := congrArg Fin.val (Q.inj (Subtype.ext hij))
    dsimp only at hfin
    exact Fin.ext (hmod i.1 j.1 hi hj hfin)
  have hgadj : ∀ i : Fin (m - 1), G.Adj (g i.castSucc) (g i.succ) := by
    intro i
    have hidx : (r.1 + (i.succ : Fin (m - 1 + 1)).1) % m
        = ((r.1 + (i.castSucc : Fin (m - 1 + 1)).1) % m + 1) % m := by
      have h1 : (i.succ : Fin (m - 1 + 1)).1 = i.1 + 1 := rfl
      have h2 : (i.castSucc : Fin (m - 1 + 1)).1 = i.1 := rfl
      rw [h1, h2, ← Nat.add_assoc, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < m)]
    have hadj := Q.adj (⟨(r.1 + (i.castSucc : Fin (m - 1 + 1)).1) % m,
      Nat.mod_lt _ (by omega)⟩ : Fin m)
    have hfix : (⟨(((r.1 + (i.castSucc : Fin (m - 1 + 1)).1) % m) + 1) % m,
          Nat.mod_lt _ (by omega)⟩ : Fin m)
        = ⟨(r.1 + (i.succ : Fin (m - 1 + 1)).1) % m, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext
      show (((r.1 + (i.castSucc : Fin (m - 1 + 1)).1) % m) + 1) % m
        = (r.1 + (i.succ : Fin (m - 1 + 1)).1) % m
      exact hidx.symm
    have hsub := congrArg Q.f hfix
    rw [hsub] at hadj
    exact hadj
  have hfin : (⟨(r.1 + (0 : Fin (m - 1 + 1)).1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = r := by
    apply Fin.ext
    show (r.1 + (0 : Fin (m - 1 + 1)).1) % m = r.1
    have hzero : (0 : Fin (m - 1 + 1)).1 = 0 := rfl
    rw [hzero, Nat.add_zero, Nat.mod_eq_of_lt r.2]
  have hg0 : (⟨g, hginj, hgadj⟩ : PathVec G (m - 1)).f 0 = (Q.f r).1 := by
    have h1 : (⟨g, hginj, hgadj⟩ : PathVec G (m - 1)).f 0
        = (Q.f ⟨(r.1 + (0 : Fin (m - 1 + 1)).1) % m, Nat.mod_lt _ (by omega)⟩).1 := rfl
    rw [h1]
    exact congrArg (fun x : Fin m => (Q.f x).1) hfin
  exact ⟨⟨g, hginj, hgadj⟩, hg0, fun i => (Q.f _).2⟩

/-! ### Prepending a vertex to a `PathVec` -/

private lemma consHead_mem {G : SimpleGraph V} {k : ℕ} (P : PathVec G k) (x : V)
    (hx : ∀ i, P.f i ≠ x) (hadj : G.Adj x (P.f 0)) (S : Finset V)
    (hPS : ∀ i, P.f i ∈ S) : ∀ i, (P.consHead x hx hadj).f i ∈ insert x S := by
  intro i
  by_cases hi : i.1 = 0
  · have h' : (P.consHead x hx hadj).f i = x := by
      dsimp only [PathVec.consHead]
      simp [hi]
    rw [h']
    exact Finset.mem_insert_self x S
  · have h' : (P.consHead x hx hadj).f i = P.f ⟨i.1 - 1, by omega⟩ := by
      dsimp only [PathVec.consHead]
      simp [hi]
    rw [h']
    exact Finset.mem_insert_of_mem (hPS _)

private lemma consHead_f_zero {G : SimpleGraph V} {k : ℕ} (P : PathVec G k) (x : V)
    (hx : ∀ i, P.f i ≠ x) (hadj : G.Adj x (P.f 0)) :
    (P.consHead x hx hadj).f 0 = x := by
  dsimp only [PathVec.consHead]
  simp

/-! ### The `(3, 6)` cell -/

/-- **`(3, 6)` cell traceable.**  `X` is the `3`-fibre (a `K₃` all of whose vertices are
adjacent to both `u` and `z`), `Y` the `6`-fibre, and `u ≁ z`. -/
theorem delZ_s4_k1_traceable_3_6_aux (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z u : V) (huz_ne : u ≠ z) (hnotuz : ¬ G.Adj u z)
    (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v) (hdz : G.degree z < 4)
    (X Y : Finset V)
    (hzX : z ∉ X) (hzY : z ∉ Y) (huX : u ∉ X) (huY : u ∉ Y)
    (hdisj : Disjoint X Y)
    (hpart : ∀ v : V, v ≠ z → v ≠ u → v ∈ X ∨ v ∈ Y)
    (hnoXY : ∀ a' ∈ X, ∀ b' ∈ Y, ¬ G.Adj a' b')
    (hcard : X.card + Y.card + 2 = Fintype.card V)
    (hX3 : X.card = 3) (hY6 : Y.card = 6)
    (hXmin : ∀ v ∈ X, 2 ≤ (G.neighborFinset v ∩ X).card) :
    IsTraceable G := by
  classical
  have hXclique : ∀ v ∈ X, ∀ w ∈ X, w ≠ v → G.Adj v w := by
    intro v hv w hw hwv
    have hsub : G.neighborFinset v ∩ X ⊆ X.erase v := by
      intro t ht
      have htX : t ∈ X := (Finset.mem_inter.mp ht).2
      have hadj : G.Adj v t := (G.mem_neighborFinset v t).mp (Finset.mem_inter.mp ht).1
      exact Finset.mem_erase.mpr ⟨fun h => G.loopless.irrefl v (h ▸ hadj), htX⟩
    have hcard2 : (X.erase v).card = 2 := by
      rw [Finset.card_erase_of_mem hv, hX3]
    have hle := Finset.card_le_card hsub
    rw [hcard2] at hle
    have h2 := hXmin v hv
    have heq : G.neighborFinset v ∩ X = X.erase v :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have hw' : w ∈ G.neighborFinset v ∩ X := by
      rw [heq]
      exact Finset.mem_erase.mpr ⟨hwv, hw⟩
    exact (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw').1
  have hXu : ∀ v ∈ X, G.Adj v u ∧ G.Adj v z := by
    intro v hv
    have hsub : G.neighborFinset v ⊆ insert u (insert z (X.erase v)) := by
      intro w hw
      have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
      by_cases hwz : w = z
      · rw [hwz]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self z _)
      by_cases hwu : w = u
      · rw [hwu]; exact Finset.mem_insert_self u _
      rcases hpart w hwz hwu with hwX | hwY
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨fun h => G.loopless.irrefl v (h ▸ hadj), hwX⟩))
      · exact absurd (hnoXY v hv w hwY hadj) (by simp)
    have hXe : (X.erase v).card = 2 := by
      rw [Finset.card_erase_of_mem hv, hX3]
    have hu_not : u ∉ insert z (X.erase v) := by
      intro h
      rcases Finset.mem_insert.mp h with h1 | h1
      · exact huz_ne h1
      · exact huX (Finset.mem_of_mem_erase h1)
    have hz_not : z ∉ X.erase v := fun h => hzX (Finset.mem_of_mem_erase h)
    have hcard4 : (insert u (insert z (X.erase v))).card = 4 := by
      rw [Finset.card_insert_of_notMem hu_not, Finset.card_insert_of_notMem hz_not, hXe]
    have hdeg := hrest v (fun h => hzX (h ▸ hv))
    have hdeg' : 4 ≤ (G.neighborFinset v).card := by
      rw [G.card_neighborFinset_eq_degree]; exact hdeg
    have hle := Finset.card_le_card hsub
    rw [hcard4] at hle
    have heq : G.neighborFinset v = insert u (insert z (X.erase v)) :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    constructor
    · exact (G.mem_neighborFinset v u).mp (heq ▸ Finset.mem_insert_self u _)
    · exact (G.mem_neighborFinset v z).mp
        (heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self z _))
  have hNz : G.neighborFinset z = X := by
    have hXsub : X ⊆ G.neighborFinset z := by
      intro v hv
      exact (G.mem_neighborFinset z v).mpr (hXu v hv).2.symm
    have hdegz : (G.neighborFinset z).card ≤ 3 := by
      rw [G.card_neighborFinset_eq_degree]; omega
    have h3 := Finset.card_le_card hXsub
    rw [hX3] at h3
    exact (Finset.eq_of_subset_of_card_le hXsub (by omega)).symm
  have hZY : ∀ v ∈ Y, ¬ G.Adj v z := by
    intro v hv hadj
    have hmem : v ∈ G.neighborFinset z := (G.mem_neighborFinset z v).mpr hadj.symm
    rw [hNz] at hmem
    exact Finset.disjoint_left.mp hdisj hmem hv
  have hYint : ∀ v ∈ Y, 3 ≤ (G.neighborFinset v ∩ Y).card := by
    intro v hv
    have hsub : G.neighborFinset v ⊆ insert u Y := by
      intro w hw
      have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
      by_cases hwu : w = u
      · rw [hwu]; exact Finset.mem_insert_self u _
      have hwz : w ≠ z := by
        intro h; rw [h] at hadj; exact hZY v hv hadj
      rcases hpart w hwz hwu with hwX | hwY
      · exfalso; exact hnoXY w hwX v hv hadj.symm
      · exact Finset.mem_insert_of_mem hwY
    have hle : (G.neighborFinset v).card ≤ (G.neighborFinset v ∩ Y).card + 1 := by
      have hsub2 : G.neighborFinset v ⊆ (G.neighborFinset v ∩ Y) ∪ {u} := by
        intro w hw
        rcases Finset.mem_insert.mp (hsub hw) with hwu | hwY
        · exact Finset.mem_union_right _ (hwu ▸ Finset.mem_singleton_self u)
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, hwY⟩)
      calc (G.neighborFinset v).card ≤ ((G.neighborFinset v ∩ Y) ∪ {u}).card :=
            Finset.card_le_card hsub2
        _ ≤ (G.neighborFinset v ∩ Y).card + ({u} : Finset V).card := Finset.card_union_le _ _
        _ = (G.neighborFinset v ∩ Y).card + 1 := by rw [Finset.card_singleton]
    have hdeg := hrest v (fun h => hzY (h ▸ hv))
    have hdeg' : 4 ≤ (G.neighborFinset v).card := by
      rw [G.card_neighborFinset_eq_degree]; exact hdeg
    omega
  have hHcard : Fintype.card (Y : Set V) = Y.card := Fintype.card_coe Y
  obtain ⟨Q⟩ := exists_hamCycle_bij Y (by omega) (fun x hx y hy hxy hna => by
    have h1 := hYint x hx
    have h2 := hYint y hy
    show Y.card ≤ (G.neighborFinset x ∩ Y).card + (G.neighborFinset y ∩ Y).card
    omega)
  have hpart' : ∀ v : V, v ≠ z → v ≠ u → v ∈ Y ∨ v ∈ X := by
    intro v h1 h2
    rcases hpart v h1 h2 with h | h
    · exact Or.inr h
    · exact Or.inl h
  have hno' : ∀ a' ∈ Y, ∀ b' ∈ X, ¬ G.Adj a' b' := by
    intro a' ha' b' hb' hadj
    exact hnoXY b' hb' a' ha' hadj.symm
  obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
  obtain ⟨a0, ha0Y, _, hqadj⟩ :=
    delZ_s4_k1_comp_anchor G hConn u z Y X hzY huY hpart' hno' v0 hv0
  have hau : G.Adj a0 u := by
    rcases hqadj with h | h
    · exact h
    · exact absurd h (hZY a0 ha0Y)
  have hsurj : Function.Surjective Q.f := by
    intro y
    by_contra hcon
    push Not at hcon
    have hS : (Finset.univ.image Q.f) ⊆ Finset.univ.erase y := by
      intro z' hz'
      rw [Finset.mem_image] at hz'
      obtain ⟨i, _, rfl⟩ := hz'
      exact Finset.mem_erase.mpr ⟨fun h => hcon i h, Finset.mem_univ _⟩
    have h1 : (Finset.univ.image Q.f).card = Y.card := by
      rw [Finset.card_image_of_injective _ Q.inj, Finset.card_univ, Fintype.card_fin]
    have h2 : (Finset.univ.erase y).card < Y.card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ, hHcard]
      omega
    have h3 := Finset.card_le_card hS
    omega
  obtain ⟨r, hr⟩ := hsurj ⟨a0, ha0Y⟩
  obtain ⟨P, hP0, hPY⟩ := pathVec_of_cycleVec Y (by omega) Q r
  have hP0a : P.f 0 = a0 := by rw [hP0, hr]
  have hu_notin : ∀ i, P.f i ≠ u := fun i h => huY (h ▸ hPY i)
  have hadj_u : G.Adj u (P.f 0) := by rw [hP0a]; exact hau.symm
  let P1 := P.consHead u hu_notin hadj_u
  have hP1mem : ∀ i, P1.f i ∈ insert u Y := consHead_mem P u hu_notin hadj_u Y hPY
  have hP1_0 : P1.f 0 = u := consHead_f_zero P u hu_notin hadj_u
  obtain ⟨x1, x2, x3, h12, h13, h23, hXeq⟩ := Finset.card_eq_three.mp hX3
  have hx1X : x1 ∈ X := by rw [hXeq]; simp
  have hx2X : x2 ∈ X := by rw [hXeq]; simp
  have hx3X : x3 ∈ X := by rw [hXeq]; simp
  have hmem_ne : ∀ v ∈ insert u Y, ∀ w ∈ X, v ≠ w := by
    intro v hv w hw h
    rcases Finset.mem_insert.mp hv with h1 | h1
    · have hwu : w = u := by rw [← h, h1]
      exact huX (hwu ▸ hw)
    · exact Finset.disjoint_left.mp hdisj hw (h ▸ h1)
  have hx3_not : ∀ i, P1.f i ≠ x3 := fun i => hmem_ne _ (hP1mem i) x3 hx3X
  have hadj_x3 : G.Adj x3 (P1.f 0) := by rw [hP1_0]; exact (hXu x3 hx3X).1
  let P2 := P1.consHead x3 hx3_not hadj_x3
  have hP2mem : ∀ i, P2.f i ∈ insert x3 (insert u Y) :=
    consHead_mem P1 x3 hx3_not hadj_x3 (insert u Y) hP1mem
  have hP2_0 : P2.f 0 = x3 := consHead_f_zero P1 x3 hx3_not hadj_x3
  have hx2_not : ∀ i, P2.f i ≠ x2 := by
    intro i h
    rcases Finset.mem_insert.mp (hP2mem i) with h1 | h1
    · exact h23 (h.symm.trans h1)
    · exact hmem_ne _ h1 x2 hx2X h
  have hadj_x2 : G.Adj x2 (P2.f 0) := by
    rw [hP2_0]
    exact hXclique x2 hx2X x3 hx3X (Ne.symm h23)
  let P3 := P2.consHead x2 hx2_not hadj_x2
  have hP3mem : ∀ i, P3.f i ∈ insert x2 (insert x3 (insert u Y)) :=
    consHead_mem P2 x2 hx2_not hadj_x2 (insert x3 (insert u Y)) hP2mem
  have hP3_0 : P3.f 0 = x2 := consHead_f_zero P2 x2 hx2_not hadj_x2
  have hx1_not : ∀ i, P3.f i ≠ x1 := by
    intro i h
    rcases Finset.mem_insert.mp (hP3mem i) with h1 | h1
    · exact h12 (h.symm.trans h1)
    · rcases Finset.mem_insert.mp h1 with h2 | h2
      · exact h13 (h.symm.trans h2)
      · exact hmem_ne _ h2 x1 hx1X h
  have hadj_x1 : G.Adj x1 (P3.f 0) := by
    rw [hP3_0]
    exact hXclique x1 hx1X x2 hx2X (Ne.symm h12)
  let P4 := P3.consHead x1 hx1_not hadj_x1
  have hP4mem : ∀ i, P4.f i ∈ insert x1 (insert x2 (insert x3 (insert u Y))) :=
    consHead_mem P3 x1 hx1_not hadj_x1 (insert x2 (insert x3 (insert u Y))) hP3mem
  have hP4_0 : P4.f 0 = x1 := consHead_f_zero P3 x1 hx1_not hadj_x1
  have hz_notin : ∀ i, P4.f i ≠ z := by
    intro i h
    rcases Finset.mem_insert.mp (hP4mem i) with h1 | h1
    · exact hzX (by rw [← h, h1]; exact hx1X)
    · rcases Finset.mem_insert.mp h1 with h2 | h2
      · exact hzX (by rw [← h, h2]; exact hx2X)
      · rcases Finset.mem_insert.mp h2 with h3 | h3
        · exact hzX (by rw [← h, h3]; exact hx3X)
        · rcases Finset.mem_insert.mp h3 with h4 | h4
          · exact huz_ne (by rw [← h, h4])
          · exact hzY (h ▸ h4)
  have hadj_z : G.Adj z (P4.f 0) := by
    rw [hP4_0]
    exact (hXu x1 hx1X).2.symm
  let P5 := P4.consHead z hz_notin hadj_z
  refine isTraceable_of_pathVec_card G P5 ?_
  omega

/-! ### Socket-shaped statements -/

/-- **Socket `hE1_notuz_rest` on the `(3, 6)` cell** (`n = 11`). -/
theorem delZ_s4_k1_traceable_36 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hn : 11 ≤ Fintype.card V ∧ Fintype.card V ≤ 16)
    (S : Finset V) (hzS : z ∉ S) (hS1 : S.card = 1)
    (hnotuz : ∀ u : V, S = {u} → ¬ G.Adj u z)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 2) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (h3 : (delZ_s4_cutFiber z S f (0 : Fin 2)).card = 3)
    (h6 : (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 6) :
    IsTraceable G := by
  classical
  let C0 : Finset V := Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = 0)
  let C1 : Finset V := Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = 1)
  obtain ⟨u, huz_ne, hSu, hz0, hz1, hu0, hu1, hdisj, hpart, hcard, hno01, hC0_3, hC1_3,
    hC0_min, hC1_min⟩ := delZ_s4_k1_setup G z hrest S hzS hS1 f hf hno
  exact delZ_s4_k1_traceable_3_6_aux G hConn z u huz_ne (hnotuz u hSu) hrest hdz
    C0 C1 hz0 hz1 hu0 hu1 hdisj hpart hno01 hcard h3 h6 hC0_min

/-- **Socket `hE1_notuz_rest` on the `(6, 3)` cell** (`n = 11`, fibres swapped). -/
theorem delZ_s4_k1_traceable_63 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hn : 11 ≤ Fintype.card V ∧ Fintype.card V ≤ 16)
    (S : Finset V) (hzS : z ∉ S) (hS1 : S.card = 1)
    (hnotuz : ∀ u : V, S = {u} → ¬ G.Adj u z)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 2) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (h3 : (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 3)
    (h6 : (delZ_s4_cutFiber z S f (0 : Fin 2)).card = 6) :
    IsTraceable G := by
  classical
  let C0 : Finset V := Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = 0)
  let C1 : Finset V := Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = 1)
  obtain ⟨u, huz_ne, hSu, hz0, hz1, hu0, hu1, hdisj, hpart, hcard, hno01, hC0_3, hC1_3,
    hC0_min, hC1_min⟩ := delZ_s4_k1_setup G z hrest S hzS hS1 f hf hno
  have hpart' : ∀ v : V, v ≠ z → v ≠ u → v ∈ C1 ∨ v ∈ C0 := by
    intro v h1 h2
    rcases hpart v h1 h2 with h | h
    · exact Or.inr h
    · exact Or.inl h
  have hno01' : ∀ a' ∈ C1, ∀ b' ∈ C0, ¬ G.Adj a' b' := by
    intro a' ha' b' hb' hadj
    exact hno01 b' hb' a' ha' hadj.symm
  have hcard' : C1.card + C0.card + 2 = Fintype.card V := by
    rw [add_comm C1.card C0.card]; exact hcard
  exact delZ_s4_k1_traceable_3_6_aux G hConn z u huz_ne (hnotuz u hSu) hrest hdz
    C1 C0 hz1 hz0 hu1 hu0 hdisj.symm hpart' hno01' hcard' h3 h6 hC1_min

#print axioms WOWII190.delZ_s4_k1_traceable_36
#print axioms WOWII190.delZ_s4_k1_traceable_63

end WOWII190
