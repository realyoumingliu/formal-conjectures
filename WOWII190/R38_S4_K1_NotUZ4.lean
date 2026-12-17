import WOWII190.R38_S4_K1_Core
import WOWII190.R38_S4_K1_NotUZ
import WOWII190.R38_S4_FiberDelta
import WOWII190.DelZ_S4_11to16_NonTough
import WOWII190.DelZ_OneTough_K1
import WOWII190.R38_S4_K1_H6

/-!
# `R38_S4_K1_NotUZ4.lean` — the `(4, 6)` cell of the `k = 1`, `u ≁ z` branch

Cell `(|C₀|, |C₁|) = (4, 6)` (`n = 12`) of the socket `hE1_notuz_rest`.

Setting: `C₀ = X` is the `4`-fibre, `C₁ = Y` the `6`-fibre, `u ≁ z`, no edges between `X`
and `Y`, `4 ≤ deg v` for `v ≠ z`, `deg z < 4`, and (from `¬ hcn`) **no vertex of `Y` is
adjacent to both `u` and `z`**.  Consequences:

* every `v ∈ Y` has internal degree `≥ 3`, hence (`exists_hamCycle_bij6`, Ore for cycles
  with threshold `|Y| = 6 ≤ 3 + 3`) `Y` carries a Hamiltonian cycle, and therefore a
  Hamiltonian path of `Y` starting at **any** prescribed vertex of `Y`;
* writing `U_i = N(u) ∩ C_i`, `Z_i = N(z) ∩ C_i`: `Z₁ ∩ U₁ = ∅`, `Z₀ ∪ U₀ = X`
  (every `v ∈ X` has internal degree `≤ 3` and total degree `≥ 4`), `U₀ ≠ ∅`, `deg z ≥ 1`;
* every `v ∈ Y` with internal degree `3` lies in `Z₁ ∪ U₁` (since `ext(v) ≤ 1`);
* `X` is Hamiltonian (`delZ_s4_fiber_le4_hamCycle`), so with its Hamiltonian cycle
  `x₀ x₁ x₂ x₃ x₀` every cycle edge carries a 4-vertex chain in both directions
  (`Chain4`).  From these four chains one gets
  * a crossing chain between any two nonempty `Z ∪ U = X` (`hcross`), and
  * a predecessor / successor chain at any prescribed vertex of `X`.

Case analysis (the `(4, 6)` analogue of `delZ_s4_k1_traceable_4_5_aux`):
`A1` `U₁ ≠ ∅, Z₀ ≠ ∅` → splice `z – [X-chain] – u – [Y-path]` (needs only a `Y`-path
*starting* at some `u₁ ∈ U₁`: from the `Y`-cycle);
`A2` `U₁ ≠ ∅, Z₀ = ∅` → splice `z – [Y-path] – u – [X-chain]` — this needs a Hamiltonian
path of `Y` between some `z₁ ∈ Z₁` and some `u₁ ∈ U₁`, which is **not** a consequence of
Ore in `Y` (`int a + int b ≥ 3 + 3 = 6 < 7 = |Y| + 1`, the culprit being `K₃,₃`); it is
supplied by `hamPath6_of_three` from `R38_S4_K1_H6.lean` (see below);
`B` `U₁ = ∅` → splice `u – [X-chain] – z – [Y-path]` (again a `Y`-path starting at `z₁`,
from the `Y`-cycle).

This is the pure 6-vertex combinatorial statement

`∀ Y' ⊆ V, |Y'| = 6 → (∀ v ∈ Y', 3 ≤ int(v)) → ∀ Z', U' ⊆ Y', Z' ≠ ∅, U' ≠ ∅,
Disjoint Z' U' → (∀ v ∈ Y', int v = 3 → v ∈ Z' ∪ U') → ∃ z₁ ∈ Z', ∃ u₁ ∈ U'`,
a Hamiltonian path of `G` from `z₁` to `u₁` inside `Y'`,

which is proved **unconditionally** in `R38_S4_K1_H6.lean` as
`WOWII190.hamPath6_of_three`.  (It is not a consequence of `hamPath_in_finset_of_ore`:
`K₃,₃` has `int = 3` everywhere, so the Ore threshold `7` fails; the proof of
`hamPath6_of_three` first reduces to the `5`-vertex core `path5_deg`, then handles the
adjacent and non-adjacent `3`-`3` pairs by degree forcing.)

Main results:

* `delZ_s4_k1_traceable_46` — socket `hE1_notuz_rest` on `(|C₀|, |C₁|) = (4, 6)`;
* `delZ_s4_k1_traceable_64` — the same with the two fibres swapped.

0 sorry, no custom axioms, no `native_decide`.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Small `PathVec` / walk helpers -/

private lemma consHead_mem4 {G : SimpleGraph V} {k : ℕ} (P : PathVec G k) (x : V)
    (hx : ∀ i, P.f i ≠ x) (hadj : G.Adj x (P.f 0)) (S : Finset V)
    (hPS : ∀ i, P.f i ∈ S) : ∀ i, (P.consHead x hx hadj).f i ∈ insert x S := by
  intro i
  by_cases hi : i.1 = 0
  · have h' : (P.consHead x hx hadj).f i = x := by
      dsimp only [PathVec.consHead]; simp [hi]
    rw [h']; exact Finset.mem_insert_self x S
  · have h' : (P.consHead x hx hadj).f i = P.f ⟨i.1 - 1, by omega⟩ := by
      dsimp only [PathVec.consHead]; simp [hi]
    rw [h']; exact Finset.mem_insert_of_mem (hPS _)

private lemma consHead_f_zero4 {G : SimpleGraph V} {k : ℕ} (P : PathVec G k) (x : V)
    (hx : ∀ i, P.f i ≠ x) (hadj : G.Adj x (P.f 0)) :
    (P.consHead x hx hadj).f 0 = x := by
  dsimp only [PathVec.consHead]; simp

private lemma walk_eq_right_of_isolated {G : SimpleGraph V} :
    ∀ {x y : V}, G.Walk x y → (∀ w, ¬ G.Adj y w) → x = y := by
  intro x y p
  induction p with
  | nil => intro _; rfl
  | @cons a b c hadj rest ih =>
    intro hy
    have hbc : b = c := ih hy
    rw [hbc] at hadj
    exact absurd hadj.symm (hy a)

private lemma walk_end_mem_of_closed4 (G : SimpleGraph V) (A : Finset V) :
    ∀ {x y : V} (p : G.Walk x y), x ∈ A → (∀ a ∈ A, ∀ b, G.Adj a b → b ∈ A) → y ∈ A := by
  intro x y p
  induction p with
  | nil => intro hx _; exact hx
  | cons hxy rest ih =>
    intro hx hclosed
    exact ih (hclosed _ hx _ hxy) hclosed

/-! ### Four-vertex chains inside `X` -/

/-- A `4`-vertex chain `a - x - y - b` inside `X`; all four vertices are distinct. -/
private def Chain4 (G : SimpleGraph V) (X : Finset V) (a b : V) : Prop :=
  ∃ x y : V, x ∈ X ∧ y ∈ X ∧ a ∈ X ∧ b ∈ X ∧
    G.Adj a x ∧ G.Adj x y ∧ G.Adj y b ∧
    a ≠ x ∧ a ≠ y ∧ a ≠ b ∧ x ≠ y ∧ x ≠ b ∧ y ≠ b

private lemma chain4_rev {G : SimpleGraph V} {X : Finset V} {a b : V}
    (h : Chain4 G X a b) : Chain4 G X b a := by
  obtain ⟨x, y, hx, hy, ha, hb, h1, h2, h3, d1, d2, d3, d4, d5, d6⟩ := h
  exact ⟨y, x, hy, hx, hb, ha, h3.symm, h2.symm, h1.symm,
    d6.symm, d5.symm, d3.symm, d4.symm, d2.symm, d1.symm⟩

private lemma chain4_path {G : SimpleGraph V} {X : Finset V} {a b : V}
    (h : Chain4 G X a b) :
    ∃ P : PathVec G 3, P.f 0 = a ∧ P.f (Fin.last 3) = b ∧ ∀ i, P.f i ∈ X := by
  obtain ⟨x, y, hx, hy, ha, hb, h1, h2, h3, d1, d2, d3, d4, d5, d6⟩ := h
  obtain ⟨P, hP0, hPl, hPm⟩ := delZ_s4_path4 G a x y b h1 h2 h3 d1 d2 d3 d4 d5 d6
  refine ⟨P, hP0, hPl, fun i => ?_⟩
  have hi := hPm i
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with h | h | h | h
  · rw [h]; exact ha
  · rw [h]; exact hx
  · rw [h]; exact hy
  · rw [h]; exact hb

/-! ### The splice: `z – [P₁] – u – [P₂]` -/

private lemma traceable_splice_gen (G : SimpleGraph V) [DecidableRel G.Adj]
    (z u : V) (hzu : z ≠ u)
    (A B : Finset V) (hdisj : Disjoint A B)
    (hzA : z ∉ A) (hzB : z ∉ B) (huA : u ∉ A) (huB : u ∉ B)
    (hcard : A.card + B.card + 2 = Fintype.card V)
    {k1 k2 : ℕ} (P1 : PathVec G k1) (P2 : PathVec G k2)
    (h1 : k1 + 1 = A.card) (h2 : k2 + 1 = B.card)
    (hP1m : ∀ i, P1.f i ∈ A) (hP2m : ∀ i, P2.f i ∈ B)
    (hz : G.Adj z (P1.f 0)) (hpu : G.Adj (P1.f (Fin.last k1)) u)
    (hu : G.Adj u (P2.f 0)) :
    IsTraceable G := by
  classical
  have hu_not : ∀ i, P2.f i ≠ u := fun i h => huB (h ▸ hP2m i)
  let Q := P2.consHead u hu_not hu
  have hQ0 : Q.f 0 = u := consHead_f_zero4 P2 u hu_not hu
  have hQm : ∀ i, Q.f i ∈ insert u B := consHead_mem4 P2 u hu_not hu B hP2m
  have hd : ∀ i j, P1.f i ≠ Q.f j := by
    intro i j h
    rcases Finset.mem_insert.mp (hQm j) with hq | hq
    · exact huA ((h.trans hq) ▸ hP1m i)
    · exact Finset.disjoint_left.mp hdisj (hP1m i) (h ▸ hq)
  have hadj : G.Adj (P1.f (Fin.last k1)) (Q.f 0) := by
    rw [hQ0]; exact hpu
  let R := P1.appendEdge Q hd hadj
  have hR0 : R.f 0 = P1.f 0 := by
    dsimp only [R, PathVec.appendEdge]
    simp
  have hRm : ∀ i, R.f i ∈ A ∪ insert u B := by
    intro i
    dsimp only [R, PathVec.appendEdge]
    by_cases h : i.1 ≤ k1
    · simp only [h, ↓reduceDIte]
      exact Finset.mem_union_left _ (hP1m _)
    · simp only [h, ↓reduceDIte]
      exact Finset.mem_union_right _ (hQm _)
  have hz_not : ∀ i, R.f i ≠ z := by
    intro i h
    have hmem := hRm i
    rw [h] at hmem
    rcases Finset.mem_union.mp hmem with h1' | h1'
    · exact hzA h1'
    · rcases Finset.mem_insert.mp h1' with h2' | h2'
      · exact hzu h2'
      · exact hzB h2'
  have hzadj : G.Adj z (R.f 0) := by
    rw [hR0]; exact hz
  let T := R.consHead z hz_not hzadj
  refine isTraceable_of_pathVec_card G T ?_
  omega

/-! ### A Hamiltonian cycle on a fibre gives a Hamiltonian path starting at a chosen vertex -/

/-- **Ore on a finset.**  A `≥ 3`-vertex finset `Y` with the Ore condition carries a
Hamiltonian cycle in its induced graph. -/
private lemma exists_hamCycle_bij6 {G : SimpleGraph V} [DecidableRel G.Adj]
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

/-- A `6`-cycle in `G.induce Y` yields a Hamiltonian path of `G` inside `Y` starting at
`(Q.f r).1`. -/
private lemma pathVec_of_cycleVec6 {G : SimpleGraph V} [DecidableRel G.Adj]
    (Y : Finset V) (Q : CycleVec (G.induce (Y : Set V)) 6) (r : Fin 6) :
    ∃ P : PathVec G 5, P.f 0 = (Q.f r).1 ∧ (∀ i, P.f i ∈ Y) := by
  classical
  let g : Fin (5 + 1) → V :=
    fun i => (Q.f ⟨(r.1 + i.1) % 6, Nat.mod_lt _ (by omega)⟩).1
  have hmod : ∀ a b : ℕ, a < 6 → b < 6 → (r.1 + a) % 6 = (r.1 + b) % 6 → a = b := by
    intro a b ha hb h
    have hr := r.2
    by_cases h1 : r.1 + a < 6 <;> by_cases h2 : r.1 + b < 6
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
    have hi : i.1 < 6 := by omega
    have hj : j.1 < 6 := by omega
    dsimp only [g] at hij
    have hfin := congrArg Fin.val (Q.inj (Subtype.ext hij))
    dsimp only at hfin
    exact Fin.ext (hmod i.1 j.1 hi hj hfin)
  have hgadj : ∀ i : Fin 5, G.Adj (g i.castSucc) (g i.succ) := by
    intro i
    have hidx : (r.1 + (i.succ : Fin (5 + 1)).1) % 6
        = ((r.1 + (i.castSucc : Fin (5 + 1)).1) % 6 + 1) % 6 := by
      have h1 : (i.succ : Fin (5 + 1)).1 = i.1 + 1 := rfl
      have h2 : (i.castSucc : Fin (5 + 1)).1 = i.1 := rfl
      rw [h1, h2, ← Nat.add_assoc, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < 6)]
    have hadj := Q.adj (⟨(r.1 + (i.castSucc : Fin (5 + 1)).1) % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6)
    have hfix : (⟨(((r.1 + (i.castSucc : Fin (5 + 1)).1) % 6) + 1) % 6,
          Nat.mod_lt _ (by omega)⟩ : Fin 6)
        = ⟨(r.1 + (i.succ : Fin (5 + 1)).1) % 6, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext
      show (((r.1 + (i.castSucc : Fin (5 + 1)).1) % 6) + 1) % 6
        = (r.1 + (i.succ : Fin (5 + 1)).1) % 6
      exact hidx.symm
    have hsub := congrArg Q.f hfix
    rw [hsub] at hadj
    exact hadj
  have hfin : (⟨(r.1 + (0 : Fin (5 + 1)).1) % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) = r := by
    apply Fin.ext
    show (r.1 + (0 : Fin (5 + 1)).1) % 6 = r.1
    have hzero : (0 : Fin (5 + 1)).1 = 0 := rfl
    rw [hzero, Nat.add_zero, Nat.mod_eq_of_lt r.2]
  have hg0 : (⟨g, hginj, hgadj⟩ : PathVec G 5).f 0 = (Q.f r).1 := by
    have h1 : (⟨g, hginj, hgadj⟩ : PathVec G 5).f 0
        = (Q.f ⟨(r.1 + (0 : Fin (5 + 1)).1) % 6, Nat.mod_lt _ (by omega)⟩).1 := rfl
    rw [h1]
    exact congrArg (fun x : Fin 6 => (Q.f x).1) hfin
  exact ⟨⟨g, hginj, hgadj⟩, hg0, fun i => (Q.f _).2⟩

/-! ### The `(4, 6)` cell, abstract form -/

/-- **`(4, 6)` cell traceable.**  `X` is the `4`-fibre, `Y` the `6`-fibre, `u ≁ z`, no
vertex of `Y` is adjacent to both `u` and `z` (the `Y`-path between `z₁ ∈ Z₁` and
`u₁ ∈ U₁` is supplied by `hamPath6_of_three`, see `R38_S4_K1_H6.lean`). -/
theorem delZ_s4_k1_traceable_4_6_aux (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z u : V) (huz_ne : u ≠ z) (hnotuz : ¬ G.Adj u z)
    (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v) (hdz : G.degree z < 4)
    (X Y : Finset V)
    (hzX : z ∉ X) (hzY : z ∉ Y) (huX : u ∉ X) (huY : u ∉ Y)
    (hdisj : Disjoint X Y)
    (hpart : ∀ v : V, v ≠ z → v ≠ u → v ∈ X ∨ v ∈ Y)
    (hnoXY : ∀ a' ∈ X, ∀ b' ∈ Y, ¬ G.Adj a' b')
    (hcard : X.card + Y.card + 2 = Fintype.card V)
    (hX4 : X.card = 4) (hY6 : Y.card = 6)
    (hXmin : ∀ v ∈ X, 2 ≤ (G.neighborFinset v ∩ X).card)
    (hnoY : ∀ a' ∈ Y, ¬ (G.Adj a' u ∧ G.Adj a' z))
    : IsTraceable G := by
  classical
  -- closure of the two fibres
  have hXclosed : ∀ v ∈ X, ∀ w, G.Adj v w → w ∈ X ∨ w = u ∨ w = z := by
    intro v hv w hadj
    by_cases hwu : w = u
    · exact Or.inr (Or.inl hwu)
    by_cases hwz : w = z
    · exact Or.inr (Or.inr hwz)
    rcases hpart w hwz hwu with hwX | hwY
    · exact Or.inl hwX
    · exact absurd hadj (hnoXY v hv w hwY)
  have hYclosed : ∀ v ∈ Y, ∀ w, G.Adj v w → w ∈ Y ∨ w = u ∨ w = z := by
    intro v hv w hadj
    by_cases hwu : w = u
    · exact Or.inr (Or.inl hwu)
    by_cases hwz : w = z
    · exact Or.inr (Or.inr hwz)
    rcases hpart w hwz hwu with hwX | hwY
    · exact absurd hadj.symm (hnoXY w hwX v hv)
    · exact Or.inl hwY
  -- internal degree of `Y` is `≥ 3`
  have hYint3 : ∀ v ∈ Y, 3 ≤ (G.neighborFinset v ∩ Y).card := by
    intro v hv
    have hdeg := hrest v (fun h => hzY (h ▸ hv))
    have hdeg' : 4 ≤ (G.neighborFinset v).card := by
      rw [G.card_neighborFinset_eq_degree]; exact hdeg
    have hnboth := hnoY v hv
    by_cases hvu : G.Adj v u
    · have hvz : ¬ G.Adj v z := fun h => hnboth ⟨hvu, h⟩
      have hsub : G.neighborFinset v ⊆ insert u (G.neighborFinset v ∩ Y) := by
        intro w hw
        have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
        rcases hYclosed v hv w hadj with h | h | h
        · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hw, h⟩)
        · rw [h]; exact Finset.mem_insert_self u _
        · rw [h] at hadj; exact absurd hadj hvz
      have hu_not : u ∉ G.neighborFinset v ∩ Y := by
        intro h; exact huY (Finset.mem_inter.mp h).2
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hu_not] at hc
      omega
    · have hsub : G.neighborFinset v ⊆ insert z (G.neighborFinset v ∩ Y) := by
        intro w hw
        have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
        rcases hYclosed v hv w hadj with h | h | h
        · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hw, h⟩)
        · rw [h] at hadj; exact absurd hadj hvu
        · rw [h]; exact Finset.mem_insert_self z _
      have hz_not : z ∉ G.neighborFinset v ∩ Y := by
        intro h; exact hzY (Finset.mem_inter.mp h).2
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hz_not] at hc
      omega
  -- a Hamiltonian cycle on `Y` (6 vertices, internal degree `≥ 3`, `6 ≤ 3 + 3`)
  have hYcyc : Nonempty (CycleVec (G.induce (Y : Set V)) 6) := by
    rw [← hY6]
    exact exists_hamCycle_bij6 Y (by omega) (fun x hx y hy hxy hna => by
      have h1 := hYint3 x hx
      have h2 := hYint3 y hy
      show Y.card ≤ (G.neighborFinset x ∩ Y).card + (G.neighborFinset y ∩ Y).card
      omega)
  obtain ⟨CY⟩ := hYcyc
  have hYsurj : Function.Surjective CY.f := by
    have hcd : Fintype.card (Fin 6) = Fintype.card (Y : Set V) := by
      rw [Fintype.card_fin]
      exact (show (6 : ℕ) = Y.card from by rw [hY6]).trans (Fintype.card_coe Y).symm
    exact ((Fintype.bijective_iff_injective_and_card CY.f).mpr ⟨CY.inj, hcd⟩).2
  have hYstart : ∀ a ∈ Y, ∃ P : PathVec G 5, P.f 0 = a ∧ ∀ i, P.f i ∈ Y := by
    intro a ha
    obtain ⟨r, hr⟩ := hYsurj ⟨a, ha⟩
    obtain ⟨P, hP0, hPm⟩ := pathVec_of_cycleVec6 Y CY r
    refine ⟨P, ?_, hPm⟩
    rw [hP0, hr]
  -- anchors
  let U0 : Finset V := G.neighborFinset u ∩ X
  let Z0 : Finset V := G.neighborFinset z ∩ X
  let U1 : Finset V := G.neighborFinset u ∩ Y
  let Z1 : Finset V := G.neighborFinset z ∩ Y
  have hXsub0 : ∀ v ∈ Z0, v ∈ X := fun v hv => (Finset.mem_inter.mp hv).2
  have hXsub1 : ∀ v ∈ U0, v ∈ X := fun v hv => (Finset.mem_inter.mp hv).2
  -- every vertex of `X` is adjacent to `u` or `z`
  have hXext : ∀ v ∈ X, v ∈ Z0 ∪ U0 := by
    intro v hv
    by_contra hcon
    rw [Finset.mem_union, not_or] at hcon
    obtain ⟨hvZ0, hvU0⟩ := hcon
    have hvz : ¬ G.Adj v z := fun h =>
      hvZ0 (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z v).mpr h.symm, hv⟩)
    have hvu : ¬ G.Adj v u := fun h =>
      hvU0 (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr h.symm, hv⟩)
    have hsub : G.neighborFinset v ⊆ G.neighborFinset v ∩ X := by
      intro w hw
      have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
      rcases hXclosed v hv w hadj with h | h | h
      · exact Finset.mem_inter.mpr ⟨hw, h⟩
      · rw [h] at hadj; exact absurd hadj hvu
      · rw [h] at hadj; exact absurd hadj hvz
    have hXsub : G.neighborFinset v ∩ X ⊆ X.erase v := by
      intro w hw
      have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1
      exact Finset.mem_erase.mpr
        ⟨fun h => G.loopless.irrefl v (h ▸ hadj), (Finset.mem_inter.mp hw).2⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_le_card hXsub
    rw [Finset.card_erase_of_mem hv, hX4] at h2
    have hdeg := hrest v (fun h => hzX (h ▸ hv))
    rw [← G.card_neighborFinset_eq_degree] at hdeg
    omega
  have hZU : Z0 ∪ U0 = X := by
    apply Finset.Subset.antisymm
    · intro v hv
      rcases Finset.mem_union.mp hv with h | h
      · exact (Finset.mem_inter.mp h).2
      · exact (Finset.mem_inter.mp h).2
    · exact hXext
  have hU0n : U0.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hZeq : Z0 = X := by rw [← hZU, h, Finset.union_empty]
    have hsub : X ⊆ G.neighborFinset z := by
      intro v hv
      rw [← hZeq] at hv
      exact (Finset.mem_inter.mp hv).1
    have h4le : 4 ≤ (G.neighborFinset z).card := by
      have hc := Finset.card_le_card hsub
      rw [hX4] at hc
      exact hc
    rw [G.card_neighborFinset_eq_degree] at h4le
    omega
  -- `deg z = |Z₀| + |Z₁|`
  have hdegz_eq : (G.neighborFinset z).card = Z0.card + Z1.card := by
    have hsub : G.neighborFinset z ⊆ X ∪ Y := by
      intro w hw
      have hadj : G.Adj z w := (G.mem_neighborFinset z w).mp hw
      by_cases hwu : w = u
      · rw [hwu] at hadj; exact absurd hadj.symm hnotuz
      exact Finset.mem_union.mpr (hpart w (fun h => G.loopless.irrefl z (h ▸ hadj)) hwu)
    have heq : G.neighborFinset z = Z0 ∪ Z1 := by
      ext w
      simp only [Z0, Z1, Finset.mem_union, Finset.mem_inter]
      constructor
      · intro hw
        rcases Finset.mem_union.mp (hsub hw) with h | h
        · exact Or.inl ⟨hw, h⟩
        · exact Or.inr ⟨hw, h⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisjZ : Disjoint Z0 Z1 := by
      apply Finset.disjoint_left.mpr
      intro w hw0 hw1
      simp only [Z0, Z1, Finset.mem_inter] at hw0 hw1
      exact Finset.disjoint_left.mp hdisj hw0.2 hw1.2
    rw [heq, Finset.card_union_of_disjoint hdisjZ]
  have hdegz1 : 1 ≤ (G.neighborFinset z).card := by
    by_contra h
    push Not at h
    have hempty : ∀ w, ¬ G.Adj z w := by
      intro w hw
      have hmem : w ∈ G.neighborFinset z := (G.mem_neighborFinset z w).mpr hw
      have hpos : 0 < (G.neighborFinset z).card := Finset.card_pos.mpr ⟨w, hmem⟩
      omega
    obtain ⟨p⟩ := hConn u z
    exact huz_ne (walk_eq_right_of_isolated p hempty)
  have hexother : ∀ (F : Finset V), 2 ≤ F.card → ∀ a ∈ F, ∃ b ∈ F, b ≠ a := by
    intro F hF a ha
    have hpos : 0 < (F.erase a).card := by
      rw [Finset.card_erase_of_mem ha]; omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
    exact ⟨b, Finset.mem_of_mem_erase hb, (Finset.mem_erase.mp hb).1⟩
  -- a Hamiltonian cycle on `X` (4 vertices)
  have hcyc : Nonempty (CycleVec (G.induce (X : Set V)) 4) := by
    rw [← hX4]
    exact delZ_s4_fiber_le4_hamCycle G X (by omega) (by omega) hXmin
  obtain ⟨Q⟩ := hcyc
  have hcardX : Fintype.card (X : Set V) = X.card := Fintype.card_coe X
  have hsurj : Function.Surjective Q.f := by
    intro y
    by_contra hc
    push Not at hc
    have hS : (Finset.univ.image Q.f) ⊆ Finset.univ.erase y := by
      intro v hv
      rw [Finset.mem_image] at hv
      obtain ⟨i, _, rfl⟩ := hv
      exact Finset.mem_erase.mpr ⟨fun hh => hc i hh, Finset.mem_univ _⟩
    have h1 : (Finset.univ.image Q.f).card = 4 := by
      rw [Finset.card_image_of_injective _ Q.inj, Finset.card_univ, Fintype.card_fin]
    have h2 : (Finset.univ.erase y).card < 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
      omega
    have h3 := Finset.card_le_card hS
    omega
  have hXeq : X = ({(Q.f 0).1, (Q.f 1).1, (Q.f 2).1, (Q.f 3).1} : Finset V) := by
    apply Finset.Subset.antisymm
    · intro v hv
      obtain ⟨i, hi⟩ := hsurj ⟨v, hv⟩
      have hmem : (Q.f i).1 ∈ ({(Q.f 0).1, (Q.f 1).1, (Q.f 2).1, (Q.f 3).1} : Finset V) := by
        have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
          have hlt := i.2
          by_cases h0 : i.1 = 0
          · exact Or.inl (Fin.ext h0)
          by_cases h1 : i.1 = 1
          · exact Or.inr (Or.inl (Fin.ext h1))
          by_cases h2 : i.1 = 2
          · exact Or.inr (Or.inr (Or.inl (Fin.ext h2)))
          · exact Or.inr (Or.inr (Or.inr (Fin.ext (by omega))))
        rcases hcases with h | h | h | h <;> rw [h] <;> simp
      have hval : (Q.f i).1 = v := congrArg Subtype.val hi
      rw [← hval]
      exact hmem
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact (Q.f 0).2
      · exact (Q.f 1).2
      · exact (Q.f 2).2
      · exact (Q.f 3).2
  have hmemX : ∀ v ∈ X, v = (Q.f 0).1 ∨ v = (Q.f 1).1 ∨ v = (Q.f 2).1 ∨ v = (Q.f 3).1 := by
    intro v hv
    rw [hXeq] at hv
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hv
  have ne : ∀ p q : Fin 4, p ≠ q → (Q.f p).1 ≠ (Q.f q).1 := by
    intro p q hpq h
    exact hpq (Q.inj (Subtype.ext h))
  have c01 : G.Adj (Q.f 0).1 (Q.f 1).1 := Q.adj 0
  have c12 : G.Adj (Q.f 1).1 (Q.f 2).1 := Q.adj 1
  have c23 : G.Adj (Q.f 2).1 (Q.f 3).1 := Q.adj 2
  have c30 : G.Adj (Q.f 3).1 (Q.f 0).1 := Q.adj 3
  have hx0X : (Q.f 0).1 ∈ X := (Q.f 0).2
  have hx1X : (Q.f 1).1 ∈ X := (Q.f 1).2
  have hx2X : (Q.f 2).1 ∈ X := (Q.f 2).2
  have hx3X : (Q.f 3).1 ∈ X := (Q.f 3).2
  have mk : ∀ a x y b : V, a ∈ X → x ∈ X → y ∈ X → b ∈ X →
      G.Adj a x → G.Adj x y → G.Adj y b →
      a ≠ x → a ≠ y → a ≠ b → x ≠ y → x ≠ b → y ≠ b → Chain4 G X a b :=
    fun a x y b ha hx hy hb h1 h2 h3 d1 d2 d3 d4 d5 d6 =>
      ⟨x, y, hx, hy, ha, hb, h1, h2, h3, d1, d2, d3, d4, d5, d6⟩
  have ch01 : Chain4 G X (Q.f 0).1 (Q.f 1).1 :=
    mk _ _ _ _ hx0X hx3X hx2X hx1X c30.symm c23.symm c12.symm
      (ne 0 3 (by decide)) (ne 0 2 (by decide)) (ne 0 1 (by decide))
      (ne 3 2 (by decide)) (ne 3 1 (by decide)) (ne 2 1 (by decide))
  have ch12 : Chain4 G X (Q.f 1).1 (Q.f 2).1 :=
    mk _ _ _ _ hx1X hx0X hx3X hx2X c01.symm c30.symm c23.symm
      (ne 1 0 (by decide)) (ne 1 3 (by decide)) (ne 1 2 (by decide))
      (ne 0 3 (by decide)) (ne 0 2 (by decide)) (ne 3 2 (by decide))
  have ch23 : Chain4 G X (Q.f 2).1 (Q.f 3).1 :=
    mk _ _ _ _ hx2X hx1X hx0X hx3X c12.symm c01.symm c30.symm
      (ne 2 1 (by decide)) (ne 2 0 (by decide)) (ne 2 3 (by decide))
      (ne 1 0 (by decide)) (ne 1 3 (by decide)) (ne 0 3 (by decide))
  have ch30 : Chain4 G X (Q.f 3).1 (Q.f 0).1 :=
    mk _ _ _ _ hx3X hx2X hx1X hx0X c23.symm c12.symm c01.symm
      (ne 3 2 (by decide)) (ne 3 1 (by decide)) (ne 3 0 (by decide))
      (ne 2 1 (by decide)) (ne 2 0 (by decide)) (ne 1 0 (by decide))
  have ch10 : Chain4 G X (Q.f 1).1 (Q.f 0).1 := chain4_rev ch01
  have ch21 : Chain4 G X (Q.f 2).1 (Q.f 1).1 := chain4_rev ch12
  have ch32 : Chain4 G X (Q.f 3).1 (Q.f 2).1 := chain4_rev ch23
  have ch03 : Chain4 G X (Q.f 0).1 (Q.f 3).1 := chain4_rev ch30
  -- partner chains at any vertex of `X`
  have hpartner_fwd : ∀ a ∈ X, ∃ b ∈ X, b ≠ a ∧ Chain4 G X a b := by
    intro a ha
    rcases hmemX a ha with h | h | h | h
    · exact ⟨(Q.f 1).1, hx1X, by rw [h]; exact (ne 0 1 (by decide)).symm, by rw [h]; exact ch01⟩
    · exact ⟨(Q.f 2).1, hx2X, by rw [h]; exact (ne 1 2 (by decide)).symm, by rw [h]; exact ch12⟩
    · exact ⟨(Q.f 3).1, hx3X, by rw [h]; exact (ne 2 3 (by decide)).symm, by rw [h]; exact ch23⟩
    · exact ⟨(Q.f 0).1, hx0X, by rw [h]; exact (ne 3 0 (by decide)).symm, by rw [h]; exact ch30⟩
  have hpartner_bwd : ∀ a ∈ X, ∃ b ∈ X, b ≠ a ∧ Chain4 G X b a := by
    intro a ha
    rcases hmemX a ha with h | h | h | h
    · exact ⟨(Q.f 3).1, hx3X, by rw [h]; exact ne 3 0 (by decide), by rw [h]; exact ch30⟩
    · exact ⟨(Q.f 0).1, hx0X, by rw [h]; exact ne 0 1 (by decide), by rw [h]; exact ch01⟩
    · exact ⟨(Q.f 1).1, hx1X, by rw [h]; exact ne 1 2 (by decide), by rw [h]; exact ch12⟩
    · exact ⟨(Q.f 2).1, hx2X, by rw [h]; exact ne 2 3 (by decide), by rw [h]; exact ch23⟩
  -- crossing chain between `Z` and `U` with `Z ∪ U = X`
  have hcross : ∀ Z U : Finset V, Z ⊆ X → U ⊆ X → Z ∪ U = X → Z.Nonempty → U.Nonempty →
      ∃ a ∈ Z, ∃ b ∈ U, Chain4 G X a b := by
    intro Z U hZX' hUX' hZU' hZn hUn
    by_contra hcon
    push Not at hcon
    have hx0mem : (Q.f 0).1 ∈ Z ∪ U := by rw [hZU']; exact hx0X
    rcases Finset.mem_union.mp hx0mem with h0Z | h0U
    · have h1Z : (Q.f 1).1 ∈ Z := by
        by_contra h1
        have h1U : (Q.f 1).1 ∈ U := by
          rcases Finset.mem_union.mp (by rw [hZU']; exact hx1X) with h | h
          · exact absurd h h1
          · exact h
        exact hcon _ h0Z _ h1U ch01
      have h3Z : (Q.f 3).1 ∈ Z := by
        by_contra h3
        have h3U : (Q.f 3).1 ∈ U := by
          rcases Finset.mem_union.mp (by rw [hZU']; exact hx3X) with h | h
          · exact absurd h h3
          · exact h
        exact hcon _ h0Z _ h3U ch03
      have h2Z : (Q.f 2).1 ∈ Z := by
        by_contra h2
        have h2U : (Q.f 2).1 ∈ U := by
          rcases Finset.mem_union.mp (by rw [hZU']; exact hx2X) with h | h
          · exact absurd h h2
          · exact h
        exact hcon _ h1Z _ h2U ch12
      obtain ⟨q, hqU⟩ := hUn
      rcases hmemX q (hUX' hqU) with hq | hq | hq | hq
      · rw [hq] at hqU; exact hcon _ h1Z _ hqU ch10
      · rw [hq] at hqU; exact hcon _ h0Z _ hqU ch01
      · rw [hq] at hqU; exact hcon _ h1Z _ hqU ch12
      · rw [hq] at hqU; exact hcon _ h2Z _ hqU ch23
    · have h1U : (Q.f 1).1 ∈ U := by
        by_contra h1
        have h1Z : (Q.f 1).1 ∈ Z := by
          rcases Finset.mem_union.mp (by rw [hZU']; exact hx1X) with h | h
          · exact h
          · exact absurd h h1
        exact hcon _ h1Z _ h0U ch10
      have h3U : (Q.f 3).1 ∈ U := by
        by_contra h3
        have h3Z : (Q.f 3).1 ∈ Z := by
          rcases Finset.mem_union.mp (by rw [hZU']; exact hx3X) with h | h
          · exact h
          · exact absurd h h3
        exact hcon _ h3Z _ h0U ch30
      have h2U : (Q.f 2).1 ∈ U := by
        by_contra h2
        have h2Z : (Q.f 2).1 ∈ Z := by
          rcases Finset.mem_union.mp (by rw [hZU']; exact hx2X) with h | h
          · exact h
          · exact absurd h h2
        exact hcon _ h2Z _ h1U ch21
      obtain ⟨a0, ha0Z⟩ := hZn
      rcases hmemX a0 (hZX' ha0Z) with ha | ha | ha | ha
      · rw [ha] at ha0Z; exact hcon _ ha0Z _ h1U ch01
      · rw [ha] at ha0Z; exact hcon _ ha0Z _ h2U ch12
      · rw [ha] at ha0Z; exact hcon _ ha0Z _ h3U ch23
      · rw [ha] at ha0Z; exact hcon _ ha0Z _ h0U ch30
  -- the three cases
  by_cases hU1n : U1.Nonempty
  · by_cases hZ0n : Z0.Nonempty
    · -- A1: `U₁ ≠ ∅`, `Z₀ ≠ ∅`
      obtain ⟨a, haZ0, b, hbU0, hch⟩ :=
        hcross Z0 U0 hXsub0 hXsub1 hZU hZ0n hU0n
      obtain ⟨P1, hP10, hP1l, hP1m⟩ := chain4_path hch
      obtain ⟨ub, hubU1⟩ := hU1n
      have hubY : ub ∈ Y := (Finset.mem_inter.mp hubU1).2
      obtain ⟨P2, hP20, hP2m⟩ := hYstart ub hubY
      refine traceable_splice_gen G z u huz_ne.symm X Y hdisj hzX hzY huX huY hcard
        P1 P2 (by omega) (by omega) hP1m hP2m ?_ ?_ ?_
      · rw [hP10]
        exact (G.mem_neighborFinset z a).mp (Finset.mem_inter.mp haZ0).1
      · rw [hP1l]
        exact ((G.mem_neighborFinset u b).mp (Finset.mem_inter.mp hbU0).1).symm
      · rw [hP20]
        exact (G.mem_neighborFinset u ub).mp (Finset.mem_inter.mp hubU1).1
    · -- A2: `U₁ ≠ ∅`, `Z₀ = ∅`
      have hZ0e : Z0 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hZ0n
      have hU0eq : U0 = X := by
        have hun : Z0 ∪ U0 = U0 := by rw [hZ0e, Finset.empty_union]
        rw [← hun]; exact hZU
      have hZ1n : Z1.Nonempty := by
        have h1 : 1 ≤ Z1.card := by
          have h2 := hdegz1
          rw [hdegz_eq, hZ0e, Finset.card_empty, zero_add] at h2
          exact h2
        exact Finset.card_pos.mp (by omega)
      have hU0n' : U0.Nonempty := by
        obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
        exact ⟨v0, hU0eq.symm ▸ hv0⟩
      obtain ⟨u0, hu0U0⟩ := hU0n'
      have hu0X : u0 ∈ X := hXsub1 u0 hu0U0
      have hdisjZU1 : Disjoint Z1 U1 := by
        apply Finset.disjoint_left.mpr
        intro w hw1 hw0
        simp only [Z1, U1, Finset.mem_inter] at hw1 hw0
        exact hnoY w hw1.2 ⟨((G.mem_neighborFinset u w).mp hw0.1).symm,
          ((G.mem_neighborFinset z w).mp hw1.1).symm⟩
      have hZ1subY : ∀ w ∈ Z1, w ∈ Y := fun w hw => (Finset.mem_inter.mp hw).2
      have hU1subY : ∀ w ∈ U1, w ∈ Y := fun w hw => (Finset.mem_inter.mp hw).2
      have hint3 : ∀ v ∈ Y, (G.neighborFinset v ∩ Y).card = 3 → v ∈ Z1 ∪ U1 := by
        intro v hv h3
        by_contra hcon
        rw [Finset.mem_union, not_or] at hcon
        obtain ⟨hvZ1, hvU1⟩ := hcon
        have hvz : ¬ G.Adj v z := fun h =>
          hvZ1 (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z v).mpr h.symm, hv⟩)
        have hvu : ¬ G.Adj v u := fun h =>
          hvU1 (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr h.symm, hv⟩)
        have hsub : G.neighborFinset v ⊆ G.neighborFinset v ∩ Y := by
          intro w hw
          have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
          rcases hYclosed v hv w hadj with h | h | h
          · exact Finset.mem_inter.mpr ⟨hw, h⟩
          · rw [h] at hadj; exact absurd hadj hvu
          · rw [h] at hadj; exact absurd hadj hvz
        have hc1 := Finset.card_le_card hsub
        have hdeg := hrest v (fun h => hzY (h ▸ hv))
        rw [← G.card_neighborFinset_eq_degree] at hdeg
        omega
      obtain ⟨z1, hz1Z, u1, hu1U, P1, hP10, hP1l, hP1m⟩ :=
        hamPath6_of_three G Y hY6 hYint3 Z1 U1 hZ1subY hU1subY hZ1n hU1n hdisjZU1 hint3
      obtain ⟨bb, hbbX, hbbne, hch⟩ := hpartner_fwd u0 hu0X
      obtain ⟨P2, hP20, hP2l, hP2m⟩ := chain4_path hch
      refine traceable_splice_gen G z u huz_ne.symm Y X hdisj.symm hzY hzX huY huX
        (by omega)
        P1 P2 (by omega) (by omega) hP1m hP2m ?_ ?_ ?_
      · rw [hP10]
        exact (G.mem_neighborFinset z z1).mp (Finset.mem_inter.mp hz1Z).1
      · rw [hP1l]
        exact ((G.mem_neighborFinset u u1).mp (Finset.mem_inter.mp hu1U).1).symm
      · rw [hP20]
        exact (G.mem_neighborFinset u u0).mp (Finset.mem_inter.mp hu0U0).1
  · -- B: `U₁ = ∅`
    have hU1e : U1 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU1n
    have hNusub : G.neighborFinset u ⊆ X ∪ Y := by
      intro w hw
      have hadj : G.Adj u w := (G.mem_neighborFinset u w).mp hw
      by_cases hwz : w = z
      · rw [hwz] at hadj; exact absurd hadj hnotuz
      exact Finset.mem_union.mpr (hpart w hwz (fun hh => G.loopless.irrefl w (hh ▸ hadj)))
    have hNu_eq : G.neighborFinset u = U0 ∪ U1 := by
      ext w
      simp only [U0, U1, Finset.mem_union, Finset.mem_inter]
      constructor
      · intro hw
        rcases Finset.mem_union.mp (hNusub hw) with h | h
        · exact Or.inl ⟨hw, h⟩
        · exact Or.inr ⟨hw, h⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisjU : Disjoint U0 U1 := by
      apply Finset.disjoint_left.mpr
      intro w hw0 hw1
      simp only [U0, U1, Finset.mem_inter] at hw0 hw1
      exact Finset.disjoint_left.mp hdisj hw0.2 hw1.2
    have hU0eq : U0 = X := by
      have hcardU0 : U0.card = (G.neighborFinset u).card := by
        rw [hNu_eq, Finset.card_union_of_disjoint hdisjU, hU1e, Finset.card_empty, add_zero]
      have hdeg_u : 4 ≤ G.degree u := hrest u huz_ne
      rw [← G.card_neighborFinset_eq_degree, ← hcardU0] at hdeg_u
      exact Finset.eq_of_subset_of_card_le hXsub1 (by omega)
    -- `Y` is closed under neighbours (else it would be separated)
    have hZ1n : Z1.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have hYcl : ∀ a ∈ Y, ∀ b, G.Adj a b → b ∈ Y := by
        intro a ha b hab
        rcases hYclosed a ha b hab with h1' | h1' | h1'
        · exact h1'
        · rw [h1'] at hab
          exfalso
          have hmemU1 : a ∈ U1 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u a).mpr hab.symm, ha⟩
          rw [hU1e] at hmemU1
          exact absurd hmemU1 (Finset.notMem_empty a)
        · rw [h1'] at hab
          exfalso
          have hmemZ1 : a ∈ Z1 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z a).mpr hab.symm, ha⟩
          rw [h] at hmemZ1
          exact absurd hmemZ1 (Finset.notMem_empty a)
      obtain ⟨y0, hy0⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
      obtain ⟨p⟩ := hConn y0 z
      exact hzY (walk_end_mem_of_closed4 G Y p hy0 hYcl)
    -- `X ∪ {u}` is closed
    have hZ0n : Z0.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have hAcl : ∀ a ∈ X ∪ {u}, ∀ b, G.Adj a b → b ∈ X ∪ {u} := by
        intro a ha b hab
        rcases Finset.mem_union.mp ha with haX | hau
        · rcases hXclosed a haX b hab with h1' | h1' | h1'
          · exact Finset.mem_union_left _ h1'
          · rw [h1']
            exact Finset.mem_union_right _ (Finset.mem_singleton_self u)
          · rw [h1'] at hab
            exfalso
            have hmemZ0 : a ∈ Z0 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z a).mpr hab.symm, haX⟩
            rw [h] at hmemZ0
            exact absurd hmemZ0 (Finset.notMem_empty a)
        · simp only [Finset.mem_singleton] at hau
          rw [hau] at hab
          have hbX : b ∈ X := by
            rcases Finset.mem_union.mp (hNusub (G.mem_neighborFinset u b |>.mpr hab)) with hb | hb
            · exact hb
            · exfalso
              have hmemU1 : b ∈ U1 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u b).mpr hab, hb⟩
              rw [hU1e] at hmemU1
              exact absurd hmemU1 (Finset.notMem_empty b)
          exact Finset.mem_union_left _ hbX
      obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
      obtain ⟨p⟩ := hConn x0 z
      have hmem := walk_end_mem_of_closed4 G (X ∪ {u}) p
        (Finset.mem_union_left _ hx0) hAcl
      rw [Finset.mem_union] at hmem
      rcases hmem with h1' | h1'
      · exact hzX h1'
      · simp only [Finset.mem_singleton] at h1'
        exact huz_ne h1'.symm
    obtain ⟨z0, hz0Z⟩ := hZ0n
    have hz0X : z0 ∈ X := hXsub0 z0 hz0Z
    obtain ⟨u0, hu0X, hu0ne, hch⟩ := hpartner_bwd z0 hz0X
    obtain ⟨P1, hP10, hP1l, hP1m⟩ := chain4_path hch
    have hu0U0 : u0 ∈ U0 := hU0eq.symm ▸ hu0X
    obtain ⟨z1, hz1Z⟩ := hZ1n
    have hz1Y : z1 ∈ Y := (Finset.mem_inter.mp hz1Z).2
    obtain ⟨P2, hP20, hP2m⟩ := hYstart z1 hz1Y
    refine traceable_splice_gen G u z huz_ne X Y hdisj huX huY hzX hzY hcard
      P1 P2 (by omega) (by omega) hP1m hP2m ?_ ?_ ?_
    · rw [hP10]
      exact (G.mem_neighborFinset u u0).mp (Finset.mem_inter.mp hu0U0).1
    · rw [hP1l]
      exact ((G.mem_neighborFinset z z0).mp (Finset.mem_inter.mp hz0Z).1).symm
    · rw [hP20]
      exact (G.mem_neighborFinset z z1).mp (Finset.mem_inter.mp hz1Z).1

/-! ### Socket-shaped statements -/

/-- **Socket `hE1_notuz_rest` on the `(4, 6)` cell** (`n = 12`): `u ≁ z`, the `Y`-path between some `z₁ ∈ Z₁` and some
`u₁ ∈ U₁` being supplied by `hamPath6_of_three`. -/
theorem delZ_s4_k1_traceable_46 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hn : 11 ≤ Fintype.card V ∧ Fintype.card V ≤ 16)
    (S : Finset V) (hzS : z ∉ S) (hS1 : S.card = 1)
    (hnotuz : ∀ u : V, S = {u} → ¬ G.Adj u z)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 2) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hnocn : ¬ (∀ u : V, S = {u} → ∃ (a : V) (ha : a ≠ z ∧ a ∉ S),
      G.Adj a u ∧ G.Adj a z ∧
      5 ≤ (Finset.univ.filter (fun w : V =>
        ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = f ⟨a, ha⟩)).card ∧
      4 ≤ (Finset.univ.filter (fun w : V =>
        ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ ≠ f ⟨a, ha⟩)).card))
    (h4 : (delZ_s4_cutFiber z S f (0 : Fin 2)).card = 4)
    (h6 : (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 6)
    : IsTraceable G := by
  classical
  let C0 : Finset V := Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = 0)
  let C1 : Finset V := Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = 1)
  obtain ⟨u, huz_ne, hSu, hz0, hz1, hu0, hu1, hdisj, hpart, hcard, hno01, hC0_3, hC1_3,
    hC0_min, hC1_min⟩ := delZ_s4_k1_setup G z hrest S hzS hS1 f hf hno
  have hnoY : ∀ a ∈ delZ_s4_cutFiber z S f (1 : Fin 2), ¬ (G.Adj a u ∧ G.Adj a z) := by
    intro a ha hcon
    obtain ⟨_, ha1⟩ := Finset.mem_filter.mp ha
    obtain ⟨ha_ne, hfa⟩ := ha1
    apply hnocn
    intro u' hu'
    have hset : ({u'} : Finset V) = {u} := by rw [← hu', hSu]
    have hu'u : u' = u := by
      have hmem : u' ∈ ({u} : Finset V) := by rw [← hset]; simp
      simpa using hmem
    subst hu'u
    refine ⟨a, ha_ne, hcon.1, hcon.2, ?_, ?_⟩
    · have hEq : (Finset.univ.filter (fun w : V =>
          ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = f ⟨a, ha_ne⟩))
          = delZ_s4_cutFiber z S f (1 : Fin 2) := by
        unfold delZ_s4_cutFiber
        rw [hfa]
      rw [hEq]
      exact le_trans (by norm_num) (le_of_eq h6.symm)
    · have hEq : (Finset.univ.filter (fun w : V =>
          ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ ≠ f ⟨a, ha_ne⟩))
          = delZ_s4_cutFiber z S f (0 : Fin 2) := by
        unfold delZ_s4_cutFiber
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hh, hne⟩
          refine ⟨hh, ?_⟩
          rw [hfa] at hne
          have hval := (f ⟨w, hh⟩).2
          have hne1 : (f ⟨w, hh⟩).1 ≠ 1 := fun hc => hne (Fin.ext hc)
          exact Fin.ext (by omega)
        · rintro ⟨hh, h0⟩
          refine ⟨hh, ?_⟩
          rw [hfa, h0]
          decide
      rw [hEq]; exact le_of_eq h4.symm
  exact delZ_s4_k1_traceable_4_6_aux G hConn z u huz_ne (hnotuz u hSu) hrest hdz
    (delZ_s4_cutFiber z S f (0 : Fin 2)) (delZ_s4_cutFiber z S f (1 : Fin 2))
    hz0 hz1 hu0 hu1 hdisj hpart hno01 hcard h4 h6 hC0_min hnoY

/-- **Socket `hE1_notuz_rest` on the `(6, 4)` cell** (`n = 12`, fibres swapped). -/
theorem delZ_s4_k1_traceable_64 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hn : 11 ≤ Fintype.card V ∧ Fintype.card V ≤ 16)
    (S : Finset V) (hzS : z ∉ S) (hS1 : S.card = 1)
    (hnotuz : ∀ u : V, S = {u} → ¬ G.Adj u z)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 2) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hnocn : ¬ (∀ u : V, S = {u} → ∃ (a : V) (ha : a ≠ z ∧ a ∉ S),
      G.Adj a u ∧ G.Adj a z ∧
      5 ≤ (Finset.univ.filter (fun w : V =>
        ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = f ⟨a, ha⟩)).card ∧
      4 ≤ (Finset.univ.filter (fun w : V =>
        ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ ≠ f ⟨a, ha⟩)).card))
    (h4 : (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 4)
    (h6 : (delZ_s4_cutFiber z S f (0 : Fin 2)).card = 6)
    : IsTraceable G := by
  classical
  let C0 : Finset V := Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = 0)
  let C1 : Finset V := Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = 1)
  obtain ⟨u, huz_ne, hSu, hz0, hz1, hu0, hu1, hdisj, hpart, hcard, hno01, hC0_3, hC1_3,
    hC0_min, hC1_min⟩ := delZ_s4_k1_setup G z hrest S hzS hS1 f hf hno
  have hnoY : ∀ a ∈ delZ_s4_cutFiber z S f (0 : Fin 2), ¬ (G.Adj a u ∧ G.Adj a z) := by
    intro a ha hcon
    obtain ⟨_, ha1⟩ := Finset.mem_filter.mp ha
    obtain ⟨ha_ne, hfa⟩ := ha1
    apply hnocn
    intro u' hu'
    have hset : ({u'} : Finset V) = {u} := by rw [← hu', hSu]
    have hu'u : u' = u := by
      have hmem : u' ∈ ({u} : Finset V) := by rw [← hset]; simp
      simpa using hmem
    subst hu'u
    refine ⟨a, ha_ne, hcon.1, hcon.2, ?_, ?_⟩
    · have hEq : (Finset.univ.filter (fun w : V =>
          ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = f ⟨a, ha_ne⟩))
          = delZ_s4_cutFiber z S f (0 : Fin 2) := by
        unfold delZ_s4_cutFiber
        rw [hfa]
      rw [hEq]
      exact le_trans (by norm_num) (le_of_eq h6.symm)
    · have hEq : (Finset.univ.filter (fun w : V =>
          ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ ≠ f ⟨a, ha_ne⟩))
          = delZ_s4_cutFiber z S f (1 : Fin 2) := by
        unfold delZ_s4_cutFiber
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hh, hne⟩
          refine ⟨hh, ?_⟩
          rw [hfa] at hne
          have hval := (f ⟨w, hh⟩).2
          have hne0 : (f ⟨w, hh⟩).1 ≠ 0 := fun hc => hne (Fin.ext hc)
          exact Fin.ext (by omega)
        · rintro ⟨hh, h1⟩
          refine ⟨hh, ?_⟩
          rw [hfa, h1]
          decide
      rw [hEq]; exact le_of_eq h4.symm
  have hpart' : ∀ v : V, v ≠ z → v ≠ u → v ∈ delZ_s4_cutFiber z S f (1 : Fin 2) ∨
      v ∈ delZ_s4_cutFiber z S f (0 : Fin 2) := by
    intro v h1 h2
    rcases hpart v h1 h2 with h | h
    · exact Or.inr h
    · exact Or.inl h
  have hno' : ∀ a' ∈ delZ_s4_cutFiber z S f (1 : Fin 2),
      ∀ b' ∈ delZ_s4_cutFiber z S f (0 : Fin 2), ¬ G.Adj a' b' := by
    intro a' ha' b' hb' hadj
    exact hno01 b' hb' a' ha' hadj.symm
  have hcard' : (delZ_s4_cutFiber z S f (1 : Fin 2)).card +
      (delZ_s4_cutFiber z S f (0 : Fin 2)).card + 2 = Fintype.card V := by
    rw [add_comm (delZ_s4_cutFiber z S f (1 : Fin 2)).card
      (delZ_s4_cutFiber z S f (0 : Fin 2)).card]
    exact hcard
  exact delZ_s4_k1_traceable_4_6_aux G hConn z u huz_ne (hnotuz u hSu) hrest hdz
    (delZ_s4_cutFiber z S f (1 : Fin 2)) (delZ_s4_cutFiber z S f (0 : Fin 2))
    hz1 hz0 hu1 hu0 hdisj.symm hpart' hno' hcard' h4 h6 hC1_min hnoY

#print axioms WOWII190.delZ_s4_k1_traceable_46
#print axioms WOWII190.delZ_s4_k1_traceable_64

end WOWII190
