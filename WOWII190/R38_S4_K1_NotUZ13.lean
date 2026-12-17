import WOWII190.R38_S4_K1_NotUZ12

/-!
# `R38_S4_K1_NotUZ13.lean` — the `(3, 10)` cell of the `k = 1`, `u ≁ z` branch

Cell `(|C₀|, |C₁|) = (3, 10)` (`n = 15`, and its mirror `(10, 3)`) of the socket
`hE1_notuz_rest`, carrying `hLs : Ls G < 8`.

Everything here is proved **modulo one explicit, self-contained combinatorial kernel**
`K10Kernel` (the `10`-vertex analogue of `K9Kernel` of `R38_S4_K1_NotUZ7/12`):

> Let `H` be a connected graph on `10` vertices with `δ ≥ 3`, let `A ⊇ {x : deg x = 3}`
> be nonempty, and suppose no Hamiltonian path of `H` has an endpoint in `A`.  Then there
> is `S ⊆ V(H)` with `|S| ≤ 5` such that every component of `H[S]` meets `A` and
> `A ∪ S ∪ N(S) = V(H)`.

Given `K10Kernel` the cell is closed completely (the proof mirrors
`delZ_s4_k1_traceable_3_9_aux`):

* `H` disconnected ⇒ every component has size `≥ 4`, sum `10`, so the components have
  sizes `4 + 6` or `5 + 5`; explicit CDS of size `≤ 6` built from `u`, `x₁`, the two
  anchors and at most two extra vertices of the size-`6` component;
* `H` connected, some Hamiltonian path has an endpoint in `A = N_G(u) ∩ Y` ⇒ splice
  `z-x₁-x₂-x₃-u-Q` (`PathVec G 14`), `isTraceable_of_pathVec_card`;
* `H` connected, no such path ⇒ `K10Kernel` gives `S` (`|S| ≤ 5`), and
  `D = {u, x₁} ∪ S` has `|D| ≤ 7 = n − 8`, is connected and dominating ⇒ CDS
  contradiction (`delZ_s4_cds_contra`).

0 sorry, no custom axioms, no `native_decide`.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-! ### The `10`-vertex kernel -/

/-- **The `(3, 10)` kernel.**  A `10`-vertex graph `H` with `δ ≥ 3`, a nonempty set
`A ⊇ {deg = 3}` (and `H` connected), with no Hamiltonian path having an endpoint in `A`,
admits `S` with `|S| ≤ 5`, every component of `H[S]` meeting `A`, and
`A ∪ S ∪ N(S) = V(H)`. -/
def K10Kernel.{w} : Prop :=
  ∀ {W : Type w} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 10) (hconn : H.Connected)
    (hmin : ∀ x, 3 ≤ H.degree x),
    ∀ (A : Finset W), A.Nonempty → (∀ x, H.degree x = 3 → x ∈ A) →
      (∀ Q : PathVec H 9, Q.f 0 ∉ A ∧ Q.f (Fin.last 9) ∉ A) →
      ∃ S : Finset W, S.card ≤ 5 ∧
        (∀ x ∈ S, ∃ a ∈ S ∩ A, ReachIn H S x a) ∧
        (∀ x : W, x ∈ A ∪ S ∨ ∃ d ∈ S, H.Adj x d)

/-! ### Domination helpers for closed subsets of `Y` -/

/-- A closed subset of `Y` of size `≤ 5` is dominated by its anchor `a'` and `u`. -/
private lemma k1_10_dom5 (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (Y : Finset V)
    (hYint4 : ∀ v ∈ Y, ¬ G.Adj v u → 4 ≤ (G.neighborFinset v ∩ Y).card)
    (C' : Finset V) (a' : V) (hC'Y : C' ⊆ Y) (ha'C' : a' ∈ C') (ha'u : G.Adj a' u)
    (hclosed : ∀ x ∈ C', ∀ y ∈ G.neighborFinset x ∩ Y, y ∈ C') (hC'le5 : C'.card ≤ 5) :
    ∀ v ∈ C', v = a' ∨ G.Adj v a' ∨ G.Adj v u := by
  intro v hvC'
  by_cases hvu : G.Adj v u
  · exact Or.inr (Or.inr hvu)
  · by_cases hva' : v = a'
    · exact Or.inl hva'
    · refine Or.inr (Or.inl ?_)
      have hvY : v ∈ Y := hC'Y hvC'
      have hdeg4 : 4 ≤ (G.neighborFinset v ∩ Y).card := hYint4 v hvY hvu
      have hsub : G.neighborFinset v ∩ Y ⊆ C'.erase v := by
        intro t ht
        have hadj : G.Adj v t := (G.mem_neighborFinset v t).mp (Finset.mem_inter.mp ht).1
        exact Finset.mem_erase.mpr
          ⟨fun h => G.loopless.irrefl v (h ▸ hadj), hclosed v hvC' t ht⟩
      have hce : (C'.erase v).card = C'.card - 1 := Finset.card_erase_of_mem hvC'
      have hle := Finset.card_le_card hsub
      have heq : (G.neighborFinset v ∩ Y).card = (C'.erase v).card := by omega
      have hsubeq : G.neighborFinset v ∩ Y = C'.erase v :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      have ha'mem : a' ∈ C'.erase v := Finset.mem_erase.mpr ⟨fun h => hva' h.symm, ha'C'⟩
      have ha'N : a' ∈ G.neighborFinset v ∩ Y := hsubeq ▸ ha'mem
      exact (G.mem_neighborFinset v a').mp (Finset.mem_inter.mp ha'N).1

/-- A closed subset of `Y` of size `6` with anchor `a'` is dominated by `a'`, `u` and at
most two extra vertices `T` attached to `a'` (each either `= a'`, adjacent to `a'`, or
adjacent to an element of `T` adjacent to `a'`). -/
private lemma k1_10_dom6 (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (Y : Finset V)
    (hYint4 : ∀ v ∈ Y, ¬ G.Adj v u → 4 ≤ (G.neighborFinset v ∩ Y).card)
    (C' : Finset V) (a' : V) (hC'Y : C' ⊆ Y) (ha'C' : a' ∈ C') (ha'u : G.Adj a' u)
    (hclosed : ∀ x ∈ C', ∀ y ∈ G.neighborFinset x ∩ Y, y ∈ C') (hC'6 : C'.card = 6)
    (hw : ∃ w ∈ C', G.Adj a' w) :
    ∃ T : Finset V, T ⊆ C' ∧ T.card ≤ 2 ∧
      (∀ t ∈ T, t = a' ∨ G.Adj t a' ∨ ∃ s ∈ T, G.Adj t s ∧ G.Adj s a') ∧
      (∀ v ∈ C', v = a' ∨ v ∈ T ∨ G.Adj v a' ∨ G.Adj v u ∨ ∃ t ∈ T, G.Adj v t) := by
  classical
  let B : Finset V := C'.erase a'
  have hBcard : B.card = 5 := by rw [Finset.card_erase_of_mem ha'C', hC'6]
  have hBsub : B ⊆ C' := Finset.erase_subset _ _
  by_cases hbad : ∃ v ∈ B, ¬ G.Adj v u ∧ ¬ G.Adj v a'
  · obtain ⟨v0, hv0B, hv0u, hv0a⟩ := hbad
    obtain ⟨w, hwC', hwa'⟩ := hw
    have hv0Y : v0 ∈ Y := hC'Y (hBsub hv0B)
    have hN4 : 4 ≤ (G.neighborFinset v0 ∩ Y).card := hYint4 v0 hv0Y hv0u
    have hNsub : G.neighborFinset v0 ∩ Y ⊆ B.erase v0 := by
      intro y hy
      have hadj : G.Adj v0 y := (G.mem_neighborFinset v0 y).mp (Finset.mem_inter.mp hy).1
      have hyC' : y ∈ C' := hclosed v0 (hBsub hv0B) y hy
      exact Finset.mem_erase.mpr ⟨fun h => G.loopless.irrefl v0 (h ▸ hadj),
        Finset.mem_erase.mpr ⟨fun h => hv0a (h ▸ hadj), hyC'⟩⟩
    have hBe : (B.erase v0).card = 4 := by rw [Finset.card_erase_of_mem hv0B, hBcard]
    have hle := Finset.card_le_card hNsub
    have hsubeq : G.neighborFinset v0 ∩ Y = B.erase v0 :=
      Finset.eq_of_subset_of_card_le hNsub (by omega)
    have hadj_all : ∀ x ∈ B, x ≠ v0 → G.Adj v0 x := by
      intro x hxB hxv
      have hx : x ∈ B.erase v0 := Finset.mem_erase.mpr ⟨hxv, hxB⟩
      exact (G.mem_neighborFinset v0 x).mp (Finset.mem_inter.mp (hsubeq ▸ hx)).1
    have hwa'ne : w ≠ a' := fun h => G.loopless.irrefl a' (h ▸ hwa')
    have hwv0 : w ≠ v0 := fun h => hv0a (h ▸ hwa'.symm)
    have hwB : w ∈ B := Finset.mem_erase.mpr ⟨hwa'ne, hwC'⟩
    have hv0w : G.Adj v0 w := hadj_all w hwB hwv0
    refine ⟨{v0, w}, ?_, ?_, ?_, ?_⟩
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact hBsub hv0B
      · rw [Finset.mem_singleton.mp ht']; exact hwC'
    · have hci := Finset.card_insert_le v0 ({w} : Finset V)
      have hcs : ({w} : Finset V).card = 1 := Finset.card_singleton w
      show (insert v0 {w} : Finset V).card ≤ 2
      omega
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · refine Or.inr (Or.inr ⟨w, ?_, hv0w, hwa'.symm⟩)
        rw [Finset.mem_insert, Finset.mem_singleton]; exact Or.inr rfl
      · rw [Finset.mem_singleton.mp ht']
        exact Or.inr (Or.inl hwa'.symm)
    · intro v hvC'
      by_cases hva : v = a'
      · exact Or.inl hva
      · have hvB : v ∈ B := Finset.mem_erase.mpr ⟨hva, hvC'⟩
        by_cases hvt : v ∈ ({v0, w} : Finset V)
        · exact Or.inr (Or.inl hvt)
        · by_cases hvu : G.Adj v u
          · exact Or.inr (Or.inr (Or.inr (Or.inl hvu)))
          · by_cases hva' : G.Adj v a'
            · exact Or.inr (Or.inr (Or.inl hva'))
            · have hvv0 : v ≠ v0 := by
                intro h; exact hvt (by rw [h]; simp)
              exact Or.inr (Or.inr (Or.inr (Or.inr ⟨v0, by simp,
                (hadj_all v hvB hvv0).symm⟩)))
  · have hbad' : ∀ v ∈ B, ¬(¬ G.Adj v u ∧ ¬ G.Adj v a') := by
      intro v hv h
      exact hbad ⟨v, hv, h.1, h.2⟩
    refine ⟨∅, Finset.empty_subset _, by simp, ?_, ?_⟩
    · intro t ht; exact absurd ht (Finset.notMem_empty t)
    · intro v hvC'
      by_cases hva : v = a'
      · exact Or.inl hva
      · have hvB : v ∈ B := Finset.mem_erase.mpr ⟨hva, hvC'⟩
        by_cases hvu : G.Adj v u
        · exact Or.inr (Or.inr (Or.inr (Or.inl hvu)))
        · have hva' : G.Adj v a' := by
            by_cases h2 : G.Adj v a'
            · exact h2
            · exact absurd ⟨hvu, h2⟩ (hbad' v hvB)
          exact Or.inr (Or.inr (Or.inl hva'))

/-! ### The `(3, 10)` cell -/

set_option maxHeartbeats 2000000 in
/-- **`(3, 10)` cell traceable** (`n = 15`, carries `Ls G < 8` and the kernel `K10Kernel`). -/
theorem delZ_s4_k1_traceable_3_10_aux (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z u : V) (huz_ne : u ≠ z) (hnotuz : ¬ G.Adj u z)
    (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v) (hdz : G.degree z < 4)
    (X Y : Finset V)
    (hzX : z ∉ X) (hzY : z ∉ Y) (huX : u ∉ X) (huY : u ∉ Y)
    (hdisj : Disjoint X Y)
    (hpart : ∀ v : V, v ≠ z → v ≠ u → v ∈ X ∨ v ∈ Y)
    (hnoXY : ∀ a' ∈ X, ∀ b' ∈ Y, ¬ G.Adj a' b')
    (hcard : X.card + Y.card + 2 = Fintype.card V)
    (hX3 : X.card = 3) (hY10 : Y.card = 10)
    (hXmin : ∀ v ∈ X, 2 ≤ (G.neighborFinset v ∩ X).card)
    (hYmin : ∀ v ∈ Y, 2 ≤ (G.neighborFinset v ∩ Y).card)
    (hLs : Ls G < 8)
    (hkern : K10Kernel.{u}) :
    IsTraceable G := by
  classical
  have hcV : Fintype.card V = 15 := by omega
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
    have hw' : w ∈ X.erase v := Finset.mem_erase.mpr ⟨hwv, hw⟩
    have hw'' : w ∈ G.neighborFinset v ∩ X := heq ▸ hw'
    exact (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw'').1
  obtain ⟨hNz_sub, hNz_le3, hsp0, hsp1, hXint3, hYint3, hXint4, hYint4, hX34, hY34,
    hnoZX, hnoZY⟩ :=
    delZ_s4_k1_struct G z u huz_ne X Y hzX hzY huX huY hdisj hpart hnoXY hrest hdz hXmin hYmin
  have hXu : ∀ v ∈ X, G.Adj v u ∧ G.Adj v z := hX34 hX3
  have hZY : ∀ v ∈ Y, ¬ G.Adj v z := hnoZX hX3
  have hYint : ∀ v ∈ Y, 3 ≤ (G.neighborFinset v ∩ Y).card :=
    fun v hv => hYint3 v hv (hZY v hv)
  have hYint4' : ∀ v ∈ Y, ¬ G.Adj v u → 4 ≤ (G.neighborFinset v ∩ Y).card :=
    fun v hv h => hYint4 v hv h (hZY v hv)
  have hpart' : ∀ v : V, v ≠ z → v ≠ u → v ∈ Y ∨ v ∈ X := by
    intro v h1 h2
    rcases hpart v h1 h2 with h | h
    · exact Or.inr h
    · exact Or.inl h
  have hno' : ∀ a' ∈ Y, ∀ b' ∈ X, ¬ G.Adj a' b' := by
    intro a' ha' b' hb' hadj
    exact hnoXY b' hb' a' ha' hadj.symm
  obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
  obtain ⟨a0, ha0Y, -, hqadj⟩ :=
    delZ_s4_k1_comp_anchor G hConn u z Y X hzY huY hpart' hno' v0 hv0
  have ha0u : G.Adj a0 u := by
    rcases hqadj with h | h
    · exact h
    · exact absurd h (hZY a0 ha0Y)
  haveI : Nonempty (Y : Set V) := ⟨⟨a0, ha0Y⟩⟩
  obtain ⟨x1, hx1X⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
  have hx1u : G.Adj x1 u := (hXu x1 hx1X).1
  have hx1z : G.Adj x1 z := (hXu x1 hx1X).2
  -- the induced graph on `Y`
  let H := G.induce (Y : Set V)
  have hHcardY : Fintype.card (Y : Set V) = Y.card := Fintype.card_coe Y
  have hHcard : Fintype.card (Y : Set V) = 10 := by rw [hHcardY, hY10]
  have hHdeg : ∀ x : (Y : Set V), H.degree x = (G.neighborFinset x.1 ∩ Y).card := by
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
  have hHmin : ∀ x : (Y : Set V), 3 ≤ H.degree x := fun x => by
    rw [hHdeg x]; exact hYint x.1 x.2
  -- the `u`-neighbours inside `Y`
  let A' : Finset (Y : Set V) := Finset.univ.filter (fun x => G.Adj u x.1)
  have hA'mem : ∀ x : (Y : Set V), x ∈ A' ↔ G.Adj u x.1 := by
    intro x; simp [A']
  -- splicing: a Hamiltonian path of `Y` from a neighbour of `u`
  have hsplice : ∀ (Q : PathVec G 9), (∀ i, Q.f i ∈ Y) → G.Adj u (Q.f 0) → IsTraceable G := by
    intro Q hQY huQ
    have hu_notin : ∀ i, Q.f i ≠ u := fun i h => huY (h ▸ hQY i)
    let P1 := Q.consHead u hu_notin huQ
    have hP1mem : ∀ i, P1.f i ∈ insert u Y := consHead_mem Q u hu_notin huQ Y hQY
    have hP1_0 : P1.f 0 = u := consHead_f_zero Q u hu_notin huQ
    obtain ⟨y1, y2, y3, hy12, hy13, hy23, hXeq⟩ := Finset.card_eq_three.mp hX3
    have hy1X : y1 ∈ X := by rw [hXeq]; simp
    have hy2X : y2 ∈ X := by rw [hXeq]; simp
    have hy3X : y3 ∈ X := by rw [hXeq]; simp
    have hmem_ne : ∀ v ∈ insert u Y, ∀ w ∈ X, v ≠ w := by
      intro v hv w hw h
      rcases Finset.mem_insert.mp hv with h1 | h1
      · have hwu : w = u := by rw [← h, h1]
        exact huX (hwu ▸ hw)
      · exact Finset.disjoint_left.mp hdisj hw (h ▸ h1)
    have hy3_not : ∀ i, P1.f i ≠ y3 := fun i => hmem_ne _ (hP1mem i) y3 hy3X
    have hadj_y3 : G.Adj y3 (P1.f 0) := by rw [hP1_0]; exact (hXu y3 hy3X).1
    let P2 := P1.consHead y3 hy3_not hadj_y3
    have hP2mem : ∀ i, P2.f i ∈ insert y3 (insert u Y) :=
      consHead_mem P1 y3 hy3_not hadj_y3 (insert u Y) hP1mem
    have hP2_0 : P2.f 0 = y3 := consHead_f_zero P1 y3 hy3_not hadj_y3
    have hy2_not : ∀ i, P2.f i ≠ y2 := by
      intro i h
      rcases Finset.mem_insert.mp (hP2mem i) with h1 | h1
      · exact hy23 (h.symm.trans h1)
      · exact hmem_ne _ h1 y2 hy2X h
    have hadj_y2 : G.Adj y2 (P2.f 0) := by
      rw [hP2_0]
      exact hXclique y2 hy2X y3 hy3X (Ne.symm hy23)
    let P3 := P2.consHead y2 hy2_not hadj_y2
    have hP3mem : ∀ i, P3.f i ∈ insert y2 (insert y3 (insert u Y)) :=
      consHead_mem P2 y2 hy2_not hadj_y2 (insert y3 (insert u Y)) hP2mem
    have hP3_0 : P3.f 0 = y2 := consHead_f_zero P2 y2 hy2_not hadj_y2
    have hy1_not : ∀ i, P3.f i ≠ y1 := by
      intro i h
      rcases Finset.mem_insert.mp (hP3mem i) with h1 | h1
      · exact hy12 (h.symm.trans h1)
      · rcases Finset.mem_insert.mp h1 with h2 | h2
        · exact hy13 (h.symm.trans h2)
        · exact hmem_ne _ h2 y1 hy1X h
    have hadj_y1 : G.Adj y1 (P3.f 0) := by
      rw [hP3_0]
      exact hXclique y1 hy1X y2 hy2X (Ne.symm hy12)
    let P4 := P3.consHead y1 hy1_not hadj_y1
    have hP4mem : ∀ i, P4.f i ∈ insert y1 (insert y2 (insert y3 (insert u Y))) :=
      consHead_mem P3 y1 hy1_not hadj_y1 (insert y2 (insert y3 (insert u Y))) hP3mem
    have hP4_0 : P4.f 0 = y1 := consHead_f_zero P3 y1 hy1_not hadj_y1
    have hz_notin : ∀ i, P4.f i ≠ z := by
      intro i h
      rcases Finset.mem_insert.mp (hP4mem i) with h1 | h1
      · exact hzX (by rw [← h, h1]; exact hy1X)
      · rcases Finset.mem_insert.mp h1 with h2 | h2
        · exact hzX (by rw [← h, h2]; exact hy2X)
        · rcases Finset.mem_insert.mp h2 with h3 | h3
          · exact hzX (by rw [← h, h3]; exact hy3X)
          · rcases Finset.mem_insert.mp h3 with h4 | h4
            · exact huz_ne (by rw [← h, h4])
            · exact hzY (h ▸ h4)
    have hadj_z : G.Adj z (P4.f 0) := by
      rw [hP4_0]
      exact (hXu y1 hy1X).2.symm
    let P5 := P4.consHead z hz_notin hadj_z
    refine isTraceable_of_pathVec_card G P5 ?_
    omega
  have hmemc : ∀ v a : V, G.Adj v a → a ∈ closedN G v := by
    intro v a h
    simp only [closedN, Finset.mem_insert]
    exact Or.inr ((G.mem_neighborFinset v a).mpr h)
  by_cases hHconn : H.Connected
  · by_cases hAend : ∃ Q : PathVec H 9, Q.f 0 ∈ A' ∨ Q.f (Fin.last 9) ∈ A'
    · -- (A) some Hamiltonian path of `Y` ends in a neighbour of `u`
      obtain ⟨QH, hQ⟩ := hAend
      let Q : PathVec G 9 :=
        { f := fun i => (QH.f i).1
          inj := fun i j h => QH.inj (Subtype.ext h)
          adj := fun i => QH.adj i }
      have hQY : ∀ i, Q.f i ∈ Y := fun i => (QH.f i).2
      rcases hQ with h | h
      · exact hsplice Q hQY ((hA'mem _).mp h)
      · have hQY' : ∀ i, Q.reverse.f i ∈ Y := fun i => by
          simp only [PathVec.reverse]; exact hQY _
        have h0 : G.Adj u (Q.reverse.f 0) := by
          rw [PathVec.reverse_zero]
          exact (hA'mem _).mp h
        exact hsplice Q.reverse hQY' h0
    · -- (B) no such path: the kernel gives `S`, and `{u, x₁} ∪ S` is a CDS
      exfalso
      have hnoend : ∀ Q : PathVec H 9, Q.f 0 ∉ A' ∧ Q.f (Fin.last 9) ∉ A' := fun Q =>
        ⟨fun h => hAend ⟨Q, Or.inl h⟩, fun h => hAend ⟨Q, Or.inr h⟩⟩
      have hAne : A'.Nonempty := ⟨⟨a0, ha0Y⟩, (hA'mem _).mpr ha0u.symm⟩
      have hA3 : ∀ x : (Y : Set V), H.degree x = 3 → x ∈ A' := by
        intro x hx
        by_contra hxA
        have hnu : ¬ G.Adj x.1 u := fun h => hxA ((hA'mem _).mpr h.symm)
        have h4 := hYint4' x.1 x.2 hnu
        rw [hHdeg] at hx
        omega
      obtain ⟨S, hScard, hScomp, hSdom⟩ := hkern H hHcard hHconn hHmin A' hAne hA3 hnoend
      have hDcard : (insert u (insert x1 (S.image Subtype.val)) : Finset V).card
          ≤ Fintype.card V - 8 := by
        have h1 : (insert u (insert x1 (S.image Subtype.val)) : Finset V).card
            ≤ (insert x1 (S.image Subtype.val) : Finset V).card + 1 := Finset.card_insert_le _ _
        have h2 : (insert x1 (S.image Subtype.val) : Finset V).card
            ≤ ((S.image Subtype.val) : Finset V).card + 1 := Finset.card_insert_le _ _
        have h3 : ((S.image Subtype.val) : Finset V).card ≤ S.card := Finset.card_image_le
        omega
      have hDconn : IsConnectedSet G (insert u (insert x1 (S.image Subtype.val)) : Finset V) := by
        have hreach_u : ∀ d ∈ (insert u (insert x1 (S.image Subtype.val)) : Finset V),
            ReachIn G (insert u (insert x1 (S.image Subtype.val)) : Finset V) d u := by
          intro d hd
          rcases Finset.mem_insert.mp hd with hdu | hd1
          · rw [hdu]
            exact rIn_refl G _ (Finset.mem_insert_self u _)
          · rcases Finset.mem_insert.mp hd1 with hdx | hd2
            · rw [hdx]
              exact rIn_step G _ (Finset.mem_insert_of_mem (Finset.mem_insert_self x1 _))
                (Finset.mem_insert_self u _) hx1u
            · obtain ⟨s', hs'S, hs'd⟩ := Finset.mem_image.mp hd2
              rw [← hs'd]
              obtain ⟨a', ha'mem, hreach⟩ := hScomp s' hs'S
              obtain ⟨ha'S, ha'A⟩ := Finset.mem_inter.mp ha'mem
              obtain ⟨w, hw⟩ := hreach
              let f : H →g G := ⟨fun v => v.1, fun h => h⟩
              have hstep : ReachIn G (insert u (insert x1 (S.image Subtype.val)) : Finset V)
                  s'.1 a'.1 := by
                refine ⟨w.map f, fun y hy => ?_⟩
                rw [SimpleGraph.Walk.support_map] at hy
                simp only [List.mem_map] at hy
                obtain ⟨z', hz', rfl⟩ := hy
                exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_image.mpr ⟨z', hw z' hz', rfl⟩))
              have ha'D : a'.1 ∈ (insert u (insert x1 (S.image Subtype.val)) : Finset V) :=
                Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_image.mpr ⟨a', ha'S, rfl⟩))
              have h2 : ReachIn G (insert u (insert x1 (S.image Subtype.val)) : Finset V)
                  a'.1 u :=
                rIn_step G _ ha'D (Finset.mem_insert_self u _) ((hA'mem a').mp ha'A).symm
              exact rIn_trans G _ hstep h2
        refine ⟨⟨u, Finset.mem_insert_self u _⟩, fun a ha b hb => ?_⟩
        exact rIn_trans G _ (hreach_u a ha) (rIn_symm G _ (hreach_u b hb))
      have hDdom : IsDomSet G (insert u (insert x1 (S.image Subtype.val)) : Finset V) := by
        intro v
        by_cases hvX : v ∈ X
        · exact ⟨u, Finset.mem_insert_self u _, hmemc v u (hXu v hvX).1⟩
        · by_cases hvY : v ∈ Y
          · have h1 := hSdom ⟨v, hvY⟩
            rcases h1 with hmem | ⟨d, hdS, hadj⟩
            · rcases Finset.mem_union.mp hmem with hA | hS
              · exact ⟨u, Finset.mem_insert_self u _, hmemc v u ((hA'mem _).mp hA).symm⟩
              · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_image.mpr ⟨⟨v, hvY⟩, hS, rfl⟩)), by simp [closedN]⟩
            · exact ⟨d.1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_image.mpr ⟨d, hdS, rfl⟩)), hmemc v d.1 hadj⟩
          · have hvu_or : v = z ∨ v = u := by
              by_contra hcon
              push Not at hcon
              rcases hpart v hcon.1 hcon.2 with h | h
              · exact hvX h
              · exact hvY h
            rcases hvu_or with hvz | hvu
            · exact ⟨x1, Finset.mem_insert_of_mem (Finset.mem_insert_self x1 _),
                by rw [hvz]; exact hmemc z x1 hx1z.symm⟩
            · exact ⟨u, Finset.mem_insert_self u _,
                by rw [hvu]; simp [closedN]⟩
      exact delZ_s4_cds_contra G hLs (by omega)
        (insert u (insert x1 (S.image Subtype.val)) : Finset V) hDcard hDconn hDdom
  · -- (C) `H` disconnected: components have size `≥ 4`, sum `10`
    exfalso
    obtain ⟨aU, bU, hab⟩ : ∃ a b : (Y : Set V), ¬ H.Reachable a b := by
      by_contra hall
      push Not at hall
      exact hHconn (SimpleGraph.Connected.mk hall)
    let Cu : Finset V := Y.filter (fun w => ∃ hw : w ∈ Y, H.Reachable aU ⟨w, hw⟩)
    let Cv : Finset V := Y \ Cu
    have haUCu : aU.1 ∈ Cu :=
      Finset.mem_filter.mpr ⟨aU.2, aU.2, SimpleGraph.Reachable.refl aU⟩
    have hbUCv : bU.1 ∈ Cv :=
      Finset.mem_sdiff.mpr ⟨bU.2, fun h => hab (Finset.mem_filter.mp h).2.choose_spec⟩
    have hcomp_ge4 : ∀ x ∈ Y, ∀ Comp : Finset V, Comp ⊆ Y → x ∈ Comp →
        (∀ y ∈ G.neighborFinset x ∩ Y, y ∈ Comp) → 4 ≤ Comp.card := by
      intro x hxY Comp _ hxComp hclosed
      have hsub : insert x (G.neighborFinset x ∩ Y) ⊆ Comp := fun t ht => by
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · exact hxComp
        · exact hclosed t ht'
      have hnx : x ∉ G.neighborFinset x ∩ Y := fun h =>
        G.loopless.irrefl x ((G.mem_neighborFinset x x).mp (Finset.mem_inter.mp h).1)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnx] at hc
      have h3 := hYint x hxY
      omega
    have hCu_closed : ∀ x ∈ Cu, ∀ y ∈ G.neighborFinset x ∩ Y, y ∈ Cu := by
      intro x hx y hy
      have hxY := (Finset.mem_filter.mp hx).1
      have hyY := (Finset.mem_inter.mp hy).2
      have hadj : G.Adj x y := (G.mem_neighborFinset x y).mp (Finset.mem_inter.mp hy).1
      exact Finset.mem_filter.mpr ⟨hyY, hyY, (Finset.mem_filter.mp hx).2.choose_spec.trans
        (SimpleGraph.Adj.reachable (show H.Adj ⟨x, hxY⟩ ⟨y, hyY⟩ from hadj))⟩
    have hCv_closed : ∀ x ∈ Cv, ∀ y ∈ G.neighborFinset x ∩ Y, y ∈ Cv := by
      intro x hx y hy
      have hxY := (Finset.mem_sdiff.mp hx).1
      have hxC := (Finset.mem_sdiff.mp hx).2
      have hyY := (Finset.mem_inter.mp hy).2
      have hadj : G.Adj x y := (G.mem_neighborFinset x y).mp (Finset.mem_inter.mp hy).1
      exact Finset.mem_sdiff.mpr ⟨hyY, fun hcu => hxC (Finset.mem_filter.mpr ⟨hxY, hxY,
        (Finset.mem_filter.mp hcu).2.choose_spec.trans
          (SimpleGraph.Adj.reachable (show H.Adj ⟨y, hyY⟩ ⟨x, hxY⟩ from hadj.symm))⟩)⟩
    have hCu_ge4 : 4 ≤ Cu.card :=
      hcomp_ge4 aU.1 aU.2 Cu (Finset.filter_subset _ _) haUCu fun t ht => by
        have htY := (Finset.mem_inter.mp ht).2
        have haT : H.Adj aU ⟨t, htY⟩ := (G.mem_neighborFinset aU.1 t).mp (Finset.mem_inter.mp ht).1
        exact Finset.mem_filter.mpr ⟨htY, htY, haT.reachable⟩
    have hCv_ge4 : 4 ≤ Cv.card :=
      hcomp_ge4 bU.1 bU.2 Cv Finset.sdiff_subset hbUCv fun t ht => by
        have htY := (Finset.mem_inter.mp ht).2
        have hbT : H.Adj bU ⟨t, htY⟩ := (G.mem_neighborFinset bU.1 t).mp (Finset.mem_inter.mp ht).1
        exact Finset.mem_sdiff.mpr ⟨htY,
          fun h => hab ((Finset.mem_filter.mp h).2.choose_spec.trans hbT.symm.reachable)⟩
    have hdj : Disjoint Cu Cv := Finset.disjoint_left.mpr fun w h1 h2 => (Finset.mem_sdiff.mp h2).2 h1
    have hsub8 : Cu ∪ Cv ⊆ Y := Finset.union_subset (Finset.filter_subset _ _) Finset.sdiff_subset
    have hYeq : Cu ∪ Cv = Y := by
      refine Finset.Subset.antisymm hsub8 ?_
      intro w hw
      by_cases h : w ∈ Cu
      · exact Finset.mem_union.mpr (Or.inl h)
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hw, h⟩))
    have hsum10 : Cu.card + Cv.card = 10 := by
      have h := Finset.card_union_of_disjoint hdj
      rw [hYeq, hY10] at h
      omega
    have hpartC : ∀ v : V, v ≠ z → v ≠ u → v ∈ Cu ∨ v ∈ X ∪ Cv := by
      intro v h1 h2
      rcases hpart v h1 h2 with hvX | hvY
      · exact Or.inr (Finset.mem_union.mpr (Or.inl hvX))
      · have hv : v ∈ Cu ∪ Cv := hYeq ▸ hvY
        rcases Finset.mem_union.mp hv with h | h
        · exact Or.inl h
        · exact Or.inr (Finset.mem_union.mpr (Or.inr h))
    have hnoC : ∀ a' ∈ Cu, ∀ b' ∈ X ∪ Cv, ¬ G.Adj a' b' := by
      intro a' ha' b' hb' hadj
      rcases Finset.mem_union.mp hb' with hbX | hbCv
      · exact hnoXY b' hbX a' (Finset.mem_filter.mp ha').1 hadj.symm
      · have haY : a' ∈ Y := (Finset.mem_filter.mp ha').1
        have hbY : b' ∈ Y := (Finset.mem_sdiff.mp hbCv).1
        have hreach : H.Reachable aU ⟨a', haY⟩ := (Finset.mem_filter.mp ha').2.choose_spec
        have hbCu : b' ∈ Cu := Finset.mem_filter.mpr ⟨hbY, hbY,
          hreach.trans (SimpleGraph.Adj.reachable (show H.Adj ⟨a', haY⟩ ⟨b', hbY⟩ from hadj))⟩
        exact (Finset.mem_sdiff.mp hbCv).2 hbCu
    obtain ⟨a1, ha1Cu, -, hq1⟩ :=
      delZ_s4_k1_comp_anchor G hConn u z Cu (X ∪ Cv)
        (fun h => hzY (Finset.filter_subset _ _ h))
        (fun h => huY (Finset.filter_subset _ _ h))
        hpartC hnoC aU.1 haUCu
    have ha1u : G.Adj a1 u := by
      rcases hq1 with h | h
      · exact h
      · exact absurd h (hZY a1 (Finset.mem_filter.mp ha1Cu).1)
    have hpartD : ∀ v : V, v ≠ z → v ≠ u → v ∈ Cv ∨ v ∈ X ∪ Cu := by
      intro v h1 h2
      rcases hpart v h1 h2 with hvX | hvY
      · exact Or.inr (Finset.mem_union.mpr (Or.inl hvX))
      · have hv : v ∈ Cu ∪ Cv := hYeq ▸ hvY
        rcases Finset.mem_union.mp hv with h | h
        · exact Or.inr (Finset.mem_union.mpr (Or.inr h))
        · exact Or.inl h
    have hnoD : ∀ a' ∈ Cv, ∀ b' ∈ X ∪ Cu, ¬ G.Adj a' b' := by
      intro a' ha' b' hb' hadj
      rcases Finset.mem_union.mp hb' with hbX | hbCu
      · exact hnoXY b' hbX a' (Finset.mem_sdiff.mp ha').1 hadj.symm
      · have haY : a' ∈ Y := (Finset.mem_sdiff.mp ha').1
        have hbY : b' ∈ Y := (Finset.mem_filter.mp hbCu).1
        have hreach : H.Reachable aU ⟨b', hbY⟩ := (Finset.mem_filter.mp hbCu).2.choose_spec
        have haCu : a' ∈ Cu := Finset.mem_filter.mpr ⟨haY, haY,
          hreach.trans (SimpleGraph.Adj.reachable (show H.Adj ⟨b', hbY⟩ ⟨a', haY⟩ from hadj.symm))⟩
        exact (Finset.mem_sdiff.mp ha').2 haCu
    obtain ⟨a2, ha2Cv, -, hq2⟩ :=
      delZ_s4_k1_comp_anchor G hConn u z Cv (X ∪ Cu)
        (fun h => hzY (Finset.sdiff_subset h))
        (fun h => huY (Finset.sdiff_subset h))
        hpartD hnoD bU.1 hbUCv
    have ha2u : G.Adj a2 u := by
      rcases hq2 with h | h
      · exact h
      · exact absurd h (hZY a2 (Finset.mem_sdiff.mp ha2Cv).1)
    have hCuY : Cu ⊆ Y := Finset.filter_subset _ _
    have hCvY : Cv ⊆ Y := Finset.sdiff_subset
    -- the unified CDS construction
    have mkD : ∀ (T1 T2 : Finset V), T1.card + T2.card ≤ 2 →
        (∀ t ∈ T1, t = a1 ∨ G.Adj t a1 ∨ ∃ s ∈ T1, G.Adj t s ∧ G.Adj s a1) →
        (∀ t ∈ T2, t = a2 ∨ G.Adj t a2 ∨ ∃ s ∈ T2, G.Adj t s ∧ G.Adj s a2) →
        (∀ v ∈ Cu, v = a1 ∨ v ∈ T1 ∨ G.Adj v a1 ∨ G.Adj v u ∨ ∃ t ∈ T1, G.Adj v t) →
        (∀ v ∈ Cv, v = a2 ∨ v ∈ T2 ∨ G.Adj v a2 ∨ G.Adj v u ∨ ∃ t ∈ T2, G.Adj v t) →
        False := by
      intro T1 T2 hTcard hTatt1 hTatt2 hTdom1 hTdom2
      let D : Finset V := insert u (insert x1 (insert a1 (insert a2 (T1 ∪ T2))))
      have hDcard : D.card ≤ Fintype.card V - 8 := by
        change (insert u (insert x1 (insert a1 (insert a2 (T1 ∪ T2)))) : Finset V).card
          ≤ Fintype.card V - 8
        have h1 := Finset.card_insert_le u (insert x1 (insert a1 (insert a2 (T1 ∪ T2))))
        have h2 := Finset.card_insert_le x1 (insert a1 (insert a2 (T1 ∪ T2)))
        have h3 := Finset.card_insert_le a1 (insert a2 (T1 ∪ T2))
        have h4 := Finset.card_insert_le a2 (T1 ∪ T2)
        have h5 : (T1 ∪ T2 : Finset V).card ≤ T1.card + T2.card := Finset.card_union_le T1 T2
        omega
      have hDconn : IsConnectedSet G D := by
        have huD : u ∈ D := Finset.mem_insert_self u _
        have hx1D : x1 ∈ D := Finset.mem_insert_of_mem (Finset.mem_insert_self x1 _)
        have ha1D : a1 ∈ D := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_self a1 _))
        have ha2D : a2 ∈ D := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_insert_self a2 _)))
        have hreach_u : ∀ d ∈ D, ReachIn G D d u := by
          intro d hd
          rcases Finset.mem_insert.mp hd with rfl | hd1
          · exact rIn_refl G D huD
          · rcases Finset.mem_insert.mp hd1 with rfl | hd2
            · exact rIn_step G D hx1D huD hx1u
            · rcases Finset.mem_insert.mp hd2 with rfl | hd3
              · exact rIn_step G D ha1D huD ha1u
              · rcases Finset.mem_insert.mp hd3 with rfl | hd4
                · exact rIn_step G D ha2D huD ha2u
                · have hd12 : d ∈ T1 ∪ T2 := hd4
                  have hdD : d ∈ D := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hd12)))
                  rcases Finset.mem_union.mp hd12 with h1 | h2
                  · rcases hTatt1 d h1 with he | hadj | ⟨s, hsT, hds, hsa⟩
                    · rw [he]; exact rIn_step G D ha1D huD ha1u
                    · exact rIn_trans G D (rIn_step G D hdD ha1D hadj)
                        (rIn_step G D ha1D huD ha1u)
                    · have hsD : s ∈ D := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                          (Finset.mem_union_left _ hsT))))
                      exact rIn_trans G D (rIn_step G D hdD hsD hds)
                        (rIn_trans G D (rIn_step G D hsD ha1D hsa) (rIn_step G D ha1D huD ha1u))
                  · rcases hTatt2 d h2 with he | hadj | ⟨s, hsT, hds, hsa⟩
                    · rw [he]; exact rIn_step G D ha2D huD ha2u
                    · exact rIn_trans G D (rIn_step G D hdD ha2D hadj)
                        (rIn_step G D ha2D huD ha2u)
                    · have hsD : s ∈ D := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                          (Finset.mem_union_right _ hsT))))
                      exact rIn_trans G D (rIn_step G D hdD hsD hds)
                        (rIn_trans G D (rIn_step G D hsD ha2D hsa) (rIn_step G D ha2D huD ha2u))
        refine ⟨⟨u, Finset.mem_insert_self u _⟩, fun a ha b hb => ?_⟩
        exact rIn_trans G D (hreach_u a ha) (rIn_symm G D (hreach_u b hb))
      have hDdom : IsDomSet G D := by
        intro v
        have huD : u ∈ D := Finset.mem_insert_self u _
        have hx1D : x1 ∈ D := Finset.mem_insert_of_mem (Finset.mem_insert_self x1 _)
        have ha1D : a1 ∈ D := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_self a1 _))
        have ha2D : a2 ∈ D := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_insert_self a2 _)))
        by_cases hvX : v ∈ X
        · exact ⟨u, huD, hmemc v u (hXu v hvX).1⟩
        · by_cases hvY : v ∈ Y
          · have hv : v ∈ Cu ∪ Cv := hYeq ▸ hvY
            rcases Finset.mem_union.mp hv with h | h
            · rcases hTdom1 v h with h1 | h2 | h3 | h4 | ⟨t, htT, hvt⟩
              · exact ⟨a1, ha1D, by rw [h1]; simp [closedN]⟩
              · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_insert_of_mem (Finset.mem_union_left _ h2)))), by simp [closedN]⟩
              · exact ⟨a1, ha1D, hmemc v a1 h3⟩
              · exact ⟨u, huD, hmemc v u h4⟩
              · exact ⟨t, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_insert_of_mem (Finset.mem_union_left _ htT)))), hmemc v t hvt⟩
            · rcases hTdom2 v h with h1 | h2 | h3 | h4 | ⟨t, htT, hvt⟩
              · exact ⟨a2, ha2D, by rw [h1]; simp [closedN]⟩
              · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_insert_of_mem (Finset.mem_union_right _ h2)))), by simp [closedN]⟩
              · exact ⟨a2, ha2D, hmemc v a2 h3⟩
              · exact ⟨u, huD, hmemc v u h4⟩
              · exact ⟨t, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_insert_of_mem (Finset.mem_union_right _ htT)))), hmemc v t hvt⟩
          · have hvu_or : v = z ∨ v = u := by
              by_contra hcon
              push Not at hcon
              rcases hpart v hcon.1 hcon.2 with h | h
              · exact hvX h
              · exact hvY h
            rcases hvu_or with hvz | hvu
            · exact ⟨x1, hx1D, by rw [hvz]; exact hmemc z x1 hx1z.symm⟩
            · exact ⟨u, huD, by rw [hvu]; simp [closedN]⟩
      exact delZ_s4_cds_contra G hLs (by omega) D hDcard hDconn hDdom
    by_cases hboth : Cu.card ≤ 5 ∧ Cv.card ≤ 5
    · refine mkD ∅ ∅ (by simp) ?_ ?_ ?_ ?_
      · intro t ht; exact absurd ht (Finset.notMem_empty t)
      · intro t ht; exact absurd ht (Finset.notMem_empty t)
      · intro v hv
        rcases k1_10_dom5 G u Y hYint4' Cu a1 hCuY ha1Cu ha1u hCu_closed hboth.1 v hv
          with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inr (Or.inl h2))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
      · intro v hv
        rcases k1_10_dom5 G u Y hYint4' Cv a2 hCvY ha2Cv ha2u hCv_closed hboth.2 v hv
          with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inr (Or.inl h2))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
    · by_cases hCu6 : Cu.card = 6
      · have hCv5 : Cv.card ≤ 5 := by omega
        have hw : ∃ w ∈ Cu, G.Adj a1 w := by
          have h3 := hYint a1 (hCuY ha1Cu)
          have hpos : 0 < (G.neighborFinset a1 ∩ Y).card := by omega
          obtain ⟨w, hwmem⟩ := Finset.card_pos.mp hpos
          exact ⟨w, hCu_closed a1 ha1Cu w hwmem,
            (G.mem_neighborFinset a1 w).mp (Finset.mem_inter.mp hwmem).1⟩
        obtain ⟨T, hTsub, hTcard, hTatt, hTdom⟩ :=
          k1_10_dom6 G u Y hYint4' Cu a1 hCuY ha1Cu ha1u hCu_closed hCu6 hw
        refine mkD T ∅ (by rw [Finset.card_empty, add_zero]; exact hTcard) hTatt ?_ ?_ ?_
        · intro t ht; exact absurd ht (Finset.notMem_empty t)
        · intro v hv
          rcases hTdom v hv with h1 | h2 | h3 | h4 | h5
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (Or.inl h3))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
        · intro v hv
          rcases k1_10_dom5 G u Y hYint4' Cv a2 hCvY ha2Cv ha2u hCv_closed hCv5 v hv
            with h1 | h2 | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inr (Or.inl h2))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
      · have hCv6 : Cv.card = 6 := by omega
        have hCu5 : Cu.card ≤ 5 := by omega
        have hw : ∃ w ∈ Cv, G.Adj a2 w := by
          have h3 := hYint a2 (hCvY ha2Cv)
          have hpos : 0 < (G.neighborFinset a2 ∩ Y).card := by omega
          obtain ⟨w, hwmem⟩ := Finset.card_pos.mp hpos
          exact ⟨w, hCv_closed a2 ha2Cv w hwmem,
            (G.mem_neighborFinset a2 w).mp (Finset.mem_inter.mp hwmem).1⟩
        obtain ⟨T, hTsub, hTcard, hTatt, hTdom⟩ :=
          k1_10_dom6 G u Y hYint4' Cv a2 hCvY ha2Cv ha2u hCv_closed hCv6 hw
        refine mkD ∅ T (by rw [Finset.card_empty, zero_add]; exact hTcard) ?_ hTatt ?_ ?_
        · intro t ht; exact absurd ht (Finset.notMem_empty t)
        · intro v hv
          rcases k1_10_dom5 G u Y hYint4' Cu a1 hCuY ha1Cu ha1u hCu_closed hCu5 v hv
            with h1 | h2 | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inr (Or.inl h2))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
        · intro v hv
          rcases hTdom v hv with h1 | h2 | h3 | h4 | h5
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (Or.inl h3))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))

/-- **Socket `hE1_notuz_rest` on the `(3, 10)` cell** (`n = 15`, carries `Ls G < 8` and
`K10Kernel`). -/
theorem delZ_s4_k1_traceable_310 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hn : 11 ≤ Fintype.card V ∧ Fintype.card V ≤ 16)
    (S : Finset V) (hzS : z ∉ S) (hS1 : S.card = 1)
    (hnotuz : ∀ u : V, S = {u} → ¬ G.Adj u z)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 2) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hnocn : ¬ (∀ u : V, S = {u} → ∃ (a : V) (ha : a ≠ z ∧ a ∉ S), G.Adj a u ∧ G.Adj a z ∧
        5 ≤ (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = f ⟨a, ha⟩)).card ∧
        4 ≤ (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ ≠ f ⟨a, ha⟩)).card))
    (hLs : Ls G < 8)
    (hkern : K10Kernel.{u})
    (h3 : (delZ_s4_cutFiber z S f (0 : Fin 2)).card = 3)
    (h10 : (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 10) :
    IsTraceable G := by
  classical
  let C0 : Finset V := Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = 0)
  let C1 : Finset V := Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = 1)
  obtain ⟨u, huz_ne, hSu, hz0, hz1, hu0, hu1, hdisj, hpart, hcard, hno01, hC0_3, hC1_3,
    hC0_min, hC1_min⟩ := delZ_s4_k1_setup G z hrest S hzS hS1 f hf hno
  exact delZ_s4_k1_traceable_3_10_aux G hConn z u huz_ne (hnotuz u hSu) hrest hdz
    C0 C1 hz0 hz1 hu0 hu1 hdisj hpart hno01 hcard h3 h10 hC0_min hC1_min hLs hkern

/-- **Socket `hE1_notuz_rest` on the `(10, 3)` cell** (`n = 15`, fibres swapped, carries
`Ls G < 8` and `K10Kernel`). -/
theorem delZ_s4_k1_traceable_103 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hn : 11 ≤ Fintype.card V ∧ Fintype.card V ≤ 16)
    (S : Finset V) (hzS : z ∉ S) (hS1 : S.card = 1)
    (hnotuz : ∀ u : V, S = {u} → ¬ G.Adj u z)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 2) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hnocn : ¬ (∀ u : V, S = {u} → ∃ (a : V) (ha : a ≠ z ∧ a ∉ S), G.Adj a u ∧ G.Adj a z ∧
        5 ≤ (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = f ⟨a, ha⟩)).card ∧
        4 ≤ (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ ≠ f ⟨a, ha⟩)).card))
    (hLs : Ls G < 8)
    (hkern : K10Kernel.{u})
    (h10 : (delZ_s4_cutFiber z S f (0 : Fin 2)).card = 10)
    (h3 : (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 3) :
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
  exact delZ_s4_k1_traceable_3_10_aux G hConn z u huz_ne (hnotuz u hSu) hrest hdz
    C1 C0 hz1 hz0 hu1 hu0 hdisj.symm hpart' hno01' hcard' h3 h10 hC1_min hC0_min hLs hkern

#print axioms WOWII190.delZ_s4_k1_traceable_3_10_aux
#print axioms WOWII190.delZ_s4_k1_traceable_310
#print axioms WOWII190.delZ_s4_k1_traceable_103
#print axioms WOWII190.k1_10_dom5
#print axioms WOWII190.k1_10_dom6

end WOWII190
