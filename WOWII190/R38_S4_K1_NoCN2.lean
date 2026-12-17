import WOWII190.R38_S4_K1_NoCN
import WOWII190.LongestCycle

/-!
# `R38_S4_K1_NoCN2.lean` — session 2 on the `k = 1`, `u ≁ z`, common-neighbour-free residual

What is proved here (0 sorry, 0 native_decide, axioms ⊆ {propext, choice, Quot.sound}):

* `nc2_hamPath_start` / `nc2_hamPath_end` — a Hamiltonian cycle on a fibre `C`
  (`CycleVec (G.induce C) C.card`) gives a spanning path of `C` with a prescribed endpoint.
* `nc2_hamCycle_of_ore_finset` — Ore's cycle condition on a fibre gives such a `CycleVec`.
* `delZ_s4_k1_rich_splice_path` — the **path-level rich splice**: if the rich fibre `X` carries
  a spanning path from a `z`-neighbour to a `u`-neighbour and the other fibre `Y` carries a
  spanning path with an anchor endpoint, then `G` is traceable.
* `nc2_swapF` + swap lemmas — swapping the two fibre labels is a symmetry of the whole
  (`k = 1`, `u ≁ z`, `¬hcn`) setup.
* `delZ_s4_k1_noCN2_reduced` — **the residual reduction with only the 12 unordered cells**:
  the `hE1_notuz_rest` residual follows from `hcell` on the 12 unordered cells
  `{4,7},{4,8},{5,6},{5,7},{6,6},{4,9},{5,8},{6,7},{4,10},{5,9},{6,8},{7,7}` (quantified over
  every admissible fibre labelling `f'`).

Exhaustive computation behind the remaining content (see `s4/_HANDOFF_39.md` ADDENDUM N):
the 22 ordered cells are all unconditionally true; the 6-fibre anchored-pair lemma `P6`
(378398 valid instances, 0 bad) and the 7-fibre endpoint lemma `P7'` (0 bad) hold, while the
naive 7-fibre anchored-pair lemma `P7` fails exactly on the five 7-vertex `δ ≥ 3` graphs
without a Hamiltonian cycle (`K_{3,4}`, `K_{3,4}+e`, `K1 ∨ K_{2,4}`, `K1 ∨ (K3 ⊔ K3)`,
`K3 ∨ I4`).
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Fibre Hamilton paths from a Hamiltonian cycle -/

/-- A Hamiltonian cycle of the induced graph on `C` gives a spanning path of `C` inside `G`
starting at any prescribed `w ∈ C`. -/
lemma nc2_hamPath_start (G : SimpleGraph V) (C : Finset V)
    (Cyc : CycleVec (G.induce (C : Set V)) C.card) (hm3 : 3 ≤ C.card)
    (w : V) (hw : w ∈ C) :
    ∃ P : PathVec G (C.card - 1), P.f 0 = w ∧ ∀ i, P.f i ∈ C := by
  have hcard : Fintype.card (C : Set V) = C.card := Fintype.card_coe C
  have hbij : Function.Bijective Cyc.f :=
    (Fintype.bijective_iff_injective_and_card Cyc.f).mpr
      ⟨Cyc.inj, by rw [Fintype.card_fin, hcard]⟩
  obtain ⟨r, hr⟩ := hbij.2 ⟨w, hw⟩
  let R := Cyc.rotate r
  refine ⟨{
    f := fun i => (R.f ⟨i.1, by omega⟩).1
    inj := fun a b hab => Fin.ext (by
      have h1 := congrArg Fin.val (R.inj (Subtype.ext hab)); dsimp at h1; exact h1)
    adj := fun t => by
      have hadj := R.adj ⟨t.1, by omega⟩
      have hstep : (⟨(t.1 + 1) % C.card, Nat.mod_lt _ (by omega)⟩ : Fin C.card)
          = ⟨t.succ.1, by simp; omega⟩ := by
        apply Fin.ext; simp only [Fin.val_succ]; exact Nat.mod_eq_of_lt (by omega)
      rw [hstep] at hadj; exact hadj
  }, ?_, fun i => (R.f _).2⟩
  dsimp only [R, CycleVec.rotate]
  have h0 : (⟨r.1 % C.card, Nat.mod_lt _ (by omega)⟩ : Fin C.card) = r :=
    Fin.ext (by simp [Nat.mod_eq_of_lt r.2])
  simpa [h0] using (congrArg Subtype.val hr)

/-- The same with the prescribed endpoint at the tail. -/
lemma nc2_hamPath_end (G : SimpleGraph V) (C : Finset V)
    (Cyc : CycleVec (G.induce (C : Set V)) C.card) (hm3 : 3 ≤ C.card)
    (w : V) (hw : w ∈ C) :
    ∃ P : PathVec G (C.card - 1), P.f (Fin.last (C.card - 1)) = w ∧ ∀ i, P.f i ∈ C := by
  obtain ⟨P, hP0, hPC⟩ := nc2_hamPath_start G C Cyc hm3 w hw
  exact ⟨P.reverse, by rw [PathVec.reverse_last, hP0], fun i => hPC _⟩

/-- Ore's cycle condition on a fibre gives a Hamiltonian cycle on the induced graph. -/
lemma nc2_hamCycle_of_ore_finset (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (h3 : 3 ≤ C.card)
    (hore : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ¬ G.Adj x y →
      C.card ≤ (G.neighborFinset x ∩ C).card + (G.neighborFinset y ∩ C).card) :
    Nonempty (CycleVec (G.induce (C : Set V)) C.card) := by
  classical
  let H := G.induce (C : Set V)
  have hcard : Fintype.card (C : Set V) = C.card := Fintype.card_coe C
  have hdeg : ∀ x : (C : Set V), H.degree x = (G.neighborFinset x.1 ∩ C).card := by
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

/-! ### Path-level rich splice -/

/-- **Path-level rich splice.**  If the fibre `X` has a spanning path `PX` from a `z`-neighbour
`xz` to a `u`-neighbour `xu`, and the fibre `Y` has a spanning path `PY` with an anchor endpoint
(`u`-anchor at the head, or `z`-anchor at the tail), then `G` is traceable. -/
theorem delZ_s4_k1_rich_splice_path (G : SimpleGraph V) [DecidableRel G.Adj]
    (u z : V) (huz : u ≠ z)
    (X Y : Finset V)
    (hzX : z ∉ X) (huX : u ∉ X) (hzY : z ∉ Y) (huY : u ∉ Y)
    (hdisj : Disjoint X Y)
    (hX1 : 1 ≤ X.card) (hY1 : 1 ≤ Y.card)
    (hcardV : X.card + Y.card + 2 = Fintype.card V)
    (xz xu : V) (hxzX : xz ∈ X)
    (hzxz : G.Adj z xz) (hxuu : G.Adj xu u)
    (PX : PathVec G (X.card - 1)) (hPX0 : PX.f 0 = xz)
    (hPXl : PX.f (Fin.last (X.card - 1)) = xu) (hPXm : ∀ i, PX.f i ∈ X)
    (PY : PathVec G (Y.card - 1)) (hPYm : ∀ i, PY.f i ∈ Y)
    (hanc : (G.Adj u (PY.f 0)) ∨ (G.Adj z (PY.f (Fin.last (Y.card - 1))))) :
    IsTraceable G := by
  rcases hanc with h | h
  · exact delZ_s4_k1_splice_A G u z xz xu (PY.f 0) X Y hzX huX hzY huY huz hdisj hX1 hY1
      hcardV PX hPX0 hPXl hPXm PY rfl hPYm hzxz hxuu h
  · exact delZ_s4_k1_splice_B G u z xz xu (PY.f (Fin.last (Y.card - 1))) (PY.f 0) X Y
      huX hzX huY hzY huz hdisj hX1 hY1 hcardV PY rfl rfl hPYm h.symm
      PX hPX0 hPXl hPXm hzxz hxuu

/-! ### Swapping the two fibre labels -/

/-- Swap the two fibre labels. -/
def nc2_swapF (z : V) (S : Finset V) (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 2) :
    {w : V // w ≠ z ∧ w ∉ S} → Fin 2 :=
  fun w => if f w = 0 then 1 else 0

private lemma nc2_swap2_inj : Function.Injective
    (fun t : Fin 2 => if t = 0 then (1 : Fin 2) else 0) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all

private lemma nc2_swap2_eq0 (t : Fin 2) :
    (if t = 0 then (1 : Fin 2) else 0) = 0 ↔ t = 1 := by
  fin_cases t <;> decide

private lemma nc2_swap2_eq1 (t : Fin 2) :
    (if t = 0 then (1 : Fin 2) else 0) = 1 ↔ t = 0 := by
  fin_cases t <;> decide

lemma nc2_cutFiber_swap_zero (z : V) (S : Finset V)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 2) :
    delZ_s4_cutFiber z S (nc2_swapF z S f) (0 : Fin 2) = delZ_s4_cutFiber z S f (1 : Fin 2) := by
  ext w
  simp only [delZ_s4_cutFiber, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h, hf⟩
    exact ⟨h, (nc2_swap2_eq0 (f ⟨w, h⟩)).mp hf⟩
  · rintro ⟨h, hf⟩
    exact ⟨h, (nc2_swap2_eq0 (f ⟨w, h⟩)).mpr hf⟩

lemma nc2_cutFiber_swap_one (z : V) (S : Finset V)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 2) :
    delZ_s4_cutFiber z S (nc2_swapF z S f) (1 : Fin 2) = delZ_s4_cutFiber z S f (0 : Fin 2) := by
  ext w
  simp only [delZ_s4_cutFiber, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h, hf⟩
    exact ⟨h, (nc2_swap2_eq1 (f ⟨w, h⟩)).mp hf⟩
  · rintro ⟨h, hf⟩
    exact ⟨h, (nc2_swap2_eq1 (f ⟨w, h⟩)).mpr hf⟩

lemma nc2_swapF_surj (z : V) (S : Finset V)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 2) (hf : Function.Surjective f) :
    Function.Surjective (nc2_swapF z S f) := by
  intro y
  obtain ⟨x, hx⟩ := hf (if y = 0 then (1 : Fin 2) else 0)
  refine ⟨x, ?_⟩
  dsimp only [nc2_swapF]
  rw [hx]
  fin_cases y <;> decide

lemma nc2_swapF_hno (G : SimpleGraph V) (z : V) (S : Finset V)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 2)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → nc2_swapF z S f u = nc2_swapF z S f v := by
  intro u v huv
  dsimp only [nc2_swapF]
  rw [hno u v huv]

/-- `¬hcn` is invariant under swapping the fibre labels (the condition only involves the two
fibre cardinalities, which are exchanged). -/
lemma nc2_hnocn_swap (G : SimpleGraph V) (z : V) (S : Finset V)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 2) :
    (¬ (∀ u : V, S = {u} → ∃ (a : V) (ha : a ≠ z ∧ a ∉ S), G.Adj a u ∧ G.Adj a z ∧
      5 ≤ (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S,
          f ⟨w, h⟩ = f ⟨a, ha⟩)).card ∧
      4 ≤ (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S,
          f ⟨w, h⟩ ≠ f ⟨a, ha⟩)).card))
    ↔
    (¬ (∀ u : V, S = {u} → ∃ (a : V) (ha : a ≠ z ∧ a ∉ S), G.Adj a u ∧ G.Adj a z ∧
      5 ≤ (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S,
          nc2_swapF z S f ⟨w, h⟩ = nc2_swapF z S f ⟨a, ha⟩)).card ∧
      4 ≤ (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S,
          nc2_swapF z S f ⟨w, h⟩ ≠ nc2_swapF z S f ⟨a, ha⟩)).card)) := by
  have heq : ∀ (a : V) (ha : a ≠ z ∧ a ∉ S),
      (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S,
        nc2_swapF z S f ⟨w, h⟩ = nc2_swapF z S f ⟨a, ha⟩))
      = (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S,
        f ⟨w, h⟩ = f ⟨a, ha⟩)) := by
    intro a ha
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h, hh⟩
      exact ⟨h, nc2_swap2_inj hh⟩
    · rintro ⟨h, hh⟩
      exact ⟨h, by dsimp only [nc2_swapF]; rw [hh]⟩
  have hne : ∀ (a : V) (ha : a ≠ z ∧ a ∉ S),
      (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S,
        nc2_swapF z S f ⟨w, h⟩ ≠ nc2_swapF z S f ⟨a, ha⟩))
      = (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S,
        f ⟨w, h⟩ ≠ f ⟨a, ha⟩)) := by
    intro a ha
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h, hh⟩
      refine ⟨h, fun hfe => hh ?_⟩
      dsimp only [nc2_swapF]; rw [hfe]
    · rintro ⟨h, hh⟩
      refine ⟨h, fun hsw => hh (nc2_swap2_inj hsw)⟩
  constructor
  · intro h hcon
    apply h
    intro u hu
    obtain ⟨a, ha, h1, h2, h3, h4⟩ := hcon u hu
    exact ⟨a, ha, h1, h2, by rw [← heq a ha]; exact h3, by rw [← hne a ha]; exact h4⟩
  · intro h hcon
    apply h
    intro u hu
    obtain ⟨a, ha, h1, h2, h3, h4⟩ := hcon u hu
    exact ⟨a, ha, h1, h2, by rw [heq a ha]; exact h3, by rw [hne a ha]; exact h4⟩

/-! ### Residual reduction with only the 12 unordered cells -/

/-- **Residual reduction with 12 unordered cells.**  Identical to `delZ_s4_k1_noCN_reduced`,
but the hypothesis family `hcell` is only required on the twelve unordered cells
`(4,7),(4,8),(5,6),(5,7),(6,6),(4,9),(5,8),(6,7),(4,10),(5,9),(6,8),(7,7)` (and is quantified
over every admissible fibre labelling `f'`, so that the swap symmetry can be applied). -/
theorem delZ_s4_k1_noCN2_reduced (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hn : 11 ≤ Fintype.card V ∧ Fintype.card V ≤ 16)
    (S : Finset V) (hzS : z ∉ S) (hS1 : S.card = 1)
    (hnotuz : ∀ u : V, S = {u} → ¬ G.Adj u z)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 2) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hnocn : ¬ (∀ u : V, S = {u} → ∃ (a : V) (ha : a ≠ z ∧ a ∉ S), G.Adj a u ∧ G.Adj a z ∧
      5 ≤ (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = f ⟨a, ha⟩)).card ∧
      4 ≤ (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ ≠ f ⟨a, ha⟩)).card))
    (h36 : ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 3 ∧
      (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 6))
    (h63 : ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 6 ∧
      (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 3))
    (h45 : ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 4 ∧
      (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 5))
    (h54 : ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 5 ∧
      (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 4))
    (h46 : ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 4 ∧
      (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 6))
    (h64 : ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 6 ∧
      (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 4))
    (h37 : ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 3 ∧
      (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 7))
    (h73 : ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 7 ∧
      (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 3))
    (h38 : ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 3 ∧
      (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 8))
    (h83 : ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 8 ∧
      (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 3))
    (h39 : ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 3 ∧
      (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 9))
    (h93 : ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 9 ∧
      (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 3))
    (h310 : ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 3 ∧
      (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 10))
    (h103 : ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 10 ∧
      (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 3))
    (h311 : ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 3 ∧
      (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 11))
    (h113 : ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 11 ∧
      (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 3))
    (hLs : Ls G < 8)
    (hcell : ∀ (f' : {w : V // w ≠ z ∧ w ∉ S} → Fin 2), Function.Surjective f' →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f' u = f' v) →
      (¬ (∀ u : V, S = {u} → ∃ (a : V) (ha : a ≠ z ∧ a ∉ S), G.Adj a u ∧ G.Adj a z ∧
        5 ≤ (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S,
            f' ⟨w, h⟩ = f' ⟨a, ha⟩)).card ∧
        4 ≤ (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S,
            f' ⟨w, h⟩ ≠ f' ⟨a, ha⟩)).card)) →
      ∀ (a b : ℕ),
        (a = 4 ∧ b = 7) ∨ (a = 4 ∧ b = 8) ∨ (a = 5 ∧ b = 6) ∨ (a = 5 ∧ b = 7) ∨
        (a = 6 ∧ b = 6) ∨
        (a = 4 ∧ b = 9) ∨ (a = 5 ∧ b = 8) ∨ (a = 6 ∧ b = 7) ∨
        (a = 4 ∧ b = 10) ∨ (a = 5 ∧ b = 9) ∨ (a = 6 ∧ b = 8) ∨ (a = 7 ∧ b = 7) →
        (delZ_s4_cutFiber z S f' (0 : Fin 2)).card = a →
        (delZ_s4_cutFiber z S f' (1 : Fin 2)).card = b → IsTraceable G) :
    IsTraceable G := by
  classical
  have hf' : Function.Surjective (nc2_swapF z S f) := nc2_swapF_surj z S f hf
  have hno' : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 →
      nc2_swapF z S f u = nc2_swapF z S f v := nc2_swapF_hno G z S f hno
  have hnocn' : ¬ (∀ u : V, S = {u} → ∃ (a : V) (ha : a ≠ z ∧ a ∉ S),
      G.Adj a u ∧ G.Adj a z ∧
      5 ≤ (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S,
          nc2_swapF z S f ⟨w, h⟩ = nc2_swapF z S f ⟨a, ha⟩)).card ∧
      4 ≤ (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S,
          nc2_swapF z S f ⟨w, h⟩ ≠ nc2_swapF z S f ⟨a, ha⟩)).card) :=
    (nc2_hnocn_swap G z S f).mp hnocn
  have hsw0 : ∀ a : ℕ, (delZ_s4_cutFiber z S f (1 : Fin 2)).card = a →
      (delZ_s4_cutFiber z S (nc2_swapF z S f) (0 : Fin 2)).card = a := by
    intro a ha; rw [nc2_cutFiber_swap_zero]; exact ha
  have hsw1 : ∀ b : ℕ, (delZ_s4_cutFiber z S f (0 : Fin 2)).card = b →
      (delZ_s4_cutFiber z S (nc2_swapF z S f) (1 : Fin 2)).card = b := by
    intro b hb; rw [nc2_cutFiber_swap_one]; exact hb
  have hcell22 : ∀ (a b : ℕ),
      (a = 4 ∧ b = 7) ∨ (a = 7 ∧ b = 4) ∨ (a = 4 ∧ b = 8) ∨ (a = 8 ∧ b = 4) ∨
      (a = 5 ∧ b = 6) ∨ (a = 6 ∧ b = 5) ∨ (a = 5 ∧ b = 7) ∨ (a = 7 ∧ b = 5) ∨
      (a = 6 ∧ b = 6) ∨
      (a = 4 ∧ b = 9) ∨ (a = 9 ∧ b = 4) ∨ (a = 5 ∧ b = 8) ∨ (a = 8 ∧ b = 5) ∨
      (a = 6 ∧ b = 7) ∨ (a = 7 ∧ b = 6) ∨
      (a = 4 ∧ b = 10) ∨ (a = 10 ∧ b = 4) ∨ (a = 5 ∧ b = 9) ∨ (a = 9 ∧ b = 5) ∨
      (a = 6 ∧ b = 8) ∨ (a = 8 ∧ b = 6) ∨ (a = 7 ∧ b = 7) →
      (delZ_s4_cutFiber z S f (0 : Fin 2)).card = a →
      (delZ_s4_cutFiber z S f (1 : Fin 2)).card = b → IsTraceable G := by
    intro a b hab e0 e1
    rcases hab with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      | h | h | h
    · rcases h with ⟨rfl, rfl⟩
      exact hcell f hf hno hnocn 4 7 (by decide) e0 e1
    · rcases h with ⟨rfl, rfl⟩
      exact hcell (nc2_swapF z S f) hf' hno' hnocn' 4 7 (by decide) (hsw0 4 e1) (hsw1 7 e0)
    · rcases h with ⟨rfl, rfl⟩
      exact hcell f hf hno hnocn 4 8 (by decide) e0 e1
    · rcases h with ⟨rfl, rfl⟩
      exact hcell (nc2_swapF z S f) hf' hno' hnocn' 4 8 (by decide) (hsw0 4 e1) (hsw1 8 e0)
    · rcases h with ⟨rfl, rfl⟩
      exact hcell f hf hno hnocn 5 6 (by decide) e0 e1
    · rcases h with ⟨rfl, rfl⟩
      exact hcell (nc2_swapF z S f) hf' hno' hnocn' 5 6 (by decide) (hsw0 5 e1) (hsw1 6 e0)
    · rcases h with ⟨rfl, rfl⟩
      exact hcell f hf hno hnocn 5 7 (by decide) e0 e1
    · rcases h with ⟨rfl, rfl⟩
      exact hcell (nc2_swapF z S f) hf' hno' hnocn' 5 7 (by decide) (hsw0 5 e1) (hsw1 7 e0)
    · rcases h with ⟨rfl, rfl⟩
      exact hcell f hf hno hnocn 6 6 (by decide) e0 e1
    · rcases h with ⟨rfl, rfl⟩
      exact hcell f hf hno hnocn 4 9 (by decide) e0 e1
    · rcases h with ⟨rfl, rfl⟩
      exact hcell (nc2_swapF z S f) hf' hno' hnocn' 4 9 (by decide) (hsw0 4 e1) (hsw1 9 e0)
    · rcases h with ⟨rfl, rfl⟩
      exact hcell f hf hno hnocn 5 8 (by decide) e0 e1
    · rcases h with ⟨rfl, rfl⟩
      exact hcell (nc2_swapF z S f) hf' hno' hnocn' 5 8 (by decide) (hsw0 5 e1) (hsw1 8 e0)
    · rcases h with ⟨rfl, rfl⟩
      exact hcell f hf hno hnocn 6 7 (by decide) e0 e1
    · rcases h with ⟨rfl, rfl⟩
      exact hcell (nc2_swapF z S f) hf' hno' hnocn' 6 7 (by decide) (hsw0 6 e1) (hsw1 7 e0)
    · rcases h with ⟨rfl, rfl⟩
      exact hcell f hf hno hnocn 4 10 (by decide) e0 e1
    · rcases h with ⟨rfl, rfl⟩
      exact hcell (nc2_swapF z S f) hf' hno' hnocn' 4 10 (by decide) (hsw0 4 e1) (hsw1 10 e0)
    · rcases h with ⟨rfl, rfl⟩
      exact hcell f hf hno hnocn 5 9 (by decide) e0 e1
    · rcases h with ⟨rfl, rfl⟩
      exact hcell (nc2_swapF z S f) hf' hno' hnocn' 5 9 (by decide) (hsw0 5 e1) (hsw1 9 e0)
    · rcases h with ⟨rfl, rfl⟩
      exact hcell f hf hno hnocn 6 8 (by decide) e0 e1
    · rcases h with ⟨rfl, rfl⟩
      exact hcell (nc2_swapF z S f) hf' hno' hnocn' 6 8 (by decide) (hsw0 6 e1) (hsw1 8 e0)
    · rcases h with ⟨rfl, rfl⟩
      exact hcell f hf hno hnocn 7 7 (by decide) e0 e1
  exact delZ_s4_k1_noCN_reduced G hConn z hrest hdz hn S hzS hS1 hnotuz f hf hno hnocn
    h36 h63 h45 h54 h46 h64 h37 h73 h38 h83 h39 h93 h310 h103 h311 h113 hLs hcell22

#print axioms WOWII190.nc2_hamPath_start
#print axioms WOWII190.nc2_hamPath_end
#print axioms WOWII190.nc2_hamCycle_of_ore_finset
#print axioms WOWII190.delZ_s4_k1_rich_splice_path
#print axioms WOWII190.nc2_swapF_surj
#print axioms WOWII190.nc2_hnocn_swap
#print axioms WOWII190.delZ_s4_k1_noCN2_reduced

end WOWII190
