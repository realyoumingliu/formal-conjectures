import WOWII190.R38_S4_K1_NotUZ15

/-!
# `R38_S4_K1_NotUZ16.lean` -- far `deg a = 3` case of `K10CDS`: witness reduction + cases

Session 10.  Continues `R38_S4_K1_NotUZ15.lean`.

Setup of the far `deg a = 3` case: `H` on `10` vertices, connected, `delta >= 3`;
`a` with `H.degree a = 3`; `N = N(a)` (`|N| = 3`); `Z = V \ N[a]` (`|Z| = 6`); `z in Z`
far from `a` (`N(z) subset Z \ {z}`).

**Witness form** (`Far3W`): there is a set `T` of `<= 4` vertices such that `{a} cup T` is
connected and dominating.  Then `S = {a} cup T` is a connected dominating set of size
`<= 5` through `a` (`far3_T_S`, `K10CDS_far_deg3_of_far3W`).

Two of the structural cases of `Far3W` are proved here:

* `far3W_big` -- some `u ~ a` has `>= 4` neighbours in `Z` (`|B_u| >= 4`);
* `far3W_r1`  -- only one vertex of `Z` has a neighbour in `N` (`|R| = 1`, `|D| = 5`).

The remaining obligation is `Far3W_rem` (`|B_u| <= 3` for all `u ~ a` and `|R| >= 2`);
`Far3W_of_rem` assembles `Far3W` from `far3W_big`, `far3W_r1` and `Far3W_rem`.

Contents (0 sorry, no custom axioms, no `native_decide`):

* `notuz16_walk_cross`, `notuz16_exists_cross` -- crossing-edge lemmas.
* `nset_mem`, `nset_card`, `zset_mem`, `zset_card` -- the `N` / `Z` bookkeeping.
* `far3_T_S` -- a witness `T` gives the connected dominating set `{a} cup T`.
* `Far3W` -- the combinatorial core; `K10CDS_far_deg3_of_far3W`,
  `K10CDS_proved_of_far3W`, `K10Kernel_proved_of_far3W`.
* `far3W_big`, `far3W_r1` -- the two proved structural cases.
* `Far3W_rem` -- the remaining obligation; `Far3W_of_rem`, `K10CDS_proved_of_rem`,
  `K10Kernel_proved_of_rem`.
-/

set_option linter.unusedVariables false

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

universe u

/-! ### Crossing-edge lemmas -/

private lemma notuz16_walk_cross {W : Type*} (H : SimpleGraph W) (S : Finset W) :
    ∀ {s z : W} (p : H.Walk s z), s ∈ S → z ∉ S → ∃ u ∈ S, ∃ v ∉ S, H.Adj u v := by
  intro s z p
  induction p with
  | nil => intro hs hz; exact absurd hs hz
  | @cons u v w hadj rest ih =>
      intro hu hw
      by_cases hv : v ∈ S
      · exact ih hv hw
      · exact ⟨u, hu, v, hv, hadj⟩

private lemma notuz16_exists_cross {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (hconn : H.Connected) (S : Finset W)
    (hS : S.Nonempty) (hz : ∃ z : W, z ∉ S) :
    ∃ u ∈ S, ∃ v ∉ S, H.Adj u v := by
  obtain ⟨s, hs⟩ := hS
  obtain ⟨z, hz'⟩ := hz
  obtain ⟨p⟩ := hconn.1 s z
  exact notuz16_walk_cross H S p hs hz'

/-! ### The sets `N = N(a)` and `Z = V \ N[a]` -/

private lemma nset_mem {W : Type*} [Fintype W] (H : SimpleGraph W) (a : W) (x : W) :
    x ∈ Finset.univ.filter (fun y : W => H.Adj a y) ↔ H.Adj a x := by
  simp

private lemma nset_card {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (a : W) (hdeg : H.degree a = 3) :
    (Finset.univ.filter (fun y : W => H.Adj a y)).card = 3 := by
  have h : (Finset.univ.filter (fun y : W => H.Adj a y)) = H.neighborFinset a := by
    ext y; simp [H.mem_neighborFinset]
  rw [h, H.card_neighborFinset_eq_degree, hdeg]

private lemma zset_mem {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (a : W) (x : W) :
    x ∈ Finset.univ \ insert a (Finset.univ.filter (fun y : W => H.Adj a y)) ↔
      x ≠ a ∧ ¬ H.Adj a x := by
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, nset_mem]
  tauto

private lemma zset_card {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hcard : Fintype.card W = 10)
    (a : W) (hdeg : H.degree a = 3) :
    (Finset.univ \ insert a (Finset.univ.filter (fun y : W => H.Adj a y))).card = 6 := by
  have haN : a ∉ Finset.univ.filter (fun y : W => H.Adj a y) := by
    simp [H.loopless.irrefl]
  have h2 : (insert a (Finset.univ.filter (fun y : W => H.Adj a y))).card = 4 := by
    rw [Finset.card_insert_of_notMem haN, nset_card H a hdeg]
  have hsub : insert a (Finset.univ.filter (fun y : W => H.Adj a y)) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hcs := Finset.card_sdiff_of_subset hsub
  rw [hcs, Finset.card_univ, hcard, h2]

/-! ### From a witness `T` to the connected dominating set `{a} cup T` -/

/-- If `T` has `<= 4` elements, every `x in T` reaches `a` inside `{a} cup T`, and every
vertex is `a`, adjacent to `a`, in `T`, or adjacent to `T`, then `S = {a} cup T` is a
connected dominating set of size `<= 5` through `a`. -/
lemma far3_T_S {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (a : W) (T : Finset W) (hT : T.card ≤ 4)
    (hC : ∀ x ∈ T, ReachIn H (insert a T) x a)
    (hD : ∀ x : W, x = a ∨ H.Adj a x ∨ x ∈ T ∨ ∃ t ∈ T, H.Adj x t) :
    ∃ S : Finset W, S.card ≤ 5 ∧ a ∈ S ∧
      (∀ x ∈ S, ReachIn H S x a) ∧ (∀ x : W, x ∈ S ∨ ∃ d ∈ S, H.Adj x d) := by
  refine ⟨insert a T, ?_, Finset.mem_insert_self a T, ?_, ?_⟩
  · have := Finset.card_insert_le a T
    omega
  · intro x hx
    rcases Finset.mem_insert.mp hx with h | hxT
    · rw [h]; exact reachIn_refl (Finset.mem_insert_self a T)
    · exact hC x hxT
  · intro x
    rcases hD x with h | h | h | ⟨t, ht, hxt⟩
    · exact Or.inl (by rw [h]; exact Finset.mem_insert_self a T)
    · exact Or.inr ⟨a, Finset.mem_insert_self a T, h.symm⟩
    · exact Or.inl (Finset.mem_insert_of_mem h)
    · exact Or.inr ⟨t, Finset.mem_insert_of_mem ht, hxt⟩

/-! ### Reachability helpers -/

private lemma rIn_to_a' {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (a : W) (T : Finset W) {x : W} (hx : x ∈ T) (hxa : H.Adj x a) :
    ReachIn H (insert a T) x a :=
  rIn_step H (insert a T) (Finset.mem_insert_of_mem hx) (Finset.mem_insert_self a T) hxa

private lemma rIn_in' {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (a : W) (T : Finset W) {x y : W} (hx : x ∈ T) (hy : y ∈ T)
    (hxy : H.Adj x y) : ReachIn H (insert a T) x y :=
  reachIn_mono (Finset.subset_insert a T) (rIn_step H T hx hy hxy)

/-! ### The combinatorial core `Far3W` and its remaining obligation -/

/-- **Witness form of the far `deg a = 3` case of `K10CDS`.** -/
def Far3W.{w} : Prop :=
  ∀ {W : Type w} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 10) (hconn : H.Connected)
    (hmin : ∀ x, 3 ≤ H.degree x) (a z : W),
    z ≠ a → ¬ H.Adj a z → (∀ y : W, H.Adj a y → ¬ H.Adj z y) → H.degree a = 3 →
    ∃ T : Finset W, T.card ≤ 4 ∧
      (∀ x ∈ T, ReachIn H (insert a T) x a) ∧
      (∀ x : W, x = a ∨ H.Adj a x ∨ x ∈ T ∨ ∃ t ∈ T, H.Adj x t)

/-- `Far3W` implies the far `deg a = 3` case of `K10CDS`. -/
theorem K10CDS_far_deg3_of_far3W.{w} (hw : Far3W.{w}) : K10CDS_far_deg3.{w} := by
  intro W _ _ H _ hcard hconn hmin a z hza hnadj hnc hdeg
  obtain ⟨T, hT, hC, hD⟩ := hw H hcard hconn hmin a z hza hnadj hnc hdeg
  exact far3_T_S H a T hT hC hD

/-- `K10CDS` follows from `Far3W`. -/
theorem K10CDS_proved_of_far3W.{w} (hw : Far3W.{w}) : K10CDS.{w} :=
  K10CDS_proved_of_deg3 (K10CDS_far_deg3_of_far3W hw)

/-- **`K10Kernel` follows from `Far3W`.** -/
theorem K10Kernel_proved_of_far3W.{w} (hw : Far3W.{w}) : K10Kernel.{w} :=
  K10Kernel_of_CDS (K10CDS_proved_of_far3W hw)

/-- **The remaining obligation** for `Far3W`: the case `|B_u| <= 3` for every `u ~ a` and
`|R| >= 2` (at least two vertices of `Z` have a neighbour in `N`). -/
def Far3W_rem.{w} : Prop :=
  ∀ {W : Type w} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 10) (hconn : H.Connected)
    (hmin : ∀ x, 3 ≤ H.degree x) (a z : W),
    z ≠ a → ¬ H.Adj a z → (∀ y : W, H.Adj a y → ¬ H.Adj z y) → H.degree a = 3 →
    (∀ u : W, H.Adj a u →
      (Finset.univ.filter (fun w : W => H.Adj u w ∧ w ≠ a ∧ ¬ H.Adj a w)).card ≤ 3) →
    2 ≤ (Finset.univ.filter (fun w : W =>
      w ≠ a ∧ ¬ H.Adj a w ∧ ∃ u : W, H.Adj a u ∧ H.Adj u w)).card →
    ∃ T : Finset W, T.card ≤ 4 ∧
      (∀ x ∈ T, ReachIn H (insert a T) x a) ∧
      (∀ x : W, x = a ∨ H.Adj a x ∨ x ∈ T ∨ ∃ t ∈ T, H.Adj x t)

/-! ### Case `|B_u| >= 4`: `far3W_big` -/

/-- If some `u ~ a` has at least `4` neighbours in `Z`, the witness `T` (`|T| <= 4`) exists. -/
private lemma far3W_big {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 10) (hconn : H.Connected)
    (hmin : ∀ x, 3 ≤ H.degree x) (a z : W)
    (hza : z ≠ a) (hnadj : ¬ H.Adj a z) (hnc : ∀ y : W, H.Adj a y → ¬ H.Adj z y)
    (hdeg : H.degree a = 3)
    (hbig : ∃ u : W, H.Adj a u ∧ 4 ≤
      (Finset.univ.filter (fun w : W => H.Adj u w ∧ w ≠ a ∧ ¬ H.Adj a w)).card) :
    ∃ T : Finset W, T.card ≤ 4 ∧
      (∀ x ∈ T, ReachIn H (insert a T) x a) ∧
      (∀ x : W, x = a ∨ H.Adj a x ∨ x ∈ T ∨ ∃ t ∈ T, H.Adj x t) := by
  classical
  let N : Finset W := Finset.univ.filter (fun y : W => H.Adj a y)
  let Z : Finset W := Finset.univ \ insert a N
  let B : W → Finset W := fun u => Z.filter (fun w => H.Adj u w)
  have hNmem : ∀ x : W, x ∈ N ↔ H.Adj a x := by intro x; simpa [N] using nset_mem H a x
  have hZmem : ∀ x : W, x ∈ Z ↔ x ≠ a ∧ ¬ H.Adj a x := by
    intro x; have h := zset_mem H a x; simpa [Z, N] using h
  have hNcard : N.card = 3 := by have h := nset_card H a hdeg; simpa [N] using h
  have hZcard : Z.card = 6 := by have h := zset_card H hcard a hdeg; simpa [Z, N] using h
  obtain ⟨u, hau, hbcard⟩ := hbig
  have hBeq : B u = Finset.univ.filter (fun w : W => H.Adj u w ∧ w ≠ a ∧ ¬ H.Adj a w) := by
    ext w
    simp only [B, Z, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_insert, hNmem]
    tauto
  have hBcard : 4 ≤ (B u).card := by rw [hBeq]; exact hbcard
  let C : Finset W := Z \ B u
  have hCmem : ∀ x : W, x ∈ C ↔ x ∈ Z ∧ ¬ H.Adj u x := by
    intro x
    simp only [C, B, Finset.mem_sdiff, Finset.mem_filter]
    tauto
  have hCcard : C.card ≤ 2 := by
    have hsub : B u ⊆ Z := Finset.filter_subset _ _
    have hcs := Finset.card_sdiff_of_subset hsub
    have hc : C.card = Z.card - (B u).card := hcs
    omega
  have hBC : ∀ x : W, x ∈ Z → x ∈ B u ∨ x ∈ C := by
    intro x hx
    by_cases h : x ∈ B u
    · exact Or.inl h
    · exact Or.inr ((hCmem x).mpr ⟨hx, fun hux => h (Finset.mem_filter.mpr ⟨hx, hux⟩)⟩)
  have hBadj : ∀ x : W, x ∈ B u → H.Adj u x := fun x hx => (Finset.mem_filter.mp hx).2
  -- domination from a set `T` containing `u`
  have dom : ∀ T : Finset W, u ∈ T →
      (∀ x : W, x ∈ C → x ∈ T ∨ ∃ t ∈ T, H.Adj x t) →
      ∀ x : W, x = a ∨ H.Adj a x ∨ x ∈ T ∨ ∃ t ∈ T, H.Adj x t := by
    intro T huT hCT x
    by_cases h1 : x = a
    · exact Or.inl h1
    · by_cases h2 : H.Adj a x
      · exact Or.inr (Or.inl h2)
      · have hxZ : x ∈ Z := (hZmem x).mpr ⟨h1, h2⟩
        rcases hBC x hxZ with hxB | hxC
        · exact Or.inr (Or.inr (Or.inr ⟨u, huT, (hBadj x hxB).symm⟩))
        · rcases hCT x hxC with hxT | ⟨t, ht, hxt⟩
          · exact Or.inr (Or.inr (Or.inl hxT))
          · exact Or.inr (Or.inr (Or.inr ⟨t, ht, hxt⟩))
  have hCcases : C.card = 0 ∨ C.card = 1 ∨ C.card = 2 := by omega
  rcases hCcases with h0 | h1c | h2c
  · have hC0 : C = ∅ := Finset.card_eq_zero.mp h0
    -- `C = ∅`: `T = {u}`
    have hsub : Z ⊆ B u := by
      intro x hx
      rcases hBC x hx with h | h
      · exact h
      · rw [hC0] at h; exact absurd h (Finset.notMem_empty x)
    refine ⟨{u}, by simp, ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_singleton] at hx
      subst hx
      exact rIn_to_a' H a _ (by simp) hau.symm
    · exact dom {u} (by simp) (fun x hx => absurd hx (by rw [hC0]; simp))
  · obtain ⟨p, hC1⟩ := Finset.card_eq_one.mp h1c
    -- `C = {p}`: `p` has a `B u`-neighbour
    have hpC : p ∈ C := by rw [hC1]; simp
    have hpZ : p ∈ Z := ((hCmem p).mp hpC).1
    have hpn : ¬ H.Adj u p := ((hCmem p).mp hpC).2
    have hpex : ∃ b : W, b ∈ B u ∧ H.Adj p b := by
      by_contra hcon
      push Not at hcon
      have hsub : H.neighborFinset p ⊆ N.erase u := by
        intro y hy
        have hpy : H.Adj p y := (H.mem_neighborFinset p y).mp hy
        have hya : y ≠ a := by
          intro h; exact ((hZmem p).mp hpZ).2 (h ▸ hpy.symm)
        by_cases hyZ : y ∈ Z
        · by_cases hyB : y ∈ B u
          · exact absurd hpy (hcon y hyB)
          · have hyC : y ∈ C :=
              (hCmem y).mpr ⟨hyZ, fun h => hyB (Finset.mem_filter.mpr ⟨hyZ, h⟩)⟩
            rw [hC1] at hyC
            rw [Finset.mem_singleton] at hyC
            rw [hyC] at hpy
            exact absurd hpy (H.loopless.irrefl p)
        · have hya' : y = a ∨ H.Adj a y := by
            by_contra h'; push Not at h'
            exact hyZ ((hZmem y).mpr ⟨hya, h'.2⟩)
          rcases hya' with h | h
          · exact absurd h hya
          · have hyN : y ∈ N := (hNmem y).mpr h
            have ynu : y ≠ u := by intro hyu; exact hpn (hyu ▸ hpy).symm
            exact Finset.mem_erase.mpr ⟨ynu, hyN⟩
      have hcardle : (H.neighborFinset p).card ≤ (N.erase u).card := Finset.card_le_card hsub
      have huN : u ∈ N := (hNmem u).mpr hau
      have hNer : (N.erase u).card = 2 := by
        rw [Finset.card_erase_of_mem huN, hNcard]
      rw [H.card_neighborFinset_eq_degree] at hcardle
      have := hmin p
      omega
    obtain ⟨b, hbB, hpb⟩ := hpex
    have hbu : H.Adj b u := (hBadj b hbB).symm
    have hdom := dom {u, b, p} (by simp) (fun x hx => by
      rw [hC1] at hx
      rw [Finset.mem_singleton] at hx
      rw [hx]; exact Or.inl (by simp))
    refine ⟨{u, b, p}, ?_, ?_, hdom⟩
    · have h1 : ({u, b, p} : Finset W).card ≤ ({b, p} : Finset W).card + 1 :=
        Finset.card_insert_le u _
      have h2 : ({b, p} : Finset W).card ≤ ({p} : Finset W).card + 1 :=
        Finset.card_insert_le b _
      have h3 : ({p} : Finset W).card = 1 := Finset.card_singleton p
      omega
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h | h | h
      · rw [h]
        exact rIn_to_a' H a {u, b, p} (by simp) hau.symm
      · rw [h]
        have h1 : ReachIn H (insert a {u, b, p}) b u := rIn_in' H a {u, b, p} (by simp) (by simp) hbu
        have h2 : ReachIn H (insert a {u, b, p}) u a :=
          rIn_to_a' H a {u, b, p} (by simp) hau.symm
        exact rIn_trans H _ h1 h2
      · rw [h]
        have h1 : ReachIn H (insert a {u, b, p}) p b := rIn_in' H a {u, b, p} (by simp) (by simp) hpb
        have h2 : ReachIn H (insert a {u, b, p}) b u := rIn_in' H a {u, b, p} (by simp) (by simp) hbu
        have h3 : ReachIn H (insert a {u, b, p}) u a :=
          rIn_to_a' H a {u, b, p} (by simp) hau.symm
        exact rIn_trans H _ h1 (rIn_trans H _ h2 h3)
  · obtain ⟨p, q, hpq, hC2⟩ := Finset.card_eq_two.mp h2c
    -- `C = {p, q}`, `p ≠ q`
    have hpC : p ∈ C := by rw [hC2]; simp
    have hqC : q ∈ C := by rw [hC2]; simp
    have hpZ : p ∈ Z := ((hCmem p).mp hpC).1
    have hqZ : q ∈ Z := ((hCmem q).mp hqC).1
    have hpn : ¬ H.Adj u p := ((hCmem p).mp hpC).2
    have hqn : ¬ H.Adj u q := ((hCmem q).mp hqC).2
    have hCcard2 : C.card = 2 := by
      rw [hC2]; exact Finset.card_pair hpq
    have huN : u ∈ N := (hNmem u).mpr hau
    have hNer : (N.erase u).card = 2 := by
      rw [Finset.card_erase_of_mem huN, hNcard]
    -- a `C`-vertex with no `B u`-neighbour has neighbourhood `(C.erase x) ∪ (N.erase u)`
    have noB_gen : ∀ x : W, x ∈ C → (∀ b : W, b ∈ B u → ¬ H.Adj x b) →
        H.neighborFinset x = (C.erase x) ∪ (N.erase u) := by
      intro x hxC hxnoB
      have hxZ : x ∈ Z := ((hCmem x).mp hxC).1
      have hxn : ¬ H.Adj u x := ((hCmem x).mp hxC).2
      have hsub : H.neighborFinset x ⊆ (C.erase x) ∪ (N.erase u) := by
        intro y hy
        have hxy : H.Adj x y := (H.mem_neighborFinset x y).mp hy
        have hya : y ≠ a := by
          intro h; exact ((hZmem x).mp hxZ).2 (h ▸ hxy.symm)
        have hyx : y ≠ x := by
          intro h; rw [h] at hxy; exact H.loopless.irrefl x hxy
        by_cases hyZ : y ∈ Z
        · by_cases hyB : y ∈ B u
          · exact absurd hxy (hxnoB y hyB)
          · have hyC : y ∈ C :=
              (hCmem y).mpr ⟨hyZ, fun h => hyB (Finset.mem_filter.mpr ⟨hyZ, h⟩)⟩
            exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hyx, hyC⟩)
        · have hya' : y = a ∨ H.Adj a y := by
            by_contra h'; push Not at h'
            exact hyZ ((hZmem y).mpr ⟨hya, h'.2⟩)
          rcases hya' with h | h
          · exact absurd h hya
          · have hyN : y ∈ N := (hNmem y).mpr h
            have ynu : y ≠ u := by intro hyu; exact hxn (hyu ▸ hxy).symm
            exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨ynu, hyN⟩)
      have hCer : (C.erase x).card = 1 := by
        rw [Finset.card_erase_of_mem hxC, hCcard2]
      have hdisj : Disjoint (C.erase x) (N.erase u) := by
        rw [Finset.disjoint_left]
        intro y hyC hyN
        have hyZ : y ∈ Z := ((hCmem y).mp (Finset.mem_of_mem_erase hyC)).1
        exact ((hZmem y).mp hyZ).2 ((hNmem y).mp (Finset.mem_erase.mp hyN).2)
      have htc : ((C.erase x) ∪ (N.erase u)).card = 3 := by
        rw [Finset.card_union_of_disjoint hdisj, hCer, hNer]
      have hcardle : (H.neighborFinset x).card ≤ 3 := by
        rw [← htc]; exact Finset.card_le_card hsub
      have hdegx : (H.neighborFinset x).card = H.degree x := H.card_neighborFinset_eq_degree x
      have hminx := hmin x
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
    by_cases hpB : ∃ b : W, b ∈ B u ∧ H.Adj p b
    · by_cases hqB : ∃ b : W, b ∈ B u ∧ H.Adj q b
      · obtain ⟨b1, hb1, hpb1⟩ := hpB
        obtain ⟨b2, hb2, hqb2⟩ := hqB
        have hb1u : H.Adj b1 u := (hBadj b1 hb1).symm
        have hb2u : H.Adj b2 u := (hBadj b2 hb2).symm
        by_cases heq12 : b1 = b2
        · subst heq12
          have hdom := dom {u, b1, p, q} (by simp) (fun x hx => by
            rw [hC2] at hx
            rcases Finset.mem_insert.mp hx with h | h
            · exact Or.inl (by rw [h]; simp)
            · rw [Finset.mem_singleton] at h
              exact Or.inl (by rw [h]; simp))
          refine ⟨{u, b1, p, q}, ?_, ?_, hdom⟩
          · have h1 : ({u, b1, p, q} : Finset W).card ≤ ({b1, p, q} : Finset W).card + 1 :=
              Finset.card_insert_le u _
            have h2 : ({b1, p, q} : Finset W).card ≤ ({p, q} : Finset W).card + 1 :=
              Finset.card_insert_le b1 _
            have h3 : ({p, q} : Finset W).card ≤ ({q} : Finset W).card + 1 :=
              Finset.card_insert_le p _
            have h4 : ({q} : Finset W).card = 1 := Finset.card_singleton q
            omega
          · intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with h | h | h | h
            · rw [h]
              exact rIn_to_a' H a {u, b1, p, q} (by simp) hau.symm
            · rw [h]
              have h1 : ReachIn H (insert a {u, b1, p, q}) b1 u :=
                rIn_in' H a {u, b1, p, q} (by simp) (by simp) hb1u
              have h2 : ReachIn H (insert a {u, b1, p, q}) u a :=
                rIn_to_a' H a {u, b1, p, q} (by simp) hau.symm
              exact rIn_trans H _ h1 h2
            · rw [h]
              have h1 : ReachIn H (insert a {u, b1, p, q}) p b1 :=
                rIn_in' H a {u, b1, p, q} (by simp) (by simp) hpb1
              have h2 : ReachIn H (insert a {u, b1, p, q}) b1 u :=
                rIn_in' H a {u, b1, p, q} (by simp) (by simp) hb1u
              have h3 : ReachIn H (insert a {u, b1, p, q}) u a :=
                rIn_to_a' H a {u, b1, p, q} (by simp) hau.symm
              exact rIn_trans H _ h1 (rIn_trans H _ h2 h3)
            · rw [h]
              have h1 : ReachIn H (insert a {u, b1, p, q}) q b1 :=
                rIn_in' H a {u, b1, p, q} (by simp) (by simp) hqb2
              have h2 : ReachIn H (insert a {u, b1, p, q}) b1 u :=
                rIn_in' H a {u, b1, p, q} (by simp) (by simp) hb1u
              have h3 : ReachIn H (insert a {u, b1, p, q}) u a :=
                rIn_to_a' H a {u, b1, p, q} (by simp) hau.symm
              exact rIn_trans H _ h1 (rIn_trans H _ h2 h3)
        · by_cases hpq' : H.Adj p q
          · have hdom := dom {u, b1, p, q} (by simp) (fun x hx => by
              rw [hC2] at hx
              rcases Finset.mem_insert.mp hx with h | h
              · exact Or.inl (by rw [h]; simp)
              · rw [Finset.mem_singleton] at h
                exact Or.inl (by rw [h]; simp))
            refine ⟨{u, b1, p, q}, ?_, ?_, hdom⟩
            · have h1 : ({u, b1, p, q} : Finset W).card ≤ ({b1, p, q} : Finset W).card + 1 :=
                Finset.card_insert_le u _
              have h2 : ({b1, p, q} : Finset W).card ≤ ({p, q} : Finset W).card + 1 :=
                Finset.card_insert_le b1 _
              have h3 : ({p, q} : Finset W).card ≤ ({q} : Finset W).card + 1 :=
                Finset.card_insert_le p _
              have h4 : ({q} : Finset W).card = 1 := Finset.card_singleton q
              omega
            · intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with h | h | h | h
              · rw [h]
                exact rIn_to_a' H a {u, b1, p, q} (by simp) hau.symm
              · rw [h]
                have h1 : ReachIn H (insert a {u, b1, p, q}) b1 u :=
                  rIn_in' H a {u, b1, p, q} (by simp) (by simp) hb1u
                have h2 : ReachIn H (insert a {u, b1, p, q}) u a :=
                  rIn_to_a' H a {u, b1, p, q} (by simp) hau.symm
                exact rIn_trans H _ h1 h2
              · rw [h]
                have h1 : ReachIn H (insert a {u, b1, p, q}) p b1 :=
                  rIn_in' H a {u, b1, p, q} (by simp) (by simp) hpb1
                have h2 : ReachIn H (insert a {u, b1, p, q}) b1 u :=
                  rIn_in' H a {u, b1, p, q} (by simp) (by simp) hb1u
                have h3 : ReachIn H (insert a {u, b1, p, q}) u a :=
                  rIn_to_a' H a {u, b1, p, q} (by simp) hau.symm
                exact rIn_trans H _ h1 (rIn_trans H _ h2 h3)
              · rw [h]
                have h1 : ReachIn H (insert a {u, b1, p, q}) q p :=
                  rIn_in' H a {u, b1, p, q} (by simp) (by simp) hpq'.symm
                have h2 : ReachIn H (insert a {u, b1, p, q}) p b1 :=
                  rIn_in' H a {u, b1, p, q} (by simp) (by simp) hpb1
                have h3 : ReachIn H (insert a {u, b1, p, q}) b1 u :=
                  rIn_in' H a {u, b1, p, q} (by simp) (by simp) hb1u
                have h4 : ReachIn H (insert a {u, b1, p, q}) u a :=
                  rIn_to_a' H a {u, b1, p, q} (by simp) hau.symm
                exact rIn_trans H _ h1 (rIn_trans H _ h2 (rIn_trans H _ h3 h4))
          · -- `T = {u, b1, b2, q}`
            have hdom := dom {u, b1, b2, q} (by simp) (fun x hx => by
              rw [hC2] at hx
              rcases Finset.mem_insert.mp hx with h | h
              · rw [h]; exact Or.inr ⟨b1, by simp, hpb1⟩
              · rw [Finset.mem_singleton] at h
                exact Or.inl (by rw [h]; simp))
            refine ⟨{u, b1, b2, q}, ?_, ?_, hdom⟩
            · have h1 : ({u, b1, b2, q} : Finset W).card ≤ ({b1, b2, q} : Finset W).card + 1 :=
                Finset.card_insert_le u _
              have h2 : ({b1, b2, q} : Finset W).card ≤ ({b2, q} : Finset W).card + 1 :=
                Finset.card_insert_le b1 _
              have h3 : ({b2, q} : Finset W).card ≤ ({q} : Finset W).card + 1 :=
                Finset.card_insert_le b2 _
              have h4 : ({q} : Finset W).card = 1 := Finset.card_singleton q
              omega
            · intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with h | h | h | h
              · rw [h]
                exact rIn_to_a' H a {u, b1, b2, q} (by simp) hau.symm
              · rw [h]
                have h1 : ReachIn H (insert a {u, b1, b2, q}) b1 u :=
                  rIn_in' H a {u, b1, b2, q} (by simp) (by simp) hb1u
                have h2 : ReachIn H (insert a {u, b1, b2, q}) u a :=
                  rIn_to_a' H a {u, b1, b2, q} (by simp) hau.symm
                exact rIn_trans H _ h1 h2
              · rw [h]
                have h1 : ReachIn H (insert a {u, b1, b2, q}) b2 u :=
                  rIn_in' H a {u, b1, b2, q} (by simp) (by simp) hb2u
                have h2 : ReachIn H (insert a {u, b1, b2, q}) u a :=
                  rIn_to_a' H a {u, b1, b2, q} (by simp) hau.symm
                exact rIn_trans H _ h1 h2
              · rw [h]
                have h1 : ReachIn H (insert a {u, b1, b2, q}) q b2 :=
                  rIn_in' H a {u, b1, b2, q} (by simp) (by simp) hqb2
                have h2 : ReachIn H (insert a {u, b1, b2, q}) b2 u :=
                  rIn_in' H a {u, b1, b2, q} (by simp) (by simp) hb2u
                have h3 : ReachIn H (insert a {u, b1, b2, q}) u a :=
                  rIn_to_a' H a {u, b1, b2, q} (by simp) hau.symm
                exact rIn_trans H _ h1 (rIn_trans H _ h2 h3)
      · -- `q` has no `B u`-neighbour
        push Not at hqB
        have hqeq := noB_gen q hqC hqB
        have hpq' : H.Adj p q := by
          have hmem : p ∈ H.neighborFinset q := by
            rw [hqeq]
            exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hpq, hpC⟩)
          exact ((H.mem_neighborFinset q p).mp hmem).symm
        have hNerq : (N.erase u).Nonempty := by rw [← Finset.card_pos, hNer]; omega
        obtain ⟨u2, hu2⟩ := hNerq
        have hu2N : u2 ∈ N := (Finset.mem_erase.mp hu2).2
        have hau2 : H.Adj a u2 := (hNmem u2).mp hu2N
        have hqu2 : H.Adj q u2 := by
          have hmem : u2 ∈ H.neighborFinset q := by
            rw [hqeq]; exact Finset.mem_union_right _ hu2
          exact (H.mem_neighborFinset q u2).mp hmem
        have hdom := dom {u, u2, p, q} (by simp) (fun x hx => by
          rw [hC2] at hx
          rcases Finset.mem_insert.mp hx with h | h
          · exact Or.inl (by rw [h]; simp)
          · rw [Finset.mem_singleton] at h
            exact Or.inl (by rw [h]; simp))
        refine ⟨{u, u2, p, q}, ?_, ?_, hdom⟩
        · have h1 : ({u, u2, p, q} : Finset W).card ≤ ({u2, p, q} : Finset W).card + 1 :=
            Finset.card_insert_le u _
          have h2 : ({u2, p, q} : Finset W).card ≤ ({p, q} : Finset W).card + 1 :=
            Finset.card_insert_le u2 _
          have h3 : ({p, q} : Finset W).card ≤ ({q} : Finset W).card + 1 :=
            Finset.card_insert_le p _
          have h4 : ({q} : Finset W).card = 1 := Finset.card_singleton q
          omega
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with h | h | h | h
          · rw [h]
            exact rIn_to_a' H a {u, u2, p, q} (by simp) hau.symm
          · rw [h]
            exact rIn_to_a' H a {u, u2, p, q} (by simp) hau2.symm
          · rw [h]
            have h1 : ReachIn H (insert a {u, u2, p, q}) p q :=
              rIn_in' H a {u, u2, p, q} (by simp) (by simp) hpq'
            have h2 : ReachIn H (insert a {u, u2, p, q}) q u2 :=
              rIn_in' H a {u, u2, p, q} (by simp) (by simp) hqu2
            have h3 : ReachIn H (insert a {u, u2, p, q}) u2 a :=
              rIn_to_a' H a {u, u2, p, q} (by simp) hau2.symm
            exact rIn_trans H _ h1 (rIn_trans H _ h2 h3)
          · rw [h]
            have h1 : ReachIn H (insert a {u, u2, p, q}) q u2 :=
              rIn_in' H a {u, u2, p, q} (by simp) (by simp) hqu2
            have h2 : ReachIn H (insert a {u, u2, p, q}) u2 a :=
              rIn_to_a' H a {u, u2, p, q} (by simp) hau2.symm
            exact rIn_trans H _ h1 h2
    · -- `p` has no `B u`-neighbour
      push Not at hpB
      have hpeq := noB_gen p hpC hpB
      have hpq' : H.Adj p q := by
        have hmem : q ∈ H.neighborFinset p := by
          rw [hpeq]
          exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hpq.symm, hqC⟩)
        exact (H.mem_neighborFinset p q).mp hmem
      have hNerp : (N.erase u).Nonempty := by rw [← Finset.card_pos, hNer]; omega
      obtain ⟨u2, hu2⟩ := hNerp
      have hu2N : u2 ∈ N := (Finset.mem_erase.mp hu2).2
      have hau2 : H.Adj a u2 := (hNmem u2).mp hu2N
      have hpu2 : H.Adj p u2 := by
        have hmem : u2 ∈ H.neighborFinset p := by
          rw [hpeq]; exact Finset.mem_union_right _ hu2
        exact (H.mem_neighborFinset p u2).mp hmem
      have hdom := dom {u, u2, p, q} (by simp) (fun x hx => by
        rw [hC2] at hx
        rcases Finset.mem_insert.mp hx with h | h
        · exact Or.inl (by rw [h]; simp)
        · rw [Finset.mem_singleton] at h
          exact Or.inl (by rw [h]; simp))
      refine ⟨{u, u2, p, q}, ?_, ?_, hdom⟩
      · have h1 : ({u, u2, p, q} : Finset W).card ≤ ({u2, p, q} : Finset W).card + 1 :=
          Finset.card_insert_le u _
        have h2 : ({u2, p, q} : Finset W).card ≤ ({p, q} : Finset W).card + 1 :=
          Finset.card_insert_le u2 _
        have h3 : ({p, q} : Finset W).card ≤ ({q} : Finset W).card + 1 :=
          Finset.card_insert_le p _
        have h4 : ({q} : Finset W).card = 1 := Finset.card_singleton q
        omega
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with h | h | h | h
        · rw [h]
          exact rIn_to_a' H a {u, u2, p, q} (by simp) hau.symm
        · rw [h]
          exact rIn_to_a' H a {u, u2, p, q} (by simp) hau2.symm
        · rw [h]
          have h1 : ReachIn H (insert a {u, u2, p, q}) p u2 :=
            rIn_in' H a {u, u2, p, q} (by simp) (by simp) hpu2
          have h2 : ReachIn H (insert a {u, u2, p, q}) u2 a :=
            rIn_to_a' H a {u, u2, p, q} (by simp) hau2.symm
          exact rIn_trans H _ h1 h2
        · rw [h]
          have h1 : ReachIn H (insert a {u, u2, p, q}) q p :=
            rIn_in' H a {u, u2, p, q} (by simp) (by simp) hpq'.symm
          have h2 : ReachIn H (insert a {u, u2, p, q}) p u2 :=
            rIn_in' H a {u, u2, p, q} (by simp) (by simp) hpu2
          have h3 : ReachIn H (insert a {u, u2, p, q}) u2 a :=
            rIn_to_a' H a {u, u2, p, q} (by simp) hau2.symm
          exact rIn_trans H _ h1 (rIn_trans H _ h2 h3)

/-! ### Case `|R| = 1`: `far3W_r1` -/

/-- If only one vertex `ρ` of `Z` has a neighbour in `N` (so `|D| = 5`), the witness
`T = {u, ρ, d, d2}` (`|T| = 4`) exists. -/
private lemma far3W_r1 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 10) (hconn : H.Connected)
    (hmin : ∀ x, 3 ≤ H.degree x) (a z : W)
    (hza : z ≠ a) (hnadj : ¬ H.Adj a z) (hnc : ∀ y : W, H.Adj a y → ¬ H.Adj z y)
    (hdeg : H.degree a = 3)
    (hr1 : (Finset.univ.filter (fun w : W =>
      w ≠ a ∧ ¬ H.Adj a w ∧ ∃ u : W, H.Adj a u ∧ H.Adj u w)).card = 1) :
    ∃ T : Finset W, T.card ≤ 4 ∧
      (∀ x ∈ T, ReachIn H (insert a T) x a) ∧
      (∀ x : W, x = a ∨ H.Adj a x ∨ x ∈ T ∨ ∃ t ∈ T, H.Adj x t) := by
  classical
  let N : Finset W := Finset.univ.filter (fun y : W => H.Adj a y)
  let Z : Finset W := Finset.univ \ insert a N
  let Rf : Finset W := Finset.univ.filter (fun w : W =>
    w ≠ a ∧ ¬ H.Adj a w ∧ ∃ u : W, H.Adj a u ∧ H.Adj u w)
  let D : Finset W := Z.filter (fun w => ∀ u : W, H.Adj a u → ¬ H.Adj u w)
  have hNmem : ∀ x : W, x ∈ N ↔ H.Adj a x := by intro x; simpa [N] using nset_mem H a x
  have hZmem : ∀ x : W, x ∈ Z ↔ x ≠ a ∧ ¬ H.Adj a x := by
    intro x; have h := zset_mem H a x; simpa [Z, N] using h
  have hNcard : N.card = 3 := by have h := nset_card H a hdeg; simpa [N] using h
  have hZcard : Z.card = 6 := by have h := zset_card H hcard a hdeg; simpa [Z, N] using h
  obtain ⟨ρ, hρ⟩ := Finset.card_eq_one.mp hr1
  have hρeq : Rf = {ρ} := by simpa [Rf] using hρ
  have hρR : ρ ∈ Rf := by rw [hρeq]; simp
  have hρfacts : ρ ≠ a ∧ ¬ H.Adj a ρ ∧ ∃ u : W, H.Adj a u ∧ H.Adj u ρ := by
    simpa only [Rf, Finset.mem_filter, Finset.mem_univ, true_and] using hρR
  obtain ⟨hρa, hρna, u, hau, huρ⟩ := hρfacts
  have huN : u ∈ N := (hNmem u).mpr hau
  have hZsplit : ∀ x : W, x ∈ Z → x ∈ Rf ∨ x ∈ D := by
    intro x hxZ
    have hx := (hZmem x).mp hxZ
    by_cases h : ∃ u' : W, H.Adj a u' ∧ H.Adj u' x
    · exact Or.inl (by
        simp only [Rf, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hx.1, hx.2, h⟩)
    · have h2 : ∀ u' : W, H.Adj a u' → ¬ H.Adj u' x := by
        intro u' hu' hux; exact h ⟨u', hu', hux⟩
      exact Or.inr (Finset.mem_filter.mpr ⟨hxZ, h2⟩)
  have hdisj : Disjoint Rf D := by
    rw [Finset.disjoint_left]
    intro x hxR hxD
    simp only [Rf, Finset.mem_filter, Finset.mem_univ, true_and] at hxR
    obtain ⟨h1, h2, u', hu', hxu'⟩ := hxR
    exact (Finset.mem_filter.mp hxD).2 u' hu' hxu'
  have hZe : Z = Rf ∪ D := by
    ext x
    constructor
    · intro hx; exact Finset.mem_union.mpr (hZsplit x hx)
    · intro hx
      rcases Finset.mem_union.mp hx with h | h
      · simp only [Rf, Finset.mem_filter, Finset.mem_univ, true_and] at h
        exact (hZmem x).mpr ⟨h.1, h.2.1⟩
      · exact Finset.mem_of_mem_filter x h
  have hDcard : D.card = 5 := by
    have hu := Finset.card_union_of_disjoint hdisj
    rw [← hZe, hZcard, hρeq, Finset.card_singleton] at hu
    omega
  have hzD : z ∈ D := Finset.mem_filter.mpr ⟨(hZmem z).mpr ⟨hza, hnadj⟩,
    fun u' hu' hzu => hnc u' hu' hzu.symm⟩
  -- a vertex of `D` adjacent to `ρ`
  have hcross : ∃ d ∈ D, H.Adj ρ d := by
    let S0 : Finset W := Finset.univ \ D
    have haD : a ∉ D := by
      intro h
      have := (Finset.mem_filter.mp h).1
      exact ((hZmem a).mp this).1 rfl
    have hS0ne : S0.Nonempty := ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, haD⟩⟩
    have hznot : z ∉ S0 := by
      simp only [S0, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
      exact hzD
    obtain ⟨s, hsS0, v, hvS0, hsv⟩ := notuz16_exists_cross H hconn S0 hS0ne ⟨z, hznot⟩
    have hvD : v ∈ D := by
      by_contra h
      exact hvS0 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, h⟩)
    have hsnotD : s ∉ D := (Finset.mem_sdiff.mp hsS0).2
    have hvZ : v ∈ Z := (Finset.mem_filter.mp hvD).1
    have hsvZ : H.Adj v s := hsv.symm
    have hsa : s ≠ a := by
      intro h; rw [h] at hsvZ
      exact ((hZmem v).mp hvZ).2 hsvZ.symm
    have hsN : s ∉ N := by
      intro hsN'
      exact (Finset.mem_filter.mp hvD).2 s ((hNmem s).mp hsN') hsv
    have hsZ : s ∈ Z := (hZmem s).mpr ⟨hsa, fun has => hsN ((hNmem s).mpr has)⟩
    rcases hZsplit s hsZ with hsR | hsD
    · have hseq : s = ρ := by
        rw [hρeq] at hsR
        exact Finset.mem_singleton.mp hsR
      rw [hseq] at hsv
      exact ⟨v, hvD, hsv⟩
    · exact absurd hsD hsnotD
  obtain ⟨d, hdD, hρd⟩ := hcross
  have hdZ : d ∈ Z := (Finset.mem_filter.mp hdD).1
  have hddeep : ∀ u' : W, H.Adj a u' → ¬ H.Adj u' d := (Finset.mem_filter.mp hdD).2
  -- `d` has a `D`-neighbour
  have hdeq : ∃ d2 ∈ D, H.Adj d d2 := by
    by_contra hcon
    push Not at hcon
    have hsub : H.neighborFinset d ⊆ {ρ} := by
      intro y hy
      have hdy : H.Adj d y := (H.mem_neighborFinset d y).mp hy
      have hyZ : y ∈ Z := by
        refine (hZmem y).mpr ⟨?_, ?_⟩
        · intro hya; rw [hya] at hdy; exact ((hZmem d).mp hdZ).2 hdy.symm
        · intro hay; exact hddeep y hay hdy.symm
      rcases hZsplit y hyZ with hyR | hyD
      · have hye : y = ρ := by
          rw [hρeq] at hyR
          exact Finset.mem_singleton.mp hyR
        rw [hye]; simp
      · exact absurd hdy (hcon y hyD)
    have hcardle := Finset.card_le_card hsub
    rw [H.card_neighborFinset_eq_degree, Finset.card_singleton] at hcardle
    have := hmin d
    omega
  obtain ⟨d2, hd2D, hdd2⟩ := hdeq
  refine ⟨{u, ρ, d, d2}, ?_, ?_, ?_⟩
  · have h1 : ({u, ρ, d, d2} : Finset W).card ≤ ({ρ, d, d2} : Finset W).card + 1 :=
      Finset.card_insert_le u _
    have h2 : ({ρ, d, d2} : Finset W).card ≤ ({d, d2} : Finset W).card + 1 :=
      Finset.card_insert_le ρ _
    have h3 : ({d, d2} : Finset W).card ≤ ({d2} : Finset W).card + 1 :=
      Finset.card_insert_le d _
    have h4 : ({d2} : Finset W).card = 1 := Finset.card_singleton d2
    omega
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h | h | h
    · rw [h]
      exact rIn_to_a' H a {u, ρ, d, d2} (by simp) hau.symm
    · rw [h]
      have h1 : ReachIn H (insert a {u, ρ, d, d2}) ρ u :=
        rIn_in' H a {u, ρ, d, d2} (by simp) (by simp) huρ.symm
      have h2 : ReachIn H (insert a {u, ρ, d, d2}) u a :=
        rIn_to_a' H a {u, ρ, d, d2} (by simp) hau.symm
      exact rIn_trans H _ h1 h2
    · rw [h]
      have h1 : ReachIn H (insert a {u, ρ, d, d2}) d ρ :=
        rIn_in' H a {u, ρ, d, d2} (by simp) (by simp) hρd.symm
      have h2 : ReachIn H (insert a {u, ρ, d, d2}) ρ u :=
        rIn_in' H a {u, ρ, d, d2} (by simp) (by simp) huρ.symm
      have h3 : ReachIn H (insert a {u, ρ, d, d2}) u a :=
        rIn_to_a' H a {u, ρ, d, d2} (by simp) hau.symm
      exact rIn_trans H _ h1 (rIn_trans H _ h2 h3)
    · rw [h]
      have h1 : ReachIn H (insert a {u, ρ, d, d2}) d2 d :=
        rIn_in' H a {u, ρ, d, d2} (by simp) (by simp) hdd2.symm
      have h2 : ReachIn H (insert a {u, ρ, d, d2}) d ρ :=
        rIn_in' H a {u, ρ, d, d2} (by simp) (by simp) hρd.symm
      have h3 : ReachIn H (insert a {u, ρ, d, d2}) ρ u :=
        rIn_in' H a {u, ρ, d, d2} (by simp) (by simp) huρ.symm
      have h4 : ReachIn H (insert a {u, ρ, d, d2}) u a :=
        rIn_to_a' H a {u, ρ, d, d2} (by simp) hau.symm
      exact rIn_trans H _ h1 (rIn_trans H _ h2 (rIn_trans H _ h3 h4))
  · intro x
    by_cases h1 : x = a
    · exact Or.inl h1
    · by_cases h2 : H.Adj a x
      · exact Or.inr (Or.inl h2)
      · have hxZ : x ∈ Z := (hZmem x).mpr ⟨h1, h2⟩
        rcases hZsplit x hxZ with hxR | hxD
        · have hxe : x = ρ := by
            rw [hρeq] at hxR
            exact Finset.mem_singleton.mp hxR
          exact Or.inr (Or.inr (Or.inl (by rw [hxe]; simp)))
        · by_cases hxd : x = d
          · exact Or.inr (Or.inr (Or.inl (by rw [hxd]; simp)))
          · by_cases hxd2 : x = d2
            · exact Or.inr (Or.inr (Or.inl (by rw [hxd2]; simp)))
            · by_contra hcon
              have hconρ : ¬ H.Adj x ρ := fun h =>
                hcon (Or.inr (Or.inr (Or.inr ⟨ρ, by simp, h⟩)))
              have hcond : ¬ H.Adj x d := fun h =>
                hcon (Or.inr (Or.inr (Or.inr ⟨d, by simp, h⟩)))
              have hcond2 : ¬ H.Adj x d2 := fun h =>
                hcon (Or.inr (Or.inr (Or.inr ⟨d2, by simp, h⟩)))
              have hsub : H.neighborFinset x ⊆ ((D.erase x).erase d).erase d2 := by
                intro y hy
                have hxy : H.Adj x y := (H.mem_neighborFinset x y).mp hy
                have hxa : ¬ H.Adj a x := h2
                have hxdeep : ∀ u' : W, H.Adj a u' → ¬ H.Adj u' x :=
                  (Finset.mem_filter.mp hxD).2
                have hyZ : y ∈ Z := by
                  refine (hZmem y).mpr ⟨?_, ?_⟩
                  · intro hya; rw [hya] at hxy; exact hxa hxy.symm
                  · intro hay; exact hxdeep y hay hxy.symm
                rcases hZsplit y hyZ with hyR | hyD
                · have hye : y = ρ := by
                    rw [hρeq] at hyR
                    exact Finset.mem_singleton.mp hyR
                  exact absurd (hye ▸ hxy) hconρ
                · have hyx : y ≠ x := by
                    intro h; rw [h] at hxy; exact H.loopless.irrefl x hxy
                  refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hyD⟩⟩⟩
                  · intro hyd2; exact hcond2 (hyd2 ▸ hxy)
                  · intro hyd; exact hcond (hyd ▸ hxy)
                  · exact hyx
              have h1 : ((D.erase x).erase d).card = 3 := by
                rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨fun h => hxd h.symm, hdD⟩),
                  Finset.card_erase_of_mem hxD, hDcard]
              have hd2mem : d2 ∈ (D.erase x).erase d := by
                refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hd2D⟩⟩
                · intro h; exact (H.ne_of_adj hdd2) h.symm
                · intro h; exact hxd2 h.symm
              have h2 : (((D.erase x).erase d).erase d2).card = 2 := by
                rw [Finset.card_erase_of_mem hd2mem, h1]
              have hcardle : (H.neighborFinset x).card ≤ 2 := by
                rw [← h2]; exact Finset.card_le_card hsub
              rw [H.card_neighborFinset_eq_degree] at hcardle
              have := hmin x
              omega

/-! ### Assembly: `Far3W` from the two proved cases and the remaining obligation -/

/-- `Far3W` follows from the remaining case `Far3W_rem`. -/
theorem Far3W_of_rem.{w} (hrem : Far3W_rem.{w}) : Far3W.{w} := by
  intro W _ _ H _ hcard hconn hmin a z hza hnadj hnc hdeg
  classical
  let Rf : Finset W := Finset.univ.filter (fun w : W =>
    w ≠ a ∧ ¬ H.Adj a w ∧ ∃ u : W, H.Adj a u ∧ H.Adj u w)
  by_cases hbig : ∃ u : W, H.Adj a u ∧ 4 ≤
      (Finset.univ.filter (fun w : W => H.Adj u w ∧ w ≠ a ∧ ¬ H.Adj a w)).card
  · exact far3W_big H hcard hconn hmin a z hza hnadj hnc hdeg hbig
  · by_cases h1 : Rf.card = 1
    · exact far3W_r1 H hcard hconn hmin a z hza hnadj hnc hdeg h1
    · have hne : Rf.Nonempty := by
        let Nz : Finset W := Finset.univ.filter (fun y : W => H.Adj a y)
        let Zz : Finset W := Finset.univ \ insert a Nz
        have hZc : Zz.card = 6 := by
          have h := zset_card H hcard a hdeg
          simpa [Zz, Nz] using h
        have hZne : Zz.Nonempty := by rw [← Finset.card_pos, hZc]; omega
        obtain ⟨v, hvZ⟩ := hZne
        have hvnot : v ∉ insert a Nz := (Finset.mem_sdiff.mp hvZ).2
        have hSne : (insert a Nz).Nonempty := ⟨a, Finset.mem_insert_self a _⟩
        obtain ⟨s, hsS, w, hwS, hsw⟩ :=
          notuz16_exists_cross H hconn (insert a Nz) hSne ⟨v, hvnot⟩
        have hwZ : w ∈ Zz := by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwS⟩
        have hwfacts := (zset_mem H a w).mp (by simpa [Zz, Nz] using hwZ)
        have hsN : s ∈ Nz := by
          rcases Finset.mem_insert.mp hsS with h | h
          · rw [h] at hsw; exact absurd hsw hwfacts.2
          · exact h
        have hsadj : H.Adj a s := by simpa [Nz] using (nset_mem H a s).mp (by simpa [Nz] using hsN)
        exact ⟨w, by
          simp only [Rf, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hwfacts.1, hwfacts.2, s, hsadj, hsw⟩⟩
      have hpos := Finset.card_pos.mpr hne
      have h2 : 2 ≤ Rf.card := by omega
      refine hrem H hcard hconn hmin a z hza hnadj hnc hdeg ?_ h2
      intro u hu
      by_contra hcon
      have h4 : 4 ≤ (Finset.univ.filter (fun w : W => H.Adj u w ∧ w ≠ a ∧ ¬ H.Adj a w)).card := by
        omega
      exact hbig ⟨u, hu, h4⟩

#print axioms WOWII190.far3_T_S
#print axioms WOWII190.K10CDS_far_deg3_of_far3W
#print axioms WOWII190.K10Kernel_proved_of_far3W
#print axioms WOWII190.far3W_big
#print axioms WOWII190.far3W_r1

end WOWII190
