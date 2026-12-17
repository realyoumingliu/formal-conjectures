import WOWII190.R38_S4_K1_NotUZ13

/-!
# `R38_S4_K1_NotUZ14.lean` — reduction of `K10Kernel` to a clean `10`-vertex CDS theorem

Session 8.  `K10Kernel` (defined in `R38_S4_K1_NotUZ13.lean`) is *implied* by a much
stronger and structurally simpler statement, which no longer mentions `A`, `hnoend`, or
traceability at all:

> **`K10CDS`**: in a connected graph `H` on `10` vertices with `δ ≥ 3`, for **every**
> vertex `a` there is a connected set `S ∋ a` with `|S| ≤ 5` and `N[S] = V(H)`.

(`K10Kernel_of_CDS`, proved here: take `a ∈ A`; the `S` obtained is connected and contains
`a ∈ A`, so every component of `H[S]` meets `A`, and `A ∪ S ∪ N(S) = V`.)

Contents of this file (0 sorry, no custom axioms, no `native_decide`):

* `K10CDS.{w}` — the strong statement (definition).
* `K10Kernel_of_CDS.{w}` — `K10CDS → K10Kernel` (proved).
* `K10CDS_dom2` — the **distance-`2` case** of `K10CDS`: if every vertex of `H` is at
  distance `≤ 2` from `a`, the conclusion holds.  Proof: if `deg a ≤ 4` take
  `S = {a} ∪ N(a)` (`≤ 5` vertices, connected, dominating); if `deg a ≥ 5` then
  `|V ∖ N[a]| ≤ 4` and one neighbour-in-`N(a)` per vertex outside `N[a]` suffices.
* `K10CDS_of_far.{w}` — **reduction of `K10CDS` to its "far vertex" case**
  (`∃ z` with `z ≠ a`, `z ≁ a` and no common neighbour of `a` and `z`); combined with
  `K10CDS_dom2` this is a complete reduction.

The remaining obligation is exactly the "far vertex" case (distance `≥ 3` from `a`);
see the handoff (`_HANDOFF_39.md`, ADDENDUM G) for data and the suggested route.
-/

set_option linter.unusedVariables false

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

universe u

/-! ### The strong `10`-vertex CDS statement -/

/-- **Strong `10`-vertex CDS form**: in a connected `10`-vertex graph with `δ ≥ 3`, every
prescribed vertex `a` lies in a connected dominating set of size `≤ 5`. -/
def K10CDS.{w} : Prop :=
  ∀ {W : Type w} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 10) (hconn : H.Connected)
    (hmin : ∀ x, 3 ≤ H.degree x), ∀ a : W,
    ∃ S : Finset W, S.card ≤ 5 ∧ a ∈ S ∧
      (∀ x ∈ S, ReachIn H S x a) ∧
      (∀ x : W, x ∈ S ∨ ∃ d ∈ S, H.Adj x d)

/-- **`K10CDS` implies `K10Kernel`** (same argument order: the kernel hypotheses
`hcard hconn hmin A hAne hA3 hnoend`, apply `K10CDS` at any `a ∈ A`). -/
theorem K10Kernel_of_CDS.{w} (h : K10CDS.{w}) : K10Kernel.{w} := by
  intro W _ _ H _ hcard hconn hmin A hAne hA3 hnoend
  obtain ⟨a, haA⟩ := hAne
  obtain ⟨S, hS5, haS, hreach, hdom⟩ := h H hcard hconn hmin a
  refine ⟨S, hS5, ?_, ?_⟩
  · intro x hx
    exact ⟨a, Finset.mem_inter.mpr ⟨haS, haA⟩, hreach x hx⟩
  · intro x
    rcases hdom x with hx | ⟨d, hd, hadj⟩
    · exact Or.inl (Finset.mem_union.mpr (Or.inr hx))
    · exact Or.inr ⟨d, hd, hadj⟩

/-! ### The distance-`2` case -/

/-- **Distance-`2` case of `K10CDS`**: if every vertex is at distance `≤ 2` from `a`
(`x = a`, or `a ~ x`, or `a ~ y ~ x`), then `a` lies in a connected dominating set of
size `≤ 5`. -/
lemma K10CDS_dom2 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 10)
    (hmin : ∀ x, 3 ≤ H.degree x) (a : W)
    (hdom2 : ∀ x : W, x = a ∨ H.Adj a x ∨ ∃ y : W, H.Adj a y ∧ H.Adj x y) :
    ∃ S : Finset W, S.card ≤ 5 ∧ a ∈ S ∧
      (∀ x ∈ S, ReachIn H S x a) ∧
      (∀ x : W, x ∈ S ∨ ∃ d ∈ S, H.Adj x d) := by
  classical
  let N : Finset W := Finset.univ.filter (fun x => H.Adj a x)
  have hNmem : ∀ x : W, x ∈ N ↔ H.Adj a x := by
    intro x; simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
  have haN : a ∉ N := by
    rw [hNmem]
    exact H.loopless.irrefl a
  have hNdegree : N.card = H.degree a := by
    have hNeq : N = H.neighborFinset a := by
      ext x
      rw [hNmem x]
      exact (by rw [H.mem_neighborFinset] : x ∈ H.neighborFinset a ↔ H.Adj a x).symm
    rw [hNeq, H.card_neighborFinset_eq_degree]
  by_cases hN : N.card ≤ 4
  · -- `S = {a} ∪ N(a)`: `≤ 5` vertices, connected, dominating
    refine ⟨insert a N, ?_, Finset.mem_insert_self a N, ?_, ?_⟩
    · have hle := Finset.card_insert_le a N
      omega
    · intro x hx
      rcases Finset.mem_insert.mp hx with hxa | hxN
      · rw [hxa]
        exact rIn_refl H _ (Finset.mem_insert_self a N)
      · have hadj : H.Adj x a := ((hNmem x).mp hxN).symm
        exact rIn_step H _ hx (Finset.mem_insert_self a N) hadj
    · intro x
      rcases hdom2 x with hxa | hx | ⟨y, hay, hxy⟩
      · rw [hxa]
        exact Or.inl (Finset.mem_insert_self a N)
      · exact Or.inl (Finset.mem_insert_of_mem ((hNmem x).mpr hx))
      · exact Or.inr ⟨y, Finset.mem_insert_of_mem ((hNmem y).mpr hay), hxy⟩
  · -- `deg a ≥ 5`: `|V ∖ N[a]| ≤ 4`, pick one neighbour in `N(a)` per outside vertex
    push Not at hN
    let A' : Finset W := insert a N
    let Z : Finset W := Finset.univ \ A'
    have hA'card : A'.card = N.card + 1 := by
      rw [Finset.card_insert_of_notMem haN]
    have hZcard : Z.card ≤ 4 := by
      have hunion : A' ∪ Z = Finset.univ := by
        have := Finset.union_sdiff_of_subset (s := A') (t := Finset.univ)
          (Finset.subset_univ A')
        simpa [Z] using this
      have hdisj : Disjoint A' Z := by
        rw [Finset.disjoint_left]
        intro x hxA' hxZ
        exact (Finset.mem_sdiff.mp hxZ).2 hxA'
      have hcount : A'.card + Z.card = 10 := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, hcard]
      omega
    have hex : ∀ z : W, z ∈ Z → ∃ y : W, H.Adj a y ∧ H.Adj z y := by
      intro z hz
      have hzne : z ≠ a := by
        intro h
        exact (Finset.mem_sdiff.mp hz).2 (h ▸ Finset.mem_insert_self a N)
      have hznotadj : ¬ H.Adj a z := by
        intro h
        exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_insert_of_mem ((hNmem z).mpr h))
      rcases hdom2 z with h | h | h
      · exact absurd h hzne
      · exact absurd h hznotadj
      · exact h
    let f : W → W := fun z => if h : z ∈ Z then Classical.choose (hex z h) else a
    have hf : ∀ z : W, z ∈ Z → H.Adj a (f z) ∧ H.Adj z (f z) := by
      intro z hz
      have hfeq : f z = Classical.choose (hex z hz) := by
        simp only [f]; rw [dif_pos hz]
      rw [hfeq]
      exact Classical.choose_spec (hex z hz)
    refine ⟨insert a (Z.image f), ?_, Finset.mem_insert_self a _, ?_, ?_⟩
    · have h1 : (Z.image f).card ≤ Z.card := Finset.card_image_le
      have h2 := Finset.card_insert_le a (Z.image f)
      omega
    · intro x hx
      rcases Finset.mem_insert.mp hx with hxa | hxT
      · rw [hxa]
        exact rIn_refl H _ (Finset.mem_insert_self a _)
      · obtain ⟨z, hzZ, rfl⟩ := Finset.mem_image.mp hxT
        have hadj : H.Adj (f z) a := (hf z hzZ).1.symm
        exact rIn_step H _ hx (Finset.mem_insert_self a _) hadj
    · intro x
      by_cases hxA' : x ∈ A'
      · rcases Finset.mem_insert.mp hxA' with hxa | hxN
        · rw [hxa]
          exact Or.inl (Finset.mem_insert_self a _)
        · have hadj : H.Adj a x := (hNmem x).mp hxN
          exact Or.inr ⟨a, Finset.mem_insert_self a _, hadj.symm⟩
      · have hxZ : x ∈ Z := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxA'⟩
        refine Or.inr ⟨f x, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x, hxZ, rfl⟩), ?_⟩
        exact (hf x hxZ).2

/-! ### Reduction to the "far vertex" case -/

/-- **Reduction of `K10CDS` to its far-vertex case**: it suffices to handle triples
`(H, a, z)` where `z` is at distance `≥ 3` from `a` (`z ≠ a`, `z ≁ a`, and no common
neighbour `y` of `a` and `z`). -/
theorem K10CDS_of_far.{w}
    (hfar : ∀ {W : Type w} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
      (hcard : Fintype.card W = 10) (hmin : ∀ x, 3 ≤ H.degree x) (a z : W),
      z ≠ a → ¬ H.Adj a z → (∀ y : W, H.Adj a y → ¬ H.Adj z y) →
      ∃ S : Finset W, S.card ≤ 5 ∧ a ∈ S ∧
        (∀ x ∈ S, ReachIn H S x a) ∧
        (∀ x : W, x ∈ S ∨ ∃ d ∈ S, H.Adj x d)) :
    K10CDS.{w} := by
  intro W _ _ H _ hcard hconn hmin a
  by_cases h : ∃ z : W, z ≠ a ∧ ¬ H.Adj a z ∧ ∀ y : W, H.Adj a y → ¬ H.Adj z y
  · obtain ⟨z, hza, hna, hnc⟩ := h
    exact hfar H hcard hmin a z hza hna hnc
  · push Not at h
    exact K10CDS_dom2 H hcard hmin a (fun x => by
      by_cases hxa : x = a
      · exact Or.inl hxa
      · by_cases hadj : H.Adj a x
        · exact Or.inr (Or.inl hadj)
        · obtain ⟨y, hy1, hy2⟩ := h x hxa hadj
          exact Or.inr (Or.inr ⟨y, hy1, hy2⟩))

#print axioms WOWII190.K10Kernel_of_CDS
#print axioms WOWII190.K10CDS_dom2
#print axioms WOWII190.K10CDS_of_far

/-! ### Far case, `deg a = 5` (`|Z| = 4`): complete -/

/-- **Far-vertex case of `K10CDS` when `deg a = 5`**: if `z` is at distance `≥ 3` from
`a`, `deg a = 5` (so `|V ∖ N[a]| = 4`) and there is a vertex `y` at distance `2` from
`a` (`a ~ u ~ y`), then `a` lies in a connected dominating set of size `≤ 5`.
Proof: `N(z) ⊆ Z = V ∖ N[a]` and `deg z ≥ 3` force `z` to be complete to `Z ∖ {z}`;
remove one vertex `w₀ ∈ Z ∖ {y, z}` and take `S = {a, u} ∪ (Z ∖ {w₀})` (`5` vertices):
`w₀ ~ z`, and every `x ∈ Z ∖ {z}` satisfies `x ~ z` or `x = z`, with `z ~ y ~ u ~ a`. -/
lemma K10CDS_far_deg5 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 10) (hmin : ∀ x, 3 ≤ H.degree x) (a z : W)
    (hza : z ≠ a) (hnadj : ¬ H.Adj a z)
    (hnc : ∀ y : W, H.Adj a y → ¬ H.Adj z y)
    (hdeg : H.degree a = 5)
    (hy : ∃ y u : W, H.Adj a u ∧ H.Adj y u ∧ y ≠ a ∧ ¬ H.Adj a y) :
    ∃ S : Finset W, S.card ≤ 5 ∧ a ∈ S ∧
      (∀ x ∈ S, ReachIn H S x a) ∧
      (∀ x : W, x ∈ S ∨ ∃ d ∈ S, H.Adj x d) := by
  classical
  let N : Finset W := Finset.univ.filter (fun x => H.Adj a x)
  have hNmem : ∀ x : W, x ∈ N ↔ H.Adj a x := by
    intro x; simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
  have haN : a ∉ N := by
    rw [hNmem]; exact H.loopless.irrefl a
  have hNcard : N.card = 5 := by
    have hNeq : N = H.neighborFinset a := by
      ext x
      rw [hNmem x]
      exact (by rw [H.mem_neighborFinset] : x ∈ H.neighborFinset a ↔ H.Adj a x).symm
    rw [hNeq, H.card_neighborFinset_eq_degree, hdeg]
  let Z : Finset W := Finset.univ \ insert a N
  have hZmem : ∀ x : W, x ∈ Z ↔ x ≠ a ∧ ¬ H.Adj a x := by
    intro x
    simp only [Z, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      hNmem, not_or]
  have hzZ : z ∈ Z := (hZmem z).mpr ⟨hza, hnadj⟩
  have hZcard : Z.card = 4 := by
    have hunion : insert a N ∪ Z = Finset.univ := by
      have h := Finset.union_sdiff_of_subset (s := insert a N) (t := Finset.univ)
        (Finset.subset_univ _)
      simpa [Z] using h
    have hdisj : Disjoint (insert a N) Z := by
      rw [Finset.disjoint_left]
      intro x hx hxz
      exact (Finset.mem_sdiff.mp hxz).2 hx
    have hI : (insert a N).card = N.card + 1 := Finset.card_insert_of_notMem haN
    have hcount : (insert a N).card + Z.card = 10 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, hcard]
    omega
  -- `z` is complete to `Z ∖ {z}`
  have hNz_eq : H.neighborFinset z = Z.erase z := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      rw [H.mem_neighborFinset] at hw
      refine Finset.mem_erase.mpr ⟨?_, ?_⟩
      · intro hwz
        rw [hwz] at hw
        exact H.loopless.irrefl z hw
      · exact (hZmem w).mpr ⟨fun hwa => hnadj (hwa ▸ hw.symm), fun haw => hnc w haw hw⟩
    · have h1 : (Z.erase z).card = 3 := by
        rw [Finset.card_erase_of_mem hzZ, hZcard]
      have h2 : 3 ≤ (H.neighborFinset z).card := by
        rw [H.card_neighborFinset_eq_degree]
        exact hmin z
      omega
  have hzcomplete : ∀ w : W, w ∈ Z → w ≠ z → H.Adj z w := by
    intro w hw hwz
    have : w ∈ H.neighborFinset z := by
      rw [hNz_eq]
      exact Finset.mem_erase.mpr ⟨hwz, hw⟩
    rwa [H.mem_neighborFinset] at this
  obtain ⟨y, u, hau, hyu, hya, hyadj⟩ := hy
  have hyZ : y ∈ Z := (hZmem y).mpr ⟨hya, hyadj⟩
  have hyz : y ≠ z := by
    intro h
    exact hnc u hau (h ▸ hyu)
  -- a vertex `w0 ∈ Z ∖ {y, z}`
  have hex : ∃ w ∈ Z, w ≠ y ∧ w ≠ z := by
    by_contra hcon
    push Not at hcon
    have hsub : Z ⊆ {y, z} := by
      intro w hw
      rw [Finset.mem_insert, Finset.mem_singleton]
      by_cases hyw : w = y
      · exact Or.inl hyw
      · exact Or.inr (hcon w hw hyw)
    have hle := Finset.card_le_card hsub
    have h2 : ({y, z} : Finset W).card ≤ 2 := by
      have := Finset.card_insert_le y ({z} : Finset W)
      simp at this ⊢
      omega
    omega
  obtain ⟨w0, hw0Z, hw0y, hw0z⟩ := hex
  -- `S = insert a (insert u (Z.erase w0))`
  have huN : u ∈ N := (hNmem u).mpr hau
  have huZ : u ∉ Z := by
    have := (hZmem u).mp
    intro h; exact (hZmem u).mp h |>.2 hau
  have hcardS : (insert a (insert u (Z.erase w0))).card ≤ 5 := by
    have h1 : (Z.erase w0).card = 3 := by
      rw [Finset.card_erase_of_mem hw0Z, hZcard]
    have h2 : (insert u (Z.erase w0)).card = 4 := by
      rw [Finset.card_insert_of_notMem, h1]
      intro h
      exact huZ (Finset.mem_of_mem_erase h)
    have h3 : (insert a (insert u (Z.erase w0))).card ≤ (insert u (Z.erase w0)).card + 1 :=
      Finset.card_insert_le a _
    omega
  have hzM : z ∈ insert a (insert u (Z.erase w0)) := by
    refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
    exact Finset.mem_erase.mpr ⟨hw0z.symm, hzZ⟩
  have hyM : y ∈ insert a (insert u (Z.erase w0)) := by
    refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
    exact Finset.mem_erase.mpr ⟨hw0y.symm, hyZ⟩
  have huM : u ∈ insert a (insert u (Z.erase w0)) :=
    Finset.mem_insert_of_mem (Finset.mem_insert_self u _)
  have haM : a ∈ insert a (insert u (Z.erase w0)) := Finset.mem_insert_self a _
  -- reachability of `z` and of every `x ∈ Z ∖ {w0}`
  have hzreach : ReachIn H (insert a (insert u (Z.erase w0))) z a := by
    have h1 : ReachIn H (insert a (insert u (Z.erase w0))) z y :=
      rIn_step H _ hzM hyM (hzcomplete y hyZ hyz)
    have h2 : ReachIn H (insert a (insert u (Z.erase w0))) y u :=
      rIn_step H _ hyM huM hyu
    have h3 : ReachIn H (insert a (insert u (Z.erase w0))) u a :=
      rIn_step H _ huM haM hau.symm
    exact rIn_trans H _ h1 (rIn_trans H _ h2 h3)
  refine ⟨insert a (insert u (Z.erase w0)), hcardS, haM, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with hxa | hxT
    · rw [hxa]
      exact rIn_refl H _ haM
    · rcases Finset.mem_insert.mp hxT with hxu | hxZ'
      · rw [hxu]
        exact rIn_step H _ huM haM hau.symm
      · have hxZ : x ∈ Z := Finset.mem_of_mem_erase hxZ'
        have hxw : x ≠ w0 := (Finset.mem_erase.mp hxZ').1
        by_cases hxz : x = z
        · rw [hxz]; exact hzreach
        · have hxM : x ∈ insert a (insert u (Z.erase w0)) := hx
          exact rIn_trans H _ (rIn_step H _ hxM hzM (hzcomplete x hxZ hxz).symm) hzreach
  · intro x
    by_cases hxa : x = a
    · rw [hxa]; exact Or.inl haM
    · by_cases hadj : H.Adj a x
      · exact Or.inr ⟨a, haM, hadj.symm⟩
      · have hxZ : x ∈ Z := (hZmem x).mpr ⟨hxa, hadj⟩
        by_cases hxw : x = w0
        · rw [hxw]
          exact Or.inr ⟨z, hzM, (hzcomplete w0 hw0Z hw0z).symm⟩
        · refine Or.inl ?_
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨hxw, hxZ⟩))

#print axioms WOWII190.K10CDS_far_deg5

end WOWII190
