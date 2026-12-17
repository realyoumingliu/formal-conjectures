import WOWII190.R38_S4_K1_NotUZ17

/-!
# `R38_S4_K1_NotUZ18.lean` — the `(3, 11)` cell of the `k = 1`, `u ≁ z` branch

Cell `(|C₀|, |C₁|) = (3, 11)` (`n = 16`, and its mirror `(11, 3)`) of the socket
`hE1_notuz_rest`, carrying `hLs : Ls G < 8`.

Everything here is proved **modulo one explicit, self-contained combinatorial kernel**
`K11Kernel` (the `11`-vertex analogue of `K10Kernel` of `R38_S4_K1_NotUZ13..17`):

> Let `H` be a connected graph on `11` vertices with `δ ≥ 3`, let `A ⊇ {x : deg x = 3}`
> be nonempty, and suppose no Hamiltonian path of `H` has an endpoint in `A`.  Then there
> is `S ⊆ V(H)` with `|S| ≤ 6` such that every component of `H[S]` meets `A` and
> `A ∪ S ∪ N(S) = V(H)`.

Contents (0 sorry, no custom axioms, no `native_decide`):

* `K11CDS.{w}` — the strong `11`-vertex CDS statement (every `a` lies in a CDS of size `≤ 6`);
* `K11Kernel.{w}` — the `(3, 11)` kernel; `K11Kernel_of_CDS.{w} : K11CDS → K11Kernel`;
* `K11CDS_dom2` — the distance-`2` case;
* `K11CDS_of_far.{w}` — reduction of `K11CDS` to the far-vertex case;
* `K11CDS_far_deg6` — the far-vertex case `deg a = 6` (`|Z| = 4`), PROVED;
* `K11CDS_deg_ge6` — `K11CDS` at any `a` with `6 ≤ deg a`, PROVED;
* `k1_11_dom5 / dom6 / dom7` — domination of closed subsets of `Y` of size `5 / 6 / 7`;
* `delZ_s4_k1_traceable_3_11_aux` — the `(3, 11)` cell (carries `hkern : K11Kernel`);
* `delZ_s4_k1_traceable_311` / `delZ_s4_k1_traceable_113` — the sockets.

The proof of the cell mirrors `delZ_s4_k1_traceable_3_10_aux` (`R38_S4_K1_NotUZ13`):

* `H = G[Y]` disconnected ⇒ every component has size `≥ 4`, sum `11`, so the components
  have sizes `4 + 7` or `5 + 6`; explicit CDS of size `≤ 8` built from `u`, `x₁`, the two
  anchors and at most three extra vertices of the larger component;
* `H` connected, some Hamiltonian path has an endpoint in `A = N_G(u) ∩ Y` ⇒ splice
  `z-x₁-x₂-x₃-u-Q` (`PathVec G 15`), `isTraceable_of_pathVec_card`;
* `H` connected, no such path ⇒ `K11Kernel` gives `S` (`|S| ≤ 6`), and
  `D = {u, x₁} ∪ S` has `|D| ≤ 8 = n − 8`, is connected and dominating ⇒ CDS
  contradiction (`delZ_s4_cds_contra`).

The kernel `K11CDS ⊇ K11Kernel` itself is **not yet proved**; see ADDENDUM K of
`_HANDOFF_39.md` for its status (verified computationally, reduced to the far cases
`deg a ∈ {3, 4, 5}`, i.e. `|Z| ∈ {7, 6, 5}`).
-/

set_option linter.unusedVariables false

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-! ### The `11`-vertex CDS and kernel statements -/

/-- **Strong `11`-vertex CDS form**: in a connected `11`-vertex graph with `δ ≥ 3`, every
prescribed vertex `a` lies in a connected dominating set of size `≤ 6`. -/
def K11CDS.{w} : Prop :=
  ∀ {W : Type w} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 11) (hconn : H.Connected)
    (hmin : ∀ x, 3 ≤ H.degree x), ∀ a : W,
    ∃ S : Finset W, S.card ≤ 6 ∧ a ∈ S ∧
      (∀ x ∈ S, ReachIn H S x a) ∧
      (∀ x : W, x ∈ S ∨ ∃ d ∈ S, H.Adj x d)

/-- **The `(3, 11)` kernel.**  An `11`-vertex graph `H` with `δ ≥ 3`, connected, a nonempty
set `A ⊇ {deg = 3}`, with no Hamiltonian path having an endpoint in `A`, admits `S` with
`|S| ≤ 6`, every component of `H[S]` meeting `A`, and `A ∪ S ∪ N(S) = V(H)`. -/
def K11Kernel.{w} : Prop :=
  ∀ {W : Type w} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 11) (hconn : H.Connected)
    (hmin : ∀ x, 3 ≤ H.degree x),
    ∀ (A : Finset W), A.Nonempty → (∀ x, H.degree x = 3 → x ∈ A) →
      (∀ Q : PathVec H 10, Q.f 0 ∉ A ∧ Q.f (Fin.last 10) ∉ A) →
      ∃ S : Finset W, S.card ≤ 6 ∧
        (∀ x ∈ S, ∃ a ∈ S ∩ A, ReachIn H S x a) ∧
        (∀ x : W, x ∈ A ∪ S ∨ ∃ d ∈ S, H.Adj x d)

/-- **`K11CDS` implies `K11Kernel`** (same argument order: the kernel hypotheses
`hcard hconn hmin A hAne hA3 hnoend`, apply `K11CDS` at any `a ∈ A`). -/
theorem K11Kernel_of_CDS.{w} (h : K11CDS.{w}) : K11Kernel.{w} := by
  intro W _ _ H _ hcard hconn hmin A hAne hA3 hnoend
  obtain ⟨a, haA⟩ := hAne
  obtain ⟨S, hS6, haS, hreach, hdom⟩ := h H hcard hconn hmin a
  refine ⟨S, hS6, ?_, ?_⟩
  · intro x hx
    exact ⟨a, Finset.mem_inter.mpr ⟨haS, haA⟩, hreach x hx⟩
  · intro x
    rcases hdom x with hx | ⟨d, hd, hadj⟩
    · exact Or.inl (Finset.mem_union.mpr (Or.inr hx))
    · exact Or.inr ⟨d, hd, hadj⟩

/-! ### The distance-`2` case of `K11CDS` -/

/-- **Distance-`2` case of `K11CDS`**: if every vertex is at distance `≤ 2` from `a`
(`x = a`, or `a ~ x`, or `a ~ y ~ x`), then `a` lies in a connected dominating set of
size `≤ 6`. -/
lemma K11CDS_dom2 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 11)
    (hmin : ∀ x, 3 ≤ H.degree x) (a : W)
    (hdom2 : ∀ x : W, x = a ∨ H.Adj a x ∨ ∃ y : W, H.Adj a y ∧ H.Adj x y) :
    ∃ S : Finset W, S.card ≤ 6 ∧ a ∈ S ∧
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
  by_cases hN : N.card ≤ 5
  · -- `S = {a} ∪ N(a)`: `≤ 6` vertices, connected, dominating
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
  · -- `deg a ≥ 6`: `|V ∖ N[a]| ≤ 4`, pick one neighbour in `N(a)` per outside vertex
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
      have hcount : A'.card + Z.card = 11 := by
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

/-! ### Reduction of `K11CDS` to the far-vertex case -/

/-- **Reduction of `K11CDS` to its far-vertex case**: it suffices to handle triples
`(H, a, z)` where `z` is at distance `≥ 3` from `a` (`z ≠ a`, `z ≁ a`, and no common
neighbour `y` of `a` and `z`). -/
theorem K11CDS_of_far.{w}
    (hfar : ∀ {W : Type w} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
      (hcard : Fintype.card W = 11) (hmin : ∀ x, 3 ≤ H.degree x) (a z : W),
      z ≠ a → ¬ H.Adj a z → (∀ y : W, H.Adj a y → ¬ H.Adj z y) →
      ∃ S : Finset W, S.card ≤ 6 ∧ a ∈ S ∧
        (∀ x ∈ S, ReachIn H S x a) ∧
        (∀ x : W, x ∈ S ∨ ∃ d ∈ S, H.Adj x d)) :
    K11CDS.{w} := by
  intro W _ _ H _ hcard hconn hmin a
  by_cases h : ∃ z : W, z ≠ a ∧ ¬ H.Adj a z ∧ ∀ y : W, H.Adj a y → ¬ H.Adj z y
  · obtain ⟨z, hza, hna, hnc⟩ := h
    exact hfar H hcard hmin a z hza hna hnc
  · push Not at h
    exact K11CDS_dom2 H hcard hmin a (fun x => by
      by_cases hxa : x = a
      · exact Or.inl hxa
      · by_cases hadj : H.Adj a x
        · exact Or.inr (Or.inl hadj)
        · obtain ⟨y, hy1, hy2⟩ := h x hxa hadj
          exact Or.inr (Or.inr ⟨y, hy1, hy2⟩))

/-! ### Far case, `deg a = 6` (`|Z| = 4`): complete -/

/-- **Far-vertex case of `K11CDS` when `deg a = 6`**: if `z` is at distance `≥ 3` from
`a` and `deg a = 6` (so `|V ∖ N[a]| = 4`), then `a` lies in a connected dominating set of
size `≤ 6`.
Proof: `N(z) ⊆ Z = V ∖ N[a]` and `deg z ≥ 3` force `z` to be complete to `Z ∖ {z}`;
`far_walk` gives `a ~ u ~ y` with `y ∈ Z`; remove one vertex `w₀ ∈ Z ∖ {y, z}` and take
`S = {a, u} ∪ (Z ∖ {w₀})` (`5` vertices): `w₀ ~ z`, and every `x ∈ Z ∖ {z}` satisfies
`x ~ z` or `x = z`, with `z ~ y ~ u ~ a`. -/
lemma K11CDS_far_deg6 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 11) (hconn : H.Connected)
    (hmin : ∀ x, 3 ≤ H.degree x) (a z : W)
    (hza : z ≠ a) (hnadj : ¬ H.Adj a z)
    (hnc : ∀ y : W, H.Adj a y → ¬ H.Adj z y)
    (hdeg : H.degree a = 6) :
    ∃ S : Finset W, S.card ≤ 6 ∧ a ∈ S ∧
      (∀ x ∈ S, ReachIn H S x a) ∧
      (∀ x : W, x ∈ S ∨ ∃ d ∈ S, H.Adj x d) := by
  classical
  let N : Finset W := Finset.univ.filter (fun x => H.Adj a x)
  have hNmem : ∀ x : W, x ∈ N ↔ H.Adj a x := by
    intro x; simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
  have haN : a ∉ N := by
    rw [hNmem]; exact H.loopless.irrefl a
  have hNcard : N.card = 6 := by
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
    have hcount : (insert a N).card + Z.card = 11 := by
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
  obtain ⟨y, u, hau, hyu, hya, hyadj⟩ := far_walk H hconn a z hza hnadj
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
    intro h
    exact (hZmem u).mp h |>.2 hau
  have hcardS : (insert a (insert u (Z.erase w0))).card ≤ 6 := by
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

/-- **`K11CDS` at a vertex of degree `≥ 6`** (PROVED): either everything is within
distance `2` of `a` (`K11CDS_dom2`), or there is a far vertex `z`; then `N(z) ⊆ V ∖ N[a]`
forces `deg a = 6` and `K11CDS_far_deg6` applies. -/
theorem K11CDS_deg_ge6 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 11) (hconn : H.Connected)
    (hmin : ∀ x, 3 ≤ H.degree x) (a : W) (hdeg : 6 ≤ H.degree a) :
    ∃ S : Finset W, S.card ≤ 6 ∧ a ∈ S ∧
      (∀ x ∈ S, ReachIn H S x a) ∧
      (∀ x : W, x ∈ S ∨ ∃ d ∈ S, H.Adj x d) := by
  classical
  by_cases h : ∃ z : W, z ≠ a ∧ ¬ H.Adj a z ∧ ∀ y : W, H.Adj a y → ¬ H.Adj z y
  · obtain ⟨z, hza, hna, hnc⟩ := h
    have hle6 : H.degree a ≤ 6 := by
      let N : Finset W := Finset.univ.filter (fun x => H.Adj a x)
      have hNmem : ∀ x : W, x ∈ N ↔ H.Adj a x := by
        intro x; simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
      have haN : a ∉ N := by rw [hNmem]; exact H.loopless.irrefl a
      have hNcard : N.card = H.degree a := by
        have hNeq : N = H.neighborFinset a := by
          ext x
          rw [hNmem x]
          exact (by rw [H.mem_neighborFinset] : x ∈ H.neighborFinset a ↔ H.Adj a x).symm
        rw [hNeq, H.card_neighborFinset_eq_degree]
      let Z : Finset W := Finset.univ \ insert a N
      have hZmem : ∀ x : W, x ∈ Z ↔ x ≠ a ∧ ¬ H.Adj a x := by
        intro x
        simp only [Z, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          hNmem, not_or]
      have hzZ : z ∈ Z := (hZmem z).mpr ⟨hza, hna⟩
      have hcount : (insert a N).card + Z.card = 11 := by
        have hunion : insert a N ∪ Z = Finset.univ := by
          have hh := Finset.union_sdiff_of_subset (s := insert a N) (t := Finset.univ)
            (Finset.subset_univ _)
          simpa [Z] using hh
        have hdisj : Disjoint (insert a N) Z := by
          rw [Finset.disjoint_left]
          intro x hx hxz
          exact (Finset.mem_sdiff.mp hxz).2 hx
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, hcard]
      have hI : (insert a N).card = N.card + 1 := Finset.card_insert_of_notMem haN
      have hNz : H.neighborFinset z ⊆ Z.erase z := by
        intro w hw
        rw [H.mem_neighborFinset] at hw
        refine Finset.mem_erase.mpr ⟨?_, ?_⟩
        · intro hwz
          rw [hwz] at hw
          exact H.loopless.irrefl z hw
        · exact (hZmem w).mpr ⟨fun hwa => hna (hwa ▸ hw.symm), fun haw => hnc w haw hw⟩
      have h1 : (H.neighborFinset z).card ≤ (Z.erase z).card := Finset.card_le_card hNz
      have h2 : (Z.erase z).card = Z.card - 1 := Finset.card_erase_of_mem hzZ
      have h3 : 3 ≤ (H.neighborFinset z).card := by
        rw [H.card_neighborFinset_eq_degree]; exact hmin z
      omega
    have hdeg6 : H.degree a = 6 := by omega
    exact K11CDS_far_deg6 H hcard hconn hmin a z hza hna hnc hdeg6
  · push Not at h
    exact K11CDS_dom2 H hcard hmin a (fun x => by
      by_cases hxa : x = a
      · exact Or.inl hxa
      · by_cases hadj : H.Adj a x
        · exact Or.inr (Or.inl hadj)
        · obtain ⟨y, hy1, hy2⟩ := h x hxa hadj
          exact Or.inr (Or.inr ⟨y, hy1, hy2⟩))

/-- **The remaining gap of `K11CDS`**: the far-vertex case with `deg a ≤ 5`
(`|Z| ∈ {5, 6, 7}`).  `K11CDS` reduces to it: the distance-`2` case is `K11CDS_dom2`, the
far case with `deg a ≥ 6` is `K11CDS_far_deg6` (via `K11CDS_deg_ge6`). -/
def K11CDS_far_rem.{w} : Prop :=
  ∀ {W : Type w} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 11) (hconn : H.Connected)
    (hmin : ∀ x, 3 ≤ H.degree x) (a z : W),
    z ≠ a → ¬ H.Adj a z → (∀ y : W, H.Adj a y → ¬ H.Adj z y) → H.degree a ≤ 5 →
    ∃ S : Finset W, S.card ≤ 6 ∧ a ∈ S ∧
      (∀ x ∈ S, ReachIn H S x a) ∧ (∀ x : W, x ∈ S ∨ ∃ d ∈ S, H.Adj x d)

theorem K11CDS_of_far_rem.{w} (h : K11CDS_far_rem.{w}) : K11CDS.{w} := by
  intro W _ _ H _ hcard hconn hmin a
  by_cases hf : ∃ z : W, z ≠ a ∧ ¬ H.Adj a z ∧ ∀ y : W, H.Adj a y → ¬ H.Adj z y
  · obtain ⟨z, hza, hna, hnc⟩ := hf
    by_cases hle : H.degree a ≤ 5
    · exact h H hcard hconn hmin a z hza hna hnc hle
    · push Not at hle
      exact K11CDS_deg_ge6 H hcard hconn hmin a hle
  · push Not at hf
    exact K11CDS_dom2 H hcard hmin a (fun x => by
      by_cases hxa : x = a
      · exact Or.inl hxa
      · by_cases hadj : H.Adj a x
        · exact Or.inr (Or.inl hadj)
        · obtain ⟨y, hy1, hy2⟩ := hf x hxa hadj
          exact Or.inr (Or.inr ⟨y, hy1, hy2⟩))

/-! ### Domination helpers for closed subsets of `Y` -/

/-- A closed subset of `Y` of size `≤ 5` is dominated by its anchor `a'` and `u`. -/
private lemma k1_11_dom5 (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (Y : Finset V)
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
most two extra vertices `T` attached to `a'`. -/
private lemma k1_11_dom6 (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (Y : Finset V)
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

/-- A closed subset of `Y` of size `7` with anchor `a'` is dominated by `a'`, `u` and at
most two extra vertices `T` attached to `a'` (provided `a'` has `≥ 3` neighbours in `C'`). -/
private lemma k1_11_dom7 (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (Y : Finset V)
    (hYint4 : ∀ v ∈ Y, ¬ G.Adj v u → 4 ≤ (G.neighborFinset v ∩ Y).card)
    (C' : Finset V) (a' : V) (hC'Y : C' ⊆ Y) (ha'C' : a' ∈ C') (ha'u : G.Adj a' u)
    (hclosed : ∀ x ∈ C', ∀ y ∈ G.neighborFinset x ∩ Y, y ∈ C') (hC'7 : C'.card = 7)
    (hA3 : 3 ≤ (G.neighborFinset a' ∩ C').card) :
    ∃ T : Finset V, T ⊆ C' ∧ T.card ≤ 3 ∧
      (∀ t ∈ T, t = a' ∨ G.Adj t a' ∨ ∃ s ∈ T, G.Adj t s ∧ G.Adj s a') ∧
      (∀ v ∈ C', v = a' ∨ v ∈ T ∨ G.Adj v a' ∨ G.Adj v u ∨ ∃ t ∈ T, G.Adj v t) := by
  classical
  let B : Finset V := C'.erase a'
  have hBcard : B.card = 6 := by rw [Finset.card_erase_of_mem ha'C', hC'7]
  have hBsub : B ⊆ C' := Finset.erase_subset _ _
  have hBmem : ∀ x : V, x ∈ B ↔ x ≠ a' ∧ x ∈ C' := fun x => Finset.mem_erase
  -- a vertex of `B` non-adjacent to `a'` and `u` has `≥ 4` neighbours in `B ∖ {v}`
  have hbig : ∀ v ∈ B, ¬ G.Adj v u → ¬ G.Adj v a' →
      4 ≤ (G.neighborFinset v ∩ B.erase v).card := by
    intro v hvB hvu hva
    have hvY : v ∈ Y := hC'Y (hBsub hvB)
    have h4 : 4 ≤ (G.neighborFinset v ∩ Y).card := hYint4 v hvY hvu
    have hsub : G.neighborFinset v ∩ Y ⊆ G.neighborFinset v ∩ B.erase v := by
      intro w hw
      obtain ⟨hwN, hwY⟩ := Finset.mem_inter.mp hw
      have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hwN
      have hwC : w ∈ C' := hclosed v (hBsub hvB) w (Finset.mem_inter.mpr ⟨hwN, hwY⟩)
      refine Finset.mem_inter.mpr ⟨hwN, Finset.mem_erase.mpr ⟨fun h => G.loopless.irrefl v (h ▸ hvw), ?_⟩⟩
      exact Finset.mem_erase.mpr ⟨fun h => hva (h ▸ hvw), hwC⟩
    exact le_trans h4 (Finset.card_le_card hsub)
  by_cases hhi : ∃ v0 ∈ B, ¬ G.Adj v0 u ∧ ¬ G.Adj v0 a'
  · obtain ⟨v0, hv0B, hv0u, hv0a⟩ := hhi
    have hv0big : 4 ≤ (G.neighborFinset v0 ∩ B.erase v0).card := hbig v0 hv0B hv0u hv0a
    have hBe : (B.erase v0).card = 5 := by rw [Finset.card_erase_of_mem hv0B, hBcard]
    -- the non-neighbours of `v0` in `B ∖ {v0}` are at most one
    let P : Finset V := B.erase v0 \ G.neighborFinset v0
    have hPcard : P.card ≤ 1 := by
      have hsplit : (B.erase v0).card =
          (B.erase v0 ∩ G.neighborFinset v0).card + P.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext w
          simp only [Finset.mem_union, Finset.mem_inter, P, Finset.mem_sdiff]
          tauto
        · refine Finset.disjoint_left.mpr fun w h1 h2 => ?_
          exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
      have hcomm : (B.erase v0 ∩ G.neighborFinset v0).card
          = (G.neighborFinset v0 ∩ B.erase v0).card := by rw [Finset.inter_comm]
      omega
    -- some `y ∈ N(a') ∩ C'` is not in `P`
    have hAsub : G.neighborFinset a' ∩ C' ⊆ B := by
      intro w hw
      obtain ⟨hwN, hwC⟩ := Finset.mem_inter.mp hw
      have hadj : G.Adj a' w := (G.mem_neighborFinset a' w).mp hwN
      exact Finset.mem_erase.mpr ⟨fun h => G.loopless.irrefl a' (h ▸ hadj), hwC⟩
    have hex : ∃ y ∈ G.neighborFinset a' ∩ C', y ∉ P := by
      by_contra hcon
      push Not at hcon
      have hsub : G.neighborFinset a' ∩ C' ⊆ P := fun w hw => hcon w hw
      have := Finset.card_le_card hsub
      omega
    obtain ⟨y, hyA, hyP⟩ := hex
    have hyB : y ∈ B := hAsub hyA
    have hya' : G.Adj y a' :=
      ((G.mem_neighborFinset a' y).mp (Finset.mem_inter.mp hyA).1).symm
    have hyv0 : y ≠ v0 := by
      rintro rfl
      exact hv0a hya'
    have hv0y : G.Adj v0 y := by
      by_contra hn
      apply hyP
      have hyE : y ∈ B.erase v0 := Finset.mem_erase.mpr ⟨hyv0, hyB⟩
      exact Finset.mem_sdiff.mpr ⟨hyE, by simpa [G.mem_neighborFinset] using hn⟩
    refine ⟨{v0, y}, ?_, ?_, ?_, ?_⟩
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact hBsub hv0B
      · rw [Finset.mem_singleton.mp ht']; exact hBsub hyB
    · have h1 := Finset.card_insert_le v0 ({y} : Finset V)
      have h2 : ({y} : Finset V).card = 1 := Finset.card_singleton y
      have h3 : (insert v0 ({y} : Finset V)).card ≤ 2 := by omega
      show (insert v0 ({y} : Finset V)).card ≤ 3
      omega
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact Or.inr (Or.inr ⟨y, by simp, hv0y, hya'⟩)
      · rw [Finset.mem_singleton.mp ht']
        exact Or.inr (Or.inl hya')
    · intro v hvC'
      by_cases hva : v = a'
      · exact Or.inl hva
      · have hvB : v ∈ B := (hBmem v).mpr ⟨hva, hvC'⟩
        by_cases hvv0 : v = v0
        · exact Or.inr (Or.inl (by rw [hvv0]; simp))
        · by_cases hvy : v = y
          · exact Or.inr (Or.inl (by rw [hvy]; simp))
          · by_cases hvu : G.Adj v u
            · exact Or.inr (Or.inr (Or.inr (Or.inl hvu)))
            · by_cases hva' : G.Adj v a'
              · exact Or.inr (Or.inr (Or.inl hva'))
              · by_cases hv0v : G.Adj v0 v
                · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨v0, by simp, hv0v.symm⟩)))
                · have hvy' : G.Adj v y := by
                    by_contra hvyn
                    have hvE : v ∈ B.erase v0 := Finset.mem_erase.mpr ⟨hvv0, hvB⟩
                    have hvP : v ∈ P :=
                      Finset.mem_sdiff.mpr ⟨hvE, by simpa [G.mem_neighborFinset] using hv0v⟩
                    have hvP2 : v ∉ G.neighborFinset v0 := (Finset.mem_sdiff.mp hvP).2
                    have hv0E : v0 ∈ B.erase v := Finset.mem_erase.mpr ⟨fun h => hvv0 h.symm, hv0B⟩
                    have hv0N : v0 ∉ G.neighborFinset v := by
                      intro h
                      exact hv0v ((G.mem_neighborFinset v v0).mp h).symm
                    have hyE : y ∈ B.erase v := Finset.mem_erase.mpr ⟨fun h => hvy h.symm, hyB⟩
                    have hyN : y ∉ G.neighborFinset v := by
                      simpa [G.mem_neighborFinset] using hvyn
                    have hsub : G.neighborFinset v ∩ B.erase v
                        ⊆ ((B.erase v).erase v0).erase y := by
                      intro w hw
                      obtain ⟨hwN, hwE⟩ := Finset.mem_inter.mp hw
                      have hwv0 : w ≠ v0 := fun h => hv0N (h ▸ hwN)
                      have hwy : w ≠ y := fun h => hyN (h ▸ hwN)
                      exact Finset.mem_erase.mpr ⟨hwy, Finset.mem_erase.mpr ⟨hwv0, hwE⟩⟩
                    have hcard3 : (((B.erase v).erase v0).erase y).card = 3 := by
                      have h1 : (((B.erase v).erase v0).erase y).card
                          = ((B.erase v).erase v0).card - 1 :=
                        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hyv0, hyE⟩)
                      have h2 : ((B.erase v).erase v0).card = (B.erase v).card - 1 :=
                        Finset.card_erase_of_mem hv0E
                      have h3 : (B.erase v).card = B.card - 1 := Finset.card_erase_of_mem hvB
                      omega
                    have hle := Finset.card_le_card hsub
                    have h4 := hbig v hvB hvu hva'
                    omega
                  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨y, by simp, hvy'⟩)))
  · -- every vertex of `B` is adjacent to `a'` or to `u`
    refine ⟨∅, Finset.empty_subset _, by simp, ?_, ?_⟩
    · intro t ht; exact absurd ht (Finset.notMem_empty t)
    · intro v hvC'
      by_cases hva : v = a'
      · exact Or.inl hva
      · have hvB : v ∈ B := (hBmem v).mpr ⟨hva, hvC'⟩
        by_cases hvu : G.Adj v u
        · exact Or.inr (Or.inr (Or.inr (Or.inl hvu)))
        · have hva' : G.Adj v a' := by
            by_contra hcon
            exact hhi ⟨v, hvB, hvu, hcon⟩
          exact Or.inr (Or.inr (Or.inl hva'))

/-! ### The `(3, 11)` cell -/

set_option maxHeartbeats 2000000 in
/-- **`(3, 11)` cell traceable** (`n = 16`, carries `Ls G < 8` and the kernel `K11Kernel`). -/
theorem delZ_s4_k1_traceable_3_11_aux (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z u : V) (huz_ne : u ≠ z) (hnotuz : ¬ G.Adj u z)
    (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v) (hdz : G.degree z < 4)
    (X Y : Finset V)
    (hzX : z ∉ X) (hzY : z ∉ Y) (huX : u ∉ X) (huY : u ∉ Y)
    (hdisj : Disjoint X Y)
    (hpart : ∀ v : V, v ≠ z → v ≠ u → v ∈ X ∨ v ∈ Y)
    (hnoXY : ∀ a' ∈ X, ∀ b' ∈ Y, ¬ G.Adj a' b')
    (hcard : X.card + Y.card + 2 = Fintype.card V)
    (hX3 : X.card = 3) (hY11 : Y.card = 11)
    (hXmin : ∀ v ∈ X, 2 ≤ (G.neighborFinset v ∩ X).card)
    (hYmin : ∀ v ∈ Y, 2 ≤ (G.neighborFinset v ∩ Y).card)
    (hLs : Ls G < 8)
    (hkern : K11Kernel.{u}) :
    IsTraceable G := by
  classical
  have hcV : Fintype.card V = 16 := by omega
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
  have hHcard : Fintype.card (Y : Set V) = 11 := by rw [hHcardY, hY11]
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
  have hsplice : ∀ (Q : PathVec G 10), (∀ i, Q.f i ∈ Y) → G.Adj u (Q.f 0) → IsTraceable G := by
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
  · by_cases hAend : ∃ Q : PathVec H 10, Q.f 0 ∈ A' ∨ Q.f (Fin.last 10) ∈ A'
    · -- (A) some Hamiltonian path of `Y` ends in a neighbour of `u`
      obtain ⟨QH, hQ⟩ := hAend
      let Q : PathVec G 10 :=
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
      have hnoend : ∀ Q : PathVec H 10, Q.f 0 ∉ A' ∧ Q.f (Fin.last 10) ∉ A' := fun Q =>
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
  · -- (C) `H` disconnected: components have size `≥ 4`, sum `11`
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
    have hsum11 : Cu.card + Cv.card = 11 := by
      have h := Finset.card_union_of_disjoint hdj
      rw [hYeq, hY11] at h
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
    have mkD : ∀ (T1 T2 : Finset V), T1.card + T2.card ≤ 4 →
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
    -- an anchor of a closed component has `≥ 3` neighbours inside it
    have anchor3 : ∀ (C' : Finset V) (a' : V), C' ⊆ Y → a' ∈ C' → G.Adj a' u →
        (∀ x ∈ C', ∀ y ∈ G.neighborFinset x ∩ Y, y ∈ C') →
        a' ≠ z → 4 ≤ G.degree a' → 3 ≤ (G.neighborFinset a' ∩ C').card := by
      intro C' a' hC'Y' ha'C' ha'u' hclosed' ha'z hdeg4'
      have hNsub : G.neighborFinset a' ⊆ insert u (G.neighborFinset a' ∩ C') := by
        intro w hw
        have hadj : G.Adj a' w := (G.mem_neighborFinset a' w).mp hw
        by_cases hwu : w = u
        · exact Finset.mem_insert.mpr (Or.inl hwu)
        · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_inter.mpr ⟨hw, ?_⟩))
          by_cases hwY : w ∈ Y
          · exact hclosed' a' ha'C' w (Finset.mem_inter.mpr ⟨hw, hwY⟩)
          · exfalso
            by_cases hwz : w = z
            · exact hZY a' (hC'Y' ha'C') (hwz ▸ hadj)
            · rcases hpart w hwz hwu with hwX | hwY'
              · exact hnoXY w hwX a' (hC'Y' ha'C') hadj.symm
              · exact hwY hwY'
      have hu_not : u ∉ G.neighborFinset a' ∩ C' :=
        fun h => huY (hC'Y' (Finset.mem_inter.mp h).2)
      have hc := Finset.card_le_card hNsub
      rw [Finset.card_insert_of_notMem hu_not] at hc
      have hdeg' : G.degree a' = (G.neighborFinset a').card :=
        (G.card_neighborFinset_eq_degree a').symm
      omega
    have hwCu : ∃ w ∈ Cu, G.Adj a1 w := by
      have h3 := hYint a1 (hCuY ha1Cu)
      have hpos : 0 < (G.neighborFinset a1 ∩ Y).card := by omega
      obtain ⟨w, hwmem⟩ := Finset.card_pos.mp hpos
      exact ⟨w, hCu_closed a1 ha1Cu w hwmem,
        (G.mem_neighborFinset a1 w).mp (Finset.mem_inter.mp hwmem).1⟩
    have hwCv : ∃ w ∈ Cv, G.Adj a2 w := by
      have h3 := hYint a2 (hCvY ha2Cv)
      have hpos : 0 < (G.neighborFinset a2 ∩ Y).card := by omega
      obtain ⟨w, hwmem⟩ := Finset.card_pos.mp hpos
      exact ⟨w, hCv_closed a2 ha2Cv w hwmem,
        (G.mem_neighborFinset a2 w).mp (Finset.mem_inter.mp hwmem).1⟩
    by_cases hle5 : Cu.card ≤ 5
    · by_cases hCv6 : Cv.card = 6
      · -- `|Cu| = 5`, `|Cv| = 6`
        obtain ⟨T, hTsub, hTcard, hTatt, hTdom⟩ :=
          k1_11_dom6 G u Y hYint4' Cv a2 hCvY ha2Cv ha2u hCv_closed hCv6 hwCv
        refine mkD ∅ T (by rw [Finset.card_empty, zero_add]; omega) ?_ hTatt ?_ hTdom
        · intro t ht; exact absurd ht (Finset.notMem_empty t)
        · intro v hv
          rcases k1_11_dom5 G u Y hYint4' Cu a1 hCuY ha1Cu ha1u hCu_closed hle5 v hv
            with h1 | h2 | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inr (Or.inl h2))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
      · -- `|Cu| = 4`, `|Cv| = 7`
        have hCv7 : Cv.card = 7 := by omega
        have hA3' := anchor3 Cv a2 hCvY ha2Cv ha2u hCv_closed
          (fun h => hzY (h ▸ hCvY ha2Cv)) (hrest a2 (fun h => hzY (h ▸ hCvY ha2Cv)))
        obtain ⟨T, hTsub, hTcard, hTatt, hTdom⟩ :=
          k1_11_dom7 G u Y hYint4' Cv a2 hCvY ha2Cv ha2u hCv_closed hCv7 hA3'
        refine mkD ∅ T (by rw [Finset.card_empty, zero_add]; omega) ?_ hTatt ?_ hTdom
        · intro t ht; exact absurd ht (Finset.notMem_empty t)
        · intro v hv
          rcases k1_11_dom5 G u Y hYint4' Cu a1 hCuY ha1Cu ha1u hCu_closed hle5 v hv
            with h1 | h2 | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inr (Or.inl h2))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
    · have hCu_ge6 : 6 ≤ Cu.card := by omega
      by_cases hCu6' : Cu.card = 6
      · -- `|Cu| = 6`, `|Cv| = 5`
        have hCv5 : Cv.card ≤ 5 := by omega
        obtain ⟨T, hTsub, hTcard, hTatt, hTdom⟩ :=
          k1_11_dom6 G u Y hYint4' Cu a1 hCuY ha1Cu ha1u hCu_closed hCu6' hwCu
        refine mkD T ∅ (by rw [Finset.card_empty, add_zero]; omega) hTatt ?_ hTdom ?_
        · intro t ht; exact absurd ht (Finset.notMem_empty t)
        · intro v hv
          rcases k1_11_dom5 G u Y hYint4' Cv a2 hCvY ha2Cv ha2u hCv_closed hCv5 v hv
            with h1 | h2 | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inr (Or.inl h2))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
      · -- `|Cu| = 7`, `|Cv| = 4`
        have hCu7 : Cu.card = 7 := by omega
        have hCv4 : Cv.card ≤ 5 := by omega
        have hA3' := anchor3 Cu a1 hCuY ha1Cu ha1u hCu_closed
          (fun h => hzY (h ▸ hCuY ha1Cu)) (hrest a1 (fun h => hzY (h ▸ hCuY ha1Cu)))
        obtain ⟨T, hTsub, hTcard, hTatt, hTdom⟩ :=
          k1_11_dom7 G u Y hYint4' Cu a1 hCuY ha1Cu ha1u hCu_closed hCu7 hA3'
        refine mkD T ∅ (by rw [Finset.card_empty, add_zero]; omega) hTatt ?_ hTdom ?_
        · intro t ht; exact absurd ht (Finset.notMem_empty t)
        · intro v hv
          rcases k1_11_dom5 G u Y hYint4' Cv a2 hCvY ha2Cv ha2u hCv_closed hCv4 v hv
            with h1 | h2 | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inr (Or.inl h2))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))

/-- **Socket `hE1_notuz_rest` on the `(3, 11)` cell** (`n = 16`, carries `Ls G < 8` and
`K11Kernel`). -/
theorem delZ_s4_k1_traceable_311 (G : SimpleGraph V) [DecidableRel G.Adj]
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
    (hkern : K11Kernel.{u})
    (h3 : (delZ_s4_cutFiber z S f (0 : Fin 2)).card = 3)
    (h11 : (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 11) :
    IsTraceable G := by
  classical
  let C0 : Finset V := Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = 0)
  let C1 : Finset V := Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = 1)
  obtain ⟨u, huz_ne, hSu, hz0, hz1, hu0, hu1, hdisj, hpart, hcard, hno01, hC0_3, hC1_3,
    hC0_min, hC1_min⟩ := delZ_s4_k1_setup G z hrest S hzS hS1 f hf hno
  exact delZ_s4_k1_traceable_3_11_aux G hConn z u huz_ne (hnotuz u hSu) hrest hdz
    C0 C1 hz0 hz1 hu0 hu1 hdisj hpart hno01 hcard h3 h11 hC0_min hC1_min hLs hkern

/-- **Socket `hE1_notuz_rest` on the `(11, 3)` cell** (`n = 16`, fibres swapped, carries
`Ls G < 8` and `K11Kernel`). -/
theorem delZ_s4_k1_traceable_113 (G : SimpleGraph V) [DecidableRel G.Adj]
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
    (hkern : K11Kernel.{u})
    (h11 : (delZ_s4_cutFiber z S f (0 : Fin 2)).card = 11)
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
  exact delZ_s4_k1_traceable_3_11_aux G hConn z u huz_ne (hnotuz u hSu) hrest hdz
    C1 C0 hz1 hz0 hu1 hu0 hdisj.symm hpart' hno01' hcard' h3 h11 hC1_min hC0_min hLs hkern

#print axioms WOWII190.K11Kernel_of_CDS
#print axioms WOWII190.K11CDS_dom2
#print axioms WOWII190.K11CDS_of_far
#print axioms WOWII190.K11CDS_far_deg6
#print axioms WOWII190.K11CDS_deg_ge6
#print axioms WOWII190.K11CDS_of_far_rem
#print axioms WOWII190.k1_11_dom5
#print axioms WOWII190.k1_11_dom6
#print axioms WOWII190.k1_11_dom7
#print axioms WOWII190.delZ_s4_k1_traceable_3_11_aux
#print axioms WOWII190.delZ_s4_k1_traceable_311
#print axioms WOWII190.delZ_s4_k1_traceable_113

end WOWII190
