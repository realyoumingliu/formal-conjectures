import WOWII190.R38_S4_K1_NotUZ16

/-!
# `R38_S4_K1_NotUZ17.lean` -- `Far3W_rem` proved; `Far3W`, `K10CDS`, `K10Kernel` completed

Session 11.  Continues `R38_S4_K1_NotUZ16.lean`.

`Far3W_rem` (the remaining obligation of `NotUZ16`) is proved here by a case
analysis on `|D| ∈ {1,2,3,4}` where `D = Z \ R` is the set of `Z`-vertices with
no `N`-neighbour (`|Z| = 6`, `|R| = 6 - |D|`, `R = {w ∈ Z : ∃ u ∈ N, u ~ w}`).
The combinatorial rules were verified exhaustively on the abstract `Fin 6` model
(`_w/out/R38_190/s4/_p310ck.py`, 219924 orbits, 0 failures).

Deliverables: `Far3W_rem_proved`, `Far3W_proved`, `K10CDS_proved`,
`K10Kernel_proved` (0 sorry, no custom axioms, no `native_decide`).
-/

set_option linter.unusedVariables false

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

universe u

/-! ### Basic helpers (re-proved; the `NotUZ16` ones are private) -/

private lemma n17_nmem {W : Type*} [Fintype W] (H : SimpleGraph W) (a : W) (x : W) :
    x ∈ Finset.univ.filter (fun y : W => H.Adj a y) ↔ H.Adj a x := by simp

private lemma n17_ncard {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (a : W) (hdeg : H.degree a = 3) :
    (Finset.univ.filter (fun y : W => H.Adj a y)).card = 3 := by
  have h : (Finset.univ.filter (fun y : W => H.Adj a y)) = H.neighborFinset a := by
    ext y; simp [H.mem_neighborFinset]
  rw [h, H.card_neighborFinset_eq_degree, hdeg]

private lemma n17_zmem {W : Type*} [Fintype W] (H : SimpleGraph W) (a : W) (x : W) :
    x ∈ Finset.univ \ insert a (Finset.univ.filter (fun y : W => H.Adj a y)) ↔
      x ≠ a ∧ ¬ H.Adj a x := by
  constructor
  · intro h
    rw [Finset.mem_sdiff] at h
    obtain ⟨-, h2⟩ := h
    rw [Finset.mem_insert] at h2
    push_neg at h2
    exact ⟨h2.1, fun hc => h2.2 (by simp [hc])⟩
  · rintro ⟨h1, h2⟩
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ x, ?_⟩
    intro hmem
    rw [Finset.mem_insert] at hmem
    rcases hmem with h | h
    · exact h1 h
    · exact h2 (by simpa using h)

private lemma n17_zcard {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hcard : Fintype.card W = 10)
    (a : W) (hdeg : H.degree a = 3) :
    (Finset.univ \ insert a (Finset.univ.filter (fun y : W => H.Adj a y))).card = 6 := by
  have haN : a ∉ Finset.univ.filter (fun y : W => H.Adj a y) := by
    simp
  have h2 : (insert a (Finset.univ.filter (fun y : W => H.Adj a y))).card = 4 := by
    rw [Finset.card_insert_of_notMem haN, n17_ncard H a hdeg]
  have hsub : insert a (Finset.univ.filter (fun y : W => H.Adj a y)) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hcs := Finset.card_sdiff_of_subset hsub
  rw [hcs, Finset.card_univ, hcard, h2]

private lemma n17_walk_cross {W : Type*} (H : SimpleGraph W) (S : Finset W) :
    ∀ {s z : W} (p : H.Walk s z), s ∈ S → z ∉ S → ∃ u ∈ S, ∃ v ∉ S, H.Adj u v := by
  intro s z p
  induction p with
  | nil => intro hs hz; exact absurd hs hz
  | @cons u v w hadj rest ih =>
      intro hu hw
      by_cases hv : v ∈ S
      · exact ih hv hw
      · exact ⟨u, hu, v, hv, hadj⟩

private lemma n17_exists_cross {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (hconn : H.Connected) (S : Finset W)
    (hS : S.Nonempty) (hz : ∃ z : W, z ∉ S) :
    ∃ u ∈ S, ∃ v ∉ S, H.Adj u v := by
  obtain ⟨s, hs⟩ := hS
  obtain ⟨z, hz'⟩ := hz
  obtain ⟨p⟩ := hconn.1 s z
  exact n17_walk_cross H S p hs hz'

/-! ### The witness predicate and its assembly helpers -/

/-- The conclusion of `Far3W` / `Far3W_rem` for a witness set `T`. -/
private def WT {W : Type*} [DecidableEq W] (H : SimpleGraph W) (a : W) (T : Finset W) : Prop :=
  T.card ≤ 4 ∧ (∀ x ∈ T, ReachIn H (insert a T) x a) ∧
    (∀ x : W, x = a ∨ H.Adj a x ∨ x ∈ T ∨ ∃ t ∈ T, H.Adj x t)

private lemma WT_hD {W : Type*} [DecidableEq W] (H : SimpleGraph W) (a : W)
    (N Z T : Finset W)
    (nmem : ∀ x : W, x ∈ N ↔ H.Adj a x)
    (hsplitZ : ∀ x : W, x = a ∨ x ∈ N ∨ x ∈ Z)
    (hcov : ∀ x ∈ Z, x ∈ T ∨ ∃ t ∈ T, H.Adj x t) :
    ∀ x : W, x = a ∨ H.Adj a x ∨ x ∈ T ∨ ∃ t ∈ T, H.Adj x t := by
  intro x
  rcases hsplitZ x with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ((nmem x).mp h))
  · rcases hcov x h with hT | ⟨t, ht, hxt⟩
    · exact Or.inr (Or.inr (Or.inl hT))
    · exact Or.inr (Or.inr (Or.inr ⟨t, ht, hxt⟩))

private lemma rIn_u_a {W : Type*} [DecidableEq W] (H : SimpleGraph W) (a : W) (T : Finset W)
    {u : W} (hu : u ∈ T) (hau : H.Adj a u) : ReachIn H (insert a T) u a :=
  rIn_step H (insert a T) (Finset.mem_insert_of_mem hu) (Finset.mem_insert_self a T) hau.symm

private lemma rIn_xu_a {W : Type*} [DecidableEq W] (H : SimpleGraph W) (a : W) (T : Finset W)
    {x u : W} (hx : x ∈ T) (hu : u ∈ T) (hxu : H.Adj x u) (hau : H.Adj a u) :
    ReachIn H (insert a T) x a :=
  rIn_trans H (insert a T)
    (rIn_step H (insert a T) (Finset.mem_insert_of_mem hx) (Finset.mem_insert_of_mem hu) hxu)
    (rIn_u_a H a T hu hau)

private lemma rIn_xyu_a {W : Type*} [DecidableEq W] (H : SimpleGraph W) (a : W) (T : Finset W)
    {x y u : W} (hx : x ∈ T) (hy : y ∈ T) (hu : u ∈ T) (hxy : H.Adj x y) (hyu : H.Adj y u)
    (hau : H.Adj a u) : ReachIn H (insert a T) x a :=
  rIn_trans H (insert a T)
    (rIn_step H (insert a T) (Finset.mem_insert_of_mem hx) (Finset.mem_insert_of_mem hy) hxy)
    (rIn_xu_a H a T hy hu hyu hau)

private lemma rIn_4 {W : Type*} [DecidableEq W] (H : SimpleGraph W) (a : W) (T : Finset W)
    {x1 x2 x3 u : W} (h1 : x1 ∈ T) (h2 : x2 ∈ T) (h3 : x3 ∈ T) (hu : u ∈ T)
    (e1 : H.Adj x1 x2) (e2 : H.Adj x2 x3) (e3 : H.Adj x3 u) (hau : H.Adj a u) :
    ReachIn H (insert a T) x1 a :=
  rIn_trans H (insert a T)
    (rIn_step H (insert a T) (Finset.mem_insert_of_mem h1) (Finset.mem_insert_of_mem h2) e1)
    (rIn_xyu_a H a T h2 h3 hu e2 e3 hau)

private lemma card4_le {W : Type*} [DecidableEq W] (a b c d : W) :
    ({a, b, c, d} : Finset W).card ≤ 4 := by
  have h1 : ({a, b, c, d} : Finset W).card ≤ ({b, c, d} : Finset W).card + 1 :=
    Finset.card_insert_le a _
  have h2 : ({b, c, d} : Finset W).card ≤ ({c, d} : Finset W).card + 1 :=
    Finset.card_insert_le b _
  have h3 : ({c, d} : Finset W).card ≤ ({d} : Finset W).card + 1 := Finset.card_insert_le c _
  have h4 : ({d} : Finset W).card = 1 := Finset.card_singleton d
  omega

private lemma card_insert2_le {W : Type*} [DecidableEq W] (a b : W) (S : Finset W) :
    (insert a (insert b S)).card ≤ S.card + 2 := by
  have h1 := Finset.card_insert_le a (insert b S)
  have h2 := Finset.card_insert_le b S
  omega

private lemma card_insert1_le {W : Type*} [DecidableEq W] (a : W) (S : Finset W) :
    (insert a S).card ≤ S.card + 1 :=
  Finset.card_insert_le a S

/-- Auto-cover: a `Z`-vertex with `≥ 3` `Z`-neighbours is adjacent to every 3-subset of `Z`
it does not belong to. -/
private lemma auto3 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (Z T : Finset W)
    (hZ : Z.card = 6) (hTZ : T ⊆ Z) (hTc : T.card = 3)
    (x : W) (hxZ : x ∈ Z) (hxT : x ∉ T)
    (hdx : 3 ≤ (H.neighborFinset x ∩ Z).card) :
    ∃ t ∈ T, H.Adj x t := by
  by_contra hcon
  push_neg at hcon
  have hsub : H.neighborFinset x ∩ Z ⊆ (Z \ T).erase x := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy
    have hxy : H.Adj x y := (H.mem_neighborFinset x y).mp hy1
    have hyT : y ∉ T := fun h => hcon y h hxy
    have hyx : y ≠ x := fun h => by rw [h] at hxy; exact H.loopless.irrefl x hxy
    exact Finset.mem_erase.mpr ⟨hyx, Finset.mem_sdiff.mpr ⟨hy2, hyT⟩⟩
  have h1 : (Z \ T).card = 3 := by
    have h := Finset.card_sdiff_of_subset hTZ
    omega
  have h2 : ((Z \ T).erase x).card = 2 := by
    have hxZT : x ∈ Z \ T := Finset.mem_sdiff.mpr ⟨hxZ, hxT⟩
    rw [Finset.card_erase_of_mem hxZT, h1]
  have hle := Finset.card_le_card hsub
  omega

/-- Two 2-subsets of a 3-set intersect. -/
private lemma inter_nonempty_of {W : Type*} [DecidableEq W] {A B S : Finset W}
    (hA : A ⊆ S) (hB : B ⊆ S) (hS : S.card = 3) (hAc : 2 ≤ A.card) (hBc : 2 ≤ B.card) :
    (A ∩ B).Nonempty := by
  have h1 : (A ∪ B).card ≤ 3 := by
    have h := Finset.card_le_card (Finset.union_subset hA hB)
    omega
  have h2 : (A ∪ B).card + (A ∩ B).card = A.card + B.card :=
    Finset.card_union_add_card_inter A B
  exact Finset.card_pos.mp (by omega : 0 < (A ∩ B).card)

/-! ### Neighbourhood bounds in `Z` via `A_x = N(x) ∩ R` -/

private lemma nbZ_sub {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (Z Rf D : Finset W)
    (hZD : ∀ x : W, x ∈ Z → x ∈ Rf ∨ x ∈ D)
    (i j k : W) (hD : ∀ x : W, x ∈ D → x = i ∨ x = j ∨ x = k) :
    H.neighborFinset i ∩ Z ⊆ insert j (insert k (H.neighborFinset i ∩ Rf)) := by
  intro y hy
  obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy
  have hiy : H.Adj i y := (H.mem_neighborFinset i y).mp hy1
  rcases hZD y hy2 with hyR | hyD
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_inter.mpr ⟨hy1, hyR⟩))
  · rcases hD y hyD with h | h | h
    · rw [h] at hiy; exact absurd hiy (H.loopless.irrefl i)
    · rw [h]; exact Finset.mem_insert_self j _
    · rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self k _)

private lemma nbZ_sub' {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (Z Rf D : Finset W)
    (hZD : ∀ x : W, x ∈ Z → x ∈ Rf ∨ x ∈ D)
    (i j k : W) (hD : ∀ x : W, x ∈ D → x = i ∨ x = j ∨ x = k) (hij : ¬ H.Adj i j) :
    H.neighborFinset i ∩ Z ⊆ insert k (H.neighborFinset i ∩ Rf) := by
  intro y hy
  obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy
  have hiy : H.Adj i y := (H.mem_neighborFinset i y).mp hy1
  rcases hZD y hy2 with hyR | hyD
  · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hy1, hyR⟩)
  · rcases hD y hyD with h | h | h
    · rw [h] at hiy; exact absurd hiy (H.loopless.irrefl i)
    · rw [h] at hiy; exact absurd hiy hij
    · rw [h]; exact Finset.mem_insert_self k _

/-! ### Assembly lemmas for the witness shapes -/

/-- Rule 2 shape: `T = N ∪ {r}` where `r ∈ R` is adjacent to all of `D`. -/
private lemma rule2_T {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (a : W) (N Z Rf D : Finset W)
    (nmem : ∀ x : W, x ∈ N ↔ H.Adj a x)
    (rfm : ∀ x : W, x ∈ Rf ↔ x ∈ Z ∧ ∃ u ∈ N, H.Adj u x)
    (hNcard : N.card = 3)
    (hsplitZ : ∀ x : W, x = a ∨ x ∈ N ∨ x ∈ Z)
    (hZD : ∀ x : W, x ∈ Z → x ∈ Rf ∨ x ∈ D)
    (r : W) (hrR : r ∈ Rf) (hdR : ∀ d : W, d ∈ D → H.Adj r d) :
    ∃ T : Finset W, WT H a T := by
  classical
  obtain ⟨u, huN, hur⟩ := (rfm r).mp hrR |>.2
  let T : Finset W := insert r N
  have huT : u ∈ T := Finset.mem_insert_of_mem huN
  have hrT : r ∈ T := Finset.mem_insert_self r N
  refine ⟨T, ?_, ?_, ?_⟩
  · have hc := Finset.card_insert_le r N
    exact le_trans hc (by omega)
  · intro x hx
    rcases Finset.mem_insert.mp hx with h | hxN
    · rw [h]
      exact rIn_xu_a H a T hrT huT hur.symm ((nmem u).mp huN)
    · exact rIn_u_a H a T (Finset.mem_insert_of_mem hxN) ((nmem x).mp hxN)
  · refine WT_hD H a N Z T nmem hsplitZ ?_
    intro x hxZ
    rcases hZD x hxZ with hxR | hxD
    · obtain ⟨u', hu'N, hu'x⟩ := (rfm x).mp hxR |>.2
      exact Or.inr ⟨u', Finset.mem_insert_of_mem hu'N, hu'x.symm⟩
    · exact Or.inr ⟨r, hrT, (hdR x hxD).symm⟩

/-- Rule 1 shape: `T = {u, x, y, y'}` where `x ∈ D` is adjacent to all of `R`
and `y, y' ∈ R` are distinct. -/
private lemma rule1_T {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (a : W) (N Z Rf D : Finset W)
    (nmem : ∀ x : W, x ∈ N ↔ H.Adj a x)
    (rfm : ∀ x : W, x ∈ Rf ↔ x ∈ Z ∧ ∃ u ∈ N, H.Adj u x)
    (dm : ∀ x : W, x ∈ D ↔ x ∈ Z ∧ ∀ u ∈ N, ¬ H.Adj u x)
    (hNcard : N.card = 3) (hZcard : Z.card = 6)
    (hsplitZ : ∀ x : W, x = a ∨ x ∈ N ∨ x ∈ Z)
    (hZD : ∀ x : W, x ∈ Z → x ∈ Rf ∨ x ∈ D)
    (hDR : ∀ x : W, x ∈ D → x ∉ Rf)
    (hDdeg : ∀ w : W, w ∈ D → 3 ≤ (H.neighborFinset w ∩ Z).card)
    (hRf2 : 2 ≤ Rf.card)
    (x : W) (hxD : x ∈ D) (hxR : ∀ r : W, r ∈ Rf → H.Adj x r) :
    ∃ T : Finset W, WT H a T := by
  classical
  have hxZ : x ∈ Z := ((dm x).mp hxD).1
  obtain ⟨y, hyR, y2, hy2R, hyne⟩ := Finset.one_lt_card.mp (by omega : 1 < Rf.card)
  obtain ⟨u, huN, huy⟩ := (rfm y).mp hyR |>.2
  have hxyn : H.Adj x y := hxR y hyR
  have hxy2 : H.Adj x y2 := hxR y2 hy2R
  have hT2c : ({x, y, y2} : Finset W).card = 3 := by
    rw [Finset.card_eq_three]
    refine ⟨x, y, y2, ?_, ?_, hyne, rfl⟩
    · intro h
      exact hDR y (h ▸ hxD) hyR
    · intro h
      exact hDR y2 (h ▸ hxD) hy2R
  have hT2Z : ({x, y, y2} : Finset W) ⊆ Z := by
    intro z hz
    have hz' : z = x ∨ z = y ∨ z = y2 := by simpa using hz
    rcases hz' with h | h | h
    · rw [h]; exact hxZ
    · rw [h]; exact ((rfm y).mp hyR).1
    · rw [h]; exact ((rfm y2).mp hy2R).1
  let T : Finset W := {u, x, y, y2}
  have huT : u ∈ T := by simp [T]
  have hxT : x ∈ T := by simp [T]
  have hyT : y ∈ T := by simp [T]
  have hy2T : y2 ∈ T := by simp [T]
  have hsub : ({x, y, y2} : Finset W) ⊆ T := by
    intro z hz
    have hz' : z = x ∨ z = y ∨ z = y2 := by simpa using hz
    rcases hz' with h | h | h
    · rw [h]; exact hxT
    · rw [h]; exact hyT
    · rw [h]; exact hy2T
  have haul : H.Adj a u := (nmem u).mp huN
  refine ⟨T, ?_, ?_, ?_⟩
  · exact card4_le u x y y2
  · intro z hz
    have hz' : z = u ∨ z = x ∨ z = y ∨ z = y2 := by simpa [T] using hz
    rcases hz' with h | h | h | h
    · rw [h]; exact rIn_u_a H a T huT haul
    · rw [h]
      exact rIn_xyu_a H a T hxT hyT huT hxyn huy.symm haul
    · rw [h]
      exact rIn_xu_a H a T hyT huT huy.symm haul
    · rw [h]
      exact rIn_4 H a T (x1 := y2) (x2 := x) (x3 := y) (u := u)
        hy2T hxT hyT huT hxy2.symm hxyn huy.symm haul
  · refine WT_hD H a N Z T nmem hsplitZ ?_
    intro z hzZ
    rcases hZD z hzZ with hzR | hzD
    · refine Or.inr ⟨x, hxT, ?_⟩
      exact (hxR z hzR).symm
    · by_cases hzx : z = x
      · exact Or.inl (by rw [hzx]; exact hxT)
      · have hzT2 : z ∉ ({x, y, y2} : Finset W) := by
          intro hzT
          have hz' : z = x ∨ z = y ∨ z = y2 := by simpa using hzT
          rcases hz' with h | h | h
          · exact hzx h
          · exact hDR y (by rw [h] at hzD; exact hzD) hyR
          · exact hDR y2 (by rw [h] at hzD; exact hzD) hy2R
        obtain ⟨t, ht, hzt⟩ :=
          auto3 H Z _ hZcard hT2Z hT2c z ((dm z).mp hzD).1 hzT2 (hDdeg z hzD)
        exact Or.inr ⟨t, hsub ht, hzt⟩

/-- Rule 3 shape: `T = {u, d, d', y}` where `d ~ d'` in `D`, `u ~ y`, `y ∈ R`
adjacent to `d` or `d'`, and `R` is covered. -/
private lemma rule3_T {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (a : W) (N Z Rf D : Finset W)
    (nmem : ∀ x : W, x ∈ N ↔ H.Adj a x)
    (rfm : ∀ x : W, x ∈ Rf ↔ x ∈ Z ∧ ∃ u ∈ N, H.Adj u x)
    (dm : ∀ x : W, x ∈ D ↔ x ∈ Z ∧ ∀ u ∈ N, ¬ H.Adj u x)
    (hZcard : Z.card = 6)
    (hsplitZ : ∀ x : W, x = a ∨ x ∈ N ∨ x ∈ Z)
    (hZD : ∀ x : W, x ∈ Z → x ∈ Rf ∨ x ∈ D)
    (hDR : ∀ x : W, x ∈ D → x ∉ Rf)
    (hDdeg : ∀ w : W, w ∈ D → 3 ≤ (H.neighborFinset w ∩ Z).card)
    (d d' y u : W) (hdD : d ∈ D) (hd'D : d' ∈ D) (hyR : y ∈ Rf)
    (huN : u ∈ N) (huy : H.Adj y u) (hdd' : H.Adj d d')
    (hyd : H.Adj y d ∨ H.Adj y d')
    (hcov : ∀ x ∈ Rf, H.Adj u x ∨ H.Adj x d ∨ H.Adj x d' ∨ x = y ∨ H.Adj x y) :
    ∃ T : Finset W, WT H a T := by
  classical
  have hdZ : d ∈ Z := ((dm d).mp hdD).1
  have hd'Z : d' ∈ Z := ((dm d').mp hd'D).1
  have hyZ : y ∈ Z := ((rfm y).mp hyR).1
  have hdd : d ≠ d' := fun h => by
    rw [h] at hdd'
    exact H.loopless.irrefl d' hdd'
  have hT2c : ({d, d', y} : Finset W).card = 3 := by
    rw [Finset.card_eq_three]
    refine ⟨d, d', y, hdd, ?_, ?_, rfl⟩
    · intro h
      exact hDR y (h ▸ hdD) hyR
    · intro h
      exact hDR y (h ▸ hd'D) hyR
  have hT2Z : ({d, d', y} : Finset W) ⊆ Z := by
    intro z hz
    have hz' : z = d ∨ z = d' ∨ z = y := by simpa using hz
    rcases hz' with h | h | h
    · rw [h]; exact hdZ
    · rw [h]; exact hd'Z
    · rw [h]; exact hyZ
  let T : Finset W := {u, d, d', y}
  have huT : u ∈ T := by simp [T]
  have hdT : d ∈ T := by simp [T]
  have hd'T : d' ∈ T := by simp [T]
  have hyT : y ∈ T := by simp [T]
  have hsub : ({d, d', y} : Finset W) ⊆ T := by
    intro z hz
    have hz' : z = d ∨ z = d' ∨ z = y := by simpa using hz
    rcases hz' with h | h | h
    · rw [h]; exact hdT
    · rw [h]; exact hd'T
    · rw [h]; exact hyT
  have haul : H.Adj a u := (nmem u).mp huN
  refine ⟨T, ?_, ?_, ?_⟩
  · exact card4_le u d d' y
  · intro z hz
    have hz' : z = u ∨ z = d ∨ z = d' ∨ z = y := by simpa [T] using hz
    rcases hz' with h | h | h | h
    · rw [h]; exact rIn_u_a H a T huT haul
    · rw [h]
      rcases hyd with h' | h'
      · exact rIn_xyu_a H a T hdT hyT huT h'.symm huy haul
      · exact rIn_4 H a T (x1 := d) (x2 := d') (x3 := y) (u := u)
          hdT hd'T hyT huT hdd' h'.symm huy haul
    · rw [h]
      rcases hyd with h' | h'
      · exact rIn_4 H a T (x1 := d') (x2 := d) (x3 := y) (u := u)
          hd'T hdT hyT huT hdd'.symm h'.symm huy haul
      · exact rIn_xyu_a H a T hd'T hyT huT h'.symm huy haul
    · rw [h]
      exact rIn_xu_a H a T hyT huT huy haul
  · refine WT_hD H a N Z T nmem hsplitZ ?_
    intro z hzZ
    rcases hZD z hzZ with hzR | hzD
    · rcases hcov z hzR with h | h | h | h | h
      · exact Or.inr ⟨u, huT, h.symm⟩
      · exact Or.inr ⟨d, hdT, h⟩
      · exact Or.inr ⟨d', hd'T, h⟩
      · exact Or.inl (by rw [h]; exact hyT)
      · exact Or.inr ⟨y, hyT, h⟩
    · by_cases hzd : z = d
      · exact Or.inl (by rw [hzd]; exact hdT)
      · by_cases hzd' : z = d'
        · exact Or.inl (by rw [hzd']; exact hd'T)
        · have hzT2 : z ∉ ({d, d', y} : Finset W) := by
            intro hzT
            have hz' : z = d ∨ z = d' ∨ z = y := by simpa using hzT
            rcases hz' with h | h | h
            · exact hzd h
            · exact hzd' h
            · exact hDR z hzD (by rw [h]; exact hyR)
          obtain ⟨t, ht, hzt⟩ :=
            auto3 H Z _ hZcard hT2Z hT2c z ((dm z).mp hzD).1 hzT2 (hDdeg z hzD)
          exact Or.inr ⟨t, hsub ht, hzt⟩

/-! ### Case `|D| = 1` -/

private lemma case_D1 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (a : W) (N Z Rf D : Finset W)
    (nmem : ∀ x : W, x ∈ N ↔ H.Adj a x)
    (rfm : ∀ x : W, x ∈ Rf ↔ x ∈ Z ∧ ∃ u ∈ N, H.Adj u x)
    (hNcard : N.card = 3)
    (hsplitZ : ∀ x : W, x = a ∨ x ∈ N ∨ x ∈ Z)
    (hZD : ∀ x : W, x ∈ Z → x ∈ Rf ∨ x ∈ D)
    (hDcard : D.card = 1)
    (hcross : ∃ d ∈ D, ∃ r ∈ Rf, H.Adj d r) :
    ∃ T : Finset W, WT H a T := by
  classical
  obtain ⟨d, hdD, r, hrR, hdr⟩ := hcross
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hDcard
  have hdw : d = w := by rw [hw] at hdD; simpa using hdD
  have hDeq : D = {d} := by rw [hw, ← hdw]
  refine rule2_T H a N Z Rf D nmem rfm hNcard hsplitZ hZD r hrR ?_
  intro x hx
  have hxd : x = d := by rw [hDeq] at hx; simpa using hx
  rw [hxd]
  exact hdr.symm

/-! ### Case `|D| = 4` (`|R| = 2`) -/

private lemma case_D4 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (a : W) (N Z Rf D : Finset W)
    (nmem : ∀ x : W, x ∈ N ↔ H.Adj a x)
    (rfm : ∀ x : W, x ∈ Rf ↔ x ∈ Z ∧ ∃ u ∈ N, H.Adj u x)
    (dm : ∀ x : W, x ∈ D ↔ x ∈ Z ∧ ∀ u ∈ N, ¬ H.Adj u x)
    (hNcard : N.card = 3) (hZcard : Z.card = 6)
    (hsplitZ : ∀ x : W, x = a ∨ x ∈ N ∨ x ∈ Z)
    (hZD : ∀ x : W, x ∈ Z → x ∈ Rf ∨ x ∈ D)
    (hDR : ∀ x : W, x ∈ D → x ∉ Rf)
    (hDdeg : ∀ w : W, w ∈ D → 3 ≤ (H.neighborFinset w ∩ Z).card)
    (hdegZ : ∀ w : W, w ∈ Z →
      3 ≤ (H.neighborFinset w ∩ Z).card + (H.neighborFinset w ∩ N).card)
    (hRfcard : Rf.card = 2)
    (hDcard : D.card = 4)
    (hcross : ∃ d ∈ D, ∃ r ∈ Rf, H.Adj d r) :
    ∃ T : Finset W, WT H a T := by
  classical
  obtain ⟨r1, r2, hr12, hRfeq⟩ := Finset.card_eq_two.mp hRfcard
  have hr1R : r1 ∈ Rf := by rw [hRfeq]; simp
  have hr2R : r2 ∈ Rf := by rw [hRfeq]; simp
  have hr1Z : r1 ∈ Z := ((rfm r1).mp hr1R).1
  have hr2Z : r2 ∈ Z := ((rfm r2).mp hr2R).1
  by_cases hboth : ∃ u ∈ N, ∀ r ∈ Rf, H.Adj u r
  · -- `T = {u, r1, r2, d}`
    obtain ⟨u, huN, hur⟩ := hboth
    obtain ⟨d, hdD, r, hrR, hdr⟩ := hcross
    have hdZ : d ∈ Z := ((dm d).mp hdD).1
    have hdR2 : r = r1 ∨ r = r2 := by rw [hRfeq] at hrR; simpa using hrR
    have hT2c : ({r1, r2, d} : Finset W).card = 3 := by
      rw [Finset.card_eq_three]
      refine ⟨r1, r2, d, hr12, ?_, ?_, rfl⟩
      · intro h
        exact hDR d hdD (h ▸ hr1R)
      · intro h
        exact hDR d hdD (h ▸ hr2R)
    have hT2Z : ({r1, r2, d} : Finset W) ⊆ Z := by
      intro z hz
      have hz' : z = r1 ∨ z = r2 ∨ z = d := by simpa using hz
      rcases hz' with h | h | h
      · rw [h]; exact hr1Z
      · rw [h]; exact hr2Z
      · rw [h]; exact hdZ
    let T : Finset W := {u, r1, r2, d}
    have huT : u ∈ T := by simp [T]
    have hr1T : r1 ∈ T := by simp [T]
    have hr2T : r2 ∈ T := by simp [T]
    have hdT : d ∈ T := by simp [T]
    have hrT : r ∈ T := by
      rcases hdR2 with h | h
      · rw [h]; exact hr1T
      · rw [h]; exact hr2T
    have hsub : ({r1, r2, d} : Finset W) ⊆ T := by
      intro z hz
      have hz' : z = r1 ∨ z = r2 ∨ z = d := by simpa using hz
      rcases hz' with h | h | h
      · rw [h]; exact hr1T
      · rw [h]; exact hr2T
      · rw [h]; exact hdT
    have haul : H.Adj a u := (nmem u).mp huN
    refine ⟨T, ?_, ?_, ?_⟩
    · exact card4_le u r1 r2 d
    · intro z hz
      have hz' : z = u ∨ z = r1 ∨ z = r2 ∨ z = d := by simpa [T] using hz
      rcases hz' with h | h | h | h
      · rw [h]; exact rIn_u_a H a T huT haul
      · rw [h]
        exact rIn_xu_a H a T hr1T huT (hur r1 hr1R).symm haul
      · rw [h]
        exact rIn_xu_a H a T hr2T huT (hur r2 hr2R).symm haul
      · rw [h]
        exact rIn_xyu_a H a T hdT hrT huT hdr (hur r hrR).symm haul
    · refine WT_hD H a N Z T nmem hsplitZ ?_
      intro z hzZ
      rcases hZD z hzZ with hzR | hzD
      · rw [hRfeq] at hzR
        have hz12 : z = r1 ∨ z = r2 := by simpa using hzR
        rcases hz12 with h | h
        · exact Or.inl (by rw [h]; exact hr1T)
        · exact Or.inl (by rw [h]; exact hr2T)
      · by_cases hzd : z = d
        · exact Or.inl (by rw [hzd]; exact hdT)
        · have hzT2 : z ∉ ({r1, r2, d} : Finset W) := by
            intro hzT
            have hz' : z = r1 ∨ z = r2 ∨ z = d := by simpa using hzT
            rcases hz' with h | h | h
            · exact hDR z hzD (by rw [h]; exact hr1R)
            · exact hDR z hzD (by rw [h]; exact hr2R)
            · exact hzd h
          obtain ⟨t, ht, hzt⟩ :=
            auto3 H Z _ hZcard hT2Z hT2c z ((dm z).mp hzD).1 hzT2 (hDdeg z hzD)
          exact Or.inr ⟨t, hsub ht, hzt⟩
  · -- no `u ∈ N` sees both `r1` and `r2`
    push_neg at hboth
    let S : W → Finset W := fun w => N.filter (fun u => H.Adj u w)
    have hSsub : ∀ w : W, S w ⊆ N := fun w => Finset.filter_subset _ _
    have hSe : ∀ w : W, (H.neighborFinset w ∩ N).card = (S w).card := by
      intro w
      congr 1
      ext u
      simp only [Finset.mem_inter, Finset.mem_filter, S]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h2, ((H.mem_neighborFinset w u).mp h1).symm⟩
      · rintro ⟨h1, h2⟩
        exact ⟨(H.mem_neighborFinset w u).mpr h2.symm, h1⟩
    have hS1ne : (S r1).Nonempty := by
      obtain ⟨u, huN, hur⟩ := (rfm r1).mp hr1R |>.2
      exact ⟨u, Finset.mem_filter.mpr ⟨huN, hur⟩⟩
    have hS2ne : (S r2).Nonempty := by
      obtain ⟨u, huN, hur⟩ := (rfm r2).mp hr2R |>.2
      exact ⟨u, Finset.mem_filter.mpr ⟨huN, hur⟩⟩
    have hSsum : (S r1).card + (S r2).card ≤ 3 := by
      have hle : (S r1 ∪ S r2).card ≤ 3 := by
        have h := Finset.card_le_card (Finset.union_subset (hSsub r1) (hSsub r2))
        omega
      have hadd := Finset.card_union_add_card_inter (S r1) (S r2)
      have hinter : S r1 ∩ S r2 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro u hu
        obtain ⟨hu1, hu2⟩ := Finset.mem_inter.mp hu
        rw [Finset.mem_filter] at hu1 hu2
        obtain ⟨r', hr'R, hr'⟩ := hboth u hu1.1
        rw [hRfeq] at hr'R
        have hr'12 : r' = r1 ∨ r' = r2 := by simpa using hr'R
        rcases hr'12 with h | h
        · rw [h] at hr'; exact hr' hu1.2
        · rw [h] at hr'; exact hr' hu2.2
      rw [hinter, Finset.card_empty] at hadd
      omega
    have hS1pos : 1 ≤ (S r1).card := Finset.card_pos.mpr hS1ne
    have hS2pos : 1 ≤ (S r2).card := Finset.card_pos.mpr hS2ne
    have key : ∀ r s : W, r ∈ Rf → s ∈ Rf → r ≠ s → (S s).card = 1 →
        (S s).card ≤ (S r).card → ∃ T : Finset W, WT H a T := by
      intro r s hrR hsR hrs hs1 hsr
      have hrZ : r ∈ Z := ((rfm r).mp hrR).1
      have hsZ : s ∈ Z := ((rfm s).mp hsR).1
      have hmem12 : ∀ z : W, z ∈ Rf → z = r1 ∨ z = r2 := by
        intro z hz; have h := hz; rw [hRfeq] at h; simpa using h
      have hr12' : r = r1 ∨ r = r2 := hmem12 r hrR
      have hs12' : s = r1 ∨ s = r2 := hmem12 s hsR
      have hrs_pair : ∀ z : W, z ∈ Rf → z = r ∨ z = s := by
        intro z hz
        rcases hmem12 z hz with h | h <;> rcases hr12' with hr | hr <;>
          rcases hs12' with hs | hs
        · left; rw [h, hr]
        · left; rw [h, hr]
        · right; rw [h, hs]
        · exact absurd (hr.trans hs.symm) hrs
        · exact absurd (hr.trans hs.symm) hrs
        · right; rw [h, hs]
        · left; rw [h, hr]
        · left; rw [h, hr]
      have hdisj_rs : Disjoint (S r) (S s) := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        rw [Finset.mem_filter] at hu1 hu2
        obtain ⟨r', hr'R, hr'⟩ := hboth u hu1.1
        rcases hrs_pair r' hr'R with h | h
        · rw [h] at hr'; exact hr' hu1.2
        · rw [h] at hr'; exact hr' hu2.2
      have hdegs : 3 ≤ (H.neighborFinset s ∩ Z).card + (S s).card := by
        rw [← hSe s]; exact hdegZ s hsZ
      have hdegr : 3 ≤ (H.neighborFinset r ∩ Z).card + (S r).card := by
        rw [← hSe r]; exact hdegZ r hrZ
      have hdegs2 : 2 ≤ (H.neighborFinset s ∩ Z).card := by omega
      have hSr2 : (S r).card ≤ 2 := by
        have hsum' : (S r).card + (S s).card ≤ 3 := by
          rcases hr12' with h | h <;> rcases hs12' with h2 | h2
          · exact absurd (h.trans h2.symm) hrs
          · rw [h, h2]; exact hSsum
          · rw [h, h2]; rw [add_comm]; exact hSsum
          · exact absurd (h.trans h2.symm) hrs
        omega
      by_cases hrs_adj : H.Adj r s
      · -- `r ~ s` : `T = {u, r, s, y}`
        have hr_in : r ∈ H.neighborFinset s ∩ Z :=
          Finset.mem_inter.mpr ⟨(H.mem_neighborFinset s r).mpr hrs_adj.symm, hrZ⟩
        have hpos : ((H.neighborFinset s ∩ Z).erase r).card =
            (H.neighborFinset s ∩ Z).card - 1 :=
          Finset.card_erase_of_mem hr_in
        have hex : ((H.neighborFinset s ∩ Z).erase r).Nonempty := by
          rw [← Finset.card_pos, hpos]; omega
        obtain ⟨y, hy⟩ := hex
        obtain ⟨hyr, hyin⟩ := Finset.mem_erase.mp hy
        have hyZ : y ∈ Z := (Finset.mem_inter.mp hyin).2
        have hsy : H.Adj s y := (H.mem_neighborFinset s y).mp (Finset.mem_inter.mp hyin).1
        have hys : y ≠ s := fun h => by rw [h] at hsy; exact H.loopless.irrefl s hsy
        obtain ⟨u, huN, hur⟩ := (rfm r).mp hrR |>.2
        have huSr : u ∈ S r := Finset.mem_filter.mpr ⟨huN, hur⟩
        have huns : ¬ H.Adj u s := by
          intro hus
          have huSs : u ∈ S s := Finset.mem_filter.mpr ⟨huN, hus⟩
          have huint : u ∈ S r ∩ S s := Finset.mem_inter.mpr ⟨huSr, huSs⟩
          rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj_rs] at huint
          exact Finset.notMem_empty u huint
        have haul : H.Adj a u := (nmem u).mp huN
        have hc1 : H.Adj r u := hur.symm
        have hc2 : H.Adj s r := hrs_adj.symm
        have hc3 : H.Adj y s := hsy.symm
        have hT2c : ({r, s, y} : Finset W).card = 3 := by
          rw [Finset.card_eq_three]
          refine ⟨r, s, y, hrs, ?_, ?_, rfl⟩
          · intro h; exact hyr h.symm
          · intro h; exact hys h.symm
        have hT2Z : ({r, s, y} : Finset W) ⊆ Z := by
          intro z hz
          have hz' : z = r ∨ z = s ∨ z = y := by simpa using hz
          rcases hz' with h | h | h
          · rw [h]; exact hrZ
          · rw [h]; exact hsZ
          · rw [h]; exact hyZ
        let T : Finset W := {u, r, s, y}
        have huT : u ∈ T := by simp [T]
        have hrT : r ∈ T := by simp [T]
        have hsT : s ∈ T := by simp [T]
        have hyT : y ∈ T := by simp [T]
        have hsub : ({r, s, y} : Finset W) ⊆ T := by
          intro z hz
          have hz' : z = r ∨ z = s ∨ z = y := by simpa using hz
          rcases hz' with h | h | h
          · rw [h]; exact hrT
          · rw [h]; exact hsT
          · rw [h]; exact hyT
        refine ⟨T, ?_, ?_, ?_⟩
        · exact card4_le u r s y
        · intro z hz
          have hz' : z = u ∨ z = r ∨ z = s ∨ z = y := by simpa [T] using hz
          rcases hz' with h | h | h | h
          · rw [h]; exact rIn_u_a H a T huT haul
          · rw [h]; exact rIn_xu_a H a T hrT huT hc1 haul
          · rw [h]; exact rIn_xyu_a H a T hsT hrT huT hc2 hc1 haul
          · rw [h]
            exact rIn_4 H a T (x1 := y) (x2 := s) (x3 := r) (u := u)
              hyT hsT hrT huT hc3 hc2 hc1 haul
        · refine WT_hD H a N Z T nmem hsplitZ ?_
          intro z hzZ
          rcases hZD z hzZ with hzR | hzD
          · rcases hrs_pair z hzR with h | h
            · exact Or.inl (by rw [h]; exact hrT)
            · exact Or.inl (by rw [h]; exact hsT)
          · by_cases hzr : z = r
            · exact Or.inl (by rw [hzr]; exact hrT)
            · by_cases hzs : z = s
              · exact Or.inl (by rw [hzs]; exact hsT)
              · by_cases hzy : z = y
                · exact Or.inl (by rw [hzy]; exact hyT)
                · have hzT2 : z ∉ ({r, s, y} : Finset W) := by
                    intro hzT
                    have hz' : z = r ∨ z = s ∨ z = y := by simpa using hzT
                    rcases hz' with h | h | h
                    · exact hzr h
                    · exact hzs h
                    · exact hzy h
                  obtain ⟨t, ht, hzt⟩ :=
                    auto3 H Z _ hZcard hT2Z hT2c z ((dm z).mp hzD).1 hzT2 (hDdeg z hzD)
                  exact Or.inr ⟨t, hsub ht, hzt⟩
      · -- `r ≁ s`
        have hne : 0 < (H.neighborFinset r ∩ Z).card := by omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hne
        obtain ⟨hx1, hxZ⟩ := Finset.mem_inter.mp hx
        have hrx : H.Adj r x := (H.mem_neighborFinset r x).mp hx1
        have hxr : H.Adj x r := hrx.symm
        have hxs : x ≠ s := fun h => by rw [h] at hrx; exact hrs_adj hrx
        have hxr' : x ≠ r := fun h => by rw [h] at hrx; exact H.loopless.irrefl r hrx
        have hxD : x ∈ D := by
          rcases hZD x hxZ with hxR | hxD
          · exfalso
            rcases hrs_pair x hxR with h | h
            · exact hxr' h
            · exact hxs h
          · exact hxD
        by_cases hsx : H.Adj s x
        · -- `s ~ x` : `T = {u, r, x, s}`
          obtain ⟨u, huN, hur⟩ := (rfm r).mp hrR |>.2
          have haul : H.Adj a u := (nmem u).mp huN
          have hc1 : H.Adj r u := hur.symm
          have hT2c : ({r, x, s} : Finset W).card = 3 := by
            rw [Finset.card_eq_three]
            refine ⟨r, x, s, ?_, hrs, hxs, rfl⟩
            intro h; exact hxr' h.symm
          have hT2Z : ({r, x, s} : Finset W) ⊆ Z := by
            intro z hz
            have hz' : z = r ∨ z = x ∨ z = s := by simpa using hz
            rcases hz' with h | h | h
            · rw [h]; exact hrZ
            · rw [h]; exact hxZ
            · rw [h]; exact hsZ
          let T : Finset W := {u, r, x, s}
          have huT : u ∈ T := by simp [T]
          have hrT : r ∈ T := by simp [T]
          have hxT : x ∈ T := by simp [T]
          have hsT : s ∈ T := by simp [T]
          have hsub : ({r, x, s} : Finset W) ⊆ T := by
            intro z hz
            have hz' : z = r ∨ z = x ∨ z = s := by simpa using hz
            rcases hz' with h | h | h
            · rw [h]; exact hrT
            · rw [h]; exact hxT
            · rw [h]; exact hsT
          refine ⟨T, ?_, ?_, ?_⟩
          · exact card4_le u r x s
          · intro z hz
            have hz' : z = u ∨ z = r ∨ z = x ∨ z = s := by simpa [T] using hz
            rcases hz' with h | h | h | h
            · rw [h]; exact rIn_u_a H a T huT haul
            · rw [h]; exact rIn_xu_a H a T hrT huT hc1 haul
            · rw [h]; exact rIn_xyu_a H a T hxT hrT huT hxr hc1 haul
            · rw [h]
              exact rIn_4 H a T (x1 := s) (x2 := x) (x3 := r) (u := u)
                hsT hxT hrT huT hsx hxr hc1 haul
          · refine WT_hD H a N Z T nmem hsplitZ ?_
            intro z hzZ
            rcases hZD z hzZ with hzR | hzD
            · rcases hrs_pair z hzR with h | h
              · exact Or.inl (by rw [h]; exact hrT)
              · exact Or.inl (by rw [h]; exact hsT)
            · by_cases hzr : z = r
              · exact Or.inl (by rw [hzr]; exact hrT)
              · by_cases hzx : z = x
                · exact Or.inl (by rw [hzx]; exact hxT)
                · by_cases hzs : z = s
                  · exact Or.inl (by rw [hzs]; exact hsT)
                  · have hzT2 : z ∉ ({r, x, s} : Finset W) := by
                      intro hzT
                      have hz' : z = r ∨ z = x ∨ z = s := by simpa using hzT
                      rcases hz' with h | h | h
                      · exact hzr h
                      · exact hzx h
                      · exact hzs h
                    obtain ⟨t, ht, hzt⟩ :=
                      auto3 H Z _ hZcard hT2Z hT2c z ((dm z).mp hzD).1 hzT2 (hDdeg z hzD)
                    exact Or.inr ⟨t, hsub ht, hzt⟩
        · -- `s ≁ x`
          obtain ⟨u, huN, hur⟩ := (rfm r).mp hrR |>.2
          have haul : H.Adj a u := (nmem u).mp huN
          have hc1 : H.Adj r u := hur.symm
          have hxnb : 2 ≤ (H.neighborFinset x ∩ D.erase x).card := by
            have hsub : H.neighborFinset x ∩ Z ⊆ insert r (H.neighborFinset x ∩ D.erase x) := by
              intro z hz
              obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
              have hxz : H.Adj x z := (H.mem_neighborFinset x z).mp hz1
              rcases hZD z hz2 with hzR | hzD
              · rcases hrs_pair z hzR with h | h
                · rw [h]; exact Finset.mem_insert_self r _
                · rw [h] at hxz; exact absurd hxz.symm hsx
              · have hzx : z ≠ x := fun h => by rw [h] at hxz; exact H.loopless.irrefl x hxz
                exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr
                  ⟨hz1, Finset.mem_erase.mpr ⟨hzx, hzD⟩⟩)
            have hle := Finset.card_le_card hsub
            have hc := Finset.card_insert_le r (H.neighborFinset x ∩ D.erase x)
            have hdx := hDdeg x hxD
            omega
          have hsnb : 2 ≤ (H.neighborFinset s ∩ D.erase x).card := by
            have hsub : H.neighborFinset s ∩ Z ⊆ H.neighborFinset s ∩ D.erase x := by
              intro z hz
              obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
              have hsz : H.Adj s z := (H.mem_neighborFinset s z).mp hz1
              rcases hZD z hz2 with hzR | hzD
              · rcases hrs_pair z hzR with h | h
                · rw [h] at hsz; exact absurd hsz.symm hrs_adj
                · rw [h] at hsz; exact absurd hsz (H.loopless.irrefl s)
              · have hzx : z ≠ x := fun h => by rw [h] at hsz; exact hsx hsz
                exact Finset.mem_inter.mpr ⟨hz1, Finset.mem_erase.mpr ⟨hzx, hzD⟩⟩
            have hle := Finset.card_le_card hsub
            have hds := hdegs2
            omega
          have hDxcard : (D.erase x).card = 3 := by
            rw [Finset.card_erase_of_mem hxD, hDcard]
          have hint := inter_nonempty_of (A := H.neighborFinset x ∩ D.erase x)
            (B := H.neighborFinset s ∩ D.erase x) (S := D.erase x)
            Finset.inter_subset_right Finset.inter_subset_right hDxcard hxnb hsnb
          obtain ⟨y, hy⟩ := hint
          obtain ⟨hyx, hys⟩ := Finset.mem_inter.mp hy
          obtain ⟨hyx1, hyDx⟩ := Finset.mem_inter.mp hyx
          obtain ⟨hys1, -⟩ := Finset.mem_inter.mp hys
          have hyD : y ∈ D := (Finset.mem_erase.mp hyDx).2
          have hyx' : y ≠ x := (Finset.mem_erase.mp hyDx).1
          have hxy : H.Adj x y := (H.mem_neighborFinset x y).mp hyx1
          have hsy : H.Adj s y := (H.mem_neighborFinset s y).mp hys1
          have hT2c : ({r, x, y} : Finset W).card = 3 := by
            rw [Finset.card_eq_three]
            refine ⟨r, x, y, ?_, ?_, ?_, rfl⟩
            · intro h; exact hxr' h.symm
            · intro h; exact hDR y hyD (h ▸ hrR)
            · intro h; exact hyx' h.symm
          have hT2Z : ({r, x, y} : Finset W) ⊆ Z := by
            intro z hz
            have hz' : z = r ∨ z = x ∨ z = y := by simpa using hz
            rcases hz' with h | h | h
            · rw [h]; exact hrZ
            · rw [h]; exact hxZ
            · rw [h]; exact ((dm y).mp hyD).1
          let T : Finset W := {u, r, x, y}
          have huT : u ∈ T := by simp [T]
          have hrT : r ∈ T := by simp [T]
          have hxT : x ∈ T := by simp [T]
          have hyT : y ∈ T := by simp [T]
          have hsub : ({r, x, y} : Finset W) ⊆ T := by
            intro z hz
            have hz' : z = r ∨ z = x ∨ z = y := by simpa using hz
            rcases hz' with h | h | h
            · rw [h]; exact hrT
            · rw [h]; exact hxT
            · rw [h]; exact hyT
          refine ⟨T, ?_, ?_, ?_⟩
          · exact card4_le u r x y
          · intro z hz
            have hz' : z = u ∨ z = r ∨ z = x ∨ z = y := by simpa [T] using hz
            rcases hz' with h | h | h | h
            · rw [h]; exact rIn_u_a H a T huT haul
            · rw [h]; exact rIn_xu_a H a T hrT huT hc1 haul
            · rw [h]; exact rIn_xyu_a H a T hxT hrT huT hxr hc1 haul
            · rw [h]
              exact rIn_4 H a T (x1 := y) (x2 := x) (x3 := r) (u := u)
                hyT hxT hrT huT hxy.symm hxr hc1 haul
          · refine WT_hD H a N Z T nmem hsplitZ ?_
            intro z hzZ
            rcases hZD z hzZ with hzR | hzD
            · rcases hrs_pair z hzR with h | h
              · exact Or.inl (by rw [h]; exact hrT)
              · exact Or.inr ⟨y, hyT, by rw [h]; exact hsy⟩
            · by_cases hzr : z = r
              · exact Or.inl (by rw [hzr]; exact hrT)
              · by_cases hzx : z = x
                · exact Or.inl (by rw [hzx]; exact hxT)
                · by_cases hzy : z = y
                  · exact Or.inl (by rw [hzy]; exact hyT)
                  · have hzT2 : z ∉ ({r, x, y} : Finset W) := by
                      intro hzT
                      have hz' : z = r ∨ z = x ∨ z = y := by simpa using hzT
                      rcases hz' with h | h | h
                      · exact hzr h
                      · exact hzx h
                      · exact hzy h
                    obtain ⟨t, ht, hzt⟩ :=
                      auto3 H Z _ hZcard hT2Z hT2c z ((dm z).mp hzD).1 hzT2 (hDdeg z hzD)
                    exact Or.inr ⟨t, hsub ht, hzt⟩
    rcases (show (S r1).card = 1 ∨ (S r2).card = 1 by omega) with h1 | h1
    · exact key r2 r1 hr2R hr1R (Ne.symm hr12) h1 (by omega)
    · exact key r1 r2 hr1R hr2R hr12 h1 (by omega)

/-! ### Case `|D| = 2` and `|D| = 3` -/

private lemma case_D2 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (a : W) (N Z Rf D : Finset W)
    (nmem : ∀ x : W, x ∈ N ↔ H.Adj a x)
    (rfm : ∀ x : W, x ∈ Rf ↔ x ∈ Z ∧ ∃ u ∈ N, H.Adj u x)
    (dm : ∀ x : W, x ∈ D ↔ x ∈ Z ∧ ∀ u ∈ N, ¬ H.Adj u x)
    (hNcard : N.card = 3)
    (hsplitZ : ∀ x : W, x = a ∨ x ∈ N ∨ x ∈ Z)
    (hZD : ∀ x : W, x ∈ Z → x ∈ Rf ∨ x ∈ D)
    (hDR : ∀ x : W, x ∈ D → x ∉ Rf)
    (hDdeg : ∀ w : W, w ∈ D → 3 ≤ (H.neighborFinset w ∩ Z).card)
    (hRfcard : Rf.card = 4)
    (hDcard : D.card = 2) :
    ∃ T : Finset W, WT H a T := by
  classical
  obtain ⟨d1, d2, hd12, hDeq⟩ := Finset.card_eq_two.mp hDcard
  have hd1D : d1 ∈ D := by rw [hDeq]; simp
  have hd2D : d2 ∈ D := by rw [hDeq]; simp
  let A1 : Finset W := H.neighborFinset d1 ∩ Rf
  let A2 : Finset W := H.neighborFinset d2 ∩ Rf
  have hA1R : A1 ⊆ Rf := Finset.inter_subset_right
  have hA2R : A2 ⊆ Rf := Finset.inter_subset_right
  have hA1mem : ∀ x : W, x ∈ A1 ↔ H.Adj d1 x ∧ x ∈ Rf := by
    intro x; constructor
    · intro hx
      exact ⟨(H.mem_neighborFinset d1 x).mp (Finset.mem_inter.mp hx).1,
        (Finset.mem_inter.mp hx).2⟩
    · rintro ⟨h1, h2⟩
      exact Finset.mem_inter.mpr ⟨(H.mem_neighborFinset d1 x).mpr h1, h2⟩
  have hA2mem : ∀ x : W, x ∈ A2 ↔ H.Adj d2 x ∧ x ∈ Rf := by
    intro x; constructor
    · intro hx
      exact ⟨(H.mem_neighborFinset d2 x).mp (Finset.mem_inter.mp hx).1,
        (Finset.mem_inter.mp hx).2⟩
    · rintro ⟨h1, h2⟩
      exact Finset.mem_inter.mpr ⟨(H.mem_neighborFinset d2 x).mpr h1, h2⟩
  have hD12 : ∀ x : W, x ∈ D → x = d1 ∨ x = d2 := by
    intro x hx; rw [hDeq] at hx; simpa using hx
  have hA1ge2 : 2 ≤ A1.card := by
    have hsub : H.neighborFinset d1 ∩ Z ⊆ insert d2 A1 := by
      intro y hy
      obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy
      have hd1y : H.Adj d1 y := (H.mem_neighborFinset d1 y).mp hy1
      rcases hZD y hy2 with hyR | hyD
      · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hy1, hyR⟩)
      · rcases hD12 y hyD with h | h
        · rw [h] at hd1y; exact absurd hd1y (H.loopless.irrefl d1)
        · rw [h]; exact Finset.mem_insert_self d2 _
    have hle := Finset.card_le_card hsub
    have hc := Finset.card_insert_le d2 A1
    have hd := hDdeg d1 hd1D
    omega
  have hA2ge2 : 2 ≤ A2.card := by
    have hsub : H.neighborFinset d2 ∩ Z ⊆ insert d1 A2 := by
      intro y hy
      obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy
      have hd2y : H.Adj d2 y := (H.mem_neighborFinset d2 y).mp hy1
      rcases hZD y hy2 with hyR | hyD
      · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hy1, hyR⟩)
      · rcases hD12 y hyD with h | h
        · rw [h]; exact Finset.mem_insert_self d1 _
        · rw [h] at hd2y; exact absurd hd2y (H.loopless.irrefl d2)
    have hle := Finset.card_le_card hsub
    have hc := Finset.card_insert_le d1 A2
    have hd := hDdeg d2 hd2D
    omega
  have hrule2 : ∀ r : W, r ∈ A1 ∩ A2 → ∃ T : Finset W, WT H a T := by
    intro r hr
    have hr1 : r ∈ A1 := (Finset.mem_inter.mp hr).1
    have hr2 : r ∈ A2 := (Finset.mem_inter.mp hr).2
    refine rule2_T H a N Z Rf D nmem rfm hNcard hsplitZ hZD r (hA1R hr1) ?_
    intro d hd
    rcases hD12 d hd with h | h
    · rw [h]; exact ((hA1mem r).mp hr1).1.symm
    · rw [h]; exact ((hA2mem r).mp hr2).1.symm
  by_cases h12 : H.Adj d1 d2
  · by_cases hinter : (A1 ∩ A2).Nonempty
    · obtain ⟨r, hr⟩ := hinter
      exact hrule2 r hr
    · have hinter0 : A1 ∩ A2 = ∅ := by
        rw [← Finset.not_nonempty_iff_eq_empty]; exact hinter
      have hadd := Finset.card_union_add_card_inter A1 A2
      rw [hinter0, Finset.card_empty] at hadd
      have hunion : A1 ∪ A2 = Rf := by
        have hsub : A1 ∪ A2 ⊆ Rf := Finset.union_subset hA1R hA2R
        have hcard : 4 ≤ (A1 ∪ A2).card := by omega
        exact Finset.eq_of_subset_of_card_le hsub (by omega : Rf.card ≤ (A1 ∪ A2).card)
      obtain ⟨c, hcA1⟩ := Finset.card_pos.mp (by omega : 0 < A1.card)
      have hcR : c ∈ Rf := hA1R hcA1
      have hd1c : H.Adj d1 c := ((hA1mem c).mp hcA1).1
      obtain ⟨u, huN, huc⟩ := (rfm c).mp hcR |>.2
      have haul : H.Adj a u := (nmem u).mp huN
      have hc2 : H.Adj c u := huc.symm
      have hcov : ∀ z ∈ Rf, H.Adj z d1 ∨ H.Adj z d2 := by
        intro z hz
        have hzU : z ∈ A1 ∪ A2 := by rw [hunion]; exact hz
        rcases Finset.mem_union.mp hzU with h | h
        · exact Or.inl ((hA1mem z).mp h).1.symm
        · exact Or.inr ((hA2mem z).mp h).1.symm
      let T : Finset W := {u, c, d1, d2}
      have huT : u ∈ T := by simp [T]
      have hcT : c ∈ T := by simp [T]
      have hd1T : d1 ∈ T := by simp [T]
      have hd2T : d2 ∈ T := by simp [T]
      refine ⟨T, ?_, ?_, ?_⟩
      · exact card4_le u c d1 d2
      · intro z hz
        have hz' : z = u ∨ z = c ∨ z = d1 ∨ z = d2 := by simpa [T] using hz
        rcases hz' with h | h | h | h
        · rw [h]; exact rIn_u_a H a T huT haul
        · rw [h]; exact rIn_xu_a H a T hcT huT hc2 haul
        · rw [h]; exact rIn_xyu_a H a T hd1T hcT huT hd1c hc2 haul
        · rw [h]
          exact rIn_4 H a T (x1 := d2) (x2 := d1) (x3 := c) (u := u)
            hd2T hd1T hcT huT h12.symm hd1c hc2 haul
      · refine WT_hD H a N Z T nmem hsplitZ ?_
        intro z hzZ
        rcases hZD z hzZ with hzR | hzD
        · rcases hcov z hzR with h | h
          · exact Or.inr ⟨d1, hd1T, h⟩
          · exact Or.inr ⟨d2, hd2T, h⟩
        · rcases hD12 z hzD with h | h
          · exact Or.inl (by rw [h]; exact hd1T)
          · exact Or.inl (by rw [h]; exact hd2T)
  · -- `d1 ≁ d2`
    have hA1ge3 : 3 ≤ A1.card := by
      have hsub : H.neighborFinset d1 ∩ Z ⊆ A1 := by
        intro y hy
        obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy
        have hd1y : H.Adj d1 y := (H.mem_neighborFinset d1 y).mp hy1
        rcases hZD y hy2 with hyR | hyD
        · exact Finset.mem_inter.mpr ⟨hy1, hyR⟩
        · rcases hD12 y hyD with h | h
          · rw [h] at hd1y; exact absurd hd1y (H.loopless.irrefl d1)
          · rw [h] at hd1y; exact absurd hd1y h12
      have hle := Finset.card_le_card hsub
      have hd := hDdeg d1 hd1D
      omega
    have hA2ge3 : 3 ≤ A2.card := by
      have hsub : H.neighborFinset d2 ∩ Z ⊆ A2 := by
        intro y hy
        obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy
        have hd2y : H.Adj d2 y := (H.mem_neighborFinset d2 y).mp hy1
        rcases hZD y hy2 with hyR | hyD
        · exact Finset.mem_inter.mpr ⟨hy1, hyR⟩
        · rcases hD12 y hyD with h | h
          · rw [h] at hd2y; exact absurd hd2y.symm h12
          · rw [h] at hd2y; exact absurd hd2y (H.loopless.irrefl d2)
      have hle := Finset.card_le_card hsub
      have hd := hDdeg d2 hd2D
      omega
    have hinter : (A1 ∩ A2).Nonempty := by
      have h1 : (A1 ∪ A2).card ≤ 4 := by
        have h := Finset.card_le_card (Finset.union_subset hA1R hA2R)
        omega
      have h2 := Finset.card_union_add_card_inter A1 A2
      exact Finset.card_pos.mp (by omega : 0 < (A1 ∩ A2).card)
    obtain ⟨r, hr⟩ := hinter
    exact hrule2 r hr

private lemma case_D3 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (a : W) (N Z Rf D : Finset W)
    (nmem : ∀ x : W, x ∈ N ↔ H.Adj a x)
    (zmem : ∀ x : W, x ∈ Z ↔ x ≠ a ∧ ¬ H.Adj a x)
    (rfm : ∀ x : W, x ∈ Rf ↔ x ∈ Z ∧ ∃ u ∈ N, H.Adj u x)
    (dm : ∀ x : W, x ∈ D ↔ x ∈ Z ∧ ∀ u ∈ N, ¬ H.Adj u x)
    (hmin : ∀ x : W, 3 ≤ H.degree x)
    (hNcard : N.card = 3) (hZcard : Z.card = 6)
    (hsplitZ : ∀ x : W, x = a ∨ x ∈ N ∨ x ∈ Z)
    (hZD : ∀ x : W, x ∈ Z → x ∈ Rf ∨ x ∈ D)
    (hDR : ∀ x : W, x ∈ D → x ∉ Rf)
    (hDdeg : ∀ w : W, w ∈ D → 3 ≤ (H.neighborFinset w ∩ Z).card)
    (hdegZ : ∀ w : W, w ∈ Z →
      3 ≤ (H.neighborFinset w ∩ Z).card + (H.neighborFinset w ∩ N).card)
    (hRfcard : Rf.card = 3)
    (hDcard : D.card = 3) :
    ∃ T : Finset W, WT H a T := by
  classical
  obtain ⟨d1, d2, d3, h12, h13, h23, hDeq⟩ := Finset.card_eq_three.mp hDcard
  have hd1D : d1 ∈ D := by rw [hDeq]; simp
  have hd2D : d2 ∈ D := by rw [hDeq]; simp
  have hd3D : d3 ∈ D := by rw [hDeq]; simp
  let A1 : Finset W := H.neighborFinset d1 ∩ Rf
  let A2 : Finset W := H.neighborFinset d2 ∩ Rf
  let A3 : Finset W := H.neighborFinset d3 ∩ Rf
  have hA1R : A1 ⊆ Rf := Finset.inter_subset_right
  have hA2R : A2 ⊆ Rf := Finset.inter_subset_right
  have hA3R : A3 ⊆ Rf := Finset.inter_subset_right
  have hA1m : ∀ x : W, x ∈ A1 ↔ H.Adj d1 x ∧ x ∈ Rf := by
    intro x; constructor
    · intro hx
      exact ⟨(H.mem_neighborFinset d1 x).mp (Finset.mem_inter.mp hx).1,
        (Finset.mem_inter.mp hx).2⟩
    · rintro ⟨h1, h2⟩
      exact Finset.mem_inter.mpr ⟨(H.mem_neighborFinset d1 x).mpr h1, h2⟩
  have hA2m : ∀ x : W, x ∈ A2 ↔ H.Adj d2 x ∧ x ∈ Rf := by
    intro x; constructor
    · intro hx
      exact ⟨(H.mem_neighborFinset d2 x).mp (Finset.mem_inter.mp hx).1,
        (Finset.mem_inter.mp hx).2⟩
    · rintro ⟨h1, h2⟩
      exact Finset.mem_inter.mpr ⟨(H.mem_neighborFinset d2 x).mpr h1, h2⟩
  have hA3m : ∀ x : W, x ∈ A3 ↔ H.Adj d3 x ∧ x ∈ Rf := by
    intro x; constructor
    · intro hx
      exact ⟨(H.mem_neighborFinset d3 x).mp (Finset.mem_inter.mp hx).1,
        (Finset.mem_inter.mp hx).2⟩
    · rintro ⟨h1, h2⟩
      exact Finset.mem_inter.mpr ⟨(H.mem_neighborFinset d3 x).mpr h1, h2⟩
  have hD123 : ∀ x : W, x ∈ D → x = d1 ∨ x = d2 ∨ x = d3 := by
    intro x hx; rw [hDeq] at hx; simpa using hx
  have hD132 : ∀ x : W, x ∈ D → x = d1 ∨ x = d3 ∨ x = d2 := by
    intro x hx; rcases hD123 x hx with h | h | h <;> tauto
  have hD213 : ∀ x : W, x ∈ D → x = d2 ∨ x = d1 ∨ x = d3 := by
    intro x hx; rcases hD123 x hx with h | h | h <;> tauto
  have hD231 : ∀ x : W, x ∈ D → x = d2 ∨ x = d3 ∨ x = d1 := by
    intro x hx; rcases hD123 x hx with h | h | h <;> tauto
  have hD312 : ∀ x : W, x ∈ D → x = d3 ∨ x = d1 ∨ x = d2 := by
    intro x hx; rcases hD123 x hx with h | h | h <;> tauto
  have hD321 : ∀ x : W, x ∈ D → x = d3 ∨ x = d2 ∨ x = d1 := by
    intro x hx; rcases hD123 x hx with h | h | h <;> tauto
  have R1 : ∀ i : W, i ∈ D → (∀ r : W, r ∈ Rf → H.Adj i r) →
      ∃ T : Finset W, WT H a T := by
    intro i hi hir
    exact rule1_T H a N Z Rf D nmem rfm dm hNcard hZcard hsplitZ hZD hDR hDdeg
      (by omega : 2 ≤ Rf.card) i hi hir
  have R2 : ∀ r : W, r ∈ Rf → (∀ d : W, d ∈ D → H.Adj r d) →
      ∃ T : Finset W, WT H a T := by
    intro r hr hd
    exact rule2_T H a N Z Rf D nmem rfm hNcard hsplitZ hZD r hr hd
  have R3 : ∀ (d d' y u : W), d ∈ D → d' ∈ D → y ∈ Rf → u ∈ N → H.Adj y u →
      H.Adj d d' → (H.Adj y d ∨ H.Adj y d') →
      (∀ w ∈ Rf, H.Adj u w ∨ H.Adj w d ∨ H.Adj w d' ∨ w = y ∨ H.Adj w y) →
      ∃ T : Finset W, WT H a T := by
    intro d d' y u hd hd' hy hu hyu hdd' hyd hcov
    exact rule3_T H a N Z Rf D nmem rfm dm hZcard hsplitZ hZD hDR hDdeg d d' y u hd hd'
      hy hu hyu hdd' hyd hcov
  have hle2 : ∀ A : Finset W, A ⊆ Rf → A ≠ Rf → A.card ≤ 2 := by
    intro A hAR hne
    by_contra h
    push_neg at h
    have h3 : A.card = 3 := by
      have := Finset.card_le_card hAR; omega
    exact hne (Finset.eq_of_subset_of_card_le hAR (by omega))
  have hunion_alt : ∀ A B : Finset W, A ⊆ Rf → B ⊆ Rf → B.card = 2 →
      A ∪ B ≠ Rf → A ⊆ B := by
    intro A B hAR hBR hBc hne z hzA
    by_contra hzB
    have hsubA : insert z B ⊆ Rf := by
      intro w hw
      rcases Finset.mem_insert.mp hw with h | h
      · rw [h]; exact hAR hzA
      · exact hBR h
    have hc3 : (insert z B).card = 3 := by
      rw [Finset.card_insert_of_notMem hzB, hBc]
    have heq : insert z B = Rf :=
      Finset.eq_of_subset_of_card_le hsubA (by rw [hRfcard, hc3])
    apply hne
    apply Finset.Subset.antisymm (Finset.union_subset hAR hBR)
    rw [← heq]
    intro w hw
    rcases Finset.mem_insert.mp hw with h | h
    · rw [h]; exact Finset.mem_union_left B hzA
    · exact Finset.mem_union_right A h
  have hfull1 : ¬ H.Adj d1 d2 → ¬ H.Adj d1 d3 → A1 = Rf := by
    intro h12' h13'
    have hsub : H.neighborFinset d1 ∩ Z ⊆ A1 := by
      intro y hy
      obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy
      have hd1y : H.Adj d1 y := (H.mem_neighborFinset d1 y).mp hy1
      rcases hZD y hy2 with hyR | hyD
      · exact Finset.mem_inter.mpr ⟨hy1, hyR⟩
      · rcases hD123 y hyD with h | h | h
        · rw [h] at hd1y; exact absurd hd1y (H.loopless.irrefl d1)
        · rw [h] at hd1y; exact absurd hd1y h12'
        · rw [h] at hd1y; exact absurd hd1y h13'
    have hle := Finset.card_le_card hsub
    have hd := hDdeg d1 hd1D
    have hge : 3 ≤ A1.card := by omega
    exact Finset.eq_of_subset_of_card_le hA1R (by omega : Rf.card ≤ A1.card)
  have hfull2 : ¬ H.Adj d2 d1 → ¬ H.Adj d2 d3 → A2 = Rf := by
    intro h21 h23'
    have hsub : H.neighborFinset d2 ∩ Z ⊆ A2 := by
      intro y hy
      obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy
      have hd2y : H.Adj d2 y := (H.mem_neighborFinset d2 y).mp hy1
      rcases hZD y hy2 with hyR | hyD
      · exact Finset.mem_inter.mpr ⟨hy1, hyR⟩
      · rcases hD123 y hyD with h | h | h
        · rw [h] at hd2y; exact absurd hd2y h21
        · rw [h] at hd2y; exact absurd hd2y (H.loopless.irrefl d2)
        · rw [h] at hd2y; exact absurd hd2y h23'
    have hle := Finset.card_le_card hsub
    have hd := hDdeg d2 hd2D
    have hge : 3 ≤ A2.card := by omega
    exact Finset.eq_of_subset_of_card_le hA2R (by omega : Rf.card ≤ A2.card)
  have hfull3 : ¬ H.Adj d3 d1 → ¬ H.Adj d3 d2 → A3 = Rf := by
    intro h31 h32
    have hsub : H.neighborFinset d3 ∩ Z ⊆ A3 := by
      intro y hy
      obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy
      have hd3y : H.Adj d3 y := (H.mem_neighborFinset d3 y).mp hy1
      rcases hZD y hy2 with hyR | hyD
      · exact Finset.mem_inter.mpr ⟨hy1, hyR⟩
      · rcases hD123 y hyD with h | h | h
        · rw [h] at hd3y; exact absurd hd3y h31
        · rw [h] at hd3y; exact absurd hd3y h32
        · rw [h] at hd3y; exact absurd hd3y (H.loopless.irrefl d3)
    have hle := Finset.card_le_card hsub
    have hd := hDdeg d3 hd3D
    have hge : 3 ≤ A3.card := by omega
    exact Finset.eq_of_subset_of_card_le hA3R (by omega : Rf.card ≤ A3.card)
  -- generic path case (middle vertex `m`, other two `x`, `y`)
  have hpath : ∀ (m x y : W), m ∈ D → x ∈ D → y ∈ D →
      H.Adj m x → H.Adj m y → ¬ H.Adj x y →
      (∀ z : W, z ∈ D → z = m ∨ z = x ∨ z = y) →
      (∀ z : W, z ∈ D → z = x ∨ z = y ∨ z = m) →
      (∀ z : W, z ∈ D → z = y ∨ z = x ∨ z = m) →
      ∃ T : Finset W, WT H a T := by
    intro m x y hm hx hy hmx hmy hxy hDm hDx hDy
    let Am : Finset W := H.neighborFinset m ∩ Rf
    let Ax : Finset W := H.neighborFinset x ∩ Rf
    let Ay : Finset W := H.neighborFinset y ∩ Rf
    have hAmR : Am ⊆ Rf := Finset.inter_subset_right
    have hAxR : Ax ⊆ Rf := Finset.inter_subset_right
    have hAyR : Ay ⊆ Rf := Finset.inter_subset_right
    have hAmm : ∀ z : W, z ∈ Am ↔ H.Adj m z ∧ z ∈ Rf := by
      intro z; constructor
      · intro hz
        exact ⟨(H.mem_neighborFinset m z).mp (Finset.mem_inter.mp hz).1,
          (Finset.mem_inter.mp hz).2⟩
      · rintro ⟨h1, h2⟩
        exact Finset.mem_inter.mpr ⟨(H.mem_neighborFinset m z).mpr h1, h2⟩
    have hAxm : ∀ z : W, z ∈ Ax ↔ H.Adj x z ∧ z ∈ Rf := by
      intro z; constructor
      · intro hz
        exact ⟨(H.mem_neighborFinset x z).mp (Finset.mem_inter.mp hz).1,
          (Finset.mem_inter.mp hz).2⟩
      · rintro ⟨h1, h2⟩
        exact Finset.mem_inter.mpr ⟨(H.mem_neighborFinset x z).mpr h1, h2⟩
    have hAym : ∀ z : W, z ∈ Ay ↔ H.Adj y z ∧ z ∈ Rf := by
      intro z; constructor
      · intro hz
        exact ⟨(H.mem_neighborFinset y z).mp (Finset.mem_inter.mp hz).1,
          (Finset.mem_inter.mp hz).2⟩
      · rintro ⟨h1, h2⟩
        exact Finset.mem_inter.mpr ⟨(H.mem_neighborFinset y z).mpr h1, h2⟩
    have hAmge1 : 1 ≤ Am.card := by
      have hle : (H.neighborFinset m ∩ Z).card ≤ (insert x (insert y Am)).card :=
        Finset.card_le_card (nbZ_sub H Z Rf D hZD m x y hDm)
      have hc : (insert x (insert y Am)).card ≤ Am.card + 2 := card_insert2_le x y Am
      have hd := hDdeg m hm
      omega
    have hAxge2 : 2 ≤ Ax.card := by
      have hle : (H.neighborFinset x ∩ Z).card ≤ (insert m Ax).card :=
        Finset.card_le_card (nbZ_sub' H Z Rf D hZD x y m hDx hxy)
      have hc : (insert m Ax).card ≤ Ax.card + 1 := card_insert1_le m Ax
      have hd := hDdeg x hx
      omega
    have hAyge2 : 2 ≤ Ay.card := by
      have hle : (H.neighborFinset y ∩ Z).card ≤ (insert m Ay).card :=
        Finset.card_le_card (nbZ_sub' H Z Rf D hZD y x m hDy (fun h => hxy h.symm))
      have hc : (insert m Ay).card ≤ Ay.card + 1 := card_insert1_le m Ay
      have hd := hDdeg y hy
      omega
    by_cases hAmRf : Am = Rf
    · exact R1 m hm (fun r hr => ((hAmm r).mp (by rw [hAmRf]; exact hr)).1)
    · by_cases hAxRf : Ax = Rf
      · exact R1 x hx (fun r hr => ((hAxm r).mp (by rw [hAxRf]; exact hr)).1)
      · by_cases hAyRf : Ay = Rf
        · exact R1 y hy (fun r hr => ((hAym r).mp (by rw [hAyRf]; exact hr)).1)
        · have hAxle : Ax.card ≤ 2 := hle2 Ax hAxR hAxRf
          have hAyle : Ay.card ≤ 2 := hle2 Ay hAyR hAyRf
          by_cases hU : Am ∪ Ax = Rf
          · obtain ⟨z, hzAm⟩ := Finset.card_pos.mp (by omega : 0 < Am.card)
            obtain ⟨u, huN, huz⟩ := (rfm z).mp (hAmR hzAm) |>.2
            refine R3 m x z u hm hx (hAmR hzAm) huN huz.symm hmx
              (Or.inl ((hAmm z).mp hzAm).1.symm) ?_
            intro w hw
            have hwU : w ∈ Am ∪ Ax := by rw [hU]; exact hw
            rcases Finset.mem_union.mp hwU with h | h
            · exact Or.inr (Or.inl ((hAmm w).mp h).1.symm)
            · exact Or.inr (Or.inr (Or.inl ((hAxm w).mp h).1.symm))
          · by_cases hU2 : Am ∪ Ay = Rf
            · obtain ⟨z, hzAm⟩ := Finset.card_pos.mp (by omega : 0 < Am.card)
              obtain ⟨u, huN, huz⟩ := (rfm z).mp (hAmR hzAm) |>.2
              refine R3 m y z u hm hy (hAmR hzAm) huN huz.symm hmy
                (Or.inl ((hAmm z).mp hzAm).1.symm) ?_
              intro w hw
              have hwU : w ∈ Am ∪ Ay := by rw [hU2]; exact hw
              rcases Finset.mem_union.mp hwU with h | h
              · exact Or.inr (Or.inl ((hAmm w).mp h).1.symm)
              · exact Or.inr (Or.inr (Or.inl ((hAym w).mp h).1.symm))
            · have hsx : Am ⊆ Ax := hunion_alt Am Ax hAmR hAxR (by omega : Ax.card = 2) hU
              have hsy : Am ⊆ Ay := hunion_alt Am Ay hAmR hAyR (by omega : Ay.card = 2) hU2
              obtain ⟨z, hzAm⟩ := Finset.card_pos.mp (by omega : 0 < Am.card)
              refine R2 z (hAmR hzAm) ?_
              intro d hd
              rcases hDm d hd with h | h | h
              · rw [h]; exact ((hAmm z).mp hzAm).1.symm
              · rw [h]; exact ((hAxm z).mp (hsx hzAm)).1.symm
              · rw [h]; exact ((hAym z).mp (hsy hzAm)).1.symm
  -- triangle case
  have htri : H.Adj d1 d2 → H.Adj d1 d3 → H.Adj d2 d3 → ∃ T : Finset W, WT H a T := by
    intro he12 he13 he23
    have hA1ge1 : 1 ≤ A1.card := by
      have hle : (H.neighborFinset d1 ∩ Z).card ≤ (insert d2 (insert d3 A1)).card :=
        Finset.card_le_card (nbZ_sub H Z Rf D hZD d1 d2 d3 hD123)
      have hc : (insert d2 (insert d3 A1)).card ≤ A1.card + 2 := card_insert2_le d2 d3 A1
      have hd := hDdeg d1 hd1D
      omega
    have hA2ge1 : 1 ≤ A2.card := by
      have hle : (H.neighborFinset d2 ∩ Z).card ≤ (insert d1 (insert d3 A2)).card :=
        Finset.card_le_card (nbZ_sub H Z Rf D hZD d2 d1 d3 hD213)
      have hc : (insert d1 (insert d3 A2)).card ≤ A2.card + 2 := card_insert2_le d1 d3 A2
      have hd := hDdeg d2 hd2D
      omega
    have hA3ge1 : 1 ≤ A3.card := by
      have hle : (H.neighborFinset d3 ∩ Z).card ≤ (insert d1 (insert d2 A3)).card :=
        Finset.card_le_card (nbZ_sub H Z Rf D hZD d3 d1 d2 hD312)
      have hc : (insert d1 (insert d2 A3)).card ≤ A3.card + 2 := card_insert2_le d1 d2 A3
      have hd := hDdeg d3 hd3D
      omega
    by_cases h1Rf : A1 = Rf
    · exact R1 d1 hd1D (fun r hr => ((hA1m r).mp (by rw [h1Rf]; exact hr)).1)
    · by_cases h2Rf : A2 = Rf
      · exact R1 d2 hd2D (fun r hr => ((hA2m r).mp (by rw [h2Rf]; exact hr)).1)
      · by_cases h3Rf : A3 = Rf
        · exact R1 d3 hd3D (fun r hr => ((hA3m r).mp (by rw [h3Rf]; exact hr)).1)
        · have h1le : A1.card ≤ 2 := hle2 A1 hA1R h1Rf
          have h2le : A2.card ≤ 2 := hle2 A2 hA2R h2Rf
          have h3le : A3.card ≤ 2 := hle2 A3 hA3R h3Rf
          by_cases hint : (A1 ∩ A2 ∩ A3).Nonempty
          · obtain ⟨r, hr⟩ := hint
            have hr12 : r ∈ A1 ∩ A2 := (Finset.mem_inter.mp hr).1
            have hr1 : r ∈ A1 := (Finset.mem_inter.mp hr12).1
            have hr2 : r ∈ A2 := (Finset.mem_inter.mp hr12).2
            have hr3 : r ∈ A3 := (Finset.mem_inter.mp hr).2
            refine R2 r (hA1R hr1) ?_
            intro d hd
            rcases hD123 d hd with h | h | h
            · rw [h]; exact ((hA1m r).mp hr1).1.symm
            · rw [h]; exact ((hA2m r).mp hr2).1.symm
            · rw [h]; exact ((hA3m r).mp hr3).1.symm
          · have hint0 : A1 ∩ A2 ∩ A3 = ∅ := by
              rw [← Finset.not_nonempty_iff_eq_empty]; exact hint
            by_cases hU12 : A1 ∪ A2 = Rf
            · obtain ⟨y, hyA1⟩ := Finset.card_pos.mp (by omega : 0 < A1.card)
              obtain ⟨u, huN, huy⟩ := (rfm y).mp (hA1R hyA1) |>.2
              refine R3 d1 d2 y u hd1D hd2D (hA1R hyA1) huN huy.symm he12
                (Or.inl ((hA1m y).mp hyA1).1.symm) ?_
              intro w hw
              have hwU : w ∈ A1 ∪ A2 := by rw [hU12]; exact hw
              rcases Finset.mem_union.mp hwU with h | h
              · exact Or.inr (Or.inl ((hA1m w).mp h).1.symm)
              · exact Or.inr (Or.inr (Or.inl ((hA2m w).mp h).1.symm))
            · by_cases hU13 : A1 ∪ A3 = Rf
              · obtain ⟨y, hyA1⟩ := Finset.card_pos.mp (by omega : 0 < A1.card)
                obtain ⟨u, huN, huy⟩ := (rfm y).mp (hA1R hyA1) |>.2
                refine R3 d1 d3 y u hd1D hd3D (hA1R hyA1) huN huy.symm he13
                  (Or.inl ((hA1m y).mp hyA1).1.symm) ?_
                intro w hw
                have hwU : w ∈ A1 ∪ A3 := by rw [hU13]; exact hw
                rcases Finset.mem_union.mp hwU with h | h
                · exact Or.inr (Or.inl ((hA1m w).mp h).1.symm)
                · exact Or.inr (Or.inr (Or.inl ((hA3m w).mp h).1.symm))
              · by_cases hU23 : A2 ∪ A3 = Rf
                · obtain ⟨y, hyA2⟩ := Finset.card_pos.mp (by omega : 0 < A2.card)
                  obtain ⟨u, huN, huy⟩ := (rfm y).mp (hA2R hyA2) |>.2
                  refine R3 d2 d3 y u hd2D hd3D (hA2R hyA2) huN huy.symm he23
                    (Or.inl ((hA2m y).mp hyA2).1.symm) ?_
                  intro w hw
                  have hwU : w ∈ A2 ∪ A3 := by rw [hU23]; exact hw
                  rcases Finset.mem_union.mp hwU with h | h
                  · exact Or.inr (Or.inl ((hA2m w).mp h).1.symm)
                  · exact Or.inr (Or.inr (Or.inl ((hA3m w).mp h).1.symm))
                · -- all three pairwise unions are proper subsets of `Rf`
                  have hrc_of : ∀ α β : W, α ∈ Rf → β ∈ Rf → α ≠ β →
                      ∃ rc : W, rc ∈ Rf ∧ rc ≠ α ∧ rc ≠ β ∧
                        ∀ z ∈ Rf, z = α ∨ z = β ∨ z = rc := by
                    intro α β hα hβ hαβ
                    have hsub2 : ({α, β} : Finset W) ⊆ Rf := by
                      intro z hz
                      have hz' : z = α ∨ z = β := by simpa using hz
                      rcases hz' with h | h
                      · rw [h]; exact hα
                      · rw [h]; exact hβ
                    have hcard2 : ({α, β} : Finset W).card = 2 := Finset.card_pair hαβ
                    have hpos : 0 < (Rf \ {α, β}).card := by
                      have hcs := Finset.card_sdiff_of_subset hsub2
                      omega
                    obtain ⟨rc, hrc⟩ := Finset.card_pos.mp hpos
                    obtain ⟨hrcR, hrcnot⟩ := Finset.mem_sdiff.mp hrc
                    have hrcα : rc ≠ α := by
                      intro h; apply hrcnot
                      have : rc ∈ ({α, β} : Finset W) := by rw [h]; simp
                      exact this
                    have hrcβ : rc ≠ β := by
                      intro h; apply hrcnot
                      have : rc ∈ ({α, β} : Finset W) := by rw [h]; simp
                      exact this
                    have hsub3 : ({α, β, rc} : Finset W) ⊆ Rf := by
                      intro z hz
                      have hz' : z = α ∨ z = β ∨ z = rc := by simpa using hz
                      rcases hz' with h | h | h
                      · rw [h]; exact hα
                      · rw [h]; exact hβ
                      · rw [h]; exact hrcR
                    have hc3 : ({α, β, rc} : Finset W).card = 3 := by
                      rw [Finset.card_eq_three]
                      exact ⟨α, β, rc, hαβ, hrcα.symm, hrcβ.symm, rfl⟩
                    have hRfeq3 : Rf = {α, β, rc} :=
                      (Finset.eq_of_subset_of_card_le hsub3 (by rw [hRfcard, hc3])).symm
                    refine ⟨rc, hrcR, hrcα, hrcβ, ?_⟩
                    intro z hz
                    rw [hRfeq3] at hz
                    have hz' : z = α ∨ z = β ∨ z = rc := by simpa using hz
                    exact hz'
                  have hPair : ∀ (p q α β rc : W), p ∈ D → q ∈ D → H.Adj p q →
                      α ∈ Rf → β ∈ Rf → rc ∈ Rf → α ≠ β → rc ≠ α → rc ≠ β →
                      (∀ z ∈ Rf, z = α ∨ z = β ∨ z = rc) →
                      (H.Adj α p ∨ H.Adj α q) → (H.Adj β p ∨ H.Adj β q) →
                      (∀ i : W, i ∈ D → ¬ H.Adj i rc) →
                      ∃ T : Finset W, WT H a T := by
                    intro p q α β rc hp hq hpq hα hβ hrc hαβ hrcα hrcβ hcovR hαA hβA
                      hrcD
                    by_cases hA : H.Adj rc α ∨ ∃ u : W, u ∈ N ∧ H.Adj u α ∧ H.Adj u rc
                    · rcases hA with h | ⟨u, huN, huα, hurc⟩
                      · obtain ⟨u, huN, huα⟩ := (rfm α).mp hα |>.2
                        refine R3 p q α u hp hq hα huN huα.symm hpq hαA ?_
                        intro w hw
                        rcases hcovR w hw with h' | h' | h'
                        · rw [h']; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                        · rw [h']
                          rcases hβA with h2 | h2
                          · exact Or.inr (Or.inl h2)
                          · exact Or.inr (Or.inr (Or.inl h2))
                        · rw [h']; exact Or.inr (Or.inr (Or.inr (Or.inr h)))
                      · refine R3 p q α u hp hq hα huN huα.symm hpq hαA ?_
                        intro w hw
                        rcases hcovR w hw with h' | h' | h'
                        · rw [h']; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                        · rw [h']
                          rcases hβA with h2 | h2
                          · exact Or.inr (Or.inl h2)
                          · exact Or.inr (Or.inr (Or.inl h2))
                        · rw [h']; exact Or.inl hurc
                    · push_neg at hA
                      obtain ⟨hnα, hAno⟩ := hA
                      have h3' : ∀ u : W, u ∈ N → H.Adj u α → ¬ H.Adj u rc := hAno
                      by_cases hB : H.Adj rc β ∨ ∃ u : W, u ∈ N ∧ H.Adj u β ∧ H.Adj u rc
                      · rcases hB with h | ⟨u, huN, huβ, hurc⟩
                        · obtain ⟨u, huN, huβ⟩ := (rfm β).mp hβ |>.2
                          refine R3 p q β u hp hq hβ huN huβ.symm hpq hβA ?_
                          intro w hw
                          rcases hcovR w hw with h' | h' | h'
                          · rw [h']
                            rcases hαA with h2 | h2
                            · exact Or.inr (Or.inl h2)
                            · exact Or.inr (Or.inr (Or.inl h2))
                          · rw [h']; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                          · rw [h']; exact Or.inr (Or.inr (Or.inr (Or.inr h)))
                        · refine R3 p q β u hp hq hβ huN huβ.symm hpq hβA ?_
                          intro w hw
                          rcases hcovR w hw with h' | h' | h'
                          · rw [h']
                            rcases hαA with h2 | h2
                            · exact Or.inr (Or.inl h2)
                            · exact Or.inr (Or.inr (Or.inl h2))
                          · rw [h']; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                          · rw [h']; exact Or.inl hurc
                      · push_neg at hB
                        obtain ⟨hnβ, hBno⟩ := hB
                        have h4' : ∀ u : W, u ∈ N → H.Adj u β → ¬ H.Adj u rc := hBno
                        exfalso
                        have hrcZ : rc ∈ Z := ((rfm rc).mp hrc).1
                        have hnoZ : H.neighborFinset rc ∩ Z = ∅ := by
                          rw [Finset.eq_empty_iff_forall_notMem]
                          intro z hz
                          obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
                          have hrz : H.Adj rc z := (H.mem_neighborFinset rc z).mp hz1
                          rcases hZD z hz2 with hzR | hzD
                          · rcases hcovR z hzR with h' | h' | h'
                            · rw [h'] at hrz; exact hnα hrz
                            · rw [h'] at hrz; exact hnβ hrz
                            · rw [h'] at hrz; exact H.loopless.irrefl rc hrz
                          · exact hrcD z hzD hrz.symm
                        obtain ⟨u0, hu0N, hu0α⟩ := (rfm α).mp hα |>.2
                        have hu0nr : ¬ H.Adj u0 rc := h3' u0 hu0N hu0α
                        have hsub : H.neighborFinset rc ⊆ N.erase u0 := by
                          intro v hv
                          have hrv : H.Adj rc v := (H.mem_neighborFinset rc v).mp hv
                          by_cases hvZ : v ∈ Z
                          · exfalso
                            have hmem : v ∈ H.neighborFinset rc ∩ Z :=
                              Finset.mem_inter.mpr ⟨hv, hvZ⟩
                            rw [hnoZ] at hmem
                            exact Finset.notMem_empty v hmem
                          · rcases hsplitZ v with h' | hvN | hvZ'
                            · rw [h'] at hrv
                              exact absurd hrv.symm ((zmem rc).mp hrcZ).2
                            · refine Finset.mem_erase.mpr ⟨?_, hvN⟩
                              intro h'
                              rw [h'] at hrv
                              exact hu0nr hrv.symm
                            · exact absurd hvZ' hvZ
                        have hcardle := Finset.card_le_card hsub
                        rw [Finset.card_erase_of_mem hu0N, hNcard] at hcardle
                        rw [H.card_neighborFinset_eq_degree] at hcardle
                        have hdeg := hmin rc
                        omega
                  have hsingle : ∀ (r1 r2 r3 : W), A1 = {r1} → A2 = {r2} → A3 = {r3} →
                      Rf = {r1, r2, r3} → r1 ≠ r2 → r1 ≠ r3 → r2 ≠ r3 →
                      ∃ T : Finset W, WT H a T := by
                    intro r1 r2 r3 hA1 hA2 hA3 hRf3 h12' h13' h23'
                    have hr1R : r1 ∈ Rf := by
                      have : r1 ∈ A1 := by rw [hA1]; simp
                      exact hA1R this
                    have hr2R : r2 ∈ Rf := by
                      have : r2 ∈ A2 := by rw [hA2]; simp
                      exact hA2R this
                    have hr3R : r3 ∈ Rf := by
                      have : r3 ∈ A3 := by rw [hA3]; simp
                      exact hA3R this
                    have hd1r1 : H.Adj d1 r1 := by
                      have : r1 ∈ A1 := by rw [hA1]; simp
                      exact ((hA1m r1).mp this).1
                    have hd2r2 : H.Adj d2 r2 := by
                      have : r2 ∈ A2 := by rw [hA2]; simp
                      exact ((hA2m r2).mp this).1
                    have hd3r3 : H.Adj d3 r3 := by
                      have : r3 ∈ A3 := by rw [hA3]; simp
                      exact ((hA3m r3).mp this).1
                    have hcov : ∀ w ∈ Rf, w = r1 ∨ w = r2 ∨ w = r3 := by
                      intro w hw; rw [hRf3] at hw
                      have hw' : w = r1 ∨ w = r2 ∨ w = r3 := by simpa using hw
                      exact hw'
                    by_cases h12a : H.Adj r1 r2
                    · obtain ⟨u, huN, hu⟩ := (rfm r1).mp hr1R |>.2
                      refine R3 d1 d3 r1 u hd1D hd3D hr1R huN hu.symm he13
                        (Or.inl hd1r1.symm) ?_
                      intro w hw
                      rcases hcov w hw with h' | h' | h'
                      · rw [h']; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                      · rw [h']; exact Or.inr (Or.inr (Or.inr (Or.inr h12a.symm)))
                      · rw [h']; exact Or.inr (Or.inr (Or.inl hd3r3.symm))
                    · by_cases h13a : H.Adj r1 r3
                      · obtain ⟨u, huN, hu⟩ := (rfm r1).mp hr1R |>.2
                        refine R3 d1 d2 r1 u hd1D hd2D hr1R huN hu.symm he12
                          (Or.inl hd1r1.symm) ?_
                        intro w hw
                        rcases hcov w hw with h' | h' | h'
                        · rw [h']; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                        · rw [h']; exact Or.inr (Or.inr (Or.inl hd2r2.symm))
                        · rw [h']; exact Or.inr (Or.inr (Or.inr (Or.inr h13a.symm)))
                      · by_cases h23a : H.Adj r2 r3
                        · obtain ⟨u, huN, hu⟩ := (rfm r2).mp hr2R |>.2
                          refine R3 d1 d2 r2 u hd1D hd2D hr2R huN hu.symm he12
                            (Or.inr hd2r2.symm) ?_
                          intro w hw
                          rcases hcov w hw with h' | h' | h'
                          · rw [h']; exact Or.inr (Or.inl hd1r1.symm)
                          · rw [h']; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                          · rw [h']; exact Or.inr (Or.inr (Or.inr (Or.inr h23a.symm)))
                        · -- `r1, r2, r3` pairwise non-adjacent
                          have hsub1 : H.neighborFinset r1 ∩ Z ⊆ {d1} := by
                            intro w hw
                            obtain ⟨hw1, hw2⟩ := Finset.mem_inter.mp hw
                            have hrw : H.Adj r1 w := (H.mem_neighborFinset r1 w).mp hw1
                            rcases hZD w hw2 with hwR | hwD
                            · rcases hcov w hwR with h' | h' | h'
                              · rw [h'] at hrw; exact absurd hrw (H.loopless.irrefl r1)
                              · rw [h'] at hrw; exact absurd hrw h12a
                              · rw [h'] at hrw; exact absurd hrw h13a
                            · rcases hD123 w hwD with h' | h' | h'
                              · rw [h']; simp
                              · rw [h'] at hrw
                                have hmem : r1 ∈ A2 :=
                                  Finset.mem_inter.mpr
                                    ⟨(H.mem_neighborFinset d2 r1).mpr hrw.symm, hr1R⟩
                                rw [hA2] at hmem
                                have hEq : r1 = r2 := by simpa using hmem
                                exact absurd hEq h12'
                              · rw [h'] at hrw
                                have hmem : r1 ∈ A3 :=
                                  Finset.mem_inter.mpr
                                    ⟨(H.mem_neighborFinset d3 r1).mpr hrw.symm, hr1R⟩
                                rw [hA3] at hmem
                                have hEq : r1 = r3 := by simpa using hmem
                                exact absurd hEq h13'
                          have hc1 : 2 ≤ (H.neighborFinset r1 ∩ N).card := by
                            have hdeg := hdegZ r1 ((rfm r1).mp hr1R).1
                            have hle : (H.neighborFinset r1 ∩ Z).card ≤ 1 := by
                              have h := Finset.card_le_card hsub1
                              have h2 : ({d1} : Finset W).card = 1 :=
                                Finset.card_singleton d1
                              omega
                            omega
                          have hsub3 : H.neighborFinset r3 ∩ Z ⊆ {d3} := by
                            intro w hw
                            obtain ⟨hw1, hw2⟩ := Finset.mem_inter.mp hw
                            have hrw : H.Adj r3 w := (H.mem_neighborFinset r3 w).mp hw1
                            rcases hZD w hw2 with hwR | hwD
                            · rcases hcov w hwR with h' | h' | h'
                              · rw [h'] at hrw; exact absurd hrw.symm h13a
                              · rw [h'] at hrw; exact absurd hrw.symm h23a
                              · rw [h'] at hrw; exact absurd hrw (H.loopless.irrefl r3)
                            · rcases hD123 w hwD with h' | h' | h'
                              · rw [h'] at hrw
                                have hmem : r3 ∈ A1 :=
                                  Finset.mem_inter.mpr
                                    ⟨(H.mem_neighborFinset d1 r3).mpr hrw.symm, hr3R⟩
                                rw [hA1] at hmem
                                have hEq : r3 = r1 := by simpa using hmem
                                exact absurd hEq h13'.symm
                              · rw [h'] at hrw
                                have hmem : r3 ∈ A2 :=
                                  Finset.mem_inter.mpr
                                    ⟨(H.mem_neighborFinset d2 r3).mpr hrw.symm, hr3R⟩
                                rw [hA2] at hmem
                                have hEq : r3 = r2 := by simpa using hmem
                                exact absurd hEq h23'.symm
                              · rw [h']; simp
                          have hc3 : 2 ≤ (H.neighborFinset r3 ∩ N).card := by
                            have hdeg := hdegZ r3 ((rfm r3).mp hr3R).1
                            have hle : (H.neighborFinset r3 ∩ Z).card ≤ 1 := by
                              have h := Finset.card_le_card hsub3
                              have h2 : ({d3} : Finset W).card = 1 :=
                                Finset.card_singleton d3
                              omega
                            omega
                          have hint := inter_nonempty_of (A := H.neighborFinset r1 ∩ N)
                            (B := H.neighborFinset r3 ∩ N) (S := N)
                            Finset.inter_subset_right Finset.inter_subset_right hNcard hc1 hc3
                          obtain ⟨u, hu⟩ := hint
                          obtain ⟨hu1, hu3⟩ := Finset.mem_inter.mp hu
                          have huN : u ∈ N := (Finset.mem_inter.mp hu1).2
                          have huy : H.Adj r1 u :=
                            (H.mem_neighborFinset r1 u).mp (Finset.mem_inter.mp hu1).1
                          have hur3 : H.Adj u r3 :=
                            ((H.mem_neighborFinset r3 u).mp (Finset.mem_inter.mp hu3).1).symm
                          refine R3 d1 d2 r1 u hd1D hd2D hr1R huN huy he12
                            (Or.inl hd1r1.symm) ?_
                          intro w hw
                          rcases hcov w hw with h' | h' | h'
                          · rw [h']; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                          · rw [h']; exact Or.inr (Or.inr (Or.inl hd2r2.symm))
                          · rw [h']; exact Or.inl hur3
                  by_cases hW2 : (A1 ∪ A2).card = 2
                  · obtain ⟨α, β, hαβ, hWeq⟩ := Finset.card_eq_two.mp hW2
                    have hαU : α ∈ A1 ∪ A2 := by rw [hWeq]; simp
                    have hβU : β ∈ A1 ∪ A2 := by rw [hWeq]; simp
                    have hαR : α ∈ Rf := by
                      rcases Finset.mem_union.mp hαU with h | h
                      · exact hA1R h
                      · exact hA2R h
                    have hβR : β ∈ Rf := by
                      rcases Finset.mem_union.mp hβU with h | h
                      · exact hA1R h
                      · exact hA2R h
                    obtain ⟨rc, hrcR, hrcα, hrcβ, hcovR⟩ := hrc_of α β hαR hβR hαβ
                    by_cases hrcA3 : rc ∈ A3
                    · -- all three `A_i` are singletons
                      have hrcU : rc ∉ A1 ∪ A2 := by
                        rw [hWeq]
                        intro hmem
                        have hmem' : rc = α ∨ rc = β := by simpa using hmem
                        rcases hmem' with h | h
                        · exact hrcα h
                        · exact hrcβ h
                      have hsrc1 : rc ∉ A1 := fun h => hrcU (Finset.mem_union_left _ h)
                      have hsrc2 : rc ∉ A2 := fun h => hrcU (Finset.mem_union_right _ h)
                      have hA3sub : A3 ⊆ {rc} := by
                        intro z hz
                        have hzR : z ∈ Rf := hA3R hz
                        rcases hcovR z hzR with h' | h' | h'
                        · exfalso
                          rw [h'] at hz
                          by_cases hβA2 : β ∈ A2
                          · apply hU23
                            apply Finset.Subset.antisymm (Finset.union_subset hA2R hA3R)
                            intro w hw
                            rcases hcovR w hw with h2 | h2 | h2
                            · rw [h2]; exact Finset.mem_union_right _ hz
                            · rw [h2]; exact Finset.mem_union_left _ hβA2
                            · rw [h2]; exact Finset.mem_union_right _ hrcA3
                          · have hβA1 : β ∈ A1 := by
                              rcases Finset.mem_union.mp hβU with hb | hb
                              · exact hb
                              · exact absurd hb hβA2
                            apply hU13
                            apply Finset.Subset.antisymm (Finset.union_subset hA1R hA3R)
                            intro w hw
                            rcases hcovR w hw with h2 | h2 | h2
                            · rw [h2]; exact Finset.mem_union_right _ hz
                            · rw [h2]; exact Finset.mem_union_left _ hβA1
                            · rw [h2]; exact Finset.mem_union_right _ hrcA3
                        · exfalso
                          rw [h'] at hz
                          by_cases hαA2b : α ∈ A2
                          · apply hU23
                            apply Finset.Subset.antisymm (Finset.union_subset hA2R hA3R)
                            intro w hw
                            rcases hcovR w hw with h2 | h2 | h2
                            · rw [h2]; exact Finset.mem_union_left _ hαA2b
                            · rw [h2]; exact Finset.mem_union_right _ hz
                            · rw [h2]; exact Finset.mem_union_right _ hrcA3
                          · have hαA1b : α ∈ A1 := by
                              rcases Finset.mem_union.mp hαU with ha | ha
                              · exact ha
                              · exact absurd ha hαA2b
                            apply hU13
                            apply Finset.Subset.antisymm (Finset.union_subset hA1R hA3R)
                            intro w hw
                            rcases hcovR w hw with h2 | h2 | h2
                            · rw [h2]; exact Finset.mem_union_left _ hαA1b
                            · rw [h2]; exact Finset.mem_union_right _ hz
                            · rw [h2]; exact Finset.mem_union_right _ hrcA3
                        · rw [h']; simp
                      have hA3eq : A3 = {rc} := by
                        apply Finset.Subset.antisymm hA3sub
                        intro z hz
                        have hz' : z = rc := by simpa using hz
                        rw [hz']; exact hrcA3
                      have hA1card1 : A1.card = 1 := by
                        rcases Nat.lt_or_ge A1.card 2 with h' | h'
                        · omega
                        · exfalso
                          have hA1card2 : A1.card = 2 := by omega
                          have hA1sub : A1 ⊆ ({α, β} : Finset W) := by
                            intro z hz
                            have hz' : z ∈ A1 ∪ A2 := Finset.mem_union_left _ hz
                            rw [hWeq] at hz'
                            exact hz'
                          obtain ⟨x, y, hxy, hA1eq⟩ := Finset.card_eq_two.mp hA1card2
                          have hsub12 : ({x, y} : Finset W) ⊆ ({α, β} : Finset W) := by
                            rw [← hA1eq]; exact hA1sub
                          have hcardEq : ({x, y} : Finset W).card = ({α, β} : Finset W).card := by
                            have := Finset.card_le_card hsub12
                            have hc2 : ({α, β} : Finset W).card = 2 := Finset.card_pair hαβ
                            have hc2' : ({x, y} : Finset W).card = 2 := Finset.card_pair hxy
                            omega
                          have hEq : ({x, y} : Finset W) = ({α, β} : Finset W) :=
                            Finset.eq_of_subset_of_card_le hsub12 (by omega)
                          have hA1eq2 : A1 = ({α, β} : Finset W) := by rw [hA1eq, hEq]
                          apply hU13
                          apply Finset.Subset.antisymm (Finset.union_subset hA1R hA3R)
                          intro w hw
                          rcases hcovR w hw with h2 | h2 | h2
                          · rw [h2]; exact Finset.mem_union_left _ (by rw [hA1eq2]; simp)
                          · rw [h2]; exact Finset.mem_union_left _ (by rw [hA1eq2]; simp)
                          · rw [h2]; exact Finset.mem_union_right _ (by rw [hA3eq]; simp)
                      have hA2card1 : A2.card = 1 := by
                        rcases Nat.lt_or_ge A2.card 2 with h' | h'
                        · omega
                        · exfalso
                          have hA2card2 : A2.card = 2 := by omega
                          have hA2sub : A2 ⊆ ({α, β} : Finset W) := by
                            intro z hz
                            have hz' : z ∈ A1 ∪ A2 := Finset.mem_union_right _ hz
                            rw [hWeq] at hz'
                            exact hz'
                          obtain ⟨x, y, hxy, hA2eq⟩ := Finset.card_eq_two.mp hA2card2
                          have hsub12 : ({x, y} : Finset W) ⊆ ({α, β} : Finset W) := by
                            rw [← hA2eq]; exact hA2sub
                          have hc2 : ({α, β} : Finset W).card = 2 := Finset.card_pair hαβ
                          have hc2' : ({x, y} : Finset W).card = 2 := Finset.card_pair hxy
                          have hEq : ({x, y} : Finset W) = ({α, β} : Finset W) :=
                            Finset.eq_of_subset_of_card_le hsub12 (by omega)
                          have hA2eq2 : A2 = ({α, β} : Finset W) := by rw [hA2eq, hEq]
                          apply hU23
                          apply Finset.Subset.antisymm (Finset.union_subset hA2R hA3R)
                          intro w hw
                          rcases hcovR w hw with h2 | h2 | h2
                          · rw [h2]; exact Finset.mem_union_left _ (by rw [hA2eq2]; simp)
                          · rw [h2]; exact Finset.mem_union_left _ (by rw [hA2eq2]; simp)
                          · rw [h2]; exact Finset.mem_union_right _ (by rw [hA3eq]; simp)
                      obtain ⟨r1, hr1⟩ := Finset.card_eq_one.mp hA1card1
                      obtain ⟨r2, hr2⟩ := Finset.card_eq_one.mp hA2card1
                      have hr1sub : A1 ⊆ ({α, β} : Finset W) := by
                        intro z hz
                        have hz' : z ∈ A1 ∪ A2 := Finset.mem_union_left _ hz
                        rw [hWeq] at hz'
                        exact hz'
                      have hr2sub : A2 ⊆ ({α, β} : Finset W) := by
                        intro z hz
                        have hz' : z ∈ A1 ∪ A2 := Finset.mem_union_right _ hz
                        rw [hWeq] at hz'
                        exact hz'
                      have hr1mem : r1 ∈ ({α, β} : Finset W) := by
                        have : r1 ∈ A1 := by rw [hr1]; simp
                        exact hr1sub this
                      have hr2mem : r2 ∈ ({α, β} : Finset W) := by
                        have : r2 ∈ A2 := by rw [hr2]; simp
                        exact hr2sub this
                      have hr1R : r1 ∈ Rf := by
                        have : r1 ∈ A1 := by rw [hr1]; simp
                        exact hA1R this
                      have hr2R : r2 ∈ Rf := by
                        have : r2 ∈ A2 := by rw [hr2]; simp
                        exact hA2R this
                      have h12ne : r1 ≠ r2 := by
                        intro h
                        have hsub2 : ({r1, r2} : Finset W) ⊆ ({α, β} : Finset W) := by
                          intro z hz
                          have hz' : z = r1 ∨ z = r2 := by simpa using hz
                          rcases hz' with h' | h'
                          · rw [h']; exact hr1mem
                          · rw [h']; exact hr2mem
                        -- `A1 ∪ A2 = {r1, r2}` would have card 1, contradicting hW2
                        have hunion1 : A1 ∪ A2 = {r1} := by
                          rw [hr1, hr2, h]
                          ext z; simp
                        rw [hunion1] at hW2
                        have hc1 : ({r1} : Finset W).card = 1 := Finset.card_singleton r1
                        omega
                      have hr1ne : r1 ≠ rc := by
                        intro h; apply hsrc1; rw [hr1, h]; simp
                      have hr2ne : r2 ≠ rc := by
                        intro h; apply hsrc2; rw [hr2, h]; simp
                      have hsub3 : ({r1, r2, rc} : Finset W) ⊆ Rf := by
                        intro z hz
                        have hz' : z = r1 ∨ z = r2 ∨ z = rc := by simpa using hz
                        rcases hz' with h' | h' | h'
                        · rw [h']; exact hr1R
                        · rw [h']; exact hr2R
                        · rw [h']; exact hrcR
                      have hcard3 : ({r1, r2, rc} : Finset W).card = 3 := by
                        rw [Finset.card_eq_three]
                        exact ⟨r1, r2, rc, h12ne, hr1ne, hr2ne, rfl⟩
                      have hRf3 : Rf = {r1, r2, rc} :=
                        (Finset.eq_of_subset_of_card_le hsub3 (by rw [hRfcard, hcard3])).symm
                      exact hsingle r1 r2 rc hr1 hr2 hA3eq hRf3 h12ne hr1ne hr2ne
                    · -- `rc ∉ A3`: apply `hPair`
                      have hαA : H.Adj α d1 ∨ H.Adj α d2 := by
                        rcases Finset.mem_union.mp hαU with h | h
                        · exact Or.inl ((hA1m α).mp h).1.symm
                        · exact Or.inr ((hA2m α).mp h).1.symm
                      have hβA : H.Adj β d1 ∨ H.Adj β d2 := by
                        rcases Finset.mem_union.mp hβU with h | h
                        · exact Or.inl ((hA1m β).mp h).1.symm
                        · exact Or.inr ((hA2m β).mp h).1.symm
                      have hrcU : rc ∉ A1 ∪ A2 := by
                        rw [hWeq]
                        intro hmem
                        have hmem' : rc = α ∨ rc = β := by simpa using hmem
                        rcases hmem' with h | h
                        · exact hrcα h
                        · exact hrcβ h
                      have hrcD : ∀ i : W, i ∈ D → ¬ H.Adj i rc := by
                        intro i hi
                        rcases hD123 i hi with h | h | h
                        · rw [h]; intro hadj
                          have h1' : rc ∈ A1 := Finset.mem_inter.mpr
                            ⟨(H.mem_neighborFinset d1 rc).mpr hadj, hrcR⟩
                          exact hrcU (Finset.mem_union_left _ h1')
                        · rw [h]; intro hadj
                          have h2' : rc ∈ A2 := Finset.mem_inter.mpr
                            ⟨(H.mem_neighborFinset d2 rc).mpr hadj, hrcR⟩
                          exact hrcU (Finset.mem_union_right _ h2')
                        · rw [h]; intro hadj
                          have h3' : rc ∈ A3 := Finset.mem_inter.mpr
                            ⟨(H.mem_neighborFinset d3 rc).mpr hadj, hrcR⟩
                          exact hrcA3 h3'
                      exact hPair d1 d2 α β rc hd1D hd2D he12 hαR hβR hrcR hαβ hrcα hrcβ
                        hcovR hαA hβA hrcD
                  · -- `|A1 ∪ A2| = 1` : `A1 = A2 = {α}`, `A3 = {γ}`
                    have hWle2 : (A1 ∪ A2).card ≤ 2 := by
                      have hsubU : A1 ∪ A2 ⊆ Rf := Finset.union_subset hA1R hA2R
                      have h := Finset.card_le_card hsubU
                      by_contra hcon
                      push_neg at hcon
                      have h3 : (A1 ∪ A2).card = 3 := by omega
                      exact hU12 (Finset.eq_of_subset_of_card_le hsubU (by omega))
                    have hW1 : (A1 ∪ A2).card = 1 := by
                      have hge : 1 ≤ (A1 ∪ A2).card := by
                        have hsub : A1 ⊆ A1 ∪ A2 := fun z hz => Finset.mem_union_left _ hz
                        have h := Finset.card_le_card hsub
                        omega
                      omega
                    obtain ⟨α, hαeq⟩ := Finset.card_eq_one.mp hW1
                    have hA1sub : A1 ⊆ {α} := by
                      intro z hz
                      have hz' : z ∈ A1 ∪ A2 := Finset.mem_union_left _ hz
                      rw [hαeq] at hz'
                      exact hz'
                    have hA2sub : A2 ⊆ {α} := by
                      intro z hz
                      have hz' : z ∈ A1 ∪ A2 := Finset.mem_union_right _ hz
                      rw [hαeq] at hz'
                      exact hz'
                    obtain ⟨z1, hz1⟩ := Finset.card_pos.mp (by omega : 0 < A1.card)
                    have hz1' : z1 = α := by simpa using hA1sub hz1
                    have hαA1 : α ∈ A1 := by rw [← hz1']; exact hz1
                    have hA1eq : A1 = {α} := by
                      apply Finset.Subset.antisymm hA1sub
                      intro z hz
                      have hz' : z = α := by simpa using hz
                      rw [hz']; exact hαA1
                    obtain ⟨z2, hz2⟩ := Finset.card_pos.mp (by omega : 0 < A2.card)
                    have hz2' : z2 = α := by simpa using hA2sub hz2
                    have hαA2 : α ∈ A2 := by rw [← hz2']; exact hz2
                    have hA2eq : A2 = {α} := by
                      apply Finset.Subset.antisymm hA2sub
                      intro z hz
                      have hz' : z = α := by simpa using hz
                      rw [hz']; exact hαA2
                    have hαR : α ∈ Rf := hA1R hαA1
                    have hαA3 : α ∉ A3 := by
                      intro hα3
                      apply hint
                      exact ⟨α, Finset.mem_inter.mpr
                        ⟨Finset.mem_inter.mpr ⟨hαA1, hαA2⟩, hα3⟩⟩
                    have hA3sub : A3 ⊆ Rf \ {α} := by
                      intro z hz
                      refine Finset.mem_sdiff.mpr ⟨hA3R hz, ?_⟩
                      intro hzα
                      have hz' : z = α := by simpa using hzα
                      rw [hz'] at hz
                      exact hαA3 hz
                    have hcardRfα : (Rf \ {α}).card = 2 := by
                      have h : ({α} : Finset W) ⊆ Rf := by
                        intro z hz
                        have hz' : z = α := by simpa using hz
                        rw [hz']; exact hαR
                      have hcs := Finset.card_sdiff_of_subset h
                      have h1c : ({α} : Finset W).card = 1 := Finset.card_singleton α
                      omega
                    have hA3card1 : A3.card = 1 := by
                      rcases Nat.lt_or_ge A3.card 2 with h' | h'
                      · omega
                      · exfalso
                        have hA3eq' : A3 = Rf \ {α} :=
                          Finset.eq_of_subset_of_card_le hA3sub
                            (by omega : (Rf \ {α}).card ≤ A3.card)
                        apply hU13
                        apply Finset.Subset.antisymm (Finset.union_subset hA1R hA3R)
                        intro w hw
                        by_cases hwα : w = α
                        · rw [hwα]; exact Finset.mem_union_left _ hαA1
                        · exact Finset.mem_union_right _
                            (by rw [hA3eq']; exact Finset.mem_sdiff.mpr ⟨hw, by simp [hwα]⟩)
                    obtain ⟨γ, hγeq⟩ := Finset.card_eq_one.mp hA3card1
                    have hγA3 : γ ∈ A3 := by rw [hγeq]; simp
                    have hγR : γ ∈ Rf := hA3R hγA3
                    have hγα : γ ≠ α := fun h => hαA3 (by rw [← h]; exact hγA3)
                    obtain ⟨rc, hrcR, hrcα, hrcγ, hcovR⟩ :=
                      hrc_of α γ hαR hγR (Ne.symm hγα)
                    have hαA13 : H.Adj α d1 ∨ H.Adj α d3 :=
                      Or.inl ((hA1m α).mp hαA1).1.symm
                    have hγA13 : H.Adj γ d1 ∨ H.Adj γ d3 :=
                      Or.inr ((hA3m γ).mp hγA3).1.symm
                    have hrcD : ∀ i : W, i ∈ D → ¬ H.Adj i rc := by
                      intro i hi
                      rcases hD123 i hi with h | h | h
                      · rw [h]; intro hadj
                        have hmem : rc ∈ A1 := Finset.mem_inter.mpr
                          ⟨(H.mem_neighborFinset d1 rc).mpr hadj, hrcR⟩
                        rw [hA1eq] at hmem
                        exact hrcα (by simpa using hmem)
                      · rw [h]; intro hadj
                        have hmem : rc ∈ A2 := Finset.mem_inter.mpr
                          ⟨(H.mem_neighborFinset d2 rc).mpr hadj, hrcR⟩
                        rw [hA2eq] at hmem
                        exact hrcα (by simpa using hmem)
                      · rw [h]; intro hadj
                        have hmem : rc ∈ A3 := Finset.mem_inter.mpr
                          ⟨(H.mem_neighborFinset d3 rc).mpr hadj, hrcR⟩
                        rw [hγeq] at hmem
                        exact hrcγ (by simpa using hmem)
                    exact hPair d1 d3 α γ rc hd1D hd3D he13 hαR hγR hrcR (Ne.symm hγα)
                      hrcα hrcγ hcovR hαA13 hγA13 hrcD
  -- final case split on the `D`-adjacency pattern
  by_cases he12 : H.Adj d1 d2
  · by_cases he13 : H.Adj d1 d3
    · by_cases he23 : H.Adj d2 d3
      · exact htri he12 he13 he23
      · exact hpath d1 d2 d3 hd1D hd2D hd3D he12 he13 he23 hD123 hD231 hD321
    · by_cases he23 : H.Adj d2 d3
      · exact hpath d2 d1 d3 hd2D hd1D hd3D he12.symm he23 he13 hD213 hD132 hD312
      · have hRf3' : A3 = Rf := hfull3 (fun h => he13 h.symm) (fun h => he23 h.symm)
        exact R1 d3 hd3D (fun r hr => ((hA3m r).mp (by rw [hRf3']; exact hr)).1)
  · by_cases he13 : H.Adj d1 d3
    · by_cases he23 : H.Adj d2 d3
      · exact hpath d3 d1 d2 hd3D hd1D hd2D he13.symm he23.symm he12 hD312 hD123 hD213
      · have hRf2' : A2 = Rf := hfull2 (fun h => he12 h.symm) he23
        exact R1 d2 hd2D (fun r hr => ((hA2m r).mp (by rw [hRf2']; exact hr)).1)
    · have hRf1' : A1 = Rf := hfull1 he12 he13
      exact R1 d1 hd1D (fun r hr => ((hA1m r).mp (by rw [hRf1']; exact hr)).1)

/-! ### Main theorem -/

theorem Far3W_rem_proved.{w} : Far3W_rem.{w} := by
  intro W _ _ H _ hcard hconn hmin a z hza hnadj hnc hdeg hbu hR
  classical
  let N : Finset W := Finset.univ.filter (fun y : W => H.Adj a y)
  let Z : Finset W := Finset.univ \ insert a N
  let Rf : Finset W :=
    Finset.univ.filter (fun w : W => w ≠ a ∧ ¬ H.Adj a w ∧ ∃ u : W, H.Adj a u ∧ H.Adj u w)
  let D : Finset W := Z \ Rf
  have nmem : ∀ x : W, x ∈ N ↔ H.Adj a x := by intro x; simpa [N] using n17_nmem H a x
  have zmem : ∀ x : W, x ∈ Z ↔ x ≠ a ∧ ¬ H.Adj a x := by
    intro x; have h := n17_zmem H a x; simpa [Z, N] using h
  have rfm : ∀ x : W, x ∈ Rf ↔ x ∈ Z ∧ ∃ u ∈ N, H.Adj u x := by
    intro x
    constructor
    · intro hx
      simp only [Rf, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨(zmem x).mpr ⟨hx.1, hx.2.1⟩, ?_⟩
      obtain ⟨u, hau, hux⟩ := hx.2.2
      exact ⟨u, (nmem u).mpr hau, hux⟩
    · rintro ⟨hxZ, u, huN, hux⟩
      obtain ⟨hxa, hxna⟩ := (zmem x).mp hxZ
      have hau : H.Adj a u := (nmem u).mp huN
      simp only [Rf, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hxa, hxna, u, hau, hux⟩
  have dm : ∀ x : W, x ∈ D ↔ x ∈ Z ∧ ∀ u ∈ N, ¬ H.Adj u x := by
    intro x
    constructor
    · intro hx
      rw [show D = Z \ Rf from rfl] at hx
      obtain ⟨hxZ, hxR⟩ := Finset.mem_sdiff.mp hx
      refine ⟨hxZ, ?_⟩
      intro u huN hux
      exact hxR ((rfm x).mpr ⟨hxZ, ⟨u, huN, hux⟩⟩)
    · rintro ⟨hxZ, hno⟩
      rw [show D = Z \ Rf from rfl]
      refine Finset.mem_sdiff.mpr ⟨hxZ, ?_⟩
      intro hxR
      obtain ⟨u, huN, hux⟩ := (rfm x).mp hxR |>.2
      exact hno u huN hux
  have hNcard : N.card = 3 := by
    have h := n17_ncard H a hdeg; simpa [N] using h
  have hZcard : Z.card = 6 := by
    have h := n17_zcard H hcard a hdeg; simpa [Z, N] using h
  have hsplitZ : ∀ x : W, x = a ∨ x ∈ N ∨ x ∈ Z := by
    intro x
    by_cases hx : x ∈ Z
    · exact Or.inr (Or.inr hx)
    · rw [show Z = Finset.univ \ insert a N from rfl] at hx
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not, Finset.mem_insert] at hx
      rcases hx with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  have hRfsub : Rf ⊆ Z := fun x hx => ((rfm x).mp hx).1
  have hZD : ∀ x : W, x ∈ Z → x ∈ Rf ∨ x ∈ D := by
    intro x hxZ
    by_cases hxR : x ∈ Rf
    · exact Or.inl hxR
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨hxZ, hxR⟩)
  have hDR : ∀ x : W, x ∈ D → x ∉ Rf := by
    intro x hxD hxR
    obtain ⟨u, huN, hux⟩ := (rfm x).mp hxR |>.2
    exact ((dm x).mp hxD).2 u huN hux
  have hDdeg : ∀ w : W, w ∈ D → 3 ≤ (H.neighborFinset w ∩ Z).card := by
    intro w hwD
    have hwZ : w ∈ Z := ((dm w).mp hwD).1
    have hsub : H.neighborFinset w ⊆ Z := by
      intro y hy
      have hwy : H.Adj w y := (H.mem_neighborFinset w y).mp hy
      by_cases hyZ : y ∈ Z
      · exact hyZ
      · have hsp := hsplitZ y
        rcases hsp with rfl | hyN | hyZ'
        · exact absurd hwy.symm ((zmem w).mp hwZ).2
        · exact absurd ((rfm w).mpr ⟨hwZ, ⟨y, hyN, hwy.symm⟩⟩) (hDR w hwD)
        · exact hyZ'
    have heq : H.neighborFinset w ∩ Z = H.neighborFinset w :=
      Finset.inter_eq_left.mpr hsub
    rw [heq, H.card_neighborFinset_eq_degree]
    exact hmin w
  have hdegZ : ∀ w : W, w ∈ Z →
      3 ≤ (H.neighborFinset w ∩ Z).card + (H.neighborFinset w ∩ N).card := by
    intro w hwZ
    have hdisj : Disjoint (H.neighborFinset w ∩ Z) (H.neighborFinset w ∩ N) := by
      rw [Finset.disjoint_left]
      intro y hyZ hyN
      have hyZ' : y ∈ Z := (Finset.mem_inter.mp hyZ).2
      have hyN' : y ∈ N := (Finset.mem_inter.mp hyN).2
      exact ((zmem y).mp hyZ').2 ((nmem y).mp hyN')
    have hunion : (H.neighborFinset w ∩ Z) ∪ (H.neighborFinset w ∩ N) = H.neighborFinset w := by
      ext y
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (⟨h1, -⟩ | ⟨h1, -⟩) <;> exact h1
      · intro hy
        have hwy : H.Adj w y := (H.mem_neighborFinset w y).mp hy
        have hya : y ≠ a := by
          intro h; rw [h] at hwy; exact ((zmem w).mp hwZ).2 hwy.symm
        rcases hsplitZ y with rfl | hyN | hyZ'
        · exact absurd rfl hya
        · exact Or.inr ⟨hy, hyN⟩
        · exact Or.inl ⟨hy, hyZ'⟩
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hunion, H.card_neighborFinset_eq_degree] at hcard
    have := hmin w
    omega
  have hR2 : 2 ≤ Rf.card := hR
  have hRfcard : Rf.card = 6 - D.card := by
    have hcs := Finset.card_sdiff_of_subset hRfsub
    have hDc : (Z \ Rf).card = D.card := rfl
    have hle : Rf.card ≤ Z.card := Finset.card_le_card hRfsub
    omega
  have hDcard1 : 1 ≤ D.card := by
    have hzD : z ∈ D := by
      refine (dm z).mpr ⟨(zmem z).mpr ⟨hza, hnadj⟩, ?_⟩
      intro u huN huz
      have hau : H.Adj a u := (nmem u).mp huN
      exact hnc u hau huz.symm
    exact Finset.card_pos.mpr ⟨z, hzD⟩
  have hDle4 : D.card ≤ 4 := by omega
  have hcross : ∃ d ∈ D, ∃ r ∈ Rf, H.Adj d r := by
    have hDne : D.Nonempty := Finset.card_pos.mp (by omega : 0 < D.card)
    have haD : a ∉ D := by
      intro h
      have hZ : a ∈ Z := ((dm a).mp h).1
      exact ((zmem a).mp hZ).1 rfl
    obtain ⟨s, hsD, v, hvD, hsv⟩ :=
      n17_exists_cross H hconn D hDne ⟨a, haD⟩
    have hsZ : s ∈ Z := ((dm s).mp hsD).1
    have hvR : v ∈ Rf := by
      by_cases hvZ : v ∈ Z
      · rcases hZD v hvZ with hvR | hvD'
        · exact hvR
        · exact absurd hvD' hvD
      · exfalso
        rcases hsplitZ v with h | hvN | hvZ'
        · rw [h] at hsv
          exact ((zmem s).mp hsZ).2 hsv.symm
        · exact hDR s hsD ((rfm s).mpr ⟨hsZ, ⟨v, hvN, hsv.symm⟩⟩)
        · exact hvZ hvZ'
    exact ⟨s, hsD, v, hvR, hsv⟩
  have hcases : D.card = 1 ∨ D.card = 2 ∨ D.card = 3 ∨ D.card = 4 := by omega
  rcases hcases with h1 | h2 | h3 | h4
  · exact case_D1 H a N Z Rf D nmem rfm hNcard hsplitZ hZD h1 hcross
  · exact case_D2 H a N Z Rf D nmem rfm dm hNcard hsplitZ hZD hDR hDdeg
      (by omega : Rf.card = 4) h2
  · exact case_D3 H a N Z Rf D nmem zmem rfm dm hmin hNcard hZcard hsplitZ hZD hDR
      hDdeg hdegZ (by omega : Rf.card = 3) h3
  · exact case_D4 H a N Z Rf D nmem rfm dm hNcard hZcard hsplitZ hZD hDR hDdeg hdegZ
      (by omega : Rf.card = 2) h4 hcross

/-! ### Final wiring -/

/-- `Far3W` (the witness form of the far `deg a = 3` case of `K10CDS`). -/
theorem Far3W_proved.{w} : Far3W.{w} := Far3W_of_rem Far3W_rem_proved

/-- `K10CDS`: every vertex lies in a connected dominating set of size `≤ 5`. -/
theorem K10CDS_proved.{w} : K10CDS.{w} := K10CDS_proved_of_far3W Far3W_proved

/-- **`K10Kernel_proved`**. -/
theorem K10Kernel_proved.{w} : K10Kernel.{w} := K10Kernel_proved_of_far3W Far3W_proved

#print axioms WOWII190.Far3W_rem_proved
#print axioms WOWII190.Far3W_proved
#print axioms WOWII190.K10CDS_proved
#print axioms WOWII190.K10Kernel_proved

/-! ### Socket wiring: (3,10) and (10,3) cells with the kernel hypothesis discharged -/

/-- delZ_s4_k1_traceable_310 (NotUZ13) with hkern discharged by K10Kernel_proved. -/
theorem delZ_s4_k1_traceable_310_proved {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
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
    (h3 : (delZ_s4_cutFiber z S f (0 : Fin 2)).card = 3)
    (h10 : (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 10) :
    IsTraceable G :=
  delZ_s4_k1_traceable_310 G hConn z hrest hdz hn S hzS hS1 hnotuz f hf hno hnocn hLs
    K10Kernel_proved h3 h10

/-- delZ_s4_k1_traceable_103 (NotUZ13) with hkern discharged by K10Kernel_proved. -/
theorem delZ_s4_k1_traceable_103_proved {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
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
    (h10 : (delZ_s4_cutFiber z S f (0 : Fin 2)).card = 10)
    (h3 : (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 3) :
    IsTraceable G :=
  delZ_s4_k1_traceable_103 G hConn z hrest hdz hn S hzS hS1 hnotuz f hf hno hnocn hLs
    K10Kernel_proved h10 h3

#print axioms WOWII190.delZ_s4_k1_traceable_310_proved
#print axioms WOWII190.delZ_s4_k1_traceable_103_proved

end WOWII190
