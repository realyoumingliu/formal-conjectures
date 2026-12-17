import WOWII190.R38_S4_K1_NotUZ19

/-!
# `R38_S4_K1_NotUZ20.lean` — the contraction rule (`K11CDS_at_of_good_edge`) and
  the hub rule (`K11CDS_at_of_hub`) for `K11CDS`

Session 14.  Continues `R38_S4_K1_NotUZ19.lean`.

`K11CDS_far_rem` (NotUZ18) is the remaining gap of `K11CDS`.  Following ADDENDUM L.5
of `_w/out/R38_190/s4/_HANDOFF_39.md` it is reduced to two *rules*:

* **Rule G** (`K11CDS_at_of_good_edge`, this file, section 1): a *good edge* `x ~ y`
  (every common neighbour of `x` and `y` has degree `≥ 4`, and
  `|(N(x) ∪ N(y)) ∖ {x, y}| ≥ 3`) yields a connected `10`-vertex quotient `H / xy`
  with `δ ≥ 3`; a `K10CDS` CDS of the quotient lifts to a CDS of `H` of size `≤ 6`
  containing the prescribed `a`.
* **Rule H** (`K11CDS_at_of_hub`, section 2): if some vertex `v` has `deg v ≥ 6`,
  then every `a` lies in a CDS of size `≤ 6`.

No sorry, no custom axioms, no `native_decide`.
-/

set_option linter.unusedVariables false

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-! ### Rule G: contraction of a good edge -/

/-- A **good edge** `x ~ y`: every common neighbour of `x` and `y` has degree `≥ 4`, and
`(N(x) ∪ N(y)) ∖ {x, y}` has at least `3` elements.  Then `H / xy` is a connected
`10`-vertex graph with `δ ≥ 3`. -/
def GoodEdge {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (x y : W) : Prop :=
  H.Adj x y ∧ (∀ z, H.Adj x z → H.Adj y z → 4 ≤ H.degree z) ∧
    3 ≤ (((H.neighborFinset x ∪ H.neighborFinset y).erase x).erase y).card

/-- Lifting a `H / xy`-walk (support in `S'`) to an `H`-walk inside `{y} ∪ S'`. -/
private lemma Qwalk_lift_with_y {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (x y : W) (hxy : H.Adj x y)
    (Yy : Finset W) (hme : ∀ w : W, w ∈ Yy ↔ w ≠ y)
    (Q : SimpleGraph ↥(Yy : Set W))
    (hQ : ∀ A B : ↥(Yy : Set W),
      Q.Adj A B ↔ A ≠ B ∧ (H.Adj A.1 B.1 ∨ (A.1 = x ∧ H.Adj y B.1) ∨ (B.1 = x ∧ H.Adj y A.1)))
    (S' : Finset ↥(Yy : Set W)) :
    ∀ {A B : ↥(Yy : Set W)} (w : Q.Walk A B), (∀ z ∈ w.support, z ∈ S') →
      ReachIn H (insert y (S'.image Subtype.val)) A.1 B.1
  | A, _, .nil, hw => by
      have hA : A ∈ S' := hw A (by simp)
      exact rIn_refl H _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨A, hA, rfl⟩))
  | _, _, @SimpleGraph.Walk.cons _ _ A C B hadj rest, hw => by
      have hA : A ∈ S' := hw A (by simp)
      have hrest : ∀ z ∈ rest.support, z ∈ S' := fun z hz => hw z (by simp [hz])
      have hC : C ∈ rest.support := by cases rest <;> simp
      have hC' : C ∈ S' := hrest C hC
      have hAmem : A.1 ∈ (insert y (S'.image Subtype.val) : Finset W) :=
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨A, hA, rfl⟩)
      have hCmem : C.1 ∈ (insert y (S'.image Subtype.val) : Finset W) :=
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨C, hC', rfl⟩)
      have hymem : y ∈ (insert y (S'.image Subtype.val) : Finset W) := Finset.mem_insert_self y _
      have hcont := Qwalk_lift_with_y H x y hxy Yy hme Q hQ S' rest hrest
      rcases (hQ A C).mp hadj with ⟨_, h1 | ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
      · exact rIn_trans H _ (rIn_step H _ hAmem hCmem h1) hcont
      · exact rIn_trans H _ (rIn_trans H _
          (rIn_step H _ hAmem hymem (by rw [h2]; exact hxy))
          (rIn_step H _ hymem hCmem h3)) hcont
      · exact rIn_trans H _ (rIn_trans H _
          (rIn_step H _ hAmem hymem h3.symm)
          (rIn_step H _ hymem hCmem (by rw [h2]; exact hxy.symm))) hcont

/-- Lifting a `H / xy`-walk when `x ∉ S'`: no step uses the merged vertex. -/
private lemma Qwalk_lift_no_x {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (x y : W) (hxy : H.Adj x y)
    (Yy : Finset W) (hme : ∀ w : W, w ∈ Yy ↔ w ≠ y) (hxY : x ∈ Yy)
    (Q : SimpleGraph ↥(Yy : Set W))
    (hQ : ∀ A B : ↥(Yy : Set W),
      Q.Adj A B ↔ A ≠ B ∧ (H.Adj A.1 B.1 ∨ (A.1 = x ∧ H.Adj y B.1) ∨ (B.1 = x ∧ H.Adj y A.1)))
    (S' : Finset ↥(Yy : Set W)) (hxS' : (⟨x, hxY⟩ : ↥(Yy : Set W)) ∉ S') :
    ∀ {A B : ↥(Yy : Set W)} (w : Q.Walk A B), (∀ z ∈ w.support, z ∈ S') →
      ReachIn H (S'.image Subtype.val) A.1 B.1
  | A, _, .nil, hw => by
      have hA : A ∈ S' := hw A (by simp)
      exact rIn_refl H _ (Finset.mem_image.mpr ⟨A, hA, rfl⟩)
  | _, _, @SimpleGraph.Walk.cons _ _ A C B hadj rest, hw => by
      have hA : A ∈ S' := hw A (by simp)
      have hrest : ∀ z ∈ rest.support, z ∈ S' := fun z hz => hw z (by simp [hz])
      have hC : C ∈ rest.support := by cases rest <;> simp
      have hC' : C ∈ S' := hrest C hC
      have hAx : A.1 ≠ x := by
        intro h
        apply hxS'
        have hAe : A = ⟨x, hxY⟩ := Subtype.ext h
        rw [hAe] at hA
        exact hA
      have hCx : C.1 ≠ x := by
        intro h
        apply hxS'
        have hCe : C = ⟨x, hxY⟩ := Subtype.ext h
        rw [hCe] at hC'
        exact hC'
      have hAmem : A.1 ∈ (S'.image Subtype.val : Finset W) :=
        Finset.mem_image.mpr ⟨A, hA, rfl⟩
      have hCmem : C.1 ∈ (S'.image Subtype.val : Finset W) :=
        Finset.mem_image.mpr ⟨C, hC', rfl⟩
      have hcont := Qwalk_lift_no_x H x y hxy Yy hme hxY Q hQ S' hxS' rest hrest
      rcases (hQ A C).mp hadj with ⟨_, h1 | ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
      · exact rIn_trans H _ (rIn_step H _ hAmem hCmem h1) hcont
      · exact absurd h2 hAx
      · exact absurd h2 hCx

/-- **Rule G — contraction of a good edge**: a good edge `xy` gives a connected
`10`-vertex quotient `H / xy` with `δ ≥ 3`; a `K10CDS` CDS of the quotient lifts to a
CDS of `H` of size `≤ 6` through `a`. -/
theorem K11CDS_at_of_good_edge {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 11) (hconn : H.Connected)
    (hmin : ∀ z, 3 ≤ H.degree z) (a x y : W)
    (hxy : H.Adj x y)
    (hcommon : ∀ z, H.Adj x z → H.Adj y z → 4 ≤ H.degree z)
    (hunion : 3 ≤ (((H.neighborFinset x ∪ H.neighborFinset y).erase x).erase y).card) :
    ∃ S : Finset W, S.card ≤ 6 ∧ a ∈ S ∧
      (∀ z ∈ S, ReachIn H S z a) ∧ (∀ z : W, z ∈ S ∨ ∃ d ∈ S, H.Adj z d) := by
  classical
  let Yy : Finset W := Finset.univ.erase y
  have hme : ∀ w : W, w ∈ Yy ↔ w ≠ y := by intro w; simp [Yy]
  have hxyne : x ≠ y := fun h => H.loopless.irrefl y (h ▸ hxy)
  have hxY : x ∈ Yy := (hme x).mpr hxyne
  let Q : SimpleGraph ↥(Yy : Set W) :=
    { Adj := fun A B =>
        A ≠ B ∧ (H.Adj A.1 B.1 ∨ (A.1 = x ∧ H.Adj y B.1) ∨ (B.1 = x ∧ H.Adj y A.1))
      symm := ⟨fun A B h => ⟨h.1.symm, by
        rcases h.2 with h1 | ⟨h2, h3⟩ | ⟨h2, h3⟩
        · exact Or.inl h1.symm
        · exact Or.inr (Or.inr ⟨h2, h3⟩)
        · exact Or.inr (Or.inl ⟨h2, h3⟩)⟩⟩
      loopless := ⟨fun A h => h.1 rfl⟩ }
  have hQ : ∀ A B : ↥(Yy : Set W),
      Q.Adj A B ↔ A ≠ B ∧ (H.Adj A.1 B.1 ∨ (A.1 = x ∧ H.Adj y B.1) ∨ (B.1 = x ∧ H.Adj y A.1)) :=
    fun A B => Iff.rfl
  have hYc : Yy.card = 10 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ, hcard]
  have hQcard : Fintype.card (Yy : Set W) = 10 := (Fintype.card_coe Yy).trans hYc
  haveI hQne : Nonempty (Yy : Set W) := by
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < Yy.card)
    exact ⟨⟨w, hw⟩⟩
  -- connectivity of the quotient
  have hQconn : Q.Connected := by
    let π : W → ↥(Yy : Set W) := fun w =>
      if h : w = y then ⟨x, hxY⟩ else ⟨w, (hme w).mpr h⟩
    have hπ : ∀ (u : W) (hu : u ≠ y), π u = ⟨u, (hme u).mpr hu⟩ := by
      intro u hu; simp only [π]; rw [dif_neg hu]
    have hπy : π y = ⟨x, hxY⟩ := by simp [π]
    have hstep : ∀ {u v : W}, H.Adj u v → Q.Reachable (π u) (π v) := by
      intro u v huv
      have huvne : u ≠ v := fun h => H.loopless.irrefl v (h ▸ huv)
      by_cases huy : u = y
      · have hvy : v ≠ y := by
          rw [huy] at huv
          intro h; rw [h] at huv; exact H.loopless.irrefl y huv
        have e1 : π u = ⟨x, hxY⟩ := by rw [huy]; exact hπy
        have e2 : π v = ⟨v, (hme v).mpr hvy⟩ := hπ v hvy
        rw [e1, e2]
        by_cases hvx : v = x
        · have e3 : (⟨v, (hme v).mpr hvy⟩ : ↥(Yy : Set W)) = ⟨x, hxY⟩ := Subtype.ext hvx
          rw [e3]
        · refine SimpleGraph.Adj.reachable ?_
          refine ⟨?_, Or.inr (Or.inl ⟨rfl, ?_⟩)⟩
          · intro h; exact hvx (Subtype.ext_iff.mp h).symm
          · rw [huy] at huv; exact huv
      · by_cases hvy : v = y
        · have e1 : π u = ⟨u, (hme u).mpr huy⟩ := hπ u huy
          have e2 : π v = ⟨x, hxY⟩ := by rw [hvy]; exact hπy
          rw [e1, e2]
          by_cases hux : u = x
          · have e3 : (⟨u, (hme u).mpr huy⟩ : ↥(Yy : Set W)) = ⟨x, hxY⟩ := Subtype.ext hux
            rw [e3]
          · refine SimpleGraph.Adj.reachable ?_
            refine ⟨?_, Or.inr (Or.inr ⟨rfl, ?_⟩)⟩
            · intro h; exact hux (Subtype.ext_iff.mp h)
            · rw [hvy] at huv; exact huv.symm
        · rw [hπ u huy, hπ v hvy]
          refine SimpleGraph.Adj.reachable ?_
          exact ⟨fun h => huvne (Subtype.ext_iff.mp h), Or.inl huv⟩
    have hkey : ∀ {u v : W} (p : H.Walk u v), Q.Reachable (π u) (π v) := by
      intro u v p
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons u v w huv rest ih => exact (hstep huv).trans ih
    refine SimpleGraph.Connected.mk fun A B => ?_
    obtain ⟨p⟩ := hconn A.1 B.1
    have hA : π A.1 = A := by
      have h1 : A.1 ≠ y := (hme A.1).mp A.2
      rw [hπ A.1 h1]
    have hB : π B.1 = B := by
      have h1 : B.1 ≠ y := (hme B.1).mp B.2
      rw [hπ B.1 h1]
    have hp : Q.Reachable (π A.1) (π B.1) := hkey p
    rwa [hA, hB] at hp
  -- `δ(Q) ≥ 3`
  have hQmin : ∀ A : ↥(Yy : Set W), 3 ≤ Q.degree A := by
    intro A
    let iy : W → ↥(Yy : Set W) := fun w =>
      if h : w = y then ⟨x, hxY⟩ else ⟨w, (hme w).mpr h⟩
    have hiy : ∀ (w : W) (hw : w ≠ y), iy w = ⟨w, (hme w).mpr hw⟩ := by
      intro w hw; simp only [iy]; rw [dif_neg hw]
    have hstep1 : ∀ w ∈ (H.neighborFinset A.1).erase y, iy w ∈ Q.neighborFinset A := by
      intro w hw
      have hwy : w ≠ y := (Finset.mem_erase.mp hw).1
      have hwA : H.Adj A.1 w := (H.mem_neighborFinset A.1 w).mp (Finset.mem_erase.mp hw).2
      rw [Q.mem_neighborFinset]
      rw [hiy w hwy]
      refine ⟨?_, Or.inl hwA⟩
      intro h
      have h1 : A.1 = w := (Subtype.ext_iff.mp h)
      exact H.loopless.irrefl w (h1 ▸ hwA)
    have hinj1 : Set.InjOn iy ↑((H.neighborFinset A.1).erase y) := by
      intro w1 hw1 w2 hw2 heq
      have h1 : w1 ≠ y := (Finset.mem_erase.mp hw1).1
      have h2 : w2 ≠ y := (Finset.mem_erase.mp hw2).1
      rw [hiy w1 h1, hiy w2 h2] at heq
      exact Subtype.ext_iff.mp heq
    have hcard1 : ((H.neighborFinset A.1).erase y).card ≤ (Q.neighborFinset A).card := by
      have hsub : ((H.neighborFinset A.1).erase y).image iy ⊆ Q.neighborFinset A := by
        intro u hu
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
        exact hstep1 w hw
      have h1 := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injOn hinj1] at h1
    have hyNcard : ∀ (hyA : H.Adj y A.1),
        ((H.neighborFinset A.1).erase y).card = H.degree A.1 - 1 := by
      intro hyA
      rw [Finset.card_erase_of_mem ((H.mem_neighborFinset A.1 y).mpr hyA.symm),
        H.card_neighborFinset_eq_degree]
    by_cases hAx : A.1 = x
    · -- `A = ⟨x⟩`
      have hAeq : A = ⟨x, hxY⟩ := Subtype.ext hAx
      have hstep3 : ∀ w ∈ ((H.neighborFinset x ∪ H.neighborFinset y).erase x).erase y,
          iy w ∈ Q.neighborFinset A := by
        intro w hw
        obtain ⟨hwy, hwU⟩ := Finset.mem_erase.mp hw
        obtain ⟨hwx', hwU'⟩ := Finset.mem_erase.mp hwU
        have hwadj : H.Adj x w ∨ H.Adj y w := by
          rcases Finset.mem_union.mp hwU' with h | h
          · exact Or.inl ((H.mem_neighborFinset x w).mp h)
          · exact Or.inr ((H.mem_neighborFinset y w).mp h)
        rw [Q.mem_neighborFinset]
        rw [hiy w hwy]
        refine ⟨?_, ?_⟩
        · intro h
          have h1 : A.1 = w := Subtype.ext_iff.mp h
          exact hwx' (by rw [← h1]; exact hAx)
        · rw [hAeq]
          rcases hwadj with h1 | h1
          · exact Or.inl h1
          · exact Or.inr (Or.inl ⟨rfl, h1⟩)
      have hinj3 : Set.InjOn iy ↑(((H.neighborFinset x ∪ H.neighborFinset y).erase x).erase y) := by
        intro w1 hw1 w2 hw2 heq
        have h1 : w1 ≠ y := (Finset.mem_erase.mp hw1).1
        have h2 : w2 ≠ y := (Finset.mem_erase.mp hw2).1
        rw [hiy w1 h1, hiy w2 h2] at heq
        exact Subtype.ext_iff.mp heq
      have hsub : (((H.neighborFinset x ∪ H.neighborFinset y).erase x).erase y).image iy ⊆
          Q.neighborFinset A := by
        intro u hu
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
        exact hstep3 w hw
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn hinj3] at h1
      rw [← Q.card_neighborFinset_eq_degree]
      exact le_trans hunion h1
    · -- `A.1 ≠ x`
      by_cases hyA : H.Adj y A.1
      · by_cases hxA : H.Adj x A.1
        · have hdeg4 : 4 ≤ H.degree A.1 := hcommon A.1 hxA hyA
          have hc := hyNcard hyA
          rw [← Q.card_neighborFinset_eq_degree]
          omega
        · -- add `x`
          have hxy' : iy x = ⟨x, (hme x).mpr hxyne⟩ := hiy x hxyne
          have hxQ : iy x ∈ Q.neighborFinset A := by
            rw [hxy', Q.mem_neighborFinset]
            refine ⟨?_, Or.inr (Or.inr ⟨rfl, hyA⟩)⟩
            intro h
            exact hAx (Subtype.ext_iff.mp h)
          have hxnot : iy x ∉ ((H.neighborFinset A.1).erase y).image iy := by
            intro h
            obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp h
            have hw1 : w ≠ y := (Finset.mem_erase.mp hw).1
            rw [hiy w hw1, hiy x hxyne] at hwe
            have hwx : w = x := Subtype.ext_iff.mp hwe
            rw [hwx] at hw
            exact hxA ((H.mem_neighborFinset A.1 x).mp (Finset.mem_erase.mp hw).2).symm
          have hsub2 : insert (iy x) (((H.neighborFinset A.1).erase y).image iy) ⊆
              Q.neighborFinset A := by
            intro u hu
            rcases Finset.mem_insert.mp hu with rfl | hu'
            · exact hxQ
            · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu'
              exact hstep1 w hw
          have h2 := Finset.card_le_card hsub2
          rw [Finset.card_insert_of_notMem hxnot, Finset.card_image_of_injOn hinj1] at h2
          have hc := hyNcard hyA
          rw [← Q.card_neighborFinset_eq_degree]
          have hh := hmin A.1
          omega
      · -- `y ∉ N(A.1)`
        have hyN : y ∉ H.neighborFinset A.1 :=
          fun h => hyA ((H.mem_neighborFinset A.1 y).mp h).symm
        have hce : (H.neighborFinset A.1).erase y = H.neighborFinset A.1 :=
          Finset.erase_eq_of_notMem hyN
        rw [hce, H.card_neighborFinset_eq_degree] at hcard1
        rw [← Q.card_neighborFinset_eq_degree]
        have h3 := hmin A.1
        omega
  by_cases hay : a = y
  · rw [hay]
    obtain ⟨S', hS'5, hxS', hS'reach, hS'dom⟩ :=
      K10CDS_proved Q hQcard hQconn hQmin (⟨x, hxY⟩ : ↥(Yy : Set W))
    have hxR : x ∈ S'.image Subtype.val :=
      Finset.mem_image.mpr ⟨⟨x, hxY⟩, hxS', rfl⟩
    refine ⟨insert y (S'.image Subtype.val), ?_, Finset.mem_insert_self y _, ?_, ?_⟩
    · have h1 := Finset.card_insert_le y (S'.image Subtype.val)
      have h2 : (S'.image Subtype.val).card ≤ S'.card := Finset.card_image_le
      omega
    · intro z hz
      rcases Finset.mem_insert.mp hz with hzy0 | hzR
      · rw [hzy0]; exact rIn_refl H _ (Finset.mem_insert_self y _)
      · obtain ⟨s', hs'S', rfl⟩ := Finset.mem_image.mp hzR
        obtain ⟨w, hw⟩ := hS'reach s' hs'S'
        have h1 : ReachIn H (insert y (S'.image Subtype.val)) s'.1 x :=
          Qwalk_lift_with_y H x y hxy Yy hme Q hQ S' w hw
        have hxm : x ∈ (insert y (S'.image Subtype.val) : Finset W) :=
          Finset.mem_insert_of_mem hxR
        have hym : y ∈ (insert y (S'.image Subtype.val) : Finset W) :=
          Finset.mem_insert_self y _
        exact rIn_trans H _ h1 (rIn_step H _ hxm hym hxy)
    · intro z
      by_cases hzy : z = y
      · exact Or.inl (by rw [hzy]; exact Finset.mem_insert_self y _)
      · have hzY : z ∈ Yy := (hme z).mpr hzy
        have hd := hS'dom (⟨z, hzY⟩ : ↥(Yy : Set W))
        rcases hd with hmem | ⟨d, hdS', hadj⟩
        · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨z, hzY⟩, hmem, rfl⟩))
        · rcases (hQ _ _).mp hadj with ⟨hne, h1 | ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
          · exact Or.inr ⟨d.1, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨d, hdS', rfl⟩), h1⟩
          · exact Or.inr ⟨y, Finset.mem_insert_self y _, by rw [show z = x from h2]; exact hxy⟩
          · exact Or.inr ⟨y, Finset.mem_insert_self y _, h3.symm⟩
  · -- `a ≠ y`
    have haY : a ∈ Yy := (hme a).mpr hay
    obtain ⟨S', hS'5, haS', hS'reach, hS'dom⟩ :=
      K10CDS_proved Q hQcard hQconn hQmin (⟨a, haY⟩ : ↥(Yy : Set W))
    have haR : a ∈ S'.image Subtype.val :=
      Finset.mem_image.mpr ⟨⟨a, haY⟩, haS', rfl⟩
    by_cases hxS' : (⟨x, hxY⟩ : ↥(Yy : Set W)) ∈ S'
    · -- `x ∈ R`: `S = {y} ∪ R`
      have hxR : x ∈ S'.image Subtype.val := Finset.mem_image.mpr ⟨⟨x, hxY⟩, hxS', rfl⟩
      refine ⟨insert y (S'.image Subtype.val), ?_, ?_, ?_, ?_⟩
      · have h1 := Finset.card_insert_le y (S'.image Subtype.val)
        have h2 : (S'.image Subtype.val).card ≤ S'.card := Finset.card_image_le
        omega
      · exact Finset.mem_insert_of_mem haR
      · intro z hz
        rcases Finset.mem_insert.mp hz with hzy0 | hzR
        · rw [hzy0]
          obtain ⟨w, hw⟩ := hS'reach ⟨x, hxY⟩ hxS'
          have h1 : ReachIn H (insert y (S'.image Subtype.val)) x a :=
            Qwalk_lift_with_y H x y hxy Yy hme Q hQ S' w hw
          have hxm : x ∈ (insert y (S'.image Subtype.val) : Finset W) :=
            Finset.mem_insert_of_mem hxR
          have hym : y ∈ (insert y (S'.image Subtype.val) : Finset W) :=
            Finset.mem_insert_self y _
          exact rIn_trans H _ (rIn_step H _ hym hxm hxy.symm) h1
        · obtain ⟨s', hs'S', rfl⟩ := Finset.mem_image.mp hzR
          obtain ⟨w, hw⟩ := hS'reach s' hs'S'
          exact Qwalk_lift_with_y H x y hxy Yy hme Q hQ S' w hw
      · intro z
        by_cases hzy : z = y
        · exact Or.inl (by rw [hzy]; exact Finset.mem_insert_self y _)
        · have hzY : z ∈ Yy := (hme z).mpr hzy
          have hd := hS'dom (⟨z, hzY⟩ : ↥(Yy : Set W))
          rcases hd with hmem | ⟨d, hdS', hadj⟩
          · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨z, hzY⟩, hmem, rfl⟩))
          · rcases (hQ _ _).mp hadj with ⟨hne, h1 | ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
            · exact Or.inr ⟨d.1, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨d, hdS', rfl⟩),
                h1⟩
            · exact Or.inr ⟨y, Finset.mem_insert_self y _, by rw [show z = x from h2]; exact hxy⟩
            · exact Or.inr ⟨y, Finset.mem_insert_self y _, h3.symm⟩
    · -- `x ∉ R`
      have hreachR : ∀ r' ∈ S'.image Subtype.val, ReachIn H (S'.image Subtype.val) r' a := by
        intro r' hr'
        obtain ⟨s', hs'S', rfl⟩ := Finset.mem_image.mp hr'
        obtain ⟨w, hw⟩ := hS'reach s' hs'S'
        exact Qwalk_lift_no_x H x y hxy Yy hme hxY Q hQ S' hxS' w hw
      by_cases hxadj : ∃ r ∈ S'.image Subtype.val, H.Adj x r
      · obtain ⟨r, hrR, hxr⟩ := hxadj
        refine ⟨insert x (S'.image Subtype.val), ?_, ?_, ?_, ?_⟩
        · have h1 := Finset.card_insert_le x (S'.image Subtype.val)
          have h2 : (S'.image Subtype.val).card ≤ S'.card := Finset.card_image_le
          omega
        · exact Finset.mem_insert_of_mem haR
        · intro z hz
          rcases Finset.mem_insert.mp hz with hzx0 | hzR
          · rw [hzx0]
            have hrm : r ∈ (insert x (S'.image Subtype.val) : Finset W) :=
              Finset.mem_insert_of_mem hrR
            have hxm : x ∈ (insert x (S'.image Subtype.val) : Finset W) :=
              Finset.mem_insert_self x _
            have hra : ReachIn H (insert x (S'.image Subtype.val)) r a :=
              reachIn_mono (Finset.subset_insert x _) (hreachR r hrR)
            exact rIn_trans H _ (rIn_step H _ hxm hrm hxr) hra
          · exact reachIn_mono (Finset.subset_insert x _) (hreachR z hzR)
        · intro z
          by_cases hzx : z = x
          · exact Or.inl (by rw [hzx]; exact Finset.mem_insert_self x _)
          · by_cases hzy : z = y
            · refine Or.inr ⟨x, Finset.mem_insert_self x _, ?_⟩
              rw [hzy]
              exact hxy.symm
            · have hzY : z ∈ Yy := (hme z).mpr hzy
              have hd := hS'dom (⟨z, hzY⟩ : ↥(Yy : Set W))
              rcases hd with hmem | ⟨d', hd', hadj⟩
              · exact Or.inl (Finset.mem_insert_of_mem
                  (Finset.mem_image.mpr ⟨⟨z, hzY⟩, hmem, rfl⟩))
              · rcases (hQ _ _).mp hadj with ⟨hne, h1 | ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
                · exact Or.inr ⟨d'.1, Finset.mem_insert_of_mem
                    (Finset.mem_image.mpr ⟨d', hd', rfl⟩), h1⟩
                · exact absurd (show z = x from h2) hzx
                · exact absurd (by
                    rw [show d' = ⟨x, hxY⟩ from Subtype.ext h2] at hd'
                    exact hd') hxS'
      · push Not at hxadj
        have hxdom := hS'dom (⟨x, hxY⟩ : ↥(Yy : Set W))
        obtain ⟨d, hdS', hyd⟩ : ∃ d ∈ S', H.Adj y d.1 := by
          rcases hxdom with hmem | ⟨d, hd, hadj⟩
          · exact absurd hmem hxS'
          · rcases (hQ _ _).mp hadj with ⟨hne, h1 | ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
            · exact absurd h1 (hxadj d.1 (Finset.mem_image.mpr ⟨d, hd, rfl⟩))
            · exact ⟨d, hd, h3⟩
            · exact absurd (by
                rw [show d = ⟨x, hxY⟩ from Subtype.ext h2] at hd
                exact hd) hxS'
        have hdR : d.1 ∈ S'.image Subtype.val := Finset.mem_image.mpr ⟨d, hdS', rfl⟩
        by_cases hS'4 : S'.card ≤ 4
        · -- `S = {y, x} ∪ R`
          refine ⟨insert y (insert x (S'.image Subtype.val)), ?_, ?_, ?_, ?_⟩
          · have h1 : (insert y (insert x (S'.image Subtype.val))).card
                ≤ (insert x (S'.image Subtype.val)).card + 1 := Finset.card_insert_le _ _
            have h2 : (insert x (S'.image Subtype.val)).card
                ≤ (S'.image Subtype.val).card + 1 := Finset.card_insert_le _ _
            have h3 : (S'.image Subtype.val).card ≤ S'.card := Finset.card_image_le
            omega
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem haR)
          · intro z hz
            have hsub : (S'.image Subtype.val) ⊆
                (insert y (insert x (S'.image Subtype.val)) : Finset W) := by
              intro u hu
              exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)
            have hxm : x ∈ (insert y (insert x (S'.image Subtype.val)) : Finset W) :=
              Finset.mem_insert_of_mem (Finset.mem_insert_self x _)
            have hym : y ∈ (insert y (insert x (S'.image Subtype.val)) : Finset W) :=
              Finset.mem_insert_self y _
            have hdm : d.1 ∈ (insert y (insert x (S'.image Subtype.val)) : Finset W) := hsub hdR
            have hda : ReachIn H (insert y (insert x (S'.image Subtype.val))) d.1 a :=
              reachIn_mono hsub (hreachR d.1 hdR)
            have hya : ReachIn H (insert y (insert x (S'.image Subtype.val))) y a :=
              rIn_trans H _ (rIn_step H _ hym hdm hyd) hda
            have hxa : ReachIn H (insert y (insert x (S'.image Subtype.val))) x a :=
              rIn_trans H _ (rIn_step H _ hxm hym hxy) hya
            rcases Finset.mem_insert.mp hz with hzy | hz2
            · rw [hzy]; exact hya
            · rcases Finset.mem_insert.mp hz2 with hzx | hzR
              · rw [hzx]; exact hxa
              · exact reachIn_mono hsub (hreachR z hzR)
          · intro z
            by_cases hzy : z = y
            · exact Or.inl (by rw [hzy]; exact Finset.mem_insert_self y _)
            · by_cases hzx : z = x
              · exact Or.inl (by rw [hzx]; simp)
              · have hzY : z ∈ Yy := (hme z).mpr hzy
                have hd := hS'dom (⟨z, hzY⟩ : ↥(Yy : Set W))
                rcases hd with hmem | ⟨d', hd', hadj⟩
                · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_image.mpr ⟨⟨z, hzY⟩, hmem, rfl⟩)))
                · rcases (hQ _ _).mp hadj with ⟨hne, h1 | ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
                  · exact Or.inr ⟨d'.1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                      (Finset.mem_image.mpr ⟨d', hd', rfl⟩)), h1⟩
                  · exact absurd (show z = x from h2) hzx
                  · exact Or.inr ⟨y, Finset.mem_insert_self y _, h3.symm⟩
        · -- `|S'| = 5`: `S = {y} ∪ R`
          refine ⟨insert y (S'.image Subtype.val), ?_, ?_, ?_, ?_⟩
          · have h1 := Finset.card_insert_le y (S'.image Subtype.val)
            have h2 : (S'.image Subtype.val).card ≤ S'.card := Finset.card_image_le
            omega
          · exact Finset.mem_insert_of_mem haR
          · intro z hz
            rcases Finset.mem_insert.mp hz with hzy | hzR
            · rw [hzy]
              have hdm : d.1 ∈ (insert y (S'.image Subtype.val) : Finset W) :=
                Finset.mem_insert_of_mem hdR
              have hym : y ∈ (insert y (S'.image Subtype.val) : Finset W) :=
                Finset.mem_insert_self y _
              exact rIn_trans H _ (rIn_step H _ hym hdm hyd)
                (reachIn_mono (Finset.subset_insert y _) (hreachR d.1 hdR))
            · exact reachIn_mono (Finset.subset_insert y _) (hreachR z hzR)
          · intro z
            by_cases hzy : z = y
            · exact Or.inl (by rw [hzy]; exact Finset.mem_insert_self y _)
            · by_cases hzx : z = x
              · exact Or.inr ⟨y, Finset.mem_insert_self y _, by rw [hzx]; exact hxy⟩
              · have hzY : z ∈ Yy := (hme z).mpr hzy
                have hd := hS'dom (⟨z, hzY⟩ : ↥(Yy : Set W))
                rcases hd with hmem | ⟨d', hd', hadj⟩
                · exact Or.inl (Finset.mem_insert_of_mem
                    (Finset.mem_image.mpr ⟨⟨z, hzY⟩, hmem, rfl⟩))
                · rcases (hQ _ _).mp hadj with ⟨hne, h1 | ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
                  · exact Or.inr ⟨d'.1, Finset.mem_insert_of_mem
                      (Finset.mem_image.mpr ⟨d', hd', rfl⟩), h1⟩
                  · exact absurd (show z = x from h2) hzx
                  · exact Or.inr ⟨y, Finset.mem_insert_self y _, h3.symm⟩

/-! ### Rule H: a hub (`6 ≤ deg v`) -/

private lemma rin2' {W : Type*} [DecidableEq W] (H : SimpleGraph W) (S : Finset W)
    {x y z : W} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (h1 : H.Adj x y) (h2 : H.Adj y z) : ReachIn H S x z :=
  rIn_trans H S (rIn_step H S hx hy h1) (rIn_step H S hy hz h2)

private lemma rin3' {W : Type*} [DecidableEq W] (H : SimpleGraph W) (S : Finset W)
    {x y z t : W} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (ht : t ∈ S)
    (h1 : H.Adj x y) (h2 : H.Adj y z) (h3 : H.Adj z t) : ReachIn H S x t :=
  rIn_trans H S (rIn_step H S hx hy h1)
    (rIn_trans H S (rIn_step H S hy hz h2) (rIn_step H S hz ht h3))

private lemma rin4' {W : Type*} [DecidableEq W] (H : SimpleGraph W) (S : Finset W)
    {x y z t u : W} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (ht : t ∈ S) (hu : u ∈ S)
    (h1 : H.Adj x y) (h2 : H.Adj y z) (h3 : H.Adj z t) (h4 : H.Adj t u) : ReachIn H S x u :=
  rIn_trans H S (rIn_step H S hx hy h1) (rin3' H S hy hz ht hu h2 h3 h4)

private lemma card_finset_le_2 {W : Type*} [DecidableEq W] (a b : W) :
    ({a, b} : Finset W).card ≤ 2 := by
  have h1 := Finset.card_insert_le a ({b} : Finset W)
  rw [Finset.card_singleton] at h1
  omega

private lemma card_finset_le_3 {W : Type*} [DecidableEq W] (a b c : W) :
    ({a, b, c} : Finset W).card ≤ 3 := by
  have h1 := Finset.card_insert_le a ({b, c} : Finset W)
  have h2 := card_finset_le_2 b c
  omega

private lemma card_finset_le_4 {W : Type*} [DecidableEq W] (a b c d : W) :
    ({a, b, c, d} : Finset W).card ≤ 4 := by
  have h1 := Finset.card_insert_le a ({b, c, d} : Finset W)
  have h2 := card_finset_le_3 b c d
  omega

private lemma card_finset_le_6 {W : Type*} [DecidableEq W] (a b c d e f : W) :
    ({a, b, c, d, e, f} : Finset W).card ≤ 6 := by
  have h1 := Finset.card_insert_le a ({b, c, d, e, f} : Finset W)
  have h2 := Finset.card_insert_le b ({c, d, e, f} : Finset W)
  have h3 := card_finset_le_4 c d e f
  omega

/-- A walk from a vertex in `P` to a vertex outside `P` crosses an edge leaving `P`. -/
private lemma exists_cross_of_walk {W : Type*} (H : SimpleGraph W) (P : Finset W) :
    ∀ {x y : W} (q : H.Walk x y), x ∈ P → y ∉ P → ∃ w ∈ P, ∃ z, z ∉ P ∧ H.Adj w z
  | _, _, .nil, hx, hy => absurd hx hy
  | _, _, @SimpleGraph.Walk.cons _ _ x y' z hxy rest, hx, hy => by
      by_cases hy' : y' ∈ P
      · exact exists_cross_of_walk H P rest hy' hy
      · exact ⟨x, hx, y', hy', hxy⟩

private lemma connC_at {W : Type*} [DecidableEq W] (H : SimpleGraph W) (S : Finset W)
    {v a : W} (hv : v ∈ S) (ha : a ∈ S) (hva : H.Adj v a)
    (h : ∀ z ∈ S, z = v ∨ z = a ∨ H.Adj v z ∨ ∃ u ∈ S, H.Adj z u ∧ H.Adj v u) :
    ∀ z ∈ S, ReachIn H S z a := by
  intro z hz
  rcases h z hz with rfl | rfl | hvz | ⟨u, huS, hzu, hvu⟩
  · exact rIn_step H S hv ha hva
  · exact rIn_refl H S ha
  · exact rin2' H S hz hv ha hvz.symm hva
  · exact rin3' H S hz huS hv ha hzu hvu.symm hva

private lemma connW_at {W : Type*} [DecidableEq W] (H : SimpleGraph W) (S : Finset W)
    {v a ua : W} (hv : v ∈ S) (ha : a ∈ S) (hua : ua ∈ S)
    (hva : H.Adj v ua) (hua_a : H.Adj a ua)
    (h : ∀ z ∈ S, z = v ∨ z = a ∨ H.Adj v z ∨ H.Adj a z ∨ ∃ u ∈ S, H.Adj z u ∧ H.Adj v u) :
    ∀ z ∈ S, ReachIn H S z a := by
  intro z hz
  rcases h z hz with rfl | rfl | hvz | haz | ⟨u, huS, hzu, hvu⟩
  · exact rin2' H S hv hua ha hva hua_a.symm
  · exact rIn_refl H S ha
  · exact rin3' H S hz hv hua ha hvz.symm hva hua_a.symm
  · exact rIn_step H S hz ha haz.symm
  · exact rin4' H S hz huS hv hua ha hzu hvu.symm hva hua_a.symm

/-- **Rule H — a hub gives a `CDS` through every `a`**: if some vertex `v` has
`deg v ≥ 6`, then every `a` lies in a connected dominating set of size `≤ 6`. -/
theorem K11CDS_at_of_hub {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 11) (hconn : H.Connected)
    (hmin : ∀ x, 3 ≤ H.degree x) (a v : W) (hdeg : 6 ≤ H.degree v) :
    ∃ S : Finset W, S.card ≤ 6 ∧ a ∈ S ∧
      (∀ x ∈ S, ReachIn H S x a) ∧ (∀ x : W, x ∈ S ∨ ∃ d ∈ S, H.Adj x d) := by
  classical
  by_cases hav : a = v
  · rw [hav]
    exact K11CDS_deg_ge6 H hcard hconn hmin v hdeg
  let C : Finset W := H.neighborFinset v
  let W0 : Finset W := Finset.univ \ insert v C
  have hC : ∀ x : W, x ∈ C ↔ H.Adj v x := fun x => H.mem_neighborFinset v x
  have hvC : v ∉ C := by
    intro h; exact H.loopless.irrefl v ((hC v).mp h)
  have hW0 : ∀ x : W, x ∈ W0 ↔ x ≠ v ∧ ¬ H.Adj v x := by
    intro x
    show x ∈ Finset.univ \ insert v C ↔ x ≠ v ∧ ¬ H.Adj v x
    rw [Finset.mem_sdiff, Finset.mem_insert]
    simp only [Finset.mem_univ, true_and]
    constructor
    · rintro h; exact ⟨fun hx => h (Or.inl hx), fun hx => h (Or.inr ((hC x).mpr hx))⟩
    · rintro ⟨h1, h2⟩; intro h; rcases h with h | h
      · exact h1 h
      · exact h2 ((hC x).mp h)
  have hW0card : W0.card = 10 - H.degree v := by
    have h1 : W0.card = (Finset.univ : Finset W).card - (insert v C).card := by
      show (Finset.univ \ insert v C).card = _
      rw [Finset.card_sdiff]
      simp
    rw [Finset.card_univ, hcard, Finset.card_insert_of_notMem hvC, H.card_neighborFinset_eq_degree] at h1
    omega
  have hW0le4 : W0.card ≤ 4 := by omega
  have hW0v : ∀ x ∈ W0, x ≠ v := fun x hx => ((hW0 x).mp hx).1
  have hW0nv : ∀ x ∈ W0, ¬ H.Adj v x := fun x hx => ((hW0 x).mp hx).2
  have hNsub : ∀ w ∈ W0, ∀ x : W, H.Adj w x → x ∈ C ∨ x ∈ W0 := by
    intro w hw x hwx
    by_cases hxC : x ∈ C
    · exact Or.inl hxC
    · refine Or.inr ((hW0 x).mpr ⟨?_, fun h => hxC ((hC x).mpr h)⟩)
      intro hxv
      rw [hxv] at hwx
      exact hW0nv w hw hwx.symm
  have hBcard : ∀ w ∈ W0, 4 - W0.card ≤ (H.neighborFinset w ∩ C).card := by
    intro w hw
    have hk1 : 1 ≤ W0.card := Finset.card_pos.mpr ⟨w, hw⟩
    have hsum : (H.neighborFinset w ∩ C).card + (H.neighborFinset w ∩ W0).card
        = (H.neighborFinset w).card := by
      have hdisj : Disjoint (H.neighborFinset w ∩ C) (H.neighborFinset w ∩ W0) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_inter] at hx1 hx2
        have hxnot : x ∉ insert v C := (Finset.mem_sdiff.mp hx2.2).2
        exact hxnot (Finset.mem_insert_of_mem hx1.2)
      have himage : (H.neighborFinset w ∩ C) ∪ (H.neighborFinset w ∩ W0)
          = H.neighborFinset w := by
        ext x
        constructor
        · intro hx
          rcases Finset.mem_union.mp hx with h | h <;> exact (Finset.mem_inter.mp h).1
        · intro hx
          rcases hNsub w hw x ((H.mem_neighborFinset w x).mp hx) with h | h
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hx, h⟩))
          · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hx, h⟩))
      conv_rhs => rw [← himage]
      exact (Finset.card_union_of_disjoint hdisj).symm
    have hle : (H.neighborFinset w ∩ W0).card ≤ W0.card - 1 := by
      have hsub : H.neighborFinset w ∩ W0 ⊆ W0.erase w := by
        intro x hx
        rw [Finset.mem_inter] at hx
        refine Finset.mem_erase.mpr ⟨?_, hx.2⟩
        intro hxw
        rw [hxw] at hx
        exact H.loopless.irrefl w ((H.mem_neighborFinset w w).mp hx.1)
      have h1 := Finset.card_le_card hsub
      rwa [Finset.card_erase_of_mem hw] at h1
    have hcardN : (H.neighborFinset w).card = H.degree w := H.card_neighborFinset_eq_degree w
    have hdegw := hmin w
    omega
  have hiso : ∀ (w : W) (hw : w ∈ W0), W0.card = 4 → (H.neighborFinset w ∩ C).card = 0 →
      ∀ y ∈ W0, y ≠ w → H.Adj w y := by
    intro w hw hk h0 y hy hyw
    have hNsubW : H.neighborFinset w ⊆ W0 := by
      intro x hx
      rcases hNsub w hw x ((H.mem_neighborFinset w x).mp hx) with h | h
      · exfalso
        have hx1 : x ∈ H.neighborFinset w ∩ C := Finset.mem_inter.mpr ⟨hx, h⟩
        have hp := Finset.card_pos.mpr ⟨x, hx1⟩
        omega
      · exact h
    have hsube : H.neighborFinset w ⊆ W0.erase w := by
      intro x hx
      rw [Finset.mem_erase]
      refine ⟨?_, hNsubW hx⟩
      intro hxw
      rw [hxw] at hx
      exact H.loopless.irrefl w ((H.mem_neighborFinset w w).mp hx)
    have hle : (H.neighborFinset w).card ≤ (W0.erase w).card := Finset.card_le_card hsube
    rw [Finset.card_erase_of_mem hw, hk] at hle
    have hcardN : (H.neighborFinset w).card = H.degree w := H.card_neighborFinset_eq_degree w
    have h3 := hmin w
    have hcard3 : (H.neighborFinset w).card = 3 := by omega
    have heq : H.neighborFinset w = W0.erase w := by
      refine Finset.eq_of_subset_of_card_le hsube ?_
      rw [hcard3, Finset.card_erase_of_mem hw, hk]
    rw [← H.mem_neighborFinset w y, heq]
    exact Finset.mem_erase.mpr ⟨hyw, hy⟩
  have hex_of_nonempty : W0.Nonempty → ∃ w ∈ W0, ∃ c ∈ C, H.Adj w c := by
    intro hne
    obtain ⟨w0, hw0⟩ := hne
    obtain ⟨p⟩ := hconn w0 v
    have hvW0 : v ∉ W0 := fun h => hW0v v h rfl
    obtain ⟨w, hw, z, hz, hwz⟩ := exists_cross_of_walk H W0 p hw0 hvW0
    have hzC : z ∈ C := by
      by_cases hzv : z = v
      · exfalso; rw [hzv] at hwz; exact hW0nv w hw hwz.symm
      · by_cases hzc : z ∈ C
        · exact hzc
        · exact absurd ((hW0 z).mpr ⟨hzv, fun h => hzc ((hC z).mpr h)⟩) hz
    exact ⟨w, hw, z, hzC, hwz⟩
  have hk : W0.card = 0 ∨ W0.card = 1 ∨ W0.card = 2 ∨ W0.card = 3 ∨ W0.card = 4 := by omega
  by_cases haC : a ∈ C
  · -- ################ `a ∈ C` ################
    have hva : H.Adj v a := (hC a).mp haC
    by_cases hall : ∀ w ∈ W0, (H.neighborFinset w ∩ C).Nonempty
    · -- every `w ∈ W0` has a `C`-neighbour: use a choice function
      let f : W → W := fun w => if h : w ∈ W0 then Classical.choose (hall w h) else v
      have hfw : ∀ w (hw : w ∈ W0), f w ∈ H.neighborFinset w ∩ C := by
        intro w hw
        simp only [f]
        rw [dif_pos hw]
        exact Classical.choose_spec (hall w hw)
      refine ⟨insert v (insert a (W0.image f)), ?_, by simp, ?_, ?_⟩
      · have h1 := Finset.card_insert_le v (insert a (W0.image f))
        have h2 := Finset.card_insert_le a (W0.image f)
        have h3 : (W0.image f).card ≤ W0.card := Finset.card_image_le
        omega
      · exact connC_at H _ (by simp) (by simp) hva (by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_image] at hz
          rcases hz with rfl | rfl | ⟨w, hw, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl ((hC (f w)).mp (Finset.mem_inter.mp (hfw w hw)).2))))
      · intro x
        by_cases hxv : x = v
        · exact Or.inl (by rw [hxv]; simp)
        · by_cases hxW : x ∈ W0
          · refine Or.inr ⟨f x, ?_, ?_⟩
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_image.mpr ⟨x, hxW, rfl⟩))
            · exact (H.mem_neighborFinset x (f x)).mp (Finset.mem_inter.mp (hfw x hxW)).1
          · have hxC : x ∈ C := by
              by_contra hc
              exact hxW ((hW0 x).mpr ⟨hxv, fun had => hc ((hC x).mpr had)⟩)
            exact Or.inr ⟨v, Finset.mem_insert_self v _, ((hC x).mp hxC).symm⟩
    · -- some `w0 ∈ W0` has no `C`-neighbour: then `k = 4` and `w0 ~` all of `W0 ∖ {w0}`
      have h1 : ∃ w ∈ W0, ¬ (H.neighborFinset w ∩ C).Nonempty := by
        by_contra hc
        apply hall
        intro w hw
        by_contra h'
        exact hc ⟨w, hw, h'⟩
      obtain ⟨w0, hw0, hB0⟩ := h1
      have h0card : (H.neighborFinset w0 ∩ C).card = 0 := by
        by_contra h
        exact hB0 (Finset.card_pos.mp (by omega : 0 < (H.neighborFinset w0 ∩ C).card))
      have hk4' : W0.card = 4 := by
        have h := hBcard w0 hw0
        have hk1 : 1 ≤ W0.card := Finset.card_pos.mpr ⟨w0, hw0⟩
        omega
      have hisow0 : ∀ y ∈ W0, y ≠ w0 → H.Adj w0 y := hiso w0 hw0 hk4' h0card
      have herase : (W0.erase w0).card = 3 := by
        rw [Finset.card_erase_of_mem hw0, hk4']
      obtain ⟨p, q, r, hpq, hpr, hqr, hEq⟩ := Finset.card_eq_three.mp herase
      have hmp : p ∈ W0.erase w0 := by rw [hEq]; simp
      have hmq : q ∈ W0.erase w0 := by rw [hEq]; simp
      have hmr : r ∈ W0.erase w0 := by rw [hEq]; simp
      have hqW : q ∈ W0 := (Finset.mem_erase.mp hmq).2
      have hrW : r ∈ W0 := (Finset.mem_erase.mp hmr).2
      have hpW : p ∈ W0 := (Finset.mem_erase.mp hmp).2
      have hqw : q ≠ w0 := (Finset.mem_erase.mp hmq).1
      have hrw : r ≠ w0 := (Finset.mem_erase.mp hmr).1
      have hpw : p ≠ w0 := (Finset.mem_erase.mp hmp).1
      set G : Finset W := W0.filter (fun w => (H.neighborFinset w ∩ C).Nonempty) with hG
      have hGsub : ∀ w ∈ G, w ∈ W0 ∧ (H.neighborFinset w ∩ C).Nonempty := by
        intro w hw; exact (Finset.mem_filter.mp hw)
      have hGnotw0 : w0 ∉ G := by
        intro h; exact hB0 (hGsub w0 h).2
      have hGcard : G.card ≤ 3 := by
        have hsub : G ⊆ W0.erase w0 := by
          intro w hw
          exact Finset.mem_erase.mpr ⟨fun h => hGnotw0 (h ▸ hw), (hGsub w hw).1⟩
        have h1 := Finset.card_le_card hsub
        rw [herase] at h1
        exact h1
      have hGne : G.Nonempty := by
        obtain ⟨wn, hwn, cn, hcnC, hwnc⟩ := hex_of_nonempty ⟨w0, hw0⟩
        exact ⟨wn, Finset.mem_filter.mpr
          ⟨hwn, ⟨cn, Finset.mem_inter.mpr ⟨(H.mem_neighborFinset wn cn).mpr hwnc, hcnC⟩⟩⟩⟩
      by_cases hG2 : 2 ≤ G.card
      · -- two good vertices
        obtain ⟨x1, y1, hxy, hGx, hGy⟩ : ∃ x1 y1, x1 ≠ y1 ∧ x1 ∈ G ∧ y1 ∈ G := by
          rcases (by omega : G.card = 2 ∨ G.card = 3) with h2 | h3
          · obtain ⟨x1, y1, hxy, hGeq⟩ := Finset.card_eq_two.mp h2
            exact ⟨x1, y1, hxy, by rw [hGeq]; simp, by rw [hGeq]; simp⟩
          · obtain ⟨x1, y1, z1, hxy, hxz, hyz, hGeq⟩ := Finset.card_eq_three.mp h3
            exact ⟨x1, y1, hxy, by rw [hGeq]; simp, by rw [hGeq]; simp⟩
        obtain ⟨ux, hux⟩ := (hGsub x1 hGx).2
        obtain ⟨uy, huy⟩ := (hGsub y1 hGy).2
        have hx1W : x1 ∈ W0 := (hGsub x1 hGx).1
        have hy1W : y1 ∈ W0 := (hGsub y1 hGy).1
        have hx1w : x1 ≠ w0 := fun h => hGnotw0 (h ▸ hGx)
        have hy1w : y1 ≠ w0 := fun h => hGnotw0 (h ▸ hGy)
        have hw0x1 : H.Adj w0 x1 := hisow0 x1 hx1W hx1w
        have hx1ux : H.Adj x1 ux := (H.mem_neighborFinset x1 ux).mp (Finset.mem_inter.mp hux).1
        have huxv : H.Adj ux v := ((hC ux).mp (Finset.mem_inter.mp hux).2).symm
        have huyv : H.Adj uy v := ((hC uy).mp (Finset.mem_inter.mp huy).2).symm
        refine ⟨{v, a, w0, x1, ux, uy}, card_finset_le_6 v a w0 x1 ux uy, by simp, ?_, ?_⟩
        · intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
          · exact rIn_step H _ (by simp) (by simp) hva
          · exact rIn_refl H _ (by simp)
          · exact rin4' H _ (by simp) (by simp) (by simp) (by simp) (by simp)
              hw0x1 hx1ux huxv hva
          · exact rin3' H _ (by simp) (by simp) (by simp) (by simp) hx1ux huxv hva
          · exact rin2' H _ (by simp) (by simp) (by simp) huxv hva
          · exact rin2' H _ (by simp) (by simp) (by simp) huyv hva
        · intro z
          by_cases hzv : z = v
          · exact Or.inl (by rw [hzv]; simp)
          · by_cases hzS : z ∈ ({v, a, w0, x1, ux, uy} : Finset W)
            · exact Or.inl hzS
            · right
              by_cases hzW : z ∈ W0
              · have hzw : z ≠ w0 := fun h => hzS (by rw [h]; simp)
                exact ⟨w0, by simp, (hisow0 z hzW hzw).symm⟩
              · have hzC : z ∈ C := by
                  by_contra hc
                  exact hzW ((hW0 z).mpr ⟨hzv, fun had => hc ((hC z).mpr had)⟩)
                exact ⟨v, by simp, ((hC z).mp hzC).symm⟩
      · -- at most one good vertex
        have hG1 : G.card = 1 := by
          have := Finset.card_pos.mpr hGne
          omega
        obtain ⟨xg, hGeq⟩ := Finset.card_eq_one.mp hG1
        have hxgG : xg ∈ G := by rw [hGeq]; simp
        obtain ⟨ug, hug⟩ := (hGsub xg hxgG).2
        have hxgug : H.Adj xg ug := (H.mem_neighborFinset xg ug).mp (Finset.mem_inter.mp hug).1
        have hugv : H.Adj ug v := ((hC ug).mp (Finset.mem_inter.mp hug).2).symm
        refine ⟨{v, a, xg, ug}, by have := card_finset_le_4 v a xg ug; omega, by simp, ?_, ?_⟩
        · intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact rIn_step H _ (by simp) (by simp) hva
          · exact rIn_refl H _ (by simp)
          · exact rin3' H _ (by simp) (by simp) (by simp) (by simp) hxgug hugv hva
          · exact rin2' H _ (by simp) (by simp) (by simp) hugv hva
        · intro z
          by_cases hzv : z = v
          · exact Or.inl (by rw [hzv]; simp)
          · by_cases hzS : z ∈ ({v, a, xg, ug} : Finset W)
            · exact Or.inl hzS
            · right
              by_cases hzW : z ∈ W0
              · have hzg : ¬ (H.neighborFinset z ∩ C).Nonempty := by
                  intro hgood
                  have hzG : z ∈ G := Finset.mem_filter.mpr ⟨hzW, hgood⟩
                  rw [hGeq, Finset.mem_singleton] at hzG
                  exact hzS (by simp [hzG])
                have h0z : (H.neighborFinset z ∩ C).card = 0 := by
                  by_contra hc
                  exact hzg (Finset.card_pos.mp (by omega : 0 < (H.neighborFinset z ∩ C).card))
                have hzxg : z ≠ xg := fun h => hzS (by rw [h]; simp)
                exact ⟨xg, by simp, hiso z hzW hk4' h0z xg (hGsub xg hxgG).1 (Ne.symm hzxg)⟩
              · have hzC : z ∈ C := by
                  by_contra hc
                  exact hzW ((hW0 z).mpr ⟨hzv, fun had => hc ((hC z).mpr had)⟩)
                exact ⟨v, by simp, ((hC z).mp hzC).symm⟩
  · -- ################ `a ∉ C`, so `a ∈ W0` ################
    have haW : a ∈ W0 := by
      refine (hW0 a).mpr ⟨hav, ?_⟩
      intro had; exact haC ((hC a).mpr had)
    by_cases hall : ∀ w ∈ W0, (H.neighborFinset w ∩ C).Nonempty
    · -- every `w ∈ W0` has a `C`-neighbour: choice function
      let f : W → W := fun w => if h : w ∈ W0 then Classical.choose (hall w h) else v
      have hfw : ∀ w (hw : w ∈ W0), f w ∈ H.neighborFinset w ∩ C := by
        intro w hw
        simp only [f]
        rw [dif_pos hw]
        exact Classical.choose_spec (hall w hw)
      have hfaW : f a ∈ H.neighborFinset a ∩ C := hfw a haW
      have hfav : H.Adj v (f a) := (hC (f a)).mp (Finset.mem_inter.mp hfaW).2
      have hfaa : H.Adj a (f a) := (H.mem_neighborFinset a (f a)).mp (Finset.mem_inter.mp hfaW).1
      refine ⟨insert v (insert a (W0.image f)), ?_, by simp, ?_, ?_⟩
      · have h1 := Finset.card_insert_le v (insert a (W0.image f))
        have h2 := Finset.card_insert_le a (W0.image f)
        have h3 : (W0.image f).card ≤ W0.card := Finset.card_image_le
        omega
      · exact connW_at H _ (by simp) (by simp)
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨a, haW, rfl⟩))) hfav hfaa (by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_image] at hz
          rcases hz with rfl | rfl | ⟨w, hw, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl ((hC (f w)).mp (Finset.mem_inter.mp (hfw w hw)).2))))
      · intro x
        by_cases hxv : x = v
        · exact Or.inl (by rw [hxv]; simp)
        · by_cases hxW : x ∈ W0
          · refine Or.inr ⟨f x, ?_, ?_⟩
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_image.mpr ⟨x, hxW, rfl⟩))
            · exact (H.mem_neighborFinset x (f x)).mp (Finset.mem_inter.mp (hfw x hxW)).1
          · have hxC : x ∈ C := by
              by_contra hc
              exact hxW ((hW0 x).mpr ⟨hxv, fun had => hc ((hC x).mpr had)⟩)
            exact Or.inr ⟨v, Finset.mem_insert_self v _, ((hC x).mp hxC).symm⟩
    · -- some `w0 ∈ W0` has no `C`-neighbour: `k = 4`, `w0 ~` all of `W0 ∖ {w0}`
      have h1 : ∃ w ∈ W0, ¬ (H.neighborFinset w ∩ C).Nonempty := by
        by_contra hc
        apply hall
        intro w hw
        by_contra h'
        exact hc ⟨w, hw, h'⟩
      obtain ⟨w0, hw0, hB0⟩ := h1
      have h0card : (H.neighborFinset w0 ∩ C).card = 0 := by
        by_contra h
        exact hB0 (Finset.card_pos.mp (by omega : 0 < (H.neighborFinset w0 ∩ C).card))
      have hk4' : W0.card = 4 := by
        have h := hBcard w0 hw0
        have hk1 : 1 ≤ W0.card := Finset.card_pos.mpr ⟨w0, hw0⟩
        omega
      have hisow0 : ∀ y ∈ W0, y ≠ w0 → H.Adj w0 y := hiso w0 hw0 hk4' h0card
      have herase : (W0.erase a).card = 3 := by
        rw [Finset.card_erase_of_mem haW, hk4']
      obtain ⟨p, q, r, hpq, hpr, hqr, hEq⟩ := Finset.card_eq_three.mp herase
      have hmp : p ∈ W0.erase a := by rw [hEq]; simp
      have hmq : q ∈ W0.erase a := by rw [hEq]; simp
      have hmr : r ∈ W0.erase a := by rw [hEq]; simp
      have hpW : p ∈ W0 := (Finset.mem_erase.mp hmp).2
      have hqW : q ∈ W0 := (Finset.mem_erase.mp hmq).2
      have hrW : r ∈ W0 := (Finset.mem_erase.mp hmr).2
      have hpa : p ≠ a := (Finset.mem_erase.mp hmp).1
      have hqa : q ≠ a := (Finset.mem_erase.mp hmq).1
      have hra : r ≠ a := (Finset.mem_erase.mp hmr).1
      have hW0eq : W0 = {a, p, q, r} := by
        rw [← Finset.insert_erase haW, hEq]
      by_cases hgooda : (H.neighborFinset a ∩ C).Nonempty
      · -- `a` itself has a `C`-neighbour
        obtain ⟨ua, hua⟩ := hgooda
        have huaa : H.Adj a ua := (H.mem_neighborFinset a ua).mp (Finset.mem_inter.mp hua).1
        have huav : H.Adj v ua := (hC ua).mp (Finset.mem_inter.mp hua).2
        let t : W → W := fun w =>
          if h : (H.neighborFinset w ∩ C).Nonempty then Classical.choose h else w
        have ht : ∀ w ∈ W0, w ≠ a →
            t w ∈ H.neighborFinset w ∩ C ∨ (t w = w ∧ H.Adj w a) := by
          intro w hw hwa
          simp only [t]
          by_cases h : (H.neighborFinset w ∩ C).Nonempty
          · rw [dif_pos h]; exact Or.inl (Classical.choose_spec h)
          · rw [dif_neg h]
            refine Or.inr ⟨rfl, ?_⟩
            have h0 : (H.neighborFinset w ∩ C).card = 0 := by
              by_contra hc
              exact h (Finset.card_pos.mp (by omega : 0 < (H.neighborFinset w ∩ C).card))
            exact hiso w hw hk4' h0 a haW (Ne.symm hwa)
        refine ⟨{v, a, ua, t p, t q, t r}, card_finset_le_6 v a ua (t p) (t q) (t r), by simp, ?_, ?_⟩
        · intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
          · exact rin2' H _ (by simp) (by simp) (by simp) huav huaa.symm
          · exact rIn_refl H _ (by simp)
          · exact rIn_step H _ (by simp) (by simp) huaa.symm
          · rcases ht p hpW hpa with hg | ⟨heq, hadj⟩
            · exact rin3' H _ (by simp) (by simp) (by simp) (by simp)
                ((hC (t p)).mp (Finset.mem_inter.mp hg).2).symm huav huaa.symm
            · rw [heq]; exact rIn_step H _ (by simp) (by simp) hadj
          · rcases ht q hqW hqa with hg | ⟨heq, hadj⟩
            · exact rin3' H _ (by simp) (by simp) (by simp) (by simp)
                ((hC (t q)).mp (Finset.mem_inter.mp hg).2).symm huav huaa.symm
            · rw [heq]; exact rIn_step H _ (by simp) (by simp) hadj
          · rcases ht r hrW hra with hg | ⟨heq, hadj⟩
            · exact rin3' H _ (by simp) (by simp) (by simp) (by simp)
                ((hC (t r)).mp (Finset.mem_inter.mp hg).2).symm huav huaa.symm
            · rw [heq]; exact rIn_step H _ (by simp) (by simp) hadj
        · intro x
          by_cases hxv : x = v
          · exact Or.inl (by rw [hxv]; simp)
          · by_cases hxS : x ∈ ({v, a, ua, t p, t q, t r} : Finset W)
            · exact Or.inl hxS
            · right
              by_cases hxW : x ∈ W0
              · have hxa : x ≠ a := fun h => hxS (by rw [h]; simp)
                rcases ht x hxW hxa with hg | ⟨heq, hadj⟩
                · refine ⟨t x, ?_, (H.mem_neighborFinset x (t x)).mp (Finset.mem_inter.mp hg).1⟩
                  have hx' : x = p ∨ x = q ∨ x = r := by
                    rw [hW0eq] at hxW
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hxW
                    rcases hxW with h | h | h | h
                    · exact absurd h hxa
                    · exact Or.inl h
                    · exact Or.inr (Or.inl h)
                    · exact Or.inr (Or.inr h)
                  rcases hx' with rfl | rfl | rfl <;> simp
                · exact ⟨a, by simp, hadj⟩
              · have hxC : x ∈ C := by
                  by_contra hc
                  exact hxW ((hW0 x).mpr ⟨hxv, fun had => hc ((hC x).mpr had)⟩)
                exact ⟨v, by simp, ((hC x).mp hxC).symm⟩
      · -- `a` has no `C`-neighbour: then `a ~` all other elements of `W0`
        have h0a : (H.neighborFinset a ∩ C).card = 0 := by
          by_contra h
          exact hgooda (Finset.card_pos.mp (by omega : 0 < (H.neighborFinset a ∩ C).card))
        have hisoa : ∀ y ∈ W0, y ≠ a → H.Adj a y := hiso a haW hk4' h0a
        set G : Finset W := W0.filter (fun w => (H.neighborFinset w ∩ C).Nonempty) with hG
        have hGsub : ∀ w ∈ G, w ∈ W0 ∧ (H.neighborFinset w ∩ C).Nonempty := by
          intro w hw; exact (Finset.mem_filter.mp hw)
        have hGnota : a ∉ G := by
          intro h; exact hgooda (hGsub a h).2
        have hGne : G.Nonempty := by
          obtain ⟨wn, hwn, cn, hcnC, hwnc⟩ := hex_of_nonempty ⟨a, haW⟩
          exact ⟨wn, Finset.mem_filter.mpr
            ⟨hwn, ⟨cn, Finset.mem_inter.mpr ⟨(H.mem_neighborFinset wn cn).mpr hwnc, hcnC⟩⟩⟩⟩
        obtain ⟨xg, hxg⟩ := hGne
        obtain ⟨ug, hug⟩ := (hGsub xg hxg).2
        have hxgug : H.Adj xg ug := (H.mem_neighborFinset xg ug).mp (Finset.mem_inter.mp hug).1
        have hugv : H.Adj ug v := ((hC ug).mp (Finset.mem_inter.mp hug).2).symm
        have hxgW : xg ∈ W0 := (hGsub xg hxg).1
        have hxga : xg ≠ a := fun h => hGnota (h ▸ hxg)
        have haxg : H.Adj a xg := hisoa xg hxgW hxga
        refine ⟨{v, a, xg, ug}, by have := card_finset_le_4 v a xg ug; omega, by simp, ?_, ?_⟩
        · intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact rin3' H _ (by simp) (by simp) (by simp) (by simp) hugv.symm hxgug.symm haxg.symm
          · exact rIn_refl H _ (by simp)
          · exact rIn_step H _ (by simp) (by simp) haxg.symm
          · exact rin2' H _ (by simp) (by simp) (by simp) hxgug.symm haxg.symm
        · intro x
          by_cases hxv : x = v
          · exact Or.inl (by rw [hxv]; simp)
          · by_cases hxS : x ∈ ({v, a, xg, ug} : Finset W)
            · exact Or.inl hxS
            · right
              by_cases hxW : x ∈ W0
              · have hxa : x ≠ a := fun h => hxS (by rw [h]; simp)
                exact ⟨a, by simp, (hisoa x hxW hxa).symm⟩
              · have hxC : x ∈ C := by
                  by_contra hc
                  exact hxW ((hW0 x).mpr ⟨hxv, fun had => hc ((hC x).mpr had)⟩)
                exact ⟨v, by simp, ((hC x).mp hxC).symm⟩

/-! ### Reduction of `K11CDS_far_rem` to the residual statement (E2) -/

/-- **Residual hypothesis `NG`** (E2 in its `far`-free, strongest form): a connected
`11`-vertex graph with `δ ≥ 3` and **no good edge** has a vertex of degree `≥ 6`
(equivalently: `maxdeg ≤ 5` forces a good edge).  Verified by sampling (`29169/29169`,
`_p311_he1.py`) and by exhaustive local search (`_p311_ngsearch.py`: minimal number of
good edges `≥ 1` for each of the `9` admissible degree sequences). -/
def K11NoGoodEdgeHub.{w} : Prop :=
  ∀ {W : Type w} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 11) (hconn : H.Connected) (hmin : ∀ x, 3 ≤ H.degree x),
    (∀ x y, ¬ GoodEdge H x y) → ∃ v : W, 6 ≤ H.degree v

/-- **Residual hypothesis `E2-far`** (ADDENDUM L.5): under the `far` hypotheses, either a
good edge or a hub exists. -/
def K11Far_good_or_hub.{w} : Prop :=
  ∀ {W : Type w} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 11) (hconn : H.Connected) (hmin : ∀ x, 3 ≤ H.degree x)
    (a z : W), z ≠ a → ¬ H.Adj a z → (∀ y : W, H.Adj a y → ¬ H.Adj z y) →
      H.degree a ≤ 5 → (∃ x y, GoodEdge H x y) ∨ ∃ v : W, 6 ≤ H.degree v

theorem K11Far_good_or_hub_of_noGoodEdgeHub.{w} (h : K11NoGoodEdgeHub.{w}) :
    K11Far_good_or_hub.{w} := by
  intro W _ _ H _ hcard hconn hmin a z _ _ _ _
  by_cases hge : ∃ x y, GoodEdge H x y
  · exact Or.inl hge
  · refine Or.inr (h H hcard hconn hmin ?_)
    intro x y hxy
    exact hge ⟨x, y, hxy⟩

theorem K11CDS_far_rem_of_good_or_hub.{w} (h : K11Far_good_or_hub.{w}) :
    K11CDS_far_rem.{w} := by
  intro W _ _ H _ hcard hconn hmin a z hza hnadj hfar hdeg
  rcases h H hcard hconn hmin a z hza hnadj hfar hdeg with ⟨x, y, hgood⟩ | ⟨v, hv⟩
  · exact K11CDS_at_of_good_edge H hcard hconn hmin a x y hgood.1 hgood.2.1 hgood.2.2
  · exact K11CDS_at_of_hub H hcard hconn hmin a v hv

theorem K11CDS_far_rem_of_noGoodEdgeHub.{w} (h : K11NoGoodEdgeHub.{w}) :
    K11CDS_far_rem.{w} :=
  K11CDS_far_rem_of_good_or_hub (K11Far_good_or_hub_of_noGoodEdgeHub h)

theorem K11CDS_proved_of_noGoodEdgeHub.{w} (h : K11NoGoodEdgeHub.{w}) : K11CDS.{w} :=
  K11CDS_of_far_rem (K11CDS_far_rem_of_noGoodEdgeHub h)

theorem K11Kernel_proved_of_noGoodEdgeHub.{w} (h : K11NoGoodEdgeHub.{w}) : K11Kernel.{w} :=
  K11Kernel_of_CDS (K11CDS_proved_of_noGoodEdgeHub h)

/-- Socket `hE1_notuz_rest` on the `(3, 11)` cell (`n = 14`), `hkern` discharged modulo
the residual hypothesis `hnoGH : K11NoGoodEdgeHub`. -/
theorem delZ_s4_k1_traceable_311_proved {V : Type u} [Fintype V] [DecidableEq V]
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
    (hnoGH : K11NoGoodEdgeHub.{u})
    (h3 : (delZ_s4_cutFiber z S f (0 : Fin 2)).card = 3)
    (h11 : (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 11) :
    IsTraceable G :=
  delZ_s4_k1_traceable_311 G hConn z hrest hdz hn S hzS hS1 hnotuz f hf hno hnocn hLs
    (K11Kernel_proved_of_noGoodEdgeHub hnoGH) h3 h11

/-- Socket `hE1_notuz_rest` on the `(11, 3)` cell (`n = 16`, fibres swapped), `hkern`
discharged modulo the residual hypothesis `hnoGH : K11NoGoodEdgeHub`. -/
theorem delZ_s4_k1_traceable_113_proved {V : Type u} [Fintype V] [DecidableEq V]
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
    (hnoGH : K11NoGoodEdgeHub.{u})
    (h11 : (delZ_s4_cutFiber z S f (0 : Fin 2)).card = 11)
    (h3 : (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 3) :
    IsTraceable G :=
  delZ_s4_k1_traceable_113 G hConn z hrest hdz hn S hzS hS1 hnotuz f hf hno hnocn hLs
    (K11Kernel_proved_of_noGoodEdgeHub hnoGH) h11 h3

#print axioms WOWII190.K11CDS_at_of_good_edge
#print axioms WOWII190.K11CDS_at_of_hub
#print axioms WOWII190.K11CDS_far_rem_of_good_or_hub
#print axioms WOWII190.K11CDS_far_rem_of_noGoodEdgeHub
#print axioms WOWII190.K11Kernel_proved_of_noGoodEdgeHub
#print axioms WOWII190.delZ_s4_k1_traceable_311_proved
#print axioms WOWII190.delZ_s4_k1_traceable_113_proved

end WOWII190
