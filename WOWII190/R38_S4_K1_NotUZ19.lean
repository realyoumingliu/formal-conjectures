import WOWII190.R38_S4_K1_NotUZ18

/-!
# `R38_S4_K1_NotUZ19.lean` — reduction lemmas for `K11CDS` (`n = 11` CDS)

Session 13.  Continues `R38_S4_K1_NotUZ18.lean`.

`K11CDS` (NotUZ18) is the strong `11`-vertex CDS statement; `K11CDS_far_rem` is its
remaining gap.  Here `K11CDS` is reduced to `K10CDS` (`K10CDS_proved`, NotUZ17) by two
elementary graph operations:

* **deletion rule** `K11CDS_at_of_removable`: if some vertex `v` has `H - v` connected
  with `δ ≥ 3`, then `a` lies in a CDS of size `≤ 6` (`H - v` gets a `K10CDS` CDS `S'`,
  and `S' ∪ {v}`, `S' ∪ {v, w}` or `S' ∪ {w}` is a CDS of `H` of size `≤ 6`);
* **contraction rule** `K11CDS_at_of_good_edge`: if `x ~ y` is a *good edge*
  (no common neighbour of degree `3`, and `|(N(x) ∪ N(y)) ∖ {x, y}| ≥ 3`), then the
  quotient `H / xy` is a connected `10`-vertex graph with `δ ≥ 3`, and a `K10CDS` CDS of
  the quotient lifts to a CDS of `H` of size `≤ 6`.

No sorry, no custom axioms, no `native_decide`.
-/

set_option linter.unusedVariables false

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-! ### Deleting a vertex: `K11CDS` from `K10CDS` -/

/-- A walk of `H` avoiding `v` is a walk of `H.induce (univ.erase v)`. -/
private lemma reach_in_induce_erase {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (v : W) :
    ∀ {x y : W} (p : H.Walk x y), (∀ z ∈ p.support, z ≠ v) → ∀ (hx : x ≠ v) (hy : y ≠ v),
      (H.induce ((Finset.univ.erase v : Finset W) : Set W)).Reachable
        ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩⟩
        ⟨y, Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩⟩ := by
  intro x y p
  induction p with
  | nil => intro hp hx hy; exact SimpleGraph.Reachable.refl _
  | @cons a b c hab rest ih =>
      intro hp hx hy
      have hb : b ≠ v := hp b (by simp)
      have hrest : ∀ z ∈ rest.support, z ≠ v := fun z hz => hp z (by simp [hz])
      have h1 : (H.induce ((Finset.univ.erase v : Finset W) : Set W)).Reachable
          ⟨a, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ a⟩⟩
          ⟨b, Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩⟩ :=
        SimpleGraph.Adj.reachable hab
      exact h1.trans (ih hrest hb hy)

/-- The degree of `x ≠ v` in the induced graph `H.induce (univ.erase v)` is
`|N_H(x) ∖ {v}|`. -/
private lemma deg_induce_erase {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (v x : W) (hx : x ≠ v) :
    (H.induce ((Finset.univ.erase v : Finset W) : Set W)).degree
        ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩⟩
      = ((H.neighborFinset x).erase v).card := by
  rw [← (H.induce ((Finset.univ.erase v : Finset W) : Set W)).card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun (w : ↥((Finset.univ.erase v : Finset W) : Set W)) _ => w.1) ?_ ?_ ?_
  · intro w hw
    refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · intro h
      exact (Finset.mem_erase.mp w.2).1 h
    · have hh : (H.induce ((Finset.univ.erase v : Finset W) : Set W)).Adj
          ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩⟩ w :=
        ((H.induce ((Finset.univ.erase v : Finset W) : Set W)).mem_neighborFinset
          ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩⟩ w).mp hw
      exact (H.mem_neighborFinset x w.1).mpr (SimpleGraph.induce_adj.mp hh)
  · intro w1 _ w2 _ h
    exact Subtype.ext h
  · intro y hy
    obtain ⟨hyv, hyN⟩ := Finset.mem_erase.mp hy
    refine ⟨⟨y, Finset.mem_erase.mpr ⟨hyv, Finset.mem_univ y⟩⟩, ?_, rfl⟩
    exact ((H.induce ((Finset.univ.erase v : Finset W) : Set W)).mem_neighborFinset
      ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩⟩
      ⟨y, Finset.mem_erase.mpr ⟨hyv, Finset.mem_univ y⟩⟩).mpr
      (SimpleGraph.induce_adj.mpr ((H.mem_neighborFinset x y).mp hyN))

/-- Reachability inside an induced subgraph lifts to reachability in `H`. -/
private lemma reachIn_induce_lift {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (v : W) (S' : Finset ↥((Finset.univ.erase v : Finset W) : Set W))
    {x' y' : ↥((Finset.univ.erase v : Finset W) : Set W)}
    (h : ReachIn (H.induce ((Finset.univ.erase v : Finset W) : Set W)) S' x' y') :
    ReachIn H (S'.image Subtype.val) x'.1 y'.1 := by
  obtain ⟨w, hw⟩ := h
  let f : (H.induce ((Finset.univ.erase v : Finset W) : Set W)) →g H :=
    ⟨fun z => z.1, fun hh => hh⟩
  refine ⟨w.map f, fun y hy => ?_⟩
  rw [SimpleGraph.Walk.support_map] at hy
  simp only [List.mem_map] at hy
  obtain ⟨z', hz', rfl⟩ := hy
  exact Finset.mem_image.mpr ⟨z', hw z' hz', rfl⟩

/-- **Deletion rule for `K11CDS`**: if `H - v` is connected with `δ ≥ 3`, then every
vertex `a` lies in a connected dominating set of `H` of size `≤ 6` (via `K10CDS_proved`
on `H - v`). -/
theorem K11CDS_at_of_removable {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 11) (hmin : ∀ x, 3 ≤ H.degree x) (a v : W)
    (hconn2 : ∀ x y : W, x ≠ v → y ≠ v →
      ∃ p : H.Walk x y, ∀ z ∈ p.support, z ≠ v)
    (hmin2 : ∀ x : W, x ≠ v → 3 ≤ ((H.neighborFinset x).erase v).card) :
    ∃ S : Finset W, S.card ≤ 6 ∧ a ∈ S ∧
      (∀ x ∈ S, ReachIn H S x a) ∧ (∀ x : W, x ∈ S ∨ ∃ d ∈ S, H.Adj x d) := by
  classical
  let Yv : Finset W := Finset.univ.erase v
  let Hv := H.induce (Yv : Set W)
  have hme : ∀ x : W, x ∈ Yv ↔ x ≠ v := by
    intro x; simp [Yv]
  have hcardY : Yv.card = 10 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
  have hHvcard : Fintype.card (Yv : Set W) = 10 :=
    (Fintype.card_coe Yv).trans hcardY
  haveI : Nonempty (Yv : Set W) := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < Yv.card)
    exact ⟨⟨x, hx⟩⟩
  have hHvconn : Hv.Connected := by
    refine SimpleGraph.Connected.mk fun x y => ?_
    obtain ⟨p, hp⟩ := hconn2 x.1 y.1 ((hme x.1).mp x.2) ((hme y.1).mp y.2)
    exact reach_in_induce_erase H v p hp ((hme x.1).mp x.2) ((hme y.1).mp y.2)
  have hHvmin : ∀ x : ↥(Yv : Set W), 3 ≤ Hv.degree x := by
    intro x
    rw [deg_induce_erase H v x.1 ((hme x.1).mp x.2)]
    exact hmin2 x.1 ((hme x.1).mp x.2)
  have hdomT : ∀ (S' : Finset ↥(Yv : Set W)),
      (∀ x : ↥(Yv : Set W), x ∈ S' ∨ ∃ d ∈ S', Hv.Adj x d) →
      ∀ x : W, x ≠ v →
        x ∈ S'.image Subtype.val ∨ ∃ d ∈ S'.image Subtype.val, H.Adj x d := by
    intro S' hS' x hx
    have h1 := hS' (⟨x, (hme x).mpr hx⟩ : ↥(Yv : Set W))
    rcases h1 with hmem | ⟨d, hd, hadj⟩
    · exact Or.inl (Finset.mem_image.mpr ⟨⟨x, (hme x).mpr hx⟩, hmem, rfl⟩)
    · exact Or.inr ⟨d.1, Finset.mem_image.mpr ⟨d, hd, rfl⟩, hadj⟩
  by_cases hva : a = v
  · -- ### `a = v`: delete `a`, prescribe a neighbour `b` of `a`
    subst hva
    have hbex : ∃ b : W, H.Adj a b := by
      have hpos : 0 < (H.neighborFinset a).card := by
        rw [H.card_neighborFinset_eq_degree]; have := hmin a; omega
      obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
      exact ⟨b, (H.mem_neighborFinset a b).mp hb⟩
    obtain ⟨b, hab⟩ := hbex
    have hbne : b ≠ a := fun h => H.loopless.irrefl a (h ▸ hab)
    have hbY : b ∈ Yv := (hme b).mpr hbne
    obtain ⟨S', hS'5, hbS', hS'reach, hS'dom⟩ :=
      K10CDS_proved Hv hHvcard hHvconn hHvmin (⟨b, hbY⟩ : ↥(Yv : Set W))
    have hbR : b ∈ S'.image Subtype.val :=
      Finset.mem_image.mpr ⟨⟨b, hbY⟩, hbS', rfl⟩
    refine ⟨insert a (S'.image Subtype.val), ?_, Finset.mem_insert_self a _, ?_, ?_⟩
    · have h1 : (insert a (S'.image Subtype.val)).card ≤ (S'.image Subtype.val).card + 1 :=
        Finset.card_insert_le _ _
      have h2 : (S'.image Subtype.val).card ≤ S'.card := Finset.card_image_le
      omega
    · intro x hx
      rcases Finset.mem_insert.mp hx with hxa | hxR
      · rw [hxa]; exact rIn_refl H _ (Finset.mem_insert_self a _)
      · obtain ⟨s', hs'S', rfl⟩ := Finset.mem_image.mp hxR
        have hreach' : ReachIn H (S'.image Subtype.val) s'.1 b :=
          reachIn_induce_lift H a S' (hS'reach s' hs'S')
        have h1 : ReachIn H (insert a (S'.image Subtype.val)) s'.1 b :=
          reachIn_mono (Finset.subset_insert a _) hreach'
        have h2 : ReachIn H (insert a (S'.image Subtype.val)) b a :=
          rIn_step H _ (Finset.mem_insert_of_mem hbR) (Finset.mem_insert_self a _) hab.symm
        exact rIn_trans H _ h1 h2
    · intro x
      by_cases hxa : x = a
      · exact Or.inl (by rw [hxa]; exact Finset.mem_insert_self a _)
      · rcases hdomT S' hS'dom x hxa with hmem | ⟨d, hd, hadj⟩
        · exact Or.inl (Finset.mem_insert_of_mem hmem)
        · exact Or.inr ⟨d, Finset.mem_insert_of_mem hd, hadj⟩
  · -- ### `a ≠ v`: prescribe `a` in `H - v`
    have haY : a ∈ Yv := (hme a).mpr hva
    obtain ⟨S', hS'5, haS', hS'reach, hS'dom⟩ :=
      K10CDS_proved Hv hHvcard hHvconn hHvmin (⟨a, haY⟩ : ↥(Yv : Set W))
    have haR : a ∈ S'.image Subtype.val :=
      Finset.mem_image.mpr ⟨⟨a, haY⟩, haS', rfl⟩
    have hreachR : ∀ x ∈ S'.image Subtype.val, ReachIn H (S'.image Subtype.val) x a := by
      intro x hx
      obtain ⟨s', hs'S', rfl⟩ := Finset.mem_image.mp hx
      exact reachIn_induce_lift H v S' (hS'reach s' hs'S')
    by_cases hadjv : ∃ r ∈ S'.image Subtype.val, H.Adj v r
    · -- `v` has a neighbour in `R`: `S = {v} ∪ R`
      obtain ⟨r, hrR, hvr⟩ := hadjv
      refine ⟨insert v (S'.image Subtype.val), ?_, ?_, ?_, ?_⟩
      · have h1 : (insert v (S'.image Subtype.val)).card ≤ (S'.image Subtype.val).card + 1 :=
          Finset.card_insert_le _ _
        have h2 : (S'.image Subtype.val).card ≤ S'.card := Finset.card_image_le
        omega
      · exact Finset.mem_insert_of_mem haR
      · intro x hx
        rcases Finset.mem_insert.mp hx with hxv | hxR
        · rw [hxv]
          have h1 : ReachIn H (insert v (S'.image Subtype.val)) r a :=
            reachIn_mono (Finset.subset_insert v _) (hreachR r hrR)
          have h2 : ReachIn H (insert v (S'.image Subtype.val)) v r :=
            rIn_step H _ (Finset.mem_insert_self v _) (Finset.mem_insert_of_mem hrR) hvr
          exact rIn_trans H _ h2 h1
        · exact reachIn_mono (Finset.subset_insert v _) (hreachR x hxR)
      · intro x
        by_cases hxv : x = v
        · exact Or.inl (by rw [hxv]; exact Finset.mem_insert_self v _)
        · rcases hdomT S' hS'dom x hxv with hmem | ⟨d, hd, hadj⟩
          · exact Or.inl (Finset.mem_insert_of_mem hmem)
          · exact Or.inr ⟨d, Finset.mem_insert_of_mem hd, hadj⟩
    · -- `v` has no neighbour in `R`
      push Not at hadjv
      have hwex : ∃ w : W, H.Adj v w := by
        have hpos : 0 < (H.neighborFinset v).card := by
          rw [H.card_neighborFinset_eq_degree]; have := hmin v; omega
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        exact ⟨w, (H.mem_neighborFinset v w).mp hw⟩
      obtain ⟨w, hvw⟩ := hwex
      have hwv : w ≠ v := fun h => H.loopless.irrefl v (h ▸ hvw)
      have hwY : w ∈ Yv := (hme w).mpr hwv
      have hwdom := hS'dom (⟨w, hwY⟩ : ↥(Yv : Set W))
      have hwR : w ∉ S'.image Subtype.val := by
        intro h
        obtain ⟨s', hs'S', hs'w⟩ := Finset.mem_image.mp h
        exact hadjv s'.1 (Finset.mem_image.mpr ⟨s', hs'S', rfl⟩) (by rw [hs'w]; exact hvw)
      obtain ⟨d, hdS', hwd⟩ : ∃ d ∈ S', H.Adj w d.1 := by
        rcases hwdom with hmem | ⟨d, hd, hadj⟩
        · exact absurd (Finset.mem_image.mpr ⟨_, hmem, rfl⟩) hwR
        · exact ⟨d, hd, hadj⟩
      have hdR : d.1 ∈ S'.image Subtype.val := Finset.mem_image.mpr ⟨d, hdS', rfl⟩
      by_cases hS'4 : S'.card ≤ 4
      · -- `S = {v, w} ∪ R`
        refine ⟨insert v (insert w (S'.image Subtype.val)), ?_, ?_, ?_, ?_⟩
        · have h1 : (insert v (insert w (S'.image Subtype.val))).card
              ≤ (insert w (S'.image Subtype.val)).card + 1 := Finset.card_insert_le _ _
          have h2 : (insert w (S'.image Subtype.val)).card
              ≤ (S'.image Subtype.val).card + 1 := Finset.card_insert_le _ _
          have h3 : (S'.image Subtype.val).card ≤ S'.card := Finset.card_image_le
          omega
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem haR)
        · intro x hx
          have hsub : (S'.image Subtype.val) ⊆
              (insert v (insert w (S'.image Subtype.val)) : Finset W) := by
            intro y hy
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hy)
          have hwS : w ∈ (insert v (insert w (S'.image Subtype.val)) : Finset W) :=
            Finset.mem_insert_of_mem (Finset.mem_insert_self w _)
          have hvS : v ∈ (insert v (insert w (S'.image Subtype.val)) : Finset W) :=
            Finset.mem_insert_self v _
          have hdS : d.1 ∈ (insert v (insert w (S'.image Subtype.val)) : Finset W) :=
            hsub hdR
          have hda : ReachIn H (insert v (insert w (S'.image Subtype.val))) d.1 a :=
            reachIn_mono hsub (hreachR d.1 hdR)
          have hwreach : ReachIn H (insert v (insert w (S'.image Subtype.val))) w a :=
            rIn_trans H _ (rIn_step H _ hwS hdS hwd) hda
          have hvreach : ReachIn H (insert v (insert w (S'.image Subtype.val))) v a :=
            rIn_trans H _ (rIn_step H _ hvS hwS hvw) hwreach
          rcases Finset.mem_insert.mp hx with hxv | hx2
          · rw [hxv]; exact hvreach
          · rcases Finset.mem_insert.mp hx2 with hxw | hxR
            · rw [hxw]; exact hwreach
            · exact reachIn_mono hsub (hreachR x hxR)
        · intro x
          by_cases hxv : x = v
          · exact Or.inl (by rw [hxv]; exact Finset.mem_insert_self v _)
          · by_cases hxw : x = w
            · exact Or.inl (by rw [hxw]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self w _))
            · rcases hdomT S' hS'dom x hxv with hmem | ⟨d', hd', hadj'⟩
              · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hmem))
              · exact Or.inr ⟨d', Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hd'), hadj'⟩
      · -- `|S'| = 5`: `S = {w} ∪ R`
        have hS'5' : S'.card = 5 := by omega
        refine ⟨insert w (S'.image Subtype.val), ?_, ?_, ?_, ?_⟩
        · have h1 : (insert w (S'.image Subtype.val)).card
              ≤ (S'.image Subtype.val).card + 1 := Finset.card_insert_le _ _
          have h2 : (S'.image Subtype.val).card ≤ S'.card := Finset.card_image_le
          omega
        · exact Finset.mem_insert_of_mem haR
        · intro x hx
          have hsub : (S'.image Subtype.val) ⊆ (insert w (S'.image Subtype.val) : Finset W) :=
            Finset.subset_insert w _
          have hwS : w ∈ (insert w (S'.image Subtype.val) : Finset W) :=
            Finset.mem_insert_self w _
          have hdS : d.1 ∈ (insert w (S'.image Subtype.val) : Finset W) := hsub hdR
          have hda : ReachIn H (insert w (S'.image Subtype.val)) d.1 a :=
            reachIn_mono hsub (hreachR d.1 hdR)
          have hwreach : ReachIn H (insert w (S'.image Subtype.val)) w a :=
            rIn_trans H _ (rIn_step H _ hwS hdS hwd) hda
          rcases Finset.mem_insert.mp hx with hxw | hxR
          · rw [hxw]; exact hwreach
          · exact reachIn_mono hsub (hreachR x hxR)
        · intro x
          by_cases hxv : x = v
          · refine Or.inr ⟨w, Finset.mem_insert_self w _, ?_⟩
            rw [hxv]; exact hvw
          · by_cases hxw : x = w
            · exact Or.inl (by rw [hxw]; exact Finset.mem_insert_self w _)
            · rcases hdomT S' hS'dom x hxv with hmem | ⟨d', hd', hadj'⟩
              · exact Or.inl (Finset.mem_insert_of_mem hmem)
              · exact Or.inr ⟨d', Finset.mem_insert_of_mem hd', hadj'⟩

#print axioms WOWII190.K11CDS_at_of_removable

end WOWII190
