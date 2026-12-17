import WOWII190.R38_S4_KCells36

/-!
# `R38_S4_KCells37.lean` — `n = 13`, `k = 5`: `S4W36K5Count` PROVED (the `k = 5` cell closes)

Session 18 (R38, s4 window).  Proves the finite counting gap `S4W36K5Count` of
`R38_S4_KCells36`, hence `S4W36Gap V 5` unconditionally.

Contents:
* §1 pairs / `2`-transversals in a 6-set;
* §2 the finite transversal lemmas (two pairs, three pairs, star families, triple intersection);
* §3 the family dichotomy: `|C ∪ E| ≤ 8` unless all `M u` coincide;
* §4 the counting contradiction ⇒ `s4w37_k5_count : S4W36K5Count V`, and `s4w36_gap5`.

No `sorry`, no `native_decide`, no new axiom.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ### 1. Pairs and 2-transversals in a 6-set -/

/-- The `2`-element subsets of `T`. -/
def s4w37_pairs (T : Finset V) : Finset (Finset V) := T.powersetCard 2

@[simp] lemma s4w37_mem_pairs {T e : Finset V} :
    e ∈ s4w37_pairs T ↔ e ⊆ T ∧ e.card = 2 := Finset.mem_powersetCard

/-- The `2`-element transversals of the family `E` (inside `T`). -/
def s4w37_CT (T : Finset V) (E : Finset (Finset V)) : Finset (Finset V) :=
  (s4w37_pairs T).filter (fun e => ∀ B ∈ E, (e ∩ B).Nonempty)

lemma s4w37_mem_CT {T : Finset V} {E : Finset (Finset V)} {e : Finset V} :
    e ∈ s4w37_CT T E ↔ e ⊆ T ∧ e.card = 2 ∧ ∀ B ∈ E, (e ∩ B).Nonempty := by
  simp only [s4w37_CT, Finset.mem_filter, s4w37_mem_pairs]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩

lemma s4w37_CT_mono {T : Finset V} {E E' : Finset (Finset V)} (h : E' ⊆ E) :
    s4w37_CT T E ⊆ s4w37_CT T E' := by
  intro e he
  rw [s4w37_mem_CT] at he ⊢
  exact ⟨he.1, he.2.1, fun B hB => he.2.2 B (h hB)⟩

lemma s4w37_CT_sub {T : Finset V} (E : Finset (Finset V)) :
    s4w37_CT T E ⊆ s4w37_pairs T := Finset.filter_subset _ _

/-- Any `2`-element set hitting `B` contains a point of `B`. -/
lemma s4w37_exists_mem_of_inter {e B : Finset V} (h : (e ∩ B).Nonempty) :
    ∃ x, x ∈ e ∧ x ∈ B := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩

/-- A `2`-element set containing `x` is `{x, y}` for `y ≠ x`. -/
lemma s4w37_pair_of_mem {e : Finset V} (hc : e.card = 2) {x : V} (hx : x ∈ e) :
    ∃ y, y ≠ x ∧ e = {x, y} := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc
  rcases Finset.mem_insert.mp hx with h | h
  · refine ⟨b, ?_, ?_⟩
    · rw [h]; exact hab.symm
    · rw [h]
  · rw [Finset.mem_singleton] at h
    refine ⟨a, ?_, ?_⟩
    · rw [h]; exact hab
    · rw [h]; exact Finset.pair_comm a b

/-- A `2`-element set containing two distinct points equals their pair. -/
lemma s4w37_eq_pair {e : Finset V} (hc : e.card = 2) {x y : V} (hx : x ∈ e) (hy : y ∈ e)
    (hxy : x ≠ y) : e = {x, y} := by
  have hsub : ({x, y} : Finset V) ⊆ e := by
    intro z hz
    rw [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hx
    · exact hy
  have hcard : ({x, y} : Finset V).card = 2 := Finset.card_pair hxy
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hc, hcard])).symm

/-- **Star bound**: at most 5 two-element sets through a fixed point of a 6-set. -/
lemma s4w37_card_star_le {T : Finset V} {S : Finset (Finset V)} (hT : T.card = 6) {a : V}
    (ha : a ∈ T) (hsub : ∀ e ∈ S, e ⊆ T ∧ e.card = 2 ∧ a ∈ e) : S.card ≤ 5 := by
  classical
  have hmem : Set.MapsTo (fun e : Finset V => e.erase a) (↑S)
      (↑((T.erase a).powersetCard 1)) := by
    intro e he
    obtain ⟨heT, hec, hae⟩ := hsub e he
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    constructor
    · intro x hx
      rw [Finset.mem_erase] at hx
      exact Finset.mem_erase.mpr ⟨hx.1, heT hx.2⟩
    · rw [Finset.card_erase_of_mem hae, hec]
  have hinj : Set.InjOn (fun e : Finset V => e.erase a) (↑S) := by
    intro e1 he1 e2 he2 h
    have h1 := (hsub e1 he1).2.2
    have h2 := (hsub e2 he2).2.2
    have key : ∀ e : Finset V, a ∈ e → insert a (e.erase a) = e := by
      intro e he
      ext x
      simp only [Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨hx, hx'⟩)
        · exact he
        · exact hx'
      · intro hx
        by_cases hxa : x = a
        · exact Or.inl hxa
        · exact Or.inr ⟨hxa, hx⟩
    have h' : e1.erase a = e2.erase a := h
    have h3 : insert a (e1.erase a) = insert a (e2.erase a) := by rw [h']
    rw [key e1 h1, key e2 h2] at h3
    exact h3
  have hle := Finset.card_le_card_of_injOn (fun e : Finset V => e.erase a) hmem hinj
  have hcard : ((T.erase a).powersetCard 1).card = 5 := by
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem ha, hT]
    norm_num
  omega

/-- Three distinct elements of a finset of cardinality `≥ 3`. -/
lemma s4w37_three_of_ge {α : Type*} [DecidableEq α] {s : Finset α} (h : 3 ≤ s.card) :
    ∃ a b c, a ∈ s ∧ b ∈ s ∧ c ∈ s ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨a, ha⟩ : s.Nonempty := Finset.card_pos.mp (by omega)
  have h2 : 2 ≤ (s.erase a).card := by
    rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨t, ht, htc⟩ := Finset.exists_subset_card_eq h2
  obtain ⟨b, c, hbc, rfl⟩ := Finset.card_eq_two.mp htc
  have hb : b ∈ s := (Finset.mem_erase.mp (ht (by simp))).2
  have hc : c ∈ s := (Finset.mem_erase.mp (ht (by simp))).2
  have hba : b ≠ a := (Finset.mem_erase.mp (ht (by simp))).1
  have hca : c ≠ a := (Finset.mem_erase.mp (ht (by simp))).1
  exact ⟨a, b, c, ha, hb, hc, hba.symm, hca.symm, hbc⟩

/-- A finset of at most three given elements has cardinality `≤ 3`. -/
lemma s4w37_card_three_le (p q r : Finset V) :
    ({p, q, r} : Finset (Finset V)).card ≤ 3 := by
  have h1 : ({p, q, r} : Finset (Finset V)) = insert p (insert q ({r} : Finset (Finset V))) := rfl
  rw [h1]
  have h2 : (insert q ({r} : Finset (Finset V))).card ≤ 2 := by
    calc (insert q ({r} : Finset (Finset V))).card ≤ ({r} : Finset (Finset V)).card + 1 :=
          Finset.card_insert_le _ _
      _ = 2 := by rw [Finset.card_singleton]
  calc (insert p (insert q ({r} : Finset (Finset V)))).card
        ≤ (insert q ({r} : Finset (Finset V))).card + 1 := Finset.card_insert_le _ _
    _ ≤ 3 := by omega

/-- **Two pairs sharing a point / disjoint pairs**: at most `6` transversals, with `≤ 4` if
the pairs are disjoint. -/
lemma s4w37_CT_two_le {T : Finset V} (hT : T.card = 6) {B1 B2 : Finset V}
    (hB1T : B1 ⊆ T) (hB2T : B2 ⊆ T) (hB1c : B1.card = 2) (hB2c : B2.card = 2)
    (hne : B1 ≠ B2) : (s4w37_CT T {B1, B2}).card ≤ 6 := by
  classical
  by_cases hdisj : Disjoint B1 B2
  · -- disjoint: transversals are cross pairs
    set X : Finset (Finset V) := (B1 ×ˢ B2).image (fun p : V × V => ({p.1, p.2} : Finset V))
      with hX
    have hXle : X.card ≤ 4 := by
      calc X.card ≤ (B1 ×ˢ B2).card := Finset.card_image_le
        _ = B1.card * B2.card := Finset.card_product B1 B2
        _ = 4 := by rw [hB1c, hB2c]
    have hsub : s4w37_CT T {B1, B2} ⊆ X := by
      intro e he
      rw [s4w37_mem_CT] at he
      obtain ⟨heT, hec, hhit⟩ := he
      obtain ⟨x, hxe, hxB1⟩ := s4w37_exists_mem_of_inter (hhit B1 (by simp))
      obtain ⟨y, hye, hyB2⟩ := s4w37_exists_mem_of_inter (hhit B2 (by simp))
      have hxy : x ≠ y := by
        intro h
        exact Finset.disjoint_left.mp hdisj hxB1 (h ▸ hyB2)
      have heq : e = {x, y} := s4w37_eq_pair hec hxe hye hxy
      rw [heq, hX]
      exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hxB1, hyB2⟩, rfl⟩
    have := Finset.card_le_card hsub
    omega
  · -- intersecting in a point `a`
    have hneint : (B1 ∩ B2).Nonempty := by
      by_contra h
      exact hdisj (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp h))
    obtain ⟨a, ha⟩ := hneint
    have ha1 : a ∈ B1 := (Finset.mem_inter.mp ha).1
    have ha2 : a ∈ B2 := (Finset.mem_inter.mp ha).2
    have haT : a ∈ T := hB1T ha1
    obtain ⟨b, hbne, hB1'⟩ := s4w37_pair_of_mem hB1c ha1
    obtain ⟨c, hcne, hB2'⟩ := s4w37_pair_of_mem hB2c ha2
    have hbc : b ≠ c := by
      intro h
      exact hne (by rw [hB1', hB2', h])
    -- every transversal either contains `a` or equals `{b, c}`
    have hsub : s4w37_CT T {B1, B2} ⊆
        ((s4w37_pairs T).filter (fun e => a ∈ e)) ∪ ({{b, c}} : Finset (Finset V)) := by
      intro e he
      rw [s4w37_mem_CT] at he
      obtain ⟨heT, hec, hhit⟩ := he
      by_cases haine : a ∈ e
      · rw [Finset.mem_union]
        left
        rw [Finset.mem_filter]
        exact ⟨s4w37_mem_pairs.mpr ⟨heT, hec⟩, haine⟩
      · rw [Finset.mem_union]
        right
        obtain ⟨x, hxe, hxB1⟩ := s4w37_exists_mem_of_inter (hhit B1 (by simp))
        obtain ⟨y, hye, hyB2⟩ := s4w37_exists_mem_of_inter (hhit B2 (by simp))
        have hxb : x = b := by
          rw [hB1'] at hxB1
          rw [Finset.mem_insert, Finset.mem_singleton] at hxB1
          rcases hxB1 with h | h
          · exact absurd (h ▸ hxe) haine
          · exact h
        have hyc : y = c := by
          rw [hB2'] at hyB2
          rw [Finset.mem_insert, Finset.mem_singleton] at hyB2
          rcases hyB2 with h | h
          · exact absurd (h ▸ hye) haine
          · exact h
        rw [Finset.mem_singleton]
        exact s4w37_eq_pair hec (hxb ▸ hxe) (hyc ▸ hye) hbc
    have hstar : ((s4w37_pairs T).filter (fun e => a ∈ e)).card ≤ 5 := by
      refine s4w37_card_star_le hT haT ?_
      intro e he
      rw [Finset.mem_filter] at he
      exact ⟨(s4w37_mem_pairs.mp he.1).1, (s4w37_mem_pairs.mp he.1).2, he.2⟩
    have hle := Finset.card_le_card hsub
    have : (((s4w37_pairs T).filter (fun e => a ∈ e)) ∪ ({{b, c}} : Finset (Finset V))).card
        ≤ 5 + 1 := by
      calc _ ≤ ((s4w37_pairs T).filter (fun e => a ∈ e)).card
            + ({{b, c}} : Finset (Finset V)).card := Finset.card_union_le _ _
        _ ≤ 5 + 1 := by rw [Finset.card_singleton]; omega
    omega

/-- **Two disjoint pairs plus a third pair**: there is a cross pair avoiding the third pair. -/
lemma s4w37_cross_avoid {B1 B2 C : Finset V}
    (hB1c : B1.card = 2) (hB2c : B2.card = 2) (hCc : C.card = 2)
    (hdisj : Disjoint B1 B2) (hC1 : C ≠ B1) (hC2 : C ≠ B2) :
    ∃ e0 : Finset V, e0.card = 2 ∧ (∃ x ∈ B1, ∃ y ∈ B2, e0 = {x, y}) ∧
      ¬ (e0 ∩ C).Nonempty := by
  classical
  -- helper: an element of `B \ C` exists when `B ≠ C` are `2`-sets
  have hex : ∀ B : Finset V, B.card = 2 → B ≠ C → ∃ y ∈ B, y ∉ C := by
    intro B hB hBC
    by_contra hcon
    push_neg at hcon
    exact hBC (Finset.eq_of_subset_of_card_le hcon (by rw [hB, hCc]))
  -- helper: to show a `2`-set is disjoint from `C`
  by_cases h1 : ∃ x ∈ C, x ∈ B1
  · obtain ⟨x0, hx0C, hx0B1⟩ := h1
    obtain ⟨x1, hx1ne, hB1'⟩ := s4w37_pair_of_mem hB1c hx0B1
    obtain ⟨w, hwne, hC'⟩ := s4w37_pair_of_mem hCc hx0C
    have hwx1 : w ≠ x1 := fun h => hC1 (by rw [hC', hB1', h])
    have hx1notC : x1 ∉ C := by
      intro h
      rw [hC'] at h
      rw [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h
      · exact hx1ne h
      · exact hwx1 h.symm
    obtain ⟨y', hy'B2, hy'notC⟩ := hex B2 hB2c (Ne.symm hC2)
    have hx1y' : x1 ≠ y' := fun h => by
      have hx1B1 : x1 ∈ B1 := by rw [hB1']; simp
      exact Finset.disjoint_left.mp hdisj hx1B1 (h ▸ hy'B2)
    refine ⟨{x1, y'}, Finset.card_pair hx1y', ?_, ?_⟩
    · exact ⟨x1, by rw [hB1']; simp, y', hy'B2, rfl⟩
    · intro hne
      obtain ⟨z, hz⟩ := hne
      rw [Finset.mem_inter] at hz
      obtain ⟨hz1, hz2⟩ := hz
      rw [Finset.mem_insert, Finset.mem_singleton] at hz1
      rcases hz1 with h | h
      · exact hx1notC (h ▸ hz2)
      · exact hy'notC (h ▸ hz2)
  · by_cases h2 : ∃ y ∈ C, y ∈ B2
    · obtain ⟨y0, hy0C, hy0B2⟩ := h2
      obtain ⟨y1, hy1ne, hB2'⟩ := s4w37_pair_of_mem hB2c hy0B2
      obtain ⟨w, hwne, hC'⟩ := s4w37_pair_of_mem hCc hy0C
      have hwy1 : w ≠ y1 := fun h => hC2 (by rw [hC', hB2', h])
      have hy1notC : y1 ∉ C := by
        intro h
        rw [hC'] at h
        rw [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h
        · exact hy1ne h
        · exact hwy1 h.symm
      obtain ⟨x', hx'B1, hx'notC⟩ := hex B1 hB1c (Ne.symm hC1)
      have hxy1 : x' ≠ y1 := fun h => by
        have hy1B2 : y1 ∈ B2 := by rw [hB2']; simp
        exact Finset.disjoint_left.mp hdisj hx'B1 (h ▸ hy1B2)
      refine ⟨{x', y1}, Finset.card_pair hxy1, ?_, ?_⟩
      · exact ⟨x', hx'B1, y1, by rw [hB2']; simp, rfl⟩
      · intro hne
        obtain ⟨z, hz⟩ := hne
        rw [Finset.mem_inter] at hz
        obtain ⟨hz1, hz2⟩ := hz
        rw [Finset.mem_insert, Finset.mem_singleton] at hz1
        rcases hz1 with h | h
        · exact hx'notC (h ▸ hz2)
        · exact hy1notC (h ▸ hz2)
    · -- `C` avoids both `B1` and `B2`: any cross pair works
      obtain ⟨x, hxB1⟩ : B1.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨y, hyB2⟩ : B2.Nonempty := Finset.card_pos.mp (by omega)
      have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hdisj hxB1 (h ▸ hyB2)
      refine ⟨{x, y}, Finset.card_pair hxy, ⟨x, hxB1, y, hyB2, rfl⟩, ?_⟩
      intro hne
      obtain ⟨z, hz⟩ := hne
      rw [Finset.mem_inter] at hz
      obtain ⟨hz1, hz2⟩ := hz
      rw [Finset.mem_insert, Finset.mem_singleton] at hz1
      rcases hz1 with h | h
      · exact h1 ⟨z, hz2, by rw [h]; exact hxB1⟩
      · exact h2 ⟨z, hz2, by rw [h]; exact hyB2⟩

/-- **Two disjoint pairs plus a third distinct pair**: at most `3` transversals. -/
lemma s4w37_CT_disjoint_le {T : Finset V} (hT : T.card = 6) {B1 B2 C : Finset V}
    (hB1T : B1 ⊆ T) (hB2T : B2 ⊆ T) (hCT : C ⊆ T)
    (hB1c : B1.card = 2) (hB2c : B2.card = 2) (hCc : C.card = 2)
    (hdisj : Disjoint B1 B2) (hC1 : C ≠ B1) (hC2 : C ≠ B2) :
    (s4w37_CT T {B1, B2, C}).card ≤ 3 := by
  classical
  set CROSSF : Finset (Finset V) :=
    (B1 ×ˢ B2).image (fun p : V × V => ({p.1, p.2} : Finset V)) with hCROSS
  have hCROSS_le : CROSSF.card ≤ 4 := by
    calc CROSSF.card ≤ (B1 ×ˢ B2).card := Finset.card_image_le
      _ = B1.card * B2.card := Finset.card_product B1 B2
      _ = 4 := by rw [hB1c, hB2c]
  have hsub : s4w37_CT T {B1, B2, C} ⊆ CROSSF := by
    intro e he
    rw [s4w37_mem_CT] at he
    obtain ⟨heT, hec, hhit⟩ := he
    obtain ⟨x, hxe, hxB1⟩ := s4w37_exists_mem_of_inter (hhit B1 (by simp))
    obtain ⟨y, hye, hyB2⟩ := s4w37_exists_mem_of_inter (hhit B2 (by simp))
    have hxy : x ≠ y := by
      intro h
      exact Finset.disjoint_left.mp hdisj hxB1 (h ▸ hyB2)
    have heq : e = {x, y} := s4w37_eq_pair hec hxe hye hxy
    rw [heq, hCROSS]
    exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hxB1, hyB2⟩, rfl⟩
  obtain ⟨e0, he0c, hcross, he0av⟩ := s4w37_cross_avoid hB1c hB2c hCc hdisj hC1 hC2
  obtain ⟨x0, hx0B1, y0, hy0B2, he0eq⟩ := hcross
  have he0CROSS : e0 ∈ CROSSF := by
    rw [he0eq, hCROSS]
    exact Finset.mem_image.mpr ⟨(x0, y0), Finset.mem_product.mpr ⟨hx0B1, hy0B2⟩, rfl⟩
  have he0notCT : e0 ∉ s4w37_CT T {B1, B2, C} := by
    intro hmem
    rw [s4w37_mem_CT] at hmem
    exact he0av (hmem.2.2 C (by simp))
  have hsub2 : s4w37_CT T {B1, B2, C} ⊆ CROSSF.erase e0 := by
    intro e he
    rw [Finset.mem_erase]
    exact ⟨fun h => he0notCT (h ▸ he), hsub he⟩
  have h1 := Finset.card_le_card hsub2
  have h2 : (CROSSF.erase e0).card = CROSSF.card - 1 := Finset.card_erase_of_mem he0CROSS
  omega

/-- **Three distinct pairs with empty triple intersection**: at most `3` transversals. -/
lemma s4w37_CT_three_le {T : Finset V} (hT : T.card = 6) {B1 B2 B3 : Finset V}
    (hB1T : B1 ⊆ T) (hB2T : B2 ⊆ T) (hB3T : B3 ⊆ T)
    (hB1c : B1.card = 2) (hB2c : B2.card = 2) (hB3c : B3.card = 2)
    (h12 : B1 ≠ B2) (h13 : B1 ≠ B3) (h23 : B2 ≠ B3)
    (hempty : ¬ (B1 ∩ B2 ∩ B3).Nonempty) :
    (s4w37_CT T {B1, B2, B3}).card ≤ 3 := by
  classical
  by_cases hd : Disjoint B1 B2 ∨ Disjoint B1 B3 ∨ Disjoint B2 B3
  · rcases hd with h | h | h
    · exact s4w37_CT_disjoint_le hT hB1T hB2T hB3T hB1c hB2c hB3c h (Ne.symm h13) (Ne.symm h23)
    · rw [show ({B1, B2, B3} : Finset (Finset V)) = {B1, B3, B2} from by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto]
      exact s4w37_CT_disjoint_le hT hB1T hB3T hB2T hB1c hB3c hB2c h (Ne.symm h12) h23
    · rw [show ({B1, B2, B3} : Finset (Finset V)) = {B2, B3, B1} from by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto]
      exact s4w37_CT_disjoint_le hT hB2T hB3T hB1T hB2c hB3c hB1c h h12 h13
  · -- pairwise intersecting with empty triple intersection: a triangle
    push_neg at hd
    obtain ⟨hd12, hd13, hd23⟩ := hd
    have hne12 : (B1 ∩ B2).Nonempty := by
      by_contra h
      exact hd12 (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp h))
    obtain ⟨a, ha⟩ := hne12
    have ha1 : a ∈ B1 := (Finset.mem_inter.mp ha).1
    have ha2 : a ∈ B2 := (Finset.mem_inter.mp ha).2
    obtain ⟨b, hbne, hB1'⟩ := s4w37_pair_of_mem hB1c ha1
    obtain ⟨c, hcne, hB2'⟩ := s4w37_pair_of_mem hB2c ha2
    have hbc : b ≠ c := by
      intro h
      exact h12 (by rw [hB1', hB2', h])
    have haB3 : a ∉ B3 := by
      intro hm
      exact hempty ⟨a, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨ha1, ha2⟩, hm⟩⟩
    -- `B3` hits `B1` and `B2`, hence equals `{b, c}`
    have hbB3 : b ∈ B3 := by
      by_contra hb3
      have hne13 : (B3 ∩ B1).Nonempty := by
        by_contra h
        refine hd13 (Finset.disjoint_iff_inter_eq_empty.mpr ?_)
        rw [Finset.inter_comm]
        exact Finset.not_nonempty_iff_eq_empty.mp h
      obtain ⟨z, hz, hz1⟩ := s4w37_exists_mem_of_inter hne13
      rw [hB1'] at hz1
      rw [Finset.mem_insert, Finset.mem_singleton] at hz1
      rcases hz1 with h | h
      · exact haB3 (h ▸ hz)
      · exact hb3 (h ▸ hz)
    have hcB3 : c ∈ B3 := by
      by_contra hc3
      have hne23 : (B3 ∩ B2).Nonempty := by
        by_contra h
        refine hd23 (Finset.disjoint_iff_inter_eq_empty.mpr ?_)
        rw [Finset.inter_comm]
        exact Finset.not_nonempty_iff_eq_empty.mp h
      obtain ⟨z, hz, hz2⟩ := s4w37_exists_mem_of_inter hne23
      rw [hB2'] at hz2
      rw [Finset.mem_insert, Finset.mem_singleton] at hz2
      rcases hz2 with h | h
      · exact haB3 (h ▸ hz)
      · exact hc3 (h ▸ hz)
    have hB3' : B3 = {b, c} := s4w37_eq_pair hB3c hbB3 hcB3 hbc
    -- transversals are among the three pairs of the triangle
    have hsub : s4w37_CT T {B1, B2, B3} ⊆ ({B1, B2, B3} : Finset (Finset V)) := by
      intro e he
      rw [s4w37_mem_CT] at he
      obtain ⟨heT, hec, hhit⟩ := he
      by_cases haine : a ∈ e
      · obtain ⟨y, hyne, heq⟩ := s4w37_pair_of_mem hec haine
        obtain ⟨z, hze, hzB3⟩ := s4w37_exists_mem_of_inter (hhit B3 (by simp))
        have hyB3 : y ∈ B3 := by
          rw [heq] at hze
          rw [Finset.mem_insert, Finset.mem_singleton] at hze
          rcases hze with h | h
          · exact absurd (h ▸ hzB3) haB3
          · exact h ▸ hzB3
        rw [hB3'] at hyB3
        rw [Finset.mem_insert, Finset.mem_singleton] at hyB3
        rcases hyB3 with h | h
        · refine Finset.mem_insert.mpr (Or.inl ?_)
          rw [heq, h, hB1']
        · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl ?_)))
          rw [heq, h, hB2']
      · obtain ⟨z, hze, hzB1⟩ := s4w37_exists_mem_of_inter (hhit B1 (by simp))
        obtain ⟨z2, hz2e, hz2B2⟩ := s4w37_exists_mem_of_inter (hhit B2 (by simp))
        have hzb : z = b := by
          rw [hB1'] at hzB1
          rw [Finset.mem_insert, Finset.mem_singleton] at hzB1
          rcases hzB1 with h | h
          · exact absurd (h ▸ hze) haine
          · exact h
        have hzc : z2 = c := by
          rw [hB2'] at hz2B2
          rw [Finset.mem_insert, Finset.mem_singleton] at hz2B2
          rcases hz2B2 with h | h
          · exact absurd (h ▸ hz2e) haine
          · exact h
        have heq : e = {b, c} := s4w37_eq_pair hec (hzb ▸ hze) (hzc ▸ hz2e) hbc
        rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
        exact Or.inr (Or.inr (by rw [heq, hB3']))
    have hle := Finset.card_le_card hsub
    have h3 : ({B1, B2, B3} : Finset (Finset V)).card ≤ 3 := s4w37_card_three_le B1 B2 B3
    omega

/-- **Star family**: if every member of `E` (`≥ 3` distinct pairs) contains `a`, then `E` has
at most `5` two-element transversals. -/
lemma s4w37_CT_le_of_common {T : Finset V} {E : Finset (Finset V)} (hT : T.card = 6) {a : V}
    (hE : ∀ B ∈ E, B ⊆ T ∧ B.card = 2) (haT : a ∈ T) (hacom : ∀ B ∈ E, a ∈ B)
    (h3 : 3 ≤ E.card) : (s4w37_CT T E).card ≤ 5 := by
  classical
  obtain ⟨B1, B2, B3, hB1, hB2, hB3, h12, h13, h23⟩ := s4w37_three_of_ge h3
  have hstar : ∀ e ∈ s4w37_CT T E, a ∈ e := by
    intro e he
    by_contra hae
    rw [s4w37_mem_CT] at he
    obtain ⟨heT, hec, hhit⟩ := he
    have hget : ∀ B ∈ E, ∃ x, x ∈ e ∧ x ∈ B ∧ x ≠ a := by
      intro B hB
      obtain ⟨x, hxe, hxB⟩ := s4w37_exists_mem_of_inter (hhit B hB)
      exact ⟨x, hxe, hxB, fun h => hae (h ▸ hxe)⟩
    obtain ⟨x1, hx1e, hx1B, hx1a⟩ := hget B1 hB1
    obtain ⟨x2, hx2e, hx2B, hx2a⟩ := hget B2 hB2
    obtain ⟨x3, hx3e, hx3B, hx3a⟩ := hget B3 hB3
    have hpair1 : B1 = {a, x1} := s4w37_eq_pair (hE B1 hB1).2 (hacom B1 hB1) hx1B (Ne.symm hx1a)
    have hpair2 : B2 = {a, x2} := s4w37_eq_pair (hE B2 hB2).2 (hacom B2 hB2) hx2B (Ne.symm hx2a)
    have hpair3 : B3 = {a, x3} := s4w37_eq_pair (hE B3 hB3).2 (hacom B3 hB3) hx3B (Ne.symm hx3a)
    have hx12 : x1 ≠ x2 := fun h => h12 (by rw [hpair1, hpair2, h])
    have hx13 : x1 ≠ x3 := fun h => h13 (by rw [hpair1, hpair3, h])
    have hx23 : x2 ≠ x3 := fun h => h23 (by rw [hpair2, hpair3, h])
    have hsub3 : ({x1, x2, x3} : Finset V) ⊆ e := by
      intro z hz
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact hx1e
      · exact hx2e
      · exact hx3e
    have hc3 : ({x1, x2, x3} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hx12, hx13]), Finset.card_pair hx23]
    have := Finset.card_le_card hsub3
    omega
  have hsub : ∀ e ∈ s4w37_CT T E, e ⊆ T ∧ e.card = 2 ∧ a ∈ e := by
    intro e he
    obtain ⟨h1, h2, _⟩ := s4w37_mem_CT.mp he
    exact ⟨h1, h2, hstar e he⟩
  exact s4w37_card_star_le hT haT hsub

/-! ### 3. The family dichotomy and the two counting bounds -/

/-- The `E`-part: the distinct `2`-sets among the `M u`. -/
def s4w37_E (U : Finset V) (M : V → Finset V) : Finset (Finset V) :=
  (U.image M).filter (fun B => B.card = 2)

/-- `Qset = CT ∪ E`: the two kinds of "not allowed" pairs. -/
def s4w37_Qset (T : Finset V) (U : Finset V) (M : V → Finset V) : Finset (Finset V) :=
  s4w37_CT T (U.image M) ∪ s4w37_E U M

/-- **Triple-intersection lemma**: a family of `≥ 3` distinct pairs in which every triple has a
common element has a global common element. -/
lemma s4w37_common_of_triples {E : Finset (Finset V)} (hE : ∀ B ∈ E, B.card = 2)
    (h3 : 3 ≤ E.card)
    (htri : ∀ B1 ∈ E, ∀ B2 ∈ E, ∀ B3 ∈ E, B1 ≠ B2 → B1 ≠ B3 → B2 ≠ B3 →
      (B1 ∩ B2 ∩ B3).Nonempty) :
    ∃ a : V, ∀ B ∈ E, a ∈ B := by
  classical
  obtain ⟨B1, B2, B3, h1, h2, h3', h12, h13, h23⟩ := s4w37_three_of_ge h3
  obtain ⟨a, ha⟩ := htri B1 h1 B2 h2 B3 h3' h12 h13 h23
  rw [Finset.mem_inter, Finset.mem_inter] at ha
  obtain ⟨⟨ha1, ha2⟩, ha3⟩ := ha
  obtain ⟨b, hbne, hB1'⟩ := s4w37_pair_of_mem (hE B1 h1) ha1
  obtain ⟨c, hcne, hB2'⟩ := s4w37_pair_of_mem (hE B2 h2) ha2
  have hbc : b ≠ c := fun h => h12 (by rw [hB1', hB2', h])
  refine ⟨a, fun B hB => ?_⟩
  by_cases hBeq1 : B = B1
  · rw [hBeq1]; exact ha1
  by_cases hBeq2 : B = B2
  · rw [hBeq2]; exact ha2
  have hne1 : B1 ≠ B := fun h => hBeq1 h.symm
  have hne2 : B2 ≠ B := fun h => hBeq2 h.symm
  obtain ⟨w, hw⟩ := htri B1 h1 B2 h2 B hB h12 hne1 hne2
  rw [Finset.mem_inter, Finset.mem_inter] at hw
  obtain ⟨⟨hw1, hw2⟩, hwB⟩ := hw
  have hwa : w = a := by
    rw [hB1'] at hw1
    rw [Finset.mem_insert, Finset.mem_singleton] at hw1
    rw [hB2'] at hw2
    rw [Finset.mem_insert, Finset.mem_singleton] at hw2
    rcases hw1 with h | h
    · exact h
    · rcases hw2 with h' | h'
      · exact h'  -- `w = b` and `w = a`
      · exact absurd (h.symm.trans h') hbc
  rw [← hwa]
  exact hwB

/-- **Family dichotomy** (`n = 13`, `k = 5` fold): unless all `M u` coincide with one pair,
at most `8` pairs are "not free and not missed". -/
lemma s4w37_family_bound (T U : Finset V) (M : V → Finset V) (hT : T.card = 6)
    (hU : U.card = 5) (hMsub : ∀ x, M x ⊆ T) (hMcard : ∀ u ∈ U, (M u).card ≤ 2)
    (hne : ¬ ∃ a b, a ≠ b ∧ ∀ u ∈ U, M u = {a, b}) :
    (s4w37_Qset T U M).card ≤ 8 := by
  classical
  set Fs : Finset (Finset V) := U.image M with hFsdef
  set E : Finset (Finset V) := Fs.filter (fun B => B.card = 2) with hEdef
  have hQeq : s4w37_Qset T U M = s4w37_CT T Fs ∪ E := by
    rw [s4w37_Qset, s4w37_E, ← hFsdef, ← hEdef]
  rw [hQeq]
  have hFscard : Fs.card ≤ 5 := by
    calc Fs.card ≤ U.card := by rw [hFsdef]; exact Finset.card_image_le
      _ = 5 := hU
  have hFs1 : 1 ≤ Fs.card := by
    obtain ⟨u0, hu0⟩ : U.Nonempty := Finset.card_pos.mp (by omega)
    exact Finset.card_pos.mpr ⟨M u0, by
      rw [hFsdef]; exact Finset.mem_image.mpr ⟨u0, hu0, rfl⟩⟩
  have hFssub : ∀ B ∈ Fs, B ⊆ T := by
    intro B hB
    rw [hFsdef] at hB
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hB
    exact hMsub u
  have hFs2 : ∀ B ∈ Fs, B.card ≤ 2 := by
    intro B hB
    rw [hFsdef] at hB
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hB
    exact hMcard u hu
  by_cases hA : (∅ : Finset V) ∈ Fs
  · -- `C = ∅`
    have hCTempty : s4w37_CT T Fs = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      obtain ⟨_, _, hhit⟩ := s4w37_mem_CT.mp he
      have h1 := hhit ∅ hA
      rw [Finset.inter_empty] at h1
      exact Finset.not_nonempty_empty h1
    rw [hCTempty, Finset.empty_union]
    have hEc : E.card ≤ 5 := by
      rw [hEdef]
      exact le_trans (Finset.card_le_card (Finset.filter_subset _ _)) hFscard
    omega
  · by_cases hsing : ∃ B ∈ Fs, B.card = 1
    · -- a singleton `{x} ∈ Fs`: every transversal contains `x`
      obtain ⟨B0, hB0, hB0c⟩ := hsing
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hB0c
      have hxT : x ∈ T := by
        have h := hFssub B0 hB0
        rw [hx] at h
        exact h (Finset.mem_singleton_self x)
      have hCTsub : s4w37_CT T Fs ⊆ (s4w37_pairs T).filter (fun e => x ∈ e) := by
        intro e he
        obtain ⟨heT, hec, hhit⟩ := s4w37_mem_CT.mp he
        rw [Finset.mem_filter]
        refine ⟨s4w37_mem_pairs.mpr ⟨heT, hec⟩, ?_⟩
        obtain ⟨z, hze, hzB⟩ := s4w37_exists_mem_of_inter (hhit B0 hB0)
        rw [hx, Finset.mem_singleton] at hzB
        exact hzB ▸ hze
      have hstarle : ((s4w37_pairs T).filter (fun e => x ∈ e)).card ≤ 5 := by
        refine s4w37_card_star_le hT hxT ?_
        intro e he
        rw [Finset.mem_filter] at he
        obtain ⟨h1, h2⟩ := s4w37_mem_pairs.mp he.1
        exact ⟨h1, h2, he.2⟩
      have hCTle : (s4w37_CT T Fs).card ≤ 5 :=
        le_trans (Finset.card_le_card hCTsub) hstarle
      have hE4 : E.card ≤ 4 := by
        have hsub : E ⊆ Fs.erase B0 := by
          intro B hB'
          rw [hEdef, Finset.mem_filter] at hB'
          rw [Finset.mem_erase]
          refine ⟨?_, hB'.1⟩
          intro hEq
          have hBc : B.card = 2 := hB'.2
          rw [hEq, hB0c] at hBc
          exact absurd hBc (by norm_num)
        calc E.card ≤ (Fs.erase B0).card := Finset.card_le_card hsub
          _ = Fs.card - 1 := Finset.card_erase_of_mem hB0
          _ ≤ 4 := by omega
      by_cases hsmall : (s4w37_CT T Fs).card ≤ 4
      · have h1 := Finset.card_union_le (s4w37_CT T Fs) E
        omega
      · push_neg at hsmall
        have hCeq : s4w37_CT T Fs = (s4w37_pairs T).filter (fun e => x ∈ e) := by
          refine Finset.eq_of_subset_of_card_le hCTsub ?_
          omega
        have hEsub : E ⊆ s4w37_CT T Fs := by
          intro B hB'
          rw [hEdef, Finset.mem_filter] at hB'
          obtain ⟨hBFs, hBc⟩ := hB'
          have hxmem : x ∈ B := by
            by_contra hxnot
            have hsubT : T ⊆ insert x B := by
              intro y hy
              by_cases hyx : y = x
              · exact Finset.mem_insert.mpr (Or.inl hyx)
              · have hpairT : ({x, y} : Finset V) ⊆ T := by
                  intro z hz
                  rw [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl
                  · exact hxT
                  · exact hy
                have hcard2 : ({x, y} : Finset V).card = 2 :=
                  Finset.card_pair (Ne.symm hyx)
                have hmem : ({x, y} : Finset V) ∈ (s4w37_pairs T).filter (fun e => x ∈ e) := by
                  rw [Finset.mem_filter]
                  exact ⟨s4w37_mem_pairs.mpr ⟨hpairT, hcard2⟩,
                    Finset.mem_insert_self x {y}⟩
                rw [← hCeq] at hmem
                obtain ⟨z, hz1, hzB⟩ :=
                  s4w37_exists_mem_of_inter ((s4w37_mem_CT.mp hmem).2.2 B hBFs)
                rw [Finset.mem_insert, Finset.mem_singleton] at hz1
                rcases hz1 with hcon | hcon
                · exact absurd (hcon ▸ hzB) hxnot
                · exact Finset.mem_insert.mpr (Or.inr (hcon ▸ hzB))
            have h1 := Finset.card_le_card hsubT
            have h2 : (insert x B).card ≤ B.card + 1 := Finset.card_insert_le x B
            omega
          have hBstar : B ∈ (s4w37_pairs T).filter (fun e => x ∈ e) := by
            rw [Finset.mem_filter]
            exact ⟨s4w37_mem_pairs.mpr ⟨hFssub B hBFs, hBc⟩, hxmem⟩
          rw [← hCeq] at hBstar
          exact hBstar
        have h1 : (s4w37_CT T Fs ∪ E).card ≤ 5 := by
          calc (s4w37_CT T Fs ∪ E).card ≤ (s4w37_CT T Fs).card :=
                Finset.card_le_card (Finset.union_subset Finset.Subset.rfl hEsub)
            _ ≤ 5 := hCTle
        omega
    · -- no `∅`, no singleton: every member of `Fs` is a pair
      have hFall2 : ∀ B ∈ Fs, B.card = 2 := by
        intro B hBm
        have h1 := hFs2 B hBm
        have h0 : B.card ≠ 0 := by
          intro hcard
          exact hA (by rw [← Finset.card_eq_zero.mp hcard]; exact hBm)
        have h1' : B.card ≠ 1 := fun hcard => hsing ⟨B, hBm, hcard⟩
        omega
      have hEeq : E = Fs := by
        rw [hEdef]
        ext B
        rw [Finset.mem_filter]
        exact ⟨fun h => h.1, fun h => ⟨h, hFall2 B h⟩⟩
      have hEcard_eq : E.card = Fs.card := by rw [hEeq]
      by_cases hl1 : Fs.card = 1
      · exfalso
        obtain ⟨B, hB⟩ := Finset.card_eq_one.mp hl1
        have hBc : B.card = 2 := hFall2 B (by rw [hB]; simp)
        obtain ⟨a, b, hab, hBeq⟩ := Finset.card_eq_two.mp hBc
        exact hne ⟨a, b, hab, fun u hu => by
          have hmem : M u ∈ Fs := by
            rw [hFsdef]; exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
          rw [hB, Finset.mem_singleton] at hmem
          rw [hmem, hBeq]⟩
      · by_cases hl2 : Fs.card = 2
        · obtain ⟨B1, B2, h12, hFseq⟩ := Finset.card_eq_two.mp hl2
          have hB1Fs : B1 ∈ Fs := by rw [hFseq]; simp
          have hB2Fs : B2 ∈ Fs := by rw [hFseq]; simp
          have hmono : s4w37_CT T Fs ⊆ s4w37_CT T {B1, B2} := by
            refine s4w37_CT_mono ?_
            rw [hFseq]
          have hle := s4w37_CT_two_le hT (hFssub B1 hB1Fs) (hFssub B2 hB2Fs)
            (hFall2 B1 hB1Fs) (hFall2 B2 hB2Fs) h12
          have h1 := Finset.card_le_card hmono
          have h2 := Finset.card_union_le (s4w37_CT T Fs) E
          omega
        · by_cases hl3 : Fs.card = 3
          · obtain ⟨B1, B2, B3, h1, h2, h3, h12, h13, h23⟩ :=
              s4w37_three_of_ge (by omega : 3 ≤ Fs.card)
            have hFseq : Fs = {B1, B2, B3} := by
              symm
              refine Finset.eq_of_subset_of_card_le ?_ ?_
              · intro z hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl | rfl <;> assumption
              · rw [hl3]
                have hc : ({B1, B2, B3} : Finset (Finset V)).card = 3 := by
                  rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
                    Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
                omega
            have hCT5 : (s4w37_CT T Fs).card ≤ 5 := by
              by_cases htri : (B1 ∩ B2 ∩ B3).Nonempty
              · obtain ⟨a, ha⟩ := htri
                rw [Finset.mem_inter, Finset.mem_inter] at ha
                obtain ⟨⟨ha1, ha2⟩, ha3⟩ := ha
                have haT : a ∈ T := hFssub B1 h1 ha1
                have hacom : ∀ B ∈ Fs, a ∈ B := by
                  intro B hB
                  rw [hFseq] at hB
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hB
                  rcases hB with rfl | rfl | rfl
                  · exact ha1
                  · exact ha2
                  · exact ha3
                exact s4w37_CT_le_of_common hT (fun B hB => ⟨hFssub B hB, hFall2 B hB⟩)
                  haT hacom (by omega)
              · have hle3 := s4w37_CT_three_le hT (hFssub B1 h1) (hFssub B2 h2)
                  (hFssub B3 h3) (hFall2 B1 h1) (hFall2 B2 h2) (hFall2 B3 h3)
                  h12 h13 h23 htri
                have hsub : s4w37_CT T Fs ⊆ s4w37_CT T {B1, B2, B3} := by
                  refine s4w37_CT_mono ?_
                  rw [hFseq]
                have := Finset.card_le_card hsub
                omega
            have h1 := Finset.card_union_le (s4w37_CT T Fs) E
            omega
          · -- `4 ≤ Fs.card`
            by_cases htri : ∃ B1 ∈ Fs, ∃ B2 ∈ Fs, ∃ B3 ∈ Fs,
                B1 ≠ B2 ∧ B1 ≠ B3 ∧ B2 ≠ B3 ∧ ¬ (B1 ∩ B2 ∩ B3).Nonempty
            · obtain ⟨B1, h1, B2, h2, B3, h3, h12, h13, h23, hempty⟩ := htri
              have hle3 := s4w37_CT_three_le hT (hFssub B1 h1) (hFssub B2 h2)
                (hFssub B3 h3) (hFall2 B1 h1) (hFall2 B2 h2) (hFall2 B3 h3)
                h12 h13 h23 hempty
              have hsubFs : ({B1, B2, B3} : Finset (Finset V)) ⊆ Fs := by
                intro z hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl | rfl <;> assumption
              have hmono := s4w37_CT_mono (T := T) hsubFs
              have h1 : (s4w37_CT T Fs).card ≤ 3 := le_trans (Finset.card_le_card hmono) hle3
              have h2 := Finset.card_union_le (s4w37_CT T Fs) E
              omega
            · have htri' : ∀ B1 ∈ Fs, ∀ B2 ∈ Fs, ∀ B3 ∈ Fs, B1 ≠ B2 → B1 ≠ B3 → B2 ≠ B3 →
                  (B1 ∩ B2 ∩ B3).Nonempty := by
                intro B1 h1 B2 h2 B3 h3 a b c
                by_contra hcon
                exact htri ⟨B1, h1, B2, h2, B3, h3, a, b, c, hcon⟩
              obtain ⟨a, hacom⟩ := s4w37_common_of_triples (fun B hB => hFall2 B hB)
                (by omega) htri'
              have haT : a ∈ T := by
                obtain ⟨B0, hB0⟩ : Fs.Nonempty := Finset.card_pos.mp (by omega)
                exact hFssub B0 hB0 (hacom B0 hB0)
              have hCT5 : (s4w37_CT T Fs).card ≤ 5 :=
                s4w37_CT_le_of_common hT (fun B hB => ⟨hFssub B hB, hFall2 B hB⟩)
                  haT hacom (by omega)
              have hEsub : E ⊆ s4w37_CT T Fs := by
                intro B hB'
                rw [hEeq] at hB'
                rw [s4w37_mem_CT]
                refine ⟨hFssub B hB', hFall2 B hB', fun B' hB'' => ?_⟩
                exact ⟨a, Finset.mem_inter.mpr ⟨hacom B hB', hacom B' hB''⟩⟩
              have h1 : (s4w37_CT T Fs ∪ E).card ≤ 5 := by
                calc (s4w37_CT T Fs ∪ E).card ≤ (s4w37_CT T Fs).card :=
                      Finset.card_le_card (Finset.union_subset Finset.Subset.rfl hEsub)
                  _ ≤ 5 := hCT5
              omega

/-! ### 4. The counting contradiction ⇒ `S4W36K5Count V` -/

/-- Split a set inside `insert p (insert q U)` into its `U`-part and its `{p, q}`-part. -/
lemma s4w37_card_split {B U : Finset V} {p q : V} (hpq : p ≠ q) (hpU : p ∉ U)
    (hqU : q ∉ U) (hB : B ⊆ insert p (insert q U)) :
    B.card = (B ∩ U).card + (B ∩ ({p, q} : Finset V)).card := by
  classical
  have hunion : B = (B ∩ U) ∪ (B ∩ ({p, q} : Finset V)) := by
    ext z
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hz
      have hz' := hB hz
      rw [Finset.mem_insert, Finset.mem_insert] at hz'
      rcases hz' with rfl | rfl | hzU
      · exact Or.inr ⟨hz, Or.inl rfl⟩
      · exact Or.inr ⟨hz, Or.inr rfl⟩
      · exact Or.inl ⟨hz, hzU⟩
    · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
  have hdisj : Disjoint (B ∩ U) (B ∩ ({p, q} : Finset V)) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨_, hzU⟩ := Finset.mem_inter.mp hz1
    obtain ⟨_, hzpq⟩ := Finset.mem_inter.mp hz2
    rw [Finset.mem_insert, Finset.mem_singleton] at hzpq
    rcases hzpq with h | h
    · exact hpU (h ▸ hzU)
    · exact hqU (h ▸ hzU)
  calc B.card = ((B ∩ U) ∪ (B ∩ ({p, q} : Finset V))).card := congrArg Finset.card hunion
    _ = (B ∩ U).card + (B ∩ ({p, q} : Finset V)).card := Finset.card_union_of_disjoint hdisj

/-- **`S4W36K5Count` for any finite type**: the `k = 5` fold.** -/
theorem s4w37_k5_count (X : Type*) [Fintype X] [DecidableEq X] : S4W36K5Count X := by
  classical
  unfold S4W36K5Count
  intro T U p q Q A hT hU hpq hdisj hp hq hQsub hQU hAsub hAU hC hP
  set M : X → Finset X := fun x => T \ Q x with hMdef
  set P : Finset X := T.filter (fun t => p ∈ A t) with hPdef
  set R : Finset X := T.filter (fun t => q ∈ A t) with hRdef
  by_contra hRle
  have hR3 : 3 ≤ R.card := by omega
  have hP3 : 3 ≤ P.card := hP
  have hMmem : ∀ (x z : X), z ∈ M x ↔ z ∈ T ∧ z ∉ Q x := by
    intro x z; rw [hMdef]; exact Finset.mem_sdiff
  have hMsub : ∀ x, M x ⊆ T := by
    intro x z hz; exact ((hMmem x z).mp hz).1
  have hMcard : ∀ u ∈ U, (M u).card ≤ 2 := by
    intro u hu
    have h1 : (M u).card = T.card - (Q u).card := by
      rw [hMdef]; exact Finset.card_sdiff_of_subset (hQsub u)
    have h2 := hQU u hu
    omega
  have hPT : P ⊆ T := by rw [hPdef]; exact Finset.filter_subset _ _
  have hRT : R ⊆ T := by rw [hRdef]; exact Finset.filter_subset _ _
  have hPmem : ∀ t ∈ T, t ∈ P ↔ p ∈ A t := by
    intro t ht; rw [hPdef, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨ht, h⟩⟩
  have hRmem : ∀ t ∈ T, t ∈ R ↔ q ∈ A t := by
    intro t ht; rw [hRdef, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨ht, h⟩⟩
  -- the key pair dichotomy
  have hkey : ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' →
      (p ∈ A t ∨ p ∈ A t') → (q ∈ A t ∨ q ∈ A t') →
      (∀ u ∈ U, t ∈ M u ∨ t' ∈ M u) ∨ (∃ u ∈ U, t ∈ M u ∧ t' ∈ M u) := by
    intro t ht t' ht' hne hpA hqA
    by_cases hfree : ∀ u ∈ U, t ∈ M u ∨ t' ∈ M u
    · exact Or.inl hfree
    · right
      push_neg at hfree
      obtain ⟨u, hu, htu, ht'u⟩ := hfree
      have htQu : t ∈ Q u := by
        by_contra hcon
        exact htu ((hMmem u t).mpr ⟨ht, hcon⟩)
      have ht'Qu : t' ∈ Q u := by
        by_contra hcon
        exact ht'u ((hMmem u t').mpr ⟨ht', hcon⟩)
      have hC' := hC u hu t ht htQu t' ht' ht'Qu hne
      have hunion : Q u ∪ Q t ∪ Q t' = T \ (M u ∩ M t ∩ M t') := by
        ext z
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
        constructor
        · intro hz
          rcases hz with (hz | hz) | hz
          · exact ⟨hQsub u hz, fun hcon => ((hMmem u z).mp hcon.1.1).2 hz⟩
          · exact ⟨hQsub t hz, fun hcon => ((hMmem t z).mp hcon.1.2).2 hz⟩
          · exact ⟨hQsub t' hz, fun hcon => ((hMmem t' z).mp hcon.2).2 hz⟩
        · rintro ⟨hzT, hznot⟩
          by_contra hcon
          have h1 : z ∉ Q u := fun h => hcon (Or.inl (Or.inl h))
          have h2 : z ∉ Q t := fun h => hcon (Or.inl (Or.inr h))
          have h3 : z ∉ Q t' := fun h => hcon (Or.inr h)
          exact hznot ⟨⟨(hMmem u z).mpr ⟨hzT, h1⟩, (hMmem t z).mpr ⟨hzT, h2⟩⟩,
            (hMmem t' z).mpr ⟨hzT, h3⟩⟩
      have hcapT : (M u ∩ M t ∩ M t') ⊆ T := by
        intro z hz
        simp only [Finset.mem_inter] at hz
        exact ((hMmem u z).mp hz.1.1).1
      have hcard1 : (Q u ∪ Q t ∪ Q t').card = 6 - (M u ∩ M t ∩ M t').card := by
        rw [hunion, Finset.card_sdiff_of_subset hcapT, hT]
      have hcap2 : (M u ∩ M t ∩ M t').card ≤ 2 := by
        calc (M u ∩ M t ∩ M t').card ≤ (M u).card :=
              Finset.card_le_card (Finset.inter_subset_left.trans Finset.inter_subset_left)
          _ ≤ 2 := hMcard u hu
      have hAsub' : A t ∪ A t' ⊆ insert p (insert q U) := by
        intro z hz
        rcases Finset.mem_union.mp hz with h | h
        · exact hAsub t ht h
        · exact hAsub t' ht' h
      have hApart : (A t ∪ A t').card = ((A t ∪ A t') ∩ U).card + 2 := by
        rw [s4w37_card_split hpq (fun h => hp (Finset.mem_union_left T h)) (fun h => hq (Finset.mem_union_left T h)) hAsub']
        congr 1
        have hp' : p ∈ (A t ∪ A t') ∩ ({p, q} : Finset X) := by
          refine Finset.mem_inter.mpr ⟨?_, by simp⟩
          rcases hpA with h | h
          · exact Finset.mem_union_left _ h
          · exact Finset.mem_union_right _ h
        have hq' : q ∈ (A t ∪ A t') ∩ ({p, q} : Finset X) := by
          refine Finset.mem_inter.mpr ⟨?_, by simp⟩
          rcases hqA with h | h
          · exact Finset.mem_union_left _ h
          · exact Finset.mem_union_right _ h
        have hpair : ({p, q} : Finset X) ⊆ (A t ∪ A t') ∩ ({p, q} : Finset X) := by
          intro z hz
          rw [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact hp'
          · exact hq'
        have h1 : 2 ≤ ((A t ∪ A t') ∩ ({p, q} : Finset X)).card := by
          have := Finset.card_le_card hpair
          rwa [Finset.card_pair hpq] at this
        have h2 : ((A t ∪ A t') ∩ ({p, q} : Finset X)).card ≤ 2 := by
          have := Finset.card_le_card (Finset.inter_subset_right :
            (A t ∪ A t') ∩ ({p, q} : Finset X) ⊆ ({p, q} : Finset X))
          rwa [Finset.card_pair hpq] at this
        omega
      have hN1 : (A t ∪ A t') ∩ U = (A t ∩ U) ∪ (A t' ∩ U) := by
        ext z
        simp only [Finset.mem_inter, Finset.mem_union]
        tauto
      have hNcard : ((A t ∩ U) ∪ (A t' ∩ U)).card
          = 5 - (U.filter (fun v => t ∈ M v ∧ t' ∈ M v)).card := by
        have heq : (A t ∩ U) ∪ (A t' ∩ U) = U \ (U.filter (fun v => t ∈ M v ∧ t' ∈ M v)) := by
          ext z
          simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_inter]
          constructor
          · rintro (⟨hzA, hzU⟩ | ⟨hzA, hzU⟩)
            · exact ⟨hzU, fun hcon => ((hMmem z t).mp hcon.2.1).2
                ((hAU z hzU t ht).mp hzA)⟩
            · exact ⟨hzU, fun hcon => ((hMmem z t').mp hcon.2.2).2
                ((hAU z hzU t' ht').mp hzA)⟩
          · rintro ⟨hzU, hcon⟩
            by_contra hneg
            have hzAt : z ∉ A t := fun h => hneg (Or.inl ⟨h, hzU⟩)
            have hzAt' : z ∉ A t' := fun h => hneg (Or.inr ⟨h, hzU⟩)
            exact hcon ⟨hzU, (hMmem z t).mpr ⟨ht, fun h => hzAt ((hAU z hzU t ht).mpr h)⟩,
              (hMmem z t').mpr ⟨ht', fun h => hzAt' ((hAU z hzU t' ht').mpr h)⟩⟩
        rw [heq, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hU]
      have hScard : 1 ≤ (U.filter (fun v => t ∈ M v ∧ t' ∈ M v)).card := by
        rw [hcard1, hApart, hN1, hNcard] at hC'
        omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hScard
      rw [Finset.mem_filter] at hv
      exact ⟨v, hv.1, hv.2.1, hv.2.2⟩
  -- ordered-pair counting on `T`
  set Z : Finset (X × X) := T.offDiag with hZdef
  have hZcard : Z.card = 30 := by
    rw [hZdef, Finset.offDiag_card, hT]
  set Hp : Finset (X × X) :=
    Z.filter (fun z => (p ∈ A z.1 ∨ p ∈ A z.2) ∧ (q ∈ A z.1 ∨ q ∈ A z.2)) with hHpdef
  set Bp : Finset (X × X) :=
    Z.filter (fun z => ¬ ((p ∈ A z.1 ∨ p ∈ A z.2) ∧ (q ∈ A z.1 ∨ q ∈ A z.2))) with hBpdef
  have hHB : Hp.card + Bp.card = 30 := by
    have h := Finset.card_filter_add_card_filter_not (s := Z)
      (p := fun z : X × X => (p ∈ A z.1 ∨ p ∈ A z.2) ∧ (q ∈ A z.1 ∨ q ∈ A z.2))
    rw [hZcard] at h
    rw [hHpdef, hBpdef]
    exact h
  have hBp_le : Bp.card ≤ 12 := by
    set B1 : Finset (X × X) := Z.filter (fun z => p ∉ A z.1 ∧ p ∉ A z.2) with hB1def
    set B2 : Finset (X × X) := Z.filter (fun z => q ∉ A z.1 ∧ q ∉ A z.2) with hB2def
    have hsub12 : Bp ⊆ B1 ∪ B2 := by
      intro z hz
      rw [hBpdef, Finset.mem_filter] at hz
      obtain ⟨hzZ, hzH⟩ := hz
      rw [Finset.mem_union]
      by_cases h1 : p ∈ A z.1 ∨ p ∈ A z.2
      · right
        rw [hB2def, Finset.mem_filter]
        refine ⟨hzZ, ?_, ?_⟩
        · intro hc; exact hzH ⟨h1, Or.inl hc⟩
        · intro hc; exact hzH ⟨h1, Or.inr hc⟩
      · left
        rw [hB1def, Finset.mem_filter]
        refine ⟨hzZ, ?_, ?_⟩
        · intro hc; exact h1 (Or.inl hc)
        · intro hc; exact h1 (Or.inr hc)
    have hB1le : B1.card ≤ 6 := by
      have hsub : B1 ⊆ (T \ P).offDiag := by
        intro z hz
        rw [hB1def, Finset.mem_filter] at hz
        obtain ⟨hzZ, hzp⟩ := hz
        rw [hZdef, Finset.mem_offDiag] at hzZ
        rw [Finset.mem_offDiag]
        obtain ⟨h1, h2, h3⟩ := hzZ
        refine ⟨?_, ?_, h3⟩
        · by_contra hc
          have hzP : z.1 ∈ P := by
            by_contra h
            exact hc (Finset.mem_sdiff.mpr ⟨h1, h⟩)
          exact hzp.1 ((hPmem z.1 h1).mp hzP)
        · by_contra hc
          have hzP : z.2 ∈ P := by
            by_contra h
            exact hc (Finset.mem_sdiff.mpr ⟨h2, h⟩)
          exact hzp.2 ((hPmem z.2 h2).mp hzP)
      have h1 := Finset.card_le_card hsub
      rw [Finset.offDiag_card] at h1
      have hPTc : (T \ P).card ≤ 3 := by
        have := Finset.card_sdiff_of_subset hPT
        omega
      have hn : (T \ P).card * (T \ P).card - (T \ P).card ≤ 6 := by
        rcases (by omega : (T \ P).card = 0 ∨ (T \ P).card = 1 ∨ (T \ P).card = 2 ∨
            (T \ P).card = 3) with h0 | h0 | h0 | h0 <;> rw [h0] <;> norm_num
      omega
    have hB2le : B2.card ≤ 6 := by
      have hsub : B2 ⊆ (T \ R).offDiag := by
        intro z hz
        rw [hB2def, Finset.mem_filter] at hz
        obtain ⟨hzZ, hzq⟩ := hz
        rw [hZdef, Finset.mem_offDiag] at hzZ
        rw [Finset.mem_offDiag]
        obtain ⟨h1, h2, h3⟩ := hzZ
        refine ⟨?_, ?_, h3⟩
        · by_contra hc
          have hzR : z.1 ∈ R := by
            by_contra h
            exact hc (Finset.mem_sdiff.mpr ⟨h1, h⟩)
          exact hzq.1 ((hRmem z.1 h1).mp hzR)
        · by_contra hc
          have hzR : z.2 ∈ R := by
            by_contra h
            exact hc (Finset.mem_sdiff.mpr ⟨h2, h⟩)
          exact hzq.2 ((hRmem z.2 h2).mp hzR)
      have h1 := Finset.card_le_card hsub
      rw [Finset.offDiag_card] at h1
      have hRTc : (T \ R).card ≤ 3 := by
        have := Finset.card_sdiff_of_subset hRT
        omega
      have hn : (T \ R).card * (T \ R).card - (T \ R).card ≤ 6 := by
        rcases (by omega : (T \ R).card = 0 ∨ (T \ R).card = 1 ∨ (T \ R).card = 2 ∨
            (T \ R).card = 3) with h0 | h0 | h0 | h0 <;> rw [h0] <;> norm_num
      omega
    have h1 := Finset.card_le_card hsub12
    have h2 := Finset.card_union_le B1 B2
    omega
  have hHp_ge : 18 ≤ Hp.card := by omega
  -- upper bound: `Hp` injects into the `2`-element lift of `Qset`
  have hHp_le : Hp.card ≤ 2 * (s4w37_Qset T U M).card := by
    set Qset : Finset (Finset X) := s4w37_Qset T U M with hQsetdef
    set Sset : Finset (Finset X × X) :=
      Qset.biUnion (fun B => B.image (fun x => (B, x))) with hSsetdef
    have hSsetcard : Sset.card ≤ 2 * Qset.card := by
      have hpd : (↑Qset : Set (Finset X)).PairwiseDisjoint
          (fun B : Finset X => B.image (fun x => (B, x))) := by
        rw [Finset.pairwiseDisjoint_iff]
        intro B1 h1 B2 h2 hinter
        obtain ⟨z, hz⟩ := hinter
        rw [Finset.mem_inter] at hz
        obtain ⟨hz1, hz2⟩ := hz
        rw [Finset.mem_image] at hz1 hz2
        obtain ⟨x1, _, hx1⟩ := hz1
        obtain ⟨x2, _, hx2⟩ := hz2
        have heq' : ((B1, x1) : Finset X × X) = (B2, x2) := by rw [hx1, hx2]
        exact (Prod.mk.inj heq').1
      rw [hSsetdef, Finset.card_biUnion hpd]
      have hsum : ∑ B ∈ Qset, (B.image (fun x => (B, x))).card = ∑ _B ∈ Qset, 2 := by
        refine Finset.sum_congr rfl (fun B hB => ?_)
        have hinj : Function.Injective (fun x : X => ((B, x) : Finset X × X)) := by
          intro x y hxy
          exact (Prod.mk.inj hxy).2
        rw [Finset.card_image_of_injective _ hinj]
        have hBQ : B ∈ Qset := hB
        rw [hQsetdef] at hBQ
        rcases Finset.mem_union.mp hBQ with h | h
        · exact (s4w37_mem_CT.mp h).2.1
        · rw [s4w37_E, Finset.mem_filter] at h
          exact h.2
      rw [hsum, Finset.sum_const, smul_eq_mul]
      omega
    have hle : Hp.card ≤ Sset.card := by
      refine Finset.card_le_card_of_injOn
        (fun z : X × X => (({z.1, z.2} : Finset X), z.1)) ?_ ?_
      · -- maps into `Sset`
        intro z hz
        rw [Finset.mem_coe, hHpdef, Finset.mem_filter] at hz
        obtain ⟨hzZ, hHz⟩ := hz
        rw [hZdef, Finset.mem_offDiag] at hzZ
        obtain ⟨hzT1, hzT2, hzne⟩ := hzZ
        have hecard : ({z.1, z.2} : Finset X).card = 2 := Finset.card_pair hzne
        have heT : ({z.1, z.2} : Finset X) ⊆ T := by
          intro w hw
          rw [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact hzT1
          · exact hzT2
        have heQ : ({z.1, z.2} : Finset X) ∈ Qset := by
          rw [hQsetdef, s4w37_Qset, Finset.mem_union]
          rcases hkey z.1 hzT1 z.2 hzT2 hzne hHz.1 hHz.2 with hfree | hmiss
          · left
            rw [s4w37_mem_CT]
            refine ⟨heT, hecard, fun B hB => ?_⟩
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hB
            rcases hfree u hu with h | h
            · exact ⟨z.1, Finset.mem_inter.mpr ⟨by simp, h⟩⟩
            · exact ⟨z.2, Finset.mem_inter.mpr ⟨by simp, h⟩⟩
          · right
            obtain ⟨v, hvU, hv1, hv2⟩ := hmiss
            have hMv2 : (M v).card = 2 := by
              have h1 : ({z.1, z.2} : Finset X) ⊆ M v := by
                intro w hw
                rw [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl
                · exact hv1
                · exact hv2
              have h2 := Finset.card_le_card h1
              rw [hecard] at h2
              have h3 := hMcard v hvU
              omega
            rw [s4w37_E, Finset.mem_filter]
            exact ⟨Finset.mem_image.mpr ⟨v, hvU, s4w37_eq_pair hMv2 hv1 hv2 hzne⟩, hecard⟩
        rw [Finset.mem_coe, hSsetdef, Finset.mem_biUnion]
        exact ⟨_, heQ, Finset.mem_image.mpr ⟨z.1, by simp, rfl⟩⟩
      · -- injective on `Hp`
        intro z hz z' hz' heq
        rw [Finset.mem_coe] at hz hz'
        have h1 : ({z.1, z.2} : Finset X) = {z'.1, z'.2} := congrArg Prod.fst heq
        have h2 : z.1 = z'.1 := congrArg Prod.snd heq
        have hz'Z : z' ∈ Z := (Finset.mem_filter.mp (by rw [← hHpdef]; exact hz')).1
        have hne' : z'.1 ≠ z'.2 :=
          (Finset.mem_offDiag.mp (by rw [← hZdef]; exact hz'Z)).2.2
        have h3 : z.2 = z'.2 := by
          have hm : z'.2 ∈ ({z.1, z.2} : Finset X) := by rw [h1]; simp
          rw [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with hm | hm
          · exact absurd (hm.trans h2).symm hne'
          · exact hm.symm
        exact Prod.ext h2 h3
    omega
  -- the dichotomy
  by_cases halleq : ∃ a b, a ≠ b ∧ ∀ u ∈ U, M u = {a, b}
  · obtain ⟨a, b, hab, hMab⟩ := halleq
    obtain ⟨u0, hu0⟩ : U.Nonempty := Finset.card_pos.mp (by omega)
    have haT : a ∈ T := by
      have h : a ∈ M u0 := by rw [hMab u0 hu0]; simp
      exact hMsub u0 h
    have hbT : b ∈ T := by
      have h : b ∈ M u0 := by rw [hMab u0 hu0]; simp
      exact hMsub u0 h
    have hpairT : ({a, b} : Finset X) ⊆ T := by
      intro z hz
      rw [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact haT
      · exact hbT
    have hTab : (T \ ({a, b} : Finset X)).card = 4 := by
      rw [Finset.card_sdiff_of_subset hpairT, hT, Finset.card_pair hab]
    have hnotH : ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → t ∉ ({a, b} : Finset X) →
        t' ∉ ({a, b} : Finset X) →
        ¬ ((p ∈ A t ∨ p ∈ A t') ∧ (q ∈ A t ∨ q ∈ A t')) := by
      intro t ht t' ht' hne htnab ht'not hH
      rcases hkey t ht t' ht' hne hH.1 hH.2 with hfree | ⟨v, hvU, hv1, hv2⟩
      · have h1 := hfree u0 hu0
        rw [hMab u0 hu0] at h1
        rcases h1 with h1a | h1b
        · exact htnab h1a
        · exact ht'not h1b
      · rw [hMab v hvU] at hv1
        exact htnab hv1
    -- `P` and `R` each meet `T \ {a,b}`
    have hx : ∃ x ∈ P, x ∉ ({a, b} : Finset X) := by
      by_contra hcon
      push_neg at hcon
      have hle := Finset.card_le_card hcon
      rw [Finset.card_pair hab] at hle
      omega
    have hy : ∃ y ∈ R, y ∉ ({a, b} : Finset X) := by
      by_contra hcon
      push_neg at hcon
      have hle := Finset.card_le_card hcon
      rw [Finset.card_pair hab] at hle
      omega
    obtain ⟨x, hxP, hxnotab⟩ := hx
    obtain ⟨y, hyR, hynotab⟩ := hy
    have hxT : x ∈ T := hPT hxP
    have hyT : y ∈ T := hRT hyR
    have hpx : p ∈ A x := (hPmem x hxT).mp hxP
    have hqy : q ∈ A y := (hRmem y hyT).mp hyR
    by_cases hxy : x = y
    · have hw : ∃ w ∈ T \ ({a, b} : Finset X), w ≠ x := by
        by_contra hcon
        push_neg at hcon
        have hsubw : T \ ({a, b} : Finset X) ⊆ {x} := by
          intro z hz; exact Finset.mem_singleton.mpr (hcon z hz)
        have hle := Finset.card_le_card hsubw
        rw [Finset.card_singleton, hTab] at hle
        omega
      obtain ⟨w, hwsub, hwne⟩ := hw
      have hwT : w ∈ T := (Finset.mem_sdiff.mp hwsub).1
      have hwnotab : w ∉ ({a, b} : Finset X) := (Finset.mem_sdiff.mp hwsub).2
      exact hnotH x hxT w hwT (Ne.symm hwne) hxnotab hwnotab
        ⟨Or.inl hpx, Or.inl (hxy ▸ hqy)⟩
    · exact hnotH x hxT y hyT hxy hxnotab hynotab ⟨Or.inl hpx, Or.inr hqy⟩
  · have hQ8 := s4w37_family_bound T U M hT hU hMsub hMcard halleq
    omega

/-- **`S4W36Gap V 5` is UNCONDITIONAL** (the `k = 5` cell of `n = 13` is closed). -/
theorem s4w36_gap5 : S4W36Gap V 5 :=
  s4w36_k5_gap_of_count (s4w37_k5_count V)

/-- **`n = 13` `hstar3`, conditional only on the cells `k = 3` and `k = 4`** (the `k = 5` cell is
unconditional by `s4w36_gap5`). -/
theorem s4w36_hstar3_n13_of' (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4)
    (hg3 : S4W36Gap V 3) (hg4 : S4W36Gap V 4) :
    ∀ (S : Finset V), z ∉ S → 3 ≤ S.card →
      (∀ s ∈ S, ∃ w : V, w ≠ z ∧ w ∉ S ∧ G.Adj s w) →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ IsConnectedSet G (S ∪ {z}) → Fintype.card V = 13 →
      ∃ (u v w : V), G.Adj u v ∧ G.Adj u w ∧ v ≠ w ∧
        11 ≤ ((insert u (insert v ({w} : Finset V))).biUnion (fun x => closedN G x)).card :=
  s4w36_hstar3_n13_of G hConn z hrest hdz hg3 hg4 s4w36_gap5

-- audits
#print axioms WOWII190.s4w37_k5_count
#print axioms WOWII190.s4w36_gap5
#print axioms WOWII190.s4w36_hstar3_n13_of'

end WOWII190
