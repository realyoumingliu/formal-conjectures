import WOWII190.R38_S4_KCells30

set_option maxHeartbeats 1000000

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Complement form for a big `a`**: if `d_a = 5` and `w` is adjacent to `a` and to a second
`y ∈ S`, then `M_w \ (B_a ∪ B_y)` is nonempty (because `|C_a| = 1`). -/
theorem s4w31_big_compl (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (S : Finset V) (hzS : z ∉ S) (hS5 : S.card = 5)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hr : Fintype.card V = 12)
    (hno3 : S4W19NoStar3 G)
    (a : V) (ha : a ∈ S)
    (hda : (G.neighborFinset a ∩ (Finset.univ \ (S ∪ {z}))).card = 5)
    (y : V) (hy : y ∈ S) (hya : y ≠ a)
    (w : V) (hw : w ∈ Finset.univ \ (S ∪ {z})) (hwa : G.Adj w a) (hwy : G.Adj w y) :
    1 ≤ (s4w30_M G z S w \ ((G.neighborFinset a ∩ (S ∪ {z}))
        ∪ (G.neighborFinset y ∩ (S ∪ {z})))).card := by
  classical
  have hww := s4w30_k5_W_compl G z S hzS hS5 f hf hno hr hno3 w hw a y ha hy hya.symm hwa hwy
  have hT6 : (S ∪ {z}).card = 6 := by
    rw [Finset.union_comm, Finset.singleton_union, Finset.card_insert_of_notMem hzS, hS5]
  have hW6 : (Finset.univ \ (S ∪ {z})).card = 6 := by
    have h2 : (Finset.univ \ (S ∪ {z})).card
        = (Finset.univ : Finset V).card - (S ∪ {z}).card := by
      rw [Finset.card_sdiff, Finset.inter_univ]
    rw [h2, Finset.card_univ, hr, hT6]
  have hsub : G.neighborFinset a ∩ (Finset.univ \ (S ∪ {z})) ⊆ Finset.univ \ (S ∪ {z}) :=
    Finset.inter_subset_right
  have hce := Finset.card_sdiff_add_card_inter (Finset.univ \ (S ∪ {z}))
    (G.neighborFinset a ∩ (Finset.univ \ (S ∪ {z})))
  rw [Finset.inter_eq_right.mpr hsub, hW6, hda] at hce
  have heq : s4w30_C G z S a
      = (Finset.univ \ (S ∪ {z})) \ (G.neighborFinset a ∩ (Finset.univ \ (S ∪ {z}))) := by
    ext q
    simp only [s4w30_C, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hCa : (s4w30_C G z S a).card = 1 := by
    rw [heq]
    omega
  have h1 : (s4w30_C G z S a ∩ s4w30_C G z S y).card ≤ 1 :=
    le_trans (Finset.card_le_card Finset.inter_subset_left) (le_of_eq hCa)
  omega

/-- **Star or triangle**: a pairwise-intersecting family of five sets of size `1`--`2`
either has a common element, or is contained in a triple. -/
theorem s4w31_star_or_tri (T : Finset V) (M : V → Finset V) (B : Finset V) (hB : B.card = 5)
    (hsub : ∀ w ∈ B, M w ⊆ T) (hne : ∀ w ∈ B, (M w).Nonempty)
    (hs2 : ∀ w ∈ B, (M w).card ≤ 2)
    (hint : ∀ w ∈ B, ∀ w' ∈ B, w ≠ w' → (M w ∩ M w').Nonempty) :
    (∃ p ∈ T, ∀ w ∈ B, p ∈ M w) ∨
    (∃ p ∈ T, ∃ q ∈ T, ∃ r ∈ T, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ ∀ w ∈ B, M w ⊆ {p, q, r}) := by
  classical
  have hpos : ∀ w ∈ B, 1 ≤ (M w).card := fun w hw => Finset.card_pos.mpr (hne w hw)
  by_cases h1 : ∃ w ∈ B, (M w).card = 1
  · obtain ⟨w, hw, hwc⟩ := h1
    obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hwc
    have htT : t ∈ T := hsub w hw (by rw [ht]; exact Finset.mem_singleton_self t)
    refine Or.inl ⟨t, htT, fun w' hw' => ?_⟩
    by_cases h : w' = w
    · rw [h, ht]; exact Finset.mem_singleton_self t
    · obtain ⟨x, hx⟩ := hint w' hw' w hw h
      have hx1 : x ∈ M w := (Finset.mem_inter.mp hx).2
      have hx2 : x ∈ M w' := (Finset.mem_inter.mp hx).1
      rw [ht, Finset.mem_singleton] at hx1
      rw [hx1] at hx2
      exact hx2
  · push_neg at h1
    have hcard2 : ∀ w ∈ B, (M w).card = 2 := by
      intro w hw
      have a1 := hpos w hw
      have a2 := hs2 w hw
      have a3 := h1 w hw
      omega
    obtain ⟨w0, hw0⟩ := Finset.card_pos.mp (by rw [hB]; norm_num)
    obtain ⟨p, q, hpq, hM0⟩ := Finset.card_eq_two.mp (hcard2 w0 hw0)
    have hpT : p ∈ T := hsub w0 hw0 (by rw [hM0]; simp)
    have hqT : q ∈ T := hsub w0 hw0 (by rw [hM0]; simp)
    by_cases hp : ∀ w ∈ B, p ∈ M w
    · exact Or.inl ⟨p, hpT, hp⟩
    · push_neg at hp
      obtain ⟨w1, hw1, hp1⟩ := hp
      have hw10 : w1 ≠ w0 := by
        rintro rfl
        exact hp1 (by rw [hM0]; exact Finset.mem_insert_self p {q})
      have hq1 : q ∈ M w1 := by
        obtain ⟨x, hx⟩ := hint w1 hw1 w0 hw0 hw10
        have hx0 : x ∈ M w0 := (Finset.mem_inter.mp hx).2
        have hx1 : x ∈ M w1 := (Finset.mem_inter.mp hx).1
        rw [hM0] at hx0
        rcases Finset.mem_insert.mp hx0 with hxp | hxq
        · exact absurd (hxp ▸ hx1) hp1
        · rwa [Finset.mem_singleton.mp hxq] at hx1
      obtain ⟨x1, y1, hx1y1, hM1'⟩ := Finset.card_eq_two.mp (hcard2 w1 hw1)
      obtain ⟨r, hrq, hM1⟩ : ∃ r, q ≠ r ∧ M w1 = {q, r} := by
        have hqm : q ∈ ({x1, y1} : Finset V) := hM1' ▸ hq1
        rcases Finset.mem_insert.mp hqm with hqx | hqy
        · exact ⟨y1, by rw [hqx]; exact hx1y1, by rw [hM1', hqx]⟩
        · have hqy' : q = y1 := Finset.mem_singleton.mp hqy
          exact ⟨x1, by rw [hqy']; exact Ne.symm hx1y1, by rw [hM1', hqy', Finset.pair_comm]⟩
      have hrT : r ∈ T := hsub w1 hw1 (by rw [hM1]; simp)
      have hrp : p ≠ r := by
        rintro h
        exact hp1 (by rw [hM1, h]; simp)
      by_cases hqall : ∀ w ∈ B, q ∈ M w
      · exact Or.inl ⟨q, hqT, hqall⟩
      · push_neg at hqall
        obtain ⟨w2, hw2, hq2⟩ := hqall
        have hw20 : w2 ≠ w0 := by
          rintro rfl
          exact hq2 (by rw [hM0]; simp)
        have hw21 : w2 ≠ w1 := by
          rintro rfl
          exact hq2 (by rw [hM1]; simp)
        have hp2 : p ∈ M w2 := by
          obtain ⟨x, hx⟩ := hint w2 hw2 w0 hw0 hw20
          have hx0 : x ∈ M w0 := (Finset.mem_inter.mp hx).2
          have hx2 : x ∈ M w2 := (Finset.mem_inter.mp hx).1
          rw [hM0] at hx0
          rcases Finset.mem_insert.mp hx0 with hxp | hxq
          · rwa [hxp] at hx2
          · exact absurd (Finset.mem_singleton.mp hxq ▸ hx2) hq2
        have hr2 : r ∈ M w2 := by
          obtain ⟨x, hx⟩ := hint w2 hw2 w1 hw1 hw21
          have hx1 : x ∈ M w1 := (Finset.mem_inter.mp hx).2
          have hx2 : x ∈ M w2 := (Finset.mem_inter.mp hx).1
          rw [hM1] at hx1
          rcases Finset.mem_insert.mp hx1 with hxq | hxr
          · exact absurd (hxq ▸ hx2) hq2
          · rwa [Finset.mem_singleton.mp hxr] at hx2
        have hcardpr : ({p, r} : Finset V).card = 2 := Finset.card_pair hrp
        have hM2 : M w2 = {p, r} := by
          have hsub2 : ({p, r} : Finset V) ⊆ M w2 := by
            intro z hz
            rcases Finset.mem_insert.mp hz with h | h
            · rwa [h]
            · rwa [Finset.mem_singleton.mp h]
          exact (Finset.eq_of_subset_of_card_le hsub2
            (by have := hcard2 w2 hw2; omega)).symm
        refine Or.inr ⟨p, hpT, q, hqT, r, hrT, hpq, hrp, hrq, fun w hw => ?_⟩
        have hA : (M w ∩ M w0).Nonempty := by
          by_cases h : w = w0
          · rw [h]; exact ⟨p, Finset.mem_inter.mpr
              ⟨by rw [hM0]; simp, by rw [hM0]; simp⟩⟩
          · exact hint w hw w0 hw0 h
        have hB' : (M w ∩ M w1).Nonempty := by
          by_cases h : w = w1
          · rw [h]; exact ⟨q, Finset.mem_inter.mpr ⟨hq1, hq1⟩⟩
          · exact hint w hw w1 hw1 h
        have hC : (M w ∩ M w2).Nonempty := by
          by_cases h : w = w2
          · rw [h]; exact ⟨p, Finset.mem_inter.mpr ⟨hp2, hp2⟩⟩
          · exact hint w hw w2 hw2 h
        intro z hz
        by_cases hqmem : q ∈ M w
        · -- the other element of `M w` lies in `{p, r}`
          have herase : ((M w).erase q).card = 1 := by
            rw [Finset.card_erase_of_mem hqmem, hcard2 w hw]
          obtain ⟨u, hu⟩ := Finset.card_eq_one.mp herase
          have hu_mem : u ∈ M w := by
            have h1' : u ∈ (M w).erase q := by rw [hu]; exact Finset.mem_singleton_self u
            exact (Finset.mem_erase.mp h1').2
          have hu_pr : u ∈ ({p, r} : Finset V) := by
            obtain ⟨v, hv⟩ := hC
            have hv1 : v ∈ M w := (Finset.mem_inter.mp hv).1
            have hv2 : v ∈ M w2 := (Finset.mem_inter.mp hv).2
            rw [hM2] at hv2
            have hvq : v ≠ q := by
              rcases Finset.mem_insert.mp hv2 with hvp | hvr
              · rw [hvp]; exact hpq
              · rw [Finset.mem_singleton.mp hvr]; exact Ne.symm hrq
            have hve : v ∈ (M w).erase q := Finset.mem_erase.mpr ⟨hvq, hv1⟩
            rw [hu, Finset.mem_singleton] at hve
            rw [← hve]; exact hv2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu_pr ⊢
          by_cases hzq : z = q
          · exact Or.inr (Or.inl hzq)
          · have hze : z ∈ (M w).erase q := Finset.mem_erase.mpr ⟨hzq, hz⟩
            rw [hu, Finset.mem_singleton] at hze
            rw [hze]
            rcases hu_pr with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
        · -- `q ∉ M w`: then `p, r ∈ M w`, so `M w = {p, r}`
          have hpw : p ∈ M w := by
            obtain ⟨v, hv⟩ := hA
            have hv1 : v ∈ M w := (Finset.mem_inter.mp hv).1
            have hv2 : v ∈ M w0 := (Finset.mem_inter.mp hv).2
            rw [hM0] at hv2
            rcases Finset.mem_insert.mp hv2 with hvp | hvq
            · rwa [hvp] at hv1
            · exact absurd (Finset.mem_singleton.mp hvq ▸ hv1) hqmem
          have hrw : r ∈ M w := by
            obtain ⟨v, hv⟩ := hB'
            have hv1 : v ∈ M w := (Finset.mem_inter.mp hv).1
            have hv2 : v ∈ M w1 := (Finset.mem_inter.mp hv).2
            rw [hM1] at hv2
            rcases Finset.mem_insert.mp hv2 with hvq | hvr
            · exact absurd (hvq ▸ hv1) hqmem
            · rwa [Finset.mem_singleton.mp hvr] at hv1
          have hMw : M w = {p, r} := by
            have hsub2 : ({p, r} : Finset V) ⊆ M w := by
              intro y hy
              rcases Finset.mem_insert.mp hy with h | h
              · rwa [h]
              · rwa [Finset.mem_singleton.mp h]
            exact (Finset.eq_of_subset_of_card_le hsub2
              (by have := hcard2 w hw; omega)).symm
          rw [hMw] at hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          rcases hz with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)

#print axioms WOWII190.s4w31_big_compl
#print axioms WOWII190.s4w31_star_or_tri

end WOWII190
