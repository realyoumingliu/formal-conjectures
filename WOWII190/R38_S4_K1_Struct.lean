import WOWII190.DelZ_S4_11to16_NonTough

/-!
# `R38_S4_K1_Struct.lean` — structural facts for the `k = 1` cut (`s = 4`)

`delZ_s4_k1_setup` provides `u`, `C0`, `C1` with `V = {z, u} ⊔ C0 ⊔ C1`, no `C0`-`C1` edges,
internal minimum degree `≥ 2`, and `C0.card + C1.card + 2 = |V|`.

For the `k = 1` engine we need the degree structure of the two fibres:

* every vertex of `N(z)` is `u` or lies in `C0 ∪ C1`, and `|N(z) ∩ (C0 ∪ C1)| ≤ 3`;
* for `v ∈ C_i`: `int(v) + ext(v) = deg v` where `int(v) = |N(v) ∩ C_i|`,
  `ext(v) = |N(v) ∩ {u, z}|`; hence
  - `v ≁ z ⇒ int(v) ≥ 3`;
  - `v ≁ u ∧ v ≁ z ⇒ int(v) ≥ 4`;
* a fibre of size `3` is a `K₃` whose three vertices are adjacent to both `u` and `z`;
  such a fibre exhausts `N(z) ∩ (C0 ∪ C1)`, so the other fibre has no `z`-neighbour.

These are the "buried vertex" facts: a vertex of `C_i` not adjacent to `u` or `z` has at
least `4` internal neighbours.

0 sorry, no custom axioms, no `native_decide`.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **`k = 1` structural package.**  All derived degree facts in one conjunction. -/
theorem delZ_s4_k1_struct (G : SimpleGraph V) [DecidableRel G.Adj]
    (z u : V) (huz : u ≠ z)
    (C0 C1 : Finset V)
    (hz0 : z ∉ C0) (hz1 : z ∉ C1) (hu0 : u ∉ C0) (hu1 : u ∉ C1)
    (hdisj : Disjoint C0 C1)
    (hpart : ∀ v : V, v ≠ z → v ≠ u → v ∈ C0 ∨ v ∈ C1)
    (hno01 : ∀ a ∈ C0, ∀ b ∈ C1, ¬ G.Adj a b)
    (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4)
    (hC0_min : ∀ v ∈ C0, 2 ≤ (G.neighborFinset v ∩ C0).card)
    (hC1_min : ∀ v ∈ C1, 2 ≤ (G.neighborFinset v ∩ C1).card) :
    (G.neighborFinset z ⊆ insert u (C0 ∪ C1)) ∧
    (G.neighborFinset z ∩ (C0 ∪ C1)).card ≤ 3 ∧
    (∀ v ∈ C0,
      (G.neighborFinset v ∩ C0).card + (G.neighborFinset v ∩ ({u, z} : Finset V)).card
        = G.degree v) ∧
    (∀ v ∈ C1,
      (G.neighborFinset v ∩ C1).card + (G.neighborFinset v ∩ ({u, z} : Finset V)).card
        = G.degree v) ∧
    (∀ v ∈ C0, ¬ G.Adj v z → 3 ≤ (G.neighborFinset v ∩ C0).card) ∧
    (∀ v ∈ C1, ¬ G.Adj v z → 3 ≤ (G.neighborFinset v ∩ C1).card) ∧
    (∀ v ∈ C0, ¬ G.Adj v u → ¬ G.Adj v z → 4 ≤ (G.neighborFinset v ∩ C0).card) ∧
    (∀ v ∈ C1, ¬ G.Adj v u → ¬ G.Adj v z → 4 ≤ (G.neighborFinset v ∩ C1).card) ∧
    (C0.card = 3 → ∀ v ∈ C0, G.Adj v u ∧ G.Adj v z) ∧
    (C1.card = 3 → ∀ v ∈ C1, G.Adj v u ∧ G.Adj v z) ∧
    (C0.card = 3 → ∀ v ∈ C1, ¬ G.Adj v z) ∧
    (C1.card = 3 → ∀ v ∈ C0, ¬ G.Adj v z) := by
  classical
  have hNz_sub : G.neighborFinset z ⊆ insert u (C0 ∪ C1) := by
    intro v hv
    have hvz : v ≠ z := ((G.mem_neighborFinset z v).mp hv).ne.symm
    by_cases hvu : v = u
    · exact Finset.mem_insert.mpr (Or.inl hvu)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (hpart v hvz hvu)))
  have hNz_le3 : (G.neighborFinset z ∩ (C0 ∪ C1)).card ≤ 3 := by
    have hsub : G.neighborFinset z ∩ (C0 ∪ C1) ⊆ G.neighborFinset z :=
      Finset.inter_subset_left
    have h1 := Finset.card_le_card hsub
    rw [G.card_neighborFinset_eq_degree] at h1
    omega
  have hpart_sub : ∀ (v : V), v ∈ C0 → ∀ w : V, w ∈ G.neighborFinset v →
      w ∈ C0 ∨ w = u ∨ w = z := by
    intro v hv w hw
    have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hw
    by_cases hwz : w = z
    · exact Or.inr (Or.inr hwz)
    · by_cases hwu : w = u
      · exact Or.inr (Or.inl hwu)
      · rcases hpart w hwz hwu with hw0 | hw1
        · exact Or.inl hw0
        · exact absurd hvw (hno01 v hv w hw1)
  have hpart_sub1 : ∀ (v : V), v ∈ C1 → ∀ w : V, w ∈ G.neighborFinset v →
      w ∈ C1 ∨ w = u ∨ w = z := by
    intro v hv w hw
    have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hw
    by_cases hwz : w = z
    · exact Or.inr (Or.inr hwz)
    · by_cases hwu : w = u
      · exact Or.inr (Or.inl hwu)
      · rcases hpart w hwz hwu with hw0 | hw1
        · exact absurd hvw.symm (hno01 w hw0 v hv)
        · exact Or.inl hw1
  have hsplit0 : ∀ v ∈ C0,
      (G.neighborFinset v ∩ C0).card + (G.neighborFinset v ∩ ({u, z} : Finset V)).card
        = G.degree v := by
    intro v hv
    have hsub : G.neighborFinset v ⊆ C0 ∪ ({u, z} : Finset V) := by
      intro w hw
      rcases hpart_sub v hv w hw with h | h | h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (by simp [h])
      · exact Finset.mem_union_right _ (by simp [h])
    have hunion : G.neighborFinset v
        = (G.neighborFinset v ∩ C0) ∪ (G.neighborFinset v ∩ ({u, z} : Finset V)) := by
      ext w; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · intro hw
        rcases Finset.mem_union.mp (hsub hw) with h | h
        · exact Or.inl ⟨hw, h⟩
        · exact Or.inr ⟨hw, h⟩
      · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
    have hdisj' : Disjoint (G.neighborFinset v ∩ C0)
        (G.neighborFinset v ∩ ({u, z} : Finset V)) := by
      rw [Finset.disjoint_left]
      intro w hw0 hw1
      have hwC : w ∈ C0 := (Finset.mem_inter.mp hw0).2
      have hwU : w ∈ ({u, z} : Finset V) := (Finset.mem_inter.mp hw1).2
      rcases Finset.mem_insert.mp hwU with rfl | hwz
      · exact hu0 hwC
      · exact hz0 (Finset.mem_singleton.mp hwz ▸ hwC)
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj', G.card_neighborFinset_eq_degree] at hc
    exact hc.symm
  have hsplit1 : ∀ v ∈ C1,
      (G.neighborFinset v ∩ C1).card + (G.neighborFinset v ∩ ({u, z} : Finset V)).card
        = G.degree v := by
    intro v hv
    have hsub : G.neighborFinset v ⊆ C1 ∪ ({u, z} : Finset V) := by
      intro w hw
      rcases hpart_sub1 v hv w hw with h | h | h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (by simp [h])
      · exact Finset.mem_union_right _ (by simp [h])
    have hunion : G.neighborFinset v
        = (G.neighborFinset v ∩ C1) ∪ (G.neighborFinset v ∩ ({u, z} : Finset V)) := by
      ext w; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · intro hw
        rcases Finset.mem_union.mp (hsub hw) with h | h
        · exact Or.inl ⟨hw, h⟩
        · exact Or.inr ⟨hw, h⟩
      · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
    have hdisj' : Disjoint (G.neighborFinset v ∩ C1)
        (G.neighborFinset v ∩ ({u, z} : Finset V)) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      have hwC : w ∈ C1 := (Finset.mem_inter.mp hw1).2
      have hwU : w ∈ ({u, z} : Finset V) := (Finset.mem_inter.mp hw2).2
      rcases Finset.mem_insert.mp hwU with rfl | hwz
      · exact hu1 hwC
      · exact hz1 (Finset.mem_singleton.mp hwz ▸ hwC)
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj', G.card_neighborFinset_eq_degree] at hc
    exact hc.symm
  have hno_z_le1 : ∀ v : V, ¬ G.Adj v z →
      (G.neighborFinset v ∩ ({u, z} : Finset V)).card ≤ 1 := by
    intro v hvz
    have hsub : G.neighborFinset v ∩ ({u, z} : Finset V) ⊆ {u} := by
      intro w hw
      have hwU : w ∈ ({u, z} : Finset V) := (Finset.mem_inter.mp hw).2
      have hwN : w ∈ G.neighborFinset v := (Finset.mem_inter.mp hw).1
      rcases Finset.mem_insert.mp hwU with hwu | hwz'
      · exact Finset.mem_singleton.mpr hwu
      · exact absurd ((G.mem_neighborFinset v w).mp hwN)
          ((Finset.mem_singleton.mp hwz') ▸ hvz)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hc
    exact hc
  have hext0 : ∀ v ∈ C0, ¬ G.Adj v u → ¬ G.Adj v z →
      (G.neighborFinset v ∩ ({u, z} : Finset V)).card = 0 := by
    intro v _ hvu hvz
    have hsub : G.neighborFinset v ∩ ({u, z} : Finset V) ⊆ (∅ : Finset V) := by
      intro w hw
      have hwU : w ∈ ({u, z} : Finset V) := (Finset.mem_inter.mp hw).2
      have hwN : w ∈ G.neighborFinset v := (Finset.mem_inter.mp hw).1
      rcases Finset.mem_insert.mp hwU with hwu | hwz'
      · exact absurd ((G.mem_neighborFinset v w).mp hwN) (hwu ▸ hvu)
      · exact absurd ((G.mem_neighborFinset v w).mp hwN)
          ((Finset.mem_singleton.mp hwz') ▸ hvz)
    exact Finset.card_eq_zero.mpr (Finset.subset_empty.mp hsub)
  have hext1 : ∀ v ∈ C1, ¬ G.Adj v u → ¬ G.Adj v z →
      (G.neighborFinset v ∩ ({u, z} : Finset V)).card = 0 := by
    intro v _ hvu hvz
    have hsub : G.neighborFinset v ∩ ({u, z} : Finset V) ⊆ (∅ : Finset V) := by
      intro w hw
      have hwU : w ∈ ({u, z} : Finset V) := (Finset.mem_inter.mp hw).2
      have hwN : w ∈ G.neighborFinset v := (Finset.mem_inter.mp hw).1
      rcases Finset.mem_insert.mp hwU with hwu | hwz'
      · exact absurd ((G.mem_neighborFinset v w).mp hwN) (hwu ▸ hvu)
      · exact absurd ((G.mem_neighborFinset v w).mp hwN)
          ((Finset.mem_singleton.mp hwz') ▸ hvz)
    exact Finset.card_eq_zero.mpr (Finset.subset_empty.mp hsub)
  have hdeg3 : ∀ v ∈ C0, ¬ G.Adj v z → 3 ≤ (G.neighborFinset v ∩ C0).card := by
    intro v hv hvz
    have hd := hrest v (fun h => hz0 (h ▸ hv))
    have hsplit := hsplit0 v hv
    have h1 := hno_z_le1 v hvz
    omega
  have hdeg3' : ∀ v ∈ C1, ¬ G.Adj v z → 3 ≤ (G.neighborFinset v ∩ C1).card := by
    intro v hv hvz
    have hd := hrest v (fun h => hz1 (h ▸ hv))
    have hsplit := hsplit1 v hv
    have h1 := hno_z_le1 v hvz
    omega
  have hdeg4 : ∀ v ∈ C0, ¬ G.Adj v u → ¬ G.Adj v z →
      4 ≤ (G.neighborFinset v ∩ C0).card := by
    intro v hv hvu hvz
    have hd := hrest v (fun h => hz0 (h ▸ hv))
    have hsplit := hsplit0 v hv
    have h1 := hext0 v hv hvu hvz
    omega
  have hdeg4' : ∀ v ∈ C1, ¬ G.Adj v u → ¬ G.Adj v z →
      4 ≤ (G.neighborFinset v ∩ C1).card := by
    intro v hv hvu hvz
    have hd := hrest v (fun h => hz1 (h ▸ hv))
    have hsplit := hsplit1 v hv
    have h1 := hext1 v hv hvu hvz
    omega
  have hK3_0 : C0.card = 3 → ∀ v ∈ C0, G.Adj v u ∧ G.Adj v z := by
    intro hc3 v hv
    have hint_le : (G.neighborFinset v ∩ C0).card ≤ 2 := by
      have hsub : G.neighborFinset v ∩ C0 ⊆ C0.erase v := by
        intro w hw
        have hwN : w ∈ G.neighborFinset v := (Finset.mem_inter.mp hw).1
        have hwC : w ∈ C0 := (Finset.mem_inter.mp hw).2
        exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v w).mp hwN).ne.symm, hwC⟩
      have h := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hv, hc3] at h
      omega
    have hint_ge : 2 ≤ (G.neighborFinset v ∩ C0).card := hC0_min v hv
    have hint_eq : (G.neighborFinset v ∩ C0).card = 2 := by omega
    have hd := hrest v (fun h => hz0 (h ▸ hv))
    have hsplit := hsplit0 v hv
    have hsub : G.neighborFinset v ∩ ({u, z} : Finset V) ⊆ ({u, z} : Finset V) :=
      Finset.inter_subset_right
    have hcard2 : ({u, z} : Finset V).card = 2 := by
      rw [Finset.card_pair huz]
    have hext_le : (G.neighborFinset v ∩ ({u, z} : Finset V)).card ≤ 2 := by
      have h := Finset.card_le_card hsub
      rw [hcard2] at h
      exact h
    have hext_eq : (G.neighborFinset v ∩ ({u, z} : Finset V)).card = 2 := by omega
    have heq : G.neighborFinset v ∩ ({u, z} : Finset V) = ({u, z} : Finset V) :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have hu_mem : u ∈ G.neighborFinset v ∩ ({u, z} : Finset V) := by
      rw [heq]; simp
    have hz_mem : z ∈ G.neighborFinset v ∩ ({u, z} : Finset V) := by
      rw [heq]; simp
    exact ⟨(G.mem_neighborFinset v u).mp (Finset.mem_inter.mp hu_mem).1,
      (G.mem_neighborFinset v z).mp (Finset.mem_inter.mp hz_mem).1⟩
  have hK3_1 : C1.card = 3 → ∀ v ∈ C1, G.Adj v u ∧ G.Adj v z := by
    intro hc3 v hv
    have hint_le : (G.neighborFinset v ∩ C1).card ≤ 2 := by
      have hsub : G.neighborFinset v ∩ C1 ⊆ C1.erase v := by
        intro w hw
        have hwN : w ∈ G.neighborFinset v := (Finset.mem_inter.mp hw).1
        have hwC : w ∈ C1 := (Finset.mem_inter.mp hw).2
        exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v w).mp hwN).ne.symm, hwC⟩
      have h := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hv, hc3] at h
      omega
    have hint_ge : 2 ≤ (G.neighborFinset v ∩ C1).card := hC1_min v hv
    have hint_eq : (G.neighborFinset v ∩ C1).card = 2 := by omega
    have hd := hrest v (fun h => hz1 (h ▸ hv))
    have hsplit := hsplit1 v hv
    have hsub : G.neighborFinset v ∩ ({u, z} : Finset V) ⊆ ({u, z} : Finset V) :=
      Finset.inter_subset_right
    have hcard2 : ({u, z} : Finset V).card = 2 := by
      rw [Finset.card_pair huz]
    have hext_le : (G.neighborFinset v ∩ ({u, z} : Finset V)).card ≤ 2 := by
      have h := Finset.card_le_card hsub
      rw [hcard2] at h
      exact h
    have hext_eq : (G.neighborFinset v ∩ ({u, z} : Finset V)).card = 2 := by omega
    have heq : G.neighborFinset v ∩ ({u, z} : Finset V) = ({u, z} : Finset V) :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have hu_mem : u ∈ G.neighborFinset v ∩ ({u, z} : Finset V) := by
      rw [heq]; simp
    have hz_mem : z ∈ G.neighborFinset v ∩ ({u, z} : Finset V) := by
      rw [heq]; simp
    exact ⟨(G.mem_neighborFinset v u).mp (Finset.mem_inter.mp hu_mem).1,
      (G.mem_neighborFinset v z).mp (Finset.mem_inter.mp hz_mem).1⟩
  have hZ_exhaust0 : C0.card = 3 → ∀ v ∈ C1, ¬ G.Adj v z := by
    intro hc3 v hv hadj
    have hC0z : C0 ⊆ G.neighborFinset z ∩ (C0 ∪ C1) := by
      intro a ha
      have haz : G.Adj a z := (hK3_0 hc3 a ha).2
      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z a).mpr haz.symm,
        Finset.mem_union_left _ ha⟩
    have hC0z_card : C0.card ≤ (G.neighborFinset z ∩ (C0 ∪ C1)).card :=
      Finset.card_le_card hC0z
    have hvmem : v ∈ G.neighborFinset z ∩ (C0 ∪ C1) :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z v).mpr hadj.symm,
        Finset.mem_union_right _ hv⟩
    have hvnotC0 : v ∉ C0 := fun h => Finset.disjoint_left.mp hdisj h hv
    have hsub : insert v C0 ⊆ G.neighborFinset z ∩ (C0 ∪ C1) := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hwC
      · exact hvmem
      · exact hC0z hwC
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hvnotC0, hc3] at hle
    omega
  have hZ_exhaust1 : C1.card = 3 → ∀ v ∈ C0, ¬ G.Adj v z := by
    intro hc3 v hv hadj
    have hC1z : C1 ⊆ G.neighborFinset z ∩ (C0 ∪ C1) := by
      intro a ha
      have haz : G.Adj a z := (hK3_1 hc3 a ha).2
      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z a).mpr haz.symm,
        Finset.mem_union_right _ ha⟩
    have hC1z_card : C1.card ≤ (G.neighborFinset z ∩ (C0 ∪ C1)).card :=
      Finset.card_le_card hC1z
    have hvmem : v ∈ G.neighborFinset z ∩ (C0 ∪ C1) :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z v).mpr hadj.symm,
        Finset.mem_union_left _ hv⟩
    have hvnotC1 : v ∉ C1 := fun h => Finset.disjoint_left.mp hdisj hv h
    have hsub : insert v C1 ⊆ G.neighborFinset z ∩ (C0 ∪ C1) := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hwC
      · exact hvmem
      · exact hC1z hwC
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hvnotC1, hc3] at hle
    omega
  exact ⟨hNz_sub, hNz_le3, hsplit0, hsplit1, hdeg3, hdeg3', hdeg4, hdeg4',
    hK3_0, hK3_1, hZ_exhaust0, hZ_exhaust1⟩

#print axioms WOWII190.delZ_s4_k1_struct

end WOWII190
