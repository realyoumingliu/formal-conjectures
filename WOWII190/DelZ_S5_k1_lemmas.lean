import WOWII190.DelZ_S5_14to17_NonTough

set_option maxHeartbeats 1000000

/-!
# S5 k1 fresh CDS lemmas (replacing the broken 2950-line slice)

Narrow, `IsOneTough`-free fibre lemmas for `delZ_k1_s5_14to17`.
-/
namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Lemma 1: a fibre of size ≤ 5 with internal δ≥3 has every vertex adjacent to `u` or `z`. -/
lemma fibre_dominated_small_s5 (G : SimpleGraph V) [DecidableRel G.Adj] (z u : V) (C : Finset V)
    (hneigh : ∀ v ∈ C, G.neighborFinset v ⊆ insert z (insert u (G.neighborFinset v ∩ C)))
    (hC5 : C.card ≤ 5)
    (hrest : ∀ v ∈ C, 5 ≤ G.degree v) :
    ∀ v ∈ C, G.Adj v u ∨ G.Adj v z := by
  intro v hv
  by_contra hne
  push Not at hne
  have hzN : z ∉ G.neighborFinset v := fun hz => hne.2 ((G.mem_neighborFinset v z).mp hz)
  have huN : u ∉ G.neighborFinset v := fun hu => hne.1 ((G.mem_neighborFinset v u).mp hu)
  have hsub_N : G.neighborFinset v ⊆ G.neighborFinset v ∩ C := fun x hx => by
    have hx' := (hneigh v hv) hx
    have hxC : x ∈ C := by
      have hx'' : x ∈ insert u (G.neighborFinset v ∩ C) := by
        rw [mem_insert] at hx'
        exact hx'.resolve_left (fun hxz => hzN (hxz ▸ hx))
      rw [mem_insert] at hx''
      exact (mem_inter.mp (hx''.resolve_left (fun hxu => huN (hxu ▸ hx)))).2
    exact mem_inter.mpr ⟨hx, hxC⟩
  have h1 := card_le_card hsub_N
  have h2 : (G.neighborFinset v ∩ C).card ≤ 4 := by
    have hsub' : G.neighborFinset v ∩ C ⊆ C.erase v := fun x hx =>
      mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset v x).mp (mem_inter.mp hx).1)).symm, (mem_inter.mp hx).2⟩
    have hc := (card_le_card hsub').trans (by rw [card_erase_of_mem hv])
    omega
  have hdeg := hrest v hv
  rw [← G.card_neighborFinset_eq_degree] at hdeg
  omega

/-- Shared core: if every internal degree is ≤ 4 then every fibre vertex is ~u or ~z. -/
lemma fibre_dominated_of_intdeg_le4_s5 (G : SimpleGraph V) [DecidableRel G.Adj] (z u : V) (C : Finset V)
    (hneigh : ∀ v ∈ C, G.neighborFinset v ⊆ insert z (insert u (G.neighborFinset v ∩ C)))
    (hle4 : ∀ v ∈ C, (G.neighborFinset v ∩ C).card ≤ 4)
    (hrest : ∀ v ∈ C, 5 ≤ G.degree v) :
    ∀ v ∈ C, G.Adj v u ∨ G.Adj v z := by
  intro v hv
  by_contra hne
  push Not at hne
  have hzN : z ∉ G.neighborFinset v := fun hz => hne.2 ((G.mem_neighborFinset v z).mp hz)
  have huN : u ∉ G.neighborFinset v := fun hu => hne.1 ((G.mem_neighborFinset v u).mp hu)
  have hsub_N : G.neighborFinset v ⊆ G.neighborFinset v ∩ C := fun x hx => by
    have hx' := (hneigh v hv) hx
    have hxC : x ∈ C := by
      have hx'' : x ∈ insert u (G.neighborFinset v ∩ C) := by
        rw [mem_insert] at hx'
        exact hx'.resolve_left (fun hxz => hzN (hxz ▸ hx))
      rw [mem_insert] at hx''
      exact (mem_inter.mp (hx''.resolve_left (fun hxu => huN (hxu ▸ hx)))).2
    exact mem_inter.mpr ⟨hx, hxC⟩
  have h1 := card_le_card hsub_N
  have hle4v := hle4 v hv
  have hdeg := hrest v hv
  rw [← G.card_neighborFinset_eq_degree] at hdeg
  omega

/-- Lemma 2: a fibre of size 6 either has a universal vertex or is dominated by `{u,z}`. -/
lemma fibre_dominated_6_s5 (G : SimpleGraph V) [DecidableRel G.Adj] (z u : V) (C : Finset V)
    (hneigh : ∀ v ∈ C, G.neighborFinset v ⊆ insert z (insert u (G.neighborFinset v ∩ C)))
    (hC6 : C.card = 6) (hmin : ∀ v ∈ C, 3 ≤ (G.neighborFinset v ∩ C).card)
    (hrest : ∀ v ∈ C, 5 ≤ G.degree v) :
    (∃ w ∈ C, ∀ v ∈ C, v ≠ w → G.Adj w v) ∨ (∀ v ∈ C, G.Adj v u ∨ G.Adj v z) := by
  by_cases hhub : ∃ w ∈ C, 5 ≤ (G.neighborFinset w ∩ C).card
  · left
    rcases hhub with ⟨w, hwC, hw5⟩
    refine ⟨w, hwC, fun v hvC hvw => ?_⟩
    have hsub : G.neighborFinset w ∩ C ⊆ C.erase w := fun x hx =>
      mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset w x).mp (mem_inter.mp hx).1)).symm, (mem_inter.mp hx).2⟩
    have hcard_le' : (C.erase w).card ≤ (G.neighborFinset w ∩ C).card := by
      have hc : (C.erase w).card = 5 := by rw [card_erase_of_mem hwC, hC6]
      rw [hc]; exact hw5
    have hEq := eq_of_subset_of_card_le hsub hcard_le'
    have hvin : v ∈ G.neighborFinset w ∩ C := hEq.symm ▸ (mem_erase.mpr ⟨hvw, hvC⟩)
    exact (G.mem_neighborFinset w v).mp (mem_inter.mp hvin).1
  · right
    have hle4 : ∀ v ∈ C, (G.neighborFinset v ∩ C).card ≤ 4 := fun v hv => by
      by_contra h
      have h5 : 5 ≤ (G.neighborFinset v ∩ C).card := by omega
      exact hhub ⟨v, hv, h5⟩
    exact fibre_dominated_of_intdeg_le4_s5 G z u C hneigh hle4 hrest

/-- Lemma 3: a fibre of size ≥ 6 has a dominating set of size ≤ m−5 for its int-deg-≥5 vertices. -/
lemma fibre_dominated_ge6_s5 (G : SimpleGraph V) [DecidableRel G.Adj] (z u : V) (C : Finset V)
    (hneigh : ∀ v ∈ C, G.neighborFinset v ⊆ insert z (insert u (G.neighborFinset v ∩ C)))
    (hC6 : 6 ≤ C.card) (hmin : ∀ v ∈ C, 3 ≤ (G.neighborFinset v ∩ C).card)
    (hrest : ∀ v ∈ C, 5 ≤ G.degree v) :
    ∃ D : Finset V, D ⊆ C ∧ D.card ≤ C.card - 5 ∧
      ∀ v ∈ C, 5 ≤ (G.neighborFinset v ∩ C).card → v ∈ D ∨ ∃ d ∈ D, G.Adj d v := by
  by_cases hhub : ∃ w ∈ C, 5 ≤ (G.neighborFinset w ∩ C).card
  · rcases hhub with ⟨w, hwC, hw5⟩
    refine ⟨insert w (C.filter (fun v => v ≠ w ∧ v ∉ G.neighborFinset w ∧ 5 ≤ (G.neighborFinset v ∩ C).card)), ?_, ?_, ?_⟩
    · intro x hx
      by_cases hxw : x = w
      · subst hxw; exact hwC
      · have hx' : x ∈ C.filter (fun v => v ≠ w ∧ v ∉ G.neighborFinset w ∧ 5 ≤ (G.neighborFinset v ∩ C).card) := by
          rw [mem_insert] at hx
          exact hx.resolve_left hxw
        exact (mem_filter.mp hx').1
    · have hcard_filter : (C.filter (fun v => v ≠ w ∧ v ∉ G.neighborFinset w ∧ 5 ≤ (G.neighborFinset v ∩ C).card)).card ≤ C.card - 6 := by
        have hsub : (C.filter (fun v => v ≠ w ∧ v ∉ G.neighborFinset w ∧ 5 ≤ (G.neighborFinset v ∩ C).card)) ⊆ C.erase w \ (G.neighborFinset w ∩ C) := fun x hx =>
          mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_filter.mp hx).2.1, (mem_filter.mp hx).1⟩, fun hxN => (mem_filter.mp hx).2.2.1 (mem_inter.mp hxN).1⟩
        have hsub' : G.neighborFinset w ∩ C ⊆ C.erase w := fun x hx =>
          mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset w x).mp (mem_inter.mp hx).1)).symm, (mem_inter.mp hx).2⟩
        have h1 := (card_le_card hsub).trans (by rw [card_sdiff, inter_eq_left.mpr hsub', card_erase_of_mem hwC])
        omega
      have h1 := card_insert_le w (C.filter (fun v => v ≠ w ∧ v ∉ G.neighborFinset w ∧ 5 ≤ (G.neighborFinset v ∩ C).card))
      omega
    · intro v hvC hv5
      by_cases hvw : v = w
      · left; exact hvw.symm ▸ (mem_insert_self w (C.filter (fun v => v ≠ w ∧ v ∉ G.neighborFinset w ∧ 5 ≤ (G.neighborFinset v ∩ C).card)))
      · by_cases hvN : v ∈ G.neighborFinset w
        · right; exact ⟨w, mem_insert_self w _, (G.mem_neighborFinset w v).mp hvN⟩
        · left
          have hvf : v ∈ C.filter (fun v => v ≠ w ∧ v ∉ G.neighborFinset w ∧ 5 ≤ (G.neighborFinset v ∩ C).card) :=
            mem_filter.mpr ⟨hvC, ⟨hvw, hvN, hv5⟩⟩
          exact mem_insert_of_mem hvf
  · refine ⟨∅, by simp, by simp, fun v hvC hv5 => by exfalso; exact hhub ⟨v, hvC, hv5⟩⟩

end WOWII190
