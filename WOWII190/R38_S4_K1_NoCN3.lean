
import WOWII190.R38_S4_K1_NoCN2

/-!
# `R38_S4_K1_NoCN3.lean` — session 3 on the 12-cell residual
-/

noncomputable section

set_option maxHeartbeats 200000

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## The 6-vertex anchored-pair lemma (P6) -/

/-- A Hamiltonian path of the fibre `C` (6 vertices) from `a` to `b`. -/
def nc3_hpath (G : SimpleGraph V) (C : Finset V) (a b : V) : Prop :=
  ∃ P : PathVec G 5, P.f 0 = a ∧ P.f (Fin.last 5) = b ∧ ∀ i, P.f i ∈ C

lemma nc3_hpath_symm (G : SimpleGraph V) (C : Finset V) (a b : V)
    (h : nc3_hpath G C a b) : nc3_hpath G C b a := by
  obtain ⟨P, h0, hl, hm⟩ := h
  refine ⟨P.reverse, ?_, ?_, fun i => hm i.rev⟩
  · rw [PathVec.reverse_zero]; exact hl
  · rw [PathVec.reverse_last]; exact h0

/-- Build a Hamiltonian path of `C` from an explicit injective vertex sequence. -/
lemma nc3_hpath_of_seq (G : SimpleGraph V) (C : Finset V)
    (q : Fin 6 → V) (hinj : Function.Injective q) (hmem : ∀ i, q i ∈ C)
    (hadj : ∀ i : Fin 5, G.Adj (q i.castSucc) (q i.succ)) :
    nc3_hpath G C (q 0) (q 5) := by
  refine ⟨⟨q, hinj, hadj⟩, rfl, ?_, hmem⟩
  exact congrArg q (Fin.ext rfl)

/-- Cycle adjacency of a `CycleVec` (in `G`). -/
lemma nc3_cadj (G : SimpleGraph V) (C : Finset V)
    (D : CycleVec (G.induce (C : Set V)) 6) (a b : Fin 6)
    (h : (a.1 + 1) % 6 = b.1) : G.Adj (D.f a).1 (D.f b).1 := by
  have hadj := D.adj a
  have hidx : (⟨(a.1 + 1) % 6, Nat.mod_lt _ (by norm_num)⟩ : Fin 6) = b := Fin.ext h
  rw [hidx] at hadj
  exact SimpleGraph.induce_adj.mp hadj

/-- Build a Hamiltonian path of the fibre from a permutation of the cycle indices. -/
lemma nc3_hpath_of_p (G : SimpleGraph V) (C : Finset V)
    (D : CycleVec (G.induce (C : Set V)) 6)
    (p : Fin 6 → Fin 6) (hp : Function.Injective p)
    (hadj : ∀ i : Fin 5,
      G.Adj (D.f (p i.castSucc)).1 (D.f (p i.succ)).1) :
    nc3_hpath G C (D.f (p 0)).1 (D.f (p 5)).1 := by
  refine nc3_hpath_of_seq G C (fun i => (D.f (p i)).1)
    (fun a b h => hp (D.inj (Subtype.ext h))) (fun i => (D.f (p i)).2) hadj

/-- Cycle edges are always good (delete an edge of the Hamiltonian cycle). -/
lemma nc3_good_cycle (G : SimpleGraph V) (C : Finset V)
    (D : CycleVec (G.induce (C : Set V)) 6) :
    nc3_hpath G C (D.f 0).1 (D.f 1).1 := by
  refine nc3_hpath_of_p G C D ![0, 5, 4, 3, 2, 1] (by decide) ?_
  intro i
  fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.val_castSucc, Fin.val_succ, Fin.val_zero, Fin.val_one, Fin.val_two]
  · exact (nc3_cadj G C D 5 0 (by decide)).symm
  · exact (nc3_cadj G C D 4 5 (by decide)).symm
  · exact (nc3_cadj G C D 3 4 (by decide)).symm
  · exact (nc3_cadj G C D 2 3 (by decide)).symm
  · exact (nc3_cadj G C D 1 2 (by decide)).symm


/-- `(0,2)` good from the chord `(1,3)`. -/
lemma nc3_good02_a (G : SimpleGraph V) (C : Finset V)
    (D : CycleVec (G.induce (C : Set V)) 6)
    (h13 : G.Adj (D.f 1).1 (D.f 3).1) :
    nc3_hpath G C (D.f 0).1 (D.f 2).1 := by
  refine nc3_hpath_of_p G C D ![0, 5, 4, 3, 1, 2] (by decide) ?_
  intro i
  fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.val_castSucc, Fin.val_succ]
  · exact (nc3_cadj G C D 5 0 (by decide)).symm
  · exact (nc3_cadj G C D 4 5 (by decide)).symm
  · exact (nc3_cadj G C D 3 4 (by decide)).symm
  · exact h13.symm
  · exact nc3_cadj G C D 1 2 (by decide)

/-- `(0,2)` good from the chord `(1,5)`. -/
lemma nc3_good02_b (G : SimpleGraph V) (C : Finset V)
    (D : CycleVec (G.induce (C : Set V)) 6)
    (h15 : G.Adj (D.f 1).1 (D.f 5).1) :
    nc3_hpath G C (D.f 0).1 (D.f 2).1 := by
  refine nc3_hpath_of_p G C D ![0, 1, 5, 4, 3, 2] (by decide) ?_
  intro i
  fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.val_castSucc, Fin.val_succ]
  · exact nc3_cadj G C D 0 1 (by decide)
  · exact h15
  · exact (nc3_cadj G C D 4 5 (by decide)).symm
  · exact (nc3_cadj G C D 3 4 (by decide)).symm
  · exact (nc3_cadj G C D 2 3 (by decide)).symm

/-- `(0,2)` good from the chords `(1,4)` and `(3,5)`. -/
lemma nc3_good02_c (G : SimpleGraph V) (C : Finset V)
    (D : CycleVec (G.induce (C : Set V)) 6)
    (h14 : G.Adj (D.f 1).1 (D.f 4).1)
    (h35 : G.Adj (D.f 3).1 (D.f 5).1) :
    nc3_hpath G C (D.f 0).1 (D.f 2).1 := by
  refine nc3_hpath_of_p G C D ![0, 1, 4, 5, 3, 2] (by decide) ?_
  intro i
  fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.val_castSucc, Fin.val_succ]
  · exact nc3_cadj G C D 0 1 (by decide)
  · exact h14
  · exact nc3_cadj G C D 4 5 (by decide)
  · exact h35.symm
  · exact (nc3_cadj G C D 2 3 (by decide)).symm

/-- `(0,3)` good from the chord `(1,4)`. -/
lemma nc3_good03_a (G : SimpleGraph V) (C : Finset V)
    (D : CycleVec (G.induce (C : Set V)) 6)
    (h14 : G.Adj (D.f 1).1 (D.f 4).1) :
    nc3_hpath G C (D.f 0).1 (D.f 3).1 := by
  refine nc3_hpath_of_p G C D ![0, 5, 4, 1, 2, 3] (by decide) ?_
  intro i
  fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.val_castSucc, Fin.val_succ]
  · exact (nc3_cadj G C D 5 0 (by decide)).symm
  · exact (nc3_cadj G C D 4 5 (by decide)).symm
  · exact h14.symm
  · exact nc3_cadj G C D 1 2 (by decide)
  · exact nc3_cadj G C D 2 3 (by decide)

/-- `(0,3)` good from the chord `(2,5)`. -/
lemma nc3_good03_b (G : SimpleGraph V) (C : Finset V)
    (D : CycleVec (G.induce (C : Set V)) 6)
    (h25 : G.Adj (D.f 2).1 (D.f 5).1) :
    nc3_hpath G C (D.f 0).1 (D.f 3).1 := by
  refine nc3_hpath_of_p G C D ![0, 1, 2, 5, 4, 3] (by decide) ?_
  intro i
  fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.val_castSucc, Fin.val_succ]
  · exact nc3_cadj G C D 0 1 (by decide)
  · exact nc3_cadj G C D 1 2 (by decide)
  · exact h25
  · exact (nc3_cadj G C D 4 5 (by decide)).symm
  · exact (nc3_cadj G C D 3 4 (by decide)).symm

/-- `(0,3)` good from the chords `(0,2)` and `(1,5)`. -/
lemma nc3_good03_c (G : SimpleGraph V) (C : Finset V)
    (D : CycleVec (G.induce (C : Set V)) 6)
    (h02 : G.Adj (D.f 0).1 (D.f 2).1)
    (h15 : G.Adj (D.f 1).1 (D.f 5).1) :
    nc3_hpath G C (D.f 0).1 (D.f 3).1 := by
  refine nc3_hpath_of_p G C D ![0, 2, 1, 5, 4, 3] (by decide) ?_
  intro i
  fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.val_castSucc, Fin.val_succ]
  · exact h02
  · exact (nc3_cadj G C D 1 2 (by decide)).symm
  · exact h15
  · exact (nc3_cadj G C D 4 5 (by decide)).symm
  · exact (nc3_cadj G C D 3 4 (by decide)).symm

/-- `(0,3)` good from the chords `(0,4)` and `(1,5)`. -/
lemma nc3_good03_d (G : SimpleGraph V) (C : Finset V)
    (D : CycleVec (G.induce (C : Set V)) 6)
    (h04 : G.Adj (D.f 0).1 (D.f 4).1)
    (h15 : G.Adj (D.f 1).1 (D.f 5).1) :
    nc3_hpath G C (D.f 0).1 (D.f 3).1 := by
  refine nc3_hpath_of_p G C D ![0, 4, 5, 1, 2, 3] (by decide) ?_
  intro i
  fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.val_castSucc, Fin.val_succ]
  · exact h04
  · exact nc3_cadj G C D 4 5 (by decide)
  · exact h15.symm
  · exact nc3_cadj G C D 1 2 (by decide)
  · exact nc3_cadj G C D 2 3 (by decide)

/-- `(0,3)` good from the chords `(1,3)` and `(2,4)`. -/
lemma nc3_good03_e (G : SimpleGraph V) (C : Finset V)
    (D : CycleVec (G.induce (C : Set V)) 6)
    (h13 : G.Adj (D.f 1).1 (D.f 3).1)
    (h24 : G.Adj (D.f 2).1 (D.f 4).1) :
    nc3_hpath G C (D.f 0).1 (D.f 3).1 := by
  refine nc3_hpath_of_p G C D ![0, 5, 4, 2, 1, 3] (by decide) ?_
  intro i
  fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.val_castSucc, Fin.val_succ]
  · exact (nc3_cadj G C D 5 0 (by decide)).symm
  · exact (nc3_cadj G C D 4 5 (by decide)).symm
  · exact h24.symm
  · exact (nc3_cadj G C D 1 2 (by decide)).symm
  · exact h13

/-- `(0,3)` good from the chords `(1,5)` and `(2,4)`. -/
lemma nc3_good03_f (G : SimpleGraph V) (C : Finset V)
    (D : CycleVec (G.induce (C : Set V)) 6)
    (h15 : G.Adj (D.f 1).1 (D.f 5).1)
    (h24 : G.Adj (D.f 2).1 (D.f 4).1) :
    nc3_hpath G C (D.f 0).1 (D.f 3).1 := by
  refine nc3_hpath_of_p G C D ![0, 1, 5, 4, 2, 3] (by decide) ?_
  intro i
  fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.val_castSucc, Fin.val_succ]
  · exact nc3_cadj G C D 0 1 (by decide)
  · exact h15
  · exact (nc3_cadj G C D 4 5 (by decide)).symm
  · exact h24.symm
  · exact nc3_cadj G C D 2 3 (by decide)

/-- `(0,3)` good from the chords `(2,4)` and `(3,5)`. -/
lemma nc3_good03_g (G : SimpleGraph V) (C : Finset V)
    (D : CycleVec (G.induce (C : Set V)) 6)
    (h24 : G.Adj (D.f 2).1 (D.f 4).1)
    (h35 : G.Adj (D.f 3).1 (D.f 5).1) :
    nc3_hpath G C (D.f 0).1 (D.f 3).1 := by
  refine nc3_hpath_of_p G C D ![0, 1, 2, 4, 5, 3] (by decide) ?_
  intro i
  fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.val_castSucc, Fin.val_succ]
  · exact nc3_cadj G C D 0 1 (by decide)
  · exact nc3_cadj G C D 1 2 (by decide)
  · exact h24
  · exact nc3_cadj G C D 4 5 (by decide)
  · exact h35.symm

/-- Degree bound on a fibre from allowed index set. -/
lemma nc3_degC_le (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V)
    (D : CycleVec (G.induce (C : Set V)) 6) (hC6 : C.card = 6)
    (j : Fin 6) (S : Finset (Fin 6))
    (h : ∀ k : Fin 6, k ≠ j → G.Adj (D.f j).1 (D.f k).1 → k ∈ S) :
    (G.neighborFinset (D.f j).1 ∩ C).card ≤ S.card := by
  classical
  have hinj : Function.Injective (fun k : Fin 6 => (D.f k).1) :=
    fun a b hab => D.inj (Subtype.ext hab)
  have himgC : Finset.univ.image (fun k : Fin 6 => (D.f k).1) ⊆ C := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨k, -, rfl⟩; exact (D.f k).2
  have hcardim : (Finset.univ.image (fun k : Fin 6 => (D.f k).1)).card = 6 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hEq : Finset.univ.image (fun k : Fin 6 => (D.f k).1) = C :=
    Finset.eq_of_subset_of_card_le himgC (by omega)
  have hsub : G.neighborFinset (D.f j).1 ∩ C ⊆ S.image (fun k : Fin 6 => (D.f k).1) := by
    intro x hx
    obtain ⟨hxN, hxC⟩ := Finset.mem_inter.mp hx
    have hadj : G.Adj (D.f j).1 x := (G.mem_neighborFinset _ _).mp hxN
    have hxC' : x ∈ Finset.univ.image (fun k : Fin 6 => (D.f k).1) := by rw [hEq]; exact hxC
    rcases Finset.mem_image.mp hxC' with ⟨k, -, hkx⟩
    have hkj : k ≠ j := by
      intro hkj
      rw [hkj] at hkx
      rw [← hkx] at hadj
      exact G.loopless.irrefl _ hadj
    have hkS : k ∈ S := h k hkj (by rw [hkx]; exact hadj)
    exact Finset.mem_image.mpr ⟨k, hkS, hkx⟩
  exact le_trans (Finset.card_le_card hsub) Finset.card_image_le


/-- **Bad distance-2 pair structure**: if `(D.f 0, D.f 2)` is bad then the three vertices
`D.f 1, D.f 3, D.f 5` have internal degree `3` in the fibre. -/
lemma nc3_bad_dist2 (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (hC6 : C.card = 6)
    (D : CycleVec (G.induce (C : Set V)) 6)
    (hdeg : ∀ j : Fin 6, 3 ≤ (G.neighborFinset (D.f j).1 ∩ C).card)
    (hbad : ¬ nc3_hpath G C (D.f 0).1 (D.f 2).1) :
    (G.neighborFinset (D.f 1).1 ∩ C).card = 3 ∧
    (G.neighborFinset (D.f 3).1 ∩ C).card = 3 ∧
    (G.neighborFinset (D.f 5).1 ∩ C).card = 3 := by
  classical
  have hn13 : ¬ G.Adj (D.f 1).1 (D.f 3).1 := fun h => hbad (nc3_good02_a G C D h)
  have hn15 : ¬ G.Adj (D.f 1).1 (D.f 5).1 := fun h => hbad (nc3_good02_b G C D h)
  have h14 : G.Adj (D.f 1).1 (D.f 4).1 := by
    by_contra hcon
    have hle : (G.neighborFinset (D.f 1).1 ∩ C).card ≤ ({0, 2} : Finset (Fin 6)).card := by
      refine nc3_degC_le G C D hC6 1 {0,2} ?_
      intro k hk1 hk
      fin_cases k
      · simp
      · exact absurd rfl hk1
      · simp
      · exact absurd hk hn13
      · exact absurd hk hcon
      · exact absurd hk hn15
    have hc : ({0, 2} : Finset (Fin 6)).card = 2 := by simp
    have := hdeg 1
    omega
  have hn35 : ¬ G.Adj (D.f 3).1 (D.f 5).1 := fun h => hbad (nc3_good02_c G C D h14 h)
  have hd1 : (G.neighborFinset (D.f 1).1 ∩ C).card = 3 := by
    have hle : (G.neighborFinset (D.f 1).1 ∩ C).card ≤ ({0, 2, 4} : Finset (Fin 6)).card := by
      refine nc3_degC_le G C D hC6 1 {0,2,4} ?_
      intro k hk1 hk
      fin_cases k
      · simp
      · exact absurd rfl hk1
      · simp
      · exact absurd hk hn13
      · simp
      · exact absurd hk hn15
    have hc : ({0, 2, 4} : Finset (Fin 6)).card = 3 := by simp
    have := hdeg 1
    omega
  have hd3 : (G.neighborFinset (D.f 3).1 ∩ C).card = 3 := by
    have hle : (G.neighborFinset (D.f 3).1 ∩ C).card ≤ ({0, 2, 4} : Finset (Fin 6)).card := by
      refine nc3_degC_le G C D hC6 3 {0,2,4} ?_
      intro k hk3 hk
      fin_cases k
      · simp
      · exact absurd hk.symm hn13
      · simp
      · exact absurd rfl hk3
      · simp
      · exact absurd hk hn35
    have hc : ({0, 2, 4} : Finset (Fin 6)).card = 3 := by simp
    have := hdeg 3
    omega
  have hd5 : (G.neighborFinset (D.f 5).1 ∩ C).card = 3 := by
    have hle : (G.neighborFinset (D.f 5).1 ∩ C).card ≤ ({0, 2, 4} : Finset (Fin 6)).card := by
      refine nc3_degC_le G C D hC6 5 {0,2,4} ?_
      intro k hk5 hk
      fin_cases k
      · simp
      · exact absurd hk.symm hn15
      · simp
      · exact absurd hk.symm hn35
      · simp
      · exact absurd rfl hk5
    have hc : ({0, 2, 4} : Finset (Fin 6)).card = 3 := by simp
    have := hdeg 5
    omega
  exact ⟨hd1, hd3, hd5⟩

/-- **Bad opposite pair structure**: if `(D.f 0, D.f 3)` is bad then the four remaining
vertices `D.f 1, D.f 2, D.f 4, D.f 5` have internal degree `3` in the fibre. -/
lemma nc3_bad_opp (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (hC6 : C.card = 6)
    (D : CycleVec (G.induce (C : Set V)) 6)
    (hdeg : ∀ j : Fin 6, 3 ≤ (G.neighborFinset (D.f j).1 ∩ C).card)
    (hbad : ¬ nc3_hpath G C (D.f 0).1 (D.f 3).1) :
    (G.neighborFinset (D.f 1).1 ∩ C).card = 3 ∧
    (G.neighborFinset (D.f 2).1 ∩ C).card = 3 ∧
    (G.neighborFinset (D.f 4).1 ∩ C).card = 3 ∧
    (G.neighborFinset (D.f 5).1 ∩ C).card = 3 := by
  classical
  have hn14 : ¬ G.Adj (D.f 1).1 (D.f 4).1 := fun h => hbad (nc3_good03_a G C D h)
  have hn25 : ¬ G.Adj (D.f 2).1 (D.f 5).1 := fun h => hbad (nc3_good03_b G C D h)
  have hn15 : ¬ G.Adj (D.f 1).1 (D.f 5).1 := by
    intro h15
    have h02 : ¬ G.Adj (D.f 0).1 (D.f 2).1 := fun h => hbad (nc3_good03_c G C D h h15)
    have h04 : ¬ G.Adj (D.f 0).1 (D.f 4).1 := fun h => hbad (nc3_good03_d G C D h h15)
    have h24 : ¬ G.Adj (D.f 2).1 (D.f 4).1 := fun h => hbad (nc3_good03_f G C D h15 h)
    have hle : (G.neighborFinset (D.f 2).1 ∩ C).card ≤ ({1, 3} : Finset (Fin 6)).card := by
      refine nc3_degC_le G C D hC6 2 {1,3} ?_
      intro k hk2 hk
      fin_cases k
      · exact absurd hk.symm h02
      · simp
      · exact absurd rfl hk2
      · simp
      · exact absurd hk h24
      · exact absurd hk hn25
    have hc : ({1, 3} : Finset (Fin 6)).card = 2 := by simp
    have := hdeg 2
    omega
  have h13 : G.Adj (D.f 1).1 (D.f 3).1 := by
    by_contra hcon
    have hle : (G.neighborFinset (D.f 1).1 ∩ C).card ≤ ({0, 2} : Finset (Fin 6)).card := by
      refine nc3_degC_le G C D hC6 1 {0,2} ?_
      intro k hk1 hk
      fin_cases k
      · simp
      · exact absurd rfl hk1
      · simp
      · exact absurd hk hcon
      · exact absurd hk hn14
      · exact absurd hk hn15
    have hc : ({0, 2} : Finset (Fin 6)).card = 2 := by simp
    have := hdeg 1
    omega
  have hn24 : ¬ G.Adj (D.f 2).1 (D.f 4).1 := fun h => hbad (nc3_good03_e G C D h13 h)
  have hd1 : (G.neighborFinset (D.f 1).1 ∩ C).card = 3 := by
    have hle : (G.neighborFinset (D.f 1).1 ∩ C).card ≤ ({0, 2, 3} : Finset (Fin 6)).card := by
      refine nc3_degC_le G C D hC6 1 {0,2,3} ?_
      intro k hk1 hk
      fin_cases k
      · simp
      · exact absurd rfl hk1
      · simp
      · simp
      · exact absurd hk hn14
      · exact absurd hk hn15
    have hc : ({0, 2, 3} : Finset (Fin 6)).card = 3 := by simp
    have := hdeg 1
    omega
  have hd2 : (G.neighborFinset (D.f 2).1 ∩ C).card = 3 := by
    have hle : (G.neighborFinset (D.f 2).1 ∩ C).card ≤ ({0, 1, 3} : Finset (Fin 6)).card := by
      refine nc3_degC_le G C D hC6 2 {0,1,3} ?_
      intro k hk2 hk
      fin_cases k
      · simp
      · simp
      · exact absurd rfl hk2
      · simp
      · exact absurd hk hn24
      · exact absurd hk hn25
    have hc : ({0, 1, 3} : Finset (Fin 6)).card = 3 := by simp
    have := hdeg 2
    omega
  have hd4 : (G.neighborFinset (D.f 4).1 ∩ C).card = 3 := by
    have hle : (G.neighborFinset (D.f 4).1 ∩ C).card ≤ ({0, 3, 5} : Finset (Fin 6)).card := by
      refine nc3_degC_le G C D hC6 4 {0,3,5} ?_
      intro k hk4 hk
      fin_cases k
      · simp
      · exact absurd hk.symm hn14
      · exact absurd hk.symm hn24
      · simp
      · exact absurd rfl hk4
      · simp
    have hc : ({0, 3, 5} : Finset (Fin 6)).card = 3 := by simp
    have := hdeg 4
    omega
  have hd5 : (G.neighborFinset (D.f 5).1 ∩ C).card = 3 := by
    have hle : (G.neighborFinset (D.f 5).1 ∩ C).card ≤ ({0, 3, 4} : Finset (Fin 6)).card := by
      refine nc3_degC_le G C D hC6 5 {0,3,4} ?_
      intro k hk5 hk
      fin_cases k
      · simp
      · exact absurd hk.symm hn15
      · exact absurd hk.symm hn25
      · simp
      · simp
      · exact absurd rfl hk5
    have hc : ({0, 3, 4} : Finset (Fin 6)).card = 3 := by simp
    have := hdeg 5
    omega
  exact ⟨hd1, hd2, hd4, hd5⟩
/-- Adjacent cycle pair at any index is good. -/
lemma nc3_good_edge_shift (G : SimpleGraph V) (C : Finset V)
    (D : CycleVec (G.induce (C : Set V)) 6) (r : Fin 6) :
    nc3_hpath G C (D.f r).1 (D.f (r + 1)).1 := by
  have h := nc3_good_cycle G C (D.rotate r)
  have h0val : (⟨(r.1 + (0 : Fin 6).1) % 6, Nat.mod_lt _ (by norm_num)⟩ : Fin 6) = r := by
    apply Fin.ext; simp
  have h0 : (D.rotate r).f 0 = D.f r := by
    dsimp only [CycleVec.rotate]
    rw [h0val]
  have h1val : (⟨(r.1 + (1 : Fin 6).1) % 6, Nat.mod_lt _ (by norm_num)⟩ : Fin 6) = r + 1 := by
    apply Fin.ext
    simp [Fin.val_add]
  have h1 : (D.rotate r).f 1 = D.f (r + 1) := by
    dsimp only [CycleVec.rotate]
    rw [h1val]
  rw [h0, h1] at h
  exact h

/-- Every element of the fibre is some cycle vertex. -/
lemma nc3_mem_range (G : SimpleGraph V) (C : Finset V) (hC6 : C.card = 6)
    (D : CycleVec (G.induce (C : Set V)) 6) {x : V} (hx : x ∈ C) :
    ∃ i : Fin 6, (D.f i).1 = x := by
  classical
  have hinj : Function.Injective (fun k : Fin 6 => (D.f k).1) :=
    fun a b hab => D.inj (Subtype.ext hab)
  have himgC : Finset.univ.image (fun k : Fin 6 => (D.f k).1) ⊆ C := by
    intro y hy; rcases Finset.mem_image.mp hy with ⟨k, -, rfl⟩; exact (D.f k).2
  have hcardim : (Finset.univ.image (fun k : Fin 6 => (D.f k).1)).card = 6 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hEq : Finset.univ.image (fun k : Fin 6 => (D.f k).1) = C :=
    Finset.eq_of_subset_of_card_le himgC (by omega)
  have hx' : x ∈ Finset.univ.image (fun k : Fin 6 => (D.f k).1) := by rw [hEq]; exact hx
  rcases Finset.mem_image.mp hx' with ⟨k, -, hk⟩
  exact ⟨k, hk⟩

/-- `(0,4)` good from the chord `(3,5)`. -/
lemma nc3_good04_a (G : SimpleGraph V) (C : Finset V)
    (D : CycleVec (G.induce (C : Set V)) 6)
    (h35 : G.Adj (D.f 3).1 (D.f 5).1) :
    nc3_hpath G C (D.f 0).1 (D.f 4).1 := by
  refine nc3_hpath_of_p G C D ![0, 1, 2, 3, 5, 4] (by decide) ?_
  intro i
  fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.val_castSucc, Fin.val_succ]
  · exact nc3_cadj G C D 0 1 (by decide)
  · exact nc3_cadj G C D 1 2 (by decide)
  · exact nc3_cadj G C D 2 3 (by decide)
  · exact h35
  · exact (nc3_cadj G C D 4 5 (by decide)).symm

/-- `(0,4)` good from the chord `(1,5)`. -/
lemma nc3_good04_b (G : SimpleGraph V) (C : Finset V)
    (D : CycleVec (G.induce (C : Set V)) 6)
    (h15 : G.Adj (D.f 1).1 (D.f 5).1) :
    nc3_hpath G C (D.f 0).1 (D.f 4).1 := by
  refine nc3_hpath_of_p G C D ![0, 5, 1, 2, 3, 4] (by decide) ?_
  intro i
  fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.val_castSucc, Fin.val_succ]
  · exact (nc3_cadj G C D 5 0 (by decide)).symm
  · exact h15.symm
  · exact nc3_cadj G C D 1 2 (by decide)
  · exact nc3_cadj G C D 2 3 (by decide)
  · exact nc3_cadj G C D 3 4 (by decide)

/-- `(0,4)` good from the chords `(2,5)` and `(1,3)`. -/
lemma nc3_good04_c (G : SimpleGraph V) (C : Finset V)
    (D : CycleVec (G.induce (C : Set V)) 6)
    (h25 : G.Adj (D.f 2).1 (D.f 5).1)
    (h13 : G.Adj (D.f 1).1 (D.f 3).1) :
    nc3_hpath G C (D.f 0).1 (D.f 4).1 := by
  refine nc3_hpath_of_p G C D ![0, 5, 2, 1, 3, 4] (by decide) ?_
  intro i
  fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.val_castSucc, Fin.val_succ]
  · exact (nc3_cadj G C D 5 0 (by decide)).symm
  · exact h25.symm
  · exact (nc3_cadj G C D 1 2 (by decide)).symm
  · exact h13
  · exact nc3_cadj G C D 3 4 (by decide)

/-- Mirrored distance-2 structure: bad `(D.f 0, D.f 4)` forces `D.f 1, D.f 3, D.f 5`
to have internal degree `3`. -/
lemma nc3_bad_dist2_rev (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (hC6 : C.card = 6)
    (D : CycleVec (G.induce (C : Set V)) 6)
    (hdeg : ∀ j : Fin 6, 3 ≤ (G.neighborFinset (D.f j).1 ∩ C).card)
    (hbad : ¬ nc3_hpath G C (D.f 0).1 (D.f 4).1) :
    (G.neighborFinset (D.f 1).1 ∩ C).card = 3 ∧
    (G.neighborFinset (D.f 3).1 ∩ C).card = 3 ∧
    (G.neighborFinset (D.f 5).1 ∩ C).card = 3 := by
  classical
  have hn35 : ¬ G.Adj (D.f 3).1 (D.f 5).1 := fun h => hbad (nc3_good04_a G C D h)
  have hn15 : ¬ G.Adj (D.f 1).1 (D.f 5).1 := fun h => hbad (nc3_good04_b G C D h)
  have h25 : G.Adj (D.f 2).1 (D.f 5).1 := by
    by_contra hcon
    have hle : (G.neighborFinset (D.f 5).1 ∩ C).card ≤ ({0, 4} : Finset (Fin 6)).card := by
      refine nc3_degC_le G C D hC6 5 {0,4} ?_
      intro k hk5 hk
      fin_cases k
      · simp
      · exact absurd hk.symm hn15
      · exact absurd hk.symm hcon
      · exact absurd hk.symm hn35
      · simp
      · exact absurd rfl hk5
    have hc : ({0, 4} : Finset (Fin 6)).card = 2 := by simp
    have := hdeg 5
    omega
  have hn13 : ¬ G.Adj (D.f 1).1 (D.f 3).1 := fun h => hbad (nc3_good04_c G C D h25 h)
  have hd1 : (G.neighborFinset (D.f 1).1 ∩ C).card = 3 := by
    have hle : (G.neighborFinset (D.f 1).1 ∩ C).card ≤ ({0, 2, 4} : Finset (Fin 6)).card := by
      refine nc3_degC_le G C D hC6 1 {0,2,4} ?_
      intro k hk1 hk
      fin_cases k
      · simp
      · exact absurd rfl hk1
      · simp
      · exact absurd hk hn13
      · simp
      · exact absurd hk hn15
    have hc : ({0, 2, 4} : Finset (Fin 6)).card = 3 := by simp
    have := hdeg 1
    omega
  have hd3 : (G.neighborFinset (D.f 3).1 ∩ C).card = 3 := by
    have hle : (G.neighborFinset (D.f 3).1 ∩ C).card ≤ ({0, 2, 4} : Finset (Fin 6)).card := by
      refine nc3_degC_le G C D hC6 3 {0,2,4} ?_
      intro k hk3 hk
      fin_cases k
      · simp
      · exact absurd hk.symm hn13
      · simp
      · exact absurd rfl hk3
      · simp
      · exact absurd hk hn35
    have hc : ({0, 2, 4} : Finset (Fin 6)).card = 3 := by simp
    have := hdeg 3
    omega
  have hd5 : (G.neighborFinset (D.f 5).1 ∩ C).card = 3 := by
    have hle : (G.neighborFinset (D.f 5).1 ∩ C).card ≤ ({0, 2, 4} : Finset (Fin 6)).card := by
      refine nc3_degC_le G C D hC6 5 {0,2,4} ?_
      intro k hk5 hk
      fin_cases k
      · simp
      · exact absurd hk.symm hn15
      · simp
      · exact absurd hk.symm hn35
      · simp
      · exact absurd rfl hk5
    have hc : ({0, 2, 4} : Finset (Fin 6)).card = 3 := by simp
    have := hdeg 5
    omega
  exact ⟨hd1, hd3, hd5⟩

/-- Key combinatorial lemma for P6, with the cycle `D` abstract (no unfolding). -/
lemma nc3_P6_key (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hC6 : C.card = 6)
    (D : CycleVec (G.induce (C : Set V)) 6)
    (hdeg : ∀ v ∈ C, 3 ≤ (G.neighborFinset v ∩ C).card)
    (Au Az : Finset V) (hAuC : Au ⊆ C) (hAzC : Az ⊆ C)
    (hdisj : Disjoint Au Az)
    (hdegsum : ∀ v ∈ C, 4 ≤ (G.neighborFinset v ∩ C).card
        + (if v ∈ Au then 1 else 0) + (if v ∈ Az then 1 else 0))
    (a0 : V) (ha0 : a0 ∈ Au) (ha0eq : (D.f 0).1 = a0)
    (b0 : V) (hb0 : b0 ∈ Az) (hb0C : b0 ∈ C)
    (hno : ∀ a, a ∈ Au → ∀ b, b ∈ Az → ¬ nc3_hpath G C a b) : False := by
  classical
  have hdegD : ∀ j : Fin 6, 3 ≤ (G.neighborFinset (D.f j).1 ∩ C).card :=
    fun j => hdeg _ (D.f j).2
  have hanc : ∀ j : Fin 6, (G.neighborFinset (D.f j).1 ∩ C).card = 3 →
      (D.f j).1 ∈ Au ∨ (D.f j).1 ∈ Az := by
    intro j hj
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨h1, h2⟩ := hcon
    have h := hdegsum (D.f j).1 (D.f j).2
    rw [hj, if_neg h1, if_neg h2] at h
    omega
  obtain ⟨k, hk⟩ := nc3_mem_range G C hC6 D hb0C
  fin_cases k
  · -- k = 0
    have hk0 : (D.f 0).1 = b0 := hk
    exfalso
    have hmem : a0 ∈ Az := by
      rw [← ha0eq]
      exact hk0 ▸ hb0
    exact (Finset.disjoint_left.mp hdisj) ha0 hmem
  · -- k = 1
    have hk1 : (D.f 1).1 = b0 := hk
    exact hno a0 ha0 b0 hb0
      (by rw [← ha0eq, ← hk1]; exact nc3_good_cycle G C D)
  · -- k = 2
    have hk2 : (D.f 2).1 = b0 := hk
    have hbad02 : ¬ nc3_hpath G C (D.f 0).1 (D.f 2).1 := by
      intro h
      exact hno a0 ha0 b0 hb0 (by rw [← ha0eq, ← hk2]; exact h)
    obtain ⟨hd1, hd3, hd5⟩ := nc3_bad_dist2 G C hC6 D hdegD hbad02
    rcases hanc 1 hd1 with h1A | h1Z
    · have hedge : nc3_hpath G C (D.f 1).1 (D.f 2).1 := by
        have h := nc3_good_edge_shift G C D 1
        rwa [show (1 + 1 : Fin 6) = 2 from by decide] at h
      exact hno (D.f 1).1 h1A b0 hb0 (by rw [← hk2]; exact hedge)
    · exact hno a0 ha0 (D.f 1).1 h1Z (by rw [← ha0eq]; exact nc3_good_cycle G C D)
  · -- k = 3
    have hk3 : (D.f 3).1 = b0 := hk
    have hbad03 : ¬ nc3_hpath G C (D.f 0).1 (D.f 3).1 := by
      intro h
      exact hno a0 ha0 b0 hb0 (by rw [← ha0eq, ← hk3]; exact h)
    obtain ⟨hd1, hd2, hd4, hd5⟩ := nc3_bad_opp G C hC6 D hdegD hbad03
    have h1A : (D.f 1).1 ∈ Au := by
      rcases hanc 1 hd1 with h | h
      · exact h
      · exfalso
        exact hno a0 ha0 (D.f 1).1 h (by rw [← ha0eq]; exact nc3_good_cycle G C D)
    have h5A : (D.f 5).1 ∈ Au := by
      rcases hanc 5 hd5 with h | h
      · exact h
      · exfalso
        have he : nc3_hpath G C (D.f 5).1 (D.f 0).1 := by
          have hh := nc3_good_edge_shift G C D 5
          rwa [show (5 + 1 : Fin 6) = 0 from by decide] at hh
        exact hno a0 ha0 (D.f 5).1 h
          (by rw [← ha0eq]; exact nc3_hpath_symm G C _ _ he)
    have h2Z : (D.f 2).1 ∈ Az := by
      rcases hanc 2 hd2 with h | h
      · exfalso
        have he : nc3_hpath G C (D.f 2).1 (D.f 3).1 := by
          have hh := nc3_good_edge_shift G C D 2
          rwa [show (2 + 1 : Fin 6) = 3 from by decide] at hh
        exact hno (D.f 2).1 h b0 hb0 (by rw [← hk3]; exact he)
      · exact h
    have he12 : nc3_hpath G C (D.f 1).1 (D.f 2).1 := by
      have hh := nc3_good_edge_shift G C D 1
      rwa [show (1 + 1 : Fin 6) = 2 from by decide] at hh
    exact hno (D.f 1).1 h1A (D.f 2).1 h2Z he12
  · -- k = 4
    have hk4 : (D.f 4).1 = b0 := hk
    have hbad04 : ¬ nc3_hpath G C (D.f 0).1 (D.f 4).1 := by
      intro h
      exact hno a0 ha0 b0 hb0 (by rw [← ha0eq, ← hk4]; exact h)
    obtain ⟨hd1, hd3, hd5⟩ := nc3_bad_dist2_rev G C hC6 D hdegD hbad04
    have h5A : (D.f 5).1 ∈ Au := by
      rcases hanc 5 hd5 with h | h
      · exact h
      · exfalso
        have he : nc3_hpath G C (D.f 5).1 (D.f 0).1 := by
          have hh := nc3_good_edge_shift G C D 5
          rwa [show (5 + 1 : Fin 6) = 0 from by decide] at hh
        exact hno a0 ha0 (D.f 5).1 h
          (by rw [← ha0eq]; exact nc3_hpath_symm G C _ _ he)
    have he45 : nc3_hpath G C (D.f 4).1 (D.f 5).1 := by
      have hh := nc3_good_edge_shift G C D 4
      rwa [show (4 + 1 : Fin 6) = 5 from by decide] at hh
    exact hno (D.f 5).1 h5A b0 hb0
      (by rw [← hk4]; exact nc3_hpath_symm G C _ _ he45)
  · -- k = 5
    have hk5 : (D.f 5).1 = b0 := hk
    have he : nc3_hpath G C (D.f 5).1 (D.f 0).1 := by
      have hh := nc3_good_edge_shift G C D 5
      rwa [show (5 + 1 : Fin 6) = 0 from by decide] at hh
    exact hno a0 ha0 b0 hb0
      (by rw [← ha0eq, ← hk5]; exact nc3_hpath_symm G C _ _ he)

/-- **P6**: a 6-vertex fibre with internal min degree `≥ 3`, a disjoint nonempty pair of
anchor sets `Au`, `Az` such that every degree-3 vertex lies in `Au ∪ Az`, has a Hamiltonian
path between some `u`-anchor and some `z`-anchor. -/
theorem nc3_P6 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hC6 : C.card = 6)
    (hdeg : ∀ v ∈ C, 3 ≤ (G.neighborFinset v ∩ C).card)
    (Au Az : Finset V) (hAuC : Au ⊆ C) (hAzC : Az ⊆ C)
    (hdisj : Disjoint Au Az) (hAune : Au.Nonempty) (hAzne : Az.Nonempty)
    (hdegsum : ∀ v ∈ C, 4 ≤ (G.neighborFinset v ∩ C).card
        + (if v ∈ Au then 1 else 0) + (if v ∈ Az then 1 else 0)) :
    ∃ a ∈ Au, ∃ b ∈ Az, nc3_hpath G C a b := by
  classical
  by_contra hno
  push_neg at hno
  have hore : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ¬ G.Adj x y →
      C.card ≤ (G.neighborFinset x ∩ C).card + (G.neighborFinset y ∩ C).card := by
    intro x hx y hy _ _
    have h1 := hdeg x hx
    have h2 := hdeg y hy
    omega
  obtain ⟨Cyc⟩ := nc2_hamCycle_of_ore_finset G C (by omega : 3 ≤ C.card) hore
  let D0 : CycleVec (G.induce (C : Set V)) 6 := hC6 ▸ Cyc
  obtain ⟨a0, ha0⟩ := hAune
  obtain ⟨b0, hb0⟩ := hAzne
  have ha0C : a0 ∈ C := hAuC ha0
  obtain ⟨ia, hia⟩ := nc3_mem_range G C hC6 D0 ha0C
  let D := D0.rotate ia
  have ha0eq : (D.f 0).1 = a0 := by
    have hidx : (⟨(ia.1 + (0 : Fin 6).1) % 6, Nat.mod_lt _ (by norm_num)⟩ : Fin 6) = ia := by
      apply Fin.ext; simp
    change (D0.f ⟨(ia.1 + (0 : Fin 6).1) % 6, Nat.mod_lt _ (by norm_num)⟩).1 = a0
    rw [hidx]
    exact hia
  exact nc3_P6_key G C hC6 D hdeg Au Az hAuC hAzC hdisj hdegsum a0 ha0 ha0eq b0 hb0 (hAzC hb0) hno
/-! ## Cells with both fibres of size in `{5,6}` -/

/-- Reindex a `PathVec` along an equality of lengths. -/
def nc3_pathCast {G : SimpleGraph V} {k k' : ℕ} (h : k = k') (P : PathVec G k) :
    PathVec G k' where
  f := fun i => P.f ⟨i.1, by omega⟩
  inj := fun a b hab => by
    have h1 := congrArg Fin.val (P.inj hab)
    dsimp only at h1
    exact Fin.ext h1
  adj := fun t => by
    have hh := P.adj ⟨t.1, by omega⟩
    have e1 : (⟨t.castSucc.1, by omega⟩ : Fin (k + 1)) =
        (⟨t.1, by omega⟩ : Fin k).castSucc := by
      apply Fin.ext; simp
    have e2 : (⟨t.succ.1, by omega⟩ : Fin (k + 1)) =
        (⟨t.1, by omega⟩ : Fin k).succ := by
      apply Fin.ext; simp
    rw [e1, e2]
    exact hh

lemma nc3_pathCast_zero {G : SimpleGraph V} {k k' : ℕ} (h : k = k') (P : PathVec G k) :
    (nc3_pathCast h P).f 0 = P.f 0 := rfl

lemma nc3_pathCast_last {G : SimpleGraph V} {k k' : ℕ} (h : k = k') (P : PathVec G k) :
    (nc3_pathCast h P).f (Fin.last k') = P.f (Fin.last k) := by
  apply congrArg P.f
  apply Fin.ext
  simp only [Fin.last]
  omega

lemma nc3_pathCast_mem {G : SimpleGraph V} {k k' : ℕ} (h : k = k') (P : PathVec G k)
    {C : Finset V} (hm : ∀ i, P.f i ∈ C) (i : Fin (k' + 1)) :
    (nc3_pathCast h P).f i ∈ C := hm _

/-- The external degree of a fibre vertex (neighbours in `{u,z}`) equals the sum of the
two anchor indicators. -/
lemma nc3_ext_eq_ind (G : SimpleGraph V) (X : Finset V) (u z v : V) (hv : v ∈ X)
    (hno : ¬ (G.Adj v u ∧ G.Adj v z)) :
    (G.neighborFinset v ∩ ({u, z} : Finset V)).card
      = (if v ∈ G.neighborFinset u ∩ X then 1 else 0)
        + (if v ∈ G.neighborFinset z ∩ X then 1 else 0) := by
  classical
  have hmemu : v ∈ G.neighborFinset u ∩ X ↔ G.Adj v u := by
    rw [Finset.mem_inter, G.mem_neighborFinset]
    exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, hv⟩⟩
  have hmemz : v ∈ G.neighborFinset z ∩ X ↔ G.Adj v z := by
    rw [Finset.mem_inter, G.mem_neighborFinset]
    exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, hv⟩⟩
  by_cases hu : G.Adj v u
  · have hz : ¬ G.Adj v z := fun hh => hno ⟨hu, hh⟩
    have h1 : (if v ∈ G.neighborFinset u ∩ X then 1 else 0) = 1 := if_pos (hmemu.mpr hu)
    have h2 : (if v ∈ G.neighborFinset z ∩ X then 1 else 0) = 0 := if_neg (fun hm => hz (hmemz.mp hm))
    rw [h1, h2]
    have hext : G.neighborFinset v ∩ ({u, z} : Finset V) = {u} := by
      ext w
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, G.mem_neighborFinset]
      constructor
      · rintro ⟨hvw, hwu | hwz⟩
        · exact hwu
        · exact absurd (hwz ▸ hvw) hz
      · intro hw; rw [hw]; exact ⟨hu, Or.inl rfl⟩
    rw [hext, Finset.card_singleton]
  · have h1 : (if v ∈ G.neighborFinset u ∩ X then 1 else 0) = 0 := if_neg (fun hm => hu (hmemu.mp hm))
    by_cases hz : G.Adj v z
    · have h2 : (if v ∈ G.neighborFinset z ∩ X then 1 else 0) = 1 := if_pos (hmemz.mpr hz)
      rw [h1, h2]
      have hext : G.neighborFinset v ∩ ({u, z} : Finset V) = {z} := by
        ext w
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, G.mem_neighborFinset]
        constructor
        · rintro ⟨hvw, hwu | hwz⟩
          · exact absurd (hwu ▸ hvw) hu
          · exact hwz
        · intro hw; rw [hw]; exact ⟨hz, Or.inr rfl⟩
      rw [hext, Finset.card_singleton]
    · have h2 : (if v ∈ G.neighborFinset z ∩ X then 1 else 0) = 0 := if_neg (fun hm => hz (hmemz.mp hm))
      rw [h1, h2]
      have hext : G.neighborFinset v ∩ ({u, z} : Finset V) = ∅ := by
        ext w
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
          G.mem_neighborFinset, Finset.notMem_empty, iff_false]
        rintro ⟨hvw, hwu | hwz⟩
        · exact hu (hwu ▸ hvw)
        · exact hz (hwz ▸ hvw)
      rw [hext, Finset.card_empty]

/-- Anchors and richness of the two fibres: each fibre carries an anchor, and at least one
fibre is *rich* (has both a `u`-anchor and a `z`-anchor). -/
lemma nc3_rich_or (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z u : V) (huz : u ≠ z) (hnout : ¬ G.Adj u z)
    (F0 F1 : Finset V)
    (hz0 : z ∉ F0) (hz1 : z ∉ F1) (hu0 : u ∉ F0) (hu1 : u ∉ F1)
    (hpart : ∀ v : V, v ≠ z → v ≠ u → v ∈ F0 ∨ v ∈ F1)
    (hno01 : ∀ a ∈ F0, ∀ b ∈ F1, ¬ G.Adj a b)
    (hF0ne : F0.Nonempty) (hF1ne : F1.Nonempty) :
    ((∃ v ∈ F0, G.Adj u v) ∨ (∃ v ∈ F0, G.Adj z v)) ∧
    ((∃ v ∈ F1, G.Adj u v) ∨ (∃ v ∈ F1, G.Adj z v)) ∧
    (((∃ v ∈ F0, G.Adj u v) ∧ (∃ v ∈ F0, G.Adj z v)) ∨
     ((∃ v ∈ F1, G.Adj u v) ∧ (∃ v ∈ F1, G.Adj z v))) := by
  classical
  have hclosedX : ∀ v ∈ F0, ∀ w : V, G.Adj v w → w ∈ F0 ∨ w = u ∨ w = z := by
    intro v hv w hadj
    by_cases hwz : w = z
    · exact Or.inr (Or.inr hwz)
    by_cases hwu : w = u
    · exact Or.inr (Or.inl hwu)
    rcases hpart w hwz hwu with hw0 | hw1
    · exact Or.inl hw0
    · exact absurd hadj (hno01 v hv w hw1)
  have hclosedY : ∀ v ∈ F1, ∀ w : V, G.Adj v w → w ∈ F1 ∨ w = u ∨ w = z := by
    intro v hv w hadj
    by_cases hwz : w = z
    · exact Or.inr (Or.inr hwz)
    by_cases hwu : w = u
    · exact Or.inr (Or.inl hwu)
    rcases hpart w hwz hwu with hw0 | hw1
    · exact absurd hadj.symm (hno01 w hw0 v hv)
    · exact Or.inl hw1
  have hanchorX : (∃ v ∈ F0, G.Adj u v) ∨ (∃ v ∈ F0, G.Adj z v) := by
    obtain ⟨x0, hx0⟩ := hF0ne
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨h1, h2⟩ := hcon
    push_neg at h1 h2
    have hreach : ∀ {a b : V} (p : G.Walk a b), a ∈ F0 → b ∈ F0 := by
      intro a b p
      induction p with
      | nil => exact fun h => h
      | @cons a w b hadj rest ih =>
        intro ha
        apply ih
        rcases hclosedX a ha w hadj with h | hwu | hwz
        · exact h
        · exact absurd (hwu ▸ hadj.symm) (h1 a ha)
        · exact absurd (hwz ▸ hadj.symm) (h2 a ha)
    obtain ⟨p⟩ := hConn x0 u
    exact hu0 (hreach p hx0)
  have hanchorY : (∃ v ∈ F1, G.Adj u v) ∨ (∃ v ∈ F1, G.Adj z v) := by
    obtain ⟨x0, hx0⟩ := hF1ne
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨h1, h2⟩ := hcon
    push_neg at h1 h2
    have hreach : ∀ {a b : V} (p : G.Walk a b), a ∈ F1 → b ∈ F1 := by
      intro a b p
      induction p with
      | nil => exact fun h => h
      | @cons a w b hadj rest ih =>
        intro ha
        apply ih
        rcases hclosedY a ha w hadj with h | hwu | hwz
        · exact h
        · exact absurd (hwu ▸ hadj.symm) (h1 a ha)
        · exact absurd (hwz ▸ hadj.symm) (h2 a ha)
    obtain ⟨p⟩ := hConn x0 u
    exact hu1 (hreach p hx0)
  have hu_nbr : ∃ w, G.Adj u w := by
    obtain ⟨p⟩ := hConn u z
    cases p with
    | nil => exact absurd rfl huz
    | cons hadj rest => exact ⟨_, hadj⟩
  have hz_nbr : ∃ w, G.Adj z w := by
    obtain ⟨p⟩ := hConn z u
    cases p with
    | nil => exact absurd rfl huz.symm
    | cons hadj rest => exact ⟨_, hadj⟩
  have hu_XY : (∃ v ∈ F0, G.Adj u v) ∨ (∃ v ∈ F1, G.Adj u v) := by
    obtain ⟨w, hw⟩ := hu_nbr
    have hwz : w ≠ z := by intro h; rw [h] at hw; exact hnout hw
    have hwu : w ≠ u := by intro h; exact G.loopless.irrefl u (h ▸ hw)
    rcases hpart w hwz hwu with hw0 | hw1
    · exact Or.inl ⟨w, hw0, hw⟩
    · exact Or.inr ⟨w, hw1, hw⟩
  have hz_XY : (∃ v ∈ F0, G.Adj z v) ∨ (∃ v ∈ F1, G.Adj z v) := by
    obtain ⟨w, hw⟩ := hz_nbr
    have hwz : w ≠ z := by intro h; rw [h] at hw; exact G.loopless.irrefl z hw
    have hwu : w ≠ u := by intro h; rw [h] at hw; exact hnout hw.symm
    rcases hpart w hwz hwu with hw0 | hw1
    · exact Or.inl ⟨w, hw0, hw⟩
    · exact Or.inr ⟨w, hw1, hw⟩
  refine ⟨hanchorX, hanchorY, ?_⟩
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hnr0, hnr1⟩ := hcon
  rw [not_and_or] at hnr0 hnr1
  rcases hu_XY with hU0 | hU1
  · have hnZ0 : ¬ (∃ v ∈ F0, G.Adj z v) := by
      rcases hnr0 with h | h
      · exact absurd hU0 h
      · exact h
    have hZ1 : ∃ v ∈ F1, G.Adj z v := by
      rcases hz_XY with h | h
      · exact absurd h hnZ0
      · exact h
    have hnU1 : ¬ (∃ v ∈ F1, G.Adj u v) := by
      rcases hnr1 with h | h
      · exact h
      · exact absurd hZ1 h
    have hclosedA : ∀ a ∈ (insert u F0 : Finset V), ∀ w, G.Adj a w → w ∈ (insert u F0 : Finset V) := by
      intro a ha w hadj
      rcases Finset.mem_insert.mp ha with hau | ha0
      · have hadj' : G.Adj u w := hau ▸ hadj
        by_cases hwz : w = z
        · exact absurd (hwz ▸ hadj') hnout
        by_cases hwu : w = u
        · rw [hwu]; exact Finset.mem_insert_self u F0
        rcases hpart w hwz hwu with h | h
        · exact Finset.mem_insert_of_mem h
        · exact absurd ⟨w, h, hadj'⟩ hnU1
      · rcases hclosedX a ha0 w hadj with h | hwu | hwz
        · exact Finset.mem_insert_of_mem h
        · rw [hwu]; exact Finset.mem_insert_self u F0
        · exact absurd ⟨a, ha0, (hwz ▸ hadj).symm⟩ hnZ0
    obtain ⟨a, ha, b, hb, hadjab⟩ := delZ_s4_exists_edge_leaving G hConn (insert u F0)
      (x := u) (y := z) (Finset.mem_insert_self u F0)
      (by rw [Finset.mem_insert]; rintro (h | h); exact huz h.symm; exact hz0 h)
    exact hb (hclosedA a ha b hadjab)
  · have hnZ1 : ¬ (∃ v ∈ F1, G.Adj z v) := by
      rcases hnr1 with h | h
      · exact absurd hU1 h
      · exact h
    have hZ0 : ∃ v ∈ F0, G.Adj z v := by
      rcases hz_XY with h | h
      · exact h
      · exact absurd h hnZ1
    have hnU0 : ¬ (∃ v ∈ F0, G.Adj u v) := by
      rcases hnr0 with h | h
      · exact h
      · exact absurd hZ0 h
    have hclosedA : ∀ a ∈ (insert u F1 : Finset V), ∀ w, G.Adj a w → w ∈ (insert u F1 : Finset V) := by
      intro a ha w hadj
      rcases Finset.mem_insert.mp ha with hau | ha1
      · have hadj' : G.Adj u w := hau ▸ hadj
        by_cases hwz : w = z
        · exact absurd (hwz ▸ hadj') hnout
        by_cases hwu : w = u
        · rw [hwu]; exact Finset.mem_insert_self u F1
        rcases hpart w hwz hwu with h | h
        · exact absurd ⟨w, h, hadj'⟩ hnU0
        · exact Finset.mem_insert_of_mem h
      · rcases hclosedY a ha1 w hadj with h | hwu | hwz
        · exact Finset.mem_insert_of_mem h
        · rw [hwu]; exact Finset.mem_insert_self u F1
        · exact absurd ⟨a, ha1, (hwz ▸ hadj).symm⟩ hnZ1
    obtain ⟨a, ha, b, hb, hadjab⟩ := delZ_s4_exists_edge_leaving G hConn (insert u F1)
      (x := u) (y := z) (Finset.mem_insert_self u F1)
      (by rw [Finset.mem_insert]; rintro (h | h); exact huz h.symm; exact hz1 h)
    exact hb (hclosedA a ha b hadjab)
/-- Traceability in the `k = 1` setup when one fibre `X` is rich and both fibres have size
in `{5, 6}` (so both have internal min degree `≥ 3`). -/
lemma nc3_splice_rich (G : SimpleGraph V) [DecidableRel G.Adj]
    (u z : V) (huz : u ≠ z)
    (X Y : Finset V)
    (hzX : z ∉ X) (huX : u ∉ X) (hzY : z ∉ Y) (huY : u ∉ Y)
    (hdisj : Disjoint X Y)
    (hX3 : 3 ≤ X.card) (hY3 : 3 ≤ Y.card)
    (hcardV : X.card + Y.card + 2 = Fintype.card V)
    (hXlo : 5 ≤ X.card) (hXhi : X.card ≤ 6)
    (hYlo : 5 ≤ Y.card) (hYhi : Y.card ≤ 6)
    (hnoCNX : ∀ v ∈ X, ¬ (G.Adj v u ∧ G.Adj v z))
    (hXint : ∀ v ∈ X, 3 ≤ (G.neighborFinset v ∩ X).card)
    (hYint : ∀ v ∈ Y, 3 ≤ (G.neighborFinset v ∩ Y).card)
    (hXsum : ∀ v ∈ X, 4 ≤ (G.neighborFinset v ∩ X).card
        + (if v ∈ G.neighborFinset u ∩ X then 1 else 0)
        + (if v ∈ G.neighborFinset z ∩ X then 1 else 0))
    (hUX : (G.neighborFinset u ∩ X).Nonempty)
    (hZX : (G.neighborFinset z ∩ X).Nonempty)
    (hYanchor : (G.neighborFinset u ∩ Y).Nonempty ∨ (G.neighborFinset z ∩ Y).Nonempty) :
    IsTraceable G := by
  classical
  have hPXd : ∃ (xz xu : V), xz ∈ X ∧ G.Adj z xz ∧ G.Adj xu u ∧
      ∃ PX : PathVec G (X.card - 1), PX.f 0 = xz ∧
        PX.f (Fin.last (X.card - 1)) = xu ∧ ∀ i, PX.f i ∈ X := by
    by_cases hX5 : X.card = 5
    · obtain ⟨xz, hxz⟩ := hZX
      obtain ⟨xu, hxu⟩ := hUX
      have hxzX : xz ∈ X := (Finset.mem_inter.mp hxz).2
      have hxuX : xu ∈ X := (Finset.mem_inter.mp hxu).2
      have hzxz : G.Adj z xz := (G.mem_neighborFinset z xz).mp (Finset.mem_inter.mp hxz).1
      have huxu : G.Adj u xu := (G.mem_neighborFinset u xu).mp (Finset.mem_inter.mp hxu).1
      have hne : xz ≠ xu := by
        intro h
        apply hnoCNX xu hxuX
        exact ⟨huxu.symm, (h ▸ hzxz).symm⟩
      have horeX : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → ¬ G.Adj a b →
          X.card + 1 ≤ (G.neighborFinset a ∩ X).card + (G.neighborFinset b ∩ X).card := by
        intro a ha b hb _ _
        have h1 := hXint a ha
        have h2 := hXint b hb
        omega
      obtain ⟨PX, hPX0, hPXl, hPXm⟩ :=
        hamPath_in_finset_of_ore G X (by omega : 3 ≤ X.card) horeX hxzX hxuX hne
      exact ⟨xz, xu, hxzX, hzxz, huxu.symm, PX, hPX0, hPXl, hPXm⟩
    · have hX6 : X.card = 6 := by omega
      have hdisjA : Disjoint (G.neighborFinset u ∩ X) (G.neighborFinset z ∩ X) := by
        rw [Finset.disjoint_left]
        intro v hvu hvz
        have h1 : G.Adj u v := (G.mem_neighborFinset u v).mp (Finset.mem_inter.mp hvu).1
        have h2 : G.Adj z v := (G.mem_neighborFinset z v).mp (Finset.mem_inter.mp hvz).1
        exact hnoCNX v (Finset.mem_inter.mp hvu).2 ⟨h1.symm, h2.symm⟩
      have hAuC : G.neighborFinset u ∩ X ⊆ X := Finset.inter_subset_right
      have hAzC : G.neighborFinset z ∩ X ⊆ X := Finset.inter_subset_right
      obtain ⟨a, ha, b, hb, hpath⟩ := nc3_P6 G X hX6 hXint
        (G.neighborFinset u ∩ X) (G.neighborFinset z ∩ X) hAuC hAzC hdisjA hUX hZX hXsum
      have hba : nc3_hpath G X b a := nc3_hpath_symm G X a b hpath
      obtain ⟨P, hP0, hPl, hPm⟩ := hba
      have hua : G.Adj u a := (G.mem_neighborFinset u a).mp (Finset.mem_inter.mp ha).1
      have hzb : G.Adj z b := (G.mem_neighborFinset z b).mp (Finset.mem_inter.mp hb).1
      have hbX : b ∈ X := (Finset.mem_inter.mp hb).2
      have hk : (5 : ℕ) = X.card - 1 := by omega
      refine ⟨b, a, hbX, hzb, hua.symm, nc3_pathCast hk P, ?_, ?_, ?_⟩
      · rw [nc3_pathCast_zero hk P, hP0]
      · rw [nc3_pathCast_last hk P, hPl]
      · intro i
        exact nc3_pathCast_mem hk P hPm i
  obtain ⟨xz, xu, hxzX, hzxz, hxuu, PX, hPX0, hPXl, hPXm⟩ := hPXd
  have horeY : ∀ a ∈ Y, ∀ b ∈ Y, a ≠ b → ¬ G.Adj a b →
      Y.card ≤ (G.neighborFinset a ∩ Y).card + (G.neighborFinset b ∩ Y).card := by
    intro a ha b hb _ _
    have h1 := hYint a ha
    have h2 := hYint b hb
    omega
  obtain ⟨CycY⟩ := nc2_hamCycle_of_ore_finset G Y (by omega : 3 ≤ Y.card) horeY
  have hPYd : ∃ PY : PathVec G (Y.card - 1), (∀ i, PY.f i ∈ Y) ∧
      ((G.Adj u (PY.f 0)) ∨ (G.Adj z (PY.f (Fin.last (Y.card - 1))))) := by
    rcases hYanchor with ⟨w, hw⟩ | ⟨w, hw⟩
    · have hwY : w ∈ Y := (Finset.mem_inter.mp hw).2
      have huw : G.Adj u w := (G.mem_neighborFinset u w).mp (Finset.mem_inter.mp hw).1
      obtain ⟨PY, h0, hmem⟩ := nc2_hamPath_start G Y CycY (by omega : 3 ≤ Y.card) w hwY
      exact ⟨PY, hmem, Or.inl (by rw [h0]; exact huw)⟩
    · have hwY : w ∈ Y := (Finset.mem_inter.mp hw).2
      have hzw : G.Adj z w := (G.mem_neighborFinset z w).mp (Finset.mem_inter.mp hw).1
      obtain ⟨PY, hl, hmem⟩ := nc2_hamPath_end G Y CycY (by omega : 3 ≤ Y.card) w hwY
      exact ⟨PY, hmem, Or.inr (by rw [hl]; exact hzw)⟩
  obtain ⟨PY, hPYm, hanc⟩ := hPYd
  exact delZ_s4_k1_rich_splice_path G u z huz X Y hzX huX hzY huY hdisj
    (by omega : 1 ≤ X.card) (by omega : 1 ≤ Y.card) hcardV xz xu hxzX hzxz hxuu
    PX hPX0 hPXl hPXm PY hPYm hanc

/-- Degree-sum lower bound: if the external part of a fibre vertex has degree `ext` and
the total degree is `≥ 4`, and the two anchors are not simultaneous, then the internal
degree plus the two anchor indicators is `≥ 4`. -/
lemma nc3_degsum_of_ext (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (u z v : V) (hv : v ∈ X)
    (hdeg : 4 ≤ G.degree v)
    (hsp : (G.neighborFinset v ∩ X).card + (G.neighborFinset v ∩ ({u, z} : Finset V)).card
      = G.degree v)
    (hno : ¬ (G.Adj v u ∧ G.Adj v z)) :
    4 ≤ (G.neighborFinset v ∩ X).card
      + (if v ∈ G.neighborFinset u ∩ X then 1 else 0)
      + (if v ∈ G.neighborFinset z ∩ X then 1 else 0) := by
  classical
  have hmu : v ∈ G.neighborFinset u ∩ X ↔ G.Adj v u := by
    rw [Finset.mem_inter, G.mem_neighborFinset]
    exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, hv⟩⟩
  have hmz : v ∈ G.neighborFinset z ∩ X ↔ G.Adj v z := by
    rw [Finset.mem_inter, G.mem_neighborFinset]
    exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, hv⟩⟩
  by_cases hu : G.Adj v u
  · have hz : ¬ G.Adj v z := fun hh => hno ⟨hu, hh⟩
    rw [if_pos (hmu.mpr hu), if_neg (fun h => hz (hmz.mp h))]
    have hcard : (G.neighborFinset v ∩ ({u, z} : Finset V)).card = 1 := by
      have hext : G.neighborFinset v ∩ ({u, z} : Finset V) = {u} := by
        ext w
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, G.mem_neighborFinset]
        constructor
        · rintro ⟨hvw, hwu | hwz⟩
          · exact hwu
          · exact absurd (hwz ▸ hvw) hz
        · intro hw; rw [hw]; exact ⟨hu, Or.inl rfl⟩
      rw [hext]; simp
    omega
  · rw [if_neg (fun h => hu (hmu.mp h))]
    by_cases hz : G.Adj v z
    · rw [if_pos (hmz.mpr hz)]
      have hcard : (G.neighborFinset v ∩ ({u, z} : Finset V)).card = 1 := by
        have hext : G.neighborFinset v ∩ ({u, z} : Finset V) = {z} := by
          ext w
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, G.mem_neighborFinset]
          constructor
          · rintro ⟨hvw, hwu | hwz⟩
            · exact absurd (hwu ▸ hvw) hu
            · exact hwz
          · intro hw; rw [hw]; exact ⟨hz, Or.inr rfl⟩
        rw [hext]; simp
      omega
    · rw [if_neg (fun h => hz (hmz.mp h))]
      have hcard : (G.neighborFinset v ∩ ({u, z} : Finset V)).card = 0 := by
        have hext : G.neighborFinset v ∩ ({u, z} : Finset V) = ∅ := by
          ext w
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
            G.mem_neighborFinset, Finset.notMem_empty, iff_false]
          rintro ⟨hvw, hwu | hwz⟩
          · exact hu (hwu ▸ hvw)
          · exact hz (hwz ▸ hvw)
        rw [hext]; simp
      omega

/-- **Cells with both fibres of size in `{5, 6}` are traceable** (this covers the ordered
cells `(5,5)`, `(5,6)`, `(6,5)`, `(6,6)` of the `hE1_notuz_rest` residual). -/
theorem nc3_traceable_56_66 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hn : 11 ≤ Fintype.card V ∧ Fintype.card V ≤ 16)
    (S : Finset V) (hzS : z ∉ S) (hS1 : S.card = 1)
    (hnotuz : ∀ u : V, S = {u} → ¬ G.Adj u z)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 2) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hnocn : ¬ (∀ u : V, S = {u} → ∃ (a : V) (ha : a ≠ z ∧ a ∉ S), G.Adj a u ∧ G.Adj a z ∧
      5 ≤ (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = f ⟨a, ha⟩)).card ∧
      4 ≤ (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ ≠ f ⟨a, ha⟩)).card))
    (h0lo : 5 ≤ (delZ_s4_cutFiber z S f (0 : Fin 2)).card)
    (h0hi : (delZ_s4_cutFiber z S f (0 : Fin 2)).card ≤ 6)
    (h1lo : 5 ≤ (delZ_s4_cutFiber z S f (1 : Fin 2)).card)
    (h1hi : (delZ_s4_cutFiber z S f (1 : Fin 2)).card ≤ 6) :
    IsTraceable G := by
  classical
  obtain ⟨u, huz_ne, hSu, hz0, hz1, hu0, hu1, hdisj, hpart, hcard, hno01, hC0_3, hC1_3,
    hC0_min, hC1_min⟩ := delZ_s4_k1_setup G z hrest S hzS hS1 f hf hno
  have hnotuz' : ¬ G.Adj u z := hnotuz u hSu
  have hnoCNX : ∀ v ∈ delZ_s4_cutFiber z S f (0 : Fin 2), ¬ (G.Adj v u ∧ G.Adj v z) :=
    delZ_s4_k1_noCN_fibre0 G z u S hSu f hnocn h0lo (by omega)
  have hnoCNY : ∀ v ∈ delZ_s4_cutFiber z S f (1 : Fin 2), ¬ (G.Adj v u ∧ G.Adj v z) :=
    delZ_s4_k1_noCN_fibre1 G z u S hSu f hnocn h1lo (by omega)
  obtain ⟨hNz_sub, hNz_le3, hsp0, hsp1, hXint3o, hYint3o, hXint4o, hYint4o, hK0, hK1,
    hZex0, hZex1⟩ :=
    delZ_s4_k1_struct G z u huz_ne
      (delZ_s4_cutFiber z S f (0 : Fin 2))
      (delZ_s4_cutFiber z S f (1 : Fin 2))
      hz0 hz1 hu0 hu1 hdisj hpart hno01 hrest hdz hC0_min hC1_min
  have hXint : ∀ v ∈ delZ_s4_cutFiber z S f (0 : Fin 2),
      3 ≤ (G.neighborFinset v ∩ delZ_s4_cutFiber z S f (0 : Fin 2)).card := by
    intro v hv
    have hvz : v ≠ z := fun h => delZ_s4_cutFiber_not_mem_z z S f (0 : Fin 2) (h ▸ hv)
    have hsp := hsp0 v hv
    have hd := hrest v hvz
    have hle1 : (G.neighborFinset v ∩ ({u, z} : Finset V)).card ≤ 1 := by
      by_contra hcon
      have h2 : 2 ≤ (G.neighborFinset v ∩ ({u, z} : Finset V)).card := by omega
      have hsub : G.neighborFinset v ∩ ({u, z} : Finset V) ⊆ ({u, z} : Finset V) :=
        Finset.inter_subset_right
      have hpair : ({u, z} : Finset V).card = 2 := Finset.card_pair huz_ne
      have hle : (G.neighborFinset v ∩ ({u, z} : Finset V)).card ≤ 2 := by
        have h := Finset.card_le_card hsub; rw [hpair] at h; exact h
      have heq : G.neighborFinset v ∩ ({u, z} : Finset V) = ({u, z} : Finset V) :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      have hu_mem : u ∈ G.neighborFinset v ∩ ({u, z} : Finset V) := by
        rw [heq]; exact Finset.mem_insert_self u {z}
      have hz_mem : z ∈ G.neighborFinset v ∩ ({u, z} : Finset V) := by
        rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self z)
      have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp (Finset.mem_inter.mp hu_mem).1
      have hvz' : G.Adj v z := (G.mem_neighborFinset v z).mp (Finset.mem_inter.mp hz_mem).1
      exact hnoCNX v hv ⟨hvu, hvz'⟩
    omega
  have hYint : ∀ v ∈ delZ_s4_cutFiber z S f (1 : Fin 2),
      3 ≤ (G.neighborFinset v ∩ delZ_s4_cutFiber z S f (1 : Fin 2)).card := by
    intro v hv
    have hvz : v ≠ z := fun h => delZ_s4_cutFiber_not_mem_z z S f (1 : Fin 2) (h ▸ hv)
    have hsp := hsp1 v hv
    have hd := hrest v hvz
    have hle1 : (G.neighborFinset v ∩ ({u, z} : Finset V)).card ≤ 1 := by
      by_contra hcon
      have h2 : 2 ≤ (G.neighborFinset v ∩ ({u, z} : Finset V)).card := by omega
      have hsub : G.neighborFinset v ∩ ({u, z} : Finset V) ⊆ ({u, z} : Finset V) :=
        Finset.inter_subset_right
      have hpair : ({u, z} : Finset V).card = 2 := Finset.card_pair huz_ne
      have hle : (G.neighborFinset v ∩ ({u, z} : Finset V)).card ≤ 2 := by
        have h := Finset.card_le_card hsub; rw [hpair] at h; exact h
      have heq : G.neighborFinset v ∩ ({u, z} : Finset V) = ({u, z} : Finset V) :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      have hu_mem : u ∈ G.neighborFinset v ∩ ({u, z} : Finset V) := by
        rw [heq]; exact Finset.mem_insert_self u {z}
      have hz_mem : z ∈ G.neighborFinset v ∩ ({u, z} : Finset V) := by
        rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self z)
      have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp (Finset.mem_inter.mp hu_mem).1
      have hvz' : G.Adj v z := (G.mem_neighborFinset v z).mp (Finset.mem_inter.mp hz_mem).1
      exact hnoCNY v hv ⟨hvu, hvz'⟩
    omega
  have hXsum : ∀ v ∈ delZ_s4_cutFiber z S f (0 : Fin 2),
      4 ≤ (G.neighborFinset v ∩ delZ_s4_cutFiber z S f (0 : Fin 2)).card
        + (if v ∈ G.neighborFinset u ∩ delZ_s4_cutFiber z S f (0 : Fin 2) then 1 else 0)
        + (if v ∈ G.neighborFinset z ∩ delZ_s4_cutFiber z S f (0 : Fin 2) then 1 else 0) := by
    intro v hv
    have hvz : v ≠ z := fun h => delZ_s4_cutFiber_not_mem_z z S f (0 : Fin 2) (h ▸ hv)
    exact nc3_degsum_of_ext G (delZ_s4_cutFiber z S f (0 : Fin 2)) u z v hv
      (hrest v hvz) (hsp0 v hv) (hnoCNX v hv)
  have hYsum : ∀ v ∈ delZ_s4_cutFiber z S f (1 : Fin 2),
      4 ≤ (G.neighborFinset v ∩ delZ_s4_cutFiber z S f (1 : Fin 2)).card
        + (if v ∈ G.neighborFinset u ∩ delZ_s4_cutFiber z S f (1 : Fin 2) then 1 else 0)
        + (if v ∈ G.neighborFinset z ∩ delZ_s4_cutFiber z S f (1 : Fin 2) then 1 else 0) := by
    intro v hv
    have hvz : v ≠ z := fun h => delZ_s4_cutFiber_not_mem_z z S f (1 : Fin 2) (h ▸ hv)
    exact nc3_degsum_of_ext G (delZ_s4_cutFiber z S f (1 : Fin 2)) u z v hv
      (hrest v hvz) (hsp1 v hv) (hnoCNY v hv)
  have hF0ne : (delZ_s4_cutFiber z S f (0 : Fin 2)).Nonempty :=
    Finset.card_pos.mp (by omega : 0 < (delZ_s4_cutFiber z S f (0 : Fin 2)).card)
  have hF1ne : (delZ_s4_cutFiber z S f (1 : Fin 2)).Nonempty :=
    Finset.card_pos.mp (by omega : 0 < (delZ_s4_cutFiber z S f (1 : Fin 2)).card)
  obtain ⟨hanchorX, hanchorY, hrich⟩ :=
    nc3_rich_or G hConn z u huz_ne hnotuz'
      (delZ_s4_cutFiber z S f (0 : Fin 2)) (delZ_s4_cutFiber z S f (1 : Fin 2))
      hz0 hz1 hu0 hu1 hpart hno01 hF0ne hF1ne
  have hXanc_nf : (G.neighborFinset u ∩ delZ_s4_cutFiber z S f (0 : Fin 2)).Nonempty ∨
      (G.neighborFinset z ∩ delZ_s4_cutFiber z S f (0 : Fin 2)).Nonempty := by
    rcases hanchorX with ⟨v, hv, hadj⟩ | ⟨v, hv, hadj⟩
    · exact Or.inl ⟨v, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr hadj, hv⟩⟩
    · exact Or.inr ⟨v, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z v).mpr hadj, hv⟩⟩
  have hYanc_nf : (G.neighborFinset u ∩ delZ_s4_cutFiber z S f (1 : Fin 2)).Nonempty ∨
      (G.neighborFinset z ∩ delZ_s4_cutFiber z S f (1 : Fin 2)).Nonempty := by
    rcases hanchorY with ⟨v, hv, hadj⟩ | ⟨v, hv, hadj⟩
    · exact Or.inl ⟨v, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr hadj, hv⟩⟩
    · exact Or.inr ⟨v, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z v).mpr hadj, hv⟩⟩
  rcases hrich with ⟨hU0, hZ0⟩ | ⟨hU1, hZ1⟩
  · have hUX : (G.neighborFinset u ∩ delZ_s4_cutFiber z S f (0 : Fin 2)).Nonempty := by
      obtain ⟨v, hv, hadj⟩ := hU0
      exact ⟨v, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr hadj, hv⟩⟩
    have hZX : (G.neighborFinset z ∩ delZ_s4_cutFiber z S f (0 : Fin 2)).Nonempty := by
      obtain ⟨v, hv, hadj⟩ := hZ0
      exact ⟨v, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z v).mpr hadj, hv⟩⟩
    exact nc3_splice_rich G u z huz_ne
      (delZ_s4_cutFiber z S f (0 : Fin 2)) (delZ_s4_cutFiber z S f (1 : Fin 2))
      hz0 hu0 hz1 hu1 hdisj hC0_3 hC1_3 hcard
      h0lo h0hi h1lo h1hi hnoCNX hXint hYint hXsum hUX hZX hYanc_nf
  · have hUX : (G.neighborFinset u ∩ delZ_s4_cutFiber z S f (1 : Fin 2)).Nonempty := by
      obtain ⟨v, hv, hadj⟩ := hU1
      exact ⟨v, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr hadj, hv⟩⟩
    have hZX : (G.neighborFinset z ∩ delZ_s4_cutFiber z S f (1 : Fin 2)).Nonempty := by
      obtain ⟨v, hv, hadj⟩ := hZ1
      exact ⟨v, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z v).mpr hadj, hv⟩⟩
    have hcard' : (delZ_s4_cutFiber z S f (1 : Fin 2)).card
        + (delZ_s4_cutFiber z S f (0 : Fin 2)).card + 2 = Fintype.card V := by
      rw [Nat.add_comm (delZ_s4_cutFiber z S f (1 : Fin 2)).card
        (delZ_s4_cutFiber z S f (0 : Fin 2)).card]
      exact hcard
    exact nc3_splice_rich G u z huz_ne
      (delZ_s4_cutFiber z S f (1 : Fin 2)) (delZ_s4_cutFiber z S f (0 : Fin 2))
      hz1 hu1 hz0 hu0 hdisj.symm hC1_3 hC0_3 hcard'
      h1lo h1hi h0lo h0hi hnoCNY hYint hXint hYsum hUX hZX hXanc_nf
/-- **Residual reduction with 10 unordered cells.**  Identical to
`delZ_s4_k1_noCN2_reduced` except that `hcell` is only required on the ten unordered cells
`{4,7},{4,8},{5,7},{4,9},{5,8},{6,7},{4,10},{5,9},{6,8},{7,7}`; the cells `(5,6)`, `(6,5)`
and `(6,6)` are discharged by `nc3_traceable_56_66`. -/
theorem delZ_s4_k1_noCN3_reduced (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hn : 11 ≤ Fintype.card V ∧ Fintype.card V ≤ 16)
    (S : Finset V) (hzS : z ∉ S) (hS1 : S.card = 1)
    (hnotuz : ∀ u : V, S = {u} → ¬ G.Adj u z)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 2) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hnocn : ¬ (∀ u : V, S = {u} → ∃ (a : V) (ha : a ≠ z ∧ a ∉ S), G.Adj a u ∧ G.Adj a z ∧
      5 ≤ (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = f ⟨a, ha⟩)).card ∧
      4 ≤ (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ ≠ f ⟨a, ha⟩)).card))
    (h36 : ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 3 ∧
      (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 6))
    (h63 : ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 6 ∧
      (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 3))
    (h45 : ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 4 ∧
      (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 5))
    (h54 : ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 5 ∧
      (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 4))
    (h46 : ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 4 ∧
      (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 6))
    (h64 : ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 6 ∧
      (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 4))
    (h37 : ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 3 ∧
      (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 7))
    (h73 : ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 7 ∧
      (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 3))
    (h38 : ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 3 ∧
      (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 8))
    (h83 : ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 8 ∧
      (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 3))
    (h39 : ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 3 ∧
      (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 9))
    (h93 : ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 9 ∧
      (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 3))
    (h310 : ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 3 ∧
      (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 10))
    (h103 : ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 10 ∧
      (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 3))
    (h311 : ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 3 ∧
      (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 11))
    (h113 : ¬ ((delZ_s4_cutFiber z S f (0 : Fin 2)).card = 11 ∧
      (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 3))
    (hLs : Ls G < 8)
    (hcell : ∀ (f' : {w : V // w ≠ z ∧ w ∉ S} → Fin 2), Function.Surjective f' →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f' u = f' v) →
      (¬ (∀ u : V, S = {u} → ∃ (a : V) (ha : a ≠ z ∧ a ∉ S), G.Adj a u ∧ G.Adj a z ∧
        5 ≤ (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S,
            f' ⟨w, h⟩ = f' ⟨a, ha⟩)).card ∧
        4 ≤ (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S,
            f' ⟨w, h⟩ ≠ f' ⟨a, ha⟩)).card)) →
      ∀ (a b : ℕ),
        (a = 4 ∧ b = 7) ∨ (a = 7 ∧ b = 4) ∨ (a = 4 ∧ b = 8) ∨ (a = 8 ∧ b = 4) ∨
        (a = 5 ∧ b = 7) ∨ (a = 7 ∧ b = 5) ∨
        (a = 4 ∧ b = 9) ∨ (a = 9 ∧ b = 4) ∨ (a = 5 ∧ b = 8) ∨ (a = 8 ∧ b = 5) ∨
        (a = 6 ∧ b = 7) ∨ (a = 7 ∧ b = 6) ∨
        (a = 4 ∧ b = 10) ∨ (a = 10 ∧ b = 4) ∨ (a = 5 ∧ b = 9) ∨ (a = 9 ∧ b = 5) ∨
        (a = 6 ∧ b = 8) ∨ (a = 8 ∧ b = 6) ∨ (a = 7 ∧ b = 7) →
        (delZ_s4_cutFiber z S f' (0 : Fin 2)).card = a →
        (delZ_s4_cutFiber z S f' (1 : Fin 2)).card = b → IsTraceable G) :
    IsTraceable G := by
  refine delZ_s4_k1_noCN2_reduced G hConn z hrest hdz hn S hzS hS1 hnotuz f hf hno hnocn
    h36 h63 h45 h54 h46 h64 h37 h73 h38 h83 h39 h93 h310 h103 h311 h113 hLs ?_
  intro f' hf' hno' hnocn' a b hab e0 e1
  rcases hab with h | h | h | h | h | h | h | h | h | h | h | h
  · rcases h with ⟨rfl, rfl⟩
    exact hcell f' hf' hno' hnocn' 4 7 (by decide) e0 e1
  · rcases h with ⟨rfl, rfl⟩
    exact hcell f' hf' hno' hnocn' 4 8 (by decide) e0 e1
  · rcases h with ⟨rfl, rfl⟩
    exact nc3_traceable_56_66 G hConn z hrest hdz hn S hzS hS1 hnotuz f' hf' hno' hnocn'
      (by omega) (by omega) (by omega) (by omega)
  · rcases h with ⟨rfl, rfl⟩
    exact hcell f' hf' hno' hnocn' 5 7 (by decide) e0 e1
  · rcases h with ⟨rfl, rfl⟩
    exact nc3_traceable_56_66 G hConn z hrest hdz hn S hzS hS1 hnotuz f' hf' hno' hnocn'
      (by omega) (by omega) (by omega) (by omega)
  · rcases h with ⟨rfl, rfl⟩
    exact hcell f' hf' hno' hnocn' 4 9 (by decide) e0 e1
  · rcases h with ⟨rfl, rfl⟩
    exact hcell f' hf' hno' hnocn' 5 8 (by decide) e0 e1
  · rcases h with ⟨rfl, rfl⟩
    exact hcell f' hf' hno' hnocn' 6 7 (by decide) e0 e1
  · rcases h with ⟨rfl, rfl⟩
    exact hcell f' hf' hno' hnocn' 4 10 (by decide) e0 e1
  · rcases h with ⟨rfl, rfl⟩
    exact hcell f' hf' hno' hnocn' 5 9 (by decide) e0 e1
  · rcases h with ⟨rfl, rfl⟩
    exact hcell f' hf' hno' hnocn' 6 8 (by decide) e0 e1
  · rcases h with ⟨rfl, rfl⟩
    exact hcell f' hf' hno' hnocn' 7 7 (by decide) e0 e1

#print axioms WOWII190.nc3_P6
#print axioms WOWII190.nc3_good_cycle
#print axioms WOWII190.nc3_bad_dist2
#print axioms WOWII190.nc3_bad_opp
#print axioms WOWII190.nc3_bad_dist2_rev
#print axioms WOWII190.nc3_splice_rich
#print axioms WOWII190.nc3_traceable_56_66
#print axioms WOWII190.delZ_s4_k1_noCN3_reduced

end WOWII190
