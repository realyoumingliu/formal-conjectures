import WOWII190.S3_CutVertex_Case3_Path

/-!
# `S3_CutVertex_Case3_Close.lean` — Case 3 `|L(T)| = 2` path subcases 3b / 3c / close

When the Step-1 spanning tree `T` of `G[C]` has exactly two leaves, `T` is a Hamiltonian
path `P : PathVec G (m - 1)` of `C` (`m = C.card ≥ 4`) with `x` internal (`x = P.f j`,
`2 ≤ j < m - 1`).  This file closes the remaining path subcases on top of `case3_path_sub3a`
and `case3_shortcut_singleton`.

* `case3_path_sub3b` — `P.f 0 ∉ N(u)` ⇒ `3 ≤ deg_C(P.f 0)` gives a second neighbour
  `P.f i₁` of `P.f 0` with `2 ≤ i₁ < m - 1`, `i₁ ≠ j`; one `case3_path_sub3a` closes.
* `case3_path_sub3c` — `P.f 0 ~ P.f (m-1)` (Hamiltonian cycle): Shortcut or rotate to
  `r` with `3 ≤ deg_C(r)` and reduce to `case3_path_sub3b`.
* `case3_path_close` — assemble 3a / 3b / 3c into a single `CompCDS G C u` for every
  Hamiltonian path `P` covering `C`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `x = P.f j` internal (`2 ≤ j < m - 1`) with `deg_C(x) = 2` is not adjacent to `P.f 0`. -/
lemma not_adj_start_of_x {G : SimpleGraph V} [DecidableRel G.Adj]
    (C : Finset V) (m : ℕ) (P : PathVec G (m - 1)) (x : V)
    (hcover : ∀ k : Fin ((m - 1) + 1), P.f k ∈ C)
    (j : Fin ((m - 1) + 1)) (hj2 : 2 ≤ j.1) (hjm : j.1 < m - 1) (hxj : P.f j = x)
    (hdegC : (G.neighborFinset x ∩ C).card = 2) :
    ¬ G.Adj (P.f 0) (P.f j) := by
  intro h0j
  have hprev_adj : G.Adj (P.f ⟨j.1 - 1, by omega⟩) (P.f j) := by
    convert P.adj ⟨j.1 - 1, by omega⟩ using 2 <;> exact Fin.ext (by simp; try omega)
  have hnext_adj : G.Adj (P.f j) (P.f ⟨j.1 + 1, by omega⟩) := by
    convert P.adj ⟨j.1, by omega⟩ using 2 <;> exact Fin.ext (by simp; try omega)
  have hprev_in : P.f ⟨j.1 - 1, by omega⟩ ∈ G.neighborFinset x ∩ C := by
    rw [Finset.mem_inter, G.mem_neighborFinset, ← hxj]
    exact ⟨hprev_adj.symm, hcover ⟨j.1 - 1, by omega⟩⟩
  have hnext_in : P.f ⟨j.1 + 1, by omega⟩ ∈ G.neighborFinset x ∩ C := by
    rw [Finset.mem_inter, G.mem_neighborFinset, ← hxj]
    exact ⟨hnext_adj, hcover ⟨j.1 + 1, by omega⟩⟩
  have hdistinct : P.f ⟨j.1 - 1, by omega⟩ ≠ P.f ⟨j.1 + 1, by omega⟩ := by
    intro h
    have : (⟨j.1 - 1, by omega⟩ : Fin ((m - 1) + 1)) = ⟨j.1 + 1, by omega⟩ := P.inj h
    have : j.1 - 1 = j.1 + 1 := congrArg Fin.val this
    omega
  have hsub : ({P.f ⟨j.1 - 1, by omega⟩, P.f ⟨j.1 + 1, by omega⟩} : Finset V) ⊆
      G.neighborFinset x ∩ C := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hprev_in
    · exact hnext_in
  have hcard2 : ({P.f ⟨j.1 - 1, by omega⟩, P.f ⟨j.1 + 1, by omega⟩} : Finset V).card = 2 := by
    simp [hdistinct]
  have heq : G.neighborFinset x ∩ C = {P.f ⟨j.1 - 1, by omega⟩, P.f ⟨j.1 + 1, by omega⟩} :=
    ((Finset.eq_of_subset_of_card_le hsub (by rw [hcard2, hdegC])).symm)
  have h0_in : P.f 0 ∈ G.neighborFinset x ∩ C := by
    rw [Finset.mem_inter, G.mem_neighborFinset, ← hxj]
    exact ⟨h0j.symm, hcover ⟨0, by omega⟩⟩
  have h0_pair : P.f 0 ∈ ({P.f ⟨j.1 - 1, by omega⟩, P.f ⟨j.1 + 1, by omega⟩} : Finset V) := by
    rw [← heq]; exact h0_in
  simp only [Finset.mem_insert, Finset.mem_singleton] at h0_pair
  rcases h0_pair with h0prev | h0next
  · have : (⟨0, by omega⟩ : Fin ((m - 1) + 1)) = ⟨j.1 - 1, by omega⟩ := P.inj h0prev
    have : 0 = j.1 - 1 := congrArg Fin.val this
    omega
  · have : (⟨0, by omega⟩ : Fin ((m - 1) + 1)) = ⟨j.1 + 1, by omega⟩ := P.inj h0next
    have : 0 = j.1 + 1 := congrArg Fin.val this
    omega

/-- **3b**: `3 ≤ deg_C(P.f 0)` ⇒ a second neighbour `P.f i` (`2 ≤ i < m - 1`, `i ≠ j`). -/
lemma case3_path_sub3b {G : SimpleGraph V} [DecidableRel G.Adj]
    (C : Finset V) (u x : V) (m : ℕ) (P : PathVec G (m - 1))
    (hCcard : m = C.card) (huC : u ∉ C) (hux : G.Adj u x)
    (hcover : ∀ k : Fin ((m - 1) + 1), P.f k ∈ C) (hsurj : ∀ v ∈ C, ∃ k, P.f k = v)
    (j : Fin ((m - 1) + 1)) (hj2 : 2 ≤ j.1) (hjm : j.1 < m - 1) (hxj : P.f j = x)
    (hdegC : (G.neighborFinset x ∩ C).card = 2)
    (hstart : 3 ≤ (G.neighborFinset (P.f 0) ∩ C).card) :
    CompCDS G C u := by
  have h1mem : P.f 1 ∈ G.neighborFinset (P.f 0) ∩ C := by
    rw [Finset.mem_inter, G.mem_neighborFinset]
    exact ⟨by convert P.adj ⟨0, by omega⟩ using 2 <;> exact Fin.ext (by simp; try omega), hcover 1⟩
  have hcard : 2 ≤ ((G.neighborFinset (P.f 0) ∩ C).erase (P.f 1)).card := by
    rw [Finset.card_erase_of_mem h1mem]
    omega
  obtain ⟨w1, hw1, w2, hw2, hw12⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < ((G.neighborFinset (P.f 0) ∩ C).erase (P.f 1)).card)
  have hw1e : w1 ∈ G.neighborFinset (P.f 0) ∧ w1 ∈ C ∧ w1 ≠ P.f 1 := by
    have h := Finset.mem_erase.mp hw1
    exact ⟨(Finset.mem_inter.mp h.2).1, (Finset.mem_inter.mp h.2).2, h.1⟩
  have hw2e : w2 ∈ G.neighborFinset (P.f 0) ∧ w2 ∈ C ∧ w2 ≠ P.f 1 := by
    have h := Finset.mem_erase.mp hw2
    exact ⟨(Finset.mem_inter.mp h.2).1, (Finset.mem_inter.mp h.2).2, h.1⟩
  rcases Classical.em (w1 = P.f ⟨m - 1, by omega⟩) with hw1last | hw1ne
  · -- w1 is the last vertex; use w2
    have hw2ne : w2 ≠ P.f ⟨m - 1, by omega⟩ := fun h => hw12 (hw1last.trans h.symm)
    obtain ⟨i, hi⟩ := hsurj w2 hw2e.2.1
    have h0i : G.Adj (P.f 0) (P.f i) := by
      have hw2N : G.Adj (P.f 0) w2 := (G.mem_neighborFinset (P.f 0) w2).mp hw2e.1
      simpa [hi] using hw2N
    have hi0 : i ≠ 0 := by
      intro h0
      have hloop : G.Adj (P.f 0) (P.f 0) := by
        simpa [hi, h0] using h0i
      exact G.loopless.irrefl (P.f 0) hloop
    have hi1 : i ≠ 1 := by
      intro h1
      have hw21 : w2 = P.f 1 := by rw [← hi, h1]
      exact hw2e.2.2 hw21
    have hilast : i ≠ ⟨m - 1, by omega⟩ := by
      intro hlast
      have hw2last : w2 = P.f ⟨m - 1, by omega⟩ := by rw [← hi, hlast]
      exact hw2ne hw2last
    have hij : i ≠ j := by
      intro hij'
      have h0x : G.Adj (P.f 0) (P.f j) := by simpa [hij'] using h0i
      exact (not_adj_start_of_x C m P x hcover j hj2 hjm hxj hdegC) h0x
    have hi0' : i.1 ≠ 0 := fun h => hi0 (Fin.ext h)
    have hi1' : i.1 ≠ 1 := fun h => hi1 (Fin.ext (by
      dsimp
      rw [Nat.mod_eq_of_lt (by omega)]
      exact h))
    have hilast' : i.1 ≠ m - 1 := fun h => hilast (Fin.ext h)
    have hi2 : 2 ≤ i.1 := by omega
    have him : i.1 < m - 1 := by omega
    exact case3_path_sub3a C u x m P hCcard huC hux hcover hsurj j i hj2 hjm hxj hi2 him hij h0i
  · -- use w1
    obtain ⟨i, hi⟩ := hsurj w1 hw1e.2.1
    have h0i : G.Adj (P.f 0) (P.f i) := by
      have hw1N : G.Adj (P.f 0) w1 := (G.mem_neighborFinset (P.f 0) w1).mp hw1e.1
      simpa [hi] using hw1N
    have hi0 : i ≠ 0 := by
      intro h0
      have hloop : G.Adj (P.f 0) (P.f 0) := by simpa [hi, h0] using h0i
      exact G.loopless.irrefl (P.f 0) hloop
    have hi1 : i ≠ 1 := by
      intro h1
      have hw11 : w1 = P.f 1 := by rw [← hi, h1]
      exact hw1e.2.2 hw11
    have hilast : i ≠ ⟨m - 1, by omega⟩ := by
      intro hlast
      have hw1last' : w1 = P.f ⟨m - 1, by omega⟩ := by rw [← hi, hlast]
      exact hw1ne hw1last'
    have hij : i ≠ j := by
      intro hij'
      have h0x : G.Adj (P.f 0) (P.f j) := by simpa [hij'] using h0i
      exact (not_adj_start_of_x C m P x hcover j hj2 hjm hxj hdegC) h0x
    have hi0' : i.1 ≠ 0 := fun h => hi0 (Fin.ext h)
    have hi1' : i.1 ≠ 1 := fun h => hi1 (Fin.ext (by
      dsimp
      rw [Nat.mod_eq_of_lt (by omega)]
      exact h))
    have hilast' : i.1 ≠ m - 1 := fun h => hilast (Fin.ext h)
    have hi2 : 2 ≤ i.1 := by omega
    have him : i.1 < m - 1 := by omega
    exact case3_path_sub3a C u x m P hCcard huC hux hcover hsurj j i hj2 hjm hxj hi2 him hij h0i

/-- Rotation of the index set: `t ↦ k.1 + t.1` taken modulo `m`. -/
noncomputable def rotateIdx (m : ℕ) (hm : 1 ≤ m) (k t : Fin ((m - 1) + 1)) :
    Fin ((m - 1) + 1) :=
  if h : k.1 + t.1 < m then ⟨k.1 + t.1, by omega⟩ else ⟨k.1 + t.1 - m, by omega⟩

lemma rotateIdx_lt {m : ℕ} (hm : 1 ≤ m) {k t : Fin ((m - 1) + 1)} (h : k.1 + t.1 < m) :
    rotateIdx m hm k t = ⟨k.1 + t.1, by omega⟩ := by
  unfold rotateIdx
  rw [dif_pos h]

lemma rotateIdx_ge {m : ℕ} (hm : 1 ≤ m) {k t : Fin ((m - 1) + 1)} (h : ¬ k.1 + t.1 < m) :
    rotateIdx m hm k t = ⟨k.1 + t.1 - m, by omega⟩ := by
  unfold rotateIdx
  rw [dif_neg h]

/-- Rotate a Hamiltonian cycle `P` so that vertex `P.f k` becomes the start. -/
noncomputable def rotatePathVec {G : SimpleGraph V} (m : ℕ) (P : PathVec G (m - 1))
    (k : Fin ((m - 1) + 1)) (hm : 1 ≤ m) (hcyc : G.Adj (P.f 0) (P.f ⟨m - 1, by omega⟩)) :
    PathVec G (m - 1) where
  f := fun t => P.f (rotateIdx m hm k t)
  inj := by
    intro t1 t2 h
    have ht1 : t1.1 < m := by have := t1.isLt; omega
    have ht2 : t2.1 < m := by have := t2.isLt; omega
    have hk : k.1 < m := by have := k.isLt; omega
    have h' : rotateIdx m hm k t1 = rotateIdx m hm k t2 := P.inj h
    apply Fin.ext
    by_cases c1 : k.1 + t1.1 < m
    · by_cases c2 : k.1 + t2.1 < m
      · rw [rotateIdx_lt hm c1, rotateIdx_lt hm c2] at h'
        have hv := congrArg Fin.val h'
        simp only [Fin.val_mk] at hv
        omega
      · rw [rotateIdx_lt hm c1, rotateIdx_ge hm c2] at h'
        have hv := congrArg Fin.val h'
        simp only [Fin.val_mk] at hv
        omega
    · by_cases c2 : k.1 + t2.1 < m
      · rw [rotateIdx_ge hm c1, rotateIdx_lt hm c2] at h'
        have hv := congrArg Fin.val h'
        simp only [Fin.val_mk] at hv
        omega
      · rw [rotateIdx_ge hm c1, rotateIdx_ge hm c2] at h'
        have hv := congrArg Fin.val h'
        simp only [Fin.val_mk] at hv
        omega
  adj := by
    show ∀ t : Fin (m - 1), G.Adj (P.f (rotateIdx m hm k t.castSucc)) (P.f (rotateIdx m hm k t.succ))
    intro t
    have ht : t.1 < m := by have := t.isLt; omega
    have hk : k.1 < m := by have := k.isLt; omega
    have hcs : t.castSucc.1 = t.1 := by simp
    have hsp : t.succ.1 = t.1 + 1 := by simp
    by_cases hc : k.1 + t.1 + 1 < m
    · have h1 : k.1 + t.1 < m := by omega
      have hadj : G.Adj (P.f ⟨k.1 + t.1, by omega⟩) (P.f ⟨k.1 + t.1 + 1, by omega⟩) := by
        convert P.adj ⟨k.1 + t.1, by omega⟩ using 2 <;>
          exact Fin.ext (by simp only [Fin.val_mk, Fin.val_castSucc, Fin.val_succ]; try omega)
      rw [rotateIdx_lt hm (by omega : k.1 + t.castSucc.1 < m),
        rotateIdx_lt hm (by omega : k.1 + t.succ.1 < m)]
      convert hadj using 2 <;> exact Fin.ext (by simp only [Fin.val_mk, Fin.val_castSucc, Fin.val_succ]; try omega)
    · by_cases heq : k.1 + t.1 + 1 = m
      · have h1 : k.1 + t.1 < m := by omega
        rw [rotateIdx_lt hm (by omega : k.1 + t.castSucc.1 < m),
          rotateIdx_ge hm (by omega : ¬ k.1 + t.succ.1 < m)]
        convert hcyc.symm using 2 <;> exact Fin.ext (by simp only [Fin.val_mk, Fin.val_castSucc, Fin.val_succ, Fin.val_zero]; try omega)
      · have h1 : ¬ k.1 + t.1 < m := by omega
        have h2 : ¬ k.1 + t.1 + 1 < m := by omega
        have hadj : G.Adj (P.f ⟨k.1 + t.1 - m, by omega⟩) (P.f ⟨k.1 + t.1 + 1 - m, by omega⟩) := by
          convert P.adj ⟨k.1 + t.1 - m, by omega⟩ using 2 <;> exact Fin.ext (by simp only [Fin.val_mk, Fin.val_castSucc, Fin.val_succ]; try omega)
        rw [rotateIdx_ge hm (by omega : ¬ k.1 + t.castSucc.1 < m),
          rotateIdx_ge hm (by omega : ¬ k.1 + t.succ.1 < m)]
        convert hadj using 2 <;> exact Fin.ext (by simp only [Fin.val_mk, Fin.val_castSucc, Fin.val_succ]; try omega)

/-- The rotated cycle still closes: `Q.f 0 ~ Q.f (m-1)`. -/
lemma rotatePathVec_cycle {G : SimpleGraph V} (m : ℕ) (P : PathVec G (m - 1))
    (k : Fin ((m - 1) + 1)) (hm : 1 ≤ m) (hcyc : G.Adj (P.f 0) (P.f ⟨m - 1, by omega⟩)) :
    G.Adj ((rotatePathVec m P k hm hcyc).f 0) ((rotatePathVec m P k hm hcyc).f ⟨m - 1, by omega⟩) := by
  have h0v : (0 : Fin ((m - 1) + 1)).1 = 0 := by simp
  show G.Adj (P.f (rotateIdx m hm k 0)) (P.f (rotateIdx m hm k ⟨m - 1, by omega⟩))
  by_cases hk0 : k.1 = 0
  · rw [rotateIdx_lt hm (by omega : k.1 + (0 : Fin ((m - 1) + 1)).1 < m),
      rotateIdx_lt hm (by omega : k.1 + (⟨m - 1, by omega⟩ : Fin ((m - 1) + 1)).1 < m)]
    convert hcyc using 2 <;> exact Fin.ext (by simp only [Fin.val_mk]; omega)
  · have hkpos : 1 ≤ k.1 := by
      have hk : k.1 < (m - 1) + 1 := k.isLt
      omega
    have hz0 : (0 : Fin ((m - 1) + 1)).1 = 0 := by simp
    have hvl : (⟨m - 1, by omega⟩ : Fin ((m - 1) + 1)).1 = m - 1 := rfl
    rw [rotateIdx_lt hm (by omega : k.1 + (0 : Fin ((m - 1) + 1)).1 < m),
      rotateIdx_ge hm (by omega : ¬ k.1 + (⟨m - 1, by omega⟩ : Fin ((m - 1) + 1)).1 < m)]
    have hadj : G.Adj (P.f k) (P.f ⟨k.1 - 1, by omega⟩) := by
      convert (P.adj ⟨k.1 - 1, by omega⟩).symm using 2 <;>
        exact Fin.ext (by simp only [Fin.val_mk, Fin.val_succ, Fin.val_castSucc]; try omega)
    convert hadj using 2 <;> exact Fin.ext (by simp only [Fin.val_mk]; omega)

/-- **3c**: Hamiltonian cycle `P.f 0 ~ P.f (m-1)` — Shortcut or rotate and apply 3b. -/
lemma case3_path_sub3c {G : SimpleGraph V} [DecidableRel G.Adj]
    (C : Finset V) (u x : V) (m : ℕ) (P : PathVec G (m - 1))
    (hCcard : m = C.card) (huC : u ∉ C) (hux : G.Adj u x)
    (hcover : ∀ k : Fin ((m - 1) + 1), P.f k ∈ C) (hsurj : ∀ v ∈ C, ∃ k, P.f k = v)
    (j : Fin ((m - 1) + 1)) (hj2 : 2 ≤ j.1) (hjm : j.1 < m - 1) (hxj : P.f j = x)
    (hdegC : (G.neighborFinset x ∩ C).card = 2)
    (hcyc : G.Adj (P.f 0) (P.f ⟨m - 1, by omega⟩))
    (hdegmin : ∀ v ∈ C, ¬ G.Adj u v → 3 ≤ (G.neighborFinset v ∩ C).card) :
    CompCDS G C u := by
  by_cases hshort : ∀ v ∈ C, v ∉ G.neighborFinset u → v = x ∨ G.Adj x v
  · have hCcard4 : 4 ≤ C.card := by rw [← hCcard]; omega
    exact case3_shortcut_singleton C u x hCcard4 huC hux (by rw [← hxj]; exact hcover j) hshort
  · push_neg at hshort
    obtain ⟨r, hrC, hruN, hrx, hrxN⟩ := hshort
    obtain ⟨k, hk⟩ := hsurj r hrC
    have hdeg_r : 3 ≤ (G.neighborFinset r ∩ C).card :=
      hdegmin r hrC (by intro hru; exact hruN ((G.mem_neighborFinset u r).mpr hru))
    let Q := rotatePathVec m P k (by omega) hcyc
    have hQcover : ∀ t : Fin ((m - 1) + 1), Q.f t ∈ C := fun t =>
      hcover (rotateIdx m (by omega) k t)
    have hQsurj : ∀ v ∈ C, ∃ t, Q.f t = v := by
      intro v hvC
      obtain ⟨s, hs⟩ := hsurj v hvC
      by_cases hle : k.1 ≤ s.1
      · refine ⟨⟨s.1 - k.1, by omega⟩, ?_⟩
        have hklt : k.1 + (s.1 - k.1) < m := by omega
        show P.f (rotateIdx m (by omega) k ⟨s.1 - k.1, by omega⟩) = v
        rw [rotateIdx_lt (by omega) (by dsimp; omega)]
        convert hs using 2 <;> exact Fin.ext (by dsimp; try omega)
      · refine ⟨⟨s.1 + m - k.1, by omega⟩, ?_⟩
        have hkge : ¬ k.1 + (s.1 + m - k.1) < m := by omega
        show P.f (rotateIdx m (by omega) k ⟨s.1 + m - k.1, by omega⟩) = v
        rw [rotateIdx_ge (by omega) (by dsimp; omega)]
        convert hs using 2 <;> exact Fin.ext (by dsimp; try omega)
    -- Q.f 0 = r, and r ∉ N(u)
    have hQ0r : Q.f 0 = r := by
      show P.f (rotateIdx m (by omega) k (0 : Fin ((m - 1) + 1))) = r
      rw [rotateIdx_lt (by omega) (by dsimp; have := k.isLt; omega)]
      convert hk using 2 <;> exact Fin.ext (by dsimp; try omega)
    have hstart : 3 ≤ (G.neighborFinset (Q.f 0) ∩ C).card := by
      rw [hQ0r]; exact hdeg_r
    have hQcyc : G.Adj (Q.f 0) (Q.f ⟨m - 1, by omega⟩) := rotatePathVec_cycle m P k (by omega) hcyc
    have hQadj1 : G.Adj (Q.f 0) (Q.f 1) := by
      convert Q.adj ⟨0, by omega⟩ using 2 <;>
        exact Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < (m - 1) + 1)]; try omega)
    have hxC : x ∈ C := by rw [← hxj]; exact hcover j
    obtain ⟨j', hj'⟩ := hQsurj x hxC
    have hj'0 : j' ≠ 0 := by
      intro h0
      have : r = x := by
        calc r = Q.f 0 := hQ0r.symm
          _ = Q.f j' := by rw [h0]
          _ = x := hj'
      exact hrx this
    have hj'1 : j' ≠ 1 := by
      intro h1
      have hAdj : G.Adj r x := by
        have hAdj' : G.Adj (Q.f 0) (Q.f j') := h1.symm ▸ hQadj1
        rw [hQ0r, hj'] at hAdj'
        exact hAdj'
      exact hrxN hAdj.symm
    have hj'last : j' ≠ ⟨m - 1, by omega⟩ := by
      intro hlast
      have hAdj : G.Adj r x := by
        have hAdj' : G.Adj (Q.f 0) (Q.f j') := hlast.symm ▸ hQcyc
        rw [hQ0r, hj'] at hAdj'
        exact hAdj'
      exact hrxN hAdj.symm
    have hj'0' : j'.1 ≠ 0 := fun h => hj'0 (Fin.ext h)
    have hj'1' : j'.1 ≠ 1 := fun h => hj'1 (Fin.ext (by
      dsimp
      rw [Nat.mod_eq_of_lt (by omega)]
      exact h))
    have hj'last' : j'.1 ≠ m - 1 := fun h => hj'last (Fin.ext h)
    have hj'2 : 2 ≤ j'.1 := by omega
    have hj'm : j'.1 < m - 1 := by omega
    exact case3_path_sub3b C u x m Q hCcard huC hux hQcover hQsurj j' hj'2 hj'm hj' hdegC hstart

/-- **Case 3 close**: every Hamiltonian path `P` of `C` yields `CompCDS G C u`. -/
lemma case3_path_close {G : SimpleGraph V} [DecidableRel G.Adj]
    (C : Finset V) (u x : V) (m : ℕ) (P : PathVec G (m - 1))
    (hCcard : m = C.card) (huC : u ∉ C) (hux : G.Adj u x)
    (hcover : ∀ k : Fin ((m - 1) + 1), P.f k ∈ C) (hsurj : ∀ v ∈ C, ∃ k, P.f k = v)
    (j : Fin ((m - 1) + 1)) (hj2 : 2 ≤ j.1) (hjm : j.1 < m - 1) (hxj : P.f j = x)
    (hdegC : (G.neighborFinset x ∩ C).card = 2)
    (hdeg2 : ∀ v ∈ C, G.Adj u v → (G.neighborFinset v ∩ C).card = 2)
    (hdegmin : ∀ v ∈ C, ¬ G.Adj u v → 3 ≤ (G.neighborFinset v ∩ C).card) :
    CompCDS G C u := by
  by_cases hN0 : G.Adj u (P.f 0)
  · by_cases hcyc : G.Adj (P.f 0) (P.f ⟨m - 1, by omega⟩)
    · exact case3_path_sub3c C u x m P hCcard huC hux hcover hsurj j hj2 hjm hxj hdegC hcyc hdegmin
    · -- 3a: deg_C(P.f 0) = 2, the second neighbour is P.f i with 2 ≤ i < m - 1
      have hdeg0 : (G.neighborFinset (P.f 0) ∩ C).card = 2 := hdeg2 (P.f 0) (hcover ⟨0, by omega⟩) hN0
      have h1mem : P.f 1 ∈ G.neighborFinset (P.f 0) ∩ C := by
        rw [Finset.mem_inter, G.mem_neighborFinset]
        exact ⟨by convert P.adj ⟨0, by omega⟩ using 2 <;> exact Fin.ext (by simp; try omega), hcover 1⟩
      have hcard : 1 ≤ ((G.neighborFinset (P.f 0) ∩ C).erase (P.f 1)).card := by
        rw [Finset.card_erase_of_mem h1mem, hdeg0]
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset (P.f 0) ∩ C).erase (P.f 1)).card)
      have hwe : w ∈ G.neighborFinset (P.f 0) ∧ w ∈ C ∧ w ≠ P.f 1 := by
        have h := Finset.mem_erase.mp hw
        exact ⟨(Finset.mem_inter.mp h.2).1, (Finset.mem_inter.mp h.2).2, h.1⟩
      have hwlast : w ≠ P.f ⟨m - 1, by omega⟩ := by
        intro hlast
        have h0last : G.Adj (P.f 0) (P.f ⟨m - 1, by omega⟩) := by
          simpa [hlast] using (G.mem_neighborFinset (P.f 0) w).mp hwe.1
        exact hcyc h0last
      obtain ⟨i, hi⟩ := hsurj w hwe.2.1
      have h0i : G.Adj (P.f 0) (P.f i) := by
        simpa [hi] using (G.mem_neighborFinset (P.f 0) w).mp hwe.1
      have hi0 : i ≠ 0 := by
        intro h0
        have hloop : G.Adj (P.f 0) (P.f 0) := by simpa [hi, h0] using h0i
        exact G.loopless.irrefl (P.f 0) hloop
      have hi1 : i ≠ 1 := by
        intro h1
        have hw1 : w = P.f 1 := by rw [← hi, h1]
        exact hwe.2.2 hw1
      have hilast : i ≠ ⟨m - 1, by omega⟩ := by
        intro hlast
        have hwlast' : w = P.f ⟨m - 1, by omega⟩ := by rw [← hi, hlast]
        exact hwlast hwlast'
      have hij : i ≠ j := by
        intro hij'
        have h0x : G.Adj (P.f 0) (P.f j) := by simpa [hij'] using h0i
        exact (not_adj_start_of_x C m P x hcover j hj2 hjm hxj hdegC) h0x
      have hi0' : i.1 ≠ 0 := fun h => hi0 (Fin.ext h)
      have hi1' : i.1 ≠ 1 := fun h => hi1 (Fin.ext (by
        dsimp
        rw [Nat.mod_eq_of_lt (by omega)]
        exact h))
      have hilast' : i.1 ≠ m - 1 := fun h => hilast (Fin.ext h)
      have hi2 : 2 ≤ i.1 := by omega
      have him : i.1 < m - 1 := by omega
      exact case3_path_sub3a C u x m P hCcard huC hux hcover hsurj j i hj2 hjm hxj hi2 him hij h0i
  · -- P.f 0 ∉ N(u): 3b
    exact case3_path_sub3b C u x m P hCcard huC hux hcover hsurj j hj2 hjm hxj hdegC
      (hdegmin (P.f 0) (hcover ⟨0, by omega⟩) hN0)

end WOWII190
