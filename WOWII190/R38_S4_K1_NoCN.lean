
import WOWII190.R38_S4_K1_Core
import WOWII190.R38_S4_K1_NotUZ4
import WOWII190.R38_S4_FiberDelta
import WOWII190.DelZ_S4_11to16_NonTough
import WOWII190.OreTraceable
import WOWII190.DelZ_OneTough_K1

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Arithmetic cell eliminator**: under the 16 negated cells the ordered fibre pair
(a, b) (with , b >= 3, 11 <= a + b + 2 <= 16) can only be one of the 23 open
cells; hence any predicate P holding on those 23 cells holds at (a, b). -/
lemma delZ_s4_k1_noCN_cell_elim (a b : ℕ)
    (ha : 3 <= a) (hb : 3 <= b)
    (hlo : 11 <= a + b + 2) (hhi : a + b + 2 <= 16)
    (h36 : ¬ (a = 3 ∧ b = 6)) (h63 : ¬ (a = 6 ∧ b = 3))
    (h45 : ¬ (a = 4 ∧ b = 5)) (h54 : ¬ (a = 5 ∧ b = 4))
    (h46 : ¬ (a = 4 ∧ b = 6)) (h64 : ¬ (a = 6 ∧ b = 4))
    (h37 : ¬ (a = 3 ∧ b = 7)) (h73 : ¬ (a = 7 ∧ b = 3))
    (h38 : ¬ (a = 3 ∧ b = 8)) (h83 : ¬ (a = 8 ∧ b = 3))
    (h39 : ¬ (a = 3 ∧ b = 9)) (h93 : ¬ (a = 9 ∧ b = 3))
    (h310 : ¬ (a = 3 ∧ b = 10)) (h103 : ¬ (a = 10 ∧ b = 3))
    (h311 : ¬ (a = 3 ∧ b = 11)) (h113 : ¬ (a = 11 ∧ b = 3))
    (P : ℕ → ℕ → Prop)
    (h55 : P 5 5)
    (h47 : P 4 7) (h74 : P 7 4)
    (h48 : P 4 8) (h84 : P 8 4)
    (h56 : P 5 6) (h65 : P 6 5)
    (h57 : P 5 7) (h75 : P 7 5)
    (h66 : P 6 6)
    (h49 : P 4 9) (h94 : P 9 4)
    (h58 : P 5 8) (h85 : P 8 5)
    (h67 : P 6 7) (h76 : P 7 6)
    (h410 : P 4 10) (h104 : P 10 4)
    (h59 : P 5 9) (h95 : P 9 5)
    (h68 : P 6 8) (h86 : P 8 6)
    (h77 : P 7 7) :
    P a b := by
  have hs : a + b = 9 ∨ a + b = 10 ∨ a + b = 11 ∨ a + b = 12 ∨ a + b = 13 ∨ a + b = 14 := by
    omega
  rcases hs with h | h | h | h | h | h
  · exfalso; clear h37 h73 h38 h83 h39 h93 h310 h103 h311 h113 h46 h64; omega
  · have e : a = 5 ∧ b = 5 := by
      clear h36 h63 h45 h54 h38 h83 h39 h93 h310 h103 h311 h113; omega
    rw [e.1, e.2]; exact h55
  · have ha' : a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by
      clear h36 h63 h45 h54 h46 h64 h37 h73 h39 h93 h310 h103 h311 h113; omega
    rcases ha' with rfl | rfl | rfl | rfl
    · have : b = 7 := by omega
      rw [this]; exact h47
    · have : b = 6 := by omega
      rw [this]; exact h56
    · have : b = 5 := by omega
      rw [this]; exact h65
    · have : b = 4 := by omega
      rw [this]; exact h74
  · have ha' : a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 := by
      clear h36 h63 h45 h54 h46 h64 h37 h73 h38 h83 h310 h103 h311 h113; omega
    rcases ha' with rfl | rfl | rfl | rfl | rfl
    · have : b = 8 := by omega
      rw [this]; exact h48
    · have : b = 7 := by omega
      rw [this]; exact h57
    · have : b = 6 := by omega
      rw [this]; exact h66
    · have : b = 5 := by omega
      rw [this]; exact h75
    · have : b = 4 := by omega
      rw [this]; exact h84
  · have ha' : a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 := by
      clear h36 h63 h45 h54 h46 h64 h37 h73 h38 h83 h39 h93 h311 h113; omega
    rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl
    · have : b = 9 := by omega
      rw [this]; exact h49
    · have : b = 8 := by omega
      rw [this]; exact h58
    · have : b = 7 := by omega
      rw [this]; exact h67
    · have : b = 6 := by omega
      rw [this]; exact h76
    · have : b = 5 := by omega
      rw [this]; exact h85
    · have : b = 4 := by omega
      rw [this]; exact h94
  · have ha' : a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 := by
      clear h36 h63 h45 h54 h46 h64 h37 h73 h38 h83 h39 h93 h310 h103; omega
    rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have : b = 10 := by omega
      rw [this]; exact h410
    · have : b = 9 := by omega
      rw [this]; exact h59
    · have : b = 8 := by omega
      rw [this]; exact h68
    · have : b = 7 := by omega
      rw [this]; exact h77
    · have : b = 6 := by omega
      rw [this]; exact h86
    · have : b = 5 := by omega
      rw [this]; exact h95
    · have : b = 4 := by omega
      rw [this]; exact h104


/-- `¬hcn` with `|F0| ≥ 5`, `|F1| ≥ 4`: no common neighbour of `u` and `z` lies in
fibre `0`. -/
lemma delZ_s4_k1_noCN_fibre0 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z u : V) (S : Finset V) (hSu : S = {u})
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 2)
    (hnocn : ¬ (∀ u : V, S = {u} → ∃ (a : V) (ha : a ≠ z ∧ a ∉ S), G.Adj a u ∧ G.Adj a z ∧
      5 ≤ (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = f ⟨a, ha⟩)).card ∧
      4 ≤ (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ ≠ f ⟨a, ha⟩)).card))
    (h0 : 5 ≤ (delZ_s4_cutFiber z S f (0 : Fin 2)).card)
    (h1 : 4 ≤ (delZ_s4_cutFiber z S f (1 : Fin 2)).card) :
    ∀ v ∈ delZ_s4_cutFiber z S f (0 : Fin 2), ¬ (G.Adj v u ∧ G.Adj v z) := by
  intro v hv hcon
  have hvz : v ≠ z := fun h => delZ_s4_cutFiber_not_mem_z z S f (0 : Fin 2) (h ▸ hv)
  have hvS : v ∉ S := fun h =>
    Finset.disjoint_left.mp (delZ_s4_cutFiber_disjoint_S z S f (0 : Fin 2)) hv h
  have ha : v ≠ z ∧ v ∉ S := ⟨hvz, hvS⟩
  have hfv : f ⟨v, ha⟩ = 0 := by
    obtain ⟨h0', hf0⟩ := (Finset.mem_filter.mp hv).2
    have heq : (⟨v, ha⟩ : {w : V // w ≠ z ∧ w ∉ S}) = ⟨v, h0'⟩ := rfl
    rw [heq]; exact hf0
  apply hnocn
  intro u' hu'
  have hu'u : u' = u := by
    have h1' : u' ∈ S := hu' ▸ Finset.mem_singleton_self u'
    rw [hSu, Finset.mem_singleton] at h1'; exact h1'
  subst hu'u
  refine ⟨v, ha, hcon.1, hcon.2, ?_, ?_⟩
  · have heq : (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = f ⟨v, ha⟩))
        = delZ_s4_cutFiber z S f (0 : Fin 2) := by
      simp only [delZ_s4_cutFiber, hfv]
    rw [heq]; exact h0
  · have hiff : ∀ t c d : Fin 2, c ≠ d → (t ≠ c ↔ t = d) := by decide
    have heq : (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ ≠ f ⟨v, ha⟩))
        = delZ_s4_cutFiber z S f (1 : Fin 2) := by
      simp only [delZ_s4_cutFiber, hfv]
      congr 1
      funext w
      exact propext ⟨fun ⟨h, hh⟩ => ⟨h, (hiff _ 0 1 (by decide)).mp hh⟩,
        fun ⟨h, hh⟩ => ⟨h, (hiff _ 0 1 (by decide)).mpr hh⟩⟩
    rw [heq]; exact h1

/-- `¬hcn` with `|F1| ≥ 5`, `|F0| ≥ 4`: no common neighbour of `u` and `z` lies in
fibre `1`. -/
lemma delZ_s4_k1_noCN_fibre1 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z u : V) (S : Finset V) (hSu : S = {u})
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 2)
    (hnocn : ¬ (∀ u : V, S = {u} → ∃ (a : V) (ha : a ≠ z ∧ a ∉ S), G.Adj a u ∧ G.Adj a z ∧
      5 ≤ (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = f ⟨a, ha⟩)).card ∧
      4 ≤ (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ ≠ f ⟨a, ha⟩)).card))
    (h1 : 5 ≤ (delZ_s4_cutFiber z S f (1 : Fin 2)).card)
    (h0 : 4 ≤ (delZ_s4_cutFiber z S f (0 : Fin 2)).card) :
    ∀ v ∈ delZ_s4_cutFiber z S f (1 : Fin 2), ¬ (G.Adj v u ∧ G.Adj v z) := by
  intro v hv hcon
  have hvz : v ≠ z := fun h => delZ_s4_cutFiber_not_mem_z z S f (1 : Fin 2) (h ▸ hv)
  have hvS : v ∉ S := fun h =>
    Finset.disjoint_left.mp (delZ_s4_cutFiber_disjoint_S z S f (1 : Fin 2)) hv h
  have ha : v ≠ z ∧ v ∉ S := ⟨hvz, hvS⟩
  have hfv : f ⟨v, ha⟩ = 1 := by
    obtain ⟨h0', hf0⟩ := (Finset.mem_filter.mp hv).2
    have heq : (⟨v, ha⟩ : {w : V // w ≠ z ∧ w ∉ S}) = ⟨v, h0'⟩ := rfl
    rw [heq]; exact hf0
  apply hnocn
  intro u' hu'
  have hu'u : u' = u := by
    have h1' : u' ∈ S := hu' ▸ Finset.mem_singleton_self u'
    rw [hSu, Finset.mem_singleton] at h1'; exact h1'
  subst hu'u
  refine ⟨v, ha, hcon.1, hcon.2, ?_, ?_⟩
  · have heq : (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = f ⟨v, ha⟩))
        = delZ_s4_cutFiber z S f (1 : Fin 2) := by
      simp only [delZ_s4_cutFiber, hfv]
    rw [heq]; exact h1
  · have hiff : ∀ t c d : Fin 2, c ≠ d → (t ≠ c ↔ t = d) := by decide
    have heq : (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ ≠ f ⟨v, ha⟩))
        = delZ_s4_cutFiber z S f (0 : Fin 2) := by
      simp only [delZ_s4_cutFiber, hfv]
      congr 1
      funext w
      exact propext ⟨fun ⟨h, hh⟩ => ⟨h, (hiff _ 1 0 (by decide)).mp hh⟩,
        fun ⟨h, hh⟩ => ⟨h, (hiff _ 1 0 (by decide)).mpr hh⟩⟩
    rw [heq]; exact h0


/-! ### Proof-friendly helpers -/

lemma delZ_s4_k1_exists_other_mem (Y : Finset V) (h : 3 ≤ Y.card) (y : V) :
    ∃ y' ∈ Y, y' ≠ y := by
  by_contra hcon
  push_neg at hcon
  have hsub : Y ⊆ {y} := fun x hx => Finset.mem_singleton.mpr (hcon x hx)
  have := Finset.card_le_card hsub
  simp at this
  omega

/-- **Splice A**: `z → X-path → u → Y-path` gives a Hamiltonian path. -/
lemma delZ_s4_k1_splice_A (G : SimpleGraph V) [DecidableRel G.Adj]
    (u z xz xu yu : V) (X Y : Finset V)
    (hzX : z ∉ X) (huX : u ∉ X) (hzY : z ∉ Y) (huY : u ∉ Y)
    (huz : u ≠ z) (hdisj : Disjoint X Y) (hX1 : 1 ≤ X.card) (hY1 : 1 ≤ Y.card)
    (hcardV : X.card + Y.card + 2 = Fintype.card V)
    (PX : PathVec G (X.card - 1)) (hPX0 : PX.f 0 = xz)
    (hPXl : PX.f (Fin.last (X.card - 1)) = xu) (hPXm : ∀ i, PX.f i ∈ X)
    (PY : PathVec G (Y.card - 1)) (hPY0 : PY.f 0 = yu) (hPYm : ∀ i, PY.f i ∈ Y)
    (hzx : G.Adj z xz) (hxu : G.Adj xu u) (hyu : G.Adj u yu) :
    IsTraceable G := by
  classical
  have hznot : ∀ i, PX.f i ≠ z := fun i h => hzX (h ▸ hPXm i)
  have hzx' : G.Adj z (PX.f 0) := by rw [hPX0]; exact hzx
  let Q1 : PathVec G (X.card - 1 + 1) := PX.consHead z hznot hzx'
  have hQ1mem : ∀ i, Q1.f i ∈ insert z X := by
    intro i
    by_cases hi : i.1 = 0
    · have hval : Q1.f i = z := by
        dsimp only [Q1]; unfold PathVec.consHead; dsimp only; rw [dif_pos hi]
      rw [hval]; exact Finset.mem_insert_self z X
    · have hval : Q1.f i = PX.f ⟨i.1 - 1, by omega⟩ := by
        dsimp only [Q1]; unfold PathVec.consHead; dsimp only; rw [dif_neg hi]
      rw [hval]; exact Finset.mem_insert_of_mem (hPXm _)
  have hQ1last : Q1.f (Fin.last (X.card - 1 + 1)) = xu := by
    have hne : (Fin.last (X.card - 1 + 1)).1 ≠ 0 := by simp only [Fin.last]; omega
    have hval : Q1.f (Fin.last (X.card - 1 + 1))
        = PX.f ⟨(Fin.last (X.card - 1 + 1)).1 - 1, by omega⟩ := by
      dsimp only [Q1]; unfold PathVec.consHead; dsimp only; rw [dif_neg hne]
    rw [hval]
    have hidx : (⟨(Fin.last (X.card - 1 + 1)).1 - 1, by omega⟩ : Fin (X.card - 1 + 1))
        = Fin.last (X.card - 1) := by
      apply Fin.ext; simp only [Fin.last]; omega
    rw [hidx]; exact hPXl
  have hu_notin : ∀ i, Q1.f i ≠ u := by
    intro i h
    have hmem := hQ1mem i
    rw [h] at hmem
    rcases Finset.mem_insert.mp hmem with hzu | hXu
    · exact huz hzu
    · exact huX hXu
  have hadj1 : G.Adj (Q1.f (Fin.last (X.card - 1 + 1))) u := by
    rw [hQ1last]; exact hxu
  let Q2 : PathVec G (X.card - 1 + 1 + 1) := Q1.snocTail u hu_notin hadj1
  have hQ2mem : ∀ i, Q2.f i ∈ insert u (insert z X) := by
    intro i
    by_cases hi : i.1 ≤ X.card - 1 + 1
    · have hval : Q2.f i = Q1.f ⟨i.1, by omega⟩ := by
        dsimp only [Q2]; unfold PathVec.snocTail; dsimp only; rw [dif_pos hi]
      rw [hval]; exact Finset.mem_insert_of_mem (hQ1mem _)
    · have hval : Q2.f i = u := by
        dsimp only [Q2]; unfold PathVec.snocTail; dsimp only; rw [dif_neg hi]
      rw [hval]; exact Finset.mem_insert_self u _
  have hQ2last : Q2.f (Fin.last (X.card - 1 + 1 + 1)) = u := by
    have hlt : ¬ (Fin.last (X.card - 1 + 1 + 1)).1 ≤ X.card - 1 + 1 := by
      simp only [Fin.last]; omega
    dsimp only [Q2]; unfold PathVec.snocTail; dsimp only; rw [dif_neg hlt]
  have hdisjY : ∀ i j, Q2.f i ≠ PY.f j := by
    intro i j h
    have hmem := hQ2mem i
    rw [h] at hmem
    have hy : PY.f j ∈ Y := hPYm j
    rcases Finset.mem_insert.mp hmem with h1 | h2
    · rw [h1] at hy; exact huY hy
    · rcases Finset.mem_insert.mp h2 with h3 | h4
      · rw [h3] at hy; exact hzY hy
      · exact Finset.disjoint_left.mp hdisj h4 hy
  have hadj2 : G.Adj (Q2.f (Fin.last (X.card - 1 + 1 + 1))) (PY.f 0) := by
    rw [hQ2last, hPY0]; exact hyu
  let Q3 : PathVec G ((X.card - 1 + 1 + 1) + 1 + (Y.card - 1)) :=
    Q2.appendEdge PY hdisjY hadj2
  refine isTraceable_of_pathVec_card G Q3 ?_
  omega

/-- **Splice B**: `Y-path → z → X-path → u` gives a Hamiltonian path. -/
lemma delZ_s4_k1_splice_B (G : SimpleGraph V) [DecidableRel G.Adj]
    (u z xz xu cc cc' : V) (X Y : Finset V)
    (huX : u ∉ X) (hzX : z ∉ X) (huY : u ∉ Y) (hzY : z ∉ Y)
    (huz : u ≠ z) (hdisj : Disjoint X Y) (hX1 : 1 ≤ X.card) (hY1 : 1 ≤ Y.card)
    (hcardV : X.card + Y.card + 2 = Fintype.card V)
    (PY : PathVec G (Y.card - 1)) (hPY0 : PY.f 0 = cc')
    (hPYl : PY.f (Fin.last (Y.card - 1)) = cc) (hPYm : ∀ i, PY.f i ∈ Y)
    (hzc : G.Adj cc z)
    (PX : PathVec G (X.card - 1)) (hPX0 : PX.f 0 = xz)
    (hPXl : PX.f (Fin.last (X.card - 1)) = xu) (hPXm : ∀ i, PX.f i ∈ X)
    (hzx : G.Adj z xz) (hxu : G.Adj xu u) :
    IsTraceable G := by
  classical
  have hznot : ∀ i, PY.f i ≠ z := fun i h => hzY (h ▸ hPYm i)
  have hadjz : G.Adj (PY.f (Fin.last (Y.card - 1))) z := by rw [hPYl]; exact hzc
  let A1 : PathVec G (Y.card - 1 + 1) := PY.snocTail z hznot hadjz
  have hA1mem : ∀ i, A1.f i ∈ insert z Y := by
    intro i
    by_cases hi : i.1 ≤ Y.card - 1
    · have hval : A1.f i = PY.f ⟨i.1, by omega⟩ := by
        dsimp only [A1]; unfold PathVec.snocTail; dsimp only; rw [dif_pos hi]
      rw [hval]; exact Finset.mem_insert_of_mem (hPYm _)
    · have hval : A1.f i = z := by
        dsimp only [A1]; unfold PathVec.snocTail; dsimp only; rw [dif_neg hi]
      rw [hval]; exact Finset.mem_insert_self z Y
  have hA1last : A1.f (Fin.last (Y.card - 1 + 1)) = z := by
    have hlt : ¬ (Fin.last (Y.card - 1 + 1)).1 ≤ Y.card - 1 := by
      simp only [Fin.last]; omega
    dsimp only [A1]; unfold PathVec.snocTail; dsimp only; rw [dif_neg hlt]
  have hdisjB : ∀ i j, A1.f i ≠ PX.f j := by
    intro i j h
    have hmem := hA1mem i
    rw [h] at hmem
    have hx : PX.f j ∈ X := hPXm j
    rcases Finset.mem_insert.mp hmem with h1 | h2
    · rw [h1] at hx; exact hzX hx
    · exact Finset.disjoint_left.mp hdisj hx h2
  have hadjB : G.Adj (A1.f (Fin.last (Y.card - 1 + 1))) (PX.f 0) := by
    rw [hA1last, hPX0]; exact hzx
  let B : PathVec G ((Y.card - 1 + 1) + 1 + (X.card - 1)) :=
    A1.appendEdge PX hdisjB hadjB
  have hBmem : ∀ i, B.f i ∈ insert z (Y ∪ X) := by
    intro i
    by_cases hi : i.1 ≤ Y.card - 1 + 1
    · have hval : B.f i = A1.f ⟨i.1, by omega⟩ := by
        dsimp only [B]; unfold PathVec.appendEdge; dsimp only; rw [dif_pos hi]
      rw [hval]
      have hm := hA1mem (⟨i.1, by omega⟩ : Fin ((Y.card - 1 + 1) + 1))
      rcases Finset.mem_insert.mp hm with h1 | h2
      · rw [h1]; exact Finset.mem_insert_self z (Y ∪ X)
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left X h2)
    · have hval : B.f i = PX.f ⟨i.1 - (Y.card - 1 + 1 + 1), by omega⟩ := by
        dsimp only [B]; unfold PathVec.appendEdge; dsimp only; rw [dif_neg hi]
      rw [hval]
      exact Finset.mem_insert_of_mem (Finset.mem_union_right Y (hPXm _))
  have hBlast : B.f (Fin.last ((Y.card - 1 + 1) + 1 + (X.card - 1))) = xu := by
    have hgt : ¬ (Fin.last ((Y.card - 1 + 1) + 1 + (X.card - 1))).1 ≤ Y.card - 1 + 1 := by
      simp only [Fin.last]; omega
    have hval : B.f (Fin.last ((Y.card - 1 + 1) + 1 + (X.card - 1)))
        = PX.f ⟨(Fin.last ((Y.card - 1 + 1) + 1 + (X.card - 1))).1 - (Y.card - 1 + 1 + 1),
            by omega⟩ := by
      dsimp only [B]; unfold PathVec.appendEdge; dsimp only; rw [dif_neg hgt]
    rw [hval]
    have hidx : (⟨(Fin.last ((Y.card - 1 + 1) + 1 + (X.card - 1))).1 - (Y.card - 1 + 1 + 1),
          by omega⟩ : Fin (X.card - 1 + 1)) = Fin.last (X.card - 1) := by
      apply Fin.ext; simp only [Fin.last]; omega
    rw [hidx]; exact hPXl
  have hu_notin : ∀ i, B.f i ≠ u := by
    intro i h
    have hmem := hBmem i
    rw [h] at hmem
    rcases Finset.mem_insert.mp hmem with h1 | h2
    · exact huz h1
    · rcases Finset.mem_union.mp h2 with h3 | h3
      · exact huY h3
      · exact huX h3
  have hadjC : G.Adj (B.f (Fin.last ((Y.card - 1 + 1) + 1 + (X.card - 1)))) u := by
    rw [hBlast]; exact hxu
  let C : PathVec G (((Y.card - 1 + 1) + 1 + (X.card - 1)) + 1) :=
    B.snocTail u hu_notin hadjC
  refine isTraceable_of_pathVec_card G C ?_
  omega


/-- **Rich-fibre splice**: `X` has both a `u`-neighbour and a `z`-neighbour; `Y` has an
anchor; both fibres satisfy the Ore condition.  Then `G` is traceable. -/
lemma delZ_s4_k1_rich_splice (G : SimpleGraph V) [DecidableRel G.Adj]
    (u z : V) (huz : u ≠ z)
    (X Y : Finset V)
    (hzX : z ∉ X) (huX : u ∉ X) (hzY : z ∉ Y) (huY : u ∉ Y)
    (hdisj : Disjoint X Y)
    (hX3 : 3 ≤ X.card) (hY3 : 3 ≤ Y.card)
    (hcardV : X.card + Y.card + 2 = Fintype.card V)
    (hUX : (G.neighborFinset u ∩ X).Nonempty)
    (hZX : (G.neighborFinset z ∩ X).Nonempty)
    (hYanc : (G.neighborFinset u ∩ Y).Nonempty ∨ (G.neighborFinset z ∩ Y).Nonempty)
    (hdisjUZx : Disjoint (G.neighborFinset u ∩ X) (G.neighborFinset z ∩ X))
    (horeX : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → ¬ G.Adj a b →
      X.card + 1 ≤ (G.neighborFinset a ∩ X).card + (G.neighborFinset b ∩ X).card)
    (horeY : ∀ a ∈ Y, ∀ b ∈ Y, a ≠ b → ¬ G.Adj a b →
      Y.card + 1 ≤ (G.neighborFinset a ∩ Y).card + (G.neighborFinset b ∩ Y).card) :
    IsTraceable G := by
  classical
  obtain ⟨xz, hxz⟩ := hZX
  obtain ⟨xu, hxu⟩ := hUX
  have hxzX : xz ∈ X := (Finset.mem_inter.mp hxz).2
  have hxuX : xu ∈ X := (Finset.mem_inter.mp hxu).2
  have hzx : G.Adj z xz := (G.mem_neighborFinset z xz).mp (Finset.mem_inter.mp hxz).1
  have hux : G.Adj u xu := (G.mem_neighborFinset u xu).mp (Finset.mem_inter.mp hxu).1
  have hxz_ne_xu : xz ≠ xu := by
    intro h
    exact Finset.disjoint_left.mp hdisjUZx (h ▸ hxu) hxz
  obtain ⟨PX, hPX0, hPXl, hPXm⟩ :=
    hamPath_in_finset_of_ore G X hX3 horeX hxzX hxuX hxz_ne_xu
  have hX1 : 1 ≤ X.card := by omega
  have hY1 : 1 ≤ Y.card := by omega
  by_cases hUY : (G.neighborFinset u ∩ Y).Nonempty
  · obtain ⟨yu, hyu⟩ := hUY
    have hyuY : yu ∈ Y := (Finset.mem_inter.mp hyu).2
    have huyu : G.Adj u yu := (G.mem_neighborFinset u yu).mp (Finset.mem_inter.mp hyu).1
    obtain ⟨yend, hyendY, hyendne⟩ := delZ_s4_k1_exists_other_mem Y hY3 yu
    obtain ⟨PY, hPY0, hPYl, hPYm⟩ :=
      hamPath_in_finset_of_ore G Y hY3 horeY hyuY hyendY (Ne.symm hyendne)
    exact delZ_s4_k1_splice_A G u z xz xu yu X Y hzX huX hzY huY huz hdisj hX1 hY1 hcardV
      PX hPX0 hPXl hPXm PY hPY0 hPYm hzx hux.symm huyu
  · have hZY : (G.neighborFinset z ∩ Y).Nonempty := by
      rcases hYanc with h | h
      · exact absurd h hUY
      · exact h
    obtain ⟨cc, hcc⟩ := hZY
    have hccY : cc ∈ Y := (Finset.mem_inter.mp hcc).2
    have hzcc : G.Adj z cc := (G.mem_neighborFinset z cc).mp (Finset.mem_inter.mp hcc).1
    obtain ⟨cc', hcc'Y, hcc'ne⟩ := delZ_s4_k1_exists_other_mem Y hY3 cc
    obtain ⟨PY, hPY0, hPYl, hPYm⟩ :=
      hamPath_in_finset_of_ore G Y hY3 horeY hcc'Y hccY hcc'ne
    exact delZ_s4_k1_splice_B G u z xz xu cc cc' X Y huX hzX huY hzY huz hdisj hX1 hY1 hcardV
      PY hPY0 hPYl hPYm hzcc.symm PX hPX0 hPXl hPXm hzx hux.symm

/-- **Ore-fibre traceability criterion** for the `k = 1`, `u ≁ z`, common-neighbour-free
configuration: if `δ(G[X]) ≥ 3`-Ore holds on both fibres, `G` is traceable.
(Here `hnoCNX/hnoCNY` say no vertex of a fibre is adjacent to both `u` and `z`.) -/
theorem delZ_s4_k1_traceable_of_ore_fibres (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z u : V) (huz : u ≠ z) (hnotuz : ¬ G.Adj u z)
    (X Y : Finset V)
    (hzX : z ∉ X) (hzY : z ∉ Y) (huX : u ∉ X) (huY : u ∉ Y)
    (hdisj : Disjoint X Y)
    (hpart : ∀ v : V, v ≠ z → v ≠ u → v ∈ X ∨ v ∈ Y)
    (hnoXY : ∀ a' ∈ X, ∀ b' ∈ Y, ¬ G.Adj a' b')
    (hX3 : 3 ≤ X.card) (hY3 : 3 ≤ Y.card)
    (hcardV : X.card + Y.card + 2 = Fintype.card V)
    (hnoCNX : ∀ v ∈ X, ¬ (G.Adj v u ∧ G.Adj v z))
    (hnoCNY : ∀ v ∈ Y, ¬ (G.Adj v u ∧ G.Adj v z))
    (horeX : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → ¬ G.Adj a b →
      X.card + 1 ≤ (G.neighborFinset a ∩ X).card + (G.neighborFinset b ∩ X).card)
    (horeY : ∀ a ∈ Y, ∀ b ∈ Y, a ≠ b → ¬ G.Adj a b →
      Y.card + 1 ≤ (G.neighborFinset a ∩ Y).card + (G.neighborFinset b ∩ Y).card) :
    IsTraceable G := by
  classical
  have hclosedX : ∀ v ∈ X, ∀ w : V, G.Adj v w → w ∈ X ∨ w = u ∨ w = z := by
    intro v hv w hadj
    by_cases hwz : w = z
    · exact Or.inr (Or.inr hwz)
    by_cases hwu : w = u
    · exact Or.inr (Or.inl hwu)
    rcases hpart w hwz hwu with hwX | hwY
    · exact Or.inl hwX
    · exact absurd hadj (hnoXY v hv w hwY)
  have hclosedY : ∀ v ∈ Y, ∀ w : V, G.Adj v w → w ∈ Y ∨ w = u ∨ w = z := by
    intro v hv w hadj
    by_cases hwz : w = z
    · exact Or.inr (Or.inr hwz)
    by_cases hwu : w = u
    · exact Or.inr (Or.inl hwu)
    rcases hpart w hwz hwu with hwX | hwY
    · exact absurd hadj.symm (hnoXY w hwX v hv)
    · exact Or.inl hwY
  -- anchor nonemptiness from connectivity
  have hanchorX : (∃ v ∈ X, G.Adj u v) ∨ (∃ v ∈ X, G.Adj z v) := by
    obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨h1, h2⟩ := hcon
    push Not at h1 h2
    have hreach : ∀ {a b : V} (p : G.Walk a b), a ∈ X → b ∈ X := by
      intro a b p
      induction p with
      | nil => exact fun h => h
      | @cons a w b hadj rest ih =>
        intro ha
        apply ih
        rcases hclosedX a ha w hadj with hX | hwu | hwz
        · exact hX
        · exact absurd (hwu ▸ hadj.symm) (h1 a ha)
        · exact absurd (hwz ▸ hadj.symm) (h2 a ha)
    obtain ⟨p⟩ := hConn x0 u
    exact huX (hreach p hx0)
  have hanchorY : (∃ v ∈ Y, G.Adj u v) ∨ (∃ v ∈ Y, G.Adj z v) := by
    obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨h1, h2⟩ := hcon
    push Not at h1 h2
    have hreach : ∀ {a b : V} (a0 : G.Walk a b), a ∈ Y → b ∈ Y := by
      intro a b p
      induction p with
      | nil => exact fun h => h
      | @cons a w b hadj rest ih =>
        intro ha
        apply ih
        rcases hclosedY a ha w hadj with hY | hwu | hwz
        · exact hY
        · exact absurd (hwu ▸ hadj.symm) (h1 a ha)
        · exact absurd (hwz ▸ hadj.symm) (h2 a ha)
    obtain ⟨p⟩ := hConn x0 u
    exact huY (hreach p hx0)
  -- `u` and `z` have neighbours in the fibres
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
  have hu_XY : (∃ v ∈ X, G.Adj u v) ∨ (∃ v ∈ Y, G.Adj u v) := by
    obtain ⟨w, hw⟩ := hu_nbr
    have hwz : w ≠ z := by intro h; rw [h] at hw; exact hnotuz hw
    have hwu : w ≠ u := by intro h; exact G.loopless.irrefl u (h ▸ hw)
    rcases hpart w hwz hwu with hwX | hwY
    · exact Or.inl ⟨w, hwX, hw⟩
    · exact Or.inr ⟨w, hwY, hw⟩
  have hz_XY : (∃ v ∈ X, G.Adj z v) ∨ (∃ v ∈ Y, G.Adj z v) := by
    obtain ⟨w, hw⟩ := hz_nbr
    have hwz : w ≠ z := by intro h; rw [h] at hw; exact G.loopless.irrefl z hw
    have hwu : w ≠ u := by intro h; rw [h] at hw; exact hnotuz hw.symm
    rcases hpart w hwz hwu with hwX | hwY
    · exact Or.inl ⟨w, hwX, hw⟩
    · exact Or.inr ⟨w, hwY, hw⟩
  -- translate to the intersection sets
  have hUXne : (G.neighborFinset u ∩ X).Nonempty ↔ (∃ v ∈ X, G.Adj u v) := by
    constructor
    · rintro ⟨v, hv⟩
      exact ⟨v, (Finset.mem_inter.mp hv).2, (G.mem_neighborFinset u v).mp (Finset.mem_inter.mp hv).1⟩
    · rintro ⟨v, hvX, hv⟩
      exact ⟨v, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr hv, hvX⟩⟩
  have hZXne : (G.neighborFinset z ∩ X).Nonempty ↔ (∃ v ∈ X, G.Adj z v) := by
    constructor
    · rintro ⟨v, hv⟩
      exact ⟨v, (Finset.mem_inter.mp hv).2, (G.mem_neighborFinset z v).mp (Finset.mem_inter.mp hv).1⟩
    · rintro ⟨v, hvX, hv⟩
      exact ⟨v, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z v).mpr hv, hvX⟩⟩
  have hUYne : (G.neighborFinset u ∩ Y).Nonempty ↔ (∃ v ∈ Y, G.Adj u v) := by
    constructor
    · rintro ⟨v, hv⟩
      exact ⟨v, (Finset.mem_inter.mp hv).2, (G.mem_neighborFinset u v).mp (Finset.mem_inter.mp hv).1⟩
    · rintro ⟨v, hvY, hv⟩
      exact ⟨v, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr hv, hvY⟩⟩
  have hZYne : (G.neighborFinset z ∩ Y).Nonempty ↔ (∃ v ∈ Y, G.Adj z v) := by
    constructor
    · rintro ⟨v, hv⟩
      exact ⟨v, (Finset.mem_inter.mp hv).2, (G.mem_neighborFinset z v).mp (Finset.mem_inter.mp hv).1⟩
    · rintro ⟨v, hvY, hv⟩
      exact ⟨v, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z v).mpr hv, hvY⟩⟩
  have hdisjX : Disjoint (G.neighborFinset u ∩ X) (G.neighborFinset z ∩ X) := by
    rw [Finset.disjoint_left]
    intro v hvu hvz
    have h1 := (G.mem_neighborFinset u v).mp (Finset.mem_inter.mp hvu).1
    have h2 := (G.mem_neighborFinset z v).mp (Finset.mem_inter.mp hvz).1
    exact hnoCNX v (Finset.mem_inter.mp hvu).2 ⟨h1.symm, h2.symm⟩
  have hdisjY : Disjoint (G.neighborFinset u ∩ Y) (G.neighborFinset z ∩ Y) := by
    rw [Finset.disjoint_left]
    intro v hvu hvz
    have h1 := (G.mem_neighborFinset u v).mp (Finset.mem_inter.mp hvu).1
    have h2 := (G.mem_neighborFinset z v).mp (Finset.mem_inter.mp hvz).1
    exact hnoCNY v (Finset.mem_inter.mp hvu).2 ⟨h1.symm, h2.symm⟩
  by_cases hrichX : (G.neighborFinset u ∩ X).Nonempty ∧ (G.neighborFinset z ∩ X).Nonempty
  · have hYanc : (G.neighborFinset u ∩ Y).Nonempty ∨ (G.neighborFinset z ∩ Y).Nonempty := by
      rcases hanchorY with h | h
      · exact Or.inl (hUYne.mpr h)
      · exact Or.inr (hZYne.mpr h)
    exact delZ_s4_k1_rich_splice G u z huz X Y hzX huX hzY huY hdisj hX3 hY3 hcardV
      hrichX.1 hrichX.2 hYanc hdisjX horeX horeY
  · by_cases hrichY : (G.neighborFinset u ∩ Y).Nonempty ∧ (G.neighborFinset z ∩ Y).Nonempty
    · have hXanc : (G.neighborFinset u ∩ X).Nonempty ∨ (G.neighborFinset z ∩ X).Nonempty := by
        rcases hanchorX with h | h
        · exact Or.inl (hUXne.mpr h)
        · exact Or.inr (hZXne.mpr h)
      have hcardV' : Y.card + X.card + 2 = Fintype.card V := by omega
      have hpart' : ∀ v : V, v ≠ z → v ≠ u → v ∈ Y ∨ v ∈ X := by
        intro v h1 h2; rcases hpart v h1 h2 with h | h
        · exact Or.inr h
        · exact Or.inl h
      have hno' : ∀ a' ∈ Y, ∀ b' ∈ X, ¬ G.Adj a' b' := by
        intro a' ha' b' hb' hadj
        exact hnoXY b' hb' a' ha' hadj.symm
      exact delZ_s4_k1_rich_splice G u z huz Y X hzY huY hzX huX hdisj.symm hY3 hX3 hcardV'
        hrichY.1 hrichY.2 hXanc hdisjY horeY horeX
    · -- neither rich: each fibre is `u`-pure or `z`-pure; impossible
      exfalso
      have hUXe : ¬ (G.neighborFinset u ∩ X).Nonempty ∨ ¬ (G.neighborFinset z ∩ X).Nonempty := by
        by_contra h; push Not at h; exact hrichX ⟨h.1, h.2⟩
      have hUYe : ¬ (G.neighborFinset u ∩ Y).Nonempty ∨ ¬ (G.neighborFinset z ∩ Y).Nonempty := by
        by_contra h; push Not at h; exact hrichY ⟨h.1, h.2⟩
      rcases hUXe with hUX0 | hZX0
      · -- `UX` empty: X has no u-neighbours
        rcases hUYe with hUY0 | hZY0
        · -- both fibres have no u-neighbours: contradicts `u` having a neighbour
          rcases hu_XY with h | h
          · exact hUX0 (hUXne.mpr h)
          · exact hUY0 (hUYne.mpr h)
        · -- X: z-pure, Y: u-pure
          have hUX0' : ∀ v ∈ X, ¬ G.Adj u v := by
            intro v hv hadj; exact hUX0 (hUXne.mpr ⟨v, hv, hadj⟩)
          have hZY0' : ∀ v ∈ Y, ¬ G.Adj z v := by
            intro v hv hadj; exact hZY0 (hZYne.mpr ⟨v, hv, hadj⟩)
          let A : Finset V := insert u Y
          have hAclosed : ∀ a ∈ A, ∀ w, G.Adj a w → w ∈ A := by
            intro a ha w hadj
            rcases Finset.mem_insert.mp ha with hau | haY
            · have hadj' : G.Adj u w := hau ▸ hadj
              by_cases hwz : w = z
              · exfalso
                exact hnotuz (hwz ▸ hadj')
              by_cases hwu : w = u
              · rw [hwu]; exact Finset.mem_insert_self u Y
              rcases hpart w hwz hwu with hwX | hwY
              · exfalso
                exact hUX0' w hwX hadj'
              · exact Finset.mem_insert_of_mem hwY
            · rcases hclosedY a haY w hadj with hY | hwu | hwz
              · exact Finset.mem_insert_of_mem hY
              · rw [hwu]; exact Finset.mem_insert_self u Y
              · exfalso
                exact hZY0' a haY ((hwz ▸ hadj).symm)
          have hreach : ∀ {a b : V} (p : G.Walk a b), a ∈ A → b ∈ A := by
            intro a b p
            induction p with
            | nil => exact fun h => h
            | @cons a w b hadj rest ih =>
              intro ha
              exact ih (hAclosed a ha w hadj)
          obtain ⟨p⟩ := hConn u z
          have hzA : z ∈ A := hreach p (Finset.mem_insert_self u Y)
          rcases Finset.mem_insert.mp hzA with hzeq | hzY'
          · exact huz hzeq.symm
          · exact hzY hzY'
      · -- `ZX` empty: X has no z-neighbours
        rcases hUYe with hUY0 | hZY0
        · -- Y has no u-neighbours: symmetric argument (A = insert u X)
          have hZX0' : ∀ v ∈ X, ¬ G.Adj z v := by
            intro v hv hadj; exact hZX0 (hZXne.mpr ⟨v, hv, hadj⟩)
          have hUY0' : ∀ v ∈ Y, ¬ G.Adj u v := by
            intro v hv hadj; exact hUY0 (hUYne.mpr ⟨v, hv, hadj⟩)
          let A : Finset V := insert u X
          have hAclosed : ∀ a ∈ A, ∀ w, G.Adj a w → w ∈ A := by
            intro a ha w hadj
            rcases Finset.mem_insert.mp ha with hau | haX
            · have hadj' : G.Adj u w := hau ▸ hadj
              by_cases hwz : w = z
              · exfalso
                exact hnotuz (hwz ▸ hadj')
              by_cases hwu : w = u
              · rw [hwu]; exact Finset.mem_insert_self u X
              rcases hpart w hwz hwu with hwX | hwY
              · exact Finset.mem_insert_of_mem hwX
              · exfalso
                exact hUY0' w hwY hadj'
            · rcases hclosedX a haX w hadj with hX | hwu | hwz
              · exact Finset.mem_insert_of_mem hX
              · rw [hwu]; exact Finset.mem_insert_self u X
              · exfalso
                exact hZX0' a haX ((hwz ▸ hadj).symm)
          have hreach : ∀ {a b : V} (p : G.Walk a b), a ∈ A → b ∈ A := by
            intro a b p
            induction p with
            | nil => exact fun h => h
            | @cons a w b hadj rest ih =>
              intro ha
              exact ih (hAclosed a ha w hadj)
          obtain ⟨p⟩ := hConn u z
          have hzA : z ∈ A := hreach p (Finset.mem_insert_self u X)
          rcases Finset.mem_insert.mp hzA with hzeq | hzX'
          · exact huz hzeq.symm
          · exact hzX hzX'
        · -- both fibres have no z-neighbours: contradicts `z` having a neighbour
          rcases hz_XY with h | h
          · exact hZX0 (hZXne.mpr h)
          · exact hZY0 (hZYne.mpr h)

/-- **Cell `(5, 5)` of the `hE1_notuz_rest` residual is traceable** (`n = 12`, `k = 1`,
`u ≁ z`, common-neighbour-free).  Sockets `hE1_notuz_rest` on `(5, 5)`. -/
theorem delZ_s4_k1_traceable_55_proved {V : Type*} [Fintype V] [DecidableEq V]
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
    (h0 : (delZ_s4_cutFiber z S f (0 : Fin 2)).card = 5)
    (h1 : (delZ_s4_cutFiber z S f (1 : Fin 2)).card = 5) :
    IsTraceable G := by
  classical
  obtain ⟨u, huz_ne, hSu, hz0, hz1, hu0, hu1, hdisj, hpart, hcard, hno01, hC0_3, hC1_3,
    hC0_min, hC1_min⟩ := delZ_s4_k1_setup G z hrest S hzS hS1 f hf hno
  obtain ⟨hNz_sub, hNz_le3, hsp0, hsp1, hXint3, hYint3, hXint4, hYint4, hK0, hK1,
    hZex0, hZex1⟩ :=
    delZ_s4_k1_struct G z u huz_ne
      (Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = 0))
      (Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = 1))
      hz0 hz1 hu0 hu1 hdisj hpart hno01 hrest hdz hC0_min hC1_min
  have hnoCNX : ∀ v ∈ delZ_s4_cutFiber z S f (0 : Fin 2), ¬ (G.Adj v u ∧ G.Adj v z) :=
    delZ_s4_k1_noCN_fibre0 G z u S hSu f hnocn (by omega) (by omega)
  have hnoCNY : ∀ v ∈ delZ_s4_cutFiber z S f (1 : Fin 2), ¬ (G.Adj v u ∧ G.Adj v z) :=
    delZ_s4_k1_noCN_fibre1 G z u S hSu f hnocn (by omega) (by omega)
  have hpair : ({u, z} : Finset V).card = 2 := Finset.card_pair huz_ne
  have hC0int : ∀ v ∈ delZ_s4_cutFiber z S f (0 : Fin 2),
      3 ≤ (G.neighborFinset v ∩ delZ_s4_cutFiber z S f (0 : Fin 2)).card := by
    intro v hv
    have hvz : v ≠ z := fun h => delZ_s4_cutFiber_not_mem_z z S f (0 : Fin 2) (h ▸ hv)
    have hsp : (G.neighborFinset v ∩ delZ_s4_cutFiber z S f (0 : Fin 2)).card +
        (G.neighborFinset v ∩ ({u, z} : Finset V)).card = G.degree v := hsp0 v hv
    have hd := hrest v hvz
    have hle1 : (G.neighborFinset v ∩ ({u, z} : Finset V)).card ≤ 1 := by
      by_contra hcon
      have h2 : 2 ≤ (G.neighborFinset v ∩ ({u, z} : Finset V)).card := by omega
      have hsub : G.neighborFinset v ∩ ({u, z} : Finset V) ⊆ ({u, z} : Finset V) :=
        Finset.inter_subset_right
      have hle : (G.neighborFinset v ∩ ({u, z} : Finset V)).card ≤ 2 := by
        have := Finset.card_le_card hsub
        rw [hpair] at this
        exact this
      have heq : G.neighborFinset v ∩ ({u, z} : Finset V) = ({u, z} : Finset V) := by
        apply Finset.eq_of_subset_of_card_le hsub
        omega
      have hu_mem : u ∈ G.neighborFinset v ∩ ({u, z} : Finset V) := by
        rw [heq]; exact Finset.mem_insert_self u {z}
      have hz_mem : z ∈ G.neighborFinset v ∩ ({u, z} : Finset V) := by
        rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self z)
      have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp (Finset.mem_inter.mp hu_mem).1
      have hvz' : G.Adj v z := (G.mem_neighborFinset v z).mp (Finset.mem_inter.mp hz_mem).1
      exact hnoCNX v hv ⟨hvu, hvz'⟩
    omega
  have hC1int : ∀ v ∈ delZ_s4_cutFiber z S f (1 : Fin 2),
      3 ≤ (G.neighborFinset v ∩ delZ_s4_cutFiber z S f (1 : Fin 2)).card := by
    intro v hv
    have hvz : v ≠ z := fun h => delZ_s4_cutFiber_not_mem_z z S f (1 : Fin 2) (h ▸ hv)
    have hsp : (G.neighborFinset v ∩ delZ_s4_cutFiber z S f (1 : Fin 2)).card +
        (G.neighborFinset v ∩ ({u, z} : Finset V)).card = G.degree v := hsp1 v hv
    have hd := hrest v hvz
    have hle1 : (G.neighborFinset v ∩ ({u, z} : Finset V)).card ≤ 1 := by
      by_contra hcon
      have h2 : 2 ≤ (G.neighborFinset v ∩ ({u, z} : Finset V)).card := by omega
      have hsub : G.neighborFinset v ∩ ({u, z} : Finset V) ⊆ ({u, z} : Finset V) :=
        Finset.inter_subset_right
      have hle : (G.neighborFinset v ∩ ({u, z} : Finset V)).card ≤ 2 := by
        have := Finset.card_le_card hsub
        rw [hpair] at this
        exact this
      have heq : G.neighborFinset v ∩ ({u, z} : Finset V) = ({u, z} : Finset V) := by
        apply Finset.eq_of_subset_of_card_le hsub
        omega
      have hu_mem : u ∈ G.neighborFinset v ∩ ({u, z} : Finset V) := by
        rw [heq]; exact Finset.mem_insert_self u {z}
      have hz_mem : z ∈ G.neighborFinset v ∩ ({u, z} : Finset V) := by
        rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self z)
      have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp (Finset.mem_inter.mp hu_mem).1
      have hvz' : G.Adj v z := (G.mem_neighborFinset v z).mp (Finset.mem_inter.mp hz_mem).1
      exact hnoCNY v hv ⟨hvu, hvz'⟩
    omega
  have horeX : ∀ a ∈ delZ_s4_cutFiber z S f (0 : Fin 2),
      ∀ b ∈ delZ_s4_cutFiber z S f (0 : Fin 2), a ≠ b → ¬ G.Adj a b →
      (delZ_s4_cutFiber z S f (0 : Fin 2)).card + 1 ≤
        (G.neighborFinset a ∩ delZ_s4_cutFiber z S f (0 : Fin 2)).card +
        (G.neighborFinset b ∩ delZ_s4_cutFiber z S f (0 : Fin 2)).card := by
    intro a ha b hb _ _
    have := hC0int a ha
    have := hC0int b hb
    rw [h0]; omega
  have horeY : ∀ a ∈ delZ_s4_cutFiber z S f (1 : Fin 2),
      ∀ b ∈ delZ_s4_cutFiber z S f (1 : Fin 2), a ≠ b → ¬ G.Adj a b →
      (delZ_s4_cutFiber z S f (1 : Fin 2)).card + 1 ≤
        (G.neighborFinset a ∩ delZ_s4_cutFiber z S f (1 : Fin 2)).card +
        (G.neighborFinset b ∩ delZ_s4_cutFiber z S f (1 : Fin 2)).card := by
    intro a ha b hb _ _
    have := hC1int a ha
    have := hC1int b hb
    rw [h1]; omega
  exact delZ_s4_k1_traceable_of_ore_fibres G hConn z u huz_ne (hnotuz u hSu)
    (delZ_s4_cutFiber z S f (0 : Fin 2)) (delZ_s4_cutFiber z S f (1 : Fin 2))
    (delZ_s4_cutFiber_not_mem_z z S f (0 : Fin 2)) (delZ_s4_cutFiber_not_mem_z z S f (1 : Fin 2))
    hu0 hu1 hdisj hpart hno01 hC0_3 hC1_3 hcard hnoCNX hnoCNY horeX horeY

/-- **Residual reduction of `hE1_notuz_rest`**: the `k = 1`, `u ≁ z`, common-neighbour-free
residual statement follows from the `(5, 5)` cell theorem (proved here) plus the remaining
`22` ordered cells `(a, b)` (supplied as `hcell`). -/
theorem delZ_s4_k1_noCN_reduced (G : SimpleGraph V) [DecidableRel G.Adj]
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
    (hcell : ∀ (a b : ℕ),
      (a = 4 ∧ b = 7) ∨ (a = 7 ∧ b = 4) ∨ (a = 4 ∧ b = 8) ∨ (a = 8 ∧ b = 4) ∨
      (a = 5 ∧ b = 6) ∨ (a = 6 ∧ b = 5) ∨ (a = 5 ∧ b = 7) ∨ (a = 7 ∧ b = 5) ∨
      (a = 6 ∧ b = 6) ∨
      (a = 4 ∧ b = 9) ∨ (a = 9 ∧ b = 4) ∨ (a = 5 ∧ b = 8) ∨ (a = 8 ∧ b = 5) ∨
      (a = 6 ∧ b = 7) ∨ (a = 7 ∧ b = 6) ∨
      (a = 4 ∧ b = 10) ∨ (a = 10 ∧ b = 4) ∨ (a = 5 ∧ b = 9) ∨ (a = 9 ∧ b = 5) ∨
      (a = 6 ∧ b = 8) ∨ (a = 8 ∧ b = 6) ∨ (a = 7 ∧ b = 7) →
      (delZ_s4_cutFiber z S f (0 : Fin 2)).card = a →
      (delZ_s4_cutFiber z S f (1 : Fin 2)).card = b → IsTraceable G) :
    IsTraceable G := by
  classical
  obtain ⟨u, huz_ne, hSu, hz0, hz1, hu0, hu1, hdisj, hpart, hcard, hno01, hC0_3, hC1_3,
    hC0_min, hC1_min⟩ := delZ_s4_k1_setup G z hrest S hzS hS1 f hf hno
  have hsum : (delZ_s4_cutFiber z S f (0 : Fin 2)).card +
      (delZ_s4_cutFiber z S f (1 : Fin 2)).card + 2 = Fintype.card V := by
    have h := delZ_s4_cutFiber_sum_card z S f hzS
    rw [Fin.sum_univ_two] at h
    omega
  have h3a : 3 ≤ (delZ_s4_cutFiber z S f (0 : Fin 2)).card := hC0_3
  have h3b : 3 ≤ (delZ_s4_cutFiber z S f (1 : Fin 2)).card := hC1_3
  have hP := delZ_s4_k1_noCN_cell_elim
    (delZ_s4_cutFiber z S f (0 : Fin 2)).card (delZ_s4_cutFiber z S f (1 : Fin 2)).card
    h3a h3b (by omega) (by omega)
    h36 h63 h45 h54 h46 h64 h37 h73 h38 h83 h39 h93 h310 h103 h311 h113
    (fun a b => (delZ_s4_cutFiber z S f (0 : Fin 2)).card = a →
      (delZ_s4_cutFiber z S f (1 : Fin 2)).card = b → IsTraceable G)
    (fun e0 e1 => delZ_s4_k1_traceable_55_proved G hConn z hrest hdz hn S hzS hS1 hnotuz
      f hf hno hnocn e0 e1)
    (fun e0 e1 => hcell 4 7 (by decide) e0 e1)
    (fun e0 e1 => hcell 7 4 (by decide) e0 e1)
    (fun e0 e1 => hcell 4 8 (by decide) e0 e1)
    (fun e0 e1 => hcell 8 4 (by decide) e0 e1)
    (fun e0 e1 => hcell 5 6 (by decide) e0 e1)
    (fun e0 e1 => hcell 6 5 (by decide) e0 e1)
    (fun e0 e1 => hcell 5 7 (by decide) e0 e1)
    (fun e0 e1 => hcell 7 5 (by decide) e0 e1)
    (fun e0 e1 => hcell 6 6 (by decide) e0 e1)
    (fun e0 e1 => hcell 4 9 (by decide) e0 e1)
    (fun e0 e1 => hcell 9 4 (by decide) e0 e1)
    (fun e0 e1 => hcell 5 8 (by decide) e0 e1)
    (fun e0 e1 => hcell 8 5 (by decide) e0 e1)
    (fun e0 e1 => hcell 6 7 (by decide) e0 e1)
    (fun e0 e1 => hcell 7 6 (by decide) e0 e1)
    (fun e0 e1 => hcell 4 10 (by decide) e0 e1)
    (fun e0 e1 => hcell 10 4 (by decide) e0 e1)
    (fun e0 e1 => hcell 5 9 (by decide) e0 e1)
    (fun e0 e1 => hcell 9 5 (by decide) e0 e1)
    (fun e0 e1 => hcell 6 8 (by decide) e0 e1)
    (fun e0 e1 => hcell 8 6 (by decide) e0 e1)
    (fun e0 e1 => hcell 7 7 (by decide) e0 e1)
  exact hP rfl rfl

#print axioms WOWII190.delZ_s4_k1_noCN_reduced
#print axioms WOWII190.delZ_s4_k1_traceable_55_proved
#print axioms WOWII190.delZ_s4_k1_traceable_of_ore_fibres
#print axioms WOWII190.delZ_s4_k1_noCN_cell_elim
#print axioms WOWII190.delZ_s4_k1_noCN_fibre0

end WOWII190


