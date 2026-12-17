import WOWII190.Defs
import WOWII190.CaseS2
import WOWII190.DelZ_OneTough_Part1
import WOWII190.DelZ_SmallDelta_A1

/-!
# `R38_S3_TwinTri.lean` — `hTwin_tri` plug-in (twin-triangle config, `n = 12`)

Standalone discharge of the cut file's `hTwin_tri` plug-in (enriched + corrected with
`¬ IsTraceable G`).  See `STATUS_S7PLUS.md` §8 for the counterexample that forced the
`¬ IsTraceable` hypothesis.

Current contents (incremental green pieces):
- `HasHamPathFrom`: Hamilton path of a finset `C` starting at a fixed vertex.
- `W_cds_le3_of_deg_ge4`: if `W` (7 vertices) has `4 ≤ |N(w) ∩ W|` and all other
  `W`-vertices have `3 ≤ |N(v) ∩ W|`, then `W` has a connected dominating set of size
  `≤ 3` containing `w` (within the ambient `G`).
-/
namespace WOWII190
open SimpleGraph Finset Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A Hamilton path of `C` (vertices all in `C`) starting at `w`. -/
def HasHamPathFrom (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (w : V) : Prop :=
  ∃ P : PathVec G (C.card - 1), P.f 0 = w ∧
    (∀ i : Fin ((C.card - 1) + 1), P.f i ∈ C) ∧
    (∀ v ∈ C, ∃ i : Fin ((C.card - 1) + 1), P.f i = v)

private lemma mem_closedN_self (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    v ∈ closedN G v :=
  mem_insert_self v (G.neighborFinset v)

private lemma mem_closedN_of_adj (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (h : G.Adj u v) : u ∈ closedN G v :=
  mem_insert_of_mem ((G.mem_neighborFinset v u).mpr h.symm)

private lemma closedN_mem_swap (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} :
    u ∈ closedN G v ↔ v ∈ closedN G u := by
  constructor
  · intro h
    rcases Finset.mem_insert.mp h with huv | huN
    · exact (huv ▸ mem_closedN_self G u)
    · exact mem_closedN_of_adj G ((G.mem_neighborFinset v u).mp huN)
  · intro h
    rcases Finset.mem_insert.mp h with hvu | hvN
    · exact (hvu ▸ mem_closedN_self G v)
    · exact mem_closedN_of_adj G ((G.mem_neighborFinset u v).mp hvN)

theorem W_cds_le3_of_deg_ge4 (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Finset V) (w : V) (hwW : w ∈ W)
    (hWcard : W.card = 7)
    (hdeg : 4 ≤ (G.neighborFinset w ∩ W).card)
    (hmin : ∀ v ∈ W, v ≠ w → 3 ≤ (G.neighborFinset v ∩ W).card) :
    ∃ D : Finset V, D ⊆ W ∧ w ∈ D ∧ D.card ≤ 3 ∧ IsConnectedSet G D ∧
      (∀ v ∈ W, ∃ u ∈ D, u ∈ closedN G v) := by
  classical
  let A : Finset V := G.neighborFinset w ∩ W
  let B : Finset V := (W.erase w) \ A
  have hA_ge4 : 4 ≤ A.card := by simpa [A] using hdeg
  have hw_notin_A : w ∉ A := by
    intro h
    exact G.loopless.irrefl w ((G.mem_neighborFinset w w).mp (mem_inter.mp h).1)
  have hA_sub_Werase : A ⊆ W.erase w := by
    intro x hx
    exact mem_erase.mpr ⟨fun h => hw_notin_A (h ▸ hx), (mem_inter.mp hx).2⟩
  have hpart : A ∪ B = W.erase w := by
    dsimp [B]
    exact union_sdiff_of_subset hA_sub_Werase
  have hdisj : Disjoint A B := by
    dsimp [B]
    exact disjoint_sdiff
  have hBcard : B.card = 6 - A.card := by
    have hsum := congrArg Finset.card hpart
    rw [card_union_of_disjoint hdisj, card_erase_of_mem hwW, hWcard] at hsum
    omega
  have hB_le2 : B.card ≤ 2 := by omega
  have hB_cases : B.card = 0 ∨ B.card = 1 ∨ B.card = 2 := by omega
  rcases hB_cases with hB0 | hB1 | hB2
  · -- B = ∅ : {w} dominates all of W
    refine ⟨{w}, ?_, by simp, by simp, isConnectedSet_singleton G w, ?_⟩
    · intro x hx; rw [mem_singleton.mp hx]; exact hwW
    · intro v hv
      refine ⟨w, mem_singleton_self w, ?_⟩
      by_cases hvw : v = w
      · rw [hvw]; exact mem_closedN_self G w
      · have hvWerase : v ∈ W.erase w := mem_erase.mpr ⟨hvw, hv⟩
        have hBempty : B = ∅ := Finset.card_eq_zero.mp hB0
        have hv_notin_B : v ∉ B := by rw [hBempty]; simp
        have hvA : v ∈ A := (mem_union.mp (hpart ▸ hvWerase)).resolve_right hv_notin_B
        have hwv : G.Adj w v := (G.mem_neighborFinset w v).mp (mem_inter.mp hvA).1
        exact mem_closedN_of_adj G hwv
  · -- B = {b} : {w, a} with a ∈ N(b) ∩ A
    obtain ⟨b, hbB⟩ := Finset.card_eq_one.mp hB1
    have hbBmem : b ∈ B := hbB ▸ mem_singleton_self b
    have hbWerase : b ∈ W.erase w := Finset.mem_of_subset (by dsimp [B]; exact sdiff_subset) hbBmem
    have hbw : b ≠ w := (mem_erase.mp hbWerase).1
    have hbW : b ∈ W := (mem_erase.mp hbWerase).2
    have hb_notin_A : b ∉ A := (mem_sdiff.mp hbBmem).2
    have hb_not_adj_w : ¬ G.Adj b w := by
      intro h
      exact hb_notin_A (mem_inter.mpr ⟨(G.mem_neighborFinset w b).mpr h.symm, hbW⟩)
    have hbmin : 3 ≤ (G.neighborFinset b ∩ W).card := hmin b hbW hbw
    have hNbW_sub_A : G.neighborFinset b ∩ W ⊆ A := by
      intro x hx
      have hxW : x ∈ W := (mem_inter.mp hx).2
      have hxb : x ≠ b := fun h => G.loopless.irrefl b ((G.mem_neighborFinset b b).mp (h ▸ (mem_inter.mp hx).1))
      have hxw : x ≠ w := fun h => hb_not_adj_w (h ▸ (G.mem_neighborFinset b x).mp (mem_inter.mp hx).1)
      have hxWerase : x ∈ W.erase w := mem_erase.mpr ⟨hxw, hxW⟩
      have hx_notin_B : x ∉ B := by
        rw [hbB]; intro hxmem
        exact hxb (mem_singleton.mp hxmem)
      exact (mem_union.mp (hpart ▸ hxWerase)).resolve_right hx_notin_B
    have hNbA_pos : 0 < (G.neighborFinset b ∩ A).card := by
      have hle : 3 ≤ (G.neighborFinset b ∩ A).card := by
        have hsub : G.neighborFinset b ∩ W ⊆ G.neighborFinset b ∩ A := by
          intro x hx
          exact mem_inter.mpr ⟨(mem_inter.mp hx).1, hNbW_sub_A hx⟩
        exact le_trans hbmin (card_le_card hsub)
      omega
    obtain ⟨a, haNbA⟩ := Finset.card_pos.mp hNbA_pos
    have haA : a ∈ A := (mem_inter.mp haNbA).2
    have haW : a ∈ W := (mem_inter.mp haA).2
    have haw : G.Adj w a := (G.mem_neighborFinset w a).mp (mem_inter.mp haA).1
    have hba : G.Adj b a := (G.mem_neighborFinset b a).mp (mem_inter.mp haNbA).1
    refine ⟨{w, a}, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hxa
      · exact hwW
      · rw [mem_singleton.mp hxa]; exact haW
    · exact mem_insert_self w {a}
    · have hle : (insert w ({a} : Finset V)).card ≤ ({a} : Finset V).card + 1 := Finset.card_insert_le w ({a} : Finset V)
      change (insert w ({a} : Finset V)).card ≤ 3
      rw [Finset.card_singleton] at hle
      omega
    · exact isConnectedSet_insert_of_adj G (isConnectedSet_singleton G a) (mem_singleton_self a) haw
    · intro v hv
      by_cases hv_in_closed_w : v ∈ closedN G w
      · exact ⟨w, mem_insert_self w {a}, (closedN_mem_swap G).mpr hv_in_closed_w⟩
      · have hvw : v ≠ w := fun h => hv_in_closed_w (h ▸ mem_closedN_self G w)
        have hvWerase : v ∈ W.erase w := mem_erase.mpr ⟨hvw, hv⟩
        have hv_notin_A : v ∉ A := fun h => hv_in_closed_w (mem_closedN_of_adj G ((G.mem_neighborFinset w v).mp (mem_inter.mp h).1).symm)
        have hvB : v ∈ B := (mem_union.mp (hpart ▸ hvWerase)).resolve_left hv_notin_A
        have hvb : v = b := by rw [hbB] at hvB; exact mem_singleton.mp hvB
        subst v
        exact ⟨a, mem_insert_of_mem (mem_singleton_self a), mem_closedN_of_adj G hba.symm⟩
  · -- B = {b1, b2} : D = insert a2 (insert a1 {w}) with a1 ∈ N(b1) ∩ A, a2 ∈ N(b2) ∩ A
    obtain ⟨b1, b2, hb_ne, hb_eq⟩ := Finset.card_eq_two.mp hB2
    have hb1Bmem : b1 ∈ B := hb_eq ▸ mem_insert_self b1 {b2}
    have hb2Bmem : b2 ∈ B := hb_eq ▸ mem_insert_of_mem (mem_singleton_self b2)
    have hb1Werase : b1 ∈ W.erase w := Finset.mem_of_subset (by dsimp [B]; exact sdiff_subset) hb1Bmem
    have hb1w : b1 ≠ w := (mem_erase.mp hb1Werase).1
    have hb1W : b1 ∈ W := (mem_erase.mp hb1Werase).2
    have hb1_notin_A : b1 ∉ A := (mem_sdiff.mp hb1Bmem).2
    have hb1_not_adj_w : ¬ G.Adj b1 w := by
      intro h; exact hb1_notin_A (mem_inter.mpr ⟨(G.mem_neighborFinset w b1).mpr h.symm, hb1W⟩)
    have hb2Werase : b2 ∈ W.erase w := Finset.mem_of_subset (by dsimp [B]; exact sdiff_subset) hb2Bmem
    have hb2w : b2 ≠ w := (mem_erase.mp hb2Werase).1
    have hb2W : b2 ∈ W := (mem_erase.mp hb2Werase).2
    have hb2_notin_A : b2 ∉ A := (mem_sdiff.mp hb2Bmem).2
    have hb2_not_adj_w : ¬ G.Adj b2 w := by
      intro h; exact hb2_notin_A (mem_inter.mpr ⟨(G.mem_neighborFinset w b2).mpr h.symm, hb2W⟩)
    have hb1min : 3 ≤ (G.neighborFinset b1 ∩ W).card := hmin b1 hb1W hb1w
    have hb2min : 3 ≤ (G.neighborFinset b2 ∩ W).card := hmin b2 hb2W hb2w
    have hNb1W_sub_A2 : G.neighborFinset b1 ∩ W ⊆ A ∪ {b2} := by
      intro x hx
      have hxW : x ∈ W := (mem_inter.mp hx).2
      have hxw : x ≠ w := fun h => hb1_not_adj_w (h ▸ (G.mem_neighborFinset b1 x).mp (mem_inter.mp hx).1)
      have hxWerase : x ∈ W.erase w := mem_erase.mpr ⟨hxw, hxW⟩
      rcases mem_union.mp (hpart ▸ hxWerase) with hxA | hxB
      · exact mem_union.mpr (Or.inl hxA)
      · rw [hb_eq] at hxB
        rcases mem_insert.mp hxB with hx1 | hx2
        · exfalso
          exact G.loopless.irrefl b1 ((G.mem_neighborFinset b1 b1).mp (hx1 ▸ (mem_inter.mp hx).1))
        · exact mem_union.mpr (Or.inr hx2)
    have hNb1A_pos : 0 < (G.neighborFinset b1 ∩ A).card := by
      have hle2 : (G.neighborFinset b1 ∩ W).card ≤ (G.neighborFinset b1 ∩ (A ∪ {b2})).card := by
        apply Finset.card_le_card
        intro x hx
        exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hNb1W_sub_A2 hx⟩
      have hle3 : (G.neighborFinset b1 ∩ (A ∪ {b2})).card ≤ (G.neighborFinset b1 ∩ A).card + 1 := by
        have hsub : G.neighborFinset b1 ∩ (A ∪ {b2}) ⊆ (G.neighborFinset b1 ∩ A) ∪ ({b2} : Finset V) := by
          intro x hx
          rcases Finset.mem_union.mp ((Finset.mem_inter.mp hx).2) with hxA | hxb2
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hxA⟩))
          · exact Finset.mem_union.mpr (Or.inr hxb2)
        calc (G.neighborFinset b1 ∩ (A ∪ {b2})).card
            ≤ ((G.neighborFinset b1 ∩ A) ∪ ({b2} : Finset V)).card := Finset.card_le_card hsub
            _ ≤ (G.neighborFinset b1 ∩ A).card + ({b2} : Finset V).card := Finset.card_union_le (G.neighborFinset b1 ∩ A) ({b2} : Finset V)
            _ = (G.neighborFinset b1 ∩ A).card + 1 := by rw [Finset.card_singleton]
      have hle4 : 2 ≤ (G.neighborFinset b1 ∩ A).card := by omega
      omega
    obtain ⟨a1, ha1Nb1A⟩ := Finset.card_pos.mp hNb1A_pos
    have ha1A : a1 ∈ A := (mem_inter.mp ha1Nb1A).2
    have ha1W : a1 ∈ W := (mem_inter.mp ha1A).2
    have hw_a1 : G.Adj w a1 := (G.mem_neighborFinset w a1).mp (mem_inter.mp ha1A).1
    have hb1_a1 : G.Adj b1 a1 := (G.mem_neighborFinset b1 a1).mp (mem_inter.mp ha1Nb1A).1
    have hNb2W_sub_A2 : G.neighborFinset b2 ∩ W ⊆ A ∪ {b1} := by
      intro x hx
      have hxW : x ∈ W := (mem_inter.mp hx).2
      have hxw : x ≠ w := fun h => hb2_not_adj_w (h ▸ (G.mem_neighborFinset b2 x).mp (mem_inter.mp hx).1)
      have hxWerase : x ∈ W.erase w := mem_erase.mpr ⟨hxw, hxW⟩
      rcases mem_union.mp (hpart ▸ hxWerase) with hxA | hxB
      · exact mem_union.mpr (Or.inl hxA)
      · rw [hb_eq] at hxB
        rcases mem_insert.mp hxB with hx1 | hx2
        · exact mem_union.mpr (Or.inr (hx1 ▸ mem_singleton_self b1))
        · exfalso
          exact G.loopless.irrefl b2 ((G.mem_neighborFinset b2 b2).mp ((mem_singleton.mp hx2) ▸ (mem_inter.mp hx).1))
    have hNb2A_pos : 0 < (G.neighborFinset b2 ∩ A).card := by
      have hle2 : (G.neighborFinset b2 ∩ W).card ≤ (G.neighborFinset b2 ∩ (A ∪ {b1})).card := by
        apply Finset.card_le_card
        intro x hx
        exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hNb2W_sub_A2 hx⟩
      have hle3 : (G.neighborFinset b2 ∩ (A ∪ {b1})).card ≤ (G.neighborFinset b2 ∩ A).card + 1 := by
        have hsub : G.neighborFinset b2 ∩ (A ∪ {b1}) ⊆ (G.neighborFinset b2 ∩ A) ∪ ({b1} : Finset V) := by
          intro x hx
          rcases Finset.mem_union.mp ((Finset.mem_inter.mp hx).2) with hxA | hxb1
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hxA⟩))
          · exact Finset.mem_union.mpr (Or.inr hxb1)
        calc (G.neighborFinset b2 ∩ (A ∪ {b1})).card
            ≤ ((G.neighborFinset b2 ∩ A) ∪ ({b1} : Finset V)).card := Finset.card_le_card hsub
            _ ≤ (G.neighborFinset b2 ∩ A).card + ({b1} : Finset V).card := Finset.card_union_le (G.neighborFinset b2 ∩ A) ({b1} : Finset V)
            _ = (G.neighborFinset b2 ∩ A).card + 1 := by rw [Finset.card_singleton]
      have hle4 : 2 ≤ (G.neighborFinset b2 ∩ A).card := by omega
      omega
    obtain ⟨a2, ha2Nb2A⟩ := Finset.card_pos.mp hNb2A_pos
    have ha2A : a2 ∈ A := (mem_inter.mp ha2Nb2A).2
    have ha2W : a2 ∈ W := (mem_inter.mp ha2A).2
    have hw_a2 : G.Adj w a2 := (G.mem_neighborFinset w a2).mp (mem_inter.mp ha2A).1
    have hb2_a2 : G.Adj b2 a2 := (G.mem_neighborFinset b2 a2).mp (mem_inter.mp ha2Nb2A).1
    let D : Finset V := insert a2 (insert a1 {w})
    refine ⟨D, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact ha2W
      · rcases mem_insert.mp hx with rfl | hx
        · exact ha1W
        · rw [mem_singleton.mp hx]; exact hwW
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self w))
    · dsimp [D]
      calc (insert a2 (insert a1 ({w} : Finset V))).card ≤ (insert a1 ({w} : Finset V)).card + 1 := Finset.card_insert_le a2 _
        _ ≤ ({w} : Finset V).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le a1 ({w} : Finset V)) 1
        _ = 3 := by simp
    · dsimp [D]
      have hD1 : IsConnectedSet G (insert a1 {w}) :=
        isConnectedSet_insert_of_adj G (isConnectedSet_singleton G w) (mem_singleton_self w) hw_a1.symm
      exact isConnectedSet_insert_of_adj G hD1 (Finset.mem_insert_of_mem (mem_singleton_self w)) hw_a2.symm
    · intro v hv
      by_cases hv_in_closed_w : v ∈ closedN G w
      · exact ⟨w, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self w)), (closedN_mem_swap G).mpr hv_in_closed_w⟩
      · have hvw : v ≠ w := fun h => hv_in_closed_w (h ▸ mem_closedN_self G w)
        have hvWerase : v ∈ W.erase w := mem_erase.mpr ⟨hvw, hv⟩
        have hv_notin_A : v ∉ A := fun h => hv_in_closed_w (mem_closedN_of_adj G ((G.mem_neighborFinset w v).mp (mem_inter.mp h).1).symm)
        have hvB : v ∈ B := (mem_union.mp (hpart ▸ hvWerase)).resolve_left hv_notin_A
        have hv_eq : v = b1 ∨ v = b2 := by
          rw [hb_eq] at hvB
          rcases mem_insert.mp hvB with h | h
          · exact Or.inl h
          · exact Or.inr (mem_singleton.mp h)
        rcases hv_eq with hvb1 | hvb2
        · subst v
          exact ⟨a1, mem_insert_of_mem (mem_insert_self a1 {w}), mem_closedN_of_adj G hb1_a1.symm⟩
        · subst v
          exact ⟨a2, mem_insert_self a2 (insert a1 {w}), mem_closedN_of_adj G hb2_a2.symm⟩

/-- **Traceability gluing for the twin-triangle configuration** (the \←\ direction of the
s7plus equivalence): if the five core vertices carry the fixed path \z-u-a-b-c\ and
\W = V \ {z,u,a,b,c}\ has a Hamilton path starting at a \c\-neighbour \s\, then \G\ is
traceable (\z-u-a-b-c-s-…\).  The pairwise-distinctness of the core is passed explicitly;
at the actual \hTwin_tri\ call site it follows from the neighbourhood / degree hypotheses. -/
theorem twin_tri_traceable_of_W_hamPath (G : SimpleGraph V) [DecidableRel G.Adj]
    (z u a b c : V) (W : Finset V)
    (hzu : G.Adj z u) (hua : G.Adj u a) (_hub : G.Adj u b)
    (hab : G.Adj a b) (_hac : G.Adj a c) (hbc : G.Adj b c)
    (hz_ne_u : z ≠ u) (hz_ne_a : z ≠ a) (hz_ne_b : z ≠ b) (hz_ne_c : z ≠ c)
    (hu_ne_a : u ≠ a) (hu_ne_b : u ≠ b) (hu_ne_c : u ≠ c)
    (ha_ne_b : a ≠ b) (ha_ne_c : a ≠ c) (hb_ne_c : b ≠ c)
    (hW : W = Finset.univ \ ({z, u, a, b, c} : Finset V))
    (s : V) (hcs : G.Adj c s) (hsW : s ∈ W)
    (hP : HasHamPathFrom G W s) :
    IsTraceable G := by
  classical
  let m := W.card
  obtain ⟨P, hP0, hPcov, hPsurj⟩ := hP
  have hP0s : P.f 0 = s := hP0
  let core : Fin 5 → V := ![z, u, a, b, c]
  have hcore_inj : Function.Injective core := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [core] at hij ⊢
    all_goals first
      | rfl
      | exact (hz_ne_u hij).elim
      | exact (hz_ne_u hij.symm).elim
      | exact (hz_ne_a hij).elim
      | exact (hz_ne_a hij.symm).elim
      | exact (hz_ne_b hij).elim
      | exact (hz_ne_b hij.symm).elim
      | exact (hz_ne_c hij).elim
      | exact (hz_ne_c hij.symm).elim
      | exact (hu_ne_a hij).elim
      | exact (hu_ne_a hij.symm).elim
      | exact (hu_ne_b hij).elim
      | exact (hu_ne_b hij.symm).elim
      | exact (hu_ne_c hij).elim
      | exact (hu_ne_c hij.symm).elim
      | exact (ha_ne_b hij).elim
      | exact (ha_ne_b hij.symm).elim
      | exact (ha_ne_c hij).elim
      | exact (ha_ne_c hij.symm).elim
      | exact (hb_ne_c hij).elim
      | exact (hb_ne_c hij.symm).elim
  have hcore_notin_W : ∀ k : Fin 5, core k ∉ W := by
    intro k
    fin_cases k <;> simp [core, hW]
  let g : Fin (m + 5) → V := fun t =>
    if ht : t.1 < 5 then core ⟨t.1, ht⟩ else P.f ⟨t.1 - 5, by omega⟩
  have hginj : Function.Injective g := by
    intro i j hij
    by_cases hi : i.1 < 5
    · by_cases hj : j.1 < 5
      · dsimp [g] at hij
        rw [dif_pos hi, dif_pos hj] at hij
        have hcore : core ⟨i.1, hi⟩ = core ⟨j.1, hj⟩ := hij
        exact Fin.ext (congrArg (fun x : Fin 5 => x.1) (hcore_inj hcore))
      · dsimp [g] at hij
        rw [dif_pos hi, dif_neg hj] at hij
        have hmem : core ⟨i.1, hi⟩ ∈ W := by
          rw [hij]
          exact hPcov ⟨j.1 - 5, by omega⟩
        exact (hcore_notin_W ⟨i.1, hi⟩ hmem).elim
    · by_cases hj : j.1 < 5
      · dsimp [g] at hij
        rw [dif_neg hi, dif_pos hj] at hij
        have hmem : core ⟨j.1, hj⟩ ∈ W := by
          rw [← hij]
          exact hPcov ⟨i.1 - 5, by omega⟩
        exact (hcore_notin_W ⟨j.1, hj⟩ hmem).elim
      · dsimp [g] at hij
        rw [dif_neg hi, dif_neg hj] at hij
        have hP := congrArg (fun x : Fin (m - 1 + 1) => x.1) (P.inj hij)
        change i.1 - 5 = j.1 - 5 at hP
        exact Fin.ext (by omega)
  have hgadj : ∀ t : Fin (m + 4), G.Adj (g t.castSucc) (g t.succ) := by
    intro t
    rw [show t.castSucc = ⟨t.1, by omega⟩ from Fin.ext rfl,
      show t.succ = ⟨t.1 + 1, by omega⟩ from Fin.ext rfl]
    dsimp [g]
    by_cases h5 : t.1 + 1 ≤ 5
    · by_cases h4 : t.1 = 4
      · have h1 : t.1 < 5 := by omega
        have h2 : ¬ t.1 + 1 < 5 := by omega
        rw [dif_pos h1, dif_neg h2]
        have htarget : G.Adj c (P.f 0) := by rw [hP0s]; exact hcs
        simpa [core, h4] using htarget
      · have h1 : t.1 < 5 := by omega
        have h2 : t.1 + 1 < 5 := by omega
        rw [dif_pos h1, dif_pos h2]
        have hcore : G.Adj (core ⟨t.1, h1⟩) (core ⟨t.1 + 1, h2⟩) := by
          have hcases : t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 := by omega
          rcases hcases with h0 | h1' | h2' | h3
          · simpa [core, h0] using hzu
          · simpa [core, h1'] using hua
          · simpa [core, h2'] using hab
          · simpa [core, h3] using hbc
        exact hcore
    · have h1 : ¬ t.1 < 5 := by omega
      have h2 : ¬ t.1 + 1 < 5 := by omega
      rw [dif_neg h1, dif_neg h2]
      have hsucc : (⟨t.1 - 5, by omega⟩ : Fin (m - 1)).succ = ⟨t.1 + 1 - 5, by omega⟩ := by
        apply Fin.ext
        simp [Fin.succ]
        omega
      rw [← hsucc]
      have hcast : (⟨t.1 - 5, by omega⟩ : Fin (m - 1)).castSucc = (⟨t.1 - 5, by omega⟩ : Fin (m - 1 + 1)) := by
        apply Fin.ext; rfl
      rw [← hcast]
      exact P.adj ⟨t.1 - 5, by omega⟩
  have hWcard : W.card = Fintype.card V - 5 := by
    rw [hW, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    have h5 : ({z, u, a, b, c} : Finset V).card = 5 := by
      rw [show ({z, u, a, b, c} : Finset V) = insert z (insert u (insert a (insert b {c}))) by
        ext x; simp]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      all_goals
        simp [hz_ne_u, hz_ne_a, hz_ne_b, hz_ne_c, hu_ne_a, hu_ne_b, hu_ne_c,
          ha_ne_b, ha_ne_c, hb_ne_c]
    rw [h5]
  have hcard : (m + 4) + 1 = Fintype.card V := by
    have hWpos : 1 ≤ W.card := Finset.card_pos.mpr ⟨s, hsW⟩
    dsimp [m] at hWcard ⊢
    omega
  let Pfull : PathVec G (m + 4) := ⟨g, hginj, hgadj⟩
  exact ⟨g 0, g (Fin.last (m + 4)), PathVec.toWalkAux (m + 4) g hgadj,
    Pfull.isHamiltonian_of_card_eq hcard⟩
