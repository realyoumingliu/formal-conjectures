import WOWII190.TheoremA_S4_N1516
import WOWII190.TheoremA_S4_BranchA_Cut
import WOWII190.DeadLeafPlus2_Rooted
import WOWII190.Theorem_S4S5_Pre
import WOWII190.TheoremA_S4_N16_Final
import WOWII190.Absorption

/-!
# `TheoremA_S4_N15_Final.lean` — `s = 4, n = 15` closure (assembly + residual reduction)

This module closes WOWII #190 for `s = 4, n = 15, δ(G) ≥ 4` up to a single, clean
**residual** theorem (stated below).  Everything else is assembled from already-green
modules:

  1. `nonOneTough_s4_n1516`           : `¬ IsOneTough (JoinK1 G) ⟹ 8 ≤ Ls G`  (n = 15 ∨ 16, δ ≥ 4)
  2. `s4_cut_vertex_ls_ge_8`          : `IsOneTough (JoinK1 G) ∧ ¬ IsTwoConnected G ⟹ 8 ≤ Ls G`
  3. `deadLeaf_ls_ge_8_of_minDeg4_deg6_15` : `∃ v₀, 6 ≤ G.degree v₀ ⟹ 8 ≤ Ls G` (15 ≤ n)

So the only regime left is

    `IsTwoConnected G ∧ IsOneTough (JoinK1 G) ∧ (∀ v, 4 ≤ G.degree v) ∧ Fintype.card V = 15`

which is the **residual**.  This file proves the assembly assuming that residual, and
also proves the degree-≥-6 shortcut, the `distance ≤ 2` case, and (new) the
`4`-regular `distance = 3` case.

New in this revision:
  * `exists_three_W0_cover_four` — the abstract pigeonhole **triple-cover** lemma
    (`C(6,3) = 20 > 4·C(4,3) = 16`): some `T ⊆ W₀`, `|T| ≤ 3`, meets `N(r)` for every
    `r ∈ R`.  This is the first of the three leads needed to close `fourReg15FinalSubcase`.
  * `fourReg15FinalSubcase` now **takes `4`-regularity** (`∀ v, G.degree v = 4`), plus
    connectivity and `|V| = 15`: the residual is not true without it (non-`4`-regular
    counterexamples exist), and all known proof routes use the degree-`4` equations.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## 1. CDS helper for `n = 15` (budget `|D| + |R'| ≤ 7`) -/

private lemma card_insert_le_add {α : Type*} [DecidableEq α] (x : α) (s : Finset α) {k : ℕ}
    (h : s.card ≤ k) : (insert x s).card ≤ k + 1 :=
  (Finset.card_insert_le x s).trans (Nat.add_le_add_right h 1)

/-- If `D` is nonempty and connected, and every vertex outside `D` not adjacent to `D`
lies in `R'`, with `D.card + R'.card ≤ 7` on `15` vertices, then `8 ≤ Ls G`. -/
private lemma ls_ge_8_of_cds_sup15 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hn15 : Fintype.card V = 15)
    (D R' : Finset V) (hDne : D.Nonempty) (hDconn : (G.induce (D : Set V)).Connected)
    (hR' : ∀ v : V, v ∉ D → (∀ u ∈ D, ¬ G.Adj u v) → v ∈ R')
    (hcard : D.card + R'.card ≤ 7) :
    (8 : ℝ) ≤ Ls G := by
  let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
  have hsub : R ⊆ R' := fun v hv =>
    hR' v (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2 (Finset.mem_filter.mp hv).2
  have hle : R.card ≤ R'.card := Finset.card_le_card hsub
  have hDR : D.card + R.card ≤ 7 := by omega
  have h8 : 8 ≤ Fintype.card V - D.card - R.card := by omega
  exact (show (8 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h8).trans
    (cds_absorption G hConn D hDne hDconn)

/-! ## 2. Degree-≥-6 shortcut (from `DeadLeafPlus2_Rooted`) -/

/-- `s = 4, n = 15`: a vertex of degree at least 6 already forces `8 ≤ Ls G`. -/
theorem s4_n15_deg_ge6_ls_ge_8 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hmin : ∀ v : V, 4 ≤ G.degree v) (hn15 : Fintype.card V = 15)
    (hdeg6 : ∃ v₀ : V, 6 ≤ G.degree v₀) : (8 : ℝ) ≤ Ls G := by
  exact deadLeaf_ls_ge_8_of_minDeg4_deg6_15 G hConn hmin (by omega) hdeg6

/-! ## 3. Distance-≤-2 case of the residual (self-contained, 0 sorry) -/

/-- **Residual, distance case 1**: if some vertex `x₀` has every vertex within distance `2`,
then `8 ≤ Ls G` for `n = 15, δ ≥ 4`.  This is the `≤ 2` branch of the distance split. -/
theorem s4_n15_diam_le_2_ls_ge_8 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hmin : ∀ v : V, 4 ≤ G.degree v) (hn15 : Fintype.card V = 15)
    (x₀ : V) (hdist2 : ∀ y : V, ∃ p : G.Walk x₀ y, p.length ≤ 2) :
    (8 : ℝ) ≤ Ls G := by
  classical
  by_cases h6 : 6 ≤ G.degree x₀
  · exact s4_n15_deg_ge6_ls_ge_8 G hConn hmin hn15 ⟨x₀, h6⟩
  · have hdeg_le : G.degree x₀ ≤ 5 := by omega
    let D := insert x₀ (G.neighborFinset x₀)
    have hDne : D.Nonempty := ⟨x₀, Finset.mem_insert_self _ _⟩
    have hDconn : (G.induce (D : Set V)).Connected :=
      connected_insert_star G x₀ (G.neighborFinset x₀) fun u hu => (G.mem_neighborFinset x₀ u).mp hu
    have hx0_not : x₀ ∉ G.neighborFinset x₀ := fun h =>
      G.loopless.irrefl x₀ ((G.mem_neighborFinset x₀ x₀).mp h)
    have hDcard : D.card ≤ 6 := by
      dsimp [D]
      rw [Finset.card_insert_of_notMem hx0_not, G.card_neighborFinset_eq_degree]
      omega
    exact ls_ge_8_of_cds_sup15 G hConn hn15 D ∅ hDne hDconn
      (fun v hvD hno => by
        exfalso
        obtain ⟨p, hp⟩ := hdist2 v
        cases p with
        | nil => exact hvD (Finset.mem_insert_self _ _)
        | @cons _ w _ h1 rest =>
          cases rest with
          | nil => exact hno x₀ (Finset.mem_insert_self _ _) h1
          | @cons _ _ _ h2 rest2 =>
            cases rest2 with
            | nil => exact hno w (Finset.mem_insert_of_mem ((G.mem_neighborFinset x₀ w).mpr h1)) h2
            | cons _ _ => simp at hp)
      (by simp only [Finset.card_empty, Nat.add_zero]; omega)

/-! ## 4. Generic CDS & Degree-Counting Helpers (copied from `TheoremA_S4_N16_Final`) -/

/-- Edge double-counting between `A` and `B`. -/
private lemma sum_inter_card_eq (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    ∑ a ∈ A, (G.neighborFinset a ∩ B).card = ∑ b ∈ B, (G.neighborFinset b ∩ A).card := by
  calc ∑ a ∈ A, (G.neighborFinset a ∩ B).card
      = ∑ a ∈ A, ∑ b ∈ B, (if G.Adj a b then 1 else 0) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.card_filter]
          congr 1; ext b
          simp only [Finset.mem_inter, G.mem_neighborFinset, Finset.mem_filter]
          exact and_comm
    _ = ∑ b ∈ B, ∑ a ∈ A, (if G.Adj b a then 1 else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
          simp only [G.adj_comm]
    _ = ∑ b ∈ B, (G.neighborFinset b ∩ A).card := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [← Finset.card_filter]
          congr 1; ext a
          simp only [Finset.mem_inter, G.mem_neighborFinset, Finset.mem_filter]
          exact and_comm

/-- Splitting `G.neighborFinset r` across two disjoint sets `A, B` when `G.degree r = 4`. -/
private lemma deg4_split_two (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : V} (hr : G.degree r = 4) {A B : Finset V} (hdisj : Disjoint A B)
    (hsub : G.neighborFinset r ⊆ A ∪ B) :
    (G.neighborFinset r ∩ A).card + (G.neighborFinset r ∩ B).card = 4 := by
  have heq : G.neighborFinset r = (G.neighborFinset r ∩ A) ∪ (G.neighborFinset r ∩ B) := by
    ext v
    simp only [Finset.mem_union, Finset.mem_inter]
    exact ⟨fun hv => (Finset.mem_union.mp (hsub hv)).elim (fun hA => Or.inl ⟨hv, hA⟩)
      (fun hB => Or.inr ⟨hv, hB⟩), fun h => h.elim And.left And.left⟩
  have hdisj' : Disjoint (G.neighborFinset r ∩ A) (G.neighborFinset r ∩ B) :=
    Finset.disjoint_left.mpr fun v h1 h2 =>
      Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
  have hc := congrArg Finset.card heq
  rw [G.card_neighborFinset_eq_degree, hr, Finset.card_union_of_disjoint hdisj'] at hc
  exact hc.symm

/-- Splitting `G.neighborFinset r` across three pairwise disjoint sets `A, B, C` when `G.degree r = 4`. -/
private lemma deg4_split_three (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : V} (hr : G.degree r = 4) {A B C : Finset V}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hsub : G.neighborFinset r ⊆ A ∪ B ∪ C) :
    (G.neighborFinset r ∩ A).card + (G.neighborFinset r ∩ B).card + (G.neighborFinset r ∩ C).card = 4 := by
  have hdisj_AB_C : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
  have h1 := deg4_split_two G hr hdisj_AB_C hsub
  have hinter : G.neighborFinset r ∩ (A ∪ B) = (G.neighborFinset r ∩ A) ∪ (G.neighborFinset r ∩ B) := by
    ext v; simp only [Finset.mem_inter, Finset.mem_union]; tauto
  have hdisj' : Disjoint (G.neighborFinset r ∩ A) (G.neighborFinset r ∩ B) :=
    Finset.disjoint_left.mpr fun v h1 h2 =>
      Finset.disjoint_left.mp hAB (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
  rw [hinter, Finset.card_union_of_disjoint hdisj'] at h1
  exact h1

/-- Splitting `G.neighborFinset r` across two disjoint sets `A, B` (arbitrary degree). -/
private lemma deg_split_two (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : V} {A B : Finset V} (hdisj : Disjoint A B)
    (hsub : G.neighborFinset r ⊆ A ∪ B) :
    (G.neighborFinset r ∩ A).card + (G.neighborFinset r ∩ B).card = G.degree r := by
  have heq : G.neighborFinset r = (G.neighborFinset r ∩ A) ∪ (G.neighborFinset r ∩ B) := by
    ext v
    simp only [Finset.mem_union, Finset.mem_inter]
    exact ⟨fun hv => (Finset.mem_union.mp (hsub hv)).elim (fun hA => Or.inl ⟨hv, hA⟩)
      (fun hB => Or.inr ⟨hv, hB⟩), fun h => h.elim And.left And.left⟩
  have hdisj' : Disjoint (G.neighborFinset r ∩ A) (G.neighborFinset r ∩ B) :=
    Finset.disjoint_left.mpr fun v h1 h2 =>
      Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
  have hc := congrArg Finset.card heq
  rw [G.card_neighborFinset_eq_degree, Finset.card_union_of_disjoint hdisj'] at hc
  exact hc.symm

/-- **Pigeonhole triple-cover lemma.**  If every vertex of a `4`-element set `R` has at least
two neighbours in a `6`-element set `W₀` (via `N(r) ⊆ R ∪ W₀`, `|N(r) ∩ R| ≤ 2`, `deg r = 4`
and `Disjoint R W₀`), then some subset `T ⊆ W₀` of size at most `3` meets `N(r)` for every
`r ∈ R`.  This is the abstract `C(6,3) = 20 > 4·C(4,3) = 16` pigeonhole, written as a short
constructive extraction. -/
private lemma exists_three_W0_cover_four (G : SimpleGraph V) [DecidableRel G.Adj]
    (R W₀ : Finset V) (hR4 : R.card = 4) (hW6 : W₀.card = 6)
    (hdisj : Disjoint R W₀)
    (hR_nbr : ∀ r ∈ R, G.neighborFinset r ⊆ R ∪ W₀)
    (hR_le2 : ∀ r ∈ R, (G.neighborFinset r ∩ R).card ≤ 2)
    (hdeg4 : ∀ r ∈ R, G.degree r = 4) :
    ∃ T ⊆ W₀, T.card ≤ 3 ∧ ∀ r ∈ R, (G.neighborFinset r ∩ T).Nonempty := by
  classical
  have hR_W_ge2 : ∀ r ∈ R, 2 ≤ (G.neighborFinset r ∩ W₀).card := fun r hr => by
    have hs := deg_split_two G hdisj (hR_nbr r hr)
    have hle := hR_le2 r hr
    have hd := hdeg4 r hr
    rw [hd] at hs
    omega
  have hsum_lo : 8 ≤ ∑ r ∈ R, (G.neighborFinset r ∩ W₀).card := by
    have h1 : ∑ _r ∈ R, 2 ≤ ∑ r ∈ R, (G.neighborFinset r ∩ W₀).card :=
      Finset.sum_le_sum fun r hr => hR_W_ge2 r hr
    simp [hR4] at h1
    exact h1
  rw [sum_inter_card_eq G R W₀] at hsum_lo
  have hex_w2 : ∃ w ∈ W₀, 2 ≤ (G.neighborFinset w ∩ R).card := by
    by_contra hc
    push Not at hc
    have hsum_hi : ∑ w ∈ W₀, (G.neighborFinset w ∩ R).card ≤ 6 := by
      have hle : ∑ w ∈ W₀, (G.neighborFinset w ∩ R).card ≤ ∑ _w ∈ W₀, 1 := by
        exact Finset.sum_le_sum fun w hw => by
          have hcw := hc w hw
          omega
      have hsum : (∑ _w ∈ W₀, 1) = 6 := by simp [hW6]
      omega
    omega
  obtain ⟨w₁, hw₁W, hw₁2⟩ := hex_w2
  by_cases hw₁3 : 3 ≤ (G.neighborFinset w₁ ∩ R).card
  · have hrem_le1 : (R \ G.neighborFinset w₁).card ≤ 1 := by
      have h1 := Finset.card_sdiff_add_card_inter R (G.neighborFinset w₁)
      have hcap : (R ∩ G.neighborFinset w₁).card = (G.neighborFinset w₁ ∩ R).card := by
        rw [Finset.inter_comm R (G.neighborFinset w₁)]
      rw [hcap] at h1
      omega
    by_cases hrem0 : (R \ G.neighborFinset w₁).card = 0
    · have hRsub : R ⊆ G.neighborFinset w₁ := by
        intro r hr
        by_contra hrn
        have hmem : r ∈ R \ G.neighborFinset w₁ := Finset.mem_sdiff.mpr ⟨hr, hrn⟩
        have hc := Finset.card_eq_zero.mp hrem0
        exact Finset.notMem_empty r (hc ▸ hmem)
      refine ⟨{w₁}, ?_, ?_, ?_⟩
      · intro t ht
        rw [Finset.mem_singleton.mp ht]
        exact hw₁W
      · simp
      · intro r hr
        have hrN : r ∈ G.neighborFinset w₁ := hRsub hr
        have hadj : G.Adj w₁ r := (G.mem_neighborFinset w₁ r).mp hrN
        refine ⟨w₁, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset r w₁).mpr hadj.symm,
          Finset.mem_singleton_self _⟩⟩
    · obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp (by omega : (R \ G.neighborFinset w₁).card = 1)
      have hr_mem : r ∈ R \ G.neighborFinset w₁ := hr_eq ▸ Finset.mem_singleton_self r
      have hrR : r ∈ R := (Finset.mem_sdiff.mp hr_mem).1
      have hr_notN : r ∉ G.neighborFinset w₁ := (Finset.mem_sdiff.mp hr_mem).2
      have hrW2 : 2 ≤ (G.neighborFinset r ∩ W₀).card := hR_W_ge2 r hrR
      obtain ⟨w₂, hw₂⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset r ∩ W₀).card)
      rw [Finset.mem_inter] at hw₂
      have hw₂_ne_w₁ : w₂ ≠ w₁ := by
        intro heq
        have hadj : G.Adj r w₁ := heq ▸ (G.mem_neighborFinset r w₂).mp hw₂.1
        exact hr_notN ((G.mem_neighborFinset w₁ r).mpr hadj.symm)
      let T := insert w₂ ({w₁} : Finset V)
      refine ⟨T, ?_, ?_, ?_⟩
      · intro t ht
        rw [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact hw₂.2
        · exact hw₁W
      · dsimp only [T]
        have hle : (insert w₂ ({w₁} : Finset V)).card ≤ 2 :=
          (Finset.card_insert_le w₂ ({w₁} : Finset V)).trans (by simp)
        omega
      · intro x hxR
        by_cases hxN : x ∈ G.neighborFinset w₁
        · have hadj : G.Adj w₁ x := (G.mem_neighborFinset w₁ x).mp hxN
          refine ⟨w₁, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x w₁).mpr hadj.symm,
            Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩⟩
        · have hxdiff : x ∈ R \ G.neighborFinset w₁ := Finset.mem_sdiff.mpr ⟨hxR, hxN⟩
          have hxr : x = r := by
            rw [hr_eq] at hxdiff
            exact Finset.mem_singleton.mp hxdiff
          have hadj : G.Adj x w₂ := hxr ▸ (G.mem_neighborFinset r w₂).mp hw₂.1
          refine ⟨w₂, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x w₂).mpr hadj,
            Finset.mem_insert_self _ _⟩⟩
  · have hw₁2' : (G.neighborFinset w₁ ∩ R).card = 2 := by omega
    have hrem2 : (R \ G.neighborFinset w₁).card = 2 := by
      have h1 := Finset.card_sdiff_add_card_inter R (G.neighborFinset w₁)
      have hcap : (R ∩ G.neighborFinset w₁).card = (G.neighborFinset w₁ ∩ R).card := by
        rw [Finset.inter_comm R (G.neighborFinset w₁)]
      rw [hcap] at h1
      omega
    obtain ⟨r₃, r₄, hr34, hR34⟩ := Finset.card_eq_two.mp hrem2
    have hr3_mem : r₃ ∈ R \ G.neighborFinset w₁ := hR34 ▸ Finset.mem_insert_self _ _
    have hr4_mem : r₄ ∈ R \ G.neighborFinset w₁ := hR34 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hr3R : r₃ ∈ R := (Finset.mem_sdiff.mp hr3_mem).1
    have hr4R : r₄ ∈ R := (Finset.mem_sdiff.mp hr4_mem).1
    have hr3_not : r₃ ∉ G.neighborFinset w₁ := (Finset.mem_sdiff.mp hr3_mem).2
    have hr4_not : r₄ ∉ G.neighborFinset w₁ := (Finset.mem_sdiff.mp hr4_mem).2
    have hr3W2 : 2 ≤ (G.neighborFinset r₃ ∩ W₀).card := hR_W_ge2 r₃ hr3R
    obtain ⟨w₂, hw₂⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset r₃ ∩ W₀).card)
    rw [Finset.mem_inter] at hw₂
    have hw₂_ne_w₁ : w₂ ≠ w₁ := by
      intro heq
      have hadj : G.Adj r₃ w₁ := heq ▸ (G.mem_neighborFinset r₃ w₂).mp hw₂.1
      exact hr3_not ((G.mem_neighborFinset w₁ r₃).mpr hadj.symm)
    by_cases hr4_w₂ : r₄ ∈ G.neighborFinset w₂
    · let T := insert w₂ ({w₁} : Finset V)
      refine ⟨T, ?_, ?_, ?_⟩
      · intro t ht
        rw [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact hw₂.2
        · exact hw₁W
      · dsimp only [T]
        have hle : (insert w₂ ({w₁} : Finset V)).card ≤ 2 :=
          (Finset.card_insert_le w₂ ({w₁} : Finset V)).trans (by simp)
        omega
      · intro x hxR
        by_cases hxN : x ∈ G.neighborFinset w₁
        · have hadj : G.Adj w₁ x := (G.mem_neighborFinset w₁ x).mp hxN
          refine ⟨w₁, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x w₁).mpr hadj.symm,
            Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩⟩
        · have hxdiff : x ∈ R \ G.neighborFinset w₁ := Finset.mem_sdiff.mpr ⟨hxR, hxN⟩
          rw [hR34, Finset.mem_insert, Finset.mem_singleton] at hxdiff
          rcases hxdiff with hxr3 | hxr4
          · rw [hxr3]
            have hadj : G.Adj r₃ w₂ := (G.mem_neighborFinset r₃ w₂).mp hw₂.1
            refine ⟨w₂, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset r₃ w₂).mpr hadj,
              Finset.mem_insert_self _ _⟩⟩
          · rw [hxr4]
            have hadj : G.Adj r₄ w₂ := ((G.mem_neighborFinset w₂ r₄).mp hr4_w₂).symm
            refine ⟨w₂, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset r₄ w₂).mpr hadj,
              Finset.mem_insert_self _ _⟩⟩
    · have hr4W2 : 2 ≤ (G.neighborFinset r₄ ∩ W₀).card := hR_W_ge2 r₄ hr4R
      obtain ⟨w₃, hw₃⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset r₄ ∩ W₀).card)
      rw [Finset.mem_inter] at hw₃
      have hw₃_ne_w₁ : w₃ ≠ w₁ := by
        intro heq
        have hadj : G.Adj r₄ w₁ := heq ▸ (G.mem_neighborFinset r₄ w₃).mp hw₃.1
        exact hr4_not ((G.mem_neighborFinset w₁ r₄).mpr hadj.symm)
      have hw₃_ne_w₂ : w₃ ≠ w₂ := by
        intro heq
        have hadj : G.Adj r₄ w₂ := heq ▸ (G.mem_neighborFinset r₄ w₃).mp hw₃.1
        exact hr4_w₂ ((G.mem_neighborFinset w₂ r₄).mpr hadj.symm)
      let T := insert w₃ (insert w₂ ({w₁} : Finset V))
      refine ⟨T, ?_, ?_, ?_⟩
      · intro t ht
        rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | ht
        · exact hw₃.2
        rcases ht with rfl | rfl
        · exact hw₂.2
        · exact hw₁W
      · dsimp only [T]
        calc (insert w₃ (insert w₂ ({w₁} : Finset V))).card
            ≤ (insert w₂ ({w₁} : Finset V)).card + 1 := Finset.card_insert_le w₃ (insert w₂ ({w₁} : Finset V))
          _ ≤ ({w₁} : Finset V).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le w₂ ({w₁} : Finset V)) 1
          _ = 3 := by simp
      · intro x hxR
        by_cases hxN : x ∈ G.neighborFinset w₁
        · have hadj : G.Adj w₁ x := (G.mem_neighborFinset w₁ x).mp hxN
          refine ⟨w₁, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x w₁).mpr hadj.symm,
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩⟩
        · have hxdiff : x ∈ R \ G.neighborFinset w₁ := Finset.mem_sdiff.mpr ⟨hxR, hxN⟩
          rw [hR34, Finset.mem_insert, Finset.mem_singleton] at hxdiff
          rcases hxdiff with hxr3 | hxr4
          · rw [hxr3]
            have hadj : G.Adj r₃ w₂ := (G.mem_neighborFinset r₃ w₂).mp hw₂.1
            refine ⟨w₂, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset r₃ w₂).mpr hadj,
              Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩⟩
          · rw [hxr4]
            have hadj : G.Adj r₄ w₃ := (G.mem_neighborFinset r₄ w₃).mp hw₃.1
            refine ⟨w₃, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset r₄ w₃).mpr hadj,
              Finset.mem_insert_self _ _⟩⟩

/-- In a connected graph `G`, any proper nonempty finset `C` has an edge to `univ \ C`. -/
private lemma exists_edge_out_of_finset (G : SimpleGraph V) (hConn : G.Connected)
    (C : Finset V) (hCne : C.Nonempty) (hCnot : C ≠ Finset.univ) :
    ∃ a ∈ C, ∃ b ∉ C, G.Adj a b := by
  obtain ⟨a₀, ha₀⟩ := hCne
  have hex : ∃ b₀ : V, b₀ ∉ C := by
    by_contra hno; push Not at hno
    exact hCnot (Finset.eq_univ_iff_forall.mpr hno)
  obtain ⟨b₀, hb₀⟩ := hex
  obtain ⟨p⟩ := hConn a₀ b₀
  have aux : ∀ {x y : V} (q : G.Walk x y), x ∈ C → y ∉ C → ∃ a ∈ C, ∃ b ∉ C, G.Adj a b := by
    intro x y q
    induction q with
    | nil => intro hx hy; exact absurd hx hy
    | @cons u w z hadj rest ih =>
      intro hu hz
      by_cases hw : w ∈ C
      · exact ih hw hz
      · exact ⟨u, hu, w, hw, hadj⟩
  exact aux p ha₀ hb₀

/-- If `∀ r ∈ R, (N(r) ∩ R).card ≤ 2` (`|R| = 5`, `|W₀| = 6`, `∀ w ∈ W₀, (N(w) ∩ R).card ≤ 2`)
and every `r ∈ R` has `N(r) ⊆ R ∪ W₀` and `deg r = 4`, then `∃ w₁ w₂ ∈ W₀` covering `≥ 4` of `R`. -/
private lemma exists_two_W0_cover_four_of_five (G : SimpleGraph V) [DecidableRel G.Adj]
    (h4reg : ∀ v : V, G.degree v = 4)
    (R W₀ : Finset V) (hR5 : R.card = 5) (hW6 : W₀.card = 6)
    (hdisj : Disjoint R W₀)
    (hR_nbr : ∀ r ∈ R, G.neighborFinset r ⊆ R ∪ W₀)
    (hR_le2 : ∀ r ∈ R, (G.neighborFinset r ∩ R).card ≤ 2)
    (hW_le2 : ∀ w ∈ W₀, (G.neighborFinset w ∩ R).card ≤ 2) :
    ∃ w₁ ∈ W₀, ∃ w₂ ∈ W₀, 4 ≤ ((G.neighborFinset w₁ ∪ G.neighborFinset w₂) ∩ R).card := by
  have hR_W_ge2 : ∀ r ∈ R, 2 ≤ (G.neighborFinset r ∩ W₀).card := fun r hr => by
    have hs := deg4_split_two G (h4reg r) hdisj (hR_nbr r hr)
    have hle := hR_le2 r hr
    omega
  let W₂ := W₀.filter (fun w => (G.neighborFinset w ∩ R).card = 2)
  have hW₂_sub : W₂ ⊆ W₀ := Finset.filter_subset _ W₀
  have hW₂_card : 4 ≤ W₂.card := by
    have hsum_lo : 10 ≤ ∑ r ∈ R, (G.neighborFinset r ∩ W₀).card := by
      have h1 : ∑ _r ∈ R, 2 ≤ ∑ r ∈ R, (G.neighborFinset r ∩ W₀).card :=
        Finset.sum_le_sum fun r hr => hR_W_ge2 r hr
      simp [hR5] at h1; exact h1
    rw [sum_inter_card_eq G R W₀] at hsum_lo
    have hsplit : ∑ w ∈ W₀, (G.neighborFinset w ∩ R).card =
        ∑ w ∈ W₂, (G.neighborFinset w ∩ R).card + ∑ w ∈ W₀ \ W₂, (G.neighborFinset w ∩ R).card := by
      rw [← Finset.sum_sdiff hW₂_sub, add_comm]
    have h1 : ∑ w ∈ W₂, (G.neighborFinset w ∩ R).card = 2 * W₂.card := by
      calc ∑ w ∈ W₂, (G.neighborFinset w ∩ R).card
          = ∑ _w ∈ W₂, 2 := Finset.sum_congr rfl fun w hw => (Finset.mem_filter.mp hw).2
        _ = 2 * W₂.card := by simp [mul_comm]
    have h2 : ∑ w ∈ W₀ \ W₂, (G.neighborFinset w ∩ R).card ≤ (W₀ \ W₂).card := by
      calc ∑ w ∈ W₀ \ W₂, (G.neighborFinset w ∩ R).card
          ≤ ∑ _w ∈ W₀ \ W₂, 1 := Finset.sum_le_sum fun w hw => by
            have hw0 := (Finset.mem_sdiff.mp hw).1
            have hne : (G.neighborFinset w ∩ R).card ≠ 2 := fun heq =>
              (Finset.mem_sdiff.mp hw).2 (Finset.mem_filter.mpr ⟨hw0, heq⟩)
            have hle := hW_le2 w hw0
            omega
        _ = (W₀ \ W₂).card := by simp
    have h3 : (W₀ \ W₂).card = 6 - W₂.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hW₂_sub, hW6]
    have hW2_le : W₂.card ≤ 6 := (Finset.card_le_card hW₂_sub).trans hW6.le
    rw [hsplit] at hsum_lo
    omega
  by_contra hno
  push Not at hno
  have hinter_ne : ∀ w₁ ∈ W₂, ∀ w₂ ∈ W₂, (G.neighborFinset w₁ ∩ G.neighborFinset w₂ ∩ R).Nonempty := by
    intro w₁ hw₁ w₂ hw₂
    have hw₁0 := (Finset.mem_filter.mp hw₁).1
    have hw₂0 := (Finset.mem_filter.mp hw₂).1
    have hlt := hno w₁ hw₁0 w₂ hw₂0
    have h1 : (G.neighborFinset w₁ ∩ R).card = 2 := (Finset.mem_filter.mp hw₁).2
    have h2 : (G.neighborFinset w₂ ∩ R).card = 2 := (Finset.mem_filter.mp hw₂).2
    have hu : (G.neighborFinset w₁ ∩ R) ∪ (G.neighborFinset w₂ ∩ R) =
        (G.neighborFinset w₁ ∪ G.neighborFinset w₂) ∩ R := by
      ext v; simp only [Finset.mem_union, Finset.mem_inter]; tauto
    have hi : (G.neighborFinset w₁ ∩ R) ∩ (G.neighborFinset w₂ ∩ R) =
        G.neighborFinset w₁ ∩ G.neighborFinset w₂ ∩ R := by
      ext v; simp only [Finset.mem_inter]; tauto
    have hci := Finset.card_union_add_card_inter (G.neighborFinset w₁ ∩ R) (G.neighborFinset w₂ ∩ R)
    rw [hu, hi, h1, h2] at hci
    exact Finset.card_pos.mp (by omega)
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by omega : 0 < W₂.card)
  have hNw0_card : (G.neighborFinset w₀ ∩ R).card = 2 := (Finset.mem_filter.mp hw₀).2
  obtain ⟨a, b, hab, hNw0_eq⟩ := Finset.card_eq_two.mp hNw0_card
  have haR : a ∈ R := (Finset.mem_inter.mp (hNw0_eq ▸ Finset.mem_insert_self a {b})).2
  have hbR : b ∈ R := (Finset.mem_inter.mp (hNw0_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).2
  have no_star : ∀ x ∈ R, ¬ (∀ w ∈ W₂, x ∈ G.neighborFinset w) := by
    intro x hxR hall
    have hsum_lo : 8 ≤ ∑ r ∈ R.erase x, (G.neighborFinset r ∩ W₀).card := by
      have h1 : ∑ _r ∈ R.erase x, 2 ≤ ∑ r ∈ R.erase x, (G.neighborFinset r ∩ W₀).card :=
        Finset.sum_le_sum fun r hr => hR_W_ge2 r (Finset.mem_erase.mp hr).2
      have hcard : (R.erase x).card = 4 := by rw [Finset.card_erase_of_mem hxR, hR5]
      simp [hcard] at h1; exact h1
    have hsum_hi : ∑ w ∈ W₀, (G.neighborFinset w ∩ R.erase x).card ≤ 6 := by
      calc ∑ w ∈ W₀, (G.neighborFinset w ∩ R.erase x).card
          ≤ ∑ _w ∈ W₀, 1 := Finset.sum_le_sum fun w hw => by
            by_cases hw2 : w ∈ W₂
            · have hxNw : x ∈ G.neighborFinset w ∩ R := Finset.mem_inter.mpr ⟨hall w hw2, hxR⟩
              have hsub : G.neighborFinset w ∩ R.erase x = (G.neighborFinset w ∩ R).erase x := by
                ext v; simp only [Finset.mem_inter, Finset.mem_erase]; tauto
              rw [hsub, Finset.card_erase_of_mem hxNw, (Finset.mem_filter.mp hw2).2]
            · have hne : (G.neighborFinset w ∩ R).card ≠ 2 := fun heq => hw2 (Finset.mem_filter.mpr ⟨hw, heq⟩)
              have hle : (G.neighborFinset w ∩ R.erase x).card ≤ (G.neighborFinset w ∩ R).card :=
                Finset.card_le_card (Finset.inter_subset_inter_left (Finset.erase_subset x R))
              have hle2 := hW_le2 w hw
              omega
        _ = 6 := by simp [hW6]
    rw [sum_inter_card_eq G (R.erase x) W₀] at hsum_lo
    omega
  have hex_not_a : ∃ w₁ ∈ W₂, a ∉ G.neighborFinset w₁ := by
    by_contra h; push Not at h; exact no_star a haR h
  have hex_not_b : ∃ w₂ ∈ W₂, b ∉ G.neighborFinset w₂ := by
    by_contra h; push Not at h; exact no_star b hbR h
  obtain ⟨w₁, hw₁, hw₁_na⟩ := hex_not_a
  obtain ⟨w₂, hw₂, hw₂_nb⟩ := hex_not_b
  have hw₁_b : b ∈ G.neighborFinset w₁ := by
    obtain ⟨z, hz⟩ := hinter_ne w₀ hw₀ w₁ hw₁
    rw [Finset.mem_inter, Finset.mem_inter] at hz
    have hz0 : z ∈ G.neighborFinset w₀ ∩ R := Finset.mem_inter.mpr ⟨hz.1.1, hz.2⟩
    rw [hNw0_eq, Finset.mem_insert, Finset.mem_singleton] at hz0
    rcases hz0 with rfl | rfl
    · exact absurd hz.1.2 hw₁_na
    · exact hz.1.2
  have hw₂_a : a ∈ G.neighborFinset w₂ := by
    obtain ⟨z, hz⟩ := hinter_ne w₀ hw₀ w₂ hw₂
    rw [Finset.mem_inter, Finset.mem_inter] at hz
    have hz0 : z ∈ G.neighborFinset w₀ ∩ R := Finset.mem_inter.mpr ⟨hz.1.1, hz.2⟩
    rw [hNw0_eq, Finset.mem_insert, Finset.mem_singleton] at hz0
    rcases hz0 with rfl | rfl
    · exact hz.1.2
    · exact absurd hz.1.2 hw₂_nb
  obtain ⟨c, hcR, hc_w₁, hc_w₂, hca, hcb⟩ :
      ∃ c ∈ R, c ∈ G.neighborFinset w₁ ∧ c ∈ G.neighborFinset w₂ ∧ c ≠ a ∧ c ≠ b := by
    obtain ⟨z, hz⟩ := hinter_ne w₁ hw₁ w₂ hw₂
    rw [Finset.mem_inter, Finset.mem_inter] at hz
    refine ⟨z, hz.2, hz.1.1, hz.1.2, ?_, ?_⟩
    · rintro rfl; exact hw₁_na hz.1.1
    · rintro rfl; exact hw₂_nb hz.1.2
  have hNw₁_eq : G.neighborFinset w₁ ∩ R = {b, c} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro z hz
      rw [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hw₁_b, hbR⟩
      · exact Finset.mem_inter.mpr ⟨hc_w₁, hcR⟩
    · rw [Finset.card_pair hcb.symm, (Finset.mem_filter.mp hw₁).2]
  have hNw₂_eq : G.neighborFinset w₂ ∩ R = {a, c} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro z hz
      rw [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hw₂_a, haR⟩
      · exact Finset.mem_inter.mpr ⟨hc_w₂, hcR⟩
    · rw [Finset.card_pair hca.symm, (Finset.mem_filter.mp hw₂).2]
  have hW₂_sub_abc : ∀ w ∈ W₂, G.neighborFinset w ∩ R ⊆ ({a, b, c} : Finset V) := by
    intro w hw
    have ha_or_b : a ∈ G.neighborFinset w ∨ b ∈ G.neighborFinset w := by
      obtain ⟨z, hz⟩ := hinter_ne w₀ hw₀ w hw
      rw [Finset.mem_inter, Finset.mem_inter] at hz
      have hz0 : z ∈ G.neighborFinset w₀ ∩ R := Finset.mem_inter.mpr ⟨hz.1.1, hz.2⟩
      rw [hNw0_eq, Finset.mem_insert, Finset.mem_singleton] at hz0
      rcases hz0 with rfl | rfl <;> [exact Or.inl hz.1.2; exact Or.inr hz.1.2]
    have hb_or_c : b ∈ G.neighborFinset w ∨ c ∈ G.neighborFinset w := by
      obtain ⟨z, hz⟩ := hinter_ne w₁ hw₁ w hw
      rw [Finset.mem_inter, Finset.mem_inter] at hz
      have hz1 : z ∈ G.neighborFinset w₁ ∩ R := Finset.mem_inter.mpr ⟨hz.1.1, hz.2⟩
      rw [hNw₁_eq, Finset.mem_insert, Finset.mem_singleton] at hz1
      rcases hz1 with rfl | rfl <;> [exact Or.inl hz.1.2; exact Or.inr hz.1.2]
    have ha_or_c : a ∈ G.neighborFinset w ∨ c ∈ G.neighborFinset w := by
      obtain ⟨z, hz⟩ := hinter_ne w₂ hw₂ w hw
      rw [Finset.mem_inter, Finset.mem_inter] at hz
      have hz2 : z ∈ G.neighborFinset w₂ ∩ R := Finset.mem_inter.mpr ⟨hz.1.1, hz.2⟩
      rw [hNw₂_eq, Finset.mem_insert, Finset.mem_singleton] at hz2
      rcases hz2 with rfl | rfl <;> [exact Or.inl hz.1.2; exact Or.inr hz.1.2]
    let S2 := (G.neighborFinset w ∩ R) ∩ ({a, b, c} : Finset V)
    have h2 : 2 ≤ S2.card := by
      rcases ha_or_b with ha | hb
      · rcases hb_or_c with hb | hc
        · exact (by rw [Finset.card_pair hab] : ({a, b} : Finset V).card = 2) ▸
            Finset.card_le_card fun z hz => by
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨ha, haR⟩, Finset.mem_insert_self _ _⟩
              · rw [Finset.mem_singleton.mp hz']
                exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hb, hbR⟩, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
        · exact (by rw [Finset.card_pair hca.symm] : ({a, c} : Finset V).card = 2) ▸
            Finset.card_le_card fun z hz => by
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨ha, haR⟩, Finset.mem_insert_self _ _⟩
              · rw [Finset.mem_singleton.mp hz']
                exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hc, hcR⟩, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
      · rcases ha_or_c with ha | hc
        · exact (by rw [Finset.card_pair hab] : ({a, b} : Finset V).card = 2) ▸
            Finset.card_le_card fun z hz => by
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨ha, haR⟩, Finset.mem_insert_self _ _⟩
              · rw [Finset.mem_singleton.mp hz']
                exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hb, hbR⟩, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
        · exact (by rw [Finset.card_pair hcb.symm] : ({b, c} : Finset V).card = 2) ▸
            Finset.card_le_card fun z hz => by
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hb, hbR⟩, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
              · rw [Finset.mem_singleton.mp hz']
                exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hc, hcR⟩, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
    have heq := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      (by rw [(Finset.mem_filter.mp hw).2]; exact h2)
    rw [← heq]
    exact Finset.inter_subset_right
  let T := R \ ({a, b, c} : Finset V)
  have hT_card : 2 ≤ T.card := by
    have h3 : ({a, b, c} : Finset V).card ≤ 3 :=
      card_insert_le_add a {b, c} (card_insert_le_add b {c} (by simp))
    have hsd := Finset.card_sdiff_add_card_inter R ({a, b, c} : Finset V)
    have hle : (R ∩ ({a, b, c} : Finset V)).card ≤ ({a, b, c} : Finset V).card :=
      Finset.card_le_card Finset.inter_subset_right
    dsimp only [T]; omega
  have hT_lo : 4 ≤ ∑ r ∈ T, (G.neighborFinset r ∩ W₀).card := by
    have h1 : ∑ _r ∈ T, 2 ≤ ∑ r ∈ T, (G.neighborFinset r ∩ W₀).card :=
      Finset.sum_le_sum fun r hr => hR_W_ge2 r (Finset.mem_sdiff.mp hr).1
    simp at h1; omega
  rw [sum_inter_card_eq G T W₀] at hT_lo
  have hT_hi : ∑ w ∈ W₀, (G.neighborFinset w ∩ T).card ≤ 2 := by
    have hsplit : ∑ w ∈ W₀, (G.neighborFinset w ∩ T).card =
        ∑ w ∈ W₂, (G.neighborFinset w ∩ T).card + ∑ w ∈ W₀ \ W₂, (G.neighborFinset w ∩ T).card := by
      rw [← Finset.sum_sdiff hW₂_sub, add_comm]
    have h1 : ∑ w ∈ W₂, (G.neighborFinset w ∩ T).card = 0 := by
      refine Finset.sum_eq_zero fun w hw => ?_
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro z hz
      rw [Finset.mem_inter] at hz
      have hzT := Finset.mem_sdiff.mp hz.2
      have hzw := hW₂_sub_abc w hw (Finset.mem_inter.mpr ⟨hz.1, hzT.1⟩)
      exact hzT.2 hzw
    have h2 : ∑ w ∈ W₀ \ W₂, (G.neighborFinset w ∩ T).card ≤ (W₀ \ W₂).card := by
      calc ∑ w ∈ W₀ \ W₂, (G.neighborFinset w ∩ T).card
          ≤ ∑ _w ∈ W₀ \ W₂, 1 := Finset.sum_le_sum fun w hw => by
            have hw0 := (Finset.mem_sdiff.mp hw).1
            have hne : (G.neighborFinset w ∩ R).card ≠ 2 := fun heq =>
              (Finset.mem_sdiff.mp hw).2 (Finset.mem_filter.mpr ⟨hw0, heq⟩)
            have hle : (G.neighborFinset w ∩ T).card ≤ (G.neighborFinset w ∩ R).card :=
              Finset.card_le_card (Finset.inter_subset_inter_left (Finset.sdiff_subset : T ⊆ R))
            have hle2 := hW_le2 w hw0
            omega
        _ = (W₀ \ W₂).card := by simp
    have h3 : (W₀ \ W₂).card = 6 - W₂.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hW₂_sub, hW6]
    have hW2_le : W₂.card ≤ 6 := (Finset.card_le_card hW₂_sub).trans hW6.le
    omega
  omega

/-! ## 5. `4`-regular `n = 15`, distance-`3` case (budget `|D| + |R'| ≤ 7`) -/

/-- `4`-regular `n = 15` with a pair at distance exactly `3`: `8 ≤ Ls G`.
This mirrors `TheoremA_S4_N16_Final.fourReg_16_case3` (which has `R = 5, W₀ = 6`)
with the budget `|D| + |R'| ≤ 7` and `D₀` of size `4`. -/
private lemma fourReg_15_dist3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (h4reg : ∀ v : V, G.degree v = 4) (hn15 : Fintype.card V = 15)
    (x₀ y₀ : V) (hp3 : ∃ p : G.Walk x₀ y₀, p.length = 3)
    (hmin3 : ∀ q : G.Walk x₀ y₀, 3 ≤ q.length) :
    (8 : ℝ) ≤ Ls G := by
  obtain ⟨p, hp_len⟩ := hp3
  rcases p with _ | ⟨hxu, rest1⟩
  · simp at hp_len
  rcases rest1 with _ | ⟨huv, rest2⟩
  · simp at hp_len
  rcases rest2 with _ | ⟨hvy, rest3⟩
  · simp at hp_len
  cases rest3 with
  | cons _ _ => simp at hp_len
  | nil =>
  rename_i u v
  have hNxNy_disj : Disjoint (insert x₀ (G.neighborFinset x₀)) (insert y₀ (G.neighborFinset y₀)) := by
    rw [Finset.disjoint_left]
    intro z hzx hzy
    have h1 : ∃ p1 : G.Walk x₀ z, p1.length ≤ 1 := by
      rcases Finset.mem_insert.mp hzx with rfl | hzN
      · exact ⟨SimpleGraph.Walk.nil, by simp⟩
      · exact ⟨SimpleGraph.Walk.cons ((G.mem_neighborFinset x₀ z).mp hzN) .nil, by simp⟩
    have h2 : ∃ p2 : G.Walk z y₀, p2.length ≤ 1 := by
      rcases Finset.mem_insert.mp hzy with rfl | hzN
      · exact ⟨SimpleGraph.Walk.nil, by simp⟩
      · exact ⟨SimpleGraph.Walk.cons ((G.mem_neighborFinset y₀ z).mp hzN).symm .nil, by simp⟩
    obtain ⟨p1, hp1⟩ := h1
    obtain ⟨p2, hp2⟩ := h2
    have hq := hmin3 (p1.append p2)
    rw [SimpleGraph.Walk.length_append] at hq
    omega
  let D₀ : Finset V := {x₀, u, v, y₀}
  have hD₀_ne : D₀.Nonempty := ⟨x₀, Finset.mem_insert_self _ _⟩
  have hD₀_conn : (G.induce (D₀ : Set V)).Connected := by
    have c1 : (G.induce (({y₀} : Finset V) : Set V)).Connected :=
      connected_insert_star G y₀ ∅ fun _ h => absurd h (Finset.notMem_empty _)
    have c2 : (G.induce ((insert v ({y₀} : Finset V) : Finset V) : Set V)).Connected :=
      connected_insert_of_adj G {y₀} c1 v y₀ (Finset.mem_singleton_self y₀) hvy.symm
    have c3 : (G.induce ((insert u (insert v {y₀}) : Finset V) : Set V)).Connected :=
      connected_insert_of_adj G (insert v {y₀}) c2 u v (Finset.mem_insert_self v {y₀}) huv.symm
    exact connected_insert_of_adj G (insert u (insert v {y₀})) c3 x₀ u
      (Finset.mem_insert_self u _) hxu.symm
  have hD₀_card : D₀.card ≤ 4 :=
    card_insert_le_add x₀ _ (card_insert_le_add u _ (card_insert_le_add v {y₀} (by simp)))
  let S := insert x₀ (G.neighborFinset x₀) ∪ insert y₀ (G.neighborFinset y₀)
  have hx0_not : x₀ ∉ G.neighborFinset x₀ := fun h =>
    G.loopless.irrefl x₀ ((G.mem_neighborFinset x₀ x₀).mp h)
  have hy0_not : y₀ ∉ G.neighborFinset y₀ := fun h =>
    G.loopless.irrefl y₀ ((G.mem_neighborFinset y₀ y₀).mp h)
  have hS_card : S.card = 10 := by
    dsimp [S]
    rw [Finset.card_union_of_disjoint hNxNy_disj,
      Finset.card_insert_of_notMem hx0_not, G.card_neighborFinset_eq_degree, h4reg x₀,
      Finset.card_insert_of_notMem hy0_not, G.card_neighborFinset_eq_degree, h4reg y₀]
  let R := Finset.univ \ S
  have hR_card : R.card = 5 := by
    dsimp [R]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hn15, hS_card]
  let W₀ := (G.neighborFinset x₀).erase u ∪ (G.neighborFinset y₀).erase v
  have hW₀_disj : Disjoint ((G.neighborFinset x₀).erase u) ((G.neighborFinset y₀).erase v) :=
    Finset.disjoint_left.mpr fun z h1 h2 =>
      Finset.disjoint_left.mp hNxNy_disj
        (Finset.mem_insert_of_mem (Finset.mem_erase.mp h1).2)
        (Finset.mem_insert_of_mem (Finset.mem_erase.mp h2).2)
  have hu_Nx0 : u ∈ G.neighborFinset x₀ := (G.mem_neighborFinset x₀ u).mpr hxu
  have hv_Ny0 : v ∈ G.neighborFinset y₀ := (G.mem_neighborFinset y₀ v).mpr hvy.symm
  have hW₀_card : W₀.card = 6 := by
    dsimp [W₀]
    rw [Finset.card_union_of_disjoint hW₀_disj,
      Finset.card_erase_of_mem hu_Nx0, G.card_neighborFinset_eq_degree, h4reg x₀,
      Finset.card_erase_of_mem hv_Ny0, G.card_neighborFinset_eq_degree, h4reg y₀]
  have hW₀_adj_D₀ : ∀ w ∈ W₀, ∃ d ∈ D₀, G.Adj d w := fun w hw => by
    rcases Finset.mem_union.mp hw with h1 | h2
    · exact ⟨x₀, Finset.mem_insert_self _ _, (G.mem_neighborFinset x₀ w).mp (Finset.mem_erase.mp h1).2⟩
    · exact ⟨y₀, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))),
        (G.mem_neighborFinset y₀ w).mp (Finset.mem_erase.mp h2).2⟩
  have hW₀_sub_S : W₀ ⊆ S := fun w hw => by
    rcases Finset.mem_union.mp hw with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_erase.mp h1).2)
    · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_erase.mp h2).2)
  have hRW₀_disj : Disjoint R W₀ := Finset.disjoint_left.mpr fun z hzR hzW =>
    (Finset.mem_sdiff.mp hzR).2 (hW₀_sub_S hzW)
  have hR_no_x0y0 : ∀ r ∈ R, ¬ G.Adj x₀ r ∧ ¬ G.Adj y₀ r := fun r hr =>
    ⟨fun h => (Finset.mem_sdiff.mp hr).2 (Finset.mem_union_left _ (Finset.mem_insert_of_mem ((G.mem_neighborFinset x₀ r).mpr h))),
     fun h => (Finset.mem_sdiff.mp hr).2 (Finset.mem_union_right _ (Finset.mem_insert_of_mem ((G.mem_neighborFinset y₀ r).mpr h)))⟩
  have hV_split : ∀ z : V, z ∈ R ∨ z ∈ W₀ ∨ z ∈ D₀ := fun z => by
    by_cases hzS : z ∈ S
    · rcases Finset.mem_union.mp hzS with h1 | h2
      · rcases Finset.mem_insert.mp h1 with rfl | hzN
        · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · by_cases hzu : z = u
          · subst hzu; exact Or.inr (Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
          · exact Or.inr (Or.inl (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hzu, hzN⟩)))
      · rcases Finset.mem_insert.mp h2 with rfl | hzN
        · exact Or.inr (Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
        · by_cases hzv : z = v
          · subst hzv; exact Or.inr (Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
          · exact Or.inr (Or.inl (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hzv, hzN⟩)))
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzS⟩)
  let R' := R \ (G.neighborFinset u ∪ G.neighborFinset v)
  have hR'_sub : R' ⊆ R := Finset.sdiff_subset
  have hR'_undom : ∀ z : V, z ∉ D₀ → (∀ d ∈ D₀, ¬ G.Adj d z) → z ∈ R' := fun z hzD hno => by
    have hzR : z ∈ R := by
      by_contra hznot
      rcases hV_split z with hzR | hzW | hzD0
      · exact hznot hzR
      · obtain ⟨d, hd, hadj⟩ := hW₀_adj_D₀ z hzW
        exact hno d hd hadj
      · exact hzD hzD0
    refine Finset.mem_sdiff.mpr ⟨hzR, fun h => ?_⟩
    rcases Finset.mem_union.mp h with hu | hv
    · exact hno u (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) ((G.mem_neighborFinset u z).mp hu)
    · exact hno v (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) ((G.mem_neighborFinset v z).mp hv)
  have hR'_nbr : ∀ r ∈ R', G.neighborFinset r ⊆ R ∪ W₀ := fun r hr z hz => by
    have hrR := hR'_sub hr
    have hadj : G.Adj r z := (G.mem_neighborFinset r z).mp hz
    rcases hV_split z with hzR | hzW | hzD
    · exact Finset.mem_union_left _ hzR
    · exact Finset.mem_union_right _ hzW
    · exfalso
      rcases Finset.mem_insert.mp hzD with hzx | hzD
      · rw [hzx] at hadj; exact (hR_no_x0y0 r hrR).1 hadj.symm
      rcases Finset.mem_insert.mp hzD with hzu | hzD
      · rw [hzu] at hadj; exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_union_left _ ((G.mem_neighborFinset u r).mpr hadj.symm))
      rcases Finset.mem_insert.mp hzD with hzv | hzD
      · rw [hzv] at hadj; exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_union_right _ ((G.mem_neighborFinset v r).mpr hadj.symm))
      rw [Finset.mem_singleton.mp hzD] at hadj
      exact (hR_no_x0y0 r hrR).2 hadj.symm
  by_cases hR'3 : R'.card ≤ 3
  · exact ls_ge_8_of_cds_sup15 G hConn hn15 D₀ R' hD₀_ne hD₀_conn hR'_undom (by omega)
  by_cases hR'4 : R'.card = 4
  · have hdiff_card : (R \ R').card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hR'_sub, hR_card, hR'4]
    obtain ⟨r₀, hr₀_eq⟩ := Finset.card_eq_one.mp hdiff_card
    have hr₀_mem : r₀ ∈ R \ R' := hr₀_eq ▸ Finset.mem_singleton_self r₀
    have hr₀R : r₀ ∈ R := (Finset.mem_sdiff.mp hr₀_mem).1
    have hr₀_adj_D₀ : ∃ d ∈ D₀, G.Adj d r₀ := by
      have h1 := (Finset.mem_sdiff.mp hr₀_mem).2
      dsimp [R'] at h1
      rw [Finset.mem_sdiff, not_and, not_not] at h1
      rcases Finset.mem_union.mp (h1 hr₀R) with hu | hv
      · exact ⟨u, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), (G.mem_neighborFinset u r₀).mp hu⟩
      · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), (G.mem_neighborFinset v r₀).mp hv⟩
    have hR_eq : R = insert r₀ R' := by
      have h1 := (Finset.sdiff_union_of_subset hR'_sub).symm
      rwa [hr₀_eq, Finset.singleton_union] at h1
    let W₁ := insert r₀ W₀
    have hW₁_adj_D₀ : ∀ t ∈ W₁, ∃ d ∈ D₀, G.Adj d t := fun t ht => by
      rcases Finset.mem_insert.mp ht with rfl | htW
      · exact hr₀_adj_D₀
      · exact hW₀_adj_D₀ t htW
    have hW₁_card : W₁.card = 7 := by
      have hr₀_notW : r₀ ∉ W₀ := Finset.disjoint_left.mp hRW₀_disj hr₀R
      dsimp [W₁]; rw [Finset.card_insert_of_notMem hr₀_notW, hW₀_card]
    by_cases ht_hit2 : ∃ t ∈ W₁, 2 ≤ (G.neighborFinset t ∩ R').card
    · obtain ⟨t, htW₁, ht2⟩ := ht_hit2
      obtain ⟨d, hd, hdt⟩ := hW₁_adj_D₀ t htW₁
      let D := insert t D₀
      have hDconn := connected_insert_of_adj G D₀ hD₀_conn t d hd hdt
      have hDcard : D.card ≤ 5 := card_insert_le_add t D₀ hD₀_card
      let R'' := R' \ G.neighborFinset t
      have hR''_card : R''.card ≤ 2 := by
        have h1 := Finset.card_sdiff_add_card_inter R' (G.neighborFinset t)
        rw [Finset.inter_comm] at h1
        dsimp only [R'']; omega
      refine ls_ge_8_of_cds_sup15 G hConn hn15 D R'' ⟨t, Finset.mem_insert_self _ _⟩ hDconn ?_ (by omega)
      intro z hzD hno
      have hzR' := hR'_undom z (fun h => hzD (Finset.mem_insert_of_mem h))
        (fun d' hd' => hno d' (Finset.mem_insert_of_mem hd'))
      exact Finset.mem_sdiff.mpr ⟨hzR', fun hzN =>
        hno t (Finset.mem_insert_self _ _) ((G.mem_neighborFinset t z).mp hzN)⟩
    by_cases hex_r1 : ∃ r₁ ∈ R', (∃ t ∈ W₁, G.Adj t r₁) ∧ 2 ≤ (G.neighborFinset r₁ ∩ R').card
    · obtain ⟨r₁, hr₁R', ⟨t, htW₁, htr₁⟩, hr₁2⟩ := hex_r1
      obtain ⟨d, hd, hdt⟩ := hW₁_adj_D₀ t htW₁
      let D₁ := insert t D₀
      have hD₁_conn := connected_insert_of_adj G D₀ hD₀_conn t d hd hdt
      let D := insert r₁ D₁
      have hD_conn := connected_insert_of_adj G D₁ hD₁_conn r₁ t (Finset.mem_insert_self _ _) htr₁
      have hD_card : D.card ≤ 6 := card_insert_le_add r₁ D₁ (card_insert_le_add t D₀ hD₀_card)
      let R'' := R' \ insert r₁ (G.neighborFinset r₁ ∩ R')
      have hR''_card : R''.card ≤ 1 := by
        have hr₁_not : r₁ ∉ G.neighborFinset r₁ ∩ R' := fun h =>
          G.loopless.irrefl r₁ ((G.mem_neighborFinset r₁ r₁).mp (Finset.mem_inter.mp h).1)
        have hsub : insert r₁ (G.neighborFinset r₁ ∩ R') ⊆ R' :=
          Finset.insert_subset hr₁R' Finset.inter_subset_right
        have h1 := Finset.card_sdiff_add_card_inter R' (insert r₁ (G.neighborFinset r₁ ∩ R'))
        rw [Finset.inter_eq_right.mpr hsub, Finset.card_insert_of_notMem hr₁_not] at h1
        dsimp only [R'']; omega
      refine ls_ge_8_of_cds_sup15 G hConn hn15 D R'' ⟨r₁, Finset.mem_insert_self _ _⟩ hD_conn ?_ (by omega)
      intro z hzD hno
      have hzR' := hR'_undom z (fun h => hzD (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))
        (fun d' hd' => hno d' (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hd')))
      refine Finset.mem_sdiff.mpr ⟨hzR', fun hmem => ?_⟩
      rcases Finset.mem_insert.mp hmem with rfl | hN
      · exact hzD (Finset.mem_insert_self _ _)
      · exact hno r₁ (Finset.mem_insert_self _ _) ((G.mem_neighborFinset r₁ z).mp (Finset.mem_inter.mp hN).1)
    push Not at ht_hit2 hex_r1
    exfalso
    have hW₁_le1 : ∀ t ∈ W₁, (G.neighborFinset t ∩ R').card ≤ 1 := fun t ht => by have := ht_hit2 t ht; omega
    have hdisj_R'W₁ : Disjoint R' W₁ := by
      rw [Finset.disjoint_insert_right]
      exact ⟨(Finset.mem_sdiff.mp hr₀_mem).2, Finset.disjoint_of_subset_left hR'_sub hRW₀_disj⟩
    have hR'_nbr_W₁ : ∀ r ∈ R', G.neighborFinset r ⊆ R' ∪ W₁ := fun r hr z hz => by
      rcases Finset.mem_union.mp (hR'_nbr r hr hz) with hzR | hzW
      · rw [hR_eq, Finset.mem_insert] at hzR
        rcases hzR with rfl | hzR'
        · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
        · exact Finset.mem_union_left _ hzR'
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hzW)
    have hR'_W₁_ge3 : ∀ r ∈ R', 3 ≤ (G.neighborFinset r ∩ W₁).card := fun r hr => by
      have hsp := deg4_split_two G (h4reg r) hdisj_R'W₁ (hR'_nbr_W₁ r hr)
      have hpos_W₁ : 1 ≤ (G.neighborFinset r ∩ W₁).card := by
        have hr_not : r ∉ G.neighborFinset r ∩ R' := fun h =>
          G.loopless.irrefl r ((G.mem_neighborFinset r r).mp (Finset.mem_inter.mp h).1)
        have hle3 : (G.neighborFinset r ∩ R').card ≤ 3 := by
          have hsub : G.neighborFinset r ∩ R' ⊆ R'.erase r := fun z hz =>
            Finset.mem_erase.mpr ⟨fun heq => hr_not (heq ▸ hz), (Finset.mem_inter.mp hz).2⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hr, hR'4] at hle
          exact hle
        omega
      obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos_W₁
      rw [Finset.mem_inter] at ht
      have hlt2 := hex_r1 r hr ⟨t, ht.2, ((G.mem_neighborFinset r t).mp ht.1).symm⟩
      omega
    have hsum_lo : 12 ≤ ∑ r ∈ R', (G.neighborFinset r ∩ W₁).card := by
      have h1 : ∑ _r ∈ R', 3 ≤ ∑ r ∈ R', (G.neighborFinset r ∩ W₁).card := Finset.sum_le_sum hR'_W₁_ge3
      simp [hR'4] at h1; exact h1
    have hsum_hi : ∑ t ∈ W₁, (G.neighborFinset t ∩ R').card ≤ 7 := by
      calc ∑ t ∈ W₁, (G.neighborFinset t ∩ R').card ≤ ∑ _t ∈ W₁, 1 := Finset.sum_le_sum hW₁_le1
        _ = 7 := by simp [hW₁_card]
    rw [sum_inter_card_eq G R' W₁] at hsum_lo
    omega
  · have hR'_card_le : R'.card ≤ 5 := (Finset.card_le_card hR'_sub).trans hR_card.le
    have hR'5 : R'.card = 5 := by omega
    have hR'_eq_R : R' = R := Finset.eq_of_subset_of_card_le hR'_sub (by rw [hR_card, hR'5])
    have hR_nbr : ∀ r ∈ R, G.neighborFinset r ⊆ R ∪ W₀ := fun r hr => hR'_nbr r (hR'_eq_R ▸ hr)
    by_cases hw_hit3 : ∃ w₁ ∈ W₀, 3 ≤ (G.neighborFinset w₁ ∩ R).card
    · obtain ⟨w₁, hw₁W, hw₁3⟩ := hw_hit3
      obtain ⟨d, hd, hdw₁⟩ := hW₀_adj_D₀ w₁ hw₁W
      let D := insert w₁ D₀
      have hD_conn := connected_insert_of_adj G D₀ hD₀_conn w₁ d hd hdw₁
      have hD_card : D.card ≤ 5 := card_insert_le_add w₁ D₀ hD₀_card
      let R'' := R \ G.neighborFinset w₁
      have hR''_card : R''.card ≤ 2 := by
        have h1 := Finset.card_sdiff_add_card_inter R (G.neighborFinset w₁)
        rw [Finset.inter_comm] at h1
        dsimp only [R'']; omega
      refine ls_ge_8_of_cds_sup15 G hConn hn15 D R'' ⟨w₁, Finset.mem_insert_self _ _⟩ hD_conn ?_ (by omega)
      intro z hzD hno
      have hzR : z ∈ R := hR'_eq_R ▸ hR'_undom z (fun h => hzD (Finset.mem_insert_of_mem h))
        (fun d' hd' => hno d' (Finset.mem_insert_of_mem hd'))
      exact Finset.mem_sdiff.mpr ⟨hzR, fun hzN =>
        hno w₁ (Finset.mem_insert_self _ _) ((G.mem_neighborFinset w₁ z).mp hzN)⟩
    by_cases hex_deg4 : ∃ r₀ ∈ R, (G.neighborFinset r₀ ∩ R).card = 4
    · obtain ⟨r₀, hr₀R, hr₀4⟩ := hex_deg4
      have hr₀_all : R.erase r₀ ⊆ G.neighborFinset r₀ ∩ R := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm.subset
        · intro z hz
          exact Finset.mem_erase.mpr ⟨fun heq => by
            subst heq; exact G.loopless.irrefl z ((G.mem_neighborFinset z z).mp (Finset.mem_inter.mp hz).1),
            (Finset.mem_inter.mp hz).2⟩
        · rw [Finset.card_erase_of_mem hr₀R, hR_card, hr₀4]
      have hR_not_univ : R ≠ Finset.univ := fun heq => by
        have := congrArg Finset.card heq; rw [Finset.card_univ, hn15, hR_card] at this; omega
      obtain ⟨r₁, hr₁R, w₁, hw₁_notR, hr₁w₁⟩ :=
        exists_edge_out_of_finset G hConn R ⟨r₀, hr₀R⟩ hR_not_univ
      have hw₁W : w₁ ∈ W₀ := by
        rcases Finset.mem_union.mp (hR_nbr r₁ hr₁R ((G.mem_neighborFinset r₁ w₁).mpr hr₁w₁)) with h | h
        · exact absurd h hw₁_notR
        · exact h
      have hr₁_ne_r₀ : r₁ ≠ r₀ := by
        rintro rfl
        have hsp := deg4_split_two G (h4reg r₁) hRW₀_disj (hR_nbr r₁ hr₁R)
        have hpos : 1 ≤ (G.neighborFinset r₁ ∩ W₀).card := Finset.card_pos.mpr
          ⟨w₁, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset r₁ w₁).mpr hr₁w₁, hw₁W⟩⟩
        omega
      have hr₁r₀ : G.Adj r₁ r₀ := by
        have hmem := hr₀_all (Finset.mem_erase.mpr ⟨hr₁_ne_r₀, hr₁R⟩)
        exact ((G.mem_neighborFinset r₀ r₁).mp (Finset.mem_inter.mp hmem).1).symm
      obtain ⟨d, hd, hdw₁⟩ := hW₀_adj_D₀ w₁ hw₁W
      let D₁ := insert w₁ D₀
      have hD₁_conn := connected_insert_of_adj G D₀ hD₀_conn w₁ d hd hdw₁
      let D₂ := insert r₁ D₁
      have hD₂_conn := connected_insert_of_adj G D₁ hD₁_conn r₁ w₁ (Finset.mem_insert_self _ _) hr₁w₁.symm
      let D := insert r₀ D₂
      have hD_conn := connected_insert_of_adj G D₂ hD₂_conn r₀ r₁ (Finset.mem_insert_self _ _) hr₁r₀
      have hD_card : D.card ≤ 7 :=
        card_insert_le_add r₀ D₂ (card_insert_le_add r₁ D₁ (card_insert_le_add w₁ D₀ hD₀_card))
      refine ls_ge_8_of_cds_sup15 G hConn hn15 D ∅ ⟨r₀, Finset.mem_insert_self _ _⟩ hD_conn ?_ (by simp; omega)
      intro z hzD hno
      exfalso
      have hzR : z ∈ R := hR'_eq_R ▸ hR'_undom z
        (fun h => hzD (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))))
        (fun d' hd' => hno d' (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hd'))))
      have hzr₀ : z ≠ r₀ := fun h => hzD (h ▸ Finset.mem_insert_self _ _)
      have hmem := hr₀_all (Finset.mem_erase.mpr ⟨hzr₀, hzR⟩)
      exact hno r₀ (Finset.mem_insert_self _ _) ((G.mem_neighborFinset r₀ z).mp (Finset.mem_inter.mp hmem).1)
    by_cases hex_deg3 : ∃ r₀ ∈ R, (G.neighborFinset r₀ ∩ R).card = 3
    · obtain ⟨r₀, hr₀R, hr₀3⟩ := hex_deg3
      have hsp := deg4_split_two G (h4reg r₀) hRW₀_disj (hR_nbr r₀ hr₀R)
      have hw_pos : 1 ≤ (G.neighborFinset r₀ ∩ W₀).card := by omega
      obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp hw_pos
      rw [Finset.mem_inter] at hw₁
      obtain ⟨d, hd, hdw₁⟩ := hW₀_adj_D₀ w₁ hw₁.2
      let D₁ := insert w₁ D₀
      have hD₁_conn := connected_insert_of_adj G D₀ hD₀_conn w₁ d hd hdw₁
      let D := insert r₀ D₁
      have hD_conn := connected_insert_of_adj G D₁ hD₁_conn r₀ w₁ (Finset.mem_insert_self _ _)
        ((G.mem_neighborFinset r₀ w₁).mp hw₁.1).symm
      have hD_card : D.card ≤ 6 := card_insert_le_add r₀ D₁ (card_insert_le_add w₁ D₀ hD₀_card)
      let R'' := R \ insert r₀ (G.neighborFinset r₀ ∩ R)
      have hR''_card : R''.card = 1 := by
        have hr₀_not : r₀ ∉ G.neighborFinset r₀ ∩ R := fun h =>
          G.loopless.irrefl r₀ ((G.mem_neighborFinset r₀ r₀).mp (Finset.mem_inter.mp h).1)
        have hsub : insert r₀ (G.neighborFinset r₀ ∩ R) ⊆ R := Finset.insert_subset hr₀R Finset.inter_subset_right
        dsimp [R'']
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_insert_of_notMem hr₀_not, hR_card, hr₀3]
      refine ls_ge_8_of_cds_sup15 G hConn hn15 D R'' ⟨r₀, Finset.mem_insert_self _ _⟩ hD_conn ?_ (by omega)
      intro z hzD hno
      have hzR : z ∈ R := hR'_eq_R ▸ hR'_undom z (fun h => hzD (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))
        (fun d' hd' => hno d' (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hd')))
      refine Finset.mem_sdiff.mpr ⟨hzR, fun hzC => ?_⟩
      rcases Finset.mem_insert.mp hzC with rfl | hzN
      · exact hzD (Finset.mem_insert_self _ _)
      · exact hno r₀ (Finset.mem_insert_self _ _) ((G.mem_neighborFinset r₀ z).mp (Finset.mem_inter.mp hzN).1)
    push Not at hw_hit3 hex_deg4 hex_deg3
    have hR_le2 : ∀ r ∈ R, (G.neighborFinset r ∩ R).card ≤ 2 := fun r hr => by
      have hle4 : (G.neighborFinset r ∩ R).card ≤ 4 := by
        have := Finset.card_le_card (Finset.inter_subset_left : G.neighborFinset r ∩ R ⊆ G.neighborFinset r)
        rw [G.card_neighborFinset_eq_degree, h4reg r] at this; exact this
      have hne4 := hex_deg4 r hr
      have hne3 := hex_deg3 r hr
      omega
    have hW_le2 : ∀ w ∈ W₀, (G.neighborFinset w ∩ R).card ≤ 2 := fun w hw => by have := hw_hit3 w hw; omega
    obtain ⟨w₁, hw₁W, w₂, hw₂W, hcov4⟩ :=
      exists_two_W0_cover_four_of_five G h4reg R W₀ hR_card hW₀_card hRW₀_disj hR_nbr hR_le2 hW_le2
    obtain ⟨d₁, hd₁, hd₁w₁⟩ := hW₀_adj_D₀ w₁ hw₁W
    obtain ⟨d₂, hd₂, hd₂w₂⟩ := hW₀_adj_D₀ w₂ hw₂W
    let D₁ := insert w₁ D₀
    have hD₁_conn := connected_insert_of_adj G D₀ hD₀_conn w₁ d₁ hd₁ hd₁w₁
    let D := insert w₂ D₁
    have hD_conn := connected_insert_of_adj G D₁ hD₁_conn w₂ d₂ (Finset.mem_insert_of_mem hd₂) hd₂w₂
    have hD_card : D.card ≤ 6 := card_insert_le_add w₂ D₁ (card_insert_le_add w₁ D₀ hD₀_card)
    let R'' := R \ (G.neighborFinset w₁ ∪ G.neighborFinset w₂)
    have hR''_card : R''.card ≤ 1 := by
      have h1 := Finset.card_sdiff_add_card_inter R (G.neighborFinset w₁ ∪ G.neighborFinset w₂)
      rw [Finset.inter_comm] at h1
      dsimp only [R'']; omega
    refine ls_ge_8_of_cds_sup15 G hConn hn15 D R'' ⟨w₂, Finset.mem_insert_self _ _⟩ hD_conn ?_ (by omega)
    intro z hzD hno
    have hzR : z ∈ R := hR'_eq_R ▸ hR'_undom z (fun h => hzD (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))
      (fun d' hd' => hno d' (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hd')))
    refine Finset.mem_sdiff.mpr ⟨hzR, fun hzN => ?_⟩
    rcases Finset.mem_union.mp hzN with hz1 | hz2
    · exact hno w₁ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) ((G.mem_neighborFinset w₁ z).mp hz1)
    · exact hno w₂ (Finset.mem_insert_self _ _) ((G.mem_neighborFinset w₂ z).mp hz2)

/-! ## 5d. `4`-regular `n = 15`, distance-`≥ 4` case (budget `|D| + |R'| ≤ 7`) -/

/-- The single remaining subcase of the `4`-regular `n = 15` distance-`≥4` proof: after the
`|R'| ≤ 2`, `hw_hit3` and `hex_deg3` branches are closed, the only open configuration is
`R' = R` with `∀ r ∈ R, |N(r)∩R| ≤ 2` and `∀ w ∈ W₀, |N(w)∩R| ≤ 2`.

**Regularity is essential.**  The abstract exhaustive search over this configuration shows
non-`4`-regular counterexamples exist, and every known proof route (the `u`/`v`/`w` degree
equations, the `a*`/`b*` bad-vertex analysis, the `e_RR = 2 + e_AA + e_BB` double count)
uses `∀ v, G.degree v = 4`.  Connectivity and `|V| = 15` are needed for the CDS absorption
(`ls_ge_8_of_cds_sup15`).  The hypothesis therefore takes all three. -/
def fourReg15FinalSubcase (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.Connected → Fintype.card V = 15 → (∀ z : V, G.degree z = 4) →
  ∀ (x₀ u w v y : V),
    G.Adj x₀ u → G.Adj u w → G.Adj w v → G.Adj v y →
    (∀ q : G.Walk x₀ y, 4 ≤ q.length) →
    ∀ (R W₀ : Finset V),
      R = Finset.univ \ (insert w (insert x₀ (G.neighborFinset x₀) ∪ insert y (G.neighborFinset y))) →
      W₀ = (G.neighborFinset x₀).erase u ∪ (G.neighborFinset y).erase v →
      R.card = 4 → W₀.card = 6 →
      (∀ r ∈ R, G.neighborFinset r ⊆ R ∪ W₀) →
      (∀ r ∈ R, (G.neighborFinset r ∩ R).card ≤ 2) →
      (∀ w ∈ W₀, (G.neighborFinset w ∩ R).card ≤ 2) →
      (8 : ℝ) ≤ Ls G

/-! ## 5d'. Proof of `fourReg15FinalSubcase` (M1 → M2 → M3) -/

private lemma insert_union_comm {α : Type*} [DecidableEq α] (t : α) (D S : Finset α) :
    D ∪ insert t S = insert t (D ∪ S) := by
  ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto

private lemma two_subsets_of_three_cover {α : Type*} [DecidableEq α]
    (X : Finset α) (hX3 : X.card = 3) (A B : Finset α)
    (hA : A ⊆ X) (hB : B ⊆ X) (hA2 : A.card = 2) (hB2 : B.card = 2) (hne : A ≠ B) :
    A ∪ B = X := by
  have hABsub : A ∪ B ⊆ X := by rw [Finset.union_subset_iff]; exact ⟨hA, hB⟩
  have hcap_le1 : (A ∩ B).card ≤ 1 := by
    by_contra hc
    have hle2 : (A ∩ B).card ≤ 2 := by
      calc (A ∩ B).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
        _ = 2 := hA2
    have hc_ge2 : 2 ≤ (A ∩ B).card := Nat.succ_le_of_lt (Nat.lt_of_not_ge hc)
    have hc2 : (A ∩ B).card = 2 := le_antisymm hle2 hc_ge2
    have hABeqA : A ∩ B = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hA2, hc2])
    have hABeqB : A ∩ B = B := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hB2, hc2])
    exact hne (hABeqA.symm.trans hABeqB)
  have hcu := Finset.card_union_add_card_inter A B
  have hcard : (A ∪ B).card = 3 := by
    have hle : (A ∪ B).card ≤ 3 := by
      calc (A ∪ B).card ≤ X.card := Finset.card_le_card hABsub
        _ = 3 := hX3
    have hcap := hcap_le1
    have hsum4 : A.card + B.card = 4 := by rw [hA2, hB2]
    omega
  have hcardle : X.card ≤ (A ∪ B).card := by omega
  exact Finset.eq_of_subset_of_card_le hABsub hcardle

private lemma sum_inter_filter_eq {α : Type*} [DecidableEq α]
    (X I : Finset α) (C : α → Finset α) :
    (∑ i ∈ I, (C i ∩ X).card) = ∑ x ∈ X, (I.filter (fun i => x ∈ C i)).card := by
  calc (∑ i ∈ I, (C i ∩ X).card)
      = ∑ i ∈ I, ∑ x ∈ X, (if x ∈ C i then 1 else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.card_filter]
          apply congrArg Finset.card
          ext x; simp only [Finset.mem_inter, Finset.mem_filter]; tauto
    _ = ∑ x ∈ X, ∑ i ∈ I, (if x ∈ C i then 1 else 0) := Finset.sum_comm
    _ = ∑ x ∈ X, (I.filter (fun i => x ∈ C i)).card := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.card_filter]

/- M2 abstract: X of size 3, I of size 5, each x covered ≥2, each |C i ∩ X| ≤ 2 ⟹ a pair covers X. -/
private lemma exists_pair_cover_three {α : Type*} [DecidableEq α]
    (X I : Finset α) (hX3 : X.card = 3) (hI5 : I.card = 5)
    (C : α → Finset α)
    (hC_le2 : ∀ i ∈ I, (C i ∩ X).card ≤ 2)
    (hcover : ∀ x ∈ X, 2 ≤ (I.filter (fun i => x ∈ C i)).card) :
    ∃ i₁ ∈ I, ∃ i₂ ∈ I, i₁ ≠ i₂ ∧ X ⊆ C i₁ ∪ C i₂ := by
  by_cases htwo : ∃ i₁ ∈ I, ∃ i₂ ∈ I, (C i₁ ∩ X).card = 2 ∧ (C i₂ ∩ X).card = 2 ∧ C i₁ ∩ X ≠ C i₂ ∩ X
  · obtain ⟨i₁, hi₁, i₂, hi₂, h1, h2, hne⟩ := htwo
    refine ⟨i₁, hi₁, i₂, hi₂, ?_, ?_⟩
    · intro heq; subst heq; exact hne rfl
    · rw [← two_subsets_of_three_cover X hX3 (C i₁ ∩ X) (C i₂ ∩ X)
          Finset.inter_subset_right Finset.inter_subset_right h1 h2 hne]
      exact fun x hx => by
        rcases Finset.mem_union.mp hx with h | h
        · exact Finset.mem_union_left _ (Finset.mem_inter.mp h).1
        · exact Finset.mem_union_right _ (Finset.mem_inter.mp h).1
  · push_neg at htwo
    by_cases hexist : ∃ i ∈ I, (C i ∩ X).card = 2
    · obtain ⟨i₀, hi₀, hS2⟩ := hexist
      have hsub : C i₀ ∩ X ⊆ X := Finset.inter_subset_right
      have hdiff : (X \ (C i₀ ∩ X)).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hS2]
        omega
      obtain ⟨c, hc_sing⟩ := Finset.card_eq_one.mp hdiff
      have hc_mem : c ∈ X \ (C i₀ ∩ X) := hc_sing ▸ Finset.mem_singleton_self c
      have hcX : c ∈ X := (Finset.mem_sdiff.mp hc_mem).1
      have hc_notS : c ∉ C i₀ ∩ X := (Finset.mem_sdiff.mp hc_mem).2
      have hc_cover : 2 ≤ (I.filter (fun i => c ∈ C i)).card := hcover c hcX
      obtain ⟨i₃, hi₃⟩ := Finset.card_pos.mp (by omega : 0 < (I.filter (fun i => c ∈ C i)).card)
      rw [Finset.mem_filter] at hi₃
      have hi₃_ne : i₃ ≠ i₀ := by
        intro heq; subst heq
        exact hc_notS (Finset.mem_inter.mpr ⟨hi₃.2, hcX⟩)
      have hS_union_c : (C i₀ ∩ X) ∪ ({c} : Finset α) = X := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          rcases Finset.mem_union.mp hx with hxS | hxc
          · exact hsub hxS
          · rw [Finset.mem_singleton.mp hxc]; exact hcX
        · have hdisj : Disjoint (C i₀ ∩ X) ({c} : Finset α) := Finset.disjoint_singleton_right.mpr hc_notS
          have hcS : ((C i₀ ∩ X) ∪ ({c} : Finset α)).card = 3 := by
            rw [Finset.card_union_of_disjoint hdisj, hS2, Finset.card_singleton]
          omega
      refine ⟨i₀, hi₀, i₃, hi₃.1, hi₃_ne.symm, ?_⟩
      intro x hx
      have hx_union : x ∈ (C i₀ ∩ X) ∪ ({c} : Finset α) := by rw [hS_union_c]; exact hx
      rcases Finset.mem_union.mp hx_union with hxS | hxc
      · exact Finset.mem_union_left _ (Finset.mem_inter.mp hxS).1
      · rw [Finset.mem_singleton.mp hxc]
        exact Finset.mem_union_right _ hi₃.2
    · push_neg at hexist
      have hle1 : ∀ i ∈ I, (C i ∩ X).card ≤ 1 := fun i hi => by
        have hne2 := hexist i hi
        have hle2 := hC_le2 i hi
        omega
      have hsum_le : (∑ i ∈ I, (C i ∩ X).card) ≤ 5 := by
        calc (∑ i ∈ I, (C i ∩ X).card) ≤ ∑ _i ∈ I, (1 : ℕ) :=
            Finset.sum_le_sum (fun i hi => hle1 i hi)
          _ = I.card := by simp
          _ = 5 := hI5
      have hsum_ge : 6 ≤ ∑ i ∈ I, (C i ∩ X).card := by
        rw [sum_inter_filter_eq]
        have hsix : (∑ _x ∈ X, (2 : ℕ)) = 6 := by simp [hX3]
        rw [← hsix]
        exact Finset.sum_le_sum (fun x hx => hcover x hx)
      omega

/- M2 abstract: X of size 4, I of size 4, each x covered ≥2, each |C i ∩ X| ≤ 2 ⟹ a pair covers X. -/
private lemma exists_pair_cover_four {α : Type*} [DecidableEq α]
    (X I : Finset α) (hX4 : X.card = 4) (hI4 : I.card = 4)
    (C : α → Finset α)
    (hC_le2 : ∀ i ∈ I, (C i ∩ X).card ≤ 2)
    (hcover : ∀ x ∈ X, 2 ≤ (I.filter (fun i => x ∈ C i)).card) :
    ∃ i₁ ∈ I, ∃ i₂ ∈ I, i₁ ≠ i₂ ∧ X ⊆ C i₁ ∪ C i₂ := by
  have hsum_ge : 8 ≤ ∑ i ∈ I, (C i ∩ X).card := by
    rw [sum_inter_filter_eq]
    have height : (∑ _x ∈ X, (2 : ℕ)) = 8 := by simp [hX4]
    rw [← height]
    exact Finset.sum_le_sum (fun x hx => hcover x hx)
  have hsum_le : (∑ i ∈ I, (C i ∩ X).card) ≤ 8 := by
    calc (∑ i ∈ I, (C i ∩ X).card) ≤ ∑ _i ∈ I, (2 : ℕ) :=
        Finset.sum_le_sum (fun i hi => hC_le2 i hi)
      _ = 8 := by simp [hI4]
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
  have hIerase3 : (I.erase i₀).card = 3 := by
    rw [Finset.card_erase_of_mem hi₀, hI4]
  have hS2 : (C i₀ ∩ X).card = 2 := by
    have hle := hC_le2 i₀ hi₀
    by_contra hlt
    have hlt1 : (C i₀ ∩ X).card ≤ 1 := by omega
    have hrest_le6 : (∑ j ∈ I.erase i₀, (C j ∩ X).card) ≤ 6 := by
      calc (∑ j ∈ I.erase i₀, (C j ∩ X).card) ≤ ∑ _j ∈ I.erase i₀, (2 : ℕ) :=
          Finset.sum_le_sum (fun j hj => hC_le2 j (Finset.mem_erase.mp hj).2)
        _ = 2 * (I.erase i₀).card := by simp [mul_comm]
        _ = 6 := by rw [hIerase3]
    have hI_eq : I = insert i₀ (I.erase i₀) := (Finset.insert_erase hi₀).symm
    have hsum_decomp : (∑ j ∈ I, (C j ∩ X).card) = (C i₀ ∩ X).card + ∑ j ∈ I.erase i₀, (C j ∩ X).card := by
      conv_lhs => rw [hI_eq]
      rw [Finset.sum_insert (Finset.notMem_erase i₀ I)]
    have hsum_le7 : (∑ j ∈ I, (C j ∩ X).card) ≤ 7 := by
      rw [hsum_decomp]
      omega
    omega
  have hsub : C i₀ ∩ X ⊆ X := Finset.inter_subset_right
  have hdiff : (X \ (C i₀ ∩ X)).card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hS2]
    omega
  obtain ⟨c, d, hcd, hdiff_eq⟩ := Finset.card_eq_two.mp hdiff
  have hc_mem : c ∈ X \ (C i₀ ∩ X) := hdiff_eq ▸ Finset.mem_insert_self _ _
  have hd_mem : d ∈ X \ (C i₀ ∩ X) := hdiff_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hcX : c ∈ X := (Finset.mem_sdiff.mp hc_mem).1
  have hdX : d ∈ X := (Finset.mem_sdiff.mp hd_mem).1
  have hc_notS : c ∉ C i₀ ∩ X := (Finset.mem_sdiff.mp hc_mem).2
  have hd_notS : d ∉ C i₀ ∩ X := (Finset.mem_sdiff.mp hd_mem).2
  have hc_cov : 2 ≤ (I.filter (fun i => c ∈ C i)).card := hcover c hcX
  have hd_cov : 2 ≤ (I.filter (fun i => d ∈ C i)).card := hcover d hdX
  have hc_not_i0 : i₀ ∉ I.filter (fun i => c ∈ C i) := by
    intro h; rw [Finset.mem_filter] at h; exact hc_notS (Finset.mem_inter.mpr ⟨h.2, hcX⟩)
  have hd_not_i0 : i₀ ∉ I.filter (fun i => d ∈ C i) := by
    intro h; rw [Finset.mem_filter] at h; exact hd_notS (Finset.mem_inter.mpr ⟨h.2, hdX⟩)
  have hc_erase : 2 ≤ ((I.erase i₀).filter (fun i => c ∈ C i)).card := by
    have hfilter : (I.erase i₀).filter (fun i => c ∈ C i) = I.filter (fun i => c ∈ C i) := by
      ext i
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨hne, hi⟩, hc⟩; exact ⟨hi, hc⟩
      · rintro ⟨hi, hc⟩
        refine ⟨⟨?_, hi⟩, hc⟩
        intro heq
        subst heq
        exact hc_not_i0 (Finset.mem_filter.mpr ⟨hi, hc⟩)
    rw [hfilter]; exact hc_cov
  have hd_erase : 2 ≤ ((I.erase i₀).filter (fun i => d ∈ C i)).card := by
    have hfilter : (I.erase i₀).filter (fun i => d ∈ C i) = I.filter (fun i => d ∈ C i) := by
      ext i
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨hne, hi⟩, hd⟩; exact ⟨hi, hd⟩
      · rintro ⟨hi, hd⟩
        refine ⟨⟨?_, hi⟩, hd⟩
        intro heq
        subst heq
        exact hd_not_i0 (Finset.mem_filter.mpr ⟨hi, hd⟩)
    rw [hfilter]; exact hd_cov
  have hshare : (((I.erase i₀).filter (fun i => c ∈ C i)) ∩ ((I.erase i₀).filter (fun i => d ∈ C i))).Nonempty := by
    apply Finset.card_pos.mp
    have h1 := Finset.card_union_add_card_inter ((I.erase i₀).filter (fun i => c ∈ C i)) ((I.erase i₀).filter (fun i => d ∈ C i))
    have hunion_le : (((I.erase i₀).filter (fun i => c ∈ C i)) ∪ ((I.erase i₀).filter (fun i => d ∈ C i))).card ≤ (I.erase i₀).card :=
      Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    omega
  obtain ⟨j, hj⟩ := hshare
  rw [Finset.mem_inter] at hj
  have hj_c : c ∈ C j := (Finset.mem_filter.mp hj.1).2
  have hj_d : d ∈ C j := (Finset.mem_filter.mp hj.2).2
  have hj_I : j ∈ I := (Finset.mem_erase.mp (Finset.mem_filter.mp hj.1).1).2
  have hj_ne : j ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hj.1).1).1
  have hcd_sub : ({c, d} : Finset α) ⊆ C j ∩ X := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨hj_c, hcX⟩
    · exact Finset.mem_inter.mpr ⟨hj_d, hdX⟩
  have hX_eq : (C i₀ ∩ X) ∪ ({c, d} : Finset α) = X := by
    have hsdiff : (X \ (C i₀ ∩ X)) ∪ (C i₀ ∩ X) = X :=
      Finset.sdiff_union_of_subset hsub
    rwa [hdiff_eq, Finset.union_comm] at hsdiff
  refine ⟨i₀, hi₀, j, hj_I, hj_ne.symm, ?_⟩
  intro x hx
  have hx' : x ∈ (C i₀ ∩ X) ∪ ({c, d} : Finset α) := by rw [hX_eq]; exact hx
  rcases Finset.mem_union.mp hx' with hxS | hxcd
  · exact Finset.mem_union_left _ (Finset.mem_inter.mp hxS).1
  · exact Finset.mem_union_right _ (Finset.mem_inter.mp (hcd_sub hxcd)).1

/-- Any `x₀`–`y` walk of length `≤ 3` contradicts `hmin4 : 4 ≤ length`. -/
private lemma short_walk_false (G : SimpleGraph V) {x₀ y : V}
    (hmin4 : ∀ q : G.Walk x₀ y, 4 ≤ q.length) (p : G.Walk x₀ y)
    (hp : p.length ≤ 3) : False := by
  have hq := hmin4 p
  omega

/-- If `D` is connected and every `t ∈ T` is adjacent to some vertex of `D`, then `D ∪ T` is connected. -/
private lemma connected_union_attach (G : SimpleGraph V) [DecidableRel G.Adj]
    (D T : Finset V) (hDconn : (G.induce (D : Set V)).Connected)
    (hattach : ∀ t ∈ T, ∃ d ∈ D, G.Adj d t) :
    (G.induce ((D ∪ T : Finset V) : Set V)).Connected := by
  classical
  have hmain : ∀ S, S ⊆ T → (G.induce ((D ∪ S : Finset V) : Set V)).Connected := by
    intro S
    refine Finset.induction_on S ?base ?step
    · intro _
      rw [Finset.union_empty]
      exact hDconn
    · intro t S' ht_not hih hS
      have hS'T : S' ⊆ T := fun x hx => hS (Finset.mem_insert_of_mem hx)
      have hS'conn : (G.induce ((D ∪ S' : Finset V) : Set V)).Connected := hih hS'T
      have htT : t ∈ T := hS (Finset.mem_insert_self _ _)
      obtain ⟨d, hd, hdt⟩ := hattach t htT
      have hd_union : d ∈ D ∪ S' := Finset.mem_union_left _ hd
      have hconn' : (G.induce ((insert t (D ∪ S') : Finset V) : Set V)).Connected :=
        connected_insert_of_adj G (D ∪ S') hS'conn t d hd_union hdt
      have hswap : insert t (D ∪ S') = D ∪ insert t S' := (Finset.union_insert t D S').symm
      exact hswap ▸ hconn'
  exact hmain T (fun _ h => h)

/-- If `F ⊆ N a` and `insert w R` is disjoint from `F`, then `|N a ∩ (insert w R)| ≤ 4 - |F|`. -/
private lemma wR_card_le_of_fixed_nbrs (G : SimpleGraph V) [DecidableRel G.Adj]
    {a : V} (F R : Finset V) (w : V)
    (hdeg : G.degree a = 4)
    (hsubF : F ⊆ G.neighborFinset a)
    (hdisj : Disjoint (insert w R) F) :
    (G.neighborFinset a ∩ (insert w R)).card ≤ 4 - F.card := by
  have hdisj' : Disjoint (G.neighborFinset a ∩ (insert w R)) F :=
    Finset.disjoint_of_subset_left Finset.inter_subset_right hdisj
  have hsub' : (G.neighborFinset a ∩ (insert w R)) ∪ F ⊆ G.neighborFinset a := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact (Finset.mem_inter.mp h).1
    · exact hsubF h
  have hcard := Finset.card_le_card hsub'
  rw [Finset.card_union_of_disjoint hdisj', G.card_neighborFinset_eq_degree, hdeg] at hcard
  omega

/-- `|s ∩ (insert w R)| = |s ∩ {w}| + |s ∩ R|` when `w ∉ R`. -/
private lemma inter_insert_card {α : Type*} [DecidableEq α]
    (s : Finset α) (w : α) (R : Finset α) (hw_not_R : w ∉ R) :
    (s ∩ insert w R).card = (s ∩ ({w} : Finset α)).card + (s ∩ R).card := by
  have hdistrib : s ∩ insert w R = (s ∩ ({w} : Finset α)) ∪ (s ∩ R) := by
    ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hdisj : Disjoint (s ∩ ({w} : Finset α)) (s ∩ R) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hxw : x = w := Finset.mem_singleton.mp (Finset.mem_inter.mp hx1).2
    have hxR : x ∈ R := (Finset.mem_inter.mp hx2).2
    exact hw_not_R (hxw.symm ▸ hxR)
  rw [hdistrib, Finset.card_union_of_disjoint hdisj]

/-- Three known distinct neighbours (outside `{w} ∪ R`) force `|N a ∩ R| ≤ 1`. -/
private lemma deg_R_le_of_three_nbrs (G : SimpleGraph V) [DecidableRel G.Adj]
    {a x₁ x₂ x₃ w : V} (R : Finset V)
    (hdeg : G.degree a = 4)
    (h1 : G.Adj x₁ a) (h2 : G.Adj x₂ a) (h3 : G.Adj x₃ a)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (hw1 : w ≠ x₁) (hw2 : w ≠ x₂) (hw3 : w ≠ x₃)
    (hR1 : x₁ ∉ R) (hR2 : x₂ ∉ R) (hR3 : x₃ ∉ R)
    (hw_not_R : w ∉ R) :
    (G.neighborFinset a ∩ R).card ≤ 1 := by
  have hsubF : ({x₁, x₂, x₃} : Finset V) ⊆ G.neighborFinset a := by
    intro t ht
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with h | h; · rw [h]; exact (G.mem_neighborFinset a x₁).mpr h1.symm
    rcases h with h | h; · rw [h]; exact (G.mem_neighborFinset a x₂).mpr h2.symm
    rw [h]; exact (G.mem_neighborFinset a x₃).mpr h3.symm
  have hcardF : ({x₁, x₂, x₃} : Finset V).card = 3 := by
    have hx1_not : x₁ ∉ ({x₂, x₃} : Finset V) := by
      intro hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h | h; exact h12 h; exact h13 h
    rw [Finset.card_insert_of_notMem hx1_not, Finset.card_pair h23]
  have hw_not_F : w ∉ ({x₁, x₂, x₃} : Finset V) := by
    intro hw; rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with h | h; exact hw1 h
    rcases h with h | h; exact hw2 h
    exact hw3 h
  have hR_disj_F : Disjoint R ({x₁, x₂, x₃} : Finset V) := by
    rw [Finset.disjoint_insert_right, Finset.disjoint_insert_right, Finset.disjoint_singleton_right]
    exact ⟨hR1, hR2, hR3⟩
  have hdisj : Disjoint (insert w R) ({x₁, x₂, x₃} : Finset V) := by
    rw [Finset.disjoint_insert_left]
    exact ⟨hw_not_F, hR_disj_F⟩
  have hcap_le := wR_card_le_of_fixed_nbrs G ({x₁, x₂, x₃} : Finset V) R w hdeg hsubF hdisj
  have hR_subset : G.neighborFinset a ∩ R ⊆ G.neighborFinset a ∩ (insert w R) := by
    intro x hx
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, Finset.mem_insert_of_mem (Finset.mem_inter.mp hx).2⟩
  have hle := Finset.card_le_card hR_subset
  omega

/-- Three known distinct neighbours (outside `{w} ∪ R`) force `|N a ∩ (insert w R)| ≤ 1`. -/
private lemma wR_le_one_of_three_nbrs (G : SimpleGraph V) [DecidableRel G.Adj]
    {a x₁ x₂ x₃ w : V} (R : Finset V)
    (hdeg : G.degree a = 4)
    (h1 : G.Adj x₁ a) (h2 : G.Adj x₂ a) (h3 : G.Adj x₃ a)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (hw1 : w ≠ x₁) (hw2 : w ≠ x₂) (hw3 : w ≠ x₃)
    (hR1 : x₁ ∉ R) (hR2 : x₂ ∉ R) (hR3 : x₃ ∉ R)
    (hw_not_R : w ∉ R) :
    (G.neighborFinset a ∩ (insert w R)).card ≤ 1 := by
  have hsubF : ({x₁, x₂, x₃} : Finset V) ⊆ G.neighborFinset a := by
    intro t ht
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with h | h; · rw [h]; exact (G.mem_neighborFinset a x₁).mpr h1.symm
    rcases h with h | h; · rw [h]; exact (G.mem_neighborFinset a x₂).mpr h2.symm
    rw [h]; exact (G.mem_neighborFinset a x₃).mpr h3.symm
  have hw_not_F : w ∉ ({x₁, x₂, x₃} : Finset V) := by
    intro hw; rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with h | h; exact hw1 h
    rcases h with h | h; exact hw2 h
    exact hw3 h
  have hR_disj_F : Disjoint R ({x₁, x₂, x₃} : Finset V) := by
    rw [Finset.disjoint_insert_right, Finset.disjoint_insert_right, Finset.disjoint_singleton_right]
    exact ⟨hR1, hR2, hR3⟩
  have hdisj : Disjoint (insert w R) ({x₁, x₂, x₃} : Finset V) := by
    rw [Finset.disjoint_insert_left]
    exact ⟨hw_not_F, hR_disj_F⟩
  have hcardF : ({x₁, x₂, x₃} : Finset V).card = 3 := by
    have hx1_not : x₁ ∉ ({x₂, x₃} : Finset V) := by
      intro hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h | h; exact h12 h; exact h13 h
    rw [Finset.card_insert_of_notMem hx1_not, Finset.card_pair h23]
  have hle := wR_card_le_of_fixed_nbrs G ({x₁, x₂, x₃} : Finset V) R w hdeg hsubF hdisj
  rw [hcardF] at hle
  exact hle

/-- Two known distinct neighbours (outside `{w} ∪ R`) force `|N a ∩ (insert w R)| ≤ 2`. -/
private lemma wR_le_two_of_two_nbrs (G : SimpleGraph V) [DecidableRel G.Adj]
    {a x₁ x₂ w : V} (R : Finset V)
    (hdeg : G.degree a = 4)
    (h1 : G.Adj x₁ a) (h2 : G.Adj x₂ a)
    (h12 : x₁ ≠ x₂)
    (hw1 : w ≠ x₁) (hw2 : w ≠ x₂)
    (hR1 : x₁ ∉ R) (hR2 : x₂ ∉ R)
    (hw_not_R : w ∉ R) :
    (G.neighborFinset a ∩ (insert w R)).card ≤ 2 := by
  have hsubF : ({x₁, x₂} : Finset V) ⊆ G.neighborFinset a := by
    intro t ht
    rw [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with h | h; · rw [h]; exact (G.mem_neighborFinset a x₁).mpr h1.symm
    rw [h]; exact (G.mem_neighborFinset a x₂).mpr h2.symm
  have hw_not_F : w ∉ ({x₁, x₂} : Finset V) := by
    intro hw; rw [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with h | h; exact hw1 h; exact hw2 h
  have hR_disj_F : Disjoint R ({x₁, x₂} : Finset V) := by
    rw [Finset.disjoint_insert_right, Finset.disjoint_singleton_right]
    exact ⟨hR1, hR2⟩
  have hdisj : Disjoint (insert w R) ({x₁, x₂} : Finset V) := by
    rw [Finset.disjoint_insert_left]
    exact ⟨hw_not_F, hR_disj_F⟩
  have hle := wR_card_le_of_fixed_nbrs G ({x₁, x₂} : Finset V) R w hdeg hsubF hdisj
  rw [Finset.card_pair h12] at hle
  exact hle

/-- Two known distinct neighbours (outside `{w} ∪ R`) force `|N a ∩ R| ≤ 2`. -/
private lemma deg_R_le_of_two_nbrs (G : SimpleGraph V) [DecidableRel G.Adj]
    {a x₁ x₂ w : V} (R : Finset V)
    (hdeg : G.degree a = 4)
    (h1 : G.Adj x₁ a) (h2 : G.Adj x₂ a)
    (h12 : x₁ ≠ x₂)
    (hw1 : w ≠ x₁) (hw2 : w ≠ x₂)
    (hR1 : x₁ ∉ R) (hR2 : x₂ ∉ R)
    (hw_not_R : w ∉ R) :
    (G.neighborFinset a ∩ R).card ≤ 2 := by
  have hwR := wR_le_two_of_two_nbrs G R hdeg h1 h2 h12 hw1 hw2 hR1 hR2 hw_not_R
  have hsub : G.neighborFinset a ∩ R ⊆ G.neighborFinset a ∩ (insert w R) := by
    intro x hx
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, Finset.mem_insert_of_mem (Finset.mem_inter.mp hx).2⟩
  have hle := Finset.card_le_card hsub
  omega

/-- `(I.filter (x ∈ N ·)).card = |N x ∩ I|` (neighbourhood symmetry). -/
private lemma filter_adj_card_eq_inter (G : SimpleGraph V) [DecidableRel G.Adj]
    (I : Finset V) (x : V) :
    (I.filter (fun i => x ∈ G.neighborFinset i)).card = (G.neighborFinset x ∩ I).card := by
  have h1 : G.neighborFinset x ∩ I = I.filter (fun i => i ∈ G.neighborFinset x) := by
    ext i; simp only [Finset.mem_inter, Finset.mem_filter]; tauto
  rw [h1, Finset.card_filter, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hx : x ∈ G.neighborFinset i
  · have hi' : i ∈ G.neighborFinset x :=
      (G.mem_neighborFinset x i).mpr ((G.mem_neighborFinset i x).mp hx).symm
    simp [hx, hi']
  · have hi'' : i ∉ G.neighborFinset x := fun h =>
      hx ((G.mem_neighborFinset i x).mpr ((G.mem_neighborFinset x i).mp h).symm)
    simp [hx, hi'']

/-- `fourReg15FinalSubcase` proven as a theorem (the module no longer carries an `hFinal` hypothesis). -/
theorem fourReg15FinalSubcase_proved (G : SimpleGraph V) [DecidableRel G.Adj] :
    fourReg15FinalSubcase G := by
  intro hConn hn15 h4reg x₀ u w v y hxu huw hwv hvy hmin4 R W₀ hR_eq hW0_eq hR_card hW0_card hR_nbr hR_le2 hW_le2
  classical
  let A := (G.neighborFinset x₀).erase u
  let B := (G.neighborFinset y).erase v
  let D₀ : Finset V := {x₀, u, w, v, y}
  let S := insert w (insert x₀ (G.neighborFinset x₀) ∪ insert y (G.neighborFinset y))
  have hR_eq' : R = Finset.univ \ S := by simpa [S] using hR_eq
  have hW0_eqAB : W₀ = A ∪ B := by simpa [A, B] using hW0_eq
  have hNxNy_disj : Disjoint (insert x₀ (G.neighborFinset x₀)) (insert y (G.neighborFinset y)) := by
    rw [Finset.disjoint_left]
    intro z hzx hzy
    have h1 : ∃ p1 : G.Walk x₀ z, p1.length ≤ 1 := by
      rcases Finset.mem_insert.mp hzx with rfl | hzN
      · exact ⟨SimpleGraph.Walk.nil, by simp⟩
      · exact ⟨SimpleGraph.Walk.cons ((G.mem_neighborFinset x₀ z).mp hzN) .nil, by simp⟩
    have h2 : ∃ p2 : G.Walk z y, p2.length ≤ 1 := by
      rcases Finset.mem_insert.mp hzy with rfl | hzN
      · exact ⟨SimpleGraph.Walk.nil, by simp⟩
      · exact ⟨SimpleGraph.Walk.cons ((G.mem_neighborFinset y z).mp hzN).symm .nil, by simp⟩
    obtain ⟨p1, hp1⟩ := h1
    obtain ⟨p2, hp2⟩ := h2
    have hq := hmin4 (p1.append p2)
    rw [SimpleGraph.Walk.length_append] at hq
    omega
  have hw_not_Nx : w ∉ insert x₀ (G.neighborFinset x₀) := by
    intro hmem
    have h1 : ∃ p1 : G.Walk x₀ w, p1.length ≤ 1 := by
      rcases Finset.mem_insert.mp hmem with rfl | hwN
      · exact ⟨SimpleGraph.Walk.nil, by simp⟩
      · exact ⟨SimpleGraph.Walk.cons ((G.mem_neighborFinset x₀ w).mp hwN) .nil, by simp⟩
    obtain ⟨p1, hp1⟩ := h1
    have hq := hmin4 (p1.append (SimpleGraph.Walk.cons hwv (SimpleGraph.Walk.cons hvy .nil)))
    rw [SimpleGraph.Walk.length_append] at hq
    simp at hq; omega
  have hw_not_Ny : w ∉ insert y (G.neighborFinset y) := by
    intro hmem
    have h2 : ∃ p2 : G.Walk w y, p2.length ≤ 1 := by
      rcases Finset.mem_insert.mp hmem with rfl | hwN
      · exact ⟨SimpleGraph.Walk.nil, by simp⟩
      · exact ⟨SimpleGraph.Walk.cons ((G.mem_neighborFinset y w).mp hwN).symm .nil, by simp⟩
    obtain ⟨p2, hp2⟩ := h2
    have hq := hmin4 ((SimpleGraph.Walk.cons hxu (SimpleGraph.Walk.cons huw .nil)).append p2)
    rw [SimpleGraph.Walk.length_append] at hq
    simp at hq; omega
  have hD₀_ne : D₀.Nonempty := ⟨x₀, Finset.mem_insert_self _ _⟩
  have hD₀_conn : (G.induce (D₀ : Set V)).Connected := by
    have c1 : (G.induce (({y} : Finset V) : Set V)).Connected :=
      connected_insert_star G y ∅ fun _ h => absurd h (Finset.notMem_empty _)
    have c2 := connected_insert_of_adj G {y} c1 v y (Finset.mem_singleton_self y) hvy.symm
    have c3 := connected_insert_of_adj G (insert v {y}) c2 w v (Finset.mem_insert_self _ _) hwv.symm
    have c4 := connected_insert_of_adj G (insert w (insert v {y})) c3 u w (Finset.mem_insert_self _ _) huw.symm
    exact connected_insert_of_adj G (insert u (insert w (insert v {y}))) c4 x₀ u (Finset.mem_insert_self _ _) hxu.symm
  have hD₀_card : D₀.card ≤ 5 :=
    card_insert_le_add x₀ _ (card_insert_le_add u _ (card_insert_le_add w _ (card_insert_le_add v {y} (by simp))))
  -- forbidden adjacencies from dist ≥ 4
  have hu_not_y : ¬ G.Adj u y := fun h =>
    short_walk_false G hmin4 (SimpleGraph.Walk.cons hxu (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil)) (by simp [SimpleGraph.Walk.length])
  have hu_not_v : ¬ G.Adj u v := fun h =>
    short_walk_false G hmin4 (SimpleGraph.Walk.cons hxu (SimpleGraph.Walk.cons h (SimpleGraph.Walk.cons hvy SimpleGraph.Walk.nil))) (by simp [SimpleGraph.Walk.length])
  have hv_not_x0 : ¬ G.Adj v x₀ := fun h =>
    short_walk_false G hmin4 (SimpleGraph.Walk.cons h.symm (SimpleGraph.Walk.cons hvy SimpleGraph.Walk.nil)) (by simp [SimpleGraph.Walk.length])
  have hx0_not_y : ¬ G.Adj x₀ y := fun h =>
    short_walk_false G hmin4 (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil) (by simp [SimpleGraph.Walk.length])
  have hy_not_x0 : ¬ G.Adj y x₀ := fun h => hx0_not_y h.symm
  have hu_not_B : ∀ b ∈ B, ¬ G.Adj u b := fun b hb h =>
    short_walk_false G hmin4
      (SimpleGraph.Walk.cons hxu (SimpleGraph.Walk.cons h
        (SimpleGraph.Walk.cons ((G.mem_neighborFinset y b).mp (Finset.mem_erase.mp hb).2).symm SimpleGraph.Walk.nil)))
      (by simp [SimpleGraph.Walk.length])
  have hv_not_A : ∀ a ∈ A, ¬ G.Adj v a := fun a ha h =>
    short_walk_false G hmin4
      (SimpleGraph.Walk.cons ((G.mem_neighborFinset x₀ a).mp (Finset.mem_erase.mp ha).2)
        (SimpleGraph.Walk.cons h.symm (SimpleGraph.Walk.cons hvy SimpleGraph.Walk.nil)))
      (by simp [SimpleGraph.Walk.length])
  have hA_not_y : ∀ a ∈ A, ¬ G.Adj a y := fun a ha h =>
    short_walk_false G hmin4
      (SimpleGraph.Walk.cons ((G.mem_neighborFinset x₀ a).mp (Finset.mem_erase.mp ha).2)
        (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil))
      (by simp [SimpleGraph.Walk.length])
  have hB_not_x0 : ∀ b ∈ B, ¬ G.Adj b x₀ := fun b hb h =>
    short_walk_false G hmin4
      (SimpleGraph.Walk.cons h.symm
        (SimpleGraph.Walk.cons ((G.mem_neighborFinset y b).mp (Finset.mem_erase.mp hb).2).symm SimpleGraph.Walk.nil))
      (by simp [SimpleGraph.Walk.length])
  have hAB_disj : Disjoint A B := by
    dsimp [A, B]
    exact Finset.disjoint_left.mpr fun z h1 h2 =>
      Finset.disjoint_left.mp hNxNy_disj
        (Finset.mem_insert_of_mem (Finset.mem_erase.mp h1).2)
        (Finset.mem_insert_of_mem (Finset.mem_erase.mp h2).2)
  have hAB_noedge : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := fun a ha b hb h =>
    short_walk_false G hmin4
      (SimpleGraph.Walk.cons ((G.mem_neighborFinset x₀ a).mp (Finset.mem_erase.mp ha).2)
        (SimpleGraph.Walk.cons h
          (SimpleGraph.Walk.cons ((G.mem_neighborFinset y b).mp (Finset.mem_erase.mp hb).2).symm SimpleGraph.Walk.nil)))
      (by simp [SimpleGraph.Walk.length])
  -- D₀ vertices lie in S, so not in R; and none lies in W₀
  have hx0_not_W0 : x₀ ∉ W₀ := by
    intro h
    rw [hW0_eqAB] at h
    exact (Finset.mem_union.mp h).elim
      (fun hA => G.loopless.irrefl x₀ ((G.mem_neighborFinset x₀ x₀).mp (Finset.mem_erase.mp hA).2))
      (fun hB => hx0_not_y ((G.mem_neighborFinset y x₀).mp (Finset.mem_erase.mp hB).2).symm)
  have hu_not_W0 : u ∉ W₀ := by
    intro h
    rw [hW0_eqAB] at h
    exact (Finset.mem_union.mp h).elim
      (fun hA => (Finset.mem_erase.mp hA).1 rfl)
      (fun hB => hu_not_y ((G.mem_neighborFinset y u).mp (Finset.mem_erase.mp hB).2).symm)
  have hw_not_W0 : w ∉ W₀ := by
    intro h
    rw [hW0_eqAB] at h
    exact (Finset.mem_union.mp h).elim
      (fun hA => hw_not_Nx (Finset.mem_insert_of_mem (Finset.mem_erase.mp hA).2))
      (fun hB => hw_not_Ny (Finset.mem_insert_of_mem (Finset.mem_erase.mp hB).2))
  have hv_not_W0 : v ∉ W₀ := by
    intro h
    rw [hW0_eqAB] at h
    exact (Finset.mem_union.mp h).elim
      (fun hA => hv_not_x0 ((G.mem_neighborFinset x₀ v).mp (Finset.mem_erase.mp hA).2).symm)
      (fun hB => (Finset.mem_erase.mp hB).1 rfl)
  have hy_not_W0 : y ∉ W₀ := by
    intro h
    rw [hW0_eqAB] at h
    exact (Finset.mem_union.mp h).elim
      (fun hA => hx0_not_y ((G.mem_neighborFinset x₀ y).mp (Finset.mem_erase.mp hA).2))
      (fun hB => G.loopless.irrefl y ((G.mem_neighborFinset y y).mp (Finset.mem_erase.mp hB).2))
  have hD0_not_W0 : Disjoint D₀ W₀ := by
    rw [Finset.disjoint_insert_left, Finset.disjoint_insert_left, Finset.disjoint_insert_left,
      Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
    exact ⟨hx0_not_W0, hu_not_W0, hw_not_W0, hv_not_W0, hy_not_W0⟩
  have hD0_sub_S : D₀ ⊆ S := by
    intro d hd
    rcases Finset.mem_insert.mp hd with hd_x0 | hd
    · rw [hd_x0]; dsimp [S]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
    rcases Finset.mem_insert.mp hd with hd_u | hd
    · rw [hd_u]; dsimp [S]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_insert_of_mem ((G.mem_neighborFinset x₀ u).mpr hxu)))
    rcases Finset.mem_insert.mp hd with hd_w | hd
    · rw [hd_w]; dsimp [S]; exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hd with hd_v | hd
    · rw [hd_v]; dsimp [S]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_insert_of_mem ((G.mem_neighborFinset y v).mpr hvy.symm)))
    rw [Finset.mem_singleton.mp hd]
    dsimp [S]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
  have hD0_not_R : Disjoint D₀ R := by
    rw [Finset.disjoint_left]
    intro d hd hdR
    have hdS : d ∈ S := hD0_sub_S hd
    have hdR' : d ∈ Finset.univ \ S := hR_eq' ▸ hdR
    exact (Finset.mem_sdiff.mp hdR').2 hdS
  have hu_not_R : u ∉ R := Finset.disjoint_left.mp hD0_not_R (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hv_not_R : v ∉ R := Finset.disjoint_left.mp hD0_not_R (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
  have hw_not_R : w ∉ R := Finset.disjoint_left.mp hD0_not_R (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have hx0_not_R : x₀ ∉ R := Finset.disjoint_left.mp hD0_not_R (Finset.mem_insert_self _ _)
  have hy_not_R : y ∉ R := Finset.disjoint_left.mp hD0_not_R (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
  have hu_Nx0 : u ∈ G.neighborFinset x₀ := (G.mem_neighborFinset x₀ u).mpr hxu
  have hv_Ny : v ∈ G.neighborFinset y := (G.mem_neighborFinset y v).mpr hvy.symm
  have hA_adj_x0 : ∀ a ∈ A, G.Adj x₀ a := fun a ha => (G.mem_neighborFinset x₀ a).mp (Finset.mem_erase.mp ha).2
  have hB_adj_y : ∀ b ∈ B, G.Adj y b := fun b hb => (G.mem_neighborFinset y b).mp (Finset.mem_erase.mp hb).2
  have hW₀_adj_D₀ : ∀ w' ∈ W₀, ∃ d ∈ D₀, G.Adj d w' := fun w' hw' => by
    rw [hW0_eqAB] at hw'
    rcases Finset.mem_union.mp hw' with h1 | h2
    · exact ⟨x₀, Finset.mem_insert_self _ _, (G.mem_neighborFinset x₀ w').mp (Finset.mem_erase.mp h1).2⟩
    · exact ⟨y, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))), (G.mem_neighborFinset y w').mp (Finset.mem_erase.mp h2).2⟩
  have hV_split : ∀ z : V, z ∈ R ∨ z ∈ W₀ ∨ z ∈ D₀ := fun z => by
    by_cases hzS : z ∈ S
    · rcases Finset.mem_insert.mp hzS with rfl | hzU
      · exact Or.inr (Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
      rcases Finset.mem_union.mp hzU with h1 | h2
      · rcases Finset.mem_insert.mp h1 with rfl | hzN
        · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · by_cases hzu : z = u
          · subst hzu; exact Or.inr (Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
          · exact Or.inr (Or.inl ((hW0_eqAB.symm) ▸ (Finset.mem_union_left B (Finset.mem_erase.mpr ⟨hzu, hzN⟩))))
      · rcases Finset.mem_insert.mp h2 with rfl | hzN
        · exact Or.inr (Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))))
        · by_cases hzv : z = v
          · subst hzv; exact Or.inr (Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))
          · exact Or.inr (Or.inl ((hW0_eqAB.symm) ▸ (Finset.mem_union_right A (Finset.mem_erase.mpr ⟨hzv, hzN⟩))))
    · have hzR : z ∈ R := by
        rw [hR_eq']
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzS⟩
      exact Or.inl hzR
  -- the three degree equations
  have hu_A_card : (G.neighborFinset u ∩ A).card = 2 := by
    have hsub : G.neighborFinset u ⊆ ({x₀, w} : Finset V) ∪ A := by
      intro z hz
      have hadj : G.Adj u z := (G.mem_neighborFinset u z).mp hz
      rcases hV_split z with hzR | hzW | hzD
      · exfalso
        have hu_not_RW : u ∉ R ∪ W₀ := fun h => (Finset.mem_union.mp h).elim hu_not_R hu_not_W0
        exact hu_not_RW ((hR_nbr z hzR) ((G.mem_neighborFinset z u).mpr hadj.symm))
      · rw [hW0_eqAB] at hzW
        rcases Finset.mem_union.mp hzW with hzA | hzB
        · exact Finset.mem_union_right _ hzA
        · exfalso; exact hu_not_B z hzB hadj
      · rcases Finset.mem_insert.mp hzD with hz_x0 | hzD
        · rw [hz_x0]; exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
        rcases Finset.mem_insert.mp hzD with hz_u | hzD
        · rw [hz_u] at hadj; exfalso; exact G.loopless.irrefl u hadj
        rcases Finset.mem_insert.mp hzD with hz_w | hzD
        · rw [hz_w]; exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        rcases Finset.mem_insert.mp hzD with hz_v | hzD
        · rw [hz_v] at hadj; exfalso; exact hu_not_v hadj
        rw [Finset.mem_singleton.mp hzD] at hadj; exfalso; exact hu_not_y hadj
    have hx0_not_A : x₀ ∉ A := fun h => G.loopless.irrefl x₀ ((G.mem_neighborFinset x₀ x₀).mp (Finset.mem_erase.mp h).2)
    have hw_not_A : w ∉ A := fun h => hw_not_Nx (Finset.mem_insert_of_mem (Finset.mem_erase.mp h).2)
    have hdisj : Disjoint ({x₀, w} : Finset V) A := by
      rw [Finset.disjoint_insert_left]
      exact ⟨hx0_not_A, Finset.disjoint_singleton_left.mpr hw_not_A⟩
    have hsplit := deg4_split_two G (h4reg u) hdisj hsub
    have hx0_in : x₀ ∈ G.neighborFinset u := (G.mem_neighborFinset u x₀).mpr hxu.symm
    have hw_in : w ∈ G.neighborFinset u := (G.mem_neighborFinset u w).mpr huw
    have hsub' : ({x₀, w} : Finset V) ⊆ G.neighborFinset u := by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact hx0_in
      · rw [Finset.mem_singleton.mp ht]; exact hw_in
    have hcap : G.neighborFinset u ∩ ({x₀, w} : Finset V) = ({x₀, w} : Finset V) :=
      Finset.inter_eq_right.mpr hsub'
    have hw_ne_x0 : w ≠ x₀ := fun heq => hw_not_Nx (heq ▸ Finset.mem_insert_self _ _)
    rw [hcap, Finset.card_pair hw_ne_x0.symm] at hsplit
    omega
  have hv_B_card : (G.neighborFinset v ∩ B).card = 2 := by
    have hsub : G.neighborFinset v ⊆ ({y, w} : Finset V) ∪ B := by
      intro z hz
      have hadj : G.Adj v z := (G.mem_neighborFinset v z).mp hz
      rcases hV_split z with hzR | hzW | hzD
      · exfalso
        have hv_not_RW : v ∉ R ∪ W₀ := fun h => (Finset.mem_union.mp h).elim hv_not_R hv_not_W0
        exact hv_not_RW ((hR_nbr z hzR) ((G.mem_neighborFinset z v).mpr hadj.symm))
      · rw [hW0_eqAB] at hzW
        rcases Finset.mem_union.mp hzW with hzA | hzB
        · exfalso; exact hv_not_A z hzA hadj
        · exact Finset.mem_union_right _ hzB
      · rcases Finset.mem_insert.mp hzD with hz_x0 | hzD
        · rw [hz_x0] at hadj; exfalso; exact hv_not_x0 hadj
        rcases Finset.mem_insert.mp hzD with hz_u | hzD
        · rw [hz_u] at hadj; exfalso; exact hu_not_v hadj.symm
        rcases Finset.mem_insert.mp hzD with hz_w | hzD
        · rw [hz_w]; exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        rcases Finset.mem_insert.mp hzD with hz_v | hzD
        · rw [hz_v] at hadj; exfalso; exact G.loopless.irrefl v hadj
        rw [Finset.mem_singleton.mp hzD]
        exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
    have hy_not_B : y ∉ B := fun h => G.loopless.irrefl y ((G.mem_neighborFinset y y).mp (Finset.mem_erase.mp h).2)
    have hw_not_B : w ∉ B := fun h => hw_not_Ny (Finset.mem_insert_of_mem (Finset.mem_erase.mp h).2)
    have hdisj : Disjoint ({y, w} : Finset V) B := by
      rw [Finset.disjoint_insert_left]
      exact ⟨hy_not_B, Finset.disjoint_singleton_left.mpr hw_not_B⟩
    have hsplit := deg4_split_two G (h4reg v) hdisj hsub
    have hy_in : y ∈ G.neighborFinset v := (G.mem_neighborFinset v y).mpr hvy
    have hwv_in : w ∈ G.neighborFinset v := (G.mem_neighborFinset v w).mpr hwv.symm
    have hsub' : ({y, w} : Finset V) ⊆ G.neighborFinset v := by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact hy_in
      · rw [Finset.mem_singleton.mp ht]; exact hwv_in
    have hcap : G.neighborFinset v ∩ ({y, w} : Finset V) = ({y, w} : Finset V) :=
      Finset.inter_eq_right.mpr hsub'
    have hw_ne_y : w ≠ y := fun heq => hw_not_Ny (heq ▸ Finset.mem_insert_self _ _)
    rw [hcap, Finset.card_pair hw_ne_y.symm] at hsplit
    omega
  have hw_W0_card : (G.neighborFinset w ∩ W₀).card = 2 := by
    have hsub : G.neighborFinset w ⊆ ({u, v} : Finset V) ∪ W₀ := by
      intro z hz
      have hadj : G.Adj w z := (G.mem_neighborFinset w z).mp hz
      rcases hV_split z with hzR | hzW | hzD
      · exfalso
        have hw_not_RW : w ∉ R ∪ W₀ := fun h => (Finset.mem_union.mp h).elim hw_not_R hw_not_W0
        exact hw_not_RW ((hR_nbr z hzR) ((G.mem_neighborFinset z w).mpr hadj.symm))
      · exact Finset.mem_union_right _ hzW
      · rcases Finset.mem_insert.mp hzD with hz_x0 | hzD
        · rw [hz_x0] at hadj; exfalso; exact hw_not_Nx (Finset.mem_insert_of_mem ((G.mem_neighborFinset x₀ w).mpr hadj.symm))
        rcases Finset.mem_insert.mp hzD with hz_u | hzD
        · rw [hz_u]; exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
        rcases Finset.mem_insert.mp hzD with hz_w | hzD
        · rw [hz_w] at hadj; exfalso; exact G.loopless.irrefl w hadj
        rcases Finset.mem_insert.mp hzD with hz_v | hzD
        · rw [hz_v]; exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        rw [Finset.mem_singleton.mp hzD] at hadj; exfalso; exact hw_not_Ny (Finset.mem_insert_of_mem ((G.mem_neighborFinset y w).mpr hadj.symm))
    have hu_ne_v : u ≠ v := fun heq => hu_not_y (heq ▸ hvy)
    have hdisj : Disjoint ({u, v} : Finset V) W₀ := by
      rw [Finset.disjoint_insert_left]
      exact ⟨hu_not_W0, Finset.disjoint_singleton_left.mpr hv_not_W0⟩
    have hsplit := deg4_split_two G (h4reg w) hdisj hsub
    have hu_in : u ∈ G.neighborFinset w := (G.mem_neighborFinset w u).mpr huw.symm
    have hv_in : v ∈ G.neighborFinset w := (G.mem_neighborFinset w v).mpr hwv
    have hsub' : ({u, v} : Finset V) ⊆ G.neighborFinset w := by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact hu_in
      · rw [Finset.mem_singleton.mp ht]; exact hv_in
    have hcap : G.neighborFinset w ∩ ({u, v} : Finset V) = ({u, v} : Finset V) :=
      Finset.inter_eq_right.mpr hsub'
    rw [hcap, Finset.card_pair hu_ne_v] at hsplit
    omega
  -- a* / b* extraction
  have hA_card : A.card = 3 := by
    dsimp [A]
    rw [Finset.card_erase_of_mem hu_Nx0, G.card_neighborFinset_eq_degree, h4reg x₀]
  have hB_card : B.card = 3 := by
    dsimp [B]
    rw [Finset.card_erase_of_mem hv_Ny, G.card_neighborFinset_eq_degree, h4reg y]
  have hA_notNu_card : (A \ (G.neighborFinset u)).card = 1 := by
    rw [Finset.card_sdiff, hu_A_card, hA_card]
  have hB_notNv_card : (B \ (G.neighborFinset v)).card = 1 := by
    rw [Finset.card_sdiff, hv_B_card, hB_card]
  obtain ⟨aS, haS_sing⟩ := Finset.card_eq_one.mp hA_notNu_card
  have haS_mem : aS ∈ A \ (G.neighborFinset u) := haS_sing ▸ Finset.mem_singleton_self aS
  have haS_A : aS ∈ A := (Finset.mem_sdiff.mp haS_mem).1
  have haS_not_u : aS ∉ G.neighborFinset u := (Finset.mem_sdiff.mp haS_mem).2
  obtain ⟨bS, hbS_sing⟩ := Finset.card_eq_one.mp hB_notNv_card
  have hbS_mem : bS ∈ B \ (G.neighborFinset v) := hbS_sing ▸ Finset.mem_singleton_self bS
  have hbS_B : bS ∈ B := (Finset.mem_sdiff.mp hbS_mem).1
  have hbS_not_v : bS ∉ G.neighborFinset v := (Finset.mem_sdiff.mp hbS_mem).2
  have hA_other_nu : ∀ a ∈ A, a ≠ aS → G.Adj u a := fun a ha hne =>
    (G.mem_neighborFinset u a).mp (by
      by_contra hnot
      have ha_not : a ∈ A \ G.neighborFinset u := Finset.mem_sdiff.mpr ⟨ha, hnot⟩
      have ha_eq_aS : a = aS := Finset.mem_singleton.mp (haS_sing ▸ ha_not)
      exact hne ha_eq_aS)
  have hB_other_nv : ∀ b ∈ B, b ≠ bS → G.Adj v b := fun b hb hne =>
    (G.mem_neighborFinset v b).mp (by
      by_contra hnot
      have hb_not : b ∈ B \ G.neighborFinset v := Finset.mem_sdiff.mpr ⟨hb, hnot⟩
      have hb_eq_bS : b = bS := Finset.mem_singleton.mp (hbS_sing ▸ hb_not)
      exact hne hb_eq_bS)
  -- CDS setup
  have hW₀_sub_S : W₀ ⊆ S := by
    intro w' hw'
    rw [hW0_eqAB] at hw'
    rcases Finset.mem_union.mp hw' with h1 | h2
    · dsimp [S]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_erase.mp h1).2))
    · dsimp [S]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_erase.mp h2).2))
  have hdisj_RW : Disjoint R W₀ := Finset.disjoint_left.mpr fun z hzR hzW =>
    (Finset.mem_sdiff.mp (hR_eq' ▸ hzR)).2 (hW₀_sub_S hzW)
  have h3cover : ∃ T ⊆ W₀, T.card ≤ 3 ∧ ∀ r ∈ R, (G.neighborFinset r ∩ T).Nonempty :=
    exists_three_W0_cover_four G R W₀ hR_card hW0_card hdisj_RW hR_nbr hR_le2 (fun r _ => h4reg r)
  obtain ⟨T, hT_sub, hT_card, hT_cover⟩ := h3cover
  by_cases haS_w : G.Adj aS w
  · -- easy case A: aS ~ w, D₁ = {u,w,v,y} ∪ T
    let D₁ := ({u, w, v, y} : Finset V) ∪ T
    have hcore_conn : (G.induce (({u, w, v, y} : Finset V) : Set V)).Connected := by
      have c1 : (G.induce (({y} : Finset V) : Set V)).Connected :=
        connected_insert_star G y ∅ fun _ h => absurd h (Finset.notMem_empty _)
      have c2 := connected_insert_of_adj G {y} c1 v y (Finset.mem_singleton_self y) hvy.symm
      have c3 := connected_insert_of_adj G (insert v {y}) c2 w v (Finset.mem_insert_self _ _) hwv.symm
      exact connected_insert_of_adj G (insert w (insert v {y})) c3 u w (Finset.mem_insert_self _ _) huw.symm
    have hW0_dom_core : ∀ z ∈ W₀, ∃ d ∈ ({u, w, v, y} : Finset V), G.Adj d z := fun z hz => by
      rw [hW0_eqAB] at hz
      rcases Finset.mem_union.mp hz with hzA | hzB
      · by_cases hz_aS : z = aS
        · subst hz_aS
          exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), haS_w.symm⟩
        · exact ⟨u, Finset.mem_insert_self _ _, hA_other_nu z hzA hz_aS⟩
      · exact ⟨y, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))), hB_adj_y z hzB⟩
    have hD₁_conn : (G.induce (D₁ : Set V)).Connected := by
      dsimp [D₁]
      exact connected_union_attach G ({u, w, v, y} : Finset V) T hcore_conn (fun t ht => hW0_dom_core t (hT_sub ht))
    have hD₁_ne : D₁.Nonempty := ⟨u, by dsimp [D₁]; exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)⟩
    have hD₁_card : D₁.card ≤ 7 := by
      dsimp [D₁]
      have h := Finset.card_union_le ({u, w, v, y} : Finset V) T
      have hcore_card : ({u, w, v, y} : Finset V).card ≤ 4 :=
        card_insert_le_add u _ (card_insert_le_add w _ (card_insert_le_add v {y} (by simp)))
      have hT_le3 : T.card ≤ 3 := hT_card
      omega
    refine ls_ge_8_of_cds_sup15 G hConn hn15 D₁ ∅ hD₁_ne hD₁_conn ?_ ?_
    · intro z hzD hno
      exfalso
      rcases hV_split z with hzR | hzW | hzD0
      · obtain ⟨t, ht⟩ := hT_cover z hzR
        rw [Finset.mem_inter] at ht
        exact hno t (by dsimp [D₁]; exact Finset.mem_union_right _ ht.2) ((G.mem_neighborFinset z t).mp ht.1).symm
      · obtain ⟨d, hd, hdz⟩ := hW0_dom_core z hzW
        exact hno d (by dsimp [D₁]; exact Finset.mem_union_left _ hd) hdz
      · rcases Finset.mem_insert.mp hzD0 with hz_x0 | hzD0
        · subst z; exact hno u (by dsimp [D₁]; exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)) hxu.symm
        rcases Finset.mem_insert.mp hzD0 with hz_u | hzD0
        · subst z; exact hzD (by dsimp [D₁]; exact Finset.mem_union_left _ (Finset.mem_insert_self _ _))
        rcases Finset.mem_insert.mp hzD0 with hz_w | hzD0
        · subst z; exact hzD (by dsimp [D₁]; exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
        rcases Finset.mem_insert.mp hzD0 with hz_v | hzD0
        · subst z; exact hzD (by dsimp [D₁]; exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
        have hz_y : z = y := Finset.mem_singleton.mp hzD0
        subst z; exact hzD (by dsimp [D₁]; exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
    · rw [Finset.card_empty]; omega
  · by_cases hbS_w : G.Adj bS w
    · -- easy case B: bS ~ w, D₂ = {x₀,u,w,v} ∪ T
      let D₂ := ({x₀, u, w, v} : Finset V) ∪ T
      have hcore_conn : (G.induce (({x₀, u, w, v} : Finset V) : Set V)).Connected := by
        have c1 : (G.induce (({v} : Finset V) : Set V)).Connected :=
          connected_insert_star G v ∅ fun _ h => absurd h (Finset.notMem_empty _)
        have c2 := connected_insert_of_adj G {v} c1 w v (Finset.mem_singleton_self v) hwv.symm
        have c3 := connected_insert_of_adj G (insert w {v}) c2 u w (Finset.mem_insert_self _ _) huw.symm
        exact connected_insert_of_adj G (insert u (insert w {v})) c3 x₀ u (Finset.mem_insert_self _ _) hxu.symm
      have hW0_dom_core : ∀ z ∈ W₀, ∃ d ∈ ({x₀, u, w, v} : Finset V), G.Adj d z := fun z hz => by
        rw [hW0_eqAB] at hz
        rcases Finset.mem_union.mp hz with hzA | hzB
        · exact ⟨x₀, Finset.mem_insert_self _ _, hA_adj_x0 z hzA⟩
        · by_cases hz_bS : z = bS
          · subst hz_bS
            exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), hbS_w.symm⟩
          · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))), hB_other_nv z hzB hz_bS⟩
      have hD₂_conn : (G.induce (D₂ : Set V)).Connected := by
        dsimp [D₂]
        exact connected_union_attach G ({x₀, u, w, v} : Finset V) T hcore_conn (fun t ht => hW0_dom_core t (hT_sub ht))
      have hD₂_ne : D₂.Nonempty := ⟨x₀, by dsimp [D₂]; exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)⟩
      have hD₂_card : D₂.card ≤ 7 := by
        dsimp [D₂]
        have h := Finset.card_union_le ({x₀, u, w, v} : Finset V) T
        have hcore_card : ({x₀, u, w, v} : Finset V).card ≤ 4 :=
          card_insert_le_add x₀ _ (card_insert_le_add u _ (card_insert_le_add w {v} (by simp)))
        have hT_le3 : T.card ≤ 3 := hT_card
        omega
      refine ls_ge_8_of_cds_sup15 G hConn hn15 D₂ ∅ hD₂_ne hD₂_conn ?_ ?_
      · intro z hzD hno
        exfalso
        rcases hV_split z with hzR | hzW | hzD0
        · obtain ⟨t, ht⟩ := hT_cover z hzR
          rw [Finset.mem_inter] at ht
          exact hno t (by dsimp [D₂]; exact Finset.mem_union_right _ ht.2) ((G.mem_neighborFinset z t).mp ht.1).symm
        · obtain ⟨d, hd, hdz⟩ := hW0_dom_core z hzW
          exact hno d (by dsimp [D₂]; exact Finset.mem_union_left _ hd) hdz
        · rcases Finset.mem_insert.mp hzD0 with hz_x0 | hzD0
          · subst z; exact hzD (by dsimp [D₂]; exact Finset.mem_union_left _ (Finset.mem_insert_self _ _))
          rcases Finset.mem_insert.mp hzD0 with hz_u | hzD0
          · subst z; exact hzD (by dsimp [D₂]; exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
          rcases Finset.mem_insert.mp hzD0 with hz_w | hzD0
          · subst z; exact hzD (by dsimp [D₂]; exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
          rcases Finset.mem_insert.mp hzD0 with hz_v | hzD0
          · subst z; exact hzD (by dsimp [D₂]; exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
          have hz_y : z = y := Finset.mem_singleton.mp hzD0
          subst z; exact hno v (by dsimp [D₂]; exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))) hvy
      · rw [Finset.card_empty]; omega
    · -- hard case: aS not~w and bS not~w
      have haS_in_W0 : aS ∈ W₀ := hW0_eqAB.symm ▸ Finset.mem_union_left B haS_A
      have hbS_in_W0 : bS ∈ W₀ := hW0_eqAB.symm ▸ Finset.mem_union_right A hbS_B
      have haS_not_R : aS ∉ R := Finset.disjoint_right.mp hdisj_RW haS_in_W0
      have hbS_not_R : bS ∉ R := Finset.disjoint_right.mp hdisj_RW hbS_in_W0
      have hw_not_A : w ∉ A := fun h => hw_not_W0 (hW0_eqAB.symm ▸ Finset.mem_union_left B h)
      have hw_not_B : w ∉ B := fun h => hw_not_W0 (hW0_eqAB.symm ▸ Finset.mem_union_right A h)
      have hu_ne_w : u ≠ w := fun heq => hu_not_v (heq ▸ hwv)
      have hw_ne_aS : w ≠ aS := fun heq => hw_not_A (heq ▸ haS_A)
      have hw_ne_bS : w ≠ bS := fun heq => hw_not_B (heq ▸ hbS_B)
      have hw_ne_x0 : w ≠ x₀ := fun heq => hw_not_Nx (heq ▸ Finset.mem_insert_self _ _)
      have hw_ne_y : w ≠ y := fun heq => hw_not_Ny (heq ▸ Finset.mem_insert_self _ _)
      have hv_ne_w : v ≠ w := fun heq => hw_not_Ny (Finset.mem_insert_of_mem ((G.mem_neighborFinset y w).mpr (heq ▸ hvy).symm))
      have hv_ne_y : v ≠ y := fun heq => G.loopless.irrefl y (heq.symm ▸ hvy)
      have hy_ne_v : y ≠ v := hv_ne_y.symm
      have hw_ne_u : w ≠ u := hu_ne_w.symm
      have hw_ne_v : w ≠ v := hv_ne_w.symm
      have hx0_ne_u : x₀ ≠ u := fun heq => G.loopless.irrefl u (heq ▸ hxu)
      have hx0_ne_aS : x₀ ≠ aS := fun heq =>
        G.loopless.irrefl x₀ ((G.mem_neighborFinset x₀ x₀).mp (heq ▸ (Finset.mem_erase.mp haS_A).2))
      have hu_ne_aS : u ≠ aS := fun heq => (Finset.mem_erase.mp haS_A).1 heq.symm
      have hy_ne_bS : y ≠ bS := fun heq =>
        G.loopless.irrefl y ((G.mem_neighborFinset y y).mp (heq ▸ (Finset.mem_erase.mp hbS_B).2))
      have hv_ne_bS : v ≠ bS := fun heq => (Finset.mem_erase.mp hbS_B).1 heq.symm
      have hA_sub_W0 : A ⊆ W₀ := fun a ha => hW0_eqAB.symm ▸ Finset.mem_union_left B ha
      have hB_sub_W0 : B ⊆ W₀ := fun b hb => hW0_eqAB.symm ▸ Finset.mem_union_right A hb
      have hA_disj_R : Disjoint A R := disjoint_comm.mp (Finset.disjoint_of_subset_right hA_sub_W0 hdisj_RW)
      have hB_disj_R : Disjoint B R := disjoint_comm.mp (Finset.disjoint_of_subset_right hB_sub_W0 hdisj_RW)
      -- aS degree split
      have haS_x0 : G.Adj aS x₀ := (hA_adj_x0 aS haS_A).symm
      have haS_sub : G.neighborFinset aS ⊆ ({x₀} : Finset V) ∪ A ∪ R := by
        intro z hz
        have hadj : G.Adj aS z := (G.mem_neighborFinset aS z).mp hz
        rcases hV_split z with hzR | hzW | hzD0
        · exact Finset.mem_union_right _ hzR
        · rw [hW0_eqAB] at hzW
          rcases Finset.mem_union.mp hzW with hzA | hzB
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ hzA)
          · exfalso; exact hAB_noedge aS haS_A z hzB hadj
        · rcases Finset.mem_insert.mp hzD0 with hz_x0 | hzD0
          · rw [hz_x0]; simp
          rcases Finset.mem_insert.mp hzD0 with hz_u | hzD0
          · rw [hz_u] at hadj; exfalso; exact haS_not_u ((G.mem_neighborFinset u aS).mpr hadj.symm)
          rcases Finset.mem_insert.mp hzD0 with hz_w | hzD0
          · rw [hz_w] at hadj; exfalso; exact haS_w hadj
          rcases Finset.mem_insert.mp hzD0 with hz_v | hzD0
          · rw [hz_v] at hadj; exfalso; exact hv_not_A aS haS_A hadj.symm
          rw [Finset.mem_singleton.mp hzD0] at hadj; exfalso; exact hA_not_y aS haS_A hadj
      have h_x0_A_disj : Disjoint ({x₀} : Finset V) A :=
        Finset.disjoint_singleton_left.mpr (fun h => G.loopless.irrefl x₀ ((G.mem_neighborFinset x₀ x₀).mp (Finset.mem_erase.mp h).2))
      have h_x0_R_disj : Disjoint ({x₀} : Finset V) R := Finset.disjoint_singleton_left.mpr hx0_not_R
      have haS_split := deg4_split_three G (h4reg aS) h_x0_A_disj h_x0_R_disj hA_disj_R haS_sub
      have haS_x0_card : (G.neighborFinset aS ∩ ({x₀} : Finset V)).card = 1 := by
        have hcap : G.neighborFinset aS ∩ ({x₀} : Finset V) = ({x₀} : Finset V) :=
          Finset.inter_eq_right.mpr (by intro t ht; rw [Finset.mem_singleton.mp ht]; exact ((G.mem_neighborFinset aS x₀).mpr haS_x0))
        rw [hcap, Finset.card_singleton]
      have haS_A_R : (G.neighborFinset aS ∩ A).card + (G.neighborFinset aS ∩ R).card = 3 := by
        rw [haS_x0_card] at haS_split
        omega
      have haS_A_le2 : (G.neighborFinset aS ∩ A).card ≤ 2 := by
        have hsub : G.neighborFinset aS ∩ A ⊆ A.erase aS := fun z hz =>
          Finset.mem_erase.mpr ⟨fun heq => G.loopless.irrefl aS (heq ▸ ((G.mem_neighborFinset aS z).mp (Finset.mem_inter.mp hz).1)), (Finset.mem_inter.mp hz).2⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem haS_A, hA_card] at hle
        omega
      have haS_R_le2 : (G.neighborFinset aS ∩ R).card ≤ 2 := hW_le2 aS haS_in_W0
      -- bS degree split
      have hbS_y : G.Adj bS y := (hB_adj_y bS hbS_B).symm
      have hbS_sub : G.neighborFinset bS ⊆ ({y} : Finset V) ∪ B ∪ R := by
        intro z hz
        have hadj : G.Adj bS z := (G.mem_neighborFinset bS z).mp hz
        rcases hV_split z with hzR | hzW | hzD0
        · exact Finset.mem_union_right _ hzR
        · rw [hW0_eqAB] at hzW
          rcases Finset.mem_union.mp hzW with hzA | hzB
          · exfalso; exact hAB_noedge z hzA bS hbS_B hadj.symm
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ hzB)
        · rcases Finset.mem_insert.mp hzD0 with hz_x0 | hzD0
          · rw [hz_x0] at hadj; exfalso; exact hB_not_x0 bS hbS_B hadj
          rcases Finset.mem_insert.mp hzD0 with hz_u | hzD0
          · rw [hz_u] at hadj; exfalso; exact hu_not_B bS hbS_B hadj.symm
          rcases Finset.mem_insert.mp hzD0 with hz_w | hzD0
          · rw [hz_w] at hadj; exfalso; exact hbS_w hadj
          rcases Finset.mem_insert.mp hzD0 with hz_v | hzD0
          · rw [hz_v] at hadj; exfalso; exact hbS_not_v ((G.mem_neighborFinset v bS).mpr hadj.symm)
          rw [Finset.mem_singleton.mp hzD0]; simp
      have h_y_B_disj : Disjoint ({y} : Finset V) B :=
        Finset.disjoint_singleton_left.mpr (fun h => G.loopless.irrefl y ((G.mem_neighborFinset y y).mp (Finset.mem_erase.mp h).2))
      have h_y_R_disj : Disjoint ({y} : Finset V) R := Finset.disjoint_singleton_left.mpr hy_not_R
      have hbS_split := deg4_split_three G (h4reg bS) h_y_B_disj h_y_R_disj hB_disj_R hbS_sub
      have hbS_y_card : (G.neighborFinset bS ∩ ({y} : Finset V)).card = 1 := by
        have hcap : G.neighborFinset bS ∩ ({y} : Finset V) = ({y} : Finset V) :=
          Finset.inter_eq_right.mpr (by intro t ht; rw [Finset.mem_singleton.mp ht]; exact ((G.mem_neighborFinset bS y).mpr hbS_y))
        rw [hcap, Finset.card_singleton]
      have hbS_B_R : (G.neighborFinset bS ∩ B).card + (G.neighborFinset bS ∩ R).card = 3 := by
        rw [hbS_y_card] at hbS_split
        omega
      have hbS_B_le2 : (G.neighborFinset bS ∩ B).card ≤ 2 := by
        have hsub : G.neighborFinset bS ∩ B ⊆ B.erase bS := fun z hz =>
          Finset.mem_erase.mpr ⟨fun heq => G.loopless.irrefl bS (heq ▸ ((G.mem_neighborFinset bS z).mp (Finset.mem_inter.mp hz).1)), (Finset.mem_inter.mp hz).2⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hbS_B, hB_card] at hle
        omega
      have hbS_R_le2 : (G.neighborFinset bS ∩ R).card ≤ 2 := hW_le2 bS hbS_in_W0
      -- global double count
      have hR_W0_ge2 : ∀ r ∈ R, 2 ≤ (G.neighborFinset r ∩ W₀).card := fun r hr => by
        have hs := deg_split_two G hdisj_RW (hR_nbr r hr)
        have hle := hR_le2 r hr
        have hd := h4reg r
        rw [hd] at hs
        omega
      have heRW_ge8 : 8 ≤ ∑ w ∈ W₀, (G.neighborFinset w ∩ R).card := by
        have h1 := Finset.sum_le_sum (fun r hr => hR_W0_ge2 r hr)
        have h8 : (∑ _r ∈ R, (2 : ℕ)) = 8 := by simp [hR_card]
        have h2 : 8 ≤ ∑ r ∈ R, (G.neighborFinset r ∩ W₀).card := by
          rw [h8] at h1; exact h1
        rw [sum_inter_card_eq G R W₀] at h2
        exact h2
      have hsum_W0_split : (∑ w ∈ W₀, (G.neighborFinset w ∩ R).card) =
          (∑ a ∈ A, (G.neighborFinset a ∩ R).card) + ∑ b ∈ B, (G.neighborFinset b ∩ R).card := by
        rw [hW0_eqAB, Finset.sum_union hAB_disj]
      -- M1': deg_R(aS) = 2
      have haS_R_card : (G.neighborFinset aS ∩ R).card = 2 := by
        by_contra hnot
        have hR_le1 : (G.neighborFinset aS ∩ R).card ≤ 1 := by omega
        have hA_eq2 : (G.neighborFinset aS ∩ A).card = 2 := by omega
        have hA_erase_card : (A.erase aS).card = 2 := by rw [Finset.card_erase_of_mem haS_A, hA_card]
        have hNbr_eq : G.neighborFinset aS ∩ A = A.erase aS := by
          apply Finset.eq_of_subset_of_card_le
          · intro z hz
            exact Finset.mem_erase.mpr ⟨fun heq => G.loopless.irrefl aS (heq ▸ ((G.mem_neighborFinset aS z).mp (Finset.mem_inter.mp hz).1)), (Finset.mem_inter.mp hz).2⟩
          · rw [hA_eq2, hA_erase_card]
        obtain ⟨a₁, a₂, ha₁₂, hA_erase_eq⟩ := Finset.card_eq_two.mp hA_erase_card
        have ha₁_mem : a₁ ∈ A.erase aS := hA_erase_eq ▸ Finset.mem_insert_self _ _
        have ha₂_mem : a₂ ∈ A.erase aS := hA_erase_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have ha₁_A : a₁ ∈ A := (Finset.mem_erase.mp ha₁_mem).2
        have ha₂_A : a₂ ∈ A := (Finset.mem_erase.mp ha₂_mem).2
        have ha₁_ne_aS : a₁ ≠ aS := (Finset.mem_erase.mp ha₁_mem).1
        have ha₂_ne_aS : a₂ ≠ aS := (Finset.mem_erase.mp ha₂_mem).1
        have ha₁_aS : G.Adj aS a₁ := (G.mem_neighborFinset aS a₁).mp (Finset.mem_inter.mp (hNbr_eq.symm ▸ ha₁_mem)).1
        have ha₂_aS : G.Adj aS a₂ := (G.mem_neighborFinset aS a₂).mp (Finset.mem_inter.mp (hNbr_eq.symm ▸ ha₂_mem)).1
        have ha₁_in_W0 : a₁ ∈ W₀ := hA_sub_W0 ha₁_A
        have ha₂_in_W0 : a₂ ∈ W₀ := hA_sub_W0 ha₂_A
        have ha₁_not_R : a₁ ∉ R := Finset.disjoint_right.mp hdisj_RW ha₁_in_W0
        have ha₂_not_R : a₂ ∉ R := Finset.disjoint_right.mp hdisj_RW ha₂_in_W0
        have ha₁_R_le1 : (G.neighborFinset a₁ ∩ R).card ≤ 1 :=
          deg_R_le_of_three_nbrs G R (h4reg a₁) (hA_adj_x0 a₁ ha₁_A) (hA_other_nu a₁ ha₁_A ha₁_ne_aS) ha₁_aS
            hx0_ne_u hx0_ne_aS hu_ne_aS hw_ne_x0 hw_ne_u hw_ne_aS
            hx0_not_R hu_not_R haS_not_R hw_not_R
        have ha₂_R_le1 : (G.neighborFinset a₂ ∩ R).card ≤ 1 :=
          deg_R_le_of_three_nbrs G R (h4reg a₂) (hA_adj_x0 a₂ ha₂_A) (hA_other_nu a₂ ha₂_A ha₂_ne_aS) ha₂_aS
            hx0_ne_u hx0_ne_aS hu_ne_aS hw_ne_x0 hw_ne_u hw_ne_aS
            hx0_not_R hu_not_R haS_not_R hw_not_R
        have heAR_le3 : (∑ a ∈ A, (G.neighborFinset a ∩ R).card) ≤ 3 := by
          have hA_eq : A = insert aS ({a₁, a₂} : Finset V) := by
            rw [← Finset.insert_erase haS_A, hA_erase_eq]
          rw [hA_eq, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
          · have h₁ := ha₁_R_le1
            have h₂ := ha₂_R_le1
            have hR := hR_le1
            omega
          · intro h; exact ha₁₂ (Finset.mem_singleton.mp h)
          · intro h
            rw [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with h | h; · exact ha₁_ne_aS h.symm
            exact ha₂_ne_aS h.symm
        have heBR_ge5 : 5 ≤ ∑ b ∈ B, (G.neighborFinset b ∩ R).card := by
          have h := heRW_ge8
          rw [hsum_W0_split] at h
          omega
        -- deg_R(bS) = 2
        have hbS_R_card : (G.neighborFinset bS ∩ R).card = 2 := by
          by_contra hnot'
          have hR_le1' : (G.neighborFinset bS ∩ R).card ≤ 1 := by omega
          have hB_eq2 : (G.neighborFinset bS ∩ B).card = 2 := by omega
          have hB_erase_card : (B.erase bS).card = 2 := by rw [Finset.card_erase_of_mem hbS_B, hB_card]
          have hNbr_eq' : G.neighborFinset bS ∩ B = B.erase bS := by
            apply Finset.eq_of_subset_of_card_le
            · intro z hz
              exact Finset.mem_erase.mpr ⟨fun heq => G.loopless.irrefl bS (heq ▸ ((G.mem_neighborFinset bS z).mp (Finset.mem_inter.mp hz).1)), (Finset.mem_inter.mp hz).2⟩
            · rw [hB_eq2, hB_erase_card]
          obtain ⟨b₁, b₂, hb₁₂, hB_erase_eq⟩ := Finset.card_eq_two.mp hB_erase_card
          have hb₁_mem : b₁ ∈ B.erase bS := hB_erase_eq ▸ Finset.mem_insert_self _ _
          have hb₂_mem : b₂ ∈ B.erase bS := hB_erase_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          have hb₁_B : b₁ ∈ B := (Finset.mem_erase.mp hb₁_mem).2
          have hb₂_B : b₂ ∈ B := (Finset.mem_erase.mp hb₂_mem).2
          have hb₁_ne_bS : b₁ ≠ bS := (Finset.mem_erase.mp hb₁_mem).1
          have hb₂_ne_bS : b₂ ≠ bS := (Finset.mem_erase.mp hb₂_mem).1
          have hb₁_bS : G.Adj bS b₁ := (G.mem_neighborFinset bS b₁).mp (Finset.mem_inter.mp (hNbr_eq'.symm ▸ hb₁_mem)).1
          have hb₂_bS : G.Adj bS b₂ := (G.mem_neighborFinset bS b₂).mp (Finset.mem_inter.mp (hNbr_eq'.symm ▸ hb₂_mem)).1
          have hb₁_in_W0 : b₁ ∈ W₀ := hB_sub_W0 hb₁_B
          have hb₂_in_W0 : b₂ ∈ W₀ := hB_sub_W0 hb₂_B
          have hb₁_not_R : b₁ ∉ R := Finset.disjoint_right.mp hdisj_RW hb₁_in_W0
          have hb₂_not_R : b₂ ∉ R := Finset.disjoint_right.mp hdisj_RW hb₂_in_W0
          have hb₁_R_le1 : (G.neighborFinset b₁ ∩ R).card ≤ 1 :=
            deg_R_le_of_three_nbrs G R (h4reg b₁) (hB_adj_y b₁ hb₁_B) (hB_other_nv b₁ hb₁_B hb₁_ne_bS) hb₁_bS
              hy_ne_v hy_ne_bS hv_ne_bS hw_ne_y hw_ne_v hw_ne_bS
              hy_not_R hv_not_R hbS_not_R hw_not_R
          have hb₂_R_le1 : (G.neighborFinset b₂ ∩ R).card ≤ 1 :=
            deg_R_le_of_three_nbrs G R (h4reg b₂) (hB_adj_y b₂ hb₂_B) (hB_other_nv b₂ hb₂_B hb₂_ne_bS) hb₂_bS
              hy_ne_v hy_ne_bS hv_ne_bS hw_ne_y hw_ne_v hw_ne_bS
              hy_not_R hv_not_R hbS_not_R hw_not_R
          have heBR_le3 : (∑ b ∈ B, (G.neighborFinset b ∩ R).card) ≤ 3 := by
            have hB_eq : B = insert bS ({b₁, b₂} : Finset V) := by
              rw [← Finset.insert_erase hbS_B, hB_erase_eq]
            rw [hB_eq, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
            · have h₁ := hb₁_R_le1
              have h₂ := hb₂_R_le1
              have hR' := hR_le1'
              omega
            · intro h; exact hb₁₂ (Finset.mem_singleton.mp h)
            · intro h
              rw [Finset.mem_insert, Finset.mem_singleton] at h
              rcases h with h | h; · exact hb₁_ne_bS h.symm
              exact hb₂_ne_bS h.symm
          omega
        -- deg_R(bS) = 2, so |N bS ∩ B| = 1
        have hbS_B_card : (G.neighborFinset bS ∩ B).card = 1 := by omega
        obtain ⟨bP, hbP_sing⟩ := Finset.card_eq_one.mp hbS_B_card
        have hbP_mem : bP ∈ G.neighborFinset bS ∩ B := hbP_sing ▸ Finset.mem_singleton_self bP
        have hbP_B : bP ∈ B := (Finset.mem_inter.mp hbP_mem).2
        have hbP_adj : G.Adj bS bP := (G.mem_neighborFinset bS bP).mp (Finset.mem_inter.mp hbP_mem).1
        have hbP_ne_bS : bP ≠ bS := fun heq => G.loopless.irrefl bS (heq ▸ hbP_adj)
        have hbP_mem_erase : bP ∈ B.erase bS := Finset.mem_erase.mpr ⟨hbP_ne_bS, hbP_B⟩
        have hbP_in_W0 : bP ∈ W₀ := hB_sub_W0 hbP_B
        have hbP_not_R : bP ∉ R := Finset.disjoint_right.mp hdisj_RW hbP_in_W0
        have hbP_R_le1 : (G.neighborFinset bP ∩ R).card ≤ 1 :=
          deg_R_le_of_three_nbrs G R (h4reg bP) (hB_adj_y bP hbP_B) (hB_other_nv bP hbP_B hbP_ne_bS) hbP_adj
            hy_ne_v hy_ne_bS hv_ne_bS hw_ne_y hw_ne_v hw_ne_bS
            hy_not_R hv_not_R hbS_not_R hw_not_R
        have hB_erase_bP_card : ((B.erase bS).erase bP).card = 1 := by
          rw [Finset.card_erase_of_mem hbP_mem_erase, Finset.card_erase_of_mem hbS_B, hB_card]
        obtain ⟨b'', hb''_sing⟩ := Finset.card_eq_one.mp hB_erase_bP_card
        have hb''_mem : b'' ∈ (B.erase bS).erase bP := hb''_sing ▸ Finset.mem_singleton_self b''
        have hb''_ne_bP : b'' ≠ bP := (Finset.mem_erase.mp hb''_mem).1
        have hb''_mem2 : b'' ∈ B.erase bS := (Finset.mem_erase.mp hb''_mem).2
        have hb''_ne_bS : b'' ≠ bS := (Finset.mem_erase.mp hb''_mem2).1
        have hb''_B : b'' ∈ B := (Finset.mem_erase.mp hb''_mem2).2
        have hb''_in_W0 : b'' ∈ W₀ := hB_sub_W0 hb''_B
        have hb''_not_R : b'' ∉ R := Finset.disjoint_right.mp hdisj_RW hb''_in_W0
        have hb''_R_le2 : (G.neighborFinset b'' ∩ R).card ≤ 2 :=
          deg_R_le_of_two_nbrs G R (h4reg b'') (hB_adj_y b'' hb''_B) (hB_other_nv b'' hb''_B hb''_ne_bS)
            hy_ne_v hw_ne_y hw_ne_v hy_not_R hv_not_R hw_not_R
        have hB_eq3 : B = insert bS (insert bP ({b''} : Finset V)) := by
          rw [← Finset.insert_erase hbS_B]
          rw [← Finset.insert_erase hbP_mem_erase, hb''_sing]
        have heBR_le5 : (∑ b ∈ B, (G.neighborFinset b ∩ R).card) ≤ 5 := by
          rw [hB_eq3, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
          · have h := hbS_R_card
            have hP := hbP_R_le1
            have hQ := hb''_R_le2
            omega
          · intro h; exact hb''_ne_bP (Finset.mem_singleton.mp h).symm
          · intro h
            rw [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with h | h; · exact hbP_ne_bS h.symm
            exact hb''_ne_bS h.symm
        have heBR_eq5 : (∑ b ∈ B, (G.neighborFinset b ∩ R).card) = 5 := by omega
        have hbP_R_eq1 : (G.neighborFinset bP ∩ R).card = 1 := by
          rw [hB_eq3, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton] at heBR_eq5
          · omega
          · intro h; exact hb''_ne_bP (Finset.mem_singleton.mp h).symm
          · intro h
            rw [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with h | h; · exact hbP_ne_bS h.symm
            exact hb''_ne_bS h.symm
        have hb''_R_eq2 : (G.neighborFinset b'' ∩ R).card = 2 := by
          rw [hB_eq3, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton] at heBR_eq5
          · omega
          · intro h; exact hb''_ne_bP (Finset.mem_singleton.mp h).symm
          · intro h
            rw [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with h | h; · exact hbP_ne_bS h.symm
            exact hb''_ne_bS h.symm
        -- [w ~ bP] = 0 and [w ~ b''] = 0
        have hbP_wR_le1 : (G.neighborFinset bP ∩ (insert w R)).card ≤ 1 :=
          wR_le_one_of_three_nbrs G R (h4reg bP) (hB_adj_y bP hbP_B) (hB_other_nv bP hbP_B hbP_ne_bS) hbP_adj
            hy_ne_v hy_ne_bS hv_ne_bS hw_ne_y hw_ne_v hw_ne_bS
            hy_not_R hv_not_R hbS_not_R hw_not_R
        have hbP_decomp : (G.neighborFinset bP ∩ (insert w R)).card =
            (G.neighborFinset bP ∩ ({w} : Finset V)).card + (G.neighborFinset bP ∩ R).card :=
          inter_insert_card (G.neighborFinset bP) w R hw_not_R
        have hbP_w_card0 : (G.neighborFinset bP ∩ ({w} : Finset V)).card = 0 := by
          rw [hbP_decomp, hbP_R_eq1] at hbP_wR_le1
          omega
        have hbP_not_w : ¬ G.Adj bP w := fun h =>
          have h1 : (G.neighborFinset bP ∩ ({w} : Finset V)).card = 1 := by
            have hcap : G.neighborFinset bP ∩ ({w} : Finset V) = ({w} : Finset V) :=
              Finset.inter_eq_right.mpr (by intro t ht; rw [Finset.mem_singleton.mp ht]; exact ((G.mem_neighborFinset bP w).mpr h))
            rw [hcap, Finset.card_singleton]
          by omega
        have hb''_wR_le2 : (G.neighborFinset b'' ∩ (insert w R)).card ≤ 2 :=
          wR_le_two_of_two_nbrs G R (h4reg b'') (hB_adj_y b'' hb''_B) (hB_other_nv b'' hb''_B hb''_ne_bS)
            hy_ne_v hw_ne_y hw_ne_v hy_not_R hv_not_R hw_not_R
        have hb''_decomp : (G.neighborFinset b'' ∩ (insert w R)).card =
            (G.neighborFinset b'' ∩ ({w} : Finset V)).card + (G.neighborFinset b'' ∩ R).card :=
          inter_insert_card (G.neighborFinset b'') w R hw_not_R
        have hb''_w_card0 : (G.neighborFinset b'' ∩ ({w} : Finset V)).card = 0 := by
          rw [hb''_decomp, hb''_R_eq2] at hb''_wR_le2
          omega
        have hb''_not_w : ¬ G.Adj b'' w := fun h =>
          have h1 : (G.neighborFinset b'' ∩ ({w} : Finset V)).card = 1 := by
            have hcap : G.neighborFinset b'' ∩ ({w} : Finset V) = ({w} : Finset V) :=
              Finset.inter_eq_right.mpr (by intro t ht; rw [Finset.mem_singleton.mp ht]; exact ((G.mem_neighborFinset b'' w).mpr h))
            rw [hcap, Finset.card_singleton]
          by omega
        -- w's W₀-neighbours ⊆ {a₁, a₂}
        have hw_W0_sub : G.neighborFinset w ∩ W₀ ⊆ ({a₁, a₂} : Finset V) := by
          intro t ht
          have htW : t ∈ W₀ := (Finset.mem_inter.mp ht).2
          have htN : G.Adj w t := (G.mem_neighborFinset w t).mp (Finset.mem_inter.mp ht).1
          rw [hW0_eqAB] at htW
          rcases Finset.mem_union.mp htW with htA | htB
          · by_cases ht_aS : t = aS
            · subst ht_aS; exfalso; exact haS_w htN.symm
            · have ht_erase : t ∈ A.erase aS := Finset.mem_erase.mpr ⟨ht_aS, htA⟩
              rw [hA_erase_eq, Finset.mem_insert, Finset.mem_singleton] at ht_erase
              rcases ht_erase with h | h; · rw [h]; exact Finset.mem_insert_self _ _
              rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          · by_cases ht_bS : t = bS
            · subst ht_bS; exfalso; exact hbS_w htN.symm
            by_cases ht_bP : t = bP
            · subst ht_bP; exfalso; exact hbP_not_w htN.symm
            by_cases ht_b'' : t = b''
            · subst ht_b''; exfalso; exact hb''_not_w htN.symm
            exfalso
            have htB' : t ∈ insert bS (insert bP ({b''} : Finset V)) := hB_eq3 ▸ htB
            rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at htB'
            rcases htB' with h | h; · exact ht_bS h
            rcases h with h | h; · exact ht_bP h
            exact ht_b'' h
        have hw_pair_card : ({a₁, a₂} : Finset V).card = 2 := Finset.card_pair ha₁₂
        have hw_W0_eq : G.neighborFinset w ∩ W₀ = ({a₁, a₂} : Finset V) := by
          apply Finset.eq_of_subset_of_card_le hw_W0_sub
          rw [hw_W0_card, hw_pair_card]
        have hw_a₁ : G.Adj w a₁ := (G.mem_neighborFinset w a₁).mp (Finset.mem_inter.mp (hw_W0_eq.symm ▸ Finset.mem_insert_self _ _)).1
        have hw_a₂ : G.Adj w a₂ := (G.mem_neighborFinset w a₂).mp (Finset.mem_inter.mp (hw_W0_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1
        have ha₁_wR_le1 : (G.neighborFinset a₁ ∩ (insert w R)).card ≤ 1 :=
          wR_le_one_of_three_nbrs G R (h4reg a₁) (hA_adj_x0 a₁ ha₁_A) (hA_other_nu a₁ ha₁_A ha₁_ne_aS) ha₁_aS
            hx0_ne_u hx0_ne_aS hu_ne_aS hw_ne_x0 hw_ne_u hw_ne_aS
            hx0_not_R hu_not_R haS_not_R hw_not_R
        have ha₁_decomp : (G.neighborFinset a₁ ∩ (insert w R)).card =
            (G.neighborFinset a₁ ∩ ({w} : Finset V)).card + (G.neighborFinset a₁ ∩ R).card :=
          inter_insert_card (G.neighborFinset a₁) w R hw_not_R
        have ha₁_wcard1 : (G.neighborFinset a₁ ∩ ({w} : Finset V)).card = 1 := by
          have hcap : G.neighborFinset a₁ ∩ ({w} : Finset V) = ({w} : Finset V) :=
            Finset.inter_eq_right.mpr (by intro t ht; rw [Finset.mem_singleton.mp ht]; exact ((G.mem_neighborFinset a₁ w).mpr hw_a₁.symm))
          rw [hcap, Finset.card_singleton]
        have ha₁_R0 : (G.neighborFinset a₁ ∩ R).card = 0 := by
          rw [ha₁_decomp, ha₁_wcard1] at ha₁_wR_le1
          omega
        have ha₂_wR_le1 : (G.neighborFinset a₂ ∩ (insert w R)).card ≤ 1 :=
          wR_le_one_of_three_nbrs G R (h4reg a₂) (hA_adj_x0 a₂ ha₂_A) (hA_other_nu a₂ ha₂_A ha₂_ne_aS) ha₂_aS
            hx0_ne_u hx0_ne_aS hu_ne_aS hw_ne_x0 hw_ne_u hw_ne_aS
            hx0_not_R hu_not_R haS_not_R hw_not_R
        have ha₂_decomp : (G.neighborFinset a₂ ∩ (insert w R)).card =
            (G.neighborFinset a₂ ∩ ({w} : Finset V)).card + (G.neighborFinset a₂ ∩ R).card :=
          inter_insert_card (G.neighborFinset a₂) w R hw_not_R
        have ha₂_wcard1 : (G.neighborFinset a₂ ∩ ({w} : Finset V)).card = 1 := by
          have hcap : G.neighborFinset a₂ ∩ ({w} : Finset V) = ({w} : Finset V) :=
            Finset.inter_eq_right.mpr (by intro t ht; rw [Finset.mem_singleton.mp ht]; exact ((G.mem_neighborFinset a₂ w).mpr hw_a₂.symm))
          rw [hcap, Finset.card_singleton]
        have ha₂_R0 : (G.neighborFinset a₂ ∩ R).card = 0 := by
          rw [ha₂_decomp, ha₂_wcard1] at ha₂_wR_le1
          omega
        have haS_R_eq1 : (G.neighborFinset aS ∩ R).card = 1 := by omega
        have heAR_eq1 : (∑ a ∈ A, (G.neighborFinset a ∩ R).card) = 1 := by
          have hA_eq : A = insert aS ({a₁, a₂} : Finset V) := by
            rw [← Finset.insert_erase haS_A, hA_erase_eq]
          rw [hA_eq, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
          · rw [haS_R_eq1, ha₁_R0, ha₂_R0]; omega
          · intro h; exact ha₁₂ (Finset.mem_singleton.mp h)
          · intro h
            rw [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with h | h; · exact ha₁_ne_aS h.symm
            exact ha₂_ne_aS h.symm
        have hsum6 : (∑ w ∈ W₀, (G.neighborFinset w ∩ R).card) = 6 := by
          rw [hsum_W0_split, heAR_eq1, heBR_eq5]
        omega
      -- deg_R(bS) = 2 (symmetric, using deg_R(aS) = 2)
      have hbS_R_card : (G.neighborFinset bS ∩ R).card = 2 := by
        by_contra hnot
        have hR_le1 : (G.neighborFinset bS ∩ R).card ≤ 1 := by omega
        have hB_eq2 : (G.neighborFinset bS ∩ B).card = 2 := by omega
        have hB_erase_card : (B.erase bS).card = 2 := by rw [Finset.card_erase_of_mem hbS_B, hB_card]
        have hNbr_eq : G.neighborFinset bS ∩ B = B.erase bS := by
          apply Finset.eq_of_subset_of_card_le
          · intro z hz
            exact Finset.mem_erase.mpr ⟨fun heq => G.loopless.irrefl bS (heq ▸ ((G.mem_neighborFinset bS z).mp (Finset.mem_inter.mp hz).1)), (Finset.mem_inter.mp hz).2⟩
          · rw [hB_eq2, hB_erase_card]
        obtain ⟨b₁, b₂, hb₁₂, hB_erase_eq⟩ := Finset.card_eq_two.mp hB_erase_card
        have hb₁_mem : b₁ ∈ B.erase bS := hB_erase_eq ▸ Finset.mem_insert_self _ _
        have hb₂_mem : b₂ ∈ B.erase bS := hB_erase_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hb₁_B : b₁ ∈ B := (Finset.mem_erase.mp hb₁_mem).2
        have hb₂_B : b₂ ∈ B := (Finset.mem_erase.mp hb₂_mem).2
        have hb₁_ne_bS : b₁ ≠ bS := (Finset.mem_erase.mp hb₁_mem).1
        have hb₂_ne_bS : b₂ ≠ bS := (Finset.mem_erase.mp hb₂_mem).1
        have hb₁_bS : G.Adj bS b₁ := (G.mem_neighborFinset bS b₁).mp (Finset.mem_inter.mp (hNbr_eq.symm ▸ hb₁_mem)).1
        have hb₂_bS : G.Adj bS b₂ := (G.mem_neighborFinset bS b₂).mp (Finset.mem_inter.mp (hNbr_eq.symm ▸ hb₂_mem)).1
        have hb₁_in_W0 : b₁ ∈ W₀ := hB_sub_W0 hb₁_B
        have hb₂_in_W0 : b₂ ∈ W₀ := hB_sub_W0 hb₂_B
        have hb₁_not_R : b₁ ∉ R := Finset.disjoint_right.mp hdisj_RW hb₁_in_W0
        have hb₂_not_R : b₂ ∉ R := Finset.disjoint_right.mp hdisj_RW hb₂_in_W0
        have hb₁_R_le1 : (G.neighborFinset b₁ ∩ R).card ≤ 1 :=
          deg_R_le_of_three_nbrs G R (h4reg b₁) (hB_adj_y b₁ hb₁_B) (hB_other_nv b₁ hb₁_B hb₁_ne_bS) hb₁_bS
            hy_ne_v hy_ne_bS hv_ne_bS hw_ne_y hw_ne_v hw_ne_bS
            hy_not_R hv_not_R hbS_not_R hw_not_R
        have hb₂_R_le1 : (G.neighborFinset b₂ ∩ R).card ≤ 1 :=
          deg_R_le_of_three_nbrs G R (h4reg b₂) (hB_adj_y b₂ hb₂_B) (hB_other_nv b₂ hb₂_B hb₂_ne_bS) hb₂_bS
            hy_ne_v hy_ne_bS hv_ne_bS hw_ne_y hw_ne_v hw_ne_bS
            hy_not_R hv_not_R hbS_not_R hw_not_R
        have heBR_le3 : (∑ b ∈ B, (G.neighborFinset b ∩ R).card) ≤ 3 := by
          have hB_eq : B = insert bS ({b₁, b₂} : Finset V) := by
            rw [← Finset.insert_erase hbS_B, hB_erase_eq]
          rw [hB_eq, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
          · have h₁ := hb₁_R_le1
            have h₂ := hb₂_R_le1
            have hR' := hR_le1
            omega
          · intro h; exact hb₁₂ (Finset.mem_singleton.mp h)
          · intro h
            rw [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with h | h; · exact hb₁_ne_bS h.symm
            exact hb₂_ne_bS h.symm
        have heAR_ge5 : 5 ≤ ∑ a ∈ A, (G.neighborFinset a ∩ R).card := by
          have h := heRW_ge8
          rw [hsum_W0_split] at h
          omega
        have haS_A_card : (G.neighborFinset aS ∩ A).card = 1 := by omega
        obtain ⟨aP, haP_sing⟩ := Finset.card_eq_one.mp haS_A_card
        have haP_mem : aP ∈ G.neighborFinset aS ∩ A := haP_sing ▸ Finset.mem_singleton_self aP
        have haP_A : aP ∈ A := (Finset.mem_inter.mp haP_mem).2
        have haP_adj : G.Adj aS aP := (G.mem_neighborFinset aS aP).mp (Finset.mem_inter.mp haP_mem).1
        have haP_ne_aS : aP ≠ aS := fun heq => G.loopless.irrefl aS (heq ▸ haP_adj)
        have haP_mem_erase : aP ∈ A.erase aS := Finset.mem_erase.mpr ⟨haP_ne_aS, haP_A⟩
        have haP_in_W0 : aP ∈ W₀ := hA_sub_W0 haP_A
        have haP_not_R : aP ∉ R := Finset.disjoint_right.mp hdisj_RW haP_in_W0
        have hx0_ne_aP : x₀ ≠ aP := fun heq =>
          G.loopless.irrefl x₀ ((G.mem_neighborFinset x₀ x₀).mp (heq ▸ (Finset.mem_erase.mp haP_A).2))
        have hu_ne_aP : u ≠ aP := fun heq => (Finset.mem_erase.mp haP_A).1 heq.symm
        have hw_ne_aP : w ≠ aP := fun heq => hw_not_A (heq ▸ haP_A)
        have haP_R_le1 : (G.neighborFinset aP ∩ R).card ≤ 1 :=
          deg_R_le_of_three_nbrs G R (h4reg aP) (hA_adj_x0 aP haP_A) (hA_other_nu aP haP_A haP_ne_aS) haP_adj
            hx0_ne_u hx0_ne_aS hu_ne_aS hw_ne_x0 hw_ne_u hw_ne_aS
            hx0_not_R hu_not_R haS_not_R hw_not_R
        have hA_erase_aP_card : ((A.erase aS).erase aP).card = 1 := by
          rw [Finset.card_erase_of_mem haP_mem_erase, Finset.card_erase_of_mem haS_A, hA_card]
        obtain ⟨a'', ha''_sing⟩ := Finset.card_eq_one.mp hA_erase_aP_card
        have ha''_mem : a'' ∈ (A.erase aS).erase aP := ha''_sing ▸ Finset.mem_singleton_self a''
        have ha''_ne_aP : a'' ≠ aP := (Finset.mem_erase.mp ha''_mem).1
        have ha''_mem2 : a'' ∈ A.erase aS := (Finset.mem_erase.mp ha''_mem).2
        have ha''_ne_aS : a'' ≠ aS := (Finset.mem_erase.mp ha''_mem2).1
        have ha''_A : a'' ∈ A := (Finset.mem_erase.mp ha''_mem2).2
        have ha''_in_W0 : a'' ∈ W₀ := hA_sub_W0 ha''_A
        have ha''_not_R : a'' ∉ R := Finset.disjoint_right.mp hdisj_RW ha''_in_W0
        have ha''_R_le2 : (G.neighborFinset a'' ∩ R).card ≤ 2 :=
          deg_R_le_of_two_nbrs G R (h4reg a'') (hA_adj_x0 a'' ha''_A) (hA_other_nu a'' ha''_A ha''_ne_aS)
            hx0_ne_u hw_ne_x0 hw_ne_u hx0_not_R hu_not_R hw_not_R
        have hA_eq3 : A = insert aS (insert aP ({a''} : Finset V)) := by
          rw [← Finset.insert_erase haS_A]
          rw [← Finset.insert_erase haP_mem_erase, ha''_sing]
        have heAR_le5 : (∑ a ∈ A, (G.neighborFinset a ∩ R).card) ≤ 5 := by
          rw [hA_eq3, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
          · have h := haS_R_card
            have hP := haP_R_le1
            have hQ := ha''_R_le2
            omega
          · intro h; exact ha''_ne_aP (Finset.mem_singleton.mp h).symm
          · intro h
            rw [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with h | h; · exact haP_ne_aS h.symm
            exact ha''_ne_aS h.symm
        have heAR_eq5 : (∑ a ∈ A, (G.neighborFinset a ∩ R).card) = 5 := by omega
        have haP_R_eq1 : (G.neighborFinset aP ∩ R).card = 1 := by
          rw [hA_eq3, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton] at heAR_eq5
          · omega
          · intro h; exact ha''_ne_aP (Finset.mem_singleton.mp h).symm
          · intro h
            rw [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with h | h; · exact haP_ne_aS h.symm
            exact ha''_ne_aS h.symm
        have ha''_R_eq2 : (G.neighborFinset a'' ∩ R).card = 2 := by
          rw [hA_eq3, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton] at heAR_eq5
          · omega
          · intro h; exact ha''_ne_aP (Finset.mem_singleton.mp h).symm
          · intro h
            rw [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with h | h; · exact haP_ne_aS h.symm
            exact ha''_ne_aS h.symm
        -- [w ~ aP] = 0 and [w ~ a''] = 0
        have haP_wR_le1 : (G.neighborFinset aP ∩ (insert w R)).card ≤ 1 :=
          wR_le_one_of_three_nbrs G R (h4reg aP) (hA_adj_x0 aP haP_A) (hA_other_nu aP haP_A haP_ne_aS) haP_adj
            hx0_ne_u hx0_ne_aS hu_ne_aS hw_ne_x0 hw_ne_u hw_ne_aS
            hx0_not_R hu_not_R haS_not_R hw_not_R
        have haP_decomp : (G.neighborFinset aP ∩ (insert w R)).card =
            (G.neighborFinset aP ∩ ({w} : Finset V)).card + (G.neighborFinset aP ∩ R).card :=
          inter_insert_card (G.neighborFinset aP) w R hw_not_R
        have haP_w_card0 : (G.neighborFinset aP ∩ ({w} : Finset V)).card = 0 := by
          rw [haP_decomp, haP_R_eq1] at haP_wR_le1
          omega
        have haP_not_w : ¬ G.Adj aP w := fun h =>
          have h1 : (G.neighborFinset aP ∩ ({w} : Finset V)).card = 1 := by
            have hcap : G.neighborFinset aP ∩ ({w} : Finset V) = ({w} : Finset V) :=
              Finset.inter_eq_right.mpr (by intro t ht; rw [Finset.mem_singleton.mp ht]; exact ((G.mem_neighborFinset aP w).mpr h))
            rw [hcap, Finset.card_singleton]
          by omega
        have ha''_wR_le2 : (G.neighborFinset a'' ∩ (insert w R)).card ≤ 2 :=
          wR_le_two_of_two_nbrs G R (h4reg a'') (hA_adj_x0 a'' ha''_A) (hA_other_nu a'' ha''_A ha''_ne_aS)
            hx0_ne_u hw_ne_x0 hw_ne_u hx0_not_R hu_not_R hw_not_R
        have ha''_decomp : (G.neighborFinset a'' ∩ (insert w R)).card =
            (G.neighborFinset a'' ∩ ({w} : Finset V)).card + (G.neighborFinset a'' ∩ R).card :=
          inter_insert_card (G.neighborFinset a'') w R hw_not_R
        have ha''_w_card0 : (G.neighborFinset a'' ∩ ({w} : Finset V)).card = 0 := by
          rw [ha''_decomp, ha''_R_eq2] at ha''_wR_le2
          omega
        have ha''_not_w : ¬ G.Adj a'' w := fun h =>
          have h1 : (G.neighborFinset a'' ∩ ({w} : Finset V)).card = 1 := by
            have hcap : G.neighborFinset a'' ∩ ({w} : Finset V) = ({w} : Finset V) :=
              Finset.inter_eq_right.mpr (by intro t ht; rw [Finset.mem_singleton.mp ht]; exact ((G.mem_neighborFinset a'' w).mpr h))
            rw [hcap, Finset.card_singleton]
          by omega
        -- w's W₀-neighbours ⊆ {b₁, b₂}
        have hw_W0_sub : G.neighborFinset w ∩ W₀ ⊆ ({b₁, b₂} : Finset V) := by
          intro t ht
          have htW : t ∈ W₀ := (Finset.mem_inter.mp ht).2
          have htN : G.Adj w t := (G.mem_neighborFinset w t).mp (Finset.mem_inter.mp ht).1
          rw [hW0_eqAB] at htW
          rcases Finset.mem_union.mp htW with htA | htB
          · by_cases ht_aS : t = aS
            · subst ht_aS; exfalso; exact haS_w htN.symm
            by_cases ht_aP : t = aP
            · subst ht_aP; exfalso; exact haP_not_w htN.symm
            by_cases ht_a'' : t = a''
            · subst ht_a''; exfalso; exact ha''_not_w htN.symm
            exfalso
            have htA' : t ∈ insert aS (insert aP ({a''} : Finset V)) := hA_eq3 ▸ htA
            rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at htA'
            rcases htA' with h | h; · exact ht_aS h
            rcases h with h | h; · exact ht_aP h
            exact ht_a'' h
          · by_cases ht_bS : t = bS
            · subst ht_bS; exfalso; exact hbS_w htN.symm
            · have ht_erase : t ∈ B.erase bS := Finset.mem_erase.mpr ⟨ht_bS, htB⟩
              rw [hB_erase_eq, Finset.mem_insert, Finset.mem_singleton] at ht_erase
              rcases ht_erase with h | h; · rw [h]; exact Finset.mem_insert_self _ _
              rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hw_pair_card : ({b₁, b₂} : Finset V).card = 2 := Finset.card_pair hb₁₂
        have hw_W0_eq : G.neighborFinset w ∩ W₀ = ({b₁, b₂} : Finset V) := by
          apply Finset.eq_of_subset_of_card_le hw_W0_sub
          rw [hw_W0_card, hw_pair_card]
        have hw_b₁ : G.Adj w b₁ := (G.mem_neighborFinset w b₁).mp (Finset.mem_inter.mp (hw_W0_eq.symm ▸ Finset.mem_insert_self _ _)).1
        have hw_b₂ : G.Adj w b₂ := (G.mem_neighborFinset w b₂).mp (Finset.mem_inter.mp (hw_W0_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1
        have hb₁_wR_le1 : (G.neighborFinset b₁ ∩ (insert w R)).card ≤ 1 :=
          wR_le_one_of_three_nbrs G R (h4reg b₁) (hB_adj_y b₁ hb₁_B) (hB_other_nv b₁ hb₁_B hb₁_ne_bS) hb₁_bS
            hy_ne_v hy_ne_bS hv_ne_bS hw_ne_y hw_ne_v hw_ne_bS
            hy_not_R hv_not_R hbS_not_R hw_not_R
        have hb₁_decomp : (G.neighborFinset b₁ ∩ (insert w R)).card =
            (G.neighborFinset b₁ ∩ ({w} : Finset V)).card + (G.neighborFinset b₁ ∩ R).card :=
          inter_insert_card (G.neighborFinset b₁) w R hw_not_R
        have hb₁_wcard1 : (G.neighborFinset b₁ ∩ ({w} : Finset V)).card = 1 := by
          have hcap : G.neighborFinset b₁ ∩ ({w} : Finset V) = ({w} : Finset V) :=
            Finset.inter_eq_right.mpr (by intro t ht; rw [Finset.mem_singleton.mp ht]; exact ((G.mem_neighborFinset b₁ w).mpr hw_b₁.symm))
          rw [hcap, Finset.card_singleton]
        have hb₁_R0 : (G.neighborFinset b₁ ∩ R).card = 0 := by
          rw [hb₁_decomp, hb₁_wcard1] at hb₁_wR_le1
          omega
        have hb₂_wR_le1 : (G.neighborFinset b₂ ∩ (insert w R)).card ≤ 1 :=
          wR_le_one_of_three_nbrs G R (h4reg b₂) (hB_adj_y b₂ hb₂_B) (hB_other_nv b₂ hb₂_B hb₂_ne_bS) hb₂_bS
            hy_ne_v hy_ne_bS hv_ne_bS hw_ne_y hw_ne_v hw_ne_bS
            hy_not_R hv_not_R hbS_not_R hw_not_R
        have hb₂_decomp : (G.neighborFinset b₂ ∩ (insert w R)).card =
            (G.neighborFinset b₂ ∩ ({w} : Finset V)).card + (G.neighborFinset b₂ ∩ R).card :=
          inter_insert_card (G.neighborFinset b₂) w R hw_not_R
        have hb₂_wcard1 : (G.neighborFinset b₂ ∩ ({w} : Finset V)).card = 1 := by
          have hcap : G.neighborFinset b₂ ∩ ({w} : Finset V) = ({w} : Finset V) :=
            Finset.inter_eq_right.mpr (by intro t ht; rw [Finset.mem_singleton.mp ht]; exact ((G.mem_neighborFinset b₂ w).mpr hw_b₂.symm))
          rw [hcap, Finset.card_singleton]
        have hb₂_R0 : (G.neighborFinset b₂ ∩ R).card = 0 := by
          rw [hb₂_decomp, hb₂_wcard1] at hb₂_wR_le1
          omega
        have hbS_R_eq1 : (G.neighborFinset bS ∩ R).card = 1 := by omega
        have heBR_eq1 : (∑ b ∈ B, (G.neighborFinset b ∩ R).card) = 1 := by
          have hB_eq : B = insert bS ({b₁, b₂} : Finset V) := by
            rw [← Finset.insert_erase hbS_B, hB_erase_eq]
          rw [hB_eq, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
          · rw [hbS_R_eq1, hb₁_R0, hb₂_R0]; omega
          · intro h; exact hb₁₂ (Finset.mem_singleton.mp h)
          · intro h
            rw [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with h | h; · exact hb₁_ne_bS h.symm
            exact hb₂_ne_bS h.symm
        have hsum6 : (∑ w ∈ W₀, (G.neighborFinset w ∩ R).card) = 6 := by
          rw [hsum_W0_split, heAR_eq5, heBR_eq1]
        omega
      -- extract the unique A-neighbour of aS and B-neighbour of bS
      have haS_A_card : (G.neighborFinset aS ∩ A).card = 1 := by omega
      obtain ⟨aP, haP_sing⟩ := Finset.card_eq_one.mp haS_A_card
      have haP_mem : aP ∈ G.neighborFinset aS ∩ A := haP_sing ▸ Finset.mem_singleton_self aP
      have haP_A : aP ∈ A := (Finset.mem_inter.mp haP_mem).2
      have haP_adj : G.Adj aS aP := (G.mem_neighborFinset aS aP).mp (Finset.mem_inter.mp haP_mem).1
      have haP_ne_aS : aP ≠ aS := fun heq => G.loopless.irrefl aS (heq ▸ haP_adj)
      have hbS_B_card : (G.neighborFinset bS ∩ B).card = 1 := by omega
      obtain ⟨bP, hbP_sing⟩ := Finset.card_eq_one.mp hbS_B_card
      have hbP_mem : bP ∈ G.neighborFinset bS ∩ B := hbP_sing ▸ Finset.mem_singleton_self bP
      have hbP_B : bP ∈ B := (Finset.mem_inter.mp hbP_mem).2
      have hbP_adj : G.Adj bS bP := (G.mem_neighborFinset bS bP).mp (Finset.mem_inter.mp hbP_mem).1
      have hbP_ne_bS : bP ≠ bS := fun heq => G.loopless.irrefl bS (heq ▸ hbP_adj)
      have hx0_ne_aP : x₀ ≠ aP := fun heq =>
        G.loopless.irrefl x₀ ((G.mem_neighborFinset x₀ x₀).mp (heq ▸ (Finset.mem_erase.mp haP_A).2))
      have hu_ne_aP : u ≠ aP := fun heq => (Finset.mem_erase.mp haP_A).1 heq.symm
      have hw_ne_aP : w ≠ aP := fun heq => hw_not_A (heq ▸ haP_A)
      have hy_ne_bP : y ≠ bP := fun heq =>
        G.loopless.irrefl y ((G.mem_neighborFinset y y).mp (heq ▸ (Finset.mem_erase.mp hbP_B).2))
      have hv_ne_bP : v ≠ bP := fun heq => (Finset.mem_erase.mp hbP_B).1 heq.symm
      have hw_ne_bP : w ≠ bP := fun heq => hw_not_B (heq ▸ hbP_B)
      have haP_in_W0 : aP ∈ W₀ := hA_sub_W0 haP_A
      have hbP_in_W0 : bP ∈ W₀ := hB_sub_W0 hbP_B
      have haP_not_R : aP ∉ R := Finset.disjoint_right.mp hdisj_RW haP_in_W0
      have hbP_not_R : bP ∉ R := Finset.disjoint_right.mp hdisj_RW hbP_in_W0
      have haP_R_le1 : (G.neighborFinset aP ∩ R).card ≤ 1 :=
        deg_R_le_of_three_nbrs G R (h4reg aP) (hA_adj_x0 aP haP_A) (hA_other_nu aP haP_A haP_ne_aS) haP_adj
          hx0_ne_u hx0_ne_aS hu_ne_aS hw_ne_x0 hw_ne_u hw_ne_aS hx0_not_R hu_not_R haS_not_R hw_not_R
      have hbP_R_le1 : (G.neighborFinset bP ∩ R).card ≤ 1 :=
        deg_R_le_of_three_nbrs G R (h4reg bP) (hB_adj_y bP hbP_B) (hB_other_nv bP hbP_B hbP_ne_bS) hbP_adj
          hy_ne_v hy_ne_bS hv_ne_bS hw_ne_y hw_ne_v hw_ne_bS hy_not_R hv_not_R hbS_not_R hw_not_R
      -- M2 selection + M3 CDS
      by_cases hbP_R1 : (G.neighborFinset bP ∩ R).card = 1
      · -- Branch A: bP covers one R-vertex; core {x₀,u,w,v}, key bP
        have hX3 : (R \ G.neighborFinset bP).card = 3 := by
          rw [Finset.card_sdiff, hbP_R1, hR_card]
        have hI5 : (W₀.erase bP).card = 5 := by rw [Finset.card_erase_of_mem hbP_in_W0, hW0_card]
        have hC_le2 : ∀ i ∈ W₀.erase bP, (G.neighborFinset i ∩ (R \ G.neighborFinset bP)).card ≤ 2 := fun i hi => by
          have hle := hW_le2 i (Finset.mem_erase.mp hi).2
          have hsub : G.neighborFinset i ∩ (R \ G.neighborFinset bP) ⊆ G.neighborFinset i ∩ R := by
            intro z hz
            exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1, (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz).2).1⟩
          exact (Finset.card_le_card hsub).trans hle
        have hcover : ∀ x ∈ R \ G.neighborFinset bP,
            2 ≤ ((W₀.erase bP).filter (fun i => x ∈ G.neighborFinset i)).card := fun x hx => by
          have hxR : x ∈ R := (Finset.mem_sdiff.mp hx).1
          have hx_not : x ∉ G.neighborFinset bP := (Finset.mem_sdiff.mp hx).2
          have hbP_notNx : bP ∉ G.neighborFinset x := fun h => hx_not ((G.mem_neighborFinset bP x).mpr ((G.mem_neighborFinset x bP).mp h).symm)
          have hfilter_eq : (W₀.erase bP).filter (fun i => x ∈ G.neighborFinset i) =
              W₀.filter (fun i => x ∈ G.neighborFinset i) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨⟨_, hiW⟩, hxN⟩; exact ⟨hiW, hxN⟩
            · intro ⟨hiW, hxN⟩
              exact ⟨⟨(fun heq => hx_not (heq ▸ hxN)), hiW⟩, hxN⟩
          rw [hfilter_eq, filter_adj_card_eq_inter]
          exact hR_W0_ge2 x hxR
        obtain ⟨i₁, hi₁, i₂, hi₂, hne, hcoverX⟩ :=
          exists_pair_cover_three (R \ G.neighborFinset bP) (W₀.erase bP) hX3 hI5
            (fun i => G.neighborFinset i) hC_le2 hcover
        have hi₁_W : i₁ ∈ W₀ := (Finset.mem_erase.mp hi₁).2
        have hi₂_W : i₂ ∈ W₀ := (Finset.mem_erase.mp hi₂).2
        let T := insert bP (insert i₁ ({i₂} : Finset V))
        have hT_sub : T ⊆ W₀ := by
          intro t ht
          rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with h | h; · rw [h]; exact hbP_in_W0
          rcases h with h | h; · rw [h]; exact hi₁_W
          rw [h]; exact hi₂_W
        have hbP_T : bP ∈ T := by dsimp [T]; exact Finset.mem_insert_self _ _
        have hT_cover : ∀ r ∈ R, (G.neighborFinset r ∩ T).Nonempty := fun r hr => by
          by_cases hr_bP : r ∈ G.neighborFinset bP
          · exact ⟨bP, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset r bP).mpr ((G.mem_neighborFinset bP r).mp hr_bP).symm, hbP_T⟩⟩
          · have hrX : r ∈ R \ G.neighborFinset bP := Finset.mem_sdiff.mpr ⟨hr, hr_bP⟩
            have hr_cov : r ∈ G.neighborFinset i₁ ∪ G.neighborFinset i₂ := hcoverX hrX
            rcases Finset.mem_union.mp hr_cov with h1 | h2
            · exact ⟨i₁, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset r i₁).mpr ((G.mem_neighborFinset i₁ r).mp h1).symm,
                by dsimp [T]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩⟩
            · exact ⟨i₂, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset r i₂).mpr ((G.mem_neighborFinset i₂ r).mp h2).symm,
                by dsimp [T]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩⟩
        let C := ({x₀, u, w, v} : Finset V)
        have hC_conn : (G.induce (C : Set V)).Connected := by
          dsimp [C]
          have c1 : (G.induce (({v} : Finset V) : Set V)).Connected :=
            connected_insert_star G v ∅ fun _ h => absurd h (Finset.notMem_empty _)
          have c2 := connected_insert_of_adj G {v} c1 w v (Finset.mem_singleton_self v) hwv.symm
          have c3 := connected_insert_of_adj G (insert w {v}) c2 u w (Finset.mem_insert_self _ _) huw.symm
          exact connected_insert_of_adj G (insert u (insert w {v})) c3 x₀ u (Finset.mem_insert_self _ _) hxu.symm
        have hv_C : v ∈ C := by dsimp [C]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)))
        have hx0_C : x₀ ∈ C := by dsimp [C]; exact Finset.mem_insert_self _ _
        have hbP_attach : ∃ d ∈ C, G.Adj d bP := ⟨v, hv_C, hB_other_nv bP hbP_B hbP_ne_bS⟩
        have hC_bP_conn : (G.induce ((C ∪ ({bP} : Finset V) : Finset V) : Set V)).Connected :=
          connected_union_attach G C ({bP} : Finset V) hC_conn (fun t ht => by
            rw [Finset.mem_singleton.mp ht]; exact hbP_attach)
        have hT'_attach : ∀ t ∈ T.erase bP, ∃ d ∈ C ∪ ({bP} : Finset V), G.Adj d t := fun t ht => by
          have ht_ne : t ≠ bP := (Finset.mem_erase.mp ht).1
          have htT : t ∈ T := (Finset.mem_erase.mp ht).2
          have htW : t ∈ W₀ := hT_sub htT
          rw [hW0_eqAB] at htW
          rcases Finset.mem_union.mp htW with htA | htB
          · exact ⟨x₀, Finset.mem_union_left _ hx0_C, hA_adj_x0 t htA⟩
          · by_cases ht_bS : t = bS
            · subst ht_bS
              exact ⟨bP, Finset.mem_union_right _ (Finset.mem_singleton_self _), hbP_adj.symm⟩
            · exact ⟨v, Finset.mem_union_left _ hv_C, hB_other_nv t htB ht_bS⟩
        have hconn' : (G.induce ((C ∪ ({bP} : Finset V) ∪ (T.erase bP) : Finset V) : Set V)).Connected :=
          connected_union_attach G (C ∪ ({bP} : Finset V)) (T.erase bP) hC_bP_conn hT'_attach
        have hT_union : ({bP} : Finset V) ∪ (T.erase bP) = T := by
          ext x
          simp only [Finset.mem_union, Finset.mem_singleton]
          constructor
          · rintro (hx | hx)
            · rw [hx]; exact hbP_T
            · exact (Finset.mem_erase.mp hx).2
          · intro hxT
            by_cases hx : x = bP
            · exact Or.inl hx
            · exact Or.inr (Finset.mem_erase.mpr ⟨hx, hxT⟩)
        have hD_eq : C ∪ ({bP} : Finset V) ∪ (T.erase bP) = C ∪ T := by
          rw [Finset.union_assoc, hT_union]
        let D := C ∪ T
        have hD_conn : (G.induce (D : Set V)).Connected := by dsimp [D]; exact hD_eq ▸ hconn'
        have hD_ne : D.Nonempty := ⟨x₀, by dsimp [D]; exact Finset.mem_union_left _ hx0_C⟩
        have hD_card : D.card ≤ 7 := by
          dsimp [D]
          have h := Finset.card_union_le C T
          have hcore : C.card ≤ 4 := by
            dsimp [C]
            exact card_insert_le_add x₀ _ (card_insert_le_add u _ (card_insert_le_add w {v} (by simp)))
          have hT_le3 : T.card ≤ 3 := by
            dsimp [T]
            exact card_insert_le_add bP _ (card_insert_le_add i₁ {i₂} (by simp))
          omega
        refine ls_ge_8_of_cds_sup15 G hConn hn15 D ∅ hD_ne hD_conn ?_ ?_
        · intro z hzD hno
          exfalso
          rcases hV_split z with hzR | hzW | hzD0
          · obtain ⟨t, ht⟩ := hT_cover z hzR
            rw [Finset.mem_inter] at ht
            exact hno t (by dsimp [D]; exact Finset.mem_union_right _ ht.2) ((G.mem_neighborFinset z t).mp ht.1).symm
          · rw [hW0_eqAB] at hzW
            rcases Finset.mem_union.mp hzW with hzA | hzB
            · exact hno x₀ (by dsimp [D]; exact Finset.mem_union_left _ hx0_C) (hA_adj_x0 z hzA)
            · by_cases hz_bS : z = bS
              · subst hz_bS
                exact hno bP (by dsimp [D]; exact Finset.mem_union_right _ hbP_T) hbP_adj.symm
              · exact hno v (by dsimp [D]; exact Finset.mem_union_left _ hv_C) (hB_other_nv z hzB hz_bS)
          · rcases Finset.mem_insert.mp hzD0 with hz_x0 | hzD0
            · subst z; exact hzD (by dsimp [D]; exact Finset.mem_union_left _ hx0_C)
            rcases Finset.mem_insert.mp hzD0 with hz_u | hzD0
            · subst z; exact hzD (by dsimp [D]; exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
            rcases Finset.mem_insert.mp hzD0 with hz_w | hzD0
            · subst z; exact hzD (by dsimp [D]; exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
            rcases Finset.mem_insert.mp hzD0 with hz_v | hzD0
            · subst z; exact hzD (by dsimp [D]; exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
            · have hz_y : z = y := Finset.mem_singleton.mp hzD0
              subst z
              exact hno v (by dsimp [D]; exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))) hvy
        · rw [Finset.card_empty]; omega
      · -- Branch B: deg_R(bP) = 0; selection with key aP, core {u,w,v,y}
        have hbP_R0 : (G.neighborFinset bP ∩ R).card = 0 := by omega
        have hsel : ∃ i₁ ∈ W₀.erase aP, ∃ i₂ ∈ W₀.erase aP, i₁ ≠ i₂ ∧
            (R \ G.neighborFinset aP) ⊆ G.neighborFinset i₁ ∪ G.neighborFinset i₂ := by
          by_cases haP_R1 : (G.neighborFinset aP ∩ R).card = 1
          · have hX3 : (R \ G.neighborFinset aP).card = 3 := by
              rw [Finset.card_sdiff, haP_R1, hR_card]
            have hI5 : (W₀.erase aP).card = 5 := by rw [Finset.card_erase_of_mem haP_in_W0, hW0_card]
            have hC_le2 : ∀ i ∈ W₀.erase aP, (G.neighborFinset i ∩ (R \ G.neighborFinset aP)).card ≤ 2 := fun i hi => by
              have hle := hW_le2 i (Finset.mem_erase.mp hi).2
              have hsub : G.neighborFinset i ∩ (R \ G.neighborFinset aP) ⊆ G.neighborFinset i ∩ R := by
                intro z hz
                exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1, (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz).2).1⟩
              exact (Finset.card_le_card hsub).trans hle
            have hcover : ∀ x ∈ R \ G.neighborFinset aP,
                2 ≤ ((W₀.erase aP).filter (fun i => x ∈ G.neighborFinset i)).card := fun x hx => by
              have hxR : x ∈ R := (Finset.mem_sdiff.mp hx).1
              have hx_not : x ∉ G.neighborFinset aP := (Finset.mem_sdiff.mp hx).2
              have haP_notNx : aP ∉ G.neighborFinset x := fun h =>
                hx_not ((G.mem_neighborFinset aP x).mpr ((G.mem_neighborFinset x aP).mp h).symm)
              have hfilter_eq : (W₀.erase aP).filter (fun i => x ∈ G.neighborFinset i) =
                  W₀.filter (fun i => x ∈ G.neighborFinset i) := by
                ext i; simp only [Finset.mem_filter, Finset.mem_erase]
                constructor
                · rintro ⟨⟨_, hiW⟩, hxN⟩; exact ⟨hiW, hxN⟩
                · intro ⟨hiW, hxN⟩
                  exact ⟨⟨(fun heq => hx_not (heq ▸ hxN)), hiW⟩, hxN⟩
              rw [hfilter_eq, filter_adj_card_eq_inter]
              exact hR_W0_ge2 x hxR
            exact exists_pair_cover_three (R \ G.neighborFinset aP) (W₀.erase aP) hX3 hI5
              (fun i => G.neighborFinset i) hC_le2 hcover
          · have haP_R0 : (G.neighborFinset aP ∩ R).card = 0 := by omega
            have hbP_ne_aP : bP ≠ aP := by
              intro heq
              have haB : aP ∈ B := heq ▸ hbP_B
              exact Finset.disjoint_left.mp hAB_disj haP_A haB
            have hI4 : ((W₀.erase aP).erase bP).card = 4 := by
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hbP_ne_aP, hbP_in_W0⟩),
                Finset.card_erase_of_mem haP_in_W0, hW0_card]
            have hC_le2 : ∀ i ∈ (W₀.erase aP).erase bP, (G.neighborFinset i ∩ R).card ≤ 2 := fun i hi =>
              hW_le2 i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2
            have hcover : ∀ x ∈ R,
                2 ≤ (((W₀.erase aP).erase bP).filter (fun i => x ∈ G.neighborFinset i)).card := fun x hx => by
              have haP_notNx : aP ∉ G.neighborFinset x := fun h =>
                have hxN : x ∈ G.neighborFinset aP := (G.mem_neighborFinset aP x).mpr ((G.mem_neighborFinset x aP).mp h).symm
                have hmem : x ∈ G.neighborFinset aP ∩ R := Finset.mem_inter.mpr ⟨hxN, hx⟩
                have hmem_empty : x ∈ (∅ : Finset V) := (Finset.card_eq_zero.mp haP_R0) ▸ hmem
                Finset.notMem_empty x hmem_empty
              have hbP_notNx : bP ∉ G.neighborFinset x := fun h =>
                have hxN : x ∈ G.neighborFinset bP := (G.mem_neighborFinset bP x).mpr ((G.mem_neighborFinset x bP).mp h).symm
                have hmem : x ∈ G.neighborFinset bP ∩ R := Finset.mem_inter.mpr ⟨hxN, hx⟩
                have hmem_empty : x ∈ (∅ : Finset V) := (Finset.card_eq_zero.mp hbP_R0) ▸ hmem
                Finset.notMem_empty x hmem_empty
              have hfilter_eq : ((W₀.erase aP).erase bP).filter (fun i => x ∈ G.neighborFinset i) =
                  W₀.filter (fun i => x ∈ G.neighborFinset i) := by
                ext i; simp only [Finset.mem_filter, Finset.mem_erase]
                constructor
                · rintro ⟨hE, hxN⟩; exact ⟨hE.2.2, hxN⟩
                · intro ⟨hiW, hxN⟩
                  have hi_ne_bP : i ≠ bP := fun heq => hbP_notNx
                    ((G.mem_neighborFinset x bP).mpr ((G.mem_neighborFinset bP x).mp (heq ▸ hxN)).symm)
                  have hi_ne_aP : i ≠ aP := fun heq => haP_notNx
                    ((G.mem_neighborFinset x aP).mpr ((G.mem_neighborFinset aP x).mp (heq ▸ hxN)).symm)
                  refine ⟨⟨hi_ne_bP, ⟨hi_ne_aP, hiW⟩⟩, hxN⟩
              rw [hfilter_eq, filter_adj_card_eq_inter]
              exact hR_W0_ge2 x hx
            obtain ⟨i₁, hi₁, i₂, hi₂, hne, hcoverR⟩ :=
              exists_pair_cover_four R ((W₀.erase aP).erase bP) hR_card hI4 (fun i => G.neighborFinset i) hC_le2 hcover
            refine ⟨i₁, (Finset.mem_erase.mp hi₁).2, i₂, (Finset.mem_erase.mp hi₂).2, hne, ?_⟩
            intro r hr
            exact hcoverR (Finset.mem_sdiff.mp hr).1
        obtain ⟨i₁, hi₁, i₂, hi₂, hne, hcoverX⟩ := hsel
        have hi₁_W : i₁ ∈ W₀ := (Finset.mem_erase.mp hi₁).2
        have hi₂_W : i₂ ∈ W₀ := (Finset.mem_erase.mp hi₂).2
        let T := insert aP (insert i₁ ({i₂} : Finset V))
        have hT_sub : T ⊆ W₀ := by
          intro t ht
          rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with h | h; · rw [h]; exact haP_in_W0
          rcases h with h | h; · rw [h]; exact hi₁_W
          rw [h]; exact hi₂_W
        have haP_T : aP ∈ T := by dsimp [T]; exact Finset.mem_insert_self _ _
        have hT_cover : ∀ r ∈ R, (G.neighborFinset r ∩ T).Nonempty := fun r hr => by
          by_cases hr_aP : r ∈ G.neighborFinset aP
          · exact ⟨aP, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset r aP).mpr ((G.mem_neighborFinset aP r).mp hr_aP).symm, haP_T⟩⟩
          · have hrX : r ∈ R \ G.neighborFinset aP := Finset.mem_sdiff.mpr ⟨hr, hr_aP⟩
            have hr_cov : r ∈ G.neighborFinset i₁ ∪ G.neighborFinset i₂ := hcoverX hrX
            rcases Finset.mem_union.mp hr_cov with h1 | h2
            · exact ⟨i₁, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset r i₁).mpr ((G.mem_neighborFinset i₁ r).mp h1).symm,
                by dsimp [T]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩⟩
            · exact ⟨i₂, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset r i₂).mpr ((G.mem_neighborFinset i₂ r).mp h2).symm,
                by dsimp [T]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩⟩
        let C := ({u, w, v, y} : Finset V)
        have hC_conn : (G.induce (C : Set V)).Connected := by
          dsimp [C]
          have c1 : (G.induce (({y} : Finset V) : Set V)).Connected :=
            connected_insert_star G y ∅ fun _ h => absurd h (Finset.notMem_empty _)
          have c2 := connected_insert_of_adj G {y} c1 v y (Finset.mem_singleton_self y) hvy.symm
          have c3 := connected_insert_of_adj G (insert v {y}) c2 w v (Finset.mem_insert_self _ _) hwv.symm
          exact connected_insert_of_adj G (insert w (insert v {y})) c3 u w (Finset.mem_insert_self _ _) huw.symm
        have hu_C : u ∈ C := by dsimp [C]; exact Finset.mem_insert_self _ _
        have hv_C : v ∈ C := by dsimp [C]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        have hy_C : y ∈ C := by dsimp [C]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))
        have haP_attach : ∃ d ∈ C, G.Adj d aP := ⟨u, hu_C, hA_other_nu aP haP_A haP_ne_aS⟩
        have hC_aP_conn : (G.induce ((C ∪ ({aP} : Finset V) : Finset V) : Set V)).Connected :=
          connected_union_attach G C ({aP} : Finset V) hC_conn (fun t ht => by
            rw [Finset.mem_singleton.mp ht]; exact haP_attach)
        have hT'_attach : ∀ t ∈ T.erase aP, ∃ d ∈ C ∪ ({aP} : Finset V), G.Adj d t := fun t ht => by
          have ht_ne : t ≠ aP := (Finset.mem_erase.mp ht).1
          have htT : t ∈ T := (Finset.mem_erase.mp ht).2
          have htW : t ∈ W₀ := hT_sub htT
          rw [hW0_eqAB] at htW
          rcases Finset.mem_union.mp htW with htA | htB
          · by_cases ht_aS : t = aS
            · subst ht_aS
              exact ⟨aP, Finset.mem_union_right _ (Finset.mem_singleton_self _), haP_adj.symm⟩
            · exact ⟨u, Finset.mem_union_left _ hu_C, hA_other_nu t htA ht_aS⟩
          · exact ⟨y, Finset.mem_union_left _ hy_C, hB_adj_y t htB⟩
        have hconn' : (G.induce ((C ∪ ({aP} : Finset V) ∪ (T.erase aP) : Finset V) : Set V)).Connected :=
          connected_union_attach G (C ∪ ({aP} : Finset V)) (T.erase aP) hC_aP_conn hT'_attach
        have hT_union : ({aP} : Finset V) ∪ (T.erase aP) = T := by
          ext x
          simp only [Finset.mem_union, Finset.mem_singleton]
          constructor
          · rintro (hx | hx)
            · rw [hx]; exact haP_T
            · exact (Finset.mem_erase.mp hx).2
          · intro hxT
            by_cases hx : x = aP
            · exact Or.inl hx
            · exact Or.inr (Finset.mem_erase.mpr ⟨hx, hxT⟩)
        have hD_eq : C ∪ ({aP} : Finset V) ∪ (T.erase aP) = C ∪ T := by
          rw [Finset.union_assoc, hT_union]
        let D := C ∪ T
        have hD_conn : (G.induce (D : Set V)).Connected := by dsimp [D]; exact hD_eq ▸ hconn'
        have hD_ne : D.Nonempty := ⟨u, by dsimp [D]; exact Finset.mem_union_left _ hu_C⟩
        have hD_card : D.card ≤ 7 := by
          dsimp [D]
          have h := Finset.card_union_le C T
          have hcore : C.card ≤ 4 := by
            dsimp [C]
            exact card_insert_le_add u _ (card_insert_le_add w _ (card_insert_le_add v {y} (by simp)))
          have hT_le3 : T.card ≤ 3 := by
            dsimp [T]
            exact card_insert_le_add aP _ (card_insert_le_add i₁ {i₂} (by simp))
          omega
        refine ls_ge_8_of_cds_sup15 G hConn hn15 D ∅ hD_ne hD_conn ?_ ?_
        · intro z hzD hno
          exfalso
          rcases hV_split z with hzR | hzW | hzD0
          · obtain ⟨t, ht⟩ := hT_cover z hzR
            rw [Finset.mem_inter] at ht
            exact hno t (by dsimp [D]; exact Finset.mem_union_right _ ht.2) ((G.mem_neighborFinset z t).mp ht.1).symm
          · rw [hW0_eqAB] at hzW
            rcases Finset.mem_union.mp hzW with hzA | hzB
            · by_cases hz_aS : z = aS
              · subst hz_aS
                exact hno aP (by dsimp [D]; exact Finset.mem_union_right _ haP_T) haP_adj.symm
              · exact hno u (by dsimp [D]; exact Finset.mem_union_left _ hu_C) (hA_other_nu z hzA hz_aS)
            · exact hno y (by dsimp [D]; exact Finset.mem_union_left _ hy_C) (hB_adj_y z hzB)
          · rcases Finset.mem_insert.mp hzD0 with hz_x0 | hzD0
            · subst z; exact hno u (by dsimp [D]; exact Finset.mem_union_left _ hu_C) hxu.symm
            rcases Finset.mem_insert.mp hzD0 with hz_u | hzD0
            · subst z; exact hzD (by dsimp [D]; exact Finset.mem_union_left _ hu_C)
            rcases Finset.mem_insert.mp hzD0 with hz_w | hzD0
            · subst z; exact hzD (by dsimp [D]; exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
            rcases Finset.mem_insert.mp hzD0 with hz_v | hzD0
            · subst z; exact hzD (by dsimp [D]; exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
            · have hz_y : z = y := Finset.mem_singleton.mp hzD0
              subst z; exact hzD (by dsimp [D]; exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
        · rw [Finset.card_empty]; omega


/-- `4`-regular `n = 15` with a pair at distance at least `4`: `8 ≤ Ls G`.
This mirrors `TheoremA_S4_N16_Final.fourReg_16_case3` (which has `R = 5, W₀ = 6`,
budget `8`) with `R = 4` and budget `|D| + |R'| ≤ 7`.  The only residual is the final
`hR_le2 ∧ hW_le2` subcase, now proven unconditionally. -/
private lemma fourReg_15_dist_ge4 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (h4reg : ∀ v : V, G.degree v = 4) (hn15 : Fintype.card V = 15)
    (x₀ y : V) (hp4 : ∃ p : G.Walk x₀ y, p.length = 4)
    (hmin4 : ∀ q : G.Walk x₀ y, 4 ≤ q.length) :
    (8 : ℝ) ≤ Ls G := by
  obtain ⟨p, hp_len⟩ := hp4
  rcases p with _ | ⟨hxu, rest1⟩
  · simp at hp_len
  rcases rest1 with _ | ⟨huw, rest2⟩
  · simp at hp_len
  rcases rest2 with _ | ⟨hwv, rest3⟩
  · simp at hp_len
  rcases rest3 with _ | ⟨hvy, rest4⟩
  · simp at hp_len
  cases rest4 with
  | cons _ _ => simp at hp_len
  | nil =>
  rename_i u w v
  have hNxNy_disj : Disjoint (insert x₀ (G.neighborFinset x₀)) (insert y (G.neighborFinset y)) := by
    rw [Finset.disjoint_left]
    intro z hzx hzy
    have h1 : ∃ p1 : G.Walk x₀ z, p1.length ≤ 1 := by
      rcases Finset.mem_insert.mp hzx with rfl | hzN
      · exact ⟨SimpleGraph.Walk.nil, by simp⟩
      · exact ⟨SimpleGraph.Walk.cons ((G.mem_neighborFinset x₀ z).mp hzN) .nil, by simp⟩
    have h2 : ∃ p2 : G.Walk z y, p2.length ≤ 1 := by
      rcases Finset.mem_insert.mp hzy with rfl | hzN
      · exact ⟨SimpleGraph.Walk.nil, by simp⟩
      · exact ⟨SimpleGraph.Walk.cons ((G.mem_neighborFinset y z).mp hzN).symm .nil, by simp⟩
    obtain ⟨p1, hp1⟩ := h1
    obtain ⟨p2, hp2⟩ := h2
    have hq := hmin4 (p1.append p2)
    rw [SimpleGraph.Walk.length_append] at hq
    omega
  have hw_not_Nx : w ∉ insert x₀ (G.neighborFinset x₀) := by
    intro hmem
    have h1 : ∃ p1 : G.Walk x₀ w, p1.length ≤ 1 := by
      rcases Finset.mem_insert.mp hmem with rfl | hwN
      · exact ⟨SimpleGraph.Walk.nil, by simp⟩
      · exact ⟨SimpleGraph.Walk.cons ((G.mem_neighborFinset x₀ w).mp hwN) .nil, by simp⟩
    obtain ⟨p1, hp1⟩ := h1
    have hq := hmin4 (p1.append (SimpleGraph.Walk.cons hwv (SimpleGraph.Walk.cons hvy .nil)))
    rw [SimpleGraph.Walk.length_append] at hq
    simp at hq; omega
  have hw_not_Ny : w ∉ insert y (G.neighborFinset y) := by
    intro hmem
    have h2 : ∃ p2 : G.Walk w y, p2.length ≤ 1 := by
      rcases Finset.mem_insert.mp hmem with rfl | hwN
      · exact ⟨SimpleGraph.Walk.nil, by simp⟩
      · exact ⟨SimpleGraph.Walk.cons ((G.mem_neighborFinset y w).mp hwN).symm .nil, by simp⟩
    obtain ⟨p2, hp2⟩ := h2
    have hq := hmin4 ((SimpleGraph.Walk.cons hxu (SimpleGraph.Walk.cons huw .nil)).append p2)
    rw [SimpleGraph.Walk.length_append] at hq
    simp at hq; omega
  let D₀ : Finset V := {x₀, u, w, v, y}
  have hD₀_ne : D₀.Nonempty := ⟨x₀, Finset.mem_insert_self _ _⟩
  have hD₀_conn : (G.induce (D₀ : Set V)).Connected := by
    have c1 : (G.induce (({y} : Finset V) : Set V)).Connected :=
      connected_insert_star G y ∅ fun _ h => absurd h (Finset.notMem_empty _)
    have c2 := connected_insert_of_adj G {y} c1 v y (Finset.mem_singleton_self y) hvy.symm
    have c3 := connected_insert_of_adj G (insert v {y}) c2 w v (Finset.mem_insert_self _ _) hwv.symm
    have c4 := connected_insert_of_adj G (insert w (insert v {y})) c3 u w (Finset.mem_insert_self _ _) huw.symm
    exact connected_insert_of_adj G (insert u (insert w (insert v {y}))) c4 x₀ u (Finset.mem_insert_self _ _) hxu.symm
  have hD₀_card : D₀.card ≤ 5 :=
    card_insert_le_add x₀ _ (card_insert_le_add u _ (card_insert_le_add w _ (card_insert_le_add v {y} (by simp))))
  let S := insert w (insert x₀ (G.neighborFinset x₀) ∪ insert y (G.neighborFinset y))
  have hx0_not : x₀ ∉ G.neighborFinset x₀ := fun h => G.loopless.irrefl x₀ ((G.mem_neighborFinset x₀ x₀).mp h)
  have hy_not : y ∉ G.neighborFinset y := fun h => G.loopless.irrefl y ((G.mem_neighborFinset y y).mp h)
  have hw_not : w ∉ insert x₀ (G.neighborFinset x₀) ∪ insert y (G.neighborFinset y) :=
    fun h => (Finset.mem_union.mp h).elim hw_not_Nx hw_not_Ny
  have hS_card : S.card = 11 := by
    dsimp [S]
    rw [Finset.card_insert_of_notMem hw_not, Finset.card_union_of_disjoint hNxNy_disj,
      Finset.card_insert_of_notMem hx0_not, G.card_neighborFinset_eq_degree, h4reg x₀,
      Finset.card_insert_of_notMem hy_not, G.card_neighborFinset_eq_degree, h4reg y]
  let R := Finset.univ \ S
  have hR_card : R.card = 4 := by
    dsimp [R]; rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hn15, hS_card]
  let W₀ := (G.neighborFinset x₀).erase u ∪ (G.neighborFinset y).erase v
  have hu_Nx0 : u ∈ G.neighborFinset x₀ := (G.mem_neighborFinset x₀ u).mpr hxu
  have hv_Ny : v ∈ G.neighborFinset y := (G.mem_neighborFinset y v).mpr hvy.symm
  have hW₀_disj : Disjoint ((G.neighborFinset x₀).erase u) ((G.neighborFinset y).erase v) :=
    Finset.disjoint_left.mpr fun z h1 h2 =>
      Finset.disjoint_left.mp hNxNy_disj
        (Finset.mem_insert_of_mem (Finset.mem_erase.mp h1).2)
        (Finset.mem_insert_of_mem (Finset.mem_erase.mp h2).2)
  have hW₀_card : W₀.card = 6 := by
    dsimp [W₀]
    rw [Finset.card_union_of_disjoint hW₀_disj,
      Finset.card_erase_of_mem hu_Nx0, G.card_neighborFinset_eq_degree, h4reg x₀,
      Finset.card_erase_of_mem hv_Ny, G.card_neighborFinset_eq_degree, h4reg y]
  have hW₀_adj_D₀ : ∀ w' ∈ W₀, ∃ d ∈ D₀, G.Adj d w' := fun w' hw' => by
    rcases Finset.mem_union.mp hw' with h1 | h2
    · exact ⟨x₀, Finset.mem_insert_self _ _, (G.mem_neighborFinset x₀ w').mp (Finset.mem_erase.mp h1).2⟩
    · exact ⟨y, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))),
        (G.mem_neighborFinset y w').mp (Finset.mem_erase.mp h2).2⟩
  have hW₀_sub_S : W₀ ⊆ S := fun w' hw' => by
    rcases Finset.mem_union.mp hw' with h1 | h2
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_erase.mp h1).2))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_erase.mp h2).2))
  have hRW₀_disj : Disjoint R W₀ := Finset.disjoint_left.mpr fun z hzR hzW =>
    (Finset.mem_sdiff.mp hzR).2 (hW₀_sub_S hzW)
  have hR_no_x0y : ∀ r ∈ R, ¬ G.Adj x₀ r ∧ ¬ G.Adj y r := fun r hr =>
    ⟨fun h => (Finset.mem_sdiff.mp hr).2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_insert_of_mem ((G.mem_neighborFinset x₀ r).mpr h)))),
     fun h => (Finset.mem_sdiff.mp hr).2 (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_insert_of_mem ((G.mem_neighborFinset y r).mpr h))))⟩
  have hV_split : ∀ z : V, z ∈ R ∨ z ∈ W₀ ∨ z ∈ D₀ := fun z => by
    by_cases hzS : z ∈ S
    · rcases Finset.mem_insert.mp hzS with rfl | hzU
      · exact Or.inr (Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
      rcases Finset.mem_union.mp hzU with h1 | h2
      · rcases Finset.mem_insert.mp h1 with rfl | hzN
        · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · by_cases hzu : z = u
          · subst hzu; exact Or.inr (Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
          · exact Or.inr (Or.inl (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hzu, hzN⟩)))
      · rcases Finset.mem_insert.mp h2 with rfl | hzN
        · exact Or.inr (Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))))
        · by_cases hzv : z = v
          · subst hzv; exact Or.inr (Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))
          · exact Or.inr (Or.inl (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hzv, hzN⟩)))
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzS⟩)
  let R' := R \ (G.neighborFinset u ∪ G.neighborFinset w ∪ G.neighborFinset v)
  have hR'_sub : R' ⊆ R := Finset.sdiff_subset
  have hR'_undom : ∀ z : V, z ∉ D₀ → (∀ d ∈ D₀, ¬ G.Adj d z) → z ∈ R' := fun z hzD hno => by
    have hzR : z ∈ R := by
      by_contra hznot
      rcases hV_split z with hzR | hzW | hzD0
      · exact hznot hzR
      · obtain ⟨d, hd, hadj⟩ := hW₀_adj_D₀ z hzW
        exact hno d hd hadj
      · exact hzD hzD0
    refine Finset.mem_sdiff.mpr ⟨hzR, fun h => ?_⟩
    rcases Finset.mem_union.mp h with huw' | hv
    · rcases Finset.mem_union.mp huw' with hu | hw'
      · exact hno u (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) ((G.mem_neighborFinset u z).mp hu)
      · exact hno w (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) ((G.mem_neighborFinset w z).mp hw')
    · exact hno v (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))) ((G.mem_neighborFinset v z).mp hv)
  have hR'_nbr : ∀ r ∈ R', G.neighborFinset r ⊆ R ∪ W₀ := fun r hr z hz => by
    have hrR := hR'_sub hr
    have hadj : G.Adj r z := (G.mem_neighborFinset r z).mp hz
    rcases hV_split z with hzR | hzW | hzD
    · exact Finset.mem_union_left _ hzR
    · exact Finset.mem_union_right _ hzW
    · exfalso
      rcases Finset.mem_insert.mp hzD with hzx | hzD
      · rw [hzx] at hadj; exact (hR_no_x0y r hrR).1 hadj.symm
      rcases Finset.mem_insert.mp hzD with hzu | hzD
      · rw [hzu] at hadj; exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_union_left _ (Finset.mem_union_left _ ((G.mem_neighborFinset u r).mpr hadj.symm)))
      rcases Finset.mem_insert.mp hzD with hzw | hzD
      · rw [hzw] at hadj; exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_union_left _ (Finset.mem_union_right _ ((G.mem_neighborFinset w r).mpr hadj.symm)))
      rcases Finset.mem_insert.mp hzD with hzv | hzD
      · rw [hzv] at hadj; exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_union_right _ ((G.mem_neighborFinset v r).mpr hadj.symm))
      rw [Finset.mem_singleton.mp hzD] at hadj
      exact (hR_no_x0y r hrR).2 hadj.symm
  by_cases hR'2 : R'.card ≤ 2
  · exact ls_ge_8_of_cds_sup15 G hConn hn15 D₀ R' hD₀_ne hD₀_conn hR'_undom (by omega)
  by_cases hR'3 : R'.card = 3
  · have hdiff_card : (R \ R').card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hR'_sub, hR_card, hR'3]
    obtain ⟨r₀, hr₀_eq⟩ := Finset.card_eq_one.mp hdiff_card
    have hr₀_mem : r₀ ∈ R \ R' := hr₀_eq ▸ Finset.mem_singleton_self r₀
    have hr₀R : r₀ ∈ R := (Finset.mem_sdiff.mp hr₀_mem).1
    have hr₀_adj_D₀ : ∃ d ∈ D₀, G.Adj d r₀ := by
      have h1 := (Finset.mem_sdiff.mp hr₀_mem).2
      dsimp [R'] at h1
      rw [Finset.mem_sdiff, not_and, not_not] at h1
      rcases Finset.mem_union.mp (h1 hr₀R) with huw' | hv
      · rcases Finset.mem_union.mp huw' with hu | hw'
        · exact ⟨u, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), (G.mem_neighborFinset u r₀).mp hu⟩
        · exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), (G.mem_neighborFinset w r₀).mp hw'⟩
      · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))), (G.mem_neighborFinset v r₀).mp hv⟩
    have hR_eq : R = insert r₀ R' := by
      have h1 := (Finset.sdiff_union_of_subset hR'_sub).symm
      rwa [hr₀_eq, Finset.singleton_union] at h1
    let W₁ := insert r₀ W₀
    have hW₁_adj_D₀ : ∀ t ∈ W₁, ∃ d ∈ D₀, G.Adj d t := fun t ht => by
      rcases Finset.mem_insert.mp ht with rfl | htW
      · exact hr₀_adj_D₀
      · exact hW₀_adj_D₀ t htW
    have hW₁_card : W₁.card = 7 := by
      have hr₀_notW : r₀ ∉ W₀ := Finset.disjoint_left.mp hRW₀_disj hr₀R
      dsimp [W₁]; rw [Finset.card_insert_of_notMem hr₀_notW, hW₀_card]
    by_cases ht_hit2 : ∃ t ∈ W₁, 2 ≤ (G.neighborFinset t ∩ R').card
    · obtain ⟨t, htW₁, ht2⟩ := ht_hit2
      obtain ⟨d, hd, hdt⟩ := hW₁_adj_D₀ t htW₁
      let D := insert t D₀
      have hD_conn := connected_insert_of_adj G D₀ hD₀_conn t d hd hdt
      have hD_card : D.card ≤ 6 := card_insert_le_add t D₀ hD₀_card
      let R'' := R' \ G.neighborFinset t
      have hR''_card : R''.card ≤ 1 := by
        have h1 := Finset.card_sdiff_add_card_inter R' (G.neighborFinset t)
        rw [Finset.inter_comm] at h1
        dsimp only [R'']; omega
      refine ls_ge_8_of_cds_sup15 G hConn hn15 D R'' ⟨t, Finset.mem_insert_self _ _⟩ hD_conn ?_ (by omega)
      intro z hzD hno
      have hzR' := hR'_undom z (fun h => hzD (Finset.mem_insert_of_mem h))
        (fun d' hd' => hno d' (Finset.mem_insert_of_mem hd'))
      exact Finset.mem_sdiff.mpr ⟨hzR', fun hzN =>
        hno t (Finset.mem_insert_self _ _) ((G.mem_neighborFinset t z).mp hzN)⟩
    by_cases hex_r1 : ∃ r₁ ∈ R', (∃ t ∈ W₁, G.Adj t r₁) ∧ 2 ≤ (G.neighborFinset r₁ ∩ R').card
    · obtain ⟨r₁, hr₁R', ⟨t, htW₁, htr₁⟩, hr₁2⟩ := hex_r1
      obtain ⟨d, hd, hdt⟩ := hW₁_adj_D₀ t htW₁
      let D₁ := insert t D₀
      have hD₁_conn := connected_insert_of_adj G D₀ hD₀_conn t d hd hdt
      let D := insert r₁ D₁
      have hD_conn := connected_insert_of_adj G D₁ hD₁_conn r₁ t (Finset.mem_insert_self _ _) htr₁
      have hD_card : D.card ≤ 7 := card_insert_le_add r₁ D₁ (card_insert_le_add t D₀ hD₀_card)
      let R'' := R' \ insert r₁ (G.neighborFinset r₁ ∩ R')
      have hR''_card : R''.card ≤ 0 := by
        have hr₁_not : r₁ ∉ G.neighborFinset r₁ ∩ R' := fun h =>
          G.loopless.irrefl r₁ ((G.mem_neighborFinset r₁ r₁).mp (Finset.mem_inter.mp h).1)
        have hsub : insert r₁ (G.neighborFinset r₁ ∩ R') ⊆ R' := Finset.insert_subset hr₁R' Finset.inter_subset_right
        have h1 := Finset.card_sdiff_add_card_inter R' (insert r₁ (G.neighborFinset r₁ ∩ R'))
        rw [Finset.inter_eq_right.mpr hsub, Finset.card_insert_of_notMem hr₁_not, hR'3] at h1
        dsimp only [R'']; omega
      refine ls_ge_8_of_cds_sup15 G hConn hn15 D R'' ⟨r₁, Finset.mem_insert_self _ _⟩ hD_conn ?_ (by omega)
      intro z hzD hno
      have hzR' := hR'_undom z (fun h => hzD (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))
        (fun d' hd' => hno d' (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hd')))
      refine Finset.mem_sdiff.mpr ⟨hzR', fun hmem => ?_⟩
      rcases Finset.mem_insert.mp hmem with rfl | hN
      · exact hzD (Finset.mem_insert_self _ _)
      · exact hno r₁ (Finset.mem_insert_self _ _) ((G.mem_neighborFinset r₁ z).mp (Finset.mem_inter.mp hN).1)
    push Not at ht_hit2 hex_r1
    exfalso
    have hW₁_le1 : ∀ t ∈ W₁, (G.neighborFinset t ∩ R').card ≤ 1 := fun t ht => by have := ht_hit2 t ht; omega
    have hdisj_R'W₁ : Disjoint R' W₁ := by
      rw [Finset.disjoint_insert_right]
      exact ⟨(Finset.mem_sdiff.mp hr₀_mem).2, Finset.disjoint_of_subset_left hR'_sub hRW₀_disj⟩
    have hR'_nbr_W₁ : ∀ r ∈ R', G.neighborFinset r ⊆ R' ∪ W₁ := fun r hr z hz => by
      rcases Finset.mem_union.mp (hR'_nbr r hr hz) with hzR | hzW
      · rw [hR_eq, Finset.mem_insert] at hzR
        rcases hzR with rfl | hzR'
        · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
        · exact Finset.mem_union_left _ hzR'
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hzW)
    have hR'_W₁_ge3 : ∀ r ∈ R', 3 ≤ (G.neighborFinset r ∩ W₁).card := fun r hr => by
      have hsp := deg4_split_two G (h4reg r) hdisj_R'W₁ (hR'_nbr_W₁ r hr)
      have hpos_W₁ : 2 ≤ (G.neighborFinset r ∩ W₁).card := by
        have hr_not : r ∉ G.neighborFinset r ∩ R' := fun h =>
          G.loopless.irrefl r ((G.mem_neighborFinset r r).mp (Finset.mem_inter.mp h).1)
        have hle2 : (G.neighborFinset r ∩ R').card ≤ 2 := by
          have hsub : G.neighborFinset r ∩ R' ⊆ R'.erase r := fun z hz =>
            Finset.mem_erase.mpr ⟨fun heq => hr_not (heq ▸ hz), (Finset.mem_inter.mp hz).2⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hr, hR'3] at hle
          exact hle
        omega
      obtain ⟨t, ht⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset r ∩ W₁).card)
      rw [Finset.mem_inter] at ht
      have hlt2 := hex_r1 r hr ⟨t, ht.2, ((G.mem_neighborFinset r t).mp ht.1).symm⟩
      omega
    have hsum_lo : 9 ≤ ∑ r ∈ R', (G.neighborFinset r ∩ W₁).card := by
      have h1 : ∑ _r ∈ R', 3 ≤ ∑ r ∈ R', (G.neighborFinset r ∩ W₁).card := Finset.sum_le_sum hR'_W₁_ge3
      simp [hR'3] at h1; exact h1
    have hsum_hi : ∑ t ∈ W₁, (G.neighborFinset t ∩ R').card ≤ 7 := by
      calc ∑ t ∈ W₁, (G.neighborFinset t ∩ R').card ≤ ∑ _t ∈ W₁, 1 := Finset.sum_le_sum hW₁_le1
        _ = 7 := by simp [hW₁_card]
    rw [sum_inter_card_eq G R' W₁] at hsum_lo
    omega
  · have hR'_card_le : R'.card ≤ 4 := (Finset.card_le_card hR'_sub).trans hR_card.le
    have hR'4 : R'.card = 4 := by omega
    have hR'_eq_R : R' = R := Finset.eq_of_subset_of_card_le hR'_sub (by rw [hR_card, hR'4])
    have hR_nbr : ∀ r ∈ R, G.neighborFinset r ⊆ R ∪ W₀ := fun r hr => hR'_nbr r (hR'_eq_R ▸ hr)
    by_cases hw_hit3 : ∃ w₁ ∈ W₀, 3 ≤ (G.neighborFinset w₁ ∩ R).card
    · obtain ⟨w₁, hw₁W, hw₁3⟩ := hw_hit3
      obtain ⟨d, hd, hdw₁⟩ := hW₀_adj_D₀ w₁ hw₁W
      let D := insert w₁ D₀
      have hD_conn := connected_insert_of_adj G D₀ hD₀_conn w₁ d hd hdw₁
      have hD_card : D.card ≤ 6 := card_insert_le_add w₁ D₀ hD₀_card
      let R'' := R \ G.neighborFinset w₁
      have hR''_card : R''.card ≤ 1 := by
        have h1 := Finset.card_sdiff_add_card_inter R (G.neighborFinset w₁)
        rw [Finset.inter_comm] at h1
        dsimp only [R'']; omega
      refine ls_ge_8_of_cds_sup15 G hConn hn15 D R'' ⟨w₁, Finset.mem_insert_self _ _⟩ hD_conn ?_ (by omega)
      intro z hzD hno
      have hzR : z ∈ R := hR'_eq_R ▸ hR'_undom z (fun h => hzD (Finset.mem_insert_of_mem h))
        (fun d' hd' => hno d' (Finset.mem_insert_of_mem hd'))
      exact Finset.mem_sdiff.mpr ⟨hzR, fun hzN =>
        hno w₁ (Finset.mem_insert_self _ _) ((G.mem_neighborFinset w₁ z).mp hzN)⟩
    by_cases hex_deg3 : ∃ r₀ ∈ R, (G.neighborFinset r₀ ∩ R).card = 3
    · obtain ⟨r₀, hr₀R, hr₀3⟩ := hex_deg3
      have hsp := deg4_split_two G (h4reg r₀) hRW₀_disj (hR_nbr r₀ hr₀R)
      have hw_pos : 1 ≤ (G.neighborFinset r₀ ∩ W₀).card := by omega
      obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp hw_pos
      rw [Finset.mem_inter] at hw₁
      obtain ⟨d, hd, hdw₁⟩ := hW₀_adj_D₀ w₁ hw₁.2
      let D₁ := insert w₁ D₀
      have hD₁_conn := connected_insert_of_adj G D₀ hD₀_conn w₁ d hd hdw₁
      let D := insert r₀ D₁
      have hD_conn := connected_insert_of_adj G D₁ hD₁_conn r₀ w₁ (Finset.mem_insert_self _ _)
        ((G.mem_neighborFinset r₀ w₁).mp hw₁.1).symm
      have hD_card : D.card ≤ 7 := card_insert_le_add r₀ D₁ (card_insert_le_add w₁ D₀ hD₀_card)
      let R'' := R \ insert r₀ (G.neighborFinset r₀ ∩ R)
      have hR''_card : R''.card = 0 := by
        have hr₀_not : r₀ ∉ G.neighborFinset r₀ ∩ R := fun h =>
          G.loopless.irrefl r₀ ((G.mem_neighborFinset r₀ r₀).mp (Finset.mem_inter.mp h).1)
        have hsub : insert r₀ (G.neighborFinset r₀ ∩ R) ⊆ R := Finset.insert_subset hr₀R Finset.inter_subset_right
        dsimp [R'']
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_insert_of_notMem hr₀_not, hR_card, hr₀3]
      refine ls_ge_8_of_cds_sup15 G hConn hn15 D R'' ⟨r₀, Finset.mem_insert_self _ _⟩ hD_conn ?_ (by omega)
      intro z hzD hno
      have hzR : z ∈ R := hR'_eq_R ▸ hR'_undom z (fun h => hzD (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))
        (fun d' hd' => hno d' (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hd')))
      refine Finset.mem_sdiff.mpr ⟨hzR, fun hzC => ?_⟩
      rcases Finset.mem_insert.mp hzC with rfl | hzN
      · exact hzD (Finset.mem_insert_self _ _)
      · exact hno r₀ (Finset.mem_insert_self _ _) ((G.mem_neighborFinset r₀ z).mp (Finset.mem_inter.mp hzN).1)
    push Not at hw_hit3 hex_deg3
    have hR_le2 : ∀ r ∈ R, (G.neighborFinset r ∩ R).card ≤ 2 := fun r hr => by
      have hle3 : (G.neighborFinset r ∩ R).card ≤ 3 := by
        have hr_not : r ∉ G.neighborFinset r ∩ R := fun h =>
          G.loopless.irrefl r ((G.mem_neighborFinset r r).mp (Finset.mem_inter.mp h).1)
        have hsub : G.neighborFinset r ∩ R ⊆ R.erase r := fun z hz =>
          Finset.mem_erase.mpr ⟨fun heq => hr_not (heq ▸ hz), (Finset.mem_inter.mp hz).2⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hr, hR_card] at hle
        exact hle
      have hne3 := hex_deg3 r hr
      omega
    have hW_le2 : ∀ w ∈ W₀, (G.neighborFinset w ∩ R).card ≤ 2 := fun w hw => by have := hw_hit3 w hw; omega
    exact fourReg15FinalSubcase_proved G hConn hn15 h4reg x₀ u w v y hxu huw hwv hvy hmin4 R W₀ rfl rfl hR_card hW₀_card hR_nbr hR_le2 hW_le2

/-! ## 5b. `n = 15`, distance-`3` degree-`5` case (`|R| = 4`, `|W₀| = 7`) -/

/-- `n = 15`, degrees in `{4,5}`, a pair `x₀, y₀` at distance exactly `3` with
`G.degree x₀ + G.degree y₀ = 9` (so `|R| = 4` and `|W₀| = 7`): `8 ≤ Ls G`. -/
private lemma s4_n15_dist3_deg5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hn15 : Fintype.card V = 15)
    (hmin : ∀ v : V, 4 ≤ G.degree v) (hle5 : ∀ v : V, G.degree v ≤ 5)
    (x₀ y₀ : V) (hp3 : ∃ p : G.Walk x₀ y₀, p.length = 3)
    (hmin3 : ∀ q : G.Walk x₀ y₀, 3 ≤ q.length)
    (hdegx : G.degree x₀ = 5) :
    (8 : ℝ) ≤ Ls G := by
  obtain ⟨p, hp_len⟩ := hp3
  rcases p with _ | ⟨hxu, rest1⟩
  · simp at hp_len
  rcases rest1 with _ | ⟨huv, rest2⟩
  · simp at hp_len
  rcases rest2 with _ | ⟨hvy, rest3⟩
  · simp at hp_len
  cases rest3 with
  | cons _ _ => simp at hp_len
  | nil =>
  rename_i u v
  have hNxNy_disj : Disjoint (insert x₀ (G.neighborFinset x₀)) (insert y₀ (G.neighborFinset y₀)) := by
    rw [Finset.disjoint_left]
    intro z hzx hzy
    have h1 : ∃ p1 : G.Walk x₀ z, p1.length ≤ 1 := by
      rcases Finset.mem_insert.mp hzx with rfl | hzN
      · exact ⟨SimpleGraph.Walk.nil, by simp⟩
      · exact ⟨SimpleGraph.Walk.cons ((G.mem_neighborFinset x₀ z).mp hzN) .nil, by simp⟩
    have h2 : ∃ p2 : G.Walk z y₀, p2.length ≤ 1 := by
      rcases Finset.mem_insert.mp hzy with rfl | hzN
      · exact ⟨SimpleGraph.Walk.nil, by simp⟩
      · exact ⟨SimpleGraph.Walk.cons ((G.mem_neighborFinset y₀ z).mp hzN).symm .nil, by simp⟩
    obtain ⟨p1, hp1⟩ := h1
    obtain ⟨p2, hp2⟩ := h2
    have hq := hmin3 (p1.append p2)
    rw [SimpleGraph.Walk.length_append] at hq
    omega
  let D₀ : Finset V := {x₀, u, v, y₀}
  have hD₀_ne : D₀.Nonempty := ⟨x₀, Finset.mem_insert_self _ _⟩
  have hD₀_conn : (G.induce (D₀ : Set V)).Connected := by
    have c1 : (G.induce (({y₀} : Finset V) : Set V)).Connected :=
      connected_insert_star G y₀ ∅ fun _ h => absurd h (Finset.notMem_empty _)
    have c2 : (G.induce ((insert v ({y₀} : Finset V) : Finset V) : Set V)).Connected :=
      connected_insert_of_adj G {y₀} c1 v y₀ (Finset.mem_singleton_self y₀) hvy.symm
    have c3 : (G.induce ((insert u (insert v {y₀}) : Finset V) : Set V)).Connected :=
      connected_insert_of_adj G (insert v {y₀}) c2 u v (Finset.mem_insert_self v {y₀}) huv.symm
    exact connected_insert_of_adj G (insert u (insert v {y₀})) c3 x₀ u
      (Finset.mem_insert_self u _) hxu.symm
  have hD₀_card : D₀.card ≤ 4 :=
    card_insert_le_add x₀ _ (card_insert_le_add u _ (card_insert_le_add v {y₀} (by simp)))
  let S := insert x₀ (G.neighborFinset x₀) ∪ insert y₀ (G.neighborFinset y₀)
  have hx0_not : x₀ ∉ G.neighborFinset x₀ := fun h =>
    G.loopless.irrefl x₀ ((G.mem_neighborFinset x₀ x₀).mp h)
  have hy0_not : y₀ ∉ G.neighborFinset y₀ := fun h =>
    G.loopless.irrefl y₀ ((G.mem_neighborFinset y₀ y₀).mp h)
  have hS_card : S.card = G.degree x₀ + G.degree y₀ + 2 := by
    dsimp [S]
    rw [Finset.card_union_of_disjoint hNxNy_disj,
      Finset.card_insert_of_notMem hx0_not, G.card_neighborFinset_eq_degree,
      Finset.card_insert_of_notMem hy0_not, G.card_neighborFinset_eq_degree]
    omega
  let R := Finset.univ \ S
  have hR_card_gen : R.card = 8 - G.degree y₀ := by
    dsimp [R]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hn15, hS_card, hdegx]
    omega
  let W₀ := (G.neighborFinset x₀).erase u ∪ (G.neighborFinset y₀).erase v
  have hW₀_disj : Disjoint ((G.neighborFinset x₀).erase u) ((G.neighborFinset y₀).erase v) :=
    Finset.disjoint_left.mpr fun z h1 h2 =>
      Finset.disjoint_left.mp hNxNy_disj
        (Finset.mem_insert_of_mem (Finset.mem_erase.mp h1).2)
        (Finset.mem_insert_of_mem (Finset.mem_erase.mp h2).2)
  have hu_Nx0 : u ∈ G.neighborFinset x₀ := (G.mem_neighborFinset x₀ u).mpr hxu
  have hv_Ny0 : v ∈ G.neighborFinset y₀ := (G.mem_neighborFinset y₀ v).mpr hvy.symm
  have hW₀_card_gen : W₀.card = 3 + G.degree y₀ := by
    dsimp [W₀]
    rw [Finset.card_union_of_disjoint hW₀_disj,
      Finset.card_erase_of_mem hu_Nx0, G.card_neighborFinset_eq_degree,
      Finset.card_erase_of_mem hv_Ny0, G.card_neighborFinset_eq_degree, hdegx]
    have := hmin y₀
    omega
  have hW₀_adj_D₀ : ∀ w ∈ W₀, ∃ d ∈ D₀, G.Adj d w := fun w hw => by
    rcases Finset.mem_union.mp hw with h1 | h2
    · exact ⟨x₀, Finset.mem_insert_self _ _, (G.mem_neighborFinset x₀ w).mp (Finset.mem_erase.mp h1).2⟩
    · exact ⟨y₀, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))),
        (G.mem_neighborFinset y₀ w).mp (Finset.mem_erase.mp h2).2⟩
  have hW₀_sub_S : W₀ ⊆ S := fun w hw => by
    rcases Finset.mem_union.mp hw with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_erase.mp h1).2)
    · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_erase.mp h2).2)
  have hRW₀_disj : Disjoint R W₀ := Finset.disjoint_left.mpr fun z hzR hzW =>
    (Finset.mem_sdiff.mp hzR).2 (hW₀_sub_S hzW)
  have hR_no_x0y0 : ∀ r ∈ R, ¬ G.Adj x₀ r ∧ ¬ G.Adj y₀ r := fun r hr =>
    ⟨fun h => (Finset.mem_sdiff.mp hr).2 (Finset.mem_union_left _ (Finset.mem_insert_of_mem ((G.mem_neighborFinset x₀ r).mpr h))),
     fun h => (Finset.mem_sdiff.mp hr).2 (Finset.mem_union_right _ (Finset.mem_insert_of_mem ((G.mem_neighborFinset y₀ r).mpr h)))⟩
  have hV_split : ∀ z : V, z ∈ R ∨ z ∈ W₀ ∨ z ∈ D₀ := fun z => by
    by_cases hzS : z ∈ S
    · rcases Finset.mem_union.mp hzS with h1 | h2
      · rcases Finset.mem_insert.mp h1 with rfl | hzN
        · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · by_cases hzu : z = u
          · subst hzu; exact Or.inr (Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
          · exact Or.inr (Or.inl (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hzu, hzN⟩)))
      · rcases Finset.mem_insert.mp h2 with rfl | hzN
        · exact Or.inr (Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
        · by_cases hzv : z = v
          · subst hzv; exact Or.inr (Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
          · exact Or.inr (Or.inl (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hzv, hzN⟩)))
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzS⟩)
  let R' := R \ (G.neighborFinset u ∪ G.neighborFinset v)
  have hR'_sub : R' ⊆ R := Finset.sdiff_subset
  have hR'_undom : ∀ z : V, z ∉ D₀ → (∀ d ∈ D₀, ¬ G.Adj d z) → z ∈ R' := fun z hzD hno => by
    have hzR : z ∈ R := by
      by_contra hznot
      rcases hV_split z with hzR | hzW | hzD0
      · exact hznot hzR
      · obtain ⟨d, hd, hadj⟩ := hW₀_adj_D₀ z hzW
        exact hno d hd hadj
      · exact hzD hzD0
    refine Finset.mem_sdiff.mpr ⟨hzR, fun h => ?_⟩
    rcases Finset.mem_union.mp h with hu | hv
    · exact hno u (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) ((G.mem_neighborFinset u z).mp hu)
    · exact hno v (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) ((G.mem_neighborFinset v z).mp hv)
  have hR'_nbr : ∀ r ∈ R', G.neighborFinset r ⊆ R ∪ W₀ := fun r hr z hz => by
    have hrR := hR'_sub hr
    have hadj : G.Adj r z := (G.mem_neighborFinset r z).mp hz
    rcases hV_split z with hzR | hzW | hzD
    · exact Finset.mem_union_left _ hzR
    · exact Finset.mem_union_right _ hzW
    · exfalso
      rcases Finset.mem_insert.mp hzD with hzx | hzD
      · rw [hzx] at hadj; exact (hR_no_x0y0 r hrR).1 hadj.symm
      rcases Finset.mem_insert.mp hzD with hzu | hzD
      · rw [hzu] at hadj; exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_union_left _ ((G.mem_neighborFinset u r).mpr hadj.symm))
      rcases Finset.mem_insert.mp hzD with hzv | hzD
      · rw [hzv] at hadj; exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_union_right _ ((G.mem_neighborFinset v r).mpr hadj.symm))
      rw [Finset.mem_singleton.mp hzD] at hadj
      exact (hR_no_x0y0 r hrR).2 hadj.symm
  by_cases hdy4 : G.degree y₀ = 4
  · have hR_card : R.card = 4 := by omega
    have hW₀_card : W₀.card = 7 := by omega
    by_cases hR'3 : R'.card ≤ 3
    · exact ls_ge_8_of_cds_sup15 G hConn hn15 D₀ R' hD₀_ne hD₀_conn hR'_undom (by omega)
    · have hR'_card_le : R'.card ≤ 4 := (Finset.card_le_card hR'_sub).trans hR_card.le
      have hR'4 : R'.card = 4 := by omega
      have hR'_eq_R : R' = R := Finset.eq_of_subset_of_card_le hR'_sub (by rw [hR_card, hR'4])
      have hR_nbr : ∀ r ∈ R, G.neighborFinset r ⊆ R ∪ W₀ := fun r hr => hR'_nbr r (hR'_eq_R ▸ hr)
      by_cases hw2 : ∃ w₁ ∈ W₀, 2 ≤ (G.neighborFinset w₁ ∩ R).card
      · obtain ⟨w₁, hw₁W, hw₁2⟩ := hw2
        obtain ⟨d, hd, hdw₁⟩ := hW₀_adj_D₀ w₁ hw₁W
        let D := insert w₁ D₀
        have hD_conn := connected_insert_of_adj G D₀ hD₀_conn w₁ d hd hdw₁
        have hD_card : D.card ≤ 5 := card_insert_le_add w₁ D₀ hD₀_card
        let R'' := R \ G.neighborFinset w₁
        have hR''_card : R''.card ≤ 2 := by
          have h1 := Finset.card_sdiff_add_card_inter R (G.neighborFinset w₁)
          rw [Finset.inter_comm] at h1
          dsimp only [R'']; omega
        refine ls_ge_8_of_cds_sup15 G hConn hn15 D R'' ⟨w₁, Finset.mem_insert_self _ _⟩ hD_conn ?_ (by omega)
        intro z hzD hno
        have hzR : z ∈ R := hR'_eq_R ▸ hR'_undom z (fun h => hzD (Finset.mem_insert_of_mem h))
          (fun d' hd' => hno d' (Finset.mem_insert_of_mem hd'))
        exact Finset.mem_sdiff.mpr ⟨hzR, fun hzN =>
          hno w₁ (Finset.mem_insert_self _ _) ((G.mem_neighborFinset w₁ z).mp hzN)⟩
      · push Not at hw2
        have hW_le1 : ∀ w ∈ W₀, (G.neighborFinset w ∩ R).card ≤ 1 := fun w hw => by have := hw2 w hw; omega
        have hexr3 : ∃ r₀ ∈ R, 3 ≤ (G.neighborFinset r₀ ∩ R).card := by
          by_contra hno
          push Not at hno
          have hr_le2 : ∀ r ∈ R, (G.neighborFinset r ∩ R).card ≤ 2 := fun r hr => by have := hno r hr; omega
          have hsum_lo : 8 ≤ ∑ r ∈ R, (G.neighborFinset r ∩ W₀).card := by
            have h1 : ∑ _r ∈ R, 2 ≤ ∑ r ∈ R, (G.neighborFinset r ∩ W₀).card :=
              Finset.sum_le_sum fun r hr => by
                have hsp := deg_split_two G hRW₀_disj (hR_nbr r hr)
                have := hmin r
                have := hr_le2 r hr
                omega
            simp [hR_card] at h1; exact h1
          have hsum_hi : ∑ w ∈ W₀, (G.neighborFinset w ∩ R).card ≤ 7 := by
            calc ∑ w ∈ W₀, (G.neighborFinset w ∩ R).card ≤ ∑ _w ∈ W₀, 1 := Finset.sum_le_sum hW_le1
              _ = 7 := by simp [hW₀_card]
          rw [sum_inter_card_eq G R W₀] at hsum_lo
          omega
        obtain ⟨r₀, hr₀R, hr₀_ge3⟩ := hexr3
        have hr₀_le3 : (G.neighborFinset r₀ ∩ R).card ≤ 3 := by
          have hr₀_not : r₀ ∉ G.neighborFinset r₀ ∩ R := fun h =>
            G.loopless.irrefl r₀ ((G.mem_neighborFinset r₀ r₀).mp (Finset.mem_inter.mp h).1)
          have hsub : G.neighborFinset r₀ ∩ R ⊆ R.erase r₀ := fun z hz =>
            Finset.mem_erase.mpr ⟨fun heq => hr₀_not (heq ▸ hz), (Finset.mem_inter.mp hz).2⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hr₀R, hR_card] at hle
          exact hle
        have hr₀3 : (G.neighborFinset r₀ ∩ R).card = 3 := by omega
        have hwpos : 1 ≤ (G.neighborFinset r₀ ∩ W₀).card := by
          have hsp := deg_split_two G hRW₀_disj (hR_nbr r₀ hr₀R)
          have := hmin r₀
          omega
        obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp hwpos
        rw [Finset.mem_inter] at hw₁
        obtain ⟨d, hd, hdw₁⟩ := hW₀_adj_D₀ w₁ hw₁.2
        let D₁ := insert w₁ D₀
        have hD₁_conn := connected_insert_of_adj G D₀ hD₀_conn w₁ d hd hdw₁
        let D := insert r₀ D₁
        have hD_conn := connected_insert_of_adj G D₁ hD₁_conn r₀ w₁ (Finset.mem_insert_self _ _)
          ((G.mem_neighborFinset r₀ w₁).mp hw₁.1).symm
        have hD_card : D.card ≤ 6 := card_insert_le_add r₀ D₁ (card_insert_le_add w₁ D₀ hD₀_card)
        refine ls_ge_8_of_cds_sup15 G hConn hn15 D ∅ ⟨r₀, Finset.mem_insert_self _ _⟩ hD_conn ?_ (by simp; omega)
        intro z hzD hno
        exfalso
        have hzR : z ∈ R := hR'_eq_R ▸ hR'_undom z
          (fun h => hzD (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))
          (fun d' hd' => hno d' (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hd')))
        have hzr₀ : z ≠ r₀ := fun h => hzD (h ▸ Finset.mem_insert_self _ _)
        have hmem : z ∈ G.neighborFinset r₀ ∩ R := by
          have hsub : R.erase r₀ ⊆ G.neighborFinset r₀ ∩ R := by
            refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm.subset
            · intro z hz
              exact Finset.mem_erase.mpr ⟨fun heq => by
                subst heq; exact G.loopless.irrefl z ((G.mem_neighborFinset z z).mp (Finset.mem_inter.mp hz).1),
                (Finset.mem_inter.mp hz).2⟩
            · rw [Finset.card_erase_of_mem hr₀R, hR_card, hr₀3]
          exact hsub (Finset.mem_erase.mpr ⟨hzr₀, hzR⟩)
        exact hno r₀ (Finset.mem_insert_self _ _) ((G.mem_neighborFinset r₀ z).mp (Finset.mem_inter.mp hmem).1)


  · have hdy5 : G.degree y₀ = 5 := by have := hmin y₀; have := hle5 y₀; omega
    have hR3 : R.card = 3 := by omega
    have hR'le3 : R'.card ≤ 3 := (Finset.card_le_card hR'_sub).trans hR3.le
    exact ls_ge_8_of_cds_sup15 G hConn hn15 D₀ R' hD₀_ne hD₀_conn hR'_undom (by omega)
/-! ## 5c. `n = 15`, distance-`≥ 4` degree-`5` case (`|R| = 3`, `|W₀| = 7`) -/

/-- `n = 15`, degrees in `{4,5}`, a root `x₀` of degree `5` and a vertex `y` at distance at
least `4`: `8 ≤ Ls G` (handles both `G.degree y = 4`, `|R| = 3`, and `G.degree y = 5`, `|R| = 2`). -/
private lemma s4_n15_dist4_deg5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hn15 : Fintype.card V = 15)
    (hmin : ∀ v : V, 4 ≤ G.degree v) (hle5 : ∀ v : V, G.degree v ≤ 5)
    (x₀ y : V) (hp4 : ∃ p : G.Walk x₀ y, p.length = 4)
    (hmin4 : ∀ q : G.Walk x₀ y, 4 ≤ q.length)
    (hdegx : G.degree x₀ = 5) :
    (8 : ℝ) ≤ Ls G := by
  obtain ⟨p, hp_len⟩ := hp4
  rcases p with _ | ⟨hxu, rest1⟩
  · simp at hp_len
  rcases rest1 with _ | ⟨huw, rest2⟩
  · simp at hp_len
  rcases rest2 with _ | ⟨hwv, rest3⟩
  · simp at hp_len
  rcases rest3 with _ | ⟨hvy, rest4⟩
  · simp at hp_len
  cases rest4 with
  | cons _ _ => simp at hp_len
  | nil =>
  rename_i u w v
  have hNxNy_disj : Disjoint (insert x₀ (G.neighborFinset x₀)) (insert y (G.neighborFinset y)) := by
    rw [Finset.disjoint_left]
    intro z hzx hzy
    have h1 : ∃ p1 : G.Walk x₀ z, p1.length ≤ 1 := by
      rcases Finset.mem_insert.mp hzx with rfl | hzN
      · exact ⟨SimpleGraph.Walk.nil, by simp⟩
      · exact ⟨SimpleGraph.Walk.cons ((G.mem_neighborFinset x₀ z).mp hzN) .nil, by simp⟩
    have h2 : ∃ p2 : G.Walk z y, p2.length ≤ 1 := by
      rcases Finset.mem_insert.mp hzy with rfl | hzN
      · exact ⟨SimpleGraph.Walk.nil, by simp⟩
      · exact ⟨SimpleGraph.Walk.cons ((G.mem_neighborFinset y z).mp hzN).symm .nil, by simp⟩
    obtain ⟨p1, hp1⟩ := h1
    obtain ⟨p2, hp2⟩ := h2
    have hq := hmin4 (p1.append p2)
    rw [SimpleGraph.Walk.length_append] at hq
    omega
  have hw_not_Nx : w ∉ insert x₀ (G.neighborFinset x₀) := by
    intro hmem
    have h1 : ∃ p1 : G.Walk x₀ w, p1.length ≤ 1 := by
      rcases Finset.mem_insert.mp hmem with rfl | hwN
      · exact ⟨SimpleGraph.Walk.nil, by simp⟩
      · exact ⟨SimpleGraph.Walk.cons ((G.mem_neighborFinset x₀ w).mp hwN) .nil, by simp⟩
    obtain ⟨p1, hp1⟩ := h1
    have hq := hmin4 (p1.append (SimpleGraph.Walk.cons hwv (SimpleGraph.Walk.cons hvy .nil)))
    rw [SimpleGraph.Walk.length_append] at hq
    simp at hq; omega
  have hw_not_Ny : w ∉ insert y (G.neighborFinset y) := by
    intro hmem
    have h2 : ∃ p2 : G.Walk w y, p2.length ≤ 1 := by
      rcases Finset.mem_insert.mp hmem with rfl | hwN
      · exact ⟨SimpleGraph.Walk.nil, by simp⟩
      · exact ⟨SimpleGraph.Walk.cons ((G.mem_neighborFinset y w).mp hwN).symm .nil, by simp⟩
    obtain ⟨p2, hp2⟩ := h2
    have hq := hmin4 ((SimpleGraph.Walk.cons hxu (SimpleGraph.Walk.cons huw .nil)).append p2)
    rw [SimpleGraph.Walk.length_append] at hq
    simp at hq; omega
  let D₀ : Finset V := {x₀, u, w, v, y}
  have hD₀_ne : D₀.Nonempty := ⟨x₀, Finset.mem_insert_self _ _⟩
  have hD₀_conn : (G.induce (D₀ : Set V)).Connected := by
    have c1 : (G.induce (({y} : Finset V) : Set V)).Connected :=
      connected_insert_star G y ∅ fun _ h => absurd h (Finset.notMem_empty _)
    have c2 := connected_insert_of_adj G {y} c1 v y (Finset.mem_singleton_self y) hvy.symm
    have c3 := connected_insert_of_adj G (insert v {y}) c2 w v (Finset.mem_insert_self _ _) hwv.symm
    have c4 := connected_insert_of_adj G (insert w (insert v {y})) c3 u w (Finset.mem_insert_self _ _) huw.symm
    exact connected_insert_of_adj G (insert u (insert w (insert v {y}))) c4 x₀ u (Finset.mem_insert_self _ _) hxu.symm
  have hD₀_card : D₀.card ≤ 5 :=
    card_insert_le_add x₀ _ (card_insert_le_add u _ (card_insert_le_add w _ (card_insert_le_add v {y} (by simp))))
  let S := insert w (insert x₀ (G.neighborFinset x₀) ∪ insert y (G.neighborFinset y))
  have hx0_not : x₀ ∉ G.neighborFinset x₀ := fun h => G.loopless.irrefl x₀ ((G.mem_neighborFinset x₀ x₀).mp h)
  have hy_not : y ∉ G.neighborFinset y := fun h => G.loopless.irrefl y ((G.mem_neighborFinset y y).mp h)
  have hw_not : w ∉ insert x₀ (G.neighborFinset x₀) ∪ insert y (G.neighborFinset y) :=
    fun h => (Finset.mem_union.mp h).elim hw_not_Nx hw_not_Ny
  have hS_card : S.card = G.degree x₀ + G.degree y + 3 := by
    dsimp [S]
    rw [Finset.card_insert_of_notMem hw_not, Finset.card_union_of_disjoint hNxNy_disj,
      Finset.card_insert_of_notMem hx0_not, G.card_neighborFinset_eq_degree,
      Finset.card_insert_of_notMem hy_not, G.card_neighborFinset_eq_degree]
    omega
  let R := Finset.univ \ S
  have hR_card_gen : R.card = 7 - G.degree y := by
    dsimp [R]; rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hn15, hS_card, hdegx]
    omega
  let W₀ := (G.neighborFinset x₀).erase u ∪ (G.neighborFinset y).erase v
  have hu_Nx0 : u ∈ G.neighborFinset x₀ := (G.mem_neighborFinset x₀ u).mpr hxu
  have hv_Ny : v ∈ G.neighborFinset y := (G.mem_neighborFinset y v).mpr hvy.symm
  have hW₀_disj : Disjoint ((G.neighborFinset x₀).erase u) ((G.neighborFinset y).erase v) :=
    Finset.disjoint_left.mpr fun z h1 h2 =>
      Finset.disjoint_left.mp hNxNy_disj
        (Finset.mem_insert_of_mem (Finset.mem_erase.mp h1).2)
        (Finset.mem_insert_of_mem (Finset.mem_erase.mp h2).2)
  have hW₀_card_gen : W₀.card = 3 + G.degree y := by
    dsimp [W₀]
    rw [Finset.card_union_of_disjoint hW₀_disj,
      Finset.card_erase_of_mem hu_Nx0, G.card_neighborFinset_eq_degree,
      Finset.card_erase_of_mem hv_Ny, G.card_neighborFinset_eq_degree, hdegx]
    have := hmin y
    omega
  have hW₀_adj_D₀ : ∀ w' ∈ W₀, ∃ d ∈ D₀, G.Adj d w' := fun w' hw' => by
    rcases Finset.mem_union.mp hw' with h1 | h2
    · exact ⟨x₀, Finset.mem_insert_self _ _, (G.mem_neighborFinset x₀ w').mp (Finset.mem_erase.mp h1).2⟩
    · exact ⟨y, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))),
        (G.mem_neighborFinset y w').mp (Finset.mem_erase.mp h2).2⟩
  have hW₀_sub_S : W₀ ⊆ S := fun w' hw' => by
    rcases Finset.mem_union.mp hw' with h1 | h2
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_erase.mp h1).2))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_erase.mp h2).2))
  have hRW₀_disj : Disjoint R W₀ := Finset.disjoint_left.mpr fun z hzR hzW =>
    (Finset.mem_sdiff.mp hzR).2 (hW₀_sub_S hzW)
  have hR_no_x0y : ∀ r ∈ R, ¬ G.Adj x₀ r ∧ ¬ G.Adj y r := fun r hr =>
    ⟨fun h => (Finset.mem_sdiff.mp hr).2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_insert_of_mem ((G.mem_neighborFinset x₀ r).mpr h)))),
     fun h => (Finset.mem_sdiff.mp hr).2 (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_insert_of_mem ((G.mem_neighborFinset y r).mpr h))))⟩
  have hV_split : ∀ z : V, z ∈ R ∨ z ∈ W₀ ∨ z ∈ D₀ := fun z => by
    by_cases hzS : z ∈ S
    · rcases Finset.mem_insert.mp hzS with rfl | hzU
      · exact Or.inr (Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
      rcases Finset.mem_union.mp hzU with h1 | h2
      · rcases Finset.mem_insert.mp h1 with rfl | hzN
        · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · by_cases hzu : z = u
          · subst hzu; exact Or.inr (Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
          · exact Or.inr (Or.inl (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hzu, hzN⟩)))
      · rcases Finset.mem_insert.mp h2 with rfl | hzN
        · exact Or.inr (Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))))
        · by_cases hzv : z = v
          · subst hzv; exact Or.inr (Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))
          · exact Or.inr (Or.inl (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hzv, hzN⟩)))
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzS⟩)
  let R' := R \ (G.neighborFinset u ∪ G.neighborFinset w ∪ G.neighborFinset v)
  have hR'_sub : R' ⊆ R := Finset.sdiff_subset
  have hR'_undom : ∀ z : V, z ∉ D₀ → (∀ d ∈ D₀, ¬ G.Adj d z) → z ∈ R' := fun z hzD hno => by
    have hzR : z ∈ R := by
      by_contra hznot
      rcases hV_split z with hzR | hzW | hzD0
      · exact hznot hzR
      · obtain ⟨d, hd, hadj⟩ := hW₀_adj_D₀ z hzW
        exact hno d hd hadj
      · exact hzD hzD0
    refine Finset.mem_sdiff.mpr ⟨hzR, fun h => ?_⟩
    rcases Finset.mem_union.mp h with huw | hv
    · rcases Finset.mem_union.mp huw with hu | hw'
      · exact hno u (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) ((G.mem_neighborFinset u z).mp hu)
      · exact hno w (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) ((G.mem_neighborFinset w z).mp hw')
    · exact hno v (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))) ((G.mem_neighborFinset v z).mp hv)
  have hR'_nbr : ∀ r ∈ R', G.neighborFinset r ⊆ R ∪ W₀ := fun r hr z hz => by
    have hrR := hR'_sub hr
    have hadj : G.Adj r z := (G.mem_neighborFinset r z).mp hz
    rcases hV_split z with hzR | hzW | hzD
    · exact Finset.mem_union_left _ hzR
    · exact Finset.mem_union_right _ hzW
    · exfalso
      rcases Finset.mem_insert.mp hzD with hzx | hzD
      · rw [hzx] at hadj; exact (hR_no_x0y r hrR).1 hadj.symm
      rcases Finset.mem_insert.mp hzD with hzu | hzD
      · rw [hzu] at hadj; exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_union_left _ (Finset.mem_union_left _ ((G.mem_neighborFinset u r).mpr hadj.symm)))
      rcases Finset.mem_insert.mp hzD with hzw | hzD
      · rw [hzw] at hadj; exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_union_left _ (Finset.mem_union_right _ ((G.mem_neighborFinset w r).mpr hadj.symm)))
      rcases Finset.mem_insert.mp hzD with hzv | hzD
      · rw [hzv] at hadj; exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_union_right _ ((G.mem_neighborFinset v r).mpr hadj.symm))
      rw [Finset.mem_singleton.mp hzD] at hadj
      exact (hR_no_x0y r hrR).2 hadj.symm
  by_cases hdy4 : G.degree y = 4
  · have hR_card : R.card = 3 := by omega
    have hW₀_card : W₀.card = 7 := by omega
    by_cases hR'2 : R'.card ≤ 2
    · exact ls_ge_8_of_cds_sup15 G hConn hn15 D₀ R' hD₀_ne hD₀_conn hR'_undom (by omega)
    · have hR'_card_le : R'.card ≤ 3 := (Finset.card_le_card hR'_sub).trans hR_card.le
      have hR'3 : R'.card = 3 := by omega
      have hR'_eq_R : R' = R := Finset.eq_of_subset_of_card_le hR'_sub (by rw [hR_card, hR'3])
      have hR_nbr : ∀ r ∈ R, G.neighborFinset r ⊆ R ∪ W₀ := fun r hr => hR'_nbr r (hR'_eq_R ▸ hr)
      by_cases hw2 : ∃ w₁ ∈ W₀, 2 ≤ (G.neighborFinset w₁ ∩ R).card
      · obtain ⟨w₁, hw₁W, hw₁2⟩ := hw2
        obtain ⟨d, hd, hdw₁⟩ := hW₀_adj_D₀ w₁ hw₁W
        let D := insert w₁ D₀
        have hD_conn := connected_insert_of_adj G D₀ hD₀_conn w₁ d hd hdw₁
        have hD_card : D.card ≤ 6 := card_insert_le_add w₁ D₀ hD₀_card
        let R'' := R \ G.neighborFinset w₁
        have hR''_card : R''.card ≤ 1 := by
          have h1 := Finset.card_sdiff_add_card_inter R (G.neighborFinset w₁)
          rw [Finset.inter_comm] at h1
          dsimp only [R'']; omega
        refine ls_ge_8_of_cds_sup15 G hConn hn15 D R'' ⟨w₁, Finset.mem_insert_self _ _⟩ hD_conn ?_ (by omega)
        intro z hzD hno
        have hzR : z ∈ R := hR'_eq_R ▸ hR'_undom z (fun h => hzD (Finset.mem_insert_of_mem h))
          (fun d' hd' => hno d' (Finset.mem_insert_of_mem hd'))
        exact Finset.mem_sdiff.mpr ⟨hzR, fun hzN =>
          hno w₁ (Finset.mem_insert_self _ _) ((G.mem_neighborFinset w₁ z).mp hzN)⟩
      · push Not at hw2
        have hW_le1 : ∀ w' ∈ W₀, (G.neighborFinset w' ∩ R).card ≤ 1 := fun w' hw' => by have := hw2 w' hw'; omega
        have hexr2 : ∃ r₀ ∈ R, 2 ≤ (G.neighborFinset r₀ ∩ R).card := by
          by_contra hno
          push Not at hno
          have hr_le1 : ∀ r ∈ R, (G.neighborFinset r ∩ R).card ≤ 1 := fun r hr => by have := hno r hr; omega
          have hsum_lo : 9 ≤ ∑ r ∈ R, (G.neighborFinset r ∩ W₀).card := by
            have h1 : ∑ _r ∈ R, 3 ≤ ∑ r ∈ R, (G.neighborFinset r ∩ W₀).card :=
              Finset.sum_le_sum fun r hr => by
                have hsp := deg_split_two G hRW₀_disj (hR_nbr r hr)
                have := hmin r
                have := hr_le1 r hr
                omega
            simp [hR_card] at h1; exact h1
          have hsum_hi : ∑ w' ∈ W₀, (G.neighborFinset w' ∩ R).card ≤ 7 := by
            calc ∑ w' ∈ W₀, (G.neighborFinset w' ∩ R).card ≤ ∑ _w' ∈ W₀, 1 := Finset.sum_le_sum hW_le1
              _ = 7 := by simp [hW₀_card]
          rw [sum_inter_card_eq G R W₀] at hsum_lo
          omega
        obtain ⟨r₀, hr₀R, hr₀_ge2⟩ := hexr2
        have hr₀_le2 : (G.neighborFinset r₀ ∩ R).card ≤ 2 := by
          have hr₀_not : r₀ ∉ G.neighborFinset r₀ ∩ R := fun h =>
            G.loopless.irrefl r₀ ((G.mem_neighborFinset r₀ r₀).mp (Finset.mem_inter.mp h).1)
          have hsub : G.neighborFinset r₀ ∩ R ⊆ R.erase r₀ := fun z hz =>
            Finset.mem_erase.mpr ⟨fun heq => hr₀_not (heq ▸ hz), (Finset.mem_inter.mp hz).2⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hr₀R, hR_card] at hle
          exact hle
        have hr₀2 : (G.neighborFinset r₀ ∩ R).card = 2 := by omega
        have hwpos : 1 ≤ (G.neighborFinset r₀ ∩ W₀).card := by
          have hsp := deg_split_two G hRW₀_disj (hR_nbr r₀ hr₀R)
          have := hmin r₀
          omega
        obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp hwpos
        rw [Finset.mem_inter] at hw₁
        obtain ⟨d, hd, hdw₁⟩ := hW₀_adj_D₀ w₁ hw₁.2
        let D₁ := insert w₁ D₀
        have hD₁_conn := connected_insert_of_adj G D₀ hD₀_conn w₁ d hd hdw₁
        let D := insert r₀ D₁
        have hD_conn := connected_insert_of_adj G D₁ hD₁_conn r₀ w₁ (Finset.mem_insert_self _ _)
          ((G.mem_neighborFinset r₀ w₁).mp hw₁.1).symm
        have hD_card : D.card ≤ 7 := card_insert_le_add r₀ D₁ (card_insert_le_add w₁ D₀ hD₀_card)
        refine ls_ge_8_of_cds_sup15 G hConn hn15 D ∅ ⟨r₀, Finset.mem_insert_self _ _⟩ hD_conn ?_ (by simp; omega)
        intro z hzD hno
        exfalso
        have hzR : z ∈ R := hR'_eq_R ▸ hR'_undom z
          (fun h => hzD (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))
          (fun d' hd' => hno d' (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hd')))
        have hzr₀ : z ≠ r₀ := fun h => hzD (h ▸ Finset.mem_insert_self _ _)
        have hmem : z ∈ G.neighborFinset r₀ ∩ R := by
          have hsub : R.erase r₀ ⊆ G.neighborFinset r₀ ∩ R := by
            refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm.subset
            · intro z hz
              exact Finset.mem_erase.mpr ⟨fun heq => by
                subst heq; exact G.loopless.irrefl z ((G.mem_neighborFinset z z).mp (Finset.mem_inter.mp hz).1),
                (Finset.mem_inter.mp hz).2⟩
            · rw [Finset.card_erase_of_mem hr₀R, hR_card, hr₀2]
          exact hsub (Finset.mem_erase.mpr ⟨hzr₀, hzR⟩)
        exact hno r₀ (Finset.mem_insert_self _ _) ((G.mem_neighborFinset r₀ z).mp (Finset.mem_inter.mp hmem).1)


  · have hdy5 : G.degree y = 5 := by have := hmin y; have := hle5 y; omega
    have hR2 : R.card = 2 := by omega
    have hR'le2 : R'.card ≤ 2 := (Finset.card_le_card hR'_sub).trans hR2.le
    exact ls_ge_8_of_cds_sup15 G hConn hn15 D₀ R' hD₀_ne hD₀_conn hR'_undom (by omega)
/-! ## 6. Driver: reduce the residual to the `4`-regular distance-`≥4` case -/

/-- `4`-regular `n = 15` driver.  The distance-`≤2` and distance-`=3` cases are fully
proved; the distance-`≥4` case is now closed unconditionally. -/
private lemma fourReg_15_ls_ge_8 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (h4reg : ∀ v : V, G.degree v = 4) (hn15 : Fintype.card V = 15) :
    (8 : ℝ) ≤ Ls G := by
  classical
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  let x₀ : V := Classical.arbitrary V
  by_cases hdist2 : ∀ y : V, ∃ p : G.Walk x₀ y, p.length ≤ 2
  · exact s4_n15_diam_le_2_ls_ge_8 G hConn (fun v => le_of_eq (h4reg v).symm) hn15 x₀ hdist2
  · by_cases hex3 : ∃ y₀ : V, (∃ p : G.Walk x₀ y₀, p.length = 3) ∧ (∀ q : G.Walk x₀ y₀, 3 ≤ q.length)
    · obtain ⟨y₀, hp3, hmin3⟩ := hex3
      exact fourReg_15_dist3 G hConn h4reg hn15 x₀ y₀ hp3 hmin3
    · push Not at hdist2
      obtain ⟨y₀, hy₀⟩ := hdist2
      let Q (ℓ : ℕ) : Prop := ∃ p : G.Walk x₀ y₀, p.length = ℓ
      have hQex : ∃ ℓ, Q ℓ := let ⟨p⟩ := hConn x₀ y₀; ⟨p.length, p, rfl⟩
      let ℓ := Nat.find hQex
      obtain ⟨p0, hp0_len⟩ := Nat.find_spec hQex
      have hQmin : ∀ m < ℓ, ¬ Q m := fun m hm => Nat.find_min hQex hm
      have hge3 : 3 ≤ ℓ := by
        have hlt := hy₀ p0
        change p0.length = ℓ at hp0_len
        omega
      have hne3 : ℓ ≠ 3 := fun heq => hex3
        ⟨y₀, ⟨p0, hp0_len.trans heq⟩, fun q => by
          have hle := Nat.find_min' hQex ⟨q, rfl⟩
          change ℓ ≤ q.length at hle
          omega⟩
      obtain ⟨⟨p, hp_len⟩, ⟨psuf, hpsuf_len⟩⟩ := walk_split_at G p0 4 (by change p0.length = ℓ at hp0_len; omega)
      have hmin4 : ∀ q : G.Walk x₀ (p0.getVert 4), 4 ≤ q.length := by
        intro q
        by_contra hlt
        have hq_len : (q.append psuf).length < ℓ := by
          rw [SimpleGraph.Walk.length_append, hpsuf_len]; omega
        exact hQmin (q.append psuf).length hq_len ⟨q.append psuf, rfl⟩
      exact fourReg_15_dist_ge4 G hConn h4reg hn15 x₀ (p0.getVert 4) ⟨p, hp_len⟩ hmin4

/-- **Residual `n = 15, δ ≥ 4` case: fully proven (0 sorry).**
The `4`-regular distance-`≥4` final `hR_le2 ∧ hW_le2` subcase is closed by
`fourReg15FinalSubcase_proved`; all other regimes — degree `≥6`, distance `≤2`,
`4`-regular distance `=3`, and every degree-`5` regime — are also proven in this module. -/
theorem s4_n15_twoConn_oneTough_ls_ge_8 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hmin : ∀ v : V, 4 ≤ G.degree v) (hn15 : Fintype.card V = 15) :
    (8 : ℝ) ≤ Ls G := by
  classical
  by_cases h6 : ∃ v : V, 6 ≤ G.degree v
  · exact s4_n15_deg_ge6_ls_ge_8 G hConn hmin hn15 h6
  · have hle5 : ∀ v : V, G.degree v ≤ 5 := by
      by_contra hc
      push Not at hc
      obtain ⟨v, hv⟩ := hc
      exact h6 ⟨v, by omega⟩
    by_cases h4reg : ∀ v : V, G.degree v = 4
    · exact fourReg_15_ls_ge_8 G hConn h4reg hn15
    · have hdeg5 : ∃ v : V, G.degree v = 5 := by
        push Not at h4reg
        obtain ⟨v, hv⟩ := h4reg
        refine ⟨v, ?_⟩
        have hminv : 4 ≤ G.degree v := hmin v
        have hle5v : G.degree v ≤ 5 := hle5 v
        omega
      obtain ⟨x₀, hx0⟩ := hdeg5
      by_cases hdist2 : ∀ y : V, ∃ p : G.Walk x₀ y, p.length ≤ 2
      · exact s4_n15_diam_le_2_ls_ge_8 G hConn hmin hn15 x₀ hdist2
      · push Not at hdist2
        obtain ⟨y₀, hy₀⟩ := hdist2
        let Q (ℓ : ℕ) : Prop := ∃ p : G.Walk x₀ y₀, p.length = ℓ
        have hQex : ∃ ℓ, Q ℓ := let ⟨p⟩ := hConn x₀ y₀; ⟨p.length, p, rfl⟩
        let ℓ := Nat.find hQex
        obtain ⟨p0, hp0_len⟩ := Nat.find_spec hQex
        have hQmin : ∀ m < ℓ, ¬ Q m := fun m hm => Nat.find_min hQex hm
        have hge3 : 3 ≤ ℓ := by
          have hlt := hy₀ p0
          change p0.length = ℓ at hp0_len
          omega
        by_cases h3 : ℓ = 3
        · have hp3 : ∃ p : G.Walk x₀ y₀, p.length = 3 := ⟨p0, hp0_len.trans h3⟩
          have hmin3 : ∀ q : G.Walk x₀ y₀, 3 ≤ q.length := fun q => by
            have hle := Nat.find_min' hQex ⟨q, rfl⟩
            change ℓ ≤ q.length at hle
            omega
          exact s4_n15_dist3_deg5 G hConn hn15 hmin hle5 x₀ y₀ hp3 hmin3 hx0
        · have hge4 : 4 ≤ ℓ := by omega
          obtain ⟨⟨p, hp_len⟩, ⟨psuf, hpsuf_len⟩⟩ := walk_split_at G p0 4 (by change p0.length = ℓ at hp0_len; omega)
          have hmin4 : ∀ q : G.Walk x₀ (p0.getVert 4), 4 ≤ q.length := by
            intro q
            by_contra hlt
            have hq_len : (q.append psuf).length < ℓ := by
              rw [SimpleGraph.Walk.length_append, hpsuf_len]; omega
            exact hQmin (q.append psuf).length hq_len ⟨q.append psuf, rfl⟩
          exact s4_n15_dist4_deg5 G hConn hn15 hmin hle5 x₀ (p0.getVert 4) ⟨p, hp_len⟩ hmin4 hx0

/-! ## 7. Assembly -/

/-- **Theorem A for `s = 4, n = 15, δ ≥ 4`, conditional on the `4`-regular distance-`≥4` case.**
The `4`-regular distance-`>=4` case is proven, closing the `n = 15` case. -/
theorem theoremA_s4_n15_uncond [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hmin : ∀ v : V, 4 ≤ G.degree v) (hn15 : Fintype.card V = 15)
    (hLs : Ls G < 8) :
    IsTraceable G := by
  classical
  exfalso
  have hn1516 : Fintype.card V = 15 ∨ Fintype.card V = 16 := Or.inl hn15
  have h8 : (8 : ℝ) ≤ Ls G := by
    by_cases ht : IsOneTough (JoinK1 G)
    · by_cases h2 : IsTwoConnected G
      · exact s4_n15_twoConn_oneTough_ls_ge_8 G hConn hmin hn15
      · exact s4_cut_vertex_ls_ge_8 G hConn hmin hn1516 ht h2
    · exact nonOneTough_s4_n1516 G hConn hmin hn1516 ht
  linarith

/-- **Theorem A for `s = 4`, `n ∈ {15, 16}`, `δ ≥ 4`, conditional on the `n = 15` `4`-regular distance-`≥4` case.**
Combines the `n = 15` assembly with `TheoremA_S4_N16_Final.theoremA_s4_n16_uncond`. -/
theorem theoremA_s4_of_n15_or_n16 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hmin : ∀ v : V, 4 ≤ G.degree v)
    (hn : Fintype.card V = 15 ∨ Fintype.card V = 16) (hLs : Ls G < 8) :
    IsTraceable G := by
  classical
  rcases hn with hn15 | hn16
  · exact theoremA_s4_n15_uncond G hConn hmin hn15 hLs
  · exact theoremA_s4_n16_uncond G hConn hmin hn16 hLs

end WOWII190
