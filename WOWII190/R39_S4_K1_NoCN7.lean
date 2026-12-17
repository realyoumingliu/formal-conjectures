import WOWII190.R38_S4_K1_NoCN6
import WOWII190.HoaLemma8

/-!
# `R39_S4_K1_NoCN7.lean` — Unconditional closure of `{5,7}`, `{6,7}`, and `{7,7}` in `hE1_notuz_rest`

Main results (0 sorry, no `native_decide`, axioms ⊆ `{propext, Classical.choice, Quot.sound}`):

1. `nc7_noCycle_cds2` — Every `7`-vertex `δ ≥ 3` fibre `C` with **no** Hamiltonian cycle has
   an edge `a ~ b` inside `C` with `deg_C(a) = 3` that dominates `C`.
2. `nc7_cds_of_size567` — Every `δ ≥ 3` fibre `X` of size `5`, `6`, or `7` and prescribed `x0 ∈ X`
   admits a connected dominating set `DX ⊆ X` containing `x0` of size `≤ 2` (`|X| ≤ 6`) or `≤ 3`
   (`|X| = 7`).
3. `nc7_hamCycle_of_hLs` — In the `k = 1, u ≁ z, ¬hcn, Ls G < 8` setup with `|X| ∈ {5, 6, 7}`
   and `|Y| = 7`, the `7`-fibre `Y` must carry a Hamiltonian cycle (otherwise `nc7_noCycle_cds2`
   and `nc7_cds_of_size567` produce a CDS of `G` of size `≤ n - 8`, contradicting `Ls G < 8`).
4. `nc7_P7_ham` — Every Hamiltonian `7`-vertex fibre `C` with `δ ≥ 3` and disjoint nonempty
   `Au, Az ⊆ C` satisfying `D3(C) ⊆ Au ∪ Az` carries a spanning path from `Au` to `Az`.
5. `nc7_traceable_567` — All cells with both fibres in `{5, 6, 7}` (`{5,5},{5,6},{6,6},{5,7},
   {6,7},{7,7}`) are unconditionally traceable under `Ls G < 8`.
6. `delZ_s4_k1_noCN7_reduced` — Residual reduction of `hE1_notuz_rest` to only **7** remaining
   unordered cells: `{4,7},{4,8},{4,9},{4,10},{5,8},{5,9},{6,8}`.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Part 1 — 7-vertex `δ ≥ 3` non-Hamiltonian fibre has a 2-vertex CDS with a deg-3 vertex -/

private lemma induce_deg_eq_inter_nc7 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (u : (C : Set V)) :
    (G.induce (C : Set V)).degree u = (G.neighborFinset u.1 ∩ C).card := by
  let H := G.induce (C : Set V)
  rw [← H.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
  · intro w hw
    exact mem_inter.mpr ⟨(G.mem_neighborFinset u.1 w.1).mpr ((H.mem_neighborFinset u w).mp hw), w.2⟩
  · intro w1 _ w2 _ h; exact Subtype.ext h
  · intro y hy
    exact ⟨⟨y, (mem_inter.mp hy).2⟩, (H.mem_neighborFinset u ⟨y, (mem_inter.mp hy).2⟩).mpr
      ((G.mem_neighborFinset u.1 y).mp (mem_inter.mp hy).1), rfl⟩

private lemma max_path_len_ge6_of_deg3_nc7 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hC7 : 7 ≤ C.card) (hCconn : (G.induce (C : Set V)).Connected)
    (hdegC : ∀ v ∈ C, 3 ≤ (G.neighborFinset v ∩ C).card)
    {k : ℕ} (P : PathVec (G.induce (C : Set V)) k)
    (hmax : ∀ k', PathVec (G.induce (C : Set V)) k' → k' ≤ k) : 6 ≤ k := by
  let H := G.induce (C : Set V)
  have hcardC : Fintype.card (C : Set V) = C.card := Fintype.card_coe C
  have hH_min : ∀ u : (C : Set V), 3 ≤ H.degree u := fun u => by
    rw [induce_deg_eq_inter_nc7]; exact hdegC u.1 u.2
  by_contra hlt; push Not at hlt
  have hk_lt : k + 1 < Fintype.card (C : Set V) := by omega
  obtain ⟨mFin, w, hw, hmadj⟩ := exists_edge_from_path_outside H hCconn P (by omega)
  have hm1 : 1 ≤ mFin.1 := by
    by_contra h0
    have hm0 : mFin = 0 := Fin.ext (by change mFin.1 = 0; omega)
    rw [hm0] at hmadj
    exact max_path_not_adj_outside_start P hmax hw hmadj
  have hmk : mFin.1 < k := by
    by_contra hge
    have hmk_eq : mFin = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
    rw [hmk_eq] at hmadj
    have hrev_hw : w ∉ Set.range P.reverse.f := fun ⟨t, ht⟩ => hw ⟨t.rev, ht⟩
    have hrev_adj : H.Adj (P.reverse.f 0) w := by rw [P.reverse_zero]; exact hmadj
    exact max_path_not_adj_outside_start P.reverse hmax hrev_hw hrev_adj
  have h0_in : ∀ u, H.Adj (P.f 0) u → u ∈ Set.range P.f := fun u hu => by
    by_contra hnot; exact max_path_not_adj_outside_start P hmax hnot hu
  have hk_in : ∀ u, H.Adj (P.f (Fin.last k)) u → u ∈ Set.range P.f := fun u hu => by
    by_contra hnot
    have hrev_not : u ∉ Set.range P.reverse.f := fun ⟨t, ht⟩ => hnot ⟨t.rev, ht⟩
    have hrev_adj : H.Adj (P.reverse.f 0) u := by rw [P.reverse_zero]; exact hu
    exact max_path_not_adj_outside_start P.reverse hmax hrev_not hrev_adj
  have hdeg_sum : k + 1 ≤ H.degree (P.f 0) + H.degree (P.f (Fin.last k)) := by
    have := hH_min (P.f 0); have := hH_min (P.f (Fin.last k)); omega
  obtain ⟨i, h0i, hik⟩ := ore_pigeonhole_on_path H P h0_in hk_in hdeg_sum
  exact max_path_no_ore_swap P hmax hw mFin.2 hmadj i ⟨h0i, hik⟩

private lemma cyc7_of_perm {W : Type*} {H : SimpleGraph W}
    (P : PathVec H 6) (q : Fin 7 → Fin 7) (hq : Function.Injective q)
    (hadj : ∀ i : Fin 7, H.Adj (P.f (q i)) (P.f (q ⟨(i.1 + 1) % 7, Nat.mod_lt _ (by norm_num)⟩))) :
    Nonempty (CycleVec H 7) :=
  ⟨⟨by norm_num, fun i => P.f (q i), fun a b h => hq (P.inj h), hadj⟩⟩

private lemma cycleVec_of_path_close_nc7 {W : Type*} {H : SimpleGraph W}
    (P : PathVec H 6) (i : Fin 6)
    (h0 : H.Adj (P.f 0) (P.f i.succ)) (h6 : H.Adj (P.f i.castSucc) (P.f (Fin.last 6))) :
    Nonempty (CycleVec H 7) := by
  let g : Fin 7 → Fin 7 := fun t =>
    if h : t.1 ≤ i.1 then ⟨i.1 - t.1, by omega⟩ else t
  have hginj : Function.Injective g := by
    intro a b hab
    dsimp only [g] at hab
    split_ifs at hab with ha hb hb
    · have := congrArg Fin.val hab; simp at this; exact Fin.ext (by omega)
    · have := congrArg Fin.val hab; simp at this; omega
    · have := congrArg Fin.val hab; simp at this; omega
    · exact hab
  refine cyc7_of_perm P g hginj ?_
  intro t
  have hts : t.1 < 7 := t.2
  by_cases h1 : t.1 < i.1
  · have hmod : (t.1 + 1) % 7 = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
    have ht1 : g t = ⟨i.1 - t.1, by omega⟩ := by dsimp [g]; rw [dif_pos (by omega)]
    have ht2 : g ⟨(t.1 + 1) % 7, Nat.mod_lt _ (by norm_num)⟩ = ⟨i.1 - (t.1 + 1), by omega⟩ := by
      dsimp [g]; rw [dif_pos (by simp [hmod]; omega)]; apply Fin.ext; simp [hmod]
    rw [ht1, ht2]
    have hstep := (P.adj ⟨i.1 - (t.1 + 1), by omega⟩).symm
    convert hstep using 2 <;> (apply Fin.ext; simp <;> omega)
  · by_cases h2 : t.1 = i.1
    · have hmod : (t.1 + 1) % 7 = i.1 + 1 := by rw [h2]; exact Nat.mod_eq_of_lt (by omega)
      have ht1 : g t = 0 := by dsimp [g]; rw [dif_pos (by omega)]; apply Fin.ext; simp [h2]
      have ht2 : g ⟨(t.1 + 1) % 7, Nat.mod_lt _ (by norm_num)⟩ = i.succ := by
        dsimp [g]; rw [dif_neg (by simp [hmod])]; apply Fin.ext; simp [hmod]
      rw [ht1, ht2]; exact h0
    · by_cases h3 : t.1 < 6
      · have hmod : (t.1 + 1) % 7 = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
        have ht1 : g t = t := by dsimp [g]; rw [dif_neg (by omega)]
        have ht2 : g ⟨(t.1 + 1) % 7, Nat.mod_lt _ (by norm_num)⟩ = ⟨t.1 + 1, by omega⟩ := by
          dsimp [g]; rw [dif_neg (by simp [hmod]; omega)]; apply Fin.ext; simp [hmod]
        rw [ht1, ht2]
        have hstep := P.adj ⟨t.1, h3⟩
        convert hstep using 2 <;> (apply Fin.ext; simp)
      · have ht6 : t.1 = 6 := by omega
        have hmod : (t.1 + 1) % 7 = 0 := by rw [ht6]
        have ht1 : g t = Fin.last 6 := by
          dsimp [g]; rw [dif_neg (by omega)]; apply Fin.ext; simp [ht6]
        have ht2 : g ⟨(t.1 + 1) % 7, Nat.mod_lt _ (by norm_num)⟩ = i.castSucc := by
          dsimp [g]; rw [dif_pos (by simp [hmod])]; apply Fin.ext; simp [hmod]
        rw [ht1, ht2]; exact h6.symm

/-- Every `7`-vertex `δ ≥ 3` fibre with no Hamiltonian cycle has a `2`-vertex connected dominating
set `{a, b}` with `deg_C(a) = 3`. -/
theorem nc7_noCycle_cds2 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hC7 : C.card = 7)
    (hdeg : ∀ v ∈ C, 3 ≤ (G.neighborFinset v ∩ C).card)
    (hnocyc : ¬ Nonempty (CycleVec (G.induce (C : Set V)) 7)) :
    ∃ a b : V, a ∈ C ∧ b ∈ C ∧ G.Adj a b ∧ (G.neighborFinset a ∩ C).card = 3 ∧
      ∀ v ∈ C, v = a ∨ v = b ∨ G.Adj a v ∨ G.Adj b v := by
  classical
  let H := G.induce (C : Set V)
  have hcardC : Fintype.card (C : Set V) = 7 := (Fintype.card_coe C).trans hC7
  have hCconn : H.Connected := nc4_induce_connected_le7 G C (by omega) (by omega) hdeg
  haveI : Nonempty (C : Set V) := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
    exact ⟨⟨x, hx⟩⟩
  obtain ⟨k, P0, hmax0⟩ := exists_max_pathVec H
  have hk_ge6 : 6 ≤ k := max_path_len_ge6_of_deg3_nc7 G C (by omega) hCconn hdeg P0 hmax0
  have hk_le6 : k ≤ 6 := by
    have h1 := Fintype.card_le_of_injective P0.f P0.inj
    rw [Fintype.card_fin, hcardC] at h1; omega
  have hk6 : k = 6 := by omega
  subst hk6
  have hmax : ∀ k', PathVec H k' → k' ≤ 6 := hmax0
  have hbij : Function.Bijective P0.f :=
    (Fintype.bijective_iff_injective_and_card P0.f).mpr ⟨P0.inj, by rw [Fintype.card_fin, hcardC]⟩
  have hends := nc5_span_path_ends_deg3 G C hC7 hdeg hnocyc hmax P0
  have hdeg0 : H.degree (P0.f 0) = 3 := hends.1
  have hdeg6 : H.degree (P0.f (Fin.last 6)) = 3 := hends.2
  have hminH : ∀ j : Fin 7, 3 ≤ H.degree (P0.f j) := fun j => by
    rw [induce_deg_eq_inter_nc7]; exact hdeg (P0.f j).1 (P0.f j).2
  let A : Finset (Fin 6) := Finset.univ.filter (fun i => H.Adj (P0.f 0) (P0.f i.succ))
  let M : Finset (Fin 6) := Finset.univ.filter (fun b => H.Adj (P0.f b.castSucc) (P0.f (Fin.last 6)))
  have hA_card : A.card = 3 := by
    have hinj : Function.Injective (fun i : Fin 6 => P0.f i.succ) :=
      fun a b h => Fin.succ_injective _ (P0.inj h)
    have heq : A.image (fun i : Fin 6 => P0.f i.succ) = H.neighborFinset (P0.f 0) := by
      ext x; simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        H.mem_neighborFinset]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hx
        obtain ⟨j, rfl⟩ := hbij.2 x
        have hj0 : j.1 ≠ 0 := fun h => H.loopless.irrefl _ ((show j = 0 from Fin.ext h) ▸ hx)
        refine ⟨⟨j.1 - 1, by omega⟩, ?_, ?_⟩
        · convert hx using 2; apply Fin.ext; simp; omega
        · congr 1; apply Fin.ext; simp; omega
    rw [← Finset.card_image_of_injective A hinj, heq, H.card_neighborFinset_eq_degree, hdeg0]
  have hM_card : M.card = 3 := by
    have hinj : Function.Injective (fun b : Fin 6 => P0.f b.castSucc) :=
      fun a b h => Fin.castSucc_injective _ (P0.inj h)
    have heq : M.image (fun b : Fin 6 => P0.f b.castSucc) = H.neighborFinset (P0.f (Fin.last 6)) := by
      ext x; simp only [M, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        H.mem_neighborFinset]
      constructor
      · rintro ⟨b, hb, rfl⟩; exact hb.symm
      · intro hx
        obtain ⟨j, rfl⟩ := hbij.2 x
        have hj6 : j.1 ≠ 6 := fun h =>
          H.loopless.irrefl _ ((show j = Fin.last 6 from Fin.ext (by change j.1 = 6; exact h)) ▸ hx)
        refine ⟨⟨j.1, by omega⟩, ?_, ?_⟩
        · convert hx.symm using 2; exact Fin.ext rfl
        · congr 1
    rw [← Finset.card_image_of_injective M hinj, heq, H.card_neighborFinset_eq_degree, hdeg6]
  have hdisjAM : Disjoint A M := by
    rw [Finset.disjoint_left]
    intro i hiA hiM
    exact hnocyc (cycleVec_of_path_close_nc7 P0 i (Finset.mem_filter.mp hiA).2 (Finset.mem_filter.mp hiM).2)
  have hunionAM : A ∪ M = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint hdisjAM, hA_card, hM_card, Fintype.card_fin]
  have hM_iff : ∀ i : Fin 6, i ∈ M ↔ i ∉ A := fun i => by
    constructor
    · exact fun hiM hiA => Finset.disjoint_left.mp hdisjAM hiA hiM
    · intro hnotA
      have : i ∈ A ∪ M := by rw [hunionAM]; exact Finset.mem_univ i
      exact (Finset.mem_union.mp this).resolve_left hnotA
  have h0A : (0 : Fin 6) ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, P0.adj 0⟩
  have h5M : (5 : Fin 6) ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, P0.adj 5⟩
  have h5notA : (5 : Fin 6) ∉ A := (hM_iff 5).mp h5M
  -- Path edges shorthand
  have e01 : H.Adj (P0.f 0) (P0.f 1) := P0.adj 0
  have e12 : H.Adj (P0.f 1) (P0.f 2) := P0.adj 1
  have e23 : H.Adj (P0.f 2) (P0.f 3) := P0.adj 2
  have e34 : H.Adj (P0.f 3) (P0.f 4) := P0.adj 3
  have e45 : H.Adj (P0.f 4) (P0.f 5) := P0.adj 4
  have e56 : H.Adj (P0.f 5) (P0.f 6) := P0.adj 5
  -- Helper to extract an edge from `H.degree (P0.f j) ≥ 3`
  have deg3_has_nbr : ∀ (j : Fin 7) (F : Finset (Fin 7)),
      F.card ≤ 2 → (∀ k : Fin 7, H.Adj (P0.f j) (P0.f k) → k ∈ F) → False := by
    intro j F hF hsub
    have hsub' : H.neighborFinset (P0.f j) ⊆ F.image P0.f := by
      intro x hx
      obtain ⟨k, rfl⟩ := hbij.2 x
      exact Finset.mem_image.mpr ⟨k, hsub k ((H.mem_neighborFinset _ _).mp hx), rfl⟩
    have h1 := Finset.card_le_card hsub'
    rw [H.card_neighborFinset_eq_degree, Finset.card_image_of_injective _ P0.inj] at h1
    have h2 := hminH j
    omega
  -- Helper: from `q : Fin 7 → Fin 7` injective and consecutive edges, contradict `hnocyc`
  have kill : ∀ (q : Fin 7 → Fin 7), Function.Injective q →
      (∀ i : Fin 7, H.Adj (P0.f (q i)) (P0.f (q ⟨(i.1 + 1) % 7, Nat.mod_lt _ (by norm_num)⟩))) →
      False := fun q hq ha => hnocyc (cyc7_of_perm P0 q hq ha)
  -- Express `|A| = 3` in terms of indicators on `1, 2, 3, 4 : Fin 6`
  have hsumA : (if (1 : Fin 6) ∈ A then 1 else 0) + (if (2 : Fin 6) ∈ A then 1 else 0) +
      (if (3 : Fin 6) ∈ A then 1 else 0) + (if (4 : Fin 6) ∈ A then 1 else 0) = 2 := by
    have htot : A.card = ∑ i : Fin 6, if i ∈ A then 1 else 0 := by simp
    rw [Fin.sum_univ_six, if_pos h0A, if_neg h5notA] at htot
    omega
  have hmemA : ∀ (i : Fin 6), i ∈ A → H.Adj (P0.f 0) (P0.f i.succ) := fun i hi =>
    (Finset.mem_filter.mp hi).2
  have hnotA : ∀ (i : Fin 6), i ∉ A → ¬ H.Adj (P0.f 0) (P0.f i.succ) := fun i hi ha =>
    hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
  have hmemM : ∀ (i : Fin 6), i ∉ A → H.Adj (P0.f i.castSucc) (P0.f 6) := fun i hi =>
    (Finset.mem_filter.mp ((hM_iff i).mpr hi)).2
  have hnotM : ∀ (i : Fin 6), i ∈ A → ¬ H.Adj (P0.f i.castSucc) (P0.f 6) := fun i hi ha =>
    ((hM_iff i).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)) hi
  -- Split on `1, 2, 3, 4 ∈ A`: only 6 combinations have sum 2.
  by_cases h1 : (1 : Fin 6) ∈ A <;> by_cases h2 : (2 : Fin 6) ∈ A <;>
    by_cases h3 : (3 : Fin 6) ∈ A <;> by_cases h4 : (4 : Fin 6) ∈ A
  all_goals
    try (simp only [h1, h2, h3, h4, ↓reduceIte] at hsumA; omega)
  · -- Case 1: `A = {0, 1, 2}`, `M = {3, 4, 5}`: `p0 ~ p1,p2,p3`, `p6 ~ p3,p4,p5`.
    have a02 : H.Adj (P0.f 0) (P0.f 2) := hmemA 1 h1
    have a03 : H.Adj (P0.f 0) (P0.f 3) := hmemA 2 h2
    have a36 : H.Adj (P0.f 3) (P0.f 6) := hmemM 3 h3
    have a46 : H.Adj (P0.f 4) (P0.f 6) := hmemM 4 h4
    have na16 : ¬ H.Adj (P0.f 1) (P0.f 6) := hnotM 1 h1
    have na05 : ¬ H.Adj (P0.f 0) (P0.f 5) := hnotA 4 h4
    have na14 : ¬ H.Adj (P0.f 1) (P0.f 4) := fun h14 =>
      kill ![0, 2, 1, 4, 5, 6, 3] (by decide) (fun i => by
        fin_cases i <;> simp [Matrix.cons_val_zero]
        · exact a02
        · exact e12.symm
        · exact h14
        · exact e45
        · exact e56
        · exact a36.symm
        · exact a03.symm)
    have na15 : ¬ H.Adj (P0.f 1) (P0.f 5) := fun h15 =>
      kill ![0, 2, 1, 5, 6, 4, 3] (by decide) (fun i => by
        fin_cases i <;> simp [Matrix.cons_val_zero]
        · exact a02
        · exact e12.symm
        · exact h15
        · exact e56
        · exact a46.symm
        · exact e34.symm
        · exact a03.symm)
    have na25 : ¬ H.Adj (P0.f 2) (P0.f 5) := fun h25 =>
      kill ![0, 1, 2, 5, 6, 4, 3] (by decide) (fun i => by
        fin_cases i <;> simp [Matrix.cons_val_zero]
        · exact e01
        · exact e12
        · exact h25
        · exact e56
        · exact a46.symm
        · exact e34.symm
        · exact a03.symm)
    have a13 : H.Adj (P0.f 1) (P0.f 3) := by
      by_contra hno
      exact deg3_has_nbr 1 {0, 2} (by decide) fun k hk => by
        fin_cases k
        · decide
        · exact absurd hk (H.loopless.irrefl _)
        · decide
        · exact absurd hk hno
        · exact absurd hk na14
        · exact absurd hk na15
        · exact absurd hk na16
    have a53 : H.Adj (P0.f 5) (P0.f 3) := by
      by_contra hno
      exact deg3_has_nbr 5 {4, 6} (by decide) fun k hk => by
        fin_cases k
        · exact absurd hk.symm na05
        · exact absurd hk.symm na15
        · exact absurd hk.symm na25
        · exact absurd hk hno
        · decide
        · exact absurd hk (H.loopless.irrefl _)
        · decide
    refine ⟨(P0.f 0).1, (P0.f 3).1, (P0.f 0).2, (P0.f 3).2, a03, ?_, fun v hv => ?_⟩
    · rw [← induce_deg_eq_inter_nc7]; exact hdeg0
    · obtain ⟨j, hj⟩ := hbij.2 ⟨v, hv⟩
      have hv_eq : v = (P0.f j).1 := congrArg Subtype.val hj.symm
      rw [hv_eq]
      fin_cases j
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl e01))
      · exact Or.inr (Or.inr (Or.inl a02))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr e34))
      · exact Or.inr (Or.inr (Or.inr a53.symm))
      · exact Or.inr (Or.inr (Or.inr a36))
  · -- Case 2: `A = {0, 1, 3}`, `M = {2, 4, 5}`: impossible (forces a 7-cycle).
    exfalso
    have a02 : H.Adj (P0.f 0) (P0.f 2) := hmemA 1 h1
    have a04 : H.Adj (P0.f 0) (P0.f 4) := hmemA 3 h3
    have a26 : H.Adj (P0.f 2) (P0.f 6) := hmemM 2 h2
    have a46 : H.Adj (P0.f 4) (P0.f 6) := hmemM 4 h4
    have na03 : ¬ H.Adj (P0.f 0) (P0.f 3) := hnotA 2 h2
    have na36 : ¬ H.Adj (P0.f 3) (P0.f 6) := hnotM 3 h3
    have na16 : ¬ H.Adj (P0.f 1) (P0.f 6) := hnotM 1 h1
    have na13 : ¬ H.Adj (P0.f 1) (P0.f 3) := fun h13 =>
      kill ![0, 1, 3, 2, 6, 5, 4] (by decide) (fun i => by
        fin_cases i <;> simp [Matrix.cons_val_zero]
        · exact e01
        · exact h13
        · exact e23.symm
        · exact a26
        · exact e56.symm
        · exact e45.symm
        · exact a04.symm)
    have a35 : H.Adj (P0.f 3) (P0.f 5) := by
      by_contra hno
      exact deg3_has_nbr 3 {2, 4} (by decide) fun k hk => by
        fin_cases k
        · exact absurd hk.symm na03
        · exact absurd hk.symm na13
        · decide
        · exact absurd hk (H.loopless.irrefl _)
        · decide
        · exact absurd hk hno
        · exact absurd hk na36
    have na14 : ¬ H.Adj (P0.f 1) (P0.f 4) := fun h14 =>
      kill ![0, 1, 4, 3, 5, 6, 2] (by decide) (fun i => by
        fin_cases i <;> simp [Matrix.cons_val_zero]
        · exact e01
        · exact h14
        · exact e34.symm
        · exact a35
        · exact e56
        · exact a26.symm
        · exact a02.symm)
    have na15 : ¬ H.Adj (P0.f 1) (P0.f 5) := fun h15 =>
      kill ![0, 1, 5, 6, 4, 3, 2] (by decide) (fun i => by
        fin_cases i <;> simp [Matrix.cons_val_zero]
        · exact e01
        · exact h15
        · exact e56
        · exact a46.symm
        · exact e34.symm
        · exact e23.symm
        · exact a02.symm)
    exact deg3_has_nbr 1 {0, 2} (by decide) fun k hk => by
      fin_cases k
      · decide
      · exact absurd hk (H.loopless.irrefl _)
      · decide
      · exact absurd hk na13
      · exact absurd hk na14
      · exact absurd hk na15
      · exact absurd hk na16
  · -- Case 3: `A = {0, 1, 4}`, `M = {2, 3, 5}`: impossible (forces a 7-cycle).
    exfalso
    have a02 : H.Adj (P0.f 0) (P0.f 2) := hmemA 1 h1
    have a05 : H.Adj (P0.f 0) (P0.f 5) := hmemA 4 h4
    have a26 : H.Adj (P0.f 2) (P0.f 6) := hmemM 2 h2
    have a36 : H.Adj (P0.f 3) (P0.f 6) := hmemM 3 h3
    have na04 : ¬ H.Adj (P0.f 0) (P0.f 4) := hnotA 3 h3
    have na46 : ¬ H.Adj (P0.f 4) (P0.f 6) := hnotM 4 h4
    have na16 : ¬ H.Adj (P0.f 1) (P0.f 6) := hnotM 1 h1
    have na14 : ¬ H.Adj (P0.f 1) (P0.f 4) := fun h14 =>
      kill ![0, 5, 6, 3, 4, 1, 2] (by decide) (fun i => by
        fin_cases i <;> simp [Matrix.cons_val_zero]
        · exact a05
        · exact e56
        · exact a36.symm
        · exact e34
        · exact h14.symm
        · exact e12
        · exact a02.symm)
    have a24 : H.Adj (P0.f 2) (P0.f 4) := by
      by_contra hno
      exact deg3_has_nbr 4 {3, 5} (by decide) fun k hk => by
        fin_cases k
        · exact absurd hk.symm na04
        · exact absurd hk.symm na14
        · exact absurd hk.symm hno
        · decide
        · exact absurd hk (H.loopless.irrefl _)
        · decide
        · exact absurd hk na46
    have na13 : ¬ H.Adj (P0.f 1) (P0.f 3) := fun h13 =>
      kill ![0, 1, 3, 4, 5, 6, 2] (by decide) (fun i => by
        fin_cases i <;> simp [Matrix.cons_val_zero]
        · exact e01
        · exact h13
        · exact e34
        · exact e45
        · exact e56
        · exact a26.symm
        · exact a02.symm)
    have na15 : ¬ H.Adj (P0.f 1) (P0.f 5) := fun h15 =>
      kill ![0, 1, 5, 6, 3, 4, 2] (by decide) (fun i => by
        fin_cases i <;> simp [Matrix.cons_val_zero]
        · exact e01
        · exact h15
        · exact e56
        · exact a36.symm
        · exact e34
        · exact a24.symm
        · exact a02.symm)
    exact deg3_has_nbr 1 {0, 2} (by decide) fun k hk => by
      fin_cases k
      · decide
      · exact absurd hk (H.loopless.irrefl _)
      · decide
      · exact absurd hk na13
      · exact absurd hk na14
      · exact absurd hk na15
      · exact absurd hk na16
  · -- Case 4: `A = {0, 2, 3}`, `M = {1, 4, 5}`: impossible (forces a 7-cycle).
    exfalso
    have a03 : H.Adj (P0.f 0) (P0.f 3) := hmemA 2 h2
    have a04 : H.Adj (P0.f 0) (P0.f 4) := hmemA 3 h3
    have a16 : H.Adj (P0.f 1) (P0.f 6) := hmemM 1 h1
    have na02 : ¬ H.Adj (P0.f 0) (P0.f 2) := hnotA 1 h1
    have na26 : ¬ H.Adj (P0.f 2) (P0.f 6) := hnotM 2 h2
    have na24 : ¬ H.Adj (P0.f 2) (P0.f 4) := fun h24 =>
      kill ![0, 3, 2, 4, 5, 6, 1] (by decide) (fun i => by
        fin_cases i <;> simp [Matrix.cons_val_zero]
        · exact a03
        · exact e23.symm
        · exact h24
        · exact e45
        · exact e56
        · exact a16.symm
        · exact e01.symm)
    have na25 : ¬ H.Adj (P0.f 2) (P0.f 5) := fun h25 =>
      kill ![0, 4, 3, 2, 5, 6, 1] (by decide) (fun i => by
        fin_cases i <;> simp [Matrix.cons_val_zero]
        · exact a04
        · exact e34.symm
        · exact e23.symm
        · exact h25
        · exact e56
        · exact a16.symm
        · exact e01.symm)
    exact deg3_has_nbr 2 {1, 3} (by decide) fun k hk => by
      fin_cases k
      · exact absurd hk.symm na02
      · decide
      · exact absurd hk (H.loopless.irrefl _)
      · decide
      · exact absurd hk na24
      · exact absurd hk na25
      · exact absurd hk na26
  · -- Case 5: `A = {0, 2, 4}`, `M = {1, 3, 5}`: `p0 ~ p1,p3,p5`, `p6 ~ p1,p3,p5`; `{p0, p1}` is a CDS!
    have a03 : H.Adj (P0.f 0) (P0.f 3) := hmemA 2 h2
    have a05 : H.Adj (P0.f 0) (P0.f 5) := hmemA 4 h4
    have a16 : H.Adj (P0.f 1) (P0.f 6) := hmemM 1 h1
    have na04 : ¬ H.Adj (P0.f 0) (P0.f 4) := hnotA 3 h3
    have na46 : ¬ H.Adj (P0.f 4) (P0.f 6) := hnotM 4 h4
    have na24 : ¬ H.Adj (P0.f 2) (P0.f 4) := fun h24 =>
      kill ![0, 1, 6, 5, 4, 2, 3] (by decide) (fun i => by
        fin_cases i <;> simp [Matrix.cons_val_zero]
        · exact e01
        · exact a16
        · exact e56.symm
        · exact e45.symm
        · exact h24.symm
        · exact e23
        · exact a03.symm)
    have a14 : H.Adj (P0.f 1) (P0.f 4) := by
      by_contra hno
      exact deg3_has_nbr 4 {3, 5} (by decide) fun k hk => by
        fin_cases k
        · exact absurd hk.symm na04
        · exact absurd hk.symm hno
        · exact absurd hk.symm na24
        · decide
        · exact absurd hk (H.loopless.irrefl _)
        · decide
        · exact absurd hk na46
    refine ⟨(P0.f 0).1, (P0.f 1).1, (P0.f 0).2, (P0.f 1).2, e01, ?_, fun v hv => ?_⟩
    · rw [← induce_deg_eq_inter_nc7]; exact hdeg0
    · obtain ⟨j, hj⟩ := hbij.2 ⟨v, hv⟩
      have hv_eq : v = (P0.f j).1 := congrArg Subtype.val hj.symm
      rw [hv_eq]
      fin_cases j
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr e12))
      · exact Or.inr (Or.inr (Or.inl a03))
      · exact Or.inr (Or.inr (Or.inr a14))
      · exact Or.inr (Or.inr (Or.inl a05))
      · exact Or.inr (Or.inr (Or.inr a16))
  · -- Case 6: `A = {0, 3, 4}`, `M = {1, 2, 5}`: impossible (forces a 7-cycle).
    exfalso
    have a04 : H.Adj (P0.f 0) (P0.f 4) := hmemA 3 h3
    have a05 : H.Adj (P0.f 0) (P0.f 5) := hmemA 4 h4
    have a26 : H.Adj (P0.f 2) (P0.f 6) := hmemM 2 h2
    have na03 : ¬ H.Adj (P0.f 0) (P0.f 3) := hnotA 2 h2
    have na36 : ¬ H.Adj (P0.f 3) (P0.f 6) := hnotM 3 h3
    have na13 : ¬ H.Adj (P0.f 1) (P0.f 3) := fun h13 =>
      kill ![0, 5, 6, 2, 1, 3, 4] (by decide) (fun i => by
        fin_cases i <;> simp [Matrix.cons_val_zero]
        · exact a05
        · exact e56
        · exact a26.symm
        · exact e12.symm
        · exact h13
        · exact e34
        · exact a04.symm)
    have na35 : ¬ H.Adj (P0.f 3) (P0.f 5) := fun h35 =>
      kill ![0, 4, 3, 5, 6, 2, 1] (by decide) (fun i => by
        fin_cases i <;> simp [Matrix.cons_val_zero]
        · exact a04
        · exact e34.symm
        · exact h35
        · exact e56
        · exact a26.symm
        · exact e12.symm
        · exact e01.symm)
    exact deg3_has_nbr 3 {2, 4} (by decide) fun k hk => by
      fin_cases k
      · exact absurd hk.symm na03
      · exact absurd hk.symm na13
      · decide
      · exact absurd hk (H.loopless.irrefl _)
      · decide
      · exact absurd hk na35
      · exact absurd hk na36

/-! ## Part 2 — Small CDS inside a `5`/`6`/`7`-fibre containing a prescribed anchor -/

/-- Any `δ ≥ 3` fibre `X` of size `5`, `6`, or `7` and prescribed `x0 ∈ X` has a connected
dominating set `DX ⊆ X` with `x0 ∈ DX` and `DX.card ≤ 2` (`|X| ≤ 6`) or `DX.card ≤ 3` (`|X| = 7`). -/
theorem nc7_cds_of_size567 (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) (hX5 : 5 ≤ X.card) (hX7 : X.card ≤ 7)
    (hdeg : ∀ v ∈ X, 3 ≤ (G.neighborFinset v ∩ X).card)
    (x0 : V) (hx0 : x0 ∈ X) :
    ∃ DX : Finset V, DX ⊆ X ∧ x0 ∈ DX ∧
      DX.card ≤ (if X.card ≤ 6 then 2 else 3) ∧
      IsConnectedSet G DX ∧
      ∀ v ∈ X, v ∈ DX ∨ ∃ d ∈ DX, G.Adj d v := by
  classical
  let Nx : Finset V := G.neighborFinset x0 ∩ X
  let Cov : Finset V := insert x0 Nx
  let Miss : Finset V := X \ Cov
  have hNx_sub : Nx ⊆ X := Finset.inter_subset_right
  have hx0_not_Nx : x0 ∉ Nx := fun h =>
    G.loopless.irrefl x0 ((G.mem_neighborFinset x0 x0).mp (Finset.mem_inter.mp h).1)
  have hCov_sub : Cov ⊆ X := Finset.insert_subset hx0 hNx_sub
  have hCov_card : Cov.card = Nx.card + 1 := Finset.card_insert_of_notMem hx0_not_Nx
  have hNx3 : 3 ≤ Nx.card := hdeg x0 hx0
  have hMiss_card : Miss.card = X.card - (Nx.card + 1) := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hCov_sub, hCov_card]
  have hMiss_le3 : Miss.card ≤ 3 := by omega
  have hconn_single : IsConnectedSet G {x0} :=
    ⟨⟨x0, Finset.mem_singleton_self x0⟩, fun a ha b hb => by
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
      exact ⟨SimpleGraph.Walk.nil, fun w hw => by simpa using hw⟩⟩
  -- Every `w ∈ Miss` has `N(w) ∩ X ⊆ Nx ∪ Miss.erase w`
  have hMiss_nbr_sub : ∀ w ∈ Miss, G.neighborFinset w ∩ X ⊆ Nx ∪ Miss.erase w := by
    intro w hw y hy
    obtain ⟨hwy, hyX⟩ := Finset.mem_inter.mp hy
    have hadj : G.Adj w y := (G.mem_neighborFinset w y).mp hwy
    have hyw : y ≠ w := fun h => G.loopless.irrefl w (h ▸ hadj)
    by_cases hyC : y ∈ Cov
    · rcases Finset.mem_insert.mp hyC with rfl | hyN
      · exfalso
        have hwx : w ∈ Nx := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj.symm,
          (Finset.mem_sdiff.mp hw).1⟩
        exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_insert_of_mem hwx)
      · exact Finset.mem_union_left _ hyN
    · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hyw, Finset.mem_sdiff.mpr ⟨hyX, hyC⟩⟩)
  have hMiss_has_Nx : ∀ w ∈ Miss, (G.neighborFinset w ∩ Nx).Nonempty := by
    intro w hw
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hsub : G.neighborFinset w ∩ X ⊆ Miss.erase w := by
      intro y hy
      rcases Finset.mem_union.mp (hMiss_nbr_sub w hw hy) with hyN | hyM
      · exfalso
        have : y ∈ G.neighborFinset w ∩ Nx := Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy).1, hyN⟩
        rw [hne] at this; exact Finset.notMem_empty y this
      · exact hyM
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hw] at h1
    have h2 := hdeg w (Finset.mem_sdiff.mp hw).1
    omega
  -- Helper: `{x0, x1}` for `x1 ∈ Nx` is connected and dominates `Cov`
  have hpair_ok : ∀ x1 ∈ Nx, {x0, x1} ⊆ X ∧ x0 ∈ ({x0, x1} : Finset V) ∧
      IsConnectedSet G ({x0, x1} : Finset V) ∧
      ∀ v ∈ Cov, v ∈ ({x0, x1} : Finset V) ∨ ∃ d ∈ ({x0, x1} : Finset V), G.Adj d v := by
    intro x1 hx1
    have hadj : G.Adj x1 x0 := ((G.mem_neighborFinset x0 x1).mp (Finset.mem_inter.mp hx1).1).symm
    have hsub : ({x0, x1} : Finset V) ⊆ X := by
      intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact hx0
      · rw [Finset.mem_singleton.mp hw']; exact hNx_sub hx1
    have hconn : IsConnectedSet G ({x0, x1} : Finset V) := by
      have heq : ({x0, x1} : Finset V) = insert x1 {x0} := Finset.pair_comm x0 x1
      rw [heq]
      exact isConnectedSet_insert_of_adj G hconn_single (Finset.mem_singleton_self x0) hadj
    refine ⟨hsub, Finset.mem_insert_self _ _, hconn, fun v hv => ?_⟩
    rcases Finset.mem_insert.mp hv with rfl | hvN
    · exact Or.inl (Finset.mem_insert_self _ _)
    · exact Or.inr ⟨x0, Finset.mem_insert_self _ _, (G.mem_neighborFinset x0 v).mp (Finset.mem_inter.mp hvN).1⟩
  -- Split on `Miss.card ∈ {0, 1, 2, 3}`
  by_cases hM0 : Miss.card = 0
  · refine ⟨{x0}, Finset.singleton_subset_iff.mpr hx0, Finset.mem_singleton_self x0,
      by split_ifs <;> simp, hconn_single, fun v hv => ?_⟩
    have hvC : v ∈ Cov := by
      by_contra hnot
      have : v ∈ Miss := Finset.mem_sdiff.mpr ⟨hv, hnot⟩
      have := Finset.card_pos.mpr ⟨v, this⟩; omega
    rcases Finset.mem_insert.mp hvC with rfl | hvN
    · exact Or.inl (Finset.mem_singleton_self _)
    · exact Or.inr ⟨x0, Finset.mem_singleton_self _, (G.mem_neighborFinset x0 v).mp (Finset.mem_inter.mp hvN).1⟩
  · by_cases hM1 : Miss.card = 1
    · obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hM1
      have hwM : w ∈ Miss := hw_eq ▸ Finset.mem_singleton_self w
      obtain ⟨x1, hx1⟩ := hMiss_has_Nx w hwM
      have hx1N : x1 ∈ Nx := (Finset.mem_inter.mp hx1).2
      have hwx1 : G.Adj w x1 := (G.mem_neighborFinset w x1).mp (Finset.mem_inter.mp hx1).1
      obtain ⟨hsub, hx0m, hconn, hcov⟩ := hpair_ok x1 hx1N
      refine ⟨{x0, x1}, hsub, hx0m, ?_, hconn, fun v hv => ?_⟩
      · have := Finset.card_le_two (a := x0) (b := x1); split_ifs <;> omega
      · by_cases hvC : v ∈ Cov
        · exact hcov v hvC
        · have hvM : v ∈ Miss := Finset.mem_sdiff.mpr ⟨hv, hvC⟩
          rw [hw_eq, Finset.mem_singleton] at hvM
          exact Or.inr ⟨x1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hvM ▸ hwx1.symm⟩
    · by_cases hM2 : Miss.card = 2
      · obtain ⟨w1, w2, hw12, hMeq⟩ := Finset.card_eq_two.mp hM2
        have hw1M : w1 ∈ Miss := hMeq ▸ Finset.mem_insert_self w1 {w2}
        have hw2M : w2 ∈ Miss := hMeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w2)
        by_cases hNx3eq : Nx.card = 3
        · -- Pigeonhole: `w1, w2` each have ≥ 2 neighbors in `Nx` (`|Nx| = 3`), so share `x1 ∈ Nx`.
          have hge2 : ∀ w ∈ Miss, 2 ≤ (G.neighborFinset w ∩ Nx).card := by
            intro w hw
            have hsub : G.neighborFinset w ∩ X ⊆ (G.neighborFinset w ∩ Nx) ∪ Miss.erase w := by
              intro y hy
              rcases Finset.mem_union.mp (hMiss_nbr_sub w hw hy) with hyN | hyM
              · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy).1, hyN⟩)
              · exact Finset.mem_union_right _ hyM
            have h1 := Finset.card_le_card hsub
            have h2 := Finset.card_union_le (G.neighborFinset w ∩ Nx) (Miss.erase w)
            rw [Finset.card_erase_of_mem hw, hM2] at h2
            have h3 := hdeg w (Finset.mem_sdiff.mp hw).1
            omega
          have hcom : ((G.neighborFinset w1 ∩ Nx) ∩ (G.neighborFinset w2 ∩ Nx)).Nonempty := by
            apply Finset.card_pos.mp
            have hu := Finset.card_union_add_card_inter (G.neighborFinset w1 ∩ Nx) (G.neighborFinset w2 ∩ Nx)
            have hsub : (G.neighborFinset w1 ∩ Nx) ∪ (G.neighborFinset w2 ∩ Nx) ⊆ Nx :=
              Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
            have hle := Finset.card_le_card hsub
            have ha := hge2 w1 hw1M; have hb := hge2 w2 hw2M
            omega
          obtain ⟨x1, hx1⟩ := hcom
          have hx1a := Finset.mem_inter.mp hx1
          have hx1N : x1 ∈ Nx := (Finset.mem_inter.mp hx1a.1).2
          have hw1x1 : G.Adj w1 x1 := (G.mem_neighborFinset w1 x1).mp (Finset.mem_inter.mp hx1a.1).1
          have hw2x1 : G.Adj w2 x1 := (G.mem_neighborFinset w2 x1).mp (Finset.mem_inter.mp hx1a.2).1
          obtain ⟨hsub, hx0m, hconn, hcov⟩ := hpair_ok x1 hx1N
          refine ⟨{x0, x1}, hsub, hx0m, ?_, hconn, fun v hv => ?_⟩
          · have := Finset.card_le_two (a := x0) (b := x1); split_ifs <;> omega
          · by_cases hvC : v ∈ Cov
            · exact hcov v hvC
            · have hvM : v ∈ Miss := Finset.mem_sdiff.mpr ⟨hv, hvC⟩
              rw [hMeq, Finset.mem_insert, Finset.mem_singleton] at hvM
              rcases hvM with rfl | rfl
              · exact Or.inr ⟨x1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hw1x1.symm⟩
              · exact Or.inr ⟨x1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hw2x1.symm⟩
        · -- `Nx.card ≥ 4` and `Miss.card = 2`, so `X.card = 7` and budget is `3`!
          have hX7eq : X.card = 7 := by omega
          obtain ⟨x1, hx1⟩ := hMiss_has_Nx w1 hw1M
          obtain ⟨x2, hx2⟩ := hMiss_has_Nx w2 hw2M
          have hx1N : x1 ∈ Nx := (Finset.mem_inter.mp hx1).2
          have hx2N : x2 ∈ Nx := (Finset.mem_inter.mp hx2).2
          have hw1x1 : G.Adj w1 x1 := (G.mem_neighborFinset w1 x1).mp (Finset.mem_inter.mp hx1).1
          have hw2x2 : G.Adj w2 x2 := (G.mem_neighborFinset w2 x2).mp (Finset.mem_inter.mp hx2).1
          obtain ⟨hsub1, hx0m1, hconn1, hcov1⟩ := hpair_ok x1 hx1N
          have hx2x0 : G.Adj x2 x0 := ((G.mem_neighborFinset x0 x2).mp (Finset.mem_inter.mp hx2N).1).symm
          let DX : Finset V := insert x2 {x0, x1}
          have hconn : IsConnectedSet G DX := isConnectedSet_insert_of_adj G hconn1 hx0m1 hx2x0
          refine ⟨DX, Finset.insert_subset (hNx_sub hx2N) hsub1, Finset.mem_insert_of_mem hx0m1, ?_,
            hconn, fun v hv => ?_⟩
          · rw [if_neg (by omega)]
            have h1 : DX.card ≤ ({x0, x1} : Finset V).card + 1 := Finset.card_insert_le _ _
            have h2 := Finset.card_le_two (a := x0) (b := x1)
            omega
          · by_cases hvC : v ∈ Cov
            · rcases hcov1 v hvC with h | ⟨d, hd, hadj⟩
              · exact Or.inl (Finset.mem_insert_of_mem h)
              · exact Or.inr ⟨d, Finset.mem_insert_of_mem hd, hadj⟩
            · have hvM : v ∈ Miss := Finset.mem_sdiff.mpr ⟨hv, hvC⟩
              rw [hMeq, Finset.mem_insert, Finset.mem_singleton] at hvM
              rcases hvM with rfl | rfl
              · exact Or.inr ⟨x1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hw1x1.symm⟩
              · exact Or.inr ⟨x2, Finset.mem_insert_self _ _, hw2x2.symm⟩
      · -- `Miss.card = 3`, so `X.card = 7` and `Nx.card = 3` (budget `3`).
        have hM3 : Miss.card = 3 := by omega
        have hX7eq : X.card = 7 := by omega
        have hNx3eq : Nx.card = 3 := by omega
        obtain ⟨w1, w2, w3, hw12, hw13, hw23, hMeq⟩ := Finset.card_eq_three.mp hM3
        have hw1M : w1 ∈ Miss := hMeq ▸ Finset.mem_insert_self _ _
        have hw2M : w2 ∈ Miss := hMeq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        have hw3M : w3 ∈ Miss := hMeq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        -- Helper: if some `x1 ∈ Nx` hits two of `w1, w2, w3`, pick `x2 ∈ Nx` hitting the third.
        have hfrom_hit2 : ∀ (a b c : V), ({a, b, c} : Finset V) = Miss →
            (∃ x1 ∈ Nx, G.Adj a x1 ∧ G.Adj b x1) →
            ∃ DX : Finset V, DX ⊆ X ∧ x0 ∈ DX ∧ DX.card ≤ (if X.card ≤ 6 then 2 else 3) ∧
              IsConnectedSet G DX ∧ ∀ v ∈ X, v ∈ DX ∨ ∃ d ∈ DX, G.Adj d v := by
          intro a b c habc ⟨x1, hx1N, hax1, hbx1⟩
          have hcM : c ∈ Miss := habc ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          obtain ⟨x2, hx2⟩ := hMiss_has_Nx c hcM
          have hx2N : x2 ∈ Nx := (Finset.mem_inter.mp hx2).2
          have hcx2 : G.Adj c x2 := (G.mem_neighborFinset c x2).mp (Finset.mem_inter.mp hx2).1
          obtain ⟨hsub1, hx0m1, hconn1, hcov1⟩ := hpair_ok x1 hx1N
          have hx2x0 : G.Adj x2 x0 := ((G.mem_neighborFinset x0 x2).mp (Finset.mem_inter.mp hx2N).1).symm
          let DX : Finset V := insert x2 {x0, x1}
          refine ⟨DX, Finset.insert_subset (hNx_sub hx2N) hsub1, Finset.mem_insert_of_mem hx0m1, ?_,
            isConnectedSet_insert_of_adj G hconn1 hx0m1 hx2x0, fun v hv => ?_⟩
          · rw [if_neg (by omega)]
            dsimp only [DX]
            have h1 := Finset.card_insert_le x2 ({x0, x1} : Finset V)
            have h2 := Finset.card_le_two (a := x0) (b := x1)
            omega
          · by_cases hvC : v ∈ Cov
            · rcases hcov1 v hvC with h | ⟨d, hd, hadj⟩
              · exact Or.inl (Finset.mem_insert_of_mem h)
              · exact Or.inr ⟨d, Finset.mem_insert_of_mem hd, hadj⟩
            · have hvM : v ∈ Miss := Finset.mem_sdiff.mpr ⟨hv, hvC⟩
              rw [← habc, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hvM
              rcases hvM with rfl | rfl | rfl
              · exact Or.inr ⟨x1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hax1.symm⟩
              · exact Or.inr ⟨x1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hbx1.symm⟩
              · exact Or.inr ⟨x2, Finset.mem_insert_self _ _, hcx2.symm⟩
        by_cases h12 : ∃ x1 ∈ Nx, G.Adj w1 x1 ∧ G.Adj w2 x1
        · exact hfrom_hit2 w1 w2 w3 hMeq.symm h12
        · by_cases h13 : ∃ x1 ∈ Nx, G.Adj w1 x1 ∧ G.Adj w3 x1
          · exact hfrom_hit2 w1 w3 w2 (by rw [hMeq]; ext t; simp [or_comm]) h13
          · by_cases h23 : ∃ x1 ∈ Nx, G.Adj w2 x1 ∧ G.Adj w3 x1
            · exact hfrom_hit2 w2 w3 w1 (by rw [hMeq]; ext t; simp [or_comm, or_left_comm]) h23
            · -- Pairwise disjoint `N(wi) ∩ Nx` inside `Nx` (`|Nx| = 3`), each nonempty ⇒ each has size 1!
              -- Hence `w1` is adjacent to BOTH `w2` and `w3`, so `{x0, x1, w1}` is a 3-vertex CDS!
              let N1 := G.neighborFinset w1 ∩ Nx
              let N2 := G.neighborFinset w2 ∩ Nx
              let N3 := G.neighborFinset w3 ∩ Nx
              have hd12 : Disjoint N1 N2 := Finset.disjoint_left.mpr fun x hx1 hx2 =>
                h12 ⟨x, (Finset.mem_inter.mp hx1).2,
                  (G.mem_neighborFinset w1 x).mp (Finset.mem_inter.mp hx1).1,
                  (G.mem_neighborFinset w2 x).mp (Finset.mem_inter.mp hx2).1⟩
              have hd13 : Disjoint N1 N3 := Finset.disjoint_left.mpr fun x hx1 hx3 =>
                h13 ⟨x, (Finset.mem_inter.mp hx1).2,
                  (G.mem_neighborFinset w1 x).mp (Finset.mem_inter.mp hx1).1,
                  (G.mem_neighborFinset w3 x).mp (Finset.mem_inter.mp hx3).1⟩
              have hd23 : Disjoint N2 N3 := Finset.disjoint_left.mpr fun x hx2 hx3 =>
                h23 ⟨x, (Finset.mem_inter.mp hx2).2,
                  (G.mem_neighborFinset w2 x).mp (Finset.mem_inter.mp hx2).1,
                  (G.mem_neighborFinset w3 x).mp (Finset.mem_inter.mp hx3).1⟩
              have hN1pos : 1 ≤ N1.card := Finset.card_pos.mpr (hMiss_has_Nx w1 hw1M)
              have hN2pos : 1 ≤ N2.card := Finset.card_pos.mpr (hMiss_has_Nx w2 hw2M)
              have hN3pos : 1 ≤ N3.card := Finset.card_pos.mpr (hMiss_has_Nx w3 hw3M)
              have hN123_le : N1.card + N2.card + N3.card ≤ 3 := by
                have hsub : N1 ∪ N2 ∪ N3 ⊆ Nx :=
                  Finset.union_subset (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
                    Finset.inter_subset_right
                have h1 := Finset.card_le_card hsub
                rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
                    Finset.card_union_of_disjoint hd12, hNx3eq] at h1
                exact h1
              have hN1eq : N1.card = 1 := by omega
              have hM1_eq : Miss.erase w1 = {w2, w3} := by
                rw [hMeq]; ext t; simp [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
                rintro (rfl | rfl)
                · exact hw12.symm
                · exact hw13.symm
              have hw1_sub : G.neighborFinset w1 ∩ X ⊆ N1 ∪ {w2, w3} := by
                intro y hy
                rcases Finset.mem_union.mp (hMiss_nbr_sub w1 hw1M hy) with hyN | hyM
                · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy).1, hyN⟩)
                · rw [hM1_eq] at hyM; exact Finset.mem_union_right _ hyM
              have hw1_w2 : G.Adj w1 w2 := by
                by_contra hno
                have hsub' : G.neighborFinset w1 ∩ X ⊆ N1 ∪ {w3} := fun y hy => by
                  rcases Finset.mem_union.mp (hw1_sub hy) with h | h
                  · exact Finset.mem_union_left _ h
                  · rcases Finset.mem_insert.mp h with hy2 | h'
                    · rw [hy2] at hy
                      exact absurd ((G.mem_neighborFinset w1 w2).mp (Finset.mem_inter.mp hy).1) hno
                    · exact Finset.mem_union_right _ h'
                have h1 := Finset.card_le_card hsub'
                have h2 := Finset.card_union_le N1 {w3}
                have h3 := hdeg w1 (Finset.mem_sdiff.mp hw1M).1
                rw [Finset.card_singleton, hN1eq] at h2; omega
              have hw1_w3 : G.Adj w1 w3 := by
                by_contra hno
                have hsub' : G.neighborFinset w1 ∩ X ⊆ N1 ∪ {w2} := fun y hy => by
                  rcases Finset.mem_union.mp (hw1_sub hy) with h | h
                  · exact Finset.mem_union_left _ h
                  · rcases Finset.mem_insert.mp h with rfl | h'
                    · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
                    · rw [Finset.mem_singleton.mp h'] at hy
                      exact absurd ((G.mem_neighborFinset w1 w3).mp (Finset.mem_inter.mp hy).1) hno
                have h1 := Finset.card_le_card hsub'
                have h2 := Finset.card_union_le N1 {w2}
                have h3 := hdeg w1 (Finset.mem_sdiff.mp hw1M).1
                rw [Finset.card_singleton, hN1eq] at h2; omega
              obtain ⟨x1, hx1⟩ := hMiss_has_Nx w1 hw1M
              have hx1N : x1 ∈ Nx := (Finset.mem_inter.mp hx1).2
              have hw1x1 : G.Adj w1 x1 := (G.mem_neighborFinset w1 x1).mp (Finset.mem_inter.mp hx1).1
              obtain ⟨hsub1, hx0m1, hconn1, hcov1⟩ := hpair_ok x1 hx1N
              let DX : Finset V := insert w1 {x0, x1}
              have hconn : IsConnectedSet G DX :=
                isConnectedSet_insert_of_adj G hconn1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hw1x1
              refine ⟨DX, Finset.insert_subset (Finset.mem_sdiff.mp hw1M).1 hsub1,
                Finset.mem_insert_of_mem hx0m1, ?_, hconn, fun v hv => ?_⟩
              · rw [if_neg (by omega)]
                dsimp only [DX]
                have h1 := Finset.card_insert_le w1 ({x0, x1} : Finset V)
                have h2 := Finset.card_le_two (a := x0) (b := x1)
                omega
              · by_cases hvC : v ∈ Cov
                · rcases hcov1 v hvC with h | ⟨d, hd, hadj⟩
                  · exact Or.inl (Finset.mem_insert_of_mem h)
                  · exact Or.inr ⟨d, Finset.mem_insert_of_mem hd, hadj⟩
                · have hvM : v ∈ Miss := Finset.mem_sdiff.mpr ⟨hv, hvC⟩
                  rw [hMeq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hvM
                  rcases hvM with rfl | rfl | rfl
                  · exact Or.inl (Finset.mem_insert_self _ _)
                  · exact Or.inr ⟨w1, Finset.mem_insert_self _ _, hw1_w2⟩
                  · exact Or.inr ⟨w1, Finset.mem_insert_self _ _, hw1_w3⟩

/-! ## Part 3 — Under `Ls G < 8`, every `7`-fibre in `{5,7},{6,7},{7,7}` is Hamiltonian -/

private lemma isDomSet_of_mem_or_adj (G : SimpleGraph V) [DecidableRel G.Adj] {D : Finset V}
    (h : ∀ v : V, v ∈ D ∨ ∃ d ∈ D, G.Adj d v) : IsDomSet G D := fun v => by
  rcases h v with hv | ⟨d, hd, hadj⟩
  · exact ⟨v, hv, Finset.mem_insert_self v _⟩
  · exact ⟨d, hd, Finset.mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hadj.symm)⟩

omit [Fintype V] in
private lemma exists_edge_leaving_finset (G : SimpleGraph V) (hConn : G.Connected)
    (L : Finset V) {a b : V} (ha : a ∈ L) (hb : b ∉ L) :
    ∃ x ∈ L, ∃ t ∉ L, G.Adj x t := by
  obtain ⟨Wwalk⟩ := hConn a b
  have aux : ∀ {u v : V} (W : G.Walk u v), u ∈ L → v ∉ L → ∃ x ∈ L, ∃ t ∉ L, G.Adj x t := by
    intro u v W
    induction W with
    | nil => intro hu hv; exact absurd hu hv
    | @cons u1 v1 w1 hadj rest ih =>
      intro hu1 hw1
      by_cases hv1 : v1 ∈ L
      · exact ih hv1 hw1
      · exact ⟨u1, hu1, v1, hv1, hadj⟩
  exact aux Wwalk ha hb

theorem nc7_hamCycle_of_hLs (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (u z : V) (huz : u ≠ z) (hnotuz : ¬ G.Adj u z)
    (X Y : Finset V)
    (hzX : z ∉ X) (huX : u ∉ X) (hzY : z ∉ Y) (huY : u ∉ Y)
    (_hdisj : Disjoint X Y)
    (hpart : ∀ w : V, w ≠ z → w ≠ u → w ∈ X ∨ w ∈ Y)
    (hnoXY : ∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y)
    (hcardV : X.card + Y.card + 2 = Fintype.card V)
    (hXlo : 5 ≤ X.card) (hXhi : X.card ≤ 7) (hY7 : Y.card = 7)
    (hXint : ∀ v ∈ X, 3 ≤ (G.neighborFinset v ∩ X).card)
    (hYint : ∀ v ∈ Y, 3 ≤ (G.neighborFinset v ∩ Y).card)
    (hYdeg4 : ∀ v ∈ Y, 4 ≤ G.degree v)
    (hLs : Ls G < 8) :
    Nonempty (CycleVec (G.induce (Y : Set V)) 7) := by
  classical
  by_contra hnocyc
  obtain ⟨a, b, haY, hbY, hab, hdega3, hdomY⟩ := nc7_noCycle_cds2 G Y hY7 hYint hnocyc
  -- `a` has degree ≥ 4 in `G` and degree 3 in `Y`, with no edges to `X`, so `a` is adjacent to `u` or `z`.
  have ha_pq : G.Adj a u ∨ G.Adj a z := by
    by_contra hno; push Not at hno
    have hsub : G.neighborFinset a ⊆ G.neighborFinset a ∩ Y := by
      intro w hw
      have haw : G.Adj a w := (G.mem_neighborFinset a w).mp hw
      refine Finset.mem_inter.mpr ⟨hw, ?_⟩
      have hwz : w ≠ z := fun h => hno.2 (h ▸ haw)
      have hwu : w ≠ u := fun h => hno.1 (h ▸ haw)
      rcases hpart w hwz hwu with hwX | hwY
      · exact absurd haw.symm (hnoXY w hwX a haY)
      · exact hwY
    have h1 := Finset.card_le_card hsub
    rw [G.card_neighborFinset_eq_degree] at h1
    have h2 := hYdeg4 a haY
    omega
  -- Symmetric core: given `p, q` with `{p, q} = {u, z}` and `G.Adj a p`, build a CDS of size `≤ n - 8`.
  have hcontra_pq : ∀ (p q : V), p ≠ q → ¬ G.Adj p q →
      (∀ w : V, w ≠ p → w ≠ q → w ∈ X ∨ w ∈ Y) →
      p ∉ X → q ∉ X → p ∉ Y → q ∉ Y → G.Adj a p → False := by
    intro p q hpq hnotpq hpart' hpX hqX hpY hqY hap
    have hbud : (if X.card ≤ 6 then 2 else 3) + 4 ≤ Fintype.card V - 8 := by
      split_ifs <;> omega
    have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
    have hYne : Y.Nonempty := Finset.card_pos.mp (by omega)
    by_cases hXp : ∃ x0 ∈ X, G.Adj p x0
    · obtain ⟨x0, hx0X, hpx0⟩ := hXp
      obtain ⟨DX, hDXsub, hx0DX, hDXcard, hDXconn, hDXdom⟩ :=
        nc7_cds_of_size567 G X hXlo hXhi hXint x0 hx0X
      let D0 : Finset V := insert b (insert a (insert p DX))
      have hD0_conn : IsConnectedSet G D0 := by
        have h1 : IsConnectedSet G (insert p DX) := isConnectedSet_insert_of_adj G hDXconn hx0DX hpx0
        have h2 : IsConnectedSet G (insert a (insert p DX)) :=
          isConnectedSet_insert_of_adj G h1 (Finset.mem_insert_self _ _) hap
        exact isConnectedSet_insert_of_adj G h2 (Finset.mem_insert_self _ _) hab.symm
      have hD0_dom_XYp : ∀ v : V, v ≠ q → v ∈ D0 ∨ ∃ d ∈ D0, G.Adj d v := by
        intro v hvq
        by_cases hvp : v = p
        · exact Or.inl (hvp ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
        · rcases hpart' v hvp hvq with hvX | hvY
          · rcases hDXdom v hvX with h | ⟨d, hd, hadj⟩
            · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))
            · exact Or.inr ⟨d, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hd)), hadj⟩
          · rcases hdomY v hvY with rfl | rfl | hav | hbv
            · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            · exact Or.inl (Finset.mem_insert_self _ _)
            · exact Or.inr ⟨a, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hav⟩
            · exact Or.inr ⟨b, Finset.mem_insert_self _ _, hbv⟩
      have hD0_card : D0.card ≤ DX.card + 3 := by
        dsimp only [D0]
        have h1 := Finset.card_insert_le b (insert a (insert p DX))
        have h2 := Finset.card_insert_le a (insert p DX)
        have h3 := Finset.card_insert_le p DX
        omega
      -- `q` has some neighbor `w ≠ q` (by connectivity of `G`).
      obtain ⟨w, hqw⟩ : ∃ w : V, G.Adj q w := by
        obtain ⟨Wwalk⟩ := hConn q p
        cases Wwalk with
        | nil => exact absurd rfl hpq.symm
        | @cons _ w' _ hadj _ => exact ⟨w', hadj⟩
      have hwq : w ≠ q := fun h => G.loopless.irrefl q (h ▸ hqw)
      rcases hD0_dom_XYp w hwq with hwD0 | ⟨d0, hd0, hd0w⟩
      · refine delZ_s4_cds_contra G hLs (by omega) D0 (by omega) hD0_conn
          (isDomSet_of_mem_or_adj G fun v => ?_)
        by_cases hvq : v = q
        · exact Or.inr ⟨w, hwD0, hvq ▸ hqw.symm⟩
        · exact hD0_dom_XYp v hvq
      · let D : Finset V := insert w D0
        have hD_conn : IsConnectedSet G D := isConnectedSet_insert_of_adj G hD0_conn hd0 hd0w.symm
        have hD_card : D.card ≤ DX.card + 4 := by
          dsimp only [D]; have := Finset.card_insert_le w D0; omega
        refine delZ_s4_cds_contra G hLs (by omega) D (by omega) hD_conn
          (isDomSet_of_mem_or_adj G fun v => ?_)
        by_cases hvq : v = q
        · exact Or.inr ⟨w, Finset.mem_insert_self _ _, hvq ▸ hqw.symm⟩
        · rcases hD0_dom_XYp v hvq with h | ⟨d, hd, hadj⟩
          · exact Or.inl (Finset.mem_insert_of_mem h)
          · exact Or.inr ⟨d, Finset.mem_insert_of_mem hd, hadj⟩
    · -- No `X–p` edge ⇒ `X` attaches to `q`, and `q` has a neighbor `yq ∈ Y`.
      push Not at hXp
      obtain ⟨x0, hx0X, hqx0⟩ : ∃ x0 ∈ X, G.Adj q x0 := by
        obtain ⟨x1, hx1X⟩ := hXne
        obtain ⟨x0, hx0X, t, htX, hx0t⟩ := exists_edge_leaving_finset G hConn X hx1X hpX
        have htp : t ≠ p := fun h => hXp x0 hx0X (h ▸ hx0t).symm
        have htq : t = q := by
          by_contra hne
          rcases hpart' t htp hne with htX' | htY
          · exact htX htX'
          · exact hnoXY x0 hx0X t htY hx0t
        exact ⟨x0, hx0X, (htq ▸ hx0t).symm⟩
      obtain ⟨yq, hyqY, hqyq⟩ : ∃ yq ∈ Y, G.Adj q yq := by
        let L : Finset V := insert q X
        have hqL : q ∈ L := Finset.mem_insert_self _ _
        have hpL : p ∉ L := by
          simp only [L, Finset.mem_insert, not_or]; exact ⟨hpq, hpX⟩
        obtain ⟨x, hxL, t, htL, hxt⟩ := exists_edge_leaving_finset G hConn L hqL hpL
        have htq : t ≠ q := fun h => htL (h ▸ Finset.mem_insert_self _ _)
        have htX : t ∉ X := fun h => htL (Finset.mem_insert_of_mem h)
        rcases Finset.mem_insert.mp hxL with rfl | hxX
        · have htp : t ≠ p := fun h => hnotpq (h ▸ hxt).symm
          rcases hpart' t htp htq with htX' | htY
          · exact absurd htX' htX
          · exact ⟨t, htY, hxt⟩
        · exfalso
          have htp : t ≠ p := fun h => hXp x hxX (h ▸ hxt).symm
          rcases hpart' t htp htq with htX' | htY
          · exact htX htX'
          · exact hnoXY x hxX t htY hxt
      obtain ⟨DX, hDXsub, hx0DX, hDXcard, hDXconn, hDXdom⟩ :=
        nc7_cds_of_size567 G X hXlo hXhi hXint x0 hx0X
      let D1 : Finset V := insert yq (insert q DX)
      have hD1_conn : IsConnectedSet G D1 :=
        isConnectedSet_insert_of_adj G
          (isConnectedSet_insert_of_adj G hDXconn hx0DX hqx0)
          (Finset.mem_insert_self _ _) hqyq.symm
      let D : Finset V := insert a (insert b D1)
      have hD_conn : IsConnectedSet G D := by
        rcases hdomY yq hyqY with rfl | rfl | hayq | hbyq
        · have h1 : IsConnectedSet G (insert b D1) :=
            isConnectedSet_insert_of_adj G hD1_conn (Finset.mem_insert_self _ _) hab.symm
          have heq : D = insert b D1 :=
            Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          rw [heq]; exact h1
        · have h1 : IsConnectedSet G (insert a D1) :=
            isConnectedSet_insert_of_adj G hD1_conn (Finset.mem_insert_self _ _) hab
          have heq : D = insert a D1 := by
            dsimp [D]; rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
          rw [heq]; exact h1
        · have h1 : IsConnectedSet G (insert a D1) :=
            isConnectedSet_insert_of_adj G hD1_conn (Finset.mem_insert_self _ _) hayq
          have h2 : IsConnectedSet G (insert b (insert a D1)) :=
            isConnectedSet_insert_of_adj G h1 (Finset.mem_insert_self _ _) hab.symm
          rwa [Finset.insert_comm b a D1] at h2
        · have h1 : IsConnectedSet G (insert b D1) :=
            isConnectedSet_insert_of_adj G hD1_conn (Finset.mem_insert_self _ _) hbyq
          exact isConnectedSet_insert_of_adj G h1 (Finset.mem_insert_self _ _) hab
      have hD_card : D.card ≤ DX.card + 4 := by
        dsimp only [D, D1]
        have h1 := Finset.card_insert_le a (insert b (insert yq (insert q DX)))
        have h2 := Finset.card_insert_le b (insert yq (insert q DX))
        have h3 := Finset.card_insert_le yq (insert q DX)
        have h4 := Finset.card_insert_le q DX
        omega
      refine delZ_s4_cds_contra G hLs (by omega) D (by omega) hD_conn
        (isDomSet_of_mem_or_adj G fun v => ?_)
      by_cases hvp : v = p
      · exact Or.inr ⟨a, Finset.mem_insert_self _ _, hvp ▸ hap⟩
      · by_cases hvq : v = q
        · rw [hvq]
          exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
        · rcases hpart' v hvp hvq with hvX | hvY
          · rcases hDXdom v hvX with h | ⟨d, hd, hadj⟩
            · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))))
            · exact Or.inr ⟨d, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hd))), hadj⟩
          · rcases hdomY v hvY with rfl | rfl | hav | hbv
            · exact Or.inl (Finset.mem_insert_self _ _)
            · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            · exact Or.inr ⟨a, Finset.mem_insert_self _ _, hav⟩
            · exact Or.inr ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hbv⟩
  rcases ha_pq with hau | haz
  · exact hcontra_pq u z huz hnotuz (fun w hwu hwz => hpart w hwz hwu) huX hzX huY hzY hau
  · exact hcontra_pq z u huz.symm (fun h => hnotuz h.symm) hpart hzX huX hzY huY haz

/-! ## Part 4 — `nc7_P7_ham`: mixed spanning path on a Hamiltonian `7`-fibre -/

private def nc7_hpath (G : SimpleGraph V) (C : Finset V) (a b : V) : Prop :=
  ∃ P : PathVec G 6, P.f 0 = a ∧ P.f (Fin.last 6) = b ∧ ∀ i, P.f i ∈ C

omit [Fintype V] [DecidableEq V] in
private lemma nc7_cadj (G : SimpleGraph V) (C : Finset V)
    (D : CycleVec (G.induce (C : Set V)) 7) (a b : Fin 7)
    (h : (a.1 + 1) % 7 = b.1) : G.Adj (D.f a).1 (D.f b).1 := by
  have hadj := D.adj a
  have hidx : (⟨(a.1 + 1) % 7, Nat.mod_lt _ (by norm_num)⟩ : Fin 7) = b := Fin.ext h
  rw [hidx] at hadj
  exact SimpleGraph.induce_adj.mp hadj

omit [Fintype V] [DecidableEq V] in
private lemma nc7_hpath_of_p (G : SimpleGraph V) (C : Finset V)
    (D : CycleVec (G.induce (C : Set V)) 7)
    (p : Fin 7 → Fin 7) (hp : Function.Injective p)
    (hadj : ∀ i : Fin 6, G.Adj (D.f (p i.castSucc)).1 (D.f (p i.succ)).1) :
    nc7_hpath G C (D.f (p 0)).1 (D.f (p 6)).1 :=
  ⟨⟨fun i => (D.f (p i)).1, fun _ _ h => hp (D.inj (Subtype.ext h)), hadj⟩, rfl,
    congrArg (fun k => (D.f (p k)).1) (Fin.ext rfl), fun i => (D.f (p i)).2⟩

private lemma nc7_deg4_has_two_chords (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hC7 : C.card = 7)
    (D : CycleVec (G.induce (C : Set V)) 7)
    (v : Fin 7) (hdeg4 : 4 ≤ (G.neighborFinset (D.f v).1 ∩ C).card)
    (F : Finset (Fin 7)) (hF : F.card ≤ 3)
    (hsub : ∀ k : Fin 7, G.Adj (D.f v).1 (D.f k).1 → k ∈ F) : False := by
  have hcardC : Fintype.card (C : Set V) = 7 := (Fintype.card_coe C).trans hC7
  have hbij : Function.Bijective D.f :=
    (Fintype.bijective_iff_injective_and_card D.f).mpr ⟨D.inj, by rw [Fintype.card_fin, hcardC]⟩
  have hsub' : G.neighborFinset (D.f v).1 ∩ C ⊆ F.image (fun k => (D.f k).1) := by
    intro y hy
    obtain ⟨hyN, hyC⟩ := Finset.mem_inter.mp hy
    obtain ⟨k, hk⟩ := hbij.2 ⟨y, hyC⟩
    have hy_eq : (D.f k).1 = y := congrArg Subtype.val hk
    refine Finset.mem_image.mpr ⟨k, hsub k ?_, hy_eq⟩
    rw [hy_eq]; exact (G.mem_neighborFinset _ _).mp hyN
  have h1 := Finset.card_le_card hsub'
  have hinj : Function.Injective (fun k : Fin 7 => (D.f k).1) := fun a b h => D.inj (Subtype.ext h)
  rw [Finset.card_image_of_injective _ hinj] at h1
  omega

/-- **Lemma A (`nc7_ham02`)**: On a `7`-cycle `D`, `deg_C(D.f 1) ≥ 4` alone yields a spanning
path of `C` from `D.f 0` to `D.f 2`. -/
private lemma nc7_ham02 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hC7 : C.card = 7)
    (D : CycleVec (G.induce (C : Set V)) 7)
    (hd1 : 4 ≤ (G.neighborFinset (D.f 1).1 ∩ C).card) :
    nc7_hpath G C (D.f 0).1 (D.f 2).1 := by
  by_cases h16 : G.Adj (D.f 1).1 (D.f 6).1
  · refine nc7_hpath_of_p G C D ![0, 1, 6, 5, 4, 3, 2] (by decide) (fun i => by
      fin_cases i <;> simp [Matrix.cons_val_zero]
      · exact nc7_cadj G C D 0 1 (by decide)
      · exact h16
      · exact (nc7_cadj G C D 5 6 (by decide)).symm
      · exact (nc7_cadj G C D 4 5 (by decide)).symm
      · exact (nc7_cadj G C D 3 4 (by decide)).symm
      · exact (nc7_cadj G C D 2 3 (by decide)).symm)
  · by_cases h13 : G.Adj (D.f 1).1 (D.f 3).1
    · refine nc7_hpath_of_p G C D ![0, 6, 5, 4, 3, 1, 2] (by decide) (fun i => by
        fin_cases i <;> simp [Matrix.cons_val_zero]
        · exact (nc7_cadj G C D 6 0 (by decide)).symm
        · exact (nc7_cadj G C D 5 6 (by decide)).symm
        · exact (nc7_cadj G C D 4 5 (by decide)).symm
        · exact (nc7_cadj G C D 3 4 (by decide)).symm
        · exact h13.symm
        · exact nc7_cadj G C D 1 2 (by decide))
    · have h14 : G.Adj (D.f 1).1 (D.f 4).1 := by
        by_contra hno
        exact nc7_deg4_has_two_chords G C hC7 D 1 hd1 {0, 2, 5} (by decide) fun k hk => by
          fin_cases k
          · decide
          · exact absurd hk (G.loopless.irrefl _)
          · decide
          · exact absurd hk h13
          · exact absurd hk hno
          · decide
          · exact absurd hk h16
      have h15 : G.Adj (D.f 1).1 (D.f 5).1 := by
        by_contra hno
        exact nc7_deg4_has_two_chords G C hC7 D 1 hd1 {0, 2, 4} (by decide) fun k hk => by
          fin_cases k
          · decide
          · exact absurd hk (G.loopless.irrefl _)
          · decide
          · exact absurd hk h13
          · decide
          · exact absurd hk hno
          · exact absurd hk h16
      refine nc7_hpath_of_p G C D ![0, 6, 5, 1, 4, 3, 2] (by decide) (fun i => by
        fin_cases i <;> simp [Matrix.cons_val_zero]
        · exact (nc7_cadj G C D 6 0 (by decide)).symm
        · exact (nc7_cadj G C D 5 6 (by decide)).symm
        · exact h15.symm
        · exact h14
        · exact (nc7_cadj G C D 3 4 (by decide)).symm
        · exact (nc7_cadj G C D 2 3 (by decide)).symm)

/-- **Lemma B (`nc7_ham03`)**: On a `7`-cycle `D`, `deg_C(1) ≥ 4`, `deg_C(2) ≥ 4`, and
`deg_C(4) ≥ 4 ∨ deg_C(6) ≥ 4` yield a spanning path of `C` from `D.f 0` to `D.f 3`. -/
private lemma nc7_ham03 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hC7 : C.card = 7)
    (D : CycleVec (G.induce (C : Set V)) 7)
    (hd1 : 4 ≤ (G.neighborFinset (D.f 1).1 ∩ C).card)
    (hd2 : 4 ≤ (G.neighborFinset (D.f 2).1 ∩ C).card)
    (hd46 : 4 ≤ (G.neighborFinset (D.f 4).1 ∩ C).card ∨
            4 ≤ (G.neighborFinset (D.f 6).1 ∩ C).card) :
    nc7_hpath G C (D.f 0).1 (D.f 3).1 := by
  by_cases h14 : G.Adj (D.f 1).1 (D.f 4).1
  · refine nc7_hpath_of_p G C D ![0, 6, 5, 4, 1, 2, 3] (by decide) (fun i => by
      fin_cases i <;> simp [Matrix.cons_val_zero]
      · exact (nc7_cadj G C D 6 0 (by decide)).symm
      · exact (nc7_cadj G C D 5 6 (by decide)).symm
      · exact (nc7_cadj G C D 4 5 (by decide)).symm
      · exact h14.symm
      · exact nc7_cadj G C D 1 2 (by decide)
      · exact nc7_cadj G C D 2 3 (by decide))
  · by_cases h26 : G.Adj (D.f 2).1 (D.f 6).1
    · refine nc7_hpath_of_p G C D ![0, 1, 2, 6, 5, 4, 3] (by decide) (fun i => by
        fin_cases i <;> simp [Matrix.cons_val_zero]
        · exact nc7_cadj G C D 0 1 (by decide)
        · exact nc7_cadj G C D 1 2 (by decide)
        · exact h26
        · exact (nc7_cadj G C D 5 6 (by decide)).symm
        · exact (nc7_cadj G C D 4 5 (by decide)).symm
        · exact (nc7_cadj G C D 3 4 (by decide)).symm)
    · by_cases h24 : G.Adj (D.f 2).1 (D.f 4).1
      · -- `1` has at least one chord in `{3, 5, 6}`
        by_cases h13 : G.Adj (D.f 1).1 (D.f 3).1
        · refine nc7_hpath_of_p G C D ![0, 6, 5, 4, 2, 1, 3] (by decide) (fun i => by
            fin_cases i <;> simp [Matrix.cons_val_zero]
            · exact (nc7_cadj G C D 6 0 (by decide)).symm
            · exact (nc7_cadj G C D 5 6 (by decide)).symm
            · exact (nc7_cadj G C D 4 5 (by decide)).symm
            · exact h24.symm
            · exact (nc7_cadj G C D 1 2 (by decide)).symm
            · exact h13)
        · by_cases h15 : G.Adj (D.f 1).1 (D.f 5).1
          · refine nc7_hpath_of_p G C D ![0, 6, 5, 1, 2, 4, 3] (by decide) (fun i => by
              fin_cases i <;> simp [Matrix.cons_val_zero]
              · exact (nc7_cadj G C D 6 0 (by decide)).symm
              · exact (nc7_cadj G C D 5 6 (by decide)).symm
              · exact h15.symm
              · exact nc7_cadj G C D 1 2 (by decide)
              · exact h24
              · exact (nc7_cadj G C D 3 4 (by decide)).symm)
          · have h16 : G.Adj (D.f 1).1 (D.f 6).1 := by
              by_contra hno
              exact nc7_deg4_has_two_chords G C hC7 D 1 hd1 {0, 2} (by decide) fun k hk => by
                fin_cases k
                · decide
                · exact absurd hk (G.loopless.irrefl _)
                · decide
                · exact absurd hk h13
                · exact absurd hk h14
                · exact absurd hk h15
                · exact absurd hk hno
            refine nc7_hpath_of_p G C D ![0, 1, 6, 5, 4, 2, 3] (by decide) (fun i => by
              fin_cases i <;> simp [Matrix.cons_val_zero]
              · exact nc7_cadj G C D 0 1 (by decide)
              · exact h16
              · exact (nc7_cadj G C D 5 6 (by decide)).symm
              · exact (nc7_cadj G C D 4 5 (by decide)).symm
              · exact h24.symm
              · exact nc7_cadj G C D 2 3 (by decide))
      · -- `2 ≁ 4, 2 ≁ 6` and `deg(2) ≥ 4` forces `2 ~ 0` and `2 ~ 5`
        have h02 : G.Adj (D.f 0).1 (D.f 2).1 := by
          by_contra hno
          exact nc7_deg4_has_two_chords G C hC7 D 2 hd2 {1, 3, 5} (by decide) fun k hk => by
            fin_cases k
            · exact absurd hk.symm hno
            · decide
            · exact absurd hk (G.loopless.irrefl _)
            · decide
            · exact absurd hk h24
            · decide
            · exact absurd hk h26
        by_cases h16 : G.Adj (D.f 1).1 (D.f 6).1
        · refine nc7_hpath_of_p G C D ![0, 2, 1, 6, 5, 4, 3] (by decide) (fun i => by
            fin_cases i <;> simp [Matrix.cons_val_zero]
            · exact h02
            · exact (nc7_cadj G C D 1 2 (by decide)).symm
            · exact h16
            · exact (nc7_cadj G C D 5 6 (by decide)).symm
            · exact (nc7_cadj G C D 4 5 (by decide)).symm
            · exact (nc7_cadj G C D 3 4 (by decide)).symm)
        · -- `1 ≁ 4, 1 ≁ 6` and `deg(1) ≥ 4` forces `1 ~ 5`
          have h15 : G.Adj (D.f 1).1 (D.f 5).1 := by
            by_contra hno
            exact nc7_deg4_has_two_chords G C hC7 D 1 hd1 {0, 2, 3} (by decide) fun k hk => by
              fin_cases k
              · decide
              · exact absurd hk (G.loopless.irrefl _)
              · decide
              · decide
              · exact absurd hk h14
              · exact absurd hk hno
              · exact absurd hk h16
          by_cases h46 : G.Adj (D.f 4).1 (D.f 6).1
          · refine nc7_hpath_of_p G C D ![0, 6, 4, 5, 1, 2, 3] (by decide) (fun i => by
              fin_cases i <;> simp [Matrix.cons_val_zero]
              · exact (nc7_cadj G C D 6 0 (by decide)).symm
              · exact h46.symm
              · exact nc7_cadj G C D 4 5 (by decide)
              · exact h15.symm
              · exact nc7_cadj G C D 1 2 (by decide)
              · exact nc7_cadj G C D 2 3 (by decide))
          · exfalso
            rcases hd46 with hd4 | hd6
            · exact nc7_deg4_has_two_chords G C hC7 D 4 hd4 {0, 3, 5} (by decide) fun k hk => by
                fin_cases k
                · decide
                · exact absurd hk.symm h14
                · exact absurd hk.symm h24
                · decide
                · exact absurd hk (G.loopless.irrefl _)
                · decide
                · exact absurd hk h46
            · exact nc7_deg4_has_two_chords G C hC7 D 6 hd6 {0, 3, 5} (by decide) fun k hk => by
                fin_cases k
                · decide
                · exact absurd hk.symm h16
                · exact absurd hk.symm h26
                · decide
                · exact absurd hk.symm h46
                · decide
                · exact absurd hk (G.loopless.irrefl _)

/-- **`P7_ham`**: Any Hamiltonian `7`-vertex fibre `C` with disjoint nonempty `Au, Az ⊆ C`
such that every non-anchor has internal degree `≥ 4` admits a spanning path from `Az` to `Au`. -/
theorem nc7_P7_ham (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hC7 : C.card = 7)
    (Cyc : CycleVec (G.induce (C : Set V)) 7)
    (Au Az : Finset V) (hAuC : Au ⊆ C) (hAzC : Az ⊆ C)
    (hdj : Disjoint Au Az) (hAune : Au.Nonempty) (hAzne : Az.Nonempty)
    (hsum : ∀ v ∈ C, 4 ≤ (G.neighborFinset v ∩ C).card
        + (if v ∈ Au then 1 else 0) + (if v ∈ Az then 1 else 0)) :
    ∃ xz ∈ Az, ∃ xu ∈ Au, ∃ P : PathVec G 6,
      P.f 0 = xz ∧ P.f (Fin.last 6) = xu ∧ ∀ i, P.f i ∈ C := by
  classical
  have hdeg4 : ∀ v ∈ C, v ∉ Au → v ∉ Az → 4 ≤ (G.neighborFinset v ∩ C).card := by
    intro v hv h1 h2
    have h := hsum v hv
    rw [if_neg h1, if_neg h2] at h; omega
  have hcardC : Fintype.card (C : Set V) = 7 := (Fintype.card_coe C).trans hC7
  -- Distance-1 pair on any 7-cycle `D` gives a spanning path directly.
  have hfrom_dist1 : ∀ (D : CycleVec (G.induce (C : Set V)) 7),
      (D.f 0).1 ∈ Az → (D.f 1).1 ∈ Au →
      ∃ xz ∈ Az, ∃ xu ∈ Au, ∃ P : PathVec G 6,
        P.f 0 = xz ∧ P.f (Fin.last 6) = xu ∧ ∀ i, P.f i ∈ C := by
    intro D h0 h1
    have hp : nc7_hpath G C (D.f 0).1 (D.f 1).1 :=
      nc7_hpath_of_p G C D ![0, 6, 5, 4, 3, 2, 1] (by decide) (fun i => by
        fin_cases i <;> simp [Matrix.cons_val_zero]
        · exact (nc7_cadj G C D 6 0 (by decide)).symm
        · exact (nc7_cadj G C D 5 6 (by decide)).symm
        · exact (nc7_cadj G C D 4 5 (by decide)).symm
        · exact (nc7_cadj G C D 3 4 (by decide)).symm
        · exact (nc7_cadj G C D 2 3 (by decide)).symm
        · exact (nc7_cadj G C D 1 2 (by decide)).symm)
    obtain ⟨P, hP0, hPl, hPm⟩ := hp
    exact ⟨(D.f 0).1, h0, (D.f 1).1, h1, P, hP0, hPl, hPm⟩
  -- Check distance 1 along `Cyc` (forward or backward)
  by_cases hd1 : ∃ i : Fin 7, ((Cyc.f i).1 ∈ Az ∧ (Cyc.f (nextIdx i)).1 ∈ Au) ∨
      ((Cyc.f i).1 ∈ Au ∧ (Cyc.f (nextIdx i)).1 ∈ Az)
  · rcases hd1 with ⟨i, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩
    · let D := Cyc.rotate i
      have hD0 : (D.f 0).1 = (Cyc.f i).1 := by
        dsimp [D, CycleVec.rotate]; congr 2; apply Fin.ext; simp [Nat.mod_eq_of_lt i.2]
      have hD1 : (D.f 1).1 = (Cyc.f (nextIdx i)).1 := rfl
      exact hfrom_dist1 D (hD0.symm ▸ h0) (hD1.symm ▸ h1)
    · let D := Cyc.reverse.rotate (revIdx (nextIdx i))
      have hD0 : (D.f 0).1 = (Cyc.f (nextIdx i)).1 := by
        dsimp [D, CycleVec.rotate, CycleVec.reverse]; congr 2
        have hmod : (⟨(revIdx (nextIdx i)).1 % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = revIdx (nextIdx i) :=
          Fin.ext (Nat.mod_eq_of_lt (revIdx (nextIdx i)).2)
        rw [hmod, revIdx_involutive]
      have hD1 : (D.f 1).1 = (Cyc.f i).1 := by
        dsimp [D, CycleVec.rotate, CycleVec.reverse]; congr 2
        have hstep : (⟨((revIdx (nextIdx i)).1 + 1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) =
            nextIdx (revIdx (nextIdx i)) := rfl
        rw [hstep, revIdx_nextIdx (by norm_num), revIdx_involutive, prevIdx_nextIdx (by norm_num)]
      exact hfrom_dist1 D (hD0.symm ▸ h1) (hD1.symm ▸ h0)
  · push Not at hd1
    -- Helper: no distance-1 pair on any rotation/reversal of `Cyc`
    have hno1_any : ∀ (D : CycleVec (G.induce (C : Set V)) 7),
        (∀ k : Fin 7, ((D.f k).1 ∈ Az → (D.f (nextIdx k)).1 ∉ Au) ∧
                      ((D.f k).1 ∈ Au → (D.f (nextIdx k)).1 ∉ Az)) →
        ∀ k : Fin 7, ((D.f k).1 ∈ Az → (D.f (prevIdx k)).1 ∉ Au) ∧
                      ((D.f k).1 ∈ Au → (D.f (prevIdx k)).1 ∉ Az) := by
      intro D hD k
      have h := hD (prevIdx k)
      rw [nextIdx_prevIdx (by norm_num)] at h
      exact ⟨fun hk hp => h.2 hp hk, fun hk hp => h.1 hp hk⟩
    have hno1_rot : ∀ (r : Fin 7) (k : Fin 7),
        (((Cyc.rotate r).f k).1 ∈ Az → ((Cyc.rotate r).f (nextIdx k)).1 ∉ Au) ∧
        (((Cyc.rotate r).f k).1 ∈ Au → ((Cyc.rotate r).f (nextIdx k)).1 ∉ Az) := by
      intro r k
      let j : Fin 7 := ⟨(r.1 + k.1) % 7, Nat.mod_lt _ (by omega)⟩
      have h1 : (Cyc.rotate r).f k = Cyc.f j := rfl
      have h2 : (Cyc.rotate r).f (nextIdx k) = Cyc.f (nextIdx j) := by
        dsimp [CycleVec.rotate, nextIdx, j]; congr 1; apply Fin.ext; dsimp
        rw [Nat.add_mod r.1 ((k.1 + 1) % 7) 7, Nat.mod_mod, ← Nat.add_mod,
            Nat.add_mod ((r.1 + k.1) % 7) 1 7, Nat.mod_mod, ← Nat.add_mod,
            show r.1 + (k.1 + 1) = r.1 + k.1 + 1 by omega]
      rw [h1, h2]; exact hd1 j
    have hno1_rev : ∀ (r : Fin 7) (k : Fin 7),
        (((Cyc.reverse.rotate r).f k).1 ∈ Az → ((Cyc.reverse.rotate r).f (nextIdx k)).1 ∉ Au) ∧
        (((Cyc.reverse.rotate r).f k).1 ∈ Au → ((Cyc.reverse.rotate r).f (nextIdx k)).1 ∉ Az) := by
      intro r k
      let j0 : Fin 7 := ⟨(r.1 + k.1) % 7, Nat.mod_lt _ (by omega)⟩
      have h1 : (Cyc.reverse.rotate r).f k = Cyc.f (revIdx j0) := rfl
      have h2 : (Cyc.reverse.rotate r).f (nextIdx k) = Cyc.f (prevIdx (revIdx j0)) := by
        dsimp [CycleVec.rotate, CycleVec.reverse, nextIdx, j0]
        have hstep : (⟨(r.1 + (k.1 + 1) % 7) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) =
            nextIdx ⟨(r.1 + k.1) % 7, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; dsimp [nextIdx]
          rw [Nat.add_mod r.1 ((k.1 + 1) % 7) 7, Nat.mod_mod, ← Nat.add_mod,
              Nat.add_mod ((r.1 + k.1) % 7) 1 7, Nat.mod_mod, ← Nat.add_mod,
              show r.1 + (k.1 + 1) = r.1 + k.1 + 1 by omega]
        rw [hstep, revIdx_nextIdx (by norm_num)]
      rw [h1, h2]
      exact hno1_any Cyc hd1 (revIdx j0)
    -- Helper: distance-2 pair on any `D` (with no dist-1 pair) gives a spanning path via `nc7_ham02`!
    have hfrom_dist2 : ∀ (D : CycleVec (G.induce (C : Set V)) 7),
        (∀ k : Fin 7, ((D.f k).1 ∈ Az → (D.f (nextIdx k)).1 ∉ Au) ∧
                      ((D.f k).1 ∈ Au → (D.f (nextIdx k)).1 ∉ Az)) →
        (D.f 0).1 ∈ Az → (D.f 2).1 ∈ Au →
        ∃ xz ∈ Az, ∃ xu ∈ Au, ∃ P : PathVec G 6,
          P.f 0 = xz ∧ P.f (Fin.last 6) = xu ∧ ∀ i, P.f i ∈ C := by
      intro D hno1D h0 h2
      have h1notAu : (D.f 1).1 ∉ Au := (hno1D 0).1 h0
      have h1notAz : (D.f 1).1 ∉ Az := (hno1_any D hno1D 2).2 h2
      have h1deg4 : 4 ≤ (G.neighborFinset (D.f 1).1 ∩ C).card :=
        hdeg4 (D.f 1).1 (D.f 1).2 h1notAu h1notAz
      obtain ⟨P, hP0, hPl, hPm⟩ := nc7_ham02 G C hC7 D h1deg4
      exact ⟨(D.f 0).1, h0, (D.f 2).1, h2, P, hP0, hPl, hPm⟩
    -- Check distance 2 along `Cyc` (forward or backward)
    by_cases hd2 : ∃ i : Fin 7, ((Cyc.f i).1 ∈ Az ∧ (Cyc.f (nextIdx (nextIdx i))).1 ∈ Au) ∨
        ((Cyc.f i).1 ∈ Au ∧ (Cyc.f (nextIdx (nextIdx i))).1 ∈ Az)
    · rcases hd2 with ⟨i, ⟨h0, h2⟩ | ⟨h0, h2⟩⟩
      · let D := Cyc.rotate i
        have hD0 : (D.f 0).1 = (Cyc.f i).1 := by
          dsimp [D, CycleVec.rotate]; congr 2; apply Fin.ext; simp [Nat.mod_eq_of_lt i.2]
        have hD2 : (D.f 2).1 = (Cyc.f (nextIdx (nextIdx i))).1 := by
          dsimp [D, CycleVec.rotate, nextIdx]; congr 2; apply Fin.ext; dsimp
          rw [Nat.add_mod ((i.1 + 1) % 7) 1 7, Nat.mod_mod, ← Nat.add_mod]
        exact hfrom_dist2 D (hno1_rot i) (hD0.symm ▸ h0) (hD2.symm ▸ h2)
      · let r := revIdx (nextIdx (nextIdx i))
        let D := Cyc.reverse.rotate r
        have hD0 : (D.f 0).1 = (Cyc.f (nextIdx (nextIdx i))).1 := by
          dsimp [D, CycleVec.rotate, CycleVec.reverse, r]; congr 2
          have hmod : (⟨(revIdx (nextIdx (nextIdx i))).1 % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) =
              revIdx (nextIdx (nextIdx i)) := Fin.ext (Nat.mod_eq_of_lt (revIdx (nextIdx (nextIdx i))).2)
          rw [hmod, revIdx_involutive]
        have hD2 : (D.f 2).1 = (Cyc.f i).1 := by
          dsimp [D, CycleVec.rotate, CycleVec.reverse, r]; congr 2
          have hstep : (⟨((revIdx (nextIdx (nextIdx i))).1 + 2) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) =
              nextIdx (nextIdx (revIdx (nextIdx (nextIdx i)))) := by
            apply Fin.ext; dsimp [nextIdx]; omega
          rw [hstep, revIdx_nextIdx (by norm_num), revIdx_nextIdx (by norm_num),
              revIdx_involutive, prevIdx_nextIdx (by norm_num), prevIdx_nextIdx (by norm_num)]
        exact hfrom_dist2 D (hno1_rev r) (hD0.symm ▸ h2) (hD2.symm ▸ h0)
    · -- No distance-1 and no distance-2 pair ⇒ every `(xz, xu)` is at distance 3!
      push Not at hd2
      have hbij : Function.Bijective Cyc.f :=
        (Fintype.bijective_iff_injective_and_card Cyc.f).mpr ⟨Cyc.inj, by rw [Fintype.card_fin, hcardC]⟩
      obtain ⟨xz, hxz⟩ := hAzne
      obtain ⟨xu, hxu⟩ := hAune
      obtain ⟨iz, hiz⟩ := hbij.2 ⟨xz, hAzC hxz⟩
      obtain ⟨iu, hiu⟩ := hbij.2 ⟨xu, hAuC hxu⟩
      have hiz' : (Cyc.f iz).1 ∈ Az := (congrArg Subtype.val hiz).symm ▸ hxz
      have hiu' : (Cyc.f iu).1 ∈ Au := (congrArg Subtype.val hiu).symm ▸ hxu
      have hne_iziu : iz ≠ iu := fun h =>
        Finset.disjoint_left.mp hdj hiu' (h ▸ hiz')
      let gap : ℕ := (iu.1 + 7 - iz.1) % 7
      have hgap_ne0 : gap ≠ 0 := by
        intro h0
        have hi1 := iz.2; have hi2 := iu.2
        by_cases hle : iz.1 ≤ iu.1
        · have : (iu.1 + 7 - iz.1) % 7 = iu.1 - iz.1 := by
            rw [show iu.1 + 7 - iz.1 = (iu.1 - iz.1) + 7 by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
          exact hne_iziu (Fin.ext (by omega))
        · have : (iu.1 + 7 - iz.1) % 7 = iu.1 + 7 - iz.1 := Nat.mod_eq_of_lt (by omega)
          omega
      have hrot_iu : (Cyc.rotate iz).f ⟨gap, Nat.mod_lt _ (by omega)⟩ = Cyc.f iu := by
        dsimp [CycleVec.rotate, gap]; congr 1; apply Fin.ext; dsimp
        rw [Nat.add_mod iz.1 ((iu.1 + 7 - iz.1) % 7) 7, Nat.mod_mod, ← Nat.add_mod,
            show iz.1 + (iu.1 + 7 - iz.1) = iu.1 + 7 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt iu.2]
      have hrot_0 : (Cyc.rotate iz).f 0 = Cyc.f iz := by
        dsimp [CycleVec.rotate]; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt iz.2]
      have hno2_rot : ∀ (r : Fin 7) (k : Fin 7),
          (((Cyc.rotate r).f k).1 ∈ Az → ((Cyc.rotate r).f (nextIdx (nextIdx k))).1 ∉ Au) ∧
          (((Cyc.rotate r).f k).1 ∈ Au → ((Cyc.rotate r).f (nextIdx (nextIdx k))).1 ∉ Az) := by
        intro r k
        let j : Fin 7 := ⟨(r.1 + k.1) % 7, Nat.mod_lt _ (by omega)⟩
        have h1 : (Cyc.rotate r).f k = Cyc.f j := rfl
        have h2 : (Cyc.rotate r).f (nextIdx (nextIdx k)) = Cyc.f (nextIdx (nextIdx j)) := by
          dsimp [CycleVec.rotate, nextIdx, j]; congr 1; apply Fin.ext; dsimp; omega
        rw [h1, h2]; exact hd2 j
      have hno2_rev : ∀ (r : Fin 7) (k : Fin 7),
          (((Cyc.reverse.rotate r).f k).1 ∈ Az → ((Cyc.reverse.rotate r).f (nextIdx (nextIdx k))).1 ∉ Au) ∧
          (((Cyc.reverse.rotate r).f k).1 ∈ Au → ((Cyc.reverse.rotate r).f (nextIdx (nextIdx k))).1 ∉ Az) := by
        intro r k
        let j0 : Fin 7 := ⟨(r.1 + k.1) % 7, Nat.mod_lt _ (by omega)⟩
        have h1 : (Cyc.reverse.rotate r).f k = Cyc.f (revIdx j0) := rfl
        have h2 : (Cyc.reverse.rotate r).f (nextIdx (nextIdx k)) = Cyc.f (prevIdx (prevIdx (revIdx j0))) := by
          dsimp [CycleVec.rotate, CycleVec.reverse, nextIdx, j0]
          have hstep : (⟨(r.1 + ((k.1 + 1) % 7 + 1) % 7) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) =
              nextIdx (nextIdx ⟨(r.1 + k.1) % 7, Nat.mod_lt _ (by omega)⟩) := by
            apply Fin.ext; dsimp [nextIdx]; omega
          rw [hstep, revIdx_nextIdx (by norm_num), revIdx_nextIdx (by norm_num)]
        rw [h1, h2]
        have h := hd2 (prevIdx (prevIdx (revIdx j0)))
        rw [nextIdx_prevIdx (by norm_num), nextIdx_prevIdx (by norm_num)] at h
        exact ⟨fun ha hb => h.2 hb ha, fun ha hb => h.1 hb ha⟩
      -- Helper: on any `D` with no dist-1/dist-2 pairs, `D.f 0 ∈ Az` and `D.f 3 ∈ Au` closes via `nc7_ham03`!
      have hfrom_dist3 : ∀ (D : CycleVec (G.induce (C : Set V)) 7),
          (∀ k : Fin 7, ((D.f k).1 ∈ Az → (D.f (nextIdx k)).1 ∉ Au) ∧
                        ((D.f k).1 ∈ Au → (D.f (nextIdx k)).1 ∉ Az)) →
          (∀ k : Fin 7, ((D.f k).1 ∈ Az → (D.f (nextIdx (nextIdx k))).1 ∉ Au) ∧
                        ((D.f k).1 ∈ Au → (D.f (nextIdx (nextIdx k))).1 ∉ Az)) →
          (D.f 0).1 ∈ Az → (D.f 3).1 ∈ Au →
          ∃ xz ∈ Az, ∃ xu ∈ Au, ∃ P : PathVec G 6,
            P.f 0 = xz ∧ P.f (Fin.last 6) = xu ∧ ∀ i, P.f i ∈ C := by
        intro D hno1D hno2D h0 h3
        have h1notAu : (D.f 1).1 ∉ Au := (hno1D 0).1 h0
        have h1notAz : (D.f 1).1 ∉ Az := fun h1 => (hno2D 1).1 h1 h3
        have h2notAu : (D.f 2).1 ∉ Au := (hno2D 0).1 h0
        have h2notAz : (D.f 2).1 ∉ Az := (hno1D 2).1 |> fun h => fun h2 => h h2 h3
        have hd1' : 4 ≤ (G.neighborFinset (D.f 1).1 ∩ C).card := hdeg4 _ (D.f 1).2 h1notAu h1notAz
        have hd2' : 4 ≤ (G.neighborFinset (D.f 2).1 ∩ C).card := hdeg4 _ (D.f 2).2 h2notAu h2notAz
        have hd46 : 4 ≤ (G.neighborFinset (D.f 4).1 ∩ C).card ∨
            4 ≤ (G.neighborFinset (D.f 6).1 ∩ C).card := by
          by_cases h4Au : (D.f 4).1 ∈ Au
          · right
            have h6notAu : (D.f 6).1 ∉ Au := (hno1_any D hno1D 0).1 h0
            have h6notAz : (D.f 6).1 ∉ Az := fun h6 => (hno2D 4).2 h4Au h6
            exact hdeg4 _ (D.f 6).2 h6notAu h6notAz
          · left
            have h4notAz : (D.f 4).1 ∉ Az := (hno1D 3).2 h3
            exact hdeg4 _ (D.f 4).2 h4Au h4notAz
        obtain ⟨P, hP0, hPl, hPm⟩ := nc7_ham03 G C hC7 D hd1' hd2' hd46
        exact ⟨(D.f 0).1, h0, (D.f 3).1, h3, P, hP0, hPl, hPm⟩
      -- Since `gap ∈ {1,2,3,4,5,6}` and `gap ≠ 1, 2, 5, 6` (by `hd1, hd2`), `gap = 3 ∨ gap = 4`!
      have hgap34 : gap = 3 ∨ gap = 4 := by
        have hlt : gap < 7 := Nat.mod_lt _ (by omega)
        have hne1 : gap ≠ 1 := fun h => by
          have : (Cyc.rotate iz).f 1 = Cyc.f iu := by convert hrot_iu using 2; exact Fin.ext h.symm
          exact (hno1_rot iz 0).1 (hrot_0.symm ▸ hiz') (this.symm ▸ hiu')
        have hne2 : gap ≠ 2 := fun h => by
          have : (Cyc.rotate iz).f 2 = Cyc.f iu := by convert hrot_iu using 2; exact Fin.ext h.symm
          exact (hno2_rot iz 0).1 (hrot_0.symm ▸ hiz') (this.symm ▸ hiu')
        have hne5 : gap ≠ 5 := fun h => by
          have : (Cyc.rotate iz).f 5 = Cyc.f iu := by convert hrot_iu using 2; exact Fin.ext h.symm
          exact (hno2_rot iz 5).2 (this.symm ▸ hiu') (by
            have hnn : nextIdx (nextIdx (5 : Fin 7)) = 0 := by decide
            rw [hnn, hrot_0]; exact hiz')
        have hne6 : gap ≠ 6 := fun h => by
          have : (Cyc.rotate iz).f 6 = Cyc.f iu := by convert hrot_iu using 2; exact Fin.ext h.symm
          exact (hno1_rot iz 6).2 (this.symm ▸ hiu') (by
            have hn : nextIdx (6 : Fin 7) = 0 := by decide
            rw [hn, hrot_0]; exact hiz')
        omega
      rcases hgap34 with h3 | h4
      · have hD3 : (Cyc.rotate iz).f 3 = Cyc.f iu := by convert hrot_iu using 2; exact Fin.ext h3.symm
        exact hfrom_dist3 (Cyc.rotate iz) (hno1_rot iz) (hno2_rot iz)
          (hrot_0.symm ▸ hiz') (hD3.symm ▸ hiu')
      · let r := revIdx iz
        let D := Cyc.reverse.rotate r
        have hD0 : D.f 0 = Cyc.f iz := by
          dsimp [D, CycleVec.rotate, CycleVec.reverse, r]; congr 1
          have hmod : (⟨(revIdx iz).1 % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = revIdx iz :=
            Fin.ext (Nat.mod_eq_of_lt (revIdx iz).2)
          rw [hmod, revIdx_involutive]
        have hD3 : D.f 3 = Cyc.f iu := by
          dsimp [D, CycleVec.rotate, CycleVec.reverse, r]; congr 1
          have h1 : (revIdx ⟨((revIdx iz).1 + 3) % 7, Nat.mod_lt _ (by omega)⟩).1 = (iz.1 + 4) % 7 := by
            dsimp [revIdx]; have := iz.2; omega
          have h2 : (iz.1 + 4) % 7 = iu.1 := by
            have := congrArg Fin.val (Cyc.inj hrot_iu)
            dsimp [CycleVec.rotate] at this
            rw [h4] at this; exact this
          exact Fin.ext (h1.trans h2)
        exact hfrom_dist3 D (hno1_rev r) (hno2_rev r) (hD0.symm ▸ hiz') (hD3.symm ▸ hiu')

/-! ## Part 5 — Unconditional closure of `{5,7}`, `{6,7}`, `{7,7}` and `noCN7` reduction -/

/-- **Unified splice for both fibres in `{5, 6, 7}`**: if both `X` and `Y` have size in `{5, 6, 7}`
with `δ ≥ 3`, no common neighbor of `u, z`, `X` is rich, `Y` has an anchor, and both carry
Hamiltonian cycles (which holds for `5, 6` by Ore and for `7` by `nc7_hamCycle_of_hLs`),
then `G` is traceable. -/
theorem nc7_splice_rich567 (G : SimpleGraph V) [DecidableRel G.Adj]
    (u z : V) (huz : u ≠ z)
    (X Y : Finset V)
    (hzX : z ∉ X) (huX : u ∉ X) (hzY : z ∉ Y) (huY : u ∉ Y)
    (hdisj : Disjoint X Y)
    (hcardV : X.card + Y.card + 2 = Fintype.card V)
    (hXlo : 5 ≤ X.card) (hXhi : X.card ≤ 7)
    (hYlo : 5 ≤ Y.card) (hYhi : Y.card ≤ 7)
    (hnoCNX : ∀ v ∈ X, ¬ (G.Adj v u ∧ G.Adj v z))
    (hXint : ∀ v ∈ X, 3 ≤ (G.neighborFinset v ∩ X).card)
    (hXsum : ∀ v ∈ X, 4 ≤ (G.neighborFinset v ∩ X).card
        + (if v ∈ G.neighborFinset u ∩ X then 1 else 0)
        + (if v ∈ G.neighborFinset z ∩ X then 1 else 0))
    (hUX : (G.neighborFinset u ∩ X).Nonempty)
    (hZX : (G.neighborFinset z ∩ X).Nonempty)
    (hYanc : (G.neighborFinset u ∩ Y).Nonempty ∨ (G.neighborFinset z ∩ Y).Nonempty)
    (hCycX : Nonempty (CycleVec (G.induce (X : Set V)) X.card))
    (hCycY : Nonempty (CycleVec (G.induce (Y : Set V)) Y.card)) :
    IsTraceable G := by
  classical
  -- Step 1: mixed spanning path `PX` of `X` from `xz ∈ N(z) ∩ X` to `xu ∈ N(u) ∩ X`.
  have hPXd : ∃ (xz xu : V), xz ∈ X ∧ G.Adj z xz ∧ G.Adj xu u ∧
      ∃ PX : PathVec G (X.card - 1), PX.f 0 = xz ∧
        PX.f (Fin.last (X.card - 1)) = xu ∧ ∀ i, PX.f i ∈ X := by
    by_cases hX5 : X.card = 5
    · obtain ⟨xz, hxz⟩ := hZX; obtain ⟨xu, hxu⟩ := hUX
      have hxzX : xz ∈ X := (Finset.mem_inter.mp hxz).2
      have hxuX : xu ∈ X := (Finset.mem_inter.mp hxu).2
      have hzxz : G.Adj z xz := (G.mem_neighborFinset z xz).mp (Finset.mem_inter.mp hxz).1
      have huxu : G.Adj u xu := (G.mem_neighborFinset u xu).mp (Finset.mem_inter.mp hxu).1
      have hne : xz ≠ xu := fun h => hnoCNX xu hxuX ⟨huxu.symm, (h ▸ hzxz).symm⟩
      have horeX : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → ¬ G.Adj a b →
          X.card + 1 ≤ (G.neighborFinset a ∩ X).card + (G.neighborFinset b ∩ X).card := by
        intro a ha b hb _ _; have := hXint a ha; have := hXint b hb; omega
      obtain ⟨PX, hPX0, hPXl, hPXm⟩ :=
        hamPath_in_finset_of_ore G X (by omega) horeX hxzX hxuX hne
      exact ⟨xz, xu, hxzX, hzxz, huxu.symm, PX, hPX0, hPXl, hPXm⟩
    · have hdisjA : Disjoint (G.neighborFinset u ∩ X) (G.neighborFinset z ∩ X) := by
        rw [Finset.disjoint_left]; intro v hvu hvz
        exact hnoCNX v (Finset.mem_inter.mp hvu).2
          ⟨((G.mem_neighborFinset u v).mp (Finset.mem_inter.mp hvu).1).symm,
           ((G.mem_neighborFinset z v).mp (Finset.mem_inter.mp hvz).1).symm⟩
      by_cases hX6 : X.card = 6
      · obtain ⟨a, ha, b, hb, hpath⟩ := nc3_P6 G X hX6 hXint
          (G.neighborFinset u ∩ X) (G.neighborFinset z ∩ X)
          Finset.inter_subset_right Finset.inter_subset_right hdisjA hUX hZX hXsum
        obtain ⟨P, hP0, hPl, hPm⟩ := nc3_hpath_symm G X a b hpath
        have hua : G.Adj u a := (G.mem_neighborFinset u a).mp (Finset.mem_inter.mp ha).1
        have hzb : G.Adj z b := (G.mem_neighborFinset z b).mp (Finset.mem_inter.mp hb).1
        have hk : (5 : ℕ) = X.card - 1 := by omega
        refine ⟨b, a, (Finset.mem_inter.mp hb).2, hzb, hua.symm, nc3_pathCast hk P, ?_, ?_, ?_⟩
        · rw [nc3_pathCast_zero hk P, hP0]
        · rw [nc3_pathCast_last hk P, hPl]
        · intro i; exact nc3_pathCast_mem hk P hPm i
      · have hX7 : X.card = 7 := by omega
        obtain ⟨CycX⟩ := hCycX
        obtain ⟨xz, hxz, xu, hxu, P, hP0, hPl, hPm⟩ := nc7_P7_ham G X hX7 (hX7 ▸ CycX)
          (G.neighborFinset u ∩ X) (G.neighborFinset z ∩ X)
          Finset.inter_subset_right Finset.inter_subset_right hdisjA hUX hZX hXsum
        have hzxz : G.Adj z xz := (G.mem_neighborFinset z xz).mp (Finset.mem_inter.mp hxz).1
        have huxu : G.Adj u xu := (G.mem_neighborFinset u xu).mp (Finset.mem_inter.mp hxu).1
        have hk : (6 : ℕ) = X.card - 1 := by omega
        refine ⟨xz, xu, (Finset.mem_inter.mp hxz).2, hzxz, huxu.symm, nc3_pathCast hk P, ?_, ?_, ?_⟩
        · rw [nc3_pathCast_zero hk P, hP0]
        · rw [nc3_pathCast_last hk P, hPl]
        · intro i; exact nc3_pathCast_mem hk P hPm i
  obtain ⟨xz, xu, hxzX, hzxz, hxuu, PX, hPX0, hPXl, hPXm⟩ := hPXd
  -- Step 2: anchored spanning path `PY` of `Y` from `hCycY`.
  obtain ⟨CycY⟩ := hCycY
  rcases hYanc with ⟨yu, hyu⟩ | ⟨yz, hyz⟩
  · have hyuY : yu ∈ Y := (Finset.mem_inter.mp hyu).2
    have huyu : G.Adj u yu := (G.mem_neighborFinset u yu).mp (Finset.mem_inter.mp hyu).1
    obtain ⟨PY, hPY0, hPYm⟩ := nc2_hamPath_start G Y CycY (by omega) yu hyuY
    exact delZ_s4_k1_rich_splice_path G u z huz X Y hzX huX hzY huY hdisj
      (by omega) (by omega) hcardV xz xu hxzX hzxz hxuu PX hPX0 hPXl hPXm
      PY hPYm (Or.inl (hPY0.symm ▸ huyu))
  · have hyzY : yz ∈ Y := (Finset.mem_inter.mp hyz).2
    have hzyz : G.Adj z yz := (G.mem_neighborFinset z yz).mp (Finset.mem_inter.mp hyz).1
    obtain ⟨PY, hPYl, hPYm⟩ := nc2_hamPath_end G Y CycY (by omega) yz hyzY
    exact delZ_s4_k1_rich_splice_path G u z huz X Y hzX huX hzY huY hdisj
      (by omega) (by omega) hcardV xz xu hxzX hzxz hxuu PX hPX0 hPXl hPXm
      PY hPYm (Or.inr (hPYl.symm ▸ hzyz))

/-- **All cells with both fibres in `{5, 6, 7}` are traceable under `Ls G < 8`**
(unconditionally closes `{5,7}`, `{6,7}`, and `{7,7}` in addition to `{5,5},{5,6},{6,6}`). -/
theorem nc7_traceable_567 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (_hn : 11 ≤ Fintype.card V ∧ Fintype.card V ≤ 16)
    (S : Finset V) (hzS : z ∉ S) (hS1 : S.card = 1)
    (hnotuz : ∀ u : V, S = {u} → ¬ G.Adj u z)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 2) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hnocn : ¬ (∀ u : V, S = {u} → ∃ (a : V) (ha : a ≠ z ∧ a ∉ S), G.Adj a u ∧ G.Adj a z ∧
      5 ≤ (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = f ⟨a, ha⟩)).card ∧
      4 ≤ (Finset.univ.filter (fun w : V => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ ≠ f ⟨a, ha⟩)).card))
    (hLs : Ls G < 8)
    (h0lo : 5 ≤ (delZ_s4_cutFiber z S f (0 : Fin 2)).card)
    (h0hi : (delZ_s4_cutFiber z S f (0 : Fin 2)).card ≤ 7)
    (h1lo : 5 ≤ (delZ_s4_cutFiber z S f (1 : Fin 2)).card)
    (h1hi : (delZ_s4_cutFiber z S f (1 : Fin 2)).card ≤ 7) :
    IsTraceable G := by
  classical
  let F0 := delZ_s4_cutFiber z S f (0 : Fin 2)
  let F1 := delZ_s4_cutFiber z S f (1 : Fin 2)
  change 5 ≤ F0.card at h0lo
  change F0.card ≤ 7 at h0hi
  change 5 ≤ F1.card at h1lo
  change F1.card ≤ 7 at h1hi
  obtain ⟨u, huz_ne, hSu, hz0, hz1, hu0, hu1, hdisj, hpart, hcard, hno01, hC0_3, hC1_3,
    hC0_min, hC1_min⟩ := delZ_s4_k1_setup G z hrest S hzS hS1 f hf hno
  change F0.card + F1.card + 2 = Fintype.card V at hcard
  have hnotuz' : ¬ G.Adj u z := hnotuz u hSu
  have hnoCN0 : ∀ v ∈ F0, ¬ (G.Adj v u ∧ G.Adj v z) :=
    delZ_s4_k1_noCN_fibre0 G z u S hSu f hnocn h0lo (by change 4 ≤ F1.card; omega)
  have hnoCN1 : ∀ v ∈ F1, ¬ (G.Adj v u ∧ G.Adj v z) :=
    delZ_s4_k1_noCN_fibre1 G z u S hSu f hnocn h1lo (by change 4 ≤ F0.card; omega)
  obtain ⟨_, _, hsp0, hsp1, _, _, _, _, _, _, _, _⟩ :=
    delZ_s4_k1_struct G z u huz_ne F0 F1 hz0 hz1 hu0 hu1 hdisj hpart hno01 hrest hdz hC0_min hC1_min
  have hint_of : ∀ (C : Finset V), (∀ v ∈ C, v ≠ z) →
      (∀ v ∈ C, (G.neighborFinset v ∩ C).card + (G.neighborFinset v ∩ ({u, z} : Finset V)).card = G.degree v) →
      (∀ v ∈ C, ¬ (G.Adj v u ∧ G.Adj v z)) →
      ∀ v ∈ C, 3 ≤ (G.neighborFinset v ∩ C).card := by
    intro C hCz hsp hnocnC v hv
    have h1 := hsp v hv
    have h2 := hrest v (hCz v hv)
    have hle1 : (G.neighborFinset v ∩ ({u, z} : Finset V)).card ≤ 1 := by
      by_contra hcon
      have hsub : G.neighborFinset v ∩ ({u, z} : Finset V) ⊆ {u, z} := Finset.inter_subset_right
      have hpair : ({u, z} : Finset V).card = 2 := Finset.card_pair huz_ne
      have heq : G.neighborFinset v ∩ ({u, z} : Finset V) = {u, z} :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      have hu_m : u ∈ G.neighborFinset v ∩ ({u, z} : Finset V) := by rw [heq]; simp
      have hz_m : z ∈ G.neighborFinset v ∩ ({u, z} : Finset V) := by rw [heq]; simp
      exact hnocnC v hv ⟨(G.mem_neighborFinset v u).mp (Finset.mem_inter.mp hu_m).1,
        (G.mem_neighborFinset v z).mp (Finset.mem_inter.mp hz_m).1⟩
    omega
  have hF0_nez : ∀ v ∈ F0, v ≠ z := fun v hv h => by
    have : z ∈ F0 := h ▸ hv
    exact hz0 this
  have hF1_nez : ∀ v ∈ F1, v ≠ z := fun v hv h => by
    have : z ∈ F1 := h ▸ hv
    exact hz1 this
  have hF0int : ∀ v ∈ F0, 3 ≤ (G.neighborFinset v ∩ F0).card :=
    hint_of F0 hF0_nez hsp0 hnoCN0
  have hF1int : ∀ v ∈ F1, 3 ≤ (G.neighborFinset v ∩ F1).card :=
    hint_of F1 hF1_nez hsp1 hnoCN1
  have hF0sum : ∀ v ∈ F0, 4 ≤ (G.neighborFinset v ∩ F0).card
      + (if v ∈ G.neighborFinset u ∩ F0 then 1 else 0)
      + (if v ∈ G.neighborFinset z ∩ F0 then 1 else 0) := fun v hv =>
    nc3_degsum_of_ext G F0 u z v hv (hrest v (hF0_nez v hv)) (hsp0 v hv) (hnoCN0 v hv)
  have hF1sum : ∀ v ∈ F1, 4 ≤ (G.neighborFinset v ∩ F1).card
      + (if v ∈ G.neighborFinset u ∩ F1 then 1 else 0)
      + (if v ∈ G.neighborFinset z ∩ F1 then 1 else 0) := fun v hv =>
    nc3_degsum_of_ext G F1 u z v hv (hrest v (hF1_nez v hv)) (hsp1 v hv) (hnoCN1 v hv)
  -- Both fibres carry Hamiltonian cycles: `≤ 6` by Ore, `= 7` by `nc7_hamCycle_of_hLs`.
  have hCyc0 : Nonempty (CycleVec (G.induce (F0 : Set V)) F0.card) := by
    by_cases h7 : F0.card = 7
    · have hC7 := nc7_hamCycle_of_hLs G hConn u z huz_ne hnotuz' F1 F0 hz1 hu1 hz0 hu0
        hdisj.symm (fun w hwz hwu => (hpart w hwz hwu).symm)
        (fun y hy x hx h => hno01 x hx y hy h.symm)
        (by omega) h1lo h1hi h7 hF1int hF0int
        (fun v hv => hrest v (hF0_nez v hv)) hLs
      exact h7.symm ▸ hC7
    · exact nc2_hamCycle_of_ore_finset G F0 (by omega) fun a ha b hb _ _ => by
        have := hF0int a ha; have := hF0int b hb; omega
  have hCyc1 : Nonempty (CycleVec (G.induce (F1 : Set V)) F1.card) := by
    by_cases h7 : F1.card = 7
    · have hC7 := nc7_hamCycle_of_hLs G hConn u z huz_ne hnotuz' F0 F1 hz0 hu0 hz1 hu1
        hdisj hpart hno01 hcard h0lo h0hi h7 hF0int hF1int
        (fun v hv => hrest v (hF1_nez v hv)) hLs
      exact h7.symm ▸ hC7
    · exact nc2_hamCycle_of_ore_finset G F1 (by omega) fun a ha b hb _ _ => by
        have := hF1int a ha; have := hF1int b hb; omega
  obtain ⟨hanchor0, hanchor1, hrich⟩ :=
    nc3_rich_or G hConn z u huz_ne hnotuz' F0 F1 hz0 hz1 hu0 hu1 hpart hno01
      (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
  have hanc0_nf : (G.neighborFinset u ∩ F0).Nonempty ∨ (G.neighborFinset z ∩ F0).Nonempty := by
    rcases hanchor0 with ⟨v, hv, hadj⟩ | ⟨v, hv, hadj⟩
    · exact Or.inl ⟨v, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr hadj, hv⟩⟩
    · exact Or.inr ⟨v, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z v).mpr hadj, hv⟩⟩
  have hanc1_nf : (G.neighborFinset u ∩ F1).Nonempty ∨ (G.neighborFinset z ∩ F1).Nonempty := by
    rcases hanchor1 with ⟨v, hv, hadj⟩ | ⟨v, hv, hadj⟩
    · exact Or.inl ⟨v, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr hadj, hv⟩⟩
    · exact Or.inr ⟨v, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z v).mpr hadj, hv⟩⟩
  rcases hrich with ⟨⟨vu, hvu, hvuA⟩, ⟨vz, hvz, hvzA⟩⟩ | ⟨⟨vu, hvu, hvuA⟩, ⟨vz, hvz, hvzA⟩⟩
  · exact nc7_splice_rich567 G u z huz_ne F0 F1 hz0 hu0 hz1 hu1 hdisj hcard
      h0lo h0hi h1lo h1hi hnoCN0 hF0int hF0sum
      ⟨vu, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u vu).mpr hvuA, hvu⟩⟩
      ⟨vz, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z vz).mpr hvzA, hvz⟩⟩
      hanc1_nf hCyc0 hCyc1
  · exact nc7_splice_rich567 G u z huz_ne F1 F0 hz1 hu1 hz0 hu0 hdisj.symm (by omega)
      h1lo h1hi h0lo h0hi hnoCN1 hF1int hF1sum
      ⟨vu, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u vu).mpr hvuA, hvu⟩⟩
      ⟨vz, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z vz).mpr hvzA, hvz⟩⟩
      hanc0_nf hCyc1 hCyc0

/-- **Residual reduction with only 7 unordered cells** (`{5,7}`, `{6,7}`, `{7,7}` unconditionally
discharged): remaining unordered cells are `{4,7},{4,8},{4,9},{4,10},{5,8},{5,9},{6,8}`. -/
theorem delZ_s4_k1_noCN7_reduced (G : SimpleGraph V) [DecidableRel G.Adj]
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
        (a = 4 ∧ b = 7) ∨ (a = 4 ∧ b = 8) ∨ (a = 4 ∧ b = 9) ∨ (a = 4 ∧ b = 10) ∨
        (a = 5 ∧ b = 8) ∨ (a = 5 ∧ b = 9) ∨ (a = 6 ∧ b = 8) →
        (delZ_s4_cutFiber z S f' (0 : Fin 2)).card = a →
        (delZ_s4_cutFiber z S f' (1 : Fin 2)).card = b → IsTraceable G) :
    IsTraceable G := by
  refine delZ_s4_k1_noCN2_reduced G hConn z hrest hdz hn S hzS hS1 hnotuz f hf hno hnocn
    h36 h63 h45 h54 h46 h64 h37 h73 h38 h83 h39 h93 h310 h103 h311 h113 hLs ?_
  intro f' hf' hno' hnocn' a b hab e0 e1
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hcell f' hf' hno' hnocn' 4 7 (by decide) e0 e1
  · exact hcell f' hf' hno' hnocn' 4 8 (by decide) e0 e1
  · exact nc7_traceable_567 G hConn z hrest hdz hn S hzS hS1 hnotuz f' hf' hno' hnocn' hLs
      (by omega) (by omega) (by omega) (by omega)
  · exact nc7_traceable_567 G hConn z hrest hdz hn S hzS hS1 hnotuz f' hf' hno' hnocn' hLs
      (by omega) (by omega) (by omega) (by omega)
  · exact nc7_traceable_567 G hConn z hrest hdz hn S hzS hS1 hnotuz f' hf' hno' hnocn' hLs
      (by omega) (by omega) (by omega) (by omega)
  · exact hcell f' hf' hno' hnocn' 4 9 (by decide) e0 e1
  · exact hcell f' hf' hno' hnocn' 5 8 (by decide) e0 e1
  · exact nc7_traceable_567 G hConn z hrest hdz hn S hzS hS1 hnotuz f' hf' hno' hnocn' hLs
      (by omega) (by omega) (by omega) (by omega)
  · exact hcell f' hf' hno' hnocn' 4 10 (by decide) e0 e1
  · exact hcell f' hf' hno' hnocn' 5 9 (by decide) e0 e1
  · exact hcell f' hf' hno' hnocn' 6 8 (by decide) e0 e1
  · exact nc7_traceable_567 G hConn z hrest hdz hn S hzS hS1 hnotuz f' hf' hno' hnocn' hLs
      (by omega) (by omega) (by omega) (by omega)

#print axioms WOWII190.nc7_noCycle_cds2
#print axioms WOWII190.nc7_cds_of_size567
#print axioms WOWII190.nc7_hamCycle_of_hLs
#print axioms WOWII190.nc7_P7_ham
#print axioms WOWII190.nc7_traceable_567
#print axioms WOWII190.delZ_s4_k1_noCN7_reduced

end WOWII190
