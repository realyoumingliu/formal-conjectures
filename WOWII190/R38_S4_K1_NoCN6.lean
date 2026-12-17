import WOWII190.R38_S4_K1_NoCN5

/-!
# `R38_S4_K1_NoCN6.lean` — session 6 (`R38`, `s = 4`, `k = 1`, `u ≁ z`, no-common-neighbour)

Continues `R38_S4_K1_NoCN5.lean` (untouched).  New results (standard axiom set
`{propext, Classical.choice, Quot.sound}`):

* **`nc6_P7u`** — the full `7`-fibre anchored-endpoint lemma `P7u`, with **no** `|D3|` bound:
  `C` a `7`-vertex fibre with internal `δ ≥ 3`; `Au, Az ⊆ C` disjoint nonempty with
  `|Az| ≤ 3` and `deg_C v + [v ∈ Au] + [v ∈ Az] ≥ 4`; then some `a ∈ Au` is the head of a
  spanning path of `C`.
* `nc6_P7u_last` — tail form (by reversal).

Proof of `nc6_P7u` (no-cycle case): any longest path `P = (p0, …, p6)` is spanning.  Every head
or tail of a spanning path has degree `3` (`nc5_span_path_ends_deg3`), so the rotation sets
`A = {i : p0 ~ p_{i+1}}` and `M = {b : p_b ~ p6}` both have size `3` (they biject with the
neighbours of `p0`, resp. `p6`).  Every `p_a` (`a ∈ A`) and `p_{b+1}` (`b ∈ M`) is the head of
a spanning path (one flip, resp. one flip + reversal), hence lies in `D3`.  Since `0 ∈ A` and
`p0` is not any `p_{b+1}`, the two head families overlap in at most `2` vertices, so
`|A_Ach| ≥ 3 + 3 - 2 = 4`.  Finally `D3 ⊆ Au ∪ Az` and `|Az| ≤ 3` give
`|Au ∩ D3| ≥ |D3| - 3`, whence `|Au ∩ A_Ach| ≥ (|D3| - 3) + |A_Ach| - |D3| ≥ 1`, and any
`a ∈ Au ∩ A_Ach` works.

0 sorry, no `native_decide`, no new axioms.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Part 1 — copied private helpers from `NoCN5` (`_nc5` → `_nc6`) -/

private lemma induce_deg_eq_inter_nc6 (G : SimpleGraph V) [DecidableRel G.Adj]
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

private lemma pathVec_flip_left_nc6 {W : Type*} {k : ℕ} {H : SimpleGraph W} (P : PathVec H k) (a : Fin k)
    (hadj : H.Adj (P.f 0) (P.f a.succ)) :
    ∃ Q : PathVec H k, Q.f 0 = P.f a.castSucc ∧ Q.f (Fin.last k) = P.f (Fin.last k) ∧ ∀ i, Q.f i ∈ Set.range P.f := by
  let g : Fin (k + 1) → W := fun t =>
    if h : t.1 ≤ a.1 then P.f ⟨a.1 - t.1, by omega⟩ else P.f t
  have ginj : Function.Injective g := by
    intro x y hxy; dsimp only [g] at hxy; split_ifs at hxy with hx hy hy
    · have := congrArg Fin.val (P.inj hxy); dsimp at this; exact Fin.ext (by omega)
    · have := congrArg Fin.val (P.inj hxy); dsimp at this; omega
    · have := congrArg Fin.val (P.inj hxy); dsimp at this; omega
    · exact P.inj hxy
  have gadj : ∀ t : Fin k, H.Adj (g t.castSucc) (g t.succ) := fun t => by
    dsimp only [g]; simp only [Fin.val_castSucc, Fin.val_succ]
    by_cases ht : t.1 < a.1
    · rw [dif_pos (by omega), dif_pos (by omega)]
      have h1 := P.adj ⟨a.1 - (t.1 + 1), by omega⟩
      convert h1.symm using 2 <;> (apply Fin.ext; simp <;> omega)
    · by_cases hta : t.1 = a.1
      · rw [dif_pos (by omega), dif_neg (by omega)]
        convert hadj using 2 <;> (apply Fin.ext; simp [hta] <;> omega)
      · rw [dif_neg (by omega), dif_neg (by omega)]; exact P.adj t
  refine ⟨⟨g, ginj, gadj⟩, ?_, ?_, fun i => by dsimp only [g]; split_ifs; exact ⟨_, rfl⟩; exact ⟨_, rfl⟩⟩
  · dsimp only [g]; simp [Fin.castSucc]
    exact congrArg P.f (Fin.ext (by simp))
  · dsimp only [g]; rw [dif_neg (by simp [Fin.last] <;> omega)]

private lemma pathVec_flip_right_nc6 {W : Type*} {k : ℕ} {H : SimpleGraph W} (P : PathVec H k) (b : Fin k)
    (hadj : H.Adj (P.f b.castSucc) (P.f (Fin.last k))) :
    ∃ Q : PathVec H k, Q.f 0 = P.f 0 ∧ Q.f (Fin.last k) = P.f b.succ ∧ ∀ i, Q.f i ∈ Set.range P.f := by
  let g : Fin (k + 1) → W := fun t =>
    if h : t.1 ≤ b.1 then P.f t else P.f ⟨k + b.1 + 1 - t.1, by omega⟩
  have ginj : Function.Injective g := by
    intro x y hxy; dsimp only [g] at hxy; split_ifs at hxy with hx hy hy
    · exact P.inj hxy
    · have := congrArg Fin.val (P.inj hxy); dsimp at this; omega
    · have := congrArg Fin.val (P.inj hxy); dsimp at this; omega
    · have := congrArg Fin.val (P.inj hxy); dsimp at this; exact Fin.ext (by omega)
  have gadj : ∀ t : Fin k, H.Adj (g t.castSucc) (g t.succ) := fun t => by
    dsimp only [g]; simp only [Fin.val_castSucc, Fin.val_succ]
    by_cases ht : t.1 < b.1
    · rw [dif_pos (by omega), dif_pos (by omega)]; exact P.adj t
    · by_cases htb : t.1 = b.1
      · rw [dif_pos (by omega), dif_neg (by omega)]
        convert hadj using 2 <;> (apply Fin.ext; simp [Fin.last, htb] <;> omega)
      · rw [dif_neg (by omega), dif_neg (by omega)]
        have h1 := P.adj ⟨k + b.1 + 1 - (t.1 + 1), by omega⟩
        convert h1.symm using 2 <;> (apply Fin.ext; simp <;> omega)
  refine ⟨⟨g, ginj, gadj⟩, ?_, ?_, fun i => by dsimp only [g]; split_ifs; exact ⟨_, rfl⟩; exact ⟨_, rfl⟩⟩
  · dsimp only [g]; simp
  · dsimp only [g]; rw [dif_neg (by simp [Fin.last] <;> omega)]
    exact congrArg P.f (Fin.ext (by simp [Fin.last] <;> omega))

private lemma max_path_len_ge6_of_deg3_nc6 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hC7 : 7 ≤ C.card) (hCconn : (G.induce (C : Set V)).Connected)
    (hdegC : ∀ v ∈ C, 3 ≤ (G.neighborFinset v ∩ C).card)
    {k : ℕ} (P : PathVec (G.induce (C : Set V)) k)
    (hmax : ∀ k', PathVec (G.induce (C : Set V)) k' → k' ≤ k) : 6 ≤ k := by
  let H := G.induce (C : Set V)
  have hcardC : Fintype.card (C : Set V) = C.card := Fintype.card_coe C
  have hH_min : ∀ u : (C : Set V), 3 ≤ H.degree u := fun u => by
    rw [induce_deg_eq_inter_nc6]; exact hdegC u.1 u.2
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

/-- Convert a spanning `induce`-path on `C` into a path in `G`. -/
private lemma nc6_toG {G : SimpleGraph V} (C : Finset V)
    (P : PathVec (G.induce (C : Set V)) 6) :
    ∃ Q : PathVec G 6, ∀ i, Q.f i = (P.f i).1 := by
  refine ⟨⟨fun i => (P.f i).1, fun a b h => P.inj (Subtype.ext h),
    fun t => P.adj t⟩, fun i => rfl⟩

/-! ## Part 2 — the full `P7u` -/

/-- **`P7u` (full)** — `7`-fibre anchored-endpoint lemma with no `|D3|` restriction.
`C` a `7`-vertex fibre with internal `δ ≥ 3`; `Au, Az ⊆ C` disjoint nonempty with
`|Az| ≤ 3` and `deg_C v + [v ∈ Au] + [v ∈ Az] ≥ 4` for all `v ∈ C`.
Then some `a ∈ Au` is the head of a spanning path of `C`. -/
theorem nc6_P7u (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hC7 : C.card = 7)
    (hdeg : ∀ v ∈ C, 3 ≤ (G.neighborFinset v ∩ C).card)
    (Au Az : Finset V) (hAuC : Au ⊆ C) (hAzC : Az ⊆ C)
    (hdj : Disjoint Au Az) (hAune : Au.Nonempty) (hAz3 : Az.card ≤ 3)
    (hsum : ∀ v ∈ C, 4 ≤ (G.neighborFinset v ∩ C).card
        + (if v ∈ Au then 1 else 0) + (if v ∈ Az then 1 else 0)) :
    ∃ a ∈ Au, ∃ P : PathVec G 6, P.f 0 = a ∧ ∀ i, P.f i ∈ C := by
  classical
  let H := G.induce (C : Set V)
  by_cases hcyc : Nonempty (CycleVec H 7)
  · obtain ⟨a, haA⟩ := hAune
    obtain ⟨Cyc⟩ := hcyc
    have hCyc : CycleVec H C.card := hC7.symm ▸ Cyc
    obtain ⟨P, hP0, hPm⟩ := nc2_hamPath_start G C hCyc (by omega : 3 ≤ C.card) a (hAuC haA)
    refine ⟨a, haA, nc3_pathCast (by omega : C.card - 1 = 6) P, ?_, ?_⟩
    · rw [nc3_pathCast_zero (by omega : C.card - 1 = 6) P, hP0]
    · intro i
      exact nc3_pathCast_mem (by omega : C.card - 1 = 6) P hPm i
  · -- no Hamiltonian cycle: rotation counting
    have hcardC : Fintype.card (C : Set V) = 7 := (Fintype.card_coe C).trans hC7
    have hCconn : H.Connected := nc4_induce_connected_le7 G C (by omega) (by omega) hdeg
    haveI : Nonempty (C : Set V) := by
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
      exact ⟨⟨x, hx⟩⟩
    obtain ⟨k, P0, hmax0⟩ := exists_max_pathVec H
    have hk_ge6 : 6 ≤ k := max_path_len_ge6_of_deg3_nc6 G C (by omega) hCconn hdeg P0 hmax0
    have hk_le6 : k ≤ 6 := by
      have h1 := Fintype.card_le_of_injective P0.f P0.inj
      rw [Fintype.card_fin, hcardC] at h1
      omega
    have hk6 : k = 6 := by omega
    subst hk6
    have hmax : ∀ k', PathVec H k' → k' ≤ 6 := hmax0
    have hends := nc5_span_path_ends_deg3 G C hC7 hdeg hcyc hmax P0
    have hdeg0 : H.degree (P0.f 0) = 3 := hends.1
    have hdeg6 : H.degree (P0.f (Fin.last 6)) = 3 := hends.2
    have h0_in : ∀ u, H.Adj (P0.f 0) u → u ∈ Set.range P0.f := fun u hu => by
      by_contra hnot; exact max_path_not_adj_outside_start P0 hmax hnot hu
    have h6_in : ∀ u, H.Adj (P0.f (Fin.last 6)) u → u ∈ Set.range P0.f := fun u hu => by
      by_contra hnot
      have hrev_not : u ∉ Set.range P0.reverse.f := fun ⟨t, ht⟩ => hnot ⟨t.rev, ht⟩
      have hrev_adj : H.Adj (P0.reverse.f 0) u := by rw [P0.reverse_zero]; exact hu
      exact max_path_not_adj_outside_start P0.reverse hmax hrev_not hrev_adj
    let A : Finset (Fin 6) := Finset.univ.filter (fun i => H.Adj (P0.f 0) (P0.f i.succ))
    let M : Finset (Fin 6) :=
      Finset.univ.filter (fun b => H.Adj (P0.f b.castSucc) (P0.f (Fin.last 6)))
    -- `|A| = 3` (bijection with the neighbours of `p0`)
    have hA_card : A.card = 3 := by
      have hinj : Function.Injective (fun i : Fin 6 => P0.f i.succ) :=
        fun a b h => Fin.succ_injective _ (P0.inj h)
      have hsub : A.image (fun i : Fin 6 => P0.f i.succ) ⊆ H.neighborFinset (P0.f 0) := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        exact (H.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hi).2
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj, H.card_neighborFinset_eq_degree, hdeg0] at h1
      have hsub2 : H.neighborFinset (P0.f 0) ⊆ A.image (fun i : Fin 6 => P0.f i.succ) := by
        intro x hx
        have hxadj : H.Adj (P0.f 0) x := (H.mem_neighborFinset _ _).mp hx
        obtain ⟨j, hj⟩ := h0_in x hxadj
        have hj0 : j.1 ≠ 0 := by
          intro h0
          have hje : j = 0 := Fin.ext h0
          have h2 : H.Adj (P0.f 0) (P0.f j) := by rw [hj]; exact hxadj
          rw [hje] at h2
          exact H.loopless.irrefl _ h2
        have hidx : (⟨j.1 - 1, by omega⟩ : Fin 6).succ = j := Fin.ext (by simp; omega)
        refine Finset.mem_image.mpr ⟨⟨j.1 - 1, by omega⟩, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          show H.Adj (P0.f 0) (P0.f (⟨j.1 - 1, by omega⟩ : Fin 6).succ)
          rw [hidx, hj]
          exact hxadj
        · show P0.f (⟨j.1 - 1, by omega⟩ : Fin 6).succ = x
          rw [hidx, hj]
      have h2 := Finset.card_le_card hsub2
      rw [Finset.card_image_of_injective _ hinj, H.card_neighborFinset_eq_degree, hdeg0] at h2
      omega
    -- `|M| = 3` (bijection with the neighbours of `p6`)
    have hM_card : M.card = 3 := by
      have hinj : Function.Injective (fun b : Fin 6 => P0.f b.castSucc) :=
        fun a b h => Fin.castSucc_injective _ (P0.inj h)
      have hsub : M.image (fun b : Fin 6 => P0.f b.castSucc) ⊆
          H.neighborFinset (P0.f (Fin.last 6)) := by
        intro x hx
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
        exact (H.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hb).2.symm
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj, H.card_neighborFinset_eq_degree, hdeg6] at h1
      have hsub2 : H.neighborFinset (P0.f (Fin.last 6)) ⊆
          M.image (fun b : Fin 6 => P0.f b.castSucc) := by
        intro x hx
        have hxadj : H.Adj (P0.f (Fin.last 6)) x := (H.mem_neighborFinset _ _).mp hx
        obtain ⟨j, hj⟩ := h6_in x hxadj
        have hj6 : j.1 ≠ 6 := by
          intro h6
          have hje : j = Fin.last 6 := Fin.ext (by simp [Fin.last]; omega)
          have h2 : H.Adj (P0.f (Fin.last 6)) (P0.f j) := by rw [hj]; exact hxadj
          rw [hje] at h2
          exact H.loopless.irrefl _ h2
        have hidx : (⟨j.1, by omega⟩ : Fin 6).castSucc = j := Fin.ext rfl
        refine Finset.mem_image.mpr ⟨⟨j.1, by omega⟩, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          show H.Adj (P0.f (⟨j.1, by omega⟩ : Fin 6).castSucc) (P0.f (Fin.last 6))
          rw [hidx, hj]
          exact hxadj.symm
        · show P0.f (⟨j.1, by omega⟩ : Fin 6).castSucc = x
          rw [hidx, hj]
      have h2 := Finset.card_le_card hsub2
      rw [Finset.card_image_of_injective _ hinj, H.card_neighborFinset_eq_degree, hdeg6] at h2
      omega
    have h0A : (0 : Fin 6) ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, P0.adj 0⟩
    -- the two head families
    let D3 : Finset V := C.filter (fun v => (G.neighborFinset v ∩ C).card = 3)
    let SA : Finset V := A.image (fun i : Fin 6 => (P0.f i.castSucc).1)
    let SB : Finset V := M.image (fun b : Fin 6 => (P0.f b.succ).1)
    have hSA_card : SA.card = 3 := by
      rw [Finset.card_image_of_injective]
      · exact hA_card
      · intro a b h
        have h1 : P0.f a.castSucc = P0.f b.castSucc := Subtype.ext h
        exact Fin.castSucc_injective _ (P0.inj h1)
    have hSB_card : SB.card = 3 := by
      rw [Finset.card_image_of_injective]
      · exact hM_card
      · intro a b h
        have h1 : P0.f a.succ = P0.f b.succ := Subtype.ext h
        exact Fin.succ_injective _ (P0.inj h1)
    have h0SA : (P0.f 0).1 ∈ SA :=
      Finset.mem_image.mpr ⟨0, h0A, rfl⟩
    have h0notSB : (P0.f 0).1 ∉ SB := by
      intro hx
      obtain ⟨b, hb, hbeq⟩ := Finset.mem_image.mp hx
      have h1 : P0.f b.succ = P0.f (0 : Fin 7) := Subtype.ext hbeq
      have h2 := P0.inj h1
      have h3 : b.1 + 1 = 0 := by simpa using congrArg Fin.val h2
      omega
    have hinter_le : (SA ∩ SB).card ≤ 2 := by
      have hsub : SA ∩ SB ⊆ SA.erase (P0.f 0).1 := by
        intro x hx
        obtain ⟨hxS, hxB⟩ := Finset.mem_inter.mp hx
        exact Finset.mem_erase.mpr ⟨fun h => h0notSB (h ▸ hxB), hxS⟩
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem h0SA, hSA_card] at h1
      omega
    have hAch_card : 4 ≤ (SA ∪ SB).card := by
      have h := Finset.card_union_add_card_inter SA SB
      omega
    -- every element of `SA ∪ SB` is a `D3` vertex
    have hSA_D3 : SA ⊆ D3 := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have hadj : H.Adj (P0.f 0) (P0.f i.succ) := (Finset.mem_filter.mp hi).2
      obtain ⟨Q, hQ0, -, -⟩ := pathVec_flip_left_nc6 P0 i hadj
      have hq : H.degree (Q.f 0) = 3 := (nc5_span_path_ends_deg3 G C hC7 hdeg hcyc hmax Q).1
      rw [hQ0] at hq
      refine Finset.mem_filter.mpr ⟨(P0.f i.castSucc).2, ?_⟩
      rw [← induce_deg_eq_inter_nc6 G C (P0.f i.castSucc)]
      exact hq
    have hSB_D3 : SB ⊆ D3 := by
      intro x hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
      have hadj : H.Adj (P0.f b.castSucc) (P0.f (Fin.last 6)) := (Finset.mem_filter.mp hb).2
      obtain ⟨Q, -, hQ6, -⟩ := pathVec_flip_right_nc6 P0 b hadj
      have hq : H.degree (Q.reverse.f 0) = 3 :=
        (nc5_span_path_ends_deg3 G C hC7 hdeg hcyc hmax Q.reverse).1
      rw [PathVec.reverse_zero, hQ6] at hq
      refine Finset.mem_filter.mpr ⟨(P0.f b.succ).2, ?_⟩
      rw [← induce_deg_eq_inter_nc6 G C (P0.f b.succ)]
      exact hq
    have hAch_D3 : SA ∪ SB ⊆ D3 := Finset.union_subset hSA_D3 hSB_D3
    -- `D3 ⊆ Au ∪ Az` from the two-anchor sum
    have hD3sub : D3 ⊆ Au ∪ Az := by
      intro v hv
      obtain ⟨hvC, h3⟩ := Finset.mem_filter.mp hv
      have h := hsum v hvC
      by_contra hcon
      rw [Finset.mem_union, not_or] at hcon
      obtain ⟨h1, h2⟩ := hcon
      rw [if_neg h1, if_neg h2] at h
      omega
    have hD3ge4 : 4 ≤ D3.card := nc5_D3_ge4 G C hC7 hdeg hcyc
    have hAuD3 : D3.card - 3 ≤ (Au ∩ D3).card := by
      have hsub : D3 ⊆ (Au ∩ D3) ∪ (Az ∩ D3) := by
        intro v hv
        rcases Finset.mem_union.mp (hD3sub hv) with h | h
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h, hv⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h, hv⟩)
      have hdj' : Disjoint (Au ∩ D3) (Az ∩ D3) := by
        rw [Finset.disjoint_left]
        intro v h1 h2
        exact Finset.disjoint_left.mp hdj (Finset.mem_inter.mp h1).1 (Finset.mem_inter.mp h2).1
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdj'] at h1
      have h2 : (Az ∩ D3).card ≤ Az.card := Finset.card_le_card (Finset.inter_subset_left)
      omega
    have hAuD3pos : 1 ≤ (Au ∩ D3).card := by omega
    -- counting: `|Au ∩ (SA ∪ SB)| ≥ 1`
    have hAuAch : 1 ≤ (Au ∩ (SA ∪ SB)).card := by
      have hsub : Au ∩ D3 ⊆ (Au ∩ (SA ∪ SB)) ∪ (D3 \ (SA ∪ SB)) := by
        intro v hv
        obtain ⟨hAu, hD3v⟩ := Finset.mem_inter.mp hv
        by_cases hmem : v ∈ SA ∪ SB
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hAu, hmem⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hD3v, hmem⟩)
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le (Au ∩ (SA ∪ SB)) (D3 \ (SA ∪ SB))
      have hdiff : (D3 \ (SA ∪ SB)).card = D3.card - (SA ∪ SB).card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAch_D3]
      omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (Au ∩ (SA ∪ SB)).card)
    obtain ⟨haAu, haAch⟩ := Finset.mem_inter.mp ha
    rcases Finset.mem_union.mp haAch with hSA | hSB
    · obtain ⟨i, hi, hieq⟩ := Finset.mem_image.mp hSA
      have hadj : H.Adj (P0.f 0) (P0.f i.succ) := (Finset.mem_filter.mp hi).2
      obtain ⟨Q, hQ0, -, -⟩ := pathVec_flip_left_nc6 P0 i hadj
      obtain ⟨QG, hQG⟩ := nc6_toG C Q
      refine ⟨a, haAu, QG, ?_, fun j => by rw [hQG j]; exact (Q.f j).2⟩
      rw [hQG 0, hQ0]
      exact hieq
    · obtain ⟨b, hb, hbeq⟩ := Finset.mem_image.mp hSB
      have hadj : H.Adj (P0.f b.castSucc) (P0.f (Fin.last 6)) := (Finset.mem_filter.mp hb).2
      obtain ⟨Q, -, hQ6, -⟩ := pathVec_flip_right_nc6 P0 b hadj
      obtain ⟨QG, hQG⟩ := nc6_toG C Q.reverse
      refine ⟨a, haAu, QG, ?_, fun j => by rw [hQG j]; exact (Q.reverse.f j).2⟩
      rw [hQG 0, PathVec.reverse_zero, hQ6]
      exact hbeq

/-- **`P7u` (tail form)**: the anchor can be placed at the *last* vertex as well. -/
theorem nc6_P7u_last (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hC7 : C.card = 7)
    (hdeg : ∀ v ∈ C, 3 ≤ (G.neighborFinset v ∩ C).card)
    (Au Az : Finset V) (hAuC : Au ⊆ C) (hAzC : Az ⊆ C)
    (hdj : Disjoint Au Az) (hAune : Au.Nonempty) (hAz3 : Az.card ≤ 3)
    (hsum : ∀ v ∈ C, 4 ≤ (G.neighborFinset v ∩ C).card
        + (if v ∈ Au then 1 else 0) + (if v ∈ Az then 1 else 0)) :
    ∃ a ∈ Au, ∃ P : PathVec G 6, P.f (Fin.last 6) = a ∧ ∀ i, P.f i ∈ C := by
  obtain ⟨a, haAu, P, hP0, hPm⟩ := nc6_P7u G C hC7 hdeg Au Az hAuC hAzC hdj hAune hAz3 hsum
  refine ⟨a, haAu, P.reverse, ?_, fun i => hPm i.rev⟩
  rw [PathVec.reverse_last, hP0]

#print axioms WOWII190.nc6_P7u
#print axioms WOWII190.nc6_P7u_last

end WOWII190
