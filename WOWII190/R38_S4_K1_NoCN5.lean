import WOWII190.R38_S4_K1_NoCN4

/-!
# `R38_S4_K1_NoCN5.lean` — session 5 (`R38`, `s = 4`, `k = 1`, `u ≁ z`, no-common-neighbour)

Continues `R38_S4_K1_NoCN4.lean` (untouched).  New results (all with the standard axiom
set `{propext, Classical.choice, Quot.sound}`):

* `nc5_span_path_ends_deg3` — in a `7`-vertex fibre with internal `δ ≥ 3` and **no**
  Hamiltonian cycle, every spanning path (`PathVec` of length `6`) has both endpoints of
  internal degree `3`.
* `nc5_D3_ge4` — without a Hamiltonian cycle, a `7`-vertex fibre with internal `δ ≥ 3`
  has `|D3| ≥ 4` (where `D3 = {v : deg_C v = 3}`).  Consequence: `D3` meets **any**
  anchor set `Au` as soon as the other anchor set `Az` has `|Az| ≤ 3`.
* `seven_pattern` (private) — the forced `n0` pattern of `seven_path_forced_n0_nc5`
  upgraded: when `|D3| ≤ 4` and there is no Hamiltonian cycle, the four vertices
  `p0, p2, p4, p6` of the pattern are *exactly* `D3`, every vertex of `D3` is one of
  them, and each of them is the head of a spanning path.
* **`nc5_P7u_le4`** — the strengthened `7`-fibre anchored-endpoint lemma `P7u`
  (case `|D3| ≤ 4`): for two disjoint anchor sets `Au, Az ⊆ C` with `|Az| ≤ 3` and
  `deg_C v + [v ∈ Au] + [v ∈ Az] ≥ 4` for all `v ∈ C`, some `a ∈ Au` is the head of a
  spanning path of `C`.  (This is the hypothesis shape the residual cells provide;
  it replaces the stronger hypothesis `deg_C v + [v ∈ A] ≥ 4` of `nc4_P7`.)

0 sorry, no `native_decide`, no new axioms.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Part 1 — copied private helpers from `NoCN4` (`_nc4` → `_nc5`) -/

private lemma fin6_partition_forced_nc5 :
    ∀ m : Fin 64,
      Nat.testBit m.1 0 = true →
      Nat.testBit m.1 5 = false →
      ((List.finRange 6).countP (fun i => Nat.testBit m.1 i.1)) = 3 →
      ((List.finRange 7).countP (fun t =>
        t.1 == 0 || t.1 == 6 ||
        (if t.1 < 6 then Nat.testBit m.1 t.1 else false) ||
        (if 0 < t.1 then !Nat.testBit m.1 (t.1 - 1) else false))) ≤ 4 →
      ∀ i : Fin 6, Nat.testBit m.1 i.1 = (i.1 == 0 || i.1 == 2 || i.1 == 4) := by
  decide

private lemma induce_deg_eq_inter_nc5 (G : SimpleGraph V) [DecidableRel G.Adj]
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

private lemma max_path_len_ge6_of_deg3_nc5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hC7 : 7 ≤ C.card) (hCconn : (G.induce (C : Set V)).Connected)
    (hdegC : ∀ v ∈ C, 3 ≤ (G.neighborFinset v ∩ C).card)
    {k : ℕ} (P : PathVec (G.induce (C : Set V)) k)
    (hmax : ∀ k', PathVec (G.induce (C : Set V)) k' → k' ≤ k) : 6 ≤ k := by
  let H := G.induce (C : Set V)
  have hcardC : Fintype.card (C : Set V) = C.card := Fintype.card_coe C
  have hH_min : ∀ u : (C : Set V), 3 ≤ H.degree u := fun u => by
    rw [induce_deg_eq_inter_nc5]; exact hdegC u.1 u.2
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


private lemma pathVec_flip_left_nc5 {W : Type*} {k : ℕ} {H : SimpleGraph W} (P : PathVec H k) (a : Fin k)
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

private lemma pathVec_flip_right_nc5 {W : Type*} {k : ℕ} {H : SimpleGraph W} (P : PathVec H k) (b : Fin k)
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

private def cycleVec_of_path_close_nc5 {W : Type*} {H : SimpleGraph W} {k : ℕ} (hk : 2 ≤ k) (P : PathVec H k)
    (i : Fin k) (h0i : H.Adj (P.f 0) (P.f i.succ)) (hik : H.Adj (P.f i.castSucc) (P.f (Fin.last k))) :
    CycleVec H (k + 1) := by
  let c : Fin (k + 1) → W := fun t =>
    if h : t.1 ≤ i.1 then P.f ⟨i.1 - t.1, by omega⟩ else P.f t
  have hcinj : Function.Injective c := by
    intro a b hab; dsimp only [c] at hab; split_ifs at hab with ha hb hb
    · have := congrArg Fin.val (P.inj hab); dsimp at this; exact Fin.ext (by omega)
    · have := congrArg Fin.val (P.inj hab); dsimp at this; omega
    · have := congrArg Fin.val (P.inj hab); dsimp at this; omega
    · exact P.inj hab
  have hcadj : ∀ t : Fin (k + 1), H.Adj (c t) (c ⟨(t.1 + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩) := fun t => by
    by_cases ht : t.1 < i.1
    · have hmod : (t.1 + 1) % (k + 1) = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
      dsimp only [c]; rw [dif_pos (by omega), dif_pos (by rw [hmod]; omega)]
      have := P.adj ⟨i.1 - (t.1 + 1), by omega⟩
      convert this.symm using 2 <;> (apply Fin.ext; simp [hmod] <;> omega)
    · by_cases hti : t.1 = i.1
      · have hmod : (t.1 + 1) % (k + 1) = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
        dsimp only [c]; rw [dif_pos (by omega), dif_neg (by rw [hmod]; omega)]
        have hz : (⟨i.1 - t.1, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext (by simp <;> omega)
        have hs : (⟨(t.1 + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = i.succ := Fin.ext (by simp [hmod, hti])
        rw [hz, hs]; exact h0i
      · by_cases htk : t.1 < k
        · have hmod : (t.1 + 1) % (k + 1) = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
          dsimp only [c]; rw [dif_neg (by omega), dif_neg (by rw [hmod]; omega)]
          have := P.adj ⟨t.1, htk⟩
          convert this using 2 <;> exact Fin.ext (by simp [hmod])
        · have htk_eq : t.1 = k := by omega
          have hmod : (t.1 + 1) % (k + 1) = 0 := by rw [htk_eq, Nat.mod_self]
          dsimp only [c]; rw [dif_neg (by omega), dif_pos (by rw [hmod]; omega)]
          convert hik.symm using 2 <;> (apply Fin.ext; simp [Fin.last, htk_eq, hmod] <;> omega)
  exact ⟨by omega, c, hcinj, hcadj⟩

private def cycleVec_of_path_ends_nc5 {W : Type*} {H : SimpleGraph W} {k : ℕ} (hk : 2 ≤ k) (P : PathVec H k)
    (h0k : H.Adj (P.f 0) (P.f (Fin.last k))) : CycleVec H (k + 1) :=
  ⟨by omega, P.f, P.inj, fun t => by
    by_cases htk : t.1 < k
    · have hmod : (t.1 + 1) % (k + 1) = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
      convert P.adj ⟨t.1, htk⟩ using 2 <;> (apply Fin.ext; simp [hmod, Fin.succ])
    · have htk_eq : t.1 = k := by omega
      have hmod : (t.1 + 1) % (k + 1) = 0 := by rw [htk_eq, Nat.mod_self]
      convert h0k.symm using 2 <;> (apply Fin.ext; simp [Fin.last, htk_eq, hmod] <;> omega)⟩

private lemma bool4_forced_nc5 :
    ∀ b1 b2 b3 b4 : Bool,
      ((if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0) + (if b4 then 1 else 0) + 1 = 3) →
      (1 + (if b1 then 1 else 0) + (if b2 || !b1 then 1 else 0) + (if b3 || !b2 then 1 else 0) +
        (if b4 || !b3 then 1 else 0) + (if !b4 then 1 else 0) + 1 ≤ 4) →
      b1 = false ∧ b2 = true ∧ b3 = false ∧ b4 = true := by
  decide


private lemma seven_path_forced_n0_nc5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hC7 : 7 ≤ C.card)
    (hdegC : ∀ v ∈ C, 3 ≤ (G.neighborFinset v ∩ C).card)
    (hdeg3_le4 : (C.filter (fun v => (G.neighborFinset v ∩ C).card = 3)).card ≤ 4)
    (hno_cyc7 : ¬ Nonempty (CycleVec (G.induce (C : Set V)) 7))
    (P : PathVec (G.induce (C : Set V)) 6)
    (hmax : ∀ k', PathVec (G.induce (C : Set V)) k' → k' ≤ 6) :
    (G.induce (C : Set V)).degree (P.f 0) = 3 ∧
    (G.induce (C : Set V)).degree (P.f (Fin.last 6)) = 3 ∧
    (∀ i : Fin 6, (G.induce (C : Set V)).Adj (P.f 0) (P.f i.succ) ↔ (i.1 = 0 ∨ i.1 = 2 ∨ i.1 = 4)) ∧
    (∀ i : Fin 6, (G.induce (C : Set V)).Adj (P.f i.castSucc) (P.f (Fin.last 6)) ↔ (i.1 = 1 ∨ i.1 = 3 ∨ i.1 = 5)) := by
  let H := G.induce (C : Set V)
  have hH_min : ∀ u : (C : Set V), 3 ≤ H.degree u := fun u => by
    rw [induce_deg_eq_inter_nc5]; exact hdegC u.1 u.2
  have hdeg3_H : ∀ (Q : PathVec H 6), H.degree (Q.f 0) = 3 ∧ H.degree (Q.f (Fin.last 6)) = 3 := fun Q => by
    have h0_in : ∀ u, H.Adj (Q.f 0) u → u ∈ Set.range Q.f := fun u hu => by
      by_contra hnot; exact max_path_not_adj_outside_start Q hmax hnot hu
    have h6_in : ∀ u, H.Adj (Q.f (Fin.last 6)) u → u ∈ Set.range Q.f := fun u hu => by
      by_contra hnot
      have hrev_not : u ∉ Set.range Q.reverse.f := fun ⟨t, ht⟩ => hnot ⟨t.rev, ht⟩
      have hrev_adj : H.Adj (Q.reverse.f 0) u := by rw [Q.reverse_zero]; exact hu
      exact max_path_not_adj_outside_start Q.reverse hmax hrev_not hrev_adj
    have hsum_le6 : H.degree (Q.f 0) + H.degree (Q.f (Fin.last 6)) ≤ 6 := by
      by_contra hgt
      obtain ⟨i, h0i, hik⟩ := ore_pigeonhole_on_path H Q h0_in h6_in (by omega)
      exact hno_cyc7 ⟨cycleVec_of_path_close_nc5 (by omega) Q i h0i hik⟩
    have h0 := hH_min (Q.f 0); have h6 := hH_min (Q.f (Fin.last 6)); omega
  let N0 : Finset (Fin 6) := Finset.univ.filter (fun i => H.Adj (P.f 0) (P.f i.succ))
  let M6 : Finset (Fin 6) := Finset.univ.filter (fun i => H.Adj (P.f i.castSucc) (P.f (Fin.last 6)))
  have hP_deg3 := hdeg3_H P
  have h0_in_P : ∀ u, H.Adj (P.f 0) u → u ∈ Set.range P.f := fun u hu => by
    by_contra hnot; exact max_path_not_adj_outside_start P hmax hnot hu
  have h6_in_P : ∀ u, H.Adj (P.f (Fin.last 6)) u → u ∈ Set.range P.f := fun u hu => by
    by_contra hnot
    have hrev_not : u ∉ Set.range P.reverse.f := fun ⟨t, ht⟩ => hnot ⟨t.rev, ht⟩
    have hrev_adj : H.Adj (P.reverse.f 0) u := by rw [P.reverse_zero]; exact hu
    exact max_path_not_adj_outside_start P.reverse hmax hrev_not hrev_adj
  have hN0_card : N0.card = 3 := by
    have hsub : N0.image (fun i : Fin 6 => P.f i.succ) ⊆ H.neighborFinset (P.f 0) := fun u hu => by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hu; exact (H.mem_neighborFinset _ _).mpr (mem_filter.mp hi).2
    have h1 := card_le_card hsub
    rw [card_image_of_injective _ (fun a b h => Fin.succ_injective _ (P.inj h)), H.card_neighborFinset_eq_degree, hP_deg3.1] at h1
    have hsub2 : H.neighborFinset (P.f 0) ⊆ N0.image (fun i : Fin 6 => P.f i.succ) := fun u hu => by
      have huadj := (H.mem_neighborFinset _ _).mp hu
      obtain ⟨j, rfl⟩ := h0_in_P u huadj
      have hj0 : j.1 ≠ 0 := fun h => huadj.ne (congrArg P.f (Fin.ext (by simp [h])))
      refine mem_image.mpr ⟨⟨j.1 - 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · have : (⟨j.1 - 1, by omega⟩ : Fin 6).succ = j := Fin.ext (by simp; omega)
        rwa [this]
      · exact congrArg P.f (Fin.ext (by simp; omega))
    have h2 := card_le_card hsub2
    rw [card_image_of_injective _ (fun a b h => Fin.succ_injective _ (P.inj h)), H.card_neighborFinset_eq_degree, hP_deg3.1] at h2
    omega
  have hM6_card : M6.card = 3 := by
    have hsub : M6.image (fun i : Fin 6 => P.f i.castSucc) ⊆ H.neighborFinset (P.f (Fin.last 6)) := fun u hu => by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hu; exact (H.mem_neighborFinset _ _).mpr (mem_filter.mp hi).2.symm
    have h1 := card_le_card hsub
    rw [card_image_of_injective _ (fun a b h => Fin.castSucc_injective _ (P.inj h)), H.card_neighborFinset_eq_degree, hP_deg3.2] at h1
    have hsub2 : H.neighborFinset (P.f (Fin.last 6)) ⊆ M6.image (fun i : Fin 6 => P.f i.castSucc) := fun u hu => by
      have huadj := (H.mem_neighborFinset _ _).mp hu
      obtain ⟨j, rfl⟩ := h6_in_P u huadj
      have hj6 : j.1 ≠ 6 := fun h => huadj.ne (congrArg P.f (Fin.ext (by simp [Fin.last, h])))
      refine mem_image.mpr ⟨⟨j.1, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      exact huadj.symm
    have h2 := card_le_card hsub2
    rw [card_image_of_injective _ (fun a b h => Fin.castSucc_injective _ (P.inj h)), H.card_neighborFinset_eq_degree, hP_deg3.2] at h2
    omega
  have hdisj_NM : Disjoint N0 M6 := Finset.disjoint_left.mpr fun i h1 h2 =>
    hno_cyc7 ⟨cycleVec_of_path_close_nc5 (by omega) P i (mem_filter.mp h1).2 (mem_filter.mp h2).2⟩
  have hM6_compl : M6 = Finset.univ \ N0 := by
    refine eq_of_subset_of_card_le (fun i hi => mem_sdiff.mpr ⟨mem_univ i, fun h => (Finset.disjoint_left.mp hdisj_NM) h hi⟩) ?_
    rw [card_sdiff, inter_eq_left.mpr (subset_univ _), card_univ, Fintype.card_fin]; omega
  have h0_in_N0 : (0 : Fin 6) ∈ N0 := mem_filter.mpr ⟨mem_univ _, P.adj 0⟩
  have h5_in_M6 : (5 : Fin 6) ∈ M6 := mem_filter.mpr ⟨mem_univ _, by
    have := P.adj 5; convert this using 2; exact Fin.ext (by simp [Fin.last])⟩
  have h5_not_N0 : (5 : Fin 6) ∉ N0 := fun h => (Finset.disjoint_left.mp hdisj_NM) h h5_in_M6
  have ha_deg3 : ∀ a ∈ N0, H.degree (P.f a.castSucc) = 3 := fun a ha => by
    obtain ⟨Q, hQ0, _, _⟩ := pathVec_flip_left_nc5 P a (mem_filter.mp ha).2
    have h := hdeg3_H Q
    rw [hQ0] at h; exact h.1
  have hb_deg3 : ∀ b ∈ M6, H.degree (P.f b.succ) = 3 := fun b hb => by
    obtain ⟨Q, _, hQ6, _⟩ := pathVec_flip_right_nc5 P b (mem_filter.mp hb).2
    have h := hdeg3_H Q
    rw [hQ6] at h; exact h.2
  let b1 : Bool := decide ((1 : Fin 6) ∈ N0)
  let b2 : Bool := decide ((2 : Fin 6) ∈ N0)
  let b3 : Bool := decide ((3 : Fin 6) ∈ N0)
  let b4 : Bool := decide ((4 : Fin 6) ∈ N0)
  have hN0_sum : (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0) + (if b4 then 1 else 0) + 1 = 3 := by
    have hsplit : N0.card = ∑ i : Fin 6, if i ∈ N0 then 1 else 0 := by rw [← card_filter]; simp [filter_mem_eq_inter]
    rw [Fin.sum_univ_six] at hsplit
    have h0' : (0 : Fin 6) ∈ N0 := h0_in_N0
    have h5' : (5 : Fin 6) ∉ N0 := h5_not_N0
    simp only [h0', h5', ↓reduceIte] at hsplit
    dsimp only [b1, b2, b3, b4]
    simp only [decide_eq_true_eq]
    omega
  have hdeg3_count : 1 + (if b1 then 1 else 0) + (if b2 || !b1 then 1 else 0) + (if b3 || !b2 then 1 else 0) +
      (if b4 || !b3 then 1 else 0) + (if !b4 then 1 else 0) + 1 ≤ 4 := by
    let D3 : Finset (Fin 7) := Finset.univ.filter (fun t => H.degree (P.f t) = 3)
    have hD3_le4 : D3.card ≤ 4 := by
      have hsub : D3.image (fun t => (P.f t).1) ⊆ C.filter (fun v => (G.neighborFinset v ∩ C).card = 3) := fun v hv => by
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hv
        refine mem_filter.mpr ⟨(P.f t).2, ?_⟩
        rw [← induce_deg_eq_inter_nc5]; exact (mem_filter.mp ht).2
      have h1 := card_le_card hsub
      rw [card_image_of_injective _ (fun a b h => P.inj (Subtype.ext h))] at h1
      omega
    have hD3_mem : ∀ t : Fin 7, (if t ∈ D3 then 1 else 0) = 1 → t ∈ D3 := fun t h => by split_ifs at h with ht; exact ht
    have h0D : (0 : Fin 7) ∈ D3 := mem_filter.mpr ⟨mem_univ _, hP_deg3.1⟩
    have h6D : (6 : Fin 7) ∈ D3 := mem_filter.mpr ⟨mem_univ _, hP_deg3.2⟩
    have h1D : (b1 = true) → (1 : Fin 7) ∈ D3 := fun h => mem_filter.mpr ⟨mem_univ _, ha_deg3 1 (of_decide_eq_true h)⟩
    have h2D : (b2 || !b1) = true → (2 : Fin 7) ∈ D3 := fun h => by
      rcases Bool.or_eq_true _ _ |>.mp h with h2 | hb1
      · exact mem_filter.mpr ⟨mem_univ _, ha_deg3 2 (of_decide_eq_true h2)⟩
      · have h1m : (1 : Fin 6) ∈ M6 := hM6_compl ▸ mem_sdiff.mpr ⟨mem_univ _, fun h' => by simp [b1, h'] at hb1⟩
        exact mem_filter.mpr ⟨mem_univ _, hb_deg3 1 h1m⟩
    have h3D : (b3 || !b2) = true → (3 : Fin 7) ∈ D3 := fun h => by
      rcases Bool.or_eq_true _ _ |>.mp h with h3 | hb2
      · exact mem_filter.mpr ⟨mem_univ _, ha_deg3 3 (of_decide_eq_true h3)⟩
      · have h2m : (2 : Fin 6) ∈ M6 := hM6_compl ▸ mem_sdiff.mpr ⟨mem_univ _, fun h' => by simp [b2, h'] at hb2⟩
        exact mem_filter.mpr ⟨mem_univ _, hb_deg3 2 h2m⟩
    have h4D : (b4 || !b3) = true → (4 : Fin 7) ∈ D3 := fun h => by
      rcases Bool.or_eq_true _ _ |>.mp h with h4 | hb3
      · exact mem_filter.mpr ⟨mem_univ _, ha_deg3 4 (of_decide_eq_true h4)⟩
      · have h3m : (3 : Fin 6) ∈ M6 := hM6_compl ▸ mem_sdiff.mpr ⟨mem_univ _, fun h' => by simp [b3, h'] at hb3⟩
        exact mem_filter.mpr ⟨mem_univ _, hb_deg3 3 h3m⟩
    have h5D : (!b4) = true → (5 : Fin 7) ∈ D3 := fun h => by
      have h4m : (4 : Fin 6) ∈ M6 := hM6_compl ▸ mem_sdiff.mpr ⟨mem_univ _, fun h' => by simp [b4, h'] at h⟩
      exact mem_filter.mpr ⟨mem_univ _, hb_deg3 4 h4m⟩
    have hsum7 : D3.card = ∑ t : Fin 7, if t ∈ D3 then 1 else 0 := by rw [← card_filter]; simp [filter_mem_eq_inter]
    rw [Fin.sum_univ_seven] at hsum7
    have c0 : 1 ≤ if (0 : Fin 7) ∈ D3 then 1 else 0 := by simp [h0D]
    have c6 : 1 ≤ if (6 : Fin 7) ∈ D3 then 1 else 0 := by simp [h6D]
    have c1 : (if b1 then 1 else 0) ≤ if (1 : Fin 7) ∈ D3 then 1 else 0 := by cases hb : b1; simp; simp [h1D hb]
    have c2 : (if b2 || !b1 then 1 else 0) ≤ if (2 : Fin 7) ∈ D3 then 1 else 0 := by cases hb : b2 || !b1; simp; simp [h2D hb]
    have c3 : (if b3 || !b2 then 1 else 0) ≤ if (3 : Fin 7) ∈ D3 then 1 else 0 := by cases hb : b3 || !b2; simp; simp [h3D hb]
    have c4 : (if b4 || !b3 then 1 else 0) ≤ if (4 : Fin 7) ∈ D3 then 1 else 0 := by cases hb : b4 || !b3; simp; simp [h4D hb]
    have c5 : (if !b4 then 1 else 0) ≤ if (5 : Fin 7) ∈ D3 then 1 else 0 := by cases hb : !b4; simp; simp [h5D hb]
    omega
  obtain ⟨hb1, hb2, hb3, hb4⟩ := bool4_forced_nc5 b1 b2 b3 b4 hN0_sum hdeg3_count
  have hN0_iff : ∀ i : Fin 6, H.Adj (P.f 0) (P.f i.succ) ↔ (i.1 = 0 ∨ i.1 = 2 ∨ i.1 = 4) := fun i => by
    fin_cases i
    · exact iff_of_true (mem_filter.mp h0_in_N0).2 (Or.inl rfl)
    · exact iff_of_false (fun h => by have : b1 = true := decide_eq_true (mem_filter.mpr ⟨mem_univ _, h⟩); rw [hb1] at this; contradiction) (by decide)
    · exact iff_of_true (mem_filter.mp (of_decide_eq_true hb2)).2 (Or.inr (Or.inl rfl))
    · exact iff_of_false (fun h => by have : b3 = true := decide_eq_true (mem_filter.mpr ⟨mem_univ _, h⟩); rw [hb3] at this; contradiction) (by decide)
    · exact iff_of_true (mem_filter.mp (of_decide_eq_true hb4)).2 (Or.inr (Or.inr rfl))
    · exact iff_of_false (fun h => h5_not_N0 (mem_filter.mpr ⟨mem_univ _, h⟩)) (by decide)
  refine ⟨hP_deg3.1, hP_deg3.2, hN0_iff, fun i => ?_⟩
  have hM6_iff : i ∈ M6 ↔ i ∉ N0 := by rw [hM6_compl, mem_sdiff]; simp
  rw [show H.Adj (P.f i.castSucc) (P.f (Fin.last 6)) ↔ i ∈ M6 from by simp [M6], hM6_iff]
  have hmem : i ∈ N0 ↔ H.Adj (P.f 0) (P.f i.succ) := by simp [N0]
  rw [hmem, hN0_iff i]
  omega


/-- Convert a spanning `induce`-path on `C` into a path in `G`. -/
private lemma nc5_toG {G : SimpleGraph V} (C : Finset V)
    (P : PathVec (G.induce (C : Set V)) 6) :
    ∃ Q : PathVec G 6, ∀ i, Q.f i = (P.f i).1 := by
  refine ⟨⟨fun i => (P.f i).1, fun a b h => P.inj (Subtype.ext h),
    fun t => P.adj t⟩, fun i => rfl⟩

/-! ## Part 2 — endpoints of spanning paths and the strengthened `P7u` -/

/-- In a `7`-vertex fibre with internal minimum degree `≥ 3` and **no** Hamiltonian
cycle, both endpoints of every spanning path have internal degree `3`. -/
theorem nc5_span_path_ends_deg3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hC7 : C.card = 7)
    (hdeg : ∀ v ∈ C, 3 ≤ (G.neighborFinset v ∩ C).card)
    (hnocyc : ¬ Nonempty (CycleVec (G.induce (C : Set V)) 7))
    (hmax : ∀ k', PathVec (G.induce (C : Set V)) k' → k' ≤ 6)
    (Q : PathVec (G.induce (C : Set V)) 6) :
    (G.induce (C : Set V)).degree (Q.f 0) = 3 ∧
    (G.induce (C : Set V)).degree (Q.f (Fin.last 6)) = 3 := by
  classical
  let H := G.induce (C : Set V)
  have hH_min : ∀ u : (C : Set V), 3 ≤ H.degree u := fun u => by
    rw [induce_deg_eq_inter_nc5]; exact hdeg u.1 u.2
  have hhead : ∀ (Q : PathVec H 6), H.degree (Q.f 0) = 3 := by
    intro Q
    have h0_in : ∀ u, H.Adj (Q.f 0) u → u ∈ Set.range Q.f := fun u hu => by
      by_contra hnot; exact max_path_not_adj_outside_start Q hmax hnot hu
    have h6_in : ∀ u, H.Adj (Q.f (Fin.last 6)) u → u ∈ Set.range Q.f := fun u hu => by
      by_contra hnot
      have hrev_not : u ∉ Set.range Q.reverse.f := fun ⟨t, ht⟩ => hnot ⟨t.rev, ht⟩
      have hrev_adj : H.Adj (Q.reverse.f 0) u := by rw [Q.reverse_zero]; exact hu
      exact max_path_not_adj_outside_start Q.reverse hmax hrev_not hrev_adj
    have h0 := hH_min (Q.f 0)
    have h6 := hH_min (Q.f (Fin.last 6))
    by_contra hne
    have hge : 4 ≤ H.degree (Q.f 0) := by omega
    have hsum : 6 + 1 ≤ H.degree (Q.f 0) + H.degree (Q.f (Fin.last 6)) := by omega
    obtain ⟨i, h0i, hik⟩ := ore_pigeonhole_on_path H Q h0_in h6_in hsum
    exact hnocyc ⟨cycleVec_of_path_close_nc5 (by omega : 2 ≤ 6) Q i h0i hik⟩
  refine ⟨hhead Q, ?_⟩
  have h := hhead Q.reverse
  rw [PathVec.reverse_zero] at h
  exact h

/-- Forced pattern with `|D3| ≤ 4` and no Hamiltonian cycle: the four vertices
`p0, p2, p4, p6` of the pattern are exactly `D3`; each `t : Fin 4` indexes one of them
(`2 * t`) and each is the head of a spanning path of the fibre. -/
private lemma seven_pattern (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hC7 : C.card = 7)
    (hdeg : ∀ v ∈ C, 3 ≤ (G.neighborFinset v ∩ C).card)
    (hD3le4 : (C.filter (fun v => (G.neighborFinset v ∩ C).card = 3)).card ≤ 4)
    (hnocyc : ¬ Nonempty (CycleVec (G.induce (C : Set V)) 7))
    (P : PathVec (G.induce (C : Set V)) 6)
    (hmax : ∀ k', PathVec (G.induce (C : Set V)) k' → k' ≤ 6) :
    (C.filter (fun v => (G.neighborFinset v ∩ C).card = 3)).card = 4 ∧
      (∀ v ∈ C.filter (fun v => (G.neighborFinset v ∩ C).card = 3),
          ∃ t : Fin 4, (P.f (⟨2 * t.1, by omega⟩ : Fin 7)).1 = v) ∧
      (∀ t : Fin 4, ∃ Q : PathVec G 6,
          Q.f 0 = (P.f (⟨2 * t.1, by omega⟩ : Fin 7)).1 ∧ ∀ i, Q.f i ∈ C) := by
  classical
  let H := G.induce (C : Set V)
  have hHdeg : ∀ u : (C : Set V), H.degree u = (G.neighborFinset u.1 ∩ C).card :=
    fun u => induce_deg_eq_inter_nc5 G C u
  obtain ⟨hdeg0, hdeg6, hN0, hM6⟩ :=
    seven_path_forced_n0_nc5 G C (by omega) hdeg hD3le4 hnocyc P hmax
  have hend0 := (nc5_span_path_ends_deg3 G C hC7 hdeg hnocyc hmax P).1
  have hend6 := (nc5_span_path_ends_deg3 G C hC7 hdeg hnocyc hmax P).2
  have h2adj : H.Adj (P.f 0) (P.f (⟨2, by decide⟩ : Fin 6).succ) :=
    (hN0 ⟨2, by decide⟩).mpr (by decide)
  obtain ⟨Q2, hQ20, -, -⟩ := pathVec_flip_left_nc5 P ⟨2, by decide⟩ h2adj
  have h4adj : H.Adj (P.f 0) (P.f (⟨4, by decide⟩ : Fin 6).succ) :=
    (hN0 ⟨4, by decide⟩).mpr (by decide)
  obtain ⟨Q4, hQ40, -, -⟩ := pathVec_flip_left_nc5 P ⟨4, by decide⟩ h4adj
  have hcast2 : (⟨2, by decide⟩ : Fin 6).castSucc = (⟨2, by omega⟩ : Fin 7) := Fin.ext rfl
  have hcast4 : (⟨4, by decide⟩ : Fin 6).castSucc = (⟨4, by omega⟩ : Fin 7) := Fin.ext rfl
  have h0deg : (G.neighborFinset (P.f (⟨0, by omega⟩ : Fin 7)).1 ∩ C).card = 3 := by
    have h1 : H.degree (P.f (⟨0, by omega⟩ : Fin 7)) = 3 := hend0
    rw [hHdeg (P.f (⟨0, by omega⟩ : Fin 7))] at h1
    exact h1
  have h6deg : (G.neighborFinset (P.f (Fin.last 6)).1 ∩ C).card = 3 := by
    have h1 : H.degree (P.f (Fin.last 6)) = 3 := hend6
    rw [hHdeg (P.f (Fin.last 6))] at h1
    exact h1
  have h2deg : (G.neighborFinset (P.f (⟨2, by omega⟩ : Fin 7)).1 ∩ C).card = 3 := by
    have h1 : H.degree (Q2.f 0) = 3 := (nc5_span_path_ends_deg3 G C hC7 hdeg hnocyc hmax Q2).1
    rw [hQ20, hcast2] at h1
    rw [hHdeg (P.f (⟨2, by omega⟩ : Fin 7))] at h1
    exact h1
  have h4deg : (G.neighborFinset (P.f (⟨4, by omega⟩ : Fin 7)).1 ∩ C).card = 3 := by
    have h1 : H.degree (Q4.f 0) = 3 := (nc5_span_path_ends_deg3 G C hC7 hdeg hnocyc hmax Q4).1
    rw [hQ40, hcast4] at h1
    rw [hHdeg (P.f (⟨4, by omega⟩ : Fin 7))] at h1
    exact h1
  have hmem : ∀ t : Fin 4, (P.f (⟨2 * t.1, by omega⟩ : Fin 7)).1 ∈
      C.filter (fun v => (G.neighborFinset v ∩ C).card = 3) := by
    intro t
    refine Finset.mem_filter.mpr ⟨(P.f _).2, ?_⟩
    have ht : t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 := by omega
    rcases ht with h | h | h | h
    · have hj : (⟨2 * t.1, by omega⟩ : Fin 7) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hj]; exact h0deg
    · have hj : (⟨2 * t.1, by omega⟩ : Fin 7) = ⟨2, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hj]; exact h2deg
    · have hj : (⟨2 * t.1, by omega⟩ : Fin 7) = ⟨4, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hj]; exact h4deg
    · have hj : (⟨2 * t.1, by omega⟩ : Fin 7) = Fin.last 6 :=
        Fin.ext (by dsimp [Fin.last]; omega)
      rw [hj]; exact h6deg
  let DD : Finset V := C.filter (fun v => (G.neighborFinset v ∩ C).card = 3)
  have hinj4 : Function.Injective (fun t : Fin 4 =>
      (⟨(P.f (⟨2 * t.1, by omega⟩ : Fin 7)).1, hmem t⟩ : {v // v ∈ DD})) := by
    intro t t' ht
    have ht' := congrArg (fun z : {v // v ∈ DD} => z.1) ht
    have hv : (P.f (⟨2 * t.1, by omega⟩ : Fin 7)).1 =
        (P.f (⟨2 * t'.1, by omega⟩ : Fin 7)).1 := ht'
    have hi := P.inj (Subtype.ext hv)
    have hv2 := congrArg Fin.val hi
    dsimp only at hv2
    exact Fin.ext (by omega)
  have hcard_ge : 4 ≤ DD.card := by
    have h := Fintype.card_le_of_injective _ hinj4
    rw [Fintype.card_fin] at h
    rwa [Fintype.card_coe DD] at h
  have hD3le4' : DD.card ≤ 4 := hD3le4
  have hcard_eq : DD.card = 4 := by omega
  have hsurj : ∀ v ∈ DD, ∃ t : Fin 4, (P.f (⟨2 * t.1, by omega⟩ : Fin 7)).1 = v := by
    intro v hv
    have hbij : Function.Bijective (fun t : Fin 4 =>
        (⟨(P.f (⟨2 * t.1, by omega⟩ : Fin 7)).1, hmem t⟩ : {v // v ∈ DD})) := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨hinj4, ?_⟩
      rw [Fintype.card_fin, Fintype.card_coe, hcard_eq]
    obtain ⟨t, ht⟩ := hbij.2 ⟨v, hv⟩
    exact ⟨t, congrArg Subtype.val ht⟩
  have hpaths : ∀ t : Fin 4, ∃ Q : PathVec G 6,
      Q.f 0 = (P.f (⟨2 * t.1, by omega⟩ : Fin 7)).1 ∧ ∀ i, Q.f i ∈ C := by
    intro t
    have ht : t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 := by omega
    rcases ht with h | h | h | h
    · obtain ⟨Q, hQ⟩ := nc5_toG C P
      have hj : (⟨2 * t.1, by omega⟩ : Fin 7) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      have h0 : (⟨0, by omega⟩ : Fin 7) = (0 : Fin 7) := Fin.ext rfl
      refine ⟨Q, ?_, fun i => by rw [hQ i]; exact (P.f i).2⟩
      rw [hQ 0, hj, h0]
    · obtain ⟨Q, hQ⟩ := nc5_toG C Q2
      have hj : Q2.f 0 = P.f (⟨2, by omega⟩ : Fin 7) := by rw [hQ20, hcast2]
      have hj' : (⟨2 * t.1, by omega⟩ : Fin 7) = ⟨2, by omega⟩ := Fin.ext (by dsimp; omega)
      refine ⟨Q, ?_, fun i => by rw [hQ i]; exact (Q2.f i).2⟩
      rw [hQ 0, hj, hj']
    · obtain ⟨Q, hQ⟩ := nc5_toG C Q4
      have hj : Q4.f 0 = P.f (⟨4, by omega⟩ : Fin 7) := by rw [hQ40, hcast4]
      have hj' : (⟨2 * t.1, by omega⟩ : Fin 7) = ⟨4, by omega⟩ := Fin.ext (by dsimp; omega)
      refine ⟨Q, ?_, fun i => by rw [hQ i]; exact (Q4.f i).2⟩
      rw [hQ 0, hj, hj']
    · obtain ⟨Q, hQ⟩ := nc5_toG C P.reverse
      have hj : (P.reverse.f 0).1 = (P.f (Fin.last 6)).1 := by rw [PathVec.reverse_zero]
      have hj' : (⟨2 * t.1, by omega⟩ : Fin 7) = Fin.last 6 :=
        Fin.ext (by dsimp [Fin.last]; omega)
      refine ⟨Q, ?_, fun i => by rw [hQ i]; exact (P.reverse.f i).2⟩
      rw [hQ 0, hj, hj']
  exact ⟨hcard_eq, hsurj, hpaths⟩

/-- In a `7`-vertex fibre with internal minimum degree `≥ 3` and no Hamiltonian cycle,
at least `4` vertices have internal degree `3`. -/
theorem nc5_D3_ge4 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hC7 : C.card = 7)
    (hdeg : ∀ v ∈ C, 3 ≤ (G.neighborFinset v ∩ C).card)
    (hnocyc : ¬ Nonempty (CycleVec (G.induce (C : Set V)) 7)) :
    4 ≤ (C.filter (fun v => (G.neighborFinset v ∩ C).card = 3)).card := by
  classical
  by_contra hlt
  have hD3le4 : (C.filter (fun v => (G.neighborFinset v ∩ C).card = 3)).card ≤ 4 := by omega
  let H := G.induce (C : Set V)
  have hcardC : Fintype.card (C : Set V) = 7 := (Fintype.card_coe C).trans hC7
  have hCconn : H.Connected := nc4_induce_connected_le7 G C (by omega) (by omega) hdeg
  haveI : Nonempty (C : Set V) := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
    exact ⟨⟨x, hx⟩⟩
  obtain ⟨k, P0, hmax0⟩ := exists_max_pathVec H
  have hk_ge6 : 6 ≤ k := max_path_len_ge6_of_deg3_nc5 G C (by omega) hCconn hdeg P0 hmax0
  have hk_le6 : k ≤ 6 := by
    have h1 := Fintype.card_le_of_injective P0.f P0.inj
    rw [Fintype.card_fin, hcardC] at h1
    omega
  have hk6 : k = 6 := by omega
  subst hk6
  obtain ⟨hcard_eq, -, -⟩ := seven_pattern G C hC7 hdeg hD3le4 hnocyc P0 hmax0
  omega

/-- **`P7u` (case `|D3| ≤ 4`)** — strengthened `7`-fibre anchored-endpoint lemma:
`C` a `7`-vertex fibre with internal `δ ≥ 3` and `|D3| ≤ 4`; `Au, Az ⊆ C` disjoint
nonempty with `|Az| ≤ 3` and `deg_C v + [v ∈ Au] + [v ∈ Az] ≥ 4` for all `v ∈ C`.
Then some `a ∈ Au` is the head of a spanning path of `C`. -/
theorem nc5_P7u_le4 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hC7 : C.card = 7)
    (hdeg : ∀ v ∈ C, 3 ≤ (G.neighborFinset v ∩ C).card)
    (hD3le4 : (C.filter (fun v => (G.neighborFinset v ∩ C).card = 3)).card ≤ 4)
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
  · have hcardC : Fintype.card (C : Set V) = 7 := (Fintype.card_coe C).trans hC7
    have hCconn : H.Connected := nc4_induce_connected_le7 G C (by omega) (by omega) hdeg
    haveI : Nonempty (C : Set V) := by
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
      exact ⟨⟨x, hx⟩⟩
    obtain ⟨k, P0, hmax0⟩ := exists_max_pathVec H
    have hk_ge6 : 6 ≤ k := max_path_len_ge6_of_deg3_nc5 G C (by omega) hCconn hdeg P0 hmax0
    have hk_le6 : k ≤ 6 := by
      have h1 := Fintype.card_le_of_injective P0.f P0.inj
      rw [Fintype.card_fin, hcardC] at h1
      omega
    have hk6 : k = 6 := by omega
    subst hk6
    obtain ⟨hcard_eq, hsurj, hpaths⟩ := seven_pattern G C hC7 hdeg hD3le4 hcyc P0 hmax0
    let D3 : Finset V := C.filter (fun v => (G.neighborFinset v ∩ C).card = 3)
    have hD3card : D3.card = 4 := hcard_eq
    have hD3sub : D3 ⊆ Au ∪ Az := by
      intro v hv
      obtain ⟨hvC, h3⟩ := Finset.mem_filter.mp hv
      have h := hsum v hvC
      by_contra hcon
      rw [Finset.mem_union, not_or] at hcon
      obtain ⟨h1, h2⟩ := hcon
      rw [if_neg h1, if_neg h2] at h
      omega
    have hcount : 1 ≤ (Au ∩ D3).card := by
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
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (Au ∩ D3).card)
    obtain ⟨haA, haD3⟩ := Finset.mem_inter.mp ha
    obtain ⟨t, ht⟩ := hsurj a haD3
    obtain ⟨Q, hQ0, hQm⟩ := hpaths t
    exact ⟨a, haA, Q, by rw [hQ0, ht], hQm⟩

/-- **`P7u` when `D3 ⊆ Au`** (any `|D3|`): then `nc4_P7` applies directly with `A = Au`. -/
theorem nc5_P7u_of_D3sub (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (hC7 : C.card = 7)
    (hdeg : ∀ v ∈ C, 3 ≤ (G.neighborFinset v ∩ C).card)
    (Au : Finset V) (hAuC : Au ⊆ C) (hAune : Au.Nonempty)
    (hD3 : ∀ v ∈ C, (G.neighborFinset v ∩ C).card = 3 → v ∈ Au) :
    ∃ a ∈ Au, ∃ P : PathVec G 6, P.f 0 = a ∧ ∀ i, P.f i ∈ C := by
  classical
  refine nc4_P7 G C hC7 hdeg Au hAuC hAune ?_
  intro v hv
  by_cases h3 : (G.neighborFinset v ∩ C).card = 3
  · rw [if_pos (hD3 v hv h3)]; omega
  · have h4 : 4 ≤ (G.neighborFinset v ∩ C).card := by
      have := hdeg v hv; omega
    split_ifs <;> omega

#print axioms WOWII190.nc5_span_path_ends_deg3
#print axioms WOWII190.nc5_D3_ge4
#print axioms WOWII190.nc5_P7u_le4
#print axioms WOWII190.nc5_P7u_of_D3sub

end WOWII190
