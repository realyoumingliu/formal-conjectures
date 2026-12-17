import WOWII190.OreTraceable

/-!
# `Theorem_S3_N7N8.lean` — Unconditional `s = 3`, `n ∈ {7, 8}` Closure (0 sorry / 0 custom axioms / NO `IsOneTough` / NO `native_decide`)

Pure longest-path (`PathVec G k`) + 1/2-vertex CDS hand proofs:

1. `delZ_s3_n7_traceable`:
   For any connected 7-vertex graph `G` with `∃ z, ∀ v ≠ z, 3 ≤ G.degree v`, `IsTraceable G` holds
   unconditionally (no `IsOneTough`, no `Ls` hypothesis).
2. `traceable_of_seven_lowdeg_two`:
   For any connected 7-vertex graph `G` with `δ(G) ≥ 2` and at most 2 vertices of degree 2,
   `IsTraceable G` holds unconditionally. (This is the exact 7-vertex `G' = G - z` theorem verified
   over 832,696 graphs in `s3_n8_trace_and_a0_u4.md`.)
3. `delZ_s3_n8_or_ls6` & `delZ_s3_n8_traceable_of_ls_lt6` & `delZ_s3_n8_conjecture190`:
   For any connected 8-vertex graph `G` with `∃ z, ∀ v ≠ z, 3 ≤ G.degree v`,
   `IsTraceable G ∨ (6 : ℝ) ≤ Ls G` holds unconditionally (no `IsOneTough` needed!).
   Consequently, `Ls G < 6` (in particular `(Ls G + 1) / 2 ≤ 3`) implies `IsTraceable G`.
4. `delZ_s3_n8_counterexample`:
   Formal disproof of the overly strong unconditional `IsTraceable G` for `n = 8` without `Ls G < 6`:
   `K_{3,5} - 2e` on `Fin 8` is connected with `G.degree 7 = 1` and `∀ v ≠ 7, 3 ≤ G.degree v`,
   yet `¬ IsTraceable G` (its bipartite parts have sizes 3 and 5).
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## 1. General Longest-Path & CDS Primitives -/

omit [DecidableEq V] in
lemma degree_pos_of_connected [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (v : V) : 1 ≤ G.degree v := by
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨p⟩ := hConn v w
  cases p with
  | nil => exact absurd rfl hw.symm
  | @cons _ x _ hadj _ =>
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨x, (G.mem_neighborFinset v x).mpr hadj⟩

omit [Fintype V] [DecidableEq V] in
lemma max_path_not_adj_outside_end {G : SimpleGraph V} {k : ℕ} (P : PathVec G k)
    (hmax : ∀ k', PathVec G k' → k' ≤ k) {w : V} (hw : w ∉ Set.range P.f) :
    ¬ G.Adj (P.f (Fin.last k)) w := by
  have hrev_hw : w ∉ Set.range P.reverse.f := fun ⟨t, ht⟩ => hw ⟨t.rev, ht⟩
  intro hadj
  have hrev_adj : G.Adj (P.reverse.f 0) w := by rw [P.reverse_zero]; exact hadj
  exact max_path_not_adj_outside_start P.reverse hmax hrev_hw hrev_adj

omit [Fintype V] [DecidableEq V] in
lemma max_path_adj_mem_range_zero {G : SimpleGraph V} {k : ℕ} (P : PathVec G k)
    (hmax : ∀ k', PathVec G k' → k' ≤ k) {u : V} (hu : G.Adj (P.f 0) u) :
    u ∈ Set.range P.f := by
  by_contra hnot
  exact max_path_not_adj_outside_start P hmax hnot hu

omit [Fintype V] [DecidableEq V] in
lemma max_path_adj_mem_range_last {G : SimpleGraph V} {k : ℕ} (P : PathVec G k)
    (hmax : ∀ k', PathVec G k' → k' ≤ k) {u : V} (hu : G.Adj (P.f (Fin.last k)) u) :
    u ∈ Set.range P.f := by
  by_contra hnot
  exact max_path_not_adj_outside_end P hmax hnot hu

lemma max_path_deg_sum_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) {k : ℕ} (P : PathVec G k)
    (hmax : ∀ k', PathVec G k' → k' ≤ k) (hnotfull : k + 1 ≠ Fintype.card V) :
    2 ≤ k ∧ G.degree (P.f 0) + G.degree (P.f (Fin.last k)) ≤ k := by
  obtain ⟨mFin, w, hw, hmadj⟩ := exists_edge_from_path_outside G hConn P hnotfull
  have hm1 : 1 ≤ mFin.1 := by
    by_contra h0
    have hm0 : mFin = 0 := Fin.ext (by change mFin.1 = 0; omega)
    rw [hm0] at hmadj
    exact max_path_not_adj_outside_start P hmax hw hmadj
  have hmk : mFin.1 < k := by
    by_contra hge
    have hmk_eq : mFin = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
    rw [hmk_eq] at hmadj
    exact max_path_not_adj_outside_end P hmax hw hmadj
  refine ⟨by omega, ?_⟩
  by_contra hgt
  push Not at hgt
  obtain ⟨i, h0i, hik⟩ := ore_pigeonhole_on_path G P
    (fun u hu => max_path_adj_mem_range_zero P hmax hu)
    (fun u hu => max_path_adj_mem_range_last P hmax hu) (by omega)
  exact max_path_no_ore_swap P hmax hw mFin.2 hmadj i ⟨h0i, hik⟩

omit [Fintype V] [DecidableEq V] in
/-- Lemma A: An outside vertex `w` cannot be adjacent to two consecutive vertices of a max path. -/
lemma max_path_no_consec_adj {G : SimpleGraph V} {k : ℕ} (P : PathVec G k)
    (hmax : ∀ k', PathVec G k' → k' ≤ k) {w : V} (hw : w ∉ Set.range P.f)
    (i : Fin k) (h1 : G.Adj w (P.f i.castSucc)) (h2 : G.Adj w (P.f i.succ)) : False := by
  let g : Fin (k + 2) → V := fun t =>
    if ht1 : t.1 ≤ i.1 then P.f ⟨t.1, by omega⟩
    else if ht2 : t.1 = i.1 + 1 then w
    else P.f ⟨t.1 - 1, by omega⟩
  have hginj : Function.Injective g := by
    intro a b hab
    dsimp only [g] at hab
    split_ifs at hab with ha1 ha2 hb1 hb2 hb1 hb2 hb1 hb2
    · have h := congrArg Fin.val (P.inj hab); dsimp at h; exact Fin.ext (by omega)
    · exact absurd ⟨_, hab⟩ hw
    · have h := congrArg Fin.val (P.inj hab); dsimp at h; omega
    · exact absurd ⟨_, hab.symm⟩ hw
    · exact Fin.ext (by omega)
    · exact absurd ⟨_, hab.symm⟩ hw
    · have h := congrArg Fin.val (P.inj hab); dsimp at h; omega
    · exact absurd ⟨_, hab⟩ hw
    · have h := congrArg Fin.val (P.inj hab); dsimp at h; exact Fin.ext (by omega)
  have hgadj : ∀ t : Fin (k + 1), G.Adj (g t.castSucc) (g t.succ) := by
    intro t
    dsimp only [g]
    simp only [Fin.val_castSucc, Fin.val_succ]
    by_cases hlt : t.1 < i.1
    · have ha : t.1 ≤ i.1 := by omega
      have hb : t.1 + 1 ≤ i.1 := by omega
      rw [dif_pos ha, dif_pos hb]
      have := P.adj ⟨t.1, by omega⟩
      convert this using 2 <;> (apply Fin.ext; simp)
    · by_cases heq : t.1 = i.1
      · have ha : t.1 ≤ i.1 := by omega
        have hb1 : ¬ (t.1 + 1 ≤ i.1) := by omega
        have hb2 : t.1 + 1 = i.1 + 1 := by omega
        rw [dif_pos ha, dif_neg hb1, dif_pos hb2]
        convert h1.symm using 2; apply Fin.ext; simp [heq]
      · by_cases hsucc : t.1 = i.1 + 1
        · have ha1 : ¬ (t.1 ≤ i.1) := by omega
          have hb1 : ¬ (t.1 + 1 ≤ i.1) := by omega
          have hb2 : ¬ (t.1 + 1 = i.1 + 1) := by omega
          rw [dif_neg ha1, dif_pos hsucc, dif_neg hb1, dif_neg hb2]
          convert h2 using 2; apply Fin.ext; simp [hsucc]
        · have ha1 : ¬ (t.1 ≤ i.1) := by omega
          have ha2 : ¬ (t.1 = i.1 + 1) := by omega
          have hb1 : ¬ (t.1 + 1 ≤ i.1) := by omega
          have hb2 : ¬ (t.1 + 1 = i.1 + 1) := by omega
          rw [dif_neg ha1, dif_neg ha2, dif_neg hb1, dif_neg hb2]
          have := P.adj ⟨t.1 - 1, by omega⟩
          convert this using 2 <;> (apply Fin.ext; simp; try omega)
  have := hmax (k + 1) ⟨g, hginj, hgadj⟩
  omega

omit [Fintype V] [DecidableEq V] in
/-- Lemma B (left): If `u ~ w` are distinct outside vertices, `u ≁ P.f 1`. -/
lemma max_path_no_edge_out_one {G : SimpleGraph V} {k : ℕ} (P : PathVec G k)
    (hmax : ∀ k', PathVec G k' → k' ≤ k) (hk1 : 1 ≤ k)
    {u w : V} (hu : u ∉ Set.range P.f) (hw : w ∉ Set.range P.f)
    (huw_ne : u ≠ w) (huw : G.Adj u w) (hu1 : G.Adj u (P.f ⟨1, by omega⟩)) : False := by
  let g : Fin (k + 2) → V := fun t =>
    if h0 : t.1 = 0 then w
    else if h1 : t.1 = 1 then u
    else P.f ⟨t.1 - 1, by omega⟩
  have hginj : Function.Injective g := by
    intro a b hab
    dsimp only [g] at hab
    split_ifs at hab
    · exact Fin.ext (by omega)
    · exact absurd hab.symm huw_ne
    · exact absurd ⟨_, hab.symm⟩ hw
    · exact absurd hab huw_ne
    · exact Fin.ext (by omega)
    · exact absurd ⟨_, hab.symm⟩ hu
    · exact absurd ⟨_, hab⟩ hw
    · exact absurd ⟨_, hab⟩ hu
    · have h := congrArg Fin.val (P.inj hab); dsimp at h; exact Fin.ext (by omega)
  have hgadj : ∀ t : Fin (k + 1), G.Adj (g t.castSucc) (g t.succ) := by
    intro t
    dsimp only [g]
    simp only [Fin.val_castSucc, Fin.val_succ]
    by_cases h0 : t.1 = 0
    · rw [dif_pos h0, dif_neg (by omega), dif_pos (by omega)]
      exact huw.symm
    · by_cases h1 : t.1 = 1
      · rw [dif_neg h0, dif_pos h1, dif_neg (by omega), dif_neg (by omega)]
        convert hu1 using 2; apply Fin.ext; simp [h1]
      · rw [dif_neg h0, dif_neg h1, dif_neg (by omega), dif_neg (by omega)]
        have := P.adj ⟨t.1 - 1, by omega⟩
        convert this using 2 <;> (apply Fin.ext; simp; try omega)
  have := hmax (k + 1) ⟨g, hginj, hgadj⟩
  omega

omit [Fintype V] [DecidableEq V] in
/-- Lemma B (right): If `u ~ w` are distinct outside vertices, `u ≁ P.f (k - 1)`. -/
lemma max_path_no_edge_out_pred {G : SimpleGraph V} {k : ℕ} (P : PathVec G k)
    (hmax : ∀ k', PathVec G k' → k' ≤ k) (hk1 : 1 ≤ k)
    {u w : V} (hu : u ∉ Set.range P.f) (hw : w ∉ Set.range P.f)
    (huw_ne : u ≠ w) (huw : G.Adj u w) (huk : G.Adj u (P.f ⟨k - 1, by omega⟩)) : False := by
  have hu' : u ∉ Set.range P.reverse.f := fun ⟨t, ht⟩ => hu ⟨t.rev, ht⟩
  have hw' : w ∉ Set.range P.reverse.f := fun ⟨t, ht⟩ => hw ⟨t.rev, ht⟩
  have hu1 : G.Adj u (P.reverse.f ⟨1, by omega⟩) := by
    simp only [PathVec.reverse]; convert huk using 2; apply Fin.ext; simp [Fin.rev]
  exact max_path_no_edge_out_one P.reverse hmax hk1 hu' hw' huw_ne huw hu1

omit [Fintype V] [DecidableEq V] in
/-- Lemma B2: If `x - w - u` is a 3-vertex path outside `P`, then `u ≁ P.f 2`. -/
lemma max_path_no_p3_out_two {G : SimpleGraph V} {k : ℕ} (P : PathVec G k)
    (hmax : ∀ k', PathVec G k' → k' ≤ k) (hk2 : 2 ≤ k)
    {x w u : V} (hx : x ∉ Set.range P.f) (hw : w ∉ Set.range P.f) (hu : u ∉ Set.range P.f)
    (hxw_ne : x ≠ w) (hxu_ne : x ≠ u) (hwu_ne : w ≠ u)
    (hxw : G.Adj x w) (hwu : G.Adj w u) (hu2 : G.Adj u (P.f ⟨2, by omega⟩)) : False := by
  let g : Fin (k + 2) → V := fun t =>
    if h0 : t.1 = 0 then x
    else if h1 : t.1 = 1 then w
    else if h2 : t.1 = 2 then u
    else P.f ⟨t.1 - 1, by omega⟩
  have hginj : Function.Injective g := by
    have hnot : ∀ (y : V), y ∉ Set.range P.f → ∀ i, y ≠ P.f i := fun y hy i h => hy ⟨i, h.symm⟩
    intro a b hab
    dsimp only [g] at hab
    by_cases ha0 : a.1 = 0 <;> by_cases hb0 : b.1 = 0
    · exact Fin.ext (by omega)
    · rw [dif_pos ha0, dif_neg hb0] at hab
      split_ifs at hab
      · exact absurd hab hxw_ne
      · exact absurd hab hxu_ne
      · exact absurd hab (hnot x hx _)
    · rw [dif_neg ha0, dif_pos hb0] at hab
      split_ifs at hab
      · exact absurd hab.symm hxw_ne
      · exact absurd hab.symm hxu_ne
      · exact absurd hab.symm (hnot x hx _)
    · rw [dif_neg ha0, dif_neg hb0] at hab
      by_cases ha1 : a.1 = 1 <;> by_cases hb1 : b.1 = 1
      · exact Fin.ext (by omega)
      · rw [dif_pos ha1, dif_neg hb1] at hab
        split_ifs at hab
        · exact absurd hab hwu_ne
        · exact absurd hab (hnot w hw _)
      · rw [dif_neg ha1, dif_pos hb1] at hab
        split_ifs at hab
        · exact absurd hab.symm hwu_ne
        · exact absurd hab.symm (hnot w hw _)
      · rw [dif_neg ha1, dif_neg hb1] at hab
        by_cases ha2 : a.1 = 2 <;> by_cases hb2 : b.1 = 2
        · exact Fin.ext (by omega)
        · rw [dif_pos ha2, dif_neg hb2] at hab; exact absurd hab (hnot u hu _)
        · rw [dif_neg ha2, dif_pos hb2] at hab; exact absurd hab.symm (hnot u hu _)
        · rw [dif_neg ha2, dif_neg hb2] at hab
          have h := congrArg Fin.val (P.inj hab); dsimp at h; exact Fin.ext (by omega)
  have hgadj : ∀ t : Fin (k + 1), G.Adj (g t.castSucc) (g t.succ) := by
    intro t
    dsimp only [g]
    simp only [Fin.val_castSucc, Fin.val_succ]
    by_cases h0 : t.1 = 0
    · rw [dif_pos h0, dif_neg (by omega), dif_pos (by omega)]; exact hxw
    · by_cases h1 : t.1 = 1
      · rw [dif_neg h0, dif_pos h1, dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
        exact hwu
      · by_cases h2 : t.1 = 2
        · rw [dif_neg h0, dif_neg h1, dif_pos h2,
              dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
          convert hu2 using 2; apply Fin.ext; simp [h2]
        · rw [dif_neg h0, dif_neg h1, dif_neg h2,
              dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
          have := P.adj ⟨t.1 - 1, by omega⟩
          convert this using 2 <;> (apply Fin.ext; simp; try omega)
  have := hmax (k + 1) ⟨g, hginj, hgadj⟩
  omega

omit [Fintype V] [DecidableEq V] in
/-- Lemma C (left): If outside `w ~ P.f m` (`1 ≤ m < k`), then `P.f 0 ≁ P.f (m + 1)`. -/
lemma max_path_not_adj_zero_succ {G : SimpleGraph V} {k : ℕ} (P : PathVec G k)
    (hmax : ∀ k', PathVec G k' → k' ≤ k) {w : V} (hw : w ∉ Set.range P.f)
    {m : ℕ} (hm1 : 1 ≤ m) (hmk : m < k) (hwm : G.Adj w (P.f ⟨m, by omega⟩)) :
    ¬ G.Adj (P.f 0) (P.f ⟨m + 1, by omega⟩) := by
  intro h0m
  let g : Fin (k + 2) → V := fun t =>
    if h0 : t.1 = 0 then w
    else if h1 : t.1 ≤ m + 1 then P.f ⟨m + 1 - t.1, by omega⟩
    else P.f ⟨t.1 - 1, by omega⟩
  have hginj : Function.Injective g := by
    have hnot : ∀ i, w ≠ P.f i := fun i h => hw ⟨i, h.symm⟩
    intro a b hab
    dsimp only [g] at hab
    by_cases ha0 : a.1 = 0 <;> by_cases hb0 : b.1 = 0
    · exact Fin.ext (by omega)
    · rw [dif_pos ha0, dif_neg hb0] at hab; split_ifs at hab <;> exact absurd hab (hnot _)
    · rw [dif_neg ha0, dif_pos hb0] at hab; split_ifs at hab <;> exact absurd hab.symm (hnot _)
    · rw [dif_neg ha0, dif_neg hb0] at hab
      split_ifs at hab
      · have h := congrArg Fin.val (P.inj hab); dsimp at h; exact Fin.ext (by omega)
      · have h := congrArg Fin.val (P.inj hab); dsimp at h; omega
      · have h := congrArg Fin.val (P.inj hab); dsimp at h; omega
      · have h := congrArg Fin.val (P.inj hab); dsimp at h; exact Fin.ext (by omega)
  have hgadj : ∀ t : Fin (k + 1), G.Adj (g t.castSucc) (g t.succ) := by
    intro t
    dsimp only [g]
    simp only [Fin.val_castSucc, Fin.val_succ]
    by_cases h0 : t.1 = 0
    · rw [dif_pos h0, dif_neg (by omega), dif_pos (by omega)]
      convert hwm using 2; apply Fin.ext; simp [h0]
    · by_cases hlt : t.1 < m + 1
      · rw [dif_neg h0, dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
        have := (P.adj ⟨m - t.1, by omega⟩).symm
        convert this using 2 <;> (apply Fin.ext; simp; try omega)
      · by_cases heq : t.1 = m + 1
        · rw [dif_neg h0, dif_pos (by omega), dif_neg (by omega), dif_neg (by omega)]
          convert h0m using 2 <;> (apply Fin.ext; simp [heq])
        · rw [dif_neg h0, dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
          have := P.adj ⟨t.1 - 1, by omega⟩
          convert this using 2 <;> (apply Fin.ext; simp; try omega)
  have := hmax (k + 1) ⟨g, hginj, hgadj⟩
  omega

omit [Fintype V] [DecidableEq V] in
/-- Lemma C (right): If outside `w ~ P.f m` (`1 ≤ m < k`), then `P.f k ≁ P.f (m - 1)`. -/
lemma max_path_not_adj_last_pred {G : SimpleGraph V} {k : ℕ} (P : PathVec G k)
    (hmax : ∀ k', PathVec G k' → k' ≤ k) {w : V} (hw : w ∉ Set.range P.f)
    {m : ℕ} (hm1 : 1 ≤ m) (hmk : m < k) (hwm : G.Adj w (P.f ⟨m, by omega⟩)) :
    ¬ G.Adj (P.f (Fin.last k)) (P.f ⟨m - 1, by omega⟩) := by
  have hw' : w ∉ Set.range P.reverse.f := fun ⟨t, ht⟩ => hw ⟨t.rev, ht⟩
  have hwm' : G.Adj w (P.reverse.f ⟨k - m, by omega⟩) := by
    simp only [PathVec.reverse]; convert hwm using 2; apply Fin.ext; simp [Fin.rev]; omega
  intro hkm
  have h0m' : G.Adj (P.reverse.f 0) (P.reverse.f ⟨k - m + 1, by omega⟩) := by
    rw [P.reverse_zero]
    simp only [PathVec.reverse]; convert hkm using 2; apply Fin.ext; simp [Fin.rev]; omega
  exact max_path_not_adj_zero_succ P.reverse hmax hw' (by omega) (by omega) hwm' h0m'

/-! ## 2. Complement Extraction & Small-CDS Helpers -/

omit [Fintype V] in
lemma range_finset_card {k : ℕ} {G : SimpleGraph V} (P : PathVec G k) :
    (Finset.univ.image P.f).card = k + 1 := by
  rw [Finset.card_image_of_injective _ P.inj, Finset.card_univ, Fintype.card_fin]

omit [Fintype V] in
lemma mem_range_iff_mem_image {k : ℕ} {G : SimpleGraph V} (P : PathVec G k) (v : V) :
    v ∈ Set.range P.f ↔ v ∈ Finset.univ.image P.f := by
  simp [Set.mem_range, Finset.mem_image]

lemma exists_unique_outside {k : ℕ} {G : SimpleGraph V} (P : PathVec G k)
    (hcard : Fintype.card V = k + 2) :
    ∃ w : V, w ∉ Set.range P.f ∧ ∀ v : V, v ∉ Set.range P.f → v = w := by
  let O : Finset V := Finset.univ \ Finset.univ.image P.f
  have hOc : O.card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        range_finset_card P, hcard]; omega
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hOc
  refine ⟨w, ?_, ?_⟩
  · have hmem : w ∈ O := by rw [hw]; exact Finset.mem_singleton_self w
    rw [mem_range_iff_mem_image]
    exact (Finset.mem_sdiff.mp hmem).2
  · intro v hv
    have hmem : v ∈ O := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, by rwa [← mem_range_iff_mem_image]⟩
    rw [hw] at hmem
    exact Finset.mem_singleton.mp hmem

lemma exists_two_outside {k : ℕ} {G : SimpleGraph V} (P : PathVec G k)
    (hcard : Fintype.card V = k + 3) :
    ∃ u w : V, u ≠ w ∧ u ∉ Set.range P.f ∧ w ∉ Set.range P.f ∧
      ∀ v : V, v ∉ Set.range P.f → v = u ∨ v = w := by
  let O : Finset V := Finset.univ \ Finset.univ.image P.f
  have hOc : O.card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        range_finset_card P, hcard]; omega
  obtain ⟨u, w, huw, hO⟩ := Finset.card_eq_two.mp hOc
  refine ⟨u, w, huw, ?_, ?_, ?_⟩
  · have hm : u ∈ O := by rw [hO]; simp
    rw [mem_range_iff_mem_image]; exact (Finset.mem_sdiff.mp hm).2
  · have hm : w ∈ O := by rw [hO]; simp
    rw [mem_range_iff_mem_image]; exact (Finset.mem_sdiff.mp hm).2
  · intro v hv
    have hm : v ∈ O := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, by rwa [← mem_range_iff_mem_image]⟩
    rw [hO] at hm; simpa using hm

lemma exists_three_outside {k : ℕ} {G : SimpleGraph V} (P : PathVec G k)
    (hcard : Fintype.card V = k + 4) :
    ∃ u1 u2 u3 : V, u1 ≠ u2 ∧ u1 ≠ u3 ∧ u2 ≠ u3 ∧
      u1 ∉ Set.range P.f ∧ u2 ∉ Set.range P.f ∧ u3 ∉ Set.range P.f ∧
      ∀ v : V, v ∉ Set.range P.f → v = u1 ∨ v = u2 ∨ v = u3 := by
  let O : Finset V := Finset.univ \ Finset.univ.image P.f
  have hOc : O.card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        range_finset_card P, hcard]; omega
  obtain ⟨u1, u2, u3, h12, h13, h23, hO⟩ := Finset.card_eq_three.mp hOc
  refine ⟨u1, u2, u3, h12, h13, h23, ?_, ?_, ?_, ?_⟩
  · have hm : u1 ∈ O := by rw [hO]; simp
    rw [mem_range_iff_mem_image]; exact (Finset.mem_sdiff.mp hm).2
  · have hm : u2 ∈ O := by rw [hO]; simp
    rw [mem_range_iff_mem_image]; exact (Finset.mem_sdiff.mp hm).2
  · have hm : u3 ∈ O := by rw [hO]; simp
    rw [mem_range_iff_mem_image]; exact (Finset.mem_sdiff.mp hm).2
  · intro v hv
    have hm : v ∈ O := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, by rwa [← mem_range_iff_mem_image]⟩
    rw [hO] at hm; simpa using hm

lemma ls_ge_of_cds_one (G : SimpleGraph V) [DecidableRel G.Adj] (c : V)
    (hdom : ∀ v : V, v = c ∨ G.Adj c v) :
    ((Fintype.card V - 1 : ℕ) : ℝ) ≤ Ls G := by
  let D : Finset V := {c}
  have hConn : IsConnectedSet G D := by
    refine ⟨⟨c, by simp [D]⟩, ?_⟩
    intro u hu v hv
    rw [Finset.mem_singleton] at hu hv
    subst hu; subst hv
    exact ⟨.nil, fun w hw => by simpa [D] using hw⟩
  have hDom : IsDomSet G D := fun v => by
    refine ⟨c, by simp [D], ?_⟩
    rcases hdom v with rfl | hadj
    · exact Finset.mem_insert_self v _
    · exact Finset.mem_insert_of_mem ((G.mem_neighborFinset v c).mpr hadj.symm)
  have h := ls_ge_of_cds G D hConn hDom
  simpa [D] using h

lemma ls_ge_of_cds_two (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V)
    (hab : G.Adj a b) (hdom : ∀ v : V, v = a ∨ v = b ∨ G.Adj a v ∨ G.Adj b v) :
    ((Fintype.card V - 2 : ℕ) : ℝ) ≤ Ls G := by
  let D : Finset V := {a, b}
  have hDcard : D.card = 2 := Finset.card_pair hab.ne
  have hConn : IsConnectedSet G D := by
    refine ⟨⟨a, by simp [D]⟩, ?_⟩
    intro u hu v hv
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with hu | hu <;> rcases hv with hv | hv <;> rw [hu, hv]
    · exact ⟨.nil, fun w hw => by simp [D] at hw ⊢; exact Or.inl hw⟩
    · exact ⟨.cons hab .nil, fun w hw => by simp [D] at hw ⊢; exact hw⟩
    · exact ⟨.cons hab.symm .nil, fun w hw => by simp [D] at hw ⊢; exact hw.symm⟩
    · exact ⟨.nil, fun w hw => by simp [D] at hw ⊢; exact Or.inr hw⟩
  have hDom : IsDomSet G D := fun v => by
    rcases hdom v with hv | hv | ha | hb
    · rw [hv]; exact ⟨a, by simp [D], Finset.mem_insert_self a _⟩
    · rw [hv]; exact ⟨b, by simp [D], Finset.mem_insert_self b _⟩
    · exact ⟨a, by simp [D], Finset.mem_insert_of_mem ((G.mem_neighborFinset v a).mpr ha.symm)⟩
    · exact ⟨b, by simp [D], Finset.mem_insert_of_mem ((G.mem_neighborFinset v b).mpr hb.symm)⟩
  have h := ls_ge_of_cds G D hConn hDom
  rwa [hDcard] at h

omit [DecidableEq V] in
/-- Degree upper bound via an explicit list of candidate neighbors. -/
lemma degree_le_of_neighbor_sub (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (S : Finset V) (hsub : ∀ u : V, G.Adj v u → u ∈ S) :
    G.degree v ≤ S.card := by
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.card_le_card fun u hu => hsub u ((G.mem_neighborFinset v u).mp hu)

/-- Reusable contradiction when `k = 5`, `w ∉ range P.f`, and `3 ≤ deg w` with no other outside vertices. -/
lemma max_path5_no_deg3_unique_outside (G : SimpleGraph V) [DecidableRel G.Adj]
    {P : PathVec G 5} (hmax : ∀ k', PathVec G k' → k' ≤ 5)
    {w : V} (hw : w ∉ Set.range P.f) (huniq : ∀ v : V, v ∉ Set.range P.f → v = w)
    (hdeg : 3 ≤ G.degree w) : False := by
  have hsub : ∀ u : V, G.Adj w u →
      u ∈ ({P.f ⟨1, by omega⟩, P.f ⟨2, by omega⟩, P.f ⟨3, by omega⟩, P.f ⟨4, by omega⟩} : Finset V) := by
    intro u hu
    by_cases hmem : u ∈ Set.range P.f
    · obtain ⟨j, rfl⟩ := hmem
      have hne0 : j.1 ≠ 0 := fun h0 =>
        max_path_not_adj_outside_start P hmax hw (by convert hu.symm using 2; exact Fin.ext h0.symm)
      have hne5 : j.1 ≠ 5 := fun h5 =>
        max_path_not_adj_outside_end P hmax hw
          (by convert hu.symm using 2; exact Fin.ext (by simp [Fin.last, h5]))
      have hj := j.2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have : j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3 ∨ j.1 = 4 := by omega
      rcases this with h | h | h | h
      · left; congr 1; exact Fin.ext h
      · right; left; congr 1; exact Fin.ext h
      · right; right; left; congr 1; exact Fin.ext h
      · right; right; right; congr 1; exact Fin.ext h
    · exact absurd (huniq u hmem) hu.ne.symm
  have h12 : ¬ (G.Adj w (P.f ⟨1, by omega⟩) ∧ G.Adj w (P.f ⟨2, by omega⟩)) :=
    fun ⟨a, b⟩ => max_path_no_consec_adj P hmax hw ⟨1, by omega⟩ a b
  have h34 : ¬ (G.Adj w (P.f ⟨3, by omega⟩) ∧ G.Adj w (P.f ⟨4, by omega⟩)) :=
    fun ⟨a, b⟩ => max_path_no_consec_adj P hmax hw ⟨3, by omega⟩ a b
  by_cases ha1 : G.Adj w (P.f ⟨1, by omega⟩)
  · have ha2 : ¬ G.Adj w (P.f ⟨2, by omega⟩) := fun h => h12 ⟨ha1, h⟩
    by_cases ha3 : G.Adj w (P.f ⟨3, by omega⟩)
    · have ha4 : ¬ G.Adj w (P.f ⟨4, by omega⟩) := fun h => h34 ⟨ha3, h⟩
      have hle := degree_le_of_neighbor_sub G w {P.f ⟨1, by omega⟩, P.f ⟨3, by omega⟩} fun u hu => by
        have hm := hsub u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd hu ha2
        · exact Or.inr rfl
        · exact absurd hu ha4
      have hc : ({P.f ⟨1, by omega⟩, P.f ⟨3, by omega⟩} : Finset V).card ≤ 2 := Finset.card_le_two
      omega
    · have hle := degree_le_of_neighbor_sub G w {P.f ⟨1, by omega⟩, P.f ⟨4, by omega⟩} fun u hu => by
        have hm := hsub u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd hu ha2
        · exact absurd hu ha3
        · exact Or.inr rfl
      have hc : ({P.f ⟨1, by omega⟩, P.f ⟨4, by omega⟩} : Finset V).card ≤ 2 := Finset.card_le_two
      omega
  · by_cases ha3 : G.Adj w (P.f ⟨3, by omega⟩)
    · have ha4 : ¬ G.Adj w (P.f ⟨4, by omega⟩) := fun h => h34 ⟨ha3, h⟩
      have hle := degree_le_of_neighbor_sub G w {P.f ⟨2, by omega⟩, P.f ⟨3, by omega⟩} fun u hu => by
        have hm := hsub u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl
        · exact absurd hu ha1
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hu ha4
      have hc : ({P.f ⟨2, by omega⟩, P.f ⟨3, by omega⟩} : Finset V).card ≤ 2 := Finset.card_le_two
      omega
    · have hle := degree_le_of_neighbor_sub G w {P.f ⟨2, by omega⟩, P.f ⟨4, by omega⟩} fun u hu => by
        have hm := hsub u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl
        · exact absurd hu ha1
        · exact Or.inl rfl
        · exact absurd hu ha3
        · exact Or.inr rfl
      have hc : ({P.f ⟨2, by omega⟩, P.f ⟨4, by omega⟩} : Finset V).card ≤ 2 := Finset.card_le_two
      omega

/-- Reusable contradiction when `k = 4`, `{u, w}` are the only 2 outside vertices, and `3 ≤ deg u`. -/
lemma max_path4_no_deg3_two_outside (G : SimpleGraph V) [DecidableRel G.Adj]
    {P : PathVec G 4} (hmax : ∀ k', PathVec G k' → k' ≤ 4)
    {u w : V} (huw_ne : u ≠ w) (hu : u ∉ Set.range P.f) (hw : w ∉ Set.range P.f)
    (honly : ∀ v : V, v ∉ Set.range P.f → v = u ∨ v = w) (hdeg : 3 ≤ G.degree u) : False := by
  have hsub : ∀ x : V, G.Adj u x →
      x ∈ ({P.f ⟨1, by omega⟩, P.f ⟨2, by omega⟩, P.f ⟨3, by omega⟩, w} : Finset V) := by
    intro x hx
    by_cases hmem : x ∈ Set.range P.f
    · obtain ⟨j, rfl⟩ := hmem
      have hne0 : j.1 ≠ 0 := fun h0 =>
        max_path_not_adj_outside_start P hmax hu (by convert hx.symm using 2; exact Fin.ext h0.symm)
      have hne4 : j.1 ≠ 4 := fun h4 =>
        max_path_not_adj_outside_end P hmax hu
          (by convert hx.symm using 2; exact Fin.ext (by simp [Fin.last, h4]))
      have hj := j.2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have : j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3 := by omega
      rcases this with h | h | h
      · left; congr 1; exact Fin.ext h
      · right; left; congr 1; exact Fin.ext h
      · right; right; left; congr 1; exact Fin.ext h
    · rcases honly x hmem with rfl | rfl
      · exact absurd rfl hx.ne
      · simp
  by_cases huw : G.Adj u w
  · have hno1 : ¬ G.Adj u (P.f ⟨1, by omega⟩) :=
      fun h => max_path_no_edge_out_one P hmax (by omega) hu hw huw_ne huw h
    have hno3 : ¬ G.Adj u (P.f ⟨3, by omega⟩) :=
      fun h => max_path_no_edge_out_pred P hmax (by omega) hu hw huw_ne huw h
    have hle := degree_le_of_neighbor_sub G u {P.f ⟨2, by omega⟩, w} fun x hx => by
      have hm := hsub x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      rcases hm with rfl | rfl | rfl | rfl
      · exact absurd hx hno1
      · exact Or.inl rfl
      · exact absurd hx hno3
      · exact Or.inr rfl
    have hc : ({P.f ⟨2, by omega⟩, w} : Finset V).card ≤ 2 := Finset.card_le_two
    omega
  · have h12 : ¬ (G.Adj u (P.f ⟨1, by omega⟩) ∧ G.Adj u (P.f ⟨2, by omega⟩)) :=
      fun ⟨a, b⟩ => max_path_no_consec_adj P hmax hu ⟨1, by omega⟩ a b
    by_cases ha1 : G.Adj u (P.f ⟨1, by omega⟩)
    · have ha2 : ¬ G.Adj u (P.f ⟨2, by omega⟩) := fun h => h12 ⟨ha1, h⟩
      have hle := degree_le_of_neighbor_sub G u {P.f ⟨1, by omega⟩, P.f ⟨3, by omega⟩} fun x hx => by
        have hm := hsub x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd hx ha2
        · exact Or.inr rfl
        · exact absurd hx huw
      have hc : ({P.f ⟨1, by omega⟩, P.f ⟨3, by omega⟩} : Finset V).card ≤ 2 := Finset.card_le_two
      omega
    · have hle := degree_le_of_neighbor_sub G u {P.f ⟨2, by omega⟩, P.f ⟨3, by omega⟩} fun x hx => by
        have hm := hsub x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl
        · exact absurd hx ha1
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hx huw
      have hc : ({P.f ⟨2, by omega⟩, P.f ⟨3, by omega⟩} : Finset V).card ≤ 2 := Finset.card_le_two
      omega

/-! ## 3. Theorem 1: Unconditional `delZ_s3_n7_traceable` -/

theorem delZ_s3_n7_traceable [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hn : Fintype.card V = 7) : IsTraceable G := by
  haveI : Nonempty V := hConn.nonempty
  obtain ⟨k, P, hmax⟩ := exists_max_pathVec G
  by_cases hfull : k + 1 = Fintype.card V
  · exact ⟨P.f 0, P.f (Fin.last k), PathVec.toWalkAux k P.f P.adj,
      P.isHamiltonian_of_card_eq hfull⟩
  · exfalso
    have hkle : k ≤ 5 := by
      have hle := Fintype.card_le_of_injective P.f P.inj
      simp only [Fintype.card_fin] at hle; omega
    obtain ⟨hk2, hsum⟩ := max_path_deg_sum_le G hConn P hmax hfull
    have hne0k : P.f 0 ≠ P.f (Fin.last k) := fun h => by
      have := congrArg Fin.val (P.inj h); simp [Fin.last] at this; omega
    have hz_end : P.f 0 = z ∨ P.f (Fin.last k) = z := by
      by_contra hneither; push Not at hneither
      have h0 := hrest (P.f 0) hneither.1
      have hk := hrest (P.f (Fin.last k)) hneither.2
      omega
    -- Normalize so that `P'.f 0 = z`
    obtain ⟨P', hP'0⟩ : ∃ P' : PathVec G k, P'.f 0 = z := by
      rcases hz_end with h0 | hk
      · exact ⟨P, h0⟩
      · exact ⟨P.reverse, by rw [P.reverse_zero]; exact hk⟩
    have hne0k' : P'.f 0 ≠ P'.f (Fin.last k) := fun h => by
      have := congrArg Fin.val (P'.inj h); simp [Fin.last] at this; omega
    have hdeg_pos : 1 ≤ G.degree (P'.f 0) := degree_pos_of_connected G hConn (P'.f 0)
    have hdeg_end : 3 ≤ G.degree (P'.f (Fin.last k)) :=
      hrest (P'.f (Fin.last k)) (by rw [← hP'0]; exact hne0k'.symm)
    obtain ⟨_, hsum'⟩ := max_path_deg_sum_le G hConn P' hmax hfull
    have hk45 : k = 4 ∨ k = 5 := by omega
    rcases hk45 with rfl | rfl
    · obtain ⟨u, w, huw_ne, hu, hw, honly⟩ := exists_two_outside P' (by omega)
      have huz : u ≠ z := fun h => hu ⟨0, hP'0.trans h.symm⟩
      exact max_path4_no_deg3_two_outside G hmax huw_ne hu hw honly (hrest u huz)
    · obtain ⟨w, hw, huniq⟩ := exists_unique_outside P' (by omega)
      have hwz : w ≠ z := fun h => hw ⟨0, hP'0.trans h.symm⟩
      exact max_path5_no_deg3_unique_outside G hmax hw huniq (hrest w hwz)

/-! ## 4. Theorem 2: Unconditional `traceable_of_seven_lowdeg_two` (the `G' = G - z` Theorem) -/

omit [Fintype V] [DecidableEq V] in
private lemma not_max_of_fin7 {G : SimpleGraph V}
    (hmax : ∀ k', PathVec G k' → k' ≤ 5)
    (vert : Fin 7 → V) (hinj : Function.Injective vert)
    (seq : Fin 7 → Fin 7) (hseq : Function.Injective seq)
    (hadj : ∀ i : Fin 6, G.Adj (vert (seq i.castSucc)) (vert (seq i.succ))) : False := by
  have := hmax 6 ⟨fun i => vert (seq i), hinj.comp hseq, hadj⟩
  omega

theorem traceable_of_seven_lowdeg_two [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hmin : ∀ v : V, 2 ≤ G.degree v)
    (hlow : (Finset.univ.filter fun v : V => G.degree v = 2).card ≤ 2)
    (hn : Fintype.card V = 7) : IsTraceable G := by
  haveI : Nonempty V := hConn.nonempty
  obtain ⟨k, P, hmax⟩ := exists_max_pathVec G
  by_cases hfull : k + 1 = Fintype.card V
  · exact ⟨P.f 0, P.f (Fin.last k), PathVec.toWalkAux k P.f P.adj,
      P.isHamiltonian_of_card_eq hfull⟩
  · exfalso
    have hkle : k ≤ 5 := by
      have hle := Fintype.card_le_of_injective P.f P.inj
      simp only [Fintype.card_fin] at hle; omega
    obtain ⟨hk2, hsum⟩ := max_path_deg_sum_le G hConn P hmax hfull
    have h0 := hmin (P.f 0)
    have hk := hmin (P.f (Fin.last k))
    have hk45 : k = 4 ∨ k = 5 := by omega
    let lowSet := Finset.univ.filter fun v : V => G.degree v = 2
    have hge3_of_two_low : ∀ a b x : V, a ≠ b → G.degree a = 2 → G.degree b = 2 →
        x ≠ a → x ≠ b → 3 ≤ G.degree x := by
      intro a b x hab ha hb hxa hxb
      by_contra hlt
      have hx2 : G.degree x = 2 := by have := hmin x; omega
      have hsub : ({a, b, x} : Finset V) ⊆ lowSet := by
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
      have hcard3 : ({a, b, x} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, hxa.symm]),
            Finset.card_pair hxb.symm]
      have hle_low : lowSet.card ≤ 2 := hlow
      have := Finset.card_le_card hsub
      omega
    rcases hk45 with rfl | rfl
    · have hdeg0 : G.degree (P.f 0) = 2 := by omega
      have hdeg4 : G.degree (P.f (Fin.last 4)) = 2 := by omega
      have hne04 : P.f 0 ≠ P.f (Fin.last 4) := fun h => by
        have := congrArg Fin.val (P.inj h); simp [Fin.last] at this
      obtain ⟨u, w, huw_ne, hu, hw, honly⟩ := exists_two_outside P (by omega)
      have hu0 : u ≠ P.f 0 := fun h => hu ⟨0, h.symm⟩
      have hu4 : u ≠ P.f (Fin.last 4) := fun h => hu ⟨Fin.last 4, h.symm⟩
      exact max_path4_no_deg3_two_outside G hmax huw_ne hu hw honly
        (hge3_of_two_low _ _ u hne04 hdeg0 hdeg4 hu0 hu4)
    · obtain ⟨w, hw, huniq⟩ := exists_unique_outside P (by omega)
      by_cases hw3 : 3 ≤ G.degree w
      · exact max_path5_no_deg3_unique_outside G hmax hw huniq hw3
      · have hw2 : G.degree w = 2 := by have := hmin w; omega
        have hne05 : P.f 0 ≠ P.f (Fin.last 5) := fun h => by
          have := congrArg Fin.val (P.inj h); simp [Fin.last] at this
        have hw0 : w ≠ P.f 0 := fun h => hw ⟨0, h.symm⟩
        have hw5 : w ≠ P.f (Fin.last 5) := fun h => hw ⟨Fin.last 5, h.symm⟩
        have hnot_both2 : ¬ (G.degree (P.f 0) = 2 ∧ G.degree (P.f (Fin.last 5)) = 2) := fun ⟨h02, h52⟩ => by
          have := hge3_of_two_low _ _ w hne05 h02 h52 hw0 hw5; omega
        -- Normalize so `deg(P'.f 0) = 2`, `deg(P'.f 5) = 3`
        obtain ⟨P', hw', huniq', hdeg0', hdeg5'⟩ :
            ∃ P' : PathVec G 5, w ∉ Set.range P'.f ∧ (∀ v, v ∉ Set.range P'.f → v = w) ∧
              G.degree (P'.f 0) = 2 ∧ G.degree (P'.f (Fin.last 5)) = 3 := by
          by_cases h02 : G.degree (P.f 0) = 2
          · have h53 : G.degree (P.f (Fin.last 5)) = 3 := by omega
            exact ⟨P, hw, huniq, h02, h53⟩
          · have h03 : 3 ≤ G.degree (P.f 0) := by omega
            have h52 : G.degree (P.f (Fin.last 5)) = 2 := by omega
            have h0eq3 : G.degree (P.f 0) = 3 := by omega
            refine ⟨P.reverse, fun ⟨t, ht⟩ => hw ⟨t.rev, ht⟩,
              fun v hv => huniq v (fun ⟨t, ht⟩ => hv ⟨t.rev, by simpa [PathVec.reverse] using ht⟩), ?_, ?_⟩
            · rw [P.reverse_zero]; exact h52
            · rw [P.reverse_last]; exact h0eq3
        have hw_sub : ∀ u : V, G.Adj w u →
            u ∈ ({P'.f ⟨1, by omega⟩, P'.f ⟨2, by omega⟩, P'.f ⟨3, by omega⟩, P'.f ⟨4, by omega⟩} : Finset V) := by
          intro u hu
          by_cases hmem : u ∈ Set.range P'.f
          · obtain ⟨j, rfl⟩ := hmem
            have hne0 : j.1 ≠ 0 := fun h0 =>
              max_path_not_adj_outside_start P' hmax hw' (by convert hu.symm using 2; exact Fin.ext h0.symm)
            have hne5 : j.1 ≠ 5 := fun h5 =>
              max_path_not_adj_outside_end P' hmax hw'
                (by convert hu.symm using 2; exact Fin.ext (by simp [Fin.last, h5]))
            have hj := j.2
            simp only [Finset.mem_insert, Finset.mem_singleton]
            have : j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3 ∨ j.1 = 4 := by omega
            rcases this with h | h | h | h
            · left; congr 1; exact Fin.ext h
            · right; left; congr 1; exact Fin.ext h
            · right; right; left; congr 1; exact Fin.ext h
            · right; right; right; congr 1; exact Fin.ext h
          · exact absurd (huniq' u hmem) hu.ne.symm
        have h5_sub : ∀ u : V, G.Adj (P'.f (Fin.last 5)) u →
            u ∈ ({P'.f ⟨1, by omega⟩, P'.f ⟨2, by omega⟩, P'.f ⟨3, by omega⟩, P'.f ⟨4, by omega⟩} : Finset V) := by
          intro u hu
          obtain ⟨j, rfl⟩ := max_path_adj_mem_range_last P' hmax hu
          have hne5 : j.1 ≠ 5 := fun h5 => hu.ne (congrArg P'.f (Fin.ext (by simp [Fin.last, h5])))
          have hne0 : j.1 ≠ 0 := fun h0 => by
            -- use existence of a neighbor of w on P' to rule out 0~5
            have hpos : 0 < (G.neighborFinset w).card := by rw [G.card_neighborFinset_eq_degree]; omega
            obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
            have hwx : G.Adj w x := (G.mem_neighborFinset w x).mp hx
            have hx4 := hw_sub x hwx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx4
            have h05 : G.Adj (P'.f 0) (P'.f (Fin.last 5)) := by
              convert hu.symm using 2; exact Fin.ext h0.symm
            rcases hx4 with rfl | rfl | rfl | rfl
            · exact max_path_not_adj_ends P' hmax hw' (m := 1) (by omega) (by omega) hwx.symm h05
            · exact max_path_not_adj_ends P' hmax hw' (m := 2) (by omega) (by omega) hwx.symm h05
            · exact max_path_not_adj_ends P' hmax hw' (m := 3) (by omega) (by omega) hwx.symm h05
            · exact max_path_not_adj_ends P' hmax hw' (m := 4) (by omega) (by omega) hwx.symm h05
          have hj := j.2
          simp only [Finset.mem_insert, Finset.mem_singleton]
          have : j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3 ∨ j.1 = 4 := by omega
          rcases this with h | h | h | h
          · left; congr 1; exact Fin.ext h
          · right; left; congr 1; exact Fin.ext h
          · right; right; left; congr 1; exact Fin.ext h
          · right; right; right; congr 1; exact Fin.ext h
        have h0_sub : ∀ u : V, G.Adj (P'.f 0) u →
            u ∈ ({P'.f ⟨1, by omega⟩, P'.f ⟨2, by omega⟩, P'.f ⟨3, by omega⟩, P'.f ⟨4, by omega⟩} : Finset V) := by
          intro u hu
          obtain ⟨j, rfl⟩ := max_path_adj_mem_range_zero P' hmax hu
          have hne0 : j.1 ≠ 0 := fun h0 => hu.ne (congrArg P'.f (Fin.ext (by simp [h0])))
          have hne5 : j.1 ≠ 5 := fun h5 => by
            have h05 : G.Adj (P'.f (Fin.last 5)) (P'.f 0) := by
              convert hu.symm using 2; exact Fin.ext (by simp [Fin.last, h5])
            have hm := h5_sub (P'.f 0) h05
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h | h | h <;> (have := congrArg Fin.val (P'.inj h); simp at this)
          have hj := j.2
          simp only [Finset.mem_insert, Finset.mem_singleton]
          have : j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3 ∨ j.1 = 4 := by omega
          rcases this with h | h | h | h
          · left; congr 1; exact Fin.ext h
          · right; left; congr 1; exact Fin.ext h
          · right; right; left; congr 1; exact Fin.ext h
          · right; right; right; congr 1; exact Fin.ext h
        let vert : Fin 7 → V := fun t => if h : t.1 < 6 then P'.f ⟨t.1, h⟩ else w
        have hvert_inj : Function.Injective vert := by
          intro a b hab; dsimp only [vert] at hab
          split_ifs at hab
          · have h := congrArg Fin.val (P'.inj hab); dsimp at h; exact Fin.ext h
          · exact absurd ⟨_, hab⟩ hw'
          · exact absurd ⟨_, hab.symm⟩ hw'
          · exact Fin.ext (by omega)
        have hno_c : ∀ i : Fin 5, ¬ (G.Adj w (P'.f i.castSucc) ∧ G.Adj w (P'.f i.succ)) :=
          fun i ⟨a, b⟩ => max_path_no_consec_adj P' hmax hw' i a b
        -- Determine the 2 neighbors of w among {1, 2, 3, 4}: only {1,3}, {1,4}, {2,4} possible
        by_cases hw1 : G.Adj w (P'.f ⟨1, by omega⟩)
        · have hnw2 : ¬ G.Adj w (P'.f ⟨2, by omega⟩) := fun h => hno_c ⟨1, by omega⟩ ⟨hw1, h⟩
          have hw34 : G.Adj w (P'.f ⟨3, by omega⟩) ∨ G.Adj w (P'.f ⟨4, by omega⟩) := by
            by_contra hno; push Not at hno
            have hle := degree_le_of_neighbor_sub G w {P'.f ⟨1, by omega⟩} fun u hu => by
              have hm := hw_sub u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
              rcases hm with rfl | rfl | rfl | rfl
              · rfl
              · exact absurd hu hnw2
              · exact absurd hu hno.1
              · exact absurd hu hno.2
            simp at hle; omega
          have h0_no2 : ¬ G.Adj (P'.f 0) (P'.f ⟨2, by omega⟩) :=
            max_path_not_adj_zero_succ P' hmax hw' (m := 1) (by omega) (by omega) hw1
          rcases hw34 with hw3 | hw4
          · -- N(w) = {1, 3}
            have h5_no2 : ¬ G.Adj (P'.f (Fin.last 5)) (P'.f ⟨2, by omega⟩) :=
              max_path_not_adj_last_pred P' hmax hw' (m := 3) (by omega) (by omega) hw3
            have h0_no4 : ¬ G.Adj (P'.f 0) (P'.f ⟨4, by omega⟩) :=
              max_path_not_adj_zero_succ P' hmax hw' (m := 3) (by omega) (by omega) hw3
            have h03 : G.Adj (P'.f 0) (P'.f ⟨3, by omega⟩) := by
              by_contra hno
              have hle := degree_le_of_neighbor_sub G (P'.f 0) {P'.f ⟨1, by omega⟩} fun u hu => by
                have hm := h0_sub u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
                rcases hm with rfl | rfl | rfl | rfl
                · rfl
                · exact absurd hu h0_no2
                · exact absurd hu hno
                · exact absurd hu h0_no4
              simp at hle; omega
            -- deg(P'.f 2) ≥ 3 (since w and P'.f 0 are the two deg-2 vertices)
            have hw_ne0' : w ≠ P'.f 0 := fun h => hw' ⟨0, h.symm⟩
            have h2_ne_w : P'.f ⟨2, by omega⟩ ≠ w := fun h => hw' ⟨⟨2, by omega⟩, h⟩
            have h2_ne_0 : P'.f ⟨2, by omega⟩ ≠ P'.f 0 := fun h => by
              have := congrArg Fin.val (P'.inj h); simp at this
            have hdeg2 : 3 ≤ G.degree (P'.f ⟨2, by omega⟩) :=
              hge3_of_two_low w (P'.f 0) (P'.f ⟨2, by omega⟩) hw_ne0' hw2 hdeg0' h2_ne_w h2_ne_0
            have h24 : G.Adj (P'.f ⟨2, by omega⟩) (P'.f ⟨4, by omega⟩) := by
              by_contra hno
              have hle := degree_le_of_neighbor_sub G (P'.f ⟨2, by omega⟩)
                  {P'.f ⟨1, by omega⟩, P'.f ⟨3, by omega⟩} fun u hu => by
                by_cases hmem : u ∈ Set.range P'.f
                · obtain ⟨j, rfl⟩ := hmem
                  have hj := j.2
                  have hne0 : j.1 ≠ 0 := fun h => h0_no2 (by convert hu.symm using 2; exact Fin.ext h.symm)
                  have hne2 : j.1 ≠ 2 := fun h => hu.ne (congrArg P'.f (Fin.ext (by simp [h])))
                  have hne4 : j.1 ≠ 4 := fun h => hno (by convert hu using 2; exact Fin.ext h.symm)
                  have hne5 : j.1 ≠ 5 := fun h => h5_no2 (by convert hu.symm using 2; exact Fin.ext (by simp [Fin.last, h]))
                  have : j.1 = 1 ∨ j.1 = 3 := by omega
                  simp only [Finset.mem_insert, Finset.mem_singleton]
                  rcases this with h | h
                  · left; congr 1; exact Fin.ext h
                  · right; congr 1; exact Fin.ext h
                · exact absurd (huniq' u hmem ▸ hu.symm) hnw2
              have hc : ({P'.f ⟨1, by omega⟩, P'.f ⟨3, by omega⟩} : Finset V).card ≤ 2 := Finset.card_le_two
              omega
            -- Path: w - 1 - 0 - 3 - 2 - 4 - 5
            refine not_max_of_fin7 hmax vert hvert_inj ![6, 1, 0, 3, 2, 4, 5] (by decide) fun i => ?_
            fin_cases i
            · exact hw1
            · exact (P'.adj ⟨0, by omega⟩).symm
            · exact h03
            · exact (P'.adj ⟨2, by omega⟩).symm
            · exact h24
            · exact P'.adj ⟨4, by omega⟩
          · -- N(w) = {1, 4}
            have h5_no3 : ¬ G.Adj (P'.f (Fin.last 5)) (P'.f ⟨3, by omega⟩) :=
              max_path_not_adj_last_pred P' hmax hw' (m := 4) (by omega) (by omega) hw4
            have h52 : G.Adj (P'.f (Fin.last 5)) (P'.f ⟨2, by omega⟩) := by
              by_contra hno
              have hle := degree_le_of_neighbor_sub G (P'.f (Fin.last 5))
                  {P'.f ⟨1, by omega⟩, P'.f ⟨4, by omega⟩} fun u hu => by
                have hm := h5_sub u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
                rcases hm with rfl | rfl | rfl | rfl
                · exact Or.inl rfl
                · exact absurd hu hno
                · exact absurd hu h5_no3
                · exact Or.inr rfl
              have hc : ({P'.f ⟨1, by omega⟩, P'.f ⟨4, by omega⟩} : Finset V).card ≤ 2 := Finset.card_le_two
              omega
            have h0_34 : G.Adj (P'.f 0) (P'.f ⟨3, by omega⟩) ∨ G.Adj (P'.f 0) (P'.f ⟨4, by omega⟩) := by
              by_contra hno; push Not at hno
              have hle := degree_le_of_neighbor_sub G (P'.f 0) {P'.f ⟨1, by omega⟩} fun u hu => by
                have hm := h0_sub u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
                rcases hm with rfl | rfl | rfl | rfl
                · rfl
                · exact absurd hu h0_no2
                · exact absurd hu hno.1
                · exact absurd hu hno.2
              simp at hle; omega
            rcases h0_34 with h03 | h04
            · exact max_path_no_ore_swap P' hmax hw' (m := 1) (by omega) hw1.symm ⟨2, by omega⟩ ⟨h03, h52.symm⟩
            · -- Path: w - 1 - 0 - 4 - 3 - 2 - 5
              refine not_max_of_fin7 hmax vert hvert_inj ![6, 1, 0, 4, 3, 2, 5] (by decide) fun i => ?_
              fin_cases i
              · exact hw1
              · exact (P'.adj ⟨0, by omega⟩).symm
              · exact h04
              · exact (P'.adj ⟨3, by omega⟩).symm
              · exact (P'.adj ⟨2, by omega⟩).symm
              · exact h52.symm
        · -- ¬ w ~ 1; then N(w) = {2, 4}
          have hw24 : G.Adj w (P'.f ⟨2, by omega⟩) ∧ G.Adj w (P'.f ⟨4, by omega⟩) := by
            constructor
            · by_contra hno2
              have hno34 : ¬ (G.Adj w (P'.f ⟨3, by omega⟩) ∧ G.Adj w (P'.f ⟨4, by omega⟩)) :=
                fun h => hno_c ⟨3, by omega⟩ h
              by_cases hw3 : G.Adj w (P'.f ⟨3, by omega⟩)
              · have hnw4 : ¬ G.Adj w (P'.f ⟨4, by omega⟩) := fun h => hno34 ⟨hw3, h⟩
                have hle := degree_le_of_neighbor_sub G w {P'.f ⟨3, by omega⟩} fun u hu => by
                  have hm := hw_sub u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
                  rcases hm with rfl | rfl | rfl | rfl
                  · exact absurd hu hw1
                  · exact absurd hu hno2
                  · rfl
                  · exact absurd hu hnw4
                simp at hle; omega
              · have hle := degree_le_of_neighbor_sub G w {P'.f ⟨4, by omega⟩} fun u hu => by
                  have hm := hw_sub u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
                  rcases hm with rfl | rfl | rfl | rfl
                  · exact absurd hu hw1
                  · exact absurd hu hno2
                  · exact absurd hu hw3
                  · rfl
                simp at hle; omega
            · by_contra hno4
              have hno23 : ¬ (G.Adj w (P'.f ⟨2, by omega⟩) ∧ G.Adj w (P'.f ⟨3, by omega⟩)) :=
                fun h => hno_c ⟨2, by omega⟩ h
              by_cases hw2' : G.Adj w (P'.f ⟨2, by omega⟩)
              · have hnw3 : ¬ G.Adj w (P'.f ⟨3, by omega⟩) := fun h => hno23 ⟨hw2', h⟩
                have hle := degree_le_of_neighbor_sub G w {P'.f ⟨2, by omega⟩} fun u hu => by
                  have hm := hw_sub u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
                  rcases hm with rfl | rfl | rfl | rfl
                  · exact absurd hu hw1
                  · rfl
                  · exact absurd hu hnw3
                  · exact absurd hu hno4
                simp at hle; omega
              · have hle := degree_le_of_neighbor_sub G w {P'.f ⟨3, by omega⟩} fun u hu => by
                  have hm := hw_sub u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
                  rcases hm with rfl | rfl | rfl | rfl
                  · exact absurd hu hw1
                  · exact absurd hu hw2'
                  · rfl
                  · exact absurd hu hno4
                simp at hle; omega
          have h5_no1 : ¬ G.Adj (P'.f (Fin.last 5)) (P'.f ⟨1, by omega⟩) :=
            max_path_not_adj_last_pred P' hmax hw' (m := 2) (by omega) (by omega) hw24.1
          have h5_no3 : ¬ G.Adj (P'.f (Fin.last 5)) (P'.f ⟨3, by omega⟩) :=
            max_path_not_adj_last_pred P' hmax hw' (m := 4) (by omega) (by omega) hw24.2
          have hle := degree_le_of_neighbor_sub G (P'.f (Fin.last 5))
              {P'.f ⟨2, by omega⟩, P'.f ⟨4, by omega⟩} fun u hu => by
            have hm := h5_sub u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
            rcases hm with rfl | rfl | rfl | rfl
            · exact absurd hu h5_no1
            · exact Or.inl rfl
            · exact absurd hu h5_no3
            · exact Or.inr rfl
          have hc : ({P'.f ⟨2, by omega⟩, P'.f ⟨4, by omega⟩} : Finset V).card ≤ 2 := Finset.card_le_two
          omega

/-! ## 5. Theorem 3: Unconditional `delZ_s3_n8_or_ls6` (and WOWII #190 corollaries) -/

omit [Fintype V] [DecidableEq V] in
private lemma not_max_of_fin8 {G : SimpleGraph V}
    (hmax : ∀ k', PathVec G k' → k' ≤ 6)
    (vert : Fin 8 → V) (hinj : Function.Injective vert)
    (seq : Fin 8 → Fin 8) (hseq : Function.Injective seq)
    (hadj : ∀ i : Fin 7, G.Adj (vert (seq i.castSucc)) (vert (seq i.succ))) : False := by
  have := hmax 7 ⟨fun i => vert (seq i), hinj.comp hseq, hadj⟩
  omega

/-- Subcase `n = 8, k = 4`: impossible unconditionally. -/
private lemma delZ_s3_n8_k4_false (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hn : Fintype.card V = 8) {P : PathVec G 4} (hmax : ∀ k', PathVec G k' → k' ≤ 4)
    (hP0 : P.f 0 = z) : False := by
  obtain ⟨u1, u2, u3, h12, h13, h23, hu1, hu2, hu3, honly⟩ := exists_three_outside P (by omega)
  have hdeg_out : ∀ u : V, u ∉ Set.range P.f → 3 ≤ G.degree u := fun u hu =>
    hrest u (fun h => hu ⟨0, hP0.trans h.symm⟩)
  -- Every outside vertex has a neighbor among {u1, u2, u3}
  have hex_in_O : ∀ u : V, u ∉ Set.range P.f → ∃ v : V, v ∉ Set.range P.f ∧ G.Adj u v := by
    intro u hu
    by_contra hno; push Not at hno
    have hsub : ∀ x : V, G.Adj u x →
        x ∈ ({P.f ⟨1, by omega⟩, P.f ⟨2, by omega⟩, P.f ⟨3, by omega⟩} : Finset V) := by
      intro x hx
      by_cases hm : x ∈ Set.range P.f
      · obtain ⟨j, rfl⟩ := hm
        have hne0 : j.1 ≠ 0 := fun h0 =>
          max_path_not_adj_outside_start P hmax hu (by convert hx.symm using 2; exact Fin.ext h0.symm)
        have hne4 : j.1 ≠ 4 := fun h4 =>
          max_path_not_adj_outside_end P hmax hu
            (by convert hx.symm using 2; exact Fin.ext (by simp [Fin.last, h4]))
        have hj := j.2
        have : j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3 := by omega
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases this with h | h | h
        · left; congr 1; exact Fin.ext h
        · right; left; congr 1; exact Fin.ext h
        · right; right; congr 1; exact Fin.ext h
      · exact absurd hx (hno x hm)
    have h12' : ¬ (G.Adj u (P.f ⟨1, by omega⟩) ∧ G.Adj u (P.f ⟨2, by omega⟩)) :=
      fun ⟨a, b⟩ => max_path_no_consec_adj P hmax hu ⟨1, by omega⟩ a b
    by_cases ha1 : G.Adj u (P.f ⟨1, by omega⟩)
    · have ha2 : ¬ G.Adj u (P.f ⟨2, by omega⟩) := fun h => h12' ⟨ha1, h⟩
      have hle := degree_le_of_neighbor_sub G u {P.f ⟨1, by omega⟩, P.f ⟨3, by omega⟩} fun x hx => by
        have hm := hsub x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd hx ha2
        · exact Or.inr rfl
      have hc : ({P.f ⟨1, by omega⟩, P.f ⟨3, by omega⟩} : Finset V).card ≤ 2 := Finset.card_le_two
      have := hdeg_out u hu; omega
    · have hle := degree_le_of_neighbor_sub G u {P.f ⟨2, by omega⟩, P.f ⟨3, by omega⟩} fun x hx => by
        have hm := hsub x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with rfl | rfl | rfl
        · exact absurd hx ha1
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hc : ({P.f ⟨2, by omega⟩, P.f ⟨3, by omega⟩} : Finset V).card ≤ 2 := Finset.card_le_two
      have := hdeg_out u hu; omega
  -- In a 3-vertex graph where every vertex has degree ≥ 1, there is a P3: x - w - u
  obtain ⟨x, w, u, hxw_ne, hxu_ne, hwu_ne, hx, hw, hu, hxw, hwu⟩ :
      ∃ x w u : V, x ≠ w ∧ x ≠ u ∧ w ≠ u ∧
        x ∉ Set.range P.f ∧ w ∉ Set.range P.f ∧ u ∉ Set.range P.f ∧
        G.Adj x w ∧ G.Adj w u := by
    obtain ⟨v1, hv1, h1v⟩ := hex_in_O u1 hu1
    rcases honly v1 hv1 with hv1_eq | hv1_eq | hv1_eq
    · rw [hv1_eq] at h1v; exact absurd rfl h1v.ne
    · -- u1 ~ u2; check neighbor of u3
      rw [hv1_eq] at h1v
      obtain ⟨v3, hv3, h3v⟩ := hex_in_O u3 hu3
      rcases honly v3 hv3 with hv3_eq | hv3_eq | hv3_eq
      · rw [hv3_eq] at h3v; exact ⟨u2, u1, u3, h12.symm, h23, h13, hu2, hu1, hu3, h1v.symm, h3v.symm⟩
      · rw [hv3_eq] at h3v; exact ⟨u1, u2, u3, h12, h13, h23, hu1, hu2, hu3, h1v, h3v.symm⟩
      · rw [hv3_eq] at h3v; exact absurd rfl h3v.ne
    · -- u1 ~ u3; check neighbor of u2
      rw [hv1_eq] at h1v
      obtain ⟨v2, hv2, h2v⟩ := hex_in_O u2 hu2
      rcases honly v2 hv2 with hv2_eq | hv2_eq | hv2_eq
      · rw [hv2_eq] at h2v; exact ⟨u3, u1, u2, h13.symm, h23.symm, h12, hu3, hu1, hu2, h1v.symm, h2v.symm⟩
      · rw [hv2_eq] at h2v; exact absurd rfl h2v.ne
      · rw [hv2_eq] at h2v; exact ⟨u1, u3, u2, h13, h12, h23.symm, hu1, hu3, hu2, h1v, h2v.symm⟩
  -- u has degree ≥ 3 and at most 2 neighbors outside P (namely x, w), so u has a neighbor on P
  have hex_u_P : ∃ j : Fin 5, G.Adj u (P.f j) := by
    by_contra hno; push Not at hno
    have hle := degree_le_of_neighbor_sub G u {x, w} fun y hy => by
      by_cases hm : y ∈ Set.range P.f
      · obtain ⟨j, rfl⟩ := hm; exact absurd hy (hno j)
      · -- every vertex outside P is one of x, w, u
        have hy_in : y = x ∨ y = w ∨ y = u := by
          rcases honly x hx with rfl | rfl | rfl <;>
          rcases honly w hw with rfl | rfl | rfl <;>
          rcases honly u hu with rfl | rfl | rfl <;>
          rcases honly y hm with rfl | rfl | rfl <;>
          first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) |
                  exact absurd rfl hxw_ne | exact absurd rfl hxu_ne | exact absurd rfl hwu_ne
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hy_in with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd rfl hy.ne
    have hc : ({x, w} : Finset V).card ≤ 2 := Finset.card_le_two
    have := hdeg_out u hu; omega
  obtain ⟨j, huj⟩ := hex_u_P
  have hj := j.2
  have hne0 : j.1 ≠ 0 := fun h0 =>
    max_path_not_adj_outside_start P hmax hu (by convert huj.symm using 2; exact Fin.ext h0.symm)
  have hne4 : j.1 ≠ 4 := fun h4 =>
    max_path_not_adj_outside_end P hmax hu
      (by convert huj.symm using 2; exact Fin.ext (by simp [Fin.last, h4]))
  have : j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3 := by omega
  rcases this with h | h | h
  · exact max_path_no_edge_out_one P hmax (by omega) hu hw hwu_ne.symm hwu.symm
      (by convert huj using 2; exact Fin.ext h.symm)
  · exact max_path_no_p3_out_two P hmax (by omega) hx hw hu hxw_ne hxu_ne hwu_ne hxw hwu
      (by convert huj using 2; exact Fin.ext h.symm)
  · exact max_path_no_edge_out_pred P hmax (by omega) hu hw hwu_ne.symm hwu.symm
      (by convert huj using 2; exact Fin.ext h.symm)

/-- Subcase `n = 8, k = 5`: impossible unconditionally. -/
private lemma delZ_s3_n8_k5_false (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hn : Fintype.card V = 8) {P : PathVec G 5} (hmax : ∀ k', PathVec G k' → k' ≤ 5)
    (hP0 : P.f 0 = z) : False := by
  obtain ⟨u, w, huw_ne, hu, hw, honly⟩ := exists_two_outside P (by omega)
  have hdeg_u : 3 ≤ G.degree u := hrest u (fun h => hu ⟨0, hP0.trans h.symm⟩)
  have hsub : ∀ x : V, G.Adj u x →
      x ∈ ({P.f ⟨1, by omega⟩, P.f ⟨2, by omega⟩, P.f ⟨3, by omega⟩, P.f ⟨4, by omega⟩, w} : Finset V) := by
    intro x hx
    by_cases hm : x ∈ Set.range P.f
    · obtain ⟨j, rfl⟩ := hm
      have hne0 : j.1 ≠ 0 := fun h0 =>
        max_path_not_adj_outside_start P hmax hu (by convert hx.symm using 2; exact Fin.ext h0.symm)
      have hne5 : j.1 ≠ 5 := fun h5 =>
        max_path_not_adj_outside_end P hmax hu
          (by convert hx.symm using 2; exact Fin.ext (by simp [Fin.last, h5]))
      have hj := j.2
      have : j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3 ∨ j.1 = 4 := by omega
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases this with h | h | h | h
      · left; congr 1; exact Fin.ext h
      · right; left; congr 1; exact Fin.ext h
      · right; right; left; congr 1; exact Fin.ext h
      · right; right; right; left; congr 1; exact Fin.ext h
    · rcases honly x hm with rfl | rfl
      · exact absurd rfl hx.ne
      · simp
  by_cases huw : G.Adj u w
  · have hno1 : ¬ G.Adj u (P.f ⟨1, by omega⟩) :=
      fun h => max_path_no_edge_out_one P hmax (by omega) hu hw huw_ne huw h
    have hno4 : ¬ G.Adj u (P.f ⟨4, by omega⟩) :=
      fun h => max_path_no_edge_out_pred P hmax (by omega) hu hw huw_ne huw h
    have h23 : ¬ (G.Adj u (P.f ⟨2, by omega⟩) ∧ G.Adj u (P.f ⟨3, by omega⟩)) :=
      fun ⟨a, b⟩ => max_path_no_consec_adj P hmax hu ⟨2, by omega⟩ a b
    by_cases ha2 : G.Adj u (P.f ⟨2, by omega⟩)
    · have ha3 : ¬ G.Adj u (P.f ⟨3, by omega⟩) := fun h => h23 ⟨ha2, h⟩
      have hle := degree_le_of_neighbor_sub G u {P.f ⟨2, by omega⟩, w} fun x hx => by
        have hm := hsub x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl | rfl
        · exact absurd hx hno1
        · exact Or.inl rfl
        · exact absurd hx ha3
        · exact absurd hx hno4
        · exact Or.inr rfl
      have hc : ({P.f ⟨2, by omega⟩, w} : Finset V).card ≤ 2 := Finset.card_le_two
      omega
    · have hle := degree_le_of_neighbor_sub G u {P.f ⟨3, by omega⟩, w} fun x hx => by
        have hm := hsub x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl | rfl
        · exact absurd hx hno1
        · exact absurd hx ha2
        · exact Or.inl rfl
        · exact absurd hx hno4
        · exact Or.inr rfl
      have hc : ({P.f ⟨3, by omega⟩, w} : Finset V).card ≤ 2 := Finset.card_le_two
      omega
  · -- u ≁ w: N(u) ⊆ {1, 2, 3, 4} of size 4, no consecutive pairs
    have h12 : ¬ (G.Adj u (P.f ⟨1, by omega⟩) ∧ G.Adj u (P.f ⟨2, by omega⟩)) :=
      fun ⟨a, b⟩ => max_path_no_consec_adj P hmax hu ⟨1, by omega⟩ a b
    have h34 : ¬ (G.Adj u (P.f ⟨3, by omega⟩) ∧ G.Adj u (P.f ⟨4, by omega⟩)) :=
      fun ⟨a, b⟩ => max_path_no_consec_adj P hmax hu ⟨3, by omega⟩ a b
    by_cases ha1 : G.Adj u (P.f ⟨1, by omega⟩)
    · have ha2 : ¬ G.Adj u (P.f ⟨2, by omega⟩) := fun h => h12 ⟨ha1, h⟩
      by_cases ha3 : G.Adj u (P.f ⟨3, by omega⟩)
      · have ha4 : ¬ G.Adj u (P.f ⟨4, by omega⟩) := fun h => h34 ⟨ha3, h⟩
        have hle := degree_le_of_neighbor_sub G u {P.f ⟨1, by omega⟩, P.f ⟨3, by omega⟩} fun x hx => by
          have hm := hsub x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
          rcases hm with rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd hx ha2
          · exact Or.inr rfl
          · exact absurd hx ha4
          · exact absurd hx huw
        have hc : ({P.f ⟨1, by omega⟩, P.f ⟨3, by omega⟩} : Finset V).card ≤ 2 := Finset.card_le_two
        omega
      · have hle := degree_le_of_neighbor_sub G u {P.f ⟨1, by omega⟩, P.f ⟨4, by omega⟩} fun x hx => by
          have hm := hsub x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
          rcases hm with rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd hx ha2
          · exact absurd hx ha3
          · exact Or.inr rfl
          · exact absurd hx huw
        have hc : ({P.f ⟨1, by omega⟩, P.f ⟨4, by omega⟩} : Finset V).card ≤ 2 := Finset.card_le_two
        omega
    · by_cases ha3 : G.Adj u (P.f ⟨3, by omega⟩)
      · have ha4 : ¬ G.Adj u (P.f ⟨4, by omega⟩) := fun h => h34 ⟨ha3, h⟩
        have hle := degree_le_of_neighbor_sub G u {P.f ⟨2, by omega⟩, P.f ⟨3, by omega⟩} fun x hx => by
          have hm := hsub x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
          rcases hm with rfl | rfl | rfl | rfl | rfl
          · exact absurd hx ha1
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hx ha4
          · exact absurd hx huw
        have hc : ({P.f ⟨2, by omega⟩, P.f ⟨3, by omega⟩} : Finset V).card ≤ 2 := Finset.card_le_two
        omega
      · have hle := degree_le_of_neighbor_sub G u {P.f ⟨2, by omega⟩, P.f ⟨4, by omega⟩} fun x hx => by
          have hm := hsub x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
          rcases hm with rfl | rfl | rfl | rfl | rfl
          · exact absurd hx ha1
          · exact Or.inl rfl
          · exact absurd hx ha3
          · exact Or.inr rfl
          · exact absurd hx huw
        have hc : ({P.f ⟨2, by omega⟩, P.f ⟨4, by omega⟩} : Finset V).card ≤ 2 := Finset.card_le_two
        omega

/-- Subcase `n = 8, k = 6`: forces `6 ≤ Ls G` (either 2-CDS from `K_{3,5}`-type or 1-CDS from bowtie+pendant). -/
private lemma delZ_s3_n8_k6_ls6 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hn : Fintype.card V = 8) {P : PathVec G 6} (hmax : ∀ k', PathVec G k' → k' ≤ 6) :
    (6 : ℝ) ≤ Ls G := by
  obtain ⟨w, hw, huniq⟩ := exists_unique_outside P (by omega)
  let p0 := P.f ⟨0, by omega⟩
  let p1 := P.f ⟨1, by omega⟩
  let p2 := P.f ⟨2, by omega⟩
  let p3 := P.f ⟨3, by omega⟩
  let p4 := P.f ⟨4, by omega⟩
  let p5 := P.f ⟨5, by omega⟩
  let p6 := P.f ⟨6, by omega⟩
  let vert : Fin 8 → V := fun t => if h : t.1 < 7 then P.f ⟨t.1, h⟩ else w
  have hvert_inj : Function.Injective vert := by
    intro a b hab; dsimp only [vert] at hab
    split_ifs at hab
    · have h := congrArg Fin.val (P.inj hab); dsimp at h; exact Fin.ext h
    · exact absurd ⟨_, hab⟩ hw
    · exact absurd ⟨_, hab.symm⟩ hw
    · exact Fin.ext (by omega)
  have hallV : ∀ v : V, v = p0 ∨ v = p1 ∨ v = p2 ∨ v = p3 ∨ v = p4 ∨ v = p5 ∨ v = p6 ∨ v = w := by
    intro v
    by_cases hm : v ∈ Set.range P.f
    · obtain ⟨j, rfl⟩ := hm
      fin_cases j <;> simp [p0, p1, p2, p3, p4, p5, p6]
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (huniq v hm)))))))
  have hw_sub : ∀ u : V, G.Adj w u → u ∈ ({p1, p2, p3, p4, p5} : Finset V) := by
    intro u hu
    rcases hallV u with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hu.symm (max_path_not_adj_outside_start P hmax hw)
    · simp
    · simp
    · simp
    · simp
    · simp
    · exact absurd hu.symm (max_path_not_adj_outside_end P hmax hw)
    · exact absurd rfl hu.ne
  -- w has at least one neighbor in {p1..p5}
  have hex_wm : ∃ m : ℕ, ∃ (_ : 1 ≤ m), ∃ (_ : m ≤ 5), G.Adj w (P.f ⟨m, by omega⟩) := by
    have hpos : 0 < (G.neighborFinset w).card := by
      rw [G.card_neighborFinset_eq_degree]; exact degree_pos_of_connected G hConn w
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    have hwu : G.Adj w u := (G.mem_neighborFinset w u).mp hu
    have hm := hw_sub u hwu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, by omega, by omega, hwu⟩
    · exact ⟨2, by omega, by omega, hwu⟩
    · exact ⟨3, by omega, by omega, hwu⟩
    · exact ⟨4, by omega, by omega, hwu⟩
    · exact ⟨5, by omega, by omega, hwu⟩
  have hno_ends : ¬ G.Adj p0 p6 := by
    obtain ⟨m, hm1, hm5, hwm⟩ := hex_wm
    exact max_path_not_adj_ends P hmax hw hm1 (by omega) hwm.symm
  by_cases hwz : w ≠ z
  · -- Case 6A: w ≠ z, so deg(w) ≥ 3 ⇒ N(w) = {p1, p3, p5}
    have hdegw : 3 ≤ G.degree w := hrest w hwz
    have hno_c : ∀ i : Fin 6, ¬ (G.Adj w (P.f i.castSucc) ∧ G.Adj w (P.f i.succ)) :=
      fun i ⟨a, b⟩ => max_path_no_consec_adj P hmax hw i a b
    have hnw2 : ¬ G.Adj w p2 := fun hw2 => by
      have hnw1 : ¬ G.Adj w p1 := fun h => hno_c ⟨1, by omega⟩ ⟨h, hw2⟩
      have hnw3 : ¬ G.Adj w p3 := fun h => hno_c ⟨2, by omega⟩ ⟨hw2, h⟩
      by_cases hw4 : G.Adj w p4
      · have hnw5 : ¬ G.Adj w p5 := fun h => hno_c ⟨4, by omega⟩ ⟨hw4, h⟩
        have hle := degree_le_of_neighbor_sub G w {p2, p4} fun u hu => by
          have hm := hw_sub u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
          rcases hm with rfl | rfl | rfl | rfl | rfl
          · exact absurd hu hnw1
          · exact Or.inl rfl
          · exact absurd hu hnw3
          · exact Or.inr rfl
          · exact absurd hu hnw5
        have hc : ({p2, p4} : Finset V).card ≤ 2 := Finset.card_le_two; omega
      · have hle := degree_le_of_neighbor_sub G w {p2, p5} fun u hu => by
          have hm := hw_sub u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
          rcases hm with rfl | rfl | rfl | rfl | rfl
          · exact absurd hu hnw1
          · exact Or.inl rfl
          · exact absurd hu hnw3
          · exact absurd hu hw4
          · exact Or.inr rfl
        have hc : ({p2, p5} : Finset V).card ≤ 2 := Finset.card_le_two; omega
    have hnw4 : ¬ G.Adj w p4 := fun hw4 => by
      have hnw3 : ¬ G.Adj w p3 := fun h => hno_c ⟨3, by omega⟩ ⟨h, hw4⟩
      have hnw5 : ¬ G.Adj w p5 := fun h => hno_c ⟨4, by omega⟩ ⟨hw4, h⟩
      have hle := degree_le_of_neighbor_sub G w {p1, p4} fun u hu => by
        have hm := hw_sub u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd hu hnw2
        · exact absurd hu hnw3
        · exact Or.inr rfl
        · exact absurd hu hnw5
      have hc : ({p1, p4} : Finset V).card ≤ 2 := Finset.card_le_two; omega
    have hw1 : G.Adj w p1 := by
      by_contra hno
      have hle := degree_le_of_neighbor_sub G w {p3, p5} fun u hu => by
        have hm := hw_sub u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl | rfl
        · exact absurd hu hno
        · exact absurd hu hnw2
        · exact Or.inl rfl
        · exact absurd hu hnw4
        · exact Or.inr rfl
      have hc : ({p3, p5} : Finset V).card ≤ 2 := Finset.card_le_two; omega
    have hw3 : G.Adj w p3 := by
      by_contra hno
      have hle := degree_le_of_neighbor_sub G w {p1, p5} fun u hu => by
        have hm := hw_sub u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd hu hnw2
        · exact absurd hu hno
        · exact absurd hu hnw4
        · exact Or.inr rfl
      have hc : ({p1, p5} : Finset V).card ≤ 2 := Finset.card_le_two; omega
    have hw5 : G.Adj w p5 := by
      by_contra hno
      have hle := degree_le_of_neighbor_sub G w {p1, p3} fun u hu => by
        have hm := hw_sub u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd hu hnw2
        · exact Or.inr rfl
        · exact absurd hu hnw4
        · exact absurd hu hno
      have hc : ({p1, p3} : Finset V).card ≤ 2 := Finset.card_le_two; omega
    -- Now I = {p0, p2, p4, p6, w} is an independent set
    have hn02 : ¬ G.Adj p0 p2 := max_path_not_adj_zero_succ P hmax hw (m := 1) (by omega) (by omega) hw1
    have hn04 : ¬ G.Adj p0 p4 := max_path_not_adj_zero_succ P hmax hw (m := 3) (by omega) (by omega) hw3
    have hn64 : ¬ G.Adj p6 p4 := max_path_not_adj_last_pred P hmax hw (m := 5) (by omega) (by omega) hw5
    have hn62 : ¬ G.Adj p6 p2 := max_path_not_adj_last_pred P hmax hw (m := 3) (by omega) (by omega) hw3
    have hn24 : ¬ G.Adj p2 p4 := fun h24 => by
      -- Path: 0 - 1 - w - 3 - 2 - 4 - 5 - 6
      refine not_max_of_fin8 hmax vert hvert_inj ![0, 1, 7, 3, 2, 4, 5, 6] (by decide) fun i => ?_
      fin_cases i
      · exact P.adj ⟨0, by omega⟩
      · exact hw1.symm
      · exact hw3
      · exact (P.adj ⟨2, by omega⟩).symm
      · exact h24
      · exact P.adj ⟨4, by omega⟩
      · exact P.adj ⟨5, by omega⟩
    have hI_sub : ∀ x : V, (x = p0 ∨ x = p2 ∨ x = p4 ∨ x = p6 ∨ x = w) →
        ∀ u : V, G.Adj x u → u ∈ ({p1, p3, p5} : Finset V) := by
      intro x hx u hu
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · rcases hallV u with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hu.ne
        · simp
        · exact absurd hu hn02
        · simp
        · exact absurd hu hn04
        · simp
        · exact absurd hu hno_ends
        · exact absurd hu (max_path_not_adj_outside_start P hmax hw)
      · rcases hallV u with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hu.symm hn02
        · simp
        · exact absurd rfl hu.ne
        · simp
        · exact absurd hu hn24
        · simp
        · exact absurd hu.symm hn62
        · exact absurd hu.symm hnw2
      · rcases hallV u with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hu.symm hn04
        · simp
        · exact absurd hu.symm hn24
        · simp
        · exact absurd rfl hu.ne
        · simp
        · exact absurd hu.symm hn64
        · exact absurd hu.symm hnw4
      · rcases hallV u with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hu.symm hno_ends
        · simp
        · exact absurd hu hn62
        · simp
        · exact absurd hu hn64
        · simp
        · exact absurd rfl hu.ne
        · exact absurd hu (max_path_not_adj_outside_end P hmax hw)
      · rcases hallV u with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hu.symm (max_path_not_adj_outside_start P hmax hw)
        · simp
        · exact absurd hu hnw2
        · simp
        · exact absurd hu hnw4
        · simp
        · exact absurd hu.symm (max_path_not_adj_outside_end P hmax hw)
        · exact absurd rfl hu.ne
    -- Every x ∈ I with x ≠ z is adjacent to ALL of {p1, p3, p5}
    have hI_allS : ∀ x : V, (x = p0 ∨ x = p2 ∨ x = p4 ∨ x = p6 ∨ x = w) → x ≠ z →
        G.Adj x p1 ∧ G.Adj x p3 ∧ G.Adj x p5 := by
      intro x hx hxz
      have hdx : 3 ≤ G.degree x := hrest x hxz
      refine ⟨?_, ?_, ?_⟩
      · by_contra hno
        have hle := degree_le_of_neighbor_sub G x {p3, p5} fun u hu => by
          have hm := hI_sub x hx u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
          rcases hm with rfl | rfl | rfl
          · exact absurd hu hno
          · exact Or.inl rfl
          · exact Or.inr rfl
        have hc : ({p3, p5} : Finset V).card ≤ 2 := Finset.card_le_two; omega
      · by_contra hno
        have hle := degree_le_of_neighbor_sub G x {p1, p5} fun u hu => by
          have hm := hI_sub x hx u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
          rcases hm with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd hu hno
          · exact Or.inr rfl
        have hc : ({p1, p5} : Finset V).card ≤ 2 := Finset.card_le_two; omega
      · by_contra hno
        have hle := degree_le_of_neighbor_sub G x {p1, p3} fun u hu => by
          have hm := hI_sub x hx u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
          rcases hm with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hu hno
        have hc : ({p1, p3} : Finset V).card ≤ 2 := Finset.card_le_two; omega
    -- Pick s ∈ {p1, p3, p5} adjacent to every vertex of I (if z ∈ I, take a neighbor of z; else p1)
    obtain ⟨s, hsS, hsI⟩ : ∃ s : V, (s = p1 ∨ s = p3 ∨ s = p5) ∧
        ∀ x : V, (x = p0 ∨ x = p2 ∨ x = p4 ∨ x = p6 ∨ x = w) → G.Adj s x := by
      by_cases hzI : z = p0 ∨ z = p2 ∨ z = p4 ∨ z = p6 ∨ z = w
      · have hpos : 0 < (G.neighborFinset z).card := by
          rw [G.card_neighborFinset_eq_degree]; exact degree_pos_of_connected G hConn z
        obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos
        have hzs : G.Adj z s := (G.mem_neighborFinset z s).mp hs
        have hsS : s = p1 ∨ s = p3 ∨ s = p5 := by
          have hm := hI_sub z hzI s hzs; simpa using hm
        refine ⟨s, hsS, fun x hx => ?_⟩
        by_cases hxz : x = z
        · subst hxz; exact hzs.symm
        · have hall := hI_allS x hx hxz
          rcases hsS with rfl | rfl | rfl
          · exact hall.1.symm
          · exact hall.2.1.symm
          · exact hall.2.2.symm
      · refine ⟨p1, Or.inl rfl, fun x hx => ?_⟩
        have hxz : x ≠ z := fun h => hzI (h ▸ hx)
        exact (hI_allS x hx hxz).1.symm
    -- {s, w} is a 2-vertex CDS ⇒ 8 - 2 = 6 ≤ Ls G
    have hsw : G.Adj s w := hsI w (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    have hcds := ls_ge_of_cds_two G s w hsw fun v => by
      rcases hallV v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inl (hsI p0 (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr hw1))
      · exact Or.inr (Or.inr (Or.inl (hsI p2 (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr hw3))
      · exact Or.inr (Or.inr (Or.inl (hsI p4 (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr hw5))
      · exact Or.inr (Or.inr (Or.inl (hsI p6 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inl rfl)
    rw [hn] at hcds; norm_num at hcds; exact hcds
  · -- Case 6B: w = z, so ALL 7 vertices of P have degree ≥ 3!
    push Not at hwz
    have hdegP : ∀ j : Fin 7, 3 ≤ G.degree (P.f j) := fun j =>
      hrest (P.f j) (fun h => hw ⟨j, h.trans hwz.symm⟩)
    obtain ⟨m0, hm0_1, hm0_5, hwm0⟩ := hex_wm
    have hno_swap : ∀ i : Fin 6, ¬ (G.Adj p0 (P.f i.succ) ∧ G.Adj (P.f i.castSucc) p6) :=
      fun i h => max_path_no_ore_swap P hmax hw (m := m0) (by omega) hwm0.symm i h
    -- Define A, B ⊆ Fin 6; both have card ≥ 3 and are disjoint, so they partition Fin 6!
    let A : Finset (Fin 6) := Finset.univ.filter (fun i : Fin 6 => G.Adj p0 (P.f i.succ))
    let B : Finset (Fin 6) := Finset.univ.filter (fun i : Fin 6 => G.Adj (P.f i.castSucc) p6)
    have hA_ge : 3 ≤ A.card := by
      have h0 := hdegP 0
      rw [← G.card_neighborFinset_eq_degree] at h0
      have hsub : G.neighborFinset p0 ⊆ A.image (fun i : Fin 6 => P.f i.succ) := by
        intro u hu; rw [G.mem_neighborFinset] at hu
        obtain ⟨j, rfl⟩ := max_path_adj_mem_range_zero P hmax hu
        have hj0 : j.1 ≠ 0 := fun h => hu.ne (congrArg P.f (Fin.ext (by simp [h])))
        refine Finset.mem_image.mpr ⟨⟨j.1 - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · convert hu using 2; exact Fin.ext (by simp; omega)
        · congr 1; exact Fin.ext (by simp; omega)
      exact h0.trans ((Finset.card_le_card hsub).trans Finset.card_image_le)
    have hB_ge : 3 ≤ B.card := by
      have h6 := hdegP ⟨6, by omega⟩
      rw [← G.card_neighborFinset_eq_degree] at h6
      have hsub : G.neighborFinset p6 ⊆ B.image (fun i : Fin 6 => P.f i.castSucc) := by
        intro u hu; rw [G.mem_neighborFinset] at hu
        obtain ⟨j, rfl⟩ := max_path_adj_mem_range_last P hmax hu
        have hj6 : j.1 ≠ 6 := fun h => hu.ne (congrArg P.f (Fin.ext (by simp [h])))
        refine Finset.mem_image.mpr ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        have hcs : (⟨j.1, by omega⟩ : Fin 6).castSucc = j := Fin.ext rfl
        rw [hcs]; exact hu.symm
      exact h6.trans ((Finset.card_le_card hsub).trans Finset.card_image_le)
    have hAB_disj : Disjoint A B := Finset.disjoint_left.mpr fun i hiA hiB =>
      hno_swap i ⟨(Finset.mem_filter.mp hiA).2, (Finset.mem_filter.mp hiB).2⟩
    have hAB_union : A ∪ B = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_union_of_disjoint hAB_disj, Finset.card_univ, Fintype.card_fin]; omega
    have hA_card : A.card = 3 := by
      have := congrArg Finset.card hAB_union
      rw [Finset.card_union_of_disjoint hAB_disj, Finset.card_univ, Fintype.card_fin] at this; omega
    have hpart : ∀ i : Fin 6, G.Adj p0 (P.f i.succ) ↔ ¬ G.Adj (P.f i.castSucc) p6 := by
      intro i
      constructor
      · intro h0 h6; exact hno_swap i ⟨h0, h6⟩
      · intro h6
        have hm : i ∈ A ∪ B := by rw [hAB_union]; exact Finset.mem_univ i
        rcases Finset.mem_union.mp hm with hA | hB
        · exact (Finset.mem_filter.mp hA).2
        · exact absurd (Finset.mem_filter.mp hB).2 h6
    -- Note 0 ∈ A (p0 ~ p1) and 5 ∈ B (p5 ~ p6, so 5 ∉ A)
    have h0A : (⟨0, by omega⟩ : Fin 6) ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.adj ⟨0, by omega⟩⟩
    have h5nA : (⟨5, by omega⟩ : Fin 6) ∉ A := fun h => hno_swap ⟨5, by omega⟩ ⟨(Finset.mem_filter.mp h).2, P.adj ⟨5, by omega⟩⟩
    -- For ANY m ∈ {1..5} with w ~ P.f m: m ∉ A (so p_m ~ p6) and m-1 ∈ A (so p0 ~ p_m)
    have hwm_part : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hm5 : m ≤ 5), G.Adj w (P.f ⟨m, by omega⟩) →
        G.Adj p0 (P.f ⟨m, by omega⟩) ∧ G.Adj (P.f ⟨m, by omega⟩) p6 := by
      intro m hm1 hm5 hwm
      have h1 : ¬ G.Adj p0 (P.f ⟨m + 1, by omega⟩) :=
        max_path_not_adj_zero_succ P hmax hw hm1 (by omega) hwm
      have h2 : ¬ G.Adj p6 (P.f ⟨m - 1, by omega⟩) :=
        max_path_not_adj_last_pred P hmax hw hm1 (by omega) hwm
      refine ⟨?_, ?_⟩
      · have hcs : (⟨m - 1, by omega⟩ : Fin 6).castSucc = ⟨m - 1, by omega⟩ := Fin.ext rfl
        have := (hpart ⟨m - 1, by omega⟩).mpr (fun h => h2 (by rw [hcs] at h; exact h.symm))
        convert this using 2; exact Fin.ext (by simp; omega)
      · by_contra hno
        have hcs : (⟨m, by omega⟩ : Fin 6).castSucc = ⟨m, by omega⟩ := Fin.ext rfl
        have hsc : (⟨m, by omega⟩ : Fin 6).succ = ⟨m + 1, by omega⟩ := Fin.ext rfl
        have := (hpart ⟨m, by omega⟩).mpr (fun h => hno (by rw [hcs] at h; exact h))
        rw [hsc] at this; exact h1 this
    -- Count how many of {1, 2, 3, 4} lie in A: must be exactly 2!
    have hA_cnt : (if G.Adj p0 p2 then 1 else 0) + (if G.Adj p0 p3 then 1 else 0) +
        (if G.Adj p0 p4 then 1 else 0) + (if G.Adj p0 p5 then 1 else 0) = 2 := by
      have h1 : (∑ i : Fin 6, if i ∈ A then (1 : ℕ) else 0) = A.card := by
        rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
      rw [hA_card, Fin.sum_univ_six] at h1
      have h0 : (0 : Fin 6) ∈ A := h0A
      have h5 : (5 : Fin 6) ∉ A := h5nA
      simp only [h0, h5, ↓reduceIte] at h1
      have hm1 : ((1 : Fin 6) ∈ A) ↔ G.Adj p0 p2 := by simp [A, p2]
      have hm2 : ((2 : Fin 6) ∈ A) ↔ G.Adj p0 p3 := by simp [A, p3]
      have hm3 : ((3 : Fin 6) ∈ A) ↔ G.Adj p0 p4 := by simp [A, p4]
      have hm4 : ((4 : Fin 6) ∈ A) ↔ G.Adj p0 p5 := by simp [A, p5]
      simp only [hm1, hm2, hm3, hm4] at h1
      omega
    by_cases e1 : G.Adj p0 p2 <;> by_cases e2 : G.Adj p0 p3 <;>
      by_cases e3 : G.Adj p0 p4 <;> by_cases e4 : G.Adj p0 p5
    -- Check all 16 combinations: 10 fail hA_cnt, 6 remain!
    · exfalso; simp [e1, e2, e3, e4] at hA_cnt
    · exfalso; simp [e1, e2, e3, e4] at hA_cnt
    · exfalso; simp [e1, e2, e3, e4] at hA_cnt
    · -- CASE 1: (T,T,F,F) -> A = {0,1,2}, B = {3,4,5} ⇒ p3 is universal (1-CDS ⇒ Ls ≥ 7 ≥ 6)
      have h63 : G.Adj p3 p6 := (by by_contra h; exact e3 ((hpart ⟨3, by omega⟩).mpr h))
      have h64 : G.Adj p4 p6 := (by by_contra h; exact e4 ((hpart ⟨4, by omega⟩).mpr h))
      have hn61 : ¬ G.Adj p1 p6 := (hpart ⟨1, by omega⟩).mp e1
      have hn62 : ¬ G.Adj p2 p6 := (hpart ⟨2, by omega⟩).mp e2
      have hw3 : G.Adj w p3 := by
        have hm0 := hwm_part m0 hm0_1 hm0_5 hwm0
        have : m0 = 1 ∨ m0 = 2 ∨ m0 = 3 ∨ m0 = 4 ∨ m0 = 5 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl
        · exact absurd hm0.2 hn61
        · exact absurd hm0.2 hn62
        · exact hwm0
        · exact absurd hm0.1 e3
        · exact absurd hm0.1 e4
      -- Show p1 ~ p3
      have h13 : G.Adj p1 p3 := by
        have hn1w : ¬ G.Adj w p1 := fun h => hn61 (hwm_part 1 (by omega) (by omega) h).2
        have hn14 : ¬ G.Adj p1 p4 := fun h14 => by
          -- Path: w - 3 - 0 - 2 - 1 - 4 - 5 - 6
          refine not_max_of_fin8 hmax vert hvert_inj ![7, 3, 0, 2, 1, 4, 5, 6] (by decide) fun i => ?_
          fin_cases i
          · exact hw3
          · exact e2.symm
          · exact e1
          · exact (P.adj ⟨1, by omega⟩).symm
          · exact h14
          · exact P.adj ⟨4, by omega⟩
          · exact P.adj ⟨5, by omega⟩
        have hn15 : ¬ G.Adj p1 p5 := fun h15 => by
          -- Path: w - 3 - 4 - 6 - 5 - 1 - 0 - 2
          refine not_max_of_fin8 hmax vert hvert_inj ![7, 3, 4, 6, 5, 1, 0, 2] (by decide) fun i => ?_
          fin_cases i
          · exact hw3
          · exact P.adj ⟨3, by omega⟩
          · exact h64
          · exact (P.adj ⟨5, by omega⟩).symm
          · exact h15.symm
          · exact (P.adj ⟨0, by omega⟩).symm
          · exact e1
        by_contra hno
        have hle := degree_le_of_neighbor_sub G p1 {p0, p2} fun u hu => by
          rcases hallV u with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · simp
          · exact absurd rfl hu.ne
          · simp
          · exact absurd hu hno
          · exact absurd hu hn14
          · exact absurd hu hn15
          · exact absurd hu hn61
          · exact absurd hu.symm hn1w
        have hc : ({p0, p2} : Finset V).card ≤ 2 := Finset.card_le_two
        have : 3 ≤ G.degree p1 := hdegP ⟨1, by omega⟩; omega
      -- Show p5 ~ p3
      have h53 : G.Adj p5 p3 := by
        have hn5w : ¬ G.Adj w p5 := fun h => e4 (hwm_part 5 (by omega) (by omega) h).1
        have hn52 : ¬ G.Adj p5 p2 := fun h52 => by
          -- Path: w - 3 - 6 - 4 - 5 - 2 - 1 - 0
          refine not_max_of_fin8 hmax vert hvert_inj ![7, 3, 6, 4, 5, 2, 1, 0] (by decide) fun i => ?_
          fin_cases i
          · exact hw3
          · exact h63
          · exact h64.symm
          · exact P.adj ⟨4, by omega⟩
          · exact h52
          · exact (P.adj ⟨1, by omega⟩).symm
          · exact (P.adj ⟨0, by omega⟩).symm
        have hn51 : ¬ G.Adj p5 p1 := fun h51 => by
          -- Path: w - 3 - 4 - 6 - 5 - 1 - 0 - 2
          refine not_max_of_fin8 hmax vert hvert_inj ![7, 3, 4, 6, 5, 1, 0, 2] (by decide) fun i => ?_
          fin_cases i
          · exact hw3
          · exact P.adj ⟨3, by omega⟩
          · exact h64
          · exact (P.adj ⟨5, by omega⟩).symm
          · exact h51
          · exact (P.adj ⟨0, by omega⟩).symm
          · exact e1
        by_contra hno
        have hle := degree_le_of_neighbor_sub G p5 {p4, p6} fun u hu => by
          rcases hallV u with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hu.symm e4
          · exact absurd hu hn51
          · exact absurd hu hn52
          · exact absurd hu hno
          · simp
          · exact absurd rfl hu.ne
          · simp
          · exact absurd hu.symm hn5w
        have hc : ({p4, p6} : Finset V).card ≤ 2 := Finset.card_le_two
        have : 3 ≤ G.degree p5 := hdegP ⟨5, by omega⟩; omega
      have hcds := ls_ge_of_cds_one G p3 fun v => by
        rcases hallV v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inr e2.symm
        · exact Or.inr h13.symm
        · exact Or.inr (P.adj ⟨2, by omega⟩).symm
        · exact Or.inl rfl
        · exact Or.inr (P.adj ⟨3, by omega⟩)
        · exact Or.inr h53.symm
        · exact Or.inr h63
        · exact Or.inr hw3.symm
      rw [hn] at hcds; norm_num at hcds; linarith
    · exfalso; simp [e1, e2, e3, e4] at hA_cnt
    · -- CASE 2: (T,F,T,F) -> A = {0,1,3}, B = {2,4,5}
      exfalso
      have h62 : G.Adj p2 p6 := (by by_contra h; exact e2 ((hpart ⟨2, by omega⟩).mpr h))
      have h64 : G.Adj p4 p6 := (by by_contra h; exact e4 ((hpart ⟨4, by omega⟩).mpr h))
      have hn61 : ¬ G.Adj p1 p6 := (hpart ⟨1, by omega⟩).mp e1
      have hn63 : ¬ G.Adj p3 p6 := (hpart ⟨3, by omega⟩).mp e3
      have hn3w : ¬ G.Adj w p3 := fun h => hn63 (hwm_part 3 (by omega) (by omega) h).2
      -- deg(p3) ≥ 3 ⇒ p3 ~ p1 ∨ p3 ~ p5
      have h3_15 : G.Adj p3 p1 ∨ G.Adj p3 p5 := by
        by_contra hno; push Not at hno
        have hle := degree_le_of_neighbor_sub G p3 {p2, p4} fun u hu => by
          rcases hallV u with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hu.symm e2
          · exact absurd hu hno.1
          · simp
          · exact absurd rfl hu.ne
          · simp
          · exact absurd hu hno.2
          · exact absurd hu hn63
          · exact absurd hu.symm hn3w
        have hc : ({p2, p4} : Finset V).card ≤ 2 := Finset.card_le_two
        have : 3 ≤ G.degree p3 := hdegP ⟨3, by omega⟩; omega
      have hm0 := hwm_part m0 hm0_1 hm0_5 hwm0
      have : m0 = 1 ∨ m0 = 2 ∨ m0 = 3 ∨ m0 = 4 ∨ m0 = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · exact absurd hm0.2 hn61
      · rcases h3_15 with h31 | h35
        · -- m=2, 3~1: w - 2 - 0 - 1 - 3 - 4 - 5 - 6
          refine not_max_of_fin8 hmax vert hvert_inj ![7, 2, 0, 1, 3, 4, 5, 6] (by decide) fun i => ?_
          fin_cases i
          · exact hwm0
          · exact e1.symm
          · exact P.adj ⟨0, by omega⟩
          · exact h31.symm
          · exact P.adj ⟨3, by omega⟩
          · exact P.adj ⟨4, by omega⟩
          · exact P.adj ⟨5, by omega⟩
        · -- m=2, 3~5: w - 2 - 1 - 0 - 4 - 3 - 5 - 6
          refine not_max_of_fin8 hmax vert hvert_inj ![7, 2, 1, 0, 4, 3, 5, 6] (by decide) fun i => ?_
          fin_cases i
          · exact hwm0
          · exact (P.adj ⟨1, by omega⟩).symm
          · exact (P.adj ⟨0, by omega⟩).symm
          · exact e3
          · exact (P.adj ⟨3, by omega⟩).symm
          · exact h35
          · exact P.adj ⟨5, by omega⟩
      · exact absurd hm0.2 hn63
      · rcases h3_15 with h31 | h35
        · -- m=4, 3~1: w - 4 - 5 - 6 - 2 - 0 - 1 - 3
          refine not_max_of_fin8 hmax vert hvert_inj ![7, 4, 5, 6, 2, 0, 1, 3] (by decide) fun i => ?_
          fin_cases i
          · exact hwm0
          · exact P.adj ⟨4, by omega⟩
          · exact P.adj ⟨5, by omega⟩
          · exact h62.symm
          · exact e1.symm
          · exact P.adj ⟨0, by omega⟩
          · exact h31.symm
        · -- m=4, 3~5: w - 4 - 0 - 1 - 2 - 6 - 5 - 3
          refine not_max_of_fin8 hmax vert hvert_inj ![7, 4, 0, 1, 2, 6, 5, 3] (by decide) fun i => ?_
          fin_cases i
          · exact hwm0
          · exact e3.symm
          · exact P.adj ⟨0, by omega⟩
          · exact P.adj ⟨1, by omega⟩
          · exact h62
          · exact (P.adj ⟨5, by omega⟩).symm
          · exact h35.symm
      · exact absurd hm0.1 e4
    · -- CASE 3: (T,F,F,T) -> A = {0,1,4}, B = {2,3,5}
      exfalso
      have h62 : G.Adj p2 p6 := (by by_contra h; exact e2 ((hpart ⟨2, by omega⟩).mpr h))
      have h63 : G.Adj p3 p6 := (by by_contra h; exact e3 ((hpart ⟨3, by omega⟩).mpr h))
      have hn61 : ¬ G.Adj p1 p6 := (hpart ⟨1, by omega⟩).mp e1
      have hm0 := hwm_part m0 hm0_1 hm0_5 hwm0
      have : m0 = 1 ∨ m0 = 2 ∨ m0 = 3 ∨ m0 = 4 ∨ m0 = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · exact absurd hm0.2 hn61
      · -- m=2: w - 2 - 1 - 0 - 5 - 4 - 3 - 6
        refine not_max_of_fin8 hmax vert hvert_inj ![7, 2, 1, 0, 5, 4, 3, 6] (by decide) fun i => ?_
        fin_cases i
        · exact hwm0
        · exact (P.adj ⟨1, by omega⟩).symm
        · exact (P.adj ⟨0, by omega⟩).symm
        · exact e4
        · exact (P.adj ⟨4, by omega⟩).symm
        · exact (P.adj ⟨3, by omega⟩).symm
        · exact h63
      · exact absurd hm0.1 e2
      · exact absurd hm0.1 e3
      · -- m=5: w - 5 - 4 - 3 - 6 - 2 - 1 - 0
        refine not_max_of_fin8 hmax vert hvert_inj ![7, 5, 4, 3, 6, 2, 1, 0] (by decide) fun i => ?_
        fin_cases i
        · exact hwm0
        · exact (P.adj ⟨4, by omega⟩).symm
        · exact (P.adj ⟨3, by omega⟩).symm
        · exact h63
        · exact h62.symm
        · exact (P.adj ⟨1, by omega⟩).symm
        · exact (P.adj ⟨0, by omega⟩).symm
    · exfalso; simp [e1, e2, e3, e4] at hA_cnt
    · exfalso; simp [e1, e2, e3, e4] at hA_cnt
    · -- CASE 4: (F,T,T,F) -> A = {0,2,3}, B = {1,4,5}
      exfalso
      have h61 : G.Adj p1 p6 := (by by_contra h; exact e1 ((hpart ⟨1, by omega⟩).mpr h))
      have hn62 : ¬ G.Adj p2 p6 := (hpart ⟨2, by omega⟩).mp e2
      have hn63 : ¬ G.Adj p3 p6 := (hpart ⟨3, by omega⟩).mp e3
      have hm0 := hwm_part m0 hm0_1 hm0_5 hwm0
      have : m0 = 1 ∨ m0 = 2 ∨ m0 = 3 ∨ m0 = 4 ∨ m0 = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · -- m=1: w - 1 - 2 - 3 - 0 - 4 - 5 - 6
        refine not_max_of_fin8 hmax vert hvert_inj ![7, 1, 2, 3, 0, 4, 5, 6] (by decide) fun i => ?_
        fin_cases i
        · exact hwm0
        · exact P.adj ⟨1, by omega⟩
        · exact P.adj ⟨2, by omega⟩
        · exact e2.symm
        · exact e3
        · exact P.adj ⟨4, by omega⟩
        · exact P.adj ⟨5, by omega⟩
      · exact absurd hm0.2 hn62
      · exact absurd hm0.2 hn63
      · -- m=4: w - 4 - 5 - 6 - 1 - 2 - 3 - 0
        refine not_max_of_fin8 hmax vert hvert_inj ![7, 4, 5, 6, 1, 2, 3, 0] (by decide) fun i => ?_
        fin_cases i
        · exact hwm0
        · exact P.adj ⟨4, by omega⟩
        · exact P.adj ⟨5, by omega⟩
        · exact h61.symm
        · exact P.adj ⟨1, by omega⟩
        · exact P.adj ⟨2, by omega⟩
        · exact e2.symm
      · exact absurd hm0.1 e4
    · -- CASE 5: (F,T,F,T) -> A = {0,2,4}, B = {1,3,5} ⇒ K_{3,5}-type (2-CDS ⇒ 6 ≤ Ls G)
      have h61 : G.Adj p1 p6 := (by by_contra h; exact e1 ((hpart ⟨1, by omega⟩).mpr h))
      have h63 : G.Adj p3 p6 := (by by_contra h; exact e3 ((hpart ⟨3, by omega⟩).mpr h))
      have hn62 : ¬ G.Adj p2 p6 := (hpart ⟨2, by omega⟩).mp e2
      have hn64 : ¬ G.Adj p4 p6 := (hpart ⟨4, by omega⟩).mp e4
      have hnw2 : ¬ G.Adj w p2 := fun h => hn62 (hwm_part 2 (by omega) (by omega) h).2
      have hnw4 : ¬ G.Adj w p4 := fun h => hn64 (hwm_part 4 (by omega) (by omega) h).2
      have hm0 := hwm_part m0 hm0_1 hm0_5 hwm0
      have hm_135 : m0 = 1 ∨ m0 = 3 ∨ m0 = 5 := by
        have : m0 = 1 ∨ m0 = 2 ∨ m0 = 3 ∨ m0 = 4 ∨ m0 = 5 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd hwm0 hnw2
        · exact Or.inr (Or.inl rfl)
        · exact absurd hwm0 hnw4
        · exact Or.inr (Or.inr rfl)
      have hn24 : ¬ G.Adj p2 p4 := fun h24 => by
        rcases hm_135 with rfl | rfl | rfl
        · -- m=1: w - 1 - 0 - 3 - 2 - 4 - 5 - 6
          refine not_max_of_fin8 hmax vert hvert_inj ![7, 1, 0, 3, 2, 4, 5, 6] (by decide) fun i => ?_
          fin_cases i
          · exact hwm0
          · exact (P.adj ⟨0, by omega⟩).symm
          · exact e2
          · exact (P.adj ⟨2, by omega⟩).symm
          · exact h24
          · exact P.adj ⟨4, by omega⟩
          · exact P.adj ⟨5, by omega⟩
        · -- m=3: w - 3 - 2 - 4 - 5 - 6 - 1 - 0
          refine not_max_of_fin8 hmax vert hvert_inj ![7, 3, 2, 4, 5, 6, 1, 0] (by decide) fun i => ?_
          fin_cases i
          · exact hwm0
          · exact (P.adj ⟨2, by omega⟩).symm
          · exact h24
          · exact P.adj ⟨4, by omega⟩
          · exact P.adj ⟨5, by omega⟩
          · exact h61.symm
          · exact (P.adj ⟨0, by omega⟩).symm
        · -- m=5: w - 5 - 6 - 3 - 4 - 2 - 1 - 0
          refine not_max_of_fin8 hmax vert hvert_inj ![7, 5, 6, 3, 4, 2, 1, 0] (by decide) fun i => ?_
          fin_cases i
          · exact hwm0
          · exact P.adj ⟨5, by omega⟩
          · exact h63.symm
          · exact P.adj ⟨3, by omega⟩
          · exact h24.symm
          · exact (P.adj ⟨1, by omega⟩).symm
          · exact (P.adj ⟨0, by omega⟩).symm
      -- Hence p2 ~ p5 and p4 ~ p1
      have h25 : G.Adj p2 p5 := by
        by_contra hno
        have hle := degree_le_of_neighbor_sub G p2 {p1, p3} fun u hu => by
          rcases hallV u with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hu.symm e1
          · simp
          · exact absurd rfl hu.ne
          · simp
          · exact absurd hu hn24
          · exact absurd hu hno
          · exact absurd hu hn62
          · exact absurd hu.symm hnw2
        have hc : ({p1, p3} : Finset V).card ≤ 2 := Finset.card_le_two
        have : 3 ≤ G.degree p2 := hdegP ⟨2, by omega⟩; omega
      have h41 : G.Adj p4 p1 := by
        by_contra hno
        have hle := degree_le_of_neighbor_sub G p4 {p3, p5} fun u hu => by
          rcases hallV u with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hu.symm e3
          · exact absurd hu hno
          · exact absurd hu.symm hn24
          · simp
          · exact absurd rfl hu.ne
          · simp
          · exact absurd hu hn64
          · exact absurd hu.symm hnw4
        have hc : ({p3, p5} : Finset V).card ≤ 2 := Finset.card_le_two
        have : 3 ≤ G.degree p4 := hdegP ⟨4, by omega⟩; omega
      -- {P.f m0, p0} is a 2-vertex CDS!
      have hcds := ls_ge_of_cds_two G (P.f ⟨m0, by omega⟩) p0 hm0.1.symm fun v => by
        rcases hallV v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr (P.adj ⟨0, by omega⟩)))
        · rcases hm_135 with rfl | rfl | rfl
          · exact Or.inr (Or.inr (Or.inl (P.adj ⟨1, by omega⟩)))
          · exact Or.inr (Or.inr (Or.inl (P.adj ⟨2, by omega⟩).symm))
          · exact Or.inr (Or.inr (Or.inl h25.symm))
        · exact Or.inr (Or.inr (Or.inr e2))
        · rcases hm_135 with rfl | rfl | rfl
          · exact Or.inr (Or.inr (Or.inl h41.symm))
          · exact Or.inr (Or.inr (Or.inl (P.adj ⟨3, by omega⟩)))
          · exact Or.inr (Or.inr (Or.inl (P.adj ⟨4, by omega⟩).symm))
        · exact Or.inr (Or.inr (Or.inr e4))
        · exact Or.inr (Or.inr (Or.inl hm0.2))
        · exact Or.inr (Or.inr (Or.inl hwm0.symm))
      rw [hn] at hcds; norm_num at hcds; exact hcds
    · exfalso; simp [e1, e2, e3, e4] at hA_cnt
    · -- CASE 6: (F,F,T,T) -> A = {0,3,4}, B = {1,2,5}
      exfalso
      have h62 : G.Adj p2 p6 := (by by_contra h; exact e2 ((hpart ⟨2, by omega⟩).mpr h))
      have hn63 : ¬ G.Adj p3 p6 := (hpart ⟨3, by omega⟩).mp e3
      have hn64 : ¬ G.Adj p4 p6 := (hpart ⟨4, by omega⟩).mp e4
      have hm0 := hwm_part m0 hm0_1 hm0_5 hwm0
      have : m0 = 1 ∨ m0 = 2 ∨ m0 = 3 ∨ m0 = 4 ∨ m0 = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · -- m=1: w - 1 - 0 - 4 - 3 - 2 - 6 - 5
        refine not_max_of_fin8 hmax vert hvert_inj ![7, 1, 0, 4, 3, 2, 6, 5] (by decide) fun i => ?_
        fin_cases i
        · exact hwm0
        · exact (P.adj ⟨0, by omega⟩).symm
        · exact e3
        · exact (P.adj ⟨3, by omega⟩).symm
        · exact (P.adj ⟨2, by omega⟩).symm
        · exact h62
        · exact (P.adj ⟨5, by omega⟩).symm
      · exact absurd hm0.1 e1
      · exact absurd hm0.2 hn63
      · exact absurd hm0.2 hn64
      · -- m=5: w - 5 - 6 - 2 - 3 - 4 - 0 - 1
        refine not_max_of_fin8 hmax vert hvert_inj ![7, 5, 6, 2, 3, 4, 0, 1] (by decide) fun i => ?_
        fin_cases i
        · exact hwm0
        · exact P.adj ⟨5, by omega⟩
        · exact h62.symm
        · exact P.adj ⟨2, by omega⟩
        · exact P.adj ⟨3, by omega⟩
        · exact e3.symm
        · exact P.adj ⟨0, by omega⟩
    · exfalso; simp [e1, e2, e3, e4] at hA_cnt
    · exfalso; simp [e1, e2, e3, e4] at hA_cnt
    · exfalso; simp [e1, e2, e3, e4] at hA_cnt

/-- **Unconditional `s = 3, n = 8` dichotomy** (NO `IsOneTough` needed, NO `native_decide`):
every connected 8-vertex graph with at most one vertex of degree `< 3` is either traceable or has
`6 ≤ Ls G`. -/
theorem delZ_s3_n8_or_ls6 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hn : Fintype.card V = 8) : IsTraceable G ∨ (6 : ℝ) ≤ Ls G := by
  haveI : Nonempty V := hConn.nonempty
  obtain ⟨k, P, hmax⟩ := exists_max_pathVec G
  by_cases hfull : k + 1 = Fintype.card V
  · exact Or.inl ⟨P.f 0, P.f (Fin.last k), PathVec.toWalkAux k P.f P.adj,
      P.isHamiltonian_of_card_eq hfull⟩
  · have hkle : k ≤ 6 := by
      have hle := Fintype.card_le_of_injective P.f P.inj
      simp only [Fintype.card_fin] at hle; omega
    obtain ⟨hk2, hsum⟩ := max_path_deg_sum_le G hConn P hmax hfull
    have hne0k : P.f 0 ≠ P.f (Fin.last k) := fun h => by
      have := congrArg Fin.val (P.inj h); simp [Fin.last] at this; omega
    have hk4 : 4 ≤ k := by
      by_cases h0z : P.f 0 = z
      · have := degree_pos_of_connected G hConn (P.f 0)
        have := hrest (P.f (Fin.last k)) (by rw [← h0z]; exact hne0k.symm)
        omega
      · have := hrest (P.f 0) h0z
        have := degree_pos_of_connected G hConn (P.f (Fin.last k))
        omega
    have hk_cases : k = 4 ∨ k = 5 ∨ k = 6 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · exfalso
      have hz_end : P.f 0 = z ∨ P.f (Fin.last 4) = z := by
        by_contra hno; push Not at hno
        have := hrest (P.f 0) hno.1; have := hrest (P.f (Fin.last 4)) hno.2; omega
      rcases hz_end with h0 | h4
      · exact delZ_s3_n8_k4_false G z hrest hn hmax h0
      · exact delZ_s3_n8_k4_false G z hrest hn hmax (by rw [P.reverse_zero]; exact h4)
    · exfalso
      have hz_end : P.f 0 = z ∨ P.f (Fin.last 5) = z := by
        by_contra hno; push Not at hno
        have := hrest (P.f 0) hno.1; have := hrest (P.f (Fin.last 5)) hno.2; omega
      rcases hz_end with h0 | h5
      · exact delZ_s3_n8_k5_false G z hrest hn hmax h0
      · exact delZ_s3_n8_k5_false G z hrest hn hmax (by rw [P.reverse_zero]; exact h5)
    · exact Or.inr (delZ_s3_n8_k6_ls6 G hConn z hrest hn (P := P) hmax)

/-- Immediate `s = 3, n = 8` traceability under `Ls G < 6` (NO `IsOneTough` needed). -/
theorem delZ_s3_n8_traceable_of_ls_lt6 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hn : Fintype.card V = 8) (hLs : Ls G < 6) : IsTraceable G := by
  rcases delZ_s3_n8_or_ls6 G hConn z hrest hn with hT | h6
  · exact hT
  · linarith

/-- Direct WOWII #190 closure for `s = 3, n = 8` (`(Ls G + 1) / 2 ≤ 3`). -/
theorem delZ_s3_n8_conjecture190 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hn : Fintype.card V = 8) (hLs : (Ls G + 1) / 2 ≤ 3) : IsTraceable G :=
  delZ_s3_n8_traceable_of_ls_lt6 G hConn z hrest hn (by linarith)

/-! ## 6. Formal Counterexample to Unconditional `delZ_s3_n8_traceable` (without `Ls G < 6`) -/

private def cexN8Graph : SimpleGraph (Fin 8) where
  Adj u v :=
    (u.1 < 3 ∧ 3 ≤ v.1 ∧ (v.1 < 7 ∨ u.1 = 0)) ∨
    (v.1 < 3 ∧ 3 ≤ u.1 ∧ (u.1 < 7 ∨ v.1 = 0))
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega⟩

private instance : DecidableRel cexN8Graph.Adj := fun u v => by
  unfold cexN8Graph; infer_instance

private lemma bipartite_count_alt :
    ∀ {a b : Fin 8} (p : cexN8Graph.Walk a b),
      (a.1 < 3 → 2 * (p.support.countP (fun v : Fin 8 => decide (v.1 < 3))) = p.length + 1 + (p.length + 1) % 2) ∧
      (¬ a.1 < 3 → 2 * (p.support.countP (fun v : Fin 8 => decide (v.1 < 3))) = p.length + 1 - (p.length + 1) % 2)
  | a, _, .nil => by
    constructor <;> intro ha <;> simp [ha]
  | a, _, .cons hadj rest => by
    have ih := bipartite_count_alt rest
    rcases hadj with ⟨ha, hb, _⟩ | ⟨hb, ha, _⟩
    · constructor
      · intro _
        have hr := ih.2 (by omega)
        simp only [SimpleGraph.Walk.support_cons, List.countP_cons, decide_eq_true ha,
          ↓reduceIte, SimpleGraph.Walk.length_cons]
        omega
      · intro hna; exact absurd ha hna
    · constructor
      · intro ha'; omega
      · intro _
        have hr := ih.1 hb
        simp only [SimpleGraph.Walk.support_cons, List.countP_cons,
          decide_eq_false (show ¬ a.1 < 3 by omega), Bool.false_eq_true, ↓reduceIte,
          SimpleGraph.Walk.length_cons]
        omega

/-- **Formal disproof of unconditional `delZ_s3_n8_traceable`**:
`K_{3,5} - 2e` on `Fin 8` is connected, has `deg(7) = 1`, `∀ v ≠ 7, 3 ≤ deg(v)`,
and is NOT traceable (every Hamiltonian walk in a bipartite graph splits 4+4, impossible for 3+5). -/
theorem delZ_s3_n8_counterexample :
    ∃ (G : SimpleGraph (Fin 8)) (_ : DecidableRel G.Adj) (z : Fin 8),
      G.Connected ∧ G.degree z = 1 ∧ (∀ v : Fin 8, v ≠ z → 3 ≤ G.degree v) ∧
      ¬ IsTraceable G := by
  refine ⟨cexN8Graph, inferInstance, 7, ?_, ?_, ?_, ?_⟩
  · -- Connected: every vertex reaches 0 in ≤ 2 steps
    have hto0 : ∀ v : Fin 8, cexN8Graph.Reachable v 0 := fun v => by
      by_cases hv : v.1 < 3
      · have h1 : cexN8Graph.Adj v 3 := Or.inl ⟨hv, by decide, Or.inl (by decide)⟩
        have h2 : cexN8Graph.Adj 3 0 := Or.inr ⟨by decide, by decide, Or.inl (by decide)⟩
        exact h1.reachable.trans h2.reachable
      · have h1 : cexN8Graph.Adj v 0 := Or.inr ⟨by decide, by omega, Or.inr rfl⟩
        exact h1.reachable
    exact SimpleGraph.Connected.mk fun u v => (hto0 u).trans (hto0 v).symm
  · decide
  · intro v hv; fin_cases v <;> first | exact absurd rfl hv | decide
  · rintro ⟨a, b, p, hp⟩
    have hperm : p.support.Perm (List.finRange 8) := by
      rw [List.perm_iff_count]
      intro v
      rw [hp v, List.count_eq_one_of_mem (List.nodup_finRange 8) (List.mem_finRange v)]
    have hlen : p.support.length = 8 := by rw [hperm.length_eq, List.length_finRange]
    have hplen : p.length = 7 := by have := p.length_support; omega
    have hcount3 : p.support.countP (fun v : Fin 8 => decide (v.1 < 3)) = 3 := by
      rw [hperm.countP_eq]
      decide
    have halt := bipartite_count_alt p
    by_cases ha : a.1 < 3
    · have := halt.1 ha; omega
    · have := halt.2 ha; omega

end WOWII190
