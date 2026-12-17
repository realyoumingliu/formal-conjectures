import WOWII190.R38_S4_KCells38

/-!
# `R38_S4_KCells39.lean` — `n = 13`, `k = 4`: `S4W38K4Count` completed + graph reduction

Session 20 (R38, s4 window, continuation of KCells38).  Contents:

* helpers for the abstract `k = 4` counting gap `S4W38K4Count` (KCells38);
* `s4w38_k4_r3` — the `r = |U| = 3` sub-case;
* `s4w38_k4_r4` — the `r = |U| = 4` sub-case;
* `s4w38_k4_count : S4W38K4Count X` — the full abstract gap;
* `S4W38K4CountM` — the refined (m-term) form actually implied by the graph star inequalities;

No `sorry`, no `native_decide`, no new axiom.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ### 1. Helpers for `S4W38K4Count` -/

section Helpers

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- `|Nt t| + a t = |U|` where `a t = #{u ∈ U : u ∉ Nt t}`. -/
private lemma k4_sk (U : Finset X) (Nt : X → Finset X) (hNt : ∀ t : X, Nt t ⊆ U) (t : X) :
    (Nt t).card + (U.filter (fun u => u ∉ Nt t)).card = U.card := by
  have hfil : U.filter (fun u => u ∉ Nt t) = U \ Nt t := by
    ext x; simp [Finset.mem_sdiff, Finset.mem_filter]
  have hc : (U \ Nt t).card = U.card - (Nt t).card := Finset.card_sdiff_of_subset (hNt t)
  have hle : (Nt t).card ≤ U.card := Finset.card_le_card (hNt t)
  rw [hfil, hc]
  omega

/-- (H1): each `u ∈ U` misses at most one `t ∈ T` (as `|T| = 5`). -/
private lemma k4_a1 (T U : Finset X) (Nt : X → Finset X) (hT : T.card = 5)
    (hH1 : ∀ u ∈ U, 4 ≤ (T.filter (fun t => u ∈ Nt t)).card) :
    ∀ u ∈ U, (T.filter (fun t => u ∉ Nt t)).card ≤ 1 := by
  intro u hu
  have h5 := hH1 u hu
  have hfil : T.filter (fun t => u ∉ Nt t) = T \ T.filter (fun t => u ∈ Nt t) := by
    ext t
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
      exact Finset.mem_sdiff.mpr ⟨h1, fun hc => h2 (Finset.mem_filter.mp hc).2⟩
    · intro h
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp h
      exact Finset.mem_filter.mpr ⟨h1, fun h3 => h2 (Finset.mem_filter.mpr ⟨h1, h3⟩)⟩
  have hc : (T \ T.filter (fun t => u ∈ Nt t)).card
      = T.card - (T.filter (fun t => u ∈ Nt t)).card :=
    Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
  have hle : (T.filter (fun t => u ∈ Nt t)).card ≤ T.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  rw [hfil, hc, hT]
  omega

/-- `Σ_t a t ≤ |U|`. -/
private lemma k4_sum_a (T U : Finset X) (Nt : X → Finset X) (hT : T.card = 5)
    (hH1 : ∀ u ∈ U, 4 ≤ (T.filter (fun t => u ∈ Nt t)).card) :
    (∑ t ∈ T, (U.filter (fun u => u ∉ Nt t)).card) ≤ U.card := by
  have h1 := k4_a1 T U Nt hT hH1
  have hswap : (∑ t ∈ T, (U.filter (fun u => u ∉ Nt t)).card)
      = ∑ u ∈ U, (T.filter (fun t => u ∉ Nt t)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap]
  calc ∑ u ∈ U, (T.filter (fun t => u ∉ Nt t)).card
      ≤ ∑ _u ∈ U, (1 : ℕ) := Finset.sum_le_sum (fun u hu => h1 u hu)
    _ = U.card := by simp

/-- Two distinct `s, s' ∈ T` have disjoint "missed" sets in `U`. -/
private lemma k4_miss_disj (T U : Finset X) (Nt : X → Finset X) (hT : T.card = 5)
    (hH1 : ∀ u ∈ U, 4 ≤ (T.filter (fun t => u ∈ Nt t)).card)
    {s s' : X} (hs : s ∈ T) (hs' : s' ∈ T) (hne : s ≠ s') :
    Disjoint (U.filter (fun u => u ∉ Nt s)) (U.filter (fun u => u ∉ Nt s')) := by
  rw [Finset.disjoint_left]
  intro u hu hu'
  have huU : u ∈ U := (Finset.mem_filter.mp hu).1
  have h1 : u ∉ Nt s := (Finset.mem_filter.mp hu).2
  have h2 : u ∉ Nt s' := (Finset.mem_filter.mp hu').2
  have hsub : ({s, s'} : Finset X) ⊆ T.filter (fun t => u ∉ Nt t) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hs, h1⟩
    · exact Finset.mem_filter.mpr ⟨hs', h2⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_pair hne] at hc
  have := k4_a1 T U Nt hT hH1 u huU
  omega

/-- For distinct `s, s' ∈ T`: `a s + a s' ≤ |U|`. -/
private lemma k4_pair_sum_le (T U : Finset X) (Nt : X → Finset X) (hT : T.card = 5)
    (hH1 : ∀ u ∈ U, 4 ≤ (T.filter (fun t => u ∈ Nt t)).card)
    {s s' : X} (hs : s ∈ T) (hs' : s' ∈ T) (hne : s ≠ s') :
    (U.filter (fun u => u ∉ Nt s)).card + (U.filter (fun u => u ∉ Nt s')).card ≤ U.card := by
  have hd := k4_miss_disj T U Nt hT hH1 hs hs' hne
  rw [← Finset.card_union_of_disjoint hd]
  exact Finset.card_le_card
    (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))

/-- If `{s, s'}` does **not** co-occur in `U`, then `a s + a s' = |U|`. -/
private lemma k4_pair_sum_eq (T U : Finset X) (Nt : X → Finset X) (hT : T.card = 5)
    (hH1 : ∀ u ∈ U, 4 ≤ (T.filter (fun t => u ∈ Nt t)).card)
    {s s' : X} (hs : s ∈ T) (hs' : s' ∈ T) (hne : s ≠ s')
    (hno : ¬ ∃ u ∈ U, u ∈ Nt s ∧ u ∈ Nt s') :
    (U.filter (fun u => u ∉ Nt s)).card + (U.filter (fun u => u ∉ Nt s')).card = U.card := by
  have hd := k4_miss_disj T U Nt hT hH1 hs hs' hne
  rw [← Finset.card_union_of_disjoint hd]
  congr 1
  ext u
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (h | h)
    · exact h.1
    · exact h.1
  · intro hu
    by_cases h1 : u ∈ Nt s
    · by_cases h2 : u ∈ Nt s'
      · exact absurd ⟨u, hu, h1, h2⟩ hno
      · exact Or.inr ⟨hu, h2⟩
    · exact Or.inl ⟨hu, h1⟩

/-- If `{s, s'}` **co-occurs** in `U` then `|Nt s ∪ Nt s'| = |U|`. -/
private lemma k4_union_Nt (T U : Finset X) (Nt : X → Finset X) (hT : T.card = 5)
    (hNt : ∀ t : X, Nt t ⊆ U)
    (hH1 : ∀ u ∈ U, 4 ≤ (T.filter (fun t => u ∈ Nt t)).card)
    {s s' : X} (hs : s ∈ T) (hs' : s' ∈ T) (hne : s ≠ s')
    (hocc : ∃ u ∈ U, u ∈ Nt s ∧ u ∈ Nt s') :
    (Nt s ∪ Nt s').card = U.card := by
  suffices Nt s ∪ Nt s' = U by rw [this]
  apply Finset.Subset.antisymm
  · exact Finset.union_subset (hNt s) (hNt s')
  · intro u hu
    by_contra hc
    rw [Finset.mem_union, not_or] at hc
    have hsub : ({s, s'} : Finset X) ⊆ T.filter (fun t => u ∉ Nt t) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hs, hc.1⟩
      · exact Finset.mem_filter.mpr ⟨hs', hc.2⟩
    have hc2 := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at hc2
    have := k4_a1 T U Nt hT hH1 u hu
    omega

/-- **(H4) consequence**: if `s ∈ S = T.erase z` co-occurs with some `s' ∈ S`, then
`|Bt s| ≤ 5 - |U|`. -/
private lemma k4_beta_le_of_occ (T U : Finset X) (z : X) (Nt Bt : X → Finset X)
    (hT : T.card = 5) (hNt : ∀ t : X, Nt t ⊆ U)
    (hH1 : ∀ u ∈ U, 4 ≤ (T.filter (fun t => u ∈ Nt t)).card)
    (hH4 : ∀ u ∈ U, ∀ s ∈ T, ∀ s' ∈ T, s ≠ z → s' ≠ z → s ≠ s' →
      u ∈ Nt s → u ∈ Nt s' →
      (Nt s ∪ Nt s').card + (Bt s ∪ Bt s').card ≤ 5)
    {s s' : X} (hs : s ∈ T.erase z) (hs' : s' ∈ T.erase z) (hne : s ≠ s')
    (hocc : ∃ u ∈ U, u ∈ Nt s ∧ u ∈ Nt s') :
    (Bt s).card ≤ 5 - U.card := by
  obtain ⟨u, huU, hus, hus'⟩ := hocc
  have h4 := hH4 u huU s (Finset.mem_of_mem_erase hs) s' (Finset.mem_of_mem_erase hs')
    (Finset.ne_of_mem_erase hs) (Finset.ne_of_mem_erase hs') hne hus hus'
  have hcard := k4_union_Nt T U Nt hT hNt hH1 (Finset.mem_of_mem_erase hs)
    (Finset.mem_of_mem_erase hs') hne ⟨u, huU, hus, hus'⟩
  have hle : (Bt s).card ≤ (Bt s ∪ Bt s').card :=
    Finset.card_le_card Finset.subset_union_left
  omega

end Helpers

/-! ### 2. The `r = |U| = 3` sub-case -/

/-- **`S4W38K4Count` in the case `r = |U| = 3`** (fibre pattern `(3,2,1,1,1)`); uses only `(H4)`. -/
theorem s4w38_k4_r3 (X : Type*) [Fintype X] [DecidableEq X]
    (T U B : Finset X) (z : X) (Nt Bt R : X → Finset X)
    (hT : T.card = 5) (hz : z ∈ T)
    (hU : U.card = 3) (hUB : U.card + B.card = 8)
    (hNt : ∀ t : X, Nt t ⊆ U) (hBt : ∀ t : X, Bt t ⊆ B)
    (hH1 : ∀ u ∈ U, 4 ≤ (T.filter (fun t => u ∈ Nt t)).card)
    (h3 : (Nt z).card + (Bt z).card ≤ 3)
    (hHS : (∑ t ∈ T, (Bt t).card) + (∑ b ∈ B, (R b).card) + 5 * U.card
      ≥ 32 + (∑ t ∈ T, (U.filter (fun u => u ∉ Nt t)).card))
    (hRt : (∑ b ∈ B, (R b).card) ≤ 8)
    (hH4 : ∀ u ∈ U, ∀ s ∈ T, ∀ s' ∈ T, s ≠ z → s' ≠ z → s ≠ s' →
      u ∈ Nt s → u ∈ Nt s' →
      (Nt s ∪ Nt s').card + (Bt s ∪ Bt s').card ≤ 5) : False := by
  classical
  obtain ⟨a, ha⟩ : ∃ a : X → ℕ, ∀ t, a t = (U.filter (fun u => u ∉ Nt t)).card :=
    ⟨_, fun t => rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : X → ℕ, ∀ t, β t = (Bt t).card := ⟨_, fun t => rfl⟩
  have hsk : ∀ t, (Nt t).card + a t = U.card := by
    intro t; rw [ha]; exact k4_sk U Nt hNt t
  have hTz : (T.erase z).card = 4 := by rw [Finset.card_erase_of_mem hz, hT]
  have hbz : β z ≤ a z := by
    have h1 := hsk z
    have h2 : (Nt z).card + β z ≤ 3 := by rw [hβ]; exact h3
    omega
  have hsuma : ∑ t ∈ T, a t ≤ U.card := by
    have h := k4_sum_a T U Nt hT hH1
    simpa [ha] using h
  have hsumβ : β z + ∑ s ∈ T.erase z, β s = ∑ t ∈ T, β t :=
    Finset.add_sum_erase T β hz
  have hsuma2 : a z + ∑ s ∈ T.erase z, a s = ∑ t ∈ T, a t :=
    Finset.add_sum_erase T a hz
  have hHS' : 9 + ∑ t ∈ T, a t ≤ ∑ t ∈ T, β t := by
    have h1 : (∑ t ∈ T, (Bt t).card) = ∑ t ∈ T, β t := by simp [hβ]
    have h2 : (∑ t ∈ T, (U.filter (fun u => u ∉ Nt t)).card) = ∑ t ∈ T, a t := by simp [ha]
    rw [h1, h2] at hHS
    omega
  have hSβ : 9 + ∑ s ∈ T.erase z, a s ≤ ∑ s ∈ T.erase z, β s := by omega
  have hSa : ∑ s ∈ T.erase z, a s ≤ 3 := by omega
  have hBcard : B.card = 5 := by omega
  have hbβ : ∀ s, β s ≤ 5 := by
    intro s
    rw [hβ, ← hBcard]
    exact Finset.card_le_card (hBt s)
  have hco : ∀ s ∈ T.erase z, ∀ s' ∈ T.erase z, s ≠ s' →
      (∃ u ∈ U, u ∈ Nt s ∧ u ∈ Nt s') → β s ≤ 2 := by
    intro s hs s' hs' hne hocc
    have h := k4_beta_le_of_occ T U z Nt Bt hT hNt hH1 hH4 hs hs' hne hocc
    rw [hU] at h
    rw [hβ]
    omega
  have hnn : ∀ s ∈ T.erase z, ∀ s' ∈ T.erase z, s ≠ s' →
      ¬ (∃ u ∈ U, u ∈ Nt s ∧ u ∈ Nt s') → a s + a s' = 3 := by
    intro s hs s' hs' hne hno
    rw [ha, ha]
    have h := k4_pair_sum_eq T U Nt hT hH1 (Finset.mem_of_mem_erase hs)
      (Finset.mem_of_mem_erase hs') hne hno
    omega
  by_cases hB : ∃ s ∈ T.erase z, ∃ s' ∈ T.erase z, s ≠ s' ∧
      ¬ ∃ u ∈ U, u ∈ Nt s ∧ u ∈ Nt s'
  · -- **Case B**: some pair does not co-occur
    obtain ⟨s1, hs1, s2, hs2, hne12, hno12⟩ := hB
    have hsum12 : a s1 + a s2 = 3 := hnn s1 hs1 s2 hs2 hne12 hno12
    have hsubP : ({s1, s2} : Finset X) ⊆ T.erase z := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    set O : Finset X := (T.erase z) \ {s1, s2} with hOdef
    have hOcard : O.card = 2 := by
      rw [hOdef, Finset.card_sdiff_of_subset hsubP, hTz, Finset.card_pair hne12]
    have hsplitA : (∑ s ∈ O, a s) + (a s1 + a s2) = ∑ s ∈ T.erase z, a s := by
      have h := Finset.sum_sdiff hsubP (f := a)
      rw [Finset.sum_pair hne12] at h
      simpa [hOdef] using h
    have hsplitB : (∑ s ∈ O, β s) + (β s1 + β s2) = ∑ s ∈ T.erase z, β s := by
      have h := Finset.sum_sdiff hsubP (f := β)
      rw [Finset.sum_pair hne12] at h
      simpa [hOdef] using h
    have hOa_sum : ∑ s ∈ O, a s = 0 := by omega
    have hOa : ∀ s ∈ O, a s = 0 := by
      intro s hs
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => Nat.zero_le (a x))).mp hOa_sum s hs
    have hOocc : ∀ s ∈ O, ∀ s' ∈ O, s ≠ s' → ∃ u ∈ U, u ∈ Nt s ∧ u ∈ Nt s' := by
      intro s hs s' hs' hne
      by_contra hno
      have h1 := hnn s (Finset.mem_sdiff.mp hs).1 s' (Finset.mem_sdiff.mp hs').1 hne hno
      have h2 := hOa s hs
      have h3 := hOa s' hs'
      omega
    have hOβ : ∀ s ∈ O, β s ≤ 2 := by
      intro s hs
      have hpos : 0 < (O.erase s).card := by
        rw [Finset.card_erase_of_mem hs, hOcard]; norm_num
      obtain ⟨s', hs'⟩ := Finset.card_pos.mp hpos
      have hne : s ≠ s' := (Finset.ne_of_mem_erase hs').symm
      exact hco s (Finset.mem_sdiff.mp hs).1 s' (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hs')).1
        hne (hOocc s hs s' (Finset.mem_of_mem_erase hs') hne)
    have hOβsum : ∑ s ∈ O, β s ≤ 4 := by
      calc ∑ s ∈ O, β s ≤ ∑ _s ∈ O, (2 : ℕ) := Finset.sum_le_sum hOβ
        _ = 4 := by rw [Finset.sum_const, hOcard]; norm_num
    have hβ12 : 8 ≤ β s1 + β s2 := by omega
    have hone : a s1 ≤ 1 ∨ a s2 ≤ 1 := by omega
    obtain ⟨s3, hs3⟩ := Finset.card_pos.mp (by omega : 0 < O.card)
    have hs3S : s3 ∈ T.erase z := (Finset.mem_sdiff.mp hs3).1
    have hOall : ∀ s ∈ O, ∀ u ∈ U, u ∈ Nt s := by
      intro s hs u huU
      by_contra hcon
      have hmem : u ∈ U.filter (fun u => u ∉ Nt s) := Finset.mem_filter.mpr ⟨huU, hcon⟩
      have hpos : 0 < a s := by
        rw [ha]; exact Finset.card_pos.mpr ⟨u, hmem⟩
      have h0 := hOa s hs
      omega
    have hex_u : ∀ t : X, a t ≤ 1 → ∃ u ∈ U, u ∈ Nt t := by
      intro t ht
      by_contra hc
      push_neg at hc
      have hfil : U.filter (fun u => u ∉ Nt t) = U := by
        ext u
        simp only [Finset.mem_filter]
        constructor
        · intro h; exact h.1
        · intro hu; exact ⟨hu, hc u hu⟩
      have h1 : a t = 3 := by rw [ha, hfil]; exact hU
      omega
    rcases hone with h1 | h2
    · obtain ⟨u, huU, hus⟩ := hex_u s1 h1
      have hne13 : s1 ≠ s3 := by
        intro h
        exact (Finset.mem_sdiff.mp hs3).2 (by simp [h])
      have hocc13 : ∃ u ∈ U, u ∈ Nt s1 ∧ u ∈ Nt s3 := ⟨u, huU, hus, hOall s3 hs3 u huU⟩
      have hb1 : β s1 ≤ 2 := hco s1 hs1 s3 hs3S hne13 hocc13
      have hb2 := hbβ s2
      omega
    · obtain ⟨u, huU, hus⟩ := hex_u s2 h2
      have hne23 : s2 ≠ s3 := by
        intro h
        exact (Finset.mem_sdiff.mp hs3).2 (by simp [h])
      have hocc23 : ∃ u ∈ U, u ∈ Nt s2 ∧ u ∈ Nt s3 := ⟨u, huU, hus, hOall s3 hs3 u huU⟩
      have hb2 : β s2 ≤ 2 := hco s2 hs2 s3 hs3S hne23 hocc23
      have hb1 := hbβ s1
      omega
  · -- **Case A**: every distinct pair in `S` co-occurs
    have hA : ∀ s ∈ T.erase z, ∀ s' ∈ T.erase z, s ≠ s' → ∃ u ∈ U, u ∈ Nt s ∧ u ∈ Nt s' := by
      intro s hs s' hs' hne
      by_contra hno
      exact hB ⟨s, hs, s', hs', hne, hno⟩
    have hb2 : ∀ s ∈ T.erase z, β s ≤ 2 := by
      intro s hs
      have hpos : 0 < ((T.erase z).erase s).card := by
        rw [Finset.card_erase_of_mem hs, hTz]; norm_num
      obtain ⟨s', hs'⟩ := Finset.card_pos.mp hpos
      have hne : s ≠ s' := (Finset.ne_of_mem_erase hs').symm
      exact hco s hs s' (Finset.mem_of_mem_erase hs') hne
        (hA s hs s' (Finset.mem_of_mem_erase hs') hne)
    have hle : ∑ s ∈ T.erase z, β s ≤ 8 := by
      calc ∑ s ∈ T.erase z, β s ≤ ∑ _s ∈ T.erase z, (2 : ℕ) := Finset.sum_le_sum hb2
        _ = 8 := by rw [Finset.sum_const, hTz]; norm_num
    omega

/-! ### 3. A symmetry/degree lemma for `R` on a 4-set -/

/-- If `R` is a symmetric, irreflexive relation on a `4`-set `B` (with `R b ⊆ B`) and some
`R b0` has `≤ 1` elements, then `Σ_{b ∈ B} |R b| ≤ 8`. -/
private lemma k4_R_deg (X : Type*) [Fintype X] [DecidableEq X]
    (B : Finset X) (R : X → Finset X)
    (hB : B.card = 4) (hRB : ∀ b : X, R b ⊆ B)
    (hsym : ∀ a b : X, b ∈ R a → a ∈ R b) (hirr : ∀ b : X, b ∉ R b)
    {b0 : X} (hb0 : b0 ∈ B) (hle1 : (R b0).card ≤ 1) :
    (∑ b ∈ B, (R b).card) ≤ 8 := by
  classical
  have h3 : ∀ b ∈ B, (R b).card ≤ 3 := by
    intro b hb
    have hsub : R b ⊆ B.erase b := by
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun h => hirr b (h ▸ hx), hRB b hx⟩
    calc (R b).card ≤ (B.erase b).card := Finset.card_le_card hsub
      _ = B.card - 1 := Finset.card_erase_of_mem hb
      _ = 3 := by rw [hB]
  have h2 : ∀ b ∈ B.erase b0, (R b).card ≤ 2 + (if b0 ∈ R b then 1 else 0) := by
    intro b hb
    have hbB : b ∈ B := Finset.mem_of_mem_erase hb
    have hne : b ≠ b0 := Finset.ne_of_mem_erase hb
    by_cases h : b0 ∈ R b
    · rw [if_pos h]
      have := h3 b hbB
      omega
    · rw [if_neg h]
      have hsub : R b ⊆ (B.erase b).erase b0 := by
        intro x hx
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hRB b hx⟩⟩
        · intro hxb
          exact h (hxb ▸ hx)
        · intro hxb
          exact hirr b (hxb ▸ hx)
      have hb0mem : b0 ∈ B.erase b :=
        Finset.mem_erase.mpr ⟨fun h' => hne h'.symm, hb0⟩
      calc (R b).card ≤ ((B.erase b).erase b0).card := Finset.card_le_card hsub
        _ = (B.erase b).card - 1 := Finset.card_erase_of_mem hb0mem
        _ = 2 := by rw [Finset.card_erase_of_mem hbB, hB]
  have hfilt : ((B.erase b0).filter (fun b => b0 ∈ R b)).card ≤ (R b0).card := by
    refine Finset.card_le_card ?_
    intro x hx
    exact hsym x b0 (Finset.mem_filter.mp hx).2
  have hstep : ∑ b ∈ B.erase b0, (R b).card
      ≤ ∑ b ∈ B.erase b0, (2 + (if b0 ∈ R b then 1 else 0)) := Finset.sum_le_sum h2
  have hsplit : ∑ b ∈ B.erase b0, (2 + (if b0 ∈ R b then 1 else 0))
      = 2 * (B.erase b0).card + ((B.erase b0).filter (fun b => b0 ∈ R b)).card := by
    rw [Finset.sum_add_distrib, ← Finset.card_filter (fun b => b0 ∈ R b) (B.erase b0),
      Finset.sum_const, smul_eq_mul]
    ring
  have hcard3 : (B.erase b0).card = 3 := by rw [Finset.card_erase_of_mem hb0, hB]
  have hsum : ∑ b ∈ B.erase b0, (R b).card ≤ 7 := by omega
  have htot := Finset.add_sum_erase B (fun b => (R b).card) hb0
  omega

/-! ### 4. The `r = |U| = 4` sub-case (`s4w38_k4_r4`) -/

/-- **`S4W38K4Count` in the case `r = |U| = 4`** (fibre pattern `(4,1,1,1,1)`); uses `(H4)` and
`(H5a)` and the symmetry of `R`. -/
theorem s4w38_k4_r4 (X : Type*) [Fintype X] [DecidableEq X]
    (T U B : Finset X) (z : X) (Nt Bt R : X → Finset X)
    (hT : T.card = 5) (hz : z ∈ T)
    (hU : U.card = 4) (hUB : U.card + B.card = 8)
    (hNt : ∀ t : X, Nt t ⊆ U) (hBt : ∀ t : X, Bt t ⊆ B)
    (hRB : ∀ b : X, R b ⊆ B)
    (hsym : ∀ a b : X, b ∈ R a → a ∈ R b) (hirr : ∀ b : X, b ∉ R b)
    (hH1 : ∀ u ∈ U, 4 ≤ (T.filter (fun t => u ∈ Nt t)).card)
    (h3 : (Nt z).card + (Bt z).card ≤ 3)
    (hHS : (∑ t ∈ T, (Bt t).card) + (∑ b ∈ B, (R b).card) + 5 * U.card
      ≥ 32 + (∑ t ∈ T, (U.filter (fun u => u ∉ Nt t)).card))
    (hRt : (∑ b ∈ B, (R b).card) ≤ 12)
    (hH4 : ∀ u ∈ U, ∀ s ∈ T, ∀ s' ∈ T, s ≠ z → s' ≠ z → s ≠ s' →
      u ∈ Nt s → u ∈ Nt s' →
      (Nt s ∪ Nt s').card + (Bt s ∪ Bt s').card ≤ 5)
    (hH5a : ∀ s ∈ T, s ≠ z → ∀ u ∈ U, ∀ b ∈ B, u ∈ Nt s → b ∈ Bt s →
      (U.filter (fun u => u ∉ Nt s)).card = 0 →
      (Nt s).card + (Bt s ∪ R b).card ≤ 5) : False := by
  classical
  obtain ⟨a, ha⟩ : ∃ a : X → ℕ, ∀ t, a t = (U.filter (fun u => u ∉ Nt t)).card :=
    ⟨_, fun t => rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : X → ℕ, ∀ t, β t = (Bt t).card := ⟨_, fun t => rfl⟩
  have hsk : ∀ t, (Nt t).card + a t = U.card := by
    intro t; rw [ha]; exact k4_sk U Nt hNt t
  have hTz : (T.erase z).card = 4 := by rw [Finset.card_erase_of_mem hz, hT]
  have hBcard : B.card = 4 := by omega
  -- `β z + 1 ≤ a z`, hence `a z ≥ 1`
  have hbz : β z + 1 ≤ a z := by
    have h1 := hsk z
    have h2 : (Nt z).card + β z ≤ 3 := by rw [hβ]; exact h3
    omega
  have hsuma : ∑ t ∈ T, a t ≤ U.card := by
    have h := k4_sum_a T U Nt hT hH1
    simpa [ha] using h
  have hsumβ : β z + ∑ s ∈ T.erase z, β s = ∑ t ∈ T, β t :=
    Finset.add_sum_erase T β hz
  have hsuma2 : a z + ∑ s ∈ T.erase z, a s = ∑ t ∈ T, a t :=
    Finset.add_sum_erase T a hz
  have hHS' : 12 + ∑ t ∈ T, a t ≤ ∑ t ∈ T, β t + ∑ b ∈ B, (R b).card := by
    have h1 : (∑ t ∈ T, (Bt t).card) = ∑ t ∈ T, β t := by simp [hβ]
    have h2 : (∑ t ∈ T, (U.filter (fun u => u ∉ Nt t)).card) = ∑ t ∈ T, a t := by simp [ha]
    rw [h1, h2, hU] at hHS
    omega
  -- `1 + Σ_S a ≤ Σ_S β`
  have hSβ : 1 + ∑ s ∈ T.erase z, a s ≤ ∑ s ∈ T.erase z, β s := by omega
  have hSa : ∑ s ∈ T.erase z, a s ≤ 3 := by omega
  have hbβ : ∀ s, β s ≤ 4 := by
    intro s
    rw [hβ, ← hBcard]
    exact Finset.card_le_card (hBt s)
  have hco : ∀ s ∈ T.erase z, ∀ s' ∈ T.erase z, s ≠ s' →
      (∃ u ∈ U, u ∈ Nt s ∧ u ∈ Nt s') → β s ≤ 1 := by
    intro s hs s' hs' hne hocc
    have h := k4_beta_le_of_occ T U z Nt Bt hT hNt hH1 hH4 hs hs' hne hocc
    rw [hU] at h
    rw [hβ]
    omega
  have hnn : ∀ s ∈ T.erase z, ∀ s' ∈ T.erase z, s ≠ s' →
      ¬ (∃ u ∈ U, u ∈ Nt s ∧ u ∈ Nt s') → a s + a s' = 4 := by
    intro s hs s' hs' hne hno
    rw [ha, ha]
    have h := k4_pair_sum_eq T U Nt hT hH1 (Finset.mem_of_mem_erase hs)
      (Finset.mem_of_mem_erase hs') hne hno
    omega
  -- no non-co-occurring pair (else `Σ_S a ≥ 4 > 3`)
  have hall : ∀ s ∈ T.erase z, ∀ s' ∈ T.erase z, s ≠ s' →
      ∃ u ∈ U, u ∈ Nt s ∧ u ∈ Nt s' := by
    intro s hs s' hs' hne
    by_contra hno
    have h1 := hnn s hs s' hs' hne hno
    have hsubP : ({s, s'} : Finset X) ⊆ T.erase z := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsplitA : (∑ x ∈ (T.erase z) \ {s, s'}, a x) + (a s + a s') = ∑ x ∈ T.erase z, a x := by
      have h := Finset.sum_sdiff hsubP (f := a)
      rw [Finset.sum_pair hne] at h
      exact h
    have := Nat.zero_le (∑ x ∈ (T.erase z) \ {s, s'}, a x)
    omega
  -- hence `β s ≤ 1` for all `s ∈ S`
  have hb1 : ∀ s ∈ T.erase z, β s ≤ 1 := by
    intro s hs
    have hpos : 0 < ((T.erase z).erase s).card := by
      rw [Finset.card_erase_of_mem hs, hTz]; norm_num
    obtain ⟨s', hs'⟩ := Finset.card_pos.mp hpos
    have hne : s ≠ s' := (Finset.ne_of_mem_erase hs').symm
    exact hco s hs s' (Finset.mem_of_mem_erase hs') hne
      (hall s hs s' (Finset.mem_of_mem_erase hs') hne)
  -- `Σ_S β ≤ 4`, hence `Σ_b |R b| ≥ 9 + Σ_S a ≥ 9`
  have hSβle : ∑ s ∈ T.erase z, β s ≤ 4 := by
    calc ∑ s ∈ T.erase z, β s ≤ ∑ _s ∈ T.erase z, (1 : ℕ) := Finset.sum_le_sum hb1
      _ = 4 := by rw [Finset.sum_const, hTz]; norm_num
  have hRge : 9 + ∑ s ∈ T.erase z, a s ≤ ∑ b ∈ B, (R b).card := by omega
  have hR9 : 9 ≤ ∑ b ∈ B, (R b).card := by omega
  -- symmetry forces `|R b| ≥ 2` for all `b ∈ B`
  have hR2 : ∀ b ∈ B, 2 ≤ (R b).card := by
    intro b hb
    by_contra hlt
    have hle1 : (R b).card ≤ 1 := by omega
    have := k4_R_deg X B R hBcard hRB hsym hirr hb hle1
    omega
  -- claim: `β s ≥ 1 → a s ≥ 1` (from `(H5a)`)
  have hclaim : ∀ s ∈ T.erase z, β s = 0 ∨ 1 ≤ a s := by
    intro s hs
    by_cases haz : a s = 0
    · left
      by_contra hne0
      have hβpos : 1 ≤ β s := by omega
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < (Bt s).card by rw [← hβ s]; omega)
      have hbB : b ∈ B := hBt s hb
      -- some `u ∈ U` with `u ∈ Nt s`
      have hUpos : 0 < U.card := by rw [hU]; norm_num
      obtain ⟨u, huU⟩ := Finset.card_pos.mp hUpos
      have hus : u ∈ Nt s := by
        by_contra hcon
        have hmem : u ∈ U.filter (fun u => u ∉ Nt s) := Finset.mem_filter.mpr ⟨huU, hcon⟩
        have hpos : 0 < a s := by
          rw [ha]; exact Finset.card_pos.mpr ⟨u, hmem⟩
        omega
      have h5 := hH5a s (Finset.mem_of_mem_erase hs) (Finset.ne_of_mem_erase hs) u huU b hbB
        hus hb (by rw [← ha]; exact haz)
      have hnt : (Nt s).card = 4 := by have := hsk s; omega
      have hle : (R b).card ≤ (Bt s ∪ R b).card :=
        Finset.card_le_card Finset.subset_union_right
      have hR := hR2 b hbB
      omega
    · right
      omega
  -- hence `β s ≤ a s` for `s ∈ S`, so `Σ_S β ≤ Σ_S a`, contradiction
  have hpoint : ∀ s ∈ T.erase z, β s ≤ a s := by
    intro s hs
    rcases hclaim s hs with h0 | h1
    · omega
    · have := hb1 s hs; omega
  have hsumle : ∑ s ∈ T.erase z, β s ≤ ∑ s ∈ T.erase z, a s :=
    Finset.sum_le_sum hpoint
  omega

/-! ### 5. The full abstract counting gap `s4w38_k4_count` -/

/-- **`S4W38K4Count X` — the `n = 13, |S| = 4` (`k = 4`) abstract counting gap is PROVED**,
by splitting on `r = |U| ∈ {2, 3, 4}`. -/
theorem s4w38_k4_count (X : Type*) [Fintype X] [DecidableEq X] : S4W38K4Count X := by
  classical
  intro T U B z Nt Bt R hT hz hdisj hU2 hU4 hUB hNt hBt hRB hsym hirr
    hH1 h3 hHS hR2 hR3 hR4 hH4 hH5a hH5b
  rcases (by omega : U.card = 2 ∨ U.card = 3 ∨ U.card = 4) with hU | hU | hU
  · -- `r = 2`
    exact s4w38_k4_r2 X T U B z Nt Bt R hT hz hU hUB hNt hBt hH1 h3 hHS
      (hR2 hU) hH5a hH5b
  · -- `r = 3`
    exact s4w38_k4_r3 X T U B z Nt Bt R hT hz hU hUB hNt hBt hH1 h3 hHS
      (hR3 hU) hH4
  · -- `r = 4`
    exact s4w38_k4_r4 X T U B z Nt Bt R hT hz hU hUB hNt hBt hRB hsym hirr hH1 h3 hHS
      (hR4 hU) hH4 hH5a

-- audits
#print axioms WOWII190.s4w38_k4_r3
#print axioms WOWII190.s4w38_k4_r4
#print axioms WOWII190.s4w38_k4_count

end WOWII190
