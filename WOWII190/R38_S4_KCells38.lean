import WOWII190.R38_S4_KCells37

/-!
# `R38_S4_KCells38.lean` — `n = 13`, `k = 4`: the abstract counting gap `S4W38K4Count`

Session 19 (R38, s4 window).  `S4W36Gap V 4` (the remaining `k = 4` cell of the `n = 13`
`hstar3` reduction, `R38_S4_KCells36`) is reduced to the finite statement `S4W38K4Count` below.

## The cell data (`n = 13`, `|S| = 4`)

`T = S ∪ {z}` (`|T| = 5`), `W = univ \ T` (`|W| = 8`), 5 nonempty fibres on `W`
(`f : W → Fin 5` surjective).  `U` = the vertices of singleton fibres, `B = W \ U`; then
`r := |U| ∈ {2,3,4}` (pigeonhole: `8 < 5·2`) and `|B| = 8 − r` — the three fibre patterns
`(4,1,1,1,1)`, `(3,2,1,1,1)`, `(2,2,2,1,1)`.

With `Q x = N(x) ∩ T`, `A t = N(t) ∩ W`, put `Nt t := {u ∈ U : t ∈ Q u}`,
`Bt t := {b ∈ B : t ∈ Q b}`, `R b := N(b) ∩ B` (`⊆ B \ {b}`, symmetric),
`a t := #{u ∈ U : t ∉ Q u}`.  Then

* `(H1) ∀ u ∈ U, |Q u| ≥ 4` (singleton fibre ⇒ `N(u) ⊆ T`), so `|M u| ≤ 1` where `M x = T \ Q x`;
* `(HS)` double counting (`deg v ≥ 4` on `W`), `Σ_t |Bt t| + Σ_b |R b| + 5r ≥ 32 + Σ_t a_t`;
* `(H3) |A z| ≤ 3` (from `deg z ≤ 3`), i.e. `|Nt z| + |Bt z| ≤ 3`;
* `(H4)` U-centred star (`u ∈ U`, `s ≠ s' ∈ Q u ∩ S`): `|Nt s ∪ Nt s'| + |Bt s ∪ Bt s'| ≤ 5`;
* `(H5)` S-centred star (`s ∈ S`, `u ∈ U`, `b ∈ B`, `s ∈ Q u ∩ Q b`):
  `|Nt s| + |Bt s ∪ R b| ≤ 6`, and `≤ 5` when `a s = 0`;
* `(R)` the fibre-size bounds `Σ_b |R b| ≤ 6 / 8 / 12` for `r = 2 / 3 / 4`.

`S4W38K4Count` is **CP-SAT-verified INFEASIBLE** for `r = 2, 3, 4` (`s4/_k4final.py`;
dropping any hypothesis makes it OPTIMAL where the proof needs it: `r = 3` needs only `(H4)`,
`r = 2` only `(H5)`, `r = 4` both).

**Status**: the complete paper proof is in `s4/_notes38_n13.md`; in Lean, the `r = 2` case is
proved here (`s4w38_k4_r2`), the `r = 3, 4` cases and the graph → abstract reduction
(`S4W38K4Count V → S4W36Gap V 4`) remain.  No `sorry`, no `native_decide`, no new axiom.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- **The `n = 13, |S| = 4` (`k = 4`) abstract counting gap.** -/
def S4W38K4Count (X : Type*) [Fintype X] [DecidableEq X] : Prop :=
  ∀ (T U B : Finset X) (z : X) (Nt Bt R : X → Finset X),
    T.card = 5 → z ∈ T →
    Disjoint U B → 2 ≤ U.card → U.card ≤ 4 → U.card + B.card = 8 →
    (∀ t : X, Nt t ⊆ U) → (∀ t : X, Bt t ⊆ B) →
    (∀ b : X, R b ⊆ B) →
    (∀ a b : X, b ∈ R a → a ∈ R b) → (∀ b : X, b ∉ R b) →
    -- (H1) every singleton-fibre vertex has `≥ 4` `T`-neighbours
    (∀ u ∈ U, 4 ≤ (T.filter (fun t => u ∈ Nt t)).card) →
    -- (H3) `|A z| ≤ 3`
    (Nt z).card + (Bt z).card ≤ 3 →
    -- (HS) double counting
    (∑ t ∈ T, (Bt t).card) + (∑ b ∈ B, (R b).card) + 5 * U.card
      ≥ 32 + (∑ t ∈ T, (U.filter (fun u => u ∉ Nt t)).card) →
    -- fibre-size bounds on `R`
    (U.card = 2 → (∑ b ∈ B, (R b).card) ≤ 6) →
    (U.card = 3 → (∑ b ∈ B, (R b).card) ≤ 8) →
    (U.card = 4 → (∑ b ∈ B, (R b).card) ≤ 12) →
    -- (H4) U-centred star, leaves in `S = T.erase z`
    (∀ u ∈ U, ∀ s ∈ T, ∀ s' ∈ T, s ≠ z → s' ≠ z → s ≠ s' →
      u ∈ Nt s → u ∈ Nt s' →
      (Nt s ∪ Nt s').card + (Bt s ∪ Bt s').card ≤ 5) →
    -- (H5) S-centred star, leaves `u ∈ U`, `b ∈ B`
    (∀ s ∈ T, s ≠ z → ∀ u ∈ U, ∀ b ∈ B, u ∈ Nt s → b ∈ Bt s →
      (U.filter (fun u => u ∉ Nt s)).card = 0 →
      (Nt s).card + (Bt s ∪ R b).card ≤ 5) →
    (∀ s ∈ T, s ≠ z → ∀ u ∈ U, ∀ b ∈ B, u ∈ Nt s → b ∈ Bt s →
      (Nt s).card + (Bt s ∪ R b).card ≤ 6) →
    False

/-- **`S4W38K4Count` in the case `r = |U| = 2`** (fibre pattern `(2,2,2,1,1)`). -/
theorem s4w38_k4_r2 (X : Type*) [Fintype X] [DecidableEq X]
    (T U B : Finset X) (z : X) (Nt Bt R : X → Finset X)
    (hT : T.card = 5) (hz : z ∈ T)
    (hr : U.card = 2) (hUB : U.card + B.card = 8)
    (hNt : ∀ t : X, Nt t ⊆ U) (hBt : ∀ t : X, Bt t ⊆ B)
    (hH1 : ∀ u ∈ U, 4 ≤ (T.filter (fun t => u ∈ Nt t)).card)
    (h3 : (Nt z).card + (Bt z).card ≤ 3)
    (hHS : (∑ t ∈ T, (Bt t).card) + (∑ b ∈ B, (R b).card) + 5 * U.card
      ≥ 32 + (∑ t ∈ T, (U.filter (fun u => u ∉ Nt t)).card))
    (hRt : (∑ b ∈ B, (R b).card) ≤ 6)
    (hH5a : ∀ s ∈ T, s ≠ z → ∀ u ∈ U, ∀ b ∈ B, u ∈ Nt s → b ∈ Bt s →
      (U.filter (fun u => u ∉ Nt s)).card = 0 →
      (Nt s).card + (Bt s ∪ R b).card ≤ 5)
    (hH5b : ∀ s ∈ T, s ≠ z → ∀ u ∈ U, ∀ b ∈ B, u ∈ Nt s → b ∈ Bt s →
      (Nt s).card + (Bt s ∪ R b).card ≤ 6) : False := by
  classical
  -- (0) `|Nt t| + a t = |U|`
  have hsk : ∀ t : X, (Nt t).card + (U.filter (fun u => u ∉ Nt t)).card = U.card := by
    intro t
    have hfil : U.filter (fun u => u ∉ Nt t) = U \ Nt t := by
      ext x; simp [Finset.mem_sdiff, Finset.mem_filter]
    have hc : (U \ Nt t).card = U.card - (Nt t).card := Finset.card_sdiff_of_subset (hNt t)
    have hle : (Nt t).card ≤ U.card := Finset.card_le_card (hNt t)
    rw [hfil]
    omega
  -- (1) each `u ∈ U` misses at most one `t ∈ T`
  have ha1 : ∀ u ∈ U, (T.filter (fun t => u ∉ Nt t)).card ≤ 1 := by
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
  -- (2) `Σ_t a t ≤ |U| = 2`
  have hsum_a : (∑ t ∈ T, (U.filter (fun u => u ∉ Nt t)).card) ≤ U.card := by
    have hswap : (∑ t ∈ T, (U.filter (fun u => u ∉ Nt t)).card)
        = ∑ u ∈ U, (T.filter (fun t => u ∉ Nt t)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    calc ∑ u ∈ U, (T.filter (fun t => u ∉ Nt t)).card
        ≤ ∑ _u ∈ U, (1 : ℕ) := Finset.sum_le_sum (fun u hu => ha1 u hu)
      _ = U.card := by simp
  -- (3) `(H5)` consequences
  have h5a' : ∀ s : X, s ∈ T → s ≠ z → (U.filter (fun u => u ∉ Nt s)).card = 0 →
      (Bt s).card ≤ 5 - U.card := by
    intro s hs hsz haz
    have hnt : (Nt s).card = U.card := by have := hsk s; omega
    by_cases hbe : (Bt s).card = 0
    · omega
    · obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < (Bt s).card by omega)
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < (Nt s).card by omega)
      have h := hH5a s hs hsz u (hNt s hu) b (hBt s hb) hu hb haz
      rw [hnt] at h
      have hle : (Bt s).card ≤ (Bt s ∪ R b).card :=
        Finset.card_le_card Finset.subset_union_left
      omega
  have h5b' : ∀ s : X, s ∈ T → s ≠ z →
      (U.filter (fun u => u ∉ Nt s)).card < U.card →
      (Bt s).card ≤ 6 - U.card + (U.filter (fun u => u ∉ Nt s)).card := by
    intro s hs hsz hlt
    have hnt : (Nt s).card = U.card - (U.filter (fun u => u ∉ Nt s)).card := by
      have := hsk s; omega
    by_cases hbe : (Bt s).card = 0
    · omega
    · obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < (Bt s).card by omega)
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < (Nt s).card by omega)
      have h := hH5b s hs hsz u (hNt s hu) b (hBt s hb) hu hb
      rw [hnt] at h
      have hle : (Bt s).card ≤ (Bt s ∪ R b).card :=
        Finset.card_le_card Finset.subset_union_left
      omega
  -- (4) `z`-bound and `|Bt s| ≤ |B|`
  have hzb : (Bt z).card ≤ 1 + (U.filter (fun u => u ∉ Nt z)).card := by
    have := hsk z; have := h3; omega
  have hBc : B.card = 8 - U.card := by omega
  have hbele : ∀ s : X, (Bt s).card ≤ 8 - U.card := by
    intro s; rw [← hBc]; exact Finset.card_le_card (hBt s)
  -- (5) `Σ_T` splits at `z`
  have hzb1 : (∑ t ∈ T, (Bt t).card) = (Bt z).card + ∑ s ∈ T.erase z, (Bt s).card :=
    (Finset.add_sum_erase T (fun t => (Bt t).card) hz).symm
  have haz1 : (∑ t ∈ T, (U.filter (fun u => u ∉ Nt t)).card)
      = (U.filter (fun u => u ∉ Nt z)).card
        + ∑ s ∈ T.erase z, (U.filter (fun u => u ∉ Nt s)).card :=
    (Finset.add_sum_erase T (fun t => (U.filter (fun u => u ∉ Nt t)).card) hz).symm
  -- (6) the pointwise bound `|Bt s| ≤ 3 + 2 a s` for `s ∈ S`
  have hbs : ∀ s : X, s ∈ T → s ≠ z →
      (Bt s).card ≤ 3 + 2 * (U.filter (fun u => u ∉ Nt s)).card := by
    intro s hs hsz
    by_cases haz : (U.filter (fun u => u ∉ Nt s)).card = 0
    · have := h5a' s hs hsz haz; omega
    · by_cases hlt : (U.filter (fun u => u ∉ Nt s)).card < U.card
      · have := h5b' s hs hsz hlt; omega
      · have := hbele s; omega
  -- (7) the sum bound over `S`
  have hsumS : (∑ s ∈ T.erase z, (Bt s).card) ≤ 12
      + 2 * ∑ s ∈ T.erase z, (U.filter (fun u => u ∉ Nt s)).card := by
    have hcardS : (T.erase z).card = 4 := by rw [Finset.card_erase_of_mem hz, hT]
    calc ∑ s ∈ T.erase z, (Bt s).card
        ≤ ∑ s ∈ T.erase z, (3 + 2 * (U.filter (fun u => u ∉ Nt s)).card) :=
          Finset.sum_le_sum (fun s hs =>
            hbs s (Finset.mem_of_mem_erase hs) (Finset.ne_of_mem_erase hs))
      _ = 3 * (T.erase z).card
            + 2 * ∑ s ∈ T.erase z, (U.filter (fun u => u ∉ Nt s)).card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum]; ring
      _ = 12 + 2 * ∑ s ∈ T.erase z, (U.filter (fun u => u ∉ Nt s)).card := by
          rw [hcardS]
  -- (8) the arithmetic contradiction
  have hSle : ∑ s ∈ T.erase z, (U.filter (fun u => u ∉ Nt s)).card ≤ 2 := by
    have h1 : (∑ s ∈ T.erase z, (U.filter (fun u => u ∉ Nt s)).card)
        ≤ ∑ t ∈ T, (U.filter (fun u => u ∉ Nt t)).card := by
      omega
    omega
  omega

-- audits
#check @WOWII190.S4W38K4Count
#print axioms WOWII190.s4w38_k4_r2

end WOWII190
