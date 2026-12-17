import WOWII190.R38_S4_KCells32

/-!
# `R38_S4_KCells33.lean` — `n = 12`, `|S| = 3`: two-fibre star existence (first k = 3 brick)

The `n = 12`, `|S| = 3` cell of `hTdisc` (S.card = 3, `T = S ∪ {z}` of size 4, `W = univ \ T`
of size 8, `4` non-empty fibres `delZ_s4_cutFiber z S f i`) reduces to the following
purely combinatorial statement (`s4w33_two_fibre`):

> under the fibre structure (`hf` surjective, `hno`), `4 ≤ deg v` for all `v ≠ z`
> (`hrest`), `|S| = 3`, `|V| = 12`: **some `s ∈ S` has two `W`-neighbours in two distinct
> fibres.**

Proof (no connectivity, no `deg z`, no `noStar3` needed):

1. every `s ∈ S` has a `W`-neighbour (since `deg s ≥ 4 > 3 ≥ |N_T(s)|`);
2. suppose all `W`-neighbours of each `s ∈ S` lie in a single fibre `i_s` (`S` has 3
   elements, there are `S.card + 1 = 4` fibres) — pick a fibre `i0` not of the form `i_s`;
3. then no `s ∈ S` is adjacent to any `w ∈ fib i0`, so for `w ∈ fib i0`,
   `N(w) ⊆ {z} ∪ fib i0`, giving `deg w ≤ |fib i0|`, hence `4 ≤ |fib i0|`;
4. the other 3 fibres are non-empty and `|W| = 12 - 1 - 3 = 8`, so `|fib i0| ≤ 5`;
5. three non-empty fibres with sum `≤ 4` contain at least two **singleton** fibres
   `i1 ≠ i2`; a vertex of a singleton fibre has degree `≥ 4` but `N(w) ⊆ T` (`|T| = 4`),
   so it is adjacent to **all** of `T`, in particular to every `s ∈ S`;
6. that contradicts step 2 (`s` has a `W`-neighbour in `i1` and in `i2`).

No `sorry`, no `native_decide`, no new axiom.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 1000000

/-! ### 0. Helpers -/

/-- `w ∈ W = univ \ (S ∪ {z})` iff `w ≠ z` and `w ∉ S`. -/
private lemma s4w33_Wmem (z : V) (S : Finset V) (w : V) :
    w ∈ Finset.univ \ (S ∪ {z}) ↔ w ≠ z ∧ w ∉ S := by
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
    Finset.mem_singleton]
  constructor
  · rintro h
    exact ⟨fun hz => h (Or.inr hz), fun hS => h (Or.inl hS)⟩
  · rintro ⟨hz, hS⟩ (h | h)
    · exact hS h
    · exact hz h

/-- Membership in a fibre, in subtype form. -/
private lemma s4w33_mem_fib_iff (z : V) (S : Finset V) {k : ℕ}
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k) (i : Fin k) (w : V) :
    w ∈ delZ_s4_cutFiber z S f i ↔ ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = i := by
  simp only [delZ_s4_cutFiber, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Every fibre is a subset of `W`. -/
private lemma s4w33_fib_sub (z : V) (S : Finset V) {k : ℕ}
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k) (i : Fin k) :
    delZ_s4_cutFiber z S f i ⊆ Finset.univ \ (S ∪ {z}) := by
  intro w hw
  rw [s4w33_mem_fib_iff] at hw
  rw [s4w33_Wmem]
  exact hw.choose

/-- `w` lies in the fibre of its own label. -/
private lemma s4w33_mem_fib_self (z : V) (S : Finset V) {k : ℕ}
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k) (w : V) (h : w ≠ z ∧ w ∉ S) :
    w ∈ delZ_s4_cutFiber z S f (f ⟨w, h⟩) := by
  rw [s4w33_mem_fib_iff]
  exact ⟨h, rfl⟩

/-- A vertex belongs to at most one fibre. -/
private lemma s4w33_fib_eq_of_mem (z : V) (S : Finset V) {k : ℕ}
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k) (i j : Fin k) (w : V)
    (hwi : w ∈ delZ_s4_cutFiber z S f i) (hwj : w ∈ delZ_s4_cutFiber z S f j) :
    i = j := by
  rw [s4w33_mem_fib_iff] at hwi hwj
  obtain ⟨h1, e1⟩ := hwi
  obtain ⟨h2, e2⟩ := hwj
  calc i = f ⟨w, h1⟩ := e1.symm
    _ = f ⟨w, h2⟩ := congrArg f (Subtype.ext rfl)
    _ = j := e2

/-- Every `s ∈ S` has a `W`-neighbour (`deg s ≥ 4 > 3 ≥ |N_T(s)|`). -/
private lemma s4w33_S_Wnb (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S) (hS3 : S.card = 3)
    (s : V) (hs : s ∈ S) :
    ∃ w ∈ Finset.univ \ (S ∪ {z}), G.Adj s w := by
  classical
  have hsz : s ≠ z := fun h => hzS (h ▸ hs)
  have hdeg : 4 ≤ G.degree s := hrest s hsz
  by_contra hcon
  push Not at hcon
  -- then all neighbours of `s` lie in `S ∪ {z}`
  have hsub : G.neighborFinset s ⊆ S ∪ {z} := by
    intro w hw
    by_contra hwT
    exact hcon w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwT⟩)
      ((G.mem_neighborFinset s w).mp hw)
  have hsub2 : G.neighborFinset s ⊆ (S ∪ {z}).erase s := by
    intro w hw
    refine Finset.mem_erase.mpr ⟨?_, hsub hw⟩
    intro hws
    rw [hws] at hw
    exact G.loopless.irrefl s ((G.mem_neighborFinset s s).mp hw)
  have hcardT : (S ∪ {z}).card = 4 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hzS),
      Finset.card_singleton, hS3]
  have hcard_le : (G.neighborFinset s).card ≤ 3 := by
    calc (G.neighborFinset s).card ≤ ((S ∪ {z}).erase s).card := Finset.card_le_card hsub2
      _ = (S ∪ {z}).card - 1 := Finset.card_erase_of_mem (Finset.mem_union_left _ hs)
      _ = 3 := by omega
  have hdegeq : G.degree s = (G.neighborFinset s).card :=
    (G.card_neighborFinset_eq_degree s).symm
  omega

/-- A vertex of a **singleton** fibre is adjacent to every `s ∈ S`. -/
private lemma s4w33_singleton_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S) (hS3 : S.card = 3)
    {k : ℕ} (f : {w : V // w ≠ z ∧ w ∉ S} → Fin k)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (i : Fin k) {w : V} (hwf : delZ_s4_cutFiber z S f i = {w}) :
    ∀ s ∈ S, G.Adj w s := by
  classical
  have hwmem : w ∈ delZ_s4_cutFiber z S f i := by rw [hwf]; exact Finset.mem_singleton_self w
  have hwW : w ∈ Finset.univ \ (S ∪ {z}) := s4w33_fib_sub z S f i hwmem
  have hwz : w ≠ z := (s4w33_Wmem z S w).mp hwW |>.1
  have hdeg : 4 ≤ G.degree w := hrest w hwz
  -- `N(w) ⊆ S ∪ {z}`: closedness + fibre is the singleton `{w}`
  have hNsub : G.neighborFinset w ⊆ S ∪ {z} := by
    intro b hb
    have hadj : G.Adj w b := (G.mem_neighborFinset w b).mp hb
    have hcl := delZ_s4_cutFiber_closed G z S f hno i w hwmem b hadj
    rcases hcl with h | h | h
    · have hbw : b = w := by rw [hwf] at h; exact Finset.mem_singleton.mp h
      rw [hbw] at hadj
      exact (G.loopless.irrefl w hadj).elim
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr h)
  have hcardT : (S ∪ {z}).card = 4 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hzS),
      Finset.card_singleton, hS3]
  have hcard_le : (G.neighborFinset w).card ≤ 4 := by
    calc (G.neighborFinset w).card ≤ (S ∪ {z}).card := Finset.card_le_card hNsub
      _ = 4 := hcardT
  have hdegeq : G.degree w = (G.neighborFinset w).card :=
    (G.card_neighborFinset_eq_degree w).symm
  have hNall : G.neighborFinset w = S ∪ {z} := by
    apply Finset.eq_of_subset_of_card_le hNsub
    rw [hcardT]
    rw [← hdegeq]
    exact hdeg
  intro s hs
  have hmem : s ∈ G.neighborFinset w := by
    rw [hNall]; exact Finset.mem_union_left _ hs
  exact (G.mem_neighborFinset w s).mp hmem

/-! ### 1. The two-fibre star lemma -/

/-- **Two-fibre star**: for `n = 12`, `|S| = 3`, `4 ≤ deg v` (`v ≠ z`), `z ∉ S`, and the fibre
structure (`hf` surjective, `hno`), some `s ∈ S` has `W`-neighbours in two distinct fibres. -/
theorem s4w33_two_fibre (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S) (hS3 : S.card = 3)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v)
    (hr : Fintype.card V = 12) :
    ∃ s ∈ S, ∃ i j : Fin (S.card + 1), i ≠ j ∧
      ∃ w ∈ delZ_s4_cutFiber z S f i, ∃ w' ∈ delZ_s4_cutFiber z S f j,
        G.Adj s w ∧ G.Adj s w' := by
  classical
  by_contra hcon
  have hno_two : ∀ s ∈ S, ∀ i j : Fin (S.card + 1), i ≠ j →
      ∀ w ∈ delZ_s4_cutFiber z S f i, ∀ w' ∈ delZ_s4_cutFiber z S f j,
        ¬ (G.Adj s w ∧ G.Adj s w') := by
    intro s hs i j hij w hwi w' hw' hadj
    exact hcon ⟨s, hs, i, j, hij, w, hwi, w', hw', hadj⟩
  -- (i) each `s ∈ S` has all its `W`-neighbours in one fibre
  have hsingle : ∀ s : S, ∃ i : Fin (S.card + 1),
      ∀ w ∈ Finset.univ \ (S ∪ {z}), G.Adj s.1 w →
        w ∈ delZ_s4_cutFiber z S f i := by
    intro s
    obtain ⟨w0, hw0W, hw0adj⟩ := s4w33_S_Wnb G z hrest S hzS hS3 s.1 s.2
    have hw0 : w0 ≠ z ∧ w0 ∉ S := (s4w33_Wmem z S w0).mp hw0W
    refine ⟨f ⟨w0, hw0⟩, ?_⟩
    intro w hwW hadj
    have hw : w ≠ z ∧ w ∉ S := (s4w33_Wmem z S w).mp hwW
    rw [s4w33_mem_fib_iff]
    by_cases hj : f ⟨w, hw⟩ = f ⟨w0, hw0⟩
    · exact ⟨hw, hj⟩
    · exfalso
      have h1 : w ∈ delZ_s4_cutFiber z S f (f ⟨w, hw⟩) := s4w33_mem_fib_self z S f w hw
      have h2 : w0 ∈ delZ_s4_cutFiber z S f (f ⟨w0, hw0⟩) :=
        s4w33_mem_fib_self z S f w0 hw0
      exact hno_two s.1 s.2 (f ⟨w, hw⟩) (f ⟨w0, hw0⟩) hj w h1 w0 h2 ⟨hadj, hw0adj⟩
  let g : S → Fin (S.card + 1) := fun s => Classical.choose (hsingle s)
  have hg : ∀ s : S, ∀ w ∈ Finset.univ \ (S ∪ {z}), G.Adj s.1 w →
      w ∈ delZ_s4_cutFiber z S f (g s) := fun s => Classical.choose_spec (hsingle s)
  -- (ii) choose a fibre `i0` not met by any `s ∈ S`
  let J : Finset (Fin (S.card + 1)) := Finset.univ.image g
  have hJcard : J.card ≤ S.card := by
    calc J.card ≤ (Finset.univ : Finset S).card := Finset.card_image_le
      _ = S.card := by simp
  obtain ⟨i0, hi0⟩ : ∃ i : Fin (S.card + 1), i ∉ J := by
    by_contra h
    push Not at h
    have hsub : (Finset.univ : Finset (Fin (S.card + 1))) ⊆ J := fun i _ => h i
    have hc := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at hc
    omega
  -- (iii) no `s ∈ S` is adjacent to a vertex of `fib i0`
  have hno_S_i0 : ∀ s ∈ S, ∀ w ∈ delZ_s4_cutFiber z S f i0, ¬ G.Adj s w := by
    intro s hs w hw adj
    have hwW : w ∈ Finset.univ \ (S ∪ {z}) := s4w33_fib_sub z S f i0 hw
    have hmem : w ∈ delZ_s4_cutFiber z S f (g ⟨s, hs⟩) := hg ⟨s, hs⟩ w hwW adj
    have heq : g ⟨s, hs⟩ = i0 := s4w33_fib_eq_of_mem z S f _ _ w hmem hw
    exact hi0 (Finset.mem_image.mpr ⟨⟨s, hs⟩, Finset.mem_univ _, heq⟩)
  -- (iv) `fib i0` is non-empty and every `w ∈ fib i0` has `N(w) ⊆ {z} ∪ fib i0`
  obtain ⟨w0, hw0⟩ := delZ_s4_cutFiber_nonempty z S f hf i0
  have hw0z : w0 ≠ z := (s4w33_Wmem z S w0).mp (s4w33_fib_sub z S f i0 hw0) |>.1
  have hNsub : ∀ w ∈ delZ_s4_cutFiber z S f i0,
      G.neighborFinset w ⊆ insert z ((delZ_s4_cutFiber z S f i0).erase w) := by
    intro w hw b hb
    have hadj : G.Adj w b := (G.mem_neighborFinset w b).mp hb
    have hcl := delZ_s4_cutFiber_closed G z S f hno i0 w hw b hadj
    rcases hcl with h | h | h
    · have hbw : b ≠ w := by
        intro hbw
        rw [hbw] at hadj
        exact G.loopless.irrefl w hadj
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hbw, h⟩)
    · exfalso
      exact hno_S_i0 b h w hw hadj.symm
    · exact Finset.mem_insert.mpr (Or.inl h)
  -- (v) lower bound: `4 ≤ |fib i0|`
  have hfib_i0_ge4 : 4 ≤ (delZ_s4_cutFiber z S f i0).card := by
    have hpos : 1 ≤ (delZ_s4_cutFiber z S f i0).card := Finset.card_pos.mpr ⟨w0, hw0⟩
    have hcard_le : (G.neighborFinset w0).card ≤ (delZ_s4_cutFiber z S f i0).card := by
      calc (G.neighborFinset w0).card
          ≤ (insert z ((delZ_s4_cutFiber z S f i0).erase w0)).card :=
            Finset.card_le_card (hNsub w0 hw0)
        _ = ((delZ_s4_cutFiber z S f i0).erase w0).card + 1 := by
            rw [Finset.card_insert_of_notMem]
            exact fun h => delZ_s4_cutFiber_not_mem_z z S f i0 (Finset.mem_of_mem_erase h)
        _ = (delZ_s4_cutFiber z S f i0).card := by
            rw [Finset.card_erase_of_mem hw0]; omega
    have hdeg : 4 ≤ G.degree w0 := hrest w0 hw0z
    have hdegeq : G.degree w0 = (G.neighborFinset w0).card :=
      (G.card_neighborFinset_eq_degree w0).symm
    omega
  -- (vi) upper bound: `|fib i0| ≤ 5` (three other non-empty fibres, `|W| = 8`)
  have hWcard : (Finset.univ \ (S ∪ {z}) : Finset V).card = 8 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hr]
    have hcardT : (S ∪ {z}).card = 4 := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hzS),
        Finset.card_singleton, hS3]
    omega
  have hsum : ∑ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card = 8 := by
    rw [delZ_s4_cutFiber_sum_card z S f hzS, hr, hS3]
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin (S.card + 1)))
    (fun i => (delZ_s4_cutFiber z S f i).card) (Finset.mem_univ i0)
  rw [hsum] at hsplit
  have hQcard : ((Finset.univ : Finset (Fin (S.card + 1))).erase i0).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
    omega
  have hsumQ_ge : 3 ≤ ∑ i ∈ (Finset.univ : Finset (Fin (S.card + 1))).erase i0,
      (delZ_s4_cutFiber z S f i).card := by
    calc 3 = ∑ _i ∈ (Finset.univ : Finset (Fin (S.card + 1))).erase i0, (1 : ℕ) := by
          rw [Finset.sum_const, smul_eq_mul, mul_one, hQcard]
      _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin (S.card + 1))).erase i0,
            (delZ_s4_cutFiber z S f i).card :=
          Finset.sum_le_sum fun i _ =>
            Finset.card_pos.mpr (delZ_s4_cutFiber_nonempty z S f hf i)
  have hfib_i0_le5 : (delZ_s4_cutFiber z S f i0).card ≤ 5 := by
    -- `hsplit : |fib i0| + Σ_Q = 8`
    omega
  -- (vii) two singleton fibres among the three other fibres
  have hsumQ_le4 : ∑ i ∈ (Finset.univ : Finset (Fin (S.card + 1))).erase i0,
      (delZ_s4_cutFiber z S f i).card ≤ 4 := by omega
  have htwo_sing : ∃ i1 i2 : Fin (S.card + 1), i1 ≠ i0 ∧ i2 ≠ i0 ∧ i1 ≠ i2 ∧
      (delZ_s4_cutFiber z S f i1).card = 1 ∧ (delZ_s4_cutFiber z S f i2).card = 1 := by
    classical
    let Q : Finset (Fin (S.card + 1)) := (Finset.univ : Finset (Fin (S.card + 1))).erase i0
    have hQeq : Q = (Finset.univ : Finset (Fin (S.card + 1))).erase i0 := rfl
    let A : Finset (Fin (S.card + 1)) := Q.filter (fun i => (delZ_s4_cutFiber z S f i).card = 1)
    have hAsub : A ⊆ Q := Finset.filter_subset _ _
    have hAcardQ : Q.card = 3 := hQeq ▸ hQcard
    have hA1 : 2 ≤ A.card := by
      by_contra hA
      have hAle : A.card ≤ 1 := by omega
      -- card ≥ 1 on A, and card ≥ 2 on Q \ A
      have hge1 : ∀ i ∈ A, 1 ≤ (delZ_s4_cutFiber z S f i).card := by
        intro i hi
        have hmem := Finset.mem_filter.mp hi
        omega
      have hge2 : ∀ i ∈ Q \ A, 2 ≤ (delZ_s4_cutFiber z S f i).card := by
        intro i hi
        rw [Finset.mem_sdiff] at hi
        have h1 : 1 ≤ (delZ_s4_cutFiber z S f i).card :=
          Finset.card_pos.mpr (delZ_s4_cutFiber_nonempty z S f hf i)
        have hne1 : (delZ_s4_cutFiber z S f i).card ≠ 1 := by
          intro hc1
          exact hi.2 (Finset.mem_filter.mpr ⟨hi.1, hc1⟩)
        omega
      have hsA : A.card ≤ ∑ i ∈ A, (delZ_s4_cutFiber z S f i).card := by
        calc A.card = ∑ _i ∈ A, (1 : ℕ) := by
              rw [Finset.sum_const, smul_eq_mul, mul_one]
          _ ≤ ∑ i ∈ A, (delZ_s4_cutFiber z S f i).card :=
              Finset.sum_le_sum (fun i hi => hge1 i hi)
      have hsQ : 2 * (Q \ A).card ≤ ∑ i ∈ Q \ A, (delZ_s4_cutFiber z S f i).card := by
        calc 2 * (Q \ A).card = ∑ _i ∈ Q \ A, (2 : ℕ) := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ i ∈ Q \ A, (delZ_s4_cutFiber z S f i).card :=
              Finset.sum_le_sum (fun i hi => hge2 i hi)
      have hsd := Finset.sum_sdiff hAsub (f := fun i => (delZ_s4_cutFiber z S f i).card)
      have hQAsub : (Q \ A).card = 3 - A.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAsub, hAcardQ]
      have htotal : 5 ≤ ∑ i ∈ Q, (delZ_s4_cutFiber z S f i).card := by omega
      rw [hQeq] at htotal
      omega
    obtain ⟨i1, hi1A, i2, hi2A, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
    have hi1 := (Finset.mem_filter.mp hi1A)
    have hi2 := (Finset.mem_filter.mp hi2A)
    refine ⟨i1, i2, (Finset.mem_erase.mp hi1.1).1, (Finset.mem_erase.mp hi2.1).1, hne,
      hi1.2, hi2.2⟩
  obtain ⟨i1, i2, hi1ne, hi2ne, h12, hc1, hc2⟩ := htwo_sing
  obtain ⟨w1, hw1eq⟩ := Finset.card_eq_one.mp hc1
  obtain ⟨w2, hw2eq⟩ := Finset.card_eq_one.mp hc2
  have hadj1 : ∀ s ∈ S, G.Adj s w1 := by
    intro s hs
    exact (s4w33_singleton_adj G z hrest S hzS hS3 f hno i1 hw1eq s hs).symm
  have hadj2 : ∀ s ∈ S, G.Adj s w2 := by
    intro s hs
    exact (s4w33_singleton_adj G z hrest S hzS hS3 f hno i2 hw2eq s hs).symm
  obtain ⟨s0, hs0⟩ := Finset.card_pos.mp (by rw [hS3]; norm_num : 0 < S.card)
  have hw1 : w1 ∈ delZ_s4_cutFiber z S f i1 := by rw [hw1eq]; exact Finset.mem_singleton_self w1
  have hw2 : w2 ∈ delZ_s4_cutFiber z S f i2 := by rw [hw2eq]; exact Finset.mem_singleton_self w2
  exact hno_two s0 hs0 i1 i2 h12 w1 hw1 w2 hw2 ⟨hadj1 s0 hs0, hadj2 s0 hs0⟩

-- audits
#print axioms WOWII190.s4w33_two_fibre

end WOWII190
