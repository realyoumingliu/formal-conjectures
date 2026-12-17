import WOWII190.R38_S4_KCells39
import WOWII190.R38_S4_KCells37

/-!
# `R39_S4_KCells40.lean` — `n = 13`, `k = 4`: `S4W38K4CountW` PROVED and `S4W36Gap V 4` CLOSED unconditionally

Main results (0 sorry, no `native_decide`, axioms ⊆ `{propext, Classical.choice, Quot.sound}`):

1. `S4W38K4CountW` — The graph-derivable ("weak") counting system for `n = 13, |S| = 4`
   (`_notes39_n13.md` §4): `(H1), (H2b), (H3), (Rb), (Rtot), (H4w), (H5w) ⇒ False`.
2. `s4w38_k4w_r2`, `s4w38_k4w_r3`, `s4w38_k4w_r4`, `s4w38_k4_countW` — Complete proof of
   `S4W38K4CountW X` (`r = 2` and `r = 3` use `(H4w)` alone; `r = 4` uses `(H4w)` + `(H5w)`).
3. `s4w38_gap4_of_countW` — Graph → weak-system reduction `S4W38K4CountW V → S4W36Gap V 4`.
4. `s4w36_gap4 : S4W36Gap V 4` — **Unconditional closure** of the `k = 4` cell of `n = 13` `hTdisc`.
5. `s4w36_hstar3_n13_of''` — Reduces `n = 13` `hstar3` to `S4W36Gap V 3` alone.
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Part 1 — Weak counting system `S4W38K4CountW` and its proof for `r = 2, 3, 4` -/

/-- Graph-derivable ("weak") counting system for `n = 13, |S| = 4` (`k = 4`). -/
def S4W38K4CountW (X : Type*) [Fintype X] [DecidableEq X] : Prop :=
  ∀ (T U B : Finset X) (z : X) (Nt Bt R : X → Finset X),
    T.card = 5 → z ∈ T →
    2 ≤ U.card → U.card ≤ 4 → U.card + B.card = 8 →
    (∀ t : X, Nt t ⊆ U) → (∀ t : X, Bt t ⊆ B) →
    (∀ b : X, R b ⊆ B) → (∀ a b : X, b ∈ R a → a ∈ R b) → (∀ b : X, b ∉ R b) →
    (∀ u ∈ U, 4 ≤ (T.filter (fun t => u ∈ Nt t)).card) →
    (∀ b ∈ B, 4 ≤ (T.filter (fun t => b ∈ Bt t)).card + (R b).card) →
    (Nt z).card + (Bt z).card ≤ 3 →
    (∀ b ∈ B, (R b).card ≤ U.card - 1) →
    ((U.card = 2 → ∑ b ∈ B, (R b).card ≤ 6) ∧
     (U.card = 3 → ∑ b ∈ B, (R b).card ≤ 8) ∧
     (U.card = 4 → ∑ b ∈ B, (R b).card ≤ 12)) →
    (∀ u ∈ U, ∀ s ∈ T, ∀ s' ∈ T, s ≠ z → s' ≠ z → s ≠ s' →
      u ∈ Nt s → u ∈ Nt s' → (Nt s ∪ Nt s').card + (Bt s ∪ Bt s').card ≤ 6) →
    (∀ s ∈ T, ∀ u ∈ U, ∀ b ∈ B, s ≠ z → u ∈ Nt s → b ∈ Bt s →
      (Nt s).card + (Bt s ∪ R b).card ≤ 6) →
    False

section CountWHelpers

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] in
private lemma k4w_sum_a_le (T U : Finset X) (Nt : X → Finset X)
    (hT : T.card = 5) (hH1 : ∀ u ∈ U, 4 ≤ (T.filter (fun t => u ∈ Nt t)).card) :
    ∑ t ∈ T, (U.filter (fun u => u ∉ Nt t)).card ≤ U.card := by
  have hswap : ∑ t ∈ T, (U.filter (fun u => u ∉ Nt t)).card =
      ∑ u ∈ U, (T.filter (fun t => u ∉ Nt t)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  rw [hswap]
  calc ∑ u ∈ U, (T.filter (fun t => u ∉ Nt t)).card
      ≤ ∑ _u ∈ U, 1 := Finset.sum_le_sum fun u hu => by
        have h1 := hH1 u hu
        have h2 := Finset.card_filter_add_card_filter_not (s := T) (p := fun t => u ∈ Nt t)
        omega
    _ = U.card := by simp

omit [Fintype X] in
private lemma k4w_nt_add_a (U : Finset X) (Nt : X → Finset X) (hNt : ∀ t, Nt t ⊆ U) (t : X) :
    (Nt t).card + (U.filter (fun u => u ∉ Nt t)).card = U.card := by
  have h := Finset.card_filter_add_card_filter_not (s := U) (p := fun u => u ∈ Nt t)
  have heq : U.filter (fun u => u ∈ Nt t) = Nt t := by
    ext u; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hu => hNt t hu
  rwa [heq] at h

omit [Fintype X] in
private lemma k4w_union_Nt (T U : Finset X) (Nt : X → Finset X)
    (hT : T.card = 5) (hNt : ∀ t, Nt t ⊆ U)
    (hH1 : ∀ u ∈ U, 4 ≤ (T.filter (fun t => u ∈ Nt t)).card)
    {s s' : X} (hs : s ∈ T) (hs' : s' ∈ T) (hne : s ≠ s') :
    (Nt s ∪ Nt s').card = U.card := by
  have hsub : Nt s ∪ Nt s' ⊆ U := Finset.union_subset (hNt s) (hNt s')
  suffices hsup : U ⊆ Nt s ∪ Nt s' from congrArg Finset.card (Finset.Subset.antisymm hsub hsup)
  intro u hu
  by_contra hnot
  rw [Finset.mem_union, not_or] at hnot
  have hsub2 : ({s, s'} : Finset X) ⊆ T.filter (fun t => u ∉ Nt t) := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | h'
    · exact Finset.mem_filter.mpr ⟨hs, hnot.1⟩
    · rw [Finset.mem_singleton.mp h']; exact Finset.mem_filter.mpr ⟨hs', hnot.2⟩
  have h1 := Finset.card_le_card hsub2
  rw [Finset.card_pair hne] at h1
  have h2 := hH1 u hu
  have h3 := Finset.card_filter_add_card_filter_not (s := T) (p := fun t => u ∈ Nt t)
  omega

omit [Fintype X] in
private lemma k4w_sum_bt_ge (T B : Finset X) (Bt R : X → Finset X)
    (hBt : ∀ t, Bt t ⊆ B)
    (hH2b : ∀ b ∈ B, 4 ≤ (T.filter (fun t => b ∈ Bt t)).card + (R b).card) :
    4 * B.card ≤ (∑ t ∈ T, (Bt t).card) + (∑ b ∈ B, (R b).card) := by
  have hswap : ∑ t ∈ T, (Bt t).card = ∑ b ∈ B, (T.filter (fun t => b ∈ Bt t)).card := by
    have h1 : ∀ t ∈ T, (Bt t).card = (B.filter (fun b => b ∈ Bt t)).card := fun t _ => by
      congr 1; ext b; simp only [Finset.mem_filter]; exact ⟨fun hb => ⟨hBt t hb, hb⟩, fun h => h.2⟩
    rw [Finset.sum_congr rfl h1]
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  rw [hswap, ← Finset.sum_add_distrib]
  calc 4 * B.card = ∑ _b ∈ B, 4 := by simp [mul_comm]
    _ ≤ ∑ b ∈ B, ((T.filter (fun t => b ∈ Bt t)).card + (R b).card) := Finset.sum_le_sum hH2b

omit [Fintype X] in
private lemma k4w_nonco_sum_a (U : Finset X) (Nt : X → Finset X)
    {s1 s2 : X} (hno : ∀ u ∈ U, u ∈ Nt s1 → u ∉ Nt s2) :
    U.card ≤ (U.filter (fun u => u ∉ Nt s1)).card + (U.filter (fun u => u ∉ Nt s2)).card := by
  have hun : U ⊆ U.filter (fun u => u ∉ Nt s1) ∪ U.filter (fun u => u ∉ Nt s2) := by
    intro u hu
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases h1 : u ∈ Nt s1
    · exact Or.inr ⟨hu, hno u hu h1⟩
    · exact Or.inl ⟨hu, h1⟩
  exact (Finset.card_le_card hun).trans (Finset.card_union_le _ _)

omit [Fintype X] in
private lemma k4w_sub_of_union_le {A B : Finset X} (h : (A ∪ B).card ≤ B.card) : A ⊆ B :=
  Finset.subset_union_left.trans (Finset.eq_of_subset_of_card_le Finset.subset_union_right h).symm.subset

omit [Fintype X] in
private lemma k4w_sub_of_union_le_left {A B : Finset X} (h : (A ∪ B).card ≤ A.card) : B ⊆ A :=
  Finset.subset_union_right.trans (Finset.eq_of_subset_of_card_le Finset.subset_union_left h).symm.subset

omit [Fintype X] in
private lemma k4w_R_deg_ge2 (B : Finset X) (R : X → Finset X)
    (hB4 : B.card = 4) (hRB : ∀ b, R b ⊆ B)
    (hsym : ∀ a b, b ∈ R a → a ∈ R b) (hirr : ∀ b, b ∉ R b)
    (hsum : 9 ≤ ∑ b ∈ B, (R b).card) :
    ∀ b ∈ B, 2 ≤ (R b).card := by
  intro b0 hb0
  by_contra hlt; push Not at hlt
  have h0le1 : (R b0).card ≤ 1 := by omega
  have hrest : ∑ b ∈ B.erase b0, (R b).card ≤ 7 := by
    have hsplit : ∑ b ∈ B.erase b0, (R b).card =
        ∑ b ∈ B.erase b0, (((R b).erase b0).card + (if b0 ∈ R b then 1 else 0)) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hm : b0 ∈ R b
      · rw [if_pos hm, Finset.card_erase_add_one hm]
      · rw [if_neg hm, Finset.erase_eq_of_notMem hm, add_zero]
    rw [hsplit, Finset.sum_add_distrib]
    have hA : ∑ b ∈ B.erase b0, ((R b).erase b0).card ≤ 6 := by
      calc ∑ b ∈ B.erase b0, ((R b).erase b0).card
          ≤ ∑ _b ∈ B.erase b0, 2 := Finset.sum_le_sum fun b hb => by
            have hsub : (R b).erase b0 ⊆ (B.erase b0).erase b := fun x hx =>
              Finset.mem_erase.mpr ⟨fun hxb => hirr b (hxb ▸ (Finset.mem_erase.mp hx).2),
                Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, hRB b (Finset.mem_erase.mp hx).2⟩⟩
            have h1 := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem hb0, hB4] at h1; exact h1
        _ = 6 := by rw [Finset.sum_const, Finset.card_erase_of_mem hb0, hB4]; simp
    have hB : ∑ b ∈ B.erase b0, (if b0 ∈ R b then 1 else 0) ≤ (R b0).card := by
      rw [← Finset.card_filter]
      refine Finset.card_le_card fun b hb => ?_
      exact hsym b b0 (Finset.mem_filter.mp hb).2
    omega
  rw [← Finset.add_sum_erase B (fun b => (R b).card) hb0] at hsum
  omega

/-- **`r = 2` case of `S4W38K4CountW`** (uses `(H4w)` alone). -/
theorem s4w38_k4w_r2 (T U B : Finset X) (z : X) (Nt Bt R : X → Finset X)
    (hT : T.card = 5) (hz : z ∈ T) (hU : U.card = 2) (hUB : U.card + B.card = 8)
    (hNt : ∀ t, Nt t ⊆ U) (hBt : ∀ t, Bt t ⊆ B)
    (hH1 : ∀ u ∈ U, 4 ≤ (T.filter (fun t => u ∈ Nt t)).card)
    (hH2b : ∀ b ∈ B, 4 ≤ (T.filter (fun t => b ∈ Bt t)).card + (R b).card)
    (h3 : (Nt z).card + (Bt z).card ≤ 3)
    (hRb : ∀ b ∈ B, (R b).card ≤ 1)
    (hRtot : ∑ b ∈ B, (R b).card ≤ 6)
    (hH4w : ∀ u ∈ U, ∀ s ∈ T, ∀ s' ∈ T, s ≠ z → s' ≠ z → s ≠ s' →
      u ∈ Nt s → u ∈ Nt s' → (Nt s ∪ Nt s').card + (Bt s ∪ Bt s').card ≤ 6) : False := by
  let S : Finset X := T.erase z
  have hS4 : S.card = 4 := by rw [Finset.card_erase_of_mem hz, hT]
  have hB6 : B.card = 6 := by omega
  have hsum_a : ∑ t ∈ T, (U.filter (fun u => u ∉ Nt t)).card ≤ 2 := by
    have := k4w_sum_a_le T U Nt hT hH1; omega
  have hsum_bt : 18 ≤ ∑ t ∈ T, (Bt t).card := by
    have := k4w_sum_bt_ge T B Bt R hBt hH2b; omega
  have haz_def := k4w_nt_add_a U Nt hNt z
  have hbz_le : (Bt z).card ≤ 1 + (U.filter (fun u => u ∉ Nt z)).card := by omega
  have hco_le4 : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → (∃ u ∈ U, u ∈ Nt s ∧ u ∈ Nt s') →
      (Bt s ∪ Bt s').card ≤ 4 := by
    intro s hs s' hs' hne ⟨u, hu, hus, hus'⟩
    have hsT := (Finset.mem_erase.mp hs).2; have hsz := (Finset.mem_erase.mp hs).1
    have hs'T := (Finset.mem_erase.mp hs').2; have hs'z := (Finset.mem_erase.mp hs').1
    have hun := k4w_union_Nt T U Nt hT hNt hH1 hsT hs'T hne
    have h4 := hH4w u hu s hsT s' hs'T hsz hs'z hne hus hus'
    omega
  by_cases hall : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → ∃ u ∈ U, u ∈ Nt s ∧ u ∈ Nt s'
  · by_cases hex4 : ∃ s0 ∈ S, 4 ≤ (Bt s0).card
    · obtain ⟨s0, hs0, h4⟩ := hex4
      have hsub_all : ∀ s ∈ S, Bt s ⊆ Bt s0 := by
        intro s hs
        by_cases heq : s = s0
        · rw [heq]
        · have hu := hco_le4 s hs s0 hs0 heq (hall s hs s0 hs0 heq)
          exact k4w_sub_of_union_le (by omega)
      have hdiff_pos : 0 < (B \ Bt s0).card := by
        rw [Finset.card_sdiff_of_subset (hBt s0)]
        have hs0_le4 : (Bt s0).card ≤ 4 := by
          obtain ⟨s', hs'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hs0, hS4]; omega : 0 < (S.erase s0).card)
          exact (Finset.card_le_card Finset.subset_union_left).trans
            (hco_le4 s0 hs0 s' (Finset.mem_erase.mp hs').2 (Finset.mem_erase.mp hs').1.symm
              (hall s0 hs0 s' (Finset.mem_erase.mp hs').2 (Finset.mem_erase.mp hs').1.symm))
        omega
      obtain ⟨b, hb⟩ := Finset.card_pos.mp hdiff_pos
      obtain ⟨hbB, hbnot⟩ := Finset.mem_sdiff.mp hb
      have hfil_sub : T.filter (fun t => b ∈ Bt t) ⊆ {z} := by
        intro t ht
        obtain ⟨htT, hbt⟩ := Finset.mem_filter.mp ht
        by_cases htz : t = z
        · exact Finset.mem_singleton.mpr htz
        · exact absurd (hsub_all t (Finset.mem_erase.mpr ⟨htz, htT⟩) hbt) hbnot
      have h1 := Finset.card_le_card hfil_sub
      rw [Finset.card_singleton] at h1
      have h2 := hH2b b hbB; have h3' := hRb b hbB; omega
    · push Not at hex4
      have hSsum : ∑ s ∈ S, (Bt s).card ≤ 12 :=
        calc ∑ s ∈ S, (Bt s).card ≤ ∑ _s ∈ S, 3 := Finset.sum_le_sum fun s hs => by have := hex4 s hs; omega
          _ = 12 := by rw [Finset.sum_const, hS4]; simp
      have haz_le2 : (U.filter (fun u => u ∉ Nt z)).card ≤ 2 := by
        have := Finset.single_le_sum (f := fun t => (U.filter (fun u => u ∉ Nt t)).card)
          (fun _ _ => Nat.zero_le _) hz; omega
      rw [← Finset.add_sum_erase T (fun t => (Bt t).card) hz] at hsum_bt
      change 18 ≤ (Bt z).card + ∑ s ∈ S, (Bt s).card at hsum_bt
      omega
  · push Not at hall
    obtain ⟨s1, hs1, s2, hs2, h12, hno12⟩ := hall
    have ha12 : 2 ≤ (U.filter (fun u => u ∉ Nt s1)).card + (U.filter (fun u => u ∉ Nt s2)).card := by
      have := k4w_nonco_sum_a U Nt hno12; omega
    have hTsplit : ∑ t ∈ T, (U.filter (fun u => u ∉ Nt t)).card =
        (U.filter (fun u => u ∉ Nt s1)).card + (U.filter (fun u => u ∉ Nt s2)).card +
        ∑ t ∈ (T.erase s1).erase s2, (U.filter (fun u => u ∉ Nt t)).card := by
      rw [← Finset.add_sum_erase T _ (Finset.mem_erase.mp hs1).2,
          ← Finset.add_sum_erase (T.erase s1) _ (Finset.mem_erase.mpr ⟨h12.symm, (Finset.mem_erase.mp hs2).2⟩)]
      ring
    have hrest0 : ∀ t ∈ (T.erase s1).erase s2, (U.filter (fun u => u ∉ Nt t)).card = 0 := by
      intro t ht
      have hsum0 : ∑ x ∈ (T.erase s1).erase s2, (U.filter (fun u => u ∉ Nt x)).card = 0 := by omega
      exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) ht).trans hsum0.le)
    have hz_in : z ∈ (T.erase s1).erase s2 :=
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hs2).1.symm,
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hs1).1.symm, hz⟩⟩
    have haz0 : (U.filter (fun u => u ∉ Nt z)).card = 0 := hrest0 z hz_in
    have hbz1 : (Bt z).card ≤ 1 := by omega
    have hSsum17 : 17 ≤ ∑ s ∈ S, (Bt s).card := by
      rw [← Finset.add_sum_erase T (fun t => (Bt t).card) hz] at hsum_bt
      change 18 ≤ (Bt z).card + ∑ s ∈ S, (Bt s).card at hsum_bt; omega
    have hSrem : ((S.erase s1).erase s2).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, hs2⟩),
          Finset.card_erase_of_mem hs1, hS4]
    obtain ⟨s3, s4, h34, hSrem_eq⟩ := Finset.card_eq_two.mp hSrem
    have hs3m : s3 ∈ (S.erase s1).erase s2 := hSrem_eq ▸ Finset.mem_insert_self _ _
    have hs4m : s4 ∈ (S.erase s1).erase s2 := hSrem_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hs3S : s3 ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hs3m).2).2
    have hs4S : s4 ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hs4m).2).2
    have hs3_ne1 : s3 ≠ s1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hs3m).2).1
    have hs3_ne2 : s3 ≠ s2 := (Finset.mem_erase.mp hs3m).1
    have hs4_ne1 : s4 ≠ s1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hs4m).2).1
    have hs4_ne2 : s4 ≠ s2 := (Finset.mem_erase.mp hs4m).1
    have hNt_full : ∀ t ∈ (T.erase s1).erase s2, Nt t = U := fun t ht => by
      have ha0 := hrest0 t ht
      have hcard := k4w_nt_add_a U Nt hNt t
      exact Finset.eq_of_subset_of_card_le (hNt t) (by omega)
    have hNts3 : Nt s3 = U := hNt_full s3 (Finset.mem_erase.mpr ⟨hs3_ne2, Finset.mem_erase.mpr ⟨hs3_ne1, (Finset.mem_erase.mp hs3S).2⟩⟩)
    have hNts4 : Nt s4 = U := hNt_full s4 (Finset.mem_erase.mpr ⟨hs4_ne2, Finset.mem_erase.mpr ⟨hs4_ne1, (Finset.mem_erase.mp hs4S).2⟩⟩)
    have hSsum_eq : ∑ s ∈ S, (Bt s).card = (Bt s1).card + (Bt s2).card + (Bt s3).card + (Bt s4).card := by
      rw [← Finset.add_sum_erase S _ hs1,
          ← Finset.add_sum_erase (S.erase s1) _ (Finset.mem_erase.mpr ⟨h12.symm, hs2⟩),
          hSrem_eq, Finset.sum_pair h34]; ring
    -- Case split on whether `a s1 = 1 ∧ a s2 = 1`, or one of them is `2` (and the other `0`).
    have hNt_pos_le4 : ∀ s ∈ S, s ≠ s3 → (Nt s).Nonempty → (Bt s).card ≤ 4 := by
      intro s hs hne3 ⟨u, hu⟩
      have huU : u ∈ U := hNt s hu
      have h4 := hco_le4 s hs s3 hs3S hne3 ⟨u, huU, hu, hNts3.symm ▸ huU⟩
      exact (Finset.card_le_card Finset.subset_union_left).trans h4
    have h34_le4 : (Bt s3).card ≤ 4 ∧ (Bt s4).card ≤ 4 := by
      obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
      have h := hco_le4 s3 hs3S s4 hs4S h34 ⟨u0, hu0, hNts3.symm ▸ hu0, hNts4.symm ▸ hu0⟩
      exact ⟨(Finset.card_le_card Finset.subset_union_left).trans h,
             (Finset.card_le_card Finset.subset_union_right).trans h⟩
    have hbad_zero : ∀ p q : X, p ∈ S → q ∈ S → p ≠ q → p ≠ s3 → p ≠ s4 → q ≠ s3 → q ≠ s4 →
        Nt q = U → (Bt p).card + (Bt q).card + (Bt s3).card + (Bt s4).card ≥ 17 → False := by
      intro p q hp hq hpq hp3 hp4 hq3 hq4 hNtq hsum17
      have hbp6 : (Bt p).card ≤ 6 := (Finset.card_le_card (hBt p)).trans hB6.le
      obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
      have hq3_4 := hco_le4 q hq s3 hs3S hq3 ⟨u0, hu0, hNtq.symm ▸ hu0, hNts3.symm ▸ hu0⟩
      have hq4_4 := hco_le4 q hq s4 hs4S hq4 ⟨u0, hu0, hNtq.symm ▸ hu0, hNts4.symm ▸ hu0⟩
      have h34_4 := hco_le4 s3 hs3S s4 hs4S h34 ⟨u0, hu0, hNts3.symm ▸ hu0, hNts4.symm ▸ hu0⟩
      have hbq4 : (Bt q).card ≤ 4 := (Finset.card_le_card Finset.subset_union_left).trans hq3_4
      -- Among `q, s3, s4`, sum ≥ 11 and each ≤ 4, so at least one has card = 4!
      have hkill_t : ∀ t0 t1 t2 : X, t0 ∈ S → t1 ∈ S → t2 ∈ S →
          t0 ≠ t1 → t0 ≠ t2 → t1 ≠ t2 → t0 ≠ p → t1 ≠ p → t2 ≠ p →
          4 ≤ (Bt t0).card → (Bt t1 ∪ Bt t0).card ≤ 4 → (Bt t2 ∪ Bt t0).card ≤ 4 → False := by
        intro t0 t1 t2 ht0 ht1 ht2 h01 h02 h12' h0p h1p h2p h4 hu1 hu2
        have hsub1 : Bt t1 ⊆ Bt t0 := k4w_sub_of_union_le (by omega)
        have hsub2 : Bt t2 ⊆ Bt t0 := k4w_sub_of_union_le (by omega)
        have hdiff_pos : 0 < (B \ Bt t0).card := by
          rw [Finset.card_sdiff_of_subset (hBt t0)]
          have ht0_le4 : (Bt t0).card ≤ 4 := (Finset.card_le_card Finset.subset_union_right).trans hu1
          omega
        obtain ⟨b, hb⟩ := Finset.card_pos.mp hdiff_pos
        obtain ⟨hbB, hbnot⟩ := Finset.mem_sdiff.mp hb
        have hfil_sub : T.filter (fun t => b ∈ Bt t) ⊆ {p, z} := by
          intro t ht
          obtain ⟨htT, hbt⟩ := Finset.mem_filter.mp ht
          by_cases htz : t = z
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr htz)
          · by_cases htp : t = p
            · rw [htp]; exact Finset.mem_insert_self _ _
            · exfalso
              have htS : t ∈ S := Finset.mem_erase.mpr ⟨htz, htT⟩
              have hS_eq : S = {p, t0, t1, t2} := by
                apply Finset.eq_of_subset_of_card_le
                · intro x hx
                  by_cases h1 : x = p; simp [h1]
                  by_cases h2 : x = t0; simp [h2]
                  by_cases h3' : x = t1; simp [h3']
                  by_cases h4' : x = t2; simp [h4']
                  exfalso
                  have hsub5 : ({p, t0, t1, t2, x} : Finset X) ⊆ S := by
                    intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                    rcases hy with rfl | rfl | rfl | rfl | rfl <;> assumption
                  have h5 := Finset.card_le_card hsub5
                  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                      Finset.card_singleton] at h5
                  · omega
                  · simp [Ne.symm h4']
                  · simp [h12', Ne.symm h3']
                  · simp [h01, h02, Ne.symm h2]
                  · simp [Ne.symm h0p, Ne.symm h1p, Ne.symm h2p, Ne.symm h1]
                · rw [hS4, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                      Finset.card_insert_of_notMem, Finset.card_singleton]
                  · simp [h12']
                  · simp [h01, h02]
                  · simp [Ne.symm h0p, Ne.symm h1p, Ne.symm h2p]
              rw [hS_eq] at htS
              simp only [Finset.mem_insert, Finset.mem_singleton] at htS
              rcases htS with rfl | rfl | rfl | rfl
              · exact htp rfl
              · exact hbnot hbt
              · exact hbnot (hsub1 hbt)
              · exact hbnot (hsub2 hbt)
        have h1 := Finset.card_le_card hfil_sub
        have h2 := Finset.card_le_two (a := p) (b := z)
        have h3' := hH2b b hbB; have h4' := hRb b hbB; omega
      by_cases hq4' : 4 ≤ (Bt q).card
      · exact hkill_t q s3 s4 hq hs3S hs4S hq3 hq4 h34 hpq.symm hp3.symm hp4.symm hq4'
          (by rw [Finset.union_comm]; exact hq3_4) (by rw [Finset.union_comm]; exact hq4_4)
      · by_cases hs3_4 : 4 ≤ (Bt s3).card
        · exact hkill_t s3 q s4 hs3S hq hs4S hq3.symm h34 hq4 hp3.symm hpq.symm hp4.symm hs3_4
            hq3_4 (by rw [Finset.union_comm]; exact h34_4)
        · omega
    have h1nt := k4w_nt_add_a U Nt hNt s1
    have h2nt := k4w_nt_add_a U Nt hNt s2
    by_cases ha1_2 : (U.filter (fun u => u ∉ Nt s1)).card = 2
    · have ha2_0 : (U.filter (fun u => u ∉ Nt s2)).card = 0 := by omega
      have hNt2 : Nt s2 = U := Finset.eq_of_subset_of_card_le (hNt s2) (by omega)
      exact hbad_zero s1 s2 hs1 hs2 h12 hs3_ne1.symm hs4_ne1.symm hs3_ne2.symm hs4_ne2.symm hNt2 (by omega)
    · by_cases ha2_2 : (U.filter (fun u => u ∉ Nt s2)).card = 2
      · have ha1_0 : (U.filter (fun u => u ∉ Nt s1)).card = 0 := by omega
        have hNt1 : Nt s1 = U := Finset.eq_of_subset_of_card_le (hNt s1) (by omega)
        exact hbad_zero s2 s1 hs2 hs1 h12.symm hs3_ne2.symm hs4_ne2.symm hs3_ne1.symm hs4_ne1.symm hNt1 (by omega)
      · have h1le4 := hNt_pos_le4 s1 hs1 hs3_ne1.symm (Finset.card_pos.mp (by omega))
        have h2le4 := hNt_pos_le4 s2 hs2 hs3_ne2.symm (Finset.card_pos.mp (by omega))
        omega

/-- **`r = 3` case of `S4W38K4CountW`** (uses `(H4w)` alone). -/
theorem s4w38_k4w_r3 (T U B : Finset X) (z : X) (Nt Bt R : X → Finset X)
    (hT : T.card = 5) (hz : z ∈ T) (hU : U.card = 3) (hUB : U.card + B.card = 8)
    (hNt : ∀ t, Nt t ⊆ U) (hBt : ∀ t, Bt t ⊆ B)
    (hH1 : ∀ u ∈ U, 4 ≤ (T.filter (fun t => u ∈ Nt t)).card)
    (hH2b : ∀ b ∈ B, 4 ≤ (T.filter (fun t => b ∈ Bt t)).card + (R b).card)
    (h3 : (Nt z).card + (Bt z).card ≤ 3)
    (hRb : ∀ b ∈ B, (R b).card ≤ 2)
    (hRtot : ∑ b ∈ B, (R b).card ≤ 8)
    (hH4w : ∀ u ∈ U, ∀ s ∈ T, ∀ s' ∈ T, s ≠ z → s' ≠ z → s ≠ s' →
      u ∈ Nt s → u ∈ Nt s' → (Nt s ∪ Nt s').card + (Bt s ∪ Bt s').card ≤ 6) : False := by
  let S : Finset X := T.erase z
  have hS4 : S.card = 4 := by rw [Finset.card_erase_of_mem hz, hT]
  have hB5 : B.card = 5 := by omega
  have hsum_a : ∑ t ∈ T, (U.filter (fun u => u ∉ Nt t)).card ≤ 3 := by
    have := k4w_sum_a_le T U Nt hT hH1; omega
  have hsum_bt : 12 ≤ ∑ t ∈ T, (Bt t).card := by
    have := k4w_sum_bt_ge T B Bt R hBt hH2b; omega
  have haz_def := k4w_nt_add_a U Nt hNt z
  have hbz_le : (Bt z).card ≤ (U.filter (fun u => u ∉ Nt z)).card := by omega
  have hco_le3 : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → (∃ u ∈ U, u ∈ Nt s ∧ u ∈ Nt s') →
      (Bt s ∪ Bt s').card ≤ 3 := by
    intro s hs s' hs' hne ⟨u, hu, hus, hus'⟩
    have hsT := (Finset.mem_erase.mp hs).2; have hsz := (Finset.mem_erase.mp hs).1
    have hs'T := (Finset.mem_erase.mp hs').2; have hs'z := (Finset.mem_erase.mp hs').1
    have hun := k4w_union_Nt T U Nt hT hNt hH1 hsT hs'T hne
    have h4 := hH4w u hu s hsT s' hs'T hsz hs'z hne hus hus'
    omega
  by_cases hall : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → ∃ u ∈ U, u ∈ Nt s ∧ u ∈ Nt s'
  · by_cases hex3 : ∃ s0 ∈ S, 3 ≤ (Bt s0).card
    · obtain ⟨s0, hs0, h3'⟩ := hex3
      have hsub_all : ∀ s ∈ S, Bt s ⊆ Bt s0 := by
        intro s hs
        by_cases heq : s = s0
        · rw [heq]
        · have hu := hco_le3 s hs s0 hs0 heq (hall s hs s0 hs0 heq)
          exact k4w_sub_of_union_le (by omega)
      have hdiff_pos : 0 < (B \ Bt s0).card := by
        rw [Finset.card_sdiff_of_subset (hBt s0)]
        have hs0_le3 : (Bt s0).card ≤ 3 := by
          obtain ⟨s', hs'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hs0, hS4]; omega : 0 < (S.erase s0).card)
          exact (Finset.card_le_card Finset.subset_union_left).trans
            (hco_le3 s0 hs0 s' (Finset.mem_erase.mp hs').2 (Finset.mem_erase.mp hs').1.symm
              (hall s0 hs0 s' (Finset.mem_erase.mp hs').2 (Finset.mem_erase.mp hs').1.symm))
        omega
      obtain ⟨b, hb⟩ := Finset.card_pos.mp hdiff_pos
      obtain ⟨hbB, hbnot⟩ := Finset.mem_sdiff.mp hb
      have hfil_sub : T.filter (fun t => b ∈ Bt t) ⊆ {z} := by
        intro t ht
        obtain ⟨htT, hbt⟩ := Finset.mem_filter.mp ht
        by_cases htz : t = z
        · exact Finset.mem_singleton.mpr htz
        · exact absurd (hsub_all t (Finset.mem_erase.mpr ⟨htz, htT⟩) hbt) hbnot
      have h1 := Finset.card_le_card hfil_sub
      rw [Finset.card_singleton] at h1
      have h2 := hH2b b hbB; have h3'' := hRb b hbB; omega
    · push Not at hex3
      have hSsum : ∑ s ∈ S, (Bt s).card ≤ 8 :=
        calc ∑ s ∈ S, (Bt s).card ≤ ∑ _s ∈ S, 2 := Finset.sum_le_sum fun s hs => by have := hex3 s hs; omega
          _ = 8 := by rw [Finset.sum_const, hS4]; simp
      have haz_le3 : (U.filter (fun u => u ∉ Nt z)).card ≤ 3 := by
        have := Finset.single_le_sum (f := fun t => (U.filter (fun u => u ∉ Nt t)).card)
          (fun _ _ => Nat.zero_le _) hz; omega
      rw [← Finset.add_sum_erase T (fun t => (Bt t).card) hz] at hsum_bt
      change 12 ≤ (Bt z).card + ∑ s ∈ S, (Bt s).card at hsum_bt; omega
  · push Not at hall
    obtain ⟨s1, hs1, s2, hs2, h12, hno12⟩ := hall
    have ha12 : 3 ≤ (U.filter (fun u => u ∉ Nt s1)).card + (U.filter (fun u => u ∉ Nt s2)).card := by
      have := k4w_nonco_sum_a U Nt hno12; omega
    have hTsplit : ∑ t ∈ T, (U.filter (fun u => u ∉ Nt t)).card =
        (U.filter (fun u => u ∉ Nt s1)).card + (U.filter (fun u => u ∉ Nt s2)).card +
        ∑ t ∈ (T.erase s1).erase s2, (U.filter (fun u => u ∉ Nt t)).card := by
      rw [← Finset.add_sum_erase T _ (Finset.mem_erase.mp hs1).2,
          ← Finset.add_sum_erase (T.erase s1) _ (Finset.mem_erase.mpr ⟨h12.symm, (Finset.mem_erase.mp hs2).2⟩)]
      ring
    have hrest0 : ∀ t ∈ (T.erase s1).erase s2, (U.filter (fun u => u ∉ Nt t)).card = 0 := by
      intro t ht
      have hsum0 : ∑ x ∈ (T.erase s1).erase s2, (U.filter (fun u => u ∉ Nt x)).card = 0 := by omega
      exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) ht).trans hsum0.le)
    have hz_in : z ∈ (T.erase s1).erase s2 :=
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hs2).1.symm,
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hs1).1.symm, hz⟩⟩
    have haz0 : (U.filter (fun u => u ∉ Nt z)).card = 0 := hrest0 z hz_in
    have hbz0 : (Bt z).card = 0 := by omega
    have hBtz_empty : Bt z = ∅ := Finset.card_eq_zero.mp hbz0
    have hSsum12 : 12 ≤ ∑ s ∈ S, (Bt s).card := by
      rw [← Finset.add_sum_erase T (fun t => (Bt t).card) hz] at hsum_bt
      change 12 ≤ (Bt z).card + ∑ s ∈ S, (Bt s).card at hsum_bt; omega
    have hSrem : ((S.erase s1).erase s2).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, hs2⟩),
          Finset.card_erase_of_mem hs1, hS4]
    obtain ⟨s3, s4, h34, hSrem_eq⟩ := Finset.card_eq_two.mp hSrem
    have hs3m : s3 ∈ (S.erase s1).erase s2 := hSrem_eq ▸ Finset.mem_insert_self _ _
    have hs4m : s4 ∈ (S.erase s1).erase s2 := hSrem_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hs3S : s3 ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hs3m).2).2
    have hs4S : s4 ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hs4m).2).2
    have hs3_ne1 : s3 ≠ s1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hs3m).2).1
    have hs3_ne2 : s3 ≠ s2 := (Finset.mem_erase.mp hs3m).1
    have hs4_ne1 : s4 ≠ s1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hs4m).2).1
    have hs4_ne2 : s4 ≠ s2 := (Finset.mem_erase.mp hs4m).1
    have hNt_full : ∀ t ∈ (T.erase s1).erase s2, Nt t = U := fun t ht => by
      have ha0 := hrest0 t ht
      have hcard := k4w_nt_add_a U Nt hNt t
      exact Finset.eq_of_subset_of_card_le (hNt t) (by omega)
    have hNts3 : Nt s3 = U := hNt_full s3 (Finset.mem_erase.mpr ⟨hs3_ne2, Finset.mem_erase.mpr ⟨hs3_ne1, (Finset.mem_erase.mp hs3S).2⟩⟩)
    have hNts4 : Nt s4 = U := hNt_full s4 (Finset.mem_erase.mpr ⟨hs4_ne2, Finset.mem_erase.mpr ⟨hs4_ne1, (Finset.mem_erase.mp hs4S).2⟩⟩)
    have hSsum_eq : ∑ s ∈ S, (Bt s).card = (Bt s1).card + (Bt s2).card + (Bt s3).card + (Bt s4).card := by
      rw [← Finset.add_sum_erase S _ hs1,
          ← Finset.add_sum_erase (S.erase s1) _ (Finset.mem_erase.mpr ⟨h12.symm, hs2⟩),
          hSrem_eq, Finset.sum_pair h34]; ring
    have hkill_triple : ∀ p t0 t1 t2 : X, p ∈ S → t0 ∈ S → t1 ∈ S → t2 ∈ S →
        t0 ≠ t1 → t0 ≠ t2 → t1 ≠ t2 → t0 ≠ p → t1 ≠ p → t2 ≠ p →
        (Bt t0).card ≤ 3 → Bt t1 ⊆ Bt t0 → Bt t2 ⊆ Bt t0 → False := by
      intro p t0 t1 t2 hp ht0 ht1 ht2 h01 h02 h12' h0p h1p h2p h3t hsub1 hsub2
      have hdiff_pos : 0 < (B \ Bt t0).card := by
        rw [Finset.card_sdiff_of_subset (hBt t0)]; omega
      obtain ⟨b, hb⟩ := Finset.card_pos.mp hdiff_pos
      obtain ⟨hbB, hbnot⟩ := Finset.mem_sdiff.mp hb
      have hfil_sub : T.filter (fun t => b ∈ Bt t) ⊆ {p} := by
        intro t ht
        obtain ⟨htT, hbt⟩ := Finset.mem_filter.mp ht
        by_cases htz : t = z
        · rw [htz, hBtz_empty] at hbt; exact absurd hbt (Finset.notMem_empty b)
        · by_cases htp : t = p
          · exact Finset.mem_singleton.mpr htp
          · exfalso
            have htS : t ∈ S := Finset.mem_erase.mpr ⟨htz, htT⟩
            have hS_eq : S = {p, t0, t1, t2} := by
              apply Finset.eq_of_subset_of_card_le
              · intro x hx
                by_cases h1 : x = p; simp [h1]
                by_cases h2 : x = t0; simp [h2]
                by_cases h3'' : x = t1; simp [h3'']
                by_cases h4' : x = t2; simp [h4']
                exfalso
                have hsub5 : ({p, t0, t1, t2, x} : Finset X) ⊆ S := by
                  intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                  rcases hy with rfl | rfl | rfl | rfl | rfl <;> assumption
                have h5 := Finset.card_le_card hsub5
                rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                    Finset.card_singleton] at h5
                · omega
                · simp [Ne.symm h4']
                · simp [h12', Ne.symm h3'']
                · simp [h01, h02, Ne.symm h2]
                · simp [Ne.symm h0p, Ne.symm h1p, Ne.symm h2p, Ne.symm h1]
              · rw [hS4, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                    Finset.card_insert_of_notMem, Finset.card_singleton]
                · simp [h12']
                · simp [h01, h02]
                · simp [Ne.symm h0p, Ne.symm h1p, Ne.symm h2p]
            rw [hS_eq] at htS
            simp only [Finset.mem_insert, Finset.mem_singleton] at htS
            rcases htS with rfl | rfl | rfl | rfl
            · exact htp rfl
            · exact hbnot hbt
            · exact hbnot (hsub1 hbt)
            · exact hbnot (hsub2 hbt)
      have h1 := Finset.card_le_card hfil_sub
      rw [Finset.card_singleton] at h1
      have h2 := hH2b b hbB; have h3'' := hRb b hbB; omega
    have hbad_zero : ∀ p q : X, p ∈ S → q ∈ S → p ≠ q → p ≠ s3 → p ≠ s4 → q ≠ s3 → q ≠ s4 →
        Nt q = U → (Bt p).card + (Bt q).card + (Bt s3).card + (Bt s4).card ≥ 12 → False := by
      intro p q hp hq hpq hp3 hp4 hq3 hq4 hNtq hsum12
      have hbp5 : (Bt p).card ≤ 5 := (Finset.card_le_card (hBt p)).trans hB5.le
      obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
      have hq3_3 := hco_le3 q hq s3 hs3S hq3 ⟨u0, hu0, hNtq.symm ▸ hu0, hNts3.symm ▸ hu0⟩
      have hq4_3 := hco_le3 q hq s4 hs4S hq4 ⟨u0, hu0, hNtq.symm ▸ hu0, hNts4.symm ▸ hu0⟩
      have h34_3 := hco_le3 s3 hs3S s4 hs4S h34 ⟨u0, hu0, hNts3.symm ▸ hu0, hNts4.symm ▸ hu0⟩
      have hbq3 : (Bt q).card ≤ 3 := (Finset.card_le_card Finset.subset_union_left).trans hq3_3
      have hb3_3 : (Bt s3).card ≤ 3 := (Finset.card_le_card Finset.subset_union_right).trans hq3_3
      have hb4_3 : (Bt s4).card ≤ 3 := (Finset.card_le_card Finset.subset_union_right).trans hq4_3
      by_cases hq3' : 3 ≤ (Bt q).card
      · exact hkill_triple p q s3 s4 hp hq hs3S hs4S hq3 hq4 h34 hpq.symm hp3.symm hp4.symm hbq3
          (k4w_sub_of_union_le_left (by omega)) (k4w_sub_of_union_le_left (by omega))
      · by_cases hs3_3' : 3 ≤ (Bt s3).card
        · exact hkill_triple p s3 q s4 hp hs3S hq hs4S hq3.symm h34 hq4 hp3.symm hpq.symm hp4.symm hb3_3
            (k4w_sub_of_union_le (by omega)) (k4w_sub_of_union_le_left (by omega))
        · by_cases hs4_3' : 3 ≤ (Bt s4).card
          · exact hkill_triple p s4 q s3 hp hs4S hq hs3S hq4.symm h34.symm hq3 hp4.symm hpq.symm hp3.symm hb4_3
              (k4w_sub_of_union_le (by omega)) (k4w_sub_of_union_le (by omega))
          · omega
    have h1nt := k4w_nt_add_a U Nt hNt s1
    have h2nt := k4w_nt_add_a U Nt hNt s2
    by_cases ha1_3 : (U.filter (fun u => u ∉ Nt s1)).card = 3
    · have ha2_0 : (U.filter (fun u => u ∉ Nt s2)).card = 0 := by omega
      have hNt2 : Nt s2 = U := Finset.eq_of_subset_of_card_le (hNt s2) (by omega)
      exact hbad_zero s1 s2 hs1 hs2 h12 hs3_ne1.symm hs4_ne1.symm hs3_ne2.symm hs4_ne2.symm hNt2 (by omega)
    · by_cases ha2_3 : (U.filter (fun u => u ∉ Nt s2)).card = 3
      · have ha1_0 : (U.filter (fun u => u ∉ Nt s1)).card = 0 := by omega
        have hNt1 : Nt s1 = U := Finset.eq_of_subset_of_card_le (hNt s1) (by omega)
        exact hbad_zero s2 s1 hs2 hs1 h12.symm hs3_ne2.symm hs4_ne2.symm hs3_ne1.symm hs4_ne1.symm hNt1 (by omega)
      · -- Both `Nt s1` and `Nt s2` are nonempty, so every `s ∈ S` co-occurs with `s3`!
        obtain ⟨u1, hu1⟩ := Finset.card_pos.mp (by omega : 0 < (Nt s1).card)
        obtain ⟨u2, hu2⟩ := Finset.card_pos.mp (by omega : 0 < (Nt s2).card)
        obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
        have h13 := hco_le3 s1 hs1 s3 hs3S hs3_ne1.symm ⟨u1, hNt s1 hu1, hu1, hNts3.symm ▸ hNt s1 hu1⟩
        have h23 := hco_le3 s2 hs2 s3 hs3S hs3_ne2.symm ⟨u2, hNt s2 hu2, hu2, hNts3.symm ▸ hNt s2 hu2⟩
        have h43 := hco_le3 s4 hs4S s3 hs3S h34.symm ⟨u0, hu0, hNts4.symm ▸ hu0, hNts3.symm ▸ hu0⟩
        have hb1 : (Bt s1).card ≤ 3 := (Finset.card_le_card Finset.subset_union_left).trans h13
        have hb2 : (Bt s2).card ≤ 3 := (Finset.card_le_card Finset.subset_union_left).trans h23
        have hb3 : (Bt s3).card ≤ 3 := (Finset.card_le_card Finset.subset_union_right).trans h13
        have hb4 : (Bt s4).card ≤ 3 := (Finset.card_le_card Finset.subset_union_left).trans h43
        have hb3_eq : (Bt s3).card = 3 := by omega
        exact hkill_triple s1 s3 s2 s4 hs1 hs3S hs2 hs4S hs3_ne2 h34 hs4_ne2.symm hs3_ne1 h12.symm hs4_ne1
          hb3 (k4w_sub_of_union_le (by omega)) (k4w_sub_of_union_le (by omega))

omit [Fintype X] in
/-- **`r = 4` case of `S4W38K4CountW`** (uses `(H4w)` + `(H5w)`). -/
theorem s4w38_k4w_r4 (T U B : Finset X) (z : X) (Nt Bt R : X → Finset X)
    (hT : T.card = 5) (hz : z ∈ T) (hU : U.card = 4) (hUB : U.card + B.card = 8)
    (hNt : ∀ t, Nt t ⊆ U) (hBt : ∀ t, Bt t ⊆ B)
    (hRB : ∀ b, R b ⊆ B) (hsym : ∀ a b, b ∈ R a → a ∈ R b) (hirr : ∀ b, b ∉ R b)
    (hH1 : ∀ u ∈ U, 4 ≤ (T.filter (fun t => u ∈ Nt t)).card)
    (hH2b : ∀ b ∈ B, 4 ≤ (T.filter (fun t => b ∈ Bt t)).card + (R b).card)
    (h3 : (Nt z).card + (Bt z).card ≤ 3)
    (hRb : ∀ b ∈ B, (R b).card ≤ 3)
    (hRtot : ∑ b ∈ B, (R b).card ≤ 12)
    (hH4w : ∀ u ∈ U, ∀ s ∈ T, ∀ s' ∈ T, s ≠ z → s' ≠ z → s ≠ s' →
      u ∈ Nt s → u ∈ Nt s' → (Nt s ∪ Nt s').card + (Bt s ∪ Bt s').card ≤ 6)
    (hH5w : ∀ s ∈ T, ∀ u ∈ U, ∀ b ∈ B, s ≠ z → u ∈ Nt s → b ∈ Bt s →
      (Nt s).card + (Bt s ∪ R b).card ≤ 6) : False := by
  let S : Finset X := T.erase z
  have hS4 : S.card = 4 := by rw [Finset.card_erase_of_mem hz, hT]
  have hB4 : B.card = 4 := by omega
  have hsum_a : ∑ t ∈ T, (U.filter (fun u => u ∉ Nt t)).card ≤ 4 := by
    have := k4w_sum_a_le T U Nt hT hH1; omega
  have hsum_btR : 16 ≤ (∑ t ∈ T, (Bt t).card) + (∑ b ∈ B, (R b).card) := by
    have := k4w_sum_bt_ge T B Bt R hBt hH2b; omega
  have haz_def := k4w_nt_add_a U Nt hNt z
  have hbz_lt_az : (Bt z).card + 1 ≤ (U.filter (fun u => u ∉ Nt z)).card := by omega
  have hsum_a_split : (U.filter (fun u => u ∉ Nt z)).card +
      ∑ s ∈ S, (U.filter (fun u => u ∉ Nt s)).card ≤ 4 := by
    dsimp only [S]
    rw [Finset.add_sum_erase T (fun t => (U.filter (fun u => u ∉ Nt t)).card) hz]
    exact hsum_a
  -- Every pair in `S` co-occurs (else `∑_{s ∈ S} a s ≥ 4`, impossible since `a z ≥ 1`).
  have hall_co : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → ∃ u ∈ U, u ∈ Nt s ∧ u ∈ Nt s' := by
    intro s hs s' hs' hne
    by_contra hno; push Not at hno
    have h4a : 4 ≤ (U.filter (fun u => u ∉ Nt s)).card + (U.filter (fun u => u ∉ Nt s')).card := by
      have := k4w_nonco_sum_a U Nt hno; omega
    have hle : (U.filter (fun u => u ∉ Nt s)).card + (U.filter (fun u => u ∉ Nt s')).card ≤
        ∑ x ∈ S, (U.filter (fun u => u ∉ Nt x)).card := by
      rw [← Finset.add_sum_erase S _ hs]
      have := Finset.single_le_sum (f := fun x => (U.filter (fun u => u ∉ Nt x)).card)
        (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hne.symm, hs'⟩)
      omega
    omega
  have hco_le2 : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → (Bt s ∪ Bt s').card ≤ 2 := by
    intro s hs s' hs' hne
    obtain ⟨u, hu, hus, hus'⟩ := hall_co s hs s' hs' hne
    have hsT := (Finset.mem_erase.mp hs).2; have hsz := (Finset.mem_erase.mp hs).1
    have hs'T := (Finset.mem_erase.mp hs').2; have hs'z := (Finset.mem_erase.mp hs').1
    have hun := k4w_union_Nt T U Nt hT hNt hH1 hsT hs'T hne
    have h4 := hH4w u hu s hsT s' hs'T hsz hs'z hne hus hus'
    omega
  have hbt_le2 : ∀ s ∈ S, (Bt s).card ≤ 2 := by
    intro s hs
    obtain ⟨s', hs'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hs, hS4]; omega : 0 < (S.erase s).card)
    exact (Finset.card_le_card Finset.subset_union_left).trans
      (hco_le2 s hs s' (Finset.mem_erase.mp hs').2 (Finset.mem_erase.mp hs').1.symm)
  -- Helper: if `a s = 0` and `b ∈ Bt s`, then `(R b).card ≤ 1` (by `(H5w)` and `b ∉ R b`).
  have ha0_Rle1 : ∀ s ∈ S, (U.filter (fun u => u ∉ Nt s)).card = 0 →
      ∀ b ∈ Bt s, (R b).card ≤ 1 := by
    intro s hs has0 b hb
    have hnt4 : (Nt s).card = 4 := by have := k4w_nt_add_a U Nt hNt s; omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (Nt s).card)
    have h5 := hH5w s (Finset.mem_erase.mp hs).2 u (hNt s hu) b (hBt s hb) (Finset.mem_erase.mp hs).1 hu hb
    have hsub : insert b (R b) ⊆ Bt s ∪ R b :=
      Finset.insert_subset (Finset.mem_union_left _ hb) Finset.subset_union_right
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (hirr b)] at h1; omega
  by_cases hex2 : ∃ s0 ∈ S, (Bt s0).card = 2
  · -- Subcase A: some `s0 ∈ S` has `(Bt s0).card = 2`.
    obtain ⟨s0, hs0, h2⟩ := hex2
    have hsub_all : ∀ s ∈ S, Bt s ⊆ Bt s0 := by
      intro s hs
      by_cases heq : s = s0
      · rw [heq]
      · have hu := hco_le2 s hs s0 hs0 heq
        exact k4w_sub_of_union_le (by omega)
    -- Every `b' ∈ B \ Bt s0` (size 2) is in `Bt z` and has `|R b'| = 3` (adjacent to all of `B \ {b'}`).
    have hdiff_card : (B \ Bt s0).card = 2 := by
      rw [Finset.card_sdiff_of_subset (hBt s0), hB4, h2]
    have hdiff_in_z : ∀ b' ∈ B \ Bt s0, b' ∈ Bt z ∧ (R b').card = 3 := by
      intro b' hb'
      obtain ⟨hb'B, hb'not⟩ := Finset.mem_sdiff.mp hb'
      have hfil_sub : T.filter (fun t => b' ∈ Bt t) ⊆ {z} := by
        intro t ht
        obtain ⟨htT, hbt⟩ := Finset.mem_filter.mp ht
        by_cases htz : t = z
        · exact Finset.mem_singleton.mpr htz
        · exact absurd (hsub_all t (Finset.mem_erase.mpr ⟨htz, htT⟩) hbt) hb'not
      have h1 := Finset.card_le_card hfil_sub
      rw [Finset.card_singleton] at h1
      have h2' := hH2b b' hb'B; have h3' := hRb b' hb'B
      have hpos : (T.filter (fun t => b' ∈ Bt t)).card = 1 := by omega
      have heq : T.filter (fun t => b' ∈ Bt t) = {z} :=
        Finset.eq_of_subset_of_card_le hfil_sub (by rw [Finset.card_singleton]; omega)
      have hz_in' : z ∈ T.filter (fun t => b' ∈ Bt t) := by rw [heq]; simp
      exact ⟨(Finset.mem_filter.mp hz_in').2, by omega⟩
    -- Hence EVERY `b ∈ Bt s0` is in `R b'` for both `b' ∈ B \ Bt s0`, so `2 ≤ (R b).card`!
    have hR_ge2_s0 : ∀ b ∈ Bt s0, 2 ≤ (R b).card := by
      intro b hb
      have hsub : B \ Bt s0 ⊆ R b := by
        intro b' hb'
        obtain ⟨hb'B, hb'not⟩ := Finset.mem_sdiff.mp hb'
        have hR3 := (hdiff_in_z b' hb').2
        have hsub' : R b' ⊆ B.erase b' := fun x hx =>
          Finset.mem_erase.mpr ⟨fun hxe => hirr b' (hxe ▸ hx), hRB b' hx⟩
        have heq : R b' = B.erase b' :=
          Finset.eq_of_subset_of_card_le hsub' (by rw [Finset.card_erase_of_mem hb'B, hB4]; omega)
        have hbb' : b ≠ b' := fun h => hb'not (h ▸ hb)
        have hbm : b ∈ R b' := by rw [heq]; exact Finset.mem_erase.mpr ⟨hbb', hBt s0 hb⟩
        exact hsym b' b hbm
      have := Finset.card_le_card hsub; omega
    -- Since `B \ Bt s0 ⊆ Bt z`, `2 ≤ (Bt z).card`, so `3 ≤ a z`, hence `∑_{s ∈ S} a s ≤ 1`!
    have hdiff_sub_z : B \ Bt s0 ⊆ Bt z := fun b' hb' => (hdiff_in_z b' hb').1
    have hbz_ge2 : 2 ≤ (Bt z).card := by have := Finset.card_le_card hdiff_sub_z; omega
    have has0_pos : 1 ≤ (U.filter (fun u => u ∉ Nt s0)).card := by
      by_contra h0; push Not at h0
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (Bt s0).card)
      have := ha0_Rle1 s0 hs0 (by omega) b hb
      have := hR_ge2_s0 b hb; omega
    have hsum_S_le1 : ∑ s ∈ S, (U.filter (fun u => u ∉ Nt s)).card ≤ 1 := by omega
    have has0_le : (U.filter (fun u => u ∉ Nt s0)).card ≤ ∑ s ∈ S, (U.filter (fun u => u ∉ Nt s)).card :=
      Finset.single_le_sum (f := fun s => (U.filter (fun u => u ∉ Nt s)).card) (fun _ _ => Nat.zero_le _) hs0
    have has0_eq1 : (U.filter (fun u => u ∉ Nt s0)).card = 1 := by omega
    have haz_eq3 : (U.filter (fun u => u ∉ Nt z)).card = 3 := by omega
    have hbz_eq2 : (Bt z).card = 2 := by omega
    have hBtz_eq : Bt z = B \ Bt s0 :=
      (Finset.eq_of_subset_of_card_le hdiff_sub_z (by rw [hbz_eq2, hdiff_card])).symm
    -- Every `s ∈ S.erase s0` has `a s = 0`, hence `Bt s = ∅`!
    have hother_empty : ∀ s ∈ S.erase s0, Bt s = ∅ := by
      intro s hs
      have has0' : (U.filter (fun u => u ∉ Nt s)).card = 0 := by
        rw [← Finset.add_sum_erase S _ hs0] at hsum_S_le1
        have hle := Finset.single_le_sum (f := fun x => (U.filter (fun u => u ∉ Nt x)).card)
          (fun _ _ => Nat.zero_le _) hs
        omega
      by_contra hne
      obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have := ha0_Rle1 s (Finset.mem_erase.mp hs).2 has0' b hb
      have := hR_ge2_s0 b (hsub_all s (Finset.mem_erase.mp hs).2 hb)
      omega
    -- Pick `b ∈ Bt s0`: `b ∉ Bt z` and `b ∉ Bt s` for `s ≠ s0`, so `n(b) ≤ 1`, hence `|R b| = 3`!
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (Bt s0).card)
    have hfil_sub : T.filter (fun t => b ∈ Bt t) ⊆ {s0} := by
      intro t ht
      obtain ⟨htT, hbt⟩ := Finset.mem_filter.mp ht
      by_cases htz : t = z
      · rw [htz, hBtz_eq] at hbt; exact absurd hb (Finset.mem_sdiff.mp hbt).2
      · by_cases hts0 : t = s0
        · exact Finset.mem_singleton.mpr hts0
        · rw [hother_empty t (Finset.mem_erase.mpr ⟨hts0, Finset.mem_erase.mpr ⟨htz, htT⟩⟩)] at hbt
          exact absurd hbt (Finset.notMem_empty b)
    have h1 := Finset.card_le_card hfil_sub
    rw [Finset.card_singleton] at h1
    have hRb3 : 3 ≤ (R b).card := by have := hH2b b (hBt s0 hb); omega
    -- Apply `(H5w)` to `s0` (`|Nt s0| = 3`, `b ∈ Bt s0`, `b ∉ R b`, `|R b| ≥ 3`) ⇒ `3 + 4 ≤ 6`, contradiction!
    have hnts0 : (Nt s0).card = 3 := by have := k4w_nt_add_a U Nt hNt s0; omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (Nt s0).card)
    have h5 := hH5w s0 (Finset.mem_erase.mp hs0).2 u (hNt s0 hu) b (hBt s0 hb) (Finset.mem_erase.mp hs0).1 hu hb
    have hsub : insert b (R b) ⊆ Bt s0 ∪ R b :=
      Finset.insert_subset (Finset.mem_union_left _ hb) Finset.subset_union_right
    have hcard_u := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (hirr b)] at hcard_u; omega
  · -- Subcase B: every `s ∈ S` has `(Bt s).card ≤ 1`!
    push Not at hex2
    have hbt_le1 : ∀ s ∈ S, (Bt s).card ≤ 1 := fun s hs => by
      have := hbt_le2 s hs; have := hex2 s hs; omega
    have hSsum_le4 : ∑ s ∈ S, (Bt s).card ≤ 4 :=
      calc ∑ s ∈ S, (Bt s).card ≤ ∑ _s ∈ S, 1 := Finset.sum_le_sum hbt_le1
        _ = 4 := by rw [Finset.sum_const, hS4]; simp
    have hbz_le3 : (Bt z).card ≤ 3 := by omega
    have hRsum_ge9 : 9 ≤ ∑ b ∈ B, (R b).card := by
      rw [← Finset.add_sum_erase T (fun t => (Bt t).card) hz] at hsum_btR
      change 16 ≤ (Bt z).card + (∑ s ∈ S, (Bt s).card) + ∑ b ∈ B, (R b).card at hsum_btR
      omega
    have hR_ge2 : ∀ b ∈ B, 2 ≤ (R b).card := k4w_R_deg_ge2 B R hB4 hRB hsym hirr hRsum_ge9
    -- Hence `a s = 0 → Bt s = ∅`, so `(Bt s).card ≤ a s` for all `s ∈ S`!
    have hbt_le_a : ∀ s ∈ S, (Bt s).card ≤ (U.filter (fun u => u ∉ Nt s)).card := by
      intro s hs
      by_cases has0 : (U.filter (fun u => u ∉ Nt s)).card = 0
      · have hemp : Bt s = ∅ := by
          by_contra hne
          obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hne
          have := ha0_Rle1 s hs has0 b hb
          have := hR_ge2 b (hBt s hb); omega
        rw [hemp, Finset.card_empty]; omega
      · have := hbt_le1 s hs; omega
    have hSsum_le_a : ∑ s ∈ S, (Bt s).card ≤ ∑ s ∈ S, (U.filter (fun u => u ∉ Nt s)).card :=
      Finset.sum_le_sum hbt_le_a
    rw [← Finset.add_sum_erase T (fun t => (Bt t).card) hz] at hsum_btR
    change 16 ≤ (Bt z).card + (∑ s ∈ S, (Bt s).card) + ∑ b ∈ B, (R b).card at hsum_btR
    omega

/-- **`S4W38K4CountW X` is PROVED** (dispatches `r ∈ {2, 3, 4}`). -/
theorem s4w38_k4_countW (X : Type*) [Fintype X] [DecidableEq X] : S4W38K4CountW X := by
  intro T U B z Nt Bt R hT hz hU2 hU4 hUB hNt hBt hRB hsym hirr hH1 hH2b h3 hRb hRtot hH4w hH5w
  rcases (by omega : U.card = 2 ∨ U.card = 3 ∨ U.card = 4) with h2 | h3' | h4
  · exact s4w38_k4w_r2 T U B z Nt Bt R hT hz h2 hUB hNt hBt hH1 hH2b h3
      (fun b hb => by have := hRb b hb; omega) (hRtot.1 h2) hH4w
  · exact s4w38_k4w_r3 T U B z Nt Bt R hT hz h3' hUB hNt hBt hH1 hH2b h3
      (fun b hb => by have := hRb b hb; omega) (hRtot.2.1 h3') hH4w
  · exact s4w38_k4w_r4 T U B z Nt Bt R hT hz h4 hUB hNt hBt hRB hsym hirr hH1 hH2b h3
      (fun b hb => by have := hRb b hb; omega) (hRtot.2.2 h4) hH4w hH5w

end CountWHelpers

/-! ## Part 2 — Graph-to-weak-system reduction `S4W38K4CountW V → S4W36Gap V 4` -/

/-- Pure partition arithmetic on `5` excesses `e : Fin 5 → ℕ` summing to `3`:
the zero-count `r` lies in `{2, 3, 4}`, every `e i ≤ r - 1`, and
`∑ i, (e i + 1) * e i ≤ 6 / 8 / 12` according as `r = 2 / 3 / 4`. -/
private lemma k4w_excess_arith (e : Fin 5 → ℕ) (hsum : ∑ i : Fin 5, e i = 3) :
    let r := (Finset.univ.filter (fun i : Fin 5 => e i = 0)).card
    (2 ≤ r ∧ r ≤ 4) ∧
    (∀ i : Fin 5, e i ≤ r - 1) ∧
    ((r = 2 → ∑ i : Fin 5, (e i + 1) * e i ≤ 6) ∧
     (r = 3 → ∑ i : Fin 5, (e i + 1) * e i ≤ 8) ∧
     (r = 4 → ∑ i : Fin 5, (e i + 1) * e i ≤ 12)) := by
  let I0 := Finset.univ.filter (fun i : Fin 5 => e i = 0)
  let I1 := Finset.univ.filter (fun i : Fin 5 => e i ≠ 0)
  have hrm : I0.card + I1.card = 5 := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 5)))
      (p := fun i => e i = 0)
    rw [Finset.card_univ, Fintype.card_fin] at h; exact h
  have hsumI1 : ∑ i ∈ I1, e i = 3 := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin 5)))
      (p := fun i => e i = 0) (f := e)
    have h0 : ∑ i ∈ I0, e i = 0 := Finset.sum_eq_zero fun i hi => (Finset.mem_filter.mp hi).2
    change ∑ i ∈ I0, e i + ∑ i ∈ I1, e i = ∑ i : Fin 5, e i at hsplit
    omega
  have hm_le3 : I1.card ≤ 3 := by
    calc I1.card = ∑ _i ∈ I1, 1 := by simp
      _ ≤ ∑ i ∈ I1, e i := Finset.sum_le_sum fun i hi => by
          have := (Finset.mem_filter.mp hi).2; omega
      _ = 3 := hsumI1
  have hm_pos : 1 ≤ I1.card := by
    by_contra h0; push Not at h0
    have hemp : I1 = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hemp, Finset.sum_empty] at hsumI1; omega
  have hr24 : 2 ≤ I0.card ∧ I0.card ≤ 4 := by omega
  have he_le : ∀ i : Fin 5, e i ≤ I0.card - 1 := by
    intro i
    by_cases h0 : e i = 0
    · omega
    · have hi1 : i ∈ I1 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩
      have hrest : I1.card - 1 ≤ ∑ j ∈ I1.erase i, e j := by
        calc I1.card - 1 = (I1.erase i).card := (Finset.card_erase_of_mem hi1).symm
          _ = ∑ _j ∈ I1.erase i, 1 := by simp
          _ ≤ ∑ j ∈ I1.erase i, e j := Finset.sum_le_sum fun j hj => by
              have := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2; omega
      rw [← Finset.add_sum_erase I1 e hi1] at hsumI1
      omega
  have hsq_eq : ∑ i : Fin 5, (e i + 1) * e i = 3 + ∑ i ∈ I1, e i * e i := by
    have h1 : ∀ i : Fin 5, (e i + 1) * e i = e i + e i * e i := fun i => by ring
    simp_rw [h1, Finset.sum_add_distrib, hsum]
    congr 1
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin 5)))
      (p := fun i => e i = 0) (f := fun i => e i * e i)
    have h0 : ∑ i ∈ I0, e i * e i = 0 := Finset.sum_eq_zero fun i hi => by
      rw [(Finset.mem_filter.mp hi).2]; simp
    change ∑ i ∈ I0, e i * e i + ∑ i ∈ I1, e i * e i = ∑ i : Fin 5, e i * e i at hsplit
    omega
  refine ⟨hr24, he_le, ?_, ?_, ?_⟩
  · intro hr2
    change I0.card = 2 at hr2
    rw [hsq_eq]
    have hle : ∑ i ∈ I1, e i * e i ≤ ∑ i ∈ I1, e i := Finset.sum_le_sum fun i _ => by
      have := he_le i; rw [hr2] at this; nlinarith
    omega
  · intro hr3
    change I0.card = 3 at hr3
    rw [hsq_eq]
    have hm2 : I1.card = 2 := by omega
    obtain ⟨a, b, hab, hI1eq⟩ := Finset.card_eq_two.mp hm2
    rw [hI1eq, Finset.sum_pair hab] at hsumI1 ⊢
    have ha : 1 ≤ e a := by
      have : a ∈ I1 := hI1eq ▸ Finset.mem_insert_self _ _
      have := (Finset.mem_filter.mp this).2; omega
    have hb : 1 ≤ e b := by
      have : b ∈ I1 := hI1eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have := (Finset.mem_filter.mp this).2; omega
    nlinarith
  · intro hr4
    change I0.card = 4 at hr4
    rw [hsq_eq]
    have hle : ∑ i ∈ I1, e i * e i ≤ 3 * ∑ i ∈ I1, e i := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by have := he_le i; rw [hr4] at this; nlinarith
    omega

/-- **Graph → weak-system reduction**: `S4W38K4CountW V → S4W36Gap V 4`. -/
theorem s4w38_gap4_of_countW (hW : S4W38K4CountW V) : S4W36Gap V 4 := by
  classical
  intro G _ _hConn z hrest hdz S hzS hS4 _hfib f hf hno _hnc hr hno3
  let T : Finset V := S ∪ {z}
  let W : Finset V := Finset.univ \ T
  have hTcard : T.card = 5 := by
    dsimp only [T]
    rw [Finset.union_comm, Finset.singleton_union, Finset.card_insert_of_notMem hzS, hS4]
  have hWcard : W.card = 8 := by
    dsimp only [W]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, hr, hTcard]
  have hzT : z ∈ T := Finset.mem_union_right _ (Finset.mem_singleton_self z)
  have hWmem : ∀ x : V, x ∈ W ↔ x ≠ z ∧ x ∉ S := fun x => by
    simp only [W, T, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton, not_or, and_comm]
  have hS4_cast : S.card + 1 = 5 := by omega
  let g : {w : V // w ≠ z ∧ w ∉ S} → Fin 5 := fun w => Fin.cast hS4_cast (f w)
  have hg_surj : Function.Surjective g := fun i => by
    obtain ⟨w, hw⟩ := hf (Fin.cast hS4_cast.symm i)
    exact ⟨w, by dsimp [g]; rw [hw]; exact Fin.ext rfl⟩
  have hg_no : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → g u = g v := fun u v h => by
    dsimp [g]; rw [hno u v h]
  let F : Fin 5 → Finset V := fun i =>
    Finset.univ.filter (fun w : V => ∃ hw : w ≠ z ∧ w ∉ S, g ⟨w, hw⟩ = i)
  have hF_sub_W : ∀ i, F i ⊆ W := fun i w hw => by
    obtain ⟨hw', _⟩ := (Finset.mem_filter.mp hw).2
    exact (hWmem w).mpr hw'
  have hF_disj : ∀ i j : Fin 5, i ≠ j → Disjoint (F i) (F j) := fun i j hij => by
    rw [Finset.disjoint_left]; intro w hwi hwj
    obtain ⟨hw1, he1⟩ := (Finset.mem_filter.mp hwi).2
    obtain ⟨hw2, he2⟩ := (Finset.mem_filter.mp hwj).2
    exact hij (he1.symm.trans he2)
  have hF_biUnion : Finset.univ.biUnion F = W := by
    ext w; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, F, Finset.mem_filter, hWmem]
    constructor
    · rintro ⟨_, hw, _⟩; exact hw
    · intro hw; exact ⟨g ⟨w, hw⟩, hw, rfl⟩
  have hF_ne : ∀ i : Fin 5, 1 ≤ (F i).card := fun i => by
    obtain ⟨⟨w, hw⟩, hgw⟩ := hg_surj i
    exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw, hgw⟩⟩
  have hF_sum : ∑ i : Fin 5, (F i).card = 8 := by
    rw [← Finset.card_biUnion (fun i _ j _ hij => hF_disj i j hij), hF_biUnion, hWcard]
  have hF_no_cross : ∀ i j : Fin 5, i ≠ j → ∀ a ∈ F i, ∀ b ∈ F j, ¬ G.Adj a b := by
    intro i j hij a ha b hb hab
    obtain ⟨haW, hga⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨hbW, hgb⟩ := (Finset.mem_filter.mp hb).2
    exact hij (hga.symm.trans ((hg_no ⟨a, haW⟩ ⟨b, hbW⟩ hab).trans hgb))
  let e : Fin 5 → ℕ := fun i => (F i).card - 1
  have he_sum : ∑ i : Fin 5, e i = 3 := by
    have h1 : ∑ i : Fin 5, (e i + 1) = ∑ i : Fin 5, (F i).card :=
      Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hF_ne i)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h1
    simp only [smul_eq_mul, mul_one] at h1; omega
  obtain ⟨⟨hr2, hr4⟩, he_le, hRtot_e⟩ := k4w_excess_arith e he_sum
  let I0 : Finset (Fin 5) := Finset.univ.filter (fun i : Fin 5 => e i = 0)
  let I1 : Finset (Fin 5) := Finset.univ.filter (fun i : Fin 5 => e i ≠ 0)
  let U : Finset V := I0.biUnion F
  let B : Finset V := I1.biUnion F
  have hU_card : U.card = I0.card := by
    rw [Finset.card_biUnion (fun i _ j _ hij => hF_disj i j hij)]
    calc ∑ i ∈ I0, (F i).card = ∑ _i ∈ I0, 1 := Finset.sum_congr rfl fun i hi => by
          have h0 : (F i).card - 1 = 0 := (Finset.mem_filter.mp hi).2
          have h1 := hF_ne i; omega
      _ = I0.card := by simp
  have hU_sub_W : U ⊆ W := Finset.biUnion_subset.mpr fun i _ => hF_sub_W i
  have hB_sub_W : B ⊆ W := Finset.biUnion_subset.mpr fun i _ => hF_sub_W i
  have hdisj_UB : Disjoint U B := by
    rw [Finset.disjoint_left]; intro w hwU hwB
    obtain ⟨i, hi, hwi⟩ := Finset.mem_biUnion.mp hwU
    obtain ⟨j, hj, hwj⟩ := Finset.mem_biUnion.mp hwB
    have hij : i ≠ j := fun h => (Finset.mem_filter.mp hj).2 (h ▸ (Finset.mem_filter.mp hi).2)
    exact Finset.disjoint_left.mp (hF_disj i j hij) hwi hwj
  have hUB_eq_W : U ∪ B = W := by
    rw [← hF_biUnion]
    ext w; simp only [U, B, I0, I1, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro (⟨i, _, h⟩ | ⟨i, _, h⟩) <;> exact ⟨i, h⟩
    · rintro ⟨i, h⟩; by_cases hi : e i = 0; exact Or.inl ⟨i, hi, h⟩; exact Or.inr ⟨i, hi, h⟩
  have hUB_card : U.card + B.card = 8 := by
    rw [← Finset.card_union_of_disjoint hdisj_UB, hUB_eq_W, hWcard]
  -- Define `Nt`, `Bt`, `R`.
  let Nt : V → Finset V := fun t => G.neighborFinset t ∩ U
  let Bt : V → Finset V := fun t => G.neighborFinset t ∩ B
  let R : V → Finset V := fun b => if b ∈ B then G.neighborFinset b ∩ B else ∅
  have hR_eq : ∀ b ∈ B, R b = G.neighborFinset b ∩ B := fun b hb => if_pos hb
  -- Every `u ∈ U` has `G.neighborFinset u ⊆ T` (singleton fibre!).
  have hNu_sub_T : ∀ u ∈ U, G.neighborFinset u ⊆ T := by
    intro u hu w hw
    have huw : G.Adj u w := (G.mem_neighborFinset u w).mp hw
    by_contra hwT
    have hwW : w ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwT⟩
    obtain ⟨i, hi0, hui⟩ := Finset.mem_biUnion.mp hu
    have hFi1 : (F i).card = 1 := by
      have h0 : (F i).card - 1 = 0 := (Finset.mem_filter.mp hi0).2
      have h1 := hF_ne i; omega
    obtain ⟨j, _, hwj⟩ := Finset.mem_biUnion.mp (hF_biUnion.symm ▸ hwW)
    have hij : i = j := by
      by_contra hne; exact hF_no_cross i j hne u hui w hwj huw
    rw [← hij] at hwj
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hFi1
    rw [hx, Finset.mem_singleton] at hui hwj
    exact G.loopless.irrefl u ((hui.trans hwj.symm) ▸ huw)
  have hH1 : ∀ u ∈ U, 4 ≤ (T.filter (fun t => u ∈ Nt t)).card := by
    intro u hu
    have hu_nez : u ≠ z := ((hWmem u).mp (hU_sub_W hu)).1
    have hsub : G.neighborFinset u ⊆ T.filter (fun t => u ∈ Nt t) := fun t ht =>
      Finset.mem_filter.mpr ⟨hNu_sub_T u hu ht,
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset t u).mpr ((G.mem_neighborFinset u t).mp ht).symm, hu⟩⟩
    exact (hrest u hu_nez).trans (by rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_le_card hsub)
  -- Every `b ∈ B` has `G.neighborFinset b ⊆ T ∪ (F i).erase b` (where `b ∈ F i`, `i ∈ I1`).
  have hNb_in_Fi : ∀ i ∈ I1, ∀ b ∈ F i, R b ⊆ (F i).erase b := by
    intro i hi b hb w hw
    have hbB : b ∈ B := Finset.mem_biUnion.mpr ⟨i, hi, hb⟩
    rw [hR_eq b hbB] at hw
    obtain ⟨hbw, hwB⟩ := Finset.mem_inter.mp hw
    have hadj : G.Adj b w := (G.mem_neighborFinset b w).mp hbw
    obtain ⟨j, _, hwj⟩ := Finset.mem_biUnion.mp hwB
    have hij : i = j := by by_contra hne; exact hF_no_cross i j hne b hb w hwj hadj
    exact Finset.mem_erase.mpr ⟨fun h => G.loopless.irrefl b (h ▸ hadj), hij ▸ hwj⟩
  have hH2b : ∀ b ∈ B, 4 ≤ (T.filter (fun t => b ∈ Bt t)).card + (R b).card := by
    intro b hb
    have hb_nez : b ≠ z := ((hWmem b).mp (hB_sub_W hb)).1
    have hsub : G.neighborFinset b ⊆ T.filter (fun t => b ∈ Bt t) ∪ R b := by
      intro w hw
      have hbw : G.Adj b w := (G.mem_neighborFinset b w).mp hw
      by_cases hwT : w ∈ T
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwT,
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w b).mpr hbw.symm, hb⟩⟩)
      · have hwW : w ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwT⟩
        have hwB : w ∈ B := by
          rw [← hUB_eq_W] at hwW
          rcases Finset.mem_union.mp hwW with hwU | hwB'
          · exact absurd (hNu_sub_T w hwU ((G.mem_neighborFinset w b).mpr hbw.symm))
              (Finset.mem_sdiff.mp (hB_sub_W hb)).2
          · exact hwB'
        exact Finset.mem_union_right _ (by rw [hR_eq b hb]; exact Finset.mem_inter.mpr ⟨hw, hwB⟩)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [G.card_neighborFinset_eq_degree] at h1
    exact (hrest b hb_nez).trans h1
  have h3 : (Nt z).card + (Bt z).card ≤ 3 := by
    have hdj : Disjoint (Nt z) (Bt z) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj_UB
    have hsub : Nt z ∪ Bt z ⊆ G.neighborFinset z :=
      Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdj, G.card_neighborFinset_eq_degree] at h1; omega
  have hRb : ∀ b ∈ B, (R b).card ≤ U.card - 1 := by
    intro b hb
    obtain ⟨i, hi1, hbi⟩ := Finset.mem_biUnion.mp hb
    have h1 := Finset.card_le_card (hNb_in_Fi i hi1 b hbi)
    rw [Finset.card_erase_of_mem hbi] at h1
    have h2 := he_le i
    rw [hU_card]; exact h1.trans h2
  have hRsum_le : ∑ b ∈ B, (R b).card ≤ ∑ i : Fin 5, (e i + 1) * e i := by
    rw [Finset.sum_biUnion (fun i _ j _ hij => hF_disj i j hij)]
    calc ∑ i ∈ I1, ∑ b ∈ F i, (R b).card
        ≤ ∑ i ∈ I1, ∑ _b ∈ F i, e i := Finset.sum_le_sum fun i hi =>
          Finset.sum_le_sum fun b hb => by
            have h1 := Finset.card_le_card (hNb_in_Fi i hi b hb)
            rw [Finset.card_erase_of_mem hb] at h1; exact h1
      _ = ∑ i ∈ I1, (e i + 1) * e i := Finset.sum_congr rfl fun i _ => by
          rw [Finset.sum_const, smul_eq_mul, Nat.sub_add_cancel (hF_ne i)]
      _ ≤ ∑ i : Fin 5, (e i + 1) * e i :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hRtot : (U.card = 2 → ∑ b ∈ B, (R b).card ≤ 6) ∧
      (U.card = 3 → ∑ b ∈ B, (R b).card ≤ 8) ∧
      (U.card = 4 → ∑ b ∈ B, (R b).card ≤ 12) := by
    rw [hU_card]
    exact ⟨fun h => hRsum_le.trans (hRtot_e.1 h),
           fun h => hRsum_le.trans (hRtot_e.2.1 h),
           fun h => hRsum_le.trans (hRtot_e.2.2 h)⟩
  -- `(H4w)` from `s4w19_noStar3_union_le` on `{u, s, s'}`!
  have hH4w : ∀ u ∈ U, ∀ s ∈ T, ∀ s' ∈ T, s ≠ z → s' ≠ z → s ≠ s' →
      u ∈ Nt s → u ∈ Nt s' → (Nt s ∪ Nt s').card + (Bt s ∪ Bt s').card ≤ 6 := by
    intro u hu s _ s' _ _ _ hne hus hus'
    have hsu : G.Adj u s := ((G.mem_neighborFinset s u).mp (Finset.mem_inter.mp hus).1).symm
    have hs'u : G.Adj u s' := ((G.mem_neighborFinset s' u).mp (Finset.mem_inter.mp hus').1).symm
    have hstar := s4w19_noStar3_union_le G hno3 hsu hs'u hne
    let Star := closedN G u ∪ closedN G s ∪ closedN G s'
    have hsub : G.neighborFinset u ∪ ((Nt s ∪ Nt s') ∪ (Bt s ∪ Bt s')) ⊆ Star := by
      intro x hx
      dsimp only [Star]
      rcases Finset.mem_union.mp hx with hxu | hxW
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem hxu))
      · rcases Finset.mem_union.mp hxW with hxU | hxB
        · rcases Finset.mem_union.mp hxU with hxs | hxs'
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_insert_of_mem (Finset.mem_inter.mp hxs).1))
          · exact Finset.mem_union_right _
              (Finset.mem_insert_of_mem (Finset.mem_inter.mp hxs').1)
        · rcases Finset.mem_union.mp hxB with hxs | hxs'
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_insert_of_mem (Finset.mem_inter.mp hxs).1))
          · exact Finset.mem_union_right _
              (Finset.mem_insert_of_mem (Finset.mem_inter.mp hxs').1)
    have hdj_TW : Disjoint (G.neighborFinset u) ((Nt s ∪ Nt s') ∪ (Bt s ∪ Bt s')) := by
      rw [Finset.disjoint_left]; intro x hxu hxW
      have hxT := hNu_sub_T u hu hxu
      have hxW' : x ∈ W := by
        rcases Finset.mem_union.mp hxW with hxU | hxB
        · rcases Finset.mem_union.mp hxU with h | h <;> exact hU_sub_W (Finset.mem_inter.mp h).2
        · rcases Finset.mem_union.mp hxB with h | h <;> exact hB_sub_W (Finset.mem_inter.mp h).2
      exact (Finset.mem_sdiff.mp hxW').2 hxT
    have hdj_UB' : Disjoint (Nt s ∪ Nt s') (Bt s ∪ Bt s') :=
      Disjoint.mono
        (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
        (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right) hdisj_UB
    have h1 := (Finset.card_le_card hsub).trans hstar
    rw [Finset.card_union_of_disjoint hdj_TW, Finset.card_union_of_disjoint hdj_UB',
        G.card_neighborFinset_eq_degree] at h1
    have hdu := hrest u ((hWmem u).mp (hU_sub_W hu)).1
    omega
  -- `(H5w)` from `s4w19_noStar3_union_le` on `{s, u, b}`!
  have hH5w : ∀ s ∈ T, ∀ u ∈ U, ∀ b ∈ B, s ≠ z → u ∈ Nt s → b ∈ Bt s →
      (Nt s).card + (Bt s ∪ R b).card ≤ 6 := by
    intro s _ u hu b hb _ hus hbs
    have hsu : G.Adj s u := (G.mem_neighborFinset s u).mp (Finset.mem_inter.mp hus).1
    have hsb : G.Adj s b := (G.mem_neighborFinset s b).mp (Finset.mem_inter.mp hbs).1
    have hub : u ≠ b := fun h => Finset.disjoint_left.mp hdisj_UB hu (h ▸ hb)
    have hstar := s4w19_noStar3_union_le G hno3 hsu hsb hub
    let Star := closedN G s ∪ closedN G u ∪ closedN G b
    have hsub : G.neighborFinset u ∪ (Nt s ∪ (Bt s ∪ R b)) ⊆ Star := by
      intro x hx
      dsimp only [Star]
      rcases Finset.mem_union.mp hx with hxu | hxW
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem hxu))
      · rcases Finset.mem_union.mp hxW with hxU | hxB
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_insert_of_mem (Finset.mem_inter.mp hxU).1))
        · rcases Finset.mem_union.mp hxB with hxs | hxb
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_insert_of_mem (Finset.mem_inter.mp hxs).1))
          · rw [hR_eq b hb] at hxb
            exact Finset.mem_union_right _
              (Finset.mem_insert_of_mem (Finset.mem_inter.mp hxb).1)
    have hdj_TW : Disjoint (G.neighborFinset u) (Nt s ∪ (Bt s ∪ R b)) := by
      rw [Finset.disjoint_left]; intro x hxu hxW
      have hxT := hNu_sub_T u hu hxu
      have hxW' : x ∈ W := by
        rcases Finset.mem_union.mp hxW with hxU | hxB
        · exact hU_sub_W (Finset.mem_inter.mp hxU).2
        · rcases Finset.mem_union.mp hxB with h | h
          · exact hB_sub_W (Finset.mem_inter.mp h).2
          · rw [hR_eq b hb] at h; exact hB_sub_W (Finset.mem_inter.mp h).2
      exact (Finset.mem_sdiff.mp hxW').2 hxT
    have hdj_UB' : Disjoint (Nt s) (Bt s ∪ R b) :=
      Disjoint.mono Finset.inter_subset_right
        (Finset.union_subset Finset.inter_subset_right (by rw [hR_eq b hb]; exact Finset.inter_subset_right)) hdisj_UB
    have h1 := (Finset.card_le_card hsub).trans hstar
    rw [Finset.card_union_of_disjoint hdj_TW, Finset.card_union_of_disjoint hdj_UB',
        G.card_neighborFinset_eq_degree] at h1
    have hdu := hrest u ((hWmem u).mp (hU_sub_W hu)).1
    omega
  exact hW T U B z Nt Bt R hTcard hzT (hU_card.symm ▸ hr2) (hU_card.symm ▸ hr4) hUB_card
    (fun _ => Finset.inter_subset_right) (fun _ => Finset.inter_subset_right)
    (fun b => by dsimp [R]; split_ifs; exact Finset.inter_subset_right; exact Finset.empty_subset B)
    (fun a b hab => by
      dsimp [R] at hab ⊢
      split_ifs at hab with ha
      · obtain ⟨hab', hbB⟩ := Finset.mem_inter.mp hab
        rw [if_pos hbB]
        exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b a).mpr ((G.mem_neighborFinset a b).mp hab').symm, ha⟩
      · exact absurd hab (Finset.notMem_empty b))
    (fun b hb => by
      dsimp [R] at hb
      split_ifs at hb with hbB
      · exact G.loopless.irrefl b ((G.mem_neighborFinset b b).mp (Finset.mem_inter.mp hb).1)
      · exact Finset.notMem_empty b hb)
    hH1 hH2b h3 hRb hRtot hH4w hH5w

/-- **`S4W36Gap V 4` is UNCONDITIONAL** (the `k = 4` cell of `n = 13` `hTdisc` is closed). -/
theorem s4w36_gap4 : S4W36Gap V 4 :=
  s4w38_gap4_of_countW (s4w38_k4_countW V)

/-- **`n = 13` `hstar3`, conditional ONLY on `S4W36Gap V 3`** (both `k = 4` and `k = 5` are
unconditionally closed!). -/
theorem s4w36_hstar3_n13_of'' (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4)
    (hg3 : S4W36Gap V 3) :
    ∀ (S : Finset V), z ∉ S → 3 ≤ S.card →
      (∀ s ∈ S, ∃ w : V, w ≠ z ∧ w ∉ S ∧ G.Adj s w) →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ IsConnectedSet G (S ∪ {z}) → Fintype.card V = 13 →
      ∃ (u v w : V), G.Adj u v ∧ G.Adj u w ∧ v ≠ w ∧
        11 ≤ ((insert u (insert v ({w} : Finset V))).biUnion (fun x => closedN G x)).card :=
  s4w36_hstar3_n13_of' G hConn z hrest hdz hg3 s4w36_gap4

#print axioms WOWII190.s4w38_k4w_r2
#print axioms WOWII190.s4w38_k4w_r3
#print axioms WOWII190.s4w38_k4w_r4
#print axioms WOWII190.s4w38_k4_countW
#print axioms WOWII190.s4w38_gap4_of_countW
#print axioms WOWII190.s4w36_gap4
#print axioms WOWII190.s4w36_hstar3_n13_of''

end WOWII190
