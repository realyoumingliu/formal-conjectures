import WOWII190.DelZ_Absorption
import WOWII190.BipartiteHam

/-!
# DelZ_OneTough_Part1.lean

Averaging lemmas, CDS-extension helpers, and closure of ALL `k ≥ 2` cut-set cases
(`2 ≤ k ≤ s - 2`, `k = s - 1`, and `k ≥ s`) for `G - z` non-1-tough when `s ≥ 19`
and `5 ≤ Δ = n - 2s ≤ dCapDelZ s` (0 sorry, 0 custom axioms).
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
lemma rIn_refl (G : SimpleGraph V) (D : Finset V) {x : V} (hx : x ∈ D) :
    ReachIn G D x x :=
  ⟨Walk.nil, fun w hw => by simp only [Walk.support_nil, List.mem_singleton] at hw; exact hw ▸ hx⟩

omit [Fintype V] [DecidableEq V] in
lemma rIn_step (G : SimpleGraph V) (D : Finset V) {x y : V}
    (hx : x ∈ D) (hy : y ∈ D) (hxy : G.Adj x y) : ReachIn G D x y :=
  ⟨Walk.cons hxy Walk.nil, fun w hw => by
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> assumption⟩

omit [Fintype V] [DecidableEq V] in
lemma rIn_trans (G : SimpleGraph V) (D : Finset V) {x y z : V}
    (h1 : ReachIn G D x y) (h2 : ReachIn G D y z) : ReachIn G D x z := by
  obtain ⟨p1, hp1⟩ := h1
  induction p1 with
  | nil => exact h2
  | cons hab rest ih =>
    obtain ⟨q, hq⟩ := ih h2 (fun w hw => hp1 w (List.mem_cons_of_mem _ hw))
    exact ⟨Walk.cons hab q, by
      intro w hw
      simp only [Walk.support_cons, List.mem_cons] at hw
      rcases hw with rfl | hw'
      · exact hp1 _ (by simp)
      · exact hq w hw'⟩

omit [Fintype V] [DecidableEq V] in
lemma rIn_symm (G : SimpleGraph V) (D : Finset V) {x y : V}
    (h : ReachIn G D x y) : ReachIn G D y x := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p.reverse, fun w hw => ?_⟩
  rw [Walk.support_reverse, List.mem_reverse] at hw
  exact hp w hw

omit [Fintype V] in
lemma isConnectedSet_insert_of_adj (G : SimpleGraph V) {D : Finset V} {v d : V}
    (hD : IsConnectedSet G D) (hd : d ∈ D) (hadj : G.Adj v d) :
    IsConnectedSet G (insert v D) := by
  refine ⟨⟨v, mem_insert_self v D⟩, ?_⟩
  have hreach_to_d : ∀ u ∈ insert v D, ReachIn G (insert v D) u d := by
    intro u hu
    rcases mem_insert.mp hu with rfl | huD
    · exact rIn_step G _ (mem_insert_self u D) (mem_insert_of_mem hd) hadj
    · obtain ⟨p, hp⟩ := hD.2 u huD d hd
      exact ⟨p, fun w hw => mem_insert_of_mem (hp w hw)⟩
  intro x hx y hy
  exact rIn_trans G _ (hreach_to_d x hx) (rIn_symm G _ (hreach_to_d y hy))

omit [Fintype V] in
lemma isConnectedSet_union_of_each_adj (G : SimpleGraph V) {D E : Finset V}
    (hD : IsConnectedSet G D)
    (hadj : ∀ e ∈ E, ∃ d ∈ D, e = d ∨ G.Adj e d) :
    IsConnectedSet G (D ∪ E) := by
  obtain ⟨d0, hd0⟩ := hD.1
  refine ⟨⟨d0, mem_union_left E hd0⟩, ?_⟩
  have hreach : ∀ u ∈ D ∪ E, ReachIn G (D ∪ E) u d0 := by
    intro u hu
    rcases mem_union.mp hu with huD | huE
    · obtain ⟨p, hp⟩ := hD.2 u huD d0 hd0
      exact ⟨p, fun w hw => mem_union_left E (hp w hw)⟩
    · obtain ⟨d, hd, hcase⟩ := hadj u huE
      rcases hcase with rfl | h
      · obtain ⟨p, hp⟩ := hD.2 u hd d0 hd0
        exact ⟨p, fun w hw => mem_union_left E (hp w hw)⟩
      · obtain ⟨p, hp⟩ := hD.2 d hd d0 hd0
        exact rIn_trans G _ (rIn_step G _ (mem_union_right D huE) (mem_union_left E hd) h)
          ⟨p, fun w hw => mem_union_left E (hp w hw)⟩
  intro x hx y hy
  exact rIn_trans G _ (hreach x hx) (rIn_symm G _ (hreach y hy))

omit [Fintype V] in
lemma exists_ordered_pair_avg (G : SimpleGraph V) [DecidableRel G.Adj]
    (T A B : Finset V) (hTA : T ⊆ A)
    {r m : ℕ}
    (hmiss : ∀ b ∈ B, (A.filter (fun a => ¬ G.Adj a b)).card ≤ r)
    (hineq : B.card * (r * (r - 1)) < (m + 1) * (T.card * (A.card - 1))) :
    ∃ x₁ ∈ T, ∃ x₂ ∈ A, x₁ ≠ x₂ ∧
      (B.filter (fun b => ¬ G.Adj x₁ b ∧ ¬ G.Adj x₂ b)).card ≤ m := by
  classical
  let P : Finset (V × V) := (T ×ˢ A).filter (fun p => p.1 ≠ p.2)
  have hP_card : P.card = T.card * (A.card - 1) := by
    have h1 : P = T.biUnion (fun x₁ => (A.erase x₁).image (fun x₂ => (x₁, x₂))) := by
      ext ⟨x₁, x₂⟩
      simp only [P, mem_filter, mem_product, mem_biUnion, mem_image, mem_erase, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨h1, h2⟩, hne⟩; exact ⟨x₁, h1, x₂, ⟨hne.symm, h2⟩, rfl, rfl⟩
      · rintro ⟨a, ha, b, ⟨hne, hb⟩, rfl, rfl⟩; exact ⟨⟨ha, hb⟩, hne.symm⟩
    rw [h1, card_biUnion]
    · trans ∑ _x₁ ∈ T, (A.card - 1)
      · refine Finset.sum_congr rfl fun x₁ hx₁ => ?_
        rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
            card_erase_of_mem (hTA hx₁)]
      · rw [sum_const, smul_eq_mul]
    · intro x _ y _ hxy
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [mem_image] at hp1 hp2
      rcases hp1 with ⟨_, _, rfl⟩
      rcases hp2 with ⟨_, _, h2⟩
      exact hxy (Prod.mk.inj h2).1.symm
  have hsum_le : ∑ p ∈ P, (B.filter (fun b => ¬ G.Adj p.1 b ∧ ¬ G.Adj p.2 b)).card ≤
      B.card * (r * (r - 1)) := by
    have hswap : ∑ p ∈ P, (B.filter (fun b => ¬ G.Adj p.1 b ∧ ¬ G.Adj p.2 b)).card =
        ∑ b ∈ B, (P.filter (fun p => ¬ G.Adj p.1 b ∧ ¬ G.Adj p.2 b)).card := by
      simp_rw [card_filter]; exact Finset.sum_comm
    rw [hswap]
    calc ∑ b ∈ B, (P.filter (fun p => ¬ G.Adj p.1 b ∧ ¬ G.Adj p.2 b)).card
        ≤ ∑ _b ∈ B, r * (r - 1) := by
          refine Finset.sum_le_sum fun b hb => ?_
          let Mb := A.filter (fun a => ¬ G.Adj a b)
          have hMb : Mb.card ≤ r := hmiss b hb
          have hsub : P.filter (fun p => ¬ G.Adj p.1 b ∧ ¬ G.Adj p.2 b) ⊆
              (Mb ×ˢ Mb).filter (fun p => p.1 ≠ p.2) := by
            intro p hp
            simp only [P, Mb, mem_filter, mem_product] at hp ⊢
            exact ⟨⟨⟨hTA hp.1.1.1, hp.2.1⟩, ⟨hp.1.1.2, hp.2.2⟩⟩, hp.1.2⟩
          have hcard : ((Mb ×ˢ Mb).filter (fun p => p.1 ≠ p.2)).card = Mb.card * (Mb.card - 1) := by
            have h1 : (Mb ×ˢ Mb).filter (fun p => p.1 ≠ p.2) =
                Mb.biUnion (fun x₁ => (Mb.erase x₁).image (fun x₂ => (x₁, x₂))) := by
              ext ⟨x₁, x₂⟩
              simp only [mem_filter, mem_product, mem_biUnion, mem_image, mem_erase, Prod.mk.injEq]
              constructor
              · rintro ⟨⟨h1, h2⟩, hne⟩; exact ⟨x₁, h1, x₂, ⟨hne.symm, h2⟩, rfl, rfl⟩
              · rintro ⟨a, ha, b, ⟨hne, hb⟩, rfl, rfl⟩; exact ⟨⟨ha, hb⟩, hne.symm⟩
            rw [h1, card_biUnion]
            · trans ∑ _x₁ ∈ Mb, (Mb.card - 1)
              · refine Finset.sum_congr rfl fun x₁ hx₁ => ?_
                rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
                    card_erase_of_mem hx₁]
              · rw [sum_const, smul_eq_mul]
            · intro x _ y _ hxy
              change Disjoint _ _
              rw [Finset.disjoint_left]
              intro p hp1 hp2
              simp only [mem_image] at hp1 hp2
              rcases hp1 with ⟨_, _, rfl⟩
              rcases hp2 with ⟨_, _, h2⟩
              exact hxy (Prod.mk.inj h2).1.symm
          calc (P.filter (fun p => ¬ G.Adj p.1 b ∧ ¬ G.Adj p.2 b)).card
              ≤ ((Mb ×ˢ Mb).filter (fun p => p.1 ≠ p.2)).card := card_le_card hsub
            _ = Mb.card * (Mb.card - 1) := hcard
            _ ≤ r * (r - 1) := Nat.mul_le_mul hMb (Nat.sub_le_sub_right hMb 1)
      _ = B.card * (r * (r - 1)) := by rw [sum_const, smul_eq_mul]
  by_contra hall
  push Not at hall
  have hge : (m + 1) * P.card ≤
      ∑ p ∈ P, (B.filter (fun b => ¬ G.Adj p.1 b ∧ ¬ G.Adj p.2 b)).card := by
    calc (m + 1) * P.card = ∑ _p ∈ P, (m + 1) := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ p ∈ P, (B.filter (fun b => ¬ G.Adj p.1 b ∧ ¬ G.Adj p.2 b)).card := by
        refine Finset.sum_le_sum fun p hp => ?_
        simp only [P, mem_filter, mem_product] at hp
        exact Nat.succ_le_of_lt (hall p.1 hp.1.1 p.2 hp.1.2 hp.2)
  rw [hP_card] at hge
  omega

omit [Fintype V] [DecidableEq V] in
lemma exists_single_avg (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) {r m : ℕ}
    (hmiss : ∀ b ∈ B, (A.filter (fun a => ¬ G.Adj a b)).card ≤ r)
    (hineq : B.card * r < (m + 1) * A.card) :
    ∃ x ∈ A, (B.filter (fun b => ¬ G.Adj x b)).card ≤ m := by
  classical
  have hsum_le : ∑ x ∈ A, (B.filter (fun b => ¬ G.Adj x b)).card ≤ B.card * r := by
    have hswap : ∑ x ∈ A, (B.filter (fun b => ¬ G.Adj x b)).card =
        ∑ b ∈ B, (A.filter (fun a => ¬ G.Adj a b)).card := by
      simp_rw [card_filter]; exact Finset.sum_comm
    rw [hswap]
    calc ∑ b ∈ B, (A.filter (fun a => ¬ G.Adj a b)).card
        ≤ ∑ _b ∈ B, r := Finset.sum_le_sum fun b hb => hmiss b hb
      _ = B.card * r := by rw [sum_const, smul_eq_mul]
  by_contra hall; push Not at hall
  have hge : (m + 1) * A.card ≤ ∑ x ∈ A, (B.filter (fun b => ¬ G.Adj x b)).card := by
    calc (m + 1) * A.card = ∑ _x ∈ A, (m + 1) := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun x hx => Nat.succ_le_of_lt (hall x hx)
  omega

omit [Fintype V] in
lemma exists_triple_avg (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) {r m : ℕ}
    (hmiss : ∀ b ∈ B, (A.filter (fun a => ¬ G.Adj a b)).card ≤ r)
    (hineq : B.card * (r * (r - 1) * (r - 2)) <
        (m + 1) * (A.card * (A.card - 1) * (A.card - 2))) :
    ∃ x₁ ∈ A, ∃ x₂ ∈ A, ∃ x₃ ∈ A,
      (B.filter (fun b => ¬ G.Adj x₁ b ∧ ¬ G.Adj x₂ b ∧ ¬ G.Adj x₃ b)).card ≤ m := by
  classical
  let P : Finset (V × V × V) :=
    ((A ×ˢ (A ×ˢ A)).filter (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2))
  have hP_card_of : ∀ S : Finset V,
      ((S ×ˢ (S ×ˢ S)).filter (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)).card =
        S.card * (S.card - 1) * (S.card - 2) := by
    intro S
    have h1 : (S ×ˢ (S ×ˢ S)).filter (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) =
        S.biUnion (fun x₁ => (S.erase x₁).biUnion (fun x₂ =>
          ((S.erase x₁).erase x₂).image (fun x₃ => (x₁, x₂, x₃)))) := by
      ext ⟨a, b, c⟩
      simp only [mem_filter, mem_product, mem_biUnion, mem_image, mem_erase, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, hb, hc⟩, h1, h2, h3⟩
        exact ⟨a, ha, b, ⟨h1.symm, hb⟩, c, ⟨h3.symm, h2.symm, hc⟩, rfl, rfl, rfl⟩
      · rintro ⟨a', ha', b', ⟨h1, hb'⟩, c', ⟨h3, h2, hc'⟩, rfl, rfl, rfl⟩
        exact ⟨⟨ha', hb', hc'⟩, h1.symm, h2.symm, h3.symm⟩
    rw [h1, card_biUnion]
    · trans ∑ _x₁ ∈ S, (S.card - 1) * (S.card - 2)
      · refine Finset.sum_congr rfl fun x₁ hx₁ => ?_
        rw [card_biUnion]
        · trans ∑ _x₂ ∈ S.erase x₁, (S.card - 2)
          · refine Finset.sum_congr rfl fun x₂ hx₂ => ?_
            rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2),
                card_erase_of_mem hx₂, card_erase_of_mem hx₁]
            omega
          · rw [sum_const, smul_eq_mul, card_erase_of_mem hx₁]
        · intro x _ y _ hxy
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [mem_image] at hp1 hp2
          rcases hp1 with ⟨_, _, rfl⟩
          rcases hp2 with ⟨_, _, h2⟩
          exact hxy (Prod.mk.inj (Prod.mk.inj h2).2).1.symm
      · rw [sum_const, smul_eq_mul, Nat.mul_assoc]
    · intro x _ y _ hxy
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [mem_biUnion, mem_image] at hp1 hp2
      rcases hp1 with ⟨_, _, _, _, rfl⟩
      rcases hp2 with ⟨_, _, _, _, h2⟩
      exact hxy (Prod.mk.inj h2).1.symm
  have hP_card : P.card = A.card * (A.card - 1) * (A.card - 2) := hP_card_of A
  have hsum_le : ∑ t ∈ P, (B.filter (fun b => ¬ G.Adj t.1 b ∧ ¬ G.Adj t.2.1 b ∧ ¬ G.Adj t.2.2 b)).card ≤
      B.card * (r * (r - 1) * (r - 2)) := by
    have hswap : ∑ t ∈ P, (B.filter (fun b => ¬ G.Adj t.1 b ∧ ¬ G.Adj t.2.1 b ∧ ¬ G.Adj t.2.2 b)).card =
        ∑ b ∈ B, (P.filter (fun t => ¬ G.Adj t.1 b ∧ ¬ G.Adj t.2.1 b ∧ ¬ G.Adj t.2.2 b)).card := by
      simp_rw [card_filter]; exact Finset.sum_comm
    rw [hswap]
    calc ∑ b ∈ B, (P.filter (fun t => ¬ G.Adj t.1 b ∧ ¬ G.Adj t.2.1 b ∧ ¬ G.Adj t.2.2 b)).card
        ≤ ∑ _b ∈ B, r * (r - 1) * (r - 2) := by
          refine Finset.sum_le_sum fun b hb => ?_
          let Mb := A.filter (fun a => ¬ G.Adj a b)
          have hMb : Mb.card ≤ r := hmiss b hb
          have hsub : P.filter (fun t => ¬ G.Adj t.1 b ∧ ¬ G.Adj t.2.1 b ∧ ¬ G.Adj t.2.2 b) ⊆
              (Mb ×ˢ (Mb ×ˢ Mb)).filter (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) := by
            intro t ht
            simp only [P, Mb, mem_filter, mem_product] at ht ⊢
            exact ⟨⟨⟨ht.1.1.1, ht.2.1⟩, ⟨ht.1.1.2.1, ht.2.2.1⟩, ⟨ht.1.1.2.2, ht.2.2.2⟩⟩, ht.1.2⟩
          calc (P.filter _).card
              ≤ ((Mb ×ˢ (Mb ×ˢ Mb)).filter _).card := card_le_card hsub
            _ = Mb.card * (Mb.card - 1) * (Mb.card - 2) := hP_card_of Mb
            _ ≤ r * (r - 1) * (r - 2) :=
                Nat.mul_le_mul (Nat.mul_le_mul hMb (Nat.sub_le_sub_right hMb 1)) (Nat.sub_le_sub_right hMb 2)
      _ = B.card * (r * (r - 1) * (r - 2)) := by rw [sum_const, smul_eq_mul]
  by_contra hall; push Not at hall
  have hge : (m + 1) * P.card ≤
      ∑ t ∈ P, (B.filter (fun b => ¬ G.Adj t.1 b ∧ ¬ G.Adj t.2.1 b ∧ ¬ G.Adj t.2.2 b)).card := by
    calc (m + 1) * P.card = ∑ _t ∈ P, (m + 1) := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun t ht => by
        simp only [P, mem_filter, mem_product] at ht
        exact Nat.succ_le_of_lt (hall t.1 ht.1.1 t.2.1 ht.1.2.1 t.2.2 ht.1.2.2)
  rw [hP_card] at hge
  omega

lemma dCapDelZ_le_sub_four {s : ℕ} (hs : 19 ≤ s) : dCapDelZ s ≤ s - 4 := by
  unfold dCapDelZ; split <;> omega

lemma ineq_I2 {s Δ : ℕ} (hs : 19 ≤ s) (hΔ5 : 5 ≤ Δ) (hΔ : Δ ≤ dCapDelZ s) :
    2 * Δ * (Δ * (Δ - 1)) < (Δ - 2) * ((s - 1) * (s - 2)) := by
  by_cases h32 : 32 ≤ s
  · have h3Δ : 3 * Δ ≤ s + 12 := by
      have : dCapDelZ s = (s + 12) / 3 := by unfold dCapDelZ; split <;> omega
      omega
    have h1 : 2 * (Δ - 1) ≤ 3 * (Δ - 2) := by omega
    have h2 : 3 * (Δ * Δ) < (s - 1) * (s - 2) := by
      have hsq : (3 * Δ) * (3 * Δ) ≤ (s + 12) * (s + 12) := Nat.mul_le_mul h3Δ h3Δ
      have hcmp : (s + 12) * (s + 12) < 3 * ((s - 1) * (s - 2)) := by
        zify [show 1 ≤ s by omega, show 2 ≤ s by omega]; nlinarith only [h32]
      nlinarith only [hsq, hcmp]
    have h3 : 2 * Δ * (Δ * (Δ - 1)) ≤ 3 * (Δ - 2) * (Δ * Δ) := by
      have := Nat.mul_le_mul_left (Δ * Δ) h1; nlinarith only [this]
    have h4 : 3 * (Δ - 2) * (Δ * Δ) < (Δ - 2) * ((s - 1) * (s - 2)) := by
      have := Nat.mul_lt_mul_of_pos_left h2 (show 0 < Δ - 2 by omega); nlinarith only [this]
    omega
  · have hcheck : ∀ s ∈ List.range' 19 13, ∀ Δ ∈ List.range' 5 (dCapDelZ s - 4),
        2 * Δ * (Δ * (Δ - 1)) < (Δ - 2) * ((s - 1) * (s - 2)) := by decide
    have hcap5 : 5 ≤ dCapDelZ s := by unfold dCapDelZ; split <;> omega
    exact hcheck s (List.mem_range'.mpr ⟨s - 19, by omega, by omega⟩)
      Δ (List.mem_range'.mpr ⟨Δ - 5, by omega, by omega⟩)

lemma ineq_I3 {s a : ℕ} (hs : 19 ≤ s) (ha3 : 3 ≤ a) (hΔ : 2 * a ≤ dCapDelZ s) :
    (s + a) * (a * (a - 1)) < (a - 2) * (s * (s - 1)) := by
  by_cases h32 : 32 ≤ s
  · have h6a : 6 * a ≤ s + 12 := by
      have : dCapDelZ s = (s + 12) / 3 := by unfold dCapDelZ; split <;> omega
      omega
    have h1 : a - 1 ≤ 3 * (a - 2) := by omega
    have h2 : 3 * ((s + a) * a) < s * (s - 1) := by
      have hmul : (6 * s + 6 * a) * (6 * a) ≤ (7 * s + 12) * (s + 12) :=
        Nat.mul_le_mul (by omega) h6a
      have hcmp : (7 * s + 12) * (s + 12) < 12 * (s * (s - 1)) := by
        zify [show 1 ≤ s by omega]; nlinarith only [h32]
      nlinarith only [hmul, hcmp]
    have h3 : (s + a) * (a * (a - 1)) ≤ 3 * (a - 2) * ((s + a) * a) := by
      have := Nat.mul_le_mul_left ((s + a) * a) h1; nlinarith only [this]
    have h4 : 3 * (a - 2) * ((s + a) * a) < (a - 2) * (s * (s - 1)) := by
      have := Nat.mul_lt_mul_of_pos_left h2 (show 0 < a - 2 by omega); nlinarith only [this]
    omega
  · have hcheck : ∀ s ∈ List.range' 19 13, ∀ a ∈ List.range' 3 (dCapDelZ s / 2 - 2),
        (s + a) * (a * (a - 1)) < (a - 2) * (s * (s - 1)) := by decide
    exact hcheck s (List.mem_range'.mpr ⟨s - 19, by omega, by omega⟩)
      a (List.mem_range'.mpr ⟨a - 3, by omega, by omega⟩)

lemma ineq_I5 {s a : ℕ} (hs : 19 ≤ s) (ha3 : 3 ≤ a) (hΔ : 2 * a + 1 ≤ dCapDelZ s) :
    (s + a - 2) * a < (s - 2 * a - 2) * (s - 1) := by
  by_cases h32 : 32 ≤ s
  · have h6a : 6 * a ≤ s + 9 := by
      have : dCapDelZ s = (s + 12) / 3 := by unfold dCapDelZ; split <;> omega
      omega
    zify [show 2 ≤ s + a by omega, show 2 * a ≤ s by omega, show 2 ≤ s - 2 * a by omega, show 1 ≤ s by omega]
    nlinarith only [h32, h6a, ha3]
  · have hcheck : ∀ s ∈ List.range' 19 13, ∀ a ∈ List.range' 3 ((dCapDelZ s - 1) / 2 - 2),
        (s + a - 2) * a < (s - 2 * a - 2) * (s - 1) := by decide
    exact hcheck s (List.mem_range'.mpr ⟨s - 19, by omega, by omega⟩)
      a (List.mem_range'.mpr ⟨a - 3, by omega, by omega⟩)

/-- Case `2 ≤ k ≤ s - 2` of `¬ IsOneTough (G - z)` is impossible whenever `n < 3s - 3`. -/
lemma delZ_k_mid_absurd (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) {s : ℕ} (hs : 14 ≤ s)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hn_hi : Fintype.card V < 3 * s - 3)
    (S : Finset V) (hzS : z ∉ S)
    (hSk_lo : 2 ≤ S.card) (hSk_hi : S.card ≤ s - 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    False := by
  classical
  let fib : Fin (S.card + 1) → Finset V := fun i =>
    Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = i)
  have hfib_card : ∀ i : Fin (S.card + 1), s - S.card ≤ (fib i).card := by
    intro i
    obtain ⟨u, hu⟩ := hf i
    have hu_in : u.1 ∈ fib i := mem_filter.mpr ⟨mem_univ u.1, u.2, hu⟩
    have hsub : G.neighborFinset u.1 ⊆ ((fib i).erase u.1) ∪ (insert z S) := by
      intro w hw
      have hadj : G.Adj u.1 w := (G.mem_neighborFinset u.1 w).mp hw
      by_cases hwz : w = z
      · exact mem_union_right _ (hwz ▸ mem_insert_self z S)
      · by_cases hwS : w ∈ S
        · exact mem_union_right _ (mem_insert_of_mem hwS)
        · refine mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm, ?_⟩)
          exact mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩, (hno u ⟨w, hwz, hwS⟩ hadj).symm.trans hu⟩
    have hdeg := hrest u.1 u.2.1
    rw [← G.card_neighborFinset_eq_degree] at hdeg
    have hle := card_le_card hsub
    have h1 := card_union_le ((fib i).erase u.1) (insert z S)
    rw [card_erase_of_mem hu_in, card_insert_of_notMem hzS] at h1
    omega
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (S.card + 1))) fib := by
    intro i _ j _ hij
    change Disjoint (fib i) (fib j)
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [fib, mem_filter, mem_univ, true_and] at hw1 hw2
    exact hij (hw1.choose_spec.symm.trans hw2.choose_spec)
  have hunion_sub : (Finset.univ.biUnion fib) ∪ insert z S ⊆ Finset.univ := subset_univ _
  have hdisj_zS : Disjoint (Finset.univ.biUnion fib) (insert z S) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [mem_biUnion, mem_univ, true_and, fib, mem_filter] at hw1
    obtain ⟨_, ⟨hwz, hwS⟩, _⟩ := hw1
    rcases mem_insert.mp hw2 with rfl | hwS'
    · exact hwz rfl
    · exact hwS hwS'
  have htot := card_le_card hunion_sub
  rw [card_union_of_disjoint hdisj_zS, card_biUnion hdisj, card_insert_of_notMem hzS, card_univ] at htot
  have hsum : (S.card + 1) * (s - S.card) ≤ ∑ i : Fin (S.card + 1), (fib i).card := by
    calc (S.card + 1) * (s - S.card) = ∑ _i : Fin (S.card + 1), (s - S.card) := by
          rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ i : Fin (S.card + 1), (fib i).card := Finset.sum_le_sum fun i _ => hfib_card i
  have hquad : 3 * s - 3 ≤ 1 + S.card + (S.card + 1) * (s - S.card) := by
    have hnn : 0 ≤ ((S.card : ℤ) - 2) * ((s : ℤ) - 2 - (S.card : ℤ)) := by
      have h1 : (2 : ℤ) ≤ S.card := by exact_mod_cast hSk_lo
      have h2 : (S.card : ℤ) ≤ (s : ℤ) - 2 := by omega
      nlinarith only [h1, h2]
    zify [show 3 ≤ 3 * s by omega, show S.card ≤ s by omega]
    nlinarith only [hnn]
  omega

/-- Case `a = 0` (`|S| = s - 1`): builds a CDS of size `≤ Δ`, giving `2s ≤ Ls G`. -/
lemma delZ_k_a0_close (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) {s Δ : ℕ} (hs : 14 ≤ s) (hΔ5 : 5 ≤ Δ) (hΔ_sub4 : Δ ≤ s - 4)
    (hI2 : 2 * Δ * (Δ * (Δ - 1)) < (Δ - 2) * ((s - 1) * (s - 2)))
    (hn : Fintype.card V = 2 * s + Δ)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (S : Finset V) (hzS : z ∉ S) (hScard : S.card = s - 1)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin s)
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    (2 * s : ℝ) ≤ Ls G := by
  classical
  let fib : Fin s → Finset V := fun i =>
    Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = i)
  have hfib_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin s)) fib := by
    intro i _ j _ hij
    change Disjoint (fib i) (fib j)
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [fib, mem_filter, mem_univ, true_and] at hw1 hw2
    exact hij (hw1.choose_spec.symm.trans hw2.choose_spec)
  have hfib_ne : ∀ i : Fin s, 1 ≤ (fib i).card := by
    intro i; obtain ⟨u, hu⟩ := hf i
    exact Finset.card_pos.mpr ⟨u.1, mem_filter.mpr ⟨mem_univ u.1, u.2, hu⟩⟩
  have hunion_eq : (Finset.univ.biUnion fib) ∪ insert z S = Finset.univ := by
    ext w; simp only [mem_union, mem_biUnion, mem_univ, true_and, mem_insert, iff_true]
    by_cases hwz : w = z
    · exact Or.inr (Or.inl hwz)
    · by_cases hwS : w ∈ S
      · exact Or.inr (Or.inr hwS)
      · exact Or.inl ⟨f ⟨w, hwz, hwS⟩, mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩, rfl⟩⟩
  have hdisj_zS : Disjoint (Finset.univ.biUnion fib) (insert z S) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [mem_biUnion, mem_univ, true_and, fib, mem_filter] at hw1
    obtain ⟨_, ⟨hwz, hwS⟩, _⟩ := hw1
    rcases mem_insert.mp hw2 with rfl | hwS'
    · exact hwz rfl
    · exact hwS hwS'
  have hsum_fib : ∑ i : Fin s, (fib i).card = s + Δ := by
    have h := congrArg Finset.card hunion_eq
    rw [card_union_of_disjoint hdisj_zS, card_biUnion hfib_disj, card_insert_of_notMem hzS,
        card_univ] at h
    omega
  let I1 : Finset (Fin s) := Finset.univ.filter (fun i => (fib i).card = 1)
  let I2 : Finset (Fin s) := Finset.univ.filter (fun i => 2 ≤ (fib i).card)
  have hI_disj : Disjoint I1 I2 := by
    rw [Finset.disjoint_left]; intro i h1 h2; simp only [I1, I2, mem_filter] at h1 h2; omega
  have hI_un : I1 ∪ I2 = Finset.univ := by
    ext i; simp only [mem_union, I1, I2, mem_filter, mem_univ, true_and, iff_true]
    have := hfib_ne i; omega
  have hI_part : I1.card + I2.card = s := by
    have := congrArg Finset.card hI_un
    rw [card_union_of_disjoint hI_disj, card_univ, Fintype.card_fin] at this
    exact this
  let W1 : Finset V := I1.biUnion fib
  let R : Finset V := I2.biUnion fib
  have hW1_card : W1.card = I1.card := by
    rw [card_biUnion (hfib_disj.subset (subset_univ _))]
    calc ∑ i ∈ I1, (fib i).card = ∑ _i ∈ I1, 1 := Finset.sum_congr rfl fun i hi => (mem_filter.mp hi).2
      _ = I1.card := by rw [sum_const, smul_eq_mul, mul_one]
  have hR_ge : 2 * I2.card ≤ R.card := by
    rw [card_biUnion (hfib_disj.subset (subset_univ _))]
    calc 2 * I2.card = ∑ _i ∈ I2, 2 := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ i ∈ I2, (fib i).card := Finset.sum_le_sum fun i hi => (mem_filter.mp hi).2
  have hW1_R_sum : W1.card + R.card = s + Δ := by
    rw [card_biUnion (hfib_disj.subset (subset_univ _)), card_biUnion (hfib_disj.subset (subset_univ _)),
        ← Finset.sum_union hI_disj, hI_un]
    exact hsum_fib
  have hR_le : R.card ≤ 2 * Δ := by omega
  have hW1_ne : W1.Nonempty := by
    have hcap : Δ ≤ s - 4 := hΔ_sub4
    exact Finset.card_pos.mp (by omega)
  have hfib_le : ∀ i : Fin s, (fib i).card ≤ Δ + 1 := by
    intro i
    have hother : s - 1 ≤ ∑ j ∈ Finset.univ.erase i, (fib j).card := by
      calc s - 1 = ∑ _j ∈ Finset.univ.erase i, 1 := by
            rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        _ ≤ _ := Finset.sum_le_sum fun j _ => hfib_ne j
    have hsplit := Finset.add_sum_erase Finset.univ (fun j => (fib j).card) (mem_univ i)
    omega
  have hw1_full : ∀ w ∈ W1, ∀ u ∈ insert z S, G.Adj w u := by
    intro w hw
    simp only [W1, mem_biUnion, I1, mem_filter, mem_univ, true_and] at hw
    obtain ⟨i, hi1, hwi⟩ := hw
    obtain ⟨⟨hwz, hwS⟩, hfw⟩ := (mem_filter.mp hwi).2
    have hsub : G.neighborFinset w ⊆ insert z S := by
      intro x hx
      have hadj : G.Adj w x := (G.mem_neighborFinset w x).mp hx
      by_cases hxz : x = z
      · exact hxz ▸ mem_insert_self z S
      · by_cases hxS : x ∈ S
        · exact mem_insert_of_mem hxS
        · exfalso
          have hxi : x ∈ fib i :=
            mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨w, hwz, hwS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfw⟩
          have hpair : ({w, x} : Finset V) ⊆ fib i := by
            intro y hy; rcases mem_insert.mp hy with rfl | hy'
            · exact hwi
            · rw [mem_singleton.mp hy']; exact hxi
          have h2 : 2 ≤ (fib i).card := by
            have := card_le_card hpair; rw [card_pair hadj.ne] at this; exact this
          omega
    have hcard_eq : (G.neighborFinset w).card = (insert z S).card := by
      have h1 := card_le_card hsub
      have h2 := hrest w hwz
      rw [← G.card_neighborFinset_eq_degree] at h2
      rw [card_insert_of_notMem hzS, hScard] at h1 ⊢
      omega
    have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
    intro u hu
    rw [← heq] at hu
    exact (G.mem_neighborFinset w u).mp hu
  have hR_degS : ∀ v ∈ R, s - Δ - 1 ≤ (G.neighborFinset v ∩ S).card := by
    intro v hv
    simp only [R, mem_biUnion, I2, mem_filter, mem_univ, true_and] at hv
    obtain ⟨i, _, hvi⟩ := hv
    obtain ⟨⟨hvz, hvS⟩, hfv⟩ := (mem_filter.mp hvi).2
    have hsub : G.neighborFinset v ⊆ ((fib i).erase v) ∪ insert z (G.neighborFinset v ∩ S) := by
      intro x hx
      have hadj : G.Adj v x := (G.mem_neighborFinset v x).mp hx
      by_cases hxz : x = z
      · exact mem_union_right _ (hxz.symm ▸ mem_insert_self z _)
      · by_cases hxS : x ∈ S
        · exact mem_union_right _ (mem_insert_of_mem (mem_inter.mpr ⟨hx, hxS⟩))
        · refine mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm, ?_⟩)
          exact mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨v, hvz, hvS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfv⟩
    have hdeg := hrest v hvz
    rw [← G.card_neighborFinset_eq_degree] at hdeg
    have hle := card_le_card hsub
    have h1 := card_union_le ((fib i).erase v) (insert z (G.neighborFinset v ∩ S))
    have h2 := card_insert_le z (G.neighborFinset v ∩ S)
    rw [card_erase_of_mem hvi] at h1
    have h3 := hfib_le i
    omega
  have hmiss : ∀ v ∈ R, (S.filter (fun a => ¬ G.Adj a v)).card ≤ Δ := by
    intro v hv
    have h1 := hR_degS v hv
    have h2 : (S.filter (fun a => G.Adj a v)) = G.neighborFinset v ∩ S := by
      ext a; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
    have h3 := Finset.card_filter_add_card_filter_not (s := S) (p := fun a => G.Adj a v)
    rw [h2, hScard] at h3
    omega
  have hineq : R.card * (Δ * (Δ - 1)) < (Δ - 3 + 1) * (S.card * (S.card - 1)) := by
    have hle1 : R.card * (Δ * (Δ - 1)) ≤ 2 * Δ * (Δ * (Δ - 1)) := Nat.mul_le_mul_right _ hR_le
    rw [hScard, show Δ - 3 + 1 = Δ - 2 by omega, show s - 1 - 1 = s - 2 by omega]
    omega
  obtain ⟨x₁, hx₁S, x₂, hx₂S, _, hM⟩ := exists_ordered_pair_avg G S S R (Subset.refl S) hmiss hineq
  let M := R.filter (fun b => ¬ G.Adj x₁ b ∧ ¬ G.Adj x₂ b)
  have hM_card : M.card ≤ Δ - 3 := hM
  obtain ⟨w₁, hw₁⟩ := hW1_ne
  have hcap : Δ ≤ s - 4 := hΔ_sub4
  have hpick_ex : ∀ v ∈ M, ∃ y ∈ S, G.Adj v y := by
    intro v hv
    have hpos : 0 < (G.neighborFinset v ∩ S).card := by
      have := hR_degS v (mem_filter.mp hv).1; omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
    exact ⟨y, (mem_inter.mp hy).2, (G.mem_neighborFinset v y).mp (mem_inter.mp hy).1⟩
  let pick : V → V := fun v => if h : v ∈ M then (hpick_ex v h).choose else x₁
  have hpick_S : ∀ v ∈ M, pick v ∈ S := fun v hv => by
    dsimp only [pick]; rw [dif_pos hv]; exact (hpick_ex v hv).choose_spec.1
  have hpick_adj : ∀ v ∈ M, G.Adj v (pick v) := fun v hv => by
    dsimp only [pick]; rw [dif_pos hv]; exact (hpick_ex v hv).choose_spec.2
  let D0 : Finset V := {w₁, x₁, x₂}
  let D : Finset V := D0 ∪ M.image pick
  have hD_card : D.card ≤ Δ := by
    have h1 := card_union_le D0 (M.image pick)
    have hD0 : D0.card ≤ 3 := by
      calc ({w₁, x₁, x₂} : Finset V).card ≤ ({x₁, x₂} : Finset V).card + 1 := card_insert_le _ _
        _ ≤ ({x₂} : Finset V).card + 1 + 1 := by have := card_insert_le x₁ {x₂}; omega
        _ = 3 := by simp
    have h2 := card_image_le (s := M) (f := pick)
    change (D0 ∪ M.image pick).card ≤ Δ
    omega
  have hD_conn : IsConnectedSet G D := by
    have hD0_conn : IsConnectedSet G D0 := by
      have h0 : IsConnectedSet G ({w₁} : Finset V) := ⟨⟨w₁, mem_singleton_self w₁⟩, fun x hx y hy => by
        rw [mem_singleton.mp hx, mem_singleton.mp hy]; exact rIn_refl G _ (mem_singleton_self w₁)⟩
      have h1 : IsConnectedSet G (insert x₁ {w₁}) :=
        isConnectedSet_insert_of_adj G h0 (mem_singleton_self w₁) (hw1_full w₁ hw₁ x₁ (mem_insert_of_mem hx₁S)).symm
      have h2 : IsConnectedSet G (insert x₂ (insert x₁ {w₁})) :=
        isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self w₁))
          (hw1_full w₁ hw₁ x₂ (mem_insert_of_mem hx₂S)).symm
      convert h2 using 1; ext a; simp [D0]; tauto
    refine isConnectedSet_union_of_each_adj G hD0_conn fun e he => ?_
    obtain ⟨v, hvM, rfl⟩ := mem_image.mp he
    exact ⟨w₁, by simp [D0], Or.inr (hw1_full w₁ hw₁ _ (mem_insert_of_mem (hpick_S v hvM))).symm⟩
  have hD_dom : IsDomSet G D := by
    intro v
    by_cases hvz : v = z
    · exact ⟨w₁, mem_union_left _ (by simp [D0]), by
        rw [hvz]; exact mem_insert_of_mem ((G.mem_neighborFinset z w₁).mpr (hw1_full w₁ hw₁ z (mem_insert_self z S)).symm)⟩
    · by_cases hvS : v ∈ S
      · exact ⟨w₁, mem_union_left _ (by simp [D0]),
          mem_insert_of_mem ((G.mem_neighborFinset v w₁).mpr (hw1_full w₁ hw₁ v (mem_insert_of_mem hvS)).symm)⟩
      · have hvin : v ∈ W1 ∪ R := by
          have : v ∈ Finset.univ.biUnion fib := by
            have := hunion_eq ▸ mem_univ v
            rcases mem_union.mp this with h1 | h2
            · exact h1
            · exfalso; rcases mem_insert.mp h2 with rfl | hS; exact hvz rfl; exact hvS hS
          obtain ⟨i, _, hvi⟩ := mem_biUnion.mp this
          by_cases h1 : (fib i).card = 1
          · exact mem_union_left _ (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, h1⟩, hvi⟩)
          · have := hfib_ne i
            exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, by omega⟩, hvi⟩)
        rcases mem_union.mp hvin with hvW1 | hvR
        · exact ⟨x₁, mem_union_left _ (by simp [D0]),
            mem_insert_of_mem ((G.mem_neighborFinset v x₁).mpr (hw1_full v hvW1 x₁ (mem_insert_of_mem hx₁S)))⟩
        · by_cases ha1 : G.Adj x₁ v
          · exact ⟨x₁, mem_union_left _ (by simp [D0]),
              mem_insert_of_mem ((G.mem_neighborFinset v x₁).mpr ha1.symm)⟩
          · by_cases ha2 : G.Adj x₂ v
            · exact ⟨x₂, mem_union_left _ (by simp [D0]),
                mem_insert_of_mem ((G.mem_neighborFinset v x₂).mpr ha2.symm)⟩
            · have hvM : v ∈ M := mem_filter.mpr ⟨hvR, ha1, ha2⟩
              exact ⟨pick v, mem_union_right _ (mem_image_of_mem pick hvM),
                mem_insert_of_mem ((G.mem_neighborFinset v (pick v)).mpr (hpick_adj v hvM))⟩
  have hls := ls_ge_of_cds G D hD_conn hD_dom
  have hle : (2 * s : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * s ≤ Fintype.card V - D.card by omega)
  exact le_trans hle hls

/-- Unified tight-case CDS builder for `Δ = 2a` (`R = ∅`, `a ≥ 3`) and `Δ = 2a + 1` (`|R| = 2`, `a ≥ 2`). -/
lemma delZ_tight_cds_close (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s Δ a : ℕ}
    (hs : 14 ≤ s) (hΔ_sub4 : Δ ≤ s - 4) (ha : 2 ≤ a)
    (hn : Fintype.card V = 2 * s + Δ)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (S W1 R : Finset V)
    (hzS : z ∉ S) (hzW1 : z ∉ W1)
    (hpart : ∀ v : V, v = z ∨ v ∈ S ∨ v ∈ W1 ∨ v ∈ R)
    (hScard : S.card = s - 1 + a)
    (hW1_N : ∀ w ∈ W1, (G.neighborFinset w).erase z ⊆ S)
    (b₁ : V) (hb₁W1 : b₁ ∈ W1) (hb₁z : ¬ G.Adj z b₁)
    (x₁ x₂ : V) (hx₁ : x₁ ∈ G.neighborFinset b₁ ∩ S) (hx₂ : x₂ ∈ G.neighborFinset b₁ ∩ S)
    (hx₁R : ∀ r ∈ R, G.Adj x₁ r)
    (hM_le : ((W1.erase b₁).filter (fun w => ¬ G.Adj x₁ w ∧ ¬ G.Adj x₂ w)).card + a + 3 ≤ Δ) :
    (2 * s : ℝ) ≤ Ls G := by
  classical
  let Nb1 := G.neighborFinset b₁ ∩ S
  have hNb1_eq : Nb1 = G.neighborFinset b₁ := by
    ext v; simp only [Nb1, mem_inter, and_iff_left_iff_imp]
    intro hv
    have hvz : v ≠ z := fun h => hb₁z (h ▸ (G.mem_neighborFinset b₁ v).mp hv).symm
    exact hW1_N b₁ hb₁W1 (mem_erase.mpr ⟨hvz, hv⟩)
  have hNb1_card : s ≤ Nb1.card := by
    rw [hNb1_eq, G.card_neighborFinset_eq_degree]
    exact hrest b₁ (fun h => hzW1 (h ▸ hb₁W1))
  have hSdiff_card : (S \ Nb1).card ≤ a - 1 := by
    have hsub : Nb1 ⊆ S := inter_subset_right
    have := Finset.card_sdiff_of_subset hsub
    omega
  have hcap : Δ ≤ s - 4 := hΔ_sub4
  let M := (W1.erase b₁).filter (fun w => ¬ G.Adj x₁ w ∧ ¬ G.Adj x₂ w)
  have hM_card : M.card + a + 3 ≤ Δ := hM_le
  have hpickM_ex : ∀ w ∈ M, ∃ y ∈ Nb1, G.Adj w y := by
    intro w hw
    have hwW1 : w ∈ W1 := (mem_erase.mp (mem_filter.mp hw).1).2
    have hwz : w ≠ z := fun h => hzW1 (h ▸ hwW1)
    have hNwS : s - 1 ≤ (G.neighborFinset w ∩ S).card := by
      have h1 : (G.neighborFinset w).erase z ⊆ G.neighborFinset w ∩ S := fun u hu =>
        mem_inter.mpr ⟨(mem_erase.mp hu).2, hW1_N w hwW1 hu⟩
      have h2 := card_le_card h1
      have h3 := hrest w hwz
      rw [← G.card_neighborFinset_eq_degree] at h3
      have h4 : (G.neighborFinset w).card - 1 ≤ ((G.neighborFinset w).erase z).card := by
        by_cases hm : z ∈ G.neighborFinset w
        · rw [card_erase_of_mem hm]
        · rw [erase_eq_of_notMem hm]; omega
      omega
    have hinter : 0 < ((G.neighborFinset w ∩ S) ∩ Nb1).card := by
      have hu : (G.neighborFinset w ∩ S) ∪ Nb1 ⊆ S := union_subset inter_subset_right inter_subset_right
      have h1 := card_le_card hu
      have h2 := card_union_add_card_inter (G.neighborFinset w ∩ S) Nb1
      omega
    obtain ⟨y, hy⟩ := card_pos.mp hinter
    exact ⟨y, (mem_inter.mp hy).2, (G.mem_neighborFinset w y).mp (mem_inter.mp (mem_inter.mp hy).1).1⟩
  let pickM : V → V := fun w => if h : w ∈ M then (hpickM_ex w h).choose else x₁
  have hpickM_Nb1 : ∀ w ∈ M, pickM w ∈ Nb1 := fun w hw => by
    dsimp only [pickM]; rw [dif_pos hw]; exact (hpickM_ex w hw).choose_spec.1
  have hpickM_adj : ∀ w ∈ M, G.Adj w (pickM w) := fun w hw => by
    dsimp only [pickM]; rw [dif_pos hw]; exact (hpickM_ex w hw).choose_spec.2
  let D0 : Finset V := {b₁, x₁, x₂}
  have hD0_conn : IsConnectedSet G D0 := by
    have h0 : IsConnectedSet G ({b₁} : Finset V) := ⟨⟨b₁, mem_singleton_self b₁⟩, fun u hu v hv => by
      rw [mem_singleton.mp hu, mem_singleton.mp hv]; exact rIn_refl G _ (mem_singleton_self b₁)⟩
    have h1 : IsConnectedSet G (insert x₁ {b₁}) :=
      isConnectedSet_insert_of_adj G h0 (mem_singleton_self b₁) ((G.mem_neighborFinset b₁ x₁).mp (mem_inter.mp hx₁).1).symm
    have h2 : IsConnectedSet G (insert x₂ (insert x₁ {b₁})) :=
      isConnectedSet_insert_of_adj G h1 (mem_insert_of_mem (mem_singleton_self b₁))
        ((G.mem_neighborFinset b₁ x₂).mp (mem_inter.mp hx₂).1).symm
    convert h2 using 1; ext u; simp [D0]; tauto
  let D1 : Finset V := D0 ∪ M.image pickM
  have hD1_conn : IsConnectedSet G D1 := by
    refine isConnectedSet_union_of_each_adj G hD0_conn fun e he => ?_
    obtain ⟨w, hwM, rfl⟩ := mem_image.mp he
    exact ⟨b₁, by simp [D0], Or.inr ((G.mem_neighborFinset b₁ _).mp (mem_inter.mp (hpickM_Nb1 w hwM)).1).symm⟩
  have hD1_dom_W1R : ∀ u ∈ W1 ∪ R, ∃ d ∈ D1, u = d ∨ G.Adj u d := by
    intro u hu
    rcases mem_union.mp hu with huW1 | huR
    · by_cases hub : u = b₁
      · exact ⟨b₁, mem_union_left _ (by simp [D0]), Or.inl hub⟩
      · by_cases ha1 : G.Adj x₁ u
        · exact ⟨x₁, mem_union_left _ (by simp [D0]), Or.inr ha1.symm⟩
        · by_cases ha2 : G.Adj x₂ u
          · exact ⟨x₂, mem_union_left _ (by simp [D0]), Or.inr ha2.symm⟩
          · have huM : u ∈ M := mem_filter.mpr ⟨mem_erase.mpr ⟨hub, huW1⟩, ha1, ha2⟩
            exact ⟨pickM u, mem_union_right _ (mem_image_of_mem pickM huM), Or.inr (hpickM_adj u huM)⟩
    · exact ⟨x₁, mem_union_left _ (by simp [D0]), Or.inr (hx₁R u huR).symm⟩
  have hpickS_ex : ∀ x ∈ S \ Nb1, ∃ y : V, G.Adj x y ∧ ∃ d ∈ D1, y = d ∨ G.Adj y d := by
    intro x hx
    have hxS : x ∈ S := (mem_sdiff.mp hx).1
    have hxz : x ≠ z := fun h => hzS (h ▸ hxS)
    by_cases hWR : ∃ w ∈ W1 ∪ R, G.Adj x w
    · obtain ⟨w, hw, hxw⟩ := hWR
      exact ⟨w, hxw, hD1_dom_W1R w hw⟩
    · push Not at hWR
      have hNxS : s - 1 ≤ (G.neighborFinset x ∩ S).card := by
        have h1 : (G.neighborFinset x).erase z ⊆ G.neighborFinset x ∩ S := by
          intro u hu
          have huz : u ≠ z := (mem_erase.mp hu).1
          have hxu : G.Adj x u := (G.mem_neighborFinset x u).mp (mem_erase.mp hu).2
          refine mem_inter.mpr ⟨(mem_erase.mp hu).2, ?_⟩
          rcases hpart u with rfl | huS | huW1 | huR
          · exact absurd rfl huz
          · exact huS
          · exact absurd hxu (hWR u (mem_union_left _ huW1))
          · exact absurd hxu (hWR u (mem_union_right _ huR))
        have h2 := card_le_card h1
        have h3 := hrest x hxz
        rw [← G.card_neighborFinset_eq_degree] at h3
        have h4 : (G.neighborFinset x).card - 1 ≤ ((G.neighborFinset x).erase z).card := by
          by_cases hm : z ∈ G.neighborFinset x
          · rw [card_erase_of_mem hm]
          · rw [erase_eq_of_notMem hm]; omega
        omega
      have hinter : 0 < ((G.neighborFinset x ∩ S) ∩ Nb1).card := by
        have hu : (G.neighborFinset x ∩ S) ∪ Nb1 ⊆ S := union_subset inter_subset_right inter_subset_right
        have h1 := card_le_card hu
        have h2 := card_union_add_card_inter (G.neighborFinset x ∩ S) Nb1
        omega
      obtain ⟨y, hy⟩ := card_pos.mp hinter
      have hyNb1 : y ∈ Nb1 := (mem_inter.mp hy).2
      have hxy : G.Adj x y := (G.mem_neighborFinset x y).mp (mem_inter.mp (mem_inter.mp hy).1).1
      exact ⟨y, hxy, b₁, mem_union_left _ (by simp [D0]), Or.inr ((G.mem_neighborFinset b₁ y).mp (mem_inter.mp hyNb1).1).symm⟩
  let pickS : V → V := fun x => if h : x ∈ S \ Nb1 then (hpickS_ex x h).choose else b₁
  have hpickS_adj : ∀ x ∈ S \ Nb1, G.Adj x (pickS x) := fun x hx => by
    dsimp only [pickS]; rw [dif_pos hx]; exact (hpickS_ex x hx).choose_spec.1
  have hpickS_D1 : ∀ x ∈ S \ Nb1, ∃ d ∈ D1, pickS x = d ∨ G.Adj (pickS x) d := fun x hx => by
    dsimp only [pickS]; rw [dif_pos hx]; exact (hpickS_ex x hx).choose_spec.2
  let D2 : Finset V := D1 ∪ (S \ Nb1).image pickS
  have hD2_conn : IsConnectedSet G D2 := by
    refine isConnectedSet_union_of_each_adj G hD1_conn fun e he => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.mp he
    exact hpickS_D1 x hx
  have hD2_dom_ne_z : ∀ v : V, v ≠ z → ∃ d ∈ D2, v = d ∨ G.Adj v d := by
    intro v hvz
    rcases hpart v with rfl | hvS | hvW1 | hvR
    · exact absurd rfl hvz
    · by_cases hvN : v ∈ Nb1
      · exact ⟨b₁, mem_union_left _ (mem_union_left _ (by simp [D0])),
          Or.inr ((G.mem_neighborFinset b₁ v).mp (mem_inter.mp hvN).1).symm⟩
      · have hvs : v ∈ S \ Nb1 := mem_sdiff.mpr ⟨hvS, hvN⟩
        exact ⟨pickS v, mem_union_right _ (mem_image_of_mem pickS hvs), Or.inr (hpickS_adj v hvs)⟩
    · obtain ⟨d, hd, h⟩ := hD1_dom_W1R v (mem_union_left _ hvW1)
      exact ⟨d, mem_union_left _ hd, h⟩
    · obtain ⟨d, hd, h⟩ := hD1_dom_W1R v (mem_union_right _ hvR)
      exact ⟨d, mem_union_left _ hd, h⟩
  have hz_nbr : ∃ vz : V, G.Adj z vz := by
    have hne : z ≠ b₁ := fun h => hzW1 (h ▸ hb₁W1)
    obtain ⟨p⟩ := hConn z b₁
    cases p with
    | nil => exact absurd rfl hne
    | cons hadj _ => exact ⟨_, hadj⟩
  obtain ⟨vz, hvz_adj⟩ := hz_nbr
  have hvz_ne : vz ≠ z := hvz_adj.ne.symm
  let D : Finset V := insert vz D2
  have hD_conn : IsConnectedSet G D := by
    obtain ⟨d, hd, rfl | hadj⟩ := hD2_dom_ne_z vz hvz_ne
    · dsimp only [D]; rw [insert_eq_of_mem hd]; exact hD2_conn
    · exact isConnectedSet_insert_of_adj G hD2_conn hd hadj
  have hD_dom : IsDomSet G D := by
    intro v
    by_cases hvz : v = z
    · exact ⟨vz, mem_insert_self vz D2, by rw [hvz]; exact mem_insert_of_mem ((G.mem_neighborFinset z vz).mpr hvz_adj)⟩
    · obtain ⟨d, hd, rfl | hadj⟩ := hD2_dom_ne_z v hvz
      · exact ⟨v, mem_insert_of_mem hd, mem_insert_self v _⟩
      · exact ⟨d, mem_insert_of_mem hd, mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hadj)⟩
  have hD_card : D.card ≤ Δ := by
    have hD0 : D0.card ≤ 3 := by
      calc ({b₁, x₁, x₂} : Finset V).card ≤ ({x₁, x₂} : Finset V).card + 1 := card_insert_le _ _
        _ ≤ ({x₂} : Finset V).card + 1 + 1 := by have := card_insert_le x₁ {x₂}; omega
        _ = 3 := by simp
    have h1 := card_insert_le vz D2
    have h2 := card_union_le D1 ((S \ Nb1).image pickS)
    have h3 := card_union_le D0 (M.image pickM)
    have h4 := card_image_le (s := M) (f := pickM)
    have h5 := card_image_le (s := S \ Nb1) (f := pickS)
    change D.card ≤ Δ
    dsimp only [D, D2, D1] at h1 h2 h3 ⊢
    omega
  have hls := ls_ge_of_cds G D hD_conn hD_dom
  have hle : (2 * s : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * s ≤ Fintype.card V - D.card by omega)
  exact le_trans hle hls

/-- Case `k ≥ s` (`S.card = s - 1 + a`, `a ≥ 1`, `5 ≤ Δ ≤ dCapDelZ s`):
closes BOTH the wide regime `2a + 2 ≤ Δ` AND the tight regimes `Δ = 2a`, `Δ = 2a + 1`. -/
lemma delZ_k_ge_s_close [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s Δ a : ℕ}
    (hs : 14 ≤ s) (hΔ5 : 5 ≤ Δ) (hΔ_sub4 : Δ ≤ s - 4)
    (hI3ineq : Δ = 2 * a → 3 ≤ a → (s + a) * (a * (a - 1)) < (a - 2) * (s * (s - 1)))
    (hI5ineq : Δ = 2 * a + 1 → 3 ≤ a → (s + a - 2) * a < (s - 2 * a - 2) * (s - 1))
    (hHoa : ∀ (W S_W : Finset V), W.Nonempty → Disjoint W S_W → z ∉ W → z ∉ S_W →
      (∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W) →
      s + 3 ≤ W.card + Δ → 2 * S_W.card + 4 ≤ 2 * s + Δ → False)
    (ha1 : 1 ≤ a)
    (hn : Fintype.card V = 2 * s + Δ)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hdz : G.degree z < s)
    (hLs : Ls G < 2 * (s : ℝ))
    (S : Finset V) (hzS : z ∉ S) (hScard : S.card = s - 1 + a)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    False := by
  classical
  let fib : Fin (S.card + 1) → Finset V := fun i =>
    Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = i)
  have hfib_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (S.card + 1))) fib := by
    intro i _ j _ hij
    change Disjoint (fib i) (fib j)
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [fib, mem_filter, mem_univ, true_and] at hw1 hw2
    exact hij (hw1.choose_spec.symm.trans hw2.choose_spec)
  have hfib_ne : ∀ i, 1 ≤ (fib i).card := by
    intro i; obtain ⟨u, hu⟩ := hf i
    exact Finset.card_pos.mpr ⟨u.1, mem_filter.mpr ⟨mem_univ u.1, u.2, hu⟩⟩
  have hunion_eq : (Finset.univ.biUnion fib) ∪ insert z S = Finset.univ := by
    ext w; simp only [mem_union, mem_biUnion, mem_univ, true_and, mem_insert, iff_true]
    by_cases hwz : w = z
    · exact Or.inr (Or.inl hwz)
    · by_cases hwS : w ∈ S
      · exact Or.inr (Or.inr hwS)
      · exact Or.inl ⟨f ⟨w, hwz, hwS⟩, mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩, rfl⟩⟩
  have hdisj_zS : Disjoint (Finset.univ.biUnion fib) (insert z S) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [mem_biUnion, mem_univ, true_and, fib, mem_filter] at hw1
    obtain ⟨_, ⟨hwz, hwS⟩, _⟩ := hw1
    rcases mem_insert.mp hw2 with rfl | hwS'
    · exact hwz rfl
    · exact hwS hwS'
  have hsum_fib : ∑ i : Fin (S.card + 1), (fib i).card = s + Δ - a := by
    have h := congrArg Finset.card hunion_eq
    rw [card_union_of_disjoint hdisj_zS, card_biUnion hfib_disj, card_insert_of_notMem hzS,
        card_univ] at h
    omega
  let I1 : Finset (Fin (S.card + 1)) := Finset.univ.filter (fun i => (fib i).card = 1)
  let I2 : Finset (Fin (S.card + 1)) := Finset.univ.filter (fun i => 2 ≤ (fib i).card)
  have hI_disj : Disjoint I1 I2 := by
    rw [Finset.disjoint_left]; intro i h1 h2; simp only [I1, I2, mem_filter] at h1 h2; omega
  have hI_un : I1 ∪ I2 = Finset.univ := by
    ext i; simp only [mem_union, I1, I2, mem_filter, mem_univ, true_and, iff_true]
    have := hfib_ne i; omega
  have hI_part : I1.card + I2.card = s + a := by
    have h1 := congrArg Finset.card hI_un
    rw [card_union_of_disjoint hI_disj, card_univ, Fintype.card_fin] at h1
    omega
  let W1 : Finset V := I1.biUnion fib
  let R : Finset V := I2.biUnion fib
  have hW1_card : W1.card = I1.card := by
    rw [card_biUnion (hfib_disj.subset (subset_univ _))]
    calc ∑ i ∈ I1, (fib i).card = ∑ _i ∈ I1, 1 := Finset.sum_congr rfl fun i hi => (mem_filter.mp hi).2
      _ = I1.card := by rw [sum_const, smul_eq_mul, mul_one]
  have hR_ge : 2 * I2.card ≤ R.card := by
    rw [card_biUnion (hfib_disj.subset (subset_univ _))]
    calc 2 * I2.card = ∑ _i ∈ I2, 2 := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ i ∈ I2, (fib i).card := Finset.sum_le_sum fun i hi => (mem_filter.mp hi).2
  have hW1_R_sum : W1.card + R.card = s + Δ - a := by
    rw [card_biUnion (hfib_disj.subset (subset_univ _)), card_biUnion (hfib_disj.subset (subset_univ _)),
        ← Finset.sum_union hI_disj, hI_un]
    exact hsum_fib
  have h2a_le : 2 * a ≤ Δ := by omega
  have hW1_lb : s + 3 * a ≤ W1.card + Δ := by omega
  have hzW1 : z ∉ W1 := by
    intro h; simp only [W1, mem_biUnion, fib, mem_filter] at h
    obtain ⟨_, _, _, ⟨hz, _⟩, _⟩ := h; exact hz rfl
  have hdisj_W1S : Disjoint W1 S := by
    rw [Finset.disjoint_left]; intro w hw hS
    simp only [W1, mem_biUnion, fib, mem_filter] at hw
    obtain ⟨_, _, _, ⟨_, hnS⟩, _⟩ := hw; exact hnS hS
  have hW1_N : ∀ w ∈ W1, (G.neighborFinset w).erase z ⊆ S := by
    intro w hw u hu
    have huz : u ≠ z := (mem_erase.mp hu).1
    have hwu : G.Adj w u := (G.mem_neighborFinset w u).mp (mem_erase.mp hu).2
    simp only [W1, mem_biUnion, I1, mem_filter, mem_univ, true_and] at hw
    obtain ⟨i, hi1, hwi⟩ := hw
    obtain ⟨⟨hwz, hwS⟩, hfw⟩ := (mem_filter.mp hwi).2
    by_contra huS
    have hui : u ∈ fib i := mem_filter.mpr ⟨mem_univ u, ⟨huz, huS⟩, (hno ⟨w, hwz, hwS⟩ ⟨u, huz, huS⟩ hwu).symm.trans hfw⟩
    have hpair : ({w, u} : Finset V) ⊆ fib i := by
      intro y hy; rcases mem_insert.mp hy with rfl | hy'
      · exact hwi
      · rw [mem_singleton.mp hy']; exact hui
    have := card_le_card hpair; rw [card_pair hwu.ne] at this; omega
  have hcap : Δ ≤ s - 4 := hΔ_sub4
  by_cases hwide : 2 * a + 2 ≤ Δ
  · have hW1_ne : W1.Nonempty := card_pos.mp (by omega)
    exact hHoa W1 S hW1_ne hdisj_W1S hzW1 hzS hW1_N (by omega) (by omega)
  · have hpart : ∀ v : V, v = z ∨ v ∈ S ∨ v ∈ W1 ∨ v ∈ R := by
      intro v
      by_cases hvz : v = z
      · exact Or.inl hvz
      · by_cases hvS : v ∈ S
        · exact Or.inr (Or.inl hvS)
        · have hv_fib : v ∈ Finset.univ.biUnion fib := by
            have := hunion_eq ▸ mem_univ v
            rcases mem_union.mp this with h1 | h2
            · exact h1
            · exfalso; rcases mem_insert.mp h2 with rfl | hS; exact hvz rfl; exact hvS hS
          obtain ⟨i, _, hvi⟩ := mem_biUnion.mp hv_fib
          by_cases h1 : (fib i).card = 1
          · exact Or.inr (Or.inr (Or.inl (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, h1⟩, hvi⟩)))
          · have := hfib_ne i
            exact Or.inr (Or.inr (Or.inr (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, by omega⟩, hvi⟩)))
    have hW1_ge_s : s ≤ W1.card := by omega
    have hb1_ex : ∃ b₁ ∈ W1, ¬ G.Adj z b₁ := by
      by_contra hall; push Not at hall
      have hsub : W1 ⊆ G.neighborFinset z := fun w hw => (G.mem_neighborFinset z w).mpr (hall w hw)
      have hle := card_le_card hsub
      rw [G.card_neighborFinset_eq_degree] at hle
      omega
    obtain ⟨b₁, hb₁W1, hb₁z⟩ := hb1_ex
    let Nb1 := G.neighborFinset b₁ ∩ S
    have hNb1_eq : Nb1 = G.neighborFinset b₁ := by
      ext v; simp only [Nb1, mem_inter, and_iff_left_iff_imp]
      intro hv
      have hvz : v ≠ z := fun h => hb₁z (h ▸ (G.mem_neighborFinset b₁ v).mp hv).symm
      exact hW1_N b₁ hb₁W1 (mem_erase.mpr ⟨hvz, hv⟩)
    have hNb1_card : s ≤ Nb1.card := by
      rw [hNb1_eq, G.card_neighborFinset_eq_degree]
      exact hrest b₁ (fun h => hzW1 (h ▸ hb₁W1))
    have hmiss_W1 : ∀ w ∈ W1.erase b₁, (Nb1.filter (fun x => ¬ G.Adj x w)).card ≤ a := by
      intro w hw
      have hwW1 : w ∈ W1 := (mem_erase.mp hw).2
      have hwz : w ≠ z := fun h => hzW1 (h ▸ hwW1)
      have hNwS : s - 1 ≤ (G.neighborFinset w ∩ S).card := by
        have h1 : (G.neighborFinset w).erase z ⊆ G.neighborFinset w ∩ S := fun u hu =>
          mem_inter.mpr ⟨(mem_erase.mp hu).2, hW1_N w hwW1 hu⟩
        have h2 := card_le_card h1
        have h3 := hrest w hwz; rw [← G.card_neighborFinset_eq_degree] at h3
        have h4 : (G.neighborFinset w).card - 1 ≤ ((G.neighborFinset w).erase z).card := by
          by_cases hm : z ∈ G.neighborFinset w
          · rw [card_erase_of_mem hm]
          · rw [erase_eq_of_notMem hm]; omega
        omega
      have hsub : Nb1.filter (fun x => ¬ G.Adj x w) ⊆ S.filter (fun x => ¬ G.Adj x w) :=
        filter_subset_filter _ inter_subset_right
      have h1 := card_le_card hsub
      have h2 : S.filter (fun x => G.Adj x w) = G.neighborFinset w ∩ S := by
        ext x; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
      have h3 := Finset.card_filter_add_card_filter_not (s := S) (p := fun x => G.Adj x w)
      rw [h2, hScard] at h3
      omega
    by_cases heven : Δ = 2 * a
    · have ha3 : 3 ≤ a := by omega
      have hR_empty : R = ∅ := card_eq_zero.mp (by omega)
      have hW1_eq : W1.card = s + a := by omega
      have hI3 := hI3ineq heven ha3
      have hineq : (W1.erase b₁).card * (a * (a - 1)) < (a - 3 + 1) * (Nb1.card * (Nb1.card - 1)) := by
        have h1 : (W1.erase b₁).card ≤ s + a := by rw [card_erase_of_mem hb₁W1]; omega
        have h2 : s * (s - 1) ≤ Nb1.card * (Nb1.card - 1) :=
          Nat.mul_le_mul hNb1_card (Nat.sub_le_sub_right hNb1_card 1)
        have h3 : (W1.erase b₁).card * (a * (a - 1)) ≤ (s + a) * (a * (a - 1)) := Nat.mul_le_mul_right _ h1
        have h4 : (a - 2) * (s * (s - 1)) ≤ (a - 2) * (Nb1.card * (Nb1.card - 1)) := Nat.mul_le_mul_left _ h2
        rw [show a - 3 + 1 = a - 2 by omega]; omega
      obtain ⟨x₁, hx₁, x₂, hx₂, _, hM⟩ :=
        exists_ordered_pair_avg G Nb1 Nb1 (W1.erase b₁) (Subset.refl Nb1) hmiss_W1 hineq
      have hls := delZ_tight_cds_close G hConn z hs hΔ_sub4 (by omega) hn hrest S W1 R hzS hzW1 hpart
        hScard hW1_N b₁ hb₁W1 hb₁z x₁ x₂ hx₁ hx₂ (fun r hr => by rw [hR_empty] at hr; exact absurd hr (notMem_empty r))
        (by omega)
      linarith
    · have hodd : Δ = 2 * a + 1 := by omega
      have ha2 : 2 ≤ a := by omega
      have hI2_card : I2.card = 1 := by
        have hR_eq : R.card = I2.card + 1 := by omega
        rcases Nat.eq_zero_or_pos I2.card with h0 | hpos
        · have hempty : I2 = ∅ := Finset.card_eq_zero.mp h0
          have hz : R = ∅ := by dsimp only [R]; rw [hempty, Finset.biUnion_empty]
          rw [hz] at hR_eq
          simp only [Finset.card_empty] at hR_eq
          omega
        · omega
      have hR_card : R.card = 2 := by omega
      have hW1_eq : W1.card = s + a - 1 := by omega
      obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hI2_card
      have hR_eq_fib : R = fib i0 := by dsimp only [R]; rw [hi0, Finset.singleton_biUnion]
      obtain ⟨rx, ry, hrxry, hR_pair⟩ := Finset.card_eq_two.mp hR_card
      have hrx_R : rx ∈ R := by rw [hR_pair]; simp
      have hry_R : ry ∈ R := by rw [hR_pair]; simp
      have hR_miss : ∀ r ∈ R, (S.filter (fun x => ¬ G.Adj x r)).card ≤ a + 1 := by
        intro r hr
        have hri : r ∈ fib i0 := hR_eq_fib ▸ hr
        obtain ⟨⟨hrz, hrS⟩, hfr⟩ := (mem_filter.mp hri).2
        have hsub : G.neighborFinset r ⊆ (R.erase r) ∪ insert z (G.neighborFinset r ∩ S) := by
          intro u hu
          have hru : G.Adj r u := (G.mem_neighborFinset r u).mp hu
          by_cases huz : u = z
          · exact mem_union_right _ (huz.symm ▸ mem_insert_self z _)
          · by_cases huS : u ∈ S
            · exact mem_union_right _ (mem_insert_of_mem (mem_inter.mpr ⟨hu, huS⟩))
            · refine mem_union_left _ (mem_erase.mpr ⟨hru.ne.symm, ?_⟩)
              rw [hR_eq_fib]
              exact mem_filter.mpr ⟨mem_univ u, ⟨huz, huS⟩, (hno ⟨r, hrz, hrS⟩ ⟨u, huz, huS⟩ hru).symm.trans hfr⟩
        have hdeg := hrest r hrz; rw [← G.card_neighborFinset_eq_degree] at hdeg
        have hle := card_le_card hsub
        have h1 := card_union_le (R.erase r) (insert z (G.neighborFinset r ∩ S))
        have h2 := card_insert_le z (G.neighborFinset r ∩ S)
        rw [card_erase_of_mem hr, hR_card] at h1
        have h3 : S.filter (fun x => G.Adj x r) = G.neighborFinset r ∩ S := by
          ext x; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
        have h4 := Finset.card_filter_add_card_filter_not (s := S) (p := fun x => G.Adj x r)
        rw [h3, hScard] at h4
        omega
      let T : Finset V := Nb1 ∩ G.neighborFinset rx ∩ G.neighborFinset ry
      have hT_sub : T ⊆ Nb1 := Subset.trans inter_subset_left inter_subset_left
      have hT_card : s - 2 * a - 2 ≤ T.card := by
        have h1 : S \ T ⊆ (S \ Nb1) ∪ S.filter (fun x => ¬ G.Adj x rx) ∪ S.filter (fun x => ¬ G.Adj x ry) := by
          intro x hx
          have hxS : x ∈ S := (mem_sdiff.mp hx).1
          have hxT : x ∉ T := (mem_sdiff.mp hx).2
          by_cases hxN : x ∈ Nb1
          · by_cases hax : G.Adj x rx
            · by_cases hay : G.Adj x ry
              · exfalso; exact hxT (mem_inter.mpr ⟨mem_inter.mpr ⟨hxN, (G.mem_neighborFinset rx x).mpr hax.symm⟩,
                  (G.mem_neighborFinset ry x).mpr hay.symm⟩)
              · exact mem_union_right _ (mem_filter.mpr ⟨hxS, hay⟩)
            · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hxS, hax⟩))
          · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hxS, hxN⟩))
        have hle := card_le_card h1
        have hu1 := card_union_le ((S \ Nb1) ∪ S.filter (fun x => ¬ G.Adj x rx)) (S.filter (fun x => ¬ G.Adj x ry))
        have hu2 := card_union_le (S \ Nb1) (S.filter (fun x => ¬ G.Adj x rx))
        have hs2 := Finset.card_sdiff_of_subset (Subset.trans hT_sub inter_subset_right : T ⊆ S)
        have hmx := hR_miss rx hrx_R
        have hmy := hR_miss ry hry_R
        have hNb1_le : Nb1.card ≤ S.card := card_le_card inter_subset_right
        have hT_le : T.card ≤ S.card := card_le_card (Subset.trans hT_sub inter_subset_right)
        have hA : (S \ Nb1).card ≤ a - 1 := by
          have hcard : (S \ Nb1).card = S.card - Nb1.card :=
            Finset.card_sdiff_of_subset (inter_subset_right : Nb1 ⊆ S)
          have hmono : S.card - Nb1.card ≤ S.card - s := Nat.sub_le_sub_left hNb1_card S.card
          have hval : S.card - s = a - 1 := by omega
          omega
        have hB : (S.filter (fun x => ¬ G.Adj x rx)).card ≤ a + 1 := hmx
        have hC : (S.filter (fun x => ¬ G.Adj x ry)).card ≤ a + 1 := hmy
        have hu2' : ((S \ Nb1) ∪ S.filter (fun x => ¬ G.Adj x rx)).card
            ≤ (S \ Nb1).card + (S.filter (fun x => ¬ G.Adj x rx)).card := hu2
        have hu1' : ((S \ Nb1) ∪ S.filter (fun x => ¬ G.Adj x rx)
              ∪ S.filter (fun x => ¬ G.Adj x ry)).card
            ≤ ((S \ Nb1) ∪ S.filter (fun x => ¬ G.Adj x rx)).card
              + (S.filter (fun x => ¬ G.Adj x ry)).card := hu1
        have hST : (S \ T).card ≤ 3 * a + 1 := by omega
        rw [hs2] at hST
        have hS3 : S.card = s - 1 + a := hScard
        omega
      have hpair_ex : ∃ x₁ ∈ T, ∃ x₂ ∈ Nb1, x₁ ≠ x₂ ∧
          ((W1.erase b₁).filter (fun w => ¬ G.Adj x₁ w ∧ ¬ G.Adj x₂ w)).card ≤ a - 2 := by
        by_cases ha2_eq : a = 2
        · let Bz := (W1.erase b₁).filter (fun w => G.Adj z w)
          have hBz_card : Bz.card ≤ s - 1 := by
            have hsub : Bz ⊆ G.neighborFinset z := fun w hw => (G.mem_neighborFinset z w).mpr (mem_filter.mp hw).2
            have := card_le_card hsub; rw [G.card_neighborFinset_eq_degree] at this; omega
          have hmiss_Bz : ∀ w ∈ Bz, (Nb1.filter (fun x => ¬ G.Adj x w)).card ≤ 2 := fun w hw => by
            have := hmiss_W1 w (mem_filter.mp hw).1; omega
          have hineq : Bz.card * (2 * (2 - 1)) < (0 + 1) * (T.card * (Nb1.card - 1)) := by
            have h1 : 2 < T.card := by omega
            have h2 : Bz.card ≤ Nb1.card - 1 := by omega
            have h3 : Bz.card * 2 ≤ (Nb1.card - 1) * 2 := Nat.mul_le_mul_right 2 h2
            have h4 : 2 * (Nb1.card - 1) < T.card * (Nb1.card - 1) :=
              Nat.mul_lt_mul_of_pos_right h1 (by omega)
            omega
          obtain ⟨x₁, hx₁T, x₂, hx₂N, hne, hBz0⟩ :=
            exists_ordered_pair_avg G T Nb1 Bz hT_sub hmiss_Bz hineq
          refine ⟨x₁, hx₁T, x₂, hx₂N, hne, ?_⟩
          rw [ha2_eq]; simp only [Nat.sub_self, Nat.le_zero, card_eq_zero]
          rw [Finset.eq_empty_iff_forall_notMem]
          intro w hw
          simp only [mem_filter] at hw
          obtain ⟨hwW, ha1', ha2'⟩ := hw
          by_cases hzw : G.Adj z w
          · have : w ∈ Bz.filter (fun b => ¬ G.Adj x₁ b ∧ ¬ G.Adj x₂ b) :=
              mem_filter.mpr ⟨mem_filter.mpr ⟨hwW, hzw⟩, ha1', ha2'⟩
            have hpos := card_pos.mpr ⟨w, this⟩; omega
          · have hwW1 : w ∈ W1 := (mem_erase.mp hwW).2
            have hwz : w ≠ z := fun h => hzW1 (h ▸ hwW1)
            have hNw_sub : G.neighborFinset w ⊆ S := fun u hu => by
              have huz : u ≠ z := fun h => hzw (h ▸ (G.mem_neighborFinset w u).mp hu).symm
              exact hW1_N w hwW1 (mem_erase.mpr ⟨huz, hu⟩)
            have hNw_card : s ≤ (G.neighborFinset w).card := by
              rw [G.card_neighborFinset_eq_degree]; exact hrest w hwz
            have hpair_sub : ({x₁, x₂} : Finset V) ⊆ S \ G.neighborFinset w := by
              intro u hu
              rcases mem_insert.mp hu with rfl | hu'
              · exact mem_sdiff.mpr ⟨(inter_subset_right : Nb1 ⊆ S) (hT_sub hx₁T),
                  fun hm => ha1' ((G.mem_neighborFinset w u).mp hm).symm⟩
              · rw [mem_singleton.mp hu']
                exact mem_sdiff.mpr ⟨(inter_subset_right : Nb1 ⊆ S) hx₂N,
                  fun hm => ha2' ((G.mem_neighborFinset w x₂).mp hm).symm⟩
            have h1 := card_le_card hpair_sub
            rw [card_pair hne, Finset.card_sdiff_of_subset hNw_sub, hScard] at h1
            omega
        · have ha3 : 3 ≤ a := by omega
          have hI5 := hI5ineq hodd ha3
          have hineq : (W1.erase b₁).card * (a * (a - 1)) < (a - 2 + 1) * (T.card * (Nb1.card - 1)) := by
            have h1 : (W1.erase b₁).card = s + a - 2 := by rw [card_erase_of_mem hb₁W1]; omega
            have h2 : (s - 2 * a - 2) * (s - 1) ≤ T.card * (Nb1.card - 1) :=
              Nat.mul_le_mul hT_card (Nat.sub_le_sub_right hNb1_card 1)
            have h3 : (s + a - 2) * a * (a - 1) < (s - 2 * a - 2) * (s - 1) * (a - 1) :=
              Nat.mul_lt_mul_of_pos_right hI5 (by omega)
            have h4 : (s - 2 * a - 2) * (s - 1) * (a - 1) ≤ T.card * (Nb1.card - 1) * (a - 1) :=
              Nat.mul_le_mul_right _ h2
            rw [h1, show a - 2 + 1 = a - 1 by omega]
            nlinarith only [h3, h4]
          exact exists_ordered_pair_avg G T Nb1 (W1.erase b₁) hT_sub hmiss_W1 hineq
      obtain ⟨x₁, hx₁T, x₂, hx₂N, _, hM⟩ := hpair_ex
      have hx₁R : ∀ r ∈ R, G.Adj x₁ r := by
        intro r hr
        have hr2 : r = rx ∨ r = ry := by
          rw [hR_pair] at hr
          rcases mem_insert.mp hr with h | h
          · exact Or.inl h
          · exact Or.inr (mem_singleton.mp h)
        rcases hr2 with h | h
        · rw [h]
          exact ((G.mem_neighborFinset rx x₁).mp (mem_inter.mp (mem_inter.mp hx₁T).1).2).symm
        · rw [h]
          exact ((G.mem_neighborFinset ry x₁).mp (mem_inter.mp hx₁T).2).symm
      have hls := delZ_tight_cds_close G hConn z hs hΔ_sub4 ha2 hn hrest S W1 R hzS hzW1 hpart
        hScard hW1_N b₁ hb₁W1 hb₁z x₁ x₂ (hT_sub hx₁T) hx₂N hx₁R (by omega)
      linarith

end WOWII190
