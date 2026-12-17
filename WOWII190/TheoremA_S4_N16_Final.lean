import WOWII190.DeadLeafPlus2_Rooted
import WOWII190.DeadLeafPlus2_DoubleStar
import WOWII190.Absorption

/-!
# `TheoremA_S4_N16_Final.lean` — Unconditional `s = 4, n = 16` Closure (`0 sorry`)

Proves `theoremA_s4_n16_uncond`:
For any connected graph `G` on `16` vertices with `δ(G) ≥ 4` and `Ls G < 8`, `G` is traceable.
In fact, we prove `(8 : ℝ) ≤ Ls G` unconditionally in all regimes:
1. If `∃ v₀, 5 ≤ G.degree v₀`: `DeadLeafPlus2_Rooted.deadLeaf_ls_ge_8_of_minDeg4_deg5_16`.
2. Else `G` is `4`-regular (`∀ v, G.degree v = 4`).
   - If `∃ x y, G.Adj x y ∧ Disjoint (G.neighborFinset x) (G.neighborFinset y)`:
     `DeadLeafPlus2_DoubleStar.deadLeaf_ls_ge_8_of_minDeg4_triangleFreeEdge_16`.
   - In fact, `fourReg_16_ls_ge_8` proves `(8 : ℝ) ≤ Ls G` for EVERY connected `4`-regular graph
     on `16` vertices via connected dominating sets (`Absorption.cds_absorption`) split by the
     maximum distance from an arbitrary root `x₀ : V` (`≤ 2`, `= 3`, or `≥ 4`).
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Section 1: Generic CDS & Degree-Counting Helpers -/

private lemma card_insert_le_add {α : Type*} [DecidableEq α] (x : α) (s : Finset α) {k : ℕ}
    (h : s.card ≤ k) : (insert x s).card ≤ k + 1 :=
  (Finset.card_insert_le x s).trans (Nat.add_le_add_right h 1)

/-- If `D` is nonempty and connected, and every vertex outside `D` not adjacent to `D`
lies in `R'`, with `D.card + R'.card ≤ 8` on `16` vertices, then `8 ≤ Ls G`. -/
private lemma ls_ge_8_of_cds_sup (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hn16 : Fintype.card V = 16)
    (D R' : Finset V) (hDne : D.Nonempty) (hDconn : (G.induce (D : Set V)).Connected)
    (hR' : ∀ v : V, v ∉ D → (∀ u ∈ D, ¬ G.Adj u v) → v ∈ R')
    (hcard : D.card + R'.card ≤ 8) :
    (8 : ℝ) ≤ Ls G := by
  let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
  have hsub : R ⊆ R' := fun v hv =>
    hR' v (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2 (Finset.mem_filter.mp hv).2
  have hle : R.card ≤ R'.card := Finset.card_le_card hsub
  have h8 : 8 ≤ Fintype.card V - D.card - R.card := by omega
  exact (show (8 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h8).trans
    (cds_absorption G hConn D hDne hDconn)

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

/-! ## Section 2: `4`-Regular `n = 16` via Distance Split (`≤ 2`, `= 3`, `≥ 4`) -/

private lemma fourReg_16_case1 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (h4reg : ∀ v : V, G.degree v = 4) (hn16 : Fintype.card V = 16)
    (x₀ : V) (hdist2 : ∀ y : V, ∃ p : G.Walk x₀ y, p.length ≤ 2) :
    (8 : ℝ) ≤ Ls G := by
  let D := insert x₀ (G.neighborFinset x₀)
  have hDne : D.Nonempty := ⟨x₀, Finset.mem_insert_self _ _⟩
  have hDconn : (G.induce (D : Set V)).Connected :=
    connected_insert_star G x₀ (G.neighborFinset x₀) fun u hu => (G.mem_neighborFinset x₀ u).mp hu
  have hx0_not : x₀ ∉ G.neighborFinset x₀ := fun h =>
    G.loopless.irrefl x₀ ((G.mem_neighborFinset x₀ x₀).mp h)
  have hDcard : D.card = 5 := by
    dsimp [D]; rw [Finset.card_insert_of_notMem hx0_not, G.card_neighborFinset_eq_degree, h4reg x₀]
  refine ls_ge_8_of_cds_sup G hConn hn16 D ∅ hDne hDconn ?_ (by simp [hDcard])
  intro v hvD hno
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
      | cons _ _ => simp at hp

private lemma fourReg_16_case2 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (h4reg : ∀ v : V, G.degree v = 4) (hn16 : Fintype.card V = 16)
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
  have hR_card : R.card = 6 := by
    dsimp [R]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hn16, hS_card]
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
  by_cases hR'4 : R'.card ≤ 4
  · exact ls_ge_8_of_cds_sup G hConn hn16 D₀ R' hD₀_ne hD₀_conn hR'_undom (by omega)
  by_cases hR'5 : R'.card = 5
  · have hdiff_card : (R \ R').card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hR'_sub, hR_card, hR'5]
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
    by_cases hw_hit2 : ∃ w ∈ W₀, 2 ≤ (G.neighborFinset w ∩ R').card
    · obtain ⟨w, hwW, hw2⟩ := hw_hit2
      obtain ⟨d, hd, hdw⟩ := hW₀_adj_D₀ w hwW
      let D := insert w D₀
      have hDconn := connected_insert_of_adj G D₀ hD₀_conn w d hd hdw
      have hDcard : D.card ≤ 5 := card_insert_le_add w D₀ hD₀_card
      let R'' := R' \ G.neighborFinset w
      have hR''_card : R''.card ≤ 3 := by
        have h1 := Finset.card_sdiff_add_card_inter R' (G.neighborFinset w)
        rw [Finset.inter_comm] at h1
        dsimp only [R'']; omega
      refine ls_ge_8_of_cds_sup G hConn hn16 D R'' ⟨w, Finset.mem_insert_self _ _⟩ hDconn ?_ (by omega)
      intro z hzD hno
      have hzR' := hR'_undom z (fun h => hzD (Finset.mem_insert_of_mem h))
        (fun d' hd' => hno d' (Finset.mem_insert_of_mem hd'))
      exact Finset.mem_sdiff.mpr ⟨hzR', fun hzN =>
        hno w (Finset.mem_insert_self _ _) ((G.mem_neighborFinset w z).mp hzN)⟩
    by_cases hr0_hit2 : 2 ≤ (G.neighborFinset r₀ ∩ R').card
    · obtain ⟨d, hd, hdr0⟩ := hr₀_adj_D₀
      let D := insert r₀ D₀
      have hDconn := connected_insert_of_adj G D₀ hD₀_conn r₀ d hd hdr0
      have hDcard : D.card ≤ 5 := card_insert_le_add r₀ D₀ hD₀_card
      let R'' := R' \ G.neighborFinset r₀
      have hR''_card : R''.card ≤ 3 := by
        have h1 := Finset.card_sdiff_add_card_inter R' (G.neighborFinset r₀)
        rw [Finset.inter_comm] at h1
        dsimp only [R'']; omega
      refine ls_ge_8_of_cds_sup G hConn hn16 D R'' ⟨r₀, Finset.mem_insert_self _ _⟩ hDconn ?_ (by omega)
      intro z hzD hno
      have hzR' := hR'_undom z (fun h => hzD (Finset.mem_insert_of_mem h))
        (fun d' hd' => hno d' (Finset.mem_insert_of_mem hd'))
      exact Finset.mem_sdiff.mpr ⟨hzR', fun hzN =>
        hno r₀ (Finset.mem_insert_self _ _) ((G.mem_neighborFinset r₀ z).mp hzN)⟩
    push Not at hw_hit2 hr0_hit2
    have hW_le1 : ∀ w ∈ W₀, (G.neighborFinset w ∩ R').card ≤ 1 := fun w hw => by have := hw_hit2 w hw; omega
    have hr0_le1 : (G.neighborFinset r₀ ∩ R').card ≤ 1 := by omega
    by_cases hex_deg4 : ∃ r₁ ∈ R', (G.neighborFinset r₁ ∩ R').card = 4
    · obtain ⟨r₁, hr₁R', hr₁4⟩ := hex_deg4
      have hr₁_all : R'.erase r₁ ⊆ G.neighborFinset r₁ ∩ R' := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm.subset
        · intro z hz
          exact Finset.mem_erase.mpr ⟨fun heq => by
            subst heq
            exact G.loopless.irrefl z ((G.mem_neighborFinset z z).mp (Finset.mem_inter.mp hz).1),
            (Finset.mem_inter.mp hz).2⟩
        · rw [Finset.card_erase_of_mem hr₁R', hR'5, hr₁4]
      have hR'_not_univ : R' ≠ Finset.univ := fun heq => by
        have := congrArg Finset.card heq; rw [Finset.card_univ, hn16, hR'5] at this; omega
      obtain ⟨r₂, hr₂R', t, ht_not, hr₂t⟩ :=
        exists_edge_out_of_finset G hConn R' ⟨r₁, hr₁R'⟩ hR'_not_univ
      have ht_in : t ∈ W₀ ∪ {r₀} := by
        have ht_nbr := hR'_nbr r₂ hr₂R' ((G.mem_neighborFinset r₂ t).mpr hr₂t)
        rcases Finset.mem_union.mp ht_nbr with htR | htW
        · rw [hR_eq, Finset.mem_insert] at htR
          rcases htR with rfl | htR'
          · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
          · exact absurd htR' ht_not
        · exact Finset.mem_union_left _ htW
      have ht_adj_D₀ : ∃ d ∈ D₀, G.Adj d t := by
        rcases Finset.mem_union.mp ht_in with htW | htr0
        · exact hW₀_adj_D₀ t htW
        · rw [Finset.mem_singleton.mp htr0]; exact hr₀_adj_D₀
      obtain ⟨d, hd, hdt⟩ := ht_adj_D₀
      let D₁ := insert t D₀
      have hD₁_conn := connected_insert_of_adj G D₀ hD₀_conn t d hd hdt
      let D₂ := insert r₂ D₁
      have hD₂_conn := connected_insert_of_adj G D₁ hD₁_conn r₂ t (Finset.mem_insert_self _ _) hr₂t.symm
      let D := insert r₁ D₂
      have hD_conn : (G.induce (D : Set V)).Connected := by
        by_cases h12 : r₁ = r₂
        · dsimp only [D]
          rw [Finset.insert_eq_of_mem (h12 ▸ Finset.mem_insert_self _ _)]; exact hD₂_conn
        · have hr₁r₂ : G.Adj r₂ r₁ := by
            have hmem := hr₁_all (Finset.mem_erase.mpr ⟨Ne.symm h12, hr₂R'⟩)
            exact ((G.mem_neighborFinset r₁ r₂).mp (Finset.mem_inter.mp hmem).1).symm
          exact connected_insert_of_adj G D₂ hD₂_conn r₁ r₂ (Finset.mem_insert_self _ _) hr₁r₂
      have hD_card : D.card ≤ 7 :=
        card_insert_le_add r₁ D₂ (card_insert_le_add r₂ D₁ (card_insert_le_add t D₀ hD₀_card))
      refine ls_ge_8_of_cds_sup G hConn hn16 D ∅ ⟨r₁, Finset.mem_insert_self _ _⟩ hD_conn ?_ (by simp; omega)
      intro z hzD hno
      exfalso
      have hzR' := hR'_undom z (fun h => hzD (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))))
        (fun d' hd' => hno d' (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hd'))))
      have hzr₁ : z ≠ r₁ := fun h => hzD (h ▸ Finset.mem_insert_self _ _)
      have hmem := hr₁_all (Finset.mem_erase.mpr ⟨hzr₁, hzR'⟩)
      exact hno r₁ (Finset.mem_insert_self _ _) ((G.mem_neighborFinset r₁ z).mp (Finset.mem_inter.mp hmem).1)
    by_cases hex_r1 : ∃ r₁ ∈ R', (∃ w ∈ W₀, G.Adj w r₁) ∧ 2 ≤ (G.neighborFinset r₁ ∩ R').card
    · obtain ⟨r₁, hr₁R', ⟨w, hwW, hwr₁⟩, hr₁2⟩ := hex_r1
      obtain ⟨d, hd, hdw⟩ := hW₀_adj_D₀ w hwW
      let D₁ := insert w D₀
      have hD₁_conn := connected_insert_of_adj G D₀ hD₀_conn w d hd hdw
      let D := insert r₁ D₁
      have hD_conn := connected_insert_of_adj G D₁ hD₁_conn r₁ w (Finset.mem_insert_self _ _) hwr₁
      have hD_card : D.card ≤ 6 :=
        card_insert_le_add r₁ D₁ (card_insert_le_add w D₀ hD₀_card)
      let R'' := R' \ insert r₁ (G.neighborFinset r₁ ∩ R')
      have hR''_card : R''.card ≤ 2 := by
        have hr₁_not : r₁ ∉ G.neighborFinset r₁ ∩ R' := fun h =>
          G.loopless.irrefl r₁ ((G.mem_neighborFinset r₁ r₁).mp (Finset.mem_inter.mp h).1)
        have hsub : insert r₁ (G.neighborFinset r₁ ∩ R') ⊆ R' :=
          Finset.insert_subset hr₁R' Finset.inter_subset_right
        have h1 := Finset.card_sdiff_add_card_inter R' (insert r₁ (G.neighborFinset r₁ ∩ R'))
        rw [Finset.inter_eq_right.mpr hsub, Finset.card_insert_of_notMem hr₁_not] at h1
        dsimp only [R'']; omega
      refine ls_ge_8_of_cds_sup G hConn hn16 D R'' ⟨r₁, Finset.mem_insert_self _ _⟩ hD_conn ?_ (by omega)
      intro z hzD hno
      have hzR' := hR'_undom z (fun h => hzD (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))
        (fun d' hd' => hno d' (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hd')))
      refine Finset.mem_sdiff.mpr ⟨hzR', fun hmem => ?_⟩
      rcases Finset.mem_insert.mp hmem with rfl | hN
      · exact hzD (Finset.mem_insert_self _ _)
      · exact hno r₁ (Finset.mem_insert_self _ _) ((G.mem_neighborFinset r₁ z).mp (Finset.mem_inter.mp hN).1)
    push Not at hex_deg4 hex_r1
    exfalso
    have hR'_sub_R_split : ∀ r ∈ R', G.neighborFinset r ⊆ R' ∪ {r₀} ∪ W₀ := fun r hr z hz => by
      have hz' := hR'_nbr r hr hz
      rcases Finset.mem_union.mp hz' with hzR | hzW
      · rw [hR_eq, Finset.mem_insert] at hzR
        rcases hzR with rfl | hzR'
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hzR')
      · exact Finset.mem_union_right _ hzW
    have hr0_not_R' : r₀ ∉ R' := (Finset.mem_sdiff.mp hr₀_mem).2
    have hdisj1 : Disjoint R' ({r₀} : Finset V) := Finset.disjoint_singleton_right.mpr hr0_not_R'
    have hdisj2 : Disjoint R' W₀ := Finset.disjoint_of_subset_left hR'_sub hRW₀_disj
    have hdisj3 : Disjoint ({r₀} : Finset V) W₀ :=
      Finset.disjoint_singleton_left.mpr (Finset.disjoint_left.mp hRW₀_disj hr₀R)
    have hsplit_r : ∀ r ∈ R',
        (G.neighborFinset r ∩ R').card + (G.neighborFinset r ∩ ({r₀} : Finset V)).card +
        (G.neighborFinset r ∩ W₀).card = 4 := fun r hr =>
      deg4_split_three G (h4reg r) hdisj1 hdisj2 hdisj3 (hR'_sub_R_split r hr)
    let R'_noW := R'.filter (fun r => (G.neighborFinset r ∩ W₀).card = 0)
    have hnoW_sub : R'_noW ⊆ G.neighborFinset r₀ ∩ R' := fun r hr => by
      have hrR' := (Finset.mem_filter.mp hr).1
      have hrW0 := (Finset.mem_filter.mp hr).2
      have hsp := hsplit_r r hrR'
      have hle3 : (G.neighborFinset r ∩ R').card ≤ 3 := by
        have hlt := hex_deg4 r hrR'
        have hle4 : (G.neighborFinset r ∩ R').card ≤ 4 := by
          have := Finset.card_le_card (Finset.inter_subset_right : G.neighborFinset r ∩ R' ⊆ R')
          omega
        omega
      have hr_r0_pos : 1 ≤ (G.neighborFinset r ∩ ({r₀} : Finset V)).card := by omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hr_r0_pos
      rw [Finset.mem_inter, Finset.mem_singleton] at hz
      rw [hz.2] at hz
      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset r₀ r).mpr ((G.mem_neighborFinset r r₀).mp hz.1).symm, hrR'⟩
    have hnoW_card : R'_noW.card ≤ 1 := (Finset.card_le_card hnoW_sub).trans hr0_le1
    have hposW_card : 4 ≤ (R' \ R'_noW).card := by
      have hsub : R'_noW ⊆ R' := Finset.filter_subset _ R'
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hR'5]; omega
    have hposW_ge2 : ∀ r ∈ R' \ R'_noW, 2 ≤ (G.neighborFinset r ∩ W₀).card := fun r hr => by
      have hrR' := (Finset.mem_sdiff.mp hr).1
      have hne0 : (G.neighborFinset r ∩ W₀).card ≠ 0 := fun h0 =>
        (Finset.mem_sdiff.mp hr).2 (Finset.mem_filter.mpr ⟨hrR', h0⟩)
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne0)
      rw [Finset.mem_inter] at hw
      have hlt2 : (G.neighborFinset r ∩ R').card < 2 :=
        hex_r1 r hrR' ⟨w, hw.2, ((G.mem_neighborFinset r w).mp hw.1).symm⟩
      have hle1_r0 : (G.neighborFinset r ∩ ({r₀} : Finset V)).card ≤ 1 :=
        (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
      have hsp := hsplit_r r hrR'
      omega
    have hsum_lo : 8 ≤ ∑ r ∈ R', (G.neighborFinset r ∩ W₀).card := by
      have h1 : 8 ≤ ∑ r ∈ R' \ R'_noW, (G.neighborFinset r ∩ W₀).card := by
        have h2 : ∑ _r ∈ R' \ R'_noW, 2 ≤ ∑ r ∈ R' \ R'_noW, (G.neighborFinset r ∩ W₀).card :=
          Finset.sum_le_sum hposW_ge2
        simp at h2; omega
      exact h1.trans (Finset.sum_le_sum_of_subset Finset.sdiff_subset)
    have hsum_hi : ∑ w ∈ W₀, (G.neighborFinset w ∩ R').card ≤ 6 := by
      calc ∑ w ∈ W₀, (G.neighborFinset w ∩ R').card
          ≤ ∑ _w ∈ W₀, 1 := Finset.sum_le_sum hW_le1
        _ = 6 := by simp [hW₀_card]
    rw [sum_inter_card_eq G R' W₀] at hsum_lo
    omega
  · have hR'_card_le : R'.card ≤ 6 := (Finset.card_le_card hR'_sub).trans hR_card.le
    have hR'6 : R'.card = 6 := by omega
    have hR'_eq_R : R' = R := Finset.eq_of_subset_of_card_le hR'_sub (by rw [hR_card, hR'6])
    have hR_nbr : ∀ r ∈ R, G.neighborFinset r ⊆ R ∪ W₀ := fun r hr =>
      hR'_nbr r (hR'_eq_R ▸ hr)
    by_cases hex_deg4 : ∃ r₀ ∈ R, (G.neighborFinset r₀ ∩ R).card = 4
    · obtain ⟨r₀, hr₀R, hr₀4⟩ := hex_deg4
      let C₀ := insert r₀ (G.neighborFinset r₀ ∩ R)
      have hr₀_not : r₀ ∉ G.neighborFinset r₀ ∩ R := fun h =>
        G.loopless.irrefl r₀ ((G.mem_neighborFinset r₀ r₀).mp (Finset.mem_inter.mp h).1)
      have hC₀_card : C₀.card = 5 := by
        dsimp [C₀]; rw [Finset.card_insert_of_notMem hr₀_not, hr₀4]
      have hC₀_sub_R : C₀ ⊆ R := Finset.insert_subset hr₀R Finset.inter_subset_right
      by_cases hex_edge : ∃ r₁ ∈ C₀, ∃ w₁ ∈ W₀, G.Adj w₁ r₁
      · obtain ⟨r₁, hr₁C₀, w₁, hw₁W, hw₁r₁⟩ := hex_edge
        obtain ⟨d, hd, hdw₁⟩ := hW₀_adj_D₀ w₁ hw₁W
        let D₁ := insert w₁ D₀
        have hD₁_conn := connected_insert_of_adj G D₀ hD₀_conn w₁ d hd hdw₁
        let D₂ := insert r₁ D₁
        have hD₂_conn := connected_insert_of_adj G D₁ hD₁_conn r₁ w₁ (Finset.mem_insert_self _ _) hw₁r₁
        let D := insert r₀ D₂
        have hD_conn : (G.induce (D : Set V)).Connected := by
          by_cases h01 : r₀ = r₁
          · dsimp only [D]
            rw [Finset.insert_eq_of_mem (h01 ▸ Finset.mem_insert_self _ _)]; exact hD₂_conn
          · have hr₁_in_N : r₁ ∈ G.neighborFinset r₀ ∩ R := by
              rcases Finset.mem_insert.mp hr₁C₀ with h | h
              · exact absurd h.symm h01
              · exact h
            have hr₁r₀ : G.Adj r₁ r₀ := ((G.mem_neighborFinset r₀ r₁).mp (Finset.mem_inter.mp hr₁_in_N).1).symm
            exact connected_insert_of_adj G D₂ hD₂_conn r₀ r₁ (Finset.mem_insert_self _ _) hr₁r₀
        have hD_card : D.card ≤ 7 :=
          card_insert_le_add r₀ D₂ (card_insert_le_add r₁ D₁ (card_insert_le_add w₁ D₀ hD₀_card))
        let R'' := R \ C₀
        have hR''_card : R''.card = 1 := by
          dsimp [R'']; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hC₀_sub_R, hR_card, hC₀_card]
        refine ls_ge_8_of_cds_sup G hConn hn16 D R'' ⟨r₀, Finset.mem_insert_self _ _⟩ hD_conn ?_ (by omega)
        intro z hzD hno
        have hzR : z ∈ R := hR'_eq_R ▸ hR'_undom z (fun h => hzD (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))))
          (fun d' hd' => hno d' (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hd'))))
        refine Finset.mem_sdiff.mpr ⟨hzR, fun hzC₀ => ?_⟩
        rcases Finset.mem_insert.mp hzC₀ with rfl | hzN
        · exact hzD (Finset.mem_insert_self _ _)
        · exact hno r₀ (Finset.mem_insert_self _ _) ((G.mem_neighborFinset r₀ z).mp (Finset.mem_inter.mp hzN).1)
      · push Not at hex_edge
        have hC₀_nbr_R : ∀ r₁ ∈ C₀, G.neighborFinset r₁ ⊆ R := fun r₁ hr₁ z hz => by
          rcases Finset.mem_union.mp (hR_nbr r₁ (hC₀_sub_R hr₁) hz) with hzR | hzW
          · exact hzR
          · exact absurd ((G.mem_neighborFinset r₁ z).mp hz).symm (hex_edge r₁ hr₁ z hzW)
        have hC₀_not_univ : C₀ ≠ Finset.univ := fun h => by
          have := congrArg Finset.card h; rw [Finset.card_univ, hn16, hC₀_card] at this; omega
        obtain ⟨r₁, hr₁C₀, z₀, hz₀_notC₀, hr₁z₀⟩ :=
          exists_edge_out_of_finset G hConn C₀ ⟨r₀, Finset.mem_insert_self _ _⟩ hC₀_not_univ
        have hz₀R : z₀ ∈ R := hC₀_nbr_R r₁ hr₁C₀ ((G.mem_neighborFinset r₁ z₀).mpr hr₁z₀)
        have hR_not_univ : R ≠ Finset.univ := fun h => by
          have := congrArg Finset.card h; rw [Finset.card_univ, hn16, hR_card] at this; omega
        obtain ⟨z₁, hz₁R, w₁, hw₁_notR, hz₁w₁⟩ :=
          exists_edge_out_of_finset G hConn R ⟨r₀, hr₀R⟩ hR_not_univ
        have hw₁W : w₁ ∈ W₀ := by
          rcases Finset.mem_union.mp (hR_nbr z₁ hz₁R ((G.mem_neighborFinset z₁ w₁).mpr hz₁w₁)) with h | h
          · exact absurd h hw₁_notR
          · exact h
        have hz₁_eq : z₁ = z₀ := by
          by_contra hne
          have hz₁_in_C₀ : z₁ ∈ C₀ := by
            by_contra hz₁_notC₀
            have h1 : (R \ C₀).card = 1 := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hC₀_sub_R, hR_card, hC₀_card]
            obtain ⟨u0, hu0⟩ := Finset.card_eq_one.mp h1
            have hz0m : z₀ ∈ R \ C₀ := Finset.mem_sdiff.mpr ⟨hz₀R, hz₀_notC₀⟩
            have hz1m : z₁ ∈ R \ C₀ := Finset.mem_sdiff.mpr ⟨hz₁R, hz₁_notC₀⟩
            rw [hu0, Finset.mem_singleton] at hz0m hz1m
            exact hne (hz1m.trans hz0m.symm)
          exact hex_edge z₁ hz₁_in_C₀ w₁ hw₁W hz₁w₁.symm
        have hz₀w₁ : G.Adj z₀ w₁ := hz₁_eq ▸ hz₁w₁
        obtain ⟨d, hd, hdw₁⟩ := hW₀_adj_D₀ w₁ hw₁W
        let D₁ := insert w₁ D₀
        have hD₁_conn := connected_insert_of_adj G D₀ hD₀_conn w₁ d hd hdw₁
        let D₂ := insert z₀ D₁
        have hD₂_conn := connected_insert_of_adj G D₁ hD₁_conn z₀ w₁ (Finset.mem_insert_self _ _) hz₀w₁.symm
        let D₃ := insert r₁ D₂
        have hD₃_conn := connected_insert_of_adj G D₂ hD₂_conn r₁ z₀ (Finset.mem_insert_self _ _) hr₁z₀.symm
        let D := insert r₀ D₃
        have hr₀r₁ : r₀ ≠ r₁ := by
          rintro rfl
          exact hz₀_notC₀ (Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset r₀ z₀).mpr hr₁z₀, hz₀R⟩))
        have hr₁_mem : r₁ ∈ G.neighborFinset r₀ ∩ R := by
          rcases Finset.mem_insert.mp hr₁C₀ with h | h
          · exact absurd h.symm hr₀r₁
          · exact h
        have hD_conn := connected_insert_of_adj G D₃ hD₃_conn r₀ r₁ (Finset.mem_insert_self _ _)
          ((G.mem_neighborFinset r₀ r₁).mp (Finset.mem_inter.mp hr₁_mem).1).symm
        have hD_card : D.card ≤ 8 :=
          card_insert_le_add r₀ D₃ (card_insert_le_add r₁ D₂ (card_insert_le_add z₀ D₁ (card_insert_le_add w₁ D₀ hD₀_card)))
        refine ls_ge_8_of_cds_sup G hConn hn16 D ∅ ⟨r₀, Finset.mem_insert_self _ _⟩ hD_conn ?_ (by simp; omega)
        intro z hzD hno
        exfalso
        have hzR : z ∈ R := hR'_eq_R ▸ hR'_undom z
          (fun h => hzD (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))))
          (fun d' hd' => hno d' (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hd')))))
        by_cases hzC₀ : z ∈ C₀
        · rcases Finset.mem_insert.mp hzC₀ with rfl | hzN
          · exact hzD (Finset.mem_insert_self _ _)
          · exact hno r₀ (Finset.mem_insert_self _ _) ((G.mem_neighborFinset r₀ z).mp (Finset.mem_inter.mp hzN).1)
        · have h1 : (R \ C₀).card = 1 := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hC₀_sub_R, hR_card, hC₀_card]
          obtain ⟨u0, hu0⟩ := Finset.card_eq_one.mp h1
          have hz0m : z₀ ∈ R \ C₀ := Finset.mem_sdiff.mpr ⟨hz₀R, hz₀_notC₀⟩
          have hzm : z ∈ R \ C₀ := Finset.mem_sdiff.mpr ⟨hzR, hzC₀⟩
          rw [hu0, Finset.mem_singleton] at hz0m hzm
          exact hzD (hzm ▸ hz0m.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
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
      have hR''_card : R''.card = 2 := by
        have hr₀_not : r₀ ∉ G.neighborFinset r₀ ∩ R := fun h =>
          G.loopless.irrefl r₀ ((G.mem_neighborFinset r₀ r₀).mp (Finset.mem_inter.mp h).1)
        have hsub : insert r₀ (G.neighborFinset r₀ ∩ R) ⊆ R := Finset.insert_subset hr₀R Finset.inter_subset_right
        dsimp [R'']
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_insert_of_notMem hr₀_not, hR_card, hr₀3]
      refine ls_ge_8_of_cds_sup G hConn hn16 D R'' ⟨r₀, Finset.mem_insert_self _ _⟩ hD_conn ?_ (by omega)
      intro z hzD hno
      have hzR : z ∈ R := hR'_eq_R ▸ hR'_undom z (fun h => hzD (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))
        (fun d' hd' => hno d' (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hd')))
      refine Finset.mem_sdiff.mpr ⟨hzR, fun hzC => ?_⟩
      rcases Finset.mem_insert.mp hzC with rfl | hzN
      · exact hzD (Finset.mem_insert_self _ _)
      · exact hno r₀ (Finset.mem_insert_self _ _) ((G.mem_neighborFinset r₀ z).mp (Finset.mem_inter.mp hzN).1)
    push Not at hex_deg4 hex_deg3
    have hR_le2 : ∀ r ∈ R, (G.neighborFinset r ∩ R).card ≤ 2 := fun r hr => by
      have hle4 : (G.neighborFinset r ∩ R).card ≤ 4 := by
        have := Finset.card_le_card (Finset.inter_subset_left : G.neighborFinset r ∩ R ⊆ G.neighborFinset r)
        rw [G.card_neighborFinset_eq_degree, h4reg r] at this; exact this
      have hne4 := hex_deg4 r hr
      have hne3 := hex_deg3 r hr
      omega
    have hR_W_ge2 : ∀ r ∈ R, 2 ≤ (G.neighborFinset r ∩ W₀).card := fun r hr => by
      have hsp := deg4_split_two G (h4reg r) hRW₀_disj (hR_nbr r hr)
      have := hR_le2 r hr
      omega
    by_cases hw_hit3 : ∃ w₁ ∈ W₀, 3 ≤ (G.neighborFinset w₁ ∩ R).card
    · obtain ⟨w₁, hw₁W, hw₁3⟩ := hw_hit3
      obtain ⟨d, hd, hdw₁⟩ := hW₀_adj_D₀ w₁ hw₁W
      let D := insert w₁ D₀
      have hD_conn := connected_insert_of_adj G D₀ hD₀_conn w₁ d hd hdw₁
      have hD_card : D.card ≤ 5 := card_insert_le_add w₁ D₀ hD₀_card
      let R'' := R \ G.neighborFinset w₁
      have hR''_card : R''.card ≤ 3 := by
        have h1 := Finset.card_sdiff_add_card_inter R (G.neighborFinset w₁)
        rw [Finset.inter_comm] at h1
        dsimp only [R'']; omega
      refine ls_ge_8_of_cds_sup G hConn hn16 D R'' ⟨w₁, Finset.mem_insert_self _ _⟩ hD_conn ?_ (by omega)
      intro z hzD hno
      have hzR : z ∈ R := hR'_eq_R ▸ hR'_undom z (fun h => hzD (Finset.mem_insert_of_mem h))
        (fun d' hd' => hno d' (Finset.mem_insert_of_mem hd'))
      exact Finset.mem_sdiff.mpr ⟨hzR, fun hzN =>
        hno w₁ (Finset.mem_insert_self _ _) ((G.mem_neighborFinset w₁ z).mp hzN)⟩
    · push Not at hw_hit3
      have hW_le2 : ∀ w ∈ W₀, (G.neighborFinset w ∩ R).card ≤ 2 := fun w hw => by have := hw_hit3 w hw; omega
      have hsum_eq := sum_inter_card_eq G R W₀
      have hsum_lo : 12 ≤ ∑ r ∈ R, (G.neighborFinset r ∩ W₀).card := by
        have h1 : ∑ _r ∈ R, 2 ≤ ∑ r ∈ R, (G.neighborFinset r ∩ W₀).card := Finset.sum_le_sum hR_W_ge2
        simp [hR_card] at h1; exact h1
      have hsum_hi : ∑ w ∈ W₀, (G.neighborFinset w ∩ R).card ≤ 12 := by
        calc ∑ w ∈ W₀, (G.neighborFinset w ∩ R).card
            ≤ ∑ _w ∈ W₀, 2 := Finset.sum_le_sum hW_le2
          _ = 12 := by simp [hW₀_card]
      have hR_W_eq2 : ∀ r ∈ R, (G.neighborFinset r ∩ W₀).card = 2 := by
        intro r hr
        by_contra hne
        have hgt : 3 ≤ (G.neighborFinset r ∩ W₀).card := by have := hR_W_ge2 r hr; omega
        have hrest : 2 * (R.erase r).card ≤ ∑ r' ∈ R.erase r, (G.neighborFinset r' ∩ W₀).card := by
          calc 2 * (R.erase r).card = ∑ _r' ∈ R.erase r, 2 := by simp [mul_comm]
            _ ≤ ∑ r' ∈ R.erase r, (G.neighborFinset r' ∩ W₀).card :=
                Finset.sum_le_sum fun r' hr' => hR_W_ge2 r' (Finset.mem_erase.mp hr').2
        have hsp : ∑ r' ∈ R, (G.neighborFinset r' ∩ W₀).card =
            (G.neighborFinset r ∩ W₀).card + ∑ r' ∈ R.erase r, (G.neighborFinset r' ∩ W₀).card :=
          (Finset.add_sum_erase _ _ hr).symm
        have her : (R.erase r).card = 5 := by rw [Finset.card_erase_of_mem hr, hR_card]
        omega
      have hR_R_eq2 : ∀ r ∈ R, (G.neighborFinset r ∩ R).card = 2 := fun r hr => by
        have hsp := deg4_split_two G (h4reg r) hRW₀_disj (hR_nbr r hr)
        have := hR_W_eq2 r hr
        omega
      obtain ⟨r₁, hr₁R⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
      let N₁ := G.neighborFinset r₁ ∩ R
      have hN₁_card : N₁.card = 2 := hR_R_eq2 r₁ hr₁R
      have hr₁_notN₁ : r₁ ∉ N₁ := fun h =>
        G.loopless.irrefl r₁ ((G.mem_neighborFinset r₁ r₁).mp (Finset.mem_inter.mp h).1)
      let T := R \ insert r₁ N₁
      have hT_card : T.card = 3 := by
        have hsub : insert r₁ N₁ ⊆ R := Finset.insert_subset hr₁R Finset.inter_subset_right
        dsimp [T]; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
          Finset.card_insert_of_notMem hr₁_notN₁, hR_card, hN₁_card]
      have hN₁_T_le : ∑ n ∈ N₁, (G.neighborFinset n ∩ T).card ≤ 2 := by
        calc ∑ n ∈ N₁, (G.neighborFinset n ∩ T).card
            ≤ ∑ _n ∈ N₁, 1 := Finset.sum_le_sum fun n hn => by
              have hnR : n ∈ R := (Finset.mem_inter.mp hn).2
              have hr₁_in : r₁ ∈ G.neighborFinset n ∩ R :=
                Finset.mem_inter.mpr ⟨(G.mem_neighborFinset n r₁).mpr ((G.mem_neighborFinset r₁ n).mp (Finset.mem_inter.mp hn).1).symm, hr₁R⟩
              have hr₁_notT : r₁ ∉ T := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self _ _)
              have hsub : G.neighborFinset n ∩ T ⊆ (G.neighborFinset n ∩ R).erase r₁ := fun z hz =>
                Finset.mem_erase.mpr ⟨fun heq => hr₁_notT (heq ▸ (Finset.mem_inter.mp hz).2),
                  Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1, Finset.sdiff_subset (Finset.mem_inter.mp hz).2⟩⟩
              have hle := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem hr₁_in, hR_R_eq2 n hnR] at hle
              exact hle
          _ = 2 := by simp [hN₁_card]
      have hT_split : ∀ t ∈ T, (G.neighborFinset t ∩ T).card + (G.neighborFinset t ∩ N₁).card = 2 := by
        intro t ht
        have htR := (Finset.mem_sdiff.mp ht).1
        have htr₁ : ¬ G.Adj t r₁ := fun h =>
          (Finset.mem_sdiff.mp ht).2 (Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset r₁ t).mpr h.symm, htR⟩))
        have hsub : G.neighborFinset t ∩ R ⊆ T ∪ N₁ := fun z hz => by
          have hzR := (Finset.mem_inter.mp hz).2
          by_cases hzT : z ∈ T
          · exact Finset.mem_union_left _ hzT
          · have hz_in : z ∈ insert r₁ N₁ := by
              by_contra hnot; exact hzT (Finset.mem_sdiff.mpr ⟨hzR, hnot⟩)
            rcases Finset.mem_insert.mp hz_in with rfl | hzN₁
            · exact absurd ((G.mem_neighborFinset t z).mp (Finset.mem_inter.mp hz).1) htr₁
            · exact Finset.mem_union_right _ hzN₁
        have heq : G.neighborFinset t ∩ R = (G.neighborFinset t ∩ T) ∪ (G.neighborFinset t ∩ N₁) := by
          ext z; simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨h1, h2⟩ => (Finset.mem_union.mp (hsub (Finset.mem_inter.mpr ⟨h1, h2⟩))).elim
            (fun hT => Or.inl ⟨h1, hT⟩) (fun hN => Or.inr ⟨h1, hN⟩),
            fun h => h.elim (fun ⟨h1, h2⟩ => ⟨h1, Finset.sdiff_subset h2⟩)
              (fun ⟨h1, h2⟩ => ⟨h1, (Finset.mem_inter.mp h2).2⟩)⟩
        have hdisj : Disjoint (G.neighborFinset t ∩ T) (G.neighborFinset t ∩ N₁) :=
          Finset.disjoint_left.mpr fun z h1 h2 =>
            (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (Finset.mem_insert_of_mem (Finset.mem_inter.mp h2).2)
        have hc := congrArg Finset.card heq
        rw [hR_R_eq2 t htR, Finset.card_union_of_disjoint hdisj] at hc
        exact hc.symm
      have hT_sum : ∑ t ∈ T, (G.neighborFinset t ∩ T).card + ∑ t ∈ T, (G.neighborFinset t ∩ N₁).card = 6 := by
        rw [← Finset.sum_add_distrib]
        calc ∑ t ∈ T, ((G.neighborFinset t ∩ T).card + (G.neighborFinset t ∩ N₁).card)
            = ∑ _t ∈ T, 2 := Finset.sum_congr rfl hT_split
          _ = 6 := by simp [hT_card]
      rw [sum_inter_card_eq G T N₁] at hT_sum
      have hex_r2 : ∃ r₂ ∈ T, 2 ≤ (G.neighborFinset r₂ ∩ T).card := by
        by_contra hno; push Not at hno
        have hle : ∑ t ∈ T, (G.neighborFinset t ∩ T).card ≤ 3 := by
          calc ∑ t ∈ T, (G.neighborFinset t ∩ T).card ≤ ∑ _t ∈ T, 1 :=
                Finset.sum_le_sum fun t ht => by have := hno t ht; omega
            _ = 3 := by simp [hT_card]
        omega
      obtain ⟨r₂, hr₂T, hr₂_2⟩ := hex_r2
      have hr₂R : r₂ ∈ R := (Finset.mem_sdiff.mp hr₂T).1
      obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp (by have := hR_W_eq2 r₁ hr₁R; omega : 0 < (G.neighborFinset r₁ ∩ W₀).card)
      obtain ⟨w₂, hw₂⟩ := Finset.card_pos.mp (by have := hR_W_eq2 r₂ hr₂R; omega : 0 < (G.neighborFinset r₂ ∩ W₀).card)
      rw [Finset.mem_inter] at hw₁ hw₂
      obtain ⟨d₁, hd₁, hd₁w₁⟩ := hW₀_adj_D₀ w₁ hw₁.2
      let D₁ := insert w₁ D₀
      have hD₁_conn := connected_insert_of_adj G D₀ hD₀_conn w₁ d₁ hd₁ hd₁w₁
      let D₂ := insert r₁ D₁
      have hD₂_conn := connected_insert_of_adj G D₁ hD₁_conn r₁ w₁ (Finset.mem_insert_self _ _)
        ((G.mem_neighborFinset r₁ w₁).mp hw₁.1).symm
      obtain ⟨d₂, hd₂, hd₂w₂⟩ := hW₀_adj_D₀ w₂ hw₂.2
      let D₃ := insert w₂ D₂
      have hD₃_conn := connected_insert_of_adj G D₂ hD₂_conn w₂ d₂
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hd₂)) hd₂w₂
      let D := insert r₂ D₃
      have hD_conn := connected_insert_of_adj G D₃ hD₃_conn r₂ w₂ (Finset.mem_insert_self _ _)
        ((G.mem_neighborFinset r₂ w₂).mp hw₂.1).symm
      have hD_card : D.card ≤ 8 :=
        card_insert_le_add r₂ D₃ (card_insert_le_add w₂ D₂ (card_insert_le_add r₁ D₁ (card_insert_le_add w₁ D₀ hD₀_card)))
      have hr₂_all_T : T ⊆ insert r₂ (G.neighborFinset r₂ ∩ T) := by
        have hr₂_not : r₂ ∉ G.neighborFinset r₂ ∩ T := fun h =>
          G.loopless.irrefl r₂ ((G.mem_neighborFinset r₂ r₂).mp (Finset.mem_inter.mp h).1)
        have hsub : insert r₂ (G.neighborFinset r₂ ∩ T) ⊆ T := Finset.insert_subset hr₂T Finset.inter_subset_right
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_insert_of_notMem hr₂_not, hT_card]; omega)).symm.subset
      refine ls_ge_8_of_cds_sup G hConn hn16 D ∅ ⟨r₂, Finset.mem_insert_self _ _⟩ hD_conn ?_ (by simp; omega)
      intro z hzD hno
      exfalso
      have hzR : z ∈ R := hR'_eq_R ▸ hR'_undom z
        (fun h => hzD (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))))
        (fun d' hd' => hno d' (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hd')))))
      by_cases hz1 : z ∈ insert r₁ N₁
      · rcases Finset.mem_insert.mp hz1 with hzr₁ | hzN₁
        · exact hzD (hzr₁ ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
        · exact hno r₁ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
            ((G.mem_neighborFinset r₁ z).mp (Finset.mem_inter.mp hzN₁).1)
      · have hzT := hr₂_all_T (Finset.mem_sdiff.mpr ⟨hzR, hz1⟩)
        rcases Finset.mem_insert.mp hzT with hzr₂ | hzN₂
        · exact hzD (hzr₂ ▸ Finset.mem_insert_self _ _)
        · exact hno r₂ (Finset.mem_insert_self _ _)
            ((G.mem_neighborFinset r₂ z).mp (Finset.mem_inter.mp hzN₂).1)

private lemma fourReg_16_case3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (h4reg : ∀ v : V, G.degree v = 4) (hn16 : Fintype.card V = 16)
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
  have hR_card : R.card = 5 := by
    dsimp [R]; rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hn16, hS_card]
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
  by_cases hR'3 : R'.card ≤ 3
  · exact ls_ge_8_of_cds_sup G hConn hn16 D₀ R' hD₀_ne hD₀_conn hR'_undom (by omega)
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
      rcases Finset.mem_union.mp (h1 hr₀R) with huw | hv
      · rcases Finset.mem_union.mp huw with hu | hw'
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
      have hR''_card : R''.card ≤ 2 := by
        have h1 := Finset.card_sdiff_add_card_inter R' (G.neighborFinset t)
        rw [Finset.inter_comm] at h1
        dsimp only [R'']; omega
      refine ls_ge_8_of_cds_sup G hConn hn16 D R'' ⟨t, Finset.mem_insert_self _ _⟩ hD_conn ?_ (by omega)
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
      have hR''_card : R''.card ≤ 1 := by
        have hr₁_not : r₁ ∉ G.neighborFinset r₁ ∩ R' := fun h =>
          G.loopless.irrefl r₁ ((G.mem_neighborFinset r₁ r₁).mp (Finset.mem_inter.mp h).1)
        have hsub : insert r₁ (G.neighborFinset r₁ ∩ R') ⊆ R' := Finset.insert_subset hr₁R' Finset.inter_subset_right
        have h1 := Finset.card_sdiff_add_card_inter R' (insert r₁ (G.neighborFinset r₁ ∩ R'))
        rw [Finset.inter_eq_right.mpr hsub, Finset.card_insert_of_notMem hr₁_not] at h1
        dsimp only [R'']; omega
      refine ls_ge_8_of_cds_sup G hConn hn16 D R'' ⟨r₁, Finset.mem_insert_self _ _⟩ hD_conn ?_ (by omega)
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
      have hD_card : D.card ≤ 6 := card_insert_le_add w₁ D₀ hD₀_card
      let R'' := R \ G.neighborFinset w₁
      have hR''_card : R''.card ≤ 2 := by
        have h1 := Finset.card_sdiff_add_card_inter R (G.neighborFinset w₁)
        rw [Finset.inter_comm] at h1
        dsimp only [R'']; omega
      refine ls_ge_8_of_cds_sup G hConn hn16 D R'' ⟨w₁, Finset.mem_insert_self _ _⟩ hD_conn ?_ (by omega)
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
      have hR_not_univ : R ≠ Finset.univ := fun h => by
        have := congrArg Finset.card h; rw [Finset.card_univ, hn16, hR_card] at this; omega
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
      have hD_card : D.card ≤ 8 :=
        card_insert_le_add r₀ D₂ (card_insert_le_add r₁ D₁ (card_insert_le_add w₁ D₀ hD₀_card))
      refine ls_ge_8_of_cds_sup G hConn hn16 D ∅ ⟨r₀, Finset.mem_insert_self _ _⟩ hD_conn ?_ (by simp; omega)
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
      have hD_card : D.card ≤ 7 := card_insert_le_add r₀ D₁ (card_insert_le_add w₁ D₀ hD₀_card)
      let R'' := R \ insert r₀ (G.neighborFinset r₀ ∩ R)
      have hR''_card : R''.card = 1 := by
        have hr₀_not : r₀ ∉ G.neighborFinset r₀ ∩ R := fun h =>
          G.loopless.irrefl r₀ ((G.mem_neighborFinset r₀ r₀).mp (Finset.mem_inter.mp h).1)
        have hsub : insert r₀ (G.neighborFinset r₀ ∩ R) ⊆ R := Finset.insert_subset hr₀R Finset.inter_subset_right
        dsimp [R'']
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_insert_of_notMem hr₀_not, hR_card, hr₀3]
      refine ls_ge_8_of_cds_sup G hConn hn16 D R'' ⟨r₀, Finset.mem_insert_self _ _⟩ hD_conn ?_ (by omega)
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
    have hD_card : D.card ≤ 7 := card_insert_le_add w₂ D₁ (card_insert_le_add w₁ D₀ hD₀_card)
    let R'' := R \ (G.neighborFinset w₁ ∪ G.neighborFinset w₂)
    have hR''_card : R''.card ≤ 1 := by
      have h1 := Finset.card_sdiff_add_card_inter R (G.neighborFinset w₁ ∪ G.neighborFinset w₂)
      rw [Finset.inter_comm] at h1
      dsimp only [R'']; omega
    refine ls_ge_8_of_cds_sup G hConn hn16 D R'' ⟨w₂, Finset.mem_insert_self _ _⟩ hD_conn ?_ (by omega)
    intro z hzD hno
    have hzR : z ∈ R := hR'_eq_R ▸ hR'_undom z (fun h => hzD (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))
      (fun d' hd' => hno d' (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hd')))
    refine Finset.mem_sdiff.mpr ⟨hzR, fun hzN => ?_⟩
    rcases Finset.mem_union.mp hzN with hz1 | hz2
    · exact hno w₁ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) ((G.mem_neighborFinset w₁ z).mp hz1)
    · exact hno w₂ (Finset.mem_insert_self _ _) ((G.mem_neighborFinset w₂ z).mp hz2)

/-- **Any connected `4`-regular graph on `16` vertices satisfies `8 ≤ Ls G` (`0 sorry`).** -/
theorem fourReg_16_ls_ge_8 [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (h4reg : ∀ v : V, G.degree v = 4) (hn16 : Fintype.card V = 16) :
    (8 : ℝ) ≤ Ls G := by
  classical
  let x₀ : V := Classical.arbitrary V
  by_cases hdist2 : ∀ y : V, ∃ p : G.Walk x₀ y, p.length ≤ 2
  · exact fourReg_16_case1 G hConn h4reg hn16 x₀ hdist2
  · by_cases hex3 : ∃ y₀ : V, (∃ p : G.Walk x₀ y₀, p.length = 3) ∧ (∀ q : G.Walk x₀ y₀, 3 ≤ q.length)
    · obtain ⟨y₀, hp3, hmin3⟩ := hex3
      exact fourReg_16_case2 G hConn h4reg hn16 x₀ y₀ hp3 hmin3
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
      exact fourReg_16_case3 G hConn h4reg hn16 x₀ (p0.getVert 4) ⟨p, hp_len⟩ hmin4

/-! ## Section 3: Unconditional `s = 4, n = 16` Main Theorem -/

/-- **Unconditional `Theorem A` for `s = 4, n = 16` (`0 sorry`)**:
Every connected graph on `16` vertices with `δ(G) ≥ 4` and `Ls G < 8` is traceable
(in fact `8 ≤ Ls G` holds unconditionally). -/
theorem theoremA_s4_n16_uncond [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hmin : ∀ v : V, 4 ≤ G.degree v) (hn16 : Fintype.card V = 16)
    (hLs : Ls G < 8) : IsTraceable G := by
  classical
  exfalso
  have h8 : (8 : ℝ) ≤ Ls G := by
    by_cases h5 : ∃ v₀ : V, 5 ≤ G.degree v₀
    · exact deadLeaf_ls_ge_8_of_minDeg4_deg5_16 G hConn hmin (by omega) h5
    · push Not at h5
      have h4reg : ∀ v : V, G.degree v = 4 := fun v => by have := hmin v; have := h5 v; omega
      by_cases htri : ∃ x y : V, G.Adj x y ∧ Disjoint (G.neighborFinset x) (G.neighborFinset y)
      · exact deadLeaf_ls_ge_8_of_minDeg4_triangleFreeEdge_16 G hConn hmin (by omega) htri
      · exact fourReg_16_ls_ge_8 G hConn h4reg hn16
  linarith

end WOWII190
