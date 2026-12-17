import WOWII190.R39_JoinK1_DzGeS2

set_option maxHeartbeats 1200000

/-!
# `R39_S10_Close.lean` — Complete Unconditional Closure of `s = 10` (`Residual190_s10 = 0`, 0 sorry)

Closes the final remaining cell of `WOWII #190` for `s = secondSmallestDegree G = 10`:
`(n = 29, G.degree z < 10, ∀ v ≠ z, 10 ≤ G.degree v, IsOneTough (G - z), HasIndepTripleL G 10 z)`.

## Architecture
1. **`alpha2_or_star_or_twoNonEdge_or_K35_of_eq_8`**: every 8-vertex graph `F` satisfies one of
   - `α(F) ≤ 2` (`H = G'`),
   - `Star(F)` (`H = Ga` via `isTraceable_of_hamCycle_delZ_contractStar`),
   - `2NonEdge(F)` (`H = G2e` via `isTraceable_of_hamCycle_delZ_addTwoEdges`),
   - `F` contains a spanning `K_{3,5}` (`A ∪ B` with `|A| = 3, |B| = 5`, `∀ a ∈ A, b ∈ B, F.Adj a b`).
2. **`delZ_s10_joinK1_absurd_of_hoa_I`**: shared `JoinK1 G` window absorber for `s = 10, Δ = 9, d_z ≥ 8`.
3. **`delZ_s10_k35_close`**: closes `s = 10, n = 29, d_z = 8, L = K_{3,5}` via `JoinK1 G`.
4. **`conjecture190_s10_uncond`**: unconditional `s = 10` theorem (`0 sorry`, `Residual190_s10 = 0`).
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Section 1: 8-Vertex Trichotomy + `K_{3,5}` -/

private lemma finset3_perm312 {U : Type*} [DecidableEq U] (a b c : U) :
    ({c, a, b} : Finset U) = {a, b, c} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩

private lemma finset3_perm213 {U : Type*} [DecidableEq U] (a b c : U) :
    ({b, a, c} : Finset U) = {a, b, c} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩

private lemma finset3_perm231 {U : Type*} [DecidableEq U] (a b c : U) :
    ({b, c, a} : Finset U) = {a, b, c} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩

private lemma finset3_perm132 {U : Type*} [DecidableEq U] (a b c : U) :
    ({a, c, b} : Finset U) = {a, b, c} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩

private lemma h4_tri_symm {U : Type*} [DecidableEq U] (R : U → U → Prop) (hR : ∀ {a b}, R a b → R b a)
    {x y w u₁ u₂ u₃ u₄ : U} (hxy : x ≠ y) (hxw : x ≠ w) (hyw : y ≠ w)
    (hx : x ∈ ({u₁, u₂, u₃, u₄} : Finset U)) (hy : y ∈ ({u₁, u₂, u₃, u₄} : Finset U))
    (hw : w ∈ ({u₁, u₂, u₃, u₄} : Finset U))
    (h12 : R x y) (h13 : R x w) (h23 : R y w) :
    (R u₁ u₂ ∧ R u₁ u₃ ∧ R u₂ u₃) ∨
    (R u₁ u₂ ∧ R u₁ u₄ ∧ R u₂ u₄) ∨
    (R u₁ u₃ ∧ R u₁ u₄ ∧ R u₃ u₄) ∨
    (R u₂ u₃ ∧ R u₂ u₄ ∧ R u₃ u₄) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hw
  rcases hx with rfl | rfl | rfl | rfl <;>
  rcases hy with rfl | rfl | rfl | rfl <;>
  rcases hw with rfl | rfl | rfl | rfl <;>
  first
  | exact absurd rfl hxy
  | exact absurd rfl hxw
  | exact absurd rfl hyw
  | (have e12 := h12; have e21 := hR h12
     have e13 := h13; have e31 := hR h13
     have e23 := h23; have e32 := hR h23
     tauto)

lemma alpha2_or_star_or_twoNonEdge_or_K35_of_eq_8 {U : Type*} [Fintype U] [DecidableEq U]
    (F : SimpleGraph U) [DecidableRel F.Adj] (hcard : Fintype.card U = 8) :
    (∀ x y w : U, x ≠ y → x ≠ w → y ≠ w → F.Adj x y ∨ F.Adj x w ∨ F.Adj y w) ∨
    (∃ a : U, (∃ b : U, b ≠ a ∧ ¬ F.Adj a b) ∧
      ∀ x y w : U, x ≠ y → x ≠ w → y ≠ w → F.Adj a x → F.Adj a y → F.Adj a w →
        F.Adj x y ∨ F.Adj x w ∨ F.Adj y w) ∨
    (∃ a₁ b₁ a₂ b₂ : U, a₁ ≠ b₁ ∧ ¬ F.Adj a₁ b₁ ∧ a₂ ≠ b₂ ∧ ¬ F.Adj a₂ b₂ ∧
      a₁ ≠ a₂ ∧ a₁ ≠ b₂ ∧ b₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧
      ∀ x y w : U, x ≠ y → x ≠ w → y ≠ w →
        x ∉ ({a₁, b₁, a₂, b₂} : Finset U) →
        y ∉ ({a₁, b₁, a₂, b₂} : Finset U) →
        w ∉ ({a₁, b₁, a₂, b₂} : Finset U) →
        F.Adj x y ∨ F.Adj x w ∨ F.Adj y w) ∨
    (∃ A B : Finset U, A.card = 3 ∧ B.card = 5 ∧ Disjoint A B ∧
      (∀ a ∈ A, ∀ b ∈ B, F.Adj a b)) := by
  classical
  by_cases hα : ∀ x y w : U, x ≠ y → x ≠ w → y ≠ w → F.Adj x y ∨ F.Adj x w ∨ F.Adj y w
  · exact Or.inl hα
  by_cases hstar : ∃ a : U, (∃ b : U, b ≠ a ∧ ¬ F.Adj a b) ∧
      ∀ x y w : U, x ≠ y → x ≠ w → y ≠ w → F.Adj a x → F.Adj a y → F.Adj a w →
        F.Adj x y ∨ F.Adj x w ∨ F.Adj y w
  · exact Or.inr (Or.inl hstar)
  by_cases h2ne : ∃ a₁ b₁ a₂ b₂ : U, a₁ ≠ b₁ ∧ ¬ F.Adj a₁ b₁ ∧ a₂ ≠ b₂ ∧ ¬ F.Adj a₂ b₂ ∧
      a₁ ≠ a₂ ∧ a₁ ≠ b₂ ∧ b₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧
      ∀ x y w : U, x ≠ y → x ≠ w → y ≠ w →
        x ∉ ({a₁, b₁, a₂, b₂} : Finset U) →
        y ∉ ({a₁, b₁, a₂, b₂} : Finset U) →
        w ∉ ({a₁, b₁, a₂, b₂} : Finset U) →
        F.Adj x y ∨ F.Adj x w ∨ F.Adj y w
  · exact Or.inr (Or.inr (Or.inl h2ne))
  refine Or.inr (Or.inr (Or.inr ?_))
  let ne : U → U → Prop := fun u v => u ≠ v ∧ ¬ F.Adj u v
  have hne_symm : ∀ {u v}, ne u v → ne v u := fun ⟨h1, h2⟩ => ⟨h1.symm, fun h => h2 h.symm⟩
  have htri_out : ∀ a₁ b₁ a₂ b₂ : U, ne a₁ b₁ → ne a₂ b₂ →
      a₁ ≠ a₂ → a₁ ≠ b₂ → b₁ ≠ a₂ → b₁ ≠ b₂ →
      ∃ x y w : U, x ≠ y ∧ x ≠ w ∧ y ≠ w ∧
        x ∉ ({a₁, b₁, a₂, b₂} : Finset U) ∧
        y ∉ ({a₁, b₁, a₂, b₂} : Finset U) ∧
        w ∉ ({a₁, b₁, a₂, b₂} : Finset U) ∧
        ne x y ∧ ne x w ∧ ne y w := by
    intro a₁ b₁ a₂ b₂ h1 h2 h13 h14 h23 h24
    have hnot : ¬ ∀ x y w : U, x ≠ y → x ≠ w → y ≠ w →
        x ∉ ({a₁, b₁, a₂, b₂} : Finset U) →
        y ∉ ({a₁, b₁, a₂, b₂} : Finset U) →
        w ∉ ({a₁, b₁, a₂, b₂} : Finset U) →
        F.Adj x y ∨ F.Adj x w ∨ F.Adj y w := fun hall =>
      h2ne ⟨a₁, b₁, a₂, b₂, h1.1, h1.2, h2.1, h2.2, h13, h14, h23, h24, hall⟩
    push Not at hnot
    obtain ⟨x, y, w, hxy, hxw, hyw, hx, hy, hw, hn1, hn2, hn3⟩ := hnot
    exact ⟨x, y, w, hxy, hxw, hyw, hx, hy, hw, ⟨hxy, hn1⟩, ⟨hxw, hn2⟩, ⟨hyw, hn3⟩⟩
  have hdeg_le4 : ∀ v : U, (∃ b : U, ne v b) →
      (Finset.univ.filter (fun u : U => ne v u)).card ≤ 4 := by
    intro v hb
    have hnot : ¬ ∀ x y w : U, x ≠ y → x ≠ w → y ≠ w → F.Adj v x → F.Adj v y → F.Adj v w →
        F.Adj x y ∨ F.Adj x w ∨ F.Adj y w := fun hall => by
      obtain ⟨b, hvb⟩ := hb
      exact hstar ⟨v, ⟨b, hvb.1.symm, hvb.2⟩, hall⟩
    push Not at hnot
    obtain ⟨x, y, w, hxy, hxw, hyw, hvx, hvy, hvw, _, _, _⟩ := hnot
    let S_nb : Finset U := Finset.univ.filter (fun u : U => ne v u)
    have hsub : insert v ({x, y, w} : Finset U) ⊆ Finset.univ \ S_nb := by
      intro u hu
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun hm => ?_⟩
      have hvu := (Finset.mem_filter.mp hm).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact hvu.1 rfl
      · exact hvu.2 hvx
      · exact hvu.2 hvy
      · exact hvu.2 hvw
    have hv_not : v ∉ ({x, y, w} : Finset U) := by
      intro hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact F.loopless.irrefl _ hvx
      · exact F.loopless.irrefl _ hvy
      · exact F.loopless.irrefl _ hvw
    have h4 : (insert v ({x, y, w} : Finset U)).card = 4 := by
      rw [Finset.card_insert_of_notMem hv_not,
          Finset.card_insert_of_notMem (by simp [hxy, hxw]), Finset.card_pair hyw]
    have hc := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, h4] at hc
    change S_nb.card ≤ 4; omega
  -- Helper: if `S` has size 5 and every element of `S` has `ne v u` (`v` has at least one `ne`-neighbor), False
  have hno_sub5 : ∀ (v : U) (S : Finset U), (∃ b : U, ne v b) → 5 ≤ S.card →
      (∀ u ∈ S, ne v u) → False := by
    intro v S hvb hS5 hSne
    have h4 := hdeg_le4 v hvb
    have hsub : S ⊆ Finset.univ.filter (fun u : U => ne v u) := fun u hu =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, hSne u hu⟩
    have := Finset.card_le_card hsub
    omega
  -- Helper: a `K_5` inside `ne` gives `K_{3,5}` with its complement of size 3
  have hK35_of_K5 : ∀ B : Finset U, B.card = 5 → (∀ x ∈ B, ∀ y ∈ B, x ≠ y → ne x y) →
      ∃ A B' : Finset U, A.card = 3 ∧ B'.card = 5 ∧ Disjoint A B' ∧ ∀ a ∈ A, ∀ b ∈ B', F.Adj a b := by
    intro B hB5 hBK5
    refine ⟨Finset.univ \ B, B, ?_, hB5, Finset.sdiff_disjoint, ?_⟩
    · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, hB5]
    · intro a ha b hb
      by_contra hnad
      have hab : a ≠ b := fun h => (Finset.mem_sdiff.mp ha).2 (h ▸ hb)
      have hne_ba : ne b a := ⟨hab.symm, fun h => hnad h.symm⟩
      have hb_ex : ∃ x ∈ B, x ≠ b := by
        obtain ⟨x, hxB, hxb⟩ := Finset.exists_mem_ne (by omega : 1 < B.card) b
        exact ⟨x, hxB, hxb⟩
      obtain ⟨x0, hx0B, hx0b⟩ := hb_ex
      have hsub : insert a (B.erase b) ⊆ Finset.univ.filter (fun u : U => ne b u) := by
        intro u hu
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
        rcases Finset.mem_insert.mp hu with rfl | huB
        · exact hne_ba
        · have hub := (Finset.mem_erase.mp huB).1
          exact hBK5 b hb u (Finset.mem_erase.mp huB).2 hub.symm
      have ha_not : a ∉ B.erase b := fun h => (Finset.mem_sdiff.mp ha).2 (Finset.mem_erase.mp h).2
      have hc5 : (insert a (B.erase b)).card = 5 := by
        rw [Finset.card_insert_of_notMem ha_not, Finset.card_erase_of_mem hb, hB5]
      have h4 := hdeg_le4 b ⟨x0, hBK5 b hb x0 hx0B hx0b.symm⟩
      have := Finset.card_le_card hsub
      omega
  have hT0 : ∃ t1 t2 t3 : U, t1 ≠ t2 ∧ t1 ≠ t3 ∧ t2 ≠ t3 ∧ ne t1 t2 ∧ ne t1 t3 ∧ ne t2 t3 := by
    push Not at hα
    obtain ⟨t1, t2, t3, h12, h13, h23, ha1, ha2, ha3⟩ := hα
    exact ⟨t1, t2, t3, h12, h13, h23, ⟨h12, ha1⟩, ⟨h13, ha2⟩, ⟨h23, ha3⟩⟩
  obtain ⟨t1, t2, t3, ht12, ht13, ht23, hnt12, hnt13, hnt23⟩ := hT0
  have h2disj : ∃ a₁ b₁ a₂ b₂ : U, ne a₁ b₁ ∧ ne a₂ b₂ ∧ a₁ ≠ a₂ ∧ a₁ ≠ b₂ ∧ b₁ ≠ a₂ ∧ b₁ ≠ b₂ := by
    by_contra hno2
    have hnot_star : ¬ ∀ x y w : U, x ≠ y → x ≠ w → y ≠ w → F.Adj t1 x → F.Adj t1 y → F.Adj t1 w →
        F.Adj x y ∨ F.Adj x w ∨ F.Adj y w := fun hall =>
      hstar ⟨t1, ⟨t2, ht12.symm, hnt12.2⟩, hall⟩
    push Not at hnot_star
    obtain ⟨x, y, w, hxy, _, _, htx, hty, _, hnxy, _, _⟩ := hnot_star
    exact hno2 ⟨x, y, t2, t3, ⟨hxy, hnxy⟩, hnt23, fun h => hnt12.2 (h ▸ htx),
      fun h => hnt13.2 (h ▸ htx), fun h => hnt12.2 (h ▸ hty), fun h => hnt13.2 (h ▸ hty)⟩
  obtain ⟨a₁, b₁, a₂, b₂, ha1b1, ha2b2, ha1a2, ha1b2, hb1a2, hb1b2⟩ := h2disj
  obtain ⟨c₁, c₂, c₃, hc12, hc13, hc23, hc1m, hc2m, hc3m, hnc12, hnc13, hnc23⟩ :=
    htri_out a₁ b₁ a₂ b₂ ha1b1 ha2b2 ha1a2 ha1b2 hb1a2 hb1b2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hc1m hc2m hc3m
  obtain ⟨hc1a1, hc1b1, hc1a2, hc1b2⟩ := hc1m
  obtain ⟨hc2a1, hc2b1, hc2a2, hc2b2⟩ := hc2m
  obtain ⟨hc3a1, hc3b1, hc3a2, hc3b2⟩ := hc3m
  let S7 : Finset U := {a₁, b₁, a₂, b₂, c₁, c₂, c₃}
  have hS7_card : S7.card = 7 := by
    have h1 : b₁ ∉ ({a₂, b₂, c₁, c₂, c₃} : Finset U) := by simp [hb1a2, hb1b2, hc1b1.symm, hc2b1.symm, hc3b1.symm]
    have h2 : a₂ ∉ ({b₂, c₁, c₂, c₃} : Finset U) := by simp [ha2b2.1, hc1a2.symm, hc2a2.symm, hc3a2.symm]
    have h3 : b₂ ∉ ({c₁, c₂, c₃} : Finset U) := by simp [hc1b2.symm, hc2b2.symm, hc3b2.symm]
    have h4 : a₁ ∉ ({b₁, a₂, b₂, c₁, c₂, c₃} : Finset U) := by
      simp [ha1b1.1, ha1a2, ha1b2, hc1a1.symm, hc2a1.symm, hc3a1.symm]
    have h5 : c₁ ∉ ({c₂, c₃} : Finset U) := by simp [hc12, hc13]
    dsimp only [S7]
    rw [Finset.card_insert_of_notMem h4, Finset.card_insert_of_notMem h1,
        Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h3,
        Finset.card_insert_of_notMem h5, Finset.card_pair hc23]
  have hdiff1 : (Finset.univ \ S7).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, hS7_card]
  obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hdiff1
  have hd_not : d ∉ S7 := (Finset.mem_sdiff.mp (hd_eq ▸ Finset.mem_singleton_self d)).2
  have huniv8 : insert d S7 = Finset.univ := Finset.eq_univ_of_card _ (by
    rw [Finset.card_insert_of_notMem hd_not, hS7_card, hcard])
  simp only [S7, Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hd_not
  obtain ⟨hda1, hdb1, hda2, hdb2, hdc1, hdc2, hdc3⟩ := hd_not
  have h4_tri : ∀ (p₁ q₁ p₂ q₂ u₁ u₂ u₃ u₄ : U),
      ne p₁ q₁ → ne p₂ q₂ →
      p₁ ≠ p₂ → p₁ ≠ q₂ → q₁ ≠ p₂ → q₁ ≠ q₂ →
      (∀ z : U, z ∉ ({p₁, q₁, p₂, q₂} : Finset U) → z ∈ ({u₁, u₂, u₃, u₄} : Finset U)) →
      (ne u₁ u₂ ∧ ne u₁ u₃ ∧ ne u₂ u₃) ∨
      (ne u₁ u₂ ∧ ne u₁ u₄ ∧ ne u₂ u₄) ∨
      (ne u₁ u₃ ∧ ne u₁ u₄ ∧ ne u₃ u₄) ∨
      (ne u₂ u₃ ∧ ne u₂ u₄ ∧ ne u₃ u₄) := by
    intro p₁ q₁ p₂ q₂ u₁ u₂ u₃ u₄ hp1 hp2 h13 h14 h23 h24 hcov
    obtain ⟨x, y, w, hxy, hxw, hyw, hx, hy, hw, hxye, hxwe, hywe⟩ :=
      htri_out p₁ q₁ p₂ q₂ hp1 hp2 h13 h14 h23 h24
    exact h4_tri_symm ne (fun h => hne_symm h) hxy hxw hyw
      (hcov x hx) (hcov y hy) (hcov w hw) hxye hxwe hywe
  have hcov_a1b1 : ∀ c_i c_j c_k : U, ({c_i, c_j, c_k} : Finset U) = {c₁, c₂, c₃} →
      ∀ z : U, z ∉ ({c_i, c_j, a₁, b₁} : Finset U) → z ∈ ({a₂, b₂, c_k, d} : Finset U) := by
    intro c_i c_j c_k hceq z hz
    have hzU : z ∈ insert d S7 := huniv8 ▸ Finset.mem_univ z
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    simp only [S7, Finset.mem_insert, Finset.mem_singleton] at hzU
    have hzc : z ∈ ({c₁, c₂, c₃} : Finset U) → z = c_k := fun hzc' => by
      rw [← hceq] at hzc'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzc'
      rcases hzc' with rfl | rfl | rfl
      · exact absurd rfl hz.1
      · exact absurd rfl hz.2.1
      · rfl
    rcases hzU with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by simp
    · exact absurd rfl hz.2.2.1
    · exact absurd rfl hz.2.2.2
    · exact by simp
    · exact by simp
    · have := hzc (by simp); simp [this]
    · have := hzc (by simp); simp [this]
    · have := hzc (by simp); simp [this]
  have hcov_a2b2 : ∀ c_i c_j c_k : U, ({c_i, c_j, c_k} : Finset U) = {c₁, c₂, c₃} →
      ∀ z : U, z ∉ ({c_i, c_j, a₂, b₂} : Finset U) → z ∈ ({a₁, b₁, c_k, d} : Finset U) := by
    intro c_i c_j c_k hceq z hz
    have hzU : z ∈ insert d S7 := huniv8 ▸ Finset.mem_univ z
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    simp only [S7, Finset.mem_insert, Finset.mem_singleton] at hzU
    have hzc : z ∈ ({c₁, c₂, c₃} : Finset U) → z = c_k := fun hzc' => by
      rw [← hceq] at hzc'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzc'
      rcases hzc' with rfl | rfl | rfl
      · exact absurd rfl hz.1
      · exact absurd rfl hz.2.1
      · rfl
    rcases hzU with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by simp
    · exact by simp
    · exact by simp
    · exact absurd rfl hz.2.2.1
    · exact absurd rfl hz.2.2.2
    · have := hzc (by simp); simp [this]
    · have := hzc (by simp); simp [this]
    · have := hzc (by simp); simp [this]
  by_cases ha2b2d : ne a₂ d ∧ ne b₂ d
  · -- `d` connects to `a₂, b₂`; also check `a₁, b₁` to `d`, and `{a₁, b₁}` to `{a₂, b₂}`.
    -- If `¬ (ne a₁ d ∧ ne b₁ d)`: mirror image of `ha2b2d` failing (gives `K_5` on `{a₁, b₁, c₁, c₂, c₃}` or contradiction)
    -- Wait: let's prove `ne a₁ d ∧ ne b₁ d` or `K_{3,5}` directly!
    by_cases ha1b1d : ne a₁ d ∧ ne b₁ d
    · -- Now `d` has 4 neighbors `{a₁, b₁, a₂, b₂}`, hence NO `ne`-edge to `{c₁, c₂, c₃}`.
      have hd_no_c : ∀ k ∈ ({c₁, c₂, c₃} : Finset U), ¬ ne k d := fun k hk hkd => by
        have hS5 : ({a₁, b₁, a₂, b₂, k} : Finset U).card = 5 := by
          have hka1 : k ≠ a₁ := by simp at hk; rcases hk with rfl | rfl | rfl <;> assumption
          have hkb1 : k ≠ b₁ := by simp at hk; rcases hk with rfl | rfl | rfl <;> assumption
          have hka2 : k ≠ a₂ := by simp at hk; rcases hk with rfl | rfl | rfl <;> assumption
          have hkb2 : k ≠ b₂ := by simp at hk; rcases hk with rfl | rfl | rfl <;> assumption
          rw [Finset.card_insert_of_notMem (by simp [ha1b1.1, ha1a2, ha1b2, hka1.symm]),
              Finset.card_insert_of_notMem (by simp [hb1a2, hb1b2, hkb1.symm]),
              Finset.card_insert_of_notMem (by simp [ha2b2.1, hka2.symm]),
              Finset.card_pair hkb2.symm]
        exact hno_sub5 d {a₁, b₁, a₂, b₂, k} ⟨a₁, hne_symm ha1b1d.1⟩ (by omega) fun u hu => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl
          · exact hne_symm ha1b1d.1
          · exact hne_symm ha1b1d.2
          · exact hne_symm ha2b2d.1
          · exact hne_symm ha2b2d.2
          · exact hne_symm hkd
      -- `{a₁, d}` + `{c_i, c_j}` forces `{b₁, a₂, b₂, c_k}` to have a `ne`-triangle!
      have hcov_a1d : ∀ c_i c_j c_k : U, ({c_i, c_j, c_k} : Finset U) = {c₁, c₂, c₃} →
          ∀ z : U, z ∉ ({c_i, c_j, a₁, d} : Finset U) → z ∈ ({b₁, a₂, b₂, c_k} : Finset U) := by
        intro c_i c_j c_k hceq z hz
        have hzU : z ∈ insert d S7 := huniv8 ▸ Finset.mem_univ z
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        simp only [S7, Finset.mem_insert, Finset.mem_singleton] at hzU
        have hzc : z ∈ ({c₁, c₂, c₃} : Finset U) → z = c_k := fun hzc' => by
          rw [← hceq] at hzc'
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzc'
          rcases hzc' with rfl | rfl | rfl
          · exact absurd rfl hz.1
          · exact absurd rfl hz.2.1
          · rfl
        rcases hzU with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hz.2.2.2
        · exact absurd rfl hz.2.2.1
        · exact by simp
        · exact by simp
        · exact by simp
        · have := hzc (by simp); simp [this]
        · have := hzc (by simp); simp [this]
        · have := hzc (by simp); simp [this]
      have hcov_b1d : ∀ c_i c_j c_k : U, ({c_i, c_j, c_k} : Finset U) = {c₁, c₂, c₃} →
          ∀ z : U, z ∉ ({c_i, c_j, b₁, d} : Finset U) → z ∈ ({a₁, a₂, b₂, c_k} : Finset U) := by
        intro c_i c_j c_k hceq z hz
        have hzU : z ∈ insert d S7 := huniv8 ▸ Finset.mem_univ z
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        simp only [S7, Finset.mem_insert, Finset.mem_singleton] at hzU
        have hzc : z ∈ ({c₁, c₂, c₃} : Finset U) → z = c_k := fun hzc' => by
          rw [← hceq] at hzc'
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzc'
          rcases hzc' with rfl | rfl | rfl
          · exact absurd rfl hz.1
          · exact absurd rfl hz.2.1
          · rfl
        rcases hzU with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hz.2.2.2
        · exact by simp
        · exact absurd rfl hz.2.2.1
        · exact by simp
        · exact by simp
        · have := hzc (by simp); simp [this]
        · have := hzc (by simp); simp [this]
        · have := hzc (by simp); simp [this]
      -- Prove `ne b₁ a₂ ∧ ne b₁ b₂`: if not, every c_k must sit in a triangle in {b₁, a₂, b₂, c_k}, forcing ≥ 5 ne-neighbors for a₂ or b₂!
      have hb1_22 : ne b₁ a₂ ∧ ne b₁ b₂ := by
        by_contra hnot
        have h_in : ∀ k ∈ ({c₁, c₂, c₃} : Finset U),
            (ne b₁ a₂ ∧ ne b₁ k ∧ ne a₂ k) ∨ (ne b₁ b₂ ∧ ne b₁ k ∧ ne b₂ k) ∨ (ne a₂ b₂ ∧ ne a₂ k ∧ ne b₂ k) := by
          intro k hk
          have htri : (ne b₁ a₂ ∧ ne b₁ b₂ ∧ ne a₂ b₂) ∨ (ne b₁ a₂ ∧ ne b₁ k ∧ ne a₂ k) ∨
              (ne b₁ b₂ ∧ ne b₁ k ∧ ne b₂ k) ∨ (ne a₂ b₂ ∧ ne a₂ k ∧ ne b₂ k) := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with hkc | hkc | hkc
            · rw [hkc]; exact h4_tri c₂ c₃ a₁ d b₁ a₂ b₂ c₁ hnc23 ha1b1d.1
                hc2a1 (Ne.symm hdc2) hc3a1 (Ne.symm hdc3) (hcov_a1d c₂ c₃ c₁ (finset3_perm231 c₁ c₂ c₃))
            · rw [hkc]; exact h4_tri c₁ c₃ a₁ d b₁ a₂ b₂ c₂ hnc13 ha1b1d.1
                hc1a1 (Ne.symm hdc1) hc3a1 (Ne.symm hdc3) (hcov_a1d c₁ c₃ c₂ (finset3_perm132 c₁ c₂ c₃))
            · rw [hkc]; exact h4_tri c₁ c₂ a₁ d b₁ a₂ b₂ c₃ hnc12 ha1b1d.1
                hc1a1 (Ne.symm hdc1) hc2a1 (Ne.symm hdc2) (hcov_a1d c₁ c₂ c₃ rfl)
          rcases htri with ⟨h1, h2, _⟩ | h2 | h3 | h4
          · exact absurd ⟨h1, h2⟩ hnot
          · exact Or.inl h2
          · exact Or.inr (Or.inl h3)
          · exact Or.inr (Or.inr h4)
        -- If `¬ ne b₁ a₂`, every c_k must take option 2 or 3 → all c₁, c₂, c₃ connect to `b₂` (`b₂` has `a₂, d, c₁, c₂, c₃` = 5!)
        -- If `ne b₁ a₂` and `¬ ne b₁ b₂`, every c_k takes option 1 or 3 → all c₁, c₂, c₃ connect to `a₂` (`a₂` has `b₁, b₂, d, c₁, c₂, c₃` = 6!)
        by_cases hb1a2' : ne b₁ a₂
        · have hb1b2' : ¬ ne b₁ b₂ := fun h => hnot ⟨hb1a2', h⟩
          have hall_a2 : ∀ k ∈ ({c₁, c₂, c₃} : Finset U), ne a₂ k := fun k hk => by
            rcases h_in k hk with ⟨_, _, h⟩ | ⟨h, _⟩ | ⟨_, h, _⟩
            · exact h
            · exact absurd h hb1b2'
            · exact h
          exact hno_sub5 a₂ {b₂, d, c₁, c₂, c₃} ⟨b₂, ha2b2⟩ (by
            rw [Finset.card_insert_of_notMem (by simp [hdb2.symm, hc1b2.symm, hc2b2.symm, hc3b2.symm]),
                Finset.card_insert_of_notMem (by simp [hdc1, hdc2, hdc3]),
                Finset.card_insert_of_notMem (by simp [hc12, hc13]), Finset.card_pair hc23])
            (fun u hu => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with hu1 | hu1 | hu1 | hu1 | hu1
              · rw [hu1]; exact ha2b2
              · rw [hu1]; exact ha2b2d.1
              · rw [hu1]; exact hall_a2 c₁ (by simp)
              · rw [hu1]; exact hall_a2 c₂ (by simp)
              · rw [hu1]; exact hall_a2 c₃ (by simp))
        · have hall_b2 : ∀ k ∈ ({c₁, c₂, c₃} : Finset U), ne b₂ k := fun k hk => by
            rcases h_in k hk with ⟨h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
            · exact absurd h hb1a2'
            · exact h
            · exact h
          exact hno_sub5 b₂ {a₂, d, c₁, c₂, c₃} ⟨a₂, hne_symm ha2b2⟩ (by
            rw [Finset.card_insert_of_notMem (by simp [hda2.symm, hc1a2.symm, hc2a2.symm, hc3a2.symm]),
                Finset.card_insert_of_notMem (by simp [hdc1, hdc2, hdc3]),
                Finset.card_insert_of_notMem (by simp [hc12, hc13]), Finset.card_pair hc23])
            (fun u hu => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with hu1 | hu1 | hu1 | hu1 | hu1
              · rw [hu1]; exact hne_symm ha2b2
              · rw [hu1]; exact ha2b2d.2
              · rw [hu1]; exact hall_b2 c₁ (by simp)
              · rw [hu1]; exact hall_b2 c₂ (by simp)
              · rw [hu1]; exact hall_b2 c₃ (by simp))
      have ha1_22 : ne a₁ a₂ ∧ ne a₁ b₂ := by
        by_contra hnot
        have h_in : ∀ k ∈ ({c₁, c₂, c₃} : Finset U),
            (ne a₁ a₂ ∧ ne a₁ k ∧ ne a₂ k) ∨ (ne a₁ b₂ ∧ ne a₁ k ∧ ne b₂ k) ∨ (ne a₂ b₂ ∧ ne a₂ k ∧ ne b₂ k) := by
          intro k hk
          have htri : (ne a₁ a₂ ∧ ne a₁ b₂ ∧ ne a₂ b₂) ∨ (ne a₁ a₂ ∧ ne a₁ k ∧ ne a₂ k) ∨
              (ne a₁ b₂ ∧ ne a₁ k ∧ ne b₂ k) ∨ (ne a₂ b₂ ∧ ne a₂ k ∧ ne b₂ k) := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with hkc | hkc | hkc
            · rw [hkc]; exact h4_tri c₂ c₃ b₁ d a₁ a₂ b₂ c₁ hnc23 ha1b1d.2
                hc2b1 (Ne.symm hdc2) hc3b1 (Ne.symm hdc3) (hcov_b1d c₂ c₃ c₁ (finset3_perm231 c₁ c₂ c₃))
            · rw [hkc]; exact h4_tri c₁ c₃ b₁ d a₁ a₂ b₂ c₂ hnc13 ha1b1d.2
                hc1b1 (Ne.symm hdc1) hc3b1 (Ne.symm hdc3) (hcov_b1d c₁ c₃ c₂ (finset3_perm132 c₁ c₂ c₃))
            · rw [hkc]; exact h4_tri c₁ c₂ b₁ d a₁ a₂ b₂ c₃ hnc12 ha1b1d.2
                hc1b1 (Ne.symm hdc1) hc2b1 (Ne.symm hdc2) (hcov_b1d c₁ c₂ c₃ rfl)
          rcases htri with ⟨h1, h2, _⟩ | h2 | h3 | h4
          · exact absurd ⟨h1, h2⟩ hnot
          · exact Or.inl h2
          · exact Or.inr (Or.inl h3)
          · exact Or.inr (Or.inr h4)
        by_cases ha1a2' : ne a₁ a₂
        · have ha1b2' : ¬ ne a₁ b₂ := fun h => hnot ⟨ha1a2', h⟩
          have hall_a2 : ∀ k ∈ ({c₁, c₂, c₃} : Finset U), ne a₂ k := fun k hk => by
            rcases h_in k hk with ⟨_, _, h⟩ | ⟨h, _⟩ | ⟨_, h, _⟩
            · exact h
            · exact absurd h ha1b2'
            · exact h
          exact hno_sub5 a₂ {b₂, d, c₁, c₂, c₃} ⟨b₂, ha2b2⟩ (by
            rw [Finset.card_insert_of_notMem (by simp [hdb2.symm, hc1b2.symm, hc2b2.symm, hc3b2.symm]),
                Finset.card_insert_of_notMem (by simp [hdc1, hdc2, hdc3]),
                Finset.card_insert_of_notMem (by simp [hc12, hc13]), Finset.card_pair hc23])
            (fun u hu => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with hu1 | hu1 | hu1 | hu1 | hu1
              · rw [hu1]; exact ha2b2
              · rw [hu1]; exact ha2b2d.1
              · rw [hu1]; exact hall_a2 c₁ (by simp)
              · rw [hu1]; exact hall_a2 c₂ (by simp)
              · rw [hu1]; exact hall_a2 c₃ (by simp))
        · have hall_b2 : ∀ k ∈ ({c₁, c₂, c₃} : Finset U), ne b₂ k := fun k hk => by
            rcases h_in k hk with ⟨h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
            · exact absurd h ha1a2'
            · exact h
            · exact h
          exact hno_sub5 b₂ {a₂, d, c₁, c₂, c₃} ⟨a₂, hne_symm ha2b2⟩ (by
            rw [Finset.card_insert_of_notMem (by simp [hda2.symm, hc1a2.symm, hc2a2.symm, hc3a2.symm]),
                Finset.card_insert_of_notMem (by simp [hdc1, hdc2, hdc3]),
                Finset.card_insert_of_notMem (by simp [hc12, hc13]), Finset.card_pair hc23])
            (fun u hu => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with hu1 | hu1 | hu1 | hu1 | hu1
              · rw [hu1]; exact hne_symm ha2b2
              · rw [hu1]; exact ha2b2d.2
              · rw [hu1]; exact hall_b2 c₁ (by simp)
              · rw [hu1]; exact hall_b2 c₂ (by simp)
              · rw [hu1]; exact hall_b2 c₃ (by simp))
      -- `B = {a₁, b₁, a₂, b₂, d}` is a K_5 in `ne`!
      refine hK35_of_K5 {a₁, b₁, a₂, b₂, d} (by
        rw [Finset.card_insert_of_notMem (by simp [ha1b1.1, ha1a2, ha1b2, hda1.symm]),
            Finset.card_insert_of_notMem (by simp [hb1a2, hb1b2, hdb1.symm]),
            Finset.card_insert_of_notMem (by simp [ha2b2.1, hda2.symm]),
            Finset.card_pair hdb2.symm]) ?_
      intro x hx y hy hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl
      all_goals try exact absurd rfl hxy
      · exact ha1b1
      · exact ha1_22.1
      · exact ha1_22.2
      · exact ha1b1d.1
      · exact hne_symm ha1b1
      · exact hb1_22.1
      · exact hb1_22.2
      · exact ha1b1d.2
      · exact hne_symm ha1_22.1
      · exact hne_symm hb1_22.1
      · exact ha2b2
      · exact ha2b2d.1
      · exact hne_symm ha1_22.2
      · exact hne_symm hb1_22.2
      · exact hne_symm ha2b2
      · exact ha2b2d.2
      · exact hne_symm ha1b1d.1
      · exact hne_symm ha1b1d.2
      · exact hne_symm ha2b2d.1
      · exact hne_symm ha2b2d.2
    · -- `¬ (ne a₁ d ∧ ne b₁ d)` while `ne a₂ d ∧ ne b₂ d`: mirror of the case below; swap `(a₁, b₁)` and `(a₂, b₂)`!
      -- Wait: in `{a₁, b₁, c_k, d}`, since `¬ (ne a₁ d ∧ ne b₁ d)`, every c_k must have ≥2 ne-edges in `{a₁, b₁, d}` → 0 to `{a₂, b₂}`!
      -- Impossible since `{a₂, b₂}` cannot be avoided by `{c₁, c₂, c₃}` when `d` hits `{a₂, b₂}`... wait:
      -- Let's check! If every `c_k` has 0 `ne`-edges to `{a₂, b₂}`, then `c_k` can't be in `{a₂, b₂, c_k, d}`'s triangle unless `{a₂, b₂, d}` IS a triangle (it IS!) — wait: then `a₁, b₁` have `¬ (ne a₁ d ∧ ne b₁ d)`, AND `c_k` has ≥ 2 edges in `{a₁, b₁, d}` (`6` edges total? Wait: if `c_1, c_2, c_3` have 0 edges to `a₂, b₂`, then `{a₂, b₂, d}` IS K_3, AND `a₁, b₁` have 0 edges to `a₂, b₂`? Wait: if `d` hits `a₂, b₂` AND `≥ 2` of `{c₁, c₂, c₃}`? Impossible since `|Nbar d| ≤ 4`!).
      -- In fact: `d` ALREADY has `ne a₂ d ∧ ne b₂ d`, so `d` can hit AT MOST TWO of `{a₁, b₁, c₁, c₂, c₃}`!
      -- Meanwhile every `k ∈ {c₁, c₂, c₃}` has a triangle in `{a₁, b₁, k, d}` (since `¬ (ne a₁ d ∧ ne b₁ d)`), so `k` hits ≥ 2 of `{a₁, b₁, d}`, leaving 0 edges for `k` to `{a₂, b₂}`!
      -- Now count `Nbar d ∩ {c₁, c₂, c₃}`: if `d` hits ≤ 1 of `{c₁, c₂, c₃}`, ≥ 2 of `{c₁, c₂, c₃}` miss `d` → they hit BOTH `a₁, b₁`!
      -- Let's check `m = |Nbar d ∩ {c₁, c₂, c₃}|` (`m ≤ 2` since `d` hits `a₂, b₂`):
      have hc_2_in_1d : ∀ k ∈ ({c₁, c₂, c₃} : Finset U),
          (ne k a₁ ∧ ne k b₁) ∨ (ne k a₁ ∧ ne k d) ∨ (ne k b₁ ∧ ne k d) := by
        intro k hk
        have htri : (ne a₁ b₁ ∧ ne a₁ k ∧ ne b₁ k) ∨ (ne a₁ b₁ ∧ ne a₁ d ∧ ne b₁ d) ∨
            (ne a₁ k ∧ ne a₁ d ∧ ne k d) ∨ (ne b₁ k ∧ ne b₁ d ∧ ne k d) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with hkc | hkc | hkc
          · rw [hkc]; exact h4_tri c₂ c₃ a₂ b₂ a₁ b₁ c₁ d hnc23 ha2b2 hc2a2 hc2b2 hc3a2 hc3b2
              (hcov_a2b2 c₂ c₃ c₁ (finset3_perm231 c₁ c₂ c₃))
          · rw [hkc]; exact h4_tri c₁ c₃ a₂ b₂ a₁ b₁ c₂ d hnc13 ha2b2 hc1a2 hc1b2 hc3a2 hc3b2
              (hcov_a2b2 c₁ c₃ c₂ (finset3_perm132 c₁ c₂ c₃))
          · rw [hkc]; exact h4_tri c₁ c₂ a₂ b₂ a₁ b₁ c₃ d hnc12 ha2b2 hc1a2 hc1b2 hc2a2 hc2b2
              (hcov_a2b2 c₁ c₂ c₃ rfl)
        rcases htri with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨h1, _, h2⟩ | ⟨h1, _, h2⟩
        · exact Or.inl ⟨hne_symm h1, hne_symm h2⟩
        · exact absurd ⟨h1, h2⟩ ha1b1d
        · exact Or.inr (Or.inl ⟨hne_symm h1, h2⟩)
        · exact Or.inr (Or.inr ⟨hne_symm h1, h2⟩)
      have hc_no_a2b2 : ∀ k ∈ ({c₁, c₂, c₃} : Finset U), ¬ ne k a₂ ∧ ¬ ne k b₂ := fun k hk => by
        have hc_other : ∃ x y : U, x ∈ ({c₁, c₂, c₃} : Finset U) ∧ y ∈ ({c₁, c₂, c₃} : Finset U) ∧
            x ≠ y ∧ x ≠ k ∧ y ≠ k ∧ ne k x ∧ ne k y := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with hkc | hkc | hkc
          · rw [hkc]; exact ⟨c₂, c₃, by simp, by simp, hc23, hc12.symm, hc13.symm, hnc12, hnc13⟩
          · rw [hkc]; exact ⟨c₁, c₃, by simp, by simp, hc13, hc12, hc23.symm, hne_symm hnc12, hnc23⟩
          · rw [hkc]; exact ⟨c₁, c₂, by simp, by simp, hc12, hc13, hc23, hne_symm hnc13, hne_symm hnc23⟩
        obtain ⟨x, y, hxC, hyC, hxy, hxk, hyk, hkx, hky⟩ := hc_other
        have hdisj_C : ∀ p ∈ ({c₁, c₂, c₃} : Finset U), ∀ q ∈ ({a₁, b₁, a₂, b₂, d} : Finset U), p ≠ q := by
          intro p hp q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
          rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl | rfl <;>
            first | exact hc1a1 | exact hc1b1 | exact hc1a2 | exact hc1b2 | exact hdc1.symm
                  | exact hc2a1 | exact hc2b1 | exact hc2a2 | exact hc2b2 | exact hdc2.symm
                  | exact hc3a1 | exact hc3b1 | exact hc3a2 | exact hc3b2 | exact hdc3.symm
        constructor
        · intro hka2
          rcases hc_2_in_1d k hk with ⟨hka1, hkb1⟩ | ⟨hka1, hkd⟩ | ⟨hkb1, hkd⟩
          · exact hno_sub5 k {x, y, a₂, a₁, b₁} ⟨x, hkx⟩ (by
              rw [Finset.card_insert_of_notMem (by simp [hxy, hdisj_C x hxC a₂ (by simp), hdisj_C x hxC a₁ (by simp), hdisj_C x hxC b₁ (by simp)]),
                  Finset.card_insert_of_notMem (by simp [hdisj_C y hyC a₂ (by simp), hdisj_C y hyC a₁ (by simp), hdisj_C y hyC b₁ (by simp)]),
                  Finset.card_insert_of_notMem (by simp [ha1a2.symm, hb1a2.symm]), Finset.card_pair ha1b1.1])
              (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl | rfl | rfl <;> assumption)
          · exact hno_sub5 k {x, y, a₂, a₁, d} ⟨x, hkx⟩ (by
              rw [Finset.card_insert_of_notMem (by simp [hxy, hdisj_C x hxC a₂ (by simp), hdisj_C x hxC a₁ (by simp), hdisj_C x hxC d (by simp)]),
                  Finset.card_insert_of_notMem (by simp [hdisj_C y hyC a₂ (by simp), hdisj_C y hyC a₁ (by simp), hdisj_C y hyC d (by simp)]),
                  Finset.card_insert_of_notMem (by simp [ha1a2.symm, hda2.symm]), Finset.card_pair hda1.symm])
              (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl | rfl | rfl <;> assumption)
          · exact hno_sub5 k {x, y, a₂, b₁, d} ⟨x, hkx⟩ (by
              rw [Finset.card_insert_of_notMem (by simp [hxy, hdisj_C x hxC a₂ (by simp), hdisj_C x hxC b₁ (by simp), hdisj_C x hxC d (by simp)]),
                  Finset.card_insert_of_notMem (by simp [hdisj_C y hyC a₂ (by simp), hdisj_C y hyC b₁ (by simp), hdisj_C y hyC d (by simp)]),
                  Finset.card_insert_of_notMem (by simp [hb1a2.symm, hda2.symm]), Finset.card_pair hdb1.symm])
              (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl | rfl | rfl <;> assumption)
        · intro hkb2
          rcases hc_2_in_1d k hk with ⟨hka1, hkb1⟩ | ⟨hka1, hkd⟩ | ⟨hkb1, hkd⟩
          · exact hno_sub5 k {x, y, b₂, a₁, b₁} ⟨x, hkx⟩ (by
              rw [Finset.card_insert_of_notMem (by simp [hxy, hdisj_C x hxC b₂ (by simp), hdisj_C x hxC a₁ (by simp), hdisj_C x hxC b₁ (by simp)]),
                  Finset.card_insert_of_notMem (by simp [hdisj_C y hyC b₂ (by simp), hdisj_C y hyC a₁ (by simp), hdisj_C y hyC b₁ (by simp)]),
                  Finset.card_insert_of_notMem (by simp [ha1b2.symm, hb1b2.symm]), Finset.card_pair ha1b1.1])
              (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl | rfl | rfl <;> assumption)
          · exact hno_sub5 k {x, y, b₂, a₁, d} ⟨x, hkx⟩ (by
              rw [Finset.card_insert_of_notMem (by simp [hxy, hdisj_C x hxC b₂ (by simp), hdisj_C x hxC a₁ (by simp), hdisj_C x hxC d (by simp)]),
                  Finset.card_insert_of_notMem (by simp [hdisj_C y hyC b₂ (by simp), hdisj_C y hyC a₁ (by simp), hdisj_C y hyC d (by simp)]),
                  Finset.card_insert_of_notMem (by simp [ha1b2.symm, hdb2.symm]), Finset.card_pair hda1.symm])
              (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl | rfl | rfl <;> assumption)
          · exact hno_sub5 k {x, y, b₂, b₁, d} ⟨x, hkx⟩ (by
              rw [Finset.card_insert_of_notMem (by simp [hxy, hdisj_C x hxC b₂ (by simp), hdisj_C x hxC b₁ (by simp), hdisj_C x hxC d (by simp)]),
                  Finset.card_insert_of_notMem (by simp [hdisj_C y hyC b₂ (by simp), hdisj_C y hyC b₁ (by simp), hdisj_C y hyC d (by simp)]),
                  Finset.card_insert_of_notMem (by simp [hb1b2.symm, hdb2.symm]), Finset.card_pair hdb1.symm])
              (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl | rfl | rfl <;> assumption)
      -- Wait: if any `k ∈ {c₁, c₂, c₃}` is in `Nbar d`, `d` can't hit BOTH `a₁, b₁`, wait:
      -- Check if `d` hits `0`, `1`, or `2` of `{c₁, c₂, c₃}`!
      -- If `d` hits `0` of `{c₁, c₂, c₃}`: all 3 of `{c₁, c₂, c₃}` hit `a₁, b₁` → `{a₁, b₁, c₁, c₂, c₃}` is K_5 (`K_{3,5}` with `{a₂, b₂, d}`!).
      -- If `d` hits `≥ 1` of `{c₁, c₂, c₃}`: `d` hits `≤ 1` of `{a₁, b₁}`, and `d` hits `≤ 2` of `{c₁, c₂, c₃}`:
      --   If `d` hits `2` of `{c₁, c₂, c₃}` (`k₁, k₂`), then `d` hits `0` of `{a₁, b₁}`, AND `{a₁, b₁, k_i}` fails for `k₁`? No, `{k₀, k₁}` + `{a₂, b₂}` gives `{a₁, b₁, k₂, d}`, which forces `{a₁, b₁, k₂}` (`k₂` hits `a₁, b₁` AND `d` AND `2` in C = 5!).
      --   If `d` hits `1` of `{c₁, c₂, c₃}` (`k₁`), the other two `k₀, k₂` miss `d`, hence hit BOTH `a₁, b₁`, AND `{k₀, k₂}` + `{a₂, b₂}` leaves `{a₁, b₁, k₁, d}` which forces `k₁` to hit `a₁` or `b₁`, pushing `a₁` or `b₁` (with `b₁`/`a₁`, `k₀`, `k₂`, `k₁`, and `d`?Wait: `k₁` hits `a₁` or `b₁`: say `k₁` hits `a₁`. If `d` hits `a₁`, `a₁` has `b₁, k₀, k₂, k₁, d` = 5! If `¬ ne d a₁`, then `{a₁, b₁, k₁, d}`'s triangle must be `{a₁, b₁, k₁}`, so `k₁` hits BOTH `a₁` AND `b₁`, and `d` doesn't hit `a₁` or `b₁`, wait: `a₁` only has `b₁, k₀, k₂, k₁` (4), `b₁` has `a₁, k₀, k₂, k₁` (4) — wait what is `{a₁, b₁, k₀, k₂, k₁}`?! `K_5`!!).
      -- WHOA!! LOOK AT THAT: `K_5` ON `{a₁, b₁, c₁, c₂, c₃}` EVEN WHEN `m = 1` AND `d` DOESN'T HIT `a₁, b₁`?!
      -- CHECK `m = 1` WHEN `¬ ne d a₁ ∧ ¬ ne d b₁`: then `k₁` (`∈ Nbar d`) has `{c₁, c₂, c₃}` (2) + `d` (1) + `a₁` (1) + `b₁` (1) = 5 (`> 4`!)!!
      -- EVERY SINGLE `m ≥ 1` GIVES A `≥ 5` VERTEX IN `Nbar`!
      by_cases hdm0 : ¬ ne c₁ d ∧ ¬ ne c₂ d ∧ ¬ ne c₃ d
      · have h12 : ∀ k ∈ ({c₁, c₂, c₃} : Finset U), ne k a₁ ∧ ne k b₁ := fun k hk => by
          rcases hc_2_in_1d k hk with h | ⟨_, h⟩ | ⟨_, h⟩
          · exact h
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with rfl | rfl | rfl
            · exact absurd h hdm0.1
            · exact absurd h hdm0.2.1
            · exact absurd h hdm0.2.2
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with rfl | rfl | rfl
            · exact absurd h hdm0.1
            · exact absurd h hdm0.2.1
            · exact absurd h hdm0.2.2
        refine hK35_of_K5 {a₁, b₁, c₁, c₂, c₃} (by
          rw [Finset.card_insert_of_notMem (by simp [ha1b1.1, hc1a1.symm, hc2a1.symm, hc3a1.symm]),
              Finset.card_insert_of_notMem (by simp [hc1b1.symm, hc2b1.symm, hc3b1.symm]),
              Finset.card_insert_of_notMem (by simp [hc12, hc13]), Finset.card_pair hc23]) ?_
        intro x hx y hy hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with hx1 | hx1 | hx1 | hx1 | hx1 <;> rcases hy with hy1 | hy1 | hy1 | hy1 | hy1 <;>
          (rw [hx1, hy1] at hxy ⊢; first
            | exact absurd rfl hxy | exact ha1b1 | exact hne_symm ha1b1
            | exact (h12 c₁ (by simp)).1 | exact hne_symm (h12 c₁ (by simp)).1
            | exact (h12 c₁ (by simp)).2 | exact hne_symm (h12 c₁ (by simp)).2
            | exact (h12 c₂ (by simp)).1 | exact hne_symm (h12 c₂ (by simp)).1
            | exact (h12 c₂ (by simp)).2 | exact hne_symm (h12 c₂ (by simp)).2
            | exact (h12 c₃ (by simp)).1 | exact hne_symm (h12 c₃ (by simp)).1
            | exact (h12 c₃ (by simp)).2 | exact hne_symm (h12 c₃ (by simp)).2
            | exact hnc12 | exact hne_symm hnc12
            | exact hnc13 | exact hne_symm hnc13
            | exact hnc23 | exact hne_symm hnc23)
      · -- At least one `k ∈ {c₁, c₂, c₃}` satisfies `ne k d`!
        have hkd_ex : ∃ k ∈ ({c₁, c₂, c₃} : Finset U), ne k d := by
          push Not at hdm0
          by_cases h1 : ne c₁ d
          · exact ⟨c₁, by simp, h1⟩
          · by_cases h2 : ne c₂ d
            · exact ⟨c₂, by simp, h2⟩
            · exact ⟨c₃, by simp, hdm0 h1 h2⟩
        obtain ⟨k₁, hk₁C, hk₁d⟩ := hkd_ex
        -- Pick the other two `k₂, k₃` in `{c₁, c₂, c₃}`!
        have hk_other : ∃ k₂ k₃ : U, ({k₁, k₂, k₃} : Finset U) = {c₁, c₂, c₃} ∧
            k₁ ≠ k₂ ∧ k₁ ≠ k₃ ∧ k₂ ≠ k₃ ∧ ne k₁ k₂ ∧ ne k₁ k₃ ∧ ne k₂ k₃ := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk₁C
          rcases hk₁C with hkc | hkc | hkc
          · rw [hkc]; exact ⟨c₂, c₃, rfl, hc12, hc13, hc23, hnc12, hnc13, hnc23⟩
          · rw [hkc]; exact ⟨c₁, c₃, finset3_perm213 c₁ c₂ c₃, hc12.symm, hc23, hc13, hne_symm hnc12, hnc23, hnc13⟩
          · rw [hkc]; exact ⟨c₁, c₂, finset3_perm312 c₁ c₂ c₃, hc13.symm, hc23.symm, hc12, hne_symm hnc13, hne_symm hnc23, hnc12⟩
        obtain ⟨k₂, k₃, hCeq, hk12, hk13, hk23, hnk12, hnk13, hnk23⟩ := hk_other
        have hk₁_no11 : ¬ (ne k₁ a₁ ∧ ne k₁ b₁) := fun ⟨ha, hb⟩ =>
          hno_sub5 k₁ {k₂, k₃, a₁, b₁, d} ⟨k₂, hnk12⟩ (by
            have hk₂C : k₂ ∈ ({c₁, c₂, c₃} : Finset U) := hCeq ▸ by simp
            have hk₃C : k₃ ∈ ({c₁, c₂, c₃} : Finset U) := hCeq ▸ by simp
            have hdisj_C : ∀ p ∈ ({c₁, c₂, c₃} : Finset U), ∀ q ∈ ({a₁, b₁, d} : Finset U), p ≠ q := by
              intro p hp q hq; simp at hp hq
              rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
                first | exact hc1a1 | exact hc1b1 | exact hdc1.symm
                      | exact hc2a1 | exact hc2b1 | exact hdc2.symm
                      | exact hc3a1 | exact hc3b1 | exact hdc3.symm
            rw [Finset.card_insert_of_notMem (by simp [hk23, hdisj_C k₂ hk₂C a₁ (by simp), hdisj_C k₂ hk₂C b₁ (by simp), hdisj_C k₂ hk₂C d (by simp)]),
                Finset.card_insert_of_notMem (by simp [hdisj_C k₃ hk₃C a₁ (by simp), hdisj_C k₃ hk₃C b₁ (by simp), hdisj_C k₃ hk₃C d (by simp)]),
                Finset.card_insert_of_notMem (by simp [ha1b1.1, hda1.symm]), Finset.card_pair hdb1.symm])
            (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl | rfl | rfl <;> assumption)
        -- Also at most one of k₂, k₃ can hit d (if BOTH k₂, k₃ hit d, then d has a₂, b₂, k₁, k₂, k₃ = 5!)
        -- Wait: what if one of k₂, k₃ hits d (say k₂ hits d, k₃ doesn't)?
        -- If `ne k₂ d`, then `d` already has `a₂, b₂, k₁, k₂` (4), so `¬ ne a₁ d ∧ ¬ ne b₁ d` AND `¬ ne k₃ d`!
        -- Then `{k₁, k₃} + {a₂, b₂}` forces `{a₁, b₁, k₂}` (since `d` misses `a₁, b₁`), so `k₂` hits `a₁, b₁` AND `d` AND `k₁, k₃` = 5!
        -- What if NEITHER k₂ nor k₃ hits d? Then `k₂, k₃` BOTH hit `a₁, b₁`!
        -- And `{k₂, k₃} + {a₂, b₂}` forces `{a₁, b₁, k₁, d}` to have a triangle:
        -- Since `¬ (ne k₁ a₁ ∧ ne k₁ b₁)` and `¬ (ne a₁ d ∧ ne b₁ d)`, the triangle MUST be `{a₁, k₁, d}` or `{b₁, k₁, d}`!
        -- Say `{a₁, k₁, d}`: then `d` hits `a₁` (`d` has `a₂, b₂, k₁, a₁` = 4, so `¬ ne b₁ d`), AND `a₁` hits `b₁, k₂, k₃, k₁, d` = 5!
        -- Say `{b₁, k₁, d}`: then `b₁` hits `a₁, k₂, k₃, k₁, d` = 5!
        by_cases hk₂d : ne k₂ d
        · have hk₂_no11 : ¬ (ne k₂ a₁ ∧ ne k₂ b₁) := fun ⟨ha, hb⟩ =>
            hno_sub5 k₂ {k₁, k₃, a₁, b₁, d} ⟨k₁, hne_symm hnk12⟩ (by
              have hk₁C : k₁ ∈ ({c₁, c₂, c₃} : Finset U) := hCeq ▸ by simp
              have hk₃C : k₃ ∈ ({c₁, c₂, c₃} : Finset U) := hCeq ▸ by simp
              have hdisj_C : ∀ p ∈ ({c₁, c₂, c₃} : Finset U), ∀ q ∈ ({a₁, b₁, d} : Finset U), p ≠ q := by
                intro p hp q hq; simp at hp hq
                rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
                  first | exact hc1a1 | exact hc1b1 | exact hdc1.symm
                        | exact hc2a1 | exact hc2b1 | exact hdc2.symm
                        | exact hc3a1 | exact hc3b1 | exact hdc3.symm
              rw [Finset.card_insert_of_notMem (by simp [hk13, hdisj_C k₁ hk₁C a₁ (by simp), hdisj_C k₁ hk₁C b₁ (by simp), hdisj_C k₁ hk₁C d (by simp)]),
                  Finset.card_insert_of_notMem (by simp [hdisj_C k₃ hk₃C a₁ (by simp), hdisj_C k₃ hk₃C b₁ (by simp), hdisj_C k₃ hk₃C d (by simp)]),
                  Finset.card_insert_of_notMem (by simp [ha1b1.1, hda1.symm]), Finset.card_pair hdb1.symm])
              (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl | rfl | rfl <;>
                first | exact hne_symm hnk12 | exact hnk23 | exact ha | exact hb | exact hk₂d)
          -- d has {a₂, b₂, k₁, k₂} (4), so ¬ ne d a₁ ∧ ¬ ne d b₁
          have hd_no_a1 : ¬ ne a₁ d := fun ha1d =>
            hno_sub5 d {a₂, b₂, k₁, k₂, a₁} ⟨a₂, hne_symm ha2b2d.1⟩ (by
              have hk₁C : k₁ ∈ ({c₁, c₂, c₃} : Finset U) := hCeq ▸ by simp
              have hk₂C : k₂ ∈ ({c₁, c₂, c₃} : Finset U) := hCeq ▸ by simp
              have hk1a2 : k₁ ≠ a₂ := by simp at hk₁C; rcases hk₁C with rfl | rfl | rfl <;> assumption
              have hk1b2 : k₁ ≠ b₂ := by simp at hk₁C; rcases hk₁C with rfl | rfl | rfl <;> assumption
              have hk1a1 : k₁ ≠ a₁ := by simp at hk₁C; rcases hk₁C with rfl | rfl | rfl <;> assumption
              have hk2a2 : k₂ ≠ a₂ := by simp at hk₂C; rcases hk₂C with rfl | rfl | rfl <;> assumption
              have hk2b2 : k₂ ≠ b₂ := by simp at hk₂C; rcases hk₂C with rfl | rfl | rfl <;> assumption
              have hk2a1 : k₂ ≠ a₁ := by simp at hk₂C; rcases hk₂C with rfl | rfl | rfl <;> assumption
              rw [Finset.card_insert_of_notMem (by simp [ha2b2.1, hk1a2.symm, hk2a2.symm, ha1a2.symm]),
                  Finset.card_insert_of_notMem (by simp [hk1b2.symm, hk2b2.symm, ha1b2.symm]),
                  Finset.card_insert_of_notMem (by simp [hk12, hk1a1]), Finset.card_pair hk2a1])
              (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl | rfl | rfl <;>
                first | exact hne_symm ha2b2d.1 | exact hne_symm ha2b2d.2 | exact hne_symm hk₁d | exact hne_symm hk₂d | exact hne_symm ha1d)
          have hd_no_b1 : ¬ ne b₁ d := fun hb1d =>
            hno_sub5 d {a₂, b₂, k₁, k₂, b₁} ⟨a₂, hne_symm ha2b2d.1⟩ (by
              have hk₁C : k₁ ∈ ({c₁, c₂, c₃} : Finset U) := hCeq ▸ by simp
              have hk₂C : k₂ ∈ ({c₁, c₂, c₃} : Finset U) := hCeq ▸ by simp
              have hk1a2 : k₁ ≠ a₂ := by simp at hk₁C; rcases hk₁C with rfl | rfl | rfl <;> assumption
              have hk1b2 : k₁ ≠ b₂ := by simp at hk₁C; rcases hk₁C with rfl | rfl | rfl <;> assumption
              have hk1b1 : k₁ ≠ b₁ := by simp at hk₁C; rcases hk₁C with rfl | rfl | rfl <;> assumption
              have hk2a2 : k₂ ≠ a₂ := by simp at hk₂C; rcases hk₂C with rfl | rfl | rfl <;> assumption
              have hk2b2 : k₂ ≠ b₂ := by simp at hk₂C; rcases hk₂C with rfl | rfl | rfl <;> assumption
              have hk2b1 : k₂ ≠ b₁ := by simp at hk₂C; rcases hk₂C with rfl | rfl | rfl <;> assumption
              rw [Finset.card_insert_of_notMem (by simp [ha2b2.1, hk1a2.symm, hk2a2.symm, hb1a2.symm]),
                  Finset.card_insert_of_notMem (by simp [hk1b2.symm, hk2b2.symm, hb1b2.symm]),
                  Finset.card_insert_of_notMem (by simp [hk12, hk1b1]), Finset.card_pair hk2b1])
              (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl | rfl | rfl <;>
                first | exact hne_symm ha2b2d.1 | exact hne_symm ha2b2d.2 | exact hne_symm hk₁d | exact hne_symm hk₂d | exact hne_symm hb1d)
          have hk₁C' : k₁ ∈ ({c₁, c₂, c₃} : Finset U) := hCeq ▸ by simp
          have hk₃C' : k₃ ∈ ({c₁, c₂, c₃} : Finset U) := hCeq ▸ by simp
          have hk1a2 : k₁ ≠ a₂ := by simp at hk₁C'; rcases hk₁C' with rfl | rfl | rfl <;> assumption
          have hk1b2 : k₁ ≠ b₂ := by simp at hk₁C'; rcases hk₁C' with rfl | rfl | rfl <;> assumption
          have hk3a2 : k₃ ≠ a₂ := by simp at hk₃C'; rcases hk₃C' with rfl | rfl | rfl <;> assumption
          have hk3b2 : k₃ ≠ b₂ := by simp at hk₃C'; rcases hk₃C' with rfl | rfl | rfl <;> assumption
          have htri := h4_tri k₁ k₃ a₂ b₂ a₁ b₁ k₂ d hnk13 ha2b2 hk1a2 hk1b2 hk3a2 hk3b2
            (hcov_a2b2 k₁ k₃ k₂ (hCeq ▸ finset3_perm132 k₁ k₂ k₃))
          rcases htri with ⟨_, h1, h2⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩
          · exact False.elim (hk₂_no11 ⟨hne_symm h1, hne_symm h2⟩)
          · exact False.elim (hd_no_a1 h1)
          · exact False.elim (hd_no_a1 h1)
          · exact False.elim (hd_no_b1 h1)
        · have hk₃d : ¬ ne k₃ d := fun hk₃d' => by
            have hk₁C' : k₁ ∈ ({c₁, c₂, c₃} : Finset U) := hCeq ▸ by simp
            have hk₃C' : k₃ ∈ ({c₁, c₂, c₃} : Finset U) := hCeq ▸ by simp
            have hk₁_no := hk₁_no11
            have hk₃_no11 : ¬ (ne k₃ a₁ ∧ ne k₃ b₁) := fun ⟨ha, hb⟩ =>
              hno_sub5 k₃ {k₁, k₂, a₁, b₁, d} ⟨k₁, hne_symm hnk13⟩ (by
                have hk₂C' : k₂ ∈ ({c₁, c₂, c₃} : Finset U) := hCeq ▸ by simp
                have hdisj_C : ∀ p ∈ ({c₁, c₂, c₃} : Finset U), ∀ q ∈ ({a₁, b₁, d} : Finset U), p ≠ q := by
                  intro p hp q hq; simp at hp hq
                  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
                    first | exact hc1a1 | exact hc1b1 | exact hdc1.symm
                          | exact hc2a1 | exact hc2b1 | exact hdc2.symm
                          | exact hc3a1 | exact hc3b1 | exact hdc3.symm
                rw [Finset.card_insert_of_notMem (by simp [hk12, hdisj_C k₁ hk₁C' a₁ (by simp), hdisj_C k₁ hk₁C' b₁ (by simp), hdisj_C k₁ hk₁C' d (by simp)]),
                    Finset.card_insert_of_notMem (by simp [hdisj_C k₂ hk₂C' a₁ (by simp), hdisj_C k₂ hk₂C' b₁ (by simp), hdisj_C k₂ hk₂C' d (by simp)]),
                    Finset.card_insert_of_notMem (by simp [ha1b1.1, hda1.symm]), Finset.card_pair hdb1.symm])
                (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl | rfl | rfl <;>
                  first | exact hne_symm hnk13 | exact hne_symm hnk23 | exact ha | exact hb | exact hk₃d')
            have hd_no_a1 : ¬ ne a₁ d := fun ha1d =>
              hno_sub5 d {a₂, b₂, k₁, k₃, a₁} ⟨a₂, hne_symm ha2b2d.1⟩ (by
                have hk1a2 : k₁ ≠ a₂ := by simp at hk₁C'; rcases hk₁C' with rfl | rfl | rfl <;> assumption
                have hk1b2 : k₁ ≠ b₂ := by simp at hk₁C'; rcases hk₁C' with rfl | rfl | rfl <;> assumption
                have hk1a1 : k₁ ≠ a₁ := by simp at hk₁C'; rcases hk₁C' with rfl | rfl | rfl <;> assumption
                have hk3a2 : k₃ ≠ a₂ := by simp at hk₃C'; rcases hk₃C' with rfl | rfl | rfl <;> assumption
                have hk3b2 : k₃ ≠ b₂ := by simp at hk₃C'; rcases hk₃C' with rfl | rfl | rfl <;> assumption
                have hk3a1 : k₃ ≠ a₁ := by simp at hk₃C'; rcases hk₃C' with rfl | rfl | rfl <;> assumption
                rw [Finset.card_insert_of_notMem (by simp [ha2b2.1, hk1a2.symm, hk3a2.symm, ha1a2.symm]),
                    Finset.card_insert_of_notMem (by simp [hk1b2.symm, hk3b2.symm, ha1b2.symm]),
                    Finset.card_insert_of_notMem (by simp [hk13, hk1a1]), Finset.card_pair hk3a1])
                (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl | rfl | rfl <;>
                  first | exact hne_symm ha2b2d.1 | exact hne_symm ha2b2d.2 | exact hne_symm hk₁d | exact hne_symm hk₃d' | exact hne_symm ha1d)
            have hd_no_b1 : ¬ ne b₁ d := fun hb1d =>
              hno_sub5 d {a₂, b₂, k₁, k₃, b₁} ⟨a₂, hne_symm ha2b2d.1⟩ (by
                have hk1a2 : k₁ ≠ a₂ := by simp at hk₁C'; rcases hk₁C' with rfl | rfl | rfl <;> assumption
                have hk1b2 : k₁ ≠ b₂ := by simp at hk₁C'; rcases hk₁C' with rfl | rfl | rfl <;> assumption
                have hk1b1 : k₁ ≠ b₁ := by simp at hk₁C'; rcases hk₁C' with rfl | rfl | rfl <;> assumption
                have hk3a2 : k₃ ≠ a₂ := by simp at hk₃C'; rcases hk₃C' with rfl | rfl | rfl <;> assumption
                have hk3b2 : k₃ ≠ b₂ := by simp at hk₃C'; rcases hk₃C' with rfl | rfl | rfl <;> assumption
                have hk3b1 : k₃ ≠ b₁ := by simp at hk₃C'; rcases hk₃C' with rfl | rfl | rfl <;> assumption
                rw [Finset.card_insert_of_notMem (by simp [ha2b2.1, hk1a2.symm, hk3a2.symm, hb1a2.symm]),
                    Finset.card_insert_of_notMem (by simp [hk1b2.symm, hk3b2.symm, hb1b2.symm]),
                    Finset.card_insert_of_notMem (by simp [hk13, hk1b1]), Finset.card_pair hk3b1])
                (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl | rfl | rfl <;>
                  first | exact hne_symm ha2b2d.1 | exact hne_symm ha2b2d.2 | exact hne_symm hk₁d | exact hne_symm hk₃d' | exact hne_symm hb1d)
            have hk₂C' : k₂ ∈ ({c₁, c₂, c₃} : Finset U) := hCeq ▸ by simp
            have hk1a2 : k₁ ≠ a₂ := by simp at hk₁C'; rcases hk₁C' with rfl | rfl | rfl <;> assumption
            have hk1b2 : k₁ ≠ b₂ := by simp at hk₁C'; rcases hk₁C' with rfl | rfl | rfl <;> assumption
            have hk2a2 : k₂ ≠ a₂ := by simp at hk₂C'; rcases hk₂C' with rfl | rfl | rfl <;> assumption
            have hk2b2 : k₂ ≠ b₂ := by simp at hk₂C'; rcases hk₂C' with rfl | rfl | rfl <;> assumption
            have htri := h4_tri k₁ k₂ a₂ b₂ a₁ b₁ k₃ d hnk12 ha2b2 hk1a2 hk1b2 hk2a2 hk2b2
              (hcov_a2b2 k₁ k₂ k₃ hCeq)
            rcases htri with ⟨_, h1, h2⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩
            · exact False.elim (hk₃_no11 ⟨hne_symm h1, hne_symm h2⟩)
            · exact False.elim (hd_no_a1 h1)
            · exact False.elim (hd_no_a1 h1)
            · exact False.elim (hd_no_b1 h1)
          -- Now `¬ ne k₂ d` and `¬ ne k₃ d`, so `k₂` and `k₃` both hit `a₁, b₁`!
          have hk₂C' : k₂ ∈ ({c₁, c₂, c₃} : Finset U) := hCeq ▸ by simp
          have hk₃C' : k₃ ∈ ({c₁, c₂, c₃} : Finset U) := hCeq ▸ by simp
          have hk2_11 : ne k₂ a₁ ∧ ne k₂ b₁ := by
            rcases hc_2_in_1d k₂ hk₂C' with h | ⟨_, h⟩ | ⟨_, h⟩
            · exact h
            · exact absurd h hk₂d
            · exact absurd h hk₂d
          have hk3_11 : ne k₃ a₁ ∧ ne k₃ b₁ := by
            rcases hc_2_in_1d k₃ hk₃C' with h | ⟨_, h⟩ | ⟨_, h⟩
            · exact h
            · exact absurd h hk₃d
            · exact absurd h hk₃d
          have hk2a2 : k₂ ≠ a₂ := by simp at hk₂C'; rcases hk₂C' with rfl | rfl | rfl <;> assumption
          have hk2b2 : k₂ ≠ b₂ := by simp at hk₂C'; rcases hk₂C' with rfl | rfl | rfl <;> assumption
          have hk3a2 : k₃ ≠ a₂ := by simp at hk₃C'; rcases hk₃C' with rfl | rfl | rfl <;> assumption
          have hk3b2 : k₃ ≠ b₂ := by simp at hk₃C'; rcases hk₃C' with rfl | rfl | rfl <;> assumption
          have htri := h4_tri k₂ k₃ a₂ b₂ a₁ b₁ k₁ d hnk23 ha2b2 hk2a2 hk2b2 hk3a2 hk3b2
            (hcov_a2b2 k₂ k₃ k₁ (hCeq ▸ finset3_perm231 k₁ k₂ k₃))
          have hk₁C' : k₁ ∈ ({c₁, c₂, c₃} : Finset U) := hCeq ▸ by simp
          have hdisj_C : ∀ p ∈ ({c₁, c₂, c₃} : Finset U), ∀ q ∈ ({a₁, b₁, d} : Finset U), p ≠ q := by
            intro p hp q hq; simp at hp hq
            rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
              first | exact hc1a1 | exact hc1b1 | exact hdc1.symm
                    | exact hc2a1 | exact hc2b1 | exact hdc2.symm
                    | exact hc3a1 | exact hc3b1 | exact hdc3.symm
          rcases htri with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
          · exact False.elim (hk₁_no11 ⟨hne_symm h1, hne_symm h2⟩)
          · exact absurd ⟨h1, h2⟩ ha1b1d
          · exact False.elim (hno_sub5 a₁ {b₁, k₁, k₂, k₃, d} ⟨b₁, ha1b1⟩ (by
              rw [Finset.card_insert_of_notMem (by simp [(hdisj_C k₁ hk₁C' b₁ (by simp)).symm, (hdisj_C k₂ hk₂C' b₁ (by simp)).symm, (hdisj_C k₃ hk₃C' b₁ (by simp)).symm, hdb1.symm]),
                  Finset.card_insert_of_notMem (by simp [hk12, hk13, hdisj_C k₁ hk₁C' d (by simp)]),
                  Finset.card_insert_of_notMem (by simp [hk23, hdisj_C k₂ hk₂C' d (by simp)]),
                  Finset.card_pair (hdisj_C k₃ hk₃C' d (by simp))])
              (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl | rfl | rfl <;>
                first | exact ha1b1 | exact h1 | exact hne_symm hk2_11.1 | exact hne_symm hk3_11.1 | exact h2))
          · exact False.elim (hno_sub5 b₁ {a₁, k₁, k₂, k₃, d} ⟨a₁, hne_symm ha1b1⟩ (by
              rw [Finset.card_insert_of_notMem (by simp [(hdisj_C k₁ hk₁C' a₁ (by simp)).symm, (hdisj_C k₂ hk₂C' a₁ (by simp)).symm, (hdisj_C k₃ hk₃C' a₁ (by simp)).symm, hda1.symm]),
                  Finset.card_insert_of_notMem (by simp [hk12, hk13, hdisj_C k₁ hk₁C' d (by simp)]),
                  Finset.card_insert_of_notMem (by simp [hk23, hdisj_C k₂ hk₂C' d (by simp)]),
                  Finset.card_pair (hdisj_C k₃ hk₃C' d (by simp))])
              (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl | rfl | rfl <;>
                first | exact hne_symm ha1b1 | exact h1 | exact hne_symm hk2_11.2 | exact hne_symm hk3_11.2 | exact h2))
  · -- `¬ (ne a₂ d ∧ ne b₂ d)`: EXACT symmetric argument to `¬ (ne a₁ d ∧ ne b₁ d)`!
    have hc_2_in_2d : ∀ k ∈ ({c₁, c₂, c₃} : Finset U),
        (ne k a₂ ∧ ne k b₂) ∨ (ne k a₂ ∧ ne k d) ∨ (ne k b₂ ∧ ne k d) := by
      intro k hk
      have htri : (ne a₂ b₂ ∧ ne a₂ k ∧ ne b₂ k) ∨ (ne a₂ b₂ ∧ ne a₂ d ∧ ne b₂ d) ∨
          (ne a₂ k ∧ ne a₂ d ∧ ne k d) ∨ (ne b₂ k ∧ ne b₂ d ∧ ne k d) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with hkc | hkc | hkc
        · rw [hkc]; exact h4_tri c₂ c₃ a₁ b₁ a₂ b₂ c₁ d hnc23 ha1b1 hc2a1 hc2b1 hc3a1 hc3b1
            (hcov_a1b1 c₂ c₃ c₁ (finset3_perm231 c₁ c₂ c₃))
        · rw [hkc]; exact h4_tri c₁ c₃ a₁ b₁ a₂ b₂ c₂ d hnc13 ha1b1 hc1a1 hc1b1 hc3a1 hc3b1
            (hcov_a1b1 c₁ c₃ c₂ (finset3_perm132 c₁ c₂ c₃))
        · rw [hkc]; exact h4_tri c₁ c₂ a₁ b₁ a₂ b₂ c₃ d hnc12 ha1b1 hc1a1 hc1b1 hc2a1 hc2b1
            (hcov_a1b1 c₁ c₂ c₃ rfl)
      rcases htri with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨h1, _, h2⟩ | ⟨h1, _, h2⟩
      · exact Or.inl ⟨hne_symm h1, hne_symm h2⟩
      · exact absurd ⟨h1, h2⟩ ha2b2d
      · exact Or.inr (Or.inl ⟨hne_symm h1, h2⟩)
      · exact Or.inr (Or.inr ⟨hne_symm h1, h2⟩)
    have hc_no_a1b1 : ∀ k ∈ ({c₁, c₂, c₃} : Finset U), ¬ ne k a₁ ∧ ¬ ne k b₁ := fun k hk => by
      have hc_other : ∃ x y : U, x ∈ ({c₁, c₂, c₃} : Finset U) ∧ y ∈ ({c₁, c₂, c₃} : Finset U) ∧
          x ≠ y ∧ x ≠ k ∧ y ≠ k ∧ ne k x ∧ ne k y := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with hkc | hkc | hkc
        · rw [hkc]; exact ⟨c₂, c₃, by simp, by simp, hc23, hc12.symm, hc13.symm, hnc12, hnc13⟩
        · rw [hkc]; exact ⟨c₁, c₃, by simp, by simp, hc13, hc12, hc23.symm, hne_symm hnc12, hnc23⟩
        · rw [hkc]; exact ⟨c₁, c₂, by simp, by simp, hc12, hc13, hc23, hne_symm hnc13, hne_symm hnc23⟩
      obtain ⟨x, y, hxC, hyC, hxy, hxk, hyk, hkx, hky⟩ := hc_other
      have hdisj_C : ∀ p ∈ ({c₁, c₂, c₃} : Finset U), ∀ q ∈ ({a₁, b₁, a₂, b₂, d} : Finset U), p ≠ q := by
        intro p hp q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
        rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl | rfl <;>
          first | exact hc1a1 | exact hc1b1 | exact hc1a2 | exact hc1b2 | exact hdc1.symm
                | exact hc2a1 | exact hc2b1 | exact hc2a2 | exact hc2b2 | exact hdc2.symm
                | exact hc3a1 | exact hc3b1 | exact hc3a2 | exact hc3b2 | exact hdc3.symm
      constructor
      · intro hka1
        rcases hc_2_in_2d k hk with ⟨hka2, hkb2⟩ | ⟨hka2, hkd⟩ | ⟨hkb2, hkd⟩
        · exact hno_sub5 k {x, y, a₁, a₂, b₂} ⟨x, hkx⟩ (by
            rw [Finset.card_insert_of_notMem (by simp [hxy, hdisj_C x hxC a₁ (by simp), hdisj_C x hxC a₂ (by simp), hdisj_C x hxC b₂ (by simp)]),
                Finset.card_insert_of_notMem (by simp [hdisj_C y hyC a₁ (by simp), hdisj_C y hyC a₂ (by simp), hdisj_C y hyC b₂ (by simp)]),
                Finset.card_insert_of_notMem (by simp [ha1a2, ha1b2]), Finset.card_pair ha2b2.1])
            (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl | rfl | rfl <;> assumption)
        · exact hno_sub5 k {x, y, a₁, a₂, d} ⟨x, hkx⟩ (by
            rw [Finset.card_insert_of_notMem (by simp [hxy, hdisj_C x hxC a₁ (by simp), hdisj_C x hxC a₂ (by simp), hdisj_C x hxC d (by simp)]),
                Finset.card_insert_of_notMem (by simp [hdisj_C y hyC a₁ (by simp), hdisj_C y hyC a₂ (by simp), hdisj_C y hyC d (by simp)]),
                Finset.card_insert_of_notMem (by simp [ha1a2, hda1.symm]), Finset.card_pair hda2.symm])
            (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl | rfl | rfl <;> assumption)
        · exact hno_sub5 k {x, y, a₁, b₂, d} ⟨x, hkx⟩ (by
            rw [Finset.card_insert_of_notMem (by simp [hxy, hdisj_C x hxC a₁ (by simp), hdisj_C x hxC b₂ (by simp), hdisj_C x hxC d (by simp)]),
                Finset.card_insert_of_notMem (by simp [hdisj_C y hyC a₁ (by simp), hdisj_C y hyC b₂ (by simp), hdisj_C y hyC d (by simp)]),
                Finset.card_insert_of_notMem (by simp [ha1b2, hda1.symm]), Finset.card_pair hdb2.symm])
            (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl | rfl | rfl <;> assumption)
      · intro hkb1
        rcases hc_2_in_2d k hk with ⟨hka2, hkb2⟩ | ⟨hka2, hkd⟩ | ⟨hkb2, hkd⟩
        · exact hno_sub5 k {x, y, b₁, a₂, b₂} ⟨x, hkx⟩ (by
            rw [Finset.card_insert_of_notMem (by simp [hxy, hdisj_C x hxC b₁ (by simp), hdisj_C x hxC a₂ (by simp), hdisj_C x hxC b₂ (by simp)]),
                Finset.card_insert_of_notMem (by simp [hdisj_C y hyC b₁ (by simp), hdisj_C y hyC a₂ (by simp), hdisj_C y hyC b₂ (by simp)]),
                Finset.card_insert_of_notMem (by simp [hb1a2, hb1b2]), Finset.card_pair ha2b2.1])
            (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl | rfl | rfl <;> assumption)
        · exact hno_sub5 k {x, y, b₁, a₂, d} ⟨x, hkx⟩ (by
            rw [Finset.card_insert_of_notMem (by simp [hxy, hdisj_C x hxC b₁ (by simp), hdisj_C x hxC a₂ (by simp), hdisj_C x hxC d (by simp)]),
                Finset.card_insert_of_notMem (by simp [hdisj_C y hyC b₁ (by simp), hdisj_C y hyC a₂ (by simp), hdisj_C y hyC d (by simp)]),
                Finset.card_insert_of_notMem (by simp [hb1a2, hdb1.symm]), Finset.card_pair hda2.symm])
            (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl | rfl | rfl <;> assumption)
        · exact hno_sub5 k {x, y, b₁, b₂, d} ⟨x, hkx⟩ (by
            rw [Finset.card_insert_of_notMem (by simp [hxy, hdisj_C x hxC b₁ (by simp), hdisj_C x hxC b₂ (by simp), hdisj_C x hxC d (by simp)]),
                Finset.card_insert_of_notMem (by simp [hdisj_C y hyC b₁ (by simp), hdisj_C y hyC b₂ (by simp), hdisj_C y hyC d (by simp)]),
                Finset.card_insert_of_notMem (by simp [hb1b2, hdb1.symm]), Finset.card_pair hdb2.symm])
            (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl | rfl | rfl <;> assumption)
    have ha1b1d : ne a₁ d ∧ ne b₁ d := by
      have htri := h4_tri c₁ c₂ a₂ b₂ a₁ b₁ c₃ d hnc12 ha2b2 hc1a2 hc1b2 hc2a2 hc2b2
        (hcov_a2b2 c₁ c₂ c₃ rfl)
      rcases htri with ⟨_, h1, _⟩ | ⟨_, h1, h2⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
      · exact absurd (hne_symm h1) (hc_no_a1b1 c₃ (by simp)).1
      · exact ⟨h1, h2⟩
      · exact absurd (hne_symm h1) (hc_no_a1b1 c₃ (by simp)).1
      · exact absurd (hne_symm h1) (hc_no_a1b1 c₃ (by simp)).2
    by_cases hdm0 : ¬ ne c₁ d ∧ ¬ ne c₂ d ∧ ¬ ne c₃ d
    · have h22 : ∀ k ∈ ({c₁, c₂, c₃} : Finset U), ne k a₂ ∧ ne k b₂ := fun k hk => by
        rcases hc_2_in_2d k hk with h | ⟨_, h⟩ | ⟨_, h⟩
        · exact h
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl | rfl
          · exact absurd h hdm0.1
          · exact absurd h hdm0.2.1
          · exact absurd h hdm0.2.2
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl | rfl
          · exact absurd h hdm0.1
          · exact absurd h hdm0.2.1
          · exact absurd h hdm0.2.2
      refine hK35_of_K5 {a₂, b₂, c₁, c₂, c₃} (by
        rw [Finset.card_insert_of_notMem (by simp [ha2b2.1, hc1a2.symm, hc2a2.symm, hc3a2.symm]),
            Finset.card_insert_of_notMem (by simp [hc1b2.symm, hc2b2.symm, hc3b2.symm]),
            Finset.card_insert_of_notMem (by simp [hc12, hc13]), Finset.card_pair hc23]) ?_
      intro x hx y hy hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with hx1 | hx1 | hx1 | hx1 | hx1 <;> rcases hy with hy1 | hy1 | hy1 | hy1 | hy1 <;>
        (rw [hx1, hy1] at hxy ⊢; first
          | exact absurd rfl hxy | exact ha2b2 | exact hne_symm ha2b2
          | exact (h22 c₁ (by simp)).1 | exact hne_symm (h22 c₁ (by simp)).1
          | exact (h22 c₁ (by simp)).2 | exact hne_symm (h22 c₁ (by simp)).2
          | exact (h22 c₂ (by simp)).1 | exact hne_symm (h22 c₂ (by simp)).1
          | exact (h22 c₂ (by simp)).2 | exact hne_symm (h22 c₂ (by simp)).2
          | exact (h22 c₃ (by simp)).1 | exact hne_symm (h22 c₃ (by simp)).1
          | exact (h22 c₃ (by simp)).2 | exact hne_symm (h22 c₃ (by simp)).2
          | exact hnc12 | exact hne_symm hnc12
          | exact hnc13 | exact hne_symm hnc13
          | exact hnc23 | exact hne_symm hnc23)
    · have hkd_ex : ∃ k ∈ ({c₁, c₂, c₃} : Finset U), ne k d := by
        push Not at hdm0
        by_cases h1 : ne c₁ d
        · exact ⟨c₁, by simp, h1⟩
        · by_cases h2 : ne c₂ d
          · exact ⟨c₂, by simp, h2⟩
          · exact ⟨c₃, by simp, hdm0 h1 h2⟩
      obtain ⟨k₁, hk₁C, hk₁d⟩ := hkd_ex
      have hk_other : ∃ k₂ k₃ : U, ({k₁, k₂, k₃} : Finset U) = {c₁, c₂, c₃} ∧
          k₁ ≠ k₂ ∧ k₁ ≠ k₃ ∧ k₂ ≠ k₃ ∧ ne k₁ k₂ ∧ ne k₁ k₃ ∧ ne k₂ k₃ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk₁C
        rcases hk₁C with hkc | hkc | hkc
        · rw [hkc]; exact ⟨c₂, c₃, rfl, hc12, hc13, hc23, hnc12, hnc13, hnc23⟩
        · rw [hkc]; exact ⟨c₁, c₃, finset3_perm213 c₁ c₂ c₃, hc12.symm, hc23, hc13, hne_symm hnc12, hnc23, hnc13⟩
        · rw [hkc]; exact ⟨c₁, c₂, finset3_perm312 c₁ c₂ c₃, hc13.symm, hc23.symm, hc12, hne_symm hnc13, hne_symm hnc23, hnc12⟩
      obtain ⟨k₂, k₃, hCeq, hk12, hk13, hk23, hnk12, hnk13, hnk23⟩ := hk_other
      have hk₁_no22 : ¬ (ne k₁ a₂ ∧ ne k₁ b₂) := fun ⟨ha, hb⟩ =>
        hno_sub5 k₁ {k₂, k₃, a₂, b₂, d} ⟨k₂, hnk12⟩ (by
          have hk₂C : k₂ ∈ ({c₁, c₂, c₃} : Finset U) := hCeq ▸ by simp
          have hk₃C : k₃ ∈ ({c₁, c₂, c₃} : Finset U) := hCeq ▸ by simp
          have hdisj_C : ∀ p ∈ ({c₁, c₂, c₃} : Finset U), ∀ q ∈ ({a₂, b₂, d} : Finset U), p ≠ q := by
            intro p hp q hq; simp at hp hq
            rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
              first | exact hc1a2 | exact hc1b2 | exact hdc1.symm
                    | exact hc2a2 | exact hc2b2 | exact hdc2.symm
                    | exact hc3a2 | exact hc3b2 | exact hdc3.symm
          rw [Finset.card_insert_of_notMem (by simp [hk23, hdisj_C k₂ hk₂C a₂ (by simp), hdisj_C k₂ hk₂C b₂ (by simp), hdisj_C k₂ hk₂C d (by simp)]),
              Finset.card_insert_of_notMem (by simp [hdisj_C k₃ hk₃C a₂ (by simp), hdisj_C k₃ hk₃C b₂ (by simp), hdisj_C k₃ hk₃C d (by simp)]),
              Finset.card_insert_of_notMem (by simp [ha2b2.1, hda2.symm]), Finset.card_pair hdb2.symm])
          (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl | rfl | rfl <;> assumption)
      by_cases hk₂d : ne k₂ d
      · have hk₂_no22 : ¬ (ne k₂ a₂ ∧ ne k₂ b₂) := fun ⟨ha, hb⟩ =>
          hno_sub5 k₂ {k₁, k₃, a₂, b₂, d} ⟨k₁, hne_symm hnk12⟩ (by
            have hk₁C : k₁ ∈ ({c₁, c₂, c₃} : Finset U) := hCeq ▸ by simp
            have hk₃C : k₃ ∈ ({c₁, c₂, c₃} : Finset U) := hCeq ▸ by simp
            have hdisj_C : ∀ p ∈ ({c₁, c₂, c₃} : Finset U), ∀ q ∈ ({a₂, b₂, d} : Finset U), p ≠ q := by
              intro p hp q hq; simp at hp hq
              rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
                first | exact hc1a2 | exact hc1b2 | exact hdc1.symm
                      | exact hc2a2 | exact hc2b2 | exact hdc2.symm
                      | exact hc3a2 | exact hc3b2 | exact hdc3.symm
            rw [Finset.card_insert_of_notMem (by simp [hk13, hdisj_C k₁ hk₁C a₂ (by simp), hdisj_C k₁ hk₁C b₂ (by simp), hdisj_C k₁ hk₁C d (by simp)]),
                Finset.card_insert_of_notMem (by simp [hdisj_C k₃ hk₃C a₂ (by simp), hdisj_C k₃ hk₃C b₂ (by simp), hdisj_C k₃ hk₃C d (by simp)]),
                Finset.card_insert_of_notMem (by simp [ha2b2.1, hda2.symm]), Finset.card_pair hdb2.symm])
            (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl | rfl | rfl <;>
              first | exact hne_symm hnk12 | exact hnk23 | exact ha | exact hb | exact hk₂d)
        have hd_no_a2 : ¬ ne a₂ d := fun ha2d =>
          hno_sub5 d {a₁, b₁, k₁, k₂, a₂} ⟨a₁, hne_symm ha1b1d.1⟩ (by
            have hk₁C : k₁ ∈ ({c₁, c₂, c₃} : Finset U) := hCeq ▸ by simp
            have hk₂C : k₂ ∈ ({c₁, c₂, c₃} : Finset U) := hCeq ▸ by simp
            have hk1a1 : k₁ ≠ a₁ := by simp at hk₁C; rcases hk₁C with rfl | rfl | rfl <;> assumption
            have hk1b1 : k₁ ≠ b₁ := by simp at hk₁C; rcases hk₁C with rfl | rfl | rfl <;> assumption
            have hk1a2 : k₁ ≠ a₂ := by simp at hk₁C; rcases hk₁C with rfl | rfl | rfl <;> assumption
            have hk2a1 : k₂ ≠ a₁ := by simp at hk₂C; rcases hk₂C with rfl | rfl | rfl <;> assumption
            have hk2b1 : k₂ ≠ b₁ := by simp at hk₂C; rcases hk₂C with rfl | rfl | rfl <;> assumption
            have hk2a2 : k₂ ≠ a₂ := by simp at hk₂C; rcases hk₂C with rfl | rfl | rfl <;> assumption
            rw [Finset.card_insert_of_notMem (by simp [ha1b1.1, hk1a1.symm, hk2a1.symm, ha1a2]),
                Finset.card_insert_of_notMem (by simp [hk1b1.symm, hk2b1.symm, hb1a2]),
                Finset.card_insert_of_notMem (by simp [hk12, hk1a2]), Finset.card_pair hk2a2])
            (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl | rfl | rfl <;>
              first | exact hne_symm ha1b1d.1 | exact hne_symm ha1b1d.2 | exact hne_symm hk₁d | exact hne_symm hk₂d | exact hne_symm ha2d)
        have hd_no_b2 : ¬ ne b₂ d := fun hb2d =>
          hno_sub5 d {a₁, b₁, k₁, k₂, b₂} ⟨a₁, hne_symm ha1b1d.1⟩ (by
            have hk₁C : k₁ ∈ ({c₁, c₂, c₃} : Finset U) := hCeq ▸ by simp
            have hk₂C : k₂ ∈ ({c₁, c₂, c₃} : Finset U) := hCeq ▸ by simp
            have hk1a1 : k₁ ≠ a₁ := by simp at hk₁C; rcases hk₁C with rfl | rfl | rfl <;> assumption
            have hk1b1 : k₁ ≠ b₁ := by simp at hk₁C; rcases hk₁C with rfl | rfl | rfl <;> assumption
            have hk1b2 : k₁ ≠ b₂ := by simp at hk₁C; rcases hk₁C with rfl | rfl | rfl <;> assumption
            have hk2a1 : k₂ ≠ a₁ := by simp at hk₂C; rcases hk₂C with rfl | rfl | rfl <;> assumption
            have hk2b1 : k₂ ≠ b₁ := by simp at hk₂C; rcases hk₂C with rfl | rfl | rfl <;> assumption
            have hk2b2 : k₂ ≠ b₂ := by simp at hk₂C; rcases hk₂C with rfl | rfl | rfl <;> assumption
            rw [Finset.card_insert_of_notMem (by simp [ha1b1.1, hk1a1.symm, hk2a1.symm, ha1b2]),
                Finset.card_insert_of_notMem (by simp [hk1b1.symm, hk2b1.symm, hb1b2]),
                Finset.card_insert_of_notMem (by simp [hk12, hk1b2]), Finset.card_pair hk2b2])
            (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl | rfl | rfl <;>
              first | exact hne_symm ha1b1d.1 | exact hne_symm ha1b1d.2 | exact hne_symm hk₁d | exact hne_symm hk₂d | exact hne_symm hb2d)
        have hk₁C' : k₁ ∈ ({c₁, c₂, c₃} : Finset U) := hCeq ▸ by simp
        have hk₃C' : k₃ ∈ ({c₁, c₂, c₃} : Finset U) := hCeq ▸ by simp
        have hk1a1 : k₁ ≠ a₁ := by simp at hk₁C'; rcases hk₁C' with rfl | rfl | rfl <;> assumption
        have hk1b1 : k₁ ≠ b₁ := by simp at hk₁C'; rcases hk₁C' with rfl | rfl | rfl <;> assumption
        have hk3a1 : k₃ ≠ a₁ := by simp at hk₃C'; rcases hk₃C' with rfl | rfl | rfl <;> assumption
        have hk3b1 : k₃ ≠ b₁ := by simp at hk₃C'; rcases hk₃C' with rfl | rfl | rfl <;> assumption
        have htri := h4_tri k₁ k₃ a₁ b₁ a₂ b₂ k₂ d hnk13 ha1b1 hk1a1 hk1b1 hk3a1 hk3b1
          (hcov_a1b1 k₁ k₃ k₂ (hCeq ▸ finset3_perm132 k₁ k₂ k₃))
        rcases htri with ⟨_, h1, h2⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩
        · exact False.elim (hk₂_no22 ⟨hne_symm h1, hne_symm h2⟩)
        · exact False.elim (hd_no_a2 h1)
        · exact False.elim (hd_no_a2 h1)
        · exact False.elim (hd_no_b2 h1)
      · have hk₃d : ¬ ne k₃ d := fun hk₃d' => by
          have hk₁C' : k₁ ∈ ({c₁, c₂, c₃} : Finset U) := hCeq ▸ by simp
          have hk₃C' : k₃ ∈ ({c₁, c₂, c₃} : Finset U) := hCeq ▸ by simp
          have hk₃_no22 : ¬ (ne k₃ a₂ ∧ ne k₃ b₂) := fun ⟨ha, hb⟩ =>
            hno_sub5 k₃ {k₁, k₂, a₂, b₂, d} ⟨k₁, hne_symm hnk13⟩ (by
              have hk₂C' : k₂ ∈ ({c₁, c₂, c₃} : Finset U) := hCeq ▸ by simp
              have hdisj_C : ∀ p ∈ ({c₁, c₂, c₃} : Finset U), ∀ q ∈ ({a₂, b₂, d} : Finset U), p ≠ q := by
                intro p hp q hq; simp at hp hq
                rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
                  first | exact hc1a2 | exact hc1b2 | exact hdc1.symm
                        | exact hc2a2 | exact hc2b2 | exact hdc2.symm
                        | exact hc3a2 | exact hc3b2 | exact hdc3.symm
              rw [Finset.card_insert_of_notMem (by simp [hk12, hdisj_C k₁ hk₁C' a₂ (by simp), hdisj_C k₁ hk₁C' b₂ (by simp), hdisj_C k₁ hk₁C' d (by simp)]),
                  Finset.card_insert_of_notMem (by simp [hdisj_C k₂ hk₂C' a₂ (by simp), hdisj_C k₂ hk₂C' b₂ (by simp), hdisj_C k₂ hk₂C' d (by simp)]),
                  Finset.card_insert_of_notMem (by simp [ha2b2.1, hda2.symm]), Finset.card_pair hdb2.symm])
              (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl | rfl | rfl <;>
                first | exact hne_symm hnk13 | exact hne_symm hnk23 | exact ha | exact hb | exact hk₃d')
          have hd_no_a2 : ¬ ne a₂ d := fun ha2d =>
            hno_sub5 d {a₁, b₁, k₁, k₃, a₂} ⟨a₁, hne_symm ha1b1d.1⟩ (by
              have hk1a1 : k₁ ≠ a₁ := by simp at hk₁C'; rcases hk₁C' with rfl | rfl | rfl <;> assumption
              have hk1b1 : k₁ ≠ b₁ := by simp at hk₁C'; rcases hk₁C' with rfl | rfl | rfl <;> assumption
              have hk1a2 : k₁ ≠ a₂ := by simp at hk₁C'; rcases hk₁C' with rfl | rfl | rfl <;> assumption
              have hk3a1 : k₃ ≠ a₁ := by simp at hk₃C'; rcases hk₃C' with rfl | rfl | rfl <;> assumption
              have hk3b1 : k₃ ≠ b₁ := by simp at hk₃C'; rcases hk₃C' with rfl | rfl | rfl <;> assumption
              have hk3a2 : k₃ ≠ a₂ := by simp at hk₃C'; rcases hk₃C' with rfl | rfl | rfl <;> assumption
              rw [Finset.card_insert_of_notMem (by simp [ha1b1.1, hk1a1.symm, hk3a1.symm, ha1a2]),
                  Finset.card_insert_of_notMem (by simp [hk1b1.symm, hk3b1.symm, hb1a2]),
                  Finset.card_insert_of_notMem (by simp [hk13, hk1a2]), Finset.card_pair hk3a2])
              (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl | rfl | rfl <;>
                first | exact hne_symm ha1b1d.1 | exact hne_symm ha1b1d.2 | exact hne_symm hk₁d | exact hne_symm hk₃d' | exact hne_symm ha2d)
          have hd_no_b2 : ¬ ne b₂ d := fun hb2d =>
            hno_sub5 d {a₁, b₁, k₁, k₃, b₂} ⟨a₁, hne_symm ha1b1d.1⟩ (by
              have hk1a1 : k₁ ≠ a₁ := by simp at hk₁C'; rcases hk₁C' with rfl | rfl | rfl <;> assumption
              have hk1b1 : k₁ ≠ b₁ := by simp at hk₁C'; rcases hk₁C' with rfl | rfl | rfl <;> assumption
              have hk1b2 : k₁ ≠ b₂ := by simp at hk₁C'; rcases hk₁C' with rfl | rfl | rfl <;> assumption
              have hk3a1 : k₃ ≠ a₁ := by simp at hk₃C'; rcases hk₃C' with rfl | rfl | rfl <;> assumption
              have hk3b1 : k₃ ≠ b₁ := by simp at hk₃C'; rcases hk₃C' with rfl | rfl | rfl <;> assumption
              have hk3b2 : k₃ ≠ b₂ := by simp at hk₃C'; rcases hk₃C' with rfl | rfl | rfl <;> assumption
              rw [Finset.card_insert_of_notMem (by simp [ha1b1.1, hk1a1.symm, hk3a1.symm, ha1b2]),
                  Finset.card_insert_of_notMem (by simp [hk1b1.symm, hk3b1.symm, hb1b2]),
                  Finset.card_insert_of_notMem (by simp [hk13, hk1b2]), Finset.card_pair hk3b2])
              (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl | rfl | rfl <;>
                first | exact hne_symm ha1b1d.1 | exact hne_symm ha1b1d.2 | exact hne_symm hk₁d | exact hne_symm hk₃d' | exact hne_symm hb2d)
          have hk₂C' : k₂ ∈ ({c₁, c₂, c₃} : Finset U) := hCeq ▸ by simp
          have hk1a1 : k₁ ≠ a₁ := by simp at hk₁C'; rcases hk₁C' with rfl | rfl | rfl <;> assumption
          have hk1b1 : k₁ ≠ b₁ := by simp at hk₁C'; rcases hk₁C' with rfl | rfl | rfl <;> assumption
          have hk2a1 : k₂ ≠ a₁ := by simp at hk₂C'; rcases hk₂C' with rfl | rfl | rfl <;> assumption
          have hk2b1 : k₂ ≠ b₁ := by simp at hk₂C'; rcases hk₂C' with rfl | rfl | rfl <;> assumption
          have htri := h4_tri k₁ k₂ a₁ b₁ a₂ b₂ k₃ d hnk12 ha1b1 hk1a1 hk1b1 hk2a1 hk2b1
            (hcov_a1b1 k₁ k₂ k₃ hCeq)
          rcases htri with ⟨_, h1, h2⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩
          · exact False.elim (hk₃_no22 ⟨hne_symm h1, hne_symm h2⟩)
          · exact False.elim (hd_no_a2 h1)
          · exact False.elim (hd_no_a2 h1)
          · exact False.elim (hd_no_b2 h1)
        have hk₂C' : k₂ ∈ ({c₁, c₂, c₃} : Finset U) := hCeq ▸ by simp
        have hk₃C' : k₃ ∈ ({c₁, c₂, c₃} : Finset U) := hCeq ▸ by simp
        have hk2_22 : ne k₂ a₂ ∧ ne k₂ b₂ := by
          rcases hc_2_in_2d k₂ hk₂C' with h | ⟨_, h⟩ | ⟨_, h⟩
          · exact h
          · exact absurd h hk₂d
          · exact absurd h hk₂d
        have hk3_22 : ne k₃ a₂ ∧ ne k₃ b₂ := by
          rcases hc_2_in_2d k₃ hk₃C' with h | ⟨_, h⟩ | ⟨_, h⟩
          · exact h
          · exact absurd h hk₃d
          · exact absurd h hk₃d
        have hk2a1 : k₂ ≠ a₁ := by simp at hk₂C'; rcases hk₂C' with rfl | rfl | rfl <;> assumption
        have hk2b1 : k₂ ≠ b₁ := by simp at hk₂C'; rcases hk₂C' with rfl | rfl | rfl <;> assumption
        have hk3a1 : k₃ ≠ a₁ := by simp at hk₃C'; rcases hk₃C' with rfl | rfl | rfl <;> assumption
        have hk3b1 : k₃ ≠ b₁ := by simp at hk₃C'; rcases hk₃C' with rfl | rfl | rfl <;> assumption
        have htri := h4_tri k₂ k₃ a₁ b₁ a₂ b₂ k₁ d hnk23 ha1b1 hk2a1 hk2b1 hk3a1 hk3b1
          (hcov_a1b1 k₂ k₃ k₁ (hCeq ▸ finset3_perm231 k₁ k₂ k₃))
        have hk₁C' : k₁ ∈ ({c₁, c₂, c₃} : Finset U) := hCeq ▸ by simp
        have hdisj_C : ∀ p ∈ ({c₁, c₂, c₃} : Finset U), ∀ q ∈ ({a₂, b₂, d} : Finset U), p ≠ q := by
          intro p hp q hq; simp at hp hq
          rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
            first | exact hc1a2 | exact hc1b2 | exact hdc1.symm
                  | exact hc2a2 | exact hc2b2 | exact hdc2.symm
                  | exact hc3a2 | exact hc3b2 | exact hdc3.symm
        rcases htri with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
        · exact False.elim (hk₁_no22 ⟨hne_symm h1, hne_symm h2⟩)
        · exact absurd ⟨h1, h2⟩ ha2b2d
        · exact False.elim (hno_sub5 a₂ {b₂, k₁, k₂, k₃, d} ⟨b₂, ha2b2⟩ (by
            rw [Finset.card_insert_of_notMem (by simp [(hdisj_C k₁ hk₁C' b₂ (by simp)).symm, (hdisj_C k₂ hk₂C' b₂ (by simp)).symm, (hdisj_C k₃ hk₃C' b₂ (by simp)).symm, hdb2.symm]),
                Finset.card_insert_of_notMem (by simp [hk12, hk13, hdisj_C k₁ hk₁C' d (by simp)]),
                Finset.card_insert_of_notMem (by simp [hk23, hdisj_C k₂ hk₂C' d (by simp)]),
                Finset.card_pair (hdisj_C k₃ hk₃C' d (by simp))])
            (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl | rfl | rfl <;>
              first | exact ha2b2 | exact h1 | exact hne_symm hk2_22.1 | exact hne_symm hk3_22.1 | exact h2))
        · exact False.elim (hno_sub5 b₂ {a₂, k₁, k₂, k₃, d} ⟨a₂, hne_symm ha2b2⟩ (by
            rw [Finset.card_insert_of_notMem (by simp [(hdisj_C k₁ hk₁C' a₂ (by simp)).symm, (hdisj_C k₂ hk₂C' a₂ (by simp)).symm, (hdisj_C k₃ hk₃C' a₂ (by simp)).symm, hda2.symm]),
                Finset.card_insert_of_notMem (by simp [hk12, hk13, hdisj_C k₁ hk₁C' d (by simp)]),
                Finset.card_insert_of_notMem (by simp [hk23, hdisj_C k₂ hk₂C' d (by simp)]),
                Finset.card_pair (hdisj_C k₃ hk₃C' d (by simp))])
            (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl | rfl | rfl <;>
              first | exact hne_symm ha2b2 | exact h1 | exact hne_symm hk2_22.2 | exact hne_symm hk3_22.2 | exact h2))

/-! ### Section 2: `JoinK1 G` Window Absorber & `K_{3,5}` Closure at `s = 10, n = 29, d_z = 8` -/

/-- Shared `JoinK1 G` window absorber for `s = 10, n = 29, 8 ≤ G.degree z`. -/
private lemma delZ_s10_joinK1_absurd_of_hoa_I [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V)
    (hrest : ∀ v : V, v ≠ z → 10 ≤ G.degree v)
    (hdz : 8 ≤ G.degree z)
    (hn : Fintype.card V = 29)
    (hLs : Ls G < 2 * (10 : ℝ))
    (I : Finset (Option V))
    (hI_indep : ∀ x ∈ I, ∀ y ∈ I, ¬ (JoinK1 G).Adj x y)
    (hI5 : 5 ≤ I.card)
    (hNI_ub : 2 * (Finset.univ.filter (fun w : Option V => ∃ x ∈ I, (JoinK1 G).Adj x w)).card ≤ 27) :
    False := by
  classical
  let H := JoinK1 G
  let N_I : Finset (Option V) := Finset.univ.filter (fun w : Option V => ∃ x ∈ I, H.Adj x w)
  change 2 * N_I.card ≤ 27 at hNI_ub
  have hnone_not_I : (none : Option V) ∉ I := fun hnone => by
    obtain ⟨x, hxI, hx_ne⟩ := Finset.exists_mem_ne (by omega : 1 < I.card) (none : Option V)
    exact hI_indep none hnone x hxI (by cases x with | none => exact absurd rfl hx_ne | some v => simp [H, JoinK1])
  have hnone_in_NI : (none : Option V) ∈ N_I := by
    obtain ⟨x, hxI⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hxI, ?_⟩
    cases hx : x with
    | none => exact absurd (hx ▸ hxI) hnone_not_I
    | some v => simp [H, JoinK1]
  let W : Finset V := I.filterMap id (fun a b h => by cases a <;> cases b <;> simp_all)
  let S_W : Finset V := N_I.filterMap id (fun a b h => by cases a <;> cases b <;> simp_all)
  have hW_iff : ∀ v : V, v ∈ W ↔ (some v : Option V) ∈ I := fun v => by simp [W]
  have hSW_iff : ∀ v : V, v ∈ S_W ↔ (some v : Option V) ∈ N_I := fun v => by simp [S_W]
  have hW_card : W.card = I.card := by
    have hsub : I = W.image some := by
      ext x; cases x with
      | none => simp [hnone_not_I]
      | some v => simp [hW_iff]
    rw [hsub, Finset.card_image_of_injective _ (fun _ _ h => Option.some.inj h)]
  have hSW_card : S_W.card + 1 = N_I.card := by
    have hsub : N_I = insert (none : Option V) (S_W.image some) := by
      ext x; cases x with
      | none => simp [hnone_in_NI]
      | some v => simp [hSW_iff]
    have hnot : (none : Option V) ∉ S_W.image some := by simp
    rw [hsub, Finset.card_insert_of_notMem hnot,
        Finset.card_image_of_injective _ (fun _ _ h => Option.some.inj h)]
  have hW_ne : W.Nonempty := Finset.card_pos.mp (by omega)
  have hdisj : Disjoint W S_W := Finset.disjoint_left.mpr fun x hxW hxSW => by
    obtain ⟨y, hyI, hyx⟩ := (Finset.mem_filter.mp ((hSW_iff x).mp hxSW)).2
    exact hI_indep y hyI (some x) ((hW_iff x).mp hxW) hyx
  have hW_nbr : ∀ w ∈ W, G.neighborFinset w ⊆ S_W := fun w hwW u hu => by
    rw [hSW_iff]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, some w, (hW_iff w).mp hwW, (G.mem_neighborFinset w u).mp hu⟩
  have hSW_ub : 2 * S_W.card + 4 ≤ 29 := by omega
  by_cases hzW : z ∈ W
  · have hzSW : z ∉ S_W := Finset.disjoint_left.mp hdisj hzW
    let W' := W.erase z
    have hW'disj : Disjoint W' S_W := hdisj.mono_left (Finset.erase_subset _ _)
    have hzW' : z ∉ W' := Finset.notMem_erase z W
    have hW'_nbr : ∀ w ∈ W', (G.neighborFinset w).erase z ⊆ S_W := fun w hw =>
      (Finset.erase_subset z _).trans (hW_nbr w (Finset.mem_erase.mp hw).2)
    have hW'card_eq : W'.card = W.card - 1 := Finset.card_erase_of_mem hzW
    by_cases hbig : 5 ≤ W'.card ∨ S_W.card ≤ 11
    · have hW'ne : W'.Nonempty := Finset.card_pos.mp (by omega)
      have hSW_lb : 9 ≤ S_W.card := by
        obtain ⟨b, hbW'⟩ := hW'ne
        have hbz : b ≠ z := (Finset.mem_erase.mp hbW').1
        have hbW : b ∈ W := (Finset.mem_erase.mp hbW').2
        have h1 : 10 ≤ (G.neighborFinset b).card := by rw [G.card_neighborFinset_eq_degree]; exact hrest b hbz
        have h2 := Finset.card_le_card (hW_nbr b hbW)
        omega
      have hW'4 : 4 ≤ W'.card := by omega
      have hW'5_if : S_W.card - 9 = 3 → 5 ≤ W'.card := fun h3 => by
        rcases hbig with h5 | hle
        · exact h5
        · omega
      exact delZ_absurd_of_hoa_window_s10 G hConn z (Δ := 9)
        (by omega) (by omega) (by omega) hrest hLs W' S_W hW'ne hW'disj hzW' hzSW hW'_nbr
        (by omega) hSW_ub (fun _ h3 => hW'5_if h3)
    · push Not at hbig
      have hW5 : W.card = 5 := by omega
      have hSW_eq : S_W.card = 12 := by
        have hSW_lb : 9 ≤ S_W.card := by
          obtain ⟨b, hbW'⟩ := Finset.card_pos.mp (by omega : 0 < W'.card)
          have hbz : b ≠ z := (Finset.mem_erase.mp hbW').1
          have hbW : b ∈ W := (Finset.mem_erase.mp hbW').2
          have h1 : 10 ≤ (G.neighborFinset b).card := by rw [G.card_neighborFinset_eq_degree]; exact hrest b hbz
          have h2 := Finset.card_le_card (hW_nbr b hbW)
          omega
        omega
      exact delZ_hoa_branchI_z_in_W G hConn z (Or.inr rfl) hrest hdz hn hLs W S_W hdisj hzW hzSW hW_nbr hW5 hSW_eq
  · let S_W' := S_W.erase z
    have hdisj' : Disjoint W S_W' := hdisj.mono_right (Finset.erase_subset _ _)
    have hzSW' : z ∉ S_W' := Finset.notMem_erase z S_W
    have hW_nbr' : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W' := fun w hw u hu =>
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu).1, hW_nbr w hw (Finset.mem_erase.mp hu).2⟩
    have hSW'_ub : 2 * S_W'.card + 4 ≤ 29 := by
      have hle : S_W'.card ≤ S_W.card := Finset.card_le_card (Finset.erase_subset z S_W)
      omega
    have hW5 : 5 ≤ W.card := by omega
    exact delZ_absurd_of_hoa_window_s10 G hConn z (Δ := 9)
      (by omega) (by omega) (by omega) hrest hLs W S_W' hW_ne hdisj' hzW hzSW' hW_nbr'
      (by omega) hSW'_ub (fun _ _ => by omega)

/-- Endpoint `L`-degree lower bound for any Hamiltonian path `Q : Fin 28 → V` of `G - z`
    when `JoinK1 G` has no 30-cycle, every 29-cycle avoids only `some z`, and every 29-cycle has `S_idx.card ≤ 3`. -/
private lemma hamPath_delZ_endpoint_L_deg_ge [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V)
    (hrest : ∀ v : V, v ≠ z → 10 ≤ G.degree v)
    (hn : Fintype.card V = 29)
    (hdz8 : G.degree z = 8)
    (hnotT : ¬ IsTraceable G)
    (honly_z : ∀ C : CycleVec (JoinK1 G) 29, ∀ w : Option V, w ∉ C.verts → w = some z)
    (hS_le3 : ∀ C : CycleVec (JoinK1 G) 29, some z ∉ C.verts →
      (Finset.univ.filter (fun i : Fin 29 =>
        (JoinK1 G).Adj (some z) (C.f (prevIdx i)) ∧ (JoinK1 G).Adj (some z) (C.f (nextIdx i)))).card ≤ 3)
    (Q : Fin 28 → V) (hQ_inj : Function.Injective Q) (hQ_nz : ∀ k : Fin 28, Q k ≠ z)
    (hQ_adj : ∀ k : Fin 27, G.Adj (Q k.castSucc) (Q k.succ)) :
    let L := G.neighborFinset z
    let S_sand := Finset.univ.filter (fun k : Fin 28 =>
      0 < k.1 ∧ k.1 + 1 < 28 ∧
      Q ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩ ∈ L ∧ Q ⟨(k.1 + 1) % 28, Nat.mod_lt _ (by omega)⟩ ∈ L)
    S_sand.card ≤ 3 ∧
    7 - S_sand.card ≤ (G.neighborFinset (Q 0) ∩ L).card ∧
    (∀ k : Fin 28, k.1 ≤ 1 ∨ 26 ≤ k.1 → Q k ∉ L) ∧
    (∀ k : Fin 27, ¬ (Q k.castSucc ∈ L ∧ Q k.succ ∈ L)) := by
  intro L S_sand
  have hQ_range : Finset.univ.image Q = Finset.univ.erase z := by
    refine Finset.eq_of_subset_of_card_le (fun v hv => by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_erase.mpr ⟨hQ_nz k, Finset.mem_univ _⟩) ?_
    rw [Finset.card_image_of_injective _ hQ_inj, Finset.card_erase_of_mem (Finset.mem_univ z),
        Finset.card_univ, hn]
    simp
  -- Construct 29-cycle `C_Q` in `JoinK1 G` avoiding `some z`
  let H := JoinK1 G
  let fQ : Fin 29 → Option V := fun i => if h0 : i.1 = 0 then none else some (Q ⟨i.1 - 1, by omega⟩)
  have hfQ_inj : Function.Injective fQ := fun a b hab => by
    dsimp only [fQ] at hab
    by_cases ha0 : a.1 = 0 <;> by_cases hb0 : b.1 = 0
    · exact Fin.ext (by omega)
    · rw [dif_pos ha0, dif_neg hb0] at hab; cases hab
    · rw [dif_neg ha0, dif_pos hb0] at hab; cases hab
    · rw [dif_neg ha0, dif_neg hb0] at hab
      have h := congrArg Fin.val (hQ_inj (Option.some.inj hab)); dsimp at h
      exact Fin.ext (by omega)
  have hfQ_adj : ∀ i : Fin 29, H.Adj (fQ i) (fQ ⟨(i.1 + 1) % 29, Nat.mod_lt _ (by omega)⟩) := fun i => by
    dsimp only [fQ]
    by_cases hi0 : i.1 = 0
    · have h1 : (i.1 + 1) % 29 = 1 := by omega
      rw [dif_pos hi0]; simp_rw [h1]; rw [dif_neg (by decide : ¬ (1 : ℕ) = 0)]
      simp [H, JoinK1]
    · have hi29 := i.2
      by_cases hi28 : i.1 = 28
      · have h0 : (i.1 + 1) % 29 = 0 := by omega
        rw [dif_neg hi0, dif_pos (by change (i.1 + 1) % 29 = 0; exact h0)]
        simp [H, JoinK1]
      · have hi_lt : i.1 + 1 < 29 := by omega
        have hmod : (i.1 + 1) % 29 = i.1 + 1 := Nat.mod_eq_of_lt hi_lt
        rw [dif_neg hi0, dif_neg (by change ¬ ((i.1 + 1) % 29 = 0); omega)]
        have h := hQ_adj ⟨i.1 - 1, by omega⟩
        have hmod1 : (i.1 + 1) % 29 - 1 = i.1 - 1 + 1 := by omega
        dsimp [H, JoinK1]; convert h using 2 <;> exact Fin.ext (by try simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_mk]; try rw [hmod]; omega)
  let C_Q : CycleVec H 29 := { hm := by omega, f := fQ, inj := hfQ_inj, adj := hfQ_adj }
  have hz_not_CQ : (some z : Option V) ∉ C_Q.verts := fun hm => by
    obtain ⟨i, hi⟩ := C_Q.mem_verts.mp hm
    dsimp only [C_Q, fQ] at hi
    by_cases hi0 : i.1 = 0
    · rw [dif_pos hi0] at hi; cases hi
    · rw [dif_neg hi0] at hi; exact hQ_nz ⟨i.1 - 1, by omega⟩ (Option.some.inj hi)
  have hCQ_S3 := hS_le3 C_Q hz_not_CQ
  -- `S_sand` injects into `S_idx(C_Q, some z)` via `k ↦ k + 1`
  have hsQ_le3 : S_sand.card ≤ 3 := by
    let φ : Fin 28 → Fin 29 := fun k => ⟨k.1 + 1, by omega⟩
    have hφ_inj : Function.Injective φ := fun a b hab => Fin.ext (by have := congrArg Fin.val hab; dsimp [φ] at this; omega)
    have hsub : S_sand.image φ ⊆ Finset.univ.filter (fun i : Fin 29 =>
        H.Adj (some z) (C_Q.f (prevIdx i)) ∧ H.Adj (some z) (C_Q.f (nextIdx i))) := by
      intro i hi
      obtain ⟨k, hkS, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨hk_gt, hk_lt, hkm, hkp⟩ := (Finset.mem_filter.mp hkS).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · have hp : (prevIdx (φ k)).1 = k.1 := by
          dsimp [prevIdx, φ]; have : k.1 + 1 + (29 - 1) = k.1 + 29 := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        dsimp only [C_Q, fQ]
        have hnz : (prevIdx (φ k)).1 ≠ 0 := by omega
        rw [dif_neg hnz]
        have hmem : G.Adj z (Q ⟨k.1 - 1, by omega⟩) := (G.mem_neighborFinset z _).mp hkm
        have hp1 : (prevIdx (φ k)).1 - 1 = k.1 - 1 := by omega
        dsimp only [H, JoinK1]; convert hmem using 2; exact Fin.ext hp1
      · have hn2 : (nextIdx (φ k)).1 = k.1 + 2 := by
          dsimp [nextIdx, φ]; rw [Nat.mod_eq_of_lt (by omega)]
        dsimp only [C_Q, fQ]
        have hnz : (nextIdx (φ k)).1 ≠ 0 := by omega
        rw [dif_neg hnz]
        have hkp' : Q ⟨k.1 + 1, by omega⟩ ∈ L := by convert hkp using 2; exact Fin.ext (by try dsimp; exact (Nat.mod_eq_of_lt (by omega)).symm)
        have hmem : G.Adj z (Q ⟨k.1 + 1, by omega⟩) := (G.mem_neighborFinset z _).mp hkp'
        have hn2_1 : (nextIdx (φ k)).1 - 1 = k.1 + 1 := by omega
        dsimp only [H, JoinK1]; convert hmem using 2; exact Fin.ext hn2_1
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hφ_inj] at hle
    exact hle.trans hCQ_S3
  -- Helper: build `PathVec G 28` from injective `g : Fin 29 → V` with adj
  have htrace_of_29 : ∀ g : Fin 29 → V, Function.Injective g →
      (∀ i : Fin 28, G.Adj (g i.castSucc) (g i.succ)) → False := fun g hginj hgadj => by
    let P : PathVec G 28 := { f := g, inj := hginj, adj := hgadj }
    exact hnotT ⟨P.f 0, P.f (Fin.last 28), PathVec.toWalkAux 28 P.f P.adj, P.isHamiltonian_of_card_eq (by omega)⟩
  -- Helper: build 29-cycle in `H = JoinK1 G` `(none, some z, some (g 0), ..., some (g 26))` avoiding `some w` (≠ some z)
  have hno_avoid29 : ∀ (g : Fin 27 → V) (w : V), Function.Injective g → (∀ k, g k ≠ z) →
      w ≠ z → (∀ k, g k ≠ w) →
      (∀ k : Fin 26, G.Adj (g k.castSucc) (g k.succ)) →
      G.Adj z (g 0) → False := fun g w hginj hgnz hwz hgw hgadj hzg0 => by
    let f29 : Fin 29 → Option V := fun i =>
      if h0 : i.1 = 0 then none
      else if h1 : i.1 = 1 then some z
      else some (g ⟨i.1 - 2, by omega⟩)
    have hf29_inj : Function.Injective f29 := fun a b hab => by
      dsimp only [f29] at hab
      by_cases ha0 : a.1 = 0 <;> by_cases hb0 : b.1 = 0
      · exact Fin.ext (by omega)
      · rw [dif_pos ha0, dif_neg hb0] at hab; split_ifs at hab <;> cases hab
      · rw [dif_neg ha0, dif_pos hb0] at hab; split_ifs at hab <;> cases hab
      · rw [dif_neg ha0, dif_neg hb0] at hab
        by_cases ha1 : a.1 = 1 <;> by_cases hb1 : b.1 = 1
        · exact Fin.ext (by omega)
        · rw [dif_pos ha1, dif_neg hb1] at hab
          exact absurd (Option.some.inj hab).symm (hgnz _)
        · rw [dif_neg ha1, dif_pos hb1] at hab
          exact absurd (Option.some.inj hab) (hgnz _)
        · rw [dif_neg ha1, dif_neg hb1] at hab
          have h := congrArg Fin.val (hginj (Option.some.inj hab)); dsimp at h
          exact Fin.ext (by omega)
    have hf29_adj : ∀ i : Fin 29, H.Adj (f29 i) (f29 ⟨(i.1 + 1) % 29, Nat.mod_lt _ (by omega)⟩) := fun i => by
      have hi29 := i.2
      dsimp only [f29]
      by_cases hi0 : i.1 = 0
      · have h1 : (i.1 + 1) % 29 = 1 := by omega
        rw [dif_pos hi0, dif_neg (by change ¬ ((i.1 + 1) % 29 = 0); omega), dif_pos (by change (i.1 + 1) % 29 = 1; exact h1)]
        simp [H, JoinK1]
      · by_cases hi1 : i.1 = 1
        · have h2 : (i.1 + 1) % 29 = 2 := by omega
          rw [dif_neg hi0, dif_pos hi1, dif_neg (by change ¬ ((i.1 + 1) % 29 = 0); omega), dif_neg (by change ¬ ((i.1 + 1) % 29 = 1); omega)]
          dsimp only [H, JoinK1]; have h0 : (⟨(i.1 + 1) % 29 - 2, by omega⟩ : Fin 27) = 0 := Fin.ext (by dsimp; omega)
          rw [h0]; exact hzg0
        · by_cases hi28 : i.1 = 28
          · have h0 : (i.1 + 1) % 29 = 0 := by omega
            rw [dif_neg hi0, dif_neg hi1, dif_pos (by change (i.1 + 1) % 29 = 0; exact h0)]
            simp [H, JoinK1]
          · have hmod : (i.1 + 1) % 29 = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
            rw [dif_neg hi0, dif_neg hi1, dif_neg (by change ¬ ((i.1 + 1) % 29 = 0); omega), dif_neg (by change ¬ ((i.1 + 1) % 29 = 1); omega)]
            have h := hgadj ⟨i.1 - 2, by omega⟩
            dsimp only [H, JoinK1]
            have ha : (⟨i.1 - 2, by omega⟩ : Fin 27) = (⟨i.1 - 2, by omega⟩ : Fin 26).castSucc := Fin.ext (by simp)
            have hb : (⟨(i.1 + 1) % 29 - 2, by omega⟩ : Fin 27) = (⟨i.1 - 2, by omega⟩ : Fin 26).succ := Fin.ext (by simp [hmod]; omega)
            rw [ha, hb]; exact h
    let C29 : CycleVec H 29 := { hm := by omega, f := f29, inj := hf29_inj, adj := hf29_adj }
    have hnot_w : (some w : Option V) ∉ C29.verts := fun hm => by
      obtain ⟨i, hi⟩ := C29.mem_verts.mp hm
      dsimp only [C29, f29] at hi
      by_cases hi0 : i.1 = 0
      · rw [dif_pos hi0] at hi; cases hi
      · by_cases hi1 : i.1 = 1
        · rw [dif_neg hi0, dif_pos hi1] at hi
          exact hwz (Option.some.inj hi).symm
        · rw [dif_neg hi0, dif_neg hi1] at hi
          exact hgw ⟨i.1 - 2, by omega⟩ (Option.some.inj hi)
    exact hwz (Option.some.inj (honly_z C29 (some w) hnot_w))
  -- `Q k ∉ L` for `k ∈ {0, 1, 26, 27}`
  have hno_ends : ∀ k : Fin 28, k.1 ≤ 1 ∨ 26 ≤ k.1 → Q k ∉ L := by
    intro k hk hmem
    have hzk : G.Adj z (Q k) := (G.mem_neighborFinset z _).mp hmem
    by_cases hk0 : k.1 = 0
    · have hk_eq : k = 0 := Fin.ext hk0
      rw [hk_eq] at hzk
      let g : Fin 29 → V := fun i => if h : i.1 = 0 then z else Q ⟨i.1 - 1, by omega⟩
      refine htrace_of_29 g (fun a b hab => by
        dsimp only [g] at hab
        by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
        · exact Fin.ext (by omega)
        · rw [dif_pos ha, dif_neg hb] at hab; exact absurd hab.symm (hQ_nz _)
        · rw [dif_neg ha, dif_pos hb] at hab; exact absurd hab (hQ_nz _)
        · rw [dif_neg ha, dif_neg hb] at hab
          have h := congrArg Fin.val (hQ_inj hab); dsimp at h; exact Fin.ext (by omega)) (fun i => by
        have hi28 := i.2
        dsimp only [g, Fin.val_castSucc, Fin.val_succ]
        by_cases hi0 : i.1 = 0
        · rw [dif_pos hi0, dif_neg (by omega)]
          convert hzk using 2; exact Fin.ext (by try simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_mk]; try dsimp; omega)
        · rw [dif_neg hi0, dif_neg (by omega)]
          have h := hQ_adj ⟨i.1 - 1, by omega⟩
          convert h using 2 <;> exact Fin.ext (by try simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_mk]; try dsimp; omega))
    · by_cases hk1 : k.1 = 1
      · have hk_eq : k = ⟨1, by omega⟩ := Fin.ext hk1
        rw [hk_eq] at hzk
        let g : Fin 27 → V := fun i => Q ⟨i.1 + 1, by omega⟩
        refine hno_avoid29 g (Q 0)
          (fun a b hab => Fin.ext (by have h := congrArg Fin.val (hQ_inj hab); dsimp [g] at h; omega))
          (fun i => hQ_nz _) (hQ_nz 0)
          (fun i h => by have := congrArg Fin.val (hQ_inj h); dsimp [g] at this; omega)
          (fun i => by
            have hi26 := i.2
            have h := hQ_adj ⟨i.1 + 1, by omega⟩
            convert h using 2 <;> try exact Fin.ext (by try simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_mk]; try dsimp [g]; omega))
          hzk
      · by_cases hk27 : k.1 = 27
        · have hk_eq : k = ⟨27, by omega⟩ := Fin.ext hk27
          rw [hk_eq] at hzk
          let g : Fin 29 → V := fun i => if h : i.1 = 28 then z else Q ⟨i.1, by omega⟩
          refine htrace_of_29 g (fun a b hab => by
            dsimp only [g] at hab
            by_cases ha : a.1 = 28 <;> by_cases hb : b.1 = 28
            · exact Fin.ext (by omega)
            · rw [dif_pos ha, dif_neg hb] at hab; exact absurd hab.symm (hQ_nz _)
            · rw [dif_neg ha, dif_pos hb] at hab; exact absurd hab (hQ_nz _)
            · rw [dif_neg ha, dif_neg hb] at hab
              have h := congrArg Fin.val (hQ_inj hab); dsimp at h; exact Fin.ext (by omega)) (fun i => by
            have hi28 := i.2
            dsimp only [g, Fin.val_castSucc, Fin.val_succ]
            by_cases hi27 : i.1 = 27
            · rw [dif_neg (by omega), dif_pos (by omega)]
              have ha : (⟨i.1, by omega⟩ : Fin 28) = ⟨27, by omega⟩ := Fin.ext hi27
              rw [ha]; exact hzk.symm
            · rw [dif_neg (by omega), dif_neg (by omega)]
              have h := hQ_adj ⟨i.1, by omega⟩
              have ha : (⟨i.1, by omega⟩ : Fin 28) = (⟨i.1, by omega⟩ : Fin 27).castSucc := Fin.ext (by simp)
              have hb : (⟨i.1 + 1, by omega⟩ : Fin 28) = (⟨i.1, by omega⟩ : Fin 27).succ := Fin.ext (by simp)
              rw [ha, hb]; exact h)
        · have hk26 : k.1 = 26 := by omega
          have hk_eq : k = ⟨26, by omega⟩ := Fin.ext hk26
          rw [hk_eq] at hzk
          let g : Fin 27 → V := fun i => Q ⟨26 - i.1, by omega⟩
          refine hno_avoid29 g (Q 27)
            (fun a b hab => Fin.ext (by have h := congrArg Fin.val (hQ_inj hab); dsimp [g] at h; omega))
            (fun i => hQ_nz _) (hQ_nz 27)
            (fun i h => by have := congrArg Fin.val (hQ_inj h); dsimp [g] at this; omega)
            (fun i => by
              have h := (hQ_adj ⟨25 - i.1, by omega⟩).symm
              have ha : g i.castSucc = Q (⟨25 - i.1, by omega⟩ : Fin 27).succ := by dsimp [g]; exact congrArg Q (Fin.ext (by simp [Fin.val_castSucc]; omega))
              have hb : g i.succ = Q (⟨25 - i.1, by omega⟩ : Fin 27).castSucc := by dsimp [g]; exact congrArg Q (Fin.ext (by simp [Fin.val_succ]; try omega))
              rw [ha, hb]; exact h)
            hzk
  -- No two consecutive vertices on `Q` are in `L`
  have hno_consec : ∀ k : Fin 27, ¬ (Q k.castSucc ∈ L ∧ Q k.succ ∈ L) := by
    intro k ⟨hk1, hk2⟩
    have hz1 : G.Adj z (Q k.castSucc) := (G.mem_neighborFinset z _).mp hk1
    have hz2 : G.Adj z (Q k.succ) := (G.mem_neighborFinset z _).mp hk2
    let g : Fin 29 → V := fun i =>
      if hle : i.1 ≤ k.1 then Q ⟨i.1, by omega⟩
      else if heq : i.1 = k.1 + 1 then z
      else Q ⟨i.1 - 1, by omega⟩
    refine htrace_of_29 g (fun a b hab => by
      dsimp only [g] at hab
      by_cases ha : a.1 ≤ k.1 <;> by_cases hb : b.1 ≤ k.1
      · rw [dif_pos ha, dif_pos hb] at hab
        have h := congrArg Fin.val (hQ_inj hab); dsimp at h; exact Fin.ext (by omega)
      · rw [dif_pos ha, dif_neg hb] at hab
        by_cases hb1 : b.1 = k.1 + 1
        · rw [dif_pos hb1] at hab; exact absurd hab (hQ_nz _)
        · rw [dif_neg hb1] at hab; have h := congrArg Fin.val (hQ_inj hab); dsimp at h; omega
      · rw [dif_neg ha, dif_pos hb] at hab
        by_cases ha1 : a.1 = k.1 + 1
        · rw [dif_pos ha1] at hab; exact absurd hab.symm (hQ_nz _)
        · rw [dif_neg ha1] at hab; have h := congrArg Fin.val (hQ_inj hab); dsimp at h; omega
      · rw [dif_neg ha, dif_neg hb] at hab
        by_cases ha1 : a.1 = k.1 + 1 <;> by_cases hb1 : b.1 = k.1 + 1
        · exact Fin.ext (by omega)
        · rw [dif_pos ha1, dif_neg hb1] at hab; exact absurd hab.symm (hQ_nz _)
        · rw [dif_neg ha1, dif_pos hb1] at hab; exact absurd hab (hQ_nz _)
        · rw [dif_neg ha1, dif_neg hb1] at hab
          have h := congrArg Fin.val (hQ_inj hab); dsimp at h; exact Fin.ext (by omega)) (fun i => by
      have hi28 := i.2; have hk27 := k.2
      dsimp only [g, Fin.val_castSucc, Fin.val_succ]
      by_cases hi_lt : i.1 < k.1
      · rw [dif_pos (by omega), dif_pos (by omega)]
        have h := hQ_adj ⟨i.1, by omega⟩
        have ha : (⟨i.1, by omega⟩ : Fin 28) = (⟨i.1, by omega⟩ : Fin 27).castSucc := Fin.ext (by simp)
        have hb : (⟨i.1 + 1, by omega⟩ : Fin 28) = (⟨i.1, by omega⟩ : Fin 27).succ := Fin.ext (by simp)
        rw [ha, hb]; exact h
      · by_cases hi_eq : i.1 = k.1
        · rw [dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
          have ha : (⟨i.1, by omega⟩ : Fin 28) = k.castSucc := Fin.ext (by simp [hi_eq])
          rw [ha]; exact hz1.symm
        · by_cases hi_eq1 : i.1 = k.1 + 1
          · rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_neg (by omega)]
            have hb : (⟨i.1 + 1 - 1, by omega⟩ : Fin 28) = k.succ := Fin.ext (by simp [hi_eq1])
            rw [hb]; exact hz2
          · rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
            have h := hQ_adj ⟨i.1 - 1, by omega⟩
            have ha : (⟨i.1 - 1, by omega⟩ : Fin 28) = (⟨i.1 - 1, by omega⟩ : Fin 27).castSucc := Fin.ext (by simp)
            have hb : (⟨i.1 + 1 - 1, by omega⟩ : Fin 28) = (⟨i.1 - 1, by omega⟩ : Fin 27).succ := Fin.ext (by simp; omega)
            rw [ha, hb]; exact h)
  -- Now prove `7 - S_sand.card ≤ (G.neighborFinset (Q 0) ∩ L).card`
  let I_L : Finset (Fin 28) := Finset.univ.filter (fun k : Fin 28 => Q k ∈ L)
  have hIL_card : I_L.card = 8 := by
    have himg : I_L.image Q = L := by
      ext v
      simp only [Finset.mem_image, I_L, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, hk, rfl⟩; exact hk
      · intro hvL
        have hzv : G.Adj z v := (G.mem_neighborFinset z v).mp hvL
        have hv_ne : v ≠ z := fun h => G.loopless.irrefl z (h ▸ hzv)
        have hv_img : v ∈ Finset.univ.image Q := hQ_range ▸ Finset.mem_erase.mpr ⟨hv_ne, Finset.mem_univ _⟩
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv_img
        exact ⟨k, hvL, rfl⟩
    dsimp only [L] at himg
    rw [← G.card_neighborFinset_eq_degree, ← himg, Finset.card_image_of_injective _ hQ_inj] at hdz8
    exact hdz8
  have hIL_bounds : ∀ j ∈ I_L, 2 ≤ j.1 ∧ j.1 ≤ 25 := fun j hj => by
    have hjL : Q j ∈ L := (Finset.mem_filter.mp hj).2
    by_contra hnot
    exact hno_ends j (by omega) hjL
  have hIL_ne : I_L.Nonempty := Finset.card_pos.mp (by omega)
  let j₁ := I_L.min' hIL_ne
  have hj₁_mem : j₁ ∈ I_L := Finset.min'_mem I_L hIL_ne
  have hj₁_min : ∀ j ∈ I_L, j₁ ≤ j := fun j hj => Finset.min'_le I_L j hj
  have hj₁_bnd := hIL_bounds j₁ hj₁_mem
  -- Use `Finset.image` with a total map `next28` / `prev28` so no dependent membership proof is needed!
  let next28 : Fin 28 → Fin 28 := fun j => ⟨(j.1 + 1) % 28, Nat.mod_lt _ (by omega)⟩
  let prev28 : Fin 28 → Fin 28 := fun j => ⟨(j.1 + 27) % 28, Nat.mod_lt _ (by omega)⟩
  have hnext28_inj : Function.Injective next28 := fun a b hab => Fin.ext (by
    have h := congrArg Fin.val hab; dsimp [next28] at h
    have ha := a.2; have hb := b.2
    rcases (by omega : a.1 < 27 ∨ a.1 = 27) with ha1 | ha1 <;>
    rcases (by omega : b.1 < 27 ∨ b.1 = 27) with hb1 | hb1
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
    · rw [Nat.mod_eq_of_lt (by omega), show (b.1 + 1) % 28 = 0 by omega] at h; omega
    · rw [show (a.1 + 1) % 28 = 0 by omega, Nat.mod_eq_of_lt (by omega)] at h; omega
    · omega)
  have hprev28_inj : Function.Injective prev28 := fun a b hab => Fin.ext (by
    have h := congrArg Fin.val hab; dsimp [prev28] at h
    have ha := a.2; have hb := b.2
    rcases (by omega : a.1 = 0 ∨ 0 < a.1) with ha0 | ha0 <;>
    rcases (by omega : b.1 = 0 ∨ 0 < b.1) with hb0 | hb0
    · omega
    · rw [show (a.1 + 27) % 28 = 27 by omega, show b.1 + 27 = (b.1 - 1) + 28 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h; omega
    · rw [show a.1 + 27 = (a.1 - 1) + 28 by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega), show (b.1 + 27) % 28 = 27 by omega] at h; omega
    · rw [show a.1 + 27 = (a.1 - 1) + 28 by omega, show b.1 + 27 = (b.1 - 1) + 28 by omega,
          Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at h; omega)
  have hnext_val : ∀ j ∈ I_L, (next28 j).1 = j.1 + 1 := fun j hj => by
    have := (hIL_bounds j hj).2; dsimp [next28]; exact Nat.mod_eq_of_lt (by omega)
  have hprev_val : ∀ j ∈ I_L, (prev28 j).1 = j.1 - 1 := fun j hj => by
    have := (hIL_bounds j hj).1; dsimp [prev28]
    rw [show j.1 + 27 = (j.1 - 1) + 28 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  let A_set : Finset (Fin 28) := insert 0 (I_L.image next28)
  let B_set : Finset (Fin 28) := insert ⟨27, by omega⟩ (I_L.image prev28)
  have h0_not_An : (0 : Fin 28) ∉ I_L.image next28 := fun h => by
    obtain ⟨j, hj, hj0⟩ := Finset.mem_image.mp h
    have := hnext_val j hj; have := (hIL_bounds j hj).1; have := congrArg Fin.val hj0; omega
  have h27_not_Bp : (⟨27, by omega⟩ : Fin 28) ∉ I_L.image prev28 := fun h => by
    obtain ⟨j, hj, hj27⟩ := Finset.mem_image.mp h
    have := hprev_val j hj; have := (hIL_bounds j hj).2; have hval := congrArg Fin.val hj27; dsimp at hval; omega
  have hA_card : A_set.card = 9 := by
    dsimp only [A_set]
    rw [Finset.card_insert_of_notMem h0_not_An, Finset.card_image_of_injective _ hnext28_inj, hIL_card]
  have hB_card : B_set.card = 9 := by
    dsimp only [B_set]
    rw [Finset.card_insert_of_notMem h27_not_Bp, Finset.card_image_of_injective _ hprev28_inj, hIL_card]
  let k₀ : Fin 28 := prev28 j₁
  have hk₀_mem : k₀ ∈ B_set := Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j₁, hj₁_mem, rfl⟩)
  have hk₀_notA : k₀ ∉ A_set := fun h => by
    have hk₀_val : k₀.1 = j₁.1 - 1 := hprev_val j₁ hj₁_mem
    rcases Finset.mem_insert.mp h with h0 | himg
    · have := congrArg Fin.val h0; omega
    · obtain ⟨j, hj, hjn⟩ := Finset.mem_image.mp himg
      have hjn' := congrArg Fin.val hjn
      rw [hnext_val j hj] at hjn'
      have hle := hj₁_min j hj
      change j₁.1 ≤ j.1 at hle
      omega
  have hAB_sub : A_set ∩ B_set ⊆ S_sand := fun k hk => by
    obtain ⟨hkA, hkB⟩ := Finset.mem_inter.mp hk
    have hk_not0 : k ≠ 0 := fun h => by
      rw [h] at hkB
      rcases Finset.mem_insert.mp hkB with h27 | himg
      · have hv := congrArg Fin.val h27; dsimp at hv; omega
      · obtain ⟨j, hj, hj0⟩ := Finset.mem_image.mp himg
        have := hprev_val j hj; have := (hIL_bounds j hj).1; have := congrArg Fin.val hj0; omega
    have hk_not27 : k ≠ ⟨27, by omega⟩ := fun h => by
      rw [h] at hkA
      rcases Finset.mem_insert.mp hkA with h0 | himg
      · have hv := congrArg Fin.val h0; dsimp at hv; omega
      · obtain ⟨j, hj, hj27⟩ := Finset.mem_image.mp himg
        have := hnext_val j hj; have := (hIL_bounds j hj).2; have hval := congrArg Fin.val hj27; dsimp at hval; omega
    obtain ⟨ja, hja, hja_eq⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp hkA).resolve_left hk_not0)
    obtain ⟨jb, hjb, hjb_eq⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp hkB).resolve_left hk_not27)
    have hja_v := hnext_val ja hja; have hjb_v := hprev_val jb hjb
    have hka : k.1 = ja.1 + 1 := hja_eq ▸ hja_v
    have hkb : k.1 = jb.1 - 1 := hjb_eq ▸ hjb_v
    have hjb_bnd := hIL_bounds jb hjb
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, by omega, by omega, ?_, ?_⟩
    · have : (⟨k.1 - 1, by omega⟩ : Fin 28) = ja := Fin.ext (by dsimp; omega)
      rw [this]; exact (Finset.mem_filter.mp hja).2
    · have : (⟨(k.1 + 1) % 28, Nat.mod_lt _ (by omega)⟩ : Fin 28) = jb := Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)
      rw [this]; exact (Finset.mem_filter.mp hjb).2
  have hdisj_AB_IL : Disjoint (A_set ∪ B_set.erase k₀) I_L := Finset.disjoint_left.mpr fun k hk hkIL => by
    have hkL : Q k ∈ L := (Finset.mem_filter.mp hkIL).2
    rcases Finset.mem_union.mp hk with hkA | hkB
    · rcases Finset.mem_insert.mp hkA with rfl | himg
      · exact hno_ends 0 (Or.inl (by decide)) hkL
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp himg
        have hj_bnd := hIL_bounds j hj
        have hnv := hnext_val j hj
        have hadj := hno_consec ⟨j.1, by omega⟩
        apply hadj
        constructor
        · convert (Finset.mem_filter.mp hj).2 using 2; exact Fin.ext rfl
        · convert hkL using 2; exact Fin.ext (by try simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_mk]; try dsimp; omega)
    · have hkB' := (Finset.mem_erase.mp hkB).2
      rcases Finset.mem_insert.mp hkB' with rfl | himg
      · exact hno_ends ⟨27, by omega⟩ (Or.inr (by dsimp; omega)) hkL
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp himg
        have hj_bnd := hIL_bounds j hj
        have hpv := hprev_val j hj
        have hadj := hno_consec ⟨j.1 - 1, by omega⟩
        apply hadj
        constructor
        · convert hkL using 2; exact Fin.ext (by try simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_mk]; try dsimp; omega)
        · convert (Finset.mem_filter.mp hj).2 using 2; exact Fin.ext (by try simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_mk]; try dsimp; omega)
  -- `Q 0` has NO neighbor in `(A_set \ {0}).image Q` or `(B_set.erase k₀).image Q`
  have hQ0_no_A : ∀ j ∈ I_L, ¬ G.Adj (Q 0) (Q (next28 j)) := fun j hj hadj => by
    have hj_bnd := hIL_bounds j hj
    have hzj : G.Adj z (Q j) := (G.mem_neighborFinset z _).mp (Finset.mem_filter.mp hj).2
    have hnv := hnext_val j hj
    -- Walk: `z — Q j — Q (j-1) — ... — Q 0 — Q (j+1) — ... — Q 27`
    let g : Fin 29 → V := fun i =>
      if h0 : i.1 = 0 then z
      else if hle : i.1 ≤ j.1 + 1 then Q ⟨j.1 + 1 - i.1, by omega⟩
      else Q ⟨i.1 - 1, by omega⟩
    refine htrace_of_29 g (fun a b hab => by
      dsimp only [g] at hab
      by_cases ha0 : a.1 = 0 <;> by_cases hb0 : b.1 = 0
      · exact Fin.ext (by omega)
      · rw [dif_pos ha0, dif_neg hb0] at hab; split_ifs at hab <;> exact absurd hab.symm (hQ_nz _)
      · rw [dif_neg ha0, dif_pos hb0] at hab; split_ifs at hab <;> exact absurd hab (hQ_nz _)
      · rw [dif_neg ha0, dif_neg hb0] at hab
        split_ifs at hab <;> have h := congrArg Fin.val (hQ_inj hab) <;> dsimp at h <;> exact Fin.ext (by omega)) (fun i => by
      have hi28 := i.2
      dsimp only [g, Fin.val_castSucc, Fin.val_succ]
      by_cases hi0 : i.1 = 0
      · rw [dif_pos hi0, dif_neg (by omega), dif_pos (by omega)]
        have hb : (⟨j.1 + 1 - (i.1 + 1), by omega⟩ : Fin 28) = j := Fin.ext (by dsimp; omega)
        rw [hb]; exact hzj
      · by_cases hi_lt : i.1 < j.1 + 1
        · rw [dif_neg hi0, dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
          have h := (hQ_adj ⟨j.1 - i.1, by omega⟩).symm
          have ha : (⟨j.1 + 1 - i.1, by omega⟩ : Fin 28) = (⟨j.1 - i.1, by omega⟩ : Fin 27).succ := Fin.ext (by simp; omega)
          have hb : (⟨j.1 + 1 - (i.1 + 1), by omega⟩ : Fin 28) = (⟨j.1 - i.1, by omega⟩ : Fin 27).castSucc := Fin.ext (by simp)
          rw [ha, hb]; exact h
        · by_cases hi_eq : i.1 = j.1 + 1
          · rw [dif_neg hi0, dif_pos (by omega), dif_neg (by omega), dif_neg (by omega)]
            have h0 : (⟨j.1 + 1 - i.1, by omega⟩ : Fin 28) = 0 := Fin.ext (by try dsimp; omega)
            have hj1 : (⟨i.1 + 1 - 1, by omega⟩ : Fin 28) = next28 j := Fin.ext (by try dsimp; rw [hnv]; omega)
            rw [h0, hj1]; exact hadj
          · rw [dif_neg hi0, dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
            have h := hQ_adj ⟨i.1 - 1, by omega⟩
            have ha : (⟨i.1 - 1, by omega⟩ : Fin 28) = (⟨i.1 - 1, by omega⟩ : Fin 27).castSucc := Fin.ext (by simp)
            have hb : (⟨i.1 + 1 - 1, by omega⟩ : Fin 28) = (⟨i.1 - 1, by omega⟩ : Fin 27).succ := Fin.ext (by simp; omega)
            rw [ha, hb]; exact h)
  have hQ0_no_27 : ¬ G.Adj (Q 0) (Q ⟨27, by omega⟩) := fun hadj => by
    let C28 : CycleVec (G.induce {v : V | v ≠ z}) 28 := {
      hm := by omega
      f := fun i => ⟨Q i, hQ_nz i⟩
      inj := fun a b hab => hQ_inj (congrArg Subtype.val hab)
      adj := fun i => by
        by_cases hi27 : i.1 = 27
        · have hmod : (i.1 + 1) % 28 = 0 := by omega
          simp_rw [hmod]
          change G.Adj (Q i) (Q ⟨0, by omega⟩)
          have hieq : i = ⟨27, by omega⟩ := Fin.ext hi27
          rw [hieq]; exact hadj.symm
        · have hmod : (i.1 + 1) % 28 = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
          simp_rw [hmod]
          have h := hQ_adj ⟨i.1, by omega⟩
          have hi28 := i.2
          change G.Adj (Q i) (Q ⟨i.1 + 1, _⟩)
          have ha : Q i = Q (⟨i.1, by omega⟩ : Fin 27).castSucc := congrArg Q (Fin.ext (by simp))
          have hb : Q ⟨i.1 + 1, by omega⟩ = Q (⟨i.1, by omega⟩ : Fin 27).succ := congrArg Q (Fin.ext (by simp))
          rw [ha, hb]; exact h }
    have hcard' : Fintype.card ({v : V | v ≠ z} : Set V) = 28 := by
      rw [Fintype.card_of_subtype (Finset.univ.erase z) (by simp),
          Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, hn]
    exact hnotT (isTraceable_of_hamCycle_delZ G hConn z (hcard'.symm ▸ C28))
  have hQ0_no_B : ∀ j ∈ I_L, j ≠ j₁ → ¬ G.Adj (Q 0) (Q (prev28 j)) := fun j hj hjj1 hadj => by
    have hj_bnd := hIL_bounds j hj
    have hlt : j₁.1 < j.1 := by
      have hle := hj₁_min j hj
      change j₁.1 ≤ j.1 at hle
      exact lt_of_le_of_ne hle (fun h => hjj1 (Fin.ext h.symm))
    have hzj1 : G.Adj z (Q j₁) := (G.mem_neighborFinset z _).mp (Finset.mem_filter.mp hj₁_mem).2
    have hzj : G.Adj z (Q j) := (G.mem_neighborFinset z _).mp (Finset.mem_filter.mp hj).2
    have hpv := hprev_val j hj
    -- Walk: `Q (j₁ - 1) — ... — Q 0 — Q (j - 1) — ... — Q j₁ — z — Q j — ... — Q 27`
    let g : Fin 29 → V := fun i =>
      if h1 : i.1 ≤ j₁.1 - 1 then Q ⟨j₁.1 - 1 - i.1, by omega⟩
      else if h2 : i.1 ≤ j.1 - 1 then Q ⟨j.1 - 1 - (i.1 - j₁.1), by omega⟩
      else if h3 : i.1 = j.1 then z
      else Q ⟨i.1 - 1, by omega⟩
    refine htrace_of_29 g (fun a b hab => by
      dsimp only [g] at hab
      split_ifs at hab
      all_goals first
        | (exact absurd hab (hQ_nz _))
        | (exact absurd hab.symm (hQ_nz _))
        | (exact Fin.ext (by omega))
        | (have h := congrArg Fin.val (hQ_inj hab); dsimp at h; exact Fin.ext (by omega))) (fun i => by
      have hi28 := i.2
      dsimp only [g, Fin.val_castSucc, Fin.val_succ]
      by_cases hi1 : i.1 < j₁.1 - 1
      · have p1 : i.1 ≤ j₁.1 - 1 := by omega
        have p2 : i.1 + 1 ≤ j₁.1 - 1 := by omega
        rw [dif_pos p1, dif_pos p2]
        have h := (hQ_adj ⟨j₁.1 - 2 - i.1, by omega⟩).symm
        have ha : (⟨j₁.1 - 1 - i.1, by omega⟩ : Fin 28) = (⟨j₁.1 - 2 - i.1, by omega⟩ : Fin 27).succ :=
          Fin.ext (by simp only [Fin.val_succ, Fin.val_mk]; omega)
        have hb : (⟨j₁.1 - 1 - (i.1 + 1), by omega⟩ : Fin 28) = (⟨j₁.1 - 2 - i.1, by omega⟩ : Fin 27).castSucc :=
          Fin.ext (by simp only [Fin.val_castSucc, Fin.val_mk]; omega)
        rw [ha, hb]; exact h
      · by_cases hi1_eq : i.1 = j₁.1 - 1
        · have p1 : i.1 ≤ j₁.1 - 1 := by omega
          have n1 : ¬ (i.1 + 1 ≤ j₁.1 - 1) := by omega
          have p2 : i.1 + 1 ≤ j.1 - 1 := by omega
          rw [dif_pos p1, dif_neg n1, dif_pos p2]
          have h0 : (⟨j₁.1 - 1 - i.1, by omega⟩ : Fin 28) = 0 := Fin.ext (by dsimp; rw [hi1_eq, Nat.sub_self])
          have hj1 : (⟨j.1 - 1 - (i.1 + 1 - j₁.1), by omega⟩ : Fin 28) = prev28 j := Fin.ext (by try dsimp; rw [hpv]; omega)
          rw [h0, hj1]; exact hadj
        · have n1 : ¬ (i.1 ≤ j₁.1 - 1) := by omega
          have n1s : ¬ (i.1 + 1 ≤ j₁.1 - 1) := by omega
          by_cases hi2 : i.1 < j.1 - 1
          · have p2 : i.1 ≤ j.1 - 1 := by omega
            have p2s : i.1 + 1 ≤ j.1 - 1 := by omega
            rw [dif_neg n1, dif_pos p2, dif_neg n1s, dif_pos p2s]
            have h := (hQ_adj ⟨j.1 - 2 - (i.1 - j₁.1), by omega⟩).symm
            have ha : (⟨j.1 - 1 - (i.1 - j₁.1), by omega⟩ : Fin 28) = (⟨j.1 - 2 - (i.1 - j₁.1), by omega⟩ : Fin 27).succ :=
              Fin.ext (by simp only [Fin.val_succ, Fin.val_mk]; omega)
            have hb : (⟨j.1 - 1 - (i.1 + 1 - j₁.1), by omega⟩ : Fin 28) = (⟨j.1 - 2 - (i.1 - j₁.1), by omega⟩ : Fin 27).castSucc :=
              Fin.ext (by simp only [Fin.val_castSucc, Fin.val_mk]; omega)
            rw [ha, hb]; exact h
          · by_cases hi2_eq : i.1 = j.1 - 1
            · have p2 : i.1 ≤ j.1 - 1 := by omega
              have n2s : ¬ (i.1 + 1 ≤ j.1 - 1) := by omega
              have p3s : i.1 + 1 = j.1 := by omega
              rw [dif_neg n1, dif_pos p2, dif_neg n1s, dif_neg n2s, dif_pos p3s]
              have ha : (⟨j.1 - 1 - (i.1 - j₁.1), by omega⟩ : Fin 28) = j₁ := Fin.ext (by try dsimp; omega)
              rw [ha]; exact hzj1.symm
            · have n2 : ¬ (i.1 ≤ j.1 - 1) := by omega
              have n2s : ¬ (i.1 + 1 ≤ j.1 - 1) := by omega
              by_cases hi3_eq : i.1 = j.1
              · have p3 : i.1 = j.1 := hi3_eq
                have n3s : ¬ (i.1 + 1 = j.1) := by omega
                rw [dif_neg n1, dif_neg n2, dif_pos p3, dif_neg n1s, dif_neg n2s, dif_neg n3s]
                have hb : (⟨i.1 + 1 - 1, by omega⟩ : Fin 28) = j := Fin.ext (by try dsimp; omega)
                rw [hb]; exact hzj
              · have n3 : ¬ (i.1 = j.1) := hi3_eq
                have n3s : ¬ (i.1 + 1 = j.1) := by omega
                rw [dif_neg n1, dif_neg n2, dif_neg n3, dif_neg n1s, dif_neg n2s, dif_neg n3s]
                have h := hQ_adj ⟨i.1 - 1, by omega⟩
                have ha : (⟨i.1 - 1, by omega⟩ : Fin 28) = (⟨i.1 - 1, by omega⟩ : Fin 27).castSucc :=
                  Fin.ext (by simp only [Fin.val_castSucc, Fin.val_mk]; try omega)
                have hb : (⟨i.1 + 1 - 1, by omega⟩ : Fin 28) = (⟨i.1 - 1, by omega⟩ : Fin 27).succ :=
                  Fin.ext (by simp only [Fin.val_succ, Fin.val_mk]; try omega)
                rw [ha, hb]; exact h)
  -- Now bound `(G.neighborFinset (Q 0) \ L).card`
  let Covered := A_set ∪ B_set.erase k₀ ∪ I_L
  have hCov_card : 25 - S_sand.card ≤ Covered.card := by
    have hsub : (A_set ∩ B_set.erase k₀).card ≤ S_sand.card :=
      (Finset.card_le_card (Finset.inter_subset_inter Subset.rfl (Finset.erase_subset _ _))).trans
        (Finset.card_le_card hAB_sub)
    have hAB_c : 18 - 1 - S_sand.card ≤ (A_set ∪ B_set.erase k₀).card := by
      have h1 := Finset.card_union_add_card_inter A_set (B_set.erase k₀)
      have h2 : (B_set.erase k₀).card = 8 := by rw [Finset.card_erase_of_mem hk₀_mem, hB_card]
      omega
    dsimp only [Covered]
    rw [Finset.card_union_of_disjoint hdisj_AB_IL, hIL_card]
    omega
  have hUncov_card : (Finset.univ \ Covered).card ≤ 3 + S_sand.card := by
    have h1 := Finset.card_sdiff_of_subset (Finset.subset_univ Covered)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    omega
  have hQ0_sub : G.neighborFinset (Q 0) \ L ⊆ (Finset.univ \ Covered).image Q := by
    intro v hv
    obtain ⟨hvN, hvL⟩ := Finset.mem_sdiff.mp hv
    have hv_adj : G.Adj (Q 0) v := (G.mem_neighborFinset (Q 0) v).mp hvN
    have hv_nz : v ≠ z := fun h => hno_ends 0 (Or.inl (by decide)) ((G.mem_neighborFinset z _).mpr (h ▸ hv_adj.symm))
    have hv_img : v ∈ Finset.univ.image Q := hQ_range ▸ Finset.mem_erase.mpr ⟨hv_nz, Finset.mem_univ _⟩
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv_img
    refine Finset.mem_image.mpr ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hkCov => ?_⟩, rfl⟩
    rcases Finset.mem_union.mp hkCov with hkAB | hkIL
    · rcases Finset.mem_union.mp hkAB with hkA | hkB
      · rcases Finset.mem_insert.mp hkA with rfl | himg
        · exact G.loopless.irrefl _ hv_adj
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp himg
          exact hQ0_no_A j hj hv_adj
      · have hkB' := (Finset.mem_erase.mp hkB).2
        have hkne : k ≠ k₀ := (Finset.mem_erase.mp hkB).1
        rcases Finset.mem_insert.mp hkB' with rfl | himg
        · exact hQ0_no_27 hv_adj
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp himg
          exact hQ0_no_B j hj (fun h => hkne (h ▸ rfl)) hv_adj
    · exact hvL (Finset.mem_filter.mp hkIL).2
  have hdiff_le : (G.neighborFinset (Q 0) \ L).card ≤ 3 + S_sand.card :=
    (Finset.card_le_card hQ0_sub).trans ((Finset.card_image_le).trans hUncov_card)
  have hQ0_deg : 10 ≤ (G.neighborFinset (Q 0)).card := by
    rw [G.card_neighborFinset_eq_degree]; exact hrest (Q 0) (hQ_nz 0)
  have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset (Q 0)) L
  exact ⟨hsQ_le3, by omega, hno_ends, hno_consec⟩

/-- Closes `s = 10, n = 29, d_z = 8` when `L = G.neighborFinset z` has `α = 10` on `L` and spans `K_{3,5}`. -/
private lemma delZ_s10_k35_close [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V)
    (hrest : ∀ v : V, v ≠ z → 10 ≤ G.degree v)
    (hn : Fintype.card V = 29)
    (htough : IsOneTough (G.induce {v : V | v ≠ z}))
    (hLs : Ls G < 2 * (10 : ℝ))
    (hL_deg10 : ∀ v ∈ G.neighborFinset z, G.degree v = 10)
    (A_L B_L : Finset V) (hA3 : A_L.card = 3) (hB5 : B_L.card = 5)
    (hdisjAB : Disjoint A_L B_L)
    (hAB_sub : A_L ∪ B_L ⊆ G.neighborFinset z)
    (hdz8 : G.degree z = 8)
    (hK35 : ∀ a ∈ A_L, ∀ b ∈ B_L, G.Adj a b) :
    IsTraceable G := by
  classical
  by_contra hnotT
  let H := JoinK1 G
  have htoughH : IsOneTough H := joinK1_isOneTough_of_delZ G hConn z (by omega) htough
  have hcardH : Fintype.card (Option V) = 30 := by rw [Fintype.card_option, hn]
  have hminH : ∀ v : Option V, 9 ≤ H.degree v ∧ (v ≠ some z → 11 ≤ H.degree v) := fun v => by
    cases v with
    | none =>
      rw [← H.card_neighborFinset_eq_degree]
      have hsub : Finset.univ.erase (none : Option V) ⊆ H.neighborFinset none := fun w hw => by
        cases w with
        | none => exact absurd rfl (Finset.mem_erase.mp hw).1
        | some x => simp [H, JoinK1]
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardH] at hle
      exact ⟨by omega, fun _ => by omega⟩
    | some x =>
      rw [← H.card_neighborFinset_eq_degree]
      have hsub : insert (none : Option V) ((G.neighborFinset x).image some) ⊆ H.neighborFinset (some x) := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · simp [H, JoinK1]
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw'
          exact (H.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset x y).mp hy)
      have hnot : (none : Option V) ∉ (G.neighborFinset x).image some := by simp
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot,
          Finset.card_image_of_injective _ (fun _ _ h => Option.some.inj h),
          G.card_neighborFinset_eq_degree] at hle
      by_cases hxz : x = z
      · subst hxz; exact ⟨by omega, fun h => absurd rfl h⟩
      · have := hrest x hxz; exact ⟨by omega, fun _ => by omega⟩
  have hsigma3 : ∀ x y w : Option V, x ≠ y → x ≠ w → y ≠ w →
      ¬ H.Adj x y → ¬ H.Adj x w → ¬ H.Adj y w →
      30 ≤ H.degree x + H.degree y + H.degree w := fun x y w hxy hxw hyw _ _ _ => by
    by_cases hx : x = some z
    · have hy : y ≠ some z := fun h => hxy (hx.trans h.symm)
      have hw : w ≠ some z := fun h => hxw (hx.trans h.symm)
      have := (hminH x).1; have := (hminH y).2 hy; have := (hminH w).2 hw; omega
    · by_cases hy : y = some z
      · have hw : w ≠ some z := fun h => hyw (hy.trans h.symm)
        have := (hminH x).2 hx; have := (hminH y).1; have := (hminH w).2 hw; omega
      · have := (hminH x).2 hx; have := (hminH y).2 hy; have := (hminH w).1; omega
  have hcyc3 : ∃ ℓ : ℕ, 3 ≤ ℓ ∧ Nonempty (CycleVec H ℓ) :=
    exists_cycle_of_minDeg_ge2 H (fun v => by have := (hminH v).1; omega)
  obtain ⟨ℓ, C₀, hmax⟩ := exists_max_cycleVec H hcyc3
  have hℓ_le : ℓ ≤ Fintype.card (Option V) := by
    have hc := Finset.card_le_card (Finset.subset_univ C₀.verts)
    rwa [C₀.card_verts, Finset.card_univ] at hc
  have hℓ_lt : ℓ < Fintype.card (Option V) := by
    by_contra hge
    have hℓ_eq : ℓ = Fintype.card (Option V) := by omega
    exact hnotT (isTraceable_of_hamCycle_joinK1 G (hℓ_eq ▸ C₀))
  have hdom_all : ∀ C : CycleVec H ℓ, ∀ x ∉ C.verts, ∀ y ∉ C.verts, ¬ H.Adj x y := fun C x hx y hy =>
    bmsv_theorem5 H htoughH (fun a b c h1 h2 h3 h4 h5 h6 => hcardH ▸ hsigma3 a b c h1 h2 h3 h4 h5 h6) C hmax x y hx hy
  by_cases hseed_ex : ∃ (C : CycleVec H ℓ) (v : Option V), v ∉ C.verts ∧ 30 ≤ 3 * H.degree v
  · obtain ⟨I, hI_indep, hI_card, hNI_card⟩ :=
      hoa_theorem1 H htoughH hmax hdom_all hℓ_lt (by omega : Fintype.card (Option V) ≤ 30) hsigma3 hseed_ex
    rw [hcardH] at hI_card hℓ_lt
    dsimp only [H] at hI_card hNI_card
    exact delZ_s10_joinK1_absurd_of_hoa_I G hConn z hrest (by omega) hn hLs I hI_indep (by omega) (by omega)
  · push Not at hseed_ex
    have hℓ29 : ℓ = 29 := by
      by_contra hne
      have hℓ_le28 : ℓ ≤ 28 := by omega
      have hsub : C₀.verts ⊆ Finset.univ := Finset.subset_univ _
      have hc_diff : (Finset.univ \ C₀.verts).card ≥ 2 := by
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, hcardH, C₀.card_verts]
        omega
      obtain ⟨v, hv, hv_ne⟩ : ∃ v ∈ Finset.univ \ C₀.verts, v ≠ some z := by
        by_contra hno; push Not at hno
        have hsub1 : Finset.univ \ C₀.verts ⊆ ({some z} : Finset (Option V)) := fun x hx =>
          Finset.mem_singleton.mpr (hno x hx)
        have := Finset.card_le_card hsub1
        rw [Finset.card_singleton] at this; omega
      have hv_deg := (hminH v).2 hv_ne
      have := hseed_ex C₀ v (Finset.mem_sdiff.mp hv).2; omega
    subst hℓ29
    have honly_z : ∀ C : CycleVec H 29, ∀ w : Option V, w ∉ C.verts → w = some z := fun C w hw => by
      by_contra hne
      have := hseed_ex C w hw; have := (hminH w).2 hne; omega
    have hS_le3 : ∀ C : CycleVec H 29, some z ∉ C.verts →
        (Finset.univ.filter (fun i : Fin 29 =>
          H.Adj (some z) (C.f (prevIdx i)) ∧ H.Adj (some z) (C.f (nextIdx i)))).card ≤ 3 := by
      intro C hzC
      by_contra hgt
      have hS4 : 4 ≤ (Finset.univ.filter (fun i : Fin 29 =>
          H.Adj (some z) (C.f (prevIdx i)) ∧ H.Adj (some z) (C.f (nextIdx i)))).card := by omega
      have hdomC : ∀ x ∉ C.verts, ∀ y ∉ C.verts, ¬ H.Adj x y := hdom_all C
      have hsigma3_n : ∀ x y w : Option V, x ≠ y → x ≠ w → y ≠ w →
          ¬ H.Adj x y → ¬ H.Adj x w → ¬ H.Adj y w →
          Fintype.card (Option V) ≤ H.degree x + H.degree y + H.degree w :=
        fun x y w h1 h2 h3 h4 h5 h6 => hcardH ▸ hsigma3 x y w h1 h2 h3 h4 h5 h6
      have hdeg2 : 2 ≤ H.degree (some z) := by have := (hminH (some z)).1; omega
      have hL8 := hoa_lemma8_len_ge_two_X_add_two H htoughH C hmax hdomC hsigma3_n hzC hdeg2
      have hL3 := bmsv_lemma8_indep H C hmax hdomC hsigma3_n hzC hdeg2
      let S_idx := Finset.univ.filter (fun i : Fin 29 => H.Adj (some z) (C.f (prevIdx i)) ∧ H.Adj (some z) (C.f (nextIdx i)))
      change 4 ≤ S_idx.card at hS4
      let X_idx := Finset.univ.filter (fun i : Fin 29 => H.Adj (some z) (C.f i) ∨ ∃ u ∈ S_idx, H.Adj (C.f u) (C.f i))
      let I : Finset (Option V) := insert (some z) (S_idx.image C.f)
      have hz_not_img : some z ∉ S_idx.image C.f := fun hm => by
        obtain ⟨u, _, hue⟩ := Finset.mem_image.mp hm
        exact hzC (hue ▸ C.mem_verts.mpr ⟨u, rfl⟩)
      have hI_card : I.card = S_idx.card + 1 := by
        rw [Finset.card_insert_of_notMem hz_not_img, Finset.card_image_of_injective _ C.inj]
      have hS_in_L3 : ∀ u ∈ S_idx, C.f u ∈ Finset.univ \ C.verts ∪
          (Finset.univ.filter (fun a : Fin 29 => H.Adj (some z) (C.f a))).image (fun a => C.f (nextIdx a)) := by
        intro u hu
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨prevIdx u, ?_, by rw [nextIdx_prevIdx (by omega : 3 ≤ 29)]⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.1⟩
      have hz_in_L3 : some z ∈ Finset.univ \ C.verts ∪
          (Finset.univ.filter (fun a : Fin 29 => H.Adj (some z) (C.f a))).image (fun a => C.f (nextIdx a)) :=
        Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzC⟩)
      have hI_indep : ∀ x ∈ I, ∀ y ∈ I, ¬ H.Adj x y := fun x hx y hy => by
        have hmem : ∀ w ∈ I, w ∈ Finset.univ \ C.verts ∪
            (Finset.univ.filter (fun a : Fin 29 => H.Adj (some z) (C.f a))).image (fun a => C.f (nextIdx a)) := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact hz_in_L3
          · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw'
            exact hS_in_L3 u hu
        exact hL3 x (hmem x hx) y (hmem y hy)
      have hNI_sub : Finset.univ.filter (fun w : Option V => ∃ x ∈ I, H.Adj x w) ⊆ X_idx.image C.f := by
        intro w hw
        obtain ⟨x, hxI, hxw⟩ := (Finset.mem_filter.mp hw).2
        have hwC : w ∈ C.verts := by
          by_contra hw_out
          have hw_L3 : w ∈ Finset.univ \ C.verts ∪
              (Finset.univ.filter (fun a : Fin 29 => H.Adj (some z) (C.f a))).image (fun a => C.f (nextIdx a)) :=
            Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw_out⟩)
          rcases Finset.mem_insert.mp hxI with hxz | hx'
          · rw [hxz] at hxw; exact hdomC (some z) hzC w hw_out hxw
          · obtain ⟨u, hu, hxu⟩ := Finset.mem_image.mp hx'
            rw [← hxu] at hxw; exact hL3 (C.f u) (hS_in_L3 u hu) w hw_L3 hxw
        obtain ⟨j, rfl⟩ := C.mem_verts.mp hwC
        refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        rcases Finset.mem_insert.mp hxI with hxz | hx'
        · rw [hxz] at hxw; exact Or.inl hxw
        · obtain ⟨u, hu, hxu⟩ := Finset.mem_image.mp hx'
          rw [← hxu] at hxw; exact Or.inr ⟨u, hu, hxw⟩
      have hNI_le : (Finset.univ.filter (fun w : Option V => ∃ x ∈ I, H.Adj x w)).card ≤ X_idx.card := by
        have h1 := Finset.card_le_card hNI_sub
        rwa [Finset.card_image_of_injective _ C.inj] at h1
      dsimp only [H] at hNI_le
      have hX_le : 2 * X_idx.card ≤ 27 := by dsimp only [X_idx, S_idx]; have := C.card_verts; omega
      exact delZ_s10_joinK1_absurd_of_hoa_I G hConn z hrest (by omega) hn hLs I hI_indep (by omega) (by omega)
    -- Extract Hamiltonian path `P : Fin 28 → V` of `G - z` from `C₀`
    have hnone_mem : (none : Option V) ∈ C₀.verts := by
      by_contra hnot
      have := honly_z C₀ none hnot
      cases this
    obtain ⟨i₀, hi₀⟩ := C₀.mem_verts.mp hnone_mem
    let rot : Fin 28 → Fin 29 := fun k => ⟨(i₀.1 + 1 + k.1) % 29, Nat.mod_lt _ (by omega)⟩
    have hrot_inj : Function.Injective rot := fun a b hab => Fin.ext (by
      have h := congrArg Fin.val hab; dsimp [rot] at h
      have h1 : i₀.1 + 1 + a.1 = (if i₀.1 + 1 + a.1 < 29 then i₀.1 + 1 + a.1 else i₀.1 + 1 + a.1 - 29 + 29) := by split_ifs <;> omega
      have ha_lt := a.2; have hb_lt := b.2; have hi_lt := i₀.2; clear h1
      by_cases ha : i₀.1 + 1 + a.1 < 29 <;> by_cases hb : i₀.1 + 1 + b.1 < 29
      · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h; omega
      · rw [Nat.mod_eq_of_lt ha, show i₀.1 + 1 + b.1 = (i₀.1 + 1 + b.1 - 29) + 29 by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h; omega
      · rw [show i₀.1 + 1 + a.1 = (i₀.1 + 1 + a.1 - 29) + 29 by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb] at h; omega
      · rw [show i₀.1 + 1 + a.1 = (i₀.1 + 1 + a.1 - 29) + 29 by omega,
            show i₀.1 + 1 + b.1 = (i₀.1 + 1 + b.1 - 29) + 29 by omega,
            Nat.add_mod_right, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega)
    have hrot_ne : ∀ k : Fin 28, rot k ≠ i₀ := fun k h => by
      have hk := congrArg Fin.val h; dsimp [rot] at hk
      have ha := k.2; have hi := i₀.2
      by_cases ha1 : i₀.1 + 1 + k.1 < 29
      · rw [Nat.mod_eq_of_lt ha1] at hk; omega
      · rw [show i₀.1 + 1 + k.1 = (i₀.1 + 1 + k.1 - 29) + 29 by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hk; omega
    have hP_spec : ∀ k : Fin 28, ∃ v : V, C₀.f (rot k) = some v := fun k => by
      cases hval : C₀.f (rot k) with
      | none => exact absurd (C₀.inj (hval.trans hi₀.symm)) (hrot_ne k)
      | some v => exact ⟨v, rfl⟩
    let P : Fin 28 → V := fun k => (hP_spec k).choose
    have hP_eq : ∀ k : Fin 28, C₀.f (rot k) = some (P k) := fun k => (hP_spec k).choose_spec
    have hP_inj : Function.Injective P := fun a b hab =>
      hrot_inj (C₀.inj (by rw [hP_eq a, hP_eq b, hab]))
    have hz_not_C0 : (some z : Option V) ∉ C₀.verts := fun hm => by
      have hne : (Finset.univ \ C₀.verts).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _),
            Finset.card_univ, hcardH, C₀.card_verts]
        omega
      obtain ⟨w, hw⟩ := hne
      have hw_not := (Finset.mem_sdiff.mp hw).2
      exact hw_not (honly_z C₀ w hw_not ▸ hm)
    have hP_nz : ∀ k : Fin 28, P k ≠ z := fun k hk =>
      hz_not_C0 (C₀.mem_verts.mpr ⟨rot k, hP_eq k ▸ congrArg some hk⟩)
    have hP_adj : ∀ k : Fin 27, G.Adj (P k.castSucc) (P k.succ) := fun k => by
      have hnext : (⟨((rot k.castSucc).1 + 1) % 29, Nat.mod_lt _ (by omega)⟩ : Fin 29) = rot k.succ := by
        apply Fin.ext; dsimp only [rot, Fin.val_castSucc, Fin.val_succ]
        have hk := k.2; have hi := i₀.2
        rw [Nat.mod_add_mod, Nat.add_assoc]
      have hadj := C₀.adj (rot k.castSucc)
      rw [hnext, hP_eq k.castSucc, hP_eq k.succ] at hadj
      exact hadj
    let L := G.neighborFinset z
    let S_sand := Finset.univ.filter (fun k : Fin 28 =>
      0 < k.1 ∧ k.1 + 1 < 28 ∧ P ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩ ∈ L ∧ P ⟨(k.1 + 1) % 28, Nat.mod_lt _ (by omega)⟩ ∈ L)
    obtain ⟨hsP_le3, hP0_deg, hP_ends, hP_consec⟩ :=
      hamPath_delZ_endpoint_L_deg_ge G hConn z hrest hn hdz8 hnotT honly_z hS_le3 P hP_inj hP_nz hP_adj
    let P_rev : Fin 28 → V := fun k => P ⟨27 - k.1, by omega⟩
    have hPrev_inj : Function.Injective P_rev := fun a b hab => Fin.ext (by
      have h := congrArg Fin.val (hP_inj hab); dsimp [P_rev] at h; omega)
    have hPrev_nz : ∀ k : Fin 28, P_rev k ≠ z := fun k => hP_nz _
    have hPrev_adj : ∀ k : Fin 27, G.Adj (P_rev k.castSucc) (P_rev k.succ) := fun k => by
      have h := (hP_adj ⟨26 - k.1, by omega⟩).symm
      convert h using 2 <;> exact Fin.ext (by dsimp [P_rev]; omega)
    obtain ⟨_, hP27_deg_raw, _, _⟩ :=
      hamPath_delZ_endpoint_L_deg_ge G hConn z hrest hn hdz8 hnotT honly_z hS_le3
        P_rev hPrev_inj hPrev_nz hPrev_adj
    have hSrev_eq : (Finset.univ.filter (fun k : Fin 28 =>
        0 < k.1 ∧ k.1 + 1 < 28 ∧ P_rev ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩ ∈ L ∧ P_rev ⟨(k.1 + 1) % 28, Nat.mod_lt _ (by omega)⟩ ∈ L)).card =
        S_sand.card := by
      let rev28 : Fin 28 → Fin 28 := fun k => ⟨27 - k.1, by omega⟩
      have hrev_inj : Function.Injective rev28 := fun a b hab => Fin.ext (by
        have h := congrArg Fin.val hab; dsimp [rev28] at h; omega)
      have himg : S_sand.image rev28 = Finset.univ.filter (fun k : Fin 28 =>
          0 < k.1 ∧ k.1 + 1 < 28 ∧ P_rev ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩ ∈ L ∧ P_rev ⟨(k.1 + 1) % 28, Nat.mod_lt _ (by omega)⟩ ∈ L) := by
        ext k; simp only [Finset.mem_image, S_sand, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, ⟨hj0, hj1, hjm, hjp⟩, rfl⟩
          refine ⟨by dsimp [rev28]; omega, by dsimp [rev28]; omega, ?_, ?_⟩
          · convert hjp using 2; exact Fin.ext (by dsimp [P_rev, rev28]; try rw [Nat.mod_eq_of_lt (by omega)]; omega)
          · convert hjm using 2; exact Fin.ext (by dsimp [P_rev, rev28]; try rw [Nat.mod_eq_of_lt (by omega)]; omega)
        · rintro ⟨hk0, hk1, hkm, hkp⟩
          refine ⟨rev28 k, ⟨by dsimp [rev28]; omega, by dsimp [rev28]; omega, ?_, ?_⟩,
            Fin.ext (by dsimp [rev28]; omega)⟩
          · convert hkp using 2; exact Fin.ext (by dsimp [P_rev, rev28]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
          · convert hkm using 2; exact Fin.ext (by dsimp [P_rev, rev28]; omega)
      rw [← himg, Finset.card_image_of_injective _ hrev_inj]
    have hP27_deg : 7 - S_sand.card ≤ (G.neighborFinset (P ⟨27, by omega⟩) ∩ L).card := by
      rw [← hSrev_eq]; exact hP27_deg_raw
    let I_L : Finset (Fin 28) := Finset.univ.filter (fun k : Fin 28 => P k ∈ L)
    have hIL_bounds : ∀ j ∈ I_L, 2 ≤ j.1 ∧ j.1 ≤ 25 := fun j hj => by
      by_contra hnot; exact hP_ends j (by omega) (Finset.mem_filter.mp hj).2
    let R₀ : Finset (Fin 28) := I_L.filter (fun r => G.Adj (P 0) (P r))
    let L₀ : Finset (Fin 28) := I_L.filter (fun s => G.Adj (P ⟨27, by omega⟩) (P s))
    have hR0_card : R₀.card = (G.neighborFinset (P 0) ∩ L).card := by
      have himg : R₀.image P = G.neighborFinset (P 0) ∩ L := by
        ext v; simp only [Finset.mem_image, R₀, I_L, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_inter, G.mem_neighborFinset]
        constructor
        · rintro ⟨r, ⟨hrL, h0r⟩, rfl⟩; exact ⟨h0r, hrL⟩
        · rintro ⟨h0v, hvL⟩
          have hzv : G.Adj z v := (G.mem_neighborFinset z v).mp hvL
          have hv_nz : v ≠ z := fun h => G.loopless.irrefl z (h ▸ hzv)
          have hPr : Finset.univ.image P = Finset.univ.erase z := by
            refine Finset.eq_of_subset_of_card_le (fun w hw => by
              obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hw
              exact Finset.mem_erase.mpr ⟨hP_nz k, Finset.mem_univ _⟩) ?_
            rw [Finset.card_image_of_injective _ hP_inj, Finset.card_erase_of_mem (Finset.mem_univ z),
                Finset.card_univ, hn]; simp
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (hPr ▸ Finset.mem_erase.mpr ⟨hv_nz, Finset.mem_univ _⟩)
          exact ⟨r, ⟨hvL, h0v⟩, rfl⟩
      rw [← himg, Finset.card_image_of_injective _ hP_inj]
    have hL0_card : L₀.card = (G.neighborFinset (P ⟨27, by omega⟩) ∩ L).card := by
      have himg : L₀.image P = G.neighborFinset (P ⟨27, by omega⟩) ∩ L := by
        ext v; simp only [Finset.mem_image, L₀, I_L, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_inter, G.mem_neighborFinset]
        constructor
        · rintro ⟨s, ⟨hsL, h27s⟩, rfl⟩; exact ⟨h27s, hsL⟩
        · rintro ⟨h27v, hvL⟩
          have hzv : G.Adj z v := (G.mem_neighborFinset z v).mp hvL
          have hv_nz : v ≠ z := fun h => G.loopless.irrefl z (h ▸ hzv)
          have hPr : Finset.univ.image P = Finset.univ.erase z := by
            refine Finset.eq_of_subset_of_card_le (fun w hw => by
              obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hw
              exact Finset.mem_erase.mpr ⟨hP_nz k, Finset.mem_univ _⟩) ?_
            rw [Finset.card_image_of_injective _ hP_inj, Finset.card_erase_of_mem (Finset.mem_univ z),
                Finset.card_univ, hn]; simp
          obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (hPr ▸ Finset.mem_erase.mpr ⟨hv_nz, Finset.mem_univ _⟩)
          exact ⟨s, ⟨hvL, h27v⟩, rfl⟩
      rw [← himg, Finset.card_image_of_injective _ hP_inj]
    have hR0_prop : ∀ (r : Fin 28) (hr : r ∈ R₀),
        4 ≤ (G.neighborFinset (P ⟨r.1 - 1, by have := (hIL_bounds r (Finset.mem_filter.mp hr).1).1; omega⟩) ∩ L).card ∧
        P ⟨r.1 - 2, by have := (hIL_bounds r (Finset.mem_filter.mp hr).1).1; omega⟩ ∉ L := by
      intro r hr
      have hrI := (Finset.mem_filter.mp hr).1
      have h0r := (Finset.mem_filter.mp hr).2
      have hr_bnd := hIL_bounds r hrI
      let P_r : Fin 28 → V := fun k => if h : k.1 < r.1 then P ⟨r.1 - 1 - k.1, by omega⟩ else P k
      have hPr_inj : Function.Injective P_r := fun a b hab => by
        dsimp only [P_r] at hab
        by_cases ha : a.1 < r.1 <;> by_cases hb : b.1 < r.1
        · rw [dif_pos ha, dif_pos hb] at hab
          have h := congrArg Fin.val (hP_inj hab); dsimp at h; exact Fin.ext (by omega)
        · rw [dif_pos ha, dif_neg hb] at hab
          have h := congrArg Fin.val (hP_inj hab); dsimp at h; omega
        · rw [dif_neg ha, dif_pos hb] at hab
          have h := congrArg Fin.val (hP_inj hab); dsimp at h; omega
        · rw [dif_neg ha, dif_neg hb] at hab
          exact hP_inj hab
      have hPr_nz : ∀ k, P_r k ≠ z := fun k => by dsimp only [P_r]; split_ifs <;> exact hP_nz _
      have hPr_adj : ∀ k : Fin 27, G.Adj (P_r k.castSucc) (P_r k.succ) := fun k => by
        have hk27 := k.2
        dsimp only [P_r]; simp only [Fin.val_castSucc, Fin.val_succ]
        by_cases hk1 : k.1 + 1 < r.1
        · rw [dif_pos (by omega), dif_pos hk1]
          have h := (hP_adj ⟨r.1 - 2 - k.1, by omega⟩).symm
          have ha : (⟨r.1 - 1 - k.1, by omega⟩ : Fin 28) = (⟨r.1 - 2 - k.1, by omega⟩ : Fin 27).succ := Fin.ext (by simp; omega)
          have hb : (⟨r.1 - 1 - (k.1 + 1), by omega⟩ : Fin 28) = (⟨r.1 - 2 - k.1, by omega⟩ : Fin 27).castSucc := Fin.ext (by simp; omega)
          rw [ha, hb]; exact h
        · by_cases hk_lt : k.1 < r.1
          · rw [dif_pos hk_lt, dif_neg hk1]
            have ha : (⟨r.1 - 1 - k.1, by omega⟩ : Fin 28) = 0 := Fin.ext (by dsimp; omega)
            have hb : k.succ = r := Fin.ext (by simp; omega)
            rw [ha, hb]; exact h0r
          · rw [dif_neg hk_lt, dif_neg (by omega)]
            exact hP_adj k
      obtain ⟨hsPr, hPr0_deg, hPr_ends, _⟩ :=
        hamPath_delZ_endpoint_L_deg_ge G hConn z hrest hn hdz8 hnotT honly_z hS_le3
          P_r hPr_inj hPr_nz hPr_adj
      have hP_r0 : P_r 0 = P ⟨r.1 - 1, by omega⟩ := by dsimp [P_r]; rw [dif_pos (by omega)]
      have hP_r1 : P_r ⟨1, by omega⟩ = P ⟨r.1 - 2, by omega⟩ := by dsimp [P_r]; rw [dif_pos (by omega)]
      change 7 - _ ≤ (G.neighborFinset (P_r 0) ∩ L).card at hPr0_deg
      exact ⟨by rw [← hP_r0]; omega, by rw [← hP_r1]; exact hPr_ends ⟨1, by omega⟩ (Or.inl (by dsimp; omega))⟩
    have hL0_prop : ∀ (s : Fin 28) (hs : s ∈ L₀),
        4 ≤ (G.neighborFinset (P ⟨s.1 + 1, by have := (hIL_bounds s (Finset.mem_filter.mp hs).1).2; omega⟩) ∩ L).card ∧
        P ⟨s.1 + 2, by have := (hIL_bounds s (Finset.mem_filter.mp hs).1).2; omega⟩ ∉ L := by
      intro s hs
      have hsI := (Finset.mem_filter.mp hs).1
      have h27s := (Finset.mem_filter.mp hs).2
      have hs_bnd := hIL_bounds s hsI
      let Q_s : Fin 28 → V := fun k =>
        if h : k.1 < 27 - s.1 then P ⟨s.1 + 1 + k.1, by omega⟩ else P ⟨27 - k.1, by omega⟩
      have hQs_inj : Function.Injective Q_s := fun a b hab => by
        dsimp only [Q_s] at hab
        by_cases ha : a.1 < 27 - s.1 <;> by_cases hb : b.1 < 27 - s.1
        · rw [dif_pos ha, dif_pos hb] at hab
          have h := congrArg Fin.val (hP_inj hab); dsimp at h; exact Fin.ext (by omega)
        · rw [dif_pos ha, dif_neg hb] at hab
          have h := congrArg Fin.val (hP_inj hab); dsimp at h; omega
        · rw [dif_neg ha, dif_pos hb] at hab
          have h := congrArg Fin.val (hP_inj hab); dsimp at h; omega
        · rw [dif_neg ha, dif_neg hb] at hab
          have h := congrArg Fin.val (hP_inj hab); dsimp at h; exact Fin.ext (by omega)
      have hQs_nz : ∀ k, Q_s k ≠ z := fun k => by dsimp only [Q_s]; split_ifs <;> exact hP_nz _
      have hQs_adj : ∀ k : Fin 27, G.Adj (Q_s k.castSucc) (Q_s k.succ) := fun k => by
        have hk27 := k.2
        dsimp only [Q_s]; simp only [Fin.val_castSucc, Fin.val_succ]
        by_cases hk1 : k.1 + 1 < 27 - s.1
        · rw [dif_pos (by omega), dif_pos hk1]
          have h := hP_adj ⟨s.1 + 1 + k.1, by omega⟩
          have ha : (⟨s.1 + 1 + k.1, by omega⟩ : Fin 28) = (⟨s.1 + 1 + k.1, by omega⟩ : Fin 27).castSucc := Fin.ext (by simp)
          have hb : (⟨s.1 + 1 + (k.1 + 1), by omega⟩ : Fin 28) = (⟨s.1 + 1 + k.1, by omega⟩ : Fin 27).succ := Fin.ext (by simp; omega)
          rw [ha, hb]; exact h
        · by_cases hk_lt : k.1 < 27 - s.1
          · rw [dif_pos hk_lt, dif_neg hk1]
            have ha : (⟨s.1 + 1 + k.1, by omega⟩ : Fin 28) = ⟨27, by omega⟩ := Fin.ext (by dsimp; omega)
            have hb : (⟨27 - (k.1 + 1), by omega⟩ : Fin 28) = s := Fin.ext (by dsimp; omega)
            rw [ha, hb]; exact h27s
          · rw [dif_neg hk_lt, dif_neg (by omega)]
            have h := (hP_adj ⟨26 - k.1, by omega⟩).symm
            have hk_ge : 27 - s.1 ≤ k.1 := Nat.le_of_not_lt hk_lt
            have ha : (⟨27 - k.1, by omega⟩ : Fin 28) = (⟨26 - k.1, by omega⟩ : Fin 27).succ := Fin.ext (by simp only [Fin.val_succ, Fin.val_mk]; omega)
            have hb : (⟨27 - (k.1 + 1), by omega⟩ : Fin 28) = (⟨26 - k.1, by omega⟩ : Fin 27).castSucc := Fin.ext (by simp only [Fin.val_castSucc, Fin.val_mk]; try omega)
            rw [ha, hb]; exact h
      obtain ⟨hsQs, hQs0_deg, hQs_ends, _⟩ :=
        hamPath_delZ_endpoint_L_deg_ge G hConn z hrest hn hdz8 hnotT honly_z hS_le3
          Q_s hQs_inj hQs_nz hQs_adj
      have hQs0 : Q_s 0 = P ⟨s.1 + 1, by omega⟩ := by dsimp [Q_s]; rw [dif_pos (by omega)]
      have hQs1 : Q_s ⟨1, by omega⟩ = P ⟨s.1 + 2, by omega⟩ := by dsimp [Q_s]; rw [dif_pos (by omega)]
      change 7 - _ ≤ (G.neighborFinset (Q_s 0) ∩ L).card at hQs0_deg
      exact ⟨by rw [← hQs0]; omega, by rw [← hQs1]; exact hQs_ends ⟨1, by omega⟩ (Or.inl (by dsimp; omega))⟩
    let prevL : Fin 28 → Fin 28 := fun r => ⟨(r.1 + 27) % 28, Nat.mod_lt _ (by omega)⟩
    let nextL : Fin 28 → Fin 28 := fun s => ⟨(s.1 + 1) % 28, Nat.mod_lt _ (by omega)⟩
    have hprevL_val : ∀ r ∈ R₀, (prevL r).1 = r.1 - 1 := fun r hr => by
      have := (hIL_bounds r (Finset.mem_filter.mp hr).1).1
      dsimp [prevL]; rw [show r.1 + 27 = (r.1 - 1) + 28 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hnextL_val : ∀ s ∈ L₀, (nextL s).1 = s.1 + 1 := fun s hs => by
      have := (hIL_bounds s (Finset.mem_filter.mp hs).1).2
      dsimp [nextL]; exact Nat.mod_eq_of_lt (by omega)
    let Idx_R := R₀.image prevL
    let Idx_L := L₀.image nextL
    have hIdxR_card : Idx_R.card = R₀.card := Finset.card_image_of_injective _ (fun a b hab => Fin.ext (by
      have h := congrArg Fin.val hab; dsimp [prevL] at h
      have ha := a.2; have hb := b.2
      rcases (by omega : a.1 = 0 ∨ 0 < a.1) with ha0 | ha0 <;>
      rcases (by omega : b.1 = 0 ∨ 0 < b.1) with hb0 | hb0
      · omega
      · rw [show (a.1 + 27) % 28 = 27 by omega, show b.1 + 27 = (b.1 - 1) + 28 by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h; omega
      · rw [show a.1 + 27 = (a.1 - 1) + 28 by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega), show (b.1 + 27) % 28 = 27 by omega] at h; omega
      · rw [show a.1 + 27 = (a.1 - 1) + 28 by omega, show b.1 + 27 = (b.1 - 1) + 28 by omega,
            Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)] at h; omega))
    have hIdxL_card : Idx_L.card = L₀.card := Finset.card_image_of_injective _ (fun a b hab => Fin.ext (by
      have h := congrArg Fin.val hab; dsimp [nextL] at h
      have ha := a.2; have hb := b.2
      rcases (by omega : a.1 < 27 ∨ a.1 = 27) with ha1 | ha1 <;>
      rcases (by omega : b.1 < 27 ∨ b.1 = 27) with hb1 | hb1
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
      · rw [Nat.mod_eq_of_lt (by omega), show (b.1 + 1) % 28 = 0 by omega] at h; omega
      · rw [show (a.1 + 1) % 28 = 0 by omega, Nat.mod_eq_of_lt (by omega)] at h; omega
      · omega))
    have hIdx_disj_RL : Disjoint Idx_R Idx_L := Finset.disjoint_left.mpr fun k hkR hkL => by
      obtain ⟨r, hr, hkr⟩ := Finset.mem_image.mp hkR
      obtain ⟨s, hs, hks⟩ := Finset.mem_image.mp hkL
      have hrv := hprevL_val r hr; have hsv := hnextL_val s hs
      have hr_bnd := hIL_bounds r (Finset.mem_filter.mp hr).1
      have hs_bnd := hIL_bounds s (Finset.mem_filter.mp hs).1
      have hkeq : r.1 - 1 = s.1 + 1 := by
        have h1 := congrArg Fin.val hkr; have h2 := congrArg Fin.val hks; omega
      have hno2 := (hR0_prop r hr).2
      have hsL : P s ∈ L := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
      exact hno2 (by convert hsL using 2; exact Fin.ext (by try dsimp; omega))
    have hIdx_disj_S : Disjoint (Idx_R ∪ Idx_L) S_sand := Finset.disjoint_left.mpr fun k hk hkS => by
      obtain ⟨hk_gt, hk_lt, hkm, hkp⟩ := (Finset.mem_filter.mp hkS).2
      rcases Finset.mem_union.mp hk with hkR | hkL
      · obtain ⟨r, hr, hkr⟩ := Finset.mem_image.mp hkR
        have hrv := hprevL_val r hr
        have hr_bnd := hIL_bounds r (Finset.mem_filter.mp hr).1
        have hkeq : k.1 = r.1 - 1 := by have := congrArg Fin.val hkr; omega
        exact (hR0_prop r hr).2 (by convert hkm using 2; exact Fin.ext (by try dsimp; omega))
      · obtain ⟨s, hs, hks⟩ := Finset.mem_image.mp hkL
        have hsv := hnextL_val s hs
        have hs_bnd := hIL_bounds s (Finset.mem_filter.mp hs).1
        have hkeq : k.1 = s.1 + 1 := by have := congrArg Fin.val hks; omega
        exact (hL0_prop s hs).2 (by convert hkp using 2; exact Fin.ext (by try dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega))
    let Idx_0 : Finset (Fin 28) := {0, ⟨27, by omega⟩}
    have hIdx_disj_0 : Disjoint Idx_0 (Idx_R ∪ Idx_L ∪ S_sand) := Finset.disjoint_left.mpr fun k hk0 hk => by
      simp only [Idx_0, Finset.mem_insert, Finset.mem_singleton] at hk0
      rcases Finset.mem_union.mp hk with hkRL | hkS
      · rcases Finset.mem_union.mp hkRL with hkR | hkL
        · obtain ⟨r, hr, hkr⟩ := Finset.mem_image.mp hkR
          have hrv := hprevL_val r hr
          have := (hIL_bounds r (Finset.mem_filter.mp hr).1).1
          have := (hIL_bounds r (Finset.mem_filter.mp hr).1).2
          have := congrArg Fin.val hkr
          rcases hk0 with rfl | rfl <;> dsimp at * <;> omega
        · obtain ⟨s, hs, hks⟩ := Finset.mem_image.mp hkL
          have hsv := hnextL_val s hs
          have := (hIL_bounds s (Finset.mem_filter.mp hs).1).1
          have := (hIL_bounds s (Finset.mem_filter.mp hs).1).2
          have := congrArg Fin.val hks
          rcases hk0 with rfl | rfl <;> dsimp at * <;> omega
      · obtain ⟨hk_gt, hk_lt, _⟩ := (Finset.mem_filter.mp hkS).2
        rcases hk0 with rfl | rfl <;> dsimp at * <;> omega
    let AllIdx := Idx_0 ∪ Idx_R ∪ Idx_L ∪ S_sand
    let EndSet := AllIdx.image P
    let T := Finset.univ \ insert z L
    have hEnd_sub_T : EndSet ⊆ T := fun v hv => by
      obtain ⟨k, hkAll, rfl⟩ := Finset.mem_image.mp hv
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
      rcases Finset.mem_insert.mp hmem with hkz | hkL
      · exact hP_nz k hkz
      · have hdisj_union : k ∈ Idx_0 ∨ k ∈ Idx_R ∨ k ∈ Idx_L ∨ k ∈ S_sand := by
          dsimp only [AllIdx] at hkAll
          rcases Finset.mem_union.mp hkAll with h012 | hkS
          · rcases Finset.mem_union.mp h012 with h01 | hkL'
            · rcases Finset.mem_union.mp h01 with hk0 | hkR
              · exact Or.inl hk0
              · exact Or.inr (Or.inl hkR)
            · exact Or.inr (Or.inr (Or.inl hkL'))
          · exact Or.inr (Or.inr (Or.inr hkS))
        rcases hdisj_union with hk0 | hkR | hkL' | hkS
        · simp only [Idx_0, Finset.mem_insert, Finset.mem_singleton] at hk0
          rcases hk0 with rfl | rfl
          · exact hP_ends 0 (Or.inl (by decide)) hkL
          · exact hP_ends ⟨27, by omega⟩ (Or.inr (by try dsimp; omega)) hkL
        · obtain ⟨r, hr, hkr⟩ := Finset.mem_image.mp hkR
          have hrv := hprevL_val r hr; have hr_bnd := hIL_bounds r (Finset.mem_filter.mp hr).1
          have hkeq : k.1 = r.1 - 1 := by have := congrArg Fin.val hkr; omega
          have hrL : P r ∈ L := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
          exact hP_consec ⟨r.1 - 1, by omega⟩ ⟨by convert hkL using 2; exact Fin.ext (by try simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_mk]; try dsimp; omega),
            by convert hrL using 2; exact Fin.ext (by try simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_mk]; try dsimp; omega)⟩
        · obtain ⟨s, hs, hks⟩ := Finset.mem_image.mp hkL'
          have hsv := hnextL_val s hs; have hs_bnd := hIL_bounds s (Finset.mem_filter.mp hs).1
          have hkeq : k.1 = s.1 + 1 := by have := congrArg Fin.val hks; omega
          have hsL : P s ∈ L := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
          exact hP_consec ⟨s.1, by omega⟩ ⟨by convert hsL using 2; exact Fin.ext (by try simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_mk]; try dsimp; omega),
            by convert hkL using 2; exact Fin.ext (by try simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_mk]; try dsimp; omega)⟩
        · obtain ⟨hk_gt, hk_lt, hkm, _⟩ := (Finset.mem_filter.mp hkS).2
          exact hP_consec ⟨k.1 - 1, by omega⟩ ⟨hkm, by convert hkL using 2; exact Fin.ext (by try simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_mk]; try dsimp; omega)⟩
    have hLHS_lb : 46 ≤ ∑ u ∈ EndSet, (G.neighborFinset u ∩ L).card := by
      have hsum_idx : ∑ u ∈ EndSet, (G.neighborFinset u ∩ L).card =
          ∑ k ∈ AllIdx, (G.neighborFinset (P k) ∩ L).card := Finset.sum_image (fun a _ b _ h => hP_inj h)
      rw [hsum_idx]
      have hd1 : Disjoint (Idx_0 ∪ Idx_R ∪ Idx_L) S_sand :=
        Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
          ⟨(hIdx_disj_0.mono_right (Finset.subset_union_right)),
           (hIdx_disj_S.mono_left (Finset.subset_union_left))⟩,
          (hIdx_disj_S.mono_left (Finset.subset_union_right))⟩
      have hd2 : Disjoint (Idx_0 ∪ Idx_R) Idx_L :=
        Finset.disjoint_union_left.mpr
          ⟨hIdx_disj_0.mono_right (Finset.subset_union_right.trans Finset.subset_union_left),
           hIdx_disj_RL⟩
      have hd3 : Disjoint Idx_0 Idx_R :=
        hIdx_disj_0.mono_right (Finset.subset_union_left.trans Finset.subset_union_left)
      dsimp only [AllIdx]
      rw [Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_union hd3]
      have hS0 : ∑ k ∈ Idx_0, (G.neighborFinset (P k) ∩ L).card =
          (G.neighborFinset (P 0) ∩ L).card + (G.neighborFinset (P ⟨27, by omega⟩) ∩ L).card :=
        Finset.sum_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      have hSR : 4 * R₀.card ≤ ∑ k ∈ Idx_R, (G.neighborFinset (P k) ∩ L).card := by
        rw [Finset.sum_image (fun a ha b hb hab => by
          have := hprevL_val a ha; have := hprevL_val b hb
          have := (hIL_bounds a (Finset.mem_filter.mp ha).1).1
          have := (hIL_bounds b (Finset.mem_filter.mp hb).1).1
          have := congrArg Fin.val hab; exact Fin.ext (by omega))]
        calc 4 * R₀.card = ∑ _r ∈ R₀, 4 := by simp [Nat.mul_comm]
          _ ≤ ∑ r ∈ R₀, (G.neighborFinset (P (prevL r)) ∩ L).card := Finset.sum_le_sum fun r hr => by
              have hrp := (hR0_prop r hr).1
              have hrv := hprevL_val r hr
              rw [show prevL r = ⟨r.1 - 1, by have := (hIL_bounds r (Finset.mem_filter.mp hr).1).1; omega⟩ from Fin.ext hrv]; exact hrp
      have hSL : 4 * L₀.card ≤ ∑ k ∈ Idx_L, (G.neighborFinset (P k) ∩ L).card := by
        rw [Finset.sum_image (fun a ha b hb hab => by
          have := hnextL_val a ha; have := hnextL_val b hb
          have := (hIL_bounds a (Finset.mem_filter.mp ha).1).2
          have := (hIL_bounds b (Finset.mem_filter.mp hb).1).2
          have := congrArg Fin.val hab; exact Fin.ext (by omega))]
        calc 4 * L₀.card = ∑ _s ∈ L₀, 4 := by simp [Nat.mul_comm]
          _ ≤ ∑ s ∈ L₀, (G.neighborFinset (P (nextL s)) ∩ L).card := Finset.sum_le_sum fun s hs => by
              have hsp := (hL0_prop s hs).1
              have hsv := hnextL_val s hs
              rw [show nextL s = ⟨s.1 + 1, by have := (hIL_bounds s (Finset.mem_filter.mp hs).1).2; omega⟩ from Fin.ext hsv]; exact hsp
      have hSS : 2 * S_sand.card ≤ ∑ k ∈ S_sand, (G.neighborFinset (P k) ∩ L).card := by
        calc 2 * S_sand.card = ∑ _k ∈ S_sand, 2 := by simp [Nat.mul_comm]
          _ ≤ ∑ k ∈ S_sand, (G.neighborFinset (P k) ∩ L).card := Finset.sum_le_sum fun k hk => by
              obtain ⟨hk_gt, hk_lt, hkm, hkp⟩ := (Finset.mem_filter.mp hk).2
              have hne_mp : P ⟨k.1 - 1, by omega⟩ ≠ P ⟨k.1 + 1, by omega⟩ := fun h => by
                have := congrArg Fin.val (hP_inj h); dsimp at this; omega
              have hsub2 : ({P ⟨k.1 - 1, by omega⟩, P ⟨k.1 + 1, by omega⟩} : Finset V) ⊆
                  G.neighborFinset (P k) ∩ L := fun w hw => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl
                · refine Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ?_, hkm⟩
                  have h := (hP_adj ⟨k.1 - 1, by omega⟩).symm
                  have ha : P ⟨k.1 - 1, by omega⟩ = P (⟨k.1 - 1, by omega⟩ : Fin 27).castSucc := congrArg P (Fin.ext (by simp))
                  have hb : P k = P (⟨k.1 - 1, by omega⟩ : Fin 27).succ := congrArg P (Fin.ext (by simp; omega))
                  rw [ha, hb]; exact h
                · refine Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ?_, by convert hkp using 2; exact Fin.ext (by dsimp; exact (Nat.mod_eq_of_lt (by omega)).symm)⟩
                  have h := hP_adj ⟨k.1, by omega⟩
                  have ha : P ⟨k.1 + 1, by omega⟩ = P (⟨k.1, by omega⟩ : Fin 27).succ := congrArg P (Fin.ext (by simp))
                  have hb : P k = P (⟨k.1, by omega⟩ : Fin 27).castSucc := congrArg P (Fin.ext (by simp))
                  rw [ha, hb]; exact h
              have hc := Finset.card_le_card hsub2
              rw [Finset.card_pair hne_mp] at hc; exact hc
      change S_sand.card ≤ 3 at hsP_le3
      change 7 - S_sand.card ≤ (G.neighborFinset (P 0) ∩ L).card at hP0_deg
      have hi_lb : 2 * (7 - S_sand.card) ≤ ∑ k ∈ Idx_0, (G.neighborFinset (P k) ∩ L).card := by rw [hS0]; omega
      omega
    have hRHS_ub : ∑ u ∈ EndSet, (G.neighborFinset u ∩ L).card ≤ 42 := by
      have hdc : ∑ u ∈ EndSet, (G.neighborFinset u ∩ L).card =
          ∑ v ∈ L, (G.neighborFinset v ∩ EndSet).card := by
        have h1 : ∀ u ∈ EndSet, (G.neighborFinset u ∩ L).card =
            ∑ v ∈ L, (if G.Adj u v then 1 else 0) := fun u _ => by
          rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
          have heq : G.neighborFinset u ∩ L = L.filter (fun v => G.Adj u v) := by
            ext v; simp [Finset.mem_inter, Finset.mem_filter, G.mem_neighborFinset, and_comm]
          rw [heq, Finset.sum_filter]
        have h2 : ∀ v ∈ L, (G.neighborFinset v ∩ EndSet).card =
            ∑ u ∈ EndSet, (if G.Adj u v then 1 else 0) := fun v _ => by
          rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
          have heq : G.neighborFinset v ∩ EndSet = EndSet.filter (fun u => G.Adj u v) := by
            ext u; simp [Finset.mem_inter, Finset.mem_filter, G.mem_neighborFinset, adj_comm, and_comm]
          rw [heq, Finset.sum_filter]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl h2]
      rw [hdc]
      have hL_eq : L = A_L ∪ B_L := (Finset.eq_of_subset_of_card_le hAB_sub (by
        rw [Finset.card_union_of_disjoint hdisjAB, hA3, hB5, G.card_neighborFinset_eq_degree, hdz8])).symm
      have hA_ub : ∀ a ∈ A_L, (G.neighborFinset a ∩ EndSet).card ≤ 4 := fun a ha => by
        have hsub : insert z B_L ⊆ G.neighborFinset a ∩ insert z L := fun w hw => by
          rcases Finset.mem_insert.mp hw with hwz | hwB
          · rw [hwz]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a z).mpr
              ((G.mem_neighborFinset z a).mp (hAB_sub (Finset.mem_union_left _ ha))).symm,
              Finset.mem_insert_self _ _⟩
          · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a w).mpr (hK35 a ha w hwB),
              Finset.mem_insert_of_mem (hAB_sub (Finset.mem_union_right _ hwB))⟩
        have hz_not_B : z ∉ B_L := fun hzB =>
          G.loopless.irrefl z ((G.mem_neighborFinset z z).mp (hAB_sub (Finset.mem_union_right _ hzB)))
        have hc6 : (insert z B_L).card = 6 := by rw [Finset.card_insert_of_notMem hz_not_B, hB5]
        have hle1 : (G.neighborFinset a ∩ insert z L).card ≥ 6 := hc6 ▸ Finset.card_le_card hsub
        have hdisj_zL : Disjoint (G.neighborFinset a ∩ EndSet) (G.neighborFinset a ∩ insert z L) :=
          Finset.disjoint_left.mpr fun w h1 h2 =>
            (Finset.mem_sdiff.mp (hEnd_sub_T (Finset.mem_inter.mp h1).2)).2 (Finset.mem_inter.mp h2).2
        have hun : (G.neighborFinset a ∩ EndSet) ∪ (G.neighborFinset a ∩ insert z L) ⊆ G.neighborFinset a :=
          Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
        have hc_all := Finset.card_le_card hun
        rw [Finset.card_union_of_disjoint hdisj_zL, G.card_neighborFinset_eq_degree,
            hL_deg10 a (hAB_sub (Finset.mem_union_left _ ha))] at hc_all
        omega
      have hB_ub : ∀ b ∈ B_L, (G.neighborFinset b ∩ EndSet).card ≤ 6 := fun b hb => by
        have hsub : insert z A_L ⊆ G.neighborFinset b ∩ insert z L := fun w hw => by
          rcases Finset.mem_insert.mp hw with hwz | hwA
          · rw [hwz]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b z).mpr
              ((G.mem_neighborFinset z b).mp (hAB_sub (Finset.mem_union_right _ hb))).symm,
              Finset.mem_insert_self _ _⟩
          · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b w).mpr (hK35 w hwA b hb).symm,
              Finset.mem_insert_of_mem (hAB_sub (Finset.mem_union_left _ hwA))⟩
        have hz_not_A : z ∉ A_L := fun hzA =>
          G.loopless.irrefl z ((G.mem_neighborFinset z z).mp (hAB_sub (Finset.mem_union_left _ hzA)))
        have hc4 : (insert z A_L).card = 4 := by rw [Finset.card_insert_of_notMem hz_not_A, hA3]
        have hle1 : (G.neighborFinset b ∩ insert z L).card ≥ 4 := hc4 ▸ Finset.card_le_card hsub
        have hdisj_zL : Disjoint (G.neighborFinset b ∩ EndSet) (G.neighborFinset b ∩ insert z L) :=
          Finset.disjoint_left.mpr fun w h1 h2 =>
            (Finset.mem_sdiff.mp (hEnd_sub_T (Finset.mem_inter.mp h1).2)).2 (Finset.mem_inter.mp h2).2
        have hun : (G.neighborFinset b ∩ EndSet) ∪ (G.neighborFinset b ∩ insert z L) ⊆ G.neighborFinset b :=
          Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
        have hc_all := Finset.card_le_card hun
        rw [Finset.card_union_of_disjoint hdisj_zL, G.card_neighborFinset_eq_degree,
            hL_deg10 b (hAB_sub (Finset.mem_union_right _ hb))] at hc_all
        omega
      rw [hL_eq, Finset.sum_union hdisjAB]
      have hSA : ∑ a ∈ A_L, (G.neighborFinset a ∩ EndSet).card ≤ 12 := by
        calc ∑ a ∈ A_L, (G.neighborFinset a ∩ EndSet).card ≤ ∑ _a ∈ A_L, 4 := Finset.sum_le_sum hA_ub
          _ = 12 := by simp [hA3]
      have hSB : ∑ b ∈ B_L, (G.neighborFinset b ∩ EndSet).card ≤ 30 := by
        calc ∑ b ∈ B_L, (G.neighborFinset b ∩ EndSet).card ≤ ∑ _b ∈ B_L, 6 := Finset.sum_le_sum hB_ub
          _ = 30 := by simp [hB5]
      omega
    omega

/-! ### Section 3: Unconditional `s = 10` Closure (`Residual190_s10 = 0`) -/

/-- Closes `s = 10, n = 29, IsOneTough (G - z), G.degree z = 8`. -/
theorem delZ_s10_dz8_close [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V)
    (hrest : ∀ v : V, v ≠ z → 10 ≤ G.degree v)
    (hdz8 : G.degree z = 8)
    (hn : Fintype.card V = 29)
    (htough : IsOneTough (G.induce {v : V | v ≠ z}))
    (hLs : Ls G < 2 * (10 : ℝ)) :
    IsTraceable G := by
  classical
  let L_set : Finset V := Finset.univ.filter (fun v : V => v ≠ z ∧ G.Adj z v ∧ G.degree v = 10)
  by_cases hL7 : L_set.card ≤ 7
  · exact delZ_s_sub1_close_le7 G hConn z (s := 10) (by omega) (by omega) hrest hn htough hLs hL7
  · by_contra hnotT
    let G' := G.induce {v : V | v ≠ z}
    let L' : Finset ({v : V | v ≠ z} : Set V) :=
      Finset.univ.filter (fun v : ({v : V | v ≠ z} : Set V) => G'.degree v = 9)
    have hL'_iff : ∀ v : ({v : V | v ≠ z} : Set V), v ∈ L' ↔ G.Adj z v.1 ∧ G.degree v.1 = 10 := fun v => by
      rw [Finset.mem_filter]
      have hdeg : G'.degree v + (if G.Adj z v.1 then 1 else 0) = G.degree v.1 := by
        have hsub : (G'.neighborFinset v).image Subtype.val = (G.neighborFinset v.1).erase z := by
          ext w; simp only [Finset.mem_image, G'.mem_neighborFinset, Finset.mem_erase, G.mem_neighborFinset]
          exact ⟨fun ⟨u, hu, hwu⟩ => ⟨hwu ▸ u.2, hwu ▸ hu⟩, fun ⟨hwz, hvw⟩ => ⟨⟨w, hwz⟩, hvw, rfl⟩⟩
        have hc := Finset.card_image_of_injective (G'.neighborFinset v) Subtype.val_injective
        rw [hsub, G'.card_neighborFinset_eq_degree] at hc
        rw [← G.card_neighborFinset_eq_degree]
        by_cases hzv : G.Adj z v.1
        · rw [if_pos hzv]
          rw [Finset.card_erase_of_mem ((G.mem_neighborFinset v.1 z).mpr hzv.symm)] at hc
          have hpos : 0 < (G.neighborFinset v.1).card :=
            Finset.card_pos.mpr ⟨z, (G.mem_neighborFinset v.1 z).mpr hzv.symm⟩
          omega
        · rw [if_neg hzv]
          rw [Finset.erase_eq_of_notMem (fun h => hzv ((G.mem_neighborFinset v.1 z).mp h).symm)] at hc
          omega
      have h10 := hrest v.1 v.2
      simp only [Finset.mem_univ, true_and]
      constructor
      · intro h9; split_ifs at hdeg with hzv <;> [exact ⟨hzv, by omega⟩; omega]
      · rintro ⟨hzv, h10'⟩; rw [if_pos hzv] at hdeg; omega
    have hL'_eq_L : L'.image Subtype.val = L_set := by
      ext v; simp only [Finset.mem_image, L_set, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨w, hw, rfl⟩; obtain ⟨hz, hd⟩ := (hL'_iff w).mp hw; exact ⟨w.2, hz, hd⟩
      · rintro ⟨hvz, hz, hd⟩; exact ⟨⟨v, hvz⟩, (hL'_iff ⟨v, hvz⟩).mpr ⟨hz, hd⟩, rfl⟩
    have hL'_sub : L'.image Subtype.val ⊆ G.neighborFinset z := fun v hv => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      exact (G.mem_neighborFinset z w.1).mpr ((hL'_iff w).mp hw).1
    have hL'_card : L'.card = 8 := by
      have hc1 : L'.card = L_set.card := by
        rw [← hL'_eq_L, Finset.card_image_of_injective _ Subtype.val_injective]
      have hc2 : L_set.card ≤ 8 := by
        rw [← hL'_eq_L]
        have := Finset.card_le_card hL'_sub
        rw [Finset.card_image_of_injective _ Subtype.val_injective] at this ⊢
        rw [G.card_neighborFinset_eq_degree, hdz8] at this
        exact this
      omega
    have hL_eq_nbr : L_set = G.neighborFinset z := by
      refine Finset.eq_of_subset_of_card_le (hL'_eq_L ▸ hL'_sub) ?_
      rw [G.card_neighborFinset_eq_degree, hdz8, ← hL'_eq_L, Finset.card_image_of_injective _ Subtype.val_injective]
      omega
    have hL_deg10 : ∀ v ∈ G.neighborFinset z, G.degree v = 10 := fun v hv => by
      rw [← hL_eq_nbr] at hv
      exact (Finset.mem_filter.mp hv).2.2.2
    have hclose_window : ∀ (H : SimpleGraph ({v : V | v ≠ z} : Set V)) [DecidableRel H.Adj],
        (∀ u v, G'.Adj u v → H.Adj u v) →
        IsEmpty (CycleVec H (Fintype.card ({v : V | v ≠ z} : Set V))) →
        (∀ x y w : ({v : V | v ≠ z} : Set V), x ≠ y → x ≠ w → y ≠ w →
          ¬ H.Adj x y → ¬ H.Adj x w → ¬ H.Adj y w →
          28 ≤ H.degree x + H.degree y + H.degree w) → False :=
      fun H _ hsub hnoHam hsig => by
        obtain ⟨W, S_W, hWne, hdisj, hzW, hzSW, hW_nbr, hW5, hSW_ub⟩ :=
          delZ_s_sub1_window_of_supergraph G z (s := 10) (by omega) hrest hn htough H hsub hnoHam hsig
        exact delZ_absurd_of_hoa_window_s10 G hConn z (Δ := 9)
          (by omega) (by omega) hn hrest hLs W S_W hWne hdisj hzW hzSW hW_nbr
          (by omega) hSW_ub (fun _ _ => hW5)
    have hG'_ge9 : ∀ v : ({v : V | v ≠ z} : Set V), 9 ≤ G'.degree v := delZ_degree_ge G z hrest
    have hG'_ge10_of_not : ∀ v : ({v : V | v ≠ z} : Set V), v ∉ L' → 10 ≤ G'.degree v := fun v hv => by
      have hv9 := hG'_ge9 v
      by_contra hlt
      exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩)
    let F : SimpleGraph L' := G'.comap Subtype.val
    have hF_card : Fintype.card L' = 8 := by rw [Fintype.card_coe, hL'_card]
    rcases alpha2_or_star_or_twoNonEdge_or_K35_of_eq_8 F hF_card with
        hα2 | ⟨a, ⟨b, hba, hnab⟩, hstar⟩ |
        ⟨x₁, y₁, x₂, y₂, hxy₁, hnxy₁, hxy₂, hnxy₂, hx₁x₂, hx₁y₂, hy₁x₂, hy₁y₂, h2ne⟩ |
        ⟨A, B, hA3, hB5, hdisjAB, hK35⟩
    · refine hclose_window G' (fun _ _ h => h) ⟨fun C => hnotT (isTraceable_of_hamCycle_delZ G hConn z C)⟩ ?_
      intro x y w hxy hxw hyw hna1 hna2 hna3
      by_contra hlt
      have hx9 : G'.degree x = 9 := by have := hG'_ge9 x; have := hG'_ge9 y; have := hG'_ge9 w; omega
      have hy9 : G'.degree y = 9 := by have := hG'_ge9 x; have := hG'_ge9 y; have := hG'_ge9 w; omega
      have hw9 : G'.degree w = 9 := by have := hG'_ge9 x; have := hG'_ge9 y; have := hG'_ge9 w; omega
      have hxL : x ∈ L' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx9⟩
      have hyL : y ∈ L' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy9⟩
      have hwL : w ∈ L' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw9⟩
      rcases hα2 ⟨x, hxL⟩ ⟨y, hyL⟩ ⟨w, hwL⟩
          (fun h => hxy (congrArg Subtype.val h))
          (fun h => hxw (congrArg Subtype.val h))
          (fun h => hyw (congrArg Subtype.val h)) with h1 | h2 | h3
      · exact hna1 h1
      · exact hna2 h2
      · exact hna3 h3
    · let Ga : SimpleGraph ({v : V | v ≠ z} : Set V) := {
        Adj := fun u v => G'.Adj u v ∨
          (u = a.1 ∧ v ∈ L' ∧ v ≠ a.1 ∧ ¬ G'.Adj a.1 v) ∨
          (v = a.1 ∧ u ∈ L' ∧ u ≠ a.1 ∧ ¬ G'.Adj a.1 u)
        symm := ⟨fun u v h => by
          rcases h with h | ⟨rfl, h1, h2, h3⟩ | ⟨rfl, h1, h2, h3⟩
          · exact Or.inl h.symm
          · exact Or.inr (Or.inr ⟨rfl, h1, h2, h3⟩)
          · exact Or.inr (Or.inl ⟨rfl, h1, h2, h3⟩)⟩
        loopless := ⟨fun u h => by
          rcases h with h | ⟨rfl, _, h2, _⟩ | ⟨rfl, _, h2, _⟩
          · exact G'.loopless.irrefl u h
          · exact h2 rfl
          · exact h2 rfl⟩ }
      have ha_z : G.Adj z a.1.1 := ((hL'_iff a.1).mp a.2).1
      have hGa_noHam : IsEmpty (CycleVec Ga (Fintype.card ({v : V | v ≠ z} : Set V))) := ⟨fun C => by
        refine hnotT (isTraceable_of_hamCycle_delZ_contractStar G hConn z a.1.1 ha_z Ga
          (fun u v huv => by
            rcases huv with h | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
            · exact Or.inl h
            · exact Or.inr (Or.inl ⟨congrArg Subtype.val h1, ((hL'_iff v).mp h2).1⟩)
            · exact Or.inr (Or.inr ⟨congrArg Subtype.val h1, ((hL'_iff u).mp h2).1⟩))
          C)⟩
      refine hclose_window Ga (fun _ _ h => Or.inl h) hGa_noHam ?_
      have hGa_deg_ge : ∀ v : ({v : V | v ≠ z} : Set V), G'.degree v ≤ Ga.degree v := fun v => by
        rw [← G'.card_neighborFinset_eq_degree, ← Ga.card_neighborFinset_eq_degree]
        exact Finset.card_le_card fun w hw => by
          rw [Ga.mem_neighborFinset]; exact Or.inl ((G'.mem_neighborFinset v w).mp hw)
      have ha_ge10 : 10 ≤ Ga.degree a.1 := by
        have hba' : b.1 ≠ a.1 := fun h => hba (Subtype.ext h)
        have hnb_adj : Ga.Adj a.1 b.1 := Or.inr (Or.inl ⟨rfl, b.2, hba', hnab⟩)
        have hnot_G' : b.1 ∉ G'.neighborFinset a.1 := fun h => hnab ((G'.mem_neighborFinset a.1 b.1).mp h)
        have hsub : insert b.1 (G'.neighborFinset a.1) ⊆ Ga.neighborFinset a.1 := fun w hw => by
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact (Ga.mem_neighborFinset a.1 b.1).mpr hnb_adj
          · exact (Ga.mem_neighborFinset a.1 w).mpr (Or.inl ((G'.mem_neighborFinset a.1 w).mp hw'))
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnot_G', G'.card_neighborFinset_eq_degree, Ga.card_neighborFinset_eq_degree] at hc
        have := hG'_ge9 a.1; omega
      have hnon_adj_ge10 : ∀ v : ({v : V | v ≠ z} : Set V), v ∈ L' → v ≠ a.1 → ¬ G'.Adj a.1 v → 10 ≤ Ga.degree v := by
        intro v hvL hva hna
        have hva_adj : Ga.Adj v a.1 := Or.inr (Or.inr ⟨rfl, hvL, hva, hna⟩)
        have hnot_G' : a.1 ∉ G'.neighborFinset v := fun h => hna ((G'.mem_neighborFinset v a.1).mp h).symm
        have hsub : insert a.1 (G'.neighborFinset v) ⊆ Ga.neighborFinset v := fun w hw => by
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact (Ga.mem_neighborFinset v a.1).mpr hva_adj
          · exact (Ga.mem_neighborFinset v w).mpr (Or.inl ((G'.mem_neighborFinset v w).mp hw'))
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnot_G', G'.card_neighborFinset_eq_degree, Ga.card_neighborFinset_eq_degree] at hc
        have := hG'_ge9 v; omega
      have hGa_lt10_mem : ∀ v : ({v : V | v ≠ z} : Set V), Ga.degree v < 10 →
          ∃ hvL : v ∈ L', G'.Adj a.1 v := fun v hlt => by
        have hG'9 : G'.degree v < 10 := lt_of_le_of_lt (hGa_deg_ge v) hlt
        have hvL : v ∈ L' := by
          by_contra hnot; exact absurd (hG'_ge10_of_not v hnot) (by omega)
        have hva : v ≠ a.1 := fun h => by subst h; omega
        have hadj : G'.Adj a.1 v := by
          by_contra hna; exact absurd (hnon_adj_ge10 v hvL hva hna) (by omega)
        exact ⟨hvL, hadj⟩
      intro x y w hxy hxw hyw hna1 hna2 hna3
      by_contra hlt
      have hmin_all : ∀ u : ({v : V | v ≠ z} : Set V), 9 ≤ Ga.degree u := fun u => (hG'_ge9 u).trans (hGa_deg_ge u)
      have hx9 : Ga.degree x < 10 := by have := hmin_all y; have := hmin_all w; omega
      have hy9 : Ga.degree y < 10 := by have := hmin_all x; have := hmin_all w; omega
      have hw9 : Ga.degree w < 10 := by have := hmin_all x; have := hmin_all y; omega
      obtain ⟨hxL, hax⟩ := hGa_lt10_mem x hx9
      obtain ⟨hyL, hay⟩ := hGa_lt10_mem y hy9
      obtain ⟨hwL, haw⟩ := hGa_lt10_mem w hw9
      rcases hstar ⟨x, hxL⟩ ⟨y, hyL⟩ ⟨w, hwL⟩
          (fun h => hxy (congrArg Subtype.val h))
          (fun h => hxw (congrArg Subtype.val h))
          (fun h => hyw (congrArg Subtype.val h)) hax hay haw with h1 | h2 | h3
      · exact hna1 (Or.inl h1)
      · exact hna2 (Or.inl h2)
      · exact hna3 (Or.inl h3)
    · let G2e : SimpleGraph ({v : V | v ≠ z} : Set V) := {
        Adj := fun u v => G'.Adj u v ∨
          (u = x₁.1 ∧ v = y₁.1) ∨ (u = y₁.1 ∧ v = x₁.1) ∨
          (u = x₂.1 ∧ v = y₂.1) ∨ (u = y₂.1 ∧ v = x₂.1)
        symm := ⟨fun u v h => by
          rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl h.symm
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
        loopless := ⟨fun u h => by
          rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
          · exact G'.loopless.irrefl u h
          · exact hxy₁ (Subtype.ext h)
          · exact hxy₁ (Subtype.ext h.symm)
          · exact hxy₂ (Subtype.ext h)
          · exact hxy₂ (Subtype.ext h.symm)⟩ }
      have hG2e_noHam : IsEmpty (CycleVec G2e (Fintype.card ({v : V | v ≠ z} : Set V))) := ⟨fun C => by
        exact hnotT (isTraceable_of_hamCycle_delZ_addTwoEdges G hConn z
          x₁.1.1 y₁.1.1 x₂.1.1 y₂.1.1
          ((hL'_iff x₁.1).mp x₁.2).1 ((hL'_iff y₁.1).mp y₁.2).1
          ((hL'_iff x₂.1).mp x₂.2).1 ((hL'_iff y₂.1).mp y₂.2).1
          (fun h => hxy₁ (Subtype.ext (Subtype.ext h)))
          (fun h => hxy₂ (Subtype.ext (Subtype.ext h)))
          G2e
          (fun u v huv => by
            rcases huv with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl h
            · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
          C)⟩
      refine hclose_window G2e (fun _ _ h => Or.inl h) hG2e_noHam ?_
      have hG2e_deg_ge : ∀ v : ({v : V | v ≠ z} : Set V), G'.degree v ≤ G2e.degree v := fun v => by
        rw [← G'.card_neighborFinset_eq_degree, ← G2e.card_neighborFinset_eq_degree]
        exact Finset.card_le_card fun w hw => by
          rw [G2e.mem_neighborFinset]; exact Or.inl ((G'.mem_neighborFinset v w).mp hw)
      have hinc_deg : ∀ u v : ({v : V | v ≠ z} : Set V), u ∈ L' → ¬ G'.Adj u v → G2e.Adj u v →
          10 ≤ G2e.degree u := fun u v huL hnuv huv => by
        have hv_not : v ∉ G'.neighborFinset u := fun h => hnuv ((G'.mem_neighborFinset u v).mp h)
        have hsub : insert v (G'.neighborFinset u) ⊆ G2e.neighborFinset u := fun w hw => by
          rcases Finset.mem_insert.mp hw with hwu | hw'
          · rw [hwu]; exact (G2e.mem_neighborFinset u v).mpr huv
          · exact (G2e.mem_neighborFinset u w).mpr (Or.inl ((G'.mem_neighborFinset u w).mp hw'))
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hv_not, G'.card_neighborFinset_eq_degree, G2e.card_neighborFinset_eq_degree] at hc
        have := hG'_ge9 u; omega
      have hx₁_ge10 : 10 ≤ G2e.degree x₁.1 := hinc_deg x₁.1 y₁.1 x₁.2 hnxy₁ (Or.inr (Or.inl ⟨rfl, rfl⟩))
      have hy₁_ge10 : 10 ≤ G2e.degree y₁.1 := hinc_deg y₁.1 x₁.1 y₁.2 (fun h => hnxy₁ h.symm)
        (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      have hx₂_ge10 : 10 ≤ G2e.degree x₂.1 := hinc_deg x₂.1 y₂.1 x₂.2 hnxy₂
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      have hy₂_ge10 : 10 ≤ G2e.degree y₂.1 := hinc_deg y₂.1 x₂.1 y₂.2 (fun h => hnxy₂ h.symm)
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
      have hG2e_lt10_mem : ∀ v : ({v : V | v ≠ z} : Set V), G2e.degree v < 10 →
          ∃ hvL : v ∈ L', (⟨v, hvL⟩ : L') ∉ ({x₁, y₁, x₂, y₂} : Finset L') := fun v hlt => by
        have hG'9 : G'.degree v < 10 := lt_of_le_of_lt (hG2e_deg_ge v) hlt
        have hvL : v ∈ L' := by
          by_contra hnot; exact absurd (hG'_ge10_of_not v hnot) (by omega)
        refine ⟨hvL, fun hm => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h | h
        · have : v = x₁.1 := congrArg Subtype.val h; subst this; omega
        · have : v = y₁.1 := congrArg Subtype.val h; subst this; omega
        · have : v = x₂.1 := congrArg Subtype.val h; subst this; omega
        · have : v = y₂.1 := congrArg Subtype.val h; subst this; omega
      intro x y w hxy hxw hyw hna1 hna2 hna3
      by_contra hlt
      have hmin_all : ∀ u : ({v : V | v ≠ z} : Set V), 9 ≤ G2e.degree u := fun u => (hG'_ge9 u).trans (hG2e_deg_ge u)
      have hx9 : G2e.degree x < 10 := by have := hmin_all y; have := hmin_all w; omega
      have hy9 : G2e.degree y < 10 := by have := hmin_all x; have := hmin_all w; omega
      have hw9 : G2e.degree w < 10 := by have := hmin_all x; have := hmin_all y; omega
      obtain ⟨hxL, hx4⟩ := hG2e_lt10_mem x hx9
      obtain ⟨hyL, hy4⟩ := hG2e_lt10_mem y hy9
      obtain ⟨hwL, hw4⟩ := hG2e_lt10_mem w hw9
      rcases h2ne ⟨x, hxL⟩ ⟨y, hyL⟩ ⟨w, hwL⟩
          (fun h => hxy (congrArg Subtype.val h))
          (fun h => hxw (congrArg Subtype.val h))
          (fun h => hyw (congrArg Subtype.val h)) hx4 hy4 hw4 with h1 | h2 | h3
      · exact hna1 (Or.inl h1)
      · exact hna2 (Or.inl h2)
      · exact hna3 (Or.inl h3)
    · let A_L : Finset V := A.image (fun x => x.1.1)
      let B_L : Finset V := B.image (fun x => x.1.1)
      have hinj_L : Function.Injective (fun x : L' => x.1.1) := fun a b hab => Subtype.ext (Subtype.ext hab)
      have hA_card : A_L.card = 3 := by rw [Finset.card_image_of_injective _ hinj_L, hA3]
      have hB_card : B_L.card = 5 := by rw [Finset.card_image_of_injective _ hinj_L, hB5]
      have hdisj_AB : Disjoint A_L B_L := Finset.disjoint_left.mpr fun v hvA hvB => by
        obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp hvA
        obtain ⟨b, hbB, hba⟩ := Finset.mem_image.mp hvB
        exact Finset.disjoint_left.mp hdisjAB haA ((hinj_L hba) ▸ hbB)
      have hAB_sub : A_L ∪ B_L ⊆ G.neighborFinset z := fun v hv => by
        rcases Finset.mem_union.mp hv with hvA | hvB
        · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hvA
          exact (G.mem_neighborFinset z _).mpr ((hL'_iff a.1).mp a.2).1
        · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hvB
          exact (G.mem_neighborFinset z _).mpr ((hL'_iff b.1).mp b.2).1
      have hK35_G : ∀ a ∈ A_L, ∀ b ∈ B_L, G.Adj a b := fun a ha b hb => by
        obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
        exact hK35 a' ha' b' hb'
      exact absurd (delZ_s10_k35_close G hConn z hrest hn htough hLs hL_deg10 A_L B_L hA_card hB_card hdisj_AB hAB_sub hdz8 hK35_G) hnotT

/-- **Unconditional `1`-Tough `G - z` Closure for `s = 10, n = 29` (`Δ = 9`, 0 sorry).** -/
theorem delZ_s10_n29_oneTough_uncond [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V)
    (hrest : ∀ v : V, v ≠ z → 10 ≤ G.degree v)
    (hdz : G.degree z < 10)
    (hn : Fintype.card V = 29)
    (htough : IsOneTough (G.induce {v : V | v ≠ z}))
    (hLs : Ls G < 2 * (10 : ℝ)) :
    IsTraceable G := by
  by_cases hdz7 : G.degree z ≤ 7
  · refine delZ_s_sub1_close_le7 G hConn z (s := 10) (by omega) (by omega) hrest hn htough hLs ?_
    have hsub : Finset.univ.filter (fun v : V => v ≠ z ∧ G.Adj z v ∧ G.degree v = 10) ⊆ G.neighborFinset z :=
      fun v hv => (G.mem_neighborFinset z v).mpr (Finset.mem_filter.mp hv).2.2.1
    have hc := Finset.card_le_card hsub
    rw [G.card_neighborFinset_eq_degree] at hc; omega
  · by_cases hdz8 : G.degree z = 8
    · exact delZ_s10_dz8_close G hConn z hrest hdz8 hn htough hLs
    · exact delZ_joinK1_dz_eq_s_sub1 G hConn z (s := 10) (Or.inr rfl) hrest (by omega) hn htough hLs

/-- **WOWII Conjecture #190 for `s = secondSmallestDegree G = 10`, COMPLETELY UNCONDITIONAL (`Residual190_s10 = 0`, 0 sorry).** -/
theorem conjecture190_s10_uncond [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hs10 : secondSmallestDegree G = 10)
    (hG : (Ls G + 1) / 2 ≤ (secondSmallestDegree G : ℝ)) :
    IsTraceable G := by
  by_cases hn29 : Fintype.card V = 29
  · have hLs : Ls G < 2 * (10 : ℝ) := by rw [hs10] at hG; norm_num at hG; linarith
    rcases branch_split_of_secondSmallestDegree G with hmin | ⟨z, hdz, hrest⟩
    · rw [hs10] at hmin
      exact theoremA_s_ge_5 G hConn (s := 10) (by omega) hmin (by norm_num; linarith)
    · rw [hs10] at hdz hrest
      by_cases htough : IsOneTough (G.induce {v : V | v ≠ z})
      · exact delZ_s10_n29_oneTough_uncond G hConn z hrest hdz hn29 htough hLs
      · exact delZ_close_s10_nonOneTough G hConn z hrest hdz (by omega) hLs htough
  · exact conjecture190_s10_of_ne_29 G hConn hs10 hn29 hG

#print axioms WOWII190.alpha2_or_star_or_twoNonEdge_or_K35_of_eq_8
#print axioms WOWII190.delZ_s10_dz8_close
#print axioms WOWII190.delZ_s10_n29_oneTough_uncond
#print axioms WOWII190.conjecture190_s10_uncond

end WOWII190

