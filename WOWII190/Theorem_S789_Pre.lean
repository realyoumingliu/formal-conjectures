import WOWII190.Theorem_S10
import WOWII190.DeadLeafPlus2
import WOWII190.DelZ_SmallDelta_S7
import WOWII190.DelZ_S7to9_HoaSpecial
import WOWII190.DelZ_S8to9_HoaSpecial
import WOWII190.DelZ_OneTough_Mid_S7to9
import WOWII190.DelZ_OneTough_A0_S7to9
import WOWII190.DelZ_OneTough_S7
import WOWII190.DelZ_OneTough_K1_S7
import WOWII190.DelZ_OneTough_K1_S8to9

/-!
# `Theorem_S789_Pre.lean` — Assembled Currently-Proved Regimes for `s = 7, 8, 9` (0 sorry)

Assembles ALL currently-proved regimes of WOWII #190 for `s = secondSmallestDegree G ∈ {7, 8, 9}`:
- **Shared `δ(G) < s` engine** (`delZ_close_s789_of_sigma3`): closes `2s + 5 ≤ |V| ≤ 3s - 1` whenever
  1. `|V| ≤ 3s - 2` (`5 ≤ Δ ≤ s - 2`, unconditional), OR
  2. `¬ IsOneTough (G - z)` (unconditional for ALL `2s + 5 ≤ |V| ≤ 3s - 1`, including `|V| = 3s - 1`), OR
  3. `|V| = 3s - 1` and `α(G'[L_s]) ≤ 2` (`L_s = {v ≠ z | z ~ v ∧ deg_G(v) = s}`, giving `σ₃ = 3(s-1)+1`).
- **`s = 7`**:
  * `conjecture190_s7_of_le_19`: unconditional for ALL `n ≤ 19`.
  * `conjecture190_s7_of_le_19_or_ge_23`: unconditional for ALL `n ≤ 19` and ALL `n ≥ 23`
    (using `deadLeaf_ls_ge_14_of_delZ_seven_23` from `DeadLeafPlus2`).
  * `delZ_close_s7_n20_nonOneTough`: unconditional `n = 20, ¬ IsOneTough (G - z)`.
  * `conjecture190_s7_except_20alpha3_21_22`: full `s = 7` modulo `(n = 20, 1-tough, α(G'[L]) ≥ 3)`
    and `n ∈ {21, 22}`.
- **`s = 8`**:
  * `conjecture190_s8_of_le_22`: unconditional for ALL `n ≤ 22`.
  * `conjecture190_s8_of_le_22_or_ge_26`: unconditional for ALL `n ≤ 22` and ALL `n ≥ 26`
    (using `deadLeaf_ls_ge_16_of_delZ_eight_26` from `DeadLeafPlus2`).
  * `delZ_close_s8_n23_nonOneTough`: unconditional `n = 23, ¬ IsOneTough (G - z)`.
  * `conjecture190_s8_except_23alpha3_24_25`: full `s = 8` modulo `(n = 23, 1-tough, α(G'[L]) ≥ 3)`
    and `n ∈ {24, 25}`.
- **`s = 9`**:
  * `conjecture190_s9_of_le_25`: unconditional for ALL `n ≤ 25`.
  * `conjecture190_s9_of_le_25_or_ge_28`: unconditional for ALL `n ≤ 25` and ALL `n ≥ 28`
    (using `delZ_card_le_27_of_s9` from `DelZ_S9S10_DeadLeaf`).
  * `delZ_close_s9_n26_nonOneTough`: unconditional `n = 26, ¬ IsOneTough (G - z)`.
  * `conjecture190_s9_except_26alpha3_27`: full `s = 9` modulo `(n = 26, 1-tough, α(G'[L]) ≥ 3)`
    and `n = 27`.
-/

namespace WOWII190
open SimpleGraph Finset Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Section 1: Shared Helpers (`delZ_deg_lt_s_mem_L`, `Δ = s - 1` `k ≥ s` Closure, Unified `delZ_close_s789_of_sigma3`) -/

/-- Exact degree relation in `G' = G.induce {v | v ≠ z}`: if `∀ v ≠ z, s ≤ G.degree v` and
    `G'.degree v < s`, then `G.Adj z v.1` and `G.degree v.1 = s` (i.e. `v ∈ L_s`). -/
private lemma delZ_deg_lt_s_mem_L (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) {s : ℕ}
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (v : ({v : V | v ≠ z} : Set V))
    (hlt : (G.induce {v : V | v ≠ z}).degree v < s) :
    G.Adj z v.1 ∧ G.degree v.1 = s := by
  let G' := G.induce {v : V | v ≠ z}
  have h1 := hrest v.1 v.2
  rw [← G.card_neighborFinset_eq_degree] at h1
  change G'.degree v < s at hlt
  rw [← G'.card_neighborFinset_eq_degree] at hlt
  have heq : (G'.neighborFinset v).image Subtype.val = (G.neighborFinset v.1).erase z := by
    ext w; simp only [Finset.mem_image, G'.mem_neighborFinset, Finset.mem_erase, G.mem_neighborFinset]
    refine ⟨fun ⟨u, hu, hwu⟩ => ⟨hwu ▸ u.2, hwu ▸ hu⟩, fun ⟨hwz, hvw⟩ => ⟨⟨w, hwz⟩, hvw, rfl⟩⟩
  have hcard : (G'.neighborFinset v).card = ((G.neighborFinset v.1).erase z).card := by
    rw [← heq, Finset.card_image_of_injective _ Subtype.val_injective]
  by_cases hz : z ∈ G.neighborFinset v.1
  · rw [Finset.card_erase_of_mem hz] at hcard
    exact ⟨((G.mem_neighborFinset v.1 z).mp hz).symm, by rw [← G.card_neighborFinset_eq_degree]; omega⟩
  · rw [Finset.erase_eq_of_notMem hz] at hcard; omega

/-- Complete `k ≥ s` (`S.card = s - 1 + a`, `1 ≤ a`) closure at `Δ = s - 1` (`|V| = 3s - 1`) for
    `s ∈ {7, 8, 9}`:
    - wide regime `2a + 2 ≤ s - 1`: singleton-fiber window `W1` satisfies `W1.card ≥ 1 + 3a`
      (giving `W1.card ≥ 7 ≥ 5` at all max-`a` cells `(7,6,2)`, `(8,7,2)`, `(9,8,3)`!), closing via
      `delZ_absurd_of_hoa_window_s7to9_s_sub1`;
    - tight-even regime `s - 1 = 2a` (`(7,6,3)`, `(9,8,4)`): closes via `delZ_tight_even_star_close_s7`
      / `delZ_tight_even_star_close`;
    - tight-odd regime `s - 1 = 2a + 1` (`(8,7,3)`): closes via `delZ_tight_odd_star_close`. -/
private lemma delZ_k_ge_s_close_s_sub1_s789 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s a : ℕ}
    (hs7 : 7 ≤ s) (hs9 : s ≤ 9) (ha1 : 1 ≤ a)
    (hn : Fintype.card V = 3 * s - 1)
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
  have hsum_fib : ∑ i : Fin (S.card + 1), (fib i).card = 2 * s - 1 - a := by
    have h := congrArg Finset.card hunion_eq
    rw [card_union_of_disjoint hdisj_zS, card_biUnion hfib_disj, card_insert_of_notMem hzS,
        card_univ] at h
    omega
  have h2a_le : 2 * a ≤ s - 1 := by
    have hlb : S.card + 1 ≤ ∑ i : Fin (S.card + 1), (fib i).card := by
      calc S.card + 1 = ∑ _i : Fin (S.card + 1), 1 := by simp
        _ ≤ ∑ i : Fin (S.card + 1), (fib i).card := sum_le_sum fun i _ => hfib_ne i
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
  have hW1_R_sum : W1.card + R.card = 2 * s - 1 - a := by
    rw [card_biUnion (hfib_disj.subset (subset_univ _)), card_biUnion (hfib_disj.subset (subset_univ _)),
        ← Finset.sum_union hI_disj, hI_un]
    exact hsum_fib
  have hW1_lb : 1 + 3 * a ≤ W1.card := by omega
  have hzW1 : z ∉ W1 := by
    intro h; simp only [W1, mem_biUnion, fib, mem_filter] at h
    obtain ⟨_, _, _, ⟨hz, _⟩, _⟩ := h; exact hz rfl
  have hdisj_W1S : Disjoint W1 S := by
    rw [Finset.disjoint_left]; intro w hw hS
    simp only [W1, mem_biUnion, fib, mem_filter] at hw
    obtain ⟨_, _, _, ⟨_, hnS⟩, _⟩ := hw; exact hnS hS
  have hdisj_W1R : Disjoint W1 R := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    obtain ⟨i, hi1, hwi⟩ := mem_biUnion.mp hw1
    obtain ⟨j, hj2, hwj⟩ := mem_biUnion.mp hw2
    have hij : i ≠ j := fun h => (Finset.disjoint_left.mp hI_disj) hi1 (h ▸ hj2)
    exact (Finset.disjoint_left.mp (hfib_disj (mem_univ i) (mem_univ j) hij)) hwi hwj
  have hW1_N : ∀ w ∈ W1, (G.neighborFinset w).erase z ⊆ S := by
    intro w hw u hu
    have huz : u ≠ z := (mem_erase.mp hu).1
    have hwu : G.Adj w u := (G.mem_neighborFinset w u).mp (mem_erase.mp hu).2
    simp only [W1, mem_biUnion, I1, mem_filter, mem_univ, true_and] at hw
    obtain ⟨i, hi1, hwi⟩ := hw
    obtain ⟨⟨hwz, hwS⟩, hfw⟩ := (mem_filter.mp hwi).2
    by_contra huS
    have hui : u ∈ fib i :=
      mem_filter.mpr ⟨mem_univ u, ⟨huz, huS⟩, (hno ⟨w, hwz, hwS⟩ ⟨u, huz, huS⟩ hwu).symm.trans hfw⟩
    have hpair : ({w, u} : Finset V) ⊆ fib i := by
      intro y hy; rcases mem_insert.mp hy with rfl | hy'
      · exact hwi
      · rw [mem_singleton.mp hy']; exact hui
    have := card_le_card hpair; rw [card_pair hwu.ne] at this; omega
  by_cases hwide : 2 * a + 2 ≤ s - 1
  · exact delZ_absurd_of_hoa_window_s7to9_s_sub1 G hConn z hs7 hs9 hn hrest hLs
      W1 S (card_pos.mp (by omega)) hdisj_W1S hzW1 hzS hW1_N (by omega) (by omega)
      (fun h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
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
    by_cases heven : s - 1 = 2 * a
    · have hR_empty : R = ∅ := card_eq_zero.mp (by omega)
      have hW1_eq : W1.card = s + a := by omega
      have hpart3 : ∀ v : V, v = z ∨ v ∈ S ∨ v ∈ W1 := fun v => by
        rcases hpart v with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · rw [hR_empty] at h; exact absurd h (notMem_empty v)
      by_cases hs7_eq : s = 7
      · subst hs7_eq
        have hls := delZ_tight_even_star_close_s7 G hConn z (by omega) hrest hdz S W1 hzW1 hpart3
          (by omega) (by omega) hW1_N
        norm_num at hLs; linarith
      · have hs9_eq : s = 9 := by omega
        subst hs9_eq
        have hls := delZ_tight_even_star_close G hConn z (by omega) (by omega)
          (ineq_tight_even_s8to9 (Or.inr rfl) (by omega) (by omega)) (by omega)
          hrest hdz S W1 hzW1 hpart3 hScard hW1_eq hW1_N
        linarith
    · -- Tight odd: `s - 1 = 2 * a + 1`, uniquely `(s = 8, a = 3)`.
      have hs8_eq : s = 8 := by omega
      subst hs8_eq
      have ha3 : a = 3 := by omega
      have hI2_card : I2.card = 1 := by
        have hR_eq : R.card = I2.card + 1 := by omega
        rcases Nat.eq_zero_or_pos I2.card with h0 | hpos
        · have hempty : I2 = ∅ := Finset.card_eq_zero.mp h0
          have hz : R = ∅ := by dsimp only [R]; rw [hempty, Finset.biUnion_empty]
          rw [hz] at hR_eq; simp only [Finset.card_empty] at hR_eq; omega
        · omega
      have hR_card : R.card = 2 := by omega
      have hW1_eq : W1.card = 8 + a - 1 := by omega
      obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hI2_card
      have hR_eq_fib : R = fib i0 := by dsimp only [R]; rw [hi0, Finset.singleton_biUnion]
      have hR_miss : ∀ r ∈ R, (S \ G.neighborFinset r).card ≤ a + 1 := fun r hr => by
        have hri : r ∈ fib i0 := hR_eq_fib ▸ hr
        obtain ⟨⟨hrz, hrS⟩, hfr⟩ := (mem_filter.mp hri).2
        have hsub : G.neighborFinset r ⊆ (R.erase r) ∪ insert z (G.neighborFinset r ∩ S) := fun u hu => by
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
        have hSdiff : (S \ G.neighborFinset r).card = S.card - (G.neighborFinset r ∩ S).card := card_sdiff
        have hleS : (G.neighborFinset r ∩ S).card ≤ S.card := card_le_card inter_subset_right
        omega
      have hls := delZ_tight_odd_star_close G hConn z (by omega) (by omega)
        (ineq_tight_odd_s8to9 (Or.inl rfl) (by omega) (by omega)) (by omega)
        hrest hdz S W1 R hzW1 hdisj_W1R hpart hScard hW1_eq hR_card hW1_N hR_miss
      linarith

/-- **Unified `δ(G) < s` closure for `s ∈ {7, 8, 9}`, `2s + 5 ≤ |V| ≤ 3s - 1`** whenever EITHER:
    - `|V| ≤ 3s - 2` (`5 ≤ Δ ≤ s - 2`, unconditional `σ₃ = 3(s - 1)`), OR
    - `¬ IsOneTough (G - z)` (unconditional for ALL `2s + 5 ≤ |V| ≤ 3s - 1`, including `|V| = 3s - 1`!), OR
    - `α(G'[L_s]) ≤ 2` (where `L_s = {v ≠ z | z ~ v ∧ deg_G(v) = s}`, giving `σ₃ = 3(s - 1) + 1`). -/
theorem delZ_close_s789_of_sigma3 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s : ℕ} (hs7 : 7 ≤ s) (hs9 : s ≤ 9)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hdz : G.degree z < s)
    (hn_lo : 2 * s + 5 ≤ Fintype.card V)
    (hn_hi : Fintype.card V ≤ 3 * s - 1)
    (hLs : Ls G < 2 * (s : ℝ))
    (hcond : Fintype.card V ≤ 3 * s - 2 ∨
      ¬ IsOneTough (G.induce {v : V | v ≠ z}) ∨
      (∀ x y w : V, x ≠ z → y ≠ z → w ≠ z →
        x ≠ y → x ≠ w → y ≠ w →
        G.Adj z x → G.Adj z y → G.Adj z w →
        G.degree x = s → G.degree y = s → G.degree w = s →
        G.Adj x y ∨ G.Adj x w ∨ G.Adj y w)) :
    IsTraceable G := by
  classical
  set Δ := Fintype.card V - 2 * s
  have hΔ5 : 5 ≤ Δ := by omega
  have hΔ_le : Δ ≤ s - 1 := by omega
  have hn : Fintype.card V = 2 * s + Δ := by omega
  by_cases htough : IsOneTough (G.induce {v : V | v ≠ z})
  · by_contra hnotT
    have hcardV' : Fintype.card ({v : V | v ≠ z} : Set V) = 2 * s + Δ - 1 := by
      rw [Fintype.card_of_subtype (Finset.univ.erase z) (by simp),
          Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]; omega
    by_cases hΔ_sub2 : Δ ≤ s - 2
    · have hminG' := delZ_degree_ge G z hrest
      obtain ⟨W, S_W, hWne, hdisj, hzW, hzSW, hW_nbr, hW_lb, _, hSW_ub⟩ :=
        delZ_hoa_window_extract_of_sigma3 G hConn z (s := s) (Δ := Δ) (σ₃ := 3 * (s - 1))
          (by omega) (by omega) hrest hn htough hnotT (by omega) (by omega)
          (fun x y w _ _ _ _ _ _ => by have := hminG' x; have := hminG' y; have := hminG' w; omega)
      exact delZ_absurd_of_hoa_window_s7to9_le_s_sub2 G hConn z hs7 hs9 hΔ5 hΔ_sub2 hn hrest hLs
        W S_W hWne hdisj hzW hzSW hW_nbr hW_lb hSW_ub
    · have hΔ_eq : Δ = s - 1 := by omega
      have hα2 : ∀ x y w : V, x ≠ z → y ≠ z → w ≠ z →
          x ≠ y → x ≠ w → y ≠ w →
          G.Adj z x → G.Adj z y → G.Adj z w →
          G.degree x = s → G.degree y = s → G.degree w = s →
          G.Adj x y ∨ G.Adj x w ∨ G.Adj y w := by
        rcases hcond with hle | hnt | hα
        · omega
        · exact absurd htough hnt
        · exact hα
      have hminG' := delZ_degree_ge G z hrest
      have hsigma3 : ∀ x y w : ({v : V | v ≠ z} : Set V), x ≠ y → x ≠ w → y ≠ w →
          ¬ (G.induce {v : V | v ≠ z}).Adj x y →
          ¬ (G.induce {v : V | v ≠ z}).Adj x w →
          ¬ (G.induce {v : V | v ≠ z}).Adj y w →
          3 * (s - 1) + 1 ≤ (G.induce {v : V | v ≠ z}).degree x +
               (G.induce {v : V | v ≠ z}).degree y +
               (G.induce {v : V | v ≠ z}).degree w := by
        intro x y w hxy hxw hyw hna1 hna2 hna3
        have hx := hminG' x; have hy := hminG' y; have hw := hminG' w
        by_contra hlt
        have hx_lt : (G.induce {v : V | v ≠ z}).degree x < s := by omega
        have hy_lt : (G.induce {v : V | v ≠ z}).degree y < s := by omega
        have hw_lt : (G.induce {v : V | v ≠ z}).degree w < s := by omega
        obtain ⟨hxz, hdx⟩ := delZ_deg_lt_s_mem_L G z hrest x hx_lt
        obtain ⟨hyz, hdy⟩ := delZ_deg_lt_s_mem_L G z hrest y hy_lt
        obtain ⟨hwz, hdw⟩ := delZ_deg_lt_s_mem_L G z hrest w hw_lt
        rcases hα2 x.1 y.1 w.1 x.2 y.2 w.2
            (fun h => hxy (Subtype.ext h)) (fun h => hxw (Subtype.ext h)) (fun h => hyw (Subtype.ext h))
            hxz hyz hwz hdx hdy hdw with h1 | h2 | h3
        · exact hna1 h1
        · exact hna2 h2
        · exact hna3 h3
      obtain ⟨W, S_W, hWne, hdisj, hzW, hzSW, hW_nbr, hW_lb, hW_sig, hSW_ub⟩ :=
        delZ_hoa_window_extract_of_sigma3 G hConn z (s := s) (Δ := Δ) (σ₃ := 3 * (s - 1) + 1)
          (by omega) (by omega) hrest hn htough hnotT (by omega) (by omega) hsigma3
      exact delZ_absurd_of_hoa_window_s7to9_s_sub1 G hConn z hs7 hs9 (by omega) hrest hLs
        W S_W hWne hdisj hzW hzSW hW_nbr (by omega) (by omega) (fun _ => by omega)
  · -- Non-1-tough `G - z`: unconditional for ALL `2s + 5 ≤ n ≤ 3s - 1` (`5 ≤ Δ ≤ s - 1`)!
    unfold IsOneTough at htough; push Not at htough
    obtain ⟨S', hS'_ne, f', hf', hno'⟩ := htough
    let S : Finset V := S'.map ⟨Subtype.val, Subtype.val_injective⟩
    have hScard_eq : S.card = S'.card := Finset.card_map _
    have hzS : z ∉ S := fun h => by obtain ⟨x, _, hx⟩ := mem_map.mp h; exact x.2 hx
    have hS_ne : S.Nonempty := ⟨Subtype.val hS'_ne.choose, mem_map.mpr ⟨hS'_ne.choose, hS'_ne.choose_spec, rfl⟩⟩
    let f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1) := fun w =>
      Fin.cast (by omega) (f' ⟨⟨w.1, w.2.1⟩, fun hm => w.2.2 (mem_map.mpr ⟨⟨w.1, w.2.1⟩, hm, rfl⟩)⟩)
    have hf : Function.Surjective f := fun i => by
      obtain ⟨⟨⟨w, hwz⟩, hwS'⟩, hfw⟩ := hf' (Fin.cast (by omega) i)
      have hwS : w ∉ S := fun hm => by
        obtain ⟨x, hx, hxw⟩ := mem_map.mp hm
        have hxw' : x = ⟨w, hwz⟩ := Subtype.ext hxw; rw [hxw'] at hx; exact hwS' hx
      refine ⟨⟨w, hwz, hwS⟩, ?_⟩
      dsimp only [f]
      have : f' ⟨⟨w, hwz⟩, fun hm => hwS (mem_map.mpr ⟨⟨w, hwz⟩, hm, rfl⟩)⟩ = Fin.cast (by omega) i := hfw
      rw [this]; exact Fin.ext (by simp)
    have hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v := fun u v huv => by
      dsimp only [f]; congr 1
      exact hno' ⟨⟨u.1, u.2.1⟩, fun hm => u.2.2 (mem_map.mpr ⟨⟨u.1, u.2.1⟩, hm, rfl⟩)⟩
        ⟨⟨v.1, v.2.1⟩, fun hm => v.2.2 (mem_map.mpr ⟨⟨v.1, v.2.1⟩, hm, rfl⟩)⟩ huv
    by_cases hk1 : S.card = 1
    · let f2 : {w : V // w ≠ z ∧ w ∉ S} → Fin 2 := fun w => Fin.cast (by omega : S.card + 1 = 2) (f w)
      have hf2 : Function.Surjective f2 := fun i => by
        obtain ⟨w, hw⟩ := hf (Fin.cast (by omega : 2 = S.card + 1) i)
        exact ⟨w, by dsimp only [f2]; rw [hw]; exact Fin.ext (by simp)⟩
      have hno2 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f2 u = f2 v := fun u v huv => by
        dsimp only [f2]; rw [hno u v huv]
      by_cases hs7_eq : s = 7
      · subst hs7_eq
        exact delZ_k1_close_s7 G hConn z hΔ5 (by omega) (by omega) hrest (by norm_num at hLs; linarith)
          S hzS hk1 f2 hf2 hno2
      · exact delZ_k1_close_s89 G hConn z (by omega : s = 8 ∨ s = 9) hΔ5 hΔ_le hn hrest hLs
          S hzS hk1 f2 hf2 hno2
    · by_cases hk_mid : S.card ≤ s - 2
      · exfalso
        exact delZ_k_mid_close_le_3s_sub1_7to9 G hConn z hs7 hrest hn_hi hLs
          S hzS (by have := hS_ne.card_pos; omega) hk_mid f hf hno
      · by_cases hk_a0 : S.card = s - 1
        · exfalso
          let f0 : {w : V // w ≠ z ∧ w ∉ S} → Fin s := fun w => Fin.cast (by omega : S.card + 1 = s) (f w)
          have hf0 : Function.Surjective f0 := fun i => by
            obtain ⟨w, hw⟩ := hf (Fin.cast (by omega : s = S.card + 1) i)
            exact ⟨w, by dsimp only [f0]; rw [hw]; exact Fin.ext (by simp)⟩
          have hno0 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f0 u = f0 v := fun u v huv => by
            dsimp only [f0]; rw [hno u v huv]
          have hls := delZ_k_a0_close_s789 G hConn z hs7 hs9 hΔ5 hΔ_le hn hrest S hzS hk_a0 f0 hf0 hno0
          linarith
        · exfalso
          have ha1 : 1 ≤ S.card - (s - 1) := by omega
          have hSc : S.card = s - 1 + (S.card - (s - 1)) := by omega
          by_cases hΔ_sub2 : Δ ≤ s - 2
          · by_cases hs7_eq : s = 7
            · subst hs7_eq
              exact delZ_k_ge_s_close_s7 G hConn z rfl hΔ5 (by omega)
                (fun W S_W hW_ne hdisj hzW hzSW hW_nbr hW_lb hSW_ub =>
                  delZ_absurd_of_hoa_window_s7to9_le_s_sub2 G hConn z (by omega) (by omega) hΔ5 hΔ_sub2 hn
                    hrest hLs W S_W hW_ne hdisj hzW hzSW hW_nbr hW_lb hSW_ub)
                ha1 hn hrest hdz hLs S hzS hSc f hf hno
            · exact delZ_k_ge_s_close_s8to9 G hConn z (by omega : s = 8 ∨ s = 9) hΔ5 hΔ_le
                (fun W S_W hW_ne hdisj hzW hzSW hW_nbr hW_lb hSW_ub =>
                  delZ_absurd_of_hoa_window_s7to9_le_s_sub2 G hConn z hs7 hs9 hΔ5 hΔ_sub2 hn
                    hrest hLs W S_W hW_ne hdisj hzW hzSW hW_nbr hW_lb hSW_ub)
                ha1 hn hrest hdz hLs S hzS hSc f hf hno
          · exact delZ_k_ge_s_close_s_sub1_s789 G hConn z hs7 hs9 ha1 (by omega) hrest hdz hLs
              S hzS hSc f hf hno

/-! ### Section 2: `s = 7` Assembled Theorems -/

/-- **Unconditional non-1-tough closure for `s = 7, δ(G) < 7, |V| = 20` (0 sorry).** -/
theorem delZ_close_s7_n20_nonOneTough [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 7 ≤ G.degree v)
    (hdz : G.degree z < 7) (hn : Fintype.card V = 20)
    (hLs : Ls G < 2 * (7 : ℝ))
    (hnotTough : ¬ IsOneTough (G.induce {v : V | v ≠ z})) :
    IsTraceable G :=
  delZ_close_s789_of_sigma3 G hConn z (s := 7) (by omega) (by omega) hrest hdz
    (by omega) (by omega) hLs (Or.inr (Or.inl hnotTough))

/-- **WOWII #190 for `s = secondSmallestDegree G = 7`, full closure modulo
    `(n = 20, δ < 7, IsOneTough (G - z), α(G'[L]) ≥ 3)` and `n ∈ {21, 22}` (0 sorry).** -/
theorem conjecture190_s7_except_20alpha3_21_22 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hs7 : secondSmallestDegree G = 7)
    (hG : (Ls G + 1) / 2 ≤ (secondSmallestDegree G : ℝ))
    (hne21 : Fintype.card V ≠ 21) (hne22 : Fintype.card V ≠ 22)
    (hres20 : ∀ z : V, G.degree z < 7 → (∀ v : V, v ≠ z → 7 ≤ G.degree v) →
      Fintype.card V = 20 → IsOneTough (G.induce {v : V | v ≠ z}) →
      ∀ x y w : V, x ≠ z → y ≠ z → w ≠ z →
        x ≠ y → x ≠ w → y ≠ w →
        G.Adj z x → G.Adj z y → G.Adj z w →
        G.degree x = 7 → G.degree y = 7 → G.degree w = 7 →
        G.Adj x y ∨ G.Adj x w ∨ G.Adj y w) :
    IsTraceable G := by
  classical
  have hLs : Ls G < 2 * (7 : ℝ) := by rw [hs7] at hG; norm_num at hG; linarith
  rcases branch_split_of_secondSmallestDegree G with hmin | ⟨z, hdz, hrest⟩
  · rw [hs7] at hmin
    exact theoremA_s_ge_5 G hConn (s := 7) (by omega) hmin (by norm_num; linarith)
  · rw [hs7] at hdz hrest
    by_cases hn14 : Fintype.card V ≤ 2 * 7
    · exact isTraceable_of_card_le_two_s G hConn hs7 hn14
    · by_cases hn18 : Fintype.card V ≤ 2 * 7 + 4
      · exact delZ_close_2s1_to_2s4_uncond_s7 G hConn z (s := 7) (by omega) hrest hdz
          (by omega) hn18 (by norm_num; linarith)
      · by_cases hn23 : 23 ≤ Fintype.card V
        · exfalso
          have h14 := deadLeaf_ls_ge_14_of_delZ_seven_23 G hConn z hrest hn23
          norm_num at hLs; linarith
        · have hn20 : Fintype.card V ≤ 20 := by omega
          by_cases hn19 : Fintype.card V ≤ 19
          · exact delZ_close_s789_of_sigma3 G hConn z (s := 7) (by omega) (by omega) hrest hdz
              (by omega) (by omega) hLs (Or.inl (by omega))
          · by_cases htough : IsOneTough (G.induce {v : V | v ≠ z})
            · exact delZ_close_s789_of_sigma3 G hConn z (s := 7) (by omega) (by omega) hrest hdz
                (by omega) (by omega) hLs (Or.inr (Or.inr (hres20 z hdz hrest (by omega) htough)))
            · exact delZ_close_s789_of_sigma3 G hConn z (s := 7) (by omega) (by omega) hrest hdz
                (by omega) (by omega) hLs (Or.inr (Or.inl htough))

/-- **WOWII #190 for `s = secondSmallestDegree G = 7` and `|V| ≤ 19 ∨ 23 ≤ |V|`, unconditional (0 sorry).** -/
theorem conjecture190_s7_of_le_19_or_ge_23 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hs7 : secondSmallestDegree G = 7)
    (hn : Fintype.card V ≤ 19 ∨ 23 ≤ Fintype.card V)
    (hG : (Ls G + 1) / 2 ≤ (secondSmallestDegree G : ℝ)) : IsTraceable G :=
  conjecture190_s7_except_20alpha3_21_22 G hConn hs7 hG
    (by omega) (by omega) (fun _ _ _ h20 => by omega)

/-- **WOWII #190 for `s = secondSmallestDegree G = 7` and `|V| ≤ 19`, unconditional (0 sorry).** -/
theorem conjecture190_s7_of_le_19 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hs7 : secondSmallestDegree G = 7)
    (hn19 : Fintype.card V ≤ 19)
    (hG : (Ls G + 1) / 2 ≤ (secondSmallestDegree G : ℝ)) : IsTraceable G :=
  conjecture190_s7_of_le_19_or_ge_23 G hConn hs7 (Or.inl hn19) hG

/-! ### Section 3: `s = 8` Assembled Theorems -/

/-- **Unconditional non-1-tough closure for `s = 8, δ(G) < 8, |V| = 23` (0 sorry).** -/
theorem delZ_close_s8_n23_nonOneTough [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 8 ≤ G.degree v)
    (hdz : G.degree z < 8) (hn : Fintype.card V = 23)
    (hLs : Ls G < 2 * (8 : ℝ))
    (hnotTough : ¬ IsOneTough (G.induce {v : V | v ≠ z})) :
    IsTraceable G :=
  delZ_close_s789_of_sigma3 G hConn z (s := 8) (by omega) (by omega) hrest hdz
    (by omega) (by omega) hLs (Or.inr (Or.inl hnotTough))

/-- **WOWII #190 for `s = secondSmallestDegree G = 8`, full closure modulo
    `(n = 23, δ < 8, IsOneTough (G - z), α(G'[L]) ≥ 3)` and `n ∈ {24, 25}` (0 sorry).** -/
theorem conjecture190_s8_except_23alpha3_24_25 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hs8 : secondSmallestDegree G = 8)
    (hG : (Ls G + 1) / 2 ≤ (secondSmallestDegree G : ℝ))
    (hne24 : Fintype.card V ≠ 24) (hne25 : Fintype.card V ≠ 25)
    (hres23 : ∀ z : V, G.degree z < 8 → (∀ v : V, v ≠ z → 8 ≤ G.degree v) →
      Fintype.card V = 23 → IsOneTough (G.induce {v : V | v ≠ z}) →
      ∀ x y w : V, x ≠ z → y ≠ z → w ≠ z →
        x ≠ y → x ≠ w → y ≠ w →
        G.Adj z x → G.Adj z y → G.Adj z w →
        G.degree x = 8 → G.degree y = 8 → G.degree w = 8 →
        G.Adj x y ∨ G.Adj x w ∨ G.Adj y w) :
    IsTraceable G := by
  classical
  have hLs : Ls G < 2 * (8 : ℝ) := by rw [hs8] at hG; norm_num at hG; linarith
  rcases branch_split_of_secondSmallestDegree G with hmin | ⟨z, hdz, hrest⟩
  · rw [hs8] at hmin
    exact theoremA_s_ge_5 G hConn (s := 8) (by omega) hmin (by norm_num; linarith)
  · rw [hs8] at hdz hrest
    by_cases hn16 : Fintype.card V ≤ 2 * 8
    · exact isTraceable_of_card_le_two_s G hConn hs8 hn16
    · by_cases hn20 : Fintype.card V ≤ 2 * 8 + 4
      · exact delZ_close_2s1_to_2s4_uncond_s89 G hConn z (s := 8) (by omega) hrest hdz
          (by omega) hn20 (by norm_num; linarith)
      · by_cases hn26 : 26 ≤ Fintype.card V
        · exfalso
          have h16 := deadLeaf_ls_ge_16_of_delZ_eight_26 G hConn z hrest hn26
          norm_num at hLs; linarith
        · have hn23 : Fintype.card V ≤ 23 := by omega
          by_cases hn22 : Fintype.card V ≤ 22
          · exact delZ_close_s789_of_sigma3 G hConn z (s := 8) (by omega) (by omega) hrest hdz
              (by omega) (by omega) hLs (Or.inl (by omega))
          · by_cases htough : IsOneTough (G.induce {v : V | v ≠ z})
            · exact delZ_close_s789_of_sigma3 G hConn z (s := 8) (by omega) (by omega) hrest hdz
                (by omega) (by omega) hLs (Or.inr (Or.inr (hres23 z hdz hrest (by omega) htough)))
            · exact delZ_close_s789_of_sigma3 G hConn z (s := 8) (by omega) (by omega) hrest hdz
                (by omega) (by omega) hLs (Or.inr (Or.inl htough))

/-- **WOWII #190 for `s = secondSmallestDegree G = 8` and `|V| ≤ 22 ∨ 26 ≤ |V|`, unconditional (0 sorry).** -/
theorem conjecture190_s8_of_le_22_or_ge_26 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hs8 : secondSmallestDegree G = 8)
    (hn : Fintype.card V ≤ 22 ∨ 26 ≤ Fintype.card V)
    (hG : (Ls G + 1) / 2 ≤ (secondSmallestDegree G : ℝ)) : IsTraceable G :=
  conjecture190_s8_except_23alpha3_24_25 G hConn hs8 hG
    (by omega) (by omega) (fun _ _ _ h23 => by omega)

/-- **WOWII #190 for `s = secondSmallestDegree G = 8` and `|V| ≤ 22`, unconditional (0 sorry).** -/
theorem conjecture190_s8_of_le_22 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hs8 : secondSmallestDegree G = 8)
    (hn22 : Fintype.card V ≤ 22)
    (hG : (Ls G + 1) / 2 ≤ (secondSmallestDegree G : ℝ)) : IsTraceable G :=
  conjecture190_s8_of_le_22_or_ge_26 G hConn hs8 (Or.inl hn22) hG

/-! ### Section 4: `s = 9` Assembled Theorems -/

/-- **Unconditional non-1-tough closure for `s = 9, δ(G) < 9, |V| = 26` (0 sorry).** -/
theorem delZ_close_s9_n26_nonOneTough [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 9 ≤ G.degree v)
    (hdz : G.degree z < 9) (hn : Fintype.card V = 26)
    (hLs : Ls G < 2 * (9 : ℝ))
    (hnotTough : ¬ IsOneTough (G.induce {v : V | v ≠ z})) :
    IsTraceable G :=
  delZ_close_s789_of_sigma3 G hConn z (s := 9) (by omega) (by omega) hrest hdz
    (by omega) (by omega) hLs (Or.inr (Or.inl hnotTough))

/-- **WOWII #190 for `s = secondSmallestDegree G = 9`, full closure modulo
    `(n = 26, δ < 9, IsOneTough (G - z), α(G'[L]) ≥ 3)` and `n = 27` (0 sorry).** -/
theorem conjecture190_s9_except_26alpha3_27 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hs9 : secondSmallestDegree G = 9)
    (hG : (Ls G + 1) / 2 ≤ (secondSmallestDegree G : ℝ))
    (hne27 : Fintype.card V ≠ 27)
    (hres26 : ∀ z : V, G.degree z < 9 → (∀ v : V, v ≠ z → 9 ≤ G.degree v) →
      Fintype.card V = 26 → IsOneTough (G.induce {v : V | v ≠ z}) →
      ∀ x y w : V, x ≠ z → y ≠ z → w ≠ z →
        x ≠ y → x ≠ w → y ≠ w →
        G.Adj z x → G.Adj z y → G.Adj z w →
        G.degree x = 9 → G.degree y = 9 → G.degree w = 9 →
        G.Adj x y ∨ G.Adj x w ∨ G.Adj y w) :
    IsTraceable G := by
  classical
  have hLs : Ls G < 2 * (9 : ℝ) := by rw [hs9] at hG; norm_num at hG; linarith
  rcases branch_split_of_secondSmallestDegree G with hmin | ⟨z, hdz, hrest⟩
  · rw [hs9] at hmin
    exact theoremA_s_ge_5 G hConn (s := 9) (by omega) hmin (by norm_num; linarith)
  · rw [hs9] at hdz hrest
    by_cases hn18 : Fintype.card V ≤ 2 * 9
    · exact isTraceable_of_card_le_two_s G hConn hs9 hn18
    · by_cases hn22 : Fintype.card V ≤ 2 * 9 + 4
      · exact delZ_close_2s1_to_2s4_uncond_s89 G hConn z (s := 9) (by omega) hrest hdz
          (by omega) hn22 (by norm_num; linarith)
      · have hn27 : Fintype.card V ≤ 27 := delZ_card_le_27_of_s9 G hConn z hrest hLs
        have hn26 : Fintype.card V ≤ 26 := by omega
        by_cases hn25 : Fintype.card V ≤ 25
        · exact delZ_close_s789_of_sigma3 G hConn z (s := 9) (by omega) (by omega) hrest hdz
            (by omega) (by omega) hLs (Or.inl (by omega))
        · by_cases htough : IsOneTough (G.induce {v : V | v ≠ z})
          · exact delZ_close_s789_of_sigma3 G hConn z (s := 9) (by omega) (by omega) hrest hdz
              (by omega) (by omega) hLs (Or.inr (Or.inr (hres26 z hdz hrest (by omega) htough)))
          · exact delZ_close_s789_of_sigma3 G hConn z (s := 9) (by omega) (by omega) hrest hdz
              (by omega) (by omega) hLs (Or.inr (Or.inl htough))

/-- **WOWII #190 for `s = secondSmallestDegree G = 9` and `|V| ≤ 25 ∨ 28 ≤ |V|`, unconditional (0 sorry).** -/
theorem conjecture190_s9_of_le_25_or_ge_28 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hs9 : secondSmallestDegree G = 9)
    (hn : Fintype.card V ≤ 25 ∨ 28 ≤ Fintype.card V)
    (hG : (Ls G + 1) / 2 ≤ (secondSmallestDegree G : ℝ)) : IsTraceable G :=
  conjecture190_s9_except_26alpha3_27 G hConn hs9 hG
    (by omega) (fun _ _ _ h26 => by omega)

/-- **WOWII #190 for `s = secondSmallestDegree G = 9` and `|V| ≤ 25`, unconditional (0 sorry).** -/
theorem conjecture190_s9_of_le_25 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hs9 : secondSmallestDegree G = 9)
    (hn25 : Fintype.card V ≤ 25)
    (hG : (Ls G + 1) / 2 ≤ (secondSmallestDegree G : ℝ)) : IsTraceable G :=
  conjecture190_s9_of_le_25_or_ge_28 G hConn hs9 (Or.inl hn25) hG

end WOWII190
