import WOWII190.R38_S5_k6
import WOWII190.R38_S5_sockfib

set_option maxHeartbeats 1000000

/-!
# `R39_S5_K6.lean` — Unconditional closure of `S5_k6_sock_5to7` and `delZ_k6_s5_14to17` (0 sorry)

Closes `S5_k6_sock_5to7` (`R38_S5_k6.lean`) for all `5 ≤ Δ ≤ 7`, thereby discharging `sock_k6`
of `R38_S5_assemble2.lean` unconditionally.

## Proof structure
Let `fib : Fin 7 → Finset V` be the canonical fibre partition induced by `f`, with
`∑ i, (fib i).card = 3 + Δ` and `1 ≤ (fib i).card` (so `(fib i).card ≤ 4` for `Δ ≤ 7`).
Given a singleton `w1 ∈ fib j` with `¬ G.Adj z w1`, set `A := N(w1) ∩ S` (`5 ≤ |A| ≤ 6`) and
`Q := univ \ insert w1 A`.
For any `v ∈ fib i`, `r_v := |A \ N(v)| ≤ (fib i).card + [z ~ v]`, hence `C(r_v, 2)` is bounded by:
- `k = 1`: `[z ~ v]`
- `k = 2`: `1 + 2 * [z ~ v]`
- `k = 3`: `3 + 3 * [z ~ v]`
- `k = 4`: `6 + 4 * [z ~ v]`

1. **All `|fib i| ≤ 2`**: `∑_{v ∈ Q} C(r_v, 2) ≤ 20 + 2(Δ-4) + 4 + min(4, 2(Δ-4)) < (Δ-2) * 10 ≤ (Δ-2) * C(|A|, 2)`.
   Closed by `exists_lt_miss_powersetCard_s5` with `D = insert w1 S'` (`|S'| = 2`).
2. **`∃ i3, |fib i3| = 3`** (`Δ ∈ {6, 7}`, all other `|fib i| ≤ 2`):
   - `Δ = 6`: `∑_{v ∈ Q} C(r_v, 2) ≤ 20 + 9 + (t_{i3} + t_rest) + 2 t_{i3} ≤ 29 + 4 + 6 = 39 < 40`.
   - `Δ = 7`: `∑_{v ∈ Q} C(r_v, 2) ≤ 20 + 9 + 2 + 2(t_{i3} + t_rest) + t_{i3} ≤ 31 + 8 + 3 = 42 < 50`.
   Closed by `exists_lt_miss_powersetCard_s5`.
3. **`∃ i4, |fib i4| = 4`** (`Δ = 7`, all other 6 fibres singletons, `F := fib i4`):
   - `|A| = 6`: `S \ A = ∅`, so `∑_{v ∈ Q} C(r_v, 2) ≤ 15 + 24 + 4 * 4 = 55 < 75 = 5 * C(6, 2)`.
   - `|A| = 5` (unique `s* ∈ S \ A`): 4-way split on `|N(v) ∩ A|` for `v ∈ F`:
     * Subcase I (`∃ v ∈ F, 1 ≤ |N(v) ∩ A| ≤ 2`): pick `x ∈ N(v) ∩ A`; pigeonhole over `y ∈ A \ {x}`
       gives `D = {w1, x, y, v}` with `|R(D)| ≤ 3` (`∑ ≤ 8 + 4 = 12 < 16`).
     * Subcase II (`∀ v ∈ F, |N(v) ∩ A| = 0`): every `v ∈ F` has `v ~ s*, v ~ z`, so `N(z) = F`
       and every singleton `w` has `|N(w) ∩ A| ≥ 4`. By `hConn`, `s*` has a neighbour `x ∈ A`
       (`D = {w1, x, y, s*}`, `|R| ≤ 1`) or `w ∈ W1 \ {w1}` (`D = {w, x, y, s*}`, `|R| ≤ 2`).
     * Subcase III (`∃ v1 ∈ F, 3 ≤ |N(v1) ∩ A|` and `∃ v2 ∈ F, |N(v2) ∩ A| = 0`): `v2` dominates
       `F ∪ {s*, z}` and `t_W ≤ 3`; pigeonhole over `x ∈ N(v1) ∩ A` (`≥ 3`) gives `D = {w1, x, v1, v2}`
       with `|R| ≤ 2` (`5 + 3 = 8 < 9`).
     * Subcase IV (`∀ v ∈ F, 3 ≤ |N(v) ∩ A|`): every `v ∈ F` has `r_v ≤ 2`, `C(r_v, 2) ≤ 1`,
       so `∑_{v ∈ Q} C(r_v, 2) ≤ 10 + 10 + 4 + 4 = 28 < 50`, closed by `exists_lt_miss_powersetCard_s5`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma choose2_bound_k (r k : ℕ) (hk : 1 ≤ k) (hk4 : k ≤ 4) (hz : Bool)
    (hr : r ≤ k + if hz then 1 else 0) :
    Nat.choose r 2 ≤ (if k = 1 then 0 else if k = 2 then 1 else if k = 3 then 3 else 6) +
      k * (if hz then 1 else 0) := by
  have h1 : Nat.choose r 2 ≤ Nat.choose (k + if hz then 1 else 0) 2 := Nat.choose_le_choose 2 hr
  have hc4 : Nat.choose 4 2 = 6 := by decide
  have hc5 : Nat.choose 5 2 = 10 := by decide
  cases hz <;> interval_cases k <;> simp [hc4, hc5] at h1 ⊢ <;> omega

/-- **Unconditional proof of `S5_k6_sock_5to7`** (0 sorry). -/
theorem S5_k6_sock_5to7_proved (G : SimpleGraph V) [DecidableRel G.Adj] (hConn : G.Connected) (z : V)
    (Δ : ℕ) (hΔ4 : 4 ≤ Δ) (hΔ7 : Δ ≤ 7) (hn : Fintype.card V = 10 + Δ)
    (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v) (hdz : G.degree z < 5) (hLs : Ls G < 10)
    (S : Finset V) (hzS : z ∉ S) (hScard : S.card = 6)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 7) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    S5_k6_sock_5to7 G hConn z Δ hΔ4 hΔ7 hn hrest hdz hLs S hzS hScard f hf hno := by
  classical
  dsimp only [S5_k6_sock_5to7]
  intro hΔ5 w1 ⟨jw1, hjw1_card, hw1_fib⟩ hw1_nz
  let fib : Fin 7 → Finset V := fun i =>
    Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = i)
  -- ## 0. Basic fibre partition properties
  have hfib_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 7)) fib := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]; intro x hxi hxj
    simp only [fib, mem_filter, mem_univ, true_and] at hxi hxj
    obtain ⟨h1, e1⟩ := hxi; obtain ⟨h2, e2⟩ := hxj
    exact hij (e1.symm.trans e2)
  let M : Finset V := Finset.univ.biUnion fib
  have hM_notZS : ∀ v ∈ M, v ≠ z ∧ v ∉ S := by
    intro v hv; obtain ⟨i, _, hvi⟩ := mem_biUnion.mp hv
    exact (mem_filter.mp hvi).2.choose
  have hpart : ∀ v : V, v = z ∨ v ∈ S ∨ ∃ i : Fin 7, v ∈ fib i := by
    intro v
    by_cases hvz : v = z; exact Or.inl hvz
    by_cases hvS : v ∈ S; exact Or.inr (Or.inl hvS)
    exact Or.inr (Or.inr ⟨f ⟨v, hvz, hvS⟩, mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvS⟩, rfl⟩⟩)
  have hM_eq_sdiff : M = Finset.univ \ insert z S := by
    ext v; simp only [M, mem_biUnion, mem_univ, true_and, mem_sdiff, mem_insert, not_or]
    constructor
    · rintro ⟨i, hvi⟩; exact (mem_filter.mp hvi).2.choose
    · rintro ⟨hvz, hvS⟩; exact ⟨f ⟨v, hvz, hvS⟩, mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvS⟩, rfl⟩⟩
  have hM_card : M.card = 3 + Δ := by
    rw [hM_eq_sdiff, card_sdiff_of_subset (subset_univ _), card_univ, card_insert_of_notMem hzS,
      hScard, hn]; omega
  have hsum_fib : ∑ i : Fin 7, (fib i).card = 3 + Δ := by
    rw [← card_biUnion (hfib_disj.subset (subset_univ _))]; exact hM_card
  have hfib_pos : ∀ i : Fin 7, 1 ≤ (fib i).card := fun i => by
    obtain ⟨w, hw⟩ := hf i
    exact card_pos.mpr ⟨w.1, mem_filter.mpr ⟨mem_univ w.1, w.2, hw⟩⟩
  have hfib_le4 : ∀ i : Fin 7, (fib i).card ≤ 4 := fun i => by
    have hsp := add_sum_erase (Finset.univ : Finset (Fin 7)) (fun j => (fib j).card) (mem_univ i)
    have hoth : 6 ≤ ∑ j ∈ Finset.univ.erase i, (fib j).card := by
      calc 6 = ∑ _j ∈ Finset.univ.erase i, (1 : ℕ) := by
            rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        _ ≤ _ := sum_le_sum fun j _ => hfib_pos j
    omega
  have hno_fib : ∀ i j : Fin 7, i ≠ j → ∀ x ∈ fib i, ∀ y ∈ fib j, ¬ G.Adj x y := by
    intro i j hij x hx y hy hxy
    simp only [fib, mem_filter, mem_univ, true_and] at hx hy
    obtain ⟨hx', hfx⟩ := hx; obtain ⟨hy', hfy⟩ := hy
    exact hij (hfx.symm.trans ((hno ⟨x, hx'⟩ ⟨y, hy'⟩ hxy).trans hfy))
  have hneigh_fib : ∀ i : Fin 7, ∀ v ∈ fib i,
      G.neighborFinset v ⊆ (fib i).erase v ∪ ((G.neighborFinset v ∩ S) ∪
        (if G.Adj z v then {z} else ∅)) := by
    intro i v hv x hx
    have hvx : G.Adj v x := (G.mem_neighborFinset v x).mp hx
    rcases hpart x with rfl | hxS | ⟨k, hxk⟩
    · exact mem_union_right _ (mem_union_right _ (by simp [hvx.symm]))
    · exact mem_union_right _ (mem_union_left _ (mem_inter.mpr ⟨hx, hxS⟩))
    · by_cases hik : i = k
      · exact mem_union_left _ (mem_erase.mpr ⟨hvx.ne.symm, hik ▸ hxk⟩)
      · exact absurd hvx (hno_fib i k hik v hv x hxk)
  have hdegS_lb : ∀ i : Fin 7, ∀ v ∈ fib i,
      6 - (fib i).card ≤ (G.neighborFinset v ∩ S).card + (if G.Adj z v then 1 else 0) := by
    intro i v hv
    have hvM : v ∈ M := mem_biUnion.mpr ⟨i, mem_univ i, hv⟩
    have hdeg := hrest v (hM_notZS v hvM).1
    rw [← G.card_neighborFinset_eq_degree] at hdeg
    have h1 := (card_le_card (hneigh_fib i v hv)).trans (card_union_le _ _)
    have h2 := card_union_le (G.neighborFinset v ∩ S) (if G.Adj z v then ({z} : Finset V) else ∅)
    have h3 : (if G.Adj z v then ({z} : Finset V) else ∅).card = if G.Adj z v then 1 else 0 := by
      split_ifs <;> simp
    rw [card_erase_of_mem hv] at h1
    have hpos := hfib_pos i
    omega
  -- ## 1. Properties of `w1` and `A = N(w1) ∩ S`
  have hw1_fib' : w1 ∈ fib jw1 := hw1_fib
  have hw1M : w1 ∈ M := mem_biUnion.mpr ⟨jw1, mem_univ jw1, hw1_fib'⟩
  have hw1z : w1 ≠ z := (hM_notZS w1 hw1M).1
  have hw1S : w1 ∉ S := (hM_notZS w1 hw1M).2
  let A : Finset V := G.neighborFinset w1 ∩ S
  have hAS : A ⊆ S := inter_subset_right
  have hA_ge5 : 5 ≤ A.card := by
    have h := hdegS_lb jw1 w1 hw1_fib'
    change (fib jw1).card = 1 at hjw1_card
    rw [hjw1_card] at h; simp only [hw1_nz, ↓reduceIte, add_zero] at h; exact h
  have hA_le6 : A.card ≤ 6 := (card_le_card hAS).trans (le_of_eq hScard)
  let Q : Finset V := Finset.univ \ insert w1 A
  -- Standard pigeonhole closure via `D = insert w1 S'` (`|S'| = 2`)
  have hclose_pair : ∑ v ∈ Q, ((A \ G.neighborFinset v).powersetCard 2).card <
      (Δ - 2) * (A.powersetCard 2).card → False := by
    intro hsum_Q
    obtain ⟨S', hS'mem, hS'lt⟩ := exists_lt_miss_powersetCard_s5 G A Q 2 (Δ - 2) hsum_Q
    obtain ⟨hS'sub, hS'c⟩ := mem_powersetCard.mp hS'mem
    let D := insert w1 S'
    have hD_c : D.card ≤ 3 := (card_insert_le _ _).trans (by omega)
    have hD_conn : (G.induce (D : Set V)).Connected :=
      connected_insert_star G w1 S' fun s hs => (G.mem_neighborFinset w1 s).mp (mem_inter.mp (hS'sub hs)).1
    let Uncov := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
    have hUncov_sub : Uncov ⊆ Q.filter (fun v => ∀ s ∈ S', ¬ G.Adj s v) := fun v hv => by
      have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ v, fun h => ?_⟩, fun s hs => hvno s (mem_insert_of_mem hs)⟩
      rcases mem_insert.mp h with rfl | hvA
      · exact hvnotD (mem_insert_self _ _)
      · exact hvno w1 (mem_insert_self _ _) ((G.mem_neighborFinset w1 v).mp (mem_inter.mp hvA).1)
    have hUncov_le : Uncov.card ≤ Δ - 3 := by have := card_le_card hUncov_sub; omega
    exact cds_absurd_of_uncov G hConn Δ hn hLs D ⟨w1, mem_insert_self _ _⟩ hD_conn (by
      dsimp only [Uncov] at hUncov_le; omega)
  -- Per-vertex miss-pair bound for `v ∈ fib i`
  have hmiss_fib : ∀ i : Fin 7, ∀ v ∈ fib i,
      ((A \ G.neighborFinset v).powersetCard 2).card ≤
        (if (fib i).card = 1 then 0 else if (fib i).card = 2 then 1 else if (fib i).card = 3 then 3 else 6) +
        (fib i).card * (if G.Adj z v then 1 else 0) := by
    intro i v hv
    rw [card_powersetCard]
    have hr : (A \ G.neighborFinset v).card ≤ (fib i).card + (if G.Adj z v then 1 else 0) := by
      have hsub : A \ G.neighborFinset v ⊆ S \ G.neighborFinset v := sdiff_subset_sdiff hAS subset_rfl
      have h1 := card_le_card hsub
      have h2 : (S \ G.neighborFinset v).card + (G.neighborFinset v ∩ S).card = S.card := by
        rw [inter_comm]; exact card_sdiff_add_card_inter S (G.neighborFinset v)
      have h3 := hdegS_lb i v hv
      omega
    have hcb := choose2_bound_k (A \ G.neighborFinset v).card (fib i).card (hfib_pos i) (hfib_le4 i)
      (decide (G.Adj z v)) (by by_cases h : G.Adj z v <;> simp [h] at hr ⊢ <;> omega)
    by_cases h : G.Adj z v <;> simp [h] at hcb ⊢ <;> omega
  -- Split `Q ⊆ insert z ((S \ A) ∪ M)`
  have hQ_sum_le : ∑ v ∈ Q, ((A \ G.neighborFinset v).powersetCard 2).card ≤
      (A.powersetCard 2).card + (6 - A.card) * (A.powersetCard 2).card +
      ∑ i : Fin 7, ∑ v ∈ fib i, ((A \ G.neighborFinset v).powersetCard 2).card := by
    have hQ_sub : Q ⊆ insert z ((S \ A) ∪ M) := fun v hv => by
      have hvn := (mem_sdiff.mp hv).2
      rcases hpart v with rfl | hvS | ⟨i, hvi⟩
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_union_left _ (mem_sdiff.mpr ⟨hvS, fun h => hvn (mem_insert_of_mem h)⟩))
      · exact mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ i, hvi⟩))
    have hdisj_SA_M : Disjoint (S \ A) M := by
      rw [Finset.disjoint_left]; intro v hv1 hv2; exact (hM_notZS v hv2).2 (mem_sdiff.mp hv1).1
    have hz_not : z ∉ (S \ A) ∪ M := fun h => by
      rcases mem_union.mp h with h1 | h2
      · exact hzS (mem_sdiff.mp h1).1
      · exact (hM_notZS z h2).1 rfl
    have h1 : ∑ v ∈ Q, ((A \ G.neighborFinset v).powersetCard 2).card ≤
        ∑ v ∈ insert z ((S \ A) ∪ M), ((A \ G.neighborFinset v).powersetCard 2).card :=
      sum_le_sum_of_subset_of_nonneg hQ_sub (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert hz_not, sum_union hdisj_SA_M, sum_biUnion (hfib_disj.subset (subset_univ _))] at h1
    have hz_le : ((A \ G.neighborFinset z).powersetCard 2).card ≤ (A.powersetCard 2).card :=
      card_le_card (powersetCard_mono sdiff_subset)
    have hSA_le : ∑ v ∈ S \ A, ((A \ G.neighborFinset v).powersetCard 2).card ≤
        (6 - A.card) * (A.powersetCard 2).card := by
      have hSAc : (S \ A).card = 6 - A.card := by rw [card_sdiff_of_subset hAS, hScard]
      calc _ ≤ ∑ _v ∈ S \ A, (A.powersetCard 2).card :=
            sum_le_sum fun _ _ => card_le_card (powersetCard_mono sdiff_subset)
        _ = (6 - A.card) * (A.powersetCard 2).card := by rw [sum_const, hSAc, smul_eq_mul]
    omega
  -- Helper: `t_i := |N(z) ∩ fib i|` and `∑ t_i ≤ 4`
  let tf : Fin 7 → ℕ := fun i => (fib i).filter (fun v => G.Adj z v) |>.card
  have htf_eq : ∀ i : Fin 7, ∑ v ∈ fib i, (if G.Adj z v then (1 : ℕ) else 0) = tf i := fun i => by
    dsimp only [tf]; rw [card_filter]
  have htf_le_fib : ∀ i : Fin 7, tf i ≤ (fib i).card := fun i => card_filter_le _ _
  have htf_sum_le4 : ∑ i : Fin 7, tf i ≤ 4 := by
    have hsub : Finset.univ.biUnion (fun i : Fin 7 => (fib i).filter (fun v => G.Adj z v)) ⊆
        G.neighborFinset z := fun v hv => by
      obtain ⟨i, _, hvi⟩ := mem_biUnion.mp hv
      exact (G.mem_neighborFinset z v).mpr (mem_filter.mp hvi).2
    have hdisj' : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 7))
        (fun i => (fib i).filter (fun v => G.Adj z v)) := fun i hi j hj hij =>
      Disjoint.mono (filter_subset _ _) (filter_subset _ _) (hfib_disj hi hj hij)
    have hc := card_le_card hsub
    rw [card_biUnion (hdisj'.subset (subset_univ _)), G.card_neighborFinset_eq_degree] at hc
    exact le_trans hc (by omega)
  have hApow_lb : (A.card = 5 ∧ (A.powersetCard 2).card = 10) ∨
      (A.card = 6 ∧ (A.powersetCard 2).card = 15) := by
    rcases (show A.card = 5 ∨ A.card = 6 by omega) with h5 | h6
    · exact Or.inl ⟨h5, by rw [card_powersetCard, h5]; decide⟩
    · exact Or.inr ⟨h6, by rw [card_powersetCard, h6]; decide⟩
  -- ## 2. Three-way split on `max (fib i).card ∈ {≤2, 3, 4}`
  by_cases hex4 : ∃ i4 : Fin 7, (fib i4).card = 4
  · -- ### Branch 3: `∃ i4, (fib i4).card = 4` (`Δ = 7`, all other 6 fibres singletons)
    obtain ⟨i4, hi4_card⟩ := hex4
    have hoth_ge6 : 6 ≤ ∑ i ∈ Finset.univ.erase i4, (fib i).card := by
      calc 6 = ∑ _i ∈ Finset.univ.erase i4, (1 : ℕ) := by
            rw [sum_const, card_erase_of_mem (mem_univ i4), card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        _ ≤ _ := sum_le_sum fun i _ => hfib_pos i
    have hsp4 := add_sum_erase (Finset.univ : Finset (Fin 7)) (fun i => (fib i).card) (mem_univ i4)
    have hΔ7_eq : Δ = 7 := by omega
    have hoth_sum6 : ∑ i ∈ Finset.univ.erase i4, (fib i).card = 6 := by omega
    have hoth_eq1 : ∀ i : Fin 7, i ≠ i4 → (fib i).card = 1 := fun i hi => by
      have hi_mem : i ∈ Finset.univ.erase i4 := mem_erase.mpr ⟨hi, mem_univ i⟩
      have hsp := add_sum_erase (Finset.univ.erase i4) (fun j => (fib j).card) hi_mem
      have h5 : 5 ≤ ∑ j ∈ (Finset.univ.erase i4).erase i, (fib j).card := by
        calc 5 = ∑ _j ∈ (Finset.univ.erase i4).erase i, (1 : ℕ) := by
              rw [sum_const, card_erase_of_mem hi_mem, card_erase_of_mem (mem_univ i4),
                card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
          _ ≤ _ := sum_le_sum fun j _ => hfib_pos j
      have := hfib_pos i; omega
    -- Sub-branch 3a: `|A| = 6` closes by pigeonhole (`55 < 75`)
    rcases hApow_lb with ⟨hA5, hAp10⟩ | ⟨hA6, hAp15⟩
    · -- Sub-branch 3b: `Δ = 7`, `|A| = 5`, `F := fib i4` (`|F| = 4`)
      let F : Finset V := fib i4
      let W1 : Finset V := (Finset.univ.erase i4).biUnion fib
      have hFcard : F.card = 4 := hi4_card
      have hW1card : W1.card = 6 := by
        rw [card_biUnion (hfib_disj.subset (subset_univ _))]; exact hoth_sum6
      have hDisjFW1 : Disjoint F W1 := by
        rw [Finset.disjoint_left]; intro v hvF hvW
        obtain ⟨j, hj, hvj⟩ := mem_biUnion.mp hvW
        exact (Finset.disjoint_left.mp (hfib_disj (mem_univ i4) (mem_univ j) (mem_erase.mp hj).1.symm)) hvF hvj
      have hM_eq_FW1 : M = F ∪ W1 := by
        ext v; simp only [M, F, W1, mem_biUnion, mem_univ, true_and, mem_union, mem_erase]
        constructor
        · rintro ⟨i, hvi⟩
          by_cases hi : i = i4; exact Or.inl (hi ▸ hvi); exact Or.inr ⟨i, ⟨hi, trivial⟩, hvi⟩
        · rintro (h | ⟨i, _, hvi⟩); exact ⟨i4, h⟩; exact ⟨i, hvi⟩
      have hw1_W1 : w1 ∈ W1 := by
        have hne : jw1 ≠ i4 := fun h => by
          change (fib jw1).card = 1 at hjw1_card; rw [h, hi4_card] at hjw1_card; omega
        exact mem_biUnion.mpr ⟨jw1, mem_erase.mpr ⟨hne, mem_univ jw1⟩, hw1_fib'⟩
      -- Unique `s* ∈ S \ A`
      have hSA_card1 : (S \ A).card = 1 := by rw [card_sdiff_of_subset hAS, hScard, hA5]
      obtain ⟨sstar, hsstar_eq⟩ := Finset.card_eq_one.mp hSA_card1
      have hsstar_S : sstar ∈ S := (mem_sdiff.mp (hsstar_eq ▸ mem_singleton_self sstar)).1
      have hsstar_nA : sstar ∉ A := (mem_sdiff.mp (hsstar_eq ▸ mem_singleton_self sstar)).2
      have hS_eq : S = insert sstar A := by
        have h := Finset.union_sdiff_of_subset hAS
        rw [hsstar_eq, Finset.union_comm, Finset.singleton_union] at h; exact h.symm
      have hW1_missA : ∀ w ∈ W1, (A \ G.neighborFinset w).card ≤ 1 + if G.Adj z w then 1 else 0 := by
        intro w hw
        obtain ⟨j, hj, hwj⟩ := mem_biUnion.mp hw
        have hj1 : (fib j).card = 1 := hoth_eq1 j (mem_erase.mp hj).1
        have h1 := hdegS_lb j w hwj; rw [hj1] at h1
        have hsub : A \ G.neighborFinset w ⊆ S \ G.neighborFinset w := sdiff_subset_sdiff hAS subset_rfl
        have h2 := card_le_card hsub
        have h3 : (S \ G.neighborFinset w).card + (G.neighborFinset w ∩ S).card = S.card := by
          rw [inter_comm]; exact card_sdiff_add_card_inter S (G.neighborFinset w)
        omega
      -- 4-way split on `|N(v) ∩ A|` for `v ∈ F`
      by_cases hSubI : ∃ v ∈ F, 1 ≤ (G.neighborFinset v ∩ A).card ∧ (G.neighborFinset v ∩ A).card ≤ 2
      · -- #### Subcase I: `∃ v ∈ F, 1 ≤ |N(v) ∩ A| ≤ 2`
        obtain ⟨v, hvF, hvA_lo, hvA_hi⟩ := hSubI
        obtain ⟨x, hx_mem⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset v ∩ A).card)
        have hvx : G.Adj v x := (G.mem_neighborFinset v x).mp (mem_inter.mp hx_mem).1
        have hxA : x ∈ A := (mem_inter.mp hx_mem).2
        have hw1x : G.Adj w1 x := (G.mem_neighborFinset w1 x).mp (mem_inter.mp hxA).1
        let A' : Finset V := A.erase x
        have hA'card : A'.card = 4 := by rw [card_erase_of_mem hxA, hA5]
        let Q' : Finset V := (Finset.univ \ (insert w1 (A ∪ insert v (G.neighborFinset v)))).filter
          (fun q => ¬ G.Adj x q)
        have hsum_Q' : ∑ y ∈ A', (Q'.filter (fun q => ¬ G.Adj y q)).card < 4 * A'.card := by
          have hswap : ∑ y ∈ A', (Q'.filter (fun q => ¬ G.Adj y q)).card =
              ∑ q ∈ Q', (A' \ G.neighborFinset q).card := by
            have hL : ∀ y ∈ A', (Q'.filter (fun q => ¬ G.Adj y q)).card =
                ∑ q ∈ Q', (if ¬ G.Adj y q then 1 else 0) := fun y _ => by rw [card_filter]
            have hR : ∀ q ∈ Q', (A' \ G.neighborFinset q).card =
                ∑ y ∈ A', (if ¬ G.Adj y q then 1 else 0) := fun q _ => by
              rw [← card_filter]; congr 1; ext y
              simp only [mem_sdiff, mem_filter, G.mem_neighborFinset]
              exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 h.symm⟩, fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 h.symm⟩⟩
            rw [sum_congr rfl hL, sum_comm, ← sum_congr rfl hR]
          rw [hswap]
          let QW := Q' ∩ W1.erase w1
          let QR := Q' \ W1.erase w1
          have hQ'_split : Q' = QW ∪ QR := (inter_union_sdiff_s5 Q' (W1.erase w1)).symm
          have hQ'_disj : Disjoint QW QR := Finset.disjoint_left.mpr fun q h1 h2 =>
            (mem_sdiff.mp h2).2 (mem_inter.mp h1).2
          have hQW_sum : ∑ q ∈ QW, (A' \ G.neighborFinset q).card ≤ 4 := by
            have hterm : ∀ q ∈ QW, (A' \ G.neighborFinset q).card ≤ if G.Adj z q then 1 else 0 := by
              intro q hq
              have hqQ' : q ∈ Q' := (mem_inter.mp hq).1
              have hqW1 : q ∈ W1 := erase_subset _ _ (mem_inter.mp hq).2
              have hnxq : ¬ G.Adj x q := (mem_filter.mp hqQ').2
              have hx_in : x ∈ A \ G.neighborFinset q :=
                mem_sdiff.mpr ⟨hxA, fun h => hnxq ((G.mem_neighborFinset q x).mp h).symm⟩
              have heq : A' \ G.neighborFinset q = (A \ G.neighborFinset q).erase x := by
                ext y; simp only [A', mem_sdiff, mem_erase]; tauto
              rw [heq, card_erase_of_mem hx_in]
              have := hW1_missA q hqW1; omega
            have hsub_z : QW.filter (fun q => G.Adj z q) ⊆ G.neighborFinset z := fun q hq =>
              (G.mem_neighborFinset z q).mpr (mem_filter.mp hq).2
            calc ∑ q ∈ QW, (A' \ G.neighborFinset q).card
                ≤ ∑ q ∈ QW, (if G.Adj z q then 1 else 0) := sum_le_sum hterm
              _ = (QW.filter (fun q => G.Adj z q)).card := (card_filter _ _).symm
              _ ≤ (G.neighborFinset z).card := card_le_card hsub_z
              _ = G.degree z := G.card_neighborFinset_eq_degree z
              _ ≤ 4 := by omega
          have hQR_card : QR.card ≤ 2 := by
            let B5 : Finset V := insert z (insert sstar (F.erase v))
            have hB5_card : B5.card = 5 := by
              have hzs : z ∉ insert sstar (F.erase v) := fun h => by
                rcases mem_insert.mp h with h1 | h2
                · exact hzS (h1 ▸ hsstar_S)
                · exact (hM_notZS z (hM_eq_FW1 ▸ mem_union_left _ (erase_subset _ _ h2))).1 rfl
              have hsF : sstar ∉ F.erase v := fun h =>
                (hM_notZS sstar (hM_eq_FW1 ▸ mem_union_left _ (erase_subset _ _ h))).2 hsstar_S
              dsimp only [B5]
              rw [card_insert_of_notMem hzs, card_insert_of_notMem hsF, card_erase_of_mem hvF, hFcard]
            have hQR_sub : QR ⊆ B5 \ G.neighborFinset v := fun q hq => by
              have hqQ' : q ∈ Q' := (mem_sdiff.mp hq).1
              have hqNW : q ∉ W1.erase w1 := (mem_sdiff.mp hq).2
              have hq_not := (mem_sdiff.mp (mem_filter.mp hqQ').1).2
              have hq_notNv : q ∉ G.neighborFinset v := fun h =>
                hq_not (mem_insert_of_mem (mem_union_right _ (mem_insert_of_mem h)))
              have hq_nev : q ≠ v := fun h => by
                subst h; exact hq_not (mem_insert_of_mem (mem_union_right _ (mem_insert_self q _)))
              have hq_new1 : q ≠ w1 := fun h => by subst h; exact hq_not (mem_insert_self q _)
              refine mem_sdiff.mpr ⟨?_, hq_notNv⟩
              rcases hpart q with hqz | hqS | ⟨i, hqi⟩
              · rw [hqz]; exact mem_insert_self z _
              · rw [hS_eq] at hqS
                rcases mem_insert.mp hqS with hqs | hqA
                · rw [hqs]; exact mem_insert_of_mem (mem_insert_self sstar _)
                · exact absurd (mem_insert_of_mem (mem_union_left _ hqA)) hq_not
              · have hqM : q ∈ M := mem_biUnion.mpr ⟨i, mem_univ i, hqi⟩
                rw [hM_eq_FW1] at hqM
                rcases mem_union.mp hqM with hqF | hqW
                · exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hq_nev, hqF⟩))
                · exact absurd (mem_erase.mpr ⟨hq_new1, hqW⟩) hqNW
            have hNv_sub : G.neighborFinset v ⊆ (G.neighborFinset v ∩ A) ∪ (G.neighborFinset v ∩ B5) := by
              intro y hy
              have h1 := hneigh_fib i4 v hvF hy
              rcases mem_union.mp h1 with hyF | hy2
              · exact mem_union_right _ (mem_inter.mpr ⟨hy, mem_insert_of_mem (mem_insert_of_mem hyF)⟩)
              · rcases mem_union.mp hy2 with hyS | hyz
                · have hyS' : y ∈ S := (mem_inter.mp hyS).2
                  rw [hS_eq] at hyS'
                  rcases mem_insert.mp hyS' with hys | hyA
                  · rw [hys] at hy ⊢; exact mem_union_right _ (mem_inter.mpr ⟨hy, mem_insert_of_mem (mem_insert_self sstar _)⟩)
                  · exact mem_union_left _ (mem_inter.mpr ⟨hy, hyA⟩)
                · split_ifs at hyz with hzv
                  · have hy_z := mem_singleton.mp hyz; rw [hy_z] at hy ⊢
                    exact mem_union_right _ (mem_inter.mpr ⟨hy, mem_insert_self z _⟩)
                  · exact absurd hyz (notMem_empty y)
            have hdegv := hrest v (hM_notZS v (hM_eq_FW1 ▸ mem_union_left _ hvF)).1
            rw [← G.card_neighborFinset_eq_degree] at hdegv
            have hcard_Nv := (card_le_card hNv_sub).trans (card_union_le _ _)
            have hB5_inter : (B5 \ G.neighborFinset v).card + (G.neighborFinset v ∩ B5).card = B5.card := by
              rw [inter_comm]; exact card_sdiff_add_card_inter B5 (G.neighborFinset v)
            have h1 := card_le_card hQR_sub
            omega
          have hQR_sum : ∑ q ∈ QR, (A' \ G.neighborFinset q).card ≤ 8 := by
            calc ∑ q ∈ QR, (A' \ G.neighborFinset q).card
                ≤ ∑ _q ∈ QR, (4 : ℕ) := sum_le_sum fun q _ => (card_le_card sdiff_subset).trans (le_of_eq hA'card)
              _ = QR.card * 4 := by rw [sum_const, smul_eq_mul]
              _ ≤ 8 := by omega
          rw [hQ'_split, sum_union hQ'_disj, hA'card]; omega
        -- Pigeonhole over `y ∈ A'`
        have hex_y : ∃ y ∈ A', (Q'.filter (fun q => ¬ G.Adj y q)).card < 4 := by
          by_contra hall; push Not at hall
          have hge : 4 * A'.card ≤ ∑ y ∈ A', (Q'.filter (fun q => ¬ G.Adj y q)).card := by
            calc 4 * A'.card = ∑ _y ∈ A', (4 : ℕ) := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
              _ ≤ _ := sum_le_sum hall
          omega
        obtain ⟨y, hyA', hy_lt4⟩ := hex_y
        have hyA : y ∈ A := erase_subset _ _ hyA'
        have hw1y : G.Adj w1 y := (G.mem_neighborFinset w1 y).mp (mem_inter.mp hyA).1
        let D : Finset V := insert v (insert y (insert x {w1}))
        have hDcard : D.card ≤ 4 :=
          (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
            (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton])))))
        have hDconn : (G.induce (D : Set V)).Connected := by
          have h1 : (G.induce ((insert x {w1} : Finset V) : Set V)).Connected := by
            refine connected_insert_star G x {w1} fun u hu => ?_
            rw [mem_singleton.mp hu]; exact hw1x.symm
          have h2 : (G.induce ((insert y (insert x {w1}) : Finset V) : Set V)).Connected :=
            connected_insert_of_adj G (insert x {w1}) h1 y w1
              (mem_insert_of_mem (mem_singleton_self w1)) hw1y
          exact connected_insert_of_adj G (insert y (insert x {w1})) h2 v x
            (mem_insert_of_mem (mem_insert_self x _)) hvx.symm
        let Uncov := (Finset.univ \ D).filter (fun q => ∀ d ∈ D, ¬ G.Adj d q)
        have hUsub : Uncov ⊆ Q'.filter (fun q => ¬ G.Adj y q) := fun q hq => by
          have hqnotD := (mem_sdiff.mp (mem_filter.mp hq).1).2
          have hqno := (mem_filter.mp hq).2
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ q, fun hm => ?_⟩,
            hqno x (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self x _)))⟩,
            hqno y (mem_insert_of_mem (mem_insert_self y _))⟩
          rcases mem_insert.mp hm with hqw1 | hm1
          · exact hqnotD (hqw1 ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self w1))))
          · rcases mem_union.mp hm1 with hqA | hm2
            · exact hqno w1 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self w1))))
                ((G.mem_neighborFinset w1 q).mp (mem_inter.mp hqA).1)
            · rcases mem_insert.mp hm2 with hqv_eq | hqv
              · exact hqnotD (hqv_eq ▸ mem_insert_self v _)
              · exact hqno v (mem_insert_self v _) ((G.mem_neighborFinset v q).mp hqv)
        have hUle3 : Uncov.card ≤ 3 := by have := card_le_card hUsub; omega
        exact cds_absurd_of_uncov G hConn Δ hn hLs D ⟨v, mem_insert_self v _⟩ hDconn
          (by rw [hΔ7_eq]; dsimp only [Uncov] at hUle3; omega)
      · -- `¬ hSubI`: every `v ∈ F` has `|N(v) ∩ A| = 0` or `3 ≤ |N(v) ∩ A|`
        push Not at hSubI
        have hF_dich : ∀ v ∈ F, (G.neighborFinset v ∩ A).card = 0 ∨ 3 ≤ (G.neighborFinset v ∩ A).card := by
          intro v hv
          by_cases h0 : (G.neighborFinset v ∩ A).card = 0
          · exact Or.inl h0
          · exact Or.inr (by have := hSubI v hv (by omega); omega)
        -- Helper: any `v ∈ F` with `|N(v) ∩ A| = 0` is adjacent to `F.erase v`, `sstar`, and `z`
        have hF0_full : ∀ v ∈ F, (G.neighborFinset v ∩ A).card = 0 →
            G.Adj v sstar ∧ G.Adj v z ∧ ∀ u ∈ F, u ≠ v → G.Adj v u := by
          intro v hvF h0
          let B5 : Finset V := insert z (insert sstar (F.erase v))
          have hB5_card : B5.card = 5 := by
            have hzs : z ∉ insert sstar (F.erase v) := fun h => by
              rcases mem_insert.mp h with h1 | h2
              · exact hzS (h1 ▸ hsstar_S)
              · exact (hM_notZS z (hM_eq_FW1 ▸ mem_union_left _ (erase_subset _ _ h2))).1 rfl
            have hsF : sstar ∉ F.erase v := fun h =>
              (hM_notZS sstar (hM_eq_FW1 ▸ mem_union_left _ (erase_subset _ _ h))).2 hsstar_S
            dsimp only [B5]
            rw [card_insert_of_notMem hzs, card_insert_of_notMem hsF, card_erase_of_mem hvF, hFcard]
          have hsub : G.neighborFinset v ⊆ B5 := fun y hy => by
            have h1 := hneigh_fib i4 v hvF hy
            rcases mem_union.mp h1 with hyF | hy2
            · exact mem_insert_of_mem (mem_insert_of_mem hyF)
            · rcases mem_union.mp hy2 with hyS | hyz
              · have hyS' : y ∈ S := (mem_inter.mp hyS).2
                rw [hS_eq] at hyS'
                rcases mem_insert.mp hyS' with hys | hyA
                · rw [hys]; exact mem_insert_of_mem (mem_insert_self sstar _)
                · exfalso
                  have : y ∈ G.neighborFinset v ∩ A := mem_inter.mpr ⟨hy, hyA⟩
                  rw [card_eq_zero.mp h0] at this; exact notMem_empty y this
              · split_ifs at hyz with hzv
                · rw [mem_singleton.mp hyz]; exact mem_insert_self z _
                · exact absurd hyz (notMem_empty y)
          have hdegv := hrest v (hM_notZS v (hM_eq_FW1 ▸ mem_union_left _ hvF)).1
          rw [← G.card_neighborFinset_eq_degree] at hdegv
          have heq : G.neighborFinset v = B5 := eq_of_subset_of_card_le hsub (by rw [hB5_card]; exact hdegv)
          refine ⟨(G.mem_neighborFinset v sstar).mp (heq ▸ mem_insert_of_mem (mem_insert_self sstar _)),
            (G.mem_neighborFinset v z).mp (heq ▸ mem_insert_self z _), fun u huF huv =>
              (G.mem_neighborFinset v u).mp (heq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨huv, huF⟩)))⟩
        by_cases hSubIV : ∀ v ∈ F, 3 ≤ (G.neighborFinset v ∩ A).card
        · -- #### Subcase IV: `∀ v ∈ F, 3 ≤ |N(v) ∩ A|` (`∑ C(r_v, 2) ≤ 28 < 50`)
          apply hclose_pair
          have hF_sum : ∑ v ∈ F, ((A \ G.neighborFinset v).powersetCard 2).card ≤ 4 := by
            calc ∑ v ∈ F, ((A \ G.neighborFinset v).powersetCard 2).card
                ≤ ∑ _v ∈ F, (1 : ℕ) := sum_le_sum fun v hv => by
                  rw [card_powersetCard]
                  have h1 : (A \ G.neighborFinset v).card + (G.neighborFinset v ∩ A).card = A.card := by
                    rw [inter_comm]; exact card_sdiff_add_card_inter A (G.neighborFinset v)
                  have h3 := hSubIV v hv
                  have hch := Nat.choose_le_choose 2 (show (A \ G.neighborFinset v).card ≤ 2 by omega)
                  simpa using hch
              _ = 4 := by rw [sum_const, hFcard, smul_eq_mul, mul_one]
          have hW1_sum : ∑ i ∈ Finset.univ.erase i4, ∑ v ∈ fib i,
              ((A \ G.neighborFinset v).powersetCard 2).card ≤ 4 := by
            calc _ ≤ ∑ i ∈ Finset.univ.erase i4, tf i := sum_le_sum fun i hi => by
                    have hi1 := hoth_eq1 i (mem_erase.mp hi).1
                    calc ∑ v ∈ fib i, ((A \ G.neighborFinset v).powersetCard 2).card
                        ≤ ∑ v ∈ fib i, (if G.Adj z v then 1 else 0) := sum_le_sum fun v hv => by
                          have hm := hmiss_fib i v hv; rw [hi1] at hm; simpa using hm
                      _ = tf i := htf_eq i
              _ ≤ ∑ i : Fin 7, tf i := sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => Nat.zero_le _)
              _ ≤ 4 := htf_sum_le4
          have hM_sum : ∑ i : Fin 7, ∑ v ∈ fib i, ((A \ G.neighborFinset v).powersetCard 2).card ≤ 8 := by
            rw [← add_sum_erase (Finset.univ : Finset (Fin 7))
              (fun i => ∑ v ∈ fib i, ((A \ G.neighborFinset v).powersetCard 2).card) (mem_univ i4)]
            dsimp only [F] at hF_sum; omega
          rw [hA5, hAp10] at hQ_sum_le; rw [hAp10, hΔ7_eq]; omega
        · push Not at hSubIV
          obtain ⟨v2, hv2F, hv2_lt3⟩ := hSubIV
          have hv2_0 : (G.neighborFinset v2 ∩ A).card = 0 := by
            rcases hF_dich v2 hv2F with h0 | h3; exact h0; omega
          obtain ⟨hv2_sstar, hv2_z, hv2_F⟩ := hF0_full v2 hv2F hv2_0
          by_cases hSubIII : ∃ v1 ∈ F, 3 ≤ (G.neighborFinset v1 ∩ A).card
          · -- #### Subcase III: `∃ v1 ∈ F, 3 ≤ |N(v1) ∩ A|` and `v2 ∈ F` dominates `F ∪ {s*, z}`
            obtain ⟨v1, hv1F, hv1_ge3⟩ := hSubIII
            have hv12_ne : v1 ≠ v2 := fun h => by rw [h] at hv1_ge3; omega
            have hv21 : G.Adj v2 v1 := hv2_F v1 hv1F hv12_ne
            let B : Finset V := G.neighborFinset v1 ∩ A
            have hB_ge3 : 3 ≤ B.card := hv1_ge3
            have htw_le3 : ((W1.erase w1).filter (fun w => G.Adj z w)).card ≤ 3 := by
              have hsub : insert v2 ((W1.erase w1).filter (fun w => G.Adj z w)) ⊆ G.neighborFinset z := fun y hy => by
                rcases mem_insert.mp hy with hyv2 | hy'
                · rw [hyv2]; exact (G.mem_neighborFinset z v2).mpr hv2_z.symm
                · exact (G.mem_neighborFinset z y).mpr (mem_filter.mp hy').2
              have hv2_not : v2 ∉ (W1.erase w1).filter (fun w => G.Adj z w) := fun h =>
                (Finset.disjoint_left.mp hDisjFW1) hv2F (erase_subset _ _ (mem_filter.mp h).1)
              have hc := card_le_card hsub
              rw [card_insert_of_notMem hv2_not, G.card_neighborFinset_eq_degree] at hc; omega
            have hsum_B : ∑ x ∈ B, ((W1.erase w1).filter (fun w => ¬ G.Adj x w)).card < 3 * B.card := by
              have hswap : ∑ x ∈ B, ((W1.erase w1).filter (fun w => ¬ G.Adj x w)).card =
                  ∑ w ∈ W1.erase w1, (B \ G.neighborFinset w).card := by
                have hL : ∀ x ∈ B, ((W1.erase w1).filter (fun w => ¬ G.Adj x w)).card =
                    ∑ w ∈ W1.erase w1, (if ¬ G.Adj x w then 1 else 0) := fun x _ => by rw [card_filter]
                have hR : ∀ w ∈ W1.erase w1, (B \ G.neighborFinset w).card =
                    ∑ x ∈ B, (if ¬ G.Adj x w then 1 else 0) := fun w _ => by
                  rw [← card_filter]; congr 1; ext x
                  simp only [mem_sdiff, mem_filter, G.mem_neighborFinset]
                  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 h.symm⟩, fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 h.symm⟩⟩
                rw [sum_congr rfl hL, sum_comm, ← sum_congr rfl hR]
              rw [hswap]
              have hle : ∑ w ∈ W1.erase w1, (B \ G.neighborFinset w).card ≤
                  ∑ w ∈ W1.erase w1, (1 + if G.Adj z w then 1 else 0) := sum_le_sum fun w hw => by
                have hsub : B \ G.neighborFinset w ⊆ A \ G.neighborFinset w :=
                  sdiff_subset_sdiff inter_subset_right subset_rfl
                exact (card_le_card hsub).trans (hW1_missA w (erase_subset _ _ hw))
              rw [sum_add_distrib, sum_const, card_erase_of_mem hw1_W1, hW1card, smul_eq_mul, mul_one,
                ← card_filter] at hle
              omega
            have hex_x : ∃ x ∈ B, ((W1.erase w1).filter (fun w => ¬ G.Adj x w)).card < 3 := by
              by_contra hall; push Not at hall
              have hge : 3 * B.card ≤ ∑ x ∈ B, ((W1.erase w1).filter (fun w => ¬ G.Adj x w)).card := by
                calc 3 * B.card = ∑ _x ∈ B, (3 : ℕ) := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
                  _ ≤ _ := sum_le_sum hall
              omega
            obtain ⟨x, hxB, hx_lt3⟩ := hex_x
            have hv1x : G.Adj v1 x := (G.mem_neighborFinset v1 x).mp (mem_inter.mp hxB).1
            have hxA : x ∈ A := (mem_inter.mp hxB).2
            have hw1x : G.Adj w1 x := (G.mem_neighborFinset w1 x).mp (mem_inter.mp hxA).1
            let D : Finset V := insert v2 (insert v1 (insert x {w1}))
            have hDcard : D.card ≤ 4 :=
              (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
                (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton])))))
            have hDconn : (G.induce (D : Set V)).Connected := by
              have h1 : (G.induce ((insert x {w1} : Finset V) : Set V)).Connected := by
                refine connected_insert_star G x {w1} fun u hu => ?_
                rw [mem_singleton.mp hu]; exact hw1x.symm
              have h2 : (G.induce ((insert v1 (insert x {w1}) : Finset V) : Set V)).Connected :=
                connected_insert_of_adj G (insert x {w1}) h1 v1 x (mem_insert_self x _) hv1x.symm
              exact connected_insert_of_adj G (insert v1 (insert x {w1})) h2 v2 v1
                (mem_insert_self v1 _) hv21.symm
            let Uncov := (Finset.univ \ D).filter (fun q => ∀ d ∈ D, ¬ G.Adj d q)
            have hUsub : Uncov ⊆ (W1.erase w1).filter (fun w => ¬ G.Adj x w) := fun q hq => by
              have hqnotD := (mem_sdiff.mp (mem_filter.mp hq).1).2
              have hqno := (mem_filter.mp hq).2
              rcases hpart q with rfl | hqS | ⟨i, hqi⟩
              · exact absurd hv2_z (hqno v2 (mem_insert_self v2 _))
              · rw [hS_eq] at hqS
                rcases mem_insert.mp hqS with rfl | hqA
                · exact absurd hv2_sstar (hqno v2 (mem_insert_self v2 _))
                · exact absurd ((G.mem_neighborFinset w1 q).mp (mem_inter.mp hqA).1)
                    (hqno w1 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self w1)))))
              · have hqM : q ∈ M := mem_biUnion.mpr ⟨i, mem_univ i, hqi⟩
                rw [hM_eq_FW1] at hqM
                rcases mem_union.mp hqM with hqF | hqW
                · by_cases hqv2 : q = v2
                  · exact absurd (hqv2 ▸ mem_insert_self v2 _) hqnotD
                  · exact absurd (hv2_F q hqF hqv2) (hqno v2 (mem_insert_self v2 _))
                · have hqnew1 : q ≠ w1 := fun h =>
                    hqnotD (h ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self w1))))
                  exact mem_filter.mpr ⟨mem_erase.mpr ⟨hqnew1, hqW⟩,
                    hqno x (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self x _)))⟩
            have hUle2 : Uncov.card ≤ 2 := by have := card_le_card hUsub; omega
            exact cds_absurd_of_uncov G hConn Δ hn hLs D ⟨v2, mem_insert_self v2 _⟩ hDconn
              (by rw [hΔ7_eq]; dsimp only [Uncov] at hUle2; omega)
          · -- #### Subcase II: `∀ v ∈ F, |N(v) ∩ A| = 0`
            push Not at hSubIII
            have hF_all0 : ∀ v ∈ F, G.Adj v sstar ∧ G.Adj v z := fun v hv => by
              have h0 : (G.neighborFinset v ∩ A).card = 0 := by
                rcases hF_dich v hv with h0 | h3; exact h0; exfalso; exact absurd h3 (not_le.mpr (hSubIII v hv))
              have h := hF0_full v hv h0; exact ⟨h.1, h.2.1⟩
            have hNz_eq_F : G.neighborFinset z = F := by
              have hsub : F ⊆ G.neighborFinset z := fun v hv => (G.mem_neighborFinset z v).mpr (hF_all0 v hv).2.symm
              exact (eq_of_subset_of_card_le hsub (by rw [hFcard, G.card_neighborFinset_eq_degree]; omega)).symm
            -- Every `w ∈ W1` is NOT adj to `z`, so `|A \ N(w)| ≤ 1`, hence any two distinct `x, y ∈ A` cover ALL of `W1`!
            have hW1_cov2 : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ w ∈ W1, G.Adj x w ∨ G.Adj y w := by
              intro x hx y hy hxy w hw
              have hnz : ¬ G.Adj z w := fun h =>
                (Finset.disjoint_left.mp hDisjFW1) (hNz_eq_F ▸ (G.mem_neighborFinset z w).mpr h) hw
              have hm := hW1_missA w hw; simp only [hnz, ↓reduceIte, add_zero] at hm
              by_contra hno2; push Not at hno2
              have hsub : ({x, y} : Finset V) ⊆ A \ G.neighborFinset w := fun t ht => by
                rcases mem_insert.mp ht with htx | ht'
                · rw [htx]; exact mem_sdiff.mpr ⟨hx, fun h => hno2.1 ((G.mem_neighborFinset w x).mp h).symm⟩
                · rw [mem_singleton.mp ht']
                  exact mem_sdiff.mpr ⟨hy, fun h => hno2.2 ((G.mem_neighborFinset w y).mp h).symm⟩
              have hc := card_le_card hsub; rw [card_pair hxy] at hc; omega
            -- By connectedness, some edge leaves `insert z (insert sstar F)` into `A ∪ W1`; it MUST come from `sstar`!
            let K : Finset V := insert z (insert sstar F)
            have hKne : K.Nonempty := ⟨z, mem_insert_self z _⟩
            have hBne : (Finset.univ \ K).Nonempty := ⟨w1, mem_sdiff.mpr ⟨mem_univ w1, fun h => by
              rcases mem_insert.mp h with h1 | h2
              · exact hw1z h1
              · rcases mem_insert.mp h2 with h3 | h4
                · exact hw1S (h3 ▸ hsstar_S)
                · exact (Finset.disjoint_left.mp hDisjFW1) h4 hw1_W1⟩⟩
            obtain ⟨a, haK, b, hbNK, hab⟩ := exists_edge_leaving_k1 G hConn K hKne hBne
            have ha_eq : a = sstar := by
              rcases mem_insert.mp haK with haz | ha1
              · exfalso
                have hbF : b ∈ F := hNz_eq_F ▸ (G.mem_neighborFinset z b).mpr (haz ▸ hab)
                exact hbNK (mem_insert_of_mem (mem_insert_of_mem hbF))
              · rcases mem_insert.mp ha1 with has | haF
                · exact has
                · exfalso
                  have h1 := hneigh_fib i4 a haF ((G.mem_neighborFinset a b).mpr hab)
                  rcases mem_union.mp h1 with hbF | hb2
                  · exact hbNK (mem_insert_of_mem (mem_insert_of_mem (erase_subset _ _ hbF)))
                  · rcases mem_union.mp hb2 with hbS | hbz
                    · have hbS' : b ∈ S := (mem_inter.mp hbS).2
                      rw [hS_eq] at hbS'
                      rcases mem_insert.mp hbS' with hbs | hbA
                      · exact hbNK (hbs ▸ mem_insert_of_mem (mem_insert_self sstar _))
                      · have h0 : (G.neighborFinset a ∩ A).card = 0 := by
                          rcases hF_dich a haF with h0 | h3; exact h0; exfalso; exact absurd h3 (not_le.mpr (hSubIII a haF))
                        have : b ∈ G.neighborFinset a ∩ A := mem_inter.mpr ⟨(G.mem_neighborFinset a b).mpr hab, hbA⟩
                        rw [card_eq_zero.mp h0] at this; exact notMem_empty b this
                    · split_ifs at hbz with hza
                      · exact hbNK ((mem_singleton.mp hbz) ▸ mem_insert_self z _)
                      · exact absurd hbz (notMem_empty b)
            have hab' : G.Adj sstar b := ha_eq ▸ hab
            have hb_AW1 : b ∈ A ∨ b ∈ W1 := by
              rcases hpart b with hbz | hbS | ⟨i, hbi⟩
              · exact absurd (hbz ▸ mem_insert_self z _) hbNK
              · rw [hS_eq] at hbS
                rcases mem_insert.mp hbS with hbs | hbA
                · exact absurd (hbs ▸ mem_insert_of_mem (mem_insert_self sstar _)) hbNK
                · exact Or.inl hbA
              · have hbM : b ∈ M := mem_biUnion.mpr ⟨i, mem_univ i, hbi⟩
                rw [hM_eq_FW1] at hbM
                rcases mem_union.mp hbM with hbF | hbW
                · exact absurd (mem_insert_of_mem (mem_insert_of_mem hbF)) hbNK
                · exact Or.inr hbW
            rcases hb_AW1 with hbA | hbW1
            · -- `sstar ~ b` with `b ∈ A`: pick `y ∈ A.erase b`, take `D = {sstar, y, b, w1}` (`|R| ≤ 1`)
              obtain ⟨y, hy_er⟩ := card_pos.mp (by rw [card_erase_of_mem hbA, hA5]; omega : 0 < (A.erase b).card)
              have hyb : y ≠ b := (mem_erase.mp hy_er).1
              have hyA : y ∈ A := (mem_erase.mp hy_er).2
              have hw1b : G.Adj w1 b := (G.mem_neighborFinset w1 b).mp (mem_inter.mp hbA).1
              have hw1y : G.Adj w1 y := (G.mem_neighborFinset w1 y).mp (mem_inter.mp hyA).1
              let D : Finset V := insert sstar (insert y (insert b {w1}))
              have hDcard : D.card ≤ 4 :=
                (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
                  (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton])))))
              have hDconn : (G.induce (D : Set V)).Connected := by
                have h1 : (G.induce ((insert b {w1} : Finset V) : Set V)).Connected := by
                  refine connected_insert_star G b {w1} fun u hu => ?_
                  rw [mem_singleton.mp hu]; exact hw1b.symm
                have h2 : (G.induce ((insert y (insert b {w1}) : Finset V) : Set V)).Connected :=
                  connected_insert_of_adj G (insert b {w1}) h1 y w1
                    (mem_insert_of_mem (mem_singleton_self w1)) hw1y
                exact connected_insert_of_adj G (insert y (insert b {w1})) h2 sstar b
                  (mem_insert_of_mem (mem_insert_self b _)) hab'.symm
              let Uncov := (Finset.univ \ D).filter (fun q => ∀ d ∈ D, ¬ G.Adj d q)
              have hUsub : Uncov ⊆ {z} := fun q hq => by
                have hqnotD := (mem_sdiff.mp (mem_filter.mp hq).1).2
                have hqno := (mem_filter.mp hq).2
                rcases hpart q with hqz | hqS | ⟨i, hqi⟩
                · rw [hqz]; exact mem_singleton_self z
                · rw [hS_eq] at hqS
                  rcases mem_insert.mp hqS with hqs | hqA
                  · exact absurd (hqs ▸ mem_insert_self sstar _) hqnotD
                  · exact absurd ((G.mem_neighborFinset w1 q).mp (mem_inter.mp hqA).1)
                      (hqno w1 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self w1)))))
                · have hqM : q ∈ M := mem_biUnion.mpr ⟨i, mem_univ i, hqi⟩
                  rw [hM_eq_FW1] at hqM
                  rcases mem_union.mp hqM with hqF | hqW
                  · exact absurd (hF_all0 q hqF).1.symm (hqno sstar (mem_insert_self sstar _))
                  · rcases hW1_cov2 b hbA y hyA hyb.symm q hqW with h1 | h2
                    · exact absurd h1 (hqno b (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self b _))))
                    · exact absurd h2 (hqno y (mem_insert_of_mem (mem_insert_self y _)))
              have hUle1 : Uncov.card ≤ 1 := (card_le_card hUsub).trans (by rw [card_singleton])
              exact cds_absurd_of_uncov G hConn Δ hn hLs D ⟨sstar, mem_insert_self sstar _⟩ hDconn
                (by rw [hΔ7_eq]; dsimp only [Uncov] at hUle1; omega)
            · -- `sstar ~ b` with `b ∈ W1`: pick `x, y ∈ N(b) ∩ A`, take `D = {sstar, x, y, b}` (`|R| ≤ 2`)
              have hbnz : ¬ G.Adj z b := fun h =>
                (Finset.disjoint_left.mp hDisjFW1) (hNz_eq_F ▸ (G.mem_neighborFinset z b).mpr h) hbW1
              have hNbA_ge4 : 4 ≤ (G.neighborFinset b ∩ A).card := by
                have hm := hW1_missA b hbW1; simp only [hbnz, ↓reduceIte, add_zero] at hm
                have h1 : (A \ G.neighborFinset b).card + (G.neighborFinset b ∩ A).card = A.card := by
                  rw [inter_comm]; exact card_sdiff_add_card_inter A (G.neighborFinset b)
                omega
              obtain ⟨x, hx_mem, y, hy_mem, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset b ∩ A).card)
              have hbx : G.Adj b x := (G.mem_neighborFinset b x).mp (mem_inter.mp hx_mem).1
              have hby : G.Adj b y := (G.mem_neighborFinset b y).mp (mem_inter.mp hy_mem).1
              have hxA : x ∈ A := (mem_inter.mp hx_mem).2
              have hyA : y ∈ A := (mem_inter.mp hy_mem).2
              let D : Finset V := insert b ({sstar, x, y} : Finset V)
              have hDcard : D.card ≤ 4 :=
                (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
                  (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [card_singleton])))))
              have hDconn : (G.induce (D : Set V)).Connected := by
                refine connected_insert_star G b ({sstar, x, y} : Finset V) fun u hu => ?_
                rcases mem_insert.mp hu with hus | hu1
                · rw [hus]; exact hab'.symm
                · rcases mem_insert.mp hu1 with hux | hu2
                  · rw [hux]; exact hbx
                  · rw [mem_singleton.mp hu2]; exact hby
              let Uncov := (Finset.univ \ D).filter (fun q => ∀ d ∈ D, ¬ G.Adj d q)
              have hUsub : Uncov ⊆ insert z (A \ G.neighborFinset b) := fun q hq => by
                have hqnotD := (mem_sdiff.mp (mem_filter.mp hq).1).2
                have hqno := (mem_filter.mp hq).2
                rcases hpart q with hqz | hqS | ⟨i, hqi⟩
                · rw [hqz]; exact mem_insert_self z _
                · rw [hS_eq] at hqS
                  rcases mem_insert.mp hqS with hqs | hqA
                  · exact absurd (hqs ▸ mem_insert_of_mem (mem_insert_self sstar _)) hqnotD
                  · exact mem_insert_of_mem (mem_sdiff.mpr ⟨hqA, fun h =>
                      hqno b (mem_insert_self b _) ((G.mem_neighborFinset b q).mp h)⟩)
                · have hqM : q ∈ M := mem_biUnion.mpr ⟨i, mem_univ i, hqi⟩
                  rw [hM_eq_FW1] at hqM
                  rcases mem_union.mp hqM with hqF | hqW
                  · exact absurd (hF_all0 q hqF).1.symm
                      (hqno sstar (mem_insert_of_mem (mem_insert_self sstar _)))
                  · rcases hW1_cov2 x hxA y hyA hxy q hqW with h1 | h2
                    · exact absurd h1 (hqno x (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self x _))))
                    · exact absurd h2 (hqno y (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self y)))))
              have hUle2 : Uncov.card ≤ 2 := by
                have h1 := (card_le_card hUsub).trans (card_insert_le _ _)
                have hm := hW1_missA b hbW1; simp only [hbnz, ↓reduceIte, add_zero] at hm; omega
              exact cds_absurd_of_uncov G hConn Δ hn hLs D ⟨b, mem_insert_self b _⟩ hDconn
                (by rw [hΔ7_eq]; dsimp only [Uncov] at hUle2; omega)
    · -- Sub-branch 3a: `Δ = 7`, `|A| = 6` (`55 < 75`)
      apply hclose_pair
      have hF_sum : ∑ v ∈ fib i4, ((A \ G.neighborFinset v).powersetCard 2).card ≤ 24 + 4 * tf i4 := by
        calc _ ≤ ∑ v ∈ fib i4, (6 + 4 * if G.Adj z v then 1 else 0) := sum_le_sum fun v hv => by
                have hm := hmiss_fib i4 v hv; rw [hi4_card] at hm; simpa using hm
          _ = 24 + 4 * tf i4 := by
                rw [sum_add_distrib, sum_const, hi4_card, smul_eq_mul, ← mul_sum, htf_eq]
      have hoth_sum : ∑ i ∈ Finset.univ.erase i4, ∑ v ∈ fib i,
          ((A \ G.neighborFinset v).powersetCard 2).card ≤ ∑ i ∈ Finset.univ.erase i4, tf i :=
        sum_le_sum fun i hi => by
          have hi1 := hoth_eq1 i (mem_erase.mp hi).1
          calc _ ≤ ∑ v ∈ fib i, (if G.Adj z v then 1 else 0) := sum_le_sum fun v hv => by
                  have hm := hmiss_fib i v hv; rw [hi1] at hm; simpa using hm
            _ = tf i := htf_eq i
      have htf_split := add_sum_erase (Finset.univ : Finset (Fin 7)) tf (mem_univ i4)
      have hM_sum : ∑ i : Fin 7, ∑ v ∈ fib i, ((A \ G.neighborFinset v).powersetCard 2).card ≤ 40 := by
        rw [← add_sum_erase (Finset.univ : Finset (Fin 7))
          (fun i => ∑ v ∈ fib i, ((A \ G.neighborFinset v).powersetCard 2).card) (mem_univ i4)]
        omega
      rw [hA6, hAp15] at hQ_sum_le; rw [hAp15, hΔ7_eq]; omega
  · push Not at hex4
    have hfib_le3 : ∀ i : Fin 7, (fib i).card ≤ 3 := fun i => by have := hfib_le4 i; have := hex4 i; omega
    by_cases hex3 : ∃ i3 : Fin 7, (fib i3).card = 3
    · -- ### Branch 2: `∃ i3, (fib i3).card = 3` (`Δ ∈ {6, 7}`, all other `|fib i| ≤ 2`)
      obtain ⟨i3, hi3_card⟩ := hex3
      apply hclose_pair
      have hsp3 := add_sum_erase (Finset.univ : Finset (Fin 7)) (fun i => (fib i).card) (mem_univ i3)
      have hoth_ge6 : 6 ≤ ∑ i ∈ Finset.univ.erase i3, (fib i).card := by
        calc 6 = ∑ _i ∈ Finset.univ.erase i3, (1 : ℕ) := by
              rw [sum_const, card_erase_of_mem (mem_univ i3), card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
          _ ≤ _ := sum_le_sum fun i _ => hfib_pos i
      have hΔ67 : 6 ≤ Δ := by omega
      have hoth_sum : ∑ i ∈ Finset.univ.erase i3, (fib i).card = Δ := by omega
      have hoth_le2 : ∀ i ∈ Finset.univ.erase i3, (fib i).card ≤ 2 := fun i hi => by
        have hsp := add_sum_erase (Finset.univ.erase i3) (fun j => (fib j).card) hi
        have h5 : 5 ≤ ∑ j ∈ (Finset.univ.erase i3).erase i, (fib j).card := by
          calc 5 = ∑ _j ∈ (Finset.univ.erase i3).erase i, (1 : ℕ) := by
                rw [sum_const, card_erase_of_mem hi, card_erase_of_mem (mem_univ i3),
                  card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
            _ ≤ _ := sum_le_sum fun j _ => hfib_pos j
        omega
      have hi3_sum : ∑ v ∈ fib i3, ((A \ G.neighborFinset v).powersetCard 2).card ≤ 9 + 3 * tf i3 := by
        calc _ ≤ ∑ v ∈ fib i3, (3 + 3 * if G.Adj z v then 1 else 0) := sum_le_sum fun v hv => by
                have hm := hmiss_fib i3 v hv; rw [hi3_card] at hm; simpa using hm
          _ = 9 + 3 * tf i3 := by
                rw [sum_add_distrib, sum_const, hi3_card, smul_eq_mul, ← mul_sum, htf_eq]
      have hti3_le3 : tf i3 ≤ 3 := (htf_le_fib i3).trans (le_of_eq hi3_card)
      have htf_split := add_sum_erase (Finset.univ : Finset (Fin 7)) tf (mem_univ i3)
      rcases (show Δ = 6 ∨ Δ = 7 by omega) with hΔ6 | hΔ7_eq
      · -- `Δ = 6`: all `i ≠ i3` have `(fib i).card = 1`
        have hoth_eq1 : ∀ i ∈ Finset.univ.erase i3, (fib i).card = 1 := fun i hi => by
          have hsp := add_sum_erase (Finset.univ.erase i3) (fun j => (fib j).card) hi
          have h5 : 5 ≤ ∑ j ∈ (Finset.univ.erase i3).erase i, (fib j).card := by
            calc 5 = ∑ _j ∈ (Finset.univ.erase i3).erase i, (1 : ℕ) := by
                  rw [sum_const, card_erase_of_mem hi, card_erase_of_mem (mem_univ i3),
                    card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
              _ ≤ _ := sum_le_sum fun j _ => hfib_pos j
          have := hfib_pos i; omega
        have hoth_c : ∑ i ∈ Finset.univ.erase i3, ∑ v ∈ fib i,
            ((A \ G.neighborFinset v).powersetCard 2).card ≤ ∑ i ∈ Finset.univ.erase i3, tf i :=
          sum_le_sum fun i hi => by
            have hi1 := hoth_eq1 i hi
            calc _ ≤ ∑ v ∈ fib i, (if G.Adj z v then 1 else 0) := sum_le_sum fun v hv => by
                    have hm := hmiss_fib i v hv; rw [hi1] at hm; simpa using hm
              _ = tf i := htf_eq i
        have hM_sum : ∑ i : Fin 7, ∑ v ∈ fib i, ((A \ G.neighborFinset v).powersetCard 2).card ≤ 19 := by
          rw [← add_sum_erase (Finset.univ : Finset (Fin 7))
            (fun i => ∑ v ∈ fib i, ((A \ G.neighborFinset v).powersetCard 2).card) (mem_univ i3)]
          omega
        rcases hApow_lb with ⟨hA5, hAp10⟩ | ⟨hA6, hAp15⟩
        · rw [hA5, hAp10] at hQ_sum_le; rw [hAp10, hΔ6]; omega
        · rw [hA6, hAp15] at hQ_sum_le; rw [hAp15, hΔ6]; omega
      · -- `Δ = 7`: `∑_{i ≠ i3} ((fib i).card - 1) = 1`
        have hoth_c : ∑ i ∈ Finset.univ.erase i3, ∑ v ∈ fib i,
            ((A \ G.neighborFinset v).powersetCard 2).card ≤
            2 + 2 * ∑ i ∈ Finset.univ.erase i3, tf i := by
          have hper : ∀ i ∈ Finset.univ.erase i3, ∑ v ∈ fib i,
              ((A \ G.neighborFinset v).powersetCard 2).card ≤ 2 * ((fib i).card - 1) + 2 * tf i := by
            intro i hi
            have hle2 := hoth_le2 i hi; have hpos := hfib_pos i
            rcases (show (fib i).card = 1 ∨ (fib i).card = 2 by omega) with h1 | h2
            · calc _ ≤ ∑ v ∈ fib i, (if G.Adj z v then 1 else 0) := sum_le_sum fun v hv => by
                      have hm := hmiss_fib i v hv; rw [h1] at hm; simpa using hm
                _ = tf i := htf_eq i
                _ ≤ 2 * ((fib i).card - 1) + 2 * tf i := by omega
            · calc _ ≤ ∑ v ∈ fib i, (1 + 2 * if G.Adj z v then 1 else 0) := sum_le_sum fun v hv => by
                      have hm := hmiss_fib i v hv; rw [h2] at hm; simpa using hm
                _ = 2 + 2 * tf i := by rw [sum_add_distrib, sum_const, h2, smul_eq_mul, mul_one, ← mul_sum, htf_eq]
                _ = 2 * ((fib i).card - 1) + 2 * tf i := by rw [h2]
          have hsum_sub : ∑ i ∈ Finset.univ.erase i3, ((fib i).card - 1) = 1 := by
            have h1 : ∑ i ∈ Finset.univ.erase i3, ((fib i).card - 1) +
                ∑ _i ∈ Finset.univ.erase i3, (1 : ℕ) = ∑ i ∈ Finset.univ.erase i3, (fib i).card := by
              rw [← sum_add_distrib]
              refine sum_congr rfl fun i _ => ?_; have := hfib_pos i; omega
            rw [sum_const, card_erase_of_mem (mem_univ i3), card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
            omega
          calc _ ≤ ∑ i ∈ Finset.univ.erase i3, (2 * ((fib i).card - 1) + 2 * tf i) := sum_le_sum hper
            _ = 2 * ∑ i ∈ Finset.univ.erase i3, ((fib i).card - 1) +
                2 * ∑ i ∈ Finset.univ.erase i3, tf i := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]
            _ = 2 + 2 * ∑ i ∈ Finset.univ.erase i3, tf i := by rw [hsum_sub, mul_one]
        have hM_sum : ∑ i : Fin 7, ∑ v ∈ fib i, ((A \ G.neighborFinset v).powersetCard 2).card ≤ 22 := by
          rw [← add_sum_erase (Finset.univ : Finset (Fin 7))
            (fun i => ∑ v ∈ fib i, ((A \ G.neighborFinset v).powersetCard 2).card) (mem_univ i3)]
          omega
        rcases hApow_lb with ⟨hA5, hAp10⟩ | ⟨hA6, hAp15⟩
        · rw [hA5, hAp10] at hQ_sum_le; rw [hAp10, hΔ7_eq]; omega
        · rw [hA6, hAp15] at hQ_sum_le; rw [hAp15, hΔ7_eq]; omega
    · -- ### Branch 1: `∀ i, (fib i).card ≤ 2`
      push Not at hex3
      have hfib_le2 : ∀ i : Fin 7, (fib i).card ≤ 2 := fun i => by have := hfib_le3 i; have := hex3 i; omega
      apply hclose_pair
      let I2 : Finset (Fin 7) := Finset.univ.filter (fun i => (fib i).card = 2)
      let I1 : Finset (Fin 7) := Finset.univ.filter (fun i => (fib i).card = 1)
      have hI_un : I2 ∪ I1 = Finset.univ := by
        ext i; simp only [I2, I1, mem_union, mem_filter, mem_univ, true_and, iff_true]
        have := hfib_pos i; have := hfib_le2 i; omega
      have hI_disj : Disjoint I2 I1 := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [I2, I1, mem_filter] at h1 h2; omega
      have hI2_card : I2.card = Δ - 4 := by
        have h1 : I2.card + I1.card = 7 := by
          have h := congrArg Finset.card hI_un
          rw [card_union_of_disjoint hI_disj, card_univ, Fintype.card_fin] at h; exact h
        have h2 : 2 * I2.card + I1.card = 3 + Δ := by
          have h := hsum_fib
          rw [← hI_un, sum_union hI_disj] at h
          have s2 : ∑ i ∈ I2, (fib i).card = 2 * I2.card := by
            calc _ = ∑ _i ∈ I2, (2 : ℕ) := sum_congr rfl fun i hi => (mem_filter.mp hi).2
              _ = 2 * I2.card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
          have s1 : ∑ i ∈ I1, (fib i).card = I1.card := by
            calc _ = ∑ _i ∈ I1, (1 : ℕ) := sum_congr rfl fun i hi => (mem_filter.mp hi).2
              _ = I1.card := by rw [sum_const, smul_eq_mul, mul_one]
          omega
        omega
      have hI2_sum : ∑ i ∈ I2, ∑ v ∈ fib i, ((A \ G.neighborFinset v).powersetCard 2).card ≤
          2 * I2.card + 2 * ∑ i ∈ I2, tf i := by
        calc _ ≤ ∑ i ∈ I2, (2 + 2 * tf i) := sum_le_sum fun i hi => by
                have hi2 : (fib i).card = 2 := (mem_filter.mp hi).2
                calc _ ≤ ∑ v ∈ fib i, (1 + 2 * if G.Adj z v then 1 else 0) := sum_le_sum fun v hv => by
                        have hm := hmiss_fib i v hv; rw [hi2] at hm; simpa using hm
                  _ = 2 + 2 * tf i := by rw [sum_add_distrib, sum_const, hi2, smul_eq_mul, mul_one, ← mul_sum, htf_eq]
          _ = 2 * I2.card + 2 * ∑ i ∈ I2, tf i := by rw [sum_add_distrib, sum_const, smul_eq_mul, Nat.mul_comm, ← mul_sum]
      have hI1_sum : ∑ i ∈ I1, ∑ v ∈ fib i, ((A \ G.neighborFinset v).powersetCard 2).card ≤
          ∑ i ∈ I1, tf i := sum_le_sum fun i hi => by
        have hi1 : (fib i).card = 1 := (mem_filter.mp hi).2
        calc _ ≤ ∑ v ∈ fib i, (if G.Adj z v then 1 else 0) := sum_le_sum fun v hv => by
                have hm := hmiss_fib i v hv; rw [hi1] at hm; simpa using hm
          _ = tf i := htf_eq i
      have htf_I2_le : ∑ i ∈ I2, tf i ≤ 2 * I2.card := by
        calc ∑ i ∈ I2, tf i ≤ ∑ i ∈ I2, (fib i).card := sum_le_sum fun i _ => htf_le_fib i
          _ = ∑ _i ∈ I2, (2 : ℕ) := sum_congr rfl fun i hi => (mem_filter.mp hi).2
          _ = 2 * I2.card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
      have htf_split : ∑ i ∈ I2, tf i + ∑ i ∈ I1, tf i = ∑ i : Fin 7, tf i := by
        rw [← sum_union hI_disj, hI_un]
      have hM_sum : ∑ i : Fin 7, ∑ v ∈ fib i, ((A \ G.neighborFinset v).powersetCard 2).card ≤
          2 * (Δ - 4) + 4 + min 4 (2 * (Δ - 4)) := by
        rw [← hI_un, sum_union hI_disj]; omega
      rcases hApow_lb with ⟨hA5, hAp10⟩ | ⟨hA6, hAp15⟩
      · rw [hA5, hAp10] at hQ_sum_le; rw [hAp10]; omega
      · rw [hA6, hAp15] at hQ_sum_le; rw [hAp15]; omega

/-- **Unconditional `k = 6` closure for `s = 5, 14 ≤ n ≤ 17`** (0 sorry). -/
theorem delZ_k6_s5_14to17_uncond (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {Δ : ℕ}
    (hΔ4 : 4 ≤ Δ) (hΔ7 : Δ ≤ 7) (hn : Fintype.card V = 10 + Δ)
    (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v)
    (hdz : G.degree z < 5) (hLs : Ls G < 10)
    (S : Finset V) (hzS : z ∉ S) (hScard : S.card = 6)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin 7)
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    IsTraceable G :=
  delZ_k6_s5_14to17 G hConn z hΔ4 hΔ7 hn hrest hdz hLs S hzS hScard f hf hno
    (S5_k6_sock_5to7_proved G hConn z Δ hΔ4 hΔ7 hn hrest hdz hLs S hzS hScard f hf hno)

end WOWII190
