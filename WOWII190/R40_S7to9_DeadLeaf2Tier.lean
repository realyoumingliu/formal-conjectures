import WOWII190.DeadLeaf3Tier

set_option maxHeartbeats 1200000

/-!
# `R40_S7to9_DeadLeaf2Tier.lean` — 2-Tier Dead-Leaf Potential Engine for `s ∈ {5, 6, 7, 8, 9}` (0 sorry)

Reuses `phi3 G al b1 b2 0 T`, `IsGoodTree`, `initStar_isGoodTree`, `expandLeaf_isGoodTree`,
and `expandLeaf_phi3_step` from `DeadLeaf3TierPart1` with a 2-tier (`b3 = 0`) priority rule set
and explicit rational weight certificates for `s = 5, 6, 7, 8, 9`, unconditionally proving:
- `deadLeaf2_ls_ge_10_delZ_17`:      `s = 5, n ≥ 17 ⇒ 10 ≤ Ls G`
- `deadLeaf2_ls_ge_10_delZ_deg6_16`: `s = 5, n ≥ 16, ∃ v₀ ~ z, 6 ≤ deg v₀ ⇒ 10 ≤ Ls G`
- `deadLeaf2_ls_ge_12_delZ_20`:      `s = 6, n ≥ 20 ⇒ 12 ≤ Ls G`
- `deadLeaf2_ls_ge_12_delZ_deg7_19`: `s = 6, n ≥ 19, ∃ v₀ ~ z, 7 ≤ deg v₀ ⇒ 12 ≤ Ls G`
- `deadLeaf2_ls_ge_14_delZ_22`:      `s = 7, n ≥ 22 ⇒ 14 ≤ Ls G`
- `deadLeaf2_ls_ge_16_delZ_24`:      `s = 8, n ≥ 24 ⇒ 16 ≤ Ls G` (covers BOTH `n = 24` AND `n = 25`!)
- `deadLeaf2_ls_ge_18_delZ_27`:      `s = 9, n ≥ 27 ⇒ 18 ≤ Ls G`

0 sorry, 0 custom axioms, no `native_decide`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Section 1: Erase-Bounded `expandLeaf` Step & `DL2Weights` Structure -/

/-- Exact tier-`k` identity requiring `extDeg G T v ≤ k` ONLY on `(leafFinset T).erase u`. -/
private lemma expandLeaf_tierS_bounded_erase {G : SimpleGraph V} [DecidableRel G.Adj]
    {T : Subgraph G} (hT : IsGoodTree G T)
    {u : V} (huL : u ∈ leafFinset T)
    (hS_ne : (G.neighborFinset u \ T.verts.toFinset).Nonempty)
    {k : ℕ} (hbound : ∀ v ∈ (leafFinset T).erase u, extDeg G T v ≤ k) :
    let S := G.neighborFinset u \ T.verts.toFinset
    have hu : u ∈ T.verts := Set.mem_toFinset.mp (leafFinset_subset_verts T huL)
    have hS_adj : ∀ w ∈ S, G.Adj u w := fun w hw =>
      (G.mem_neighborFinset u w).mp (Finset.mem_sdiff.mp hw).1
    let T' := addStarSub T u hu S hS_adj
    tierS G T' k + (k - min S.card k) =
      tierS G T k +
      (∑ w ∈ S, (G.neighborFinset w ∩ (leafFinset T).erase u).card) +
      (∑ w ∈ S, (k - min (extDeg G T' w) k)) := by
  intro S hu hS_adj T'
  have hS_disj : ∀ w ∈ S, w ∉ T.verts := fun w hw hwT =>
    (Finset.mem_sdiff.mp hw).2 (Set.mem_toFinset.mpr hwT)
  obtain ⟨_, hleaf', _, _, hdisj_LS⟩ := expandLeaf_isGoodTree hT huL hS_ne
  have hsumT : tierS G T k = (k - min S.card k) +
      ∑ v ∈ (leafFinset T).erase u, (k - min (extDeg G T v) k) := by
    unfold tierS; rw [← Finset.add_sum_erase _ _ huL]; rfl
  have hsumT' : tierS G T' k =
      (∑ v ∈ (leafFinset T).erase u, (k - min (extDeg G T' v) k)) +
      (∑ w ∈ S, (k - min (extDeg G T' w) k)) := by
    unfold tierS; rw [hleaf', Finset.sum_union hdisj_LS]
  have hold_diff : ∑ v ∈ (leafFinset T).erase u, (k - min (extDeg G T' v) k) =
      (∑ v ∈ (leafFinset T).erase u, (k - min (extDeg G T v) k)) +
      (∑ v ∈ (leafFinset T).erase u, (G.neighborFinset v ∩ S).card) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro v hv
    have hle := hbound v hv
    have heq : extDeg G T' v + (G.neighborFinset v ∩ S).card = extDeg G T v :=
      expandLeaf_extDeg_eq T u hu S hS_disj hS_adj v
    omega
  have hdouble : ∑ v ∈ (leafFinset T).erase u, (G.neighborFinset v ∩ S).card =
      ∑ w ∈ S, (G.neighborFinset w ∩ (leafFinset T).erase u).card := by
    have h1 : ∀ v, (G.neighborFinset v ∩ S).card = ∑ w ∈ S, if G.Adj v w then 1 else 0 := by
      intro v; rw [Finset.sum_boole, Nat.cast_id]
      congr 1; ext w; simp [SimpleGraph.mem_neighborFinset, and_comm]
    have h2 : ∀ w, (G.neighborFinset w ∩ (leafFinset T).erase u).card =
        ∑ v ∈ (leafFinset T).erase u, if G.Adj v w then 1 else 0 := by
      intro w; rw [Finset.sum_boole, Nat.cast_id]
      congr 1; ext v; simp [SimpleGraph.mem_neighborFinset, adj_comm, and_comm]
    simp_rw [h1, h2]; exact Finset.sum_comm
  rw [hsumT, hsumT', hold_diff, hdouble]; omega

/-- 2-tier (`b3 = 0`) `phi3` expansion step requiring `extDeg ≤ k` ONLY on `(leafFinset T).erase u`. -/
private lemma expandLeaf_phi2_step_erase {G : SimpleGraph V} [DecidableRel G.Adj]
    {T : Subgraph G} (hT : IsGoodTree G T)
    {u : V} (huL : u ∈ leafFinset T)
    (hS_ne : (G.neighborFinset u \ T.verts.toFinset).Nonempty)
    {al b1 b2 : ℚ} (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2)
    {g1 g2 : ℕ}
    (hbnd1 : g1 = 0 ∨ ((∀ v ∈ (leafFinset T).erase u, extDeg G T v ≤ 1) ∧
      g1 ≤ ∑ w ∈ G.neighborFinset u \ T.verts.toFinset, (G.neighborFinset w ∩ (leafFinset T).erase u).card))
    (hbnd2 : g2 = 0 ∨ ((∀ v ∈ (leafFinset T).erase u, extDeg G T v ≤ 2) ∧
      g2 ≤ ∑ w ∈ G.neighborFinset u \ T.verts.toFinset, (G.neighborFinset w ∩ (leafFinset T).erase u).card)) :
    let S := G.neighborFinset u \ T.verts.toFinset
    have hu : u ∈ T.verts := Set.mem_toFinset.mp (leafFinset_subset_verts T huL)
    have hS_adj : ∀ w ∈ S, G.Adj u w := fun w hw =>
      (G.mem_neighborFinset u w).mp (Finset.mem_sdiff.mp hw).1
    let T' := addStarSub T u hu S hS_adj
    phi3 G al b1 b2 0 T' + newLeafBonus G b1 b2 0 T' S ≤
      phi3 G al b1 b2 0 T + 1 - al * ((S.card : ℚ) - 1)
        - b1 * (g1 : ℚ) - b2 * (g2 : ℚ)
        + b1 * ((1 - min S.card 1 : ℕ) : ℚ)
        + b2 * ((2 - min S.card 2 : ℕ) : ℚ) := by
  intro S hu hS_adj T'
  obtain ⟨_, hleaf', hint', hu_not_int, hdisj_LS⟩ := expandLeaf_isGoodTree hT huL hS_ne
  have hI : ((intFinset T').card : ℚ) = (intFinset T).card + 1 := by
    rw [hint', Finset.card_insert_of_notMem hu_not_int]; push_cast; ring
  have hL : ((leafFinset T').card : ℚ) = (leafFinset T).card + (S.card : ℚ) - 1 := by
    rw [hleaf', Finset.card_union_of_disjoint hdisj_LS, Finset.card_erase_of_mem huL]
    have h1 : 1 ≤ (leafFinset T).card := Finset.card_pos.mpr ⟨u, huL⟩
    rw [Nat.cast_add, Nat.cast_sub h1]; push_cast; ring
  have htier : ∀ (k g : ℕ), (g = 0 ∨ ((∀ v ∈ (leafFinset T).erase u, extDeg G T v ≤ k) ∧
      g ≤ ∑ w ∈ S, (G.neighborFinset w ∩ (leafFinset T).erase u).card)) →
      ((tierS G T k : ℚ) + (g : ℚ) + (∑ w ∈ S, (k - min (extDeg G T' w) k) : ℕ)) ≤
      (tierS G T' k : ℚ) + ((k - min S.card k : ℕ) : ℚ) := by
    intro k g hbg
    have hle : tierS G T k + g + ∑ w ∈ S, (k - min (extDeg G T' w) k) ≤
        tierS G T' k + (k - min S.card k) := by
      rcases hbg with rfl | ⟨hb, hg⟩
      · have h0 := expandLeaf_tierS_basic hT huL hS_ne k
        change tierS G T k + ∑ w ∈ S, (k - min (extDeg G T' w) k) ≤
          tierS G T' k + (k - min S.card k) at h0; omega
      · have h1 := expandLeaf_tierS_bounded_erase hT huL hS_ne hb
        change tierS G T' k + (k - min S.card k) = tierS G T k +
          (∑ w ∈ S, (G.neighborFinset w ∩ (leafFinset T).erase u).card) +
          ∑ w ∈ S, (k - min (extDeg G T' w) k) at h1; omega
    have hq : ((tierS G T k + g + ∑ w ∈ S, (k - min (extDeg G T' w) k) : ℕ) : ℚ) ≤
        ((tierS G T' k + (k - min S.card k) : ℕ) : ℚ) := Nat.cast_le.mpr hle
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add] at hq; exact hq
  have hS1 := htier 1 g1 hbnd1
  have hS2 := htier 2 g2 hbnd2
  unfold phi3 newLeafBonus
  rw [hI, hL]
  have m1 := mul_le_mul_of_nonneg_left hS1 hb1
  have m2 := mul_le_mul_of_nonneg_left hS2 hb2
  linarith

/-- 2-tier dead-leaf weight certificate for `s ≥ 5`. -/
structure DL2Weights (s : ℕ) where
  al : ℚ
  b1 : ℚ
  b2 : ℚ
  hal : 0 ≤ al
  hb1 : 0 ≤ b1
  hb2 : 0 ≤ b2
  hr1 : (1 : ℚ) ≤ 2 * al
  hr2b : ∀ e2 : ℕ, e2 ≤ 3 →
    (2 : ℚ) ≤ 3 * al + ((1 - min e2 1 : ℕ) : ℚ) * b1
      + (((2 - min e2 2 : ℕ) + (s - 5) + (s - 2 - e2) : ℕ) : ℚ) * b2
  hr2c : ∀ e1 e2 : ℕ, e1 ≤ 2 → e2 ≤ 2 →
    (1 : ℚ) ≤ al + (((1 - min e1 1) + (1 - min e2 1) : ℕ) : ℚ) * b1
      + ((((2 - min e1 2) + (s - 2 - e1)) + ((2 - min e2 2) + (s - 2 - e2)) : ℕ) : ℚ) * b2
  hr2c_span : (1 : ℚ) ≤ al + (2 * (s - 2) : ℕ) * b2
  hr3a : ∀ r : ℕ, 3 ≤ r →
    (2 : ℚ) + b2 ≤ ((r : ℚ) - 1) * al + ((s - 1 - r : ℕ) : ℚ) * (b1 + b2)
  hr3a2_ch : ∀ q : ℕ, 2 ≤ q →
    (3 : ℚ) + b2 ≤ (q : ℚ) * al + (((s - 3) + (s - 2 - q) : ℕ) : ℚ) * (b1 + b2)
  hr3a2_st : ∀ q1 q2 : ℕ, q1 ≤ 1 → q2 ≤ 1 →
    (2 : ℚ) + b2 ≤ al + ((((s - 3) + (s - 2 - q1) + (s - 2 - q2)) + ((1 - q1) + (1 - q2)) : ℕ) : ℚ) * b1
      + ((((s - 3) + (s - 2 - q1) + (s - 2 - q2)) + ((2 - q1) + (2 - q2)) : ℕ) : ℚ) * b2
  hr3a2_span : (2 : ℚ) + b2 ≤ al + (((s - 3) + 2 * (s - 2) : ℕ) : ℚ) * (b1 + b2)
  hr3b : ∀ r : ℕ, 2 ≤ r →
    (3 : ℚ) + b2 ≤ ((r : ℚ) - 1) * al + (((s - 2) + (s - 1 - r) : ℕ) : ℚ) * (b1 + b2)
  hr3b1_ch : ∀ q : ℕ, 2 ≤ q →
    (4 : ℚ) + b2 ≤ ((q : ℚ) - 1) * al + ((2 * (s - 2) + (s - 1 - q) : ℕ) : ℚ) * (b1 + b2)
  hr3b1_st : ∀ q : ℕ, q ≤ 1 →
    (3 : ℚ) + b2 ≤ (((2 * (s - 2) + (s - 1 - q)) + (1 - q) : ℕ) : ℚ) * b1
      + (((2 * (s - 2) + (s - 1 - q)) + (2 - q) : ℕ) : ℚ) * b2
  hr3b1_span : (3 : ℚ) ≤ ((3 * s - 6 : ℕ) : ℚ) * b1 + ((3 * s - 8 : ℕ) : ℚ) * b2

/-- Terminal vertex upper bound `nv2Bound s d₀ W` for starting at a root of degree `≥ d₀` (`s ≤ d₀`). -/
def nv2Bound (s d₀ : ℕ) (W : DL2Weights s) : ℚ :=
  let L : ℚ := 2 * (s : ℚ) - 1
  let t1 : ℚ := (L + 1) + W.al * (L - (d₀ : ℚ)) + (W.b1 + 2 * W.b2) * (L - 2)
  let t2 : ℚ := (L + 2) + W.al * (L - (d₀ : ℚ)) + W.b1 * (L - (s : ℚ)) + W.b2 * (2 * L - (s : ℚ))
  let t3 : ℚ := (L + 3) + W.al * (L - (d₀ : ℚ))
    + W.b1 * (L - 2 * ((s : ℚ) - 1)) + W.b2 * (2 * L - 2 * ((s : ℚ) - 1))
  max t1 (max t2 t3)

/-! ### Section 2: Priority 1–3 Moves (`deadLeaf2_step`) -/

/-- Helper: when `T` is a good tree, `u ∈ L(T)`, `S = N(u) \ T` has `S.card = 2`,
    each `w ∈ S` has `s - 2 - extDeg G T1 w ≤ |N(w) ∩ (L(T).erase u)|`. -/
private lemma card_nbr_in_leaves_of_card2 {G : SimpleGraph V} [DecidableRel G.Adj]
    {s : ℕ} {T : Subgraph G} (hT : IsGoodTree G T)
    (hmin : ∀ v : V, v ∉ T.verts → s ≤ G.degree v)
    {u : V} (huL : u ∈ leafFinset T)
    (hS2 : (G.neighborFinset u \ T.verts.toFinset).card = 2) :
    let S := G.neighborFinset u \ T.verts.toFinset
    have hu : u ∈ T.verts := Set.mem_toFinset.mp (leafFinset_subset_verts T huL)
    have hS_adj : ∀ w ∈ S, G.Adj u w := fun w hw => (G.mem_neighborFinset u w).mp (Finset.mem_sdiff.mp hw).1
    let T1 := addStarSub T u hu S hS_adj
    ∀ w ∈ S, s - 2 - extDeg G T1 w ≤ (G.neighborFinset w ∩ (leafFinset T).erase u).card := by
  intro S hu hS_adj T1 w hwS
  have hwT : w ∉ T.verts := fun h => (Finset.mem_sdiff.mp hwS).2 (Set.mem_toFinset.mpr h)
  have huw : G.Adj u w := hS_adj w hwS
  have h1 := card_nbr_in_leaves_erase hT huL hwT huw
  have hS_disj : ∀ z ∈ S, z ∉ T.verts := fun z hz hzT => (Finset.mem_sdiff.mp hz).2 (Set.mem_toFinset.mpr hzT)
  have h2 := expandLeaf_extDeg_eq T u hu S hS_disj hS_adj w
  have hinter_le1 : (G.neighborFinset w ∩ S).card ≤ 1 := by
    have hsub : G.neighborFinset w ∩ S ⊆ S.erase w := fun z hz => by
      obtain ⟨hzN, hzS⟩ := Finset.mem_inter.mp hz
      exact Finset.mem_erase.mpr ⟨fun h => G.loopless.irrefl w (h ▸ (G.mem_neighborFinset w z).mp hzN), hzS⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hwS] at hc
    have hSc : S.card = 2 := hS2
    omega
  have hdeg := hmin w hwT
  change extDeg G T1 w + (G.neighborFinset w ∩ S).card = extDeg G T w at h2
  omega

/-- Helper: when `T` is a good tree, `∀ v ∈ L(T), extDeg G T v ≤ 1`, `u ∈ L(T)` has `S1 = {w}`,
    `w` has `S2 = N(w) \ T1`, every `y ∈ S2` is NOT adjacent to `u` and satisfies
    `s - S2.card - extDeg G T2 y ≤ |N(y) ∩ (leafFinset T1).erase w|`. -/
private lemma card_nbr_in_leaves_step2_of_le1 {G : SimpleGraph V} [DecidableRel G.Adj]
    {s : ℕ} {T : Subgraph G} (hT : IsGoodTree G T)
    (hmin : ∀ v : V, v ∉ T.verts → s ≤ G.degree v)
    (hall_le1 : ∀ v ∈ leafFinset T, extDeg G T v ≤ 1)
    {u w : V} (huL : u ∈ leafFinset T) (huw : G.Adj u w) (hwT : w ∉ T.verts) :
    let S1 := G.neighborFinset u \ T.verts.toFinset
    have hu : u ∈ T.verts := Set.mem_toFinset.mp (leafFinset_subset_verts T huL)
    have hS1_adj : ∀ z ∈ S1, G.Adj u z := fun z hz => (G.mem_neighborFinset u z).mp (Finset.mem_sdiff.mp hz).1
    let T1 := addStarSub T u hu S1 hS1_adj
    have hwL1 : w ∈ leafFinset T1 := by
      have hwS1 : w ∈ S1 := Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset u w).mpr huw, fun h => hwT (Set.mem_toFinset.mp h)⟩
      have hleaf1 := (expandLeaf_isGoodTree hT huL ⟨w, hwS1⟩).2.1
      change leafFinset T1 = (leafFinset T).erase u ∪ S1 at hleaf1
      rw [hleaf1]; exact Finset.mem_union_right _ hwS1
    let S2 := G.neighborFinset w \ T1.verts.toFinset
    have hw1 : w ∈ T1.verts := Set.mem_toFinset.mp (leafFinset_subset_verts T1 hwL1)
    have hS2_adj : ∀ z ∈ S2, G.Adj w z := fun z hz => (G.mem_neighborFinset w z).mp (Finset.mem_sdiff.mp hz).1
    let T2 := addStarSub T1 w hw1 S2 hS2_adj
    ∀ y ∈ S2, s - S2.card - extDeg G T2 y ≤ (G.neighborFinset y ∩ (leafFinset T1).erase w).card := by
  intro S1 hu hS1_adj T1 hwL1 S2 hw1 hS2_adj T2 y hyS2
  have hwS1 : w ∈ S1 := Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset u w).mpr huw, fun h => hwT (Set.mem_toFinset.mp h)⟩
  have hS1_ne : S1.Nonempty := ⟨w, hwS1⟩
  have hT1 : IsGoodTree G T1 := (expandLeaf_isGoodTree hT huL hS1_ne).1
  have hyT1 : y ∉ T1.verts := fun h => (Finset.mem_sdiff.mp hyS2).2 (Set.mem_toFinset.mpr h)
  have hyT : y ∉ T.verts := fun h => hyT1 (Or.inl h)
  have hwy : G.Adj w y := hS2_adj y hyS2
  have h1 := card_nbr_in_leaves_erase hT1 hwL1 hyT1 hwy
  have hS2_disj : ∀ z ∈ S2, z ∉ T1.verts := fun z hz hzT => (Finset.mem_sdiff.mp hz).2 (Set.mem_toFinset.mpr hzT)
  have h2 := expandLeaf_extDeg_eq T1 w hw1 S2 hS2_disj hS2_adj y
  have hinter_le : (G.neighborFinset y ∩ S2).card ≤ S2.card - 1 := by
    have hsub : G.neighborFinset y ∩ S2 ⊆ S2.erase y := fun z hz => by
      obtain ⟨hzN, hzS⟩ := Finset.mem_inter.mp hz
      exact Finset.mem_erase.mpr ⟨fun h => G.loopless.irrefl y (h ▸ (G.mem_neighborFinset y z).mp hzN), hzS⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hyS2] at hc; exact hc
  have hdeg := hmin y hyT
  change extDeg G T2 y + (G.neighborFinset y ∩ S2).card = extDeg G T1 y at h2
  have hS2_pos : 1 ≤ S2.card := Finset.card_pos.mpr ⟨y, hyS2⟩
  omega

/-- Priority 1: `u ∈ L(T)` with `3 ≤ extDeg G T u`. -/
private lemma deadLeaf2_move1 {G : SimpleGraph V} [DecidableRel G.Adj]
    {s : ℕ} {T : Subgraph G} (W : DL2Weights s) (hT : IsGoodTree G T)
    {u : V} (huL : u ∈ leafFinset T) (h3 : 3 ≤ extDeg G T u) :
    ∃ T' : Subgraph G, IsGoodTree G T' ∧ T.verts ⊆ T'.verts ∧ T.verts.toFinset.card < T'.verts.toFinset.card ∧
      phi3 G W.al W.b1 W.b2 0 T' +
        (if T'.verts.toFinset = Finset.univ then 2 * (W.b1 + 2 * W.b2) else 0) ≤
        phi3 G W.al W.b1 W.b2 0 T := by
  set S := G.neighborFinset u \ T.verts.toFinset
  have hS3 : 3 ≤ S.card := h3
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hu : u ∈ T.verts := Set.mem_toFinset.mp (leafFinset_subset_verts T huL)
  have hS_adj : ∀ w ∈ S, G.Adj u w := fun w hw => (G.mem_neighborFinset u w).mp (Finset.mem_sdiff.mp hw).1
  have hS_disj : ∀ w ∈ S, w ∉ T.verts := fun w hw hwT => (Finset.mem_sdiff.mp hw).2 (Set.mem_toFinset.mpr hwT)
  set T' := addStarSub T u hu S hS_adj
  have hstep := expandLeaf_phi2_step_erase hT huL hS_ne W.hb1 W.hb2 (al := W.al) (g1 := 0) (g2 := 0)
    (Or.inl rfl) (Or.inl rfl)
  change phi3 G W.al W.b1 W.b2 0 T' + newLeafBonus G W.b1 W.b2 0 T' S ≤ _ at hstep
  have hbi := newLeafBonus_if_le W.hb1 W.hb2 (le_refl (0 : ℚ)) T' S (by omega : 2 ≤ S.card)
  simp only [mul_zero, add_zero] at hbi
  have hm1 : 1 - min S.card 1 = 0 := by omega
  have hm2 : 2 - min S.card 2 = 0 := by omega
  rw [hm1, hm2] at hstep
  have h2le : (2 : ℚ) ≤ (S.card : ℚ) - 1 := by
    have : (3 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hS3
    linarith
  have hal_m : 2 * W.al ≤ W.al * ((S.card : ℚ) - 1) := by nlinarith [W.hal]
  refine ⟨T', (expandLeaf_isGoodTree hT huL hS_ne).1, fun _ h => Or.inl h,
    expandLeaf_card_lt T u hu S hS_ne hS_disj hS_adj, ?_⟩
  push_cast at hstep; linarith [hstep, hbi, hal_m, W.hr1]

/-- Priority 2: `∀ v ∈ L(T), extDeg G T v ≤ 2` and `∃ u ∈ L(T)` with `extDeg G T u = 2`. -/
private lemma deadLeaf2_move2 {G : SimpleGraph V} [DecidableRel G.Adj]
    {s : ℕ} {T : Subgraph G} (hmin : ∀ v : V, v ∉ T.verts → s ≤ G.degree v)
    (W : DL2Weights s) (hT : IsGoodTree G T)
    (hall_le2 : ∀ v ∈ leafFinset T, extDeg G T v ≤ 2)
    {u : V} (huL : u ∈ leafFinset T) (h2 : extDeg G T u = 2) :
    ∃ T' : Subgraph G, IsGoodTree G T' ∧ T.verts ⊆ T'.verts ∧ T.verts.toFinset.card < T'.verts.toFinset.card ∧
      phi3 G W.al W.b1 W.b2 0 T' +
        (if T'.verts.toFinset = Finset.univ then 2 * (W.b1 + 2 * W.b2) else 0) ≤
        phi3 G W.al W.b1 W.b2 0 T := by
  set S := G.neighborFinset u \ T.verts.toFinset
  have hS2 : S.card = 2 := h2
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨w1, w2, hw12, hSeq⟩ := Finset.card_eq_two.mp hS2
  have hw1S : w1 ∈ S := by rw [hSeq]; simp
  have hw2S : w2 ∈ S := by rw [hSeq]; simp
  have hu : u ∈ T.verts := Set.mem_toFinset.mp (leafFinset_subset_verts T huL)
  have hS_adj : ∀ w ∈ S, G.Adj u w := fun w hw => (G.mem_neighborFinset u w).mp (Finset.mem_sdiff.mp hw).1
  have hS_disj : ∀ w ∈ S, w ∉ T.verts := fun w hw hwT => (Finset.mem_sdiff.mp hw).2 (Set.mem_toFinset.mpr hwT)
  set T1 := addStarSub T u hu S hS_adj
  obtain ⟨hT1, hleaf1, _, _, _⟩ := expandLeaf_isGoodTree hT huL hS_ne
  change IsGoodTree G T1 at hT1
  change leafFinset T1 = (leafFinset T).erase u ∪ S at hleaf1
  have hw1L1 : w1 ∈ leafFinset T1 := by rw [hleaf1]; exact Finset.mem_union_right _ hw1S
  have hw2L1 : w2 ∈ leafFinset T1 := by rw [hleaf1]; exact Finset.mem_union_right _ hw2S
  have hcard_w := card_nbr_in_leaves_of_card2 hT hmin huL hS2
  have hcard_w1 : s - 2 - extDeg G T1 w1 ≤ (G.neighborFinset w1 ∩ (leafFinset T).erase u).card := hcard_w w1 hw1S
  have hcard_w2 : s - 2 - extDeg G T1 w2 ≤ (G.neighborFinset w2 ∩ (leafFinset T).erase u).card := hcard_w w2 hw2S
  have hsum_pair : (s - 2 - extDeg G T1 w1) + (s - 2 - extDeg G T1 w2) ≤
      ∑ w ∈ S, (G.neighborFinset w ∩ (leafFinset T).erase u).card := by
    rw [hSeq, Finset.sum_pair hw12]; omega
  have hall_er2 : ∀ v ∈ (leafFinset T).erase u, extDeg G T v ≤ 2 := fun v hv => hall_le2 v (Finset.mem_of_mem_erase hv)
  -- Helper for 2-step expansion `(u → S) → (w_hi → S2)` when `3 ≤ extDeg G T1 w_hi` and `extDeg G T1 w_lo ≤ extDeg G T1 w_hi`:
  have h2step : ∀ (wa wb : V), wa ∈ S → wb ∈ S → wa ≠ wb →
      S = {wa, wb} → 3 ≤ extDeg G T1 wa → extDeg G T1 wb ≤ extDeg G T1 wa →
      ∃ T' : Subgraph G, IsGoodTree G T' ∧ T.verts ⊆ T'.verts ∧ T.verts.toFinset.card < T'.verts.toFinset.card ∧
        phi3 G W.al W.b1 W.b2 0 T' +
          (if T'.verts.toFinset = Finset.univ then 2 * (W.b1 + 2 * W.b2) else 0) ≤
          phi3 G W.al W.b1 W.b2 0 T := by
    intro wa wb hwaS hwbS hwab hSp hwa3 hwb_le
    have hwaL1 : wa ∈ leafFinset T1 := by rw [hleaf1]; exact Finset.mem_union_right _ hwaS
    set S2 := G.neighborFinset wa \ T1.verts.toFinset
    have hS2_ge3 : 3 ≤ S2.card := hwa3
    have hS2_ne : S2.Nonempty := Finset.card_pos.mp (by omega)
    have hwa1 : wa ∈ T1.verts := Set.mem_toFinset.mp (leafFinset_subset_verts T1 hwaL1)
    have hS2_adj : ∀ z ∈ S2, G.Adj wa z := fun z hz => (G.mem_neighborFinset wa z).mp (Finset.mem_sdiff.mp hz).1
    have hS2_disj : ∀ z ∈ S2, z ∉ T1.verts := fun z hz hzT => (Finset.mem_sdiff.mp hz).2 (Set.mem_toFinset.mpr hzT)
    set T2 := addStarSub T1 wa hwa1 S2 hS2_adj
    have hT2_ok : IsGoodTree G T2 ∧ T.verts ⊆ T2.verts ∧ T.verts.toFinset.card < T2.verts.toFinset.card :=
      ⟨(expandLeaf_isGoodTree hT1 hwaL1 hS2_ne).1, fun _ h => Or.inl (Or.inl h),
       lt_trans (expandLeaf_card_lt T u hu S hS_ne hS_disj hS_adj)
         (expandLeaf_card_lt T1 wa hwa1 S2 hS2_ne hS2_disj hS2_adj)⟩
    have hstep2 := expandLeaf_phi2_step_erase hT1 hwaL1 hS2_ne W.hb1 W.hb2 (al := W.al) (g1 := 0) (g2 := 0)
      (Or.inl rfl) (Or.inl rfl)
    change phi3 G W.al W.b1 W.b2 0 T2 + newLeafBonus G W.b1 W.b2 0 T2 S2 ≤ _ at hstep2
    have hbi := newLeafBonus_if_le W.hb1 W.hb2 (le_refl (0 : ℚ)) T2 S2 (by omega : 2 ≤ S2.card)
    simp only [mul_zero, add_zero] at hbi
    have hm1_2 : 1 - min S2.card 1 = 0 := by omega
    have hm2_2 : 2 - min S2.card 2 = 0 := by omega
    rw [hm1_2, hm2_2] at hstep2
    by_cases hwa4 : 4 ≤ S2.card
    · -- `r ≥ 4`: `dI = 2, dL = r ≥ 4`, `2 ≤ 4 * al`!
      have hstep1 := expandLeaf_phi2_step_erase hT huL hS_ne W.hb1 W.hb2 (al := W.al) (g1 := 0) (g2 := 0)
        (Or.inl rfl) (Or.inl rfl)
      change phi3 G W.al W.b1 W.b2 0 T1 + newLeafBonus G W.b1 W.b2 0 T1 S ≤ _ at hstep1
      have hnn := newLeafBonus_nonneg W.hb1 W.hb2 (le_refl (0 : ℚ)) T1 S
      have hm1 : 1 - min S.card 1 = 0 := by omega
      have hm2 : 2 - min S.card 2 = 0 := by omega
      rw [hm1, hm2, hS2] at hstep1
      have h3le : (3 : ℚ) ≤ (S2.card : ℚ) - 1 := by
        have : (4 : ℚ) ≤ (S2.card : ℚ) := by exact_mod_cast hwa4
        linarith
      have hal_m : 3 * W.al ≤ W.al * ((S2.card : ℚ) - 1) := by nlinarith [W.hal]
      refine ⟨T2, hT2_ok.1, hT2_ok.2.1, hT2_ok.2.2, ?_⟩
      push_cast at hstep1 hstep2; linarith [hstep1, hstep2, hnn, hbi, hal_m, W.hr1]
    · -- `r = 3` and `e2 = extDeg G T1 wb ≤ 3`!
      have hwa3_eq : S2.card = 3 := by omega
      have hwa_eq : extDeg G T1 wa = 3 := hwa3_eq
      set e2 := extDeg G T1 wb
      have he2_le3 : e2 ≤ 3 := by dsimp [e2]; omega
      have hsum_ab : (s - 5) + (s - 2 - e2) ≤ ∑ w ∈ S, (G.neighborFinset w ∩ (leafFinset T).erase u).card := by
        rw [hSp, Finset.sum_pair hwab]
        have ha := hcard_w wa hwaS
        have hb := hcard_w wb hwbS
        change s - 2 - extDeg G T1 wa ≤ _ at ha
        change s - 2 - e2 ≤ _ at hb
        rw [hwa_eq] at ha; omega
      have hstep1 := expandLeaf_phi2_step_erase hT huL hS_ne W.hb1 W.hb2 (al := W.al)
        (g1 := 0) (g2 := (s - 5) + (s - 2 - e2)) (Or.inl rfl) (Or.inr ⟨hall_er2, hsum_ab⟩)
      change phi3 G W.al W.b1 W.b2 0 T1 + newLeafBonus G W.b1 W.b2 0 T1 S ≤ _ at hstep1
      have hwb_bonus := newLeafBonus_ge_singleton W.hb1 W.hb2 (le_refl (0 : ℚ)) T1 hwbS
      simp only [zero_mul, add_zero] at hwb_bonus
      have hm1 : 1 - min S.card 1 = 0 := by omega
      have hm2 : 2 - min S.card 2 = 0 := by omega
      rw [hm1, hm2, hS2] at hstep1
      rw [hwa3_eq] at hstep2
      have hhr := W.hr2b e2 he2_le3
      refine ⟨T2, hT2_ok.1, hT2_ok.2.1, hT2_ok.2.2, ?_⟩
      push_cast at hstep1 hstep2 hwb_bonus hhr
      linarith [hstep1, hstep2, hwb_bonus, hbi, hhr]
  -- Dispatch on `max(extDeg G T1 w1, extDeg G T1 w2) ≥ 3` vs `≤ 2`
  by_cases hhi : 3 ≤ extDeg G T1 w1 ∨ 3 ≤ extDeg G T1 w2
  · by_cases h12 : extDeg G T1 w2 ≤ extDeg G T1 w1
    · exact h2step w1 w2 hw1S hw2S hw12 hSeq (by omega) h12
    · exact h2step w2 w1 hw2S hw1S hw12.symm (by rw [hSeq, Finset.pair_comm]) (by omega) (by omega)
  · push Not at hhi
    set e1 := extDeg G T1 w1
    set e2 := extDeg G T1 w2
    have he1 : e1 ≤ 2 := by omega
    have he2 : e2 ≤ 2 := by omega
    have hstep1 := expandLeaf_phi2_step_erase hT huL hS_ne W.hb1 W.hb2 (al := W.al)
      (g1 := 0) (g2 := (s - 2 - e1) + (s - 2 - e2)) (Or.inl rfl) (Or.inr ⟨hall_er2, hsum_pair⟩)
    change phi3 G W.al W.b1 W.b2 0 T1 + newLeafBonus G W.b1 W.b2 0 T1 S ≤ _ at hstep1
    have hnlb : newLeafBonus G W.b1 W.b2 0 T1 S =
        W.b1 * (((1 - min e1 1) + (1 - min e2 1) : ℕ) : ℚ) +
        W.b2 * (((2 - min e1 2) + (2 - min e2 2) : ℕ) : ℚ) := by
      unfold newLeafBonus
      rw [hSeq, Finset.sum_pair hw12, Finset.sum_pair hw12]
      simp only [zero_mul, add_zero, Nat.cast_add]; rfl
    have hm1 : 1 - min S.card 1 = 0 := by omega
    have hm2 : 2 - min S.card 2 = 0 := by omega
    rw [hm1, hm2, hS2, hnlb] at hstep1
    refine ⟨T1, hT1, fun _ h => Or.inl h, expandLeaf_card_lt T u hu S hS_ne hS_disj hS_adj, ?_⟩
    by_cases huniv : T1.verts.toFinset = Finset.univ
    · rw [if_pos huniv]
      have he1_0 : e1 = 0 := by
        dsimp [e1, extDeg]; rw [huniv, Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ _), Finset.card_empty]
      have he2_0 : e2 = 0 := by
        dsimp [e2, extDeg]; rw [huniv, Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ _), Finset.card_empty]
      rw [he1_0, he2_0] at hstep1
      have hsp := W.hr2c_span
      have h2eq : ((s - 2 - 0) + (s - 2 - 0) : ℕ) = 2 * (s - 2) := by omega
      rw [h2eq] at hstep1
      simp only [Nat.zero_min, Nat.sub_zero] at hstep1
      push_cast at hstep1 hsp; linarith
    · rw [if_neg huniv, add_zero]
      have hhr := W.hr2c e1 e2 he1 he2
      push_cast at hstep1 hhr; linarith

/-- Priority 3a: `∀ v ∈ L(T), extDeg G T v ≤ 1`, `u ∈ L(T)`, `u ~ w ∉ T`, `2 ≤ extDeg G T w`. -/
private lemma deadLeaf2_move3a {G : SimpleGraph V} [DecidableRel G.Adj]
    {s : ℕ} {T : Subgraph G} (hmin : ∀ v : V, v ∉ T.verts → s ≤ G.degree v)
    (W : DL2Weights s) (hT : IsGoodTree G T)
    (hall_le1 : ∀ v ∈ leafFinset T, extDeg G T v ≤ 1)
    {u w : V} (huL : u ∈ leafFinset T) (huw : G.Adj u w) (hwT : w ∉ T.verts)
    (hw2 : 2 ≤ extDeg G T w) :
    ∃ T' : Subgraph G, IsGoodTree G T' ∧ T.verts ⊆ T'.verts ∧ T.verts.toFinset.card < T'.verts.toFinset.card ∧
      phi3 G W.al W.b1 W.b2 0 T' +
        (if T'.verts.toFinset = Finset.univ then 2 * (W.b1 + 2 * W.b2) else 0) ≤
        phi3 G W.al W.b1 W.b2 0 T := by
  have hall_er1 : ∀ v ∈ (leafFinset T).erase u, extDeg G T v ≤ 1 := fun v hv => hall_le1 v (Finset.mem_of_mem_erase hv)
  have hall_er2 : ∀ v ∈ (leafFinset T).erase u, extDeg G T v ≤ 2 := fun v hv => le_trans (hall_er1 v hv) (by omega)
  set S1 := G.neighborFinset u \ T.verts.toFinset
  have hwS1 : w ∈ S1 := Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset u w).mpr huw, fun h => hwT (Set.mem_toFinset.mp h)⟩
  have hS1_card : S1.card = 1 := by
    have h1 := hall_le1 u huL; have hpos := Finset.card_pos.mpr ⟨w, hwS1⟩; change S1.card ≤ 1 at h1; omega
  have hS1_eq : S1 = {w} := Finset.card_eq_one.mp hS1_card |>.elim fun z hz => by
    rw [hz, Finset.mem_singleton] at hwS1; subst hwS1; exact hz
  have hS1_ne : S1.Nonempty := ⟨w, hwS1⟩
  have hu : u ∈ T.verts := Set.mem_toFinset.mp (leafFinset_subset_verts T huL)
  have hS1_adj : ∀ z ∈ S1, G.Adj u z := fun z hz => (G.mem_neighborFinset u z).mp (Finset.mem_sdiff.mp hz).1
  have hS1_disj : ∀ z ∈ S1, z ∉ T.verts := fun z hz hzT => (Finset.mem_sdiff.mp hz).2 (Set.mem_toFinset.mpr hzT)
  set T1 := addStarSub T u hu S1 hS1_adj
  obtain ⟨hT1, hleaf1, _, _, hdisj1⟩ := expandLeaf_isGoodTree hT huL hS1_ne
  change IsGoodTree G T1 at hT1
  change leafFinset T1 = (leafFinset T).erase u ∪ S1 at hleaf1
  have hwL1 : w ∈ leafFinset T1 := by rw [hleaf1]; exact Finset.mem_union_right _ hwS1
  have hleaf1_er : (leafFinset T1).erase w = (leafFinset T).erase u := by
    rw [hleaf1, hS1_eq]
    ext v; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨hvw, h | rfl⟩; exact h; exact absurd rfl hvw
    · intro hv; refine ⟨fun h => hwT (Set.mem_toFinset.mp (leafFinset_subset_verts T (h ▸ hv.2))), Or.inl hv⟩
  have hall_T1_er1 : ∀ v ∈ (leafFinset T1).erase w, extDeg G T1 v ≤ 1 := fun v hv => by
    rw [hleaf1_er] at hv
    have heq := expandLeaf_extDeg_eq T u hu S1 hS1_disj hS1_adj v
    have hle := hall_er1 v hv
    change extDeg G T1 v + (G.neighborFinset v ∩ S1).card = extDeg G T v at heq; omega
  have hall_T1_er2 : ∀ v ∈ (leafFinset T1).erase w, extDeg G T1 v ≤ 2 := fun v hv => le_trans (hall_T1_er1 v hv) (by omega)
  set S2 := G.neighborFinset w \ T1.verts.toFinset
  have hS2_eq_ext : S2.card = extDeg G T w := by
    have heq := expandLeaf_extDeg_eq T u hu S1 hS1_disj hS1_adj w
    have h0 : (G.neighborFinset w ∩ S1).card = 0 := by
      rw [hS1_eq, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro z hz; obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
      rw [Finset.mem_singleton] at hz2; subst hz2
      exact G.loopless.irrefl z ((G.mem_neighborFinset z z).mp hz1)
    change S2.card + (G.neighborFinset w ∩ S1).card = extDeg G T w at heq; omega
  set r := S2.card
  have hr2 : 2 ≤ r := by omega
  have hS2_ne : S2.Nonempty := Finset.card_pos.mp (by omega)
  have hw1 : w ∈ T1.verts := Set.mem_toFinset.mp (leafFinset_subset_verts T1 hwL1)
  have hS2_adj : ∀ z ∈ S2, G.Adj w z := fun z hz => (G.mem_neighborFinset w z).mp (Finset.mem_sdiff.mp hz).1
  have hS2_disj : ∀ z ∈ S2, z ∉ T1.verts := fun z hz hzT => (Finset.mem_sdiff.mp hz).2 (Set.mem_toFinset.mpr hzT)
  set T2 := addStarSub T1 w hw1 S2 hS2_adj
  obtain ⟨hT2, hleaf2, _, _, _⟩ := expandLeaf_isGoodTree hT1 hwL1 hS2_ne
  change IsGoodTree G T2 at hT2
  change leafFinset T2 = (leafFinset T1).erase w ∪ S2 at hleaf2
  have hw_nbr : s - 1 - r ≤ (G.neighborFinset w ∩ (leafFinset T).erase u).card := by
    have := card_nbr_in_leaves_erase hT huL hwT huw; have := hmin w hwT; omega
  have hsum_w : s - 1 - r ≤ ∑ x ∈ S1, (G.neighborFinset x ∩ (leafFinset T).erase u).card := by
    rw [hS1_eq, Finset.sum_singleton]; exact hw_nbr
  have hstep1 := expandLeaf_phi2_step_erase hT huL hS1_ne W.hb1 W.hb2 (al := W.al)
    (g1 := s - 1 - r) (g2 := s - 1 - r) (Or.inr ⟨hall_er1, hsum_w⟩) (Or.inr ⟨hall_er2, hsum_w⟩)
  change phi3 G W.al W.b1 W.b2 0 T1 + newLeafBonus G W.b1 W.b2 0 T1 S1 ≤ _ at hstep1
  have hcancel1 := newLeafBonus_ge_singleton W.hb1 W.hb2 (le_refl (0 : ℚ)) T1 hwS1
  simp only [zero_mul, add_zero] at hcancel1
  change W.b1 * ((1 - min S2.card 1 : ℕ) : ℚ) + W.b2 * ((2 - min S2.card 2 : ℕ) : ℚ) ≤
    newLeafBonus G W.b1 W.b2 0 T1 S1 at hcancel1
  have hm1_1 : 1 - min S1.card 1 = 0 := by omega
  have hm2_1 : 2 - min S1.card 2 = 1 := by omega
  rw [hm1_1, hm2_1, hS1_card] at hstep1
  by_cases hr3 : 3 ≤ r
  · -- `r ≥ 3`: stop at `T2`!
    have hstep2 := expandLeaf_phi2_step_erase hT1 hwL1 hS2_ne W.hb1 W.hb2 (al := W.al) (g1 := 0) (g2 := 0)
      (Or.inl rfl) (Or.inl rfl)
    change phi3 G W.al W.b1 W.b2 0 T2 + newLeafBonus G W.b1 W.b2 0 T2 S2 ≤ _ at hstep2
    have hbi := newLeafBonus_if_le W.hb1 W.hb2 (le_refl (0 : ℚ)) T2 S2 hr2
    simp only [mul_zero, add_zero] at hbi
    have hhr := W.hr3a r hr3
    refine ⟨T2, hT2, fun _ h => Or.inl (Or.inl h),
      lt_trans (expandLeaf_card_lt T u hu S1 hS1_ne hS1_disj hS1_adj)
        (expandLeaf_card_lt T1 w hw1 S2 hS2_ne hS2_disj hS2_adj), ?_⟩
    push_cast at hstep1 hstep2 hcancel1 hhr
    linarith [hstep1, hstep2, hcancel1, hbi, hhr]
  · -- `r = 2`: `S2 = {y1, y2}`, count neighbors of `y1, y2` in `(leafFinset T1).erase w`!
    have hr2_eq : S2.card = 2 := by omega
    obtain ⟨y1, y2, hy12, hS2eq⟩ := Finset.card_eq_two.mp hr2_eq
    have hy1S2 : y1 ∈ S2 := by rw [hS2eq]; simp
    have hy2S2 : y2 ∈ S2 := by rw [hS2eq]; simp
    have hcard_y := card_nbr_in_leaves_step2_of_le1 hT hmin hall_le1 huL huw hwT
    have hy1_nbr : s - 2 - extDeg G T2 y1 ≤ (G.neighborFinset y1 ∩ (leafFinset T1).erase w).card := by
      have := hcard_y y1 hy1S2; rwa [hr2_eq] at this
    have hy2_nbr : s - 2 - extDeg G T2 y2 ≤ (G.neighborFinset y2 ∩ (leafFinset T1).erase w).card := by
      have := hcard_y y2 hy2S2; rwa [hr2_eq] at this
    by_cases hch : 2 ≤ extDeg G T2 y1 ∨ 2 ≤ extDeg G T2 y2
    · -- Chain `T2 → T3` at whichever `y_i` has `q = extDeg G T2 y_i ≥ 2`!
      have hchain : ∀ y ∈ S2, 2 ≤ extDeg G T2 y →
          ∃ T' : Subgraph G, IsGoodTree G T' ∧ T.verts ⊆ T'.verts ∧ T.verts.toFinset.card < T'.verts.toFinset.card ∧
            phi3 G W.al W.b1 W.b2 0 T' +
              (if T'.verts.toFinset = Finset.univ then 2 * (W.b1 + 2 * W.b2) else 0) ≤
              phi3 G W.al W.b1 W.b2 0 T := by
        intro y hyS2 hy2
        have hyL2 : y ∈ leafFinset T2 := by rw [hleaf2]; exact Finset.mem_union_right _ hyS2
        set S3 := G.neighborFinset y \ T2.verts.toFinset
        set q := S3.card
        have hq2 : 2 ≤ q := hy2
        have hS3_ne : S3.Nonempty := Finset.card_pos.mp (by omega)
        have hy2v : y ∈ T2.verts := Set.mem_toFinset.mp (leafFinset_subset_verts T2 hyL2)
        have hS3_adj : ∀ z ∈ S3, G.Adj y z := fun z hz => (G.mem_neighborFinset y z).mp (Finset.mem_sdiff.mp hz).1
        have hS3_disj : ∀ z ∈ S3, z ∉ T2.verts := fun z hz hzT => (Finset.mem_sdiff.mp hz).2 (Set.mem_toFinset.mpr hzT)
        set T3 := addStarSub T2 y hy2v S3 hS3_adj
        have hy_nbr : s - 2 - q ≤ (G.neighborFinset y ∩ (leafFinset T1).erase w).card := by
          have := hcard_y y hyS2; rwa [hr2_eq] at this
        have hsum_y : s - 2 - q ≤ ∑ x ∈ S2, (G.neighborFinset x ∩ (leafFinset T1).erase w).card :=
          le_trans hy_nbr (Finset.single_le_sum (f := fun x => (G.neighborFinset x ∩ (leafFinset T1).erase w).card) (fun _ _ => Nat.zero_le _) hyS2)
        have hstep2 := expandLeaf_phi2_step_erase hT1 hwL1 hS2_ne W.hb1 W.hb2 (al := W.al)
          (g1 := s - 2 - q) (g2 := s - 2 - q) (Or.inr ⟨hall_T1_er1, hsum_y⟩) (Or.inr ⟨hall_T1_er2, hsum_y⟩)
        change phi3 G W.al W.b1 W.b2 0 T2 + newLeafBonus G W.b1 W.b2 0 T2 S2 ≤ _ at hstep2
        have hnn2 := newLeafBonus_nonneg W.hb1 W.hb2 (le_refl (0 : ℚ)) T2 S2
        have hstep3 := expandLeaf_phi2_step_erase hT2 hyL2 hS3_ne W.hb1 W.hb2 (al := W.al)
          (g1 := 0) (g2 := 0) (Or.inl rfl) (Or.inl rfl)
        change phi3 G W.al W.b1 W.b2 0 T3 + newLeafBonus G W.b1 W.b2 0 T3 S3 ≤ _ at hstep3
        have hbi := newLeafBonus_if_le W.hb1 W.hb2 (le_refl (0 : ℚ)) T3 S3 hq2
        simp only [mul_zero, add_zero] at hbi
        have hm1_3 : 1 - min S3.card 1 = 0 := by omega
        have hm2_3 : 2 - min S3.card 2 = 0 := by omega
        rw [hm1_3, hm2_3] at hstep3
        have hhr := W.hr3a2_ch q hq2
        have hr_eq : r = 2 := hr2_eq
        rw [hr_eq] at hstep1
        have hsub_eq : s - 1 - 2 = s - 3 := by omega
        rw [hsub_eq] at hstep1
        rw [hr2_eq] at hstep2 hcancel1
        have hm1_2 : 1 - min 2 1 = 0 := rfl
        have hm2_2 : 2 - min 2 2 = 0 := rfl
        rw [hm1_2, hm2_2] at hstep2 hcancel1
        refine ⟨T3, (expandLeaf_isGoodTree hT2 hyL2 hS3_ne).1, fun _ h => Or.inl (Or.inl (Or.inl h)),
          lt_trans (lt_trans (expandLeaf_card_lt T u hu S1 hS1_ne hS1_disj hS1_adj)
            (expandLeaf_card_lt T1 w hw1 S2 hS2_ne hS2_disj hS2_adj))
            (expandLeaf_card_lt T2 y hy2v S3 hS3_ne hS3_disj hS3_adj), ?_⟩
        push_cast at hstep1 hstep2 hstep3 hcancel1 hhr
        linarith [hstep1, hstep2, hstep3, hcancel1, hnn2, hbi, hhr]
      rcases hch with h1 | h2
      · exact hchain y1 hy1S2 h1
      · exact hchain y2 hy2S2 h2
    · -- Stop at `T2`: BOTH `y1, y2` have `q1, q2 ≤ 1`!
      push Not at hch
      set q1 := extDeg G T2 y1
      set q2 := extDeg G T2 y2
      have hq1 : q1 ≤ 1 := by omega
      have hq2 : q2 ≤ 1 := by omega
      have hsum_y : (s - 2 - q1) + (s - 2 - q2) ≤ ∑ x ∈ S2, (G.neighborFinset x ∩ (leafFinset T1).erase w).card := by
        rw [hS2eq, Finset.sum_pair hy12]; omega
      have hstep2 := expandLeaf_phi2_step_erase hT1 hwL1 hS2_ne W.hb1 W.hb2 (al := W.al)
        (g1 := (s - 2 - q1) + (s - 2 - q2)) (g2 := (s - 2 - q1) + (s - 2 - q2))
        (Or.inr ⟨hall_T1_er1, hsum_y⟩) (Or.inr ⟨hall_T1_er2, hsum_y⟩)
      change phi3 G W.al W.b1 W.b2 0 T2 + newLeafBonus G W.b1 W.b2 0 T2 S2 ≤ _ at hstep2
      have hnlb2 : newLeafBonus G W.b1 W.b2 0 T2 S2 =
          W.b1 * (((1 - q1) + (1 - q2) : ℕ) : ℚ) + W.b2 * (((2 - q1) + (2 - q2) : ℕ) : ℚ) := by
        unfold newLeafBonus
        rw [hS2eq, Finset.sum_pair hy12, Finset.sum_pair hy12]
        have m11 : min q1 1 = q1 := min_eq_left hq1
        have m12 : min q2 1 = q2 := min_eq_left hq2
        have m21 : min q1 2 = q1 := min_eq_left (by omega)
        have m22 : min q2 2 = q2 := min_eq_left (by omega)
        change W.b1 * ((1 - min q1 1 + (1 - min q2 1) : ℕ) : ℚ) +
          W.b2 * ((2 - min q1 2 + (2 - min q2 2) : ℕ) : ℚ) + 0 * _ = _
        rw [m11, m12, m21, m22, zero_mul, add_zero]
      have hr_eq : r = 2 := hr2_eq
      rw [hr_eq] at hstep1
      have hsub_eq : s - 1 - 2 = s - 3 := by omega
      rw [hsub_eq] at hstep1
      rw [hr2_eq] at hstep2 hcancel1
      rw [hnlb2] at hstep2
      have hm1_2 : 1 - min 2 1 = 0 := rfl
      have hm2_2 : 2 - min 2 2 = 0 := rfl
      rw [hm1_2, hm2_2] at hstep2 hcancel1
      refine ⟨T2, hT2, fun _ h => Or.inl (Or.inl h),
        lt_trans (expandLeaf_card_lt T u hu S1 hS1_ne hS1_disj hS1_adj)
          (expandLeaf_card_lt T1 w hw1 S2 hS2_ne hS2_disj hS2_adj), ?_⟩
      by_cases huniv : T2.verts.toFinset = Finset.univ
      · rw [if_pos huniv]
        have hq1_0 : q1 = 0 := by
          dsimp [q1, extDeg]; rw [huniv, Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ _), Finset.card_empty]
        have hq2_0 : q2 = 0 := by
          dsimp [q2, extDeg]; rw [huniv, Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ _), Finset.card_empty]
        rw [hq1_0, hq2_0] at hstep2
        simp only [Nat.sub_zero] at hstep2
        have hsp := W.hr3a2_span
        have heq_sp : (s - 3) + ((s - 2 - 0) + (s - 2 - 0)) = (s - 3) + 2 * (s - 2) := by omega
        push_cast at hstep1 hstep2 hcancel1 hsp
        have hq_sp : ((s - 3 : ℕ) : ℚ) + ((s - 2 : ℕ) : ℚ) + ((s - 2 : ℕ) : ℚ) =
            (((s - 3) + 2 * (s - 2) : ℕ) : ℚ) := by push_cast; ring
        linarith
      · rw [if_neg huniv, add_zero]
        have hhr := W.hr3a2_st q1 q2 hq1 hq2
        push_cast at hstep1 hstep2 hcancel1 hhr
        linarith

/-- Priority 3b: `∀ v ∈ L(T), extDeg G T v ≤ 1`, `u ∈ L(T)`, `u ~ w ∉ T` (`extDeg G T w ≤ 1`),
    `w ~ y ∉ T`, `2 ≤ |N(y) \ T|` (i.e. `1 ≤ extDeg G T2 y`). -/
private lemma deadLeaf2_move3b {G : SimpleGraph V} [DecidableRel G.Adj]
    {s : ℕ} (hs5 : 5 ≤ s) {T : Subgraph G} (hmin : ∀ v : V, v ∉ T.verts → s ≤ G.degree v)
    (W : DL2Weights s) (hT : IsGoodTree G T)
    (hall_le1 : ∀ v ∈ leafFinset T, extDeg G T v ≤ 1)
    {u w y : V} (huL : u ∈ leafFinset T) (huw : G.Adj u w) (hwT : w ∉ T.verts)
    (hw_le1 : extDeg G T w ≤ 1) (hwy : G.Adj w y) (hyT : y ∉ T.verts)
    (hy2 : 2 ≤ (G.neighborFinset y \ T.verts.toFinset).card) :
    ∃ T' : Subgraph G, IsGoodTree G T' ∧ T.verts ⊆ T'.verts ∧ T.verts.toFinset.card < T'.verts.toFinset.card ∧
      phi3 G W.al W.b1 W.b2 0 T' +
        (if T'.verts.toFinset = Finset.univ then 2 * (W.b1 + 2 * W.b2) else 0) ≤
        phi3 G W.al W.b1 W.b2 0 T := by
  have hall_er1 : ∀ v ∈ (leafFinset T).erase u, extDeg G T v ≤ 1 := fun v hv => hall_le1 v (Finset.mem_of_mem_erase hv)
  have hall_er2 : ∀ v ∈ (leafFinset T).erase u, extDeg G T v ≤ 2 := fun v hv => le_trans (hall_er1 v hv) (by omega)
  set S1 := G.neighborFinset u \ T.verts.toFinset
  have hwS1 : w ∈ S1 := Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset u w).mpr huw, fun h => hwT (Set.mem_toFinset.mp h)⟩
  have hS1_card : S1.card = 1 := by
    have h1 := hall_le1 u huL; have hpos := Finset.card_pos.mpr ⟨w, hwS1⟩; change S1.card ≤ 1 at h1; omega
  have hS1_eq : S1 = {w} := Finset.card_eq_one.mp hS1_card |>.elim fun z hz => by
    rw [hz, Finset.mem_singleton] at hwS1; subst hwS1; exact hz
  have hS1_ne : S1.Nonempty := ⟨w, hwS1⟩
  have hu : u ∈ T.verts := Set.mem_toFinset.mp (leafFinset_subset_verts T huL)
  have hS1_adj : ∀ z ∈ S1, G.Adj u z := fun z hz => (G.mem_neighborFinset u z).mp (Finset.mem_sdiff.mp hz).1
  have hS1_disj : ∀ z ∈ S1, z ∉ T.verts := fun z hz hzT => (Finset.mem_sdiff.mp hz).2 (Set.mem_toFinset.mpr hzT)
  set T1 := addStarSub T u hu S1 hS1_adj
  obtain ⟨hT1, hleaf1, _, _, _⟩ := expandLeaf_isGoodTree hT huL hS1_ne
  change IsGoodTree G T1 at hT1
  change leafFinset T1 = (leafFinset T).erase u ∪ S1 at hleaf1
  have hwL1 : w ∈ leafFinset T1 := by rw [hleaf1]; exact Finset.mem_union_right _ hwS1
  have hleaf1_er : (leafFinset T1).erase w = (leafFinset T).erase u := by
    rw [hleaf1, hS1_eq]
    ext v; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨hvw, h | rfl⟩; exact h; exact absurd rfl hvw
    · intro hv; refine ⟨fun h => hwT (Set.mem_toFinset.mp (leafFinset_subset_verts T (h ▸ hv.2))), Or.inl hv⟩
  have hall_T1_er1 : ∀ v ∈ (leafFinset T1).erase w, extDeg G T1 v ≤ 1 := fun v hv => by
    rw [hleaf1_er] at hv
    have heq := expandLeaf_extDeg_eq T u hu S1 hS1_disj hS1_adj v
    have hle := hall_er1 v hv
    change extDeg G T1 v + (G.neighborFinset v ∩ S1).card = extDeg G T v at heq; omega
  have hall_T1_er2 : ∀ v ∈ (leafFinset T1).erase w, extDeg G T1 v ≤ 2 := fun v hv => le_trans (hall_T1_er1 v hv) (by omega)
  have hw1 : w ∈ T1.verts := Set.mem_toFinset.mp (leafFinset_subset_verts T1 hwL1)
  have hwy_ne : w ≠ y := G.ne_of_adj hwy
  have hyT1 : y ∉ T1.verts := fun h => by
    rcases h with h | h; exact hyT h
    rw [Finset.mem_coe, hS1_eq, Finset.mem_singleton] at h; exact hwy_ne h.symm
  set S2 := G.neighborFinset w \ T1.verts.toFinset
  have hyS2 : y ∈ S2 := Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset w y).mpr hwy, fun h => hyT1 (Set.mem_toFinset.mp h)⟩
  have hS2_card : S2.card = 1 := by
    have heq := expandLeaf_extDeg_eq T u hu S1 hS1_disj hS1_adj w
    have hpos := Finset.card_pos.mpr ⟨y, hyS2⟩
    change S2.card + (G.neighborFinset w ∩ S1).card = extDeg G T w at heq; omega
  have hS2_eq : S2 = {y} := Finset.card_eq_one.mp hS2_card |>.elim fun z hz => by
    rw [hz, Finset.mem_singleton] at hyS2; subst hyS2; exact hz
  have hS2_ne : S2.Nonempty := ⟨y, hyS2⟩
  have hS2_adj : ∀ z ∈ S2, G.Adj w z := fun z hz => (G.mem_neighborFinset w z).mp (Finset.mem_sdiff.mp hz).1
  have hS2_disj : ∀ z ∈ S2, z ∉ T1.verts := fun z hz hzT => (Finset.mem_sdiff.mp hz).2 (Set.mem_toFinset.mpr hzT)
  set T2 := addStarSub T1 w hw1 S2 hS2_adj
  obtain ⟨hT2, hleaf2, _, _, _⟩ := expandLeaf_isGoodTree hT1 hwL1 hS2_ne
  change IsGoodTree G T2 at hT2
  change leafFinset T2 = (leafFinset T1).erase w ∪ S2 at hleaf2
  have hyL2 : y ∈ leafFinset T2 := by rw [hleaf2]; exact Finset.mem_union_right _ hyS2
  have hleaf2_er : (leafFinset T2).erase y = (leafFinset T1).erase w := by
    rw [hleaf2, hS2_eq]
    ext v; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨hvy, h | rfl⟩; exact h; exact absurd rfl hvy
    · intro hv; refine ⟨fun h => hyT1 (Set.mem_toFinset.mp (leafFinset_subset_verts T1 (h ▸ hv.2))), Or.inl hv⟩
  have hall_T2_er1 : ∀ v ∈ (leafFinset T2).erase y, extDeg G T2 v ≤ 1 := fun v hv => by
    rw [hleaf2_er] at hv
    have heq := expandLeaf_extDeg_eq T1 w hw1 S2 hS2_disj hS2_adj v
    have hle := hall_T1_er1 v hv
    change extDeg G T2 v + (G.neighborFinset v ∩ S2).card = extDeg G T1 v at heq; omega
  have hall_T2_er2 : ∀ v ∈ (leafFinset T2).erase y, extDeg G T2 v ≤ 2 := fun v hv => le_trans (hall_T2_er1 v hv) (by omega)
  have hy2v : y ∈ T2.verts := Set.mem_toFinset.mp (leafFinset_subset_verts T2 hyL2)
  set S3 := G.neighborFinset y \ T2.verts.toFinset
  have hS3_pos : 1 ≤ S3.card := by
    have hT2v : T2.verts.toFinset = T.verts.toFinset ∪ ({w, y} : Finset V) := by
      have h1 := expandLeaf_verts T u hu S1 hS1_adj
      have h2 := expandLeaf_verts T1 w hw1 S2 hS2_adj
      change T1.verts.toFinset = T.verts.toFinset ∪ S1 at h1
      change T2.verts.toFinset = T1.verts.toFinset ∪ S2 at h2
      rw [h2, h1, hS1_eq, hS2_eq]; ext z; simp
    have hsub : G.neighborFinset y \ T.verts.toFinset ⊆ insert w S3 := fun z hz => by
      obtain ⟨hzN, hzT⟩ := Finset.mem_sdiff.mp hz
      by_cases hzw : z = w
      · exact hzw ▸ Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        refine Finset.mem_sdiff.mpr ⟨hzN, fun hzT2 => ?_⟩
        rw [hT2v] at hzT2
        rcases Finset.mem_union.mp hzT2 with h1 | h2
        · exact hzT h1
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
          rcases h2 with rfl | rfl
          · exact hzw rfl
          · exact G.loopless.irrefl z ((G.mem_neighborFinset z z).mp hzN)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    omega
  set r := S3.card
  have hS3_ne : S3.Nonempty := Finset.card_pos.mp hS3_pos
  have hS3_adj : ∀ z ∈ S3, G.Adj y z := fun z hz => (G.mem_neighborFinset y z).mp (Finset.mem_sdiff.mp hz).1
  have hS3_disj : ∀ z ∈ S3, z ∉ T2.verts := fun z hz hzT => (Finset.mem_sdiff.mp hz).2 (Set.mem_toFinset.mpr hzT)
  set T3 := addStarSub T2 y hy2v S3 hS3_adj
  obtain ⟨hT3, hleaf3, _, _, _⟩ := expandLeaf_isGoodTree hT2 hyL2 hS3_ne
  change IsGoodTree G T3 at hT3
  change leafFinset T3 = (leafFinset T2).erase y ∪ S3 at hleaf3
  -- Bound `w`'s neighbors in `L(T) \ {u}`: `≥ s - 2`
  have hw_nbr : s - 2 ≤ (G.neighborFinset w ∩ (leafFinset T).erase u).card := by
    have := card_nbr_in_leaves_erase hT huL hwT huw; have := hmin w hwT; omega
  have hsum_w : s - 2 ≤ ∑ x ∈ S1, (G.neighborFinset x ∩ (leafFinset T).erase u).card := by
    rw [hS1_eq, Finset.sum_singleton]; exact hw_nbr
  -- Bound `y`'s neighbors in `L(T1) \ {w}`: `≥ s - 1 - r`
  have hy_nbr : s - 1 - r ≤ (G.neighborFinset y ∩ (leafFinset T1).erase w).card := by
    have hcard_y := card_nbr_in_leaves_step2_of_le1 hT hmin hall_le1 huL huw hwT y hyS2
    rw [hS2_card] at hcard_y; exact hcard_y
  have hsum_y : s - 1 - r ≤ ∑ x ∈ S2, (G.neighborFinset x ∩ (leafFinset T1).erase w).card := by
    rw [hS2_eq, Finset.sum_singleton]; exact hy_nbr
  have hstep1 := expandLeaf_phi2_step_erase hT huL hS1_ne W.hb1 W.hb2 (al := W.al)
    (g1 := s - 2) (g2 := s - 2) (Or.inr ⟨hall_er1, hsum_w⟩) (Or.inr ⟨hall_er2, hsum_w⟩)
  change phi3 G W.al W.b1 W.b2 0 T1 + newLeafBonus G W.b1 W.b2 0 T1 S1 ≤ _ at hstep1
  have hcancel1 := newLeafBonus_ge_singleton W.hb1 W.hb2 (le_refl (0 : ℚ)) T1 hwS1
  simp only [zero_mul, add_zero] at hcancel1
  change W.b1 * ((1 - min S2.card 1 : ℕ) : ℚ) + W.b2 * ((2 - min S2.card 2 : ℕ) : ℚ) ≤
    newLeafBonus G W.b1 W.b2 0 T1 S1 at hcancel1
  have hstep2 := expandLeaf_phi2_step_erase hT1 hwL1 hS2_ne W.hb1 W.hb2 (al := W.al)
    (g1 := s - 1 - r) (g2 := s - 1 - r) (Or.inr ⟨hall_T1_er1, hsum_y⟩) (Or.inr ⟨hall_T1_er2, hsum_y⟩)
  change phi3 G W.al W.b1 W.b2 0 T2 + newLeafBonus G W.b1 W.b2 0 T2 S2 ≤ _ at hstep2
  have hcancel2 := newLeafBonus_ge_singleton W.hb1 W.hb2 (le_refl (0 : ℚ)) T2 hyS2
  simp only [zero_mul, add_zero] at hcancel2
  change W.b1 * ((1 - min S3.card 1 : ℕ) : ℚ) + W.b2 * ((2 - min S3.card 2 : ℕ) : ℚ) ≤
    newLeafBonus G W.b1 W.b2 0 T2 S2 at hcancel2
  have hm1_1 : 1 - min S1.card 1 = 0 := by omega
  have hm2_1 : 2 - min S1.card 2 = 1 := by omega
  have hm1_2 : 1 - min S2.card 1 = 0 := by omega
  have hm2_2 : 2 - min S2.card 2 = 1 := by omega
  rw [hm1_1, hm2_1, hS1_card] at hstep1
  rw [hm1_2, hm2_2] at hstep2 hcancel1
  rw [hS2_card] at hstep2
  by_cases hr2 : 2 ≤ r
  · -- `r ≥ 2`: stop at `T3`!
    have hstep3 := expandLeaf_phi2_step_erase hT2 hyL2 hS3_ne W.hb1 W.hb2 (al := W.al)
      (g1 := 0) (g2 := 0) (Or.inl rfl) (Or.inl rfl)
    change phi3 G W.al W.b1 W.b2 0 T3 + newLeafBonus G W.b1 W.b2 0 T3 S3 ≤ _ at hstep3
    have hbi := newLeafBonus_if_le W.hb1 W.hb2 (le_refl (0 : ℚ)) T3 S3 hr2
    simp only [mul_zero, add_zero] at hbi
    have hhr := W.hr3b r hr2
    refine ⟨T3, hT3, fun _ h => Or.inl (Or.inl (Or.inl h)),
      lt_trans (lt_trans (expandLeaf_card_lt T u hu S1 hS1_ne hS1_disj hS1_adj)
        (expandLeaf_card_lt T1 w hw1 S2 hS2_ne hS2_disj hS2_adj))
        (expandLeaf_card_lt T2 y hy2v S3 hS3_ne hS3_disj hS3_adj), ?_⟩
    push_cast at hstep1 hstep2 hstep3 hcancel1 hcancel2 hhr
    linarith [hstep1, hstep2, hstep3, hcancel1, hcancel2, hbi, hhr]
  · -- `r = 1`: `S3 = {z1}`! Count `z1`'s neighbors in `(leafFinset T2).erase y`!
    have hr1 : S3.card = 1 := by omega
    obtain ⟨z1, hS3eq⟩ := Finset.card_eq_one.mp hr1
    have hz1S3 : z1 ∈ S3 := by rw [hS3eq]; simp
    have hz1T2 : z1 ∉ T2.verts := hS3_disj z1 hz1S3
    have hz1T : z1 ∉ T.verts := fun h => hz1T2 (Or.inl (Or.inl h))
    have hyz1 : G.Adj y z1 := hS3_adj z1 hz1S3
    set q := extDeg G T3 z1
    have hz1_nbr : s - 1 - q ≤ (G.neighborFinset z1 ∩ (leafFinset T2).erase y).card := by
      have h1 := card_nbr_in_leaves_erase hT2 hyL2 hz1T2 hyz1
      have h2 := expandLeaf_extDeg_eq T2 y hy2v S3 hS3_disj hS3_adj z1
      have h0 : (G.neighborFinset z1 ∩ S3).card = 0 := by
        rw [hS3eq, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro a ha; obtain ⟨ha1, ha2⟩ := Finset.mem_inter.mp ha
        rw [Finset.mem_singleton] at ha2; subst ha2
        exact G.loopless.irrefl a ((G.mem_neighborFinset a a).mp ha1)
      have hdeg := hmin z1 hz1T
      change q + (G.neighborFinset z1 ∩ S3).card = extDeg G T2 z1 at h2
      omega
    have hsum_z1 : s - 1 - q ≤ ∑ x ∈ S3, (G.neighborFinset x ∩ (leafFinset T2).erase y).card := by
      rw [hS3eq, Finset.sum_singleton]; exact hz1_nbr
    have hstep3 := expandLeaf_phi2_step_erase hT2 hyL2 hS3_ne W.hb1 W.hb2 (al := W.al)
      (g1 := s - 1 - q) (g2 := s - 1 - q) (Or.inr ⟨hall_T2_er1, hsum_z1⟩) (Or.inr ⟨hall_T2_er2, hsum_z1⟩)
    change phi3 G W.al W.b1 W.b2 0 T3 + newLeafBonus G W.b1 W.b2 0 T3 S3 ≤ _ at hstep3
    have hr_eq : r = 1 := hr1
    rw [hr_eq] at hstep2
    have hs2_eq : s - 1 - 1 = s - 2 := by omega
    rw [hs2_eq] at hstep2
    rw [hr1] at hstep3 hcancel2
    have hm1_3 : 1 - min 1 1 = 0 := rfl
    have hm2_3 : 2 - min 1 2 = 1 := rfl
    rw [hm1_3, hm2_3] at hstep3 hcancel2
    by_cases hq2 : 2 ≤ q
    · -- Chain `T3 → T4` at `z1`!
      have hz1L3 : z1 ∈ leafFinset T3 := by rw [hleaf3]; exact Finset.mem_union_right _ hz1S3
      set S4 := G.neighborFinset z1 \ T3.verts.toFinset
      have hS4_card : S4.card = q := rfl
      have hS4_ne : S4.Nonempty := Finset.card_pos.mp (by omega)
      have hz1v3 : z1 ∈ T3.verts := Set.mem_toFinset.mp (leafFinset_subset_verts T3 hz1L3)
      have hS4_adj : ∀ a ∈ S4, G.Adj z1 a := fun a ha => (G.mem_neighborFinset z1 a).mp (Finset.mem_sdiff.mp ha).1
      have hS4_disj : ∀ a ∈ S4, a ∉ T3.verts := fun a ha haT => (Finset.mem_sdiff.mp ha).2 (Set.mem_toFinset.mpr haT)
      set T4 := addStarSub T3 z1 hz1v3 S4 hS4_adj
      have hnn3 := newLeafBonus_nonneg W.hb1 W.hb2 (le_refl (0 : ℚ)) T3 S3
      have hstep4 := expandLeaf_phi2_step_erase hT3 hz1L3 hS4_ne W.hb1 W.hb2 (al := W.al)
        (g1 := 0) (g2 := 0) (Or.inl rfl) (Or.inl rfl)
      change phi3 G W.al W.b1 W.b2 0 T4 + newLeafBonus G W.b1 W.b2 0 T4 S4 ≤ _ at hstep4
      have hbi := newLeafBonus_if_le W.hb1 W.hb2 (le_refl (0 : ℚ)) T4 S4 hq2
      simp only [mul_zero, add_zero] at hbi
      have hm1_4 : 1 - min S4.card 1 = 0 := by omega
      have hm2_4 : 2 - min S4.card 2 = 0 := by omega
      rw [hm1_4, hm2_4, hS4_card] at hstep4
      have hhr := W.hr3b1_ch q hq2
      refine ⟨T4, (expandLeaf_isGoodTree hT3 hz1L3 hS4_ne).1, fun _ h => Or.inl (Or.inl (Or.inl (Or.inl h))),
        lt_trans (lt_trans (lt_trans (expandLeaf_card_lt T u hu S1 hS1_ne hS1_disj hS1_adj)
          (expandLeaf_card_lt T1 w hw1 S2 hS2_ne hS2_disj hS2_adj))
          (expandLeaf_card_lt T2 y hy2v S3 hS3_ne hS3_disj hS3_adj))
          (expandLeaf_card_lt T3 z1 hz1v3 S4 hS4_ne hS4_disj hS4_adj), ?_⟩
      push_cast at hstep1 hstep2 hstep3 hstep4 hcancel1 hcancel2 hhr
      linarith [hstep1, hstep2, hstep3, hstep4, hcancel1, hcancel2, hnn3, hbi, hhr]
    · -- Stop at `T3`: `q ≤ 1`!
      have hq1 : q ≤ 1 := by omega
      have hnlb3 : newLeafBonus G W.b1 W.b2 0 T3 S3 =
          W.b1 * ((1 - q : ℕ) : ℚ) + W.b2 * ((2 - q : ℕ) : ℚ) := by
        unfold newLeafBonus
        rw [hS3eq, Finset.sum_singleton, Finset.sum_singleton]
        have m1 : min q 1 = q := min_eq_left hq1
        have m2 : min q 2 = q := min_eq_left (by omega)
        change W.b1 * ((1 - min q 1 : ℕ) : ℚ) + W.b2 * ((2 - min q 2 : ℕ) : ℚ) + 0 * _ = _
        rw [m1, m2, zero_mul, add_zero]
      rw [hnlb3] at hstep3
      refine ⟨T3, hT3, fun _ h => Or.inl (Or.inl (Or.inl h)),
        lt_trans (lt_trans (expandLeaf_card_lt T u hu S1 hS1_ne hS1_disj hS1_adj)
          (expandLeaf_card_lt T1 w hw1 S2 hS2_ne hS2_disj hS2_adj))
          (expandLeaf_card_lt T2 y hy2v S3 hS3_ne hS3_disj hS3_adj), ?_⟩
      by_cases huniv : T3.verts.toFinset = Finset.univ
      · rw [if_pos huniv]
        have hq0 : q = 0 := by
          dsimp [q, extDeg]; rw [huniv, Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ _), Finset.card_empty]
        rw [hq0] at hstep3
        have hsp := W.hr3b1_span
        have heq_3s5 : ((s - 2 : ℕ) : ℚ) + ((s - 2 : ℕ) : ℚ) + ((s - 1 - 0 : ℕ) : ℚ) =
            ((3 * s - 5 : ℕ) : ℚ) := by
          have : (s - 2) + (s - 2) + (s - 1 - 0) = 3 * s - 5 := by omega
          exact_mod_cast this
        have h1_6 : ((3 * s - 5 : ℕ) : ℚ) = ((3 * s - 6 : ℕ) : ℚ) + 1 := by
          have : 3 * s - 5 = (3 * s - 6) + 1 := by omega
          exact_mod_cast this
        have h1_8 : ((3 * s - 5 : ℕ) : ℚ) = ((3 * s - 8 : ℕ) : ℚ) + 3 := by
          have : 3 * s - 5 = (3 * s - 8) + 3 := by omega
          exact_mod_cast this
        have hb1_eq : W.b1 * ((s - 2 : ℕ) : ℚ) + W.b1 * ((s - 2 : ℕ) : ℚ) + W.b1 * ((s - 1 - 0 : ℕ) : ℚ) =
            W.b1 * (((3 * s - 6 : ℕ) : ℚ) + 1) := by linear_combination W.b1 * (heq_3s5.trans h1_6)
        have hb2_eq : W.b2 * ((s - 2 : ℕ) : ℚ) + W.b2 * ((s - 2 : ℕ) : ℚ) + W.b2 * ((s - 1 - 0 : ℕ) : ℚ) =
            W.b2 * (((3 * s - 8 : ℕ) : ℚ) + 3) := by linear_combination W.b2 * (heq_3s5.trans h1_8)
        push_cast at hstep1 hstep2 hstep3 hcancel1 hcancel2 hsp
        linarith
      · rw [if_neg huniv, add_zero]
        have hhr := W.hr3b1_st q hq1
        push_cast at hstep1 hstep2 hstep3 hcancel1 hcancel2 hhr
        linarith

/-- Combined 2-tier greedy step (0 sorry). -/
private theorem deadLeaf2_step {G : SimpleGraph V} [DecidableRel G.Adj]
    {s : ℕ} (hs5 : 5 ≤ s) {T : Subgraph G} (hmin : ∀ v : V, v ∉ T.verts → s ≤ G.degree v)
    (W : DL2Weights s) (hT : IsGoodTree G T)
    (hmove : (∃ u ∈ leafFinset T, 2 ≤ extDeg G T u) ∨
      (∃ u ∈ leafFinset T, ∃ w : V, G.Adj u w ∧ w ∉ T.verts ∧ 2 ≤ extDeg G T w) ∨
      (∃ u ∈ leafFinset T, ∃ w y : V, G.Adj u w ∧ w ∉ T.verts ∧ G.Adj w y ∧ y ∉ T.verts ∧
        2 ≤ (G.neighborFinset y \ T.verts.toFinset).card)) :
    ∃ T' : Subgraph G, IsGoodTree G T' ∧ T.verts ⊆ T'.verts ∧ T.verts.toFinset.card < T'.verts.toFinset.card ∧
      phi3 G W.al W.b1 W.b2 0 T' +
        (if T'.verts.toFinset = Finset.univ then 2 * (W.b1 + 2 * W.b2) else 0) ≤
        phi3 G W.al W.b1 W.b2 0 T := by
  by_cases h1 : ∃ u ∈ leafFinset T, 3 ≤ extDeg G T u
  · obtain ⟨u, hu, h3⟩ := h1; exact deadLeaf2_move1 W hT hu h3
  · push Not at h1
    have hall_le2 : ∀ v ∈ leafFinset T, extDeg G T v ≤ 2 := fun v hv => Nat.lt_succ_iff.mp (h1 v hv)
    by_cases h2 : ∃ u ∈ leafFinset T, 2 ≤ extDeg G T u
    · obtain ⟨u, hu, h2u⟩ := h2
      have h2eq : extDeg G T u = 2 := le_antisymm (hall_le2 u hu) h2u
      exact deadLeaf2_move2 hmin W hT hall_le2 hu h2eq
    · push Not at h2
      have hall_le1 : ∀ v ∈ leafFinset T, extDeg G T v ≤ 1 := fun v hv => Nat.lt_succ_iff.mp (h2 v hv)
      by_cases h3a : ∃ u ∈ leafFinset T, ∃ w : V, G.Adj u w ∧ w ∉ T.verts ∧ 2 ≤ extDeg G T w
      · obtain ⟨u, hu, w, huw, hwT, hw2⟩ := h3a
        exact deadLeaf2_move3a hmin W hT hall_le1 hu huw hwT hw2
      · push Not at h3a
        rcases hmove with ⟨u, hu, h2u⟩ | ⟨u, hu, w, huw, hwT, hw2⟩ | ⟨u, hu, w, y, huw, hwT, hwy, hyT, hy2⟩
        · exact absurd h2u (not_le.mpr (h2 u hu))
        · exact absurd hw2 (not_le.mpr (h3a u hu w huw hwT))
        · have hw_le1 : extDeg G T w ≤ 1 := Nat.lt_succ_iff.mp (h3a u hu w huw hwT)
          exact deadLeaf2_move3b hs5 hmin W hT hall_le1 hu huw hwT hw_le1 hwy hyT hy2

/-! ### Section 3: Terminal Bound & Master 2-Tier Theorem (`s ≥ 5`) -/

/-- Helper: path tail outside `T.verts`. -/
private lemma exists_outside_tail2 {G : SimpleGraph V} {T : Subgraph G} :
    ∀ (n : ℕ) {a b : V} (p : G.Walk a b), p.length = n → p.IsPath → a ∈ T.verts → b ∉ T.verts →
      ∃ u : V, u ∈ T.verts ∧ ∃ q : G.Walk u b, q.IsPath ∧
        (∀ z ∈ q.support.tail, z ∉ T.verts) ∧ 1 ≤ q.length := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b p hlen hp ha hb
    cases p with
    | nil => exact False.elim (hb ha)
    | @cons _ d _ hadj rest =>
      by_cases hall : ∀ z ∈ rest.support, z ∉ T.verts
      · exact ⟨a, ha, SimpleGraph.Walk.cons hadj rest, hp, by simpa using hall, by simp⟩
      · push Not at hall
        obtain ⟨z, hz_mem, hzT⟩ := hall
        let r := rest.dropUntil z hz_mem
        have hr_path : r.IsPath := hp.of_cons.dropUntil hz_mem
        have hr_len : r.length < n := by
          have h1 : r.length ≤ rest.length := SimpleGraph.Walk.length_dropUntil_le_length rest hz_mem
          simp only [SimpleGraph.Walk.length_cons] at hlen; omega
        exact ih r.length hr_len r rfl hr_path hzT hb

/-- Terminal bound for 2-tier dead-leaf trees (`s ≥ 5`, arbitrary root degree `d₀ ≥ s`). -/
private lemma deadLeaf2_terminal {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {s d₀ : ℕ} (hs5 : 5 ≤ s) {T : Subgraph G}
    (hmin : ∀ v : V, v ∉ T.verts → s ≤ G.degree v)
    (W : DL2Weights s) (hT : IsGoodTree G T)
    (hphi : phi3 G W.al W.b1 W.b2 0 T +
      (if T.verts.toFinset = Finset.univ then 2 * (W.b1 + 2 * W.b2) else 0) ≤
      1 - W.al * (d₀ : ℚ))
    (hL_le : (leafFinset T).card ≤ 2 * s - 1)
    (hno12 : ∀ u ∈ leafFinset T, extDeg G T u ≤ 1)
    (hno3a : ∀ u ∈ leafFinset T, ∀ w : V, G.Adj u w → w ∉ T.verts → extDeg G T w ≤ 1)
    (hno3b : ∀ u ∈ leafFinset T, ∀ w y : V, G.Adj u w → w ∉ T.verts → G.Adj w y → y ∉ T.verts →
      (G.neighborFinset y \ T.verts.toFinset).card ≤ 1) :
    (Fintype.card V : ℚ) ≤ nv2Bound s d₀ W := by
  set U := Finset.univ \ T.verts.toFinset
  have hU_add : U.card + T.verts.toFinset.card = Fintype.card V := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T.verts.toFinset)
    simpa [U] using this
  have hIL : (intFinset T).card + (leafFinset T).card = T.verts.toFinset.card := card_int_add_leaf T
  have hT_ne : T.verts.toFinset.Nonempty := Finset.card_pos.mp (by have := hT.card_ge2; omega)
  obtain ⟨v₀, hv₀_mem⟩ := hT_ne
  have hv₀T : v₀ ∈ T.verts := Set.mem_toFinset.mp hv₀_mem
  have hU_ext_le1 : ∀ x ∈ U, extDeg G T x ≤ 1 := by
    intro x hxU
    have hxT : x ∉ T.verts := fun h => (Finset.mem_sdiff.mp hxU).2 (Set.mem_toFinset.mpr h)
    obtain ⟨walk⟩ := hG v₀ x
    let p := walk.toPath
    obtain ⟨u, huT, q, hq_path, hq_out, hq_len⟩ :=
      exists_outside_tail2 p.val.length p.val rfl p.property hv₀T hxT
    cases q with
    | nil => simp at hq_len
    | @cons _ w _ huw r1 =>
      have hwT : w ∉ T.verts := hq_out w (by simp)
      have huL : u ∈ leafFinset T := mem_leaf_of_adj_out hT huT hwT huw
      cases r1 with
      | nil => exact hno3a u huL x huw hwT
      | @cons _ y _ hwy r2 =>
        have hyT : y ∉ T.verts := hq_out y (by simp)
        cases r2 with
        | nil => exact hno3b u huL w x huw hwT hwy hyT
        | @cons _ z _ hyz r3 =>
          have hzT : z ∉ T.verts := hq_out z (by simp)
          have hwz : w ≠ z := by
            have hnodup := hq_path.support_nodup
            simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hnodup
            intro heq
            exact hnodup.2.1.2 (heq ▸ SimpleGraph.Walk.start_mem_support r3)
          have hw_in : w ∈ G.neighborFinset y \ T.verts.toFinset :=
            Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset y w).mpr hwy.symm, fun h => hwT (Set.mem_toFinset.mp h)⟩
          have hz_in : z ∈ G.neighborFinset y \ T.verts.toFinset :=
            Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset y z).mpr hyz, fun h => hzT (Set.mem_toFinset.mp h)⟩
          have hge2 : 1 < (G.neighborFinset y \ T.verts.toFinset).card :=
            Finset.one_lt_card.mpr ⟨w, hw_in, z, hz_in, hwz⟩
          have hle1 := hno3b u huL w y huw hwT hwy hyT
          omega
  set E := ∑ v ∈ leafFinset T, extDeg G T v
  have hE_eq : E = ∑ x ∈ U, (G.neighborFinset x ∩ leafFinset T).card := by
    have h1 : ∀ v, extDeg G T v = ∑ x ∈ U, if G.Adj v x then 1 else 0 := by
      intro v; unfold extDeg; rw [Finset.sum_boole, Nat.cast_id]
      congr 1; ext x; simp [U, SimpleGraph.mem_neighborFinset, and_comm]
    have h2 : ∀ x, (G.neighborFinset x ∩ leafFinset T).card = ∑ v ∈ leafFinset T, if G.Adj v x then 1 else 0 := by
      intro x; rw [Finset.sum_boole, Nat.cast_id]
      congr 1; ext v; simp [SimpleGraph.mem_neighborFinset, adj_comm, and_comm]
    simp_rw [E, h1, h2]; exact Finset.sum_comm
  have hE_le_L : E ≤ (leafFinset T).card := by
    calc E ≤ ∑ _v ∈ leafFinset T, 1 := Finset.sum_le_sum fun v hv => hno12 v hv
      _ = (leafFinset T).card := by simp
  have hx_nbr_ge : ∀ x ∈ U, s - extDeg G T x ≤ (G.neighborFinset x ∩ leafFinset T).card := fun x hxU => by
    have hxT : x ∉ T.verts := fun h => (Finset.mem_sdiff.mp hxU).2 (Set.mem_toFinset.mpr h)
    have hsub : G.neighborFinset x ⊆ (G.neighborFinset x ∩ leafFinset T) ∪ (G.neighborFinset x \ T.verts.toFinset) := by
      intro v hv
      rw [Finset.mem_union]
      by_cases hvT : v ∈ T.verts
      · exact Or.inl (Finset.mem_inter.mpr ⟨hv, mem_leaf_of_adj_out hT hvT hxT ((G.mem_neighborFinset x v).mp hv).symm⟩)
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨hv, fun h => hvT (Set.mem_toFinset.mp h)⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [G.card_neighborFinset_eq_degree] at hle
    have hdeg := hmin x hxT
    change G.degree x ≤ (G.neighborFinset x ∩ leafFinset T).card + extDeg G T x at hle
    omega
  have hE_ge_U : U.card * (s - 1) ≤ E := by
    rw [hE_eq]
    calc U.card * (s - 1) = ∑ _x ∈ U, (s - 1) := by simp
      _ ≤ ∑ x ∈ U, (G.neighborFinset x ∩ leafFinset T).card := Finset.sum_le_sum fun x hx => by
        have h1 := hx_nbr_ge x hx; have h2 := hU_ext_le1 x hx; omega
  have hU_le2 : U.card ≤ 2 := by
    have h1 : U.card * (s - 1) ≤ 2 * s - 1 := hE_ge_U.trans (hE_le_L.trans hL_le)
    by_contra hgt; push Not at hgt
    have h3 : 3 * (s - 1) ≤ U.card * (s - 1) := Nat.mul_le_mul_right (s - 1) hgt
    omega
  have hS1_eq : tierS G T 1 + E = (leafFinset T).card := by
    unfold tierS; rw [← Finset.sum_add_distrib]
    calc ∑ v ∈ leafFinset T, (1 - min (extDeg G T v) 1 + extDeg G T v)
        = ∑ _v ∈ leafFinset T, 1 := Finset.sum_congr rfl fun v hv => by have := hno12 v hv; omega
      _ = (leafFinset T).card := by simp
  have hS2_eq : tierS G T 2 + E = 2 * (leafFinset T).card := by
    unfold tierS; rw [← Finset.sum_add_distrib]
    calc ∑ v ∈ leafFinset T, (2 - min (extDeg G T v) 2 + extDeg G T v)
        = ∑ _v ∈ leafFinset T, 2 := Finset.sum_congr rfl fun v hv => by have := hno12 v hv; omega
      _ = 2 * (leafFinset T).card := by simp [mul_comm]
  unfold phi3 at hphi
  simp only [zero_mul, sub_zero] at hphi
  have hL_q : ((leafFinset T).card : ℚ) ≤ 2 * (s : ℚ) - 1 := by
    have : ((leafFinset T).card : ℚ) ≤ ((2 * s - 1 : ℕ) : ℚ) := Nat.cast_le.mpr hL_le
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * s)] at this; push_cast at this; exact this
  have hV_eq : (Fintype.card V : ℚ) = (U.card : ℚ) + (intFinset T).card + (leafFinset T).card := by
    have : Fintype.card V = U.card + (intFinset T).card + (leafFinset T).card := by omega
    exact_mod_cast this
  have hS1_q : (tierS G T 1 : ℚ) = ((leafFinset T).card : ℚ) - (E : ℚ) := by
    have : (tierS G T 1 : ℚ) + (E : ℚ) = ((leafFinset T).card : ℚ) := by exact_mod_cast hS1_eq
    linarith
  have hS2_q : (tierS G T 2 : ℚ) = 2 * ((leafFinset T).card : ℚ) - (E : ℚ) := by
    have : (tierS G T 2 : ℚ) + (E : ℚ) = 2 * ((leafFinset T).card : ℚ) := by exact_mod_cast hS2_eq
    linarith
  unfold nv2Bound
  by_cases hU0 : U.card = 0
  · have huniv : T.verts.toFinset = Finset.univ := by
      have hsub := Finset.subset_univ T.verts.toFinset
      exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_univ]; omega)
    rw [if_pos huniv] at hphi
    have hE0 : (0 : ℚ) ≤ (E : ℚ) := Nat.cast_nonneg _
    have hU0q : (U.card : ℚ) = 0 := by exact_mod_cast hU0
    have h1 : (Fintype.card V : ℚ) ≤
        ((2 * (s : ℚ) - 1) + 1) + W.al * ((2 * (s : ℚ) - 1) - (d₀ : ℚ)) +
        (W.b1 + 2 * W.b2) * ((2 * (s : ℚ) - 1) - 2) := by
      nlinarith [W.hal, W.hb1, W.hb2]
    exact le_trans h1 (le_max_left _ _)
  · have hne : T.verts.toFinset ≠ Finset.univ := fun hu => by
      have : U = ∅ := by dsimp [U]; rw [hu, Finset.sdiff_self]
      exact hU0 (by rw [this, Finset.card_empty])
    rw [if_neg hne, add_zero] at hphi
    by_cases hU1 : U.card = 1
    · obtain ⟨x, hUx⟩ := Finset.card_eq_one.mp hU1
      have hxU : x ∈ U := by rw [hUx]; simp
      have hx_ext0 : extDeg G T x = 0 := by
        unfold extDeg
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro y hy
        have hyU : y ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, (Finset.mem_sdiff.mp hy).2⟩
        rw [hUx, Finset.mem_singleton] at hyU; subst hyU
        exact G.loopless.irrefl y ((G.mem_neighborFinset y y).mp (Finset.mem_sdiff.mp hy).1)
      have hEs : s ≤ E := by
        rw [hE_eq, hUx, Finset.sum_singleton]
        have := hx_nbr_ge x hxU; omega
      have hEsq : (s : ℚ) ≤ (E : ℚ) := by exact_mod_cast hEs
      have hU1q : (U.card : ℚ) = 1 := by exact_mod_cast hU1
      have h2 : (Fintype.card V : ℚ) ≤
          ((2 * (s : ℚ) - 1) + 2) + W.al * ((2 * (s : ℚ) - 1) - (d₀ : ℚ)) +
          W.b1 * ((2 * (s : ℚ) - 1) - (s : ℚ)) + W.b2 * (2 * (2 * (s : ℚ) - 1) - (s : ℚ)) := by
        nlinarith [W.hal, W.hb1, W.hb2]
      exact le_trans h2 (le_trans (le_max_left _ _) (le_max_right _ _))
    · have hU2 : U.card = 2 := by omega
      have hE2 : 2 * (s - 1) ≤ E := by rw [hU2] at hE_ge_U; exact hE_ge_U
      have hE2q : 2 * ((s : ℚ) - 1) ≤ (E : ℚ) := by
        have : ((2 * (s - 1) : ℕ) : ℚ) ≤ (E : ℚ) := Nat.cast_le.mpr hE2
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ s)] at this; push_cast at this; exact this
      have hU2q : (U.card : ℚ) = 2 := by exact_mod_cast hU2
      have h3 : (Fintype.card V : ℚ) ≤
          ((2 * (s : ℚ) - 1) + 3) + W.al * ((2 * (s : ℚ) - 1) - (d₀ : ℚ)) +
          W.b1 * ((2 * (s : ℚ) - 1) - 2 * ((s : ℚ) - 1)) +
          W.b2 * (2 * (2 * (s : ℚ) - 1) - 2 * ((s : ℚ) - 1)) := by
        nlinarith [W.hal, W.hb1, W.hb2]
      exact le_trans h3 (le_trans (le_max_right _ _) (le_max_right _ _))

/-- **2-Tier Dead-Leaf Rooted Master Theorem (`s ≥ 5`, root degree `≥ d₀ ≥ s`)** (0 sorry). -/
theorem deadLeaf2_ls_ge_two_s_of_root [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) {s d₀ : ℕ} (hs5 : 5 ≤ s) (hsd : s ≤ d₀) (v₀ : V) (hv₀ : d₀ ≤ G.degree v₀)
    (hmin_out : ∀ v : V, v ≠ v₀ → ¬ G.Adj v₀ v → s ≤ G.degree v)
    (W : DL2Weights s) (hcard : nv2Bound s d₀ W < (Fintype.card V : ℚ)) :
    (2 * s : ℝ) ≤ Ls G := by
  by_contra hlt; push Not at hlt
  have hleaf_lt : ∀ T : Subgraph G, IsTree T.coe → (leafFinset T).card ≤ 2 * s - 1 := by
    intro T hT
    have hle : ((leafFinset T).card : ℝ) ≤ Ls G := ls_ge_leaves_of_subtree G hG T hT
    have hlt' : ((leafFinset T).card : ℝ) < (2 * s : ℝ) := lt_of_le_of_lt hle hlt
    have hnat : (leafFinset T).card < 2 * s := by exact_mod_cast hlt'
    omega
  obtain ⟨T₀, hT₀, ⟨hv₀_in, hN₀_in⟩, _, hL₀, hphi₀⟩ :=
    initStar_isGoodTree (G := G) (v₀ := v₀) (by omega) W.hb1 W.hb2 (le_refl (0 : ℚ)) (al := W.al)
  have hT₀_ne_univ : T₀.verts.toFinset ≠ Finset.univ := by
    intro huniv
    have hV₀ : T₀.verts.toFinset.card = Fintype.card V := by rw [huniv, Finset.card_univ]
    have hIL₀ := card_int_add_leaf T₀
    have hL₀_le := hleaf_lt T₀ hT₀.isTree
    have hV₀_le : Fintype.card V ≤ 2 * s := by omega
    have hL_ge : (2 * (s : ℚ) - 1) + 1 ≤ nv2Bound s d₀ W := by
      unfold nv2Bound
      have h1 : (2 * (s : ℚ) - 1) - (d₀ : ℚ) ≥ 0 := by
        have : d₀ ≤ 2 * s - 1 := by omega
        have : (d₀ : ℚ) ≤ ((2 * s - 1 : ℕ) : ℚ) := Nat.cast_le.mpr this
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * s)] at this; push_cast at this; linarith
      have h2 : (0 : ℚ) ≤ W.al * ((2 * (s : ℚ) - 1) - (d₀ : ℚ)) := mul_nonneg W.hal h1
      have h3 : (0 : ℚ) ≤ (W.b1 + 2 * W.b2) * ((2 * (s : ℚ) - 1) - 2) := by
        have hs5q : (5 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs5
        nlinarith [W.hb1, W.hb2]
      exact le_trans (by linarith) (le_max_left _ _)
    have hV₀_q : (Fintype.card V : ℚ) ≤ 2 * (s : ℚ) := by exact_mod_cast hV₀_le
    linarith
  have hinv₀ : phi3 G W.al W.b1 W.b2 0 T₀ +
      (if T₀.verts.toFinset = Finset.univ then 2 * (W.b1 + 2 * W.b2) else 0) ≤
      1 - W.al * (d₀ : ℚ) := by
    rw [if_neg hT₀_ne_univ, add_zero]
    have hd_le : (d₀ : ℚ) ≤ (G.degree v₀ : ℚ) := by exact_mod_cast hv₀
    have hmul := mul_le_mul_of_nonneg_left hd_le W.hal
    linarith
  have hmin_of_sub : ∀ T : Subgraph G, T₀.verts ⊆ T.verts →
      ∀ v : V, v ∉ T.verts → s ≤ G.degree v := fun T hsub v hvT =>
    hmin_out v (fun heq => hvT (hsub (heq ▸ hv₀_in))) (fun hadj => hvT (hsub (hN₀_in v hadj)))
  have hrun : ∀ k : ℕ, ∀ T : Subgraph G, IsGoodTree G T → T₀.verts ⊆ T.verts →
      Fintype.card V - T.verts.toFinset.card ≤ k →
      phi3 G W.al W.b1 W.b2 0 T +
        (if T.verts.toFinset = Finset.univ then 2 * (W.b1 + 2 * W.b2) else 0) ≤
        1 - W.al * (d₀ : ℚ) →
      False := by
    intro k
    induction k with
    | zero =>
      intro T hT hsub hk hinv
      have huniv : T.verts.toFinset = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [Finset.card_univ]; omega)
      have hterm := deadLeaf2_terminal hG hs5 (hmin_of_sub T hsub) W hT hinv (hleaf_lt T hT.isTree)
        (fun u _ => by rw [extDeg, huniv, Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ _), Finset.card_empty]; omega)
        (fun _ _ w _ hw => False.elim (hw (Set.mem_toFinset.mp (huniv ▸ Finset.mem_univ w))))
        (fun _ _ w _ _ hw _ _ => False.elim (hw (Set.mem_toFinset.mp (huniv ▸ Finset.mem_univ w))))
      linarith
    | succ k ih =>
      intro T hT hsub hk hinv
      by_cases hmove : (∃ u ∈ leafFinset T, 2 ≤ extDeg G T u) ∨
        (∃ u ∈ leafFinset T, ∃ w : V, G.Adj u w ∧ w ∉ T.verts ∧ 2 ≤ extDeg G T w) ∨
        (∃ u ∈ leafFinset T, ∃ w y : V, G.Adj u w ∧ w ∉ T.verts ∧ G.Adj w y ∧ y ∉ T.verts ∧
          2 ≤ (G.neighborFinset y \ T.verts.toFinset).card)
      · obtain ⟨T', hT', hsub', hlt_card, hstep⟩ := deadLeaf2_step hs5 (hmin_of_sub T hsub) W hT hmove
        have hT_ne : T.verts.toFinset ≠ Finset.univ := by
          intro hu; have hle : T'.verts.toFinset.card ≤ Fintype.card V := Finset.card_le_univ _
          rw [hu, Finset.card_univ] at hlt_card; omega
        rw [if_neg hT_ne, add_zero] at hinv
        exact ih T' hT' (hsub.trans hsub') (by omega) (hstep.trans hinv)
      · push Not at hmove
        obtain ⟨hno12, hno3a, hno3b⟩ := hmove
        have hterm := deadLeaf2_terminal hG hs5 (hmin_of_sub T hsub) W hT hinv (hleaf_lt T hT.isTree)
          (fun u hu => Nat.lt_succ_iff.mp (hno12 u hu))
          (fun u hu w huw hw => Nat.lt_succ_iff.mp (hno3a u hu w huw hw))
          (fun u hu w y huw hw hwy hy => Nat.lt_succ_iff.mp (hno3b u hu w y huw hw hwy hy))
        linarith
  exact hrun (Fintype.card V) T₀ hT₀ (Set.Subset.refl _) (Nat.sub_le _ _) hinv₀

/-- `delZ` wrapper (`∀ v ≠ z, s ≤ deg v`): roots at any neighbor `v₀` of `z` (with `d₀ = s`). -/
theorem deadLeaf2_ls_ge_two_s_delZ [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) {s : ℕ} (hs5 : 5 ≤ s) (z : V) (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (W : DL2Weights s) (hcard : nv2Bound s s W < (Fintype.card V : ℚ)) :
    (2 * s : ℝ) ≤ Ls G := by
  obtain ⟨y, hyz⟩ := exists_ne z
  obtain ⟨p⟩ := hG z y
  have hex_adj : ∃ v₀ : V, G.Adj v₀ z := by
    cases p with
    | nil => exact absurd rfl hyz
    | @cons _ w _ hadj _ => exact ⟨w, hadj.symm⟩
  obtain ⟨v₀, hv₀z⟩ := hex_adj
  have hv₀_ne : v₀ ≠ z := fun h => G.loopless.irrefl z (h ▸ hv₀z)
  exact deadLeaf2_ls_ge_two_s_of_root G hG hs5 (le_refl s) v₀ (hrest v₀ hv₀_ne)
    (fun v _ hnot => hrest v (fun heq => hnot (heq ▸ hv₀z))) W hcard

/-! ### Section 4: Explicit Rational Weight Certificates & Unconditional `delZ` Closures (`s = 5..9`) -/

private def dl2Weights_s5 : DL2Weights 5 where
  al := 1; b1 := 2 / 5; b2 := 0
  hal := by norm_num
  hb1 := by norm_num
  hb2 := by norm_num
  hr1 := by norm_num
  hr2b := fun e2 he2 => by interval_cases e2 <;> norm_num
  hr2c := fun e1 e2 he1 he2 => by interval_cases e1 <;> interval_cases e2 <;> norm_num
  hr2c_span := by norm_num
  hr3a := fun r hr => by
    by_cases h5 : r ≤ 5
    · interval_cases r <;> norm_num
    · have : (6 : ℚ) ≤ (r : ℚ) := by exact_mod_cast (show 6 ≤ r by omega)
      have : (0 : ℚ) ≤ ((5 - 1 - r : ℕ) : ℚ) := Nat.cast_nonneg _
      linarith
  hr3a2_ch := fun q hq => by
    by_cases h4 : q ≤ 4
    · interval_cases q <;> norm_num
    · have : (5 : ℚ) ≤ (q : ℚ) := by exact_mod_cast (show 5 ≤ q by omega)
      have : (0 : ℚ) ≤ ((5 - 3 + (5 - 2 - q) : ℕ) : ℚ) := Nat.cast_nonneg _
      linarith
  hr3a2_st := fun q1 q2 hq1 hq2 => by interval_cases q1 <;> interval_cases q2 <;> norm_num
  hr3a2_span := by norm_num
  hr3b := fun r hr => by
    by_cases h5 : r ≤ 5
    · interval_cases r <;> norm_num
    · have : (6 : ℚ) ≤ (r : ℚ) := by exact_mod_cast (show 6 ≤ r by omega)
      have : (0 : ℚ) ≤ ((5 - 2 + (5 - 1 - r) : ℕ) : ℚ) := Nat.cast_nonneg _
      linarith
  hr3b1_ch := fun q hq => by
    by_cases h5 : q ≤ 5
    · interval_cases q <;> norm_num
    · have : (6 : ℚ) ≤ (q : ℚ) := by exact_mod_cast (show 6 ≤ q by omega)
      have : (0 : ℚ) ≤ ((2 * (5 - 2) + (5 - 1 - q) : ℕ) : ℚ) := Nat.cast_nonneg _
      linarith
  hr3b1_st := fun q hq => by interval_cases q <;> norm_num
  hr3b1_span := by norm_num

private def dl2Weights_s6 : DL2Weights 6 where
  al := 7 / 10; b1 := 4 / 15; b2 := 3 / 40
  hal := by norm_num
  hb1 := by norm_num
  hb2 := by norm_num
  hr1 := by norm_num
  hr2b := fun e2 he2 => by interval_cases e2 <;> norm_num
  hr2c := fun e1 e2 he1 he2 => by interval_cases e1 <;> interval_cases e2 <;> norm_num
  hr2c_span := by norm_num
  hr3a := fun r hr => by
    by_cases h6 : r ≤ 6
    · interval_cases r <;> norm_num
    · have : (7 : ℚ) ≤ (r : ℚ) := by exact_mod_cast (show 7 ≤ r by omega)
      have : (0 : ℚ) ≤ ((6 - 1 - r : ℕ) : ℚ) := Nat.cast_nonneg _
      linarith
  hr3a2_ch := fun q hq => by
    by_cases h5 : q ≤ 5
    · interval_cases q <;> norm_num
    · have : (6 : ℚ) ≤ (q : ℚ) := by exact_mod_cast (show 6 ≤ q by omega)
      have : (0 : ℚ) ≤ ((6 - 3 + (6 - 2 - q) : ℕ) : ℚ) := Nat.cast_nonneg _
      linarith
  hr3a2_st := fun q1 q2 hq1 hq2 => by interval_cases q1 <;> interval_cases q2 <;> norm_num
  hr3a2_span := by norm_num
  hr3b := fun r hr => by
    by_cases h6 : r ≤ 6
    · interval_cases r <;> norm_num
    · have : (7 : ℚ) ≤ (r : ℚ) := by exact_mod_cast (show 7 ≤ r by omega)
      have : (0 : ℚ) ≤ ((6 - 2 + (6 - 1 - r) : ℕ) : ℚ) := Nat.cast_nonneg _
      linarith
  hr3b1_ch := fun q hq => by
    by_cases h6 : q ≤ 6
    · interval_cases q <;> norm_num
    · have : (7 : ℚ) ≤ (q : ℚ) := by exact_mod_cast (show 7 ≤ q by omega)
      have : (0 : ℚ) ≤ ((2 * (6 - 2) + (6 - 1 - q) : ℕ) : ℚ) := Nat.cast_nonneg _
      linarith
  hr3b1_st := fun q hq => by interval_cases q <;> norm_num
  hr3b1_span := by norm_num

private def dl2Weights_s7 : DL2Weights 7 where
  al := 5 / 8; b1 := 5 / 24; b2 := 1 / 16
  hal := by norm_num
  hb1 := by norm_num
  hb2 := by norm_num
  hr1 := by norm_num
  hr2b := fun e2 he2 => by interval_cases e2 <;> norm_num
  hr2c := fun e1 e2 he1 he2 => by interval_cases e1 <;> interval_cases e2 <;> norm_num
  hr2c_span := by norm_num
  hr3a := fun r hr => by
    by_cases h7 : r ≤ 7
    · interval_cases r <;> norm_num
    · have : (8 : ℚ) ≤ (r : ℚ) := by exact_mod_cast (show 8 ≤ r by omega)
      have : (0 : ℚ) ≤ ((7 - 1 - r : ℕ) : ℚ) := Nat.cast_nonneg _
      linarith
  hr3a2_ch := fun q hq => by
    by_cases h6 : q ≤ 6
    · interval_cases q <;> norm_num
    · have : (7 : ℚ) ≤ (q : ℚ) := by exact_mod_cast (show 7 ≤ q by omega)
      have : (0 : ℚ) ≤ ((7 - 3 + (7 - 2 - q) : ℕ) : ℚ) := Nat.cast_nonneg _
      linarith
  hr3a2_st := fun q1 q2 hq1 hq2 => by interval_cases q1 <;> interval_cases q2 <;> norm_num
  hr3a2_span := by norm_num
  hr3b := fun r hr => by
    by_cases h7 : r ≤ 7
    · interval_cases r <;> norm_num
    · have : (8 : ℚ) ≤ (r : ℚ) := by exact_mod_cast (show 8 ≤ r by omega)
      have : (0 : ℚ) ≤ ((7 - 2 + (7 - 1 - r) : ℕ) : ℚ) := Nat.cast_nonneg _
      linarith
  hr3b1_ch := fun q hq => by
    by_cases h7 : q ≤ 7
    · interval_cases q <;> norm_num
    · have : (8 : ℚ) ≤ (q : ℚ) := by exact_mod_cast (show 8 ≤ q by omega)
      have : (0 : ℚ) ≤ ((2 * (7 - 2) + (7 - 1 - q) : ℕ) : ℚ) := Nat.cast_nonneg _
      linarith
  hr3b1_st := fun q hq => by interval_cases q <;> norm_num
  hr3b1_span := by norm_num

private def dl2Weights_s8 : DL2Weights 8 where
  al := 7 / 12; b1 := 7 / 40; b2 := 1 / 18
  hal := by norm_num
  hb1 := by norm_num
  hb2 := by norm_num
  hr1 := by norm_num
  hr2b := fun e2 he2 => by interval_cases e2 <;> norm_num
  hr2c := fun e1 e2 he1 he2 => by interval_cases e1 <;> interval_cases e2 <;> norm_num
  hr2c_span := by norm_num
  hr3a := fun r hr => by
    by_cases h8 : r ≤ 8
    · interval_cases r <;> norm_num
    · have : (9 : ℚ) ≤ (r : ℚ) := by exact_mod_cast (show 9 ≤ r by omega)
      have : (0 : ℚ) ≤ ((8 - 1 - r : ℕ) : ℚ) := Nat.cast_nonneg _
      linarith
  hr3a2_ch := fun q hq => by
    by_cases h7 : q ≤ 7
    · interval_cases q <;> norm_num
    · have : (8 : ℚ) ≤ (q : ℚ) := by exact_mod_cast (show 8 ≤ q by omega)
      have : (0 : ℚ) ≤ ((8 - 3 + (8 - 2 - q) : ℕ) : ℚ) := Nat.cast_nonneg _
      linarith
  hr3a2_st := fun q1 q2 hq1 hq2 => by interval_cases q1 <;> interval_cases q2 <;> norm_num
  hr3a2_span := by norm_num
  hr3b := fun r hr => by
    by_cases h8 : r ≤ 8
    · interval_cases r <;> norm_num
    · have : (9 : ℚ) ≤ (r : ℚ) := by exact_mod_cast (show 9 ≤ r by omega)
      have : (0 : ℚ) ≤ ((8 - 2 + (8 - 1 - r) : ℕ) : ℚ) := Nat.cast_nonneg _
      linarith
  hr3b1_ch := fun q hq => by
    by_cases h8 : q ≤ 8
    · interval_cases q <;> norm_num
    · have : (9 : ℚ) ≤ (q : ℚ) := by exact_mod_cast (show 9 ≤ q by omega)
      have : (0 : ℚ) ≤ ((2 * (8 - 2) + (8 - 1 - q) : ℕ) : ℚ) := Nat.cast_nonneg _
      linarith
  hr3b1_st := fun q hq => by interval_cases q <;> norm_num
  hr3b1_span := by norm_num

private def dl2Weights_s9 : DL2Weights 9 where
  al := 13 / 24; b1 := 7 / 48; b2 := 3 / 64
  hal := by norm_num
  hb1 := by norm_num
  hb2 := by norm_num
  hr1 := by norm_num
  hr2b := fun e2 he2 => by interval_cases e2 <;> norm_num
  hr2c := fun e1 e2 he1 he2 => by interval_cases e1 <;> interval_cases e2 <;> norm_num
  hr2c_span := by norm_num
  hr3a := fun r hr => by
    by_cases h9 : r ≤ 9
    · interval_cases r <;> norm_num
    · have : (10 : ℚ) ≤ (r : ℚ) := by exact_mod_cast (show 10 ≤ r by omega)
      have : (0 : ℚ) ≤ ((9 - 1 - r : ℕ) : ℚ) := Nat.cast_nonneg _
      linarith
  hr3a2_ch := fun q hq => by
    by_cases h8 : q ≤ 8
    · interval_cases q <;> norm_num
    · have : (9 : ℚ) ≤ (q : ℚ) := by exact_mod_cast (show 9 ≤ q by omega)
      have : (0 : ℚ) ≤ ((9 - 3 + (9 - 2 - q) : ℕ) : ℚ) := Nat.cast_nonneg _
      linarith
  hr3a2_st := fun q1 q2 hq1 hq2 => by interval_cases q1 <;> interval_cases q2 <;> norm_num
  hr3a2_span := by norm_num
  hr3b := fun r hr => by
    by_cases h9 : r ≤ 9
    · interval_cases r <;> norm_num
    · have : (10 : ℚ) ≤ (r : ℚ) := by exact_mod_cast (show 10 ≤ r by omega)
      have : (0 : ℚ) ≤ ((9 - 2 + (9 - 1 - r) : ℕ) : ℚ) := Nat.cast_nonneg _
      linarith
  hr3b1_ch := fun q hq => by
    by_cases h9 : q ≤ 9
    · interval_cases q <;> norm_num
    · have : (10 : ℚ) ≤ (q : ℚ) := by exact_mod_cast (show 10 ≤ q by omega)
      have : (0 : ℚ) ≤ ((2 * (9 - 2) + (9 - 1 - q) : ℕ) : ℚ) := Nat.cast_nonneg _
      linarith
  hr3b1_st := fun q hq => by interval_cases q <;> norm_num
  hr3b1_span := by norm_num

/-- **Unconditional `s = 5, n ≥ 17` (`delZ`)**: `10 ≤ Ls G` (0 sorry, NO `1`-tough needed!). -/
theorem deadLeaf2_ls_ge_10_delZ_17 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v)
    (hcard : 17 ≤ Fintype.card V) : (10 : ℝ) ≤ Ls G := by
  have h := deadLeaf2_ls_ge_two_s_delZ G hG (s := 5) (by omega) z hrest dl2Weights_s5 (by
    have hq : (17 : ℚ) ≤ (Fintype.card V : ℚ) := by exact_mod_cast hcard
    have hb : nv2Bound 5 5 dl2Weights_s5 < 17 := by norm_num [nv2Bound, dl2Weights_s5]
    linarith)
  norm_num at h; exact h

/-- **Unconditional `s = 5, n ≥ 16, ∃ v₀ ~ z, 6 ≤ deg v₀`**: `10 ≤ Ls G` (0 sorry). -/
theorem deadLeaf2_ls_ge_10_delZ_deg6_16 [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (z v₀ : V) (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v)
    (hv₀z : G.Adj v₀ z) (hd6 : 6 ≤ G.degree v₀) (hcard : 16 ≤ Fintype.card V) :
    (10 : ℝ) ≤ Ls G := by
  have h := deadLeaf2_ls_ge_two_s_of_root G hG (s := 5) (d₀ := 6) (by omega) (by omega) v₀ hd6
    (fun v _ hnot => hrest v (fun heq => hnot (heq ▸ hv₀z))) dl2Weights_s5 (by
      have hq : (16 : ℚ) ≤ (Fintype.card V : ℚ) := by exact_mod_cast hcard
      have hb : nv2Bound 5 6 dl2Weights_s5 < 16 := by norm_num [nv2Bound, dl2Weights_s5]
      linarith)
  norm_num at h; exact h

/-- **Unconditional `s = 6, n ≥ 20` (`delZ`)**: `12 ≤ Ls G` (0 sorry, NO `1`-tough needed!). -/
theorem deadLeaf2_ls_ge_12_delZ_20 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 6 ≤ G.degree v)
    (hcard : 20 ≤ Fintype.card V) : (12 : ℝ) ≤ Ls G := by
  have h := deadLeaf2_ls_ge_two_s_delZ G hG (s := 6) (by omega) z hrest dl2Weights_s6 (by
    have hq : (20 : ℚ) ≤ (Fintype.card V : ℚ) := by exact_mod_cast hcard
    have hb : nv2Bound 6 6 dl2Weights_s6 < 20 := by norm_num [nv2Bound, dl2Weights_s6]
    linarith)
  norm_num at h; exact h

/-- **Unconditional `s = 6, n ≥ 19, ∃ v₀ ~ z, 7 ≤ deg v₀`**: `12 ≤ Ls G` (0 sorry). -/
theorem deadLeaf2_ls_ge_12_delZ_deg7_19 [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (z v₀ : V) (hrest : ∀ v : V, v ≠ z → 6 ≤ G.degree v)
    (hv₀z : G.Adj v₀ z) (hd7 : 7 ≤ G.degree v₀) (hcard : 19 ≤ Fintype.card V) :
    (12 : ℝ) ≤ Ls G := by
  have h := deadLeaf2_ls_ge_two_s_of_root G hG (s := 6) (d₀ := 7) (by omega) (by omega) v₀ hd7
    (fun v _ hnot => hrest v (fun heq => hnot (heq ▸ hv₀z))) dl2Weights_s6 (by
      have hq : (19 : ℚ) ≤ (Fintype.card V : ℚ) := by exact_mod_cast hcard
      have hb : nv2Bound 6 7 dl2Weights_s6 < 19 := by norm_num [nv2Bound, dl2Weights_s6]
      linarith)
  norm_num at h; exact h

/-- **Unconditional `s = 7, n ≥ 22` (`delZ`)**: `14 ≤ Ls G` (0 sorry, NO `1`-tough needed!). -/
theorem deadLeaf2_ls_ge_14_delZ_22 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 7 ≤ G.degree v)
    (hcard : 22 ≤ Fintype.card V) : (14 : ℝ) ≤ Ls G := by
  have h := deadLeaf2_ls_ge_two_s_delZ G hG (s := 7) (by omega) z hrest dl2Weights_s7 (by
    have hq : (22 : ℚ) ≤ (Fintype.card V : ℚ) := by exact_mod_cast hcard
    have hb : nv2Bound 7 7 dl2Weights_s7 < 22 := by norm_num [nv2Bound, dl2Weights_s7]
    linarith)
  norm_num at h; exact h

/-- **Unconditional `s = 8, n ≥ 24` (`delZ`)**: `16 ≤ Ls G` (0 sorry — covers BOTH `n = 24` AND `n = 25`!!). -/
theorem deadLeaf2_ls_ge_16_delZ_24 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 8 ≤ G.degree v)
    (hcard : 24 ≤ Fintype.card V) : (16 : ℝ) ≤ Ls G := by
  have h := deadLeaf2_ls_ge_two_s_delZ G hG (s := 8) (by omega) z hrest dl2Weights_s8 (by
    have hq : (24 : ℚ) ≤ (Fintype.card V : ℚ) := by exact_mod_cast hcard
    have hb : nv2Bound 8 8 dl2Weights_s8 < 24 := by norm_num [nv2Bound, dl2Weights_s8]
    linarith)
  norm_num at h; exact h

/-- **Unconditional `s = 9, n ≥ 27` (`delZ`)**: `18 ≤ Ls G` (0 sorry — closes `n = 27` completely!!). -/
theorem deadLeaf2_ls_ge_18_delZ_27 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 9 ≤ G.degree v)
    (hcard : 27 ≤ Fintype.card V) : (18 : ℝ) ≤ Ls G := by
  have h := deadLeaf2_ls_ge_two_s_delZ G hG (s := 9) (by omega) z hrest dl2Weights_s9 (by
    have hq : (27 : ℚ) ≤ (Fintype.card V : ℚ) := by exact_mod_cast hcard
    have hb : nv2Bound 9 9 dl2Weights_s9 < 27 := by norm_num [nv2Bound, dl2Weights_s9]
    linarith)
  norm_num at h; exact h

#print axioms WOWII190.deadLeaf2_ls_ge_two_s_of_root
#print axioms WOWII190.deadLeaf2_ls_ge_10_delZ_17
#print axioms WOWII190.deadLeaf2_ls_ge_10_delZ_deg6_16
#print axioms WOWII190.deadLeaf2_ls_ge_12_delZ_20
#print axioms WOWII190.deadLeaf2_ls_ge_12_delZ_deg7_19
#print axioms WOWII190.deadLeaf2_ls_ge_14_delZ_22
#print axioms WOWII190.deadLeaf2_ls_ge_16_delZ_24
#print axioms WOWII190.deadLeaf2_ls_ge_18_delZ_27

end WOWII190
