import WOWII190.DeadLeafUnified

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## 3-Tier Dead-Leaf Potential Engine — Part 1 (`DeadLeaf3TierPart1.lean`, 0 sorry)
Core potential `phi3`, `IsGoodTree`, `DL3Weights`, `initStar_isGoodTree`, and the complete
5-priority greedy expansion step `deadLeaf3_step`. -/

noncomputable def intFinset {G : SimpleGraph V} (T : Subgraph G) : Finset V :=
  T.verts.toFinset \ leafFinset T

noncomputable def extDeg (G : SimpleGraph V) [DecidableRel G.Adj] (T : Subgraph G) (v : V) : ℕ :=
  (G.neighborFinset v \ T.verts.toFinset).card

noncomputable def tierS (G : SimpleGraph V) [DecidableRel G.Adj] (T : Subgraph G) (k : ℕ) : ℕ :=
  ∑ v ∈ leafFinset T, (k - min (extDeg G T v) k)

noncomputable def phi3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (al b1 b2 b3 : ℚ) (T : Subgraph G) : ℚ :=
  ((intFinset T).card : ℚ) - al * ((leafFinset T).card : ℚ)
    - b1 * (tierS G T 1 : ℚ) - b2 * (tierS G T 2 : ℚ) - b3 * (tierS G T 3 : ℚ)

noncomputable def newLeafBonus (G : SimpleGraph V) [DecidableRel G.Adj]
    (b1 b2 b3 : ℚ) (T' : Subgraph G) (S : Finset V) : ℚ :=
  b1 * (∑ w ∈ S, (1 - min (extDeg G T' w) 1) : ℕ)
    + b2 * (∑ w ∈ S, (2 - min (extDeg G T' w) 2) : ℕ)
    + b3 * (∑ w ∈ S, (3 - min (extDeg G T' w) 3) : ℕ)

structure IsGoodTree (G : SimpleGraph V) (T : Subgraph G) : Prop where
  isTree : IsTree T.coe
  card_ge2 : 2 ≤ T.verts.toFinset.card
  int_closed : ∀ x ∈ intFinset T, ∀ w : V, G.Adj x w → w ∈ T.verts

structure DL3Weights (s : ℕ) where
  al : ℚ
  b1 : ℚ
  b2 : ℚ
  b3 : ℚ
  hal : 0 ≤ al
  hb1 : 0 ≤ b1
  hb2 : 0 ≤ b2
  hb3 : 0 ≤ b3
  hr1 : (1 : ℚ) / 3 ≤ al
  hr2 : (1 : ℚ) ≤ 2 * al + 3 * ((s : ℚ) - 7) * b3
  hr3 : (1 : ℚ) ≤ al + 2 * ((s : ℚ) - 7) * b2 + (2 * ((s : ℚ) - 7) - 1) * b3
  hr4 : ∀ r : ℕ, 2 ≤ r → r ≤ 6 →
    (2 : ℚ) ≤ ((r : ℚ) - 1) * al + ((s : ℚ) - r - 1) * b1
      + ((s : ℚ) - r - 2) * b2 + ((s : ℚ) - r - 3) * b3
  hr4_7 : b3 ≤ b1
  hr4_8 : b2 + 2 * b3 ≤ al
  hr5_hi : (3 : ℚ) ≤ ((s : ℚ) - 2) * al + ((s : ℚ) - 2) * b1
    + ((s : ℚ) - 3) * b2 + ((s : ℚ) - 4) * b3
  hr5_lo : (3 : ℚ) + (b1 + 2 * b2 + 3 * b3) ≤ (2 * (s : ℚ) - 4) * b1
    + (2 * (s : ℚ) - 5) * b2 + (2 * (s : ℚ) - 6) * b3

omit [DecidableEq V] in
lemma leafFinset_subset_verts {G : SimpleGraph V} (T : Subgraph G) :
    leafFinset T ⊆ T.verts.toFinset :=
  Finset.filter_subset _ _

lemma card_int_add_leaf {G : SimpleGraph V} (T : Subgraph G) :
    (intFinset T).card + (leafFinset T).card = T.verts.toFinset.card :=
  Finset.card_sdiff_add_card_eq_card (leafFinset_subset_verts T)

lemma mem_leaf_of_adj_out {G : SimpleGraph V} {T : Subgraph G} (hT : IsGoodTree G T)
    {v w : V} (hv : v ∈ T.verts) (hw : w ∉ T.verts) (hvw : G.Adj v w) :
    v ∈ leafFinset T := by
  by_contra hnot
  exact hw (hT.int_closed v (Finset.mem_sdiff.mpr ⟨Set.mem_toFinset.mpr hv, hnot⟩) w hvw)

lemma expandLeaf_verts {G : SimpleGraph V} [DecidableRel G.Adj]
    (T : Subgraph G) (u : V) (hu : u ∈ T.verts)
    (S : Finset V) (hS_adj : ∀ w ∈ S, G.Adj u w) :
    (addStarSub T u hu S hS_adj).verts.toFinset = T.verts.toFinset ∪ S := by
  ext v; simp [addStarSub]

lemma expandLeaf_card_lt {G : SimpleGraph V} [DecidableRel G.Adj]
    (T : Subgraph G) (u : V) (hu : u ∈ T.verts) (S : Finset V)
    (hS_ne : S.Nonempty) (hS_disj : ∀ w ∈ S, w ∉ T.verts) (hS_adj : ∀ w ∈ S, G.Adj u w) :
    T.verts.toFinset.card < (addStarSub T u hu S hS_adj).verts.toFinset.card := by
  rw [expandLeaf_verts, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x hxT hxS =>
    hS_disj x hxS (Set.mem_toFinset.mp hxT))]
  have : 0 < S.card := Finset.card_pos.mpr hS_ne; omega

lemma expandLeaf_isGoodTree {G : SimpleGraph V} [DecidableRel G.Adj]
    {T : Subgraph G} (hT : IsGoodTree G T)
    {u : V} (huL : u ∈ leafFinset T)
    (hS_ne : (G.neighborFinset u \ T.verts.toFinset).Nonempty) :
    let S := G.neighborFinset u \ T.verts.toFinset
    have hu : u ∈ T.verts := Set.mem_toFinset.mp (leafFinset_subset_verts T huL)
    have hS_adj : ∀ w ∈ S, G.Adj u w := fun w hw =>
      (G.mem_neighborFinset u w).mp (Finset.mem_sdiff.mp hw).1
    let T' := addStarSub T u hu S hS_adj
    IsGoodTree G T' ∧
    leafFinset T' = (leafFinset T).erase u ∪ S ∧
    intFinset T' = insert u (intFinset T) ∧
    u ∉ intFinset T ∧
    Disjoint ((leafFinset T).erase u) S := by
  intro S hu hS_adj T'
  have hS_disj : ∀ w ∈ S, w ∉ T.verts := fun w hw hwT =>
    (Finset.mem_sdiff.mp hw).2 (Set.mem_toFinset.mpr hwT)
  have hu_deg : T.degree u = 1 := (Finset.mem_filter.mp huL).2
  have hT'_tree : IsTree T'.coe := isTree_addStarSub G T hT.isTree u hu S hS_disj hS_adj
  have hT'_verts : T'.verts.toFinset = T.verts.toFinset ∪ S := expandLeaf_verts T u hu S hS_adj
  have hcard_ge2 : 2 ≤ T'.verts.toFinset.card := by
    rw [hT'_verts]
    exact le_trans hT.card_ge2 (Finset.card_le_card Finset.subset_union_left)
  have hdisj_LS : Disjoint ((leafFinset T).erase u) S := by
    rw [Finset.disjoint_left]
    intro v hvL hvS
    exact hS_disj v hvS (Set.mem_toFinset.mp (leafFinset_subset_verts T (Finset.mem_of_mem_erase hvL)))
  have hleaf' : leafFinset T' = (leafFinset T).erase u ∪ S := by
    ext v
    simp only [leafFinset, Finset.mem_filter, Finset.mem_union, Finset.mem_erase, hT'_verts]
    constructor
    · rintro ⟨hv_in | hvS, hdeg⟩
      · left
        have hvT : v ∈ T.verts := Set.mem_toFinset.mp hv_in
        by_cases hvu : v = u
        · subst hvu
          rw [addStarSub_degree_center G T v hu S hS_disj hS_adj, hu_deg] at hdeg
          have : 0 < S.card := Finset.card_pos.mpr hS_ne; omega
        · rw [addStarSub_degree_other G T u hu S hS_disj hS_adj hvT hvu] at hdeg
          exact ⟨hvu, hv_in, hdeg⟩
      · exact Or.inr hvS
    · rintro (⟨hvu, hv_in, hdeg⟩ | hvS)
      · refine ⟨Or.inl hv_in, ?_⟩
        rw [addStarSub_degree_other G T u hu S hS_disj hS_adj (Set.mem_toFinset.mp hv_in) hvu]
        exact hdeg
      · exact ⟨Or.inr hvS, addStarSub_degree_new G T u hu S hS_disj hS_adj hvS⟩
  have hu_not_int : u ∉ intFinset T := fun h => (Finset.mem_sdiff.mp h).2 huL
  have hint' : intFinset T' = insert u (intFinset T) := by
    ext v
    simp only [intFinset, Finset.mem_sdiff, Finset.mem_insert, hT'_verts, hleaf',
      Finset.mem_union, Finset.mem_erase]
    by_cases hvu : v = u
    · subst hvu
      have hu_notS : v ∉ S := fun h => hS_disj v h hu
      simp [Set.mem_toFinset.mpr hu, huL, hu_notS]
    · by_cases hvS : v ∈ S
      · have hvT : v ∉ T.verts.toFinset := fun h => hS_disj v hvS (Set.mem_toFinset.mp h)
        simp [hvu, hvS, hvT]
      · simp [hvu, hvS]
  have hint_closed : ∀ x ∈ intFinset T', ∀ w : V, G.Adj x w → w ∈ T'.verts := by
    intro x hx w hxw
    rw [hint'] at hx
    rcases Finset.mem_insert.mp hx with rfl | hx_old
    · by_cases hwT : w ∈ T.verts
      · exact Or.inl hwT
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset x w).mpr hxw,
          fun h => hwT (Set.mem_toFinset.mp h)⟩)
    · exact Or.inl (hT.int_closed x hx_old w hxw)
  exact ⟨⟨hT'_tree, hcard_ge2, hint_closed⟩, hleaf', hint', hu_not_int, hdisj_LS⟩

lemma expandLeaf_extDeg_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (T : Subgraph G) (u : V) (hu : u ∈ T.verts)
    (S : Finset V) (hS_disj : ∀ w ∈ S, w ∉ T.verts) (hS_adj : ∀ w ∈ S, G.Adj u w)
    (v : V) :
    extDeg G (addStarSub T u hu S hS_adj) v + (G.neighborFinset v ∩ S).card = extDeg G T v := by
  let T' := addStarSub T u hu S hS_adj
  have hverts : T'.verts.toFinset = T.verts.toFinset ∪ S := expandLeaf_verts T u hu S hS_adj
  have hunion : (G.neighborFinset v \ T'.verts.toFinset) ∪ (G.neighborFinset v ∩ S) =
      G.neighborFinset v \ T.verts.toFinset := by
    ext w
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, hverts]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, fun h => h2 (Or.inl h)⟩
      · exact ⟨h1, fun h => hS_disj w h2 (Set.mem_toFinset.mp h)⟩
    · rintro ⟨h1, h2⟩
      by_cases hwS : w ∈ S
      · exact Or.inr ⟨h1, hwS⟩
      · exact Or.inl ⟨h1, by rintro (h | h); exact h2 h; exact hwS h⟩
  have hdisj : Disjoint (G.neighborFinset v \ T'.verts.toFinset) (G.neighborFinset v ∩ S) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    have hnot := (Finset.mem_sdiff.mp h1).2
    rw [hverts] at hnot
    exact hnot (Finset.mem_union_right _ (Finset.mem_inter.mp h2).2)
  change (G.neighborFinset v \ T'.verts.toFinset).card + (G.neighborFinset v ∩ S).card =
    (G.neighborFinset v \ T.verts.toFinset).card
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

lemma expandLeaf_tierS_basic {G : SimpleGraph V} [DecidableRel G.Adj]
    {T : Subgraph G} (hT : IsGoodTree G T)
    {u : V} (huL : u ∈ leafFinset T)
    (hS_ne : (G.neighborFinset u \ T.verts.toFinset).Nonempty) (k : ℕ) :
    let S := G.neighborFinset u \ T.verts.toFinset
    have hu : u ∈ T.verts := Set.mem_toFinset.mp (leafFinset_subset_verts T huL)
    have hS_adj : ∀ w ∈ S, G.Adj u w := fun w hw =>
      (G.mem_neighborFinset u w).mp (Finset.mem_sdiff.mp hw).1
    let T' := addStarSub T u hu S hS_adj
    tierS G T k + ∑ w ∈ S, (k - min (extDeg G T' w) k) ≤
      tierS G T' k + (k - min S.card k) := by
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
  have hle_old : ∑ v ∈ (leafFinset T).erase u, (k - min (extDeg G T v) k) ≤
      ∑ v ∈ (leafFinset T).erase u, (k - min (extDeg G T' v) k) := by
    apply Finset.sum_le_sum; intro v _
    have heq : extDeg G T' v + (G.neighborFinset v ∩ S).card = extDeg G T v :=
      expandLeaf_extDeg_eq T u hu S hS_disj hS_adj v
    omega
  rw [hsumT, hsumT']; omega

lemma expandLeaf_tierS_bounded {G : SimpleGraph V} [DecidableRel G.Adj]
    {T : Subgraph G} (hT : IsGoodTree G T)
    {u : V} (huL : u ∈ leafFinset T)
    (hS_ne : (G.neighborFinset u \ T.verts.toFinset).Nonempty)
    {k : ℕ} (hbound : ∀ v ∈ leafFinset T, extDeg G T v ≤ k) :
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
    have hvL : v ∈ leafFinset T := Finset.mem_of_mem_erase hv
    have hle := hbound v hvL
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

lemma newLeafBonus_nonneg {G : SimpleGraph V} [DecidableRel G.Adj]
    {b1 b2 b3 : ℚ} (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (hb3 : 0 ≤ b3)
    (T' : Subgraph G) (S : Finset V) :
    0 ≤ newLeafBonus G b1 b2 b3 T' S := by
  unfold newLeafBonus; positivity

lemma newLeafBonus_of_univ {G : SimpleGraph V} [DecidableRel G.Adj]
    (b1 b2 b3 : ℚ) {T' : Subgraph G} (huniv : T'.verts.toFinset = Finset.univ) (S : Finset V) :
    newLeafBonus G b1 b2 b3 T' S = (S.card : ℚ) * (b1 + 2 * b2 + 3 * b3) := by
  have hext0 : ∀ w ∈ S, extDeg G T' w = 0 := fun w _ => by simp [extDeg, huniv]
  unfold newLeafBonus
  have h1 : ∑ w ∈ S, (1 - min (extDeg G T' w) 1) = S.card := by
    rw [Finset.sum_congr rfl (fun w hw => by rw [hext0 w hw])]; simp
  have h2 : ∑ w ∈ S, (2 - min (extDeg G T' w) 2) = 2 * S.card := by
    rw [Finset.sum_congr rfl (fun w hw => by rw [hext0 w hw])]; simp [mul_comm]
  have h3 : ∑ w ∈ S, (3 - min (extDeg G T' w) 3) = 3 * S.card := by
    rw [Finset.sum_congr rfl (fun w hw => by rw [hext0 w hw])]; simp [mul_comm]
  rw [h1, h2, h3]; push_cast; ring

lemma newLeafBonus_if_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {b1 b2 b3 : ℚ} (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (hb3 : 0 ≤ b3)
    (T' : Subgraph G) (S : Finset V) (hS2 : 2 ≤ S.card) :
    (if T'.verts.toFinset = Finset.univ then 2 * (b1 + 2 * b2 + 3 * b3) else 0) ≤
      newLeafBonus G b1 b2 b3 T' S := by
  split_ifs with huniv
  · rw [newLeafBonus_of_univ b1 b2 b3 huniv S]
    have h2q : (2 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hS2
    have hsum : 0 ≤ b1 + 2 * b2 + 3 * b3 := by linarith
    nlinarith
  · exact newLeafBonus_nonneg hb1 hb2 hb3 T' S

lemma newLeafBonus_ge_singleton {G : SimpleGraph V} [DecidableRel G.Adj]
    {b1 b2 b3 : ℚ} (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (hb3 : 0 ≤ b3)
    (T' : Subgraph G) {S : Finset V} {w : V} (hw : w ∈ S) :
    b1 * ((1 - min (extDeg G T' w) 1 : ℕ) : ℚ)
      + b2 * ((2 - min (extDeg G T' w) 2 : ℕ) : ℚ)
      + b3 * ((3 - min (extDeg G T' w) 3 : ℕ) : ℚ)
      ≤ newLeafBonus G b1 b2 b3 T' S := by
  unfold newLeafBonus
  have h1 : ((1 - min (extDeg G T' w) 1 : ℕ) : ℚ) ≤ (∑ x ∈ S, (1 - min (extDeg G T' x) 1) : ℕ) :=
    Nat.cast_le.mpr (Finset.single_le_sum (f := fun x => 1 - min (extDeg G T' x) 1) (fun _ _ => Nat.zero_le _) hw)
  have h2 : ((2 - min (extDeg G T' w) 2 : ℕ) : ℚ) ≤ (∑ x ∈ S, (2 - min (extDeg G T' x) 2) : ℕ) :=
    Nat.cast_le.mpr (Finset.single_le_sum (f := fun x => 2 - min (extDeg G T' x) 2) (fun _ _ => Nat.zero_le _) hw)
  have h3 : ((3 - min (extDeg G T' w) 3 : ℕ) : ℚ) ≤ (∑ x ∈ S, (3 - min (extDeg G T' x) 3) : ℕ) :=
    Nat.cast_le.mpr (Finset.single_le_sum (f := fun x => 3 - min (extDeg G T' x) 3) (fun _ _ => Nat.zero_le _) hw)
  have m1 := mul_le_mul_of_nonneg_left h1 hb1
  have m2 := mul_le_mul_of_nonneg_left h2 hb2
  have m3 := mul_le_mul_of_nonneg_left h3 hb3
  linarith

lemma card_nbr_in_leaves_erase {G : SimpleGraph V} [DecidableRel G.Adj]
    {T : Subgraph G} (hT : IsGoodTree G T)
    {u w : V} (huL : u ∈ leafFinset T) (hw : w ∉ T.verts) (huw : G.Adj u w) :
    G.degree w ≤ 1 + (G.neighborFinset w ∩ (leafFinset T).erase u).card + extDeg G T w := by
  have hsub : G.neighborFinset w ⊆
      insert u ((G.neighborFinset w ∩ (leafFinset T).erase u) ∪ (G.neighborFinset w \ T.verts.toFinset)) := by
    intro x hx
    have hwx : G.Adj w x := (G.mem_neighborFinset w x).mp hx
    by_cases hxu : x = u
    · subst hxu; exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem; rw [Finset.mem_union]
      by_cases hxT : x ∈ T.verts
      · exact Or.inl (Finset.mem_inter.mpr ⟨hx, Finset.mem_erase.mpr ⟨hxu, mem_leaf_of_adj_out hT hxT hw hwx.symm⟩⟩)
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨hx, fun h => hxT (Set.mem_toFinset.mp h)⟩)
  have hle := Finset.card_le_card hsub
  rw [G.card_neighborFinset_eq_degree] at hle
  have h1 := Finset.card_insert_le u ((G.neighborFinset w ∩ (leafFinset T).erase u) ∪ (G.neighborFinset w \ T.verts.toFinset))
  have h2 := Finset.card_union_le (G.neighborFinset w ∩ (leafFinset T).erase u) (G.neighborFinset w \ T.verts.toFinset)
  change G.degree w ≤ 1 + (G.neighborFinset w ∩ (leafFinset T).erase u).card +
    (G.neighborFinset w \ T.verts.toFinset).card
  omega

lemma expandLeaf_phi3_step {G : SimpleGraph V} [DecidableRel G.Adj]
    {T : Subgraph G} (hT : IsGoodTree G T)
    {u : V} (huL : u ∈ leafFinset T)
    (hS_ne : (G.neighborFinset u \ T.verts.toFinset).Nonempty)
    {al b1 b2 b3 : ℚ} (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (hb3 : 0 ≤ b3)
    {g1 g2 g3 : ℕ}
    (hbnd1 : g1 = 0 ∨ ((∀ v ∈ leafFinset T, extDeg G T v ≤ 1) ∧
      g1 ≤ ∑ w ∈ G.neighborFinset u \ T.verts.toFinset, (G.neighborFinset w ∩ (leafFinset T).erase u).card))
    (hbnd2 : g2 = 0 ∨ ((∀ v ∈ leafFinset T, extDeg G T v ≤ 2) ∧
      g2 ≤ ∑ w ∈ G.neighborFinset u \ T.verts.toFinset, (G.neighborFinset w ∩ (leafFinset T).erase u).card))
    (hbnd3 : g3 = 0 ∨ ((∀ v ∈ leafFinset T, extDeg G T v ≤ 3) ∧
      g3 ≤ ∑ w ∈ G.neighborFinset u \ T.verts.toFinset, (G.neighborFinset w ∩ (leafFinset T).erase u).card)) :
    let S := G.neighborFinset u \ T.verts.toFinset
    have hu : u ∈ T.verts := Set.mem_toFinset.mp (leafFinset_subset_verts T huL)
    have hS_adj : ∀ w ∈ S, G.Adj u w := fun w hw =>
      (G.mem_neighborFinset u w).mp (Finset.mem_sdiff.mp hw).1
    let T' := addStarSub T u hu S hS_adj
    phi3 G al b1 b2 b3 T' + newLeafBonus G b1 b2 b3 T' S ≤
      phi3 G al b1 b2 b3 T + 1 - al * ((S.card : ℚ) - 1)
        - b1 * (g1 : ℚ) - b2 * (g2 : ℚ) - b3 * (g3 : ℚ)
        + b1 * ((1 - min S.card 1 : ℕ) : ℚ)
        + b2 * ((2 - min S.card 2 : ℕ) : ℚ)
        + b3 * ((3 - min S.card 3 : ℕ) : ℚ) := by
  intro S hu hS_adj T'
  obtain ⟨_, hleaf', hint', hu_not_int, hdisj_LS⟩ := expandLeaf_isGoodTree hT huL hS_ne
  have hI : ((intFinset T').card : ℚ) = (intFinset T).card + 1 := by
    rw [hint', Finset.card_insert_of_notMem hu_not_int]; push_cast; ring
  have hL : ((leafFinset T').card : ℚ) = (leafFinset T).card + (S.card : ℚ) - 1 := by
    rw [hleaf', Finset.card_union_of_disjoint hdisj_LS, Finset.card_erase_of_mem huL]
    have h1 : 1 ≤ (leafFinset T).card := Finset.card_pos.mpr ⟨u, huL⟩
    rw [Nat.cast_add, Nat.cast_sub h1]; push_cast; ring
  have htier : ∀ (k g : ℕ), (g = 0 ∨ ((∀ v ∈ leafFinset T, extDeg G T v ≤ k) ∧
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
      · have h1 := expandLeaf_tierS_bounded hT huL hS_ne hb
        change tierS G T' k + (k - min S.card k) = tierS G T k +
          (∑ w ∈ S, (G.neighborFinset w ∩ (leafFinset T).erase u).card) +
          ∑ w ∈ S, (k - min (extDeg G T' w) k) at h1; omega
    have hq : ((tierS G T k + g + ∑ w ∈ S, (k - min (extDeg G T' w) k) : ℕ) : ℚ) ≤
        ((tierS G T' k + (k - min S.card k) : ℕ) : ℚ) := Nat.cast_le.mpr hle
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add] at hq; exact hq
  have hS1 := htier 1 g1 hbnd1
  have hS2 := htier 2 g2 hbnd2
  have hS3 := htier 3 g3 hbnd3
  unfold phi3 newLeafBonus
  rw [hI, hL]
  have m1 := mul_le_mul_of_nonneg_left hS1 hb1
  have m2 := mul_le_mul_of_nonneg_left hS2 hb2
  have m3 := mul_le_mul_of_nonneg_left hS3 hb3
  linarith

lemma initStar_isGoodTree {G : SimpleGraph V} [DecidableRel G.Adj]
    {v₀ : V} (hdeg : 2 ≤ G.degree v₀)
    {al b1 b2 b3 : ℚ} (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (hb3 : 0 ≤ b3) :
    ∃ T₀ : Subgraph G, IsGoodTree G T₀ ∧
      (v₀ ∈ T₀.verts ∧ ∀ w : V, G.Adj v₀ w → w ∈ T₀.verts) ∧
      (intFinset T₀).card = 1 ∧ (leafFinset T₀).card = G.degree v₀ ∧
      phi3 G al b1 b2 b3 T₀ ≤ 1 - al * (G.degree v₀ : ℚ) := by
  let S := G.neighborFinset v₀
  let Tsingle : Subgraph G := {
    verts := {v₀}, Adj := fun _ _ => False,
    adj_sub := fun h => False.elim h, edge_vert := fun h => False.elim h, symm := ⟨fun _ _ h => h⟩ }
  have hTsingle_tree : IsTree Tsingle.coe := by
    refine ⟨⟨fun a b => ?_⟩, fun a p hp => ?_⟩
    · have hab : a = b := Subtype.ext (a.2.trans b.2.symm)
      subst hab; exact ⟨SimpleGraph.Walk.nil⟩
    · cases p with
      | nil => exact absurd rfl hp.ne_nil
      | cons h _ => exact False.elim h
  have hv₀ : v₀ ∈ Tsingle.verts := rfl
  have hS_disj : ∀ w ∈ S, w ∉ Tsingle.verts := fun w hw hwT => by
    have : w = v₀ := hwT; subst this
    exact G.loopless.irrefl w ((G.mem_neighborFinset w w).mp hw)
  have hS_adj : ∀ w ∈ S, G.Adj v₀ w := fun w hw => (G.mem_neighborFinset v₀ w).mp hw
  let T₀ := addStarSub Tsingle v₀ hv₀ S hS_adj
  have hT₀_tree : IsTree T₀.coe := isTree_addStarSub G Tsingle hTsingle_tree v₀ hv₀ S hS_disj hS_adj
  have hT₀_verts : T₀.verts.toFinset = insert v₀ S := by ext x; simp [T₀, addStarSub, Tsingle]
  have hv₀_notS : v₀ ∉ S := fun h => hS_disj v₀ h rfl
  have hT₀_card : T₀.verts.toFinset.card = 1 + G.degree v₀ := by
    rw [hT₀_verts, Finset.card_insert_of_notMem hv₀_notS, G.card_neighborFinset_eq_degree]; omega
  have hT₀_deg_v₀ : T₀.degree v₀ = G.degree v₀ := by
    have hc := addStarSub_degree_center G Tsingle v₀ hv₀ S hS_disj hS_adj
    have h0 : Tsingle.degree v₀ = 0 := by
      change Fintype.card (Tsingle.neighborSet v₀) = 0
      rw [Fintype.card_eq_zero_iff]; exact ⟨fun ⟨_, h⟩ => h⟩
    have hc' : T₀.degree v₀ = Tsingle.degree v₀ + S.card := by convert hc
    rw [hc', h0, zero_add, G.card_neighborFinset_eq_degree]
  have hleaf₀ : leafFinset T₀ = S := by
    ext x; simp only [leafFinset, Finset.mem_filter, hT₀_verts, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hxS, hdegx⟩
      · rw [hT₀_deg_v₀] at hdegx; omega
      · exact hxS
    · intro hxS; exact ⟨Or.inr hxS, addStarSub_degree_new G Tsingle v₀ hv₀ S hS_disj hS_adj hxS⟩
  have hint₀ : intFinset T₀ = {v₀} := by
    ext x; simp only [intFinset, Finset.mem_sdiff, hT₀_verts, hleaf₀, Finset.mem_insert, Finset.mem_singleton]
    by_cases hxv : x = v₀
    · subst hxv; simp [hv₀_notS]
    · simp [hxv]
  have hint_closed : ∀ x ∈ intFinset T₀, ∀ w : V, G.Adj x w → w ∈ T₀.verts := by
    intro x hx w hxw; rw [hint₀, Finset.mem_singleton] at hx
    subst hx; exact Or.inr ((G.mem_neighborFinset x w).mpr hxw)
  refine ⟨T₀, ⟨hT₀_tree, by omega, hint_closed⟩,
    ⟨Or.inl rfl, fun w h => Or.inr ((G.mem_neighborFinset v₀ w).mpr h)⟩,
    by rw [hint₀]; simp,
    by rw [hleaf₀, G.card_neighborFinset_eq_degree], ?_⟩
  unfold phi3
  rw [hint₀, hleaf₀, Finset.card_singleton, G.card_neighborFinset_eq_degree]
  have h1 : 0 ≤ b1 * (tierS G T₀ 1 : ℚ) := by positivity
  have h2 : 0 ≤ b2 * (tierS G T₀ 2 : ℚ) := by positivity
  have h3 : 0 ≤ b3 * (tierS G T₀ 3 : ℚ) := by positivity
  push_cast; linarith

/-! ### Five Modular Expansion Moves -/

private lemma deadLeaf3_move1 {G : SimpleGraph V} [DecidableRel G.Adj]
    {s : ℕ} (W : DL3Weights s) {T : Subgraph G} (hT : IsGoodTree G T)
    {u : V} (huL : u ∈ leafFinset T) (hge4 : 4 ≤ extDeg G T u) :
    ∃ T' : Subgraph G, IsGoodTree G T' ∧ T.verts ⊆ T'.verts ∧ T.verts.toFinset.card < T'.verts.toFinset.card ∧
      phi3 G W.al W.b1 W.b2 W.b3 T' +
        (if T'.verts.toFinset = Finset.univ then 2 * (W.b1 + 2 * W.b2 + 3 * W.b3) else 0) ≤
        phi3 G W.al W.b1 W.b2 W.b3 T := by
  set S := G.neighborFinset u \ T.verts.toFinset
  have hS4 : 4 ≤ S.card := hge4
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hu : u ∈ T.verts := Set.mem_toFinset.mp (leafFinset_subset_verts T huL)
  have hS_adj : ∀ w ∈ S, G.Adj u w := fun w hw => (G.mem_neighborFinset u w).mp (Finset.mem_sdiff.mp hw).1
  have hS_disj : ∀ w ∈ S, w ∉ T.verts := fun w hw hwT => (Finset.mem_sdiff.mp hw).2 (Set.mem_toFinset.mpr hwT)
  set T' := addStarSub T u hu S hS_adj
  have hstep := expandLeaf_phi3_step hT huL hS_ne W.hb1 W.hb2 W.hb3 (al := W.al)
    (g1 := 0) (g2 := 0) (g3 := 0) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
  change phi3 G W.al W.b1 W.b2 W.b3 T' + newLeafBonus G W.b1 W.b2 W.b3 T' S ≤ _ at hstep
  have hbi := newLeafBonus_if_le W.hb1 W.hb2 W.hb3 T' S (by omega)
  have hm1 : 1 - min S.card 1 = 0 := by omega
  have hm2 : 2 - min S.card 2 = 0 := by omega
  have hm3 : 3 - min S.card 3 = 0 := by omega
  have hS4q : (4 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hS4
  rw [hm1, hm2, hm3] at hstep; push_cast at hstep
  have hal_m : 3 * W.al ≤ W.al * ((S.card : ℚ) - 1) := by nlinarith [W.hal]
  exact ⟨T', (expandLeaf_isGoodTree hT huL hS_ne).1, fun _ h => Or.inl h,
    expandLeaf_card_lt T u hu S hS_ne hS_disj hS_adj,
    by linarith only [hstep, hbi, hal_m, W.hr1]⟩

private lemma deadLeaf3_move2 {G : SimpleGraph V} [DecidableRel G.Adj]
    {s : ℕ} (hs : 9 ≤ s) {T : Subgraph G} (hmin : ∀ v : V, v ∉ T.verts → s ≤ G.degree v)
    (W : DL3Weights s) (hT : IsGoodTree G T)
    (hall_le3 : ∀ v ∈ leafFinset T, extDeg G T v ≤ 3)
    {u : V} (huL : u ∈ leafFinset T) (heq3 : extDeg G T u = 3) :
    ∃ T' : Subgraph G, IsGoodTree G T' ∧ T.verts ⊆ T'.verts ∧ T.verts.toFinset.card < T'.verts.toFinset.card ∧
      phi3 G W.al W.b1 W.b2 W.b3 T' +
        (if T'.verts.toFinset = Finset.univ then 2 * (W.b1 + 2 * W.b2 + 3 * W.b3) else 0) ≤
        phi3 G W.al W.b1 W.b2 W.b3 T := by
  set S := G.neighborFinset u \ T.verts.toFinset
  have hS3 : S.card = 3 := heq3
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hu : u ∈ T.verts := Set.mem_toFinset.mp (leafFinset_subset_verts T huL)
  have hS_adj : ∀ w ∈ S, G.Adj u w := fun w hw => (G.mem_neighborFinset u w).mp (Finset.mem_sdiff.mp hw).1
  have hS_disj : ∀ w ∈ S, w ∉ T.verts := fun w hw hwT => (Finset.mem_sdiff.mp hw).2 (Set.mem_toFinset.mpr hwT)
  set T1 := addStarSub T u hu S hS_adj
  obtain ⟨hT1, hleaf1, _, _, _⟩ := expandLeaf_isGoodTree hT huL hS_ne
  change IsGoodTree G T1 at hT1
  change leafFinset T1 = (leafFinset T).erase u ∪ S at hleaf1
  by_cases hp2a : ∃ w ∈ S, 5 ≤ extDeg G T1 w
  · obtain ⟨w, hwS, hw5⟩ := hp2a
    have hwL1 : w ∈ leafFinset T1 := by rw [hleaf1]; exact Finset.mem_union_right _ hwS
    set S2 := G.neighborFinset w \ T1.verts.toFinset
    have hS2_ge5 : 5 ≤ S2.card := hw5
    have hS2_ne : S2.Nonempty := Finset.card_pos.mp (by omega)
    have hw1 : w ∈ T1.verts := Set.mem_toFinset.mp (leafFinset_subset_verts T1 hwL1)
    have hS2_adj : ∀ z ∈ S2, G.Adj w z := fun z hz => (G.mem_neighborFinset w z).mp (Finset.mem_sdiff.mp hz).1
    have hS2_disj : ∀ z ∈ S2, z ∉ T1.verts := fun z hz hzT => (Finset.mem_sdiff.mp hz).2 (Set.mem_toFinset.mpr hzT)
    set T2 := addStarSub T1 w hw1 S2 hS2_adj
    have hstep1 := expandLeaf_phi3_step hT huL hS_ne W.hb1 W.hb2 W.hb3 (al := W.al)
      (g1 := 0) (g2 := 0) (g3 := 0) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
    have hstep2 := expandLeaf_phi3_step hT1 hwL1 hS2_ne W.hb1 W.hb2 W.hb3 (al := W.al)
      (g1 := 0) (g2 := 0) (g3 := 0) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
    change phi3 G W.al W.b1 W.b2 W.b3 T1 + newLeafBonus G W.b1 W.b2 W.b3 T1 S ≤ _ at hstep1
    change phi3 G W.al W.b1 W.b2 W.b3 T2 + newLeafBonus G W.b1 W.b2 W.b3 T2 S2 ≤ _ at hstep2
    have hb1_nn := newLeafBonus_nonneg W.hb1 W.hb2 W.hb3 T1 S
    have hbi := newLeafBonus_if_le W.hb1 W.hb2 W.hb3 T2 S2 (by omega)
    have hm1 : 1 - min S.card 1 = 0 := by omega
    have hm2 : 2 - min S.card 2 = 0 := by omega
    have hm3 : 3 - min S.card 3 = 0 := by omega
    have hn1 : 1 - min S2.card 1 = 0 := by omega
    have hn2 : 2 - min S2.card 2 = 0 := by omega
    have hn3 : 3 - min S2.card 3 = 0 := by omega
    rw [hm1, hm2, hm3, hS3] at hstep1; rw [hn1, hn2, hn3] at hstep2
    have hS2q : (5 : ℚ) ≤ (S2.card : ℚ) := by exact_mod_cast hS2_ge5
    push_cast at hstep1 hstep2
    have hal_m : 4 * W.al ≤ W.al * ((S2.card : ℚ) - 1) := by nlinarith [W.hal]
    exact ⟨T2, (expandLeaf_isGoodTree hT1 hwL1 hS2_ne).1, fun _ h => Or.inl (Or.inl h),
      lt_trans (expandLeaf_card_lt T u hu S hS_ne hS_disj hS_adj)
        (expandLeaf_card_lt T1 w hw1 S2 hS2_ne hS2_disj hS2_adj),
      by linarith only [hstep1, hstep2, hb1_nn, hbi, hal_m, W.hr1]⟩
  · have hall_w : ∀ w ∈ S, s - 7 ≤ (G.neighborFinset w ∩ (leafFinset T).erase u).card := by
      intro w hwS
      have hw_le4 : extDeg G T1 w ≤ 4 := by by_contra hgt; exact hp2a ⟨w, hwS, by omega⟩
      have hdeg_w := card_nbr_in_leaves_erase hT huL (hS_disj w hwS) (hS_adj w hwS)
      have heq := expandLeaf_extDeg_eq T u hu S hS_disj hS_adj w
      have hcap : (G.neighborFinset w ∩ S).card ≤ 2 := by
        have hsub : G.neighborFinset w ∩ S ⊆ S.erase w := by
          intro z hz; obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
          exact Finset.mem_erase.mpr ⟨fun h => G.loopless.irrefl w (h ▸ (G.mem_neighborFinset w z).mp hz1), hz2⟩
        have := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hwS] at this; omega
      have hminw := hmin w (hS_disj w hwS)
      change extDeg G T1 w + (G.neighborFinset w ∩ S).card = extDeg G T w at heq; omega
    have hsum3 : 3 * (s - 7) ≤ ∑ w ∈ S, (G.neighborFinset w ∩ (leafFinset T).erase u).card := by
      calc 3 * (s - 7) = ∑ _w ∈ S, (s - 7) := by rw [Finset.sum_const, hS3, smul_eq_mul]
        _ ≤ ∑ w ∈ S, (G.neighborFinset w ∩ (leafFinset T).erase u).card := Finset.sum_le_sum hall_w
    have hstep := expandLeaf_phi3_step hT huL hS_ne W.hb1 W.hb2 W.hb3 (al := W.al)
      (g1 := 0) (g2 := 0) (g3 := 3 * (s - 7)) (Or.inl rfl) (Or.inl rfl) (Or.inr ⟨hall_le3, hsum3⟩)
    change phi3 G W.al W.b1 W.b2 W.b3 T1 + newLeafBonus G W.b1 W.b2 W.b3 T1 S ≤ _ at hstep
    have hbi := newLeafBonus_if_le W.hb1 W.hb2 W.hb3 T1 S (by omega)
    have hm1 : 1 - min S.card 1 = 0 := by omega
    have hm2 : 2 - min S.card 2 = 0 := by omega
    have hm3 : 3 - min S.card 3 = 0 := by omega
    rw [hm1, hm2, hm3, hS3] at hstep
    have hs7q : ((3 * (s - 7) : ℕ) : ℚ) = 3 * ((s : ℚ) - 7) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 7 ≤ s)]; push_cast; ring
    rw [hs7q] at hstep; push_cast at hstep
    exact ⟨T1, hT1, fun _ h => Or.inl h, expandLeaf_card_lt T u hu S hS_ne hS_disj hS_adj,
      by linarith only [hstep, hbi, W.hr2]⟩

private lemma deadLeaf3_move3 {G : SimpleGraph V} [DecidableRel G.Adj]
    {s : ℕ} (hs : 9 ≤ s) {T : Subgraph G} (hmin : ∀ v : V, v ∉ T.verts → s ≤ G.degree v)
    (W : DL3Weights s) (hT : IsGoodTree G T)
    (hall_le2 : ∀ v ∈ leafFinset T, extDeg G T v ≤ 2)
    {u : V} (huL : u ∈ leafFinset T) (heq2 : extDeg G T u = 2) :
    ∃ T' : Subgraph G, IsGoodTree G T' ∧ T.verts ⊆ T'.verts ∧ T.verts.toFinset.card < T'.verts.toFinset.card ∧
      phi3 G W.al W.b1 W.b2 W.b3 T' +
        (if T'.verts.toFinset = Finset.univ then 2 * (W.b1 + 2 * W.b2 + 3 * W.b3) else 0) ≤
        phi3 G W.al W.b1 W.b2 W.b3 T := by
  have hall_le3 : ∀ v ∈ leafFinset T, extDeg G T v ≤ 3 := fun v hv => le_trans (hall_le2 v hv) (by omega)
  set S := G.neighborFinset u \ T.verts.toFinset
  have hS2 : S.card = 2 := heq2
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hu : u ∈ T.verts := Set.mem_toFinset.mp (leafFinset_subset_verts T huL)
  have hS_adj : ∀ w ∈ S, G.Adj u w := fun w hw => (G.mem_neighborFinset u w).mp (Finset.mem_sdiff.mp hw).1
  have hS_disj : ∀ w ∈ S, w ∉ T.verts := fun w hw hwT => (Finset.mem_sdiff.mp hw).2 (Set.mem_toFinset.mpr hwT)
  set T1 := addStarSub T u hu S hS_adj
  obtain ⟨hT1, hleaf1, _, _, _⟩ := expandLeaf_isGoodTree hT huL hS_ne
  change IsGoodTree G T1 at hT1
  change leafFinset T1 = (leafFinset T).erase u ∪ S at hleaf1
  by_cases hp3a : ∃ w ∈ S, 6 ≤ extDeg G T1 w
  · obtain ⟨w, hwS, hw6⟩ := hp3a
    have hwL1 : w ∈ leafFinset T1 := by rw [hleaf1]; exact Finset.mem_union_right _ hwS
    set S2 := G.neighborFinset w \ T1.verts.toFinset
    have hS2_ge6 : 6 ≤ S2.card := hw6
    have hS2_ne : S2.Nonempty := Finset.card_pos.mp (by omega)
    have hw1 : w ∈ T1.verts := Set.mem_toFinset.mp (leafFinset_subset_verts T1 hwL1)
    have hS2_adj : ∀ z ∈ S2, G.Adj w z := fun z hz => (G.mem_neighborFinset w z).mp (Finset.mem_sdiff.mp hz).1
    have hS2_disj : ∀ z ∈ S2, z ∉ T1.verts := fun z hz hzT => (Finset.mem_sdiff.mp hz).2 (Set.mem_toFinset.mpr hzT)
    set T2 := addStarSub T1 w hw1 S2 hS2_adj
    have hstep2 := expandLeaf_phi3_step hT1 hwL1 hS2_ne W.hb1 W.hb2 W.hb3 (al := W.al)
      (g1 := 0) (g2 := 0) (g3 := 0) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
    change phi3 G W.al W.b1 W.b2 W.b3 T2 + newLeafBonus G W.b1 W.b2 W.b3 T2 S2 ≤ _ at hstep2
    have hb1_nn := newLeafBonus_nonneg W.hb1 W.hb2 W.hb3 T1 S
    have hbi := newLeafBonus_if_le W.hb1 W.hb2 W.hb3 T2 S2 (by omega)
    have hm1 : 1 - min S.card 1 = 0 := by omega
    have hm2 : 2 - min S.card 2 = 0 := by omega
    have hm3 : 3 - min S.card 3 = 1 := by omega
    have hn1 : 1 - min S2.card 1 = 0 := by omega
    have hn2 : 2 - min S2.card 2 = 0 := by omega
    have hn3 : 3 - min S2.card 3 = 0 := by omega
    refine ⟨T2, (expandLeaf_isGoodTree hT1 hwL1 hS2_ne).1, fun _ h => Or.inl (Or.inl h),
      lt_trans (expandLeaf_card_lt T u hu S hS_ne hS_disj hS_adj)
        (expandLeaf_card_lt T1 w hw1 S2 hS2_ne hS2_disj hS2_adj), ?_⟩
    by_cases hS2_eq6 : S2.card = 6
    · have hw_nbr1 : 1 ≤ (G.neighborFinset w ∩ (leafFinset T).erase u).card := by
        have hdeg_w := card_nbr_in_leaves_erase hT huL (hS_disj w hwS) (hS_adj w hwS)
        have heq := expandLeaf_extDeg_eq T u hu S hS_disj hS_adj w
        have hcap : (G.neighborFinset w ∩ S).card ≤ 1 := by
          have hsub : G.neighborFinset w ∩ S ⊆ S.erase w := by
            intro z hz; obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
            exact Finset.mem_erase.mpr ⟨fun h => G.loopless.irrefl w (h ▸ (G.mem_neighborFinset w z).mp hz1), hz2⟩
          have := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hwS] at this; omega
        have hminw := hmin w (hS_disj w hwS)
        change extDeg G T1 w + (G.neighborFinset w ∩ S).card = extDeg G T w at heq
        change extDeg G T1 w = 6 at hS2_eq6; omega
      have hsum_ge1 : 1 ≤ ∑ x ∈ S, (G.neighborFinset x ∩ (leafFinset T).erase u).card :=
        le_trans hw_nbr1 (Finset.single_le_sum
          (f := fun x => (G.neighborFinset x ∩ (leafFinset T).erase u).card)
          (fun _ _ => Nat.zero_le _) hwS)
      have hstep1 := expandLeaf_phi3_step hT huL hS_ne W.hb1 W.hb2 W.hb3 (al := W.al)
        (g1 := 0) (g2 := 0) (g3 := 1) (Or.inl rfl) (Or.inl rfl) (Or.inr ⟨hall_le3, hsum_ge1⟩)
      change phi3 G W.al W.b1 W.b2 W.b3 T1 + newLeafBonus G W.b1 W.b2 W.b3 T1 S ≤ _ at hstep1
      rw [hm1, hm2, hm3, hS2] at hstep1; rw [hn1, hn2, hn3, hS2_eq6] at hstep2
      push_cast at hstep1 hstep2; linarith only [hstep1, hstep2, hb1_nn, hbi, W.hr1]
    · have hS2_ge7 : 7 ≤ S2.card := by omega
      have hstep1 := expandLeaf_phi3_step hT huL hS_ne W.hb1 W.hb2 W.hb3 (al := W.al)
        (g1 := 0) (g2 := 0) (g3 := 0) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
      change phi3 G W.al W.b1 W.b2 W.b3 T1 + newLeafBonus G W.b1 W.b2 W.b3 T1 S ≤ _ at hstep1
      rw [hm1, hm2, hm3, hS2] at hstep1; rw [hn1, hn2, hn3] at hstep2
      have hS2q : (7 : ℚ) ≤ (S2.card : ℚ) := by exact_mod_cast hS2_ge7
      push_cast at hstep1 hstep2
      have hal_m : 6 * W.al ≤ W.al * ((S2.card : ℚ) - 1) := by nlinarith [W.hal]
      linarith only [hstep1, hstep2, hb1_nn, hbi, hal_m, W.hr1, W.hr4_8, W.hb2, W.hb3]
  · have hall_w : ∀ w ∈ S, s - 7 ≤ (G.neighborFinset w ∩ (leafFinset T).erase u).card := by
      intro w hwS
      have hw_le5 : extDeg G T1 w ≤ 5 := by by_contra hgt; exact hp3a ⟨w, hwS, by omega⟩
      have hdeg_w := card_nbr_in_leaves_erase hT huL (hS_disj w hwS) (hS_adj w hwS)
      have heq := expandLeaf_extDeg_eq T u hu S hS_disj hS_adj w
      have hcap : (G.neighborFinset w ∩ S).card ≤ 1 := by
        have hsub : G.neighborFinset w ∩ S ⊆ S.erase w := by
          intro z hz; obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
          exact Finset.mem_erase.mpr ⟨fun h => G.loopless.irrefl w (h ▸ (G.mem_neighborFinset w z).mp hz1), hz2⟩
        have := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hwS] at this; omega
      have hminw := hmin w (hS_disj w hwS)
      change extDeg G T1 w + (G.neighborFinset w ∩ S).card = extDeg G T w at heq; omega
    have hsum2 : 2 * (s - 7) ≤ ∑ w ∈ S, (G.neighborFinset w ∩ (leafFinset T).erase u).card := by
      calc 2 * (s - 7) = ∑ _w ∈ S, (s - 7) := by rw [Finset.sum_const, hS2, smul_eq_mul]
        _ ≤ ∑ w ∈ S, (G.neighborFinset w ∩ (leafFinset T).erase u).card := Finset.sum_le_sum hall_w
    have hstep := expandLeaf_phi3_step hT huL hS_ne W.hb1 W.hb2 W.hb3 (al := W.al)
      (g1 := 0) (g2 := 2 * (s - 7)) (g3 := 2 * (s - 7))
      (Or.inl rfl) (Or.inr ⟨hall_le2, hsum2⟩) (Or.inr ⟨hall_le3, hsum2⟩)
    change phi3 G W.al W.b1 W.b2 W.b3 T1 + newLeafBonus G W.b1 W.b2 W.b3 T1 S ≤ _ at hstep
    have hbi := newLeafBonus_if_le W.hb1 W.hb2 W.hb3 T1 S (by omega)
    have hm1 : 1 - min S.card 1 = 0 := by omega
    have hm2 : 2 - min S.card 2 = 0 := by omega
    have hm3 : 3 - min S.card 3 = 1 := by omega
    rw [hm1, hm2, hm3, hS2] at hstep
    have hs7q : ((2 * (s - 7) : ℕ) : ℚ) = 2 * ((s : ℚ) - 7) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 7 ≤ s)]; push_cast; ring
    rw [hs7q] at hstep; push_cast at hstep
    exact ⟨T1, hT1, fun _ h => Or.inl h, expandLeaf_card_lt T u hu S hS_ne hS_disj hS_adj,
      by linarith only [hstep, hbi, W.hr3]⟩

private lemma deadLeaf3_move4 {G : SimpleGraph V} [DecidableRel G.Adj]
    {s : ℕ} (hs : 9 ≤ s) {T : Subgraph G} (hmin : ∀ v : V, v ∉ T.verts → s ≤ G.degree v)
    (W : DL3Weights s) (hT : IsGoodTree G T)
    (hall_le1 : ∀ v ∈ leafFinset T, extDeg G T v ≤ 1)
    {u w : V} (huL : u ∈ leafFinset T) (huw : G.Adj u w) (hwT : w ∉ T.verts)
    (hw2 : 2 ≤ extDeg G T w) :
    ∃ T' : Subgraph G, IsGoodTree G T' ∧ T.verts ⊆ T'.verts ∧ T.verts.toFinset.card < T'.verts.toFinset.card ∧
      phi3 G W.al W.b1 W.b2 W.b3 T' +
        (if T'.verts.toFinset = Finset.univ then 2 * (W.b1 + 2 * W.b2 + 3 * W.b3) else 0) ≤
        phi3 G W.al W.b1 W.b2 W.b3 T := by
  have hall_le2 : ∀ v ∈ leafFinset T, extDeg G T v ≤ 2 := fun v hv => le_trans (hall_le1 v hv) (by omega)
  have hall_le3 : ∀ v ∈ leafFinset T, extDeg G T v ≤ 3 := fun v hv => le_trans (hall_le1 v hv) (by omega)
  set S1 := G.neighborFinset u \ T.verts.toFinset
  have hw_in_S1 : w ∈ S1 := Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset u w).mpr huw,
    fun h => hwT (Set.mem_toFinset.mp h)⟩
  have hS1_card : S1.card = 1 := by
    have h1 := hall_le1 u huL; have hpos := Finset.card_pos.mpr ⟨w, hw_in_S1⟩
    change S1.card ≤ 1 at h1; omega
  have hS1_eq : S1 = {w} := Finset.card_eq_one.mp hS1_card |>.elim fun z hz => by
    rw [hz, Finset.mem_singleton] at hw_in_S1; subst hw_in_S1; exact hz
  have hS1_ne : S1.Nonempty := ⟨w, hw_in_S1⟩
  have hu : u ∈ T.verts := Set.mem_toFinset.mp (leafFinset_subset_verts T huL)
  have hS1_adj : ∀ z ∈ S1, G.Adj u z := fun z hz => (G.mem_neighborFinset u z).mp (Finset.mem_sdiff.mp hz).1
  have hS1_disj : ∀ z ∈ S1, z ∉ T.verts := fun z hz hzT => (Finset.mem_sdiff.mp hz).2 (Set.mem_toFinset.mpr hzT)
  set T1 := addStarSub T u hu S1 hS1_adj
  obtain ⟨hT1, hleaf1, _, _, _⟩ := expandLeaf_isGoodTree hT huL hS1_ne
  change IsGoodTree G T1 at hT1
  change leafFinset T1 = (leafFinset T).erase u ∪ S1 at hleaf1
  have hwL1 : w ∈ leafFinset T1 := by rw [hleaf1]; exact Finset.mem_union_right _ hw_in_S1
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
  have hw_nbr : s - r - 1 ≤ (G.neighborFinset w ∩ (leafFinset T).erase u).card := by
    have := card_nbr_in_leaves_erase hT huL hwT huw; have := hmin w hwT; omega
  have hsum_w : s - r - 1 ≤ ∑ x ∈ S1, (G.neighborFinset x ∩ (leafFinset T).erase u).card := by
    rw [hS1_eq, Finset.sum_singleton]; exact hw_nbr
  have hstep1 := expandLeaf_phi3_step hT huL hS1_ne W.hb1 W.hb2 W.hb3 (al := W.al)
    (g1 := s - r - 1) (g2 := s - r - 1) (g3 := s - r - 1)
    (Or.inr ⟨hall_le1, hsum_w⟩) (Or.inr ⟨hall_le2, hsum_w⟩) (Or.inr ⟨hall_le3, hsum_w⟩)
  have hstep2 := expandLeaf_phi3_step hT1 hwL1 hS2_ne W.hb1 W.hb2 W.hb3 (al := W.al)
    (g1 := 0) (g2 := 0) (g3 := 0) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
  change phi3 G W.al W.b1 W.b2 W.b3 T1 + newLeafBonus G W.b1 W.b2 W.b3 T1 S1 ≤ _ at hstep1
  change phi3 G W.al W.b1 W.b2 W.b3 T2 + newLeafBonus G W.b1 W.b2 W.b3 T2 S2 ≤ _ at hstep2
  have hcancel := newLeafBonus_ge_singleton W.hb1 W.hb2 W.hb3 T1 hw_in_S1
  change W.b1 * ((1 - min S2.card 1 : ℕ) : ℚ) + W.b2 * ((2 - min S2.card 2 : ℕ) : ℚ)
    + W.b3 * ((3 - min S2.card 3 : ℕ) : ℚ) ≤ newLeafBonus G W.b1 W.b2 W.b3 T1 S1 at hcancel
  have hbi := newLeafBonus_if_le W.hb1 W.hb2 W.hb3 T2 S2 hr2
  have hm1 : 1 - min S1.card 1 = 0 := by omega
  have hm2 : 2 - min S1.card 2 = 1 := by omega
  have hm3 : 3 - min S1.card 3 = 2 := by omega
  rw [hm1, hm2, hm3, hS1_card] at hstep1
  refine ⟨T2, (expandLeaf_isGoodTree hT1 hwL1 hS2_ne).1, fun _ h => Or.inl (Or.inl h),
    lt_trans (expandLeaf_card_lt T u hu S1 hS1_ne hS1_disj hS1_adj)
      (expandLeaf_card_lt T1 w hw1 S2 hS2_ne hS2_disj hS2_adj), ?_⟩
  by_cases hr6 : r ≤ 6
  · have hsr : ((s - r - 1 : ℕ) : ℚ) = (s : ℚ) - (r : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ s - r), Nat.cast_sub (by omega : r ≤ s)]; push_cast; ring
    rw [hsr] at hstep1
    have h4 := W.hr4 r hr2 hr6
    push_cast at hstep1 hstep2; linarith only [hstep1, hstep2, hcancel, hbi, h4]
  · by_cases hr7 : r = 7
    · have hsr1 : (1 : ℚ) ≤ ((s - r - 1 : ℕ) : ℚ) := Nat.one_le_cast.mpr (by omega)
      have hrq : (S2.card : ℚ) = 7 := by exact_mod_cast hr7
      have m1 : W.b1 * 1 ≤ W.b1 * ((s - r - 1 : ℕ) : ℚ) := mul_le_mul_of_nonneg_left hsr1 W.hb1
      have m2 : W.b2 * 1 ≤ W.b2 * ((s - r - 1 : ℕ) : ℚ) := mul_le_mul_of_nonneg_left hsr1 W.hb2
      have m3 : W.b3 * 1 ≤ W.b3 * ((s - r - 1 : ℕ) : ℚ) := mul_le_mul_of_nonneg_left hsr1 W.hb3
      push_cast at hstep1 hstep2; rw [hrq] at hstep2
      linarith only [hstep1, hstep2, hcancel, hbi, m1, m2, m3, W.hr1, W.hr4_7]
    · have hr8 : (8 : ℚ) ≤ (S2.card : ℚ) := by exact_mod_cast (show 8 ≤ r by omega)
      have m1 : (0 : ℚ) ≤ W.b1 * ((s - r - 1 : ℕ) : ℚ) := mul_nonneg W.hb1 (Nat.cast_nonneg _)
      have m2 : (0 : ℚ) ≤ W.b2 * ((s - r - 1 : ℕ) : ℚ) := mul_nonneg W.hb2 (Nat.cast_nonneg _)
      have m3 : (0 : ℚ) ≤ W.b3 * ((s - r - 1 : ℕ) : ℚ) := mul_nonneg W.hb3 (Nat.cast_nonneg _)
      have hal_m : 7 * W.al ≤ W.al * ((S2.card : ℚ) - 1) := by nlinarith [W.hal]
      push_cast at hstep1 hstep2
      linarith only [hstep1, hstep2, hcancel, hbi, m1, m2, m3, hal_m, W.hr1, W.hr4_8]

private lemma deadLeaf3_move5 {G : SimpleGraph V} [DecidableRel G.Adj]
    {s : ℕ} (hs : 9 ≤ s) {T : Subgraph G} (hmin : ∀ v : V, v ∉ T.verts → s ≤ G.degree v)
    (W : DL3Weights s) (hT : IsGoodTree G T)
    (hall_le1 : ∀ v ∈ leafFinset T, extDeg G T v ≤ 1)
    {u w y : V} (huL : u ∈ leafFinset T) (huw : G.Adj u w) (hwT : w ∉ T.verts)
    (hw_le1 : extDeg G T w ≤ 1) (hwy : G.Adj w y) (hyT : y ∉ T.verts)
    (hy2 : 2 ≤ (G.neighborFinset y \ T.verts.toFinset).card) :
    ∃ T' : Subgraph G, IsGoodTree G T' ∧ T.verts ⊆ T'.verts ∧ T.verts.toFinset.card < T'.verts.toFinset.card ∧
      phi3 G W.al W.b1 W.b2 W.b3 T' +
        (if T'.verts.toFinset = Finset.univ then 2 * (W.b1 + 2 * W.b2 + 3 * W.b3) else 0) ≤
        phi3 G W.al W.b1 W.b2 W.b3 T := by
  have hall_le2 : ∀ v ∈ leafFinset T, extDeg G T v ≤ 2 := fun v hv => le_trans (hall_le1 v hv) (by omega)
  have hall_le3 : ∀ v ∈ leafFinset T, extDeg G T v ≤ 3 := fun v hv => le_trans (hall_le1 v hv) (by omega)
  set S1 := G.neighborFinset u \ T.verts.toFinset
  have hw_in_S1 : w ∈ S1 := Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset u w).mpr huw,
    fun h => hwT (Set.mem_toFinset.mp h)⟩
  have hS1_card : S1.card = 1 := by
    have h1 := hall_le1 u huL; have hpos := Finset.card_pos.mpr ⟨w, hw_in_S1⟩
    change S1.card ≤ 1 at h1; omega
  have hS1_eq : S1 = {w} := Finset.card_eq_one.mp hS1_card |>.elim fun z hz => by
    rw [hz, Finset.mem_singleton] at hw_in_S1; subst hw_in_S1; exact hz
  have hS1_ne : S1.Nonempty := ⟨w, hw_in_S1⟩
  have hu : u ∈ T.verts := Set.mem_toFinset.mp (leafFinset_subset_verts T huL)
  have hS1_adj : ∀ z ∈ S1, G.Adj u z := fun z hz => (G.mem_neighborFinset u z).mp (Finset.mem_sdiff.mp hz).1
  have hS1_disj : ∀ z ∈ S1, z ∉ T.verts := fun z hz hzT => (Finset.mem_sdiff.mp hz).2 (Set.mem_toFinset.mpr hzT)
  set T1 := addStarSub T u hu S1 hS1_adj
  obtain ⟨hT1, hleaf1, _, _, _⟩ := expandLeaf_isGoodTree hT huL hS1_ne
  change IsGoodTree G T1 at hT1
  change leafFinset T1 = (leafFinset T).erase u ∪ S1 at hleaf1
  have hwL1 : w ∈ leafFinset T1 := by rw [hleaf1]; exact Finset.mem_union_right _ hw_in_S1
  have hw_ext1 : extDeg G T w = 1 := by
    have hy_in : y ∈ G.neighborFinset w \ T.verts.toFinset :=
      Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset w y).mpr hwy, fun h => hyT (Set.mem_toFinset.mp h)⟩
    have hpos := Finset.card_pos.mpr ⟨y, hy_in⟩
    unfold extDeg at hw_le1 ⊢; omega
  have hS2_eq_ext : extDeg G T1 w = 1 := by
    have heq := expandLeaf_extDeg_eq T u hu S1 hS1_disj hS1_adj w
    have h0 : (G.neighborFinset w ∩ S1).card = 0 := by
      rw [hS1_eq, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro z hz; obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
      rw [Finset.mem_singleton] at hz2; subst hz2
      exact G.loopless.irrefl z ((G.mem_neighborFinset z z).mp hz1)
    change extDeg G T1 w + (G.neighborFinset w ∩ S1).card = extDeg G T w at heq; omega
  have hall1_le1 : ∀ v ∈ leafFinset T1, extDeg G T1 v ≤ 1 := by
    intro v hv; rw [hleaf1, Finset.mem_union] at hv
    rcases hv with hv_old | hvS1
    · have heq := expandLeaf_extDeg_eq T u hu S1 hS1_disj hS1_adj v
      have h1 := hall_le1 v (Finset.mem_of_mem_erase hv_old)
      change extDeg G T1 v + (G.neighborFinset v ∩ S1).card = extDeg G T v at heq; omega
    · rw [hS1_eq, Finset.mem_singleton] at hvS1; subst hvS1; omega
  set S2 := G.neighborFinset w \ T1.verts.toFinset
  have hy_not_T1 : y ∉ T1.verts := by
    intro h; have hmem : y ∈ T1.verts.toFinset := Set.mem_toFinset.mpr h
    rw [expandLeaf_verts, hS1_eq, Finset.mem_union, Finset.mem_singleton] at hmem
    rcases hmem with hT' | rfl
    · exact hyT (Set.mem_toFinset.mp hT')
    · exact G.loopless.irrefl y hwy
  have hy_in_S2 : y ∈ S2 := Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset w y).mpr hwy,
    fun h => hy_not_T1 (Set.mem_toFinset.mp h)⟩
  have hS2_card : S2.card = 1 := hS2_eq_ext
  have hS2_eq : S2 = {y} := Finset.card_eq_one.mp hS2_card |>.elim fun z hz => by
    rw [hz, Finset.mem_singleton] at hy_in_S2; subst hy_in_S2; exact hz
  have hS2_ne : S2.Nonempty := ⟨y, hy_in_S2⟩
  have hw1 : w ∈ T1.verts := Set.mem_toFinset.mp (leafFinset_subset_verts T1 hwL1)
  have hS2_adj : ∀ z ∈ S2, G.Adj w z := fun z hz => (G.mem_neighborFinset w z).mp (Finset.mem_sdiff.mp hz).1
  have hS2_disj : ∀ z ∈ S2, z ∉ T1.verts := fun z hz hzT => (Finset.mem_sdiff.mp hz).2 (Set.mem_toFinset.mpr hzT)
  set T2 := addStarSub T1 w hw1 S2 hS2_adj
  obtain ⟨hT2, hleaf2, _, _, _⟩ := expandLeaf_isGoodTree hT1 hwL1 hS2_ne
  change IsGoodTree G T2 at hT2
  change leafFinset T2 = (leafFinset T1).erase w ∪ S2 at hleaf2
  have hyL2 : y ∈ leafFinset T2 := by rw [hleaf2]; exact Finset.mem_union_right _ hy_in_S2
  set S3 := G.neighborFinset y \ T2.verts.toFinset
  have hy_ext2 : S3.card + 1 = (G.neighborFinset y \ T.verts.toFinset).card := by
    have heq1 := expandLeaf_extDeg_eq T u hu S1 hS1_disj hS1_adj y
    have heq2 := expandLeaf_extDeg_eq T1 w hw1 S2 hS2_disj hS2_adj y
    have h1 : (G.neighborFinset y ∩ S1).card = 1 := by
      rw [hS1_eq]; convert Finset.card_singleton w
      ext z; simp [SimpleGraph.mem_neighborFinset, hwy.symm]
    have h2 : (G.neighborFinset y ∩ S2).card = 0 := by
      rw [hS2_eq, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro z hz; obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
      rw [Finset.mem_singleton] at hz2; subst hz2
      exact G.loopless.irrefl z ((G.mem_neighborFinset z z).mp hz1)
    change extDeg G T1 y + (G.neighborFinset y ∩ S1).card = extDeg G T y at heq1
    change S3.card + (G.neighborFinset y ∩ S2).card = extDeg G T1 y at heq2
    have hdef : extDeg G T y = (G.neighborFinset y \ T.verts.toFinset).card := rfl
    omega
  set t := S3.card
  have ht1 : 1 ≤ t := by omega
  have hS3_ne : S3.Nonempty := Finset.card_pos.mp (by omega)
  have hy2v : y ∈ T2.verts := Set.mem_toFinset.mp (leafFinset_subset_verts T2 hyL2)
  have hS3_adj : ∀ z ∈ S3, G.Adj y z := fun z hz => (G.mem_neighborFinset y z).mp (Finset.mem_sdiff.mp hz).1
  have hS3_disj : ∀ z ∈ S3, z ∉ T2.verts := fun z hz hzT => (Finset.mem_sdiff.mp hz).2 (Set.mem_toFinset.mpr hzT)
  set T3 := addStarSub T2 y hy2v S3 hS3_adj
  have hw_nbr : s - 2 ≤ (G.neighborFinset w ∩ (leafFinset T).erase u).card := by
    have := card_nbr_in_leaves_erase hT huL hwT huw; have := hmin w hwT; omega
  have hsum_w : s - 2 ≤ ∑ x ∈ S1, (G.neighborFinset x ∩ (leafFinset T).erase u).card := by
    rw [hS1_eq, Finset.sum_singleton]; exact hw_nbr
  have hstep1 := expandLeaf_phi3_step hT huL hS1_ne W.hb1 W.hb2 W.hb3 (al := W.al)
    (g1 := s - 2) (g2 := s - 2) (g3 := s - 2)
    (Or.inr ⟨hall_le1, hsum_w⟩) (Or.inr ⟨hall_le2, hsum_w⟩) (Or.inr ⟨hall_le3, hsum_w⟩)
  have hy_nbr : s - 1 - t ≤ (G.neighborFinset y ∩ (leafFinset T1).erase w).card := by
    have := card_nbr_in_leaves_erase hT1 hwL1 hy_not_T1 hwy; have := hmin y hyT
    have heq2 := expandLeaf_extDeg_eq T1 w hw1 S2 hS2_disj hS2_adj y
    have h2 : (G.neighborFinset y ∩ S2).card = 0 := by
      rw [hS2_eq, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro z hz; obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
      rw [Finset.mem_singleton] at hz2; subst hz2
      exact G.loopless.irrefl z ((G.mem_neighborFinset z z).mp hz1)
    change t + (G.neighborFinset y ∩ S2).card = extDeg G T1 y at heq2; omega
  have hsum_y : s - 1 - t ≤ ∑ x ∈ S2, (G.neighborFinset x ∩ (leafFinset T1).erase w).card := by
    rw [hS2_eq, Finset.sum_singleton]; exact hy_nbr
  have hstep2 := expandLeaf_phi3_step hT1 hwL1 hS2_ne W.hb1 W.hb2 W.hb3 (al := W.al)
    (g1 := s - 1 - t) (g2 := s - 1 - t) (g3 := s - 1 - t)
    (Or.inr ⟨hall1_le1, hsum_y⟩)
    (Or.inr ⟨fun v hv => le_trans (hall1_le1 v hv) (by omega), hsum_y⟩)
    (Or.inr ⟨fun v hv => le_trans (hall1_le1 v hv) (by omega), hsum_y⟩)
  have hstep3 := expandLeaf_phi3_step hT2 hyL2 hS3_ne W.hb1 W.hb2 W.hb3 (al := W.al)
    (g1 := 0) (g2 := 0) (g3 := 0) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
  set p0 := phi3 G W.al W.b1 W.b2 W.b3 T
  set p1 := phi3 G W.al W.b1 W.b2 W.b3 T1
  set p2 := phi3 G W.al W.b1 W.b2 W.b3 T2
  set p3 := phi3 G W.al W.b1 W.b2 W.b3 T3
  set B1 := newLeafBonus G W.b1 W.b2 W.b3 T1 S1
  set B2 := newLeafBonus G W.b1 W.b2 W.b3 T2 S2
  set B3 := newLeafBonus G W.b1 W.b2 W.b3 T3 S3
  change p1 + B1 ≤ p0 + 1 - W.al * ((S1.card : ℚ) - 1) - W.b1 * ((s - 2 : ℕ) : ℚ)
    - W.b2 * ((s - 2 : ℕ) : ℚ) - W.b3 * ((s - 2 : ℕ) : ℚ)
    + W.b1 * ((1 - min S1.card 1 : ℕ) : ℚ) + W.b2 * ((2 - min S1.card 2 : ℕ) : ℚ)
    + W.b3 * ((3 - min S1.card 3 : ℕ) : ℚ) at hstep1
  change p2 + B2 ≤ p1 + 1 - W.al * ((S2.card : ℚ) - 1) - W.b1 * ((s - 1 - t : ℕ) : ℚ)
    - W.b2 * ((s - 1 - t : ℕ) : ℚ) - W.b3 * ((s - 1 - t : ℕ) : ℚ)
    + W.b1 * ((1 - min S2.card 1 : ℕ) : ℚ) + W.b2 * ((2 - min S2.card 2 : ℕ) : ℚ)
    + W.b3 * ((3 - min S2.card 3 : ℕ) : ℚ) at hstep2
  change p3 + B3 ≤ p2 + 1 - W.al * ((t : ℚ) - 1) - W.b1 * ((0 : ℕ) : ℚ)
    - W.b2 * ((0 : ℕ) : ℚ) - W.b3 * ((0 : ℕ) : ℚ)
    + W.b1 * ((1 - min t 1 : ℕ) : ℚ) + W.b2 * ((2 - min t 2 : ℕ) : ℚ)
    + W.b3 * ((3 - min t 3 : ℕ) : ℚ) at hstep3
  have hcan1 := newLeafBonus_ge_singleton W.hb1 W.hb2 W.hb3 T1 hw_in_S1
  have hcan2 := newLeafBonus_ge_singleton W.hb1 W.hb2 W.hb3 T2 hy_in_S2
  change W.b1 * ((1 - min S2.card 1 : ℕ) : ℚ) + W.b2 * ((2 - min S2.card 2 : ℕ) : ℚ)
    + W.b3 * ((3 - min S2.card 3 : ℕ) : ℚ) ≤ B1 at hcan1
  change W.b1 * ((1 - min t 1 : ℕ) : ℚ) + W.b2 * ((2 - min t 2 : ℕ) : ℚ)
    + W.b3 * ((3 - min t 3 : ℕ) : ℚ) ≤ B2 at hcan2
  have hm1 : 1 - min S1.card 1 = 0 := by omega
  have hm2 : 2 - min S1.card 2 = 1 := by omega
  have hm3 : 3 - min S1.card 3 = 2 := by omega
  rw [hm1, hm2, hm3, hS1_card] at hstep1; rw [hS2_card] at hstep2 hcan1
  have hs2q : ((s - 2 : ℕ) : ℚ) = (s : ℚ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ s)]; push_cast; ring
  rw [hs2q] at hstep1
  have hchain : p3 + B3 ≤ p0 + 3 - W.al * ((t : ℚ) - 1)
      - W.b1 * ((s : ℚ) - 2 + ((s - 1 - t : ℕ) : ℚ))
      - W.b2 * ((s : ℚ) - 2 + ((s - 1 - t : ℕ) : ℚ) - 1)
      - W.b3 * ((s : ℚ) - 2 + ((s - 1 - t : ℕ) : ℚ) - 2) := by
    push_cast at hstep1 hstep2 hstep3
    linarith only [hstep1, hstep2, hstep3, hcan1, hcan2]
  refine ⟨T3, (expandLeaf_isGoodTree hT2 hyL2 hS3_ne).1, fun _ h => Or.inl (Or.inl (Or.inl h)),
    lt_trans (lt_trans (expandLeaf_card_lt T u hu S1 hS1_ne hS1_disj hS1_adj)
      (expandLeaf_card_lt T1 w hw1 S2 hS2_ne hS2_disj hS2_adj))
      (expandLeaf_card_lt T2 y hy2v S3 hS3_ne hS3_disj hS3_adj), ?_⟩
  by_cases ht2 : 2 ≤ t
  · have hbi : (if T3.verts.toFinset = Finset.univ then 2 * (W.b1 + 2 * W.b2 + 3 * W.b3) else 0) ≤ B3 :=
      newLeafBonus_if_le W.hb1 W.hb2 W.hb3 T3 S3 ht2
    by_cases hts : t ≤ s - 1
    · have hsyq : ((s - 1 - t : ℕ) : ℚ) = (s : ℚ) - 1 - (t : ℚ) := by
        rw [Nat.cast_sub (by omega : t ≤ s - 1), Nat.cast_sub (by omega : 1 ≤ s)]; push_cast; ring
      rw [hsyq] at hchain
      have hlo_q : (1 : ℚ) ≤ (t : ℚ) := by exact_mod_cast ht1
      have hhi_q : (t : ℚ) ≤ (s : ℚ) - 1 := by
        have : (t : ℚ) ≤ ((s - 1 : ℕ) : ℚ) := by exact_mod_cast hts
        rw [Nat.cast_sub (by omega : 1 ≤ s)] at this; push_cast at this; exact this
      have hs9 : (9 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs
      have hA := mul_le_mul_of_nonneg_left (show (3 : ℚ) ≤ (2 * (s : ℚ) - 4) * W.b1
        + (2 * (s : ℚ) - 5) * W.b2 + (2 * (s : ℚ) - 6) * W.b3 by linarith only [W.hr5_lo, W.hb1, W.hb2, W.hb3])
        (show (0 : ℚ) ≤ (s : ℚ) - 1 - t by linarith only [hhi_q])
      have hB := mul_le_mul_of_nonneg_left W.hr5_hi (show (0 : ℚ) ≤ (t : ℚ) - 1 by linarith only [hlo_q])
      have hcomb : (3 : ℚ) ≤ ((t : ℚ) - 1) * W.al
          + (2 * (s : ℚ) - 3 - t) * W.b1 + (2 * (s : ℚ) - 4 - t) * W.b2 + (2 * (s : ℚ) - 5 - t) * W.b3 := by
        have hpos_den : (0 : ℚ) < (s : ℚ) - 2 := by linarith only [hs9]
        nlinarith only [hA, hB, hpos_den]
      linarith only [hchain, hbi, hcomb]
    · have hts_q : (s : ℚ) ≤ (t : ℚ) := by exact_mod_cast (show s ≤ t by omega)
      have hnn1 : (0 : ℚ) ≤ W.b1 * ((s - 1 - t : ℕ) : ℚ) := mul_nonneg W.hb1 (Nat.cast_nonneg _)
      have hnn2 : (0 : ℚ) ≤ W.b2 * ((s - 1 - t : ℕ) : ℚ) := mul_nonneg W.hb2 (Nat.cast_nonneg _)
      have hnn3 : (0 : ℚ) ≤ W.b3 * ((s - 1 - t : ℕ) : ℚ) := mul_nonneg W.hb3 (Nat.cast_nonneg _)
      have hal_m := mul_le_mul_of_nonneg_right (show (s : ℚ) - 2 ≤ (t : ℚ) - 1 by linarith only [hts_q]) W.hal
      linarith only [hchain, hbi, hnn1, hnn2, hnn3, hal_m, W.hr5_hi]
  · have ht_eq1 : t = 1 := by omega
    have hS3_eq1 : S3.card = 1 := ht_eq1
    have hbi1 : (if T3.verts.toFinset = Finset.univ then 2 * (W.b1 + 2 * W.b2 + 3 * W.b3) else 0) ≤
        B3 + (W.b1 + 2 * W.b2 + 3 * W.b3) := by
      split_ifs with huniv
      · change 2 * (W.b1 + 2 * W.b2 + 3 * W.b3) ≤ newLeafBonus G W.b1 W.b2 W.b3 T3 S3 + (W.b1 + 2 * W.b2 + 3 * W.b3)
        rw [newLeafBonus_of_univ W.b1 W.b2 W.b3 huniv S3, hS3_eq1]; push_cast; linarith
      · have : 0 ≤ B3 := newLeafBonus_nonneg W.hb1 W.hb2 W.hb3 T3 S3
        linarith only [this, W.hb1, W.hb2, W.hb3]
    have hsyq : ((s - 1 - t : ℕ) : ℚ) = (s : ℚ) - 2 := by
      rw [ht_eq1]; have : s - 1 - 1 = s - 2 := by omega
      rw [this, Nat.cast_sub (by omega : 2 ≤ s)]; push_cast; ring
    have htq : (t : ℚ) = 1 := by exact_mod_cast ht_eq1
    rw [hsyq, htq] at hchain
    linarith only [hchain, hbi1, W.hr5_lo]

/-- Complete 5-priority greedy expansion step for `DeadLeaf3Tier`. -/
theorem deadLeaf3_step {G : SimpleGraph V} [DecidableRel G.Adj]
    {s : ℕ} (hs : 9 ≤ s) {T : Subgraph G} (hmin : ∀ v : V, v ∉ T.verts → s ≤ G.degree v)
    (W : DL3Weights s) (hT : IsGoodTree G T)
    (hmove : (∃ u ∈ leafFinset T, 2 ≤ extDeg G T u) ∨
      (∃ u ∈ leafFinset T, ∃ w : V, G.Adj u w ∧ w ∉ T.verts ∧ 2 ≤ extDeg G T w) ∨
      (∃ u ∈ leafFinset T, ∃ w y : V, G.Adj u w ∧ w ∉ T.verts ∧ G.Adj w y ∧ y ∉ T.verts ∧
        2 ≤ (G.neighborFinset y \ T.verts.toFinset).card)) :
    ∃ T' : Subgraph G, IsGoodTree G T' ∧
      T.verts ⊆ T'.verts ∧
      T.verts.toFinset.card < T'.verts.toFinset.card ∧
      phi3 G W.al W.b1 W.b2 W.b3 T' +
        (if T'.verts.toFinset = Finset.univ then 2 * (W.b1 + 2 * W.b2 + 3 * W.b3) else 0) ≤
        phi3 G W.al W.b1 W.b2 W.b3 T := by
  by_cases hp1 : ∃ u ∈ leafFinset T, 4 ≤ extDeg G T u
  · obtain ⟨u, huL, hge4⟩ := hp1; exact deadLeaf3_move1 W hT huL hge4
  · have hall_le3 : ∀ v ∈ leafFinset T, extDeg G T v ≤ 3 := fun v hv => by
      by_contra hgt; exact hp1 ⟨v, hv, by omega⟩
    by_cases hp2 : ∃ u ∈ leafFinset T, extDeg G T u = 3
    · obtain ⟨u, huL, heq3⟩ := hp2; exact deadLeaf3_move2 hs hmin W hT hall_le3 huL heq3
    · have hall_le2 : ∀ v ∈ leafFinset T, extDeg G T v ≤ 2 := fun v hv => by
        have h3 := hall_le3 v hv; by_contra hgt; exact hp2 ⟨v, hv, by omega⟩
      by_cases hp3 : ∃ u ∈ leafFinset T, extDeg G T u = 2
      · obtain ⟨u, huL, heq2⟩ := hp3; exact deadLeaf3_move3 hs hmin W hT hall_le2 huL heq2
      · have hall_le1 : ∀ v ∈ leafFinset T, extDeg G T v ≤ 1 := fun v hv => by
          have h2 := hall_le2 v hv; by_contra hgt; exact hp3 ⟨v, hv, by omega⟩
        by_cases hp4 : ∃ u ∈ leafFinset T, ∃ w : V, G.Adj u w ∧ w ∉ T.verts ∧ 2 ≤ extDeg G T w
        · obtain ⟨u, huL, w, huw, hwT, hw2⟩ := hp4
          exact deadLeaf3_move4 hs hmin W hT hall_le1 huL huw hwT hw2
        · rcases hmove with ⟨u, huL, h2⟩ | ⟨u, huL, w, huw, hwT, hw2⟩ | ⟨u, huL, w, y, huw, hwT, hwy, hyT, hy2⟩
          · exact False.elim (by have := hall_le1 u huL; omega)
          · exact False.elim (hp4 ⟨u, huL, w, huw, hwT, hw2⟩)
          · have hw_le1 : extDeg G T w ≤ 1 := by by_contra hgt; exact hp4 ⟨u, huL, w, huw, hwT, by omega⟩
            exact deadLeaf3_move5 hs hmin W hT hall_le1 huL huw hwT hw_le1 hwy hyT hy2

end WOWII190
