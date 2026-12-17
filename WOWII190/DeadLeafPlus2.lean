import WOWII190.DeadLeafUnified

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Strengthened 1-Tier Dead-Leaf Engine with `+2` Spanning Bonus (`DeadLeafPlus2.lean`, 0 sorry)
Proves that for `B = ∅`, the final move reaching a spanning tree adds at least `+2` to `deadLeafPsi`,
immediately yielding:
- `deadLeaf_ls_ge_ten_of_minDeg_five_18`: `δ(G) ≥ 5, n ≥ 18 ⇒ 10 ≤ Ls G`
- `deadLeaf_ls_ge_14_of_minDeg_seven_23`: `δ(G) ≥ 7, n ≥ 23 ⇒ 14 ≤ Ls G`
- `deadLeaf_ls_ge_16_of_minDeg_eight_26`: `δ(G) ≥ 8, n ≥ 26 ⇒ 16 ≤ Ls G`
-/

/-- Helper: when `addStarSub T x hx S hS_adj` is spanning, every new leaf `w ∈ S` is a dead leaf
disjoint from `deadLeafFinset T`. -/
private lemma deadLeaf_addStarSub_spanning {G : SimpleGraph V} [DecidableRel G.Adj]
    (T : Subgraph G) (x : V) (hx : x ∈ T.verts) (S : Finset V)
    (hS_disj : ∀ w ∈ S, w ∉ T.verts) (hS_adj : ∀ w ∈ S, G.Adj x w)
    (hx_not_dead : x ∉ deadLeafFinset T)
    (hsp : (addStarSub T x hx S hS_adj).IsSpanning) :
    (deadLeafFinset T).card + S.card ≤ (deadLeafFinset (addStarSub T x hx S hS_adj)).card := by
  have hD_sub := deadLeaf_subset_addStarSub G T x hx S hS_disj hS_adj hx_not_dead
  have hS_sub : S ⊆ deadLeafFinset (addStarSub T x hx S hS_adj) := by
    intro w hw
    rw [deadLeafFinset, Finset.mem_filter, leafFinset, Finset.mem_filter, Set.mem_toFinset]
    exact ⟨⟨Or.inr hw, addStarSub_degree_new G T x hx S hS_disj hS_adj hw⟩, fun u _ => hsp u⟩
  have hdisj : Disjoint (deadLeafFinset T) S := by
    rw [Finset.disjoint_left]
    intro w hwD hwS
    rw [deadLeafFinset, Finset.mem_filter, leafFinset, Finset.mem_filter, Set.mem_toFinset] at hwD
    exact hS_disj w hwS hwD.1.1
  have hle := Finset.card_le_card (Finset.union_subset hD_sub hS_sub)
  rwa [Finset.card_union_of_disjoint hdisj] at hle

/-- Strengthened 1-tier dead-leaf step (`B = ∅`): when `T'` reaches spanning, `Ψ(T') ≥ Ψ(T) + 2`.
Also preserves `T.verts ⊆ T'.verts` and `∀ v ∈ T.verts, T.degree v ≤ T'.degree v`. -/
lemma deadLeaf_step_plus2 (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    {s : ℕ} (hs : 4 ≤ s) (T : Subgraph G) (hmin : ∀ v : V, v ∉ T.verts → s ≤ G.degree v)
    (hT : IsTree T.coe) (hcard2 : 2 ≤ T.verts.toFinset.card)
    (hnotsp : ¬ T.IsSpanning) :
    ∃ T' : Subgraph G, IsTree T'.coe ∧
      T.verts ⊆ T'.verts ∧
      (∀ v ∈ T.verts, T.degree v ≤ T'.degree v) ∧
      T.verts.toFinset.card < T'.verts.toFinset.card ∧
      deadLeafPsi s ∅ T + (if T'.IsSpanning then 2 else 0) ≤ deadLeafPsi s ∅ T' := by
  by_cases hM1 : ∃ x ∈ T.verts, 2 ≤ T.degree x ∧ ∃ y : V, y ∉ T.verts ∧ G.Adj x y
  · obtain ⟨x, hx, hx_int, y, hy, hxy⟩ := hM1
    let S : Finset V := {y}
    have hS_card : S.card = 1 := Finset.card_singleton y
    have hS_disj : ∀ w ∈ S, w ∉ T.verts := fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hy
    have hS_adj : ∀ w ∈ S, G.Adj x w := fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hxy
    let T' := addStarSub T x hx S hS_adj
    have hx_not_dead : x ∉ deadLeafFinset T := fun h => by
      rw [deadLeafFinset, Finset.mem_filter, leafFinset, Finset.mem_filter] at h; omega
    have hT' := isTree_addStarSub G T hT x hx S hS_disj hS_adj
    have hV' : T'.verts.toFinset.card = T.verts.toFinset.card + 1 := by
      dsimp only [T']; rw [card_verts_addStarSub G T x hx S hS_disj hS_adj, hS_card]
    have hL' : (leafFinset T').card = (leafFinset T).card + 1 := by
      dsimp only [T']; rw [card_leaf_addStarSub_of_internal G T x hx hx_int S hS_disj hS_adj, hS_card]
    refine ⟨T', hT', fun _ h => Or.inl h, fun v hv => ?_, by omega, ?_⟩
    · by_cases hvx : v = x
      · subst hvx; have := addStarSub_degree_center G T v hx S hS_disj hS_adj; change T.degree v ≤ (addStarSub T v hx S hS_adj).degree v; omega
      · rw [addStarSub_degree_other G T x hx S hS_disj hS_adj hv hvx]
    unfold deadLeafPsi; simp only [Finset.empty_inter, Finset.card_empty, Nat.cast_zero, mul_zero, add_zero]
    have hsZ : (4 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs
    have hV'Z : (T'.verts.toFinset.card : ℤ) = (T.verts.toFinset.card : ℤ) + 1 := by exact_mod_cast hV'
    have hL'Z : ((leafFinset T').card : ℤ) = ((leafFinset T).card : ℤ) + 1 := by exact_mod_cast hL'
    split_ifs with hsp
    · have hD' := deadLeaf_addStarSub_spanning T x hx S hS_disj hS_adj hx_not_dead hsp
      have hD'Z : ((deadLeafFinset T).card : ℤ) + 1 ≤ ((deadLeafFinset T').card : ℤ) := by
        change (deadLeafFinset T).card + S.card ≤ (deadLeafFinset T').card at hD'
        rw [hS_card] at hD'; exact_mod_cast hD'
      rw [hV'Z, hL'Z]; linarith only [hsZ, hD'Z]
    · have hD' : (deadLeafFinset T).card ≤ (deadLeafFinset T').card :=
        Finset.card_le_card (deadLeaf_subset_addStarSub G T x hx S hS_disj hS_adj hx_not_dead)
      have hD'Z : ((deadLeafFinset T).card : ℤ) ≤ ((deadLeafFinset T').card : ℤ) := by exact_mod_cast hD'
      rw [hV'Z, hL'Z]; linarith only [hsZ, hD'Z]
  · by_cases hM2 : ∃ x ∈ T.verts, T.degree x = 1 ∧
        2 ≤ ((G.neighborFinset x).filter (fun w => w ∉ T.verts)).card
    · obtain ⟨x, hx, hx_leaf, hr⟩ := hM2
      let S := (G.neighborFinset x).filter (fun w => w ∉ T.verts)
      have hScard2 : 2 ≤ S.card := hr
      have hS_disj : ∀ w ∈ S, w ∉ T.verts := fun w hw => (Finset.mem_filter.mp hw).2
      have hS_adj : ∀ w ∈ S, G.Adj x w := fun w hw =>
        (G.mem_neighborFinset x w).mp (Finset.mem_filter.mp hw).1
      let T' := addStarSub T x hx S hS_adj
      have hx_not_dead : x ∉ deadLeafFinset T := by
        intro h; obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        rw [deadLeafFinset, Finset.mem_filter] at h; exact hS_disj w hw (h.2 w (hS_adj w hw))
      have hT' := isTree_addStarSub G T hT x hx S hS_disj hS_adj
      have hV' : T'.verts.toFinset.card = T.verts.toFinset.card + S.card :=
        card_verts_addStarSub G T x hx S hS_disj hS_adj
      have hL' : (leafFinset T').card + 1 = (leafFinset T).card + S.card :=
        card_leaf_addStarSub_of_leaf G T x hx hx_leaf S (by omega) hS_disj hS_adj
      refine ⟨T', hT', fun _ h => Or.inl h, fun v hv => ?_, by omega, ?_⟩
      · by_cases hvx : v = x
        · subst hvx; have := addStarSub_degree_center G T v hx S hS_disj hS_adj; change T.degree v ≤ (addStarSub T v hx S hS_adj).degree v; omega
        · rw [addStarSub_degree_other G T x hx S hS_disj hS_adj hv hvx]
      unfold deadLeafPsi; simp only [Finset.empty_inter, Finset.card_empty, Nat.cast_zero, mul_zero, add_zero]
      have hsZ : (4 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs
      have hrZ : (2 : ℤ) ≤ (S.card : ℤ) := by exact_mod_cast hScard2
      have hV'Z : (T'.verts.toFinset.card : ℤ) = (T.verts.toFinset.card : ℤ) + (S.card : ℤ) := by exact_mod_cast hV'
      have hL'Z : ((leafFinset T').card : ℤ) + 1 = ((leafFinset T).card : ℤ) + (S.card : ℤ) := by exact_mod_cast hL'
      split_ifs with hsp
      · have hD' := deadLeaf_addStarSub_spanning T x hx S hS_disj hS_adj hx_not_dead hsp
        have hD'Z : ((deadLeafFinset T).card : ℤ) + (S.card : ℤ) ≤ ((deadLeafFinset T').card : ℤ) := by
          exact_mod_cast hD'
        nlinarith only [hsZ, hrZ, hV'Z, hL'Z, hD'Z]
      · have hD' : (deadLeafFinset T).card ≤ (deadLeafFinset T').card :=
          Finset.card_le_card (deadLeaf_subset_addStarSub G T x hx S hS_disj hS_adj hx_not_dead)
        have hD'Z : ((deadLeafFinset T).card : ℤ) ≤ ((deadLeafFinset T').card : ℤ) := by exact_mod_cast hD'
        nlinarith only [hsZ, hrZ, hV'Z, hL'Z, hD'Z]
    · by_cases hM3 : ∃ x ∈ T.verts, T.degree x = 1 ∧ ∃ y : V, y ∉ T.verts ∧ G.Adj x y ∧
          3 ≤ ((G.neighborFinset y).filter (fun w => w ∉ T.verts)).card
      · obtain ⟨x, hx, hx_leaf, y, hy, hxy, hr⟩ := hM3
        let S1 : Finset V := {y}
        have hS1_card : S1.card = 1 := Finset.card_singleton y
        have hS1_disj : ∀ w ∈ S1, w ∉ T.verts := fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hy
        have hS1_adj : ∀ w ∈ S1, G.Adj x w := fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hxy
        let T1 := addStarSub T x hx S1 hS1_adj
        have hT1 := isTree_addStarSub G T hT x hx S1 hS1_disj hS1_adj
        have hy1 : y ∈ T1.verts := Or.inr (Finset.mem_singleton_self y)
        have hy_leaf1 : T1.degree y = 1 :=
          addStarSub_degree_new G T x hx S1 hS1_disj hS1_adj (Finset.mem_singleton_self y)
        let S2 := (G.neighborFinset y).filter (fun w => w ∉ T.verts)
        have hS2card3 : 3 ≤ S2.card := hr
        have hS2_disj : ∀ w ∈ S2, w ∉ T1.verts := by
          intro w hw
          have hw1 := (Finset.mem_filter.mp hw).1
          have hw2 := (Finset.mem_filter.mp hw).2
          have hwy : w ≠ y := ((G.mem_neighborFinset y w).mp hw1).ne.symm
          rintro (hT_mem | hS1_mem)
          · exact hw2 hT_mem
          · exact hwy (Finset.mem_singleton.mp hS1_mem)
        have hS2_adj : ∀ w ∈ S2, G.Adj y w := fun w hw =>
          (G.mem_neighborFinset y w).mp (Finset.mem_filter.mp hw).1
        let T' := addStarSub T1 y hy1 S2 hS2_adj
        have hT' := isTree_addStarSub G T1 hT1 y hy1 S2 hS2_disj hS2_adj
        have hx_not_dead : x ∉ deadLeafFinset T := fun h => by
          rw [deadLeafFinset, Finset.mem_filter] at h; exact hy (h.2 y hxy)
        have hy_not_dead1 : y ∉ deadLeafFinset T1 := by
          intro h; obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < S2.card)
          rw [deadLeafFinset, Finset.mem_filter] at h; exact hS2_disj w hw (h.2 w (hS2_adj w hw))
        have hV1 : T1.verts.toFinset.card = T.verts.toFinset.card + 1 := by
          dsimp only [T1]; rw [card_verts_addStarSub G T x hx S1 hS1_disj hS1_adj, hS1_card]
        have hV' : T'.verts.toFinset.card = T1.verts.toFinset.card + S2.card :=
          card_verts_addStarSub G T1 y hy1 S2 hS2_disj hS2_adj
        have hL1 : (leafFinset T1).card = (leafFinset T).card := by
          have h := card_leaf_addStarSub_of_leaf G T x hx hx_leaf S1 (by omega) hS1_disj hS1_adj
          dsimp only [T1]; omega
        have hL' : (leafFinset T').card + 1 = (leafFinset T1).card + S2.card :=
          card_leaf_addStarSub_of_leaf G T1 y hy1 hy_leaf1 S2 (by omega) hS2_disj hS2_adj
        have hD1 : (deadLeafFinset T).card ≤ (deadLeafFinset T1).card :=
          Finset.card_le_card (deadLeaf_subset_addStarSub G T x hx S1 hS1_disj hS1_adj hx_not_dead)
        refine ⟨T', hT', fun _ h => Or.inl (Or.inl h), fun v hv => ?_, by omega, ?_⟩
        · have h1 : T.degree v ≤ T1.degree v := by
            by_cases hvx : v = x
            · subst hvx; have := addStarSub_degree_center G T v hx S1 hS1_disj hS1_adj; change T.degree v ≤ (addStarSub T v hx S1 hS1_adj).degree v; omega
            · rw [addStarSub_degree_other G T x hx S1 hS1_disj hS1_adj hv hvx]
          have hvy : v ≠ y := fun heq => hy (heq ▸ hv)
          have h2 : T'.degree v = T1.degree v := addStarSub_degree_other G T1 y hy1 S2 hS2_disj hS2_adj (Or.inl hv) hvy
          omega
        unfold deadLeafPsi; simp only [Finset.empty_inter, Finset.card_empty, Nat.cast_zero, mul_zero, add_zero]
        have hsZ : (4 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs
        have hrZ : (3 : ℤ) ≤ (S2.card : ℤ) := by exact_mod_cast hS2card3
        have hV'Z : (T'.verts.toFinset.card : ℤ) = (T.verts.toFinset.card : ℤ) + 1 + (S2.card : ℤ) := by
          have : T'.verts.toFinset.card = T.verts.toFinset.card + 1 + S2.card := by omega
          exact_mod_cast this
        have hL'Z : ((leafFinset T').card : ℤ) + 1 = ((leafFinset T).card : ℤ) + (S2.card : ℤ) := by
          have : (leafFinset T').card + 1 = (leafFinset T).card + S2.card := by omega
          exact_mod_cast this
        split_ifs with hsp
        · have hD2 := deadLeaf_addStarSub_spanning T1 y hy1 S2 hS2_disj hS2_adj hy_not_dead1 hsp
          have hD'Z : ((deadLeafFinset T).card : ℤ) + (S2.card : ℤ) ≤ ((deadLeafFinset T').card : ℤ) := by
            have : (deadLeafFinset T).card + S2.card ≤ (deadLeafFinset T').card := by
              change (deadLeafFinset T1).card + S2.card ≤ (deadLeafFinset T').card at hD2; omega
            exact_mod_cast this
          nlinarith only [hsZ, hrZ, hV'Z, hL'Z, hD'Z]
        · have hD2 : (deadLeafFinset T1).card ≤ (deadLeafFinset T').card :=
            Finset.card_le_card (deadLeaf_subset_addStarSub G T1 y hy1 S2 hS2_disj hS2_adj hy_not_dead1)
          have hD'Z : ((deadLeafFinset T).card : ℤ) ≤ ((deadLeafFinset T').card : ℤ) := by
            exact_mod_cast (hD1.trans hD2)
          nlinarith only [hsZ, hrZ, hV'Z, hL'Z, hD'Z]
      · -- Move 4: B = ∅
        have hex_out : ∃ y0 : V, y0 ∉ T.verts := by
          by_contra hall; push Not at hall; exact hnotsp hall
        obtain ⟨y0, hy0⟩ := hex_out
        obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < T.verts.toFinset.card)
        rw [Set.mem_toFinset] at hx0
        let Q (ℓ : ℕ) : Prop :=
          ∃ u ∈ T.verts, ∃ w : V, w ∉ T.verts ∧ ∃ p : G.Walk u w, p.length = ℓ
        have hQex : ∃ ℓ, Q ℓ := by
          obtain ⟨p⟩ := hG x0 y0; exact ⟨p.length, x0, hx0, y0, hy0, p, rfl⟩
        let ℓ := Nat.find hQex
        obtain ⟨u1, hu1, w1, hw1, p1, hp1len⟩ := Nat.find_spec hQex
        have hQmin : ∀ ℓ' < ℓ, ¬ Q ℓ' := fun ℓ' hlt => Nat.find_min hQex hlt
        have hex_edge : ∃ x ∈ T.verts, ∃ y : V, y ∉ T.verts ∧ G.Adj x y := by
          cases p1 with
          | nil => exact absurd hu1 hw1
          | @cons _ z _ hadj rest =>
            by_cases hz : z ∈ T.verts
            · exact absurd ⟨z, hz, w1, hw1, rest, rfl⟩
                (hQmin rest.length (by simp at hp1len; omega))
            · exact ⟨u1, hu1, z, hz, hadj⟩
        obtain ⟨x, hx, y, hy, hxy⟩ := hex_edge
        have hx_pos : 1 ≤ T.degree x := tree_degree_pos_of_card_ge_two T hT hcard2 hx
        have hx_leaf : T.degree x = 1 := by
          by_contra hne1; exact hM1 ⟨x, hx, by omega, y, hy, hxy⟩
        let S : Finset V := {y}
        have hS_card : S.card = 1 := Finset.card_singleton y
        have hS_disj : ∀ w ∈ S, w ∉ T.verts := fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hy
        have hS_adj : ∀ w ∈ S, G.Adj x w := fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hxy
        let T' := addStarSub T x hx S hS_adj
        have hT' := isTree_addStarSub G T hT x hx S hS_disj hS_adj
        have hV' : T'.verts.toFinset.card = T.verts.toFinset.card + 1 := by
          dsimp only [T']; rw [card_verts_addStarSub G T x hx S hS_disj hS_adj, hS_card]
        have hL'eq : (leafFinset T').card = (leafFinset T).card := by
          have h := card_leaf_addStarSub_of_leaf G T x hx hx_leaf S (by omega) hS_disj hS_adj
          dsimp only [T']; omega
        have hx_not_dead : x ∉ deadLeafFinset T := fun h => by
          rw [deadLeafFinset, Finset.mem_filter] at h; exact hy (h.2 y hxy)
        have hD_sub : deadLeafFinset T ⊆ deadLeafFinset T' :=
          deadLeaf_subset_addStarSub G T x hx S hS_disj hS_adj hx_not_dead
        have hdegy : s ≤ G.degree y := hmin y hy
        have hout_le : ((G.neighborFinset y).filter (fun w => w ∉ T.verts)).card ≤ 2 := by
          by_contra hgt; exact hM3 ⟨x, hx, hx_leaf, y, hy, hxy, by omega⟩
        let K : Finset V := ((G.neighborFinset y) ∩ leafFinset T).erase x
        have hsub_y : G.neighborFinset y ⊆
            ((G.neighborFinset y).filter (fun w => w ∉ T.verts)) ∪ ((G.neighborFinset y) ∩ leafFinset T) := by
          intro w hw
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_inter]
          by_cases hwT : w ∈ T.verts
          · right; refine ⟨hw, ?_⟩
            rw [leafFinset, Finset.mem_filter, Set.mem_toFinset]; refine ⟨hwT, ?_⟩
            have hw_pos := tree_degree_pos_of_card_ge_two T hT hcard2 hwT
            by_contra hne1
            exact hM1 ⟨w, hwT, by omega, y, hy, ((G.mem_neighborFinset y w).mp hw).symm⟩
          · left; exact ⟨hw, hwT⟩
        have hx_in_KL : x ∈ (G.neighborFinset y) ∩ leafFinset T := by
          rw [Finset.mem_inter, G.mem_neighborFinset, leafFinset, Finset.mem_filter, Set.mem_toFinset]
          exact ⟨hxy.symm, hx, hx_leaf⟩
        have hK_disj : Disjoint (deadLeafFinset T) K := by
          rw [Finset.disjoint_left]; intro w hwD hwK
          rw [deadLeafFinset, Finset.mem_filter] at hwD
          have hwy : G.Adj y w :=
            (G.mem_neighborFinset y w).mp (Finset.mem_inter.mp (Finset.mem_erase.mp hwK).2).1
          exact hy (hwD.2 y hwy.symm)
        have hK_sub : K ⊆ deadLeafFinset T' := by
          intro w hwK
          have hwx : w ≠ x := (Finset.mem_erase.mp hwK).1
          have hwy : G.Adj y w :=
            (G.mem_neighborFinset y w).mp (Finset.mem_inter.mp (Finset.mem_erase.mp hwK).2).1
          have hwL := (Finset.mem_inter.mp (Finset.mem_erase.mp hwK).2).2
          rw [leafFinset, Finset.mem_filter, Set.mem_toFinset] at hwL
          rw [deadLeafFinset, Finset.mem_filter, leafFinset, Finset.mem_filter, Set.mem_toFinset]
          refine ⟨⟨Or.inl hwL.1, ?_⟩, ?_⟩
          · rw [addStarSub_degree_other G T x hx S hS_disj hS_adj hwL.1 hwx]; exact hwL.2
          · intro u hwu
            by_cases huT : u ∈ T.verts
            · exact Or.inl huT
            · by_cases huy : u = y
              · exact Or.inr (Finset.mem_singleton.mpr huy)
              · exfalso
                have hpair : {y, u} ⊆ (G.neighborFinset w).filter (fun z => z ∉ T.verts) := by
                  intro z hz; rw [Finset.mem_filter, G.mem_neighborFinset]
                  rcases Finset.mem_insert.mp hz with rfl | hz'
                  · exact ⟨hwy.symm, hy⟩
                  · rw [Finset.mem_singleton.mp hz']; exact ⟨hwu, huT⟩
                have hcard2' : 2 ≤ ((G.neighborFinset w).filter (fun z => z ∉ T.verts)).card := by
                  have := Finset.card_le_card hpair
                  rwa [Finset.card_pair (Ne.symm huy)] at this
                exact hM2 ⟨w, hwL.1, hwL.2, hcard2'⟩
        refine ⟨T', hT', fun _ h => Or.inl h, fun v hv => ?_, by omega, ?_⟩
        · by_cases hvx : v = x
          · subst hvx; have := addStarSub_degree_center G T v hx S hS_disj hS_adj; change T.degree v ≤ (addStarSub T v hx S hS_adj).degree v; omega
          · rw [addStarSub_degree_other G T x hx S hS_disj hS_adj hv hvx]
        unfold deadLeafPsi; simp only [Finset.empty_inter, Finset.card_empty, Nat.cast_zero, mul_zero, add_zero]
        have hsZ : (4 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs
        have hV'Z : (T'.verts.toFinset.card : ℤ) = (T.verts.toFinset.card : ℤ) + 1 := by exact_mod_cast hV'
        have hL'Z : ((leafFinset T').card : ℤ) = ((leafFinset T).card : ℤ) := by exact_mod_cast hL'eq
        split_ifs with hsp
        · have hout0 : ((G.neighborFinset y).filter (fun w => w ∉ T.verts)).card = 0 := by
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro w hw
            obtain ⟨hwN, hwT⟩ := Finset.mem_filter.mp hw
            rcases hsp w with hwT' | hwS
            · exact hwT hwT'
            · have hwy : w = y := Finset.mem_singleton.mp hwS
              subst hwy; exact G.loopless.irrefl w ((G.mem_neighborFinset w w).mp hwN)
          have hcard_KL : s ≤ ((G.neighborFinset y) ∩ leafFinset T).card := by
            have h1 := Finset.card_le_card hsub_y
            have h2 := Finset.card_union_le
              ((G.neighborFinset y).filter (fun w => w ∉ T.verts))
              ((G.neighborFinset y) ∩ leafFinset T)
            rw [G.card_neighborFinset_eq_degree] at h1; omega
          have hK_card : s - 1 ≤ K.card := by
            dsimp only [K]; rw [Finset.card_erase_of_mem hx_in_KL]; omega
          have hy_dead : y ∈ deadLeafFinset T' := by
            rw [deadLeafFinset, Finset.mem_filter, leafFinset, Finset.mem_filter, Set.mem_toFinset]
            exact ⟨⟨Or.inr (Finset.mem_singleton_self y),
              addStarSub_degree_new G T x hx S hS_disj hS_adj (Finset.mem_singleton_self y)⟩, fun u _ => hsp u⟩
          have hy_not_DK : y ∉ deadLeafFinset T ∪ K := by
            intro hmem
            rcases Finset.mem_union.mp hmem with hD | hK
            · rw [deadLeafFinset, Finset.mem_filter, leafFinset, Finset.mem_filter, Set.mem_toFinset] at hD
              exact hy hD.1.1
            · have := (Finset.mem_inter.mp (Finset.mem_erase.mp hK).2).1
              exact G.loopless.irrefl y ((G.mem_neighborFinset y y).mp this)
          have hD_inc : (deadLeafFinset T).card + s ≤ (deadLeafFinset T').card := by
            have hsub : insert y (deadLeafFinset T ∪ K) ⊆ deadLeafFinset T' :=
              Finset.insert_subset hy_dead (Finset.union_subset hD_sub hK_sub)
            have hle := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem hy_not_DK, Finset.card_union_of_disjoint hK_disj] at hle
            omega
          have hD'Z : ((deadLeafFinset T).card : ℤ) + (s : ℤ) ≤ ((deadLeafFinset T').card : ℤ) := by
            exact_mod_cast hD_inc
          rw [hV'Z, hL'Z]; linarith only [hsZ, hD'Z]
        · have hcard_KL : s - 2 ≤ ((G.neighborFinset y) ∩ leafFinset T).card := by
            have h1 := Finset.card_le_card hsub_y
            have h2 := Finset.card_union_le
              ((G.neighborFinset y).filter (fun w => w ∉ T.verts))
              ((G.neighborFinset y) ∩ leafFinset T)
            rw [G.card_neighborFinset_eq_degree] at h1; omega
          have hK_card : s - 3 ≤ K.card := by
            dsimp only [K]; rw [Finset.card_erase_of_mem hx_in_KL]; omega
          have hD_inc : (deadLeafFinset T).card + (s - 3) ≤ (deadLeafFinset T').card := by
            have hle := Finset.card_le_card (Finset.union_subset hD_sub hK_sub)
            rw [Finset.card_union_of_disjoint hK_disj] at hle; omega
          have hD'Z : ((deadLeafFinset T).card : ℤ) + ((s : ℤ) - 3) ≤ ((deadLeafFinset T').card : ℤ) := by
            have : (deadLeafFinset T).card + s ≤ (deadLeafFinset T').card + 3 := by omega
            omega
          rw [hV'Z, hL'Z]; linarith only [hsZ, hD'Z]

/-- **Tree-level `+2` Spanning Bonus Theorem (arbitrary root `v₀`)**:
If `deg(v₀) ≥ s ≥ 4`, every vertex outside `{v₀} ∪ N(v₀)` has degree `≥ s`, and `deg(v₀) + 1 < |V|`,
then `G` has a spanning tree `Tfin` in which `v₀` is internal (`2 ≤ Tfin.degree v₀`) and
`(s - 3) * (|V| + s - 1) + 2 ≤ (2s - 5) * |L(Tfin)|`. -/
theorem deadLeaf_plus2_spanning_tree (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) {s : ℕ} (hs : 4 ≤ s) (v₀ : V) (hd0 : s ≤ G.degree v₀)
    (hmin_out : ∀ v : V, v ≠ v₀ → ¬ G.Adj v₀ v → s ≤ G.degree v)
    (hnotsp0 : G.degree v₀ + 1 < Fintype.card V) :
    ∃ Tfin : Subgraph G, Tfin.IsSpanning ∧ IsTree Tfin.coe ∧ 2 ≤ Tfin.degree v₀ ∧
      ((s : ℤ) - 3) * ((Fintype.card V : ℤ) + (s : ℤ) - 1) + 2 ≤
        (2 * (s : ℤ) - 5) * ((leafFinset Tfin).card : ℤ) := by
  let Tbase : Subgraph G :=
    { verts := {v₀}, Adj := fun _ _ => False,
      adj_sub := fun h => False.elim h, edge_vert := fun h => False.elim h,
      symm := ⟨fun _ _ h => False.elim h⟩ }
  have hTbase : IsTree Tbase.coe := by
    haveI : Nonempty Tbase.verts := ⟨⟨v₀, rfl⟩⟩
    refine ⟨SimpleGraph.Connected.mk fun a b => ?_, fun _ p hp => ?_⟩
    · have ha : a = ⟨v₀, rfl⟩ := Subtype.ext a.2
      have hb : b = ⟨v₀, rfl⟩ := Subtype.ext b.2
      rw [ha, hb]
    · cases p with
      | nil => exact hp.ne_nil rfl
      | cons hadj _ => exact False.elim hadj
  let S0 := G.neighborFinset v₀
  have hS0_disj : ∀ w ∈ S0, w ∉ Tbase.verts := fun w hw hmem =>
    G.loopless.irrefl v₀ ((G.mem_neighborFinset v₀ w).mp hw |> fun h => hmem ▸ h)
  have hS0_adj : ∀ w ∈ S0, G.Adj v₀ w := fun w hw => (G.mem_neighborFinset v₀ w).mp hw
  let T0 := addStarSub Tbase v₀ rfl S0 hS0_adj
  have hT0 : IsTree T0.coe := isTree_addStarSub G Tbase hTbase v₀ rfl S0 hS0_disj hS0_adj
  have hv0_in0 : v₀ ∈ T0.verts := Or.inl rfl
  have hN0_in0 : ∀ w : V, G.Adj v₀ w → w ∈ T0.verts := fun w h => Or.inr ((G.mem_neighborFinset v₀ w).mpr h)
  have hdeg0_v0 : T0.degree v₀ = G.degree v₀ := by
    have hc := addStarSub_degree_center G Tbase v₀ rfl S0 hS0_disj hS0_adj
    have h0 : Tbase.degree v₀ = 0 := by
      change Fintype.card (Tbase.neighborSet v₀) = 0
      rw [Fintype.card_eq_zero_iff]; exact ⟨fun ⟨_, h⟩ => False.elim h⟩
    have hS0card : S0.card = G.degree v₀ := G.card_neighborFinset_eq_degree v₀
    have hc' : T0.degree v₀ = Tbase.degree v₀ + S0.card := by convert hc
    rw [hc', h0, hS0card, zero_add]
  have hV0 : T0.verts.toFinset.card = G.degree v₀ + 1 := by
    have hT0eq : T0.verts.toFinset = insert v₀ S0 := by ext u; simp [T0, addStarSub, Tbase]
    have hv0_not : v₀ ∉ S0 := fun h => G.loopless.irrefl v₀ ((G.mem_neighborFinset v₀ v₀).mp h)
    rw [hT0eq, Finset.card_insert_of_notMem hv0_not, G.card_neighborFinset_eq_degree]
  have hL0 : (leafFinset T0).card = G.degree v₀ := by
    have heq : leafFinset T0 = S0 := by
      ext v; simp only [leafFinset, Finset.mem_filter, Set.mem_toFinset]
      constructor
      · rintro ⟨hv | hv, hdeg_v⟩
        · have hv0' : v = v₀ := hv; rw [hv0'] at hdeg_v
          change T0.degree v₀ = 1 at hdeg_v; omega
        · exact hv
      · intro hv; exact ⟨Or.inr hv, addStarSub_degree_new G Tbase v₀ rfl S0 hS0_disj hS0_adj hv⟩
    rw [heq, G.card_neighborFinset_eq_degree]
  have hT0_notsp : ¬ T0.IsSpanning := by
    intro hsp
    have heq : T0.verts.toFinset = Finset.univ := by ext u; simp [hsp u]
    have hVc : T0.verts.toFinset.card = Fintype.card V := by rw [heq, Finset.card_univ]
    omega
  have hPsi0 : ((s : ℤ) - 3) * ((s : ℤ) - 1) ≤ deadLeafPsi s ∅ T0 := by
    unfold deadLeafPsi; simp only [Finset.empty_inter, Finset.card_empty, Nat.cast_zero, mul_zero, add_zero]
    have hsZ : (4 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs
    have hd0Z : (s : ℤ) ≤ (G.degree v₀ : ℤ) := by exact_mod_cast hd0
    have hV0Z : (T0.verts.toFinset.card : ℤ) = (G.degree v₀ : ℤ) + 1 := by exact_mod_cast hV0
    have hL0Z : ((leafFinset T0).card : ℤ) = (G.degree v₀ : ℤ) := by exact_mod_cast hL0
    have hD0Z : (0 : ℤ) ≤ ((deadLeafFinset T0).card : ℤ) := Nat.cast_nonneg _
    nlinarith only [hsZ, hd0Z, hV0Z, hL0Z, hD0Z]
  have hmin_of_sub : ∀ T : Subgraph G, T0.verts ⊆ T.verts →
      ∀ v : V, v ∉ T.verts → s ≤ G.degree v := by
    intro T hsub v hvT
    exact hmin_out v (fun heq => hvT (hsub (heq ▸ hv0_in0))) (fun hadj => hvT (hsub (hN0_in0 v hadj)))
  have hrun : ∀ (k : ℕ) (T : Subgraph G), IsTree T.coe → T0.verts ⊆ T.verts →
      2 ≤ T.degree v₀ → 2 ≤ T.verts.toFinset.card → ¬ T.IsSpanning →
      Fintype.card V - T.verts.toFinset.card ≤ k →
      ∃ Tfin : Subgraph G, Tfin.IsSpanning ∧ IsTree Tfin.coe ∧ 2 ≤ Tfin.degree v₀ ∧
        deadLeafPsi s ∅ T + 2 ≤ deadLeafPsi s ∅ Tfin := by
    intro k
    induction k with
    | zero =>
      intro T _ _ _ _ hnotsp hk
      exfalso; apply hnotsp; intro w; by_contra hw
      have hss : T.verts.toFinset ⊂ Finset.univ :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h =>
          hw (Set.mem_toFinset.mp (h ▸ Finset.mem_univ w))⟩
      have hlt : T.verts.toFinset.card < Fintype.card V := by simpa using Finset.card_lt_card hss
      omega
    | succ k ih =>
      intro T hT hsub hdegv0 hcard2 hnotsp hk
      obtain ⟨T', hT', hsub', hdeg_mono, hgt, hpsi⟩ :=
        deadLeaf_step_plus2 G hG hs T (hmin_of_sub T hsub) hT hcard2 hnotsp
      have hdegv0' : 2 ≤ T'.degree v₀ := le_trans hdegv0 (hdeg_mono v₀ (hsub hv0_in0))
      by_cases hsp' : T'.IsSpanning
      · rw [if_pos hsp'] at hpsi; exact ⟨T', hsp', hT', hdegv0', hpsi⟩
      · rw [if_neg hsp', add_zero] at hpsi
        obtain ⟨Tfin, hspfin, hTfin, hdegfin, hpsifin⟩ :=
          ih T' hT' (hsub.trans hsub') hdegv0' (by omega) hsp' (by omega)
        exact ⟨Tfin, hspfin, hTfin, hdegfin, by linarith⟩
  obtain ⟨Tfin, hspfin, hTfin, hdegfin, hpsifin⟩ :=
    hrun (Fintype.card V) T0 hT0 (Set.Subset.refl _) (by omega) (by omega) hT0_notsp (Nat.sub_le _ _)
  have hVfin : Tfin.verts.toFinset.card = Fintype.card V := by
    have : Tfin.verts.toFinset = Finset.univ := by ext u; simp [hspfin u]
    rw [this, Finset.card_univ]
  have hDfin : deadLeafFinset Tfin = leafFinset Tfin := by
    ext u; simp only [deadLeafFinset, Finset.mem_filter, and_iff_left_iff_imp]
    intro _ w _; exact hspfin w
  have htot : ((s : ℤ) - 3) * ((s : ℤ) - 1) + 2 ≤ deadLeafPsi s ∅ Tfin := by linarith
  unfold deadLeafPsi at htot
  simp only [Finset.empty_inter, Finset.card_empty, Nat.cast_zero, mul_zero, add_zero] at htot
  rw [hDfin, hVfin] at htot
  refine ⟨Tfin, hspfin, hTfin, hdegfin, ?_⟩
  linarith

/-- **Root-generalized `+2` Spanning Bonus Theorem**:
Works simultaneously for `δ(G) ≥ s` and `δ(G) < s` (rooting at a neighbor of `z`)! -/
theorem deadLeaf_ls_ge_two_s_of_plus2_root (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) {s : ℕ} (hs : 4 ≤ s) (v₀ : V) (hd0 : s ≤ G.degree v₀)
    (hmin_out : ∀ v : V, v ≠ v₀ → ¬ G.Adj v₀ v → s ≤ G.degree v)
    (hcard : (2 * (s : ℤ) - 5) * (2 * (s : ℤ) - 1) < ((s : ℤ) - 3) * ((Fintype.card V : ℤ) + (s : ℤ) - 1) + 2) :
    (2 * s : ℝ) ≤ Ls G := by
  by_cases hbig : 2 * s ≤ G.degree v₀
  · let Tbase : Subgraph G :=
      { verts := {v₀}, Adj := fun _ _ => False,
        adj_sub := fun h => False.elim h, edge_vert := fun h => False.elim h,
        symm := ⟨fun _ _ h => False.elim h⟩ }
    have hTbase : IsTree Tbase.coe := by
      haveI : Nonempty Tbase.verts := ⟨⟨v₀, rfl⟩⟩
      refine ⟨SimpleGraph.Connected.mk fun a b => ?_, fun _ p hp => ?_⟩
      · have ha : a = ⟨v₀, rfl⟩ := Subtype.ext a.2; have hb : b = ⟨v₀, rfl⟩ := Subtype.ext b.2; rw [ha, hb]
      · cases p with | nil => exact hp.ne_nil rfl | cons hadj _ => exact False.elim hadj
    let S0 := G.neighborFinset v₀
    have hS0_disj : ∀ w ∈ S0, w ∉ Tbase.verts := fun w hw hmem =>
      G.loopless.irrefl v₀ ((G.mem_neighborFinset v₀ w).mp hw |> fun h => hmem ▸ h)
    have hS0_adj : ∀ w ∈ S0, G.Adj v₀ w := fun w hw => (G.mem_neighborFinset v₀ w).mp hw
    let T0 := addStarSub Tbase v₀ rfl S0 hS0_adj
    have hT0 : IsTree T0.coe := isTree_addStarSub G Tbase hTbase v₀ rfl S0 hS0_disj hS0_adj
    have hL0 : (leafFinset T0).card = G.degree v₀ := by
      have heq : leafFinset T0 = S0 := by
        ext v; simp only [leafFinset, Finset.mem_filter, Set.mem_toFinset]
        constructor
        · rintro ⟨hv | hv, hdeg_v⟩
          · have hv0' : v = v₀ := hv; rw [hv0'] at hdeg_v
            have hc := addStarSub_degree_center G Tbase v₀ rfl S0 hS0_disj hS0_adj
            have h0 : Tbase.degree v₀ = 0 := by
              change Fintype.card (Tbase.neighborSet v₀) = 0
              rw [Fintype.card_eq_zero_iff]; exact ⟨fun ⟨_, h⟩ => False.elim h⟩
            have hS0card : S0.card = G.degree v₀ := G.card_neighborFinset_eq_degree v₀
            have hc' : T0.degree v₀ = Tbase.degree v₀ + S0.card := by convert hc
            change T0.degree v₀ = 1 at hdeg_v
            rw [hc', h0, hS0card, zero_add] at hdeg_v; omega
          · exact hv
        · intro hv; exact ⟨Or.inr hv, addStarSub_degree_new G Tbase v₀ rfl S0 hS0_disj hS0_adj hv⟩
      rw [heq, G.card_neighborFinset_eq_degree]
    have hle : (2 * s : ℝ) ≤ ((leafFinset T0).card : ℝ) := by rw [hL0]; exact_mod_cast hbig
    exact hle.trans (ls_ge_leaves_of_subtree G hG T0 hT0)
  · have hnotsp0 : G.degree v₀ + 1 < Fintype.card V := by
      by_contra hle
      have hsZ : (4 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs
      have hV_le : (Fintype.card V : ℤ) ≤ 2 * (s : ℤ) := by
        exact_mod_cast (show Fintype.card V ≤ 2 * s by omega)
      nlinarith
    obtain ⟨Tfin, _, hTfin, _, hbound⟩ :=
      deadLeaf_plus2_spanning_tree G hG hs v₀ hd0 hmin_out hnotsp0
    have hsZ : (4 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs
    have hL_gt : 2 * (s : ℤ) - 1 < ((leafFinset Tfin).card : ℤ) := by nlinarith only [hsZ, hbound, hcard]
    have hL_ge : (2 * s : ℝ) ≤ ((leafFinset Tfin).card : ℝ) := by
      have : 2 * s ≤ (leafFinset Tfin).card := by omega
      exact_mod_cast this
    exact hL_ge.trans (ls_ge_leaves_of_subtree G hG Tfin hTfin)

/-- **Master 1-Tier Dead-Leaf with `+2` Spanning Bonus (`δ(G) ≥ s`)**: -/
theorem deadLeaf_ls_ge_two_s_of_plus2 [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) {s : ℕ} (hs : 4 ≤ s) (hmin : ∀ v : V, s ≤ G.degree v)
    (hcard : (2 * (s : ℤ) - 5) * (2 * (s : ℤ) - 1) < ((s : ℤ) - 3) * ((Fintype.card V : ℤ) + (s : ℤ) - 1) + 2) :
    (2 * s : ℝ) ≤ Ls G :=
  deadLeaf_ls_ge_two_s_of_plus2_root G hG hs (Classical.arbitrary V) (hmin _) (fun v _ _ => hmin v) hcard

/-- **Master 1-Tier Dead-Leaf with `+2` Spanning Bonus (`δ(G) < s`, ZERO PENALTY!)**: -/
theorem deadLeaf_ls_ge_two_s_of_plus2_delZ [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) {s : ℕ} (hs : 4 ≤ s) (z : V) (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hcard : (2 * (s : ℤ) - 5) * (2 * (s : ℤ) - 1) < ((s : ℤ) - 3) * ((Fintype.card V : ℤ) + (s : ℤ) - 1) + 2) :
    (2 * s : ℝ) ≤ Ls G := by
  obtain ⟨y, hyz⟩ := exists_ne z
  obtain ⟨p⟩ := hG z y
  have hex_adj : ∃ v₀ : V, G.Adj v₀ z := by
    cases p with
    | nil => exact absurd rfl hyz
    | @cons _ w _ hadj _ => exact ⟨w, hadj.symm⟩
  obtain ⟨v₀, hv₀z⟩ := hex_adj
  have hv₀_ne : v₀ ≠ z := fun h => G.loopless.irrefl z (h ▸ hv₀z)
  exact deadLeaf_ls_ge_two_s_of_plus2_root G hG hs v₀ (hrest v₀ hv₀_ne)
    (fun v _ hnot => hrest v (fun heq => hnot (heq ▸ hv₀z))) hcard

/-- Immediate corollaries for `δ(G) ≥ s` (0 sorry!): -/
theorem deadLeaf_ls_ge_ten_of_minDeg_five_18 [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hmin : ∀ v : V, 5 ≤ G.degree v) (hcard : 18 ≤ Fintype.card V) :
    (10 : ℝ) ≤ Ls G := by
  have h := deadLeaf_ls_ge_two_s_of_plus2 G hG (s := 5) (by omega) hmin (by
    have hnZ : (18 : ℤ) ≤ (Fintype.card V : ℤ) := by exact_mod_cast hcard
    norm_num; linarith)
  norm_num at h; exact h

theorem deadLeaf_ls_ge_14_of_minDeg_seven_23 [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hmin : ∀ v : V, 7 ≤ G.degree v) (hcard : 23 ≤ Fintype.card V) :
    (14 : ℝ) ≤ Ls G := by
  have h := deadLeaf_ls_ge_two_s_of_plus2 G hG (s := 7) (by omega) hmin (by
    have hnZ : (23 : ℤ) ≤ (Fintype.card V : ℤ) := by exact_mod_cast hcard
    norm_num; linarith)
  norm_num at h; exact h

theorem deadLeaf_ls_ge_16_of_minDeg_eight_26 [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hmin : ∀ v : V, 8 ≤ G.degree v) (hcard : 26 ≤ Fintype.card V) :
    (16 : ℝ) ≤ Ls G := by
  have h := deadLeaf_ls_ge_two_s_of_plus2 G hG (s := 8) (by omega) hmin (by
    have hnZ : (26 : ℤ) ≤ (Fintype.card V : ℤ) := by exact_mod_cast hcard
    norm_num; linarith)
  norm_num at h; exact h

/-- Immediate corollaries for `δ(G) < s` (`∀ v ≠ z, s ≤ G.degree v`, ZERO PENALTY, 0 sorry!): -/
theorem deadLeaf_ls_ge_ten_of_delZ_five_18 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 5 ≤ G.degree v) (hcard : 18 ≤ Fintype.card V) :
    (10 : ℝ) ≤ Ls G := by
  have h := deadLeaf_ls_ge_two_s_of_plus2_delZ G hG (s := 5) (by omega) z hrest (by
    have hnZ : (18 : ℤ) ≤ (Fintype.card V : ℤ) := by exact_mod_cast hcard
    norm_num; linarith)
  norm_num at h; exact h

theorem deadLeaf_ls_ge_12_of_delZ_six_21 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 6 ≤ G.degree v) (hcard : 21 ≤ Fintype.card V) :
    (12 : ℝ) ≤ Ls G := by
  have h := deadLeaf_ls_ge_two_s_of_plus2_delZ G hG (s := 6) (by omega) z hrest (by
    have hnZ : (21 : ℤ) ≤ (Fintype.card V : ℤ) := by exact_mod_cast hcard
    norm_num; linarith)
  norm_num at h; exact h

theorem deadLeaf_ls_ge_14_of_delZ_seven_23 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 7 ≤ G.degree v) (hcard : 23 ≤ Fintype.card V) :
    (14 : ℝ) ≤ Ls G := by
  have h := deadLeaf_ls_ge_two_s_of_plus2_delZ G hG (s := 7) (by omega) z hrest (by
    have hnZ : (23 : ℤ) ≤ (Fintype.card V : ℤ) := by exact_mod_cast hcard
    norm_num; linarith)
  norm_num at h; exact h

theorem deadLeaf_ls_ge_16_of_delZ_eight_26 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 8 ≤ G.degree v) (hcard : 26 ≤ Fintype.card V) :
    (16 : ℝ) ≤ Ls G := by
  have h := deadLeaf_ls_ge_two_s_of_plus2_delZ G hG (s := 8) (by omega) z hrest (by
    have hnZ : (26 : ℤ) ≤ (Fintype.card V : ℤ) := by exact_mod_cast hcard
    norm_num; linarith)
  norm_num at h; exact h

/-- **`δ(G) ≥ 5` & `N ≥ 16` ⟹ `9 ≤ Ls`** (P0, the `s = 4`/`s = 5` window bridge).
    Route: root at `v₀`; if `9 ≤ degree v₀` a single star already gives 9 leaves; otherwise
    `degree v₀ ≤ 8`, so `degree v₀ + 1 ≤ 9 < 16 ≤ N` and the `+2` spanning-tree bonus gives
    `2·N + 10 ≤ 5·|L|`, hence `9 ≤ |L| ≤ Ls`. -/
theorem deadLeaf_ls_ge_nine_of_minDeg_five_16 [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hmin : ∀ v : V, 5 ≤ G.degree v) (hcard : 16 ≤ Fintype.card V) :
    (9 : ℝ) ≤ Ls G := by
  let v₀ : V := Classical.arbitrary V
  by_cases hbig : 9 ≤ G.degree v₀
  · let Tbase : Subgraph G :=
      { verts := {v₀}, Adj := fun _ _ => False,
        adj_sub := fun h => False.elim h, edge_vert := fun h => False.elim h,
        symm := ⟨fun _ _ h => False.elim h⟩ }
    have hTbase : IsTree Tbase.coe := by
      haveI : Nonempty Tbase.verts := ⟨⟨v₀, rfl⟩⟩
      refine ⟨SimpleGraph.Connected.mk fun a b => ?_, fun _ p hp => ?_⟩
      · have ha : a = ⟨v₀, rfl⟩ := Subtype.ext a.2; have hb : b = ⟨v₀, rfl⟩ := Subtype.ext b.2; rw [ha, hb]
      · cases p with | nil => exact hp.ne_nil rfl | cons hadj _ => exact False.elim hadj
    let S0 := G.neighborFinset v₀
    have hS0_disj : ∀ w ∈ S0, w ∉ Tbase.verts := fun w hw hmem =>
      G.loopless.irrefl v₀ ((G.mem_neighborFinset v₀ w).mp hw |> fun h => hmem ▸ h)
    have hS0_adj : ∀ w ∈ S0, G.Adj v₀ w := fun w hw => (G.mem_neighborFinset v₀ w).mp hw
    let T0 := addStarSub Tbase v₀ rfl S0 hS0_adj
    have hT0 : IsTree T0.coe := isTree_addStarSub G Tbase hTbase v₀ rfl S0 hS0_disj hS0_adj
    have hL0 : (leafFinset T0).card = G.degree v₀ := by
      have heq : leafFinset T0 = S0 := by
        ext v; simp only [leafFinset, Finset.mem_filter, Set.mem_toFinset]
        constructor
        · rintro ⟨hv | hv, hdeg_v⟩
          · have hv0' : v = v₀ := hv; rw [hv0'] at hdeg_v
            have hc := addStarSub_degree_center G Tbase v₀ rfl S0 hS0_disj hS0_adj
            have h0 : Tbase.degree v₀ = 0 := by
              change Fintype.card (Tbase.neighborSet v₀) = 0
              rw [Fintype.card_eq_zero_iff]; exact ⟨fun ⟨_, h⟩ => False.elim h⟩
            have hS0card : S0.card = G.degree v₀ := G.card_neighborFinset_eq_degree v₀
            have hc' : T0.degree v₀ = Tbase.degree v₀ + S0.card := by convert hc
            change T0.degree v₀ = 1 at hdeg_v
            rw [hc', h0, hS0card, zero_add] at hdeg_v; omega
          · exact hv
        · intro hv; exact ⟨Or.inr hv, addStarSub_degree_new G Tbase v₀ rfl S0 hS0_disj hS0_adj hv⟩
      rw [heq, G.card_neighborFinset_eq_degree]
    have hle : (9 : ℝ) ≤ ((leafFinset T0).card : ℝ) := by rw [hL0]; exact_mod_cast hbig
    exact hle.trans (ls_ge_leaves_of_subtree G hG T0 hT0)
  · have hdeg_le8 : G.degree v₀ ≤ 8 := by omega
    have hnotsp0 : G.degree v₀ + 1 < Fintype.card V := by omega
    have hd0 : 5 ≤ G.degree v₀ := hmin v₀
    have hmin_out : ∀ v : V, v ≠ v₀ → ¬ G.Adj v₀ v → 5 ≤ G.degree v := fun v _ _ => hmin v
    obtain ⟨Tfin, _, hTfin, _, hbound⟩ :=
      deadLeaf_plus2_spanning_tree G hG (by omega : 4 ≤ 5) v₀ hd0 hmin_out hnotsp0
    have hL_ge : (9 : ℝ) ≤ ((leafFinset Tfin).card : ℝ) := by
      have hbound5 : 2 * (Fintype.card V : ℤ) + 10 ≤ 5 * ((leafFinset Tfin).card : ℤ) := by
        norm_num at hbound; linarith
      have hN : (16 : ℤ) ≤ (Fintype.card V : ℤ) := by exact_mod_cast hcard
      have hL_int : 9 ≤ (leafFinset Tfin).card := by
        have : 42 ≤ 5 * ((leafFinset Tfin).card : ℤ) := by nlinarith
        have : 42 ≤ 5 * (leafFinset Tfin).card := by exact_mod_cast this
        omega
      exact_mod_cast hL_int
    exact hL_ge.trans (ls_ge_leaves_of_subtree G hG Tfin hTfin)

end WOWII190
