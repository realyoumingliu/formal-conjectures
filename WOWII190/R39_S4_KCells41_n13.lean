import WOWII190.R39_S4_KCells40
import WOWII190.R38_S4_KCells35

/-!
# `R39_S4_KCells41_n13.lean` — Unconditional closure of `hTdisc` at `Fintype.card V = 13`!

Main results (0 sorry, no `native_decide`, axioms ⊆ `{propext, Classical.choice, Quot.sound}`):

1. `s4w41_n13_k3_cds_contra` — Every `n = 13`, `k = 3` (`|T| = 4`, `|W| = 9`, `4` fibres) instance
   under `Ls G < 8` admits a connected dominating set of size `≤ 5 = 13 - 8`, contradicting
   `Ls G < 8` via `delZ_s4_cds_contra` (handles all 6 partitions of `9` into 4 positive parts:
   `(6,1,1,1)`, `(5,2,1,1)`, `(4,3,1,1)`, `(4,2,2,1)`, `(3,3,2,1)`, and `(3,2,2,2)`).
2. `s4w41_hTdisc_n13` — **Unconditional closure of the `hTdisc` socket at `Fintype.card V = 13`**:
   combines `s4w41_n13_k3_cds_contra` (`k = 3`), `s4w36_gap4` (`k = 4`, `R39_S4_KCells40`), and
   `s4w36_gap5` (`k = 5`, `R38_S4_KCells37`) via `s4w18_socket_of_hstar3`.
   Together with `s4w18_hcore_n11` (`n = 11`) and `s4w35_hTdisc_n12` (`n = 12`), `hTdisc` is now
   restricted to **`14 ≤ Fintype.card V`** (`n ∈ {14, 15, 16}` only)!
-/

noncomputable section

namespace WOWII190

open SimpleGraph Finset Classical
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma isDomSet_of_mem_or_adj_k41 (G : SimpleGraph V) [DecidableRel G.Adj] {D : Finset V}
    (h : ∀ v : V, v ∈ D ∨ ∃ d ∈ D, G.Adj d v) : IsDomSet G D := fun v => by
  rcases h v with hv | ⟨d, hd, hadj⟩
  · exact ⟨v, hv, Finset.mem_insert_self v _⟩
  · exact ⟨d, hd, Finset.mem_insert_of_mem ((G.mem_neighborFinset v d).mpr hadj.symm)⟩

omit [Fintype V] [DecidableEq V] in
private lemma isConnectedSet_singleton_k41 (G : SimpleGraph V) (x : V) :
    IsConnectedSet G {x} :=
  ⟨⟨x, Finset.mem_singleton_self x⟩, fun a ha b hb => by
    rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
    exact ⟨SimpleGraph.Walk.nil, fun w hw => by simpa using hw⟩⟩

omit [Fintype V] in
private lemma isConnectedSet_star_k41 (G : SimpleGraph V) (c : V) (A : Finset V)
    (hadj : ∀ a ∈ A, G.Adj c a) : IsConnectedSet G (insert c A) := by
  refine ⟨⟨c, Finset.mem_insert_self _ _⟩, fun x hx y hy => ?_⟩
  have hto : ∀ t ∈ insert c A, ReachIn G (insert c A) t c := fun t ht => by
    rcases Finset.mem_insert.mp ht with rfl | htA
    · exact ⟨SimpleGraph.Walk.nil, fun w hw => by simp at hw; rw [hw]; exact Finset.mem_insert_self _ _⟩
    · exact rIn_step G _ ht (Finset.mem_insert_self _ _) (hadj t htA).symm
  exact rIn_trans G _ (hto x hx) (rIn_symm G _ (hto y hy))

omit [Fintype V] in
private lemma exists_edge_leaving_k41 (G : SimpleGraph V) (hConn : G.Connected)
    (L : Finset V) {a b : V} (ha : a ∈ L) (hb : b ∉ L) :
    ∃ x ∈ L, ∃ t ∉ L, G.Adj x t := by
  obtain ⟨Wwalk⟩ := hConn a b
  have aux : ∀ {u v : V} (W : G.Walk u v), u ∈ L → v ∉ L → ∃ x ∈ L, ∃ t ∉ L, G.Adj x t := by
    intro u v W; induction W with
    | nil => intro hu hv; exact absurd hu hv
    | @cons u1 v1 w1 hadj _ ih =>
      intro hu1 hw1
      by_cases hv1 : v1 ∈ L
      · exact ih hv1 hw1
      · exact ⟨u1, hu1, v1, hv1, hadj⟩
  exact aux Wwalk ha hb

/-- **Unconditional 5-vertex CDS contradiction for `n = 13, |S| = 3`** under `Ls G < 8`. -/
theorem s4w41_n13_k3_cds_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hr : Fintype.card V = 13) (hLs : Ls G < 8)
    (S : Finset V) (hzS : z ∉ S) (hS3 : S.card = 3)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)) (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) : False := by
  classical
  let T : Finset V := S ∪ {z}
  let W : Finset V := Finset.univ \ T
  have hTcard : T.card = 4 := by
    dsimp only [T]; rw [Finset.union_comm, Finset.singleton_union, Finset.card_insert_of_notMem hzS, hS3]
  have hWcard : W.card = 9 := by
    dsimp only [W]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, hr, hTcard]
  have hzT : z ∈ T := Finset.mem_union_right _ (Finset.mem_singleton_self z)
  have hSsubT : S ⊆ T := Finset.subset_union_left
  have hWmem : ∀ x : V, x ∈ W ↔ x ≠ z ∧ x ∉ S := fun x => by
    simp only [W, T, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton, not_or, and_comm]
  have hS3_cast : S.card + 1 = 4 := by omega
  let g : {w : V // w ≠ z ∧ w ∉ S} → Fin 4 := fun w => Fin.cast hS3_cast (f w)
  have hg_surj : Function.Surjective g := fun i => by
    obtain ⟨w, hw⟩ := hf (Fin.cast hS3_cast.symm i)
    exact ⟨w, by dsimp [g]; rw [hw]; exact Fin.ext rfl⟩
  have hg_no : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → g u = g v := fun u v h => by
    dsimp [g]; rw [hno u v h]
  let F : Fin 4 → Finset V := fun i =>
    Finset.univ.filter (fun w : V => ∃ hw : w ≠ z ∧ w ∉ S, g ⟨w, hw⟩ = i)
  have hF_sub_W : ∀ i, F i ⊆ W := fun i w hw => (hWmem w).mpr (Finset.mem_filter.mp hw).2.1
  have hF_disj : ∀ i j : Fin 4, i ≠ j → Disjoint (F i) (F j) := fun i j hij => by
    rw [Finset.disjoint_left]; intro w hwi hwj
    exact hij ((Finset.mem_filter.mp hwi).2.2.symm.trans (Finset.mem_filter.mp hwj).2.2)
  have hF_biUnion : Finset.univ.biUnion F = W := by
    ext w; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, F, Finset.mem_filter, hWmem]
    exact ⟨fun ⟨_, hw, _⟩ => hw, fun hw => ⟨g ⟨w, hw⟩, hw, rfl⟩⟩
  have hF_ne : ∀ i : Fin 4, 1 ≤ (F i).card := fun i => by
    obtain ⟨⟨w, hw⟩, hgw⟩ := hg_surj i
    exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw, hgw⟩⟩
  have hF_sum : ∑ i : Fin 4, (F i).card = 9 := by
    rw [← Finset.card_biUnion (fun i _ j _ hij => hF_disj i j hij), hF_biUnion, hWcard]
  have hF_no_cross : ∀ i j : Fin 4, i ≠ j → ∀ a ∈ F i, ∀ b ∈ F j, ¬ G.Adj a b := by
    intro i j hij a ha b hb hab
    obtain ⟨haW, hga⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨hbW, hgb⟩ := (Finset.mem_filter.mp hb).2
    exact hij (hga.symm.trans ((hg_no ⟨a, haW⟩ ⟨b, hbW⟩ hab).trans hgb))
  -- For every `w ∈ F i`, `G.neighborFinset w ⊆ T ∪ (F i).erase w`.
  have hNw_sub : ∀ i : Fin 4, ∀ w ∈ F i, G.neighborFinset w ⊆ T ∪ (F i).erase w := by
    intro i w hw x hx
    have hwx : G.Adj w x := (G.mem_neighborFinset w x).mp hx
    by_cases hxT : x ∈ T
    · exact Finset.mem_union_left _ hxT
    · have hxW : x ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxT⟩
      obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp (hF_biUnion.symm ▸ hxW)
      have hij : i = j := by by_contra hne; exact hF_no_cross i j hne w hw x hxj hwx
      exact Finset.mem_union_right _
        (Finset.mem_erase.mpr ⟨fun h => G.loopless.irrefl w (h ▸ hwx), hij ▸ hxj⟩)
  -- For any singleton fibre `F i = {u}`, `G.neighborFinset u = T` (adjacent to ALL of `T`!).
  have hsing_allT : ∀ i : Fin 4, (F i).card = 1 → ∀ u ∈ F i, ∀ t ∈ T, G.Adj u t := by
    intro i h1 u hu t ht
    have herase : (F i).erase u = ∅ := by
      rw [← Finset.card_eq_zero, Finset.card_erase_of_mem hu, h1]
    have hsub : G.neighborFinset u ⊆ T := by
      have h := hNw_sub i u hu; rwa [herase, Finset.union_empty] at h
    have hu_nez : u ≠ z := ((hWmem u).mp (hF_sub_W i hu)).1
    have heq : G.neighborFinset u = T :=
      Finset.eq_of_subset_of_card_le hsub (by rw [G.card_neighborFinset_eq_degree, hTcard]; exact hrest u hu_nez)
    exact (G.mem_neighborFinset u t).mp (heq.symm ▸ ht)
  -- Split: does there exist a singleton fibre?
  by_cases hsing : ∃ i : Fin 4, (F i).card = 1
  · obtain ⟨is, his1⟩ := hsing
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp his1
    have huF : u ∈ F is := hu_eq ▸ Finset.mem_singleton_self u
    have huT : ∀ t ∈ T, G.Adj u t := hsing_allT is his1 u huF
    have hu_notT : u ∉ T := (Finset.mem_sdiff.mp (hF_sub_W is huF)).2
    -- Subcase 1a: `T` dominates ALL of `W` ⇒ `insert u T` is a 5-vertex CDS!
    by_cases hTdom : ∀ w ∈ W, ∃ t ∈ T, G.Adj t w
    · let D : Finset V := insert u T
      have hD_card : D.card ≤ 5 := by
        dsimp only [D]; rw [Finset.card_insert_of_notMem hu_notT, hTcard]
      refine delZ_s4_cds_contra G hLs (by omega) D (by omega) (isConnectedSet_star_k41 G u T huT)
        (isDomSet_of_mem_or_adj_k41 G fun v => ?_)
      by_cases hvT : v ∈ T
      · exact Or.inl (Finset.mem_insert_of_mem hvT)
      · obtain ⟨t, htT, htv⟩ := hTdom v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvT⟩)
        exact Or.inr ⟨t, Finset.mem_insert_of_mem htT, htv⟩
    · -- Subcase 1b: some `v ∈ W` has `N(v) ∩ T = ∅`!
      push Not at hTdom
      obtain ⟨v, hvW, hv_noT⟩ := hTdom
      obtain ⟨i0, _, hvF0⟩ := Finset.mem_biUnion.mp (hF_biUnion.symm ▸ hvW)
      have hv_sub_F0 : G.neighborFinset v ⊆ (F i0).erase v := fun x hx => by
        rcases Finset.mem_union.mp (hNw_sub i0 v hvF0 hx) with hxT | hxF
        · exact absurd ((G.mem_neighborFinset v x).mp hx).symm (hv_noT x hxT)
        · exact hxF
      have hv_nez : v ≠ z := ((hWmem v).mp hvW).1
      have hF0_ge5 : 5 ≤ (F i0).card := by
        have h1 := Finset.card_le_card hv_sub_F0
        rw [G.card_neighborFinset_eq_degree, Finset.card_erase_of_mem hvF0] at h1
        have h2 := hrest v hv_nez; omega
      have hsum_other : ∑ j ∈ Finset.univ.erase i0, (F j).card = 9 - (F i0).card := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)] at hF_sum; omega
      have hF0_le6 : (F i0).card ≤ 6 := by
        have hge3 : 3 ≤ ∑ j ∈ Finset.univ.erase i0, (F j).card := by
          calc 3 = (Finset.univ.erase i0).card := by rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
            _ = ∑ _j ∈ Finset.univ.erase i0, 1 := by simp
            _ ≤ ∑ j ∈ Finset.univ.erase i0, (F j).card := Finset.sum_le_sum fun j _ => hF_ne j
        omega
      -- Every other fibre `j ≠ i0` has size `≤ 2` (and `= 1` if `(F i0).card = 6`).
      have hother_le : ∀ j : Fin 4, j ≠ i0 → (F j).card ≤ 7 - (F i0).card := by
        intro j hj
        have hjm : j ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
        have hge2 : 2 ≤ ∑ l ∈ (Finset.univ.erase i0).erase j, (F l).card := by
          calc 2 = ((Finset.univ.erase i0).erase j).card := by
                rw [Finset.card_erase_of_mem hjm, Finset.card_erase_of_mem (Finset.mem_univ i0),
                    Finset.card_univ, Fintype.card_fin]
            _ = ∑ _l ∈ (Finset.univ.erase i0).erase j, 1 := by simp
            _ ≤ ∑ l ∈ (Finset.univ.erase i0).erase j, (F l).card := Finset.sum_le_sum fun l _ => hF_ne l
        rw [← Finset.add_sum_erase _ _ hjm] at hsum_other; omega
      -- Split on whether some neighbor `a0` of `v` in `F i0` is adjacent to `T`.
      by_cases hnbrT : ∃ a0 ∈ F i0, ∃ t0 ∈ T, G.Adj v a0 ∧ G.Adj a0 t0
      · obtain ⟨a0, ha0F, t0, ht0T, hva0, ha0t0⟩ := hnbrT
        let D4 : Finset V := insert v (insert a0 (insert t0 {u}))
        have hD4_conn : IsConnectedSet G D4 :=
          isConnectedSet_insert_of_adj G
            (isConnectedSet_insert_of_adj G
              (isConnectedSet_insert_of_adj G (isConnectedSet_singleton_k41 G u)
                (Finset.mem_singleton_self _) (huT t0 ht0T).symm)
              (Finset.mem_insert_self _ _) ha0t0)
            (Finset.mem_insert_self _ _) hva0
        have hD4_card : D4.card ≤ 4 := by
          dsimp only [D4]
          have h1 := Finset.card_insert_le v (insert a0 (insert t0 {u}))
          have h2 := Finset.card_insert_le a0 (insert t0 {u})
          have h3 := Finset.card_insert_le t0 {u}
          rw [Finset.card_singleton] at h3; omega
        have huD4 : u ∈ D4 := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        have ht0D4 : t0 ∈ D4 := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        have ha0D4 : a0 ∈ D4 := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        have hvD4 : v ∈ D4 := Finset.mem_insert_self _ _
        -- `D4` dominates `T` (via `u`), all singletons (via `t0`), and `closedN G v ∩ F i0` (size ≥ 5).
        have hdom_T_sing : ∀ x : V, x ∈ T ∨ (∃ j : Fin 4, (F j).card = 1 ∧ x ∈ F j) →
            x ∈ D4 ∨ ∃ d ∈ D4, G.Adj d x := by
          intro x hx
          rcases hx with hxT | ⟨j, hj1, hxj⟩
          · exact Or.inr ⟨u, huD4, huT x hxT⟩
          · exact Or.inr ⟨t0, ht0D4, (hsing_allT j hj1 x hxj t0 ht0T).symm⟩
        by_cases hF05 : (F i0).card = 5
        · -- `|F i0| = 5`: `v` dominates ALL of `F i0`, and there is a unique `2`-fibre `F j2`!
          have hv_dom_F0 : ∀ x ∈ F i0, x = v ∨ G.Adj v x := fun x hx => by
            by_cases hxv : x = v
            · exact Or.inl hxv
            · have heq : G.neighborFinset v = (F i0).erase v :=
                Finset.eq_of_subset_of_card_le hv_sub_F0
                  (by rw [G.card_neighborFinset_eq_degree, Finset.card_erase_of_mem hvF0, hF05]; exact hrest v hv_nez)
              have hxm : x ∈ G.neighborFinset v := by rw [heq]; exact Finset.mem_erase.mpr ⟨hxv, hx⟩
              exact Or.inr ((G.mem_neighborFinset v x).mp hxm)
          -- Sum of other 3 fibres = 4 ⇒ at most one has size 2; pick a common `T`-neighbor `t1` if it exists!
          have hex_t1 : ∃ t1 ∈ T, ∀ j : Fin 4, j ≠ i0 → ∀ x ∈ F j, G.Adj t1 x ∨ G.Adj t0 x := by
            by_cases h2 : ∃ j2 : Fin 4, j2 ≠ i0 ∧ (F j2).card = 2
            · obtain ⟨j2, hj2ne, hj2card⟩ := h2
              have hother1 : ∀ j : Fin 4, j ≠ i0 → j ≠ j2 → (F j).card = 1 := by
                intro j hji hjj2
                have hjm1 : j2 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hj2ne, Finset.mem_univ _⟩
                have hjm2 : j ∈ (Finset.univ.erase i0).erase j2 := Finset.mem_erase.mpr ⟨hjj2, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩⟩
                have hsum2 : ∑ l ∈ (Finset.univ.erase i0).erase j2, (F l).card = 2 := by
                  rw [← Finset.add_sum_erase _ _ hjm1] at hsum_other; omega
                obtain ⟨j3, hj3⟩ := Finset.card_pos.mp (by
                  rw [Finset.card_erase_of_mem hjm2, Finset.card_erase_of_mem hjm1,
                      Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]; omega :
                  0 < (((Finset.univ.erase i0).erase j2).erase j).card)
                have h3ge1 := hF_ne j3
                have h1ge1 := hF_ne j
                rw [← Finset.add_sum_erase _ _ hjm2] at hsum2
                have hle := Finset.single_le_sum (f := fun l => (F l).card) (fun _ _ => Nat.zero_le _) hj3
                omega
              obtain ⟨b1, b2, hb12, hF2eq⟩ := Finset.card_eq_two.mp hj2card
              have hb1F : b1 ∈ F j2 := hF2eq ▸ Finset.mem_insert_self _ _
              have hb2F : b2 ∈ F j2 := hF2eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
              have hN3 : ∀ b ∈ F j2, 3 ≤ (G.neighborFinset b ∩ T).card := by
                intro b hb
                have hsub : G.neighborFinset b ⊆ (G.neighborFinset b ∩ T) ∪ (F j2).erase b := fun x hx => by
                  rcases Finset.mem_union.mp (hNw_sub j2 b hb hx) with hxT | hxF
                  · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, hxT⟩)
                  · exact Finset.mem_union_right _ hxF
                have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
                rw [G.card_neighborFinset_eq_degree, Finset.card_erase_of_mem hb, hj2card] at h1
                have h2 := hrest b ((hWmem b).mp (hF_sub_W j2 hb)).1; omega
              have hcom : ((G.neighborFinset b1 ∩ T) ∩ (G.neighborFinset b2 ∩ T)).Nonempty := by
                apply Finset.card_pos.mp
                have hu := Finset.card_union_add_card_inter (G.neighborFinset b1 ∩ T) (G.neighborFinset b2 ∩ T)
                have hsubU : (G.neighborFinset b1 ∩ T) ∪ (G.neighborFinset b2 ∩ T) ⊆ T :=
                  Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
                have hle := Finset.card_le_card hsubU
                have ha := hN3 b1 hb1F; have hb := hN3 b2 hb2F; omega
              obtain ⟨t1, ht1⟩ := hcom
              have ht1a := Finset.mem_inter.mp ht1
              refine ⟨t1, (Finset.mem_inter.mp ht1a.1).2, fun j hj x hx => ?_⟩
              by_cases hjj2 : j = j2
              · rw [hjj2, hF2eq, Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with hx1 | hx2
                · exact Or.inl (hx1 ▸ ((G.mem_neighborFinset b1 t1).mp (Finset.mem_inter.mp ht1a.1).1).symm)
                · exact Or.inl (hx2 ▸ ((G.mem_neighborFinset b2 t1).mp (Finset.mem_inter.mp ht1a.2).1).symm)
              · exact Or.inr (hsing_allT j (hother1 j hj hjj2) x hx t0 ht0T).symm
            · push Not at h2
              refine ⟨t0, ht0T, fun j hj x hx => Or.inr (hsing_allT j ?_ x hx t0 ht0T).symm⟩
              have hle2 := hother_le j hj; have hge1 := hF_ne j; have hne2 := h2 j hj; omega
          obtain ⟨t1, ht1T, ht1dom⟩ := hex_t1
          let D : Finset V := insert t1 D4
          have hD_conn : IsConnectedSet G D := isConnectedSet_insert_of_adj G hD4_conn huD4 (huT t1 ht1T).symm
          have hD_card : D.card ≤ 5 := by dsimp only [D]; have := Finset.card_insert_le t1 D4; omega
          refine delZ_s4_cds_contra G hLs (by omega) D (by omega) hD_conn (isDomSet_of_mem_or_adj_k41 G fun x => ?_)
          by_cases hxT : x ∈ T
          · exact Or.inr ⟨u, Finset.mem_insert_of_mem huD4, huT x hxT⟩
          · have hxW : x ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxT⟩
            obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp (hF_biUnion.symm ▸ hxW)
            by_cases hji0 : j = i0
            · rcases hv_dom_F0 x (hji0 ▸ hxj) with rfl | hvx
              · exact Or.inl (Finset.mem_insert_of_mem hvD4)
              · exact Or.inr ⟨v, Finset.mem_insert_of_mem hvD4, hvx⟩
            · rcases ht1dom j hji0 x hxj with h1 | h0
              · exact Or.inr ⟨t1, Finset.mem_insert_self _ _, h1⟩
              · exact Or.inr ⟨t0, Finset.mem_insert_of_mem ht0D4, h0⟩
        · -- `|F i0| = 6`: all other fibres are singletons, and `|F i0 \ closedN G v| ≤ 1`!
          have hF06 : (F i0).card = 6 := by omega
          have hother1 : ∀ j : Fin 4, j ≠ i0 → (F j).card = 1 := fun j hj => by
            have := hother_le j hj; have := hF_ne j; omega
          by_cases hD4dom : ∀ x ∈ F i0, x ∈ D4 ∨ ∃ d ∈ D4, G.Adj d x
          · refine delZ_s4_cds_contra G hLs (by omega) D4 (by omega) hD4_conn (isDomSet_of_mem_or_adj_k41 G fun x => ?_)
            by_cases hxT : x ∈ T
            · exact hdom_T_sing x (Or.inl hxT)
            · have hxW : x ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxT⟩
              obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp (hF_biUnion.symm ▸ hxW)
              by_cases hji0 : j = i0
              · exact hD4dom x (hji0 ▸ hxj)
              · exact hdom_T_sing x (Or.inr ⟨j, hother1 j hji0, hxj⟩)
          · push Not at hD4dom
            obtain ⟨w, hwF0, hw_notD4, hw_noD4⟩ := hD4dom
            have hwv : w ≠ v := fun h => hw_notD4 (h ▸ hvD4)
            have hwa0 : w ≠ a0 := fun h => hw_notD4 (h ▸ ha0D4)
            have hw_notadj_v : ¬ G.Adj v w := fun h => hw_noD4 v hvD4 h
            have hw_notadj_a0 : ¬ G.Adj a0 w := fun h => hw_noD4 a0 ha0D4 h
            -- Every `x ∈ F i0` other than `w` IS adjacent to `v` or equals `v`!
            have hother_v : ∀ x ∈ F i0, x ≠ w → x = v ∨ G.Adj v x := by
              intro x hx hxw
              by_cases hxv : x = v
              · exact Or.inl hxv
              · have hsub : G.neighborFinset v ⊆ ((F i0).erase v).erase w := fun y hy =>
                  Finset.mem_erase.mpr ⟨fun hyw => hw_notadj_v (hyw ▸ (G.mem_neighborFinset v y).mp hy), hv_sub_F0 hy⟩
                have heq : G.neighborFinset v = ((F i0).erase v).erase w :=
                  Finset.eq_of_subset_of_card_le hsub (by
                    rw [G.card_neighborFinset_eq_degree, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hwv, hwF0⟩),
                        Finset.card_erase_of_mem hvF0, hF06]; exact hrest v hv_nez)
                have hxm : x ∈ G.neighborFinset v := by
                  rw [heq]; exact Finset.mem_erase.mpr ⟨hxw, Finset.mem_erase.mpr ⟨hxv, hx⟩⟩
                exact Or.inr ((G.mem_neighborFinset v x).mp hxm)
            -- `w` MUST have a neighbor `t1 ∈ T` (since `w ≁ v` and `w ≁ a0`, so `|N(w) ∩ F i0| ≤ 3 < 4`)!
            have hw_hasT : ∃ t1 ∈ T, G.Adj t1 w := by
              by_contra hno; push Not at hno
              have hsub : G.neighborFinset w ⊆ (((F i0).erase w).erase v).erase a0 := fun y hy => by
                rcases Finset.mem_union.mp (hNw_sub i0 w hwF0 hy) with hyT | hyF
                · exact absurd ((G.mem_neighborFinset w y).mp hy).symm (hno y hyT)
                · refine Finset.mem_erase.mpr ⟨fun h => hw_notadj_a0 (h ▸ ((G.mem_neighborFinset w y).mp hy).symm),
                    Finset.mem_erase.mpr ⟨fun h => hw_notadj_v (h ▸ ((G.mem_neighborFinset w y).mp hy).symm), hyF⟩⟩
              have h1 := Finset.card_le_card hsub
              have ha0_nev : a0 ≠ v := fun h => G.loopless.irrefl v (h ▸ hva0)
              rw [G.card_neighborFinset_eq_degree,
                  Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha0_nev, Finset.mem_erase.mpr ⟨hwa0.symm, ha0F⟩⟩),
                  Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hwv.symm, hvF0⟩),
                  Finset.card_erase_of_mem hwF0, hF06] at h1
              have h2 := hrest w ((hWmem w).mp (hF_sub_W i0 hwF0)).1; omega
            obtain ⟨t1, ht1T, ht1w⟩ := hw_hasT
            let D : Finset V := insert t1 D4
            have hD_conn : IsConnectedSet G D := isConnectedSet_insert_of_adj G hD4_conn huD4 (huT t1 ht1T).symm
            have hD_card : D.card ≤ 5 := by dsimp only [D]; have := Finset.card_insert_le t1 D4; omega
            refine delZ_s4_cds_contra G hLs (by omega) D (by omega) hD_conn (isDomSet_of_mem_or_adj_k41 G fun x => ?_)
            by_cases hxT : x ∈ T
            · exact Or.inr ⟨u, Finset.mem_insert_of_mem huD4, huT x hxT⟩
            · have hxW : x ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxT⟩
              obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp (hF_biUnion.symm ▸ hxW)
              by_cases hji0 : j = i0
              · by_cases hxw : x = w
                · exact Or.inr ⟨t1, Finset.mem_insert_self _ _, hxw ▸ ht1w⟩
                · rcases hother_v x (hji0 ▸ hxj) hxw with rfl | hvx
                  · exact Or.inl (Finset.mem_insert_of_mem hvD4)
                  · exact Or.inr ⟨v, Finset.mem_insert_of_mem hvD4, hvx⟩
              · exact Or.inr ⟨t0, Finset.mem_insert_of_mem ht0D4, (hsing_allT j (hother1 j hji0) x hxj t0 ht0T).symm⟩
      · -- No neighbor of `v` is adjacent to `T` ⇒ `F i0` has size 6, unique vertex `w ∉ closedN G v` connects `N[v]` to `T`!
        push Not at hnbrT
        let Lv : Finset V := closedN G v
        have hLv_sub : Lv ⊆ F i0 := Finset.insert_subset hvF0 (hv_sub_F0.trans (Finset.erase_subset v (F i0)))
        have hLv_ge5 : 5 ≤ Lv.card := by
          dsimp only [Lv, closedN]
          rw [Finset.card_insert_of_notMem (fun h => G.loopless.irrefl v ((G.mem_neighborFinset v v).mp h)),
              G.card_neighborFinset_eq_degree]
          have := hrest v hv_nez; omega
        have hu_notLv : u ∉ Lv := fun h => by
          have := hLv_sub h
          have heq : is = i0 := by
            by_contra hne; exact Finset.disjoint_left.mp (hF_disj is i0 hne) huF this
          have hcard_eq : (F is).card = (F i0).card := congrArg (fun i => (F i).card) heq
          omega
        -- By connectivity, there is an edge from `Lv` to `V \ Lv`.
        obtain ⟨a0, ha0Lv, w, hw_notLv, ha0w⟩ := exists_edge_leaving_k41 G hConn Lv (Finset.mem_insert_self v _) hu_notLv
        have ha0_nev : a0 ≠ v := fun h => hw_notLv (Finset.mem_insert_of_mem ((G.mem_neighborFinset v w).mpr (h ▸ ha0w)))
        have hva0 : G.Adj v a0 := (G.mem_neighborFinset v a0).mp ((Finset.mem_insert.mp ha0Lv).resolve_left ha0_nev)
        have ha0F0 : a0 ∈ F i0 := hLv_sub ha0Lv
        have hw_notT : w ∉ T := fun hwT => hnbrT a0 ha0F0 w hwT hva0 ha0w
        have hwF0 : w ∈ F i0 := by
          rcases Finset.mem_union.mp (hNw_sub i0 a0 ha0F0 ((G.mem_neighborFinset a0 w).mpr ha0w)) with hT | hF
          · exact absurd hT hw_notT
          · exact (Finset.mem_erase.mp hF).2
        have hF06 : (F i0).card = 6 := by
          have hsub : insert w Lv ⊆ F i0 := Finset.insert_subset hwF0 hLv_sub
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hw_notLv] at h1; omega
        have hF0_eq : F i0 = insert w Lv :=
          (Finset.eq_of_subset_of_card_le (Finset.insert_subset hwF0 hLv_sub)
            (by rw [Finset.card_insert_of_notMem hw_notLv]; omega)).symm
        have hother1 : ∀ j : Fin 4, j ≠ i0 → (F j).card = 1 := fun j hj => by
          have := hother_le j hj; have := hF_ne j; omega
        -- By connectivity from `F i0` to `u ∉ F i0`, `F i0` has an edge to `T`; only `w` can carry it!
        have hu_notF0 : u ∉ F i0 := fun h => by
          have heq : is = i0 := by by_contra hne; exact Finset.disjoint_left.mp (hF_disj is i0 hne) huF h
          have hcard_eq : (F is).card = (F i0).card := congrArg (fun i => (F i).card) heq
          omega
        obtain ⟨x, hxF0, t0, ht0_notF0, hxt0⟩ := exists_edge_leaving_k41 G hConn (F i0) hvF0 hu_notF0
        have ht0T : t0 ∈ T := by
          rcases Finset.mem_union.mp (hNw_sub i0 x hxF0 ((G.mem_neighborFinset x t0).mpr hxt0)) with hT | hF
          · exact hT
          · exact absurd (Finset.mem_erase.mp hF).2 ht0_notF0
        have hxw : x = w := by
          rw [hF0_eq, Finset.mem_insert] at hxF0
          rcases hxF0 with h | hxLv
          · exact h
          · exfalso
            rcases Finset.mem_insert.mp hxLv with rfl | hxN
            · exact hv_noT t0 ht0T hxt0.symm
            · exact hnbrT x (hLv_sub (Finset.mem_insert_of_mem hxN)) t0 ht0T
                ((G.mem_neighborFinset v x).mp hxN) hxt0
        have hwt0 : G.Adj w t0 := hxw ▸ hxt0
        -- Build the 5-vertex CDS `{v, a0, w, t0, u}`!
        let D : Finset V := insert v (insert a0 (insert w (insert t0 {u})))
        have hD_conn : IsConnectedSet G D :=
          isConnectedSet_insert_of_adj G
            (isConnectedSet_insert_of_adj G
              (isConnectedSet_insert_of_adj G
                (isConnectedSet_insert_of_adj G (isConnectedSet_singleton_k41 G u)
                  (Finset.mem_singleton_self _) (huT t0 ht0T).symm)
                (Finset.mem_insert_self _ _) hwt0)
              (Finset.mem_insert_self _ _) ha0w)
            (Finset.mem_insert_self _ _) hva0
        have hD_card : D.card ≤ 5 := by
          dsimp only [D]
          have h1 := Finset.card_insert_le v (insert a0 (insert w (insert t0 {u})))
          have h2 := Finset.card_insert_le a0 (insert w (insert t0 {u}))
          have h3 := Finset.card_insert_le w (insert t0 {u})
          have h4 := Finset.card_insert_le t0 {u}
          rw [Finset.card_singleton] at h4; omega
        refine delZ_s4_cds_contra G hLs (by omega) D (by omega) hD_conn (isDomSet_of_mem_or_adj_k41 G fun y => ?_)
        by_cases hyT : y ∈ T
        · exact Or.inr ⟨u, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))), huT y hyT⟩
        · have hyW : y ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyT⟩
          obtain ⟨j, _, hyj⟩ := Finset.mem_biUnion.mp (hF_biUnion.symm ▸ hyW)
          by_cases hji0 : j = i0
          · rw [hji0, hF0_eq, Finset.mem_insert] at hyj
            rcases hyj with rfl | hyLv
            · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
            · rcases Finset.mem_insert.mp hyLv with rfl | hyN
              · exact Or.inl (Finset.mem_insert_self _ _)
              · exact Or.inr ⟨v, Finset.mem_insert_self _ _, (G.mem_neighborFinset v y).mp hyN⟩
          · exact Or.inr ⟨t0, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))), (hsing_allT j (hother1 j hji0) y hyj t0 ht0T).symm⟩
  · -- Case 2: NO singleton fibre exists ⇒ every fibre has size in `{2, 3}`, pattern `(3, 2, 2, 2)`!
    push Not at hsing
    have hF_ge2 : ∀ i : Fin 4, 2 ≤ (F i).card := fun i => by have := hF_ne i; have := hsing i; omega
    have hF_le3 : ∀ i : Fin 4, (F i).card ≤ 3 := by
      intro i
      have hge6 : 6 ≤ ∑ j ∈ Finset.univ.erase i, (F j).card := by
        calc 6 = 3 * 2 := by norm_num
          _ = (Finset.univ.erase i).card * 2 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          _ = ∑ _j ∈ Finset.univ.erase i, 2 := by simp
          _ ≤ ∑ j ∈ Finset.univ.erase i, (F j).card := Finset.sum_le_sum fun j _ => hF_ge2 j
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hF_sum; omega
    -- Step 2.1: Every `y ∈ W` has at least one neighbor in `S`!
    have hW_hasS : ∀ y ∈ W, ∃ s ∈ S, G.Adj s y := by
      intro y hyW
      obtain ⟨j, _, hyj⟩ := Finset.mem_biUnion.mp (hF_biUnion.symm ▸ hyW)
      have hsub : G.neighborFinset y ⊆ (G.neighborFinset y ∩ S) ∪ ({z} ∪ (F j).erase y) := fun x hx => by
        rcases Finset.mem_union.mp (hNw_sub j y hyj hx) with hxT | hxF
        · rcases Finset.mem_union.mp hxT with hxS | hxz
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, hxS⟩)
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ hxz)
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ hxF)
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 := Finset.card_union_le ({z} : Finset V) ((F j).erase y)
      rw [G.card_neighborFinset_eq_degree] at h1
      rw [Finset.card_singleton, Finset.card_erase_of_mem hyj] at h2
      have h3 := hrest y ((hWmem y).mp hyW).1
      have h4 := hF_le3 j
      have hpos : 0 < (G.neighborFinset y ∩ S).card := by omega
      obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos
      exact ⟨s, (Finset.mem_inter.mp hs).2, ((G.mem_neighborFinset y s).mp (Finset.mem_inter.mp hs).1).symm⟩
    -- Step 2.2: At least 3 fibres have size 2 (6 vertices) > deg(z) ≤ 3 ⇒ some `x0 ∈ W` is adjacent to ALL of `S`!
    let I2 : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 => (F i).card = 2)
    have hI2_ge3 : 3 ≤ I2.card := by
      have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin 4)))
        (p := fun i => (F i).card = 2) (f := fun i => (F i).card)
      have hA : ∑ i ∈ I2, (F i).card = 2 * I2.card := by
        calc ∑ i ∈ I2, (F i).card = ∑ _i ∈ I2, 2 := Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
          _ = 2 * I2.card := by simp [mul_comm]
      have hB : 3 * (Finset.univ.filter (fun i : Fin 4 => (F i).card ≠ 2)).card ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin 4 => (F i).card ≠ 2), (F i).card := by
        calc 3 * (Finset.univ.filter (fun i : Fin 4 => (F i).card ≠ 2)).card
            = ∑ _i ∈ Finset.univ.filter (fun i : Fin 4 => (F i).card ≠ 2), 3 := by simp [mul_comm]
          _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin 4 => (F i).card ≠ 2), (F i).card :=
              Finset.sum_le_sum fun i hi => by have := hF_ge2 i; have := (Finset.mem_filter.mp hi).2; omega
      have hC := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 4)))
        (p := fun i => (F i).card = 2)
      rw [Finset.card_univ, Fintype.card_fin] at hC
      change I2.card + (Finset.univ.filter (fun i : Fin 4 => (F i).card ≠ 2)).card = 4 at hC
      change ∑ i ∈ I2, (F i).card + ∑ i ∈ Finset.univ.filter (fun i : Fin 4 => (F i).card ≠ 2), (F i).card =
        ∑ i : Fin 4, (F i).card at hsplit
      omega
    let W2 : Finset V := I2.biUnion F
    have hW2_ge6 : 6 ≤ W2.card := by
      dsimp only [W2]
      rw [Finset.card_biUnion (fun i _ j _ hij => hF_disj i j hij)]
      have hA : ∑ i ∈ I2, (F i).card = 2 * I2.card := by
        calc ∑ i ∈ I2, (F i).card = ∑ _i ∈ I2, 2 := Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
          _ = 2 * I2.card := by simp [mul_comm]
      omega
    have hex_x0 : ∃ x0 ∈ W2, ¬ G.Adj x0 z := by
      by_contra hno; push Not at hno
      have hsub : W2 ⊆ G.neighborFinset z := fun x hx => (G.mem_neighborFinset z x).mpr (hno x hx).symm
      have h1 := Finset.card_le_card hsub
      rw [G.card_neighborFinset_eq_degree] at h1; omega
    obtain ⟨x0, hx0W2, hx0_notz⟩ := hex_x0
    obtain ⟨i2, hi2, hx0F⟩ := Finset.mem_biUnion.mp hx0W2
    have hi2_card : (F i2).card = 2 := (Finset.mem_filter.mp hi2).2
    have hx0_allS : ∀ s ∈ S, G.Adj x0 s := by
      have hsub : G.neighborFinset x0 ⊆ (G.neighborFinset x0 ∩ S) ∪ (F i2).erase x0 := fun y hy => by
        rcases Finset.mem_union.mp (hNw_sub i2 x0 hx0F hy) with hyT | hyF
        · rcases Finset.mem_union.mp hyT with hyS | hyz
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hy, hyS⟩)
          · rw [Finset.mem_singleton.mp hyz] at hy
            exact absurd ((G.mem_neighborFinset x0 z).mp hy) hx0_notz
        · exact Finset.mem_union_right _ hyF
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [G.card_neighborFinset_eq_degree, Finset.card_erase_of_mem hx0F, hi2_card] at h1
      have h2 := hrest x0 ((hWmem x0).mp (hF_sub_W i2 hx0F)).1
      have heq : G.neighborFinset x0 ∩ S = S :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      intro s hs
      have hsm : s ∈ G.neighborFinset x0 ∩ S := heq.symm ▸ hs
      exact (G.mem_neighborFinset x0 s).mp (Finset.mem_inter.mp hsm).1
    -- Step 2.3: Pick ANY neighbor `w` of `z` (`G` connected): `{w, x0} ∪ S` (or `{z, x0} ∪ S`) is a 5-vertex CDS!
    have hx0_nez : x0 ≠ z := ((hWmem x0).mp (hF_sub_W i2 hx0F)).1
    obtain ⟨w, hzw⟩ : ∃ w : V, G.Adj z w := by
      obtain ⟨Wwalk⟩ := hConn z x0
      cases Wwalk with
      | nil => exact absurd rfl hx0_nez
      | @cons _ w' _ hadj _ => exact ⟨w', hadj⟩
    have hD0_conn : IsConnectedSet G (insert x0 S) := isConnectedSet_star_k41 G x0 S hx0_allS
    by_cases hwS : w ∈ S
    · let D : Finset V := insert z (insert x0 S)
      have hD_conn : IsConnectedSet G D :=
        isConnectedSet_insert_of_adj G hD0_conn (Finset.mem_insert_of_mem hwS) hzw
      have hD_card : D.card ≤ 5 := by
        dsimp only [D]
        have h1 := Finset.card_insert_le z (insert x0 S)
        have h2 := Finset.card_insert_le x0 S; omega
      refine delZ_s4_cds_contra G hLs (by omega) D (by omega) hD_conn (isDomSet_of_mem_or_adj_k41 G fun v => ?_)
      by_cases hvz : v = z
      · exact Or.inl (hvz ▸ Finset.mem_insert_self _ _)
      · by_cases hvS : v ∈ S
        · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvS))
        · obtain ⟨s, hsS, hsv⟩ := hW_hasS v ((hWmem v).mpr ⟨hvz, hvS⟩)
          exact Or.inr ⟨s, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hsS), hsv⟩
    · have hwz : w ≠ z := fun h => G.loopless.irrefl z (h ▸ hzw)
      obtain ⟨s1, hs1S, hs1w⟩ := hW_hasS w ((hWmem w).mpr ⟨hwz, hwS⟩)
      let D : Finset V := insert w (insert x0 S)
      have hD_conn : IsConnectedSet G D :=
        isConnectedSet_insert_of_adj G hD0_conn (Finset.mem_insert_of_mem hs1S) hs1w.symm
      have hD_card : D.card ≤ 5 := by
        dsimp only [D]
        have h1 := Finset.card_insert_le w (insert x0 S)
        have h2 := Finset.card_insert_le x0 S; omega
      refine delZ_s4_cds_contra G hLs (by omega) D (by omega) hD_conn (isDomSet_of_mem_or_adj_k41 G fun v => ?_)
      by_cases hvz : v = z
      · exact Or.inr ⟨w, Finset.mem_insert_self _ _, hvz ▸ hzw.symm⟩
      · by_cases hvS : v ∈ S
        · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvS))
        · obtain ⟨s, hsS, hsv⟩ := hW_hasS v ((hWmem v).mpr ⟨hvz, hvS⟩)
          exact Or.inr ⟨s, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hsS), hsv⟩

/-- **`hTdisc` socket at `Fintype.card V = 13`, UNCONDITIONALLY** (no `hstar3` input at all!):
combines `s4w41_n13_k3_cds_contra` (`k = 3`), `s4w36_gap4` (`k = 4`), and `s4w36_gap5` (`k = 5`). -/
theorem s4w41_hTdisc_n13 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 4 ≤ G.degree v)
    (hdz : G.degree z < 4) (hn1 : 11 ≤ Fintype.card V) (hn2 : Fintype.card V ≤ 16)
    (hLs : Ls G < 8) (h13 : Fintype.card V = 13) :
    ∀ (S : Finset V), z ∉ S → 3 ≤ S.card →
      ∀ (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1)), Function.Surjective f →
      (∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) →
      ¬ IsConnectedSet G (S ∪ {z}) → IsTraceable G := by
  refine s4w18_socket_of_hstar3 G hConn z hrest hdz hn1 hn2 hLs ?_
  intro S hzS hS3 hfib f hf hno hnc _h11
  by_cases hS3eq : S.card = 3
  · exact (s4w41_n13_k3_cds_contra G hConn z hrest hdz h13 hLs S hzS hS3eq f hf hno).elim
  · have hS5 : S.card ≤ 5 := by
      have h1 : ∑ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card = Fintype.card V - 1 - S.card :=
        delZ_s4_cutFiber_sum_card z S f hzS
      have h2 : S.card + 1 ≤ ∑ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card :=
        calc S.card + 1 = ∑ _i : Fin (S.card + 1), (1 : ℕ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; simp
          _ ≤ ∑ i : Fin (S.card + 1), (delZ_s4_cutFiber z S f i).card :=
              Finset.sum_le_sum fun i _ => Finset.card_pos.mpr (delZ_s4_cutFiber_nonempty z S f hf i)
      omega
    by_contra hcon
    have hno3 : S4W19NoStar3 G := by
      intro u v w huv huw hvw; by_contra hle; exact hcon ⟨u, v, w, huv, huw, hvw, by omega⟩
    rcases (by omega : S.card = 4 ∨ S.card = 5) with h4 | h5
    · exact s4w36_gap4 G hConn z hrest hdz S hzS h4 hfib f hf hno hnc h13 hno3
    · exact s4w36_gap5 G hConn z hrest hdz S hzS h5 hfib f hf hno hnc h13 hno3

#print axioms WOWII190.s4w41_n13_k3_cds_contra
#print axioms WOWII190.s4w41_hTdisc_n13

end WOWII190
