import WOWII190.DelZ_OneTough_Mid_S12

/-!
# `DelZ_OneTough_Mid_S11.lean` — `2 ≤ k ≤ s - 2` closure at `n ≤ 3s - 2` (0 sorry)
Closes ALL `2 ≤ k ≤ s - 2` for `n ≤ 3 * s - 2` (`s ≥ 10`, covering `s = 11, Δ ≤ 9, n ≤ 31`):
- If `n ≤ 3 * s - 3`: dispatches directly to `delZ_k_mid_close_le_3s_sub3`.
- If `n = 3 * s - 2`: `(k + 1) * (s - k) ≤ 3 * s - 3 - k` forces `k = 2 ∨ k = s - 2`
  with total excess `∑ ((F i).card - (s - k)) ≤ 1`. Hence at most ONE fiber `j₀` has size
  `s - k + 1`, and ALL other fibers have size `s - k` (every vertex in them is adj to `z` and all `S`).
  Picking `w₀` in a tight fiber and `v₀ ∈ F j₀` gives a 3-or-4 vertex CDS (`|D| + |R| ≤ 4 ≤ s - 2`)!
-/

namespace WOWII190
open SimpleGraph Finset Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma delZ_k_mid_close_le_3s_sub2 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s : ℕ} (hs : 10 ≤ s)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hn : Fintype.card V ≤ 3 * s - 2)
    (hLs : Ls G < 2 * (s : ℝ))
    (S : Finset V) (hzS : z ∉ S)
    (hSlo : 2 ≤ S.card) (hShi : S.card ≤ s - 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    False := by
  by_cases hle3 : Fintype.card V ≤ 3 * s - 3
  · exact delZ_k_mid_close_le_3s_sub3 G hConn z hs hrest hle3 hLs S hzS hSlo hShi f hf hno
  · have hneq : Fintype.card V = 3 * s - 2 := by omega
    let F : Fin (S.card + 1) → Finset V := fun i =>
      Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = i)
    have hF_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (S.card + 1))) F := fun i _ j _ hij =>
      Finset.disjoint_left.mpr fun w h1 h2 => by
        obtain ⟨_, e1⟩ := (mem_filter.mp h1).2; obtain ⟨_, e2⟩ := (mem_filter.mp h2).2
        exact hij (e1.symm.trans e2)
    have hF_un : (Finset.univ.biUnion F) ∪ insert z S = Finset.univ := by
      ext w; simp only [mem_union, mem_biUnion, mem_univ, true_and, mem_insert, iff_true]
      by_cases hwz : w = z
      · exact Or.inr (Or.inl hwz)
      · by_cases hwS : w ∈ S
        · exact Or.inr (Or.inr hwS)
        · exact Or.inl ⟨f ⟨w, hwz, hwS⟩, mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩, rfl⟩⟩
    have hF_disj_zS : Disjoint (Finset.univ.biUnion F) (insert z S) := Finset.disjoint_left.mpr fun w h1 h2 => by
      obtain ⟨_, _, hwF⟩ := mem_biUnion.mp h1
      obtain ⟨⟨hwz, hwS⟩, _⟩ := (mem_filter.mp hwF).2
      rcases mem_insert.mp h2 with rfl | hS; exact hwz rfl; exact hwS hS
    have hF_sum : ∑ i : Fin (S.card + 1), (F i).card = 3 * s - 3 - S.card := by
      have h := congrArg Finset.card hF_un
      rw [card_union_of_disjoint hF_disj_zS, card_biUnion hF_disj, card_insert_of_notMem hzS, card_univ] at h
      omega
    have hF_ge : ∀ i : Fin (S.card + 1), s - S.card ≤ (F i).card := fun i => by
      obtain ⟨⟨w, hwz, hwS⟩, hfw⟩ := hf i
      have hwi : w ∈ F i := mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩, hfw⟩
      have hsub : G.neighborFinset w ⊆ ((F i).erase w) ∪ insert z S := fun x hx => by
        have hadj := (G.mem_neighborFinset w x).mp hx
        by_cases hxz : x = z
        · exact mem_union_right _ (hxz ▸ mem_insert_self z S)
        · by_cases hxS : x ∈ S
          · exact mem_union_right _ (mem_insert_of_mem hxS)
          · exact mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
              (hno ⟨w, hwz, hwS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfw⟩⟩)
      have hdeg := hrest w hwz; rw [← G.card_neighborFinset_eq_degree] at hdeg
      have h1 := (card_le_card hsub).trans (card_union_le _ _)
      rw [card_erase_of_mem hwi, card_insert_of_notMem hzS] at h1
      have hpos : 1 ≤ (F i).card := card_pos.mpr ⟨w, hwi⟩
      omega
    have hmul_le : (S.card + 1) * (s - S.card) ≤ 3 * s - 3 - S.card := by
      calc (S.card + 1) * (s - S.card) = ∑ _i : Fin (S.card + 1), (s - S.card) := by simp
        _ ≤ ∑ i : Fin (S.card + 1), (F i).card := sum_le_sum fun i _ => hF_ge i
        _ = 3 * s - 3 - S.card := hF_sum
    have hS_ext : S.card = 2 ∨ S.card = s - 2 := by
      by_contra hno_ext; push Not at hno_ext
      have hk3 : (3 : ℤ) ≤ S.card := by omega
      have hks3 : (S.card : ℤ) ≤ s - 3 := by omega
      have hs10 : (10 : ℤ) ≤ s := by omega
      zify [show S.card ≤ s by omega, show S.card ≤ 3 * s - 3 by omega, show 3 ≤ 3 * s by omega] at hmul_le
      nlinarith
    have hprod_eq : (S.card + 1) * (s - S.card) = 3 * s - 4 - S.card := by
      rcases hS_ext with h2 | hs2
      · rw [h2]; omega
      · rw [hs2, show s - (s - 2) = 2 by omega]; omega
    have hex_sum : ∑ i : Fin (S.card + 1), ((F i).card - (s - S.card)) = 1 := by
      have hadd : ∑ i : Fin (S.card + 1), ((F i).card - (s - S.card) + (s - S.card)) = ∑ i : Fin (S.card + 1), (F i).card :=
        sum_congr rfl fun i _ => Nat.sub_add_cancel (hF_ge i)
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hadd; omega
    obtain ⟨j₀, _, hj₀_pos⟩ : ∃ j ∈ (Finset.univ : Finset (Fin (S.card + 1))), 0 < (F j).card - (s - S.card) := by
      by_contra hall; push Not at hall
      have : ∑ i : Fin (S.card + 1), ((F i).card - (s - S.card)) = 0 := sum_eq_zero fun i hi => by have := hall i hi; omega
      omega
    have hj₀_eq : (F j₀).card = s - S.card + 1 := by
      have hsplit := add_sum_erase Finset.univ (fun i : Fin (S.card + 1) => (F i).card - (s - S.card)) (mem_univ j₀)
      have := hF_ge j₀; omega
    have htight : ∀ i : Fin (S.card + 1), i ≠ j₀ → (F i).card = s - S.card := fun i hi => by
      have hsplit := add_sum_erase Finset.univ (fun k : Fin (S.card + 1) => (F k).card - (s - S.card)) (mem_univ j₀)
      have hrest0 : ∑ k ∈ Finset.univ.erase j₀, ((F k).card - (s - S.card)) = 0 := by omega
      have hki : (F i).card - (s - S.card) = 0 := (sum_eq_zero_iff.mp hrest0) i (mem_erase.mpr ⟨hi, mem_univ i⟩)
      have := hF_ge i; omega
    have htight_adj : ∀ i : Fin (S.card + 1), i ≠ j₀ → ∀ w ∈ F i, ∀ x ∈ insert z S, G.Adj w x := fun i hi w hwi => by
      obtain ⟨⟨hwz, hwS⟩, hfw⟩ := (mem_filter.mp hwi).2
      have hsub : G.neighborFinset w ⊆ ((F i).erase w) ∪ insert z S := fun x hx => by
        have hadj := (G.mem_neighborFinset w x).mp hx
        by_cases hxz : x = z
        · exact mem_union_right _ (hxz ▸ mem_insert_self z S)
        · by_cases hxS : x ∈ S
          · exact mem_union_right _ (mem_insert_of_mem hxS)
          · exact mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
              (hno ⟨w, hwz, hwS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfw⟩⟩)
      have hdisj : Disjoint ((F i).erase w) (insert z S) := Finset.disjoint_left.mpr fun x h1 h2 => by
        obtain ⟨⟨hxz, hxS⟩, _⟩ := (mem_filter.mp (mem_of_mem_erase h1)).2
        rcases mem_insert.mp h2 with rfl | hS; exact hxz rfl; exact hxS hS
      have hcard_rhs : (((F i).erase w) ∪ insert z S).card = s := by
        rw [card_union_of_disjoint hdisj, card_erase_of_mem hwi, card_insert_of_notMem hzS, htight i hi]; omega
      have hdeg := hrest w hwz; rw [← G.card_neighborFinset_eq_degree] at hdeg
      have heq : G.neighborFinset w = ((F i).erase w) ∪ insert z S := eq_of_subset_of_card_le hsub (by omega)
      intro x hx; exact (G.mem_neighborFinset w x).mp (heq ▸ mem_union_right _ hx)
    obtain ⟨i₀, hi₀⟩ := card_pos.mp (show 0 < (Finset.univ.erase j₀ : Finset (Fin (S.card + 1))).card by
      rw [card_erase_of_mem (mem_univ j₀), card_univ, Fintype.card_fin]; omega)
    have hi₀ne : i₀ ≠ j₀ := (mem_erase.mp hi₀).1
    obtain ⟨w₀, hw₀⟩ := card_pos.mp (by have := hF_ge i₀; omega : 0 < (F i₀).card)
    obtain ⟨v₀, hv₀⟩ := card_pos.mp (by omega : 0 < (F j₀).card)
    obtain ⟨⟨hv₀z, hv₀S⟩, hfv₀⟩ := (mem_filter.mp hv₀).2
    have hzw₀ : G.Adj w₀ z := htight_adj i₀ hi₀ne w₀ hw₀ z (mem_insert_self z S)
    have hv₀_sub : G.neighborFinset v₀ ⊆ ((F j₀).erase v₀) ∪ insert z S := fun x hx => by
      have hadj := (G.mem_neighborFinset v₀ x).mp hx
      by_cases hxz : x = z
      · exact mem_union_right _ (hxz ▸ mem_insert_self z S)
      · by_cases hxS : x ∈ S
        · exact mem_union_right _ (mem_insert_of_mem hxS)
        · exact mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
            (hno ⟨v₀, hv₀z, hv₀S⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfv₀⟩⟩)
    have hv₀_disj : Disjoint ((F j₀).erase v₀) (insert z S) := Finset.disjoint_left.mpr fun x h1 h2 => by
      obtain ⟨⟨hxz, hxS⟩, _⟩ := (mem_filter.mp (mem_of_mem_erase h1)).2
      rcases mem_insert.mp h2 with rfl | hS; exact hxz rfl; exact hxS hS
    have hv₀_rhs : (((F j₀).erase v₀) ∪ insert z S).card = s + 1 := by
      rw [card_union_of_disjoint hv₀_disj, card_erase_of_mem hv₀, card_insert_of_notMem hzS, hj₀_eq]; omega
    have hv₀_deg := hrest v₀ hv₀z; rw [← G.card_neighborFinset_eq_degree] at hv₀_deg
    have hv₀_miss : ((((F j₀).erase v₀) ∪ insert z S) \ G.neighborFinset v₀).card ≤ 1 := by
      rw [card_sdiff, inter_eq_left.mpr hv₀_sub]; omega
    by_cases hv₀z_adj : G.Adj v₀ z
    · let D : Finset V := {v₀, z, w₀}
      have hD_card : D.card ≤ 3 := by
        dsimp only [D]; have h1 := card_insert_le v₀ ({z, w₀} : Finset V); have h2 := card_insert_le z ({w₀} : Finset V); simp at h2; omega
      have hD_conn : (G.induce (D : Set V)).Connected :=
        connected_insert_of_adj G {z, w₀}
          (connected_insert_star G z {w₀} fun x hx => by rw [mem_singleton.mp hx]; exact hzw₀.symm)
          v₀ z (mem_insert_self _ _) hv₀z_adj.symm
      let R := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
      have hR_sub : R ⊆ (((F j₀).erase v₀) ∪ insert z S) \ G.neighborFinset v₀ := fun v hv => by
        have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2
        have hvno := (mem_filter.mp hv).2
        have hvFj : v ∈ F j₀ := by
          by_contra hvnotF
          by_cases hvz : v = z
          · exact hvnotD (hvz ▸ mem_insert_of_mem (mem_insert_self _ _))
          · by_cases hvS : v ∈ S
            · exact hvno w₀ (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))) (htight_adj i₀ hi₀ne w₀ hw₀ v (mem_insert_of_mem hvS))
            · let i := f ⟨v, hvz, hvS⟩
              have hine : i ≠ j₀ := fun h => hvnotF (mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvS⟩, h⟩)
              exact hvno z (mem_insert_of_mem (mem_insert_self _ _)) (htight_adj i hine v (mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvS⟩, rfl⟩) z (mem_insert_self z S)).symm
        have hvnev : v ≠ v₀ := fun h => hvnotD (h ▸ mem_insert_self _ _)
        exact mem_sdiff.mpr ⟨mem_union_left _ (mem_erase.mpr ⟨hvnev, hvFj⟩), fun h => hvno v₀ (mem_insert_self _ _) ((G.mem_neighborFinset v₀ v).mp h)⟩
      have hR_le1 : R.card ≤ 1 := (card_le_card hR_sub).trans hv₀_miss
      have habs := cds_absorption G hConn D ⟨v₀, mem_insert_self _ _⟩ hD_conn
      have h2s : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
      have hls : (2 * s : ℝ) ≤ Ls G := (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s).trans habs
      linarith
    · have hv₀_sub' : G.neighborFinset v₀ ⊆ ((F j₀).erase v₀) ∪ S := fun x hx => by
        rcases mem_union.mp (hv₀_sub hx) with h1 | h2
        · exact mem_union_left _ h1
        · rcases mem_insert.mp h2 with hxz | hxS
          · rw [hxz] at hx; exact absurd ((G.mem_neighborFinset v₀ z).mp hx) hv₀z_adj
          · exact mem_union_right _ hxS
      have hv₀_eq : G.neighborFinset v₀ = ((F j₀).erase v₀) ∪ S := by
        have hdj : Disjoint ((F j₀).erase v₀) S := hv₀_disj.mono_right (subset_insert z S)
        have hcr : (((F j₀).erase v₀) ∪ S).card = s := by rw [card_union_of_disjoint hdj, card_erase_of_mem hv₀, hj₀_eq]; omega
        exact eq_of_subset_of_card_le hv₀_sub' (by omega)
      obtain ⟨u₀, hu₀S⟩ := card_pos.mp (by omega : 0 < S.card)
      have hv₀u₀ : G.Adj v₀ u₀ := (G.mem_neighborFinset v₀ u₀).mp (hv₀_eq ▸ mem_union_right _ hu₀S)
      have hw₀u₀ : G.Adj w₀ u₀ := htight_adj i₀ hi₀ne w₀ hw₀ u₀ (mem_insert_of_mem hu₀S)
      let D : Finset V := {v₀, u₀, w₀, z}
      have hD_card : D.card ≤ 4 := by
        dsimp only [D]; have h1 := card_insert_le v₀ ({u₀, w₀, z} : Finset V); have h2 := card_insert_le u₀ ({w₀, z} : Finset V)
        have h3 := card_insert_le w₀ ({z} : Finset V); simp at h3; omega
      have hD_conn : (G.induce (D : Set V)).Connected :=
        connected_insert_of_adj G {u₀, w₀, z}
          (connected_insert_of_adj G {w₀, z}
            (connected_insert_star G w₀ {z} fun x hx => by rw [mem_singleton.mp hx]; exact hzw₀)
            u₀ w₀ (mem_insert_self _ _) hw₀u₀)
          v₀ u₀ (mem_insert_self _ _) hv₀u₀.symm
      have hR_empty : (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v) = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro v hv
        have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
        by_cases hvz : v = z
        · exact hvnotD (hvz ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
        · by_cases hvS : v ∈ S
          · exact hvno w₀ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) (htight_adj i₀ hi₀ne w₀ hw₀ v (mem_insert_of_mem hvS))
          · by_cases hvFj : v ∈ F j₀
            · have hvnev : v ≠ v₀ := fun h => hvnotD (h ▸ mem_insert_self _ _)
              exact hvno v₀ (mem_insert_self _ _) ((G.mem_neighborFinset v₀ v).mp (hv₀_eq ▸ mem_union_left _ (mem_erase.mpr ⟨hvnev, hvFj⟩)))
            · let i := f ⟨v, hvz, hvS⟩
              have hine : i ≠ j₀ := fun h => hvFj (mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvS⟩, h⟩)
              exact hvno z (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
                (htight_adj i hine v (mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvS⟩, rfl⟩) z (mem_insert_self z S)).symm
      have habs := cds_absorption G hConn D ⟨v₀, mem_insert_self _ _⟩ hD_conn
      have hR0 : ((Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)).card = 0 := by rw [hR_empty, card_empty]
      have h2s : 2 * s ≤ Fintype.card V - D.card - ((Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)).card := by omega
      have hls : (2 * s : ℝ) ≤ Ls G := (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - ((Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)).card : ℕ) : ℝ) by exact_mod_cast h2s).trans habs
      linarith

end WOWII190
