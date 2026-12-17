import WOWII190.DelZ_OneTough_S13

/-!
# `DelZ_OneTough_Mid_S12.lean` — `2 ≤ k ≤ s - 2` closure at `n ≤ 3s - 3` (0 sorry)
Closes ALL `2 ≤ k ≤ s - 2` for `n ≤ 3 * s - 3` (`s ≥ 10`, in particular `s = 12, Δ ≤ 9, n ≤ 33`):
- If `n < 3 * s - 3`: dispatches directly to `delZ_k_mid_absurd_s10`.
- If `n = 3 * s - 3`: `(k + 1) * (s - k) ≤ 3 * s - 4 - k` forces `k = 2 ∨ k = s - 2`
  with equality on every fiber (`(F i).card = s - k`). Then every `w ∉ insert z S` is
  adjacent to `z` and all of `S`, so `D = {z, w₀}` is a 2-vertex CDS giving `Ls G ≥ 3s - 5 ≥ 2s`!
-/

namespace WOWII190
open SimpleGraph Finset Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma delZ_k_mid_close_le_3s_sub3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s : ℕ} (hs : 10 ≤ s)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hn : Fintype.card V ≤ 3 * s - 3)
    (hLs : Ls G < 2 * (s : ℝ))
    (S : Finset V) (hzS : z ∉ S)
    (hSlo : 2 ≤ S.card) (hShi : S.card ≤ s - 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    False := by
  by_cases hlt : Fintype.card V < 3 * s - 3
  · exact delZ_k_mid_absurd_s10 G z hs hrest hlt S hzS hSlo hShi f hf hno
  · have hneq : Fintype.card V = 3 * s - 3 := by omega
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
    have hF_sum : ∑ i : Fin (S.card + 1), (F i).card = 3 * s - 4 - S.card := by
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
    have hmul_le : (S.card + 1) * (s - S.card) ≤ 3 * s - 4 - S.card := by
      calc (S.card + 1) * (s - S.card) = ∑ _i : Fin (S.card + 1), (s - S.card) := by simp
        _ ≤ ∑ i : Fin (S.card + 1), (F i).card := sum_le_sum fun i _ => hF_ge i
        _ = 3 * s - 4 - S.card := hF_sum
    have hprod_eq : (S.card + 1) * (s - S.card) = 3 * s - 4 - S.card := by
      zify [show S.card ≤ s by omega, show S.card ≤ 3 * s - 4 by omega, show 4 ≤ 3 * s by omega] at hmul_le ⊢
      have hk2 : (2 : ℤ) ≤ S.card := by omega
      have hks : (S.card : ℤ) ≤ s - 2 := by omega
      nlinarith
    have hF_eq : ∀ i : Fin (S.card + 1), (F i).card = s - S.card := fun i => by
      by_contra hne
      have hgt : s - S.card + 1 ≤ (F i).card := by have := hF_ge i; omega
      have hsplit := add_sum_erase Finset.univ (fun j : Fin (S.card + 1) => (F j).card) (mem_univ i)
      have hrest_sum : S.card * (s - S.card) ≤ ∑ j ∈ Finset.univ.erase i, (F j).card := by
        calc S.card * (s - S.card) = ∑ _j ∈ Finset.univ.erase i, (s - S.card) := by
              rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, smul_eq_mul]; simp
          _ ≤ ∑ j ∈ Finset.univ.erase i, (F j).card := sum_le_sum fun j _ => hF_ge j
      have : (S.card + 1) * (s - S.card) = S.card * (s - S.card) + (s - S.card) := by ring
      omega
    have hall_adj : ∀ w : V, w ≠ z → w ∉ S → ∀ x ∈ insert z S, G.Adj w x := fun w hwz hwS => by
      let i := f ⟨w, hwz, hwS⟩
      have hwi : w ∈ F i := mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩, rfl⟩
      have hsub : G.neighborFinset w ⊆ ((F i).erase w) ∪ insert z S := fun x hx => by
        have hadj := (G.mem_neighborFinset w x).mp hx
        by_cases hxz : x = z
        · exact mem_union_right _ (hxz ▸ mem_insert_self z S)
        · by_cases hxS : x ∈ S
          · exact mem_union_right _ (mem_insert_of_mem hxS)
          · exact mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
              (hno ⟨w, hwz, hwS⟩ ⟨x, hxz, hxS⟩ hadj).symm⟩⟩)
      have hdisj : Disjoint ((F i).erase w) (insert z S) := Finset.disjoint_left.mpr fun x h1 h2 => by
        obtain ⟨⟨hxz, hxS⟩, _⟩ := (mem_filter.mp (mem_of_mem_erase h1)).2
        rcases mem_insert.mp h2 with rfl | hS; exact hxz rfl; exact hxS hS
      have hcard_rhs : (((F i).erase w) ∪ insert z S).card = s := by
        rw [card_union_of_disjoint hdisj, card_erase_of_mem hwi, card_insert_of_notMem hzS, hF_eq i]; omega
      have hdeg := hrest w hwz; rw [← G.card_neighborFinset_eq_degree] at hdeg
      have heq : G.neighborFinset w = ((F i).erase w) ∪ insert z S := eq_of_subset_of_card_le hsub (by omega)
      intro x hx; exact (G.mem_neighborFinset w x).mp (heq ▸ mem_union_right _ hx)
    obtain ⟨⟨w₀, hw₀z, hw₀S⟩, _⟩ := hf ⟨0, Nat.succ_pos _⟩
    let D : Finset V := {z, w₀}
    have hD_card : D.card ≤ 2 := (card_insert_le z {w₀}).trans (by simp)
    have hzw₀ : G.Adj w₀ z := hall_adj w₀ hw₀z hw₀S z (mem_insert_self z S)
    have hD_conn : (G.induce (D : Set V)).Connected :=
      connected_insert_star G z {w₀} fun x hx => by rw [mem_singleton.mp hx]; exact hzw₀.symm
    have hR_empty : (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v) = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro v hv
      have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2
      have hvno := (mem_filter.mp hv).2
      have hvz : v ≠ z := fun h => hvnotD (h ▸ mem_insert_self z {w₀})
      by_cases hvS : v ∈ S
      · exact hvno w₀ (mem_insert_of_mem (mem_singleton_self w₀)) (hall_adj w₀ hw₀z hw₀S v (mem_insert_of_mem hvS))
      · exact hvno z (mem_insert_self z {w₀}) (hall_adj v hvz hvS z (mem_insert_self z S)).symm
    have habs := cds_absorption G hConn D ⟨z, mem_insert_self _ _⟩ hD_conn
    have hR0 : ((Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)).card = 0 := by rw [hR_empty, card_empty]
    have h2s : (2 * s : ℝ) ≤ ((Fintype.card V - D.card - ((Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)).card : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * s ≤ Fintype.card V - D.card - ((Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)).card)
    linarith

end WOWII190
