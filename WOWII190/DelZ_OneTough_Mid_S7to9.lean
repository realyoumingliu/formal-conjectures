import WOWII190.Absorption

/-!
# `DelZ_OneTough_Mid_S7to9.lean` — `2 ≤ k ≤ s - 2` closure at `n ≤ 3s - 1` for ALL `s ≥ 7` (0 sorry)

Uniformly closes ALL `2 ≤ k ≤ s - 2` for `Fintype.card V ≤ 3 * s - 1` and ALL `7 ≤ s`
(covering `s ∈ {7, 8, 9}` as well as `10 ≤ s`):
- From the exact identity `1 + k + (k + 1) * (s - k) = (3 * s - 3) + (k - 2) * (s - 2 - k)`,
  letting `ex_total = ∑ i, ((F i).card - (s - k))`, we get
  `3 * s - 3 + ex_total ≤ Fintype.card V ≤ 3 * s - 1`, hence `ex_total ≤ 2`
  and `Big := {i | s - k < (F i).card}` has `Big.card ≤ ex_total ≤ 2 < k + 1`.
- Thus there is always a tight fiber `i₀ ∉ Big` with `w₀ ∈ F i₀` adjacent to `z` and all `S`.
  * `Big.card = 0` (covers `n = 3s - 3`, and at `s = 7, n = 20` covers `k = 3, 4` where `ex_total = 0`):
    `D = {z, w₀}`, `R = ∅`, `2s + |D| + |R| ≤ 2s + 2 ≤ 3s - 3 ≤ n` (valid for `s ≥ 5`).
  * `Big.card = 1` (`Big = {j₀}`, `ex_total ∈ {1, 2}`):
    `D = {z, w₀} ∪ D1`, `R ⊆ R1` with `|D| + |R| ≤ ex_total + 3`, so
    `2s + |D| + |R| ≤ 2s + ex_total + 3 ≤ 3s - 3 + ex_total ≤ n` (valid for `s ≥ 6`).
  * `Big.card = 2` (`ex_total = 2`, `Big = {j₁, j₂}`, each excess `1`):
    `D = {z, w₀} ∪ D1 ∪ D2`, `R ⊆ R1 ∪ R2` with `|D| + |R| ≤ 6`, so
    `2s + |D| + |R| ≤ 2s + 6 ≤ 3s - 1 ≤ n` (valid for `s ≥ 7`).
-/

namespace WOWII190
open SimpleGraph Finset Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private lemma connected_union_clique_7to9 (G : SimpleGraph V) (z w₀ : V) (B D : Finset V)
    (hB : (G.induce (B : Set V)).Connected) (hzB : z ∈ B) (hwB : w₀ ∈ B)
    (hadj : ∃ d ∈ D, G.Adj z d ∨ G.Adj w₀ d)
    (hDcl : ∀ d ∈ D, ∀ d' ∈ D, d = d' ∨ G.Adj d d') :
    (G.induce ((B ∪ D : Finset V) : Set V)).Connected := by
  obtain ⟨d₀, hd₀D, hd₀adj⟩ := hadj
  have hBD1 : (G.induce ((insert d₀ B : Finset V) : Set V)).Connected := by
    rcases hd₀adj with hzd | hwd
    · exact connected_insert_of_adj G B hB d₀ z hzB hzd
    · exact connected_insert_of_adj G B hB d₀ w₀ hwB hwd
  have hstep_all : ∀ E : Finset V, E ⊆ D → (G.induce ((insert d₀ B ∪ E : Finset V) : Set V)).Connected := by
    intro E; induction E using Finset.induction_on with
    | empty => intro _; rw [union_empty]; exact hBD1
    | @insert a E ha ih =>
      intro hsub
      have hprev := ih (fun x hx => hsub (mem_insert_of_mem hx))
      have haD : a ∈ D := hsub (mem_insert_self _ _)
      rw [Finset.union_insert]
      rcases hDcl d₀ hd₀D a haD with hda0 | hda
      · rw [← hda0, insert_eq_of_mem (mem_union_left _ (mem_insert_self _ _))]; exact hprev
      · exact connected_insert_of_adj G (insert d₀ B ∪ E) hprev a d₀ (mem_union_left _ (mem_insert_self _ _)) hda
  have heq2 : insert d₀ B ∪ D = B ∪ D := by
    rw [Finset.insert_union, insert_eq_of_mem (mem_union_right _ hd₀D)]
  rw [← heq2]; exact hstep_all D (Subset.refl _)

lemma delZ_k_mid_close_le_3s_sub1_7to9 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s : ℕ} (hs : 7 ≤ s)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hn : Fintype.card V ≤ 3 * s - 1)
    (hLs : Ls G < 2 * (s : ℝ))
    (S : Finset V) (hzS : z ∉ S)
    (hSlo : 2 ≤ S.card) (hShi : S.card ≤ s - 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    False := by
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
    rcases mem_insert.mp h2 with hwz' | hS; exact hwz hwz'; exact hwS hS
  have hF_sum : (∑ i : Fin (S.card + 1), (F i).card) + (S.card + 1) = Fintype.card V := by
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
  let ex_total : ℕ := ∑ i : Fin (S.card + 1), ((F i).card - (s - S.card))
  have hsum_split : ex_total + (S.card + 1) * (s - S.card) = ∑ i : Fin (S.card + 1), (F i).card := by
    have hadd : ∑ i : Fin (S.card + 1), ((F i).card - (s - S.card) + (s - S.card)) = ∑ i : Fin (S.card + 1), (F i).card :=
      sum_congr rfl fun i _ => Nat.sub_add_cancel (hF_ge i)
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hadd
    exact hadd
  have hquad : 3 * s - 3 ≤ (S.card + 1) * (s - S.card) + (S.card + 1) := by
    have hnn : 0 ≤ ((S.card : ℤ) - 2) * ((s : ℤ) - 2 - (S.card : ℤ)) := by
      have h1 : (2 : ℤ) ≤ S.card := by exact_mod_cast hSlo
      have h2 : (S.card : ℤ) ≤ (s : ℤ) - 2 := by omega
      nlinarith only [h1, h2]
    zify [show 3 ≤ 3 * s by omega, show S.card ≤ s by omega]
    nlinarith only [hnn]
  have hn_ge : 3 * s - 3 + ex_total ≤ Fintype.card V := by omega
  have hex_le2 : ex_total ≤ 2 := by omega
  have htight_adj : ∀ i : Fin (S.card + 1), (F i).card = s - S.card → ∀ w ∈ F i, ∀ x ∈ insert z S, G.Adj w x := fun i hi w hwi => by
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
      rcases mem_insert.mp h2 with hxz' | hS; exact hxz hxz'; exact hxS hS
    have hcard_rhs : (((F i).erase w) ∪ insert z S).card = s := by
      rw [card_union_of_disjoint hdisj, card_erase_of_mem hwi, card_insert_of_notMem hzS, hi]; omega
    have hdeg := hrest w hwz; rw [← G.card_neighborFinset_eq_degree] at hdeg
    have heq : G.neighborFinset w = ((F i).erase w) ∪ insert z S := eq_of_subset_of_card_le hsub (by omega)
    intro x hx; exact (G.mem_neighborFinset w x).mp (heq ▸ mem_union_right _ hx)
  let Big : Finset (Fin (S.card + 1)) := Finset.univ.filter (fun i => s - S.card < (F i).card)
  have hsumB : ∑ i ∈ Big, ((F i).card - (s - S.card)) = ex_total := by
    refine sum_subset (subset_univ _) fun i _ hi => ?_
    have := hF_ge i; by_contra hne; exact hi (mem_filter.mpr ⟨mem_univ i, by omega⟩)
  have hBig_le_ex : Big.card ≤ ex_total := by
    calc Big.card = ∑ _i ∈ Big, 1 := by simp
      _ ≤ ∑ i ∈ Big, ((F i).card - (s - S.card)) := sum_le_sum fun i hi => by have := (mem_filter.mp hi).2; omega
      _ = ex_total := hsumB
  obtain ⟨i₀, hi₀⟩ := card_pos.mp (show 0 < (Finset.univ \ Big).card by
    rw [card_sdiff, inter_eq_left.mpr (subset_univ _), card_univ, Fintype.card_fin]; omega)
  have hi₀_tight : (F i₀).card = s - S.card := by
    have hnot := (mem_sdiff.mp hi₀).2; have hge := hF_ge i₀
    by_contra hne; exact hnot (mem_filter.mpr ⟨mem_univ i₀, by omega⟩)
  obtain ⟨w₀, hw₀⟩ := card_pos.mp (by omega : 0 < (F i₀).card)
  have hzw₀ : G.Adj w₀ z := htight_adj i₀ hi₀_tight w₀ hw₀ z (mem_insert_self z S)
  have hFib_step : ∀ j : Fin (S.card + 1), ∀ ex : ℕ, 1 ≤ ex → ex ≤ 2 → (F j).card = s - S.card + ex →
      ∃ (Dj : Finset V) (Rj : Finset V), Dj.card + Rj.card ≤ ex + 1 ∧ Dj.Nonempty ∧
        (∃ d ∈ Dj, G.Adj z d ∨ G.Adj w₀ d) ∧
        (∀ d ∈ Dj, ∀ d' ∈ Dj, d = d' ∨ G.Adj d d') ∧
        (∀ v ∈ F j, v ∈ Dj ∨ (∃ d ∈ Dj, G.Adj d v) ∨ v ∈ Rj) := by
    intro j ex hex1 hex2 hFj_eq
    obtain ⟨v₀, hv₀⟩ := card_pos.mp (by omega : 0 < (F j).card)
    obtain ⟨⟨hv₀z, hv₀S⟩, hfv₀⟩ := (mem_filter.mp hv₀).2
    have hv₀_sub : G.neighborFinset v₀ ⊆ ((F j).erase v₀) ∪ insert z S := fun x hx => by
      have hadj := (G.mem_neighborFinset v₀ x).mp hx
      by_cases hxz : x = z
      · exact mem_union_right _ (hxz ▸ mem_insert_self z S)
      · by_cases hxS : x ∈ S
        · exact mem_union_right _ (mem_insert_of_mem hxS)
        · exact mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm, mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩,
            (hno ⟨v₀, hv₀z, hv₀S⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfv₀⟩⟩)
    have hv₀_disj : Disjoint ((F j).erase v₀) (insert z S) := Finset.disjoint_left.mpr fun x h1 h2 => by
      obtain ⟨⟨hxz, hxS⟩, _⟩ := (mem_filter.mp (mem_of_mem_erase h1)).2
      rcases mem_insert.mp h2 with hxz' | hS; exact hxz hxz'; exact hxS hS
    have hv₀_rhs : (((F j).erase v₀) ∪ insert z S).card = s + ex := by
      rw [card_union_of_disjoint hv₀_disj, card_erase_of_mem hv₀, card_insert_of_notMem hzS, hFj_eq]; omega
    have hv₀_deg := hrest v₀ hv₀z; rw [← G.card_neighborFinset_eq_degree] at hv₀_deg
    by_cases hv₀z_adj : G.Adj v₀ z
    · have hmiss : ((((F j).erase v₀) ∪ insert z S) \ G.neighborFinset v₀).card ≤ ex := by
        rw [card_sdiff, inter_eq_left.mpr hv₀_sub]; omega
      refine ⟨{v₀}, (((F j).erase v₀) ∪ insert z S) \ G.neighborFinset v₀, by rw [card_singleton]; omega,
        ⟨v₀, mem_singleton_self _⟩, ⟨v₀, mem_singleton_self _, Or.inl hv₀z_adj.symm⟩,
        fun d hd d' hd' => Or.inl ((mem_singleton.mp hd).trans (mem_singleton.mp hd').symm), fun v hv => ?_⟩
      by_cases hvv : v = v₀
      · exact Or.inl (hvv ▸ mem_singleton_self _)
      · by_cases hadj : G.Adj v₀ v
        · exact Or.inr (Or.inl ⟨v₀, mem_singleton_self _, hadj⟩)
        · exact Or.inr (Or.inr (mem_sdiff.mpr ⟨mem_union_left _ (mem_erase.mpr ⟨hvv, hv⟩), fun h => hadj ((G.mem_neighborFinset v₀ v).mp h)⟩))
    · have hv₀_sub' : G.neighborFinset v₀ ⊆ ((F j).erase v₀) ∪ S := fun x hx => by
        rcases mem_union.mp (hv₀_sub hx) with h1 | h2
        · exact mem_union_left _ h1
        · rcases mem_insert.mp h2 with hxz | hxS
          · rw [hxz] at hx; exact absurd ((G.mem_neighborFinset v₀ z).mp hx) hv₀z_adj
          · exact mem_union_right _ hxS
      have hdj' : Disjoint ((F j).erase v₀) S := hv₀_disj.mono_right (subset_insert z S)
      have hrhs' : (((F j).erase v₀) ∪ S).card = s + ex - 1 := by
        rw [card_union_of_disjoint hdj', card_erase_of_mem hv₀, hFj_eq]; omega
      have hmiss' : ((((F j).erase v₀) ∪ S) \ G.neighborFinset v₀).card ≤ ex - 1 := by
        rw [card_sdiff, inter_eq_left.mpr hv₀_sub']; omega
      have hhasS : 0 < (S ∩ G.neighborFinset v₀).card := by
        have h1 : (S \ G.neighborFinset v₀).card ≤ ((((F j).erase v₀) ∪ S) \ G.neighborFinset v₀).card :=
          card_le_card (sdiff_subset_sdiff subset_union_right (Subset.refl _))
        have h2 : (S \ G.neighborFinset v₀).card = S.card - (S ∩ G.neighborFinset v₀).card := by rw [card_sdiff, inter_comm]
        have h3 : (S ∩ G.neighborFinset v₀).card ≤ S.card := card_le_card inter_subset_left
        omega
      obtain ⟨u₀, hu₀⟩ := card_pos.mp hhasS
      have hu₀S : u₀ ∈ S := (mem_inter.mp hu₀).1
      have hv₀u₀ : G.Adj v₀ u₀ := (G.mem_neighborFinset v₀ u₀).mp (mem_inter.mp hu₀).2
      have hw₀u₀ : G.Adj w₀ u₀ := htight_adj i₀ hi₀_tight w₀ hw₀ u₀ (mem_insert_of_mem hu₀S)
      refine ⟨{v₀, u₀}, (((F j).erase v₀) ∪ S) \ G.neighborFinset v₀, ?_, ⟨v₀, mem_insert_self _ _⟩,
        ⟨u₀, mem_insert_of_mem (mem_singleton_self _), Or.inr hw₀u₀⟩, fun d hd d' hd' => ?_, fun v hv => ?_⟩
      · have h1 := card_insert_le v₀ ({u₀} : Finset V); simp at h1; omega
      · rcases mem_insert.mp hd with rfl | hd1 <;> rcases mem_insert.mp hd' with rfl | hd2
        · exact Or.inl rfl
        · exact Or.inr (mem_singleton.mp hd2 ▸ hv₀u₀)
        · exact Or.inr (mem_singleton.mp hd1 ▸ hv₀u₀.symm)
        · exact Or.inl ((mem_singleton.mp hd1).trans (mem_singleton.mp hd2).symm)
      · by_cases hvv : v = v₀
        · exact Or.inl (hvv ▸ mem_insert_self _ _)
        · by_cases hadj : G.Adj v₀ v
          · exact Or.inr (Or.inl ⟨v₀, mem_insert_self _ _, hadj⟩)
          · exact Or.inr (Or.inr (mem_sdiff.mpr ⟨mem_union_left _ (mem_erase.mpr ⟨hvv, hv⟩), fun h => hadj ((G.mem_neighborFinset v₀ v).mp h)⟩))
  have hattach := connected_union_clique_7to9 G z w₀
  have hB0_conn : (G.induce (({z, w₀} : Finset V) : Set V)).Connected :=
    connected_insert_star G z {w₀} fun x hx => by rw [mem_singleton.mp hx]; exact hzw₀.symm
  have hclose : ∀ (D R_big : Finset V), (G.induce (D : Set V)).Connected →
      z ∈ D → w₀ ∈ D → 2 * s + D.card + R_big.card ≤ Fintype.card V →
      (∀ i ∈ Big, ∀ v ∈ F i, v ∈ D ∨ (∃ d ∈ D, G.Adj d v) ∨ v ∈ R_big) → False := by
    intro D R_big hD_conn hzD hwD hsum hcov
    let R := (Finset.univ \ D).filter (fun v => ∀ d ∈ D, ¬ G.Adj d v)
    have hR_sub : R ⊆ R_big := fun v hv => by
      have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
      have hvz : v ≠ z := fun h => hvnotD (h ▸ hzD)
      have hvS : v ∉ S := fun hS => hvno w₀ hwD (htight_adj i₀ hi₀_tight w₀ hw₀ v (mem_insert_of_mem hS))
      let i := f ⟨v, hvz, hvS⟩
      have hvi : v ∈ F i := mem_filter.mpr ⟨mem_univ v, ⟨hvz, hvS⟩, rfl⟩
      by_cases hiB : i ∈ Big
      · rcases hcov i hiB v hvi with h1 | ⟨d, hd, hadj⟩ | h3
        · exact absurd h1 hvnotD
        · exact absurd hadj (hvno d hd)
        · exact h3
      · exfalso
        have hi_tight : (F i).card = s - S.card := by
          have := hF_ge i; by_contra hne; exact hiB (mem_filter.mpr ⟨mem_univ i, by omega⟩)
        exact hvno z hzD (htight_adj i hi_tight v hvi z (mem_insert_self z S)).symm
    have hR_le := card_le_card hR_sub
    have habs := cds_absorption G hConn D ⟨z, hzD⟩ hD_conn
    have h2s : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
    have hreal : (2 * (s : ℝ)) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) := by exact_mod_cast h2s
    linarith
  by_cases hB0 : Big.card = 0
  · have hBemp : Big = ∅ := card_eq_zero.mp hB0
    refine hclose {z, w₀} ∅ hB0_conn (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _)) ?_ fun i hi => ?_
    · have h1 := card_insert_le z ({w₀} : Finset V); simp only [card_singleton, card_empty] at h1 ⊢; omega
    · rw [hBemp] at hi; exact absurd hi (notMem_empty i)
  · by_cases hB1 : Big.card = 1
    · obtain ⟨j₀, hj₀B⟩ := card_pos.mp (by omega : 0 < Big.card)
      have hBeq : Big = {j₀} := eq_singleton_iff_unique_mem.mpr ⟨hj₀B, fun j hj => by
        by_contra hne; have h2 := card_le_card (insert_subset hj (singleton_subset_iff.mpr hj₀B)); rw [card_pair hne] at h2; omega⟩
      have hj₀_gt : s - S.card < (F j₀).card := (mem_filter.mp hj₀B).2
      have hj₀_ex : (F j₀).card = s - S.card + ex_total := by
        have hsb := hsumB; rw [hBeq, sum_singleton] at hsb; omega
      have hex1 : 1 ≤ ex_total := by omega
      obtain ⟨D1, R1, hDR1, _, hD1adj, hD1cl, hD1cov⟩ := hFib_step j₀ ex_total hex1 hex_le2 hj₀_ex
      refine hclose ({z, w₀} ∪ D1) R1 (hattach {z, w₀} D1 hB0_conn (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _)) hD1adj hD1cl)
        (mem_union_left _ (mem_insert_self _ _)) (mem_union_left _ (mem_insert_of_mem (mem_singleton_self _))) ?_ fun i hi v hv => ?_
      · have h1 := card_union_le ({z, w₀} : Finset V) D1; have h2 := card_insert_le z ({w₀} : Finset V); simp at h2; omega
      · have hij : i = j₀ := by rw [hBeq] at hi; exact mem_singleton.mp hi
        rcases hD1cov v (hij ▸ hv) with h1 | ⟨d, hd, hadj⟩ | h3
        · exact Or.inl (mem_union_right _ h1)
        · exact Or.inr (Or.inl ⟨d, mem_union_right _ hd, hadj⟩)
        · exact Or.inr (Or.inr h3)
    · have hB2 : Big.card = 2 := by omega
      have hex2 : ex_total = 2 := by omega
      obtain ⟨j₁, hj₁B⟩ := card_pos.mp (by omega : 0 < Big.card)
      obtain ⟨j₂, hj₂B⟩ := card_pos.mp (show 0 < (Big.erase j₁).card by rw [card_erase_of_mem hj₁B]; omega)
      have hj12 : j₂ ≠ j₁ := (mem_erase.mp hj₂B).1
      have hj₂B' : j₂ ∈ Big := mem_of_mem_erase hj₂B
      have hBeq : Big = {j₁, j₂} := (eq_of_subset_of_card_le (insert_subset hj₁B (singleton_subset_iff.mpr hj₂B')) (by rw [card_pair hj12.symm]; omega)).symm
      have hsb := hsumB
      rw [hBeq, sum_pair hj12.symm] at hsb
      have hj₁_gt : s - S.card < (F j₁).card := (mem_filter.mp hj₁B).2
      have hj₂_gt : s - S.card < (F j₂).card := (mem_filter.mp hj₂B').2
      obtain ⟨D1, R1, hDR1, _, hD1adj, hD1cl, hD1cov⟩ := hFib_step j₁ 1 le_rfl (by omega) (by omega)
      obtain ⟨D2, R2, hDR2, _, hD2adj, hD2cl, hD2cov⟩ := hFib_step j₂ 1 le_rfl (by omega) (by omega)
      have hC1 : (G.induce (({z, w₀} ∪ D1 : Finset V) : Set V)).Connected :=
        hattach {z, w₀} D1 hB0_conn (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _)) hD1adj hD1cl
      have hC2 : (G.induce ((({z, w₀} ∪ D1) ∪ D2 : Finset V) : Set V)).Connected :=
        hattach ({z, w₀} ∪ D1) D2 hC1 (mem_union_left _ (mem_insert_self _ _)) (mem_union_left _ (mem_insert_of_mem (mem_singleton_self _))) hD2adj hD2cl
      refine hclose (({z, w₀} ∪ D1) ∪ D2) (R1 ∪ R2) hC2
        (mem_union_left _ (mem_union_left _ (mem_insert_self _ _)))
        (mem_union_left _ (mem_union_left _ (mem_insert_of_mem (mem_singleton_self _)))) ?_ fun i hi v hv => ?_
      · have h1 := card_union_le ({z, w₀} ∪ D1) D2; have h2 := card_union_le ({z, w₀} : Finset V) D1
        have h3 := card_insert_le z ({w₀} : Finset V); have h4 := card_union_le R1 R2; simp at h3; omega
      · rw [hBeq] at hi
        rcases mem_insert.mp hi with rfl | hi2
        · rcases hD1cov v hv with h1 | ⟨d, hd, hadj⟩ | h3
          · exact Or.inl (mem_union_left _ (mem_union_right _ h1))
          · exact Or.inr (Or.inl ⟨d, mem_union_left _ (mem_union_right _ hd), hadj⟩)
          · exact Or.inr (Or.inr (mem_union_left _ h3))
        · rw [mem_singleton.mp hi2] at hv
          rcases hD2cov v hv with h1 | ⟨d, hd, hadj⟩ | h3
          · exact Or.inl (mem_union_right _ h1)
          · exact Or.inr (Or.inl ⟨d, mem_union_right _ hd, hadj⟩)
          · exact Or.inr (Or.inr (mem_union_right _ h3))

end WOWII190
