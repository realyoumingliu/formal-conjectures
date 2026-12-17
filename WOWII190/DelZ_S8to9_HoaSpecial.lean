import WOWII190.DelZ_S10_HoaSpecial

/-!
# `DelZ_S8to9_HoaSpecial.lean` — Hoa Window Closure for `s ∈ {7, 8, 9}`, `Δ = s - 1` (0 sorry)

Closes EVERY `(s, Δ = s - 1, a)` cell in the Hoa window for `7 ≤ s ≤ 9`, `Fintype.card V = 3 * s - 1`,
`2 * S_W.card + 4 ≤ 3 * s - 1` (with `5 ≤ W.card` at the max-`a` cells `(7,6,2)`, `(8,7,2)`, `(9,8,3)`):
1. `greedy_step_drop`: reusable 1-step greedy drop preserving degree lower bound `d`.
2. `delZ_case2b_branchI_s_sub1_sp`: general shortest-path engine for `Δ = s - 1` Branch I (`Nb1 ∩ N(x₀) = ∅`).
3. `delZ_hoa_branchII_s7to9_s_sub1`: closes all 10 Branch II cells (`∀ w ∈ W, G.Adj w z`) via `hCase2b_any`
   (`delZ_case2b_branchII_tight` + 3/4-vertex CDS), single-shot `exists_subset_undom_lt`, and 4-step greedy at `(9,8,2)`.
4. `delZ_hoa_branchI_s7to9_s_sub1_a1`: closes `(7,6,1)`, `(8,7,1)`, `(9,8,1)` in Branch I (`W ≥ 4`).
5. `delZ_hoa_branchI_s7to9_s_sub1_a2_78`: closes `(7,6,2)`, `(8,7,2)` in Branch I (`W ≥ 5`).
6. `delZ_hoa_branchI_s7to9_s_sub1_9_8_2`: closes `(9,8,2)` in Branch I (`W ≥ 4`).
7. `delZ_hoa_branchI_s7to9_s_sub1_9_8_3`: closes `(9,8,3)` in Branch I (`W ≥ 5`).
8. `delZ_absurd_of_hoa_window_s7to9_s_sub1`: top-level window closure theorem.
-/

namespace WOWII190
open SimpleGraph Finset Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Reusable 1-step greedy drop preserving bipartite degree lower bound `d`. -/
private lemma greedy_step_drop (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (A Q : Finset V) (bound : ℕ) (hApos : 1 ≤ A.card)
    (hd : ∀ x ∈ Q, d ≤ (A ∩ G.neighborFinset x).card)
    (hcond : bound < Q.card → (Q.card - bound - 1) * A.card < Q.card * d) :
    ∃ u ∈ A, (Q.filter (fun x => ¬ G.Adj u x)).card ≤ bound ∧
      ∀ x ∈ Q.filter (fun x => ¬ G.Adj u x), d ≤ (A.erase u ∩ G.neighborFinset x).card := by
  by_cases hle : Q.card ≤ bound
  · obtain ⟨u, huA⟩ := card_pos.mp hApos
    refine ⟨u, huA, (card_le_card (filter_subset _ _)).trans hle, fun x hx => ?_⟩
    have hsub : A ∩ G.neighborFinset x ⊆ A.erase u ∩ G.neighborFinset x := fun v hv =>
      mem_inter.mpr ⟨mem_erase.mpr ⟨fun h => (mem_filter.mp hx).2
        (h ▸ ((G.mem_neighborFinset x v).mp (mem_inter.mp hv).2).symm), (mem_inter.mp hv).1⟩,
        (mem_inter.mp hv).2⟩
    exact (hd x (mem_filter.mp hx).1).trans (card_le_card hsub)
  · obtain ⟨u, huA, hhit⟩ := exists_greedy_hit_gt G A Q hd (hcond (by omega))
    refine ⟨u, huA, ?_, fun x hx => ?_⟩
    · have h1 : (Q.filter (fun x => ¬ G.Adj u x)).card + (Q.filter (fun x => G.Adj u x)).card = Q.card := by
        rw [add_comm, card_filter_add_card_filter_not]
      omega
    · have hsub : A ∩ G.neighborFinset x ⊆ A.erase u ∩ G.neighborFinset x := fun v hv =>
        mem_inter.mpr ⟨mem_erase.mpr ⟨fun h => (mem_filter.mp hx).2
          (h ▸ ((G.mem_neighborFinset x v).mp (mem_inter.mp hv).2).symm), (mem_inter.mp hv).1⟩,
          (mem_inter.mp hv).2⟩
      exact (hd x (mem_filter.mp hx).1).trans (card_le_card hsub)

/-- Shared shortest-path engine for `Δ = s - 1` (`|V| = 3s - 1`) Branch I when `Nb1 ∩ N(x₀) = ∅`:
    extracts a shortest walk `p` from `x₀` to `Nb1 ∪ W` (`ℓ ≥ 2`) and proves `(2 * s : ℝ) ≤ Ls G`
    from any connected `D0` containing `b₁` and `u0 = p.end`, dominating `W`, with
    `D0.card ≤ W.card + Nb1.card - (s + 1)`. -/
private lemma delZ_case2b_branchI_s_sub1_sp (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s : ℕ} (hs2 : 2 ≤ s)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hn : Fintype.card V = 3 * s - 1)
    (W S_W : Finset V) (hWdisj : Disjoint W S_W) (hzW : z ∉ W) (hzSW : z ∉ S_W)
    (hW_nbr : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W)
    (b₁ : V) (hb₁W : b₁ ∈ W)
    (hNb1_sub : G.neighborFinset b₁ ⊆ S_W)
    (hNb1_card : s ≤ (G.neighborFinset b₁).card)
    (x₀ : V) (hx₀T : x₀ ∈ Finset.univ.erase z \ (W ∪ S_W))
    (hx₀_noNb1 : ∀ u ∈ G.neighborFinset b₁, ¬ G.Adj x₀ u)
    (hD0 : W.card + (G.neighborFinset b₁).card ≤ 2 * s - 2 →
      ∀ u0 ∈ G.neighborFinset b₁ ∪ W,
      ∃ D0 : Finset V, (G.induce (D0 : Set V)).Connected ∧
        b₁ ∈ D0 ∧ u0 ∈ D0 ∧ D0.card ≤ W.card + (G.neighborFinset b₁).card - (s + 1) ∧
        ∀ w ∈ W, w ∈ D0 ∨ ∃ d ∈ D0, G.Adj d w) :
    (2 * s : ℝ) ≤ Ls G := by
  let Nb1 := G.neighborFinset b₁
  let M : Finset V := S_W \ Nb1
  let T : Finset V := Finset.univ.erase z \ (W ∪ S_W)
  have hNb_le : Nb1.card ≤ S_W.card := card_le_card hNb1_sub
  have hM_card : M.card = S_W.card - Nb1.card := by
    dsimp only [M]; rw [card_sdiff, inter_eq_left.mpr hNb1_sub]
  have hT_no_W : ∀ x ∈ T, ∀ w ∈ W, ¬ G.Adj x w := fun x hxT w hwW hxw => by
    have hxz : x ≠ z := (mem_erase.mp (mem_sdiff.mp hxT).1).1
    exact (mem_sdiff.mp hxT).2 (mem_union_right _
      (hW_nbr w hwW (mem_erase.mpr ⟨hxz, (G.mem_neighborFinset w x).mpr hxw.symm⟩)))
  have hTMz_eq : (insert z (T ∪ M)).card = 3 * s - 1 - W.card - Nb1.card := by
    have hz_not_WSW : z ∉ W ∪ S_W := fun h => (mem_union.mp h).elim hzW hzSW
    have hWSW_sub : W ∪ S_W ⊆ Finset.univ.erase z :=
      fun x hx => mem_erase.mpr ⟨fun h => hz_not_WSW (h ▸ hx), mem_univ x⟩
    have hWSW_le : W.card + S_W.card ≤ 3 * s - 2 := by
      have h1 := card_le_card hWSW_sub
      rw [card_union_of_disjoint hWdisj, card_erase_of_mem (mem_univ z), card_univ] at h1; omega
    have hTcard : T.card = 3 * s - 2 - (W.card + S_W.card) := by
      dsimp only [T]
      rw [card_sdiff, inter_eq_left.mpr hWSW_sub, card_erase_of_mem (mem_univ z),
        card_univ, card_union_of_disjoint hWdisj]; omega
    have hz_not_TM : z ∉ T ∪ M := fun h => (mem_union.mp h).elim
      (fun hT => (mem_erase.mp (mem_sdiff.mp hT).1).1 rfl) (fun hM => hzSW (mem_sdiff.mp hM).1)
    have hTM_disj : Disjoint T M := Finset.disjoint_left.mpr fun x hxT hxM =>
      (mem_sdiff.mp hxT).2 (mem_union_right _ (mem_sdiff.mp hxM).1)
    rw [card_insert_of_notMem hz_not_TM, card_union_of_disjoint hTM_disj, hTcard, hM_card]; omega
  have hx0_all_TMz : G.neighborFinset x₀ ⊆ insert z (T ∪ M) := fun w hw => by
    have hxw : G.Adj x₀ w := (G.mem_neighborFinset x₀ w).mp hw
    by_cases hwz : w = z
    · rw [hwz]; exact mem_insert_self z (T ∪ M)
    · by_cases hwW : w ∈ W
      · exact absurd hxw (hT_no_W x₀ hx₀T w hwW)
      · by_cases hwSW : w ∈ S_W
        · exact mem_insert_of_mem (mem_union_right _ (mem_sdiff.mpr ⟨hwSW, fun h => hx₀_noNb1 w h hxw⟩))
        · exact mem_insert_of_mem (mem_union_left _
            (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hwz, mem_univ w⟩, fun h => (mem_union.mp h).elim hwW hwSW⟩))
  have hW_Nb_ub : W.card + Nb1.card ≤ 2 * s - 2 := by
    have hsub : insert x₀ (G.neighborFinset x₀) ⊆ insert z (T ∪ M) :=
      insert_subset (mem_insert_of_mem (mem_union_left _ hx₀T)) hx0_all_TMz
    have hx0_not : x₀ ∉ G.neighborFinset x₀ := fun h => G.irrefl ((G.mem_neighborFinset x₀ x₀).mp h)
    have hdeg := hrest x₀ (mem_erase.mp (mem_sdiff.mp hx₀T).1).1
    rw [← G.card_neighborFinset_eq_degree] at hdeg
    have h1 := card_le_card hsub; rw [card_insert_of_notMem hx0_not, hTMz_eq] at h1; omega
  let Q (ℓ : ℕ) : Prop := ∃ u ∈ Nb1 ∪ W, ∃ p : G.Walk x₀ u, p.length = ℓ
  have hQex : ∃ ℓ, Q ℓ := by
    obtain ⟨p⟩ := hConn x₀ b₁; exact ⟨p.length, b₁, mem_union_right _ hb₁W, p, rfl⟩
  let ℓ := Nat.find hQex
  obtain ⟨u0, hu0, p, hplen⟩ := Nat.find_spec hQex
  have hQmin : ∀ ℓ' < ℓ, ¬ Q ℓ' := fun ℓ' hlt => Nat.find_min hQex hlt
  have hℓ_ge2 : 2 ≤ ℓ := by
    cases p with
    | nil =>
      rcases mem_union.mp hu0 with hNb | hW
      · exact False.elim ((mem_sdiff.mp hx₀T).2 (mem_union_right _ (hNb1_sub hNb)))
      · exact False.elim ((mem_sdiff.mp hx₀T).2 (mem_union_left _ hW))
    | @cons _ w _ hadj rest =>
      cases rest with
      | nil =>
        rcases mem_union.mp hu0 with hNb | hW
        · exact absurd hadj (hx₀_noNb1 _ hNb)
        · exact absurd hadj (hT_no_W x₀ hx₀T _ hW)
      | cons _ _ => simp at hplen; omega
  let extraIdx : Finset (Fin (ℓ + 1)) :=
    Finset.univ.filter (fun i : Fin (ℓ + 1) => 2 ≤ i.1 ∧ i.1 + 1 ≤ ℓ)
  have hextraIdx_card : ℓ - 2 ≤ extraIdx.card := by
    let eFin : Fin (ℓ - 2) ↪ Fin (ℓ + 1) :=
      ⟨fun j => ⟨j.1 + 2, by omega⟩,
       fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
    have hsub : Finset.univ.map eFin ⊆ extraIdx := fun i hi => by
      obtain ⟨j, _, rfl⟩ := mem_map.mp hi
      exact mem_filter.mpr ⟨mem_univ _, by dsimp [eFin]; omega, by dsimp [eFin]; omega⟩
    have h1 := card_le_card hsub; rwa [card_map, card_univ, Fintype.card_fin] at h1
  let Extra : Finset V := extraIdx.image (fun i => p.getVert i.1)
  have hgetVert_inj : ∀ i j : Fin (ℓ + 1), p.getVert i.1 = p.getVert j.1 → i = j := by
    intro i j hij; by_contra hne
    wlog hlt : i.1 < j.1 generalizing i j
    · exact this j i hij.symm (Ne.symm hne) (by omega)
    obtain ⟨⟨p1, hp1⟩, _⟩ := walk_split_at G p i.1 (by omega)
    obtain ⟨_, ⟨p2, hp2⟩⟩ := walk_split_at G p j.1 (by omega)
    let hq : G.Walk x₀ u0 := (p1.copy rfl hij).append p2
    have hqlen : hq.length < ℓ := by
      change ((p1.copy rfl hij).append p2).length < ℓ
      rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_copy, hp1, hp2, hplen]; omega
    exact hQmin hq.length hqlen ⟨u0, hu0, hq, rfl⟩
  have hExtra_card : ℓ - 2 ≤ Extra.card := by
    dsimp only [Extra]; rw [card_image_of_injOn (fun a _ b _ h => hgetVert_inj a b h)]; exact hextraIdx_card
  have hExtra_props : ∀ v ∈ Extra, v ∈ insert z (T ∪ M) ∧ v ∈ p.support.toFinset ∧
      v ∉ insert x₀ (G.neighborFinset x₀) := fun v hv => by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    obtain ⟨_, hi2, hi_end⟩ := mem_filter.mp hi
    have hv_not_target : p.getVert i.1 ∉ Nb1 ∪ W := fun htg => by
      obtain ⟨⟨p1, hp1⟩, _⟩ := walk_split_at G p i.1 (by omega)
      exact hQmin p1.length (by omega) ⟨p.getVert i.1, htg, p1, rfl⟩
    have hv_not_Nb1 : p.getVert i.1 ∉ Nb1 := fun h => hv_not_target (mem_union_left _ h)
    have hv_not_W : p.getVert i.1 ∉ W := fun h => hv_not_target (mem_union_right _ h)
    have hv_TMz : p.getVert i.1 ∈ insert z (T ∪ M) := by
      by_cases hvz : p.getVert i.1 = z
      · exact hvz.symm ▸ mem_insert_self z (T ∪ M)
      · by_cases hvSW : p.getVert i.1 ∈ S_W
        · exact mem_insert_of_mem (mem_union_right _ (mem_sdiff.mpr ⟨hvSW, hv_not_Nb1⟩))
        · exact mem_insert_of_mem (mem_union_left _
            (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvz, mem_univ _⟩, fun h => (mem_union.mp h).elim hv_not_W hvSW⟩))
    have hv_not_x0N : p.getVert i.1 ∉ insert x₀ (G.neighborFinset x₀) := fun hmem => by
      rcases mem_insert.mp hmem with heq | hN
      · have h0 : p.getVert (0 : Fin (ℓ + 1)).1 = x₀ := p.getVert_zero
        have := congrArg Fin.val (hgetVert_inj i ⟨0, by omega⟩ (heq.trans h0.symm)); dsimp at this; omega
      · obtain ⟨_, ⟨p2, hp2⟩⟩ := walk_split_at G p i.1 (by omega)
        let hq : G.Walk x₀ u0 := SimpleGraph.Walk.cons ((G.mem_neighborFinset x₀ _).mp hN) p2
        have hqlen : hq.length < ℓ := by
          change (SimpleGraph.Walk.cons _ p2).length < ℓ; rw [SimpleGraph.Walk.length_cons, hp2, hplen]; omega
        exact hQmin hq.length hqlen ⟨u0, hu0, hq, rfl⟩
    exact ⟨hv_TMz, List.mem_toFinset.mpr (p.getVert_mem_support i.1), hv_not_x0N⟩
  let Cov : Finset V := insert x₀ (G.neighborFinset x₀) ∪ Extra
  have hCov_sub : Cov ⊆ insert z (T ∪ M) :=
    union_subset (insert_subset (mem_insert_of_mem (mem_union_left _ hx₀T)) hx0_all_TMz)
      (fun v hv => (hExtra_props v hv).1)
  have hCov_card : s - 1 + ℓ ≤ Cov.card := by
    have hdisj : Disjoint (insert x₀ (G.neighborFinset x₀)) Extra :=
      Finset.disjoint_right.mpr fun v hv => (hExtra_props v hv).2.2
    have hx0_not : x₀ ∉ G.neighborFinset x₀ := fun h => G.irrefl ((G.mem_neighborFinset x₀ x₀).mp h)
    have hdeg := hrest x₀ (mem_erase.mp (mem_sdiff.mp hx₀T).1).1
    rw [← G.card_neighborFinset_eq_degree] at hdeg
    dsimp only [Cov]; rw [card_union_of_disjoint hdisj, card_insert_of_notMem hx0_not]; omega
  obtain ⟨D0, hD0_conn, hb1D0, hu0D0, hD0_card, hD0_domW⟩ := hD0 hW_Nb_ub u0 hu0
  let D := D0 ∪ p.support.toFinset
  have hD_conn : (G.induce (D : Set V)).Connected := connected_union_walk_support G D0 hD0_conn p hu0D0
  have hp_card : p.support.toFinset.card ≤ ℓ + 1 := by
    calc p.support.toFinset.card ≤ p.support.length := List.toFinset_card_le _
      _ = p.length + 1 := p.length_support
      _ = ℓ + 1 := by omega
  have hWpos : 1 ≤ W.card := card_pos.mpr ⟨b₁, hb₁W⟩
  have hD_card : D.card ≤ W.card + Nb1.card + ℓ - (s + 1) := by
    have hu0_both : u0 ∈ D0 ∩ p.support.toFinset := mem_inter.mpr ⟨hu0D0, List.mem_toFinset.mpr p.end_mem_support⟩
    have hpos : 1 ≤ (D0 ∩ p.support.toFinset).card := card_pos.mpr ⟨u0, hu0_both⟩
    have hcu := card_union_add_card_inter D0 p.support.toFinset
    change (D0 ∪ p.support.toFinset).card ≤ W.card + (G.neighborFinset b₁).card + ℓ - (s + 1)
    dsimp only [Nb1] at hNb1_card hW_Nb_ub
    omega
  let R := (Finset.univ \ D).filter (fun v => ∀ w ∈ D, ¬ G.Adj w v)
  have hR_sub : R ⊆ insert z (T ∪ M) \ Cov := fun v hv => by
    have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
    refine mem_sdiff.mpr ⟨?_, fun hvCov => ?_⟩
    · by_cases hvz : v = z
      · rw [hvz]; exact mem_insert_self _ _
      · refine mem_insert_of_mem ?_
        by_cases hvW : v ∈ W
        · rcases hD0_domW v hvW with hvD0 | ⟨d, hdD0, hdv⟩
          · exact False.elim (hvnotD (mem_union_left _ hvD0))
          · exact False.elim (hvno d (mem_union_left _ hdD0) hdv)
        · by_cases hvSW : v ∈ S_W
          · by_cases hvNb : v ∈ Nb1
            · exact False.elim (hvno b₁ (mem_union_left _ hb1D0) ((G.mem_neighborFinset b₁ v).mp hvNb))
            · exact mem_union_right _ (mem_sdiff.mpr ⟨hvSW, hvNb⟩)
          · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvz, mem_univ v⟩,
              fun h => (mem_union.mp h).elim hvW hvSW⟩)
    · rcases mem_union.mp hvCov with h1 | h2
      · rcases mem_insert.mp h1 with rfl | hN
        · exact hvnotD (mem_union_right _ (List.mem_toFinset.mpr p.start_mem_support))
        · exact hvno x₀ (mem_union_right _ (List.mem_toFinset.mpr p.start_mem_support))
            ((G.mem_neighborFinset x₀ v).mp hN)
      · exact hvnotD (mem_union_right _ (hExtra_props v h2).2.1)
  have hR_card : R.card ≤ (insert z (T ∪ M)).card - Cov.card := by
    have := card_le_card hR_sub; rwa [card_sdiff, inter_eq_left.mpr hCov_sub] at this
  have hCov_le : Cov.card ≤ (insert z (T ∪ M)).card := card_le_card hCov_sub
  have habs := cds_absorption G hConn D ⟨b₁, mem_union_left _ hb1D0⟩ hD_conn
  have h2s : 2 * s ≤ Fintype.card V - D.card - R.card := by
    dsimp only [Nb1] at hD_card hTMz_eq hW_Nb_ub; omega
  exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s).trans habs

/-- **Branch II (`∀ w ∈ W, G.Adj w z`) closure for ALL 10 `(s, Δ = s - 1, a)` cells (`s ∈ {7, 8, 9}`)**
    using `hCase2b_any` (`delZ_case2b_branchII_tight` + 3/4-vertex CDS), single-shot `exists_subset_undom_lt`,
    and 4-step greedy at `(9, 8, 2)` (`Nw.card = 8`). -/
lemma delZ_hoa_branchII_s7to9_s_sub1 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s a : ℕ}
    (hs7 : 7 ≤ s) (hs9 : s ≤ 9) (ha : 2 * a + 2 ≤ s - 1)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hn : Fintype.card V = 3 * s - 1)
    (W S_W : Finset V) (hWne : W.Nonempty) (hWdisj : Disjoint W S_W)
    (hzW : z ∉ W) (hzSW : z ∉ S_W)
    (hW_nbr : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W)
    (hW_card : 4 ≤ W.card)
    (hW5 : (s = 7 ∧ a = 2 ∨ s = 8 ∧ a = 2 ∨ s = 9 ∧ a = 3) → 5 ≤ W.card)
    (hSW_eq : S_W.card = s - 1 + a)
    (hW_all_z : ∀ w ∈ W, G.Adj w z) :
    (2 * s : ℝ) ≤ Ls G := by
  obtain ⟨w₀, hw₀W⟩ := hWne
  let Nw := (G.neighborFinset w₀).erase z
  have hNw_sub : Nw ⊆ S_W := hW_nbr w₀ hw₀W
  have hNw_card : s - 1 ≤ Nw.card := by
    have hdeg := hrest w₀ (fun h => hzW (h ▸ hw₀W)); rw [← G.card_neighborFinset_eq_degree] at hdeg
    have hz : z ∈ G.neighborFinset w₀ := (G.mem_neighborFinset w₀ z).mpr (hW_all_z w₀ hw₀W)
    dsimp only [Nw]; rw [card_erase_of_mem hz]; omega
  let M : Finset V := S_W \ Nw
  have hM_eq : M.card = S_W.card - Nw.card := by
    dsimp only [M]; rw [card_sdiff, inter_eq_left.mpr hNw_sub]
  have hNw_le : Nw.card ≤ S_W.card := card_le_card hNw_sub
  have hM_card : M.card ≤ a := by omega
  let T : Finset V := Finset.univ.erase z \ (W ∪ S_W)
  have hz_not_WSW : z ∉ W ∪ S_W := fun h => (mem_union.mp h).elim hzW hzSW
  have hWSW_sub : W ∪ S_W ⊆ Finset.univ.erase z := fun x hx =>
    mem_erase.mpr ⟨fun h => hz_not_WSW (h ▸ hx), mem_univ x⟩
  have hWSW_le : W.card + S_W.card ≤ 3 * s - 2 := by
    have hle := card_le_card hWSW_sub
    rw [card_union_of_disjoint hWdisj, card_erase_of_mem (mem_univ z), card_univ, hn] at hle; exact hle
  have hT_card : T.card + W.card + S_W.card = 3 * s - 2 := by
    dsimp only [T]
    rw [card_sdiff, inter_eq_left.mpr hWSW_sub, card_erase_of_mem (mem_univ z), card_univ,
      card_union_of_disjoint hWdisj, hn]; omega
  have hW_hit : ∀ U : Finset V, U ⊆ S_W → a + 1 ≤ U.card → ∀ w ∈ W, ∃ u ∈ U, G.Adj u w :=
    fun U hUsub hUa w hwW => by
      by_contra hno; push Not at hno
      have hsub : (G.neighborFinset w).erase z ⊆ S_W \ U := fun u hu =>
        mem_sdiff.mpr ⟨hW_nbr w hwW hu, fun huU => hno u huU ((G.mem_neighborFinset w u).mp (mem_erase.mp hu).2).symm⟩
      have hle := card_le_card hsub; rw [card_sdiff, inter_eq_left.mpr hUsub] at hle
      have hdw := hrest w (fun h => hzW (h ▸ hwW)); rw [← G.card_neighborFinset_eq_degree] at hdw
      have hz : z ∈ G.neighborFinset w := (G.mem_neighborFinset w z).mpr (hW_all_z w hwW)
      have := card_erase_of_mem hz; omega
  have hclose_U : ∀ (U : Finset V) (u : ℕ), U ⊆ Nw → U.card = u → a + 1 ≤ u →
      (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card + M.card + u + 1 ≤ s - 1 → (2 * s : ℝ) ≤ Ls G := by
    intro U u hUsub hUc hua hbound
    let D := insert w₀ U
    have hD_card : D.card ≤ u + 1 := by dsimp only [D]; have := card_insert_le w₀ U; omega
    have hD_conn : (G.induce (D : Set V)).Connected :=
      connected_insert_star G w₀ U fun v hv => (G.mem_neighborFinset w₀ v).mp (mem_erase.mp (hUsub hv)).2
    let RT := T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)
    let R := (Finset.univ \ D).filter (fun v => ∀ w ∈ D, ¬ G.Adj w v)
    have hR_sub : R ⊆ M ∪ RT := fun v hv => by
      have hvno := (mem_filter.mp hv).2
      have hvz : v ≠ z := fun h => hvno w₀ (mem_insert_self _ _) (h ▸ hW_all_z w₀ hw₀W)
      have hvnotW : v ∉ W := fun hvW => by
        obtain ⟨u', hu'U, hu'v⟩ := hW_hit U (hUsub.trans hNw_sub) (by omega) v hvW
        exact hvno u' (mem_insert_of_mem hu'U) hu'v
      by_cases hvSW : v ∈ S_W
      · by_cases hvNw : v ∈ Nw
        · exact absurd ((G.mem_neighborFinset w₀ v).mp (mem_erase.mp hvNw).2) (hvno w₀ (mem_insert_self _ _))
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hvSW, hvNw⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvz, mem_univ v⟩,
          fun h => (mem_union.mp h).elim hvnotW hvSW⟩, fun w hw => hvno w (mem_insert_of_mem hw)⟩)
    have hR_card : R.card ≤ M.card + RT.card := (card_le_card hR_sub).trans (card_union_le M RT)
    dsimp only [RT] at hR_card
    have habs := cds_absorption G hConn D ⟨w₀, mem_insert_self _ _⟩ hD_conn
    have h2s : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
    exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s).trans habs
  have hCase2b_any : ∀ x₀ ∈ T, s + 2 ≤ W.card + (Nw \ G.neighborFinset x₀).card → (2 * s : ℝ) ≤ Ls G := by
    intro x₀ hx₀T hsum
    by_cases hno : ∀ u ∈ Nw, ¬ G.Adj x₀ u
    · exact delZ_case2b_branchII_tight G hConn z (Δ := s - 1) hrest (by omega) W S_W hWdisj hzW hzSW
        hW_all_z hW_nbr (by omega) w₀ hw₀W x₀ hx₀T hno (by omega)
    · push Not at hno
      obtain ⟨u₁, hu₁Nw, hx₀u₁⟩ := hno
      have hx₀z_ne : x₀ ≠ z := (mem_erase.mp (mem_sdiff.mp hx₀T).1).1
      have hT_no_W : ∀ w ∈ W, ¬ G.Adj x₀ w := fun w hwW hxw =>
        (mem_sdiff.mp hx₀T).2 (mem_union_right _
          (hW_nbr w hwW (mem_erase.mpr ⟨hx₀z_ne, (G.mem_neighborFinset w x₀).mpr hxw.symm⟩)))
      have hTM_card : (T ∪ M).card + W.card + Nw.card = 3 * s - 2 := by
        have hdisjTM : Disjoint T M := Finset.disjoint_left.mpr fun v h1 h2 =>
          (mem_sdiff.mp h1).2 (mem_union_right _ (mem_sdiff.mp h2).1)
        rw [card_union_of_disjoint hdisjTM]; omega
      have hNw_split : (Nw \ G.neighborFinset x₀).card + (Nw ∩ G.neighborFinset x₀).card = Nw.card := by
        rw [card_sdiff, inter_comm]
        have : (Nw ∩ G.neighborFinset x₀).card ≤ Nw.card := card_le_card inter_subset_left
        omega
      have hdeg := hrest x₀ hx₀z_ne; rw [← G.card_neighborFinset_eq_degree] at hdeg
      have hw₀u₁ : G.Adj w₀ u₁ := (G.mem_neighborFinset w₀ u₁).mp (mem_erase.mp hu₁Nw).2
      have hNx_cover : G.neighborFinset x₀ ⊆
          (Nw ∩ G.neighborFinset x₀) ∪ (G.neighborFinset x₀ ∩ (T ∪ M)) ∪ ({z} ∩ G.neighborFinset x₀) := fun v hv => by
        have hx₀v : G.Adj x₀ v := (G.mem_neighborFinset x₀ v).mp hv
        by_cases hvz : v = z
        · rw [mem_union, mem_union]; exact Or.inr (mem_inter.mpr ⟨mem_singleton.mpr hvz, hv⟩)
        · rw [mem_union, mem_union]
          by_cases hvNw : v ∈ Nw
          · exact Or.inl (Or.inl (mem_inter.mpr ⟨hvNw, hv⟩))
          · exact Or.inl (Or.inr (mem_inter.mpr ⟨hv, by
              rw [mem_union]
              by_cases hvSW : v ∈ S_W
              · exact Or.inr (mem_sdiff.mpr ⟨hvSW, hvNw⟩)
              · exact Or.inl (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvz, mem_univ v⟩,
                  fun h => (mem_union.mp h).elim (fun hW => hT_no_W v hW hx₀v) hvSW⟩)⟩))
      have hNx_le : (G.neighborFinset x₀).card ≤
          (Nw ∩ G.neighborFinset x₀).card + (G.neighborFinset x₀ ∩ (T ∪ M)).card + ({z} ∩ G.neighborFinset x₀).card := by
        have h := card_le_card hNx_cover
        have h1 := card_union_le ((Nw ∩ G.neighborFinset x₀) ∪ (G.neighborFinset x₀ ∩ (T ∪ M))) ({z} ∩ G.neighborFinset x₀)
        have h2 := card_union_le (Nw ∩ G.neighborFinset x₀) (G.neighborFinset x₀ ∩ (T ∪ M))
        omega
      let Cov := insert x₀ (G.neighborFinset x₀ ∩ (T ∪ M))
      have hCov_sub : Cov ⊆ T ∪ M := insert_subset (mem_union_left _ hx₀T) inter_subset_right
      have hCov_card : Cov.card = (G.neighborFinset x₀ ∩ (T ∪ M)).card + 1 :=
        card_insert_of_notMem fun h => G.loopless.irrefl x₀ ((G.mem_neighborFinset x₀ x₀).mp (mem_inter.mp h).1)
      have hR_sub_gen : ∀ D : Finset V, x₀ ∈ D → w₀ ∈ D → z ∈ D →
          ((Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)) ⊆ (T ∪ M) \ Cov := by
        intro D hx₀D hw₀D hzD v hv
        have hvno := (mem_filter.mp hv).2; have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2
        have hvz : v ≠ z := fun h => hvnotD (h ▸ hzD)
        have hvTM : v ∈ T ∪ M := by
          by_cases hvW : v ∈ W
          · exact absurd (hW_all_z v hvW).symm (hvno z hzD)
          · by_cases hvSW : v ∈ S_W
            · by_cases hvNw : v ∈ Nw
              · exact absurd ((G.mem_neighborFinset w₀ v).mp (mem_erase.mp hvNw).2) (hvno w₀ hw₀D)
              · exact mem_union_right _ (mem_sdiff.mpr ⟨hvSW, hvNw⟩)
            · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvz, mem_univ v⟩,
                fun h => (mem_union.mp h).elim hvW hvSW⟩)
        refine mem_sdiff.mpr ⟨hvTM, fun hvCov => ?_⟩
        rcases mem_insert.mp hvCov with rfl | hN
        · exact hvnotD hx₀D
        · exact hvno x₀ hx₀D ((G.mem_neighborFinset x₀ v).mp (mem_inter.mp hN).1)
      by_cases hx0z : G.Adj x₀ z
      · let D : Finset V := {x₀, z, w₀}
        have hD_card : D.card ≤ 3 := by
          dsimp only [D]; have h1 := card_insert_le x₀ ({z, w₀} : Finset V)
          have h2 := card_insert_le z ({w₀} : Finset V); simp at h2; omega
        have hD_conn : (G.induce (D : Set V)).Connected :=
          connected_insert_of_adj G {z, w₀}
            (connected_insert_star G z {w₀} fun v hv => by rw [mem_singleton.mp hv]; exact (hW_all_z w₀ hw₀W).symm)
            x₀ z (mem_insert_self _ _) hx0z.symm
        have hz_card : ({z} ∩ G.neighborFinset x₀).card ≤ 1 := by
          have := card_le_card (inter_subset_left (s₁ := ({z} : Finset V)) (s₂ := G.neighborFinset x₀)); simpa using this
        let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
        have hR_card : R.card + Cov.card ≤ (T ∪ M).card := by
          have h1 := card_le_card (hR_sub_gen D (by simp [D]) (by simp [D]) (by simp [D]))
          rw [card_sdiff, inter_eq_left.mpr hCov_sub] at h1
          have h2 : Cov.card ≤ (T ∪ M).card := card_le_card hCov_sub
          dsimp only [R]; omega
        have habs := cds_absorption G hConn D ⟨x₀, by simp [D]⟩ hD_conn
        have h2s : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
        exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s).trans habs
      · let D : Finset V := {x₀, u₁, w₀, z}
        have hD_card : D.card ≤ 4 := by
          dsimp only [D]; have h1 := card_insert_le x₀ ({u₁, w₀, z} : Finset V)
          have h2 := card_insert_le u₁ ({w₀, z} : Finset V); have h3 := card_insert_le w₀ ({z} : Finset V); simp at h3; omega
        have hD_conn : (G.induce (D : Set V)).Connected :=
          connected_insert_of_adj G {u₁, w₀, z}
            (connected_insert_of_adj G {w₀, z}
              (connected_insert_star G w₀ {z} fun v hv => by rw [mem_singleton.mp hv]; exact hW_all_z w₀ hw₀W)
              u₁ w₀ (mem_insert_self _ _) hw₀u₁)
            x₀ u₁ (mem_insert_self _ _) hx₀u₁.symm
        have hz_card : ({z} ∩ G.neighborFinset x₀).card = 0 := by
          rw [card_eq_zero, eq_empty_iff_forall_notMem]
          intro v hv; rcases mem_inter.mp hv with ⟨hvz, hvn⟩
          exact hx0z ((mem_singleton.mp hvz) ▸ (G.mem_neighborFinset x₀ v).mp hvn)
        let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
        have hR_card : R.card + Cov.card ≤ (T ∪ M).card := by
          have h1 := card_le_card (hR_sub_gen D (by simp [D]) (by simp [D]) (by simp [D]))
          rw [card_sdiff, inter_eq_left.mpr hCov_sub] at h1
          have h2 : Cov.card ≤ (T ∪ M).card := card_le_card hCov_sub
          dsimp only [R]; omega
        have habs := cds_absorption G hConn D ⟨x₀, by simp [D]⟩ hD_conn
        have h2s : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
        exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s).trans habs
  have hs_cases : s = 7 ∨ s = 8 ∨ s = 9 := by omega
  rcases hs_cases with rfl | rfl | rfl
  · -- s = 7, Δ = 6, a ∈ {0, 1, 2}
    have ha_cases : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases ha_cases with rfl | rfl | rfl
    · by_cases hall : ∀ x ∈ T, (Nw \ G.neighborFinset x).card ≤ 4
      · have hineq : T.card * Nat.choose 4 2 < 4 * Nat.choose Nw.card 2 :=
          (Nat.mul_le_mul_right _ (by omega : T.card ≤ 9)).trans_lt
            ((show 9 * Nat.choose 4 2 < 4 * Nat.choose 6 2 by decide).trans_le
              (Nat.mul_le_mul_left 4 (Nat.choose_le_choose 2 hNw_card)))
        obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nw T hall hineq
        exact hclose_U U 2 hUsub hUc (by omega) (by omega)
      · push Not at hall; obtain ⟨x₀, hx₀T, hx₀m⟩ := hall; exact hCase2b_any x₀ hx₀T (by omega)
    · by_cases hall : ∀ x ∈ T, (Nw \ G.neighborFinset x).card ≤ 4
      · have hineq : T.card * Nat.choose 4 3 < 2 * Nat.choose Nw.card 3 :=
          (Nat.mul_le_mul_right _ (by omega : T.card ≤ 8)).trans_lt
            ((show 8 * Nat.choose 4 3 < 2 * Nat.choose 6 3 by decide).trans_le
              (Nat.mul_le_mul_left 2 (Nat.choose_le_choose 3 hNw_card)))
        obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nw T hall hineq
        exact hclose_U U 3 hUsub hUc (by omega) (by omega)
      · push Not at hall; obtain ⟨x₀, hx₀T, hx₀m⟩ := hall; exact hCase2b_any x₀ hx₀T (by omega)
    · have hW5' : 5 ≤ W.card := hW5 (Or.inl ⟨rfl, rfl⟩)
      by_cases hall : ∀ x ∈ T, (Nw \ G.neighborFinset x).card ≤ 3
      · have hineq : T.card * Nat.choose 3 3 < 1 * Nat.choose Nw.card 3 :=
          (Nat.mul_le_mul_right _ (by omega : T.card ≤ 6)).trans_lt
            ((show 6 * Nat.choose 3 3 < 1 * Nat.choose 6 3 by decide).trans_le
              (Nat.mul_le_mul_left 1 (Nat.choose_le_choose 3 hNw_card)))
        obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nw T hall hineq
        exact hclose_U U 3 hUsub hUc (by omega) (by omega)
      · push Not at hall; obtain ⟨x₀, hx₀T, hx₀m⟩ := hall; exact hCase2b_any x₀ hx₀T (by omega)
  · -- s = 8, Δ = 7, a ∈ {0, 1, 2}
    have ha_cases : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases ha_cases with rfl | rfl | rfl
    · by_cases hall : ∀ x ∈ T, (Nw \ G.neighborFinset x).card ≤ 5
      · have hineq : T.card * Nat.choose 5 3 < 4 * Nat.choose Nw.card 3 :=
          (Nat.mul_le_mul_right _ (by omega : T.card ≤ 11)).trans_lt
            ((show 11 * Nat.choose 5 3 < 4 * Nat.choose 7 3 by decide).trans_le
              (Nat.mul_le_mul_left 4 (Nat.choose_le_choose 3 hNw_card)))
        obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nw T hall hineq
        exact hclose_U U 3 hUsub hUc (by omega) (by omega)
      · push Not at hall; obtain ⟨x₀, hx₀T, hx₀m⟩ := hall; exact hCase2b_any x₀ hx₀T (by omega)
    · by_cases hall : ∀ x ∈ T, (Nw \ G.neighborFinset x).card ≤ 5
      · have hineq : T.card * Nat.choose 5 3 < 3 * Nat.choose Nw.card 3 :=
          (Nat.mul_le_mul_right _ (by omega : T.card ≤ 10)).trans_lt
            ((show 10 * Nat.choose 5 3 < 3 * Nat.choose 7 3 by decide).trans_le
              (Nat.mul_le_mul_left 3 (Nat.choose_le_choose 3 hNw_card)))
        obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nw T hall hineq
        exact hclose_U U 3 hUsub hUc (by omega) (by omega)
      · push Not at hall; obtain ⟨x₀, hx₀T, hx₀m⟩ := hall; exact hCase2b_any x₀ hx₀T (by omega)
    · have hW5' : 5 ≤ W.card := hW5 (Or.inr (Or.inl ⟨rfl, rfl⟩))
      by_cases hall : ∀ x ∈ T, (Nw \ G.neighborFinset x).card ≤ 4
      · have hineq : T.card * Nat.choose 4 3 < 2 * Nat.choose Nw.card 3 :=
          (Nat.mul_le_mul_right _ (by omega : T.card ≤ 8)).trans_lt
            ((show 8 * Nat.choose 4 3 < 2 * Nat.choose 7 3 by decide).trans_le
              (Nat.mul_le_mul_left 2 (Nat.choose_le_choose 3 hNw_card)))
        obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nw T hall hineq
        exact hclose_U U 3 hUsub hUc (by omega) (by omega)
      · push Not at hall; obtain ⟨x₀, hx₀T, hx₀m⟩ := hall; exact hCase2b_any x₀ hx₀T (by omega)
  · -- s = 9, Δ = 8, a ∈ {0, 1, 2, 3}
    have ha_cases : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rcases ha_cases with rfl | rfl | rfl | rfl
    · by_cases hall : ∀ x ∈ T, (Nw \ G.neighborFinset x).card ≤ 6
      · have hineq : T.card * Nat.choose 6 3 < 5 * Nat.choose Nw.card 3 :=
          (Nat.mul_le_mul_right _ (by omega : T.card ≤ 13)).trans_lt
            ((show 13 * Nat.choose 6 3 < 5 * Nat.choose 8 3 by decide).trans_le
              (Nat.mul_le_mul_left 5 (Nat.choose_le_choose 3 hNw_card)))
        obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nw T hall hineq
        exact hclose_U U 3 hUsub hUc (by omega) (by omega)
      · push Not at hall; obtain ⟨x₀, hx₀T, hx₀m⟩ := hall; exact hCase2b_any x₀ hx₀T (by omega)
    · by_cases hall : ∀ x ∈ T, (Nw \ G.neighborFinset x).card ≤ 6
      · have hineq : T.card * Nat.choose 6 4 < 3 * Nat.choose Nw.card 4 :=
          (Nat.mul_le_mul_right _ (by omega : T.card ≤ 12)).trans_lt
            ((show 12 * Nat.choose 6 4 < 3 * Nat.choose 8 4 by decide).trans_le
              (Nat.mul_le_mul_left 3 (Nat.choose_le_choose 4 hNw_card)))
        obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nw T hall hineq
        exact hclose_U U 4 hUsub hUc (by omega) (by omega)
      · push Not at hall; obtain ⟨x₀, hx₀T, hx₀m⟩ := hall; exact hCase2b_any x₀ hx₀T (by omega)
    · by_cases hall : ∀ x ∈ T, (Nw \ G.neighborFinset x).card ≤ 6
      · by_cases hNw9 : 9 ≤ Nw.card
        · have hineq : T.card * Nat.choose 6 3 < 4 * Nat.choose Nw.card 3 :=
            (Nat.mul_le_mul_right _ (by omega : T.card ≤ 11)).trans_lt
              ((show 11 * Nat.choose 6 3 < 4 * Nat.choose 9 3 by decide).trans_le
                (Nat.mul_le_mul_left 4 (Nat.choose_le_choose 3 hNw9)))
          obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nw T hall hineq
          exact hclose_U U 3 hUsub hUc (by omega) (by omega)
        · -- Nw.card = 8, d = 2: 4-step greedy 11 → 8 → 5 → 3 → 1
          have hNw8 : Nw.card = 8 := by omega
          have hdeg2 : ∀ x ∈ T, 2 ≤ (Nw ∩ G.neighborFinset x).card := fun x hx => by
            have h1 : (Nw \ G.neighborFinset x).card = Nw.card - (Nw ∩ G.neighborFinset x).card := by
              rw [card_sdiff, inter_comm]
            have h2 := hall x hx; omega
          obtain ⟨u₁, hu₁, hT1c, hd1⟩ := greedy_step_drop G 2 Nw T 8 (by omega) hdeg2 (fun _ => by rw [hNw8]; omega)
          let A1 := Nw.erase u₁; let T1 := T.filter (fun x => ¬ G.Adj u₁ x)
          have hA1c : A1.card = 7 := by dsimp only [A1]; rw [card_erase_of_mem hu₁]; omega
          have hT1c' : T1.card ≤ 8 := hT1c
          obtain ⟨u₂, hu₂, hT2c, hd2⟩ := greedy_step_drop G 2 A1 T1 5 (by omega) hd1 (fun _ => by rw [hA1c]; omega)
          let A2 := A1.erase u₂; let T2 := T1.filter (fun x => ¬ G.Adj u₂ x)
          have hA2c : A2.card = 6 := by dsimp only [A2]; rw [card_erase_of_mem hu₂]; omega
          have hT2c' : T2.card ≤ 5 := hT2c
          obtain ⟨u₃, hu₃, hT3c, hd3⟩ := greedy_step_drop G 2 A2 T2 3 (by omega) hd2 (fun _ => by rw [hA2c]; omega)
          let A3 := A2.erase u₃; let T3 := T2.filter (fun x => ¬ G.Adj u₃ x)
          have hA3c : A3.card = 5 := by dsimp only [A3]; rw [card_erase_of_mem hu₃]; omega
          have hT3c' : T3.card ≤ 3 := hT3c
          obtain ⟨u₄, hu₄, hT4c, _⟩ := greedy_step_drop G 2 A3 T3 1 (by omega) hd3 (fun _ => by rw [hA3c]; omega)
          let U : Finset V := {u₁, u₂, u₃, u₄}
          have hu12 : u₁ ≠ u₂ := (mem_erase.mp hu₂).1.symm
          have hu13 : u₁ ≠ u₃ := (mem_erase.mp (mem_of_mem_erase hu₃)).1.symm
          have hu14 : u₁ ≠ u₄ := (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase hu₄))).1.symm
          have hu23 : u₂ ≠ u₃ := (mem_erase.mp hu₃).1.symm
          have hu24 : u₂ ≠ u₄ := (mem_erase.mp (mem_of_mem_erase hu₄)).1.symm
          have hu34 : u₃ ≠ u₄ := (mem_erase.mp hu₄).1.symm
          have hUc : U.card = 4 := by
            dsimp only [U]
            rw [card_insert_of_notMem (by simp [hu12, hu13, hu14]),
                card_insert_of_notMem (by simp [hu23, hu24]),
                card_insert_of_notMem (by simp [hu34]), card_singleton]
          have hUsub : U ⊆ Nw := insert_subset hu₁ (insert_subset (mem_of_mem_erase hu₂)
            (insert_subset (mem_of_mem_erase (mem_of_mem_erase hu₃))
              (singleton_subset_iff.mpr (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hu₄))))))
          have hRT_sub : T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x) ⊆ T3.filter (fun x => ¬ G.Adj u₄ x) := fun x hx => by
            have hxT := (mem_filter.mp hx).1; have hno := (mem_filter.mp hx).2
            exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hxT,
              hno u₁ (mem_insert_self _ _)⟩, hno u₂ (mem_insert_of_mem (mem_insert_self _ _))⟩,
              hno u₃ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))⟩,
              hno u₄ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))⟩
          have hRT_le1 : (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card ≤ 1 := (card_le_card hRT_sub).trans hT4c
          exact hclose_U U 4 hUsub hUc (by omega) (by omega)
      · push Not at hall; obtain ⟨x₀, hx₀T, hx₀m⟩ := hall; exact hCase2b_any x₀ hx₀T (by omega)
    · have hW5' : 5 ≤ W.card := hW5 (Or.inr (Or.inr ⟨rfl, rfl⟩))
      by_cases hall : ∀ x ∈ T, (Nw \ G.neighborFinset x).card ≤ 5
      · have hineq : T.card * Nat.choose 5 4 < 1 * Nat.choose Nw.card 4 :=
          (Nat.mul_le_mul_right _ (by omega : T.card ≤ 9)).trans_lt
            ((show 9 * Nat.choose 5 4 < 1 * Nat.choose 8 4 by decide).trans_le
              (Nat.mul_le_mul_left 1 (Nat.choose_le_choose 4 hNw_card)))
        obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nw T hall hineq
        exact hclose_U U 4 hUsub hUc (by omega) (by omega)
      · push Not at hall; obtain ⟨x₀, hx₀T, hx₀m⟩ := hall; exact hCase2b_any x₀ hx₀T (by omega)

/-- **Branch I (`∃ b₁ ∈ W, ¬ G.Adj b₁ z`) closure for `a = 1`: `(7,6,1)`, `(8,7,1)`, `(9,8,1)`**
    (`W ≥ 4`, `S_W = Nb1`, `M = ∅`).
    - If `∀ x ∈ T, miss(x) ≤ s - 2`: `d = 2` greedy (`8→5→3→1`, `10→7→5→3→1`, `12→9→6→4→2`).
    - Else `miss(x₀) ≥ s - 1`: `delZ_case2b_branchI` (`Δ + a = s`), or `D = {x₀, b₁, u₀, u₁}` (`|D| ≤ 4, |R| ≤ s - 5`). -/
lemma delZ_hoa_branchI_s7to9_s_sub1_a1 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s : ℕ}
    (hs7 : 7 ≤ s) (hs9 : s ≤ 9)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hn : Fintype.card V = 3 * s - 1)
    (W S_W : Finset V) (hWdisj : Disjoint W S_W) (hzW : z ∉ W) (hzSW : z ∉ S_W)
    (hW_nbr : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W)
    (hW_card : 4 ≤ W.card) (hSW_eq : S_W.card = s)
    (b₁ : V) (hb₁W : b₁ ∈ W) (hb₁z : ¬ G.Adj b₁ z) :
    (2 * s : ℝ) ≤ Ls G := by
  let Nb1 := G.neighborFinset b₁
  have hz_not_Nb1 : z ∉ Nb1 := fun h => hb₁z ((G.mem_neighborFinset b₁ z).mp h)
  have hNb1_sub : Nb1 ⊆ S_W := by
    have h := hW_nbr b₁ hb₁W; rwa [erase_eq_of_notMem hz_not_Nb1] at h
  have hNb1_ge : s ≤ Nb1.card := by
    dsimp only [Nb1]; rw [G.card_neighborFinset_eq_degree]; exact hrest b₁ (fun h => hzW (h ▸ hb₁W))
  have hNb1_eq_SW : Nb1 = S_W := eq_of_subset_of_card_le hNb1_sub (by omega)
  have hNb1_card : Nb1.card = s := by rw [hNb1_eq_SW, hSW_eq]
  let T : Finset V := Finset.univ.erase z \ (W ∪ S_W)
  have hz_not_WSW : z ∉ W ∪ S_W := fun h => (mem_union.mp h).elim hzW hzSW
  have hWSW_sub : W ∪ S_W ⊆ Finset.univ.erase z := fun x hx =>
    mem_erase.mpr ⟨fun h => hz_not_WSW (h ▸ hx), mem_univ x⟩
  have hWSW_le : W.card + S_W.card ≤ 3 * s - 2 := by
    have hle := card_le_card hWSW_sub
    rw [card_union_of_disjoint hWdisj, card_erase_of_mem (mem_univ z), card_univ, hn] at hle; exact hle
  have hT_card : T.card + W.card + s = 3 * s - 2 := by
    dsimp only [T]
    rw [card_sdiff, inter_eq_left.mpr hWSW_sub, card_erase_of_mem (mem_univ z), card_univ,
      card_union_of_disjoint hWdisj, hn, hSW_eq]; omega
  have hT_le : T.card ≤ 2 * s - 6 := by omega
  have hW_hit_2 : ∀ U : Finset V, U ⊆ S_W → 2 ≤ U.card → ∀ w ∈ W, ∃ u ∈ U, G.Adj u w :=
    fun U hUsub hU2 w hwW => by
      by_contra hno; push Not at hno
      have hsub : (G.neighborFinset w).erase z ⊆ S_W \ U := fun u hu =>
        mem_sdiff.mpr ⟨hW_nbr w hwW hu, fun huU => hno u huU ((G.mem_neighborFinset w u).mp (mem_erase.mp hu).2).symm⟩
      have hle := card_le_card hsub; rw [card_sdiff, inter_eq_left.mpr hUsub] at hle
      have hdw := hrest w (fun h => hzW (h ▸ hwW)); rw [← G.card_neighborFinset_eq_degree] at hdw
      by_cases hz : z ∈ G.neighborFinset w
      · have := card_erase_of_mem hz; omega
      · rw [erase_eq_of_notMem hz] at hle; omega
  have hclose_U : ∀ (U : Finset V) (u : ℕ), U ⊆ Nb1 → U.card = u → 2 ≤ u →
      (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card + u + 2 ≤ s - 1 → (2 * s : ℝ) ≤ Ls G := by
    intro U u hUsub hUc hu2 hbound
    let D := insert b₁ U
    have hD_card : D.card ≤ u + 1 := by dsimp only [D]; have := card_insert_le b₁ U; omega
    have hD_conn : (G.induce (D : Set V)).Connected :=
      connected_insert_star G b₁ U fun v hv => (G.mem_neighborFinset b₁ v).mp (hUsub hv)
    let RT := T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)
    let R := (Finset.univ \ D).filter (fun v => ∀ w ∈ D, ¬ G.Adj w v)
    have hR_sub : R ⊆ insert z RT := fun v hv => by
      have hvno := (mem_filter.mp hv).2
      by_cases hvz : v = z
      · rw [hvz]; exact mem_insert_self _ _
      · have hvnotW : v ∉ W := fun hvW => by
          obtain ⟨u', hu'U, hu'v⟩ := hW_hit_2 U (hUsub.trans hNb1_sub) (by omega) v hvW
          exact hvno u' (mem_insert_of_mem hu'U) hu'v
        have hvnotSW : v ∉ S_W := fun hvSW => by
          rw [← hNb1_eq_SW] at hvSW
          exact hvno b₁ (mem_insert_self _ _) ((G.mem_neighborFinset b₁ v).mp hvSW)
        exact mem_insert_of_mem (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvz, mem_univ v⟩,
          fun h => (mem_union.mp h).elim hvnotW hvnotSW⟩, fun w hw => hvno w (mem_insert_of_mem hw)⟩)
    have hR_card : R.card ≤ 1 + RT.card := by
      have h1 := card_le_card hR_sub; have h2 := card_insert_le z RT; omega
    dsimp only [RT] at hR_card
    have habs := cds_absorption G hConn D ⟨b₁, mem_insert_self _ _⟩ hD_conn
    have h2s : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
    exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s).trans habs
  by_cases hall : ∀ x ∈ T, (Nb1 \ G.neighborFinset x).card ≤ s - 2
  · have hdeg2 : ∀ x ∈ T, 2 ≤ (Nb1 ∩ G.neighborFinset x).card := fun x hx => by
      have h1 : (Nb1 \ G.neighborFinset x).card = Nb1.card - (Nb1 ∩ G.neighborFinset x).card := by
        rw [card_sdiff, inter_comm]
      have h2 := hall x hx; omega
    have hs_cases : s = 7 ∨ s = 8 ∨ s = 9 := by omega
    rcases hs_cases with rfl | rfl | rfl
    · -- (7, 6, 1): 3-step greedy 8 → 5 → 3 → 1
      obtain ⟨u₁, hu₁, hT1c, hd1⟩ := greedy_step_drop G 2 Nb1 T 5 (by omega) hdeg2 (fun _ => by rw [hNb1_card]; omega)
      let A1 := Nb1.erase u₁; let T1 := T.filter (fun x => ¬ G.Adj u₁ x)
      have hA1c : A1.card = 6 := by dsimp only [A1]; rw [card_erase_of_mem hu₁]; omega
      have hT1c' : T1.card ≤ 5 := hT1c
      obtain ⟨u₂, hu₂, hT2c, hd2⟩ := greedy_step_drop G 2 A1 T1 3 (by omega) hd1 (fun _ => by rw [hA1c]; omega)
      let A2 := A1.erase u₂; let T2 := T1.filter (fun x => ¬ G.Adj u₂ x)
      have hA2c : A2.card = 5 := by dsimp only [A2]; rw [card_erase_of_mem hu₂]; omega
      have hT2c' : T2.card ≤ 3 := hT2c
      obtain ⟨u₃, hu₃, hT3c, _⟩ := greedy_step_drop G 2 A2 T2 1 (by omega) hd2 (fun _ => by rw [hA2c]; omega)
      let U : Finset V := {u₁, u₂, u₃}
      have hu12 : u₁ ≠ u₂ := (mem_erase.mp hu₂).1.symm
      have hu13 : u₁ ≠ u₃ := (mem_erase.mp (mem_of_mem_erase hu₃)).1.symm
      have hu23 : u₂ ≠ u₃ := (mem_erase.mp hu₃).1.symm
      have hUc : U.card = 3 := by
        dsimp only [U]
        rw [card_insert_of_notMem (by simp [hu12, hu13]), card_insert_of_notMem (by simp [hu23]), card_singleton]
      have hUsub : U ⊆ Nb1 := insert_subset hu₁
        (insert_subset (mem_of_mem_erase hu₂) (singleton_subset_iff.mpr (mem_of_mem_erase (mem_of_mem_erase hu₃))))
      have hRT_sub : T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x) ⊆ T2.filter (fun x => ¬ G.Adj u₃ x) := fun x hx => by
        have hxT := (mem_filter.mp hx).1; have hno := (mem_filter.mp hx).2
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hxT, hno u₁ (mem_insert_self _ _)⟩,
          hno u₂ (mem_insert_of_mem (mem_insert_self _ _))⟩,
          hno u₃ (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))⟩
      have hRT_le1 : (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card ≤ 1 := (card_le_card hRT_sub).trans hT3c
      exact hclose_U U 3 hUsub hUc (by omega) (by omega)
    · -- (8, 7, 1): 4-step greedy 10 → 7 → 5 → 3 → 1
      obtain ⟨u₁, hu₁, hT1c, hd1⟩ := greedy_step_drop G 2 Nb1 T 7 (by omega) hdeg2 (fun _ => by rw [hNb1_card]; omega)
      let A1 := Nb1.erase u₁; let T1 := T.filter (fun x => ¬ G.Adj u₁ x)
      have hA1c : A1.card = 7 := by dsimp only [A1]; rw [card_erase_of_mem hu₁]; omega
      have hT1c' : T1.card ≤ 7 := hT1c
      obtain ⟨u₂, hu₂, hT2c, hd2⟩ := greedy_step_drop G 2 A1 T1 5 (by omega) hd1 (fun _ => by rw [hA1c]; omega)
      let A2 := A1.erase u₂; let T2 := T1.filter (fun x => ¬ G.Adj u₂ x)
      have hA2c : A2.card = 6 := by dsimp only [A2]; rw [card_erase_of_mem hu₂]; omega
      have hT2c' : T2.card ≤ 5 := hT2c
      obtain ⟨u₃, hu₃, hT3c, hd3⟩ := greedy_step_drop G 2 A2 T2 3 (by omega) hd2 (fun _ => by rw [hA2c]; omega)
      let A3 := A2.erase u₃; let T3 := T2.filter (fun x => ¬ G.Adj u₃ x)
      have hA3c : A3.card = 5 := by dsimp only [A3]; rw [card_erase_of_mem hu₃]; omega
      have hT3c' : T3.card ≤ 3 := hT3c
      obtain ⟨u₄, hu₄, hT4c, _⟩ := greedy_step_drop G 2 A3 T3 1 (by omega) hd3 (fun _ => by rw [hA3c]; omega)
      let U : Finset V := {u₁, u₂, u₃, u₄}
      have hu12 : u₁ ≠ u₂ := (mem_erase.mp hu₂).1.symm
      have hu13 : u₁ ≠ u₃ := (mem_erase.mp (mem_of_mem_erase hu₃)).1.symm
      have hu14 : u₁ ≠ u₄ := (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase hu₄))).1.symm
      have hu23 : u₂ ≠ u₃ := (mem_erase.mp hu₃).1.symm
      have hu24 : u₂ ≠ u₄ := (mem_erase.mp (mem_of_mem_erase hu₄)).1.symm
      have hu34 : u₃ ≠ u₄ := (mem_erase.mp hu₄).1.symm
      have hUc : U.card = 4 := by
        dsimp only [U]
        rw [card_insert_of_notMem (by simp [hu12, hu13, hu14]),
            card_insert_of_notMem (by simp [hu23, hu24]),
            card_insert_of_notMem (by simp [hu34]), card_singleton]
      have hUsub : U ⊆ Nb1 := insert_subset hu₁ (insert_subset (mem_of_mem_erase hu₂)
        (insert_subset (mem_of_mem_erase (mem_of_mem_erase hu₃))
          (singleton_subset_iff.mpr (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hu₄))))))
      have hRT_sub : T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x) ⊆ T3.filter (fun x => ¬ G.Adj u₄ x) := fun x hx => by
        have hxT := (mem_filter.mp hx).1; have hno := (mem_filter.mp hx).2
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hxT,
          hno u₁ (mem_insert_self _ _)⟩, hno u₂ (mem_insert_of_mem (mem_insert_self _ _))⟩,
          hno u₃ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))⟩,
          hno u₄ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))⟩
      have hRT_le1 : (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card ≤ 1 := (card_le_card hRT_sub).trans hT4c
      exact hclose_U U 4 hUsub hUc (by omega) (by omega)
    · -- (9, 8, 1): 4-step greedy 12 → 9 → 6 → 4 → 2
      obtain ⟨u₁, hu₁, hT1c, hd1⟩ := greedy_step_drop G 2 Nb1 T 9 (by omega) hdeg2 (fun _ => by rw [hNb1_card]; omega)
      let A1 := Nb1.erase u₁; let T1 := T.filter (fun x => ¬ G.Adj u₁ x)
      have hA1c : A1.card = 8 := by dsimp only [A1]; rw [card_erase_of_mem hu₁]; omega
      have hT1c' : T1.card ≤ 9 := hT1c
      obtain ⟨u₂, hu₂, hT2c, hd2⟩ := greedy_step_drop G 2 A1 T1 6 (by omega) hd1 (fun _ => by rw [hA1c]; omega)
      let A2 := A1.erase u₂; let T2 := T1.filter (fun x => ¬ G.Adj u₂ x)
      have hA2c : A2.card = 7 := by dsimp only [A2]; rw [card_erase_of_mem hu₂]; omega
      have hT2c' : T2.card ≤ 6 := hT2c
      obtain ⟨u₃, hu₃, hT3c, hd3⟩ := greedy_step_drop G 2 A2 T2 4 (by omega) hd2 (fun _ => by rw [hA2c]; omega)
      let A3 := A2.erase u₃; let T3 := T2.filter (fun x => ¬ G.Adj u₃ x)
      have hA3c : A3.card = 6 := by dsimp only [A3]; rw [card_erase_of_mem hu₃]; omega
      have hT3c' : T3.card ≤ 4 := hT3c
      obtain ⟨u₄, hu₄, hT4c, _⟩ := greedy_step_drop G 2 A3 T3 2 (by omega) hd3 (fun _ => by rw [hA3c]; omega)
      let U : Finset V := {u₁, u₂, u₃, u₄}
      have hu12 : u₁ ≠ u₂ := (mem_erase.mp hu₂).1.symm
      have hu13 : u₁ ≠ u₃ := (mem_erase.mp (mem_of_mem_erase hu₃)).1.symm
      have hu14 : u₁ ≠ u₄ := (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase hu₄))).1.symm
      have hu23 : u₂ ≠ u₃ := (mem_erase.mp hu₃).1.symm
      have hu24 : u₂ ≠ u₄ := (mem_erase.mp (mem_of_mem_erase hu₄)).1.symm
      have hu34 : u₃ ≠ u₄ := (mem_erase.mp hu₄).1.symm
      have hUc : U.card = 4 := by
        dsimp only [U]
        rw [card_insert_of_notMem (by simp [hu12, hu13, hu14]),
            card_insert_of_notMem (by simp [hu23, hu24]),
            card_insert_of_notMem (by simp [hu34]), card_singleton]
      have hUsub : U ⊆ Nb1 := insert_subset hu₁ (insert_subset (mem_of_mem_erase hu₂)
        (insert_subset (mem_of_mem_erase (mem_of_mem_erase hu₃))
          (singleton_subset_iff.mpr (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hu₄))))))
      have hRT_sub : T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x) ⊆ T3.filter (fun x => ¬ G.Adj u₄ x) := fun x hx => by
        have hxT := (mem_filter.mp hx).1; have hno := (mem_filter.mp hx).2
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hxT,
          hno u₁ (mem_insert_self _ _)⟩, hno u₂ (mem_insert_of_mem (mem_insert_self _ _))⟩,
          hno u₃ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))⟩,
          hno u₄ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))⟩
      have hRT_le2 : (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card ≤ 2 := (card_le_card hRT_sub).trans hT4c
      exact hclose_U U 4 hUsub hUc (by omega) (by omega)
  · push Not at hall
    obtain ⟨x₀, hx₀T, hx₀_m⟩ := hall
    by_cases hno : ∀ u ∈ Nb1, ¬ G.Adj x₀ u
    · have hM0 : (S_W \ Nb1).card ≤ 1 - 1 := by rw [hNb1_eq_SW, sdiff_self]; simp
      exact delZ_case2b_branchI G hConn z (Δ := s - 1) (a := 1) hrest (by omega) W S_W hWdisj hzW hzSW
        hW_nbr (by omega) (by omega) (by omega) b₁ hb₁W hb₁z hNb1_sub hNb1_ge le_rfl hM0 x₀ hx₀T hno (by omega)
    · push Not at hno
      obtain ⟨u₀, hu₀Nb, hx₀u₀⟩ := hno
      obtain ⟨u₁, hu₁er⟩ := card_pos.mp (show 0 < (Nb1.erase u₀).card by rw [card_erase_of_mem hu₀Nb]; omega)
      have hu₁ne : u₁ ≠ u₀ := (mem_erase.mp hu₁er).1
      have hu₁Nb : u₁ ∈ Nb1 := (mem_erase.mp hu₁er).2
      let U : Finset V := {u₀, u₁}
      have hU_sub : U ⊆ Nb1 := insert_subset hu₀Nb (singleton_subset_iff.mpr hu₁Nb)
      have hU_card : U.card = 2 := by
        dsimp only [U]; rw [card_insert_of_notMem (by simp [hu₁ne.symm]), card_singleton]
      let D : Finset V := {x₀, b₁, u₀, u₁}
      have hD_card : D.card ≤ 4 := by
        dsimp only [D]; have h1 := card_insert_le x₀ ({b₁, u₀, u₁} : Finset V)
        have h2 := card_insert_le b₁ ({u₀, u₁} : Finset V); have h3 := card_insert_le u₀ ({u₁} : Finset V); simp at h3; omega
      have hD_conn : (G.induce (D : Set V)).Connected :=
        connected_insert_of_adj G {b₁, u₀, u₁}
          (connected_insert_star G b₁ {u₀, u₁} fun v hv => (G.mem_neighborFinset b₁ v).mp (hU_sub hv))
          x₀ u₀ (mem_insert_of_mem (mem_insert_self _ _)) hx₀u₀.symm
      have hx₀z_ne : x₀ ≠ z := (mem_erase.mp (mem_sdiff.mp hx₀T).1).1
      have hT_no_W : ∀ w ∈ W, ¬ G.Adj x₀ w := fun w hwW hxw =>
        (mem_sdiff.mp hx₀T).2 (mem_union_right _
          (hW_nbr w hwW (mem_erase.mpr ⟨hx₀z_ne, (G.mem_neighborFinset w x₀).mpr hxw.symm⟩)))
      let Tz := insert z T
      have hz_not_T : z ∉ T := fun h => (mem_erase.mp (mem_sdiff.mp h).1).1 rfl
      have hTz_card : Tz.card + W.card = 2 * s - 1 := by
        dsimp only [Tz]; rw [card_insert_of_notMem hz_not_T]; omega
      let Cov := insert x₀ (G.neighborFinset x₀ ∩ Tz)
      have hCov_sub : Cov ⊆ Tz := insert_subset (mem_insert_of_mem hx₀T) inter_subset_right
      have hCov_card : Cov.card = (G.neighborFinset x₀ ∩ Tz).card + 1 :=
        card_insert_of_notMem fun h => G.loopless.irrefl x₀ ((G.mem_neighborFinset x₀ x₀).mp (mem_inter.mp h).1)
      have hNx_cover : G.neighborFinset x₀ ⊆ (Nb1 ∩ G.neighborFinset x₀) ∪ (G.neighborFinset x₀ ∩ Tz) := fun v hv => by
        have hxv := (G.mem_neighborFinset x₀ v).mp hv
        by_cases hvz : v = z
        · exact mem_union_right _ (mem_inter.mpr ⟨hv, hvz ▸ mem_insert_self z T⟩)
        · by_cases hvNb : v ∈ Nb1
          · exact mem_union_left _ (mem_inter.mpr ⟨hvNb, hv⟩)
          · have hvnotSW : v ∉ S_W := hNb1_eq_SW ▸ hvNb
            exact mem_union_right _ (mem_inter.mpr ⟨hv, mem_insert_of_mem (mem_sdiff.mpr
              ⟨mem_erase.mpr ⟨hvz, mem_univ v⟩, fun h => (mem_union.mp h).elim (fun hW => hT_no_W v hW hxv) hvnotSW⟩)⟩)
      have hNx_le : (G.neighborFinset x₀).card ≤ (Nb1 ∩ G.neighborFinset x₀).card + (G.neighborFinset x₀ ∩ Tz).card :=
        (card_le_card hNx_cover).trans (card_union_le _ _)
      have hdeg := hrest x₀ hx₀z_ne; rw [← G.card_neighborFinset_eq_degree] at hdeg
      have hNb_split : (Nb1 \ G.neighborFinset x₀).card + (Nb1 ∩ G.neighborFinset x₀).card = s := by
        rw [card_sdiff, inter_comm]
        have : (Nb1 ∩ G.neighborFinset x₀).card ≤ Nb1.card := card_le_card inter_subset_left; omega
      let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
      have hR_sub : R ⊆ Tz \ Cov := fun v hv => by
        have hvno := (mem_filter.mp hv).2; have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2
        have hvnotW : v ∉ W := fun hvW => by
          obtain ⟨u', hu'U, hu'v⟩ := hW_hit_2 U (hU_sub.trans hNb1_sub) (by omega) v hvW
          rcases mem_insert.mp hu'U with hu'0 | hu'1
          · rw [hu'0] at hu'v; exact hvno u₀ (by simp [D]) hu'v
          · rw [mem_singleton.mp hu'1] at hu'v; exact hvno u₁ (by simp [D]) hu'v
        have hvnotSW : v ∉ S_W := fun hvSW => by
          rw [← hNb1_eq_SW] at hvSW; exact hvno b₁ (by simp [D]) ((G.mem_neighborFinset b₁ v).mp hvSW)
        have hvTz : v ∈ Tz := by
          by_cases hvz : v = z
          · exact hvz ▸ mem_insert_self z T
          · exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvz, mem_univ v⟩,
              fun h => (mem_union.mp h).elim hvnotW hvnotSW⟩)
        refine mem_sdiff.mpr ⟨hvTz, fun hvCov => ?_⟩
        rcases mem_insert.mp hvCov with rfl | hN
        · exact hvnotD (by simp [D])
        · exact hvno x₀ (by simp [D]) ((G.mem_neighborFinset x₀ v).mp (mem_inter.mp hN).1)
      have hR_card : R.card + Cov.card ≤ Tz.card := by
        have h1 := card_le_card hR_sub; rw [card_sdiff, inter_eq_left.mpr hCov_sub] at h1
        have h2 : Cov.card ≤ Tz.card := card_le_card hCov_sub; omega
      have habs := cds_absorption G hConn D ⟨x₀, by simp [D]⟩ hD_conn
      have h2s : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
      exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s).trans habs

/-- **Branch I closure for `(7, 6, 2)` and `(8, 7, 2)`** (`W ≥ 5`, `S_W = s + 1`, `M ≤ 1`). -/
lemma delZ_hoa_branchI_s7to9_s_sub1_a2_78 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s : ℕ}
    (hs78 : s = 7 ∨ s = 8)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hn : Fintype.card V = 3 * s - 1)
    (W S_W : Finset V) (hdisj : Disjoint W S_W) (hzW : z ∉ W) (hzSW : z ∉ S_W)
    (hW_nbr : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W)
    (hW_card : 5 ≤ W.card) (hSW_eq : S_W.card = s + 1)
    (b₁ : V) (hb₁W : b₁ ∈ W) (hb₁z : ¬ G.Adj b₁ z) :
    (2 * s : ℝ) ≤ Ls G := by
  let T := (Finset.univ.erase z) \ (W ∪ S_W)
  let Nb1 := G.neighborFinset b₁
  let M := S_W \ Nb1
  have hNb1_sub : Nb1 ⊆ S_W := fun u hu =>
    hW_nbr b₁ hb₁W (mem_erase.mpr ⟨fun h => hb₁z (h ▸ (G.mem_neighborFinset b₁ u).mp hu), hu⟩)
  have hNb1_card : s ≤ Nb1.card := by
    rw [G.card_neighborFinset_eq_degree]; exact hrest b₁ (fun h => hzW (h ▸ hb₁W))
  have hNb_le : Nb1.card ≤ S_W.card := card_le_card hNb1_sub
  have hM_card : M.card = S_W.card - Nb1.card := by
    dsimp only [M]; rw [card_sdiff, inter_eq_left.mpr hNb1_sub]
  have hM_le1 : M.card ≤ 1 := by omega
  have hz_not_WSW : z ∉ W ∪ S_W := fun h => (mem_union.mp h).elim hzW hzSW
  have hWSW_sub : W ∪ S_W ⊆ Finset.univ.erase z :=
    fun x hx => mem_erase.mpr ⟨fun h => hz_not_WSW (h ▸ hx), mem_univ x⟩
  have hWSW_le : W.card + (s + 1) ≤ 3 * s - 2 := by
    have h1 := card_le_card hWSW_sub
    rw [card_union_of_disjoint hdisj, card_erase_of_mem (mem_univ z), card_univ] at h1; omega
  have hT_card_eq : T.card = 3 * s - 2 - (W.card + (s + 1)) := by
    dsimp only [T]; rw [card_sdiff, inter_eq_left.mpr hWSW_sub, card_erase_of_mem (mem_univ z),
      card_univ, card_union_of_disjoint hdisj]; omega
  have hT_le : T.card ≤ 2 * s - 8 := by omega
  have hT_no_W : ∀ x ∈ T, ∀ w ∈ W, ¬ G.Adj x w := fun x hxT w hwW hxw => by
    have hxz : x ≠ z := (mem_erase.mp (mem_sdiff.mp hxT).1).1
    exact (mem_sdiff.mp hxT).2 (mem_union_right _
      (hW_nbr w hwW (mem_erase.mpr ⟨hxz, (G.mem_neighborFinset w x).mpr hxw.symm⟩)))
  have hTM_disj : Disjoint T M := Finset.disjoint_left.mpr fun x hxT hxM =>
    (mem_sdiff.mp hxT).2 (mem_union_right _ (mem_sdiff.mp hxM).1)
  have hTMz_card : (insert z (T ∪ M)).card = 3 * s - 1 - W.card - Nb1.card := by
    have hz_not_TM : z ∉ T ∪ M := fun h => (mem_union.mp h).elim
      (fun hT => (mem_erase.mp (mem_sdiff.mp hT).1).1 rfl) (fun hM => hzSW (mem_sdiff.mp hM).1)
    rw [card_insert_of_notMem hz_not_TM, card_union_of_disjoint hTM_disj, hT_card_eq, hM_card]; omega
  have hW_miss2 : ∀ w ∈ W, (Nb1 \ G.neighborFinset w).card ≤ 2 := fun w hwW => by
    have hdw := hrest w (fun h => hzW (h ▸ hwW)); rw [← G.card_neighborFinset_eq_degree] at hdw
    have her : s - 1 ≤ ((G.neighborFinset w).erase z).card := by
      by_cases hz : z ∈ G.neighborFinset w
      · rw [card_erase_of_mem hz]; omega
      · rw [erase_eq_of_notMem hz]; omega
    have hsub1 : (G.neighborFinset w).erase z ⊆ S_W ∩ G.neighborFinset w := fun u hu =>
      mem_inter.mpr ⟨hW_nbr w hwW hu, (mem_erase.mp hu).2⟩
    have hc1 := card_le_card hsub1
    have hsd := card_sdiff_add_card_inter S_W (G.neighborFinset w)
    have hsub2 : Nb1 \ G.neighborFinset w ⊆ S_W \ G.neighborFinset w :=
      sdiff_subset_sdiff hNb1_sub (Subset.refl _)
    have := card_le_card hsub2; omega
  have hW_hit_3 : ∀ U : Finset V, U ⊆ S_W → 3 ≤ U.card → ∀ w ∈ W, ∃ u ∈ U, G.Adj u w :=
    fun U hUsub hU3 w hwW => by
      by_contra hno; push Not at hno
      have hsub : (G.neighborFinset w).erase z ⊆ S_W \ U := fun u hu =>
        mem_sdiff.mpr ⟨hW_nbr w hwW hu, fun huU => hno u huU ((G.mem_neighborFinset w u).mp (mem_erase.mp hu).2).symm⟩
      have hle := card_le_card hsub; rw [card_sdiff, inter_eq_left.mpr hUsub] at hle
      have hdw := hrest w (fun h => hzW (h ▸ hwW)); rw [← G.card_neighborFinset_eq_degree] at hdw
      by_cases hz : z ∈ G.neighborFinset w
      · have := card_erase_of_mem hz; omega
      · rw [erase_eq_of_notMem hz] at hle; omega
  have hClose_star : ∀ (U : Finset V) (u : ℕ), U ⊆ Nb1 → U.card = u → 3 ≤ u →
      (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card + M.card + u + 2 ≤ s - 1 → (2 * s : ℝ) ≤ Ls G := by
    intro U u hUsub hUc hu3 hbound
    let D := insert b₁ U
    have hD_card : D.card ≤ u + 1 := by dsimp only [D]; have := card_insert_le b₁ U; omega
    have hD_conn : (G.induce (D : Set V)).Connected :=
      connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (hUsub hw)
    let RT := T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)
    let R := (Finset.univ \ D).filter (fun v => ∀ w ∈ D, ¬ G.Adj w v)
    have hR_sub : R ⊆ insert z (M ∪ RT) := fun v hv => by
      have hvno := (mem_filter.mp hv).2
      by_cases hvz : v = z
      · rw [hvz]; exact mem_insert_self _ _
      · refine mem_insert_of_mem ?_
        by_cases hvW : v ∈ W
        · obtain ⟨u', hu'U, hu'v⟩ := hW_hit_3 U (hUsub.trans hNb1_sub) (by omega) v hvW
          exact absurd hu'v (hvno u' (mem_insert_of_mem hu'U))
        · by_cases hvSW : v ∈ S_W
          · by_cases hvNb : v ∈ Nb1
            · exact absurd ((G.mem_neighborFinset b₁ v).mp hvNb) (hvno b₁ (mem_insert_self _ _))
            · exact mem_union_left _ (mem_sdiff.mpr ⟨hvSW, hvNb⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvz, mem_univ v⟩,
              fun h => (mem_union.mp h).elim hvW hvSW⟩, fun w hw => hvno w (mem_insert_of_mem hw)⟩)
    have hR_card : R.card ≤ M.card + RT.card + 1 := by
      have h1 := card_le_card hR_sub; have h2 := card_insert_le z (M ∪ RT); have h3 := card_union_le M RT; omega
    dsimp only [RT] at hR_card
    have habs := cds_absorption G hConn D ⟨b₁, mem_insert_self _ _⟩ hD_conn
    have h2s : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
    exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s).trans habs
  have hBadB_le : ∀ u₀ ∈ Nb1, ∀ (B : Finset V), B ⊆ W.filter (fun w => ¬ G.Adj u₀ w) →
      ((Nb1.erase u₀).filter (fun u => ∃ w ∈ B, ¬ G.Adj u w)).card ≤ B.card := by
    intro u₀ hu₀ B hBsub
    have hsub : (Nb1.erase u₀).filter (fun u => ∃ w ∈ B, ¬ G.Adj u w) ⊆
        B.biUnion (fun w => (Nb1.erase u₀) \ G.neighborFinset w) := fun u hu => by
      obtain ⟨hu_er, w, hwB, huw⟩ := mem_filter.mp hu
      exact mem_biUnion.mpr ⟨w, hwB, mem_sdiff.mpr ⟨hu_er, fun h => huw ((G.mem_neighborFinset w u).mp h).symm⟩⟩
    calc ((Nb1.erase u₀).filter (fun u => ∃ w ∈ B, ¬ G.Adj u w)).card
        ≤ ∑ w ∈ B, ((Nb1.erase u₀) \ G.neighborFinset w).card := (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ _w ∈ B, 1 := sum_le_sum fun w hwB => by
          have hwW := (mem_filter.mp (hBsub hwB)).1; have hwn := (mem_filter.mp (hBsub hwB)).2
          have hu0_in : u₀ ∈ Nb1 \ G.neighborFinset w :=
            mem_sdiff.mpr ⟨hu₀, fun h => hwn ((G.mem_neighborFinset w u₀).mp h).symm⟩
          have hss : (Nb1.erase u₀) \ G.neighborFinset w ⊆ (Nb1 \ G.neighborFinset w).erase u₀ := fun y hy =>
            mem_erase.mpr ⟨(mem_erase.mp (mem_sdiff.mp hy).1).1,
              mem_sdiff.mpr ⟨(mem_erase.mp (mem_sdiff.mp hy).1).2, (mem_sdiff.mp hy).2⟩⟩
          have hle := card_le_card hss; rw [card_erase_of_mem hu0_in] at hle
          have := hW_miss2 w hwW; omega
      _ = B.card := by simp
  by_cases hall : ∀ x ∈ T, (Nb1 \ G.neighborFinset x).card ≤ s - 3
  · rcases hs78 with rfl | rfl
    · have hineq : T.card * Nat.choose 4 3 < 1 * Nat.choose Nb1.card 3 :=
        (Nat.mul_le_mul_right _ hT_le).trans_lt
          ((show 6 * Nat.choose 4 3 < 1 * Nat.choose 7 3 by decide).trans_le
            (Nat.mul_le_mul_left 1 (Nat.choose_le_choose 3 hNb1_card)))
      obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nb1 T hall hineq
      exact hClose_star U 3 hUsub hUc le_rfl (by omega)
    · have hineq : T.card * Nat.choose 5 3 < 2 * Nat.choose Nb1.card 3 :=
        (Nat.mul_le_mul_right _ hT_le).trans_lt
          ((show 8 * Nat.choose 5 3 < 2 * Nat.choose 8 3 by decide).trans_le
            (Nat.mul_le_mul_left 2 (Nat.choose_le_choose 3 hNb1_card)))
      obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nb1 T hall hineq
      exact hClose_star U 3 hUsub hUc le_rfl (by omega)
  · push Not at hall
    obtain ⟨x₀, hx₀T, hx₀_m⟩ := hall
    by_cases hx₀_pos : 0 < (Nb1 ∩ G.neighborFinset x₀).card
    · obtain ⟨u₀, hu₀⟩ := card_pos.mp hx₀_pos
      have hu₀Nb1 : u₀ ∈ Nb1 := (mem_inter.mp hu₀).1
      have hx₀u₀ : G.Adj x₀ u₀ := (G.mem_neighborFinset x₀ u₀).mp (mem_inter.mp hu₀).2
      have hCov_ge : s + 1 + (Nb1 \ G.neighborFinset x₀).card ≤
          (insert x₀ (G.neighborFinset x₀ ∩ insert z (T ∪ M))).card + Nb1.card := by
        have hxz : x₀ ≠ z := (mem_erase.mp (mem_sdiff.mp hx₀T).1).1
        have hsub : G.neighborFinset x₀ ⊆
            (Nb1 ∩ G.neighborFinset x₀) ∪ (G.neighborFinset x₀ ∩ insert z (T ∪ M)) := fun w hw => by
          have hxw := (G.mem_neighborFinset x₀ w).mp hw
          by_cases hwNb : w ∈ Nb1
          · exact mem_union_left _ (mem_inter.mpr ⟨hwNb, hw⟩)
          · refine mem_union_right _ (mem_inter.mpr ⟨hw, ?_⟩)
            by_cases hwz : w = z
            · rw [hwz]; exact mem_insert_self _ _
            · refine mem_insert_of_mem ?_
              by_cases hwSW : w ∈ S_W
              · exact mem_union_right _ (mem_sdiff.mpr ⟨hwSW, hwNb⟩)
              · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hwz, mem_univ w⟩,
                  fun h => (mem_union.mp h).elim (fun hW => hT_no_W x₀ hx₀T w hW hxw) hwSW⟩)
        have h1 := (card_le_card hsub).trans (card_union_le _ _)
        have h2 : (Nb1 \ G.neighborFinset x₀).card = Nb1.card - (Nb1 ∩ G.neighborFinset x₀).card := by
          rw [card_sdiff, inter_comm]
        have h3 : (Nb1 ∩ G.neighborFinset x₀).card ≤ Nb1.card := card_le_card inter_subset_left
        have h4 : s ≤ (G.neighborFinset x₀).card := by rw [G.card_neighborFinset_eq_degree]; exact hrest x₀ hxz
        have h5 : (insert x₀ (G.neighborFinset x₀ ∩ insert z (T ∪ M))).card =
            (G.neighborFinset x₀ ∩ insert z (T ∪ M)).card + 1 :=
          card_insert_of_notMem fun h => G.irrefl ((G.mem_neighborFinset x₀ x₀).mp (mem_inter.mp h).1)
        omega
      let Cov := insert x₀ (G.neighborFinset x₀ ∩ insert z (T ∪ M))
      have hCov_sub : Cov ⊆ insert z (T ∪ M) :=
        insert_subset (mem_insert_of_mem (mem_union_left _ hx₀T)) inter_subset_right
      have hClose_D : ∀ U : Finset V, U ⊆ Nb1 → u₀ ∈ U → (∀ w ∈ W, ∃ u ∈ U, G.Adj u w) →
          U.card + 2 + ((insert z (T ∪ M)).card - Cov.card) ≤ s - 1 → (2 * s : ℝ) ≤ Ls G := by
        intro U hUsub hu₀U hUdomW hbound
        let D := insert x₀ (insert b₁ U)
        have hD_card : D.card ≤ U.card + 2 := by
          dsimp only [D]; have h1 := card_insert_le x₀ (insert b₁ U); have h2 := card_insert_le b₁ U; omega
        have hD_conn : (G.induce (D : Set V)).Connected :=
          connected_insert_of_adj G (insert b₁ U)
            (connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (hUsub hw))
            x₀ u₀ (mem_insert_of_mem hu₀U) hx₀u₀.symm
        let R := (Finset.univ \ D).filter (fun v => ∀ w ∈ D, ¬ G.Adj w v)
        have hR_sub : R ⊆ insert z (T ∪ M) \ Cov := fun v hv => by
          have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
          refine mem_sdiff.mpr ⟨?_, fun hvCov => ?_⟩
          · by_cases hvz : v = z
            · rw [hvz]; exact mem_insert_self _ _
            · refine mem_insert_of_mem ?_
              by_cases hvW : v ∈ W
              · obtain ⟨u, huU, huv⟩ := hUdomW v hvW
                exact absurd huv (hvno u (mem_insert_of_mem (mem_insert_of_mem huU)))
              · by_cases hvSW : v ∈ S_W
                · by_cases hvNb : v ∈ Nb1
                  · exact absurd ((G.mem_neighborFinset b₁ v).mp hvNb) (hvno b₁ (mem_insert_of_mem (mem_insert_self _ _)))
                  · exact mem_union_right _ (mem_sdiff.mpr ⟨hvSW, hvNb⟩)
                · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvz, mem_univ v⟩,
                    fun h => (mem_union.mp h).elim hvW hvSW⟩)
          · rcases mem_insert.mp hvCov with rfl | hvN
            · exact hvnotD (mem_insert_self _ _)
            · exact hvno x₀ (mem_insert_self _ _) ((G.mem_neighborFinset x₀ v).mp (mem_inter.mp hvN).1)
        have hR_le : R.card ≤ (insert z (T ∪ M)).card - Cov.card := by
          have h1 := card_le_card hR_sub; rwa [card_sdiff, inter_eq_left.mpr hCov_sub] at h1
        have habs := cds_absorption G hConn D ⟨x₀, mem_insert_self _ _⟩ hD_conn
        have h2s : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
        exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s).trans habs
      by_cases hW6 : 6 ≤ W.card
      · obtain ⟨U0, hU0sub, hU0c⟩ := exists_subset_card_eq
          (show 2 ≤ (Nb1.erase u₀).card by rw [card_erase_of_mem hu₀Nb1]; omega)
        have hu₀_not : u₀ ∉ U0 := fun h => (mem_erase.mp (hU0sub h)).1 rfl
        refine hClose_D (insert u₀ U0) (insert_subset hu₀Nb1 (hU0sub.trans (erase_subset _ _)))
          (mem_insert_self _ _)
          (fun w hwW => hW_hit_3 _ ((insert_subset hu₀Nb1 (hU0sub.trans (erase_subset _ _))).trans hNb1_sub)
            (by rw [card_insert_of_notMem hu₀_not, hU0c]) w hwW) ?_
        rw [card_insert_of_notMem hu₀_not, hU0c]; dsimp only [Cov]; omega
      · -- W.card = 5: |B| ≤ 4 < 6 ≤ |Nb1.erase u₀|
        have hW5 : W.card = 5 := by omega
        let B := W.filter (fun w => ¬ G.Adj u₀ w)
        have hB_le4 : B.card ≤ 4 := by
          have hb1_not : b₁ ∉ B := fun h => (mem_filter.mp h).2 ((G.mem_neighborFinset b₁ u₀).mp hu₀Nb1).symm
          have hsub : B ⊆ W.erase b₁ := fun w hw => mem_erase.mpr ⟨fun h => hb1_not (h ▸ hw), (mem_filter.mp hw).1⟩
          have := card_le_card hsub; rw [card_erase_of_mem hb₁W] at this; omega
        let BadB := (Nb1.erase u₀).filter (fun u => ∃ w ∈ B, ¬ G.Adj u w)
        have hBad_le4 : BadB.card ≤ 4 := (hBadB_le u₀ hu₀Nb1 B (Subset.refl _)).trans hB_le4
        obtain ⟨u₁, hu₁⟩ := card_pos.mp (show 0 < ((Nb1.erase u₀) \ BadB).card by
          dsimp only [BadB] at hBad_le4 ⊢
          rw [card_sdiff, inter_eq_left.mpr (filter_subset _ _), card_erase_of_mem hu₀Nb1]; omega)
        have hu₁er := (mem_sdiff.mp hu₁).1; have hu₁not := (mem_sdiff.mp hu₁).2
        have hu₁ne : u₁ ≠ u₀ := (mem_erase.mp hu₁er).1
        refine hClose_D {u₀, u₁}
          (insert_subset hu₀Nb1 (singleton_subset_iff.mpr (mem_erase.mp hu₁er).2)) (mem_insert_self _ _)
          (fun w hwW => by
            by_cases hwu : G.Adj u₀ w
            · exact ⟨u₀, mem_insert_self _ _, hwu⟩
            · by_contra hno; push Not at hno
              exact hu₁not (mem_filter.mpr ⟨hu₁er, w, mem_filter.mpr ⟨hwW, hwu⟩,
                hno u₁ (mem_insert_of_mem (mem_singleton_self _))⟩)) ?_
        rw [card_pair hu₁ne.symm]; dsimp only [Cov]; omega
    · have hx₀_zero : ∀ u ∈ Nb1, ¬ G.Adj x₀ u := fun u hu hxu =>
        hx₀_pos (card_pos.mpr ⟨u, mem_inter.mpr ⟨hu, (G.mem_neighborFinset x₀ u).mpr hxu⟩⟩)
      refine delZ_case2b_branchI_s_sub1_sp G hConn z (by omega) hrest hn W S_W hdisj hzW hzSW hW_nbr
        b₁ hb₁W hNb1_sub hNb1_card x₀ hx₀T hx₀_zero (fun _ u0 hu0 => ?_)
      change u0 ∈ Nb1 ∪ W at hu0
      rcases mem_union.mp hu0 with hu0Nb | hu0W
      · obtain ⟨U0, hU0sub, hU0c⟩ := exists_subset_card_eq
          (show 2 ≤ (Nb1.erase u0).card by rw [card_erase_of_mem hu0Nb]; omega)
        have hu0_not : u0 ∉ U0 := fun h => (mem_erase.mp (hU0sub h)).1 rfl
        let U := insert u0 U0
        have hUsub : U ⊆ Nb1 := insert_subset hu0Nb (hU0sub.trans (erase_subset _ _))
        have hU3 : U.card = 3 := by dsimp only [U]; rw [card_insert_of_notMem hu0_not, hU0c]
        refine ⟨insert b₁ U,
          connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (hUsub hw),
          mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _),
          by have := card_insert_le b₁ U; change (insert b₁ U).card ≤ W.card + Nb1.card - (s + 1); omega,
          fun w hwW => by
            obtain ⟨u, huU, huv⟩ := hW_hit_3 U (hUsub.trans hNb1_sub) (by omega) w hwW
            exact Or.inr ⟨u, mem_insert_of_mem huU, huv⟩⟩
      · by_cases hub : u0 = b₁
        · rw [hub]
          obtain ⟨U, hUsub, hUc⟩ := exists_subset_card_eq (show 3 ≤ Nb1.card by omega)
          refine ⟨insert b₁ U,
            connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (hUsub hw),
            mem_insert_self _ _, mem_insert_self _ _,
            by have := card_insert_le b₁ U; change (insert b₁ U).card ≤ W.card + Nb1.card - (s + 1); omega,
            fun w hwW => by
              obtain ⟨u, huU, huv⟩ := hW_hit_3 U (hUsub.trans hNb1_sub) (by omega) w hwW
              exact Or.inr ⟨u, mem_insert_of_mem huU, huv⟩⟩
        · let Nu0 := Nb1 ∩ G.neighborFinset u0
          have hNu0_pos : 0 < Nu0.card := by
            have hsd := card_sdiff_add_card_inter Nb1 (G.neighborFinset u0)
            have := hW_miss2 u0 hu0W; dsimp only [Nu0]; omega
          obtain ⟨u₁, hu₁⟩ := card_pos.mp hNu0_pos
          have hu₁N := (mem_inter.mp hu₁).1
          have hu₀u₁ : G.Adj u0 u₁ := (G.mem_neighborFinset u0 u₁).mp (mem_inter.mp hu₁).2
          by_cases hW6 : 6 ≤ W.card
          · obtain ⟨U0, hU0sub, hU0c⟩ := exists_subset_card_eq
              (show 2 ≤ (Nb1.erase u₁).card by rw [card_erase_of_mem hu₁N]; omega)
            have hu₁_not : u₁ ∉ U0 := fun h => (mem_erase.mp (hU0sub h)).1 rfl
            let U := insert u₁ U0
            have hUsub : U ⊆ Nb1 := insert_subset hu₁N (hU0sub.trans (erase_subset _ _))
            have hU3 : U.card = 3 := by dsimp only [U]; rw [card_insert_of_notMem hu₁_not, hU0c]
            refine ⟨insert u0 (insert b₁ U),
              connected_insert_of_adj G (insert b₁ U)
                (connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (hUsub hw))
                u0 u₁ (mem_insert_of_mem (mem_insert_self _ _)) hu₀u₁.symm,
              mem_insert_of_mem (mem_insert_self _ _), mem_insert_self _ _,
              by have h1 := card_insert_le u0 (insert b₁ U); have h2 := card_insert_le b₁ U
                 change (insert u0 (insert b₁ U)).card ≤ W.card + Nb1.card - (s + 1); omega,
              fun w hwW => by
                obtain ⟨u, huU, huv⟩ := hW_hit_3 U (hUsub.trans hNb1_sub) (by omega) w hwW
                exact Or.inr ⟨u, mem_insert_of_mem (mem_insert_of_mem huU), huv⟩⟩
          · -- W.card = 5: W' = (W.erase u0).erase b₁ has |W'| = 3, |B'| ≤ 3 < 6 ≤ |Nb1.erase u₁|!
            have hW5 : W.card = 5 := by omega
            let W' := (W.erase u0).erase b₁
            have hW'_le3 : W'.card ≤ 3 := by
              have hbu : b₁ ∈ W.erase u0 := mem_erase.mpr ⟨Ne.symm hub, hb₁W⟩
              dsimp only [W']; rw [card_erase_of_mem hbu, card_erase_of_mem hu0W]; omega
            let B' := W'.filter (fun w => ¬ G.Adj u₁ w)
            have hB'_sub : B' ⊆ W.filter (fun w => ¬ G.Adj u₁ w) := fun w hw =>
              mem_filter.mpr ⟨mem_of_mem_erase (mem_of_mem_erase (mem_filter.mp hw).1), (mem_filter.mp hw).2⟩
            have hBad_le3 : ((Nb1.erase u₁).filter (fun u => ∃ w ∈ B', ¬ G.Adj u w)).card ≤ 3 :=
              (hBadB_le u₁ hu₁N B' hB'_sub).trans ((card_le_card (filter_subset _ _)).trans hW'_le3)
            obtain ⟨u₂, hu₂⟩ := card_pos.mp (show 0 < ((Nb1.erase u₁) \
                (Nb1.erase u₁).filter (fun u => ∃ w ∈ B', ¬ G.Adj u w)).card by
              rw [card_sdiff, inter_eq_left.mpr (filter_subset _ _), card_erase_of_mem hu₁N]; omega)
            have hu₂er := (mem_sdiff.mp hu₂).1; have hu₂not := (mem_sdiff.mp hu₂).2
            have hu₂N : u₂ ∈ Nb1 := (mem_erase.mp hu₂er).2
            refine ⟨{u0, b₁, u₁, u₂},
              connected_insert_of_adj G {b₁, u₁, u₂}
                (connected_insert_star G b₁ {u₁, u₂} fun w hw => by
                  rcases mem_insert.mp hw with hw1 | hw2
                  · rw [hw1]; exact (G.mem_neighborFinset b₁ u₁).mp hu₁N
                  · rw [mem_singleton.mp hw2]; exact (G.mem_neighborFinset b₁ u₂).mp hu₂N)
                u0 u₁ (mem_insert_of_mem (mem_insert_self _ _)) hu₀u₁.symm,
              mem_insert_of_mem (mem_insert_self _ _), mem_insert_self _ _,
              by have h1 := card_insert_le u0 ({b₁, u₁, u₂} : Finset V)
                 have h2 := card_insert_le b₁ ({u₁, u₂} : Finset V)
                 have h3 := card_insert_le u₁ ({u₂} : Finset V); simp at h3
                 change ({u0, b₁, u₁, u₂} : Finset V).card ≤ W.card + Nb1.card - (s + 1); omega,
              fun w hwW => by
                by_cases hwu0 : w = u0
                · exact Or.inl (hwu0 ▸ mem_insert_self _ _)
                · by_cases hwb1 : w = b₁
                  · exact Or.inl (mem_insert_of_mem (hwb1 ▸ mem_insert_self _ _))
                  · by_cases hwu1 : G.Adj u₁ w
                    · exact Or.inr ⟨u₁, by simp, hwu1⟩
                    · by_contra hno; push Not at hno
                      exact hu₂not (mem_filter.mpr ⟨hu₂er, w,
                        mem_filter.mpr ⟨mem_erase.mpr ⟨hwb1, mem_erase.mpr ⟨hwu0, hwW⟩⟩, hwu1⟩,
                        fun hadj => hno.2 u₂ (by simp) hadj⟩)⟩

/-- **Branch I closure for `(9, 8, 2)`** (`W ≥ 4`, `S_W = 10`, `M ≤ 1`). -/
lemma delZ_hoa_branchI_s7to9_s_sub1_9_8_2 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V)
    (hrest : ∀ v : V, v ≠ z → 9 ≤ G.degree v)
    (hn : Fintype.card V = 26)
    (W S_W : Finset V) (hdisj : Disjoint W S_W) (hzW : z ∉ W) (hzSW : z ∉ S_W)
    (hW_nbr : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W)
    (hW_card : 4 ≤ W.card) (hSW_eq : S_W.card = 10)
    (b₁ : V) (hb₁W : b₁ ∈ W) (hb₁z : ¬ G.Adj b₁ z) :
    (18 : ℝ) ≤ Ls G := by
  let T := (Finset.univ.erase z) \ (W ∪ S_W)
  let Nb1 := G.neighborFinset b₁
  let M := S_W \ Nb1
  have hNb1_sub : Nb1 ⊆ S_W := fun u hu =>
    hW_nbr b₁ hb₁W (mem_erase.mpr ⟨fun h => hb₁z (h ▸ (G.mem_neighborFinset b₁ u).mp hu), hu⟩)
  have hNb1_card : 9 ≤ Nb1.card := by
    rw [G.card_neighborFinset_eq_degree]; exact hrest b₁ (fun h => hzW (h ▸ hb₁W))
  have hNb_le : Nb1.card ≤ S_W.card := card_le_card hNb1_sub
  have hM_card : M.card = S_W.card - Nb1.card := by
    dsimp only [M]; rw [card_sdiff, inter_eq_left.mpr hNb1_sub]
  have hM_le1 : M.card ≤ 1 := by omega
  have hz_not_WSW : z ∉ W ∪ S_W := fun h => (mem_union.mp h).elim hzW hzSW
  have hWSW_sub : W ∪ S_W ⊆ Finset.univ.erase z :=
    fun x hx => mem_erase.mpr ⟨fun h => hz_not_WSW (h ▸ hx), mem_univ x⟩
  have hWSW_le : W.card + 10 ≤ 25 := by
    have h1 := card_le_card hWSW_sub
    rw [card_union_of_disjoint hdisj, card_erase_of_mem (mem_univ z), card_univ] at h1; omega
  have hT_card_eq : T.card = 25 - (W.card + 10) := by
    dsimp only [T]; rw [card_sdiff, inter_eq_left.mpr hWSW_sub, card_erase_of_mem (mem_univ z),
      card_univ, card_union_of_disjoint hdisj]; omega
  have hT_le : T.card ≤ 11 := by omega
  have hT_no_W : ∀ x ∈ T, ∀ w ∈ W, ¬ G.Adj x w := fun x hxT w hwW hxw => by
    have hxz : x ≠ z := (mem_erase.mp (mem_sdiff.mp hxT).1).1
    exact (mem_sdiff.mp hxT).2 (mem_union_right _
      (hW_nbr w hwW (mem_erase.mpr ⟨hxz, (G.mem_neighborFinset w x).mpr hxw.symm⟩)))
  have hTM_disj : Disjoint T M := Finset.disjoint_left.mpr fun x hxT hxM =>
    (mem_sdiff.mp hxT).2 (mem_union_right _ (mem_sdiff.mp hxM).1)
  have hTMz_card : (insert z (T ∪ M)).card = 26 - W.card - Nb1.card := by
    have hz_not_TM : z ∉ T ∪ M := fun h => (mem_union.mp h).elim
      (fun hT => (mem_erase.mp (mem_sdiff.mp hT).1).1 rfl) (fun hM => hzSW (mem_sdiff.mp hM).1)
    rw [card_insert_of_notMem hz_not_TM, card_union_of_disjoint hTM_disj, hT_card_eq, hM_card]; omega
  have hW_miss2 : ∀ w ∈ W, (Nb1 \ G.neighborFinset w).card ≤ 2 := fun w hwW => by
    have hdw := hrest w (fun h => hzW (h ▸ hwW)); rw [← G.card_neighborFinset_eq_degree] at hdw
    have her : 8 ≤ ((G.neighborFinset w).erase z).card := by
      by_cases hz : z ∈ G.neighborFinset w
      · rw [card_erase_of_mem hz]; omega
      · rw [erase_eq_of_notMem hz]; omega
    have hsub1 : (G.neighborFinset w).erase z ⊆ S_W ∩ G.neighborFinset w := fun u hu =>
      mem_inter.mpr ⟨hW_nbr w hwW hu, (mem_erase.mp hu).2⟩
    have hc1 := card_le_card hsub1
    have hsd := card_sdiff_add_card_inter S_W (G.neighborFinset w)
    have hsub2 : Nb1 \ G.neighborFinset w ⊆ S_W \ G.neighborFinset w :=
      sdiff_subset_sdiff hNb1_sub (Subset.refl _)
    have := card_le_card hsub2; omega
  have hW_hit_3 : ∀ U : Finset V, U ⊆ S_W → 3 ≤ U.card → ∀ w ∈ W, ∃ u ∈ U, G.Adj u w :=
    fun U hUsub hU3 w hwW => by
      by_contra hno; push Not at hno
      have hsub : (G.neighborFinset w).erase z ⊆ S_W \ U := fun u hu =>
        mem_sdiff.mpr ⟨hW_nbr w hwW hu, fun huU => hno u huU ((G.mem_neighborFinset w u).mp (mem_erase.mp hu).2).symm⟩
      have hle := card_le_card hsub; rw [card_sdiff, inter_eq_left.mpr hUsub] at hle
      have hdw := hrest w (fun h => hzW (h ▸ hwW)); rw [← G.card_neighborFinset_eq_degree] at hdw
      by_cases hz : z ∈ G.neighborFinset w
      · have := card_erase_of_mem hz; omega
      · rw [erase_eq_of_notMem hz] at hle; omega
  have hClose_star : ∀ (U : Finset V) (u : ℕ), U ⊆ Nb1 → U.card = u → 3 ≤ u →
      (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card + M.card + u + 2 ≤ 8 → (18 : ℝ) ≤ Ls G := by
    intro U u hUsub hUc hu3 hbound
    let D := insert b₁ U
    have hD_card : D.card ≤ u + 1 := by dsimp only [D]; have := card_insert_le b₁ U; omega
    have hD_conn : (G.induce (D : Set V)).Connected :=
      connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (hUsub hw)
    let RT := T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)
    let R := (Finset.univ \ D).filter (fun v => ∀ w ∈ D, ¬ G.Adj w v)
    have hR_sub : R ⊆ insert z (M ∪ RT) := fun v hv => by
      have hvno := (mem_filter.mp hv).2
      by_cases hvz : v = z
      · rw [hvz]; exact mem_insert_self _ _
      · refine mem_insert_of_mem ?_
        by_cases hvW : v ∈ W
        · obtain ⟨u', hu'U, hu'v⟩ := hW_hit_3 U (hUsub.trans hNb1_sub) (by omega) v hvW
          exact absurd hu'v (hvno u' (mem_insert_of_mem hu'U))
        · by_cases hvSW : v ∈ S_W
          · by_cases hvNb : v ∈ Nb1
            · exact absurd ((G.mem_neighborFinset b₁ v).mp hvNb) (hvno b₁ (mem_insert_self _ _))
            · exact mem_union_left _ (mem_sdiff.mpr ⟨hvSW, hvNb⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvz, mem_univ v⟩,
              fun h => (mem_union.mp h).elim hvW hvSW⟩, fun w hw => hvno w (mem_insert_of_mem hw)⟩)
    have hR_card : R.card ≤ M.card + RT.card + 1 := by
      have h1 := card_le_card hR_sub; have h2 := card_insert_le z (M ∪ RT); have h3 := card_union_le M RT; omega
    dsimp only [RT] at hR_card
    have habs := cds_absorption G hConn D ⟨b₁, mem_insert_self _ _⟩ hD_conn
    have h18 : 18 ≤ Fintype.card V - D.card - R.card := by omega
    exact (show (18 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h18).trans habs
  have hCov_ge : ∀ x ∈ T, 10 + (Nb1 \ G.neighborFinset x).card ≤
      (insert x (G.neighborFinset x ∩ insert z (T ∪ M))).card + Nb1.card := fun x hxT => by
    have hxz : x ≠ z := (mem_erase.mp (mem_sdiff.mp hxT).1).1
    have hsub : G.neighborFinset x ⊆ (Nb1 ∩ G.neighborFinset x) ∪ (G.neighborFinset x ∩ insert z (T ∪ M)) := fun w hw => by
      have hxw := (G.mem_neighborFinset x w).mp hw
      by_cases hwNb : w ∈ Nb1
      · exact mem_union_left _ (mem_inter.mpr ⟨hwNb, hw⟩)
      · refine mem_union_right _ (mem_inter.mpr ⟨hw, ?_⟩)
        by_cases hwz : w = z
        · rw [hwz]; exact mem_insert_self _ _
        · refine mem_insert_of_mem ?_
          by_cases hwSW : w ∈ S_W
          · exact mem_union_right _ (mem_sdiff.mpr ⟨hwSW, hwNb⟩)
          · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hwz, mem_univ w⟩,
              fun h => (mem_union.mp h).elim (fun hW => hT_no_W x hxT w hW hxw) hwSW⟩)
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h2 : (Nb1 \ G.neighborFinset x).card = Nb1.card - (Nb1 ∩ G.neighborFinset x).card := by rw [card_sdiff, inter_comm]
    have h3 : (Nb1 ∩ G.neighborFinset x).card ≤ Nb1.card := card_le_card inter_subset_left
    have h4 : 9 ≤ (G.neighborFinset x).card := by rw [G.card_neighborFinset_eq_degree]; exact hrest x hxz
    have h5 : (insert x (G.neighborFinset x ∩ insert z (T ∪ M))).card = (G.neighborFinset x ∩ insert z (T ∪ M)).card + 1 :=
      card_insert_of_notMem fun h => G.irrefl ((G.mem_neighborFinset x x).mp (mem_inter.mp h).1)
    omega
  have hClose_D : ∀ x₀ ∈ T, ∀ u₀ ∈ Nb1, G.Adj x₀ u₀ → ∀ U : Finset V, U ⊆ Nb1 → u₀ ∈ U →
      (∀ w ∈ W, ∃ u ∈ U, G.Adj u w) →
      (∃ extra : Finset V, extra ⊆ insert z (T ∪ M) \ insert x₀ (G.neighborFinset x₀ ∩ insert z (T ∪ M)) ∧
        (∀ v ∈ extra, ∃ u ∈ U, G.Adj u v) ∧
        U.card + 2 + ((insert z (T ∪ M)).card - (insert x₀ (G.neighborFinset x₀ ∩ insert z (T ∪ M))).card - extra.card) ≤ 8) →
      (18 : ℝ) ≤ Ls G := by
    intro x₀ hx₀T u₀ hu₀Nb1 hx₀u₀ U hUsub hu₀U hUdomW ⟨extra, hexSub, hexDom, hbound⟩
    let D := insert x₀ (insert b₁ U)
    have hD_card : D.card ≤ U.card + 2 := by
      dsimp only [D]; have h1 := card_insert_le x₀ (insert b₁ U); have h2 := card_insert_le b₁ U; omega
    have hD_conn : (G.induce (D : Set V)).Connected :=
      connected_insert_of_adj G (insert b₁ U)
        (connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (hUsub hw))
        x₀ u₀ (mem_insert_of_mem hu₀U) hx₀u₀.symm
    let Cov := insert x₀ (G.neighborFinset x₀ ∩ insert z (T ∪ M))
    have hCov_sub : Cov ⊆ insert z (T ∪ M) := insert_subset (mem_insert_of_mem (mem_union_left _ hx₀T)) inter_subset_right
    let R := (Finset.univ \ D).filter (fun v => ∀ w ∈ D, ¬ G.Adj w v)
    have hR_sub : R ⊆ (insert z (T ∪ M) \ Cov) \ extra := fun v hv => by
      have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
      refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨?_, fun hvCov => ?_⟩, fun hvEx => ?_⟩
      · by_cases hvz : v = z
        · rw [hvz]; exact mem_insert_self _ _
        · refine mem_insert_of_mem ?_
          by_cases hvW : v ∈ W
          · obtain ⟨u, huU, huv⟩ := hUdomW v hvW
            exact absurd huv (hvno u (mem_insert_of_mem (mem_insert_of_mem huU)))
          · by_cases hvSW : v ∈ S_W
            · by_cases hvNb : v ∈ Nb1
              · exact absurd ((G.mem_neighborFinset b₁ v).mp hvNb) (hvno b₁ (mem_insert_of_mem (mem_insert_self _ _)))
              · exact mem_union_right _ (mem_sdiff.mpr ⟨hvSW, hvNb⟩)
            · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvz, mem_univ v⟩, fun h => (mem_union.mp h).elim hvW hvSW⟩)
      · rcases mem_insert.mp hvCov with rfl | hvN
        · exact hvnotD (mem_insert_self _ _)
        · exact hvno x₀ (mem_insert_self _ _) ((G.mem_neighborFinset x₀ v).mp (mem_inter.mp hvN).1)
      · obtain ⟨u, huU, huv⟩ := hexDom v hvEx; exact hvno u (mem_insert_of_mem (mem_insert_of_mem huU)) huv
    have hR_le : R.card ≤ (insert z (T ∪ M)).card - Cov.card - extra.card := by
      have h1 := card_le_card hR_sub
      rw [card_sdiff, inter_eq_left.mpr hexSub, card_sdiff, inter_eq_left.mpr hCov_sub] at h1; exact h1
    dsimp only [Cov] at hR_le
    have habs := cds_absorption G hConn D ⟨x₀, mem_insert_self _ _⟩ hD_conn
    have h18 : 18 ≤ Fintype.card V - D.card - R.card := by omega
    exact (show (18 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h18).trans habs
  have hBadB_le : ∀ u₀ ∈ Nb1,
      ((Nb1.erase u₀).filter (fun u => ∃ w ∈ W.filter (fun w => ¬ G.Adj u₀ w), ¬ G.Adj u w)).card ≤ W.card - 1 := by
    intro u₀ hu₀
    let B := W.filter (fun w => ¬ G.Adj u₀ w)
    have hB_le : B.card ≤ W.card - 1 := by
      have hb1_not : b₁ ∉ B := fun h => (mem_filter.mp h).2 ((G.mem_neighborFinset b₁ u₀).mp hu₀).symm
      have hsub : B ⊆ W.erase b₁ := fun w hw => mem_erase.mpr ⟨fun h => hb1_not (h ▸ hw), (mem_filter.mp hw).1⟩
      have := card_le_card hsub; rw [card_erase_of_mem hb₁W] at this; exact this
    have hsub : (Nb1.erase u₀).filter (fun u => ∃ w ∈ B, ¬ G.Adj u w) ⊆
        B.biUnion (fun w => (Nb1.erase u₀) \ G.neighborFinset w) := fun u hu => by
      obtain ⟨hu_er, w, hwB, huw⟩ := mem_filter.mp hu
      exact mem_biUnion.mpr ⟨w, hwB, mem_sdiff.mpr ⟨hu_er, fun h => huw ((G.mem_neighborFinset w u).mp h).symm⟩⟩
    calc ((Nb1.erase u₀).filter (fun u => ∃ w ∈ B, ¬ G.Adj u w)).card
        ≤ ∑ w ∈ B, ((Nb1.erase u₀) \ G.neighborFinset w).card := (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ _w ∈ B, 1 := sum_le_sum fun w hwB => by
          have hwW := (mem_filter.mp hwB).1; have hwn := (mem_filter.mp hwB).2
          have hu0_in : u₀ ∈ Nb1 \ G.neighborFinset w :=
            mem_sdiff.mpr ⟨hu₀, fun h => hwn ((G.mem_neighborFinset w u₀).mp h).symm⟩
          have hss : (Nb1.erase u₀) \ G.neighborFinset w ⊆ (Nb1 \ G.neighborFinset w).erase u₀ := fun y hy =>
            mem_erase.mpr ⟨(mem_erase.mp (mem_sdiff.mp hy).1).1,
              mem_sdiff.mpr ⟨(mem_erase.mp (mem_sdiff.mp hy).1).2, (mem_sdiff.mp hy).2⟩⟩
          have hle := card_le_card hss; rw [card_erase_of_mem hu0_in] at hle
          have := hW_miss2 w hwW; omega
      _ = B.card := by simp
      _ ≤ W.card - 1 := hB_le
  by_cases hall6 : ∀ x ∈ T, (Nb1 \ G.neighborFinset x).card ≤ 6
  · have hineq : T.card * Nat.choose 6 3 < 3 * Nat.choose Nb1.card 3 :=
      (Nat.mul_le_mul_right _ hT_le).trans_lt
        ((show 11 * Nat.choose 6 3 < 3 * Nat.choose 9 3 by decide).trans_le
          (Nat.mul_le_mul_left 3 (Nat.choose_le_choose 3 hNb1_card)))
    obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nb1 T hall6 hineq
    exact hClose_star U 3 hUsub hUc le_rfl (by omega)
  · push Not at hall6
    by_cases hge8 : ∃ x₀ ∈ T, 8 ≤ (Nb1 \ G.neighborFinset x₀).card
    · obtain ⟨x₀, hx₀T, hx₀_m⟩ := hge8
      by_cases hx₀_pos : 0 < (Nb1 ∩ G.neighborFinset x₀).card
      · obtain ⟨u₀, hu₀⟩ := card_pos.mp hx₀_pos
        have hu₀Nb1 : u₀ ∈ Nb1 := (mem_inter.mp hu₀).1
        have hx₀u₀ : G.Adj x₀ u₀ := (G.mem_neighborFinset x₀ u₀).mp (mem_inter.mp hu₀).2
        have hCov := hCov_ge x₀ hx₀T
        by_cases hW5 : 5 ≤ W.card
        · obtain ⟨U0, hU0sub, hU0c⟩ := exists_subset_card_eq
            (show 2 ≤ (Nb1.erase u₀).card by rw [card_erase_of_mem hu₀Nb1]; omega)
          have hu₀_not : u₀ ∉ U0 := fun h => (mem_erase.mp (hU0sub h)).1 rfl
          refine hClose_D x₀ hx₀T u₀ hu₀Nb1 hx₀u₀ (insert u₀ U0)
            (insert_subset hu₀Nb1 (hU0sub.trans (erase_subset _ _))) (mem_insert_self _ _)
            (fun w hwW => hW_hit_3 _ ((insert_subset hu₀Nb1 (hU0sub.trans (erase_subset _ _))).trans hNb1_sub)
              (by rw [card_insert_of_notMem hu₀_not, hU0c]) w hwW)
            ⟨∅, empty_subset _, fun _ h => absurd h (notMem_empty _), ?_⟩
          rw [card_insert_of_notMem hu₀_not, hU0c, card_empty, Nat.sub_zero]; omega
        · have hW4 : W.card = 4 := by omega
          let BadB := (Nb1.erase u₀).filter (fun u => ∃ w ∈ W.filter (fun w => ¬ G.Adj u₀ w), ¬ G.Adj u w)
          have hBad_le3 : BadB.card ≤ 3 := (hBadB_le u₀ hu₀Nb1).trans (by omega)
          obtain ⟨u₁, hu₁⟩ := card_pos.mp (show 0 < ((Nb1.erase u₀) \ BadB).card by
            dsimp only [BadB] at hBad_le3 ⊢
            rw [card_sdiff, inter_eq_left.mpr (filter_subset _ _), card_erase_of_mem hu₀Nb1]; omega)
          have hu₁er := (mem_sdiff.mp hu₁).1; have hu₁not := (mem_sdiff.mp hu₁).2
          have hu₁ne : u₁ ≠ u₀ := (mem_erase.mp hu₁er).1
          refine hClose_D x₀ hx₀T u₀ hu₀Nb1 hx₀u₀ {u₀, u₁}
            (insert_subset hu₀Nb1 (singleton_subset_iff.mpr (mem_erase.mp hu₁er).2)) (mem_insert_self _ _)
            (fun w hwW => by
              by_cases hwu : G.Adj u₀ w
              · exact ⟨u₀, mem_insert_self _ _, hwu⟩
              · by_contra hno; push Not at hno
                exact hu₁not (mem_filter.mpr ⟨hu₁er, w, mem_filter.mpr ⟨hwW, hwu⟩,
                  hno u₁ (mem_insert_of_mem (mem_singleton_self _))⟩))
            ⟨∅, empty_subset _, fun _ h => absurd h (notMem_empty _), ?_⟩
          rw [card_pair hu₁ne.symm, card_empty, Nat.sub_zero]; omega
      · have hx₀_zero : ∀ u ∈ Nb1, ¬ G.Adj x₀ u := fun u hu hxu =>
          hx₀_pos (card_pos.mpr ⟨u, mem_inter.mpr ⟨hu, (G.mem_neighborFinset x₀ u).mpr hxu⟩⟩)
        have h18 := delZ_case2b_branchI_s_sub1_sp G hConn z (s := 9) (by omega) hrest (by omega)
          W S_W hdisj hzW hzSW hW_nbr b₁ hb₁W hNb1_sub hNb1_card x₀ hx₀T hx₀_zero (fun _ u0 hu0 => ?_)
        · norm_num at h18; exact h18
        · change u0 ∈ Nb1 ∪ W at hu0
          rcases mem_union.mp hu0 with hu0Nb | hu0W
          · by_cases hW5 : 5 ≤ W.card
            · obtain ⟨U0, hU0sub, hU0c⟩ := exists_subset_card_eq
                (show 2 ≤ (Nb1.erase u0).card by rw [card_erase_of_mem hu0Nb]; omega)
              have hu0_not : u0 ∉ U0 := fun h => (mem_erase.mp (hU0sub h)).1 rfl
              let U := insert u0 U0
              have hUsub : U ⊆ Nb1 := insert_subset hu0Nb (hU0sub.trans (erase_subset _ _))
              have hU3 : U.card = 3 := by dsimp only [U]; rw [card_insert_of_notMem hu0_not, hU0c]
              refine ⟨insert b₁ U,
                connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (hUsub hw),
                mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _),
                by have := card_insert_le b₁ U; change (insert b₁ U).card ≤ W.card + Nb1.card - (9 + 1); omega,
                fun w hwW => by
                  obtain ⟨u, huU, huv⟩ := hW_hit_3 U (hUsub.trans hNb1_sub) (by omega) w hwW
                  exact Or.inr ⟨u, mem_insert_of_mem huU, huv⟩⟩
            · have hW4 : W.card = 4 := by omega
              let BadB := (Nb1.erase u0).filter (fun u => ∃ w ∈ W.filter (fun w => ¬ G.Adj u0 w), ¬ G.Adj u w)
              have hBad_le3 : BadB.card ≤ 3 := (hBadB_le u0 hu0Nb).trans (by omega)
              obtain ⟨u₁, hu₁⟩ := card_pos.mp (show 0 < ((Nb1.erase u0) \ BadB).card by
                dsimp only [BadB] at hBad_le3 ⊢
                rw [card_sdiff, inter_eq_left.mpr (filter_subset _ _), card_erase_of_mem hu0Nb]; omega)
              have hu₁er := (mem_sdiff.mp hu₁).1; have hu₁not := (mem_sdiff.mp hu₁).2
              have hu₁N := (mem_erase.mp hu₁er).2
              refine ⟨{b₁, u0, u₁},
                connected_insert_star G b₁ {u0, u₁} fun w hw => by
                  rcases mem_insert.mp hw with hw0 | hw1
                  · rw [hw0]; exact (G.mem_neighborFinset b₁ u0).mp hu0Nb
                  · rw [mem_singleton.mp hw1]; exact (G.mem_neighborFinset b₁ u₁).mp hu₁N,
                mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _),
                by have h1 := card_insert_le b₁ ({u0, u₁} : Finset V); have h2 := card_insert_le u0 ({u₁} : Finset V); simp at h2
                   change ({b₁, u0, u₁} : Finset V).card ≤ W.card + Nb1.card - (9 + 1); omega,
                fun w hwW => by
                  by_cases hwu : G.Adj u0 w
                  · exact Or.inr ⟨u0, mem_insert_of_mem (mem_insert_self _ _), hwu⟩
                  · by_contra hno; push Not at hno
                    exact hu₁not (mem_filter.mpr ⟨hu₁er, w, mem_filter.mpr ⟨hwW, hwu⟩,
                      fun hadj => hno.2 u₁ (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))) hadj⟩)⟩
          · by_cases hub : u0 = b₁
            · rw [hub]
              by_cases hW5 : 5 ≤ W.card
              · obtain ⟨U, hUsub, hUc⟩ := exists_subset_card_eq (show 3 ≤ Nb1.card by omega)
                refine ⟨insert b₁ U,
                  connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (hUsub hw),
                  mem_insert_self _ _, mem_insert_self _ _,
                  by have := card_insert_le b₁ U; change (insert b₁ U).card ≤ W.card + Nb1.card - (9 + 1); omega,
                  fun w hwW => by
                    obtain ⟨u, huU, huv⟩ := hW_hit_3 U (hUsub.trans hNb1_sub) (by omega) w hwW
                    exact Or.inr ⟨u, mem_insert_of_mem huU, huv⟩⟩
              · have hW4 : W.card = 4 := by omega
                have hBad_le : (Nb1.filter (fun u => ∃ w ∈ W.erase b₁, ¬ G.Adj u w)).card ≤ 6 := by
                  have hsub : Nb1.filter (fun u => ∃ w ∈ W.erase b₁, ¬ G.Adj u w) ⊆
                      (W.erase b₁).biUnion (fun w => Nb1 \ G.neighborFinset w) := fun u hu => by
                    obtain ⟨huN, w, hw, huw⟩ := mem_filter.mp hu
                    exact mem_biUnion.mpr ⟨w, hw, mem_sdiff.mpr ⟨huN, fun h => huw ((G.mem_neighborFinset w u).mp h).symm⟩⟩
                  calc (Nb1.filter (fun u => ∃ w ∈ W.erase b₁, ¬ G.Adj u w)).card
                      ≤ ∑ w ∈ W.erase b₁, (Nb1 \ G.neighborFinset w).card := (card_le_card hsub).trans card_biUnion_le
                    _ ≤ ∑ _w ∈ W.erase b₁, 2 := sum_le_sum fun w hw => hW_miss2 w (mem_erase.mp hw).2
                    _ = 6 := by rw [sum_const, card_erase_of_mem hb₁W, smul_eq_mul]; omega
                obtain ⟨u₁, hu₁⟩ := card_pos.mp (show 0 < (Nb1 \ Nb1.filter (fun u => ∃ w ∈ W.erase b₁, ¬ G.Adj u w)).card by
                  rw [card_sdiff, inter_eq_left.mpr (filter_subset _ _)]; omega)
                have hu₁N := (mem_sdiff.mp hu₁).1; have hu₁not := (mem_sdiff.mp hu₁).2
                refine ⟨{b₁, u₁},
                  connected_insert_star G b₁ {u₁} fun w hw => by rw [mem_singleton.mp hw]; exact (G.mem_neighborFinset b₁ u₁).mp hu₁N,
                  mem_insert_self _ _, mem_insert_self _ _,
                  by have := card_insert_le b₁ ({u₁} : Finset V); simp at this
                     change ({b₁, u₁} : Finset V).card ≤ W.card + Nb1.card - (9 + 1); omega,
                  fun w hwW => by
                    by_cases hwb : w = b₁
                    · exact Or.inl (hwb ▸ mem_insert_self _ _)
                    · by_contra hno; push Not at hno
                      exact hu₁not (mem_filter.mpr ⟨hu₁N, w, mem_erase.mpr ⟨hwb, hwW⟩,
                        fun hadj => hno.2 u₁ (mem_insert_of_mem (mem_singleton_self _)) hadj⟩)⟩
            · let Nu0 := Nb1 ∩ G.neighborFinset u0
              have hNu0_ge7 : 7 ≤ Nu0.card := by
                have hsd := card_sdiff_add_card_inter Nb1 (G.neighborFinset u0)
                have := hW_miss2 u0 hu0W; dsimp only [Nu0]; omega
              by_cases hW6 : 6 ≤ W.card
              · obtain ⟨u₁, hu₁⟩ := card_pos.mp (by omega : 0 < Nu0.card)
                have hu₁N := (mem_inter.mp hu₁).1
                have hu₀u₁ : G.Adj u0 u₁ := (G.mem_neighborFinset u0 u₁).mp (mem_inter.mp hu₁).2
                obtain ⟨U0, hU0sub, hU0c⟩ := exists_subset_card_eq
                  (show 2 ≤ (Nb1.erase u₁).card by rw [card_erase_of_mem hu₁N]; omega)
                have hu₁_not : u₁ ∉ U0 := fun h => (mem_erase.mp (hU0sub h)).1 rfl
                let U := insert u₁ U0
                have hUsub : U ⊆ Nb1 := insert_subset hu₁N (hU0sub.trans (erase_subset _ _))
                have hU3 : U.card = 3 := by dsimp only [U]; rw [card_insert_of_notMem hu₁_not, hU0c]
                refine ⟨insert u0 (insert b₁ U),
                  connected_insert_of_adj G (insert b₁ U)
                    (connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (hUsub hw))
                    u0 u₁ (mem_insert_of_mem (mem_insert_self _ _)) hu₀u₁.symm,
                  mem_insert_of_mem (mem_insert_self _ _), mem_insert_self _ _,
                  by have h1 := card_insert_le u0 (insert b₁ U); have h2 := card_insert_le b₁ U
                     change (insert u0 (insert b₁ U)).card ≤ W.card + Nb1.card - (9 + 1); omega,
                  fun w hwW => by
                    obtain ⟨u, huU, huv⟩ := hW_hit_3 U (hUsub.trans hNb1_sub) (by omega) w hwW
                    exact Or.inr ⟨u, mem_insert_of_mem (mem_insert_of_mem huU), huv⟩⟩
              · -- W.card ≤ 5: W' = (W.erase u0).erase b₁ has |W'| ≤ 3, each misses ≤ 2 of Nu0 (|Nu0| ≥ 7), 6 < 7!
                let W' := (W.erase u0).erase b₁
                have hW'_le3 : W'.card ≤ 3 := by
                  have hbu : b₁ ∈ W.erase u0 := mem_erase.mpr ⟨Ne.symm hub, hb₁W⟩
                  dsimp only [W']; rw [card_erase_of_mem hbu, card_erase_of_mem hu0W]; omega
                have hBad_le : (Nu0.filter (fun u => ∃ w ∈ W', ¬ G.Adj u w)).card ≤ 6 := by
                  have hsub : Nu0.filter (fun u => ∃ w ∈ W', ¬ G.Adj u w) ⊆
                      W'.biUnion (fun w => Nu0 \ G.neighborFinset w) := fun u hu => by
                    obtain ⟨huN, w, hw, huw⟩ := mem_filter.mp hu
                    exact mem_biUnion.mpr ⟨w, hw, mem_sdiff.mpr ⟨huN, fun h => huw ((G.mem_neighborFinset w u).mp h).symm⟩⟩
                  calc (Nu0.filter (fun u => ∃ w ∈ W', ¬ G.Adj u w)).card
                      ≤ ∑ w ∈ W', (Nu0 \ G.neighborFinset w).card := (card_le_card hsub).trans card_biUnion_le
                    _ ≤ ∑ _w ∈ W', 2 := sum_le_sum fun w hw =>
                        (card_le_card (sdiff_subset_sdiff inter_subset_left (Subset.refl _))).trans
                          (hW_miss2 w (mem_of_mem_erase (mem_of_mem_erase hw)))
                    _ = W'.card * 2 := by simp
                    _ ≤ 6 := by omega
                obtain ⟨u₁, hu₁⟩ := card_pos.mp (show 0 < (Nu0 \ Nu0.filter (fun u => ∃ w ∈ W', ¬ G.Adj u w)).card by
                  rw [card_sdiff, inter_eq_left.mpr (filter_subset _ _)]; omega)
                have hu₁Nu := (mem_sdiff.mp hu₁).1; have hu₁not := (mem_sdiff.mp hu₁).2
                have hu₁N := (mem_inter.mp hu₁Nu).1
                have hu₀u₁ : G.Adj u0 u₁ := (G.mem_neighborFinset u0 u₁).mp (mem_inter.mp hu₁Nu).2
                refine ⟨{u0, b₁, u₁},
                  connected_insert_of_adj G {b₁, u₁}
                    (connected_insert_star G b₁ {u₁} fun w hw => by rw [mem_singleton.mp hw]; exact (G.mem_neighborFinset b₁ u₁).mp hu₁N)
                    u0 u₁ (mem_insert_of_mem (mem_singleton_self _)) hu₀u₁.symm,
                  mem_insert_of_mem (mem_insert_self _ _), mem_insert_self _ _,
                  by have h1 := card_insert_le u0 ({b₁, u₁} : Finset V); have h2 := card_insert_le b₁ ({u₁} : Finset V); simp at h2
                     change ({u0, b₁, u₁} : Finset V).card ≤ W.card + Nb1.card - (9 + 1); omega,
                  fun w hwW => by
                    by_cases hwu0 : w = u0
                    · exact Or.inl (hwu0 ▸ mem_insert_self _ _)
                    · by_cases hwb1 : w = b₁
                      · exact Or.inl (mem_insert_of_mem (hwb1 ▸ mem_insert_self _ _))
                      · by_contra hno; push Not at hno
                        exact hu₁not (mem_filter.mpr ⟨hu₁Nu, w, mem_erase.mpr ⟨hwb1, mem_erase.mpr ⟨hwu0, hwW⟩⟩,
                          fun hadj => hno.2 u₁ (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))) hadj⟩)⟩
    · -- ∀ x ∈ T, miss ≤ 7 AND ∃ x₀ ∈ T, miss = 7
      push Not at hge8
      obtain ⟨x₀, hx₀T, hx₀_m⟩ := hall6
      have hx₀_pos : 0 < (Nb1 ∩ G.neighborFinset x₀).card := by
        have h1 : (Nb1 \ G.neighborFinset x₀).card = Nb1.card - (Nb1 ∩ G.neighborFinset x₀).card := by rw [card_sdiff, inter_comm]
        have h2 := hge8 x₀ hx₀T; omega
      obtain ⟨u₀, hu₀⟩ := card_pos.mp hx₀_pos
      have hu₀Nb1 : u₀ ∈ Nb1 := (mem_inter.mp hu₀).1
      have hx₀u₀ : G.Adj x₀ u₀ := (G.mem_neighborFinset x₀ u₀).mp (mem_inter.mp hu₀).2
      have hCov := hCov_ge x₀ hx₀T
      let Cov := insert x₀ (G.neighborFinset x₀ ∩ insert z (T ∪ M))
      have hCov_sub : Cov ⊆ insert z (T ∪ M) := insert_subset (mem_insert_of_mem (mem_union_left _ hx₀T)) inter_subset_right
      by_cases hRem3 : (insert z (T ∪ M)).card - Cov.card ≤ 3
      · obtain ⟨U0, hU0sub, hU0c⟩ := exists_subset_card_eq
          (show 2 ≤ (Nb1.erase u₀).card by rw [card_erase_of_mem hu₀Nb1]; omega)
        have hu₀_not : u₀ ∉ U0 := fun h => (mem_erase.mp (hU0sub h)).1 rfl
        refine hClose_D x₀ hx₀T u₀ hu₀Nb1 hx₀u₀ (insert u₀ U0)
          (insert_subset hu₀Nb1 (hU0sub.trans (erase_subset _ _))) (mem_insert_self _ _)
          (fun w hwW => hW_hit_3 _ ((insert_subset hu₀Nb1 (hU0sub.trans (erase_subset _ _))).trans hNb1_sub)
            (by rw [card_insert_of_notMem hu₀_not, hU0c]) w hwW)
          ⟨∅, empty_subset _, fun _ h => absurd h (notMem_empty _), ?_⟩
        rw [card_insert_of_notMem hu₀_not, hU0c, card_empty, Nat.sub_zero]; dsimp only [Cov] at hRem3; omega
      · by_cases hRem4 : (insert z (T ∪ M)).card - Cov.card = 4
        · have hW_le5 : W.card ≤ 5 := by dsimp only [Cov] at hRem4; omega
          let BadB := (Nb1.erase u₀).filter (fun u => ∃ w ∈ W.filter (fun w => ¬ G.Adj u₀ w), ¬ G.Adj u w)
          have hBad_le4 : BadB.card ≤ 4 := (hBadB_le u₀ hu₀Nb1).trans (by omega)
          obtain ⟨u₁, hu₁⟩ := card_pos.mp (show 0 < ((Nb1.erase u₀) \ BadB).card by
            dsimp only [BadB] at hBad_le4 ⊢
            rw [card_sdiff, inter_eq_left.mpr (filter_subset _ _), card_erase_of_mem hu₀Nb1]; omega)
          have hu₁er := (mem_sdiff.mp hu₁).1; have hu₁not := (mem_sdiff.mp hu₁).2
          have hu₁ne : u₁ ≠ u₀ := (mem_erase.mp hu₁er).1
          refine hClose_D x₀ hx₀T u₀ hu₀Nb1 hx₀u₀ {u₀, u₁}
            (insert_subset hu₀Nb1 (singleton_subset_iff.mpr (mem_erase.mp hu₁er).2)) (mem_insert_self _ _)
            (fun w hwW => by
              by_cases hwu : G.Adj u₀ w
              · exact ⟨u₀, mem_insert_self _ _, hwu⟩
              · by_contra hno; push Not at hno
                exact hu₁not (mem_filter.mpr ⟨hu₁er, w, mem_filter.mpr ⟨hwW, hwu⟩,
                  hno u₁ (mem_insert_of_mem (mem_singleton_self _))⟩))
            ⟨∅, empty_subset _, fun _ h => absurd h (notMem_empty _), ?_⟩
          rw [card_pair hu₁ne.symm, card_empty, Nat.sub_zero]; dsimp only [Cov] at hRem4; omega
        · -- |Rem| = 5, W.card = 4, |BadB| ≤ 3, |Rem ∩ T| ≥ 3!
          have hCov_le : Cov.card ≤ (insert z (T ∪ M)).card := card_le_card hCov_sub
          have hRem5 : (insert z (T ∪ M)).card - Cov.card = 5 := by dsimp only [Cov] at hRem3 hRem4 hCov_le ⊢; omega
          have hW4 : W.card = 4 := by dsimp only [Cov] at hRem5; omega
          let BadB := (Nb1.erase u₀).filter (fun u => ∃ w ∈ W.filter (fun w => ¬ G.Adj u₀ w), ¬ G.Adj u w)
          let GoodB := (Nb1.erase u₀) \ BadB
          have hBad_le : BadB.card ≤ 3 := (hBadB_le u₀ hu₀Nb1).trans (by omega)
          have hGood_pos : 0 < GoodB.card := by
            dsimp only [GoodB, BadB] at hBad_le ⊢
            rw [card_sdiff, inter_eq_left.mpr (filter_subset _ _), card_erase_of_mem hu₀Nb1]; omega
          let RemT := (insert z (T ∪ M) \ Cov).filter (fun y => y ∈ T)
          have hRemT_ge3 : 3 ≤ RemT.card := by
            have hsub : (insert z (T ∪ M) \ Cov) \ RemT ⊆ insert z M := fun v hv => by
              have hv1 := (mem_sdiff.mp (mem_sdiff.mp hv).1).1
              have hvnotT : v ∉ T := fun hT => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1, hT⟩)
              rcases mem_insert.mp hv1 with rfl | hvTM
              · exact mem_insert_self _ _
              · rcases mem_union.mp hvTM with hT | hM
                · exact absurd hT hvnotT
                · exact mem_insert_of_mem hM
            have h1 := card_le_card hsub; have h2 := card_insert_le z M
            dsimp only [RemT] at h1 ⊢
            rw [card_sdiff, inter_eq_left.mpr (filter_subset _ _), card_sdiff, inter_eq_left.mpr hCov_sub] at h1; omega
          have hGood_dom : ∀ u₁ ∈ GoodB, ∀ w ∈ W, ∃ u ∈ ({u₀, u₁} : Finset V), G.Adj u w := fun u₁ hu₁ w hwW => by
            by_cases hwu : G.Adj u₀ w
            · exact ⟨u₀, mem_insert_self _ _, hwu⟩
            · by_contra hno; push Not at hno
              exact (mem_sdiff.mp hu₁).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu₁).1, w, mem_filter.mpr ⟨hwW, hwu⟩,
                hno u₁ (mem_insert_of_mem (mem_singleton_self _))⟩)
          by_cases hu0_hit : ∃ y ∈ RemT, G.Adj u₀ y
          · obtain ⟨y, hyRT, hu0y⟩ := hu0_hit
            obtain ⟨u₁, hu₁G⟩ := card_pos.mp hGood_pos
            have hu₁er := (mem_sdiff.mp hu₁G).1; have hu₁ne : u₁ ≠ u₀ := (mem_erase.mp hu₁er).1
            refine hClose_D x₀ hx₀T u₀ hu₀Nb1 hx₀u₀ {u₀, u₁}
              (insert_subset hu₀Nb1 (singleton_subset_iff.mpr (mem_erase.mp hu₁er).2)) (mem_insert_self _ _)
              (hGood_dom u₁ hu₁G) ⟨{y}, singleton_subset_iff.mpr (mem_filter.mp hyRT).1,
                fun v hv => by rw [mem_singleton.mp hv]; exact ⟨u₀, mem_insert_self _ _, hu0y⟩, ?_⟩
            rw [card_pair hu₁ne.symm, card_singleton]; dsimp only [Cov] at hRem5; omega
          · push Not at hu0_hit
            by_cases hGood_hit : ∃ u₁ ∈ GoodB, ∃ y ∈ RemT, G.Adj u₁ y
            · obtain ⟨u₁, hu₁G, y, hyRT, hu1y⟩ := hGood_hit
              have hu₁er := (mem_sdiff.mp hu₁G).1; have hu₁ne : u₁ ≠ u₀ := (mem_erase.mp hu₁er).1
              refine hClose_D x₀ hx₀T u₀ hu₀Nb1 hx₀u₀ {u₀, u₁}
                (insert_subset hu₀Nb1 (singleton_subset_iff.mpr (mem_erase.mp hu₁er).2)) (mem_insert_self _ _)
                (hGood_dom u₁ hu₁G) ⟨{y}, singleton_subset_iff.mpr (mem_filter.mp hyRT).1,
                  fun v hv => by rw [mem_singleton.mp hv]; exact ⟨u₁, mem_insert_of_mem (mem_singleton_self _), hu1y⟩, ?_⟩
              rw [card_pair hu₁ne.symm, card_singleton]; dsimp only [Cov] at hRem5; omega
            · push Not at hGood_hit
              have hBad_deg : ∀ y ∈ RemT, 2 ≤ (BadB ∩ G.neighborFinset y).card := fun y hyRT => by
                have hyT := (mem_filter.mp hyRT).2
                have hsub : Nb1 ∩ G.neighborFinset y ⊆ BadB ∩ G.neighborFinset y := fun u hu => by
                  have huN := (mem_inter.mp hu).1; have hyu := (mem_inter.mp hu).2
                  have hune : u ≠ u₀ := fun h => hu0_hit y hyRT (h ▸ ((G.mem_neighborFinset y u).mp hyu).symm)
                  have huer : u ∈ Nb1.erase u₀ := mem_erase.mpr ⟨hune, huN⟩
                  have huB : u ∈ BadB := by
                    by_contra hnot
                    exact hGood_hit u (mem_sdiff.mpr ⟨huer, hnot⟩) y hyRT ((G.mem_neighborFinset y u).mp hyu).symm
                  exact mem_inter.mpr ⟨huB, hyu⟩
                have h1 := card_le_card hsub
                have hsd := card_sdiff_add_card_inter Nb1 (G.neighborFinset y)
                have hle7 := hge8 y hyT; omega
              obtain ⟨u₁, hu₁B, hhit2⟩ := exists_greedy_hit_gt G BadB RemT (d := 2) (t := 1) hBad_deg (by omega)
              obtain ⟨u₂, hu₂G⟩ := card_pos.mp hGood_pos
              have hu₁er : u₁ ∈ Nb1.erase u₀ := (mem_filter.mp hu₁B).1
              have hu₂er : u₂ ∈ Nb1.erase u₀ := (mem_sdiff.mp hu₂G).1
              let U : Finset V := {u₀, u₁, u₂}
              have hU_card : U.card ≤ 3 := by
                dsimp only [U]; have h1 := card_insert_le u₀ ({u₁, u₂} : Finset V)
                have h2 := card_insert_le u₁ ({u₂} : Finset V); simp at h2; omega
              refine hClose_D x₀ hx₀T u₀ hu₀Nb1 hx₀u₀ U
                (insert_subset hu₀Nb1 (insert_subset (mem_erase.mp hu₁er).2 (singleton_subset_iff.mpr (mem_erase.mp hu₂er).2)))
                (mem_insert_self _ _)
                (fun w hwW => by
                  obtain ⟨u, hu2, huw⟩ := hGood_dom u₂ hu₂G w hwW
                  rcases mem_insert.mp hu2 with hu0 | hu2'
                  · rw [hu0] at huw; exact ⟨u₀, mem_insert_self _ _, huw⟩
                  · rw [mem_singleton.mp hu2'] at huw
                    exact ⟨u₂, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)), huw⟩)
                ⟨RemT.filter (fun y => G.Adj u₁ y),
                  fun y hy => (mem_filter.mp (mem_filter.mp hy).1).1,
                  fun y hy => ⟨u₁, mem_insert_of_mem (mem_insert_self _ _), (mem_filter.mp hy).2⟩, ?_⟩
              dsimp only [Cov] at hRem5; omega

/-- **Branch I closure for `(9, 8, 3)`** (`W ≥ 5`, `S_W = 11`, `M ≤ 2`). -/
lemma delZ_hoa_branchI_s7to9_s_sub1_9_8_3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V)
    (hrest : ∀ v : V, v ≠ z → 9 ≤ G.degree v)
    (hn : Fintype.card V = 26)
    (W S_W : Finset V) (hdisj : Disjoint W S_W) (hzW : z ∉ W) (hzSW : z ∉ S_W)
    (hW_nbr : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W)
    (hW_card : 5 ≤ W.card) (hSW_eq : S_W.card = 11)
    (b₁ : V) (hb₁W : b₁ ∈ W) (hb₁z : ¬ G.Adj b₁ z) :
    (18 : ℝ) ≤ Ls G := by
  let T := (Finset.univ.erase z) \ (W ∪ S_W)
  let Nb1 := G.neighborFinset b₁
  let M := S_W \ Nb1
  have hNb1_sub : Nb1 ⊆ S_W := fun u hu =>
    hW_nbr b₁ hb₁W (mem_erase.mpr ⟨fun h => hb₁z (h ▸ (G.mem_neighborFinset b₁ u).mp hu), hu⟩)
  have hNb1_card : 9 ≤ Nb1.card := by
    rw [G.card_neighborFinset_eq_degree]; exact hrest b₁ (fun h => hzW (h ▸ hb₁W))
  have hNb_le : Nb1.card ≤ S_W.card := card_le_card hNb1_sub
  have hM_card : M.card = S_W.card - Nb1.card := by
    dsimp only [M]; rw [card_sdiff, inter_eq_left.mpr hNb1_sub]
  have hM_le2 : M.card ≤ 2 := by omega
  have hz_not_WSW : z ∉ W ∪ S_W := fun h => (mem_union.mp h).elim hzW hzSW
  have hWSW_sub : W ∪ S_W ⊆ Finset.univ.erase z :=
    fun x hx => mem_erase.mpr ⟨fun h => hz_not_WSW (h ▸ hx), mem_univ x⟩
  have hWSW_le : W.card + 11 ≤ 25 := by
    have h1 := card_le_card hWSW_sub
    rw [card_union_of_disjoint hdisj, card_erase_of_mem (mem_univ z), card_univ] at h1; omega
  have hT_card_eq : T.card = 25 - (W.card + 11) := by
    dsimp only [T]; rw [card_sdiff, inter_eq_left.mpr hWSW_sub, card_erase_of_mem (mem_univ z),
      card_univ, card_union_of_disjoint hdisj]; omega
  have hT_le9 : T.card ≤ 9 := by omega
  have hT_no_W : ∀ x ∈ T, ∀ w ∈ W, ¬ G.Adj x w := fun x hxT w hwW hxw => by
    have hxz : x ≠ z := (mem_erase.mp (mem_sdiff.mp hxT).1).1
    exact (mem_sdiff.mp hxT).2 (mem_union_right _
      (hW_nbr w hwW (mem_erase.mpr ⟨hxz, (G.mem_neighborFinset w x).mpr hxw.symm⟩)))
  have hTM_disj : Disjoint T M := Finset.disjoint_left.mpr fun x hxT hxM =>
    (mem_sdiff.mp hxT).2 (mem_union_right _ (mem_sdiff.mp hxM).1)
  have hTMz_card : (insert z (T ∪ M)).card = 26 - W.card - Nb1.card := by
    have hz_not_TM : z ∉ T ∪ M := fun h => (mem_union.mp h).elim
      (fun hT => (mem_erase.mp (mem_sdiff.mp hT).1).1 rfl) (fun hM => hzSW (mem_sdiff.mp hM).1)
    rw [card_insert_of_notMem hz_not_TM, card_union_of_disjoint hTM_disj, hT_card_eq, hM_card]; omega
  have hW_miss3 : ∀ w ∈ W, (Nb1 \ G.neighborFinset w).card ≤ 3 := fun w hwW => by
    have hdw := hrest w (fun h => hzW (h ▸ hwW)); rw [← G.card_neighborFinset_eq_degree] at hdw
    have her : 8 ≤ ((G.neighborFinset w).erase z).card := by
      by_cases hz : z ∈ G.neighborFinset w
      · rw [card_erase_of_mem hz]; omega
      · rw [erase_eq_of_notMem hz]; omega
    have hsub1 : (G.neighborFinset w).erase z ⊆ S_W ∩ G.neighborFinset w := fun u hu =>
      mem_inter.mpr ⟨hW_nbr w hwW hu, (mem_erase.mp hu).2⟩
    have hc1 := card_le_card hsub1
    have hsd := card_sdiff_add_card_inter S_W (G.neighborFinset w)
    have hsub2 : Nb1 \ G.neighborFinset w ⊆ S_W \ G.neighborFinset w :=
      sdiff_subset_sdiff hNb1_sub (Subset.refl _)
    have := card_le_card hsub2; omega
  have hW_hit_4 : ∀ U : Finset V, U ⊆ S_W → 4 ≤ U.card → ∀ w ∈ W, ∃ u ∈ U, G.Adj u w :=
    fun U hUsub hU4 w hwW => by
      by_contra hno; push Not at hno
      have hsub : (G.neighborFinset w).erase z ⊆ S_W \ U := fun u hu =>
        mem_sdiff.mpr ⟨hW_nbr w hwW hu, fun huU => hno u huU ((G.mem_neighborFinset w u).mp (mem_erase.mp hu).2).symm⟩
      have hle := card_le_card hsub; rw [card_sdiff, inter_eq_left.mpr hUsub] at hle
      have hdw := hrest w (fun h => hzW (h ▸ hwW)); rw [← G.card_neighborFinset_eq_degree] at hdw
      by_cases hz : z ∈ G.neighborFinset w
      · have := card_erase_of_mem hz; omega
      · rw [erase_eq_of_notMem hz] at hle; omega
  have hClose_star4 : ∀ U : Finset V, U ⊆ Nb1 → U.card = 4 →
      (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card + M.card + 6 ≤ 8 → (18 : ℝ) ≤ Ls G := by
    intro U hUsub hUc hbound
    let D := insert b₁ U
    have hD_card : D.card ≤ 5 := by dsimp only [D]; have := card_insert_le b₁ U; omega
    have hD_conn : (G.induce (D : Set V)).Connected :=
      connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (hUsub hw)
    let RT := T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)
    let R := (Finset.univ \ D).filter (fun v => ∀ w ∈ D, ¬ G.Adj w v)
    have hR_sub : R ⊆ insert z (M ∪ RT) := fun v hv => by
      have hvno := (mem_filter.mp hv).2
      by_cases hvz : v = z
      · rw [hvz]; exact mem_insert_self _ _
      · refine mem_insert_of_mem ?_
        by_cases hvW : v ∈ W
        · obtain ⟨u, huU, huv⟩ := hW_hit_4 U (hUsub.trans hNb1_sub) (by omega) v hvW
          exact absurd huv (hvno u (mem_insert_of_mem huU))
        · by_cases hvSW : v ∈ S_W
          · by_cases hvNb : v ∈ Nb1
            · exact absurd ((G.mem_neighborFinset b₁ v).mp hvNb) (hvno b₁ (mem_insert_self _ _))
            · exact mem_union_left _ (mem_sdiff.mpr ⟨hvSW, hvNb⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvz, mem_univ v⟩,
              fun h => (mem_union.mp h).elim hvW hvSW⟩, fun w hw => hvno w (mem_insert_of_mem hw)⟩)
    have hR_card : R.card ≤ M.card + RT.card + 1 := by
      have h1 := card_le_card hR_sub; have h2 := card_insert_le z (M ∪ RT); have h3 := card_union_le M RT; omega
    dsimp only [RT] at hR_card
    have habs := cds_absorption G hConn D ⟨b₁, mem_insert_self _ _⟩ hD_conn
    have h18 : 18 ≤ Fintype.card V - D.card - R.card := by omega
    exact (show (18 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h18).trans habs
  have hBadPairs_le : ∀ u₀ ∈ Nb1, ∀ (B : Finset V), B ⊆ W.filter (fun w => ¬ G.Adj u₀ w) →
      (((Nb1.erase u₀).powersetCard 2).filter (fun U0 => ∃ w ∈ B, ∀ u ∈ U0, ¬ G.Adj u w)).card ≤ B.card := by
    intro u₀ hu₀Nb1 B hBsub
    have hmissB : ∀ w ∈ B, ((Nb1.erase u₀) \ G.neighborFinset w).card ≤ 2 := fun w hw => by
      have hwW : w ∈ W := (mem_filter.mp (hBsub hw)).1
      have hwu : ¬ G.Adj u₀ w := (mem_filter.mp (hBsub hw)).2
      have hu0_in : u₀ ∈ Nb1 \ G.neighborFinset w :=
        mem_sdiff.mpr ⟨hu₀Nb1, fun h => hwu ((G.mem_neighborFinset w u₀).mp h).symm⟩
      have hss : (Nb1.erase u₀) \ G.neighborFinset w ⊆ (Nb1 \ G.neighborFinset w).erase u₀ := fun y hy =>
        mem_erase.mpr ⟨(mem_erase.mp (mem_sdiff.mp hy).1).1,
          mem_sdiff.mpr ⟨(mem_erase.mp (mem_sdiff.mp hy).1).2, (mem_sdiff.mp hy).2⟩⟩
      have hle := card_le_card hss; rw [card_erase_of_mem hu0_in] at hle
      have := hW_miss3 w hwW; omega
    have hsub : ((Nb1.erase u₀).powersetCard 2).filter (fun U0 => ∃ w ∈ B, ∀ u ∈ U0, ¬ G.Adj u w) ⊆
        B.biUnion (fun w => ((Nb1.erase u₀) \ G.neighborFinset w).powersetCard 2) := fun U0 hU0 => by
      obtain ⟨hU0Pu, w, hwB, hwNo⟩ := mem_filter.mp hU0
      obtain ⟨hU0sub, hU0c⟩ := mem_powersetCard.mp hU0Pu
      exact mem_biUnion.mpr ⟨w, hwB, mem_powersetCard.mpr ⟨fun u hu => mem_sdiff.mpr ⟨hU0sub hu,
        fun hwu => hwNo u hu ((G.mem_neighborFinset w u).mp hwu).symm⟩, hU0c⟩⟩
    calc (((Nb1.erase u₀).powersetCard 2).filter (fun U0 => ∃ w ∈ B, ∀ u ∈ U0, ¬ G.Adj u w)).card
        ≤ ∑ w ∈ B, (((Nb1.erase u₀) \ G.neighborFinset w).powersetCard 2).card :=
          (card_le_card hsub).trans card_biUnion_le
      _ = ∑ w ∈ B, Nat.choose ((Nb1.erase u₀) \ G.neighborFinset w).card 2 :=
          sum_congr rfl fun w _ => card_powersetCard 2 _
      _ ≤ ∑ _w ∈ B, Nat.choose 2 2 := sum_le_sum fun w hw => Nat.choose_le_choose 2 (hmissB w hw)
      _ = B.card := by simp
  by_cases hall6 : ∀ x ∈ T, (Nb1 \ G.neighborFinset x).card ≤ 6
  · by_cases hNb10 : 10 ≤ Nb1.card
    · have hineq : T.card * Nat.choose 6 4 < 2 * Nat.choose Nb1.card 4 :=
        (Nat.mul_le_mul_right _ hT_le9).trans_lt
          ((show 9 * Nat.choose 6 4 < 2 * Nat.choose 10 4 by decide).trans_le
            (Nat.mul_le_mul_left 2 (Nat.choose_le_choose 4 hNb10)))
      obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nb1 T hall6 hineq
      exact hClose_star4 U hUsub hUc (by omega)
    · -- Nb1.card = 9, d = 3: 4-step greedy 9 → 6 → 3 → 1 → 0
      have hNb9 : Nb1.card = 9 := by omega
      have hdeg3 : ∀ x ∈ T, 3 ≤ (Nb1 ∩ G.neighborFinset x).card := fun x hx => by
        have h1 : (Nb1 \ G.neighborFinset x).card = Nb1.card - (Nb1 ∩ G.neighborFinset x).card := by
          rw [card_sdiff, inter_comm]
        have h2 := hall6 x hx; omega
      obtain ⟨u₁, hu₁, hT1c, hd1⟩ := greedy_step_drop G 3 Nb1 T 6 (by omega) hdeg3 (fun _ => by rw [hNb9]; omega)
      let A1 := Nb1.erase u₁; let T1 := T.filter (fun x => ¬ G.Adj u₁ x)
      have hA1c : A1.card = 8 := by dsimp only [A1]; rw [card_erase_of_mem hu₁]; omega
      have hT1c' : T1.card ≤ 6 := hT1c
      obtain ⟨u₂, hu₂, hT2c, hd2⟩ := greedy_step_drop G 3 A1 T1 3 (by omega) hd1 (fun _ => by rw [hA1c]; omega)
      let A2 := A1.erase u₂; let T2 := T1.filter (fun x => ¬ G.Adj u₂ x)
      have hA2c : A2.card = 7 := by dsimp only [A2]; rw [card_erase_of_mem hu₂]; omega
      have hT2c' : T2.card ≤ 3 := hT2c
      obtain ⟨u₃, hu₃, hT3c, hd3⟩ := greedy_step_drop G 3 A2 T2 1 (by omega) hd2 (fun _ => by rw [hA2c]; omega)
      let A3 := A2.erase u₃; let T3 := T2.filter (fun x => ¬ G.Adj u₃ x)
      have hA3c : A3.card = 6 := by dsimp only [A3]; rw [card_erase_of_mem hu₃]; omega
      have hT3c' : T3.card ≤ 1 := hT3c
      obtain ⟨u₄, hu₄, hT4c, _⟩ := greedy_step_drop G 3 A3 T3 0 (by omega) hd3 (fun _ => by rw [hA3c]; omega)
      let U : Finset V := {u₁, u₂, u₃, u₄}
      have hu12 : u₁ ≠ u₂ := (mem_erase.mp hu₂).1.symm
      have hu13 : u₁ ≠ u₃ := (mem_erase.mp (mem_of_mem_erase hu₃)).1.symm
      have hu14 : u₁ ≠ u₄ := (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase hu₄))).1.symm
      have hu23 : u₂ ≠ u₃ := (mem_erase.mp hu₃).1.symm
      have hu24 : u₂ ≠ u₄ := (mem_erase.mp (mem_of_mem_erase hu₄)).1.symm
      have hu34 : u₃ ≠ u₄ := (mem_erase.mp hu₄).1.symm
      have hUc : U.card = 4 := by
        dsimp only [U]
        rw [card_insert_of_notMem (by simp [hu12, hu13, hu14]),
            card_insert_of_notMem (by simp [hu23, hu24]),
            card_insert_of_notMem (by simp [hu34]), card_singleton]
      have hUsub : U ⊆ Nb1 := insert_subset hu₁ (insert_subset (mem_of_mem_erase hu₂)
        (insert_subset (mem_of_mem_erase (mem_of_mem_erase hu₃))
          (singleton_subset_iff.mpr (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hu₄))))))
      have hRT_sub : T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x) ⊆ T3.filter (fun x => ¬ G.Adj u₄ x) := fun x hx => by
        have hxT := (mem_filter.mp hx).1; have hno := (mem_filter.mp hx).2
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hxT,
          hno u₁ (mem_insert_self _ _)⟩, hno u₂ (mem_insert_of_mem (mem_insert_self _ _))⟩,
          hno u₃ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))⟩,
          hno u₄ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))⟩
      have hRT_le0 : (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card ≤ 0 := (card_le_card hRT_sub).trans hT4c
      exact hClose_star4 U hUsub hUc (by omega)
  · push Not at hall6
    have hCov_ge : ∀ x ∈ T, 10 + (Nb1 \ G.neighborFinset x).card ≤
        (insert x (G.neighborFinset x ∩ insert z (T ∪ M))).card + Nb1.card := fun x hxT => by
      have hxz : x ≠ z := (mem_erase.mp (mem_sdiff.mp hxT).1).1
      have hsub : G.neighborFinset x ⊆
          (Nb1 ∩ G.neighborFinset x) ∪ (G.neighborFinset x ∩ insert z (T ∪ M)) := fun w hw => by
        have hxw := (G.mem_neighborFinset x w).mp hw
        by_cases hwNb : w ∈ Nb1
        · exact mem_union_left _ (mem_inter.mpr ⟨hwNb, hw⟩)
        · refine mem_union_right _ (mem_inter.mpr ⟨hw, ?_⟩)
          by_cases hwz : w = z
          · rw [hwz]; exact mem_insert_self _ _
          · refine mem_insert_of_mem ?_
            by_cases hwSW : w ∈ S_W
            · exact mem_union_right _ (mem_sdiff.mpr ⟨hwSW, hwNb⟩)
            · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hwz, mem_univ w⟩,
                fun h => (mem_union.mp h).elim (fun hW => hT_no_W x hxT w hW hxw) hwSW⟩)
      have h1 := (card_le_card hsub).trans (card_union_le _ _)
      have h2 : (Nb1 \ G.neighborFinset x).card = Nb1.card - (Nb1 ∩ G.neighborFinset x).card := by
        rw [card_sdiff, inter_comm]
      have h3 : (Nb1 ∩ G.neighborFinset x).card ≤ Nb1.card := card_le_card inter_subset_left
      have h4 : 9 ≤ (G.neighborFinset x).card := by rw [G.card_neighborFinset_eq_degree]; exact hrest x hxz
      have h5 : (insert x (G.neighborFinset x ∩ insert z (T ∪ M))).card =
          (G.neighborFinset x ∩ insert z (T ∪ M)).card + 1 :=
        card_insert_of_notMem fun h => G.irrefl ((G.mem_neighborFinset x x).mp (mem_inter.mp h).1)
      omega
    have hClose_D5 : ∀ x₀ ∈ T, ∀ u₀ ∈ Nb1, G.Adj x₀ u₀ →
        ∀ U : Finset V, U ⊆ Nb1 → u₀ ∈ U → U.card = 3 → (∀ w ∈ W, ∃ u ∈ U, G.Adj u w) →
        (∃ extra : Finset V, extra ⊆ insert z (T ∪ M) \ insert x₀ (G.neighborFinset x₀ ∩ insert z (T ∪ M)) ∧
          (∀ v ∈ extra, ∃ u ∈ U, G.Adj u v) ∧
          (insert z (T ∪ M)).card - (insert x₀ (G.neighborFinset x₀ ∩ insert z (T ∪ M))).card - extra.card ≤ 3) →
        (18 : ℝ) ≤ Ls G := by
      intro x₀ hx₀T u₀ hu₀Nb1 hx₀u₀ U hUsub hu₀U hU3 hUdomW ⟨extra, hexSub, hexDom, hrem⟩
      let D := insert x₀ (insert b₁ U)
      have hD_card : D.card ≤ 5 := by
        dsimp only [D]; have h1 := card_insert_le x₀ (insert b₁ U); have h2 := card_insert_le b₁ U; omega
      have hD_conn : (G.induce (D : Set V)).Connected :=
        connected_insert_of_adj G (insert b₁ U)
          (connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (hUsub hw))
          x₀ u₀ (mem_insert_of_mem hu₀U) hx₀u₀.symm
      let Cov := insert x₀ (G.neighborFinset x₀ ∩ insert z (T ∪ M))
      have hCov_sub : Cov ⊆ insert z (T ∪ M) :=
        insert_subset (mem_insert_of_mem (mem_union_left _ hx₀T)) inter_subset_right
      let R := (Finset.univ \ D).filter (fun v => ∀ w ∈ D, ¬ G.Adj w v)
      have hR_sub : R ⊆ (insert z (T ∪ M) \ Cov) \ extra := fun v hv => by
        have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
        refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨?_, fun hvCov => ?_⟩, fun hvEx => ?_⟩
        · by_cases hvz : v = z
          · rw [hvz]; exact mem_insert_self _ _
          · refine mem_insert_of_mem ?_
            by_cases hvW : v ∈ W
            · obtain ⟨u, huU, huv⟩ := hUdomW v hvW
              exact absurd huv (hvno u (mem_insert_of_mem (mem_insert_of_mem huU)))
            · by_cases hvSW : v ∈ S_W
              · by_cases hvNb : v ∈ Nb1
                · exact absurd ((G.mem_neighborFinset b₁ v).mp hvNb)
                    (hvno b₁ (mem_insert_of_mem (mem_insert_self _ _)))
                · exact mem_union_right _ (mem_sdiff.mpr ⟨hvSW, hvNb⟩)
              · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvz, mem_univ v⟩,
                  fun h => (mem_union.mp h).elim hvW hvSW⟩)
        · rcases mem_insert.mp hvCov with rfl | hvN
          · exact hvnotD (mem_insert_self _ _)
          · exact hvno x₀ (mem_insert_self _ _) ((G.mem_neighborFinset x₀ v).mp (mem_inter.mp hvN).1)
        · obtain ⟨u, huU, huv⟩ := hexDom v hvEx
          exact hvno u (mem_insert_of_mem (mem_insert_of_mem huU)) huv
      have hR_le : R.card ≤ 3 := by
        have h1 := card_le_card hR_sub
        rw [card_sdiff, inter_eq_left.mpr hexSub, card_sdiff, inter_eq_left.mpr hCov_sub] at h1
        dsimp only [Cov] at h1; omega
      have habs := cds_absorption G hConn D ⟨x₀, mem_insert_self _ _⟩ hD_conn
      have h18 : 18 ≤ Fintype.card V - D.card - R.card := by omega
      exact (show (18 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h18).trans habs
    by_cases hge8 : ∃ x₀ ∈ T, 8 ≤ (Nb1 \ G.neighborFinset x₀).card
    · obtain ⟨x₀, hx₀T, hx₀_m⟩ := hge8
      by_cases hx₀_pos : 0 < (Nb1 ∩ G.neighborFinset x₀).card
      · obtain ⟨u₀, hu₀⟩ := card_pos.mp hx₀_pos
        have hu₀Nb1 : u₀ ∈ Nb1 := (mem_inter.mp hu₀).1
        have hx₀u₀ : G.Adj x₀ u₀ := (G.mem_neighborFinset x₀ u₀).mp (mem_inter.mp hu₀).2
        let B := W.filter (fun w => ¬ G.Adj u₀ w)
        have hB_le14 : B.card ≤ 14 := by
          have h1 : B.card ≤ W.card := card_le_card (filter_subset _ _)
          have hTpos : 1 ≤ T.card := card_pos.mpr ⟨x₀, hx₀T⟩; omega
        have hPu_ge28 : 28 ≤ ((Nb1.erase u₀).powersetCard 2).card := by
          rw [card_powersetCard, card_erase_of_mem hu₀Nb1]
          have : Nat.choose 8 2 ≤ Nat.choose (Nb1.card - 1) 2 := Nat.choose_le_choose 2 (by omega)
          have h28 : Nat.choose 8 2 = 28 := by decide
          omega
        have hbad := hBadPairs_le u₀ hu₀Nb1 B (Subset.refl _)
        obtain ⟨U0, hU0_sd⟩ := card_pos.mp (show 0 < (((Nb1.erase u₀).powersetCard 2) \
            (((Nb1.erase u₀).powersetCard 2).filter (fun U0 => ∃ w ∈ B, ∀ u ∈ U0, ¬ G.Adj u w))).card by
          rw [card_sdiff, inter_eq_left.mpr (filter_subset _ _)]; omega)
        have hU0Pu := (mem_sdiff.mp hU0_sd).1
        have hU0ok : ∀ w ∈ B, ∃ u ∈ U0, G.Adj u w := by
          by_contra hno; push Not at hno; exact (mem_sdiff.mp hU0_sd).2 (mem_filter.mpr ⟨hU0Pu, hno⟩)
        obtain ⟨hU0sub, hU0c⟩ := mem_powersetCard.mp hU0Pu
        have hu₀_not : u₀ ∉ U0 := fun h => (mem_erase.mp (hU0sub h)).1 rfl
        refine hClose_D5 x₀ hx₀T u₀ hu₀Nb1 hx₀u₀ (insert u₀ U0)
          (insert_subset hu₀Nb1 (hU0sub.trans (erase_subset _ _)))
          (mem_insert_self _ _) (by rw [card_insert_of_notMem hu₀_not, hU0c]) (fun w hwW => ?_)
          ⟨∅, empty_subset _, fun _ h => absurd h (notMem_empty _), ?_⟩
        · by_cases hwu : G.Adj u₀ w
          · exact ⟨u₀, mem_insert_self _ _, hwu⟩
          · obtain ⟨u, hu, huv⟩ := hU0ok w (mem_filter.mpr ⟨hwW, hwu⟩); exact ⟨u, mem_insert_of_mem hu, huv⟩
        · have := hCov_ge x₀ hx₀T; rw [card_empty, Nat.sub_zero]; omega
      · have hx₀_zero : ∀ u ∈ Nb1, ¬ G.Adj x₀ u := fun u hu hxu =>
          hx₀_pos (card_pos.mpr ⟨u, mem_inter.mpr ⟨hu, (G.mem_neighborFinset x₀ u).mpr hxu⟩⟩)
        have h18 := delZ_case2b_branchI_s_sub1_sp G hConn z (s := 9) (by omega) hrest (by omega)
          W S_W hdisj hzW hzSW hW_nbr b₁ hb₁W hNb1_sub hNb1_card x₀ hx₀T hx₀_zero (fun hWNb_ub u0 hu0 => ?_)
        · norm_num at h18; exact h18
        · change W.card + Nb1.card ≤ 2 * 9 - 2 at hWNb_ub
          change u0 ∈ Nb1 ∪ W at hu0
          rcases mem_union.mp hu0 with hu0Nb | hu0W
          · let B := W.filter (fun w => ¬ G.Adj u0 w)
            have hB_le7 : B.card ≤ 7 := (card_le_card (filter_subset _ _)).trans (by omega)
            have hPu_ge28 : 28 ≤ ((Nb1.erase u0).powersetCard 2).card := by
              rw [card_powersetCard, card_erase_of_mem hu0Nb]
              have : Nat.choose 8 2 ≤ Nat.choose (Nb1.card - 1) 2 := Nat.choose_le_choose 2 (by omega)
              have h28 : Nat.choose 8 2 = 28 := by decide
              omega
            have hbad := hBadPairs_le u0 hu0Nb B (Subset.refl _)
            obtain ⟨U0, hU0_sd⟩ := card_pos.mp (show 0 < (((Nb1.erase u0).powersetCard 2) \
                (((Nb1.erase u0).powersetCard 2).filter (fun U0 => ∃ w ∈ B, ∀ u ∈ U0, ¬ G.Adj u w))).card by
              rw [card_sdiff, inter_eq_left.mpr (filter_subset _ _)]; omega)
            have hU0Pu := (mem_sdiff.mp hU0_sd).1
            have hU0ok : ∀ w ∈ B, ∃ u ∈ U0, G.Adj u w := by
              by_contra hno; push Not at hno; exact (mem_sdiff.mp hU0_sd).2 (mem_filter.mpr ⟨hU0Pu, hno⟩)
            obtain ⟨hU0sub, hU0c⟩ := mem_powersetCard.mp hU0Pu
            have hu0_not : u0 ∉ U0 := fun h => (mem_erase.mp (hU0sub h)).1 rfl
            let U := insert u0 U0
            have hUsub : U ⊆ Nb1 := insert_subset hu0Nb (hU0sub.trans (erase_subset _ _))
            have hU3 : U.card = 3 := by dsimp only [U]; rw [card_insert_of_notMem hu0_not, hU0c]
            refine ⟨insert b₁ U,
              connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (hUsub hw),
              mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _),
              by have := card_insert_le b₁ U; change (insert b₁ U).card ≤ W.card + Nb1.card - (9 + 1); omega,
              fun w hwW => by
                by_cases hwu : G.Adj u0 w
                · exact Or.inr ⟨u0, mem_insert_of_mem (mem_insert_self _ _), hwu⟩
                · obtain ⟨u, hu, huv⟩ := hU0ok w (mem_filter.mpr ⟨hwW, hwu⟩)
                  exact Or.inr ⟨u, mem_insert_of_mem (mem_insert_of_mem hu), huv⟩⟩
          · by_cases hub : u0 = b₁
            · rw [hub]
              by_cases h15 : 15 ≤ W.card + Nb1.card
              · obtain ⟨U, hUsub, hUc⟩ := exists_subset_card_eq (show 4 ≤ Nb1.card by omega)
                refine ⟨insert b₁ U,
                  connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (hUsub hw),
                  mem_insert_self _ _, mem_insert_self _ _,
                  by have := card_insert_le b₁ U; change (insert b₁ U).card ≤ W.card + Nb1.card - (9 + 1); omega,
                  fun w hwW => by
                    obtain ⟨u, huU, huv⟩ := hW_hit_4 U (hUsub.trans hNb1_sub) (by omega) w hwW
                    exact Or.inr ⟨u, mem_insert_of_mem huU, huv⟩⟩
              · -- W.card = 5, Nb1.card = 9: |Bad3(W.erase b₁)| ≤ 4 < 84 = C(9, 3)
                have hW5 : W.card = 5 := by omega
                have hBad3_le : ((Nb1.powersetCard 3).filter (fun U => ∃ w ∈ W.erase b₁, ∀ u ∈ U, ¬ G.Adj u w)).card ≤ 4 := by
                  have hsub : (Nb1.powersetCard 3).filter (fun U => ∃ w ∈ W.erase b₁, ∀ u ∈ U, ¬ G.Adj u w) ⊆
                      (W.erase b₁).biUnion (fun w => (Nb1 \ G.neighborFinset w).powersetCard 3) := fun U hU => by
                    obtain ⟨hUPu, w, hw, hwNo⟩ := mem_filter.mp hU
                    obtain ⟨hUsub, hUc⟩ := mem_powersetCard.mp hUPu
                    exact mem_biUnion.mpr ⟨w, hw, mem_powersetCard.mpr ⟨fun u hu => mem_sdiff.mpr ⟨hUsub hu,
                      fun hwu => hwNo u hu ((G.mem_neighborFinset w u).mp hwu).symm⟩, hUc⟩⟩
                  calc ((Nb1.powersetCard 3).filter (fun U => ∃ w ∈ W.erase b₁, ∀ u ∈ U, ¬ G.Adj u w)).card
                      ≤ ∑ w ∈ W.erase b₁, ((Nb1 \ G.neighborFinset w).powersetCard 3).card :=
                        (card_le_card hsub).trans card_biUnion_le
                    _ = ∑ w ∈ W.erase b₁, Nat.choose (Nb1 \ G.neighborFinset w).card 3 :=
                        sum_congr rfl fun w _ => card_powersetCard 3 _
                    _ ≤ ∑ _w ∈ W.erase b₁, Nat.choose 3 3 :=
                        sum_le_sum fun w hw => Nat.choose_le_choose 3 (hW_miss3 w (mem_erase.mp hw).2)
                    _ = (W.erase b₁).card := by simp
                    _ = 4 := by rw [card_erase_of_mem hb₁W]; omega
                have hP3_ge84 : 84 ≤ (Nb1.powersetCard 3).card := by
                  rw [card_powersetCard]
                  have : Nat.choose 9 3 ≤ Nat.choose Nb1.card 3 := Nat.choose_le_choose 3 hNb1_card
                  have h84 : Nat.choose 9 3 = 84 := by decide
                  omega
                obtain ⟨U, hU_sd⟩ := card_pos.mp (show 0 < ((Nb1.powersetCard 3) \
                    ((Nb1.powersetCard 3).filter (fun U => ∃ w ∈ W.erase b₁, ∀ u ∈ U, ¬ G.Adj u w))).card by
                  rw [card_sdiff, inter_eq_left.mpr (filter_subset _ _)]; omega)
                have hUPu := (mem_sdiff.mp hU_sd).1
                have hUok : ∀ w ∈ W.erase b₁, ∃ u ∈ U, G.Adj u w := by
                  by_contra hno; push Not at hno; exact (mem_sdiff.mp hU_sd).2 (mem_filter.mpr ⟨hUPu, hno⟩)
                obtain ⟨hUsub, hUc⟩ := mem_powersetCard.mp hUPu
                refine ⟨insert b₁ U,
                  connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (hUsub hw),
                  mem_insert_self _ _, mem_insert_self _ _,
                  by have := card_insert_le b₁ U; change (insert b₁ U).card ≤ W.card + Nb1.card - (9 + 1); omega,
                  fun w hwW => by
                    by_cases hwb : w = b₁
                    · exact Or.inl (hwb ▸ mem_insert_self _ _)
                    · obtain ⟨u, hu, huv⟩ := hUok w (mem_erase.mpr ⟨hwb, hwW⟩)
                      exact Or.inr ⟨u, mem_insert_of_mem hu, huv⟩⟩
            · -- u0 ∈ W \ {b₁}
              let Nu0 := Nb1 ∩ G.neighborFinset u0
              have hNu0_pos : 0 < Nu0.card := by
                have hsd := card_sdiff_add_card_inter Nb1 (G.neighborFinset u0)
                have := hW_miss3 u0 hu0W; dsimp only [Nu0]; omega
              obtain ⟨u₁, hu₁⟩ := card_pos.mp hNu0_pos
              have hu₁N := (mem_inter.mp hu₁).1
              have hu₀u₁ : G.Adj u0 u₁ := (G.mem_neighborFinset u0 u₁).mp (mem_inter.mp hu₁).2
              by_cases h15 : 15 ≤ W.card + Nb1.card
              · -- Budget ≥ 5: pick pair U0 in Nb1.erase u₁ avoiding B = W.filter (¬ Adj u₁), |B| ≤ 7 < 28!
                let B := W.filter (fun w => ¬ G.Adj u₁ w)
                have hB_le7 : B.card ≤ 7 := (card_le_card (filter_subset _ _)).trans (by omega)
                have hPu_ge28 : 28 ≤ ((Nb1.erase u₁).powersetCard 2).card := by
                  rw [card_powersetCard, card_erase_of_mem hu₁N]
                  have : Nat.choose 8 2 ≤ Nat.choose (Nb1.card - 1) 2 := Nat.choose_le_choose 2 (by omega)
                  have h28 : Nat.choose 8 2 = 28 := by decide
                  omega
                have hbad := hBadPairs_le u₁ hu₁N B (Subset.refl _)
                obtain ⟨U0, hU0_sd⟩ := card_pos.mp (show 0 < (((Nb1.erase u₁).powersetCard 2) \
                    (((Nb1.erase u₁).powersetCard 2).filter (fun U0 => ∃ w ∈ B, ∀ u ∈ U0, ¬ G.Adj u w))).card by
                  rw [card_sdiff, inter_eq_left.mpr (filter_subset _ _)]; omega)
                have hU0Pu := (mem_sdiff.mp hU0_sd).1
                have hU0ok : ∀ w ∈ B, ∃ u ∈ U0, G.Adj u w := by
                  by_contra hno; push Not at hno; exact (mem_sdiff.mp hU0_sd).2 (mem_filter.mpr ⟨hU0Pu, hno⟩)
                obtain ⟨hU0sub, hU0c⟩ := mem_powersetCard.mp hU0Pu
                have hu₁_not : u₁ ∉ U0 := fun h => (mem_erase.mp (hU0sub h)).1 rfl
                let U := insert u₁ U0
                have hUsub : U ⊆ Nb1 := insert_subset hu₁N (hU0sub.trans (erase_subset _ _))
                have hU3 : U.card = 3 := by dsimp only [U]; rw [card_insert_of_notMem hu₁_not, hU0c]
                refine ⟨insert u0 (insert b₁ U),
                  connected_insert_of_adj G (insert b₁ U)
                    (connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (hUsub hw))
                    u0 u₁ (mem_insert_of_mem (mem_insert_self _ _)) hu₀u₁.symm,
                  mem_insert_of_mem (mem_insert_self _ _), mem_insert_self _ _,
                  by have h1 := card_insert_le u0 (insert b₁ U); have h2 := card_insert_le b₁ U
                     change (insert u0 (insert b₁ U)).card ≤ W.card + Nb1.card - (9 + 1); omega,
                  fun w hwW => by
                    by_cases hwu : G.Adj u₁ w
                    · exact Or.inr ⟨u₁, mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)), hwu⟩
                    · obtain ⟨u, hu, huv⟩ := hU0ok w (mem_filter.mpr ⟨hwW, hwu⟩)
                      exact Or.inr ⟨u, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hu)), huv⟩⟩
              · -- W.card = 5, Nb1.card = 9: |W'| = 3, each w ∈ B' misses ≤ 2 of Nb1.erase u₁ (size 8), 3 * 2 = 6 < 8!
                have hW5 : W.card = 5 := by omega
                let W' := (W.erase u0).erase b₁
                have hW'_le3 : W'.card ≤ 3 := by
                  have hbu : b₁ ∈ W.erase u0 := mem_erase.mpr ⟨Ne.symm hub, hb₁W⟩
                  dsimp only [W']; rw [card_erase_of_mem hbu, card_erase_of_mem hu0W]; omega
                let B' := W'.filter (fun w => ¬ G.Adj u₁ w)
                have hBad_le6 : ((Nb1.erase u₁).filter (fun u => ∃ w ∈ B', ¬ G.Adj u w)).card ≤ 6 := by
                  have hsub : (Nb1.erase u₁).filter (fun u => ∃ w ∈ B', ¬ G.Adj u w) ⊆
                      B'.biUnion (fun w => (Nb1.erase u₁) \ G.neighborFinset w) := fun u hu => by
                    obtain ⟨hu_er, w, hwB, huw⟩ := mem_filter.mp hu
                    exact mem_biUnion.mpr ⟨w, hwB, mem_sdiff.mpr ⟨hu_er, fun h => huw ((G.mem_neighborFinset w u).mp h).symm⟩⟩
                  calc ((Nb1.erase u₁).filter (fun u => ∃ w ∈ B', ¬ G.Adj u w)).card
                      ≤ ∑ w ∈ B', ((Nb1.erase u₁) \ G.neighborFinset w).card := (card_le_card hsub).trans card_biUnion_le
                    _ ≤ ∑ _w ∈ B', 2 := sum_le_sum fun w hwB => by
                        have hwW : w ∈ W := mem_of_mem_erase (mem_of_mem_erase (mem_filter.mp hwB).1)
                        have hwn : ¬ G.Adj u₁ w := (mem_filter.mp hwB).2
                        have hu1_in : u₁ ∈ Nb1 \ G.neighborFinset w :=
                          mem_sdiff.mpr ⟨hu₁N, fun h => hwn ((G.mem_neighborFinset w u₁).mp h).symm⟩
                        have hss : (Nb1.erase u₁) \ G.neighborFinset w ⊆ (Nb1 \ G.neighborFinset w).erase u₁ := fun y hy =>
                          mem_erase.mpr ⟨(mem_erase.mp (mem_sdiff.mp hy).1).1,
                            mem_sdiff.mpr ⟨(mem_erase.mp (mem_sdiff.mp hy).1).2, (mem_sdiff.mp hy).2⟩⟩
                        have hle := card_le_card hss; rw [card_erase_of_mem hu1_in] at hle
                        have := hW_miss3 w hwW; omega
                    _ = B'.card * 2 := by simp
                    _ ≤ 6 := by
                        have hB'le : B'.card ≤ 3 := (card_le_card (filter_subset _ _)).trans hW'_le3
                        omega
                obtain ⟨u₂, hu₂⟩ := card_pos.mp (show 0 < ((Nb1.erase u₁) \
                    (Nb1.erase u₁).filter (fun u => ∃ w ∈ B', ¬ G.Adj u w)).card by
                  rw [card_sdiff, inter_eq_left.mpr (filter_subset _ _), card_erase_of_mem hu₁N]; omega)
                have hu₂er := (mem_sdiff.mp hu₂).1; have hu₂not := (mem_sdiff.mp hu₂).2
                have hu₂N : u₂ ∈ Nb1 := (mem_erase.mp hu₂er).2
                refine ⟨{u0, b₁, u₁, u₂},
                  connected_insert_of_adj G {b₁, u₁, u₂}
                    (connected_insert_star G b₁ {u₁, u₂} fun w hw => by
                      rcases mem_insert.mp hw with hw1 | hw2
                      · rw [hw1]; exact (G.mem_neighborFinset b₁ u₁).mp hu₁N
                      · rw [mem_singleton.mp hw2]; exact (G.mem_neighborFinset b₁ u₂).mp hu₂N)
                    u0 u₁ (mem_insert_of_mem (mem_insert_self _ _)) hu₀u₁.symm,
                  mem_insert_of_mem (mem_insert_self _ _), mem_insert_self _ _,
                  by have h1 := card_insert_le u0 ({b₁, u₁, u₂} : Finset V)
                     have h2 := card_insert_le b₁ ({u₁, u₂} : Finset V)
                     have h3 := card_insert_le u₁ ({u₂} : Finset V); simp at h3
                     change ({u0, b₁, u₁, u₂} : Finset V).card ≤ W.card + Nb1.card - (9 + 1); omega,
                  fun w hwW => by
                    by_cases hwu0 : w = u0
                    · exact Or.inl (hwu0 ▸ mem_insert_self _ _)
                    · by_cases hwb1 : w = b₁
                      · exact Or.inl (mem_insert_of_mem (hwb1 ▸ mem_insert_self _ _))
                      · by_cases hwu1 : G.Adj u₁ w
                        · exact Or.inr ⟨u₁, by simp, hwu1⟩
                        · by_contra hno; push Not at hno
                          exact hu₂not (mem_filter.mpr ⟨hu₂er, w,
                            mem_filter.mpr ⟨mem_erase.mpr ⟨hwb1, mem_erase.mpr ⟨hwu0, hwW⟩⟩, hwu1⟩,
                            fun hadj => hno.2 u₂ (by simp) hadj⟩)⟩
    · -- ∀ x ∈ T, miss ≤ 7 AND ∃ x₀ ∈ T, miss = 7
      push Not at hge8
      obtain ⟨x₀, hx₀T, hx₀_m⟩ := hall6
      have hx₀_pos : 0 < (Nb1 ∩ G.neighborFinset x₀).card := by
        have h1 : (Nb1 \ G.neighborFinset x₀).card = Nb1.card - (Nb1 ∩ G.neighborFinset x₀).card := by
          rw [card_sdiff, inter_comm]
        have h2 := hge8 x₀ hx₀T; omega
      obtain ⟨u₀, hu₀⟩ := card_pos.mp hx₀_pos
      have hu₀Nb1 : u₀ ∈ Nb1 := (mem_inter.mp hu₀).1
      have hx₀u₀ : G.Adj x₀ u₀ := (G.mem_neighborFinset x₀ u₀).mp (mem_inter.mp hu₀).2
      let B := W.filter (fun w => ¬ G.Adj u₀ w)
      have hPu_ge28 : 28 ≤ ((Nb1.erase u₀).powersetCard 2).card := by
        rw [card_powersetCard, card_erase_of_mem hu₀Nb1]
        have : Nat.choose 8 2 ≤ Nat.choose (Nb1.card - 1) 2 := Nat.choose_le_choose 2 (by omega)
        have h28 : Nat.choose 8 2 = 28 := by decide
        omega
      let Cov := insert x₀ (G.neighborFinset x₀ ∩ insert z (T ∪ M))
      have hCov_sub : Cov ⊆ insert z (T ∪ M) :=
        insert_subset (mem_insert_of_mem (mem_union_left _ hx₀T)) inter_subset_right
      have hRem_le : (insert z (T ∪ M) \ Cov).card ≤ 4 := by
        have := hCov_ge x₀ hx₀T; rw [card_sdiff, inter_eq_left.mpr hCov_sub]; dsimp only [Cov]; omega
      by_cases hRem_ok : (insert z (T ∪ M) \ Cov).card ≤ 3
      · have hB_le14 : B.card ≤ 14 := by
          have h1 : B.card ≤ W.card := card_le_card (filter_subset _ _)
          have hTpos : 1 ≤ T.card := card_pos.mpr ⟨x₀, hx₀T⟩; omega
        have hbad := hBadPairs_le u₀ hu₀Nb1 B (Subset.refl _)
        obtain ⟨U0, hU0_sd⟩ := card_pos.mp (show 0 < (((Nb1.erase u₀).powersetCard 2) \
            (((Nb1.erase u₀).powersetCard 2).filter (fun U0 => ∃ w ∈ B, ∀ u ∈ U0, ¬ G.Adj u w))).card by
          rw [card_sdiff, inter_eq_left.mpr (filter_subset _ _)]; omega)
        have hU0Pu := (mem_sdiff.mp hU0_sd).1
        have hU0ok : ∀ w ∈ B, ∃ u ∈ U0, G.Adj u w := by
          by_contra hno; push Not at hno; exact (mem_sdiff.mp hU0_sd).2 (mem_filter.mpr ⟨hU0Pu, hno⟩)
        obtain ⟨hU0sub, hU0c⟩ := mem_powersetCard.mp hU0Pu
        have hu₀_not : u₀ ∉ U0 := fun h => (mem_erase.mp (hU0sub h)).1 rfl
        refine hClose_D5 x₀ hx₀T u₀ hu₀Nb1 hx₀u₀ (insert u₀ U0)
          (insert_subset hu₀Nb1 (hU0sub.trans (erase_subset _ _)))
          (mem_insert_self _ _) (by rw [card_insert_of_notMem hu₀_not, hU0c]) (fun w hwW => ?_)
          ⟨∅, empty_subset _, fun _ h => absurd h (notMem_empty _), ?_⟩
        · by_cases hwu : G.Adj u₀ w
          · exact ⟨u₀, mem_insert_self _ _, hwu⟩
          · obtain ⟨u, hu, huv⟩ := hU0ok w (mem_filter.mpr ⟨hwW, hwu⟩); exact ⟨u, mem_insert_of_mem hu, huv⟩
        · rw [card_sdiff, inter_eq_left.mpr hCov_sub] at hRem_ok
          dsimp only [Cov] at hRem_ok; rw [card_empty, Nat.sub_zero]; omega
      · -- |Rem| = 4 ⇒ W.card = 5, |BadW| ≤ 4, ∃ y ∈ Rem ∩ T with |BadY| ≤ C(7,2) = 21, 4 + 21 = 25 < 28!
        have hRem_eq : (insert z (T ∪ M) \ Cov).card = 4 := by omega
        have hW_eq5 : W.card = 5 := by
          have := hCov_ge x₀ hx₀T
          rw [card_sdiff, inter_eq_left.mpr hCov_sub] at hRem_eq; dsimp only [Cov] at hRem_eq; omega
        have hB_le4 : B.card ≤ 4 := by
          have hb1_notB : b₁ ∉ B :=
            fun h => (mem_filter.mp h).2 ((G.mem_neighborFinset b₁ u₀).mp hu₀Nb1).symm
          have hsub : B ⊆ W.erase b₁ :=
            fun w hw => mem_erase.mpr ⟨fun h => hb1_notB (h ▸ hw), (mem_filter.mp hw).1⟩
          have := card_le_card hsub; rw [card_erase_of_mem hb₁W] at this; omega
        have hex_y : ∃ y ∈ insert z (T ∪ M) \ Cov, y ∈ T := by
          by_contra hno; push Not at hno
          have hsub : insert z (T ∪ M) \ Cov ⊆ insert z M := fun v hv => by
            rcases mem_insert.mp (mem_sdiff.mp hv).1 with hvz | hvTM
            · rw [hvz]; exact mem_insert_self _ _
            · rcases mem_union.mp hvTM with hvT | hvM
              · exact absurd hvT (hno v hv)
              · exact mem_insert_of_mem hvM
          have h1 := card_le_card hsub; have h2 := card_insert_le z M; omega
        obtain ⟨y, hyRem, hyT⟩ := hex_y
        have hy_miss : ((Nb1.erase u₀) \ G.neighborFinset y).card ≤ 7 :=
          (card_le_card (sdiff_subset_sdiff (erase_subset _ _) (Subset.refl _))).trans
            (by have := hge8 y hyT; omega)
        let BadW := ((Nb1.erase u₀).powersetCard 2).filter (fun U0 => ∃ w ∈ B, ∀ u ∈ U0, ¬ G.Adj u w)
        let BadY := ((Nb1.erase u₀) \ G.neighborFinset y).powersetCard 2
        have hBadW_le : BadW.card ≤ 4 := (hBadPairs_le u₀ hu₀Nb1 B (Subset.refl _)).trans hB_le4
        have hBad_lt28 : BadW.card + BadY.card < 28 := by
          have hY : BadY.card ≤ Nat.choose 7 2 := by
            rw [card_powersetCard]; exact Nat.choose_le_choose 2 hy_miss
          have h21 : Nat.choose 7 2 = 21 := by decide
          omega
        have hBad_sub : BadW ∪ BadY ⊆ (Nb1.erase u₀).powersetCard 2 := union_subset (filter_subset _ _)
          (fun U0 hU0 => by obtain ⟨hs, hc⟩ := mem_powersetCard.mp hU0; exact mem_powersetCard.mpr ⟨hs.trans sdiff_subset, hc⟩)
        obtain ⟨U0, hU0_sd⟩ := card_pos.mp (show 0 < (((Nb1.erase u₀).powersetCard 2) \ (BadW ∪ BadY)).card by
          rw [card_sdiff, inter_eq_left.mpr hBad_sub]; have := card_union_le BadW BadY; omega)
        have hU0Pu := (mem_sdiff.mp hU0_sd).1
        have hU0_notBadW : U0 ∉ BadW := fun h => (mem_sdiff.mp hU0_sd).2 (mem_union_left _ h)
        have hU0_notBadY : U0 ∉ BadY := fun h => (mem_sdiff.mp hU0_sd).2 (mem_union_right _ h)
        obtain ⟨hU0sub, hU0c⟩ := mem_powersetCard.mp hU0Pu
        have hu₀_not : u₀ ∉ U0 := fun h => (mem_erase.mp (hU0sub h)).1 rfl
        have hU0_hit_y : ∃ u ∈ U0, G.Adj u y := by
          by_contra hno; push Not at hno
          exact hU0_notBadY (mem_powersetCard.mpr ⟨fun u hu => mem_sdiff.mpr ⟨hU0sub hu,
            fun hyu => hno u hu ((G.mem_neighborFinset y u).mp hyu).symm⟩, hU0c⟩)
        refine hClose_D5 x₀ hx₀T u₀ hu₀Nb1 hx₀u₀ (insert u₀ U0)
          (insert_subset hu₀Nb1 (hU0sub.trans (erase_subset _ _)))
          (mem_insert_self _ _) (by rw [card_insert_of_notMem hu₀_not, hU0c]) (fun w hwW => ?_)
          ⟨{y}, singleton_subset_iff.mpr hyRem, fun v hv => by
            rw [mem_singleton.mp hv]; obtain ⟨u, hu, huy⟩ := hU0_hit_y; exact ⟨u, mem_insert_of_mem hu, huy⟩, ?_⟩
        · by_cases hwu : G.Adj u₀ w
          · exact ⟨u₀, mem_insert_self _ _, hwu⟩
          · by_contra hno; push Not at hno
            exact hU0_notBadW (mem_filter.mpr ⟨hU0Pu, w, mem_filter.mpr ⟨hwW, hwu⟩,
              fun u hu => hno u (mem_insert_of_mem hu)⟩)
        · rw [card_sdiff, inter_eq_left.mpr hCov_sub] at hRem_eq
          dsimp only [Cov] at hRem_eq; rw [card_singleton]; omega

/-- **Complete Hoa Window Closure for `s ∈ {7, 8, 9}`, `Δ = s - 1` (`|V| = 3s - 1`, 0 sorry)**. -/
theorem delZ_absurd_of_hoa_window_s7to9_s_sub1 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s : ℕ}
    (hs7 : 7 ≤ s) (hs9 : s ≤ 9)
    (hn : Fintype.card V = 3 * s - 1)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hLs : Ls G < 2 * (s : ℝ))
    (W S_W : Finset V) (hW_ne : W.Nonempty) (hdisj : Disjoint W S_W)
    (hzW : z ∉ W) (hzSW : z ∉ S_W)
    (hW_nbr : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W)
    (hW_lb : s + 3 ≤ W.card + (s - 1))
    (hSW_ub : 2 * S_W.card + 4 ≤ 3 * s - 1)
    (hW5 : (s = 7 ∧ S_W.card = 8 ∨ s = 8 ∧ S_W.card = 9 ∨ s = 9 ∧ S_W.card = 11) → 5 ≤ W.card) : False := by
  classical
  have hSW_lo : s - 1 ≤ S_W.card := by
    obtain ⟨w₀, hw₀⟩ := hW_ne
    have h1 := card_le_card (hW_nbr w₀ hw₀)
    have h2 := hrest w₀ (fun h => hzW (h ▸ hw₀))
    rw [← G.card_neighborFinset_eq_degree] at h2
    by_cases hz : z ∈ G.neighborFinset w₀
    · have := card_erase_of_mem hz; omega
    · rw [erase_eq_of_notMem hz] at h1; omega
  set a := S_W.card - (s - 1)
  have hSW_eq : S_W.card = s - 1 + a := by omega
  have ha : 2 * a + 2 ≤ s - 1 := by omega
  have hW4 : 4 ≤ W.card := by omega
  by_cases hBrI : ∃ b₁ ∈ W, ¬ G.Adj b₁ z
  · obtain ⟨b₁, hb₁W, hb₁_notz⟩ := hBrI
    have ha1 : 1 ≤ a := by
      have hsub : G.neighborFinset b₁ ⊆ S_W := fun u hu =>
        hW_nbr b₁ hb₁W (mem_erase.mpr ⟨fun h => hb₁_notz (h ▸ (G.mem_neighborFinset b₁ u).mp hu), hu⟩)
      have h1 := card_le_card hsub; rw [G.card_neighborFinset_eq_degree] at h1
      have h2 := hrest b₁ (fun h => hzW (h ▸ hb₁W)); omega
    have h2s : (2 * s : ℝ) ≤ Ls G := by
      have ha_cases : a = 1 ∨ a = 2 ∨ a = 3 := by omega
      rcases ha_cases with ha1_eq | ha2_eq | ha3_eq
      · exact delZ_hoa_branchI_s7to9_s_sub1_a1 G hConn z hs7 hs9 hrest hn W S_W hdisj hzW hzSW
          hW_nbr hW4 (by omega) b₁ hb₁W hb₁_notz
      · by_cases hs9_eq : s = 9
        · subst hs9_eq
          have h := delZ_hoa_branchI_s7to9_s_sub1_9_8_2 G hConn z hrest (by omega) W S_W hdisj hzW hzSW
            hW_nbr hW4 (by omega) b₁ hb₁W hb₁_notz
          norm_num; exact h
        · have hs78 : s = 7 ∨ s = 8 := by omega
          have hW5' : 5 ≤ W.card := hW5 (by rcases hs78 with rfl | rfl <;> omega)
          exact delZ_hoa_branchI_s7to9_s_sub1_a2_78 G hConn z hs78 hrest hn W S_W hdisj hzW hzSW
            hW_nbr hW5' (by omega) b₁ hb₁W hb₁_notz
      · have hs9_eq : s = 9 := by omega
        subst hs9_eq
        have hW5' : 5 ≤ W.card := hW5 (Or.inr (Or.inr ⟨rfl, by omega⟩))
        have h := delZ_hoa_branchI_s7to9_s_sub1_9_8_3 G hConn z hrest (by omega) W S_W hdisj hzW hzSW
          hW_nbr hW5' (by omega) b₁ hb₁W hb₁_notz
        norm_num; exact h
    linarith
  · push Not at hBrI
    have h2s := delZ_hoa_branchII_s7to9_s_sub1 G hConn z hs7 hs9 ha hrest hn W S_W hW_ne hdisj hzW hzSW
      hW_nbr hW4 (fun h => hW5 (by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)) hSW_eq hBrI
    linarith

end WOWII190
