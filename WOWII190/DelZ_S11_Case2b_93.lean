import WOWII190.DelZ_ShortestPath_Case2b

/-!
# `DelZ_S11_Case2b_93.lean` — Shortest-path closure for `(s = 11, Δ = 9, a = 3)` Branch I (0 sorry)
When `x₀ ∈ T` has NO neighbor in `Nb1` (`∀ u ∈ Nb1, ¬ G.Adj x₀ u`), takes a shortest walk `p`
from `x₀` to `Nb1 ∪ W` (length `ℓ ≥ 2`, endpoint `u0`):
- `u0 ∈ Nb1`: pick 2 vertices `U0 ⊆ Nb1.erase u0` avoiding `BadW` (`|B| ≤ 16 < 45 = C(10,2)`),
  giving `D0 = insert b₁ (insert u0 U0)` (`|D0| = 4`), `|D| ≤ 4 + ℓ`, `|R| ≤ 5 - ℓ`, `|D| + |R| ≤ 9`!
- `u0 ∈ W` and `W.card ≥ 6`: `|T| ≤ 11 ⇒ |insert z (T ∪ M)| ≤ 14 ⇒ |R| ≤ 4 - ℓ`;
  standard `D0 = insert u0 (insert b₁ U0)` (`|U0| = 3`, `|D0| ≤ 5`) gives `|D| + |R| ≤ (5 + ℓ) + (4 - ℓ) = 9`!
- `u0 ∈ W` and `W.card = 5`: `|W \ {u0, b₁}| = 3`, each missing `≤ 3` of `Nb1`;
  pick `u1 ∈ N(u0) ∩ Nb1` (`≥ 8` vertices) hitting `≥ 2` of `W \ {u0, b₁}` (`3 * 5 = 15 > 8`),
  and `u2 ∈ Nb1` hitting the `≤ 1` remaining vertex of `W`, giving `D0 = {u0, b₁, u1, u2}` (`|D0| ≤ 4`),
  `|D| ≤ 4 + ℓ`, `|R| ≤ 5 - ℓ`, `|D| + |R| ≤ 9`!
-/

namespace WOWII190
open SimpleGraph Finset Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma delZ_case2b_branchI_11_9_3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V)
    (hrest : ∀ v : V, v ≠ z → 11 ≤ G.degree v)
    (hn : Fintype.card V = 31)
    (W S_W : Finset V) (hWdisj : Disjoint W S_W) (hzW : z ∉ W) (hzSW : z ∉ S_W)
    (hW_nbr : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W)
    (hW_card : 5 ≤ W.card)
    (hSW_eq : S_W.card = 13)
    (b₁ : V) (hb₁W : b₁ ∈ W) (hb₁z : ¬ G.Adj b₁ z)
    (hNb1_sub : G.neighborFinset b₁ ⊆ S_W)
    (hNb1_card : 11 ≤ (G.neighborFinset b₁).card)
    (x₀ : V) (hx₀T : x₀ ∈ Finset.univ.erase z \ (W ∪ S_W))
    (hx₀_noNb1 : ∀ u ∈ G.neighborFinset b₁, ¬ G.Adj x₀ u) :
    (22 : ℝ) ≤ Ls G := by
  let Nb1 := G.neighborFinset b₁
  let M : Finset V := S_W \ Nb1
  let T : Finset V := Finset.univ.erase z \ (W ∪ S_W)
  have hNb1_ge11 : 11 ≤ Nb1.card := hNb1_card
  have hNb_le : Nb1.card ≤ S_W.card := card_le_card hNb1_sub
  have hM_card : M.card = S_W.card - Nb1.card := by dsimp only [M]; rw [card_sdiff, inter_eq_left.mpr hNb1_sub]
  have hM_le2 : M.card ≤ 2 := by omega
  have hT_no_W : ∀ x ∈ T, ∀ w ∈ W, ¬ G.Adj x w := fun x hxT w hwW hxw => by
    have hxz : x ≠ z := (mem_erase.mp (mem_sdiff.mp hxT).1).1
    exact (mem_sdiff.mp hxT).2 (mem_union_right _ (hW_nbr w hwW (mem_erase.mpr ⟨hxz, (G.mem_neighborFinset w x).mpr hxw.symm⟩)))
  have hW_hit_4 : ∀ U : Finset V, U ⊆ S_W → 4 ≤ U.card → ∀ w ∈ W, ∃ u ∈ U, G.Adj u w := fun U hUsub hU4 w hwW => by
    by_contra hno; push Not at hno
    have hsub : (G.neighborFinset w).erase z ⊆ S_W \ U := fun u hu =>
      mem_sdiff.mpr ⟨hW_nbr w hwW hu, fun huU => hno u huU ((G.mem_neighborFinset w u).mp (mem_erase.mp hu).2).symm⟩
    have hle := card_le_card hsub; rw [card_sdiff, inter_eq_left.mpr hUsub] at hle
    have hdw := hrest w (fun h => hzW (h ▸ hwW)); rw [← G.card_neighborFinset_eq_degree] at hdw
    by_cases hz : z ∈ G.neighborFinset w
    · have := card_erase_of_mem hz; omega
    · rw [erase_eq_of_notMem hz] at hle; omega
  have hTMz_eq : (insert z (T ∪ M)).card = 31 - W.card - Nb1.card := by
    have hz_not_WSW : z ∉ W ∪ S_W := fun h => (mem_union.mp h).elim hzW hzSW
    have hWSW_sub : W ∪ S_W ⊆ Finset.univ.erase z := fun x hx => mem_erase.mpr ⟨fun h => hz_not_WSW (h ▸ hx), mem_univ x⟩
    have hTcard : T.card = 30 - (W.card + 13) := by
      dsimp only [T]
      rw [card_sdiff, inter_eq_left.mpr hWSW_sub, card_erase_of_mem (mem_univ z), card_univ, card_union_of_disjoint hWdisj]; omega
    have hz_not_TM : z ∉ T ∪ M := fun h => (mem_union.mp h).elim
      (fun hT => (mem_erase.mp (mem_sdiff.mp hT).1).1 rfl) (fun hM => hzSW (mem_sdiff.mp hM).1)
    have hTM_disj : Disjoint T M := Finset.disjoint_left.mpr fun x hxT hxM =>
      (mem_sdiff.mp hxT).2 (mem_union_right _ (mem_sdiff.mp hxM).1)
    rw [card_insert_of_notMem hz_not_TM, card_union_of_disjoint hTM_disj, hTcard, hM_card]
    have hWSW_le : W.card + S_W.card ≤ 30 := by
      have h1 := card_le_card hWSW_sub
      rw [card_union_of_disjoint hWdisj, card_erase_of_mem (mem_univ z), card_univ] at h1; omega
    omega
  have hx0_all_TMz : G.neighborFinset x₀ ⊆ insert z (T ∪ M) := fun w hw => by
    have hxw : G.Adj x₀ w := (G.mem_neighborFinset x₀ w).mp hw
    by_cases hwz : w = z
    · rw [hwz]; exact mem_insert_self z (T ∪ M)
    · by_cases hwW : w ∈ W
      · exact absurd hxw (hT_no_W x₀ hx₀T w hwW)
      · by_cases hwSW : w ∈ S_W
        · exact mem_insert_of_mem (mem_union_right _ (mem_sdiff.mpr ⟨hwSW, fun h => hx₀_noNb1 w h hxw⟩))
        · exact mem_insert_of_mem (mem_union_left _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hwz, mem_univ w⟩, fun h => (mem_union.mp h).elim hwW hwSW⟩))
  let Q (ℓ : ℕ) : Prop := ∃ u ∈ Nb1 ∪ W, ∃ p : G.Walk x₀ u, p.length = ℓ
  have hQex : ∃ ℓ, Q ℓ := by obtain ⟨p⟩ := hConn x₀ b₁; exact ⟨p.length, b₁, mem_union_right _ hb₁W, p, rfl⟩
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
  let extraIdx : Finset (Fin (ℓ + 1)) := Finset.univ.filter (fun i : Fin (ℓ + 1) => 2 ≤ i.1 ∧ i.1 + 1 ≤ ℓ)
  have hextraIdx_card : ℓ - 2 ≤ extraIdx.card := by
    let eFin : Fin (ℓ - 2) ↪ Fin (ℓ + 1) :=
      ⟨fun j => ⟨j.1 + 2, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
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
        · exact mem_insert_of_mem (mem_union_left _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvz, mem_univ _⟩, fun h => (mem_union.mp h).elim hv_not_W hvSW⟩))
    have hv_not_x0N : p.getVert i.1 ∉ insert x₀ (G.neighborFinset x₀) := fun hmem => by
      rcases mem_insert.mp hmem with heq | hN
      · have h0 : p.getVert (0 : Fin (ℓ + 1)).1 = x₀ := p.getVert_zero
        have := congrArg Fin.val (hgetVert_inj i ⟨0, by omega⟩ (heq.trans h0.symm)); dsimp at this; omega
      · have hadj0 : G.Adj x₀ (p.getVert i.1) := (G.mem_neighborFinset x₀ _).mp hN
        obtain ⟨_, ⟨p2, hp2⟩⟩ := walk_split_at G p i.1 (by omega)
        let hq : G.Walk x₀ u0 := SimpleGraph.Walk.cons hadj0 p2
        have hqlen : hq.length < ℓ := by
          change (SimpleGraph.Walk.cons hadj0 p2).length < ℓ
          rw [SimpleGraph.Walk.length_cons, hp2, hplen]; omega
        exact hQmin hq.length hqlen ⟨u0, hu0, hq, rfl⟩
    exact ⟨hv_TMz, List.mem_toFinset.mpr (SimpleGraph.Walk.getVert_mem_support p i.1), hv_not_x0N⟩
  let Cov := insert x₀ (G.neighborFinset x₀) ∪ Extra
  have hCov_sub : Cov ⊆ insert z (T ∪ M) := fun v hv => by
    rcases mem_union.mp hv with h1 | h2
    · rcases mem_insert.mp h1 with hvx | hN
      · rw [hvx]; exact mem_insert_of_mem (mem_union_left _ hx₀T)
      · exact hx0_all_TMz hN
    · exact (hExtra_props v h2).1
  have hCov_card : 12 + (ℓ - 2) ≤ Cov.card := by
    have hdj : Disjoint (insert x₀ (G.neighborFinset x₀)) Extra := disjoint_right.mpr fun v hv => (hExtra_props v hv).2.2
    dsimp only [Cov]; rw [card_union_of_disjoint hdj, card_insert_of_notMem (fun h => G.loopless.irrefl x₀ ((G.mem_neighborFinset x₀ x₀).mp h)), G.card_neighborFinset_eq_degree]
    have hdegx := hrest x₀ (fun h => (mem_erase.mp (mem_sdiff.mp hx₀T).1).1 h); omega
  have hCov_le : Cov.card ≤ (insert z (T ∪ M)).card := card_le_card hCov_sub
  have hFinish : ∀ D : Finset V, (G.induce (D : Set V)).Connected →
      D.card + ((insert z (T ∪ M)).card - Cov.card) ≤ 9 → b₁ ∈ D → p.support.toFinset ⊆ D →
      (∀ w ∈ W, w ∈ D ∨ ∃ d ∈ D, G.Adj d w) → (22 : ℝ) ≤ Ls G := by
    intro D hDconn hDR hb1D hpD hWdom
    have hx0D : x₀ ∈ D := hpD (List.mem_toFinset.mpr p.start_mem_support)
    let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
    have hR_sub : R ⊆ (insert z (T ∪ M)) \ Cov := fun v hv => by
      have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2; have hvno := (mem_filter.mp hv).2
      refine mem_sdiff.mpr ⟨?_, fun hvCov => ?_⟩
      · by_cases hvW : v ∈ W
        · rcases hWdom v hvW with hvD | ⟨d, hdD, hdv⟩
          · exact absurd hvD hvnotD
          · exact absurd hdv (hvno d hdD)
        · by_cases hvSW : v ∈ S_W
          · by_cases hvNb : v ∈ Nb1
            · exact absurd ((G.mem_neighborFinset b₁ v).mp hvNb) (hvno b₁ hb1D)
            · exact mem_insert_of_mem (mem_union_right _ (mem_sdiff.mpr ⟨hvSW, hvNb⟩))
          · by_cases hvz : v = z
            · rw [hvz]; exact mem_insert_self _ _
            · exact mem_insert_of_mem (mem_union_left _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvz, mem_univ v⟩, fun h => (mem_union.mp h).elim hvW hvSW⟩))
      · rcases mem_union.mp hvCov with h1 | h2
        · rcases mem_insert.mp h1 with hvx | hN
          · exact hvnotD (hvx ▸ hx0D)
          · exact hvno x₀ hx0D ((G.mem_neighborFinset x₀ v).mp hN)
        · exact hvnotD (hpD (hExtra_props v h2).2.1)
    have hR_card : R.card ≤ (insert z (T ∪ M)).card - Cov.card := by
      have h1 := card_le_card hR_sub; rwa [card_sdiff, inter_eq_left.mpr hCov_sub] at h1
    have habs := cds_absorption G hConn D ⟨x₀, hx0D⟩ hDconn
    have h22 : 22 ≤ Fintype.card V - D.card - R.card := by omega
    exact (show (22 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h22).trans habs
  have hlen_sup : p.support.toFinset.card ≤ ℓ + 1 := by
    have := List.toFinset_card_le p.support; rw [SimpleGraph.Walk.length_support, hplen] at this; exact this
  rcases mem_union.mp hu0 with hu0Nb | hu0W
  · let B := W.filter (fun w => ¬ G.Adj u0 w)
    have hmissB : ∀ w ∈ B, ((Nb1.erase u0) \ G.neighborFinset w).card ≤ 2 := fun w hw => by
      have hwW : w ∈ W := (mem_filter.mp hw).1; have hwu : ¬ G.Adj u0 w := (mem_filter.mp hw).2
      have hsub : (G.neighborFinset w).erase z ⊆ (G.neighborFinset w ∩ Nb1.erase u0) ∪ M := fun y hy => by
        have hySW := hW_nbr w hwW hy; have hyN := (mem_erase.mp hy).2
        by_cases hyNb : y ∈ Nb1
        · exact mem_union_left _ (mem_inter.mpr ⟨hyN, mem_erase.mpr ⟨fun h => hwu (h ▸ (G.mem_neighborFinset w y).mp hyN).symm, hyNb⟩⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hySW, hyNb⟩)
      have hdw := hrest w (fun h => hzW (h ▸ hwW)); rw [← G.card_neighborFinset_eq_degree] at hdw
      have h1 := (card_le_card hsub).trans (card_union_le _ _)
      have h2 : (Nb1.erase u0 \ G.neighborFinset w).card = (Nb1.erase u0).card - (G.neighborFinset w ∩ Nb1.erase u0).card := by rw [card_sdiff]
      have her : (Nb1.erase u0).card = Nb1.card - 1 := card_erase_of_mem hu0Nb
      rw [h2, her]
      by_cases hz : z ∈ G.neighborFinset w
      · have := card_erase_of_mem hz; omega
      · rw [erase_eq_of_notMem hz] at h1; omega
    have hBad_le : (((Nb1.erase u0).powersetCard 2).filter (fun U0 => ∃ w ∈ B, ∀ u ∈ U0, ¬ G.Adj u w)).card ≤ B.card := by
      have hsub : ((Nb1.erase u0).powersetCard 2).filter (fun U0 => ∃ w ∈ B, ∀ u ∈ U0, ¬ G.Adj u w) ⊆
          B.biUnion (fun w => ((Nb1.erase u0) \ G.neighborFinset w).powersetCard 2) := fun U0 hU0 => by
        obtain ⟨hU0Pu, w, hwB, hwNo⟩ := mem_filter.mp hU0; obtain ⟨hU0sub, hU0c⟩ := mem_powersetCard.mp hU0Pu
        exact mem_biUnion.mpr ⟨w, hwB, mem_powersetCard.mpr ⟨fun u hu => mem_sdiff.mpr ⟨hU0sub hu,
          fun hwu => hwNo u hu ((G.mem_neighborFinset w u).mp hwu).symm⟩, hU0c⟩⟩
      calc (((Nb1.erase u0).powersetCard 2).filter (fun U0 => ∃ w ∈ B, ∀ u ∈ U0, ¬ G.Adj u w)).card
          ≤ (B.biUnion (fun w => ((Nb1.erase u0) \ G.neighborFinset w).powersetCard 2)).card := card_le_card hsub
        _ ≤ ∑ w ∈ B, (((Nb1.erase u0) \ G.neighborFinset w).powersetCard 2).card := card_biUnion_le
        _ = ∑ w ∈ B, Nat.choose ((Nb1.erase u0) \ G.neighborFinset w).card 2 := sum_congr rfl fun w _ => card_powersetCard 2 _
        _ ≤ ∑ _w ∈ B, Nat.choose 2 2 := sum_le_sum fun w hw => Nat.choose_le_choose 2 (hmissB w hw)
        _ = B.card := by simp
    have hB_le17 : B.card ≤ 17 := by
      have h1 : B.card ≤ W.card := card_le_card (filter_subset _ _)
      have hWSW : W.card + S_W.card ≤ 30 := by
        have h2 := card_le_univ (W ∪ S_W); rw [card_union_of_disjoint hWdisj, hn] at h2; omega
      omega
    have hPu_ge45 : 45 ≤ ((Nb1.erase u0).powersetCard 2).card := by
      rw [card_powersetCard, card_erase_of_mem hu0Nb]
      have : Nat.choose 10 2 ≤ Nat.choose (Nb1.card - 1) 2 := Nat.choose_le_choose 2 (by omega)
      have h45 : Nat.choose 10 2 = 45 := by decide
      omega
    obtain ⟨U0, hU0_sd⟩ := card_pos.mp (show 0 < (((Nb1.erase u0).powersetCard 2) \
        (((Nb1.erase u0).powersetCard 2).filter (fun U0 => ∃ w ∈ B, ∀ u ∈ U0, ¬ G.Adj u w))).card by
      rw [card_sdiff, inter_eq_left.mpr (filter_subset _ _)]; omega)
    have hU0Pu := (mem_sdiff.mp hU0_sd).1
    have hU0ok : ∀ w ∈ B, ∃ u ∈ U0, G.Adj u w := by by_contra hno; push Not at hno; exact (mem_sdiff.mp hU0_sd).2 (mem_filter.mpr ⟨hU0Pu, hno⟩)
    obtain ⟨hU0sub, hU0c⟩ := mem_powersetCard.mp hU0Pu
    let U := insert u0 U0
    have hUsub : U ⊆ Nb1 := insert_subset hu0Nb (hU0sub.trans (erase_subset _ _))
    let D0 := insert b₁ U
    have hD0_card : D0.card ≤ 4 := by
      dsimp only [D0, U]; have h1 := card_insert_le b₁ (insert u0 U0); have h2 := card_insert_le u0 U0; omega
    have hD0_conn : (G.induce (D0 : Set V)).Connected :=
      connected_insert_star G b₁ U fun u hu => (G.mem_neighborFinset b₁ u).mp (hUsub hu)
    let D := D0 ∪ p.support.toFinset
    have hD_card : D.card ≤ 4 + ℓ := by
      have hu0_both : u0 ∈ D0 ∩ p.support.toFinset := mem_inter.mpr ⟨mem_insert_of_mem (mem_insert_self _ _), List.mem_toFinset.mpr p.end_mem_support⟩
      have hpos : 1 ≤ (D0 ∩ p.support.toFinset).card := card_pos.mpr ⟨u0, hu0_both⟩
      have hcu := card_union_add_card_inter D0 p.support.toFinset
      change (D0 ∪ p.support.toFinset).card ≤ 4 + ℓ; omega
    refine hFinish D (connected_union_walk_support G D0 hD0_conn p (mem_insert_of_mem (mem_insert_self _ _)))
      (by omega) (mem_union_left _ (mem_insert_self _ _)) subset_union_right fun w hw => ?_
    by_cases hwu : G.Adj u0 w
    · exact Or.inr ⟨u0, mem_union_left _ (mem_insert_of_mem (mem_insert_self _ _)), hwu⟩
    · obtain ⟨u, hu, huw⟩ := hU0ok w (mem_filter.mpr ⟨hw, hwu⟩)
      exact Or.inr ⟨u, mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem hu)), huw⟩
  · have hW_degNb1 : ∀ w ∈ W, 8 ≤ (G.neighborFinset w ∩ Nb1).card := fun w hw => by
      have hsub : (G.neighborFinset w).erase z ⊆ (G.neighborFinset w ∩ Nb1) ∪ M := fun y hy => by
        have hySW := hW_nbr w hw hy; have hyN := (mem_erase.mp hy).2
        by_cases hyNb : y ∈ Nb1
        · exact mem_union_left _ (mem_inter.mpr ⟨hyN, hyNb⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hySW, hyNb⟩)
      have h1 := (card_le_card hsub).trans (card_union_le _ _)
      have hdw := hrest w (fun h => hzW (h ▸ hw)); rw [← G.card_neighborFinset_eq_degree] at hdw
      by_cases hz : z ∈ G.neighborFinset w
      · have := card_erase_of_mem hz; omega
      · rw [erase_eq_of_notMem hz] at h1; omega
    by_cases hW6 : 6 ≤ W.card
    · obtain ⟨u1, hu1⟩ := card_pos.mp (show 0 < (G.neighborFinset u0 ∩ Nb1).card by have := hW_degNb1 u0 hu0W; omega)
      have hu1Nb : u1 ∈ Nb1 := (mem_inter.mp hu1).2
      have hu0u1 : G.Adj u0 u1 := (G.mem_neighborFinset u0 u1).mp (mem_inter.mp hu1).1
      obtain ⟨U0', hU0'sub, hU0'c⟩ := exists_subset_card_eq (show 2 ≤ (Nb1.erase u1).card by rw [card_erase_of_mem hu1Nb]; omega)
      have hu1_not : u1 ∉ U0' := fun h => (mem_erase.mp (hU0'sub h)).1 rfl
      let U0 := insert u1 U0'
      have hU0sub : U0 ⊆ Nb1 := insert_subset hu1Nb (hU0'sub.trans (erase_subset _ _))
      have hU0c : U0.card = 3 := by dsimp only [U0]; rw [card_insert_of_notMem hu1_not, hU0'c]
      let D0 := insert u0 (insert b₁ U0)
      have hD0_card : D0.card ≤ 5 := by
        dsimp only [D0]; have h1 := card_insert_le u0 (insert b₁ U0); have h2 := card_insert_le b₁ U0; omega
      have hD0_conn : (G.induce (D0 : Set V)).Connected :=
        connected_insert_of_adj G (insert b₁ U0)
          (connected_insert_star G b₁ U0 fun u hu => (G.mem_neighborFinset b₁ u).mp (hU0sub hu))
          u0 u1 (mem_insert_of_mem (mem_insert_self _ _)) hu0u1.symm
      let D := D0 ∪ p.support.toFinset
      have hD_card : D.card ≤ 5 + ℓ := by
        have hu0_both : u0 ∈ D0 ∩ p.support.toFinset := mem_inter.mpr ⟨mem_insert_self _ _, List.mem_toFinset.mpr p.end_mem_support⟩
        have hpos : 1 ≤ (D0 ∩ p.support.toFinset).card := card_pos.mpr ⟨u0, hu0_both⟩
        have hcu := card_union_add_card_inter D0 p.support.toFinset
        change (D0 ∪ p.support.toFinset).card ≤ 5 + ℓ; omega
      let vprev := p.getVert (ℓ - 1)
      have hvprev_adj : G.Adj vprev u0 := by
        have h1 := p.adj_getVert_succ (i := ℓ - 1) (by omega)
        have h2 : p.getVert (ℓ - 1 + 1) = u0 := by rw [show ℓ - 1 + 1 = p.length by omega]; exact p.getVert_length
        rwa [h2] at h1
      have hvprev_not_Nb1 : vprev ∉ Nb1 := fun hNb => by
        obtain ⟨⟨p1, hp1⟩, _⟩ := walk_split_at G p (ℓ - 1) (by omega)
        exact hQmin p1.length (by omega) ⟨vprev, mem_union_left _ hNb, p1, rfl⟩
      have hvprev_D : vprev ∈ D := mem_union_right _ (List.mem_toFinset.mpr (SimpleGraph.Walk.getVert_mem_support p (ℓ - 1)))
      have hU0_D : U0 ⊆ D := fun u hu => mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem hu))
      refine hFinish D (connected_union_walk_support G D0 hD0_conn p (mem_insert_self _ _))
        (by omega) (mem_union_left _ (mem_insert_of_mem (mem_insert_self _ _))) subset_union_right fun w hw => Or.inr ?_
      by_cases hvprev_z : vprev = z
      · by_cases hzw : G.Adj z w
        · exact ⟨z, hvprev_z ▸ hvprev_D, hzw⟩
        · by_contra hno; push Not at hno
          have hsub : G.neighborFinset w ⊆ S_W \ U0 := fun u hu => by
            have huw := (G.mem_neighborFinset w u).mp hu
            exact mem_sdiff.mpr ⟨hW_nbr w hw (mem_erase.mpr ⟨fun h => hzw (h ▸ huw.symm), hu⟩), fun huU0 => hno u (hU0_D huU0) huw.symm⟩
          have hle := card_le_card hsub; rw [card_sdiff, inter_eq_left.mpr (hU0sub.trans hNb1_sub), G.card_neighborFinset_eq_degree] at hle
          have hdw := hrest w (fun h => hzW (h ▸ hw)); omega
      · have hvprev_SW : vprev ∈ S_W := hW_nbr u0 hu0W (mem_erase.mpr ⟨hvprev_z, (G.mem_neighborFinset u0 vprev).mpr hvprev_adj.symm⟩)
        have hU4_c : (insert vprev U0).card = 4 := by rw [card_insert_of_notMem (fun h => hvprev_not_Nb1 (hU0sub h)), hU0c]
        obtain ⟨u, huU, huw⟩ := hW_hit_4 (insert vprev U0) (insert_subset hvprev_SW (hU0sub.trans hNb1_sub)) (by omega) w hw
        rcases mem_insert.mp huU with huv | hu0'
        · exact ⟨vprev, hvprev_D, huv ▸ huw⟩
        · exact ⟨u, hU0_D hu0', huw⟩
    · have hW5 : W.card = 5 := by omega
      have hW_miss3 : ∀ w ∈ W, (Nb1 \ G.neighborFinset w).card ≤ 3 := fun w hw => by
        have hsub : (G.neighborFinset w).erase z ⊆ S_W ∩ G.neighborFinset w := fun y hy =>
          mem_inter.mpr ⟨hW_nbr w hw hy, (mem_erase.mp hy).2⟩
        have hdw := hrest w (fun h => hzW (h ▸ hw)); rw [← G.card_neighborFinset_eq_degree] at hdw
        have hge10 : 10 ≤ (S_W ∩ G.neighborFinset w).card := by
          have h1 := card_le_card hsub
          by_cases hz : z ∈ G.neighborFinset w
          · have := card_erase_of_mem hz; omega
          · rw [erase_eq_of_notMem hz] at h1; omega
        have hSW_m3 : (S_W \ G.neighborFinset w).card ≤ 3 := by rw [card_sdiff, inter_comm]; omega
        exact (card_le_card (sdiff_subset_sdiff hNb1_sub (Subset.refl _))).trans hSW_m3
      by_cases hub : u0 = b₁
      · let W' := W.erase b₁
        have hW'4 : W'.card = 4 := by dsimp only [W']; rw [card_erase_of_mem hb₁W]; omega
        have hW'_deg : ∀ w ∈ W', Nb1.card - 3 ≤ (Nb1 ∩ G.neighborFinset w).card := fun w hw => by
          have h1 := hW_miss3 w (mem_of_mem_erase hw)
          have h2 : (Nb1 \ G.neighborFinset w).card = Nb1.card - (Nb1 ∩ G.neighborFinset w).card := by rw [card_sdiff, inter_comm]
          have h3 : (Nb1 ∩ G.neighborFinset w).card ≤ Nb1.card := card_le_card inter_subset_left
          omega
        have hex_u1 : ∃ u1 ∈ Nb1, (W'.filter (fun w => ¬ G.Adj u1 w)).card ≤ 1 := by
          have hsum : ∑ u ∈ Nb1, (W'.filter (fun w => G.Adj u w)).card = ∑ w ∈ W', (Nb1 ∩ G.neighborFinset w).card := by
            have h1 : ∀ u ∈ Nb1, (W'.filter (fun w => G.Adj u w)).card = ∑ w ∈ W', if G.Adj u w then 1 else 0 := fun u _ => by rw [card_filter]
            have h2 : ∀ w ∈ W', (Nb1 ∩ G.neighborFinset w).card = ∑ u ∈ Nb1, if G.Adj u w then 1 else 0 := fun w _ => by
              rw [show Nb1 ∩ G.neighborFinset w = Nb1.filter (fun u => G.Adj u w) by ext u; simp [mem_inter, mem_filter, G.mem_neighborFinset, adj_comm], card_filter]
            rw [sum_congr rfl h1, sum_comm, sum_congr rfl h2]
          have hlb : 4 * (Nb1.card - 3) ≤ ∑ u ∈ Nb1, (W'.filter (fun w => G.Adj u w)).card := by
            rw [hsum]; calc 4 * (Nb1.card - 3) = ∑ _w ∈ W', (Nb1.card - 3) := by simp [hW'4]
              _ ≤ ∑ w ∈ W', (Nb1 ∩ G.neighborFinset w).card := sum_le_sum hW'_deg
          obtain ⟨u1, hu1, hhit⟩ : ∃ u1 ∈ Nb1, 3 ≤ (W'.filter (fun w => G.Adj u1 w)).card := by
            by_contra hall; push Not at hall
            have hub2 : ∑ u ∈ Nb1, (W'.filter (fun w => G.Adj u w)).card ≤ 2 * Nb1.card := by
              calc ∑ u ∈ Nb1, (W'.filter (fun w => G.Adj u w)).card ≤ ∑ _u ∈ Nb1, 2 := sum_le_sum fun u hu => by have := hall u hu; omega
                _ = 2 * Nb1.card := by simp [mul_comm]
            omega
          refine ⟨u1, hu1, ?_⟩
          have h1 : (W'.filter (fun w => ¬ G.Adj u1 w)).card + (W'.filter (fun w => G.Adj u1 w)).card = W'.card := by
            rw [add_comm, filter_card_add_filter_neg_card_eq_card]
          omega
        obtain ⟨u1, hu1Nb, hrem1⟩ := hex_u1
        have hex_u2 : ∃ u2 ∈ Nb1, ∀ w ∈ W'.filter (fun w => ¬ G.Adj u1 w), G.Adj u2 w := by
          by_cases hemp : (W'.filter (fun w => ¬ G.Adj u1 w)).card = 0
          · exact ⟨u1, hu1Nb, fun w hw => absurd hw (card_eq_zero.mp hemp ▸ notMem_empty w)⟩
          · obtain ⟨w2, hw2⟩ := card_pos.mp (by omega : 0 < (W'.filter (fun w => ¬ G.Adj u1 w)).card)
            obtain ⟨u2, hu2⟩ := card_pos.mp (show 0 < (G.neighborFinset w2 ∩ Nb1).card by have := hW_degNb1 w2 (mem_of_mem_erase (mem_filter.mp hw2).1); omega)
            refine ⟨u2, (mem_inter.mp hu2).2, fun w hw => ?_⟩
            have hweq : w = w2 := by
              by_contra hne
              have h2 := card_le_card (insert_subset hw (singleton_subset_iff.mpr hw2))
              rw [card_pair hne] at h2; omega
            exact hweq ▸ ((G.mem_neighborFinset w2 u2).mp (mem_inter.mp hu2).1).symm
        obtain ⟨u2, hu2Nb, hu2dom⟩ := hex_u2
        let U0 : Finset V := {u1, u2}
        have hU0sub : U0 ⊆ Nb1 := insert_subset hu1Nb (singleton_subset_iff.mpr hu2Nb)
        let D0 := insert b₁ U0
        have hD0_card : D0.card ≤ 3 := by
          dsimp only [D0, U0]; have h1 := card_insert_le b₁ ({u1, u2} : Finset V); have h2 := card_insert_le u1 ({u2} : Finset V); simp at h2; omega
        have hD0_conn : (G.induce (D0 : Set V)).Connected :=
          connected_insert_star G b₁ U0 fun u hu => (G.mem_neighborFinset b₁ u).mp (hU0sub hu)
        let D := D0 ∪ p.support.toFinset
        have hD_card : D.card ≤ 4 + ℓ := by
          have hu0_both : u0 ∈ D0 ∩ p.support.toFinset := mem_inter.mpr ⟨hub ▸ mem_insert_self _ _, List.mem_toFinset.mpr p.end_mem_support⟩
          have hpos : 1 ≤ (D0 ∩ p.support.toFinset).card := card_pos.mpr ⟨u0, hu0_both⟩
          have hcu := card_union_add_card_inter D0 p.support.toFinset
          change (D0 ∪ p.support.toFinset).card ≤ 4 + ℓ; omega
        refine hFinish D (connected_union_walk_support G D0 hD0_conn p (hub ▸ mem_insert_self _ _))
          (by omega) (mem_union_left _ (mem_insert_self _ _)) subset_union_right fun w hw => ?_
        by_cases hwb : w = b₁
        · exact Or.inl (mem_union_left _ (hwb ▸ mem_insert_self _ _))
        · by_cases hu1w : G.Adj u1 w
          · exact Or.inr ⟨u1, mem_union_left _ (mem_insert_of_mem (mem_insert_self _ _)), hu1w⟩
          · exact Or.inr ⟨u2, mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))),
              hu2dom w (mem_filter.mpr ⟨mem_erase.mpr ⟨hwb, hw⟩, hu1w⟩)⟩
      · let Nu0 := G.neighborFinset u0 ∩ Nb1
        have hNu0_ge8 : 8 ≤ Nu0.card := hW_degNb1 u0 hu0W
        have hNu0_le : Nu0.card ≤ Nb1.card := card_le_card inter_subset_right
        let W' := (W.erase u0).erase b₁
        have hW'_le3 : W'.card ≤ 3 := by
          dsimp only [W']
          have hbu : b₁ ∈ W.erase u0 := mem_erase.mpr ⟨Ne.symm hub, hb₁W⟩
          rw [card_erase_of_mem hbu, card_erase_of_mem hu0W]; omega
        have hW'_deg : ∀ w ∈ W', Nu0.card - 3 ≤ (Nu0 ∩ G.neighborFinset w).card := fun w hw => by
          have hwW : w ∈ W := mem_of_mem_erase (mem_of_mem_erase hw)
          have h2 := hW_miss3 w hwW
          have h3 : (Nu0 \ G.neighborFinset w).card ≤ (Nb1 \ G.neighborFinset w).card := card_le_card (sdiff_subset_sdiff inter_subset_right (Subset.refl _))
          have h4 : (Nu0 \ G.neighborFinset w).card = Nu0.card - (Nu0 ∩ G.neighborFinset w).card := by rw [card_sdiff, inter_comm]
          have h5 : (Nu0 ∩ G.neighborFinset w).card ≤ Nu0.card := card_le_card inter_subset_left
          omega
        have hex_u1 : ∃ u1 ∈ Nu0, (W'.filter (fun w => ¬ G.Adj u1 w)).card ≤ 1 := by
          by_cases hW'1 : W'.card ≤ 1
          · obtain ⟨u1, hu1⟩ := card_pos.mp (by omega : 0 < Nu0.card)
            exact ⟨u1, hu1, (card_le_card (filter_subset _ _)).trans hW'1⟩
          · have hsum : ∑ u ∈ Nu0, (W'.filter (fun w => G.Adj u w)).card = ∑ w ∈ W', (Nu0 ∩ G.neighborFinset w).card := by
              have h1 : ∀ u ∈ Nu0, (W'.filter (fun w => G.Adj u w)).card = ∑ w ∈ W', if G.Adj u w then 1 else 0 := fun u _ => by rw [card_filter]
              have h2 : ∀ w ∈ W', (Nu0 ∩ G.neighborFinset w).card = ∑ u ∈ Nu0, if G.Adj u w then 1 else 0 := fun w _ => by
                rw [show Nu0 ∩ G.neighborFinset w = Nu0.filter (fun u => G.Adj u w) by ext u; simp [mem_inter, mem_filter, G.mem_neighborFinset, adj_comm], card_filter]
              rw [sum_congr rfl h1, sum_comm, sum_congr rfl h2]
            have hlb : W'.card * (Nu0.card - 3) ≤ ∑ u ∈ Nu0, (W'.filter (fun w => G.Adj u w)).card := by
              rw [hsum]; calc W'.card * (Nu0.card - 3) = ∑ _w ∈ W', (Nu0.card - 3) := by simp
                _ ≤ ∑ w ∈ W', (Nu0 ∩ G.neighborFinset w).card := sum_le_sum hW'_deg
            have hgt : (W'.card - 2) * Nu0.card < W'.card * (Nu0.card - 3) := by
              by_cases h2 : W'.card = 2
              · rw [h2]; omega
              · have h3 : W'.card = 3 := by omega
                rw [h3]; omega
            obtain ⟨u1, hu1, hhit⟩ : ∃ u1 ∈ Nu0, W'.card - 1 ≤ (W'.filter (fun w => G.Adj u1 w)).card := by
              by_contra hall; push Not at hall
              have hub : ∑ u ∈ Nu0, (W'.filter (fun w => G.Adj u w)).card ≤ (W'.card - 2) * Nu0.card := by
                calc ∑ u ∈ Nu0, (W'.filter (fun w => G.Adj u w)).card ≤ ∑ _u ∈ Nu0, (W'.card - 2) := sum_le_sum fun u hu => by have := hall u hu; omega
                  _ = (W'.card - 2) * Nu0.card := by simp [mul_comm]
              omega
            refine ⟨u1, hu1, ?_⟩
            have h1 : (W'.filter (fun w => ¬ G.Adj u1 w)).card + (W'.filter (fun w => G.Adj u1 w)).card = W'.card := by
              rw [add_comm, filter_card_add_filter_neg_card_eq_card]
            omega
        obtain ⟨u1, hu1Nu, hrem1⟩ := hex_u1
        have hu1Nb : u1 ∈ Nb1 := (mem_inter.mp hu1Nu).2
        have hu0u1 : G.Adj u0 u1 := (G.mem_neighborFinset u0 u1).mp (mem_inter.mp hu1Nu).1
        have hex_u2 : ∃ u2 ∈ Nb1, ∀ w ∈ W'.filter (fun w => ¬ G.Adj u1 w), G.Adj u2 w := by
          by_cases hemp : (W'.filter (fun w => ¬ G.Adj u1 w)).card = 0
          · exact ⟨u1, hu1Nb, fun w hw => absurd hw (card_eq_zero.mp hemp ▸ notMem_empty w)⟩
          · obtain ⟨w2, hw2⟩ := card_pos.mp (by omega : 0 < (W'.filter (fun w => ¬ G.Adj u1 w)).card)
            have hw2W : w2 ∈ W := mem_of_mem_erase (mem_of_mem_erase (mem_filter.mp hw2).1)
            obtain ⟨u2, hu2⟩ := card_pos.mp (show 0 < (G.neighborFinset w2 ∩ Nb1).card by have := hW_degNb1 w2 hw2W; omega)
            refine ⟨u2, (mem_inter.mp hu2).2, fun w hw => ?_⟩
            have hweq : w = w2 := by
              have h1 : ({w, w2} : Finset V) ⊆ W'.filter (fun w => ¬ G.Adj u1 w) := insert_subset hw (singleton_subset_iff.mpr hw2)
              by_contra hne; have h2 := card_le_card h1; rw [card_pair hne] at h2; omega
            exact hweq ▸ ((G.mem_neighborFinset w2 u2).mp (mem_inter.mp hu2).1).symm
        obtain ⟨u2, hu2Nb, hu2dom⟩ := hex_u2
        let U0 : Finset V := {u1, u2}
        have hU0sub : U0 ⊆ Nb1 := insert_subset hu1Nb (singleton_subset_iff.mpr hu2Nb)
        let D0 := insert u0 (insert b₁ U0)
        have hD0_card : D0.card ≤ 4 := by
          dsimp only [D0, U0]; have h1 := card_insert_le u0 (insert b₁ {u1, u2}); have h2 := card_insert_le b₁ ({u1, u2} : Finset V)
          have h3 := card_insert_le u1 ({u2} : Finset V); simp at h3; omega
        have hD0_conn : (G.induce (D0 : Set V)).Connected :=
          connected_insert_of_adj G (insert b₁ U0)
            (connected_insert_star G b₁ U0 fun u hu => (G.mem_neighborFinset b₁ u).mp (hU0sub hu))
            u0 u1 (mem_insert_of_mem (mem_insert_self _ _)) hu0u1.symm
        let D := D0 ∪ p.support.toFinset
        have hD_card : D.card ≤ 4 + ℓ := by
          have hu0_both : u0 ∈ D0 ∩ p.support.toFinset := mem_inter.mpr ⟨mem_insert_self _ _, List.mem_toFinset.mpr p.end_mem_support⟩
          have hpos : 1 ≤ (D0 ∩ p.support.toFinset).card := card_pos.mpr ⟨u0, hu0_both⟩
          have hcu := card_union_add_card_inter D0 p.support.toFinset
          change (D0 ∪ p.support.toFinset).card ≤ 4 + ℓ; omega
        refine hFinish D (connected_union_walk_support G D0 hD0_conn p (mem_insert_self _ _))
          (by omega) (mem_union_left _ (mem_insert_of_mem (mem_insert_self _ _))) subset_union_right fun w hw => ?_
        by_cases hwu0 : w = u0
        · exact Or.inl (mem_union_left _ (hwu0 ▸ mem_insert_self _ _))
        · by_cases hwb1 : w = b₁
          · exact Or.inl (mem_union_left _ (mem_insert_of_mem (hwb1 ▸ mem_insert_self _ _)))
          · have hwW' : w ∈ W' := mem_erase.mpr ⟨hwb1, mem_erase.mpr ⟨hwu0, hw⟩⟩
            by_cases hu1w : G.Adj u1 w
            · exact Or.inr ⟨u1, mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))), hu1w⟩
            · exact Or.inr ⟨u2, mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))),
                hu2dom w (mem_filter.mpr ⟨hwW', hu1w⟩)⟩

end WOWII190
