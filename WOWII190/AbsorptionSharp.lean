import WOWII190.Absorption

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Sharp Hoa + `x₀`-Split + `e`-Cancellation (`AbsorptionSharp.lean`, 0 sorry)
Improves `Absorption.hoa_e_cancellation_ls_ge_two_s` by:
1. Sharp Case 2a threshold `Δ - 5 + a - e` (exact `|D| + |R| ≤ Δ`), tightening the Case 1
   miss count from `Δ - 4 + a` down to **`Δ - 6 + a`**!
2. Unified shortest path to `Nb1 ∪ W` in Case 2b, relaxing the window hypothesis from
   `Δ - 4 + a < s` to **`Δ - 4 + a ≤ s`**!
-/

omit [DecidableEq V] in
theorem hoa_e_cancellation_sharp (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) {s Δ : ℕ} (hs : 4 ≤ s) (hΔ : 6 ≤ Δ)
    (hmin : ∀ v : V, s ≤ G.degree v)
    (hn : Fintype.card V = 2 * s + Δ)
    (W S_W : Finset V) (hWne : W.Nonempty) (hWSW_disj : Disjoint W S_W)
    (hW_nbr : ∀ w ∈ W, G.neighborFinset w ⊆ S_W)
    (hW_card : s + 7 ≤ W.card + Δ)
    (hwin : Δ - 4 + (S_W.card - s) ≤ s)
    (hbinom : ∃ u : ℕ, (S_W.card - s) + 1 ≤ u ∧ u + (S_W.card - s) + 1 ≤ Δ ∧
      (2 * Δ - 7 - (S_W.card - s)) * Nat.choose (Δ - 6 + (S_W.card - s)) u <
        (Δ - u - (S_W.card - s)) * Nat.choose s u) :
    (2 * s : ℝ) ≤ Ls G := by
  classical
  obtain ⟨b1, hb1W⟩ := hWne
  let Nb1 := G.neighborFinset b1
  have hNb1_sub : Nb1 ⊆ S_W := hW_nbr b1 hb1W
  have hNb1_card : s ≤ Nb1.card := by
    change s ≤ (G.neighborFinset b1).card
    rw [G.card_neighborFinset_eq_degree]; exact hmin b1
  have hSW_lo : s ≤ S_W.card := hNb1_card.trans (Finset.card_le_card hNb1_sub)
  let a := S_W.card - s
  let e := Nb1.card - s
  have he_le_a : e ≤ a := by
    have := Finset.card_le_card hNb1_sub; omega
  have ha_lt_s : a < s := by omega
  let M := S_W \ Nb1
  have hM_card : M.card = a - e := by
    dsimp [M]; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hNb1_sub]; omega
  let T := Finset.univ \ (W ∪ S_W)
  have hT_card : T.card = 2 * s + Δ - W.card - S_W.card := by
    dsimp [T]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Finset.card_union_of_disjoint hWSW_disj, hn]
    omega
  have hTM_disj : Disjoint T M := by
    rw [Finset.disjoint_left]; intro v hvT hvM
    exact (Finset.mem_sdiff.mp hvT).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp hvM).1)
  have hTM_card : (T ∪ M).card ≤ 2 * Δ - 7 - e := by
    rw [Finset.card_union_of_disjoint hTM_disj, hT_card, hM_card]
    have hWSW_le : W.card + S_W.card ≤ 2 * s + Δ := by
      have := Finset.card_le_univ (W ∪ S_W)
      rwa [Finset.card_union_of_disjoint hWSW_disj, hn] at this
    omega
  have hT_card_le : T.card ≤ 2 * Δ - 7 - a := by
    rw [hT_card]
    have hWSW_le : W.card + S_W.card ≤ 2 * s + Δ := by
      have := Finset.card_le_univ (W ∪ S_W)
      rwa [Finset.card_union_of_disjoint hWSW_disj, hn] at this
    omega
  have hW_hit_SW : ∀ (U : Finset V), U ⊆ S_W → a + 1 ≤ U.card →
      ∀ w ∈ W, ∃ u ∈ U, G.Adj u w := by
    intro U hUsub hUcard w hwW
    by_contra hno; push Not at hno
    have hsub : G.neighborFinset w ⊆ S_W \ U := by
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨hW_nbr w hwW hx, fun hxU => hno x hxU ((G.mem_neighborFinset w x).mp hx).symm⟩
    have hle := Finset.card_le_card hsub
    rw [G.card_neighborFinset_eq_degree, Finset.card_sdiff, Finset.inter_eq_left.mpr hUsub] at hle
    have := hmin w; omega
  have hW_adj_Nb1 : ∀ w ∈ W, ∃ u ∈ Nb1, G.Adj w u := by
    intro w hwW
    obtain ⟨u, hu, huw⟩ := hW_hit_SW Nb1 hNb1_sub (by omega) w hwW
    exact ⟨u, hu, huw.symm⟩
  have hT_no_W : ∀ x ∈ T, ∀ w ∈ W, ¬ G.Adj x w := by
    intro x hxT w hwW hxw
    have hxSW : x ∈ S_W := hW_nbr w hwW ((G.mem_neighborFinset w x).mpr hxw.symm)
    exact (Finset.mem_sdiff.mp hxT).2 (Finset.mem_union_right _ hxSW)
  have hR_sub_TM_gen : ∀ (D U : Finset V), U ⊆ S_W → a + 1 ≤ U.card → b1 ∈ D → U ⊆ D →
      (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v) ⊆ T ∪ M := by
    intro D U hUsub hUcard hb1D hUD v hv
    have hvno : ∀ u ∈ D, ¬ G.Adj u v := (Finset.mem_filter.mp hv).2
    by_cases hvW : v ∈ W
    · exfalso
      obtain ⟨u, huU, huv⟩ := hW_hit_SW U hUsub hUcard v hvW
      exact hvno u (hUD huU) huv
    · by_cases hvSW : v ∈ S_W
      · by_cases hvNb1 : v ∈ Nb1
        · exfalso; exact hvno b1 hb1D ((G.mem_neighborFinset b1 v).mp hvNb1)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvSW, hvNb1⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun h =>
          (Finset.mem_union.mp h).elim hvW hvSW⟩)
  have hex_U_with_card : ∀ (k : ℕ), 1 ≤ k → k ≤ s → ∀ u0 ∈ Nb1,
      ∃ U : Finset V, U ⊆ Nb1 ∧ u0 ∈ U ∧ U.card = k := by
    intro k hk1 hks u0 hu0
    have hcard_er : k - 1 ≤ (Nb1.erase u0).card := by rw [Finset.card_erase_of_mem hu0]; omega
    obtain ⟨U0, hU0sub, hU0card⟩ := Finset.exists_subset_card_eq hcard_er
    have hu0not : u0 ∉ U0 := fun h => (Finset.mem_erase.mp (hU0sub h)).1 rfl
    refine ⟨insert u0 U0, ?_, Finset.mem_insert_self u0 U0, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hu0
      · exact (Finset.mem_erase.mp (hU0sub hx')).2
    · rw [Finset.card_insert_of_notMem hu0not, hU0card]; omega
  -- Sharp threshold: Δ - 5 + a - e
  by_cases hCase2 : ∃ x0 ∈ T, Δ - 5 + a - e ≤ ((G.neighborFinset x0) ∩ (T ∪ M)).card
  · obtain ⟨x0, hx0T, hx0deg⟩ := hCase2
    by_cases hAdjNb1 : ∃ u0 ∈ Nb1, G.Adj x0 u0
    · -- Case 2a: exact |D| + |R| ≤ (a + 3) + (2Δ - 7 - e) - (Δ - 4 + a - e) = Δ
      obtain ⟨u0, hu0, hx0u0⟩ := hAdjNb1
      obtain ⟨U, hUsub, hu0U, hUcard⟩ := hex_U_with_card (a + 1) (by omega) (by omega) u0 hu0
      let D := insert x0 (insert b1 U)
      have hb1_not_U : b1 ∉ U := fun h =>
        G.loopless.irrefl b1 ((G.mem_neighborFinset b1 b1).mp (hUsub h))
      have hx0_not_b1U : x0 ∉ insert b1 U := by
        intro h
        rcases Finset.mem_insert.mp h with rfl | hx0U
        · exact (Finset.mem_sdiff.mp hx0T).2 (Finset.mem_union_left _ hb1W)
        · exact (Finset.mem_sdiff.mp hx0T).2 (Finset.mem_union_right _ (hNb1_sub (hUsub hx0U)))
      have hD_card : D.card = a + 3 := by
        dsimp [D]
        rw [Finset.card_insert_of_notMem hx0_not_b1U, Finset.card_insert_of_notMem hb1_not_U, hUcard]
      have hD_conn : (G.induce (D : Set V)).Connected :=
        connected_insert_of_adj G (insert b1 U)
          (connected_insert_star G b1 U fun u hu => (G.mem_neighborFinset b1 u).mp (hUsub hu))
          x0 u0 (Finset.mem_insert_of_mem hu0U) hx0u0.symm
      let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
      let Cov := insert x0 ((G.neighborFinset x0) ∩ (T ∪ M))
      have hCov_sub : Cov ⊆ T ∪ M := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact Finset.mem_union_left _ hx0T
        · exact (Finset.mem_inter.mp hv').2
      have hCov_card : Δ - 4 + a - e ≤ Cov.card := by
        have hx0notN : x0 ∉ (G.neighborFinset x0) ∩ (T ∪ M) := fun h =>
          G.loopless.irrefl x0 ((G.mem_neighborFinset x0 x0).mp (Finset.mem_inter.mp h).1)
        dsimp [Cov]; rw [Finset.card_insert_of_notMem hx0notN]; omega
      have hR_sub : R ⊆ (T ∪ M) \ Cov := by
        intro v hv
        refine Finset.mem_sdiff.mpr ⟨hR_sub_TM_gen D U (hUsub.trans hNb1_sub) (by omega)
          (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          (fun z hz => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)) hv, ?_⟩
        intro hvCov
        rcases Finset.mem_insert.mp hvCov with rfl | hvN
        · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2 (Finset.mem_insert_self _ _)
        · exact (Finset.mem_filter.mp hv).2 x0 (Finset.mem_insert_self _ _)
            ((G.mem_neighborFinset x0 v).mp (Finset.mem_inter.mp hvN).1)
      have hR_card : R.card ≤ (T ∪ M).card - Cov.card := by
        have := Finset.card_le_card hR_sub
        rwa [Finset.card_sdiff, Finset.inter_eq_left.mpr hCov_sub] at this
      have hDR : D.card + R.card ≤ Δ := by omega
      have habs := cds_absorption G hG D ⟨x0, Finset.mem_insert_self _ _⟩ hD_conn
      have h2s_le : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
      exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s_le).trans habs
    · -- Case 2b: x0 has NO neighbor in Nb1; take shortest path from x0 to Nb1 ∪ W!
      push Not at hAdjNb1
      have hx0_all_TM : G.neighborFinset x0 ⊆ T ∪ M := by
        intro w hw
        have hxw : G.Adj x0 w := (G.mem_neighborFinset x0 w).mp hw
        by_cases hwW : w ∈ W
        · exact absurd hxw (hT_no_W x0 hx0T w hwW)
        · by_cases hwSW : w ∈ S_W
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwSW, fun h => hAdjNb1 w h hxw⟩)
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun h =>
              (Finset.mem_union.mp h).elim hwW hwSW⟩)
      let Q (ℓ : ℕ) : Prop := ∃ u ∈ Nb1 ∪ W, ∃ p : G.Walk x0 u, p.length = ℓ
      have hQex : ∃ ℓ, Q ℓ := by
        obtain ⟨p⟩ := hG x0 b1
        exact ⟨p.length, b1, Finset.mem_union_right _ hb1W, p, rfl⟩
      let ℓ := Nat.find hQex
      obtain ⟨u0, hu0, p, hplen⟩ := Nat.find_spec hQex
      have hQmin : ∀ ℓ' < ℓ, ¬ Q ℓ' := fun ℓ' hlt => Nat.find_min hQex hlt
      have hℓ_ge2 : 2 ≤ ℓ := by
        cases p with
        | nil =>
          rcases Finset.mem_union.mp hu0 with hNb | hW
          · exact False.elim ((Finset.mem_sdiff.mp hx0T).2 (Finset.mem_union_right _ (hNb1_sub hNb)))
          · exact False.elim ((Finset.mem_sdiff.mp hx0T).2 (Finset.mem_union_left _ hW))
        | @cons _ w _ hadj rest =>
          cases rest with
          | nil =>
            rcases Finset.mem_union.mp hu0 with hNb | hW
            · exact absurd hadj (hAdjNb1 _ hNb)
            · exact absurd hadj (hT_no_W x0 hx0T _ hW)
          | cons _ _ => simp at hplen; omega
      -- Extra = {p.getVert i | 2 ≤ i ≤ ℓ - 1} has size ℓ - 2, ALL in T ∪ M and outside {x0} ∪ N(x0)
      let extraIdx : Finset (Fin (ℓ + 1)) :=
        Finset.univ.filter (fun i : Fin (ℓ + 1) => 2 ≤ i.1 ∧ i.1 + 1 ≤ ℓ)
      have hextraIdx_card : ℓ - 2 ≤ extraIdx.card := by
        let eFin : Fin (ℓ - 2) ↪ Fin (ℓ + 1) :=
          ⟨fun j => ⟨j.1 + 2, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
        have hsub : Finset.univ.map eFin ⊆ extraIdx := by
          intro i hi
          obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [eFin]; omega, by dsimp [eFin]; omega⟩
        have h1 := Finset.card_le_card hsub
        rwa [Finset.card_map, Finset.card_univ, Fintype.card_fin] at h1
      let Extra : Finset V := extraIdx.image (fun i => p.getVert i.1)
      have hgetVert_inj : ∀ i j : Fin (ℓ + 1), p.getVert i.1 = p.getVert j.1 → i = j := by
        intro i j hij
        by_contra hne
        wlog hlt : i.1 < j.1 generalizing i j
        · exact this j i hij.symm (Ne.symm hne) (by omega)
        obtain ⟨⟨p1, hp1⟩, _⟩ := walk_split_at G p i.1 (by omega)
        obtain ⟨_, ⟨p2, hp2⟩⟩ := walk_split_at G p j.1 (by omega)
        let hq : G.Walk x0 u0 := (p1.copy rfl hij).append p2
        have hqlen : hq.length < ℓ := by
          change ((p1.copy rfl hij).append p2).length < ℓ
          rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_copy, hp1, hp2, hplen]; omega
        exact hQmin hq.length hqlen ⟨u0, hu0, hq, rfl⟩
      have hExtra_card : ℓ - 2 ≤ Extra.card := by
        dsimp [Extra]
        rw [Finset.card_image_of_injOn (fun a _ b _ h => hgetVert_inj a b h)]
        exact hextraIdx_card
      have hExtra_props : ∀ v ∈ Extra, v ∈ T ∪ M ∧ v ∈ p.support.toFinset ∧ v ∉ insert x0 (G.neighborFinset x0) := by
        intro v hv
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨_, hi2, hi_end⟩ := Finset.mem_filter.mp hi
        have hv_mem_sup : p.getVert i.1 ∈ p.support := SimpleGraph.Walk.getVert_mem_support p i.1
        have hv_not_target : p.getVert i.1 ∉ Nb1 ∪ W := by
          intro htg
          obtain ⟨⟨p1, hp1⟩, _⟩ := walk_split_at G p i.1 (by omega)
          exact hQmin p1.length (by omega) ⟨p.getVert i.1, htg, p1, rfl⟩
        have hv_not_Nb1 : p.getVert i.1 ∉ Nb1 := fun h => hv_not_target (Finset.mem_union_left _ h)
        have hv_not_W : p.getVert i.1 ∉ W := fun h => hv_not_target (Finset.mem_union_right _ h)
        have hv_TM : p.getVert i.1 ∈ T ∪ M := by
          by_cases hvSW : p.getVert i.1 ∈ S_W
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvSW, hv_not_Nb1⟩)
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
              (Finset.mem_union.mp h).elim hv_not_W hvSW⟩)
        have hv_not_x0N : p.getVert i.1 ∉ insert x0 (G.neighborFinset x0) := by
          intro hmem
          rcases Finset.mem_insert.mp hmem with heq | hN
          · have h0 : p.getVert (0 : Fin (ℓ + 1)).1 = x0 := p.getVert_zero
            have := congrArg Fin.val (hgetVert_inj i ⟨0, by omega⟩ (heq.trans h0.symm))
            dsimp at this; omega
          · have hadj0 : G.Adj x0 (p.getVert i.1) := (G.mem_neighborFinset x0 _).mp hN
            obtain ⟨_, ⟨p2, hp2⟩⟩ := walk_split_at G p i.1 (by omega)
            let hq : G.Walk x0 u0 := SimpleGraph.Walk.cons hadj0 p2
            have hqlen : hq.length < ℓ := by
              change (SimpleGraph.Walk.cons hadj0 p2).length < ℓ
              rw [SimpleGraph.Walk.length_cons, hp2, hplen]; omega
            exact hQmin hq.length hqlen ⟨u0, hu0, hq, rfl⟩
        exact ⟨hv_TM, List.mem_toFinset.mpr hv_mem_sup, hv_not_x0N⟩
      let Cov := insert x0 (G.neighborFinset x0) ∪ Extra
      have hCov_sub : Cov ⊆ T ∪ M := by
        intro v hv
        rcases Finset.mem_union.mp hv with h1 | h2
        · rcases Finset.mem_insert.mp h1 with rfl | hN
          · exact Finset.mem_union_left _ hx0T
          · exact hx0_all_TM hN
        · exact (hExtra_props v h2).1
      have hCov_disj : Disjoint (insert x0 (G.neighborFinset x0)) Extra := by
        rw [Finset.disjoint_right]; intro v hv; exact (hExtra_props v hv).2.2
      have hCov_card : s + 1 + (ℓ - 2) ≤ Cov.card := by
        dsimp [Cov]
        rw [Finset.card_union_of_disjoint hCov_disj]
        have hx0_notN : x0 ∉ G.neighborFinset x0 := fun h =>
          G.loopless.irrefl x0 ((G.mem_neighborFinset x0 x0).mp h)
        rw [Finset.card_insert_of_notMem hx0_notN, G.card_neighborFinset_eq_degree]
        have := hmin x0; omega
      have hCov_le_TM : Cov.card ≤ (T ∪ M).card := Finset.card_le_card hCov_sub
      -- Build connected D of size ≤ a + 2 + ℓ containing b1, p.support, and some U ⊆ S_W of size a + 1
      have hex_D : ∃ (D U : Finset V), (G.induce (D : Set V)).Connected ∧
          D.card ≤ a + 2 + ℓ ∧ b1 ∈ D ∧ p.support.toFinset ⊆ D ∧
          U ⊆ S_W ∧ a + 1 ≤ U.card ∧ U ⊆ D := by
        rcases Finset.mem_union.mp hu0 with hu0Nb | hu0W
        · -- Subcase I: u0 ∈ Nb1
          obtain ⟨U, hUsub, hu0U, hUcard⟩ := hex_U_with_card (a + 1) (by omega) (by omega) u0 hu0Nb
          let D0 := insert b1 U
          have hD0_conn : (G.induce (D0 : Set V)).Connected :=
            connected_insert_star G b1 U fun u hu => (G.mem_neighborFinset b1 u).mp (hUsub hu)
          have hb1_not_U : b1 ∉ U := fun h =>
            G.loopless.irrefl b1 ((G.mem_neighborFinset b1 b1).mp (hUsub h))
          have hD0_card : D0.card = a + 2 := by
            dsimp [D0]; rw [Finset.card_insert_of_notMem hb1_not_U, hUcard]
          let D := D0 ∪ p.support.toFinset
          have hD_card : D.card ≤ a + 2 + ℓ := by
            have hlen_sup : p.support.toFinset.card ≤ ℓ + 1 := by
              have := List.toFinset_card_le p.support
              rw [SimpleGraph.Walk.length_support, hplen] at this; exact this
            have hu0_both : u0 ∈ D0 ∩ p.support.toFinset :=
              Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hu0U, List.mem_toFinset.mpr p.end_mem_support⟩
            have hpos_int : 1 ≤ (D0 ∩ p.support.toFinset).card := Finset.card_pos.mpr ⟨u0, hu0_both⟩
            have hcu := Finset.card_union_add_card_inter D0 p.support.toFinset
            change (D0 ∪ p.support.toFinset).card ≤ a + 2 + ℓ; omega
          exact ⟨D, U, connected_union_walk_support G D0 hD0_conn p (Finset.mem_insert_of_mem hu0U),
            hD_card, Finset.mem_union_left _ (Finset.mem_insert_self _ _), Finset.subset_union_right,
            hUsub.trans hNb1_sub, by omega,
            (Finset.subset_insert _ _).trans Finset.subset_union_left⟩
        · -- Subcase II: u0 ∈ W
          let vprev := p.getVert (ℓ - 1)
          have hvprev_adj : G.Adj vprev u0 := by
            have h1 := p.adj_getVert_succ (i := ℓ - 1) (by omega)
            have h2 : p.getVert (ℓ - 1 + 1) = u0 := by
              rw [show ℓ - 1 + 1 = p.length by omega]; exact p.getVert_length
            rwa [h2] at h1
          have hvprev_SW : vprev ∈ S_W := hW_nbr u0 hu0W ((G.mem_neighborFinset u0 vprev).mpr hvprev_adj.symm)
          have hvprev_not_Nb1 : vprev ∉ Nb1 := by
            intro hNb
            obtain ⟨⟨p1, hp1⟩, _⟩ := walk_split_at G p (ℓ - 1) (by omega)
            exact hQmin p1.length (by omega) ⟨vprev, Finset.mem_union_left _ hNb, p1, rfl⟩
          have hvprev_M : vprev ∈ M := Finset.mem_sdiff.mpr ⟨hvprev_SW, hvprev_not_Nb1⟩
          have ha_pos : 1 ≤ a := by
            have : 1 ≤ M.card := Finset.card_pos.mpr ⟨vprev, hvprev_M⟩; omega
          obtain ⟨u1, hu1Nb, hu0u1⟩ := hW_adj_Nb1 u0 hu0W
          obtain ⟨U0, hU0sub, hu1U0, hU0card⟩ := hex_U_with_card a ha_pos (by omega) u1 hu1Nb
          let D0 := insert u0 (insert b1 U0)
          have hD0_conn : (G.induce (D0 : Set V)).Connected :=
            connected_insert_of_adj G (insert b1 U0)
              (connected_insert_star G b1 U0 fun u hu => (G.mem_neighborFinset b1 u).mp (hU0sub hu))
              u0 u1 (Finset.mem_insert_of_mem hu1U0) hu0u1.symm
          have hD0_card : D0.card ≤ a + 2 := by
            calc D0.card ≤ (insert b1 U0).card + 1 := Finset.card_insert_le _ _
              _ ≤ (U0.card + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
              _ = a + 2 := by rw [hU0card]
          let D := D0 ∪ p.support.toFinset
          have hD_card : D.card ≤ a + 2 + ℓ := by
            have hlen_sup : p.support.toFinset.card ≤ ℓ + 1 := by
              have := List.toFinset_card_le p.support
              rw [SimpleGraph.Walk.length_support, hplen] at this; exact this
            have hu0_both : u0 ∈ D0 ∩ p.support.toFinset :=
              Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, List.mem_toFinset.mpr p.end_mem_support⟩
            have hpos_int : 1 ≤ (D0 ∩ p.support.toFinset).card := Finset.card_pos.mpr ⟨u0, hu0_both⟩
            have hcu := Finset.card_union_add_card_inter D0 p.support.toFinset
            change (D0 ∪ p.support.toFinset).card ≤ a + 2 + ℓ; omega
          let U := insert vprev U0
          have hvprev_not_U0 : vprev ∉ U0 := fun h => hvprev_not_Nb1 (hU0sub h)
          have hU_card : U.card = a + 1 := by
            dsimp [U]; rw [Finset.card_insert_of_notMem hvprev_not_U0, hU0card]
          have hU_sub_SW : U ⊆ S_W := Finset.insert_subset hvprev_SW (hU0sub.trans hNb1_sub)
          have hU_sub_D : U ⊆ D := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz0
            · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (SimpleGraph.Walk.getVert_mem_support p (ℓ - 1)))
            · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz0))
          exact ⟨D, U, connected_union_walk_support G D0 hD0_conn p (Finset.mem_insert_self _ _),
            hD_card, Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
            Finset.subset_union_right, hU_sub_SW, by omega, hU_sub_D⟩
      obtain ⟨D, U, hD_conn, hD_card, hb1D, hp_sub_D, hU_sub_SW, hU_card, hU_sub_D⟩ := hex_D
      let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
      have hx0_in_D : x0 ∈ D := hp_sub_D (List.mem_toFinset.mpr p.start_mem_support)
      have hR_sub : R ⊆ (T ∪ M) \ Cov := by
        intro v hv
        refine Finset.mem_sdiff.mpr ⟨hR_sub_TM_gen D U hU_sub_SW hU_card hb1D hU_sub_D hv, ?_⟩
        intro hvCov
        rcases Finset.mem_union.mp hvCov with h1 | h2
        · rcases Finset.mem_insert.mp h1 with rfl | hN
          · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2 hx0_in_D
          · exact (Finset.mem_filter.mp hv).2 x0 hx0_in_D ((G.mem_neighborFinset x0 v).mp hN)
        · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2 (hp_sub_D (hExtra_props v h2).2.1)
      have hR_card : R.card ≤ (T ∪ M).card - Cov.card := by
        have := Finset.card_le_card hR_sub
        rwa [Finset.card_sdiff, Finset.inter_eq_left.mpr hCov_sub] at this
      have hDR : D.card + R.card ≤ Δ := by omega
      have habs := cds_absorption G hG D ⟨x0, hx0_in_D⟩ hD_conn
      have h2s_le : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
      exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s_le).trans habs
  · -- Case 1: every x ∈ T misses ≤ Δ - 6 + a vertices of Nb1!
    push Not at hCase2
    obtain ⟨u, hu_lo, hu_hi, hu_ineq⟩ := hbinom
    have hmiss_le : ∀ x ∈ T, (Nb1 \ G.neighborFinset x).card ≤ Δ - 6 + a := by
      intro x hxT
      have hxTM_lt := hCase2 x hxT
      have hsub_x : G.neighborFinset x ⊆ (Nb1 ∩ G.neighborFinset x) ∪ ((G.neighborFinset x) ∩ (T ∪ M)) := by
        intro w hw
        have hxw : G.Adj x w := (G.mem_neighborFinset x w).mp hw
        by_cases hwNb1 : w ∈ Nb1
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hwNb1, hw⟩)
        · refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw, ?_⟩)
          by_cases hwW : w ∈ W
          · exact absurd hxw (hT_no_W x hxT w hwW)
          · by_cases hwSW : w ∈ S_W
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwSW, hwNb1⟩)
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun h =>
                (Finset.mem_union.mp h).elim hwW hwSW⟩)
      have hle := (Finset.card_le_card hsub_x).trans (Finset.card_union_le _ _)
      rw [G.card_neighborFinset_eq_degree] at hle
      have hdiff : (Nb1 \ G.neighborFinset x).card = Nb1.card - (Nb1 ∩ G.neighborFinset x).card := by
        rw [Finset.card_sdiff, Finset.inter_comm]
      have := hmin x
      omega
    let Pu := Nb1.powersetCard u
    have hPu_card : Pu.card = Nat.choose Nb1.card u := Finset.card_powersetCard u Nb1
    have hchoose_le : Nat.choose s u ≤ Pu.card := by
      rw [hPu_card]; exact Nat.choose_le_choose u hNb1_card
    have hPu_pos : 0 < Pu.card := by
      have hcs_pos : 0 < Nat.choose s u := by
        by_contra h0
        have : Nat.choose s u = 0 := by omega
        rw [this, mul_zero] at hu_ineq; omega
      omega
    let RT (U : Finset V) : Finset V := T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)
    have hsum_eq : ∑ U ∈ Pu, (RT U).card =
        ∑ x ∈ T, ((Nb1 \ G.neighborFinset x).powersetCard u).card := by
      have h1 : ∀ U ∈ Pu, (RT U).card = ∑ x ∈ T, if U ⊆ Nb1 \ G.neighborFinset x then 1 else 0 := by
        intro U hU
        have hUsub : U ⊆ Nb1 := (Finset.mem_powersetCard.mp hU).1
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hiff : (∀ w ∈ U, ¬ G.Adj w x) ↔ U ⊆ Nb1 \ G.neighborFinset x := by
          constructor
          · intro h w hw
            exact Finset.mem_sdiff.mpr ⟨hUsub hw, fun hwx => h w hw ((G.mem_neighborFinset x w).mp hwx).symm⟩
          · intro h w hw hwx
            exact (Finset.mem_sdiff.mp (h hw)).2 ((G.mem_neighborFinset x w).mpr hwx.symm)
        simp [hiff]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      have h2 : ((Nb1 \ G.neighborFinset x).powersetCard u) =
          Pu.filter (fun U => U ⊆ Nb1 \ G.neighborFinset x) := by
        ext U; simp only [Pu, Finset.mem_powersetCard, Finset.mem_filter]
        constructor
        · rintro ⟨hsub, hcard⟩; exact ⟨⟨hsub.trans Finset.sdiff_subset, hcard⟩, hsub⟩
        · rintro ⟨⟨_, hcard⟩, hsub⟩; exact ⟨hsub, hcard⟩
      rw [h2, Finset.card_filter]
    have hsum_lt : ∑ U ∈ Pu, (RT U).card < (Δ - u - a) * Pu.card := by
      rw [hsum_eq]
      have hle1 : ∑ x ∈ T, ((Nb1 \ G.neighborFinset x).powersetCard u).card ≤
          T.card * Nat.choose (Δ - 6 + a) u := by
        calc ∑ x ∈ T, ((Nb1 \ G.neighborFinset x).powersetCard u).card
            = ∑ x ∈ T, Nat.choose (Nb1 \ G.neighborFinset x).card u :=
              Finset.sum_congr rfl fun x _ => Finset.card_powersetCard u _
          _ ≤ ∑ _x ∈ T, Nat.choose (Δ - 6 + a) u :=
              Finset.sum_le_sum fun x hx => Nat.choose_le_choose u (hmiss_le x hx)
          _ = T.card * Nat.choose (Δ - 6 + a) u := by simp
      have hle2 : T.card * Nat.choose (Δ - 6 + a) u ≤ (2 * Δ - 7 - a) * Nat.choose (Δ - 6 + a) u :=
        Nat.mul_le_mul_right _ hT_card_le
      have hle3 : (Δ - u - a) * Nat.choose s u ≤ (Δ - u - a) * Pu.card :=
        Nat.mul_le_mul_left _ hchoose_le
      exact lt_of_le_of_lt (hle1.trans hle2) (lt_of_lt_of_le hu_ineq hle3)
    have hex_U : ∃ U ∈ Pu, (RT U).card < Δ - u - a := by
      by_contra hall; push Not at hall
      have hge : (Δ - u - a) * Pu.card ≤ ∑ U ∈ Pu, (RT U).card := by
        calc (Δ - u - a) * Pu.card
            = ∑ _U ∈ Pu, (Δ - u - a) := by simp [mul_comm]
          _ ≤ ∑ U ∈ Pu, (RT U).card := Finset.sum_le_sum hall
      omega
    obtain ⟨U, hUPu, hRT_lt⟩ := hex_U
    obtain ⟨hUsub, hUcard⟩ := Finset.mem_powersetCard.mp hUPu
    let D := insert b1 U
    have hb1_not_U : b1 ∉ U := fun h =>
      G.loopless.irrefl b1 ((G.mem_neighborFinset b1 b1).mp (hUsub h))
    have hD_card : D.card = u + 1 := by
      dsimp [D]; rw [Finset.card_insert_of_notMem hb1_not_U, hUcard]
    have hD_conn : (G.induce (D : Set V)).Connected :=
      connected_insert_star G b1 U fun w hw => (G.mem_neighborFinset b1 w).mp (hUsub hw)
    let R := (Finset.univ \ D).filter (fun v => ∀ w ∈ D, ¬ G.Adj w v)
    have hR_sub : R ⊆ M ∪ RT U := by
      intro v hv
      have hTM := hR_sub_TM_gen D U (hUsub.trans hNb1_sub) (by omega)
        (Finset.mem_insert_self _ _) (Finset.subset_insert _ _) hv
      rcases Finset.mem_union.mp hTM with hvT | hvM
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvT, fun w hw =>
          (Finset.mem_filter.mp hv).2 w (Finset.mem_insert_of_mem hw)⟩)
      · exact Finset.mem_union_left _ hvM
    have hR_card : R.card ≤ M.card + (RT U).card :=
      (Finset.card_le_card hR_sub).trans (Finset.card_union_le _ _)
    have hDR : D.card + R.card ≤ Δ := by omega
    have habs := cds_absorption G hG D ⟨b1, Finset.mem_insert_self _ _⟩ hD_conn
    have h2s_le : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
    exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s_le).trans habs

end WOWII190
