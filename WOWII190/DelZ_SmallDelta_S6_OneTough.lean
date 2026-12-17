import WOWII190.TheoremC_SmallN_OneTough
import WOWII190.DelZ_Absorption_Split
import WOWII190.DelZ_S10_HoaSpecial

/-!
# `DelZ_SmallDelta_S6_OneTough.lean` — `1`-Tough `G - z` Closure for `s = 6, 13 ≤ n ≤ 16` (0 sorry)

Proves `delZ_oneTough_s6_13to16`:
For a connected graph `G` with `∀ v ≠ z, 6 ≤ G.degree v`, `13 ≤ |V| ≤ 16`,
`IsOneTough (G - z)`, and `Ls G < 12`, `G` is traceable (`IsTraceable G`).

Proof structure:
1. `|V| ≤ 15` (`Δ ∈ {1, 2, 3}`): direct application of
   `TheoremC_SmallN_OneTough.delZ_traceable_of_oneTough_le_2s3`.
2. `|V| = 16` (`Δ = 4`): by contradiction via `DelZ_Window.delZ_hoa_window_extract`:
   - `a = 0` (`S_W.card = 5`): closed directly by `delZ_hoa_e_cancellation_split`.
   - `a = 1` (`S_W.card = 6`, `W.card ≥ 5`, `T.card ≤ 4`):
     * Branch I (`∃ b₁ ∈ W, ¬ G.Adj b₁ z`): `Nb1 = S_W`.
       Either some `x₀ ∈ T` misses `≥ 4` of `Nb1` (forcing `|Nb1 ∩ N(x₀)| = 2`, `x₀ ~ z`, and
       `x₀` dominating `T.erase x₀`, so `D = {x₀, b₁, u₀, u₁}` has `|D| ≤ 4, R = ∅`),
       or `∀ x ∈ T, |Nb1 \ N(x)| ≤ 3`, giving `U ⊆ Nb1` of size `2` dominating `T`
       (`D = insert b₁ U`, `|D| ≤ 3, R ⊆ {z}`, `|D| + |R| ≤ 4`).
     * Branch II (`∀ w ∈ W, G.Adj w z`): `Nw.card ≥ 5, M.card ≤ 1, T.card ≤ 4`.
       Handles `Nw ∩ N(x₀) = ∅` via `delZ_case2b_branchII_tight`, `4 ≤ |Nw \ N(x₀)|` via
       `D = {x₀, u₁, w₀, z}` (`R = ∅`), `M = ∅` via `exists_subset_undom_lt` (`u = 3`),
       and `M = {m₀}` (`Nw.card = 5`) via `exists_subset_undom_lt` (`u = 3` or `u = 2`) plus
       exact degree/double-counting analysis on `m₀` and `T₃` when `Nw ∩ N(m₀) = ∅`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem delZ_oneTough_s6_13to16 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 6 ≤ G.degree v)
    (hn1 : 13 ≤ Fintype.card V) (hn4 : Fintype.card V ≤ 16)
    (htough : IsOneTough (G.induce {v : V | v ≠ z}))
    (hLs : Ls G < 12) : IsTraceable G := by
  by_cases hn3 : Fintype.card V ≤ 15
  · exact delZ_traceable_of_oneTough_le_2s3 G hConn z (s := 6) (Δ := Fintype.card V - 12)
      (by omega) (by omega) (by omega) (by omega) hrest (by omega) htough
  have hn16 : Fintype.card V = 16 := by omega
  by_contra hnotT
  obtain ⟨W, S_W, hWne, hdisj, hzW, hzSW, hW_nbr, hW_card, hSW_hi⟩ :=
    delZ_hoa_window_extract G hConn z (s := 6) (Δ := 4) (by omega) (by omega) (by omega)
      hrest hn16 htough hnotT
  have hSW_lo : 5 ≤ S_W.card := by
    obtain ⟨w₀, hw₀⟩ := hWne
    have h1 := Finset.card_le_card (hW_nbr w₀ hw₀)
    have h2 := hrest w₀ (fun h => hzW (h ▸ hw₀))
    rw [← G.card_neighborFinset_eq_degree] at h2
    by_cases hz : z ∈ G.neighborFinset w₀
    · have := Finset.card_erase_of_mem hz; omega
    · rw [Finset.erase_eq_of_notMem hz] at h1; omega
  by_cases hSW5 : S_W.card = 5
  · have hLs_ge : (12 : ℝ) ≤ Ls G := by
      have h := delZ_hoa_e_cancellation_split G hConn z (s := 6) (Δ := 4)
        (by omega) (by omega) (by omega) hrest hn16 W S_W hWne hdisj hzW hzSW
        hW_nbr hW_card hSW_hi (by omega)
        (fun _ h1 => by rw [hSW5] at h1; omega)
        (by rw [hSW5]; exact Or.inl ⟨2, by omega, by omega, by decide⟩)
      norm_num at h
      exact h
    linarith
  have hSW6 : S_W.card = 6 := by omega
  have hW5 : 5 ≤ W.card := by omega
  let T : Finset V := Finset.univ.erase z \ (W ∪ S_W)
  have hz_not_WSW : z ∉ W ∪ S_W := fun h => (Finset.mem_union.mp h).elim hzW hzSW
  have hWSW_sub : W ∪ S_W ⊆ Finset.univ.erase z := fun x hx =>
    Finset.mem_erase.mpr ⟨fun h => hz_not_WSW (h ▸ hx), Finset.mem_univ x⟩
  have hWSW_le : W.card + S_W.card ≤ 15 := by
    have hle := Finset.card_le_card hWSW_sub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ z),
        Finset.card_univ, hn16] at hle
    exact hle
  have hT_card : T.card = 15 - W.card - S_W.card := by
    dsimp only [T]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hWSW_sub,
        Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ,
        Finset.card_union_of_disjoint hdisj, hn16]
    omega
  have hT_le4 : T.card ≤ 4 := by omega
  have hT_no_W : ∀ x ∈ T, ∀ w ∈ W, ¬ G.Adj x w := fun x hxT w hwW hxw => by
    have hxz : x ≠ z := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hxT).1).1
    exact (Finset.mem_sdiff.mp hxT).2 (Finset.mem_union_right _
      (hW_nbr w hwW (Finset.mem_erase.mpr ⟨hxz, (G.mem_neighborFinset w x).mpr hxw.symm⟩)))
  have hW_hit2 : ∀ U : Finset V, U ⊆ S_W → 2 ≤ U.card → ∀ w ∈ W, ∃ u ∈ U, G.Adj u w := by
    intro U hUsub hU2 w hwW
    by_contra hno; push Not at hno
    have hsub : (G.neighborFinset w).erase z ⊆ S_W \ U := fun u hu =>
      Finset.mem_sdiff.mpr ⟨hW_nbr w hwW hu, fun huU =>
        hno u huU ((G.mem_neighborFinset w u).mp (Finset.mem_erase.mp hu).2).symm⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hUsub] at hle
    have hdw := hrest w (fun h => hzW (h ▸ hwW))
    rw [← G.card_neighborFinset_eq_degree] at hdw
    by_cases hz : z ∈ G.neighborFinset w
    · have := Finset.card_erase_of_mem hz; omega
    · rw [Finset.erase_eq_of_notMem hz] at hle; omega
  have hLs12 : (12 : ℝ) ≤ Ls G := by
    by_cases hBranchI : ∃ b₁ ∈ W, ¬ G.Adj b₁ z
    · -- Branch I: ∃ b₁ ∈ W, ¬ G.Adj b₁ z ⇒ Nb1 = S_W
      obtain ⟨b₁, hb₁W, hb₁z⟩ := hBranchI
      let Nb1 := G.neighborFinset b₁
      have hNb1_sub : Nb1 ⊆ S_W := fun u hu => by
        have huz : u ≠ z := fun h => hb₁z (h ▸ (G.mem_neighborFinset b₁ u).mp hu)
        exact hW_nbr b₁ hb₁W (Finset.mem_erase.mpr ⟨huz, hu⟩)
      have hNb1_card6 : 6 ≤ Nb1.card := by
        dsimp only [Nb1]; rw [G.card_neighborFinset_eq_degree]
        exact hrest b₁ (fun h => hzW (h ▸ hb₁W))
      have hNb1_eq : Nb1 = S_W := Finset.eq_of_subset_of_card_le hNb1_sub (by omega)
      have hNb1_c : Nb1.card = 6 := by rw [hNb1_eq, hSW6]
      by_cases hCaseA : ∃ x₀ ∈ T, 4 ≤ (Nb1 \ G.neighborFinset x₀).card
      · obtain ⟨x₀, hx₀T, hx₀miss⟩ := hCaseA
        have hx₀z : x₀ ≠ z := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx₀T).1).1
        have hsub_x : G.neighborFinset x₀ ⊆
            (Nb1 ∩ G.neighborFinset x₀) ∪ (G.neighborFinset x₀ ∩ T.erase x₀) ∪
              ({z} ∩ G.neighborFinset x₀) := by
          intro u hu
          have hxu := (G.mem_neighborFinset x₀ u).mp hu
          by_cases huz : u = z
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_singleton.mpr huz, hu⟩)
          · apply Finset.mem_union_left
            by_cases huSW : u ∈ S_W
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hNb1_eq.symm ▸ huSW, hu⟩)
            · refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hu,
                Finset.mem_erase.mpr ⟨G.ne_of_adj hxu.symm, Finset.mem_sdiff.mpr
                  ⟨Finset.mem_erase.mpr ⟨huz, Finset.mem_univ u⟩, fun hm =>
                    (Finset.mem_union.mp hm).elim (fun huW => hT_no_W x₀ hx₀T u huW hxu) huSW⟩⟩⟩)
        have hdx := hrest x₀ hx₀z
        rw [← G.card_neighborFinset_eq_degree] at hdx
        have hcu := (Finset.card_le_card hsub_x).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_right (Finset.card_union_le _ _) _))
        have hsplit : (Nb1 \ G.neighborFinset x₀).card + (Nb1 ∩ G.neighborFinset x₀).card = Nb1.card := by
          rw [Finset.card_sdiff, Finset.inter_comm]
          have : (Nb1 ∩ G.neighborFinset x₀).card ≤ Nb1.card := Finset.card_le_card Finset.inter_subset_left
          omega
        have hTer_le3 : (T.erase x₀).card ≤ 3 := by rw [Finset.card_erase_of_mem hx₀T]; omega
        have hNTer_le : (G.neighborFinset x₀ ∩ T.erase x₀).card ≤ (T.erase x₀).card :=
          Finset.card_le_card Finset.inter_subset_right
        have hz_le1 : ({z} ∩ G.neighborFinset x₀).card ≤ 1 :=
          (Finset.card_le_card Finset.inter_subset_left).trans (by simp)
        have hx₀z_adj : G.Adj x₀ z := by
          have hpos : 1 ≤ ({z} ∩ G.neighborFinset x₀).card := by omega
          obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
          exact (Finset.mem_singleton.mp (Finset.mem_inter.mp hu).1) ▸
            (G.mem_neighborFinset x₀ u).mp (Finset.mem_inter.mp hu).2
        have hx₀_dom_T : ∀ y ∈ T, y ≠ x₀ → G.Adj x₀ y := by
          intro y hyT hyx
          have heq : G.neighborFinset x₀ ∩ T.erase x₀ = T.erase x₀ :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
          have hy_in : y ∈ G.neighborFinset x₀ ∩ T.erase x₀ :=
            heq.symm ▸ Finset.mem_erase.mpr ⟨hyx, hyT⟩
          exact (G.mem_neighborFinset x₀ y).mp (Finset.mem_inter.mp hy_in).1
        obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < (Nb1 ∩ G.neighborFinset x₀).card)
        have hu₀Nb : u₀ ∈ Nb1 := (Finset.mem_inter.mp hu₀).1
        have hxu₀ : G.Adj x₀ u₀ := (G.mem_neighborFinset x₀ u₀).mp (Finset.mem_inter.mp hu₀).2
        obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hu₀Nb]; omega : 0 < (Nb1.erase u₀).card)
        have hu₁ne : u₁ ≠ u₀ := (Finset.mem_erase.mp hu₁).1
        have hu₁Nb : u₁ ∈ Nb1 := (Finset.mem_erase.mp hu₁).2
        let D : Finset V := insert x₀ (insert b₁ {u₀, u₁})
        have hD_card : D.card ≤ 4 := by
          calc D.card ≤ (insert b₁ ({u₀, u₁} : Finset V)).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({u₀, u₁} : Finset V).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
            _ ≤ 4 := by have := Finset.card_pair hu₁ne.symm; omega
        have hD_conn : (G.induce (D : Set V)).Connected :=
          connected_insert_of_adj G (insert b₁ {u₀, u₁})
            (connected_insert_star G b₁ {u₀, u₁} fun u hu => by
              rcases Finset.mem_insert.mp hu with hu0 | hu'
              · rw [hu0]; exact (G.mem_neighborFinset b₁ u₀).mp hu₀Nb
              · rw [Finset.mem_singleton.mp hu']; exact (G.mem_neighborFinset b₁ u₁).mp hu₁Nb)
            x₀ u₀ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hxu₀.symm
        let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
        have hR_empty : R = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
          have hvnotD : v ∉ D := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
          have hvno : ∀ u ∈ D, ¬ G.Adj u v := (Finset.mem_filter.mp hv).2
          by_cases hvz : v = z
          · exact hvno x₀ (Finset.mem_insert_self _ _) (hvz ▸ hx₀z_adj)
          · by_cases hvW : v ∈ W
            · obtain ⟨u, huU, huv⟩ := hW_hit2 {u₀, u₁}
                (Finset.insert_subset (hNb1_sub hu₀Nb) (Finset.singleton_subset_iff.mpr (hNb1_sub hu₁Nb)))
                (by rw [Finset.card_pair hu₁ne.symm]) v hvW
              exact hvno u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huU)) huv
            · by_cases hvSW : v ∈ S_W
              · have hvNb : v ∈ Nb1 := hNb1_eq.symm ▸ hvSW
                exact hvno b₁ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
                  ((G.mem_neighborFinset b₁ v).mp hvNb)
              · have hvT : v ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩,
                  fun h => (Finset.mem_union.mp h).elim hvW hvSW⟩
                have hvx : v ≠ x₀ := fun h => hvnotD (h ▸ Finset.mem_insert_self _ _)
                exact hvno x₀ (Finset.mem_insert_self _ _) (hx₀_dom_T v hvT hvx)
        have habs := cds_absorption G hConn D ⟨x₀, Finset.mem_insert_self _ _⟩ hD_conn
        have hR0 : R.card = 0 := by rw [hR_empty, Finset.card_empty]
        have h12 : 12 ≤ Fintype.card V - D.card - R.card := by omega
        exact (show (12 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h12).trans habs
      · push Not at hCaseA
        have hmiss3 : ∀ x ∈ T, (Nb1 \ G.neighborFinset x).card ≤ 3 := fun x hx => by
          have := hCaseA x hx; omega
        have hineq : T.card * Nat.choose 3 2 < 1 * Nat.choose Nb1.card 2 := by
          have h1 : T.card * Nat.choose 3 2 ≤ 4 * Nat.choose 3 2 := Nat.mul_le_mul_right _ hT_le4
          have h2 : 4 * Nat.choose 3 2 < 1 * Nat.choose 6 2 := by decide
          rw [hNb1_c]; omega
        obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nb1 T hmiss3 hineq
        have hRT0 : ∀ x ∈ T, ∃ u ∈ U, G.Adj u x := fun x hx => by
          by_contra hno; push Not at hno
          have hpos : 0 < (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card :=
            Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hno⟩⟩
          omega
        let D : Finset V := insert b₁ U
        have hb₁_not_U : b₁ ∉ U := fun h =>
          G.loopless.irrefl b₁ ((G.mem_neighborFinset b₁ b₁).mp (hUsub h))
        have hD_card : D.card = 3 := by dsimp only [D]; rw [Finset.card_insert_of_notMem hb₁_not_U, hUc]
        have hD_conn : (G.induce (D : Set V)).Connected :=
          connected_insert_star G b₁ U fun u hu => (G.mem_neighborFinset b₁ u).mp (hUsub hu)
        let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
        have hR_sub : R ⊆ {z} := fun v hv => by
          have hvno := (Finset.mem_filter.mp hv).2
          by_cases hvz : v = z
          · exact Finset.mem_singleton.mpr hvz
          · exfalso
            by_cases hvW : v ∈ W
            · obtain ⟨u, huU, huv⟩ := hW_hit2 U (hUsub.trans hNb1_sub) (by omega) v hvW
              exact hvno u (Finset.mem_insert_of_mem huU) huv
            · by_cases hvSW : v ∈ S_W
              · have hvNb : v ∈ Nb1 := hNb1_eq.symm ▸ hvSW
                exact hvno b₁ (Finset.mem_insert_self _ _) ((G.mem_neighborFinset b₁ v).mp hvNb)
              · have hvT : v ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩,
                  fun h => (Finset.mem_union.mp h).elim hvW hvSW⟩
                obtain ⟨u, huU, huv⟩ := hRT0 v hvT
                exact hvno u (Finset.mem_insert_of_mem huU) huv
        have hR_le1 : R.card ≤ 1 := (Finset.card_le_card hR_sub).trans (by simp)
        have habs := cds_absorption G hConn D ⟨b₁, Finset.mem_insert_self _ _⟩ hD_conn
        have h12 : 12 ≤ Fintype.card V - D.card - R.card := by omega
        exact (show (12 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h12).trans habs
    · -- Branch II: ∀ w ∈ W, G.Adj w z
      push Not at hBranchI
      obtain ⟨w₀, hw₀W⟩ := hWne
      let Nw := (G.neighborFinset w₀).erase z
      have hNw_sub : Nw ⊆ S_W := hW_nbr w₀ hw₀W
      have hw₀z : G.Adj w₀ z := hBranchI w₀ hw₀W
      have hNw_card5 : 5 ≤ Nw.card := by
        have hdeg := hrest w₀ (fun h => hzW (h ▸ hw₀W))
        rw [← G.card_neighborFinset_eq_degree] at hdeg
        dsimp only [Nw]
        rw [Finset.card_erase_of_mem ((G.mem_neighborFinset w₀ z).mpr hw₀z)]
        omega
      let M : Finset V := S_W \ Nw
      have hNw_le6 : Nw.card ≤ 6 := (Finset.card_le_card hNw_sub).trans hSW6.le
      have hM_card : M.card = 6 - Nw.card := by
        dsimp only [M]; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hNw_sub]; omega
      have hM_le1 : M.card ≤ 1 := by omega
      have hdisj_TM : Disjoint T M := Finset.disjoint_left.mpr fun v hvT hvM =>
        (Finset.mem_sdiff.mp hvT).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp hvM).1)
      have hTM_card : (T ∪ M).card = 15 - W.card - Nw.card := by
        have hNw_le : Nw.card ≤ S_W.card := Finset.card_le_card hNw_sub
        rw [Finset.card_union_of_disjoint hdisj_TM, hT_card, hM_card]; omega
      by_cases hCase2b : ∃ x₀ ∈ T, ∀ u ∈ Nw, ¬ G.Adj x₀ u
      · obtain ⟨x₀, hx₀T, hno⟩ := hCase2b
        have h := delZ_case2b_branchII_tight G hConn z (s := 6) (Δ := 4) hrest hn16 W S_W hdisj hzW hzSW
          hBranchI hW_nbr (by omega) w₀ hw₀W x₀ hx₀T hno (by omega)
        norm_num at h
        exact h
      · push Not at hCase2b
        by_cases hCaseA : ∃ x₀ ∈ T, 4 ≤ (Nw \ G.neighborFinset x₀).card
        · obtain ⟨x₀, hx₀T, hx₀miss⟩ := hCaseA
          obtain ⟨u₁, hu₁Nw, hx₀u₁⟩ := hCase2b x₀ hx₀T
          have hx₀z : x₀ ≠ z := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx₀T).1).1
          have hw₀u₁ : G.Adj w₀ u₁ := (G.mem_neighborFinset w₀ u₁).mp (Finset.mem_erase.mp hu₁Nw).2
          have hNx_cover : G.neighborFinset x₀ ⊆
              (Nw ∩ G.neighborFinset x₀) ∪ (G.neighborFinset x₀ ∩ (T ∪ M)) ∪
                ({z} ∩ G.neighborFinset x₀) := by
            intro v hv
            have hxv := (G.mem_neighborFinset x₀ v).mp hv
            by_cases hvz : v = z
            · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_singleton.mpr hvz, hv⟩)
            · apply Finset.mem_union_left
              by_cases hvNw : v ∈ Nw
              · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvNw, hv⟩)
              · refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hv, ?_⟩)
                by_cases hvSW : v ∈ S_W
                · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvSW, hvNw⟩)
                · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
                    ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩,
                      fun hm => (Finset.mem_union.mp hm).elim (fun hW => hT_no_W x₀ hx₀T v hW hxv) hvSW⟩)
          have hdx := hrest x₀ hx₀z
          rw [← G.card_neighborFinset_eq_degree] at hdx
          have hNx_le := (Finset.card_le_card hNx_cover).trans ((Finset.card_union_le _ _).trans
            (Nat.add_le_add_right (Finset.card_union_le _ _) _))
          have hz_le1 : ({z} ∩ G.neighborFinset x₀).card ≤ 1 :=
            (Finset.card_le_card Finset.inter_subset_left).trans (by simp)
          have hNw_split : (Nw \ G.neighborFinset x₀).card + (Nw ∩ G.neighborFinset x₀).card = Nw.card := by
            rw [Finset.card_sdiff, Finset.inter_comm]
            have : (Nw ∩ G.neighborFinset x₀).card ≤ Nw.card := Finset.card_le_card Finset.inter_subset_left
            omega
          let D : Finset V := insert x₀ (insert u₁ {w₀, z})
          have hD_card : D.card ≤ 4 := by
            calc D.card ≤ (insert u₁ ({w₀, z} : Finset V)).card + 1 := Finset.card_insert_le _ _
              _ ≤ ({w₀, z} : Finset V).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
              _ ≤ 4 := by have := Finset.card_insert_le w₀ ({z} : Finset V); simp at this; omega
          have hD_conn : (G.induce (D : Set V)).Connected :=
            connected_insert_of_adj G (insert u₁ {w₀, z})
              (connected_insert_of_adj G {w₀, z}
                (connected_insert_star G w₀ {z} fun v hv => by rw [Finset.mem_singleton.mp hv]; exact hw₀z)
                u₁ w₀ (Finset.mem_insert_self _ _) hw₀u₁)
              x₀ u₁ (Finset.mem_insert_self _ _) hx₀u₁.symm
          let Cov := insert x₀ (G.neighborFinset x₀ ∩ (T ∪ M))
          have hCov_sub : Cov ⊆ T ∪ M := Finset.insert_subset (Finset.mem_union_left _ hx₀T) Finset.inter_subset_right
          have hCov_card : Cov.card = (G.neighborFinset x₀ ∩ (T ∪ M)).card + 1 :=
            Finset.card_insert_of_notMem fun h =>
              G.loopless.irrefl x₀ ((G.mem_neighborFinset x₀ x₀).mp (Finset.mem_inter.mp h).1)
          let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
          have hR_sub : R ⊆ (T ∪ M) \ Cov := fun v hv => by
            have hvno := (Finset.mem_filter.mp hv).2
            have hvnotD := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
            have hzD : z ∈ D := by simp [D]
            have hw₀D : w₀ ∈ D := by simp [D]
            have hx₀D : x₀ ∈ D := Finset.mem_insert_self _ _
            have hvz : v ≠ z := fun h => hvnotD (h ▸ hzD)
            have hvTM : v ∈ T ∪ M := by
              by_cases hvW : v ∈ W
              · exact absurd (hBranchI v hvW).symm (hvno z hzD)
              · by_cases hvSW : v ∈ S_W
                · by_cases hvNw : v ∈ Nw
                  · exact absurd ((G.mem_neighborFinset w₀ v).mp (Finset.mem_erase.mp hvNw).2) (hvno w₀ hw₀D)
                  · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvSW, hvNw⟩)
                · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
                    ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩,
                      fun h => (Finset.mem_union.mp h).elim hvW hvSW⟩)
            refine Finset.mem_sdiff.mpr ⟨hvTM, fun hvC => ?_⟩
            rcases Finset.mem_insert.mp hvC with rfl | hN
            · exact hvnotD hx₀D
            · exact hvno x₀ hx₀D ((G.mem_neighborFinset x₀ v).mp (Finset.mem_inter.mp hN).1)
          have hR_card : R.card ≤ (T ∪ M).card - Cov.card := by
            have := Finset.card_le_card hR_sub
            rwa [Finset.card_sdiff, Finset.inter_eq_left.mpr hCov_sub] at this
          have hCov_le : Cov.card ≤ (T ∪ M).card := Finset.card_le_card hCov_sub
          have habs := cds_absorption G hConn D ⟨x₀, Finset.mem_insert_self _ _⟩ hD_conn
          have h12 : 12 ≤ Fintype.card V - D.card - R.card := by omega
          exact (show (12 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h12).trans habs
        · push Not at hCaseA
          have hT_miss3 : ∀ x ∈ T, (Nw \ G.neighborFinset x).card ≤ 3 := fun x hx => by
            have := hCaseA x hx; omega
          have hclose_U3 : ∀ U : Finset V, U ⊆ Nw → U.card = 3 →
              (∀ x ∈ T, ∃ u ∈ U, G.Adj u x) → (∀ m ∈ M, ∃ u ∈ U, G.Adj u m) → (12 : ℝ) ≤ Ls G := by
            intro U hUsub hUc hTU hMU
            let D := insert w₀ U
            have hw₀_not_U : w₀ ∉ U := fun h =>
              G.loopless.irrefl w₀ ((G.mem_neighborFinset w₀ w₀).mp (Finset.mem_erase.mp (hUsub h)).2)
            have hD_card : D.card = 4 := by dsimp only [D]; rw [Finset.card_insert_of_notMem hw₀_not_U, hUc]
            have hD_conn : (G.induce (D : Set V)).Connected :=
              connected_insert_star G w₀ U fun u hu => (G.mem_neighborFinset w₀ u).mp (Finset.mem_erase.mp (hUsub hu)).2
            let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
            have hR_empty : R = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
              have hvno := (Finset.mem_filter.mp hv).2
              by_cases hvz : v = z
              · exact hvno w₀ (Finset.mem_insert_self _ _) (hvz ▸ hw₀z)
              · by_cases hvW : v ∈ W
                · obtain ⟨u, huU, huv⟩ := hW_hit2 U (hUsub.trans hNw_sub) (by omega) v hvW
                  exact hvno u (Finset.mem_insert_of_mem huU) huv
                · by_cases hvSW : v ∈ S_W
                  · by_cases hvNw : v ∈ Nw
                    · exact hvno w₀ (Finset.mem_insert_self _ _) ((G.mem_neighborFinset w₀ v).mp (Finset.mem_erase.mp hvNw).2)
                    · obtain ⟨u, huU, huv⟩ := hMU v (Finset.mem_sdiff.mpr ⟨hvSW, hvNw⟩)
                      exact hvno u (Finset.mem_insert_of_mem huU) huv
                  · have hvT : v ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩,
                      fun h => (Finset.mem_union.mp h).elim hvW hvSW⟩
                    obtain ⟨u, huU, huv⟩ := hTU v hvT
                    exact hvno u (Finset.mem_insert_of_mem huU) huv
            have habs := cds_absorption G hConn D ⟨w₀, Finset.mem_insert_self _ _⟩ hD_conn
            have hR0 : R.card = 0 := by rw [hR_empty, Finset.card_empty]
            have h12 : 12 ≤ Fintype.card V - D.card - R.card := by omega
            exact (show (12 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h12).trans habs
          by_cases hM0 : M.card = 0
          · have hNw6 : Nw.card = 6 := by omega
            have hineq : T.card * Nat.choose 3 3 < 1 * Nat.choose Nw.card 3 := by
              calc T.card * Nat.choose 3 3 ≤ 4 * Nat.choose 3 3 := Nat.mul_le_mul_right _ hT_le4
                _ < 1 * Nat.choose 6 3 := by decide
                _ = 1 * Nat.choose Nw.card 3 := by rw [hNw6]
            obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nw T hT_miss3 hineq
            refine hclose_U3 U hUsub hUc (fun x hx => ?_) (fun m hm => by simp [Finset.card_eq_zero.mp hM0] at hm)
            by_contra hno; push Not at hno
            have hpos : 0 < (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card :=
              Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hno⟩⟩
            omega
          · have hM1 : M.card = 1 := by omega
            have hNw5 : Nw.card = 5 := by omega
            obtain ⟨m₀, hm₀_eq⟩ := Finset.card_eq_one.mp hM1
            have hm₀M : m₀ ∈ M := hm₀_eq ▸ Finset.mem_singleton_self m₀
            have hm₀SW : m₀ ∈ S_W := (Finset.mem_sdiff.mp hm₀M).1
            have hm₀z : m₀ ≠ z := fun h => hzSW (h ▸ hm₀SW)
            by_cases hm₀_miss3 : (Nw \ G.neighborFinset m₀).card ≤ 3
            · have hTM_miss3 : ∀ v ∈ T ∪ M, (Nw \ G.neighborFinset v).card ≤ 3 := fun v hv => by
                rcases Finset.mem_union.mp hv with hvT | hvM
                · exact hT_miss3 v hvT
                · rw [hm₀_eq, Finset.mem_singleton] at hvM; exact hvM ▸ hm₀_miss3
              have hineq : (T ∪ M).card * Nat.choose 3 3 < 1 * Nat.choose Nw.card 3 := by
                calc (T ∪ M).card * Nat.choose 3 3 ≤ 5 * Nat.choose 3 3 :=
                      Nat.mul_le_mul_right _ (by omega)
                  _ < 1 * Nat.choose 5 3 := by decide
                  _ = 1 * Nat.choose Nw.card 3 := by rw [hNw5]
              obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nw (T ∪ M) hTM_miss3 hineq
              have hhit : ∀ v ∈ T ∪ M, ∃ u ∈ U, G.Adj u v := fun v hv => by
                by_contra hno; push Not at hno
                have hpos : 0 < ((T ∪ M).filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card :=
                  Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hno⟩⟩
                omega
              exact hclose_U3 U hUsub hUc (fun x hx => hhit x (Finset.mem_union_left _ hx))
                (fun m hm => hhit m (Finset.mem_union_right _ hm))
            · by_cases hm₀_Nw : ∃ u₁ ∈ Nw, G.Adj m₀ u₁
              · obtain ⟨u₁, hu₁Nw, hm₀u₁⟩ := hm₀_Nw
                let A' := Nw.erase u₁
                have hA'4 : A'.card = 4 := by dsimp only [A']; rw [Finset.card_erase_of_mem hu₁Nw, hNw5]
                let T' := T.filter (fun x => ¬ G.Adj u₁ x)
                have hT'_le4 : T'.card ≤ 4 := (Finset.card_le_card (Finset.filter_subset _ _)).trans hT_le4
                have hT'_miss2 : ∀ x ∈ T', (A' \ G.neighborFinset x).card ≤ 2 := fun x hx => by
                  have hxT := (Finset.mem_filter.mp hx).1
                  have hxu₁ := (Finset.mem_filter.mp hx).2
                  have hu₁_in : u₁ ∈ Nw \ G.neighborFinset x :=
                    Finset.mem_sdiff.mpr ⟨hu₁Nw, fun h => hxu₁ ((G.mem_neighborFinset x u₁).mp h).symm⟩
                  have hsub : A' \ G.neighborFinset x ⊆ (Nw \ G.neighborFinset x).erase u₁ := fun y hy =>
                    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hy).1).1,
                      Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hy).1).2,
                        (Finset.mem_sdiff.mp hy).2⟩⟩
                  have hle := Finset.card_le_card hsub
                  rw [Finset.card_erase_of_mem hu₁_in] at hle
                  have := hT_miss3 x hxT; omega
                have hineq : T'.card * Nat.choose 2 2 < 1 * Nat.choose A'.card 2 := by
                  calc T'.card * Nat.choose 2 2 ≤ 4 * Nat.choose 2 2 := Nat.mul_le_mul_right _ hT'_le4
                    _ < 1 * Nat.choose 4 2 := by decide
                    _ = 1 * Nat.choose A'.card 2 := by rw [hA'4]
                obtain ⟨U', hU'sub, hU'c, hRT'⟩ := exists_subset_undom_lt G A' T' hT'_miss2 hineq
                have hu₁_not_U' : u₁ ∉ U' := fun h => (Finset.mem_erase.mp (hU'sub h)).1 rfl
                let U := insert u₁ U'
                have hUsub : U ⊆ Nw := Finset.insert_subset hu₁Nw (hU'sub.trans (Finset.erase_subset _ _))
                have hUc : U.card = 3 := by dsimp only [U]; rw [Finset.card_insert_of_notMem hu₁_not_U', hU'c]
                refine hclose_U3 U hUsub hUc (fun x hx => ?_) (fun m hm => ?_)
                · by_cases hxu₁ : G.Adj u₁ x
                  · exact ⟨u₁, Finset.mem_insert_self _ _, hxu₁⟩
                  · by_contra hno; push Not at hno
                    have hpos : 0 < (T'.filter (fun y => ∀ w ∈ U', ¬ G.Adj w y)).card :=
                      Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr
                        ⟨Finset.mem_filter.mpr ⟨hx, hxu₁⟩, fun w hw => hno w (Finset.mem_insert_of_mem hw)⟩⟩
                    omega
                · rw [hm₀_eq, Finset.mem_singleton] at hm
                  exact ⟨u₁, Finset.mem_insert_self _ _, hm ▸ hm₀u₁.symm⟩
              · -- Nw ∩ N(m₀) = ∅
                push Not at hm₀_Nw
                by_cases hU2 : ∃ U ⊆ Nw, U.card = 2 ∧ T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x) = ∅
                · obtain ⟨U, hUsub, hUc, hRT⟩ := hU2
                  let D : Finset V := insert w₀ U
                  have hw₀_not_U : w₀ ∉ U := fun h =>
                    G.loopless.irrefl w₀ ((G.mem_neighborFinset w₀ w₀).mp (Finset.mem_erase.mp (hUsub h)).2)
                  have hD_card : D.card = 3 := by dsimp only [D]; rw [Finset.card_insert_of_notMem hw₀_not_U, hUc]
                  have hD_conn : (G.induce (D : Set V)).Connected :=
                    connected_insert_star G w₀ U fun u hu => (G.mem_neighborFinset w₀ u).mp (Finset.mem_erase.mp (hUsub hu)).2
                  let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
                  have hR_sub : R ⊆ M := fun v hv => by
                    have hvno := (Finset.mem_filter.mp hv).2
                    by_cases hvz : v = z
                    · exact absurd (hvz ▸ hw₀z) (hvno w₀ (Finset.mem_insert_self _ _))
                    · by_cases hvW : v ∈ W
                      · obtain ⟨u, huU, huv⟩ := hW_hit2 U (hUsub.trans hNw_sub) (by omega) v hvW
                        exact absurd huv (hvno u (Finset.mem_insert_of_mem huU))
                      · by_cases hvSW : v ∈ S_W
                        · by_cases hvNw : v ∈ Nw
                          · exact absurd ((G.mem_neighborFinset w₀ v).mp (Finset.mem_erase.mp hvNw).2)
                              (hvno w₀ (Finset.mem_insert_self _ _))
                          · exact Finset.mem_sdiff.mpr ⟨hvSW, hvNw⟩
                        · have hvT : v ∈ T := Finset.mem_sdiff.mpr
                            ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩,
                              fun h => (Finset.mem_union.mp h).elim hvW hvSW⟩
                          have hmem : v ∈ T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x) :=
                            Finset.mem_filter.mpr ⟨hvT, fun w hw => hvno w (Finset.mem_insert_of_mem hw)⟩
                          rw [hRT] at hmem; exact absurd hmem (Finset.notMem_empty _)
                  have hR_le1 : R.card ≤ 1 := (Finset.card_le_card hR_sub).trans hM_le1
                  have habs := cds_absorption G hConn D ⟨w₀, Finset.mem_insert_self _ _⟩ hD_conn
                  have h12 : 12 ≤ Fintype.card V - D.card - R.card := by omega
                  exact (show (12 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h12).trans habs
                · have hT4 : T.card = 4 := by
                    by_contra hne
                    have hineq : T.card * Nat.choose 3 2 < 1 * Nat.choose Nw.card 2 := by
                      calc T.card * Nat.choose 3 2 ≤ 3 * Nat.choose 3 2 := Nat.mul_le_mul_right _ (by omega)
                        _ < 1 * Nat.choose 5 2 := by decide
                        _ = 1 * Nat.choose Nw.card 2 := by rw [hNw5]
                    obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nw T hT_miss3 hineq
                    exact hU2 ⟨U, hUsub, hUc, Finset.card_eq_zero.mp (by omega)⟩
                  have hW5_eq : W.card = 5 := by omega
                  -- Double-count misses over Nw.powersetCard 2
                  let P2 := Nw.powersetCard 2
                  let RT (U : Finset V) := T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)
                  have hsum_eq : ∑ U ∈ P2, (RT U).card =
                      ∑ x ∈ T, Nat.choose (Nw \ G.neighborFinset x).card 2 := by
                    have h1 : ∀ U ∈ P2, (RT U).card =
                        ∑ x ∈ T, if U ⊆ Nw \ G.neighborFinset x then 1 else 0 := fun U hU => by
                      have hUsub := (Finset.mem_powersetCard.mp hU).1
                      rw [Finset.card_filter]; refine Finset.sum_congr rfl fun x _ => ?_
                      have hiff : (∀ w ∈ U, ¬ G.Adj w x) ↔ U ⊆ Nw \ G.neighborFinset x :=
                        ⟨fun h w hw => Finset.mem_sdiff.mpr
                            ⟨hUsub hw, fun hwx => h w hw ((G.mem_neighborFinset x w).mp hwx).symm⟩,
                         fun h w hw hwx =>
                            (Finset.mem_sdiff.mp (h hw)).2 ((G.mem_neighborFinset x w).mpr hwx.symm)⟩
                      simp [hiff]
                    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
                    refine Finset.sum_congr rfl fun x _ => ?_
                    have h2 : (Nw \ G.neighborFinset x).powersetCard 2 =
                        P2.filter (fun U => U ⊆ Nw \ G.neighborFinset x) := by
                      ext U; simp only [P2, Finset.mem_powersetCard, Finset.mem_filter]
                      exact ⟨fun ⟨hs, hc⟩ => ⟨⟨hs.trans Finset.sdiff_subset, hc⟩, hs⟩,
                        fun ⟨⟨_, hc⟩, hs⟩ => ⟨hs, hc⟩⟩
                    rw [← Finset.card_powersetCard 2 (Nw \ G.neighborFinset x), h2, Finset.card_filter]
                  have hsum_ge10 : 10 ≤ ∑ x ∈ T, Nat.choose (Nw \ G.neighborFinset x).card 2 := by
                    have hP2_c : P2.card = 10 := by
                      dsimp only [P2]; rw [Finset.card_powersetCard, hNw5]; decide
                    have hge : P2.card ≤ ∑ U ∈ P2, (RT U).card :=
                      calc P2.card = ∑ _U ∈ P2, 1 := by simp
                        _ ≤ ∑ U ∈ P2, (RT U).card := Finset.sum_le_sum fun U hU => by
                          obtain ⟨hUsub, hUc⟩ := Finset.mem_powersetCard.mp hU
                          exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr
                            fun h => hU2 ⟨U, hUsub, hUc, h⟩)
                    omega
                  have hmiss_ge2 : ∀ x ∈ T, 2 ≤ (Nw \ G.neighborFinset x).card := fun x hx => by
                    by_contra hlt
                    have hx_le1 : Nat.choose (Nw \ G.neighborFinset x).card 2 = 0 := by
                      have : (Nw \ G.neighborFinset x).card ≤ 1 := by omega
                      rcases (show (Nw \ G.neighborFinset x).card = 0 ∨ (Nw \ G.neighborFinset x).card = 1 by omega) with h0 | h1
                      · rw [h0]; decide
                      · rw [h1]; decide
                    have hsum_le9 : ∑ y ∈ T, Nat.choose (Nw \ G.neighborFinset y).card 2 ≤ 9 := by
                      rw [← Finset.add_sum_erase T _ hx, hx_le1, zero_add]
                      have hsub : ∑ y ∈ T.erase x, Nat.choose (Nw \ G.neighborFinset y).card 2 ≤
                          ∑ _y ∈ T.erase x, Nat.choose 3 2 :=
                        Finset.sum_le_sum fun y hy => Nat.choose_le_choose 2 (hT_miss3 y (Finset.mem_of_mem_erase hy))
                      have hTe : (T.erase x).card = 3 := by rw [Finset.card_erase_of_mem hx, hT4]
                      simp [hTe] at hsub; omega
                    omega
                  let T3 := T.filter (fun x => (Nw \ G.neighborFinset x).card = 3)
                  have hT3_ge3 : 3 ≤ T3.card := by
                    have hT3_eq : T.filter (fun x => (Nw \ G.neighborFinset x).card = 3) = T3 := rfl
                    have hT3_not : T.filter (fun x => ¬ (Nw \ G.neighborFinset x).card = 3) = T \ T3 := by
                      ext x; simp only [T3, Finset.mem_filter, Finset.mem_sdiff]; tauto
                    have hsplit_sum : ∑ x ∈ T, Nat.choose (Nw \ G.neighborFinset x).card 2 =
                        ∑ x ∈ T3, Nat.choose (Nw \ G.neighborFinset x).card 2 +
                          ∑ x ∈ T \ T3, Nat.choose (Nw \ G.neighborFinset x).card 2 := by
                      rw [← Finset.sum_filter_add_sum_filter_not T (fun x => (Nw \ G.neighborFinset x).card = 3),
                        hT3_eq, hT3_not]
                    have h1 : ∑ x ∈ T3, Nat.choose (Nw \ G.neighborFinset x).card 2 = 3 * T3.card := by
                      have : ∑ x ∈ T3, Nat.choose (Nw \ G.neighborFinset x).card 2 = ∑ _x ∈ T3, 3 :=
                        Finset.sum_congr rfl fun x hx => by
                          rw [(Finset.mem_filter.mp hx).2]; decide
                      rw [this, Finset.sum_const, smul_eq_mul, mul_comm]
                    have h2 : ∑ x ∈ T \ T3, Nat.choose (Nw \ G.neighborFinset x).card 2 ≤ (T \ T3).card := by
                      have : ∑ x ∈ T \ T3, Nat.choose (Nw \ G.neighborFinset x).card 2 ≤ ∑ _x ∈ T \ T3, 1 :=
                        Finset.sum_le_sum fun x hx => by
                          have hxT := (Finset.mem_sdiff.mp hx).1
                          have hx3 : (Nw \ G.neighborFinset x).card ≠ 3 := fun heq =>
                            (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨hxT, heq⟩)
                          have hle2 : (Nw \ G.neighborFinset x).card ≤ 2 := by have := hT_miss3 x hxT; omega
                          exact (Nat.choose_le_choose 2 hle2).trans (by decide)
                      simpa using this
                    have h3 : (T \ T3).card = 4 - T3.card := by
                      have hsub : T3 ⊆ T := Finset.filter_subset _ _
                      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hT4]
                    omega
                  have hT3_inter2 : ∀ x ∈ T3, (Nw ∩ G.neighborFinset x).card = 2 := fun x hx => by
                    have h1 := (Finset.mem_filter.mp hx).2
                    have h2 : (Nw \ G.neighborFinset x).card + (Nw ∩ G.neighborFinset x).card = Nw.card := by
                      rw [Finset.card_sdiff, Finset.inter_comm]
                      have := Finset.card_le_card (Finset.inter_subset_left : Nw ∩ G.neighborFinset x ⊆ Nw)
                      omega
                    omega
                  by_cases hex_noz : ∃ t₀ ∈ T3, ¬ G.Adj t₀ z
                  · obtain ⟨t₀, ht₀T3, ht₀z⟩ := hex_noz
                    have ht₀T : t₀ ∈ T := (Finset.mem_filter.mp ht₀T3).1
                    have ht₀z_ne : t₀ ≠ z := (Finset.mem_erase.mp (Finset.mem_sdiff.mp ht₀T).1).1
                    have hsub_t0 : G.neighborFinset t₀ ⊆
                        (Nw ∩ G.neighborFinset t₀) ∪ (G.neighborFinset t₀ ∩ T.erase t₀) ∪
                          ({m₀} ∩ G.neighborFinset t₀) := fun v hv => by
                      have htv := (G.mem_neighborFinset t₀ v).mp hv
                      have hvz : v ≠ z := fun h => ht₀z (h ▸ htv)
                      by_cases hvNw : v ∈ Nw
                      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvNw, hv⟩))
                      · by_cases hvSW : v ∈ S_W
                        · have hvm0 : v = m₀ := by
                            have hvM : v ∈ M := Finset.mem_sdiff.mpr ⟨hvSW, hvNw⟩
                            rw [hm₀_eq, Finset.mem_singleton] at hvM; exact hvM
                          exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_singleton.mpr hvm0, hv⟩)
                        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr
                            ⟨hv, Finset.mem_erase.mpr ⟨G.ne_of_adj htv.symm, Finset.mem_sdiff.mpr
                              ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩, fun hm =>
                                (Finset.mem_union.mp hm).elim (fun hW => hT_no_W t₀ ht₀T v hW htv) hvSW⟩⟩⟩))
                    have hdt0 := hrest t₀ ht₀z_ne
                    rw [← G.card_neighborFinset_eq_degree] at hdt0
                    have hcu := (Finset.card_le_card hsub_t0).trans ((Finset.card_union_le _ _).trans
                      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
                    have hcNw : (Nw ∩ G.neighborFinset t₀).card = 2 := hT3_inter2 t₀ ht₀T3
                    have hTer : (T.erase t₀).card = 3 := by rw [Finset.card_erase_of_mem ht₀T, hT4]
                    have hNTer : (G.neighborFinset t₀ ∩ T.erase t₀).card ≤ 3 :=
                      (Finset.card_le_card Finset.inter_subset_right).trans (by omega)
                    have hm0_le1 : ({m₀} ∩ G.neighborFinset t₀).card ≤ 1 :=
                      (Finset.card_le_card Finset.inter_subset_left).trans (by simp)
                    have ht₀m₀ : G.Adj t₀ m₀ := by
                      have hpos : 1 ≤ ({m₀} ∩ G.neighborFinset t₀).card := by omega
                      obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
                      exact (Finset.mem_singleton.mp (Finset.mem_inter.mp hu).1) ▸
                        (G.mem_neighborFinset t₀ u).mp (Finset.mem_inter.mp hu).2
                    have ht₀_dom_T : ∀ y ∈ T, y ≠ t₀ → G.Adj t₀ y := fun y hyT hyt => by
                      have heq : G.neighborFinset t₀ ∩ T.erase t₀ = T.erase t₀ :=
                        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
                      have hy_in : y ∈ G.neighborFinset t₀ ∩ T.erase t₀ :=
                        heq.symm ▸ Finset.mem_erase.mpr ⟨hyt, hyT⟩
                      exact (G.mem_neighborFinset t₀ y).mp (Finset.mem_inter.mp hy_in).1
                    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (Nw ∩ G.neighborFinset t₀).card)
                    have huNw : u ∈ Nw := (Finset.mem_inter.mp hu).1
                    have ht₀u : G.Adj t₀ u := (G.mem_neighborFinset t₀ u).mp (Finset.mem_inter.mp hu).2
                    have hw₀u : G.Adj w₀ u := (G.mem_neighborFinset w₀ u).mp (Finset.mem_erase.mp huNw).2
                    let D : Finset V := insert m₀ (insert t₀ {u, w₀})
                    have hD_card : D.card ≤ 4 := by
                      calc D.card ≤ (insert t₀ ({u, w₀} : Finset V)).card + 1 := Finset.card_insert_le _ _
                        _ ≤ ({u, w₀} : Finset V).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
                        _ ≤ 4 := by have := Finset.card_insert_le u ({w₀} : Finset V); simp at this; omega
                    have hD_conn : (G.induce (D : Set V)).Connected :=
                      connected_insert_of_adj G (insert t₀ {u, w₀})
                        (connected_insert_of_adj G {u, w₀}
                          (connected_insert_star G u {w₀} fun v hv => by rw [Finset.mem_singleton.mp hv]; exact hw₀u.symm)
                          t₀ u (Finset.mem_insert_self _ _) ht₀u.symm)
                        m₀ t₀ (Finset.mem_insert_self _ _) ht₀m₀
                    let R := (Finset.univ \ D).filter (fun v => ∀ w ∈ D, ¬ G.Adj w v)
                    have hR_empty : R = ∅ := by
                      rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
                      have hvnotD : v ∉ D := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
                      have hvno : ∀ w ∈ D, ¬ G.Adj w v := (Finset.mem_filter.mp hv).2
                      have hm₀D : m₀ ∈ D := Finset.mem_insert_self _ _
                      have ht₀D : t₀ ∈ D := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
                      have huD : u ∈ D := by simp [D]
                      have hw₀D : w₀ ∈ D := by simp [D]
                      by_cases hvz : v = z
                      · exact hvno w₀ hw₀D (hvz ▸ hw₀z)
                      · by_cases hvW : v ∈ W
                        · have hum₀ : u ≠ m₀ := fun h => (Finset.mem_sdiff.mp hm₀M).2 (h ▸ huNw)
                          obtain ⟨q, hqU, hqv⟩ := hW_hit2 {u, m₀}
                            (Finset.insert_subset (hNw_sub huNw) (Finset.singleton_subset_iff.mpr hm₀SW))
                            (by rw [Finset.card_pair hum₀]) v hvW
                          rcases Finset.mem_insert.mp hqU with hqu | hqm
                          · rw [hqu] at hqv; exact hvno u huD hqv
                          · rw [Finset.mem_singleton.mp hqm] at hqv; exact hvno m₀ hm₀D hqv
                        · by_cases hvSW : v ∈ S_W
                          · by_cases hvNw : v ∈ Nw
                            · exact hvno w₀ hw₀D ((G.mem_neighborFinset w₀ v).mp (Finset.mem_erase.mp hvNw).2)
                            · have hvm₀ : v = m₀ := by
                                have hvM : v ∈ M := Finset.mem_sdiff.mpr ⟨hvSW, hvNw⟩
                                rw [hm₀_eq, Finset.mem_singleton] at hvM; exact hvM
                              exact hvnotD (hvm₀ ▸ hm₀D)
                          · have hvT : v ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩,
                              fun h => (Finset.mem_union.mp h).elim hvW hvSW⟩
                            have hvt0 : v ≠ t₀ := fun h => hvnotD (h ▸ ht₀D)
                            exact hvno t₀ ht₀D (ht₀_dom_T v hvT hvt0)
                    have habs := cds_absorption G hConn D ⟨m₀, Finset.mem_insert_self _ _⟩ hD_conn
                    have hR0 : R.card = 0 := by rw [hR_empty, Finset.card_empty]
                    have h12 : 12 ≤ Fintype.card V - D.card - R.card := by omega
                    exact (show (12 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h12).trans habs
                  · push Not at hex_noz
                    have hex_t0 : ∃ t₀ ∈ T3, G.Adj m₀ z ∨ G.Adj m₀ t₀ := by
                      by_cases hm₀_adjz : G.Adj m₀ z
                      · obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp (by omega : 0 < T3.card)
                        exact ⟨t₀, ht₀, Or.inl hm₀_adjz⟩
                      · have hsub_m0 : G.neighborFinset m₀ ⊆
                            (W.erase w₀) ∪ (G.neighborFinset m₀ ∩ T) := fun v hv => by
                          have hmv := (G.mem_neighborFinset m₀ v).mp hv
                          have hvz : v ≠ z := fun h => hm₀_adjz (h ▸ hmv)
                          by_cases hvW : v ∈ W
                          · have hvw0 : v ≠ w₀ := fun h =>
                              (Finset.mem_sdiff.mp hm₀M).2 (Finset.mem_erase.mpr
                                ⟨hm₀z, (G.mem_neighborFinset w₀ m₀).mpr (h ▸ hmv.symm)⟩)
                            exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hvw0, hvW⟩)
                          · by_cases hvSW : v ∈ S_W
                            · by_cases hvNw : v ∈ Nw
                              · exact absurd hmv (hm₀_Nw v hvNw)
                              · have hvm₀ : v = m₀ := by
                                  have hvM : v ∈ M := Finset.mem_sdiff.mpr ⟨hvSW, hvNw⟩
                                  rw [hm₀_eq, Finset.mem_singleton] at hvM; exact hvM
                                exact absurd hvm₀ (G.ne_of_adj hmv.symm)
                            · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hv,
                                Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩,
                                  fun h => (Finset.mem_union.mp h).elim hvW hvSW⟩⟩)
                        have hdm0 := hrest m₀ hm₀z
                        rw [← G.card_neighborFinset_eq_degree] at hdm0
                        have hcu := (Finset.card_le_card hsub_m0).trans (Finset.card_union_le _ _)
                        have hWe : (W.erase w₀).card = 4 := by rw [Finset.card_erase_of_mem hw₀W, hW5_eq]
                        have hm0T_ge2 : 2 ≤ (G.neighborFinset m₀ ∩ T).card := by omega
                        have hinter_pos : 0 < ((G.neighborFinset m₀ ∩ T) ∩ T3).card := by
                          have hsub_T : (G.neighborFinset m₀ ∩ T) ∪ T3 ⊆ T :=
                            Finset.union_subset Finset.inter_subset_right (Finset.filter_subset _ _)
                          have hle := Finset.card_le_card hsub_T
                          have hcu2 := Finset.card_union_add_card_inter (G.neighborFinset m₀ ∩ T) T3
                          omega
                        obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp hinter_pos
                        have ht₀T3 := (Finset.mem_inter.mp ht₀).2
                        have hm₀t₀ := (G.mem_neighborFinset m₀ t₀).mp (Finset.mem_inter.mp (Finset.mem_inter.mp ht₀).1).1
                        exact ⟨t₀, ht₀T3, Or.inr hm₀t₀⟩
                    obtain ⟨t₀, ht₀T3, hm₀_conn⟩ := hex_t0
                    have ht₀T : t₀ ∈ T := (Finset.mem_filter.mp ht₀T3).1
                    have ht₀z : G.Adj t₀ z := hex_noz t₀ ht₀T3
                    let D0 : Finset V := insert t₀ ({z, w₀} : Finset V)
                    let D : Finset V := insert m₀ D0
                    have hD_card : D.card ≤ 4 := by
                      calc D.card ≤ D0.card + 1 := Finset.card_insert_le _ _
                        _ ≤ ({z, w₀} : Finset V).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
                        _ ≤ 4 := by have := Finset.card_insert_le z ({w₀} : Finset V); simp at this; omega
                    have hD0_conn : (G.induce (D0 : Set V)).Connected :=
                      connected_insert_of_adj G ({z, w₀} : Finset V)
                        (connected_insert_star G z {w₀} fun v hv => by rw [Finset.mem_singleton.mp hv]; exact hw₀z.symm)
                        t₀ z (Finset.mem_insert_self _ _) ht₀z.symm
                    have hD_conn : (G.induce (D : Set V)).Connected := by
                      rcases hm₀_conn with hm₀z' | hm₀t₀
                      · exact connected_insert_of_adj G D0 hD0_conn
                          m₀ z (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hm₀z'.symm
                      · exact connected_insert_of_adj G D0 hD0_conn
                          m₀ t₀ (Finset.mem_insert_self _ _) hm₀t₀.symm
                    let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
                    have hR_empty : R = ∅ := by
                      rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
                      have hvnotD : v ∉ D := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
                      have hvno : ∀ u ∈ D, ¬ G.Adj u v := (Finset.mem_filter.mp hv).2
                      have hm₀D : m₀ ∈ D := Finset.mem_insert_self _ _
                      have ht₀D : t₀ ∈ D := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
                      have hzD : z ∈ D := by simp [D, D0]
                      have hw₀D : w₀ ∈ D := by simp [D, D0]
                      have hvz : v ≠ z := fun h => hvnotD (h ▸ hzD)
                      have hvt₀ : v ≠ t₀ := fun h => hvnotD (h ▸ ht₀D)
                      have hvT : v ∈ T := by
                        by_cases hvW : v ∈ W
                        · exact absurd (hBranchI v hvW).symm (hvno z hzD)
                        · by_cases hvSW : v ∈ S_W
                          · by_cases hvNw : v ∈ Nw
                            · exact absurd ((G.mem_neighborFinset w₀ v).mp (Finset.mem_erase.mp hvNw).2)
                                (hvno w₀ hw₀D)
                            · have hvm₀ : v = m₀ := by
                                have hvM : v ∈ M := Finset.mem_sdiff.mpr ⟨hvSW, hvNw⟩
                                rw [hm₀_eq, Finset.mem_singleton] at hvM; exact hvM
                              exact absurd hvm₀ (fun h => hvnotD (h ▸ hm₀D))
                          · exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩,
                              fun h => (Finset.mem_union.mp h).elim hvW hvSW⟩
                      have hsub_v : G.neighborFinset v ⊆
                          (Nw ∩ G.neighborFinset v) ∪ ((T.erase v).erase t₀) := fun y hy => by
                        have hvy := (G.mem_neighborFinset v y).mp hy
                        have hyz : y ≠ z := fun h => hvno z hzD (h ▸ hvy.symm)
                        have hyt0 : y ≠ t₀ := fun h => hvno t₀ ht₀D (h ▸ hvy.symm)
                        have hym0 : y ≠ m₀ := fun h => hvno m₀ hm₀D (h ▸ hvy.symm)
                        by_cases hyNw : y ∈ Nw
                        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hyNw, hy⟩)
                        · by_cases hySW : y ∈ S_W
                          · have hym0' : y = m₀ := by
                              have hyM : y ∈ M := Finset.mem_sdiff.mpr ⟨hySW, hyNw⟩
                              rw [hm₀_eq, Finset.mem_singleton] at hyM; exact hyM
                            exact absurd hym0' hym0
                          · have hyT : y ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hyz, Finset.mem_univ y⟩,
                              fun h => (Finset.mem_union.mp h).elim (fun hW => hT_no_W v hvT y hW hvy) hySW⟩
                            exact Finset.mem_union_right _ (Finset.mem_erase.mpr
                              ⟨hyt0, Finset.mem_erase.mpr ⟨G.ne_of_adj hvy.symm, hyT⟩⟩)
                      have hdv := hrest v hvz
                      rw [← G.card_neighborFinset_eq_degree] at hdv
                      have hcu := (Finset.card_le_card hsub_v).trans (Finset.card_union_le _ _)
                      have ht0_mem : t₀ ∈ T.erase v := Finset.mem_erase.mpr ⟨hvt₀.symm, ht₀T⟩
                      have hTe_card : ((T.erase v).erase t₀).card = 2 := by
                        rw [Finset.card_erase_of_mem ht0_mem, Finset.card_erase_of_mem hvT, hT4]
                      have hsplit_v : (Nw \ G.neighborFinset v).card + (Nw ∩ G.neighborFinset v).card = Nw.card := by
                        rw [Finset.card_sdiff, Finset.inter_comm]
                        have := Finset.card_le_card (Finset.inter_subset_left : Nw ∩ G.neighborFinset v ⊆ Nw)
                        omega
                      have hge2 := hmiss_ge2 v hvT
                      omega
                    have habs := cds_absorption G hConn D ⟨m₀, Finset.mem_insert_self _ _⟩ hD_conn
                    have hR0 : R.card = 0 := by rw [hR_empty, Finset.card_empty]
                    have h12 : 12 ≤ Fintype.card V - D.card - R.card := by omega
                    exact (show (12 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h12).trans habs
  linarith

end WOWII190
