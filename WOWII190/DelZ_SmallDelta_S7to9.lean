import WOWII190.DelZ_Window
import WOWII190.DelZ_SmallDelta
import WOWII190.DelZ_OneTough_Part1

/-!
# `DelZ_SmallDelta_S7to9.lean` — Unconditional `2s + 1 ≤ n ≤ 2s + 4` closure for `8 ≤ s` (and `7 ≤ s` engines)

Closes `2s + 1 ≤ n ≤ 2s + 4` (`Δ ∈ {1, 2, 3, 4}`) for `δ(G) < s` (`∀ v ≠ z, s ≤ deg(v)`, `deg(z) < s`,
`Ls(G) < 2s`, `G` connected):

1. `delZ_close_2s1_to_2s4_s7`: lowers `DelZ_Window.delZ_close_2s1_to_2s4` (1-tough `G - z`) from `10 ≤ s`
   down to **`7 ≤ s`**. In `Δ = 4`, Subcase 1 Case B already holds for `6 ≤ s` (`12 < C(7, 2) = 21`).
   In Subcase 2 (`W = N(z)`):
   - When `M = ∅`: if some `x ∈ T` dominates `T.erase x`, `D = {x, z, b₁, u₀}` has `|D| ≤ 4, R = ∅`;
     otherwise every `x ∈ T` misses `≤ 2` of `Nb1`, so `∑ |RT u| ≤ 10 < 2 * (s - 1)` for `7 ≤ s`.
   - When `M = {m₀}`: if some `x ∈ T` has `G.Adj x m₀` and `|N(x) ∩ (T ∪ M)| = 3`, then `x` misses a unique
     `y ∈ T`, and picking `u₀ ∈ N(x) ∩ N(y) ∩ Nb1` gives `D = {x, z, b₁, u₀}` with `|D| ≤ 4, R = ∅`.
     Otherwise `∑ |RT u| ≤ 8 - k` where `k = |N(m₀) ∩ T|`. If `∀ u ∈ Nb1, 1 ≤ |RT u|` and no `u ∈ U₁`
     is adjacent to `m₀`, counting `deg(m₀) ≤ (s - 2) + (9 - s - k) + k = 7` immediately contradicts
     `8 ≤ s`, while at `s = 7` equality forces `W.erase b₁ ⊆ N(m₀)`, every `x ∈ T \ N(m₀)` dominates
     `T.erase x`, and picking `b₂ ∈ W.erase b₁` with `x ∈ T \ N(m₀)` adjacent to the unique `m₁ ∈ S_W \ N(b₂)`
     gives `D = {x, z, b₂, u₀}` with `|D| ≤ 4, R = ∅`.

2. `delZ_smallDelta_a0_s7`: lowers `a = 0` (`|S| = s - 1`) from `10 ≤ s` down to **`7 ≤ s`** via the uniform
   tight miss bound `(S.filter (¬ G.Adj · v)).card ≤ Δ - 1` for all `v ∈ R` when `Δ ∈ {2, 3, 4}`:
   - If `I2.card = 1`, then `W1 = N(z)` so `¬ G.Adj z v` for `v ∈ R`, giving `|N(v) ∩ S| ≥ s - Δ`.
   - If `2 ≤ I2.card`, then every `i ∈ I2` has `(fib i).card ≤ Δ`, so `|N(v) ∩ S| ≥ s - Δ`.
   With `r = Δ - 1`, `Δ = 2` (`4 < s - 1`), `Δ = 3` (`12 < (s-1)(s-2)`), and `Δ = 4`
   (`48 < 2*(s-1)(s-2)`) all close cleanly for **`7 ≤ s`**.

3. `delZ_smallDelta_k_mid_absurd_s7`: lowers `2 ≤ |S| ≤ s - 2` absurdity to **`7 ≤ s`** using `G.degree z < s`
   at the two tight `s = 7, Δ = 4` points (`k = 2` and `k = 5`).

4. `delZ_close_2s1_to_2s4_uncond_s8` and `delZ_close_2s1_to_2s4_uncond_s89`: unconditional closure of
   `2s + 1 ≤ n ≤ 2s + 4` for **`8 ≤ s`** (in particular `s ∈ {8, 9}`), combining `delZ_close_2s1_to_2s4_s7`,
   `delZ_smallDelta_a0_s7`, and the existing `8 ≤ s` engines (`k1`, `k_mid`, `a1`, `a2`).
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **1-Tough `G - z` Closure of `2s + 1 ≤ n ≤ 2s + 4` for `7 ≤ s` (0 sorry)**:
Lowers `DelZ_Window.delZ_close_2s1_to_2s4` from `10 ≤ s` down to `7 ≤ s`. -/
theorem delZ_close_2s1_to_2s4_s7 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s : ℕ} (hs : 7 ≤ s)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hdz : G.degree z < s)
    (hn_lo : 2 * s + 1 ≤ Fintype.card V)
    (hn_hi : Fintype.card V ≤ 2 * s + 4)
    (htough : IsOneTough (G.induce {v : V | v ≠ z}))
    (hLs : Ls G < 2 * (s : ℝ)) :
    IsTraceable G := by
  by_contra hnotT
  set Δ := Fintype.card V - 2 * s
  have hΔ1 : 1 ≤ Δ := by omega
  have hΔ4 : Δ ≤ 4 := by omega
  have hn_eq : Fintype.card V = 2 * s + Δ := by omega
  obtain ⟨W, S_W, hWne, hdisj, hzW, hzSW, hW_nbr, hW_card, hSW_hi⟩ :=
    delZ_hoa_window_extract G hConn z (by omega) hΔ1 (by omega) hrest hn_eq htough hnotT
  by_cases hΔ3 : Δ ≤ 3
  · -- Δ ∈ {1, 2, 3}: |W| ≥ s, |S_W| ≤ s - 1 ⇒ direct contradiction to `IsOneTough (G - z)`!
    let V' := ({v : V | v ≠ z} : Set V)
    let S' : Finset V' := Finset.univ.filter (fun v : V' => v.1 ∈ S_W)
    have hS'_card : S'.card = S_W.card := by
      have himg : S'.image Subtype.val = S_W := by
        ext x; simp only [S', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨a, ha, hax⟩ => hax ▸ ha, fun hx => ⟨⟨x, fun h => hzSW (h ▸ hx)⟩, hx, rfl⟩⟩
      rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
    have hS'_ne : S'.Nonempty := by
      obtain ⟨w₀, hw₀⟩ := hWne
      have h1 : (G.neighborFinset w₀).erase z ⊆ S_W := hW_nbr w₀ hw₀
      have h2 : s - 1 ≤ ((G.neighborFinset w₀).erase z).card := by
        have := hrest w₀ (fun h => hzW (h ▸ hw₀))
        rw [← G.card_neighborFinset_eq_degree] at this
        by_cases hz : z ∈ G.neighborFinset w₀
        · have := Finset.card_erase_of_mem hz; omega
        · rw [Finset.erase_eq_of_notMem hz]; omega
      have : 0 < S_W.card := lt_of_lt_of_le (by omega) (Finset.card_le_card h1)
      exact Finset.card_pos.mp (by omega)
    let W' : Finset V' := Finset.univ.filter (fun v : V' => v.1 ∈ W)
    have hW'_card : W'.card = W.card := by
      have himg : W'.image Subtype.val = W := by
        ext x; simp only [W', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨a, ha, hax⟩ => hax ▸ ha, fun hx => ⟨⟨x, fun h => hzW (h ▸ hx)⟩, hx, rfl⟩⟩
      rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
    have hle_W : S'.card + 1 ≤ W'.card := by omega
    obtain ⟨W0, hW0_sub, hW0_card⟩ := Finset.exists_subset_card_eq hle_W
    let e : W0 ≃ Fin (S'.card + 1) := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hW0_card])
    let f : {w : V' // w ∉ S'} → Fin (S'.card + 1) := fun w =>
      if hw : w.1 ∈ W0 then e ⟨w.1, hw⟩ else ⟨0, Nat.zero_lt_succ _⟩
    have hf_surj : Function.Surjective f := by
      intro i
      let x := e.symm i
      have hxW : x.1.1 ∈ W := (Finset.mem_filter.mp (hW0_sub x.2)).2
      have hx_notS' : x.1 ∉ S' := fun h => Finset.disjoint_left.mp hdisj hxW (Finset.mem_filter.mp h).2
      refine ⟨⟨x.1, hx_notS'⟩, ?_⟩
      dsimp only [f]; rw [dif_pos x.2]; exact e.apply_symm_apply i
    obtain ⟨u, v, huv, hne⟩ := htough S' hS'_ne f hf_surj
    have hu_not : u.1 ∉ W0 := by
      intro huW0
      have hvSW : v.1.1 ∈ S_W := hW_nbr u.1.1 (Finset.mem_filter.mp (hW0_sub huW0)).2
        (Finset.mem_erase.mpr ⟨v.1.2, (G.mem_neighborFinset u.1.1 v.1.1).mpr huv⟩)
      exact v.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvSW⟩)
    have hv_not : v.1 ∉ W0 := by
      intro hvW0
      have huSW : u.1.1 ∈ S_W := hW_nbr v.1.1 (Finset.mem_filter.mp (hW0_sub hvW0)).2
        (Finset.mem_erase.mpr ⟨u.1.2, (G.mem_neighborFinset v.1.1 u.1.1).mpr huv.symm⟩)
      exact u.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huSW⟩)
    apply hne
    dsimp only [f]; rw [dif_neg hu_not, dif_neg hv_not]
  · -- Δ = 4 (n = 2s + 4): |W| ≥ s - 1, |S_W| ≤ s
    have hΔeq4 : Δ = 4 := by omega
    have hW_ge : s - 1 ≤ W.card := by omega
    have hSW_le : S_W.card ≤ s := by omega
    let T := (Finset.univ.erase z) \ (W ∪ S_W)
    have hz_not_WSW : z ∉ W ∪ S_W := fun h => (Finset.mem_union.mp h).elim hzW hzSW
    have hWSW_sub : W ∪ S_W ⊆ Finset.univ.erase z := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hz_not_WSW (h ▸ hx), Finset.mem_univ x⟩
    have hT_card : T.card = 2 * s + 3 - W.card - S_W.card := by
      dsimp [T]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hWSW_sub,
          Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ,
          Finset.card_union_of_disjoint hdisj]; omega
    have hT_no_W : ∀ x ∈ T, ∀ w ∈ W, ¬ G.Adj x w := by
      intro x hxT w hwW hxw
      have hxz : x ≠ z := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hxT).1).1
      have hxSW : x ∈ S_W := hW_nbr w hwW (Finset.mem_erase.mpr ⟨hxz, (G.mem_neighborFinset w x).mpr hxw.symm⟩)
      exact (Finset.mem_sdiff.mp hxT).2 (Finset.mem_union_right _ hxSW)
    have hLs2 : (2 * s : ℝ) ≤ Ls G := by
      by_cases hnotAllZ : ∃ b₁ ∈ W, ¬ G.Adj b₁ z
      · -- Subcase 1: ∃ b₁ ∈ W \ N_G(z) ⇒ N_G(b₁) = S_W, |S_W| = s, |T| ≤ 4
        obtain ⟨b₁, hb₁W, hb₁_notz⟩ := hnotAllZ
        have hb₁_sub : G.neighborFinset b₁ ⊆ S_W := by
          intro u hu
          have huz : u ≠ z := fun h => hb₁_notz (h ▸ (G.mem_neighborFinset b₁ u).mp hu)
          exact hW_nbr b₁ hb₁W (Finset.mem_erase.mpr ⟨huz, hu⟩)
        have hb₁_deg : s ≤ (G.neighborFinset b₁).card := by
          rw [G.card_neighborFinset_eq_degree]; exact hrest b₁ (fun h => hzW (h ▸ hb₁W))
        have hSW_eq : S_W.card = s := by have := Finset.card_le_card hb₁_sub; omega
        have hNb1_eq : G.neighborFinset b₁ = S_W :=
          Finset.eq_of_subset_of_card_le hb₁_sub (by omega)
        have hT_le4 : T.card ≤ 4 := by omega
        have hW_hit2 : ∀ U : Finset V, U ⊆ S_W → 2 ≤ U.card → ∀ w ∈ W, ∃ u ∈ U, G.Adj u w := by
          intro U hUsub hU2 w hwW
          by_contra hno; push Not at hno
          have hsub : (G.neighborFinset w).erase z ⊆ S_W \ U := fun u hu =>
            Finset.mem_sdiff.mpr ⟨hW_nbr w hwW hu, fun huU => hno u huU ((G.mem_neighborFinset w u).mp (Finset.mem_erase.mp hu).2).symm⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hUsub] at hle
          have hdw := hrest w (fun h => hzW (h ▸ hwW))
          rw [← G.card_neighborFinset_eq_degree] at hdw
          have her : s - 1 ≤ ((G.neighborFinset w).erase z).card := by
            by_cases hz : z ∈ G.neighborFinset w
            · have := Finset.card_erase_of_mem hz; omega
            · rw [Finset.erase_eq_of_notMem hz]; omega
          omega
        by_cases hCaseA : ∃ x ∈ T, 4 ≤ (S_W \ G.neighborFinset x).card
        · -- Case A: x misses ≥ 4 of S_W ⇒ x dominates ALL of T AND z
          obtain ⟨x, hxT, hxmiss⟩ := hCaseA
          have hxz : x ≠ z := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hxT).1).1
          have hsub_x : G.neighborFinset x ⊆
              (G.neighborFinset x ∩ S_W) ∪ (T.erase x) ∪ ({z} ∩ G.neighborFinset x) := by
            intro u hu
            have hxu := (G.mem_neighborFinset x u).mp hu
            by_cases huz : u = z
            · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_singleton.mpr huz, hu⟩)
            · apply Finset.mem_union_left
              by_cases huSW : u ∈ S_W
              · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu, huSW⟩)
              · refine Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨G.ne_of_adj hxu.symm, ?_⟩)
                refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨huz, Finset.mem_univ u⟩, fun hm => ?_⟩
                rcases Finset.mem_union.mp hm with huW | huSW'
                · exact hT_no_W x hxT u huW hxu
                · exact huSW huSW'
          have hx_inter_le : (G.neighborFinset x ∩ S_W).card ≤ s - 4 := by
            have h1 : (S_W \ G.neighborFinset x).card = S_W.card - (G.neighborFinset x ∩ S_W).card := by
              rw [Finset.card_sdiff]
            omega
          have hTer_le3 : (T.erase x).card ≤ 3 := by rw [Finset.card_erase_of_mem hxT]; omega
          have hz_le1 : ({z} ∩ G.neighborFinset x).card ≤ 1 :=
            (Finset.card_le_card Finset.inter_subset_left).trans (by simp)
          have hdx := hrest x hxz
          rw [← G.card_neighborFinset_eq_degree] at hdx
          have hcu := (Finset.card_le_card hsub_x).trans ((Finset.card_union_le _ _).trans
            (Nat.add_le_add_right (Finset.card_union_le _ _) _))
          have hxz_adj : G.Adj x z := by
            have hpos : 1 ≤ ({z} ∩ G.neighborFinset x).card := by omega
            obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
            have huz := Finset.mem_singleton.mp (Finset.mem_inter.mp hu).1
            exact huz ▸ (G.mem_neighborFinset x u).mp (Finset.mem_inter.mp hu).2
          have hx_dom_T : ∀ y ∈ T, y ≠ x → G.Adj x y := by
            intro y hyT hyx
            have hTsub_eq : (G.neighborFinset x ∩ T.erase x).card = (T.erase x).card := by
              have hsub_x2 : G.neighborFinset x ⊆
                  (G.neighborFinset x ∩ S_W) ∪ (G.neighborFinset x ∩ T.erase x) ∪ ({z} ∩ G.neighborFinset x) := by
                intro u hu
                rcases Finset.mem_union.mp (hsub_x hu) with h1 | h2
                · rcases Finset.mem_union.mp h1 with ha | hb
                  · exact Finset.mem_union_left _ (Finset.mem_union_left _ ha)
                  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hu, hb⟩))
                · exact Finset.mem_union_right _ h2
              have hcu2 := (Finset.card_le_card hsub_x2).trans ((Finset.card_union_le _ _).trans
                (Nat.add_le_add_right (Finset.card_union_le _ _) _))
              have hle3 : (G.neighborFinset x ∩ T.erase x).card ≤ (T.erase x).card :=
                Finset.card_le_card Finset.inter_subset_right
              omega
            have heq : G.neighborFinset x ∩ T.erase x = T.erase x :=
              Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
            have hy_in : y ∈ G.neighborFinset x ∩ T.erase x :=
              heq.symm ▸ Finset.mem_erase.mpr ⟨hyx, hyT⟩
            exact (G.mem_neighborFinset x y).mp (Finset.mem_inter.mp hy_in).1
          have hx_SW_pos : 0 < (G.neighborFinset x ∩ S_W).card := by omega
          obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hx_SW_pos
          have hu₀SW : u₀ ∈ S_W := (Finset.mem_inter.mp hu₀).2
          have hxu₀ : G.Adj x u₀ := (G.mem_neighborFinset x u₀).mp (Finset.mem_inter.mp hu₀).1
          obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hu₀SW]; omega : 0 < (S_W.erase u₀).card)
          have hu₁ne : u₁ ≠ u₀ := (Finset.mem_erase.mp hu₁).1
          have hu₁SW : u₁ ∈ S_W := (Finset.mem_erase.mp hu₁).2
          let D : Finset V := insert x (insert b₁ {u₀, u₁})
          have hD_card : D.card ≤ 4 := by
            calc D.card ≤ (insert b₁ ({u₀, u₁} : Finset V)).card + 1 := Finset.card_insert_le _ _
              _ ≤ ({u₀, u₁} : Finset V).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
              _ ≤ 4 := by have := Finset.card_pair hu₁ne.symm; omega
          have hD_conn : (G.induce (D : Set V)).Connected :=
            connected_insert_of_adj G (insert b₁ {u₀, u₁})
              (connected_insert_star G b₁ {u₀, u₁} fun u hu => by
                rcases Finset.mem_insert.mp hu with hu0 | hu'
                · rw [hu0]; exact (G.mem_neighborFinset b₁ u₀).mp (hNb1_eq.symm ▸ hu₀SW)
                · rw [Finset.mem_singleton.mp hu']; exact (G.mem_neighborFinset b₁ u₁).mp (hNb1_eq.symm ▸ hu₁SW))
              x u₀ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hxu₀.symm
          let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
          have hR_empty : R = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
            have hvnotD : v ∉ D := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
            have hvno : ∀ u ∈ D, ¬ G.Adj u v := (Finset.mem_filter.mp hv).2
            by_cases hvz : v = z
            · exact hvno x (Finset.mem_insert_self _ _) (hvz ▸ hxz_adj)
            · by_cases hvW : v ∈ W
              · obtain ⟨u, huU, huv⟩ := hW_hit2 {u₀, u₁}
                  (Finset.insert_subset hu₀SW (Finset.singleton_subset_iff.mpr hu₁SW))
                  (by rw [Finset.card_pair hu₁ne.symm]) v hvW
                exact hvno u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huU)) huv
              · by_cases hvSW : v ∈ S_W
                · exact hvno b₁ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
                    ((G.mem_neighborFinset b₁ v).mp (hNb1_eq.symm ▸ hvSW))
                · have hvT : v ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩,
                    fun h => (Finset.mem_union.mp h).elim hvW hvSW⟩
                  have hvx : v ≠ x := fun h => hvnotD (h ▸ Finset.mem_insert_self _ _)
                  exact hvno x (Finset.mem_insert_self _ _) (hx_dom_T v hvT hvx)
          have habs := cds_absorption G hConn D ⟨x, Finset.mem_insert_self _ _⟩ hD_conn
          have hR0 : R.card = 0 := by rw [hR_empty, Finset.card_empty]
          have h2s_le : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
          exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s_le).trans habs
        · -- Case B: ∀ x ∈ T, |S_W \ N(x)| ≤ 3 ⇒ 4 * C(3,2) = 12 < 21 ≤ C(s,2) for 7 ≤ s!
          push Not at hCaseA
          let P2 := S_W.powersetCard 2
          let RT (U : Finset V) := T.filter (fun x => ∀ u ∈ U, ¬ G.Adj u x)
          have hsum_eq : ∑ U ∈ P2, (RT U).card =
              ∑ x ∈ T, ((S_W \ G.neighborFinset x).powersetCard 2).card := by
            have h1 : ∀ U ∈ P2, (RT U).card = ∑ x ∈ T, if U ⊆ S_W \ G.neighborFinset x then 1 else 0 := by
              intro U hU
              have hUsub := (Finset.mem_powersetCard.mp hU).1
              rw [Finset.card_filter]; refine Finset.sum_congr rfl fun x _ => ?_
              have hiff : (∀ u ∈ U, ¬ G.Adj u x) ↔ U ⊆ S_W \ G.neighborFinset x :=
                ⟨fun h u hu => Finset.mem_sdiff.mpr ⟨hUsub hu, fun hux => h u hu ((G.mem_neighborFinset x u).mp hux).symm⟩,
                 fun h u hu hux => (Finset.mem_sdiff.mp (h hu)).2 ((G.mem_neighborFinset x u).mpr hux.symm)⟩
              simp [hiff]
            rw [Finset.sum_congr rfl h1, Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            have h2 : (S_W \ G.neighborFinset x).powersetCard 2 =
                P2.filter (fun U => U ⊆ S_W \ G.neighborFinset x) := by
              ext U; simp only [P2, Finset.mem_powersetCard, Finset.mem_filter]
              exact ⟨fun ⟨hs, hc⟩ => ⟨⟨hs.trans Finset.sdiff_subset, hc⟩, hs⟩, fun ⟨⟨_, hc⟩, hs⟩ => ⟨hs, hc⟩⟩
            rw [h2, Finset.card_filter]
          have hsum_lt : ∑ U ∈ P2, (RT U).card < 1 * P2.card := by
            rw [hsum_eq, one_mul, Finset.card_powersetCard, hSW_eq]
            have hle : ∑ x ∈ T, ((S_W \ G.neighborFinset x).powersetCard 2).card ≤ 12 := by
              calc ∑ x ∈ T, ((S_W \ G.neighborFinset x).powersetCard 2).card
                  = ∑ x ∈ T, Nat.choose (S_W \ G.neighborFinset x).card 2 :=
                    Finset.sum_congr rfl fun x _ => Finset.card_powersetCard 2 _
                _ ≤ ∑ _x ∈ T, Nat.choose 3 2 :=
                    Finset.sum_le_sum fun x hx => Nat.choose_le_choose 2 (by have := hCaseA x hx; omega)
                _ = T.card * 3 := by simp
                _ ≤ 12 := by omega
            have hcs : 21 ≤ Nat.choose s 2 := Nat.choose_le_choose 2 hs
            omega
          have hex_U : ∃ U ∈ P2, (RT U).card = 0 := by
            by_contra hall; push Not at hall
            have hge : P2.card ≤ ∑ U ∈ P2, (RT U).card := by
              calc P2.card = ∑ _U ∈ P2, 1 := by simp
                _ ≤ ∑ U ∈ P2, (RT U).card := Finset.sum_le_sum fun U hU => Nat.pos_of_ne_zero (hall U hU)
            omega
          obtain ⟨U, hUP2, hRT0⟩ := hex_U
          obtain ⟨hUsub, hUcard⟩ := Finset.mem_powersetCard.mp hUP2
          let D := insert b₁ U
          have hb₁_not_U : b₁ ∉ U := fun h => Finset.disjoint_left.mp hdisj hb₁W (hUsub h)
          have hD_card : D.card = 3 := by dsimp [D]; rw [Finset.card_insert_of_notMem hb₁_not_U, hUcard]
          have hD_conn : (G.induce (D : Set V)).Connected :=
            connected_insert_star G b₁ U fun u hu => (G.mem_neighborFinset b₁ u).mp (hNb1_eq.symm ▸ hUsub hu)
          let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
          have hR_sub : R ⊆ {z} := by
            intro v hv
            have hvno := (Finset.mem_filter.mp hv).2
            by_cases hvz : v = z
            · exact Finset.mem_singleton.mpr hvz
            · exfalso
              by_cases hvW : v ∈ W
              · obtain ⟨u, huU, huv⟩ := hW_hit2 U hUsub (by omega) v hvW
                exact hvno u (Finset.mem_insert_of_mem huU) huv
              · by_cases hvSW : v ∈ S_W
                · exact hvno b₁ (Finset.mem_insert_self _ _)
                    ((G.mem_neighborFinset b₁ v).mp (hNb1_eq.symm ▸ hvSW))
                · have hvT : v ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩,
                    fun h => (Finset.mem_union.mp h).elim hvW hvSW⟩
                  have hvRT : v ∈ RT U := Finset.mem_filter.mpr ⟨hvT, fun u hu =>
                    hvno u (Finset.mem_insert_of_mem hu)⟩
                  rw [Finset.card_eq_zero] at hRT0; rw [hRT0] at hvRT; exact Finset.notMem_empty v hvRT
          have hR_card : R.card ≤ 1 := (Finset.card_le_card hR_sub).trans (by simp)
          have habs := cds_absorption G hConn D ⟨b₁, Finset.mem_insert_self _ _⟩ hD_conn
          have h2s_le : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
          exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s_le).trans habs
      · -- Subcase 2: W ⊆ N_G(z) ⇒ W = N_G(z), |W| = s - 1, T ∩ N_G(z) = ∅
        push Not at hnotAllZ
        have hW_sub_Nz : W ⊆ G.neighborFinset z := fun w hw =>
          (G.mem_neighborFinset z w).mpr (hnotAllZ w hw).symm
        have hW_eq_Nz : W = G.neighborFinset z := by
          have hle : (G.neighborFinset z).card ≤ W.card := by
            rw [G.card_neighborFinset_eq_degree]; omega
          exact Finset.eq_of_subset_of_card_le hW_sub_Nz hle
        have hW_eq : W.card = s - 1 := by
          have := Finset.card_le_card hW_sub_Nz; rw [G.card_neighborFinset_eq_degree] at this; omega
        have hT_not_z : ∀ x ∈ T, ¬ G.Adj x z := by
          intro x hxT hxz
          have hxW : x ∈ W := hW_eq_Nz ▸ (G.mem_neighborFinset z x).mpr hxz.symm
          exact (Finset.mem_sdiff.mp hxT).2 (Finset.mem_union_left _ hxW)
        obtain ⟨b₁, hb₁W⟩ := hWne
        let Nb1 := (G.neighborFinset b₁).erase z
        have hNb1_sub : Nb1 ⊆ S_W := hW_nbr b₁ hb₁W
        have hNb1_card : s - 1 ≤ Nb1.card := by
          have hdb1 := hrest b₁ (fun h => hzW (h ▸ hb₁W))
          rw [← G.card_neighborFinset_eq_degree] at hdb1
          have hz_in : z ∈ G.neighborFinset b₁ := (G.mem_neighborFinset b₁ z).mpr (hnotAllZ b₁ hb₁W)
          dsimp [Nb1]; rw [Finset.card_erase_of_mem hz_in]; omega
        let M := S_W \ Nb1
        have hM_eq : M.card = S_W.card - Nb1.card := by
          dsimp [M]; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hNb1_sub]
        have hM_card : M.card ≤ 1 := by omega
        have hTM_disj : Disjoint T M := Finset.disjoint_left.mpr fun x hxT hxM =>
          (Finset.mem_sdiff.mp hxT).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp hxM).1)
        have hTM_card : (T ∪ M).card ≤ 5 := by
          have hNb1_le_SW : Nb1.card ≤ S_W.card := Finset.card_le_card hNb1_sub
          rw [Finset.card_union_of_disjoint hTM_disj, hT_card, hM_eq]; omega
        have hR_sub_TM : ∀ (D : Finset V), z ∈ D → b₁ ∈ D →
            (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v) ⊆ T ∪ M := by
          intro D hzD hb₁D v hv
          have hvno := (Finset.mem_filter.mp hv).2
          have hvz : v ≠ z := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2 (h ▸ hzD)
          by_cases hvW : v ∈ W
          · exact False.elim (hvno z hzD (hnotAllZ v hvW).symm)
          · by_cases hvSW : v ∈ S_W
            · by_cases hvNb1 : v ∈ Nb1
              · exact False.elim (hvno b₁ hb₁D ((G.mem_neighborFinset b₁ v).mp (Finset.mem_erase.mp hvNb1).2))
              · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvSW, hvNb1⟩)
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩,
                fun h => (Finset.mem_union.mp h).elim hvW hvSW⟩)
        by_cases hM0 : M.card = 0
        · -- Subcase 2a: M = ∅ ⇒ Nb1 = S_W, |T| + |Nb1| = s + 4, |T| ≤ 5
          have hNb1_eq_SW : Nb1.card = S_W.card := by
            have := Finset.card_le_card hNb1_sub; omega
          have hT_le5 : T.card ≤ 5 := by omega
          have hsub_x_M0 : ∀ x ∈ T, G.neighborFinset x ⊆
              (G.neighborFinset x ∩ Nb1) ∪ (G.neighborFinset x ∩ T.erase x) := by
            intro x hxT u hu
            have hxu := (G.mem_neighborFinset x u).mp hu
            have huz : u ≠ z := fun h => hT_not_z x hxT (h ▸ hxu)
            by_cases huNb1 : u ∈ Nb1
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu, huNb1⟩)
            · refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hu, Finset.mem_erase.mpr ⟨G.ne_of_adj hxu.symm, ?_⟩⟩)
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨huz, Finset.mem_univ u⟩, fun hm => ?_⟩
              rcases Finset.mem_union.mp hm with huW | huSW
              · exact hT_no_W x hxT u huW hxu
              · have : u ∈ M := Finset.mem_sdiff.mpr ⟨huSW, huNb1⟩
                rw [Finset.card_eq_zero] at hM0; rw [hM0] at this; exact Finset.notMem_empty u this
          by_cases hTdom : ∃ x ∈ T, T.card - 1 ≤ (G.neighborFinset x ∩ T.erase x).card
          · -- Some x ∈ T dominates ALL of T.erase x ⇒ D = {x, z, b₁, u₀} has R = ∅!
            obtain ⟨x, hxT, hxdom⟩ := hTdom
            have hxz : x ≠ z := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hxT).1).1
            have hTer_eq : G.neighborFinset x ∩ T.erase x = T.erase x :=
              Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [Finset.card_erase_of_mem hxT]; omega)
            have hx_Nb1_pos : 0 < (G.neighborFinset x ∩ Nb1).card := by
              have hle := (Finset.card_le_card (hsub_x_M0 x hxT)).trans (Finset.card_union_le _ _)
              rw [G.card_neighborFinset_eq_degree, hTer_eq, Finset.card_erase_of_mem hxT] at hle
              have := hrest x hxz; omega
            obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hx_Nb1_pos
            have hu₀Nb1 : u₀ ∈ Nb1 := (Finset.mem_inter.mp hu₀).2
            have hxu₀ : G.Adj x u₀ := (G.mem_neighborFinset x u₀).mp (Finset.mem_inter.mp hu₀).1
            let D : Finset V := insert x (insert z (insert b₁ {u₀}))
            have hD_card : D.card ≤ 4 := by
              calc D.card ≤ (insert z (insert b₁ ({u₀} : Finset V))).card + 1 := Finset.card_insert_le _ _
                _ ≤ (insert b₁ ({u₀} : Finset V)).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
                _ ≤ ({u₀} : Finset V).card + 1 + 1 + 1 := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
                _ = 4 := by simp
            have hD_conn : (G.induce (D : Set V)).Connected :=
              connected_insert_of_adj G (insert z (insert b₁ {u₀}))
                (connected_insert_of_adj G (insert b₁ {u₀})
                  (connected_insert_star G b₁ {u₀} fun u hu => by
                    rw [Finset.mem_singleton.mp hu]; exact (G.mem_neighborFinset b₁ u₀).mp (Finset.mem_erase.mp hu₀Nb1).2)
                  z b₁ (Finset.mem_insert_self _ _) (hnotAllZ b₁ hb₁W))
                x u₀ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) hxu₀.symm
            let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
            have hR_empty : R = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
              have hTM := hR_sub_TM D (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
                (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) hv
              rcases Finset.mem_union.mp hTM with hvT | hvM
              · have hvx : v ≠ x := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2 (h ▸ Finset.mem_insert_self _ _)
                have hvN : v ∈ G.neighborFinset x ∩ T.erase x := hTer_eq.symm ▸ Finset.mem_erase.mpr ⟨hvx, hvT⟩
                exact (Finset.mem_filter.mp hv).2 x (Finset.mem_insert_self _ _)
                  ((G.mem_neighborFinset x v).mp (Finset.mem_inter.mp hvN).1)
              · rw [Finset.card_eq_zero] at hM0; rw [hM0] at hvM; exact Finset.notMem_empty v hvM
            have habs := cds_absorption G hConn D ⟨x, Finset.mem_insert_self _ _⟩ hD_conn
            have hR0 : R.card = 0 := by rw [hR_empty, Finset.card_empty]
            have h2s_le : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
            exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s_le).trans habs
          · -- Every x ∈ T has |N(x) ∩ T.erase x| ≤ |T| - 2 ⇒ |Nb1 \ N(x)| ≤ 2 ⇒ 5 * 2 = 10 < 12 ≤ 2 * (s - 1) for 7 ≤ s!
            push Not at hTdom
            have hmiss2 : ∀ x ∈ T, (Nb1 \ G.neighborFinset x).card ≤ 2 := by
              intro x hxT
              have hxz : x ≠ z := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hxT).1).1
              have hle := (Finset.card_le_card (hsub_x_M0 x hxT)).trans (Finset.card_union_le _ _)
              rw [G.card_neighborFinset_eq_degree] at hle
              have hdx := hrest x hxz
              have hlt := hTdom x hxT
              have hdiff : (Nb1 \ G.neighborFinset x).card = Nb1.card - (G.neighborFinset x ∩ Nb1).card := by
                rw [Finset.card_sdiff]
              omega
            let RT (u : V) := T.filter (fun x => ¬ G.Adj u x)
            have hsum_eq : ∑ u ∈ Nb1, (RT u).card = ∑ x ∈ T, (Nb1 \ G.neighborFinset x).card := by
              have h1 : ∀ u ∈ Nb1, (RT u).card = ∑ x ∈ T, if u ∈ Nb1 \ G.neighborFinset x then 1 else 0 := by
                intro u hu; rw [Finset.card_filter]; refine Finset.sum_congr rfl fun x _ => ?_
                have hiff : ¬ G.Adj u x ↔ u ∈ Nb1 \ G.neighborFinset x :=
                  ⟨fun h => Finset.mem_sdiff.mpr ⟨hu, fun hm => h ((G.mem_neighborFinset x u).mp hm).symm⟩,
                   fun h hux => (Finset.mem_sdiff.mp h).2 ((G.mem_neighborFinset x u).mpr hux.symm)⟩
                simp [hiff]
              rw [Finset.sum_congr rfl h1, Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ => ?_
              have h2 : Nb1 \ G.neighborFinset x = Nb1.filter (fun u => u ∈ Nb1 \ G.neighborFinset x) := by
                ext u; simp only [Finset.mem_filter]
                exact ⟨fun h => ⟨(Finset.mem_sdiff.mp h).1, h⟩, fun h => h.2⟩
              rw [← Finset.card_filter, ← h2]
            have hsum_lt : ∑ u ∈ Nb1, (RT u).card < 2 * Nb1.card := by
              rw [hsum_eq]
              have hle : ∑ x ∈ T, (Nb1 \ G.neighborFinset x).card ≤ T.card * 2 := by
                calc ∑ x ∈ T, (Nb1 \ G.neighborFinset x).card ≤ ∑ _x ∈ T, 2 := Finset.sum_le_sum hmiss2
                  _ = T.card * 2 := by simp
              omega
            have hex_u : ∃ u ∈ Nb1, (RT u).card ≤ 1 := by
              by_contra hall; push Not at hall
              have hge : 2 * Nb1.card ≤ ∑ u ∈ Nb1, (RT u).card := by
                calc 2 * Nb1.card = ∑ _u ∈ Nb1, 2 := by simp [mul_comm]
                  _ ≤ ∑ u ∈ Nb1, (RT u).card := Finset.sum_le_sum fun u hu => by have := hall u hu; omega
              omega
            obtain ⟨u₀, hu₀, hRT1⟩ := hex_u
            let D : Finset V := insert z (insert b₁ {u₀})
            have hD_card : D.card ≤ 3 := by
              calc D.card ≤ (insert b₁ ({u₀} : Finset V)).card + 1 := Finset.card_insert_le _ _
                _ ≤ ({u₀} : Finset V).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
                _ = 3 := by simp
            have hD_conn : (G.induce (D : Set V)).Connected :=
              connected_insert_of_adj G (insert b₁ {u₀})
                (connected_insert_star G b₁ {u₀} fun u hu => by
                  rw [Finset.mem_singleton.mp hu]; exact (G.mem_neighborFinset b₁ u₀).mp (Finset.mem_erase.mp hu₀).2)
                z b₁ (Finset.mem_insert_self _ _) (hnotAllZ b₁ hb₁W)
            let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
            have hR_sub : R ⊆ RT u₀ := by
              intro v hv
              have hTM := hR_sub_TM D (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hv
              rcases Finset.mem_union.mp hTM with hvT | hvM
              · exact Finset.mem_filter.mpr ⟨hvT, (Finset.mem_filter.mp hv).2 u₀
                  (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩
              · rw [Finset.card_eq_zero] at hM0; rw [hM0] at hvM; exact False.elim (Finset.notMem_empty v hvM)
            have hR_card : R.card ≤ 1 := (Finset.card_le_card hR_sub).trans hRT1
            have habs := cds_absorption G hConn D ⟨z, Finset.mem_insert_self _ _⟩ hD_conn
            have h2s_le : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
            exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s_le).trans habs
        · -- Subcase 2b: |M| = 1, |S_W| = s, |Nb1| = s - 1, |T| = 4
          have hM1 : M.card = 1 := by omega
          have hSW_eq : S_W.card = s := by omega
          have hNb1_eq : Nb1.card = s - 1 := by omega
          have hT_eq4 : T.card = 4 := by omega
          have hTM_eq5 : (T ∪ M).card = 5 := by
            rw [Finset.card_union_of_disjoint hTM_disj, hT_eq4, hM1]
          obtain ⟨m₀, hM_sing⟩ := Finset.card_eq_one.mp hM1
          have hm₀M : m₀ ∈ M := hM_sing ▸ Finset.mem_singleton_self m₀
          have hm₀SW : m₀ ∈ S_W := (Finset.mem_sdiff.mp hm₀M).1
          have hm₀_not_Nb1 : m₀ ∉ Nb1 := (Finset.mem_sdiff.mp hm₀M).2
          have hm₀z : m₀ ≠ z := fun h => hzSW (h ▸ hm₀SW)
          have hm₀_not_W : m₀ ∉ W := Finset.disjoint_right.mp hdisj hm₀SW
          have hm₀_not_adj_z : ¬ G.Adj m₀ z := fun h =>
            hm₀_not_W (hW_eq_Nz ▸ (G.mem_neighborFinset z m₀).mpr h.symm)
          have hm₀_not_adj_b1 : ¬ G.Adj b₁ m₀ := fun h =>
            hm₀_not_Nb1 (Finset.mem_erase.mpr ⟨hm₀z, (G.mem_neighborFinset b₁ m₀).mpr h⟩)
          have hsub_x_M1 : ∀ x ∈ T, G.neighborFinset x ⊆ (G.neighborFinset x ∩ Nb1) ∪ (G.neighborFinset x ∩ (T ∪ M)) := by
            intro x hxT u hu
            have hxu := (G.mem_neighborFinset x u).mp hu
            have huz : u ≠ z := fun h => hT_not_z x hxT (h ▸ hxu)
            by_cases huNb1 : u ∈ Nb1
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu, huNb1⟩)
            · refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hu, ?_⟩)
              by_cases huSW : u ∈ S_W
              · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨huSW, huNb1⟩)
              · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨huz, Finset.mem_univ u⟩, fun hm => ?_⟩)
                rcases Finset.mem_union.mp hm with huW | huSW'
                · exact hT_no_W x hxT u huW hxu
                · exact huSW huSW'
          by_cases hfull : ∃ x ∈ T, 4 ≤ (G.neighborFinset x ∩ (T ∪ M)).card
          · -- Branch 1: x dominates ALL of (T ∪ M).erase x ⇒ D = {x, z, b₁, u₀} has R = ∅
            obtain ⟨x, hxT, hxTM4⟩ := hfull
            have hxz : x ≠ z := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hxT).1).1
            have hx_not_in : x ∉ G.neighborFinset x ∩ (T ∪ M) := fun h =>
              G.loopless.irrefl x ((G.mem_neighborFinset x x).mp (Finset.mem_inter.mp h).1)
            have hsub_er : G.neighborFinset x ∩ (T ∪ M) ⊆ (T ∪ M).erase x := fun u hu =>
              Finset.mem_erase.mpr ⟨fun h => hx_not_in (h ▸ hu), (Finset.mem_inter.mp hu).2⟩
            have hcard_er : ((T ∪ M).erase x).card = 4 := by
              rw [Finset.card_erase_of_mem (Finset.mem_union_left _ hxT), hTM_eq5]
            have hx_dom_TM : (T ∪ M).erase x ⊆ G.neighborFinset x := by
              have heq := Finset.eq_of_subset_of_card_le hsub_er (by omega)
              exact heq ▸ Finset.inter_subset_left
            have hxTM_le4 : (G.neighborFinset x ∩ (T ∪ M)).card ≤ 4 :=
              (Finset.card_le_card hsub_er).trans (by omega)
            have hx_Nb1_pos : 0 < (G.neighborFinset x ∩ Nb1).card := by
              have hle := (Finset.card_le_card (hsub_x_M1 x hxT)).trans (Finset.card_union_le _ _)
              rw [G.card_neighborFinset_eq_degree] at hle
              have := hrest x hxz; omega
            obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hx_Nb1_pos
            have hu₀Nb1 : u₀ ∈ Nb1 := (Finset.mem_inter.mp hu₀).2
            have hxu₀ : G.Adj x u₀ := (G.mem_neighborFinset x u₀).mp (Finset.mem_inter.mp hu₀).1
            let D : Finset V := insert x (insert z (insert b₁ {u₀}))
            have hD_card : D.card ≤ 4 := by
              calc D.card ≤ (insert z (insert b₁ ({u₀} : Finset V))).card + 1 := Finset.card_insert_le _ _
                _ ≤ (insert b₁ ({u₀} : Finset V)).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
                _ ≤ ({u₀} : Finset V).card + 1 + 1 + 1 := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
                _ = 4 := by simp
            have hD_conn : (G.induce (D : Set V)).Connected :=
              connected_insert_of_adj G (insert z (insert b₁ {u₀}))
                (connected_insert_of_adj G (insert b₁ {u₀})
                  (connected_insert_star G b₁ {u₀} fun u hu => by
                    rw [Finset.mem_singleton.mp hu]; exact (G.mem_neighborFinset b₁ u₀).mp (Finset.mem_erase.mp hu₀Nb1).2)
                  z b₁ (Finset.mem_insert_self _ _) (hnotAllZ b₁ hb₁W))
                x u₀ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) hxu₀.symm
            let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
            have hR_empty : R = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
              have hTM := hR_sub_TM D (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
                (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) hv
              have hvx : v ≠ x := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2 (h ▸ Finset.mem_insert_self _ _)
              have hvN := hx_dom_TM (Finset.mem_erase.mpr ⟨hvx, hTM⟩)
              exact (Finset.mem_filter.mp hv).2 x (Finset.mem_insert_self _ _) ((G.mem_neighborFinset x v).mp hvN)
            have habs := cds_absorption G hConn D ⟨x, Finset.mem_insert_self _ _⟩ hD_conn
            have hR0 : R.card = 0 := by rw [hR_empty, Finset.card_empty]
            have h2s_le : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
            exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s_le).trans habs
          · -- Branch 2: ∀ x ∈ T, |N(x) ∩ (T ∪ M)| ≤ 3 ⇒ |Nb1 \ N(x)| ≤ 2
            push Not at hfull
            have hmiss2 : ∀ x ∈ T, (Nb1 \ G.neighborFinset x).card ≤ 2 := by
              intro x hxT
              have hxz : x ≠ z := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hxT).1).1
              have hle := (Finset.card_le_card (hsub_x_M1 x hxT)).trans (Finset.card_union_le _ _)
              rw [G.card_neighborFinset_eq_degree] at hle
              have hdx := hrest x hxz
              have h3 := hfull x hxT
              have hdiff : (Nb1 \ G.neighborFinset x).card = Nb1.card - (G.neighborFinset x ∩ Nb1).card := by
                rw [Finset.card_sdiff]
              omega
            by_cases hex_m0_3 : ∃ x ∈ T, G.Adj x m₀ ∧ (G.neighborFinset x ∩ (T ∪ M)).card = 3
            · -- Sub-branch 2.1: x ∈ T adj to m₀ misses ONLY ONE vertex y ∈ T ⇒ pick u₀ ∈ N(x) ∩ N(y) ∩ Nb1!
              obtain ⟨x, hxT, hxm₀, hxTM3⟩ := hex_m0_3
              let Y := ((T ∪ M).erase x) \ G.neighborFinset x
              have hsub_er : G.neighborFinset x ∩ (T ∪ M) ⊆ (T ∪ M).erase x := fun u hu =>
                Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset x u).mp (Finset.mem_inter.mp hu).1)).symm,
                  (Finset.mem_inter.mp hu).2⟩
              have hY_eq : ((T ∪ M).erase x) ∩ G.neighborFinset x = G.neighborFinset x ∩ (T ∪ M) := by
                ext u; simp only [Finset.mem_inter, Finset.mem_erase]
                exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h2, h1⟩,
                  fun ⟨h1, h2⟩ => ⟨⟨(G.ne_of_adj ((G.mem_neighborFinset x u).mp h1)).symm, h2⟩, h1⟩⟩
              have hY_card : Y.card = 1 := by
                dsimp [Y]
                rw [Finset.card_sdiff, Finset.inter_comm, hY_eq,
                    Finset.card_erase_of_mem (Finset.mem_union_left _ hxT), hTM_eq5, hxTM3]
              obtain ⟨y, hY_sing⟩ := Finset.card_eq_one.mp hY_card
              have hyY : y ∈ Y := hY_sing ▸ Finset.mem_singleton_self y
              have hyTM : y ∈ T ∪ M := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hyY).1).2
              have hy_not_Nx : y ∉ G.neighborFinset x := (Finset.mem_sdiff.mp hyY).2
              have hym₀ : y ≠ m₀ := fun h => hy_not_Nx ((G.mem_neighborFinset x y).mpr (h ▸ hxm₀))
              have hyT : y ∈ T := by
                rcases Finset.mem_union.mp hyTM with h | h
                · exact h
                · rw [hM_sing, Finset.mem_singleton] at h; exact False.elim (hym₀ h)
              have hNb1_common : 0 < (Nb1 ∩ G.neighborFinset x ∩ G.neighborFinset y).card := by
                have hsub : Nb1 ⊆ (Nb1 \ G.neighborFinset x) ∪ (Nb1 \ G.neighborFinset y) ∪
                    (Nb1 ∩ G.neighborFinset x ∩ G.neighborFinset y) := by
                  intro u hu
                  by_cases hux : u ∈ G.neighborFinset x
                  · by_cases huy : u ∈ G.neighborFinset y
                    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hu, hux⟩, huy⟩)
                    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hu, huy⟩))
                  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hu, hux⟩))
                have hcu := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
                  (Nat.add_le_add_right (Finset.card_union_le _ _) _))
                have hmx := hmiss2 x hxT
                have hmy := hmiss2 y hyT
                omega
              obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hNb1_common
              have hu₀Nb1 : u₀ ∈ Nb1 := (Finset.mem_inter.mp (Finset.mem_inter.mp hu₀).1).1
              have hxu₀ : G.Adj x u₀ := (G.mem_neighborFinset x u₀).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hu₀).1).2
              have hyu₀ : G.Adj y u₀ := (G.mem_neighborFinset y u₀).mp (Finset.mem_inter.mp hu₀).2
              let D : Finset V := insert x (insert z (insert b₁ {u₀}))
              have hD_card : D.card ≤ 4 := by
                calc D.card ≤ (insert z (insert b₁ ({u₀} : Finset V))).card + 1 := Finset.card_insert_le _ _
                  _ ≤ (insert b₁ ({u₀} : Finset V)).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
                  _ ≤ ({u₀} : Finset V).card + 1 + 1 + 1 := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
                  _ = 4 := by simp
              have hD_conn : (G.induce (D : Set V)).Connected :=
                connected_insert_of_adj G (insert z (insert b₁ {u₀}))
                  (connected_insert_of_adj G (insert b₁ {u₀})
                    (connected_insert_star G b₁ {u₀} fun u hu => by
                      rw [Finset.mem_singleton.mp hu]; exact (G.mem_neighborFinset b₁ u₀).mp (Finset.mem_erase.mp hu₀Nb1).2)
                    z b₁ (Finset.mem_insert_self _ _) (hnotAllZ b₁ hb₁W))
                  x u₀ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) hxu₀.symm
              let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
              have hR_empty : R = ∅ := by
                rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
                have hTM := hR_sub_TM D (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
                  (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) hv
                have hvx : v ≠ x := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2 (h ▸ Finset.mem_insert_self _ _)
                by_cases hvy : v = y
                · exact (Finset.mem_filter.mp hv).2 u₀
                    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
                    (hvy ▸ hyu₀.symm)
                · have hv_not_Y : v ∉ Y := by rw [hY_sing, Finset.mem_singleton]; exact hvy
                  have hv_in_Nx : v ∈ G.neighborFinset x := by
                    by_contra hnot
                    exact hv_not_Y (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvx, hTM⟩, hnot⟩)
                  exact (Finset.mem_filter.mp hv).2 x (Finset.mem_insert_self _ _)
                    ((G.mem_neighborFinset x v).mp hv_in_Nx)
              have habs := cds_absorption G hConn D ⟨x, Finset.mem_insert_self _ _⟩ hD_conn
              have hR0 : R.card = 0 := by rw [hR_empty, Finset.card_empty]
              have h2s_le : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
              exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s_le).trans habs
            · -- Sub-branch 2.2: every x ∈ T with G.Adj x m₀ has |N(x) ∩ (T ∪ M)| ≤ 2 ⇒ |Nb1 \ N(x)| ≤ 1!
              push Not at hex_m0_3
              have hmiss1_m0 : ∀ x ∈ T, G.Adj x m₀ → (Nb1 \ G.neighborFinset x).card ≤ 1 := by
                intro x hxT hxm₀
                have hxz : x ≠ z := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hxT).1).1
                have hle := (Finset.card_le_card (hsub_x_M1 x hxT)).trans (Finset.card_union_le _ _)
                rw [G.card_neighborFinset_eq_degree] at hle
                have hdx := hrest x hxz
                have h3 := hfull x hxT
                have hne3 := hex_m0_3 x hxT hxm₀
                have hdiff : (Nb1 \ G.neighborFinset x).card = Nb1.card - (G.neighborFinset x ∩ Nb1).card := by
                  rw [Finset.card_sdiff]
                omega
              let Tm := T.filter (fun x => G.Adj x m₀)
              let Tn := T.filter (fun x => ¬ G.Adj x m₀)
              have hTmTn_disj : Disjoint Tm Tn := Finset.disjoint_left.mpr fun x h1 h2 =>
                (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
              have hTmTn_un : Tm ∪ Tn = T := by
                ext x; simp only [Tm, Tn, Finset.mem_union, Finset.mem_filter]
                tauto
              have hTmTn_sum : Tm.card + Tn.card = 4 := by
                rw [← Finset.card_union_of_disjoint hTmTn_disj, hTmTn_un, hT_eq4]
              let RT (u : V) := T.filter (fun x => ¬ G.Adj u x)
              have hsum_eq : ∑ u ∈ Nb1, (RT u).card = ∑ x ∈ T, (Nb1 \ G.neighborFinset x).card := by
                have h1 : ∀ u ∈ Nb1, (RT u).card = ∑ x ∈ T, if u ∈ Nb1 \ G.neighborFinset x then 1 else 0 := by
                  intro u hu; rw [Finset.card_filter]; refine Finset.sum_congr rfl fun x _ => ?_
                  have hiff : ¬ G.Adj u x ↔ u ∈ Nb1 \ G.neighborFinset x :=
                    ⟨fun h => Finset.mem_sdiff.mpr ⟨hu, fun hm => h ((G.mem_neighborFinset x u).mp hm).symm⟩,
                     fun h hux => (Finset.mem_sdiff.mp h).2 ((G.mem_neighborFinset x u).mpr hux.symm)⟩
                  simp [hiff]
                rw [Finset.sum_congr rfl h1, Finset.sum_comm]
                refine Finset.sum_congr rfl fun x _ => ?_
                have h2 : Nb1 \ G.neighborFinset x = Nb1.filter (fun u => u ∈ Nb1 \ G.neighborFinset x) := by
                  ext u; simp only [Finset.mem_filter]
                  exact ⟨fun h => ⟨(Finset.mem_sdiff.mp h).1, h⟩, fun h => h.2⟩
                rw [← Finset.card_filter, ← h2]
              have hsum_Tm_le : ∑ x ∈ Tm, (Nb1 \ G.neighborFinset x).card ≤ Tm.card := by
                calc ∑ x ∈ Tm, (Nb1 \ G.neighborFinset x).card
                    ≤ ∑ _x ∈ Tm, 1 := Finset.sum_le_sum fun x hx =>
                      hmiss1_m0 x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
                  _ = Tm.card := by simp
              have hsum_Tn_le : ∑ x ∈ Tn, (Nb1 \ G.neighborFinset x).card ≤ Tn.card * 2 := by
                calc ∑ x ∈ Tn, (Nb1 \ G.neighborFinset x).card
                    ≤ ∑ _x ∈ Tn, 2 := Finset.sum_le_sum fun x hx =>
                      hmiss2 x (Finset.mem_filter.mp hx).1
                  _ = Tn.card * 2 := by simp
              have hsum_split : ∑ u ∈ Nb1, (RT u).card =
                  ∑ x ∈ Tm, (Nb1 \ G.neighborFinset x).card + ∑ x ∈ Tn, (Nb1 \ G.neighborFinset x).card := by
                rw [hsum_eq, ← hTmTn_un, Finset.sum_union hTmTn_disj]
              have hsum_le : ∑ u ∈ Nb1, (RT u).card ≤ 8 - Tm.card := by omega
              by_cases hex_RT0 : ∃ u ∈ Nb1, (RT u).card = 0
              · -- ∃ u₀ ∈ Nb1 hitting all of T ⇒ D = {z, b₁, u₀}, R ⊆ M (|R| ≤ 1)
                obtain ⟨u₀, hu₀, hRT0⟩ := hex_RT0
                let D : Finset V := insert z (insert b₁ {u₀})
                have hD_card : D.card ≤ 3 := by
                  calc D.card ≤ (insert b₁ ({u₀} : Finset V)).card + 1 := Finset.card_insert_le _ _
                    _ ≤ ({u₀} : Finset V).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
                    _ = 3 := by simp
                have hD_conn : (G.induce (D : Set V)).Connected :=
                  connected_insert_of_adj G (insert b₁ {u₀})
                    (connected_insert_star G b₁ {u₀} fun u hu => by
                      rw [Finset.mem_singleton.mp hu]; exact (G.mem_neighborFinset b₁ u₀).mp (Finset.mem_erase.mp hu₀).2)
                    z b₁ (Finset.mem_insert_self _ _) (hnotAllZ b₁ hb₁W)
                let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
                have hR_sub : R ⊆ M := by
                  intro v hv
                  have hTM := hR_sub_TM D (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hv
                  rcases Finset.mem_union.mp hTM with hvT | hvM
                  · exfalso
                    have hvRT : v ∈ RT u₀ := Finset.mem_filter.mpr ⟨hvT, (Finset.mem_filter.mp hv).2 u₀
                      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩
                    rw [Finset.card_eq_zero] at hRT0; rw [hRT0] at hvRT; exact Finset.notMem_empty v hvRT
                  · exact hvM
                have hR_card : R.card ≤ 1 := (Finset.card_le_card hR_sub).trans (by omega)
                have habs := cds_absorption G hConn D ⟨z, Finset.mem_insert_self _ _⟩ hD_conn
                have h2s_le : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
                exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s_le).trans habs
              · -- ∀ u ∈ Nb1, 1 ≤ |RT u|
                push Not at hex_RT0
                have hRT_pos : ∀ u ∈ Nb1, 1 ≤ (RT u).card := fun u hu => Nat.pos_of_ne_zero (hex_RT0 u hu)
                let U1 := Nb1.filter (fun u => (RT u).card ≤ 1)
                let U2 := Nb1 \ U1
                have hU12_disj : Disjoint U1 U2 := Finset.disjoint_sdiff
                have hU12_un : U1 ∪ U2 = Nb1 := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
                have hU12_card : U1.card + U2.card = Nb1.card := by
                  rw [← Finset.card_union_of_disjoint hU12_disj, hU12_un]
                by_cases hex_U1_m0 : ∃ u₀ ∈ U1, G.Adj u₀ m₀
                · -- u₀ ∈ U1 dominates m₀ and misses ≤ 1 of T ⇒ D = {z, b₁, u₀}, |R| ≤ 1!
                  obtain ⟨u₀, hu₀U1, hu₀m₀⟩ := hex_U1_m0
                  have hu₀Nb1 : u₀ ∈ Nb1 := (Finset.mem_filter.mp hu₀U1).1
                  have hRT1 : (RT u₀).card ≤ 1 := (Finset.mem_filter.mp hu₀U1).2
                  let D : Finset V := insert z (insert b₁ {u₀})
                  have hD_card : D.card ≤ 3 := by
                    calc D.card ≤ (insert b₁ ({u₀} : Finset V)).card + 1 := Finset.card_insert_le _ _
                      _ ≤ ({u₀} : Finset V).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
                      _ = 3 := by simp
                  have hD_conn : (G.induce (D : Set V)).Connected :=
                    connected_insert_of_adj G (insert b₁ {u₀})
                      (connected_insert_star G b₁ {u₀} fun u hu => by
                        rw [Finset.mem_singleton.mp hu]; exact (G.mem_neighborFinset b₁ u₀).mp (Finset.mem_erase.mp hu₀Nb1).2)
                      z b₁ (Finset.mem_insert_self _ _) (hnotAllZ b₁ hb₁W)
                  let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
                  have hR_sub : R ⊆ RT u₀ := by
                    intro v hv
                    have hTM := hR_sub_TM D (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hv
                    rcases Finset.mem_union.mp hTM with hvT | hvM
                    · exact Finset.mem_filter.mpr ⟨hvT, (Finset.mem_filter.mp hv).2 u₀
                        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩
                    · rw [hM_sing, Finset.mem_singleton] at hvM
                      exact False.elim ((Finset.mem_filter.mp hv).2 u₀
                        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
                        (hvM ▸ hu₀m₀))
                  have hR_card : R.card ≤ 1 := (Finset.card_le_card hR_sub).trans hRT1
                  have habs := cds_absorption G hConn D ⟨z, Finset.mem_insert_self _ _⟩ hD_conn
                  have h2s_le : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
                  exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s_le).trans habs
                · -- ∀ u ∈ U1, ¬ G.Adj u m₀ ⇒ deg(m₀) ≤ (s - 2) + |U2| + |Tm| ≤ 7!
                  push Not at hex_U1_m0
                  have hsum_U1 : U1.card ≤ ∑ u ∈ U1, (RT u).card := by
                    calc U1.card = ∑ _u ∈ U1, 1 := by simp
                      _ ≤ ∑ u ∈ U1, (RT u).card := Finset.sum_le_sum fun u hu => hRT_pos u (Finset.mem_filter.mp hu).1
                  have hsum_U2 : 2 * U2.card ≤ ∑ u ∈ U2, (RT u).card := by
                    calc 2 * U2.card = ∑ _u ∈ U2, 2 := by simp [mul_comm]
                      _ ≤ ∑ u ∈ U2, (RT u).card := Finset.sum_le_sum fun u hu => by
                        have huNb1 : u ∈ Nb1 := (Finset.mem_sdiff.mp hu).1
                        have huNotU1 : u ∉ U1 := (Finset.mem_sdiff.mp hu).2
                        have : ¬ (RT u).card ≤ 1 := fun h => huNotU1 (Finset.mem_filter.mpr ⟨huNb1, h⟩)
                        omega
                  have hsum_U12 : ∑ u ∈ Nb1, (RT u).card = ∑ u ∈ U1, (RT u).card + ∑ u ∈ U2, (RT u).card := by
                    rw [← hU12_un, Finset.sum_union hU12_disj]
                  have hU2_Tm_le : Nb1.card + U2.card + Tm.card ≤ 8 := by omega
                  have hm₀_sub : G.neighborFinset m₀ ⊆
                      (G.neighborFinset m₀ ∩ W.erase b₁) ∪ U2 ∪ Tm := by
                    intro v hv
                    have hm₀v := (G.mem_neighborFinset m₀ v).mp hv
                    have hvz : v ≠ z := fun h => hm₀_not_adj_z (h ▸ hm₀v)
                    by_cases hvW : v ∈ W
                    · have hvb1 : v ≠ b₁ := fun h => hm₀_not_adj_b1 (h ▸ hm₀v.symm)
                      exact Finset.mem_union_left _ (Finset.mem_union_left _
                        (Finset.mem_inter.mpr ⟨hv, Finset.mem_erase.mpr ⟨hvb1, hvW⟩⟩))
                    · by_cases hvSW : v ∈ S_W
                      · have hvNb1 : v ∈ Nb1 := by
                          by_contra hnot
                          have hvM : v ∈ M := Finset.mem_sdiff.mpr ⟨hvSW, hnot⟩
                          rw [hM_sing, Finset.mem_singleton] at hvM
                          exact G.loopless.irrefl m₀ (hvM ▸ hm₀v)
                        have hvNotU1 : v ∉ U1 := fun h => hex_U1_m0 v h hm₀v.symm
                        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvNb1, hvNotU1⟩))
                      · have hvT : v ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩,
                          fun h => (Finset.mem_union.mp h).elim hvW hvSW⟩
                        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvT, hm₀v.symm⟩)
                  have hm₀_deg := hrest m₀ hm₀z
                  rw [← G.card_neighborFinset_eq_degree] at hm₀_deg
                  have hm₀_cu := (Finset.card_le_card hm₀_sub).trans ((Finset.card_union_le _ _).trans
                    (Nat.add_le_add_right (Finset.card_union_le _ _) _))
                  have hW_er_card : (W.erase b₁).card = s - 2 := by
                    rw [Finset.card_erase_of_mem hb₁W, hW_eq]; omega
                  have hm₀_W_le : (G.neighborFinset m₀ ∩ W.erase b₁).card ≤ s - 2 :=
                    (Finset.card_le_card Finset.inter_subset_right).trans (by omega)
                  by_cases hs8 : 8 ≤ s
                  · -- For 8 ≤ s: s ≤ (s - 2) + (8 - (s - 1)) = 7, instant contradiction!
                    omega
                  · -- Exact tightness at s = 7: equality holds everywhere!
                    have hs7 : s = 7 := by omega
                    have hU2_Tm_eq : U2.card + Tm.card = 2 := by omega
                    have hW_er_eq : G.neighborFinset m₀ ∩ W.erase b₁ = W.erase b₁ :=
                      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
                    have hsum_Tn_eq : ∑ x ∈ Tn, (Nb1 \ G.neighborFinset x).card = Tn.card * 2 := by omega
                    have hsum_U2_eq : ∑ u ∈ U2, (RT u).card = 2 * U2.card := by omega
                    have hU2_RT2 : ∀ u ∈ U2, (RT u).card = 2 := by
                      intro u hu
                      have hge2 : 2 ≤ (RT u).card := by
                        have huNb1 : u ∈ Nb1 := (Finset.mem_sdiff.mp hu).1
                        have huNotU1 : u ∉ U1 := (Finset.mem_sdiff.mp hu).2
                        have : ¬ (RT u).card ≤ 1 := fun h => huNotU1 (Finset.mem_filter.mpr ⟨huNb1, h⟩)
                        omega
                      by_contra hne2
                      have hge3 : 3 ≤ (RT u).card := by omega
                      have hsp := Finset.add_sum_erase U2 (fun v => (RT v).card) hu
                      have hrest_ge : 2 * (U2.erase u).card ≤ ∑ v ∈ U2.erase u, (RT v).card := by
                        calc 2 * (U2.erase u).card = ∑ _v ∈ U2.erase u, 2 := by simp [mul_comm]
                          _ ≤ ∑ v ∈ U2.erase u, (RT v).card := Finset.sum_le_sum fun v hv => by
                            have hvU2 := (Finset.mem_erase.mp hv).2
                            have hvNb1 := (Finset.mem_sdiff.mp hvU2).1
                            have hvNotU1 := (Finset.mem_sdiff.mp hvU2).2
                            have : ¬ (RT v).card ≤ 1 := fun h => hvNotU1 (Finset.mem_filter.mpr ⟨hvNb1, h⟩)
                            omega
                      rw [Finset.card_erase_of_mem hu] at hrest_ge
                      omega
                    have hTn_dom : ∀ x ∈ Tn, T.erase x ⊆ G.neighborFinset x := by
                      intro x hxTn
                      have hxT : x ∈ T := (Finset.mem_filter.mp hxTn).1
                      have hxm₀_not : ¬ G.Adj x m₀ := (Finset.mem_filter.mp hxTn).2
                      have hxz : x ≠ z := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hxT).1).1
                      have hmiss_eq2 : (Nb1 \ G.neighborFinset x).card = 2 := by
                        have hle2 := hmiss2 x hxT
                        by_contra hne2
                        have hle1 : (Nb1 \ G.neighborFinset x).card ≤ 1 := by omega
                        have hsp := Finset.add_sum_erase Tn (fun y => (Nb1 \ G.neighborFinset y).card) hxTn
                        have hrest_le : ∑ y ∈ Tn.erase x, (Nb1 \ G.neighborFinset y).card ≤ (Tn.erase x).card * 2 := by
                          calc ∑ y ∈ Tn.erase x, (Nb1 \ G.neighborFinset y).card
                              ≤ ∑ _y ∈ Tn.erase x, 2 := Finset.sum_le_sum fun y hy =>
                                hmiss2 y (Finset.mem_filter.mp (Finset.mem_erase.mp hy).2).1
                            _ = (Tn.erase x).card * 2 := by simp
                        rw [Finset.card_erase_of_mem hxTn] at hrest_le
                        omega
                      have hx_Nb1_eq4 : (G.neighborFinset x ∩ Nb1).card = 4 := by
                        have hdiff : (Nb1 \ G.neighborFinset x).card = Nb1.card - (G.neighborFinset x ∩ Nb1).card := by
                          rw [Finset.card_sdiff]
                        omega
                      have hsub_x_Tn : G.neighborFinset x ⊆ (G.neighborFinset x ∩ Nb1) ∪ (G.neighborFinset x ∩ T.erase x) := by
                        intro u hu
                        rcases Finset.mem_union.mp (hsub_x_M1 x hxT hu) with h1 | h2
                        · exact Finset.mem_union_left _ h1
                        · refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hu, ?_⟩)
                          rcases Finset.mem_union.mp (Finset.mem_inter.mp h2).2 with huT | huM
                          · exact Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset x u).mp hu)).symm, huT⟩
                          · rw [hM_sing, Finset.mem_singleton] at huM
                            exact False.elim (hxm₀_not (huM ▸ (G.mem_neighborFinset x u).mp hu))
                      have hle := (Finset.card_le_card hsub_x_Tn).trans (Finset.card_union_le _ _)
                      rw [G.card_neighborFinset_eq_degree] at hle
                      have hdx := hrest x hxz
                      have hTer3 : (T.erase x).card = 3 := by rw [Finset.card_erase_of_mem hxT, hT_eq4]
                      have heq : G.neighborFinset x ∩ T.erase x = T.erase x :=
                        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
                      exact heq ▸ Finset.inter_subset_left
                    -- Pick b₂ ∈ W.erase b₁ (adjacent to m₀ and z!)
                    obtain ⟨b₂, hb₂_er⟩ := Finset.card_pos.mp (by omega : 0 < (W.erase b₁).card)
                    have hb₂W : b₂ ∈ W := (Finset.mem_erase.mp hb₂_er).2
                    have hb₂m₀ : G.Adj b₂ m₀ :=
                      ((G.mem_neighborFinset m₀ b₂).mp (Finset.mem_inter.mp (hW_er_eq.symm ▸ hb₂_er)).1).symm
                    let Nb2 := (G.neighborFinset b₂).erase z
                    have hNb2_sub : Nb2 ⊆ S_W := hW_nbr b₂ hb₂W
                    have hNb2_card : 6 ≤ Nb2.card := by
                      have hdb2 := hrest b₂ (fun h => hzW (h ▸ hb₂W))
                      rw [← G.card_neighborFinset_eq_degree] at hdb2
                      have hz_in : z ∈ G.neighborFinset b₂ := (G.mem_neighborFinset b₂ z).mpr (hnotAllZ b₂ hb₂W)
                      dsimp [Nb2]; rw [Finset.card_erase_of_mem hz_in]; omega
                    have hm₀_Nb2 : m₀ ∈ Nb2 :=
                      Finset.mem_erase.mpr ⟨hm₀z, (G.mem_neighborFinset b₂ m₀).mpr hb₂m₀⟩
                    have hR_sub_Nb2 : ∀ (D : Finset V), z ∈ D → b₂ ∈ D →
                        (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v) ⊆ T ∪ (S_W \ Nb2) := by
                      intro D hzD hb₂D v hv
                      have hvno := (Finset.mem_filter.mp hv).2
                      have hvz : v ≠ z := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2 (h ▸ hzD)
                      by_cases hvW : v ∈ W
                      · exact False.elim (hvno z hzD (hnotAllZ v hvW).symm)
                      · by_cases hvSW : v ∈ S_W
                        · by_cases hvNb2 : v ∈ Nb2
                          · exact False.elim (hvno b₂ hb₂D ((G.mem_neighborFinset b₂ v).mp (Finset.mem_erase.mp hvNb2).2))
                          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvSW, hvNb2⟩)
                        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩,
                            fun h => (Finset.mem_union.mp h).elim hvW hvSW⟩)
                    -- Find x ∈ Tn covering S_W \ Nb2 (at most 1 vertex m₁ ∈ Nb1)
                    have hex_x_cov : ∃ x ∈ Tn, ∀ w ∈ S_W \ Nb2, G.Adj x w := by
                      by_cases hNb2_all : (S_W \ Nb2).card = 0
                      · obtain ⟨x, hxTn⟩ := Finset.card_pos.mp (by omega : 0 < Tn.card)
                        exact ⟨x, hxTn, fun w hw => by
                          rw [Finset.card_eq_zero] at hNb2_all; rw [hNb2_all] at hw
                          exact False.elim (Finset.notMem_empty w hw)⟩
                      · have hsd : (S_W \ Nb2).card = S_W.card - Nb2.card := by
                          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hNb2_sub]
                        have hdiff1 : (S_W \ Nb2).card = 1 := by omega
                        obtain ⟨m₁, hm₁_sing⟩ := Finset.card_eq_one.mp hdiff1
                        have hm₁_mem : m₁ ∈ S_W \ Nb2 := hm₁_sing ▸ Finset.mem_singleton_self m₁
                        have hm₁SW : m₁ ∈ S_W := (Finset.mem_sdiff.mp hm₁_mem).1
                        have hm₁_ne_m₀ : m₁ ≠ m₀ := fun h => (Finset.mem_sdiff.mp hm₁_mem).2 (h ▸ hm₀_Nb2)
                        have hm₁Nb1 : m₁ ∈ Nb1 := by
                          by_contra hnot
                          have : m₁ ∈ M := Finset.mem_sdiff.mpr ⟨hm₁SW, hnot⟩
                          rw [hM_sing, Finset.mem_singleton] at this; exact hm₁_ne_m₀ this
                        have hRT_m1_lt : (RT m₁).card < Tn.card := by
                          by_cases hm₁U1 : m₁ ∈ U1
                          · have := (Finset.mem_filter.mp hm₁U1).2; omega
                          · have hm₁U2 : m₁ ∈ U2 := Finset.mem_sdiff.mpr ⟨hm₁Nb1, hm₁U1⟩
                            have hU2_pos : 1 ≤ U2.card := Finset.card_pos.mpr ⟨m₁, hm₁U2⟩
                            have h2 := hU2_RT2 m₁ hm₁U2
                            omega
                        have hTn_sdiff_pos : 0 < (Tn \ RT m₁).card := by
                          have h1 : (RT m₁ ∩ Tn).card ≤ (RT m₁).card := Finset.card_le_card Finset.inter_subset_left
                          rw [Finset.card_sdiff]; omega
                        obtain ⟨x, hx⟩ := Finset.card_pos.mp hTn_sdiff_pos
                        have hxTn : x ∈ Tn := (Finset.mem_sdiff.mp hx).1
                        have hxT : x ∈ T := (Finset.mem_filter.mp hxTn).1
                        have hx_adj_m1 : G.Adj x m₁ := by
                          by_contra hna
                          exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨hxT, fun h => hna h.symm⟩)
                        exact ⟨x, hxTn, fun w hw => by
                          rw [hm₁_sing, Finset.mem_singleton] at hw; exact hw ▸ hx_adj_m1⟩
                    obtain ⟨x, hxTn, hx_cov⟩ := hex_x_cov
                    have hxT : x ∈ T := (Finset.mem_filter.mp hxTn).1
                    have hx_Nb1_ge : 4 ≤ (G.neighborFinset x ∩ Nb1).card := by
                      have hdiff : (Nb1 \ G.neighborFinset x).card = Nb1.card - (G.neighborFinset x ∩ Nb1).card := by
                        rw [Finset.card_sdiff]
                      have := hmiss2 x hxT; omega
                    have hx_Nb2_pos : 0 < (G.neighborFinset x ∩ Nb2).card := by
                      have hsub : (G.neighborFinset x ∩ Nb1) ∪ Nb2 ⊆ S_W :=
                        Finset.union_subset (Finset.inter_subset_right.trans hNb1_sub) hNb2_sub
                      have hu := Finset.card_union_add_card_inter (G.neighborFinset x ∩ Nb1) Nb2
                      have hle := Finset.card_le_card hsub
                      have hinter_sub : (G.neighborFinset x ∩ Nb1) ∩ Nb2 ⊆ G.neighborFinset x ∩ Nb2 := fun u hu =>
                        Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hu).1).1, (Finset.mem_inter.mp hu).2⟩
                      have := Finset.card_le_card hinter_sub
                      omega
                    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hx_Nb2_pos
                    have hu₀Nb2 : u₀ ∈ Nb2 := (Finset.mem_inter.mp hu₀).2
                    have hxu₀ : G.Adj x u₀ := (G.mem_neighborFinset x u₀).mp (Finset.mem_inter.mp hu₀).1
                    let D : Finset V := insert x (insert z (insert b₂ {u₀}))
                    have hD_card : D.card ≤ 4 := by
                      calc D.card ≤ (insert z (insert b₂ ({u₀} : Finset V))).card + 1 := Finset.card_insert_le _ _
                        _ ≤ (insert b₂ ({u₀} : Finset V)).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
                        _ ≤ ({u₀} : Finset V).card + 1 + 1 + 1 := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
                        _ = 4 := by simp
                    have hD_conn : (G.induce (D : Set V)).Connected :=
                      connected_insert_of_adj G (insert z (insert b₂ {u₀}))
                        (connected_insert_of_adj G (insert b₂ {u₀})
                          (connected_insert_star G b₂ {u₀} fun u hu => by
                            rw [Finset.mem_singleton.mp hu]; exact (G.mem_neighborFinset b₂ u₀).mp (Finset.mem_erase.mp hu₀Nb2).2)
                          z b₂ (Finset.mem_insert_self _ _) (hnotAllZ b₂ hb₂W))
                        x u₀ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) hxu₀.symm
                    let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
                    have hR_empty : R = ∅ := by
                      rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
                      have hTM := hR_sub_Nb2 D (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
                        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) hv
                      rcases Finset.mem_union.mp hTM with hvT | hvM2
                      · have hvx : v ≠ x := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2 (h ▸ Finset.mem_insert_self _ _)
                        have hvN := hTn_dom x hxTn (Finset.mem_erase.mpr ⟨hvx, hvT⟩)
                        exact (Finset.mem_filter.mp hv).2 x (Finset.mem_insert_self _ _)
                          ((G.mem_neighborFinset x v).mp hvN)
                      · exact (Finset.mem_filter.mp hv).2 x (Finset.mem_insert_self _ _) (hx_cov v hvM2)
                    have habs := cds_absorption G hConn D ⟨x, Finset.mem_insert_self _ _⟩ hD_conn
                    have hR0 : R.card = 0 := by rw [hR_empty, Finset.card_empty]
                    have h2s_le : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
                    exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s_le).trans habs
    linarith

/-- **`a = 0` (`|S| = s - 1`) small-`Δ` engine lowered to `7 ≤ s` (0 sorry)**:
Tightens the miss bound for `v ∈ R` from `≤ Δ` to `≤ Δ - 1` whenever `2 ≤ Δ ≤ 4`
(either `|I2| = 1` forces `N(z) = W1` so `¬ G.Adj z v`, or `|I2| ≥ 2` forces `|fib i| ≤ Δ`),
closing `Δ ∈ {1, 2, 3, 4}` for all `7 ≤ s`. -/
lemma delZ_smallDelta_a0_s7 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) {s Δ : ℕ} (hs : 7 ≤ s) (hΔ1 : 1 ≤ Δ) (hΔ4 : Δ ≤ 4)
    (hn : Fintype.card V = 2 * s + Δ)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hdz : G.degree z < s)
    (hLs : Ls G < 2 * (s : ℝ))
    (S : Finset V) (hzS : z ∉ S) (hScard : S.card = s - 1)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin s)
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    IsTraceable G := by
  classical
  let fib : Fin s → Finset V := fun i =>
    Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = i)
  have hfib_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin s)) fib := by
    intro i _ j _ hij; change Disjoint (fib i) (fib j); rw [Finset.disjoint_left]
    intro w hw1 hw2; simp only [fib, mem_filter, mem_univ, true_and] at hw1 hw2
    exact hij (hw1.choose_spec.symm.trans hw2.choose_spec)
  have hfib_ne : ∀ i : Fin s, 1 ≤ (fib i).card := fun i => by
    obtain ⟨u, hu⟩ := hf i; exact card_pos.mpr ⟨u.1, mem_filter.mpr ⟨mem_univ u.1, u.2, hu⟩⟩
  have hunion_eq : (Finset.univ.biUnion fib) ∪ insert z S = Finset.univ := by
    ext w; simp only [mem_union, mem_biUnion, mem_univ, true_and, mem_insert, iff_true]
    by_cases hwz : w = z
    · exact Or.inr (Or.inl hwz)
    · by_cases hwS : w ∈ S
      · exact Or.inr (Or.inr hwS)
      · exact Or.inl ⟨f ⟨w, hwz, hwS⟩, mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩, rfl⟩⟩
  have hdisj_zS : Disjoint (Finset.univ.biUnion fib) (insert z S) := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    simp only [mem_biUnion, mem_univ, true_and, fib, mem_filter] at hw1
    obtain ⟨_, ⟨hwz, hwS⟩, _⟩ := hw1
    rcases mem_insert.mp hw2 with hweq | hwS'
    · exact hwz hweq
    · exact hwS hwS'
  have hsum_fib : ∑ i : Fin s, (fib i).card = s + Δ := by
    have h := congrArg Finset.card hunion_eq
    rw [card_union_of_disjoint hdisj_zS, card_biUnion hfib_disj, card_insert_of_notMem hzS, card_univ] at h
    omega
  let I1 : Finset (Fin s) := Finset.univ.filter (fun i => (fib i).card = 1)
  let I2 : Finset (Fin s) := Finset.univ.filter (fun i => 2 ≤ (fib i).card)
  have hI_disj : Disjoint I1 I2 := by
    rw [Finset.disjoint_left]; intro i h1 h2; simp only [I1, I2, mem_filter] at h1 h2; omega
  have hI_un : I1 ∪ I2 = Finset.univ := by
    ext i; simp only [mem_union, I1, I2, mem_filter, mem_univ, true_and, iff_true]
    have := hfib_ne i; omega
  have hI_part : I1.card + I2.card = s := by
    have := congrArg Finset.card hI_un
    rw [card_union_of_disjoint hI_disj, card_univ, Fintype.card_fin] at this; exact this
  let W1 : Finset V := I1.biUnion fib
  let R : Finset V := I2.biUnion fib
  have hW1_card : W1.card = I1.card := by
    rw [card_biUnion (hfib_disj.subset (subset_univ _))]
    calc ∑ i ∈ I1, (fib i).card = ∑ _i ∈ I1, 1 := Finset.sum_congr rfl fun i hi => (mem_filter.mp hi).2
      _ = I1.card := by rw [sum_const, smul_eq_mul, mul_one]
  have hR_ge : 2 * I2.card ≤ R.card := by
    rw [card_biUnion (hfib_disj.subset (subset_univ _))]
    calc 2 * I2.card = ∑ _i ∈ I2, 2 := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ i ∈ I2, (fib i).card := Finset.sum_le_sum fun i hi => (mem_filter.mp hi).2
  have hW1_R_sum : W1.card + R.card = s + Δ := by
    rw [card_biUnion (hfib_disj.subset (subset_univ _)), card_biUnion (hfib_disj.subset (subset_univ _)),
        ← Finset.sum_union hI_disj, hI_un]; exact hsum_fib
  have hR_le : R.card ≤ 2 * Δ := by omega
  have hW1_ne : W1.Nonempty := card_pos.mp (by omega)
  have hfib_le : ∀ i : Fin s, (fib i).card ≤ Δ + 1 := by
    intro i
    have hother : s - 1 ≤ ∑ j ∈ Finset.univ.erase i, (fib j).card := by
      calc s - 1 = ∑ _j ∈ Finset.univ.erase i, 1 := by
            rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        _ ≤ _ := Finset.sum_le_sum fun j _ => hfib_ne j
    have hsplit := Finset.add_sum_erase Finset.univ (fun j => (fib j).card) (mem_univ i)
    have htot : (fib i).card + ∑ j ∈ Finset.univ.erase i, (fib j).card = s + Δ := by
      rw [hsplit]; exact hsum_fib
    omega
  have hw1_full : ∀ w ∈ W1, ∀ u ∈ insert z S, G.Adj w u := by
    intro w hw
    simp only [W1, mem_biUnion, I1, mem_filter, mem_univ, true_and] at hw
    obtain ⟨i, hi1, hwi⟩ := hw; obtain ⟨⟨hwz, hwS⟩, hfw⟩ := (mem_filter.mp hwi).2
    have hsub : G.neighborFinset w ⊆ insert z S := fun x hx => by
      have hadj : G.Adj w x := (G.mem_neighborFinset w x).mp hx
      by_cases hxz : x = z
      · rw [hxz]; exact mem_insert_self z S
      · by_cases hxS : x ∈ S
        · exact mem_insert_of_mem hxS
        · exfalso
          have hxi : x ∈ fib i := mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨w, hwz, hwS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfw⟩
          have hpair : ({w, x} : Finset V) ⊆ fib i := fun y hy => by
            rcases mem_insert.mp hy with hyeq | hy'
            · rw [hyeq]; exact hwi
            · rw [mem_singleton.mp hy']; exact hxi
          have := card_le_card hpair; rw [card_pair hadj.ne] at this; omega
    have hcard_eq : (G.neighborFinset w).card = (insert z S).card := by
      have h1 := card_le_card hsub; have h2 := hrest w hwz
      rw [← G.card_neighborFinset_eq_degree] at h2; rw [card_insert_of_notMem hzS] at h1 ⊢; omega
    have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
    intro u hu; rw [← heq] at hu; exact (G.mem_neighborFinset w u).mp hu
  have hR_degS : ∀ v ∈ R, s - Δ - 1 ≤ (G.neighborFinset v ∩ S).card := by
    intro v hv
    simp only [R, mem_biUnion, I2, mem_filter, mem_univ, true_and] at hv
    obtain ⟨i, _, hvi⟩ := hv; obtain ⟨⟨hvz, hvS⟩, hfv⟩ := (mem_filter.mp hvi).2
    have hsub : G.neighborFinset v ⊆ ((fib i).erase v) ∪ insert z (G.neighborFinset v ∩ S) := fun x hx => by
      have hadj : G.Adj v x := (G.mem_neighborFinset v x).mp hx
      by_cases hxz : x = z
      · rw [hxz]; exact mem_union_right _ (mem_insert_self z _)
      · by_cases hxS : x ∈ S
        · exact mem_union_right _ (mem_insert_of_mem (mem_inter.mpr ⟨hx, hxS⟩))
        · refine mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm, ?_⟩)
          exact mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨v, hvz, hvS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfv⟩
    have hdeg := hrest v hvz; rw [← G.card_neighborFinset_eq_degree] at hdeg
    have hle := card_le_card hsub; have h1 := card_union_le ((fib i).erase v) (insert z (G.neighborFinset v ∩ S))
    have h2 := card_insert_le (a := z) (s := G.neighborFinset v ∩ S); rw [card_erase_of_mem hvi] at h1
    have h3 := hfib_le i; omega
  by_cases hΔeq1 : Δ = 1
  · have hsum2 : (∑ i ∈ I1, (fib i).card) + (∑ i ∈ I2, (fib i).card) = s + Δ := by
      rw [← Finset.sum_union hI_disj, hI_un]; exact hsum_fib
    have h1 : (∑ i ∈ I1, (fib i).card) = I1.card := by
      have hh : (∑ i ∈ I1, (fib i).card) = ∑ _i ∈ I1, (1:ℕ) :=
        Finset.sum_congr rfl fun i hi => (mem_filter.mp hi).2
      rw [hh, Finset.sum_const, smul_eq_mul, mul_one]
    have h2 : (∑ i ∈ I2, (fib i).card) = 2 * I2.card := by
      have hle : (∑ i ∈ I2, (fib i).card) ≤ ∑ _i ∈ I2, (2:ℕ) :=
        Finset.sum_le_sum fun i hi => by have hl := hfib_le i; omega
      have hge : (∑ _i ∈ I2, (2:ℕ)) ≤ ∑ i ∈ I2, (fib i).card :=
        Finset.sum_le_sum fun i hi => (mem_filter.mp hi).2
      have e1 : (∑ _i ∈ I2, (2:ℕ)) = 2 * I2.card := by
        rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      omega
    have hkey : I1.card + 2 * I2.card = s + Δ := by rw [← h1, ← h2]; exact hsum2
    have hk2 : I1.card + 2 * I2.card = I1.card + (I2.card + Δ) := by
      rw [hkey, ← Nat.add_assoc, hI_part]
    have hcancel : 2 * I2.card = I2.card + Δ := Nat.add_left_cancel hk2
    have hI2_1 : I2.card = 1 := by omega
    have hR_2 : R.card = 2 := by omega
    have hW1_eq : W1.card = s - 1 := by omega
    obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hI2_1
    have hR_fib : R = fib i0 := by dsimp only [R]; rw [hi0, Finset.singleton_biUnion]
    obtain ⟨rx, ry, hrxry, hR_pair⟩ := Finset.card_eq_two.mp hR_2
    have hrx_R : rx ∈ R := by rw [hR_pair]; simp
    have hry_R : ry ∈ R := by rw [hR_pair]; simp
    have hNz_eq : G.neighborFinset z = W1 := by
      have hsub : W1 ⊆ G.neighborFinset z := fun w hw => (G.mem_neighborFinset z w).mpr (hw1_full w hw z (mem_insert_self z S)).symm
      have hle := card_le_card hsub; rw [G.card_neighborFinset_eq_degree] at hle
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [G.card_neighborFinset_eq_degree]; omega)).symm
    have hrz_not : ∀ r ∈ R, ¬ G.Adj z r := fun r hr hadj => by
      have hrW : r ∈ W1 := hNz_eq ▸ (G.mem_neighborFinset z r).mpr hadj
      simp only [W1, R, mem_biUnion] at hrW hr
      obtain ⟨i1, hi1, hr1⟩ := hrW; obtain ⟨i2, hi2, hr2⟩ := hr
      have hne : i1 ≠ i2 := fun h => (Finset.disjoint_left.mp hI_disj) hi1 (h ▸ hi2)
      exact (Finset.disjoint_left.mp (hfib_disj (mem_univ i1) (mem_univ i2) hne)) hr1 hr2
    have hR_full : ∀ r ∈ R, G.neighborFinset r = (R.erase r) ∪ S := by
      intro r hr
      have hri : r ∈ fib i0 := hR_fib ▸ hr
      obtain ⟨⟨hrz, hrS⟩, hfr⟩ := (mem_filter.mp hri).2
      have hsub : G.neighborFinset r ⊆ (R.erase r) ∪ S := fun x hx => by
        have hadj : G.Adj r x := (G.mem_neighborFinset r x).mp hx
        by_cases hxz : x = z
        · exact absurd (hxz ▸ hadj).symm (hrz_not r hr)
        · by_cases hxS : x ∈ S
          · exact mem_union_right _ hxS
          · refine mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm, ?_⟩)
            rw [hR_fib]; exact mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨r, hrz, hrS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfr⟩
      have hdisjRS : Disjoint (R.erase r) S := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        have hxR : x ∈ R := (mem_erase.mp hx1).2
        simp only [R, mem_biUnion, fib, mem_filter] at hxR
        obtain ⟨_, _, _, ⟨_, hnS⟩, _⟩ := hxR; exact hnS hx2
      have hdeg := hrest r hrz; rw [← G.card_neighborFinset_eq_degree] at hdeg
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [card_union_of_disjoint hdisjRS, card_erase_of_mem hr]; omega
    have hadj_rxry : G.Adj rx ry := by
      have : ry ∈ (R.erase rx) ∪ S := mem_union_left _ (mem_erase.mpr ⟨hrxry.symm, hry_R⟩)
      rw [← hR_full rx hrx_R] at this; exact (G.mem_neighborFinset rx ry).mp this
    have hadj_ryS : ∀ x ∈ S, G.Adj ry x := fun x hx => by
      have : x ∈ (R.erase ry) ∪ S := mem_union_right _ hx
      rw [← hR_full ry hry_R] at this; exact (G.mem_neighborFinset ry x).mp this
    have hdisjSW1 : Disjoint S W1 := by
      rw [Finset.disjoint_left]; intro x hxS hxW
      simp only [W1, mem_biUnion, fib, mem_filter] at hxW
      obtain ⟨_, _, _, ⟨_, hnS⟩, _⟩ := hxW; exact hnS hxS
    have hore_SW1 : ∀ x ∈ S, ∀ y ∈ W1, ¬ G.Adj x y → (s - 1) + 1 ≤ (G.neighborFinset x ∩ W1).card + (G.neighborFinset y ∩ S).card :=
      fun x hx y hy hna => absurd (hw1_full y hy x (mem_insert_of_mem hx)).symm hna
    obtain ⟨fx, fy, hfx_inj, hfy_inj, hfx_S, hfy_W1, hs1, hs2⟩ :=
      bipartite_hamCycle_of_ore G S W1 hdisjSW1 (k := s - 1) (by omega) hScard hW1_eq hore_SW1
    obtain ⟨P, hP0, hPl, hPSW⟩ := bipartiteCycle_path_xy G S W1 hdisjSW1 (by omega) fx fy hfx_inj hfy_inj hfx_S hfy_W1 hs1 hs2 ⟨0, by omega⟩
    have hrx_not : ∀ v ∈ S ∪ W1, v ≠ rx := fun v hv h => by
      rcases mem_union.mp hv with hS | hW
      · simp only [R, mem_biUnion, fib, mem_filter] at hrx_R
        obtain ⟨_, _, _, ⟨_, hnS⟩, _⟩ := hrx_R; exact hnS (h ▸ hS)
      · simp only [W1, R, mem_biUnion] at hW hrx_R
        obtain ⟨i1, hi1, hr1⟩ := hW; obtain ⟨i2, hi2, hr2⟩ := hrx_R
        exact (Finset.disjoint_left.mp (hfib_disj (mem_univ i1) (mem_univ i2) (fun he => (Finset.disjoint_left.mp hI_disj) hi1 (he ▸ hi2)))) (h ▸ hr1) hr2
    have hry_not : ∀ v ∈ S ∪ W1, v ≠ ry := fun v hv h => by
      rcases mem_union.mp hv with hS | hW
      · simp only [R, mem_biUnion, fib, mem_filter] at hry_R
        obtain ⟨_, _, _, ⟨_, hnS⟩, _⟩ := hry_R; exact hnS (h ▸ hS)
      · simp only [W1, R, mem_biUnion] at hW hry_R
        obtain ⟨i1, hi1, hr1⟩ := hW; obtain ⟨i2, hi2, hr2⟩ := hry_R
        exact (Finset.disjoint_left.mp (hfib_disj (mem_univ i1) (mem_univ i2) (fun he => (Finset.disjoint_left.mp hI_disj) hi1 (he ▸ hi2)))) (h ▸ hr1) hr2
    have hz_not : ∀ v ∈ S ∪ W1, v ≠ z := fun v hv h => by
      rcases mem_union.mp hv with hS | hW
      · exact hzS (h ▸ hS)
      · simp only [W1, mem_biUnion, fib, mem_filter] at hW
        obtain ⟨_, _, _, ⟨hz, _⟩, _⟩ := hW; exact hz h
    let Q1 := P.consHead ry (fun i => hry_not _ (hPSW i)) (by rw [hP0]; exact hadj_ryS _ (hfx_S _))
    let Q2 := Q1.consHead rx (fun i => by
      dsimp only [Q1, PathVec.consHead]; split_ifs; exact hrxry.symm; exact hrx_not _ (hPSW _))
      (by dsimp only [Q1, PathVec.consHead]; simp; exact hadj_rxry)
    have hQ2l : Q2.f (Fin.last _) = P.f (Fin.last _) := by
      dsimp only [Q2, Q1, PathVec.consHead]
      have h1 : ¬ ((Fin.last (2 * (s - 1) - 1 + 1 + 1)).1 = 0) := by simp
      have h2 : ¬ ((Fin.last (2 * (s - 1) - 1 + 1 + 1)).1 - 1 = 0) := by simp
      simp only [h1, h2, ↓reduceDIte]; congr 1
    let Q3 := Q2.snocTail z (fun i => by
      dsimp only [Q2, Q1, PathVec.consHead]; split_ifs
      · exact fun h => by simp only [R, mem_biUnion, fib, mem_filter] at hrx_R; obtain ⟨_, _, _, ⟨hz, _⟩, _⟩ := hrx_R; exact hz h
      · exact fun h => by simp only [R, mem_biUnion, fib, mem_filter] at hry_R; obtain ⟨_, _, _, ⟨hz, _⟩, _⟩ := hry_R; exact hz h
      · exact hz_not _ (hPSW _))
      (by rw [hQ2l, hPl]; exact hw1_full _ (hfy_W1 _) z (mem_insert_self z S))
    exact isTraceable_of_pathVec_card G Q3 (by omega)
  · exfalso
    -- Tight miss bound: every v ∈ R actually misses ≤ Δ - 1 vertices of S!
    have hR_degS_tight : ∀ v ∈ R, s - Δ ≤ (G.neighborFinset v ∩ S).card := by
      intro v hv
      have hI2_pos : 1 ≤ I2.card := by
        by_contra h0
        have hI2_eq0 : I2.card = 0 := by omega
        have hI2_emp : I2 = ∅ := Finset.card_eq_zero.mp hI2_eq0
        have hR0 : R.card = 0 := by simp [R, hI2_emp]
        omega
      simp only [R, mem_biUnion, I2, mem_filter, mem_univ, true_and] at hv
      obtain ⟨i, hi2, hvi⟩ := hv; obtain ⟨⟨hvz, hvS⟩, hfv⟩ := (mem_filter.mp hvi).2
      by_cases hI2_one : I2.card = 1
      · -- |I2| = 1 ⇒ |W1| = s - 1 ⇒ N(z) = W1 ⇒ ¬ G.Adj v z ⇒ deg_S(v) ≥ s - Δ!
        have hW1_eq : W1.card = s - 1 := by omega
        have hNz_eq : G.neighborFinset z = W1 := by
          have hsub : W1 ⊆ G.neighborFinset z := fun w hw =>
            (G.mem_neighborFinset z w).mpr (hw1_full w hw z (mem_insert_self z S)).symm
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [G.card_neighborFinset_eq_degree]; omega)).symm
        have hvz_not : ¬ G.Adj v z := fun hadj => by
          have hvW : v ∈ W1 := hNz_eq ▸ (G.mem_neighborFinset z v).mpr hadj.symm
          simp only [W1, mem_biUnion] at hvW
          obtain ⟨j, hj1, hvj⟩ := hvW
          have hiI2 : i ∈ I2 := mem_filter.mpr ⟨mem_univ i, hi2⟩
          have hne : j ≠ i := fun h => (Finset.disjoint_left.mp hI_disj) hj1 (h ▸ hiI2)
          exact (Finset.disjoint_left.mp (hfib_disj (mem_univ j) (mem_univ i) hne)) hvj hvi
        have hsub : G.neighborFinset v ⊆ ((fib i).erase v) ∪ (G.neighborFinset v ∩ S) := fun x hx => by
          have hadj : G.Adj v x := (G.mem_neighborFinset v x).mp hx
          by_cases hxz : x = z
          · exact False.elim (hvz_not (hxz ▸ hadj))
          · by_cases hxS : x ∈ S
            · exact mem_union_right _ (mem_inter.mpr ⟨hx, hxS⟩)
            · refine mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm, ?_⟩)
              exact mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨v, hvz, hvS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfv⟩
        have hdeg := hrest v hvz; rw [← G.card_neighborFinset_eq_degree] at hdeg
        have hle := (card_le_card hsub).trans (card_union_le _ _)
        rw [card_erase_of_mem hvi] at hle
        have h3 := hfib_le i; omega
      · -- 2 ≤ |I2| ⇒ every i ∈ I2 has (fib i).card ≤ Δ ⇒ deg_S(v) ≥ s - Δ!
        have hiI2 : i ∈ I2 := mem_filter.mpr ⟨mem_univ i, hi2⟩
        obtain ⟨j, hj_er⟩ := card_pos.mp (by rw [card_erase_of_mem hiI2]; omega : 0 < (I2.erase i).card)
        have hji : j ≠ i := (mem_erase.mp hj_er).1
        have hj2 : 2 ≤ (fib j).card := (mem_filter.mp (mem_erase.mp hj_er).2).2
        have hother : s ≤ ∑ k ∈ Finset.univ.erase i, (fib k).card := by
          have hj_in : j ∈ Finset.univ.erase i := mem_erase.mpr ⟨hji, mem_univ j⟩
          have hsp := Finset.add_sum_erase (Finset.univ.erase i) (fun k => (fib k).card) hj_in
          have hrest_ge : s - 2 ≤ ∑ k ∈ (Finset.univ.erase i).erase j, (fib k).card := by
            calc s - 2 = ∑ _k ∈ (Finset.univ.erase i).erase j, 1 := by
                  rw [sum_const, card_erase_of_mem hj_in, card_erase_of_mem (mem_univ i),
                      card_univ, Fintype.card_fin, smul_eq_mul, mul_one]; omega
              _ ≤ _ := Finset.sum_le_sum fun k _ => hfib_ne k
          omega
        have hsplit := Finset.add_sum_erase Finset.univ (fun k => (fib k).card) (mem_univ i)
        have hfib_i_le : (fib i).card ≤ Δ := by omega
        have hsub : G.neighborFinset v ⊆ ((fib i).erase v) ∪ insert z (G.neighborFinset v ∩ S) := fun x hx => by
          have hadj : G.Adj v x := (G.mem_neighborFinset v x).mp hx
          by_cases hxz : x = z
          · rw [hxz]; exact mem_union_right _ (mem_insert_self z _)
          · by_cases hxS : x ∈ S
            · exact mem_union_right _ (mem_insert_of_mem (mem_inter.mpr ⟨hx, hxS⟩))
            · refine mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm, ?_⟩)
              exact mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨v, hvz, hvS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfv⟩
        have hdeg := hrest v hvz; rw [← G.card_neighborFinset_eq_degree] at hdeg
        have hle := card_le_card hsub; have h1 := card_union_le ((fib i).erase v) (insert z (G.neighborFinset v ∩ S))
        have h2 := card_insert_le (a := z) (s := G.neighborFinset v ∩ S); rw [card_erase_of_mem hvi] at h1
        omega
    have hmiss_tight : ∀ v ∈ R, (S.filter (fun a => ¬ G.Adj a v)).card ≤ Δ - 1 := by
      intro v hv; have h1 := hR_degS_tight v hv
      have h2 : S.filter (fun a => G.Adj a v) = G.neighborFinset v ∩ S := by
        ext a; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
      have h3 := Finset.card_filter_add_card_filter_not (s := S) (p := fun a => G.Adj a v)
      rw [h2] at h3; omega
    obtain ⟨w1, hw1⟩ := hW1_ne
    have hdom_all : ∀ (X : Finset V), X.Nonempty → X ⊆ S → X.card + (R.filter (fun v => ∀ x ∈ X, ¬ G.Adj x v)).card + 1 ≤ Δ → False := by
      intro X hXne hXS hbound
      let M := R.filter (fun v => ∀ x ∈ X, ¬ G.Adj x v)
      have hMc : M.card = (R.filter (fun v => ∀ x ∈ X, ¬ G.Adj x v)).card := rfl
      have hpick_ex : ∀ v ∈ M, ∃ y ∈ S, G.Adj v y := fun v hv => by
        have hpos : 0 < (G.neighborFinset v ∩ S).card := by have := hR_degS v (mem_filter.mp hv).1; omega
        obtain ⟨y, hy⟩ := card_pos.mp hpos
        exact ⟨y, (mem_inter.mp hy).2, (G.mem_neighborFinset v y).mp (mem_inter.mp hy).1⟩
      obtain ⟨x0, hx0⟩ := hXne
      let pick : V → V := fun v => if h : v ∈ M then (hpick_ex v h).choose else x0
      let D : Finset V := insert w1 (X ∪ M.image pick)
      have hD_card : D.card ≤ Δ := by
        have h1 := card_insert_le (a := w1) (s := X ∪ M.image pick)
        have h2 := card_union_le X (M.image pick)
        have h3 := card_image_le (s := M) (f := pick)
        dsimp only [D]; omega
      have hD_conn : IsConnectedSet G D := by
        have h0 : IsConnectedSet G ({w1} : Finset V) := ⟨⟨w1, mem_singleton_self w1⟩, fun a ha b hb => by
          rw [mem_singleton.mp ha, mem_singleton.mp hb]; exact rIn_refl G _ (mem_singleton_self w1)⟩
        have hun := isConnectedSet_union_of_each_adj G h0 (E := X ∪ M.image pick) fun e he => by
          have heS : e ∈ S := by
            rcases mem_union.mp he with heX | heM
            · exact hXS heX
            · obtain ⟨v, hvM, rfl⟩ := mem_image.mp heM
              dsimp only [pick]; rw [dif_pos hvM]; exact (hpick_ex v hvM).choose_spec.1
          exact ⟨w1, mem_singleton_self w1, Or.inr (hw1_full w1 hw1 e (mem_insert_of_mem heS)).symm⟩
        convert hun using 1; ext a; simp [D]
      have hD_dom : IsDomSet G D := by
        intro v
        by_cases hvz : v = z
        · exact ⟨w1, mem_insert_self w1 _, by rw [hvz]; exact mem_insert_of_mem ((G.mem_neighborFinset z w1).mpr (hw1_full w1 hw1 z (mem_insert_self z S)).symm)⟩
        · by_cases hvS : v ∈ S
          · exact ⟨w1, mem_insert_self w1 _, mem_insert_of_mem ((G.mem_neighborFinset v w1).mpr (hw1_full w1 hw1 v (mem_insert_of_mem hvS)).symm)⟩
          · have hvin : v ∈ W1 ∪ R := by
              have hfib : v ∈ Finset.univ.biUnion fib := by
                have := hunion_eq ▸ mem_univ v
                rcases mem_union.mp this with h1 | h2
                · exact h1
                · exfalso; rcases mem_insert.mp h2 with hveq | hS; exact hvz hveq; exact hvS hS
              obtain ⟨i, _, hvi⟩ := mem_biUnion.mp hfib
              by_cases h1 : (fib i).card = 1
              · exact mem_union_left _ (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, h1⟩, hvi⟩)
              · have := hfib_ne i
                exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, by omega⟩, hvi⟩)
            rcases mem_union.mp hvin with hvW1 | hvR
            · exact ⟨x0, mem_insert_of_mem (mem_union_left _ hx0),
                mem_insert_of_mem ((G.mem_neighborFinset v x0).mpr (hw1_full v hvW1 x0 (mem_insert_of_mem (hXS hx0))))⟩
            · by_cases hex : ∃ x ∈ X, G.Adj x v
              · obtain ⟨x, hxX, hxv⟩ := hex
                exact ⟨x, mem_insert_of_mem (mem_union_left _ hxX), mem_insert_of_mem ((G.mem_neighborFinset v x).mpr hxv.symm)⟩
              · push Not at hex
                have hvM : v ∈ M := mem_filter.mpr ⟨hvR, hex⟩
                have hadj : G.Adj v (pick v) := by dsimp only [pick]; rw [dif_pos hvM]; exact (hpick_ex v hvM).choose_spec.2
                exact ⟨pick v, mem_insert_of_mem (mem_union_right _ (mem_image_of_mem pick hvM)),
                  mem_insert_of_mem ((G.mem_neighborFinset v _).mpr hadj)⟩
      have hls := ls_ge_of_cds G D hD_conn hD_dom
      have hle : (2 * s : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
        exact_mod_cast (show 2 * s ≤ Fintype.card V - D.card by omega)
      linarith
    rcases (show Δ = 2 ∨ Δ = 3 ∨ Δ = 4 by omega) with rfl | rfl | rfl
    · -- Δ = 2: r = 1, m = 0 ⇒ R.card * 1 ≤ 4 < 6 ≤ S.card!
      obtain ⟨x1, hx1S, hM0⟩ := exists_single_avg G S R (r := 1) (m := 0) hmiss_tight (by omega)
      have hM' : (R.filter (fun v => ∀ x ∈ ({x1} : Finset V), ¬ G.Adj x v)).card ≤ 0 := by
        convert hM0 using 2; ext v; simp
      exact hdom_all {x1} ⟨x1, mem_singleton_self x1⟩ (singleton_subset_iff.mpr hx1S) (by rw [card_singleton]; omega)
    · -- Δ = 3: r = 2, m = 0 ⇒ R.card * 2 ≤ 12 < 30 = 6 * 5 ≤ S.card * (S.card - 1)!
      obtain ⟨x1, hx1S, x2, hx2S, hne, hM0⟩ := exists_ordered_pair_avg G S S R (Subset.refl S) (r := 2) (m := 0) hmiss_tight (by
        have h1 : R.card * 2 ≤ 6 * 2 := Nat.mul_le_mul_right 2 hR_le
        have h2 : 6 * 5 ≤ S.card * (S.card - 1) := Nat.mul_le_mul (by omega) (by omega)
        omega)
      have hM' : (R.filter (fun v => ∀ x ∈ ({x1, x2} : Finset V), ¬ G.Adj x v)).card ≤ 0 := by
        convert hM0 using 2; ext v; simp [and_comm]
      exact hdom_all {x1, x2} ⟨x1, mem_insert_self x1 {x2}⟩ (insert_subset hx1S (singleton_subset_iff.mpr hx2S))
        (by rw [card_pair hne]; omega)
    · -- Δ = 4: r = 3, m = 1 ⇒ R.card * 6 ≤ 48 < 60 = 2 * (6 * 5) ≤ 2 * (S.card * (S.card - 1))!
      obtain ⟨x1, hx1S, x2, hx2S, hne, hM1⟩ := exists_ordered_pair_avg G S S R (Subset.refl S) (r := 3) (m := 1) hmiss_tight (by
        have h1 : R.card * 6 ≤ 8 * 6 := Nat.mul_le_mul_right 6 hR_le
        have h2 : 6 * 5 ≤ S.card * (S.card - 1) := Nat.mul_le_mul (by omega) (by omega)
        omega)
      have hM' : (R.filter (fun v => ∀ x ∈ ({x1, x2} : Finset V), ¬ G.Adj x v)).card ≤ 1 := by
        convert hM1 using 2; ext v; simp [and_comm]
      exact hdom_all {x1, x2} ⟨x1, mem_insert_self x1 {x2}⟩ (insert_subset hx1S (singleton_subset_iff.mpr hx2S))
        (by rw [card_pair hne]; omega)

/-- **`2 ≤ |S| ≤ s - 2` absurdity lowered to `7 ≤ s` (0 sorry)**:
For `8 ≤ s` delegates to `delZ_smallDelta_k_mid_absurd`; at `s = 7` the two tight points
(`k = 2, Δ = 4` and `k = 5, Δ = 4`) force all `17 - k ≥ 12` vertices outside `insert z S`
to be adjacent to `z`, contradicting `G.degree z < 7`. -/
lemma delZ_smallDelta_k_mid_absurd_s7 (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) {s Δ : ℕ} (hs : 7 ≤ s) (hΔ4 : Δ ≤ 4)
    (hn : Fintype.card V = 2 * s + Δ)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hdz : G.degree z < s)
    (S : Finset V) (hzS : z ∉ S) (hlo : 2 ≤ S.card) (hhi : S.card ≤ s - 2)
    (f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1))
    (hf : Function.Surjective f)
    (hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v) :
    False := by
  by_cases hs8 : 8 ≤ s
  · exact delZ_smallDelta_k_mid_absurd G z hs8 hΔ4 hn hrest S hzS hlo hhi f hf hno
  · have hs7 : s = 7 := by omega
    classical
    let k := S.card
    have hkc : k = S.card := rfl
    let fib : Fin (k + 1) → Finset V := fun i =>
      Finset.univ.filter (fun w => ∃ h : w ≠ z ∧ w ∉ S, f ⟨w, h⟩ = i)
    have hfib_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (k + 1))) fib := by
      intro i _ j _ hij; change Disjoint (fib i) (fib j); rw [Finset.disjoint_left]
      intro w hw1 hw2; simp only [fib, mem_filter, mem_univ, true_and] at hw1 hw2
      exact hij (hw1.choose_spec.symm.trans hw2.choose_spec)
    have hfib_lb : ∀ i : Fin (k + 1), s - k ≤ (fib i).card := fun i => by
      obtain ⟨u, hu⟩ := hf i
      have hui : u.1 ∈ fib i := mem_filter.mpr ⟨mem_univ u.1, u.2, hu⟩
      have hsub : G.neighborFinset u.1 ⊆ (fib i).erase u.1 ∪ insert z S := fun x hx => by
        have hadj := (G.mem_neighborFinset u.1 x).mp hx
        by_cases hxz : x = z
        · rw [hxz]; exact mem_union_right _ (mem_insert_self z S)
        · by_cases hxS : x ∈ S
          · exact mem_union_right _ (mem_insert_of_mem hxS)
          · refine mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm, ?_⟩)
            exact mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno u ⟨x, hxz, hxS⟩ hadj).symm.trans hu⟩
      have h1 := card_le_card hsub
      have h2 := card_union_le ((fib i).erase u.1) (insert z S)
      rw [card_erase_of_mem hui, card_insert_of_notMem hzS] at h2
      have hdeg := hrest u.1 u.2.1; rw [← G.card_neighborFinset_eq_degree] at hdeg
      omega
    have hdisj_zS : Disjoint (Finset.univ.biUnion fib) (insert z S) := by
      rw [Finset.disjoint_left]; intro w hw1 hw2
      simp only [mem_biUnion, mem_univ, true_and, fib, mem_filter] at hw1
      obtain ⟨_, ⟨hwz, hwS⟩, _⟩ := hw1
      rcases mem_insert.mp hw2 with hweq | hwS'
      · exact hwz hweq
      · exact hwS hwS'
    have hunion_eq : (Finset.univ.biUnion fib) ∪ insert z S = Finset.univ := by
      ext w; simp only [mem_union, mem_biUnion, mem_univ, true_and, mem_insert, iff_true]
      by_cases hwz : w = z
      · exact Or.inr (Or.inl hwz)
      · by_cases hwS : w ∈ S
        · exact Or.inr (Or.inr hwS)
        · exact Or.inl ⟨f ⟨w, hwz, hwS⟩, mem_filter.mpr ⟨mem_univ w, ⟨hwz, hwS⟩, rfl⟩⟩
    have hsum : ∑ i : Fin (k + 1), (fib i).card = 2 * s + Δ - 1 - k := by
      have h := congrArg Finset.card hunion_eq
      rw [card_union_of_disjoint hdisj_zS, card_biUnion hfib_disj, card_insert_of_notMem hzS, card_univ] at h
      omega
    have hmul : (k + 1) * (s - k) ≤ 2 * s + Δ - 1 - k := by
      calc (k + 1) * (s - k) = ∑ _i : Fin (k + 1), (s - k) := by
            rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ ∑ i : Fin (k + 1), (fib i).card := Finset.sum_le_sum fun i _ => hfib_lb i
        _ = 2 * s + Δ - 1 - k := hsum
    have hsum_eq : ∑ i : Fin (k + 1), (fib i).card = (k + 1) * (s - k) := by
      rw [hsum]
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with hk | hk | hk | hk <;>
        (rw [hk, hs7] at hmul ⊢; omega)
    have hfib_eq : ∀ i : Fin (k + 1), (fib i).card = s - k := by
      intro i
      have hlb := hfib_lb i
      by_contra hne
      have hgt : s - k + 1 ≤ (fib i).card := by omega
      have hsp := Finset.add_sum_erase Finset.univ (fun j => (fib j).card) (mem_univ i)
      have hrest_ge : k * (s - k) ≤ ∑ j ∈ Finset.univ.erase i, (fib j).card := by
        calc k * (s - k) = ∑ _j ∈ Finset.univ.erase i, (s - k) := by
              rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, smul_eq_mul]; simp
          _ ≤ ∑ j ∈ Finset.univ.erase i, (fib j).card := Finset.sum_le_sum fun j _ => hfib_lb j
      have : (k + 1) * (s - k) + 1 ≤ ∑ j : Fin (k + 1), (fib j).card := by
        rw [← hsp]; nlinarith
      omega
    -- Every w ∈ biUnion fib must be adjacent to z!
    have hbi_sub_Nz : Finset.univ.biUnion fib ⊆ G.neighborFinset z := by
      intro w hw
      simp only [mem_biUnion, mem_univ, true_and] at hw
      obtain ⟨i, hwi⟩ := hw
      obtain ⟨⟨hwz, hwS⟩, hfw⟩ := (mem_filter.mp hwi).2
      by_contra hnotz
      have hsub : G.neighborFinset w ⊆ (fib i).erase w ∪ S := fun x hx => by
        have hadj := (G.mem_neighborFinset w x).mp hx
        by_cases hxz : x = z
        · exact False.elim (hnotz ((G.mem_neighborFinset z w).mpr (hxz ▸ hadj).symm))
        · by_cases hxS : x ∈ S
          · exact mem_union_right _ hxS
          · refine mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm, ?_⟩)
            exact mem_filter.mpr ⟨mem_univ x, ⟨hxz, hxS⟩, (hno ⟨w, hwz, hwS⟩ ⟨x, hxz, hxS⟩ hadj).symm.trans hfw⟩
      have h1 := (card_le_card hsub).trans (card_union_le _ _)
      rw [card_erase_of_mem hwi, hfib_eq i] at h1
      have hdeg := hrest w hwz; rw [← G.card_neighborFinset_eq_degree] at hdeg
      omega
    have hle := card_le_card hbi_sub_Nz
    rw [card_biUnion hfib_disj, hsum, G.card_neighborFinset_eq_degree] at hle
    omega

/-- **Unconditional `n ∈ [2s+1, 2s+4]` closure for `8 ≤ s` (0 sorry)**:
Combines `delZ_close_2s1_to_2s4_s7` (1-tough `G - z`), `delZ_smallDelta_a0_s7` (`|S| = s - 1`),
and the existing `8 ≤ s` non-1-tough engines (`delZ_smallDelta_k1`, `delZ_smallDelta_k_mid_absurd`,
`delZ_smallDelta_a1`, `delZ_smallDelta_a2`). -/
theorem delZ_close_2s1_to_2s4_uncond_s8 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s : ℕ} (hs : 8 ≤ s)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hdz : G.degree z < s)
    (hn_lo : 2 * s + 1 ≤ Fintype.card V)
    (hn_hi : Fintype.card V ≤ 2 * s + 4)
    (hLs : Ls G < 2 * (s : ℝ)) :
    IsTraceable G := by
  by_cases htough : IsOneTough (G.induce {v : V | v ≠ z})
  · exact delZ_close_2s1_to_2s4_s7 G hConn z (by omega) hrest hdz hn_lo hn_hi htough hLs
  · set Δ := Fintype.card V - 2 * s with hΔ_def
    have hΔ1 : 1 ≤ Δ := by omega
    have hΔ4 : Δ ≤ 4 := by omega
    have hn_eq : Fintype.card V = 2 * s + Δ := by omega
    unfold IsOneTough at htough; push Not at htough
    obtain ⟨S', hS'_ne, f', hf', hno'⟩ := htough
    let S : Finset V := S'.map ⟨Subtype.val, Subtype.val_injective⟩
    have hzS : z ∉ S := fun h => by
      obtain ⟨⟨x, hx⟩, _, hxeq⟩ := mem_map.mp h; exact hx hxeq
    have hScard_eq : S.card = S'.card := card_map _
    have hS_ne : S.Nonempty := ⟨hS'_ne.choose.1, mem_map.mpr ⟨hS'_ne.choose, hS'_ne.choose_spec, rfl⟩⟩
    have hmem_S : ∀ w : V, (hw : w ≠ z) → (w ∈ S ↔ (⟨w, hw⟩ : {v : V | v ≠ z}) ∈ S') := fun w hw => by
      simp only [S, mem_map, Function.Embedding.coeFn_mk, Subtype.exists]
      exact ⟨fun ⟨a, ha, hmem, heq⟩ => by subst heq; exact hmem, fun h => ⟨w, hw, h, rfl⟩⟩
    let f : {w : V // w ≠ z ∧ w ∉ S} → Fin (S.card + 1) := fun w =>
      Fin.cast (by omega : S'.card + 1 = S.card + 1)
        (f' ⟨⟨w.1, w.2.1⟩, fun hm => w.2.2 ((hmem_S w.1 w.2.1).mpr hm)⟩)
    have hf : Function.Surjective f := fun i => by
      obtain ⟨⟨⟨v, hv⟩, hvS'⟩, hfv⟩ := hf' (Fin.cast (by omega : S.card + 1 = S'.card + 1) i)
      refine ⟨⟨v, hv, fun hm => hvS' ((hmem_S v hv).mp hm)⟩, ?_⟩
      dsimp only [f]; rw [hfv]; exact Fin.ext (by simp)
    have hno : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f u = f v := fun u v huv => by
      have heq := hno' ⟨⟨u.1, u.2.1⟩, fun hm => u.2.2 ((hmem_S u.1 u.2.1).mpr hm)⟩
        ⟨⟨v.1, v.2.1⟩, fun hm => v.2.2 ((hmem_S v.1 v.2.1).mpr hm)⟩ huv
      dsimp only [f]; rw [heq]
    have hS_ub : S.card ≤ s + 1 := by
      have hsurj_le : S.card + 1 ≤ Fintype.card V - 1 - S.card := by
        have hcard_dom : Fintype.card {w : V // w ≠ z ∧ w ∉ S} = Fintype.card V - 1 - S.card := by
          rw [Fintype.card_subtype]
          have heq : (Finset.univ.filter (fun w : V => w ≠ z ∧ w ∉ S)) = Finset.univ \ insert z S := by
            ext w; simp [mem_sdiff, mem_insert, not_or]
          rw [heq, Finset.card_sdiff_of_subset (subset_univ _), card_univ, card_insert_of_notMem hzS]; omega
        have hle := Fintype.card_le_of_surjective f hf
        rw [Fintype.card_fin, hcard_dom] at hle; exact hle
      omega
    by_cases hk1 : S.card = 1
    · let f2 : {w : V // w ≠ z ∧ w ∉ S} → Fin 2 := fun w => Fin.cast (by omega : S.card + 1 = 2) (f w)
      have hf2 : Function.Surjective f2 := fun i => by
        obtain ⟨w, hw⟩ := hf (Fin.cast (by omega : 2 = S.card + 1) i)
        exact ⟨w, by dsimp only [f2]; rw [hw]; exact Fin.ext (by simp)⟩
      have hno2 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f2 u = f2 v := fun u v huv => by
        dsimp only [f2]; rw [hno u v huv]
      exact delZ_smallDelta_k1 G hConn z hs hΔ1 hΔ4 hn_eq hrest hLs S hzS hk1 f2 hf2 hno2
    · by_cases hmid : S.card ≤ s - 2
      · exfalso
        exact delZ_smallDelta_k_mid_absurd G z hs hΔ4 hn_eq hrest S hzS (by have h := Finset.card_pos.mpr hS_ne; omega) hmid f hf hno
      · by_cases ha0 : S.card = s - 1
        · let f0 : {w : V // w ≠ z ∧ w ∉ S} → Fin s := fun w => Fin.cast (by omega : S.card + 1 = s) (f w)
          have hf0 : Function.Surjective f0 := fun i => by
            obtain ⟨w, hw⟩ := hf (Fin.cast (by omega : s = S.card + 1) i)
            exact ⟨w, by dsimp only [f0]; rw [hw]; exact Fin.ext (by simp)⟩
          have hno0 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f0 u = f0 v := fun u v huv => by
            dsimp only [f0]; rw [hno u v huv]
          exact delZ_smallDelta_a0_s7 G z (by omega) hΔ1 hΔ4 hn_eq hrest hdz hLs S hzS ha0 f0 hf0 hno0
        · by_cases ha1 : S.card = s
          · let f1 : {w : V // w ≠ z ∧ w ∉ S} → Fin (s + 1) := fun w => Fin.cast (by omega : S.card + 1 = s + 1) (f w)
            have hf1 : Function.Surjective f1 := fun i => by
              obtain ⟨w, hw⟩ := hf (Fin.cast (by omega : s + 1 = S.card + 1) i)
              exact ⟨w, by dsimp only [f1]; rw [hw]; exact Fin.ext (by simp)⟩
            have hno1 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f1 u = f1 v := fun u v huv => by
              dsimp only [f1]; rw [hno u v huv]
            exact delZ_smallDelta_a1 G hConn z hs hΔ1 hΔ4 hn_eq hrest hdz hLs S hzS ha1 f1 hf1 hno1
          · have ha2 : S.card = s + 1 := by omega
            have hΔeq4 : Δ = 4 := by
              have hsurj_le : S.card + 1 ≤ Fintype.card V - 1 - S.card := by
                have hcard_dom : Fintype.card {w : V // w ≠ z ∧ w ∉ S} = Fintype.card V - 1 - S.card := by
                  rw [Fintype.card_subtype]
                  have heq : (Finset.univ.filter (fun w : V => w ≠ z ∧ w ∉ S)) = Finset.univ \ insert z S := by
                    ext w; simp [mem_sdiff, mem_insert, not_or]
                  rw [heq, Finset.card_sdiff_of_subset (subset_univ _), card_univ, card_insert_of_notMem hzS]; omega
                have hle := Fintype.card_le_of_surjective f hf
                rw [Fintype.card_fin, hcard_dom] at hle; exact hle
              omega
            let f2 : {w : V // w ≠ z ∧ w ∉ S} → Fin (s + 2) := fun w => Fin.cast (by omega : S.card + 1 = s + 2) (f w)
            have hf2 : Function.Surjective f2 := fun i => by
              obtain ⟨w, hw⟩ := hf (Fin.cast (by omega : s + 2 = S.card + 1) i)
              exact ⟨w, by dsimp only [f2]; rw [hw]; exact Fin.ext (by simp)⟩
            have hno2 : ∀ u v : {w : V // w ≠ z ∧ w ∉ S}, G.Adj u.1 v.1 → f2 u = f2 v := fun u v huv => by
              dsimp only [f2]; rw [hno u v huv]
            exact delZ_smallDelta_a2 G hConn z hs (by omega) hrest hdz hLs S hzS ha2 f2 hf2 hno2

/-- **Unconditional `n ∈ [2s+1, 2s+4]` closure for `s ∈ {8, 9}` (and all `8 ≤ s`)**
(convenience alias of `delZ_close_2s1_to_2s4_uncond_s8`). -/
theorem delZ_close_2s1_to_2s4_uncond_s89 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s : ℕ} (hs : 8 ≤ s)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hdz : G.degree z < s)
    (hn_lo : 2 * s + 1 ≤ Fintype.card V)
    (hn_hi : Fintype.card V ≤ 2 * s + 4)
    (hLs : Ls G < 2 * (s : ℝ)) :
    IsTraceable G :=
  delZ_close_2s1_to_2s4_uncond_s8 G hConn z hs hrest hdz hn_lo hn_hi hLs

end WOWII190
