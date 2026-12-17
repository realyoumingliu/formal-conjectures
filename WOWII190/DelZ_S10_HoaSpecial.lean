import WOWII190.DelZ_ShortestPath_Case2b
import WOWII190.DelZ_S11_HoaSpecial

/-!
# `DelZ_S10_HoaSpecial.lean` — Hoa Window Special-Case Closures for `s = 10, Δ ∈ {7, 8, 9}` (0 sorry)
Closes EVERY Hoa `(Δ, a)` cell where `SplitCert1 10 Δ a` or `SplitCert2 10 Δ a` fails:
- `delZ_case2b_branchII_tight`: strengthens `delZ_case2b_branchII` from `Δ + 2 ≤ s` to **`Δ + 1 ≤ s`**
  by observing `z ∈ D ⇒ z ∉ R`, so `R ⊆ (T ∪ M) \ Cov` (`(T ∪ M).card ≤ 2Δ - 3`), covering `s = 10, Δ = 9`!
- `delZ_hoa_branchII_10_special`: closes ALL 8 `SplitCert2` failures at `s = 10`:
  * `(7, 2)`: `9 * C(5,3) = 90 < 2 * C(9,3) = 168` (`u = 3`)
  * `(8, 1)`: `12 * C(6,3) = 240 < 4 * C(9,3) = 336` (`u = 3`)
  * `(8, 2)`: `11 * C(6,3) = 220 < 3 * C(9,3) = 252` (`u = 3`)
  * `(8, 3)`: 4-step greedy `10 → 6 → 3 → 1 → 0` (`u = 4, d = 3, |RT| = 0`)
  * `(9, 0)`: `15 * C(7,4) = 525 < 5 * C(9,4) = 630` (`u = 4`)
  * `(9, 1)`: `14 * C(7,4) = 490 < 4 * C(9,4) = 504` (`u = 4`)
  * `(9, 2)`: 5-step greedy `13 → 10 → 7 → 5 → 3 → 1` (`u = 5, d = 2, |RT| ≤ 1`)
  * `(9, 3)` (with `5 ≤ W.card`, which ALWAYS holds at `s = 10, Δ = 9`!):
    if `∃ x₀ ∈ T, 7 ≤ (Nw \ N(x₀)).card`, either `Nw ∩ N(x₀) = ∅` (`delZ_case2b_branchII_tight`)
    or `∃ u₁ ∈ Nw ∩ N(x₀)` giving `|D| + |R| ≤ 16 - 7 = 9 = Δ`!
    Else `∀ x ∈ T, 3 ≤ |Nw ∩ N(x)|` and 4-step greedy gives `11 → 7 → 4 → 2 → 1` (`5 + 3 + 1 = 9`)!
- `delZ_hoa_branchI_10_9_3`: closes the ONLY `SplitCert1` failure `(10, 9, 3)` (with `5 ≤ W.card`)!
-/

namespace WOWII190
open SimpleGraph Finset Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Tight Branch II Case 2b (`Δ + 1 ≤ s`, covers `s = 10, Δ = 9`!)**:
    Strengthens `delZ_case2b_branchII` by excluding `z ∈ D` from `R` in the `¬ G.Adj x₀ z` branch,
    giving `(T ∪ M).card ≤ 2 * Δ - 3` and `D.card + R.card ≤ 2 * Δ - s + 1 ≤ Δ`. -/
lemma delZ_case2b_branchII_tight (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s Δ : ℕ}
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hn : Fintype.card V = 2 * s + Δ)
    (W S_W : Finset V) (hWdisj : Disjoint W S_W) (hzW : z ∉ W) (hzSW : z ∉ S_W)
    (hW_all_z : ∀ w ∈ W, G.Adj w z)
    (hW_nbr : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W)
    (hW_card : s + 3 ≤ W.card + Δ)
    (b₁ : V) (hb₁W : b₁ ∈ W)
    (x₀ : V) (hx₀T : x₀ ∈ Finset.univ.erase z \ (W ∪ S_W))
    (hx₀_noNb1 : ∀ u ∈ (G.neighborFinset b₁).erase z, ¬ G.Adj x₀ u)
    (hΔ1 : Δ + 1 ≤ s) :
    (2 * s : ℝ) ≤ Ls G := by
  by_cases hΔ2 : Δ + 2 ≤ s
  · exact delZ_case2b_branchII G hConn z hrest hn W S_W hWdisj hzW hzSW hW_all_z hW_nbr hW_card b₁ hb₁W x₀ hx₀T hx₀_noNb1 hΔ2
  · let Nb1 := (G.neighborFinset b₁).erase z
    let M : Finset V := S_W \ Nb1
    let T : Finset V := Finset.univ.erase z \ (W ∪ S_W)
    have hb₁z : G.Adj b₁ z := hW_all_z b₁ hb₁W
    have hNb1_sub : Nb1 ⊆ S_W := hW_nbr b₁ hb₁W
    have hNb1_card : s - 1 ≤ Nb1.card := by
      have hdeg := hrest b₁ (fun h => hzW (h ▸ hb₁W)); rw [← G.card_neighborFinset_eq_degree] at hdeg
      have hzN : z ∈ G.neighborFinset b₁ := (G.mem_neighborFinset b₁ z).mpr hb₁z
      dsimp only [Nb1]; rw [card_erase_of_mem hzN]; omega
    have hT_no_W : ∀ x ∈ T, ∀ w ∈ W, ¬ G.Adj x w := fun x hxT w hwW hxw => by
      have hxz : x ≠ z := (mem_erase.mp (mem_sdiff.mp hxT).1).1
      exact (mem_sdiff.mp hxT).2 (mem_union_right _ (hW_nbr w hwW (mem_erase.mpr ⟨hxz, (G.mem_neighborFinset w x).mpr hxw.symm⟩)))
    have hTM_card : (T ∪ M).card ≤ 2 * Δ - 3 := by
      have hz_not_WSW : z ∉ W ∪ S_W := fun h => (mem_union.mp h).elim hzW hzSW
      have hWSW_sub : W ∪ S_W ⊆ Finset.univ.erase z := fun x hx => mem_erase.mpr ⟨fun h => hz_not_WSW (h ▸ hx), mem_univ x⟩
      have hTcard : T.card = Fintype.card V - (W.card + S_W.card) - 1 := by
        dsimp only [T]; rw [card_sdiff, inter_eq_left.mpr hWSW_sub, card_erase_of_mem (mem_univ z), card_univ, card_union_of_disjoint hWdisj]; omega
      have hMcard : M.card = S_W.card - Nb1.card := by dsimp only [M]; rw [card_sdiff, inter_eq_left.mpr hNb1_sub]
      have h1 := card_union_le T M
      have hNb_le : Nb1.card ≤ S_W.card := card_le_card hNb1_sub
      have hWSW_le : W.card + S_W.card ≤ Fintype.card V - 1 := by
        have := card_le_card hWSW_sub; rw [card_union_of_disjoint hWdisj, card_erase_of_mem (mem_univ z), card_univ] at this; exact this
      omega
    have hx₀_ne_z : x₀ ≠ z := (mem_erase.mp (mem_sdiff.mp hx₀T).1).1
    have hx₀_no_W : ∀ w ∈ W, ¬ G.Adj x₀ w := hT_no_W x₀ hx₀T
    by_cases hx0z : G.Adj x₀ z
    · let D : Finset V := {x₀, z, b₁}
      have hD_card : D.card ≤ 3 := by dsimp only [D]; have h1 := card_insert_le x₀ ({z, b₁} : Finset V); have h2 := card_insert_le z ({b₁} : Finset V); simp at h2; omega
      have hD_conn : (G.induce (D : Set V)).Connected :=
        connected_insert_of_adj G {z, b₁} (connected_insert_star G z {b₁} fun u hu => by rw [mem_singleton.mp hu]; exact hb₁z.symm)
          x₀ z (mem_insert_self _ _) hx0z.symm
      let Cov := insert x₀ ((G.neighborFinset x₀).erase z)
      have hCov_sub : Cov ⊆ T ∪ M := fun v hv => by
        rcases mem_insert.mp hv with rfl | hN
        · exact mem_union_left _ hx₀T
        · have hvz : v ≠ z := (mem_erase.mp hN).1
          have hxv : G.Adj x₀ v := (G.mem_neighborFinset x₀ v).mp (mem_erase.mp hN).2
          by_cases hvW : v ∈ W; exact absurd hxv (hx₀_no_W v hvW)
          by_cases hvSW : v ∈ S_W
          · exact mem_union_right _ (mem_sdiff.mpr ⟨hvSW, fun hvNb => hx₀_noNb1 v hvNb hxv⟩)
          · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvz, mem_univ v⟩, fun h => (mem_union.mp h).elim hvW hvSW⟩)
      have hCov_card : s ≤ Cov.card := by
        dsimp only [Cov]
        have hnot : x₀ ∉ (G.neighborFinset x₀).erase z := fun h => G.loopless.irrefl x₀ ((G.mem_neighborFinset x₀ x₀).mp (mem_erase.mp h).2)
        have hdeg := hrest x₀ hx₀_ne_z; rw [← G.card_neighborFinset_eq_degree] at hdeg
        rw [card_insert_of_notMem hnot, card_erase_of_mem ((G.mem_neighborFinset x₀ z).mpr hx0z)]; omega
      let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
      have hR_sub : R ⊆ (T ∪ M) \ Cov := fun v hv => by
        have hvno := (mem_filter.mp hv).2; have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2
        have hvz : v ≠ z := fun h => hvnotD (h ▸ mem_insert_of_mem (mem_insert_self _ _))
        have hvTM : v ∈ T ∪ M := by
          by_cases hvW : v ∈ W; exact absurd (hW_all_z v hvW).symm (hvno z (mem_insert_of_mem (mem_insert_self _ _)))
          by_cases hvSW : v ∈ S_W
          · by_cases hvNb : v ∈ Nb1
            · exact absurd ((G.mem_neighborFinset b₁ v).mp (mem_erase.mp hvNb).2) (hvno b₁ (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
            · exact mem_union_right _ (mem_sdiff.mpr ⟨hvSW, hvNb⟩)
          · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvz, mem_univ v⟩, fun h => (mem_union.mp h).elim hvW hvSW⟩)
        refine mem_sdiff.mpr ⟨hvTM, fun hvC => ?_⟩
        rcases mem_insert.mp hvC with rfl | hN
        · exact hvnotD (mem_insert_self _ _)
        · exact hvno x₀ (mem_insert_self _ _) ((G.mem_neighborFinset x₀ v).mp (mem_erase.mp hN).2)
      have hR_card : R.card ≤ (T ∪ M).card - Cov.card := by have := card_le_card hR_sub; rwa [card_sdiff, inter_eq_left.mpr hCov_sub] at this
      have hCov_le : Cov.card ≤ (T ∪ M).card := card_le_card hCov_sub
      have habs := cds_absorption G hConn D ⟨x₀, mem_insert_self _ _⟩ hD_conn
      have h2s : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
      exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s).trans habs
    · let Q (ℓ : ℕ) : Prop := ∃ u ∈ insert z (Nb1 ∪ W), ∃ p : G.Walk x₀ u, p.length = ℓ
      have hQex : ∃ ℓ, Q ℓ := by
        obtain ⟨p⟩ := hConn x₀ b₁
        exact ⟨p.length, b₁, mem_insert_of_mem (mem_union_right _ hb₁W), p, rfl⟩
      let ℓ := Nat.find hQex
      obtain ⟨u0, hu0, p, hplen⟩ := Nat.find_spec hQex
      have hQmin : ∀ m < ℓ, ¬ Q m := fun m hm => Nat.find_min hQex hm
      have hℓ_ge2 : 2 ≤ ℓ := by
        by_contra hlt
        have h01 : ℓ = 0 ∨ ℓ = 1 := by omega
        rcases h01 with h0 | h1
        · have hx0eq : x₀ = u0 := SimpleGraph.Walk.eq_of_length_eq_zero (by rw [hplen]; exact h0)
          rw [← hx0eq] at hu0
          rcases mem_insert.mp hu0 with hxz | hNW
          · exact hx₀_ne_z hxz
          · rcases mem_union.mp hNW with hN | hW
            · exact (mem_sdiff.mp hx₀T).2 (mem_union_right _ (hNb1_sub hN))
            · exact (mem_sdiff.mp hx₀T).2 (mem_union_left _ hW)
        · have hadj : G.Adj x₀ u0 := p.adj_of_length_eq_one (by rw [hplen]; exact h1)
          rcases mem_insert.mp hu0 with hxz | hNW
          · exact hx0z (hxz ▸ hadj)
          · rcases mem_union.mp hNW with hN | hW
            · exact hx₀_noNb1 u0 hN hadj
            · exact hx₀_no_W u0 hW hadj
      have hx0_all_TM : G.neighborFinset x₀ ⊆ T ∪ M := fun v hv => by
        have hxv := (G.mem_neighborFinset x₀ v).mp hv
        have hvz : v ≠ z := fun h => hx0z (h ▸ hxv)
        by_cases hvW : v ∈ W; exact absurd hxv (hx₀_no_W v hvW)
        by_cases hvSW : v ∈ S_W
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hvSW, fun hvNb => hx₀_noNb1 v hvNb hxv⟩)
        · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvz, mem_univ v⟩, fun h => (mem_union.mp h).elim hvW hvSW⟩)
      let extraIdx : Finset (Fin (ℓ + 1)) := Finset.univ.filter (fun i : Fin (ℓ + 1) => 2 ≤ i.1 ∧ i.1 < ℓ)
      have hextraIdx_card : ℓ - 2 ≤ extraIdx.card := by
        have hinj : Function.Injective (fun k : Fin (ℓ - 2) => (⟨k.1 + 2, by omega⟩ : Fin (ℓ + 1))) := fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
        have hsub : Finset.univ.image (fun k : Fin (ℓ - 2) => (⟨k.1 + 2, by omega⟩ : Fin (ℓ + 1))) ⊆ extraIdx := fun i hi => by
          obtain ⟨k, _, rfl⟩ := mem_image.mp hi
          exact mem_filter.mpr ⟨mem_univ _, by dsimp; omega, by dsimp; have hk : k.1 < ℓ - 2 := k.2; omega⟩
        have := card_le_card hsub; rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at this; exact this
      let Extra : Finset V := extraIdx.image (fun i : Fin (ℓ + 1) => p.getVert i.1)
      have hgetVert_inj : ∀ i j : Fin (ℓ + 1), p.getVert i.1 = p.getVert j.1 → i = j := fun i j hij => by
        by_contra hne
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
      have hExtra_props : ∀ v ∈ Extra, v ∈ T ∪ M ∧ v ∈ p.support.toFinset ∧ v ∉ insert x₀ (G.neighborFinset x₀) := fun v hv => by
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
        obtain ⟨_, hi2, hi_end⟩ := mem_filter.mp hi
        have hv_mem_sup : p.getVert i.1 ∈ p.support := SimpleGraph.Walk.getVert_mem_support p i.1
        have hv_not_target : p.getVert i.1 ∉ insert z (Nb1 ∪ W) := fun htg => by
          obtain ⟨⟨p1, hp1⟩, _⟩ := walk_split_at G p i.1 (by omega)
          exact hQmin p1.length (by omega) ⟨p.getVert i.1, htg, p1, rfl⟩
        have hv_not_Nb1 : p.getVert i.1 ∉ Nb1 := fun h => hv_not_target (mem_insert_of_mem (mem_union_left _ h))
        have hv_not_W : p.getVert i.1 ∉ W := fun h => hv_not_target (mem_insert_of_mem (mem_union_right _ h))
        have hv_not_z : p.getVert i.1 ≠ z := fun h => hv_not_target (h ▸ mem_insert_self z (Nb1 ∪ W))
        have hv_TM : p.getVert i.1 ∈ T ∪ M := by
          by_cases hvSW : p.getVert i.1 ∈ S_W
          · exact mem_union_right _ (mem_sdiff.mpr ⟨hvSW, hv_not_Nb1⟩)
          · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv_not_z, mem_univ _⟩, fun h => (mem_union.mp h).elim hv_not_W hvSW⟩)
        have hv_not_x0N : p.getVert i.1 ∉ insert x₀ (G.neighborFinset x₀) := fun hmem => by
          rcases mem_insert.mp hmem with heq | hN
          · have h0 : p.getVert (0 : Fin (ℓ + 1)).1 = x₀ := p.getVert_zero
            have := congrArg Fin.val (hgetVert_inj i ⟨0, by omega⟩ (heq.trans h0.symm)); dsimp at this; omega
          · have hadj0 : G.Adj x₀ (p.getVert i.1) := (G.mem_neighborFinset x₀ _).mp hN
            obtain ⟨_, ⟨p2, hp2⟩⟩ := walk_split_at G p i.1 (by omega)
            let hq : G.Walk x₀ u0 := SimpleGraph.Walk.cons hadj0 p2
            have hqlen : hq.length < ℓ := by change (SimpleGraph.Walk.cons hadj0 p2).length < ℓ; rw [SimpleGraph.Walk.length_cons, hp2, hplen]; omega
            exact hQmin hq.length hqlen ⟨u0, hu0, hq, rfl⟩
        exact ⟨hv_TM, List.mem_toFinset.mpr hv_mem_sup, hv_not_x0N⟩
      let Cov := insert x₀ (G.neighborFinset x₀) ∪ Extra
      have hCov_sub : Cov ⊆ T ∪ M := fun v hv => by
        rcases mem_union.mp hv with h1 | h2
        · rcases mem_insert.mp h1 with rfl | hN; exact mem_union_left _ hx₀T; exact hx0_all_TM hN
        · exact (hExtra_props v h2).1
      have hCov_disj : Disjoint (insert x₀ (G.neighborFinset x₀)) Extra :=
        disjoint_right.mpr fun v hv => (hExtra_props v hv).2.2
      have hCov_card : s + 1 + (ℓ - 2) ≤ Cov.card := by
        dsimp only [Cov]; rw [card_union_of_disjoint hCov_disj]
        have hx0_notN : x₀ ∉ G.neighborFinset x₀ := fun h => G.loopless.irrefl x₀ ((G.mem_neighborFinset x₀ x₀).mp h)
        rw [card_insert_of_notMem hx0_notN, G.card_neighborFinset_eq_degree]
        have hdegx := hrest x₀ hx₀_ne_z; omega
      let D : Finset V := insert z (insert b₁ p.support.toFinset)
      have hb1_in_D : b₁ ∈ D := mem_insert_of_mem (mem_insert_self _ _)
      have hz_in_D : z ∈ D := mem_insert_self _ _
      have hD_card : D.card ≤ ℓ + 3 := by
        have hlen_sup : p.support.toFinset.card ≤ ℓ + 1 := by
          have := List.toFinset_card_le p.support; rw [SimpleGraph.Walk.length_support, hplen] at this; exact this
        have h1 := card_insert_le b₁ p.support.toFinset; have h2 := card_insert_le z (insert b₁ p.support.toFinset); dsimp only [D]; omega
      have hD_conn : (G.induce (D : Set V)).Connected := by
        have hstart_conn : (G.induce (({x₀} : Finset V) : Set V)).Connected := by
          haveI : Nonempty (({x₀} : Finset V) : Set V) := ⟨⟨x₀, mem_singleton_self x₀⟩⟩
          exact SimpleGraph.Connected.mk fun a b => by
            have haeq : a = ⟨x₀, mem_singleton_self x₀⟩ := Subtype.ext (mem_singleton.mp a.2)
            have hbeq : b = ⟨x₀, mem_singleton_self x₀⟩ := Subtype.ext (mem_singleton.mp b.2)
            rw [haeq, hbeq]
        have hsup_conn : (G.induce (p.support.toFinset : Set V)).Connected := by
          have hs := connected_union_walk_support G ({x₀} : Finset V) hstart_conn p.reverse (mem_singleton_self x₀)
          have hset : ({x₀} ∪ p.reverse.support.toFinset : Finset V) = p.support.toFinset := by
            ext v; simp only [mem_union, mem_singleton, List.mem_toFinset, SimpleGraph.Walk.support_reverse, List.mem_reverse]
            exact ⟨fun h => h.elim (fun hv => hv ▸ p.start_mem_support) id, Or.inr⟩
          rw [← hset]; exact hs
        rcases mem_insert.mp hu0 with hu0z | hu0'
        · dsimp only [D]
          have hz_toFin : z ∈ p.support.toFinset := List.mem_toFinset.mpr (hu0z ▸ p.end_mem_support)
          rw [insert_eq_of_mem (mem_insert_of_mem hz_toFin)]
          exact connected_insert_of_adj G p.support.toFinset hsup_conn b₁ z hz_toFin hb₁z.symm
        · rcases mem_union.mp hu0' with hu0Nb | hu0W
          · have hb1u0 : G.Adj b₁ u0 := (G.mem_neighborFinset b₁ u0).mp (mem_erase.mp hu0Nb).2
            have h1 := connected_insert_of_adj G p.support.toFinset hsup_conn b₁ u0 (List.mem_toFinset.mpr p.end_mem_support) hb1u0.symm
            exact connected_insert_of_adj G (insert b₁ p.support.toFinset) h1 z b₁ (mem_insert_self _ _) hb₁z
          · have hzu0 : G.Adj z u0 := (hW_all_z u0 hu0W).symm
            have h1 := connected_insert_of_adj G p.support.toFinset hsup_conn z u0 (List.mem_toFinset.mpr p.end_mem_support) hzu0.symm
            dsimp only [D]; rw [insert_comm]
            exact connected_insert_of_adj G (insert z p.support.toFinset) h1 b₁ z (mem_insert_self _ _) hb₁z.symm
      let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
      have hR_sub : R ⊆ (T ∪ M) \ Cov := fun v hv => by
        have hvno := (mem_filter.mp hv).2; have hvnotD := (mem_sdiff.mp (mem_filter.mp hv).1).2
        have hvz : v ≠ z := fun h => hvnotD (h ▸ hz_in_D)
        have hvTM : v ∈ T ∪ M := by
          by_cases hvW : v ∈ W; exact absurd (hW_all_z v hvW).symm (hvno z hz_in_D)
          by_cases hvSW : v ∈ S_W
          · by_cases hvNb : v ∈ Nb1
            · exact absurd ((G.mem_neighborFinset b₁ v).mp (mem_erase.mp hvNb).2) (hvno b₁ hb1_in_D)
            · exact mem_union_right _ (mem_sdiff.mpr ⟨hvSW, hvNb⟩)
          · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvz, mem_univ v⟩, fun h => (mem_union.mp h).elim hvW hvSW⟩)
        refine mem_sdiff.mpr ⟨hvTM, fun hvC => ?_⟩
        rcases mem_union.mp hvC with h1 | h2
        · rcases mem_insert.mp h1 with rfl | hN
          · exact hvnotD (mem_insert_of_mem (mem_insert_of_mem (List.mem_toFinset.mpr p.start_mem_support)))
          · exact hvno x₀ (mem_insert_of_mem (mem_insert_of_mem (List.mem_toFinset.mpr p.start_mem_support))) ((G.mem_neighborFinset x₀ v).mp hN)
        · exact hvnotD (mem_insert_of_mem (mem_insert_of_mem (hExtra_props v h2).2.1))
      have hR_card : R.card ≤ (T ∪ M).card - Cov.card := by have := card_le_card hR_sub; rwa [card_sdiff, inter_eq_left.mpr hCov_sub] at this
      have hCov_le : Cov.card ≤ (T ∪ M).card := card_le_card hCov_sub
      have habs := cds_absorption G hConn D ⟨x₀, mem_insert_of_mem (mem_insert_of_mem (List.mem_toFinset.mpr p.start_mem_support))⟩ hD_conn
      have h2s : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
      exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s).trans habs

/-- **Branch II (`∀ w ∈ W, G.Adj w z`) closure for ALL 8 `SplitCert2` failures at `s = 10`**. -/
lemma delZ_hoa_branchII_10_special (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {Δ a : ℕ}
    (hcell : (Δ = 7 ∧ a = 2) ∨ (Δ = 8 ∧ (a = 1 ∨ a = 2 ∨ a = 3)) ∨ (Δ = 9 ∧ (a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3)))
    (hrest : ∀ v : V, v ≠ z → 10 ≤ G.degree v)
    (hn : Fintype.card V = 20 + Δ)
    (W S_W : Finset V) (hWne : W.Nonempty) (hWdisj : Disjoint W S_W)
    (hzW : z ∉ W) (hzSW : z ∉ S_W)
    (hW_nbr : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W)
    (hW_card : 13 ≤ W.card + Δ)
    (hW5_93 : Δ = 9 → a = 3 → 5 ≤ W.card)
    (hSW_eq : S_W.card = 9 + a)
    (hW_all_z : ∀ w ∈ W, G.Adj w z) :
    (20 : ℝ) ≤ Ls G := by
  obtain ⟨w₀, hw₀W⟩ := hWne
  let Nw := (G.neighborFinset w₀).erase z
  have hNw_sub : Nw ⊆ S_W := hW_nbr w₀ hw₀W
  have hNw_card : 9 ≤ Nw.card := by
    have hdeg := hrest w₀ (fun h => hzW (h ▸ hw₀W)); rw [← G.card_neighborFinset_eq_degree] at hdeg
    have hz : z ∈ G.neighborFinset w₀ := (G.mem_neighborFinset w₀ z).mpr (hW_all_z w₀ hw₀W)
    dsimp only [Nw]; rw [card_erase_of_mem hz]; omega
  let M : Finset V := S_W \ Nw
  have hM_card : M.card ≤ a := by
    dsimp only [M]; rw [card_sdiff, inter_eq_left.mpr hNw_sub]; omega
  let T : Finset V := Finset.univ.erase z \ (W ∪ S_W)
  have hT_card : T.card = 10 + Δ - a - W.card := by
    have hz_not : z ∉ W ∪ S_W := fun h => (mem_union.mp h).elim hzW hzSW
    have hsub : W ∪ S_W ⊆ Finset.univ.erase z := fun x hx => mem_erase.mpr ⟨fun h => hz_not (h ▸ hx), mem_univ x⟩
    have hle := card_le_card hsub
    rw [card_union_of_disjoint hWdisj, card_erase_of_mem (mem_univ z), card_univ] at hle
    dsimp only [T]; rw [card_sdiff, inter_eq_left.mpr hsub, card_erase_of_mem (mem_univ z), card_univ, card_union_of_disjoint hWdisj]; omega
  have hT_le : T.card ≤ 2 * Δ - a - 3 := by omega
  have hW_hit : ∀ U : Finset V, U ⊆ S_W → a + 1 ≤ U.card → ∀ w ∈ W, ∃ u ∈ U, G.Adj u w := fun U hUsub hUa w hwW => by
    by_contra hno; push Not at hno
    have hsub : (G.neighborFinset w).erase z ⊆ S_W \ U := fun u hu =>
      mem_sdiff.mpr ⟨hW_nbr w hwW hu, fun huU => hno u huU ((G.mem_neighborFinset w u).mp (mem_erase.mp hu).2).symm⟩
    have hle := card_le_card hsub; rw [card_sdiff, inter_eq_left.mpr hUsub] at hle
    have hdw := hrest w (fun h => hzW (h ▸ hwW)); rw [← G.card_neighborFinset_eq_degree] at hdw
    have hz : z ∈ G.neighborFinset w := (G.mem_neighborFinset w z).mpr (hW_all_z w hwW)
    have := card_erase_of_mem hz; omega
  have hclose_U : ∀ (U : Finset V) (u : ℕ), U ⊆ Nw → U.card = u → a + 1 ≤ u →
      (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card + M.card + u + 1 ≤ Δ → (20 : ℝ) ≤ Ls G := by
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
    have h20 : 20 ≤ Fintype.card V - D.card - R.card := by omega
    exact (show (20 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h20).trans habs
  have hCase2b_any : ∀ x₀ ∈ T, 12 ≤ W.card + (Nw \ G.neighborFinset x₀).card → (20 : ℝ) ≤ Ls G := fun x₀ hx₀T h12 => by
    by_cases hno : ∀ u ∈ Nw, ¬ G.Adj x₀ u
    · have hΔ_le9 : Δ ≤ 9 := by rcases hcell with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
      have h := delZ_case2b_branchII_tight G hConn z (s := 10) (Δ := Δ) hrest (by omega) W S_W hWdisj hzW hzSW
        hW_all_z hW_nbr (by omega) w₀ hw₀W x₀ hx₀T hno (by omega)
      norm_num at h
      exact h
    · push Not at hno
      obtain ⟨u₁, hu₁Nw, hx₀u₁⟩ := hno
      have hx₀z_ne : x₀ ≠ z := (mem_erase.mp (mem_sdiff.mp hx₀T).1).1
      have hT_no_W : ∀ w ∈ W, ¬ G.Adj x₀ w := fun w hwW hxw =>
        (mem_sdiff.mp hx₀T).2 (mem_union_right _ (hW_nbr w hwW (mem_erase.mpr ⟨hx₀z_ne, (G.mem_neighborFinset w x₀).mpr hxw.symm⟩)))
      have hTM_card : (T ∪ M).card = 19 + Δ - W.card - Nw.card := by
        have hdisjTM : Disjoint T M := Finset.disjoint_left.mpr fun v h1 h2 => (mem_sdiff.mp h1).2 (mem_union_right _ (mem_sdiff.mp h2).1)
        have hM_eq : M.card = S_W.card - Nw.card := by dsimp only [M]; rw [card_sdiff, inter_eq_left.mpr hNw_sub]
        have hNw_le : Nw.card ≤ S_W.card := card_le_card hNw_sub
        have hWSW_le : W.card + S_W.card ≤ 19 + Δ := by
          have hz_not : z ∉ W ∪ S_W := fun h => (mem_union.mp h).elim hzW hzSW
          have hsub : W ∪ S_W ⊆ Finset.univ.erase z := fun x hx => mem_erase.mpr ⟨fun h => hz_not (h ▸ hx), mem_univ x⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hWdisj, Finset.card_erase_of_mem (mem_univ z), Finset.card_univ, hn] at hle
          omega
        rw [card_union_of_disjoint hdisjTM, hT_card, hM_eq]; have hle := hWSW_le; rw [hSW_eq] at hle; omega
      have hNw_split : (Nw \ G.neighborFinset x₀).card + (G.neighborFinset x₀ ∩ Nw).card = Nw.card := by
        rw [card_sdiff]; have : (G.neighborFinset x₀ ∩ Nw).card ≤ Nw.card := card_le_card inter_subset_right; omega
      have hdeg := hrest x₀ hx₀z_ne; rw [← G.card_neighborFinset_eq_degree] at hdeg
      -- PART2B_CASE2B_SHORT_AND_CELLS
      have hΔ7 : 7 ≤ Δ := by rcases hcell with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
      have hNw_splitN : (Nw \ G.neighborFinset x₀).card + (Nw ∩ G.neighborFinset x₀).card = Nw.card := by
        simpa [Finset.inter_comm] using hNw_split
      have hw₀u₁ : G.Adj w₀ u₁ := (G.mem_neighborFinset w₀ u₁).mp (Finset.mem_erase.mp hu₁Nw).2
      have hNx_cover : G.neighborFinset x₀ ⊆
          (Nw ∩ G.neighborFinset x₀) ∪ (G.neighborFinset x₀ ∩ (T ∪ M)) ∪ ({z} ∩ G.neighborFinset x₀) := fun v hv => by
        have hx₀v : G.Adj x₀ v := (G.mem_neighborFinset x₀ v).mp hv
        by_cases hvz : v = z
        · rw [Finset.mem_union, Finset.mem_union]
          exact Or.inr (Finset.mem_inter.mpr ⟨Finset.mem_singleton.mpr hvz, hv⟩)
        · rw [Finset.mem_union, Finset.mem_union]
          by_cases hvNw : v ∈ Nw
          · exact Or.inl (Or.inl (Finset.mem_inter.mpr ⟨hvNw, hv⟩))
          · exact Or.inl (Or.inr (Finset.mem_inter.mpr ⟨hv, by
              rw [Finset.mem_union]
              by_cases hvSW : v ∈ S_W
              · exact Or.inr (Finset.mem_sdiff.mpr ⟨hvSW, hvNw⟩)
              · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩,
                  fun h => (Finset.mem_union.mp h).elim (fun hW => hT_no_W v hW hx₀v) hvSW⟩)⟩))
      have hNx_le : (G.neighborFinset x₀).card ≤
          (Nw ∩ G.neighborFinset x₀).card + (G.neighborFinset x₀ ∩ (T ∪ M)).card + ({z} ∩ G.neighborFinset x₀).card := by
        have h := Finset.card_le_card hNx_cover
        have h1 := Finset.card_union_le ((Nw ∩ G.neighborFinset x₀) ∪ (G.neighborFinset x₀ ∩ (T ∪ M))) ({z} ∩ G.neighborFinset x₀)
        have h2 := Finset.card_union_le (Nw ∩ G.neighborFinset x₀) (G.neighborFinset x₀ ∩ (T ∪ M))
        omega
      let Cov := insert x₀ (G.neighborFinset x₀ ∩ (T ∪ M))
      have hCov_sub : Cov ⊆ T ∪ M := insert_subset (Finset.mem_union_left _ hx₀T) inter_subset_right
      have hCov_card : Cov.card = (G.neighborFinset x₀ ∩ (T ∪ M)).card + 1 :=
        Finset.card_insert_of_notMem fun h => G.loopless.irrefl x₀ ((G.mem_neighborFinset x₀ x₀).mp (Finset.mem_inter.mp h).1)
      have hR_sub_gen : ∀ D : Finset V, x₀ ∈ D → w₀ ∈ D → z ∈ D →
          ((Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)) ⊆ (T ∪ M) \ Cov := by
        intro D hx₀D hw₀D hzD v hv
        have hvno := (Finset.mem_filter.mp hv).2
        have hvnotD := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
        have hvz : v ≠ z := fun h => hvnotD (h ▸ hzD)
        have hvTM : v ∈ T ∪ M := by
          by_cases hvW : v ∈ W
          · exact absurd (hW_all_z v hvW).symm (hvno z hzD)
          · by_cases hvSW : v ∈ S_W
            · by_cases hvNw : v ∈ Nw
              · exact absurd ((G.mem_neighborFinset w₀ v).mp (Finset.mem_erase.mp hvNw).2) (hvno w₀ hw₀D)
              · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvSW, hvNw⟩)
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩,
                fun h => (Finset.mem_union.mp h).elim hvW hvSW⟩)
        refine Finset.mem_sdiff.mpr ⟨hvTM, ?_⟩
        intro hvCov
        rcases Finset.mem_insert.mp hvCov with rfl | hN
        · exact hvnotD hx₀D
        · exact hvno x₀ hx₀D ((G.mem_neighborFinset x₀ v).mp (Finset.mem_inter.mp hN).1)
      by_cases hx0z : G.Adj x₀ z
      · -- D = {x₀, z, w₀}
        let D : Finset V := {x₀, z, w₀}
        have hD_card : D.card ≤ 3 := by
          dsimp only [D]
          have h1 := Finset.card_insert_le x₀ ({z, w₀} : Finset V)
          have h2 := Finset.card_insert_le z ({w₀} : Finset V)
          simp at h2; omega
        have hD_conn : (G.induce (D : Set V)).Connected :=
          connected_insert_of_adj G {z, w₀}
            (connected_insert_star G z {w₀} fun v hv => by rw [Finset.mem_singleton.mp hv]; exact (hW_all_z w₀ hw₀W).symm)
            x₀ z (Finset.mem_insert_self _ _) hx0z.symm
        have hz_card : ({z} ∩ G.neighborFinset x₀).card = 1 := by
          have hzN : z ∈ G.neighborFinset x₀ := (G.mem_neighborFinset x₀ z).mpr hx0z
          have heq : {z} ∩ G.neighborFinset x₀ = {z} := by
            ext v; simp only [Finset.mem_inter, Finset.mem_singleton, G.mem_neighborFinset]
            constructor
            · intro h; exact h.1
            · intro hvz; exact ⟨hvz, hvz ▸ hx0z⟩
          rw [heq, Finset.card_singleton]
        let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
        have hR_sub : R ⊆ (T ∪ M) \ Cov := hR_sub_gen D (by dsimp only [D]; simp)
          (by dsimp only [D]; simp)
          (by dsimp only [D]; simp)
        have hR_card : R.card ≤ (T ∪ M).card - Cov.card := by
          have := Finset.card_le_card hR_sub
          rwa [Finset.card_sdiff, Finset.inter_eq_left.mpr hCov_sub] at this
        have hCov_le : Cov.card ≤ (T ∪ M).card := Finset.card_le_card hCov_sub
        have hR_le3 : R.card ≤ 18 + Δ - W.card - Nw.card - (G.neighborFinset x₀ ∩ (T ∪ M)).card := by omega
        have hR_le4 : R.card ≤ 18 + Δ - W.card - (Nw \ G.neighborFinset x₀).card - (Nw ∩ G.neighborFinset x₀).card - (G.neighborFinset x₀ ∩ (T ∪ M)).card := by omega
        have hH_ge : D.card + 6 ≤ (Nw ∩ G.neighborFinset x₀).card + (G.neighborFinset x₀ ∩ (T ∪ M)).card := by omega
        have hR_le5 : R.card ≤ 12 + Δ - W.card - (Nw \ G.neighborFinset x₀).card - D.card := by omega
        have hD_le_Y : D.card ≤ 12 + Δ - (W.card + (Nw \ G.neighborFinset x₀).card) := by omega
        have hD_R_le : D.card + R.card ≤ 12 + Δ - (W.card + (Nw \ G.neighborFinset x₀).card) := by omega
        have hD_R_le_Δ : D.card + R.card ≤ Δ := by omega
        have habs := cds_absorption G hConn D ⟨x₀, by dsimp only [D]; simp⟩ hD_conn
        have h20 : 20 ≤ Fintype.card V - D.card - R.card := by omega
        exact (show (20 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h20).trans habs
      · -- D = {x₀, u₁, w₀, z}
        let D : Finset V := {x₀, u₁, w₀, z}
        have hD_card : D.card ≤ 4 := by
          dsimp only [D]
          have h1 := Finset.card_insert_le x₀ ({u₁, w₀, z} : Finset V)
          have h2 := Finset.card_insert_le u₁ ({w₀, z} : Finset V)
          have h3 := Finset.card_insert_le w₀ ({z} : Finset V)
          simp at h3; omega
        have hD_conn : (G.induce (D : Set V)).Connected :=
          connected_insert_of_adj G {u₁, w₀, z}
            (connected_insert_of_adj G {w₀, z}
              (connected_insert_star G w₀ {z} fun v hv => by rw [Finset.mem_singleton.mp hv]; exact hW_all_z w₀ hw₀W)
              u₁ w₀ (Finset.mem_insert_self _ _) hw₀u₁)
            x₀ u₁ (Finset.mem_insert_self _ _) hx₀u₁.symm
        have hz_card : ({z} ∩ G.neighborFinset x₀).card = 0 := by
          rw [Finset.card_eq_zero]
          rw [Finset.eq_empty_iff_forall_notMem]
          intro v hv
          rw [Finset.mem_inter] at hv
          rcases hv with ⟨hvz, hvn⟩
          exact hx0z ((Finset.mem_singleton.mp hvz) ▸ (G.mem_neighborFinset x₀ v).mp hvn)
        let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
        have hR_sub : R ⊆ (T ∪ M) \ Cov := hR_sub_gen D (by dsimp only [D]; simp)
          (by dsimp only [D]; simp)
          (by dsimp only [D]; simp)
        have hR_card : R.card ≤ (T ∪ M).card - Cov.card := by
          have := Finset.card_le_card hR_sub
          rwa [Finset.card_sdiff, Finset.inter_eq_left.mpr hCov_sub] at this
        have hCov_le : Cov.card ≤ (T ∪ M).card := Finset.card_le_card hCov_sub
        have hR_le3 : R.card ≤ 18 + Δ - W.card - Nw.card - (G.neighborFinset x₀ ∩ (T ∪ M)).card := by omega
        have hR_le4 : R.card ≤ 18 + Δ - W.card - (Nw \ G.neighborFinset x₀).card - (Nw ∩ G.neighborFinset x₀).card - (G.neighborFinset x₀ ∩ (T ∪ M)).card := by omega
        have hH_ge : D.card + 6 ≤ (Nw ∩ G.neighborFinset x₀).card + (G.neighborFinset x₀ ∩ (T ∪ M)).card := by omega
        have hR_le5 : R.card ≤ 12 + Δ - W.card - (Nw \ G.neighborFinset x₀).card - D.card := by omega
        have hD_le_Y : D.card ≤ 12 + Δ - (W.card + (Nw \ G.neighborFinset x₀).card) := by omega
        have hD_R_le : D.card + R.card ≤ 12 + Δ - (W.card + (Nw \ G.neighborFinset x₀).card) := by omega
        have hD_R_le_Δ : D.card + R.card ≤ Δ := by omega
        have habs := cds_absorption G hConn D ⟨x₀, by dsimp only [D]; simp⟩ hD_conn
        have h20 : 20 ≤ Fintype.card V - D.card - R.card := by omega
        exact (show (20 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h20).trans habs

  have hGreedyStep : ∀ (A Q : Finset V) (d t : ℕ), (∀ x ∈ Q, d ≤ (A ∩ G.neighborFinset x).card) →
      t * A.card < Q.card * d →
      ∃ u ∈ A, (Q.filter (fun x => ¬ G.Adj u x)).card ≤ Q.card - (t + 1) ∧
        ∀ x ∈ Q.filter (fun x => ¬ G.Adj u x), d ≤ (A.erase u ∩ G.neighborFinset x).card := by
    intro A Q d t hdeg hineq
    obtain ⟨u, huA, hhit⟩ := exists_greedy_hit_gt G A Q hdeg hineq
    refine ⟨u, huA, ?_, fun x hx => ?_⟩
    · have h1 : (Q.filter (fun x => ¬ G.Adj u x)).card + (Q.filter (fun x => G.Adj u x)).card = Q.card := by
        rw [add_comm, filter_card_add_filter_neg_card_eq_card]
      omega
    · have hsub : A ∩ G.neighborFinset x ⊆ A.erase u ∩ G.neighborFinset x := fun v hv =>
        Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp hx).2 (h ▸ ((G.mem_neighborFinset x v).mp (Finset.mem_inter.mp hv).2).symm), (Finset.mem_inter.mp hv).1⟩, (Finset.mem_inter.mp hv).2⟩
      exact (hdeg x (Finset.mem_filter.mp hx).1).trans (Finset.card_le_card hsub)
  have hGreedyD : ∀ (d : ℕ) (A Q : Finset V) (bound : ℕ), 1 ≤ A.card →
      (∀ x ∈ Q, d ≤ (A ∩ G.neighborFinset x).card) →
      (bound < Q.card → (Q.card - bound - 1) * A.card < Q.card * d) →
      ∃ u ∈ A, (Q.filter (fun x => ¬ G.Adj u x)).card ≤ bound ∧
        ∀ x ∈ Q.filter (fun x => ¬ G.Adj u x), d ≤ (A.erase u ∩ G.neighborFinset x).card := by
    intro d A Q bound hApos hd hcond
    by_cases hle : Q.card ≤ bound
    · obtain ⟨u, huA⟩ := Finset.card_pos.mp hApos
      refine ⟨u, huA, (Finset.card_le_card (Finset.filter_subset _ _)).trans hle, fun x hx => ?_⟩
      have hsub : A ∩ G.neighborFinset x ⊆ A.erase u ∩ G.neighborFinset x := fun v hv =>
        Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp hx).2 (h ▸ ((G.mem_neighborFinset x v).mp (Finset.mem_inter.mp hv).2).symm), (Finset.mem_inter.mp hv).1⟩, (Finset.mem_inter.mp hv).2⟩
      exact (hd x (Finset.mem_filter.mp hx).1).trans (Finset.card_le_card hsub)
    · obtain ⟨u, huA, hQc, hd'⟩ := hGreedyStep A Q d (Q.card - bound - 1) hd (hcond (by omega))
      exact ⟨u, huA, by omega, hd'⟩
  by_cases hall : ∀ x ∈ T, (Nw \ G.neighborFinset x).card ≤ Δ - 2
  · rcases hcell with ⟨rfl, rfl⟩ | ⟨rfl, ha⟩ | ⟨rfl, ha⟩
    · -- (7, 2)
      have hineq : T.card * Nat.choose 5 3 < 2 * Nat.choose Nw.card 3 :=
        (Nat.mul_le_mul_right _ hT_le).trans_lt ((show 9 * Nat.choose 5 3 < 2 * Nat.choose 9 3 by decide).trans_le
          (Nat.mul_le_mul_left 2 (Nat.choose_le_choose 3 hNw_card)))
      obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nw T hall hineq
      exact hclose_U U 3 hUsub hUc le_rfl (by omega)
    · rcases ha with rfl | rfl | rfl
      · -- (8, 1)
        have hineq : T.card * Nat.choose 6 3 < 4 * Nat.choose Nw.card 3 :=
          (Nat.mul_le_mul_right _ hT_le).trans_lt ((show 12 * Nat.choose 6 3 < 4 * Nat.choose 9 3 by decide).trans_le
            (Nat.mul_le_mul_left 4 (Nat.choose_le_choose 3 hNw_card)))
        obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nw T hall hineq
        exact hclose_U U 3 hUsub hUc (by omega) (by omega)
      · -- (8, 2)
        have hineq : T.card * Nat.choose 6 3 < 3 * Nat.choose Nw.card 3 :=
          (Nat.mul_le_mul_right _ hT_le).trans_lt ((show 11 * Nat.choose 6 3 < 3 * Nat.choose 9 3 by decide).trans_le
            (Nat.mul_le_mul_left 3 (Nat.choose_le_choose 3 hNw_card)))
        obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nw T hall hineq
        exact hclose_U U 3 hUsub hUc (by omega) (by omega)
      · -- (8, 3): subset (Nw.card ≥ 10) or 4-step greedy d = 3 (Nw.card = 9)
        by_cases hNw10 : 10 ≤ Nw.card
        · have hineq : T.card * Nat.choose 6 4 < 1 * Nat.choose Nw.card 4 :=
            (Nat.mul_le_mul_right _ hT_le).trans_lt ((show 10 * Nat.choose 6 4 < 1 * Nat.choose 10 4 by decide).trans_le
              (Nat.mul_le_mul_left 1 (Nat.choose_le_choose 4 hNw10)))
          obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nw T hall hineq
          exact hclose_U U 4 hUsub hUc (by omega) (by omega)
        · have hNw9 : Nw.card = 9 := by omega
          have hdeg3 : ∀ x ∈ T, 3 ≤ (Nw ∩ G.neighborFinset x).card := fun x hx => by
            have h1 : (Nw \ G.neighborFinset x).card = Nw.card - (Nw ∩ G.neighborFinset x).card := by rw [Finset.card_sdiff, Finset.inter_comm]
            have h2 := hall x hx; omega
          have hA0pos : 1 ≤ Nw.card := by omega
          obtain ⟨u₁, hu₁, hT1c, hd1⟩ := hGreedyD 3 Nw T 6 hA0pos hdeg3 (fun _ => by rw [hNw9]; omega)
          let A1 := Nw.erase u₁; let T1 := T.filter (fun x => ¬ G.Adj u₁ x)
          have hA1c : A1.card = 8 := by dsimp only [A1]; rw [Finset.card_erase_of_mem hu₁]; omega
          have hT1c' : T1.card ≤ 6 := by dsimp only [T1]; exact hT1c
          have hA1pos : 1 ≤ A1.card := by omega
          obtain ⟨u₂, hu₂, hT2c, hd2⟩ := hGreedyD 3 A1 T1 3 hA1pos hd1 (fun _ => by rw [hA1c]; have h2 := hT1c'; omega)
          let A2 := A1.erase u₂; let T2 := T1.filter (fun x => ¬ G.Adj u₂ x)
          have hA2c : A2.card = 7 := by dsimp only [A2]; rw [Finset.card_erase_of_mem hu₂]; omega
          have hT2c' : T2.card ≤ 3 := by dsimp only [T2]; exact hT2c
          have hA2pos : 1 ≤ A2.card := by omega
          obtain ⟨u₃, hu₃, hT3c, hd3⟩ := hGreedyD 3 A2 T2 1 hA2pos hd2 (fun _ => by rw [hA2c]; have h2 := hT2c'; omega)
          let A3 := A2.erase u₃; let T3 := T2.filter (fun x => ¬ G.Adj u₃ x)
          have hA3c : A3.card = 6 := by dsimp only [A3]; rw [Finset.card_erase_of_mem hu₃]; omega
          have hT3c' : T3.card ≤ 1 := by dsimp only [T3]; exact hT3c
          have hA3pos : 1 ≤ A3.card := by omega
          obtain ⟨u₄, hu₄, hT4c, _⟩ := hGreedyD 3 A3 T3 0 hA3pos hd3 (fun _ => by rw [hA3c]; have h2 := hT3c'; omega)
          let U : Finset V := {u₁, u₂, u₃, u₄}
          have hu12 : u₁ ≠ u₂ := (Finset.mem_erase.mp hu₂).1.symm
          have hu13 : u₁ ≠ u₃ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hu₃)).1.symm
          have hu14 : u₁ ≠ u₄ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu₄))).1.symm
          have hu23 : u₂ ≠ u₃ := (Finset.mem_erase.mp hu₃).1.symm
          have hu24 : u₂ ≠ u₄ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hu₄)).1.symm
          have hu34 : u₃ ≠ u₄ := (Finset.mem_erase.mp hu₄).1.symm
          have hUc : U.card = 4 := by
            dsimp only [U]
            rw [Finset.card_insert_of_notMem (by simp [hu12, hu13, hu14]),
                Finset.card_insert_of_notMem (by simp [hu23, hu24]),
                Finset.card_insert_of_notMem (by simp [hu34]), Finset.card_singleton]
          have hUsub : U ⊆ Nw := insert_subset hu₁ (insert_subset (Finset.mem_of_mem_erase hu₂)
            (insert_subset (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu₃))
              (Finset.singleton_subset_iff.mpr (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu₄))))))
          have hRT_sub : T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x) ⊆ T3.filter (fun x => ¬ G.Adj u₄ x) := fun x hx => by
            have hxT := (Finset.mem_filter.mp hx).1; have hno := (Finset.mem_filter.mp hx).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hxT, hno u₁ (Finset.mem_insert_self _ _)⟩,
              hno u₂ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))⟩,
              hno u₃ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))⟩,
              hno u₄ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))⟩
          have hRT_le0 : (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card ≤ 0 := (Finset.card_le_card hRT_sub).trans hT4c
          exact hclose_U U 4 hUsub hUc (by omega) (by omega)
    · rcases ha with rfl | rfl | rfl | rfl
      · -- (9, 0)
        have hineq : T.card * Nat.choose 7 4 < 5 * Nat.choose Nw.card 4 :=
          (Nat.mul_le_mul_right _ hT_le).trans_lt ((show 15 * Nat.choose 7 4 < 5 * Nat.choose 9 4 by decide).trans_le
            (Nat.mul_le_mul_left 5 (Nat.choose_le_choose 4 hNw_card)))
        obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nw T hall hineq
        exact hclose_U U 4 hUsub hUc (by omega) (by omega)
      · -- (9, 1)
        have hineq : T.card * Nat.choose 7 4 < 4 * Nat.choose Nw.card 4 :=
          (Nat.mul_le_mul_right _ hT_le).trans_lt ((show 14 * Nat.choose 7 4 < 4 * Nat.choose 9 4 by decide).trans_le
            (Nat.mul_le_mul_left 4 (Nat.choose_le_choose 4 hNw_card)))
        obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nw T hall hineq
        exact hclose_U U 4 hUsub hUc (by omega) (by omega)
      · -- (9, 2): subset (Nw.card ≥ 10, u = 5, k = 2) or 5-step greedy d = 2 (Nw.card = 9)
        by_cases hNw10 : 10 ≤ Nw.card
        · have hineq : T.card * Nat.choose 7 5 < 2 * Nat.choose Nw.card 5 :=
            (Nat.mul_le_mul_right _ hT_le).trans_lt ((show 13 * Nat.choose 7 5 < 2 * Nat.choose 10 5 by decide).trans_le
              (Nat.mul_le_mul_left 2 (Nat.choose_le_choose 5 hNw10)))
          obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nw T hall hineq
          exact hclose_U U 5 hUsub hUc (by omega) (by omega)
        · have hNw9 : Nw.card = 9 := by omega
          have hdeg2 : ∀ x ∈ T, 2 ≤ (Nw ∩ G.neighborFinset x).card := fun x hx => by
            have h1 : (Nw \ G.neighborFinset x).card = Nw.card - (Nw ∩ G.neighborFinset x).card := by rw [Finset.card_sdiff, Finset.inter_comm]
            have h2 := hall x hx; omega
          have hA0pos : 1 ≤ Nw.card := by omega
          obtain ⟨u₁, hu₁, hT1c, hd1⟩ := hGreedyD 2 Nw T 10 hA0pos hdeg2 (fun _ => by rw [hNw9]; omega)
          let A1 := Nw.erase u₁; let T1 := T.filter (fun x => ¬ G.Adj u₁ x)
          have hA1c : A1.card = 8 := by dsimp only [A1]; rw [Finset.card_erase_of_mem hu₁]; omega
          have hT1c' : T1.card ≤ 10 := by dsimp only [T1]; exact hT1c
          have hA1pos : 1 ≤ A1.card := by omega
          obtain ⟨u₂, hu₂, hT2c, hd2⟩ := hGreedyD 2 A1 T1 7 hA1pos hd1 (fun _ => by rw [hA1c]; have h2 := hT1c'; omega)
          let A2 := A1.erase u₂; let T2 := T1.filter (fun x => ¬ G.Adj u₂ x)
          have hA2c : A2.card = 7 := by dsimp only [A2]; rw [Finset.card_erase_of_mem hu₂]; omega
          have hT2c' : T2.card ≤ 7 := by dsimp only [T2]; exact hT2c
          have hA2pos : 1 ≤ A2.card := by omega
          obtain ⟨u₃, hu₃, hT3c, hd3⟩ := hGreedyD 2 A2 T2 5 hA2pos hd2 (fun _ => by rw [hA2c]; have h2 := hT2c'; omega)
          let A3 := A2.erase u₃; let T3 := T2.filter (fun x => ¬ G.Adj u₃ x)
          have hA3c : A3.card = 6 := by dsimp only [A3]; rw [Finset.card_erase_of_mem hu₃]; omega
          have hT3c' : T3.card ≤ 5 := by dsimp only [T3]; exact hT3c
          have hA3pos : 1 ≤ A3.card := by omega
          obtain ⟨u₄, hu₄, hT4c, hd4⟩ := hGreedyD 2 A3 T3 3 hA3pos hd3 (fun _ => by rw [hA3c]; have h2 := hT3c'; omega)
          let A4 := A3.erase u₄; let T4 := T3.filter (fun x => ¬ G.Adj u₄ x)
          have hA4c : A4.card = 5 := by dsimp only [A4]; rw [Finset.card_erase_of_mem hu₄]; omega
          have hT4c' : T4.card ≤ 3 := by dsimp only [T4]; exact hT4c
          have hA4pos : 1 ≤ A4.card := by omega
          obtain ⟨u₅, hu₅, hT5c, _⟩ := hGreedyD 2 A4 T4 1 hA4pos hd4 (fun _ => by rw [hA4c]; have h2 := hT4c'; omega)
          let U : Finset V := {u₁, u₂, u₃, u₄, u₅}
          have hu12 : u₁ ≠ u₂ := (Finset.mem_erase.mp hu₂).1.symm
          have hu13 : u₁ ≠ u₃ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hu₃)).1.symm
          have hu14 : u₁ ≠ u₄ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu₄))).1.symm
          have hu15 : u₁ ≠ u₅ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu₅)))).1.symm
          have hu23 : u₂ ≠ u₃ := (Finset.mem_erase.mp hu₃).1.symm
          have hu24 : u₂ ≠ u₄ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hu₄)).1.symm
          have hu25 : u₂ ≠ u₅ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu₅))).1.symm
          have hu34 : u₃ ≠ u₄ := (Finset.mem_erase.mp hu₄).1.symm
          have hu35 : u₃ ≠ u₅ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hu₅)).1.symm
          have hu45 : u₄ ≠ u₅ := (Finset.mem_erase.mp hu₅).1.symm
          have hUc : U.card = 5 := by
            dsimp only [U]
            rw [Finset.card_insert_of_notMem (by simp [hu12, hu13, hu14, hu15]),
                Finset.card_insert_of_notMem (by simp [hu23, hu24, hu25]),
                Finset.card_insert_of_notMem (by simp [hu34, hu35]),
                Finset.card_insert_of_notMem (by simp [hu45]), Finset.card_singleton]
          have hUsub : U ⊆ Nw := insert_subset hu₁ (insert_subset (Finset.mem_of_mem_erase hu₂)
            (insert_subset (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu₃))
              (insert_subset (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu₄)))
                (Finset.singleton_subset_iff.mpr (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu₅))))))))
          have hRT_sub : T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x) ⊆ T4.filter (fun x => ¬ G.Adj u₅ x) := fun x hx => by
            have hxT := (Finset.mem_filter.mp hx).1; have hno := (Finset.mem_filter.mp hx).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hxT, hno u₁ (Finset.mem_insert_self _ _)⟩,
              hno u₂ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))⟩,
              hno u₃ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))⟩,
              hno u₄ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))⟩,
              hno u₅ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))⟩
          have hRT_le1 : (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card ≤ 1 := (Finset.card_le_card hRT_sub).trans hT5c
          exact hclose_U U 5 hUsub hUc (by omega) (by omega)
      · -- (9, 3): hCase2b_any for big miss; else subset (Nw.card ≥ 11) or 4-step greedy d = 3 (Nw.card ≤ 10)
        have hW5 : 5 ≤ W.card := hW5_93 rfl rfl
        by_cases hex : ∃ x₀ ∈ T, 7 ≤ (Nw \ G.neighborFinset x₀).card
        · obtain ⟨x₀, hx₀T, hx₀_m⟩ := hex
          exact hCase2b_any x₀ hx₀T (by omega)
        · push Not at hex
          have hdeg3 : ∀ x ∈ T, 3 ≤ (Nw ∩ G.neighborFinset x).card := fun x hx => by
            have h1 : (Nw \ G.neighborFinset x).card = Nw.card - (Nw ∩ G.neighborFinset x).card := by rw [Finset.card_sdiff, Finset.inter_comm]
            have h2 : (Nw \ G.neighborFinset x).card ≤ 6 := by have := hex x hx; omega
            omega
          by_cases hNw11 : 11 ≤ Nw.card
          · have hineq : T.card * Nat.choose 6 4 < 1 * Nat.choose Nw.card 4 :=
              (Nat.mul_le_mul_right _ (by omega)).trans_lt ((show 11 * Nat.choose 6 4 < 1 * Nat.choose 11 4 by decide).trans_le
                (Nat.mul_le_mul_left 1 (Nat.choose_le_choose 4 hNw11)))
            obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nw T (fun x hx => by have := hex x hx; omega) hineq
            exact hclose_U U 4 hUsub hUc (by omega) (by omega)
          · have hNw_le10 : Nw.card ≤ 10 := by omega
            have hT_le11 : T.card ≤ 11 := by omega
            have hA0pos : 1 ≤ Nw.card := by omega
            obtain ⟨u₁, hu₁, hT1c, hd1⟩ := hGreedyD 3 Nw T 7 hA0pos hdeg3 (fun h => by
              by_cases hn9 : Nw.card = 9
              · have h2 := hT_le11; rw [hn9]; omega
              · have hn10 : Nw.card = 10 := (by omega); have h2 := hT_le11; rw [hn10]; omega)
            let A1 := Nw.erase u₁; let T1 := T.filter (fun x => ¬ G.Adj u₁ x)
            have hA1c : A1.card = Nw.card - 1 := by dsimp only [A1]; rw [Finset.card_erase_of_mem hu₁]
            have hA1pos : 1 ≤ A1.card := by omega
            obtain ⟨u₂, hu₂, hT2c, hd2⟩ := hGreedyD 3 A1 T1 4 hA1pos hd1 (fun h => by
              have hT1c' : T1.card ≤ 7 := by dsimp only [T1]; exact hT1c
              by_cases hn9 : Nw.card = 9
              · have h1 := hT1c'; rw [hA1c, hn9]; omega
              · have hn10 : Nw.card = 10 := by omega
                have hT1c'' : T1.card ≤ 7 := by dsimp only [T1]; exact hT1c
                rw [hA1c, hn10]; omega)
            let A2 := A1.erase u₂; let T2 := T1.filter (fun x => ¬ G.Adj u₂ x)
            have hA2c : A2.card = Nw.card - 2 := by dsimp only [A2]; rw [Finset.card_erase_of_mem hu₂, hA1c]; omega
            have hA2pos : 1 ≤ A2.card := by omega
            obtain ⟨u₃, hu₃, hT3c, hd3⟩ := hGreedyD 3 A2 T2 2 hA2pos hd2 (fun h => by
              have hT2c' : T2.card ≤ 4 := by dsimp only [T2]; exact hT2c
              by_cases hn9 : Nw.card = 9
              · have h1 := hT2c'; rw [hA2c, hn9]; omega
              · have hn10 : Nw.card = 10 := by omega
                have hT2c'' : T2.card ≤ 4 := by dsimp only [T2]; exact hT2c
                rw [hA2c, hn10]; omega)
            let A3 := A2.erase u₃; let T3 := T2.filter (fun x => ¬ G.Adj u₃ x)
            have hA3c : A3.card = Nw.card - 3 := by dsimp only [A3]; rw [Finset.card_erase_of_mem hu₃, hA2c]; omega
            have hA3pos : 1 ≤ A3.card := by omega
            obtain ⟨u₄, hu₄, hT4c, _⟩ := hGreedyD 3 A3 T3 1 hA3pos hd3 (fun h => by
              have hT3c' : T3.card ≤ 2 := by dsimp only [T3]; exact hT3c
              by_cases hn9 : Nw.card = 9
              · have h1 := hT3c'; rw [hA3c, hn9]; omega
              · have hn10 : Nw.card = 10 := by omega
                have hT3c'' : T3.card ≤ 2 := by dsimp only [T3]; exact hT3c
                rw [hA3c, hn10]; omega)
            let U : Finset V := {u₁, u₂, u₃, u₄}
            have hu12 : u₁ ≠ u₂ := (Finset.mem_erase.mp hu₂).1.symm
            have hu13 : u₁ ≠ u₃ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hu₃)).1.symm
            have hu14 : u₁ ≠ u₄ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu₄))).1.symm
            have hu23 : u₂ ≠ u₃ := (Finset.mem_erase.mp hu₃).1.symm
            have hu24 : u₂ ≠ u₄ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hu₄)).1.symm
            have hu34 : u₃ ≠ u₄ := (Finset.mem_erase.mp hu₄).1.symm
            have hUc : U.card = 4 := by
              dsimp only [U]
              rw [Finset.card_insert_of_notMem (by simp [hu12, hu13, hu14]),
                  Finset.card_insert_of_notMem (by simp [hu23, hu24]),
                  Finset.card_insert_of_notMem (by simp [hu34]), Finset.card_singleton]
            have hUsub : U ⊆ Nw := insert_subset hu₁ (insert_subset (Finset.mem_of_mem_erase hu₂)
              (insert_subset (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu₃))
                (Finset.singleton_subset_iff.mpr (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu₄))))))
            have hRT_sub : T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x) ⊆ T3.filter (fun x => ¬ G.Adj u₄ x) := fun x hx => by
              have hxT := (Finset.mem_filter.mp hx).1; have hno := (Finset.mem_filter.mp hx).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hxT, hno u₁ (Finset.mem_insert_self _ _)⟩,
                hno u₂ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))⟩,
                hno u₃ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))⟩,
                hno u₄ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))⟩
            have hRT_le1 : (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card ≤ 1 := (Finset.card_le_card hRT_sub).trans hT4c
            exact hclose_U U 4 hUsub hUc (by omega) (by omega)
  · push Not at hall
    obtain ⟨x₀, hx₀T, hx₀_m⟩ := hall
    exact hCase2b_any x₀ hx₀T (by omega)

/-- **Shortest-path closure for `(s = 10, Δ = 9, a = 3)` Branch I** when `x₀ ∈ T` has NO neighbor
    in `Nb1 = G.neighborFinset b₁` (bypasses `Δ + a + 1 ≤ s` in `delZ_case2b_branchI`). -/
lemma delZ_case2b_branchI_10_9_3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V)
    (hrest : ∀ v : V, v ≠ z → 10 ≤ G.degree v)
    (hn : Fintype.card V = 29)
    (W S_W : Finset V) (hWdisj : Disjoint W S_W) (hzW : z ∉ W) (hzSW : z ∉ S_W)
    (hW_nbr : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W)
    (hW_card : 5 ≤ W.card)
    (hSW_eq : S_W.card = 12)
    (b₁ : V) (hb₁W : b₁ ∈ W) (hb₁z : ¬ G.Adj b₁ z)
    (hNb1_sub : G.neighborFinset b₁ ⊆ S_W)
    (hNb1_card : 10 ≤ (G.neighborFinset b₁).card)
    (x₀ : V) (hx₀T : x₀ ∈ Finset.univ.erase z \ (W ∪ S_W))
    (hx₀_noNb1 : ∀ u ∈ G.neighborFinset b₁, ¬ G.Adj x₀ u) :
    (20 : ℝ) ≤ Ls G := by
  let Nb1 := G.neighborFinset b₁
  let M : Finset V := S_W \ Nb1
  let T : Finset V := Finset.univ.erase z \ (W ∪ S_W)
  have hNb1_ge10 : 10 ≤ Nb1.card := hNb1_card
  have hNb_le : Nb1.card ≤ S_W.card := card_le_card hNb1_sub
  have hM_card : M.card = S_W.card - Nb1.card := by
    dsimp only [M]; rw [card_sdiff, inter_eq_left.mpr hNb1_sub]
  have hM_le2 : M.card ≤ 2 := by omega
  have hT_no_W : ∀ x ∈ T, ∀ w ∈ W, ¬ G.Adj x w := fun x hxT w hwW hxw => by
    have hxz : x ≠ z := (mem_erase.mp (mem_sdiff.mp hxT).1).1
    exact (mem_sdiff.mp hxT).2 (mem_union_right _
      (hW_nbr w hwW (mem_erase.mpr ⟨hxz, (G.mem_neighborFinset w x).mpr hxw.symm⟩)))
  have hW_hit_4 : ∀ U : Finset V, U ⊆ S_W → 4 ≤ U.card → ∀ w ∈ W, ∃ u ∈ U, G.Adj u w :=
    fun U hUsub hU4 w hwW => by
      by_contra hno; push Not at hno
      have hsub : (G.neighborFinset w).erase z ⊆ S_W \ U := fun u hu =>
        mem_sdiff.mpr ⟨hW_nbr w hwW hu,
          fun huU => hno u huU ((G.mem_neighborFinset w u).mp (mem_erase.mp hu).2).symm⟩
      have hle := card_le_card hsub; rw [card_sdiff, inter_eq_left.mpr hUsub] at hle
      have hdw := hrest w (fun h => hzW (h ▸ hwW)); rw [← G.card_neighborFinset_eq_degree] at hdw
      by_cases hz : z ∈ G.neighborFinset w
      · have := card_erase_of_mem hz; omega
      · rw [erase_eq_of_notMem hz] at hle; omega
  have hTMz_eq : (insert z (T ∪ M)).card = 29 - W.card - Nb1.card := by
    have hz_not_WSW : z ∉ W ∪ S_W := fun h => (mem_union.mp h).elim hzW hzSW
    have hWSW_sub : W ∪ S_W ⊆ Finset.univ.erase z :=
      fun x hx => mem_erase.mpr ⟨fun h => hz_not_WSW (h ▸ hx), mem_univ x⟩
    have hTcard : T.card = 28 - (W.card + 12) := by
      dsimp only [T]
      rw [card_sdiff, inter_eq_left.mpr hWSW_sub, card_erase_of_mem (mem_univ z),
        card_univ, card_union_of_disjoint hWdisj]; omega
    have hz_not_TM : z ∉ T ∪ M := fun h => (mem_union.mp h).elim
      (fun hT => (mem_erase.mp (mem_sdiff.mp hT).1).1 rfl) (fun hM => hzSW (mem_sdiff.mp hM).1)
    have hTM_disj : Disjoint T M := Finset.disjoint_left.mpr fun x hxT hxM =>
      (mem_sdiff.mp hxT).2 (mem_union_right _ (mem_sdiff.mp hxM).1)
    rw [card_insert_of_notMem hz_not_TM, card_union_of_disjoint hTM_disj, hTcard, hM_card]
    have hWSW_le : W.card + S_W.card ≤ 28 := by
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
        · exact mem_insert_of_mem (mem_union_left _
            (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hwz, mem_univ w⟩, fun h => (mem_union.mp h).elim hwW hwSW⟩))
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
  have hCov_card : 11 + (ℓ - 2) ≤ Cov.card := by
    have hdj : Disjoint (insert x₀ (G.neighborFinset x₀)) Extra :=
      disjoint_right.mpr fun v hv => (hExtra_props v hv).2.2
    dsimp only [Cov]
    rw [card_union_of_disjoint hdj,
      card_insert_of_notMem (fun h => G.loopless.irrefl x₀ ((G.mem_neighborFinset x₀ x₀).mp h)),
      G.card_neighborFinset_eq_degree]
    have hdegx := hrest x₀ (fun h => (mem_erase.mp (mem_sdiff.mp hx₀T).1).1 h); omega
  have hCov_le : Cov.card ≤ (insert z (T ∪ M)).card := card_le_card hCov_sub
  have hFinish : ∀ D : Finset V, (G.induce (D : Set V)).Connected →
      D.card + ((insert z (T ∪ M)).card - Cov.card) ≤ 9 → b₁ ∈ D → p.support.toFinset ⊆ D →
      (∀ w ∈ W, w ∈ D ∨ ∃ d ∈ D, G.Adj d w) → (20 : ℝ) ≤ Ls G := by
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
            · exact mem_insert_of_mem (mem_union_left _
                (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvz, mem_univ v⟩, fun h => (mem_union.mp h).elim hvW hvSW⟩))
      · rcases mem_union.mp hvCov with h1 | h2
        · rcases mem_insert.mp h1 with hvx | hN
          · exact hvnotD (hvx ▸ hx0D)
          · exact hvno x₀ hx0D ((G.mem_neighborFinset x₀ v).mp hN)
        · exact hvnotD (hpD (hExtra_props v h2).2.1)
    have hR_card : R.card ≤ (insert z (T ∪ M)).card - Cov.card := by
      have h1 := card_le_card hR_sub; rwa [card_sdiff, inter_eq_left.mpr hCov_sub] at h1
    have habs := cds_absorption G hConn D ⟨x₀, hx0D⟩ hDconn
    have h20 : 20 ≤ Fintype.card V - D.card - R.card := by omega
    exact (show (20 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h20).trans habs
  have hlen_sup : p.support.toFinset.card ≤ ℓ + 1 := by
    have := List.toFinset_card_le p.support; rw [SimpleGraph.Walk.length_support, hplen] at this; exact this
  rcases mem_union.mp hu0 with hu0Nb | hu0W
  · let B := W.filter (fun w => ¬ G.Adj u0 w)
    have hmissB : ∀ w ∈ B, ((Nb1.erase u0) \ G.neighborFinset w).card ≤ 2 := fun w hw => by
      have hwW : w ∈ W := (mem_filter.mp hw).1; have hwu : ¬ G.Adj u0 w := (mem_filter.mp hw).2
      have hsub : (G.neighborFinset w).erase z ⊆ (G.neighborFinset w ∩ Nb1.erase u0) ∪ M := fun y hy => by
        have hySW := hW_nbr w hwW hy; have hyN := (mem_erase.mp hy).2
        by_cases hyNb : y ∈ Nb1
        · exact mem_union_left _ (mem_inter.mpr ⟨hyN, mem_erase.mpr
            ⟨fun h => hwu (h ▸ (G.mem_neighborFinset w y).mp hyN).symm, hyNb⟩⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hySW, hyNb⟩)
      have hdw := hrest w (fun h => hzW (h ▸ hwW)); rw [← G.card_neighborFinset_eq_degree] at hdw
      have h1 := (card_le_card hsub).trans (card_union_le _ _)
      have h2 : (Nb1.erase u0 \ G.neighborFinset w).card =
          (Nb1.erase u0).card - (G.neighborFinset w ∩ Nb1.erase u0).card := by rw [card_sdiff]
      have her : (Nb1.erase u0).card = Nb1.card - 1 := card_erase_of_mem hu0Nb
      rw [h2, her]
      by_cases hz : z ∈ G.neighborFinset w
      · have := card_erase_of_mem hz; omega
      · rw [erase_eq_of_notMem hz] at h1; omega
    have hBad_le : (((Nb1.erase u0).powersetCard 2).filter
        (fun U0 => ∃ w ∈ B, ∀ u ∈ U0, ¬ G.Adj u w)).card ≤ B.card := by
      have hsub : ((Nb1.erase u0).powersetCard 2).filter (fun U0 => ∃ w ∈ B, ∀ u ∈ U0, ¬ G.Adj u w) ⊆
          B.biUnion (fun w => ((Nb1.erase u0) \ G.neighborFinset w).powersetCard 2) := fun U0 hU0 => by
        obtain ⟨hU0Pu, w, hwB, hwNo⟩ := mem_filter.mp hU0
        obtain ⟨hU0sub, hU0c⟩ := mem_powersetCard.mp hU0Pu
        exact mem_biUnion.mpr ⟨w, hwB, mem_powersetCard.mpr ⟨fun u hu => mem_sdiff.mpr ⟨hU0sub hu,
          fun hwu => hwNo u hu ((G.mem_neighborFinset w u).mp hwu).symm⟩, hU0c⟩⟩
      calc (((Nb1.erase u0).powersetCard 2).filter (fun U0 => ∃ w ∈ B, ∀ u ∈ U0, ¬ G.Adj u w)).card
          ≤ (B.biUnion (fun w => ((Nb1.erase u0) \ G.neighborFinset w).powersetCard 2)).card := card_le_card hsub
        _ ≤ ∑ w ∈ B, (((Nb1.erase u0) \ G.neighborFinset w).powersetCard 2).card := card_biUnion_le
        _ = ∑ w ∈ B, Nat.choose ((Nb1.erase u0) \ G.neighborFinset w).card 2 :=
            sum_congr rfl fun w _ => card_powersetCard 2 _
        _ ≤ ∑ _w ∈ B, Nat.choose 2 2 := sum_le_sum fun w hw => Nat.choose_le_choose 2 (hmissB w hw)
        _ = B.card := by simp
    have hB_le17 : B.card ≤ 17 := by
      have h1 : B.card ≤ W.card := card_le_card (filter_subset _ _)
      have hWSW : W.card + S_W.card ≤ 29 := by
        have h2 := card_le_univ (W ∪ S_W); rw [card_union_of_disjoint hWdisj, hn] at h2; omega
      omega
    have hPu_ge36 : 36 ≤ ((Nb1.erase u0).powersetCard 2).card := by
      rw [card_powersetCard, card_erase_of_mem hu0Nb]
      have : Nat.choose 9 2 ≤ Nat.choose (Nb1.card - 1) 2 := Nat.choose_le_choose 2 (by omega)
      have h36 : Nat.choose 9 2 = 36 := by decide
      omega
    obtain ⟨U0, hU0_sd⟩ := card_pos.mp (show 0 < (((Nb1.erase u0).powersetCard 2) \
        (((Nb1.erase u0).powersetCard 2).filter (fun U0 => ∃ w ∈ B, ∀ u ∈ U0, ¬ G.Adj u w))).card by
      rw [card_sdiff, inter_eq_left.mpr (filter_subset _ _)]; omega)
    have hU0Pu := (mem_sdiff.mp hU0_sd).1
    have hU0ok : ∀ w ∈ B, ∃ u ∈ U0, G.Adj u w := by
      by_contra hno; push Not at hno; exact (mem_sdiff.mp hU0_sd).2 (mem_filter.mpr ⟨hU0Pu, hno⟩)
    obtain ⟨hU0sub, hU0c⟩ := mem_powersetCard.mp hU0Pu
    let U := insert u0 U0
    have hUsub : U ⊆ Nb1 := insert_subset hu0Nb (hU0sub.trans (erase_subset _ _))
    let D0 := insert b₁ U
    have hD0_card : D0.card ≤ 4 := by
      dsimp only [D0, U]
      have h1 := card_insert_le b₁ (insert u0 U0); have h2 := card_insert_le u0 U0; omega
    have hD0_conn : (G.induce (D0 : Set V)).Connected :=
      connected_insert_star G b₁ U fun u hu => (G.mem_neighborFinset b₁ u).mp (hUsub hu)
    let D := D0 ∪ p.support.toFinset
    have hD_card : D.card ≤ 4 + ℓ := by
      have hu0_both : u0 ∈ D0 ∩ p.support.toFinset :=
        mem_inter.mpr ⟨mem_insert_of_mem (mem_insert_self _ _), List.mem_toFinset.mpr p.end_mem_support⟩
      have hpos : 1 ≤ (D0 ∩ p.support.toFinset).card := card_pos.mpr ⟨u0, hu0_both⟩
      have hcu := card_union_add_card_inter D0 p.support.toFinset
      change (D0 ∪ p.support.toFinset).card ≤ 4 + ℓ; omega
    refine hFinish D (connected_union_walk_support G D0 hD0_conn p (mem_insert_of_mem (mem_insert_self _ _)))
      (by omega) (mem_union_left _ (mem_insert_self _ _)) subset_union_right fun w hw => ?_
    by_cases hwu : G.Adj u0 w
    · exact Or.inr ⟨u0, mem_union_left _ (mem_insert_of_mem (mem_insert_self _ _)), hwu⟩
    · obtain ⟨u, hu, huw⟩ := hU0ok w (mem_filter.mpr ⟨hw, hwu⟩)
      exact Or.inr ⟨u, mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem hu)), huw⟩
  · have hW_degNb1 : ∀ w ∈ W, 7 ≤ (G.neighborFinset w ∩ Nb1).card := fun w hw => by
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
    · obtain ⟨u1, hu1⟩ := card_pos.mp
        (show 0 < (G.neighborFinset u0 ∩ Nb1).card by have := hW_degNb1 u0 hu0W; omega)
      have hu1Nb : u1 ∈ Nb1 := (mem_inter.mp hu1).2
      have hu0u1 : G.Adj u0 u1 := (G.mem_neighborFinset u0 u1).mp (mem_inter.mp hu1).1
      obtain ⟨U0', hU0'sub, hU0'c⟩ := exists_subset_card_eq
        (show 2 ≤ (Nb1.erase u1).card by rw [card_erase_of_mem hu1Nb]; omega)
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
        have hu0_both : u0 ∈ D0 ∩ p.support.toFinset :=
          mem_inter.mpr ⟨mem_insert_self _ _, List.mem_toFinset.mpr p.end_mem_support⟩
        have hpos : 1 ≤ (D0 ∩ p.support.toFinset).card := card_pos.mpr ⟨u0, hu0_both⟩
        have hcu := card_union_add_card_inter D0 p.support.toFinset
        change (D0 ∪ p.support.toFinset).card ≤ 5 + ℓ; omega
      let vprev := p.getVert (ℓ - 1)
      have hvprev_adj : G.Adj vprev u0 := by
        have h1 := p.adj_getVert_succ (i := ℓ - 1) (by omega)
        have h2 : p.getVert (ℓ - 1 + 1) = u0 := by
          rw [show ℓ - 1 + 1 = p.length by omega]; exact p.getVert_length
        rwa [h2] at h1
      have hvprev_not_Nb1 : vprev ∉ Nb1 := fun hNb => by
        obtain ⟨⟨p1, hp1⟩, _⟩ := walk_split_at G p (ℓ - 1) (by omega)
        exact hQmin p1.length (by omega) ⟨vprev, mem_union_left _ hNb, p1, rfl⟩
      have hvprev_D : vprev ∈ D :=
        mem_union_right _ (List.mem_toFinset.mpr (SimpleGraph.Walk.getVert_mem_support p (ℓ - 1)))
      have hU0_D : U0 ⊆ D := fun u hu => mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem hu))
      refine hFinish D (connected_union_walk_support G D0 hD0_conn p (mem_insert_self _ _))
        (by omega) (mem_union_left _ (mem_insert_of_mem (mem_insert_self _ _))) subset_union_right
        fun w hw => Or.inr ?_
      by_cases hvprev_z : vprev = z
      · by_cases hzw : G.Adj z w
        · exact ⟨z, hvprev_z ▸ hvprev_D, hzw⟩
        · by_contra hno; push Not at hno
          have hsub : G.neighborFinset w ⊆ S_W \ U0 := fun u hu => by
            have huw := (G.mem_neighborFinset w u).mp hu
            exact mem_sdiff.mpr ⟨hW_nbr w hw (mem_erase.mpr ⟨fun h => hzw (h ▸ huw.symm), hu⟩),
              fun huU0 => hno u (hU0_D huU0) huw.symm⟩
          have hle := card_le_card hsub
          rw [card_sdiff, inter_eq_left.mpr (hU0sub.trans hNb1_sub), G.card_neighborFinset_eq_degree] at hle
          have hdw := hrest w (fun h => hzW (h ▸ hw)); omega
      · have hvprev_SW : vprev ∈ S_W :=
          hW_nbr u0 hu0W (mem_erase.mpr ⟨hvprev_z, (G.mem_neighborFinset u0 vprev).mpr hvprev_adj.symm⟩)
        have hU4_c : (insert vprev U0).card = 4 := by
          rw [card_insert_of_notMem (fun h => hvprev_not_Nb1 (hU0sub h)), hU0c]
        obtain ⟨u, huU, huw⟩ :=
          hW_hit_4 (insert vprev U0) (insert_subset hvprev_SW (hU0sub.trans hNb1_sub)) (by omega) w hw
        rcases mem_insert.mp huU with huv | hu0'
        · exact ⟨vprev, hvprev_D, huv ▸ huw⟩
        · exact ⟨u, hU0_D hu0', huw⟩
    · have hW5 : W.card = 5 := by omega
      have hW_miss3 : ∀ w ∈ W, (Nb1 \ G.neighborFinset w).card ≤ 3 := fun w hw => by
        have hsub : (G.neighborFinset w).erase z ⊆ S_W ∩ G.neighborFinset w := fun y hy =>
          mem_inter.mpr ⟨hW_nbr w hw hy, (mem_erase.mp hy).2⟩
        have hdw := hrest w (fun h => hzW (h ▸ hw)); rw [← G.card_neighborFinset_eq_degree] at hdw
        have hge9 : 9 ≤ (S_W ∩ G.neighborFinset w).card := by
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
          have h2 : (Nb1 \ G.neighborFinset w).card = Nb1.card - (Nb1 ∩ G.neighborFinset w).card := by
            rw [card_sdiff, inter_comm]
          have h3 : (Nb1 ∩ G.neighborFinset w).card ≤ Nb1.card := card_le_card inter_subset_left
          omega
        have hex_u1 : ∃ u1 ∈ Nb1, (W'.filter (fun w => ¬ G.Adj u1 w)).card ≤ 1 := by
          have hsum : ∑ u ∈ Nb1, (W'.filter (fun w => G.Adj u w)).card =
              ∑ w ∈ W', (Nb1 ∩ G.neighborFinset w).card := by
            have h1 : ∀ u ∈ Nb1, (W'.filter (fun w => G.Adj u w)).card =
                ∑ w ∈ W', if G.Adj u w then 1 else 0 := fun u _ => by rw [card_filter]
            have h2 : ∀ w ∈ W', (Nb1 ∩ G.neighborFinset w).card =
                ∑ u ∈ Nb1, if G.Adj u w then 1 else 0 := fun w _ => by
              rw [show Nb1 ∩ G.neighborFinset w = Nb1.filter (fun u => G.Adj u w) by
                ext u; simp [mem_inter, mem_filter, G.mem_neighborFinset, adj_comm], card_filter]
            rw [sum_congr rfl h1, sum_comm, sum_congr rfl h2]
          have hlb : 4 * (Nb1.card - 3) ≤ ∑ u ∈ Nb1, (W'.filter (fun w => G.Adj u w)).card := by
            rw [hsum]
            calc 4 * (Nb1.card - 3) = ∑ _w ∈ W', (Nb1.card - 3) := by simp [hW'4]
              _ ≤ ∑ w ∈ W', (Nb1 ∩ G.neighborFinset w).card := sum_le_sum hW'_deg
          obtain ⟨u1, hu1, hhit⟩ : ∃ u1 ∈ Nb1, 3 ≤ (W'.filter (fun w => G.Adj u1 w)).card := by
            by_contra hall; push Not at hall
            have hub2 : ∑ u ∈ Nb1, (W'.filter (fun w => G.Adj u w)).card ≤ 2 * Nb1.card := by
              calc ∑ u ∈ Nb1, (W'.filter (fun w => G.Adj u w)).card
                  ≤ ∑ _u ∈ Nb1, 2 := sum_le_sum fun u hu => by have := hall u hu; omega
                _ = 2 * Nb1.card := by simp [mul_comm]
            omega
          refine ⟨u1, hu1, ?_⟩
          have h1 : (W'.filter (fun w => ¬ G.Adj u1 w)).card + (W'.filter (fun w => G.Adj u1 w)).card =
              W'.card := by rw [add_comm, filter_card_add_filter_neg_card_eq_card]
          omega
        obtain ⟨u1, hu1Nb, hrem1⟩ := hex_u1
        have hex_u2 : ∃ u2 ∈ Nb1, ∀ w ∈ W'.filter (fun w => ¬ G.Adj u1 w), G.Adj u2 w := by
          by_cases hemp : (W'.filter (fun w => ¬ G.Adj u1 w)).card = 0
          · exact ⟨u1, hu1Nb, fun w hw => absurd hw (card_eq_zero.mp hemp ▸ notMem_empty w)⟩
          · obtain ⟨w2, hw2⟩ := card_pos.mp (by omega : 0 < (W'.filter (fun w => ¬ G.Adj u1 w)).card)
            obtain ⟨u2, hu2⟩ := card_pos.mp
              (show 0 < (G.neighborFinset w2 ∩ Nb1).card by
                have := hW_degNb1 w2 (mem_of_mem_erase (mem_filter.mp hw2).1); omega)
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
          dsimp only [D0, U0]
          have h1 := card_insert_le b₁ ({u1, u2} : Finset V)
          have h2 := card_insert_le u1 ({u2} : Finset V); simp at h2; omega
        have hD0_conn : (G.induce (D0 : Set V)).Connected :=
          connected_insert_star G b₁ U0 fun u hu => (G.mem_neighborFinset b₁ u).mp (hU0sub hu)
        let D := D0 ∪ p.support.toFinset
        have hD_card : D.card ≤ 4 + ℓ := by
          have hu0_both : u0 ∈ D0 ∩ p.support.toFinset :=
            mem_inter.mpr ⟨hub ▸ mem_insert_self _ _, List.mem_toFinset.mpr p.end_mem_support⟩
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
        have hNu0_ge7 : 7 ≤ Nu0.card := hW_degNb1 u0 hu0W
        let W' := (W.erase u0).erase b₁
        have hW'3 : W'.card = 3 := by
          dsimp only [W']
          have hbu : b₁ ∈ W.erase u0 := mem_erase.mpr ⟨Ne.symm hub, hb₁W⟩
          rw [card_erase_of_mem hbu, card_erase_of_mem hu0W]; omega
        have hW'_deg : ∀ w ∈ W', Nu0.card - 3 ≤ (Nu0 ∩ G.neighborFinset w).card := fun w hw => by
          have hwW : w ∈ W := mem_of_mem_erase (mem_of_mem_erase hw)
          have h2 := hW_miss3 w hwW
          have h3 : (Nu0 \ G.neighborFinset w).card ≤ (Nb1 \ G.neighborFinset w).card :=
            card_le_card (sdiff_subset_sdiff inter_subset_right (Subset.refl _))
          have h4 : (Nu0 \ G.neighborFinset w).card = Nu0.card - (Nu0 ∩ G.neighborFinset w).card := by
            rw [card_sdiff, inter_comm]
          have h5 : (Nu0 ∩ G.neighborFinset w).card ≤ Nu0.card := card_le_card inter_subset_left
          omega
        have hex_u1 : ∃ u1 ∈ Nu0, (W'.filter (fun w => ¬ G.Adj u1 w)).card ≤ 1 := by
          have hsum : ∑ u ∈ Nu0, (W'.filter (fun w => G.Adj u w)).card =
              ∑ w ∈ W', (Nu0 ∩ G.neighborFinset w).card := by
            have h1 : ∀ u ∈ Nu0, (W'.filter (fun w => G.Adj u w)).card =
                ∑ w ∈ W', if G.Adj u w then 1 else 0 := fun u _ => by rw [card_filter]
            have h2 : ∀ w ∈ W', (Nu0 ∩ G.neighborFinset w).card =
                ∑ u ∈ Nu0, if G.Adj u w then 1 else 0 := fun w _ => by
              rw [show Nu0 ∩ G.neighborFinset w = Nu0.filter (fun u => G.Adj u w) by
                ext u; simp [mem_inter, mem_filter, G.mem_neighborFinset, adj_comm], card_filter]
            rw [sum_congr rfl h1, sum_comm, sum_congr rfl h2]
          have hlb : 3 * (Nu0.card - 3) ≤ ∑ u ∈ Nu0, (W'.filter (fun w => G.Adj u w)).card := by
            rw [hsum]
            calc 3 * (Nu0.card - 3) = ∑ _w ∈ W', (Nu0.card - 3) := by simp [hW'3]
              _ ≤ ∑ w ∈ W', (Nu0 ∩ G.neighborFinset w).card := sum_le_sum hW'_deg
          obtain ⟨u1, hu1, hhit⟩ : ∃ u1 ∈ Nu0, 2 ≤ (W'.filter (fun w => G.Adj u1 w)).card := by
            by_contra hall; push Not at hall
            have hub1 : ∑ u ∈ Nu0, (W'.filter (fun w => G.Adj u w)).card ≤ 1 * Nu0.card := by
              calc ∑ u ∈ Nu0, (W'.filter (fun w => G.Adj u w)).card
                  ≤ ∑ _u ∈ Nu0, 1 := sum_le_sum fun u hu => by have := hall u hu; omega
                _ = 1 * Nu0.card := by simp [mul_comm]
            omega
          refine ⟨u1, hu1, ?_⟩
          have h1 : (W'.filter (fun w => ¬ G.Adj u1 w)).card + (W'.filter (fun w => G.Adj u1 w)).card =
              W'.card := by rw [add_comm, filter_card_add_filter_neg_card_eq_card]
          omega
        obtain ⟨u1, hu1Nu, hrem1⟩ := hex_u1
        have hu1Nb : u1 ∈ Nb1 := (mem_inter.mp hu1Nu).2
        have hu0u1 : G.Adj u0 u1 := (G.mem_neighborFinset u0 u1).mp (mem_inter.mp hu1Nu).1
        have hex_u2 : ∃ u2 ∈ Nb1, ∀ w ∈ W'.filter (fun w => ¬ G.Adj u1 w), G.Adj u2 w := by
          by_cases hemp : (W'.filter (fun w => ¬ G.Adj u1 w)).card = 0
          · exact ⟨u1, hu1Nb, fun w hw => absurd hw (card_eq_zero.mp hemp ▸ notMem_empty w)⟩
          · obtain ⟨w2, hw2⟩ := card_pos.mp (by omega : 0 < (W'.filter (fun w => ¬ G.Adj u1 w)).card)
            have hw2W : w2 ∈ W := mem_of_mem_erase (mem_of_mem_erase (mem_filter.mp hw2).1)
            obtain ⟨u2, hu2⟩ := card_pos.mp
              (show 0 < (G.neighborFinset w2 ∩ Nb1).card by have := hW_degNb1 w2 hw2W; omega)
            refine ⟨u2, (mem_inter.mp hu2).2, fun w hw => ?_⟩
            have hweq : w = w2 := by
              have h1 : ({w, w2} : Finset V) ⊆ W'.filter (fun w => ¬ G.Adj u1 w) :=
                insert_subset hw (singleton_subset_iff.mpr hw2)
              by_contra hne; have h2 := card_le_card h1; rw [card_pair hne] at h2; omega
            exact hweq ▸ ((G.mem_neighborFinset w2 u2).mp (mem_inter.mp hu2).1).symm
        obtain ⟨u2, hu2Nb, hu2dom⟩ := hex_u2
        let U0 : Finset V := {u1, u2}
        have hU0sub : U0 ⊆ Nb1 := insert_subset hu1Nb (singleton_subset_iff.mpr hu2Nb)
        let D0 := insert u0 (insert b₁ U0)
        have hD0_card : D0.card ≤ 4 := by
          dsimp only [D0, U0]
          have h1 := card_insert_le u0 (insert b₁ {u1, u2})
          have h2 := card_insert_le b₁ ({u1, u2} : Finset V)
          have h3 := card_insert_le u1 ({u2} : Finset V); simp at h3; omega
        have hD0_conn : (G.induce (D0 : Set V)).Connected :=
          connected_insert_of_adj G (insert b₁ U0)
            (connected_insert_star G b₁ U0 fun u hu => (G.mem_neighborFinset b₁ u).mp (hU0sub hu))
            u0 u1 (mem_insert_of_mem (mem_insert_self _ _)) hu0u1.symm
        let D := D0 ∪ p.support.toFinset
        have hD_card : D.card ≤ 4 + ℓ := by
          have hu0_both : u0 ∈ D0 ∩ p.support.toFinset :=
            mem_inter.mpr ⟨mem_insert_self _ _, List.mem_toFinset.mpr p.end_mem_support⟩
          have hpos : 1 ≤ (D0 ∩ p.support.toFinset).card := card_pos.mpr ⟨u0, hu0_both⟩
          have hcu := card_union_add_card_inter D0 p.support.toFinset
          change (D0 ∪ p.support.toFinset).card ≤ 4 + ℓ; omega
        refine hFinish D (connected_union_walk_support G D0 hD0_conn p (mem_insert_self _ _))
          (by omega) (mem_union_left _ (mem_insert_of_mem (mem_insert_self _ _))) subset_union_right
          fun w hw => ?_
        by_cases hwu0 : w = u0
        · exact Or.inl (mem_union_left _ (hwu0 ▸ mem_insert_self _ _))
        · by_cases hwb1 : w = b₁
          · exact Or.inl (mem_union_left _ (mem_insert_of_mem (hwb1 ▸ mem_insert_self _ _)))
          · have hwW' : w ∈ W' := mem_erase.mpr ⟨hwb1, mem_erase.mpr ⟨hwu0, hw⟩⟩
            by_cases hu1w : G.Adj u1 w
            · exact Or.inr ⟨u1, mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))), hu1w⟩
            · exact Or.inr ⟨u2, mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))),
                hu2dom w (mem_filter.mpr ⟨hwW', hu1w⟩)⟩

/-- **Branch I (`∃ b₁ ∈ W, ¬ G.Adj b₁ z`) closure for `(s = 10, Δ = 9, a = 3)`** (with `5 ≤ W.card`):
    - If `∀ x ∈ T, (Nb1 \ N(x)).card ≤ 7`: double counting `11 * C(7,4) = 385 < 420 = 2 * C(10,4)`
      gives a 4-subset `U ⊆ Nb1` with `|RT| ≤ 1`, closing `|D| + |R| ≤ 5 + 2 + 1 + 1 = 9`.
    - Else if `∃ x₀ ∈ T, 9 ≤ (Nb1 \ N(x₀)).card`: either `Nb1 ∩ N(x₀) = ∅` (`delZ_case2b_branchI_10_9_3`)
      or `u₀ ∈ Nb1 ∩ N(x₀)` with `|BadW| ≤ 15 < 36 = C(9,2)` gives `|D| ≤ 5, |R| ≤ 4`.
    - Else (`∀ x ∈ T, miss ≤ 8`, `∃ x₀ ∈ T, miss = 8`): either `|Rem| ≤ 4` (avoid `BadW`),
      or `|Rem| = 5 ⇒ W.card = 5, |BadW| ≤ 4`, pick `y ∈ Rem ∩ T` with `|BadY| ≤ C(8,2) = 28`,
      and `4 + 28 = 32 < 36 = C(9,2)` yields `U0` dominating `W` and hitting `y`. -/
theorem delZ_hoa_branchI_10_9_3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V)
    (hrest : ∀ v : V, v ≠ z → 10 ≤ G.degree v)
    (hn : Fintype.card V = 29)
    (W S_W : Finset V) (hWdisj : Disjoint W S_W)
    (hzW : z ∉ W) (hzSW : z ∉ S_W)
    (hW_nbr : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W)
    (hW_card : 5 ≤ W.card) (hSW_eq : S_W.card = 12)
    (b₁ : V) (hb₁W : b₁ ∈ W) (hb₁_notz : ¬ G.Adj b₁ z) :
    (20 : ℝ) ≤ Ls G := by
  let T := (Finset.univ.erase z) \ (W ∪ S_W)
  let Nb1 := G.neighborFinset b₁
  let M := S_W \ Nb1
  have hNb1_sub : Nb1 ⊆ S_W := fun u hu =>
    hW_nbr b₁ hb₁W (mem_erase.mpr ⟨fun h => hb₁_notz (h ▸ (G.mem_neighborFinset b₁ u).mp hu), hu⟩)
  have hNb1_card : 10 ≤ Nb1.card := by
    rw [G.card_neighborFinset_eq_degree]; exact hrest b₁ (fun h => hzW (h ▸ hb₁W))
  have hNb_le : Nb1.card ≤ S_W.card := card_le_card hNb1_sub
  have hM_card : M.card = S_W.card - Nb1.card := by
    dsimp only [M]; rw [card_sdiff, inter_eq_left.mpr hNb1_sub]
  have hM_le2 : M.card ≤ 2 := by omega
  have hz_not_WSW : z ∉ W ∪ S_W := fun h => (mem_union.mp h).elim hzW hzSW
  have hWSW_sub : W ∪ S_W ⊆ Finset.univ.erase z :=
    fun x hx => mem_erase.mpr ⟨fun h => hz_not_WSW (h ▸ hx), mem_univ x⟩
  have hWSW_le : W.card + 12 ≤ 28 := by
    have h1 := card_le_card hWSW_sub
    rw [card_union_of_disjoint hWdisj, card_erase_of_mem (mem_univ z), card_univ] at h1; omega
  have hT_card_eq : T.card = 28 - (W.card + 12) := by
    dsimp only [T]
    rw [card_sdiff, inter_eq_left.mpr hWSW_sub, card_erase_of_mem (mem_univ z),
      card_univ, card_union_of_disjoint hWdisj]; omega
  have hT_le11 : T.card ≤ 11 := by omega
  have hT_no_W : ∀ x ∈ T, ∀ w ∈ W, ¬ G.Adj x w := fun x hxT w hwW hxw => by
    have hxz : x ≠ z := (mem_erase.mp (mem_sdiff.mp hxT).1).1
    exact (mem_sdiff.mp hxT).2 (mem_union_right _
      (hW_nbr w hwW (mem_erase.mpr ⟨hxz, (G.mem_neighborFinset w x).mpr hxw.symm⟩)))
  have hTM_disj : Disjoint T M := Finset.disjoint_left.mpr fun x hxT hxM =>
    (mem_sdiff.mp hxT).2 (mem_union_right _ (mem_sdiff.mp hxM).1)
  have hTMz_card : (insert z (T ∪ M)).card = T.card + M.card + 1 := by
    have hz_not_TM : z ∉ T ∪ M := fun h => (mem_union.mp h).elim
      (fun hT => (mem_erase.mp (mem_sdiff.mp hT).1).1 rfl) (fun hM => hzSW (mem_sdiff.mp hM).1)
    rw [card_insert_of_notMem hz_not_TM, card_union_of_disjoint hTM_disj]
  have hW_hit_4 : ∀ U : Finset V, U ⊆ S_W → 4 ≤ U.card → ∀ w ∈ W, ∃ u ∈ U, G.Adj u w :=
    fun U hUsub hU4 w hwW => by
      by_contra hno; push Not at hno
      have hsub : (G.neighborFinset w).erase z ⊆ S_W \ U := fun u hu =>
        mem_sdiff.mpr ⟨hW_nbr w hwW hu,
          fun huU => hno u huU ((G.mem_neighborFinset w u).mp (mem_erase.mp hu).2).symm⟩
      have hle := card_le_card hsub; rw [card_sdiff, inter_eq_left.mpr hUsub] at hle
      have hdw := hrest w (fun h => hzW (h ▸ hwW)); rw [← G.card_neighborFinset_eq_degree] at hdw
      by_cases hz : z ∈ G.neighborFinset w
      · have := card_erase_of_mem hz; omega
      · rw [erase_eq_of_notMem hz] at hle; omega
  have hClose_star4 : ∀ U : Finset V, U ⊆ Nb1 → U.card = 4 →
      (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card + M.card + 6 ≤ 9 → (20 : ℝ) ≤ Ls G := by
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
    have h20 : 20 ≤ Fintype.card V - D.card - R.card := by omega
    exact (show (20 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h20).trans habs
  by_cases hall : ∀ x ∈ T, (Nb1 \ G.neighborFinset x).card ≤ 7
  · have hineq : T.card * Nat.choose 7 4 < 2 * Nat.choose Nb1.card 4 :=
      (Nat.mul_le_mul_right _ hT_le11).trans_lt
        ((show 11 * Nat.choose 7 4 < 2 * Nat.choose 10 4 by decide).trans_le
          (Nat.mul_le_mul_left 2 (Nat.choose_le_choose 4 hNb1_card)))
    obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nb1 T hall hineq
    exact hClose_star4 U hUsub hUc (by omega)
  · push Not at hall
    have hCov_ge : ∀ x ∈ T, 10 + (Nb1 \ G.neighborFinset x).card + 1 ≤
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
      have h4 : 10 ≤ (G.neighborFinset x).card := by rw [G.card_neighborFinset_eq_degree]; exact hrest x hxz
      have h5 : (insert x (G.neighborFinset x ∩ insert z (T ∪ M))).card =
          (G.neighborFinset x ∩ insert z (T ∪ M)).card + 1 :=
        card_insert_of_notMem fun h => G.loopless.irrefl x ((G.mem_neighborFinset x x).mp (mem_inter.mp h).1)
      omega
    have hClose_D5 : ∀ x₀ ∈ T, ∀ u₀ ∈ Nb1, G.Adj x₀ u₀ →
        ∀ U : Finset V, U ⊆ Nb1 → u₀ ∈ U → U.card = 3 → (∀ w ∈ W, ∃ u ∈ U, G.Adj u w) →
        (∃ extra : Finset V, extra ⊆ insert z (T ∪ M) \ insert x₀ (G.neighborFinset x₀ ∩ insert z (T ∪ M)) ∧
          (∀ v ∈ extra, ∃ u ∈ U, G.Adj u v) ∧
          (insert z (T ∪ M)).card - (insert x₀ (G.neighborFinset x₀ ∩ insert z (T ∪ M))).card - extra.card ≤ 4) →
        (20 : ℝ) ≤ Ls G := by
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
        · rcases mem_insert.mp hvCov with hvx | hvN
          · exact hvnotD (hvx ▸ mem_insert_self _ _)
          · exact hvno x₀ (mem_insert_self _ _) ((G.mem_neighborFinset x₀ v).mp (mem_inter.mp hvN).1)
        · obtain ⟨u, huU, huv⟩ := hexDom v hvEx
          exact hvno u (mem_insert_of_mem (mem_insert_of_mem huU)) huv
      have hR_le : R.card ≤ 4 := by
        have h1 := card_le_card hR_sub
        rw [card_sdiff, inter_eq_left.mpr hexSub, card_sdiff, inter_eq_left.mpr hCov_sub] at h1
        dsimp only [Cov] at h1; omega
      have habs := cds_absorption G hConn D ⟨x₀, mem_insert_self _ _⟩ hD_conn
      have h20 : 20 ≤ Fintype.card V - D.card - R.card := by omega
      exact (show (20 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h20).trans habs
    have hBadPairs_le : ∀ u₀ ∈ Nb1, ∀ (B : Finset V), B ⊆ W.filter (fun w => ¬ G.Adj u₀ w) →
        (((Nb1.erase u₀).powersetCard 2).filter (fun U0 => ∃ w ∈ B, ∀ u ∈ U0, ¬ G.Adj u w)).card ≤ B.card := by
      intro u₀ hu₀Nb1 B hBsub
      have hmissB : ∀ w ∈ B, ((Nb1.erase u₀) \ G.neighborFinset w).card ≤ 2 := fun w hw => by
        have hwW : w ∈ W := (mem_filter.mp (hBsub hw)).1
        have hwu : ¬ G.Adj u₀ w := (mem_filter.mp (hBsub hw)).2
        have hsub : (G.neighborFinset w).erase z ⊆ (G.neighborFinset w ∩ Nb1.erase u₀) ∪ M := fun y hy => by
          have hySW : y ∈ S_W := hW_nbr w hwW hy; have hyN : y ∈ G.neighborFinset w := (mem_erase.mp hy).2
          by_cases hyNb : y ∈ Nb1
          · exact mem_union_left _ (mem_inter.mpr ⟨hyN, mem_erase.mpr
              ⟨fun h => hwu (h ▸ (G.mem_neighborFinset w y).mp hyN).symm, hyNb⟩⟩)
          · exact mem_union_right _ (mem_sdiff.mpr ⟨hySW, hyNb⟩)
        have hdw := hrest w (fun h => hzW (h ▸ hwW)); rw [← G.card_neighborFinset_eq_degree] at hdw
        have h1 := (card_le_card hsub).trans (card_union_le _ _)
        have h2 : (Nb1.erase u₀ \ G.neighborFinset w).card =
            (Nb1.erase u₀).card - (G.neighborFinset w ∩ Nb1.erase u₀).card := by rw [card_sdiff]
        have her : (Nb1.erase u₀).card = Nb1.card - 1 := card_erase_of_mem hu₀Nb1
        rw [h2, her]
        by_cases hz : z ∈ G.neighborFinset w
        · have := card_erase_of_mem hz; omega
        · rw [erase_eq_of_notMem hz] at h1; omega
      have hsub : ((Nb1.erase u₀).powersetCard 2).filter (fun U0 => ∃ w ∈ B, ∀ u ∈ U0, ¬ G.Adj u w) ⊆
          B.biUnion (fun w => ((Nb1.erase u₀) \ G.neighborFinset w).powersetCard 2) := fun U0 hU0 => by
        obtain ⟨hU0Pu, w, hwB, hwNo⟩ := mem_filter.mp hU0
        obtain ⟨hU0sub, hU0c⟩ := mem_powersetCard.mp hU0Pu
        exact mem_biUnion.mpr ⟨w, hwB, mem_powersetCard.mpr ⟨fun u hu => mem_sdiff.mpr ⟨hU0sub hu,
          fun hwu => hwNo u hu ((G.mem_neighborFinset w u).mp hwu).symm⟩, hU0c⟩⟩
      calc (((Nb1.erase u₀).powersetCard 2).filter (fun U0 => ∃ w ∈ B, ∀ u ∈ U0, ¬ G.Adj u w)).card
          ≤ (B.biUnion (fun w => ((Nb1.erase u₀) \ G.neighborFinset w).powersetCard 2)).card := card_le_card hsub
        _ ≤ ∑ w ∈ B, (((Nb1.erase u₀) \ G.neighborFinset w).powersetCard 2).card := card_biUnion_le
        _ = ∑ w ∈ B, Nat.choose ((Nb1.erase u₀) \ G.neighborFinset w).card 2 :=
            sum_congr rfl fun w _ => card_powersetCard 2 _
        _ ≤ ∑ _w ∈ B, Nat.choose 2 2 := sum_le_sum fun w hw => Nat.choose_le_choose 2 (hmissB w hw)
        _ = B.card := by simp
    by_cases hge_hi : ∃ x₀ ∈ T, 9 ≤ (Nb1 \ G.neighborFinset x₀).card
    · obtain ⟨x₀, hx₀T, hx₀_m⟩ := hge_hi
      by_cases hx₀_pos : 0 < (Nb1 ∩ G.neighborFinset x₀).card
      · obtain ⟨u₀, hu₀⟩ := card_pos.mp hx₀_pos
        have hu₀Nb1 : u₀ ∈ Nb1 := (mem_inter.mp hu₀).1
        have hx₀u₀ : G.Adj x₀ u₀ := (G.mem_neighborFinset x₀ u₀).mp (mem_inter.mp hu₀).2
        let B := W.filter (fun w => ¬ G.Adj u₀ w)
        have hB_le15 : B.card ≤ 15 := by
          have h1 : B.card ≤ W.card := card_le_card (filter_subset _ _)
          have hTpos : 1 ≤ T.card := card_pos.mpr ⟨x₀, hx₀T⟩; omega
        have hPu_ge36 : 36 ≤ ((Nb1.erase u₀).powersetCard 2).card := by
          rw [card_powersetCard, card_erase_of_mem hu₀Nb1]
          have : Nat.choose 9 2 ≤ Nat.choose (Nb1.card - 1) 2 := Nat.choose_le_choose 2 (by omega)
          have h36 : Nat.choose 9 2 = 36 := by decide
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
        exact delZ_case2b_branchI_10_9_3 G hConn z hrest hn W S_W hWdisj hzW hzSW hW_nbr hW_card hSW_eq
          b₁ hb₁W hb₁_notz hNb1_sub hNb1_card x₀ hx₀T hx₀_zero
    · push Not at hge_hi
      obtain ⟨x₀, hx₀T, hx₀_m⟩ := hall
      have hx₀_pos : 0 < (Nb1 ∩ G.neighborFinset x₀).card := by
        have h1 : (Nb1 \ G.neighborFinset x₀).card = Nb1.card - (Nb1 ∩ G.neighborFinset x₀).card := by
          rw [card_sdiff, inter_comm]
        have h2 := hge_hi x₀ hx₀T; omega
      obtain ⟨u₀, hu₀⟩ := card_pos.mp hx₀_pos
      have hu₀Nb1 : u₀ ∈ Nb1 := (mem_inter.mp hu₀).1
      have hx₀u₀ : G.Adj x₀ u₀ := (G.mem_neighborFinset x₀ u₀).mp (mem_inter.mp hu₀).2
      let B := W.filter (fun w => ¬ G.Adj u₀ w)
      have hPu_ge36 : 36 ≤ ((Nb1.erase u₀).powersetCard 2).card := by
        rw [card_powersetCard, card_erase_of_mem hu₀Nb1]
        have : Nat.choose 9 2 ≤ Nat.choose (Nb1.card - 1) 2 := Nat.choose_le_choose 2 (by omega)
        have h36 : Nat.choose 9 2 = 36 := by decide
        omega
      let Cov := insert x₀ (G.neighborFinset x₀ ∩ insert z (T ∪ M))
      have hCov_sub : Cov ⊆ insert z (T ∪ M) :=
        insert_subset (mem_insert_of_mem (mem_union_left _ hx₀T)) inter_subset_right
      have hRem_le : (insert z (T ∪ M) \ Cov).card ≤ 5 := by
        have := hCov_ge x₀ hx₀T; rw [card_sdiff, inter_eq_left.mpr hCov_sub]; dsimp only [Cov]; omega
      by_cases hRem_ok : (insert z (T ∪ M) \ Cov).card ≤ 4
      · have hB_le15 : B.card ≤ 15 := by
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
      · have hRem_eq : (insert z (T ∪ M) \ Cov).card = 5 := by omega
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
        have hy_miss : ((Nb1.erase u₀) \ G.neighborFinset y).card ≤ 8 :=
          (card_le_card (sdiff_subset_sdiff (erase_subset _ _) (Subset.refl _))).trans
            (by have := hge_hi y hyT; omega)
        let BadW := ((Nb1.erase u₀).powersetCard 2).filter (fun U0 => ∃ w ∈ B, ∀ u ∈ U0, ¬ G.Adj u w)
        let BadY := ((Nb1.erase u₀) \ G.neighborFinset y).powersetCard 2
        have hBadW_le : BadW.card ≤ 4 := (hBadPairs_le u₀ hu₀Nb1 B (Subset.refl _)).trans hB_le4
        have hBad_lt36 : BadW.card + BadY.card < 36 := by
          have hY : BadY.card ≤ Nat.choose 8 2 := by
            rw [card_powersetCard]; exact Nat.choose_le_choose 2 hy_miss
          have h28 : Nat.choose 8 2 = 28 := by decide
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


end WOWII190
