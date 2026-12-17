import WOWII190.DelZ_S11_HoaSpecial
import WOWII190.Absorption

/-!
# `R38_DelZ_BranchII_S.lean` — Case 2b handler at `Δ = s` for general Branch-II slack `a` (0 sorry)

Generalises `R38_DelZ_Case2b_S.delZ_case2b_a0_s` (the `a = 0` case) to `S_W.card = s − 1 + a`,
i.e. the slack `a = |S_W| − (s−1) ∈ {0,1,2,3}` Branch-II windows at `Δ = s` (s = 7..9).  The
`a = 0` case specialised `Nw = S_W` (`M = ∅`) so the tight bounds were exact; here `M = S_W \ Nw`
has `|M| ≤ a`, and the same three CDS branches close using the **subtraction-free** window facts:

* `hT_part : T.card + W.card + S_W.card + 1 = 3s` (universe partition);
* `hT_le   : T.card + W.card + a ≤ 2s`  (from `S_W.card = s−1+a`);
* `hM_Nw   : M.card + Nw.card = S_W.card` (from `Nw ⊆ S_W`).

These yield `(T ∪ M).card ≤ 2s − W.card` (shortest path), `(insert z (T ∪ M)).card ≤ 2s − 3`
(direct), and `(T ∪ M).card + W.card + Nw.card ≤ 3s − 1` (manual), exactly the three bounds the
`a = 0` proof consumed.  Target `(2s : ℝ) ≤ Ls G` (`D + R ≤ s` at `n = 3s`).
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Case 2b handler at `Δ = s`, general slack `a = |S_W| − (s−1)` (0 sorry)**. -/
theorem delZ_case2b_branchII_s (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s a : ℕ}
    (hs7 : 7 ≤ s) (hs9 : s ≤ 9)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hn : Fintype.card V = 3 * s)
    (W S_W : Finset V) (hWdisj : Disjoint W S_W) (hzW : z ∉ W) (hzSW : z ∉ S_W)
    (hW_nbr : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W)
    (hW_all_z : ∀ w ∈ W, G.Adj w z)
    (w₀ : V) (hw₀W : w₀ ∈ W)
    (hSW_card : S_W.card = s - 1 + a) (hW4 : 4 ≤ W.card)
    (x₀ : V) (hx₀T : x₀ ∈ Finset.univ.erase z \ (W ∪ S_W))
    (hmiss : s + 2 ≤ W.card + ((G.neighborFinset w₀).erase z \ G.neighborFinset x₀).card) :
    (2 * s : ℝ) ≤ Ls G := by
  classical
  let Nw := (G.neighborFinset w₀).erase z
  let M : Finset V := S_W \ Nw
  let T : Finset V := Finset.univ.erase z \ (W ∪ S_W)
  have hNw_sub : Nw ⊆ S_W := hW_nbr w₀ hw₀W
  have hNw_ge : s - 1 ≤ Nw.card := by
    have hdeg := hrest w₀ (fun h => hzW (h ▸ hw₀W)); rw [← G.card_neighborFinset_eq_degree] at hdeg
    have hz : z ∈ G.neighborFinset w₀ := (G.mem_neighborFinset w₀ z).mpr (hW_all_z w₀ hw₀W)
    dsimp only [Nw]; rw [Finset.card_erase_of_mem hz]; omega
  have hNw_le_SW : Nw.card ≤ S_W.card := Finset.card_le_card hNw_sub
  have hM_Nw : M.card + Nw.card = S_W.card := by
    dsimp only [M]; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hNw_sub]
    omega
  have hM_le : M.card ≤ a := by
    have h1 : M.card + Nw.card = S_W.card := hM_Nw
    omega
  have hz_not_WSW : z ∉ W ∪ S_W := fun h => (Finset.mem_union.mp h).elim hzW hzSW
  have hW_le2s : W.card ≤ 2 * s := by
    have hWSW_sub : W ∪ S_W ⊆ Finset.univ.erase z := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hz_not_WSW (h ▸ hx), Finset.mem_univ x⟩
    have hle := Finset.card_le_card hWSW_sub
    rw [Finset.card_union_of_disjoint hWdisj, Finset.card_erase_of_mem (Finset.mem_univ z),
        Finset.card_univ, hn, hSW_card] at hle
    omega
  have hx₀z_ne : x₀ ≠ z := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx₀T).1).1
  have hT_no_W : ∀ w ∈ W, ¬ G.Adj x₀ w := fun w hwW hxw =>
    (Finset.mem_sdiff.mp hx₀T).2 (Finset.mem_union_right _
      (hW_nbr w hwW (Finset.mem_erase.mpr ⟨hx₀z_ne, (G.mem_neighborFinset w x₀).mpr hxw.symm⟩)))
  have hT_part : T.card + W.card + S_W.card + 1 = 3 * s := by
    dsimp [T]
    have hsub : (Finset.univ.erase z \ (W ∪ S_W)) ∪ (W ∪ S_W) = Finset.univ.erase z := by
      ext x
      constructor
      · intro h
        rcases Finset.mem_union.mp h with hT | hWSW
        · exact (Finset.mem_sdiff.mp hT).1
        · exact Finset.mem_erase.mpr ⟨fun h => hz_not_WSW (h ▸ hWSW), Finset.mem_univ x⟩
      · intro hx
        by_cases hWSW : x ∈ W ∪ S_W
        · exact Finset.mem_union.mpr (Or.inr hWSW)
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hx, hWSW⟩))
    have hdisj : Disjoint (Finset.univ.erase z \ (W ∪ S_W)) (W ∪ S_W) :=
      Finset.disjoint_left.mpr fun x hx hx' => (Finset.mem_sdiff.mp hx).2 hx'
    have hcard := congrArg Finset.card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_union_of_disjoint hWdisj,
        Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, hn] at hcard
    omega
  have hT_le : T.card + W.card + a ≤ 2 * s := by
    rw [hSW_card] at hT_part
    omega
  have hTM_card : (T ∪ M).card + W.card + Nw.card ≤ 3 * s - 1 := by
    have h1 : (T ∪ M).card ≤ T.card + M.card := Finset.card_union_le T M
    omega
  by_cases hno : ∀ u ∈ Nw, ¬ G.Adj x₀ u
  · -- Case 2b (a): x₀ has no neighbour in Nw.
    have hx0_all_TMz : G.neighborFinset x₀ ⊆ insert z (T ∪ M) := by
      intro v hv
      have hxv : G.Adj x₀ v := (G.mem_neighborFinset x₀ v).mp hv
      by_cases hvz : v = z
      · exact hvz.symm ▸ Finset.mem_insert_self z (T ∪ M)
      · by_cases hvW : v ∈ W
        · exact absurd hxv (hT_no_W v hvW)
        · by_cases hvSW : v ∈ S_W
          · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
              (Finset.mem_sdiff.mpr ⟨hvSW, fun h => hno v h hxv⟩))
          · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
              (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩, fun h =>
                (Finset.mem_union.mp h).elim hvW hvSW⟩))
    by_cases hx0z : G.Adj x₀ z
    · -- (a-i) direct: D = {x₀, z, w₀}
      let D : Finset V := {x₀, z, w₀}
      have hD_card : D.card ≤ 3 := by
        dsimp only [D]; have h1 := Finset.card_insert_le x₀ ({z, w₀} : Finset V)
        have h2 := Finset.card_insert_le z ({w₀} : Finset V); simp at h2; omega
      have hD_conn : (G.induce (D : Set V)).Connected :=
        connected_insert_of_adj G {z, w₀}
          (connected_insert_star G z {w₀} fun v hv => by rw [Finset.mem_singleton.mp hv]; exact (hW_all_z w₀ hw₀W).symm)
          x₀ z (Finset.mem_insert_self _ _) hx0z.symm
      let Cov : Finset V := insert x₀ (G.neighborFinset x₀)
      have hCov_card : s + 1 ≤ Cov.card := by
        dsimp only [Cov]
        have hx0_notN : x₀ ∉ G.neighborFinset x₀ := fun h =>
          G.loopless.irrefl x₀ ((G.mem_neighborFinset x₀ x₀).mp h)
        rw [Finset.card_insert_of_notMem hx0_notN, G.card_neighborFinset_eq_degree]
        have hdegx := hrest x₀ hx₀z_ne
        omega
      have hCov_sub : Cov ⊆ insert z (T ∪ M) := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hN
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hx₀T)
        · exact hx0_all_TMz hN
      let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
      have hR_sub : R ⊆ (insert z (T ∪ M)) \ Cov := by
        intro v hv
        have hvno : ∀ u ∈ D, ¬ G.Adj u v := (Finset.mem_filter.mp hv).2
        have hv_not_D : v ∉ D := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
        have hvTMz : v ∈ insert z (T ∪ M) := by
          by_cases hvz : v = z
          · exact hvz.symm ▸ Finset.mem_insert_self z (T ∪ M)
          · by_cases hvW : v ∈ W
            · exfalso; exact hvno z (by dsimp [D]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (hW_all_z v hvW).symm
            · by_cases hvSW : v ∈ S_W
              · by_cases hvNw : v ∈ Nw
                · exfalso; exact hvno w₀ (by dsimp [D]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
                    ((G.mem_neighborFinset w₀ v).mp (Finset.mem_erase.mp hvNw).2)
                · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvSW, hvNw⟩))
              · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
                  (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩, fun h =>
                    (Finset.mem_union.mp h).elim hvW hvSW⟩))
        refine Finset.mem_sdiff.mpr ⟨hvTMz, ?_⟩
        intro hvCov
        rcases Finset.mem_insert.mp hvCov with rfl | hN
        · exact hv_not_D (by dsimp [D]; exact Finset.mem_insert_self _ _)
        · exact hvno x₀ (by dsimp [D]; exact Finset.mem_insert_self _ _)
            ((G.mem_neighborFinset x₀ v).mp hN)
      have hR_card : R.card ≤ (insert z (T ∪ M)).card - Cov.card := by
        have := Finset.card_le_card hR_sub
        rwa [Finset.card_sdiff, Finset.inter_eq_left.mpr hCov_sub] at this
      have hCov_le : Cov.card ≤ (insert z (T ∪ M)).card := Finset.card_le_card hCov_sub
      have habs := cds_absorption G hConn D ⟨x₀, by dsimp [D]; exact Finset.mem_insert_self _ _⟩ hD_conn
      have h2s : 2 * s ≤ Fintype.card V - D.card - R.card := by
        have hTMz_le : (insert z (T ∪ M)).card ≤ 2 * s - 3 := by
          have h1 : (insert z (T ∪ M)).card ≤ (T ∪ M).card + 1 := Finset.card_insert_le z (T ∪ M)
          have h2 : (T ∪ M).card ≤ T.card + M.card := Finset.card_union_le T M
          omega
        omega
      exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by
        exact_mod_cast h2s).trans habs
    · -- (a-ii) shortest path from x₀ to insert z (Nw ∪ W)
      let Q (ℓ : ℕ) : Prop := ∃ u ∈ insert z (Nw ∪ W), ∃ p : G.Walk x₀ u, p.length = ℓ
      have hQex : ∃ ℓ, Q ℓ := by
        obtain ⟨p⟩ := hConn x₀ w₀
        exact ⟨p.length, w₀, Finset.mem_insert_of_mem (Finset.mem_union_right _ hw₀W), p, rfl⟩
      let ℓ := Nat.find hQex
      obtain ⟨u0, hu0, p, hplen⟩ := Nat.find_spec hQex
      have hQmin : ∀ m < ℓ, ¬ Q m := fun m hm => Nat.find_min hQex hm
      have hℓ_ge2 : 2 ≤ ℓ := by
        by_contra hlt
        have h01 : ℓ = 0 ∨ ℓ = 1 := by omega
        rcases h01 with h0 | h1
        · have hx0eq : x₀ = u0 := SimpleGraph.Walk.eq_of_length_eq_zero (by rw [hplen]; exact h0)
          rw [← hx0eq] at hu0
          rcases Finset.mem_insert.mp hu0 with hxz | hNW
          · exact hx₀z_ne hxz
          · rcases Finset.mem_union.mp hNW with hN | hW
            · exact (Finset.mem_sdiff.mp hx₀T).2 (Finset.mem_union_right _ (hNw_sub hN))
            · exact (Finset.mem_sdiff.mp hx₀T).2 (Finset.mem_union_left _ hW)
        · have hadj : G.Adj x₀ u0 := p.adj_of_length_eq_one (by rw [hplen]; exact h1)
          rcases Finset.mem_insert.mp hu0 with hxz | hNW
          · exact hx0z (hxz ▸ hadj)
          · rcases Finset.mem_union.mp hNW with hN | hW
            · exact hno u0 hN hadj
            · exact hT_no_W u0 hW hadj
      have hx0_all_TM : G.neighborFinset x₀ ⊆ T ∪ M := by
        intro v hv
        have hxv : G.Adj x₀ v := (G.mem_neighborFinset x₀ v).mp hv
        have hvz : v ≠ z := fun h => hx0z (h ▸ hxv)
        by_cases hvW : v ∈ W; exact absurd hxv (hT_no_W v hvW)
        by_cases hvSW : v ∈ S_W
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvSW, fun hvNw => hno v hvNw hxv⟩)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩,
            fun h => (Finset.mem_union.mp h).elim hvW hvSW⟩)
      let extraIdx : Finset (Fin (ℓ + 1)) :=
        Finset.univ.filter (fun i : Fin (ℓ + 1) => 2 ≤ i.1 ∧ i.1 < ℓ)
      have hextraIdx_card : ℓ - 2 ≤ extraIdx.card := by
        have hinj : Function.Injective (fun k : Fin (ℓ - 2) => (⟨k.1 + 2, by omega⟩ : Fin (ℓ + 1))) :=
          fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
        have hsub : Finset.univ.image (fun k : Fin (ℓ - 2) => (⟨k.1 + 2, by omega⟩ : Fin (ℓ + 1))) ⊆ extraIdx := fun i hi => by
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; have hk : k.1 < ℓ - 2 := k.2; omega⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at this
        exact this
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
        dsimp only [Extra]
        rw [Finset.card_image_of_injOn (fun a _ b _ h => hgetVert_inj a b h)]
        exact hextraIdx_card
      have hExtra_props : ∀ v ∈ Extra, v ∈ T ∪ M ∧ v ∈ p.support.toFinset ∧ v ∉ insert x₀ (G.neighborFinset x₀) := fun v hv => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨_, hi2, hi_end⟩ := Finset.mem_filter.mp hi
        have hv_mem_sup : p.getVert i.1 ∈ p.support := SimpleGraph.Walk.getVert_mem_support p i.1
        have hv_not_target : p.getVert i.1 ∉ insert z (Nw ∪ W) := fun htg => by
          obtain ⟨⟨p1, hp1⟩, _⟩ := walk_split_at G p i.1 (by omega)
          exact hQmin p1.length (by omega) ⟨p.getVert i.1, htg, p1, rfl⟩
        have hv_not_Nw : p.getVert i.1 ∉ Nw := fun h => hv_not_target (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
        have hv_not_W : p.getVert i.1 ∉ W := fun h => hv_not_target (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
        have hv_not_z : p.getVert i.1 ≠ z := fun h => hv_not_target (h ▸ Finset.mem_insert_self z (Nw ∪ W))
        have hv_TM : p.getVert i.1 ∈ T ∪ M := by
          by_cases hvSW : p.getVert i.1 ∈ S_W
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvSW, hv_not_Nw⟩)
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hv_not_z, Finset.mem_univ _⟩,
              fun h => (Finset.mem_union.mp h).elim hv_not_W hvSW⟩)
        have hv_not_x0N : p.getVert i.1 ∉ insert x₀ (G.neighborFinset x₀) := fun hmem => by
          rcases Finset.mem_insert.mp hmem with heq | hN
          · have h0 : p.getVert (0 : Fin (ℓ + 1)).1 = x₀ := p.getVert_zero
            have := congrArg Fin.val (hgetVert_inj i ⟨0, by omega⟩ (heq.trans h0.symm)); dsimp at this; omega
          · have hadj0 : G.Adj x₀ (p.getVert i.1) := (G.mem_neighborFinset x₀ _).mp hN
            obtain ⟨_, ⟨p2, hp2⟩⟩ := walk_split_at G p i.1 (by omega)
            let hq : G.Walk x₀ u0 := SimpleGraph.Walk.cons hadj0 p2
            have hqlen : hq.length < ℓ := by
              change (SimpleGraph.Walk.cons hadj0 p2).length < ℓ
              rw [SimpleGraph.Walk.length_cons, hp2, hplen]; omega
            exact hQmin hq.length hqlen ⟨u0, hu0, hq, rfl⟩
        exact ⟨hv_TM, List.mem_toFinset.mpr hv_mem_sup, hv_not_x0N⟩
      let Cov := insert x₀ (G.neighborFinset x₀) ∪ Extra
      have hCov_sub : Cov ⊆ T ∪ M := by
        intro v hv
        rcases Finset.mem_union.mp hv with h1 | h2
        · rcases Finset.mem_insert.mp h1 with rfl | hN
          · exact Finset.mem_union_left _ hx₀T
          · exact hx0_all_TM hN
        · exact (hExtra_props v h2).1
      have hCov_disj : Disjoint (insert x₀ (G.neighborFinset x₀)) Extra :=
        Finset.disjoint_right.mpr fun v hv => (hExtra_props v hv).2.2
      have hCov_card : s + 1 + (ℓ - 2) ≤ Cov.card := by
        dsimp only [Cov]
        rw [Finset.card_union_of_disjoint hCov_disj]
        have hx0_notN : x₀ ∉ G.neighborFinset x₀ := fun h =>
          G.loopless.irrefl x₀ ((G.mem_neighborFinset x₀ x₀).mp h)
        rw [Finset.card_insert_of_notMem hx0_notN, G.card_neighborFinset_eq_degree]
        have hdegx := hrest x₀ hx₀z_ne
        have hExt := hExtra_card
        omega
      let D : Finset V := insert z (insert w₀ p.support.toFinset)
      have hw0_in_D : w₀ ∈ D := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have hz_in_D : z ∈ D := Finset.mem_insert_self _ _
      have hD_card : D.card ≤ ℓ + 3 := by
        have hlen_sup : p.support.toFinset.card ≤ ℓ + 1 := by
          have := List.toFinset_card_le p.support
          rw [SimpleGraph.Walk.length_support, hplen] at this; exact this
        have h1 := Finset.card_insert_le w₀ p.support.toFinset
        have h2 := Finset.card_insert_le z (insert w₀ p.support.toFinset)
        dsimp only [D]; omega
      have hD_conn : (G.induce (D : Set V)).Connected := by
        have hstart_conn : (G.induce (({x₀} : Finset V) : Set V)).Connected := by
          haveI : Nonempty (({x₀} : Finset V) : Set V) := ⟨⟨x₀, Finset.mem_singleton_self x₀⟩⟩
          exact SimpleGraph.Connected.mk fun a b => by
            have haeq : a = ⟨x₀, Finset.mem_singleton_self x₀⟩ := Subtype.ext (Finset.mem_singleton.mp a.2)
            have hbeq : b = ⟨x₀, Finset.mem_singleton_self x₀⟩ := Subtype.ext (Finset.mem_singleton.mp b.2)
            rw [haeq, hbeq]
        have hsup_conn : (G.induce (p.support.toFinset : Set V)).Connected := by
          have hs := connected_union_walk_support G ({x₀} : Finset V) hstart_conn p.reverse (Finset.mem_singleton_self x₀)
          have hset : ({x₀} ∪ p.reverse.support.toFinset : Finset V) = p.support.toFinset := by
            ext v; simp only [Finset.mem_union, Finset.mem_singleton, List.mem_toFinset,
              SimpleGraph.Walk.support_reverse, List.mem_reverse]
            exact ⟨fun h => h.elim (fun hv => hv ▸ p.start_mem_support) id, Or.inr⟩
          rw [← hset]; exact hs
        rcases Finset.mem_insert.mp hu0 with hu0z | hu0'
        · dsimp only [D]
          have hz_toFin : z ∈ p.support.toFinset := List.mem_toFinset.mpr (hu0z ▸ p.end_mem_support)
          rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem hz_toFin)]
          exact connected_insert_of_adj G p.support.toFinset hsup_conn w₀ z hz_toFin (hW_all_z w₀ hw₀W).symm
        · rcases Finset.mem_union.mp hu0' with hu0Nw | hu0W
          · have hw0u0 : G.Adj w₀ u0 := (G.mem_neighborFinset w₀ u0).mp (Finset.mem_erase.mp hu0Nw).2
            have h1 : (G.induce ((insert w₀ p.support.toFinset : Finset V) : Set V)).Connected :=
              connected_insert_of_adj G p.support.toFinset hsup_conn w₀ u0 (List.mem_toFinset.mpr p.end_mem_support) hw0u0.symm
            dsimp only [D]
            exact connected_insert_of_adj G (insert w₀ p.support.toFinset) h1 z w₀ (Finset.mem_insert_self _ _) (hW_all_z w₀ hw₀W)
          · have hzu0 : G.Adj z u0 := (hW_all_z u0 hu0W).symm
            have h1 : (G.induce ((insert z p.support.toFinset : Finset V) : Set V)).Connected :=
              connected_insert_of_adj G p.support.toFinset hsup_conn z u0 (List.mem_toFinset.mpr p.end_mem_support) hzu0.symm
            dsimp only [D]
            rw [Finset.insert_comm]
            exact connected_insert_of_adj G (insert z p.support.toFinset) h1 w₀ z (Finset.mem_insert_self _ _) (hW_all_z w₀ hw₀W).symm
      let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
      have hR_sub : R ⊆ (T ∪ M) \ Cov := by
        intro v hv
        have hvno : ∀ u ∈ D, ¬ G.Adj u v := (Finset.mem_filter.mp hv).2
        have hvnotD : v ∉ D := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
        have hvz : v ≠ z := fun h => hvnotD (h ▸ hz_in_D)
        have hvTM : v ∈ T ∪ M := by
          by_cases hvW : v ∈ W
          · exact absurd (hW_all_z v hvW).symm (hvno z hz_in_D)
          · by_cases hvSW : v ∈ S_W
            · by_cases hvNw : v ∈ Nw
              · exact absurd ((G.mem_neighborFinset w₀ v).mp (Finset.mem_erase.mp hvNw).2) (hvno w₀ hw0_in_D)
              · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvSW, hvNw⟩)
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩,
                fun h => (Finset.mem_union.mp h).elim hvW hvSW⟩)
        refine Finset.mem_sdiff.mpr ⟨hvTM, ?_⟩
        intro hvCov
        rcases Finset.mem_union.mp hvCov with h1 | h2
        · rcases Finset.mem_insert.mp h1 with rfl | hN
          · exact hvnotD (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (List.mem_toFinset.mpr p.start_mem_support)))
          · exact hvno x₀ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (List.mem_toFinset.mpr p.start_mem_support))) ((G.mem_neighborFinset x₀ v).mp hN)
        · exact hvnotD (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hExtra_props v h2).2.1))
      have hR_card : R.card ≤ (T ∪ M).card - Cov.card := by
        have := Finset.card_le_card hR_sub
        rwa [Finset.card_sdiff, Finset.inter_eq_left.mpr hCov_sub] at this
      have hCov_le : Cov.card ≤ (T ∪ M).card := Finset.card_le_card hCov_sub
      have hx0_in_D : x₀ ∈ D := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (List.mem_toFinset.mpr p.start_mem_support))
      have habs := cds_absorption G hConn D ⟨x₀, hx0_in_D⟩ hD_conn
      have h2s : 2 * s ≤ Fintype.card V - D.card - R.card := by
        have hTM_bound : (T ∪ M).card ≤ 2 * s - W.card := by
          have h2 : (T ∪ M).card ≤ T.card + M.card := Finset.card_union_le T M
          omega
        omega
      exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by
        exact_mod_cast h2s).trans habs
  · -- Case 2b (b): x₀ has a neighbour u₁ ∈ Nw.
    push Not at hno
    obtain ⟨u₁, hu₁Nw, hx₀u₁⟩ := hno
    have hNw_split : (Nw \ G.neighborFinset x₀).card + (Nw ∩ G.neighborFinset x₀).card = Nw.card := by
      rw [Finset.card_sdiff, Finset.inter_comm]
      have : (Nw ∩ G.neighborFinset x₀).card ≤ Nw.card := Finset.card_le_card Finset.inter_subset_left
      omega
    have hdeg := hrest x₀ hx₀z_ne; rw [← G.card_neighborFinset_eq_degree] at hdeg
    have hw₀u₁ : G.Adj w₀ u₁ := (G.mem_neighborFinset w₀ u₁).mp (Finset.mem_erase.mp hu₁Nw).2
    have hNx_cover : G.neighborFinset x₀ ⊆
        (Nw ∩ G.neighborFinset x₀) ∪ (G.neighborFinset x₀ ∩ (T ∪ M)) ∪ ({z} ∩ G.neighborFinset x₀) := by
      intro v hv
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
        (Nw ∩ G.neighborFinset x₀).card + (G.neighborFinset x₀ ∩ (T ∪ M)).card +
          ({z} ∩ G.neighborFinset x₀).card := by
      have h := Finset.card_le_card hNx_cover
      have h1 := Finset.card_union_le ((Nw ∩ G.neighborFinset x₀) ∪ (G.neighborFinset x₀ ∩ (T ∪ M))) ({z} ∩ G.neighborFinset x₀)
      have h2 := Finset.card_union_le (Nw ∩ G.neighborFinset x₀) (G.neighborFinset x₀ ∩ (T ∪ M))
      omega
    let Cov := insert x₀ (G.neighborFinset x₀ ∩ (T ∪ M))
    have hCov_sub : Cov ⊆ T ∪ M := Finset.insert_subset (Finset.mem_union_left _ hx₀T) Finset.inter_subset_right
    have hCov_card : Cov.card = (G.neighborFinset x₀ ∩ (T ∪ M)).card + 1 :=
      Finset.card_insert_of_notMem fun h => G.loopless.irrefl x₀ ((G.mem_neighborFinset x₀ x₀).mp (Finset.mem_inter.mp h).1)
    have hR_sub_gen : ∀ D : Finset V, x₀ ∈ D → w₀ ∈ D → z ∈ D →
        ((Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)) ⊆ (T ∪ M) \ Cov := by
      intro D hx₀D hw₀D hzD v hv
      have hvno := (Finset.mem_filter.mp hv).2; have hvnotD := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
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
      refine Finset.mem_sdiff.mpr ⟨hvTM, fun hvCov => ?_⟩
      rcases Finset.mem_insert.mp hvCov with rfl | hN
      · exact hvnotD hx₀D
      · exact hvno x₀ hx₀D ((G.mem_neighborFinset x₀ v).mp (Finset.mem_inter.mp hN).1)
    by_cases hx0z : G.Adj x₀ z
    · let D : Finset V := {x₀, z, w₀}
      have hD_card : D.card ≤ 3 := by
        dsimp only [D]; have h1 := Finset.card_insert_le x₀ ({z, w₀} : Finset V)
        have h2 := Finset.card_insert_le z ({w₀} : Finset V); simp at h2; omega
      have hD_conn : (G.induce (D : Set V)).Connected :=
        connected_insert_of_adj G {z, w₀}
          (connected_insert_star G z {w₀} fun v hv => by rw [Finset.mem_singleton.mp hv]; exact (hW_all_z w₀ hw₀W).symm)
          x₀ z (Finset.mem_insert_self _ _) hx0z.symm
      have hz_card : ({z} ∩ G.neighborFinset x₀).card ≤ 1 := by
        have := Finset.card_le_card (Finset.inter_subset_left (s₁ := ({z} : Finset V)) (s₂ := G.neighborFinset x₀))
        simpa using this
      let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
      have hR_card : R.card + Cov.card ≤ (T ∪ M).card := by
        have h1 := Finset.card_le_card (hR_sub_gen D (by simp [D]) (by simp [D]) (by simp [D]))
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hCov_sub] at h1
        have h2 : Cov.card ≤ (T ∪ M).card := Finset.card_le_card hCov_sub
        dsimp only [R]; omega
      have habs := cds_absorption G hConn D ⟨x₀, by simp [D]⟩ hD_conn
      have h2s : 2 * s ≤ Fintype.card V - D.card - R.card := by
        have hmissN : s + 2 ≤ W.card + (Nw \ G.neighborFinset x₀).card := by
          simpa [Nw] using hmiss
        omega
      exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by
        exact_mod_cast h2s).trans habs
    · let D : Finset V := {x₀, u₁, w₀, z}
      have hD_card : D.card ≤ 4 := by
        dsimp only [D]; have h1 := Finset.card_insert_le x₀ ({u₁, w₀, z} : Finset V)
        have h2 := Finset.card_insert_le u₁ ({w₀, z} : Finset V)
        have h3 := Finset.card_insert_le w₀ ({z} : Finset V); simp at h3; omega
      have hD_conn : (G.induce (D : Set V)).Connected :=
        connected_insert_of_adj G {u₁, w₀, z}
          (connected_insert_of_adj G {w₀, z}
            (connected_insert_star G w₀ {z} fun v hv => by rw [Finset.mem_singleton.mp hv]; exact hW_all_z w₀ hw₀W)
            u₁ w₀ (Finset.mem_insert_self _ _) hw₀u₁)
          x₀ u₁ (Finset.mem_insert_self _ _) hx₀u₁.symm
      have hz_card : ({z} ∩ G.neighborFinset x₀).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro v hv; rcases Finset.mem_inter.mp hv with ⟨hvz, hvn⟩
        exact hx0z ((Finset.mem_singleton.mp hvz) ▸ (G.mem_neighborFinset x₀ v).mp hvn)
      let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
      have hR_card : R.card + Cov.card ≤ (T ∪ M).card := by
        have h1 := Finset.card_le_card (hR_sub_gen D (by simp [D]) (by simp [D]) (by simp [D]))
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hCov_sub] at h1
        have h2 : Cov.card ≤ (T ∪ M).card := Finset.card_le_card hCov_sub
        dsimp only [R]; omega
      have habs := cds_absorption G hConn D ⟨x₀, by simp [D]⟩ hD_conn
      have h2s : 2 * s ≤ Fintype.card V - D.card - R.card := by
        have hmissN : s + 2 ≤ W.card + (Nw \ G.neighborFinset x₀).card := by
          simpa [Nw] using hmiss
        omega
      exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by
        exact_mod_cast h2s).trans habs

#print axioms WOWII190.delZ_case2b_branchII_s

end WOWII190
