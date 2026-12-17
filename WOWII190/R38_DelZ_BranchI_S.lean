import WOWII190.DelZ_ShortestPath_Case2b

/-!
# `R38_DelZ_BranchI_S.lean` — Branch I window budget at `Δ = s` (0 sorry)

For the `Δ = s` residual cells (`s = 7,8,9`, `n = 3s`), the window `(W, S_W)` produced by the
`JoinK1 G'` Hoa extractor satisfies `7 ≤ W.card` (from `s + 7 ≤ W.card + Δ`) and
`2 * S_W.card + 4 ≤ n = 3s`.  Branch II (`∀ w ∈ W, G.Adj w z`) with `a = 0` is closed
(`R38_DelZ_BranchII_A0` + `R38_DelZ_Case2b_S`).  Branch I is the case `∃ b₁ ∈ W, ¬ G.Adj b₁ z`.

The key structural fact (this file) is that in Branch I the neighbourhood of `b₁` *avoids* `z`,
so `Nb1 = N_G(b₁) ⊆ S_W` with `|Nb1| ≥ s`; this makes the outside-of-window remainder
`T ∪ M` (`M = S_W \ Nb1`) satisfy the **tighter** budget
`|T ∪ M| + W.card + 1 ≤ 2s` — one vertex better than the `a = 0` Branch-II budget
`|T ∪ M| + W.card = 2s`.  So Branch I at `Δ = s` is *strictly easier* than the already-closed
`a = 0` Branch-II case: the same CDS absorption (manual / direct / shortest-path split of
`R38_DelZ_Case2b_S`) closes it once the budget is fed in.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Branch I window budget at `Δ = s` (0 sorry)**.
Given the `Δ = s` window `(W, S_W)` (with `n = 3s`, `∀ w ∈ W, N_G(w)\{z} ⊆ S_W`) and a witness
`b₁ ∈ W` with `¬ G.Adj b₁ z`, conclude:
1. `N_G(b₁) ⊆ S_W`,
2. `s ≤ |N_G(b₁)|`,
3. `|S_W \ N_G(b₁)| + s ≤ |S_W|`,
4. `|univ \ {z} \ (W ∪ S_W)| = 3s − 1 − |W| − |S_W|`,
5. `|(univ \ {z} \ (W ∪ S_W)) ∪ (S_W \ N_G(b₁))| + |W| + 1 ≤ 2s`. -/
lemma delZ_branchI_s_window_budget (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) {s : ℕ} (hs1 : 1 ≤ s)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hn : Fintype.card V = 3 * s)
    (W S_W : Finset V) (hWdisj : Disjoint W S_W) (hzW : z ∉ W) (hzSW : z ∉ S_W)
    (hW_nbr : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W)
    (b₁ : V) (hb₁W : b₁ ∈ W) (hb₁z : ¬ G.Adj b₁ z) :
    (G.neighborFinset b₁ ⊆ S_W) ∧
    s ≤ (G.neighborFinset b₁).card ∧
    (S_W \ G.neighborFinset b₁).card + s ≤ S_W.card ∧
    (Finset.univ.erase z \ (W ∪ S_W)).card = 3 * s - 1 - W.card - S_W.card ∧
    ((Finset.univ.erase z \ (W ∪ S_W)) ∪ (S_W \ G.neighborFinset b₁)).card + W.card + 1 ≤ 2 * s := by
  classical
  let Nb1 := G.neighborFinset b₁
  let T : Finset V := Finset.univ.erase z \ (W ∪ S_W)
  let M : Finset V := S_W \ Nb1
  have hb₁_ne_z : b₁ ≠ z := fun h => hzW (h ▸ hb₁W)
  have hz_not_Nb1 : z ∉ Nb1 := fun h => hb₁z ((G.mem_neighborFinset b₁ z).mp h)
  have hNb1_sub : Nb1 ⊆ S_W := by
    have hsub := hW_nbr b₁ hb₁W
    simpa [Nb1, Finset.erase_eq_of_notMem hz_not_Nb1] using hsub
  have hNb1_card : s ≤ Nb1.card := by
    have hdeg := hrest b₁ hb₁_ne_z
    rw [← G.card_neighborFinset_eq_degree] at hdeg
    exact hdeg
  have hM_le : M.card + s ≤ S_W.card := by
    have hle := Finset.card_le_card hNb1_sub
    dsimp [M, Nb1]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hNb1_sub]
    omega
  have hz_not_WSW : z ∉ W ∪ S_W := fun h => (Finset.mem_union.mp h).elim hzW hzSW
  have hWSW_sub : W ∪ S_W ⊆ Finset.univ.erase z := fun x hx =>
    Finset.mem_erase.mpr ⟨fun h => hz_not_WSW (h ▸ hx), Finset.mem_univ x⟩
  have hWSW_le : W.card + S_W.card ≤ 3 * s - 1 := by
    have := Finset.card_le_card hWSW_sub
    rwa [Finset.card_union_of_disjoint hWdisj, Finset.card_erase_of_mem (Finset.mem_univ z),
        Finset.card_univ, hn] at this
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
  have hT_card : T.card = 3 * s - 1 - W.card - S_W.card := by omega
  have hTM_budget : (T ∪ M).card + W.card + 1 ≤ 2 * s := by
    have hle := Finset.card_union_le T M
    omega
  exact ⟨hNb1_sub, hNb1_card, hM_le, hT_card, hTM_budget⟩

/-- **Branch I shortest-path absorption at `Δ = s` (0 sorry)**.
`x₀ ∈ T` has no neighbour in `Nb1 = N_G(b₁)`; shortest path from `x₀` to `Nb1 ∪ W` builds a CDS
`D` with `D.card ≤ a + 2 + ℓ`; `R` is bounded by `(insert z (T ∪ M)) \ Cov`.  The `Δ = s` budget
`(insert z (T ∪ M)).card + W.card ≤ 2s` together with `a + 3 ≤ W.card` (which holds for the
`Δ = s` window, `s ∈ [7,9]`) gives `D.card + R.card ≤ s`, hence `(2s : ℝ) ≤ Ls G`. -/
theorem delZ_case2b_branchI_s (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s a : ℕ}
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hn : Fintype.card V = 3 * s)
    (W S_W : Finset V) (hWdisj : Disjoint W S_W) (hzW : z ∉ W) (hzSW : z ∉ S_W)
    (hW_nbr : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W)
    (hSW_eq : S_W.card = s - 1 + a)
    (hW_ge_a3 : a + 3 ≤ W.card)
    (ha1 : 1 ≤ a)
    (ha1_s : a + 1 ≤ s)
    (b₁ : V) (hb₁W : b₁ ∈ W) (hb₁z : ¬ G.Adj b₁ z)
    (hNb1_sub : G.neighborFinset b₁ ⊆ S_W)
    (hNb1_card : s ≤ (G.neighborFinset b₁).card)
    (hTMz_le : (insert z ((Finset.univ.erase z \ (W ∪ S_W)) ∪ (S_W \ G.neighborFinset b₁))).card + W.card ≤ 2 * s)
    (x₀ : V) (hx₀T : x₀ ∈ Finset.univ.erase z \ (W ∪ S_W))
    (hx₀_noNb1 : ∀ u ∈ G.neighborFinset b₁, ¬ G.Adj x₀ u) :
    (2 * s : ℝ) ≤ Ls G := by
  classical
  let Nb1 := G.neighborFinset b₁
  let M : Finset V := S_W \ Nb1
  let T : Finset V := Finset.univ.erase z \ (W ∪ S_W)
  have hNb1_card' : s ≤ Nb1.card := hNb1_card
  have hTMz_le' : (insert z (T ∪ M)).card + W.card ≤ 2 * s := by
    simpa [T, M] using hTMz_le
  have hT_no_W : ∀ x ∈ T, ∀ w ∈ W, ¬ G.Adj x w := by
    intro x hxT w hwW hxw
    have hxz : x ≠ z := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hxT).1).1
    have hxSW : x ∈ S_W := hW_nbr w hwW (Finset.mem_erase.mpr ⟨hxz, (G.mem_neighborFinset w x).mpr hxw.symm⟩)
    exact (Finset.mem_sdiff.mp hxT).2 (Finset.mem_union_right _ hxSW)
  have hW_hit_SW : ∀ (U : Finset V), U ⊆ S_W → a + 1 ≤ U.card →
      ∀ w ∈ W, ∃ u ∈ U, G.Adj u w := by
    intro U hUsub hUcard w hwW
    by_contra hno; push Not at hno
    have hsub : (G.neighborFinset w).erase z ⊆ S_W \ U := by
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨hW_nbr w hwW hx, fun hxU => hno x hxU ((G.mem_neighborFinset w x).mp (Finset.mem_erase.mp hx).2).symm⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hUsub] at hle
    have hdeg := hrest w (fun h => hzW (h ▸ hwW))
    rw [← G.card_neighborFinset_eq_degree] at hdeg
    by_cases hz : z ∈ G.neighborFinset w
    · rw [Finset.card_erase_of_mem hz] at hle; omega
    · rw [Finset.erase_eq_of_notMem hz] at hle; omega
  have hW_adj_Nb1 : ∀ w ∈ W, ∃ u ∈ Nb1, G.Adj w u := by
    intro w hwW
    obtain ⟨u, hu, huw⟩ := hW_hit_SW Nb1 hNb1_sub (by omega) w hwW
    exact ⟨u, hu, huw.symm⟩
  have hex_U_with_card : ∀ (k : ℕ), 1 ≤ k → k ≤ s → ∀ u0 ∈ Nb1,
      ∃ U : Finset V, U ⊆ Nb1 ∧ u0 ∈ U ∧ U.card = k := by
    intro k hk1 hks u0 hu0
    have hcard_er : k - 1 ≤ (Nb1.erase u0).card := by
      rw [Finset.card_erase_of_mem hu0]; omega
    obtain ⟨U0, hU0sub, hU0card⟩ := Finset.exists_subset_card_eq hcard_er
    have hu0not : u0 ∉ U0 := fun h => (Finset.mem_erase.mp (hU0sub h)).1 rfl
    refine ⟨insert u0 U0, ?_, Finset.mem_insert_self u0 U0, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hu0
      · exact (Finset.mem_erase.mp (hU0sub hx')).2
    · rw [Finset.card_insert_of_notMem hu0not, hU0card]; omega
  have hx0_all_TMz : G.neighborFinset x₀ ⊆ insert z (T ∪ M) := by
    intro w hw
    have hxw : G.Adj x₀ w := (G.mem_neighborFinset x₀ w).mp hw
    by_cases hwz : w = z
    · exact hwz.symm ▸ Finset.mem_insert_self z (T ∪ M)
    · by_cases hwW : w ∈ W
      · exact absurd hxw (hT_no_W x₀ hx₀T w hwW)
      · by_cases hwSW : w ∈ S_W
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_sdiff.mpr ⟨hwSW, fun h => hx₀_noNb1 w h hxw⟩))
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hwz, Finset.mem_univ w⟩, fun h =>
              (Finset.mem_union.mp h).elim hwW hwSW⟩))
  let Q (ℓ : ℕ) : Prop := ∃ u ∈ Nb1 ∪ W, ∃ p : G.Walk x₀ u, p.length = ℓ
  have hQex : ∃ ℓ, Q ℓ := by
    obtain ⟨p⟩ := hConn x₀ b₁
    exact ⟨p.length, b₁, Finset.mem_union_right _ hb₁W, p, rfl⟩
  let ℓ := Nat.find hQex
  obtain ⟨u0, hu0, p, hplen⟩ := Nat.find_spec hQex
  have hQmin : ∀ ℓ' < ℓ, ¬ Q ℓ' := fun ℓ' hlt => Nat.find_min hQex hlt
  have hℓ_ge2 : 2 ≤ ℓ := by
    cases p with
    | nil =>
      rcases Finset.mem_union.mp hu0 with hNb | hW
      · exact False.elim ((Finset.mem_sdiff.mp hx₀T).2 (Finset.mem_union_right _ (hNb1_sub hNb)))
      · exact False.elim ((Finset.mem_sdiff.mp hx₀T).2 (Finset.mem_union_left _ hW))
    | @cons _ w _ hadj rest =>
      cases rest with
      | nil =>
        rcases Finset.mem_union.mp hu0 with hNb | hW
        · exact absurd hadj (hx₀_noNb1 _ hNb)
        · exact absurd hadj (hT_no_W x₀ hx₀T _ hW)
      | cons _ _ => simp at hplen; omega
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
  let Extra : Finset V := extraIdx.image (fun i : Fin (ℓ + 1) => p.getVert i.1)
  have hgetVert_inj : ∀ i j : Fin (ℓ + 1), p.getVert i.1 = p.getVert j.1 → i = j := by
    intro i j hij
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
    dsimp [Extra]
    rw [Finset.card_image_of_injOn (fun a _ b _ h => hgetVert_inj a b h)]
    exact hextraIdx_card
  have hExtra_props : ∀ v ∈ Extra, v ∈ insert z (T ∪ M) ∧ v ∈ p.support.toFinset ∧
      v ∉ insert x₀ (G.neighborFinset x₀) := by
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
    have hv_TMz : p.getVert i.1 ∈ insert z (T ∪ M) := by
      by_cases hvz : p.getVert i.1 = z
      · exact hvz.symm ▸ Finset.mem_insert_self z (T ∪ M)
      · by_cases hvSW : p.getVert i.1 ∈ S_W
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvSW, hv_not_Nb1⟩))
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ _⟩, fun h =>
              (Finset.mem_union.mp h).elim hv_not_W hvSW⟩))
    have hv_not_x0N : p.getVert i.1 ∉ insert x₀ (G.neighborFinset x₀) := by
      intro hmem
      rcases Finset.mem_insert.mp hmem with heq | hN
      · have h0 : p.getVert (0 : Fin (ℓ + 1)).1 = x₀ := p.getVert_zero
        have := congrArg Fin.val (hgetVert_inj i ⟨0, by omega⟩ (heq.trans h0.symm))
        dsimp at this; omega
      · have hadj0 : G.Adj x₀ (p.getVert i.1) := (G.mem_neighborFinset x₀ _).mp hN
        obtain ⟨_, ⟨p2, hp2⟩⟩ := walk_split_at G p i.1 (by omega)
        let hq : G.Walk x₀ u0 := SimpleGraph.Walk.cons hadj0 p2
        have hqlen : hq.length < ℓ := by
          change (SimpleGraph.Walk.cons hadj0 p2).length < ℓ
          rw [SimpleGraph.Walk.length_cons, hp2, hplen]; omega
        exact hQmin hq.length hqlen ⟨u0, hu0, hq, rfl⟩
    exact ⟨hv_TMz, List.mem_toFinset.mpr hv_mem_sup, hv_not_x0N⟩
  let Cov := insert x₀ (G.neighborFinset x₀) ∪ Extra
  have hCov_sub : Cov ⊆ insert z (T ∪ M) := by
    intro v hv
    rcases Finset.mem_union.mp hv with h1 | h2
    · rcases Finset.mem_insert.mp h1 with rfl | hN
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hx₀T)
      · exact hx0_all_TMz hN
    · exact (hExtra_props v h2).1
  have hCov_disj : Disjoint (insert x₀ (G.neighborFinset x₀)) Extra := by
    rw [Finset.disjoint_right]; intro v hv; exact (hExtra_props v hv).2.2
  have hCov_card : s + 1 + (ℓ - 2) ≤ Cov.card := by
    dsimp [Cov]
    rw [Finset.card_union_of_disjoint hCov_disj]
    have hx0_notN : x₀ ∉ G.neighborFinset x₀ := fun h =>
      G.loopless.irrefl x₀ ((G.mem_neighborFinset x₀ x₀).mp h)
    rw [Finset.card_insert_of_notMem hx0_notN, G.card_neighborFinset_eq_degree]
    have hdegx := hrest x₀ (fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx₀T).1).1 h)
    have hExt := hExtra_card
    omega
  have hCov_le_TMz : Cov.card ≤ (insert z (T ∪ M)).card := Finset.card_le_card hCov_sub
  have hex_D : ∃ D : Finset V, (G.induce (D : Set V)).Connected ∧
      D.card ≤ a + 2 + ℓ ∧ b₁ ∈ D ∧ p.support.toFinset ⊆ D ∧
      (∀ w ∈ W, ∃ d ∈ D, G.Adj d w) := by
    rcases Finset.mem_union.mp hu0 with hu0Nb | hu0W
    · obtain ⟨U, hUsub, hu0U, hUcard⟩ := hex_U_with_card (a + 1) (by omega) (by omega) u0 hu0Nb
      let D0 := insert b₁ U
      have hD0_conn : (G.induce (D0 : Set V)).Connected :=
        connected_insert_star G b₁ U fun u hu => (G.mem_neighborFinset b₁ u).mp (hUsub hu)
      have hb1_not_U : b₁ ∉ U := fun h =>
        G.loopless.irrefl b₁ ((G.mem_neighborFinset b₁ b₁).mp (hUsub h))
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
      refine ⟨D, connected_union_walk_support G D0 hD0_conn p (Finset.mem_insert_of_mem hu0U),
        hD_card, Finset.mem_union_left _ (Finset.mem_insert_self _ _), Finset.subset_union_right, ?_⟩
      intro w hw
      obtain ⟨u, huU, huw⟩ := hW_hit_SW U (hUsub.trans hNb1_sub) (by omega) w hw
      exact ⟨u, Finset.mem_union_left _ (Finset.mem_insert_of_mem huU), huw⟩
    · let vprev := p.getVert (ℓ - 1)
      have hvprev_adj : G.Adj vprev u0 := by
        have h1 := p.adj_getVert_succ (i := ℓ - 1) (by omega)
        have h2 : p.getVert (ℓ - 1 + 1) = u0 := by
          rw [show ℓ - 1 + 1 = p.length by omega]; exact p.getVert_length
        rwa [h2] at h1
      have hvprev_not_Nb1 : vprev ∉ Nb1 := by
        intro hNb
        obtain ⟨⟨p1, hp1⟩, _⟩ := walk_split_at G p (ℓ - 1) (by omega)
        exact hQmin p1.length (by omega) ⟨vprev, Finset.mem_union_left _ hNb, p1, rfl⟩
      have ha_pos : 1 ≤ a := ha1
      obtain ⟨u1, hu1Nb, hu0u1⟩ := hW_adj_Nb1 u0 hu0W
      obtain ⟨U0, hU0sub, hu1U0, hU0card⟩ := hex_U_with_card a ha_pos (by omega) u1 hu1Nb
      let D0 := insert u0 (insert b₁ U0)
      have hD0_conn : (G.induce (D0 : Set V)).Connected :=
        connected_insert_of_adj G (insert b₁ U0)
          (connected_insert_star G b₁ U0 fun u hu => (G.mem_neighborFinset b₁ u).mp (hU0sub hu))
          u0 u1 (Finset.mem_insert_of_mem hu1U0) hu0u1.symm
      have hD0_card : D0.card ≤ a + 2 := by
        calc D0.card ≤ (insert b₁ U0).card + 1 := Finset.card_insert_le _ _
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
      have hvprev_D : vprev ∈ D :=
        Finset.mem_union_right _ (List.mem_toFinset.mpr (SimpleGraph.Walk.getVert_mem_support p (ℓ - 1)))
      have hU0_D : U0 ⊆ D := fun u hu =>
        Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu))
      refine ⟨D, connected_union_walk_support G D0 hD0_conn p (Finset.mem_insert_self _ _),
        hD_card, Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
        Finset.subset_union_right, ?_⟩
      by_cases hvprev_z : vprev = z
      · intro w hw
        by_cases hzw : G.Adj z w
        · exact ⟨z, hvprev_z ▸ hvprev_D, hzw⟩
        · by_contra hno; push Not at hno
          have hsub : G.neighborFinset w ⊆ S_W \ U0 := fun u hu => by
            have huw : G.Adj w u := (G.mem_neighborFinset w u).mp hu
            have huz : u ≠ z := fun h => hzw (h ▸ huw.symm)
            exact Finset.mem_sdiff.mpr ⟨hW_nbr w hw (Finset.mem_erase.mpr ⟨huz, hu⟩),
              fun huU0 => hno u (hU0_D huU0) huw.symm⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (hU0sub.trans hNb1_sub),
              G.card_neighborFinset_eq_degree] at hle
          have hdw := hrest w (fun h => hzW (h ▸ hw))
          omega
      · have hvprev_SW : vprev ∈ S_W :=
          hW_nbr u0 hu0W (Finset.mem_erase.mpr ⟨hvprev_z, (G.mem_neighborFinset u0 vprev).mpr hvprev_adj.symm⟩)
        let U := insert vprev U0
        have hvprev_not_U0 : vprev ∉ U0 := fun h => hvprev_not_Nb1 (hU0sub h)
        have hU_card : U.card = a + 1 := by
          dsimp [U]; rw [Finset.card_insert_of_notMem hvprev_not_U0, hU0card]
        have hU_sub_SW : U ⊆ S_W := Finset.insert_subset hvprev_SW (hU0sub.trans hNb1_sub)
        intro w hw
        obtain ⟨u, huU, huw⟩ := hW_hit_SW U hU_sub_SW (by omega) w hw
        refine ⟨u, ?_, huw⟩
        rcases Finset.mem_insert.mp huU with rfl | hu0'
        · exact hvprev_D
        · exact hU0_D hu0'
  obtain ⟨D, hD_conn, hD_card, hb1D, hp_sub_D, hW_dom⟩ := hex_D
  let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
  have hx0_in_D : x₀ ∈ D := hp_sub_D (List.mem_toFinset.mpr p.start_mem_support)
  have hR_sub : R ⊆ (insert z (T ∪ M)) \ Cov := by
    intro v hv
    have hvno : ∀ u ∈ D, ¬ G.Adj u v := (Finset.mem_filter.mp hv).2
    have hvTM : v ∈ insert z (T ∪ M) := by
      by_cases hvW : v ∈ W
      · exfalso; obtain ⟨d, hdD, hdv⟩ := hW_dom v hvW; exact hvno d hdD hdv
      · by_cases hvSW : v ∈ S_W
        · by_cases hvNb1 : v ∈ Nb1
          · exfalso; exact hvno b₁ hb1D ((G.mem_neighborFinset b₁ v).mp hvNb1)
          · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvSW, hvNb1⟩))
        · by_cases hvz : v = z
          · rw [hvz]; exact Finset.mem_insert_self z (T ∪ M)
          · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
              (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩, fun h =>
                (Finset.mem_union.mp h).elim hvW hvSW⟩))
    refine Finset.mem_sdiff.mpr ⟨hvTM, ?_⟩
    intro hvCov
    rcases Finset.mem_union.mp hvCov with h1 | h2
    · rcases Finset.mem_insert.mp h1 with rfl | hN
      · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2 hx0_in_D
      · exact (Finset.mem_filter.mp hv).2 x₀ hx0_in_D ((G.mem_neighborFinset x₀ v).mp hN)
    · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2 (hp_sub_D (hExtra_props v h2).2.1)
  have hR_card : R.card ≤ (insert z (T ∪ M)).card - Cov.card := by
    have := Finset.card_le_card hR_sub
    rwa [Finset.card_sdiff, Finset.inter_eq_left.mpr hCov_sub] at this
  have hDR : D.card + R.card ≤ s := by omega
  have habs := cds_absorption G hConn D ⟨x₀, hx0_in_D⟩ hD_conn
  have h2s : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
  exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by
    exact_mod_cast h2s).trans habs

/-- **Branch-I split certificate at `Δ = s`** (the `SplitCert1 s s A` instance). -/
def SplitCert1_s (s a : ℕ) : Prop :=
  1 ≤ a → ∃ q : ℕ, 1 ≤ q ∧ q ≤ a + 1 ∧
    (q ≤ a → (2 * s - a - 1) * Nat.choose (a - 1) (q - 1) < Nat.choose (s - 1) (q - 1)) ∧
    ∃ u : ℕ, a + 1 ≤ u ∧ u ≤ s - a - 1 ∧
      (2 * s - 3 - a) * Nat.choose (s + q - 3) u < (s - u - a) * Nat.choose s u

/-- **Branch I absorption at `Δ = s` (manual + shortest-path + 2a, 0 sorry)**.
Given the `Δ = s` window `(W, S_W)` (with `n = 3s`, `7 ≤ W.card`, `2·|S_W|+4 ≤ 3s`), a Branch-I
witness `b₁ ∈ W` (`¬ G.Adj b₁ z`), and the split certificate `SplitCert1_s s (|S_W| − (s−1))`,
conclude `(2s : ℝ) ≤ Ls G`.  Splits `x₀ ∈ T` with `s + q − 2 ≤ |N_G(b₁) \ N_G(x₀)|` into the
shortest-path case (`delZ_case2b_branchI_s`) and the manual binomial case; the complementary
`miss ≤ s + q − 3` region is the 2a pigeonhole case. -/
theorem delZ_hoa_branchI_s (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s a : ℕ} (hs7 : 7 ≤ s) (hs9 : s ≤ 9)
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hn : Fintype.card V = 3 * s)
    (W S_W : Finset V) (hWdisj : Disjoint W S_W) (hzW : z ∉ W) (hzSW : z ∉ S_W)
    (hW_nbr : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W)
    (hW_card : 7 ≤ W.card)
    (hSW_hi : 2 * S_W.card + 4 ≤ 3 * s)
    (hSW_eq : S_W.card = s - 1 + a)
    (b₁ : V) (hb₁W : b₁ ∈ W) (hb₁z : ¬ G.Adj b₁ z)
    (hCert : SplitCert1_s s a) :
    (2 * s : ℝ) ≤ Ls G := by
  classical
  let Nb1 := G.neighborFinset b₁
  let T : Finset V := Finset.univ.erase z \ (W ∪ S_W)
  let M : Finset V := S_W \ Nb1
  have hNb1_sub : Nb1 ⊆ S_W := by
    have hsub := hW_nbr b₁ hb₁W
    have hz_not : z ∉ Nb1 := fun h => hb₁z ((G.mem_neighborFinset b₁ z).mp h)
    simpa [Nb1, Finset.erase_eq_of_notMem hz_not] using hsub
  have hNb1_card : s ≤ Nb1.card := by
    have hdeg := hrest b₁ (fun h => hzW (h ▸ hb₁W))
    rw [← G.card_neighborFinset_eq_degree] at hdeg
    exact hdeg
  have hNb1_le_SW : Nb1.card ≤ S_W.card := Finset.card_le_card hNb1_sub
  have ha1 : 1 ≤ a := by omega
  have ha1_s : a + 1 ≤ s := by omega
  have hW_ge_a3 : a + 3 ≤ W.card := by omega
  obtain ⟨q, hq1, hq2, hqineq, u, hulo, huhi, huineq⟩ := hCert ha1
  have hM_card : M.card = S_W.card - Nb1.card := by
    dsimp [M]; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hNb1_sub]
  have hTM_disj : Disjoint T M := Finset.disjoint_left.mpr fun x hxT hxM =>
    (Finset.mem_sdiff.mp hxT).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp hxM).1)
  have hTMz_card : (insert z (T ∪ M)).card = T.card + M.card + 1 := by
    have hz_not_TM : z ∉ T ∪ M := fun h => by
      rcases Finset.mem_union.mp h with hT | hM
      · exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hT).1).1 rfl
      · exact hzSW (Finset.mem_sdiff.mp hM).1
    rw [Finset.card_insert_of_notMem hz_not_TM, Finset.card_union_of_disjoint hTM_disj]
  have hz_not_WSW : z ∉ W ∪ S_W := fun h => (Finset.mem_union.mp h).elim hzW hzSW
  have hWSW_sub : W ∪ S_W ⊆ Finset.univ.erase z := fun x hx =>
    Finset.mem_erase.mpr ⟨fun h => hz_not_WSW (h ▸ hx), Finset.mem_univ x⟩
  have hT_card : T.card = 3 * s - 1 - W.card - S_W.card := by
    dsimp [T]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hWSW_sub,
        Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ,
        Finset.card_union_of_disjoint hWdisj, hn]
    omega
  have hT_le : T.card ≤ 2 * s - 3 - a := by omega
  have hT_no_W : ∀ x ∈ T, ∀ w ∈ W, ¬ G.Adj x w := by
    intro x hxT w hwW hxw
    have hxz : x ≠ z := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hxT).1).1
    have hxSW : x ∈ S_W := hW_nbr w hwW (Finset.mem_erase.mpr ⟨hxz, (G.mem_neighborFinset w x).mpr hxw.symm⟩)
    exact (Finset.mem_sdiff.mp hxT).2 (Finset.mem_union_right _ hxSW)
  have hW_hit_U : ∀ U : Finset V, U ⊆ S_W → a + 1 ≤ U.card → ∀ w ∈ W, ∃ u ∈ U, G.Adj u w := by
    intro U hUsub hUcard w hwW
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
  have hPigeon : ∀ (B Nb : Finset V) (uu dmax bnd c : ℕ),
      (∀ x ∈ B, (Nb \ G.neighborFinset x).card ≤ dmax) →
      c * Nat.choose dmax uu < bnd * Nat.choose Nb.card uu →
      (hBcard : B.card ≤ c) →
      ∃ U ∈ Nb.powersetCard uu, (B.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card < bnd := by
    intro B Nb uu dmax bnd c hmiss hineq hBcard
    let Pu := Nb.powersetCard uu
    let RT (U : Finset V) := B.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)
    have hsum_eq : ∑ U ∈ Pu, (RT U).card =
        ∑ x ∈ B, ((Nb \ G.neighborFinset x).powersetCard uu).card := by
      have h1 : ∀ U ∈ Pu, (RT U).card = ∑ x ∈ B, if U ⊆ Nb \ G.neighborFinset x then 1 else 0 := by
        intro U hU
        have hUsub := (Finset.mem_powersetCard.mp hU).1
        rw [Finset.card_filter]; refine Finset.sum_congr rfl fun x _ => ?_
        have hiff : (∀ w ∈ U, ¬ G.Adj w x) ↔ U ⊆ Nb \ G.neighborFinset x :=
          ⟨fun h w hw => Finset.mem_sdiff.mpr ⟨hUsub hw, fun hwx => h w hw ((G.mem_neighborFinset x w).mp hwx).symm⟩,
           fun h w hw hwx => (Finset.mem_sdiff.mp (h hw)).2 ((G.mem_neighborFinset x w).mpr hwx.symm)⟩
        simp [hiff]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      have h2 : (Nb \ G.neighborFinset x).powersetCard uu =
          Pu.filter (fun U => U ⊆ Nb \ G.neighborFinset x) := by
        ext U; simp only [Pu, Finset.mem_powersetCard, Finset.mem_filter]
        exact ⟨fun ⟨hs, hc⟩ => ⟨⟨hs.trans Finset.sdiff_subset, hc⟩, hs⟩, fun ⟨⟨_, hc⟩, hs⟩ => ⟨hs, hc⟩⟩
      rw [h2, Finset.card_filter]
    have hsum_lt : ∑ U ∈ Pu, (RT U).card < bnd * Pu.card := by
      rw [hsum_eq, Finset.card_powersetCard]
      have hle1 : ∑ x ∈ B, ((Nb \ G.neighborFinset x).powersetCard uu).card ≤
          B.card * Nat.choose dmax uu := by
        calc ∑ x ∈ B, ((Nb \ G.neighborFinset x).powersetCard uu).card
            = ∑ x ∈ B, Nat.choose (Nb \ G.neighborFinset x).card uu :=
              Finset.sum_congr rfl fun x _ => Finset.card_powersetCard uu _
          _ ≤ ∑ _x ∈ B, Nat.choose dmax uu :=
              Finset.sum_le_sum fun x hx => Nat.choose_le_choose uu (hmiss x hx)
          _ = B.card * Nat.choose dmax uu := by simp
      have hle2 : B.card * Nat.choose dmax uu ≤ c * Nat.choose dmax uu :=
        Nat.mul_le_mul_right _ hBcard
      exact lt_of_le_of_lt (hle1.trans hle2) hineq
    by_contra hall; push Not at hall
    have hge : bnd * Pu.card ≤ ∑ U ∈ Pu, (RT U).card := by
      calc bnd * Pu.card = ∑ _U ∈ Pu, bnd := by simp [mul_comm]
        _ ≤ ∑ U ∈ Pu, (RT U).card := Finset.sum_le_sum hall
    omega
  have hM_le : M.card + s ≤ S_W.card := by
    have hle := Finset.card_le_card hNb1_sub
    dsimp [M]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hNb1_sub]
    omega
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
  have hTM_budget : (T ∪ M).card + W.card + 1 ≤ 2 * s := by
    have hle := Finset.card_union_le T M
    omega
  by_cases hCase2 : ∃ x₀ ∈ T, s + q - 2 ≤ (Nb1 \ G.neighborFinset x₀).card
  · obtain ⟨x₀, hx₀T, hmiss_hi⟩ := hCase2
    have hx₀z : x₀ ≠ z := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx₀T).1).1
    have hsub_x₀ : G.neighborFinset x₀ ⊆
        (Nb1 ∩ G.neighborFinset x₀) ∪ (G.neighborFinset x₀ ∩ (insert z (T ∪ M))) := by
      intro w hw
      have hxw := (G.mem_neighborFinset x₀ w).mp hw
      by_cases hwNb1 : w ∈ Nb1
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hwNb1, hw⟩)
      · refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw, ?_⟩)
        by_cases hwz : w = z
        · exact hwz ▸ Finset.mem_insert_self _ _
        · apply Finset.mem_insert_of_mem
          by_cases hwSW : w ∈ S_W
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwSW, hwNb1⟩)
          · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hwz, Finset.mem_univ w⟩, fun hm => ?_⟩)
            exact (Finset.mem_union.mp hm).elim (fun hwW => hT_no_W x₀ hx₀T w hwW hxw) hwSW
    have hx₀_deg : s ≤ (G.neighborFinset x₀).card := by
      rw [G.card_neighborFinset_eq_degree]; exact hrest x₀ hx₀z
    have hx₀_cov_card : 2 * s + q - 2 ≤ (G.neighborFinset x₀ ∩ insert z (T ∪ M)).card + Nb1.card := by
      have hle := (Finset.card_le_card hsub_x₀).trans (Finset.card_union_le _ _)
      have hdiff : (Nb1 \ G.neighborFinset x₀).card = Nb1.card - (Nb1 ∩ G.neighborFinset x₀).card := by
        rw [Finset.card_sdiff, Finset.inter_comm]
      have hle_Nb1 : (Nb1 ∩ G.neighborFinset x₀).card ≤ Nb1.card := Finset.card_le_card Finset.inter_subset_left
      omega
    have hx₀_not_in_N : x₀ ∉ G.neighborFinset x₀ ∩ insert z (T ∪ M) := fun h =>
      G.loopless.irrefl x₀ ((G.mem_neighborFinset x₀ x₀).mp (Finset.mem_inter.mp h).1)
    by_cases hx₀_Nb1_pos : 0 < (Nb1 ∩ G.neighborFinset x₀).card
    swap
    · have hx₀_noNb1 : ∀ u' ∈ G.neighborFinset b₁, ¬ G.Adj x₀ u' := fun u' hu hxu =>
        hx₀_Nb1_pos (Finset.card_pos.mpr ⟨u', Finset.mem_inter.mpr ⟨hu, (G.mem_neighborFinset x₀ u').mpr hxu⟩⟩)
      have hTMz_le_short : (insert z (T ∪ M)).card + W.card ≤ 2 * s := by
        have h1 := Finset.card_insert_le z (T ∪ M)
        omega
      exact delZ_case2b_branchI_s G hConn z (s := s) (a := a) hrest hn W S_W hWdisj hzW hzSW hW_nbr
        hSW_eq hW_ge_a3 ha1 ha1_s b₁ hb₁W hb₁z hNb1_sub hNb1_card
        (by simpa [T, M] using hTMz_le_short) x₀ hx₀T hx₀_noNb1
    · obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hx₀_Nb1_pos
      have hu₀Nb1 : u₀ ∈ Nb1 := (Finset.mem_inter.mp hu₀).1
      have hx₀u₀ : G.Adj x₀ u₀ := (G.mem_neighborFinset x₀ u₀).mp (Finset.mem_inter.mp hu₀).2
      have ha_le_er : a ≤ (Nb1.erase u₀).card := by rw [Finset.card_erase_of_mem hu₀Nb1]; omega
      have hexU0 : ∃ U0 : Finset V, U0 ⊆ Nb1.erase u₀ ∧ U0.card ≤ q - 1 ∧
          (∀ w ∈ W, ∃ u' ∈ insert u₀ U0, G.Adj u' w) := by
        by_cases hqa : q ≤ a
        · have hBcard : (W.filter (fun w => ¬ G.Adj u₀ w)).card ≤ 2 * s - a - 1 := by
            have h1 : (W.filter (fun w => ¬ G.Adj u₀ w)).card ≤ W.card :=
              Finset.card_le_card (Finset.filter_subset _ _)
            have hTpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨x₀, hx₀T⟩
            omega
          have hmissB : ∀ x ∈ W.filter (fun w => ¬ G.Adj u₀ w),
              ((Nb1.erase u₀) \ G.neighborFinset x).card ≤ a - 1 := by
            clear hqineq
            intro x hx
            have hxW : x ∈ W := (Finset.mem_filter.mp hx).1
            have hxn : ¬ G.Adj u₀ x := (Finset.mem_filter.mp hx).2
            have hu0_in : u₀ ∈ Nb1 \ G.neighborFinset x :=
              Finset.mem_sdiff.mpr ⟨hu₀Nb1, fun h => hxn ((G.mem_neighborFinset x u₀).mp h).symm⟩
            have hcard_er : ((Nb1.erase u₀) \ G.neighborFinset x).card ≤ (Nb1 \ G.neighborFinset x).card - 1 := by
              have hsub_er : (Nb1.erase u₀) \ G.neighborFinset x ⊆ (Nb1 \ G.neighborFinset x).erase u₀ := by
                intro y hy
                obtain ⟨hye, hmiss⟩ := Finset.mem_sdiff.mp hy
                obtain ⟨hyne, hyin⟩ := Finset.mem_erase.mp hye
                exact Finset.mem_erase.mpr ⟨hyne, Finset.mem_sdiff.mpr ⟨hyin, hmiss⟩⟩
              calc ((Nb1.erase u₀) \ G.neighborFinset x).card
                  ≤ ((Nb1 \ G.neighborFinset x).erase u₀).card := Finset.card_le_card hsub_er
                _ = (Nb1 \ G.neighborFinset x).card - 1 := Finset.card_erase_of_mem hu0_in
            have hNb1_miss : (Nb1 \ G.neighborFinset x).card ≤ a := by
              have hx_sub : (G.neighborFinset x).erase z ⊆ S_W := hW_nbr x hxW
              have hx_deg : s - 1 ≤ ((G.neighborFinset x).erase z).card := by
                have hd := hrest x (fun h => hzW (h ▸ hxW))
                rw [← G.card_neighborFinset_eq_degree] at hd
                by_cases hzx : z ∈ G.neighborFinset x
                · rw [Finset.card_erase_of_mem hzx]; omega
                · rw [Finset.erase_eq_of_notMem hzx]; omega
              have hmiss_SW : (S_W \ G.neighborFinset x).card ≤ a := by
                have hsub1 : (G.neighborFinset x).erase z ⊆ S_W ∩ G.neighborFinset x := fun y hy =>
                  Finset.mem_inter.mpr ⟨hx_sub hy, (Finset.mem_erase.mp hy).2⟩
                have hc1 := Finset.card_le_card hsub1
                have hsd : (S_W \ G.neighborFinset x).card = S_W.card - (S_W ∩ G.neighborFinset x).card := by
                  have h := Finset.card_sdiff_add_card_inter S_W (G.neighborFinset x)
                  omega
                omega
              have hss : Nb1 \ G.neighborFinset x ⊆ S_W \ G.neighborFinset x := fun y hy =>
                Finset.mem_sdiff.mpr ⟨hNb1_sub (Finset.mem_sdiff.mp hy).1, (Finset.mem_sdiff.mp hy).2⟩
              exact le_trans (Finset.card_le_card hss) hmiss_SW
            omega
          have her_ge : s - 1 ≤ (Nb1.erase u₀).card := by
            rw [Finset.card_erase_of_mem hu₀Nb1]; omega
          have hch_er : Nat.choose (s - 1) (q - 1) ≤ Nat.choose (Nb1.erase u₀).card (q - 1) :=
            Nat.choose_le_choose (q - 1) her_ge
          have hineq_q : (2 * s - a - 1) * Nat.choose (a - 1) (q - 1) <
              1 * Nat.choose (Nb1.erase u₀).card (q - 1) := by
            rw [one_mul]; exact lt_of_lt_of_le (hqineq hqa) hch_er
          obtain ⟨U0, hU0Pu, hRT0⟩ :=
            hPigeon (W.filter (fun w => ¬ G.Adj u₀ w)) (Nb1.erase u₀) (q - 1) (a - 1) 1
              (2 * s - a - 1) hmissB hineq_q hBcard
          obtain ⟨hU0sub, hU0card⟩ := Finset.mem_powersetCard.mp hU0Pu
          refine ⟨U0, hU0sub, by omega, fun w hwW => ?_⟩
          by_cases hwu : G.Adj u₀ w
          · exact ⟨u₀, Finset.mem_insert_self _ _, hwu⟩
          · by_contra hno; push Not at hno
            have hmem : w ∈ (W.filter (fun w => ¬ G.Adj u₀ w)).filter (fun x => ∀ u' ∈ U0, ¬ G.Adj u' x) :=
              Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hwW, hwu⟩,
                fun u' hu' => hno u' (Finset.mem_insert_of_mem hu')⟩
            have hpos := Finset.card_pos.mpr ⟨w, hmem⟩
            omega
        · have hqae : q = a + 1 := by omega
          obtain ⟨U0, hU0_sub, hU0_card⟩ := Finset.exists_subset_card_eq ha_le_er
          have hUsubSW : insert u₀ U0 ⊆ S_W := by
            intro y hy
            rcases Finset.mem_insert.mp hy with rfl | hyU
            · exact hNb1_sub hu₀Nb1
            · exact hNb1_sub (Finset.mem_erase.mp (hU0_sub hyU)).2
          have hu0_not : u₀ ∉ U0 := fun h => (Finset.mem_erase.mp (hU0_sub h)).1 rfl
          have hUc : (insert u₀ U0).card = a + 1 := by
            rw [Finset.card_insert_of_notMem hu0_not, hU0_card]
          exact ⟨U0, hU0_sub, by omega, fun w hwW => hW_hit_U (insert u₀ U0) hUsubSW (by omega) w hwW⟩
      obtain ⟨U0, hU0_sub, hU0_card, hU_dom_W⟩ := hexU0
      let U := insert u₀ U0
      have hu₀_not_U0 : u₀ ∉ U0 := fun h => (Finset.mem_erase.mp (hU0_sub h)).1 rfl
      have hU_sub_Nb1 : U ⊆ Nb1 := Finset.insert_subset hu₀Nb1 (hU0_sub.trans (Finset.erase_subset _ _))
      have hU_card : U.card ≤ q := by dsimp [U]; rw [Finset.card_insert_of_notMem hu₀_not_U0]; omega
      let D := insert x₀ (insert b₁ U)
      have hD_card : D.card ≤ q + 2 := by
        calc D.card ≤ (insert b₁ U).card + 1 := Finset.card_insert_le _ _
          _ ≤ U.card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
          _ ≤ q + 2 := by omega
      have hD_conn : (G.induce (D : Set V)).Connected :=
        connected_insert_of_adj G (insert b₁ U)
          (connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (hU_sub_Nb1 hw))
          x₀ u₀ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hx₀u₀.symm
      let Cov := insert x₀ (G.neighborFinset x₀ ∩ insert z (T ∪ M))
      have hCov_sub : Cov ⊆ insert z (T ∪ M) :=
        Finset.insert_subset (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx₀T)) Finset.inter_subset_right
      have hCov_card : Cov.card = (G.neighborFinset x₀ ∩ insert z (T ∪ M)).card + 1 :=
        Finset.card_insert_of_notMem hx₀_not_in_N
      let R := (Finset.univ \ D).filter (fun v => ∀ w ∈ D, ¬ G.Adj w v)
      have hR_sub : R ⊆ insert z (T ∪ M) \ Cov := by
        intro v hv
        have hvnotD := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
        have hvno := (Finset.mem_filter.mp hv).2
        refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
        · by_cases hvz : v = z
          · exact hvz ▸ Finset.mem_insert_self _ _
          · apply Finset.mem_insert_of_mem
            by_cases hvW : v ∈ W
            · obtain ⟨u', huU, huv⟩ := hU_dom_W v hvW
              exact False.elim (hvno u' (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huU)) huv)
            · by_cases hvSW : v ∈ S_W
              · by_cases hvNb1 : v ∈ Nb1
                · exact False.elim (hvno b₁ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
                    ((G.mem_neighborFinset b₁ v).mp hvNb1))
                · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvSW, hvNb1⟩)
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩,
                  fun h => (Finset.mem_union.mp h).elim hvW hvSW⟩)
        · intro hvCov
          rcases Finset.mem_insert.mp hvCov with rfl | hvN
          · exact hvnotD (Finset.mem_insert_self _ _)
          · exact hvno x₀ (Finset.mem_insert_self _ _) ((G.mem_neighborFinset x₀ v).mp (Finset.mem_inter.mp hvN).1)
      have hR_card : R.card ≤ (insert z (T ∪ M)).card - Cov.card := by
        have := Finset.card_le_card hR_sub
        rwa [Finset.card_sdiff, Finset.inter_eq_left.mpr hCov_sub] at this
      have habs := cds_absorption G hConn D ⟨x₀, Finset.mem_insert_self _ _⟩ hD_conn
      have h2s_le : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
      exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s_le).trans habs
  · push Not at hCase2
    have hmiss : ∀ x ∈ T, (Nb1 \ G.neighborFinset x).card ≤ s + q - 3 := fun x hx => by
      have := hCase2 x hx; omega
    have hch_le : Nat.choose s u ≤ Nat.choose Nb1.card u := Nat.choose_le_choose u hNb1_card
    have hineq' : (2 * s - 3 - a) * Nat.choose (s + q - 3) u < (s - u - a) * Nat.choose Nb1.card u :=
      lt_of_lt_of_le huineq (Nat.mul_le_mul_left _ hch_le)
    obtain ⟨U, hUPu, hRT_lt⟩ := hPigeon T Nb1 u (s + q - 3) (s - u - a) (2 * s - 3 - a) hmiss hineq' hT_le
    obtain ⟨hUsub, hUcard⟩ := Finset.mem_powersetCard.mp hUPu
    let D := insert b₁ U
    have hb₁_not_U : b₁ ∉ U := fun h => G.loopless.irrefl b₁ ((G.mem_neighborFinset b₁ b₁).mp (hUsub h))
    have hD_card : D.card = u + 1 := by dsimp [D]; rw [Finset.card_insert_of_notMem hb₁_not_U, hUcard]
    have hD_conn : (G.induce (D : Set V)).Connected :=
      connected_insert_star G b₁ U fun w hw => (G.mem_neighborFinset b₁ w).mp (hUsub hw)
    let R := (Finset.univ \ D).filter (fun v => ∀ w ∈ D, ¬ G.Adj w v)
    have hR_sub : R ⊆ insert z (M ∪ T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)) := by
      intro v hv
      have hvno := (Finset.mem_filter.mp hv).2
      by_cases hvz : v = z
      · exact hvz ▸ Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        by_cases hvW : v ∈ W
        · obtain ⟨u', hu'U, hu'v⟩ := hW_hit_U U (hUsub.trans hNb1_sub) (by omega) v hvW
          exact False.elim (hvno u' (Finset.mem_insert_of_mem hu'U) hu'v)
        · by_cases hvSW : v ∈ S_W
          · by_cases hvNb1 : v ∈ Nb1
            · exact False.elim (hvno b₁ (Finset.mem_insert_self _ _) ((G.mem_neighborFinset b₁ v).mp hvNb1))
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hvSW, hvNb1⟩)
          · have hvT : v ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩,
              fun h => (Finset.mem_union.mp h).elim hvW hvSW⟩
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvT, fun w hw =>
              hvno w (Finset.mem_insert_of_mem hw)⟩)
    have hR_card : R.card ≤ M.card + (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)).card + 1 := by
      have h1 := Finset.card_le_card hR_sub
      have h2 := Finset.card_insert_le z (M ∪ T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x))
      have h3 := Finset.card_union_le M (T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x))
      omega
    have habs := cds_absorption G hConn D ⟨b₁, Finset.mem_insert_self _ _⟩ hD_conn
    have h2s_le : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
    exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s_le).trans habs

/-- **Manual-case `q` certificate always holds at `Δ = s`** (take `q = a + 1`, the guard
`q ≤ a` is vacuous, so no binomial is needed) (0 sorry). -/
lemma splitCert1_s_q (s a : ℕ) :
    1 ≤ a → ∃ q : ℕ, 1 ≤ q ∧ q ≤ a + 1 ∧
      (q ≤ a → (2 * s - a - 1) * Nat.choose (a - 1) (q - 1) < Nat.choose (s - 1) (q - 1)) := by
  intro _
  refine ⟨a + 1, by omega, by omega, ?_⟩
  intro hqa; omega

/-- **2a reduction (lead's observation i, 0 sorry)**: if `|N_G(b₁)| ≥ s + q − 2` and every
`x ∈ T` satisfies the 2a bound `|N_G(b₁) \ N_G(x)| ≤ s + q − 3`, then every `x ∈ T` has a
neighbour in `N_G(b₁)`. -/
lemma delZ_2a_nb1_ge_neighbor (G : SimpleGraph V) [DecidableRel G.Adj]
    (T Nb1 : Finset V) {s q : ℕ} (h3 : 3 ≤ s + q)
    (hmiss : ∀ x ∈ T, (Nb1 \ G.neighborFinset x).card ≤ s + q - 3)
    (hge : s + q - 2 ≤ Nb1.card)
    (x : V) (hx : x ∈ T) :
    ∃ u ∈ Nb1, G.Adj x u := by
  by_contra hno; push Not at hno
  have hsub : Nb1 \ G.neighborFinset x = Nb1 := by
    ext u
    constructor
    · intro h; exact (Finset.mem_sdiff.mp h).1
    · intro hu
      exact Finset.mem_sdiff.mpr ⟨hu, fun hux => hno u hu ((G.mem_neighborFinset x u).mp hux)⟩
  have hc := hmiss x hx
  rw [hsub] at hc
  omega

#print axioms WOWII190.delZ_branchI_s_window_budget
#print axioms WOWII190.delZ_case2b_branchI_s
#print axioms WOWII190.delZ_hoa_branchI_s
#print axioms WOWII190.splitCert1_s_q
#print axioms WOWII190.delZ_2a_nb1_ge_neighbor

end WOWII190
