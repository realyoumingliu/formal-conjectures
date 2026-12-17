import WOWII190.DelZ_Absorption
import WOWII190.AbsorptionSharp

/-!
# `DelZ_ShortestPath_Case2b.lean` — shortest-path absorption for `s ∈ [14,18]` (0 sorry)

Two standalone plugins replacing the `h2Δ`-dependence of `DelZ_Absorption_Split`:

  * `delZ_case2b_branchI`  — threshold `Δ + a + 1 ≤ s` (covers `s=14/Δ=9/a=3`, `s=16/Δ=10/a=4`).
  * `delZ_case2b_branchII` — threshold `Δ + 2 ≤ s` (holds for ALL `s ≥ 12`), `∀ w ∈ W, G.Adj w z`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Branch I: `x₀` has no neighbour in `Nb1`; shortest path to `Nb1 ∪ W`; `Δ + a ≤ s`. -/
lemma delZ_case2b_branchI (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) {s Δ a : ℕ}
    (hrest : ∀ v : V, v ≠ z → s ≤ G.degree v)
    (hn : Fintype.card V = 2 * s + Δ)
    (W S_W : Finset V) (hWdisj : Disjoint W S_W) (hzW : z ∉ W) (hzSW : z ∉ S_W)
    (hW_nbr : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W)
    (hW_card : s + 3 ≤ W.card + Δ)
    (hSW_eq : S_W.card = s - 1 + a)
    (hSW_hi : 2 * a + 2 ≤ Δ)
    (b₁ : V) (hb₁W : b₁ ∈ W) (hb₁z : ¬ G.Adj b₁ z)
    (hNb1_sub : G.neighborFinset b₁ ⊆ S_W)
    (hNb1_card : s ≤ (G.neighborFinset b₁).card)
    (ha1 : 1 ≤ a)
    (hM_card : (S_W \ G.neighborFinset b₁).card ≤ a - 1)
    (x₀ : V) (hx₀T : x₀ ∈ Finset.univ.erase z \ (W ∪ S_W))
    (hx₀_noNb1 : ∀ u ∈ G.neighborFinset b₁, ¬ G.Adj x₀ u)
    (hΔa : Δ + a ≤ s) :
    (2 * s : ℝ) ≤ Ls G := by
  classical
  let Nb1 := G.neighborFinset b₁
  have hNb1_card' : s ≤ Nb1.card := hNb1_card
  let M : Finset V := S_W \ Nb1
  let T : Finset V := Finset.univ.erase z \ (W ∪ S_W)
  have hSW_lo : s ≤ S_W.card := hNb1_card.trans (Finset.card_le_card hNb1_sub)
  have ha_lt_s : a < s := by omega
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
  have hR_sub_TM_gen : ∀ (D U : Finset V), U ⊆ S_W → a + 1 ≤ U.card → b₁ ∈ D → U ⊆ D →
      (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v) ⊆ insert z (T ∪ M) := by
    intro D U hUsub hUcard hb1D hUD v hv
    have hvno : ∀ u ∈ D, ¬ G.Adj u v := (Finset.mem_filter.mp hv).2
    by_cases hvW : v ∈ W
    · exfalso
      obtain ⟨u, huU, huv⟩ := hW_hit_SW U hUsub hUcard v hvW
      exact hvno u (hUD huU) huv
    · by_cases hvSW : v ∈ S_W
      · by_cases hvNb1 : v ∈ Nb1
        · exfalso; exact hvno b₁ hb1D ((G.mem_neighborFinset b₁ v).mp hvNb1)
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvSW, hvNb1⟩))
      · by_cases hvz : v = z
        · exact hvz.symm ▸ Finset.mem_insert_self z (T ∪ M)
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩, fun h =>
            (Finset.mem_union.mp h).elim hvW hvSW⟩))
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
  have hTMz_card : (insert z (T ∪ M)).card ≤ 2 * Δ - 3 := by
    have hz_not_WSW : z ∉ W ∪ S_W := fun h => (Finset.mem_union.mp h).elim hzW hzSW
    have hWSW_sub : W ∪ S_W ⊆ Finset.univ.erase z := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hz_not_WSW (h ▸ hx), Finset.mem_univ x⟩
    have hTcard : T.card = Fintype.card V - (W.card + S_W.card) - 1 := by
      dsimp [T]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hWSW_sub,
          Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ,
          Finset.card_union_of_disjoint hWdisj]
      omega
    have hMcard : M.card = S_W.card - Nb1.card := by
      dsimp [M]; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hNb1_sub]
    have hz_not_TM : z ∉ T ∪ M := by
      intro h; rcases Finset.mem_union.mp h with hT | hM
      · exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hT).1).1 rfl
      · exact hzSW (Finset.mem_sdiff.mp hM).1
    rw [Finset.card_insert_of_notMem hz_not_TM]
    rw [Finset.card_union_of_disjoint]
    · rw [hTcard, hMcard]
      have hWSW_le : W.card + S_W.card ≤ 2 * s + Δ := by
        have := Finset.card_le_univ (W ∪ S_W)
        rwa [Finset.card_union_of_disjoint hWdisj, hn] at this
      omega
    · rw [Finset.disjoint_left]; intro x hxT hxM
      exact (Finset.mem_sdiff.mp hxT).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp hxM).1)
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
  let Extra : Finset V := extraIdx.image (fun i => p.getVert i.1)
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
      have ha_pos : 1 ≤ a := by
        have := Finset.card_le_card hNb1_sub; omega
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
  have hDR : D.card + R.card ≤ Δ := by omega
  have habs := cds_absorption G hConn D ⟨x₀, hx0_in_D⟩ hD_conn
  have h2s_le : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
  exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s_le).trans habs

/-- Branch II: `∀ w ∈ W, G.Adj w z`; `z` dominates `W`, `b₁` dominates `Nb1`; `Δ + 2 ≤ s`. -/
lemma delZ_case2b_branchII (G : SimpleGraph V) [DecidableRel G.Adj]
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
    (hΔ2 : Δ + 2 ≤ s) :
    (2 * s : ℝ) ≤ Ls G := by
  classical
  let Nb1 := (G.neighborFinset b₁).erase z
  let M : Finset V := S_W \ Nb1
  let T : Finset V := Finset.univ.erase z \ (W ∪ S_W)
  have hb₁z : G.Adj b₁ z := hW_all_z b₁ hb₁W
  have hNb1_sub : Nb1 ⊆ S_W := hW_nbr b₁ hb₁W
  have hNb1_card : s - 1 ≤ Nb1.card := by
    have hdeg := hrest b₁ (fun h => hzW (h ▸ hb₁W))
    rw [← G.card_neighborFinset_eq_degree] at hdeg
    have hzN : z ∈ G.neighborFinset b₁ := (G.mem_neighborFinset b₁ z).mpr hb₁z
    dsimp [Nb1]
    rw [Finset.card_erase_of_mem hzN]
    omega
  have hT_no_W : ∀ x ∈ T, ∀ w ∈ W, ¬ G.Adj x w := by
    intro x hxT w hwW hxw
    have hxz : x ≠ z := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hxT).1).1
    have hxSW : x ∈ S_W := hW_nbr w hwW (Finset.mem_erase.mpr ⟨hxz, (G.mem_neighborFinset w x).mpr hxw.symm⟩)
    exact (Finset.mem_sdiff.mp hxT).2 (Finset.mem_union_right _ hxSW)
  have hTMz_card : (insert z (T ∪ M)).card ≤ 2 * Δ - 2 := by
    have hz_not_WSW : z ∉ W ∪ S_W := fun h => (Finset.mem_union.mp h).elim hzW hzSW
    have hWSW_sub : W ∪ S_W ⊆ Finset.univ.erase z := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hz_not_WSW (h ▸ hx), Finset.mem_univ x⟩
    have hTcard : T.card = Fintype.card V - (W.card + S_W.card) - 1 := by
      dsimp [T]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hWSW_sub,
          Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ,
          Finset.card_union_of_disjoint hWdisj]
      omega
    have hMcard : M.card = S_W.card - Nb1.card := by
      dsimp [M]; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hNb1_sub]
    have hz_not_TM : z ∉ T ∪ M := by
      intro h; rcases Finset.mem_union.mp h with hT | hM
      · exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hT).1).1 rfl
      · exact hzSW (Finset.mem_sdiff.mp hM).1
    have hTM_disj : Disjoint T M := by
      rw [Finset.disjoint_left]; intro x hxT hxM
      exact (Finset.mem_sdiff.mp hxT).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp hxM).1)
    have hWSW_le_1 : W.card + S_W.card ≤ 2 * s + Δ - 1 := by
      have := Finset.card_le_card hWSW_sub
      rwa [Finset.card_union_of_disjoint hWdisj, Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, hn] at this
    have hNb1_le_SW : Nb1.card ≤ S_W.card := Finset.card_le_card hNb1_sub
    rw [Finset.card_insert_of_notMem hz_not_TM, Finset.card_union_of_disjoint hTM_disj, hTcard, hMcard, hn]
    omega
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
  by_cases hx0z : G.Adj x₀ z
  · -- Direct case: D = {x₀, z, b₁}
    let D : Finset V := {x₀, z, b₁}
    have hD_card : D.card ≤ 3 := by
      dsimp [D]
      calc ({x₀, z, b₁} : Finset V).card ≤ (insert z ({b₁} : Finset V)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({b₁} : Finset V).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ = 3 := by simp
    have hD_conn : (G.induce (D : Set V)).Connected :=
      connected_insert_of_adj G (insert z {b₁})
        (connected_insert_star G z {b₁} fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hb₁z.symm)
        x₀ z (Finset.mem_insert_self _ _) hx0z.symm
    let Cov : Finset V := insert x₀ (G.neighborFinset x₀)
    have hCov_card : s + 1 ≤ Cov.card := by
      dsimp [Cov]
      have hx0_notN : x₀ ∉ G.neighborFinset x₀ := fun h =>
        G.loopless.irrefl x₀ ((G.mem_neighborFinset x₀ x₀).mp h)
      rw [Finset.card_insert_of_notMem hx0_notN, G.card_neighborFinset_eq_degree]
      have hdegx := hrest x₀ (fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx₀T).1).1 h)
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
            · by_cases hvNb1 : v ∈ Nb1
              · exfalso; exact hvno b₁ (by dsimp [D]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
                  ((G.mem_neighborFinset b₁ v).mp (Finset.mem_erase.mp hvNb1).2)
              · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvSW, hvNb1⟩))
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
    have hDR : D.card + R.card ≤ Δ := by
      have hCov_le : Cov.card ≤ (insert z (T ∪ M)).card := Finset.card_le_card hCov_sub
      have h1 : R.card ≤ (2 * Δ - 2) - (s + 1) := by omega
      have h2 : 3 + ((2 * Δ - 2) - (s + 1)) ≤ Δ := by omega
      omega
    have habs := cds_absorption G hConn D ⟨x₀, by dsimp [D]; exact Finset.mem_insert_self _ _⟩ hD_conn
    have h2s_le : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
    exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s_le).trans habs
  · -- ¬ G.Adj x₀ z: shortest path from x₀ to insert z (Nb1 ∪ W)
    let Q (ℓ : ℕ) : Prop := ∃ u ∈ insert z (Nb1 ∪ W), ∃ p : G.Walk x₀ u, p.length = ℓ
    have hQex : ∃ ℓ, Q ℓ := by
      obtain ⟨p⟩ := hConn x₀ b₁
      exact ⟨p.length, b₁, Finset.mem_insert_of_mem (Finset.mem_union_right _ hb₁W), p, rfl⟩
    let ℓ := Nat.find hQex
    obtain ⟨u0, hu0, p, hplen⟩ := Nat.find_spec hQex
    have hQmin : ∀ ℓ' < ℓ, ¬ Q ℓ' := fun ℓ' hlt => Nat.find_min hQex hlt
    have hℓ_ge2 : 2 ≤ ℓ := by
      cases p with
      | nil =>
        rcases Finset.mem_insert.mp hu0 with hu0z | hu0'
        · exact False.elim ((Finset.mem_erase.mp (Finset.mem_sdiff.mp hx₀T).1).1 hu0z)
        · rcases Finset.mem_union.mp hu0' with hNb | hW
          · exact False.elim ((Finset.mem_sdiff.mp hx₀T).2 (Finset.mem_union_right _ (hNb1_sub hNb)))
          · exact False.elim ((Finset.mem_sdiff.mp hx₀T).2 (Finset.mem_union_left _ hW))
      | @cons _ w _ hadj rest =>
        cases rest with
        | nil =>
          rcases Finset.mem_insert.mp hu0 with hu0z | hu0'
          · exact absurd (hu0z ▸ hadj) hx0z
          · rcases Finset.mem_union.mp hu0' with hNb | hW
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
    let Extra : Finset V := extraIdx.image (fun i => p.getVert i.1)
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
      have hv_not_target : p.getVert i.1 ∉ insert z (Nb1 ∪ W) := by
        intro htg
        obtain ⟨⟨p1, hp1⟩, _⟩ := walk_split_at G p i.1 (by omega)
        exact hQmin p1.length (by omega) ⟨p.getVert i.1, htg, p1, rfl⟩
      have hv_not_Nb1 : p.getVert i.1 ∉ Nb1 := fun h => hv_not_target (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
      have hv_not_W : p.getVert i.1 ∉ W := fun h => hv_not_target (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
      have hv_not_z : p.getVert i.1 ≠ z := fun h => hv_not_target (h ▸ Finset.mem_insert_self z (Nb1 ∪ W))
      have hv_TMz : p.getVert i.1 ∈ insert z (T ∪ M) := by
        by_cases hvSW : p.getVert i.1 ∈ S_W
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvSW, hv_not_Nb1⟩))
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hv_not_z, Finset.mem_univ _⟩, fun h =>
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
      omega
    have hCov_le_TMz : Cov.card ≤ (insert z (T ∪ M)).card := Finset.card_le_card hCov_sub
    let D : Finset V := insert z (insert b₁ p.support.toFinset)
    have hb1_in_D : b₁ ∈ D := by
      dsimp [D]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hz_in_D : z ∈ D := by
      dsimp [D]; exact Finset.mem_insert_self _ _
    have hD_card : D.card ≤ ℓ + 3 := by
      have hlen_sup : p.support.toFinset.card ≤ ℓ + 1 := by
        have := List.toFinset_card_le p.support
        rw [SimpleGraph.Walk.length_support, hplen] at this; exact this
      have h1 := Finset.card_insert_le b₁ p.support.toFinset
      have h2 := Finset.card_insert_le z (insert b₁ p.support.toFinset)
      dsimp [D]; omega
    have hD_conn : (G.induce (D : Set V)).Connected := by
      have hstart_conn : (G.induce (({x₀} : Finset V) : Set V)).Connected := by
        haveI : Nonempty (({x₀} : Finset V) : Set V) := ⟨⟨x₀, Finset.mem_singleton_self x₀⟩⟩
        exact SimpleGraph.Connected.mk fun a b => by
          have ha : a = ⟨x₀, Finset.mem_singleton_self x₀⟩ := Subtype.ext (Finset.mem_singleton.mp a.2)
          have hb : b = ⟨x₀, Finset.mem_singleton_self x₀⟩ := Subtype.ext (Finset.mem_singleton.mp b.2)
          rw [ha, hb]
      have hsup_conn : (G.induce (p.support.toFinset : Set V)).Connected := by
        have hs := connected_union_walk_support G ({x₀} : Finset V) hstart_conn p.reverse (Finset.mem_singleton_self x₀)
        have hset : ({x₀} ∪ p.reverse.support.toFinset : Finset V) = p.support.toFinset := by
          ext v; simp only [Finset.mem_union, Finset.mem_singleton, List.mem_toFinset,
            SimpleGraph.Walk.support_reverse, List.mem_reverse]
          exact ⟨fun h => h.elim (fun hv => hv ▸ p.start_mem_support) id, Or.inr⟩
        rw [← hset]; exact hs
      rcases Finset.mem_insert.mp hu0 with hu0z | hu0'
      · dsimp [D]
        have hz_sup : z ∈ p.support := hu0z ▸ p.end_mem_support
        have hz_toFin : z ∈ p.support.toFinset := List.mem_toFinset.mpr hz_sup
        have hset : insert z (insert b₁ p.support.toFinset) = insert b₁ p.support.toFinset :=
          Finset.insert_eq_of_mem (Finset.mem_insert_of_mem hz_toFin)
        rw [hset]
        exact connected_insert_of_adj G p.support.toFinset hsup_conn b₁ z hz_toFin hb₁z.symm
      · rcases Finset.mem_union.mp hu0' with hu0Nb | hu0W
        · have hb1u0 : G.Adj b₁ u0 := (G.mem_neighborFinset b₁ u0).mp (Finset.mem_erase.mp hu0Nb).2
          have h1 : (G.induce ((insert b₁ p.support.toFinset : Finset V) : Set V)).Connected :=
            connected_insert_of_adj G p.support.toFinset hsup_conn b₁ u0 (List.mem_toFinset.mpr p.end_mem_support) hb1u0.symm
          dsimp [D]
          exact connected_insert_of_adj G (insert b₁ p.support.toFinset) h1 z b₁ (Finset.mem_insert_self _ _) hb₁z
        · have hzu0 : G.Adj z u0 := (hW_all_z u0 hu0W).symm
          have h1 : (G.induce ((insert z p.support.toFinset : Finset V) : Set V)).Connected :=
            connected_insert_of_adj G p.support.toFinset hsup_conn z u0 (List.mem_toFinset.mpr p.end_mem_support) hzu0.symm
          dsimp [D]
          rw [Finset.insert_comm]
          exact connected_insert_of_adj G (insert z p.support.toFinset) h1 b₁ z (Finset.mem_insert_self _ _) hb₁z.symm
    let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
    have hR_sub : R ⊆ (insert z (T ∪ M)) \ Cov := by
      intro v hv
      have hvno : ∀ u ∈ D, ¬ G.Adj u v := (Finset.mem_filter.mp hv).2
      have hv_not_D : v ∉ D := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
      have hvTMz : v ∈ insert z (T ∪ M) := by
        by_cases hvz : v = z
        · rw [hvz]; exact Finset.mem_insert_self z (T ∪ M)
        · by_cases hvW : v ∈ W
          · exfalso; exact hvno z hz_in_D (hW_all_z v hvW).symm
          · by_cases hvSW : v ∈ S_W
            · by_cases hvNb1 : v ∈ Nb1
              · exfalso; exact hvno b₁ hb1_in_D ((G.mem_neighborFinset b₁ v).mp (Finset.mem_erase.mp hvNb1).2)
              · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvSW, hvNb1⟩))
            · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
                (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩, fun h =>
                  (Finset.mem_union.mp h).elim hvW hvSW⟩))
      refine Finset.mem_sdiff.mpr ⟨hvTMz, ?_⟩
      intro hvCov
      rcases Finset.mem_union.mp hvCov with h1 | h2
      · rcases Finset.mem_insert.mp h1 with rfl | hN
        · exact hv_not_D (by dsimp [D]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (List.mem_toFinset.mpr p.start_mem_support)))
        · exact hvno x₀ (by dsimp [D]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (List.mem_toFinset.mpr p.start_mem_support)))
            ((G.mem_neighborFinset x₀ v).mp hN)
      · exact hv_not_D (by dsimp [D]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hExtra_props v h2).2.1))
    have hR_card : R.card ≤ (insert z (T ∪ M)).card - Cov.card := by
      have := Finset.card_le_card hR_sub
      rwa [Finset.card_sdiff, Finset.inter_eq_left.mpr hCov_sub] at this
    have hCov_le : Cov.card ≤ (insert z (T ∪ M)).card := Finset.card_le_card hCov_sub
    have hDR : D.card + R.card ≤ Δ := by omega
    have hx0_in_D : x₀ ∈ D := by
      dsimp [D]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (List.mem_toFinset.mpr p.start_mem_support))
    have habs := cds_absorption G hConn D ⟨x₀, hx0_in_D⟩ hD_conn
    have h2s_le : 2 * s ≤ Fintype.card V - D.card - R.card := by omega
    exact (show (2 * s : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h2s_le).trans habs

end WOWII190
