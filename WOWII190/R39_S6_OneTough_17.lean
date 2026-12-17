import WOWII190.R39_Seed_Helpers

/-!
# `R39_S6_OneTough_17.lean` — Unconditional `1`-Tough `G - z` Closure for `s = 6, n = 17` (0 sorry)

Eliminates the `¬ HasIndepTripleL G 6 z` restriction from
`DelZ_S6_OneTough_17.delZ_close_s6_n17_oneTough_le2`, proving `delZ_s6_n17_oneTough_uncond`:
every connected graph `G` on `|V| = 17` with `∀ v ≠ z, 6 ≤ G.degree v`, `G.degree z < 6`,
`IsOneTough (G - z)`, and `Ls G < 12` is traceable (`IsTraceable G`).

Method:
1. `L' = {v ∈ V \ {z} | G'.degree v = 5}` satisfies `|L'| ≤ deg_G(z) ≤ 5 ≤ 7`.
2. By `R39_Seed_Helpers.alpha2_or_star_or_twoNonEdge_of_le_7`, either `α(G'[L']) ≤ 2` (`H = G'`),
   or `Star(L')` (`H = Ga` via `isTraceable_of_hamCycle_delZ_contractStar`), or `2NonEdge(L')`
   (`H = G2e` via `isTraceable_of_hamCycle_delZ_addTwoEdges`), giving a 1-tough supergraph `H`
   of `G'` with no Hamiltonian cycle and `σ₃(H) ≥ 16 = |V(H)|`.
3. `bmsv_theorem5` + `exists_hoa_seed_of_sigma3_le_3d1_pub` + `hoa_theorem1` on `H` yields
   a valid `(W, S_W)` window in `G` with `5 ≤ W.card` and `2 * S_W.card + 4 ≤ 17`, which
   is closed by the exact `s = 6, n = 17` CDS absorption engine (`delZ_s6_n17_oneTough_of_window`).

0 sorry, no `native_decide`, axioms ⊆ `{propext, Classical.choice, Quot.sound}`.
-/

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma delZ_s6_window_of_supergraph [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V)
    (hrest : ∀ v : V, v ≠ z → 6 ≤ G.degree v)
    (hn17 : Fintype.card V = 17)
    (htough : IsOneTough (G.induce {v : V | v ≠ z}))
    (H : SimpleGraph ({v : V | v ≠ z} : Set V)) [DecidableRel H.Adj]
    (hsub : ∀ u v : ({v : V | v ≠ z} : Set V), (G.induce {v : V | v ≠ z}).Adj u v → H.Adj u v)
    (hnoHam : IsEmpty (CycleVec H (Fintype.card ({v : V | v ≠ z} : Set V))))
    (hsigma3 : ∀ x y w : ({v : V | v ≠ z} : Set V), x ≠ y → x ≠ w → y ≠ w →
      ¬ H.Adj x y → ¬ H.Adj x w → ¬ H.Adj y w →
      16 ≤ H.degree x + H.degree y + H.degree w) :
    ∃ W S_W : Finset V,
      W.Nonempty ∧ Disjoint W S_W ∧ z ∉ W ∧ z ∉ S_W ∧
      (∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W) ∧
      5 ≤ W.card ∧
      2 * S_W.card + 4 ≤ 17 := by
  classical
  let G' := G.induce {v : V | v ≠ z}
  have hcardV' : Fintype.card ({v : V | v ≠ z} : Set V) = 16 := by
    rw [Fintype.card_of_subtype (Finset.univ.erase z) (by simp),
        Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]; omega
  haveI : Nonempty ({v : V | v ≠ z} : Set V) := Fintype.card_pos_iff.mp (by omega)
  have htoughH : IsOneTough H := isOneTough_of_subgraph G' H hsub htough
  have hminH : ∀ v : ({v : V | v ≠ z} : Set V), 5 ≤ H.degree v := fun v => by
    have hG' : 5 ≤ G'.degree v := delZ_degree_ge G z hrest v
    rw [← G'.card_neighborFinset_eq_degree] at hG'
    rw [← H.card_neighborFinset_eq_degree]
    have hns : G'.neighborFinset v ⊆ H.neighborFinset v := fun w hw => by
      rw [H.mem_neighborFinset]; exact hsub v w ((G'.mem_neighborFinset v w).mp hw)
    exact hG'.trans (Finset.card_le_card hns)
  have hcyc3 : ∃ ℓ : ℕ, 3 ≤ ℓ ∧ Nonempty (CycleVec H ℓ) :=
    exists_cycle_of_minDeg_ge2 H (fun v => by have := hminH v; omega)
  obtain ⟨ℓ, C₀, hmax⟩ := exists_max_cycleVec H hcyc3
  have hℓ_le : ℓ ≤ Fintype.card ({v : V | v ≠ z} : Set V) := by
    have hc := Finset.card_le_card (Finset.subset_univ C₀.verts)
    rwa [C₀.card_verts, Finset.card_univ] at hc
  have hℓ_lt : ℓ < Fintype.card ({v : V | v ≠ z} : Set V) := by
    by_contra hge
    have hℓ_eq : ℓ = Fintype.card ({v : V | v ≠ z} : Set V) := by omega
    exact hnoHam.false (hℓ_eq ▸ C₀)
  have hσ3_ge : Fintype.card ({v : V | v ≠ z} : Set V) ≤ 16 := by omega
  have hσ3_ub : 16 ≤ 3 * 5 + 1 := by omega
  have hdom_all : ∀ C : CycleVec H ℓ, ∀ x ∉ C.verts, ∀ y ∉ C.verts, ¬ H.Adj x y := fun C x hx y hy =>
    bmsv_theorem5 H htoughH (fun a b c h1 h2 h3 h4 h5 h6 => hσ3_ge.trans (hsigma3 a b c h1 h2 h3 h4 h5 h6))
      C hmax x y hx hy
  have hseed : ∃ (C : CycleVec H ℓ) (v : ({v : V | v ≠ z} : Set V)),
      v ∉ C.verts ∧ 16 ≤ 3 * H.degree v :=
    exists_hoa_seed_of_sigma3_le_3d1_pub H htoughH (d := 5) (by omega) hminH C₀ hmax hdom_all
      hℓ_lt hσ3_ge hσ3_ub hsigma3
  obtain ⟨I, hI_indep, hI_card, hNI_card⟩ :=
    hoa_theorem1 H htoughH hmax hdom_all hℓ_lt hσ3_ge hsigma3 hseed
  let N_I : Finset ({v : V | v ≠ z} : Set V) :=
    Finset.univ.filter (fun w : ({v : V | v ≠ z} : Set V) => ∃ x ∈ I, H.Adj x w)
  let W : Finset V := I.image Subtype.val
  let S_W : Finset V := N_I.image Subtype.val
  have hW_card : W.card = I.card := Finset.card_image_of_injective I Subtype.val_injective
  have hSW_card : S_W.card = N_I.card := Finset.card_image_of_injective N_I Subtype.val_injective
  refine ⟨W, S_W, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.card_pos.mp (by omega)
  · rw [Finset.disjoint_left]; intro x hxW hxSW
    obtain ⟨a, haI, rfl⟩ := Finset.mem_image.mp hxW
    obtain ⟨b, hbN, hba⟩ := Finset.mem_image.mp hxSW
    have hab : b = a := Subtype.ext hba; subst hab
    obtain ⟨y, hyI, hyb⟩ := (Finset.mem_filter.mp hbN).2
    exact hI_indep y hyI b haI hyb
  · intro hz; obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hz; exact a.2 ha
  · intro hz; obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hz; exact a.2 ha
  · intro w hwW u hu
    obtain ⟨a, haI, rfl⟩ := Finset.mem_image.mp hwW
    obtain ⟨huz, huN⟩ := Finset.mem_erase.mp hu
    have hG'adj : G'.Adj a ⟨u, huz⟩ := (G.mem_neighborFinset a.1 u).mp huN
    exact Finset.mem_image.mpr ⟨⟨u, huz⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, haI, hsub a ⟨u, huz⟩ hG'adj⟩, rfl⟩
  · omega
  · have h1 : N_I.card = (Finset.univ.filter (fun w : ({v : V | v ≠ z} : Set V) => ∃ x ∈ I, H.Adj x w)).card := rfl
    omega

private lemma delZ_s6_n17_oneTough_of_window [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 6 ≤ G.degree v)
    (hn17 : Fintype.card V = 17) (hLs : Ls G < 12)
    (W S_W : Finset V) (hWne : W.Nonempty) (hdisj : Disjoint W S_W)
    (hzW : z ∉ W) (hzSW : z ∉ S_W)
    (hW_nbr : ∀ w ∈ W, (G.neighborFinset w).erase z ⊆ S_W)
    (hW5 : 5 ≤ W.card) (hSW_ub : 2 * S_W.card + 4 ≤ 17) : False := by
  classical
  have hSW_lo : 5 ≤ S_W.card := by
    obtain ⟨w₀, hw₀⟩ := hWne
    have h1 := Finset.card_le_card (hW_nbr w₀ hw₀)
    have h2 := hrest w₀ (fun h => hzW (h ▸ hw₀))
    rw [← G.card_neighborFinset_eq_degree] at h2
    by_cases hz : z ∈ G.neighborFinset w₀
    · have := Finset.card_erase_of_mem hz; omega
    · rw [Finset.erase_eq_of_notMem hz] at h1; omega
  have hSW_hi : S_W.card ≤ 6 := by omega
  let T : Finset V := Finset.univ.erase z \ (W ∪ S_W)
  have hz_not_WSW : z ∉ W ∪ S_W := fun h => (Finset.mem_union.mp h).elim hzW hzSW
  have hWSW_sub : W ∪ S_W ⊆ Finset.univ.erase z := fun x hx =>
    Finset.mem_erase.mpr ⟨fun h => hz_not_WSW (h ▸ hx), Finset.mem_univ x⟩
  have hWSW_le : W.card + S_W.card ≤ 16 := by
    have hle := Finset.card_le_card hWSW_sub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ z),
        Finset.card_univ, hn17] at hle
    exact hle
  have hT_card : T.card = 16 - W.card - S_W.card := by
    dsimp only [T]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hWSW_sub,
        Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ,
        Finset.card_union_of_disjoint hdisj, hn17]
    omega
  have hT_no_W : ∀ x ∈ T, ∀ w ∈ W, ¬ G.Adj x w := fun x hxT w hwW hxw => by
    have hxz : x ≠ z := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hxT).1).1
    exact (Finset.mem_sdiff.mp hxT).2 (Finset.mem_union_right _
      (hW_nbr w hwW (Finset.mem_erase.mpr ⟨hxz, (G.mem_neighborFinset w x).mpr hxw.symm⟩)))
  have hLs12 : (12 : ℝ) ≤ Ls G := by
    by_cases hSW5 : S_W.card = 5
    · have hT_le6 : T.card ≤ 6 := by omega
      have hW_all_z : ∀ w ∈ W, G.Adj w z := by
        intro w hwW
        by_contra hwz
        have hsub : G.neighborFinset w ⊆ S_W := fun u hu => by
          have huz : u ≠ z := fun h => hwz (h ▸ (G.mem_neighborFinset w u).mp hu)
          exact hW_nbr w hwW (Finset.mem_erase.mpr ⟨huz, hu⟩)
        have h1 := Finset.card_le_card hsub
        have h2 := hrest w (fun h => hzW (h ▸ hwW))
        rw [← G.card_neighborFinset_eq_degree] at h2
        omega
      obtain ⟨w₀, hw₀W⟩ := hWne
      let Nw := (G.neighborFinset w₀).erase z
      have hNw_sub : Nw ⊆ S_W := hW_nbr w₀ hw₀W
      have hw₀z : G.Adj w₀ z := hW_all_z w₀ hw₀W
      have hNw_ge5 : 5 ≤ Nw.card := by
        have hdeg := hrest w₀ (fun h => hzW (h ▸ hw₀W))
        rw [← G.card_neighborFinset_eq_degree] at hdeg
        dsimp only [Nw]
        rw [Finset.card_erase_of_mem ((G.mem_neighborFinset w₀ z).mpr hw₀z)]
        omega
      have hNw_eq : Nw = S_W := Finset.eq_of_subset_of_card_le hNw_sub (by omega)
      have hNw_card5 : Nw.card = 5 := by rw [hNw_eq, hSW5]
      have hW_hit1 : ∀ U : Finset V, U ⊆ S_W → 1 ≤ U.card → ∀ w ∈ W, ∃ u ∈ U, G.Adj u w := by
        intro U hUsub hU1 w hwW
        by_contra hno; push Not at hno
        have hsub : (G.neighborFinset w).erase z ⊆ S_W \ U := fun u hu =>
          Finset.mem_sdiff.mpr ⟨hW_nbr w hwW hu, fun huU =>
            hno u huU ((G.mem_neighborFinset w u).mp (Finset.mem_erase.mp hu).2).symm⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hUsub] at hle
        have hdw := hrest w (fun h => hzW (h ▸ hwW))
        rw [← G.card_neighborFinset_eq_degree] at hdw
        have hzc := Finset.card_erase_of_mem ((G.mem_neighborFinset w z).mpr (hW_all_z w hwW))
        omega
      by_cases hCase2b : ∃ x₀ ∈ T, ∀ u ∈ Nw, ¬ G.Adj x₀ u
      · obtain ⟨x₀, hx₀T, hno⟩ := hCase2b
        have h := delZ_case2b_branchII_tight G hConn z (s := 6) (Δ := 5) hrest hn17 W S_W
          hdisj hzW hzSW hW_all_z hW_nbr (by omega) w₀ hw₀W x₀ hx₀T hno (by omega)
        norm_num at h
        exact h
      · push Not at hCase2b
        by_cases hCaseA : ∃ x₀ ∈ T, 4 ≤ (Nw \ G.neighborFinset x₀).card
        · obtain ⟨x₀, hx₀T, hx₀miss⟩ := hCaseA
          obtain ⟨u₁, hu₁Nw, hx₀u₁⟩ := hCase2b x₀ hx₀T
          have hx₀z : x₀ ≠ z := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx₀T).1).1
          have hw₀u₁ : G.Adj w₀ u₁ := (G.mem_neighborFinset w₀ u₁).mp (Finset.mem_erase.mp hu₁Nw).2
          have hNx_cover : G.neighborFinset x₀ ⊆
              (Nw ∩ G.neighborFinset x₀) ∪ (G.neighborFinset x₀ ∩ T.erase x₀) ∪
                ({z} ∩ G.neighborFinset x₀) := by
            intro v hv
            have hxv := (G.mem_neighborFinset x₀ v).mp hv
            by_cases hvz : v = z
            · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_singleton.mpr hvz, hv⟩)
            · apply Finset.mem_union_left
              by_cases hvSW : v ∈ S_W
              · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hNw_eq.symm ▸ hvSW, hv⟩)
              · refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hv,
                  Finset.mem_erase.mpr ⟨G.ne_of_adj hxv.symm, Finset.mem_sdiff.mpr
                    ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩, fun hm =>
                      (Finset.mem_union.mp hm).elim (fun huW => hT_no_W x₀ hx₀T v huW hxv) hvSW⟩⟩⟩)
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
          let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
          have hR_sub : R ⊆ T.erase x₀ \ G.neighborFinset x₀ := fun v hv => by
            have hvno := (Finset.mem_filter.mp hv).2
            have hvnotD := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
            have hzD : z ∈ D := by simp [D]
            have hw₀D : w₀ ∈ D := by simp [D]
            have hx₀D : x₀ ∈ D := Finset.mem_insert_self _ _
            have hvz : v ≠ z := fun h => hvnotD (h ▸ hzD)
            have hvx₀ : v ≠ x₀ := fun h => hvnotD (h ▸ hx₀D)
            have hvnotW : v ∉ W := fun hvW =>
              hvno z hzD (hW_all_z v hvW).symm
            have hvnotSW : v ∉ S_W := fun hvSW => by
              have hvNw : v ∈ Nw := hNw_eq.symm ▸ hvSW
              exact hvno w₀ hw₀D ((G.mem_neighborFinset w₀ v).mp (Finset.mem_erase.mp hvNw).2)
            have hvT : v ∈ T := Finset.mem_sdiff.mpr
              ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩,
               fun hm => (Finset.mem_union.mp hm).elim hvnotW hvnotSW⟩
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvx₀, hvT⟩,
              fun hvN => hvno x₀ hx₀D ((G.mem_neighborFinset x₀ v).mp hvN)⟩
          have hR_card : R.card ≤ (T.erase x₀).card - (G.neighborFinset x₀ ∩ T.erase x₀).card := by
            have h1 := Finset.card_le_card hR_sub
            rw [Finset.card_sdiff] at h1
            exact h1
          have hTer_le5 : (T.erase x₀).card ≤ 5 := by rw [Finset.card_erase_of_mem hx₀T]; omega
          have hNT_le : (G.neighborFinset x₀ ∩ T.erase x₀).card ≤ (T.erase x₀).card :=
            Finset.card_le_card Finset.inter_subset_right
          have habs := cds_absorption G hConn D ⟨x₀, Finset.mem_insert_self _ _⟩ hD_conn
          have h12 : 12 ≤ Fintype.card V - D.card - R.card := by omega
          exact (show (12 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h12).trans habs
        · push Not at hCaseA
          have hT_miss3 : ∀ x ∈ T, (Nw \ G.neighborFinset x).card ≤ 3 := fun x hx => by
            have := hCaseA x hx; omega
          have hineq : T.card * Nat.choose 3 2 < 2 * Nat.choose Nw.card 2 := by
            calc T.card * Nat.choose 3 2 ≤ 6 * Nat.choose 3 2 := Nat.mul_le_mul_right _ hT_le6
              _ < 2 * Nat.choose 5 2 := by decide
              _ = 2 * Nat.choose Nw.card 2 := by rw [hNw_card5]
          obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nw T hT_miss3 hineq
          let D : Finset V := insert w₀ U
          have hw₀_not_U : w₀ ∉ U := fun h =>
            G.loopless.irrefl w₀ ((G.mem_neighborFinset w₀ w₀).mp (Finset.mem_erase.mp (hUsub h)).2)
          have hD_card : D.card = 3 := by dsimp only [D]; rw [Finset.card_insert_of_notMem hw₀_not_U, hUc]
          have hD_conn : (G.induce (D : Set V)).Connected :=
            connected_insert_star G w₀ U fun u hu => (G.mem_neighborFinset w₀ u).mp (Finset.mem_erase.mp (hUsub hu)).2
          let RT := T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)
          let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
          have hR_sub : R ⊆ RT := fun v hv => by
            have hvno := (Finset.mem_filter.mp hv).2
            have hvz : v ≠ z := fun h => hvno w₀ (Finset.mem_insert_self _ _) (h ▸ hw₀z)
            have hvnotW : v ∉ W := fun hvW => by
              obtain ⟨u, huU, huv⟩ := hW_hit1 U (hUsub.trans hNw_sub) (by omega) v hvW
              exact hvno u (Finset.mem_insert_of_mem huU) huv
            have hvnotSW : v ∉ S_W := fun hvSW => by
              have hvNw : v ∈ Nw := hNw_eq.symm ▸ hvSW
              exact hvno w₀ (Finset.mem_insert_self _ _) ((G.mem_neighborFinset w₀ v).mp (Finset.mem_erase.mp hvNw).2)
            have hvT : v ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩,
              fun h => (Finset.mem_union.mp h).elim hvnotW hvnotSW⟩
            exact Finset.mem_filter.mpr ⟨hvT, fun u hu => hvno u (Finset.mem_insert_of_mem hu)⟩
          have hR_le1 : R.card ≤ 1 := by
            have := Finset.card_le_card hR_sub
            dsimp only [RT] at this; omega
          have habs := cds_absorption G hConn D ⟨w₀, Finset.mem_insert_self _ _⟩ hD_conn
          have h12 : 12 ≤ Fintype.card V - D.card - R.card := by omega
          exact (show (12 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h12).trans habs
    · have hSW6 : S_W.card = 6 := by omega
      have hT_le5 : T.card ≤ 5 := by omega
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
      by_cases hBranchI : ∃ b₁ ∈ W, ¬ G.Adj b₁ z
      · obtain ⟨b₁, hb₁W, hb₁z⟩ := hBranchI
        let Nb1 := G.neighborFinset b₁
        have hNb1_sub : Nb1 ⊆ S_W := fun u hu => by
          have huz : u ≠ z := fun h => hb₁z (h ▸ (G.mem_neighborFinset b₁ u).mp hu)
          exact hW_nbr b₁ hb₁W (Finset.mem_erase.mpr ⟨huz, hu⟩)
        have hNb1_ge6 : 6 ≤ Nb1.card := by
          dsimp only [Nb1]; rw [G.card_neighborFinset_eq_degree]
          exact hrest b₁ (fun h => hzW (h ▸ hb₁W))
        have hNb1_eq : Nb1 = S_W := Finset.eq_of_subset_of_card_le hNb1_sub (by omega)
        have hNb1_c : Nb1.card = 6 := by rw [hNb1_eq, hSW6]
        by_cases hCase2b : ∃ x₀ ∈ T, ∀ u ∈ Nb1, ¬ G.Adj x₀ u
        · obtain ⟨x₀, hx₀T, hno⟩ := hCase2b
          have hM0 : (S_W \ Nb1).card ≤ 1 - 1 := by
            rw [hNb1_eq, Finset.sdiff_self, Finset.card_empty]
          have h := delZ_case2b_branchI G hConn z (s := 6) (Δ := 5) (a := 1) hrest hn17 W S_W
            hdisj hzW hzSW hW_nbr (by omega) (by omega) (by omega) b₁ hb₁W hb₁z hNb1_sub hNb1_ge6
            (by omega) hM0 x₀ hx₀T hno (by omega)
          norm_num at h
          exact h
        · push Not at hCase2b
          by_cases hCase5 : ∃ x₀ ∈ T, 5 ≤ (Nb1 \ G.neighborFinset x₀).card
          · obtain ⟨x₀, hx₀T, hx₀miss⟩ := hCase5
            obtain ⟨u₀, hu₀⟩ := hCase2b x₀ hx₀T
            obtain ⟨u₀_Nb1, hxu₀⟩ := hu₀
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
            have hTer_le4 : (T.erase x₀).card ≤ 4 := by rw [Finset.card_erase_of_mem hx₀T]; omega
            have hNTer_le : (G.neighborFinset x₀ ∩ T.erase x₀).card ≤ (T.erase x₀).card :=
              Finset.card_le_card Finset.inter_subset_right
            have hz_le1 : ({z} ∩ G.neighborFinset x₀).card ≤ 1 :=
              (Finset.card_le_card Finset.inter_subset_left).trans (by simp)
            have hx₀z_adj : G.Adj x₀ z := by
              have hpos : 1 ≤ ({z} ∩ G.neighborFinset x₀).card := by omega
              obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
              exact (Finset.mem_singleton.mp (Finset.mem_inter.mp hu).1) ▸
                (G.mem_neighborFinset x₀ u).mp (Finset.mem_inter.mp hu).2
            have hx₀_dom_T : ∀ y ∈ T, y ≠ x₀ → G.Adj x₀ y := fun y hyT hyx => by
              have heq : G.neighborFinset x₀ ∩ T.erase x₀ = T.erase x₀ :=
                Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
              have hy_in : y ∈ G.neighborFinset x₀ ∩ T.erase x₀ :=
                heq.symm ▸ Finset.mem_erase.mpr ⟨hyx, hyT⟩
              exact (G.mem_neighborFinset x₀ y).mp (Finset.mem_inter.mp hy_in).1
            obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem u₀_Nb1]; omega : 0 < (Nb1.erase u₀).card)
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
                  · rw [hu0]; exact (G.mem_neighborFinset b₁ u₀).mp u₀_Nb1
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
                    (Finset.insert_subset (hNb1_sub u₀_Nb1) (Finset.singleton_subset_iff.mpr (hNb1_sub hu₁Nb)))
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
          · push Not at hCase5
            have hmiss4 : ∀ x ∈ T, (Nb1 \ G.neighborFinset x).card ≤ 4 := fun x hx => by
              have := hCase5 x hx; omega
            by_cases hCase4 : ∃ x₀ ∈ T, (Nb1 \ G.neighborFinset x₀).card = 4
            · obtain ⟨x₀, hx₀T, hx₀miss⟩ := hCase4
              have hx₀z : x₀ ≠ z := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx₀T).1).1
              let U := Nb1 ∩ G.neighborFinset x₀
              have hsplit : (Nb1 \ G.neighborFinset x₀).card + U.card = Nb1.card := by
                dsimp only [U]; rw [Finset.card_sdiff, Finset.inter_comm]
                have : (Nb1 ∩ G.neighborFinset x₀).card ≤ Nb1.card := Finset.card_le_card Finset.inter_subset_left
                omega
              have hUc : U.card = 2 := by omega
              have hUsub : U ⊆ Nb1 := Finset.inter_subset_left
              obtain ⟨u₀, hu₀U⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
              have hxu₀ : G.Adj x₀ u₀ := (G.mem_neighborFinset x₀ u₀).mp (Finset.mem_inter.mp hu₀U).2
              let D : Finset V := insert x₀ (insert b₁ U)
              have hD_card : D.card ≤ 4 := by
                calc D.card ≤ (insert b₁ U).card + 1 := Finset.card_insert_le _ _
                  _ ≤ U.card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
                  _ ≤ 4 := by omega
              have hD_conn : (G.induce (D : Set V)).Connected :=
                connected_insert_of_adj G (insert b₁ U)
                  (connected_insert_star G b₁ U fun u hu => (G.mem_neighborFinset b₁ u).mp (hUsub hu))
                  x₀ u₀ (Finset.mem_insert_of_mem hu₀U) hxu₀.symm
              let Tz := insert z (T.erase x₀)
              have hTz_le5 : Tz.card ≤ 5 := by
                dsimp only [Tz]
                have := Finset.card_insert_le z (T.erase x₀)
                rw [Finset.card_erase_of_mem hx₀T] at this
                omega
              have hNx_cover : G.neighborFinset x₀ ⊆ U ∪ (G.neighborFinset x₀ ∩ Tz) := by
                intro v hv
                have hxu := (G.mem_neighborFinset x₀ v).mp hv
                by_cases hvz : v = z
                · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hv, hvz ▸ Finset.mem_insert_self _ _⟩)
                · by_cases hvSW : v ∈ S_W
                  · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hNb1_eq.symm ▸ hvSW, hv⟩)
                  · refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hv,
                      Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨G.ne_of_adj hxu.symm,
                        Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩,
                          fun hm => (Finset.mem_union.mp hm).elim (fun huW => hT_no_W x₀ hx₀T v huW hxu) hvSW⟩⟩)⟩)
              have hdx := hrest x₀ hx₀z
              rw [← G.card_neighborFinset_eq_degree] at hdx
              have hNx_le := (Finset.card_le_card hNx_cover).trans (Finset.card_union_le _ _)
              have hNTz_ge4 : 4 ≤ (G.neighborFinset x₀ ∩ Tz).card := by omega
              let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
              have hR_sub : R ⊆ Tz \ G.neighborFinset x₀ := fun v hv => by
                have hvno := (Finset.mem_filter.mp hv).2
                have hvnotD := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
                have hb₁D : b₁ ∈ D := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
                have hx₀D : x₀ ∈ D := Finset.mem_insert_self _ _
                have hvx₀ : v ≠ x₀ := fun h => hvnotD (h ▸ hx₀D)
                have hvTz : v ∈ Tz := by
                  by_cases hvz : v = z
                  · exact hvz ▸ Finset.mem_insert_self _ _
                  · have hvnotW : v ∉ W := fun hvW => by
                      obtain ⟨u, huU, huv⟩ := hW_hit2 U (hUsub.trans hNb1_sub) (by omega) v hvW
                      exact hvno u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huU)) huv
                    have hvnotSW : v ∉ S_W := fun hvSW => by
                      have hvNb : v ∈ Nb1 := hNb1_eq.symm ▸ hvSW
                      exact hvno b₁ hb₁D ((G.mem_neighborFinset b₁ v).mp hvNb)
                    have hvT : v ∈ T := Finset.mem_sdiff.mpr
                      ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩,
                       fun hm => (Finset.mem_union.mp hm).elim hvnotW hvnotSW⟩
                    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hvx₀, hvT⟩)
                exact Finset.mem_sdiff.mpr ⟨hvTz,
                  fun hvN => hvno x₀ hx₀D ((G.mem_neighborFinset x₀ v).mp hvN)⟩
              have hR_card : R.card ≤ Tz.card - (G.neighborFinset x₀ ∩ Tz).card := by
                have h1 := Finset.card_le_card hR_sub
                rw [Finset.card_sdiff] at h1
                exact h1
              have hNTz_le : (G.neighborFinset x₀ ∩ Tz).card ≤ Tz.card :=
                Finset.card_le_card Finset.inter_subset_right
              have habs := cds_absorption G hConn D ⟨x₀, Finset.mem_insert_self _ _⟩ hD_conn
              have h12 : 12 ≤ Fintype.card V - D.card - R.card := by omega
              exact (show (12 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h12).trans habs
            · push Not at hCase4
              have hmiss3 : ∀ x ∈ T, (Nb1 \ G.neighborFinset x).card ≤ 3 := fun x hx => by
                have h1 := hmiss4 x hx; have h2 := hCase4 x hx; omega
              have hineq : T.card * Nat.choose 3 2 < 2 * Nat.choose Nb1.card 2 := by
                calc T.card * Nat.choose 3 2 ≤ 5 * Nat.choose 3 2 := Nat.mul_le_mul_right _ hT_le5
                  _ < 2 * Nat.choose 6 2 := by decide
                  _ = 2 * Nat.choose Nb1.card 2 := by rw [hNb1_c]
              obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nb1 T hmiss3 hineq
              let D : Finset V := insert b₁ U
              have hb₁_not_U : b₁ ∉ U := fun h =>
                G.loopless.irrefl b₁ ((G.mem_neighborFinset b₁ b₁).mp (hUsub h))
              have hD_card : D.card = 3 := by dsimp only [D]; rw [Finset.card_insert_of_notMem hb₁_not_U, hUc]
              have hD_conn : (G.induce (D : Set V)).Connected :=
                connected_insert_star G b₁ U fun u hu => (G.mem_neighborFinset b₁ u).mp (hUsub hu)
              let RT := T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)
              let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
              have hR_sub : R ⊆ insert z RT := fun v hv => by
                have hvno := (Finset.mem_filter.mp hv).2
                by_cases hvz : v = z
                · exact hvz ▸ Finset.mem_insert_self _ _
                · have hvnotW : v ∉ W := fun hvW => by
                    obtain ⟨u, huU, huv⟩ := hW_hit2 U (hUsub.trans hNb1_sub) (by omega) v hvW
                    exact hvno u (Finset.mem_insert_of_mem huU) huv
                  have hvnotSW : v ∉ S_W := fun hvSW => by
                    have hvNb : v ∈ Nb1 := hNb1_eq.symm ▸ hvSW
                    exact hvno b₁ (Finset.mem_insert_self _ _) ((G.mem_neighborFinset b₁ v).mp hvNb)
                  have hvT : v ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩,
                    fun h => (Finset.mem_union.mp h).elim hvnotW hvnotSW⟩
                  exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hvT, fun u hu => hvno u (Finset.mem_insert_of_mem hu)⟩)
              have hR_le2 : R.card ≤ 2 := by
                have h1 := Finset.card_le_card hR_sub
                have h2 := Finset.card_insert_le z RT
                dsimp only [RT] at h1 h2
                omega
              have habs := cds_absorption G hConn D ⟨b₁, Finset.mem_insert_self _ _⟩ hD_conn
              have h12 : 12 ≤ Fintype.card V - D.card - R.card := by omega
              exact (show (12 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h12).trans habs
      · push Not at hBranchI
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
        have hTM_card : (T ∪ M).card = 16 - W.card - Nw.card := by
          have hNw_le : Nw.card ≤ S_W.card := Finset.card_le_card hNw_sub
          rw [Finset.card_union_of_disjoint hdisj_TM, hT_card, hM_card]; omega
        by_cases hCase2b : ∃ x₀ ∈ T, ∀ u ∈ Nw, ¬ G.Adj x₀ u
        · obtain ⟨x₀, hx₀T, hno⟩ := hCase2b
          have h := delZ_case2b_branchII_tight G hConn z (s := 6) (Δ := 5) hrest hn17 W S_W hdisj hzW hzSW
            hBranchI hW_nbr (by omega) w₀ hw₀W x₀ hx₀T hno (by omega)
          norm_num at h
          exact h
        · push Not at hCase2b
          by_cases hCaseA : ∃ x₀ ∈ T, 4 ≤ (Nw \ G.neighborFinset x₀).card
          · obtain ⟨x₀, hx₀T, hx₀miss⟩ := hCaseA
            obtain ⟨u₁, hu₁Nw, hx₀u₁⟩ := hCase2b x₀ hx₀T
            have hx₀z : x₀ ≠ z := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx₀T).1).1
            have hw₀u₁ : G.Adj w₀ u₁ := (G.mem_neighborFinset w₀ u₁).mp (Finset.mem_erase.mp hu₁Nw).2
            have hx₀TM : x₀ ∈ T ∪ M := Finset.mem_union_left _ hx₀T
            have hNx_cover : G.neighborFinset x₀ ⊆
                (Nw ∩ G.neighborFinset x₀) ∪ (G.neighborFinset x₀ ∩ (T ∪ M).erase x₀) ∪
                  ({z} ∩ G.neighborFinset x₀) := by
              intro v hv
              have hxv := (G.mem_neighborFinset x₀ v).mp hv
              by_cases hvz : v = z
              · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_singleton.mpr hvz, hv⟩)
              · apply Finset.mem_union_left
                by_cases hvNw : v ∈ Nw
                · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvNw, hv⟩)
                · refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hv,
                    Finset.mem_erase.mpr ⟨G.ne_of_adj hxv.symm, ?_⟩⟩)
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
            let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
            have hR_sub : R ⊆ (T ∪ M).erase x₀ \ G.neighborFinset x₀ := fun v hv => by
              have hvno := (Finset.mem_filter.mp hv).2
              have hvnotD := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
              have hzD : z ∈ D := by simp [D]
              have hw₀D : w₀ ∈ D := by simp [D]
              have hx₀D : x₀ ∈ D := Finset.mem_insert_self _ _
              have hvz : v ≠ z := fun h => hvnotD (h ▸ hzD)
              have hvx₀ : v ≠ x₀ := fun h => hvnotD (h ▸ hx₀D)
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
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvx₀, hvTM⟩,
                fun hvN => hvno x₀ hx₀D ((G.mem_neighborFinset x₀ v).mp hvN)⟩
            have hR_card : R.card ≤ ((T ∪ M).erase x₀).card - (G.neighborFinset x₀ ∩ (T ∪ M).erase x₀).card := by
              have h1 := Finset.card_le_card hR_sub
              rw [Finset.card_sdiff] at h1
              exact h1
            have hTMer_card : ((T ∪ M).erase x₀).card = 15 - W.card - Nw.card := by
              rw [Finset.card_erase_of_mem hx₀TM, hTM_card]; omega
            have hNT_le : (G.neighborFinset x₀ ∩ (T ∪ M).erase x₀).card ≤ ((T ∪ M).erase x₀).card :=
              Finset.card_le_card Finset.inter_subset_right
            have habs := cds_absorption G hConn D ⟨x₀, Finset.mem_insert_self _ _⟩ hD_conn
            have h12 : 12 ≤ Fintype.card V - D.card - R.card := by omega
            exact (show (12 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h12).trans habs
          · push Not at hCaseA
            have hT_miss3 : ∀ x ∈ T, (Nw \ G.neighborFinset x).card ≤ 3 := fun x hx => by
              have := hCaseA x hx; omega
            have hCh : Nat.choose 5 2 ≤ Nat.choose Nw.card 2 := Nat.choose_le_choose 2 hNw_card5
            have hineq : T.card * Nat.choose 3 2 < 2 * Nat.choose Nw.card 2 := by
              have h1 : T.card * Nat.choose 3 2 ≤ 5 * Nat.choose 3 2 := Nat.mul_le_mul_right _ hT_le5
              have h2 : 5 * Nat.choose 3 2 < 2 * Nat.choose 5 2 := by decide
              omega
            obtain ⟨U, hUsub, hUc, hRT⟩ := exists_subset_undom_lt G Nw T hT_miss3 hineq
            let D : Finset V := insert w₀ U
            have hw₀_not_U : w₀ ∉ U := fun h =>
              G.loopless.irrefl w₀ ((G.mem_neighborFinset w₀ w₀).mp (Finset.mem_erase.mp (hUsub h)).2)
            have hD_card : D.card = 3 := by dsimp only [D]; rw [Finset.card_insert_of_notMem hw₀_not_U, hUc]
            have hD_conn : (G.induce (D : Set V)).Connected :=
              connected_insert_star G w₀ U fun u hu => (G.mem_neighborFinset w₀ u).mp (Finset.mem_erase.mp (hUsub hu)).2
            let RT := T.filter (fun x => ∀ w ∈ U, ¬ G.Adj w x)
            let R := (Finset.univ \ D).filter (fun v => ∀ u ∈ D, ¬ G.Adj u v)
            have hR_sub : R ⊆ M ∪ RT := fun v hv => by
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
                    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hvSW, hvNw⟩)
                  · have hvT : v ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩,
                      fun h => (Finset.mem_union.mp h).elim hvW hvSW⟩
                    exact Finset.mem_union_right _
                      (Finset.mem_filter.mpr ⟨hvT, fun u hu => hvno u (Finset.mem_insert_of_mem hu)⟩)
            have hR_le2 : R.card ≤ 2 := by
              have h1 := (Finset.card_le_card hR_sub).trans (Finset.card_union_le M RT)
              dsimp only [RT] at h1
              omega
            have habs := cds_absorption G hConn D ⟨w₀, Finset.mem_insert_self _ _⟩ hD_conn
            have h12 : 12 ≤ Fintype.card V - D.card - R.card := by omega
            exact (show (12 : ℝ) ≤ ((Fintype.card V - D.card - R.card : ℕ) : ℝ) by exact_mod_cast h12).trans habs
  linarith

/-- **Unconditional `1`-tough `G - z` closure for `s = 6, n = 17` (both `α ≤ 2` and `α ≥ 3`)** (0 sorry). -/
theorem delZ_s6_n17_oneTough_uncond [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 6 ≤ G.degree v)
    (hdz : G.degree z < 6) (hn17 : Fintype.card V = 17)
    (htough : IsOneTough (G.induce {v : V | v ≠ z}))
    (hLs : Ls G < 12) : IsTraceable G := by
  classical
  by_contra hnotT
  let G' := G.induce {v : V | v ≠ z}
  let L' : Finset ({v : V | v ≠ z} : Set V) :=
    Finset.univ.filter (fun v : ({v : V | v ≠ z} : Set V) => G'.degree v = 5)
  have hL'_iff : ∀ v : ({v : V | v ≠ z} : Set V), v ∈ L' ↔ G.Adj z v.1 ∧ G.degree v.1 = 6 := by
    intro v
    rw [Finset.mem_filter]
    have hdeg : G'.degree v + (if G.Adj z v.1 then 1 else 0) = G.degree v.1 := by
      have hsub : (G'.neighborFinset v).image Subtype.val ⊆ (G.neighborFinset v.1).erase z := by
        intro w hw
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
        exact Finset.mem_erase.mpr ⟨u.2, (G.mem_neighborFinset v.1 u.1).mpr ((G'.mem_neighborFinset v u).mp hu)⟩
      have hsup : (G.neighborFinset v.1).erase z ⊆ (G'.neighborFinset v).image Subtype.val := by
        intro w hw
        obtain ⟨hwz, hwa⟩ := Finset.mem_erase.mp hw
        exact Finset.mem_image.mpr ⟨⟨w, hwz⟩, (G'.mem_neighborFinset v ⟨w, hwz⟩).mpr ((G.mem_neighborFinset v.1 w).mp hwa), rfl⟩
      have heq := Finset.Subset.antisymm hsub hsup
      have hcard := congrArg Finset.card heq
      rw [Finset.card_image_of_injective _ Subtype.val_injective, G'.card_neighborFinset_eq_degree] at hcard
      by_cases hzv : G.Adj z v.1
      · have hzmem : z ∈ G.neighborFinset v.1 := (G.mem_neighborFinset v.1 z).mpr hzv.symm
        rw [if_pos hzv, hcard, Finset.card_erase_of_mem hzmem, G.card_neighborFinset_eq_degree]
        have := hrest v.1 v.2; omega
      · have hznot : z ∉ G.neighborFinset v.1 := fun h => hzv ((G.mem_neighborFinset v.1 z).mp h).symm
        rw [if_neg hzv, hcard, Finset.erase_eq_of_notMem hznot, G.card_neighborFinset_eq_degree]; omega
    have hge := hrest v.1 v.2
    have hG'ge := delZ_degree_ge G z hrest v
    constructor
    · intro ⟨_, h1⟩
      by_cases hzv : G.Adj z v.1
      · rw [if_pos hzv] at hdeg; exact ⟨hzv, by omega⟩
      · rw [if_neg hzv] at hdeg; omega
    · rintro ⟨hzv, hds⟩
      rw [if_pos hzv, hds] at hdeg
      exact ⟨Finset.mem_univ _, by omega⟩
  have hL'_le7 : Fintype.card L' ≤ 7 := by
    rw [Fintype.card_coe L']
    have hsub : L'.image Subtype.val ⊆ G.neighborFinset z := by
      intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      exact (G.mem_neighborFinset z v.1).mpr ((hL'_iff v).mp hv).1
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Subtype.val_injective, G.card_neighborFinset_eq_degree] at hle
    omega
  have hG'min : ∀ v : ({v : V | v ≠ z} : Set V), 5 ≤ G'.degree v := delZ_degree_ge G z hrest
  have hclose_window : ∀ H : SimpleGraph ({v : V | v ≠ z} : Set V), [DecidableRel H.Adj] →
      (∀ u v : ({v : V | v ≠ z} : Set V), G'.Adj u v → H.Adj u v) →
      IsEmpty (CycleVec H (Fintype.card ({v : V | v ≠ z} : Set V))) →
      (∀ x y w : ({v : V | v ≠ z} : Set V), x ≠ y → x ≠ w → y ≠ w →
        ¬ H.Adj x y → ¬ H.Adj x w → ¬ H.Adj y w →
        16 ≤ H.degree x + H.degree y + H.degree w) → False := by
    intro H _ hsub Hno Hσ3
    obtain ⟨W, S_W, hW_ne, hdisj, hzW, hzSW, hW_nbr, hW5, hSW_ub⟩ :=
      delZ_s6_window_of_supergraph G z hrest hn17 htough H hsub Hno Hσ3
    exact delZ_s6_n17_oneTough_of_window G hConn z hrest hn17 hLs W S_W hW_ne hdisj hzW hzSW
      hW_nbr hW5 hSW_ub
  let F : SimpleGraph (L' : Set ({v : V | v ≠ z} : Set V)) := G'.induce (L' : Set ({v : V | v ≠ z} : Set V))
  rcases alpha2_or_star_or_twoNonEdge_of_le_7 F hL'_le7 with hα2 | ⟨a, ⟨b, hba, hnab⟩, hstar⟩ |
      ⟨x₁, y₁, x₂, y₂, hx₁y₁, hnx₁y₁, hx₂y₂, hnx₂y₂, h2ne⟩
  · refine hclose_window G' (fun _ _ h => h) ⟨fun C => hnotT (isTraceable_of_hamCycle_delZ G hConn z C)⟩ ?_
    intro x y w hxy hxw hyw h1 h2 h3
    have hdeg_ge : ∀ u : ({v : V | v ≠ z} : Set V), u ∉ L' → 6 ≤ G'.degree u := fun u hu => by
      have := hG'min u; have hu' : G'.degree u ≠ 5 := fun h => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩); omega
    by_cases hxL : x ∈ L' <;> by_cases hyL : y ∈ L' <;> by_cases hwL : w ∈ L'
    · have hxne : (⟨x, hxL⟩ : L') ≠ ⟨y, hyL⟩ := fun h => hxy (congrArg Subtype.val h)
      have hxwe : (⟨x, hxL⟩ : L') ≠ ⟨w, hwL⟩ := fun h => hxw (congrArg Subtype.val h)
      have hywe : (⟨y, hyL⟩ : L') ≠ ⟨w, hwL⟩ := fun h => hyw (congrArg Subtype.val h)
      rcases hα2 ⟨x, hxL⟩ ⟨y, hyL⟩ ⟨w, hwL⟩ hxne hxwe hywe with h | h | h
      · exact absurd h h1
      · exact absurd h h2
      · exact absurd h h3
    · have := hG'min x; have := hG'min y; have := hdeg_ge w hwL; omega
    · have := hG'min x; have := hdeg_ge y hyL; have := hG'min w; omega
    · have := hG'min x; have := hdeg_ge y hyL; have := hdeg_ge w hwL; omega
    · have := hdeg_ge x hxL; have := hG'min y; have := hG'min w; omega
    · have := hdeg_ge x hxL; have := hG'min y; have := hdeg_ge w hwL; omega
    · have := hdeg_ge x hxL; have := hdeg_ge y hyL; have := hG'min w; omega
    · have := hdeg_ge x hxL; have := hdeg_ge y hyL; have := hdeg_ge w hwL; omega
  · let Ga : SimpleGraph ({v : V | v ≠ z} : Set V) :=
      { Adj := fun u v => G'.Adj u v ∨ (u = a.1 ∧ v ≠ a.1 ∧ G.Adj z v.1) ∨ (v = a.1 ∧ u ≠ a.1 ∧ G.Adj z u.1)
        symm := ⟨by
          rintro u v (h | ⟨rfl, hne, hadj⟩ | ⟨rfl, hne, hadj⟩)
          · exact Or.inl h.symm
          · exact Or.inr (Or.inr ⟨rfl, hne, hadj⟩)
          · exact Or.inr (Or.inl ⟨rfl, hne, hadj⟩)⟩
        loopless := ⟨by
          rintro u (h | ⟨rfl, hne, _⟩ | ⟨rfl, hne, _⟩)
          · exact G'.loopless.irrefl _ h
          · exact hne rfl
          · exact hne rfl⟩ }
    have hsub : ∀ u v : ({v : V | v ≠ z} : Set V), G'.Adj u v → Ga.Adj u v := fun _ _ h => Or.inl h
    have ha_z : G.Adj z a.1.1 := ((hL'_iff a.1).mp a.2).1
    have hnoHam : IsEmpty (CycleVec Ga (Fintype.card ({v : V | v ≠ z} : Set V))) := ⟨fun C =>
      hnotT (isTraceable_of_hamCycle_delZ_contractStar G hConn z a.1.1 ha_z Ga
        (fun u v huv => by
          rcases huv with h | ⟨rfl, _, hadj⟩ | ⟨rfl, _, hadj⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨rfl, hadj⟩)
          · exact Or.inr (Or.inr ⟨rfl, hadj⟩)) C)⟩
    refine hclose_window Ga hsub hnoHam ?_
    have hGa_deg_ge : ∀ u : ({v : V | v ≠ z} : Set V), 5 ≤ Ga.degree u := fun u => by
      have h1 := hG'min u
      rw [← G'.card_neighborFinset_eq_degree] at h1
      rw [← Ga.card_neighborFinset_eq_degree]
      have hns : G'.neighborFinset u ⊆ Ga.neighborFinset u := fun w hw => by
        rw [Ga.mem_neighborFinset]; exact Or.inl ((G'.mem_neighborFinset u w).mp hw)
      exact h1.trans (Finset.card_le_card hns)
    have hGa_a_ge : 6 ≤ Ga.degree a.1 := by
      have h1 := hG'min a.1
      rw [← G'.card_neighborFinset_eq_degree] at h1
      rw [← Ga.card_neighborFinset_eq_degree]
      have hb_not : b.1 ∉ G'.neighborFinset a.1 := fun h => hnab ((G'.mem_neighborFinset a.1 b.1).mp h)
      have hba' : b.1 ≠ a.1 := fun h => hba (Subtype.ext h)
      have hbz : G.Adj z b.1.1 := ((hL'_iff b.1).mp b.2).1
      have hb_in : b.1 ∈ Ga.neighborFinset a.1 := (Ga.mem_neighborFinset a.1 b.1).mpr (Or.inr (Or.inl ⟨rfl, hba', hbz⟩))
      have hns : insert b.1 (G'.neighborFinset a.1) ⊆ Ga.neighborFinset a.1 :=
        Finset.insert_subset hb_in (fun w hw => (Ga.mem_neighborFinset a.1 w).mpr (Or.inl ((G'.mem_neighborFinset a.1 w).mp hw)))
      have hle := Finset.card_le_card hns
      rw [Finset.card_insert_of_notMem hb_not] at hle; omega
    have hGa_low : ∀ u : ({v : V | v ≠ z} : Set V), Ga.degree u = 5 →
        u ∈ L' ∧ u ≠ a.1 ∧ G'.Adj a.1 u := fun u hu => by
      have hsub_nbr : G'.neighborFinset u ⊆ Ga.neighborFinset u := fun w hw =>
        (Ga.mem_neighborFinset u w).mpr (Or.inl ((G'.mem_neighborFinset u w).mp hw))
      have hle := Finset.card_le_card hsub_nbr
      rw [G'.card_neighborFinset_eq_degree, Ga.card_neighborFinset_eq_degree] at hle
      have hG'u : G'.degree u = 5 := by have := hG'min u; omega
      have huL' : u ∈ L' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG'u⟩
      have hua : u ≠ a.1 := fun h => by rw [h] at hu; omega
      have hadj : G'.Adj a.1 u := by
        by_contra hno
        have ha_not : a.1 ∉ G'.neighborFinset u := fun h => hno ((G'.mem_neighborFinset u a.1).mp h).symm
        have huz : G.Adj z u.1 := ((hL'_iff u).mp huL').1
        have ha_in : a.1 ∈ Ga.neighborFinset u := (Ga.mem_neighborFinset u a.1).mpr (Or.inr (Or.inr ⟨rfl, hua, huz⟩))
        have hns : insert a.1 (G'.neighborFinset u) ⊆ Ga.neighborFinset u := Finset.insert_subset ha_in hsub_nbr
        have hc := Finset.card_le_card hns
        rw [Finset.card_insert_of_notMem ha_not, G'.card_neighborFinset_eq_degree, Ga.card_neighborFinset_eq_degree] at hc
        omega
      exact ⟨huL', hua, hadj⟩
    intro x y w hxy hxw hyw h1 h2 h3
    by_cases hx9 : Ga.degree x = 5 <;> by_cases hy9 : Ga.degree y = 5 <;> by_cases hw9 : Ga.degree w = 5
    · obtain ⟨hxL, hxa, hax⟩ := hGa_low x hx9
      obtain ⟨hyL, hya, hay⟩ := hGa_low y hy9
      obtain ⟨hwL, hwa, haw⟩ := hGa_low w hw9
      have hxne : (⟨x, hxL⟩ : L') ≠ ⟨y, hyL⟩ := fun h => hxy (congrArg Subtype.val h)
      have hxwe : (⟨x, hxL⟩ : L') ≠ ⟨w, hwL⟩ := fun h => hxw (congrArg Subtype.val h)
      have hywe : (⟨y, hyL⟩ : L') ≠ ⟨w, hwL⟩ := fun h => hyw (congrArg Subtype.val h)
      rcases hstar ⟨x, hxL⟩ ⟨y, hyL⟩ ⟨w, hwL⟩ hxne hxwe hywe hax hay haw with h | h | h
      · exact absurd (Or.inl h) h1
      · exact absurd (Or.inl h) h2
      · exact absurd (Or.inl h) h3
    · have := hGa_deg_ge x; have := hGa_deg_ge y; have := hGa_deg_ge w; omega
    · have := hGa_deg_ge x; have := hGa_deg_ge y; have := hGa_deg_ge w; omega
    · have := hGa_deg_ge x; have := hGa_deg_ge y; have := hGa_deg_ge w; omega
    · have := hGa_deg_ge x; have := hGa_deg_ge y; have := hGa_deg_ge w; omega
    · have := hGa_deg_ge x; have := hGa_deg_ge y; have := hGa_deg_ge w; omega
    · have := hGa_deg_ge x; have := hGa_deg_ge y; have := hGa_deg_ge w; omega
    · have := hGa_deg_ge x; have := hGa_deg_ge y; have := hGa_deg_ge w; omega
  · let G2e : SimpleGraph ({v : V | v ≠ z} : Set V) :=
      { Adj := fun u v => G'.Adj u v ∨ (u = x₁.1 ∧ v = y₁.1) ∨ (u = y₁.1 ∧ v = x₁.1) ∨
            (u = x₂.1 ∧ v = y₂.1) ∨ (u = y₂.1 ∧ v = x₂.1)
        symm := ⟨by
          rintro u v (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact Or.inl h.symm
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
        loopless := ⟨by
          rintro u (h | ⟨rfl, he⟩ | ⟨rfl, he⟩ | ⟨rfl, he⟩ | ⟨rfl, he⟩)
          · exact G'.loopless.irrefl _ h
          · exact hx₁y₁ (Subtype.ext he)
          · exact hx₁y₁ (Subtype.ext he.symm)
          · exact hx₂y₂ (Subtype.ext he)
          · exact hx₂y₂ (Subtype.ext he.symm)⟩ }
    let R4 : Finset ({v : V | v ≠ z} : Set V) := {x₁.1, y₁.1, x₂.1, y₂.1}
    have hsub : ∀ u v : ({v : V | v ≠ z} : Set V), G'.Adj u v → G2e.Adj u v := fun _ _ h => Or.inl h
    have hx₁z : G.Adj z x₁.1.1 := ((hL'_iff x₁.1).mp x₁.2).1
    have hy₁z : G.Adj z y₁.1.1 := ((hL'_iff y₁.1).mp y₁.2).1
    have hx₂z : G.Adj z x₂.1.1 := ((hL'_iff x₂.1).mp x₂.2).1
    have hy₂z : G.Adj z y₂.1.1 := ((hL'_iff y₂.1).mp y₂.2).1
    have hx₁y₁_V : x₁.1.1 ≠ y₁.1.1 := fun h => hx₁y₁ (Subtype.ext (Subtype.ext h))
    have hx₂y₂_V : x₂.1.1 ≠ y₂.1.1 := fun h => hx₂y₂ (Subtype.ext (Subtype.ext h))
    have hnoHam : IsEmpty (CycleVec G2e (Fintype.card ({v : V | v ≠ z} : Set V))) := ⟨fun C =>
      hnotT (isTraceable_of_hamCycle_delZ_addTwoEdges G hConn z x₁.1.1 y₁.1.1 x₂.1.1 y₂.1.1
        hx₁z hy₁z hx₂z hy₂z hx₁y₁_V hx₂y₂_V G2e
        (fun u v huv => by
          rcases huv with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) C)⟩
    refine hclose_window G2e hsub hnoHam ?_
    have hG2e_deg_ge : ∀ u : ({v : V | v ≠ z} : Set V), 5 ≤ G2e.degree u := fun u => by
      have h1 := hG'min u
      rw [← G'.card_neighborFinset_eq_degree] at h1
      rw [← G2e.card_neighborFinset_eq_degree]
      have hns : G'.neighborFinset u ⊆ G2e.neighborFinset u := fun w hw => by
        rw [G2e.mem_neighborFinset]; exact Or.inl ((G'.mem_neighborFinset u w).mp hw)
      exact h1.trans (Finset.card_le_card hns)
    have hG2e_up : ∀ u : ({v : V | v ≠ z} : Set V), u ∈ R4 → 6 ≤ G2e.degree u := fun u hu => by
      have h1 : ∀ a b : ({v : V | v ≠ z} : Set V), (a = x₁.1 ∧ b = y₁.1) ∨ (a = x₂.1 ∧ b = y₂.1) →
          ¬ G'.Adj a b → 5 ≤ G'.degree a → 6 ≤ G2e.degree a := fun a b hab hnab ha_min => by
        rw [← G'.card_neighborFinset_eq_degree] at ha_min
        rw [← G2e.card_neighborFinset_eq_degree]
        have hb_not : b ∉ G'.neighborFinset a := fun h => hnab ((G'.mem_neighborFinset a b).mp h)
        have hb_in : b ∈ G2e.neighborFinset a := (G2e.mem_neighborFinset a b).mpr (by
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
        have hns := Finset.insert_subset hb_in (fun w hw => (G2e.mem_neighborFinset a w).mpr (Or.inl ((G'.mem_neighborFinset a w).mp hw)))
        have hc := Finset.card_le_card hns
        rw [Finset.card_insert_of_notMem hb_not] at hc; omega
      simp only [R4, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact h1 x₁.1 y₁.1 (Or.inl ⟨rfl, rfl⟩) hnx₁y₁ (hG'min x₁.1)
      · have ha_min := hG'min y₁.1
        rw [← G'.card_neighborFinset_eq_degree] at ha_min
        rw [← G2e.card_neighborFinset_eq_degree]
        have hx_not : x₁.1 ∉ G'.neighborFinset y₁.1 := fun h => hnx₁y₁ ((G'.mem_neighborFinset y₁.1 x₁.1).mp h).symm
        have hx_in : x₁.1 ∈ G2e.neighborFinset y₁.1 := (G2e.mem_neighborFinset y₁.1 x₁.1).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        have hns := Finset.insert_subset hx_in (fun w hw => (G2e.mem_neighborFinset y₁.1 w).mpr (Or.inl ((G'.mem_neighborFinset y₁.1 w).mp hw)))
        have hc := Finset.card_le_card hns
        rw [Finset.card_insert_of_notMem hx_not] at hc; omega
      · exact h1 x₂.1 y₂.1 (Or.inr ⟨rfl, rfl⟩) hnx₂y₂ (hG'min x₂.1)
      · rw [← G2e.card_neighborFinset_eq_degree]
        have ha_min := hG'min y₂.1
        rw [← G'.card_neighborFinset_eq_degree] at ha_min
        have hx_not : x₂.1 ∉ G'.neighborFinset y₂.1 := fun h => hnx₂y₂ ((G'.mem_neighborFinset y₂.1 x₂.1).mp h).symm
        have hx_in : x₂.1 ∈ G2e.neighborFinset y₂.1 := (G2e.mem_neighborFinset y₂.1 x₂.1).mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
        have hns := Finset.insert_subset hx_in (fun w hw => (G2e.mem_neighborFinset y₂.1 w).mpr (Or.inl ((G'.mem_neighborFinset y₂.1 w).mp hw)))
        have hc := Finset.card_le_card hns
        rw [Finset.card_insert_of_notMem hx_not] at hc; omega
    have hG2e_low : ∀ u : ({v : V | v ≠ z} : Set V), G2e.degree u = 5 → u ∈ L' ∧ u ∉ R4 := fun u hu => by
      have hu_notR : u ∉ R4 := fun h => by have := hG2e_up u h; omega
      have hsub_nbr : G'.neighborFinset u ⊆ G2e.neighborFinset u := fun w hw =>
        (G2e.mem_neighborFinset u w).mpr (Or.inl ((G'.mem_neighborFinset u w).mp hw))
      have hle := Finset.card_le_card hsub_nbr
      rw [G'.card_neighborFinset_eq_degree, G2e.card_neighborFinset_eq_degree] at hle
      have hG'u : G'.degree u = 5 := by have := hG'min u; omega
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG'u⟩, hu_notR⟩
    intro x y w hxy hxw hyw h1 h2 h3
    by_cases hx9 : G2e.degree x = 5 <;> by_cases hy9 : G2e.degree y = 5 <;> by_cases hw9 : G2e.degree w = 5
    · obtain ⟨hxL, hxR⟩ := hG2e_low x hx9
      obtain ⟨hyL, hyR⟩ := hG2e_low y hy9
      obtain ⟨hwL, hwR⟩ := hG2e_low w hw9
      have hxne : (⟨x, hxL⟩ : L') ≠ ⟨y, hyL⟩ := fun h => hxy (congrArg Subtype.val h)
      have hxwe : (⟨x, hxL⟩ : L') ≠ ⟨w, hwL⟩ := fun h => hxw (congrArg Subtype.val h)
      have hywe : (⟨y, hyL⟩ : L') ≠ ⟨w, hwL⟩ := fun h => hyw (congrArg Subtype.val h)
      have hx_not : (⟨x, hxL⟩ : L') ∉ ({x₁, y₁, x₂, y₂} : Finset L') := fun h => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        apply hxR; simp only [R4, Finset.mem_insert, Finset.mem_singleton]
        rcases h with h | h | h | h
        · exact Or.inl (congrArg Subtype.val h)
        · exact Or.inr (Or.inl (congrArg Subtype.val h))
        · exact Or.inr (Or.inr (Or.inl (congrArg Subtype.val h)))
        · exact Or.inr (Or.inr (Or.inr (congrArg Subtype.val h)))
      have hy_not : (⟨y, hyL⟩ : L') ∉ ({x₁, y₁, x₂, y₂} : Finset L') := fun h => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        apply hyR; simp only [R4, Finset.mem_insert, Finset.mem_singleton]
        rcases h with h | h | h | h
        · exact Or.inl (congrArg Subtype.val h)
        · exact Or.inr (Or.inl (congrArg Subtype.val h))
        · exact Or.inr (Or.inr (Or.inl (congrArg Subtype.val h)))
        · exact Or.inr (Or.inr (Or.inr (congrArg Subtype.val h)))
      have hw_not : (⟨w, hwL⟩ : L') ∉ ({x₁, y₁, x₂, y₂} : Finset L') := fun h => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        apply hwR; simp only [R4, Finset.mem_insert, Finset.mem_singleton]
        rcases h with h | h | h | h
        · exact Or.inl (congrArg Subtype.val h)
        · exact Or.inr (Or.inl (congrArg Subtype.val h))
        · exact Or.inr (Or.inr (Or.inl (congrArg Subtype.val h)))
        · exact Or.inr (Or.inr (Or.inr (congrArg Subtype.val h)))
      rcases h2ne ⟨x, hxL⟩ ⟨y, hyL⟩ ⟨w, hwL⟩ hxne hxwe hywe hx_not hy_not hw_not with h | h | h
      · exact absurd (Or.inl h) h1
      · exact absurd (Or.inl h) h2
      · exact absurd (Or.inl h) h3
    · have := hG2e_deg_ge x; have := hG2e_deg_ge y; have := hG2e_deg_ge w; omega
    · have := hG2e_deg_ge x; have := hG2e_deg_ge y; have := hG2e_deg_ge w; omega
    · have := hG2e_deg_ge x; have := hG2e_deg_ge y; have := hG2e_deg_ge w; omega
    · have := hG2e_deg_ge x; have := hG2e_deg_ge y; have := hG2e_deg_ge w; omega
    · have := hG2e_deg_ge x; have := hG2e_deg_ge y; have := hG2e_deg_ge w; omega
    · have := hG2e_deg_ge x; have := hG2e_deg_ge y; have := hG2e_deg_ge w; omega
    · have := hG2e_deg_ge x; have := hG2e_deg_ge y; have := hG2e_deg_ge w; omega

#print axioms WOWII190.delZ_s6_n17_oneTough_uncond

end WOWII190
